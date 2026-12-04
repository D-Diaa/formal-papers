module

public import PaperLib.AlgebraicGeometry.Curves.DualGraphDivisor
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Caporaso's Basic Inequality and Balanced Multidegrees on Dual Graphs

This module formalizes Caporaso's basic inequality, the four-tier hierarchy of balanced
multidegrees (`IsBalancedMultidegree`, `IsProperlyBalancedMultidegree`,
`IsStrictlyBalancedMultidegree`, `IsStablyBalancedMultidegree`), canonical multidegree balance,
rational-bridge and elliptic-tail bounds, coprime strictness criteria, and explicit genus-`2`
theta-graph separation witnesses on `TauCeti.DualGraph`.

For a dual graph `G : TauCeti.DualGraph ι` of arithmetic genus $p_a(G)$ and a multidegree
`d : G.Vertex → ℤ`, each vertex subset `Z : Finset G.Vertex` carries the integer discrepancy
`G.caporasoDiscrepancy d Z = 2 * (p_a(G) - 1) * subcurveDeg d Z - divDeg d * subcurveDeg K_G Z`.
Caporaso's basic inequality bounds `|G.caporasoDiscrepancy d Z|` by `(p_a(G) - 1) * cutValence Z`.
Relative to an exceptional vertex set `E : Finset G.Vertex`, we establish complement symmetry,
canonical multidegree balance, the `{-1, 0, 1}` and `{0, 1}` bounds on rational bridges, vanishing
on elliptic tails, Euclid-divisibility strictness for coprime degrees on even cuts, and complete
tier-separation witnesses on `thetaGraph` and `subdividedThetaGraph`.

## Main declarations

* `TauCeti.DualGraph.caporasoDiscrepancy`, `TauCeti.DualGraph.SatisfiesBasicInequality`,
  `TauCeti.DualGraph.SatisfiesStrictBasicInequality`: Caporaso's subset discrepancy and non-strict
  or strict basic inequalities, with `Decidable` instances and complement symmetry.
* `TauCeti.DualGraph.IsBalancedMultidegree`, `TauCeti.DualGraph.IsProperlyBalancedMultidegree`,
  `TauCeti.DualGraph.IsStrictlyBalancedMultidegree`,
  `TauCeti.DualGraph.IsStablyBalancedMultidegree`: Caporaso's four-tier balance hierarchy,
  including equivalence between half-edge-link and edge-endpoint boundary conditions.
* `TauCeti.DualGraph.isBalancedMultidegree_zsmul_canonicalDivisor`,
  `TauCeti.DualGraph.isBalancedMultidegree_canonicalDivisor`: canonical multidegrees $n K_G$ have
  identically zero discrepancy and are balanced whenever $p_a(G) \ge 1$.
* `TauCeti.DualGraph.IsBalancedMultidegree.abs_le_one_of_isRationalBridge`,
  `TauCeti.DualGraph.isStablyBalancedMultidegree_iff_of_forall_isRationalBridge`,
  `TauCeti.DualGraph.IsBalancedMultidegree.subcurveDeg_eq_zero_of_cutValence_eq_one`:
  rational-bridge multiplicity bounds and elliptic-tail vanishing for $p_a(G) \ge 2$.
* `TauCeti.DualGraph.two_mul_arithmeticGenus_sub_one_dvd_of_even_cutValence`,
  `TauCeti.DualGraph.satisfiesStrictBasicInequality_of_isCoprime_of_even_cutValence`,
  `TauCeti.DualGraph.satisfiesStrictBasicInequality_of_gcd_eq_one_of_even_cutValence`:
  divisibility obstructions to equality and coprime strictness on even-valence cuts.
* `TauCeti.DualGraph.thetaGraph`, `TauCeti.DualGraph.subdividedThetaGraph`: genus-`2` theta and
  subdivided theta dual graphs separating all four balance tiers.
-/

@[expose] public section

namespace TauCeti

namespace DualGraph

open Finset

universe u v

/-! ### Caporaso discrepancy and the basic inequality -/

section BasicInequality

variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- Caporaso's basic-inequality discrepancy
$2(p_a(G) - 1)\,\deg_Z(d) - \deg(d)\,\deg_Z(K_G)$ of a multidegree `d : G.Vertex → ℤ` on a
vertex subset `Z : Finset G.Vertex`. -/
def caporasoDiscrepancy (d : G.Vertex → ℤ) (Z : Finset G.Vertex) : ℤ :=
  2 * ((G.arithmeticGenus : ℤ) - 1) * subcurveDeg d Z -
    divDeg d * subcurveDeg G.canonicalDivisor Z

/-- Definitional expansion of `G.caporasoDiscrepancy d Z`. -/
lemma caporasoDiscrepancy_def (d : G.Vertex → ℤ) (Z : Finset G.Vertex) :
    G.caporasoDiscrepancy d Z =
      2 * ((G.arithmeticGenus : ℤ) - 1) * subcurveDeg d Z -
        divDeg d * subcurveDeg G.canonicalDivisor Z := rfl

/-- Caporaso's discrepancy vanishes on the empty vertex subset `∅`. -/
@[simp, grind =]
lemma caporasoDiscrepancy_empty (d : G.Vertex → ℤ) : G.caporasoDiscrepancy d ∅ = 0 := by
  simp [caporasoDiscrepancy_def]

/-- Caporaso's discrepancy vanishes on the full vertex set `univ`. -/
@[simp, grind =]
lemma caporasoDiscrepancy_univ (d : G.Vertex → ℤ) : G.caporasoDiscrepancy d univ = 0 := by
  rw [caporasoDiscrepancy_def, subcurveDeg_univ, subcurveDeg_univ, G.divDeg_canonicalDivisor]
  ring

/-- Formula for Caporaso's discrepancy on a singleton vertex subset `{v}`. -/
@[simp, grind =]
lemma caporasoDiscrepancy_singleton (d : G.Vertex → ℤ) (v : G.Vertex) :
    G.caporasoDiscrepancy d {v} =
      2 * ((G.arithmeticGenus : ℤ) - 1) * d v - divDeg d * G.canonicalDivisor v := by
  simp [caporasoDiscrepancy_def]

/-- Under complementation $Z \mapsto V \setminus Z$, Caporaso's discrepancy changes sign. -/
@[simp, grind =]
theorem caporasoDiscrepancy_compl (d : G.Vertex → ℤ) (Z : Finset G.Vertex) :
    G.caporasoDiscrepancy d Zᶜ = -G.caporasoDiscrepancy d Z := by
  have hd : subcurveDeg d Zᶜ = divDeg d - subcurveDeg d Z := by
    have := subcurveDeg_add_compl d Z; omega
  have hK : subcurveDeg G.canonicalDivisor Zᶜ =
      2 * (G.arithmeticGenus : ℤ) - 2 - subcurveDeg G.canonicalDivisor Z := by
    have := subcurveDeg_add_compl G.canonicalDivisor Z
    rw [G.divDeg_canonicalDivisor] at this
    omega
  rw [caporasoDiscrepancy_def, caporasoDiscrepancy_def, hd, hK]
  ring

/-- Caporaso's discrepancy vanishes for the zero multidegree `0`. -/
@[simp, grind =]
lemma caporasoDiscrepancy_zero (Z : Finset G.Vertex) : G.caporasoDiscrepancy 0 Z = 0 := by
  simp [caporasoDiscrepancy_def]

/-- Caporaso's discrepancy is additive in the multidegree `d`. -/
@[simp, grind =]
lemma caporasoDiscrepancy_add (d₁ d₂ : G.Vertex → ℤ) (Z : Finset G.Vertex) :
    G.caporasoDiscrepancy (d₁ + d₂) Z =
      G.caporasoDiscrepancy d₁ Z + G.caporasoDiscrepancy d₂ Z := by
  simp only [caporasoDiscrepancy_def, subcurveDeg_add, divDeg_add]
  ring

/-- Caporaso's discrepancy negates under negation of the multidegree `d`. -/
@[simp, grind =]
lemma caporasoDiscrepancy_neg (d : G.Vertex → ℤ) (Z : Finset G.Vertex) :
    G.caporasoDiscrepancy (-d) Z = -G.caporasoDiscrepancy d Z := by
  simp only [caporasoDiscrepancy_def, subcurveDeg_neg, divDeg_neg]
  ring

/-- Caporaso's discrepancy respects subtraction of multidegrees. -/
@[simp, grind =]
lemma caporasoDiscrepancy_sub (d₁ d₂ : G.Vertex → ℤ) (Z : Finset G.Vertex) :
    G.caporasoDiscrepancy (d₁ - d₂) Z =
      G.caporasoDiscrepancy d₁ Z - G.caporasoDiscrepancy d₂ Z := by
  simp only [caporasoDiscrepancy_def, subcurveDeg_sub, divDeg_sub]
  ring

/-- Caporaso's discrepancy is `ℤ`-homogeneous in the multidegree `d`. -/
lemma caporasoDiscrepancy_zsmul (n : ℤ) (d : G.Vertex → ℤ) (Z : Finset G.Vertex) :
    G.caporasoDiscrepancy (n • d) Z = n * G.caporasoDiscrepancy d Z := by
  simp only [caporasoDiscrepancy_def, subcurveDeg_zsmul, divDeg_zsmul]
  ring

/-- The unmarked canonical divisor $K_G$ has identically zero Caporaso discrepancy. -/
@[simp, grind =]
theorem caporasoDiscrepancy_canonicalDivisor (Z : Finset G.Vertex) :
    G.caporasoDiscrepancy G.canonicalDivisor Z = 0 := by
  rw [caporasoDiscrepancy_def, G.divDeg_canonicalDivisor]
  ring

/-- Every $n$-canonical multidegree $n K_G$ has identically zero Caporaso discrepancy. -/
@[grind =]
theorem caporasoDiscrepancy_zsmul_canonicalDivisor (n : ℤ) (Z : Finset G.Vertex) :
    G.caporasoDiscrepancy (n • G.canonicalDivisor) Z = 0 := by
  rw [G.caporasoDiscrepancy_zsmul, G.caporasoDiscrepancy_canonicalDivisor, mul_zero]

/-- Caporaso's basic inequality for a multidegree `d` on a vertex subset `Z`:
$|2(p_a(G) - 1)\,\deg_Z(d) - \deg(d)\,\deg_Z(K_G)| \le (p_a(G) - 1)\,\partial_G(Z)$. -/
def SatisfiesBasicInequality (d : G.Vertex → ℤ) (Z : Finset G.Vertex) : Prop :=
  |G.caporasoDiscrepancy d Z| ≤ ((G.arithmeticGenus : ℤ) - 1) * (G.cutValence Z : ℤ)

/-- Definitional equality for `G.SatisfiesBasicInequality d Z`. -/
lemma satisfiesBasicInequality_def (d : G.Vertex → ℤ) (Z : Finset G.Vertex) :
    G.SatisfiesBasicInequality d Z =
      (|G.caporasoDiscrepancy d Z| ≤ ((G.arithmeticGenus : ℤ) - 1) * (G.cutValence Z : ℤ)) := rfl

/-- Characterization of `G.SatisfiesBasicInequality d Z` as an absolute-value inequality. -/
@[simp, grind =]
lemma satisfiesBasicInequality_iff (d : G.Vertex → ℤ) (Z : Finset G.Vertex) :
    G.SatisfiesBasicInequality d Z ↔
      |G.caporasoDiscrepancy d Z| ≤ ((G.arithmeticGenus : ℤ) - 1) * (G.cutValence Z : ℤ) :=
  Iff.rfl

/-- Decidability of `SatisfiesBasicInequality` on `G`. -/
instance instDecidableSatisfiesBasicInequality (d : G.Vertex → ℤ) (Z : Finset G.Vertex) :
    Decidable (G.SatisfiesBasicInequality d Z) :=
  inferInstanceAs
    (Decidable (|G.caporasoDiscrepancy d Z| ≤ ((G.arithmeticGenus : ℤ) - 1) * (G.cutValence Z : ℤ)))

/-- Caporaso's strict basic inequality for a multidegree `d` on a vertex subset `Z`:
$|2(p_a(G) - 1)\,\deg_Z(d) - \deg(d)\,\deg_Z(K_G)| < (p_a(G) - 1)\,\partial_G(Z)$. -/
def SatisfiesStrictBasicInequality (d : G.Vertex → ℤ) (Z : Finset G.Vertex) : Prop :=
  |G.caporasoDiscrepancy d Z| < ((G.arithmeticGenus : ℤ) - 1) * (G.cutValence Z : ℤ)

/-- Definitional equality for `G.SatisfiesStrictBasicInequality d Z`. -/
lemma satisfiesStrictBasicInequality_def (d : G.Vertex → ℤ) (Z : Finset G.Vertex) :
    G.SatisfiesStrictBasicInequality d Z =
      (|G.caporasoDiscrepancy d Z| < ((G.arithmeticGenus : ℤ) - 1) * (G.cutValence Z : ℤ)) := rfl

/-- Characterization of `G.SatisfiesStrictBasicInequality d Z` as a strict absolute-value
inequality. -/
@[simp, grind =]
lemma satisfiesStrictBasicInequality_iff (d : G.Vertex → ℤ) (Z : Finset G.Vertex) :
    G.SatisfiesStrictBasicInequality d Z ↔
      |G.caporasoDiscrepancy d Z| < ((G.arithmeticGenus : ℤ) - 1) * (G.cutValence Z : ℤ) :=
  Iff.rfl

/-- Decidability of `SatisfiesStrictBasicInequality` on `G`. -/
instance instDecidableSatisfiesStrictBasicInequality (d : G.Vertex → ℤ) (Z : Finset G.Vertex) :
    Decidable (G.SatisfiesStrictBasicInequality d Z) :=
  inferInstanceAs
    (Decidable (|G.caporasoDiscrepancy d Z| < ((G.arithmeticGenus : ℤ) - 1) * (G.cutValence Z : ℤ)))

variable {G} in
/-- Caporaso's strict basic inequality on `Z` implies the non-strict basic inequality on `Z`. -/
lemma SatisfiesStrictBasicInequality.satisfiesBasicInequality {d : G.Vertex → ℤ}
    {Z : Finset G.Vertex} (h : G.SatisfiesStrictBasicInequality d Z) :
    G.SatisfiesBasicInequality d Z :=
  le_of_lt h

/-- The empty subset always satisfies Caporaso's basic inequality. -/
theorem satisfiesBasicInequality_empty (d : G.Vertex → ℤ) : G.SatisfiesBasicInequality d ∅ := by
  simp

/-- The full vertex set always satisfies Caporaso's basic inequality. -/
theorem satisfiesBasicInequality_univ (d : G.Vertex → ℤ) : G.SatisfiesBasicInequality d univ := by
  simp

/-- Complement symmetry of Caporaso's basic inequality: $V \setminus Z$ satisfies the basic
inequality for `d` if and only if `Z` does. -/
theorem satisfiesBasicInequality_compl_iff (d : G.Vertex → ℤ) (Z : Finset G.Vertex) :
    G.SatisfiesBasicInequality d Zᶜ ↔ G.SatisfiesBasicInequality d Z := by
  simp

/-- Complement symmetry of Caporaso's strict basic inequality: $V \setminus Z$ satisfies the strict
basic inequality for `d` if and only if `Z` does. -/
theorem satisfiesStrictBasicInequality_compl_iff (d : G.Vertex → ℤ) (Z : Finset G.Vertex) :
    G.SatisfiesStrictBasicInequality d Zᶜ ↔ G.SatisfiesStrictBasicInequality d Z := by
  simp

end BasicInequality

/-! ### Four-tier hierarchy of balanced multidegrees -/

section BalanceHierarchy

variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- A multidegree `d : G.Vertex → ℤ` is balanced on `G` if every vertex subset `Z` satisfies
Caporaso's basic inequality. -/
def IsBalancedMultidegree (d : G.Vertex → ℤ) : Prop :=
  ∀ Z : Finset G.Vertex, G.SatisfiesBasicInequality d Z

/-- Definitional equality for `G.IsBalancedMultidegree d`. -/
lemma isBalancedMultidegree_def (d : G.Vertex → ℤ) :
    G.IsBalancedMultidegree d = ∀ Z : Finset G.Vertex, G.SatisfiesBasicInequality d Z := rfl

/-- Characterization of `G.IsBalancedMultidegree d` by Caporaso's basic inequality on every
vertex subset. -/
@[grind =]
lemma isBalancedMultidegree_iff (d : G.Vertex → ℤ) :
    G.IsBalancedMultidegree d ↔ ∀ Z : Finset G.Vertex, G.SatisfiesBasicInequality d Z := Iff.rfl

/-- Decidability of `IsBalancedMultidegree` over the finite powerset of `G.Vertex`. -/
instance instDecidableIsBalancedMultidegree (d : G.Vertex → ℤ) :
    Decidable (G.IsBalancedMultidegree d) :=
  inferInstanceAs (Decidable (∀ Z : Finset G.Vertex, G.SatisfiesBasicInequality d Z))

/-- A multidegree `d : G.Vertex → ℤ` is properly balanced on `G` relative to an exceptional vertex
subset `E` if `d` is balanced and `0 ≤ d v` for every `v ∈ E`. -/
def IsProperlyBalancedMultidegree (E : Finset G.Vertex) (d : G.Vertex → ℤ) : Prop :=
  G.IsBalancedMultidegree d ∧ ∀ v ∈ E, 0 ≤ d v

/-- Definitional equality for `G.IsProperlyBalancedMultidegree E d`. -/
lemma isProperlyBalancedMultidegree_def (E : Finset G.Vertex) (d : G.Vertex → ℤ) :
    G.IsProperlyBalancedMultidegree E d = (G.IsBalancedMultidegree d ∧ ∀ v ∈ E, 0 ≤ d v) := rfl

/-- Characterization of `G.IsProperlyBalancedMultidegree E d` as balance together with
nonnegativity on `E`. -/
@[grind =]
lemma isProperlyBalancedMultidegree_iff (E : Finset G.Vertex) (d : G.Vertex → ℤ) :
    G.IsProperlyBalancedMultidegree E d ↔ G.IsBalancedMultidegree d ∧ ∀ v ∈ E, 0 ≤ d v := Iff.rfl

/-- Decidability of `IsProperlyBalancedMultidegree` on `G`. -/
instance instDecidableIsProperlyBalancedMultidegree (E : Finset G.Vertex) (d : G.Vertex → ℤ) :
    Decidable (G.IsProperlyBalancedMultidegree E d) :=
  inferInstanceAs (Decidable (G.IsBalancedMultidegree d ∧ ∀ v ∈ E, 0 ≤ d v))

/-- A multidegree `d : G.Vertex → ℤ` is strictly balanced on `G` relative to `E` if `d` is
properly balanced relative to `E` and for every proper nonempty subset `Z` attaining equality in
Caporaso's basic inequality, every boundary link between `Z` and `Zᶜ` has an endpoint in `E`. -/
def IsStrictlyBalancedMultidegree (E : Finset G.Vertex) (d : G.Vertex → ℤ) : Prop :=
  G.IsProperlyBalancedMultidegree E d ∧
    ∀ Z : Finset G.Vertex, Z.Nonempty → Z ≠ univ →
      |G.caporasoDiscrepancy d Z| = ((G.arithmeticGenus : ℤ) - 1) * (G.cutValence Z : ℤ) →
      ∀ v ∈ Z, ∀ w ∈ Zᶜ, 0 < G.halfEdgeLink v w → v ∈ E ∨ w ∈ E

/-- Definitional equality for `G.IsStrictlyBalancedMultidegree E d`. -/
lemma isStrictlyBalancedMultidegree_def (E : Finset G.Vertex) (d : G.Vertex → ℤ) :
    G.IsStrictlyBalancedMultidegree E d =
      (G.IsProperlyBalancedMultidegree E d ∧
        ∀ Z : Finset G.Vertex, Z.Nonempty → Z ≠ univ →
          |G.caporasoDiscrepancy d Z| = ((G.arithmeticGenus : ℤ) - 1) * (G.cutValence Z : ℤ) →
          ∀ v ∈ Z, ∀ w ∈ Zᶜ, 0 < G.halfEdgeLink v w → v ∈ E ∨ w ∈ E) := rfl

/-- Characterization of `G.IsStrictlyBalancedMultidegree E d` via proper balance and boundary
links meeting `E` at equality cuts. -/
@[grind =]
lemma isStrictlyBalancedMultidegree_iff (E : Finset G.Vertex) (d : G.Vertex → ℤ) :
    G.IsStrictlyBalancedMultidegree E d ↔
      G.IsProperlyBalancedMultidegree E d ∧
        ∀ Z : Finset G.Vertex, Z.Nonempty → Z ≠ univ →
          |G.caporasoDiscrepancy d Z| = ((G.arithmeticGenus : ℤ) - 1) * (G.cutValence Z : ℤ) →
          ∀ v ∈ Z, ∀ w ∈ Zᶜ, 0 < G.halfEdgeLink v w → v ∈ E ∨ w ∈ E := Iff.rfl

/-- Decidability of `IsStrictlyBalancedMultidegree` on `G`. -/
instance instDecidableIsStrictlyBalancedMultidegree (E : Finset G.Vertex) (d : G.Vertex → ℤ) :
    Decidable (G.IsStrictlyBalancedMultidegree E d) :=
  inferInstanceAs (Decidable (G.IsProperlyBalancedMultidegree E d ∧
    ∀ Z : Finset G.Vertex, Z.Nonempty → Z ≠ univ →
      |G.caporasoDiscrepancy d Z| = ((G.arithmeticGenus : ℤ) - 1) * (G.cutValence Z : ℤ) →
      ∀ v ∈ Z, ∀ w ∈ Zᶜ, 0 < G.halfEdgeLink v w → v ∈ E ∨ w ∈ E))

/-- Equivalence between the half-edge-link and edge-endpoint formulations of the boundary condition
that every edge between `Z` and `Zᶜ` has an endpoint in `E`. -/
theorem forall_halfEdgeLink_mem_or_iff_forall_edge (E Z : Finset G.Vertex) :
    (∀ v ∈ Z, ∀ w ∈ Zᶜ, 0 < G.halfEdgeLink v w → v ∈ E ∨ w ∈ E) ↔
      ∀ e : G.Edge,
        (G.endpoint e 0 ∈ Z ∧ G.endpoint e 1 ∈ Zᶜ) ∨ (G.endpoint e 1 ∈ Z ∧ G.endpoint e 0 ∈ Zᶜ) →
        G.endpoint e 0 ∈ E ∨ G.endpoint e 1 ∈ E := by
  refine ⟨fun hlink e he ↦ ?_, fun hedge v hv w hw hpos ↦ ?_⟩
  · rcases he with ⟨he0, he1⟩ | ⟨he1, he0⟩
    · exact hlink _ he0 _ he1 (G.halfEdgeLink_pos_iff_adj.mpr (G.adj_iff.mpr ⟨e, .inl ⟨rfl, rfl⟩⟩))
    · exact (hlink _ he1 _ he0
        (G.halfEdgeLink_pos_iff_adj.mpr (G.adj_iff.mpr ⟨e, .inr ⟨rfl, rfl⟩⟩))).symm
  · obtain ⟨e, ⟨he0, he1⟩ | ⟨he0, he1⟩⟩ := G.adj_iff.mp (G.halfEdgeLink_pos_iff_adj.mp hpos)
    · exact he0 ▸ he1 ▸ hedge e (.inl ⟨he0.symm ▸ hv, he1.symm ▸ hw⟩)
    · exact (he0 ▸ he1 ▸ hedge e (.inr ⟨he1.symm ▸ hv, he0.symm ▸ hw⟩)).symm

/-- Edge-based boundary characterization of `IsStrictlyBalancedMultidegree`. -/
theorem isStrictlyBalancedMultidegree_iff_forall_edge (E : Finset G.Vertex) (d : G.Vertex → ℤ) :
    G.IsStrictlyBalancedMultidegree E d ↔
      G.IsProperlyBalancedMultidegree E d ∧
        ∀ Z : Finset G.Vertex, Z.Nonempty → Z ≠ univ →
          |G.caporasoDiscrepancy d Z| = ((G.arithmeticGenus : ℤ) - 1) * (G.cutValence Z : ℤ) →
          ∀ e : G.Edge,
            (G.endpoint e 0 ∈ Z ∧ G.endpoint e 1 ∈ Zᶜ) ∨
              (G.endpoint e 1 ∈ Z ∧ G.endpoint e 0 ∈ Zᶜ) →
            G.endpoint e 0 ∈ E ∨ G.endpoint e 1 ∈ E := by
  rw [isStrictlyBalancedMultidegree_iff]
  refine and_congr_right' (forall_congr' fun Z ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_)
  exact G.forall_halfEdgeLink_mem_or_iff_forall_edge E Z

/-- A multidegree `d : G.Vertex → ℤ` is stably balanced on `G` relative to `E` if `d` is strictly
balanced relative to `E` and `d v ≤ 1` for every `v ∈ E`. -/
def IsStablyBalancedMultidegree (E : Finset G.Vertex) (d : G.Vertex → ℤ) : Prop :=
  G.IsStrictlyBalancedMultidegree E d ∧ ∀ v ∈ E, d v ≤ 1

/-- Definitional equality for `G.IsStablyBalancedMultidegree E d`. -/
lemma isStablyBalancedMultidegree_def (E : Finset G.Vertex) (d : G.Vertex → ℤ) :
    G.IsStablyBalancedMultidegree E d =
      (G.IsStrictlyBalancedMultidegree E d ∧ ∀ v ∈ E, d v ≤ 1) := rfl

/-- Characterization of `G.IsStablyBalancedMultidegree E d` as strict balance together with
`d v ≤ 1` for every `v ∈ E`. -/
@[grind =]
lemma isStablyBalancedMultidegree_iff (E : Finset G.Vertex) (d : G.Vertex → ℤ) :
    G.IsStablyBalancedMultidegree E d ↔
      G.IsStrictlyBalancedMultidegree E d ∧ ∀ v ∈ E, d v ≤ 1 := Iff.rfl

/-- Decidability of `IsStablyBalancedMultidegree` on `G`. -/
instance instDecidableIsStablyBalancedMultidegree (E : Finset G.Vertex) (d : G.Vertex → ℤ) :
    Decidable (G.IsStablyBalancedMultidegree E d) :=
  inferInstanceAs (Decidable (G.IsStrictlyBalancedMultidegree E d ∧ ∀ v ∈ E, d v ≤ 1))

variable {G} in
/-- Every stably balanced multidegree is strictly balanced. -/
theorem IsStablyBalancedMultidegree.isStrictlyBalancedMultidegree {E : Finset G.Vertex}
    {d : G.Vertex → ℤ} (hd : G.IsStablyBalancedMultidegree E d) :
    G.IsStrictlyBalancedMultidegree E d :=
  hd.1

variable {G} in
/-- Every strictly balanced multidegree is properly balanced. -/
theorem IsStrictlyBalancedMultidegree.isProperlyBalancedMultidegree {E : Finset G.Vertex}
    {d : G.Vertex → ℤ} (hd : G.IsStrictlyBalancedMultidegree E d) :
    G.IsProperlyBalancedMultidegree E d :=
  hd.1

variable {G} in
/-- Every properly balanced multidegree is balanced. -/
theorem IsProperlyBalancedMultidegree.isBalancedMultidegree {E : Finset G.Vertex}
    {d : G.Vertex → ℤ} (hd : G.IsProperlyBalancedMultidegree E d) :
    G.IsBalancedMultidegree d :=
  hd.1

variable {G} in
/-- Every strictly balanced multidegree is balanced. -/
lemma IsStrictlyBalancedMultidegree.isBalancedMultidegree {E : Finset G.Vertex}
    {d : G.Vertex → ℤ} (hd : G.IsStrictlyBalancedMultidegree E d) :
    G.IsBalancedMultidegree d :=
  hd.1.1

variable {G} in
/-- Every stably balanced multidegree is properly balanced. -/
lemma IsStablyBalancedMultidegree.isProperlyBalancedMultidegree {E : Finset G.Vertex}
    {d : G.Vertex → ℤ} (hd : G.IsStablyBalancedMultidegree E d) :
    G.IsProperlyBalancedMultidegree E d :=
  hd.1.1

variable {G} in
/-- Every stably balanced multidegree is balanced. -/
lemma IsStablyBalancedMultidegree.isBalancedMultidegree {E : Finset G.Vertex}
    {d : G.Vertex → ℤ} (hd : G.IsStablyBalancedMultidegree E d) :
    G.IsBalancedMultidegree d :=
  hd.1.1.1

variable {G} in
/-- Every stably balanced multidegree takes values in `{0, 1}` on `E`. -/
theorem IsStablyBalancedMultidegree.eq_zero_or_eq_one {E : Finset G.Vertex} {d : G.Vertex → ℤ}
    (hd : G.IsStablyBalancedMultidegree E d) {v : G.Vertex} (hv : v ∈ E) :
    d v = 0 ∨ d v = 1 := by
  have h0 := hd.1.1.2 v hv
  have h1 := hd.2 v hv
  omega

/-- Characterization of `IsStablyBalancedMultidegree` by `d v ∈ {0, 1}` for all `v ∈ E`. -/
theorem isStablyBalancedMultidegree_iff_eq_zero_or_eq_one (E : Finset G.Vertex)
    (d : G.Vertex → ℤ) :
    G.IsStablyBalancedMultidegree E d ↔
      G.IsStrictlyBalancedMultidegree E d ∧ ∀ v ∈ E, d v = 0 ∨ d v = 1 := by
  refine ⟨fun hd ↦ ⟨hd.1, fun v hv ↦ hd.eq_zero_or_eq_one hv⟩, fun ⟨hd, h01⟩ ↦ ⟨hd, fun v hv ↦ ?_⟩⟩
  rcases h01 v hv with h | h <;> omega

/-- Twisting a multidegree by `n • G.canonicalDivisor` preserves `IsBalancedMultidegree`. -/
theorem isBalancedMultidegree_add_zsmul_canonicalDivisor_iff (d : G.Vertex → ℤ) (n : ℤ) :
    G.IsBalancedMultidegree (d + n • G.canonicalDivisor) ↔ G.IsBalancedMultidegree d := by
  simp only [isBalancedMultidegree_iff, satisfiesBasicInequality_iff, caporasoDiscrepancy_add,
    caporasoDiscrepancy_zsmul_canonicalDivisor, add_zero]

/-- On a dual graph of arithmetic genus $p_a(G) \ge 1$, every $n$-canonical multidegree $n K_G$ is
balanced. -/
theorem isBalancedMultidegree_zsmul_canonicalDivisor (hg : 1 ≤ G.arithmeticGenus) (n : ℤ) :
    G.IsBalancedMultidegree (n • G.canonicalDivisor) := fun Z ↦ by
  rw [satisfiesBasicInequality_iff, G.caporasoDiscrepancy_zsmul_canonicalDivisor, abs_zero]
  exact mul_nonneg (by omega) (Int.natCast_nonneg _)

/-- On a dual graph of arithmetic genus $p_a(G) \ge 1$, the unmarked canonical divisor $K_G$ is
balanced. -/
theorem isBalancedMultidegree_canonicalDivisor (hg : 1 ≤ G.arithmeticGenus) :
    G.IsBalancedMultidegree G.canonicalDivisor := by
  simpa using G.isBalancedMultidegree_zsmul_canonicalDivisor hg 1

end BalanceHierarchy

/-! ### Rational-bridge bounds, elliptic-tail vanishing, and coprime strictness -/

section BoundsAndStrictness

variable {ι : Type v} (G : DualGraph.{u, v} ι)

variable {G} in
/-- On a dual graph of arithmetic genus $p_a(G) \ge 2$, every balanced multidegree `d` satisfies
`|d v| ≤ 1` at each rational bridge `v`. -/
theorem IsBalancedMultidegree.abs_le_one_of_isRationalBridge (hg : 2 ≤ G.arithmeticGenus)
    {d : G.Vertex → ℤ} (hd : G.IsBalancedMultidegree d) {v : G.Vertex}
    (hv : G.IsRationalBridge v) : |d v| ≤ 1 := by
  have hZ := (G.satisfiesBasicInequality_iff d {v}).mp (hd {v})
  rw [G.caporasoDiscrepancy_singleton, hv.canonicalDivisor_eq, mul_zero, sub_zero,
    hv.cutValence_singleton, Nat.cast_ofNat, abs_mul,
    abs_of_pos (by omega : (0 : ℤ) < 2 * ((G.arithmeticGenus : ℤ) - 1))] at hZ
  have hpos : (0 : ℤ) < (G.arithmeticGenus : ℤ) - 1 := by omega
  nlinarith

variable {G} in
/-- On a dual graph of arithmetic genus $p_a(G) \ge 2$, every balanced multidegree takes values in
`{-1, 0, 1}` at each rational bridge. -/
theorem IsBalancedMultidegree.eq_neg_one_or_zero_or_one_of_isRationalBridge
    (hg : 2 ≤ G.arithmeticGenus) {d : G.Vertex → ℤ} (hd : G.IsBalancedMultidegree d)
    {v : G.Vertex} (hv : G.IsRationalBridge v) :
    d v = -1 ∨ d v = 0 ∨ d v = 1 := by
  have := abs_le.mp (hd.abs_le_one_of_isRationalBridge hg hv)
  omega

variable {G} in
/-- On a dual graph of arithmetic genus $p_a(G) \ge 2$, a multidegree properly balanced relative to
`E` takes values in `{0, 1}` at every rational bridge `v ∈ E`. -/
theorem IsProperlyBalancedMultidegree.eq_zero_or_eq_one_of_isRationalBridge
    (hg : 2 ≤ G.arithmeticGenus) {E : Finset G.Vertex} {d : G.Vertex → ℤ}
    (hd : G.IsProperlyBalancedMultidegree E d) {v : G.Vertex} (hvE : v ∈ E)
    (hv : G.IsRationalBridge v) : d v = 0 ∨ d v = 1 := by
  have hle := abs_le.mp (hd.1.abs_le_one_of_isRationalBridge hg hv)
  have hnn := hd.2 v hvE
  omega

/-- When `2 ≤ G.arithmeticGenus` and every vertex in `E` is a rational bridge, strict balance and
stable balance relative to `E` are equivalent. -/
theorem isStablyBalancedMultidegree_iff_of_forall_isRationalBridge (hg : 2 ≤ G.arithmeticGenus)
    {E : Finset G.Vertex} (hE : ∀ v ∈ E, G.IsRationalBridge v) (d : G.Vertex → ℤ) :
    G.IsStablyBalancedMultidegree E d ↔ G.IsStrictlyBalancedMultidegree E d := by
  refine ⟨IsStablyBalancedMultidegree.isStrictlyBalancedMultidegree, fun hd ↦ ⟨hd, fun v hvE ↦ ?_⟩⟩
  rcases hd.1.eq_zero_or_eq_one_of_isRationalBridge hg hvE (hE v hvE) with h | h <;> omega

variable {G} in
/-- **Elliptic-tail vanishing.** On a dual graph of arithmetic genus $p_a(G) \ge 2$, if a vertex
subset `Z` has $\deg_Z(K_G) = 0$ and $\partial_G(Z) = 1$, then every balanced multidegree `d`
satisfies $\deg_Z(d) = 0$. -/
theorem IsBalancedMultidegree.subcurveDeg_eq_zero_of_cutValence_eq_one
    (hg : 2 ≤ G.arithmeticGenus) {d : G.Vertex → ℤ} (hd : G.IsBalancedMultidegree d)
    {Z : Finset G.Vertex} (hK : subcurveDeg G.canonicalDivisor Z = 0)
    (hcut : G.cutValence Z = 1) : subcurveDeg d Z = 0 := by
  have hZ := (G.satisfiesBasicInequality_iff d Z).mp (hd Z)
  rw [caporasoDiscrepancy_def, hK, mul_zero, sub_zero, hcut, Nat.cast_one, mul_one, abs_mul,
    abs_of_pos (by omega : (0 : ℤ) < 2 * ((G.arithmeticGenus : ℤ) - 1))] at hZ
  have hpos : (0 : ℤ) < (G.arithmeticGenus : ℤ) - 1 := by omega
  have habs_nn := abs_nonneg (subcurveDeg d Z)
  have habs0 : |subcurveDeg d Z| = 0 := by nlinarith
  exact abs_eq_zero.mp habs0

/-- If `Z` attains equality in Caporaso's basic inequality for `d`, then $p_a(G) - 1$ divides
$\deg(d)\,\deg_Z(K_G) + (p_a(G) - 1)\,\partial_G(Z)$. -/
theorem arithmeticGenus_sub_one_dvd_of_abs_caporasoDiscrepancy_eq {d : G.Vertex → ℤ}
    {Z : Finset G.Vertex}
    (heq : |G.caporasoDiscrepancy d Z| = ((G.arithmeticGenus : ℤ) - 1) * (G.cutValence Z : ℤ)) :
    ((G.arithmeticGenus : ℤ) - 1) ∣
      (divDeg d * subcurveDeg G.canonicalDivisor Z +
        ((G.arithmeticGenus : ℤ) - 1) * (G.cutValence Z : ℤ)) := by
  rcases eq_or_eq_neg_of_abs_eq heq with h | h
  · refine ⟨2 * subcurveDeg d Z, ?_⟩
    rw [caporasoDiscrepancy_def] at h
    linarith
  · refine ⟨2 * subcurveDeg d Z + 2 * (G.cutValence Z : ℤ), ?_⟩
    rw [caporasoDiscrepancy_def] at h
    linarith

/-- If `Z` has even cut valence and attains equality in Caporaso's basic inequality for `d`, then
$2(p_a(G) - 1)$ divides $\deg(d)\,\deg_Z(K_G)$. -/
theorem two_mul_arithmeticGenus_sub_one_dvd_of_even_cutValence {d : G.Vertex → ℤ}
    {Z : Finset G.Vertex}
    (heq : |G.caporasoDiscrepancy d Z| = ((G.arithmeticGenus : ℤ) - 1) * (G.cutValence Z : ℤ))
    (heven : Even (G.cutValence Z)) :
    (2 * ((G.arithmeticGenus : ℤ) - 1)) ∣ (divDeg d * subcurveDeg G.canonicalDivisor Z) := by
  obtain ⟨m, hm⟩ := heven
  have hcast : (G.cutValence Z : ℤ) = 2 * (m : ℤ) := by omega
  rcases eq_or_eq_neg_of_abs_eq heq with h | h
  · refine ⟨subcurveDeg d Z - (m : ℤ), ?_⟩
    rw [caporasoDiscrepancy_def, hcast] at h
    linarith
  · refine ⟨subcurveDeg d Z + (m : ℤ), ?_⟩
    rw [caporasoDiscrepancy_def, hcast] at h
    linarith

/-- **Coprime strictness (`IsCoprime` form).** If `divDeg d` is coprime to $2(p_a(G) - 1)$, then
every subset `Z` with even cut valence and $2(p_a(G) - 1) \nmid \deg_Z(K_G)$ that satisfies
Caporaso's basic inequality satisfies the strict basic inequality. -/
theorem satisfiesStrictBasicInequality_of_isCoprime_of_even_cutValence {d : G.Vertex → ℤ}
    {Z : Finset G.Vertex} (hcop : IsCoprime (divDeg d) (2 * ((G.arithmeticGenus : ℤ) - 1)))
    (heven : Even (G.cutValence Z))
    (hndvd : ¬ (2 * ((G.arithmeticGenus : ℤ) - 1)) ∣ subcurveDeg G.canonicalDivisor Z)
    (hbasic : G.SatisfiesBasicInequality d Z) :
    G.SatisfiesStrictBasicInequality d Z := by
  refine lt_of_le_of_ne hbasic fun heq ↦ hndvd ?_
  exact hcop.symm.dvd_of_dvd_mul_left
    (G.two_mul_arithmeticGenus_sub_one_dvd_of_even_cutValence heq heven)

/-- **Coprime strictness (`Int.gcd` form).** If $\gcd(\deg(d), 2(p_a(G) - 1)) = 1$, then every
subset `Z` with even cut valence and $2(p_a(G) - 1) \nmid \deg_Z(K_G)$ that satisfies Caporaso's
basic inequality satisfies the strict basic inequality. -/
theorem satisfiesStrictBasicInequality_of_gcd_eq_one_of_even_cutValence {d : G.Vertex → ℤ}
    {Z : Finset G.Vertex} (hgcd : (divDeg d).gcd (2 * ((G.arithmeticGenus : ℤ) - 1)) = 1)
    (heven : Even (G.cutValence Z))
    (hndvd : ¬ (2 * ((G.arithmeticGenus : ℤ) - 1)) ∣ subcurveDeg G.canonicalDivisor Z)
    (hbasic : G.SatisfiesBasicInequality d Z) :
    G.SatisfiesStrictBasicInequality d Z :=
  G.satisfiesStrictBasicInequality_of_isCoprime_of_even_cutValence
    (Int.isCoprime_iff_gcd_eq_one.mpr hgcd) heven hndvd hbasic

end BoundsAndStrictness

/-! ### Theta and subdivided theta dual-graph separation witnesses -/

section ThetaGraphWitnesses

private lemma fin_two_finset_cases (Z : Finset (Fin 2)) :
    Z = ∅ ∨ Z = {0} ∨ Z = {1} ∨ Z = univ := by
  by_cases h0 : (0 : Fin 2) ∈ Z <;> by_cases h1 : (1 : Fin 2) ∈ Z
  · right; right; right; ext v; fin_cases v <;> simp [h0, h1]
  · right; left; ext v; fin_cases v <;> simp [h0, h1]
  · right; right; left; ext v; fin_cases v <;> simp [h0, h1]
  · left; ext v; fin_cases v <;> simp [h0, h1]

/-- The genus-`2` theta dual graph $G_\Theta$: two rational vertices `Fin 2` joined by three
parallel edges `Fin 3`, with trivalent vertices and unmarked canonical divisor `![1, 1]`. -/
abbrev thetaGraph : DualGraph.{0, 0} Empty where
  Vertex := Fin 2
  Edge := Fin 3
  endpoint _ i := i
  genus _ := 0
  marking := Empty.elim
  connected v w := by
    fin_cases v <;> fin_cases w
    · exact .refl
    · exact .single ⟨0, .inl ⟨rfl, rfl⟩⟩
    · exact .single ⟨0, .inr ⟨rfl, rfl⟩⟩
    · exact .refl

private lemma isBalanced_thetaGraph_of_singleton {d : Fin 2 → ℤ}
    (h0 : thetaGraph.SatisfiesBasicInequality d {0}) :
    thetaGraph.IsBalancedMultidegree d := by
  intro Z
  rcases fin_two_finset_cases Z with rfl | rfl | rfl | rfl
  · exact thetaGraph.satisfiesBasicInequality_empty d
  · exact h0
  · rw [← thetaGraph.satisfiesBasicInequality_compl_iff]
    have hc : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
    rwa [hc]
  · exact thetaGraph.satisfiesBasicInequality_univ d

/-- Nontriviality of the vertex type `Fin 2` of `thetaGraph`. -/
theorem nontrivial_vertex_thetaGraph : Nontrivial thetaGraph.Vertex :=
  inferInstanceAs (Nontrivial (Fin 2))

/-- Every vertex of `thetaGraph` has valence `3`. -/
@[grind =]
theorem valence_thetaGraph (v : Fin 2) : thetaGraph.valence v = 3 := by
  rw [valence_def]; revert v; decide

/-- The theta dual graph `thetaGraph` has arithmetic genus `2`. -/
@[grind =]
theorem arithmeticGenus_thetaGraph : thetaGraph.arithmeticGenus = 2 := by
  rw [arithmeticGenus_def, firstBetti_def]; decide

/-- The unmarked canonical divisor of `thetaGraph` is `![1, 1]`. -/
@[grind =]
theorem canonicalDivisor_thetaGraph : thetaGraph.canonicalDivisor = ![1, 1] := by
  ext v; fin_cases v <;> simp [canonicalDivisor_apply, valence_thetaGraph]

private lemma cutValence_singleton_thetaGraph (v : Fin 2) :
    thetaGraph.cutValence {v} = 3 := by
  rw [thetaGraph.cutValence_singleton, valence_thetaGraph, halfEdgeLink_def]
  revert v; decide

/-- On `thetaGraph` relative to `{0}`, the canonical multidegree `![1, 1]` is stably balanced. -/
theorem isStablyBalanced_one_one_thetaGraph :
    thetaGraph.IsStablyBalancedMultidegree {0} ![1, 1] := by
  have hK : (![1, 1] : Fin 2 → ℤ) = thetaGraph.canonicalDivisor := canonicalDivisor_thetaGraph.symm
  refine ⟨⟨⟨?_, fun v hv ↦ ?_⟩, fun Z hZ hZu heq ↦ ?_⟩, fun v hv ↦ ?_⟩
  · rw [hK]
    exact thetaGraph.isBalancedMultidegree_canonicalDivisor (by simp [arithmeticGenus_thetaGraph])
  · rw [mem_singleton.mp hv]; decide
  · exfalso
    have hZc : Zᶜ.Nonempty := by
      rcases fin_two_finset_cases Z with rfl | rfl | rfl | rfl
      · simp at hZ
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact (hZu rfl).elim
    have hpos := thetaGraph.cutValence_pos_of_nonempty_of_compl_nonempty hZ hZc
    rw [hK, thetaGraph.caporasoDiscrepancy_canonicalDivisor, abs_zero, arithmeticGenus_thetaGraph]
      at heq
    omega
  · rw [mem_singleton.mp hv]; decide

/-- On `thetaGraph` relative to `{0}`, `![2, 0]` is strictly balanced. -/
theorem isStrictlyBalanced_two_zero_thetaGraph :
    thetaGraph.IsStrictlyBalancedMultidegree {0} ![2, 0] := by
  have h0_strict : thetaGraph.SatisfiesStrictBasicInequality ![2, 0] {0} := by
    rw [satisfiesStrictBasicInequality_iff, caporasoDiscrepancy_singleton,
      arithmeticGenus_thetaGraph, canonicalDivisor_thetaGraph, cutValence_singleton_thetaGraph,
      divDeg_def]
    decide
  refine ⟨⟨isBalanced_thetaGraph_of_singleton h0_strict.satisfiesBasicInequality,
    fun v hv ↦ by rw [mem_singleton.mp hv]; decide⟩, fun Z hZ hZu heq ↦ ?_⟩
  exfalso
  rcases fin_two_finset_cases Z with rfl | rfl | rfl | rfl
  · simp at hZ
  · exact h0_strict.ne heq
  · have hc : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
    have h1_strict : thetaGraph.SatisfiesStrictBasicInequality ![2, 0] {1} :=
      (thetaGraph.satisfiesStrictBasicInequality_compl_iff ![2, 0] {1}).mp (hc ▸ h0_strict)
    exact h1_strict.ne heq
  · exact hZu rfl

/-- On `thetaGraph` relative to `{0}`, `![2, 0]` is not stably balanced (separating strict balance
from stable balance). -/
theorem not_isStablyBalanced_two_zero_thetaGraph :
    ¬ thetaGraph.IsStablyBalancedMultidegree {0} ![2, 0] := by
  intro h
  have hle := h.2 0 (mem_singleton_self 0)
  norm_num at hle

/-- On `thetaGraph`, `![3, -1]` is not balanced (`|2(1)(3) - 2(1)| = 4 > 3` on `{0}`). -/
theorem not_isBalanced_three_neg_one_thetaGraph :
    ¬ thetaGraph.IsBalancedMultidegree ![3, -1] := by
  intro h
  have h0 := h {0}
  rw [satisfiesBasicInequality_iff, caporasoDiscrepancy_singleton, arithmeticGenus_thetaGraph,
    canonicalDivisor_thetaGraph, cutValence_singleton_thetaGraph, divDeg_def] at h0
  revert h0; decide

/-- On `thetaGraph`, `![3, 0]` attains equality in Caporaso's basic inequality on `{0}`. -/
theorem abs_caporasoDiscrepancy_three_zero_thetaGraph :
    |thetaGraph.caporasoDiscrepancy ![3, 0] {0}| =
      ((thetaGraph.arithmeticGenus : ℤ) - 1) * (thetaGraph.cutValence {0} : ℤ) := by
  rw [caporasoDiscrepancy_singleton, arithmeticGenus_thetaGraph, canonicalDivisor_thetaGraph,
    cutValence_singleton_thetaGraph, divDeg_def]
  decide

/-- On `thetaGraph` relative to `∅`, `![3, 0]` is properly balanced. -/
theorem isProperlyBalanced_three_zero_thetaGraph :
    thetaGraph.IsProperlyBalancedMultidegree ∅ ![3, 0] := by
  refine ⟨isBalanced_thetaGraph_of_singleton ?_, by simp⟩
  rw [satisfiesBasicInequality_iff, abs_caporasoDiscrepancy_three_zero_thetaGraph]

/-- On `thetaGraph` relative to `∅`, `![3, 0]` is not strictly balanced (separating proper balance
from strict balance). -/
theorem not_isStrictlyBalanced_three_zero_thetaGraph :
    ¬ thetaGraph.IsStrictlyBalancedMultidegree ∅ ![3, 0] := by
  intro h
  have hlink : 0 < thetaGraph.halfEdgeLink 0 1 := by rw [halfEdgeLink_def]; decide
  have hmem := h.2 {0} ⟨0, mem_singleton_self 0⟩ (by decide)
    abs_caporasoDiscrepancy_three_zero_thetaGraph 0 (mem_singleton_self 0) 1 (by decide) hlink
  simp at hmem

/-- Endpoint map of the subdivided theta dual graph $\widetilde{G}_\Theta$: edge `0` joins `0` and
`1`, edge `1` joins `0` and `2`, and edges `2, 3` join `1` and `2`. -/
def subdividedThetaEndpoint : Fin 4 → Fin 2 → Fin 3
  | 0, 0 => 0
  | 0, 1 => 1
  | 1, 0 => 0
  | 1, 1 => 2
  | 2, 0 => 1
  | 2, 1 => 2
  | 3, 0 => 1
  | 3, 1 => 2

/-- The genus-`2` subdivided theta dual graph $\widetilde{G}_\Theta$: three rational vertices
`Fin 3` and four edges `Fin 4`, obtained by inserting a rational bridge at vertex `0` along one
edge of `thetaGraph` between the trivalent vertices `1` and `2`. -/
abbrev subdividedThetaGraph : DualGraph.{0, 0} Empty where
  Vertex := Fin 3
  Edge := Fin 4
  endpoint := subdividedThetaEndpoint
  genus _ := 0
  marking := Empty.elim
  connected v w := by
    have hfrom0 : ∀ u : Fin 3, Relation.ReflTransGen
        (fun a b ↦ ∃ e : Fin 4,
          (subdividedThetaEndpoint e 0 = a ∧ subdividedThetaEndpoint e 1 = b) ∨
            (subdividedThetaEndpoint e 0 = b ∧ subdividedThetaEndpoint e 1 = a)) 0 u := by
      intro u
      fin_cases u
      · exact .refl
      · exact .single ⟨0, .inl ⟨rfl, rfl⟩⟩
      · exact .single ⟨1, .inl ⟨rfl, rfl⟩⟩
    have hto0 : Relation.ReflTransGen
        (fun a b ↦ ∃ e : Fin 4,
          (subdividedThetaEndpoint e 0 = a ∧ subdividedThetaEndpoint e 1 = b) ∨
            (subdividedThetaEndpoint e 0 = b ∧ subdividedThetaEndpoint e 1 = a)) v 0 := by
      fin_cases v
      · exact .refl
      · exact .single ⟨0, .inr ⟨rfl, rfl⟩⟩
      · exact .single ⟨1, .inr ⟨rfl, rfl⟩⟩
    exact hto0.trans (hfrom0 w)

/-- Nontriviality of the vertex type `Fin 3` of `subdividedThetaGraph`. -/
theorem nontrivial_vertex_subdividedThetaGraph : Nontrivial subdividedThetaGraph.Vertex :=
  inferInstanceAs (Nontrivial (Fin 3))

/-- The subdivided theta dual graph `subdividedThetaGraph` has arithmetic genus `2`. -/
@[grind =]
theorem arithmeticGenus_subdividedThetaGraph : subdividedThetaGraph.arithmeticGenus = 2 := by
  rw [arithmeticGenus_def, firstBetti_def]; decide

/-- Vertex `0` of `subdividedThetaGraph` is a rational bridge. -/
theorem isRationalBridge_zero_subdividedThetaGraph :
    subdividedThetaGraph.IsRationalBridge 0 := by
  rw [isRationalBridge_iff, valence_def]; decide

/-- The unmarked canonical divisor of `subdividedThetaGraph` is `![0, 1, 1]`. -/
@[grind =]
theorem canonicalDivisor_subdividedThetaGraph :
    subdividedThetaGraph.canonicalDivisor = ![0, 1, 1] := by
  ext v; rw [canonicalDivisor_apply, valence_def]; revert v; decide

private lemma fin_three_singleton_or_compl (Z : Finset (Fin 3)) :
    Z = ∅ ∨ Z = univ ∨ (∃ v : Fin 3, Z = {v}) ∨ (∃ v : Fin 3, Zᶜ = {v}) := by
  have hle : #Z ≤ 3 := Z.card_le_univ
  interval_cases hcard : #Z
  · exact .inl (card_eq_zero.mp hcard)
  · obtain ⟨v, hv⟩ := card_eq_one.mp hcard
    exact .inr (.inr (.inl ⟨v, hv⟩))
  · have hc : #Zᶜ = 1 := by rw [card_compl, Fintype.card_fin, hcard]
    obtain ⟨v, hv⟩ := card_eq_one.mp hc
    exact .inr (.inr (.inr ⟨v, hv⟩))
  · exact .inr (.inl (eq_univ_of_card Z hcard))

/-- On `subdividedThetaGraph`, the multidegree `![-1, 2, 1]` is balanced. -/
theorem isBalanced_subdividedThetaGraph :
    subdividedThetaGraph.IsBalancedMultidegree ![-1, 2, 1] := by
  have hsing : ∀ v : Fin 3, subdividedThetaGraph.SatisfiesBasicInequality ![-1, 2, 1] {v} := by
    intro v
    rw [satisfiesBasicInequality_iff, caporasoDiscrepancy_singleton,
      arithmeticGenus_subdividedThetaGraph, canonicalDivisor_subdividedThetaGraph,
      divDeg_def, cutValence_singleton, valence_def, halfEdgeLink_def]
    revert v; decide
  intro Z
  rcases fin_three_singleton_or_compl Z with rfl | rfl | ⟨v, rfl⟩ | ⟨v, hZc⟩
  · exact subdividedThetaGraph.satisfiesBasicInequality_empty _
  · exact subdividedThetaGraph.satisfiesBasicInequality_univ _
  · exact hsing v
  · exact (subdividedThetaGraph.satisfiesBasicInequality_compl_iff _ Z).mp (hZc ▸ hsing v)

/-- On `subdividedThetaGraph` relative to `{0}`, `![-1, 2, 1]` is not properly balanced (separating
balance from proper balance at the rational bridge `0`). -/
theorem not_isProperlyBalanced_subdividedThetaGraph :
    ¬ subdividedThetaGraph.IsProperlyBalancedMultidegree {0} ![-1, 2, 1] := by
  intro h
  have h0 := h.2 0 (mem_singleton_self 0)
  norm_num at h0

end ThetaGraphWitnesses

end DualGraph

end TauCeti
