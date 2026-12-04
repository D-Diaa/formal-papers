module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.RingTheory.AdjoinRoot

/-!
# Enriques Branch Diagrams, Casas-Alvero Proximity, and Noether's Plane Branch Formula

This module formalizes the combinatorial theory of Enriques bamboo branch diagrams and
multi-branch Enriques trees for plane curve singularities, together with Casas-Alvero's proximity
relations, exceptional self-intersection weights, backward-recursive branch multiplicities, branch
`δ`-invariants, Noether's intersection multiplicity formula, and algebraic tangent-line
intersection colengths for parametrized plane branches.

In the embedded resolution of an irreducible plane curve germ by successive point blowups, each
infinitely near point is either free (a curved edge) or satellite (a straight perpendicular edge
at a direction change, followed by straight collinear edges along the same exceptional divisor),
subject to the Rule 2b exclusion prohibiting a straight collinear edge immediately after a curved
edge. From this combinatorial data alone, the proximity relation `j →_D i` forms a contiguous
initial interval `(i, i + p_i(D)]`, determines the exceptional self-intersection weights
`E_i^2 = -1 - p_i(D) ≤ -2`, and uniquely characterizes the antitone multiplicity sequence `m_i(D)`
via backward recursion from `m_ℓ(D) = 1`. Gluing branch diagrams along shared initial stems via an
ultrametric contact-length function yields a multi-branch Enriques tree on which summing vertex
multiplicity products recovers Noether's intersection formula. All results are proved under
standard Lean axioms.

## Main definitions

- `AlgebraicGeometry.EnriquesEdgeType`: the three relative edge types (`curved`,
  `straightPerpendicular`, `straightCollinear`) along a branch resolution bamboo.
- `AlgebraicGeometry.EnriquesBranchDiagram`: an Enriques branch diagram of stem length `ℓ > 0`
  on vertices `Fin (ℓ + 1)` with curved endpoints and the Rule 2b exclusion.
- `AlgebraicGeometry.EnriquesBranchDiagram.IsSatelliteChain`,
  `AlgebraicGeometry.EnriquesBranchDiagram.IsProximate`: satellite chains `[a, j]` and the
  decidable Enriques proximity relation `j →_D i`.
- `AlgebraicGeometry.EnriquesBranchDiagram.proximateCount`,
  `AlgebraicGeometry.EnriquesBranchDiagram.exceptionalSelfIntersection`: proximate count
  `p_i(D)` and exceptional self-intersection weight `E_i^2 = -1 - p_i(D)`.
- `AlgebraicGeometry.EnriquesBranchDiagram.branchMultiplicity`,
  `AlgebraicGeometry.EnriquesBranchDiagram.branchDelta`,
  `AlgebraicGeometry.EnriquesBranchDiagram.noetherIntersection`: backward-recursive branch
  multiplicities `m_i(D)`, branch `δ`-invariant `δ(D) = ∑_i (m_i(D)).choose 2`, and Noether's
  intersection multiplicity `(D₁ · D₂)_k`.
- `AlgebraicGeometry.EnriquesTree`, `AlgebraicGeometry.EnriquesTree.StemRel`,
  `AlgebraicGeometry.EnriquesTree.TreeVertex`, `AlgebraicGeometry.EnriquesTree.vertexMultiplicity`,
  `AlgebraicGeometry.EnriquesTree.twoBranchWithLine`: multi-branch Enriques tree glued along
  ultrametric contact lengths, quotient vertex type, glued multiplicities, and two-branch gluing
  with an extended smooth line.
- `AlgebraicGeometry.planeBranchPullback`, `AlgebraicGeometry.planeBranchTangentColength`:
  pullback `k`-algebra homomorphism `k[X_0, X_1] →ₐ[k] k[X]` of a plane branch parametrization
  `(p_0, p_1)` and algebraic tangent-line colength `dim_k(k[X] ⧸ ⟨γ*(X_0)⟩)`.
- `AlgebraicGeometry.EnriquesBranchDiagram.lineDiagram`, `extendedLineDiagram`, `cuspDiagram`,
  `rhamphoidCuspDiagram`, `e6Diagram`, `e8Diagram`: canonical smooth and plane singularity branch
  diagrams.

## Main results

- `AlgebraicGeometry.EnriquesBranchDiagram.isProximate_iff_le_add_proximateCount`,
  `AlgebraicGeometry.EnriquesBranchDiagram.proximate_set_eq_Ioc`,
  `AlgebraicGeometry.EnriquesBranchDiagram.exceptionalSelfIntersection_le_neg_two`: for every
  `i < ℓ`, the proximate vertices above `i` form the contiguous interval `(i, i + p_i(D)]` with
  `p_i(D) ≥ 1`, hence `E_i^2 ≤ -2`.
- `AlgebraicGeometry.EnriquesBranchDiagram.one_le_branchMultiplicity`,
  `AlgebraicGeometry.EnriquesBranchDiagram.branchMultiplicity_antitone`,
  `AlgebraicGeometry.EnriquesBranchDiagram.eq_branchMultiplicity_of_proximity`: branch
  multiplicities are positive, antitone, and uniquely determined by Casas-Alvero's proximity
  recurrence from `m_ℓ(D) = 1`.
- `AlgebraicGeometry.EnriquesTree.sum_vertexMultiplicity_mul_eq_noetherIntersection`: Noether's
  multi-branch Enriques tree formula identifying `∑_v m_v(D_{b₁}) m_v(D_{b₂})` with
  `noetherIntersection (T.branch b₁) (T.branch b₂) (T.contactLength b₁ b₂)`.
- `AlgebraicGeometry.planeBranchTangentColength_monomial_eq` and
  `AlgebraicGeometry.planeBranchTangentColength_{cusp,rhamphoidCusp,e6,e8}_eq_noetherIntersection`:
  over any field `k`, the monomial parametrizations `(X^3, X^2)`, `(X^5, X^2)`, `(X^4, X^3)`, and
  `(X^5, X^3)` lie on the cusp, rhamphoid cusp, `E_6`, and `E_8` curves and have tangent-line
  colengths `3, 5, 4, 5` matching Noether's formula (with branch `δ`-invariants `1, 2, 3, 4`).

## Notation

- `j →_D i` denotes `D.IsProximate j i` for vertices `i, j : Fin (ℓ + 1)`.
- `p_i(D)` denotes `D.proximateCount i` and `E_i^2` denotes `D.exceptionalSelfIntersection i`.
- `m_i(D)` denotes `D.branchMultiplicity i`, `δ(D)` denotes `D.branchDelta`, and `(D₁ · D₂)_k`
  denotes `EnriquesBranchDiagram.noetherIntersection D₁ D₂ k _ _`.
- `m_v(D_b)` denotes `T.vertexMultiplicity b v` for a glued vertex `v : T.TreeVertex`.

## Implementation notes

- `branchMultiplicity` is defined by well-founded backward recursion on `ℓ - i.1` via an internal
  helper, exposing `branchMultiplicity_def`, `branchMultiplicity_last`, and
  `branchMultiplicity_eq_sum` as the public rewriting interface.
- `EnriquesTree.TreeVertex` is constructed as `Quotient T.stemSetoid` over the disjoint union
  `RawVertex`, using the ultrametric law `min_contactLength_le` for transitivity of `StemRel`.
- `planeBranchTangentColength_monomial_eq` identifies `k[X] ⧸ Ideal.span {X ^ a}` with
  `AdjoinRoot (X ^ a)` and computes its `k`-dimension via `AdjoinRoot.powerBasis'`.

## References

- E. Casas-Alvero, *Singularities of Plane Curves*, London Mathematical Society Lecture Note
  Series, vol. 276, Cambridge University Press, 2000.
- F. Enriques and O. Chisini, *Lezioni sulla teoria geometrica delle equazioni e delle funzioni
  algebriche*, Zanichelli, Bologna, 1915–1934.
- C. T. C. Wall, *Singular Points of Plane Curves*, London Mathematical Society Student Texts,
  vol. 63, Cambridge University Press, 2004.
-/

public section

open Polynomial

namespace AlgebraicGeometry

/-- Relative edge types in a combinatorial Enriques bamboo branch diagram: curved (free blowup
step), straight perpendicular (first satellite step after a direction change), and straight
collinear (continued satellite step along the same exceptional divisor). -/
inductive EnriquesEdgeType : Type
  | /-- Free (curved) edge. -/
    curved : EnriquesEdgeType
  | /-- First satellite (straight perpendicular) edge. -/
    straightPerpendicular : EnriquesEdgeType
  | /-- Continued satellite (straight collinear) edge. -/
    straightCollinear : EnriquesEdgeType
  deriving DecidableEq, Repr

/-- `EnriquesEdgeType` is nontrivial (`curved ≠ straightPerpendicular`). -/
instance instNontrivialEnriquesEdgeType : Nontrivial EnriquesEdgeType :=
  ⟨⟨.curved, .straightPerpendicular, by decide⟩⟩

/-- An *Enriques branch diagram* of positive stem length `ℓ` on vertices `Fin (ℓ + 1)`, consisting
of an edge sequence `edges : Fin ℓ → EnriquesEdgeType` whose first and last edges are curved and in
which no `straightCollinear` edge is immediately preceded by a curved edge. -/
@[ext]
structure EnriquesBranchDiagram (ℓ : ℕ) where
  /-- Edge labels `(e_0, …, e_{ℓ - 1})` along the resolution bamboo. -/
  edges : Fin ℓ → EnriquesEdgeType
  /-- Every branch resolution diagram has positive length `0 < ℓ`. -/
  length_pos : 0 < ℓ
  /-- The initial edge `e_0` is curved. -/
  edge_zero : edges ⟨0, length_pos⟩ = .curved
  /-- The final free tail edge `e_{ℓ - 1}` is curved. -/
  edge_last : edges ⟨ℓ - 1, Nat.sub_lt length_pos Nat.one_pos⟩ = .curved
  /-- No straight collinear edge is immediately preceded by a curved edge. -/
  not_curved_of_straightCollinear :
    ∀ (t : ℕ) (ht : t + 1 < ℓ),
      edges ⟨t + 1, ht⟩ = .straightCollinear →
        edges ⟨t, Nat.lt_of_succ_lt ht⟩ ≠ .curved

namespace EnriquesBranchDiagram

section ProximityAndMultiplicities

variable {ℓ : ℕ} (D : EnriquesBranchDiagram ℓ)

/-- A vertex segment `[a, j]` in `D` is a *satellite chain* if `a ≤ j`, every intermediate edge
`e_t` (`a ≤ t < j`) is `straightCollinear`, and `e_a ≠ curved` whenever `a < j`. -/
def IsSatelliteChain (a j : Fin (ℓ + 1)) : Prop :=
  a.1 ≤ j.1 ∧
    (∀ x : Fin ℓ, a.1 ≤ x.1 → x.1 < j.1 → D.edges x = .straightCollinear) ∧
    (∀ x : Fin ℓ, x.1 = a.1 → a.1 < j.1 → D.edges x ≠ .curved)

/-- Unfolding characterization of `D.IsSatelliteChain a j` by edge labels along `[a, j]`. -/
@[grind =]
theorem isSatelliteChain_iff (a j : Fin (ℓ + 1)) :
    D.IsSatelliteChain a j ↔
      a.1 ≤ j.1 ∧
        (∀ x : Fin ℓ, a.1 ≤ x.1 → x.1 < j.1 → D.edges x = .straightCollinear) ∧
        (∀ x : Fin ℓ, x.1 = a.1 → a.1 < j.1 → D.edges x ≠ .curved) :=
  Iff.rfl

/-- Decidability of `IsSatelliteChain`. -/
instance instDecidableIsSatelliteChain (a j : Fin (ℓ + 1)) :
    Decidable (D.IsSatelliteChain a j) :=
  decidable_of_iff' _ (D.isSatelliteChain_iff a j)

/-- Degenerate single-vertex segments `[a, a]` are satellite chains. -/
@[simp]
theorem isSatelliteChain_refl (a : Fin (ℓ + 1)) : D.IsSatelliteChain a a :=
  ⟨le_rfl, fun _ h1 h2 ↦ absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _),
    fun _ _ hlt ↦ absurd hlt (lt_irrefl _)⟩

/-- Enriques *proximity relation* `j →_D i`: vertex `j` is proximate to `i` if either `j = i + 1`,
or `i + 1 < j` with `e_{i+1} = straightPerpendicular` and `[i + 2, j]` a satellite chain, or
`1 ≤ i` with `i + 1 < j`, `e_i = curved`, and `[i + 1, j]` a satellite chain. -/
def IsProximate (j i : Fin (ℓ + 1)) : Prop :=
  j.1 = i.1 + 1 ∨
    (∃ (h : i.1 + 1 < j.1),
      D.edges ⟨i.1 + 1, by omega⟩ = .straightPerpendicular ∧
        D.IsSatelliteChain ⟨i.1 + 2, by omega⟩ j) ∨
    (1 ≤ i.1 ∧ ∃ (h : i.1 + 1 < j.1),
      D.edges ⟨i.1, by omega⟩ = .curved ∧
        D.IsSatelliteChain ⟨i.1 + 1, by omega⟩ j)

/-- Unfolding characterization of the Enriques proximity relation `D.IsProximate j i`. -/
@[grind =]
theorem isProximate_iff (j i : Fin (ℓ + 1)) :
    D.IsProximate j i ↔
      j.1 = i.1 + 1 ∨
        (∃ (h : i.1 + 1 < j.1),
          D.edges ⟨i.1 + 1, by omega⟩ = .straightPerpendicular ∧
            D.IsSatelliteChain ⟨i.1 + 2, by omega⟩ j) ∨
        (1 ≤ i.1 ∧ ∃ (h : i.1 + 1 < j.1),
          D.edges ⟨i.1, by omega⟩ = .curved ∧
            D.IsSatelliteChain ⟨i.1 + 1, by omega⟩ j) :=
  Iff.rfl

/-- Decidability of `IsProximate`. -/
instance instDecidableIsProximate (j i : Fin (ℓ + 1)) :
    Decidable (D.IsProximate j i) :=
  decidable_of_iff' _ (D.isProximate_iff j i)

variable {D} in
/-- Proximity `j →_D i` implies `i < j`. -/
theorem lt_of_isProximate {j i : Fin (ℓ + 1)} (h : D.IsProximate j i) : i < j := by
  rcases h with h1 | ⟨h1, _, _⟩ | ⟨_, h1, _, _⟩ <;> omega

/-- No vertex is proximate to itself (`¬ (i →_D i)`). -/
@[simp]
theorem not_isProximate_self (i : Fin (ℓ + 1)) : ¬ D.IsProximate i i :=
  fun h ↦ (lt_irrefl i) (lt_of_isProximate h)

/-- Every immediate successor `i + 1` (`i < ℓ`) is proximate to `i`. -/
theorem isProximate_succ {i : Fin (ℓ + 1)} (hi : i.1 < ℓ) :
    D.IsProximate ⟨i.1 + 1, by omega⟩ i := Or.inl rfl

/-- No vertex is proximate to the final vertex `ℓ`. -/
@[simp]
theorem not_isProximate_last (j : Fin (ℓ + 1)) :
    ¬ D.IsProximate j ⟨ℓ, Nat.lt_succ_self ℓ⟩ := by
  intro h
  have hlt : ℓ < j.1 := lt_of_isProximate h
  have hj := j.2
  omega

private lemma isSatelliteChain_mono {a k j : Fin (ℓ + 1)}
    (hak : a.1 ≤ k.1) (hkj : k.1 ≤ j.1) (h : D.IsSatelliteChain a j) :
    D.IsSatelliteChain a k :=
  ⟨hak, fun x hax hxk ↦ h.2.1 x hax (by omega), fun x hxa hlt ↦ h.2.2 x hxa (by omega)⟩

/-- Downward interval closure of proximity: if `i < k ≤ j` and `j →_D i`, then `k →_D i`. -/
theorem isProximate_of_lt_of_le {i k j : Fin (ℓ + 1)}
    (hik : i < k) (hkj : k ≤ j) (hj : D.IsProximate j i) :
    D.IsProximate k i := by
  have hik' : i.1 + 1 ≤ k.1 := hik
  have hkj' : k.1 ≤ j.1 := hkj
  rcases eq_or_lt_of_le hik' with hkeq | hkgt
  · exact Or.inl hkeq.symm
  · rcases hj with hj1 | ⟨hjgt, he, hsat⟩ | ⟨hi1, hjgt, he, hsat⟩
    · omega
    · exact Or.inr (Or.inl ⟨hkgt, he, D.isSatelliteChain_mono (by dsimp; omega) hkj' hsat⟩)
    · exact Or.inr (Or.inr ⟨hi1, hkgt, he, D.isSatelliteChain_mono (by dsimp; omega) hkj' hsat⟩)

/-- The *proximate count* `p_i(D)` of vertex `i`, counting vertices `j` with `j →_D i`. -/
@[expose]
def proximateCount (i : Fin (ℓ + 1)) : ℕ :=
  (Finset.univ.filter fun j : Fin (ℓ + 1) ↦ D.IsProximate j i).card

/-- Unfolding equation for `proximateCount` as the cardinality of the proximate set at `i`. -/
theorem proximateCount_def (i : Fin (ℓ + 1)) :
    D.proximateCount i = (Finset.univ.filter fun j : Fin (ℓ + 1) ↦ D.IsProximate j i).card := rfl

/-- At the final vertex `ℓ`, `p_ℓ(D) = 0`. -/
@[simp, grind =]
theorem proximateCount_last : D.proximateCount ⟨ℓ, Nat.lt_succ_self ℓ⟩ = 0 := by
  rw [proximateCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  exact D.not_isProximate_last j

/-- The *exceptional self-intersection weight* `E_i^2 = -1 - p_i(D) ∈ ℤ` of vertex `i` in `D`. -/
@[expose]
def exceptionalSelfIntersection (i : Fin (ℓ + 1)) : ℤ :=
  -1 - (D.proximateCount i : ℤ)

/-- Unfolding equation for `exceptionalSelfIntersection` as `-1 - p_i(D)`. -/
theorem exceptionalSelfIntersection_def (i : Fin (ℓ + 1)) :
    D.exceptionalSelfIntersection i = -1 - (D.proximateCount i : ℤ) := rfl

/-- At the final vertex `ℓ`, the exceptional self-intersection weight is `-1`. -/
@[simp, grind =]
theorem exceptionalSelfIntersection_last :
    D.exceptionalSelfIntersection ⟨ℓ, Nat.lt_succ_self ℓ⟩ = -1 := by
  simp [exceptionalSelfIntersection_def]

/-- For every `i < ℓ`, `1 ≤ p_i(D)` (since `i + 1 →_D i`). -/
theorem one_le_proximateCount {i : Fin (ℓ + 1)} (hi : i.1 < ℓ) :
    1 ≤ D.proximateCount i := by
  rw [proximateCount_def]
  exact Finset.card_pos.mpr
    ⟨⟨i.1 + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.isProximate_succ hi⟩⟩

/-- Every vertex `i` has `i.1 + p_i(D) ≤ ℓ`. -/
theorem add_proximateCount_le_length (i : Fin (ℓ + 1)) :
    i.1 + D.proximateCount i ≤ ℓ := by
  have hsub : (Finset.univ.filter fun j : Fin (ℓ + 1) ↦ D.IsProximate j i) ⊆
      (Finset.univ.filter fun j : Fin (ℓ + 1) ↦ i < j) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, lt_of_isProximate hj.2⟩
  have hle : D.proximateCount i ≤ (Finset.univ.filter fun j : Fin (ℓ + 1) ↦ i < j).card :=
    Finset.card_le_card hsub
  have hcard : (Finset.univ.filter fun j : Fin (ℓ + 1) ↦ i < j).card ≤ ℓ - i.1 := by
    have hinj : ∀ a ∈ (Finset.univ.filter fun j : Fin (ℓ + 1) ↦ i < j),
        ∀ b ∈ (Finset.univ.filter fun j : Fin (ℓ + 1) ↦ i < j),
        a.1 - (i.1 + 1) = b.1 - (i.1 + 1) → a = b := by
      intro a ha b hb heq
      rw [Finset.mem_filter] at ha hb
      have ha' : i.1 < a.1 := ha.2
      have hb' : i.1 < b.1 := hb.2
      ext; omega
    have hmaps : ∀ a ∈ (Finset.univ.filter fun j : Fin (ℓ + 1) ↦ i < j),
        a.1 - (i.1 + 1) ∈ Finset.range (ℓ - i.1) := by
      intro a ha
      rw [Finset.mem_filter] at ha
      have ha' : i.1 < a.1 := ha.2
      rw [Finset.mem_range]
      omega
    simpa only [Finset.card_range] using
      Finset.card_le_card_of_injOn (fun a : Fin (ℓ + 1) ↦ a.1 - (i.1 + 1)) hmaps hinj
  omega

/-- Contiguous interval characterization of Enriques proximity: for every `i < ℓ`, a vertex `j`
satisfies `j →_D i` if and only if `i < j ≤ i + p_i(D)`. -/
theorem isProximate_iff_le_add_proximateCount {i j : Fin (ℓ + 1)} (hi : i.1 < ℓ) :
    D.IsProximate j i ↔ i.1 < j.1 ∧ j.1 ≤ i.1 + D.proximateCount i := by
  let S := Finset.univ.filter fun x : Fin (ℓ + 1) ↦ D.IsProximate x i
  have hS_nonempty : S.Nonempty :=
    ⟨⟨i.1 + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.isProximate_succ hi⟩⟩
  let m := S.max' hS_nonempty
  have hm_mem : m ∈ S := Finset.max'_mem S hS_nonempty
  have hm_prox : D.IsProximate m i := (Finset.mem_filter.mp hm_mem).2
  have him : i.1 < m.1 := lt_of_isProximate hm_prox
  have hS_iff : ∀ x : Fin (ℓ + 1), x ∈ S ↔ i.1 < x.1 ∧ x.1 ≤ m.1 := by
    intro x
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    refine ⟨fun hx ↦
      ⟨lt_of_isProximate hx, Finset.le_max' S x (Finset.mem_filter.mpr ⟨by simp, hx⟩)⟩,
      fun ⟨hix, hxm⟩ ↦ D.isProximate_of_lt_of_le hix hxm hm_prox⟩
  have hcard : S.card = m.1 - i.1 := by
    have hbij : S.card = (Finset.range (m.1 - i.1)).card := by
      refine Finset.card_bij (fun (x : Fin (ℓ + 1)) _ ↦ x.1 - (i.1 + 1))
        (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun t ht ↦ ?_)
      · obtain ⟨h1, h2⟩ := (hS_iff x).mp hx
        rw [Finset.mem_range]; omega
      · obtain ⟨h1, _⟩ := (hS_iff x₁).mp hx₁
        obtain ⟨h2, _⟩ := (hS_iff x₂).mp hx₂
        ext; omega
      · rw [Finset.mem_range] at ht
        have hm_lt : m.1 < ℓ + 1 := m.2
        refine ⟨⟨i.1 + 1 + t, by omega⟩, (hS_iff _).mpr ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
        dsimp; omega
    rw [hbij, Finset.card_range]
  have hp_eq : i.1 + D.proximateCount i = m.1 := by
    change i.1 + S.card = m.1
    omega
  rw [hp_eq]
  simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hS_iff j

/-- Set-equality form of the contiguous proximate interval `{j > i : j →_D i} = (i, i + p_i(D)]`
for every `0 ≤ i < ℓ`. -/
theorem proximate_set_eq_Ioc {i : Fin (ℓ + 1)} (hi : i.1 < ℓ) :
    {j : Fin (ℓ + 1) | i < j ∧ D.IsProximate j i} =
      Set.Ioc i
        ⟨i.1 + D.proximateCount i, Nat.lt_succ_of_le (D.add_proximateCount_le_length i)⟩ := by
  ext j
  simp only [Set.mem_Ioc, Fin.lt_def, Fin.le_def]
  change (i.1 < j.1 ∧ D.IsProximate j i) ↔ i.1 < j.1 ∧ j.1 ≤ i.1 + D.proximateCount i
  rw [D.isProximate_iff_le_add_proximateCount hi]
  tauto

/-- For every `i < ℓ`, the exceptional self-intersection weight satisfies `E_i^2 ≤ -2`. -/
theorem exceptionalSelfIntersection_le_neg_two {i : Fin (ℓ + 1)} (hi : i.1 < ℓ) :
    D.exceptionalSelfIntersection i ≤ -2 := by
  have hp := D.one_le_proximateCount hi
  rw [exceptionalSelfIntersection_def]
  omega

private def branchMultiplicityAux : (k : ℕ) → k ≤ ℓ → ℕ
  | 0, _ => 1
  | k + 1, hk =>
    let i : Fin (ℓ + 1) := ⟨ℓ - (k + 1), by omega⟩
    Finset.sum (Finset.univ.filter fun s : Fin (k + 1) ↦
      D.IsProximate ⟨ℓ - s.1, by omega⟩ i)
      (fun s ↦ branchMultiplicityAux s.1 (by omega))
termination_by k => k

/-- Backward-recursive *branch multiplicity* `m_i(D) ∈ ℕ` at vertex `i ∈ Fin (ℓ + 1)`, with
`m_ℓ(D) = 1` and `m_i(D) = ∑_{j →_D i} m_j(D)` for `i < ℓ`. -/
def branchMultiplicity (i : Fin (ℓ + 1)) : ℕ :=
  D.branchMultiplicityAux (ℓ - i.1) (by omega)

/-- Recursive defining equation for `branchMultiplicity`: `1` at the final vertex `i = ℓ`, and the
sum of `m_j(D)` over proximate vertices `j →_D i` for `i < ℓ`. -/
theorem branchMultiplicity_def (i : Fin (ℓ + 1)) :
    D.branchMultiplicity i =
      if i.1 = ℓ then 1
      else ∑ j ∈ Finset.univ.filter (fun j : Fin (ℓ + 1) ↦ D.IsProximate j i),
        D.branchMultiplicity j := by
  split_ifs with hi
  · have hi_eq : i = ⟨ℓ, Nat.lt_succ_self ℓ⟩ := Fin.ext hi
    rw [hi_eq]
    simp [branchMultiplicity, branchMultiplicityAux]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, ℓ - i.1 = k + 1 := ⟨ℓ - i.1 - 1, by omega⟩
    have hk_le : k + 1 ≤ ℓ := by omega
    have hi_eq : i = ⟨ℓ - (k + 1), by omega⟩ := by ext; dsimp; omega
    conv_lhs => rw [branchMultiplicity]
    have haux : D.branchMultiplicityAux (ℓ - i.1) (by omega) =
        D.branchMultiplicityAux (k + 1) hk_le := by congr 1
    rw [haux, branchMultiplicityAux, ← hi_eq]
    refine Finset.sum_bij (fun (s : Fin (k + 1)) _ ↦ (⟨ℓ - s.1, by omega⟩ : Fin (ℓ + 1)))
      (fun s hs ↦ ?_) (fun s₁ _ s₂ _ h ↦ ?_) (fun j hj ↦ ?_) (fun s _ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact hs
    · ext
      have hval : ℓ - s₁.1 = ℓ - s₂.1 := congrArg Fin.val h
      omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hij : i < j := lt_of_isProximate hj
      refine ⟨⟨ℓ - j.1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hj_eq : (⟨ℓ - (ℓ - j.1), by omega⟩ : Fin (ℓ + 1)) = j := by ext; dsimp; omega
        rwa [hj_eq]
      · ext; dsimp; omega
    · dsimp [branchMultiplicity]
      congr 1
      omega

/-- At the final vertex `ℓ`, `m_ℓ(D) = 1`. -/
@[simp, grind =]
theorem branchMultiplicity_last : D.branchMultiplicity ⟨ℓ, Nat.lt_succ_self ℓ⟩ = 1 := by
  rw [branchMultiplicity_def]; simp

/-- For every `i < ℓ`, `m_i(D)` equals the sum of `m_j(D)` over `j →_D i`. -/
theorem branchMultiplicity_eq_sum {i : Fin (ℓ + 1)} (hi : i.1 < ℓ) :
    D.branchMultiplicity i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (ℓ + 1) ↦ D.IsProximate j i),
        D.branchMultiplicity j := by
  rw [branchMultiplicity_def, ite_eq_right (Nat.ne_of_lt hi)]

/-- Every branch multiplicity `m_i(D)` is at least `1`. -/
theorem one_le_branchMultiplicity (i : Fin (ℓ + 1)) :
    1 ≤ D.branchMultiplicity i := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ℓ - i.1 = k := ⟨ℓ - i.1, rfl⟩
  induction k generalizing i with
  | zero =>
    have hi_eq : i = ⟨ℓ, Nat.lt_succ_self ℓ⟩ := by ext; dsimp; omega
    rw [hi_eq, branchMultiplicity_last]
  | succ k ih =>
    have hi : i.1 < ℓ := by omega
    rw [D.branchMultiplicity_eq_sum hi]
    let j : Fin (ℓ + 1) := ⟨i.1 + 1, by omega⟩
    have hj_mem : j ∈ Finset.univ.filter (fun x : Fin (ℓ + 1) ↦ D.IsProximate x i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.isProximate_succ hi⟩
    calc 1 ≤ D.branchMultiplicity j := ih j (by dsimp [j]; omega)
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin (ℓ + 1) ↦ D.IsProximate x i),
            D.branchMultiplicity x := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj_mem

/-- Adjacent monotonicity `m_{i + 1}(D) ≤ m_i(D)` for `i < ℓ`. -/
theorem branchMultiplicity_succ_le {i : Fin (ℓ + 1)} (hi : i.1 < ℓ) :
    D.branchMultiplicity ⟨i.1 + 1, by omega⟩ ≤ D.branchMultiplicity i := by
  rw [D.branchMultiplicity_eq_sum hi]
  refine Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.isProximate_succ hi⟩

/-- Antitone monotonicity of branch multiplicities: `i ≤ j → m_j(D) ≤ m_i(D)`. -/
theorem branchMultiplicity_antitone : Antitone D.branchMultiplicity := by
  intro i j hij
  obtain ⟨d, hd⟩ : ∃ d : ℕ, j.1 = i.1 + d := ⟨j.1 - i.1, by omega⟩
  induction d generalizing j with
  | zero =>
    have hij_eq : i = j := by ext; omega
    rw [hij_eq]
  | succ d ih =>
    let j' : Fin (ℓ + 1) := ⟨i.1 + d, by omega⟩
    have hj'_val : j'.1 = i.1 + d := rfl
    have hj_eq : j = ⟨j'.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hij' : i ≤ j' := Fin.le_def.mpr (Nat.le_add_right i.1 d)
    calc D.branchMultiplicity j
        = D.branchMultiplicity ⟨j'.1 + 1, by omega⟩ := by rw [← hj_eq]
      _ ≤ D.branchMultiplicity j' := D.branchMultiplicity_succ_le (by omega)
      _ ≤ D.branchMultiplicity i := ih hij' rfl

/-- **Casas-Alvero proximity uniqueness**: any sequence `e : Fin (ℓ + 1) → ℕ` with `e_ℓ = 1` and
`e_i = ∑_{j →_D i} e_j` for all `i < ℓ` equals `D.branchMultiplicity`. -/
theorem eq_branchMultiplicity_of_proximity {e : Fin (ℓ + 1) → ℕ}
    (hlast : e ⟨ℓ, Nat.lt_succ_self ℓ⟩ = 1)
    (hsum : ∀ i : Fin (ℓ + 1), i.1 < ℓ →
      e i = ∑ j ∈ Finset.univ.filter (fun j : Fin (ℓ + 1) ↦ D.IsProximate j i), e j) :
    e = D.branchMultiplicity := by
  suffices h : ∀ (k : ℕ) (i : Fin (ℓ + 1)), ℓ - i.1 = k → e i = D.branchMultiplicity i by
    funext i
    exact h (ℓ - i.1) i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i hk
    rcases eq_or_ne k 0 with rfl | hk0
    · have hi_eq : i = ⟨ℓ, Nat.lt_succ_self ℓ⟩ := by ext; dsimp; omega
      rw [hi_eq, hlast, branchMultiplicity_last]
    · have hi : i.1 < ℓ := by omega
      rw [hsum i hi, D.branchMultiplicity_eq_sum hi]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i.1 < j.1 := lt_of_isProximate (Finset.mem_filter.mp hj).2
      exact ih (ℓ - j.1) (by omega) j rfl

/-- The *branch delta invariant* `δ(D) = ∑_{i = 0}^ℓ (m_i(D)).choose 2`. -/
@[expose]
def branchDelta : ℕ :=
  ∑ i : Fin (ℓ + 1), (D.branchMultiplicity i).choose 2

/-- Unfolding equation for the branch `δ`-invariant `δ(D) = ∑_i (m_i(D)).choose 2`. -/
theorem branchDelta_def :
    D.branchDelta = ∑ i : Fin (ℓ + 1), (D.branchMultiplicity i).choose 2 := rfl

/-- *Noether intersection multiplicity* `(D_1 · D_2)_k = ∑_{t = 0}^{k - 1} m_t(D_1) m_t(D_2)` of
two Enriques branch diagrams `D_1, D_2` meeting along a shared stem of contact length `k`. -/
@[expose]
def noetherIntersection {ℓ₁ ℓ₂ : ℕ} (D₁ : EnriquesBranchDiagram ℓ₁)
    (D₂ : EnriquesBranchDiagram ℓ₂) (k : ℕ) (hk₁ : k ≤ ℓ₁ + 1) (hk₂ : k ≤ ℓ₂ + 1) : ℕ :=
  ∑ t : Fin k,
    D₁.branchMultiplicity ⟨t.1, Nat.lt_of_lt_of_le t.2 hk₁⟩ *
      D₂.branchMultiplicity ⟨t.1, Nat.lt_of_lt_of_le t.2 hk₂⟩

/-- Unfolding equation for Noether's intersection multiplicity `noetherIntersection`. -/
theorem noetherIntersection_def {ℓ₁ ℓ₂ : ℕ} (D₁ : EnriquesBranchDiagram ℓ₁)
    (D₂ : EnriquesBranchDiagram ℓ₂) (k : ℕ) (hk₁ : k ≤ ℓ₁ + 1) (hk₂ : k ≤ ℓ₂ + 1) :
    noetherIntersection D₁ D₂ k hk₁ hk₂ =
      ∑ t : Fin k,
        D₁.branchMultiplicity ⟨t.1, Nat.lt_of_lt_of_le t.2 hk₁⟩ *
          D₂.branchMultiplicity ⟨t.1, Nat.lt_of_lt_of_le t.2 hk₂⟩ :=
  rfl

/-- Noether's intersection multiplicity vanishes at contact length `0`. -/
@[simp, grind =]
theorem noetherIntersection_zero {ℓ₁ ℓ₂ : ℕ} (D₁ : EnriquesBranchDiagram ℓ₁)
    (D₂ : EnriquesBranchDiagram ℓ₂) :
    noetherIntersection D₁ D₂ 0 (Nat.zero_le _) (Nat.zero_le _) = 0 := rfl

/-- Symmetry of Noether's intersection multiplicity under swapping the two branches. -/
theorem noetherIntersection_comm {ℓ₁ ℓ₂ : ℕ} (D₁ : EnriquesBranchDiagram ℓ₁)
    (D₂ : EnriquesBranchDiagram ℓ₂) (k : ℕ) (hk₁ : k ≤ ℓ₁ + 1) (hk₂ : k ≤ ℓ₂ + 1) :
    noetherIntersection D₁ D₂ k hk₁ hk₂ = noetherIntersection D₂ D₁ k hk₂ hk₁ := by
  simp only [noetherIntersection_def, mul_comm]

end ProximityAndMultiplicities

section ConcreteBranchDiagrams

/-- Canonical smooth line branch diagram `D_line` of length `1` (`e_0 = curved`), with
multiplicities `(1, 1)` and `δ(D_line) = 0`. -/
def lineDiagram : EnriquesBranchDiagram 1 where
  edges := fun _ ↦ .curved
  length_pos := by decide
  edge_zero := rfl
  edge_last := rfl
  not_curved_of_straightCollinear := fun _ ht _ ↦ absurd ht (by omega)

/-- Every vertex of `lineDiagram` has branch multiplicity `1`. -/
@[simp, grind =]
theorem branchMultiplicity_lineDiagram (i : Fin 2) :
    lineDiagram.branchMultiplicity i = 1 := by
  have heq : (fun _ : Fin 2 ↦ (1 : ℕ)) = lineDiagram.branchMultiplicity :=
    lineDiagram.eq_branchMultiplicity_of_proximity rfl fun j hj ↦ by
      fin_cases j
      · decide
      · exact absurd hj (by decide)
  exact (congrFun heq i).symm

/-- The smooth line Enriques diagram `lineDiagram` has branch `δ`-invariant `0`. -/
@[simp, grind =]
theorem branchDelta_lineDiagram : lineDiagram.branchDelta = 0 := by
  simp [branchDelta_def]

/-- Enriques branch diagram of the semicubical cusp `X_0^2 - X_1^3 = 0` (`ℓ = 3`, edges
`[curved, straightPerpendicular, curved]`), with multiplicities `(2, 1, 1, 1)` and `δ = 1`. -/
def cuspDiagram : EnriquesBranchDiagram 3 where
  edges := ![.curved, .straightPerpendicular, .curved]
  length_pos := by decide
  edge_zero := rfl
  edge_last := rfl
  not_curved_of_straightCollinear := fun t ht h ↦ by
    rcases eq_or_ne t 0 with rfl | ht0; · nomatch h
    have ht1 : t = 1 := by omega
    subst ht1; nomatch h

/-- Enriques branch diagram of the rhamphoid cusp `X_0^2 - X_1^5 = 0` (`ℓ = 4`, edges
`[curved, curved, straightPerpendicular, curved]`), with multiplicities `(2, 2, 1, 1, 1)` and
`δ = 2`. -/
def rhamphoidCuspDiagram : EnriquesBranchDiagram 4 where
  edges := ![.curved, .curved, .straightPerpendicular, .curved]
  length_pos := by decide
  edge_zero := rfl
  edge_last := rfl
  not_curved_of_straightCollinear := fun t ht h ↦ by
    rcases eq_or_ne t 0 with rfl | ht0; · nomatch h
    rcases eq_or_ne t 1 with rfl | ht1; · nomatch h
    have ht2 : t = 2 := by omega
    subst ht2; nomatch h

/-- Enriques branch diagram of the `E_6` branch `X_0^3 - X_1^4 = 0` (`ℓ = 4`, edges
`[curved, straightPerpendicular, straightCollinear, curved]`), with multiplicities
`(3, 1, 1, 1, 1)` and `δ = 3`. -/
def e6Diagram : EnriquesBranchDiagram 4 where
  edges := ![.curved, .straightPerpendicular, .straightCollinear, .curved]
  length_pos := by decide
  edge_zero := rfl
  edge_last := rfl
  not_curved_of_straightCollinear := fun t ht h ↦ by
    rcases eq_or_ne t 0 with rfl | ht0; · nomatch h
    rcases eq_or_ne t 1 with rfl | ht1; · intro h'; nomatch h'
    have ht2 : t = 2 := by omega
    subst ht2; nomatch h

/-- Enriques branch diagram of the `E_8` branch `X_0^3 - X_1^5 = 0` (`ℓ = 4`, edges
`[curved, straightPerpendicular, straightPerpendicular, curved]`), with multiplicities
`(3, 2, 1, 1, 1)` and `δ = 4`. -/
def e8Diagram : EnriquesBranchDiagram 4 where
  edges := ![.curved, .straightPerpendicular, .straightPerpendicular, .curved]
  length_pos := by decide
  edge_zero := rfl
  edge_last := rfl
  not_curved_of_straightCollinear := fun t ht h ↦ by
    rcases eq_or_ne t 0 with rfl | ht0; · nomatch h
    rcases eq_or_ne t 1 with rfl | ht1; · nomatch h
    have ht2 : t = 2 := by omega
    subst ht2; nomatch h

/-- Distinctness of `rhamphoidCuspDiagram` and `e6Diagram` witnesses `[Nontrivial]` on
`EnriquesBranchDiagram 4`. -/
scoped instance instNontrivialEnriquesBranchDiagramFour : Nontrivial (EnriquesBranchDiagram 4) := by
  refine ⟨⟨rhamphoidCuspDiagram, e6Diagram, fun h ↦ ?_⟩⟩
  have h1 : rhamphoidCuspDiagram.edges 1 = e6Diagram.edges 1 :=
    congrFun (congrArg EnriquesBranchDiagram.edges h) 1
  nomatch h1

private lemma branchMultiplicity_cuspDiagram_eq :
    cuspDiagram.branchMultiplicity = ![2, 1, 1, 1] :=
  (cuspDiagram.eq_branchMultiplicity_of_proximity rfl fun i hi ↦ by
    fin_cases i <;> first | decide | exact absurd hi (by decide)).symm

private lemma branchMultiplicity_rhamphoidCuspDiagram_eq :
    rhamphoidCuspDiagram.branchMultiplicity = ![2, 2, 1, 1, 1] :=
  (rhamphoidCuspDiagram.eq_branchMultiplicity_of_proximity rfl fun i hi ↦ by
    fin_cases i <;> first | decide | exact absurd hi (by decide)).symm

private lemma branchMultiplicity_e6Diagram_eq :
    e6Diagram.branchMultiplicity = ![3, 1, 1, 1, 1] :=
  (e6Diagram.eq_branchMultiplicity_of_proximity rfl fun i hi ↦ by
    fin_cases i <;> first | decide | exact absurd hi (by decide)).symm

private lemma branchMultiplicity_e8Diagram_eq :
    e8Diagram.branchMultiplicity = ![3, 2, 1, 1, 1] :=
  (e8Diagram.eq_branchMultiplicity_of_proximity rfl fun i hi ↦ by
    fin_cases i <;> first | decide | exact absurd hi (by decide)).symm

/-- The semicubical cusp Enriques diagram has branch `δ`-invariant `1`. -/
@[simp, grind =]
theorem branchDelta_cuspDiagram : cuspDiagram.branchDelta = 1 := by
  rw [branchDelta_def, branchMultiplicity_cuspDiagram_eq]; decide

/-- The rhamphoid cusp Enriques diagram has branch `δ`-invariant `2`. -/
@[simp, grind =]
theorem branchDelta_rhamphoidCuspDiagram : rhamphoidCuspDiagram.branchDelta = 2 := by
  rw [branchDelta_def, branchMultiplicity_rhamphoidCuspDiagram_eq]; decide

/-- The `E_6` Enriques diagram has branch `δ`-invariant `3`. -/
@[simp, grind =]
theorem branchDelta_e6Diagram : e6Diagram.branchDelta = 3 := by
  rw [branchDelta_def, branchMultiplicity_e6Diagram_eq]; decide

/-- The `E_8` Enriques diagram has branch `δ`-invariant `4`. -/
@[simp, grind =]
theorem branchDelta_e8Diagram : e8Diagram.branchDelta = 4 := by
  rw [branchDelta_def, branchMultiplicity_e8Diagram_eq]; decide

/-- Extended smooth tangent-line Enriques diagram of arbitrary length `ℓ ≥ 1` (`all curved`),
having multiplicity `1` at every vertex so contact of length `k` with `D` tests tangent
intersection along `k` shared blowup centers. -/
def extendedLineDiagram (ℓ : ℕ) (hℓ : 0 < ℓ) : EnriquesBranchDiagram ℓ where
  edges := fun _ ↦ .curved
  length_pos := hℓ
  edge_zero := rfl
  edge_last := rfl
  not_curved_of_straightCollinear := fun _ _ h ↦ nomatch h

/-- Every vertex of `extendedLineDiagram ℓ hℓ` has branch multiplicity `1`. -/
@[simp, grind =]
theorem branchMultiplicity_extendedLineDiagram (ℓ : ℕ) (hℓ : 0 < ℓ) (i : Fin (ℓ + 1)) :
    (extendedLineDiagram ℓ hℓ).branchMultiplicity i = 1 := by
  have heq : (fun _ : Fin (ℓ + 1) ↦ (1 : ℕ)) = (extendedLineDiagram ℓ hℓ).branchMultiplicity := by
    refine (extendedLineDiagram ℓ hℓ).eq_branchMultiplicity_of_proximity rfl fun j hj ↦ ?_
    have hfilt : (Finset.univ.filter fun x : Fin (ℓ + 1) ↦
        (extendedLineDiagram ℓ hℓ).IsProximate x j) = {⟨j.1 + 1, by omega⟩} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      refine ⟨fun hprox ↦ ?_, fun hx ↦ Or.inl hx⟩
      rcases hprox with h1 | ⟨hgt, he, -⟩ | ⟨_, hgt, _, hsat⟩
      · exact h1
      · nomatch he
      · exfalso
        exact hsat.2.2 ⟨j.1 + 1, by omega⟩ rfl hgt rfl
    rw [hfilt, Finset.sum_singleton]
  exact (congrFun heq i).symm

/-- Positive and negative satellite-chain witnesses on `e6Diagram`: `[2, 3]` is a non-degenerate
satellite chain (`e_2 = straightCollinear`), whereas `[0, 1]` is not (`e_0 = curved`). -/
theorem isSatelliteChain_e6Diagram_two_three_and_not_zero_one :
    e6Diagram.IsSatelliteChain 2 3 ∧ ¬ e6Diagram.IsSatelliteChain 0 1 := by decide

/-- Positive and negative proximity witnesses on `e6Diagram`: vertex `3` is proximate to vertex `0`
(`3 → 0` via satellite chain `[2, 3]`), whereas vertex `4` is not proximate to vertex `0`. -/
theorem isProximate_e6Diagram_three_zero_and_not_four_zero :
    e6Diagram.IsProximate 3 0 ∧ ¬ e6Diagram.IsProximate 4 0 := by decide

end ConcreteBranchDiagrams

end EnriquesBranchDiagram

section MultiBranchEnriquesTree

/-- A *multi-branch Enriques tree* gluing an indexed family `(branch b)_{b : B}` of Enriques branch
diagrams along shared initial stems of pairwise contact lengths `contactLength b₁ b₂` (with
`contactLength b b = stemLength b + 1`). -/
structure EnriquesTree (B : Type*) where
  /-- Stem length `ℓ_b` of branch `b`. -/
  stemLength : B → ℕ
  /-- Enriques branch diagram `D_b` of branch `b`. -/
  branch : (b : B) → EnriquesBranchDiagram (stemLength b)
  /-- Pairwise contact length `k(b₁, b₂)` along which distinct branches `b₁, b₂` agree. -/
  contactLength : B → B → ℕ
  /-- Contact length is symmetric. -/
  contactLength_symm : ∀ b₁ b₂, contactLength b₁ b₂ = contactLength b₂ b₁
  /-- Self-contact covers all `ℓ_b + 1` vertices of branch `b`. -/
  contactLength_self : ∀ b, contactLength b b = stemLength b + 1
  /-- Contact length never exceeds the vertex count `ℓ_{b₁} + 1` of the first branch. -/
  contactLength_le_left : ∀ b₁ b₂, contactLength b₁ b₂ ≤ stemLength b₁ + 1
  /-- Ultrametric stem-sharing law: `min(k(b₁, b₂), k(b₂, b₃)) ≤ k(b₁, b₃)`. -/
  min_contactLength_le :
    ∀ b₁ b₂ b₃, min (contactLength b₁ b₂) (contactLength b₂ b₃) ≤ contactLength b₁ b₃
  /-- Glued initial edges agree below `contactLength b₁ b₂ - 1`. -/
  edges_eq_of_lt_contactLength :
    ∀ {b₁ b₂ : B} (t : ℕ) (ht₁ : t < stemLength b₁) (ht₂ : t < stemLength b₂),
      t + 1 < contactLength b₁ b₂ →
        (branch b₁).edges ⟨t, ht₁⟩ = (branch b₂).edges ⟨t, ht₂⟩

namespace EnriquesTree

variable {B : Type*} (T : EnriquesTree B)

/-- Contact length never exceeds the vertex count `ℓ_{b₂} + 1` of the second branch. -/
theorem contactLength_le_right (b₁ b₂ : B) : T.contactLength b₁ b₂ ≤ T.stemLength b₂ + 1 :=
  T.contactLength_symm b₁ b₂ ▸ T.contactLength_le_left b₂ b₁

/-- Unbundled branch-vertex pair `(b, i)` prior to stem gluing. -/
abbrev RawVertex : Type _ := Σ b : B, Fin (T.stemLength b + 1)

/-- Two raw vertices `(b₁, i₁)` and `(b₂, i₂)` represent the same infinitely near point if they lie
at the same blowup depth `i₁ = i₂ < k(b₁, b₂)`. -/
def StemRel (u v : T.RawVertex) : Prop :=
  u.2.1 = v.2.1 ∧ u.2.1 < T.contactLength u.1 v.1

/-- Unfolding characterization of `T.StemRel u v` by equal blowup depth below `contactLength`. -/
@[grind =]
theorem stemRel_iff (u v : T.RawVertex) :
    T.StemRel u v ↔ u.2.1 = v.2.1 ∧ u.2.1 < T.contactLength u.1 v.1 := Iff.rfl

/-- Decidability of `StemRel`. -/
instance instDecidableRelStemRel : DecidableRel T.StemRel :=
  fun u v ↦ decidable_of_iff' _ (T.stemRel_iff u v)

/-- `StemRel` is an equivalence relation thanks to the ultrametric stem-sharing law. -/
def stemSetoid : Setoid T.RawVertex where
  r := T.StemRel
  iseqv :=
    { refl := fun u ↦ ⟨rfl, by rw [T.contactLength_self]; exact u.2.2⟩
      symm := fun {u v} ⟨heq, hlt⟩ ↦ ⟨heq.symm, by rw [T.contactLength_symm, ← heq]; exact hlt⟩
      trans := fun {u v w} ⟨h1, hlt1⟩ ⟨h2, hlt2⟩ ↦
        ⟨h1.trans h2, lt_of_lt_of_le (lt_min hlt1 (h1 ▸ hlt2)) (T.min_contactLength_le _ _ _)⟩ }

/-- Underlying equivalence relation of `T.stemSetoid` is `T.StemRel`. -/
theorem stemSetoid_rel_iff (u v : T.RawVertex) :
    T.stemSetoid.r u v ↔ T.StemRel u v := Iff.rfl

/-- The glued vertex type of the multi-branch Enriques tree `T`. -/
@[expose]
def TreeVertex : Type _ := Quotient T.stemSetoid

/-- Canonical projection sending vertex `i` of branch `b` into `T.TreeVertex`. -/
def mkTreeVertex (b : B) (i : Fin (T.stemLength b + 1)) : T.TreeVertex :=
  Quotient.mk T.stemSetoid ⟨b, i⟩

/-- Unfolding equation for `mkTreeVertex` as `Quotient.mk T.stemSetoid ⟨b, i⟩`. -/
theorem mkTreeVertex_def (b : B) (i : Fin (T.stemLength b + 1)) :
    T.mkTreeVertex b i = Quotient.mk T.stemSetoid ⟨b, i⟩ := by
  rw [mkTreeVertex]

/-- Two branch vertices map to the same glued vertex in `T.TreeVertex` if and only if they have
the same blowup depth strictly below `T.contactLength b₁ b₂`. -/
@[grind =]
theorem mkTreeVertex_eq_iff {b₁ b₂ : B} {i₁ : Fin (T.stemLength b₁ + 1)}
    {i₂ : Fin (T.stemLength b₂ + 1)} :
    T.mkTreeVertex b₁ i₁ = T.mkTreeVertex b₂ i₂ ↔
      i₁.1 = i₂.1 ∧ i₁.1 < T.contactLength b₁ b₂ :=
  Quotient.eq

/-- Projection `mkTreeVertex b` is injective on each individual branch `b`. -/
theorem mkTreeVertex_injective (b : B) : Function.Injective (T.mkTreeVertex b) :=
  fun _ _ h ↦ Fin.ext (T.mkTreeVertex_eq_iff.mp h).1

/-- Injectivity characterization along a fixed branch `b`:
`T.mkTreeVertex b i₁ = T.mkTreeVertex b i₂` holds if and only if `i₁ = i₂`. -/
@[simp]
theorem mkTreeVertex_inj {b : B} {i₁ i₂ : Fin (T.stemLength b + 1)} :
    T.mkTreeVertex b i₁ = T.mkTreeVertex b i₂ ↔ i₁ = i₂ :=
  (T.mkTreeVertex_injective b).eq_iff

/-- Finite vertex type instance on `T.TreeVertex` when `B` is finite. -/
noncomputable instance instFintypeTreeVertex [Fintype B] : Fintype T.TreeVertex := by
  classical exact Quotient.fintype T.stemSetoid

/-- Multiplicity `m_v(D_b)` of branch `b` at a glued tree vertex `v ∈ T.TreeVertex`: equal to
`(T.branch b).branchMultiplicity i` if `v = mkTreeVertex b i`, and `0` otherwise. -/
noncomputable def vertexMultiplicity (b : B) (v : T.TreeVertex) : ℕ := by
  classical
  exact if h : ∃ i : Fin (T.stemLength b + 1), T.mkTreeVertex b i = v
    then (T.branch b).branchMultiplicity h.choose
    else 0

/-- Unfolding equation for `vertexMultiplicity` via classical case split on membership in the
image of `T.mkTreeVertex b`. -/
theorem vertexMultiplicity_def (b : B) (v : T.TreeVertex) :
    T.vertexMultiplicity b v =
      (by classical
        exact if h : ∃ i : Fin (T.stemLength b + 1), T.mkTreeVertex b i = v
          then (T.branch b).branchMultiplicity h.choose
          else 0) := by
  rw [vertexMultiplicity]

/-- Along branch `b` itself, `vertexMultiplicity b (mkTreeVertex b i) = m_i(D_b)`. -/
@[simp, grind =]
theorem vertexMultiplicity_mkTreeVertex_self (b : B) (i : Fin (T.stemLength b + 1)) :
    T.vertexMultiplicity b (T.mkTreeVertex b i) = (T.branch b).branchMultiplicity i := by
  have hex : ∃ j : Fin (T.stemLength b + 1), T.mkTreeVertex b j = T.mkTreeVertex b i := ⟨i, rfl⟩
  rw [vertexMultiplicity_def, dite_eq_left hex, T.mkTreeVertex_injective b hex.choose_spec]

/-- Outside the image of branch `b`, `vertexMultiplicity b v = 0`. -/
theorem vertexMultiplicity_eq_zero_of_forall_ne (b : B) (v : T.TreeVertex)
    (h : ∀ i : Fin (T.stemLength b + 1), T.mkTreeVertex b i ≠ v) :
    T.vertexMultiplicity b v = 0 := by
  have hnot : ¬ ∃ i : Fin (T.stemLength b + 1), T.mkTreeVertex b i = v :=
    fun ⟨i, hi⟩ ↦ h i hi
  rw [vertexMultiplicity_def, dite_eq_right hnot]

/-- Across two branches `b₁, b₂`, `vertexMultiplicity b₂ (mkTreeVertex b₁ i)` equals `m_i(D_{b₂})`
for `i < k(b₁, b₂)` and `0` for `i ≥ k(b₁, b₂)`. -/
theorem vertexMultiplicity_mkTreeVertex (b₁ b₂ : B) (i : Fin (T.stemLength b₁ + 1)) :
    T.vertexMultiplicity b₂ (T.mkTreeVertex b₁ i) =
      if hlt : i.1 < T.contactLength b₁ b₂ then
        (T.branch b₂).branchMultiplicity
          ⟨i.1, Nat.lt_of_lt_of_le hlt (T.contactLength_le_right b₁ b₂)⟩
      else 0 := by
  split_ifs with hlt
  · let j : Fin (T.stemLength b₂ + 1) :=
      ⟨i.1, Nat.lt_of_lt_of_le hlt (T.contactLength_le_right b₁ b₂)⟩
    have hEq : T.mkTreeVertex b₁ i = T.mkTreeVertex b₂ j :=
      T.mkTreeVertex_eq_iff.mpr ⟨rfl, hlt⟩
    rw [hEq, T.vertexMultiplicity_mkTreeVertex_self]
  · refine T.vertexMultiplicity_eq_zero_of_forall_ne b₂ _ fun j hj ↦ hlt ?_
    obtain ⟨heq, hlt'⟩ := T.mkTreeVertex_eq_iff.mp hj.symm
    omega

/-- **Noether's multi-branch Enriques tree formula**: for any finite branch index type `B` and
any branches `b₁, b₂ : B` (in particular `b₁ ≠ b₂`), summing `m_v(D_{b₁}) * m_v(D_{b₂})` over all
glued tree vertices `v ∈ T.TreeVertex` equals Noether's formula
`∑_{t = 0}^{k(b₁, b₂) - 1} m_t(D_{b₁}) m_t(D_{b₂})`. -/
theorem sum_vertexMultiplicity_mul_eq_noetherIntersection [Fintype B] (b₁ b₂ : B) :
    (∑ v : T.TreeVertex, T.vertexMultiplicity b₁ v * T.vertexMultiplicity b₂ v) =
      EnriquesBranchDiagram.noetherIntersection (T.branch b₁) (T.branch b₂)
        (T.contactLength b₁ b₂) (T.contactLength_le_left b₁ b₂)
        (T.contactLength_le_right b₁ b₂) := by
  classical
  let img := Finset.univ.image (T.mkTreeVertex b₁)
  have hsum_img :
      (∑ v : T.TreeVertex, T.vertexMultiplicity b₁ v * T.vertexMultiplicity b₂ v) =
        ∑ v ∈ img, T.vertexMultiplicity b₁ v * T.vertexMultiplicity b₂ v := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
    have hall : ∀ i : Fin (T.stemLength b₁ + 1), T.mkTreeVertex b₁ i ≠ v := fun i hi ↦
      hv (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    rw [T.vertexMultiplicity_eq_zero_of_forall_ne b₁ v hall, zero_mul]
  rw [hsum_img, Finset.sum_image (fun i _ j _ hij ↦ T.mkTreeVertex_injective b₁ hij)]
  simp only [T.vertexMultiplicity_mkTreeVertex_self, T.vertexMultiplicity_mkTreeVertex]
  let k := T.contactLength b₁ b₂
  have hk₁ : k ≤ T.stemLength b₁ + 1 := T.contactLength_le_left b₁ b₂
  have hk₂ : k ≤ T.stemLength b₂ + 1 := T.contactLength_le_right b₁ b₂
  let emb : Fin k → Fin (T.stemLength b₁ + 1) := fun t ↦ ⟨t.1, Nat.lt_of_lt_of_le t.2 hk₁⟩
  have hemb_inj : ∀ a ∈ (Finset.univ : Finset (Fin k)), ∀ b ∈ (Finset.univ : Finset (Fin k)),
      emb a = emb b → a = b := fun _ _ _ _ h ↦ Fin.ext (by simpa [emb] using congrArg Fin.val h)
  rw [EnriquesBranchDiagram.noetherIntersection_def]
  calc
    (∑ i : Fin (T.stemLength b₁ + 1),
        (T.branch b₁).branchMultiplicity i *
          if hlt : i.1 < k then
            (T.branch b₂).branchMultiplicity ⟨i.1, Nat.lt_of_lt_of_le hlt hk₂⟩
          else 0)
      = ∑ i ∈ Finset.univ.image emb,
          (T.branch b₁).branchMultiplicity i *
            if hlt : i.1 < k then
              (T.branch b₂).branchMultiplicity ⟨i.1, Nat.lt_of_lt_of_le hlt hk₂⟩
            else 0 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        have hnot : ¬ i.1 < k := fun hlt ↦
          hi (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, rfl⟩)
        simp [hnot]
    _ = ∑ t : Fin k,
          (T.branch b₁).branchMultiplicity (emb t) *
            (T.branch b₂).branchMultiplicity ⟨t.1, Nat.lt_of_lt_of_le t.2 hk₂⟩ := by
        rw [Finset.sum_image hemb_inj]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hlt : (emb t).1 < k := t.2
        simp [emb, hlt]

/-- Explicit two-branch `EnriquesTree` pairing any branch diagram `D` of length `ℓ` with the smooth
tangent-line branch `extendedLineDiagram ℓ D.length_pos` along contact length `k` satisfying
`0 < k`, `k ≤ 2`, and `k ≤ ℓ + 1`. -/
def twoBranchWithLine {ℓ : ℕ} (D : EnriquesBranchDiagram ℓ) (k : ℕ) (hkpos : 0 < k)
    (hkle : k ≤ 2) (hkℓ : k ≤ ℓ + 1) : EnriquesTree (Fin 2) where
  stemLength := ![ℓ, ℓ]
  branch := fun b ↦
    match b with
    | ⟨0, _⟩ => D
    | ⟨1, _⟩ => EnriquesBranchDiagram.extendedLineDiagram ℓ D.length_pos
  contactLength := fun b₁ b₂ ↦ if b₁ = b₂ then ℓ + 1 else k
  contactLength_symm := fun b₁ b₂ ↦ by by_cases h : b₁ = b₂ <;> simp [h, eq_comm]
  contactLength_self := fun b ↦ by fin_cases b <;> rfl
  contactLength_le_left := fun b₁ b₂ ↦ by fin_cases b₁ <;> fin_cases b₂ <;> dsimp <;> omega
  min_contactLength_le := fun b₁ b₂ b₃ ↦ by
    fin_cases b₁ <;> fin_cases b₂ <;> fin_cases b₃ <;> dsimp <;> omega
  edges_eq_of_lt_contactLength := fun {b₁ b₂} t ht₁ ht₂ hlt ↦ by
    by_cases hb : b₁ = b₂
    · subst hb; rfl
    · simp only [hb, ↓reduceIte] at hlt
      have ht0 : t = 0 := by omega
      subst ht0
      fin_cases b₁ <;> fin_cases b₂
      · exact (hb rfl).elim
      · exact D.edge_zero
      · exact D.edge_zero.symm
      · exact (hb rfl).elim

/-- Distinct contact lengths (`1 ≠ 2`) along `cuspDiagram` witness `[Nontrivial]` on
`EnriquesTree (Fin 2)`. -/
scoped instance instNontrivialEnriquesTreeFinTwo : Nontrivial (EnriquesTree (Fin 2)) := by
  refine ⟨⟨twoBranchWithLine EnriquesBranchDiagram.cuspDiagram 1 (by decide) (by decide)
      (by decide),
    twoBranchWithLine EnriquesBranchDiagram.cuspDiagram 2 (by decide) (by decide)
      (by decide), fun h ↦ ?_⟩⟩
  have hc := congrFun (congrFun (congrArg EnriquesTree.contactLength h) 0) 1
  exact absurd hc (by decide)

/-- Positive and negative `StemRel` witnesses on `twoBranchWithLine cuspDiagram 2`: raw vertices
`(0, 1)` and `(1, 1)` are glued (`1 < 2`), whereas `(0, 2)` and `(1, 2)` are not (`¬ 2 < 2`). -/
theorem stemRel_twoBranchWithLine_cusp_witness :
    (twoBranchWithLine EnriquesBranchDiagram.cuspDiagram 2
        (by decide) (by decide) (by decide)).StemRel
      ⟨0, ⟨1, by decide⟩⟩ ⟨1, ⟨1, by decide⟩⟩ ∧
    ¬ (twoBranchWithLine EnriquesBranchDiagram.cuspDiagram 2
        (by decide) (by decide) (by decide)).StemRel
      ⟨0, ⟨2, by decide⟩⟩ ⟨1, ⟨2, by decide⟩⟩ := by
  decide

end EnriquesTree

end MultiBranchEnriquesTree

section PlaneBranchTangentColength

/-- Pullback `k`-algebra homomorphism `MvPolynomial (Fin 2) k →ₐ[k] k[X]` of the plane branch
parametrization `Spec(k[X]) ⟶ 𝔸²_k` sending `(X_0, X_1) ↦ (p_0(X), p_1(X))`. -/
@[expose]
noncomputable def planeBranchPullback (k : Type*) [CommRing k] (p₀ p₁ : k[X]) :
    MvPolynomial (Fin 2) k →ₐ[k] k[X] :=
  MvPolynomial.aeval ![p₀, p₁]

/-- Unfolding equation for `planeBranchPullback` as `MvPolynomial.aeval ![p₀, p₁]`. -/
theorem planeBranchPullback_def (k : Type*) [CommRing k] (p₀ p₁ : k[X]) :
    planeBranchPullback k p₀ p₁ = MvPolynomial.aeval ![p₀, p₁] := rfl

/-- The pullback `planeBranchPullback k p₀ p₁` maps the first coordinate `X 0` to `p₀`. -/
@[simp, grind =]
theorem planeBranchPullback_X_zero (k : Type*) [CommRing k] (p₀ p₁ : k[X]) :
    planeBranchPullback k p₀ p₁ (MvPolynomial.X 0) = p₀ := by simp [planeBranchPullback_def]

/-- The pullback `planeBranchPullback k p₀ p₁` maps the second coordinate `X 1` to `p₁`. -/
@[simp, grind =]
theorem planeBranchPullback_X_one (k : Type*) [CommRing k] (p₀ p₁ : k[X]) :
    planeBranchPullback k p₀ p₁ (MvPolynomial.X 1) = p₁ := by simp [planeBranchPullback_def]

/-- Algebraic intersection colength `dim_k (k[X] ⧸ ⟨γ*(X_0)⟩)` of a parametrized plane branch
`(p_0(X), p_1(X))` with the coordinate tangent line `X_0 = 0`. -/
@[expose]
noncomputable def planeBranchTangentColength (k : Type*) [Field k] (p₀ p₁ : k[X]) : ℕ :=
  Module.finrank k (k[X] ⧸ Ideal.span {planeBranchPullback k p₀ p₁ (MvPolynomial.X 0)})

/-- Unfolding equation for `planeBranchTangentColength` as the `k`-dimension of
`k[X] ⧸ ⟨γ*(X_0)⟩`. -/
theorem planeBranchTangentColength_def (k : Type*) [Field k] (p₀ p₁ : k[X]) :
    planeBranchTangentColength k p₀ p₁ =
      Module.finrank k (k[X] ⧸ Ideal.span {planeBranchPullback k p₀ p₁ (MvPolynomial.X 0)}) := rfl

/-- For any monomial parametrization `(X^a, X^b)` over a field `k`, the tangent-line intersection
colength `dim_k(k[X] ⧸ ⟨X^a⟩)` equals `a` (with `k[X] ⧸ ⟨X^a⟩` finite and free over `k`). -/
@[simp, grind =]
theorem planeBranchTangentColength_monomial_eq (k : Type*) [Field k] (a b : ℕ) :
    planeBranchTangentColength k ((X : k[X]) ^ a) ((X : k[X]) ^ b) = a := by
  rw [planeBranchTangentColength_def, planeBranchPullback_X_zero]
  have hmon : ((X : k[X]) ^ a).Monic := monic_X_pow a
  change Module.finrank k (AdjoinRoot ((X : k[X]) ^ a)) = a
  rw [(AdjoinRoot.powerBasis' hmon).finrank, AdjoinRoot.powerBasis'_dim, natDegree_X_pow]

/-- The parametrization `(X^3, X^2)` lies on the semicubical cusp `X_0^2 - X_1^3 = 0`, and its
tangent-line colength with `X_0 = 0` equals Noether's Enriques intersection multiplicity `3`. -/
theorem planeBranchTangentColength_cusp_eq_noetherIntersection (k : Type*) [Field k] :
    planeBranchPullback k (X ^ 3) (X ^ 2) (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3) = 0 ∧
      planeBranchTangentColength k (X ^ 3) (X ^ 2) =
        EnriquesBranchDiagram.noetherIntersection EnriquesBranchDiagram.cuspDiagram
          (EnriquesBranchDiagram.extendedLineDiagram 3 (by decide)) 2 (by decide) (by decide) ∧
      planeBranchTangentColength k (X ^ 3) (X ^ 2) = 3 := by
  refine ⟨by simp [planeBranchPullback_def]; ring, ?_, by simp⟩
  rw [planeBranchTangentColength_monomial_eq, EnriquesBranchDiagram.noetherIntersection_def,
    EnriquesBranchDiagram.branchMultiplicity_cuspDiagram_eq]
  simp only [EnriquesBranchDiagram.branchMultiplicity_extendedLineDiagram]
  decide

/-- The parametrization `(X^5, X^2)` lies on the rhamphoid cusp `X_0^2 - X_1^5 = 0`, and its
tangent-line colength with `X_0 = 0` equals Noether's Enriques intersection multiplicity `5`. -/
theorem planeBranchTangentColength_rhamphoidCusp_eq_noetherIntersection (k : Type*) [Field k] :
    planeBranchPullback k (X ^ 5) (X ^ 2) (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 5) = 0 ∧
      planeBranchTangentColength k (X ^ 5) (X ^ 2) =
        EnriquesBranchDiagram.noetherIntersection EnriquesBranchDiagram.rhamphoidCuspDiagram
          (EnriquesBranchDiagram.extendedLineDiagram 4 (by decide)) 3 (by decide) (by decide) ∧
      planeBranchTangentColength k (X ^ 5) (X ^ 2) = 5 := by
  refine ⟨by simp [planeBranchPullback_def]; ring, ?_, by simp⟩
  rw [planeBranchTangentColength_monomial_eq, EnriquesBranchDiagram.noetherIntersection_def,
    EnriquesBranchDiagram.branchMultiplicity_rhamphoidCuspDiagram_eq]
  simp only [EnriquesBranchDiagram.branchMultiplicity_extendedLineDiagram]
  decide

/-- The parametrization `(X^4, X^3)` lies on the `E_6` curve `X_0^3 - X_1^4 = 0`, and its
tangent-line colength with `X_0 = 0` equals Noether's Enriques intersection multiplicity `4`. -/
theorem planeBranchTangentColength_e6_eq_noetherIntersection (k : Type*) [Field k] :
    planeBranchPullback k (X ^ 4) (X ^ 3) (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1 ^ 4) = 0 ∧
      planeBranchTangentColength k (X ^ 4) (X ^ 3) =
        EnriquesBranchDiagram.noetherIntersection EnriquesBranchDiagram.e6Diagram
          (EnriquesBranchDiagram.extendedLineDiagram 4 (by decide)) 2 (by decide) (by decide) ∧
      planeBranchTangentColength k (X ^ 4) (X ^ 3) = 4 := by
  refine ⟨by simp [planeBranchPullback_def]; ring, ?_, by simp⟩
  rw [planeBranchTangentColength_monomial_eq, EnriquesBranchDiagram.noetherIntersection_def,
    EnriquesBranchDiagram.branchMultiplicity_e6Diagram_eq]
  simp only [EnriquesBranchDiagram.branchMultiplicity_extendedLineDiagram]
  decide

/-- The parametrization `(X^5, X^3)` lies on the `E_8` curve `X_0^3 - X_1^5 = 0`, and its
tangent-line colength with `X_0 = 0` equals Noether's Enriques intersection multiplicity `5`. -/
theorem planeBranchTangentColength_e8_eq_noetherIntersection (k : Type*) [Field k] :
    planeBranchPullback k (X ^ 5) (X ^ 3) (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1 ^ 5) = 0 ∧
      planeBranchTangentColength k (X ^ 5) (X ^ 3) =
        EnriquesBranchDiagram.noetherIntersection EnriquesBranchDiagram.e8Diagram
          (EnriquesBranchDiagram.extendedLineDiagram 4 (by decide)) 2 (by decide) (by decide) ∧
      planeBranchTangentColength k (X ^ 5) (X ^ 3) = 5 := by
  refine ⟨by simp [planeBranchPullback_def]; ring, ?_, by simp⟩
  rw [planeBranchTangentColength_monomial_eq, EnriquesBranchDiagram.noetherIntersection_def,
    EnriquesBranchDiagram.branchMultiplicity_e8Diagram_eq]
  simp only [EnriquesBranchDiagram.branchMultiplicity_extendedLineDiagram]
  decide

end PlaneBranchTangentColength

end AlgebraicGeometry
