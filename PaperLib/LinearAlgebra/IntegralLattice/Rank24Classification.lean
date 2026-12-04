module

public import PaperLib.LinearAlgebra.IntegralLattice.DualScaling
public import PaperLib.LinearAlgebra.IntegralLattice.LeechDeepHole
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Niemeier
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.ReferenceLattices
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Basic

import PaperLib.LinearAlgebra.IntegralLattice.DeepHole.AlcoveRigidity
import PaperLib.LinearAlgebra.IntegralLattice.DeepHole.CoveringRadius
import PaperLib.LinearAlgebra.IntegralLattice.DeepHole.Witnesses
import PaperLib.LinearAlgebra.IntegralLattice.Niemeier.GlueUniquenessComposite
import PaperLib.LinearAlgebra.IntegralLattice.Niemeier.GlueUniquenessGolay
import PaperLib.LinearAlgebra.IntegralLattice.Niemeier.GlueUniquenessSmall
import PaperLib.LinearAlgebra.IntegralLattice.Niemeier.LeechUniqueness
import PaperLib.LinearAlgebra.IntegralLattice.Niemeier.RootSystemClassification
import PaperLib.LinearAlgebra.IntegralLattice.Niemeier.VenkovDesign
import Mathlib.Tactic.NormNum
import PaperLib.Meta.Megatheorem

/-!
# Classification of Rank-24 Even Unimodular Lattices, Leech Deep Holes, and Conway Classes

This module develops (under standard Lean axioms) definitions, witnesses, the full unconditional
proofs of Niemeier's classification of rank-24 even unimodular lattices and the
Conway–Parker–Sloane classification of deep holes of the Leech lattice, and the canonical
missing-pillar `megatheorem` specification for Conway classes of fixed-point rank `≥ 4` around
`TauCeti.leechLattice` and the 24 Niemeier lattices (all declarations live in
`PaperLib.LinearAlgebra.IntegralLattice.Rank24Classification`):

1. **Niemeier lattices
   (`PaperLib.LinearAlgebra.IntegralLattice.Rank24Classification.IsNiemeierLattice`)**: positive
   definite, even, unimodular integral lattices of rank `24`, with isometry invariance, (under
   standard Lean axioms) membership for `TauCeti.leechLattice` and all `23`
   `TauCeti.RootfulNiemeierType` lattices, pairwise separation between `leechLattice` and rootful
   Niemeier lattices, sharpness under standard Lean axioms counterexamples (`unitLattice (Fin 24)`
   dropping evenness; `(2 : ℤ) • leechLattice` dropping unimodularity), and the unconditional proof
   under standard Lean axioms of **Niemeier's classification theorem**
   (`PaperLib.LinearAlgebra.IntegralLattice.Rank24Classification.niemeier_classification_rank24` and
   `Rank24Classification.niemeier_classification_rank24_niemeierType`), assembling Venkov's 2-design
   identity, ADE root-system classification, Conway's Leech-lattice uniqueness, and glue-code
   uniqueness across all `23` rootful types.
2. **Conway–Parker–Sloane classification of deep holes of the Leech lattice
   (`Rank24Classification.conway_parker_sloane_leech_deepHoles`)**: proved unconditionally under
   standard Lean axioms by assembling the covering-radius bound `ρ(Λ) = √2` (via Golay covering
   and induced affine Coxeter–Dynkin diagrams), Borcherds–Conway–Parker–Sloane Weyl alcove
   rigidity for Kneser vector neighbors `Λ^{[w]}`, and explicit certified deep-hole witnesses for
   all `23` rootful Niemeier types.
3. **Conway frame shapes of fixed-point rank `≥ 4`
   (`PaperLib.LinearAlgebra.IntegralLattice.Rank24Classification.MatchesLeechIsometry`,
   `PaperLib.LinearAlgebra.IntegralLattice.Rank24Classification.IsLeechRankGe4`,
   `PaperLib.LinearAlgebra.IntegralLattice.Rank24Classification.IsLeechP0`)**: all `42` frame
   shapes of `Co₀ = O(Λ)` (`1A` plus the `41` nontrivial classes with `rk(Λ^τ) ≥ 4`, Kondo 1985,
   Table I), the `11` classes of `P₀`, and verification under standard Lean axioms on `1A` and
   inclusion `IsLeechP0 → IsLeechRankGe4`, together with the canonical `megatheorem` pillar
   `PaperLib.LinearAlgebra.IntegralLattice.Rank24Classification.conway_co0_rankGe4_classification`
   (Conway 1969; Kondo 1985; ATLAS 1985; Harada–Lang 1990; Höhn–Mason 2016) and its
   `@[megatheorem_corollary]` corollaries.

## Main definitions

All declarations below live in `PaperLib.LinearAlgebra.IntegralLattice.Rank24Classification`:

* `Rank24Classification.IsNiemeierLattice`, `Rank24Classification.isNiemeierLattice_def`.
* `Rank24Classification.MatchesLeechIsometry`, `Rank24Classification.matchesLeechIsometry_def`,
  `Rank24Classification.leechRankGe4FrameShapeLists`, `Rank24Classification.IsLeechRankGe4`,
  `Rank24Classification.isLeechRankGe4_def`, `Rank24Classification.leechP0FrameShapeLists`,
  `Rank24Classification.IsLeechP0`, `Rank24Classification.isLeechP0_def`.

## Main results

* `Rank24Classification.isNiemeierLattice_iff_of_isometry`,
  `Rank24Classification.IsLeechP0.isLeechRankGe4`.
* `Rank24Classification.isNiemeierLattice_leechLattice`,
  `Rank24Classification.isNiemeierLattice_rootfulNiemeierType`,
  `Rank24Classification.not_nonempty_isometry_leechLattice_rootfulNiemeierType`,
  `Rank24Classification.piSingle_zero_two_deepHole_norm_two`,
  `Rank24Classification.one_matchesLeechIsometry_identity`,
  `Rank24Classification.not_isEven_unitLattice_fin24`,
  `Rank24Classification.not_isometric_niemeier_unitLattice_fin24`,
  `Rank24Classification.not_isUnimodular_two_smul_leechLattice`.
* `Rank24Classification.niemeier_classification_rank24`,
  `Rank24Classification.niemeier_classification_rank24_niemeierType`.
* `Rank24Classification.conway_parker_sloane_leech_deepHoles`,
  `Rank24Classification.leechDeepHole_exists_norm_two_equivalent`,
  `Rank24Classification.leechDeepHole_norm_two_unique_rootfulNiemeierType`,
  `Rank24Classification.leechDeepHole_norm_two_exists_convexCombination`,
  `Rank24Classification.exists_leechDeepHole_norm_two_isometry_rootfulNiemeierType`,
  `Rank24Classification.areEquivalentLeechDeepHoles_iff_nonempty_isometry_vectorNeighbor`.
* `Rank24Classification.conway_co0_rankGe4_classification`,
  `Rank24Classification.existsUnique_frameShape_matchesLeechIsometry_of_four_le_finrank`,
  `Rank24Classification.degree_eq_24_of_matchesLeechIsometry`,
  `Rank24Classification.fixedRank_eq_finrank_fixedLattice_of_matchesLeechIsometry`,
  `Rank24Classification.order_eq_orderOf_of_matchesLeechIsometry`,
  `Rank24Classification.nonempty_isometry_fixedLattice_three_smul_e8_of_matchesLeechIsometry`,
  `Rank24Classification.nonempty_isometry_fixedLattice_six_smul_unit_four_of_matchesLeechIsometry`,
  `Rank24Classification.discriminant_fixedLattice_eq_196_of_matchesLeechIsometry`,
  `Rank24Classification.exists_conj_of_matchesLeechIsometry_of_isLeechP0`.

## References

* H.-V. Niemeier, *Definite quadratische Formen der Dimension 24 und Diskriminante 1*,
  J. Number Theory 5 (1973), 142–178.
* B. B. Venkov, *On the classification of integral even unimodular 24-dimensional quadratic forms*,
  Proc. Steklov Inst. Math. 148 (1980), 63–76.
* J. H. Conway and N. J. A. Sloane, *On the enumeration of lattices of determinant one*,
  J. Number Theory 15 (1982), 83–94.
* J. H. Conway, R. A. Parker, and N. J. A. Sloane, *The covering radius of the Leech lattice*,
  Proc. R. Soc. Lond. A 380 (1982), 261–290.
* J. H. Conway, *A characterisation of Leech's lattice*, Invent. Math. 7 (1969), 137–142.
* T. Kondo, *The automorphism group of Leech lattice and elliptic modular functions*,
  J. Math. Soc. Japan 37 (1985), 337–362.
* K. Harada and M.-L. Lang, *On some sublattices of the Leech lattice*,
  Hokkaido Math. J. 19 (1990), 435–446.
* G. Höhn and G. Mason, *The 290 fixed-point sublattices of the Leech lattice*,
  J. Algebra 448 (2016), 618–637.
-/

public section

namespace PaperLib.LinearAlgebra.IntegralLattice.Rank24Classification

open TauCeti TauCeti.IntegralLattice

universe u v

/-! ## Niemeier lattice predicate -/

section IsNiemeierLattice

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- An integral lattice `L` is a **Niemeier lattice** if it is positive definite, even,
unimodular, and of `ℤ`-rank `24`. -/
def IsNiemeierLattice (L : IntegralLattice V) : Prop :=
  L.IsPosDef ∧ L.IsEven ∧ L.IsUnimodular ∧ Module.finrank ℤ L = 24

/-- Definitional expansion of
`PaperLib.LinearAlgebra.IntegralLattice.Rank24Classification.IsNiemeierLattice`. -/
theorem isNiemeierLattice_def (L : IntegralLattice V) :
    IsNiemeierLattice L ↔
      L.IsPosDef ∧ L.IsEven ∧ L.IsUnimodular ∧ Module.finrank ℤ L = 24 :=
  Iff.rfl

/-- Every Niemeier lattice is positive definite. -/
theorem IsNiemeierLattice.isPosDef {L : IntegralLattice V} (h : IsNiemeierLattice L) :
    L.IsPosDef :=
  h.1

/-- Every Niemeier lattice is even. -/
theorem IsNiemeierLattice.isEven {L : IntegralLattice V} (h : IsNiemeierLattice L) :
    L.IsEven :=
  h.2.1

/-- Every Niemeier lattice is unimodular. -/
theorem IsNiemeierLattice.isUnimodular {L : IntegralLattice V} (h : IsNiemeierLattice L) :
    L.IsUnimodular :=
  h.2.2.1

/-- Every Niemeier lattice has `ℤ`-rank `24`. -/
theorem IsNiemeierLattice.finrank {L : IntegralLattice V} (h : IsNiemeierLattice L) :
    Module.finrank ℤ L = 24 :=
  h.2.2.2

/-- Being a Niemeier lattice is invariant under integral-lattice isometry. -/
theorem isNiemeierLattice_iff_of_isometry {W : Type v} [AddCommGroup W] [Module ℚ W]
    {L : IntegralLattice V} {M : IntegralLattice W} (e : Isometry L M) :
    IsNiemeierLattice L ↔ IsNiemeierLattice M := by
  simp only [isNiemeierLattice_def, e.isPosDef_iff, e.isEven_iff, e.isUnimodular_iff,
    e.finrank_carrier_eq]

end IsNiemeierLattice

/-! ## Conway frame shapes and matching predicate -/

section FrameShapeClasses

/-- All `42` frame-shape lists of `Co₀ = O(Λ)` with fixed-point rank `rk(Λ^τ) ≥ 4` (`1^{24}`
together with all `41` nontrivial four-plane preserving classes of `Co₀`, after Conway 1969 and
Kondo 1985, *J. Math. Soc. Japan* 37, Table I). -/
@[expose] def leechRankGe4FrameShapeLists : List (List (ℕ × ℤ)) :=
  [ [(1, 24)]
  , [(1, 8), (2, 8)]
  , [(1, -8), (2, 16)]
  , [(2, 12)]
  , [(1, 6), (3, 6)]
  , [(1, -3), (3, 9)]
  , [(3, 8)]
  , [(1, 8), (2, -8), (4, 8)]
  , [(2, -4), (4, 8)]
  , [(1, 4), (2, 2), (4, 4)]
  , [(1, -4), (2, 6), (4, 4)]
  , [(2, 4), (4, 4)]
  , [(4, 6)]
  , [(1, 4), (5, 4)]
  , [(1, -1), (5, 5)]
  , [(1, 4), (2, 1), (3, -4), (6, 5)]
  , [(1, -4), (2, 5), (3, 4), (6, 1)]
  , [(1, 5), (2, -4), (3, 1), (6, 4)]
  , [(1, 2), (2, 2), (3, 2), (6, 2)]
  , [(1, -2), (2, 4), (3, -2), (6, 4)]
  , [(1, -1), (2, -1), (3, 3), (6, 3)]
  , [(2, 3), (6, 3)]
  , [(6, 4)]
  , [(1, 3), (7, 3)]
  , [(2, 4), (4, -4), (8, 4)]
  , [(1, 4), (2, -2), (4, -2), (8, 4)]
  , [(1, 2), (2, 1), (4, 1), (8, 2)]
  , [(1, -2), (2, 3), (4, 1), (8, 2)]
  , [(4, 2), (8, 2)]
  , [(1, 3), (3, -2), (9, 3)]
  , [(1, 2), (2, 1), (5, -2), (10, 3)]
  , [(1, -2), (2, 3), (5, 2), (10, 1)]
  , [(1, 3), (2, -2), (5, 1), (10, 2)]
  , [(2, 2), (10, 2)]
  , [(1, 2), (11, 2)]
  , [(1, 2), (2, -2), (3, 2), (4, 2), (6, -2), (12, 2)]
  , [(1, 1), (2, 2), (3, 1), (4, -2), (12, 2)]
  , [(1, 2), (3, -2), (4, 1), (6, 2), (12, 1)]
  , [(1, -2), (2, 2), (3, 2), (4, 1), (12, 1)]
  , [(2, 1), (4, 1), (6, 1), (12, 1)]
  , [(1, 1), (2, 1), (7, 1), (14, 1)]
  , [(1, 1), (3, 1), (5, 1), (15, 1)]
  ]

/-- The `11` frame-shape lists of the subset
`P₀ = {1A, 2A, 2C, 3B, 4C, 5B, 6E, 6G, 7B, 8E, 10F}` of `Co₀`. -/
@[expose] def leechP0FrameShapeLists : List (List (ℕ × ℤ)) :=
  [ [(1, 24)]
  , [(1, 8), (2, 8)]
  , [(2, 12)]
  , [(1, 6), (3, 6)]
  , [(1, 4), (2, 2), (4, 4)]
  , [(1, 4), (5, 4)]
  , [(1, 2), (2, 2), (3, 2), (6, 2)]
  , [(2, 3), (6, 3)]
  , [(1, 3), (7, 3)]
  , [(1, 2), (2, 1), (4, 1), (8, 2)]
  , [(2, 2), (10, 2)]
  ]

/-- Every cycle length occurring in `leechRankGe4FrameShapeLists` is strictly positive. -/
theorem pos_of_mem_leechRankGe4FrameShapeLists :
    ∀ l ∈ leechRankGe4FrameShapeLists, ∀ p ∈ l, 0 < p.1 := by
  decide

/-- Every cycle length occurring in `leechP0FrameShapeLists` is strictly positive. -/
theorem pos_of_mem_leechP0FrameShapeLists :
    ∀ l ∈ leechP0FrameShapeLists, ∀ p ∈ l, 0 < p.1 := by
  decide

/-- There are `42` `Co₀` frame-shape lists of fixed-point rank `≥ 4`. -/
@[simp]
theorem length_leechRankGe4FrameShapeLists : leechRankGe4FrameShapeLists.length = 42 := by
  decide

/-- There are `11` `P₀` frame-shape lists. -/
@[simp]
theorem length_leechP0FrameShapeLists : leechP0FrameShapeLists.length = 11 := by
  decide

/-- A frame shape `s` **matches** a Leech lattice self-isometry `τ` when for every positive
integer `m`, the rational trace of `τ^m` on `Fin 24 → ℚ` equals `∑_{k ∣ m} k · s.exp k`. -/
def MatchesLeechIsometry (s : FrameShape) (τ : Isometry leechLattice leechLattice) : Prop :=
  ∀ m : ℕ, 0 < m →
    LinearMap.trace ℚ (Fin 24 → ℚ)
        (((τ ^ m : Isometry leechLattice leechLattice) :
          (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).toLinearMap) =
      ∑ k ∈ s.exp.support, if k ∣ m then (k : ℚ) * (s.exp k : ℚ) else 0

/-- Definitional expansion of
`PaperLib.LinearAlgebra.IntegralLattice.Rank24Classification.MatchesLeechIsometry`. -/
theorem matchesLeechIsometry_def (s : FrameShape) (τ : Isometry leechLattice leechLattice) :
    MatchesLeechIsometry s τ ↔
      ∀ m : ℕ, 0 < m →
        LinearMap.trace ℚ (Fin 24 → ℚ)
            (((τ ^ m : Isometry leechLattice leechLattice) :
              (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).toLinearMap) =
          ∑ k ∈ s.exp.support, if k ∣ m then (k : ℚ) * (s.exp k : ℚ) else 0 :=
  Iff.rfl

/-- A frame shape belongs to the `42` Conway classes of `Co₀` with fixed-point rank `≥ 4`. -/
def IsLeechRankGe4 (s : FrameShape) : Prop :=
  ∃ l ∈ leechRankGe4FrameShapeLists, ∃ hl : ∀ p ∈ l, 0 < p.1, s = FrameShape.ofList l hl

/-- Definitional expansion of
`PaperLib.LinearAlgebra.IntegralLattice.Rank24Classification.IsLeechRankGe4`. -/
theorem isLeechRankGe4_def (s : FrameShape) :
    IsLeechRankGe4 s ↔
      ∃ l ∈ leechRankGe4FrameShapeLists, ∃ hl : ∀ p ∈ l, 0 < p.1, s = FrameShape.ofList l hl :=
  Iff.rfl

/-- A frame shape constructed from a member of `leechRankGe4FrameShapeLists` satisfies
`IsLeechRankGe4`. -/
theorem isLeechRankGe4_ofList_of_mem {l : List (ℕ × ℤ)} (hl_mem : l ∈ leechRankGe4FrameShapeLists)
    (hl : ∀ p ∈ l, 0 < p.1) : IsLeechRankGe4 (FrameShape.ofList l hl) :=
  ⟨l, hl_mem, hl, rfl⟩

/-- A frame shape belongs to the `11` `P₀` classes of `Co₀`. -/
def IsLeechP0 (s : FrameShape) : Prop :=
  ∃ l ∈ leechP0FrameShapeLists, ∃ hl : ∀ p ∈ l, 0 < p.1, s = FrameShape.ofList l hl

/-- Definitional expansion of
`PaperLib.LinearAlgebra.IntegralLattice.Rank24Classification.IsLeechP0`. -/
theorem isLeechP0_def (s : FrameShape) :
    IsLeechP0 s ↔
      ∃ l ∈ leechP0FrameShapeLists, ∃ hl : ∀ p ∈ l, 0 < p.1, s = FrameShape.ofList l hl :=
  Iff.rfl

/-- A frame shape constructed from a member of `leechP0FrameShapeLists` satisfies `IsLeechP0`. -/
theorem isLeechP0_ofList_of_mem {l : List (ℕ × ℤ)} (hl_mem : l ∈ leechP0FrameShapeLists)
    (hl : ∀ p ∈ l, 0 < p.1) : IsLeechP0 (FrameShape.ofList l hl) :=
  ⟨l, hl_mem, hl, rfl⟩

/-- Every `P₀` frame shape is one of the `42` `Co₀` frame shapes with fixed-point rank `≥ 4`. -/
theorem IsLeechP0.isLeechRankGe4 {s : FrameShape} (hs : IsLeechP0 s) : IsLeechRankGe4 s := by
  rcases hs with ⟨l, hl_mem, hl, rfl⟩
  have hsub : ∀ x ∈ leechP0FrameShapeLists, x ∈ leechRankGe4FrameShapeLists := by decide
  exact ⟨l, hsub l hl_mem, hl, rfl⟩

end FrameShapeClasses

/-! ## Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples -/

section StandardAxiomsWitnesses

/-- Base-case witness: the Leech lattice `TauCeti.leechLattice` is a Niemeier lattice. -/
@[simp]
theorem isNiemeierLattice_leechLattice : IsNiemeierLattice leechLattice :=
  ⟨isPosDef_leechLattice, isEven_leechLattice, isUnimodular_leechLattice, finrank_leechLattice⟩

/-- Base-case witness: every rootful Niemeier lattice `r.lattice` is a Niemeier lattice. -/
@[simp]
theorem isNiemeierLattice_rootfulNiemeierType (r : RootfulNiemeierType) :
    IsNiemeierLattice r.lattice :=
  ⟨r.isPosDef_lattice, r.isEven_lattice, r.isUnimodular_lattice, r.finrank_lattice⟩

/-- Under standard Lean axioms, separation: the Leech lattice is not isometric to any rootful
Niemeier lattice. -/
theorem not_nonempty_isometry_leechLattice_rootfulNiemeierType
    (r : RootfulNiemeierType) : ¬ Nonempty (Isometry leechLattice r.lattice) := by
  intro he
  rw [← NiemeierType.lattice_leech, ← NiemeierType.lattice_rootful r] at he
  have h := (NiemeierType.nonempty_isometry_lattice_iff (m := .leech) (n := .rootful r)).mp he
  cases h

/-- Concrete deep-hole witness: `2 e₀` (`Pi.single 0 2`) is a Leech deep hole of norm `2`. -/
theorem piSingle_zero_two_deepHole_norm_two :
    IsLeechDeepHole (Pi.single 0 (2 : ℚ)) ∧
      leechLattice.form (Pi.single 0 (2 : ℚ)) (Pi.single 0 (2 : ℚ)) = 2 :=
  ⟨piSingle_zero_two_isLeechDeepHole, leechLattice_form_piSingle_zero_two⟩

/-- Concrete `MatchesLeechIsometry` witness: the identity isometry `1 ∈ O(Λ)` matches the
`1^{24}` frame shape in `P₀`. -/
theorem one_matchesLeechIsometry_identity :
    let s := FrameShape.ofList [(1, 24)] (by decide)
    MatchesLeechIsometry s (1 : Isometry leechLattice leechLattice) ∧ IsLeechP0 s := by
  dsimp only
  refine ⟨fun m _hm ↦ ?_, isLeechP0_ofList_of_mem (by decide) (by decide)⟩
  have hone :
      (((1 : Isometry leechLattice leechLattice) ^ m : Isometry leechLattice leechLattice) :
        (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).toLinearMap = LinearMap.id := by
    ext x i
    simp
  rw [hone, LinearMap.trace_id, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hsupp :
      (FrameShape.ofList [(1, 24)] (by decide : ∀ p ∈ [(1, (24 : ℤ))], 0 < p.1)).exp.support =
        ({1} : Finset ℕ) := by
    rw [FrameShape.ofList_exp]
    ext k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Finsupp.mem_support_iff, Finset.mem_singleton]
    by_cases hk : k = 1
    · subst hk
      simp [Finsupp.single_eq_same]
    · simp [hk]
  rw [hsupp, Finset.sum_singleton, FrameShape.ofList_exp]
  simp

/-- Under standard Lean axioms, hypothesis-sharpness counterexample (dropping `L.IsEven`): the
standard unit lattice
`unitLattice (Fin 24)` is positive definite, unimodular, and of rank `24`, yet is not even. -/
theorem not_isEven_unitLattice_fin24 :
    (unitLattice (Fin 24)).IsPosDef ∧
      (unitLattice (Fin 24)).IsUnimodular ∧
      Module.finrank ℤ (unitLattice (Fin 24)) = 24 ∧
      ¬ (unitLattice (Fin 24)).IsEven :=
  ⟨isPosDef_unitLattice (Fin 24), isUnimodular_unitLattice (Fin 24),
    by simp, not_isEven_unitLattice (Fin 24)⟩

/-- Under standard Lean axioms, hypothesis-sharpness consequence: `unitLattice (Fin 24)` is not
isometric to the
Leech lattice or to any rootful Niemeier lattice. -/
theorem not_isometric_niemeier_unitLattice_fin24 :
    ¬ Nonempty (Isometry (unitLattice (Fin 24)) leechLattice) ∧
      ∀ r : RootfulNiemeierType, ¬ Nonempty (Isometry (unitLattice (Fin 24)) r.lattice) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun r ⟨e⟩ ↦ ?_⟩
  · exact not_isEven_unitLattice (Fin 24) (e.isEven_iff.mpr isEven_leechLattice)
  · exact not_isEven_unitLattice (Fin 24) (e.isEven_iff.mpr r.isEven_lattice)

/-- Under standard Lean axioms, hypothesis-sharpness counterexample (dropping `L.IsUnimodular`):
the rescaled Leech
lattice `(2 : ℤ) • leechLattice` is positive definite, even, and of rank `24`, yet is not
unimodular. -/
theorem not_isUnimodular_two_smul_leechLattice :
    ((2 : ℤ) • leechLattice).IsPosDef ∧
      ((2 : ℤ) • leechLattice).IsEven ∧
      Module.finrank ℤ ↥((2 : ℤ) • leechLattice) = 24 ∧
      ¬ ((2 : ℤ) • leechLattice).IsUnimodular := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isPosDef_iff]
    intro x hx
    rw [smul_form, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
    exact mul_pos (by norm_num) ((isPosDef_iff leechLattice).mp isPosDef_leechLattice x hx)
  · rw [isEven_iff_forall_norm]
    intro x
    obtain ⟨z, hz⟩ := isEven_leechLattice.exists_norm_eq_two_mul ⟨x.1, x.2⟩
    refine ⟨2 * z, ?_⟩
    rw [norm_apply, smul_form, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
      ← norm_apply leechLattice x.1, hz]
    push_cast
    ring
  · rw [finrank_smul, finrank_leechLattice]
  · rw [isUnimodular_iff_discriminant_eq_one, discriminant_smul, finrank_leechLattice,
      discriminant_leechLattice]
    norm_num

end StandardAxiomsWitnesses

/-! ## Niemeier's classification of rank-24 even unimodular lattices -/

section NiemeierClassification

/-- **Niemeier's classification of rank-24 even unimodular lattices** (H.-V. Niemeier 1973,
*J. Number Theory* 5, 142–178, Satz 8.3; B. B. Venkov 1980, *Proc. Steklov Inst. Math.* 148,
63–76; J. H. Conway and N. J. A. Sloane 1982, *J. Number Theory* 15, 83–94, Theorem 1): every
positive definite even unimodular integral lattice of rank `24` is isometric either to
`TauCeti.leechLattice` or to `r.lattice` for a unique `r : TauCeti.RootfulNiemeierType`. -/
theorem niemeier_classification_rank24 {V : Type u} [AddCommGroup V] [Module ℚ V]
    (L : IntegralLattice V) (hL : IsNiemeierLattice L) :
    Nonempty (Isometry L leechLattice) ∨
      ∃! r : RootfulNiemeierType, Nonempty (Isometry L r.lattice) := by
  by_cases hR : L.vectorsOfNorm 2 = ∅
  · exact Or.inl (PaperLib.IntegralLattice.nonempty_isometry_leechLattice_of_rootless
      L hL.1 hL.2.1 hL.2.2.1 hL.2.2.2 hR)
  · right
    have hNonempty : (L.vectorsOfNorm 2).Nonempty := Set.nonempty_iff_ne_empty.mpr hR
    have hVenkov := PaperLib.IntegralLattice.sum_form_sq_vectorsOfNorm_two_eq
      L hL.1 hL.2.1 hL.2.2.1 hL.2.2.2
    obtain ⟨r, H, hH, hmin, ⟨eGL⟩⟩ :=
      PaperLib.IntegralLattice.exists_gluedLattice_isometry_of_venkov
        L hL.1 hL.2.1 hL.2.2.1 hL.2.2.2 hNonempty hVenkov
    have hglued : Nonempty (Isometry
        (DynkinType.gluedLattice r.componentType r.isSimplyLaced_componentType
          r.valid_componentType H hH.isIsotropic) r.lattice) := by
      cases r <;> first
      | exact PaperLib.NiemeierClassification.nonempty_isometry_gluedLattice_of_isSmall
          _ (by decide) H hH hmin
      | exact PaperLib.NiemeierClassification.nonempty_isometry_gluedLattice_of_isMedium
          _ (by decide) H hH hmin
      | exact PaperLib.NiemeierClassification.nonempty_isometry_gluedLattice_of_isGolay
          _ (by decide) H hH hmin
    obtain ⟨eN⟩ := hglued
    refine ⟨r, ⟨eGL.trans eN⟩, fun s ⟨eS⟩ ↦ ?_⟩
    have h : Nonempty (Isometry (NiemeierType.rootful s).lattice
        (NiemeierType.rootful r).lattice) := by
      rw [NiemeierType.lattice_rootful, NiemeierType.lattice_rootful]
      exact ⟨eS.symm.trans (eGL.trans eN)⟩
    exact NiemeierType.rootful.inj ((NiemeierType.nonempty_isometry_lattice_iff).mp h)

/-- Every Niemeier lattice is isometric to `n.lattice` for a unique `n : TauCeti.NiemeierType`. -/
theorem niemeier_classification_rank24_niemeierType {V : Type u} [AddCommGroup V] [Module ℚ V]
    (L : IntegralLattice V) (hL : IsNiemeierLattice L) :
    ∃! n : NiemeierType, Nonempty (Isometry L n.lattice) := by
  rcases niemeier_classification_rank24 L hL with ⟨⟨e⟩⟩ | ⟨r, hr, huniq⟩
  · refine ⟨.leech, ?_, fun m ⟨em⟩ ↦ ?_⟩
    · dsimp only
      rw [NiemeierType.lattice_leech]
      exact ⟨e⟩
    · have h : Nonempty (Isometry m.lattice NiemeierType.leech.lattice) := by
        rw [NiemeierType.lattice_leech]
        exact ⟨em.symm.trans e⟩
      exact (NiemeierType.nonempty_isometry_lattice_iff (m := m) (n := .leech)).mp h
  · refine ⟨.rootful r, ?_, fun m hm ↦ ?_⟩
    · dsimp only
      rw [NiemeierType.lattice_rootful]
      exact hr
    · dsimp only at hm
      cases m with
      | rootful s =>
        rw [NiemeierType.lattice_rootful] at hm
        exact congrArg NiemeierType.rootful (huniq s hm)
      | leech =>
        obtain ⟨er⟩ := hr
        obtain ⟨em⟩ := hm
        rw [NiemeierType.lattice_leech] at em
        exact absurd ⟨em.symm.trans er⟩ (not_nonempty_isometry_leechLattice_rootfulNiemeierType r)

end NiemeierClassification

/-! ## Conway–Parker–Sloane classification of Leech lattice deep holes -/

section LeechDeepHoleClassification

/-- **Conway–Parker–Sloane classification of deep holes of the Leech lattice**
(J. H. Conway, R. A. Parker, and N. J. A. Sloane 1982, *Proc. R. Soc. Lond. A* 380, 261–290,
Main Theorem; J. H. Conway and N. J. A. Sloane 1999, *Sphere Packings, Lattices and Groups*,
3rd ed., Springer, Ch. 23, Theorem 2). -/
theorem conway_parker_sloane_leech_deepHoles :
    (∀ v : Fin 24 → ℚ, IsLeechDeepHole v →
      ∃ w : Fin 24 → ℚ, IsLeechDeepHole w ∧ leechLattice.form w w = 2 ∧
        AreEquivalentLeechDeepHoles v w) ∧
    (∀ w : Fin 24 → ℚ, IsLeechDeepHole w → (hw : leechLattice.form w w = 2) →
      ∃! r : RootfulNiemeierType,
        Nonempty (Isometry (vectorNeighbor leechLattice w ⟨2, by exact_mod_cast hw.symm⟩)
          r.lattice) ∧
        (∀ m : ℕ, 0 < m → (m • w ∈ leechLattice.carrier ↔ r.coxeterNumber ∣ m)) ∧
        (∃ (s : Finset (Fin 24 → ℚ)) (c : (Fin 24 → ℚ) → ℚ),
          s.Nonempty ∧
          (∀ x ∈ s, x ∈ leechLattice.carrier ∧ leechLattice.form (x - w) (x - w) = 2) ∧
          (∀ x ∈ s, 0 < c x) ∧
          ∑ x ∈ s, c x • (x - w) = 0)) ∧
    (∀ r : RootfulNiemeierType,
      ∃ w : Fin 24 → ℚ, ∃ hw : leechLattice.form w w = 2,
        IsLeechDeepHole w ∧
        Nonempty (Isometry (vectorNeighbor leechLattice w ⟨2, by exact_mod_cast hw.symm⟩)
          r.lattice)) ∧
    (∀ (w₁ w₂ : Fin 24 → ℚ), IsLeechDeepHole w₁ → IsLeechDeepHole w₂ →
      (hw₁ : leechLattice.form w₁ w₁ = 2) → (hw₂ : leechLattice.form w₂ w₂ = 2) →
      (AreEquivalentLeechDeepHoles w₁ w₂ ↔
        Nonempty (Isometry (vectorNeighbor leechLattice w₁ ⟨2, by exact_mod_cast hw₁.symm⟩)
          (vectorNeighbor leechLattice w₂ ⟨2, by exact_mod_cast hw₂.symm⟩)))) := by
  refine ⟨fun v hv ↦ DeepHole.leechDeepHole_exists_norm_two_equivalent v hv, ?_,
    fun r ↦ DeepHole.exists_deepHole_isometry_rootfulNiemeierType r, ?_⟩
  · intro w hw_hole hw
    obtain ⟨r, ⟨e⟩⟩ := DeepHole.exists_rootfulNiemeierType_vectorNeighbor hw
    obtain ⟨s, c, hs_ne, hs_sub, hc_pos, hsum0⟩ :=
      DeepHole.exists_convexRelation_of_isLeechDeepHole_norm_two hw_hole hw
    have hord := (DeepHole.alcoveRigidity_of_convexRelation hw r e s c hs_ne hs_sub hc_pos hsum0).1
    refine ⟨r, ⟨⟨e⟩, hord, s, c, hs_ne, hs_sub, hc_pos, hsum0⟩, ?_⟩
    rintro r' ⟨⟨e'⟩, -, -⟩
    exact RootfulNiemeierType.nonempty_isometry_lattice_iff.mp ⟨e'.symm.trans e⟩
  · intro w₁ w₂ hw₁_hole hw₂_hole hw₁ hw₂
    obtain ⟨s₁, c₁, hs₁_ne, hs₁_sub, hc₁_pos, hsum₁⟩ :=
      DeepHole.exists_convexRelation_of_isLeechDeepHole_norm_two hw₁_hole hw₁
    obtain ⟨s₂, c₂, hs₂_ne, hs₂_sub, hc₂_pos, hsum₂⟩ :=
      DeepHole.exists_convexRelation_of_isLeechDeepHole_norm_two hw₂_hole hw₂
    exact DeepHole.areEquivalentLeechDeepHoles_iff_of_convexRelation hw₁ hw₂
      s₁ c₁ hs₁_ne hs₁_sub hc₁_pos hsum₁ s₂ c₂ hs₂_ne hs₂_sub hc₂_pos hsum₂

/-- Every Leech deep hole is equivalent modulo `Λ ⋊ O(Λ)` to a deep hole of squared norm `2`. -/
theorem leechDeepHole_exists_norm_two_equivalent {v : Fin 24 → ℚ} (hv : IsLeechDeepHole v) :
    ∃ w : Fin 24 → ℚ, IsLeechDeepHole w ∧ leechLattice.form w w = 2 ∧
      AreEquivalentLeechDeepHoles v w :=
  conway_parker_sloane_leech_deepHoles.1 v hv

/-- Every norm-`2` deep hole `w` determines a unique `r : RootfulNiemeierType` whose lattice is
isometric to `Λ^{[w]}`, whose Coxeter number gives the exact order of `w` modulo `Λ`, and for
which `w` lies in the strict convex hull of its nearest lattice vectors. -/
theorem leechDeepHole_norm_two_unique_rootfulNiemeierType {w : Fin 24 → ℚ}
    (hw_hole : IsLeechDeepHole w) (hw : leechLattice.form w w = 2) :
    ∃! r : RootfulNiemeierType,
      Nonempty (Isometry (vectorNeighbor leechLattice w ⟨2, by exact_mod_cast hw.symm⟩)
        r.lattice) ∧
      (∀ m : ℕ, 0 < m → (m • w ∈ leechLattice.carrier ↔ r.coxeterNumber ∣ m)) ∧
      (∃ (s : Finset (Fin 24 → ℚ)) (c : (Fin 24 → ℚ) → ℚ),
        s.Nonempty ∧
        (∀ x ∈ s, x ∈ leechLattice.carrier ∧ leechLattice.form (x - w) (x - w) = 2) ∧
        (∀ x ∈ s, 0 < c x) ∧
        ∑ x ∈ s, c x • (x - w) = 0) :=
  conway_parker_sloane_leech_deepHoles.2.1 w hw_hole hw

/-- For every norm-`2` deep hole `w`, there exists a nonempty finite set of Leech lattice vectors at
squared distance `2` from `w` whose strictly positive convex combination vanishes around `w`. -/
theorem leechDeepHole_norm_two_exists_convexCombination {w : Fin 24 → ℚ}
    (hw_hole : IsLeechDeepHole w) (hw : leechLattice.form w w = 2) :
    ∃ (s : Finset (Fin 24 → ℚ)) (c : (Fin 24 → ℚ) → ℚ),
      s.Nonempty ∧
      (∀ x ∈ s, x ∈ leechLattice.carrier ∧ leechLattice.form (x - w) (x - w) = 2) ∧
      (∀ x ∈ s, 0 < c x) ∧
      ∑ x ∈ s, c x • (x - w) = 0 := by
  obtain ⟨_, h, -⟩ := leechDeepHole_norm_two_unique_rootfulNiemeierType hw_hole hw
  exact h.2.2

/-- Every rootful Niemeier type `r` is realized as the Kneser vector neighbor `Λ^{[w]}` of some
norm-`2` deep hole `w` of the Leech lattice. -/
theorem exists_leechDeepHole_norm_two_isometry_rootfulNiemeierType (r : RootfulNiemeierType) :
    ∃ w : Fin 24 → ℚ, ∃ hw : leechLattice.form w w = 2,
      IsLeechDeepHole w ∧
      Nonempty (Isometry (vectorNeighbor leechLattice w ⟨2, by exact_mod_cast hw.symm⟩)
        r.lattice) :=
  conway_parker_sloane_leech_deepHoles.2.2.1 r

/-- Two norm-`2` Leech deep holes are equivalent under `Λ ⋊ O(Λ)` if and only if their Kneser
vector neighbors are isometric. -/
theorem areEquivalentLeechDeepHoles_iff_nonempty_isometry_vectorNeighbor
    {w₁ w₂ : Fin 24 → ℚ} (hw₁_hole : IsLeechDeepHole w₁) (hw₂_hole : IsLeechDeepHole w₂)
    (hw₁ : leechLattice.form w₁ w₁ = 2) (hw₂ : leechLattice.form w₂ w₂ = 2) :
    AreEquivalentLeechDeepHoles w₁ w₂ ↔
      Nonempty (Isometry (vectorNeighbor leechLattice w₁ ⟨2, by exact_mod_cast hw₁.symm⟩)
        (vectorNeighbor leechLattice w₂ ⟨2, by exact_mod_cast hw₂.symm⟩)) :=
  conway_parker_sloane_leech_deepHoles.2.2.2 w₁ w₂ hw₁_hole hw₂_hole hw₁ hw₂

end LeechDeepHoleClassification

/-! ## Canonical megatheorems and `@[megatheorem_corollary]` interfaces -/

section Megatheorems

/-- **Classification of `Co₀` conjugacy classes and frame shapes with fixed-point rank `≥ 4`**
(J. H. Conway 1969, *Invent. Math.* 7, 137–141, Theorem 3; T. Kondo 1985, *J. Math. Soc. Japan*
37(2), 337–362, Table I; J. H. Conway, R. T. Curtis, S. P. Norton, R. A. Parker, and R. A. Wilson
1985, *ATLAS of Finite Groups*, Oxford Univ. Press, pp. 180–186; K. Harada and M.-L. Lang 1990,
*Hokkaido Math. J.* 19(3), 435–446, Sec. 2; G. Höhn and G. Mason 2016, *J. Algebra* 448, 618–637,
Table 1; see also J. F. R. Duncan and S. Mack-Crane 2015, *Forum Math. Sigma* 3, e10, Table A.1):
among the `167` conjugacy classes (`160` distinct frame shapes) of `Co₀ = O(Λ)`, precisely `42`
classes have fixed-point sublattice rank `rk(Λ^τ) ≥ 4`, each matching a unique frame shape in
`leechRankGe4FrameShapeLists`, and those in `IsLeechP0` (`leechP0FrameShapeLists`) are uniquely
determined up to conjugacy by their frame shape. -/
megatheorem conway_co0_rankGe4_classification
    (τ : Isometry leechLattice leechLattice)
    (hrk : 4 ≤ Module.finrank ℤ (fixedLattice leechLattice τ)) :
    (∃! s : FrameShape, MatchesLeechIsometry s τ ∧ IsLeechRankGe4 s) ∧
      ∀ s : FrameShape, MatchesLeechIsometry s τ → IsLeechRankGe4 s →
        s.degree = 24 ∧
        s.fixedRank = (Module.finrank ℤ (fixedLattice leechLattice τ) : ℤ) ∧
        s.order = orderOf τ ∧
        (s = FrameShape.ofList [(3, 8)] (by decide) →
          Nonempty (Isometry (fixedLattice leechLattice τ)
            ((3 : ℤ) • typeE₈RootLattice))) ∧
        (s = FrameShape.ofList [(6, 4)] (by decide) →
          Nonempty (Isometry (fixedLattice leechLattice τ)
            ((6 : ℤ) • unitLattice (Fin 4)))) ∧
        (s = FrameShape.ofList [(1, 1), (2, 1), (7, 1), (14, 1)] (by decide) →
          (fixedLattice leechLattice τ).discriminant = 14 ^ 2) ∧
        (IsLeechP0 s →
          ∀ τ' : Isometry leechLattice leechLattice,
            MatchesLeechIsometry s τ' →
            ∃ g : Isometry leechLattice leechLattice,
              g.trans τ = τ'.trans g)

/-- Every self-isometry `τ` of `leechLattice` with `4 ≤ rk(Λ^τ)` matches a unique `Co₀` frame
shape with fixed-point rank `≥ 4`. -/
@[megatheorem_corollary]
theorem existsUnique_frameShape_matchesLeechIsometry_of_four_le_finrank
    (τ : Isometry leechLattice leechLattice)
    (hrk : 4 ≤ Module.finrank ℤ (fixedLattice leechLattice τ)) :
    ∃! s : FrameShape, MatchesLeechIsometry s τ ∧ IsLeechRankGe4 s :=
  (conway_co0_rankGe4_classification τ hrk).1

/-- Any `Co₀` rank-`≥ 4` frame shape matching `τ` has degree `24`. -/
@[megatheorem_corollary]
theorem degree_eq_24_of_matchesLeechIsometry
    {s : FrameShape} {τ : Isometry leechLattice leechLattice}
    (hrk : 4 ≤ Module.finrank ℤ (fixedLattice leechLattice τ))
    (hm : MatchesLeechIsometry s τ) (hs : IsLeechRankGe4 s) :
    s.degree = 24 :=
  ((conway_co0_rankGe4_classification τ hrk).2 s hm hs).1

/-- Any `Co₀` rank-`≥ 4` frame shape matching `τ` has fixed-point rank equal to `rk(Λ^τ)`. -/
@[megatheorem_corollary]
theorem fixedRank_eq_finrank_fixedLattice_of_matchesLeechIsometry
    {s : FrameShape} {τ : Isometry leechLattice leechLattice}
    (hrk : 4 ≤ Module.finrank ℤ (fixedLattice leechLattice τ))
    (hm : MatchesLeechIsometry s τ) (hs : IsLeechRankGe4 s) :
    s.fixedRank = (Module.finrank ℤ (fixedLattice leechLattice τ) : ℤ) :=
  ((conway_co0_rankGe4_classification τ hrk).2 s hm hs).2.1

/-- Any `Co₀` rank-`≥ 4` frame shape matching `τ` has frame-shape order equal to `orderOf τ`. -/
@[megatheorem_corollary]
theorem order_eq_orderOf_of_matchesLeechIsometry
    {s : FrameShape} {τ : Isometry leechLattice leechLattice}
    (hrk : 4 ≤ Module.finrank ℤ (fixedLattice leechLattice τ))
    (hm : MatchesLeechIsometry s τ) (hs : IsLeechRankGe4 s) :
    s.order = orderOf τ :=
  ((conway_co0_rankGe4_classification τ hrk).2 s hm hs).2.2.1

/-- If `τ ∈ O(Λ)` with `4 ≤ rk(Λ^τ)` has frame shape `3^8` (class `3D`), then `Λ^τ ≃ √3 E₈`. -/
@[megatheorem_corollary]
theorem nonempty_isometry_fixedLattice_three_smul_e8_of_matchesLeechIsometry
    {τ : Isometry leechLattice leechLattice}
    (hrk : 4 ≤ Module.finrank ℤ (fixedLattice leechLattice τ))
    (hm : MatchesLeechIsometry (FrameShape.ofList [(3, 8)] (by decide)) τ) :
    Nonempty (Isometry (fixedLattice leechLattice τ) ((3 : ℤ) • typeE₈RootLattice)) :=
  ((conway_co0_rankGe4_classification τ hrk).2 _ hm
    (isLeechRankGe4_ofList_of_mem (by decide) (by decide))).2.2.2.1 rfl

/-- If `τ ∈ O(Λ)` with `4 ≤ rk(Λ^τ)` has frame shape `6^4` (class `6I`), then `Λ^τ ≃ √6 ℤ^4`. -/
@[megatheorem_corollary]
theorem nonempty_isometry_fixedLattice_six_smul_unit_four_of_matchesLeechIsometry
    {τ : Isometry leechLattice leechLattice}
    (hrk : 4 ≤ Module.finrank ℤ (fixedLattice leechLattice τ))
    (hm : MatchesLeechIsometry (FrameShape.ofList [(6, 4)] (by decide)) τ) :
    Nonempty (Isometry (fixedLattice leechLattice τ) ((6 : ℤ) • unitLattice (Fin 4))) :=
  ((conway_co0_rankGe4_classification τ hrk).2 _ hm
    (isLeechRankGe4_ofList_of_mem (by decide) (by decide))).2.2.2.2.1 rfl

/-- If `τ ∈ O(Λ)` with `4 ≤ rk(Λ^τ)` has frame shape `1^1 2^1 7^1 14^1` (class `14B`), then
`disc(Λ^τ) = 14^2`. -/
@[megatheorem_corollary]
theorem discriminant_fixedLattice_eq_196_of_matchesLeechIsometry
    {τ : Isometry leechLattice leechLattice}
    (hrk : 4 ≤ Module.finrank ℤ (fixedLattice leechLattice τ))
    (hm : MatchesLeechIsometry
      (FrameShape.ofList [(1, 1), (2, 1), (7, 1), (14, 1)] (by decide)) τ) :
    (fixedLattice leechLattice τ).discriminant = 14 ^ 2 :=
  ((conway_co0_rankGe4_classification τ hrk).2 _ hm
    (isLeechRankGe4_ofList_of_mem (by decide) (by decide))).2.2.2.2.2.1 rfl

/-- Any two Leech lattice isometries matching the same `P₀` frame shape are conjugate in `O(Λ)`. -/
@[megatheorem_corollary]
theorem exists_conj_of_matchesLeechIsometry_of_isLeechP0
    {s : FrameShape} {τ τ' : Isometry leechLattice leechLattice}
    (hrk : 4 ≤ Module.finrank ℤ (fixedLattice leechLattice τ))
    (hs : IsLeechP0 s) (hm : MatchesLeechIsometry s τ) (hm' : MatchesLeechIsometry s τ') :
    ∃ g : Isometry leechLattice leechLattice, g.trans τ = τ'.trans g :=
  ((conway_co0_rankGe4_classification τ hrk).2 s hm hs.isLeechRankGe4).2.2.2.2.2.2 hs τ' hm'

end Megatheorems

end PaperLib.LinearAlgebra.IntegralLattice.Rank24Classification
