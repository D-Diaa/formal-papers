/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.RepresentationTheory.RepresentationType.QuiverClassification
public import PaperLib.RepresentationTheory.RepresentationType.TameWild

/-!
# The Quiver Representation Trichotomy and Kac's Theorem

This module states the two classical global classification pillars for finite quivers over an
algebraically closed field `k`, together with their derived corollaries and under standard Lean
axioms base and
sharpness witnesses built on `TauCeti` carriers and the infrastructure from
`QuiverClassification.lean`, `Brenner.lean`, and `TameWild.lean`:

1. **Donovan–Freislich–Nazarova–Drozd quiver representation trichotomy**:
   - `PaperLib.RepresentationType.donovanFreislichNazarovaDrozd_quiver_trichotomy` (`megatheorem`):
     for any connected finite quiver `Q` over an algebraically closed field `k`,
     - `IsTameQuiver k Q ↔ IsEuclideanQuiver Q`,
     - `IsWildQuiver k Q ↔ ¬ IsDynkinQuiver Q ∧ ¬ IsEuclideanQuiver Q`, and
     - `¬ (IsAtMostTameQuiver k Q ∧ IsWildQuiver k Q)`.
   - `@[megatheorem_corollary]` corollaries proved from the pillar and combinatorial bounds:
     - `PaperLib.RepresentationType.quiver_trichotomy_of_connected`: pairwise-disjoint exhaustive
       trichotomy (`Dynkin` / `Euclidean` / `neither`),
     - `PaperLib.RepresentationType.isTameQuiver_twoKronecker`,
       `PaperLib.RepresentationType.not_isWildQuiver_twoKronecker`: `Kronecker (Fin 2)` (`Ã₁`) is
       tame and not wild over every algebraically closed field `k`,
     - `PaperLib.RepresentationType.isWildQuiver_of_two_le_cyclomaticNumber` and
       `PaperLib.RepresentationType.exists_representationEmbedding_of_two_le_cyclomaticNumber`:
       every connected finite quiver with `2 ≤ cyclomaticNumber Q` (equivalently
       `|Q₀| + 1 ≤ |Q₁|`) is wild over `k` and admits a representation embedding from `ModuleCat A`
       for every finite-dimensional `k`-algebra `A`.
2. **Kac's theorem on dimension vectors of indecomposable representations**:
   - `PaperLib.RepresentationType.kac_indecomposable_dimVector_iff_isKacPositiveRoot`
     (`megatheorem`): over an algebraically closed field `k`, for any finite quiver `Q` and
     dimension vector `d : Q → ℕ`, there exists a pointwise finite-dimensional indecomposable
     representation of `Q` with dimension vector `d` if and only if `d` is a positive Kac root
     (`IsKacPositiveRoot Q d`).
   - `@[megatheorem_corollary]` corollaries:
     - `PaperLib.RepresentationType.titsForm_le_one_of_indecomposable` (`q_Q(dim M) ≤ 1`),
     - `PaperLib.RepresentationType.titsForm_eq_one_iff_isKacPositiveRealRoot_of_indecomposable`
       (real roots ↔ `q = 1`, imaginary roots ↔ `q ≤ 0`).
3. **Base cases and sharpness witnesses (under standard Lean axioms)**:
   - `exists_indecomposable_dimVector_eq_iff_isKacPositiveRoot_of_isDynkinQuiver`: unconditional Kac
     theorem for every Dynkin quiver over an arbitrary field `k` under standard Lean axioms.
   - `PaperLib.RepresentationType.not_isDynkin_and_not_isEuclidean_twoA1`: on `A₁ ⊔ A₁`
     (`TwoA1Vertex`), the quiver is disconnected (hence neither Dynkin nor Euclidean), yet its Tits
     form is positive definite so it has finite representation type and is neither tame nor wild
     over any field `k` (showing connectedness cannot be omitted from the quiver trichotomy).
   - Together with `isTameQuiver_oneLoop`, `isWildQuiver_twoLoop`, `isWildQuiver_threeKronecker`,
     `isTameQuiver_and_isWildQuiver_threeKronecker_of_finite`,
     `exists_indecomposable_dimVector_eq_iff_isKacPositiveRoot_of_posDef`, and
     `not_exists_indecomposable_oneLoop_sum_one` from `TameWild` and `QuiverClassification`.

## Main declarations

- `PaperLib.RepresentationType.donovanFreislichNazarovaDrozd_quiver_trichotomy` (`megatheorem`)
- `PaperLib.RepresentationType.quiver_trichotomy_of_connected`,
  `PaperLib.RepresentationType.isTameQuiver_twoKronecker`,
  `PaperLib.RepresentationType.not_isWildQuiver_twoKronecker`,
  `PaperLib.RepresentationType.isWildQuiver_of_two_le_cyclomaticNumber`,
  `PaperLib.RepresentationType.exists_representationEmbedding_of_two_le_cyclomaticNumber`
  (`@[megatheorem_corollary]`)
- `PaperLib.RepresentationType.kac_indecomposable_dimVector_iff_isKacPositiveRoot` (`megatheorem`)
- `PaperLib.RepresentationType.titsForm_le_one_of_indecomposable`,
  `PaperLib.RepresentationType.titsForm_eq_one_iff_isKacPositiveRealRoot_of_indecomposable`
  (`@[megatheorem_corollary]`)
- `exists_indecomposable_dimVector_eq_iff_isKacPositiveRoot_of_isDynkinQuiver`,
  `PaperLib.RepresentationType.TwoA1Vertex`,
  `PaperLib.RepresentationType.not_isDynkin_and_not_isEuclidean_twoA1`
-/

public section

open RepresentationType

namespace PaperLib.RepresentationType

open TauCeti CategoryTheory CategoryTheory.Limits
open scoped BigOperators ModuleCat

universe u v w

/-! ### 1. The Donovan–Freislich–Nazarova–Drozd Trichotomy Megatheorem & Corollaries -/

section QuiverTrichotomy

/-- **Donovan–Freislich–Nazarova–Drozd quiver representation trichotomy**: for a connected finite
quiver `Q` over an algebraically closed field `k`:
1. `Q` has tame representation type over `k` iff `Q` is a Euclidean quiver;
2. `Q` has wild representation type over `k` iff `Q` is neither Dynkin nor Euclidean;
3. `Q` is not simultaneously at most tame and wild over `k`.

(P. Donovan and M. R. Freislich, *The Representation Theory of Finite Graphs and Associated
Algebras*, Carleton Math. Lecture Notes **5**, 1973; L. A. Nazarova, *Representations of quivers of
infinite type*, Math. USSR Izv. **7**, 1973, 749–792; Yu. A. Drozd, *Tame and wild matrix
problems*, Lecture Notes in Math. **832**, Springer, 1980, 242–258; W. W. Crawley-Boevey, *On tame
algebras and BOCS's*, Proc. London Math. Soc. (3) **56**, 1988, 451–483.) -/
megatheorem donovanFreislichNazarovaDrozd_quiver_trichotomy
    (k : Type u) (Q : Type v) [Field k] [IsAlgClosed k]
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (hconn : (Quiver.underlyingGraph Q).Connected) :
    (IsTameQuiver.{u, v, w} k Q ↔ IsEuclideanQuiver Q) ∧
    (IsWildQuiver.{u, v, w} k Q ↔ ¬ IsDynkinQuiver Q ∧ ¬ IsEuclideanQuiver Q) ∧
    ¬ (IsAtMostTameQuiver.{u, v, w} k Q ∧ IsWildQuiver.{u, v, w} k Q)

/-- **Exhaustive quiver representation trichotomy** over an algebraically closed field `k`: every
connected finite quiver `Q` satisfies one and only one of finite type (Dynkin), tame type
(Euclidean), or wild type (neither Dynkin nor Euclidean). -/
@[megatheorem_corollary]
theorem quiver_trichotomy_of_connected
    (k : Type u) (Q : Type v) [Field k] [IsAlgClosed k]
    [_root_.Quiver.{w} Q] [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (hconn : (Quiver.underlyingGraph Q).Connected) :
    (IsFiniteRepType.{u, v, w, u} k Q ∨ IsTameQuiver.{u, v, w} k Q ∨
      IsWildQuiver.{u, v, w} k Q) ∧
    ¬ (IsFiniteRepType.{u, v, w, u} k Q ∧ IsTameQuiver.{u, v, w} k Q) ∧
    ¬ (IsFiniteRepType.{u, v, w, u} k Q ∧ IsWildQuiver.{u, v, w} k Q) ∧
    ¬ (IsTameQuiver.{u, v, w} k Q ∧ IsWildQuiver.{u, v, w} k Q) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : ∀ a b : Q, Fintype (a ⟶ b) := fun a b ↦ Fintype.ofFinite (a ⟶ b)
  have htr := donovanFreislichNazarovaDrozd_quiver_trichotomy k Q hconn
  have hfin : IsFiniteRepType.{u, v, w, u} k Q ↔ IsDynkinQuiver Q :=
    isFiniteRepType_iff_isDynkinQuiver k hconn
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hd : IsDynkinQuiver Q
    · exact Or.inl (hfin.mpr hd)
    · by_cases he : IsEuclideanQuiver Q
      · exact Or.inr (Or.inl (htr.1.mpr he))
      · exact Or.inr (Or.inr (htr.2.1.mpr ⟨hd, he⟩))
  · rintro ⟨hf, ht⟩
    exact ht.1 hf
  · rintro ⟨hf, hw⟩
    exact (htr.2.1.mp hw).1 (hfin.mp hf)
  · rintro ⟨ht, hw⟩
    exact htr.2.2 ⟨ht.2, hw⟩

/-- Over an algebraically closed field `k`, the `2`-Kronecker quiver `Quiver.Kronecker (Fin 2)`
has **tame representation type** over `k`. -/
@[megatheorem_corollary]
theorem isTameQuiver_twoKronecker (k : Type u) [Field k] [IsAlgClosed k] :
    IsTameQuiver.{u, 0, 0} k (Quiver.Kronecker (Fin 2)) := by
  have htr := donovanFreislichNazarovaDrozd_quiver_trichotomy k (Quiver.Kronecker (Fin 2))
    isEuclideanQuiver_kronecker_fin_two.connected
  exact htr.1.mpr isEuclideanQuiver_kronecker_fin_two

/-- Over an algebraically closed field `k`, the `2`-Kronecker quiver `Quiver.Kronecker (Fin 2)` is
**not wild** over `k`. -/
@[megatheorem_corollary]
theorem not_isWildQuiver_twoKronecker (k : Type u) [Field k] [IsAlgClosed k] :
    ¬ IsWildQuiver.{u, 0, 0} k (Quiver.Kronecker (Fin 2)) := by
  have htr := donovanFreislichNazarovaDrozd_quiver_trichotomy k (Quiver.Kronecker (Fin 2))
    isEuclideanQuiver_kronecker_fin_two.connected
  intro hw
  exact (htr.2.1.mp hw).2 isEuclideanQuiver_kronecker_fin_two

/-- Every connected finite quiver with cyclomatic number `2 ≤ cyclomaticNumber Q` (equivalently
`|Q₀| + 1 ≤ |Q₁|`) has **wild representation type** over every algebraically closed field `k`. -/
@[megatheorem_corollary]
theorem isWildQuiver_of_two_le_cyclomaticNumber
    (k : Type u) (Q : Type v) [Field k] [IsAlgClosed k]
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (hconn : (Quiver.underlyingGraph Q).Connected)
    (hcyc : 2 ≤ cyclomaticNumber Q) :
    IsWildQuiver.{u, v, w} k Q := by
  have htr := donovanFreislichNazarovaDrozd_quiver_trichotomy k Q hconn
  exact htr.2.1.mpr (not_isDynkinQuiver_and_not_isEuclideanQuiver_of_two_le_cyclomaticNumber Q hcyc)

/-- Every connected finite quiver with cyclomatic number `2 ≤ cyclomaticNumber Q` (equivalently
`|Q₀| + 1 ≤ |Q₁|`) admits a representation embedding from `ModuleCat.{u} A` for **every**
finite-dimensional `k`-algebra `A` over an algebraically closed field `k`. -/
@[megatheorem_corollary]
theorem exists_representationEmbedding_of_two_le_cyclomaticNumber
    (k : Type u) (Q : Type v) [Field k] [IsAlgClosed k]
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (hconn : (Quiver.underlyingGraph Q).Connected)
    (hcyc : 2 ≤ cyclomaticNumber Q)
    (A : Type*) [Ring A] [Algebra k A] [FiniteDimensional k A] :
    ∃ H : ModuleCat.{u} A ⥤ QuiverRep.{u, v, w, u} k Q, IsRepresentationEmbedding H :=
  (isWildQuiver_of_two_le_cyclomaticNumber k Q hconn hcyc)
    |>.exists_representationEmbedding_of_finiteDimensional A

end QuiverTrichotomy

/-! ### 2. Kac's Theorem Megatheorem & Corollaries -/

section KacTheorem

/-- **Kac's theorem on dimension vectors of indecomposable representations**: over an algebraically
closed field `k`, for any finite quiver `Q` and dimension vector `d : Q → ℕ`, there exists a
pointwise finite-dimensional indecomposable representation `M : QuiverRep.{u, v, w, u} k Q` with
`dimVector M = d` if and only if `d` is a positive Kac root (`IsKacPositiveRoot Q d`).

(V. G. Kac, *Infinite root systems, representations of graphs and invariant theory*, Invent. Math.
**56**, 1980, 57–92; V. G. Kac, *Infinite root systems, representations of graphs and invariant
theory II*, J. Algebra **78**, 1982, 141–162.) -/
megatheorem kac_indecomposable_dimVector_iff_isKacPositiveRoot
    (k : Type u) (Q : Type v) [Field k] [IsAlgClosed k]
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q]
    (d : Q → ℕ) :
    (∃ M : QuiverRep.{u, v, w, u} k Q,
        Indecomposable M ∧ IsFinDim k Q M ∧ dimVector M = d) ↔
      IsKacPositiveRoot Q d

/-- Over an algebraically closed field `k`, the dimension vector `d = dimVector M` of every
pointwise finite-dimensional indecomposable representation `M` of a finite quiver `Q` satisfies
`titsForm Q d ≤ 1`. -/
@[megatheorem_corollary]
theorem titsForm_le_one_of_indecomposable
    (k : Type u) (Q : Type v) [Field k] [IsAlgClosed k]
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (M : QuiverRep.{u, v, w, u} k Q) (hM : Indecomposable M) (hfd : IsFinDim k Q M) :
    titsForm Q (fun v ↦ (dimVector M v : ℤ)) ≤ 1 := by
  classical
  have hkac : IsKacPositiveRoot Q (dimVector M) :=
    (kac_indecomposable_dimVector_iff_isKacPositiveRoot k Q (dimVector M)).mp
      ⟨M, hM, hfd, rfl⟩
  rcases hkac with hre | him
  · exact le_of_eq hre.titsForm_eq_one.2
  · exact him.titsForm_nonpos.2.trans zero_le_one

/-- Over an algebraically closed field `k`, for any finite-dimensional indecomposable
representation `M` of a finite quiver `Q`:
- `dimVector M` is a positive real Kac root iff `titsForm Q (dimVector M) = 1`;
- `dimVector M` is a positive imaginary Kac root iff `titsForm Q (dimVector M) ≤ 0`. -/
@[megatheorem_corollary]
theorem titsForm_eq_one_iff_isKacPositiveRealRoot_of_indecomposable
    (k : Type u) (Q : Type v) [Field k] [IsAlgClosed k]
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q]
    (M : QuiverRep.{u, v, w, u} k Q) (hM : Indecomposable M) (hfd : IsFinDim k Q M) :
    (IsKacPositiveRealRoot Q (dimVector M) ↔ titsForm Q (dimVector M ·) = 1) ∧
    (IsKacPositiveImaginaryRoot Q (dimVector M) ↔ titsForm Q (dimVector M ·) ≤ 0) := by
  have hkac : IsKacPositiveRoot Q (dimVector M) :=
    (kac_indecomposable_dimVector_iff_isKacPositiveRoot k Q (dimVector M)).mp
      ⟨M, hM, hfd, rfl⟩
  constructor
  · constructor
    · intro hre
      exact hre.titsForm_eq_one.2
    · intro h1
      rcases hkac with hre | him
      · exact hre
      · exfalso
        have h0 := him.titsForm_nonpos.2
        linarith
  · constructor
    · intro him
      exact him.titsForm_nonpos.2
    · intro hle
      rcases hkac with hre | him
      · exfalso
        have h1 := hre.titsForm_eq_one.2
        linarith
      · exact him

end KacTheorem

/-! ### 3. Unmarked Base Cases (under standard Lean axioms) & Connectedness Sharpness -/

section Sharpness

/-- **Unconditional Kac's theorem for Dynkin quivers** over **every** field `k` under standard Lean
axioms: for any Dynkin quiver `Q`, there exists a pointwise finite-dimensional indecomposable
representation of `Q` over `k` with dimension vector `d` if and only if `d` is a positive Kac root
(`IsKacPositiveRoot Q d`). -/
theorem exists_indecomposable_dimVector_eq_iff_isKacPositiveRoot_of_isDynkinQuiver
    (k : Type u) (Q : Type v) [Field k] [_root_.Quiver.{w} Q]
    [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q]
    (hdyn : IsDynkinQuiver Q) (d : Q → ℕ) :
    (∃ M : QuiverRep.{u, v, w, max u v w} k Q,
        Indecomposable M ∧ IsFinDim k Q M ∧ dimVector M = d) ↔
      IsKacPositiveRoot Q d := by
  have hpd : (titsForm Q).PosDef :=
    (titsForm_posDef_iff_card_hom_add_card_hom_le_one_and_exists_dynkinType_iso hdyn.connected).mpr
      hdyn.2
  exact exists_indecomposable_dimVector_eq_iff_isKacPositiveRoot_of_posDef hpd d

/-- **Edgeless two-vertex quiver `A₁ ⊔ A₁`**: two vertices with no arrows, whose underlying graph
is disconnected. -/
inductive TwoA1Vertex : Type
  | left
  | right
  deriving DecidableEq

instance twoA1VertexFintype : Fintype TwoA1Vertex where
  elems := {.left, .right}
  complete x := by cases x <;> simp

instance twoA1Quiver : _root_.Quiver.{0} TwoA1Vertex :=
  ⟨fun _ _ ↦ PEmpty⟩

instance twoA1Fintype (a b : TwoA1Vertex) : Fintype (a ⟶ b) :=
  inferInstanceAs (Fintype PEmpty)

/-- **Connectedness sharpness in the quiver trichotomy** (proved under standard Lean axioms):
the edgeless two-vertex quiver `TwoA1Vertex` (`A₁ ⊔ A₁`) is neither Dynkin nor Euclidean (since its
underlying graph is disconnected), yet its Tits form `d₀² + d₁²` is positive definite, so it has
finite representation type and is neither tame nor wild over **any** field `k`. -/
theorem not_isDynkin_and_not_isEuclidean_twoA1 (k : Type u) [Field k] :
    ¬ IsDynkinQuiver TwoA1Vertex ∧
    ¬ IsEuclideanQuiver TwoA1Vertex ∧
    (titsForm TwoA1Vertex).PosDef ∧
    IsFiniteRepType.{u, 0, 0, u} k TwoA1Vertex ∧
    ¬ IsTameQuiver.{u, 0, 0} k TwoA1Vertex ∧
    ¬ IsWildQuiver.{u, 0, 0} k TwoA1Vertex := by
  have hnotconn : ¬ (Quiver.underlyingGraph TwoA1Vertex).Connected := by
    intro hconn
    obtain ⟨w⟩ := hconn TwoA1Vertex.left TwoA1Vertex.right
    cases w with
    | cons hadj _ =>
      rcases (Quiver.underlyingGraph_adj.mp hadj).2 with h | h <;> exact h.elim PEmpty.elim
  have hnotdyn : ¬ IsDynkinQuiver TwoA1Vertex := fun h ↦ hnotconn h.1
  have hnoteuc : ¬ IsEuclideanQuiver TwoA1Vertex := fun h ↦ hnotconn h.connected
  have hpd : (titsForm TwoA1Vertex).PosDef := by
    intro d hd
    have heul : titsForm TwoA1Vertex d = ∑ i : TwoA1Vertex, d i * d i := by
      rw [titsForm_def, eulerForm_eq_sum_card]
      have h0 : ∑ i : TwoA1Vertex, ∑ j : TwoA1Vertex,
          (Fintype.card (i ⟶ j) : ℤ) * (d i * d j) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          have hc : Fintype.card (i ⟶ j) = 0 := by
            change Fintype.card PEmpty = 0
            exact Fintype.card_empty
          simp [hc]
      rw [h0, sub_zero]
    rw [heul]
    have hnonneg : ∀ i ∈ (Finset.univ : Finset TwoA1Vertex), 0 ≤ d i * d i := fun i _ ↦
      mul_self_nonneg (d i)
    obtain ⟨i0, hi0⟩ : ∃ i0 : TwoA1Vertex, d i0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (funext h)
    have hpos : 0 < d i0 * d i0 := mul_self_pos.mpr hi0
    exact lt_of_lt_of_le hpos (Finset.single_le_sum hnonneg (Finset.mem_univ i0))
  have hfin : IsFiniteRepType.{u, 0, 0, u} k TwoA1Vertex :=
    isFiniteRepType_of_titsForm_posDef.{u, 0, 0, u} hpd
  exact ⟨hnotdyn, hnoteuc, hpd, hfin, fun ht ↦ ht.1 hfin, fun hw ↦ hw.not_isFiniteRepType hfin⟩

end Sharpness

end PaperLib.RepresentationType
