/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.TypeSpace.StoneIsolation
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Semibiorthogonal
public import PaperLib.Topology.Sets.CantorBendixson
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Continuum
public import TauCeti.ModelTheory.Scott.NatPredicate

import PaperLib.ModelTheory.Semantics.Lindenbaum.Basic
import PaperLib.ModelTheory.Semantics.Lindenbaum.StoneDuality
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Topology.Types
import Mathlib.ModelTheory.Types
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.WLOG
import Mathlib.Topology.CantorBendixson
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Constructions
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.Order
import Mathlib.Topology.Perfect
import Mathlib.Topology.Separation.Basic
import TauCeti.ModelTheory.Semantics

/-!
# Cantor–Bendixson Rank, Perfect-Set Dichotomy, and Countable Stone Type Spaces

This module develops the Cantor–Bendixson theory of complete type spaces `T.CompleteType α` over
arbitrary first-order theories `T : L.Theory`, together with the perfect-set dichotomy,
characterizations of countable type spaces, compatibility with finite-order
`TopologicalSpace.cantorBendixsonRank`, and a rank-1 sharpness witness under standard Lean axioms.

## Main definitions

- `PaperLib.ModelTheory.MorleyKPTValued.stoneCBDerivative`: transfinite Cantor–Bendixson derivative
  on Stone type spaces `T.CompleteType α`.
- `PaperLib.ModelTheory.MorleyKPTValued.IsScatteredStoneSet`: scatteredness of a subset of
  `T.CompleteType α` via vanishing of its perfect kernel.
- `PaperLib.ModelTheory.MorleyKPTValued.stoneCBRankPoint`,
  `PaperLib.ModelTheory.MorleyKPTValued.stoneCBRank`, and
  `PaperLib.ModelTheory.MorleyKPTValued.stoneCBDegree`: ordinal Cantor–Bendixson rank and degree.
- `PaperLib.ModelTheory.MorleyKPTValued.natPredicateSingletonStructure`: singleton-predicate
  structure on `ℕ` providing a rank-1 scattered witness.

## Main results

- `PaperLib.ModelTheory.MorleyKPTValued.isScatteredSpace_iff_perfectKernel_eq_empty` and
  `PaperLib.ModelTheory.MorleyKPTValued.isScatteredStoneSet_tfae`: equivalences between empty
  perfect kernel, scatteredness, and absence of nonempty perfect subsets.
- `PaperLib.ModelTheory.MorleyKPTValued.cantorBendixsonRank_stoneSpace`: every nonempty closed
  scattered subset has successor vanishing ordinal `β + 1`, finite nonempty `β`-th derivative, and
  positive Cantor–Bendixson degree.
- `PaperLib.ModelTheory.MorleyKPTValued.stoneCBRank_le_natCast_iff_cantorBendixsonRank_le` and
  `PaperLib.ModelTheory.MorleyKPTValued.stoneCBRank_eq_natCast_iff_cantorBendixsonRank_eq`:
  compatibility with finite-order `TopologicalSpace.cantorBendixsonRank`.
- `PaperLib.ModelTheory.MorleyKPTValued.dense_isIsolated_of_isScatteredSpace`,
  `PaperLib.ModelTheory.MorleyKPTValued.card_completeType_le_sentence_of_isScatteredSpace`, and
  `PaperLib.ModelTheory.MorleyKPTValued.countable_completeType_of_isScatteredSpace`: density of
  isolated types and cardinality bounds on scattered type spaces.
- `PaperLib.ModelTheory.MorleyKPTValued.exists_continuous_surjection_cantor_of_not_isScatteredSpace`
  and `PaperLib.ModelTheory.MorleyKPTValued.continuum_le_card_completeType_of_not_isScatteredSpace`:
  continuous Cantor surjection and continuum lower bound on non-scattered type spaces.
- `PaperLib.ModelTheory.MorleyKPTValued.countableTypeSpaces_iff_scattered_allCBFinite` and
  `PaperLib.ModelTheory.MorleyKPTValued.isScattered_and_countable_of_finite_cantorBendixsonRank`:
  characterizations of countable type spaces.
- `PaperLib.ModelTheory.MorleyKPTValued.stoneCBRank_natPredicate_singleton`: rank-1 sharpness
  witness.

## References

- A. S. Kechris, *Classical Descriptive Set Theory*, Springer, 1995.
- M. Morley, *Categoricity in power*, Trans. Amer. Math. Soc. 114 (1965), 514–538.
- D. Marker, *Model Theory: An Introduction*, Springer, 2002.
- K. Tent and M. Ziegler, *A Course in Model Theory*, Cambridge University Press, 2012.
-/

public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Theory
open Set TopologicalSpace
open scoped CantorBendixson Cardinal Topology

universe u v w

/-! ### Private Compact-Discrete and Transfinite Stabilization Helpers -/

section PrivateTopoHelpers

private lemma mem_relDerivedSet_iff_not_isOpen_singleton {X : Type*} [TopologicalSpace X]
    {s : Set X} {x : s} :
    (x : X) ∈ relDerivedSet s ↔ ¬ IsOpen ({x} : Set s) := by
  rw [relDerivedSet_apply, Set.mem_inter_iff, and_iff_left x.2, mem_derivedSet,
    accPt_principal_iff_nhdsWithin, isOpen_singleton_iff_punctured_nhds,
    nhds_ne_subtype_eq_bot_iff, ← nhdsWithin_inter', ← Set.sdiff_eq_compl_inter, Filter.neBot_iff]

private lemma isOpen_singleton_subspace_iff {X : Type*} [TopologicalSpace X] {s : Set X} {x : s} :
    IsOpen ({x} : Set s) ↔ ∃ U : Set X, IsOpen U ∧ U ∩ s = {(x : X)} := by
  rw [isOpen_induced_iff]
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext y
    constructor
    · rintro ⟨hyU, hys⟩
      have hy : (⟨y, hys⟩ : s) ∈ (Subtype.val : s → X) ⁻¹' U := hyU
      rw [h, Set.mem_singleton_iff] at hy
      exact congrArg Subtype.val hy
    · rintro rfl
      have hx : x ∈ (Subtype.val : s → X) ⁻¹' U := by rw [h]; rfl
      exact ⟨hx, x.2⟩
  · ext ⟨y, hys⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hyU
      have hy : y ∈ U ∩ s := ⟨hyU, hys⟩
      rw [h, Set.mem_singleton_iff] at hy
      exact Subtype.ext hy
    · intro hyx
      have hx : (x : X) ∈ U ∩ s := by rw [h]; rfl
      have hy : y = (x : X) := congrArg Subtype.val hyx
      rw [hy]
      exact hx.1

private noncomputable def cbRankAux {X : Type u} [TopologicalSpace X] (s : Set X) : Ordinal.{u} :=
  sInf {a : Ordinal.{u} | sᵈ[a + 1] = sᵈ[a]}

private lemma cbRankAux_stabilizing_nonempty {X : Type u} [TopologicalSpace X] (s : Set X) :
    {a : Ordinal.{u} | sᵈ[a + 1] = sᵈ[a]}.Nonempty := by
  obtain ⟨a, ha⟩ := _root_.iteratedDerivedSet_mem_fixedPoints s
  refine ⟨a, ?_⟩
  change sᵈ[a + 1] = sᵈ[a]
  rw [_root_.iteratedDerivedSet_succ, Function.mem_fixedPoints_iff.mp ha]

private lemma iteratedDerivedSet_cbRankAux_succ {X : Type u} [TopologicalSpace X] (s : Set X) :
    sᵈ[cbRankAux s + 1] = sᵈ[cbRankAux s] :=
  csInf_mem (cbRankAux_stabilizing_nonempty s)

private lemma perfectKernel_eq_iteratedDerivedSet_cbRankAux {X : Type u} [TopologicalSpace X]
    (s : Set X) :
    _root_.perfectKernel s = sᵈ[cbRankAux s] :=
  _root_.perfectKernel_eq_iteratedDerivedSet_of_mem_fixedPoints
    (_root_.mem_fixedPoints_of_iteratedDerivedSet_succ_eq (iteratedDerivedSet_cbRankAux_succ s))

private lemma lt_cbRankAux_iff {X : Type u} [TopologicalSpace X] {s : Set X} {a : Ordinal.{u}} :
    a < cbRankAux s ↔ sᵈ[a + 1] ≠ sᵈ[a] := by
  refine ⟨fun hlt heq ↦ hlt.not_ge (csInf_le' heq), fun hne ↦ ?_⟩
  by_contra hle
  push Not at hle
  have h1 : sᵈ[a + 1] = _root_.perfectKernel s := by
    refine Set.Subset.antisymm ?_ (_root_.perfectKernel_subset_iteratedDerivedSet s (a + 1))
    rw [perfectKernel_eq_iteratedDerivedSet_cbRankAux]
    exact _root_.iteratedDerivedSet_antitone s (hle.trans (Order.le_succ a))
  have h2 : sᵈ[a] = _root_.perfectKernel s := by
    refine Set.Subset.antisymm ?_ (_root_.perfectKernel_subset_iteratedDerivedSet s a)
    rw [perfectKernel_eq_iteratedDerivedSet_cbRankAux]
    exact _root_.iteratedDerivedSet_antitone s hle
  exact hne (h1.trans h2.symm)

private lemma iteratedDerivedSet_nonempty_of_lt_cbRankAux {X : Type u} [TopologicalSpace X]
    {s : Set X} {a : Ordinal.{u}} (h : a < cbRankAux s) : (sᵈ[a]).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro h0
  have hsucc : sᵈ[a + 1] = ∅ := by
    rw [_root_.iteratedDerivedSet_succ, h0]
    exact Set.subset_empty_iff.mp relDerivedSet_subset
  exact lt_cbRankAux_iff.mp h (hsucc.trans h0.symm)

private lemma cbRank_eq_zero_or_exists_succ_of_isCompact {X : Type u} [TopologicalSpace X]
    {s : Set X} (hcomp : IsCompact s) (hclosed : IsClosed s)
    (hker : _root_.perfectKernel s = ∅) :
    cbRankAux s = 0 ∨ ∃ β : Ordinal.{u}, cbRankAux s = β + 1 := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit (cbRankAux s) with h0 | ⟨β, hβ⟩ | hlim
  · exact Or.inl h0
  · exact Or.inr ⟨β, by simpa [Order.succ_eq_add_one] using hβ.symm⟩
  · exfalso
    have : Nonempty (Set.Iio (cbRankAux s)) := ⟨⟨0, hlim.bot_lt⟩⟩
    have hdir : Directed (· ⊇ ·) (fun b : Set.Iio (cbRankAux s) ↦ sᵈ[b.1]) := by
      intro b₁ b₂
      refine ⟨⟨max b₁.1 b₂.1, Set.mem_Iio.mpr (max_lt b₁.2 b₂.2)⟩, ?_, ?_⟩
      · exact _root_.iteratedDerivedSet_antitone s (le_max_left b₁.1 b₂.1)
      · exact _root_.iteratedDerivedSet_antitone s (le_max_right b₁.1 b₂.1)
    have hne : ∀ b : Set.Iio (cbRankAux s), (sᵈ[b.1]).Nonempty :=
      fun b ↦ iteratedDerivedSet_nonempty_of_lt_cbRankAux b.2
    have hcl : ∀ b : Set.Iio (cbRankAux s), IsClosed sᵈ[b.1] :=
      fun b ↦ _root_.isClosed_iteratedDerivedSet hclosed b.1
    have hcp : ∀ b : Set.Iio (cbRankAux s), IsCompact sᵈ[b.1] := fun b ↦
      hcomp.of_isClosed_subset (hcl b)
        (by simpa using _root_.iteratedDerivedSet_antitone s (zero_le : 0 ≤ b.1))
    have hinter : (⋂ b : Set.Iio (cbRankAux s), sᵈ[b.1]).Nonempty :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ hdir hne hcp hcl
    have hlim' : sᵈ[cbRankAux s] = ⋂ b : Set.Iio (cbRankAux s), sᵈ[b.1] := by
      rw [_root_.iteratedDerivedSet_limit hlim]
      ext x
      simp only [Set.mem_iInter, Set.mem_Iio, Subtype.forall]
    rw [← hlim', ← perfectKernel_eq_iteratedDerivedSet_cbRankAux, hker] at hinter
    exact hinter.ne_empty rfl

private lemma finite_of_isCompact_of_relDerivedSet_empty {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (hrel : relDerivedSet K = ∅) : K.Finite := by
  classical
  have hopen : ∀ x ∈ K, ∃ U : Set X, IsOpen U ∧ U ∩ K = {x} := fun x hx ↦
    isOpen_singleton_subspace_iff.mp <| Classical.not_not.mp fun hn ↦ by
      have h := (mem_relDerivedSet_iff_not_isOpen_singleton (s := K) (x := ⟨x, hx⟩)).mpr hn
      rw [hrel] at h; exact Set.notMem_empty x h
  choose U hUopen hUinter using hopen
  have hcov : K ⊆ ⋃ x : K, U x.1 x.2 := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ((Set.ext_iff.mp (hUinter x hx) x).mpr rfl).1⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K ↦ U x.1 x.2) (fun x ↦ hUopen x.1 x.2) hcov
  refine (t.image Subtype.val).finite_toSet.subset fun y hy ↦ ?_
  obtain ⟨x, hxt, hyU⟩ := Set.mem_iUnion₂.mp (ht hy)
  have hyx : y = x.1 := Set.mem_singleton_iff.mp ((Set.ext_iff.mp (hUinter x.1 x.2) y).mp ⟨hyU, hy⟩)
  exact hyx ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hxt)

end PrivateTopoHelpers

namespace PaperLib.ModelTheory.MorleyKPTValued

/-! ### 1. Cantor–Bendixson Derivatives, Rank, and Degree on Stone Type Spaces -/

/-- A topological space `X` is scattered (`TopologicalSpace.IsScatteredSpace X`) if and only if
the perfect kernel of `Set.univ : Set X` is empty. -/
theorem isScatteredSpace_iff_perfectKernel_eq_empty {X : Type*} [TopologicalSpace X] :
    IsScatteredSpace X ↔ _root_.perfectKernel (Set.univ : Set X) = ∅ := by
  rw [isScatteredSpace_iff]
  refine ⟨fun hsc ↦ ?_, fun hker s hs ↦ ?_⟩
  · by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨y, hy, U, hUo, hUeq⟩ := hsc _ ⟨x, hx⟩
    have hiso : IsOpen ({(⟨y, hy⟩ : _root_.perfectKernel (Set.univ : Set X))} :
        Set (_root_.perfectKernel (Set.univ : Set X))) :=
      isOpen_singleton_subspace_iff.mpr ⟨U, hUo, hUeq⟩
    have hnot : y ∉ relDerivedSet (_root_.perfectKernel (Set.univ : Set X)) :=
      mt (mem_relDerivedSet_iff_not_isOpen_singleton
        (s := _root_.perfectKernel (Set.univ : Set X)) (x := ⟨y, hy⟩)).mp (not_not.mpr hiso)
    have hpre : Preperfect (_root_.perfectKernel (Set.univ : Set X)) :=
      (_root_.perfect_perfectKernel isClosed_univ).acc
    exact hnot ((_root_.preperfect_iff_eq_relDerivedSet.mp hpre) ▸ hy)
  · by_contra hno
    push Not at hno
    have hsub : s ⊆ relDerivedSet s := fun x hx ↦
      (mem_relDerivedSet_iff_not_isOpen_singleton (s := s) (x := ⟨x, hx⟩)).mpr fun hiso ↦
        let ⟨U, hUo, hUeq⟩ := isOpen_singleton_subspace_iff.mp hiso
        hno x hx U hUo hUeq
    have hpre : Preperfect s :=
      _root_.preperfect_iff_eq_relDerivedSet.mpr (Set.Subset.antisymm hsub relDerivedSet_subset)
    have hsub_ker : s ⊆ _root_.perfectKernel (Set.univ : Set X) := Set.subset_iInter fun γ ↦ by
      rw [← _root_.iteratedDerivedSet_constant_iff_preperfect.mp hpre γ]
      exact _root_.iteratedDerivedSet_mono (Set.subset_univ s) γ
    rw [hker, Set.subset_empty_iff] at hsub_ker
    exact hs.ne_empty hsub_ker

section StoneCantorBendixson

variable {L : Language.{u, v}} {T : L.Theory} {α : Type w}

/-- The $\gamma$-th Cantor–Bendixson derivative of a subset $F$ of $S_\alpha(T)$. -/
@[expose] def stoneCBDerivative (F : Set (T.CompleteType α)) (γ : Ordinal.{max u v w}) :
    Set (T.CompleteType α) :=
  _root_.iteratedDerivedSet F γ

/-- Definitional unfolding of `stoneCBDerivative`. -/
theorem stoneCBDerivative_def (F : Set (T.CompleteType α)) (γ : Ordinal.{max u v w}) :
    stoneCBDerivative F γ = _root_.iteratedDerivedSet F γ := rfl

/-- The zeroth Cantor–Bendixson derivative is the set itself. -/
@[simp] theorem stoneCBDerivative_zero (F : Set (T.CompleteType α)) :
    stoneCBDerivative F 0 = F := _root_.iteratedDerivedSet_zero

/-- The successor Cantor–Bendixson derivative applies `relDerivedSet`. -/
@[simp] theorem stoneCBDerivative_succ (F : Set (T.CompleteType α)) (γ : Ordinal.{max u v w}) :
    stoneCBDerivative F (γ + 1) = relDerivedSet (stoneCBDerivative F γ) :=
  _root_.iteratedDerivedSet_succ

/-- At a limit ordinal $\gamma$, the Cantor–Bendixson derivative is the intersection of earlier
derivatives. -/
theorem stoneCBDerivative_limit (F : Set (T.CompleteType α)) {γ : Ordinal.{max u v w}}
    (hγ : Order.IsSuccLimit γ) :
    stoneCBDerivative F γ = ⋂ β : Set.Iio γ, stoneCBDerivative F β := by
  rw [stoneCBDerivative_def, _root_.iteratedDerivedSet_limit hγ]
  ext x
  simp only [Set.mem_iInter, Set.mem_Iio, Subtype.forall]
  rfl

/-- The Cantor–Bendixson derivative sequence is antitone in the ordinal parameter. -/
theorem stoneCBDerivative_antitone (F : Set (T.CompleteType α)) :
    Antitone (stoneCBDerivative F) := _root_.iteratedDerivedSet_antitone F

/-- Taking Cantor–Bendixson derivatives is monotone in the subset argument. -/
theorem stoneCBDerivative_mono {F G : Set (T.CompleteType α)} (hFG : F ⊆ G)
    (γ : Ordinal.{max u v w}) : stoneCBDerivative F γ ⊆ stoneCBDerivative G γ :=
  _root_.iteratedDerivedSet_mono hFG γ

/-- Every Cantor–Bendixson derivative of a closed subset is closed. -/
theorem isClosed_stoneCBDerivative {F : Set (T.CompleteType α)} (hF : IsClosed F)
    (γ : Ordinal.{max u v w}) : IsClosed (stoneCBDerivative F γ) :=
  _root_.isClosed_iteratedDerivedSet hF γ

/-- For a closed subset $F$, successor Cantor–Bendixson derivatives use `derivedSet`. -/
theorem stoneCBDerivative_succ_eq_derivedSet {F : Set (T.CompleteType α)} (hF : IsClosed F)
    (γ : Ordinal.{max u v w}) :
    stoneCBDerivative F (γ + 1) = derivedSet (stoneCBDerivative F γ) := by
  rw [stoneCBDerivative_succ, (isClosed_stoneCBDerivative hF γ).relDerivedSet_eq]

/-- For closed subsets $F$ and $G$, Cantor–Bendixson derivatives distribute over finite unions. -/
theorem stoneCBDerivative_union {F G : Set (T.CompleteType α)} (hF : IsClosed F)
    (hG : IsClosed G) (γ : Ordinal.{max u v w}) :
    stoneCBDerivative (F ∪ G) γ = stoneCBDerivative F γ ∪ stoneCBDerivative G γ := by
  induction γ using Ordinal.limitRecOn with
  | zero => simp only [stoneCBDerivative_zero]
  | add_one γ ih =>
    rw [stoneCBDerivative_succ_eq_derivedSet (hF.union hG),
      stoneCBDerivative_succ_eq_derivedSet hF, stoneCBDerivative_succ_eq_derivedSet hG, ih,
      derivedSet_union]
  | limit γ hγ ih =>
    refine Set.Subset.antisymm (fun x hx ↦ ?_)
      (Set.union_subset (stoneCBDerivative_mono Set.subset_union_left γ)
        (stoneCBDerivative_mono Set.subset_union_right γ))
    rw [stoneCBDerivative_limit _ hγ, Set.mem_iInter] at hx
    by_contra hnot
    rw [Set.mem_union, not_or, stoneCBDerivative_limit _ hγ, stoneCBDerivative_limit _ hγ,
      Set.mem_iInter, Set.mem_iInter] at hnot
    push Not at hnot
    obtain ⟨⟨⟨β₁, hβ₁⟩, h₁⟩, ⟨⟨β₂, hβ₂⟩, h₂⟩⟩ := hnot
    have hmax : max β₁ β₂ < γ := max_lt (Set.mem_Iio.mp hβ₁) (Set.mem_Iio.mp hβ₂)
    have hmem := hx ⟨max β₁ β₂, Set.mem_Iio.mpr hmax⟩
    rw [ih _ hmax] at hmem
    exact hmem.elim (fun h ↦ h₁ (stoneCBDerivative_antitone F (le_max_left _ _) h))
      fun h ↦ h₂ (stoneCBDerivative_antitone G (le_max_right _ _) h)

/-- A subset $F \subseteq S_\alpha(T)$ is *scattered* if its perfect kernel is empty. -/
@[expose] def IsScatteredStoneSet (F : Set (T.CompleteType α)) : Prop :=
  _root_.perfectKernel F = ∅

/-- Definitional unfolding of `IsScatteredStoneSet`. -/
theorem isScatteredStoneSet_def (F : Set (T.CompleteType α)) :
    IsScatteredStoneSet F = (_root_.perfectKernel F = ∅) := rfl

/-- Characterization of `IsScatteredStoneSet` via empty perfect kernel. -/
@[simp] theorem isScatteredStoneSet_iff (F : Set (T.CompleteType α)) :
    IsScatteredStoneSet F ↔ _root_.perfectKernel F = ∅ := Iff.rfl

/-- Equivalent characterizations of scatteredness for a closed subset $F \subseteq S_\alpha(T)$. -/
theorem isScatteredStoneSet_tfae {F : Set (T.CompleteType α)} (hF : IsClosed F) :
    List.TFAE
      [IsScatteredStoneSet F,
       ∀ s ⊆ F, s.Nonempty → ∃ x ∈ s, x ∉ relDerivedSet s,
       ∀ P ⊆ F, Perfect P → P = ∅] := by
  tfae_have 1 → 2 := fun hker s hsF hne ↦ by
    by_contra hno; push Not at hno
    have hpre : Preperfect s := fun x hx ↦ (hno x hx).1
    have hsub : s ⊆ _root_.perfectKernel F := Set.subset_iInter fun γ ↦ by
      rw [← _root_.iteratedDerivedSet_constant_iff_preperfect.mp hpre γ]
      exact _root_.iteratedDerivedSet_mono hsF γ
    rw [(isScatteredStoneSet_iff F).mp hker, Set.subset_empty_iff] at hsub
    exact hne.ne_empty hsub
  tfae_have 2 → 3 := fun hiso P hPF hP ↦ by
    by_contra hne
    obtain ⟨x, hxP, hxnot⟩ := hiso P hPF (Set.nonempty_iff_ne_empty.mpr hne)
    exact hxnot ((_root_.preperfect_iff_eq_relDerivedSet.mp hP.acc) ▸ hxP)
  tfae_have 3 → 1 := fun hnoP ↦
    hnoP _ (_root_.perfectKernel_subset F) (_root_.perfect_perfectKernel hF)
  tfae_finish

/-- Pointwise Cantor–Bendixson rank of $p \in S_\alpha(T)$ in `WithTop Ordinal`. -/
@[expose] noncomputable def stoneCBRankPoint (p : T.CompleteType α) :
    WithTop Ordinal.{max u v w} := by
  classical
  exact if ∃ γ : Ordinal.{max u v w},
      p ∉ stoneCBDerivative (Set.univ : Set (T.CompleteType α)) (γ + 1)
    then ((sInf {γ : Ordinal.{max u v w} |
      p ∉ stoneCBDerivative (Set.univ : Set (T.CompleteType α)) (γ + 1)} :
        Ordinal.{max u v w}) : WithTop Ordinal.{max u v w})
    else (⊤ : WithTop Ordinal.{max u v w})

/-- Definitional unfolding of `stoneCBRankPoint`. -/
theorem stoneCBRankPoint_def (p : T.CompleteType α) :
    stoneCBRankPoint p =
      @ite (WithTop Ordinal.{max u v w})
        (∃ γ : Ordinal.{max u v w},
          p ∉ stoneCBDerivative (Set.univ : Set (T.CompleteType α)) (γ + 1))
        (Classical.propDecidable _)
        ((sInf {γ : Ordinal.{max u v w} |
          p ∉ stoneCBDerivative (Set.univ : Set (T.CompleteType α)) (γ + 1)} :
            Ordinal.{max u v w}) : WithTop Ordinal.{max u v w})
        (⊤ : WithTop Ordinal.{max u v w}) := by
  classical
  rfl

/-- Setwise Cantor–Bendixson rank of $F \subseteq S_\alpha(T)$ in `WithTop Ordinal`. -/
@[expose] noncomputable def stoneCBRank (F : Set (T.CompleteType α)) :
    WithTop Ordinal.{max u v w} := by
  classical
  exact if ∃ γ : Ordinal.{max u v w}, stoneCBDerivative F (γ + 1) = ∅
    then ((sInf {γ : Ordinal.{max u v w} | stoneCBDerivative F (γ + 1) = ∅} :
        Ordinal.{max u v w}) : WithTop Ordinal.{max u v w})
    else (⊤ : WithTop Ordinal.{max u v w})

/-- Definitional unfolding of `stoneCBRank`. -/
theorem stoneCBRank_def (F : Set (T.CompleteType α)) :
    stoneCBRank F =
      @ite (WithTop Ordinal.{max u v w})
        (∃ γ : Ordinal.{max u v w}, stoneCBDerivative F (γ + 1) = ∅)
        (Classical.propDecidable _)
        ((sInf {γ : Ordinal.{max u v w} | stoneCBDerivative F (γ + 1) = ∅} :
          Ordinal.{max u v w}) : WithTop Ordinal.{max u v w})
        (⊤ : WithTop Ordinal.{max u v w}) := by
  classical
  rfl

/-- Cantor–Bendixson degree of $F \subseteq S_\alpha(T)$. -/
@[expose] noncomputable def stoneCBDegree (F : Set (T.CompleteType α)) : ℕ :=
  match stoneCBRank F with
  | (β : Ordinal.{max u v w}) => (stoneCBDerivative F β).ncard
  | ⊤ => 0

/-- Definitional unfolding of `stoneCBDegree`. -/
theorem stoneCBDegree_def (F : Set (T.CompleteType α)) :
    stoneCBDegree F =
      match stoneCBRank F with
      | (β : Ordinal.{max u v w}) => (stoneCBDerivative F β).ncard
      | ⊤ => 0 := rfl

/-- Evaluation of `stoneCBDegree F` when `stoneCBRank F` is an ordinal `β`. -/
theorem stoneCBDegree_of_eq_coe {F : Set (T.CompleteType α)} {β : Ordinal.{max u v w}}
    (h : stoneCBRank F = (β : WithTop Ordinal.{max u v w})) :
    stoneCBDegree F = (stoneCBDerivative F β).ncard := by
  rw [stoneCBDegree_def, h]

/-- A point $p \in S_\alpha(T)$ has finite ordinal rank iff it lies outside the perfect kernel. -/
theorem stoneCBRankPoint_lt_top_iff (p : T.CompleteType α) :
    stoneCBRankPoint p < ⊤ ↔
      p ∉ _root_.perfectKernel (Set.univ : Set (T.CompleteType α)) := by
  classical
  rw [stoneCBRankPoint_def]
  split_ifs with h
  · simp only [WithTop.coe_lt_top, true_iff]
    obtain ⟨γ, hγ⟩ := h
    exact fun hker ↦ hγ (_root_.perfectKernel_subset_iteratedDerivedSet _ (γ + 1) hker)
  · simp only [lt_self_iff_false, false_iff, not_not]
    push Not at h
    exact Set.mem_iInter.mpr fun γ ↦ stoneCBDerivative_antitone Set.univ (Order.le_succ γ) (h γ)

/-- Characterization of `stoneCBRankPoint p = β` as belonging to $S_\alpha(T)^{(\beta)} \setminus
S_\alpha(T)^{(\beta + 1)}$. -/
theorem stoneCBRankPoint_eq_iff {p : T.CompleteType α} {β : Ordinal.{max u v w}} :
    stoneCBRankPoint p = (β : WithTop Ordinal.{max u v w}) ↔
      p ∈ stoneCBDerivative (Set.univ : Set (T.CompleteType α)) β ∧
        p ∉ stoneCBDerivative (Set.univ : Set (T.CompleteType α)) (β + 1) := by
  classical
  rw [stoneCBRankPoint_def]
  split_ifs with h
  · rw [WithTop.coe_eq_coe]
    let S : Set Ordinal.{max u v w} :=
      {γ | p ∉ stoneCBDerivative (Set.univ : Set (T.CompleteType α)) (γ + 1)}
    have hSne : S.Nonempty := h
    refine ⟨fun hEq ↦ ⟨?_, hEq ▸ csInf_mem hSne⟩, fun ⟨hmem, hnot⟩ ↦
      le_antisymm (csInf_le' hnot) (by
        by_contra hlt; push Not at hlt
        exact (csInf_mem hSne)
          (stoneCBDerivative_antitone Set.univ (Order.succ_le_of_lt hlt) hmem))⟩
    induction β using Ordinal.limitRecOn with
    | zero => simp only [stoneCBDerivative_zero, Set.mem_univ]
    | add_one δ _ =>
      by_contra hnot
      have hle : sInf S ≤ δ := csInf_le' hnot
      rw [hEq] at hle; exact (Order.lt_succ δ).not_ge hle
    | limit δ hδ _ =>
      rw [stoneCBDerivative_limit _ hδ, Set.mem_iInter]
      rintro ⟨η, hη⟩; by_contra hnot
      have hle : sInf S ≤ η :=
        csInf_le' fun hm ↦ hnot (stoneCBDerivative_antitone Set.univ (Order.le_succ η) hm)
      rw [hEq] at hle; exact hη.not_ge hle
  · simp only [WithTop.top_ne_coe, false_iff, not_and, not_not]
    push Not at h; exact fun _ ↦ h β

/-- Pointwise Cantor–Bendixson rank `0` characterizes isolated types in $S_\alpha(T)$. -/
theorem stoneCBRankPoint_eq_zero_iff (p : T.CompleteType α) :
    stoneCBRankPoint p = (0 : Ordinal.{max u v w}) ↔
      PaperLib.FirstOrder.Language.Theory.CompleteType.IsIsolated p := by
  rw [stoneCBRankPoint_eq_iff, stoneCBDerivative_zero]
  have h1 : stoneCBDerivative (Set.univ : Set (T.CompleteType α)) (0 + 1) =
      relDerivedSet (Set.univ : Set (T.CompleteType α)) := by
    rw [stoneCBDerivative_succ, stoneCBDerivative_zero]
  rw [h1, PaperLib.FirstOrder.Language.Theory.CompleteType.isIsolated_iff_isOpen_singleton]
  have hrel : p ∈ relDerivedSet (Set.univ : Set (T.CompleteType α)) ↔
      ¬ IsOpen ({p} : Set (T.CompleteType α)) := by
    rw [mem_relDerivedSet_iff_not_isOpen_singleton
      (s := (Set.univ : Set (T.CompleteType α))) (x := ⟨p, Set.mem_univ p⟩)]
    refine not_congr ⟨fun hop ↦ ?_, fun hop ↦
      isOpen_induced_iff.mpr ⟨{p}, hop, by ext x; simp [Subtype.ext_iff]⟩⟩
    obtain ⟨U, hUo, hUpre⟩ := isOpen_induced_iff.mp hop
    have hUeq : U = {p} := by
      ext x; simpa using Set.ext_iff.mp hUpre ⟨x, Set.mem_univ x⟩
    exact hUeq ▸ hUo
  simp only [Set.mem_univ, true_and, hrel, not_not]

/-- Setwise Cantor–Bendixson rank is at most $\beta$ iff $F^{(\beta + 1)} = \emptyset$. -/
theorem stoneCBRank_le_iff {F : Set (T.CompleteType α)} {β : Ordinal.{max u v w}} :
    stoneCBRank F ≤ (β : WithTop Ordinal.{max u v w}) ↔ stoneCBDerivative F (β + 1) = ∅ := by
  classical
  rw [stoneCBRank_def]
  split_ifs with h
  · rw [WithTop.coe_le_coe]
    let S : Set Ordinal.{max u v w} := {γ | stoneCBDerivative F (γ + 1) = ∅}
    have hSne : S.Nonempty := h
    exact ⟨fun hle ↦ Set.eq_empty_of_subset (stoneCBDerivative_antitone F (Order.succ_le_succ hle))
      (csInf_mem hSne), fun h0 ↦ csInf_le' h0⟩
  · simp only [top_le_iff, WithTop.coe_ne_top, false_iff]
    exact fun h0 ↦ h ⟨β, h0⟩

/-- A closed subset $F \subseteq S_\alpha(T)$ has ordinal rank $< \top$ iff it is scattered. -/
theorem stoneCBRank_lt_top_iff {F : Set (T.CompleteType α)} (hF : IsClosed F) :
    stoneCBRank F < ⊤ ↔ IsScatteredStoneSet F := by
  classical
  refine ⟨fun hlt ↦ ?_, fun hsc ↦ ?_⟩
  · rw [stoneCBRank_def] at hlt
    split_ifs at hlt with h
    · obtain ⟨γ, hγ⟩ := h
      exact Set.eq_empty_of_subset
        (_root_.perfectKernel_subset_iteratedDerivedSet F (γ + 1)) hγ
    · exact False.elim (lt_irrefl _ hlt)
  · have hker : _root_.perfectKernel F = ∅ := (isScatteredStoneSet_iff F).mp hsc
    rcases cbRank_eq_zero_or_exists_succ_of_isCompact hF.isCompact hF hker with
      h0 | ⟨β, hβ⟩
    · have hemp : F = ∅ := by
        have h1 := perfectKernel_eq_iteratedDerivedSet_cbRankAux F
        rw [hker, h0, _root_.iteratedDerivedSet_zero] at h1; exact h1.symm
      have hle : stoneCBRank F ≤ (0 : Ordinal.{max u v w}) :=
        stoneCBRank_le_iff.mpr (Set.eq_empty_of_subset (stoneCBDerivative_antitone F zero_le)
          (by rw [stoneCBDerivative_zero, hemp]))
      exact lt_of_le_of_lt hle (WithTop.coe_lt_top _)
    · have h0 : stoneCBDerivative F (β + 1) = ∅ := by
        have h1 := perfectKernel_eq_iteratedDerivedSet_cbRankAux F
        rw [hker, hβ] at h1; exact h1.symm
      exact lt_of_le_of_lt (stoneCBRank_le_iff.mpr h0) (WithTop.coe_lt_top _)

/-- **Cantor–Bendixson Rank and Degree Theorem on Stone Type Spaces**: for any nonempty closed
scattered subset $F \subseteq S_\alpha(T)$, compactness forces the first vanishing derivative to be
a successor $\beta + 1$, so `stoneCBRank F = β`, $F^{(\beta)}$ is nonempty, discrete, and finite,
and `1 ≤ stoneCBDegree F = (stoneCBDerivative F β).ncard`. -/
theorem cantorBendixsonRank_stoneSpace {F : Set (T.CompleteType α)}
    (hF : IsClosed F) (hne : F.Nonempty) (hsc : IsScatteredStoneSet F) :
    ∃ β : Ordinal.{max u v w},
      stoneCBRank F = (β : WithTop Ordinal.{max u v w}) ∧
      (stoneCBDerivative F β).Nonempty ∧
      stoneCBDerivative F (β + 1) = ∅ ∧
      (stoneCBDerivative F β).Finite ∧
      stoneCBDegree F = (stoneCBDerivative F β).ncard ∧
      1 ≤ stoneCBDegree F := by
  have hker : _root_.perfectKernel F = ∅ := (isScatteredStoneSet_iff F).mp hsc
  rcases cbRank_eq_zero_or_exists_succ_of_isCompact hF.isCompact hF hker with
    h0 | ⟨β, hβ⟩
  · exfalso
    have h1 := perfectKernel_eq_iteratedDerivedSet_cbRankAux F
    rw [hker, h0, _root_.iteratedDerivedSet_zero] at h1; exact hne.ne_empty h1.symm
  · have hβne : (stoneCBDerivative F β).Nonempty :=
      iteratedDerivedSet_nonempty_of_lt_cbRankAux (hβ ▸ Order.lt_succ β)
    have hβ1 : stoneCBDerivative F (β + 1) = ∅ := by
      have h1 := perfectKernel_eq_iteratedDerivedSet_cbRankAux F
      rw [hker, hβ] at h1; exact h1.symm
    have hrank : stoneCBRank F = (β : WithTop Ordinal.{max u v w}) := by
      refine le_antisymm (stoneCBRank_le_iff.mpr hβ1) ?_
      by_contra hlt; push Not at hlt
      cases hEq : stoneCBRank F with
      | top => simp [hEq] at hlt
      | coe γ =>
        have hγlt : γ < β := WithTop.coe_lt_coe.mp (hEq ▸ hlt)
        exact hβne.ne_empty (Set.eq_empty_of_subset
          (stoneCBDerivative_antitone F (Order.succ_le_of_lt hγlt))
          (stoneCBRank_le_iff.mp hEq.le))
    have hfin : (stoneCBDerivative F β).Finite :=
      finite_of_isCompact_of_relDerivedSet_empty (isClosed_stoneCBDerivative hF β).isCompact
        (by rwa [← stoneCBDerivative_succ])
    have hdeg : stoneCBDegree F = (stoneCBDerivative F β).ncard :=
      stoneCBDegree_of_eq_coe hrank
    exact ⟨β, hrank, hβne, hβ1, hfin, hdeg,
      hdeg ▸ Nat.succ_le_of_lt ((Set.ncard_pos hfin).mpr hβne)⟩

/-- Setwise Cantor–Bendixson rank is monotone under subset inclusion. -/
theorem stoneCBRank_mono {F G : Set (T.CompleteType α)} (hFG : F ⊆ G) :
    stoneCBRank F ≤ stoneCBRank G := by
  cases hG : stoneCBRank G with
  | top => exact le_top
  | coe β =>
    exact stoneCBRank_le_iff.mpr (Set.eq_empty_of_subset (stoneCBDerivative_mono hFG (β + 1))
      (stoneCBRank_le_iff.mp hG.le))

/-- On closed subsets of $S_\alpha(T)$, `stoneCBRank (F ∪ G) = max (stoneCBRank F) (stoneCBRank G)`.
-/
theorem stoneCBRank_union {F G : Set (T.CompleteType α)} (hF : IsClosed F) (hG : IsClosed G) :
    stoneCBRank (F ∪ G) = max (stoneCBRank F) (stoneCBRank G) := by
  refine le_antisymm ?_ (max_le (stoneCBRank_mono Set.subset_union_left)
    (stoneCBRank_mono Set.subset_union_right))
  cases hM : max (stoneCBRank F) (stoneCBRank G) with
  | top => exact le_top
  | coe β =>
    rw [stoneCBRank_le_iff, stoneCBDerivative_union hF hG,
      stoneCBRank_le_iff.mp (hM ▸ le_max_left _ _),
      stoneCBRank_le_iff.mp (hM ▸ le_max_right _ _), Set.union_empty]

/-- A closed subset $F \subseteq S_\alpha(T)$ has Cantor–Bendixson rank `0` iff it is finite. -/
theorem stoneCBRank_eq_zero_iff {F : Set (T.CompleteType α)} (hF : IsClosed F) :
    stoneCBRank F = (0 : Ordinal.{max u v w}) ↔ F.Finite := by
  refine ⟨fun h0 ↦ finite_of_isCompact_of_relDerivedSet_empty hF.isCompact ?_, fun hfin ↦
    le_antisymm ?_ (by cases stoneCBRank F <;> simp)⟩
  · have h1 := stoneCBRank_le_iff.mp h0.le
    rwa [stoneCBDerivative_succ, stoneCBDerivative_zero] at h1
  · rw [stoneCBRank_le_iff, stoneCBDerivative_succ_eq_derivedSet hF, stoneCBDerivative_zero]
    exact TopologicalSpace.derivedSet_eq_empty_of_finite hfin

/-- Joint characterization of nonempty closed subsets of $S_\alpha(T)$ having Cantor–Bendixson
rank `0`. -/
theorem stoneCBRank_eq_zero_iff_nonempty_finite {F : Set (T.CompleteType α)} (hF : IsClosed F) :
    (F.Nonempty ∧ stoneCBRank F = (0 : Ordinal.{max u v w})) ↔ (F.Nonempty ∧ F.Finite) :=
  and_congr_right fun _ ↦ stoneCBRank_eq_zero_iff hF

/-- A nonempty closed subset $F \subseteq S_\alpha(T)$ has Cantor–Bendixson rank `0` iff it is
finite. -/
theorem stoneCBRank_eq_zero_of_nonempty_iff {F : Set (T.CompleteType α)}
    (hF : IsClosed F) (hne : F.Nonempty) :
    stoneCBRank F = (0 : Ordinal.{max u v w}) ↔ F.Finite :=
  ⟨fun h0 ↦ ((stoneCBRank_eq_zero_iff_nonempty_finite hF).mp ⟨hne, h0⟩).2,
   fun hfin ↦ ((stoneCBRank_eq_zero_iff_nonempty_finite hF).mpr ⟨hne, hfin⟩).2⟩

/-- Compatibility between `stoneCBRank` and canonical `TopologicalSpace.cantorBendixsonRank` for
`≤ n`. -/
theorem stoneCBRank_le_natCast_iff_cantorBendixsonRank_le {F : Set (T.CompleteType α)}
    (hF : IsClosed F) (n : ℕ) :
    stoneCBRank F ≤ ((n : Ordinal.{max u v w}) : WithTop Ordinal.{max u v w}) ↔
      TopologicalSpace.cantorBendixsonRank F ≤ n := by
  rw [stoneCBRank_le_iff, TopologicalSpace.cantorBendixsonRank_le_iff]
  have heq : stoneCBDerivative F (n : Ordinal.{max u v w}) =
      (derivedSet : Set (T.CompleteType α) → Set (T.CompleteType α))^[n] F := by
    rw [stoneCBDerivative_def, TopologicalSpace.derivedSet_iterate_eq_iteratedDerivedSet hF n]
  rw [stoneCBDerivative_succ_eq_derivedSet hF, heq]
  refine ⟨fun h0 ↦ finite_of_isCompact_of_relDerivedSet_empty
      (heq ▸ (isClosed_stoneCBDerivative hF _).isCompact) ?_,
    TopologicalSpace.derivedSet_eq_empty_of_finite⟩
  have hcl : IsClosed ((derivedSet : Set (T.CompleteType α) → Set (T.CompleteType α))^[n] F) :=
    heq ▸ isClosed_stoneCBDerivative hF _
  rwa [hcl.relDerivedSet_eq]

/-- Compatibility between `stoneCBRank` and canonical `TopologicalSpace.cantorBendixsonRank` for
`= n`. -/
theorem stoneCBRank_eq_natCast_iff_cantorBendixsonRank_eq {F : Set (T.CompleteType α)}
    (hF : IsClosed F) (n : ℕ) :
    stoneCBRank F = ((n : Ordinal.{max u v w}) : WithTop Ordinal.{max u v w}) ↔
      TopologicalSpace.cantorBendixsonRank F = n := by
  cases n with
  | zero =>
    refine ⟨fun h0 ↦ le_antisymm
        ((stoneCBRank_le_natCast_iff_cantorBendixsonRank_le hF 0).mp (by simpa using h0.le))
        zero_le,
      fun h0 ↦ le_antisymm
        (by simpa using (stoneCBRank_le_natCast_iff_cantorBendixsonRank_le hF 0).mpr h0.le)
        (by cases stoneCBRank F <;> simp)⟩
  | succ m =>
    have hsucc : ((m + 1 : ℕ) : Ordinal.{max u v w}) = Order.succ (m : Ordinal.{max u v w}) := by
      simp
    refine ⟨fun hEq ↦ le_antisymm
      ((stoneCBRank_le_natCast_iff_cantorBendixsonRank_le hF (m + 1)).mp hEq.le) ?_,
      fun hEq ↦ le_antisymm
        ((stoneCBRank_le_natCast_iff_cantorBendixsonRank_le hF (m + 1)).mpr hEq.le) ?_⟩
    · by_contra hlt; push Not at hlt
      cases hR : TopologicalSpace.cantorBendixsonRank F with
      | top => simp [hR] at hlt
      | coe k =>
        rw [hR] at hlt
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hlt)
        have hle' := (stoneCBRank_le_natCast_iff_cantorBendixsonRank_le hF m).mpr
          (by rw [hR]; exact_mod_cast hkm)
        rw [hEq, WithTop.coe_le_coe, hsucc] at hle'
        exact (Order.lt_succ (m : Ordinal.{max u v w})).not_ge hle'
    · by_contra hlt; push Not at hlt
      cases hR : stoneCBRank F with
      | top => simp [hR] at hlt
      | coe γ =>
        rw [hR, WithTop.coe_lt_coe, hsucc, Order.lt_succ_iff] at hlt
        have hm := (stoneCBRank_le_natCast_iff_cantorBendixsonRank_le hF m).mp
          (by rw [hR]; exact WithTop.coe_le_coe.mpr hlt)
        rw [hEq] at hm
        have : (m + 1 : ℕ) ≤ m := by exact_mod_cast hm
        omega

end StoneCantorBendixson

/-! ### 2. Perfect-Set Dichotomy and Characterization of Countable Type Spaces -/

section PerfectSetDichotomy

variable {L : Language.{u, v}} {T : L.Theory} {α : Type w}

/-- Every scattered Stone type space has a dense set of isolated types. -/
theorem dense_isIsolated_of_isScatteredSpace
    (hsc : IsScatteredSpace (T.CompleteType α)) :
    Dense {p : T.CompleteType α |
      PaperLib.FirstOrder.Language.Theory.CompleteType.IsIsolated p} := by
  rw [dense_iff_inter_open]
  intro U hUo hUne
  have hker : IsScatteredStoneSet (Set.univ : Set (T.CompleteType α)) :=
    isScatteredSpace_iff_perfectKernel_eq_empty.mp hsc
  have hall : ∀ s ⊆ (Set.univ : Set (T.CompleteType α)),
      s.Nonempty → ∃ x ∈ s, x ∉ relDerivedSet s :=
    ((isScatteredStoneSet_tfae isClosed_univ).out 1 2).mp hker
  obtain ⟨p, hpU, hpnot⟩ := hall U (Set.subset_univ U) hUne
  have hisoSub : IsOpen ({(⟨p, hpU⟩ : U)} : Set U) :=
    Classical.not_not.mp fun hn ↦ hpnot
      ((mem_relDerivedSet_iff_not_isOpen_singleton (s := U) (x := ⟨p, hpU⟩)).mpr hn)
  obtain ⟨V, hVo, hVU⟩ := isOpen_singleton_subspace_iff.mp hisoSub
  exact ⟨p, hpU,
    PaperLib.FirstOrder.Language.Theory.CompleteType.isIsolated_iff_isOpen_singleton.mpr
      (hVU ▸ hVo.inter hUo)⟩

/-- Over any language $L$ and variable type $\alpha$, if $S_\alpha(T)$ is scattered, then
selecting a sentence isolating each $p$ within its Cantor–Bendixson level gives
`#(S_α(T)) ≤ #(L[[α]].Sentence)`. -/
theorem card_completeType_le_sentence_of_isScatteredSpace
    (hsc : IsScatteredSpace (T.CompleteType α)) :
    #(T.CompleteType α) ≤ #(L[[α]].Sentence) := by
  have hker : _root_.perfectKernel (Set.univ : Set (T.CompleteType α)) = ∅ :=
    isScatteredSpace_iff_perfectKernel_eq_empty.mp hsc
  have hex : ∀ p : T.CompleteType α, ∃ φ : L[[α]].Sentence, ∃ β : Ordinal.{max u v w},
      stoneCBRankPoint p = (β : WithTop Ordinal.{max u v w}) ∧
      stoneCBDerivative (Set.univ : Set (T.CompleteType α)) β ∩ T.typesWith φ = {p} := by
    intro p
    have hlt : stoneCBRankPoint p < ⊤ := by
      rw [stoneCBRankPoint_lt_top_iff, hker]; exact Set.notMem_empty p
    rcases WithTop.ne_top_iff_exists.mp hlt.ne with ⟨β, hβ⟩
    have hR : stoneCBRankPoint p = (β : WithTop Ordinal.{max u v w}) := hβ.symm
    have ⟨hmem, hnot⟩ := stoneCBRankPoint_eq_iff.mp hR
    rw [stoneCBDerivative_succ] at hnot
    have hisoSub : IsOpen ({(⟨p, hmem⟩ : stoneCBDerivative Set.univ β)} :
        Set (stoneCBDerivative Set.univ β)) :=
      Classical.not_not.mp fun hn ↦ hnot
        ((mem_relDerivedSet_iff_not_isOpen_singleton
          (s := stoneCBDerivative Set.univ β) (x := ⟨p, hmem⟩)).mpr hn)
    obtain ⟨U, hUo, hUinter⟩ := isOpen_singleton_subspace_iff.mp hisoSub
    have hpU : p ∈ U := ((Set.ext_iff.mp hUinter p).mpr rfl).1
    obtain ⟨_, ⟨φ, rfl⟩, hpφ, hsub⟩ :=
      _root_.CompleteType.isTopologicalBasis_range_typesWith.isOpen_iff.mp hUo p hpU
    refine ⟨φ, β, hR, Set.Subset.antisymm (fun q ⟨hqβ, hqφ⟩ ↦
      (Set.ext_iff.mp hUinter q).mp ⟨hsub hqφ, hqβ⟩) (Set.singleton_subset_iff.mpr ⟨hmem, hpφ⟩)⟩
  choose φ β hβ hφ using hex
  refine Cardinal.mk_le_of_injective (f := φ) fun p q hpq ↦ ?_
  wlog hle : β p ≤ β q generalizing p q
  · exact (this q p hpq.symm (le_of_not_ge hle)).symm
  have hqβp : q ∈ stoneCBDerivative (Set.univ : Set (T.CompleteType α)) (β p) :=
    stoneCBDerivative_antitone Set.univ hle (stoneCBRankPoint_eq_iff.mp (hβ q)).1
  have hqφ : q ∈ T.typesWith (φ p) := hpq ▸ ((Set.ext_iff.mp (hφ q) q).mpr rfl).2
  exact (Set.mem_singleton_iff.mp ((hφ p).symm ▸ ⟨hqβp, hqφ⟩)).symm

/-- If $S_\alpha(T)$ is scattered over a countable language and countable variable type, then
$S_\alpha(T)$ is countable. -/
theorem countable_completeType_of_isScatteredSpace [Countable L.Symbols] [Countable α]
    (hsc : IsScatteredSpace (T.CompleteType α)) :
    Countable (T.CompleteType α) :=
  Cardinal.mk_le_aleph0_iff.mp
    ((card_completeType_le_sentence_of_isScatteredSpace hsc).trans
      (Cardinal.mk_le_aleph0_iff.mpr inferInstance))

private lemma completeType_top_mem (p : T.CompleteType α) : (⊤ : L[[α]].Sentence) ∈ p :=
  (p.not_mem_iff ⊥).mpr (CompleteType.bot_not_mem p)

private lemma completeType_inf_mem_iff (p : T.CompleteType α) (φ ψ : L[[α]].Sentence) :
    φ ⊓ ψ ∈ p ↔ φ ∈ p ∧ ψ ∈ p := by
  have h1 : φ ⊓ ψ = (φ.imp ψ.not).not := rfl
  rw [h1, p.not_mem_iff, CompleteType.mem_imp_iff, p.not_mem_iff]; tauto

private lemma exists_clopen_split_perfect {P : Set (T.CompleteType α)} (hP : Perfect P)
    {φ : L[[α]].Sentence} (hmeet : (P ∩ T.typesWith φ).Nonempty) :
    ∃ ψ : L[[α]].Sentence,
      (P ∩ T.typesWith (φ ⊓ ψ)).Nonempty ∧ (P ∩ T.typesWith (φ ⊓ ∼ψ)).Nonempty := by
  obtain ⟨p, hpP, hpφ⟩ := hmeet
  have h1 := accPt_principal_iff_clusterPt.mp (hP.acc p hpP)
  rw [clusterPt_principal_iff] at h1
  obtain ⟨q, hqU, hqP, hqne⟩ :=
    h1 (T.typesWith φ) ((_root_.CompleteType.isOpen_typesWith φ).mem_nhds hpφ)
  obtain ⟨ψ, hψp, hψq⟩ : ∃ ψ : L[[α]].Sentence, ψ ∈ p ∧ ψ ∉ q := by
    by_contra hno; push Not at hno
    exact hqne (Set.mem_singleton_iff.mpr (SetLike.ext fun σ ↦ ⟨fun hσq ↦ by
      by_contra hσp; exact (q.not_mem_iff σ).mp (hno (∼σ) ((p.not_mem_iff σ).mpr hσp)) hσq,
      hno σ⟩))
  exact ⟨ψ, ⟨p, hpP, (CompleteType.mem_typesWith_iff _ p).mpr
      ((completeType_inf_mem_iff p φ ψ).mpr ⟨hpφ, hψp⟩)⟩,
    ⟨q, hqP, (CompleteType.mem_typesWith_iff _ q).mpr
      ((completeType_inf_mem_iff q φ (∼ψ)).mpr ⟨hqU, (q.not_mem_iff ψ).mpr hψq⟩)⟩⟩

private noncomputable def cantorSplitSentence {P : Set (T.CompleteType α)} (hP : Perfect P)
    (hPne : P.Nonempty) :
    (n : ℕ) → Subtype fun (f : (Fin n → Bool) → L[[α]].Sentence) ↦
      (∀ w, (P ∩ T.typesWith (f w)).Nonempty) ∧
      (∀ w₁ w₂, w₁ ≠ w₂ → Disjoint (T.typesWith (f w₁)) (T.typesWith (f w₂))) ∧
      (⋃ w, T.typesWith (f w)) = Set.univ
  | 0 =>
    ⟨fun _ ↦ ⊤, fun _ ↦ let ⟨p, hp⟩ := hPne
        ⟨p, hp, (CompleteType.mem_typesWith_iff ⊤ p).mpr (completeType_top_mem p)⟩,
      fun w₁ w₂ hne ↦ False.elim (hne (Subsingleton.elim w₁ w₂)),
      Set.Subset.antisymm (Set.subset_univ _) fun p _ ↦
        Set.mem_iUnion.mpr ⟨Fin.elim0,
          (CompleteType.mem_typesWith_iff ⊤ p).mpr (completeType_top_mem p)⟩⟩
  | n + 1 =>
    let prev := cantorSplitSentence hP hPne n
    let step : (Fin n → Bool) → L[[α]].Sentence :=
      fun w ↦ Classical.choose (exists_clopen_split_perfect hP (prev.2.1 w))
    let hstep := fun w ↦ Classical.choose_spec (exists_clopen_split_perfect hP (prev.2.1 w))
    let f : (Fin (n + 1) → Bool) → L[[α]].Sentence := fun w ↦
      if w (Fin.last n) then prev.1 (Fin.init w) ⊓ step (Fin.init w)
      else prev.1 (Fin.init w) ⊓ (step (Fin.init w)).not
    ⟨f, fun w ↦ by dsimp only [f]; split_ifs <;> [exact (hstep _).1; exact (hstep _).2],
     fun w₁ w₂ hne ↦ Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      by_cases hinit : Fin.init w₁ = Fin.init w₂
      · have hlast : w₁ (Fin.last n) ≠ w₂ (Fin.last n) := fun heq ↦
          hne (funext (Fin.lastCases heq fun j ↦ congrFun hinit j))
        dsimp only [f] at hp₁ hp₂; rw [← hinit] at hp₂
        cases hb₁ : w₁ (Fin.last n) <;> cases hb₂ : w₂ (Fin.last n)
        · exact hlast (hb₁.trans hb₂.symm)
        · simp only [hb₁, Bool.false_eq_true, ↓reduceIte, CompleteType.mem_typesWith_iff] at hp₁
          simp only [hb₂, ↓reduceIte, CompleteType.mem_typesWith_iff] at hp₂
          exact (p.not_mem_iff _).mp ((completeType_inf_mem_iff p _ _).mp hp₁).2
            ((completeType_inf_mem_iff p _ _).mp hp₂).2
        · simp only [hb₁, ↓reduceIte, CompleteType.mem_typesWith_iff] at hp₁
          simp only [hb₂, Bool.false_eq_true, ↓reduceIte, CompleteType.mem_typesWith_iff] at hp₂
          exact (p.not_mem_iff _).mp ((completeType_inf_mem_iff p _ _).mp hp₂).2
            ((completeType_inf_mem_iff p _ _).mp hp₁).2
        · exact hlast (hb₁.trans hb₂.symm)
      · have hsub : ∀ w, p ∈ T.typesWith (f w) → p ∈ T.typesWith (prev.1 (Fin.init w)) :=
          fun w hp ↦ by
            dsimp only [f] at hp; split_ifs at hp <;>
              exact ((completeType_inf_mem_iff p _ _).mp
                ((CompleteType.mem_typesWith_iff _ p).mp hp)).1
        exact Set.disjoint_left.mp (prev.2.2.1 _ _ hinit) (hsub _ hp₁) (hsub _ hp₂),
     Set.Subset.antisymm (Set.subset_univ _) fun p _ ↦ by
      obtain ⟨w₀, hw₀⟩ := Set.mem_iUnion.mp (prev.2.2.2.symm ▸ Set.mem_univ p)
      by_cases hψ : step w₀ ∈ p
      · refine Set.mem_iUnion.mpr ⟨Fin.snoc w₀ true, ?_⟩
        dsimp only [f]; simp only [Fin.snoc_last, ↓reduceIte, Fin.init_snoc]
        exact (CompleteType.mem_typesWith_iff _ p).mpr
          ((completeType_inf_mem_iff p _ _).mpr ⟨hw₀, hψ⟩)
      · refine Set.mem_iUnion.mpr ⟨Fin.snoc w₀ false, ?_⟩
        dsimp only [f]; simp only [Fin.snoc_last, Bool.false_eq_true, ↓reduceIte, Fin.init_snoc]
        exact (CompleteType.mem_typesWith_iff _ p).mpr
          ((completeType_inf_mem_iff p _ _).mpr ⟨hw₀, (p.not_mem_iff _).mpr hψ⟩)⟩

private lemma cantorSplitSentence_subset_init {P : Set (T.CompleteType α)} (hP : Perfect P)
    (hPne : P.Nonempty) (n : ℕ) (w : Fin (n + 1) → Bool) :
    T.typesWith ((cantorSplitSentence hP hPne (n + 1)).1 w) ⊆
      T.typesWith ((cantorSplitSentence hP hPne n).1 (Fin.init w)) := fun p hp ↦ by
  dsimp only [cantorSplitSentence] at hp
  split_ifs at hp <;>
    exact ((completeType_inf_mem_iff p _ _).mp ((CompleteType.mem_typesWith_iff _ p).mp hp)).1

/-- **Perfect-Set Dichotomy (Non-Scattered Branch)**: if $S_\alpha(T)$ is not scattered, then its
nonempty perfect kernel yields a Cantor splitting scheme of clopen sets and a continuous surjection
`S_α(T) ↠ (ℕ → Bool)`. -/
theorem exists_continuous_surjection_cantor_of_not_isScatteredSpace
    (hns : ¬ IsScatteredSpace (T.CompleteType α)) :
    ∃ g : T.CompleteType α → (ℕ → Bool), Continuous g ∧ Function.Surjective g := by
  let P : Set (T.CompleteType α) := _root_.perfectKernel Set.univ
  have hP : Perfect P := _root_.perfect_perfectKernel isClosed_univ
  have hPne : P.Nonempty := Set.nonempty_iff_ne_empty.mpr fun he ↦
    hns (isScatteredSpace_iff_perfectKernel_eq_empty.mpr he)
  let S := cantorSplitSentence hP hPne
  have huniq : ∀ (n : ℕ) (p : T.CompleteType α),
      ∃! w : Fin n → Bool, p ∈ T.typesWith ((S n).1 w) := fun n p ↦ by
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp ((S n).2.2.2.symm ▸ Set.mem_univ p)
    exact ⟨w, hw, fun w' hw' ↦ by_contra fun hne ↦
      Set.disjoint_left.mp ((S n).2.2.1 w' w hne) hw' hw⟩
  let word : ∀ (n : ℕ), T.CompleteType α → (Fin n → Bool) := fun n p ↦ Classical.choose (huniq n p)
  have hword_mem : ∀ n p, p ∈ T.typesWith ((S n).1 (word n p)) :=
    fun n p ↦ (Classical.choose_spec (huniq n p)).1
  have hword_eq : ∀ n p w, p ∈ T.typesWith ((S n).1 w) → word n p = w :=
    fun n p w hw ↦ ((Classical.choose_spec (huniq n p)).2 w hw).symm
  let g : T.CompleteType α → (ℕ → Bool) := fun p k ↦ word (k + 1) p (Fin.last k)
  refine ⟨g, continuous_pi_iff.mpr fun k ↦ continuous_discrete_rng.mpr fun b ↦ ?_, fun x ↦ ?_⟩
  · have hpre : (fun p ↦ g p k) ⁻¹' {b} =
        ⋃ w ∈ {w : Fin (k + 1) → Bool | w (Fin.last k) = b}, T.typesWith ((S (k + 1)).1 w) := by
      ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun hgb ↦ ⟨word (k + 1) p, hgb, hword_mem (k + 1) p⟩, fun ⟨w, hwb, hpw⟩ ↦ by
        change word (k + 1) p (Fin.last k) = b; rw [hword_eq (k + 1) p w hpw, hwb]⟩
    rw [hpre]; exact isOpen_biUnion fun w _ ↦ _root_.CompleteType.isOpen_typesWith _
  · let K : ℕ → Set (T.CompleteType α) := fun n ↦ P ∩ T.typesWith ((S n).1 fun i : Fin n ↦ x i.1)
    have hKcl : ∀ n, IsClosed (K n) :=
      fun n ↦ hP.closed.inter (_root_.CompleteType.isClosed_typesWith _)
    obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
      (fun n p hp ↦ ⟨hp.1, cantorSplitSentence_subset_init hP hPne n (fun i ↦ x i.1) hp.2⟩)
      (fun n ↦ (S n).2.1 fun i ↦ x i.1) (hKcl 0).isCompact hKcl
    refine ⟨p, funext fun k ↦ ?_⟩
    have hweq := hword_eq (k + 1) p (fun i : Fin (k + 1) ↦ x i.1) (Set.mem_iInter.mp hp (k + 1)).2
    change word (k + 1) p (Fin.last k) = x k; rw [hweq]; rfl

/-- If $S_\alpha(T)$ is not scattered, its cardinality is at least $\mathfrak{c}$. -/
theorem continuum_le_card_completeType_of_not_isScatteredSpace
    (hns : ¬ IsScatteredSpace (T.CompleteType α)) :
    (𝔠 : Cardinal.{max u v w}) ≤ #(T.CompleteType α) := by
  obtain ⟨g, -, hsurj⟩ := exists_continuous_surjection_cantor_of_not_isScatteredSpace hns
  have hle : Cardinal.lift.{max u v w} #(ℕ → Bool) ≤ #(T.CompleteType α) :=
    Cardinal.mk_le_of_surjective (f := fun p ↦ ULift.up (g p)) fun ⟨x⟩ ↦
      let ⟨p, hp⟩ := hsurj x; ⟨p, hp ▸ rfl⟩
  have hcantor : (#(ℕ → Bool) : Cardinal.{0}) = 𝔠 := by
    rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_bool, Cardinal.mk_nat]
    simp [Cardinal.two_power_aleph0]
  rwa [hcantor, Cardinal.lift_continuum] at hle

/-- If $S_\alpha(T)$ is not scattered, it is uncountable. -/
theorem not_countable_completeType_of_not_isScatteredSpace
    (hns : ¬ IsScatteredSpace (T.CompleteType α)) :
    ¬ Countable (T.CompleteType α) := fun hcnt ↦
  Cardinal.aleph0_lt_continuum.not_ge
    ((continuum_le_card_completeType_of_not_isScatteredSpace hns).trans
      (Cardinal.mk_le_aleph0_iff.mpr hcnt))

/-- **Characterization of Countable Type Spaces via Scatteredness and Ordinal CB-Rank**:
over `[Countable L.Symbols]`, $S_n(T)$ is countable iff $S_n(T)$ is scattered and every
$p \in S_n(T)$ has ordinal Cantor–Bendixson rank $< \top$. -/
theorem countableTypeSpaces_iff_scattered_allCBFinite
    [Countable L.Symbols] (T : L.Theory) (n : ℕ) :
    Countable (T.CompleteType (Fin n)) ↔
      IsScatteredSpace (T.CompleteType (Fin n)) ∧
      ∀ p : T.CompleteType (Fin n), stoneCBRankPoint p < ⊤ := by
  refine ⟨fun hcnt ↦ ?_, fun h ↦ countable_completeType_of_isScatteredSpace h.1⟩
  have hsc : IsScatteredSpace (T.CompleteType (Fin n)) :=
    by_contra fun hns ↦ not_countable_completeType_of_not_isScatteredSpace hns hcnt
  exact ⟨hsc, fun p ↦ by
    rw [stoneCBRankPoint_lt_top_iff, isScatteredSpace_iff_perfectKernel_eq_empty.mp hsc]
    exact Set.notMem_empty p⟩

/-- Finite `TopologicalSpace.cantorBendixsonRank` implies scatteredness and countability of
$S_n(T)$. -/
theorem isScattered_and_countable_of_finite_cantorBendixsonRank
    [Countable L.Symbols] (T : L.Theory) (n : ℕ)
    (hfin : TopologicalSpace.cantorBendixsonRank
      (Set.univ : Set (T.CompleteType (Fin n))) < ⊤) :
    IsScatteredSpace (T.CompleteType (Fin n)) ∧ Countable (T.CompleteType (Fin n)) := by
  cases hR : TopologicalSpace.cantorBendixsonRank (Set.univ : Set (T.CompleteType (Fin n))) with
  | top => simp [hR] at hfin
  | coe k =>
    have hker : IsScatteredStoneSet (Set.univ : Set (T.CompleteType (Fin n))) :=
      (stoneCBRank_lt_top_iff isClosed_univ).mp <| lt_of_le_of_lt
        ((stoneCBRank_le_natCast_iff_cantorBendixsonRank_le isClosed_univ k).mpr hR.le)
        (WithTop.coe_lt_top _)
    have hsc : IsScatteredSpace (T.CompleteType (Fin n)) :=
      isScatteredSpace_iff_perfectKernel_eq_empty.mpr ((isScatteredStoneSet_iff _).mp hker)
    exact ⟨hsc, countable_completeType_of_isScatteredSpace hsc⟩

end PerfectSetDichotomy

/-! ### 3. Rank-1 Positive Sharpness Witness -/

section RankOneWitness

/-- Canonical `TauCeti.natPredicateLanguage`-structure on `ℕ` in which unary predicate `pred i`
holds at `xs` iff `xs 0 = i`. -/
@[expose, instance_reducible]
def natPredicateSingletonStructure : TauCeti.natPredicateLanguage.Structure ℕ where
  RelMap | .pred i => fun xs ↦ xs 0 = i

/-- Simplification lemma for `RelMap` in `natPredicateSingletonStructure`. -/
@[simp] theorem relMap_natPredicateSingletonStructure (i : ℕ) (xs : Fin 1 → ℕ) :
    @Structure.RelMap TauCeti.natPredicateLanguage ℕ natPredicateSingletonStructure 1
      (TauCeti.NatPredicateRel.pred i) xs ↔ xs 0 = i := Iff.rfl

private def natPredAtom (k : ℕ) : TauCeti.natPredicateLanguage.Formula (Fin 1) :=
  BoundedFormula.rel
    (TauCeti.NatPredicateRel.pred k : TauCeti.natPredicateLanguage.Relations 1)
    (fun _ ↦ Term.var (Sum.inl 0))

private def natPredClose (φ : TauCeti.natPredicateLanguage.Formula (Fin 1)) :
    TauCeti.natPredicateLanguage.Sentence :=
  ∀' (BoundedFormula.relabel (n := 1) (k := 0)
    (fun _ : Fin 1 ↦ (Sum.inr 0 : Empty ⊕ Fin 1)) φ)

private lemma realize_natPredClose {M : Type*} [TauCeti.natPredicateLanguage.Structure M]
    (φ : TauCeti.natPredicateLanguage.Formula (Fin 1)) :
    M ⊨ natPredClose φ ↔ ∀ a : M, φ.Realize (fun _ ↦ a) := by
  change (∀' (BoundedFormula.relabel (n := 1) (k := 0)
    (fun _ : Fin 1 ↦ (Sum.inr 0 : Empty ⊕ Fin 1)) φ)).Realize default default ↔ _
  rw [BoundedFormula.realize_all]
  refine forall_congr' fun a ↦ ?_
  rw [BoundedFormula.realize_relabel]
  exact iff_of_eq (congrArg₂ (BoundedFormula.Realize φ)
    (funext fun _ ↦ rfl) (funext fun i ↦ Fin.elim0 i))

private def natPredSupport {γ : Type*} :
    ∀ {n : ℕ}, TauCeti.natPredicateLanguage.BoundedFormula γ n → Finset ℕ
  | _, .falsum => ∅
  | _, .equal _ _ => ∅
  | _, .rel (.pred i) _ => {i}
  | _, .imp φ ψ => natPredSupport φ ∪ natPredSupport ψ
  | _, .all φ => natPredSupport φ

private lemma realize_natPred_term {γ : Type*} (e : ℕ ≃ ℕ)
    (t : TauCeti.natPredicateLanguage.Term γ) (v : γ → ℕ) :
    let _ := natPredicateSingletonStructure
    t.realize (e ∘ v) = e (t.realize v) := by
  let _ := natPredicateSingletonStructure
  cases t with
  | var x => rfl
  | func f _ => exact Empty.elim f

private lemma realize_natPred_equiv_support {γ : Type*} {n : ℕ}
    (θ : TauCeti.natPredicateLanguage.BoundedFormula γ n) (e : ℕ ≃ ℕ)
    (he : ∀ i ∈ natPredSupport θ, e i = i) :
    ∀ (v : γ → ℕ) (xs : Fin n → ℕ),
      let _ := natPredicateSingletonStructure
      θ.Realize (e ∘ v) (e ∘ xs) ↔ θ.Realize v xs := by
  let _ := natPredicateSingletonStructure
  induction θ with
  | falsum => intro _ _; rfl
  | equal t₁ t₂ =>
    intro v xs
    have hcomp : Sum.elim (e ∘ v) (e ∘ xs) = e ∘ Sum.elim v xs := by
      ext (x | i) <;> rfl
    change t₁.realize (Sum.elim (e ∘ v) (e ∘ xs)) = t₂.realize (Sum.elim (e ∘ v) (e ∘ xs)) ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)
    rw [hcomp, realize_natPred_term, realize_natPred_term, e.injective.eq_iff]
  | rel r ts =>
    cases r with
    | pred i =>
      intro v xs
      have hi : e i = i := he i (Finset.mem_singleton_self i)
      have hcomp : Sum.elim (e ∘ v) (e ∘ xs) = e ∘ Sum.elim v xs := by
        ext (x | j) <;> rfl
      change (ts 0).realize (Sum.elim (e ∘ v) (e ∘ xs)) = i ↔
        (ts 0).realize (Sum.elim v xs) = i
      rw [hcomp, realize_natPred_term]
      conv_lhs => rw [← hi]
      exact e.injective.eq_iff
  | imp φ ψ ih₁ ih₂ =>
    intro v xs
    have h₁ := ih₁ (fun i hi ↦ he i (Finset.mem_union_left _ hi)) v xs
    have h₂ := ih₂ (fun i hi ↦ he i (Finset.mem_union_right _ hi)) v xs
    exact imp_congr h₁ h₂
  | all φ ih =>
    intro v xs
    simp only [BoundedFormula.realize_all]
    refine (e.forall_congr fun a ↦ ?_).symm
    have hsnoc : Fin.snoc (e ∘ xs) (e a) = e ∘ Fin.snoc xs a := by
      ext j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp
    rw [hsnoc]
    exact (ih he v (Fin.snoc xs a)).symm

private def guardNotPreds : List ℕ → TauCeti.natPredicateLanguage.Formula (Fin 1) →
    TauCeti.natPredicateLanguage.Formula (Fin 1)
  | [], ψ => ψ
  | i :: l, ψ => (natPredAtom i).not.imp (guardNotPreds l ψ)

private lemma realize_guardNotPreds {M : Type*} [TauCeti.natPredicateLanguage.Structure M]
    (l : List ℕ) (ψ : TauCeti.natPredicateLanguage.Formula (Fin 1)) (v : Fin 1 → M) :
    (guardNotPreds l ψ).Realize v ↔
      (∀ i ∈ l, ¬ (natPredAtom i).Realize v) → ψ.Realize v := by
  induction l with
  | nil => simp [guardNotPreds]
  | cons i l ih =>
    change (¬ (natPredAtom i).Realize v → (guardNotPreds l ψ).Realize v) ↔ _
    rw [ih]
    constructor
    · intro h hall
      exact h (hall i (List.mem_cons_self ..)) fun j hj ↦ hall j (List.mem_cons_of_mem i hj)
    · intro h hi hl
      exact h fun j hj ↦ (List.mem_cons.mp hj).elim (fun hji ↦ hji ▸ hi) (hl j)

/-- Positive rank-1 sharpness witness: in `TauCeti.natPredicateLanguage` on `ℕ` with singleton
predicates $P_i(x) \iff x = i$, the complete $1$-type space $S_1(\mathrm{Th}(\mathbb{N}))$ is
scattered with ordinal Cantor–Bendixson rank `1`, degree `1`, and finite-order
`TopologicalSpace.cantorBendixsonRank` equal to `1`. -/
theorem stoneCBRank_natPredicate_singleton :
    let _ := natPredicateSingletonStructure
    let T := TauCeti.natPredicateLanguage.completeTheory ℕ
    IsScatteredSpace (T.CompleteType (Fin 1)) ∧
    stoneCBRank (Set.univ : Set (T.CompleteType (Fin 1))) = (1 : Ordinal.{0}) ∧
    stoneCBDegree (Set.univ : Set (T.CompleteType (Fin 1))) = 1 ∧
    TopologicalSpace.cantorBendixsonRank (Set.univ : Set (T.CompleteType (Fin 1))) = 1 := by
  let _ := natPredicateSingletonStructure
  let T := TauCeti.natPredicateLanguage.completeTheory ℕ
  have hmemAtom (k : ℕ) (n : ℕ) :
      Formula.equivSentence (natPredAtom k) ∈ T.typeOf (fun _ : Fin 1 ↦ n) ↔ n = k :=
    CompleteType.formula_mem_typeOf
  have htypesWith_eq (k : ℕ) :
      T.typesWith (Formula.equivSentence (natPredAtom k)) = {T.typeOf (fun _ : Fin 1 ↦ k)} := by
    ext p
    simp only [CompleteType.mem_typesWith_iff, Set.mem_singleton_iff]
    constructor
    · intro hk
      obtain ⟨M, v, rfl⟩ := T.exists_modelType_is_realized_in p
      have hvk : (natPredAtom k).Realize v := CompleteType.formula_mem_typeOf.mp hk
      apply SetLike.ext; intro σ
      obtain ⟨ψ, rfl⟩ := Formula.equivSentence.surjective σ
      rw [CompleteType.formula_mem_typeOf, CompleteType.formula_mem_typeOf]
      by_cases hψk : ψ.Realize (fun _ : Fin 1 ↦ k)
      · have hsent : natPredClose ((natPredAtom k).imp ψ) ∈ T :=
          (realize_natPredClose _).mpr fun a ha ↦ by
            have hak : a = k := ha; rw [hak]; exact hψk
        have hM := (realize_natPredClose _).mp (Theory.realize_sentence_of_mem T hsent) (v 0)
        have hv0 : (fun _ : Fin 1 ↦ v 0) = v := funext fun i ↦ by rw [Fin.eq_zero i]
        rw [hv0] at hM
        exact iff_of_true (hM hvk) hψk
      · have hsent : natPredClose ((natPredAtom k).imp ψ.not) ∈ T :=
          (realize_natPredClose _).mpr fun a ha ↦ by
            have hak : a = k := ha; rw [hak]; exact hψk
        have hM := (realize_natPredClose _).mp (Theory.realize_sentence_of_mem T hsent) (v 0)
        have hv0 : (fun _ : Fin 1 ↦ v 0) = v := funext fun i ↦ by rw [Fin.eq_zero i]
        rw [hv0] at hM
        exact iff_of_false (hM hvk) hψk
    · rintro rfl
      exact (hmemAtom k k).mpr rfl
  have hiso (k : ℕ) :
      PaperLib.FirstOrder.Language.Theory.CompleteType.IsIsolated
        (T.typeOf (fun _ : Fin 1 ↦ k)) := by
    rw [PaperLib.FirstOrder.Language.Theory.CompleteType.isIsolated_iff_isOpen_singleton,
      ← htypesWith_eq k]
    exact _root_.CompleteType.isOpen_typesWith _
  have hinj : Function.Injective (fun k : ℕ ↦ T.typeOf (fun _ : Fin 1 ↦ k)) := fun i j hEq ↦ by
    have hEq' : T.typeOf (fun _ : Fin 1 ↦ i) = T.typeOf (fun _ : Fin 1 ↦ j) := hEq
    exact ((hmemAtom i j).mp (hEq' ▸ (hmemAtom i i).mpr rfl)).symm
  have hinf : (Set.univ : Set (T.CompleteType (Fin 1))).Infinite := by
    rw [Set.infinite_univ_iff]
    exact Infinite.of_injective _ hinj
  have homit_eq : ∀ p₁ p₂ : T.CompleteType (Fin 1),
      (∀ k : ℕ, Formula.equivSentence (natPredAtom k) ∉ p₁) →
      (∀ k : ℕ, Formula.equivSentence (natPredAtom k) ∉ p₂) → p₁ = p₂ := by
    intro p₁ p₂ h₁ h₂
    obtain ⟨M₁, v₁, rfl⟩ := T.exists_modelType_is_realized_in p₁
    obtain ⟨M₂, v₂, rfl⟩ := T.exists_modelType_is_realized_in p₂
    apply SetLike.ext; intro σ
    obtain ⟨ψ, rfl⟩ := Formula.equivSentence.surjective σ
    rw [CompleteType.formula_mem_typeOf, CompleteType.formula_mem_typeOf]
    let s : Finset ℕ := natPredSupport ψ
    let m₀ : ℕ := s.sup id + 1
    have hm₀ : m₀ ∉ s := fun hm ↦
      Nat.not_succ_le_self (s.sup id) (Finset.le_sup (f := id) hm)
    have hswap : ∀ a : ℕ, (∀ i ∈ s.toList, a ≠ i) →
        (ψ.Realize (fun _ : Fin 1 ↦ a) ↔ ψ.Realize (fun _ : Fin 1 ↦ m₀)) := fun a ha ↦ by
      have ha' : a ∉ s := fun hm ↦ ha a (Finset.mem_toList.mpr hm) rfl
      have hfix : ∀ i ∈ natPredSupport ψ, Equiv.swap a m₀ i = i := fun i hi ↦
        Equiv.swap_apply_of_ne_of_ne (fun hia ↦ ha' (hia ▸ hi)) (fun him ↦ hm₀ (him ▸ hi))
      have hinv := realize_natPred_equiv_support ψ (Equiv.swap a m₀) hfix (fun _ ↦ a) default
      have hfun : Equiv.swap a m₀ ∘ (fun _ : Fin 1 ↦ a) = (fun _ : Fin 1 ↦ m₀) := by
        ext _; simp [Equiv.swap_apply_left]
      have hdef : Equiv.swap a m₀ ∘ (default : Fin 0 → ℕ) = default :=
        funext fun i ↦ Fin.elim0 i
      rw [hfun, hdef] at hinv
      exact (iff_of_eq (congrArg (BoundedFormula.Realize ψ _) (Subsingleton.elim _ _))).trans
        (hinv.symm.trans
          (iff_of_eq (congrArg (BoundedFormula.Realize ψ _) (Subsingleton.elim _ _))))
    have hno₁ : ∀ i ∈ s.toList, ¬ (natPredAtom i).Realize v₁ := fun i _ hi ↦
      h₁ i (CompleteType.formula_mem_typeOf.mpr hi)
    have hno₂ : ∀ i ∈ s.toList, ¬ (natPredAtom i).Realize v₂ := fun i _ hi ↦
      h₂ i (CompleteType.formula_mem_typeOf.mpr hi)
    by_cases hmψ : ψ.Realize (fun _ : Fin 1 ↦ m₀)
    · have hsent : natPredClose (guardNotPreds s.toList ψ) ∈ T :=
        (realize_natPredClose _).mpr fun a ↦
          (realize_guardNotPreds s.toList ψ (fun _ ↦ a)).mpr fun ha ↦ (hswap a ha).mpr hmψ
      have hM₁ := (realize_natPredClose _).mp (Theory.realize_sentence_of_mem T hsent) (v₁ 0)
      have hM₂ := (realize_natPredClose _).mp (Theory.realize_sentence_of_mem T hsent) (v₂ 0)
      have hv₁ : (fun _ : Fin 1 ↦ v₁ 0) = v₁ := funext fun i ↦ by rw [Fin.eq_zero i]
      have hv₂ : (fun _ : Fin 1 ↦ v₂ 0) = v₂ := funext fun i ↦ by rw [Fin.eq_zero i]
      rw [hv₁, realize_guardNotPreds] at hM₁
      rw [hv₂, realize_guardNotPreds] at hM₂
      exact iff_of_true (hM₁ hno₁) (hM₂ hno₂)
    · have hsent : natPredClose (guardNotPreds s.toList ψ.not) ∈ T :=
        (realize_natPredClose _).mpr fun a ↦
          (realize_guardNotPreds s.toList ψ.not (fun _ ↦ a)).mpr fun ha ↦
            mt (hswap a ha).mp hmψ
      have hM₁ := (realize_natPredClose _).mp (Theory.realize_sentence_of_mem T hsent) (v₁ 0)
      have hM₂ := (realize_natPredClose _).mp (Theory.realize_sentence_of_mem T hsent) (v₂ 0)
      have hv₁ : (fun _ : Fin 1 ↦ v₁ 0) = v₁ := funext fun i ↦ by rw [Fin.eq_zero i]
      have hv₂ : (fun _ : Fin 1 ↦ v₂ 0) = v₂ := funext fun i ↦ by rw [Fin.eq_zero i]
      rw [hv₁, realize_guardNotPreds] at hM₁
      rw [hv₂, realize_guardNotPreds] at hM₂
      exact iff_of_false (hM₁ hno₁) (hM₂ hno₂)
  have h1ne : (stoneCBDerivative (Set.univ : Set (T.CompleteType (Fin 1))) 1).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h0
    have hrel : relDerivedSet (Set.univ : Set (T.CompleteType (Fin 1))) = ∅ := by
      rw [← stoneCBDerivative_zero (Set.univ : Set (T.CompleteType (Fin 1))),
        ← stoneCBDerivative_succ]
      simpa using h0
    exact hinf (finite_of_isCompact_of_relDerivedSet_empty isCompact_univ hrel)
  have hnot_mem_one (p : T.CompleteType (Fin 1))
      (hp : p ∈ stoneCBDerivative (Set.univ : Set (T.CompleteType (Fin 1))) 1) (k : ℕ) :
      Formula.equivSentence (natPredAtom k) ∉ p := fun hk ↦ by
    have hpk : p = T.typeOf (fun _ : Fin 1 ↦ k) :=
      Set.mem_singleton_iff.mp (htypesWith_eq k ▸ hk)
    have h0 : stoneCBRankPoint p = (0 : Ordinal.{0}) :=
      (stoneCBRankPoint_eq_zero_iff p).mpr (hpk ▸ hiso k)
    exact (stoneCBRankPoint_eq_iff.mp h0).2 (by simpa using hp)
  obtain ⟨pInf, hpInf⟩ := h1ne
  have hderiv1 : stoneCBDerivative (Set.univ : Set (T.CompleteType (Fin 1))) 1 = {pInf} := by
    ext q
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hq ↦ homit_eq q pInf (hnot_mem_one q hq) (hnot_mem_one pInf hpInf),
      fun hq ↦ hq ▸ hpInf⟩
  have hderiv2 : stoneCBDerivative (Set.univ : Set (T.CompleteType (Fin 1))) ((1 : Ordinal.{0}) + 1)
      = ∅ := by
    rw [stoneCBDerivative_succ_eq_derivedSet isClosed_univ 1, hderiv1]
    exact TopologicalSpace.derivedSet_eq_empty_of_finite (Set.finite_singleton pInf)
  have hsc : IsScatteredSpace (T.CompleteType (Fin 1)) :=
    isScatteredSpace_iff_perfectKernel_eq_empty.mpr <|
      Set.eq_empty_of_subset (_root_.perfectKernel_subset_iteratedDerivedSet _ (1 + 1)) hderiv2
  have hrank : stoneCBRank (Set.univ : Set (T.CompleteType (Fin 1))) = (1 : Ordinal.{0}) := by
    refine le_antisymm (stoneCBRank_le_iff.mpr hderiv2) ?_
    by_contra hlt; push Not at hlt
    cases hR : stoneCBRank (Set.univ : Set (T.CompleteType (Fin 1))) with
    | top => simp [hR] at hlt
    | coe γ =>
      rw [hR, WithTop.coe_lt_coe] at hlt
      have hγ0 : γ = 0 := by
        have hlt1 : γ < Order.succ (0 : Ordinal.{0}) := by simpa using hlt
        exact le_antisymm (Order.lt_succ_iff.mp hlt1) (zero_le : 0 ≤ γ)
      rw [hγ0] at hR
      exact hinf ((stoneCBRank_eq_zero_iff isClosed_univ).mp hR)
  have hdeg : stoneCBDegree (Set.univ : Set (T.CompleteType (Fin 1))) = 1 := by
    rw [stoneCBDegree_of_eq_coe hrank, hderiv1, Set.ncard_singleton]
  have hfinRank : TopologicalSpace.cantorBendixsonRank
      (Set.univ : Set (T.CompleteType (Fin 1))) = 1 := by
    have h1 := (stoneCBRank_eq_natCast_iff_cantorBendixsonRank_eq isClosed_univ 1).mp
      (by simpa using hrank)
    simpa using h1
  exact ⟨hsc, hrank, hdeg, hfinRank⟩

end RankOneWitness

end PaperLib.ModelTheory.MorleyKPTValued
