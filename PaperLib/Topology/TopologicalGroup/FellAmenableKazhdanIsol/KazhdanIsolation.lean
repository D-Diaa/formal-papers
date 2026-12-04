/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Action.FellWeakContainmentDual.FellUnitaryDual
public import PaperLib.Topology.TopologicalGroup.FellAmenableKazhdanIsol.HulanickiReiter

import PaperLib.Analysis.CStarAlgebra.MatrixCoeffPosDefGNS.RaikovTopology
import PaperLib.Topology.TopologicalGroup.FellAmenableKazhdanIsol.FellAbsorption
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.RepresentationTheory.Continuous.InvariantComplement

/-!
# Kazhdan's Property `(T)`, Fell--Wang Isolation, Compactness Dichotomy, and Permanence

This module develops Kazhdan's property `(T)` for topological groups via compact Kazhdan pairs
`(Q, ε)` and establishes the main structural and topological characterizations:

1. **Invariant vectors, Kazhdan pairs, and representation characterization**:
   `PaperLib.Topology.TopologicalGroup.HasNonzeroInvariantVec`,
   `PaperLib.Topology.TopologicalGroup.IsCompactKazhdanPair`, universe-independence via GNS cyclic
   subrepresentations (`IsCompactKazhdanPair.hasNonzeroInvariantVec_of_any_univ`),
   `PaperLib.Topology.TopologicalGroup.HasTopologicalPropertyT`, and the Bekka--de la
   Harpe--Valette characterization
   `PaperLib.Topology.TopologicalGroup.hasTopologicalPropertyT_iff_forall_rep`.
2. **Fell--Wang isolation criterion** (`kazhdanPropertyT_iff_trivialFellIsolated`): for any
   locally compact Hausdorff topological group $G$, $G$ has property `(T)` if and only if the
   trivial representation $1_G$ is an isolated point of the unitary dual $\widehat{G}$ in the
   Fell topology.
3. **Compact groups and the amenability dichotomy**: every compact Hausdorff topological group
   has property `(T)` (`hasTopologicalPropertyT_of_compactSpace`), and every locally compact
   Hausdorff group satisfying both Reiter's $(P_2)$ (or $1_G \prec \lambda_G$) and property `(T)`
   is compact (`compactSpace_of_hasReiterP2_of_hasTopologicalPropertyT`).
4. **Permanence properties**: preservation under continuous surjective homomorphisms, quotients,
   direct products, and passage from finite-index subgroups.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Topology.TopologicalGroup.HasNonzeroInvariantVec`: existence of a nonzero
  $G$-invariant vector for a continuous representation.
* `PaperLib.Topology.TopologicalGroup.IsCompactKazhdanPair`: compact Kazhdan pairs `(Q, ε)` for a
  topological group.
* `PaperLib.Topology.TopologicalGroup.HasTopologicalPropertyT`: Kazhdan's property `(T)` for
  topological groups.

## Main results

* `PaperLib.Topology.TopologicalGroup.IsCompactKazhdanPair.hasNonzeroInvariantVec_of_any_univ`:
  universe-independence of compact Kazhdan pairs via GNS cyclic subrepresentations.
* `PaperLib.Topology.TopologicalGroup.hasTopologicalPropertyT_iff_forall_rep`: representation
  characterization via compactly almost-invariant unit vectors.
* `PaperLib.Topology.TopologicalGroup.kazhdanPropertyT_iff_trivialFellIsolated`,
  `hasTopologicalPropertyT_iff_trivialFellIsolated_and_forall_rep`: the Fell--Wang isolation
  criterion for locally compact Hausdorff groups.
* `PaperLib.Topology.TopologicalGroup.hasTopologicalPropertyT_of_compactSpace`: every compact
  Hausdorff topological group has property `(T)`.
* `PaperLib.Topology.TopologicalGroup.compactSpace_of_hasReiterP2_of_hasTopologicalPropertyT`,
  `compactSpace_of_trivialWeaklyInRegular_of_hasTopologicalPropertyT`: amenable locally compact
  Hausdorff groups with property `(T)` are compact.
* `PaperLib.Topology.TopologicalGroup.hasTopologicalPropertyT_of_surjective_continuousMonoidHom`,
  `PaperLib.Topology.TopologicalGroup.hasTopologicalPropertyT_quotient`,
  `PaperLib.Topology.TopologicalGroup.hasTopologicalPropertyT_prod`,
  `PaperLib.Topology.TopologicalGroup.hasTopologicalPropertyT_of_finiteIndex`: permanence under
  continuous surjections, quotients, products, and finite-index subgroups.

## References

* B. Bekka, P. de la Harpe, and A. Valette, *Kazhdan's Property (T)*, New Mathematical
  Monographs, vol. 11, Cambridge University Press, 2008, Chapters 1--3,
  ISBN 978-0-521-88720-5.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, 2016, Chapter 7,
  ISBN 978-1-4987-2713-6.
* A. Hulanicki, *Groups whose regular representation weakly contains all unitary representations*,
  Studia Math. 24 (1964), 37--59.
* D. A. Kazhdan, *On the connection of the dual space of a group with the structure of its closed
  subgroups*, Funct. Anal. Appl. 1 (1967), 63--65.
* H. Reiter, *Classical Harmonic Analysis and Locally Compact Groups*, Oxford Mathematical
  Monographs, Oxford University Press, 1968.
* S. P. Wang, *On isolated points in the dual spaces of locally compact groups*, Math. Ann. 218
  (1975), 19--34.

## Tags

Kazhdan property T, compact Kazhdan pair, Fell topology, unitary dual, Fell-Wang isolation
-/

public section

universe u v w

open Filter MeasureTheory Set Topology
open RepresentationTheory.FellUnitaryDualTop
open PaperLib.RepresentationTheory.FellUnitaryDualTop
open scoped CompactlySupported ComplexOrder ENNReal InnerProductSpace Pointwise

namespace PaperLib.Topology.TopologicalGroup

/-! ### Invariant vectors, Kazhdan pairs, and topological Property `(T)` -/

section PropertyTDefs

/-- A representation $\pi$ of a group $G$ on a topological $\mathbb{C}$-vector space $H$ admits a
nonzero invariant vector if there exists $\xi \in H \setminus \{0\}$ such that $\pi(g)\xi = \xi$
for all $g \in G$. -/
def HasNonzeroInvariantVec {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    [TopologicalSpace H] [IsTopologicalAddGroup H] (π : ContRepresentation ℂ G H) : Prop :=
  ∃ ξ : H, ξ ≠ 0 ∧ ∀ g : G, π g ξ = ξ

/-- Characterization of `HasNonzeroInvariantVec` via existence of a nonzero fixed vector. -/
theorem hasNonzeroInvariantVec_iff {G H : Type*} [Group G] [AddCommGroup H] [Module ℂ H]
    [TopologicalSpace H] [IsTopologicalAddGroup H] (π : ContRepresentation ℂ G H) :
    HasNonzeroInvariantVec π ↔ ∃ ξ : H, ξ ≠ 0 ∧ ∀ g : G, π g ξ = ξ :=
  Iff.rfl

/-- `HasNonzeroInvariantVec π` holds if and only if `π.invariants ≠ ⊥`. -/
theorem hasNonzeroInvariantVec_iff_invariants_ne_bot {G H : Type*} [Group G] [AddCommGroup H]
    [Module ℂ H] [TopologicalSpace H] [IsTopologicalAddGroup H] (π : ContRepresentation ℂ G H) :
    HasNonzeroInvariantVec π ↔ π.invariants ≠ ⊥ := by
  constructor
  · rintro ⟨ξ, hξ_ne, hξ_inv⟩ hbot
    have hmem : ξ ∈ π.invariants := (ContRepresentation.mem_invariants (π := π) ξ).mpr hξ_inv
    rw [hbot, Submodule.mem_bot] at hmem
    exact hξ_ne hmem
  · intro hne
    obtain ⟨ξ, hξ_mem, hξ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨ξ, hξ_ne, (ContRepresentation.mem_invariants (π := π) ξ).mp hξ_mem⟩

/-- No representation on a subsingleton space admits a nonzero invariant vector. -/
@[simp]
theorem not_hasNonzeroInvariantVec_of_subsingleton {G H : Type*} [Group G] [AddCommGroup H]
    [Module ℂ H] [TopologicalSpace H] [IsTopologicalAddGroup H] [Subsingleton H]
    (π : ContRepresentation ℂ G H) : ¬ HasNonzeroInvariantVec π := by
  rintro ⟨ξ, hξ_ne, _⟩
  exact hξ_ne (Subsingleton.elim ξ 0)

/-- The trivial representation on any nontrivial space admits a nonzero invariant vector. -/
@[simp]
theorem hasNonzeroInvariantVec_trivial {G H : Type*} [Group G] [AddCommGroup H]
    [Module ℂ H] [TopologicalSpace H] [IsTopologicalAddGroup H] [Nontrivial H] :
    HasNonzeroInvariantVec (ContRepresentation.trivial ℂ G H) := by
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
  exact ⟨ξ, hξ, fun _ ↦ ContRepresentation.trivial_apply _ _⟩

/-- Unitary equivalence preserves the existence of a nonzero invariant vector. -/
theorem IsUnitarilyEquivRep.hasNonzeroInvariantVec_iff {G H₁ H₂ : Type*} [Group G]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (heq : IsUnitarilyEquivRep π₁ π₂) :
    HasNonzeroInvariantVec π₁ ↔ HasNonzeroInvariantVec π₂ := by
  obtain ⟨U, hU⟩ := (isUnitarilyEquivRep_iff π₁ π₂).mp heq
  constructor
  · rintro ⟨ξ, hξ_ne, hξ_inv⟩
    refine ⟨U ξ, fun h0 ↦ hξ_ne (U.injective (by simpa using h0)), fun g ↦ ?_⟩
    rw [← hU g ξ, hξ_inv g]
  · rintro ⟨η, hη_ne, hη_inv⟩
    refine ⟨U.symm η, fun h0 ↦ hη_ne (U.symm.injective (by simpa using h0)), fun g ↦ ?_⟩
    exact U.injective (by rw [hU g (U.symm η), U.apply_symm_apply, hη_inv g])

/-- A pair $(Q, \varepsilon)$ with $Q \subseteq G$ compact and $\varepsilon > 0$ is a compact
Kazhdan pair for $G$ if every strongly continuous unitary representation of $G$ on a Hilbert space
in the same universe as $G$ admitting a $(Q, \varepsilon)$-almost-invariant unit vector admits a
nonzero invariant vector. -/
def IsCompactKazhdanPair (G : Type u) [Group G] [TopologicalSpace G]
    (Q : Set G) (ε : ℝ) : Prop :=
  IsCompact Q ∧ 0 < ε ∧
    ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : ContRepresentation ℂ G H),
      π.IsUnitary → IsStronglyContinuousRep π →
      (∃ ξ : H, IsAlmostInvariantVec π Q ε ξ) → HasNonzeroInvariantVec π

/-- Characterization of compact Kazhdan pairs. -/
theorem isCompactKazhdanPair_iff (G : Type u) [Group G] [TopologicalSpace G]
    (Q : Set G) (ε : ℝ) :
    IsCompactKazhdanPair G Q ε ↔
      IsCompact Q ∧ 0 < ε ∧
        ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (π : ContRepresentation ℂ G H),
          π.IsUnitary → IsStronglyContinuousRep π →
          (∃ ξ : H, IsAlmostInvariantVec π Q ε ξ) → HasNonzeroInvariantVec π :=
  Iff.rfl

/-- The set component of a compact Kazhdan pair is compact. -/
theorem IsCompactKazhdanPair.isCompact {G : Type u} [Group G] [TopologicalSpace G]
    {Q : Set G} {ε : ℝ} (h : IsCompactKazhdanPair G Q ε) : IsCompact Q :=
  h.1

/-- The tolerance of a compact Kazhdan pair is positive. -/
theorem IsCompactKazhdanPair.pos {G : Type u} [Group G] [TopologicalSpace G]
    {Q : Set G} {ε : ℝ} (h : IsCompactKazhdanPair G Q ε) : 0 < ε :=
  h.2.1

/-- Zero tolerance never defines a compact Kazhdan pair. -/
@[simp]
theorem not_isCompactKazhdanPair_zero {G : Type u} [Group G] [TopologicalSpace G] (Q : Set G) :
    ¬ IsCompactKazhdanPair G Q 0 :=
  fun h ↦ lt_irrefl (0 : ℝ) h.2.1

/-- Enlarging the compact set or shrinking the positive tolerance preserves a compact Kazhdan
pair. -/
theorem IsCompactKazhdanPair.mono {G : Type u} [Group G] [TopologicalSpace G]
    {Q Q' : Set G} {ε ε' : ℝ}
    (h : IsCompactKazhdanPair G Q ε) (hQ' : IsCompact Q') (hsub : Q ⊆ Q')
    (hε' : 0 < ε') (hle : ε' ≤ ε) :
    IsCompactKazhdanPair G Q' ε' :=
  ⟨hQ', hε', fun π hπ hc ⟨ξ, hξ⟩ ↦ h.2.2 π hπ hc ⟨ξ, (hξ.mono_set hsub).mono_eps hle⟩⟩

private lemma hasNonzeroInvariantVec_of_subrepresentation {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {π : ContRepresentation ℂ G H}
    {W : Submodule ℂ H} {hW : ∀ g : G, ∀ v ∈ W, π g v ∈ W}
    (h : HasNonzeroInvariantVec (ContRepresentation.subrepresentation π W hW)) :
    HasNonzeroInvariantVec π := by
  obtain ⟨w, hw_ne, hw_inv⟩ := h
  exact ⟨(w : H), fun h0 ↦ hw_ne (Subtype.ext h0), fun g ↦ by
    have hg := congrArg Subtype.val (hw_inv g)
    rwa [ContRepresentation.coe_subrepresentation_apply] at hg⟩

private lemma cyclicSubmodule_invariant {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ G H) (ξ : H) :
    ∀ g : G, ∀ v ∈ (Submodule.span ℂ (Set.range fun h : G ↦ π h ξ)).topologicalClosure,
      π g v ∈ (Submodule.span ℂ (Set.range fun h : G ↦ π h ξ)).topologicalClosure := by
  let W := (Submodule.span ℂ (Set.range fun h : G ↦ π h ξ)).topologicalClosure
  intro g v hv
  refine closure_minimal (fun x hx ↦ Submodule.span_induction (by
    rintro _ ⟨h, rfl⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨g * h, by change π (g * h) ξ = π g (π h ξ); rw [map_mul]; rfl⟩))
    (by change π g 0 ∈ W; rw [map_zero]; exact W.zero_mem)
    (fun a b _ _ ha hb ↦ by change π g (a + b) ∈ W; rw [map_add]; exact W.add_mem ha hb)
    (fun c a _ ha ↦ by change π g (c • a) ∈ W; rw [map_smul]; exact W.smul_mem c ha) hx)
    ((Submodule.isClosed_topologicalClosure _).preimage (π g).continuous) hv

private lemma cyclicSubrep_dense {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ G H) (ξ : H) :
    let W := (Submodule.span ℂ (Set.range fun h : G ↦ π h ξ)).topologicalClosure
    let hW := cyclicSubmodule_invariant π ξ
    let ξW : W := ⟨ξ, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, by simp⟩)⟩
    (Submodule.span ℂ
      (Set.range fun g : G ↦ ContRepresentation.subrepresentation π W hW g ξW)).topologicalClosure =
      ⊤ := by
  intro W hW ξW
  let S : Submodule ℂ W :=
    (Submodule.span ℂ
      (Set.range fun g : G ↦ ContRepresentation.subrepresentation π W hW g ξW)).topologicalClosure
  have hmap_closed : IsClosed ((S.map W.subtype : Submodule ℂ H) : Set H) := by
    have heq : ((S.map W.subtype : Submodule ℂ H) : Set H) = Subtype.val '' (S : Set W) := by
      ext x; simp
    rw [heq]
    exact (Submodule.isClosed_topologicalClosure _).isClosedEmbedding_subtypeVal.isClosedMap _
      (Submodule.isClosed_topologicalClosure _)
  have hW_le : W ≤ S.map W.subtype := closure_minimal (Submodule.span_le.mpr <| by
    rintro _ ⟨g, rfl⟩
    exact ⟨ContRepresentation.subrepresentation π W hW g ξW,
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g, rfl⟩),
      ContRepresentation.coe_subrepresentation_apply g ξW⟩) hmap_closed
  rw [eq_top_iff]
  intro v _
  obtain ⟨u, huS, huv⟩ := hW_le v.2
  exact (Subtype.ext huv : u = v) ▸ huS

private lemma exists_gns_of_almostInvariantVec {G : Type u} [Group G] [TopologicalSpace G]
    {Q : Set G} {ε : ℝ} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    (hc : IsStronglyContinuousRep π) {ξ : H} (hξ : IsAlmostInvariantVec π Q ε ξ) :
    ∃ (φ : G → ℂ) (hφ_pd : IsGroupPosDef φ),
      Continuous φ ∧
      IsAlmostInvariantVec (gnsRep hφ_pd) Q ε (gnsCyclicVec hφ_pd) ∧
      (HasNonzeroInvariantVec (gnsRep hφ_pd) → HasNonzeroInvariantVec π) := by
  obtain ⟨hξ_norm, hξ_lt⟩ := (isAlmostInvariantVec_iff π Q ε ξ).mp hξ
  let W : Submodule ℂ H := (Submodule.span ℂ (Set.range fun g : G ↦ π g ξ)).topologicalClosure
  have : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hW := cyclicSubmodule_invariant π ξ
  let πW := ContRepresentation.subrepresentation π W hW
  have hπW : πW.IsUnitary := hπ.subrepresentation hW
  let ξW : W := ⟨ξ, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, by simp⟩)⟩
  have hcyc := cyclicSubrep_dense π ξ
  let φ : G → ℂ := diagMatrixCoeff π ξ
  have hφ_pd : IsGroupPosDef φ := isGroupPosDef_diagMatrixCoeff hπ ξ
  have hreal : ∀ g : G, diagMatrixCoeff πW ξW g = φ g :=
    fun g ↦ diagMatrixCoeff_subrepresentation π W hW ξW g
  let U := gnsUnitaryEquiv hφ_pd hπW ξW hreal hcyc
  have hU := gnsUnitaryEquiv_intertwines hφ_pd hπW ξW hreal hcyc
  have hU_vec := gnsUnitaryEquiv_cyclicVec hφ_pd hπW ξW hreal hcyc
  have heq : IsUnitarilyEquivRep (gnsRep hφ_pd) πW :=
    (isUnitarilyEquivRep_iff _ _).mpr ⟨U, hU⟩
  refine ⟨φ, hφ_pd, continuous_diagMatrixCoeff hc ξ,
    (isAlmostInvariantVec_iff _ Q ε _).mpr ⟨by rw [← U.norm_map, hU_vec]; exact hξ_norm,
      fun g hg ↦ ?_⟩,
    fun hinv ↦ hasNonzeroInvariantVec_of_subrepresentation
      ((IsUnitarilyEquivRep.hasNonzeroInvariantVec_iff heq).mp hinv)⟩
  rw [← U.norm_map, map_sub, hU g _, hU_vec]
  change ‖((πW g ξW - ξW : W) : H)‖ < ε
  rw [Submodule.coe_sub, ContRepresentation.coe_subrepresentation_apply]
  exact hξ_lt g hg

/-- Universe-independence of compact Kazhdan pairs: if $(Q, \varepsilon)$ is a compact Kazhdan
pair for a topological group $G$, then every strongly continuous unitary representation of $G$ on
a Hilbert space $H$ in an arbitrary universe $v$ admitting a $(Q, \varepsilon)$-almost-invariant
unit vector admits a nonzero invariant vector. -/
theorem IsCompactKazhdanPair.hasNonzeroInvariantVec_of_any_univ {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {Q : Set G} {ε : ℝ}
    (hK : IsCompactKazhdanPair G Q ε)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hc : IsStronglyContinuousRep π)
    (haiv : ∃ ξ : H, IsAlmostInvariantVec π Q ε ξ) :
    HasNonzeroInvariantVec π := by
  obtain ⟨ξ, hξ⟩ := haiv
  obtain ⟨φ, hφ_pd, hφ_cont, hφ_aiv, hback⟩ := exists_gns_of_almostInvariantVec hπ hc hξ
  exact hback (hK.2.2 (gnsRep hφ_pd) (isUnitary_gnsRep hφ_pd)
    (isStronglyContinuousRep_gnsRep hφ_pd hφ_cont.continuousAt) ⟨gnsCyclicVec hφ_pd, hφ_aiv⟩)

/-- A topological group $G$ has topological Kazhdan property `(T)` if it admits a compact Kazhdan
pair $(Q, \varepsilon)$. -/
def HasTopologicalPropertyT (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (Q : Set G) (ε : ℝ), IsCompactKazhdanPair G Q ε

/-- Characterization of topological Kazhdan property `(T)` via existence of a compact Kazhdan
pair. -/
theorem hasTopologicalPropertyT_iff (G : Type u) [Group G] [TopologicalSpace G] :
    HasTopologicalPropertyT G ↔ ∃ (Q : Set G) (ε : ℝ), IsCompactKazhdanPair G Q ε :=
  Iff.rfl

/-- Every subsingleton topological group has Kazhdan's property `(T)`. -/
@[simp]
theorem hasTopologicalPropertyT_of_subsingleton {G : Type u} [Group G] [TopologicalSpace G]
    [Subsingleton G] : HasTopologicalPropertyT G := by
  refine ⟨Set.univ, 1, Set.finite_univ.isCompact, zero_lt_one,
    fun {H} _ _ _ π _ _ ⟨ξ, hξ⟩ ↦ ⟨ξ, fun h0 ↦ by simpa [h0] using hξ.norm_eq_one, fun g ↦ ?_⟩⟩
  rw [Subsingleton.elim g 1, map_one, one_apply_eq_self]

/-- Representation characterization of Kazhdan's property `(T)` (Bekka--de la Harpe--Valette,
Proposition 1.2.1): a topological group $G$ has property `(T)` if and only if every strongly
continuous unitary representation of $G$ with compactly almost-invariant unit vectors admits a
nonzero invariant vector. -/
theorem hasTopologicalPropertyT_iff_forall_rep {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    HasTopologicalPropertyT G ↔
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : ContRepresentation ℂ G H),
        π.IsUnitary → IsStronglyContinuousRep π →
        HasCompactAlmostInvariantVectors π → HasNonzeroInvariantVec π := by
  constructor
  · rintro ⟨Q, ε, hQ, hε, hKaz⟩ H _ _ _ π hπ hc haiv
    exact hKaz π hπ hc ((hasCompactAlmostInvariantVectors_iff π).mp haiv Q hQ ε hε)
  · intro hall
    by_contra hnot
    let ι : Type u := {Q : Set G // IsCompact Q} × ℕ
    have hex : ∀ p : ι, ∃ (φ : G → ℂ) (hφ_pd : IsGroupPosDef φ),
        Continuous φ ∧
        IsAlmostInvariantVec (gnsRep hφ_pd) p.1.1 (1 / ((p.2 : ℝ) + 1)) (gnsCyclicVec hφ_pd) ∧
        ¬ HasNonzeroInvariantVec (gnsRep hφ_pd) := by
      intro p
      have hpos : (0 : ℝ) < 1 / ((p.2 : ℝ) + 1) := by positivity
      have hnot_pair : ¬ IsCompactKazhdanPair G p.1.1 (1 / ((p.2 : ℝ) + 1)) :=
        fun hk ↦ hnot ⟨p.1.1, 1 / ((p.2 : ℝ) + 1), hk⟩
      rw [isCompactKazhdanPair_iff] at hnot_pair
      push Not at hnot_pair
      obtain ⟨H, _, _, _, π, hπ, hc, ⟨ξ, hξ_aiv⟩, hno_inv⟩ := hnot_pair p.1.2 hpos
      obtain ⟨φ, hφ_pd, hφ_cont, hφ_aiv, hback⟩ := exists_gns_of_almostInvariantVec hπ hc hξ_aiv
      exact ⟨φ, hφ_pd, hφ_cont, hφ_aiv, fun hinv ↦ hno_inv (hback hinv)⟩
    choose φ hφ_pd hφ_cont hφ_aiv hφ_no_inv using hex
    let E : ι → Type u := fun p ↦ gnsHilbertSpace (hφ_pd p)
    let ρ : ∀ p : ι, ContRepresentation ℂ G (E p) := fun p ↦ gnsRep (hφ_pd p)
    have hρ_unit : ∀ p : ι, (ρ p).IsUnitary := fun p ↦ isUnitary_gnsRep (hφ_pd p)
    have hρ_cont : ∀ p : ι, IsStronglyContinuousRep (ρ p) := fun p ↦
      isStronglyContinuousRep_gnsRep (hφ_pd p) (hφ_cont p).continuousAt
    let πSum : ContRepresentation ℂ G (lp E 2) := ContRepresentation.hilbertSum ρ hρ_unit
    have hπSum_aiv : HasCompactAlmostInvariantVectors πSum :=
      (hasCompactAlmostInvariantVectors_iff πSum).mpr fun K hK ε hε ↦ by
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        let p : ι := (⟨K, hK⟩, n)
        obtain ⟨hpn, hplt⟩ := (isAlmostInvariantVec_iff _ _ _ _).mp (hφ_aiv p)
        refine ⟨lp.single 2 p (gnsCyclicVec (hφ_pd p)),
          (isAlmostInvariantVec_iff _ _ _ _).mpr
            ⟨(lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2) p _).trans hpn, fun g hg ↦ ?_⟩⟩
        have hact : πSum g (lp.single 2 p (gnsCyclicVec (hφ_pd p))) -
            lp.single 2 p (gnsCyclicVec (hφ_pd p)) =
            lp.single 2 p (ρ p g (gnsCyclicVec (hφ_pd p)) - gnsCyclicVec (hφ_pd p)) := by
          apply lp.ext; funext q
          rw [lp.coeFn_sub, Pi.sub_apply, ContRepresentation.hilbertSum_apply_apply]
          by_cases hqp : q = p
          · subst hqp; simp [lp.single_apply]
          · simp [lp.single_apply, hqp]
        rw [hact, lp.norm_single]
        · exact (hplt g hg).trans hn
        · norm_num
    obtain ⟨v, hv_ne, hv_inv⟩ := hall πSum (ContRepresentation.isUnitary_hilbertSum ρ hρ_unit)
      (isStronglyContinuousRep_hilbertSum ρ hρ_unit hρ_cont) hπSum_aiv
    have hex_p : ∃ p : ι, v p ≠ 0 := by
      by_contra hzero; push Not at hzero; exact hv_ne (lp.ext (funext hzero))
    obtain ⟨p, hvp_ne⟩ := hex_p
    refine hφ_no_inv p ⟨v p, hvp_ne, fun g ↦ ?_⟩
    simpa [πSum, ContRepresentation.hilbertSum_apply_apply] using
      congrArg (fun x : lp E 2 ↦ x p) (hv_inv g)

end PropertyTDefs

/-! ### Fell--Wang isolation criterion -/

section FellWangIsolation

variable {G : Type u} [Group G] [TopologicalSpace G]

private lemma trivial_diagMatrixCoeff_eq [IsTopologicalGroup G]
    (v : (UnitaryDual.trivial G).repSpace) (g : G) :
    diagMatrixCoeff (UnitaryDual.trivial G).rep v g = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨U₀, hU₀⟩ :=
    (isUnitarilyEquivRep_iff (UnitaryDual.trivial G).rep (ContRepresentation.trivial ℂ G ℂ)).mp
      (UnitaryDual.isUnitarilyEquivRep_trivial G)
  rw [diagMatrixCoeff_apply, ← U₀.inner_map_map, hU₀ g v]
  change ⟪U₀ v, U₀ v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ)
  rw [inner_self_eq_norm_sq_to_K, U₀.norm_map, Complex.ofReal_pow]; rfl

omit [TopologicalSpace G] in
private lemma isUnitarilyEquivRep_trivial_of_isIrreducible_hasNonzeroInvariantVec
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ G H} (hirr : IsIrreducibleUnitaryRep π)
    (hinv : HasNonzeroInvariantVec π) :
    IsUnitarilyEquivRep π (ContRepresentation.trivial ℂ G ℂ) := by
  obtain ⟨v, hv_ne, hv_inv⟩ := hinv
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let w : H := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hw_norm : ‖w‖ = 1 := by
    simp only [w, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
      inv_mul_cancel₀ hv_pos.ne']
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_norm; norm_num at hw_norm
  have hw_inv : ∀ g : G, π g w = w := fun g ↦ by simp only [w, map_smul, hv_inv g]
  let W : Submodule ℂ H := Submodule.span ℂ {w}
  have hW_inv : ∀ g : G, ∀ x ∈ W, π g x ∈ W := fun g x hx ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, hw_inv g]; exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  have hW_top : W = ⊤ := by
    rcases hirr.eq_bot_or_eq_top (Submodule.isClosed_of_finiteDimensional W) hW_inv with hbot | htop
    · exfalso
      have hmem : w ∈ W := Submodule.subset_span (Set.mem_singleton w)
      rw [hbot, Submodule.mem_bot] at hmem; exact hw_ne hmem
    · exact htop
  have hdecomp : ∀ x : H, x = ⟪w, x⟫_ℂ • w := fun x ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hW_top ▸ Submodule.mem_top : x ∈ W)
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hw_norm]; simp
  let L_fwd : H →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ ⟪w, x⟫_ℂ
      map_add' := fun x y ↦ inner_add_right w x y
      map_smul' := fun c x ↦ by simp [inner_smul_right] }
  let L_bwd : ℂ →ₗ[ℂ] H :=
    { toFun := fun c ↦ c • w
      map_add' := fun c d ↦ add_smul c d w
      map_smul' := fun c d ↦ by simp [smul_smul] }
  let U : H ≃ₗᵢ[ℂ] ℂ :=
    { toLinearEquiv := LinearEquiv.ofLinearMap L_fwd L_bwd
        (LinearMap.ext fun c ↦ by
          change ⟪w, c • w⟫_ℂ = c
          rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hw_norm]; simp)
        (LinearMap.ext fun x ↦ (hdecomp x).symm)
      norm_map' := fun x ↦ by
        change ‖⟪w, x⟫_ℂ‖ = ‖x‖
        conv_rhs => rw [hdecomp x]
        rw [norm_smul, hw_norm, mul_one] }
  refine (isUnitarilyEquivRep_iff _ _).mpr ⟨U, fun g x ↦ ?_⟩
  change ⟪w, π g x⟫_ℂ = ⟪w, x⟫_ℂ
  rw [((isIrreducibleUnitaryRep_iff π).mp hirr).2.1.inner_map_right, hw_inv g⁻¹]

private lemma isOpen_trivial_of_hasTopologicalPropertyT [IsTopologicalGroup G]
    (hT : HasTopologicalPropertyT G) :
    IsOpen ({UnitaryDual.trivial G} : Set (UnitaryDual G)) := by
  obtain ⟨Q, ε, hQ, hε, hKaz⟩ := hT
  obtain ⟨U₀, _⟩ :=
    (isUnitarilyEquivRep_iff (UnitaryDual.trivial G).rep (ContRepresentation.trivial ℂ G ℂ)).mp
      (UnitaryDual.isUnitarilyEquivRep_trivial G)
  let u₀ : (UnitaryDual.trivial G).repSpace := U₀.symm 1
  have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀]
  let K : Set G := insert 1 Q
  let δ : ℝ := min (ε ^ 2 / 8) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  let V : Set (UnitaryDual G) := fellBasicSet (UnitaryDual.trivial G) K δ (fun _ : Fin 1 ↦ u₀)
  have hV_eq : V = {UnitaryDual.trivial G} := by
    ext y; constructor
    · intro hy
      obtain ⟨η, hη⟩ := (mem_fellBasicSet_iff.mp hy) 0
      have hη_bound : ∀ g ∈ K, ‖(1 : ℂ) - diagMatrixCoeff y.rep η g‖ < δ := fun g hg ↦ by
        have h := hη g hg
        rwa [trivial_diagMatrixCoeff_eq u₀ g, hu₀_norm, one_pow, Complex.ofReal_one] at h
      have h1_lt : |1 - ‖η‖ ^ 2| < δ := by
        have h := hη_bound 1 (Set.mem_insert 1 Q)
        rwa [diagMatrixCoeff_one, show (1 : ℂ) - ((‖η‖ ^ 2 : ℝ) : ℂ) =
          (((1 - ‖η‖ ^ 2 : ℝ) : ℂ)) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs] at h
      have hδ_q : δ ≤ 1 / 4 := min_le_right _ _
      have hδ_e : δ ≤ ε ^ 2 / 8 := min_le_left _ _
      have hη_sq_gt : (3 : ℝ) / 4 < ‖η‖ ^ 2 := by linarith [(abs_lt.mp h1_lt).2]
      have hη_pos : 0 < ‖η‖ := by nlinarith [norm_nonneg η]
      let η' : y.repSpace := ((‖η‖⁻¹ : ℝ) : ℂ) • η
      have hη'_norm : ‖η'‖ = 1 := by
        simp only [η', norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hη_pos.le), inv_mul_cancel₀ hη_pos.ne']
      have haiv : IsAlmostInvariantVec y.rep Q ε η' :=
        (isAlmostInvariantVec_iff _ Q ε _).mpr ⟨hη'_norm, fun g hg ↦ by
          have hlt := hη_bound g (Set.mem_insert_of_mem 1 hg)
          have hre_lt : 1 - (diagMatrixCoeff y.rep η g).re < δ := by
            rw [show 1 - (diagMatrixCoeff y.rep η g).re =
              ((1 : ℂ) - diagMatrixCoeff y.rep η g).re by simp]
            exact (Complex.re_le_norm _).trans_lt hlt
          have hsub_lt : ‖η‖ ^ 2 - (diagMatrixCoeff y.rep η g).re < 2 * δ := by
            linarith [(abs_lt.mp h1_lt).1]
          have hcoef : (diagMatrixCoeff y.rep η' g).re =
              (‖η‖ ^ 2)⁻¹ * (diagMatrixCoeff y.rep η g).re := by
            rw [show η' = ((‖η‖⁻¹ : ℝ) : ℂ) • η from rfl, diagMatrixCoeff_smul]
            simp only [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hη_pos.le), inv_pow,
              Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          have hsq : ‖y.rep g η' - η'‖ ^ 2 < ε ^ 2 := by
            rw [norm_rep_sub_self_sq_of_norm_eq_one y.isUnitary hη'_norm g, hcoef,
              show 1 - (‖η‖ ^ 2)⁻¹ * (diagMatrixCoeff y.rep η g).re =
                (‖η‖ ^ 2)⁻¹ * (‖η‖ ^ 2 - (diagMatrixCoeff y.rep η g).re) by
                field_simp [hη_pos.ne']]
            have hinv_lt : (‖η‖ ^ 2)⁻¹ < 4 / 3 := by
              rw [inv_lt_iff_one_lt_mul₀ (by positivity)]; linarith
            have hnn : 0 ≤ ‖η‖ ^ 2 - (diagMatrixCoeff y.rep η g).re := by
              linarith [norm_diagMatrixCoeff_le y.isUnitary η g,
                Complex.re_le_norm (diagMatrixCoeff y.rep η g)]
            have hprod : (‖η‖ ^ 2)⁻¹ * (‖η‖ ^ 2 - (diagMatrixCoeff y.rep η g).re) <
                (4 / 3) * (2 * δ) :=
              (mul_le_mul_of_nonneg_right hinv_lt.le hnn).trans_lt (by linarith)
            nlinarith [sq_pos_of_pos hε]
          nlinarith [norm_nonneg (y.rep g η' - η'), hε]⟩
      have hinv := hKaz y.rep y.isUnitary y.isStronglyContinuous ⟨η', haiv⟩
      have heq := isUnitarilyEquivRep_trivial_of_isIrreducible_hasNonzeroInvariantVec
        y.isIrreducible hinv
      exact Set.mem_singleton_iff.mpr <| UnitaryDual.eq_iff_isUnitarilyEquivRep.mpr <|
        heq.trans (UnitaryDual.isUnitarilyEquivRep_trivial G).symm
    · intro hy; rw [Set.mem_singleton_iff.mp hy]; exact self_mem_fellBasicSet hδ _
  exact hV_eq ▸ isOpen_fellBasicSet (hQ.insert 1) hδ _

omit [TopologicalSpace G] in
private lemma hasNonzeroInvariantVec_of_posDef_sub_const
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (ξ : H) {t : ℝ} (ht : 0 < t)
    (hsub : IsGroupPosDef (diagMatrixCoeff π ξ - fun _ : G ↦ (t : ℂ))) :
    HasNonzeroInvariantVec π := by
  let W : Submodule ℂ H := (Submodule.span ℂ (Set.range fun g : G ↦ π g ξ)).topologicalClosure
  have : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hW := cyclicSubmodule_invariant π ξ
  let πW := ContRepresentation.subrepresentation π W hW
  have hπW : πW.IsUnitary := hπ.subrepresentation hW
  let ξW : W := ⟨ξ, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, by simp⟩)⟩
  have hcyc := cyclicSubrep_dense π ξ
  have hsubW : IsGroupPosDef (diagMatrixCoeff πW ξW - fun _ : G ↦ (t : ℂ)) := by
    rwa [show diagMatrixCoeff πW ξW = diagMatrixCoeff π ξ from
      funext fun g ↦ diagMatrixCoeff_subrepresentation π W hW ξW g]
  obtain ⟨T, _, _, _, hT_rep⟩ :=
    exists_intertwiner_of_posDef_sub hπW ξW hcyc (isGroupPosDef_const ht.le) hsubW
  let w : W := T ξW
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have h1 := hT_rep 1
    rw [show T ξW = 0 from h0, map_zero, inner_zero_left] at h1
    exact (Complex.ofReal_ne_zero.mpr ht.ne') h1
  have hw_inv : ∀ g : G, πW g w = w := fun g ↦ by
    have horth_gen : ∀ h : G, ⟪πW g w - w, πW h ξW⟫_ℂ = 0 := fun h ↦ by
      rw [inner_sub_left, hπW.inner_map_right, hπW.inner_map_right]
      change ⟪πW h⁻¹ (πW g (T ξW)), ξW⟫_ℂ - ⟪πW h⁻¹ (T ξW), ξW⟫_ℂ = 0
      rw [show πW h⁻¹ (πW g (T ξW)) = πW (h⁻¹ * g) (T ξW) by rw [map_mul]; rfl,
        ← hT_rep (h⁻¹ * g), ← hT_rep h⁻¹, sub_self]
    have horth_span : (Submodule.span ℂ (Set.range fun h : G ↦ πW h ξW) : Set W) ⊆
        {x : W | ⟪πW g w - w, x⟫_ℂ = 0} := fun u hu ↦
      Submodule.span_induction (by rintro _ ⟨h, rfl⟩; exact horth_gen h) (inner_zero_right _)
        (fun a b _ _ ha hb ↦ by change ⟪_, a + b⟫_ℂ = 0; rw [inner_add_right, ha, hb, add_zero])
        (fun c a _ ha ↦ by change ⟪_, c • a⟫_ℂ = 0; rw [inner_smul_right, ha, mul_zero]) hu
    have hself : ⟪πW g w - w, πW g w - w⟫_ℂ = 0 :=
      closure_minimal horth_span
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
        (by change πW g w - w ∈
          (Submodule.span ℂ (Set.range fun h : G ↦ πW h ξW)).topologicalClosure
            rw [hcyc]; exact Submodule.mem_top)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
  exact hasNonzeroInvariantVec_of_subrepresentation ⟨w, hw_ne, hw_inv⟩

private lemma convex_join_singleton {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ : E) {D : Set E} (hD : Convex ℝ D) :
    Convex ℝ {z : E | ∃ (t : ℝ) (d : E), t ∈ Icc (0 : ℝ) 1 ∧ d ∈ D ∧ z = t • x₀ + (1 - t) • d} := by
  rintro z₁ ⟨t₁, d₁, ⟨ht10, ht11⟩, hd₁, rfl⟩ z₂ ⟨t₂, d₂, ⟨ht20, ht21⟩, hd₂, rfl⟩ a b ha hb hab
  let t : ℝ := a * t₁ + b * t₂
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by nlinarith
  have h1t : 1 - t = a * (1 - t₁) + b * (1 - t₂) := by dsimp only [t]; nlinarith
  rcases eq_or_lt_of_le (sub_nonneg.mpr ht1) with h0 | hpos
  · have ht_eq1 : t = 1 := by linarith
    have ha1 : a * (1 - t₁) = 0 := by nlinarith [sub_nonneg.mpr ht11, sub_nonneg.mpr ht21]
    have hb1 : b * (1 - t₂) = 0 := by nlinarith [sub_nonneg.mpr ht11, sub_nonneg.mpr ht21]
    refine ⟨1, d₁, ⟨zero_le_one, le_rfl⟩, hd₁, ?_⟩
    simp only [one_smul, sub_self, zero_smul, add_zero, smul_add, smul_smul, ha1, hb1]
    rw [← add_smul]; change (t • x₀ : E) = x₀; rw [ht_eq1, one_smul]
  · refine ⟨t, (a * (1 - t₁) / (1 - t)) • d₁ + (b * (1 - t₂) / (1 - t)) • d₂, ⟨ht0, ht1⟩,
      hD hd₁ hd₂ (div_nonneg (mul_nonneg ha (sub_nonneg.mpr ht11)) hpos.le)
        (div_nonneg (mul_nonneg hb (sub_nonneg.mpr ht21)) hpos.le)
        (by rw [← add_div, ← h1t, div_self hpos.ne']), ?_⟩
    simp only [smul_add, smul_smul, mul_div_cancel₀ _ hpos.ne']
    rw [show t • x₀ = (a * t₁) • x₀ + (b * t₂) • x₀ by rw [← add_smul]]; abel

private lemma hasTopologicalPropertyT_of_isOpen_trivial [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G]
    (hopen : IsOpen ({UnitaryDual.trivial G} : Set (UnitaryDual G))) :
    HasTopologicalPropertyT G := by
  let mG : MeasurableSpace G := borel G
  have instBorel : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  -- Step 1: Fell neighborhood forces nearby pure states to equal 1
  obtain ⟨K, hK, ε, hε, m, ξ, hsub⟩ :=
    mem_nhds_fellTopology_iff.mp (hopen.mem_nhds (Set.mem_singleton _))
  let M₀ : ℝ := (∑ i : Fin m, ‖ξ i‖ ^ 2) + 1
  have hM₀_pos : 0 < M₀ := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖ξ i‖]
  let ε₁ : ℝ := ε / M₀
  have hε₁_pos : 0 < ε₁ := div_pos hε hM₀_pos
  have hpure_eq_one : ∀ φ ∈ (NormalizedContinuousPosDef G).extremePoints ℝ,
      (∀ g ∈ K, ‖φ g - 1‖ < ε₁) → φ = fun _ ↦ (1 : ℂ) := by
    intro φ hφ hclose
    let φp : PurePosDefState G := ⟨φ, hφ⟩
    let y : UnitaryDual G := UnitaryDual.ofPureState φp
    obtain ⟨U_y, hU_y⟩ := (isUnitarilyEquivRep_iff y.rep (gnsRep φp.isGroupPosDef)).mp
      (UnitaryDual.isUnitarilyEquivRep_ofPureState φp)
    let v₀ : y.repSpace := U_y.symm (gnsCyclicVec φp.isGroupPosDef)
    have hv₀_diag : ∀ g : G, diagMatrixCoeff y.rep v₀ g = φ g := fun g ↦ by
      rw [diagMatrixCoeff_apply, ← U_y.inner_map_map, hU_y g v₀, U_y.apply_symm_apply,
        ← diagMatrixCoeff_apply]
      exact diagMatrixCoeff_gnsRep_gnsCyclicVec φp.isGroupPosDef g
    have hy_mem : y ∈ fellBasicSet (UnitaryDual.trivial G) K ε ξ :=
      mem_fellBasicSet_iff.mpr fun i ↦ ⟨((‖ξ i‖ : ℝ) : ℂ) • v₀, fun g hg ↦ by
        rw [trivial_diagMatrixCoeff_eq (ξ i) g, diagMatrixCoeff_smul, hv₀_diag g,
          Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          show ((‖ξ i‖ ^ 2 : ℝ) : ℂ) - ((‖ξ i‖ ^ 2 : ℝ) : ℂ) * φ g =
            ((‖ξ i‖ ^ 2 : ℝ) : ℂ) * (1 - φ g) by ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_sub_rev]
        have hle_M : ‖ξ i‖ ^ 2 ≤ M₀ := by
          linarith [Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖ξ j‖) (Finset.mem_univ i)]
        calc ‖ξ i‖ ^ 2 * ‖φ g - 1‖ ≤ M₀ * ‖φ g - 1‖ :=
              mul_le_mul_of_nonneg_right hle_M (norm_nonneg _)
          _ < M₀ * ε₁ := mul_lt_mul_of_pos_left (hclose g hg) hM₀_pos
          _ = ε := mul_div_cancel₀ ε hM₀_pos.ne'⟩
    have hy_triv : y = UnitaryDual.trivial G := Set.mem_singleton_iff.mp (hsub hy_mem)
    have heq_triv : IsUnitarilyEquivRep (gnsRep φp.isGroupPosDef)
        (ContRepresentation.trivial ℂ G ℂ) := by
      have h1 : IsUnitarilyEquivRep (gnsRep φp.isGroupPosDef) y.rep :=
        (UnitaryDual.isUnitarilyEquivRep_ofPureState φp).symm
      rw [hy_triv] at h1
      exact h1.trans (UnitaryDual.isUnitarilyEquivRep_trivial G)
    obtain ⟨U, hU⟩ := (isUnitarilyEquivRep_iff _ _).mp heq_triv
    funext g
    have hact : gnsRep φp.isGroupPosDef g (gnsCyclicVec φp.isGroupPosDef) =
        gnsCyclicVec φp.isGroupPosDef := U.injective (by rw [hU g]; rfl)
    have h1 := diagMatrixCoeff_gnsRep_gnsCyclicVec φp.isGroupPosDef 1
    rw [diagMatrixCoeff_apply, map_one, one_apply_eq_self] at h1
    change φp.toFun g = 1
    rw [← diagMatrixCoeff_gnsRep_gnsCyclicVec φp.isGroupPosDef g, diagMatrixCoeff_apply, hact]
    exact h1.trans φp.apply_one
  -- Step 2: Separate L₁ from D := closure (convexHull ℝ (Ext(C) \ {L₁})) via Raikov + Milman
  have h1_norm : (fun _ : G ↦ (1 : ℂ)) ∈ NormalizedContinuousPosDef G :=
    const_one_mem_normalizedContinuousPosDef
  have h1_extr : (fun _ : G ↦ (1 : ℂ)) ∈ (NormalizedContinuousPosDef G).extremePoints ℝ :=
    (const_one_mem_extremePoints_normalizedContinuousPosDef G).1
  have h1_le1 : (fun _ : G ↦ (1 : ℂ)) ∈ ContinuousPosDefLeOne G :=
    mem_continuousPosDefLeOne_of_mem_normalized h1_norm
  let C : Set (WeakDual ℂ (Lp ℂ 1 μ)) := posDefLeOneWeakDualSet μ
  let L₁ : WeakDual ℂ (Lp ℂ 1 μ) := posDefToWeakDual μ (fun _ ↦ (1 : ℂ)) h1_le1
  obtain ⟨U₁, hU₁_nhds, hU₁_bd⟩ := exists_weakDual_nhds_compactUniform_lt μ h1_norm hK hε₁_pos
  obtain ⟨U₂, hU₂_nhds, h0_not_U₂, _⟩ := exists_weakDual_nhds_sep_re_le_half μ h1_norm
  let E₀ : Set (WeakDual ℂ (Lp ℂ 1 μ)) := C.extremePoints ℝ \ {L₁}
  let D : Set (WeakDual ℂ (Lp ℂ 1 μ)) := closure (convexHull ℝ E₀)
  have hE₀_sub_C : E₀ ⊆ C := Set.sdiff_subset.trans extremePoints_subset
  have hL₁_not_clE₀ : L₁ ∉ closure E₀ := fun hcl ↦ by
    obtain ⟨L, ⟨hLU₁, hLU₂⟩, hLE₀⟩ :=
      mem_closure_iff_nhds.mp hcl (U₁ ∩ U₂) (Filter.inter_mem hU₁_nhds hU₂_nhds)
    have hL_extr := hLE₀.1
    rw [extremePoints_posDefLeOneWeakDualSet μ] at hL_extr
    rcases hL_extr with rfl | ⟨φ, hφ_extr, rfl⟩
    · exact h0_not_U₂ hLU₂
    · have hφ_eq := hpure_eq_one φ hφ_extr
        (hU₁_bd φ (mem_continuousPosDefLeOne_of_mem_normalized hφ_extr.1) hLU₁)
      exact hLE₀.2 (by simp only [Set.mem_singleton_iff, L₁]; congr 1)
  have hL₁_not_D : L₁ ∉ D := fun hmem ↦
    hL₁_not_clE₀ (purePosDef_mem_closure_of_mem_closure_convexHull μ hE₀_sub_C h1_extr hmem)
  -- Step 3: Krein-Milman decomposition C ⊆ join(L₁, D)
  have : ContinuousSMul ℝ (WeakDual ℂ (Lp ℂ 1 μ)) := WeakDual.instContinuousSMul ℝ
  have : LocallyConvexSpace ℝ (WeakDual ℂ (Lp ℂ 1 μ)) :=
    (LinearMap.weakBilin_withSeminorms (topDualPairing ℂ (Lp ℂ 1 μ))).toLocallyConvexSpace
  have hD_sub_C : D ⊆ C := closure_minimal
    (convexHull_min hE₀_sub_C (convex_posDefLeOneWeakDualSet μ)) (isClosed_posDefLeOneWeakDualSet μ)
  have hD_comp : IsCompact D :=
    (isCompact_posDefLeOneWeakDualSet μ).of_isClosed_subset isClosed_closure hD_sub_C
  have h0_mem_D : (0 : WeakDual ℂ (Lp ℂ 1 μ)) ∈ D :=
    subset_closure (subset_convexHull ℝ E₀ ⟨(extremePoints_posDefLeOneWeakDualSet μ).symm ▸
      Or.inl rfl,
      by simp only [Set.mem_singleton_iff, L₁]; exact (const_one_ne_zero_posDefToWeakDual μ).symm⟩)
  let S : Set (WeakDual ℂ (Lp ℂ 1 μ)) :=
    {L | ∃ (t : ℝ) (d : WeakDual ℂ (Lp ℂ 1 μ)),
      t ∈ Icc (0 : ℝ) 1 ∧ d ∈ D ∧ L = t • L₁ + (1 - t) • d}
  have hS_comp : IsCompact S := by
    rw [show S = (fun p : ℝ × WeakDual ℂ (Lp ℂ 1 μ) ↦ p.1 • L₁ + (1 - p.1) • p.2) ''
        (Icc (0 : ℝ) 1 ×ˢ D) by
      ext L; exact ⟨fun ⟨t, d, ht, hd, h⟩ ↦ ⟨(t, d), ⟨ht, hd⟩, h.symm⟩,
        fun ⟨⟨t, d⟩, ⟨ht, hd⟩, h⟩ ↦ ⟨t, d, ht, hd, h.symm⟩⟩]
    exact (isCompact_Icc.prod hD_comp).image
      ((continuous_fst.smul continuous_const).add
        ((continuous_const.sub continuous_fst).smul continuous_snd))
  have hC_sub_S : C ⊆ S := by
    dsimp only [C]
    rw [← closure_convexHull_extremePoints (isCompact_posDefLeOneWeakDualSet μ)
      (convex_posDefLeOneWeakDualSet μ)]
    refine closure_minimal (convexHull_min (fun L hL_extr ↦ ?_)
      (convex_join_singleton L₁ (convex_convexHull ℝ E₀).closure)) hS_comp.isClosed
    by_cases hLL₁ : L = L₁
    · exact ⟨1, 0, ⟨zero_le_one, le_rfl⟩, h0_mem_D, by simp [hLL₁]⟩
    · exact ⟨0, L, ⟨le_rfl, zero_le_one⟩, subset_closure (subset_convexHull ℝ E₀ ⟨hL_extr, hLL₁⟩),
        by simp⟩
  -- Step 4: Weak-* neighborhood Dᶜ of L₁ yields compact Q and η > 0
  have hDc_nhds : Dᶜ ∈ 𝓝 L₁ := isClosed_closure.isOpen_compl.mem_nhds hL₁_not_D
  obtain ⟨s, α, hα_pos, hs_sub⟩ : ∃ (s : Finset (Lp ℂ 1 μ)) (α : ℝ), 0 < α ∧
      ∀ L : WeakDual ℂ (Lp ℂ 1 μ), (∀ f ∈ s, ‖L f - L₁ f‖ < α) → L ∉ D := by
    obtain ⟨s, α, hα, hsub_ball⟩ :=
      ((LinearMap.weakBilin_withSeminorms (topDualPairing ℂ (Lp ℂ 1 μ))).mem_nhds_iff L₁ Dᶜ).mp
        hDc_nhds
    refine ⟨s, α, hα, fun L hL ↦ hsub_ball ?_⟩
    exact Seminorm.finset_sup_apply_lt hα fun f hf ↦ hL f hf
  have hcc_approx : ∀ f : Lp ℂ 1 μ, ∃ h : C_c(G, ℂ),
      ‖CompactlySupportedContinuousMap.toLp 1 μ ℂ h - f‖ < α / 4 := fun f ↦ by
    obtain ⟨h, hh⟩ := (CompactlySupportedContinuousMap.denseRange_toLp (p := 1) (hp := by norm_num)
      μ ℂ).exists_dist_lt f (by positivity : 0 < α / 4)
    exact ⟨h, by simpa [dist_eq_norm, norm_sub_rev] using hh⟩
  choose h_cc hh_close using hcc_approx
  let Q : Set G := ⋃ f ∈ s, tsupport (h_cc f)
  have hQ_comp : IsCompact Q := s.isCompact_biUnion fun f _ ↦ (h_cc f).hasCompactSupport
  let M : ℝ := (∑ f ∈ s, ‖CompactlySupportedContinuousMap.toLp 1 μ ℂ (h_cc f)‖) + 1
  have hM_pos : 0 < M := by
    linarith [Finset.sum_nonneg fun f (_ : f ∈ s) ↦
      norm_nonneg (CompactlySupportedContinuousMap.toLp 1 μ ℂ (h_cc f))]
  let η : ℝ := α / (2 * M)
  have hη_pos : 0 < η := by positivity
  have hnot_D_of_close : ∀ (ψ : G → ℂ) (hψ : ψ ∈ ContinuousPosDefLeOne G),
      (∀ g ∈ Q, ‖ψ g - 1‖ < η) → posDefToWeakDual μ ψ hψ ∉ D := by
    intro ψ hψ hclose
    refine hs_sub (posDefToWeakDual μ ψ hψ) fun f hf ↦ ?_
    let h := h_cc f
    let hL1 : Lp ℂ 1 μ := CompactlySupportedContinuousMap.toLp 1 μ ℂ h
    have hcoe : (hL1 : G → ℂ) =ᵐ[μ] (h : G → ℂ) := CompactlySupportedContinuousMap.coeFn_toLp ℂ h
    have h1 : ‖posDefToWeakDual μ ψ hψ f - posDefToWeakDual μ ψ hψ hL1‖ < α / 4 := by
      rw [← map_sub]
      calc ‖posDefToWeakDual μ ψ hψ (f - hL1)‖
          ≤ ‖(posDefToWeakDual μ ψ hψ).toStrongDual‖ * ‖f - hL1‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖f - hL1‖ :=
            mul_le_mul_of_nonneg_right (norm_posDefToWeakDual_le_one μ ψ hψ) (norm_nonneg _)
        _ < α / 4 := by rw [one_mul, norm_sub_rev]; exact hh_close f
    have h2 : ‖L₁ hL1 - L₁ f‖ < α / 4 := by
      rw [← map_sub]
      calc ‖L₁ (hL1 - f)‖
          ≤ ‖L₁.toStrongDual‖ * ‖hL1 - f‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖hL1 - f‖ :=
            mul_le_mul_of_nonneg_right (norm_posDefToWeakDual_le_one μ _ h1_le1) (norm_nonneg _)
        _ < α / 4 := by rw [one_mul]; exact hh_close f
    have h3 : ‖posDefToWeakDual μ ψ hψ hL1 - L₁ hL1‖ < α / 2 := by
      rw [posDefToWeakDual_apply, posDefToWeakDual_apply]
      have heqψ : (∫ g : G, hL1 g * ψ g ∂μ) = ∫ g : G, h g * ψ g ∂μ :=
        integral_congr_ae (hcoe.mono fun g hg ↦ by dsimp only; rw [hg])
      have heq1 : (∫ g : G, hL1 g * (1 : ℂ) ∂μ) = ∫ g : G, h g * (1 : ℂ) ∂μ :=
        integral_congr_ae (hcoe.mono fun g hg ↦ by dsimp only; rw [hg])
      have hintψ : Integrable (fun g : G ↦ h g * ψ g) μ :=
        (h.continuous.mul (mem_continuousPosDefLeOne_iff.mp hψ).1).integrable_of_hasCompactSupport
          h.hasCompactSupport.mul_right
      have hint1 : Integrable (fun g : G ↦ h g * (1 : ℂ)) μ :=
        (h.continuous.mul continuous_const).integrable_of_hasCompactSupport
          h.hasCompactSupport.mul_right
      rw [heqψ, heq1, ← integral_sub hintψ hint1]
      calc ‖∫ g : G, (h g * ψ g - h g * 1) ∂μ‖
          ≤ ∫ g : G, ‖h g * ψ g - h g * 1‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ g : G, ‖h g‖ * η ∂μ := integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((h.continuous.norm.mul continuous_const).integrable_of_hasCompactSupport
              h.hasCompactSupport.norm.mul_right)
            (Filter.Eventually.of_forall fun g ↦ by
              by_cases hg : g ∈ tsupport h
              · dsimp only; rw [← mul_sub, norm_mul]
                exact mul_le_mul_of_nonneg_left
                  (hclose g (Set.mem_biUnion hf hg)).le (norm_nonneg _)
              · simp [image_eq_zero_of_notMem_tsupport hg])
        _ = (∫ g : G, ‖h g‖ ∂μ) * η := integral_mul_const _ _
        _ = ‖hL1‖ * η := by
            rw [L1.norm_eq_integral_norm,
              integral_congr_ae (hcoe.mono fun _ hx ↦ congrArg norm hx)]
        _ < M * η := by
            have hle : ‖hL1‖ ≤ ∑ f' ∈ s,
                ‖CompactlySupportedContinuousMap.toLp 1 μ ℂ (h_cc f')‖ :=
              Finset.single_le_sum
                (f := fun f' ↦ ‖CompactlySupportedContinuousMap.toLp 1 μ ℂ (h_cc f')‖)
                (fun _ _ ↦ norm_nonneg _) hf
            exact mul_lt_mul_of_pos_right (by linarith) hη_pos
        _ = α / 2 := by dsimp only [η]; field_simp [hM_pos.ne']
    let b₁ := posDefToWeakDual μ ψ hψ f - posDefToWeakDual μ ψ hψ hL1
    let b₂ := posDefToWeakDual μ ψ hψ hL1 - L₁ hL1
    let b₃ := L₁ hL1 - L₁ f
    rw [show posDefToWeakDual μ ψ hψ f - L₁ f = b₁ + b₂ + b₃ by dsimp only [b₁, b₂, b₃]; ring]
    linarith [norm_add_le (b₁ + b₂) b₃, norm_add_le b₁ b₂]
  -- Step 5: Verify that (Q, η) is a compact Kazhdan pair for G
  refine ⟨Q, η, hQ_comp, hη_pos, fun {H} _ _ _ π hπ hc ⟨ξ, hξ⟩ ↦ ?_⟩
  obtain ⟨hξ_norm, hξ_lt⟩ := (isAlmostInvariantVec_iff π Q η ξ).mp hξ
  let ψ : G → ℂ := diagMatrixCoeff π ξ
  have hψ_le1 : ψ ∈ ContinuousPosDefLeOne G :=
    mem_continuousPosDefLeOne_iff.mpr ⟨continuous_diagMatrixCoeff hc ξ,
      isGroupPosDef_diagMatrixCoeff hπ ξ, by simp [ψ, diagMatrixCoeff_one, hξ_norm]⟩
  have hLψ_not_D : posDefToWeakDual μ ψ hψ_le1 ∉ D := hnot_D_of_close ψ hψ_le1 fun g hg ↦ by
    rw [show ψ g - 1 = ⟪π g ξ - ξ, ξ⟫_ℂ by
      rw [inner_sub_left, inner_self_eq_norm_sq_to_K, hξ_norm]; simp [ψ, diagMatrixCoeff_apply]]
    exact ((norm_inner_le_norm _ _).trans_eq (by rw [hξ_norm, mul_one])).trans_lt (hξ_lt g hg)
  obtain ⟨t, d, ⟨ht0, ht1⟩, hd_D, hdecomp⟩ :=
    hC_sub_S ((mem_posDefLeOneWeakDualSet_iff μ).mpr ⟨ψ, hψ_le1, rfl⟩)
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun h0 ↦ by
    subst h0; simp only [zero_smul, sub_zero, one_smul, zero_add] at hdecomp
    exact hLψ_not_D (hdecomp ▸ hd_D)
  obtain ⟨ψd, hψd_le1, hd_eq⟩ := (mem_posDefLeOneWeakDualSet_iff μ).mp (hD_sub_C hd_D)
  have hψ_eq : ψ = t • (fun _ : G ↦ (1 : ℂ)) + (1 - t) • ψd :=
    posDefToWeakDual_injective μ hψ_le1
      (convex_continuousPosDefLeOne h1_le1 hψd_le1 ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1))
      (by rw [posDefToWeakDual_convex_combo μ h1_le1 hψd_le1 ht0 (sub_nonneg.mpr ht1)
            (add_sub_cancel t 1), hd_eq]; exact hdecomp)
  have hsub_pd : IsGroupPosDef (diagMatrixCoeff π ξ - fun _ : G ↦ (t : ℂ)) := by
    rw [show diagMatrixCoeff π ξ - (fun _ : G ↦ (t : ℂ)) =
        fun g : G ↦ ((1 - t : ℝ) : ℂ) * ψd g by
      funext g; change ψ g - (t : ℂ) = _; rw [hψ_eq]
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, mul_one, add_sub_cancel_left]]
    exact (mem_continuousPosDefLeOne_iff.mp hψd_le1).2.1.real_smul (sub_nonneg.mpr ht1)
  exact hasNonzeroInvariantVec_of_posDef_sub_const hπ ξ ht_pos hsub_pd

/-- **Fell--Wang isolation criterion**: a locally compact Hausdorff topological group $G$ has
Kazhdan's property `(T)` if and only if the trivial representation $1_G$ is an isolated point of
the unitary dual $\widehat{G}$ in the Fell topology. -/
theorem kazhdanPropertyT_iff_trivialFellIsolated [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] :
    HasTopologicalPropertyT G ↔
      IsOpen ({UnitaryDual.trivial G} : Set (UnitaryDual G)) :=
  ⟨isOpen_trivial_of_hasTopologicalPropertyT, hasTopologicalPropertyT_of_isOpen_trivial⟩

/-- Three-way characterization of Kazhdan's property `(T)` for locally compact Hausdorff
topological groups, linking existence of a compact Kazhdan pair, Fell-topological isolation of
the trivial representation $1_G \in \widehat{G}$, and the invariant-vector criterion across all
strongly continuous unitary representations. -/
theorem hasTopologicalPropertyT_iff_trivialFellIsolated_and_forall_rep [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] :
    (HasTopologicalPropertyT G ↔
      IsOpen ({UnitaryDual.trivial G} : Set (UnitaryDual G))) ∧
    (HasTopologicalPropertyT G ↔
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : ContRepresentation ℂ G H),
        π.IsUnitary → IsStronglyContinuousRep π →
        HasCompactAlmostInvariantVectors π → HasNonzeroInvariantVec π) :=
  ⟨kazhdanPropertyT_iff_trivialFellIsolated, hasTopologicalPropertyT_iff_forall_rep⟩

end FellWangIsolation

/-! ### Compact groups and the amenability--Property `(T)` dichotomy -/

section CompactAndDichotomy

/-- Every compact Hausdorff topological group has Kazhdan's property `(T)`, witnessed explicitly
by the compact Kazhdan pair `(Set.univ, 1)` via Haar Bochner averaging. -/
theorem hasTopologicalPropertyT_of_compactSpace {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] :
    HasTopologicalPropertyT G := by
  let mG : MeasurableSpace G := borel G
  have instBorel : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  have instFin : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  have hreal_pos : 0 < μ.real Set.univ := ENNReal.toReal_pos
    (isOpen_univ.measure_pos μ ⟨1, trivial⟩).ne' (measure_lt_top μ Set.univ).ne
  let c : ℝ := (μ.real Set.univ)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hreal_pos
  refine ⟨Set.univ, 1, isCompact_univ, zero_lt_one, fun {H} _ _ _ π _ hcont ⟨ξ, hξ⟩ ↦ ?_⟩
  obtain ⟨hξ_norm, hξ_lt⟩ := (isAlmostInvariantVec_iff π Set.univ 1 ξ).mp hξ
  have hcont_ξ : Continuous fun g : G ↦ π g ξ := (isStronglyContinuousRep_iff π).mp hcont ξ
  have hint : Integrable (fun g : G ↦ π g ξ) μ :=
    hcont_ξ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let w : H := (c : ℂ) • ∫ g : G, π g ξ ∂μ
  have hw_inv : ∀ h : G, π h w = w := fun h ↦ by
    dsimp only [w]
    rw [map_smul, ← ContinuousLinearMap.integral_comp_comm (π h) hint]
    congr 1
    rw [show (fun g : G ↦ π h (π g ξ)) = fun g : G ↦ π (h * g) ξ by
      funext g; rw [map_mul]; rfl, integral_mul_left_eq_self (fun g : G ↦ π g ξ) h]
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    obtain ⟨g₀, _, hg₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (hcont_ξ.sub continuous_const).norm.continuousOn
    have hw_sub : w - ξ = c • ∫ g : G, (π g ξ - ξ) ∂μ := by
      dsimp only [w]
      rw [Complex.coe_smul, integral_sub hint (integrable_const ξ), integral_const, smul_sub,
        smul_smul, inv_mul_cancel₀ hreal_pos.ne', one_smul]
    have hdist_lt : ‖w - ξ‖ < 1 := by
      rw [hw_sub, norm_smul, Real.norm_of_nonneg hc_pos.le]
      calc c * ‖∫ g : G, (π g ξ - ξ) ∂μ‖
          ≤ c * ∫ g : G, ‖π g ξ - ξ‖ ∂μ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hc_pos.le
        _ ≤ c * ∫ _ : G, ‖π g₀ ξ - ξ‖ ∂μ := mul_le_mul_of_nonneg_left
            (integral_mono (hint.sub (integrable_const ξ)).norm (integrable_const _)
              fun g ↦ hg₀_max (Set.mem_univ g)) hc_pos.le
        _ = ‖π g₀ ξ - ξ‖ := by
            rw [integral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hreal_pos.ne', one_mul]
        _ < 1 := hξ_lt g₀ trivial
    rw [h0, zero_sub, norm_neg, hξ_norm] at hdist_lt
    exact lt_irrefl _ hdist_lt
  exact ⟨w, hw_ne, hw_inv⟩

/-- **Amenable + Property `(T)` compactness dichotomy**: a locally compact topological
group with left Haar measure satisfying both Reiter's $(P_2)$ property and Kazhdan's property
`(T)` is compact. -/
theorem compactSpace_of_hasReiterP2_of_hasTopologicalPropertyT {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop] (hP2 : HasReiterP2 μ) (hT : HasTopologicalPropertyT G) :
    CompactSpace G := by
  have haiv := (hasReiterP2_iff_hasCompactAlmostInvariantVectors_leftRegular μ).mp hP2
  obtain ⟨Q, ε, hKaz⟩ := hT
  obtain ⟨f, hf_ne, hf_inv⟩ := hKaz.hasNonzeroInvariantVec_of_any_univ
    (isUnitary_leftRegular μ) (isStronglyContinuousRep_leftRegular μ)
    ((hasCompactAlmostInvariantVectors_iff _).mp haiv Q hKaz.1 ε hKaz.2.1)
  have hr_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  obtain ⟨h, hh_close⟩ := (CompactlySupportedContinuousMap.denseRange_toLp (p := 2)
    (hp := by norm_num) μ ℂ).exists_dist_lt f (by positivity : 0 < ‖f‖ / 4)
  let hLp : Lp ℂ 2 μ := CompactlySupportedContinuousMap.toLp 2 μ ℂ h
  have hdist : ‖hLp - f‖ < ‖f‖ / 4 := by simpa [hLp, dist_eq_norm, norm_sub_rev] using hh_close
  have hhLp_le : ‖hLp‖ < 5 / 4 * ‖f‖ := by
    have htri : ‖hLp‖ ≤ ‖hLp - f‖ + ‖f‖ := by simpa using norm_add_le (hLp - f) f
    linarith
  let K : Set G := tsupport h
  have hKK_comp : IsCompact (K * K⁻¹) := h.hasCompactSupport.mul h.hasCompactSupport.inv
  have huniv_sub : (Set.univ : Set G) ⊆ K * K⁻¹ := fun g _ ↦ by
    by_contra hg_not
    have hzero_inner : ⟪μ.leftRegular ℂ ℂ 2 g hLp, hLp⟫_ℂ = 0 := by
      rw [L2.inner_def]
      have h1 := μ.coeFn_leftRegular (𝕜 := ℂ) (E := ℂ) (p := 2) g hLp
      have hcoe : (hLp : G → ℂ) =ᵐ[μ] (h : G → ℂ) := CompactlySupportedContinuousMap.coeFn_toLp ℂ h
      have h2 := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp hcoe
      have hae : (fun x : G ↦ ⟪(μ.leftRegular ℂ ℂ 2 g hLp : G → ℂ) x, (hLp : G → ℂ) x⟫_ℂ) =ᵐ[μ]
          fun _ : G ↦ (0 : ℂ) := by
        filter_upwards [h1, h2, hcoe] with x hx1 hx2 hx3
        change (hLp : G → ℂ) (g⁻¹ * x) = h (g⁻¹ * x) at hx2
        rw [hx1, hx2, hx3]
        by_cases hxK : x ∈ K
        · have hgx : g⁻¹ * x ∉ K := fun hmem ↦ hg_not
            (Set.mem_mul.mpr ⟨x, hxK, (g⁻¹ * x)⁻¹, Set.mem_inv.mpr (by simpa using hmem), by group⟩)
          rw [image_eq_zero_of_notMem_tsupport hgx, inner_zero_left]
        · rw [image_eq_zero_of_notMem_tsupport hxK, inner_zero_right]
      rw [integral_congr_ae hae, integral_zero]
    have hnorm_lhs : ‖⟪μ.leftRegular ℂ ℂ 2 g f, f⟫_ℂ - ⟪μ.leftRegular ℂ ℂ 2 g hLp, hLp⟫_ℂ‖ =
        ‖f‖ ^ 2 := by
      rw [hf_inv g, hzero_inner, sub_zero, inner_self_eq_norm_sq_to_K]; simp [Complex.norm_real]
    have hbound : ‖f‖ ^ 2 ≤ ‖f - hLp‖ * ‖f‖ + ‖hLp‖ * ‖f - hLp‖ := by
      rw [← hnorm_lhs, show ⟪μ.leftRegular ℂ ℂ 2 g f, f⟫_ℂ - ⟪μ.leftRegular ℂ ℂ 2 g hLp, hLp⟫_ℂ =
          ⟪μ.leftRegular ℂ ℂ 2 g (f - hLp), f⟫_ℂ + ⟪μ.leftRegular ℂ ℂ 2 g hLp, f - hLp⟫_ℂ by
        rw [map_sub, inner_sub_left, inner_sub_right]; ring]
      calc ‖⟪μ.leftRegular ℂ ℂ 2 g (f - hLp), f⟫_ℂ + ⟪μ.leftRegular ℂ ℂ 2 g hLp, f - hLp⟫_ℂ‖
          ≤ ‖⟪μ.leftRegular ℂ ℂ 2 g (f - hLp), f⟫_ℂ‖ +
              ‖⟪μ.leftRegular ℂ ℂ 2 g hLp, f - hLp⟫_ℂ‖ := norm_add_le _ _
        _ ≤ ‖μ.leftRegular ℂ ℂ 2 g (f - hLp)‖ * ‖f‖ +
              ‖μ.leftRegular ℂ ℂ 2 g hLp‖ * ‖f - hLp‖ :=
            add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
        _ = ‖f - hLp‖ * ‖f‖ + ‖hLp‖ * ‖f - hLp‖ := by
            rw [(isUnitary_leftRegular μ).norm_map, (isUnitary_leftRegular μ).norm_map]
    have hfh : ‖f - hLp‖ < ‖f‖ / 4 := by rwa [norm_sub_rev]
    nlinarith [norm_nonneg hLp, norm_nonneg (f - hLp)]
  exact ⟨hKK_comp.of_isClosed_subset isClosed_univ huniv_sub⟩

/-- Corollary of the compactness dichotomy: if $1_G \prec \lambda_G$ and $G$ has Kazhdan's
property `(T)`, then $G$ is compact. -/
theorem compactSpace_of_trivialWeaklyInRegular_of_hasTopologicalPropertyT {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop]
    (hw : WeaklyContained (ContRepresentation.trivial ℂ G ℂ) (μ.leftRegular ℂ ℂ 2))
    (hT : HasTopologicalPropertyT G) :
    CompactSpace G :=
  compactSpace_of_hasReiterP2_of_hasTopologicalPropertyT μ
    ((hulanickiReiter_trivialWeaklyInRegular_iff μ).1.mpr
      ((hulanickiReiter_trivialWeaklyInRegular_iff μ).2.1.mpr hw)) hT

end CompactAndDichotomy

/-! ### Permanence properties -/

section Permanence

private lemma dist_fixedSubspace_le_of_isCompactKazhdanPair {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {Q : Set G} {ε : ℝ}
    (hK : IsCompactKazhdanPair G Q ε)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (hc : IsStronglyContinuousRep π)
    (W : Submodule ℂ H) [W.HasOrthogonalProjection]
    (hW_eq : ∀ v : H, v ∈ W ↔ ∀ g : G, π g v = v) {ξ : H} {δ : ℝ} (hδ : 0 < δ)
    (hξ_lt : ∀ g ∈ Q, ‖π g ξ - ξ‖ < δ) :
    ‖ξ - W.starProjection ξ‖ ≤ δ / ε := by
  let p : H := W.starProjection ξ
  have hp_mem : p ∈ W := W.starProjection_apply_mem ξ
  let η : H := ξ - p
  have hη_orth : η ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal ξ
  have : CompleteSpace Wᗮ := W.isClosed_orthogonal.completeSpace_coe
  have hWperp_inv : ∀ g : G, ∀ v ∈ Wᗮ, π g v ∈ Wᗮ := fun g v hv u hu ↦ by
    rw [hπ.inner_map_right, (hW_eq u).mp hu g⁻¹]; exact hv u hu
  let π_orth := ContRepresentation.subrepresentation π Wᗮ hWperp_inv
  have hno_inv : ¬ HasNonzeroInvariantVec π_orth := by
    rintro ⟨v, hv_ne, hv_inv⟩
    have hv_W : (v : H) ∈ W := (hW_eq (v : H)).mpr fun g ↦ by
      have hg := congrArg Subtype.val (hv_inv g)
      rwa [ContRepresentation.coe_subrepresentation_apply] at hg
    exact hv_ne (Subtype.ext (inner_self_eq_zero.mp (v.2 (v : H) hv_W)))
  by_contra hgt; push Not at hgt
  have hη_pos : 0 < ‖η‖ := lt_trans (div_pos hδ hK.2.1) hgt
  let η' : Wᗮ := ((‖η‖⁻¹ : ℝ) : ℂ) • ⟨η, hη_orth⟩
  have hη'_norm : ‖η'‖ = 1 := by
    simp only [η', norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hη_pos.le)]
    exact inv_mul_cancel₀ hη_pos.ne'
  have haiv : IsAlmostInvariantVec π_orth Q ε η' :=
    (isAlmostInvariantVec_iff _ Q ε _).mpr ⟨hη'_norm, fun g hg ↦ by
      have hact : π g η - η = π g ξ - ξ := by
        dsimp only [η]; rw [map_sub, (hW_eq p).mp hp_mem g]; abel
      have hnorm_eq : ‖π_orth g η' - η'‖ = ‖η‖⁻¹ * ‖π g ξ - ξ‖ := by
        change ‖((π_orth g η' - η' : Wᗮ) : H)‖ = _
        rw [Submodule.coe_sub, ContRepresentation.coe_subrepresentation_apply]
        change ‖π g (((‖η‖⁻¹ : ℝ) : ℂ) • η) - ((‖η‖⁻¹ : ℝ) : ℂ) • η‖ = _
        rw [map_smul, ← smul_sub, hact, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hη_pos.le)]
      rw [hnorm_eq]
      calc ‖η‖⁻¹ * ‖π g ξ - ξ‖ < ‖η‖⁻¹ * δ :=
            mul_lt_mul_of_pos_left (hξ_lt g hg) (inv_pos.mpr hη_pos)
        _ < ε := by
            rw [inv_mul_lt_iff₀ hη_pos]
            have h := (div_lt_iff₀ hK.2.1).mp hgt
            linarith⟩
  exact hno_inv (hK.hasNonzeroInvariantVec_of_any_univ
    (hπ.subrepresentation hWperp_inv)
    (isStronglyContinuousRep_subrepresentation hc Wᗮ hWperp_inv) ⟨η', haiv⟩)

/-- Continuous surjective group homomorphisms preserve Kazhdan's property `(T)`. -/
theorem hasTopologicalPropertyT_of_surjective_continuousMonoidHom {G₁ : Type u} {G₂ : Type v}
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [Group G₂] [TopologicalSpace G₂]
    (φ : G₁ →* G₂) (hφ_cont : Continuous φ) (hφ_surj : Function.Surjective φ)
    (hT : HasTopologicalPropertyT G₁) :
    HasTopologicalPropertyT G₂ := by
  obtain ⟨Q₁, ε, hKaz₁⟩ := hT
  refine ⟨φ '' Q₁, ε, hKaz₁.1.image hφ_cont, hKaz₁.2.1,
    fun {H} _ _ _ π₂ hπ₂ hc₂ ⟨ξ, hξ⟩ ↦ ?_⟩
  obtain ⟨hξ_norm, hξ_lt⟩ := (isAlmostInvariantVec_iff π₂ _ ε ξ).mp hξ
  let π₁ : ContRepresentation ℂ G₁ H := π₂.restrict φ
  have hπ₁ : π₁.IsUnitary :=
    (ContRepresentation.isUnitary_iff_norm_map π₁).mpr fun g v ↦ hπ₂.norm_map (φ g) v
  obtain ⟨w, hw_ne, hw_inv⟩ := hKaz₁.hasNonzeroInvariantVec_of_any_univ hπ₁
    (isStronglyContinuousRep_restrict φ hφ_cont hc₂)
    ⟨ξ, (isAlmostInvariantVec_iff π₁ Q₁ ε ξ).mpr ⟨hξ_norm, fun g hg ↦ hξ_lt (φ g) ⟨g, hg, rfl⟩⟩⟩
  refine ⟨w, hw_ne, fun g₂ ↦ ?_⟩
  obtain ⟨g₁, rfl⟩ := hφ_surj g₂
  exact hw_inv g₁

/-- Quotients of topological groups with Kazhdan's property `(T)` have property `(T)`. -/
theorem hasTopologicalPropertyT_quotient {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] (hT : HasTopologicalPropertyT G) :
    HasTopologicalPropertyT (G ⧸ N) :=
  hasTopologicalPropertyT_of_surjective_continuousMonoidHom (QuotientGroup.mk' N)
    continuous_quot_mk (QuotientGroup.mk'_surjective N) hT

/-- Direct products of topological groups with Kazhdan's property `(T)` have property `(T)`. -/
theorem hasTopologicalPropertyT_prod {G₁ : Type u} {G₂ : Type v}
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    (hT₁ : HasTopologicalPropertyT G₁) (hT₂ : HasTopologicalPropertyT G₂) :
    HasTopologicalPropertyT (G₁ × G₂) := by
  obtain ⟨Q₁, ε₁, hKaz₁⟩ := hT₁
  obtain ⟨Q₂, ε₂, hKaz₂⟩ := hT₂
  let Q : Set (G₁ × G₂) := (Q₁ ×ˢ {(1 : G₂)}) ∪ ({(1 : G₁)} ×ˢ Q₂)
  let δ : ℝ := min (ε₁ / 2) (min (ε₂ / 8) (ε₁ * ε₂ / 16))
  have hδ : 0 < δ := lt_min (half_pos hKaz₁.2.1)
    (lt_min (by linarith [hKaz₂.2.1]) (div_pos (mul_pos hKaz₁.2.1 hKaz₂.2.1) (by norm_num)))
  refine ⟨Q, δ, (hKaz₁.1.prod isCompact_singleton).union (isCompact_singleton.prod hKaz₂.1), hδ,
    fun {H} _ _ _ π hπ hc ⟨ξ, hξ⟩ ↦ ?_⟩
  obtain ⟨hξ_norm, hξ_lt⟩ := (isAlmostInvariantVec_iff π Q δ ξ).mp hξ
  let π₁ : ContRepresentation ℂ G₁ H := π.restrict (MonoidHom.inl G₁ G₂)
  let π₂ : ContRepresentation ℂ G₂ H := π.restrict (MonoidHom.inr G₁ G₂)
  have hπ₁ : π₁.IsUnitary :=
    (ContRepresentation.isUnitary_iff_norm_map π₁).mpr fun g₁ v ↦ hπ.norm_map (g₁, 1) v
  have hπ₂ : π₂.IsUnitary :=
    (ContRepresentation.isUnitary_iff_norm_map π₂).mpr fun g₂ v ↦ hπ.norm_map (1, g₂) v
  have hc₁ : IsStronglyContinuousRep π₁ :=
    isStronglyContinuousRep_restrict _ (continuous_id.prodMk continuous_const) hc
  have hc₂ : IsStronglyContinuousRep π₂ :=
    isStronglyContinuousRep_restrict _ (continuous_const.prodMk continuous_id) hc
  let W : Submodule ℂ H := π₁.invariants
  have hW_closed : IsClosed (W : Set H) := by
    rw [show (W : Set H) = ⋂ g₁ : G₁, {v : H | π₁ g₁ v = v} by
      ext v; simp [W, ContRepresentation.mem_invariants]]
    exact isClosed_iInter fun g₁ ↦ isClosed_eq (π₁ g₁).continuous continuous_id
  have : CompleteSpace W := hW_closed.completeSpace_coe
  have hW_inv₂ : ∀ g₂ : G₂, ∀ v ∈ W, π₂ g₂ v ∈ W := fun g₂ v hv ↦ by
    rw [ContRepresentation.mem_invariants]
    intro g₁
    change π (g₁, 1) (π (1, g₂) v) = π (1, g₂) v
    rw [show π (g₁, 1) (π (1, g₂) v) = π ((g₁, 1) * (1, g₂)) v by rw [map_mul]; rfl,
      show (g₁, (1 : G₂)) * ((1 : G₁), g₂) = ((1 : G₁), g₂) * (g₁, (1 : G₂)) by simp,
      show π (((1 : G₁), g₂) * (g₁, 1)) v = π (1, g₂) (π (g₁, 1) v) by rw [map_mul]; rfl]
    exact congrArg (π (1, g₂)) ((ContRepresentation.mem_invariants (π := π₁) v).mp hv g₁)
  let σ₂ : ContRepresentation ℂ G₂ W := ContRepresentation.subrepresentation π₂ W hW_inv₂
  have hdist : ‖ξ - W.starProjection ξ‖ ≤ δ / ε₁ :=
    dist_fixedSubspace_le_of_isCompactKazhdanPair hKaz₁ hπ₁ hc₁ W
      (fun v ↦ ContRepresentation.mem_invariants (π := π₁) v) hδ
      fun g₁ hg₁ ↦ hξ_lt (g₁, 1) (Set.mem_union_left _ ⟨hg₁, Set.mem_singleton 1⟩)
  let p : W := ⟨W.starProjection ξ, W.starProjection_apply_mem ξ⟩
  have hδ_le1 : δ ≤ ε₁ / 2 := min_le_left _ _
  have hδ_le2 : δ ≤ ε₂ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le3 : δ ≤ ε₁ * ε₂ / 16 := (min_le_right _ _).trans (min_le_right _ _)
  have hdiv_le_half : δ / ε₁ ≤ 1 / 2 := (div_le_iff₀ hKaz₁.2.1).mpr (by linarith)
  have hp_ge : (1 : ℝ) / 2 ≤ ‖p‖ := by
    have htri : ‖ξ‖ ≤ ‖ξ - (p : H)‖ + ‖(p : H)‖ := by simpa using norm_add_le (ξ - (p : H)) (p : H)
    change (1 : ℝ) / 2 ≤ ‖(p : H)‖; linarith
  have hp_pos : 0 < ‖p‖ := by linarith
  let w : W := ((‖p‖⁻¹ : ℝ) : ℂ) • p
  have hw_norm : ‖w‖ = 1 := by
    simp only [w, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le),
      inv_mul_cancel₀ hp_pos.ne']
  have haiv₂ : IsAlmostInvariantVec σ₂ Q₂ ε₂ w :=
    (isAlmostInvariantVec_iff σ₂ Q₂ ε₂ w).mpr ⟨hw_norm, fun g₂ hg₂ ↦ by
      have hstep : ‖π₂ g₂ (p : H) - (p : H)‖ ≤ 2 * (δ / ε₁) + δ := by
        rw [show π₂ g₂ (p : H) - (p : H) =
            π₂ g₂ ((p : H) - ξ) + (π₂ g₂ ξ - ξ) + (ξ - (p : H)) by rw [map_sub]; abel]
        have h1 : ‖π₂ g₂ ((p : H) - ξ)‖ = ‖ξ - (p : H)‖ := by rw [hπ₂.norm_map, norm_sub_rev]
        have h2 : ‖π₂ g₂ ξ - ξ‖ < δ :=
          hξ_lt (1, g₂) (Set.mem_union_right _ ⟨Set.mem_singleton 1, hg₂⟩)
        linarith [norm_add_le (π₂ g₂ ((p : H) - ξ) + (π₂ g₂ ξ - ξ)) (ξ - (p : H)),
          norm_add_le (π₂ g₂ ((p : H) - ξ)) (π₂ g₂ ξ - ξ)]
      have hnorm_w : ‖σ₂ g₂ w - w‖ = ‖p‖⁻¹ * ‖π₂ g₂ (p : H) - (p : H)‖ := by
        change ‖((σ₂ g₂ w - w : W) : H)‖ = _
        rw [Submodule.coe_sub, ContRepresentation.coe_subrepresentation_apply]
        change ‖π₂ g₂ (((‖p‖⁻¹ : ℝ) : ℂ) • (p : H)) - ((‖p‖⁻¹ : ℝ) : ℂ) • (p : H)‖ = _
        rw [map_smul, ← smul_sub, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le)]
      rw [hnorm_w]
      have hinv_le : ‖p‖⁻¹ ≤ 2 := (inv_le_comm₀ hp_pos (by norm_num)).mpr (by linarith)
      have hdiv_eps2 : δ / ε₁ ≤ ε₂ / 16 := (div_le_iff₀ hKaz₁.2.1).mpr (by linarith)
      calc ‖p‖⁻¹ * ‖π₂ g₂ (p : H) - (p : H)‖
          ≤ 2 * (2 * (δ / ε₁) + δ) := mul_le_mul hinv_le hstep (norm_nonneg _) (by norm_num)
        _ < ε₂ := by linarith [hKaz₂.2.1]⟩
  obtain ⟨v, hv_ne, hv_inv₂⟩ := hKaz₂.hasNonzeroInvariantVec_of_any_univ
    (hπ₂.subrepresentation hW_inv₂)
    (isStronglyContinuousRep_subrepresentation hc₂ W hW_inv₂) ⟨w, haiv₂⟩
  refine ⟨(v : H), fun h0 ↦ hv_ne (Subtype.ext h0), fun g ↦ ?_⟩
  rw [show g = (g.1, (1 : G₂)) * ((1 : G₁), g.2) by ext <;> simp, map_mul]
  change π (g.1, 1) (π (1, g.2) (v : H)) = (v : H)
  have hv2 : π (1, g.2) (v : H) = (v : H) := by
    have hg := congrArg Subtype.val (hv_inv₂ g.2)
    rwa [ContRepresentation.coe_subrepresentation_apply] at hg
  rw [hv2]; exact (ContRepresentation.mem_invariants (π := π₁) (v : H)).mp v.2 g.1

/-- Passage of Kazhdan's property `(T)` from a finite-index subgroup to the ambient topological
group. -/
theorem hasTopologicalPropertyT_of_finiteIndex {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) [H.FiniteIndex]
    (hT : HasTopologicalPropertyT H) :
    HasTopologicalPropertyT G := by
  classical
  obtain ⟨Q_H, ε_H, hKaz_H⟩ := hT
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let instFin : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let rep : G ⧸ H → G := fun q ↦ Quotient.out q
  let Q : Set G := (Subtype.val '' Q_H) ∪ Set.range rep
  let δ : ℝ := min (1 / 4) (ε_H / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith [hKaz_H.2.1])
  refine ⟨Q, δ, (hKaz_H.1.image continuous_subtype_val).union (Set.finite_range rep).isCompact, hδ,
    fun {K} _ _ _ π hπ hc ⟨ξ, hξ⟩ ↦ ?_⟩
  obtain ⟨hξ_norm, hξ_lt⟩ := (isAlmostInvariantVec_iff π Q δ ξ).mp hξ
  let πH : ContRepresentation ℂ H K := π.restrict H.subtype
  have hπH : πH.IsUnitary :=
    (ContRepresentation.isUnitary_iff_norm_map πH).mpr fun h v ↦ hπ.norm_map (h : G) v
  have hcH : IsStronglyContinuousRep πH :=
    isStronglyContinuousRep_restrict H.subtype continuous_subtype_val hc
  let W : Submodule ℂ K := πH.invariants
  have hW_closed : IsClosed (W : Set K) := by
    rw [show (W : Set K) = ⋂ h : H, {v : K | πH h v = v} by
      ext v; simp [W, ContRepresentation.mem_invariants]]
    exact isClosed_iInter fun h ↦ isClosed_eq (πH h).continuous continuous_id
  have : CompleteSpace W := hW_closed.completeSpace_coe
  have hdist : ‖ξ - W.starProjection ξ‖ ≤ δ / ε_H :=
    dist_fixedSubspace_le_of_isCompactKazhdanPair hKaz_H hπH hcH W
      (fun v ↦ ContRepresentation.mem_invariants (π := πH) v) hδ
      fun h hh ↦ hξ_lt (h : G) (Set.mem_union_left _ ⟨h, hh, rfl⟩)
  let p : W := ⟨W.starProjection ξ, W.starProjection_apply_mem ξ⟩
  let n : ℕ := Fintype.card (G ⧸ H)
  have hn_pos : 0 < (n : ℝ) := by
    have : Nonempty (G ⧸ H) := ⟨QuotientGroup.mk 1⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  let w : K := ((n : ℝ)⁻¹ : ℂ) • ∑ q : G ⧸ H, π (rep q) (p : K)
  have hw_inv : ∀ g : G, π g w = w := fun g ↦ by
    dsimp only [w]; rw [map_smul, map_sum]; congr 1
    have hterm : ∀ q : G ⧸ H, π g (π (rep q) (p : K)) = π (rep (g • q)) (p : K) := fun q ↦ by
      have hq_eq : (QuotientGroup.mk (g * rep q) : G ⧸ H) = QuotientGroup.mk (rep (g • q)) := by
        change g • (QuotientGroup.mk (Quotient.out q) : G ⧸ H) =
          QuotientGroup.mk (Quotient.out (g • q))
        rw [QuotientGroup.out_eq', QuotientGroup.out_eq']
      have hmem : (rep (g • q))⁻¹ * (g * rep q) ∈ H := QuotientGroup.eq.mp hq_eq.symm
      rw [show π g (π (rep q) (p : K)) = π (g * rep q) (p : K) by rw [map_mul]; rfl,
        show g * rep q = rep (g • q) * ((rep (g • q))⁻¹ * (g * rep q)) by group, map_mul]
      change π (rep (g • q)) (πH ⟨_, hmem⟩ (p : K)) = π (rep (g • q)) (p : K)
      rw [(ContRepresentation.mem_invariants (π := πH) (p : K)).mp p.2 ⟨_, hmem⟩]
    simp_rw [hterm]
    exact Fintype.sum_equiv (MulAction.toPerm g) _ _ fun _ ↦ rfl
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have hsub : w - ξ = ((n : ℝ)⁻¹ : ℂ) • ∑ q : G ⧸ H, (π (rep q) (p : K) - ξ) := by
      dsimp only [w]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℂ n ξ, smul_sub, smul_smul, ← Complex.ofReal_natCast,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hn_pos.ne',
        Complex.ofReal_one, one_smul]
    have hdist_w : ‖w - ξ‖ ≤ δ / ε_H + δ := by
      rw [hsub, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn_pos.le]
      have hsum_le : ‖∑ q : G ⧸ H, (π (rep q) (p : K) - ξ)‖ ≤ (n : ℝ) * (δ / ε_H + δ) := by
        calc ‖∑ q : G ⧸ H, (π (rep q) (p : K) - ξ)‖
            ≤ ∑ q : G ⧸ H, ‖π (rep q) (p : K) - ξ‖ := norm_sum_le _ _
          _ ≤ ∑ _q : G ⧸ H, (δ / ε_H + δ) := Finset.sum_le_sum fun q _ ↦ by
              rw [show π (rep q) (p : K) - ξ =
                π (rep q) ((p : K) - ξ) + (π (rep q) ξ - ξ) by rw [map_sub]; abel]
              have h1 : ‖π (rep q) ((p : K) - ξ)‖ = ‖ξ - (p : K)‖ := by
                rw [hπ.norm_map, norm_sub_rev]
              have h2 : ‖π (rep q) ξ - ξ‖ < δ := hξ_lt (rep q) (Set.mem_union_right _ ⟨q, rfl⟩)
              linarith [norm_add_le (π (rep q) ((p : K) - ξ)) (π (rep q) ξ - ξ)]
          _ = (n : ℝ) * (δ / ε_H + δ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      calc (n : ℝ)⁻¹ * ‖∑ q : G ⧸ H, (π (rep q) (p : K) - ξ)‖
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (δ / ε_H + δ)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
        _ = δ / ε_H + δ := inv_mul_cancel_left₀ hn_pos.ne' _
    have hδ_le1 : δ ≤ 1 / 4 := min_le_left _ _
    have hδ_le2 : δ / ε_H ≤ 1 / 4 :=
      (div_le_iff₀ hKaz_H.2.1).mpr (by linarith [min_le_right (1 / 4) (ε_H / 4)])
    rw [h0, zero_sub, norm_neg, hξ_norm] at hdist_w
    linarith
  exact ⟨w, hw_ne, hw_inv⟩

end Permanence

/-! ### Concrete non-vacuity and negative sharpness witnesses -/

section Witnesses

private theorem kazhdan_zmodTwo_witness :
    let G := Multiplicative (ZMod 2)
    let _ : TopologicalSpace G := ⊥
    let _ : DiscreteTopology G := ⟨rfl⟩
    let _ : IsTopologicalGroup G :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    HasTopologicalPropertyT G ∧
      IsOpen ({UnitaryDual.trivial G} : Set (UnitaryDual G)) := by
  intro G mTop instDisc instTopGrp
  have instComp : CompactSpace G := inferInstance
  have instT2 : T2Space G := inferInstance
  have hT : HasTopologicalPropertyT G := hasTopologicalPropertyT_of_compactSpace
  exact ⟨hT, kazhdanPropertyT_iff_trivialFellIsolated.mp hT⟩

example :
    let G := Multiplicative (ZMod 2)
    let _ : TopologicalSpace G := ⊥
    let _ : DiscreteTopology G := ⟨rfl⟩
    let _ : IsTopologicalGroup G :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    HasTopologicalPropertyT G ∧
      IsOpen ({UnitaryDual.trivial G} : Set (UnitaryDual G)) :=
  kazhdan_zmodTwo_witness

private theorem not_hasTopologicalPropertyT_int_witness :
    let G := Multiplicative ℤ
    let _ : TopologicalSpace G := ⊥
    let _ : DiscreteTopology G := ⟨rfl⟩
    let _ : IsTopologicalGroup G :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    ¬ HasTopologicalPropertyT G ∧
      ¬ IsOpen ({UnitaryDual.trivial G} : Set (UnitaryDual G)) := by
  intro G mTop instDisc instTopGrp
  have instLC : LocallyCompactSpace G := inferInstance
  have instT2 : T2Space G := inferInstance
  have hnotT : ¬ HasTopologicalPropertyT G := by
    rintro ⟨Q, ε, hQ, hε, hKaz⟩
    have hQ_fin : Q.Finite := isCompact_iff_finite.mp hQ
    let f : G → ℝ → ℂ := fun g t ↦
      Complex.exp (((((Multiplicative.toAdd g : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I)
    have hf_nhds : {t : ℝ | ∀ g ∈ hQ_fin.toFinset, ‖f g t - 1‖ < ε} ∈ 𝓝 (0 : ℝ) := by
      have heq : {t : ℝ | ∀ g ∈ hQ_fin.toFinset, ‖f g t - 1‖ < ε} =
          ⋂ g ∈ hQ_fin.toFinset, {t : ℝ | ‖f g t - 1‖ < ε} := by ext t; simp
      rw [heq, Filter.biInter_finset_mem]
      intro g _
      have hcont_g : Continuous fun t : ℝ ↦ ‖f g t - 1‖ :=
        ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
            continuous_const)).sub continuous_const).norm
      exact (isOpen_Iio.preimage hcont_g).mem_nhds (by simp [f, hε])
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hf_nhds
    let t : ℝ := min (δ / 2) (Real.pi / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ) (half_pos Real.pi_pos)
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      linarith [min_le_left (δ / 2) (Real.pi / 2)]
    let χ : G → ℂ := fun g ↦ f g t
    have hχ_one : χ 1 = 1 := by
      change Complex.exp (((((0 : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I) = 1
      simp
    have hχ_mul : ∀ g h : G, χ (g * h) = χ g * χ h := fun g h ↦ by
      dsimp only [χ, f]; rw [← Complex.exp_add]; congr 1
      change (((((Multiplicative.toAdd g + Multiplicative.toAdd h : ℤ) : ℝ) * t : ℝ) : ℂ) *
        Complex.I) = _
      push_cast; ring
    let ρ : ContRepresentation ℂ G ℂ := ContRepresentation.ofMonoidHom
      { toFun := fun g ↦ χ g • ContinuousLinearMap.id ℂ ℂ
        map_one' := by ext; change χ 1 * 1 = 1; rw [hχ_one, mul_one]
        map_mul' := fun g h ↦ by
          ext; change χ (g * h) * 1 = χ g * (χ h * 1); rw [hχ_mul]; ring }
    have hρ_unit : ρ.IsUnitary := (ContRepresentation.isUnitary_iff_norm_map ρ).mpr fun g z ↦ by
      change ‖χ g • z‖ = ‖z‖; rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hρ_cont : IsStronglyContinuousRep ρ :=
      (isStronglyContinuousRep_iff ρ).mpr fun _ ↦ continuous_of_discreteTopology
    have h1_aiv : IsAlmostInvariantVec ρ Q ε (1 : ℂ) :=
      (isAlmostInvariantVec_iff ρ Q ε (1 : ℂ)).mpr ⟨norm_one, fun g hg ↦ by
        change ‖χ g * 1 - 1‖ < ε; rw [mul_one]
        exact hball ht_ball g (hQ_fin.mem_toFinset.mpr hg)⟩
    obtain ⟨z, hz_ne, hz_inv⟩ := hKaz ρ hρ_unit hρ_cont ⟨1, h1_aiv⟩
    have hχ_gen : χ (Multiplicative.ofAdd (1 : ℤ)) = 1 := by
      have h := hz_inv (Multiplicative.ofAdd (1 : ℤ))
      change χ (Multiplicative.ofAdd (1 : ℤ)) * z = z at h
      exact mul_right_cancel₀ hz_ne (by simpa using h)
    have hre : Real.cos t = 1 := by
      have h := congrArg Complex.re hχ_gen
      simpa only [χ, f, toAdd_ofAdd, Int.cast_one, one_mul, Complex.exp_mul_I, Complex.add_re,
        Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
        Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.one_re] using h
    have hle_pi : t ≤ Real.pi :=
      (min_le_right (δ / 2) (Real.pi / 2)).trans (by linarith [Real.pi_pos])
    have hcos_lt : Real.cos t < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht_pos.le, hle_pi⟩ ht_pos
    rw [Real.cos_zero, hre] at hcos_lt
    exact lt_irrefl _ hcos_lt
  exact ⟨hnotT, fun hopen ↦ hnotT (kazhdanPropertyT_iff_trivialFellIsolated.mpr hopen)⟩

example :
    let G := Multiplicative ℤ
    let _ : TopologicalSpace G := ⊥
    let _ : DiscreteTopology G := ⟨rfl⟩
    let _ : IsTopologicalGroup G :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    ¬ HasTopologicalPropertyT G ∧
      ¬ IsOpen ({UnitaryDual.trivial G} : Set (UnitaryDual G)) :=
  not_hasTopologicalPropertyT_int_witness

end Witnesses

end PaperLib.Topology.TopologicalGroup
