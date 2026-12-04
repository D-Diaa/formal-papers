module

public import PaperLib.Combinatorics.SimpleGraph.SymmetricRepresentability.Automorphism
public import PaperLib.Combinatorics.SimpleGraph.SymmetricRepresentability.InvariantTransversal
public import Mathlib.Algebra.BigOperators.Finprod

import Mathlib.Data.ENat.BigOperators
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Vertex Representability, Symmetric Representability, and Vertex-Expensive Multigraphs

Given a host multigraph `Γ : Graph α β` and a pattern multigraph `K : Graph α' β'`, this module
studies the minimum vertex-deletion cost of destroying all subgraphs of `Γ` isomorphic to `K`,
comparing unrestricted hitting sets (`PaperLib.Graph.vertexRep Γ K`) against
`(PaperLib.Graph.Aut Γ)`-invariant hitting sets (`PaperLib.Graph.symVertexRep Γ K`):

1. **Subgraph vertex families, hitting sets, and representability invariants**: the
   `(PaperLib.Graph.Aut Γ)`-invariant family `PaperLib.Graph.isoSubgraphVertexFamily Γ K` of
   vertex sets of copies of `K` in `Γ`, `K`-hitting and symmetric `K`-hitting vertex sets
   (`PaperLib.Graph.IsVertexRepSet`, `PaperLib.Graph.IsSymVertexRepSet`), the `ℕ∞`-valued
   invariants `PaperLib.Graph.vertexRep` and `PaperLib.Graph.symVertexRep`, minimal hitting sets
   (`PaperLib.Graph.IsMinVertexRepSet`, `PaperLib.Graph.IsMinSymVertexRepSet`), attainment of
   finite minima, zero and positivity criteria, isomorphism invariance, evaluation on
   vertex-transitive host multigraphs, invariance under deleting `K`-free
   `(PaperLib.Graph.Aut Γ)`-invariant vertex sets, and vertex-expensive multigraphs
   (`PaperLib.Graph.IsVertexExpensiveIn`, `PaperLib.Graph.IsVertexExpensive`).
2. **Klyachko–Luneva graph representability bound and complete-graph attainment**: specializing the
   orbit-density threshold `PaperLib.MulAction.invariantHittingSet (PaperLib.Graph.Aut Γ)
   V(K).ncard X` to `PaperLib.Graph.isoSubgraphVertexFamily Γ K` yields
   `PaperLib.Graph.symVertexRep Γ K ≤ PaperLib.Graph.vertexRep Γ K * V(K).encard` whenever `V(K)`
   is finite and either `V(K).Nonempty` or `PaperLib.Graph.vertexRep Γ K ≠ ⊤`, together with
   sharpness on complete simple graphs `SimpleGraph.completeGraph W`.
3. **Disjoint unions, connected-component additivity, and vertex-expensiveness of connected finite
   simple graphs**: indexed disjoint unions `PaperLib.Graph.sigma Γ`, canonical decomposition of any
   multigraph into the disjoint union of its connected components
   (`PaperLib.Graph.sigmaConnectedComponentIso`), isomorphism-independence of transported invariant
   vertex sets, additivity of `PaperLib.Graph.vertexRep` and `PaperLib.Graph.symVertexRep` across
   finite disjoint unions and connected components for connected `K`, vertex-expensiveness of every
   connected finite simple graph, and failure of vertex-expensiveness for the disconnected
   $2$-vertex edgeless graph.

## Main definitions

* `PaperLib.Graph.isoSubgraphVertexFamily`, `PaperLib.Graph.IsVertexRepSet`,
  `PaperLib.Graph.IsSymVertexRepSet`: vertex sets of subgraphs isomorphic to `K` and ordinary
  versus `(PaperLib.Graph.Aut Γ)`-invariant `K`-hitting vertex sets.
* `PaperLib.Graph.vertexRep`, `PaperLib.Graph.symVertexRep`, `PaperLib.Graph.IsMinVertexRepSet`,
  `PaperLib.Graph.IsMinSymVertexRepSet`: vertex representability, symmetric vertex
  representability, and minimal hitting sets.
* `PaperLib.Graph.IsVertexExpensiveIn`, `PaperLib.Graph.IsVertexExpensive`: vertex-expensive
  multigraphs relative to a class and in the class of all multigraphs.
* `PaperLib.Graph.sigma`, `PaperLib.Graph.sigmaVertexEquiv`, `PaperLib.Graph.sigmaEdgeEquiv`,
  `PaperLib.Graph.Iso.sigmaCongrRight`, `PaperLib.Graph.sigmaConnectedComponentIso`: indexed
  disjoint unions of multigraphs and canonical connected-component decomposition.

## Main results

* `PaperLib.Graph.isInvariantSet_isoSubgraphVertexFamily`,
  `PaperLib.Graph.exists_isMinVertexRepSet_of_ne_top`,
  `PaperLib.Graph.exists_isMinSymVertexRepSet_of_ne_top`: automorphism-invariance of subgraph
  vertex families and attainment of finite minima.
* `PaperLib.Graph.Iso.vertexRep_eq`, `PaperLib.Graph.Iso.symVertexRep_eq`,
  `PaperLib.Graph.Iso.vertexRep_congr_right`, `PaperLib.Graph.Iso.symVertexRep_congr_right`,
  `PaperLib.Graph.IsVertexTransitive.symVertexRep_eq_encard`,
  `PaperLib.Graph.vertexRep_deleteVerts_eq_of_forall_disjoint`,
  `PaperLib.Graph.symVertexRep_le_symVertexRep_deleteVerts`: isomorphism invariance,
  vertex-transitive formula, and invariant vertex-deletion inequalities.
* `PaperLib.Graph.isSymVertexRepSet_invariantHittingSet`,
  `PaperLib.Graph.exists_isSymVertexRepSet_ncard_le`,
  `PaperLib.Graph.symVertexRep_le_vertexRep_mul_encard`,
  `PaperLib.Graph.symVertexRep_le_vertexRep_mul_encard_of_ne_top`,
  `PaperLib.Graph.isMinSymVertexRepSet_invariantHittingSet_of_eq`,
  `PaperLib.Graph.vertexRep_ofSimpleGraph_completeGraph`,
  `PaperLib.Graph.symVertexRep_ofSimpleGraph_completeGraph`: the Klyachko–Luneva graph bound,
  threshold attainment under equality, and sharpness on complete simple graphs.
* `PaperLib.Graph.Iso.image_vertexEquiv_eq_of_isInvariantSet`,
  `PaperLib.Graph.Iso.isInvariantSet_image_vertexEquiv`, `PaperLib.Graph.vertexRep_sigma`,
  `PaperLib.Graph.symVertexRep_sigma`, `PaperLib.Graph.ncard_minSymVertexRepSet_sigma_eq_sum`,
  `PaperLib.Graph.vertexRep_eq_sum_connectedComponent`,
  `PaperLib.Graph.symVertexRep_eq_sum_connectedComponent`,
  `PaperLib.Graph.isVertexExpensive_ofSimpleGraph_of_connected`,
  `PaperLib.Graph.not_isVertexExpensive_ofSimpleGraph_bot_fin_two`: disjoint-union and
  connected-component additivity, vertex-expensiveness of connected finite simple graphs, and
  disconnected sharpness.

## References

* A. A. Klyachko and N. M. Luneva, "Invariant systems of representatives, or The cost of
  symmetry", *Discrete Mathematics* **344** (2021), no. 6, 112361 (DOI 10.1016/j.disc.2021.112361).
* B. H. Neumann, "Groups covered by permutable subsets", *J. London Math. Soc.* **s1-29** (1954),
  no. 2, 236–248 (DOI 10.1112/jlms/s1-29.2.236).
* M. Katchalski and A. Liu, "Symmetric twins and common transversals", *Pacific J. Math.* **86**
  (1980), no. 2, 513–515 (DOI 10.2140/pjm.1980.86.513).
* B. Bollobás, *Modern Graph Theory*, Springer, 1998 (DOI 10.1007/978-1-4612-0619-4).
* S. Jukna, *Extremal Combinatorics*, Springer, 2011 (DOI 10.1007/978-3-642-17364-6).
* L. Lovász and M. Plummer, *Matching Theory*, American Mathematical Society, 2009
  (DOI 10.1090/chel/367).
-/

public section

open Set
open scoped BigOperators Graph Pointwise Sym2

namespace PaperLib.Graph

open _root_.Graph

/-! ### 1. Subgraph Vertex Family, Hitting Sets, and Representability Invariants -/

section DefinitionsAndBasic

variable {α β α' β' α₁ β₁ α₂ β₂ : Type*}

/-- For a host multigraph `Γ` and a pattern multigraph `K`,
`PaperLib.Graph.isoSubgraphVertexFamily Γ K` is the family of subsets `F ⊆ V(Γ)` obtained by
pulling back `V(H)` to `V(Γ)` across all subgraphs `H ≤ Γ` isomorphic to `K`. -/
@[expose]
def isoSubgraphVertexFamily (Γ : Graph α β) (K : Graph α' β') : Set (Set V(Γ)) :=
  { F | ∃ H ≤ Γ, Nonempty (H.Iso K) ∧ F = ((↑) : V(Γ) → α) ⁻¹' V(H) }

/-- Explicit unfolding of `PaperLib.Graph.isoSubgraphVertexFamily`. -/
theorem isoSubgraphVertexFamily_def (Γ : Graph α β) (K : Graph α' β') :
    isoSubgraphVertexFamily Γ K =
      { F | ∃ H ≤ Γ, Nonempty (H.Iso K) ∧ F = ((↑) : V(Γ) → α) ⁻¹' V(H) } := rfl

/-- Membership characterization for `PaperLib.Graph.isoSubgraphVertexFamily`. -/
@[grind =]
theorem mem_isoSubgraphVertexFamily_iff {Γ : Graph α β} {K : Graph α' β'} {F : Set V(Γ)} :
    F ∈ isoSubgraphVertexFamily Γ K ↔
      ∃ H ≤ Γ, Nonempty (H.Iso K) ∧ F = ((↑) : V(Γ) → α) ⁻¹' V(H) := Iff.rfl

/-- The family `PaperLib.Graph.isoSubgraphVertexFamily Γ K` of `K`-isomorphic subgraph vertex sets
is invariant under the action of `Aut Γ` on `V(Γ)`. -/
theorem isInvariantSet_isoSubgraphVertexFamily (Γ : Graph α β) (K : Graph α' β') :
    PaperLib.MulAction.IsInvariantSet (Aut Γ) (isoSubgraphVertexFamily Γ K) := by
  rw [PaperLib.MulAction.isInvariantSet_iff]
  rintro φ _ ⟨H, hH, ⟨isoHK⟩, rfl⟩
  exact ⟨Iso.mapSubgraph φ H hH, Iso.mapSubgraph_le φ hH,
    ⟨(Iso.restrictSubgraph φ hH).symm.trans isoHK⟩,
    (Aut.preimage_coe_vertexSet_mapSubgraph φ hH).symm⟩

private def preimageCoeSubgraphEquiv {Γ : Graph α β} {H : Graph α β} (hH : H ≤ Γ) :
    ↥(((↑) : V(Γ) → α) ⁻¹' V(H)) ≃ V(H) where
  toFun u := ⟨u.1.1, u.2⟩
  invFun v := ⟨⟨v.1, hH.vertexSet_mono v.2⟩, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every member of `PaperLib.Graph.isoSubgraphVertexFamily Γ K` has extended cardinality
`V(K).encard`. -/
theorem encard_eq_of_mem_isoSubgraphVertexFamily {Γ : Graph α β} {K : Graph α' β'}
    {F : Set V(Γ)} (hF : F ∈ isoSubgraphVertexFamily Γ K) :
    F.encard = V(K).encard := by
  obtain ⟨H, hH, ⟨isoHK⟩, rfl⟩ := hF
  exact Set.encard_congr ((preimageCoeSubgraphEquiv hH).trans isoHK.vertexEquiv)

/-- When `V(K)` is finite, every member `F ∈ PaperLib.Graph.isoSubgraphVertexFamily Γ K` is finite
and satisfies `F.ncard = V(K).ncard`. -/
theorem finite_and_ncard_eq_of_mem_isoSubgraphVertexFamily {Γ : Graph α β} {K : Graph α' β'}
    (hK : V(K).Finite) {F : Set V(Γ)} (hF : F ∈ isoSubgraphVertexFamily Γ K) :
    F.Finite ∧ F.ncard = V(K).ncard := by
  have henc : F.encard = V(K).encard := encard_eq_of_mem_isoSubgraphVertexFamily hF
  have hF_fin : F.Finite := Set.encard_ne_top_iff.mp (henc ▸ Set.encard_ne_top_iff.mpr hK)
  refine ⟨hF_fin, ?_⟩
  exact Nat.cast_injective (R := ℕ∞) (hF_fin.cast_ncard_eq.trans (henc.trans hK.cast_ncard_eq.symm))

/-- A subset `X : Set V(Γ)` is a *`K`-hitting vertex set* in `Γ` if every subgraph `H ≤ Γ`
isomorphic to `K` contains at least one vertex in `Subtype.val '' X`. -/
@[expose]
def IsVertexRepSet (Γ : Graph α β) (K : Graph α' β') (X : Set V(Γ)) : Prop :=
  ∀ ⦃H : Graph α β⦄, H ≤ Γ → Nonempty (H.Iso K) → (V(H) ∩ Subtype.val '' X).Nonempty

/-- Explicit unfolding of `PaperLib.Graph.IsVertexRepSet`. -/
theorem isVertexRepSet_def (Γ : Graph α β) (K : Graph α' β') (X : Set V(Γ)) :
    IsVertexRepSet Γ K X =
      (∀ ⦃H : Graph α β⦄, H ≤ Γ → Nonempty (H.Iso K) → (V(H) ∩ Subtype.val '' X).Nonempty) := rfl

/-- Logical characterization of `PaperLib.Graph.IsVertexRepSet`. -/
@[grind =]
theorem isVertexRepSet_iff {Γ : Graph α β} {K : Graph α' β'} {X : Set V(Γ)} :
    IsVertexRepSet Γ K X ↔
      ∀ ⦃H : Graph α β⦄, H ≤ Γ → Nonempty (H.Iso K) → (V(H) ∩ Subtype.val '' X).Nonempty :=
  Iff.rfl

/-- `X : Set V(Γ)` is a `K`-hitting vertex set in `Γ` if and only if `X` is a hitting set of the
set family `PaperLib.Graph.isoSubgraphVertexFamily Γ K`. -/
theorem isVertexRepSet_iff_isHittingSet {Γ : Graph α β} {K : Graph α' β'} {X : Set V(Γ)} :
    IsVertexRepSet Γ K X ↔ (isoSubgraphVertexFamily Γ K).IsHittingSet X := by
  rw [isVertexRepSet_iff, Set.isHittingSet_iff]
  constructor
  · rintro h _ ⟨H, hH, hIso, rfl⟩
    obtain ⟨_, hvH, u, huX, rfl⟩ := h hH hIso; exact ⟨u, hvH, huX⟩
  · intro h H hH hIso
    obtain ⟨u, huH, huX⟩ := h _ ⟨H, hH, hIso, rfl⟩; exact ⟨u.1, huH, u, huX, rfl⟩

/-- Any superset of a `K`-hitting vertex set in `Γ` is again a `K`-hitting vertex set in `Γ`. -/
theorem IsVertexRepSet.mono {Γ : Graph α β} {K : Graph α' β'} {X Y : Set V(Γ)}
    (hX : IsVertexRepSet Γ K X) (hXY : X ⊆ Y) : IsVertexRepSet Γ K Y :=
  isVertexRepSet_iff_isHittingSet.mpr ((isVertexRepSet_iff_isHittingSet.mp hX).mono hXY)

/-- A subset `X : Set V(Γ)` is a *symmetric `K`-hitting vertex set* in `Γ` if it is both
`(Aut Γ)`-invariant and a `K`-hitting vertex set in `Γ`. -/
@[expose]
def IsSymVertexRepSet (Γ : Graph α β) (K : Graph α' β') (X : Set V(Γ)) : Prop :=
  PaperLib.MulAction.IsInvariantSet (Aut Γ) X ∧ IsVertexRepSet Γ K X

/-- Explicit unfolding of `PaperLib.Graph.IsSymVertexRepSet`. -/
theorem isSymVertexRepSet_def (Γ : Graph α β) (K : Graph α' β') (X : Set V(Γ)) :
    IsSymVertexRepSet Γ K X =
      (PaperLib.MulAction.IsInvariantSet (Aut Γ) X ∧ IsVertexRepSet Γ K X) := rfl

/-- Logical characterization of `PaperLib.Graph.IsSymVertexRepSet`. -/
@[grind =]
theorem isSymVertexRepSet_iff {Γ : Graph α β} {K : Graph α' β'} {X : Set V(Γ)} :
    IsSymVertexRepSet Γ K X ↔
      PaperLib.MulAction.IsInvariantSet (Aut Γ) X ∧ IsVertexRepSet Γ K X := Iff.rfl

/-- The *vertex representability* `PaperLib.Graph.vertexRep Γ K`
(`\Upsilon_{\mathrm{v}}(K, \Gamma)`) is the infimum in `ℕ∞` of `X.encard` over all `K`-hitting
vertex sets `X : Set V(Γ)`. -/
@[expose]
noncomputable def vertexRep (Γ : Graph α β) (K : Graph α' β') : ℕ∞ :=
  ⨅ (X : Set V(Γ)) (_ : IsVertexRepSet Γ K X), X.encard

/-- Explicit unfolding of `PaperLib.Graph.vertexRep`. -/
theorem vertexRep_def (Γ : Graph α β) (K : Graph α' β') :
    vertexRep Γ K = ⨅ (X : Set V(Γ)) (_ : IsVertexRepSet Γ K X), X.encard := rfl

/-- The *symmetric vertex representability* `PaperLib.Graph.symVertexRep Γ K`
(`\Upsilon_{\mathrm{v}}^{\mathrm{sym}}(K, \Gamma)`) is the infimum in `ℕ∞` of `X.encard` over all
`(Aut Γ)`-invariant `K`-hitting vertex sets `X : Set V(Γ)`. -/
@[expose]
noncomputable def symVertexRep (Γ : Graph α β) (K : Graph α' β') : ℕ∞ :=
  ⨅ (X : Set V(Γ)) (_ : IsSymVertexRepSet Γ K X), X.encard

/-- Explicit unfolding of `PaperLib.Graph.symVertexRep`. -/
theorem symVertexRep_def (Γ : Graph α β) (K : Graph α' β') :
    symVertexRep Γ K = ⨅ (X : Set V(Γ)) (_ : IsSymVertexRepSet Γ K X), X.encard := rfl

/-- `PaperLib.Graph.vertexRep Γ K` is bounded above by the extended cardinality of any `K`-hitting
vertex set. -/
theorem IsVertexRepSet.vertexRep_le {Γ : Graph α β} {K : Graph α' β'} {X : Set V(Γ)}
    (hX : IsVertexRepSet Γ K X) : vertexRep Γ K ≤ X.encard := iInf₂_le X hX

/-- `PaperLib.Graph.symVertexRep Γ K` is bounded above by the extended cardinality of any symmetric
`K`-hitting vertex set. -/
theorem IsSymVertexRepSet.symVertexRep_le {Γ : Graph α β} {K : Graph α' β'} {X : Set V(Γ)}
    (hX : IsSymVertexRepSet Γ K X) : symVertexRep Γ K ≤ X.encard := iInf₂_le X hX

/-- Lower-bound characterization of `PaperLib.Graph.vertexRep Γ K`. -/
theorem le_vertexRep_iff {Γ : Graph α β} {K : Graph α' β'} {n : ℕ∞} :
    n ≤ vertexRep Γ K ↔ ∀ X : Set V(Γ), IsVertexRepSet Γ K X → n ≤ X.encard := le_iInf₂_iff

/-- Lower-bound characterization of `PaperLib.Graph.symVertexRep Γ K`. -/
theorem le_symVertexRep_iff {Γ : Graph α β} {K : Graph α' β'} {n : ℕ∞} :
    n ≤ symVertexRep Γ K ↔ ∀ X : Set V(Γ), IsSymVertexRepSet Γ K X → n ≤ X.encard := le_iInf₂_iff

/-- A subset `X : Set V(Γ)` is a *minimal `K`-hitting vertex set* in `Γ` if it is a `K`-hitting
vertex set attaining `X.encard = PaperLib.Graph.vertexRep Γ K`. -/
@[expose]
def IsMinVertexRepSet (Γ : Graph α β) (K : Graph α' β') (X : Set V(Γ)) : Prop :=
  IsVertexRepSet Γ K X ∧ X.encard = vertexRep Γ K

/-- Explicit unfolding of `PaperLib.Graph.IsMinVertexRepSet`. -/
theorem isMinVertexRepSet_def (Γ : Graph α β) (K : Graph α' β') (X : Set V(Γ)) :
    IsMinVertexRepSet Γ K X = (IsVertexRepSet Γ K X ∧ X.encard = vertexRep Γ K) := rfl

/-- Logical characterization of `PaperLib.Graph.IsMinVertexRepSet`. -/
@[grind =]
theorem isMinVertexRepSet_iff {Γ : Graph α β} {K : Graph α' β'} {X : Set V(Γ)} :
    IsMinVertexRepSet Γ K X ↔ IsVertexRepSet Γ K X ∧ X.encard = vertexRep Γ K := Iff.rfl

/-- A subset `X : Set V(Γ)` is a *minimal symmetric `K`-hitting vertex set* in `Γ` if it is a
symmetric `K`-hitting vertex set attaining `X.encard = PaperLib.Graph.symVertexRep Γ K`. -/
@[expose]
def IsMinSymVertexRepSet (Γ : Graph α β) (K : Graph α' β') (X : Set V(Γ)) : Prop :=
  IsSymVertexRepSet Γ K X ∧ X.encard = symVertexRep Γ K

/-- Explicit unfolding of `PaperLib.Graph.IsMinSymVertexRepSet`. -/
theorem isMinSymVertexRepSet_def (Γ : Graph α β) (K : Graph α' β') (X : Set V(Γ)) :
    IsMinSymVertexRepSet Γ K X = (IsSymVertexRepSet Γ K X ∧ X.encard = symVertexRep Γ K) := rfl

/-- Logical characterization of `PaperLib.Graph.IsMinSymVertexRepSet`. -/
@[grind =]
theorem isMinSymVertexRepSet_iff {Γ : Graph α β} {K : Graph α' β'} {X : Set V(Γ)} :
    IsMinSymVertexRepSet Γ K X ↔ IsSymVertexRepSet Γ K X ∧ X.encard = symVertexRep Γ K := Iff.rfl

/-- Ordinary vertex representability never exceeds symmetric vertex representability. -/
theorem vertexRep_le_symVertexRep (Γ : Graph α β) (K : Graph α' β') :
    vertexRep Γ K ≤ symVertexRep Γ K :=
  le_symVertexRep_iff.mpr fun _ hX ↦ hX.2.vertexRep_le

private lemma encard_univ_vertexSet (Γ : Graph α β) :
    (Set.univ : Set V(Γ)).encard = V(Γ).encard := by
  have himg := Subtype.val_injective.encard_image (Set.univ : Set V(Γ))
  rw [Subtype.coe_image_univ] at himg
  exact himg.symm

/-- When `V(K)` is nonempty, `Set.univ : Set V(Γ)` is a symmetric `K`-hitting vertex set in `Γ`. -/
theorem isSymVertexRepSet_univ (Γ : Graph α β) {K : Graph α' β'} (hne : V(K).Nonempty) :
    IsSymVertexRepSet Γ K Set.univ := by
  refine ⟨PaperLib.MulAction.isInvariantSet_univ, fun H hH ⟨isoHK⟩ ↦ ?_⟩
  obtain ⟨w, hw⟩ := hne
  let u : V(H) := isoHK.vertexEquiv.symm ⟨w, hw⟩
  exact ⟨u.1, u.2, ⟨u.1, hH.vertexSet_mono u.2⟩, trivial, rfl⟩

/-- When `V(K)` is nonempty, `PaperLib.Graph.symVertexRep Γ K ≤ V(Γ).encard`. -/
theorem symVertexRep_le_encard_vertexSet (Γ : Graph α β) {K : Graph α' β'}
    (hne : V(K).Nonempty) : symVertexRep Γ K ≤ V(Γ).encard :=
  ((isSymVertexRepSet_univ Γ hne).symVertexRep_le).trans_eq (encard_univ_vertexSet Γ)

/-- When `V(K)` is nonempty, `PaperLib.Graph.vertexRep Γ K ≤ V(Γ).encard`. -/
theorem vertexRep_le_encard_vertexSet (Γ : Graph α β) {K : Graph α' β'}
    (hne : V(K).Nonempty) : vertexRep Γ K ≤ V(Γ).encard :=
  (vertexRep_le_symVertexRep Γ K).trans (symVertexRep_le_encard_vertexSet Γ hne)

/-- When `V(Γ)` is finite and `V(K)` is nonempty, `PaperLib.Graph.symVertexRep Γ K ≠ ⊤`. -/
theorem symVertexRep_ne_top_of_finite (Γ : Graph α β) [Finite V(Γ)] {K : Graph α' β'}
    (hne : V(K).Nonempty) : symVertexRep Γ K ≠ ⊤ :=
  ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr V(Γ).toFinite)
    (symVertexRep_le_encard_vertexSet Γ hne)

/-- When `V(Γ)` is finite and `V(K)` is nonempty, `PaperLib.Graph.vertexRep Γ K ≠ ⊤`. -/
theorem vertexRep_ne_top_of_finite (Γ : Graph α β) [Finite V(Γ)] {K : Graph α' β'}
    (hne : V(K).Nonempty) : vertexRep Γ K ≠ ⊤ :=
  ne_top_of_le_ne_top (symVertexRep_ne_top_of_finite Γ hne) (vertexRep_le_symVertexRep Γ K)

private lemma exists_encard_eq_biInf_of_ne_top {U : Type*} {P : Set U → Prop}
    (h : (⨅ (X : Set U) (_ : P X), X.encard) ≠ ⊤) :
    ∃ X : Set U,
      X.Finite ∧ P X ∧ X.encard = (⨅ (Y : Set U) (_ : P Y), Y.encard) ∧
        (X.ncard : ℕ∞) = (⨅ (Y : Set U) (_ : P Y), Y.encard) := by
  classical
  have hex : ∃ n : ℕ, ∃ X : Set U, P X ∧ X.encard = (n : ℕ∞) := by
    by_contra! hno
    apply h
    rw [eq_top_iff]
    refine le_iInf₂ fun X hX ↦ ?_
    by_cases htop : X.encard = ⊤
    · exact htop.ge
    · exact (hno X.encard.toNat X hX (ENat.natCast_toNat htop).symm).elim
  let n₀ : ℕ := Nat.find hex
  obtain ⟨X₀, hPX₀, hX₀_enc⟩ := Nat.find_spec hex
  have hmin : (⨅ (Y : Set U) (_ : P Y), Y.encard) = (n₀ : ℕ∞) := by
    apply le_antisymm
    · exact (iInf₂_le X₀ hPX₀).trans_eq hX₀_enc
    · refine le_iInf₂ fun Y hPY ↦ ?_
      by_cases htop : Y.encard = ⊤
      · exact htop ▸ le_top
      · rw [← ENat.natCast_toNat htop]
        exact Nat.cast_le.mpr (Nat.find_min' hex ⟨Y, hPY, (ENat.natCast_toNat htop).symm⟩)
  have hX₀_fin : X₀.Finite :=
    Set.encard_ne_top_iff.mp (hX₀_enc ▸ ENat.natCast_ne_top n₀)
  exact ⟨X₀, hX₀_fin, hPX₀, hX₀_enc.trans hmin.symm,
    hX₀_fin.cast_ncard_eq.trans (hX₀_enc.trans hmin.symm)⟩

/-- Whenever `PaperLib.Graph.vertexRep Γ K ≠ ⊤`, `Γ` admits a finite minimal `K`-hitting vertex
set `X` with `(X.ncard : ℕ∞) = PaperLib.Graph.vertexRep Γ K`. -/
theorem exists_isMinVertexRepSet_of_ne_top {Γ : Graph α β} {K : Graph α' β'}
    (h : vertexRep Γ K ≠ ⊤) :
    ∃ X : Set V(Γ), X.Finite ∧ IsMinVertexRepSet Γ K X ∧ (X.ncard : ℕ∞) = vertexRep Γ K := by
  obtain ⟨X, hX_fin, hX_rep, hX_enc, hX_ncard⟩ := exists_encard_eq_biInf_of_ne_top h
  exact ⟨X, hX_fin, ⟨hX_rep, hX_enc⟩, hX_ncard⟩

/-- Whenever `PaperLib.Graph.symVertexRep Γ K ≠ ⊤`, `Γ` admits a finite minimal symmetric
`K`-hitting vertex set `Y` with `(Y.ncard : ℕ∞) = PaperLib.Graph.symVertexRep Γ K`. -/
theorem exists_isMinSymVertexRepSet_of_ne_top {Γ : Graph α β} {K : Graph α' β'}
    (h : symVertexRep Γ K ≠ ⊤) :
    ∃ Y : Set V(Γ), Y.Finite ∧ IsMinSymVertexRepSet Γ K Y ∧ (Y.ncard : ℕ∞) = symVertexRep Γ K := by
  obtain ⟨Y, hY_fin, hY_rep, hY_enc, hY_ncard⟩ := exists_encard_eq_biInf_of_ne_top h
  exact ⟨Y, hY_fin, ⟨hY_rep, hY_enc⟩, hY_ncard⟩

/-- `PaperLib.Graph.vertexRep Γ K = 0` if and only if `Γ` contains no subgraph isomorphic to `K`. -/
theorem vertexRep_eq_zero_iff {Γ : Graph α β} {K : Graph α' β'} :
    vertexRep Γ K = 0 ↔ ¬ ∃ H ≤ Γ, Nonempty (H.Iso K) := by
  constructor
  · rintro h0 ⟨H, hH, hIso⟩
    obtain ⟨X, -, ⟨hX_rep, hX_enc⟩, -⟩ :=
      exists_isMinVertexRepSet_of_ne_top (by rw [h0]; exact ENat.natCast_ne_top 0)
    have hX_emp : X = ∅ := Set.encard_eq_zero.mp (hX_enc.trans h0)
    obtain ⟨_, _, u, hu, -⟩ := hX_rep hH hIso
    exact Set.notMem_empty u (hX_emp ▸ hu)
  · intro hno
    have hemp : IsVertexRepSet Γ K ∅ := fun H hH hIso ↦ (hno ⟨H, hH, hIso⟩).elim
    exact nonpos_iff_eq_zero.mp (hemp.vertexRep_le.trans_eq Set.encard_empty)

/-- `PaperLib.Graph.symVertexRep Γ K = 0` if and only if `Γ` contains no subgraph isomorphic to `K`.
-/
theorem symVertexRep_eq_zero_iff {Γ : Graph α β} {K : Graph α' β'} :
    symVertexRep Γ K = 0 ↔ ¬ ∃ H ≤ Γ, Nonempty (H.Iso K) := by
  constructor
  · intro h0
    exact vertexRep_eq_zero_iff.mp
      (nonpos_iff_eq_zero.mp ((vertexRep_le_symVertexRep Γ K).trans_eq h0))
  · intro hno
    have hemp : IsSymVertexRepSet Γ K ∅ :=
      ⟨PaperLib.MulAction.isInvariantSet_empty, fun H hH hIso ↦ (hno ⟨H, hH, hIso⟩).elim⟩
    exact nonpos_iff_eq_zero.mp (hemp.symVertexRep_le.trans_eq Set.encard_empty)

/-- `0 < PaperLib.Graph.vertexRep Γ K` if and only if `Γ` contains at least one subgraph isomorphic
to `K`. -/
theorem pos_vertexRep_iff {Γ : Graph α β} {K : Graph α' β'} :
    0 < vertexRep Γ K ↔ ∃ H ≤ Γ, Nonempty (H.Iso K) := by
  rw [pos_iff_ne_zero, ne_eq, vertexRep_eq_zero_iff, not_not]

/-- `0 < PaperLib.Graph.symVertexRep Γ K` if and only if `Γ` contains at least one subgraph
isomorphic to `K`. -/
theorem pos_symVertexRep_iff {Γ : Graph α β} {K : Graph α' β'} :
    0 < symVertexRep Γ K ↔ ∃ H ≤ Γ, Nonempty (H.Iso K) := by
  rw [pos_iff_ne_zero, ne_eq, symVertexRep_eq_zero_iff, not_not]

/-- **Isomorphism-independence of transported invariant vertex sets**: for any
`(Aut Γ₁)`-invariant subset `Z ⊆ V(Γ₁)` and any two multigraph isomorphisms `f₁, f₂ : Γ₁.Iso Γ₂`,
the transported sets `f₁.vertexEquiv '' Z` and `f₂.vertexEquiv '' Z` coincide. -/
theorem Iso.image_vertexEquiv_eq_of_isInvariantSet {Γ₁ : Graph α₁ β₁} {Γ₂ : Graph α₂ β₂}
    (f₁ f₂ : Γ₁.Iso Γ₂) {Z : Set V(Γ₁)} (hZ : PaperLib.MulAction.IsInvariantSet (Aut Γ₁) Z) :
    f₁.vertexEquiv '' Z = f₂.vertexEquiv '' Z := by
  have hsub : ∀ (g₁ g₂ : Γ₁.Iso Γ₂), g₁.vertexEquiv '' Z ⊆ g₂.vertexEquiv '' Z := by
    rintro g₁ g₂ _ ⟨z, hz, rfl⟩
    let φ : Aut Γ₁ := g₁.trans g₂.symm
    have hφz : φ • z ∈ Z := hZ φ hz
    refine ⟨φ • z, hφz, ?_⟩
    simp [φ, Aut.smul_vertex_def]
  exact Set.Subset.antisymm (hsub f₁ f₂) (hsub f₂ f₁)

/-- Transporting an `(Aut Γ₁)`-invariant subset `Z ⊆ V(Γ₁)` along a multigraph isomorphism
`f : Γ₁.Iso Γ₂` yields an `(Aut Γ₂)`-invariant subset of `V(Γ₂)`. -/
theorem Iso.isInvariantSet_image_vertexEquiv {Γ₁ : Graph α₁ β₁} {Γ₂ : Graph α₂ β₂}
    (f : Γ₁.Iso Γ₂) {Z : Set V(Γ₁)} (hZ : PaperLib.MulAction.IsInvariantSet (Aut Γ₁) Z) :
    PaperLib.MulAction.IsInvariantSet (Aut Γ₂) (f.vertexEquiv '' Z) := by
  rw [PaperLib.MulAction.isInvariantSet_iff]
  rintro ψ _ ⟨z, hz, rfl⟩
  have heq : (f.trans ψ).vertexEquiv '' Z = f.vertexEquiv '' Z :=
    Iso.image_vertexEquiv_eq_of_isInvariantSet (f.trans ψ) f hZ
  rw [← heq]
  exact ⟨z, hz, by simp [Aut.smul_vertex_def]⟩

/-- Transporting a `K`-hitting vertex set `X ⊆ V(Γ₁)` along `f : Γ₁.Iso Γ₂` yields a `K`-hitting
vertex set in `Γ₂`. -/
theorem Iso.isVertexRepSet_image_vertexEquiv {Γ₁ : Graph α₁ β₁} {Γ₂ : Graph α₂ β₂}
    (f : Γ₁.Iso Γ₂) {K : Graph α' β'} {X : Set V(Γ₁)} (hX : IsVertexRepSet Γ₁ K X) :
    IsVertexRepSet Γ₂ K (f.vertexEquiv '' X) := by
  intro H hH ⟨isoHK⟩
  have hIso' : Nonempty ((Iso.mapSubgraph f.symm H hH).Iso K) :=
    ⟨(Iso.restrictSubgraph f.symm hH).symm.trans isoHK⟩
  obtain ⟨_, hvH', x, hxX, rfl⟩ := hX (Iso.mapSubgraph_le f.symm hH) hIso'
  have hfxH : (f.vertexEquiv x : α₂) ∈ V(H) := by
    have hmem := (f.symm.mem_mapVertexSet_iff V(H) x).mp hvH'
    have hsymm : f.symm.vertexEquiv.symm x = f.vertexEquiv x := by simp
    rwa [hsymm] at hmem
  exact ⟨(f.vertexEquiv x : α₂), hfxH, f.vertexEquiv x, ⟨x, hxX, rfl⟩, rfl⟩

/-- Transporting a symmetric `K`-hitting vertex set `X ⊆ V(Γ₁)` along `f : Γ₁.Iso Γ₂` yields a
symmetric `K`-hitting vertex set in `Γ₂`. -/
theorem Iso.isSymVertexRepSet_image_vertexEquiv {Γ₁ : Graph α₁ β₁} {Γ₂ : Graph α₂ β₂}
    (f : Γ₁.Iso Γ₂) {K : Graph α' β'} {X : Set V(Γ₁)} (hX : IsSymVertexRepSet Γ₁ K X) :
    IsSymVertexRepSet Γ₂ K (f.vertexEquiv '' X) :=
  ⟨Iso.isInvariantSet_image_vertexEquiv f hX.1, Iso.isVertexRepSet_image_vertexEquiv f hX.2⟩

private lemma Iso.vertexRep_le_of_iso {Γ₁ : Graph α₁ β₁} {Γ₂ : Graph α₂ β₂} (f : Γ₁.Iso Γ₂)
    (K : Graph α' β') : vertexRep Γ₂ K ≤ vertexRep Γ₁ K :=
  le_vertexRep_iff.mpr fun X hX ↦
    (Iso.isVertexRepSet_image_vertexEquiv f hX).vertexRep_le.trans_eq
      (f.vertexEquiv.injective.encard_image X)

/-- Host-multigraph isomorphism invariance of `PaperLib.Graph.vertexRep`. -/
theorem Iso.vertexRep_eq {Γ₁ : Graph α₁ β₁} {Γ₂ : Graph α₂ β₂} (f : Γ₁.Iso Γ₂)
    (K : Graph α' β') : vertexRep Γ₁ K = vertexRep Γ₂ K :=
  le_antisymm (Iso.vertexRep_le_of_iso f.symm K) (Iso.vertexRep_le_of_iso f K)

private lemma Iso.symVertexRep_le_of_iso {Γ₁ : Graph α₁ β₁} {Γ₂ : Graph α₂ β₂} (f : Γ₁.Iso Γ₂)
    (K : Graph α' β') : symVertexRep Γ₂ K ≤ symVertexRep Γ₁ K :=
  le_symVertexRep_iff.mpr fun X hX ↦
    (Iso.isSymVertexRepSet_image_vertexEquiv f hX).symVertexRep_le.trans_eq
      (f.vertexEquiv.injective.encard_image X)

/-- Host-multigraph isomorphism invariance of `PaperLib.Graph.symVertexRep`. -/
theorem Iso.symVertexRep_eq {Γ₁ : Graph α₁ β₁} {Γ₂ : Graph α₂ β₂} (f : Γ₁.Iso Γ₂)
    (K : Graph α' β') : symVertexRep Γ₁ K = symVertexRep Γ₂ K :=
  le_antisymm (Iso.symVertexRep_le_of_iso f.symm K) (Iso.symVertexRep_le_of_iso f K)

/-- Pattern-multigraph isomorphism invariance of `PaperLib.Graph.vertexRep`. -/
theorem Iso.vertexRep_congr_right (Γ : Graph α β) {K₁ : Graph α₁ β₁} {K₂ : Graph α₂ β₂}
    (g : K₁.Iso K₂) : vertexRep Γ K₁ = vertexRep Γ K₂ := by
  have hiff : ∀ X : Set V(Γ), IsVertexRepSet Γ K₁ X ↔ IsVertexRepSet Γ K₂ X := fun X ↦
    ⟨fun h H hH ⟨iso⟩ ↦ h hH ⟨iso.trans g.symm⟩, fun h H hH ⟨iso⟩ ↦ h hH ⟨iso.trans g⟩⟩
  simp_rw [vertexRep_def, hiff]

/-- Pattern-multigraph isomorphism invariance of `PaperLib.Graph.symVertexRep`. -/
theorem Iso.symVertexRep_congr_right (Γ : Graph α β) {K₁ : Graph α₁ β₁} {K₂ : Graph α₂ β₂}
    (g : K₁.Iso K₂) : symVertexRep Γ K₁ = symVertexRep Γ K₂ := by
  have hiff : ∀ X : Set V(Γ), IsSymVertexRepSet Γ K₁ X ↔ IsSymVertexRepSet Γ K₂ X := fun X ↦
    and_congr_right'
      ⟨fun h H hH ⟨iso⟩ ↦ h hH ⟨iso.trans g.symm⟩, fun h H hH ⟨iso⟩ ↦ h hH ⟨iso.trans g⟩⟩
  simp_rw [symVertexRep_def, hiff]

/-- On a vertex-transitive host multigraph `Γ` containing at least one copy of a nonempty pattern
multigraph `K`, symmetric vertex representability equals `V(Γ).encard`. -/
theorem IsVertexTransitive.symVertexRep_eq_encard {Γ : Graph α β} (hvt : IsVertexTransitive Γ)
    {K : Graph α' β'} (hex : ∃ H ≤ Γ, Nonempty (H.Iso K)) (hne : V(K).Nonempty) :
    symVertexRep Γ K = V(Γ).encard := by
  apply le_antisymm (symVertexRep_le_encard_vertexSet Γ hne)
  refine le_symVertexRep_iff.mpr fun Y hY ↦ ?_
  obtain ⟨H, hH, hIso⟩ := hex
  obtain ⟨_, -, y₀, hy₀, -⟩ := hY.2 hH hIso
  have huniv : Y = Set.univ := by
    refine Set.eq_univ_of_forall fun v ↦ ?_
    obtain ⟨φ, rfl⟩ := hvt y₀ v
    exact hY.1 φ hy₀
  rw [huniv, encard_univ_vertexSet]

private lemma le_deleteVerts_of_le_of_disjoint {Γ H : Graph α β} {S : Set α}
    (hH : H ≤ Γ) (hdisj : Disjoint V(H) S) : H ≤ Γ.deleteVerts S where
  vertexSet_mono x hx := by
    rw [vertexSet_deleteVerts]
    exact ⟨hH.vertexSet_mono hx, Set.disjoint_left.mp hdisj hx⟩
  isLink_mono _ x y hlink :=
    deleteVerts_isLink _ _ |>.mpr ⟨hlink.mono hH,
      Set.disjoint_left.mp hdisj hlink.left_mem,
      Set.disjoint_left.mp hdisj hlink.right_mem⟩

/-- Deleting a subset `A ⊆ V(Γ)` disjoint from every subgraph `H ≤ Γ` isomorphic to `K` leaves
ordinary vertex representability unchanged. -/
theorem vertexRep_deleteVerts_eq_of_forall_disjoint {Γ : Graph α β} {K : Graph α' β'}
    {A : Set V(Γ)}
    (hdisj : ∀ ⦃H : Graph α β⦄, H ≤ Γ → Nonempty (H.Iso K) → Disjoint V(H) (Subtype.val '' A)) :
    vertexRep (Γ.deleteVerts (Subtype.val '' A)) K = vertexRep Γ K := by
  let emb : V(Γ.deleteVerts (Subtype.val '' A)) → V(Γ) :=
    fun u ↦ ⟨u.1, deleteVerts_le.vertexSet_mono u.2⟩
  have hemb_inj : Function.Injective emb := fun u₁ u₂ h ↦
    Subtype.ext (congrArg (Subtype.val : V(Γ) → α) h)
  apply le_antisymm
  · refine le_vertexRep_iff.mpr fun X hX ↦ ?_
    have hpre : IsVertexRepSet (Γ.deleteVerts (Subtype.val '' A)) K (emb ⁻¹' X) := by
      intro H hH hIso
      obtain ⟨_, hvH, x, hxX, rfl⟩ := hX (hH.trans deleteVerts_le) hIso
      have hxD : x.1 ∈ V(Γ.deleteVerts (Subtype.val '' A)) := hH.vertexSet_mono hvH
      exact ⟨x.1, hvH, ⟨x.1, hxD⟩, hxX, rfl⟩
    have himg_sub : emb '' (emb ⁻¹' X) ⊆ X := Set.image_preimage_subset emb X
    exact hpre.vertexRep_le.trans
      ((hemb_inj.encard_image (emb ⁻¹' X)).symm.le.trans (Set.encard_le_encard himg_sub))
  · refine le_vertexRep_iff.mpr fun Z hZ ↦ ?_
    have hlift : IsVertexRepSet Γ K (emb '' Z) := by
      intro H hH hIso
      obtain ⟨v, hvH, u, huZ, rfl⟩ := hZ (le_deleteVerts_of_le_of_disjoint hH (hdisj hH hIso)) hIso
      exact ⟨u.1, hvH, emb u, ⟨u, huZ, rfl⟩, rfl⟩
    exact hlift.vertexRep_le.trans_eq (hemb_inj.encard_image Z)

/-- Deleting an `(Aut Γ)`-invariant subset `A ⊆ V(Γ)` disjoint from every subgraph `H ≤ Γ`
isomorphic to `K` can only increase or preserve symmetric vertex representability:
`PaperLib.Graph.symVertexRep Γ K ≤
  PaperLib.Graph.symVertexRep (Γ.deleteVerts (Subtype.val '' A)) K`. -/
theorem symVertexRep_le_symVertexRep_deleteVerts {Γ : Graph α β} {K : Graph α' β'}
    {A : Set V(Γ)} (hA : PaperLib.MulAction.IsInvariantSet (Aut Γ) A)
    (hdisj : ∀ ⦃H : Graph α β⦄, H ≤ Γ → Nonempty (H.Iso K) → Disjoint V(H) (Subtype.val '' A)) :
    symVertexRep Γ K ≤ symVertexRep (Γ.deleteVerts (Subtype.val '' A)) K := by
  refine le_symVertexRep_iff.mpr fun Z hZ ↦ ?_
  let Z' : Set V(Γ) :=
    {v : V(Γ) | ∃ hv : (v : α) ∈ V(Γ.deleteVerts (Subtype.val '' A)),
      (⟨(v : α), hv⟩ : V(Γ.deleteVerts (Subtype.val '' A))) ∈ Z}
  obtain ⟨hZ'_inv, -, -, hZ'_enc⟩ := Aut.isInvariantSet_liftDeleteVerts hA hZ.1
  have hZ'_rep : IsVertexRepSet Γ K Z' := by
    intro H hH hIso
    obtain ⟨_, hvH, u, huZ, rfl⟩ :=
      hZ.2 (le_deleteVerts_of_le_of_disjoint hH (hdisj hH hIso)) hIso
    exact ⟨u.1, hvH, ⟨u.1, deleteVerts_le.vertexSet_mono u.2⟩, ⟨u.2, huZ⟩, rfl⟩
  exact (IsSymVertexRepSet.symVertexRep_le ⟨hZ'_inv, hZ'_rep⟩).trans_eq hZ'_enc

end DefinitionsAndBasic

/-! ### 1b. Vertex-Expensive Multigraphs -/

section VertexExpensive

/-- A pattern multigraph `K` is *vertex-expensive in the class `P`* (at universe `u`) if for every
`m : ℤ` there exists a host multigraph `Γ` on `Type u` carriers satisfying `P Γ` with finite vertex
representability `PaperLib.Graph.vertexRep Γ K ≠ ⊤`,
`PaperLib.Graph.symVertexRep Γ K = PaperLib.Graph.vertexRep Γ K * V(K).encard`, and
`m ≤ ((PaperLib.Graph.symVertexRep Γ K).toNat : ℤ)`. -/
@[expose]
def IsVertexExpensiveIn.{u} {α' β' : Type*} (K : Graph α' β')
    (P : ∀ ⦃α β : Type u⦄, Graph α β → Prop) : Prop :=
  ∀ m : ℤ, ∃ (α β : Type u) (Γ : Graph α β),
    P Γ ∧ vertexRep Γ K ≠ ⊤ ∧
      symVertexRep Γ K = vertexRep Γ K * V(K).encard ∧
      m ≤ ((symVertexRep Γ K).toNat : ℤ)

/-- Explicit unfolding of `PaperLib.Graph.IsVertexExpensiveIn`. -/
theorem isVertexExpensiveIn_def.{u} {α' β' : Type*} (K : Graph α' β')
    (P : ∀ ⦃α β : Type u⦄, Graph α β → Prop) :
    IsVertexExpensiveIn.{u} K P =
      (∀ m : ℤ, ∃ (α β : Type u) (Γ : Graph α β),
        P Γ ∧ vertexRep Γ K ≠ ⊤ ∧
          symVertexRep Γ K = vertexRep Γ K * V(K).encard ∧
          m ≤ ((symVertexRep Γ K).toNat : ℤ)) :=
  rfl

/-- Logical characterization of `PaperLib.Graph.IsVertexExpensiveIn`. -/
@[grind =]
theorem isVertexExpensiveIn_iff.{u} {α' β' : Type*} {K : Graph α' β'}
    {P : ∀ ⦃α β : Type u⦄, Graph α β → Prop} :
    IsVertexExpensiveIn.{u} K P ↔
      ∀ m : ℤ, ∃ (α β : Type u) (Γ : Graph α β),
        P Γ ∧ vertexRep Γ K ≠ ⊤ ∧
          symVertexRep Γ K = vertexRep Γ K * V(K).encard ∧
          m ≤ ((symVertexRep Γ K).toNat : ℤ) :=
  Iff.rfl

/-- Monotonicity of `PaperLib.Graph.IsVertexExpensiveIn` with respect to enlarging the host class
`P`. -/
theorem IsVertexExpensiveIn.mono.{u} {α' β' : Type*} {K : Graph α' β'}
    {P Q : ∀ ⦃α β : Type u⦄, Graph α β → Prop}
    (h : IsVertexExpensiveIn.{u} K P) (hPQ : ∀ ⦃α β : Type u⦄ (Γ : Graph α β), P Γ → Q Γ) :
    IsVertexExpensiveIn.{u} K Q := fun m ↦ by
  obtain ⟨α, β, Γ, hP, hv, heq, hm⟩ := h m
  exact ⟨α, β, Γ, hPQ Γ hP, hv, heq, hm⟩

/-- A pattern multigraph `K` is *vertex-expensive* (at universe `u`) if it is vertex-expensive in
the unrestricted class of all multigraphs in universe `u`. -/
@[expose]
def IsVertexExpensive.{u} {α' β' : Type*} (K : Graph α' β') : Prop :=
  IsVertexExpensiveIn.{u} K (fun _ _ _ ↦ True)

/-- Explicit unfolding of `PaperLib.Graph.IsVertexExpensive`. -/
theorem isVertexExpensive_def.{u} {α' β' : Type*} (K : Graph α' β') :
    IsVertexExpensive.{u} K = IsVertexExpensiveIn.{u} K (fun _ _ _ ↦ True) :=
  rfl

/-- Logical characterization of `PaperLib.Graph.IsVertexExpensive`. -/
@[grind =]
theorem isVertexExpensive_iff.{u} {α' β' : Type*} {K : Graph α' β'} :
    IsVertexExpensive.{u} K ↔
      ∀ m : ℤ, ∃ (α β : Type u) (Γ : Graph α β),
        vertexRep Γ K ≠ ⊤ ∧
          symVertexRep Γ K = vertexRep Γ K * V(K).encard ∧
          m ≤ ((symVertexRep Γ K).toNat : ℤ) := by
  simp [IsVertexExpensive, IsVertexExpensiveIn]

/-- Any multigraph that is vertex-expensive in a class `P` is unconditionally vertex-expensive. -/
theorem IsVertexExpensiveIn.isVertexExpensive.{u} {α' β' : Type*} {K : Graph α' β'}
    {P : ∀ ⦃α β : Type u⦄, Graph α β → Prop} (h : IsVertexExpensiveIn.{u} K P) :
    IsVertexExpensive.{u} K :=
  h.mono fun _ _ _ _ ↦ trivial

end VertexExpensive

/-! ### 2. Klyachko–Luneva Graph Representability Bound and Complete-Graph Attainment -/

section KlyachkoLunevaBound

variable {α β α' β' : Type*}

/-- **Klyachko–Luneva threshold construction on multigraphs**: for a finite pattern multigraph `K`
(`V(K).Finite`) and a finite `K`-hitting vertex set `X ⊆ V(Γ)`, the orbit-density threshold set
`PaperLib.MulAction.invariantHittingSet (Aut Γ) V(K).ncard X` is finite, is a symmetric
`K`-hitting vertex set in `Γ`, and has cardinality at most `X.ncard * V(K).ncard`. -/
theorem isSymVertexRepSet_invariantHittingSet {Γ : Graph α β} {K : Graph α' β'}
    (hK : V(K).Finite) {X : Set V(Γ)} (hX_fin : X.Finite) (hX : IsVertexRepSet Γ K X) :
    (PaperLib.MulAction.invariantHittingSet (Aut Γ) V(K).ncard X).Finite ∧
      IsSymVertexRepSet Γ K (PaperLib.MulAction.invariantHittingSet (Aut Γ) V(K).ncard X) ∧
      (PaperLib.MulAction.invariantHittingSet (Aut Γ) V(K).ncard X).ncard ≤
        X.ncard * V(K).ncard := by
  refine ⟨PaperLib.MulAction.finite_invariantHittingSet hX_fin V(K).ncard,
    ⟨PaperLib.MulAction.isInvariantSet_invariantHittingSet V(K).ncard X, ?_⟩,
    PaperLib.MulAction.ncard_invariantHittingSet_le hX_fin V(K).ncard⟩
  rw [isVertexRepSet_iff_isHittingSet] at hX ⊢
  exact PaperLib.MulAction.isHittingSet_invariantHittingSet_of_forall_ncard_le
    (isInvariantSet_isoSubgraphVertexFamily Γ K)
    (fun F hF ↦ (finite_and_ncard_eq_of_mem_isoSubgraphVertexFamily hK hF).1)
    (fun F hF ↦ (finite_and_ncard_eq_of_mem_isoSubgraphVertexFamily hK hF).2.le)
    hX_fin hX

/-- **Existential Klyachko–Luneva graph bound**: if `V(K)` is finite and `X ⊆ V(Γ)` is a finite
`K`-hitting vertex set in `Γ`, there exists a finite symmetric `K`-hitting vertex set `Y ⊆ V(Γ)`
satisfying `Y.ncard ≤ X.ncard * V(K).ncard`. -/
theorem exists_isSymVertexRepSet_ncard_le {Γ : Graph α β} {K : Graph α' β'}
    (hK : V(K).Finite) {X : Set V(Γ)} (hX_fin : X.Finite) (hX : IsVertexRepSet Γ K X) :
    ∃ Y : Set V(Γ), Y.Finite ∧ IsSymVertexRepSet Γ K Y ∧ Y.ncard ≤ X.ncard * V(K).ncard :=
  ⟨PaperLib.MulAction.invariantHittingSet (Aut Γ) V(K).ncard X,
    isSymVertexRepSet_invariantHittingSet hK hX_fin hX⟩

/-- **Klyachko–Luneva graph representability bound (under finite `vertexRep`)**: if `V(K)` is
finite and `PaperLib.Graph.vertexRep Γ K ≠ ⊤`, then
`PaperLib.Graph.symVertexRep Γ K ≤ PaperLib.Graph.vertexRep Γ K * V(K).encard`. -/
theorem symVertexRep_le_vertexRep_mul_encard_of_ne_top {Γ : Graph α β} {K : Graph α' β'}
    (hK : V(K).Finite) (hv : vertexRep Γ K ≠ ⊤) :
    symVertexRep Γ K ≤ vertexRep Γ K * V(K).encard := by
  obtain ⟨X, hX_fin, hX_min, hX_card⟩ := exists_isMinVertexRepSet_of_ne_top hv
  obtain ⟨hY_fin, hY_sym, hY_le⟩ := isSymVertexRepSet_invariantHittingSet hK hX_fin hX_min.1
  calc
    symVertexRep Γ K ≤
        (PaperLib.MulAction.invariantHittingSet (Aut Γ) V(K).ncard X).encard :=
      hY_sym.symVertexRep_le
    _ = ((PaperLib.MulAction.invariantHittingSet (Aut Γ) V(K).ncard X).ncard : ℕ∞) :=
      hY_fin.cast_ncard_eq.symm
    _ ≤ ((X.ncard * V(K).ncard : ℕ) : ℕ∞) := Nat.cast_le.mpr hY_le
    _ = (X.ncard : ℕ∞) * (V(K).ncard : ℕ∞) := Nat.cast_mul _ _
    _ = vertexRep Γ K * V(K).encard := by rw [hX_card, hK.cast_ncard_eq]

/-- **Klyachko–Luneva graph representability bound**: for every multigraph `Γ` and every nonempty
finite pattern multigraph `K`,
`PaperLib.Graph.symVertexRep Γ K ≤ PaperLib.Graph.vertexRep Γ K * V(K).encard` in `ℕ∞`. -/
theorem symVertexRep_le_vertexRep_mul_encard {Γ : Graph α β} {K : Graph α' β'}
    (hK : V(K).Finite) (hne : V(K).Nonempty) :
    symVertexRep Γ K ≤ vertexRep Γ K * V(K).encard := by
  by_cases hv : vertexRep Γ K = ⊤
  · have hK_ne : V(K).encard ≠ 0 := Set.encard_ne_zero.mpr hne
    rw [hv, ENat.top_mul hK_ne]
    exact le_top
  · exact symVertexRep_le_vertexRep_mul_encard_of_ne_top hK hv

/-- **Threshold attainment under equality**: if `V(K)` is finite,
`PaperLib.Graph.vertexRep Γ K ≠ ⊤`,
`PaperLib.Graph.symVertexRep Γ K = PaperLib.Graph.vertexRep Γ K * V(K).encard`, and `M` is any
minimal `K`-hitting vertex set in `Γ`, then `M` is finite,
`(PaperLib.MulAction.invariantHittingSet (Aut Γ) V(K).ncard M).ncard = M.ncard * V(K).ncard`, and
`PaperLib.MulAction.invariantHittingSet (Aut Γ) V(K).ncard M` is a minimal symmetric `K`-hitting
vertex set in `Γ`. -/
theorem isMinSymVertexRepSet_invariantHittingSet_of_eq {Γ : Graph α β} {K : Graph α' β'}
    (hK : V(K).Finite) (hv : vertexRep Γ K ≠ ⊤)
    (heq : symVertexRep Γ K = vertexRep Γ K * V(K).encard)
    {M : Set V(Γ)} (hM : IsMinVertexRepSet Γ K M) :
    M.Finite ∧
      (PaperLib.MulAction.invariantHittingSet (Aut Γ) V(K).ncard M).ncard =
        M.ncard * V(K).ncard ∧
      IsMinSymVertexRepSet Γ K
        (PaperLib.MulAction.invariantHittingSet (Aut Γ) V(K).ncard M) := by
  have hM_fin : M.Finite := Set.encard_ne_top_iff.mp (hM.2 ▸ hv)
  have hM_card : (M.ncard : ℕ∞) = vertexRep Γ K := hM_fin.cast_ncard_eq.trans hM.2
  let Y : Set V(Γ) := PaperLib.MulAction.invariantHittingSet (Aut Γ) V(K).ncard M
  obtain ⟨hY_fin, hY_sym, hY_le⟩ := isSymVertexRepSet_invariantHittingSet hK hM_fin hM.1
  have hmul_eq : ((M.ncard * V(K).ncard : ℕ) : ℕ∞) = symVertexRep Γ K := by
    rw [Nat.cast_mul, hM_card, hK.cast_ncard_eq, heq]
  have hY_ge : M.ncard * V(K).ncard ≤ Y.ncard := by
    apply Nat.cast_le (α := ℕ∞).mp
    rw [hmul_eq, hY_fin.cast_ncard_eq]
    exact hY_sym.symVertexRep_le
  have hY_ncard : Y.ncard = M.ncard * V(K).ncard := le_antisymm hY_le hY_ge
  refine ⟨hM_fin, hY_ncard, hY_sym, ?_⟩
  rw [← hY_fin.cast_ncard_eq, hY_ncard, hmul_eq]

/-- The complete simple graph `SimpleGraph.completeGraph W` on any type `W` is vertex-transitive as
a multigraph. -/
theorem isVertexTransitive_ofSimpleGraph_completeGraph (W : Type*) :
    IsVertexTransitive (_root_.Graph.ofSimpleGraph (SimpleGraph.completeGraph W)) := by
  classical
  rw [ofSimpleGraph_isVertexTransitive_iff]
  intro u v
  refine ⟨{ toEquiv := Equiv.swap u v, map_rel_iff' := ?_ }, Equiv.swap_apply_left u v⟩
  intro a b
  simp [(Equiv.swap u v).injective.ne_iff]

private lemma simple_ofSimpleGraph {W : Type*} (S : SimpleGraph W) :
    (_root_.Graph.ofSimpleGraph S).Simple where
  not_isLoopAt e x h := by
    rw [IsLoopAt, ofSimpleGraph_isLink] at h
    rcases h with ⟨rfl, hmem⟩
    exact S.loopless.irrefl x (S.mem_edgeSet.mp hmem)
  eq_of_isLink _ _ _ _ he hf := he.1.trans hf.1.symm

private lemma ofSimpleGraph_le_completeGraph {W : Type*} (S : SimpleGraph W) :
    _root_.Graph.ofSimpleGraph S ≤ _root_.Graph.ofSimpleGraph (SimpleGraph.completeGraph W) where
  vertexSet_mono := subset_rfl
  isLink_mono e x y h := by
    rw [ofSimpleGraph_isLink] at h ⊢
    rcases h with ⟨rfl, hmem⟩
    refine ⟨rfl, ?_⟩
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj]
    exact S.ne_of_adj (S.mem_edgeSet.mp hmem)

/-- On a nonempty finite vertex type `W`, every simple graph `S : SimpleGraph W` has ordinary
vertex representability `1` inside the complete graph `SimpleGraph.completeGraph W`. -/
theorem vertexRep_ofSimpleGraph_completeGraph {W : Type*} [Finite W] [Nonempty W]
    (S : SimpleGraph W) :
    vertexRep (_root_.Graph.ofSimpleGraph (SimpleGraph.completeGraph W))
      (_root_.Graph.ofSimpleGraph S) = 1 := by
  let _ : Fintype W := Fintype.ofFinite W
  let Kn := _root_.Graph.ofSimpleGraph (SimpleGraph.completeGraph W)
  let KS := _root_.Graph.ofSimpleGraph S
  have hpos : 0 < vertexRep Kn KS :=
    pos_vertexRep_iff.mpr ⟨KS, ofSimpleGraph_le_completeGraph S, ⟨Iso.refl KS⟩⟩
  have hone_le : (1 : ℕ∞) ≤ vertexRep Kn KS := Order.one_le_iff_pos.mpr hpos
  let w₀ : W := Classical.arbitrary W
  let X₀ : Set V(Kn) := {⟨w₀, trivial⟩}
  have hX₀ : IsVertexRepSet Kn KS X₀ := by
    intro H hH ⟨isoHK⟩
    have hVKn_fin : V(Kn).Finite := Set.toFinite V(Kn)
    have : V(H).Finite := hVKn_fin.subset hH.vertexSet_mono
    have hVH_card : V(H).ncard = Fintype.card W := by
      rw [← Nat.card_coe_set_eq, Nat.card_congr isoHK.vertexEquiv, Nat.card_coe_set_eq,
        vertexSet_ofSimpleGraph, Set.ncard_univ, Nat.card_eq_fintype_card]
    have hVKn_card : V(Kn).ncard = Fintype.card W := by
      rw [vertexSet_ofSimpleGraph, Set.ncard_univ, Nat.card_eq_fintype_card]
    have hVH_eq : V(H) = V(Kn) :=
      Set.eq_of_subset_of_ncard_le hH.vertexSet_mono (hVKn_card.trans hVH_card.symm).le hVKn_fin
    exact ⟨w₀, hVH_eq ▸ trivial, ⟨w₀, trivial⟩, Set.mem_singleton _, rfl⟩
  have hle_one : vertexRep Kn KS ≤ 1 :=
    hX₀.vertexRep_le.trans_eq (Set.encard_singleton _)
  exact le_antisymm hle_one hone_le

/-- On a nonempty finite vertex type `W`, every simple graph `S : SimpleGraph W` has symmetric
vertex representability `Fintype.card W` inside `SimpleGraph.completeGraph W`, attaining the
Klyachko–Luneva bound `1 * |W|`. -/
theorem symVertexRep_ofSimpleGraph_completeGraph {W : Type*} [Fintype W] [Nonempty W]
    (S : SimpleGraph W) :
    symVertexRep (_root_.Graph.ofSimpleGraph (SimpleGraph.completeGraph W))
      (_root_.Graph.ofSimpleGraph S) = Fintype.card W := by
  have hne : V(_root_.Graph.ofSimpleGraph S).Nonempty :=
    ⟨Classical.arbitrary W, trivial⟩
  rw [(isVertexTransitive_ofSimpleGraph_completeGraph W).symVertexRep_eq_encard
    ⟨_root_.Graph.ofSimpleGraph S, ofSimpleGraph_le_completeGraph S, ⟨Iso.refl _⟩⟩ hne,
    vertexSet_ofSimpleGraph, Set.encard_univ, ENat.card_eq_coe_fintype_card]

end KlyachkoLunevaBound

/-! ### 3. Disjoint Union, Connected-Component Additivity, and Connected Simple Expensiveness -/

section DisjointUnionAndAdditivity

variable {ι : Type*} {α : ι → Type*} {β : ι → Type*}

/-- The indexed disjoint union `PaperLib.Graph.sigma Γ` of a family
`Γ : ∀ i, Graph (α i) (β i)` of multigraphs, with ambient vertex type `Σ i, α i` and ambient
edge type `Σ i, β i`. -/
@[expose]
def sigma (Γ : ∀ i, Graph (α i) (β i)) : Graph (Σ i, α i) (Σ i, β i) where
  vertexSet := { v : Σ i, α i | v.2 ∈ V(Γ v.1) }
  edgeSet := { e : Σ i, β i | e.2 ∈ E(Γ e.1) }
  IsLink e x y :=
    ∃ (i : ι) (e₀ : β i) (x₀ y₀ : α i),
      e = ⟨i, e₀⟩ ∧ x = ⟨i, x₀⟩ ∧ y = ⟨i, y₀⟩ ∧ (Γ i).IsLink e₀ x₀ y₀
  isLink_symm _ _ :=
    ⟨fun _ _ ⟨i, e₀, x₀, y₀, he, hx, hy, h⟩ ↦ ⟨i, e₀, y₀, x₀, he, hy, hx, h.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro _ _ _ _ _ ⟨i, e₀, x₀, y₀, rfl, rfl, rfl, h₁⟩ ⟨j, e₁, u₀, v₀, he₂, rfl, rfl, h₂⟩
    cases he₂
    exact (h₁.left_eq_or_eq h₂).imp (congrArg (Sigma.mk i)) (congrArg (Sigma.mk i))
  edge_mem_iff_exists_isLink := by
    rintro ⟨i, e₀⟩
    refine ⟨fun he ↦ ?_, fun ⟨_, _, j, e₁, x₀, y₀, he, _, _, h⟩ ↦ ?_⟩
    · obtain ⟨x₀, y₀, h⟩ := (Γ i).exists_isLink_of_mem_edgeSet he
      exact ⟨⟨i, x₀⟩, ⟨i, y₀⟩, i, e₀, x₀, y₀, rfl, rfl, rfl, h⟩
    · cases he
      exact h.edge_mem
  left_mem_of_isLink := by
    rintro _ _ _ ⟨i, e₀, x₀, y₀, rfl, rfl, rfl, h⟩
    exact h.left_mem

/-- The vertex set of `PaperLib.Graph.sigma Γ` consists of pairs `⟨i, x⟩` with `x ∈ V(Γ i)`. -/
@[simp, grind =]
theorem vertexSet_sigma (Γ : ∀ i, Graph (α i) (β i)) :
    V(sigma Γ) = { v : Σ i, α i | v.2 ∈ V(Γ v.1) } := (rfl)

/-- The edge set of `PaperLib.Graph.sigma Γ` consists of pairs `⟨i, e⟩` with `e ∈ E(Γ i)`. -/
@[simp, grind =]
theorem edgeSet_sigma (Γ : ∀ i, Graph (α i) (β i)) :
    E(sigma Γ) = { e : Σ i, β i | e.2 ∈ E(Γ e.1) } := (rfl)

/-- Within the same summand `i`, links of `PaperLib.Graph.sigma Γ` coincide with links of
`Γ i`. -/
@[simp, grind =]
theorem sigma_isLink_mk {Γ : ∀ i, Graph (α i) (β i)} {i : ι} (e : β i) (x y : α i) :
    (sigma Γ).IsLink ⟨i, e⟩ ⟨i, x⟩ ⟨i, y⟩ ↔ (Γ i).IsLink e x y := by
  refine ⟨?_, fun h ↦ ⟨i, e, x, y, rfl, rfl, rfl, h⟩⟩
  rintro ⟨j, e₀, x₀, y₀, he, hx, hy, h⟩
  cases he; cases hx; cases hy
  exact h

/-- If every summand `Γ i` is simple, then `PaperLib.Graph.sigma Γ` is simple. -/
instance instSimpleSigma {Γ : ∀ i, Graph (α i) (β i)} [hS : ∀ i, (Γ i).Simple] :
    (sigma Γ).Simple where
  not_isLoopAt := by
    rintro _ _ ⟨i, e₀, x₀, _, rfl, rfl, hy, h⟩
    cases hy
    exact (Γ i).not_isLoopAt e₀ x₀ h
  eq_of_isLink := by
    rintro _ _ _ _ ⟨i, e₀, x₀, y₀, rfl, rfl, rfl, h₁⟩ ⟨j, e₁, u₀, v₀, rfl, hx, hy, h₂⟩
    cases hx; cases hy
    exact congrArg (Sigma.mk i) (h₁.eq h₂)

/-- Canonical equivalence between actual vertices of `PaperLib.Graph.sigma Γ` and the dependent
sum `Σ i, V(Γ i)`. -/
@[expose]
def sigmaVertexEquiv (Γ : ∀ i, Graph (α i) (β i)) :
    V(sigma Γ) ≃ Σ i, V(Γ i) where
  toFun v := ⟨v.1.1, ⟨v.1.2, v.2⟩⟩
  invFun p := ⟨⟨p.1, p.2.1⟩, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical equivalence between actual edges of `PaperLib.Graph.sigma Γ` and the dependent sum
`Σ i, E(Γ i)`. -/
@[expose]
def sigmaEdgeEquiv (Γ : ∀ i, Graph (α i) (β i)) :
    E(sigma Γ) ≃ Σ i, E(Γ i) where
  toFun e := ⟨e.1.1, ⟨e.1.2, e.2⟩⟩
  invFun p := ⟨⟨p.1, p.2.1⟩, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Componentwise isomorphisms `(Γ i).Iso (Γ' i)` induce an isomorphism of disjoint unions
`(PaperLib.Graph.sigma Γ).Iso (PaperLib.Graph.sigma Γ')`. -/
@[expose]
def Iso.sigmaCongrRight {α' : ι → Type*} {β' : ι → Type*}
    {Γ : ∀ i, Graph (α i) (β i)} {Γ' : ∀ i, Graph (α' i) (β' i)}
    (ψ : ∀ i, (Γ i).Iso (Γ' i)) :
    (sigma Γ).Iso (sigma Γ') where
  vertexEquiv :=
    (sigmaVertexEquiv Γ).trans
      ((Equiv.sigmaCongrRight fun i ↦ (ψ i).vertexEquiv).trans (sigmaVertexEquiv Γ').symm)
  edgeEquiv :=
    (sigmaEdgeEquiv Γ).trans
      ((Equiv.sigmaCongrRight fun i ↦ (ψ i).edgeEquiv).trans (sigmaEdgeEquiv Γ').symm)
  map_isLink_iff := by
    rintro ⟨⟨i_e, e₀⟩, he₀⟩ ⟨⟨i_x, x₀⟩, hx₀⟩ ⟨⟨i_y, y₀⟩, hy₀⟩
    dsimp only [sigmaVertexEquiv, sigmaEdgeEquiv, Equiv.trans_apply, Equiv.coe_fn_mk,
      Equiv.coe_fn_symm_mk, Equiv.sigmaCongrRight_apply]
    constructor
    · rintro ⟨k, ek, xk, yk, he, hx, hy, hk⟩
      cases he; cases hx; cases hy
      exact ⟨_, _, _, _, rfl, rfl, rfl,
        ((ψ _).map_isLink_iff ⟨e₀, he₀⟩ ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩).mp hk⟩
    · rintro ⟨k, ek, xk, yk, he, hx, hy, hk⟩
      cases he; cases hx; cases hy
      exact ⟨_, _, _, _, rfl, rfl, rfl,
        ((ψ _).map_isLink_iff _ _ _).mpr hk⟩

/-- Action of `PaperLib.Graph.Iso.sigmaCongrRight ψ` on actual vertices in summand `i`. -/
@[simp, grind =]
theorem Iso.sigmaCongrRight_vertexEquiv_mk {α' : ι → Type*} {β' : ι → Type*}
    {Γ : ∀ i, Graph (α i) (β i)} {Γ' : ∀ i, Graph (α' i) (β' i)}
    (ψ : ∀ i, (Γ i).Iso (Γ' i)) {i : ι} (x : V(Γ i)) :
    (Iso.sigmaCongrRight ψ).vertexEquiv ⟨⟨i, x.1⟩, x.2⟩ =
      ⟨⟨i, ((ψ i).vertexEquiv x).1⟩, ((ψ i).vertexEquiv x).2⟩ := rfl

private abbrev sigmaFiberSet (Γ : ∀ i, Graph (α i) (β i)) (i : ι) : Set (Σ j, α j) :=
  { v : Σ j, α j | v.1 = i ∧ v.2 ∈ V(Γ v.1) }

private abbrev sigmaFiberGraph (Γ : ∀ i, Graph (α i) (β i)) (i : ι) :
    Graph (Σ j, α j) (Σ j, β j) :=
  (sigma Γ).induce (sigmaFiberSet Γ i)

private lemma sigmaFiberGraph_isClosedSubgraph (Γ : ∀ i, Graph (α i) (β i)) (i : ι) :
    sigmaFiberGraph Γ i ≤c sigma Γ := by
  refine IsClosedSubgraph.mk' ((sigma Γ).induce_le fun _ hv ↦ hv.2) ?_
  rintro _ _ ⟨_, k, e₀, x₀, y₀, rfl, rfl, rfl, hk⟩ ⟨rfl, _⟩
  exact ⟨⟨k, x₀⟩, ⟨k, y₀⟩, ⟨k, e₀, x₀, y₀, rfl, rfl, rfl, hk⟩,
    ⟨rfl, hk.left_mem⟩, ⟨rfl, hk.right_mem⟩⟩

private lemma edge_mem_sigmaFiberGraph_iff {Γ : ∀ i, Graph (α i) (β i)} {i j : ι} {e₀ : β j} :
    (⟨j, e₀⟩ : Σ k, β k) ∈ E(sigmaFiberGraph Γ i) ↔ j = i ∧ e₀ ∈ E(Γ j) := by
  constructor
  · rintro ⟨_, _, ⟨k, ek, xk, yk, he, rfl, rfl, hk⟩, ⟨rfl, _⟩, _⟩
    cases he
    exact ⟨rfl, hk.edge_mem⟩
  · rintro ⟨rfl, he₀⟩
    obtain ⟨x₀, y₀, hk⟩ := (Γ j).exists_isLink_of_mem_edgeSet he₀
    exact ⟨⟨j, x₀⟩, ⟨j, y₀⟩, ⟨j, e₀, x₀, y₀, rfl, rfl, rfl, hk⟩,
      ⟨rfl, hk.left_mem⟩, ⟨rfl, hk.right_mem⟩⟩

private noncomputable def sigmaFiberIso (Γ : ∀ i, Graph (α i) (β i)) (i : ι) :
    (Γ i).Iso (sigmaFiberGraph Γ i) where
  vertexEquiv := Equiv.ofBijective
    (fun x ↦ ⟨⟨i, x.1⟩, rfl, x.2⟩)
    ⟨fun x y h ↦ Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2),
     by rintro ⟨⟨j, x₀⟩, rfl, hx₀⟩; exact ⟨⟨x₀, hx₀⟩, rfl⟩⟩
  edgeEquiv := Equiv.ofBijective
    (fun e ↦ ⟨⟨i, e.1⟩, edge_mem_sigmaFiberGraph_iff.mpr ⟨rfl, e.2⟩⟩)
    ⟨fun e₁ e₂ h ↦ Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2),
     by
       rintro ⟨⟨j, e₀⟩, he⟩
       obtain ⟨rfl, he₀⟩ := edge_mem_sigmaFiberGraph_iff.mp he
       exact ⟨⟨e₀, he₀⟩, rfl⟩⟩
  map_isLink_iff e x y := by
    change (sigmaFiberGraph Γ i).IsLink ⟨i, e.1⟩ ⟨i, x.1⟩ ⟨i, y.1⟩ ↔ (Γ i).IsLink e.1 x.1 y.1
    rw [induce_isLink, sigma_isLink_mk]
    exact and_iff_left ⟨⟨rfl, x.2⟩, ⟨rfl, y.2⟩⟩

@[simp]
private lemma sigmaFiberIso_vertexEquiv_apply (Γ : ∀ i, Graph (α i) (β i)) (i : ι)
    (x : V(Γ i)) : (sigmaFiberIso Γ i).vertexEquiv x = ⟨⟨i, x.1⟩, rfl, x.2⟩ := rfl

private lemma iso_connected {α₁ β₁ α₂ β₂ : Type*} {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    (f : G₁.Iso G₂) (hG₁ : G₁.Connected) : G₂.Connected := by
  rw [connected_iff_isConnectedComponentOf_self] at hG₁ ⊢
  have hEq : Iso.mapSubgraph f G₁ le_rfl = G₂ :=
    (Compatible.of_le (Iso.mapSubgraph_le f le_rfl)).ext
      (Set.Subset.antisymm (f.mapVertexSet_subset_vertexSet _) fun y hy ↦
        (f.mem_mapVertexSet_iff V(G₁) ⟨y, hy⟩).mpr (f.vertexEquiv.symm ⟨y, hy⟩).2)
      (Set.Subset.antisymm (f.mapEdgeSet_subset_edgeSet _) fun e he ↦
        (f.mem_mapEdgeSet_iff E(G₁) ⟨e, he⟩).mpr (f.edgeEquiv.symm ⟨e, he⟩).2)
  have hC := Iso.mapSubgraph_isConnectedComponentOf f hG₁
  rwa [hEq] at hC

private lemma exists_le_sigmaFiberGraph_of_connected {Γ : ∀ i, Graph (α i) (β i)}
    {H : Graph (Σ i, α i) (Σ i, β i)} (hH : H ≤ sigma Γ) (hconn : H.Connected) :
    ∃ i : ι, H ≤ sigmaFiberGraph Γ i := by
  obtain ⟨⟨i, x₀⟩, hx₀⟩ := hconn.nonempty
  let H_i := H.induce { v ∈ V(H) | v.1 = i }
  have hHi_closed : H_i ≤c H := by
    refine IsClosedSubgraph.mk' (H.induce_le fun _ hv ↦ hv.1) ?_
    rintro e u ⟨w, hlink⟩ ⟨huH, rfl⟩
    obtain ⟨k, ek, uk, wk, rfl, rfl, rfl, _⟩ := hlink.mono hH
    exact ⟨⟨k, uk⟩, ⟨k, wk⟩, hlink, ⟨huH, rfl⟩, ⟨hlink.right_mem, rfl⟩⟩
  have hHi_eq : H_i = H := hconn.ext_of_isClosedSubgraph hHi_closed ⟨⟨i, x₀⟩, hx₀, rfl⟩
  refine ⟨i, (sigmaFiberGraph_isClosedSubgraph Γ i).isInducedSubgraph.le_of_le_subset hH ?_⟩
  intro v hv
  have hv' : v ∈ V(H_i) := hHi_eq ▸ hv
  exact ⟨hv'.2, hH.vertexSet_mono hv⟩

private lemma encard_biUnion_finset {κ U : Type*} (s : Finset κ) {f : κ → Set U}
    (hdisj : (s : Set κ).PairwiseDisjoint f) :
    (⋃ i ∈ s, f i).encard = ∑ i ∈ s, (f i).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hdisj_at : Disjoint (f a) (⋃ i ∈ t, f i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦
        hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi)
          (fun h ↦ hat (h ▸ hi))
    rw [Finset.set_biUnion_insert, Set.encard_union_eq hdisj_at,
      ih (hdisj.subset (Finset.subset_insert a t)), Finset.sum_insert hat]

private abbrev sigmaFiberPullback {Γ : ∀ i, Graph (α i) (β i)}
    (X : Set V(sigma Γ)) (i : ι) : Set V(Γ i) :=
  { x : V(Γ i) | (⟨⟨i, x.1⟩, x.2⟩ : V(sigma Γ)) ∈ X }

private lemma encard_eq_sum_sigmaFiberPullback [Fintype ι] {Γ : ∀ i, Graph (α i) (β i)}
    (X : Set V(sigma Γ)) :
    X.encard = ∑ i : ι, (sigmaFiberPullback X i).encard := by
  let emb : ∀ i, V(Γ i) → V(sigma Γ) := fun i x ↦ ⟨⟨i, x.1⟩, x.2⟩
  have hemb_inj : ∀ i, Function.Injective (emb i) := fun i x y h ↦
    Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2)
  have hX_eq : X = ⋃ i ∈ (Finset.univ : Finset ι), emb i '' sigmaFiberPullback X i := by
    ext ⟨⟨i, a⟩, ha⟩
    constructor
    · intro h
      exact Set.mem_biUnion (Finset.mem_univ i) ⟨⟨a, ha⟩, h, rfl⟩
    · intro h
      obtain ⟨j, -, ⟨b, hb⟩, hmem, heq⟩ := Set.mem_iUnion₂.mp h
      have hij : (⟨j, b⟩ : Σ k, α k) = ⟨i, a⟩ := congrArg Subtype.val heq
      cases hij
      exact hmem
  have hdisj :
      ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
        (fun i ↦ emb i '' sigmaFiberPullback X i) := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, hxy⟩
    exact hij (Sigma.mk.inj_iff.mp (congrArg Subtype.val hxy)).1.symm
  conv_lhs => rw [hX_eq]
  rw [encard_biUnion_finset Finset.univ hdisj]
  exact Finset.sum_congr rfl fun i _ ↦ (hemb_inj i).encard_image _

private lemma isVertexRepSet_sigma_iff {α' β' : Type*} {Γ : ∀ i, Graph (α i) (β i)}
    {K : Graph α' β'} (hK : K.Connected) {X : Set V(sigma Γ)} :
    IsVertexRepSet (sigma Γ) K X ↔ ∀ i, IsVertexRepSet (Γ i) K (sigmaFiberPullback X i) := by
  constructor
  · intro hX i H₀ hH₀ ⟨iso₀⟩
    let f := sigmaFiberIso Γ i
    let H₁ := Iso.mapSubgraph f H₀ hH₀
    have hH₁_le : H₁ ≤ sigma Γ :=
      (Iso.mapSubgraph_le f hH₀).trans (sigmaFiberGraph_isClosedSubgraph Γ i).le
    have hIso₁ : Nonempty (H₁.Iso K) := ⟨(Iso.restrictSubgraph f hH₀).symm.trans iso₀⟩
    obtain ⟨_, hvH₁, ⟨⟨j, a⟩, ha⟩, hxX, rfl⟩ := hX hH₁_le hIso₁
    have hj_mem : (⟨j, a⟩ : Σ k, α k) ∈ sigmaFiberSet Γ i :=
      (Iso.mapSubgraph_le f hH₀).vertexSet_mono hvH₁
    have hj_eq : j = i := hj_mem.1
    subst hj_eq
    have haH₀ : a ∈ V(H₀) := by
      have hmem := (f.mem_mapVertexSet_iff V(H₀) ⟨⟨j, a⟩, rfl, ha⟩).mp hvH₁
      have hsymm : f.vertexEquiv.symm ⟨⟨j, a⟩, rfl, ha⟩ = ⟨a, ha⟩ :=
        f.vertexEquiv.injective (by simp [f])
      rwa [hsymm] at hmem
    exact ⟨a, haH₀, ⟨a, ha⟩, hxX, rfl⟩
  · intro hXi H hH ⟨isoHK⟩
    obtain ⟨i, hHi⟩ := exists_le_sigmaFiberGraph_of_connected hH (iso_connected isoHK.symm hK)
    let g := (sigmaFiberIso Γ i).symm
    let H₀ := Iso.mapSubgraph g H hHi
    have hIso₀ : Nonempty (H₀.Iso K) := ⟨(Iso.restrictSubgraph g hHi).symm.trans isoHK⟩
    obtain ⟨_, hvH₀, x, hxX, rfl⟩ := hXi i (Iso.mapSubgraph_le g hHi) hIso₀
    have hxH : (⟨i, x.1⟩ : Σ k, α k) ∈ V(H) := by
      have hmem := (g.mem_mapVertexSet_iff V(H) x).mp hvH₀
      have hsymm : g.vertexEquiv.symm x = (sigmaFiberIso Γ i).vertexEquiv x := by simp [g]
      rw [hsymm, sigmaFiberIso_vertexEquiv_apply] at hmem
      exact hmem
    exact ⟨⟨i, x.1⟩, hxH, ⟨⟨i, x.1⟩, x.2⟩, hxX, rfl⟩

/-- **Indexed disjoint-union additivity of `PaperLib.Graph.vertexRep`**: for a finite index type
`ι` and any connected pattern multigraph `K`,
`PaperLib.Graph.vertexRep (PaperLib.Graph.sigma Γ) K = ∑ i, PaperLib.Graph.vertexRep (Γ i) K`. -/
theorem vertexRep_sigma {α' β' : Type*} [Fintype ι] (Γ : ∀ i, Graph (α i) (β i))
    {K : Graph α' β'} (hK : K.Connected) :
    vertexRep (sigma Γ) K = ∑ i, vertexRep (Γ i) K := by
  apply le_antisymm
  · by_cases htop : ∃ i : ι, vertexRep (Γ i) K = ⊤
    · obtain ⟨i, hi⟩ := htop
      have hsum_top : (∑ j : ι, vertexRep (Γ j) K) = ⊤ :=
        top_unique
          (hi ▸ Finset.single_le_sum (f := fun j ↦ vertexRep (Γ j) K)
            (fun _ _ ↦ zero_le) (Finset.mem_univ i))
      exact hsum_top ▸ le_top
    · push Not at htop
      choose X_i _ hXi_min _ using fun i ↦ exists_isMinVertexRepSet_of_ne_top (htop i)
      let X : Set V(sigma Γ) := { v | (⟨v.1.2, v.2⟩ : V(Γ v.1.1)) ∈ X_i v.1.1 }
      have hpull : ∀ i, sigmaFiberPullback X i = X_i i := fun _ ↦ rfl
      have hX_rep : IsVertexRepSet (sigma Γ) K X :=
        (isVertexRepSet_sigma_iff hK).mpr fun i ↦ (hpull i).symm ▸ (hXi_min i).1
      refine hX_rep.vertexRep_le.trans_eq ?_
      rw [encard_eq_sum_sigmaFiberPullback X]
      exact Finset.sum_congr rfl fun i _ ↦ (hpull i) ▸ (hXi_min i).2
  · refine le_vertexRep_iff.mpr fun X hX ↦ ?_
    rw [encard_eq_sum_sigmaFiberPullback X]
    have hXi := (isVertexRepSet_sigma_iff hK).mp hX
    exact Finset.sum_le_sum fun i _ ↦ (hXi i).vertexRep_le

private lemma aut_sigma_maps_fiber {Γ : ∀ i, Graph (α i) (β i)} (hΓ : ∀ i, (Γ i).Connected)
    (Φ : Aut (sigma Γ)) (j : ι) :
    ∃ (ℓ : ι) (β_iso : (Γ j).Iso (Γ ℓ)),
      ∀ x : V(Γ j),
        (Φ • (⟨⟨j, x.1⟩, x.2⟩ : V(sigma Γ)) : V(sigma Γ)) =
          ⟨⟨ℓ, (β_iso.vertexEquiv x).1⟩, (β_iso.vertexEquiv x).2⟩ := by
  let Gj := sigmaFiberGraph Γ j
  have hGj_le : Gj ≤ sigma Γ := (sigmaFiberGraph_isClosedSubgraph Γ j).le
  have hGj_conn : Gj.Connected := iso_connected (sigmaFiberIso Γ j) (hΓ j)
  let H := Iso.mapSubgraph Φ Gj hGj_le
  have hH_closed : H ≤c sigma Γ :=
    Iso.mapSubgraph_isClosedSubgraph Φ (sigmaFiberGraph_isClosedSubgraph Γ j)
  have hH_conn : H.Connected := iso_connected (Iso.restrictSubgraph Φ hGj_le) hGj_conn
  obtain ⟨ℓ, hH_le⟩ := exists_le_sigmaFiberGraph_of_connected hH_closed.le hH_conn
  have hGℓ_conn : (sigmaFiberGraph Γ ℓ).Connected := iso_connected (sigmaFiberIso Γ ℓ) (hΓ ℓ)
  have hH_eq : H = sigmaFiberGraph Γ ℓ :=
    hGℓ_conn.ext_of_isClosedSubgraph
      (hH_closed.anti_right hH_le (sigmaFiberGraph_isClosedSubgraph Γ ℓ).le) hH_conn.nonempty
  let β_iso : (Γ j).Iso (Γ ℓ) :=
    (sigmaFiberIso Γ j).trans
      ((Iso.copyRight (Iso.restrictSubgraph Φ hGj_le) hH_eq).trans (sigmaFiberIso Γ ℓ).symm)
  refine ⟨ℓ, β_iso, fun x ↦ ?_⟩
  apply Subtype.ext
  have hval :
      (((sigmaFiberIso Γ ℓ).vertexEquiv (β_iso.vertexEquiv x)) : Σ k, α k) =
        ((Φ.vertexEquiv ⟨⟨j, x.1⟩, x.2⟩) : Σ k, α k) := by
    simp [β_iso]
  exact hval.symm

/-- **Indexed disjoint-union additivity of `PaperLib.Graph.symVertexRep`**: for a finite family
`Γ` of connected multigraphs and any connected pattern multigraph `K`,
`PaperLib.Graph.symVertexRep (PaperLib.Graph.sigma Γ) K =
  ∑ i, PaperLib.Graph.symVertexRep (Γ i) K`. -/
theorem symVertexRep_sigma {α' β' : Type*} [Fintype ι] {Γ : ∀ i, Graph (α i) (β i)}
    (hΓ : ∀ i, (Γ i).Connected) {K : Graph α' β'} (hK : K.Connected) :
    symVertexRep (sigma Γ) K = ∑ i, symVertexRep (Γ i) K := by
  classical
  apply le_antisymm
  · by_cases htop : ∃ i : ι, symVertexRep (Γ i) K = ⊤
    · obtain ⟨i, hi⟩ := htop
      have hsum_top : (∑ j : ι, symVertexRep (Γ j) K) = ⊤ :=
        top_unique
          (hi ▸ Finset.single_le_sum (f := fun j ↦ symVertexRep (Γ j) K)
            (fun _ _ ↦ zero_le) (Finset.mem_univ i))
      exact hsum_top ▸ le_top
    · push Not at htop
      choose W₀ _ hW₀_min _ using fun i ↦ exists_isMinSymVertexRepSet_of_ne_top (htop i)
      let sR : Setoid ι :=
        { r := fun i j ↦ Nonempty ((Γ i).Iso (Γ j))
          iseqv := ⟨fun i ↦ ⟨Iso.refl (Γ i)⟩, fun ⟨f⟩ ↦ ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ ↦ ⟨f.trans g⟩⟩ }
      have hout : ∀ j : ι, Nonempty ((Γ (Quotient.out (Quotient.mk sR j))).Iso (Γ j)) :=
        fun j ↦ Quotient.exact (Quotient.out_eq (Quotient.mk sR j))
      let α_iso : ∀ j : ι, (Γ (Quotient.out (Quotient.mk sR j))).Iso (Γ j) :=
        fun j ↦ (hout j).some
      let Z : ∀ j, Set V(Γ j) :=
        fun j ↦ (α_iso j).vertexEquiv '' W₀ (Quotient.out (Quotient.mk sR j))
      have h_indep : ∀ {i₁ i₂ j ℓ : ι}, i₁ = i₂ → ∀ (f₁ : (Γ i₁).Iso (Γ j))
          (f₂ : (Γ i₂).Iso (Γ ℓ)) (β_iso : (Γ j).Iso (Γ ℓ)),
          β_iso.vertexEquiv '' (f₁.vertexEquiv '' W₀ i₁) = f₂.vertexEquiv '' W₀ i₂ := by
        rintro i₁ i₂ j ℓ rfl f₁ f₂ β_iso
        rw [← Set.image_comp]
        have hcomp :
            (β_iso.vertexEquiv ∘ f₁.vertexEquiv) = (f₁.trans β_iso).vertexEquiv := by
          ext u; simp
        rw [hcomp]
        exact Iso.image_vertexEquiv_eq_of_isInvariantSet (f₁.trans β_iso) f₂ (hW₀_min i₁).1.1
      have hZ_equiv : ∀ (j ℓ : ι) (β_iso : (Γ j).Iso (Γ ℓ)),
          β_iso.vertexEquiv '' Z j = Z ℓ := fun j ℓ β_iso ↦
        h_indep (congrArg Quotient.out (Quotient.sound (s := sR) ⟨β_iso⟩))
          (α_iso j) (α_iso ℓ) β_iso
      let Y : Set V(sigma Γ) := { v | (⟨v.1.2, v.2⟩ : V(Γ v.1.1)) ∈ Z v.1.1 }
      have hpull : ∀ j, sigmaFiberPullback Y j = Z j := fun _ ↦ rfl
      have hY_rep : IsVertexRepSet (sigma Γ) K Y :=
        (isVertexRepSet_sigma_iff hK).mpr fun j ↦
          (hpull j).symm ▸ Iso.isVertexRepSet_image_vertexEquiv (α_iso j) (hW₀_min _).1.2
      have hY_inv : PaperLib.MulAction.IsInvariantSet (Aut (sigma Γ)) Y := by
        rw [PaperLib.MulAction.isInvariantSet_iff]
        rintro Φ ⟨⟨j, a⟩, ha⟩ hvY
        obtain ⟨ℓ, β_iso, hΦ⟩ := aut_sigma_maps_fiber hΓ Φ j
        rw [hΦ ⟨a, ha⟩]
        change β_iso.vertexEquiv ⟨a, ha⟩ ∈ Z ℓ
        rw [← hZ_equiv j ℓ β_iso]
        exact ⟨⟨a, ha⟩, hvY, rfl⟩
      refine (IsSymVertexRepSet.symVertexRep_le ⟨hY_inv, hY_rep⟩).trans_eq ?_
      rw [encard_eq_sum_sigmaFiberPullback Y]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hpull j, (α_iso j).vertexEquiv.injective.encard_image, (hW₀_min _).2]
      exact Iso.symVertexRep_eq (α_iso j) K
  · refine le_symVertexRep_iff.mpr fun Y hY ↦ ?_
    rw [encard_eq_sum_sigmaFiberPullback Y]
    have hYi_rep := (isVertexRepSet_sigma_iff hK).mp hY.2
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hYi_inv : PaperLib.MulAction.IsInvariantSet (Aut (Γ i)) (sigmaFiberPullback Y i) := by
      rw [PaperLib.MulAction.isInvariantSet_iff]
      intro φ x hx
      let ψ : ∀ j, (Γ j).Iso (Γ j) := fun j ↦ if h : j = i then h ▸ φ else Iso.refl (Γ j)
      let Φ : Aut (sigma Γ) := Iso.sigmaCongrRight ψ
      have hΦx : Φ • (⟨⟨i, x.1⟩, x.2⟩ : V(sigma Γ)) = ⟨⟨i, (φ • x).1⟩, (φ • x).2⟩ := by
        rw [Aut.smul_vertex_def, Iso.sigmaCongrRight_vertexEquiv_mk]
        simp [ψ, Aut.smul_vertex_def]
      have hmem : Φ • (⟨⟨i, x.1⟩, x.2⟩ : V(sigma Γ)) ∈ Y := hY.1 Φ hx
      rwa [hΦx] at hmem
    exact IsSymVertexRepSet.symVertexRep_le ⟨hYi_inv, hYi_rep i⟩

/-- **Finite-set cardinality additivity for minimal symmetric hitting sets**: if `Γ` is a finite
family of connected multigraphs, `K` is connected, each `M_i i` is a finite minimal symmetric
`K`-hitting vertex set in `Γ i`, and `M` is a finite minimal symmetric `K`-hitting vertex set in
`PaperLib.Graph.sigma Γ`, then `M.ncard = ∑ i, (M_i i).ncard`. -/
theorem ncard_minSymVertexRepSet_sigma_eq_sum {α' β' : Type*} [Fintype ι]
    {Γ : ∀ i, Graph (α i) (β i)} (hΓ : ∀ i, (Γ i).Connected)
    {K : Graph α' β'} (hK : K.Connected)
    {M_i : ∀ i, Set V(Γ i)} (hMi_fin : ∀ i, (M_i i).Finite)
    (hMi : ∀ i, IsMinSymVertexRepSet (Γ i) K (M_i i))
    {M : Set V(sigma Γ)} (hM_fin : M.Finite)
    (hM : IsMinSymVertexRepSet (sigma Γ) K M) :
    M.ncard = ∑ i, (M_i i).ncard := by
  apply Nat.cast_injective (R := ℕ∞)
  have hcast : (((∑ i, (M_i i).ncard) : ℕ) : ℕ∞) = ∑ i, ((M_i i).ncard : ℕ∞) := by
    classical
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add, ih]
  rw [hM_fin.cast_ncard_eq, hM.2, symVertexRep_sigma hΓ hK, hcast]
  exact Finset.sum_congr rfl fun i _ ↦ (hMi i).2.symm.trans (hMi_fin i).cast_ncard_eq.symm

/-- Canonical multigraph isomorphism between the disjoint union of the connected components of any
multigraph `Δ` and `Δ` itself. -/
noncomputable def sigmaConnectedComponentIso {α₀ β₀ : Type*} (Δ : Graph α₀ β₀) :
    (sigma (fun C : Δ.ConnectedComponent ↦ C.val)).Iso Δ where
  vertexEquiv := Equiv.ofBijective
    (fun v ↦ ⟨v.1.2, v.1.1.property.le.vertexSet_mono v.2⟩)
    ⟨by
       rintro ⟨⟨C₁, x₁⟩, hx₁⟩ ⟨⟨C₂, x₂⟩, hx₂⟩ h
       have hx_eq : x₁ = x₂ := congrArg Subtype.val h
       subst hx_eq
       have hC_eq : C₁ = C₂ := ConnectedComponent.eq_of_mem_of_mem hx₁ hx₂
       subst hC_eq
       rfl,
     fun u ↦ ⟨⟨⟨Δ.connectedComponentOf u.1 u.2, u.1⟩,
       Δ.mem_vertexSet_connectedComponentOf_self u.2⟩, rfl⟩⟩
  edgeEquiv := Equiv.ofBijective
    (fun e ↦ ⟨e.1.2, e.1.1.property.le.edgeSet_mono e.2⟩)
    ⟨by
       rintro ⟨⟨C₁, e₁⟩, he₁⟩ ⟨⟨C₂, e₂⟩, he₂⟩ h
       have he_eq : e₁ = e₂ := congrArg Subtype.val h
       subst he_eq
       obtain ⟨x, y, hxy⟩ := C₁.val.exists_isLink_of_mem_edgeSet he₁
       have hxy₂ : C₂.val.IsLink e₁ x y :=
         (C₂.property.le.isLink_iff he₂).mpr (hxy.mono C₁.property.le)
       have hC_eq : C₁ = C₂ := ConnectedComponent.eq_of_mem_of_mem hxy.left_mem hxy₂.left_mem
       subst hC_eq
       rfl,
     fun e ↦ by
       obtain ⟨x, y, hxy⟩ := Δ.exists_isLink_of_mem_edgeSet e.2
       let C := Δ.connectedComponentOf x hxy.left_mem
       have heC : e.1 ∈ E(C.val) :=
         C.property.isClosedSubgraph.closed hxy.inc_left
           (Δ.mem_vertexSet_connectedComponentOf_self hxy.left_mem)
       exact ⟨⟨⟨C, e.1⟩, heC⟩, rfl⟩⟩
  map_isLink_iff := by
    rintro ⟨⟨C_e, e₀⟩, he₀⟩ ⟨⟨C_x, x₀⟩, hx₀⟩ ⟨⟨C_y, y₀⟩, hy₀⟩
    change Δ.IsLink e₀ x₀ y₀ ↔
      (sigma (fun C : Δ.ConnectedComponent ↦ C.val)).IsLink ⟨C_e, e₀⟩ ⟨C_x, x₀⟩ ⟨C_y, y₀⟩
    constructor
    · intro hlink
      have hx₀' : x₀ ∈ V(C_x.val) := hx₀
      have hlink_Cx : C_x.val.IsLink e₀ x₀ y₀ :=
        (IsClosedSubgraph.isLink_congr hx₀' C_x.property.isClosedSubgraph).mpr hlink
      have hCy : C_x = C_y := ConnectedComponent.eq_of_mem_of_mem hlink_Cx.right_mem hy₀
      have hlink_Ce : C_e.val.IsLink e₀ x₀ y₀ := (C_e.property.le.isLink_iff he₀).mpr hlink
      have hCe : C_e = C_x := ConnectedComponent.eq_of_mem_of_mem hlink_Ce.left_mem hx₀
      subst hCe; subst hCy
      exact ⟨C_e, e₀, x₀, y₀, rfl, rfl, rfl, hlink_Cx⟩
    · rintro ⟨C, e₁, x₁, y₁, he, hx, hy, hC⟩
      cases he; cases hx; cases hy
      exact hC.mono C_e.property.le

/-- **Connected-component additivity of `PaperLib.Graph.vertexRep`**: for any multigraph `Δ` with
`[Fintype Δ.ConnectedComponent]` and any connected pattern multigraph `K`,
`PaperLib.Graph.vertexRep Δ K = ∑ C : Δ.ConnectedComponent, PaperLib.Graph.vertexRep C.val K`. -/
theorem vertexRep_eq_sum_connectedComponent {α₀ β₀ α' β' : Type*} (Δ : Graph α₀ β₀)
    [Fintype Δ.ConnectedComponent] {K : Graph α' β'} (hK : K.Connected) :
    vertexRep Δ K = ∑ C : Δ.ConnectedComponent, vertexRep C.val K :=
  (Iso.vertexRep_eq (sigmaConnectedComponentIso Δ).symm K).trans
    (vertexRep_sigma (fun C : Δ.ConnectedComponent ↦ C.val) hK)

/-- **Connected-component additivity of `PaperLib.Graph.symVertexRep`**: for any multigraph `Δ`
with `[Fintype Δ.ConnectedComponent]` and any connected pattern multigraph `K`,
`PaperLib.Graph.symVertexRep Δ K =
  ∑ C : Δ.ConnectedComponent, PaperLib.Graph.symVertexRep C.val K`. -/
theorem symVertexRep_eq_sum_connectedComponent {α₀ β₀ α' β' : Type*} (Δ : Graph α₀ β₀)
    [Fintype Δ.ConnectedComponent] {K : Graph α' β'} (hK : K.Connected) :
    symVertexRep Δ K = ∑ C : Δ.ConnectedComponent, symVertexRep C.val K :=
  (Iso.symVertexRep_eq (sigmaConnectedComponentIso Δ).symm K).trans
    (symVertexRep_sigma (fun C : Δ.ConnectedComponent ↦ C.property.connected) hK)

/-- Automatic `[Finite V(Δ)]` wrapper for connected-component additivity of
`PaperLib.Graph.vertexRep` via `finsum`. -/
theorem vertexRep_eq_finsum_connectedComponent {α₀ β₀ α' β' : Type*} (Δ : Graph α₀ β₀)
    [Finite V(Δ)] {K : Graph α' β'} (hK : K.Connected) :
    vertexRep Δ K = ∑ᶠ C : Δ.ConnectedComponent, vertexRep C.val K := by
  let _ : Fintype Δ.ConnectedComponent := Fintype.ofFinite Δ.ConnectedComponent
  rw [finsum_eq_sum_of_fintype]
  exact vertexRep_eq_sum_connectedComponent Δ hK

/-- Automatic `[Finite V(Δ)]` wrapper for connected-component additivity of
`PaperLib.Graph.symVertexRep` via `finsum`. -/
theorem symVertexRep_eq_finsum_connectedComponent {α₀ β₀ α' β' : Type*} (Δ : Graph α₀ β₀)
    [Finite V(Δ)] {K : Graph α' β'} (hK : K.Connected) :
    symVertexRep Δ K = ∑ᶠ C : Δ.ConnectedComponent, symVertexRep C.val K := by
  let _ : Fintype Δ.ConnectedComponent := Fintype.ofFinite Δ.ConnectedComponent
  rw [finsum_eq_sum_of_fintype]
  exact symVertexRep_eq_sum_connectedComponent Δ hK

/-- The multigraph `_root_.Graph.ofSimpleGraph S` is connected if and only if the simple graph
`S` is connected. -/
theorem connected_ofSimpleGraph_iff_vertex_representability {W : Type*} {S : SimpleGraph W} :
    (_root_.Graph.ofSimpleGraph S).Connected ↔ S.Connected := by
  rw [connected_iff_toSimpleGraph_connected]
  have e := toSimpleGraphOfSimpleGraphIso S
  rw [SimpleGraph.connected_iff, SimpleGraph.connected_iff]
  exact and_congr
    ⟨fun h u v ↦ by simpa using SimpleGraph.Reachable.map e.toHom (h (e.symm u) (e.symm v)),
     fun h u v ↦ by simpa using SimpleGraph.Reachable.map e.symm.toHom (h (e u) (e v))⟩
    ⟨fun ⟨u⟩ ↦ ⟨e u⟩, fun ⟨w⟩ ↦ ⟨e.symm w⟩⟩

private lemma connected_completeGraph {W : Type*} [Nonempty W] :
    (SimpleGraph.completeGraph W).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v ↦ ?_, inferInstance⟩
  by_cases huv : u = v
  · exact huv ▸ SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable huv

/-- Every connected finite simple graph `S : SimpleGraph W` is vertex-expensive in the class of
finite simple multigraphs at any universe `u`. -/
theorem isVertexExpensiveIn_finite_simple_ofSimpleGraph_of_connected.{u} {W : Type*} [Finite W]
    {S : SimpleGraph W} (hS : S.Connected) :
    IsVertexExpensiveIn.{u} (_root_.Graph.ofSimpleGraph S)
      (fun _ _ Γ ↦ V(Γ).Finite ∧ E(Γ).Finite ∧ Γ.Simple) := by
  let _ : Fintype W := Fintype.ofFinite W
  have _ : Nonempty W := hS.nonempty
  have hcard_pos : 0 < Fintype.card W := Fintype.card_pos
  let W' : Type u := ULift.{u} (Fin (Fintype.card W))
  let eW : W ≃ W' := (Fintype.equivFin W).trans Equiv.ulift.symm
  have _ : Nonempty W' := ⟨eW (Classical.arbitrary W)⟩
  let S' : SimpleGraph W' :=
    { Adj := fun x y ↦ S.Adj (eW.symm x) (eW.symm y)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun x h ↦ S.loopless.irrefl (eW.symm x) h⟩ }
  let eS : S ≃g S' :=
    { toEquiv := eW
      map_rel_iff' := by intro a b; simp [S'] }
  let isoSS' : (_root_.Graph.ofSimpleGraph S).Iso (_root_.Graph.ofSimpleGraph S') :=
    Iso.ofSimpleGraphIso eS
  have hK_conn : (_root_.Graph.ofSimpleGraph S).Connected :=
    connected_ofSimpleGraph_iff_vertex_representability.mpr hS
  have hKn_conn : (_root_.Graph.ofSimpleGraph (SimpleGraph.completeGraph W')).Connected :=
    connected_ofSimpleGraph_iff_vertex_representability.mpr connected_completeGraph
  have hKn_vrep :
      vertexRep (_root_.Graph.ofSimpleGraph (SimpleGraph.completeGraph W'))
        (_root_.Graph.ofSimpleGraph S) = 1 :=
    (Iso.vertexRep_congr_right _ isoSS').trans (vertexRep_ofSimpleGraph_completeGraph S')
  have hKn_sym :
      symVertexRep (_root_.Graph.ofSimpleGraph (SimpleGraph.completeGraph W'))
        (_root_.Graph.ofSimpleGraph S) = (Fintype.card W : ℕ∞) := by
    rw [Iso.symVertexRep_congr_right _ isoSS', symVertexRep_ofSimpleGraph_completeGraph S']
    simp [W']
  have hVK_enc : V(_root_.Graph.ofSimpleGraph S).encard = (Fintype.card W : ℕ∞) := by
    rw [vertexSet_ofSimpleGraph, Set.encard_univ, ENat.card_eq_coe_fintype_card]
  intro m
  let k : ℕ := m.toNat
  let ι_m : Type u := ULift.{u} (Fin k)
  let Γ_i : ι_m → Graph W' (Sym2 W') :=
    fun _ ↦ _root_.Graph.ofSimpleGraph (SimpleGraph.completeGraph W')
  let Γ : Graph (Σ _ : ι_m, W') (Σ _ : ι_m, Sym2 W') := sigma Γ_i
  have hv_eq : vertexRep Γ (_root_.Graph.ofSimpleGraph S) = (k : ℕ∞) := by
    rw [vertexRep_sigma Γ_i hK_conn]
    simp [Γ_i, hKn_vrep, ι_m]
  have hsym_eq :
      symVertexRep Γ (_root_.Graph.ofSimpleGraph S) = ((k * Fintype.card W : ℕ) : ℕ∞) := by
    rw [symVertexRep_sigma (fun _ ↦ hKn_conn) hK_conn]
    simp [hKn_sym, ι_m, Nat.cast_mul]
  refine ⟨Σ _ : ι_m, W', Σ _ : ι_m, Sym2 W', Γ,
    ⟨Set.toFinite V(Γ), Set.toFinite E(Γ),
      @instSimpleSigma _ _ _ Γ_i (fun _ ↦ simple_ofSimpleGraph (SimpleGraph.completeGraph W'))⟩,
    hv_eq ▸ ENat.natCast_ne_top k, ?_, ?_⟩
  · rw [hsym_eq, hv_eq, hVK_enc, Nat.cast_mul]
  · rw [hsym_eq, ENat.toNat_natCast]
    have hk_le : k ≤ k * Fintype.card W := Nat.le_mul_of_pos_right k hcard_pos
    have hm_le_k : m ≤ (k : ℤ) := Int.self_le_toNat m
    exact hm_le_k.trans (Nat.cast_le.mpr hk_le)

/-- **Every connected finite simple graph is vertex-expensive**: for `[Finite W]` and any
connected `S : SimpleGraph W`, `PaperLib.Graph.IsVertexExpensive.{u} (_root_.Graph.ofSimpleGraph S)`
holds in every universe `u`. -/
theorem isVertexExpensive_ofSimpleGraph_of_connected.{u} {W : Type*} [Finite W]
    {S : SimpleGraph W} (hS : S.Connected) :
    IsVertexExpensive.{u} (_root_.Graph.ofSimpleGraph S) :=
  (isVertexExpensiveIn_finite_simple_ofSimpleGraph_of_connected.{u} hS).isVertexExpensive

/-- **Sharpness of connectedness**: the disconnected $2$-vertex edgeless simple graph
`_root_.Graph.ofSimpleGraph (⊥ : SimpleGraph (Fin 2))` is not vertex-expensive in any universe
`u`. -/
theorem not_isVertexExpensive_ofSimpleGraph_bot_fin_two.{u} :
    ¬ IsVertexExpensive.{u} (_root_.Graph.ofSimpleGraph (⊥ : SimpleGraph (Fin 2))) := by
  classical
  let K₂ := _root_.Graph.ofSimpleGraph (⊥ : SimpleGraph (Fin 2))
  have hVK₂ : V(K₂).encard = 2 := by
    rw [vertexSet_ofSimpleGraph, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    rfl
  intro hexp
  obtain ⟨α, β, Γ, hv, heq, hm⟩ := isVertexExpensive_iff.mp hexp 3
  obtain ⟨X, hX_fin, hX_min, hX_card⟩ := exists_isMinVertexRepSet_of_ne_top hv
  have hcompl_sub : (Set.univ \ X).Subsingleton := by
    rintro u ⟨-, huX⟩ w ⟨-, hwX⟩
    by_contra hne
    have hval_ne : (u : α) ≠ (w : α) := fun h ↦ hne (Subtype.ext h)
    let H : Graph α β := _root_.Graph.noEdge {(u : α), (w : α)} β
    have hH_le : H ≤ Γ := noEdge_le_iff.mpr (by
      rintro _ (rfl | rfl)
      · exact u.2
      · exact w.2)
    let eV : V(H) ≃ V(K₂) :=
      { toFun := fun z ↦ if z.1 = u.1 then ⟨0, trivial⟩ else ⟨1, trivial⟩
        invFun := fun i ↦ if i.1 = 0 then ⟨u.1, Or.inl rfl⟩ else ⟨w.1, Or.inr rfl⟩
        left_inv := fun z ↦ by
          rcases z.2 with hz | hz
          · apply Subtype.ext; simp [hz]
          · have hzw : z.1 = w.1 := hz
            apply Subtype.ext; simp [hzw, hval_ne.symm]
        right_inv := fun ⟨i, _⟩ ↦ by
          fin_cases i
          · simp
          · have hwu : (w : α) ≠ (u : α) := hval_ne.symm
            simp [hwu] }
    let eE : E(H) ≃ E(K₂) :=
      { toFun := fun e ↦ False.elim e.2
        invFun := fun e ↦ False.elim (by simpa [K₂] using e.2)
        left_inv := fun e ↦ False.elim e.2
        right_inv := fun e ↦ False.elim (by simpa [K₂] using e.2) }
    obtain ⟨_, hvH, x, hxX, rfl⟩ := hX_min.1 hH_le ⟨⟨eV, eE, fun e ↦ False.elim e.2⟩⟩
    rcases hvH with hxu | hxw
    · exact huX (Subtype.ext hxu ▸ hxX)
    · exact hwX (Subtype.ext hxw ▸ hxX)
  have hunion : X ∪ (Set.univ \ X) = Set.univ := Set.union_sdiff_self.trans (Set.union_univ X)
  have huniv_fin : (Set.univ : Set V(Γ)).Finite := hunion ▸ hX_fin.union hcompl_sub.finite
  have hV_fin : V(Γ).Finite := Subtype.coe_image_univ V(Γ) ▸ huniv_fin.image Subtype.val
  have hcompl_le_one : (Set.univ \ X).ncard ≤ 1 := by
    rcases hcompl_sub.eq_empty_or_singleton with he | ⟨z, hz⟩
    · simp [he]
    · simp [hz]
  have huniv_le : V(Γ).ncard ≤ X.ncard + 1 := by
    have himg := Set.ncard_image_of_injective (Set.univ : Set V(Γ)) Subtype.val_injective
    rw [Subtype.coe_image_univ V(Γ)] at himg
    rw [himg, ← hunion]
    exact (Set.ncard_union_le X _).trans (Nat.add_le_add_left hcompl_le_one X.ncard)
  have hsym_le : symVertexRep Γ K₂ ≤ (V(Γ).ncard : ℕ∞) :=
    hV_fin.cast_ncard_eq ▸ symVertexRep_le_encard_vertexSet Γ ⟨(0 : Fin 2), trivial⟩
  have hsym_eq_nat : symVertexRep Γ K₂ = ((X.ncard * 2 : ℕ) : ℕ∞) := by
    rw [heq, ← hX_card, hVK₂]; rfl
  have hmul_le : X.ncard * 2 ≤ X.ncard + 1 :=
    (Nat.cast_le (α := ℕ∞).mp (hsym_eq_nat ▸ hsym_le)).trans huniv_le
  have htoNat : (symVertexRep Γ K₂).toNat = X.ncard * 2 := by
    rw [hsym_eq_nat, ENat.toNat_natCast]
  rw [htoNat] at hm
  omega

end DisjointUnionAndAdditivity

end PaperLib.Graph
