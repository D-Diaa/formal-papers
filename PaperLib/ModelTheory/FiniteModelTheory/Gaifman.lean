module

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Mathlib.ModelTheory.Graph
public import Mathlib.ModelTheory.Substructures

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Gaifman Graphs, Metric Balls, and Geodesic Neighborhood Substructures

This module develops the foundational theory of Gaifman graphs (primal graphs), Gaifman metric
balls, tuple neighborhoods, and induced Gaifman ball substructures for arbitrary first-order
structures, together with geodesic distance preservation inside neighborhoods and canonical nested
ball isomorphisms.

## Main declarations

* `PaperLib.FirstOrder.Language.gaifmanGraph`, `PaperLib.FirstOrder.Language.gaifmanGraph_def`,
  `PaperLib.FirstOrder.Language.gaifmanGraph_adj`,
  `PaperLib.FirstOrder.Language.gaifmanGraph_eq_bot_of_isEmpty_relations`,
  `PaperLib.FirstOrder.Language.gaifmanGraph_empty`,
  `PaperLib.FirstOrder.Language.gaifmanGraph_le_of_relMap_imp`,
  `PaperLib.FirstOrder.Language.EmbeddingClass.gaifmanGraphHom`,
  `PaperLib.FirstOrder.Language.EmbeddingClass.gaifmanGraphHom_apply`,
  `PaperLib.FirstOrder.Language.EmbeddingClass.edist_gaifmanGraph_le`,
  `PaperLib.FirstOrder.Language.Equiv.gaifmanGraphIso`,
  `PaperLib.FirstOrder.Language.Equiv.gaifmanGraphIso_apply`,
  `PaperLib.FirstOrder.Language.Equiv.gaifmanGraphIso_symm_apply`,
  `PaperLib.FirstOrder.Language.Equiv.edist_gaifmanGraph_eq`,
  `PaperLib.FirstOrder.Language.gaifmanGraph_graph_eq`: the Gaifman graph of a first-order
  structure, functoriality along injective homomorphisms and isomorphisms, and coincidence with the
  ambient graph for `FirstOrder.Language.graph`.
* `PaperLib.FirstOrder.Language.inducedSubstructure`,
  `PaperLib.FirstOrder.Language.inducedSubstructure_def`,
  `PaperLib.FirstOrder.Language.mem_inducedSubstructure`,
  `PaperLib.FirstOrder.Language.coe_inducedSubstructure`,
  `PaperLib.FirstOrder.Language.inducedSubstructure_univ`,
  `PaperLib.FirstOrder.Language.inducedSubstructure_mono`,
  `PaperLib.FirstOrder.Language.edist_le_edist_inducedSubstructure`: induced substructures on
  arbitrary subsets in relational languages and monotonicity of Gaifman extended distance under
  substructure inclusion.
* `PaperLib.FirstOrder.Language.gaifmanBall`, `PaperLib.FirstOrder.Language.gaifmanBall_def`,
  `PaperLib.FirstOrder.Language.mem_gaifmanBall_iff`,
  `PaperLib.FirstOrder.Language.self_mem_gaifmanBall`,
  `PaperLib.FirstOrder.Language.gaifmanBall_zero`,
  `PaperLib.FirstOrder.Language.gaifmanBall_mono`,
  `PaperLib.FirstOrder.Language.gaifmanTupleBall`,
  `PaperLib.FirstOrder.Language.gaifmanTupleBall_def`,
  `PaperLib.FirstOrder.Language.mem_gaifmanTupleBall_iff`,
  `PaperLib.FirstOrder.Language.gaifmanBall_subset_gaifmanTupleBall`,
  `PaperLib.FirstOrder.Language.apply_mem_gaifmanTupleBall`,
  `PaperLib.FirstOrder.Language.gaifmanTupleBall_zero`,
  `PaperLib.FirstOrder.Language.gaifmanTupleBall_zero_arity`,
  `PaperLib.FirstOrder.Language.gaifmanTupleBall_mono`,
  `PaperLib.FirstOrder.Language.gaifmanBallSubstructure`,
  `PaperLib.FirstOrder.Language.gaifmanBallSubstructure_def`,
  `PaperLib.FirstOrder.Language.mem_gaifmanBallSubstructure_iff`,
  `PaperLib.FirstOrder.Language.coe_gaifmanBallSubstructure`,
  `PaperLib.FirstOrder.Language.coe_gaifmanBallSubstructure_zero`,
  `PaperLib.FirstOrder.Language.gaifmanBallSubstructure_mono`,
  `PaperLib.FirstOrder.Language.apply_mem_gaifmanBallSubstructure`: closed Gaifman balls around
  points and tuples and their induced substructures.
* `PaperLib.FirstOrder.Language.edist_gaifmanBallSubstructure_eq`,
  `PaperLib.FirstOrder.Language.edist_gaifmanBallSubstructure_center_eq`,
  `PaperLib.FirstOrder.Language.edist_gaifmanBallSubstructure_single_center_eq`,
  `PaperLib.FirstOrder.Language.gaifmanBallSubstructureNestedIso`,
  `PaperLib.FirstOrder.Language.gaifmanBallSubstructureNestedIso_apply`,
  `PaperLib.FirstOrder.Language.gaifmanBallSubstructureNestedIso_symm_apply`,
  `PaperLib.FirstOrder.Language.Equiv.gaifmanBallSubstructureIso`,
  `PaperLib.FirstOrder.Language.Equiv.gaifmanBallSubstructureIso_apply`,
  `PaperLib.FirstOrder.Language.Equiv.gaifmanBallSubstructureIso_symm_apply`: geodesic distance
  preservation within Gaifman ball substructures, nested ball isomorphism for `m ≤ R`, and
  isomorphism equivariance.
* `PaperLib.FirstOrder.Language.exists_edist_gaifmanBallSubstructure_strict_gt`: concrete
  sharpness witness on `Fin 4`.
-/

public section

universe u v w w'

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language Structure

/-! ### Gaifman Graphs of First-Order Structures -/

/-- The Gaifman graph (or primal graph) of an `L`-structure `M`: distinct elements `u` and `v`
are adjacent if and only if they both belong to the range of some tuple satisfying an
`L`-relation in `M`. -/
@[expose] def gaifmanGraph (L : Language.{u, v}) (M : Type w) [L.Structure M] : SimpleGraph M where
  Adj u v :=
    u ≠ v ∧ ∃ (n : ℕ) (R : L.Relations n) (x : Fin n → M),
      Structure.RelMap R x ∧ u ∈ Set.range x ∧ v ∈ Set.range x
  symm := ⟨fun _ _ ⟨hne, n, R, x, hrel, hu, hv⟩ ↦ ⟨hne.symm, n, R, x, hrel, hv, hu⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `PaperLib.FirstOrder.Language.gaifmanGraph`. -/
theorem gaifmanGraph_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    gaifmanGraph L M =
      { Adj := fun u v ↦
          u ≠ v ∧ ∃ (n : ℕ) (R : L.Relations n) (x : Fin n → M),
            Structure.RelMap R x ∧ u ∈ Set.range x ∧ v ∈ Set.range x
        symm := ⟨fun _ _ ⟨hne, n, R, x, hrel, hu, hv⟩ ↦ ⟨hne.symm, n, R, x, hrel, hv, hu⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization of `PaperLib.FirstOrder.Language.gaifmanGraph`. -/
@[simp, grind =]
theorem gaifmanGraph_adj {L : Language.{u, v}} {M : Type w} [L.Structure M] {u v : M} :
    (gaifmanGraph L M).Adj u v ↔
      u ≠ v ∧ ∃ (n : ℕ) (R : L.Relations n) (x : Fin n → M),
        Structure.RelMap R x ∧ u ∈ Set.range x ∧ v ∈ Set.range x :=
  Iff.rfl

/-- The Gaifman graph of a structure in a language with no relation symbols is discrete (`⊥`). -/
theorem gaifmanGraph_eq_bot_of_isEmpty_relations (L : Language.{u, v}) (M : Type w)
    [L.Structure M] [∀ n, IsEmpty (L.Relations n)] :
    gaifmanGraph L M = ⊥ := by
  ext u v
  simp only [gaifmanGraph_adj, SimpleGraph.bot_adj, iff_false, not_and]
  rintro _ ⟨_, R, _⟩
  exact isEmptyElim R

/-- The Gaifman graph of any structure in the empty language is discrete (`⊥`). -/
@[simp]
theorem gaifmanGraph_empty (M : Type w) [Language.empty.Structure M] :
    gaifmanGraph Language.empty M = ⊥ :=
  gaifmanGraph_eq_bot_of_isEmpty_relations Language.empty M

/-- Enlarging the interpretations of relation symbols on a fixed carrier enlarges the Gaifman
graph. -/
theorem gaifmanGraph_le_of_relMap_imp {L : Language.{u, v}} {M : Type w}
    {S₁ S₂ : L.Structure M}
    (h : ∀ {n : ℕ} (R : L.Relations n) (x : Fin n → M),
      @Structure.RelMap L M S₁ n R x → @Structure.RelMap L M S₂ n R x) :
    @gaifmanGraph L M S₁ ≤ @gaifmanGraph L M S₂ := by
  rintro u v ⟨hne, n, R, x, hrel, hu, hv⟩
  exact ⟨hne, n, R, x, h R x hrel, hu, hv⟩

namespace EmbeddingClass

/-- An injective `L`-homomorphism induces a graph homomorphism between Gaifman graphs. -/
@[expose] def gaifmanGraphHom {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {F : Type*} [FunLike F M N] [EmbeddingLike F M N]
    [HomClass L F M N] (f : F) :
    gaifmanGraph L M →g gaifmanGraph L N where
  toFun := f
  map_rel' {u v} := by
    rintro ⟨hne, n, R, x, hrel, ⟨i, rfl⟩, ⟨j, rfl⟩⟩
    exact ⟨(EmbeddingLike.injective f).ne hne, n, R, f ∘ x,
      HomClass.map_rel f R x hrel, ⟨i, rfl⟩, ⟨j, rfl⟩⟩

/-- Evaluation of `EmbeddingClass.gaifmanGraphHom` coincides with applying the underlying map. -/
@[simp]
theorem gaifmanGraphHom_apply {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {F : Type*} [FunLike F M N] [EmbeddingLike F M N]
    [HomClass L F M N] (f : F) (x : M) :
    gaifmanGraphHom f x = f x := rfl

/-- Injective `L`-homomorphisms cannot strictly increase Gaifman extended distance. -/
theorem edist_gaifmanGraph_le {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {F : Type*} [FunLike F M N] [EmbeddingLike F M N]
    [HomClass L F M N] (f : F) (u v : M) :
    (gaifmanGraph L N).edist (f u) (f v) ≤ (gaifmanGraph L M).edist u v :=
  (gaifmanGraphHom f).edist_le u v

end EmbeddingClass

namespace Equiv

/-- An isomorphism of `L`-structures induces a graph isomorphism between their Gaifman graphs. -/
@[expose] def gaifmanGraphIso {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    gaifmanGraph L M ≃g gaifmanGraph L N where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    constructor
    · rintro ⟨hne, n, R, y, hrel, ⟨i, hi⟩, ⟨j, hj⟩⟩
      refine ⟨fun huv ↦ hne (congrArg e huv), n, R, e.symm ∘ y, ?_,
        ⟨i, e.symm_apply_apply u ▸ congrArg e.symm hi⟩,
        ⟨j, e.symm_apply_apply v ▸ congrArg e.symm hj⟩⟩
      rw [← e.map_rel R (e.symm ∘ y)]
      have hcomp : (e : M → N) ∘ (e.symm ∘ y) = y := by
        ext k
        simp
      rwa [hcomp]
    · exact (EmbeddingClass.gaifmanGraphHom e).map_rel'

/-- Evaluation of `Equiv.gaifmanGraphIso` coincides with applying `e`. -/
@[simp]
theorem gaifmanGraphIso_apply {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) (x : M) :
    gaifmanGraphIso e x = e x := rfl

/-- Evaluation of the inverse of `Equiv.gaifmanGraphIso` coincides with applying `e.symm`. -/
@[simp]
theorem gaifmanGraphIso_symm_apply {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) (y : N) :
    (gaifmanGraphIso e).symm y = e.symm y := rfl

/-- Isomorphisms of `L`-structures preserve extended distance in the Gaifman graph. -/
@[simp]
theorem edist_gaifmanGraph_eq {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) (u v : M) :
    (gaifmanGraph L N).edist (e u) (e v) = (gaifmanGraph L M).edist u v :=
  (gaifmanGraphIso e).edist_eq u v

end Equiv

/-- For any simple graph `G`, the Gaifman graph of its canonical `Language.graph`-structure
`G.structure` is `G` itself. -/
@[simp]
theorem gaifmanGraph_graph_eq {V : Type w} (G : SimpleGraph V) :
    @gaifmanGraph Language.graph V G.structure = G := by
  ext u v
  simp only [gaifmanGraph_adj]
  constructor
  · rintro ⟨hne, n, R, x, hrel, ⟨i, rfl⟩, ⟨j, rfl⟩⟩
    cases R with
    | adj =>
      change G.Adj (x 0) (x 1) at hrel
      fin_cases i <;> fin_cases j
      · exact False.elim (hne rfl)
      · exact hrel
      · exact hrel.symm
      · exact False.elim (hne rfl)
  · intro huv
    refine ⟨huv.ne, 2, .adj, ![u, v], huv, ⟨0, rfl⟩, ⟨1, rfl⟩⟩

/-! ### Induced Relational Substructures and Gaifman Balls -/

/-- In a relational language `L`, every subset `S : Set M` is the carrier of an induced
`L`-substructure `inducedSubstructure L S : L.Substructure M`. -/
@[expose] def inducedSubstructure (L : Language.{u, v}) {M : Type w} [L.Structure M]
    [L.IsRelational] (S : Set M) : L.Substructure M where
  carrier := S
  fun_mem {_} f := isEmptyElim f

/-- Definitional expansion of `PaperLib.FirstOrder.Language.inducedSubstructure`. -/
theorem inducedSubstructure_def (L : Language.{u, v}) {M : Type w} [L.Structure M]
    [L.IsRelational] (S : Set M) :
    inducedSubstructure L S = ⟨S, fun {_} f ↦ isEmptyElim f⟩ := rfl

/-- Membership characterization of `PaperLib.FirstOrder.Language.inducedSubstructure`. -/
@[simp, grind =]
theorem mem_inducedSubstructure {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [L.IsRelational] {S : Set M} {x : M} :
    x ∈ inducedSubstructure L S ↔ x ∈ S := Iff.rfl

/-- The underlying carrier set of `inducedSubstructure L S` is `S`. -/
@[simp]
theorem coe_inducedSubstructure (L : Language.{u, v}) {M : Type w} [L.Structure M]
    [L.IsRelational] (S : Set M) :
    ((inducedSubstructure L S : L.Substructure M) : Set M) = S := rfl

/-- The induced substructure on `Set.univ` is the top substructure `⊤`. -/
@[simp]
theorem inducedSubstructure_univ (L : Language.{u, v}) {M : Type w} [L.Structure M]
    [L.IsRelational] :
    inducedSubstructure L (Set.univ : Set M) = ⊤ := by
  ext x
  simp

/-- Induced substructures are monotone in the underlying subset. -/
theorem inducedSubstructure_mono {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [L.IsRelational] {S T : Set M} (h : S ⊆ T) :
    inducedSubstructure L S ≤ inducedSubstructure L T :=
  fun _ hx ↦ h hx

/-- Extending the ambient structure can only decrease or preserve Gaifman extended distance:
for any `u, v : inducedSubstructure L S`, the ambient Gaifman distance between `u.1` and `v.1`
is at most their Gaifman distance inside `inducedSubstructure L S`. -/
theorem edist_le_edist_inducedSubstructure {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [L.IsRelational] {S : Set M} (u v : inducedSubstructure L S) :
    (gaifmanGraph L M).edist u.1 v.1 ≤ (gaifmanGraph L (inducedSubstructure L S)).edist u v :=
  EmbeddingClass.edist_gaifmanGraph_le (inducedSubstructure L S).subtype u v

/-- The closed Gaifman metric ball of radius `r` around `u` in `M`: all elements at Gaifman
extended distance at most `r` from `u`. -/
@[expose] def gaifmanBall (L : Language.{u, v}) (M : Type w) [L.Structure M] (u : M) (r : ℕ) :
    Set M :=
  (gaifmanGraph L M).metricBall u r

/-- Definitional expansion of `PaperLib.FirstOrder.Language.gaifmanBall`. -/
theorem gaifmanBall_def (L : Language.{u, v}) (M : Type w) [L.Structure M] (u : M) (r : ℕ) :
    gaifmanBall L M u r = (gaifmanGraph L M).metricBall u r := rfl

/-- Membership characterization of `PaperLib.FirstOrder.Language.gaifmanBall`. -/
@[simp, grind =]
theorem mem_gaifmanBall_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {u y : M} {r : ℕ} :
    y ∈ gaifmanBall L M u r ↔ (gaifmanGraph L M).edist u y ≤ r := Iff.rfl

/-- Every element belongs to its own closed Gaifman ball of any radius. -/
theorem self_mem_gaifmanBall (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (u : M) (r : ℕ) :
    u ∈ gaifmanBall L M u r :=
  (gaifmanGraph L M).self_mem_metricBall u r

/-- The closed Gaifman ball of radius `0` around `u` is the singleton `{u}`. -/
@[simp]
theorem gaifmanBall_zero (L : Language.{u, v}) (M : Type w) [L.Structure M] (u : M) :
    gaifmanBall L M u 0 = {u} :=
  (gaifmanGraph L M).metricBall_zero u

/-- Closed Gaifman balls are monotone in the radius. -/
theorem gaifmanBall_mono {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {u : M} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    gaifmanBall L M u r₁ ⊆ gaifmanBall L M u r₂ :=
  SimpleGraph.metricBall_mono h

/-- The closed Gaifman `r`-neighborhood of an `n`-tuple `a : Fin n → M`, defined as the union of
the closed Gaifman balls of radius `r` centered at the entries `a i`. -/
@[expose] def gaifmanTupleBall (L : Language.{u, v}) (M : Type w) [L.Structure M]
    {n : ℕ} (a : Fin n → M) (r : ℕ) : Set M :=
  ⋃ i : Fin n, gaifmanBall L M (a i) r

/-- Definitional expansion of `PaperLib.FirstOrder.Language.gaifmanTupleBall`. -/
theorem gaifmanTupleBall_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    {n : ℕ} (a : Fin n → M) (r : ℕ) :
    gaifmanTupleBall L M a r = ⋃ i : Fin n, gaifmanBall L M (a i) r := rfl

/-- Membership characterization of `PaperLib.FirstOrder.Language.gaifmanTupleBall`. -/
@[grind =]
theorem mem_gaifmanTupleBall_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} {a : Fin n → M} {r : ℕ} {y : M} :
    y ∈ gaifmanTupleBall L M a r ↔ ∃ i : Fin n, (gaifmanGraph L M).edist (a i) y ≤ r := by
  simp [gaifmanTupleBall]

/-- Each single-center Gaifman ball `gaifmanBall L M (a i) r` is contained in
`gaifmanTupleBall L M a r`. -/
theorem gaifmanBall_subset_gaifmanTupleBall (L : Language.{u, v}) (M : Type w) [L.Structure M]
    {n : ℕ} (a : Fin n → M) (r : ℕ) (i : Fin n) :
    gaifmanBall L M (a i) r ⊆ gaifmanTupleBall L M a r :=
  Set.subset_iUnion (fun j ↦ gaifmanBall L M (a j) r) i

/-- Every entry `a i` of `a` belongs to `gaifmanTupleBall L M a r`. -/
theorem apply_mem_gaifmanTupleBall (L : Language.{u, v}) (M : Type w) [L.Structure M]
    {n : ℕ} (a : Fin n → M) (r : ℕ) (i : Fin n) :
    a i ∈ gaifmanTupleBall L M a r :=
  gaifmanBall_subset_gaifmanTupleBall L M a r i (self_mem_gaifmanBall L M (a i) r)

/-- The radius-`0` Gaifman neighborhood of a tuple `a` is `Set.range a`. -/
@[simp]
theorem gaifmanTupleBall_zero (L : Language.{u, v}) (M : Type w) [L.Structure M]
    {n : ℕ} (a : Fin n → M) :
    gaifmanTupleBall L M a 0 = Set.range a := by
  ext y
  simp only [mem_gaifmanTupleBall_iff, Nat.cast_zero, nonpos_iff_eq_zero,
    SimpleGraph.edist_eq_zero_iff, Set.mem_range]

/-- The Gaifman neighborhood of an empty `0`-tuple is empty. -/
@[simp]
theorem gaifmanTupleBall_zero_arity (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (a : Fin 0 → M) (r : ℕ) :
    gaifmanTupleBall L M a r = ∅ := by
  simp [gaifmanTupleBall]

/-- Closed Gaifman tuple neighborhoods are monotone in the radius. -/
theorem gaifmanTupleBall_mono {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} (a : Fin n → M) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    gaifmanTupleBall L M a r₁ ⊆ gaifmanTupleBall L M a r₂ :=
  Set.iUnion_mono fun _ ↦ gaifmanBall_mono h

/-- For a relational language `L`, the induced `L`-substructure on the closed Gaifman
`R`-neighborhood of an `n`-tuple `a : Fin n → M`. -/
@[expose] def gaifmanBallSubstructure (L : Language.{u, v}) (M : Type w) [L.Structure M]
    [L.IsRelational] {n : ℕ} (a : Fin n → M) (R : ℕ) : L.Substructure M :=
  inducedSubstructure L (gaifmanTupleBall L M a R)

/-- Definitional expansion of `PaperLib.FirstOrder.Language.gaifmanBallSubstructure`. -/
theorem gaifmanBallSubstructure_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    [L.IsRelational] {n : ℕ} (a : Fin n → M) (R : ℕ) :
    gaifmanBallSubstructure L M a R = inducedSubstructure L (gaifmanTupleBall L M a R) := rfl

/-- Membership characterization of `PaperLib.FirstOrder.Language.gaifmanBallSubstructure`. -/
@[grind =]
theorem mem_gaifmanBallSubstructure_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [L.IsRelational] {n : ℕ} {a : Fin n → M} {R : ℕ} {y : M} :
    y ∈ gaifmanBallSubstructure L M a R ↔ ∃ i : Fin n, (gaifmanGraph L M).edist (a i) y ≤ R :=
  mem_gaifmanTupleBall_iff

/-- The underlying carrier set of `gaifmanBallSubstructure L M a R` is
`gaifmanTupleBall L M a R`. -/
@[simp]
theorem coe_gaifmanBallSubstructure (L : Language.{u, v}) (M : Type w) [L.Structure M]
    [L.IsRelational] {n : ℕ} (a : Fin n → M) (R : ℕ) :
    ((gaifmanBallSubstructure L M a R : L.Substructure M) : Set M) =
      gaifmanTupleBall L M a R := rfl

/-- The underlying carrier set of `gaifmanBallSubstructure L M a 0` is `Set.range a`. -/
theorem coe_gaifmanBallSubstructure_zero (L : Language.{u, v}) (M : Type w) [L.Structure M]
    [L.IsRelational] {n : ℕ} (a : Fin n → M) :
    ((gaifmanBallSubstructure L M a 0 : L.Substructure M) : Set M) = Set.range a :=
  gaifmanTupleBall_zero L M a

/-- Gaifman ball substructures are monotone in the radius. -/
theorem gaifmanBallSubstructure_mono {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [L.IsRelational] {n : ℕ} (a : Fin n → M) {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) :
    gaifmanBallSubstructure L M a R₁ ≤ gaifmanBallSubstructure L M a R₂ :=
  inducedSubstructure_mono (gaifmanTupleBall_mono a h)

/-- Every entry `a i` of `a` belongs to `gaifmanBallSubstructure L M a R`. -/
theorem apply_mem_gaifmanBallSubstructure (L : Language.{u, v}) (M : Type w) [L.Structure M]
    [L.IsRelational] {n : ℕ} (a : Fin n → M) (R : ℕ) (i : Fin n) :
    a i ∈ gaifmanBallSubstructure L M a R :=
  apply_mem_gaifmanTupleBall L M a R i

/-! ### Geodesic Preservation and Nested Ball Isomorphisms -/

private lemma walk_lift_gaifmanBallSubstructure {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [L.IsRelational] {n : ℕ} (a : Fin n → M) (R : ℕ) (i : Fin n)
    {x y : M} (p : (gaifmanGraph L M).Walk x y)
    (hx : x ∈ gaifmanBallSubstructure L M a R)
    (hy : y ∈ gaifmanBallSubstructure L M a R)
    (hbound : (gaifmanGraph L M).edist (a i) x + p.length ≤ R) :
    ∃ q : (gaifmanGraph L (gaifmanBallSubstructure L M a R)).Walk ⟨x, hx⟩ ⟨y, hy⟩,
      q.length = p.length := by
  induction p with
  | nil =>
    exact ⟨.nil, rfl⟩
  | @cons x z y hxz p' ih =>
    have h1 : (gaifmanGraph L M).edist (a i) z ≤ (gaifmanGraph L M).edist (a i) x + 1 := by
      calc (gaifmanGraph L M).edist (a i) z
        _ ≤ (gaifmanGraph L M).edist (a i) x + (gaifmanGraph L M).edist x z :=
          SimpleGraph.edist_triangle
        _ = (gaifmanGraph L M).edist (a i) x + 1 := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hxz]
    have hbound' : (gaifmanGraph L M).edist (a i) z + p'.length ≤ R := by
      calc (gaifmanGraph L M).edist (a i) z + p'.length
        _ ≤ ((gaifmanGraph L M).edist (a i) x + 1) + p'.length := add_le_add h1 le_rfl
        _ = (gaifmanGraph L M).edist (a i) x + ((p'.length + 1 : ℕ) : ℕ∞) := by
          push_cast
          ac_rfl
        _ ≤ R := hbound
    have hz : z ∈ gaifmanBallSubstructure L M a R :=
      mem_gaifmanBallSubstructure_iff.mpr ⟨i, le_trans le_self_add hbound'⟩
    obtain ⟨hne_xz, m, rel, tuple, hrel, ⟨idx_x, rfl⟩, ⟨idx_z, rfl⟩⟩ := hxz
    have htuple : ∀ k : Fin m, tuple k ∈ gaifmanBallSubstructure L M a R := by
      intro k
      have hxk : (gaifmanGraph L M).edist (tuple idx_x) (tuple k) ≤ 1 := by
        rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
        by_cases heq : tuple idx_x = tuple k
        · exact Or.inr heq
        · exact Or.inl ⟨heq, m, rel, tuple, hrel, ⟨idx_x, rfl⟩, ⟨k, rfl⟩⟩
      refine mem_gaifmanBallSubstructure_iff.mpr ⟨i, ?_⟩
      calc (gaifmanGraph L M).edist (a i) (tuple k)
        _ ≤ (gaifmanGraph L M).edist (a i) (tuple idx_x) +
              (gaifmanGraph L M).edist (tuple idx_x) (tuple k) := SimpleGraph.edist_triangle
        _ ≤ (gaifmanGraph L M).edist (a i) (tuple idx_x) + 1 := add_le_add le_rfl hxk
        _ ≤ ((gaifmanGraph L M).edist (a i) (tuple idx_x) + 1) + p'.length := le_self_add
        _ = (gaifmanGraph L M).edist (a i) (tuple idx_x) + ((p'.length + 1 : ℕ) : ℕ∞) := by
          push_cast
          ac_rfl
        _ ≤ R := hbound
    let tuple' : Fin m → gaifmanBallSubstructure L M a R := fun k ↦ ⟨tuple k, htuple k⟩
    have hxz' : (gaifmanGraph L (gaifmanBallSubstructure L M a R)).Adj
        ⟨tuple idx_x, hx⟩ ⟨tuple idx_z, hz⟩ := by
      refine ⟨fun heq ↦ hne_xz (congrArg Subtype.val heq), m, rel, tuple', hrel, ?_, ?_⟩
      · exact ⟨idx_x, rfl⟩
      · exact ⟨idx_z, rfl⟩
    obtain ⟨q', hq'⟩ := ih hz hy hbound'
    exact ⟨.cons hxz' q', congrArg (· + 1) hq'⟩

/-- Geodesic preservation inside Gaifman ball substructures: whenever `u` and `v` lie in
`gaifmanBallSubstructure L M a R` and some center `a i` satisfies
`edist (a i) u + edist u v ≤ R` in `M`, every shortest walk from `u` to `v` in `M` has all its
witnessing relational tuples contained in the `R`-neighborhood of `a`, so the Gaifman extended
distance between `u` and `v` in `gaifmanBallSubstructure L M a R` equals that in `M`. -/
theorem edist_gaifmanBallSubstructure_eq {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [L.IsRelational] {n : ℕ} (a : Fin n → M) (R : ℕ)
    (u v : gaifmanBallSubstructure L M a R)
    (h : ∃ i : Fin n,
      (gaifmanGraph L M).edist (a i) u.1 + (gaifmanGraph L M).edist u.1 v.1 ≤ R) :
    (gaifmanGraph L (gaifmanBallSubstructure L M a R)).edist u v =
      (gaifmanGraph L M).edist u.1 v.1 := by
  apply le_antisymm _ (edist_le_edist_inducedSubstructure u v)
  by_cases htop : (gaifmanGraph L M).edist u.1 v.1 = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨i, hi⟩ := h
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
    have hbound : (gaifmanGraph L M).edist (a i) u.1 + p.length ≤ R := by
      rwa [hp]
    obtain ⟨q, hq⟩ := walk_lift_gaifmanBallSubstructure a R i p u.2 v.2 hbound
    calc (gaifmanGraph L (gaifmanBallSubstructure L M a R)).edist u v
      _ ≤ q.length := q.edist_le
      _ = p.length := by rw [hq]
      _ = (gaifmanGraph L M).edist u.1 v.1 := hp

/-- Extended distance from a center `a i` to any element `v` in its closed `R`-ball within
`gaifmanBallSubstructure L M a R` equals the ambient Gaifman extended distance in `M`. -/
theorem edist_gaifmanBallSubstructure_center_eq {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [L.IsRelational] {n : ℕ} (a : Fin n → M) (R : ℕ) (i : Fin n)
    (v : gaifmanBallSubstructure L M a R)
    (hv : (gaifmanGraph L M).edist (a i) v.1 ≤ R) :
    (gaifmanGraph L (gaifmanBallSubstructure L M a R)).edist
        ⟨a i, apply_mem_gaifmanBallSubstructure L M a R i⟩ v =
      (gaifmanGraph L M).edist (a i) v.1 := by
  apply edist_gaifmanBallSubstructure_eq a R
  refine ⟨i, ?_⟩
  simpa using hv

/-- For a single-center Gaifman ball substructure `gaifmanBallSubstructure L M ![x] R`, the
Gaifman extended distance from the center `x` to every element `v` of the substructure equals the
ambient Gaifman extended distance in `M`. -/
theorem edist_gaifmanBallSubstructure_single_center_eq {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [L.IsRelational] (x : M) (R : ℕ)
    (v : gaifmanBallSubstructure L M ![x] R) :
    (gaifmanGraph L (gaifmanBallSubstructure L M ![x] R)).edist
        ⟨x, apply_mem_gaifmanBallSubstructure L M ![x] R 0⟩ v =
      (gaifmanGraph L M).edist x v.1 := by
  apply edist_gaifmanBallSubstructure_center_eq ![x] R 0 v
  obtain ⟨j, hj⟩ := mem_gaifmanBallSubstructure_iff.mp v.2
  fin_cases j
  exact hj

/-- Canonical `L`-isomorphism between the nested Gaifman `m`-ball substructure inside
`gaifmanBallSubstructure L M a R` around the lifted centers and the ambient Gaifman `m`-ball
substructure `gaifmanBallSubstructure L M a m` whenever `m ≤ R`. -/
@[expose] def gaifmanBallSubstructureNestedIso (L : Language.{u, v}) {M : Type w} [L.Structure M]
    [L.IsRelational] {n : ℕ} (a : Fin n → M) (R m : ℕ) (hm : m ≤ R) :
    gaifmanBallSubstructure L (gaifmanBallSubstructure L M a R)
        (fun i ↦ ⟨a i, apply_mem_gaifmanBallSubstructure L M a R i⟩) m ≃[L]
      gaifmanBallSubstructure L M a m where
  toFun x :=
    ⟨x.1.1, by
      obtain ⟨i, hi⟩ := mem_gaifmanBallSubstructure_iff.mp x.2
      refine mem_gaifmanBallSubstructure_iff.mpr ⟨i, le_trans ?_ hi⟩
      exact edist_le_edist_inducedSubstructure
        ⟨a i, apply_mem_gaifmanBallSubstructure L M a R i⟩ x.1⟩
  invFun y :=
    ⟨⟨y.1, gaifmanBallSubstructure_mono a hm y.2⟩, by
      obtain ⟨i, hi⟩ := mem_gaifmanBallSubstructure_iff.mp y.2
      refine mem_gaifmanBallSubstructure_iff.mpr ⟨i, ?_⟩
      have hiR : (gaifmanGraph L M).edist (a i) y.1 ≤ R :=
        hi.trans (Nat.cast_le.mpr hm)
      rw [edist_gaifmanBallSubstructure_center_eq a R i
        ⟨y.1, gaifmanBallSubstructure_mono a hm y.2⟩ hiR]
      exact hi⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_fun' {_} f _ := isEmptyElim f
  map_rel' {_} _ _ := Iff.rfl

/-- Evaluation of `gaifmanBallSubstructureNestedIso` preserves the underlying element of `M`. -/
@[simp]
theorem gaifmanBallSubstructureNestedIso_apply (L : Language.{u, v}) {M : Type w}
    [L.Structure M] [L.IsRelational] {n : ℕ} (a : Fin n → M) (R m : ℕ) (hm : m ≤ R)
    (x : gaifmanBallSubstructure L (gaifmanBallSubstructure L M a R)
      (fun i ↦ ⟨a i, apply_mem_gaifmanBallSubstructure L M a R i⟩) m) :
    ((gaifmanBallSubstructureNestedIso L a R m hm x :
      gaifmanBallSubstructure L M a m) : M) = x.1.1 := rfl

/-- Evaluation of the inverse of `gaifmanBallSubstructureNestedIso` preserves the underlying
element of `M`. -/
@[simp]
theorem gaifmanBallSubstructureNestedIso_symm_apply (L : Language.{u, v}) {M : Type w}
    [L.Structure M] [L.IsRelational] {n : ℕ} (a : Fin n → M) (R m : ℕ) (hm : m ≤ R)
    (y : gaifmanBallSubstructure L M a m) :
    (((gaifmanBallSubstructureNestedIso L a R m hm).symm y).1 : M) = y.1 := rfl

namespace Equiv

/-- An `L`-isomorphism `e : M ≃[L] N` restricts to a canonical `L`-isomorphism between the
Gaifman `R`-ball substructures around `a` and `e ∘ a`. -/
@[expose] def gaifmanBallSubstructureIso {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [L.IsRelational] (e : M ≃[L] N)
    {n : ℕ} (a : Fin n → M) (R : ℕ) :
    gaifmanBallSubstructure L M a R ≃[L] gaifmanBallSubstructure L N (e ∘ a) R where
  toFun x :=
    ⟨e x.1, by
      obtain ⟨i, hi⟩ := mem_gaifmanBallSubstructure_iff.mp x.2
      refine mem_gaifmanBallSubstructure_iff.mpr ⟨i, ?_⟩
      simpa using hi⟩
  invFun y :=
    ⟨e.symm y.1, by
      obtain ⟨i, hi⟩ := mem_gaifmanBallSubstructure_iff.mp y.2
      refine mem_gaifmanBallSubstructure_iff.mpr ⟨i, ?_⟩
      rw [← edist_gaifmanGraph_eq e (a i) (e.symm y.1), e.apply_symm_apply]
      exact hi⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_fun' {_} f _ := isEmptyElim f
  map_rel' {_} rel xs := e.map_rel rel (fun k ↦ (xs k).1)

/-- Evaluation of `Equiv.gaifmanBallSubstructureIso` applies `e` to the underlying element. -/
@[simp]
theorem gaifmanBallSubstructureIso_apply {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [L.IsRelational] (e : M ≃[L] N)
    {n : ℕ} (a : Fin n → M) (R : ℕ) (x : gaifmanBallSubstructure L M a R) :
    ((gaifmanBallSubstructureIso e a R x : gaifmanBallSubstructure L N (e ∘ a) R) : N) =
      e x.1 := rfl

/-- Evaluation of the inverse of `Equiv.gaifmanBallSubstructureIso` applies `e.symm` to the
underlying element. -/
@[simp]
theorem gaifmanBallSubstructureIso_symm_apply {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [L.IsRelational] (e : M ≃[L] N)
    {n : ℕ} (a : Fin n → M) (R : ℕ) (y : gaifmanBallSubstructure L N (e ∘ a) R) :
    (((gaifmanBallSubstructureIso e a R).symm y : gaifmanBallSubstructure L M a R) : M) =
      e.symm y.1 := rfl

end Equiv

/-! ### Concrete Positive and Sharpness Witnesses -/

private def path4Graph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel path4Graph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- Positive nontrivial witness for geodesic preservation: in the `4`-vertex path graph `0-1-2-3`
viewed as a `Language.graph`-structure, the radius-`2` ball substructure around `0` is a proper
substructure (excluding `3`) in which the non-center vertices `1` and `2` satisfy
`edist 0 1 + edist 1 2 ≤ 2` and retain their ambient Gaifman distance `1`. -/
private theorem exists_edist_gaifmanBallSubstructure_eq_witness :
    ∃ (L : Language.{0, 0}) (_ : L.Structure (Fin 4)) (_ : L.IsRelational)
      (a : Fin 1 → Fin 4) (R : ℕ) (u v : gaifmanBallSubstructure L (Fin 4) a R),
      u.1 ≠ a 0 ∧ v.1 ≠ a 0 ∧
      ((gaifmanBallSubstructure L (Fin 4) a R : L.Substructure (Fin 4)) : Set (Fin 4)) ≠ Set.univ ∧
      (gaifmanGraph L (gaifmanBallSubstructure L (Fin 4) a R)).edist u v =
        (gaifmanGraph L (Fin 4)).edist u.1 v.1 ∧
      (gaifmanGraph L (Fin 4)).edist u.1 v.1 = 1 := by
  let S : Language.graph.Structure (Fin 4) := path4Graph.structure
  have hadj01 : (@gaifmanGraph Language.graph (Fin 4) S).Adj 0 1 := by
    rw [gaifmanGraph_graph_eq]
    decide
  have hadj12 : (@gaifmanGraph Language.graph (Fin 4) S).Adj 1 2 := by
    rw [gaifmanGraph_graph_eq]
    decide
  have hnadj02 : ¬ (@gaifmanGraph Language.graph (Fin 4) S).Adj 0 2 := by
    rw [gaifmanGraph_graph_eq]
    decide
  have hnadj03 : ¬ (@gaifmanGraph Language.graph (Fin 4) S).Adj 0 3 := by
    rw [gaifmanGraph_graph_eq]
    decide
  have hnadj13 : ¬ (@gaifmanGraph Language.graph (Fin 4) S).Adj 1 3 := by
    rw [gaifmanGraph_graph_eq]
    decide
  have hed01 : (@gaifmanGraph Language.graph (Fin 4) S).edist 0 1 = 1 :=
    SimpleGraph.edist_eq_one_iff_adj.mpr hadj01
  have hed12 : (@gaifmanGraph Language.graph (Fin 4) S).edist 1 2 = 1 :=
    SimpleGraph.edist_eq_one_iff_adj.mpr hadj12
  have hed02 : (@gaifmanGraph Language.graph (Fin 4) S).edist 0 2 ≤ 2 := by
    calc (@gaifmanGraph Language.graph (Fin 4) S).edist 0 2
      _ ≤ (@gaifmanGraph Language.graph (Fin 4) S).edist 0 1 +
            (@gaifmanGraph Language.graph (Fin 4) S).edist 1 2 := SimpleGraph.edist_triangle
      _ = 2 := by rw [hed01, hed12]; norm_num
  have hnot3 : (3 : Fin 4) ∉ (@gaifmanBallSubstructure Language.graph (Fin 4) S _ 1 ![0] 2) := by
    rw [mem_gaifmanBallSubstructure_iff]
    push Not
    intro i
    fin_cases i
    change (2 : ℕ∞) < (@gaifmanGraph Language.graph (Fin 4) S).edist 0 3
    rw [SimpleGraph.two_lt_edist_iff]
    refine ⟨by decide, hnadj03, ?_⟩
    ext w
    simp only [SimpleGraph.mem_commonNeighbors, Set.mem_empty_iff_false, iff_false, not_and]
    fin_cases w <;> dsimp only
    · intro h; exact False.elim (h.ne rfl)
    · intro _ h; exact hnadj13 h.symm
    · intro h; exact False.elim (hnadj02 h)
    · intro _ h; exact False.elim (h.ne rfl)
  let u : (@gaifmanBallSubstructure Language.graph (Fin 4) S _ 1 ![0] 2) :=
    ⟨1, mem_gaifmanBallSubstructure_iff.mpr ⟨0, by
      change (@gaifmanGraph Language.graph (Fin 4) S).edist 0 1 ≤ 2
      rw [hed01]
      norm_num⟩⟩
  let v : (@gaifmanBallSubstructure Language.graph (Fin 4) S _ 1 ![0] 2) :=
    ⟨2, mem_gaifmanBallSubstructure_iff.mpr ⟨0, hed02⟩⟩
  refine ⟨Language.graph, S, inferInstance, ![0], 2, u, v,
    show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, ?_, ?_, hed12⟩
  · intro heq
    have hmem : (3 : Fin 4) ∈
        ((@gaifmanBallSubstructure Language.graph (Fin 4) S _ 1 ![0] 2 :
          Language.graph.Substructure (Fin 4)) : Set (Fin 4)) := by
      rw [heq]
      exact Set.mem_univ 3
    exact hnot3 hmem
  · apply @edist_gaifmanBallSubstructure_eq Language.graph (Fin 4) S _ 1 ![0] 2 u v
    refine ⟨0, ?_⟩
    change (@gaifmanGraph Language.graph (Fin 4) S).edist 0 1 +
      (@gaifmanGraph Language.graph (Fin 4) S).edist 1 2 ≤ 2
    rw [hed01, hed12]
    norm_num

/-- Sharpness witness for `edist_gaifmanBallSubstructure_eq`: on `Fin 4` equipped with a binary
edge relation (`3-0` and `3-1`) and a ternary relation (`(0, 1, 2)`), the radius-`1` Gaifman ball
substructure around `3` is `{3, 0, 1}` (excluding `2`), so `edist 3 0 + edist 0 1 = 2 > 1` and
the Gaifman extended distance between `0` and `1` strictly increases from `1` in `Fin 4` to `2` in
the ball substructure. -/
theorem exists_edist_gaifmanBallSubstructure_strict_gt :
    ∃ (L : Language.{0, 0}) (_ : L.Structure (Fin 4)) (_ : L.IsRelational)
      (a : Fin 1 → Fin 4) (R : ℕ) (u v : gaifmanBallSubstructure L (Fin 4) a R),
      ((R : ℕ∞) < (gaifmanGraph L (Fin 4)).edist (a 0) u.1 +
        (gaifmanGraph L (Fin 4)).edist u.1 v.1) ∧
      (gaifmanGraph L (Fin 4)).edist u.1 v.1 <
        (gaifmanGraph L (gaifmanBallSubstructure L (Fin 4) a R)).edist u v := by
  let L : Language.{0, 0} :=
    ⟨fun _ ↦ Empty, fun | 2 => PUnit | 3 => PUnit | _ => Empty⟩
  have hrelL : L.IsRelational := fun _ ↦ inferInstanceAs (IsEmpty Empty)
  let S : L.Structure (Fin 4) :=
    { funMap := fun f ↦ Empty.elim f
      RelMap := fun {n} _ x ↦
        match n with
        | 2 => (x 0 = 3 ∧ x 1 = 0) ∨ (x 0 = 3 ∧ x 1 = 1)
        | 3 => x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 2
        | _ => False }
  have hadj30 : (@gaifmanGraph L (Fin 4) S).Adj 3 0 :=
    ⟨by decide, 2, PUnit.unit, ![3, 0], Or.inl ⟨rfl, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
  have hadj31 : (@gaifmanGraph L (Fin 4) S).Adj 3 1 :=
    ⟨by decide, 2, PUnit.unit, ![3, 1], Or.inr ⟨rfl, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
  have hadj01 : (@gaifmanGraph L (Fin 4) S).Adj 0 1 :=
    ⟨by decide, 3, PUnit.unit, ![0, 1, 2], ⟨rfl, rfl, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
  have hnadj32 : ¬ (@gaifmanGraph L (Fin 4) S).Adj 3 2 := by
    rintro ⟨_, n, rel, t, hrel, ⟨i, hi⟩, ⟨j, hj⟩⟩
    match n with
    | 0 | 1 | n + 4 => exact False.elim hrel
    | 2 =>
      rcases hrel with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · fin_cases j
        · exact absurd (h0.symm.trans hj) (by decide)
        · exact absurd (h1.symm.trans hj) (by decide)
      · fin_cases j
        · exact absurd (h0.symm.trans hj) (by decide)
        · exact absurd (h1.symm.trans hj) (by decide)
    | 3 =>
      rcases hrel with ⟨h0, h1, h2⟩
      fin_cases i
      · exact absurd (h0.symm.trans hi) (by decide)
      · exact absurd (h1.symm.trans hi) (by decide)
      · exact absurd (h2.symm.trans hi) (by decide)
  have hed30 : (@gaifmanGraph L (Fin 4) S).edist 3 0 = 1 :=
    SimpleGraph.edist_eq_one_iff_adj.mpr hadj30
  have hed31 : (@gaifmanGraph L (Fin 4) S).edist 3 1 = 1 :=
    SimpleGraph.edist_eq_one_iff_adj.mpr hadj31
  have hed01 : (@gaifmanGraph L (Fin 4) S).edist 0 1 = 1 :=
    SimpleGraph.edist_eq_one_iff_adj.mpr hadj01
  have hnot2 : (2 : Fin 4) ∉ (@gaifmanBallSubstructure L (Fin 4) S hrelL 1 ![3] 1) := by
    rw [mem_gaifmanBallSubstructure_iff]
    push Not
    intro i
    fin_cases i
    change (1 : ℕ∞) < (@gaifmanGraph L (Fin 4) S).edist 3 2
    rw [← not_le, SimpleGraph.edist_le_one_iff_adj_or_eq]
    exact not_or.mpr ⟨hnadj32, by decide⟩
  let u : (@gaifmanBallSubstructure L (Fin 4) S hrelL 1 ![3] 1) :=
    ⟨0, mem_gaifmanBallSubstructure_iff.mpr ⟨0, by
      change (@gaifmanGraph L (Fin 4) S).edist 3 0 ≤ 1
      rw [hed30]⟩⟩
  let v : (@gaifmanBallSubstructure L (Fin 4) S hrelL 1 ![3] 1) :=
    ⟨1, mem_gaifmanBallSubstructure_iff.mpr ⟨0, by
      change (@gaifmanGraph L (Fin 4) S).edist 3 1 ≤ 1
      rw [hed31]⟩⟩
  have hnadj_uv :
      ¬ (@gaifmanGraph L (@gaifmanBallSubstructure L (Fin 4) S hrelL 1 ![3] 1) _).Adj u v := by
    rintro ⟨_, n, rel, t, hrel, ⟨i, hi⟩, ⟨j, hj⟩⟩
    match n with
    | 0 | 1 | n + 4 => exact False.elim hrel
    | 2 =>
      have ht0 : (t 0).1 = 3 := hrel.elim And.left And.left
      have hti : (t i).1 = 0 := congrArg Subtype.val hi
      fin_cases i <;> dsimp only at hti
      · exact absurd (ht0.symm.trans hti) (by decide)
      · have htj : (t j).1 = 1 := congrArg Subtype.val hj
        fin_cases j <;> dsimp only at htj
        · exact absurd (ht0.symm.trans htj) (by decide)
        · exact absurd (hti.symm.trans htj) (by decide)
    | 3 =>
      have ht2 : (t 2).1 = 2 := hrel.2.2
      exact hnot2 (ht2 ▸ (t 2).2)
  refine ⟨L, S, hrelL, ![3], 1, u, v, ?_, ?_⟩
  · change (1 : ℕ∞) < (@gaifmanGraph L (Fin 4) S).edist 3 0 +
      (@gaifmanGraph L (Fin 4) S).edist 0 1
    rw [hed30, hed01]
    norm_num
  · change (@gaifmanGraph L (Fin 4) S).edist 0 1 <
      (@gaifmanGraph L (@gaifmanBallSubstructure L (Fin 4) S hrelL 1 ![3] 1) _).edist u v
    rw [hed01, ← not_le, SimpleGraph.edist_le_one_iff_adj_or_eq]
    exact not_or.mpr ⟨hnadj_uv, fun h ↦ absurd (congrArg Subtype.val h)
      (show (0 : Fin 4) ≠ 1 by decide)⟩

end PaperLib.FirstOrder.Language
