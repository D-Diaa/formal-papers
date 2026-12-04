module

public import PaperLib.Algebra.Group.PseudogroupQuantale
public import PaperLib.Algebra.Order.InvolutiveQuantale
public import PaperLib.Topology.Homeomorph.OpenPartialHomeomorph.PartialBijection
public import Mathlib.Geometry.Manifold.StructureGroupoid

/-!
# Topological Pseudogroups, Structure Groupoids, and Resende's Quantales

On a topological space $X$, open partial homeomorphism relations form an inverse semigroup and an
abstract pseudogroup `PaperLib.OpenPartialHomeo X` ($\mathcal{I}_{\mathrm{open}}(X)$) under
relational composition, converse, and compatible union, whose idempotent locale is order-isomorphic
to `TopologicalSpace.Opens X` ($\Omega(X)$). Subfamilies closed under the pseudogroup operations
and open restriction form *topological pseudogroups* (`PaperLib.IsTopologicalPseudogroup`,
`PaperLib.TopologicalPseudogroup X`), which correspond via an order isomorphism to
restriction-closed `StructureGroupoid X`s. Passing to the powerset and to the universal
join-completion `CompatibleClosedDownset (PaperLib.OpenPartialHomeo X)`
($\mathcal{L}^\vee(\mathcal{I}_{\mathrm{open}}(X))$) yields Resende's unital involutive and stably
Gelfand quantales. All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.OpenPartialHomeo`, `PaperLib.OpenPartialHomeo.instInverseSemigroup`,
  `PaperLib.OpenPartialHomeo.instPseudogroup`,
  `PaperLib.OpenPartialHomeo.quotientEquivOpenPartialHomeo`,
  `PaperLib.OpenPartialHomeo.opensOrderIsoIdempotents`: the pseudogroup
  $\mathcal{I}_{\mathrm{open}}(X)$, its quotient equivalence, and
  $\Omega(X) \simeq_o E(\mathcal{I}_{\mathrm{open}}(X))$.
- `PaperLib.IsTopologicalPseudogroup`, `PaperLib.TopologicalPseudogroup`,
  `PaperLib.TopologicalPseudogroup.orderIsoClosedUnderRestriction`: complete lattice of topological
  pseudogroups on $X$ and its order isomorphism with restriction-closed `StructureGroupoid X`s.
- `PaperLib.one_set_openPartialHomeo`, `PaperLib.isInvolutiveQuantale_set_openPartialHomeo`,
  `PaperLib.CompatibleClosedDownset.principal_mem_partialUnits`,
  `PaperLib.OpenPartialHomeo.principal_mem_partialUnits`: Resende's powerset and join-completion
  quantales.
- `PaperLib.OpenPartialHomeo.negReal`, `PaperLib.signTopologicalPseudogroup`,
  `PaperLib.bot_lt_signTopologicalPseudogroup`, `PaperLib.signTopologicalPseudogroup_lt_top`,
  `PaperLib.principal_negReal_mem_partialUnits`: concrete witnesses on $\mathbb{R}$.

## References

- M. V. Lawson, *Inverse Semigroups, the Theory of Partial Symmetries*, World Scientific (1998),
  ISBN 981-02-3316-7.
- P. Resende, *Étale groupoids and their quantales*, Advances in Mathematics 208 (2007), 147–209,
  DOI 10.1016/j.aim.2006.02.004.
- J. M. Lee, *Introduction to Smooth Manifolds*, 2nd edition, Graduate Texts in Mathematics 218,
  Springer (2012), DOI 10.1007/978-1-4419-9982-5.
-/

public section

namespace PaperLib

private lemma setRel_comp_self_eq_self_iff_subset_id {X : Type*} {R : _root_.SetRel X X}
    (hR : PaperLib.SetRel.IsPartialBijection R) : R.comp R = R ↔ R ⊆ _root_.SetRel.id := by
  rw [hR.comp_self_eq_self_iff]
  refine ⟨fun h ⟨x, y⟩ hxy ↦ ?_, fun h ↦ Set.Subset.antisymm ?_ ?_⟩
  · rw [h, PaperLib.SetRel.mem_partialId_iff] at hxy; exact hxy.2
  · intro ⟨x, y⟩ hxy; exact PaperLib.SetRel.mem_partialId_iff.mpr ⟨⟨y, hxy⟩, h hxy⟩
  · intro ⟨x, y⟩ hxy; rw [PaperLib.SetRel.mem_partialId_iff] at hxy
    rcases hxy with ⟨⟨z, hxz⟩, rfl⟩; exact (h hxz : x = z) ▸ hxz

section OpenPartialHomeo

open Set _root_.TopologicalSpace _root_.InverseSemigroup

/-- Open partial homeomorphism relations $\mathcal{I}_{\mathrm{open}}(X)$ on a space $X$. -/
@[ext]
structure OpenPartialHomeo (X : Type*) [_root_.TopologicalSpace X] where
  /-- Underlying relational graph $R \subseteq X \times X$. -/
  graph : _root_.SetRel X X
  /-- Proof that `graph` is an open partial homeomorphism relation on $X$. -/
  isOpenPartialHomeomorphRel' : PaperLib.SetRel.IsOpenPartialHomeomorphRel graph

namespace OpenPartialHomeo

variable {X : Type*} [_root_.TopologicalSpace X]

/-- The relational graph of an `OpenPartialHomeo` satisfies
`PaperLib.SetRel.IsOpenPartialHomeomorphRel`. -/
theorem isOpenPartialHomeomorphRel (e : OpenPartialHomeo X) :
    PaperLib.SetRel.IsOpenPartialHomeomorphRel e.graph := e.isOpenPartialHomeomorphRel'

/-- Semigroup structure on $\mathcal{I}_{\mathrm{open}}(X)$ given by relational composition. -/
instance instSemigroup : Semigroup (OpenPartialHomeo X) where
  mul e f := ⟨e.graph.comp f.graph, e.isOpenPartialHomeomorphRel.comp f.isOpenPartialHomeomorphRel⟩
  mul_assoc e f g := OpenPartialHomeo.ext (_root_.SetRel.comp_assoc e.graph f.graph g.graph)

/-- The relational graph of a product `e * f` in `OpenPartialHomeo X` is
`e.graph.comp f.graph`. -/
@[simp, grind =]
lemma graph_mul (e f : OpenPartialHomeo X) :
    (e * f).graph = e.graph.comp f.graph := rfl

/-- `StarMul` structure on $\mathcal{I}_{\mathrm{open}}(X)$ given by relational converse. -/
instance instStarMul : StarMul (OpenPartialHomeo X) where
  star e := ⟨e.graph.inv, e.isOpenPartialHomeomorphRel.inv⟩
  star_involutive e := OpenPartialHomeo.ext (_root_.SetRel.inv_inv (R := e.graph))
  star_mul e f := OpenPartialHomeo.ext (_root_.SetRel.inv_comp e.graph f.graph)

/-- The relational graph of `star e` in `OpenPartialHomeo X` is the converse `e.graph.inv`. -/
@[simp, grind =]
lemma graph_star (e : OpenPartialHomeo X) : (star e).graph = e.graph.inv := rfl

/-- $\mathcal{I}_{\mathrm{open}}(X)$ is an inverse semigroup under composition and converse. -/
instance instInverseSemigroup : _root_.InverseSemigroup (OpenPartialHomeo X) where
  mul_star_mul_self e := OpenPartialHomeo.ext e.isOpenPartialHomeomorphRel.1.comp_inv_comp_self
  comm_of_idempotent {e f} he hf := by
    apply OpenPartialHomeo.ext
    have he_eq := e.isOpenPartialHomeomorphRel.1.eq_partialId_dom_of_comp_self
      (congrArg OpenPartialHomeo.graph he)
    have hf_eq := f.isOpenPartialHomeomorphRel.1.eq_partialId_dom_of_comp_self
      (congrArg OpenPartialHomeo.graph hf)
    rw [graph_mul, graph_mul, he_eq, hf_eq, PaperLib.SetRel.partialId_comp_partialId,
      PaperLib.SetRel.partialId_comp_partialId, inter_comm]

/-- Partial order on $\mathcal{I}_{\mathrm{open}}(X)$ given by graph inclusion. -/
instance instPartialOrder : PartialOrder (OpenPartialHomeo X) :=
  PartialOrder.lift OpenPartialHomeo.graph fun _ _ ↦ OpenPartialHomeo.ext

/-- Inclusion characterization of the partial order on $\mathcal{I}_{\mathrm{open}}(X)$. -/
@[simp, grind =]
theorem le_iff_graph_subset {e f : OpenPartialHomeo X} :
    e ≤ f ↔ e.graph ⊆ f.graph := Iff.rfl

/-- Two open partial homeomorphisms $e, f \in \mathcal{I}_{\mathrm{open}}(X)$ are compatible if and
only if $e^{-1} \circ f \subseteq \Delta_X$ and $e \circ f^{-1} \subseteq \Delta_X$. -/
theorem areCompatible_iff_subset_id {e f : OpenPartialHomeo X} :
    AreCompatible e f ↔
      e.graph.inv.comp f.graph ⊆ _root_.SetRel.id ∧
        e.graph.comp f.graph.inv ⊆ _root_.SetRel.id := by
  rw [areCompatible_iff, mem_idempotents_iff, mem_idempotents_iff, OpenPartialHomeo.ext_iff,
    OpenPartialHomeo.ext_iff]
  simp only [graph_mul, graph_star]
  rw [setRel_comp_self_eq_self_iff_subset_id
      (e.isOpenPartialHomeomorphRel.1.inv.comp f.isOpenPartialHomeomorphRel.1),
    setRel_comp_self_eq_self_iff_subset_id
      (e.isOpenPartialHomeomorphRel.1.comp f.isOpenPartialHomeomorphRel.1.inv)]

/-- Two open partial homeomorphisms $e, f \in \mathcal{I}_{\mathrm{open}}(X)$ are compatible if and
only if the union $e \cup f$ of their graphs is a partial bijection. -/
theorem areCompatible_iff_isPartialBijection_union {e f : OpenPartialHomeo X} :
    AreCompatible e f ↔ PaperLib.SetRel.IsPartialBijection (e.graph ∪ f.graph) := by
  rw [areCompatible_iff_subset_id, PaperLib.SetRel.isPartialBijection_iff]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun x y₁ y₂ hy₁ hy₂ ↦ ?_, fun x₁ x₂ y hx₁ hx₂ ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦
      ⟨fun ⟨y₁, y₂⟩ ⟨x, hy₁x, hxy₂⟩ ↦
          h₁ (Or.inl (_root_.SetRel.mem_inv.mp hy₁x)) (Or.inr hxy₂),
       fun ⟨x₁, x₂⟩ ⟨y, hx₁y, hyx₂⟩ ↦
          h₂ (Or.inl hx₁y) (Or.inr (_root_.SetRel.mem_inv.mp hyx₂))⟩⟩
  · rcases hy₁ with hy₁ | hy₁ <;> rcases hy₂ with hy₂ | hy₂
    · exact e.isOpenPartialHomeomorphRel.1.1 hy₁ hy₂
    · exact _root_.SetRel.mem_id.mp
        (h₁ (_root_.SetRel.mem_comp.mpr ⟨x, _root_.SetRel.mem_inv.mpr hy₁, hy₂⟩))
    · exact (_root_.SetRel.mem_id.mp
        (h₁ (_root_.SetRel.mem_comp.mpr ⟨x, _root_.SetRel.mem_inv.mpr hy₂, hy₁⟩))).symm
    · exact f.isOpenPartialHomeomorphRel.1.1 hy₁ hy₂
  · rcases hx₁ with hx₁ | hx₁ <;> rcases hx₂ with hx₂ | hx₂
    · exact e.isOpenPartialHomeomorphRel.1.2 hx₁ hx₂
    · exact _root_.SetRel.mem_id.mp
        (h₂ (_root_.SetRel.mem_comp.mpr ⟨y, hx₁, _root_.SetRel.mem_inv.mpr hx₂⟩))
    · exact (_root_.SetRel.mem_id.mp
        (h₂ (_root_.SetRel.mem_comp.mpr ⟨y, hx₂, _root_.SetRel.mem_inv.mpr hx₁⟩))).symm
    · exact f.isOpenPartialHomeomorphRel.1.2 hx₁ hx₂

/-- The union of graphs of any compatible subset
$\mathcal{F} \subseteq \mathcal{I}_{\mathrm{open}}(X)$ is an open partial homeomorphism
relation. -/
theorem isOpenPartialHomeomorphRel_biUnion {ℱ : Set (OpenPartialHomeo X)}
    (hℱ : IsCompatibleSet ℱ) :
    PaperLib.SetRel.IsOpenPartialHomeomorphRel (⋃ e ∈ ℱ, e.graph) := by
  refine ⟨⟨fun x y₁ y₂ hy₁ hy₂ ↦ ?_, fun x₁ x₂ y hx₁ hx₂ ↦ ?_⟩, fun U hU ↦ ?_, fun U hU ↦ ?_⟩
  · rcases mem_iUnion₂.mp hy₁ with ⟨e, heℱ, hxy₁⟩
    rcases mem_iUnion₂.mp hy₂ with ⟨f, hfℱ, hxy₂⟩
    exact _root_.SetRel.mem_id.mp ((areCompatible_iff_subset_id.mp (hℱ heℱ hfℱ)).1
      (_root_.SetRel.mem_comp.mpr ⟨x, _root_.SetRel.mem_inv.mpr hxy₁, hxy₂⟩))
  · rcases mem_iUnion₂.mp hx₁ with ⟨e, heℱ, hx₁y⟩
    rcases mem_iUnion₂.mp hx₂ with ⟨f, hfℱ, hx₂y⟩
    exact _root_.SetRel.mem_id.mp ((areCompatible_iff_subset_id.mp (hℱ heℱ hfℱ)).2
      (_root_.SetRel.mem_comp.mpr ⟨y, hx₁y, _root_.SetRel.mem_inv.mpr hx₂y⟩))
  · have h_eq : _root_.SetRel.preimage (⋃ e ∈ ℱ, e.graph) U = ⋃ e ∈ ℱ, e.graph.preimage U := by
      ext x; simp only [_root_.SetRel.mem_preimage, mem_iUnion, exists_prop]
      exact ⟨fun ⟨y, hyU, e, he, h⟩ ↦ ⟨e, he, y, hyU, h⟩,
        fun ⟨e, he, y, hyU, h⟩ ↦ ⟨y, hyU, e, he, h⟩⟩
    rw [h_eq]; exact isOpen_biUnion fun e _ ↦ e.isOpenPartialHomeomorphRel.2.1 hU
  · have h_eq : _root_.SetRel.image (⋃ e ∈ ℱ, e.graph) U = ⋃ e ∈ ℱ, e.graph.image U := by
      ext y; simp only [_root_.SetRel.mem_image, mem_iUnion, exists_prop]
      exact ⟨fun ⟨x, hxU, e, he, h⟩ ↦ ⟨e, he, x, hxU, h⟩,
        fun ⟨e, he, x, hxU, h⟩ ↦ ⟨x, hxU, e, he, h⟩⟩
    rw [h_eq]; exact isOpen_biUnion fun e _ ↦ e.isOpenPartialHomeomorphRel.2.2 hU

/-- Supremum operator on $\mathcal{I}_{\mathrm{open}}(X)$ given by compatible graph union. -/
noncomputable instance instSupSet : SupSet (OpenPartialHomeo X) where
  sSup ℱ :=
    have := Classical.propDecidable (IsCompatibleSet ℱ)
    if hℱ : IsCompatibleSet ℱ then ⟨⋃ e ∈ ℱ, e.graph, isOpenPartialHomeomorphRel_biUnion hℱ⟩
    else ⟨∅, PaperLib.SetRel.isOpenPartialHomeomorphRel_empty⟩

/-- Graph of `sSup ℱ` for a compatible subset of $\mathcal{I}_{\mathrm{open}}(X)$. -/
theorem graph_sSup_of_isCompatibleSet {ℱ : Set (OpenPartialHomeo X)} (hℱ : IsCompatibleSet ℱ) :
    (sSup ℱ).graph = ⋃ e ∈ ℱ, e.graph := by classical simp only [sSup, hℱ, ↓reduceDIte]

/-- $\mathcal{I}_{\mathrm{open}}(X)$ forms a pseudogroup under relational composition, converse, and
compatible graph union. -/
noncomputable instance instPseudogroup : Pseudogroup (OpenPartialHomeo X) where
  le_iff_eq_mul_star_self s t := by
    rw [le_iff_graph_subset, s.isOpenPartialHomeomorphRel.1.sub_iff_eq_comp_inv_comp
      t.isOpenPartialHomeomorphRel.1]
    exact ⟨fun h ↦ OpenPartialHomeo.ext h, fun h ↦ congrArg OpenPartialHomeo.graph h⟩
  isLUB_sSup {ℱ} hℱ := by
    refine ⟨fun e he ↦ ?_, fun b hb ↦ ?_⟩ <;>
      rw [le_iff_graph_subset, graph_sSup_of_isCompatibleSet hℱ]
    · exact subset_biUnion_of_mem he
    · exact iUnion₂_subset fun e he ↦ hb he
  mul_sSup_of_isCompatibleSet s {ℱ} hℱ := OpenPartialHomeo.ext <| by
    rw [graph_mul, graph_sSup_of_isCompatibleSet hℱ,
      graph_sSup_of_isCompatibleSet (isCompatibleSet_image_mul_left hℱ s)]
    ext ⟨x, z⟩; simp only [_root_.SetRel.mem_comp, mem_iUnion, mem_image, exists_prop]
    exact ⟨fun ⟨y, hxy, e, he, hyz⟩ ↦ ⟨s * e, ⟨e, he, rfl⟩, y, hxy, hyz⟩,
      fun ⟨_, ⟨e, he, rfl⟩, y, hxy, hyz⟩ ↦ ⟨y, hxy, e, he, hyz⟩⟩
  sSup_mul_of_isCompatibleSet {ℱ} hℱ s := OpenPartialHomeo.ext <| by
    rw [graph_mul, graph_sSup_of_isCompatibleSet hℱ,
      graph_sSup_of_isCompatibleSet (isCompatibleSet_image_mul_right hℱ s)]
    ext ⟨x, z⟩; simp only [_root_.SetRel.mem_comp, mem_iUnion, mem_image, exists_prop]
    exact ⟨fun ⟨y, ⟨e, he, hxy⟩, hyz⟩ ↦ ⟨e * s, ⟨e, he, rfl⟩, y, hxy, hyz⟩,
      fun ⟨_, ⟨e, he, rfl⟩, y, hxy, hyz⟩ ↦ ⟨y, ⟨e, he, hxy⟩, hyz⟩⟩

/-- Monoid structure on $\mathcal{I}_{\mathrm{open}}(X)$ inherited from its pseudogroup. -/
noncomputable instance instMonoid : Monoid (OpenPartialHomeo X) := Pseudogroup.instMonoid

/-- Open partial identity $\iota(U) = \Delta_U \in \mathcal{I}_{\mathrm{open}}(X)$ for open $U$. -/
@[expose]
def ofOpen {U : Set X} (hU : IsOpen U) : OpenPartialHomeo X :=
  ⟨PaperLib.SetRel.partialId U, PaperLib.SetRel.isOpenPartialHomeomorphRel_partialId hU⟩

/-- Definitional characterization of `PaperLib.OpenPartialHomeo.ofOpen`. -/
lemma ofOpen_def {U : Set X} (hU : IsOpen U) :
    ofOpen hU =
      ⟨PaperLib.SetRel.partialId U, PaperLib.SetRel.isOpenPartialHomeomorphRel_partialId hU⟩ := rfl

/-- The relational graph of `ofOpen hU` is the partial identity `PaperLib.SetRel.partialId U`. -/
@[simp, grind =]
lemma graph_ofOpen {U : Set X} (hU : IsOpen U) :
    (ofOpen hU).graph = PaperLib.SetRel.partialId U := rfl

/-- Every open partial identity $\Delta_U$ is an idempotent of $\mathcal{I}_{\mathrm{open}}(X)$. -/
theorem ofOpen_mem_idempotents {U : Set X} (hU : IsOpen U) :
    ofOpen hU ∈ idempotents (OpenPartialHomeo X) := OpenPartialHomeo.ext (by simp)

/-- The product of two open partial identities `ofOpen hU` and `ofOpen hV` is
`ofOpen (hU.inter hV)`. -/
@[simp, grind =]
lemma ofOpen_mul_ofOpen {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) :
    ofOpen hU * ofOpen hV = ofOpen (hU.inter hV) :=
  OpenPartialHomeo.ext (PaperLib.SetRel.partialId_comp_partialId U V)

/-- Every open partial identity `ofOpen hU` is self-adjoint under `star`. -/
@[simp, grind =]
lemma star_ofOpen {U : Set X} (hU : IsOpen U) : star (ofOpen hU) = ofOpen hU :=
  OpenPartialHomeo.ext (PaperLib.SetRel.inv_partialId U)

/-- Open partial identities satisfy $\Delta_U \le \Delta_V \iff U \subseteq V$. -/
@[grind =]
theorem ofOpen_le_ofOpen_iff {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) :
    ofOpen hU ≤ ofOpen hV ↔ U ⊆ V := PaperLib.SetRel.partialId_subset_partialId_iff

/-- The multiplicative identity of $\mathcal{I}_{\mathrm{open}}(X)$ has graph $\Delta_X$. -/
@[simp, grind =]
theorem graph_one : (1 : OpenPartialHomeo X).graph = _root_.SetRel.id := by
  have hone := ofOpen_mem_idempotents (isOpen_univ : IsOpen (Set.univ : Set X))
  refine Subset.antisymm ?_ (by
    rw [← PaperLib.SetRel.partialId_univ]
    exact le_iff_graph_subset.mp
      (Pseudogroup.le_sSup_of_isCompatibleSet isCompatibleSet_idempotents hone))
  rw [Pseudogroup.one_eq_sSup_idempotents,
    graph_sSup_of_isCompatibleSet isCompatibleSet_idempotents]
  refine iUnion₂_subset fun e he ↦ ?_
  rw [e.isOpenPartialHomeomorphRel.1.eq_partialId_dom_of_comp_self
    (congrArg OpenPartialHomeo.graph he)]
  exact fun ⟨_, _⟩ h ↦ h.2

/-- $1_{\mathcal{I}_{\mathrm{open}}(X)}$ equals the partial identity $\Delta_X$ on `Set.univ`. -/
theorem one_eq_ofOpen_univ :
    (1 : OpenPartialHomeo X) = ofOpen (isOpen_univ : IsOpen (Set.univ : Set X)) :=
  OpenPartialHomeo.ext (by simp)

/-- $E(\mathcal{I}_{\mathrm{open}}(X))$ equals the family $\{\Delta_U \mid U \in \Omega(X)\}$. -/
theorem idempotents_eq_range_ofOpen :
    idempotents (OpenPartialHomeo X) =
      Set.range fun U : _root_.TopologicalSpace.Opens X ↦ ofOpen U.isOpen := by
  ext e
  refine ⟨fun he ↦ ⟨⟨e.graph.dom, e.isOpenPartialHomeomorphRel.isOpen_dom⟩,
    OpenPartialHomeo.ext (e.isOpenPartialHomeomorphRel.1.eq_partialId_dom_of_comp_self
      (congrArg OpenPartialHomeo.graph he)).symm⟩, ?_⟩
  rintro ⟨U, rfl⟩; exact ofOpen_mem_idempotents U.isOpen

variable (X) in
/-- Order isomorphism $\Omega(X) \simeq_o E(\mathcal{I}_{\mathrm{open}}(X))$ with inverse
$E \mapsto \mathrm{dom}(E)$. -/
@[expose, simps]
def opensOrderIsoIdempotents :
    _root_.TopologicalSpace.Opens X ≃o idempotents (OpenPartialHomeo X) where
  toFun U := ⟨ofOpen U.isOpen, ofOpen_mem_idempotents U.isOpen⟩
  invFun e := ⟨e.val.graph.dom, e.val.isOpenPartialHomeomorphRel.isOpen_dom⟩
  left_inv U := _root_.TopologicalSpace.Opens.ext (PaperLib.SetRel.dom_partialId (U : Set X))
  right_inv e := Subtype.ext <| OpenPartialHomeo.ext
    (e.val.isOpenPartialHomeomorphRel.1.eq_partialId_dom_of_comp_self
      (congrArg OpenPartialHomeo.graph e.prop)).symm
  map_rel_iff' {U V} := ofOpen_le_ofOpen_iff U.isOpen V.isOpen

/-- Bundles an `OpenPartialHomeomorph X X` as an element of $\mathcal{I}_{\mathrm{open}}(X)$. -/
@[expose]
def ofOpenPartialHomeomorph (e : _root_.OpenPartialHomeomorph X X) : OpenPartialHomeo X :=
  ⟨PaperLib.OpenPartialHomeomorph.graph e,
    PaperLib.OpenPartialHomeomorph.isOpenPartialHomeomorphRel_graph e⟩

/-- Definitional characterization of `PaperLib.OpenPartialHomeo.ofOpenPartialHomeomorph`. -/
lemma ofOpenPartialHomeomorph_def (e : _root_.OpenPartialHomeomorph X X) :
    ofOpenPartialHomeomorph e =
      ⟨PaperLib.OpenPartialHomeomorph.graph e,
        PaperLib.OpenPartialHomeomorph.isOpenPartialHomeomorphRel_graph e⟩ := rfl

/-- The relational graph of `ofOpenPartialHomeomorph e` is
`PaperLib.OpenPartialHomeomorph.graph e`. -/
@[simp, grind =]
lemma graph_ofOpenPartialHomeomorph (e : _root_.OpenPartialHomeomorph X X) :
    (ofOpenPartialHomeomorph e).graph = PaperLib.OpenPartialHomeomorph.graph e := rfl

/-- `ofOpenPartialHomeomorph` sends `OpenPartialHomeomorph.refl X` to `1`. -/
@[simp, grind =]
lemma ofOpenPartialHomeomorph_refl :
    ofOpenPartialHomeomorph (_root_.OpenPartialHomeomorph.refl X) = 1 :=
  OpenPartialHomeo.ext (by simp)

/-- `ofOpenPartialHomeomorph` sends `OpenPartialHomeomorph.ofSet U hU` to `ofOpen hU`. -/
@[simp, grind =]
lemma ofOpenPartialHomeomorph_ofSet (U : Set X) (hU : IsOpen U) :
    ofOpenPartialHomeomorph (_root_.OpenPartialHomeomorph.ofSet U hU) = ofOpen hU :=
  OpenPartialHomeo.ext (PaperLib.OpenPartialHomeomorph.graph_ofSet U hU)

/-- `ofOpenPartialHomeomorph` sends inversion `e.symm` to `star (ofOpenPartialHomeomorph e)`. -/
@[simp, grind =]
lemma ofOpenPartialHomeomorph_symm (e : _root_.OpenPartialHomeomorph X X) :
    ofOpenPartialHomeomorph e.symm = star (ofOpenPartialHomeomorph e) :=
  OpenPartialHomeo.ext (PaperLib.OpenPartialHomeomorph.graph_symm e)

/-- `ofOpenPartialHomeomorph` maps `trans` to multiplication in
$\mathcal{I}_{\mathrm{open}}(X)$. -/
theorem ofOpenPartialHomeomorph_trans (e e' : _root_.OpenPartialHomeomorph X X) :
    ofOpenPartialHomeomorph (e.trans e') =
      ofOpenPartialHomeomorph e * ofOpenPartialHomeomorph e' :=
  OpenPartialHomeo.ext (PaperLib.OpenPartialHomeomorph.graph_trans e e')

/-- Restricting an `OpenPartialHomeomorph` to open $U$ corresponds to left multiplication by
`ofOpen hU`. -/
theorem ofOpenPartialHomeomorph_restr (e : _root_.OpenPartialHomeomorph X X)
    {U : Set X} (hU : IsOpen U) :
    ofOpenPartialHomeomorph (e.restr U) = ofOpen hU * ofOpenPartialHomeomorph e :=
  OpenPartialHomeo.ext (PaperLib.OpenPartialHomeomorph.graph_restr e hU)

/-- Two bundled open partial homeomorphisms define the same element of
$\mathcal{I}_{\mathrm{open}}(X)$ if and only if `e₁ ≈ e₂`. -/
@[grind =]
theorem ofOpenPartialHomeomorph_eq_iff {e₁ e₂ : _root_.OpenPartialHomeomorph X X} :
    ofOpenPartialHomeomorph e₁ = ofOpenPartialHomeomorph e₂ ↔ e₁ ≈ e₂ :=
  OpenPartialHomeo.ext_iff.trans PaperLib.OpenPartialHomeomorph.graph_eq_graph_iff_eqOnSource

/-- Reconstructs a bundled `OpenPartialHomeomorph X X` with graph `e.graph` from `e`. -/
noncomputable def toOpenPartialHomeomorph (e : OpenPartialHomeo X) :
    _root_.OpenPartialHomeomorph X X :=
  e.isOpenPartialHomeomorphRel.toOpenPartialHomeomorphSelf

/-- Definitional characterization of `PaperLib.OpenPartialHomeo.toOpenPartialHomeomorph`. -/
lemma toOpenPartialHomeomorph_def (e : OpenPartialHomeo X) :
    e.toOpenPartialHomeomorph = e.isOpenPartialHomeomorphRel.toOpenPartialHomeomorphSelf := by
  rfl

/-- The source of `e.toOpenPartialHomeomorph` is the relational domain `e.graph.dom`. -/
@[simp, grind =]
lemma toOpenPartialHomeomorph_source (e : OpenPartialHomeo X) :
    e.toOpenPartialHomeomorph.source = e.graph.dom :=
  e.isOpenPartialHomeomorphRel.toOpenPartialHomeomorphSelf_source

/-- The target of `e.toOpenPartialHomeomorph` is the relational range `e.graph.cod`. -/
@[simp, grind =]
lemma toOpenPartialHomeomorph_target (e : OpenPartialHomeo X) :
    e.toOpenPartialHomeomorph.target = e.graph.cod :=
  e.isOpenPartialHomeomorphRel.toOpenPartialHomeomorphSelf_target

/-- The relational graph of `e.toOpenPartialHomeomorph` recovers `e.graph`. -/
@[simp, grind =]
lemma graph_toOpenPartialHomeomorph (e : OpenPartialHomeo X) :
    PaperLib.OpenPartialHomeomorph.graph e.toOpenPartialHomeomorph = e.graph :=
  e.isOpenPartialHomeomorphRel.graph_toOpenPartialHomeomorphSelf

/-- Taking the relational graph of `e.toOpenPartialHomeomorph` recovers `e`. -/
@[simp, grind =]
theorem ofOpenPartialHomeomorph_toOpenPartialHomeomorph (e : OpenPartialHomeo X) :
    ofOpenPartialHomeomorph e.toOpenPartialHomeomorph = e :=
  OpenPartialHomeo.ext e.graph_toOpenPartialHomeomorph

/-- Reconstructing an `OpenPartialHomeomorph` from `ofOpenPartialHomeomorph e` recovers `e` up to
source-equivalence. -/
theorem toOpenPartialHomeomorph_ofOpenPartialHomeomorph (e : _root_.OpenPartialHomeomorph X X) :
    (ofOpenPartialHomeomorph e).toOpenPartialHomeomorph ≈ e :=
  PaperLib.OpenPartialHomeomorph.graph_eq_graph_iff_eqOnSource.mp
    (graph_toOpenPartialHomeomorph (ofOpenPartialHomeomorph e))

variable (X) in
/-- Equivalence between `Quotient eqOnSourceSetoid` and `PaperLib.OpenPartialHomeo X`. -/
noncomputable def quotientEquivOpenPartialHomeo :
    Quotient (_root_.OpenPartialHomeomorph.eqOnSourceSetoid (X := X) (Y := X)) ≃
      OpenPartialHomeo X where
  toFun := Quotient.lift ofOpenPartialHomeomorph fun _ _ h ↦ ofOpenPartialHomeomorph_eq_iff.mpr h
  invFun e := Quotient.mk'' e.toOpenPartialHomeomorph
  left_inv := Quotient.ind fun e ↦
    Quotient.sound (toOpenPartialHomeomorph_ofOpenPartialHomeomorph e)
  right_inv := ofOpenPartialHomeomorph_toOpenPartialHomeomorph

/-- Evaluation of `PaperLib.OpenPartialHomeo.quotientEquivOpenPartialHomeo` on a quotient class
`Quotient.mk'' e`. -/
@[simp, grind =]
lemma quotientEquivOpenPartialHomeo_mk (e : _root_.OpenPartialHomeomorph X X) :
    quotientEquivOpenPartialHomeo X (Quotient.mk'' e) = ofOpenPartialHomeomorph e := by
  rfl

/-- Evaluation of the inverse of `PaperLib.OpenPartialHomeo.quotientEquivOpenPartialHomeo` on an
element of `OpenPartialHomeo X`. -/
@[simp, grind =]
lemma quotientEquivOpenPartialHomeo_symm_apply (e : OpenPartialHomeo X) :
    (quotientEquivOpenPartialHomeo X).symm e = Quotient.mk'' e.toOpenPartialHomeomorph := by
  rfl

end OpenPartialHomeo
end OpenPartialHomeo

section UnbundledTopologicalPseudogroup

open Set _root_.TopologicalSpace _root_.InverseSemigroup
variable {X : Type*} [_root_.TopologicalSpace X]

/-- A subset $\mathcal{G} \subseteq \mathcal{I}_{\mathrm{open}}(X)$ is a *topological pseudogroup*
on $X$ if it contains $\Delta_X$ and is closed under composition, converse, open restriction, and
compatible unions. -/
@[expose]
def IsTopologicalPseudogroup (𝒢 : Set (OpenPartialHomeo X)) : Prop :=
  (1 : OpenPartialHomeo X) ∈ 𝒢 ∧
    (∀ ⦃e f⦄, e ∈ 𝒢 → f ∈ 𝒢 → e * f ∈ 𝒢) ∧
      (∀ ⦃e⦄, e ∈ 𝒢 → star e ∈ 𝒢) ∧
        (∀ ⦃U : Set X⦄ (hU : IsOpen U) ⦃e⦄, e ∈ 𝒢 → OpenPartialHomeo.ofOpen hU * e ∈ 𝒢) ∧
          (∀ ⦃ℱ : Set (OpenPartialHomeo X)⦄, IsCompatibleSet ℱ → ℱ ⊆ 𝒢 → sSup ℱ ∈ 𝒢)

/-- Definitional characterization of `PaperLib.IsTopologicalPseudogroup`. -/
lemma isTopologicalPseudogroup_def (𝒢 : Set (OpenPartialHomeo X)) :
    IsTopologicalPseudogroup 𝒢 =
      ((1 : OpenPartialHomeo X) ∈ 𝒢 ∧ (∀ ⦃e f⦄, e ∈ 𝒢 → f ∈ 𝒢 → e * f ∈ 𝒢) ∧
        (∀ ⦃e⦄, e ∈ 𝒢 → star e ∈ 𝒢) ∧
        (∀ ⦃U : Set X⦄ (hU : IsOpen U) ⦃e⦄, e ∈ 𝒢 → OpenPartialHomeo.ofOpen hU * e ∈ 𝒢) ∧
        (∀ ⦃ℱ : Set (OpenPartialHomeo X)⦄, IsCompatibleSet ℱ → ℱ ⊆ 𝒢 → sSup ℱ ∈ 𝒢)) := rfl

/-- Characterization of `PaperLib.IsTopologicalPseudogroup` by closure under identity,
multiplication, converse, open restriction, and compatible joins. -/
@[grind =]
lemma isTopologicalPseudogroup_iff {𝒢 : Set (OpenPartialHomeo X)} :
    IsTopologicalPseudogroup 𝒢 ↔
      (1 : OpenPartialHomeo X) ∈ 𝒢 ∧ (∀ ⦃e f⦄, e ∈ 𝒢 → f ∈ 𝒢 → e * f ∈ 𝒢) ∧
        (∀ ⦃e⦄, e ∈ 𝒢 → star e ∈ 𝒢) ∧
        (∀ ⦃U : Set X⦄ (hU : IsOpen U) ⦃e⦄, e ∈ 𝒢 → OpenPartialHomeo.ofOpen hU * e ∈ 𝒢) ∧
        (∀ ⦃ℱ : Set (OpenPartialHomeo X)⦄, IsCompatibleSet ℱ → ℱ ⊆ 𝒢 → sSup ℱ ∈ 𝒢) := Iff.rfl

namespace IsTopologicalPseudogroup

variable {𝒢 𝒢₁ 𝒢₂ : Set (OpenPartialHomeo X)}

/-- Every topological pseudogroup contains the open partial identity `OpenPartialHomeo.ofOpen hU`
for every open subset `U` of `X`. -/
lemma ofOpen_mem (h𝒢 : IsTopologicalPseudogroup 𝒢) {U : Set X} (hU : IsOpen U) :
    OpenPartialHomeo.ofOpen hU ∈ 𝒢 := by simpa only [mul_one] using h𝒢.2.2.2.1 hU h𝒢.1

/-- Every topological pseudogroup on $X$ contains $\{\Delta_U \mid U \in \Omega(X)\}$. -/
theorem range_ofOpen_subset (h𝒢 : IsTopologicalPseudogroup 𝒢) :
    (Set.range fun U : _root_.TopologicalSpace.Opens X ↦ OpenPartialHomeo.ofOpen U.isOpen) ⊆ 𝒢 := by
  rintro _ ⟨U, rfl⟩; exact h𝒢.ofOpen_mem U.isOpen

/-- The intersection of two topological pseudogroups on $X$ is a topological pseudogroup. -/
theorem inter (h₁ : IsTopologicalPseudogroup 𝒢₁) (h₂ : IsTopologicalPseudogroup 𝒢₂) :
    IsTopologicalPseudogroup (𝒢₁ ∩ 𝒢₂) :=
  ⟨⟨h₁.1, h₂.1⟩, fun _ _ he hf ↦ ⟨h₁.2.1 he.1 hf.1, h₂.2.1 he.2 hf.2⟩,
    fun _ he ↦ ⟨h₁.2.2.1 he.1, h₂.2.2.1 he.2⟩,
    fun _ hU _ he ↦ ⟨h₁.2.2.2.1 hU he.1, h₂.2.2.2.1 hU he.2⟩,
    fun _ hℱ hsub ↦ ⟨h₁.2.2.2.2 hℱ fun _ he ↦ (hsub he).1,
      h₂.2.2.2.2 hℱ fun _ he ↦ (hsub he).2⟩⟩

end IsTopologicalPseudogroup

variable (X) in
/-- The full family $\mathcal{I}_{\mathrm{open}}(X)$ (`Set.univ`) is a topological pseudogroup. -/
theorem isTopologicalPseudogroup_univ :
    IsTopologicalPseudogroup (Set.univ : Set (OpenPartialHomeo X)) :=
  ⟨trivial, fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩

variable (X) in
/-- The open-identity family $\{\Delta_U \mid U \in \Omega(X)\}$ is a topological pseudogroup. -/
theorem isTopologicalPseudogroup_range_ofOpen :
    IsTopologicalPseudogroup
      (Set.range fun U : _root_.TopologicalSpace.Opens X ↦ OpenPartialHomeo.ofOpen U.isOpen) := by
  refine ⟨⟨⊤, OpenPartialHomeo.one_eq_ofOpen_univ.symm⟩, ?_, ?_, ?_, ?_⟩
  · rintro _ _ ⟨U, rfl⟩ ⟨V, rfl⟩
    exact ⟨U ⊓ V, (OpenPartialHomeo.ofOpen_mul_ofOpen U.isOpen V.isOpen).symm⟩
  · rintro _ ⟨U, rfl⟩; exact ⟨U, (OpenPartialHomeo.star_ofOpen U.isOpen).symm⟩
  · rintro U hU _ ⟨V, rfl⟩
    exact ⟨⟨U, hU⟩ ⊓ V, (OpenPartialHomeo.ofOpen_mul_ofOpen hU V.isOpen).symm⟩
  · intro ℱ _ hsub
    rw [← OpenPartialHomeo.idempotents_eq_range_ofOpen] at hsub ⊢
    exact Pseudogroup.sSup_mem_idempotents hsub

/-- Arbitrary set intersections of topological pseudogroups on $X$ are topological pseudogroups. -/
theorem isTopologicalPseudogroup_sInter {𝒮 : Set (Set (OpenPartialHomeo X))}
    (h𝒮 : ∀ 𝒢 ∈ 𝒮, IsTopologicalPseudogroup 𝒢) : IsTopologicalPseudogroup (⋂₀ 𝒮) :=
  ⟨fun 𝒢 h𝒢 ↦ (h𝒮 𝒢 h𝒢).1,
    fun _ _ he hf 𝒢 h𝒢 ↦ (h𝒮 𝒢 h𝒢).2.1 (he 𝒢 h𝒢) (hf 𝒢 h𝒢),
    fun _ he 𝒢 h𝒢 ↦ (h𝒮 𝒢 h𝒢).2.2.1 (he 𝒢 h𝒢),
    fun _ hU _ he 𝒢 h𝒢 ↦ (h𝒮 𝒢 h𝒢).2.2.2.1 hU (he 𝒢 h𝒢),
    fun _ hℱ hsub 𝒢 h𝒢 ↦ (h𝒮 𝒢 h𝒢).2.2.2.2 hℱ fun _ he ↦ hsub he 𝒢 h𝒢⟩

/-- Arbitrary indexed intersections of topological pseudogroups are topological pseudogroups. -/
theorem isTopologicalPseudogroup_iInter {ι : Sort*} {𝒢 : ι → Set (OpenPartialHomeo X)}
    (h𝒢 : ∀ i, IsTopologicalPseudogroup (𝒢 i)) : IsTopologicalPseudogroup (⋂ i, 𝒢 i) := by
  rw [← sInter_range]; exact isTopologicalPseudogroup_sInter fun _ ⟨i, hi⟩ ↦ hi ▸ h𝒢 i

end UnbundledTopologicalPseudogroup

section BundledTopologicalPseudogroup

open Set _root_.TopologicalSpace _root_.InverseSemigroup

/-- A bundled topological pseudogroup on a topological space $X$. -/
@[ext]
structure TopologicalPseudogroup (X : Type*) [_root_.TopologicalSpace X] where
  /-- Underlying subset $\mathcal{G} \subseteq \mathcal{I}_{\mathrm{open}}(X)$. -/
  carrier : Set (OpenPartialHomeo X)
  /-- Proof that `carrier` satisfies `IsTopologicalPseudogroup`. -/
  isTopologicalPseudogroup' : IsTopologicalPseudogroup carrier

section LatticeAndGroupoid

variable {X : Type*} [_root_.TopologicalSpace X]

namespace TopologicalPseudogroup

/-- `SetLike` instance on `TopologicalPseudogroup X`. -/
instance instSetLike : SetLike (TopologicalPseudogroup X) (OpenPartialHomeo X) where
  coe := carrier
  coe_injective _ _ := TopologicalPseudogroup.ext

/-- Coercion of `TopologicalPseudogroup.mk c hc` to a set is `c`. -/
@[simp, grind =]
lemma coe_mk (c : Set (OpenPartialHomeo X)) (hc : IsTopologicalPseudogroup c) :
    ((⟨c, hc⟩ : TopologicalPseudogroup X) : Set (OpenPartialHomeo X)) = c := rfl

/-- Membership in `TopologicalPseudogroup.mk c hc` is membership in `c`. -/
@[simp, grind =]
lemma mem_mk {c : Set (OpenPartialHomeo X)} {hc : IsTopologicalPseudogroup c}
    {e : OpenPartialHomeo X} : e ∈ (⟨c, hc⟩ : TopologicalPseudogroup X) ↔ e ∈ c := Iff.rfl

/-- Carrier of a bundled `TopologicalPseudogroup` satisfies `IsTopologicalPseudogroup`. -/
theorem isTopologicalPseudogroup (𝒢 : TopologicalPseudogroup X) :
    IsTopologicalPseudogroup (𝒢 : Set (OpenPartialHomeo X)) := 𝒢.isTopologicalPseudogroup'

/-- Every bundled topological pseudogroup contains the identity element `1`. -/
lemma one_mem (𝒢 : TopologicalPseudogroup X) : (1 : OpenPartialHomeo X) ∈ 𝒢 :=
  𝒢.isTopologicalPseudogroup.1

/-- Every bundled topological pseudogroup is closed under composition (`*`). -/
lemma mul_mem (𝒢 : TopologicalPseudogroup X) {e f : OpenPartialHomeo X}
    (he : e ∈ 𝒢) (hf : f ∈ 𝒢) : e * f ∈ 𝒢 := 𝒢.isTopologicalPseudogroup.2.1 he hf

/-- Every bundled topological pseudogroup is closed under converse (`star`). -/
lemma star_mem (𝒢 : TopologicalPseudogroup X) {e : OpenPartialHomeo X} (he : e ∈ 𝒢) :
    star e ∈ 𝒢 := 𝒢.isTopologicalPseudogroup.2.2.1 he

/-- Every bundled topological pseudogroup is closed under open restriction `ofOpen hU * e`. -/
lemma ofOpen_mul_mem (𝒢 : TopologicalPseudogroup X) {U : Set X} (hU : IsOpen U)
    {e : OpenPartialHomeo X} (he : e ∈ 𝒢) : OpenPartialHomeo.ofOpen hU * e ∈ 𝒢 :=
  𝒢.isTopologicalPseudogroup.2.2.2.1 hU he

/-- Every bundled topological pseudogroup contains every open partial identity `ofOpen hU`. -/
lemma ofOpen_mem (𝒢 : TopologicalPseudogroup X) {U : Set X} (hU : IsOpen U) :
    OpenPartialHomeo.ofOpen hU ∈ 𝒢 := 𝒢.isTopologicalPseudogroup.ofOpen_mem hU

/-- Every bundled topological pseudogroup is closed under compatible joins `sSup ℱ`. -/
lemma sSup_mem (𝒢 : TopologicalPseudogroup X) {ℱ : Set (OpenPartialHomeo X)}
    (hℱ : IsCompatibleSet ℱ) (hsub : ℱ ⊆ (𝒢 : Set (OpenPartialHomeo X))) : sSup ℱ ∈ 𝒢 :=
  𝒢.isTopologicalPseudogroup.2.2.2.2 hℱ hsub

/-- Partial order on `TopologicalPseudogroup X` given by subset inclusion. -/
instance instPartialOrder : PartialOrder (TopologicalPseudogroup X) :=
  PartialOrder.ofSetLike (TopologicalPseudogroup X)

/-- Pointwise characterization of inclusion `𝒢₁ ≤ 𝒢₂` for topological pseudogroups. -/
lemma le_iff {𝒢₁ 𝒢₂ : TopologicalPseudogroup X} : 𝒢₁ ≤ 𝒢₂ ↔ ∀ ⦃e⦄, e ∈ 𝒢₁ → e ∈ 𝒢₂ := Iff.rfl

/-- Greatest topological pseudogroup $\mathcal{I}_{\mathrm{open}}(X)$ on $X$. -/
instance instOrderTop : OrderTop (TopologicalPseudogroup X) where
  top := ⟨Set.univ, isTopologicalPseudogroup_univ X⟩
  le_top _ _ _ := trivial

/-- The underlying set of the greatest topological pseudogroup `⊤` is `Set.univ`. -/
@[simp, norm_cast, grind =]
lemma coe_top :
    ((⊤ : TopologicalPseudogroup X) : Set (OpenPartialHomeo X)) = Set.univ := rfl

/-- Least topological pseudogroup $\{\Delta_U \mid U \in \Omega(X)\}$ on $X$. -/
instance instOrderBot : OrderBot (TopologicalPseudogroup X) where
  bot := ⟨Set.range fun U : _root_.TopologicalSpace.Opens X ↦ OpenPartialHomeo.ofOpen U.isOpen,
    isTopologicalPseudogroup_range_ofOpen X⟩
  bot_le 𝒢 := 𝒢.isTopologicalPseudogroup.range_ofOpen_subset

/-- The underlying set of the least topological pseudogroup `⊥` is the range of
`OpenPartialHomeo.ofOpen`. -/
@[simp, norm_cast, grind =]
lemma coe_bot :
    ((⊥ : TopologicalPseudogroup X) : Set (OpenPartialHomeo X)) =
      Set.range fun U : _root_.TopologicalSpace.Opens X ↦ OpenPartialHomeo.ofOpen U.isOpen := rfl

/-- Membership in the least topological pseudogroup `⊥` holds if and only if `e` is an open
partial identity `OpenPartialHomeo.ofOpen U.isOpen`. -/
@[simp, grind =]
lemma mem_bot_iff {e : OpenPartialHomeo X} :
    e ∈ (⊥ : TopologicalPseudogroup X) ↔
      e ∈ Set.range fun U : _root_.TopologicalSpace.Opens X ↦ OpenPartialHomeo.ofOpen U.isOpen :=
  Iff.rfl

/-- Binary meet on `TopologicalPseudogroup X` given by set intersection. -/
instance instMin : Min (TopologicalPseudogroup X) where
  min 𝒢₁ 𝒢₂ := ⟨𝒢₁ ∩ 𝒢₂, 𝒢₁.isTopologicalPseudogroup.inter 𝒢₂.isTopologicalPseudogroup⟩

/-- The underlying set of the meet `𝒢₁ ⊓ 𝒢₂` is the intersection of the underlying sets. -/
@[simp, norm_cast, grind =]
lemma coe_inf (𝒢₁ 𝒢₂ : TopologicalPseudogroup X) :
    ((𝒢₁ ⊓ 𝒢₂ : TopologicalPseudogroup X) : Set (OpenPartialHomeo X)) =
      (𝒢₁ : Set (OpenPartialHomeo X)) ∩ 𝒢₂ := rfl

/-- Membership in the meet `𝒢₁ ⊓ 𝒢₂` is equivalent to membership in both `𝒢₁` and `𝒢₂`. -/
@[simp, grind =]
lemma mem_inf_iff {𝒢₁ 𝒢₂ : TopologicalPseudogroup X} {e : OpenPartialHomeo X} :
    e ∈ 𝒢₁ ⊓ 𝒢₂ ↔ e ∈ 𝒢₁ ∧ e ∈ 𝒢₂ := Iff.rfl

/-- Infimum of a family of topological pseudogroups on $X$, given by set intersection. -/
instance instInfSet : InfSet (TopologicalPseudogroup X) where
  sInf 𝒮 := ⟨⋂ 𝒢 ∈ 𝒮, (𝒢 : Set (OpenPartialHomeo X)),
    isTopologicalPseudogroup_iInter fun 𝒢 ↦
      isTopologicalPseudogroup_iInter fun _ ↦ 𝒢.isTopologicalPseudogroup⟩

/-- The underlying set of `sInf 𝒮` is the intersection of the underlying sets of `𝒢 ∈ 𝒮`. -/
@[simp, norm_cast, grind =]
lemma coe_sInf (𝒮 : Set (TopologicalPseudogroup X)) :
    ((sInf 𝒮 : TopologicalPseudogroup X) : Set (OpenPartialHomeo X)) =
      ⋂ 𝒢 ∈ 𝒮, (𝒢 : Set (OpenPartialHomeo X)) := rfl

/-- Membership in `sInf 𝒮` is equivalent to membership in every `𝒢 ∈ 𝒮`. -/
@[grind =]
lemma mem_sInf_iff {𝒮 : Set (TopologicalPseudogroup X)} {e : OpenPartialHomeo X} :
    e ∈ sInf 𝒮 ↔ ∀ 𝒢 ∈ 𝒮, e ∈ 𝒢 := Set.mem_iInter₂

/-- Complete lattice structure on `TopologicalPseudogroup X` under inclusion. -/
instance instCompleteLattice : CompleteLattice (TopologicalPseudogroup X) :=
  { completeLatticeOfInf (TopologicalPseudogroup X) fun _ ↦
      ⟨fun _ h𝒢 _ he ↦ mem_sInf_iff.mp he _ h𝒢,
        fun _ hle _ he ↦ mem_sInf_iff.mpr fun _ h𝒢 ↦ hle h𝒢 he⟩ with
    le := (· ≤ ·), lt := (· < ·), bot := ⊥, bot_le := fun _ ↦ bot_le,
    top := ⊤, le_top := fun _ ↦ le_top, inf := (· ⊓ ·),
    le_inf := fun _ _ _ h₁ h₂ _ he ↦ ⟨h₁ he, h₂ he⟩,
    inf_le_left := fun _ _ _ ↦ And.left, inf_le_right := fun _ _ _ ↦ And.right }

/-- Pulls back a `TopologicalPseudogroup X` to the `StructureGroupoid X` with members
$\{e \mid \Gamma(e) \in \mathcal{G}\}$. -/
@[expose]
def toStructureGroupoid (𝒢 : TopologicalPseudogroup X) : _root_.StructureGroupoid X where
  members :=
    {e : _root_.OpenPartialHomeomorph X X | OpenPartialHomeo.ofOpenPartialHomeomorph e ∈ 𝒢}
  trans' e e' he he' := by
    change OpenPartialHomeo.ofOpenPartialHomeomorph (e.trans e') ∈ 𝒢
    rw [OpenPartialHomeo.ofOpenPartialHomeomorph_trans]; exact 𝒢.mul_mem he he'
  symm' e he := by
    change OpenPartialHomeo.ofOpenPartialHomeomorph e.symm ∈ 𝒢
    rw [OpenPartialHomeo.ofOpenPartialHomeomorph_symm]; exact 𝒢.star_mem he
  id_mem' := by
    change OpenPartialHomeo.ofOpenPartialHomeomorph (_root_.OpenPartialHomeomorph.refl X) ∈ 𝒢
    rw [OpenPartialHomeo.ofOpenPartialHomeomorph_refl]; exact 𝒢.one_mem
  locality' e he := by
    let ℱ : Set (OpenPartialHomeo X) :=
      {f ∈ (𝒢 : Set (OpenPartialHomeo X)) | f ≤ OpenPartialHomeo.ofOpenPartialHomeomorph e}
    have hℱ_compat : IsCompatibleSet ℱ := fun _ hf₁ _ hf₂ ↦
      Pseudogroup.areCompatible_of_le_of_le hf₁.2 hf₂.2
    have hℱ_eq : sSup ℱ = OpenPartialHomeo.ofOpenPartialHomeomorph e := by
      refine le_antisymm (Pseudogroup.sSup_le_of_isCompatibleSet hℱ_compat fun _ hf ↦ hf.2) ?_
      rw [OpenPartialHomeo.le_iff_graph_subset,
        OpenPartialHomeo.graph_sSup_of_isCompatibleSet hℱ_compat]
      intro ⟨x, y⟩ hxy
      rcases he x (PaperLib.OpenPartialHomeomorph.mem_graph_iff e |>.mp hxy).1 with
        ⟨s, hs, hxs, hsG⟩
      refine mem_iUnion₂.mpr ⟨OpenPartialHomeo.ofOpenPartialHomeomorph (e.restr s), ⟨hsG, ?_⟩, ?_⟩
      · rw [OpenPartialHomeo.ofOpenPartialHomeomorph_restr e hs]
        exact Pseudogroup.idempotent_mul_le (OpenPartialHomeo.ofOpen_mem_idempotents hs)
      · rw [OpenPartialHomeo.graph_ofOpenPartialHomeomorph,
          PaperLib.OpenPartialHomeomorph.graph_restr e hs, PaperLib.SetRel.partialId_comp]
        exact ⟨hxs, hxy⟩
    change OpenPartialHomeo.ofOpenPartialHomeomorph e ∈ 𝒢
    rw [← hℱ_eq]; exact 𝒢.sSup_mem hℱ_compat fun _ hf ↦ hf.1
  mem_of_eqOnSource' e e' he hee' := by
    change OpenPartialHomeo.ofOpenPartialHomeomorph e' ∈ 𝒢
    rwa [OpenPartialHomeo.ofOpenPartialHomeomorph_eq_iff.mpr hee']

/-- Membership in `𝒢.toStructureGroupoid` is equivalent to membership of
`OpenPartialHomeo.ofOpenPartialHomeomorph e` in `𝒢`. -/
@[simp, grind =]
lemma mem_toStructureGroupoid_iff {𝒢 : TopologicalPseudogroup X}
    {e : _root_.OpenPartialHomeomorph X X} :
    e ∈ 𝒢.toStructureGroupoid ↔ OpenPartialHomeo.ofOpenPartialHomeomorph e ∈ 𝒢 := Iff.rfl

/-- `𝒢.toStructureGroupoid` is closed under restriction to open subsets. -/
@[expose]
instance instClosedUnderRestrictionToStructureGroupoid (𝒢 : TopologicalPseudogroup X) :
    _root_.ClosedUnderRestriction 𝒢.toStructureGroupoid where
  closedUnderRestriction {e} he s hs := by
    rw [mem_toStructureGroupoid_iff, OpenPartialHomeo.ofOpenPartialHomeomorph_restr e hs]
    exact 𝒢.ofOpen_mul_mem hs he

end TopologicalPseudogroup

/-- Pushes a restriction-closed `StructureGroupoid X` forward to the `TopologicalPseudogroup X`
with carrier $\{\Gamma(e) \mid e \in G\}$. -/
@[expose]
def StructureGroupoid.toTopologicalPseudogroup (G : _root_.StructureGroupoid X)
    [_root_.ClosedUnderRestriction G] : TopologicalPseudogroup X where
  carrier :=
    OpenPartialHomeo.ofOpenPartialHomeomorph '' (G : Set (_root_.OpenPartialHomeomorph X X))
  isTopologicalPseudogroup' := by
    refine ⟨⟨_root_.OpenPartialHomeomorph.refl X, G.id_mem,
      OpenPartialHomeo.ofOpenPartialHomeomorph_refl⟩, ?_, ?_, ?_, ?_⟩
    · rintro _ _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩
      exact ⟨e₁.trans e₂, G.trans he₁ he₂, OpenPartialHomeo.ofOpenPartialHomeomorph_trans e₁ e₂⟩
    · rintro _ ⟨e, he, rfl⟩
      exact ⟨e.symm, G.symm he, OpenPartialHomeo.ofOpenPartialHomeomorph_symm e⟩
    · rintro U hU _ ⟨e, he, rfl⟩
      exact ⟨e.restr U, closedUnderRestriction' he hU,
        OpenPartialHomeo.ofOpenPartialHomeomorph_restr e hU⟩
    · intro ℱ hℱ hsub
      refine ⟨(sSup ℱ).toOpenPartialHomeomorph, G.locality fun x hx ↦ ?_,
        OpenPartialHomeo.ofOpenPartialHomeomorph_toOpenPartialHomeomorph (sSup ℱ)⟩
      rw [OpenPartialHomeo.toOpenPartialHomeomorph_source,
        OpenPartialHomeo.graph_sSup_of_isCompatibleSet hℱ, _root_.SetRel.mem_dom] at hx
      rcases hx with ⟨y, hxy⟩
      rcases mem_iUnion₂.mp hxy with ⟨f, hfℱ, hxyf⟩
      rcases hsub hfℱ with ⟨e_f, he_f, rfl⟩
      have hx_ef : x ∈ e_f.source := by
        rw [← PaperLib.OpenPartialHomeomorph.graph_dom e_f]; exact ⟨y, hxyf⟩
      refine ⟨e_f.source, e_f.open_source, hx_ef, G.mem_of_eqOnSource he_f ?_⟩
      apply PaperLib.OpenPartialHomeomorph.graph_eq_graph_iff_eqOnSource.mp
      rw [PaperLib.OpenPartialHomeomorph.graph_restr (sSup ℱ).toOpenPartialHomeomorph
          e_f.open_source,
        OpenPartialHomeo.graph_toOpenPartialHomeomorph,
        ← PaperLib.OpenPartialHomeomorph.graph_dom e_f]
      have hsub_f : PaperLib.OpenPartialHomeomorph.graph e_f ⊆ (sSup ℱ).graph :=
        OpenPartialHomeo.le_iff_graph_subset.mp (Pseudogroup.le_sSup_of_isCompatibleSet hℱ hfℱ)
      exact ((sSup ℱ).isOpenPartialHomeomorphRel.1.sub_iff_eq_partialId_dom_comp.mp hsub_f).symm

/-- The underlying set of `StructureGroupoid.toTopologicalPseudogroup G` is the image of `G` under
`OpenPartialHomeo.ofOpenPartialHomeomorph`. -/
@[simp, norm_cast, grind =]
lemma StructureGroupoid.coe_toTopologicalPseudogroup
    (G : _root_.StructureGroupoid X) [_root_.ClosedUnderRestriction G] :
    (StructureGroupoid.toTopologicalPseudogroup G : Set (OpenPartialHomeo X)) =
      OpenPartialHomeo.ofOpenPartialHomeomorph '' (G : Set (_root_.OpenPartialHomeomorph X X)) :=
  rfl

/-- $f \in \mathcal{I}_{\mathrm{open}}(X)$ lies in `StructureGroupoid.toTopologicalPseudogroup G`
iff `f.toOpenPartialHomeomorph ∈ G`. -/
@[simp, grind =]
theorem StructureGroupoid.mem_toTopologicalPseudogroup_iff
    {G : _root_.StructureGroupoid X} [_root_.ClosedUnderRestriction G] {f : OpenPartialHomeo X} :
    f ∈ StructureGroupoid.toTopologicalPseudogroup G ↔ f.toOpenPartialHomeomorph ∈ G := by
  change f ∈ OpenPartialHomeo.ofOpenPartialHomeomorph ''
    (G : Set (_root_.OpenPartialHomeomorph X X)) ↔ _
  refine ⟨?_, fun hf ↦ ⟨f.toOpenPartialHomeomorph, hf,
    OpenPartialHomeo.ofOpenPartialHomeomorph_toOpenPartialHomeomorph f⟩⟩
  rintro ⟨e, he, rfl⟩
  exact G.mem_of_eqOnSource he (OpenPartialHomeo.toOpenPartialHomeomorph_ofOpenPartialHomeomorph e)

/-- `OpenPartialHomeo.ofOpenPartialHomeomorph e` lies in
`StructureGroupoid.toTopologicalPseudogroup G` if and only if `e ∈ G`. -/
@[grind =]
lemma StructureGroupoid.ofOpenPartialHomeomorph_mem_toTopologicalPseudogroup_iff
    {G : _root_.StructureGroupoid X} [_root_.ClosedUnderRestriction G]
    {e : _root_.OpenPartialHomeomorph X X} :
    OpenPartialHomeo.ofOpenPartialHomeomorph e ∈ StructureGroupoid.toTopologicalPseudogroup G ↔
      e ∈ G := by
  rw [StructureGroupoid.mem_toTopologicalPseudogroup_iff]
  exact _root_.StructureGroupoid.mem_iff_of_eqOnSource
    (OpenPartialHomeo.toOpenPartialHomeomorph_ofOpenPartialHomeomorph e)

namespace TopologicalPseudogroup

/-- `toStructureGroupoid` followed by `toTopologicalPseudogroup` is the identity. -/
@[simp]
theorem toTopologicalPseudogroup_toStructureGroupoid (𝒢 : TopologicalPseudogroup X) :
    StructureGroupoid.toTopologicalPseudogroup 𝒢.toStructureGroupoid = 𝒢 :=
  SetLike.ext fun f ↦ by
    rw [StructureGroupoid.mem_toTopologicalPseudogroup_iff, mem_toStructureGroupoid_iff,
      OpenPartialHomeo.ofOpenPartialHomeomorph_toOpenPartialHomeomorph]

/-- `toTopologicalPseudogroup` followed by `toStructureGroupoid` is the identity. -/
@[simp]
theorem toStructureGroupoid_toTopologicalPseudogroup (G : _root_.StructureGroupoid X)
    [_root_.ClosedUnderRestriction G] :
    (StructureGroupoid.toTopologicalPseudogroup G).toStructureGroupoid = G :=
  SetLike.ext fun _ ↦ StructureGroupoid.ofOpenPartialHomeomorph_mem_toTopologicalPseudogroup_iff

variable (X) in
/-- Mutually inverse order isomorphism between topological pseudogroups on $X$ and
restriction-closed structure groupoids on $X$. -/
@[expose, simps]
def orderIsoClosedUnderRestriction :
    TopologicalPseudogroup X ≃o
      {G : _root_.StructureGroupoid X // _root_.ClosedUnderRestriction G} where
  toFun 𝒢 := ⟨𝒢.toStructureGroupoid, inferInstance⟩
  invFun G := @StructureGroupoid.toTopologicalPseudogroup X _ G.1 G.2
  left_inv := toTopologicalPseudogroup_toStructureGroupoid
  right_inv G := Subtype.ext (@toStructureGroupoid_toTopologicalPseudogroup X _ G.1 G.2)
  map_rel_iff' {𝒢₁ 𝒢₂} := by
    change 𝒢₁.toStructureGroupoid ≤ 𝒢₂.toStructureGroupoid ↔ 𝒢₁ ≤ 𝒢₂
    refine ⟨fun h f hf ↦ ?_, fun h _ he ↦ h he⟩
    have hf₁ : f.toOpenPartialHomeomorph ∈ 𝒢₁.toStructureGroupoid := by
      simpa only [mem_toStructureGroupoid_iff,
        OpenPartialHomeo.ofOpenPartialHomeomorph_toOpenPartialHomeomorph] using hf
    have hf₂ : f.toOpenPartialHomeomorph ∈ 𝒢₂.toStructureGroupoid := h hf₁
    simpa only [mem_toStructureGroupoid_iff,
      OpenPartialHomeo.ofOpenPartialHomeomorph_toOpenPartialHomeomorph] using hf₂

/-- `toStructureGroupoid` sends `⊤` to `continuousGroupoid X`. -/
@[simp]
theorem toStructureGroupoid_top :
    (⊤ : TopologicalPseudogroup X).toStructureGroupoid = continuousGroupoid X :=
  eq_top_iff.mpr fun _ _ ↦ trivial

/-- `toStructureGroupoid` sends `⊥` to `idRestrGroupoid`. -/
@[simp]
theorem toStructureGroupoid_bot :
    (⊥ : TopologicalPseudogroup X).toStructureGroupoid = idRestrGroupoid := by
  refine SetLike.ext fun e ↦ ?_
  rw [mem_toStructureGroupoid_iff, mem_bot_iff]
  refine ⟨fun ⟨U, hU⟩ ↦ ⟨U, U.isOpen, OpenPartialHomeo.ofOpenPartialHomeomorph_eq_iff.mp ?_⟩,
    fun ⟨s, hs, hes⟩ ↦ ⟨⟨s, hs⟩, ?_⟩⟩
  · rw [← hU, OpenPartialHomeo.ofOpenPartialHomeomorph_ofSet]
  · dsimp only; rw [← OpenPartialHomeo.ofOpenPartialHomeomorph_ofSet s hs]
    exact (OpenPartialHomeo.ofOpenPartialHomeomorph_eq_iff.mpr hes).symm

/-- `orderIsoClosedUnderRestriction X` sends `⊤` to `continuousGroupoid X`. -/
@[simp]
lemma orderIsoClosedUnderRestriction_top :
    orderIsoClosedUnderRestriction X ⊤ = ⟨continuousGroupoid X, inferInstance⟩ :=
  Subtype.ext toStructureGroupoid_top

/-- `orderIsoClosedUnderRestriction X` sends `⊥` to `idRestrGroupoid`. -/
@[simp]
lemma orderIsoClosedUnderRestriction_bot :
    orderIsoClosedUnderRestriction X ⊥ = ⟨idRestrGroupoid, inferInstance⟩ :=
  Subtype.ext toStructureGroupoid_bot

/-- `StructureGroupoid.toTopologicalPseudogroup` sends `continuousGroupoid X` to `⊤`. -/
@[simp]
lemma toTopologicalPseudogroup_continuousGroupoid :
    StructureGroupoid.toTopologicalPseudogroup (continuousGroupoid X) = ⊤ := by
  simpa only [toStructureGroupoid_top] using
    toTopologicalPseudogroup_toStructureGroupoid (⊤ : TopologicalPseudogroup X)

/-- `StructureGroupoid.toTopologicalPseudogroup` sends `idRestrGroupoid` to `⊥`. -/
@[simp]
lemma toTopologicalPseudogroup_idRestrGroupoid :
    StructureGroupoid.toTopologicalPseudogroup (idRestrGroupoid (H := X)) = ⊥ := by
  simpa only [toStructureGroupoid_bot] using
    toTopologicalPseudogroup_toStructureGroupoid (⊥ : TopologicalPseudogroup X)

end TopologicalPseudogroup
end LatticeAndGroupoid
end BundledTopologicalPseudogroup

section ResendeQuantales

open Set _root_.TopologicalSpace _root_.InverseSemigroup
open scoped Pointwise

/-- Every element $s$ of a pseudogroup $S$ embeds via $\downarrow s$ as a partial unit of
$\mathcal{L}^\vee(S)$. -/
theorem CompatibleClosedDownset.principal_mem_partialUnits {S : Type*} [Pseudogroup S] (s : S) :
    _root_.CompatibleClosedDownset.principal s ∈
      _root_.Quantale.partialUnits (_root_.CompatibleClosedDownset S) := by
  rw [_root_.Quantale.mem_partialUnits_iff, ← _root_.CompatibleClosedDownset.principal_star,
    ← _root_.CompatibleClosedDownset.principal_mul, ← _root_.CompatibleClosedDownset.principal_mul,
    ← _root_.CompatibleClosedDownset.principal_one, _root_.CompatibleClosedDownset.principal_le,
    _root_.CompatibleClosedDownset.principal_le]
  exact ⟨Pseudogroup.mem_idempotents_iff_le_one.mp (mul_star_self_mem_idempotents s),
    Pseudogroup.mem_idempotents_iff_le_one.mp (star_mul_self_mem_idempotents s)⟩

namespace OpenPartialHomeo

variable (X : Type*) [_root_.TopologicalSpace X]

/-- $1_{\mathcal{L}^\vee(\mathcal{I}_{\mathrm{open}}(X))}$ equals the principal downset of $1$. -/
theorem joinCompletion_one_eq_principal_one :
    (1 : _root_.CompatibleClosedDownset (OpenPartialHomeo X)) =
      _root_.CompatibleClosedDownset.principal (1 : OpenPartialHomeo X) :=
  _root_.CompatibleClosedDownset.principal_one.symm

/-- $1_{\mathcal{L}^\vee(\mathcal{I}_{\mathrm{open}}(X))}$ equals $\downarrow \Delta_X$. -/
theorem joinCompletion_one_eq_principal_ofOpen_univ :
    (1 : _root_.CompatibleClosedDownset (OpenPartialHomeo X)) =
      _root_.CompatibleClosedDownset.principal
        (ofOpen (isOpen_univ : IsOpen (Set.univ : Set X))) := by
  rw [← _root_.CompatibleClosedDownset.principal_one, one_eq_ofOpen_univ]

/-- Underlying set of $1_{\mathcal{L}^\vee(\mathcal{I}_{\mathrm{open}}(X))}$ equals
$E(\mathcal{I}_{\mathrm{open}}(X))$. -/
theorem coe_one_joinCompletion_eq_idempotents :
    ((1 : _root_.CompatibleClosedDownset (OpenPartialHomeo X)) : Set (OpenPartialHomeo X)) =
      idempotents (OpenPartialHomeo X) := _root_.CompatibleClosedDownset.coe_one

/-- Underlying set of $\downarrow \Delta_X$ equals $E(\mathcal{I}_{\mathrm{open}}(X))$. -/
theorem coe_principal_ofOpen_univ_eq_idempotents :
    ((_root_.CompatibleClosedDownset.principal
        (ofOpen (isOpen_univ : IsOpen (Set.univ : Set X)))) : Set (OpenPartialHomeo X)) =
      idempotents (OpenPartialHomeo X) := by
  rw [← joinCompletion_one_eq_principal_ofOpen_univ, coe_one_joinCompletion_eq_idempotents]

/-- Underlying set of $1_{\mathcal{L}^\vee(\mathcal{I}_{\mathrm{open}}(X))}$ equals
$\{\Delta_U \mid U \in \Omega(X)\}$. -/
theorem coe_one_joinCompletion_eq_range_ofOpen :
    ((1 : _root_.CompatibleClosedDownset (OpenPartialHomeo X)) : Set (OpenPartialHomeo X)) =
      Set.range fun U : _root_.TopologicalSpace.Opens X ↦ ofOpen U.isOpen :=
  (coe_one_joinCompletion_eq_idempotents X).trans idempotents_eq_range_ofOpen

variable {X} in
/-- Every $e \in \mathcal{I}_{\mathrm{open}}(X)$ embeds via $\downarrow e$ as a partial unit of
$\mathcal{L}^\vee(\mathcal{I}_{\mathrm{open}}(X))$. -/
theorem principal_mem_partialUnits (e : OpenPartialHomeo X) :
    _root_.CompatibleClosedDownset.principal e ∈
      _root_.Quantale.partialUnits (_root_.CompatibleClosedDownset (OpenPartialHomeo X)) :=
  PaperLib.CompatibleClosedDownset.principal_mem_partialUnits e

end OpenPartialHomeo

section SpaceQuantaleSpecializations

variable (X : Type*) [_root_.TopologicalSpace X]

/-- Pointwise monoid structure on $\mathcal{P}(\mathcal{I}_{\mathrm{open}}(X))$. -/
@[expose, instance_reducible]
noncomputable def setOpenPartialHomeoMonoid :
    Monoid (Set (OpenPartialHomeo X)) := Set.monoid

/-- Definitional characterization of `PaperLib.setOpenPartialHomeoMonoid`. -/
lemma setOpenPartialHomeoMonoid_def : setOpenPartialHomeoMonoid X = Set.monoid := rfl

/-- Multiplicative identity of $\mathcal{P}(\mathcal{I}_{\mathrm{open}}(X))$ is $\{\Delta_X\}$. -/
theorem one_set_openPartialHomeo :
    (1 : Set (OpenPartialHomeo X)) =
      {OpenPartialHomeo.ofOpen (isOpen_univ : IsOpen (Set.univ : Set X))} := by
  rw [← Set.singleton_one, OpenPartialHomeo.one_eq_ofOpen_univ]

/-- $\mathcal{P}(\mathcal{I}_{\mathrm{open}}(X))$ is an involutive quantale under pointwise
operations. -/
theorem isInvolutiveQuantale_set_openPartialHomeo :
    _root_.IsInvolutiveQuantale (Set (OpenPartialHomeo X)) := Set.isInvolutiveQuantale

/-- Frame (locale) structure on $\mathcal{L}^\vee(\mathcal{I}_{\mathrm{open}}(X))$. -/
@[expose, instance_reducible]
noncomputable def openPartialHomeoJoinCompletionFrame :
    Order.Frame (_root_.CompatibleClosedDownset (OpenPartialHomeo X)) :=
  _root_.CompatibleClosedDownset.instFrame

/-- Definitional characterization of `PaperLib.openPartialHomeoJoinCompletionFrame`. -/
lemma openPartialHomeoJoinCompletionFrame_def :
    openPartialHomeoJoinCompletionFrame X = _root_.CompatibleClosedDownset.instFrame := rfl

/-- Monoid structure on $\mathcal{L}^\vee(\mathcal{I}_{\mathrm{open}}(X))$. -/
@[expose, instance_reducible]
noncomputable def joinCompletionOpenPartialHomeoMonoid :
    Monoid (_root_.CompatibleClosedDownset (OpenPartialHomeo X)) :=
  _root_.CompatibleClosedDownset.instMonoid

/-- Definitional characterization of `PaperLib.joinCompletionOpenPartialHomeoMonoid`. -/
lemma joinCompletionOpenPartialHomeoMonoid_def :
    joinCompletionOpenPartialHomeoMonoid X = _root_.CompatibleClosedDownset.instMonoid := rfl

/-- $\mathcal{L}^\vee(\mathcal{I}_{\mathrm{open}}(X))$ is an involutive quantale. -/
theorem isInvolutiveQuantale_joinCompletion_openPartialHomeo :
    _root_.IsInvolutiveQuantale (_root_.CompatibleClosedDownset (OpenPartialHomeo X)) :=
  _root_.CompatibleClosedDownset.instIsInvolutiveQuantale

/-- $\mathcal{L}^\vee(\mathcal{I}_{\mathrm{open}}(X))$ is a stably Gelfand quantale. -/
theorem isStablyGelfandQuantale_joinCompletion_openPartialHomeo :
    _root_.IsStablyGelfandQuantale (_root_.CompatibleClosedDownset (OpenPartialHomeo X)) :=
  _root_.CompatibleClosedDownset.instIsStablyGelfandQuantale

end SpaceQuantaleSpecializations
end ResendeQuantales

section ConcreteWitnesses

open Set _root_.TopologicalSpace _root_.InverseSemigroup

/-- Global negation homeomorphism $x \mapsto -x$ bundled in `OpenPartialHomeo ℝ`. -/
@[expose]
def OpenPartialHomeo.negReal : OpenPartialHomeo ℝ :=
  OpenPartialHomeo.ofOpenPartialHomeomorph (Homeomorph.neg ℝ).toOpenPartialHomeomorph

/-- Definitional characterization of `PaperLib.OpenPartialHomeo.negReal`. -/
lemma OpenPartialHomeo.negReal_def :
    OpenPartialHomeo.negReal =
      OpenPartialHomeo.ofOpenPartialHomeomorph (Homeomorph.neg ℝ).toOpenPartialHomeomorph := rfl

/-- A pair `(x, y)` lies in the graph of `OpenPartialHomeo.negReal` if and only if `-x = y`. -/
@[simp, grind =]
lemma OpenPartialHomeo.mem_graph_negReal_iff {x y : ℝ} :
    (x, y) ∈ OpenPartialHomeo.negReal.graph ↔ -x = y := by
  rw [OpenPartialHomeo.negReal_def, OpenPartialHomeo.graph_ofOpenPartialHomeomorph,
    PaperLib.OpenPartialHomeomorph.mem_graph_iff, Homeomorph.toOpenPartialHomeomorph_source,
    Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_neg]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩

/-- Negation on $\mathbb{R}$ is self-adjoint in `OpenPartialHomeo ℝ`. -/
@[simp, grind =]
lemma OpenPartialHomeo.star_negReal :
    star OpenPartialHomeo.negReal = OpenPartialHomeo.negReal := by
  apply OpenPartialHomeo.ext; ext ⟨x, y⟩
  simp only [OpenPartialHomeo.graph_star, _root_.SetRel.mem_inv,
    OpenPartialHomeo.mem_graph_negReal_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Negation on $\mathbb{R}$ squares to the identity `1` in `OpenPartialHomeo ℝ`. -/
@[simp, grind =]
lemma OpenPartialHomeo.negReal_mul_negReal :
    OpenPartialHomeo.negReal * OpenPartialHomeo.negReal = 1 := by
  apply OpenPartialHomeo.ext; ext ⟨x, z⟩
  simp only [OpenPartialHomeo.graph_mul, OpenPartialHomeo.graph_one, _root_.SetRel.mem_comp,
    _root_.SetRel.mem_id, OpenPartialHomeo.mem_graph_negReal_iff]
  exact ⟨fun ⟨_, hxy, hyz⟩ ↦ by linarith, fun hxz ↦ ⟨-x, rfl, by linarith⟩⟩

/-- Negation on $\mathbb{R}$ is distinct from $\Delta_{\mathbb{R}}$. -/
theorem OpenPartialHomeo.negReal_ne_one :
    OpenPartialHomeo.negReal ≠ (1 : OpenPartialHomeo ℝ) := by
  intro h
  have hmem : ((1 : ℝ), (-1 : ℝ)) ∈ (1 : OpenPartialHomeo ℝ).graph := by
    rw [← h, OpenPartialHomeo.mem_graph_negReal_iff]
  rw [OpenPartialHomeo.graph_one, _root_.SetRel.mem_id] at hmem; norm_num at hmem

/-- Negation on $\mathbb{R}$ is not idempotent. -/
theorem OpenPartialHomeo.negReal_notMem_idempotents :
    OpenPartialHomeo.negReal ∉ idempotents (OpenPartialHomeo ℝ) := by
  rw [mem_idempotents_iff, OpenPartialHomeo.negReal_mul_negReal]
  exact OpenPartialHomeo.negReal_ne_one.symm

namespace OpenPartialHomeo

/-- $\mathcal{I}_{\mathrm{open}}(\mathbb{R})$ is nontrivial. -/
@[expose]
scoped instance instNontrivialReal : Nontrivial (OpenPartialHomeo ℝ) :=
  ⟨⟨OpenPartialHomeo.negReal, 1, OpenPartialHomeo.negReal_ne_one⟩⟩

end OpenPartialHomeo

/-- The sign topological pseudogroup $\mathcal{G}_{\pm}$ on $\mathbb{R}$ whose graphs lie in
$y = \pm x$. -/
@[expose]
def signTopologicalPseudogroup : TopologicalPseudogroup ℝ where
  carrier := {e : OpenPartialHomeo ℝ | ∀ ⦃x y : ℝ⦄, (x, y) ∈ e.graph → y = x ∨ y = -x}
  isTopologicalPseudogroup' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y hxy
      rw [OpenPartialHomeo.graph_one, _root_.SetRel.mem_id] at hxy
      exact Or.inl hxy.symm
    · intro e f he hf x z hxz
      rw [OpenPartialHomeo.graph_mul, _root_.SetRel.mem_comp] at hxz
      rcases hxz with ⟨y, hxy, hyz⟩
      rcases he hxy with h1 | h1 <;> rcases hf hyz with h2 | h2
      · exact Or.inl (h2.trans h1)
      · exact Or.inr (by linarith)
      · exact Or.inr (h2.trans h1)
      · exact Or.inl (by linarith)
    · intro e he x y hxy
      rw [OpenPartialHomeo.graph_star, _root_.SetRel.mem_inv] at hxy
      rcases he hxy with h1 | h1
      · exact Or.inl h1.symm
      · exact Or.inr (by linarith)
    · intro U _ e he x z hxz
      rw [OpenPartialHomeo.graph_mul, OpenPartialHomeo.graph_ofOpen, _root_.SetRel.mem_comp] at hxz
      rcases hxz with ⟨y, hxy, hyz⟩
      rw [PaperLib.SetRel.mem_partialId_iff] at hxy; exact hxy.2 ▸ he hyz
    · intro ℱ hℱ hℱsub x y hxy
      rw [OpenPartialHomeo.graph_sSup_of_isCompatibleSet hℱ, mem_iUnion₂] at hxy
      rcases hxy with ⟨e, heℱ, hxy⟩; exact hℱsub heℱ hxy

/-- Underlying set of `signTopologicalPseudogroup`. -/
@[simp, norm_cast, grind =]
lemma coe_signTopologicalPseudogroup :
    (signTopologicalPseudogroup : Set (OpenPartialHomeo ℝ)) =
      {e : OpenPartialHomeo ℝ | ∀ ⦃x y : ℝ⦄, (x, y) ∈ e.graph → y = x ∨ y = -x} := rfl

/-- Membership characterization for `signTopologicalPseudogroup`. -/
@[grind =]
lemma mem_signTopologicalPseudogroup_iff {e : OpenPartialHomeo ℝ} :
    e ∈ signTopologicalPseudogroup ↔ ∀ ⦃x y : ℝ⦄, (x, y) ∈ e.graph → y = x ∨ y = -x := Iff.rfl

/-- Negation `OpenPartialHomeo.negReal` belongs to `signTopologicalPseudogroup`. -/
lemma negReal_mem_signTopologicalPseudogroup :
    OpenPartialHomeo.negReal ∈ signTopologicalPseudogroup := by
  rw [mem_signTopologicalPseudogroup_iff]
  intro x y hxy; rw [OpenPartialHomeo.mem_graph_negReal_iff] at hxy; exact Or.inr hxy.symm

/-- On $\mathbb{R}$, $\mathcal{G}_{\pm}$ strictly contains the least topological pseudogroup
`⊥`. -/
theorem bot_lt_signTopologicalPseudogroup :
    (⊥ : TopologicalPseudogroup ℝ) < signTopologicalPseudogroup := by
  refine lt_of_le_of_ne bot_le fun h_eq ↦ ?_
  have hmem : OpenPartialHomeo.negReal ∈ (⊥ : TopologicalPseudogroup ℝ) :=
    h_eq ▸ negReal_mem_signTopologicalPseudogroup
  rw [TopologicalPseudogroup.mem_bot_iff, ← OpenPartialHomeo.idempotents_eq_range_ofOpen] at hmem
  exact OpenPartialHomeo.negReal_notMem_idempotents hmem

/-- On $\mathbb{R}$, $\mathcal{G}_{\pm}$ is strictly contained in `⊤`. -/
theorem signTopologicalPseudogroup_lt_top :
    signTopologicalPseudogroup < (⊤ : TopologicalPseudogroup ℝ) := by
  refine lt_of_le_of_ne le_top fun h_eq ↦ ?_
  let shift : OpenPartialHomeo ℝ :=
    OpenPartialHomeo.ofOpenPartialHomeomorph
      (Homeomorph.addRight (1 : ℝ)).toOpenPartialHomeomorph
  have hmem : shift ∈ signTopologicalPseudogroup :=
    h_eq.symm ▸ (trivial : shift ∈ (⊤ : TopologicalPseudogroup ℝ))
  have h01 : ((0 : ℝ), (1 : ℝ)) ∈ shift.graph := by
    rw [OpenPartialHomeo.graph_ofOpenPartialHomeomorph,
      PaperLib.OpenPartialHomeomorph.mem_graph_iff,
      Homeomorph.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_apply,
      Homeomorph.coe_addRight]
    exact ⟨trivial, zero_add 1⟩
  rcases mem_signTopologicalPseudogroup_iff.mp hmem h01 with h | h <;> norm_num at h

namespace TopologicalPseudogroup

/-- The complete lattice `TopologicalPseudogroup ℝ` is nontrivial. -/
@[expose]
scoped instance instNontrivialReal : Nontrivial (TopologicalPseudogroup ℝ) :=
  ⟨⟨⊥, signTopologicalPseudogroup, bot_lt_signTopologicalPseudogroup.ne⟩⟩

end TopologicalPseudogroup

/-- Positive non-vacuity witness for `IsTopologicalPseudogroup` on non-discrete $\mathbb{R}$. -/
theorem exists_nontrivial_isTopologicalPseudogroup :
    ∃ (X : Type) (_ : Nontrivial X) (_ : _root_.TopologicalSpace X) (_ : ¬ DiscreteTopology X)
      (𝒢 : Set (OpenPartialHomeo X)) (_ : 𝒢 ≠ Set.univ) (e : OpenPartialHomeo X) (_ : e ∈ 𝒢)
      (_ : e ≠ 1), IsTopologicalPseudogroup 𝒢 :=
  ⟨ℝ, inferInstance, inferInstance,
    fun h ↦ not_subsingleton ℝ (@DenselyOrdered.subsingleton_of_discreteTopology ℝ _ _ _ _ h),
    signTopologicalPseudogroup, fun h ↦ signTopologicalPseudogroup_lt_top.ne (SetLike.ext' h),
    OpenPartialHomeo.negReal, negReal_mem_signTopologicalPseudogroup,
    OpenPartialHomeo.negReal_ne_one, signTopologicalPseudogroup.isTopologicalPseudogroup⟩

/-- Negative witness: $\emptyset \subseteq \mathcal{I}_{\mathrm{open}}(\mathbb{R})$ is not a
topological pseudogroup. -/
theorem not_isTopologicalPseudogroup_empty :
    ¬ IsTopologicalPseudogroup (∅ : Set (OpenPartialHomeo ℝ)) := fun h ↦ h.1

/-- Existential negative witness for `IsTopologicalPseudogroup` on non-discrete $\mathbb{R}$. -/
theorem exists_not_isTopologicalPseudogroup :
    ∃ (X : Type) (_ : Nontrivial X) (_ : _root_.TopologicalSpace X) (_ : ¬ DiscreteTopology X)
      (𝒢 : Set (OpenPartialHomeo X)), ¬ IsTopologicalPseudogroup 𝒢 :=
  ⟨ℝ, inferInstance, inferInstance,
    fun h ↦ not_subsingleton ℝ (@DenselyOrdered.subsingleton_of_discreteTopology ℝ _ _ _ _ h),
    ∅, not_isTopologicalPseudogroup_empty⟩

/-- $\downarrow N$ is a partial unit of
$\mathcal{L}^\vee(\mathcal{I}_{\mathrm{open}}(\mathbb{R}))$. -/
theorem principal_negReal_mem_partialUnits :
    _root_.CompatibleClosedDownset.principal OpenPartialHomeo.negReal ∈
      _root_.Quantale.partialUnits (_root_.CompatibleClosedDownset (OpenPartialHomeo ℝ)) :=
  OpenPartialHomeo.principal_mem_partialUnits OpenPartialHomeo.negReal

/-- $\downarrow N$ is distinct from
$1_{\mathcal{L}^\vee(\mathcal{I}_{\mathrm{open}}(\mathbb{R}))}$. -/
theorem principal_negReal_ne_one :
    _root_.CompatibleClosedDownset.principal OpenPartialHomeo.negReal ≠
      (1 : _root_.CompatibleClosedDownset (OpenPartialHomeo ℝ)) := by
  rw [← _root_.CompatibleClosedDownset.principal_one, ne_eq,
    _root_.CompatibleClosedDownset.principal_inj]
  exact OpenPartialHomeo.negReal_ne_one

/-- $\downarrow N$ is not idempotent in
$\mathcal{L}^\vee(\mathcal{I}_{\mathrm{open}}(\mathbb{R}))$. -/
theorem not_isIdempotentElem_principal_negReal :
    ¬ IsIdempotentElem (_root_.CompatibleClosedDownset.principal OpenPartialHomeo.negReal) := by
  intro h
  have hmul : _root_.CompatibleClosedDownset.principal OpenPartialHomeo.negReal *
      _root_.CompatibleClosedDownset.principal OpenPartialHomeo.negReal = 1 := by
    rw [← _root_.CompatibleClosedDownset.principal_mul, OpenPartialHomeo.negReal_mul_negReal,
      _root_.CompatibleClosedDownset.principal_one]
  exact principal_negReal_ne_one (h.symm.trans hmul)

namespace OpenPartialHomeo

/-- The join-completion quantale $\mathcal{L}^\vee(\mathcal{I}_{\mathrm{open}}(\mathbb{R}))$ is
nontrivial. -/
@[expose]
scoped instance instNontrivialCompatibleClosedDownsetReal :
    Nontrivial (_root_.CompatibleClosedDownset (OpenPartialHomeo ℝ)) :=
  ⟨⟨_root_.CompatibleClosedDownset.principal OpenPartialHomeo.negReal, 1,
    principal_negReal_ne_one⟩⟩

end OpenPartialHomeo

end ConcreteWitnesses

end PaperLib
end
