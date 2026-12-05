module

public import TauCeti.GroupTheory.GraphOfGroups.Basic
public import TauCeti.GroupTheory.GraphOfGroups.NormalForm
public import TauCeti.GroupTheory.GraphOfGroups.OneEdge
public import TauCeti.GroupTheory.GraphOfGroups.PathGroup
public import PaperLib.GroupTheory.GraphOfGroups.FundamentalGroupoid
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Spanning-Tree Normal Words, Higgins-Britton Normal Forms, and Cyclic Reduction

This module develops spanning-tree independence and `PathGroup` compatibility for fundamental
groups of graphs of groups `π₁(𝔸, T)`, edge-group embeddings and adjacent vertex-group
intersections, Higgins-Britton normal-word bijections on `π₁Tree`, and concatenation, powers,
cyclic reduction, infinite-order criteria, and conjugacy reduction on
`TauCeti.GraphOfGroups.AlternatingPath`, all proved under standard Lean axioms.

## Main declarations

* `TauCeti.SerreGraph.SpanningTree.π₁TreeEquiv_changeBase`,
  `TauCeti.SerreGraph.SpanningTree.π₁TreeEquiv_edge_of_mem`,
  `TauCeti.SerreGraph.SpanningTree.π₁TreeEquiv_comp_pathGroupEquivTreePresentation`: basepoint
  change, tree-dart evaluation, and compatibility with `PathGroup` for `π₁TreeEquiv`.
* `TauCeti.GraphOfGroups.π₁.dartEdgeHom`,
  `TauCeti.GraphOfGroups.π₁.inf_range_vertexHom_ofDart`,
  `TauCeti.GraphOfGroups.π₁.inf_range_vertexHom_cons_ofDart`,
  `TauCeti.GraphOfGroups.π₁Tree.edgeHom`,
  `TauCeti.GraphOfGroups.π₁Tree.inf_range_of_edge_conj`,
  `TauCeti.GraphOfGroups.π₁Tree.normalWordEquiv`,
  `TauCeti.GraphOfGroups.π₁Tree.existsUnique_normalWord`,
  `TauCeti.GraphOfGroups.π₁Tree.mem_range_of_iff_normalWord_length_zero`,
  `TauCeti.GraphOfGroups.AlternatingPath.IsReduced.toπ₁Tree_ne_one`: edge-group embeddings,
  adjacent vertex-group intersections, and Higgins-Britton reduced normal-form theorems on
  `π₁Tree`.
* `TauCeti.GraphOfGroups.AlternatingPath.head`, `mulHead`, `append`, `pow`,
  `TauCeti.GraphOfGroups.AlternatingPath.IsCyclicallyReduced`,
  `TauCeti.GraphOfGroups.AlternatingPath.exists_isCyclicallyReduced_conj`,
  `TauCeti.GraphOfGroups.π₁Tree.exists_isCyclicallyReduced_conj`: alternating-path concatenation,
  powers, cyclic reduction, infinite-order criteria, and conjugacy reduction.
-/

public section

universe u v w x

/-! ### Section 1: Spanning-tree independence and `PathGroup` compatibility -/

namespace TauCeti.SerreGraph.SpanningTree

open TauCeti.GraphOfGroups

section ChangeBaseAndPathGroup

variable {Γ : SerreGraph.{u, v}}

private theorem ofGraphPath_toπ₁Tree_path_mul {𝔸 : GraphOfGroups.{u, v, w, x} Γ}
    (T₁ T₂ : Γ.SpanningTree) (a b c : Γ.V) :
    (GraphOfGroups.Path.ofGraphPath 𝔸 (T₁.path a b)).toπ₁Tree T₂.darts *
        (GraphOfGroups.Path.ofGraphPath 𝔸 (T₁.path b c)).toπ₁Tree T₂.darts =
      (GraphOfGroups.Path.ofGraphPath 𝔸 (T₁.path a c)).toπ₁Tree T₂.darts := by
  rw [← GraphOfGroups.Path.toπ₁Tree_comp, ← GraphOfGroups.Path.ofGraphPath_comp]
  exact GraphOfGroups.Path.Homotopic.toπ₁Tree_eq T₂.darts
    (GraphOfGroups.Path.Homotopic.of_graphHomotopic (T₁.homotopic_path_comp_path a b c))

private theorem ofGraphPath_toπ₁Tree_path_inv {𝔸 : GraphOfGroups.{u, v, w, x} Γ}
    (T₁ T₂ : Γ.SpanningTree) (a b : Γ.V) :
    ((GraphOfGroups.Path.ofGraphPath 𝔸 (T₁.path a b)).toπ₁Tree T₂.darts)⁻¹ =
      (GraphOfGroups.Path.ofGraphPath 𝔸 (T₁.path b a)).toπ₁Tree T₂.darts := by
  rw [← GraphOfGroups.Path.toπ₁Tree_reverse, ← GraphOfGroups.Path.ofGraphPath_reverse,
    T₁.reverse_path]

/-- Changing the base vertex from `a` to `b` conjugates the spanning-tree isomorphism
`T₁.π₁TreeEquiv T₂ _ 𝔸` by `(Path.ofGraphPath 𝔸 (T₁.path a b)).toπ₁Tree T₂.darts`. -/
theorem π₁TreeEquiv_changeBase (T₁ T₂ : Γ.SpanningTree) (a b : Γ.V)
    (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (x : GraphOfGroups.π₁Tree 𝔸 T₁.darts) :
    T₁.π₁TreeEquiv T₂ a 𝔸 x =
      (GraphOfGroups.Path.ofGraphPath 𝔸 (T₁.path a b)).toπ₁Tree T₂.darts *
        T₁.π₁TreeEquiv T₂ b 𝔸 x *
        ((GraphOfGroups.Path.ofGraphPath 𝔸 (T₁.path a b)).toπ₁Tree T₂.darts)⁻¹ := by
  let p : GraphOfGroups.π₁Tree 𝔸 T₂.darts :=
    (GraphOfGroups.Path.ofGraphPath 𝔸 (T₁.path a b)).toπ₁Tree T₂.darts
  have hhom : (T₁.π₁TreeEquiv T₂ a 𝔸).toMonoidHom =
      (MulAut.conj p).toMonoidHom.comp (T₁.π₁TreeEquiv T₂ b 𝔸).toMonoidHom := by
    refine GraphOfGroups.π₁Tree.hom_ext (fun v ↦ MonoidHom.ext fun g ↦ ?_) fun e ↦ ?_
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, π₁TreeEquiv_of]
      change _ = p * _ * p⁻¹
      calc Path.toπ₁Tree T₂.darts (Path.ofGraphPath 𝔸 (T₁.path a v)) * π₁Tree.of T₂.darts v g *
            (Path.toπ₁Tree T₂.darts (Path.ofGraphPath 𝔸 (T₁.path a v)))⁻¹
          = (p * Path.toπ₁Tree T₂.darts (Path.ofGraphPath 𝔸 (T₁.path b v))) *
              π₁Tree.of T₂.darts v g *
              (p * Path.toπ₁Tree T₂.darts (Path.ofGraphPath 𝔸 (T₁.path b v)))⁻¹ := by
            simp only [p, ofGraphPath_toπ₁Tree_path_mul]
        _ = _ := by rw [mul_inv_rev]; simp only [mul_assoc]
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, π₁TreeEquiv_edge]
      change _ = p * _ * p⁻¹
      dsimp only [p]
      rw [ofGraphPath_toπ₁Tree_path_inv T₁ T₂ a b]
      simp only [← mul_assoc]
      rw [ofGraphPath_toπ₁Tree_path_mul T₁ T₂ a b (Γ.src e), mul_assoc, mul_assoc,
        ofGraphPath_toπ₁Tree_path_mul T₁ T₂ (Γ.tgt e) b a, ← mul_assoc]
  exact DFunLike.congr_fun hhom x

/-- Evaluating `T₁.π₁TreeEquiv T₂ a 𝔸` on a dart generator `edge T₁.darts e` when `e ∈ T₂.darts`:
the middle dart factor vanishes in `π₁(𝔸, T₂.darts)`. -/
theorem π₁TreeEquiv_edge_of_mem (T₁ T₂ : Γ.SpanningTree) (a : Γ.V)
    (𝔸 : GraphOfGroups.{u, v, w, x} Γ) {e : Γ.E} (he : e ∈ T₂.darts) :
    T₁.π₁TreeEquiv T₂ a 𝔸 (GraphOfGroups.π₁Tree.edge T₁.darts e) =
      (GraphOfGroups.Path.ofGraphPath 𝔸 (T₁.path a (Γ.src e))).toπ₁Tree T₂.darts *
        (GraphOfGroups.Path.ofGraphPath 𝔸 (T₁.path (Γ.tgt e) a)).toπ₁Tree T₂.darts := by
  rw [π₁TreeEquiv_edge, GraphOfGroups.π₁Tree.edge_eq_one he, mul_one]

/-- When all vertex groups are trivial, comparing spanning trees via `π₁TreeEquiv` commutes with
`pathGroupEquivTreePresentation`, showing independence of the choice of spanning tree on
`PathGroup`. -/
theorem π₁TreeEquiv_comp_pathGroupEquivTreePresentation
    (𝔸 : GraphOfGroups.{u, v, w, x} Γ) [∀ w, Subsingleton (𝔸.vertexGroup w)]
    (T₁ T₂ : Γ.SpanningTree) (v : Γ.V) :
    (T₁.π₁TreeEquiv T₂ v 𝔸).toMonoidHom.comp
        (T₁.pathGroupEquivTreePresentation v 𝔸).toMonoidHom =
      (T₂.pathGroupEquivTreePresentation v 𝔸).toMonoidHom := by
  ext g
  induction g using PathGroup.induction_on with | h p =>
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, pathGroupEquivTreePresentation_ofPath]
  rw [← GraphOfGroups.Path.toπ₁Tree_ofGraphPath 𝔸 T₁.darts p,
    ← GraphOfGroups.Path.toπ₁Tree_ofGraphPath 𝔸 T₂.darts p,
    ← π₁Equivπ₁Tree_mk T₁ v 𝔸, ← π₁Equivπ₁Tree_mk T₂ v 𝔸, π₁TreeEquiv_apply,
    MulEquiv.symm_apply_apply]

/-- Applied form of `π₁TreeEquiv_comp_pathGroupEquivTreePresentation`. -/
@[simp] theorem π₁TreeEquiv_pathGroupEquivTreePresentation_apply
    (𝔸 : GraphOfGroups.{u, v, w, x} Γ) [∀ w, Subsingleton (𝔸.vertexGroup w)]
    (T₁ T₂ : Γ.SpanningTree) (v : Γ.V) (g : PathGroup Γ v) :
    T₁.π₁TreeEquiv T₂ v 𝔸 (T₁.pathGroupEquivTreePresentation v 𝔸 g) =
      T₂.pathGroupEquivTreePresentation v 𝔸 g :=
  DFunLike.congr_fun (π₁TreeEquiv_comp_pathGroupEquivTreePresentation 𝔸 T₁ T₂ v) g

end ChangeBaseAndPathGroup

end TauCeti.SerreGraph.SpanningTree

/-! ### Section 2: Edge homomorphisms, intersections, and `π₁Tree` normal form -/

namespace TauCeti.GraphOfGroups.π₁

section EdgeAndIntersection

variable {Γ : SerreGraph.{u, v}} {𝔸 : GraphOfGroups.{u, v, w, x} Γ}

/-- Embedding of the edge group `A_e` into `π₁(𝔸, a)` induced by an `𝔸`-path `p` from `a` to
`Γ.src e`, defined as `vertexHom p ∘ α_e`. -/
def dartEdgeHom {a : Γ.V} (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) :
    𝔸.edgeGroup (Γ.toGeomEdge e) →* π₁ 𝔸 a :=
  (vertexHom p).comp (𝔸.α e)

private theorem dartEdgeHom_def_raw {a : Γ.V} (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) :
    dartEdgeHom e p = (vertexHom p).comp (𝔸.α e) := rfl

/-- Definitional unfolding of `π₁.dartEdgeHom`. -/
theorem dartEdgeHom_def {a : Γ.V} (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) :
    dartEdgeHom e p = (vertexHom p).comp (𝔸.α e) := dartEdgeHom_def_raw e p

/-- Applying `π₁.dartEdgeHom e p` to an edge-group element `c`. -/
@[simp, grind =] theorem dartEdgeHom_apply {a : Γ.V} (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩)
    (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    dartEdgeHom e p c = vertexHom p (𝔸.α e c) := by rw [dartEdgeHom_def]; rfl

/-- `π₁.dartEdgeHom e p` is injective. -/
theorem dartEdgeHom_injective {a : Γ.V} (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) :
    Function.Injective (dartEdgeHom e p) :=
  (dartEdgeHom_def e p).symm ▸ (vertexHom_injective p).comp (𝔸.α_injective e)

/-- Edge-group compatibility in `π₁(𝔸, a)`: `dartEdgeHom e p` equals conjugation along
`p.cons (Letter.dart (Γ.dart e))` composed with `ω_e`. -/
theorem dartEdgeHom_eq_vertexHom_tgt_comp_ω {a : Γ.V} (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) :
    dartEdgeHom e p = (vertexHom (p.cons (Letter.dart (Γ.dart e)))).comp (𝔸.ω e) := by
  ext c
  simp only [dartEdgeHom_apply, MonoidHom.comp_apply, vertexHom_apply, mk_eq_mk_iff]
  rw [Path.comp_ofVertex]
  have hrev : (p.cons (Letter.dart (Γ.dart e))).reverse =
      (Path.ofDart (Quiver.reverse (Γ.dart e))).comp p.reverse := by
    rw [← Path.comp_ofDart, Quiver.Path.reverse_comp, Path.reverse_ofDart]
  rw [Path.comp_ofVertex, hrev, ← Quiver.Path.comp_assoc]
  refine Path.Homotopic.comp_right ?_ p.reverse
  rw [← Path.reverse_ofDart]
  refine (Path.Homotopic.comp_comp_reverse (p.cons (Letter.vertex (𝔸.α e c)))
    (Path.ofDart (Γ.dart e))).symm.trans ?_
  rw [Path.comp_ofDart]
  exact (Path.Homotopic.dart_ω e c p).symm.comp_right _

private theorem vertexHom_ofDart_ωArrow {a b : Γ.V} (e : a ⟶ b)
    (c : 𝔸.edgeGroup (Γ.toGeomEdge e.1)) :
    vertexHom (Path.ofDart e) (𝔸.ωArrow e c) =
      vertexHom (Quiver.Path.nil : 𝔸.Path ⟨a⟩ ⟨a⟩) (𝔸.αArrow e c) := by
  rw [vertexHom_apply, vertexHom_apply, mk_eq_mk_iff]
  have hleft :
      ((Path.ofDart e).comp (Path.ofVertex (𝔸.ωArrow e c))).comp (Path.ofDart e).reverse =
        ((Quiver.Path.nil.cons (Letter.dart e)).cons (Letter.vertex (𝔸.ωArrow e c))).comp
          (Path.ofDart (Quiver.reverse e)) := by
    rw [Path.comp_ofVertex, Path.reverse_ofDart, Path.ofDart_eq_nil_cons]
  rw [hleft]
  refine (Path.Homotopic.comp_right (Path.Homotopic.dart_ωArrow .nil e c) _).trans ?_
  rw [← Path.ofVertex_eq_nil_cons, ← Path.comp_ofDart (Path.ofVertex (𝔸.αArrow e c)) e,
    ← Path.reverse_ofDart]
  refine (Path.Homotopic.comp_comp_reverse _ (Path.ofDart e)).trans ?_
  rw [Quiver.Path.nil_comp]; exact .refl _

/-- At the source of a dart `e : a ⟶ b`, the intersection of the images of `A_a` along `.nil`
and `A_b` along `Path.ofDart e` in `π₁(𝔸, a)` equals the image of the edge group along `α_e`. -/
theorem inf_range_vertexHom_ofDart {a b : Γ.V} (e : a ⟶ b) :
    (vertexHom (Quiver.Path.nil : 𝔸.Path ⟨a⟩ ⟨a⟩)).range ⊓ (vertexHom (Path.ofDart e)).range =
      ((vertexHom (Quiver.Path.nil : 𝔸.Path ⟨a⟩ ⟨a⟩)).comp (𝔸.αArrow e)).range := by
  apply le_antisymm
  · rintro x ⟨⟨g, hg⟩, ⟨h, hh⟩⟩
    have hhom :
        (AlternatingPath.cons
          (AlternatingPath.cons (AlternatingPath.single (1 : 𝔸.vertexGroup a)) e h)
          (Quiver.reverse e) (1 : 𝔸.vertexGroup a)).toPath.Homotopic (Path.ofVertex g) := by
      have hpath :
          (AlternatingPath.cons
            (AlternatingPath.cons (AlternatingPath.single (1 : 𝔸.vertexGroup a)) e h)
            (Quiver.reverse e) (1 : 𝔸.vertexGroup a)).toPath.Homotopic
            (((Path.ofDart e).comp (Path.ofVertex h)).comp (Path.ofDart e).reverse) := by
        simp only [AlternatingPath.toPath_cons, AlternatingPath.toPath_single,
          Path.comp_ofVertex, Path.reverse_ofDart]
        refine (Path.Homotopic.one _).trans ((((Path.Homotopic.ofVertex_one.cons _).cons _).cons
          _).trans ?_)
        rw [Path.ofDart_eq_nil_cons, Path.comp_ofDart]; exact .refl _
      refine hpath.trans ?_
      rw [← mk_eq_mk_iff, ← vertexHom_apply, hh, ← hg, vertexHom_nil_apply]
    have hnotred :
        ¬ (AlternatingPath.cons
          (AlternatingPath.cons (AlternatingPath.single (1 : 𝔸.vertexGroup a)) e h)
          (Quiver.reverse e) (1 : 𝔸.vertexGroup a)).IsReduced := by
      intro hred
      have hlen := congrArg AlternatingPath.length
        ((AlternatingPath.IsReduced.toPath_homotopic_ofVertex_iff hred).mp hhom)
      simp only [AlternatingPath.length_cons, AlternatingPath.length_single] at hlen; omega
    rw [AlternatingPath.isReduced_cons_iff, AlternatingPath.isReduced_cons_iff] at hnotred
    have hcan : (AlternatingPath.cons (AlternatingPath.single (1 : 𝔸.vertexGroup a)) e h).Cancels
        (Quiver.reverse e) := by
      simpa [AlternatingPath.isReduced_single, AlternatingPath.not_cancels_single] using hnotred
    rw [AlternatingPath.cancels_cons_iff_ωArrow] at hcan
    obtain ⟨c, hc⟩ := hcan.2
    exact ⟨c, by simp only [MonoidHom.comp_apply, ← hh, ← hc, vertexHom_ofDart_ωArrow]⟩
  · rintro x ⟨c, rfl⟩
    exact ⟨⟨𝔸.αArrow e c, rfl⟩, ⟨𝔸.ωArrow e c, vertexHom_ofDart_ωArrow e c⟩⟩

/-- Generalization of `inf_range_vertexHom_ofDart` along an arbitrary path `p : 𝔸.Path ⟨a⟩ ⟨b⟩`
followed by a dart `e : b ⟶ c`. -/
theorem inf_range_vertexHom_cons_ofDart {a b c : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩) (e : b ⟶ c) :
    (vertexHom p).range ⊓ (vertexHom (p.cons (Letter.dart e))).range =
      ((vertexHom p).comp (𝔸.αArrow e)).range := by
  have h1 : (vertexHom p).range = (vertexHom (Quiver.Path.nil : 𝔸.Path ⟨b⟩ ⟨b⟩)).range.map
      (conjPathEquiv p).toMonoidHom := by
    rw [← MonoidHom.range_comp, conjPathEquiv_vertexHom, Quiver.Path.comp_nil]
  have h2 : (vertexHom (p.cons (Letter.dart e))).range =
      (vertexHom (Path.ofDart e)).range.map (conjPathEquiv p).toMonoidHom := by
    rw [← MonoidHom.range_comp, conjPathEquiv_vertexHom, Path.comp_ofDart]
  have h3 : ((vertexHom p).comp (𝔸.αArrow e)).range =
      ((vertexHom (Quiver.Path.nil : 𝔸.Path ⟨b⟩ ⟨b⟩)).comp (𝔸.αArrow e)).range.map
        (conjPathEquiv p).toMonoidHom := by
    rw [← MonoidHom.range_comp, ← MonoidHom.comp_assoc, conjPathEquiv_vertexHom,
      Quiver.Path.comp_nil]
  rw [h1, h2, h3, ← Subgroup.map_inf _ _ (conjPathEquiv p).toMonoidHom (conjPathEquiv p).injective,
    inf_range_vertexHom_ofDart e]

/-- Specialization of `inf_range_vertexHom_cons_ofDart` to `Γ.dart e` and `dartEdgeHom e p`. -/
theorem inf_range_vertexHom_cons_dart_eq {a : Γ.V} (e : Γ.E) (p : 𝔸.Path ⟨a⟩ ⟨Γ.src e⟩) :
    (vertexHom p).range ⊓ (vertexHom (p.cons (Letter.dart (Γ.dart e)))).range =
      (dartEdgeHom e p).range := by
  rw [inf_range_vertexHom_cons_ofDart p (Γ.dart e), Γ.dart_def, αArrow_mk, dartEdgeHom_def]

end EdgeAndIntersection

end TauCeti.GraphOfGroups.π₁

namespace TauCeti.GraphOfGroups.π₁Tree

section EdgeHomAndNormalWord

variable {Γ : SerreGraph.{u, v}} {𝔸 : GraphOfGroups.{u, v, w, x} Γ}

/-- Embedding of the edge group `A_e` into `π₁(𝔸, T)` defined as `of T (Γ.src e) ∘ α_e`. -/
def edgeHom (T : Set Γ.E) (e : Γ.E) : 𝔸.edgeGroup (Γ.toGeomEdge e) →* π₁Tree 𝔸 T :=
  (of T (Γ.src e)).comp (𝔸.α e)

private theorem edgeHom_def_raw (T : Set Γ.E) (e : Γ.E) :
    edgeHom (𝔸 := 𝔸) T e = (of T (Γ.src e)).comp (𝔸.α e) := rfl

/-- Definitional unfolding of `π₁Tree.edgeHom`. -/
theorem edgeHom_def (T : Set Γ.E) (e : Γ.E) :
    edgeHom (𝔸 := 𝔸) T e = (of T (Γ.src e)).comp (𝔸.α e) := edgeHom_def_raw T e

/-- Applying `π₁Tree.edgeHom T e` to an edge-group element `c`. -/
@[simp, grind =] theorem edgeHom_apply (T : Set Γ.E) (e : Γ.E)
    (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    edgeHom (𝔸 := 𝔸) T e c = of T (Γ.src e) (𝔸.α e c) := by rw [edgeHom_def]; rfl

/-- Edge relation for `π₁Tree.edgeHom`: `edgeHom T e c = edge T e * of T (Γ.tgt e) (ω_e c) *
(edge T e)⁻¹`. -/
theorem edgeHom_eq_edge_conj_ω (T : Set Γ.E) (e : Γ.E) (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    edgeHom (𝔸 := 𝔸) T e c = edge T e * of T (Γ.tgt e) (𝔸.ω e c) * (edge T e)⁻¹ := by
  rw [edgeHom_apply, edge_mul_of_ω_mul_edge_inv]

/-- `π₁Tree.edgeHom T.darts e` is injective for every spanning tree `T`. -/
theorem edgeHom_injective (T : Γ.SpanningTree) (e : Γ.E) :
    Function.Injective (edgeHom (𝔸 := 𝔸) T.darts e) :=
  (edgeHom_def T.darts e).symm ▸ (of_injective T subset_rfl (Γ.src e)).comp (𝔸.α_injective e)

/-- In `π₁(𝔸, T.darts)`, the intersection of `of T.darts (Γ.src e)` with the `edge T.darts e`-
conjugate of `of T.darts (Γ.tgt e)` equals `(edgeHom T.darts e).range`. -/
theorem inf_range_of_edge_conj (T : Γ.SpanningTree) (e : Γ.E) :
    (of (𝔸 := 𝔸) T.darts (Γ.src e)).range ⊓
        ((of (𝔸 := 𝔸) T.darts (Γ.tgt e)).range.map
          (MulAut.conj (edge T.darts e)).toMonoidHom) =
      (edgeHom (𝔸 := 𝔸) T.darts e).range := by
  let ψ := (T.π₁Equivπ₁Tree (Γ.src e) 𝔸).toMonoidHom
  have h1 : (of (𝔸 := 𝔸) T.darts (Γ.src e)).range =
      (π₁.vertexHom (Quiver.Path.nil : 𝔸.Path ⟨Γ.src e⟩ ⟨Γ.src e⟩)).range.map ψ := by
    rw [← MonoidHom.range_comp]
    exact congrArg MonoidHom.range (MonoidHom.ext fun g ↦ by simp [ψ])
  have h2 : ((of (𝔸 := 𝔸) T.darts (Γ.tgt e)).range.map
      (MulAut.conj (edge T.darts e)).toMonoidHom) =
      (π₁.vertexHom (Path.ofDart (Γ.dart e))).range.map ψ := by
    rw [← MonoidHom.range_comp, ← MonoidHom.range_comp]
    exact congrArg MonoidHom.range (MonoidHom.ext fun g ↦ by simp [ψ, mul_assoc])
  have h3 : (edgeHom (𝔸 := 𝔸) T.darts e).range =
      ((π₁.vertexHom (Quiver.Path.nil : 𝔸.Path ⟨Γ.src e⟩ ⟨Γ.src e⟩)).comp
        (𝔸.αArrow (Γ.dart e))).range.map ψ := by
    rw [MonoidHom.range_comp, 𝔸.range_αArrow_dart, ← MonoidHom.range_comp,
      ← MonoidHom.range_comp]
    exact congrArg MonoidHom.range (MonoidHom.ext fun c ↦ by simp [ψ])
  rw [h1, h2, h3, ← Subgroup.map_inf _ _ ψ (T.π₁Equivπ₁Tree (Γ.src e) 𝔸).injective,
    π₁.inf_range_vertexHom_ofDart (Γ.dart e)]

/-- Normal-word bijection `π₁(𝔸, T.darts) ≃ NormalWord d a a` induced by Serre's spanning-tree
isomorphism and `π₁.normalWordEquiv`. -/
noncomputable def normalWordEquiv (T : Γ.SpanningTree) (d : 𝔸.Transversal) (a : Γ.V) :
    π₁Tree 𝔸 T.darts ≃ NormalWord d a a :=
  (T.π₁Equivπ₁Tree a 𝔸).symm.toEquiv.trans (π₁.normalWordEquiv d a)

/-- Inverse evaluation of `π₁Tree.normalWordEquiv`. -/
@[simp, grind =] theorem normalWordEquiv_symm_apply (T : Γ.SpanningTree) (d : 𝔸.Transversal)
    (a : Γ.V) (w : NormalWord d a a) :
    (normalWordEquiv T d a).symm w = w.toPath.toπ₁Tree T.darts := by simp [normalWordEquiv]

/-- At the base vertex `a`, `π₁Tree.normalWordEquiv T d a` maps `of T.darts a g` to
`NormalWord.single d g`. -/
@[simp, grind =] theorem normalWordEquiv_of_base (T : Γ.SpanningTree) (d : 𝔸.Transversal)
    (a : Γ.V) (g : 𝔸.vertexGroup a) :
    normalWordEquiv T d a (of T.darts a g) = NormalWord.single d g := by
  apply (normalWordEquiv T d a).symm.injective; simp

/-- **Higgins-Britton normal form for `π₁(𝔸, T)`**: every element of `π₁(𝔸, T.darts)` is
represented by a unique normalized closed alternating word `w : NormalWord d a a` at any
base vertex `a : Γ.V`. -/
theorem existsUnique_normalWord (T : Γ.SpanningTree) (d : 𝔸.Transversal) (a : Γ.V)
    (x : π₁Tree 𝔸 T.darts) :
    ∃! w : NormalWord d a a, w.toPath.toπ₁Tree T.darts = x := by
  refine ⟨normalWordEquiv T d a x, ?_, fun w hw ↦ ?_⟩
  · dsimp only
    rw [← normalWordEquiv_symm_apply T d a]
    exact (normalWordEquiv T d a).symm_apply_apply x
  · apply (normalWordEquiv T d a).symm.injective
    rw [normalWordEquiv_symm_apply, (normalWordEquiv T d a).symm_apply_apply, hw]

/-- An element `x : π₁(𝔸, T)` lies in the vertex group image `(of T.darts a).range` if and only
if its normal word at `a` has zero dart length. -/
theorem mem_range_of_iff_normalWord_length_zero (T : Γ.SpanningTree) (d : 𝔸.Transversal)
    (a : Γ.V) (x : π₁Tree 𝔸 T.darts) :
    x ∈ (of (𝔸 := 𝔸) T.darts a).range ↔
      (normalWordEquiv T d a x).toAlternatingPath.length = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    simp
  · intro hlen
    let w := normalWordEquiv T d a x
    have hw : w.toPath.toπ₁Tree T.darts = x := by
      rw [← normalWordEquiv_symm_apply T d a w]
      exact (normalWordEquiv T d a).symm_apply_apply x
    rw [AlternatingPath.length_eq_zero_iff] at hlen
    refine ⟨w.toAlternatingPath.last, ?_⟩
    rw [← hw, NormalWord.toPath_def, hlen, AlternatingPath.toPath_single, Path.toπ₁Tree_ofVertex,
      AlternatingPath.last_single]

end EdgeHomAndNormalWord

end TauCeti.GraphOfGroups.π₁Tree

/-! ### Section 3: Operations and cyclic reduction on `AlternatingPath` -/

namespace TauCeti.GraphOfGroups.AlternatingPath

section Operations

variable {Γ : SerreGraph.{u, v}} {𝔸 : GraphOfGroups.{u, v, w, x} Γ} {a : Γ.V}

/-- The initial vertex-group element `g₀ ∈ A_a` of an alternating path `g₀, e₁, g₁, …, e_k, g_k`. -/
def head : ∀ {b : Γ.V}, 𝔸.AlternatingPath a b → 𝔸.vertexGroup a
  | _, single g => g
  | _, cons p _ _ => p.head

private theorem head_single_raw (g : 𝔸.vertexGroup a) :
    (single g : 𝔸.AlternatingPath a a).head = g := rfl

private theorem head_cons_raw {b c : Γ.V} (p : 𝔸.AlternatingPath a b) (e : b ⟶ c)
    (g : 𝔸.vertexGroup c) : (cons p e g).head = p.head := rfl

/-- The initial element of `single g` is `g`. -/
@[simp, grind =] theorem head_single (g : 𝔸.vertexGroup a) :
    (single g : 𝔸.AlternatingPath a a).head = g := head_single_raw g

/-- The initial element of `cons p e g` is `p.head`. -/
@[simp, grind =] theorem head_cons {b c : Γ.V} (p : 𝔸.AlternatingPath a b) (e : b ⟶ c)
    (g : 𝔸.vertexGroup c) : (cons p e g).head = p.head := head_cons_raw p e g

/-- Modifying the last element of a positive-length path does not change `head`. -/
theorem head_setLast_of_length_pos {b : Γ.V} (p : 𝔸.AlternatingPath a b) (hp : 0 < p.length)
    (g : 𝔸.vertexGroup b) : (p.setLast g).head = p.head := by
  cases p with | single _ => simp at hp | cons p' e' _ => simp

/-- Left-multiplying the initial vertex-group element `g₀` of an alternating path by `h ∈ A_a`. -/
def mulHead : ∀ {b : Γ.V}, 𝔸.AlternatingPath a b → 𝔸.vertexGroup a → 𝔸.AlternatingPath a b
  | _, single g, h => single (h * g)
  | _, cons p e g, h => cons (p.mulHead h) e g

private theorem mulHead_single_raw (g h : 𝔸.vertexGroup a) :
    (single g : 𝔸.AlternatingPath a a).mulHead h = single (h * g) := rfl

private theorem mulHead_cons_raw {b c : Γ.V} (p : 𝔸.AlternatingPath a b) (e : b ⟶ c)
    (g : 𝔸.vertexGroup c) (h : 𝔸.vertexGroup a) :
    (cons p e g).mulHead h = cons (p.mulHead h) e g := rfl

/-- `mulHead` on `single g` multiplies `h * g`. -/
@[simp, grind =] theorem mulHead_single (g h : 𝔸.vertexGroup a) :
    (single g : 𝔸.AlternatingPath a a).mulHead h = single (h * g) := mulHead_single_raw g h

/-- `mulHead` on `cons p e g` pushes into `p`. -/
@[simp, grind =] theorem mulHead_cons {b c : Γ.V} (p : 𝔸.AlternatingPath a b) (e : b ⟶ c)
    (g : 𝔸.vertexGroup c) (h : 𝔸.vertexGroup a) :
    (cons p e g).mulHead h = cons (p.mulHead h) e g := mulHead_cons_raw p e g h

/-- `head` of `p.mulHead h` is `h * p.head`. -/
@[simp, grind =] theorem head_mulHead {b : Γ.V} (p : 𝔸.AlternatingPath a b)
    (h : 𝔸.vertexGroup a) : (p.mulHead h).head = h * p.head := by
  induction p with | single g => simp | cons p e g ih => simp [ih]

/-- Left-multiplying by `1` leaves an alternating path unchanged. -/
@[simp, grind =] theorem mulHead_one {b : Γ.V} (p : 𝔸.AlternatingPath a b) :
    p.mulHead 1 = p := by
  induction p with | single g => simp | cons p e g ih => simp [ih]

/-- Successive left-multiplications combine via `h₂ * h₁`. -/
@[simp, grind =] theorem mulHead_mulHead {b : Γ.V} (p : 𝔸.AlternatingPath a b)
    (h₁ h₂ : 𝔸.vertexGroup a) : (p.mulHead h₁).mulHead h₂ = p.mulHead (h₂ * h₁) := by
  induction p with | single g => simp [mul_assoc] | cons p e g ih => simp [ih]

/-- Left-multiplying the head preserves path length. -/
@[simp, grind =] theorem length_mulHead {b : Γ.V} (p : 𝔸.AlternatingPath a b)
    (h : 𝔸.vertexGroup a) : (p.mulHead h).length = p.length := by
  induction p with | single g => simp | cons p e g ih => simp [ih]

/-- Left-multiplying the head does not affect right-cancellation with a dart `e`. -/
@[simp, grind =] theorem cancels_mulHead_iff {b c : Γ.V} (p : 𝔸.AlternatingPath a b)
    (e : b ⟶ c) (h : 𝔸.vertexGroup a) : (p.mulHead h).Cancels e ↔ p.Cancels e := by
  cases p <;> simp

/-- Left-multiplying the head preserves reducedness. -/
@[simp, grind =] theorem isReduced_mulHead_iff {b : Γ.V} (p : 𝔸.AlternatingPath a b)
    (h : 𝔸.vertexGroup a) : (p.mulHead h).IsReduced ↔ p.IsReduced := by
  induction p with | single g => simp | cons p e g ih => simp [isReduced_cons_iff, ih]

/-- `p.mulHead h` spells a path homotopic to `Path.ofVertex h` followed by `p.toPath`. -/
theorem toPath_mulHead_homotopic {b : Γ.V} (p : 𝔸.AlternatingPath a b) (h : 𝔸.vertexGroup a) :
    Path.Homotopic (p.mulHead h).toPath ((Path.ofVertex h).comp p.toPath) := by
  induction p with
  | single g =>
    simp only [mulHead_single, toPath_single, Path.ofVertex_eq_nil_cons, Quiver.Path.comp_cons,
      Quiver.Path.comp_nil]
    exact (Path.Homotopic.mul .nil h g).symm
  | cons p e g ih =>
    simp only [mulHead_cons, toPath_cons, Quiver.Path.comp_cons]; exact (ih.cons _).cons _

/-- Concatenation of composable alternating paths, merging `p.last` with `q.head`. -/
def append {b : Γ.V} (p : 𝔸.AlternatingPath a b) :
    ∀ {c : Γ.V}, 𝔸.AlternatingPath b c → 𝔸.AlternatingPath a c
  | _, single h => p.setLast (p.last * h)
  | _, cons q e g => cons (p.append q) e g

private theorem append_single_right_raw {b : Γ.V} (p : 𝔸.AlternatingPath a b)
    (h : 𝔸.vertexGroup b) : p.append (single h) = p.setLast (p.last * h) := rfl

private theorem append_cons_raw {b c d : Γ.V} (p : 𝔸.AlternatingPath a b)
    (q : 𝔸.AlternatingPath b c) (e : c ⟶ d) (g : 𝔸.vertexGroup d) :
    p.append (cons q e g) = cons (p.append q) e g := rfl

/-- Appending `single h` on the right multiplies `h` onto `p.last`. -/
@[simp, grind =] theorem append_single_right {b : Γ.V} (p : 𝔸.AlternatingPath a b)
    (h : 𝔸.vertexGroup b) : p.append (single h) = p.setLast (p.last * h) :=
  append_single_right_raw p h

/-- Appending `cons q e g` on the right pushes `append` onto `q`. -/
@[simp, grind =] theorem append_cons {b c d : Γ.V} (p : 𝔸.AlternatingPath a b)
    (q : 𝔸.AlternatingPath b c) (e : c ⟶ d) (g : 𝔸.vertexGroup d) :
    p.append (cons q e g) = cons (p.append q) e g := append_cons_raw p q e g

/-- Appending `single g` on the left multiplies `g` onto `q.head`. -/
@[simp, grind =] theorem append_single_left {b : Γ.V} (g : 𝔸.vertexGroup a)
    (q : 𝔸.AlternatingPath a b) : (single g).append q = q.mulHead g := by
  induction q with | single h => simp | cons q e h ih => simp [ih]

/-- `single 1` is a left identity for `append`. -/
theorem append_single_one_left {b : Γ.V} (q : 𝔸.AlternatingPath a b) :
    (single (1 : 𝔸.vertexGroup a)).append q = q := by simp

/-- `single 1` is a right identity for `append`. -/
theorem append_single_one_right {b : Γ.V} (p : 𝔸.AlternatingPath a b) :
    p.append (single (1 : 𝔸.vertexGroup b)) = p := by simp

/-- Lengths add under `append`. -/
@[simp, grind =] theorem length_append {b c : Γ.V} (p : 𝔸.AlternatingPath a b)
    (q : 𝔸.AlternatingPath b c) : (p.append q).length = p.length + q.length := by
  induction q with | single h => simp | cons q e g ih => simp [ih, Nat.add_assoc]

/-- `append` is associative. -/
theorem append_assoc {b c d : Γ.V} (p : 𝔸.AlternatingPath a b)
    (q : 𝔸.AlternatingPath b c) (r : 𝔸.AlternatingPath c d) :
    (p.append q).append r = p.append (q.append r) := by
  induction r with
  | single h => cases q with | single k => simp [mul_assoc] | cons q' e k => simp
  | cons r e g ih => simp [ih]

/-- `p.append q` spells a path homotopic to `p.toPath.comp q.toPath`. -/
theorem toPath_append_homotopic {b c : Γ.V} (p : 𝔸.AlternatingPath a b)
    (q : 𝔸.AlternatingPath b c) : Path.Homotopic (p.append q).toPath (p.toPath.comp q.toPath) := by
  induction q with
  | single h =>
    simp only [append_single_right, toPath_single, Path.comp_ofVertex]
    exact toPath_setLast_mul_homotopic p h
  | cons q e g ih =>
    simp only [append_cons, toPath_cons, Quiver.Path.comp_cons]; exact (ih.cons _).cons _

/-- Junction cancellation predicate: `p.CancelsFirst q` holds when the last dart of `p` cancels
with the first dart of `q` across `p.last * q.head`. -/
def CancelsFirst {c : Γ.V} (p : 𝔸.AlternatingPath c a) :
    ∀ {b : Γ.V}, 𝔸.AlternatingPath a b → Prop
  | _, single _ => False
  | _, cons (single h) e _ => (p.setLast (p.last * h)).Cancels e
  | _, cons (cons q e' g') _ _ => p.CancelsFirst (cons q e' g')

@[simp] theorem cancelsFirst_single_right {c : Γ.V} (p : 𝔸.AlternatingPath c a)
    (h : 𝔸.vertexGroup a) : ¬ p.CancelsFirst (single h) := id

@[simp] theorem cancelsFirst_cons_single {c b : Γ.V} (p : 𝔸.AlternatingPath c a)
    (h : 𝔸.vertexGroup a) (e : a ⟶ b) (g : 𝔸.vertexGroup b) :
    p.CancelsFirst (cons (single h) e g) ↔ (p.setLast (p.last * h)).Cancels e := Iff.rfl

@[simp] theorem cancelsFirst_cons_cons {c b d f : Γ.V} (p : 𝔸.AlternatingPath c a)
    (q : 𝔸.AlternatingPath a b) (e' : b ⟶ d) (g' : 𝔸.vertexGroup d)
    (e : d ⟶ f) (g : 𝔸.vertexGroup f) :
    p.CancelsFirst (cons (cons q e' g') e g) ↔ p.CancelsFirst (cons q e' g') := Iff.rfl

@[simp] theorem cancelsFirst_single_left {b : Γ.V} (g : 𝔸.vertexGroup a)
    (q : 𝔸.AlternatingPath a b) : ¬ (single g : 𝔸.AlternatingPath a a).CancelsFirst q := by
  induction q with
  | single h => simp
  | cons q e h ih => cases q with | single h₀ => simp | cons q' e' g' => exact ih

theorem cancelsFirst_append_left {c d b : Γ.V} (p : 𝔸.AlternatingPath c d)
    (q : 𝔸.AlternatingPath d a) (hq : 0 < q.length) (r : 𝔸.AlternatingPath a b) :
    (p.append q).CancelsFirst r ↔ q.CancelsFirst r := by
  obtain ⟨b', q', e', g', rfl⟩ := length_ne_zero_iff_eq_cons.mp hq.ne'
  induction r with
  | single h => simp
  | cons r e g ih =>
    cases r with | single h => simp [append_cons] | cons r' e'' g'' => simpa [append_cons] using ih

/-- Exact reducedness criterion for `p.append q`. -/
theorem isReduced_append_iff {b c : Γ.V} (p : 𝔸.AlternatingPath a b)
    (q : 𝔸.AlternatingPath b c) :
    (p.append q).IsReduced ↔ p.IsReduced ∧ q.IsReduced ∧ ¬ p.CancelsFirst q := by
  induction q with
  | single h => simp
  | cons q e g ih =>
    cases q with
    | single h =>
      simp only [append_cons, append_single_right, isReduced_cons_iff, isReduced_setLast,
        isReduced_single, not_cancels_single, not_false_eq_true, and_true, true_and,
        cancelsFirst_cons_single]
    | cons q' e' g' =>
      have hq' := isReduced_cons_iff q' e' g'
      rw [append_cons, isReduced_cons_iff, ih, hq', isReduced_cons_iff,
        cancelsFirst_cons_cons, append_cons, cancels_cons_iff, cancels_cons_iff]
      tauto

/-- `n`-fold concatenation power of a closed alternating path `p : 𝔸.AlternatingPath a a`. -/
def pow (p : 𝔸.AlternatingPath a a) : ℕ → 𝔸.AlternatingPath a a
  | 0 => single 1
  | n + 1 => (p.pow n).append p

private theorem pow_zero_raw (p : 𝔸.AlternatingPath a a) : p.pow 0 = single 1 := rfl

private theorem pow_succ_raw (p : 𝔸.AlternatingPath a a) (n : ℕ) :
    p.pow (n + 1) = (p.pow n).append p := rfl

/-- Zeroth power of a closed alternating path is `single 1`. -/
@[simp, grind =] theorem pow_zero (p : 𝔸.AlternatingPath a a) : p.pow 0 = single 1 :=
  pow_zero_raw p

/-- Successor step of `AlternatingPath.pow`. -/
@[simp, grind =] theorem pow_succ (p : 𝔸.AlternatingPath a a) (n : ℕ) :
    p.pow (n + 1) = (p.pow n).append p := pow_succ_raw p n

/-- First power of a closed alternating path is itself. -/
theorem pow_one (p : 𝔸.AlternatingPath a a) : p.pow 1 = p := by simp

/-- Alternative successor law `p.pow (n + 1) = p.append (p.pow n)`. -/
theorem pow_succ' (p : 𝔸.AlternatingPath a a) (n : ℕ) :
    p.pow (n + 1) = p.append (p.pow n) := by
  induction n with
  | zero => simp
  | succ n ih => nth_rw 1 [pow_succ, ih]; rw [append_assoc, ← pow_succ]

/-- Length of `p.pow n` is `n * p.length`. -/
@[simp, grind =] theorem length_pow (p : 𝔸.AlternatingPath a a) (n : ℕ) :
    (p.pow n).length = n * p.length := by
  induction n with | zero => simp | succ n ih => simp [ih, Nat.succ_mul]

/-- The class of `p.pow n` in `π₁(𝔸, a)` is `(π₁.mk p.toPath) ^ n`. -/
@[simp, grind =] theorem π₁_mk_toPath_pow (p : 𝔸.AlternatingPath a a) (n : ℕ) :
    π₁.mk (p.pow n).toPath = (π₁.mk p.toPath) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, _root_.pow_succ, π₁.mk_eq_mk_iff.mpr (toPath_append_homotopic (p.pow n) p),
      π₁.mk_comp, ih]

/-- The image of `p.pow n` in `π₁(𝔸, T)` is `(p.toPath.toπ₁Tree T) ^ n`. -/
@[simp, grind =] theorem toπ₁Tree_toPath_pow (T : Set Γ.E) (p : 𝔸.AlternatingPath a a)
    (n : ℕ) : (p.pow n).toPath.toπ₁Tree T = (p.toPath.toπ₁Tree T) ^ n := by
  have h := congrArg (π₁.toπ₁Tree 𝔸 a T) (π₁_mk_toPath_pow p n)
  simpa only [π₁.toπ₁Tree_mk, map_pow] using h

end Operations

section CyclicReduction

variable {Γ : SerreGraph.{u, v}} {𝔸 : GraphOfGroups.{u, v, w, x} Γ} {a : Γ.V}

/-- A reduced closed alternating path `p : 𝔸.AlternatingPath a a` of positive length does not lie
in `π₁Tree.of T.darts a` in `π₁(𝔸, T.darts)` for any spanning tree `T`. -/
theorem IsReduced.toπ₁Tree_notMem_range_of (T : Γ.SpanningTree) {p : 𝔸.AlternatingPath a a}
    (hp : p.IsReduced) (hp0 : 0 < p.length) :
    p.toPath.toπ₁Tree T.darts ∉ (π₁Tree.of (𝔸 := 𝔸) T.darts a).range := by
  rintro ⟨g, hg⟩
  have hmk : π₁.mk p.toPath = π₁.mk (Path.ofVertex g) := by
    apply (T.π₁Equivπ₁Tree a 𝔸).injective
    simp only [SerreGraph.SpanningTree.π₁Equivπ₁Tree_mk, Path.toπ₁Tree_ofVertex, hg]
  rw [π₁.mk_eq_mk_iff, hp.toPath_homotopic_ofVertex_iff] at hmk
  rw [hmk, length_single] at hp0
  exact Nat.lt_irrefl 0 hp0

/-- A reduced closed alternating path `p : 𝔸.AlternatingPath a a` of positive length is nontrivial
in `π₁(𝔸, T.darts)` for every spanning tree `T`. -/
theorem IsReduced.toπ₁Tree_ne_one (T : Γ.SpanningTree) {p : 𝔸.AlternatingPath a a}
    (hp : p.IsReduced) (hp0 : 0 < p.length) : p.toPath.toπ₁Tree T.darts ≠ 1 :=
  fun h1 ↦ hp.toπ₁Tree_notMem_range_of T hp0 (h1 ▸ (π₁Tree.of T.darts a).range.one_mem)

/-- Exact triviality criterion for a reduced closed alternating path in `π₁(𝔸, T)`. -/
theorem IsReduced.toπ₁Tree_eq_one_iff (T : Γ.SpanningTree) {p : 𝔸.AlternatingPath a a}
    (hp : p.IsReduced) :
    p.toPath.toπ₁Tree T.darts = 1 ↔ p = single (1 : 𝔸.vertexGroup a) := by
  constructor
  · intro h1
    have hlen : p.length = 0 := by
      by_contra hne
      exact hp.toπ₁Tree_ne_one T (Nat.pos_of_ne_zero hne) h1
    rw [length_eq_zero_iff] at hlen
    have hg : p.last = 1 := by
      apply π₁Tree.of_injective T subset_rfl a
      rw [map_one, ← h1]
      conv_rhs => rw [hlen]
      simp [toPath_single]
    rw [hlen, hg]
  · rintro rfl
    simp [toPath_single]

/-- A closed alternating path `p : 𝔸.AlternatingPath a a` is cyclically reduced if both `p` and
`p.append p` are reduced. -/
def IsCyclicallyReduced (p : 𝔸.AlternatingPath a a) : Prop :=
  p.IsReduced ∧ (p.append p).IsReduced

private theorem isCyclicallyReduced_def_raw (p : 𝔸.AlternatingPath a a) :
    p.IsCyclicallyReduced = (p.IsReduced ∧ (p.append p).IsReduced) := rfl

/-- Definitional unfolding of `AlternatingPath.IsCyclicallyReduced`. -/
theorem isCyclicallyReduced_def (p : 𝔸.AlternatingPath a a) :
    p.IsCyclicallyReduced = (p.IsReduced ∧ (p.append p).IsReduced) :=
  isCyclicallyReduced_def_raw p

/-- Equivalence characterization of `AlternatingPath.IsCyclicallyReduced`. -/
theorem isCyclicallyReduced_iff (p : 𝔸.AlternatingPath a a) :
    p.IsCyclicallyReduced ↔ p.IsReduced ∧ (p.append p).IsReduced := by rw [isCyclicallyReduced_def]

/-- Junction-cancellation characterization of `AlternatingPath.IsCyclicallyReduced`. -/
theorem isCyclicallyReduced_iff_not_cancelsFirst (p : 𝔸.AlternatingPath a a) :
    p.IsCyclicallyReduced ↔ p.IsReduced ∧ ¬ p.CancelsFirst p := by
  rw [isCyclicallyReduced_iff, isReduced_append_iff]; tauto

/-- Every length-zero closed alternating path `single g` is cyclically reduced. -/
@[simp] theorem isCyclicallyReduced_single (g : 𝔸.vertexGroup a) :
    (single g : 𝔸.AlternatingPath a a).IsCyclicallyReduced := by
  rw [isCyclicallyReduced_iff]; simp

/-- Every length-one closed alternating loop `cons (single g₀) e g₁` is cyclically reduced. -/
@[simp] theorem isCyclicallyReduced_cons_single (g₀ : 𝔸.vertexGroup a) (e : a ⟶ a)
    (g₁ : 𝔸.vertexGroup a) : (cons (single g₀) e g₁).IsCyclicallyReduced := by
  rw [isCyclicallyReduced_iff_not_cancelsFirst]
  refine ⟨by simp, ?_⟩
  simp only [cancelsFirst_cons_single, setLast_cons, cancels_cons_iff]
  exact fun ⟨hrev, _⟩ ↦ Γ.rev_ne e.1 hrev.symm

/-- Every positive power `p.pow (n + 1)` of a cyclically reduced path `p` is reduced. -/
theorem IsCyclicallyReduced.isReduced_pow_succ {p : 𝔸.AlternatingPath a a}
    (hp : p.IsCyclicallyReduced) (n : ℕ) : (p.pow (n + 1)).IsReduced := by
  rw [isCyclicallyReduced_iff_not_cancelsFirst] at hp
  cases p with
  | single g => induction n with | zero => simp | succ n ih => simpa [pow_succ] using ih
  | cons p' e g =>
    induction n with
    | zero => simpa using hp.1
    | succ n ih =>
      rw [pow_succ, isReduced_append_iff]
      refine ⟨ih, hp.1, ?_⟩
      nth_rw 1 [pow_succ]; rw [cancelsFirst_append_left _ _ (by simp)]; exact hp.2

/-- A cyclically reduced closed alternating path of positive length has infinite order in
`π₁(𝔸, a)`. -/
theorem IsCyclicallyReduced.not_isOfFinOrder {p : 𝔸.AlternatingPath a a}
    (hp : p.IsCyclicallyReduced) (hp0 : 0 < p.length) : ¬ IsOfFinOrder (π₁.mk p.toPath) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, hpow⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [← π₁_mk_toPath_pow, ← π₁.mk_nil, π₁.mk_eq_mk_iff,
    (hp.isReduced_pow_succ k).toPath_homotopic_nil_iff] at hpow
  have hlen := congrArg AlternatingPath.length hpow
  simp only [length_pow, length_single] at hlen
  have : 0 < (k + 1) * p.length := Nat.mul_pos (Nat.succ_pos k) hp0
  omega

/-- A cyclically reduced closed alternating path of positive length has infinite order in
`π₁(𝔸, T.darts)` for every spanning tree `T`. -/
theorem IsCyclicallyReduced.not_isOfFinOrder_toπ₁Tree (T : Γ.SpanningTree)
    {p : 𝔸.AlternatingPath a a} (hp : p.IsCyclicallyReduced) (hp0 : 0 < p.length) :
    ¬ IsOfFinOrder (p.toPath.toπ₁Tree T.darts) := by
  intro hfin
  apply hp.not_isOfFinOrder hp0
  have hmap := ((T.π₁Equivπ₁Tree a 𝔸).symm.toMonoidHom).isOfFinOrder hfin
  simpa only [MulEquiv.coe_toMonoidHom,
    ← SerreGraph.SpanningTree.π₁Equivπ₁Tree_mk T a 𝔸 p.toPath, MulEquiv.symm_apply_apply] using hmap

/-- A cyclically reduced closed alternating path of positive length is not conjugate in
`π₁(𝔸, T.darts)` to any vertex-group element `of T.darts v g`. -/
theorem IsCyclicallyReduced.not_isConj_of (T : Γ.SpanningTree) {p : 𝔸.AlternatingPath a a}
    (hp : p.IsCyclicallyReduced) (hp0 : 0 < p.length) (v : Γ.V) (g : 𝔸.vertexGroup v) :
    ¬ IsConj (π₁Tree.of T.darts v g) (p.toPath.toπ₁Tree T.darts) := by
  rw [isConj_iff]
  rintro ⟨c, hc⟩
  let φ := (T.π₁Equivπ₁Tree a 𝔸).symm
  have hof : φ (π₁Tree.of T.darts v g) =
      π₁.vertexHom (Path.ofGraphPath 𝔸 (T.path a v)) g := by
    apply (T.π₁Equivπ₁Tree a 𝔸).injective
    rw [MulEquiv.apply_symm_apply, SerreGraph.SpanningTree.π₁Equivπ₁Tree_vertexHom]
    simp [Path.toπ₁Tree_ofGraphPath, π₁Tree.weight_path_edge_eq_one]
  obtain ⟨r₁, hr₁⟩ := π₁.mk_surjective (φ c)
  let r : 𝔸.Path ⟨a⟩ ⟨v⟩ := r₁.comp (Path.ofGraphPath 𝔸 (T.path a v))
  have hbase : π₁.mk p.toPath = π₁.vertexHom r g := by
    have h1 : π₁.mk p.toPath = φ c * φ (π₁Tree.of T.darts v g) * (φ c)⁻¹ := by
      apply (T.π₁Equivπ₁Tree a 𝔸).injective
      simp only [φ, map_mul, map_inv, MulEquiv.apply_symm_apply,
        SerreGraph.SpanningTree.π₁Equivπ₁Tree_mk]
      exact hc.symm
    rw [h1, ← hr₁, hof, ← π₁.vertexHom_comp_apply]
  let n : ℕ := 2 * (Path.edgePath r).length
  have hpow : (p.pow (n + 1)).toPath.Homotopic
      ((r.comp (Path.ofVertex (g ^ (n + 1)))).comp r.reverse) := by
    rw [← π₁.mk_eq_mk_iff, π₁_mk_toPath_pow, hbase, ← map_pow, π₁.vertexHom_apply]
  have hlen : (p.pow (n + 1)).length ≤
      (Path.edgePath ((r.comp (Path.ofVertex (g ^ (n + 1)))).comp r.reverse)).length :=
    (hp.isReduced_pow_succ n).length_le_length_edgePath_of_homotopic hpow
  rw [length_pow, Path.edgePath_comp, Path.edgePath_comp, Path.edgePath_ofVertex,
    Path.edgePath_reverse, Quiver.Path.length_comp, Quiver.Path.length_comp,
    Quiver.Path.length_nil, Quiver.Path.length_reverse, add_zero] at hlen
  have hbound : (n + 1) * p.length ≤ n := by omega
  have hcontra : n + 1 ≤ (n + 1) * p.length := Nat.le_mul_of_pos_right (n + 1) hp0
  omega

private theorem exists_cons_append_of_length_pos :
    ∀ {b : Γ.V} (p : 𝔸.AlternatingPath a b), 0 < p.length →
      ∃ (d : Γ.V) (g₀ : 𝔸.vertexGroup a) (e₁ : a ⟶ d) (rest : 𝔸.AlternatingPath d b),
        p = (cons (single g₀) e₁ 1).append rest
  | _, single _, h => by simp only [length_single] at h; exact absurd h (Nat.lt_irrefl 0)
  | _, cons (single g₀) e₁ g₁, _ => ⟨_, g₀, e₁, single g₁, by simp⟩
  | _, cons (cons q e' g') e₂ g₂, _ => by
    obtain ⟨d, g₀, e₁, rest, hq⟩ := exists_cons_append_of_length_pos (cons q e' g') (by simp)
    exact ⟨d, g₀, e₁, cons rest e₂ g₂, by rw [hq, append_cons]⟩

private theorem cancelsFirst_cons_cons_append :
    ∀ {d c b : Γ.V} (p₀ : 𝔸.AlternatingPath a c) (e₂ : c ⟶ a) (g₂ : 𝔸.vertexGroup a)
      (g₀ : 𝔸.vertexGroup a) (e₁ : a ⟶ d) (mid : 𝔸.AlternatingPath d b),
      (cons p₀ e₂ g₂).CancelsFirst ((cons (single g₀) e₁ 1).append mid) ↔
        e₂.1 = Γ.rev e₁.1 ∧ g₂ * g₀ ∈ (𝔸.αArrow e₁).range
  | _, _, _, p₀, e₂, g₂, g₀, e₁, single h => by
    simp only [append_single_right, setLast_cons, cancelsFirst_cons_single,
      cancels_cons_iff, last_cons]
  | _, _, _, p₀, e₂, g₂, g₀, e₁, cons mid' e' g' => by
    simp only [append_cons]
    have ih := cancelsFirst_cons_cons_append p₀ e₂ g₂ g₀ e₁ mid'
    cases mid' with
    | single h => simp [append_single_right, last_cons]
    | cons mid'' e'' g'' => simp only [append_cons] at ih ⊢; exact ih

private theorem cancelsFirst_cons_right_of_length_pos {c b d : Γ.V} (p : 𝔸.AlternatingPath c a)
    {q : 𝔸.AlternatingPath a b} (hq : 0 < q.length) (e : b ⟶ d) (g : 𝔸.vertexGroup d) :
    p.CancelsFirst (cons q e g) ↔ p.CancelsFirst q := by
  obtain ⟨_, _, _, _, rfl⟩ := length_ne_zero_iff_eq_cons.mp hq.ne'; rfl

private theorem exists_isCyclicallyReduced_conj_aux :
    ∀ (n : ℕ) {a : Γ.V} (p : 𝔸.AlternatingPath a a), p.IsReduced → p.length ≤ n →
      ∃ (b : Γ.V) (r : 𝔸.Path ⟨a⟩ ⟨b⟩) (q : 𝔸.AlternatingPath b b),
        q.IsCyclicallyReduced ∧ p.toPath.Homotopic ((r.comp q.toPath).comp r.reverse)
  | n, a, p, hred, hlen => by
    by_cases hcyc : p.IsCyclicallyReduced
    · refine ⟨a, .nil, p, hcyc, ?_⟩
      simp only [Quiver.Path.nil_comp, Quiver.Path.reverse, Quiver.Path.comp_nil]; exact .refl _
    · have hp_ge2 : 2 ≤ p.length := by
        cases p with
        | single g => exact absurd (isCyclicallyReduced_single g) hcyc
        | cons p₁ e₂ g₂ =>
          cases p₁ with
          | single g₀ => exact absurd (isCyclicallyReduced_cons_single g₀ e₂ g₂) hcyc
          | cons _ _ _ => simp
      rcases p with _ | ⟨p₁, e₂, g₂⟩
      · simp at hp_ge2
      have hp₁_pos : 0 < p₁.length := by simp only [length_cons] at hp_ge2; omega
      obtain ⟨d, g₀, e₁, mid, rfl⟩ := exists_cons_append_of_length_pos p₁ hp₁_pos
      have hmid_red : mid.IsReduced := by
        rw [isReduced_cons_iff, isReduced_append_iff] at hred; exact hred.1.2.1
      have hcan : (cons ((cons (single g₀) e₁ 1).append mid) e₂ g₂).CancelsFirst
          (cons ((cons (single g₀) e₁ 1).append mid) e₂ g₂) := by
        rw [isCyclicallyReduced_iff_not_cancelsFirst] at hcyc; push Not at hcyc; exact hcyc hred
      have hcan' := (cancelsFirst_cons_right_of_length_pos _ (by simp) e₂ g₂).mp hcan
      rw [cancelsFirst_cons_cons_append] at hcan'
      obtain ⟨hrev, c₀, hc₀⟩ := hcan'
      obtain rfl := Γ.src_eq_tgt_of_val_eq_rev hrev
      obtain rfl := Γ.eq_reverse_of_val_eq_rev hrev
      have hg₂ : g₂ = 𝔸.αArrow e₁ c₀ * g₀⁻¹ := eq_mul_inv_of_mul_eq hc₀.symm
      let mid' := mid.setLast (mid.last * 𝔸.ωArrow e₁ c₀)
      have hmid'_len : mid'.length ≤ n - 1 := by
        simp only [mid', length_setLast]
        simp only [length_cons, length_append, length_single] at hlen; omega
      obtain ⟨b, r₁, q, hqcyc, hmid'_hom⟩ := exists_isCyclicallyReduced_conj_aux (n - 1) mid'
        ((isReduced_setLast mid _).mpr hmid_red) hmid'_len
      let r₀ : 𝔸.Path ⟨a⟩ _ := (Path.ofVertex g₀).comp (Path.ofDart e₁)
      refine ⟨b, r₀.comp r₁, q, hqcyc, ?_⟩
      have hstep : Path.Homotopic
          (cons ((cons (single g₀) e₁ 1).append mid) (Quiver.reverse e₁) g₂).toPath
          ((r₀.comp mid'.toPath).comp r₀.reverse) := by
        have hp_hom : Path.Homotopic
            (cons ((cons (single g₀) e₁ 1).append mid) (Quiver.reverse e₁) g₂).toPath
            ((r₀.comp mid.toPath).comp
              ((Path.ofDart (Quiver.reverse e₁)).comp (Path.ofVertex g₂))) := by
          rw [toPath_cons]
          refine (((toPath_append_homotopic (cons (single g₀) e₁ 1) mid).cons _).cons _).trans ?_
          rw [toPath_cons, toPath_single]
          have h2 : Path.Homotopic
              (((Path.ofVertex g₀).cons (Letter.dart e₁)).cons
                (Letter.vertex (1 : 𝔸.vertexGroup _))) r₀ := by
            rw [show r₀ = (Path.ofVertex g₀).comp (Path.ofDart e₁) from rfl, Path.comp_ofDart]
            exact Path.Homotopic.one _
          refine (((h2.comp_right mid.toPath).cons _).cons _).trans ?_
          rw [← Path.comp_ofVertex _ g₂, ← Path.comp_ofDart _ (Quiver.reverse e₁),
            Quiver.Path.comp_assoc]
          exact .refl _
        refine hp_hom.trans ?_
        obtain ⟨c', hα', hω'⟩ := 𝔸.exists_αArrow_reverse_eq_and_ωArrow_reverse_eq e₁ c₀
        have hg₂_hom : Path.Homotopic (Path.ofVertex g₂)
            ((Path.ofVertex (𝔸.αArrow e₁ c₀)).comp (Path.ofVertex g₀⁻¹)) := by
          rw [hg₂, Path.comp_ofVertex, Path.ofVertex_eq_nil_cons, Path.ofVertex_eq_nil_cons]
          exact (Path.Homotopic.mul .nil (𝔸.αArrow e₁ c₀) g₀⁻¹).symm
        have htail : Path.Homotopic
            ((Path.ofDart (Quiver.reverse e₁)).comp (Path.ofVertex g₂))
            ((Path.ofVertex (𝔸.ωArrow e₁ c₀)).comp
              ((Path.ofDart (Quiver.reverse e₁)).comp (Path.ofVertex g₀⁻¹))) := by
          refine (hg₂_hom.comp_left _).trans ?_
          rw [← Quiver.Path.comp_assoc, ← Quiver.Path.comp_assoc]
          refine Path.Homotopic.comp_right ?_ (Path.ofVertex g₀⁻¹)
          rw [Path.comp_ofVertex, Path.comp_ofDart, Path.ofDart_eq_nil_cons,
            Path.ofVertex_eq_nil_cons, ← hω', ← hα']
          exact Path.Homotopic.dart_ωArrow (Quiver.Path.nil : 𝔸.Path _ _) (Quiver.reverse e₁) c'
        refine (htail.comp_left (r₀.comp mid.toPath)).trans ?_
        rw [Quiver.Path.comp_assoc r₀ mid.toPath,
          show r₀.reverse = (Path.ofDart (Quiver.reverse e₁)).comp (Path.ofVertex g₀⁻¹) by
            simp only [r₀, Quiver.Path.reverse_comp, Path.reverse_ofDart, Path.reverse_ofVertex],
          Quiver.Path.comp_assoc r₀ mid'.toPath]
        exact (toPath_setLast_mul_comp_homotopic mid (𝔸.ωArrow e₁ c₀)
          ((Path.ofDart (Quiver.reverse e₁)).comp (Path.ofVertex g₀⁻¹))).symm.comp_left r₀
      refine hstep.trans (((hmid'_hom.comp_left r₀).comp_right r₀.reverse).trans ?_)
      rw [Quiver.Path.reverse_comp r₀ r₁,
        show r₀.reverse = (Path.ofDart e₁).reverse.comp (Path.ofVertex g₀).reverse from
          Quiver.Path.reverse_comp _ _]
      simp only [Quiver.Path.comp_assoc]; exact .refl _
termination_by n => n

/-- Every closed alternating path `p : 𝔸.AlternatingPath a a` is homotopic to a conjugate of a
cyclically reduced closed alternating path `q : 𝔸.AlternatingPath b b` (possibly at a different
base vertex `b`). -/
theorem exists_isCyclicallyReduced_conj (p : 𝔸.AlternatingPath a a) :
    ∃ (b : Γ.V) (r : 𝔸.Path ⟨a⟩ ⟨b⟩) (q : 𝔸.AlternatingPath b b),
      q.IsCyclicallyReduced ∧ p.toPath.Homotopic ((r.comp q.toPath).comp r.reverse) := by
  let p₀ := (normalForm default p.toPath).toAlternatingPath
  have hp₀_hom : p.toPath.Homotopic p₀.toPath := by
    dsimp only [p₀]; rw [← NormalWord.toPath_def]
    exact (toPath_normalForm_homotopic default p.toPath).symm
  obtain ⟨b, r, q, hq, hhom⟩ :=
    exists_isCyclicallyReduced_conj_aux p₀.length p₀ (normalForm default p.toPath).isReduced le_rfl
  exact ⟨b, r, q, hq, hp₀_hom.trans hhom⟩

end CyclicReduction

end TauCeti.GraphOfGroups.AlternatingPath

namespace TauCeti.GraphOfGroups.π₁Tree

variable {Γ : SerreGraph.{u, v}} {𝔸 : GraphOfGroups.{u, v, w, x} Γ}

/-- Every element of `π₁(𝔸, T.darts)` is conjugate to the image of a cyclically reduced closed
alternating path `q : 𝔸.AlternatingPath b b`. -/
theorem exists_isCyclicallyReduced_conj (T : Γ.SpanningTree) (x : π₁Tree 𝔸 T.darts) :
    ∃ (b : Γ.V) (q : 𝔸.AlternatingPath b b) (c : π₁Tree 𝔸 T.darts),
      q.IsCyclicallyReduced ∧ x = c * q.toPath.toπ₁Tree T.darts * c⁻¹ := by
  obtain ⟨a⟩ := ((SerreGraph.connected_iff _).mp T.isTree.connected).1
  let w := normalWordEquiv T default a x
  have hwx : w.toPath.toπ₁Tree T.darts = x := by
    rw [← normalWordEquiv_symm_apply T default a w]
    exact (normalWordEquiv T default a).symm_apply_apply x
  obtain ⟨b, r, q, hq, hhom⟩ := w.toAlternatingPath.exists_isCyclicallyReduced_conj
  refine ⟨b, q, r.toπ₁Tree T.darts, hq, ?_⟩
  have htree := Path.Homotopic.toπ₁Tree_eq T.darts hhom
  rw [← NormalWord.toPath_def, hwx, Path.toπ₁Tree_comp, Path.toπ₁Tree_comp,
    Path.toπ₁Tree_reverse] at htree
  exact htree

/-- Non-vacuity witness for spanning-tree normal words and cyclic reduction: on the loop graph
of groups over `Multiplicative ℤ` with trivial edge group, the vertex group injects into `π₁Tree`
and a length-1 closed alternating path yields an infinite-order cyclically reduced element outside
all conjugates of the vertex group. -/
theorem exists_nontrivial_normalWord_witness :
    ∃ (𝔸 : GraphOfGroups.{0, 0, 0, 0} (SerreGraph.rose Unit))
      (T : (SerreGraph.rose Unit).SpanningTree) (a : (SerreGraph.rose Unit).V)
      (p : 𝔸.AlternatingPath a a),
      Function.Injective (of (𝔸 := 𝔸) T.darts a) ∧
        0 < p.length ∧ p.IsCyclicallyReduced ∧
        p.toPath.toπ₁Tree T.darts ∉ (of (𝔸 := 𝔸) T.darts a).range ∧
        ¬ IsOfFinOrder (p.toPath.toπ₁Tree T.darts) ∧
        ∀ g : 𝔸.vertexGroup a, ¬ IsConj (of (𝔸 := 𝔸) T.darts a g) (p.toPath.toπ₁Tree T.darts) := by
  let f : PUnit →* Multiplicative ℤ := 1
  let hf : Function.Injective f := Function.injective_of_subsingleton _
  let 𝔸 := GraphOfGroups.loop f f hf hf
  let T : (SerreGraph.rose Unit).SpanningTree := SerreGraph.roseTree Unit
  let a : (SerreGraph.rose Unit).V := PUnit.unit
  let e : a ⟶ a := ⟨((), false), rfl, rfl⟩
  let g₁ : 𝔸.vertexGroup a := Multiplicative.ofAdd (1 : ℤ)
  let g₂ : 𝔸.vertexGroup a := Multiplicative.ofAdd (2 : ℤ)
  let p : 𝔸.AlternatingPath a a :=
    AlternatingPath.cons (AlternatingPath.single g₁) e g₂
  have hcyc : p.IsCyclicallyReduced :=
    AlternatingPath.isCyclicallyReduced_cons_single _ _ _
  have hpos : 0 < p.length := by dsimp only [p]; simp
  exact ⟨𝔸, T, a, p, of_injective T subset_rfl a, hpos, hcyc,
    hcyc.1.toπ₁Tree_notMem_range_of T hpos,
    hcyc.not_isOfFinOrder_toπ₁Tree T hpos,
    fun g ↦ hcyc.not_isConj_of T hpos a g⟩

end TauCeti.GraphOfGroups.π₁Tree

