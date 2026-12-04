module

public import PaperLib.Topology.MetricSpace.GromovHyperbolic
public import TauCeti.Combinatorics.Graph.Serre.Reduction
public import TauCeti.GroupTheory.GTree.Basic
public import TauCeti.Topology.MetricSpace.Length

/-!
# Graphs of Actions on Metric Trees

A *graph of actions* $\Lambda$ of a group $G$ on $\mathbb{R}$-trees consists of:

1. a simplicial $G$-tree $S$ without inversions (the *skeleton*),
2. a metric tree ($\mathbb{R}$-tree, i.e., a geodesic metric space that is Gromov $0$-hyperbolic)
   $Y_v$ for each vertex $v$ of $S$ (the *vertex trees*),
3. an attaching point $p_e \in Y_{\mathrm{tgt}(e)}$ for each oriented dart $e$ of $S$, and
4. a $G$-action by fiberwise isometries on the disjoint union $\bigsqcup_v Y_v$ covering the
   action on $S$ and preserving attaching points ($p_{g e} = g \cdot p_e$).

For any two points $p = (u, x)$ and $q = (v, y)$ in the disjoint union $\bigsqcup_w Y_w$, the
unique reduced path in the skeleton $S$ from $u$ to $v$ induces the canonical tree pseudometric
$d_\Lambda(p, q)$ summing the distances between successive attaching points along the path. An
isometric action of $G$ on an $\mathbb{R}$-tree $T$ *decomposes as the graph of actions* $\Lambda$
when there is a surjective $G$-equivariant realization $\iota : \bigsqcup_w Y_w \to T$ pulling back
the metric on $T$ to $d_\Lambda$.

## Main declarations

- `Group.GraphOfActions`: a graph of actions of a group $G$ on $\mathbb{R}$-trees.
- `Group.GraphOfActions.totalSpace`, `Group.GraphOfActions.instMulActionTotalSpace`: the disjoint
  union $\bigsqcup_v Y_v$ with its canonical equivariant $G$-action.
- `Group.GraphOfActions.vertexFiberEquiv`, `Group.GraphOfActions.VertexAction`: the isometric
  vertex action of the stabilizer $G_v$ on the vertex tree $Y_v$.
- `Group.GraphOfActions.attachSrc`, `Group.GraphOfActions.uniquePath`,
  `Group.GraphOfActions.pathDist`, `Group.GraphOfActions.treeDist`: unique reduced skeleton paths
  and the canonical graph-of-actions pseudometric $d_\Lambda$.
- `Group.DecomposesAsGraphOfActions`: predicate that a $G$-action on an $\mathbb{R}$-tree $T$
  decomposes as a graph of actions $\Lambda$.
- `Group.GraphOfActions.ofSingleTree`, `Group.GraphOfActions.trivialPoint`: canonical one-vertex
  graphs of actions and positive/negative decomposition witnesses.

## Axioms

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

universe u v w t s

open TauCeti

namespace Group

/-- A graph of actions of a group $G$ on $\mathbb{R}$-trees: a simplicial $G$-tree skeleton $S$,
a geodesic Gromov $0$-hyperbolic metric space $Y_v$ over each vertex $v \in S.V$, an attaching
point $p_e \in Y_{\mathrm{tgt}(e)}$ for each dart $e \in S.E$, and a $G$-action by fiberwise
isometries covering the action on $S$ and preserving attaching points. -/
structure GraphOfActions (G : Type w) [Group G] where
  /-- The underlying simplicial $G$-tree skeleton $S$. -/
  skeleton : TauCeti.GTree.{u, v} G
  /-- The vertex tree $Y_v$ attached to each vertex $v$ of the skeleton. -/
  vertexTree : skeleton.V → Type t
  /-- Metric space structure on each vertex tree. -/
  [metricSpace : ∀ v, MetricSpace (vertexTree v)]
  /-- Each vertex tree is a geodesic metric space. -/
  [isGeodesicSpace : ∀ v, TauCeti.IsGeodesicSpace (vertexTree v)]
  /-- Each vertex tree is Gromov $0$-hyperbolic (hence an $\mathbb{R}$-tree). -/
  isZeroHyperbolic : ∀ v, Metric.IsGromovHyperbolicWith 0 (vertexTree v)
  /-- The attaching point $p_e \in Y_{\mathrm{tgt}(e)}$ for each oriented dart $e$ of $S$. -/
  attachPoint : ∀ e : skeleton.E, vertexTree (skeleton.tgt e)
  /-- Fiberwise isometries implementing the $G$-action $Y_v \simeq_i Y_{g \cdot v}$. -/
  fiberEquiv : ∀ (g : G) (v : skeleton.V), vertexTree v ≃ᵢ vertexTree (g • v)
  /-- The identity element acts trivially on the disjoint union of vertex trees. -/
  fiberEquiv_one : ∀ (v : skeleton.V) (x : vertexTree v),
    (⟨(1 : G) • v, fiberEquiv 1 v x⟩ : Σ w, vertexTree w) = ⟨v, x⟩
  /-- Multiplicativity of the fiberwise action on the disjoint union of vertex trees. -/
  fiberEquiv_mul : ∀ (g h : G) (v : skeleton.V) (x : vertexTree v),
    (⟨(g * h) • v, fiberEquiv (g * h) v x⟩ : Σ w, vertexTree w) =
      ⟨g • (h • v), fiberEquiv g (h • v) (fiberEquiv h v x)⟩
  /-- Equivariance of attaching points: $p_{g e} = g \cdot p_e$. -/
  attachPoint_smul : ∀ (g : G) (e : skeleton.E),
    (⟨skeleton.tgt (g • e), attachPoint (g • e)⟩ : Σ w, vertexTree w) =
      ⟨g • skeleton.tgt e, fiberEquiv g (skeleton.tgt e) (attachPoint e)⟩

namespace GraphOfActions

attribute [instance] metricSpace isGeodesicSpace

section Basic

variable {G : Type w} [Group G] (Λ : GraphOfActions.{u, v, w, t} G)

/-- The disjoint union $\bigsqcup_{v \in S.V} Y_v$ of all vertex trees of $\Lambda$. -/
abbrev totalSpace : Type (max u t) :=
  Σ v : Λ.skeleton.V, Λ.vertexTree v

/-- The canonical $G$-action on the disjoint union $\bigsqcup_{v \in S.V} Y_v$ of vertex trees. -/
instance instMulActionTotalSpace : MulAction G Λ.totalSpace where
  smul g p := ⟨g • p.1, Λ.fiberEquiv g p.1 p.2⟩
  one_smul p := Λ.fiberEquiv_one p.1 p.2
  mul_smul g h p := Λ.fiberEquiv_mul g h p.1 p.2

/-- Explicit formula for the $G$-action on `Λ.totalSpace`. -/
@[simp]
theorem smul_totalSpace (g : G) (v : Λ.skeleton.V) (x : Λ.vertexTree v) :
    g • (⟨v, x⟩ : Λ.totalSpace) = ⟨g • v, Λ.fiberEquiv g v x⟩ := by rfl

/-- The projection `Λ.totalSpace → Λ.skeleton.V` is $G$-equivariant. -/
@[simp]
theorem smul_totalSpace_fst (g : G) (p : Λ.totalSpace) :
    (g • p).1 = g • p.1 := by rfl

/-- The attaching point of $g \cdot e$ equals the $g$-translate of the attaching point of $e$ in
the total space. -/
@[simp]
theorem attachPoint_totalSpace_smul (g : G) (e : Λ.skeleton.E) :
    (⟨Λ.skeleton.tgt (g • e), Λ.attachPoint (g • e)⟩ : Λ.totalSpace) =
      g • (⟨Λ.skeleton.tgt e, Λ.attachPoint e⟩ : Λ.totalSpace) :=
  Λ.attachPoint_smul g e

/-- The source attaching point $p_{\bar e} \in Y_{\mathrm{src}(e)}$ associated to a dart $e$,
obtained by transporting $p_{\bar e} \in Y_{\mathrm{tgt}(\bar e)}$ along
$\mathrm{tgt}(\bar e) = \mathrm{src}(e)$. -/
def attachSrc (e : Λ.skeleton.E) : Λ.vertexTree (Λ.skeleton.src e) :=
  cast (congrArg Λ.vertexTree (Λ.skeleton.tgt_rev e)) (Λ.attachPoint (Λ.skeleton.rev e))

/-- Definitional unfolding of `Group.GraphOfActions.attachSrc`. -/
theorem attachSrc_def (e : Λ.skeleton.E) :
    Λ.attachSrc e =
      cast (congrArg Λ.vertexTree (Λ.skeleton.tgt_rev e))
        (Λ.attachPoint (Λ.skeleton.rev e)) := by rfl

/-- In the total space, `⟨src e, attachSrc e⟩` coincides with `⟨tgt (rev e), attachPoint (rev e)⟩`.
-/
theorem sigma_attachSrc (e : Λ.skeleton.E) :
    (⟨Λ.skeleton.src e, Λ.attachSrc e⟩ : Λ.totalSpace) =
      ⟨Λ.skeleton.tgt (Λ.skeleton.rev e), Λ.attachPoint (Λ.skeleton.rev e)⟩ := by
  rw [attachSrc_def]
  have aux : ∀ {v w : Λ.skeleton.V} (h : v = w) (y : Λ.vertexTree v),
      (⟨w, cast (congrArg Λ.vertexTree h) y⟩ : Λ.totalSpace) = ⟨v, y⟩ := by
    rintro v _ rfl y; rfl
  exact aux (Λ.skeleton.tgt_rev e) (Λ.attachPoint (Λ.skeleton.rev e))

/-- Equivariance of source attaching points in `Λ.totalSpace`. -/
@[simp]
theorem attachSrc_totalSpace_smul (g : G) (e : Λ.skeleton.E) :
    (⟨Λ.skeleton.src (g • e), Λ.attachSrc (g • e)⟩ : Λ.totalSpace) =
      g • (⟨Λ.skeleton.src e, Λ.attachSrc e⟩ : Λ.totalSpace) := by
  rw [Λ.sigma_attachSrc, Λ.sigma_attachSrc, ← Λ.attachPoint_totalSpace_smul g (Λ.skeleton.rev e),
    Λ.skeleton.rev_smul]

/-! ### Vertex actions -/

private def castFiberEquiv {v w : Λ.skeleton.V} (h : v = w) :
    Λ.vertexTree v ≃ᵢ Λ.vertexTree w := by
  subst h
  exact IsometryEquiv.refl _

private theorem sigma_castFiberEquiv {v w : Λ.skeleton.V} (h : v = w) (x : Λ.vertexTree v) :
    (⟨w, castFiberEquiv Λ h x⟩ : Λ.totalSpace) = ⟨v, x⟩ := by
  subst h
  rfl

/-- The isometry of the vertex tree $Y_v$ induced by an element of the vertex stabilizer $G_v$. -/
def vertexFiberEquiv (v : Λ.skeleton.V) (g : MulAction.stabilizer G v) :
    Λ.vertexTree v ≃ᵢ Λ.vertexTree v :=
  (Λ.fiberEquiv g.1 v).trans (castFiberEquiv Λ g.2)

/-- Evaluation of `Group.GraphOfActions.vertexFiberEquiv` via `fiberEquiv` and `cast`. -/
theorem vertexFiberEquiv_apply (v : Λ.skeleton.V) (g : MulAction.stabilizer G v)
    (x : Λ.vertexTree v) :
    Λ.vertexFiberEquiv v g x =
      cast (congrArg Λ.vertexTree g.2) (Λ.fiberEquiv g.1 v x) := by
  have aux : ∀ {w : Λ.skeleton.V} (h : w = v) (y : Λ.vertexTree w),
      castFiberEquiv Λ h y = cast (congrArg Λ.vertexTree h) y := by
    rintro _ rfl y; rfl
  exact aux g.2 (Λ.fiberEquiv g.1 v x)

/-- Definitional unfolding of the underlying function of `Group.GraphOfActions.vertexFiberEquiv`. -/
theorem vertexFiberEquiv_def (v : Λ.skeleton.V) (g : MulAction.stabilizer G v) :
    (Λ.vertexFiberEquiv v g : Λ.vertexTree v → Λ.vertexTree v) =
      fun x ↦ cast (congrArg Λ.vertexTree g.2) (Λ.fiberEquiv g.1 v x) :=
  funext (Λ.vertexFiberEquiv_apply v g)

/-- Embedding `Λ.vertexFiberEquiv v g x` into `Λ.totalSpace` agrees with the total $G$-action. -/
theorem sigma_vertexFiberEquiv (v : Λ.skeleton.V) (g : MulAction.stabilizer G v)
    (x : Λ.vertexTree v) :
    (⟨v, Λ.vertexFiberEquiv v g x⟩ : Λ.totalSpace) = g.1 • (⟨v, x⟩ : Λ.totalSpace) :=
  sigma_castFiberEquiv Λ g.2 (Λ.fiberEquiv g.1 v x)

/-- The vertex action of the vertex stabilizer $G_v$ on the vertex tree $Y_v$. -/
@[instance_reducible]
def VertexAction (v : Λ.skeleton.V) : MulAction (MulAction.stabilizer G v) (Λ.vertexTree v) where
  smul g x := Λ.vertexFiberEquiv v g x
  one_smul x := by
    have h : (⟨v, Λ.vertexFiberEquiv v 1 x⟩ : Λ.totalSpace) = ⟨v, x⟩ := by
      rw [Λ.sigma_vertexFiberEquiv, Subgroup.coe_one, one_smul]
    exact eq_of_heq (Sigma.mk.inj h).2
  mul_smul g h x := by
    have hEq : (⟨v, Λ.vertexFiberEquiv v (g * h) x⟩ : Λ.totalSpace) =
        ⟨v, Λ.vertexFiberEquiv v g (Λ.vertexFiberEquiv v h x)⟩ := by
      rw [Λ.sigma_vertexFiberEquiv, Λ.sigma_vertexFiberEquiv, Λ.sigma_vertexFiberEquiv,
        Subgroup.coe_mul, mul_smul]
    exact eq_of_heq (Sigma.mk.inj hEq).2

/-- Evaluation of the vertex action on $Y_v$ via `vertexFiberEquiv`. -/
@[simp]
theorem vertexAction_smul (v : Λ.skeleton.V) (g : MulAction.stabilizer G v) (x : Λ.vertexTree v) :
    @HSMul.hSMul (MulAction.stabilizer G v) (Λ.vertexTree v) (Λ.vertexTree v)
      (@instHSMul _ _ (Λ.VertexAction v).toSMul) g x = Λ.vertexFiberEquiv v g x := by rfl

/-- The vertex action of $G_v$ on $Y_v$ preserves distances. -/
@[simp]
theorem dist_vertexFiberEquiv (v : Λ.skeleton.V) (g : MulAction.stabilizer G v)
    (x y : Λ.vertexTree v) :
    dist (Λ.vertexFiberEquiv v g x) (Λ.vertexFiberEquiv v g y) = dist x y :=
  (Λ.vertexFiberEquiv v g).dist_eq x y

/-! ### Reduced skeleton paths and canonical graph-of-actions pseudometric -/

/-- The unique reduced path in the skeleton tree `Λ.skeleton` from `u` to `v`. -/
noncomputable def uniquePath (u v : Λ.skeleton.V) : Λ.skeleton.Path u v :=
  SerreGraph.Path.reduce Λ.skeleton.toSerreGraph (Λ.skeleton.nonempty_path u v).some

/-- Definitional unfolding of `Group.GraphOfActions.uniquePath`. -/
theorem uniquePath_def (u v : Λ.skeleton.V) :
    Λ.uniquePath u v =
      SerreGraph.Path.reduce Λ.skeleton.toSerreGraph (Λ.skeleton.nonempty_path u v).some := by rfl

/-- `Λ.uniquePath u v` is a reduced path in the skeleton. -/
theorem isReduced_uniquePath (u v : Λ.skeleton.V) :
    SerreGraph.Path.IsReduced Λ.skeleton.toSerreGraph (Λ.uniquePath u v) :=
  SerreGraph.Path.isReduced_reduce _ _

/-- Any reduced path from `u` to `v` in `Λ.skeleton` equals `Λ.uniquePath u v`. -/
theorem eq_uniquePath_of_isReduced {u v : Λ.skeleton.V} (p : Λ.skeleton.Path u v)
    (hp : SerreGraph.Path.IsReduced Λ.skeleton.toSerreGraph p) :
    p = Λ.uniquePath u v :=
  (SerreGraph.IsTree.isAcyclic _ Λ.skeleton.isTree).eq_of_isReduced hp (Λ.isReduced_uniquePath u v)

/-- The unique reduced path from a vertex to itself is the empty path. -/
@[simp]
theorem uniquePath_self (v : Λ.skeleton.V) :
    Λ.uniquePath v v = Quiver.Path.nil :=
  (Λ.eq_uniquePath_of_isReduced Quiver.Path.nil (SerreGraph.Path.isReduced_nil _ v)).symm

/-- The unique reduced path across a dart `e` is the single-dart path `e`. -/
theorem uniquePath_dart (e : Λ.skeleton.E) :
    Λ.uniquePath (Λ.skeleton.src e) (Λ.skeleton.tgt e) =
      Quiver.Hom.toPath (⟨e, rfl, rfl⟩ : Quiver.Hom (Λ.skeleton.src e) (Λ.skeleton.tgt e)) :=
  (Λ.eq_uniquePath_of_isReduced _ (SerreGraph.Path.isReduced_toPath _ _)).symm

/-- Distance along a skeleton path `p : Λ.skeleton.Path u v` between `x : Y_u` and `y : Y_v`,
summing the vertex-tree distances between successive attaching points. -/
def pathDist : ∀ {u v : Λ.skeleton.V}, Λ.skeleton.Path u v →
    Λ.vertexTree u → Λ.vertexTree v → ℝ
  | _, _, .nil, x, y => dist x y
  | _, _, .cons p e, x, y =>
      pathDist p x (cast (congrArg Λ.vertexTree e.2.1) (Λ.attachSrc e.1)) +
        dist (cast (congrArg Λ.vertexTree e.2.2) (Λ.attachPoint e.1)) y

/-- Evaluation of `pathDist` on the empty path. -/
@[simp]
theorem pathDist_nil {v : Λ.skeleton.V} (x y : Λ.vertexTree v) :
    Λ.pathDist (Quiver.Path.nil : Λ.skeleton.Path v v) x y = dist x y := by
  simp only [pathDist]

/-- Evaluation of `pathDist` on a path extended by a dart. -/
@[simp]
theorem pathDist_cons {u w v : Λ.skeleton.V} (p : Λ.skeleton.Path u w) (e : Quiver.Hom w v)
    (x : Λ.vertexTree u) (y : Λ.vertexTree v) :
    Λ.pathDist (p.cons e) x y =
      Λ.pathDist p x (cast (congrArg Λ.vertexTree e.2.1) (Λ.attachSrc e.1)) +
        dist (cast (congrArg Λ.vertexTree e.2.2) (Λ.attachPoint e.1)) y := by
  simp only [pathDist]

/-- `pathDist` is always nonnegative. -/
theorem pathDist_nonneg {u v : Λ.skeleton.V} (p : Λ.skeleton.Path u v)
    (x : Λ.vertexTree u) (y : Λ.vertexTree v) :
    0 ≤ Λ.pathDist p x y := by
  induction p with
  | nil =>
      rw [pathDist_nil]
      exact dist_nonneg
  | cons p e ih =>
      rw [pathDist_cons]
      exact add_nonneg (ih _) dist_nonneg

private def mapHomSmul (g : G) {u v : Λ.skeleton.V} (e : Quiver.Hom u v) :
    Quiver.Hom (g • u) (g • v) :=
  ⟨g • e.1, by rw [Λ.skeleton.src_smul, e.2.1], by rw [Λ.skeleton.tgt_smul, e.2.2]⟩

private def mapPathSmul (g : G) : ∀ {u v : Λ.skeleton.V},
    Λ.skeleton.Path u v → Λ.skeleton.Path (g • u) (g • v)
  | _, _, .nil => .nil
  | _, _, .cons p e => (mapPathSmul g p).cons (mapHomSmul Λ g e)

private theorem isReduced_mapPathSmul (g : G) {u v : Λ.skeleton.V} (p : Λ.skeleton.Path u v)
    (hp : SerreGraph.Path.IsReduced Λ.skeleton.toSerreGraph p) :
    SerreGraph.Path.IsReduced Λ.skeleton.toSerreGraph (mapPathSmul Λ g p) := by
  induction p with
  | nil =>
      simp only [mapPathSmul]
      exact SerreGraph.Path.isReduced_nil _ _
  | @cons w₁ w₂ q e ih =>
      cases q with
      | nil =>
          simp only [mapPathSmul]
          exact SerreGraph.Path.isReduced_toPath Λ.skeleton.toSerreGraph (mapHomSmul Λ g e)
      | @cons w₀ w₁' q' f =>
          rw [SerreGraph.Path.isReduced_cons_cons] at hp
          simp only [mapPathSmul]
          rw [SerreGraph.Path.isReduced_cons_cons]
          refine ⟨by simpa only [mapPathSmul] using ih hp.1, ?_⟩
          intro hrev
          have hrev' : g • e.1 = g • Λ.skeleton.rev f.1 := by
            simpa [mapHomSmul, Λ.skeleton.rev_smul] using hrev
          exact hp.2 (MulAction.injective g hrev')

private theorem pathDist_mapPathSmul (g : G) {u v : Λ.skeleton.V} (p : Λ.skeleton.Path u v)
    (x : Λ.vertexTree u) (y : Λ.vertexTree v) :
    Λ.pathDist (mapPathSmul Λ g p) (Λ.fiberEquiv g u x) (Λ.fiberEquiv g v y) =
      Λ.pathDist p x y := by
  have sigma_cast : ∀ {a b : Λ.skeleton.V} (h : a = b) (z : Λ.vertexTree a),
      (⟨b, cast (congrArg Λ.vertexTree h) z⟩ : Λ.totalSpace) = ⟨a, z⟩ := by
    rintro a _ rfl z; rfl
  induction p with
  | nil =>
      simp only [mapPathSmul, pathDist_nil]
      exact (Λ.fiberEquiv g u).dist_eq x y
  | @cons w v' p e ih =>
      simp only [mapPathSmul, pathDist_cons]
      have hsrc_cast :
          (⟨g • w, cast (congrArg Λ.vertexTree (mapHomSmul Λ g e).2.1)
              (Λ.attachSrc (mapHomSmul Λ g e).1)⟩ : Λ.totalSpace) =
          ⟨g • w, Λ.fiberEquiv g w (cast (congrArg Λ.vertexTree e.2.1) (Λ.attachSrc e.1))⟩ := by
        calc _ = ⟨Λ.skeleton.src (g • e.1), Λ.attachSrc (g • e.1)⟩ :=
                sigma_cast (mapHomSmul Λ g e).2.1 (Λ.attachSrc (g • e.1))
          _ = g • (⟨Λ.skeleton.src e.1, Λ.attachSrc e.1⟩ : Λ.totalSpace) :=
                Λ.attachSrc_totalSpace_smul g e.1
          _ = g • (⟨w, cast (congrArg Λ.vertexTree e.2.1) (Λ.attachSrc e.1)⟩ : Λ.totalSpace) := by
                rw [sigma_cast e.2.1]
          _ = _ := rfl
      have htgt_cast :
          (⟨g • v', cast (congrArg Λ.vertexTree (mapHomSmul Λ g e).2.2)
              (Λ.attachPoint (mapHomSmul Λ g e).1)⟩ : Λ.totalSpace) =
          ⟨g • v', Λ.fiberEquiv g v' (cast (congrArg Λ.vertexTree e.2.2) (Λ.attachPoint e.1))⟩ := by
        calc _ = ⟨Λ.skeleton.tgt (g • e.1), Λ.attachPoint (g • e.1)⟩ :=
                sigma_cast (mapHomSmul Λ g e).2.2 (Λ.attachPoint (g • e.1))
          _ = g • (⟨Λ.skeleton.tgt e.1, Λ.attachPoint e.1⟩ : Λ.totalSpace) :=
                Λ.attachPoint_totalSpace_smul g e.1
          _ = g • (⟨v', cast (congrArg Λ.vertexTree e.2.2) (Λ.attachPoint e.1)⟩ :
                Λ.totalSpace) := by rw [sigma_cast e.2.2]
          _ = _ := rfl
      have hsrc_eq : cast (congrArg Λ.vertexTree (mapHomSmul Λ g e).2.1)
            (Λ.attachSrc (mapHomSmul Λ g e).1) =
          Λ.fiberEquiv g w (cast (congrArg Λ.vertexTree e.2.1) (Λ.attachSrc e.1)) :=
        eq_of_heq (Sigma.mk.inj hsrc_cast).2
      have htgt_eq : cast (congrArg Λ.vertexTree (mapHomSmul Λ g e).2.2)
            (Λ.attachPoint (mapHomSmul Λ g e).1) =
          Λ.fiberEquiv g v' (cast (congrArg Λ.vertexTree e.2.2) (Λ.attachPoint e.1)) :=
        eq_of_heq (Sigma.mk.inj htgt_cast).2
      rw [hsrc_eq, htgt_eq, ih, (Λ.fiberEquiv g v').dist_eq]

/-- The canonical graph-of-actions pseudometric $d_\Lambda(p, q)$ on `Λ.totalSpace`, evaluated
along the unique reduced path in the skeleton `Λ.skeleton`. -/
noncomputable def treeDist (p q : Λ.totalSpace) : ℝ :=
  Λ.pathDist (Λ.uniquePath p.1 q.1) p.2 q.2

/-- Definitional unfolding of `Group.GraphOfActions.treeDist`. -/
theorem treeDist_def (p q : Λ.totalSpace) :
    Λ.treeDist p q = Λ.pathDist (Λ.uniquePath p.1 q.1) p.2 q.2 := by rfl

/-- On points in the same vertex tree $Y_v$, `treeDist` agrees with the metric on $Y_v$. -/
@[simp]
theorem treeDist_same_vertex (v : Λ.skeleton.V) (x y : Λ.vertexTree v) :
    Λ.treeDist ⟨v, x⟩ ⟨v, y⟩ = dist x y := by
  rw [treeDist_def, uniquePath_self, pathDist_nil]

/-- `treeDist` is always nonnegative. -/
theorem treeDist_nonneg (p q : Λ.totalSpace) : 0 ≤ Λ.treeDist p q :=
  Λ.pathDist_nonneg _ _ _

/-- The source and target attaching points of any dart have `treeDist` equal to $0$. -/
@[simp]
theorem treeDist_attach (e : Λ.skeleton.E) :
    Λ.treeDist ⟨Λ.skeleton.src e, Λ.attachSrc e⟩ ⟨Λ.skeleton.tgt e, Λ.attachPoint e⟩ = 0 := by
  rw [treeDist_def, uniquePath_dart]
  change Λ.pathDist (Quiver.Path.nil.cons ⟨e, rfl, rfl⟩) (Λ.attachSrc e) (Λ.attachPoint e) = 0
  simp [pathDist_cons]

/-- The canonical pseudometric `Λ.treeDist` is $G$-invariant. -/
@[simp]
theorem treeDist_smul (g : G) (p q : Λ.totalSpace) :
    Λ.treeDist (g • p) (g • q) = Λ.treeDist p q := by
  rcases p with ⟨u, x⟩
  rcases q with ⟨v, y⟩
  rw [treeDist_def, treeDist_def, smul_totalSpace, smul_totalSpace]
  have hpath : mapPathSmul Λ g (Λ.uniquePath u v) = Λ.uniquePath (g • u) (g • v) :=
    Λ.eq_uniquePath_of_isReduced _ (isReduced_mapPathSmul Λ g _ (Λ.isReduced_uniquePath u v))
  rw [← hpath]
  exact pathDist_mapPathSmul Λ g (Λ.uniquePath u v) x y

end Basic

end GraphOfActions

/-! ### Decomposition of an $\mathbb{R}$-tree action as a graph of actions -/

section Decomposition

/-- An action of a group $G$ on a metric space $T$ *decomposes as a graph of actions*
$\Lambda$ if $T$ is Gromov $0$-hyperbolic (an $\mathbb{R}$-tree) and there is a surjective
$G$-equivariant realization map $\iota : \bigsqcup_v Y_v \to T$ pulling back the metric on $T$ to
the canonical graph-of-actions pseudometric `Λ.treeDist`. -/
def DecomposesAsGraphOfActions (G : Type w) [Group G] (T : Type s) [MetricSpace T]
    [MulAction G T] (Λ : GraphOfActions.{u, v, w, t} G) : Prop :=
  Metric.IsGromovHyperbolicWith 0 T ∧
    ∃ ι : Λ.totalSpace → T,
      Function.Surjective ι ∧
      (∀ (g : G) (p : Λ.totalSpace), ι (g • p) = g • ι p) ∧
      ∀ p q : Λ.totalSpace, dist (ι p) (ι q) = Λ.treeDist p q

/-- Definitional unfolding of `Group.DecomposesAsGraphOfActions`. -/
theorem decomposesAsGraphOfActions_def (G : Type w) [Group G] (T : Type s) [MetricSpace T]
    [MulAction G T] (Λ : GraphOfActions.{u, v, w, t} G) :
    DecomposesAsGraphOfActions G T Λ =
      (Metric.IsGromovHyperbolicWith 0 T ∧
        ∃ ι : Λ.totalSpace → T,
          Function.Surjective ι ∧
          (∀ (g : G) (p : Λ.totalSpace), ι (g • p) = g • ι p) ∧
          ∀ p q : Λ.totalSpace, dist (ι p) (ι q) = Λ.treeDist p q) := by rfl

/-- Characterization of `Group.DecomposesAsGraphOfActions`. -/
@[simp]
theorem decomposesAsGraphOfActions_iff {G : Type w} [Group G] {T : Type s} [MetricSpace T]
    [MulAction G T] {Λ : GraphOfActions.{u, v, w, t} G} :
    DecomposesAsGraphOfActions G T Λ ↔
      Metric.IsGromovHyperbolicWith 0 T ∧
        ∃ ι : Λ.totalSpace → T,
          Function.Surjective ι ∧
          (∀ (g : G) (p : Λ.totalSpace), ι (g • p) = g • ι p) ∧
          ∀ p q : Λ.totalSpace, dist (ι p) (ι q) = Λ.treeDist p q := Iff.rfl

/-- If $T$ decomposes as a graph of actions $\Lambda$, then $G$ acts on $T$ by isometries. -/
theorem DecomposesAsGraphOfActions.dist_smul {G : Type w} [Group G] {T : Type s} [MetricSpace T]
    [MulAction G T] {Λ : GraphOfActions.{u, v, w, t} G}
    (h : DecomposesAsGraphOfActions G T Λ) (g : G) (x y : T) :
    dist (g • x) (g • y) = dist x y := by
  obtain ⟨_, ι, hsurj, hequiv, hdist⟩ := h
  obtain ⟨p, rfl⟩ := hsurj x
  obtain ⟨q, rfl⟩ := hsurj y
  rw [← hequiv, ← hequiv, hdist, hdist, Λ.treeDist_smul]

/-- Any realization witnessing `DecomposesAsGraphOfActions` identifies the source and target
attaching points of every skeleton dart. -/
theorem DecomposesAsGraphOfActions.eq_attachPoint {G : Type w} [Group G] {T : Type s}
    [MetricSpace T] {Λ : GraphOfActions.{u, v, w, t} G}
    {ι : Λ.totalSpace → T} (hdist : ∀ p q : Λ.totalSpace, dist (ι p) (ι q) = Λ.treeDist p q)
    (e : Λ.skeleton.E) :
    ι ⟨Λ.skeleton.src e, Λ.attachSrc e⟩ = ι ⟨Λ.skeleton.tgt e, Λ.attachPoint e⟩ := by
  apply dist_eq_zero.mp
  rw [hdist, Λ.treeDist_attach]

end Decomposition

/-! ### Canonical constructions and witnesses -/

section Witnesses

/-- One-vertex graph of actions whose skeleton is `TauCeti.GTree.point G` and whose unique vertex
tree is a single $\mathbb{R}$-tree $Y$ equipped with a homomorphism into `Y ≃ᵢ Y`. -/
@[expose]
def GraphOfActions.ofSingleTree (G : Type w) [Group G] (Y : Type t) [MetricSpace Y]
    [TauCeti.IsGeodesicSpace Y] (hY : Metric.IsGromovHyperbolicWith 0 Y) (ρ : G →* (Y ≃ᵢ Y)) :
    GraphOfActions.{u, v, w, t} G where
  skeleton := TauCeti.GTree.point.{u, v} G
  vertexTree _ := Y
  isZeroHyperbolic _ := hY
  attachPoint e :=
    (show IsEmpty (TauCeti.GTree.point.{u, v} G).E from ⟨fun d ↦ by
      let x : Quiver.Hom ((TauCeti.GTree.point.{u, v} G).src d)
          ((TauCeti.GTree.point.{u, v} G).src d) :=
        ⟨d, rfl, Subsingleton.elim _ _⟩
      have h :=
        (SerreGraph.IsTree.isAcyclic _ (TauCeti.GTree.point.{u, v} G).isTree).eq_of_isReduced
          (SerreGraph.Path.isReduced_toPath _ x) (SerreGraph.Path.isReduced_nil _ _)
      have hlen := congrArg Quiver.Path.length h
      simp at hlen⟩).elim e
  fiberEquiv g _ := ρ g
  fiberEquiv_one v x := by
    have hv : (1 : G) • v = v := Subsingleton.elim _ _
    exact Sigma.ext hv (by simp)
  fiberEquiv_mul g h v x := by
    have hv : (g * h) • v = g • (h • v) := Subsingleton.elim _ _
    exact Sigma.ext hv (by simp)
  attachPoint_smul _ e := by
    let x : Quiver.Hom ((TauCeti.GTree.point.{u, v} G).src e)
        ((TauCeti.GTree.point.{u, v} G).src e) :=
      ⟨e, rfl, Subsingleton.elim _ _⟩
    have h :=
      (SerreGraph.IsTree.isAcyclic _ (TauCeti.GTree.point.{u, v} G).isTree).eq_of_isReduced
        (SerreGraph.Path.isReduced_toPath _ x) (SerreGraph.Path.isReduced_nil _ _)
    have hlen := congrArg Quiver.Path.length h
    simp at hlen

/-- Definitional unfolding of the skeleton of `Group.GraphOfActions.ofSingleTree`. -/
@[simp]
theorem GraphOfActions.ofSingleTree_skeleton (G : Type w) [Group G] (Y : Type t) [MetricSpace Y]
    [TauCeti.IsGeodesicSpace Y] (hY : Metric.IsGromovHyperbolicWith 0 Y) (ρ : G →* (Y ≃ᵢ Y)) :
    (GraphOfActions.ofSingleTree.{u, v} G Y hY ρ).skeleton =
      TauCeti.GTree.point.{u, v} G := by rfl

/-- Definitional unfolding of the vertex trees of `Group.GraphOfActions.ofSingleTree`. -/
@[simp]
theorem GraphOfActions.ofSingleTree_vertexTree (G : Type w) [Group G] (Y : Type t) [MetricSpace Y]
    [TauCeti.IsGeodesicSpace Y] (hY : Metric.IsGromovHyperbolicWith 0 Y) (ρ : G →* (Y ≃ᵢ Y))
    (x : (GraphOfActions.ofSingleTree.{u, v} G Y hY ρ).skeleton.V) :
    (GraphOfActions.ofSingleTree.{u, v} G Y hY ρ).vertexTree x = Y := by rfl

/-- Definitional unfolding of the fiber isometries of `Group.GraphOfActions.ofSingleTree`. -/
@[simp]
theorem GraphOfActions.ofSingleTree_fiberEquiv (G : Type w) [Group G] (Y : Type t) [MetricSpace Y]
    [TauCeti.IsGeodesicSpace Y] (hY : Metric.IsGromovHyperbolicWith 0 Y) (ρ : G →* (Y ≃ᵢ Y))
    (g : G) (x : (GraphOfActions.ofSingleTree.{u, v} G Y hY ρ).skeleton.V) :
    (GraphOfActions.ofSingleTree.{u, v} G Y hY ρ).fiberEquiv g x = ρ g := by rfl

/-- The trivial one-vertex, one-point graph of actions of any group $G$. -/
@[expose]
def GraphOfActions.trivialPoint (G : Type w) [Group G] : GraphOfActions.{u, v, w, 0} G :=
  @GraphOfActions.ofSingleTree.{u, v} G _ PUnit _
    ⟨fun x y ↦ by
      cases x; cases y
      exact ⟨fun _ ↦ PUnit.unit, TauCeti.isGeodesicSegment_const PUnit.unit⟩⟩
    (by
      rw [Metric.isGromovHyperbolicWith_iff_four_point]
      exact ⟨le_rfl, fun x y z w ↦ by simp⟩)
    1

/-- Definitional unfolding of `Group.GraphOfActions.trivialPoint` as an `ofSingleTree`. -/
theorem GraphOfActions.trivialPoint_def (G : Type w) [Group G]
    (hGeo : TauCeti.IsGeodesicSpace PUnit) (hHyp : Metric.IsGromovHyperbolicWith 0 PUnit) :
    GraphOfActions.trivialPoint.{u, v} G =
      @GraphOfActions.ofSingleTree.{u, v} G _ PUnit _ hGeo hHyp 1 := by rfl

/-- The skeleton of `Group.GraphOfActions.trivialPoint G` is `TauCeti.GTree.point G`. -/
@[simp]
theorem GraphOfActions.trivialPoint_skeleton (G : Type w) [Group G] :
    (GraphOfActions.trivialPoint.{u, v} G).skeleton = TauCeti.GTree.point.{u, v} G := by rfl

/-- Every vertex tree of `Group.GraphOfActions.trivialPoint G` is `PUnit`. -/
@[simp]
theorem GraphOfActions.trivialPoint_vertexTree (G : Type w) [Group G]
    (x : (GraphOfActions.trivialPoint.{u, v} G).skeleton.V) :
    (GraphOfActions.trivialPoint.{u, v} G).vertexTree x = PUnit := by rfl

/-- Every vertex tree of `GraphOfActions.trivialPoint G` is a subsingleton. -/
instance GraphOfActions.instSubsingletonTrivialPointVertexTree (G : Type w) [Group G]
    (x : (GraphOfActions.trivialPoint.{u, v} G).skeleton.V) :
    Subsingleton ((GraphOfActions.trivialPoint.{u, v} G).vertexTree x) :=
  inferInstanceAs (Subsingleton PUnit)

/-- Positive witness: the translation action of `Multiplicative ℤ` on the real line $\mathbb{R}$
decomposes as a one-vertex graph of actions over `TauCeti.GTree.point (Multiplicative ℤ)`. -/
theorem exists_graphOfActions_real_translation :
    let instAct : MulAction (Multiplicative ℤ) ℝ :=
      { smul := fun k x ↦ ((Multiplicative.toAdd k : ℤ) : ℝ) + x
        one_smul := fun x ↦ by
          change ((0 : ℤ) : ℝ) + x = x
          simp
        mul_smul := fun k l x ↦ by
          change (((Multiplicative.toAdd k + Multiplicative.toAdd l : ℤ) : ℝ)) + x =
            ((Multiplicative.toAdd k : ℤ) : ℝ) + (((Multiplicative.toAdd l : ℤ) : ℝ) + x)
          rw [Int.cast_add, add_assoc] }
    ∃ Λ : GraphOfActions.{0, 0, 0, 0} (Multiplicative ℤ),
      @DecomposesAsGraphOfActions (Multiplicative ℤ) _ ℝ _ instAct Λ := by
  dsimp only
  let ρ : Multiplicative ℤ →* (ℝ ≃ᵢ ℝ) :=
    { toFun := fun k ↦ IsometryEquiv.addLeft ((Multiplicative.toAdd k : ℤ) : ℝ)
      map_one' := by
        ext x
        change ((0 : ℤ) : ℝ) + x = x
        simp
      map_mul' := fun k l ↦ by
        ext x
        change (((Multiplicative.toAdd k + Multiplicative.toAdd l : ℤ) : ℝ)) + x =
          ((Multiplicative.toAdd k : ℤ) : ℝ) + (((Multiplicative.toAdd l : ℤ) : ℝ) + x)
        rw [Int.cast_add, add_assoc] }
  let Λ := GraphOfActions.ofSingleTree.{0, 0} (Multiplicative ℤ) ℝ
    Metric.isGromovHyperbolicWith_zero_real ρ
  refine ⟨Λ, Metric.isGromovHyperbolicWith_zero_real, fun p ↦ p.2,
    fun x ↦ ⟨⟨Classical.arbitrary _, x⟩, rfl⟩, fun k ⟨v, x⟩ ↦ rfl, fun ⟨u, x⟩ ⟨v, y⟩ ↦ ?_⟩
  have hsub : Subsingleton Λ.skeleton.V :=
    inferInstanceAs (Subsingleton (TauCeti.GTree.point.{0, 0} (Multiplicative ℤ)).V)
  have huv : u = v := hsub.elim u v
  subst huv
  exact (GraphOfActions.treeDist_same_vertex Λ u x y).symm

/-- Negative witness: the real line $\mathbb{R}$ does not decompose as the trivial one-point
graph of actions `GraphOfActions.trivialPoint (Multiplicative ℤ)`. -/
theorem not_decomposesAsGraphOfActions_real_trivialPoint :
    let instAct : MulAction (Multiplicative ℤ) ℝ :=
      { smul := fun k x ↦ ((Multiplicative.toAdd k : ℤ) : ℝ) + x
        one_smul := fun x ↦ by
          change ((0 : ℤ) : ℝ) + x = x
          simp
        mul_smul := fun k l x ↦ by
          change (((Multiplicative.toAdd k + Multiplicative.toAdd l : ℤ) : ℝ)) + x =
            ((Multiplicative.toAdd k : ℤ) : ℝ) + (((Multiplicative.toAdd l : ℤ) : ℝ) + x)
          rw [Int.cast_add, add_assoc] }
    ¬ @DecomposesAsGraphOfActions (Multiplicative ℤ) _ ℝ _ instAct
        (GraphOfActions.trivialPoint.{0, 0} (Multiplicative ℤ)) := by
  dsimp only
  intro h
  obtain ⟨_, ι, hsurj, -, -⟩ := h
  obtain ⟨p₀, hp₀⟩ := hsurj (0 : ℝ)
  obtain ⟨p₁, hp₁⟩ := hsurj (1 : ℝ)
  have hpeq : p₀ = p₁ := by
    rcases p₀ with ⟨u₀, x₀⟩
    rcases p₁ with ⟨u₁, x₁⟩
    have hsub : Subsingleton (GraphOfActions.trivialPoint.{0, 0} (Multiplicative ℤ)).skeleton.V :=
      inferInstanceAs (Subsingleton (TauCeti.GTree.point.{0, 0} (Multiplicative ℤ)).V)
    have hu : u₀ = u₁ := hsub.elim u₀ u₁
    subst hu
    have hx : x₀ = x₁ := Subsingleton.elim x₀ x₁
    subst hx
    rfl
  have h01 : (0 : ℝ) = 1 := hp₀.symm.trans ((congrArg ι hpeq).trans hp₁)
  exact zero_ne_one h01

end Witnesses

end Group
