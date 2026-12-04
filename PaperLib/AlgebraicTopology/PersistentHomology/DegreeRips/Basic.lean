module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Degree Rips Complexes, Path Components, and Hausdorff Interleavings

Foundational theory of closed-radius Vietoris--Rips complexes
`PaperLib.PreAbstractSimplicialComplex.closedVietorisRipsComplex` ($V_s(X)$) and degree Rips
simplicial precomplexes `PaperLib.PreAbstractSimplicialComplex.degreeRipsComplex` ($L_{s,k}(X)$)
over `[0, ∞]` (`ℝ≥0∞`), path-component functors
`PaperLib.PreAbstractSimplicialComplex.PathComponent` ($\pi_0$) on `PreAbstractSimplicialComplex`,
finite distance-set scale discretization, and the degree Rips interleaving theorem under Hausdorff
proximity of $(k+1)$-element subsets.

## Main definitions

* `PaperLib.PreAbstractSimplicialComplex.PathComponent`,
  `PaperLib.PreAbstractSimplicialComplex.componentOf`,
  `PaperLib.PreAbstractSimplicialComplex.PathComponent.vertexSet`,
  `PaperLib.PreAbstractSimplicialComplex.SimplicialMap.mapPathComponent`: path-component quotient
  $\pi_0$ of a simplicial precomplex, vertex-subset support, and functoriality under simplicial
  maps.
* `PaperLib.PreAbstractSimplicialComplex.closedVietorisRipsComplex`,
  `PaperLib.PreAbstractSimplicialComplex.degreeRipsComplex`,
  `PaperLib.PreAbstractSimplicialComplex.degreeRipsShift`,
  `PaperLib.PreAbstractSimplicialComplex.degreeRipsIsometryMap`: closed-radius Vietoris--Rips and
  degree Rips precomplexes over `ℝ≥0∞`, together with canonical shift and isometric-embedding
  simplicial maps.
* `PaperLib.Metric.extendedDistSet`, `PaperLib.Metric.discretizeScale`,
  `PaperLib.Metric.distinctSubsetSet`, `PaperLib.Metric.toDistinctSubset`: finite extended
  distance set, scale discretization, and $(k+1)$-element subset hyperspace in
  `TopologicalSpace.NonemptyCompacts`.
* `PaperLib.PreAbstractSimplicialComplex.DegreeRipsInterleaving`: degree-Rips $2r$-interleaving
  maps between isometric finite metric spaces.

## Main results

* `PaperLib.PreAbstractSimplicialComplex.PathComponent.vertexSet_injective`,
  `PaperLib.PreAbstractSimplicialComplex.AreContiguous.mapPathComponent_eq`: injective support
  embedding of $\pi_0(K)$ and contiguity invariance.
* `PaperLib.PreAbstractSimplicialComplex.degreeRipsComplex_zero_eq_closedVietorisRipsComplex`,
  `PaperLib.PreAbstractSimplicialComplex.degreeRipsComplex_mono`,
  `PaperLib.PreAbstractSimplicialComplex.degreeRipsComplex_discretizeScale_eq`,
  `PaperLib.PreAbstractSimplicialComplex.isConnected_degreeRipsComplex_top`: coincidence at
  `k = 0`, bifiltration monotonicity, scale discretization $L_{s,k}(X) = L_{d_X(s), k}(X)$, and
  ultimate connectivity at $s = \infty$.
* `PaperLib.PreAbstractSimplicialComplex.exists_degreeRips_interleaving_of_hausdorffEDist_lt`,
  `PaperLib.PreAbstractSimplicialComplex.exists_degreeRips_interleaving_of_hausdorffDist_lt`:
  constructive degree Rips $2r$-interleaving under
  $d_H(X^k_{\mathrm{dis}}, Y^k_{\mathrm{dis}}) < r$.

## References

* Frédéric Chazal, Vin de Silva, and Steve Oudot, *Persistence stability for geometric complexes*,
  Geometriae Dedicata 173 (2014), 193--214, doi:10.1007/s10711-013-9937-z.
* Michael Lesnick and Matthew Wright, *Interactive Visualization of 2-D Persistence Modules*,
  arXiv:1512.00180 (2015).
* Edwin H. Spanier, *Algebraic Topology*, Springer, 1981 (orig. 1966),
  doi:10.1007/978-1-4684-9322-1.
* James R. Munkres, *Elements of Algebraic Topology*, CRC Press, 2018 (orig. 1984),
  doi:10.1201/9780429493911.
-/

public section

open scoped ENNReal

namespace PaperLib

namespace PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

/-! ### 1. Path components (`π₀`) of simplicial precomplexes -/

section PathComponents

variable {α β γ : Type*}

private lemma reflTransGen_symm {δ : Type*} {r : δ → δ → Prop} (hr : ∀ a b, r a b → r b a)
    {a b : δ} (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.head (hr _ _ hbc)

private lemma reflTransGen_edgeRel_iff [DecidableEq α] (K : PreAbstractSimplicialComplex α)
    (u v : α) :
    Relation.ReflTransGen (fun a b : α ↦ ∃ σ ∈ K, a ∈ σ ∧ b ∈ σ) u v ↔
      Relation.ReflTransGen K.Adj u v := by
  have hiff : ∀ a b : α, (∃ σ ∈ K, a ∈ σ ∧ b ∈ σ) ↔ K.Adj a b := by
    intro a b
    refine ⟨fun ⟨σ, hσ, ha, hb⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [adj_iff]
      exact (K.isRelLowerSet_faces hσ).2
        (Finset.insert_subset_iff.2 ⟨ha, Finset.singleton_subset_iff.2 hb⟩)
        (Finset.insert_nonempty a {b})
    · exact ⟨{a, b}, h, Finset.mem_insert_self a {b},
        Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail ((hiff _ _).1 hbc)
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail ((hiff _ _).2 hbc)

/-- The setoid on active vertices `K.vertices` given by finite edge-paths in `K`. -/
@[expose] def pathSetoid (K : PreAbstractSimplicialComplex α) : Setoid K.vertices where
  r u v := Relation.ReflTransGen (fun a b : α ↦ ∃ σ ∈ K, a ∈ σ ∧ b ∈ σ) u.1 v.1
  iseqv :=
    { refl := fun _ ↦ Relation.ReflTransGen.refl
      symm := fun {u v} h ↦ by
        obtain ⟨u, hu⟩ := u
        obtain ⟨v, hv⟩ := v
        dsimp at h ⊢
        clear hu hv
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hbc ih =>
          obtain ⟨σ, hσ, hb, hc⟩ := hbc
          exact ih.head ⟨σ, hσ, hc, hb⟩
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

/-- The type of path components $\pi_0(K)$ of an abstract simplicial precomplex `K`. -/
@[expose] def PathComponent (K : PreAbstractSimplicialComplex α) : Type _ :=
  Quotient (pathSetoid K)

/-- The path component of an active vertex `x ∈ K.vertices`. -/
@[expose] def componentOf (K : PreAbstractSimplicialComplex α) (x : α) (hx : x ∈ K.vertices) :
    PathComponent K :=
  Quotient.mk (pathSetoid K) ⟨x, hx⟩

theorem componentOf_eq_iff [DecidableEq α] {K : PreAbstractSimplicialComplex α} {x y : α}
    (hx : x ∈ K.vertices) (hy : y ∈ K.vertices) :
    componentOf K x hx = componentOf K y hy ↔ Relation.ReflTransGen K.Adj x y :=
  (Quotient.eq (r := pathSetoid K)).trans (reflTransGen_edgeRel_iff K x y)

theorem componentOf_eq_of_adj [DecidableEq α] {K : PreAbstractSimplicialComplex α} {x y : α}
    (hxy : K.Adj x y) :
    componentOf K x hxy.left_mem_vertices = componentOf K y hxy.right_mem_vertices :=
  (componentOf_eq_iff _ _).2 (Relation.ReflTransGen.single hxy)

/-- The underlying vertex subset of a path component `c : PathComponent K`. -/
def PathComponent.vertexSet {K : PreAbstractSimplicialComplex α} (c : PathComponent K) : Set α :=
  {y : α | ∃ hy : y ∈ K.vertices, componentOf K y hy = c}

theorem PathComponent.vertexSet_def {K : PreAbstractSimplicialComplex α} (c : PathComponent K) :
    c.vertexSet = {y : α | ∃ hy : y ∈ K.vertices, componentOf K y hy = c} := by rfl

@[grind =]
theorem PathComponent.mem_vertexSet_iff {K : PreAbstractSimplicialComplex α}
    {c : PathComponent K} {y : α} :
    y ∈ c.vertexSet ↔ ∃ hy : y ∈ K.vertices, componentOf K y hy = c := by rfl

theorem PathComponent.mem_vertexSet_self (K : PreAbstractSimplicialComplex α)
    (x : α) (hx : x ∈ K.vertices) : x ∈ (componentOf K x hx).vertexSet :=
  ⟨hx, rfl⟩

/-- Every vertex in a path component is an active vertex of `K`. -/
theorem PathComponent.vertexSet_subset_vertices {K : PreAbstractSimplicialComplex α}
    (c : PathComponent K) : c.vertexSet ⊆ K.vertices :=
  fun _ ⟨hy, _⟩ ↦ hy

/-- Every path component has a nonempty vertex set. -/
theorem PathComponent.vertexSet_nonempty {K : PreAbstractSimplicialComplex α}
    (c : PathComponent K) : c.vertexSet.Nonempty := by
  rcases Quotient.exists_rep c with ⟨x, rfl⟩
  exact ⟨x.1, x.2, rfl⟩

/-- Path components are uniquely determined by their vertex subsets. -/
theorem PathComponent.vertexSet_injective (K : PreAbstractSimplicialComplex α) :
    Function.Injective (PathComponent.vertexSet (K := K)) := by
  intro c₁ c₂ h
  obtain ⟨x, hx₁, rfl⟩ := c₁.vertexSet_nonempty
  obtain ⟨_, h₂⟩ := h ▸ PathComponent.mem_vertexSet_self K x hx₁
  exact h₂

@[ext]
theorem PathComponent.ext {K : PreAbstractSimplicialComplex α} {c₁ c₂ : PathComponent K}
    (h : c₁.vertexSet = c₂.vertexSet) : c₁ = c₂ :=
  PathComponent.vertexSet_injective K h

theorem PathComponent.componentOf_eq_of_mem {K : PreAbstractSimplicialComplex α}
    {c : PathComponent K} {x : α} (hx : x ∈ K.vertices) (hxc : x ∈ c.vertexSet) :
    componentOf K x hx = c := by
  obtain ⟨_, h⟩ := hxc
  exact h

theorem PathComponent.mem_vertexSet_componentOf_iff [DecidableEq α]
    {K : PreAbstractSimplicialComplex α} {x y : α} (hx : x ∈ K.vertices) :
    y ∈ (componentOf K x hx).vertexSet ↔ Relation.ReflTransGen K.Adj x y := by
  refine ⟨fun ⟨hy, h⟩ ↦ ?_, fun hxy ↦ ?_⟩
  · exact reflTransGen_symm (fun _ _ hadj ↦ hadj.symm) ((componentOf_eq_iff hy hx).1 h)
  · have hy : y ∈ K.vertices := by
      induction hxy with
      | refl => exact hx
      | tail _ hbc _ => exact hbc.right_mem_vertices
    exact ⟨hy, (componentOf_eq_iff hy hx).2 (reflTransGen_symm (fun _ _ hadj ↦ hadj.symm) hxy)⟩

theorem PathComponent.disjoint_vertexSet_of_ne {K : PreAbstractSimplicialComplex α}
    {c₁ c₂ : PathComponent K} (hne : c₁ ≠ c₂) :
    Disjoint c₁.vertexSet c₂.vertexSet := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact hne ((componentOf_eq_of_mem (vertexSet_subset_vertices c₁ hx₁) hx₁).symm.trans
    (componentOf_eq_of_mem (vertexSet_subset_vertices c₂ hx₂) hx₂))

theorem PathComponent.iUnion_vertexSet (K : PreAbstractSimplicialComplex α) :
    ⋃ c : PathComponent K, c.vertexSet = K.vertices := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ Set.mem_iUnion.2 ⟨componentOf K x hx, mem_vertexSet_self K x hx⟩⟩
  obtain ⟨c, hxc⟩ := Set.mem_iUnion.1 hx
  exact vertexSet_subset_vertices c hxc

/-- A simplicial map induces a function on path components. -/
def SimplicialMap.mapPathComponent [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (f : SimplicialMap K L) : PathComponent K → PathComponent L :=
  Quotient.lift (fun x ↦ componentOf L (f x.1) (f.map_mem_vertices x.2)) fun x y hxy ↦ by
    apply Quotient.sound
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    have hxy' : Relation.ReflTransGen (fun a b : α ↦ ∃ σ ∈ K, a ∈ σ ∧ b ∈ σ) x y := hxy
    suffices h : Relation.ReflTransGen (fun a b : β ↦ ∃ σ ∈ L, a ∈ σ ∧ b ∈ σ) (f x) (f y) from h
    clear hx hy hxy
    induction hxy' with
    | refl => exact .refl
    | tail _ hbc ih =>
      obtain ⟨σ, hσ, hb, hc⟩ := hbc
      exact ih.tail
        ⟨σ.image f, f.map_face hσ, Finset.mem_image_of_mem f hb, Finset.mem_image_of_mem f hc⟩

@[simp]
theorem SimplicialMap.mapPathComponent_componentOf [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (f : SimplicialMap K L) (x : α) (hx : x ∈ K.vertices) :
    SimplicialMap.mapPathComponent f (componentOf K x hx) =
      componentOf L (f x) (f.map_mem_vertices hx) := by
  rfl

@[simp]
theorem SimplicialMap.mapPathComponent_id [DecidableEq α]
    (K : PreAbstractSimplicialComplex α) :
    SimplicialMap.mapPathComponent (SimplicialMap.id K) = _root_.id := by
  funext c
  rcases Quotient.exists_rep c with ⟨⟨x, hx⟩, rfl⟩
  change componentOf K ((SimplicialMap.id K) x) _ = componentOf K x hx
  congr 1
  exact congrFun (SimplicialMap.coe_id (K := K)) x

@[simp]
theorem SimplicialMap.mapPathComponent_comp [DecidableEq β] [DecidableEq γ]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {M : PreAbstractSimplicialComplex γ}
    (g : SimplicialMap L M) (f : SimplicialMap K L) :
    SimplicialMap.mapPathComponent (g.comp f) =
      SimplicialMap.mapPathComponent g ∘ SimplicialMap.mapPathComponent f := by
  funext c
  rcases Quotient.exists_rep c with ⟨⟨x, hx⟩, rfl⟩
  change componentOf M ((g.comp f) x) _ = componentOf M (g (f x)) _
  congr 1
  exact SimplicialMap.comp_apply g f x

/-- Contiguous simplicial maps induce identical maps on path components. -/
theorem AreContiguous.mapPathComponent_eq [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {f g : SimplicialMap K L} (h : AreContiguous f g) :
    SimplicialMap.mapPathComponent f = SimplicialMap.mapPathComponent g := by
  funext c
  rcases Quotient.exists_rep c with ⟨x, rfl⟩
  have hadj : L.Adj (f x.1) (g x.1) := by
    rw [adj_iff]
    simpa [Finset.image_singleton] using h x.2
  exact componentOf_eq_of_adj hadj

/-- Simplicial maps in the same contiguity class induce identical maps on path components. -/
theorem SameContiguityClass.mapPathComponent_eq [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {f g : SimplicialMap K L} (h : SameContiguityClass f g) :
    SimplicialMap.mapPathComponent f = SimplicialMap.mapPathComponent g := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (AreContiguous.mapPathComponent_eq hbc)

theorem SimplicialMap.image_vertexSet_subset [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (f : SimplicialMap K L) (c : PathComponent K) :
    f '' c.vertexSet ⊆ (SimplicialMap.mapPathComponent f c).vertexSet := by
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨hxK, rfl⟩ := hx
  exact PathComponent.mem_vertexSet_self L (f x) (f.map_mem_vertices hxK)

theorem SimplicialMap.mapPathComponent_eq_iff_image_subset [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (f : SimplicialMap K L) (c : PathComponent K) (d : PathComponent L) :
    SimplicialMap.mapPathComponent f c = d ↔ f '' c.vertexSet ⊆ d.vertexSet := by
  refine ⟨fun h ↦ h ▸ SimplicialMap.image_vertexSet_subset f c, fun hsub ↦ ?_⟩
  obtain ⟨x, hxK, rfl⟩ := c.vertexSet_nonempty
  have hfx : f x ∈ d.vertexSet := hsub ⟨x, PathComponent.mem_vertexSet_self K x hxK, rfl⟩
  exact PathComponent.componentOf_eq_of_mem (f.map_mem_vertices hxK) hfx

theorem inclusion_mapPathComponent_eq_iff [DecidableEq α]
    {K L : PreAbstractSimplicialComplex α} (hKL : K ≤ L)
    (c : PathComponent K) (d : PathComponent L) :
    SimplicialMap.mapPathComponent (SimplicialMap.inclusion hKL) c = d ↔
      c.vertexSet ⊆ d.vertexSet := by
  rw [SimplicialMap.mapPathComponent_eq_iff_image_subset]
  simp

theorem isConnected_iff_nonempty_subsingleton_pathComponent [DecidableEq α]
    (K : PreAbstractSimplicialComplex α) :
    K.IsConnected ↔ Nonempty (PathComponent K) ∧ Subsingleton (PathComponent K) := by
  refine ⟨fun ⟨⟨x, hx⟩, hconn⟩ ↦ ⟨⟨componentOf K x hx⟩, ⟨fun c₁ c₂ ↦ ?_⟩⟩, ?_⟩
  · obtain ⟨y₁, hy₁, rfl⟩ := c₁.vertexSet_nonempty
    obtain ⟨y₂, hy₂, rfl⟩ := c₂.vertexSet_nonempty
    exact (componentOf_eq_iff hy₁ hy₂).2 (hconn y₁ hy₁ y₂ hy₂)
  · rintro ⟨⟨c⟩, hsub⟩
    obtain ⟨x, hx, _⟩ := c.vertexSet_nonempty
    refine ⟨⟨x, hx⟩, fun u hu v hv ↦ ?_⟩
    exact (componentOf_eq_iff hu hv).1 (Subsingleton.elim _ _)

end PathComponents

/-! ### 2. Closed Vietoris--Rips and degree Rips complexes -/

section DegreeRipsDef

variable (X : Type*) [PseudoMetricSpace X]

/-- The closed-radius Vietoris--Rips simplicial precomplex $V_s(X)$ at scale $s \in [0, \infty]$:
a nonempty finite subset $\sigma \subseteq X$ is a simplex iff $\mathrm{edist}(x, y) \le s$ for
all $x, y \in \sigma$. -/
def closedVietorisRipsComplex (s : ℝ≥0∞) : PreAbstractSimplicialComplex X where
  faces := {σ : Finset X | σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, edist x y ≤ s}
  isRelLowerSet_faces := fun {_} ⟨hσ, hd⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, fun x hx y hy ↦ hd x (hτσ hx) y (hτσ hy)⟩⟩

theorem closedVietorisRipsComplex_def (s : ℝ≥0∞) :
    (closedVietorisRipsComplex X s).faces =
      {σ : Finset X | σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, edist x y ≤ s} := by rfl

@[grind =]
theorem mem_closedVietorisRipsComplex_iff {s : ℝ≥0∞} {σ : Finset X} :
    σ ∈ closedVietorisRipsComplex X s ↔
      σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, edist x y ≤ s := by rfl

/-- The degree Rips simplicial precomplex $L_{s,k}(X)$ at scale $s \in [0, \infty]$ and density
threshold $k \in \mathbb{N}$: a nonempty finite subset $\sigma \subseteq X$ is a simplex iff
every $x \in \sigma$ has at least $k$ distinct neighbors in $X$ within extended distance $s$ and
$\mathrm{edist}(x, y) \le s$ for all $x, y \in \sigma$. -/
def degreeRipsComplex (s : ℝ≥0∞) (k : ℕ) : PreAbstractSimplicialComplex X where
  faces := {σ : Finset X |
    σ.Nonempty ∧
    (∀ x ∈ σ, k ≤ {y : X | y ≠ x ∧ edist x y ≤ s}.ncard) ∧
    (∀ x ∈ σ, ∀ y ∈ σ, edist x y ≤ s)}
  isRelLowerSet_faces := fun {_} ⟨hσ, hdeg, hd⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦
      ⟨hτ, fun x hx ↦ hdeg x (hτσ hx), fun x hx y hy ↦ hd x (hτσ hx) y (hτσ hy)⟩⟩

theorem degreeRipsComplex_def (s : ℝ≥0∞) (k : ℕ) :
    (degreeRipsComplex X s k).faces =
      {σ : Finset X |
        σ.Nonempty ∧
        (∀ x ∈ σ, k ≤ {y : X | y ≠ x ∧ edist x y ≤ s}.ncard) ∧
        (∀ x ∈ σ, ∀ y ∈ σ, edist x y ≤ s)} := by rfl

@[grind =]
theorem mem_degreeRipsComplex_iff {s : ℝ≥0∞} {k : ℕ} {σ : Finset X} :
    σ ∈ degreeRipsComplex X s k ↔
      σ.Nonempty ∧
      (∀ x ∈ σ, k ≤ {y : X | y ≠ x ∧ edist x y ≤ s}.ncard) ∧
      (∀ x ∈ σ, ∀ y ∈ σ, edist x y ≤ s) := by rfl

@[simp]
theorem degreeRipsComplex_zero_eq_closedVietorisRipsComplex (s : ℝ≥0∞) :
    degreeRipsComplex X s 0 = closedVietorisRipsComplex X s :=
  SetLike.ext fun σ ↦ by simp [mem_degreeRipsComplex_iff, mem_closedVietorisRipsComplex_iff]

@[grind =]
theorem mem_vertices_degreeRipsComplex_iff {s : ℝ≥0∞} {k : ℕ} {x : X} :
    x ∈ (degreeRipsComplex X s k).vertices ↔
      k ≤ {y : X | y ≠ x ∧ edist x y ≤ s}.ncard := by
  rw [mem_vertices, mem_degreeRipsComplex_iff]
  simp

@[simp]
theorem vertices_closedVietorisRipsComplex (s : ℝ≥0∞) :
    (closedVietorisRipsComplex X s).vertices = Set.univ := by
  ext x
  rw [mem_vertices, mem_closedVietorisRipsComplex_iff]
  simp

variable {X}

/-- Scale monotonicity of the degree Rips filtration when `X` is finite. -/
theorem degreeRipsComplex_mono_scale [Finite X] {s t : ℝ≥0∞} (hst : s ≤ t) (k : ℕ) :
    degreeRipsComplex X s k ≤ degreeRipsComplex X t k := by
  intro σ ⟨hσ, hdeg, hd⟩
  refine ⟨hσ, fun x hx ↦ (hdeg x hx).trans ?_, fun x hx y hy ↦ (hd x hx y hy).trans hst⟩
  exact Set.ncard_le_ncard (fun y ⟨hne, hxy⟩ ↦ ⟨hne, hxy.trans hst⟩) (Set.toFinite _)

/-- Density antitonicity of the degree Rips filtration. -/
theorem degreeRipsComplex_anti_degree (s : ℝ≥0∞) {k l : ℕ} (hkl : l ≤ k) :
    degreeRipsComplex X s k ≤ degreeRipsComplex X s l :=
  fun _ ⟨hσ, hdeg, hd⟩ ↦ ⟨hσ, fun x hx ↦ hkl.trans (hdeg x hx), hd⟩

/-- Joint bifiltration variance of `degreeRipsComplex` on finite spaces. -/
theorem degreeRipsComplex_mono [Finite X] {s t : ℝ≥0∞} (hst : s ≤ t) {k l : ℕ} (hkl : l ≤ k) :
    degreeRipsComplex X s k ≤ degreeRipsComplex X t l :=
  (degreeRipsComplex_mono_scale hst k).trans (degreeRipsComplex_anti_degree t hkl)

end DegreeRipsDef

section DegreeRipsMaps

/-- An isometric map `i : X → Y` sends faces of `degreeRipsComplex X s k` into
`degreeRipsComplex Y s k` when `Y` is finite. -/
theorem degreeRipsComplex_map_le_of_isometry {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    [Finite Y] [DecidableEq Y] {i : X → Y} (hi : Isometry i) (s : ℝ≥0∞) (k : ℕ) :
    (degreeRipsComplex X s k).map i ≤ degreeRipsComplex Y s k := by
  rintro τ ⟨σ, ⟨hσ, hdeg, hd⟩, rfl⟩
  refine ⟨hσ.image i, fun y hy ↦ ?_, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    refine (hdeg x hx).trans ?_
    have hinj : Set.InjOn i {z : X | z ≠ x ∧ edist x z ≤ s} := fun z₁ _ z₂ _ hz ↦ hi.injective hz
    rw [← hinj.ncard_image (s := {z : X | z ≠ x ∧ edist x z ≤ s})]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro w ⟨z, ⟨hne, hxz⟩, rfl⟩
    refine ⟨fun heq ↦ hne (hi.injective heq), ?_⟩
    rwa [hi.edist_eq]
  · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hy₂
    rw [hi.edist_eq]
    exact hd x₁ hx₁ x₂ hx₂

/-- Canonical scale-shift simplicial map $\sigma_{s,t} : L_{s,k}(X) \to L_{t,k}(X)$
for $s \le t$. -/
def degreeRipsShift (X : Type*) [PseudoMetricSpace X] [Finite X] [DecidableEq X]
    {s t : ℝ≥0∞} (k : ℕ) (hst : s ≤ t) :
    SimplicialMap (degreeRipsComplex X s k) (degreeRipsComplex X t k) :=
  SimplicialMap.inclusion (degreeRipsComplex_mono_scale hst k)

theorem degreeRipsShift_eq_inclusion (X : Type*) [PseudoMetricSpace X] [Finite X] [DecidableEq X]
    {s t : ℝ≥0∞} (k : ℕ) (hst : s ≤ t) :
    degreeRipsShift X k hst = SimplicialMap.inclusion (degreeRipsComplex_mono_scale hst k) := by
  rfl

@[simp]
theorem coe_degreeRipsShift (X : Type*) [PseudoMetricSpace X] [Finite X] [DecidableEq X]
    {s t : ℝ≥0∞} (k : ℕ) (hst : s ≤ t) :
    ⇑(degreeRipsShift X k hst) = id :=
  SimplicialMap.coe_inclusion _

/-- Simplicial map $i_s : L_{s,k}(X) \to L_{s,k}(Y)$ induced by an isometry $i : X \to Y$. -/
def degreeRipsIsometryMap {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    [Finite Y] [DecidableEq Y] {i : X → Y} (hi : Isometry i) (s : ℝ≥0∞) (k : ℕ) :
    SimplicialMap (degreeRipsComplex X s k) (degreeRipsComplex Y s k) :=
  SimplicialMap.ofMapLE i (degreeRipsComplex_map_le_of_isometry hi s k)

@[simp]
theorem coe_degreeRipsIsometryMap {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    [Finite Y] [DecidableEq Y] {i : X → Y} (hi : Isometry i) (s : ℝ≥0∞) (k : ℕ) :
    ⇑(degreeRipsIsometryMap hi s k) = i :=
  SimplicialMap.coe_ofMapLE _ _

end DegreeRipsMaps

end PreAbstractSimplicialComplex

/-! ### 3. Finite distance set and scale discretization -/

namespace Metric

section Discretization

variable (X : Type*) [PseudoMetricSpace X] [Finite X]

/-- The finite set of extended distances realized by pairs of points of `X`, together with `0`. -/
noncomputable def extendedDistSet : Finset ℝ≥0∞ := by
  classical
  let _ := Fintype.ofFinite X
  exact insert 0 ((Finset.univ ×ˢ Finset.univ).image fun p : X × X ↦ edist p.1 p.2)

theorem zero_mem_extendedDistSet : (0 : ℝ≥0∞) ∈ extendedDistSet X := by
  classical
  exact Finset.mem_insert_self 0 _

theorem edist_mem_extendedDistSet (x y : X) : edist x y ∈ extendedDistSet X := by
  classical
  let _ := Fintype.ofFinite X
  refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(x, y), ?_, rfl⟩)
  exact Finset.mem_product.2 ⟨Finset.mem_univ x, Finset.mem_univ y⟩

theorem extendedDistSet_lt_top {d : ℝ≥0∞} (hd : d ∈ extendedDistSet X) : d < ⊤ := by
  classical
  let _ := Fintype.ofFinite X
  rcases Finset.mem_insert.1 hd with rfl | hd
  · exact ENNReal.zero_lt_top
  · obtain ⟨⟨x, y⟩, _, rfl⟩ := Finset.mem_image.1 hd
    exact edist_lt_top x y

theorem extendedDistSet_ne_top {d : ℝ≥0∞} (hd : d ∈ extendedDistSet X) : d ≠ ⊤ :=
  (extendedDistSet_lt_top X hd).ne

/-- For any scale `s : ℝ≥0∞`, the largest element of `extendedDistSet X` bounded above by `s`. -/
noncomputable def discretizeScale (s : ℝ≥0∞) : ℝ≥0∞ := by
  classical
  exact ((extendedDistSet X).filter (· ≤ s)).max'
    ⟨0, Finset.mem_filter.2 ⟨zero_mem_extendedDistSet X, bot_le⟩⟩

theorem discretizeScale_mem (s : ℝ≥0∞) : discretizeScale X s ∈ extendedDistSet X := by
  classical
  exact (Finset.mem_filter.1
    (Finset.max'_mem ((extendedDistSet X).filter (· ≤ s)) _)).1

theorem discretizeScale_lt_top (s : ℝ≥0∞) : discretizeScale X s < ⊤ :=
  extendedDistSet_lt_top X (discretizeScale_mem X s)

theorem discretizeScale_le (s : ℝ≥0∞) : discretizeScale X s ≤ s := by
  classical
  exact (Finset.mem_filter.1
    (Finset.max'_mem ((extendedDistSet X).filter (· ≤ s)) _)).2

theorem le_discretizeScale_of_mem {d s : ℝ≥0∞} (hd : d ∈ extendedDistSet X) (hds : d ≤ s) :
    d ≤ discretizeScale X s := by
  classical
  have hmem : d ∈ (extendedDistSet X).filter (· ≤ s) := Finset.mem_filter.2 ⟨hd, hds⟩
  exact Finset.le_max' ((extendedDistSet X).filter (· ≤ s)) d hmem

theorem edist_le_discretizeScale_iff {x y : X} {s : ℝ≥0∞} :
    edist x y ≤ discretizeScale X s ↔ edist x y ≤ s :=
  ⟨fun h ↦ h.trans (discretizeScale_le X s),
   fun h ↦ le_discretizeScale_of_mem X (edist_mem_extendedDistSet X x y) h⟩

end Discretization

end Metric

namespace PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

section DiscretizedComplex

variable (X : Type*) [PseudoMetricSpace X] [Finite X]

/-- Discretizing the scale parameter `s` to `Metric.discretizeScale X s` leaves the degree Rips
complex unchanged. -/
theorem degreeRipsComplex_discretizeScale_eq (s : ℝ≥0∞) (k : ℕ) :
    degreeRipsComplex X (Metric.discretizeScale X s) k = degreeRipsComplex X s k :=
  SetLike.ext fun σ ↦ by simp only [mem_degreeRipsComplex_iff, Metric.edist_le_discretizeScale_iff]

/-- Above `Metric.discretizeScale X ⊤`, the degree Rips filtration stabilizes at
`degreeRipsComplex X ⊤ k`. -/
theorem degreeRipsComplex_eq_top_of_le {s : ℝ≥0∞} (hs : Metric.discretizeScale X ⊤ ≤ s) (k : ℕ) :
    degreeRipsComplex X s k = degreeRipsComplex X ⊤ k := by
  refine le_antisymm (degreeRipsComplex_mono_scale le_top k) ?_
  rw [← degreeRipsComplex_discretizeScale_eq X ⊤ k]
  exact degreeRipsComplex_mono_scale hs k

/-- When `k + 1 ≤ Nat.card X`, the terminal degree Rips complex `degreeRipsComplex X ⊤ k` is
connected with active vertex set `Set.univ`. -/
theorem isConnected_degreeRipsComplex_top [DecidableEq X] {k : ℕ} (hk : k + 1 ≤ Nat.card X) :
    (degreeRipsComplex X ⊤ k).IsConnected := by
  let _ := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card] at hk
  have hne : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨x₀⟩ := hne
  have hall : ∀ x : X, x ∈ (degreeRipsComplex X ⊤ k).vertices := by
    intro x
    rw [mem_vertices_degreeRipsComplex_iff]
    have hset : {y : X | y ≠ x ∧ edist x y ≤ ⊤} = ↑(Finset.univ.erase x) := by
      ext y; simp [and_comm]
    rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ]
    omega
  refine ⟨⟨x₀, hall x₀⟩, fun u _ v _ ↦ Relation.ReflTransGen.single ?_⟩
  rw [adj_iff, mem_degreeRipsComplex_iff]
  refine ⟨Finset.insert_nonempty u {v}, fun w _ ↦ ?_, fun _ _ _ _ ↦ le_top⟩
  exact (mem_vertices_degreeRipsComplex_iff X).1 (hall w)

/-- For any finite pseudometric space `X` and `k : ℕ`, `degreeRipsComplex X ⊤ k` has at most one
path component. -/
instance subsingleton_pathComponent_degreeRipsComplex_top (k : ℕ) :
    Subsingleton (PathComponent (degreeRipsComplex X ⊤ k)) := by
  by_cases hk : k + 1 ≤ Nat.card X
  · classical
    exact ⟨fun c₁ c₂ ↦ by
      have hconn := (isConnected_iff_nonempty_subsingleton_pathComponent
        (degreeRipsComplex X ⊤ k)).1 (isConnected_degreeRipsComplex_top X hk)
      exact @Subsingleton.elim _ hconn.2 c₁ c₂⟩
  · refine ⟨fun c₁ _ ↦ ?_⟩
    obtain ⟨x, hx, _⟩ := c₁.vertexSet_nonempty
    rw [mem_vertices_degreeRipsComplex_iff] at hx
    exfalso
    classical
    let _ := Fintype.ofFinite X
    have hpos : 0 < Fintype.card X := Fintype.card_pos_iff.2 ⟨x⟩
    have hsub : {y : X | y ≠ x ∧ edist x y ≤ ⊤} ⊆ ↑(Finset.univ.erase x) := by
      intro y hy; simp [hy.1]
    have hle : {y : X | y ≠ x ∧ edist x y ≤ ⊤}.ncard ≤ Fintype.card X - 1 := by
      calc {y : X | y ≠ x ∧ edist x y ≤ ⊤}.ncard
          ≤ (↑(Finset.univ.erase x) : Set X).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = Fintype.card X - 1 := by
          rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ x),
            Finset.card_univ]
    rw [Nat.card_eq_fintype_card] at hk
    omega

end DiscretizedComplex

end PreAbstractSimplicialComplex

/-! ### 4. Hyperspaces of `(k + 1)`-element subsets and degree Rips Hausdorff interleaving -/

namespace Metric

open _root_.Metric

section DistinctSubsetsBasic

variable {X Y : Type*} [TopologicalSpace Y]

/-- The set of nonempty compact subsets of `Y` of the form `i '' A` where `A : Finset X` has
cardinality `k + 1`. For `i = id`, this is $Y^k_{\mathrm{dis}}$; for an isometric embedding
`i : X → Y`, this is $X^k_{\mathrm{dis}} \subseteq Y^k_{\mathrm{dis}}$. -/
def distinctSubsetSet (i : X → Y) (k : ℕ) : Set (TopologicalSpace.NonemptyCompacts Y) :=
  {K : TopologicalSpace.NonemptyCompacts Y |
    ∃ A : Finset X, A.card = k + 1 ∧ (K : Set Y) = i '' (A : Set X)}

theorem distinctSubsetSet_def (i : X → Y) (k : ℕ) :
    distinctSubsetSet i k =
      {K : TopologicalSpace.NonemptyCompacts Y |
        ∃ A : Finset X, A.card = k + 1 ∧ (K : Set Y) = i '' (A : Set X)} := by rfl

@[grind =]
theorem mem_distinctSubsetSet_iff {i : X → Y} {k : ℕ}
    {K : TopologicalSpace.NonemptyCompacts Y} :
    K ∈ distinctSubsetSet i k ↔
      ∃ A : Finset X, A.card = k + 1 ∧ (K : Set Y) = i '' (A : Set X) := by rfl

/-- Construct an element of `TopologicalSpace.NonemptyCompacts Y` from a nonempty `Finset X`. -/
noncomputable def toDistinctSubset (i : X → Y) (A : Finset X) (hA : A.Nonempty) :
    TopologicalSpace.NonemptyCompacts Y where
  carrier := i '' (A : Set X)
  isCompact' := (A.finite_toSet.image i).isCompact
  nonempty' := hA.to_set.image i

@[simp]
theorem coe_toDistinctSubset (i : X → Y) (A : Finset X) (hA : A.Nonempty) :
    (toDistinctSubset i A hA : Set Y) = i '' (A : Set X) := by rfl

theorem toDistinctSubset_mem_distinctSubsetSet (i : X → Y) {k : ℕ} (A : Finset X)
    (hcard : A.card = k + 1) :
    toDistinctSubset i A (Finset.card_pos.1 (by omega)) ∈ distinctSubsetSet i k :=
  ⟨A, hcard, rfl⟩

end DistinctSubsetsBasic

section DistinctSubsets

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem distinctSubsetSet_subset_id {i : X → Y} (hi : Isometry i) (k : ℕ) :
    distinctSubsetSet i k ⊆ distinctSubsetSet (_root_.id : Y → Y) k := by
  classical
  rintro K ⟨A, hcard, hK⟩
  refine ⟨A.image i, ?_, ?_⟩
  · rw [Finset.card_image_of_injective A hi.injective, hcard]
  · simp [hK]

theorem nonempty_of_hausdorffEDist_distinctSubsetSet_lt {X' : Type*} {i : X' → Y} {k : ℕ} {r : ℝ}
    (hr : hausdorffEDist (distinctSubsetSet i k) (distinctSubsetSet (_root_.id : Y → Y) k) <
      ENNReal.ofReal r)
    (hY : (distinctSubsetSet (_root_.id : Y → Y) k).Nonempty) :
    (distinctSubsetSet i k).Nonempty := by
  rw [hausdorffEDist_comm] at hr
  exact nonempty_of_hausdorffEDist_ne_top hY hr.ne_top

theorem hausdorffEDist_distinctSubsetSet_lt_iff_hausdorffDist_lt [Finite Y]
    {i : X → Y} (hi : Isometry i) {k : ℕ} {r : ℝ} (hr₀ : 0 < r)
    (hne : (distinctSubsetSet (_root_.id : Y → Y) k).Nonempty → (distinctSubsetSet i k).Nonempty) :
    hausdorffEDist (distinctSubsetSet i k) (distinctSubsetSet (_root_.id : Y → Y) k) <
        ENNReal.ofReal r ↔
      hausdorffDist (distinctSubsetSet i k) (distinctSubsetSet (_root_.id : Y → Y) k) < r := by
  by_cases hY : (distinctSubsetSet (_root_.id : Y → Y) k).Nonempty
  · have hX := hne hY
    have : Finite (TopologicalSpace.NonemptyCompacts Y) :=
      Finite.of_injective (fun K : TopologicalSpace.NonemptyCompacts Y ↦ (K : Set Y))
        SetLike.coe_injective
    have hfin :
        hausdorffEDist (distinctSubsetSet i k) (distinctSubsetSet (_root_.id : Y → Y) k) ≠ ⊤ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded hX hY
        (Set.toFinite (distinctSubsetSet i k)).isBounded
        (Set.toFinite (distinctSubsetSet (_root_.id : Y → Y) k)).isBounded
    rw [hausdorffDist]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top h
      simpa [ENNReal.toReal_ofReal hr₀.le] using h'
    · have h' := (ENNReal.ofReal_lt_ofReal_iff hr₀).2 h
      rwa [ENNReal.ofReal_toReal hfin] at h'
  · rw [Set.not_nonempty_iff_eq_empty] at hY
    have hX : distinctSubsetSet i k = ∅ :=
      Set.eq_empty_of_subset (distinctSubsetSet_subset_id hi k) hY
    simp [hX, hY, hausdorffDist, hr₀]

end DistinctSubsets

end Metric

namespace PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

section DegreeRipsInterleaving

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- A degree-Rips $2r$-interleaving map $\theta : Y \to X$ associated with an isometric map
$i : X \to Y$ at density parameter $k$ and scale bound $r$. -/
structure DegreeRipsInterleaving (i : X → Y) (k : ℕ) (r : ℝ) where
  /-- The underlying vertex map from `Y` to `X`. -/
  toFun : Y → X
  /-- Active vertices of $L_{\infty, k}(Y)$ stay within distance `< r` of their image. -/
  edist_lt' : ∀ y ∈ (degreeRipsComplex Y ⊤ k).vertices, edist y (i (toFun y)) < ENNReal.ofReal r
  /-- Simplicial shift condition from $L_{s,k}(Y)$ to $L_{s+2r, k}(X)$. -/
  map_degreeRips' : ∀ (s : ℝ≥0∞) ⦃τ : Finset Y⦄, τ ∈ degreeRipsComplex Y s k →
    by
      classical
      exact τ.image toFun ∈ degreeRipsComplex X (s + 2 * ENNReal.ofReal r) k

namespace DegreeRipsInterleaving

instance instCoeFun (i : X → Y) (k : ℕ) (r : ℝ) :
    CoeFun (DegreeRipsInterleaving i k r) (fun _ ↦ Y → X) where
  coe := toFun

theorem edist_lt {i : X → Y} {k : ℕ} {r : ℝ} (θ : DegreeRipsInterleaving i k r)
    {y : Y} (hy : y ∈ (degreeRipsComplex Y ⊤ k).vertices) :
    edist y (i (θ y)) < ENNReal.ofReal r :=
  θ.edist_lt' y hy

theorem dist_lt {i : X → Y} {k : ℕ} {r : ℝ} (θ : DegreeRipsInterleaving i k r)
    {y : Y} (hy : y ∈ (degreeRipsComplex Y ⊤ k).vertices) :
    dist y (i (θ y)) < r := by
  have hpos : 0 < r := ENNReal.ofReal_pos.mp (bot_le.trans_lt (θ.edist_lt hy))
  rw [← ENNReal.ofReal_lt_ofReal_iff hpos, ← edist_dist]
  exact θ.edist_lt hy

/-- The induced simplicial map $\theta_s : L_{s,k}(Y) \to L_{s+2r, k}(X)$. -/
def simplicialMap [DecidableEq X] {i : X → Y} {k : ℕ} {r : ℝ}
    (θ : DegreeRipsInterleaving i k r) (s : ℝ≥0∞) :
    SimplicialMap (degreeRipsComplex Y s k)
      (degreeRipsComplex X (s + 2 * ENNReal.ofReal r) k) where
  toFun := θ
  map_face' τ hτ := by
    convert θ.map_degreeRips' s hτ

@[simp]
theorem coe_simplicialMap [DecidableEq X] {i : X → Y} {k : ℕ} {r : ℝ}
    (θ : DegreeRipsInterleaving i k r) (s : ℝ≥0∞) :
    ⇑(θ.simplicialMap s) = θ :=
  SimplicialMap.coe_mk _ _

theorem simplicialMap_naturality [Finite X] [Finite Y] [DecidableEq X] [DecidableEq Y]
    {i : X → Y} {k : ℕ} {r : ℝ} (θ : DegreeRipsInterleaving i k r)
    {s t : ℝ≥0∞} (hst : s ≤ t) :
    (degreeRipsShift X k (add_le_add hst le_rfl)).comp
        (θ.simplicialMap s) =
      (θ.simplicialMap t).comp (degreeRipsShift Y k hst) := by
  refine DFunLike.coe_injective (funext fun x ↦ ?_)
  simp [SimplicialMap.comp_apply]

/-- On $L_{s,k}(X)$, the composite $\theta_s \circ i_s$ is contiguous to the $2r$-shift map. -/
theorem areContiguous_comp_isometry [Finite X] [Finite Y] [DecidableEq X] [DecidableEq Y]
    {i : X → Y} (hi : Isometry i) {k : ℕ} {r : ℝ} (θ : DegreeRipsInterleaving i k r)
    (s : ℝ≥0∞) :
    AreContiguous
      ((θ.simplicialMap s).comp (degreeRipsIsometryMap hi s k))
      (degreeRipsShift X k (le_self_add : s ≤ s + 2 * ENNReal.ofReal r)) := by
  intro σ hσ
  have hle : s ≤ s + 2 * ENNReal.ofReal r := le_self_add
  have hσ_shift : σ ∈ degreeRipsComplex X (s + 2 * ENNReal.ofReal r) k :=
    degreeRipsComplex_mono_scale hle k hσ
  have hθi_shift :
      σ.image (fun x ↦ θ (i x)) ∈ degreeRipsComplex X (s + 2 * ENNReal.ofReal r) k := by
    have hmap := (θ.simplicialMap s).map_face ((degreeRipsIsometryMap hi s k).map_face hσ)
    rwa [Finset.image_image, coe_simplicialMap, coe_degreeRipsIsometryMap] at hmap
  rw [mem_degreeRipsComplex_iff] at hσ hσ_shift hθi_shift ⊢
  have hmem : ∀ {u : X},
      u ∈ σ.image ((θ.simplicialMap s).comp (degreeRipsIsometryMap hi s k)) ∪
        σ.image (degreeRipsShift X k hle) →
      (∃ x ∈ σ, u = θ (i x)) ∨ u ∈ σ := by
    intro u hu
    rcases Finset.mem_union.mp hu with huL | huR
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp huL
      exact Or.inl ⟨x, hx, by simp⟩
    · obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp huR
      have hx' : (degreeRipsShift X k hle) x = x :=
        congrFun (coe_degreeRipsShift X k hle) x
      rw [hx'] at hfx
      rw [← hfx]
      exact Or.inr hx
  refine ⟨(hσ.1.image _).mono Finset.subset_union_left, fun u hu ↦ ?_, fun u hu v hv ↦ ?_⟩
  · rcases hmem hu with ⟨x, hx, rfl⟩ | huσ
    · exact hθi_shift.2.1 (θ (i x)) (Finset.mem_image_of_mem _ hx)
    · exact hσ_shift.2.1 u huσ
  · have hed : ∀ x ∈ σ, edist (θ (i x)) x ≤ ENNReal.ofReal r := by
      intro x hx
      have hix_top : i x ∈ (degreeRipsComplex Y ⊤ k).vertices := by
        simpa using vertices_mono (degreeRipsComplex_mono_scale le_top k)
          ((degreeRipsIsometryMap hi s k).map_mem_vertices (mem_vertices_of_mem hσ hx))
      rw [← hi.edist_eq, edist_comm]
      exact (θ.edist_lt hix_top).le
    rcases hmem hu with ⟨x₁, hx₁, rfl⟩ | huσ <;> rcases hmem hv with ⟨x₂, hx₂, rfl⟩ | hvσ
    · exact hθi_shift.2.2 _ (Finset.mem_image_of_mem _ hx₁) _ (Finset.mem_image_of_mem _ hx₂)
    · calc edist (θ (i x₁)) v
          ≤ edist (θ (i x₁)) x₁ + edist x₁ v := edist_triangle _ _ _
        _ ≤ ENNReal.ofReal r + s := add_le_add (hed x₁ hx₁) (hσ.2.2 x₁ hx₁ v hvσ)
        _ = s + ENNReal.ofReal r := add_comm _ _
        _ ≤ s + (ENNReal.ofReal r + ENNReal.ofReal r) := add_le_add le_rfl le_self_add
        _ = s + 2 * ENNReal.ofReal r := by rw [two_mul]
    · calc edist u (θ (i x₂))
          ≤ edist u x₂ + edist x₂ (θ (i x₂)) := edist_triangle _ _ _
        _ ≤ s + ENNReal.ofReal r := add_le_add (hσ.2.2 u huσ x₂ hx₂)
            (edist_comm (θ (i x₂)) x₂ ▸ hed x₂ hx₂)
        _ ≤ s + (ENNReal.ofReal r + ENNReal.ofReal r) := add_le_add le_rfl le_self_add
        _ = s + 2 * ENNReal.ofReal r := by rw [two_mul]
    · exact hσ_shift.2.2 u huσ v hvσ

/-- On $L_{s,k}(Y)$, the composite $i_{s+2r} \circ \theta_s$ is contiguous to the $2r$-shift map. -/
theorem areContiguous_isometry_comp [Finite Y] [DecidableEq X] [DecidableEq Y]
    {i : X → Y} (hi : Isometry i) {k : ℕ} {r : ℝ} (θ : DegreeRipsInterleaving i k r)
    (s : ℝ≥0∞) :
    AreContiguous
      ((degreeRipsIsometryMap hi (s + 2 * ENNReal.ofReal r) k).comp (θ.simplicialMap s))
      (degreeRipsShift Y k (le_self_add : s ≤ s + 2 * ENNReal.ofReal r)) := by
  intro τ hτ
  have hle : s ≤ s + 2 * ENNReal.ofReal r := le_self_add
  have hτ_shift : τ ∈ degreeRipsComplex Y (s + 2 * ENNReal.ofReal r) k :=
    degreeRipsComplex_mono_scale hle k hτ
  have hiθ_shift :
      τ.image (fun y ↦ i (θ y)) ∈ degreeRipsComplex Y (s + 2 * ENNReal.ofReal r) k := by
    have hmap :=
      (degreeRipsIsometryMap hi (s + 2 * ENNReal.ofReal r) k).map_face
        ((θ.simplicialMap s).map_face hτ)
    rwa [Finset.image_image, coe_degreeRipsIsometryMap, coe_simplicialMap] at hmap
  rw [mem_degreeRipsComplex_iff] at hτ hτ_shift hiθ_shift ⊢
  have hmem : ∀ {w : Y},
      w ∈ τ.image ((degreeRipsIsometryMap hi (s + 2 * ENNReal.ofReal r) k).comp
          (θ.simplicialMap s)) ∪
        τ.image (degreeRipsShift Y k hle) →
      (∃ y ∈ τ, w = i (θ y)) ∨ w ∈ τ := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwL | hwR
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hwL
      exact Or.inl ⟨y, hy, by simp⟩
    · obtain ⟨y, hy, hfy⟩ := Finset.mem_image.mp hwR
      have hy' : (degreeRipsShift Y k hle) y = y :=
        congrFun (coe_degreeRipsShift Y k hle) y
      rw [hy'] at hfy
      rw [← hfy]
      exact Or.inr hy
  refine ⟨(hτ.1.image _).mono Finset.subset_union_left, fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  · rcases hmem hw with ⟨y, hy, rfl⟩ | hwτ
    · exact hiθ_shift.2.1 (i (θ y)) (Finset.mem_image_of_mem _ hy)
    · exact hτ_shift.2.1 w hwτ
  · have hed : ∀ y ∈ τ, edist y (i (θ y)) ≤ ENNReal.ofReal r := fun y hy ↦
      (θ.edist_lt (vertices_mono (degreeRipsComplex_mono_scale le_top k)
        (mem_vertices_of_mem hτ hy))).le
    rcases hmem hw₁ with ⟨y₁, hy₁, rfl⟩ | hw₁τ <;>
      rcases hmem hw₂ with ⟨y₂, hy₂, rfl⟩ | hw₂τ
    · exact hiθ_shift.2.2 _ (Finset.mem_image_of_mem _ hy₁) _ (Finset.mem_image_of_mem _ hy₂)
    · calc edist (i (θ y₁)) w₂
          ≤ edist (i (θ y₁)) y₁ + edist y₁ w₂ := edist_triangle _ _ _
        _ ≤ ENNReal.ofReal r + s := add_le_add
            (edist_comm y₁ (i (θ y₁)) ▸ hed y₁ hy₁) (hτ.2.2 y₁ hy₁ w₂ hw₂τ)
        _ = s + ENNReal.ofReal r := add_comm _ _
        _ ≤ s + (ENNReal.ofReal r + ENNReal.ofReal r) := add_le_add le_rfl le_self_add
        _ = s + 2 * ENNReal.ofReal r := by rw [two_mul]
    · calc edist w₁ (i (θ y₂))
          ≤ edist w₁ y₂ + edist y₂ (i (θ y₂)) := edist_triangle _ _ _
        _ ≤ s + ENNReal.ofReal r := add_le_add (hτ.2.2 w₁ hw₁τ y₂ hy₂) (hed y₂ hy₂)
        _ ≤ s + (ENNReal.ofReal r + ENNReal.ofReal r) := add_le_add le_rfl le_self_add
        _ = s + 2 * ENNReal.ofReal r := by rw [two_mul]
    · exact hτ_shift.2.2 w₁ hw₁τ w₂ hw₂τ

theorem mapPathComponent_comp_isometry [Finite X] [Finite Y] [DecidableEq X] [DecidableEq Y]
    {i : X → Y} (hi : Isometry i) {k : ℕ} {r : ℝ} (θ : DegreeRipsInterleaving i k r)
    (s : ℝ≥0∞) :
    SimplicialMap.mapPathComponent (θ.simplicialMap s) ∘
        SimplicialMap.mapPathComponent (degreeRipsIsometryMap hi s k) =
      SimplicialMap.mapPathComponent
        (degreeRipsShift X k (le_self_add : s ≤ s + 2 * ENNReal.ofReal r)) := by
  rw [← SimplicialMap.mapPathComponent_comp]
  exact AreContiguous.mapPathComponent_eq (θ.areContiguous_comp_isometry hi s)

theorem isometry_comp_mapPathComponent [Finite Y] [DecidableEq X] [DecidableEq Y]
    {i : X → Y} (hi : Isometry i) {k : ℕ} {r : ℝ} (θ : DegreeRipsInterleaving i k r)
    (s : ℝ≥0∞) :
    SimplicialMap.mapPathComponent (degreeRipsIsometryMap hi (s + 2 * ENNReal.ofReal r) k) ∘
        SimplicialMap.mapPathComponent (θ.simplicialMap s) =
      SimplicialMap.mapPathComponent
        (degreeRipsShift Y k (le_self_add : s ≤ s + 2 * ENNReal.ofReal r)) := by
  rw [← SimplicialMap.mapPathComponent_comp]
  exact AreContiguous.mapPathComponent_eq (θ.areContiguous_isometry_comp hi s)

end DegreeRipsInterleaving

private lemma exists_interleaving_vertex_choice [Finite X] [Finite Y] [Nonempty X]
    {i : X → Y} (hi : Isometry i) (k : ℕ) {r : ℝ}
    (hr : _root_.Metric.hausdorffEDist (Metric.distinctSubsetSet i k)
      (Metric.distinctSubsetSet (_root_.id : Y → Y) k) < ENNReal.ofReal r) (y : Y) :
    ∃ x : X,
      (y ∈ (degreeRipsComplex Y ⊤ k).vertices → edist y (i x) < ENNReal.ofReal r) ∧
      (∀ s : ℝ≥0∞, y ∈ (degreeRipsComplex Y s k).vertices →
        x ∈ (degreeRipsComplex X (s + 2 * ENNReal.ofReal r) k).vertices) := by
  classical
  by_cases hy_top : y ∈ (degreeRipsComplex Y ⊤ k).vertices
  · let S : Finset ℝ≥0∞ :=
      (Metric.extendedDistSet Y).filter fun s ↦ y ∈ (degreeRipsComplex Y s k).vertices
    have hS_ne : S.Nonempty := by
      refine ⟨Metric.discretizeScale Y ⊤, Finset.mem_filter.2
        ⟨Metric.discretizeScale_mem Y ⊤, ?_⟩⟩
      rwa [degreeRipsComplex_discretizeScale_eq]
    let s₀ : ℝ≥0∞ := S.min' hS_ne
    have hs₀_mem : s₀ ∈ S := Finset.min'_mem S hS_ne
    have hs₀_vert : y ∈ (degreeRipsComplex Y s₀ k).vertices := (Finset.mem_filter.1 hs₀_mem).2
    have hs₀_le : ∀ s : ℝ≥0∞, y ∈ (degreeRipsComplex Y s k).vertices → s₀ ≤ s := by
      intro s hys
      have hds : Metric.discretizeScale Y s ∈ S := Finset.mem_filter.2
        ⟨Metric.discretizeScale_mem Y s, by rwa [degreeRipsComplex_discretizeScale_eq]⟩
      exact (Finset.min'_le S _ hds).trans (Metric.discretizeScale_le Y s)
    rw [mem_vertices_degreeRipsComplex_iff] at hs₀_vert
    let N : Finset Y := (Set.toFinite {y' : Y | y' ≠ y ∧ edist y y' ≤ s₀}).toFinset
    have hN_card : k ≤ N.card := by
      rwa [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    obtain ⟨N', hN'sub, hN'card⟩ := Finset.exists_subset_card_eq hN_card
    have hy_notMem : y ∉ N' := fun hyN' ↦
      ((Set.Finite.mem_toFinset _).1 (hN'sub hyN')).1 rfl
    let B : Finset Y := insert y N'
    have hB_card : B.card = k + 1 := by
      rw [Finset.card_insert_of_notMem hy_notMem, hN'card]
    have hB_dist : ∀ y' ∈ B, edist y y' ≤ s₀ := by
      intro y' hy'
      rcases Finset.mem_insert.1 hy' with rfl | hy'N'
      · simp
      · exact ((Set.Finite.mem_toFinset _).1 (hN'sub hy'N')).2
    let KB : TopologicalSpace.NonemptyCompacts Y :=
      Metric.toDistinctSubset _root_.id B (Finset.card_pos.1 (by omega))
    have hB_mem : KB ∈ Metric.distinctSubsetSet (_root_.id : Y → Y) k :=
      Metric.toDistinctSubset_mem_distinctSubsetSet _root_.id B hB_card
    have hr' : _root_.Metric.hausdorffEDist (Metric.distinctSubsetSet (_root_.id : Y → Y) k)
        (Metric.distinctSubsetSet i k) < ENNReal.ofReal r := by
      rw [_root_.Metric.hausdorffEDist_comm]
      exact hr
    obtain ⟨KA, ⟨A, hAcard, hKA⟩, hdistAB⟩ :=
      _root_.Metric.exists_edist_lt_of_hausdorffEDist_lt hB_mem hr'
    have hdistAB' : _root_.Metric.hausdorffEDist (KA : Set Y) (KB : Set Y) < ENNReal.ofReal r := by
      change edist KA KB < ENNReal.ofReal r
      rw [edist_comm]
      exact hdistAB
    have hyB : y ∈ (KB : Set Y) := by
      rw [Metric.coe_toDistinctSubset]
      exact ⟨y, Finset.mem_insert_self y N', rfl⟩
    have hdistBA : _root_.Metric.hausdorffEDist (KB : Set Y) (KA : Set Y) < ENNReal.ofReal r := by
      rw [_root_.Metric.hausdorffEDist_comm]
      exact hdistAB'
    obtain ⟨w, hwKA, hyw⟩ := _root_.Metric.exists_edist_lt_of_hausdorffEDist_lt hyB hdistBA
    rw [hKA] at hwKA
    obtain ⟨x, hxA, rfl⟩ := hwKA
    refine ⟨x, fun _ ↦ hyw, fun s hys ↦ ?_⟩
    have hs₀s : s₀ ≤ s := hs₀_le s hys
    rw [mem_vertices_degreeRipsComplex_iff]
    have hsub : ↑(A.erase x) ⊆ {x' : X | x' ≠ x ∧ edist x x' ≤ s + 2 * ENNReal.ofReal r} := by
      intro x' hx'
      rw [Finset.mem_coe, Finset.mem_erase] at hx'
      refine ⟨hx'.1, ?_⟩
      have hix' : i x' ∈ (KA : Set Y) := by
        rw [hKA]
        exact ⟨x', hx'.2, rfl⟩
      obtain ⟨y', hy'B, hx'y'⟩ := _root_.Metric.exists_edist_lt_of_hausdorffEDist_lt hix' hdistAB'
      rw [Metric.coe_toDistinctSubset] at hy'B
      obtain ⟨y', hy'B, rfl⟩ := hy'B
      rw [Finset.mem_coe] at hy'B
      calc edist x x'
          = edist (i x) (i x') := (hi.edist_eq x x').symm
        _ ≤ edist (i x) y + edist y (i x') := edist_triangle _ _ _
        _ ≤ edist (i x) y + (edist y y' + edist y' (i x')) :=
            add_le_add le_rfl (edist_triangle y y' (i x'))
        _ ≤ ENNReal.ofReal r + (s₀ + ENNReal.ofReal r) := by
            refine add_le_add (edist_comm y (i x) ▸ hyw.le)
              (add_le_add (hB_dist y' hy'B) (edist_comm (i x') y' ▸ hx'y'.le))
        _ = s₀ + (ENNReal.ofReal r + ENNReal.ofReal r) := by abel
        _ ≤ s + 2 * ENNReal.ofReal r := by
            rw [two_mul]
            exact add_le_add hs₀s le_rfl
    have hcard_erase : (A.erase x).card = k := by
      rw [Finset.card_erase_of_mem hxA, hAcard]
      omega
    calc k
        = (↑(A.erase x) : Set X).ncard := by rw [Set.ncard_coe_finset, hcard_erase]
      _ ≤ {x' : X | x' ≠ x ∧ edist x x' ≤ s + 2 * ENNReal.ofReal r}.ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
  · refine ⟨Classical.arbitrary X, fun hy ↦ absurd hy hy_top, fun s hys ↦ ?_⟩
    exact absurd (vertices_mono (degreeRipsComplex_mono_scale le_top k) hys) hy_top

/-- **Degree Rips Hausdorff Interleaving Theorem**: given an isometric map $i : X \to Y$ of
nonempty finite metric spaces with $d_H(X^k_{\mathrm{dis}}, Y^k_{\mathrm{dis}}) < r$ in
`TopologicalSpace.NonemptyCompacts Y`, there exists a `DegreeRipsInterleaving i k r` map
$\theta : Y \to X$. -/
theorem exists_degreeRips_interleaving_of_hausdorffEDist_lt
    [Finite X] [Finite Y] [Nonempty X]
    {i : X → Y} (hi : Isometry i) (k : ℕ) {r : ℝ}
    (hr : _root_.Metric.hausdorffEDist (Metric.distinctSubsetSet i k)
      (Metric.distinctSubsetSet (_root_.id : Y → Y) k) < ENNReal.ofReal r) :
    Nonempty (DegreeRipsInterleaving i k r) := by
  classical
  have hchoice := fun y : Y ↦ exists_interleaving_vertex_choice hi k hr y
  choose θ hθ_dist hθ_vert using hchoice
  refine ⟨⟨θ, hθ_dist, fun s τ hτ ↦ ?_⟩⟩
  have hτ₀ : τ ∈ degreeRipsComplex Y s k := hτ
  rw [mem_degreeRipsComplex_iff] at hτ ⊢
  refine ⟨hτ.1.image θ, fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact (mem_vertices_degreeRipsComplex_iff X).1 (hθ_vert y s (mem_vertices_of_mem hτ₀ hy))
  · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hx₂
    have hy₁_top : y₁ ∈ (degreeRipsComplex Y ⊤ k).vertices :=
      vertices_mono (degreeRipsComplex_mono_scale le_top k) (mem_vertices_of_mem hτ₀ hy₁)
    have hy₂_top : y₂ ∈ (degreeRipsComplex Y ⊤ k).vertices :=
      vertices_mono (degreeRipsComplex_mono_scale le_top k) (mem_vertices_of_mem hτ₀ hy₂)
    calc edist (θ y₁) (θ y₂)
        = edist (i (θ y₁)) (i (θ y₂)) := (hi.edist_eq _ _).symm
      _ ≤ edist (i (θ y₁)) y₁ + edist y₁ (i (θ y₂)) := edist_triangle _ _ _
      _ ≤ edist (i (θ y₁)) y₁ + (edist y₁ y₂ + edist y₂ (i (θ y₂))) :=
          add_le_add le_rfl (edist_triangle y₁ y₂ (i (θ y₂)))
      _ ≤ ENNReal.ofReal r + (s + ENNReal.ofReal r) :=
          add_le_add (edist_comm y₁ (i (θ y₁)) ▸ (hθ_dist y₁ hy₁_top).le)
            (add_le_add (hτ.2.2 y₁ hy₁ y₂ hy₂) (hθ_dist y₂ hy₂_top).le)
      _ = s + 2 * ENNReal.ofReal r := by rw [two_mul]; abel

/-- Real Hausdorff distance variant of `exists_degreeRips_interleaving_of_hausdorffEDist_lt`
when $Y^k_{\mathrm{dis}} \ne \emptyset \to X^k_{\mathrm{dis}} \ne \emptyset$. -/
theorem exists_degreeRips_interleaving_of_hausdorffDist_lt
    [Finite X] [Finite Y] [Nonempty X]
    {i : X → Y} (hi : Isometry i) (k : ℕ) {r : ℝ} (hr₀ : 0 < r)
    (hne : (Metric.distinctSubsetSet (_root_.id : Y → Y) k).Nonempty →
      (Metric.distinctSubsetSet i k).Nonempty)
    (hr : _root_.Metric.hausdorffDist (Metric.distinctSubsetSet i k)
      (Metric.distinctSubsetSet (_root_.id : Y → Y) k) < r) :
    Nonempty (DegreeRipsInterleaving i k r) :=
  exists_degreeRips_interleaving_of_hausdorffEDist_lt hi k
    ((Metric.hausdorffEDist_distinctSubsetSet_lt_iff_hausdorffDist_lt hi hr₀ hne).2 hr)

end DegreeRipsInterleaving

end PreAbstractSimplicialComplex

end PaperLib

