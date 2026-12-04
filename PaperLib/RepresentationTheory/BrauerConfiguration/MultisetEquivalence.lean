module

public import PaperLib.RepresentationTheory.BrauerConfiguration.Basic

/-!
# Labeled-Multiset Brauer Configurations and Ribbon-Angle Equivalence

This module formalizes Green–Schroll's labeled-multiset presentation of a Brauer configuration
$M = (\Gamma_0, \Gamma_1, \mathrm{occ}, \tau, \mathfrak{m})$ (`MultisetBrauerConfiguration`), its
`Prop`-valued mixin classes (`IsMultiplicityFree`, `IsNondegenerate`, `IsBrauerGraph`), the
bidirectional combinatorial equivalence with `BrauerConfiguration` (`toBrauerConfiguration`,
`toMultisetBrauerConfiguration`), and concrete finite realizations.

## Main declarations

- `MultisetBrauerConfiguration`, `MultisetBrauerConfiguration.HalfEdge`,
  `MultisetBrauerConfiguration.edgePolygon`, `MultisetBrauerConfiguration.edgeVertex`,
  `MultisetBrauerConfiguration.vertexFiber`, `MultisetBrauerConfiguration.polygonMultiset`:
  labeled-multiset Brauer configuration on $(\Gamma_0, \Gamma_1)$, total half-edge type, incidence
  projections, vertex fibers, and polygon vertex multisets.
- `MultisetBrauerConfiguration.IsTruncated`, `MultisetBrauerConfiguration.IsMultiplicityFree`,
  `MultisetBrauerConfiguration.IsNondegenerate`,
  `MultisetBrauerConfiguration.isNondegenerate_of_forall_not_isTruncated`,
  `MultisetBrauerConfiguration.IsBrauerGraph`: truncated vertex predicate and `Prop`-valued mixin
  classes.
- `MultisetBrauerConfiguration.toBrauerConfiguration`, `MultisetBrauerConfiguration.vertexEquiv`,
  `MultisetBrauerConfiguration.polygonEquiv`,
  `MultisetBrauerConfiguration.toBrauerConfiguration_occ`,
  `MultisetBrauerConfiguration.toBrauerConfiguration_valency`,
  `MultisetBrauerConfiguration.toBrauerConfiguration_polygonSize`,
  `MultisetBrauerConfiguration.isTruncated_toBrauerConfiguration_iff`,
  `MultisetBrauerConfiguration.not_isTruncated_iff_two_le`,
  `MultisetBrauerConfiguration.isMultiplicityFree_toBrauerConfiguration_iff`,
  `MultisetBrauerConfiguration.isNondegenerate_toBrauerConfiguration_iff`,
  `MultisetBrauerConfiguration.isBrauerGraph_toBrauerConfiguration_iff`: conversion from
  `MultisetBrauerConfiguration` to `BrauerConfiguration` preserving all invariants.
- `BrauerConfiguration.occFinEquiv`, `BrauerConfiguration.halfEdgeSigmaEquiv`,
  `BrauerConfiguration.toMultisetBrauerConfiguration`,
  `BrauerConfiguration.polygonMultiset_toMultisetBrauerConfiguration`,
  `BrauerConfiguration.isTruncated_toMultisetBrauerConfiguration_iff`,
  `BrauerConfiguration.isMultiplicityFree_toMultisetBrauerConfiguration_iff`,
  `BrauerConfiguration.isNondegenerate_toMultisetBrauerConfiguration_iff`,
  `BrauerConfiguration.isBrauerGraph_toMultisetBrauerConfiguration_iff`: converse conversion from
  finite `BrauerConfiguration` to `MultisetBrauerConfiguration` preserving all invariants.
- `MultisetBrauerConfiguration.loopMultisetBrauerConfig`,
  `MultisetBrauerConfiguration.allTruncatedEdgeMultisetBrauerConfig`,
  `MultisetBrauerConfiguration.triangleMultisetBrauerConfig`,
  `MultisetBrauerConfiguration.intervalMultisetBrauerConfig`,
  `MultisetBrauerConfiguration.doubleEdgeMultisetBrauerGraph`: concrete realizations on finite
  vertex and polygon carriers.
-/

@[expose] public section

section MultisetBrauerConfigurationFoundations

/-- A *labeled-multiset Brauer configuration*
$M = (\Gamma_0, \Gamma_1, \mathrm{occ}, \tau, \mathfrak{m})$ in the sense of Green–Schroll on a
vertex type $\Gamma_0$ and a polygon label type $\Gamma_1$: `occ V u` counts occurrences of vertex
$u$ in polygon $V$ (indexing half-edges by `Fin (occ V u)`), `cyclicPerm` encodes the cyclic
ordering $\tau$ around each vertex on `Σ V : Γ₁, Σ u : Γ₀, Fin (occ V u)`, and `mult` assigns a
positive multiplicity $\mathfrak{m}(u) \ge 1$ to each vertex. Nondegeneracy, multiplicity-freeness,
and the Brauer graph condition are expressed via `Prop`-valued mixin classes. -/
@[ext]
structure MultisetBrauerConfiguration (Γ₀ Γ₁ : Type*) where
  /-- Occurrence multiplicity of vertex $u \in \Gamma_0$ in polygon $V \in \Gamma_1$. -/
  occ : Γ₁ → Γ₀ → ℕ
  /-- Permutation $\tau$ encoding the cyclic ordering around each vertex $u \in \Gamma_0$. -/
  cyclicPerm : Equiv.Perm (Σ V : Γ₁, Σ u : Γ₀, Fin (occ V u))
  /-- Vertex multiplicity map $\mathfrak{m} : \Gamma_0 \to \mathbb{N}$. -/
  mult : Γ₀ → ℕ
  /-- Vertex non-emptiness: $\Gamma_0$ has at least one vertex. -/
  nonempty_vertex : Nonempty Γ₀
  /-- Polygon non-emptiness: $\Gamma_1$ has at least one polygon label. -/
  nonempty_polygon : Nonempty Γ₁
  /-- Multiplicity positivity: every vertex $u \in \Gamma_0$ satisfies $\mathfrak{m}(u) \ge 1$. -/
  mult_pos : ∀ u : Γ₀, 0 < mult u
  /-- Non-isolated vertices: every vertex $u \in \Gamma_0$ occurs in at least one polygon. -/
  exists_occ_pos : ∀ u : Γ₀, ∃ V : Γ₁, 0 < occ V u
  /-- Polygon size $\ge 2$: every polygon $V \in \Gamma_1$ has at least two distinct half-edges. -/
  exists_ne_polygon_halfEdge : ∀ V : Γ₁, ∃ e₁ e₂ : Σ u : Γ₀, Fin (occ V u), e₁ ≠ e₂
  /-- Fiber preservation: `cyclicPerm` preserves the incident vertex in $\Gamma_0$. -/
  edgeVertex_cyclicPerm : ∀ e : Σ V : Γ₁, Σ u : Γ₀, Fin (occ V u), (cyclicPerm e).2.1 = e.2.1
  /-- Single-cycle vertex action: `cyclicPerm` acts as a single cycle on each vertex fiber. -/
  isCycleOn_vertexFiber : ∀ u : Γ₀, cyclicPerm.IsCycleOn {e | e.2.1 = u}

namespace MultisetBrauerConfiguration

/-- Projection of `MultisetBrauerConfiguration.occ` on a constructor application. -/
@[simp] lemma mk_occ {Γ₀ Γ₁ : Type*} (occ : Γ₁ → Γ₀ → ℕ)
    (cyclicPerm : Equiv.Perm (Σ V : Γ₁, Σ u : Γ₀, Fin (occ V u))) (mult : Γ₀ → ℕ) (hv hp hm hocc)
    (hne : ∀ V : Γ₁, ∃ e₁ e₂ : Σ u : Γ₀, Fin (occ V u), e₁ ≠ e₂) (hvert hcyc) :
    (MultisetBrauerConfiguration.mk occ cyclicPerm mult hv hp hm hocc hne hvert hcyc).occ = occ :=
  rfl

/-- Projection of `MultisetBrauerConfiguration.cyclicPerm` on a constructor application. -/
@[simp] lemma mk_cyclicPerm {Γ₀ Γ₁ : Type*} (occ : Γ₁ → Γ₀ → ℕ)
    (cyclicPerm : Equiv.Perm (Σ V : Γ₁, Σ u : Γ₀, Fin (occ V u))) (mult : Γ₀ → ℕ) (hv hp hm hocc)
    (hne : ∀ V : Γ₁, ∃ e₁ e₂ : Σ u : Γ₀, Fin (occ V u), e₁ ≠ e₂) (hvert hcyc) :
    (MultisetBrauerConfiguration.mk occ cyclicPerm mult hv hp hm hocc hne hvert hcyc).cyclicPerm =
      cyclicPerm := rfl

/-- Projection of `MultisetBrauerConfiguration.mult` on a constructor application. -/
@[simp] lemma mk_mult {Γ₀ Γ₁ : Type*} (occ : Γ₁ → Γ₀ → ℕ)
    (cyclicPerm : Equiv.Perm (Σ V : Γ₁, Σ u : Γ₀, Fin (occ V u))) (mult : Γ₀ → ℕ) (hv hp hm hocc)
    (hne : ∀ V : Γ₁, ∃ e₁ e₂ : Σ u : Γ₀, Fin (occ V u), e₁ ≠ e₂) (hvert hcyc) :
    (MultisetBrauerConfiguration.mk occ cyclicPerm mult hv hp hm hocc hne hvert hcyc).mult =
      mult := rfl

variable {Γ₀ Γ₁ : Type*}

/-- Total half-edge type $\mathcal{H}(M) = \Sigma_{V \in \Gamma_1} \Sigma_{u \in \Gamma_0}
\mathrm{Fin}(\mathrm{occ}(V, u))$ of a labeled-multiset Brauer configuration $M$. -/
abbrev HalfEdge (M : MultisetBrauerConfiguration Γ₀ Γ₁) : Type _ :=
  Σ V : Γ₁, Σ u : Γ₀, Fin (M.occ V u)

/-- Definitional unfolding of `MultisetBrauerConfiguration.HalfEdge`. -/
lemma halfEdge_def (M : MultisetBrauerConfiguration Γ₀ Γ₁) :
    M.HalfEdge = (Σ V : Γ₁, Σ u : Γ₀, Fin (M.occ V u)) := rfl

/-- Polygon label projection $\pi_{\Gamma_1} : \mathcal{H}(M) \to \Gamma_1$. -/
def edgePolygon (M : MultisetBrauerConfiguration Γ₀ Γ₁) (e : M.HalfEdge) : Γ₁ := e.1

/-- Evaluation of `MultisetBrauerConfiguration.edgePolygon` on a half-edge $e$. -/
@[simp, grind =] lemma edgePolygon_apply (M : MultisetBrauerConfiguration Γ₀ Γ₁) (e : M.HalfEdge) :
    M.edgePolygon e = e.1 := rfl

/-- Definitional unfolding of `MultisetBrauerConfiguration.edgePolygon`. -/
lemma edgePolygon_def (M : MultisetBrauerConfiguration Γ₀ Γ₁) : M.edgePolygon = fun e ↦ e.1 := rfl

/-- Incident vertex projection $\pi_{\Gamma_0} : \mathcal{H}(M) \to \Gamma_0$. -/
def edgeVertex (M : MultisetBrauerConfiguration Γ₀ Γ₁) (e : M.HalfEdge) : Γ₀ := e.2.1

/-- Evaluation of `MultisetBrauerConfiguration.edgeVertex` on a half-edge $e$. -/
@[simp, grind =] lemma edgeVertex_apply (M : MultisetBrauerConfiguration Γ₀ Γ₁) (e : M.HalfEdge) :
    M.edgeVertex e = e.2.1 := rfl

/-- Definitional unfolding of `MultisetBrauerConfiguration.edgeVertex`. -/
lemma edgeVertex_def (M : MultisetBrauerConfiguration Γ₀ Γ₁) : M.edgeVertex = fun e ↦ e.2.1 := rfl

/-- `MultisetBrauerConfiguration.cyclicPerm` preserves `MultisetBrauerConfiguration.edgeVertex`. -/
theorem edgeVertex_cyclicPerm_apply (M : MultisetBrauerConfiguration Γ₀ Γ₁) (e : M.HalfEdge) :
    M.edgeVertex (M.cyclicPerm e) = M.edgeVertex e := M.edgeVertex_cyclicPerm e

/-- Set of half-edges in $\mathcal{H}(M)$ incident to a vertex $u \in \Gamma_0$. -/
def vertexFiber (M : MultisetBrauerConfiguration Γ₀ Γ₁) (u : Γ₀) : Set M.HalfEdge :=
  {e : M.HalfEdge | M.edgeVertex e = u}

/-- Membership characterization for `MultisetBrauerConfiguration.vertexFiber`. -/
@[simp, grind =] lemma mem_vertexFiber_iff (M : MultisetBrauerConfiguration Γ₀ Γ₁) {u : Γ₀}
    {e : M.HalfEdge} : e ∈ M.vertexFiber u ↔ M.edgeVertex e = u := Iff.rfl

/-- Definitional unfolding of `MultisetBrauerConfiguration.vertexFiber`. -/
lemma vertexFiber_def (M : MultisetBrauerConfiguration Γ₀ Γ₁) (u : Γ₀) :
    M.vertexFiber u = {e : M.HalfEdge | M.edgeVertex e = u} := rfl

/-- Every vertex $u \in \Gamma_0$ is the incident vertex of some $e \in \mathcal{H}(M)$. -/
theorem exists_edgeVertex_eq (M : MultisetBrauerConfiguration Γ₀ Γ₁) (u : Γ₀) :
    ∃ e : M.HalfEdge, M.edgeVertex e = u :=
  let ⟨V, hV⟩ := M.exists_occ_pos u; ⟨⟨V, ⟨u, ⟨0, hV⟩⟩⟩, rfl⟩

/-- Every polygon $V \in \Gamma_1$ is the polygon label of some half-edge $e \in \mathcal{H}(M)$. -/
theorem exists_edgePolygon_eq (M : MultisetBrauerConfiguration Γ₀ Γ₁) (V : Γ₁) :
    ∃ e : M.HalfEdge, M.edgePolygon e = V :=
  let ⟨e₁, _, _⟩ := M.exists_ne_polygon_halfEdge V; ⟨⟨V, e₁⟩, rfl⟩

/-- The total half-edge type $\mathcal{H}(M)$ of any $M$ is non-empty. -/
theorem halfEdge_nonempty (M : MultisetBrauerConfiguration Γ₀ Γ₁) : Nonempty M.HalfEdge :=
  let ⟨u₀⟩ := M.nonempty_vertex; let ⟨e₀, _⟩ := M.exists_edgeVertex_eq u₀; ⟨e₀⟩

/-- Two half-edges in $\mathcal{H}(M)$ lie in the same `cyclicPerm`-cycle iff they share the same
incident vertex in $\Gamma_0$. -/
theorem sameCycle_iff_edgeVertex_eq (M : MultisetBrauerConfiguration Γ₀ Γ₁) {e₁ e₂ : M.HalfEdge} :
    M.cyclicPerm.SameCycle e₁ e₂ ↔ M.edgeVertex e₁ = M.edgeVertex e₂ := by
  refine ⟨?_, fun hv ↦ (M.isCycleOn_vertexFiber (M.edgeVertex e₁)).2 rfl hv.symm⟩
  rintro ⟨z, rfl⟩
  have hpow : ∀ (n : ℕ) (x : M.HalfEdge), M.edgeVertex ((M.cyclicPerm ^ n) x) = M.edgeVertex x := by
    intro n; induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, M.edgeVertex_cyclicPerm_apply, ih]
  rcases z with n | n
  · exact (hpow n e₁).symm
  · rw [zpow_negSucc]; let τ := M.cyclicPerm ^ (n + 1); have h' := hpow (n + 1) (τ.symm e₁)
    change M.edgeVertex (τ (τ.symm e₁)) = _ at h'; rwa [Equiv.apply_symm_apply] at h'

/-- Convert a labeled-multiset Brauer configuration $M$ on $(\Gamma_0, \Gamma_1)$ into its canonical
ribbon-angle `BrauerConfiguration M.HalfEdge` on $\mathcal{H}(M)$. -/
def toBrauerConfiguration (M : MultisetBrauerConfiguration Γ₀ Γ₁) :
    BrauerConfiguration M.HalfEdge where
  σ := M.cyclicPerm
  ψ := Setoid.ker M.edgePolygon
  m := Quotient.lift (fun e : M.HalfEdge ↦ M.mult (M.edgeVertex e))
    fun _ _ hsc ↦ congr_arg M.mult (M.sameCycle_iff_edgeVertex_eq.mp hsc)
  nonempty_angle := M.halfEdge_nonempty
  m_pos w := by obtain ⟨e, rfl⟩ := Quotient.mk_surjective w; exact M.mult_pos (M.edgeVertex e)
  exists_ne_ψ e := by
    rcases e with ⟨V, y⟩; obtain ⟨x₁, x₂, hne⟩ := M.exists_ne_polygon_halfEdge V
    by_cases hx₁ : x₁ = y
    · refine ⟨⟨V, x₂⟩, fun hc ↦ hne (hx₁.trans ?_), rfl⟩; injection hc with _ h2; exact h2.symm
    · refine ⟨⟨V, x₁⟩, fun hc ↦ hx₁ ?_, rfl⟩; injection hc

/-- Vertex permutation projection of `M.toBrauerConfiguration`. -/
@[simp, grind =] lemma toBrauerConfiguration_σ (M : MultisetBrauerConfiguration Γ₀ Γ₁) :
    M.toBrauerConfiguration.σ = M.cyclicPerm := rfl

/-- Polygon partition projection of `M.toBrauerConfiguration`. -/
@[simp, grind =] lemma toBrauerConfiguration_ψ (M : MultisetBrauerConfiguration Γ₀ Γ₁) :
    M.toBrauerConfiguration.ψ = Setoid.ker M.edgePolygon := rfl

/-- Evaluating `M.toBrauerConfiguration.m` at `s e` recovers `M.mult (M.edgeVertex e)`. -/
@[simp, grind =] theorem toBrauerConfiguration_m_s (M : MultisetBrauerConfiguration Γ₀ Γ₁)
    (e : M.HalfEdge) : M.toBrauerConfiguration.m (M.toBrauerConfiguration.s e) =
      M.mult (M.edgeVertex e) := rfl

/-- Definitional unfolding of `MultisetBrauerConfiguration.toBrauerConfiguration`. -/
lemma toBrauerConfiguration_def (M : MultisetBrauerConfiguration Γ₀ Γ₁) :
    M.toBrauerConfiguration =
      { σ := M.cyclicPerm, ψ := Setoid.ker M.edgePolygon
        m := Quotient.lift (fun e : M.HalfEdge ↦ M.mult (M.edgeVertex e)) fun _ _ hsc ↦
          congr_arg M.mult (M.sameCycle_iff_edgeVertex_eq.mp hsc)
        nonempty_angle := M.halfEdge_nonempty, m_pos := M.toBrauerConfiguration.m_pos
        exists_ne_ψ := M.toBrauerConfiguration.exists_ne_ψ } := rfl

/-- Canonical bijection between `M.toBrauerConfiguration.Vertex` and $\Gamma_0$. -/
noncomputable def vertexEquiv (M : MultisetBrauerConfiguration Γ₀ Γ₁) :
    M.toBrauerConfiguration.Vertex ≃ Γ₀ where
  toFun := Quotient.lift M.edgeVertex fun _ _ hsc ↦ M.sameCycle_iff_edgeVertex_eq.mp hsc
  invFun u := M.toBrauerConfiguration.s (M.exists_edgeVertex_eq u).choose
  left_inv w := by
    obtain ⟨e, rfl⟩ := M.toBrauerConfiguration.s_surjective w
    exact (M.toBrauerConfiguration.s_eq_iff).mpr
      (M.sameCycle_iff_edgeVertex_eq.mpr (M.exists_edgeVertex_eq (M.edgeVertex e)).choose_spec)
  right_inv u := (M.exists_edgeVertex_eq u).choose_spec

/-- Evaluation of `MultisetBrauerConfiguration.vertexEquiv` on the vertex orbit `s e`. -/
@[simp, grind =] lemma vertexEquiv_s (M : MultisetBrauerConfiguration Γ₀ Γ₁) (e : M.HalfEdge) :
    M.vertexEquiv (M.toBrauerConfiguration.s e) = M.edgeVertex e := rfl

/-- Applying `M.vertexEquiv.symm` to `M.edgeVertex e` recovers `M.toBrauerConfiguration.s e`. -/
lemma vertexEquiv_symm_edgeVertex (M : MultisetBrauerConfiguration Γ₀ Γ₁) (e : M.HalfEdge) :
    M.vertexEquiv.symm (M.edgeVertex e) = M.toBrauerConfiguration.s e :=
  M.vertexEquiv.injective (by simp)

/-- Vertex multiplicity of `M.toBrauerConfiguration` transports to `M.mult` across `vertexEquiv`. -/
@[simp, grind =] theorem toBrauerConfiguration_m_vertexEquiv_symm
    (M : MultisetBrauerConfiguration Γ₀ Γ₁) (u : Γ₀) :
    M.toBrauerConfiguration.m (M.vertexEquiv.symm u) = M.mult u := by
  obtain ⟨e, rfl⟩ := M.exists_edgeVertex_eq u
  rw [M.vertexEquiv_symm_edgeVertex, M.toBrauerConfiguration_m_s]

/-- Definitional unfolding of `MultisetBrauerConfiguration.vertexEquiv`. -/
lemma vertexEquiv_def (M : MultisetBrauerConfiguration Γ₀ Γ₁) : M.vertexEquiv =
    { toFun := Quotient.lift M.edgeVertex fun _ _ hsc ↦ M.sameCycle_iff_edgeVertex_eq.mp hsc
      invFun := fun u ↦ M.toBrauerConfiguration.s (M.exists_edgeVertex_eq u).choose
      left_inv := M.vertexEquiv.left_inv, right_inv := M.vertexEquiv.right_inv } := rfl

/-- Canonical bijection between `M.toBrauerConfiguration.Polygon` and $\Gamma_1$. -/
noncomputable def polygonEquiv (M : MultisetBrauerConfiguration Γ₀ Γ₁) :
    M.toBrauerConfiguration.Polygon ≃ Γ₁ where
  toFun := Quotient.lift M.edgePolygon fun _ _ hp ↦ hp
  invFun V := M.toBrauerConfiguration.polygonOf (M.exists_edgePolygon_eq V).choose
  left_inv U := by
    obtain ⟨e, rfl⟩ := M.toBrauerConfiguration.exists_polygonOf_eq U
    exact (M.toBrauerConfiguration.polygonOf_eq_iff).mpr
      (M.exists_edgePolygon_eq (M.edgePolygon e)).choose_spec
  right_inv V := (M.exists_edgePolygon_eq V).choose_spec

/-- Evaluation of `MultisetBrauerConfiguration.polygonEquiv` on the polygon `polygonOf e`. -/
@[simp, grind =] lemma polygonEquiv_polygonOf (M : MultisetBrauerConfiguration Γ₀ Γ₁)
    (e : M.HalfEdge) : M.polygonEquiv (M.toBrauerConfiguration.polygonOf e) = M.edgePolygon e := rfl

/-- Applying `M.polygonEquiv.symm` to `M.edgePolygon e` recovers
`M.toBrauerConfiguration.polygonOf e`. -/
lemma polygonEquiv_symm_edgePolygon (M : MultisetBrauerConfiguration Γ₀ Γ₁) (e : M.HalfEdge) :
    M.polygonEquiv.symm (M.edgePolygon e) = M.toBrauerConfiguration.polygonOf e :=
  M.polygonEquiv.injective (by simp)

/-- Definitional unfolding of `MultisetBrauerConfiguration.polygonEquiv`. -/
lemma polygonEquiv_def (M : MultisetBrauerConfiguration Γ₀ Γ₁) : M.polygonEquiv =
    { toFun := Quotient.lift M.edgePolygon fun _ _ hp ↦ hp
      invFun := fun V ↦ M.toBrauerConfiguration.polygonOf (M.exists_edgePolygon_eq V).choose
      left_inv := M.polygonEquiv.left_inv, right_inv := M.polygonEquiv.right_inv } := rfl

/-- A vertex $u \in \Gamma_0$ of $M$ is *truncated* if $\mathfrak{m}(u) = 1$ and `M.vertexFiber u`
is a subsingleton. -/
def IsTruncated (M : MultisetBrauerConfiguration Γ₀ Γ₁) (u : Γ₀) : Prop :=
  M.mult u = 1 ∧ (M.vertexFiber u).Subsingleton

/-- Unpacking characterization of `MultisetBrauerConfiguration.IsTruncated`. -/
@[simp, grind =] lemma isTruncated_iff (M : MultisetBrauerConfiguration Γ₀ Γ₁) (u : Γ₀) :
    M.IsTruncated u ↔ M.mult u = 1 ∧ (M.vertexFiber u).Subsingleton := Iff.rfl

/-- A vertex $w$ of `M.toBrauerConfiguration` is truncated iff `M.vertexEquiv w` is truncated. -/
theorem isTruncated_toBrauerConfiguration_iff (M : MultisetBrauerConfiguration Γ₀ Γ₁)
    (w : M.toBrauerConfiguration.Vertex) :
    M.toBrauerConfiguration.IsTruncated w ↔ M.IsTruncated (M.vertexEquiv w) := by
  obtain ⟨e, rfl⟩ := M.toBrauerConfiguration.s_surjective w
  rw [BrauerConfiguration.isTruncated_iff_eq_one_and_eq_one, isTruncated_iff,
    M.toBrauerConfiguration_m_s, M.vertexEquiv_s]
  refine and_congr_right fun hm ↦ ⟨fun hv x hx y hy ↦ ?_, fun hsub ↦ ?_⟩
  · have ht := (M.toBrauerConfiguration.isTruncated_iff_eq_one_and_eq_one
        (M.toBrauerConfiguration.s e)).mpr ⟨hm, hv⟩
    have h_eq : ∀ {z}, z ∈ M.vertexFiber (M.edgeVertex e) → z = e := fun hz ↦
      ((M.toBrauerConfiguration.s_eq_iff_eq_of_isTruncated ht).mp
        ((M.toBrauerConfiguration.s_eq_iff).mpr (M.sameCycle_iff_edgeVertex_eq.mpr hz.symm))).symm
    exact (h_eq hx).trans (h_eq hy).symm
  · have hfix : M.toBrauerConfiguration.σ e = e := hsub (M.edgeVertex_cyclicPerm_apply e) rfl
    exact Nat.eq_one_of_dvd_one
      ((M.toBrauerConfiguration.σ_pow_apply_eq_self_iff e 1).mp (by simpa using hfix))

/-- A labeled-multiset Brauer configuration $M$ is *multiplicity-free* if $\mathfrak{m}(u) = 1$ for
every vertex $u \in \Gamma_0$. -/
class IsMultiplicityFree (M : MultisetBrauerConfiguration Γ₀ Γ₁) : Prop where
  /-- Every vertex in $\Gamma_0$ has multiplicity $1$. -/
  mult_eq_one : ∀ u : Γ₀, M.mult u = 1

/-- Unpacking characterization of `MultisetBrauerConfiguration.IsMultiplicityFree`. -/
theorem isMultiplicityFree_iff (M : MultisetBrauerConfiguration Γ₀ Γ₁) :
    M.IsMultiplicityFree ↔ ∀ u : Γ₀, M.mult u = 1 := ⟨fun h ↦ h.mult_eq_one, fun h ↦ ⟨h⟩⟩

/-- Explicit-parameter projection extracting $\mathfrak{m}(u) = 1$ from `[M.IsMultiplicityFree]`. -/
theorem mult_eq_one_of_isMultiplicityFree (M : MultisetBrauerConfiguration Γ₀ Γ₁)
    [h : M.IsMultiplicityFree] (u : Γ₀) : M.mult u = 1 := h.mult_eq_one u

/-- `M.toBrauerConfiguration` is multiplicity-free if and only if $M$ is multiplicity-free. -/
theorem isMultiplicityFree_toBrauerConfiguration_iff (M : MultisetBrauerConfiguration Γ₀ Γ₁) :
    M.toBrauerConfiguration.IsMultiplicityFree ↔ M.IsMultiplicityFree := by
  rw [BrauerConfiguration.isMultiplicityFree_iff, isMultiplicityFree_iff]
  refine ⟨fun h u ↦ ?_, fun h w ↦ ?_⟩
  · obtain ⟨e, rfl⟩ := M.exists_edgeVertex_eq u
    exact (M.toBrauerConfiguration_m_s e).symm.trans (h (M.toBrauerConfiguration.s e))
  · obtain ⟨e, rfl⟩ := M.toBrauerConfiguration.s_surjective w
    exact (M.toBrauerConfiguration_m_s e).trans (h (M.edgeVertex e))

/-- Typeclass propagation of `IsMultiplicityFree` along `toBrauerConfiguration`. -/
instance instIsMultiplicityFreeToBrauerConfiguration (M : MultisetBrauerConfiguration Γ₀ Γ₁)
    [M.IsMultiplicityFree] : M.toBrauerConfiguration.IsMultiplicityFree :=
  (M.isMultiplicityFree_toBrauerConfiguration_iff).mpr inferInstance

/-- A labeled-multiset Brauer configuration $M$ is *nondegenerate* if every polygon $V \in \Gamma_1$
contains at least one non-truncated vertex $u \in \Gamma_0$ with $\mathrm{occ}(V, u) > 0$. -/
class IsNondegenerate (M : MultisetBrauerConfiguration Γ₀ Γ₁) : Prop where
  /-- Every polygon contains a positive-multiplicity occurrence of a non-truncated vertex. -/
  exists_not_isTruncated : ∀ V : Γ₁, ∃ u : Γ₀, 0 < M.occ V u ∧ ¬ M.IsTruncated u

/-- Unpacking characterization of `MultisetBrauerConfiguration.IsNondegenerate`. -/
theorem isNondegenerate_iff (M : MultisetBrauerConfiguration Γ₀ Γ₁) :
    M.IsNondegenerate ↔ ∀ V : Γ₁, ∃ u : Γ₀, 0 < M.occ V u ∧ ¬ M.IsTruncated u :=
  ⟨fun h ↦ h.exists_not_isTruncated, fun h ↦ ⟨h⟩⟩

/-- Explicit-parameter projection extracting a non-truncated vertex in $V$ from
`[M.IsNondegenerate]`. -/
theorem exists_not_isTruncated_of_isNondegenerate (M : MultisetBrauerConfiguration Γ₀ Γ₁)
    [h : M.IsNondegenerate] (V : Γ₁) : ∃ u : Γ₀, 0 < M.occ V u ∧ ¬ M.IsTruncated u :=
  h.exists_not_isTruncated V

/-- Any labeled-multiset Brauer configuration with no truncated vertices is nondegenerate. -/
theorem isNondegenerate_of_forall_not_isTruncated (M : MultisetBrauerConfiguration Γ₀ Γ₁)
    (hnt : ∀ u : Γ₀, ¬ M.IsTruncated u) : M.IsNondegenerate :=
  ⟨fun V ↦
    let ⟨⟨u, i⟩, _, _⟩ := M.exists_ne_polygon_halfEdge V
    ⟨u, i.pos, hnt u⟩⟩

/-- `M.toBrauerConfiguration` is nondegenerate if and only if $M$ is nondegenerate. -/
theorem isNondegenerate_toBrauerConfiguration_iff (M : MultisetBrauerConfiguration Γ₀ Γ₁) :
    M.toBrauerConfiguration.IsNondegenerate ↔ M.IsNondegenerate := by
  rw [BrauerConfiguration.isNondegenerate_iff, isNondegenerate_iff]
  refine ⟨fun h V ↦ ?_, fun h U ↦ ?_⟩
  · obtain ⟨⟨V', ⟨u, i⟩⟩, hp, hnt⟩ := h (M.polygonEquiv.symm V)
    have hV : V' = V := by simpa using congr_arg M.polygonEquiv hp
    subst hV; exact ⟨u, i.pos, (M.isTruncated_toBrauerConfiguration_iff _).not.mp hnt⟩
  · obtain ⟨u, hocc, hnt⟩ := h (M.polygonEquiv U)
    exact ⟨⟨M.polygonEquiv U, ⟨u, ⟨0, hocc⟩⟩⟩, M.polygonEquiv.injective (by simp),
      (M.isTruncated_toBrauerConfiguration_iff _).not.mpr hnt⟩

/-- Typeclass propagation of `IsNondegenerate` along `toBrauerConfiguration`. -/
instance instIsNondegenerateToBrauerConfiguration (M : MultisetBrauerConfiguration Γ₀ Γ₁)
    [M.IsNondegenerate] : M.toBrauerConfiguration.IsNondegenerate :=
  (M.isNondegenerate_toBrauerConfiguration_iff).mpr inferInstance


section PolygonMultisetAPI

variable {Γ₀ Γ₁ : Type*} [Fintype Γ₀]

/-- Labeled multiset of vertices in polygon $V \in \Gamma_1$, repeating each $u \in \Gamma_0$
`M.occ V u` times. -/
def polygonMultiset (M : MultisetBrauerConfiguration Γ₀ Γ₁) (V : Γ₁) : Multiset Γ₀ :=
  Finset.univ.val.bind fun u ↦ Multiset.replicate (M.occ V u) u

/-- Definitional unfolding of `MultisetBrauerConfiguration.polygonMultiset`. -/
lemma polygonMultiset_def (M : MultisetBrauerConfiguration Γ₀ Γ₁) (V : Γ₁) :
    M.polygonMultiset V = Finset.univ.val.bind fun u ↦ Multiset.replicate (M.occ V u) u := rfl

/-- Multiplicity (`Multiset.count`) of $u \in \Gamma_0$ in `M.polygonMultiset V` equals
`M.occ V u`. -/
@[simp, grind =] theorem count_polygonMultiset [DecidableEq Γ₀]
    (M : MultisetBrauerConfiguration Γ₀ Γ₁) (V : Γ₁) (u : Γ₀) :
    (M.polygonMultiset V).count u = M.occ V u := by
  rw [polygonMultiset_def, Multiset.count_bind]
  have hsum : (Finset.univ.val.map fun x ↦ (Multiset.replicate (M.occ V x) x).count u).sum =
      ∑ x : Γ₀, (Multiset.replicate (M.occ V x) x).count u := rfl
  rw [hsum, Finset.sum_eq_single u (fun x _ hxu ↦ by
    rw [Multiset.count_replicate, ite_eq_right_iff.mpr fun h ↦ absurd h hxu])
    (fun hnot ↦ absurd (Finset.mem_univ u) hnot)]
  exact Multiset.count_replicate_self u (M.occ V u)

/-- Cardinality of `M.polygonMultiset V` equals $\sum_{u \in \Gamma_0} \mathrm{occ}(V, u)$. -/
@[simp, grind =] theorem card_polygonMultiset (M : MultisetBrauerConfiguration Γ₀ Γ₁) (V : Γ₁) :
    (M.polygonMultiset V).card = ∑ u : Γ₀, M.occ V u := by
  rw [polygonMultiset_def, Multiset.card_bind]
  exact Finset.sum_congr rfl fun u _ ↦ Multiset.card_replicate (M.occ V u) u

/-- On finite $\Gamma_0$, every polygon $V \in \Gamma_1$ satisfies
$\sum_{u \in \Gamma_0} \mathrm{occ}(V, u) \ge 2$. -/
theorem two_le_sum_occ (M : MultisetBrauerConfiguration Γ₀ Γ₁) (V : Γ₁) :
    2 ≤ ∑ u : Γ₀, M.occ V u := by
  classical
  have hcard : Fintype.card (Σ u : Γ₀, Fin (M.occ V u)) = ∑ u : Γ₀, M.occ V u := by
    simp [Fintype.card_sigma]
  obtain ⟨e₁, e₂, hne⟩ := M.exists_ne_polygon_halfEdge V
  exact hcard ▸ Fintype.one_lt_card_iff.mpr ⟨e₁, e₂, hne⟩

/-- Every polygon multiset `M.polygonMultiset V` has cardinality at least $2$. -/
theorem two_le_card_polygonMultiset (M : MultisetBrauerConfiguration Γ₀ Γ₁) (V : Γ₁) :
    2 ≤ (M.polygonMultiset V).card := M.card_polygonMultiset V ▸ M.two_le_sum_occ V

/-- A labeled-multiset Brauer configuration $M$ on finite $\Gamma_0$ is a *Brauer graph* if it is
nondegenerate and $\sum_{u \in \Gamma_0} \mathrm{occ}(V, u) = 2$ for every $V \in \Gamma_1$. -/
class IsBrauerGraph (M : MultisetBrauerConfiguration Γ₀ Γ₁) : Prop
    extends M.IsNondegenerate where
  /-- Every polygon $V \in \Gamma_1$ has total vertex multiplicity $2$. -/
  sum_occ_eq_two : ∀ V : Γ₁, ∑ u : Γ₀, M.occ V u = 2

/-- Unpacking characterization of `MultisetBrauerConfiguration.IsBrauerGraph`. -/
theorem isBrauerGraph_iff (M : MultisetBrauerConfiguration Γ₀ Γ₁) :
    M.IsBrauerGraph ↔ M.IsNondegenerate ∧ ∀ V : Γ₁, ∑ u : Γ₀, M.occ V u = 2 :=
  ⟨fun h ↦ ⟨h.toIsNondegenerate, h.sum_occ_eq_two⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsNondegenerate := h₁, sum_occ_eq_two := h₂ }⟩

/-- Explicit-parameter projection extracting $\sum_u \mathrm{occ}(V, u) = 2$ from
`[M.IsBrauerGraph]`. -/
theorem sum_occ_eq_two_of_isBrauerGraph (M : MultisetBrauerConfiguration Γ₀ Γ₁)
    [h : M.IsBrauerGraph] (V : Γ₁) : ∑ u : Γ₀, M.occ V u = 2 := h.sum_occ_eq_two V

end PolygonMultisetAPI


/-- On finite $\Gamma_1$, every vertex $u \in \Gamma_0$ satisfies
$\sum_{V \in \Gamma_1} \mathrm{occ}(V, u) \ge 1$. -/
theorem one_le_sum_polygon_occ {Γ₀ Γ₁ : Type*} [Fintype Γ₁]
    (M : MultisetBrauerConfiguration Γ₀ Γ₁) (u : Γ₀) : 1 ≤ ∑ V : Γ₁, M.occ V u :=
  let ⟨V, hV⟩ := M.exists_occ_pos u
  le_trans hV (Finset.single_le_sum (f := fun W ↦ M.occ W u)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ V))

/-- Occurrence count `BrauerConfiguration.occ` of `M.toBrauerConfiguration` matches `M.occ` across
`vertexEquiv` and `polygonEquiv`. -/
theorem toBrauerConfiguration_occ {Γ₀ Γ₁ : Type*} [Fintype Γ₀] [Fintype Γ₁]
    (M : MultisetBrauerConfiguration Γ₀ Γ₁)
    (w : M.toBrauerConfiguration.Vertex) (U : M.toBrauerConfiguration.Polygon) :
    M.toBrauerConfiguration.occ w U = M.occ (M.polygonEquiv U) (M.vertexEquiv w) := by
  classical
  let instFin : Fintype M.HalfEdge := Sigma.instFintype
  let u := M.vertexEquiv w; let V := M.polygonEquiv U
  rw [M.toBrauerConfiguration.occ_eq_card_filter w U]
  let φ : Fin (M.occ V u) ↪ M.HalfEdge :=
    ⟨fun i ↦ ⟨V, ⟨u, i⟩⟩, fun i j hij ↦ by injection hij with _ h2; injection h2⟩
  have himg : Finset.univ.map φ =
      Finset.univ.filter (fun h ↦ M.toBrauerConfiguration.s h = w ∧
        M.toBrauerConfiguration.polygonOf h = U) := by
    ext e; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ ⟨M.vertexEquiv.injective rfl, M.polygonEquiv.injective rfl⟩, ?_⟩
    rintro ⟨hs, hp⟩; rcases e with ⟨V', ⟨u', i⟩⟩
    have hV' : V' = V := by simpa [V] using congr_arg M.polygonEquiv hp
    have hu' : u' = u := by simpa [u] using congr_arg M.vertexEquiv hs
    subst hV'; subst hu'; exact ⟨i, rfl⟩
  rw [← himg, Finset.card_map, Finset.card_fin]

/-- On finite $\Gamma_0$ and `Fintype Γ₁`, vertex valency in `M.toBrauerConfiguration` equals
$\sum_{V \in \Gamma_1} \mathrm{occ}(V, u)$ across `vertexEquiv`. -/
theorem toBrauerConfiguration_valency {Γ₀ Γ₁ : Type*} [Finite Γ₀] [Fintype Γ₁]
    (M : MultisetBrauerConfiguration Γ₀ Γ₁) (w : M.toBrauerConfiguration.Vertex) :
    M.toBrauerConfiguration.valency w = ∑ V : Γ₁, M.occ V (M.vertexEquiv w) := by
  cases nonempty_fintype Γ₀; classical
  let instFin : Fintype M.HalfEdge := Sigma.instFintype
  rw [← M.toBrauerConfiguration.sum_occ_eq_valency w]
  simp_rw [M.toBrauerConfiguration_occ w]
  exact M.polygonEquiv.sum_comp (fun V ↦ M.occ V (M.vertexEquiv w))

/-- On `Fintype Γ₀` and `Fintype Γ₁`, polygon size in `M.toBrauerConfiguration` equals
$\sum_{u \in \Gamma_0} \mathrm{occ}(V, u)$ across `polygonEquiv`. -/
theorem toBrauerConfiguration_polygonSize {Γ₀ Γ₁ : Type*} [Fintype Γ₀] [Fintype Γ₁]
    (M : MultisetBrauerConfiguration Γ₀ Γ₁) (U : M.toBrauerConfiguration.Polygon) :
    M.toBrauerConfiguration.polygonSize U = ∑ u : Γ₀, M.occ (M.polygonEquiv U) u := by
  classical
  let instFin : Fintype M.HalfEdge := Sigma.instFintype
  rw [← M.toBrauerConfiguration.sum_vertex_occ_eq_polygonSize U]
  simp_rw [M.toBrauerConfiguration_occ _ U]
  exact M.vertexEquiv.sum_comp (fun u ↦ M.occ (M.polygonEquiv U) u)

/-- On finite $\Gamma_0$ and `Fintype Γ₁`, a vertex $u \in \Gamma_0$ of $M$ is non-truncated iff
$2 \le \mathfrak{m}(u) \sum_{W \in \Gamma_1} \mathrm{occ}(W, u)$. -/
theorem not_isTruncated_iff_two_le {Γ₀ Γ₁ : Type*} [Finite Γ₀] [Fintype Γ₁]
    (M : MultisetBrauerConfiguration Γ₀ Γ₁) (u : Γ₀) :
    ¬ M.IsTruncated u ↔ 2 ≤ M.mult u * ∑ W : Γ₁, M.occ W u := by
  cases nonempty_fintype Γ₀; let instFin : Fintype M.HalfEdge := Sigma.instFintype
  have heq : u = M.vertexEquiv (M.vertexEquiv.symm u) := (M.vertexEquiv.apply_symm_apply u).symm
  conv_lhs => rw [heq, ← M.isTruncated_toBrauerConfiguration_iff]
  rw [M.toBrauerConfiguration.not_isTruncated_iff_two_le,
    M.toBrauerConfiguration_m_vertexEquiv_symm,
    M.toBrauerConfiguration_valency, M.vertexEquiv.apply_symm_apply]

/-- On finite $\Gamma_0$ and `Fintype Γ₁`, $M$ is nondegenerate iff every polygon $V \in \Gamma_1$
contains $u \in \Gamma_0$ with $\mathrm{occ}(V, u) > 0$ and
$2 \le \mathfrak{m}(u) \sum_{W \in \Gamma_1} \mathrm{occ}(W, u)$. -/
theorem isNondegenerate_iff_two_le {Γ₀ Γ₁ : Type*} [Finite Γ₀] [Fintype Γ₁]
    (M : MultisetBrauerConfiguration Γ₀ Γ₁) :
    M.IsNondegenerate ↔
      ∀ V : Γ₁, ∃ u : Γ₀, 0 < M.occ V u ∧ 2 ≤ M.mult u * ∑ W : Γ₁, M.occ W u := by
  rw [isNondegenerate_iff]
  exact forall_congr' fun V ↦ exists_congr fun u ↦ and_congr_right fun _ ↦
    M.not_isTruncated_iff_two_le u

/-- On `Fintype Γ₀` and `Fintype Γ₁`, `M.toBrauerConfiguration` is a Brauer graph iff $M$ is a
Brauer graph. -/
theorem isBrauerGraph_toBrauerConfiguration_iff {Γ₀ Γ₁ : Type*} [Fintype Γ₀] [Fintype Γ₁]
    (M : MultisetBrauerConfiguration Γ₀ Γ₁) :
    M.toBrauerConfiguration.IsBrauerGraph ↔ M.IsBrauerGraph := by
  rw [BrauerConfiguration.isBrauerGraph_iff, isBrauerGraph_iff,
    M.isNondegenerate_toBrauerConfiguration_iff]
  refine and_congr_right fun _ ↦ ⟨fun h V ↦ ?_, fun h U ↦ ?_⟩
  · have hU := h (M.polygonEquiv.symm V)
    rwa [BrauerConfiguration.isEdge_iff, M.toBrauerConfiguration_polygonSize,
      M.polygonEquiv.apply_symm_apply] at hU
  · rw [BrauerConfiguration.isEdge_iff, M.toBrauerConfiguration_polygonSize]
    exact h (M.polygonEquiv U)

/-- Typeclass propagation of `IsBrauerGraph` along `toBrauerConfiguration`. -/
instance instIsBrauerGraphToBrauerConfiguration {Γ₀ Γ₁ : Type*} [Fintype Γ₀] [Fintype Γ₁]
    (M : MultisetBrauerConfiguration Γ₀ Γ₁) [M.IsBrauerGraph] :
    M.toBrauerConfiguration.IsBrauerGraph :=
  (M.isBrauerGraph_toBrauerConfiguration_iff).mpr inferInstance

end MultisetBrauerConfiguration

end MultisetBrauerConfigurationFoundations

section AngleToMultisetBridge

namespace BrauerConfiguration

variable {H : Type*} [Fintype H]

/-- Cardinality of the occurrence subtype $\{h \in H \mid s(h) = w \wedge [h] = V\}$ equals
`Γ.occ w V`. -/
@[simp] lemma natCard_occSubtype (Γ : BrauerConfiguration H) (w : Γ.Vertex) (V : Γ.Polygon) :
    Nat.card {h : H // Γ.s h = w ∧ Γ.polygonOf h = V} = Γ.occ w V := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
    (Finset.univ.filter fun h : H ↦ Γ.s h = w ∧ Γ.polygonOf h = V) (fun h ↦ by simp),
    Γ.occ_eq_card_filter]

/-- Equivalence enumerating $\{h \in H \mid s(h) = w \wedge [h] = V\}$ by `Fin (Γ.occ w V)`. -/
noncomputable def occFinEquiv (Γ : BrauerConfiguration H) (w : Γ.Vertex) (V : Γ.Polygon) :
    {h : H // Γ.s h = w ∧ Γ.polygonOf h = V} ≃ Fin (Γ.occ w V) :=
  (Finite.equivFin {h : H // Γ.s h = w ∧ Γ.polygonOf h = V}).trans
    (finCongr (Γ.natCard_occSubtype w V))

/-- Definitional unfolding of `BrauerConfiguration.occFinEquiv`. -/
lemma occFinEquiv_def (Γ : BrauerConfiguration H) (w : Γ.Vertex) (V : Γ.Polygon) :
    Γ.occFinEquiv w V = (Finite.equivFin {h : H // Γ.s h = w ∧ Γ.polygonOf h = V}).trans
      (finCongr (Γ.natCard_occSubtype w V)) := rfl

/-- Canonical bijection between $H$ and
$\Sigma_{V \in \Gamma_1} \Sigma_{w \in \Gamma_0} \mathrm{Fin}(\mathrm{occ}(w, V))$. -/
noncomputable def halfEdgeSigmaEquiv (Γ : BrauerConfiguration H) :
    H ≃ Σ V : Γ.Polygon, Σ w : Γ.Vertex, Fin (Γ.occ w V) where
  toFun h := ⟨Γ.polygonOf h, ⟨Γ.s h, Γ.occFinEquiv (Γ.s h) (Γ.polygonOf h) ⟨h, rfl, rfl⟩⟩⟩
  invFun e := ((Γ.occFinEquiv e.2.1 e.1).symm e.2.2).1
  left_inv h := congr_arg Subtype.val
    ((Γ.occFinEquiv (Γ.s h) (Γ.polygonOf h)).symm_apply_apply ⟨h, rfl, rfl⟩)
  right_inv e := by
    rcases e with ⟨V, ⟨w, i⟩⟩
    have haux : ∀ x : {h : H // Γ.s h = w ∧ Γ.polygonOf h = V},
        (⟨Γ.polygonOf x.1, ⟨Γ.s x.1, Γ.occFinEquiv (Γ.s x.1) (Γ.polygonOf x.1) ⟨x.1, rfl, rfl⟩⟩⟩ :
          Σ V' : Γ.Polygon, Σ w' : Γ.Vertex, Fin (Γ.occ w' V')) =
        ⟨V, ⟨w, Γ.occFinEquiv w V x⟩⟩ := by rintro ⟨h, rfl, rfl⟩; rfl
    exact (haux ((Γ.occFinEquiv w V).symm i)).trans (by rw [(Γ.occFinEquiv w V).apply_symm_apply])

/-- First (polygon) projection of `BrauerConfiguration.halfEdgeSigmaEquiv`. -/
@[simp, grind =] lemma halfEdgeSigmaEquiv_fst (Γ : BrauerConfiguration H) (h : H) :
    (Γ.halfEdgeSigmaEquiv h).1 = Γ.polygonOf h := rfl

/-- Vertex projection of `BrauerConfiguration.halfEdgeSigmaEquiv`. -/
@[simp, grind =] lemma halfEdgeSigmaEquiv_snd_fst (Γ : BrauerConfiguration H) (h : H) :
    (Γ.halfEdgeSigmaEquiv h).2.1 = Γ.s h := rfl

/-- Evaluation of the inverse equivalence `BrauerConfiguration.halfEdgeSigmaEquiv.symm`. -/
@[simp, grind =] lemma halfEdgeSigmaEquiv_symm_apply (Γ : BrauerConfiguration H)
    (e : Σ V : Γ.Polygon, Σ w : Γ.Vertex, Fin (Γ.occ w V)) :
    Γ.halfEdgeSigmaEquiv.symm e = ((Γ.occFinEquiv e.2.1 e.1).symm e.2.2).1 := rfl

/-- Definitional unfolding of `BrauerConfiguration.halfEdgeSigmaEquiv`. -/
lemma halfEdgeSigmaEquiv_def (Γ : BrauerConfiguration H) : Γ.halfEdgeSigmaEquiv =
    { toFun := fun h ↦ ⟨Γ.polygonOf h, ⟨Γ.s h, Γ.occFinEquiv (Γ.s h) (Γ.polygonOf h) ⟨h, rfl, rfl⟩⟩⟩
      invFun := fun e ↦ ((Γ.occFinEquiv e.2.1 e.1).symm e.2.2).1
      left_inv := Γ.halfEdgeSigmaEquiv.left_inv, right_inv := Γ.halfEdgeSigmaEquiv.right_inv } :=
  rfl

/-- Convert any finite ribbon-angle `BrauerConfiguration H` into its canonical Green–Schroll
`MultisetBrauerConfiguration Γ.Vertex Γ.Polygon` via `BrauerConfiguration.halfEdgeSigmaEquiv`. -/
noncomputable def toMultisetBrauerConfiguration (Γ : BrauerConfiguration H) :
    MultisetBrauerConfiguration Γ.Vertex Γ.Polygon where
  occ V w := Γ.occ w V
  cyclicPerm := Γ.halfEdgeSigmaEquiv.symm.trans (Γ.σ.trans Γ.halfEdgeSigmaEquiv)
  mult := Γ.m
  nonempty_vertex := Γ.vertex_nonempty
  nonempty_polygon := Γ.polygon_nonempty
  mult_pos := Γ.m_pos
  exists_occ_pos w := by
    classical
    obtain ⟨h, rfl⟩ := Γ.s_surjective w
    exact ⟨Γ.polygonOf h, Γ.occ_eq_card_filter _ _ ▸
      Finset.card_pos.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ h, rfl, rfl⟩⟩⟩
  exists_ne_polygon_halfEdge V := by
    classical
    have h2 := Γ.sum_vertex_occ_eq_polygonSize V ▸ Γ.two_le_polygonSize V
    have hcard : Fintype.card (Σ w : Γ.Vertex, Fin (Γ.occ w V)) = ∑ w : Γ.Vertex, Γ.occ w V := by
      simp [Fintype.card_sigma]
    exact Fintype.one_lt_card_iff.mp (by omega)
  edgeVertex_cyclicPerm e := by
    obtain ⟨h, rfl⟩ := Γ.halfEdgeSigmaEquiv.surjective e
    change (Γ.halfEdgeSigmaEquiv (Γ.σ (Γ.halfEdgeSigmaEquiv.symm (Γ.halfEdgeSigmaEquiv h)))).2.1 = _
    rw [Equiv.symm_apply_apply]; simp
  isCycleOn_vertexFiber w := by
    let τ : Equiv.Perm (Σ V : Γ.Polygon, Σ w' : Γ.Vertex, Fin (Γ.occ w' V)) :=
      Γ.halfEdgeSigmaEquiv.symm.trans (Γ.σ.trans Γ.halfEdgeSigmaEquiv)
    have hτ_apply : ∀ x : H, τ (Γ.halfEdgeSigmaEquiv x) = Γ.halfEdgeSigmaEquiv (Γ.σ x) := fun x ↦ by
      change Γ.halfEdgeSigmaEquiv (Γ.σ (Γ.halfEdgeSigmaEquiv.symm (Γ.halfEdgeSigmaEquiv x))) = _
      rw [Equiv.symm_apply_apply]
    have hvert : ∀ e, (τ e).2.1 = e.2.1 := fun e ↦ by
      obtain ⟨h, rfl⟩ := Γ.halfEdgeSigmaEquiv.surjective e; rw [hτ_apply]; simp
    have hpow_conj : ∀ (k : ℕ) (x : H),
        (τ ^ k) (Γ.halfEdgeSigmaEquiv x) = Γ.halfEdgeSigmaEquiv ((Γ.σ ^ k) x) := by
      intro k; induction k with
      | zero => intro x; rfl
      | succ n ih =>
        intro x; rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply, hτ_apply]
    refine ⟨⟨fun e he ↦ (hvert e).trans he, τ.injective.injOn,
      fun e he ↦ ⟨τ.symm e, ?_, Equiv.apply_symm_apply τ e⟩⟩, fun e₁ he₁ e₂ he₂ ↦ ?_⟩
    · change (τ.symm e).2.1 = w
      have hv := hvert (τ.symm e); rw [Equiv.apply_symm_apply] at hv; exact hv.symm.trans he
    · obtain ⟨h₁, rfl⟩ := Γ.halfEdgeSigmaEquiv.surjective e₁
      obtain ⟨h₂, rfl⟩ := Γ.halfEdgeSigmaEquiv.surjective e₂
      obtain ⟨k, rfl⟩ := ((Γ.s_eq_iff).mp (he₁.trans he₂.symm)).exists_nat_pow_eq
      exact ⟨k, by rw [zpow_natCast, hpow_conj]⟩

/-- Occurrence number of `Γ.toMultisetBrauerConfiguration` at $(V, w)$ equals `Γ.occ w V`. -/
@[simp, grind =] theorem toMultisetBrauerConfiguration_occ (Γ : BrauerConfiguration H)
    (V : Γ.Polygon) (w : Γ.Vertex) : Γ.toMultisetBrauerConfiguration.occ V w = Γ.occ w V := rfl

/-- Vertex multiplicity of `Γ.toMultisetBrauerConfiguration` equals `Γ.m`. -/
@[simp, grind =] theorem toMultisetBrauerConfiguration_mult (Γ : BrauerConfiguration H)
    (w : Γ.Vertex) : Γ.toMultisetBrauerConfiguration.mult w = Γ.m w := rfl

/-- Action of `Γ.toMultisetBrauerConfiguration.cyclicPerm` conjugated by `halfEdgeSigmaEquiv`
agrees with `Γ.σ`. -/
lemma toMultisetBrauerConfiguration_cyclicPerm_apply (Γ : BrauerConfiguration H) (h : H) :
    Γ.toMultisetBrauerConfiguration.cyclicPerm (Γ.halfEdgeSigmaEquiv h) =
      Γ.halfEdgeSigmaEquiv (Γ.σ h) := by
  change Γ.halfEdgeSigmaEquiv (Γ.σ (Γ.halfEdgeSigmaEquiv.symm (Γ.halfEdgeSigmaEquiv h))) = _
  rw [Equiv.symm_apply_apply]

/-- Definitional unfolding of `BrauerConfiguration.toMultisetBrauerConfiguration`. -/
lemma toMultisetBrauerConfiguration_def (Γ : BrauerConfiguration H) :
    Γ.toMultisetBrauerConfiguration =
      { occ := fun V w ↦ Γ.occ w V
        cyclicPerm := Γ.halfEdgeSigmaEquiv.symm.trans (Γ.σ.trans Γ.halfEdgeSigmaEquiv), mult := Γ.m
        nonempty_vertex := Γ.vertex_nonempty, nonempty_polygon := Γ.polygon_nonempty
        mult_pos := Γ.m_pos, exists_occ_pos := Γ.toMultisetBrauerConfiguration.exists_occ_pos
        exists_ne_polygon_halfEdge := Γ.toMultisetBrauerConfiguration.exists_ne_polygon_halfEdge
        edgeVertex_cyclicPerm := Γ.toMultisetBrauerConfiguration.edgeVertex_cyclicPerm
        isCycleOn_vertexFiber := Γ.toMultisetBrauerConfiguration.isCycleOn_vertexFiber } := rfl

/-- Summing `Γ.toMultisetBrauerConfiguration.occ` over $V \in \Gamma_1$ recovers `Γ.valency w`. -/
theorem sum_occ_toMultisetBrauerConfiguration_eq_valency (Γ : BrauerConfiguration H)
    [DecidableRel Γ.ψ.r] (w : Γ.Vertex) :
    ∑ V : Γ.Polygon, Γ.toMultisetBrauerConfiguration.occ V w = Γ.valency w :=
  Γ.sum_occ_eq_valency w

/-- Summing `Γ.toMultisetBrauerConfiguration.occ` over $w \in \Gamma_0$ recovers
`Γ.polygonSize V`. -/
theorem sum_vertex_occ_toMultisetBrauerConfiguration_eq_polygonSize [DecidableEq H]
    (Γ : BrauerConfiguration H) (V : Γ.Polygon) :
    ∑ w : Γ.Vertex, Γ.toMultisetBrauerConfiguration.occ V w = Γ.polygonSize V :=
  Γ.sum_vertex_occ_eq_polygonSize V

/-- For every polygon $V \in \Gamma_1$, `Γ.toMultisetBrauerConfiguration.polygonMultiset V` equals
the multiset image of `Γ.polygonFinset V` under `Γ.s`. -/
theorem polygonMultiset_toMultisetBrauerConfiguration [DecidableEq H] (Γ : BrauerConfiguration H)
    (V : Γ.Polygon) :
    Γ.toMultisetBrauerConfiguration.polygonMultiset V = (Γ.polygonFinset V).val.map Γ.s := by
  classical
  ext w; rw [MultisetBrauerConfiguration.count_polygonMultiset, toMultisetBrauerConfiguration_occ,
    Multiset.count_map, Γ.occ_eq_card_filter, Γ.polygonFinset_def]
  have hfilter : ((Finset.univ.filter fun h ↦ Γ.polygonOf h = V).filter fun a ↦ w = Γ.s a) =
      Finset.univ.filter fun h ↦ Γ.s h = w ∧ Γ.polygonOf h = V := by
    ext h; simp [and_comm, eq_comm]
  rw [← Finset.filter_val, ← Finset.card_def, hfilter]

/-- Cardinality of `Γ.toMultisetBrauerConfiguration.polygonMultiset V` equals `Γ.polygonSize V`. -/
theorem card_polygonMultiset_toMultisetBrauerConfiguration [DecidableEq H]
    (Γ : BrauerConfiguration H) (V : Γ.Polygon) :
    (Γ.toMultisetBrauerConfiguration.polygonMultiset V).card = Γ.polygonSize V := by
  rw [MultisetBrauerConfiguration.card_polygonMultiset,
    Γ.sum_vertex_occ_toMultisetBrauerConfiguration_eq_polygonSize]

/-- A vertex $w \in \Gamma_0$ is truncated in `Γ.toMultisetBrauerConfiguration` iff $w$ is
truncated in $\Gamma$. -/
@[grind =] theorem isTruncated_toMultisetBrauerConfiguration_iff (Γ : BrauerConfiguration H)
    (w : Γ.Vertex) : Γ.toMultisetBrauerConfiguration.IsTruncated w ↔ Γ.IsTruncated w := by
  classical
  rw [← not_iff_not, Γ.toMultisetBrauerConfiguration.not_isTruncated_iff_two_le,
    Γ.not_isTruncated_iff_two_le, Γ.toMultisetBrauerConfiguration_mult,
    Γ.sum_occ_toMultisetBrauerConfiguration_eq_valency]

/-- `Γ.toMultisetBrauerConfiguration` is multiplicity-free iff $\Gamma$ is multiplicity-free. -/
theorem isMultiplicityFree_toMultisetBrauerConfiguration_iff (Γ : BrauerConfiguration H) :
    Γ.toMultisetBrauerConfiguration.IsMultiplicityFree ↔ Γ.IsMultiplicityFree := by
  rw [MultisetBrauerConfiguration.isMultiplicityFree_iff,
    BrauerConfiguration.isMultiplicityFree_iff]; rfl

/-- Typeclass propagation of `IsMultiplicityFree` along `toMultisetBrauerConfiguration`. -/
instance instIsMultiplicityFreeToMultisetBrauerConfiguration (Γ : BrauerConfiguration H)
    [Γ.IsMultiplicityFree] : Γ.toMultisetBrauerConfiguration.IsMultiplicityFree :=
  (Γ.isMultiplicityFree_toMultisetBrauerConfiguration_iff).mpr inferInstance

/-- On finite $H$, `Γ.toMultisetBrauerConfiguration` is nondegenerate iff $\Gamma$ is
nondegenerate. -/
theorem isNondegenerate_toMultisetBrauerConfiguration_iff (Γ : BrauerConfiguration H) :
    Γ.toMultisetBrauerConfiguration.IsNondegenerate ↔ Γ.IsNondegenerate := by
  classical
  rw [MultisetBrauerConfiguration.isNondegenerate_iff, BrauerConfiguration.isNondegenerate_iff]
  refine forall_congr' fun V ↦ ⟨?_, ?_⟩
  · rintro ⟨w, hocc, hnt⟩
    rw [Γ.toMultisetBrauerConfiguration_occ, Γ.occ_eq_card_filter] at hocc
    obtain ⟨h, hh⟩ := Finset.card_pos.mp hocc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    exact ⟨h, hh.2, hh.1 ▸ (Γ.isTruncated_toMultisetBrauerConfiguration_iff _).not.mp hnt⟩
  · rintro ⟨h, hp, hnt⟩
    refine ⟨Γ.s h, ?_, (Γ.isTruncated_toMultisetBrauerConfiguration_iff _).not.mpr hnt⟩
    rw [Γ.toMultisetBrauerConfiguration_occ, Γ.occ_eq_card_filter]
    exact Finset.card_pos.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ h, rfl, hp⟩⟩

/-- Typeclass propagation of `IsNondegenerate` along `toMultisetBrauerConfiguration`. -/
instance instIsNondegenerateToMultisetBrauerConfiguration (Γ : BrauerConfiguration H)
    [Γ.IsNondegenerate] : Γ.toMultisetBrauerConfiguration.IsNondegenerate :=
  (Γ.isNondegenerate_toMultisetBrauerConfiguration_iff).mpr inferInstance

/-- On finite decidable $H$, `Γ.toMultisetBrauerConfiguration` is a Brauer graph iff $\Gamma$ is a
Brauer graph. -/
theorem isBrauerGraph_toMultisetBrauerConfiguration_iff [DecidableEq H]
    (Γ : BrauerConfiguration H) :
    Γ.toMultisetBrauerConfiguration.IsBrauerGraph ↔ Γ.IsBrauerGraph := by
  rw [MultisetBrauerConfiguration.isBrauerGraph_iff, BrauerConfiguration.isBrauerGraph_iff,
    Γ.isNondegenerate_toMultisetBrauerConfiguration_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun V ↦ ?_
  rw [Γ.sum_vertex_occ_toMultisetBrauerConfiguration_eq_polygonSize, BrauerConfiguration.isEdge_iff]

/-- Typeclass propagation of `IsBrauerGraph` along `toMultisetBrauerConfiguration`. -/
instance instIsBrauerGraphToMultisetBrauerConfiguration [DecidableEq H]
    (Γ : BrauerConfiguration H) [Γ.IsBrauerGraph] :
    Γ.toMultisetBrauerConfiguration.IsBrauerGraph :=
  (Γ.isBrauerGraph_toMultisetBrauerConfiguration_iff).mpr inferInstance

/-- `allTruncatedEdgeBrauerConfig.Vertex` has at least two distinct vertices (`s 0 ≠ s 1`). -/
instance instNontrivialAllTruncatedEdgeVertex : Nontrivial allTruncatedEdgeBrauerConfig.Vertex :=
  ⟨⟨allTruncatedEdgeBrauerConfig.s 0, allTruncatedEdgeBrauerConfig.s 1, fun hs ↦
    absurd ((allTruncatedEdgeBrauerConfig.s_eq_iff_eq_of_isTruncated
      (isTruncated_allTruncatedEdgeBrauerConfig _)).mp hs) (by decide)⟩⟩

end BrauerConfiguration

end AngleToMultisetBridge

section MultisetWitnesses

namespace MultisetBrauerConfiguration

open BrauerConfiguration

/-- Multiplicity-free self-folded loop labeled-multiset Brauer graph from `loopBrauerGraph`. -/
noncomputable def loopMultisetBrauerConfig :
    MultisetBrauerConfiguration loopBrauerGraph.Vertex loopBrauerGraph.Polygon :=
  loopBrauerGraph.toMultisetBrauerConfiguration

/-- Definitional unfolding of `loopMultisetBrauerConfig`. -/
lemma loopMultisetBrauerConfig_def :
    loopMultisetBrauerConfig = loopBrauerGraph.toMultisetBrauerConfiguration := rfl

/-- `loopMultisetBrauerConfig` is multiplicity-free. -/
instance instIsMultiplicityFreeLoopMultisetBrauerConfig :
    loopMultisetBrauerConfig.IsMultiplicityFree :=
  (loopBrauerGraph.isMultiplicityFree_toMultisetBrauerConfiguration_iff).mpr inferInstance

/-- `loopMultisetBrauerConfig` is a Brauer graph (and hence nondegenerate). -/
instance instIsBrauerGraphLoopMultisetBrauerConfig : loopMultisetBrauerConfig.IsBrauerGraph :=
  (loopBrauerGraph.isBrauerGraph_toMultisetBrauerConfiguration_iff).mpr inferInstance

/-- The unique polygon of `loopMultisetBrauerConfig` is self-folded ($\mathrm{occ} \ge 2$). -/
theorem two_le_occ_loopMultisetBrauerConfig :
    2 ≤ loopMultisetBrauerConfig.occ (loopBrauerGraph.polygonOf 0) (loopBrauerGraph.s 0) := by
  obtain ⟨w, hw⟩ := (loopBrauerGraph.isSelfFolded_iff _).mp isSelfFolded_loopBrauerGraph
  obtain ⟨h, rfl⟩ := loopBrauerGraph.s_surjective w
  rwa [loopMultisetBrauerConfig_def, BrauerConfiguration.toMultisetBrauerConfiguration_occ,
    ← loopBrauerGraph_s_eq h]

/-- Degenerate single-edge labeled-multiset Brauer configuration on the nontrivial two-vertex
carrier `allTruncatedEdgeBrauerConfig.Vertex`, all of whose vertices are truncated. -/
noncomputable def allTruncatedEdgeMultisetBrauerConfig :
    MultisetBrauerConfiguration allTruncatedEdgeBrauerConfig.Vertex
      allTruncatedEdgeBrauerConfig.Polygon :=
  allTruncatedEdgeBrauerConfig.toMultisetBrauerConfiguration

/-- Definitional unfolding of `allTruncatedEdgeMultisetBrauerConfig`. -/
lemma allTruncatedEdgeMultisetBrauerConfig_def :
    allTruncatedEdgeMultisetBrauerConfig =
      allTruncatedEdgeBrauerConfig.toMultisetBrauerConfiguration := rfl

/-- `allTruncatedEdgeMultisetBrauerConfig` is multiplicity-free. -/
instance instIsMultiplicityFreeAllTruncatedEdgeMultisetBrauerConfig :
    allTruncatedEdgeMultisetBrauerConfig.IsMultiplicityFree :=
  (allTruncatedEdgeBrauerConfig.isMultiplicityFree_toMultisetBrauerConfiguration_iff).mpr
    inferInstance

/-- Every polygon of `allTruncatedEdgeMultisetBrauerConfig` is an edge of total size $2$. -/
theorem sum_occ_allTruncatedEdgeMultisetBrauerConfig (V : allTruncatedEdgeBrauerConfig.Polygon) :
    ∑ w : allTruncatedEdgeBrauerConfig.Vertex,
      allTruncatedEdgeMultisetBrauerConfig.occ V w = 2 := by
  obtain ⟨h, rfl⟩ := allTruncatedEdgeBrauerConfig.exists_polygonOf_eq V
  rw [allTruncatedEdgeMultisetBrauerConfig_def,
    allTruncatedEdgeBrauerConfig.sum_vertex_occ_toMultisetBrauerConfiguration_eq_polygonSize,
    BrauerConfiguration.polygonSize_def]
  have hset : allTruncatedEdgeBrauerConfig.polygonFinset
      (allTruncatedEdgeBrauerConfig.polygonOf h) = Finset.univ := by
    ext x; simp only [BrauerConfiguration.mem_polygonFinset_iff, Finset.mem_univ, iff_true]
    exact (allTruncatedEdgeBrauerConfig.polygonOf_eq_iff).mpr trivial
  rw [hset, Finset.card_fin]

/-- Every vertex of `allTruncatedEdgeMultisetBrauerConfig` is truncated. -/
theorem isTruncated_allTruncatedEdgeMultisetBrauerConfig
    (w : allTruncatedEdgeBrauerConfig.Vertex) :
    allTruncatedEdgeMultisetBrauerConfig.IsTruncated w :=
  (allTruncatedEdgeBrauerConfig.isTruncated_toMultisetBrauerConfiguration_iff w).mpr
    (isTruncated_allTruncatedEdgeBrauerConfig w)

/-- `allTruncatedEdgeMultisetBrauerConfig` is not nondegenerate. -/
theorem not_isNondegenerate_allTruncatedEdgeMultisetBrauerConfig :
    ¬ allTruncatedEdgeMultisetBrauerConfig.IsNondegenerate :=
  (allTruncatedEdgeBrauerConfig.isNondegenerate_toMultisetBrauerConfiguration_iff).not.mpr
    not_isNondegenerate_allTruncatedEdgeBrauerConfig

/-- Nondegenerate $3$-gon labeled-multiset Brauer configuration from `triangleBrauerConfig`. -/
noncomputable def triangleMultisetBrauerConfig :
    MultisetBrauerConfiguration triangleBrauerConfig.Vertex triangleBrauerConfig.Polygon :=
  triangleBrauerConfig.toMultisetBrauerConfiguration

/-- Definitional unfolding of `triangleMultisetBrauerConfig`. -/
lemma triangleMultisetBrauerConfig_def :
    triangleMultisetBrauerConfig = triangleBrauerConfig.toMultisetBrauerConfiguration := rfl

/-- `triangleMultisetBrauerConfig` is multiplicity-free. -/
instance instIsMultiplicityFreeTriangleMultisetBrauerConfig :
    triangleMultisetBrauerConfig.IsMultiplicityFree :=
  (triangleBrauerConfig.isMultiplicityFree_toMultisetBrauerConfiguration_iff).mpr inferInstance

/-- `triangleMultisetBrauerConfig` is nondegenerate. -/
instance instIsNondegenerateTriangleMultisetBrauerConfig :
    triangleMultisetBrauerConfig.IsNondegenerate :=
  (triangleBrauerConfig.isNondegenerate_toMultisetBrauerConfiguration_iff).mpr inferInstance

/-- The unique polygon multiset of `triangleMultisetBrauerConfig` has cardinality $3$ ($3$-gon). -/
theorem card_polygonMultiset_triangleMultisetBrauerConfig :
    (triangleMultisetBrauerConfig.polygonMultiset (triangleBrauerConfig.polygonOf 0)).card = 3 :=
  (triangleBrauerConfig.card_polygonMultiset_toMultisetBrauerConfiguration _).trans
    isNGon_three_triangleBrauerConfig

/-- `triangleMultisetBrauerConfig` is not a Brauer graph. -/
theorem not_isBrauerGraph_triangleMultisetBrauerConfig :
    ¬ triangleMultisetBrauerConfig.IsBrauerGraph :=
  (triangleBrauerConfig.isBrauerGraph_toMultisetBrauerConfiguration_iff).not.mpr
    not_isBrauerGraph_triangleBrauerConfig

/-- Non-multiplicity-free labeled-multiset Brauer graph from `intervalBrauerGraph` having both a
truncated vertex (`s 1`) and a non-truncated vertex (`s 0`). -/
noncomputable def intervalMultisetBrauerConfig :
    MultisetBrauerConfiguration intervalBrauerGraph.Vertex intervalBrauerGraph.Polygon :=
  intervalBrauerGraph.toMultisetBrauerConfiguration

/-- Definitional unfolding of `intervalMultisetBrauerConfig`. -/
lemma intervalMultisetBrauerConfig_def :
    intervalMultisetBrauerConfig = intervalBrauerGraph.toMultisetBrauerConfiguration := rfl

/-- `intervalMultisetBrauerConfig` is a Brauer graph (and hence nondegenerate). -/
instance instIsBrauerGraphIntervalMultisetBrauerConfig :
    intervalMultisetBrauerConfig.IsBrauerGraph :=
  (intervalBrauerGraph.isBrauerGraph_toMultisetBrauerConfiguration_iff).mpr inferInstance

/-- `intervalMultisetBrauerConfig` is not multiplicity-free. -/
theorem not_isMultiplicityFree_intervalMultisetBrauerConfig :
    ¬ intervalMultisetBrauerConfig.IsMultiplicityFree :=
  (intervalBrauerGraph.isMultiplicityFree_toMultisetBrauerConfiguration_iff).not.mpr
    not_isMultiplicityFree_intervalBrauerGraph

/-- In `intervalMultisetBrauerConfig`, the vertex `s 1` is truncated. -/
theorem isTruncated_intervalMultisetBrauerConfig_one :
    intervalMultisetBrauerConfig.IsTruncated (intervalBrauerGraph.s 1) :=
  (intervalBrauerGraph.isTruncated_toMultisetBrauerConfiguration_iff _).mpr
    isTruncated_intervalBrauerGraph_one

/-- In `intervalMultisetBrauerConfig`, the vertex `s 0` is non-truncated (`¬ IsTruncated`). -/
theorem not_isTruncated_intervalMultisetBrauerConfig_zero :
    ¬ intervalMultisetBrauerConfig.IsTruncated (intervalBrauerGraph.s 0) :=
  (intervalBrauerGraph.isTruncated_toMultisetBrauerConfiguration_iff _).not.mpr
    not_isTruncated_intervalBrauerGraph_zero

/-- Multiplicity-free $2$-vertex, $2$-edge labeled-multiset Brauer graph on nontrivial vertex and
polygon carriers (`doubleEdgeBrauerGraph.Vertex` and `doubleEdgeBrauerGraph.Polygon`). -/
noncomputable def doubleEdgeMultisetBrauerGraph :
    MultisetBrauerConfiguration doubleEdgeBrauerGraph.Vertex doubleEdgeBrauerGraph.Polygon :=
  doubleEdgeBrauerGraph.toMultisetBrauerConfiguration

/-- Definitional unfolding of `doubleEdgeMultisetBrauerGraph`. -/
lemma doubleEdgeMultisetBrauerGraph_def :
    doubleEdgeMultisetBrauerGraph = doubleEdgeBrauerGraph.toMultisetBrauerConfiguration := rfl

/-- `doubleEdgeMultisetBrauerGraph` is multiplicity-free. -/
instance instIsMultiplicityFreeDoubleEdgeMultisetBrauerGraph :
    doubleEdgeMultisetBrauerGraph.IsMultiplicityFree :=
  (doubleEdgeBrauerGraph.isMultiplicityFree_toMultisetBrauerConfiguration_iff).mpr inferInstance

/-- `doubleEdgeMultisetBrauerGraph` is a Brauer graph on nontrivial vertex and polygon carriers. -/
instance instIsBrauerGraphDoubleEdgeMultisetBrauerGraph :
    doubleEdgeMultisetBrauerGraph.IsBrauerGraph :=
  (doubleEdgeBrauerGraph.isBrauerGraph_toMultisetBrauerConfiguration_iff).mpr inferInstance

/-- Joint satisfiability witness for multiplicity-free `MultisetBrauerConfiguration.IsBrauerGraph`
on finite nontrivial vertex and polygon carriers. -/
theorem exists_nontrivial_isBrauerGraph_multisetBrauerConfiguration :
    ∃ (Γ₀ Γ₁ : Type) (_ : Fintype Γ₀) (_ : Fintype Γ₁) (_ : Nontrivial Γ₀) (_ : Nontrivial Γ₁)
      (M : MultisetBrauerConfiguration Γ₀ Γ₁), M.IsMultiplicityFree ∧ M.IsBrauerGraph := by
  classical
  exact ⟨doubleEdgeBrauerGraph.Vertex, doubleEdgeBrauerGraph.Polygon, inferInstance, inferInstance,
    inferInstance, inferInstance, doubleEdgeMultisetBrauerGraph, inferInstance, inferInstance⟩

end MultisetBrauerConfiguration

end MultisetWitnesses
