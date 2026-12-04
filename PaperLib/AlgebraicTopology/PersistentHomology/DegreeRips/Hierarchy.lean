module

public import PaperLib.AlgebraicTopology.PersistentHomology.DegreeRips.Basic

/-!
# Cluster Hierarchies, Branch Points, Layer Points, and Join-Semilattice Calculus

Develops the HDBSCAN cluster hierarchy poset $\Gamma_k(X)$
(`PaperLib.PreAbstractSimplicialComplex.ClusterHierarchy X k`), its branch-point subposet
$\mathrm{Br}_k(X)$ (`PaperLib.PreAbstractSimplicialComplex.BranchPoint X k`), and its layer-point
subposet $\mathrm{L}_k(X)$ (`PaperLib.PreAbstractSimplicialComplex.LayerPoint X k`), and proves the
join-semilattice and maximal-antecedent order calculus
(`PaperLib.PreAbstractSimplicialComplex.ClusterHierarchy.maxLayerPoint`,
`PaperLib.PreAbstractSimplicialComplex.ClusterHierarchy.maxBranchPoint`).

## Main definitions

* `PaperLib.PreAbstractSimplicialComplex.ClusterHierarchy`,
  `PaperLib.PreAbstractSimplicialComplex.ClusterHierarchy.IsBranchPoint`,
  `PaperLib.PreAbstractSimplicialComplex.ClusterHierarchy.IsLayerPoint`,
  `PaperLib.PreAbstractSimplicialComplex.BranchPoint`,
  `PaperLib.PreAbstractSimplicialComplex.LayerPoint`: cluster hierarchy poset $\Gamma_k(X)$ and
  its branch and layer subposets.
* `PaperLib.PreAbstractSimplicialComplex.ClusterHierarchy.maxLayerPoint`,
  `PaperLib.PreAbstractSimplicialComplex.ClusterHierarchy.maxBranchPoint`,
  `PaperLib.PreAbstractSimplicialComplex.ClusterHierarchy.maxLayerPointOrderHom`,
  `PaperLib.PreAbstractSimplicialComplex.ClusterHierarchy.maxBranchPointOrderHom`,
  `PaperLib.PreAbstractSimplicialComplex.ClusterHierarchy.mapLayerPoint`: unique maximal layer and
  branch points below any cluster and induced order-preserving maps between layer posets.

## Main results

* `PaperLib.PreAbstractSimplicialComplex.ClusterHierarchy.upSet_linear`: every principal up-set in
  $\Gamma_k(X)$ is totally ordered.
* `PaperLib.PreAbstractSimplicialComplex.ClusterHierarchy.IsBranchPoint.isLayerPoint`,
  `PaperLib.PreAbstractSimplicialComplex.ClusterHierarchy.isBranchPoint_iff_isLayerPoint_zero`:
  inclusion $\mathrm{Br}_k(X) \subseteq \mathrm{L}_k(X)$ and coincidence
  $\mathrm{Br}_0(X) = \mathrm{L}_0(X)$.
* `PaperLib.PreAbstractSimplicialComplex.instSemilatticeSupClusterHierarchy`,
  `PaperLib.PreAbstractSimplicialComplex.instSemilatticeSupLayerPoint`,
  `PaperLib.PreAbstractSimplicialComplex.instSemilatticeSupBranchPoint`: join-semilattice calculus
  on $\Gamma_k(X)$, $\mathrm{L}_k(X)$, and $\mathrm{Br}_k(X)$.

## References

* Gunnar Carlsson and Facundo Mémoli, *Characterization, Stability and Convergence of Hierarchical
  Clustering Methods*, Journal of Machine Learning Research 11 (2010), 1425--1470,
  doi:10.5555/1756006.1859898.
* Michael Lesnick and Matthew Wright, *Interactive Visualization of 2-D Persistence Modules*,
  arXiv:1512.00180 (2015).
-/

public section

open scoped ENNReal

namespace PaperLib

namespace PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

/-! ### 1. Cluster hierarchy, branch points, and layer points -/

universe u

section ClusterHierarchyDefs

section

variable (X : Type u) [PseudoMetricSpace X] (k : ℕ)

/-- An element $(s, c)$ of the HDBSCAN cluster hierarchy $\Gamma_k(X)$ consists of a scale
$s \in [0, \infty]$ and a path component $c \in \pi_0(L_{s,k}(X))$. -/
structure ClusterHierarchy where
  /-- Scale parameter $s \in [0, \infty]$. -/
  scale : ℝ≥0∞
  /-- Path component in $L_{s,k}(X)$. -/
  comp : PathComponent (degreeRipsComplex X scale k)

variable {X k}

instance instPartialOrderClusterHierarchy : PartialOrder (ClusterHierarchy X k) where
  le p q := p.scale ≤ q.scale ∧ p.comp.vertexSet ⊆ q.comp.vertexSet
  le_refl _ := ⟨le_rfl, Set.Subset.rfl⟩
  le_trans _ _ _ hpq hqr := ⟨hpq.1.trans hqr.1, hpq.2.trans hqr.2⟩
  le_antisymm p q hpq hqp := by
    rcases p with ⟨s, c⟩
    rcases q with ⟨t, d⟩
    have hst : s = t := le_antisymm hpq.1 hqp.1
    subst hst
    congr 1
    exact PathComponent.vertexSet_injective _ (Set.Subset.antisymm hpq.2 hqp.2)

theorem ClusterHierarchy.le_def (p q : ClusterHierarchy X k) :
    p ≤ q ↔ p.scale ≤ q.scale ∧ p.comp.vertexSet ⊆ q.comp.vertexSet :=
  Iff.rfl

@[grind =]
theorem ClusterHierarchy.le_iff (p q : ClusterHierarchy X k) :
    p ≤ q ↔ p.scale ≤ q.scale ∧ p.comp.vertexSet ⊆ q.comp.vertexSet :=
  Iff.rfl

end

/-- Constructor for the cluster `(s, [x]_s)` determined by an active vertex `x` at scale `s`. -/
@[expose] def ClusterHierarchy.mkVertex (X : Type u) [PseudoMetricSpace X] (k : ℕ) (s : ℝ≥0∞)
    (x : X) (hx : x ∈ (degreeRipsComplex X s k).vertices) : ClusterHierarchy X k :=
  ⟨s, componentOf (degreeRipsComplex X s k) x hx⟩

theorem ClusterHierarchy.mkVertex_scale (X : Type u) [PseudoMetricSpace X] (k : ℕ)
    (s : ℝ≥0∞) (x : X) (hx : x ∈ (degreeRipsComplex X s k).vertices) :
    (ClusterHierarchy.mkVertex X k s x hx).scale = s :=
  rfl

@[simp]
theorem ClusterHierarchy.mkVertex_comp (X : Type u) [PseudoMetricSpace X] (k : ℕ)
    (s : ℝ≥0∞) (x : X) (hx : x ∈ (degreeRipsComplex X s k).vertices) :
    (ClusterHierarchy.mkVertex X k s x hx).comp = componentOf (degreeRipsComplex X s k) x hx :=
  rfl

@[simp]
theorem ClusterHierarchy.mkVertex_vertexSet (X : Type u) [PseudoMetricSpace X] (k : ℕ)
    (s : ℝ≥0∞) (x : X) (hx : x ∈ (degreeRipsComplex X s k).vertices) :
    (ClusterHierarchy.mkVertex X k s x hx).comp.vertexSet =
      (componentOf (degreeRipsComplex X s k) x hx).vertexSet :=
  rfl

section

variable {X : Type u} [PseudoMetricSpace X] {k : ℕ}

theorem ClusterHierarchy.le_iff_exists_mapPathComponent [Finite X] [DecidableEq X]
    (p q : ClusterHierarchy X k) :
    p ≤ q ↔ ∃ h : p.scale ≤ q.scale,
      SimplicialMap.mapPathComponent (degreeRipsShift X k h) p.comp = q.comp := by
  rw [ClusterHierarchy.le_iff]
  refine ⟨fun ⟨hst, hsub⟩ ↦ ⟨hst, ?_⟩, fun ⟨hst, hmap⟩ ↦ ⟨hst, ?_⟩⟩
  · rw [degreeRipsShift_eq_inclusion]
    exact (inclusion_mapPathComponent_eq_iff (degreeRipsComplex_mono_scale hst k)
      p.comp q.comp).2 hsub
  · rw [degreeRipsShift_eq_inclusion] at hmap
    exact (inclusion_mapPathComponent_eq_iff (degreeRipsComplex_mono_scale hst k)
      p.comp q.comp).1 hmap

@[ext]
theorem ClusterHierarchy.ext_vertexSet {p q : ClusterHierarchy X k}
    (hs : p.scale = q.scale) (hv : p.comp.vertexSet = q.comp.vertexSet) : p = q :=
  le_antisymm ((ClusterHierarchy.le_iff p q).2 ⟨hs.le, hv.le⟩)
    ((ClusterHierarchy.le_iff q p).2 ⟨hs.symm.le, hv.symm.le⟩)

theorem ClusterHierarchy.mkVertex_le_iff [Finite X]
    (s : ℝ≥0∞) (x : X) (hx : x ∈ (degreeRipsComplex X s k).vertices)
    (q : ClusterHierarchy X k) :
    ClusterHierarchy.mkVertex X k s x hx ≤ q ↔ s ≤ q.scale ∧ x ∈ q.comp.vertexSet := by
  classical
  rw [ClusterHierarchy.le_iff, ClusterHierarchy.mkVertex_vertexSet,
    ClusterHierarchy.mkVertex_scale]
  refine and_congr_right fun hst ↦ ⟨fun hsub ↦ hsub (PathComponent.mem_vertexSet_self _ x hx),
    fun hxq y hy ↦ ?_⟩
  obtain ⟨hxq_vert, hcomp⟩ := (PathComponent.mem_vertexSet_iff.1 hxq)
  have hcomp_v :
      (componentOf (degreeRipsComplex X q.scale k) x hxq_vert).vertexSet = q.comp.vertexSet :=
    congrArg PathComponent.vertexSet hcomp
  rw [← hcomp_v]
  rw [PathComponent.mem_vertexSet_componentOf_iff] at hy ⊢
  exact Relation.ReflTransGen.lift id (fun a b hab ↦
    (adj_iff (K := degreeRipsComplex X q.scale k)).2
      (degreeRipsComplex_mono_scale hst k
        ((adj_iff (K := degreeRipsComplex X s k)).1 hab))) _ _ hy

private lemma ClusterHierarchy.le_of_le_of_mem [Finite X]
    {a b : ClusterHierarchy X k} (hab : a.scale ≤ b.scale) {x : X}
    (hxa : x ∈ a.comp.vertexSet) (hxb : x ∈ b.comp.vertexSet) : a ≤ b := by
  obtain ⟨hx_vert, ha_eq⟩ := PathComponent.mem_vertexSet_iff.1 hxa
  have hle := (ClusterHierarchy.mkVertex_le_iff a.scale x hx_vert b).2 ⟨hab, hxb⟩
  rwa [ClusterHierarchy.le_iff, ClusterHierarchy.mkVertex_vertexSet,
    ClusterHierarchy.mkVertex_scale, congrArg PathComponent.vertexSet ha_eq,
    ← ClusterHierarchy.le_iff] at hle

theorem ClusterHierarchy.exists_of_le_of_between [Finite X]
    {p q : ClusterHierarchy X k} (hpq : p ≤ q) {u : ℝ≥0∞} (hpu : p.scale ≤ u)
    (huq : u ≤ q.scale) :
    ∃ r : ClusterHierarchy X k, r.scale = u ∧ p ≤ r ∧ r ≤ q := by
  classical
  let r : ClusterHierarchy X k :=
    ⟨u, SimplicialMap.mapPathComponent (degreeRipsShift X k hpu) p.comp⟩
  refine ⟨r, rfl, (ClusterHierarchy.le_iff_exists_mapPathComponent p r).2 ⟨hpu, rfl⟩,
    (ClusterHierarchy.le_iff_exists_mapPathComponent r q).2 ⟨huq, ?_⟩⟩
  change (SimplicialMap.mapPathComponent (degreeRipsShift X k huq) ∘
    SimplicialMap.mapPathComponent (degreeRipsShift X k hpu)) p.comp = q.comp
  rw [← SimplicialMap.mapPathComponent_comp]
  have hcomp : (degreeRipsShift X k huq).comp (degreeRipsShift X k hpu) =
      degreeRipsShift X k hpq.1 := by
    apply DFunLike.coe_injective
    ext x
    simp only [SimplicialMap.coe_comp, coe_degreeRipsShift, Function.comp_apply, id_eq]
  rw [hcomp]
  exact ((ClusterHierarchy.le_iff_exists_mapPathComponent p q).1 hpq).2

/-- Every principal up-set in $\Gamma_k(X)$ is totally ordered. -/
theorem ClusterHierarchy.upSet_linear [Finite X] {p q₁ q₂ : ClusterHierarchy X k}
    (h₁ : p ≤ q₁) (h₂ : p ≤ q₂) : q₁ ≤ q₂ ∨ q₂ ≤ q₁ := by
  obtain ⟨x, hxp⟩ := p.comp.vertexSet_nonempty
  rcases le_total q₁.scale q₂.scale with h12 | h21
  · exact Or.inl (ClusterHierarchy.le_of_le_of_mem h12 (h₁.2 hxp) (h₂.2 hxp))
  · exact Or.inr (ClusterHierarchy.le_of_le_of_mem h21 (h₂.2 hxp) (h₁.2 hxp))

private lemma pathComponent_cast_vertexSet {α : Type*}
    {K L : PreAbstractSimplicialComplex α} (h : K = L) (c : PathComponent K) :
    (h ▸ c).vertexSet = c.vertexSet := by
  subst h
  rfl

/-- Discretize the scale coordinate of `p : ClusterHierarchy X k` to `Metric.discretizeScale`. -/
@[expose] noncomputable def ClusterHierarchy.discretize [Finite X] (p : ClusterHierarchy X k) :
    ClusterHierarchy X k :=
  ⟨Metric.discretizeScale X p.scale,
    (degreeRipsComplex_discretizeScale_eq X p.scale k).symm ▸ p.comp⟩

@[simp]
theorem ClusterHierarchy.discretize_scale [Finite X] (p : ClusterHierarchy X k) :
    p.discretize.scale = Metric.discretizeScale X p.scale :=
  rfl

@[simp]
theorem ClusterHierarchy.discretize_vertexSet [Finite X] (p : ClusterHierarchy X k) :
    p.discretize.comp.vertexSet = p.comp.vertexSet :=
  pathComponent_cast_vertexSet _ p.comp

theorem ClusterHierarchy.discretize_le [Finite X] (p : ClusterHierarchy X k) :
    p.discretize ≤ p :=
  (ClusterHierarchy.le_iff _ _).2
    ⟨Metric.discretizeScale_le X p.scale, p.discretize_vertexSet.le⟩

/-- A vertex $(t, c) \in \Gamma_k(X)$ is a *branch point* if either there exists $s_0 < t$ such
that for every $s \in [s_0, t)$ there are two distinct antecedents below $(t, c)$ at scale $s$, or
there is no antecedent below $(t, c)$ at any scale $s < t$. -/
@[expose] def ClusterHierarchy.IsBranchPoint (p : ClusterHierarchy X k) : Prop :=
  (∃ s₀ < p.scale, ∀ s ∈ Set.Ico s₀ p.scale,
    ∃ q₁ q₂ : ClusterHierarchy X k,
      q₁ ≠ q₂ ∧ q₁.scale = s ∧ q₂.scale = s ∧ q₁ ≤ p ∧ q₂ ≤ p) ∨
  (¬ ∃ q : ClusterHierarchy X k, q.scale < p.scale ∧ q ≤ p)

theorem ClusterHierarchy.isBranchPoint_def (p : ClusterHierarchy X k) :
    p.IsBranchPoint ↔
      (∃ s₀ < p.scale, ∀ s ∈ Set.Ico s₀ p.scale,
        ∃ q₁ q₂ : ClusterHierarchy X k,
          q₁ ≠ q₂ ∧ q₁.scale = s ∧ q₂.scale = s ∧ q₁ ≤ p ∧ q₂ ≤ p) ∨
      (¬ ∃ q : ClusterHierarchy X k, q.scale < p.scale ∧ q ≤ p) :=
  Iff.rfl

/-- A vertex $(t, c) \in \Gamma_k(X)$ is a *layer point* if every antecedent $(s, d) \le (t, c)$
with $s < t$ has strictly smaller vertex set $\mathrm{supp}(d) \subsetneq \mathrm{supp}(c)$, or
equivalently there is no antecedent at scale $s < t$. -/
@[expose] def ClusterHierarchy.IsLayerPoint (p : ClusterHierarchy X k) : Prop :=
  (∀ q : ClusterHierarchy X k, q ≤ p → q.scale < p.scale →
    q.comp.vertexSet ⊂ p.comp.vertexSet) ∨
  (¬ ∃ q : ClusterHierarchy X k, q.scale < p.scale ∧ q ≤ p)

theorem ClusterHierarchy.isLayerPoint_def (p : ClusterHierarchy X k) :
    p.IsLayerPoint ↔
      (∀ q : ClusterHierarchy X k, q ≤ p → q.scale < p.scale →
        q.comp.vertexSet ⊂ p.comp.vertexSet) ∨
      (¬ ∃ q : ClusterHierarchy X k, q.scale < p.scale ∧ q ≤ p) :=
  Iff.rfl

theorem ClusterHierarchy.isLayerPoint_iff_forall (p : ClusterHierarchy X k) :
    p.IsLayerPoint ↔
      ∀ q : ClusterHierarchy X k, q ≤ p → q.scale < p.scale →
        q.comp.vertexSet ⊂ p.comp.vertexSet := by
  refine ⟨fun h q hqp hlt ↦ ?_, fun h ↦ Or.inl h⟩
  rcases h with h1 | h2
  · exact h1 q hqp hlt
  · exact absurd ⟨q, hlt, hqp⟩ h2

theorem ClusterHierarchy.isLayerPoint_iff_ncard [Finite X] (p : ClusterHierarchy X k) :
    p.IsLayerPoint ↔
      ∀ q : ClusterHierarchy X k, q ≤ p → q.scale < p.scale →
        q.comp.vertexSet.ncard < p.comp.vertexSet.ncard := by
  rw [ClusterHierarchy.isLayerPoint_iff_forall]
  refine forall₃_congr fun q hqp _ ↦ ?_
  exact ⟨fun hss ↦ Set.ncard_lt_ncard hss (Set.toFinite _),
    fun hlt ↦ Set.ssubset_iff_subset_ne.2
      ⟨hqp.2, fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt⟩⟩

end

end ClusterHierarchyDefs

section Subposets

/-- The subposet $\mathrm{Br}_k(X) \subseteq \Gamma_k(X)$ of branch points. -/
abbrev BranchPoint (X : Type u) [PseudoMetricSpace X] (k : ℕ) :=
  {p : ClusterHierarchy X k // p.IsBranchPoint}

/-- The subposet $\mathrm{L}_k(X) \subseteq \Gamma_k(X)$ of layer points. -/
abbrev LayerPoint (X : Type u) [PseudoMetricSpace X] (k : ℕ) :=
  {p : ClusterHierarchy X k // p.IsLayerPoint}

section

variable {X : Type u} [PseudoMetricSpace X] {k : ℕ}

theorem ClusterHierarchy.IsLayerPoint.scale_mem_extendedDistSet [Finite X]
    {p : ClusterHierarchy X k} (hp : p.IsLayerPoint) :
    p.scale ∈ Metric.extendedDistSet X := by
  by_cases hmem : p.scale ∈ Metric.extendedDistSet X
  · exact hmem
  · exfalso
    have hle : p.discretize.scale ≤ p.scale := Metric.discretizeScale_le X p.scale
    have hlt : p.discretize.scale < p.scale :=
      lt_of_le_of_ne hle fun heq ↦ hmem (heq ▸ Metric.discretizeScale_mem X p.scale)
    have hss := (ClusterHierarchy.isLayerPoint_iff_forall p).1 hp p.discretize p.discretize_le hlt
    rw [p.discretize_vertexSet] at hss
    exact ssubset_irrefl _ hss

private lemma ClusterHierarchy.disjoint_vertexSet_of_ne_of_scale_eq
    {p q : ClusterHierarchy X k} (hne : p ≠ q) (hs : p.scale = q.scale) :
    Disjoint p.comp.vertexSet q.comp.vertexSet := by
  rcases p with ⟨s, c⟩
  rcases q with ⟨t, d⟩
  dsimp at hs
  subst hs
  refine PathComponent.disjoint_vertexSet_of_ne fun hcd ↦ hne ?_
  have hcd' : c = d := hcd
  subst hcd'
  rfl

theorem ClusterHierarchy.IsBranchPoint.isLayerPoint [Finite X]
    {p : ClusterHierarchy X k} (hp : p.IsBranchPoint) :
    p.IsLayerPoint := by
  classical
  rcases hp with ⟨s₀, hs₀, hbr⟩ | hnone
  · rw [ClusterHierarchy.isLayerPoint_iff_forall]
    intro q hqp hqs
    obtain ⟨x, hxq⟩ := q.comp.vertexSet_nonempty
    let s' : ℝ≥0∞ := max q.scale s₀
    have hs'_ge_q : q.scale ≤ s' := le_max_left _ _
    have hs'_mem : s' ∈ Set.Ico s₀ p.scale := ⟨le_max_right _ _, max_lt hqs hs₀⟩
    obtain ⟨q₁, q₂, hne, hq₁s, hq₂s, hq₁p, hq₂p⟩ := hbr s' hs'_mem
    have hxs' : x ∈ (degreeRipsComplex X s' k).vertices :=
      vertices_mono (degreeRipsComplex_mono_scale hs'_ge_q k)
        (q.comp.vertexSet_subset_vertices hxq)
    let q' : ClusterHierarchy X k := ClusterHierarchy.mkVertex X k s' x hxs'
    have hqq' : q ≤ q' := by
      refine (ClusterHierarchy.le_iff q q').2 ⟨hs'_ge_q, fun y hy ↦ ?_⟩
      obtain ⟨hxqv, hcomp⟩ := PathComponent.mem_vertexSet_iff.1 hxq
      rw [← hcomp, PathComponent.mem_vertexSet_componentOf_iff] at hy
      rw [ClusterHierarchy.mkVertex_vertexSet, PathComponent.mem_vertexSet_componentOf_iff]
      exact Relation.ReflTransGen.lift id (fun a b hab ↦
        (adj_iff (K := degreeRipsComplex X s' k)).2
          (degreeRipsComplex_mono_scale hs'_ge_q k
            ((adj_iff (K := degreeRipsComplex X q.scale k)).1 hab))) _ _ hy
    have hq_ne : q' ≠ q₁ ∨ q' ≠ q₂ := by
      by_cases h1 : q' = q₁
      · exact Or.inr fun h2 ↦ hne (h1.symm.trans h2)
      · exact Or.inl h1
    refine Set.ssubset_iff_subset_ne.2 ⟨hqp.2, fun heq ↦ ?_⟩
    rcases hq_ne with hne1 | hne2
    · obtain ⟨y, hy⟩ := q₁.comp.vertexSet_nonempty
      have hyq' : y ∈ q'.comp.vertexSet := hqq'.2 (heq.symm ▸ (hq₁p.2 hy))
      exact (Set.disjoint_left.1
        (ClusterHierarchy.disjoint_vertexSet_of_ne_of_scale_eq hne1 hq₁s.symm) hyq' hy).elim
    · obtain ⟨y, hy⟩ := q₂.comp.vertexSet_nonempty
      have hyq' : y ∈ q'.comp.vertexSet := hqq'.2 (heq.symm ▸ (hq₂p.2 hy))
      exact (Set.disjoint_left.1
        (ClusterHierarchy.disjoint_vertexSet_of_ne_of_scale_eq hne2 hq₂s.symm) hyq' hy).elim
  · exact Or.inr hnone

theorem ClusterHierarchy.isBranchPoint_iff_isLayerPoint_zero [Finite X]
    (p : ClusterHierarchy X 0) :
    p.IsBranchPoint ↔ p.IsLayerPoint := by
  refine ⟨ClusterHierarchy.IsBranchPoint.isLayerPoint, fun hp ↦ ?_⟩
  rcases hp with hlayer | hnone
  · by_cases hex : ∃ q : ClusterHierarchy X 0, q.scale < p.scale ∧ q ≤ p
    · obtain ⟨q₀, hq₀s, _⟩ := hex
      refine Or.inl ⟨q₀.scale, hq₀s, fun s hs ↦ ?_⟩
      obtain ⟨x, hxp⟩ := p.comp.vertexSet_nonempty
      have hall_s : ∀ w : X, w ∈ (degreeRipsComplex X s 0).vertices := by
        intro w
        rw [degreeRipsComplex_zero_eq_closedVietorisRipsComplex, vertices_closedVietorisRipsComplex]
        exact Set.mem_univ w
      let q₁ : ClusterHierarchy X 0 := ClusterHierarchy.mkVertex X 0 s x (hall_s x)
      have hq₁p : q₁ ≤ p :=
        (ClusterHierarchy.mkVertex_le_iff s x (hall_s x) p).2 ⟨hs.2.le, hxp⟩
      have hss : q₁.comp.vertexSet ⊂ p.comp.vertexSet := hlayer q₁ hq₁p hs.2
      obtain ⟨y, hyp, hy_not⟩ := Set.exists_of_ssubset hss
      let q₂ : ClusterHierarchy X 0 := ClusterHierarchy.mkVertex X 0 s y (hall_s y)
      have hq₂p : q₂ ≤ p :=
        (ClusterHierarchy.mkVertex_le_iff s y (hall_s y) p).2 ⟨hs.2.le, hyp⟩
      refine ⟨q₁, q₂, fun heq ↦ hy_not ?_, rfl, rfl, hq₁p, hq₂p⟩
      have hyq₂ : y ∈ q₂.comp.vertexSet := PathComponent.mem_vertexSet_self _ y (hall_s y)
      rwa [heq]
    · exact Or.inr hex
  · exact Or.inr hnone

instance instFiniteLayerPoint [Finite X] : Finite (LayerPoint X k) := by
  classical
  let f : LayerPoint X k → Metric.extendedDistSet X × Set X :=
    fun p ↦ (⟨p.1.scale, p.2.scale_mem_extendedDistSet⟩, p.1.comp.vertexSet)
  refine Finite.of_injective f fun p q h ↦ ?_
  have hs : p.1.scale = q.1.scale := Subtype.ext_iff.1 (Prod.mk.inj h).1
  have hv : p.1.comp.vertexSet = q.1.comp.vertexSet := (Prod.mk.inj h).2
  exact Subtype.ext (ClusterHierarchy.ext_vertexSet hs hv)

instance instFiniteBranchPoint [Finite X] : Finite (BranchPoint X k) :=
  Finite.of_injective (fun p : BranchPoint X k ↦ (⟨p.1, p.2.isLayerPoint⟩ : LayerPoint X k))
    fun _ _ h ↦ Subtype.ext (congrArg (fun p : LayerPoint X k ↦ p.1) h)

end

/-- Canonical poset embedding $\mathrm{L}_k(X) \hookrightarrow \Gamma_k(X)$. -/
@[expose] def LayerPoint.coeOrderHom (X : Type u) [PseudoMetricSpace X] (k : ℕ) :
    LayerPoint X k →o ClusterHierarchy X k where
  toFun := Subtype.val
  monotone' _ _ h := h

/-- Canonical poset embedding $\mathrm{Br}_k(X) \hookrightarrow \Gamma_k(X)$. -/
@[expose] def BranchPoint.coeOrderHom (X : Type u) [PseudoMetricSpace X] (k : ℕ) :
    BranchPoint X k →o ClusterHierarchy X k where
  toFun := Subtype.val
  monotone' _ _ h := h

/-- Canonical poset embedding $\mathrm{Br}_k(X) \hookrightarrow \mathrm{L}_k(X)$. -/
@[expose] def BranchPoint.toLayerPoint (X : Type u) [PseudoMetricSpace X] (k : ℕ) [Finite X] :
    BranchPoint X k →o LayerPoint X k where
  toFun p := ⟨p.1, p.2.isLayerPoint⟩
  monotone' _ _ h := h

end Subposets

/-! ### 2. Join-semilattice calculus and maximal layer/branch points -/

section OrderCalculus

variable {X : Type u} [PseudoMetricSpace X] {k : ℕ}

theorem ClusterHierarchy.eq_of_le_of_scale_le {p q : ClusterHierarchy X k}
    (hpq : p ≤ q) (hqp : q.scale ≤ p.scale) : p = q := by
  have hs : p.scale = q.scale := le_antisymm hpq.1 hqp
  rcases p with ⟨sp, cp⟩
  rcases q with ⟨sq, cq⟩
  dsimp at hs
  subst hs
  congr 1
  obtain ⟨x, hxp⟩ := cp.vertexSet_nonempty
  have hxq : x ∈ cq.vertexSet := hpq.2 hxp
  exact (PathComponent.componentOf_eq_of_mem (cp.vertexSet_subset_vertices hxp) hxp).symm.trans
    (PathComponent.componentOf_eq_of_mem (cp.vertexSet_subset_vertices hxp) hxq)

private lemma componentOf_eq_of_complex_eq {α : Type*}
    {K L : PreAbstractSimplicialComplex α} (h : K = L) {x y : α}
    (hxK : x ∈ K.vertices) (hyK : y ∈ K.vertices)
    (hxL : x ∈ L.vertices) (hyL : y ∈ L.vertices)
    (heq : componentOf L x hxL = componentOf L y hyL) :
    componentOf K x hxK = componentOf K y hyK := by
  subst h
  exact heq

private lemma ClusterHierarchy.degreeRipsComplex_eq_of_discretizeScale_le [Finite X]
    {a b : ℝ≥0∞} (hab : a ≤ b) (hba : Metric.discretizeScale X b ≤ a) (k : ℕ) :
    degreeRipsComplex X a k = degreeRipsComplex X b k := by
  refine le_antisymm (degreeRipsComplex_mono_scale hab k) ?_
  rw [← degreeRipsComplex_discretizeScale_eq X b k]
  exact degreeRipsComplex_mono_scale hba k

private lemma ClusterHierarchy.le_mkVertex_of_le_of_mem [Finite X]
    {p : ClusterHierarchy X k} (s : ℝ≥0∞) {x : X}
    (hx : x ∈ (degreeRipsComplex X s k).vertices)
    (hps : p.scale ≤ s) (hxp : x ∈ p.comp.vertexSet) :
    p ≤ ClusterHierarchy.mkVertex X k s x hx :=
  ClusterHierarchy.le_of_le_of_mem hps hxp
    (by rw [ClusterHierarchy.mkVertex_vertexSet]; exact PathComponent.mem_vertexSet_self _ x hx)

/-- Finite set of candidate join scales at which `p₁` and `p₂` share a path component. -/
private noncomputable def ClusterHierarchy.joinScaleFinset [Finite X]
    (p₁ p₂ : ClusterHierarchy X k) : Finset ℝ≥0∞ := by
  classical
  let m : ℝ≥0∞ := max p₁.scale p₂.scale
  let x₁ : X := p₁.comp.vertexSet_nonempty.some
  let x₂ : X := p₂.comp.vertexSet_nonempty.some
  exact (Metric.extendedDistSet X).filter fun u ↦
    ∃ (hx₁u : x₁ ∈ (degreeRipsComplex X u k).vertices)
      (hx₂u : x₂ ∈ (degreeRipsComplex X u k).vertices),
      m ≤ u ∧
      componentOf (degreeRipsComplex X u k) x₁ hx₁u =
        componentOf (degreeRipsComplex X u k) x₂ hx₂u

private lemma ClusterHierarchy.mem_joinScaleFinset [Finite X]
    {p₁ p₂ : ClusterHierarchy X k} {u : ℝ≥0∞} (hu : u ∈ Metric.extendedDistSet X)
    (hmu : max p₁.scale p₂.scale ≤ u)
    (hx₁u : p₁.comp.vertexSet_nonempty.some ∈ (degreeRipsComplex X u k).vertices)
    (hx₂u : p₂.comp.vertexSet_nonempty.some ∈ (degreeRipsComplex X u k).vertices)
    (heq : componentOf (degreeRipsComplex X u k) p₁.comp.vertexSet_nonempty.some hx₁u =
      componentOf (degreeRipsComplex X u k) p₂.comp.vertexSet_nonempty.some hx₂u) :
    u ∈ ClusterHierarchy.joinScaleFinset p₁ p₂ := by
  classical
  exact Finset.mem_filter.2 ⟨hu, hx₁u, hx₂u, hmu, heq⟩

private lemma ClusterHierarchy.joinScaleFinset_nonempty_of_not_same [Finite X]
    {p₁ p₂ : ClusterHierarchy X k}
    (hsame : ¬ ∃ (hx₁m : p₁.comp.vertexSet_nonempty.some ∈
        (degreeRipsComplex X (max p₁.scale p₂.scale) k).vertices)
      (hx₂m : p₂.comp.vertexSet_nonempty.some ∈
        (degreeRipsComplex X (max p₁.scale p₂.scale) k).vertices),
      componentOf (degreeRipsComplex X (max p₁.scale p₂.scale) k)
          p₁.comp.vertexSet_nonempty.some hx₁m =
        componentOf (degreeRipsComplex X (max p₁.scale p₂.scale) k)
          p₂.comp.vertexSet_nonempty.some hx₂m) :
    (ClusterHierarchy.joinScaleFinset p₁ p₂).Nonempty := by
  let m : ℝ≥0∞ := max p₁.scale p₂.scale
  let x₁ : X := p₁.comp.vertexSet_nonempty.some
  let x₂ : X := p₂.comp.vertexSet_nonempty.some
  have hx₁m : x₁ ∈ (degreeRipsComplex X m k).vertices :=
    vertices_mono (degreeRipsComplex_mono_scale (le_max_left _ _) k)
      (p₁.comp.vertexSet_subset_vertices p₁.comp.vertexSet_nonempty.some_mem)
  have hx₂m : x₂ ∈ (degreeRipsComplex X m k).vertices :=
    vertices_mono (degreeRipsComplex_mono_scale (le_max_right _ _) k)
      (p₂.comp.vertexSet_subset_vertices p₂.comp.vertexSet_nonempty.some_mem)
  let R : ℝ≥0∞ := Metric.discretizeScale X ⊤
  have hmR : m ≤ R := by
    by_contra hlt
    rw [not_le] at hlt
    have heq_m : degreeRipsComplex X m k = degreeRipsComplex X ⊤ k :=
      @degreeRipsComplex_eq_top_of_le X _ _ _ hlt.le k
    exact hsame ⟨hx₁m, hx₂m, componentOf_eq_of_complex_eq heq_m hx₁m hx₂m
      (heq_m ▸ hx₁m) (heq_m ▸ hx₂m) (Subsingleton.elim _ _)⟩
  have heq_R : degreeRipsComplex X R k = degreeRipsComplex X ⊤ k :=
    degreeRipsComplex_discretizeScale_eq X ⊤ k
  have hx₁R : x₁ ∈ (degreeRipsComplex X R k).vertices :=
    vertices_mono (degreeRipsComplex_mono_scale ((le_max_left _ _).trans hmR) k)
      (p₁.comp.vertexSet_subset_vertices p₁.comp.vertexSet_nonempty.some_mem)
  have hx₂R : x₂ ∈ (degreeRipsComplex X R k).vertices :=
    vertices_mono (degreeRipsComplex_mono_scale ((le_max_right _ _).trans hmR) k)
      (p₂.comp.vertexSet_subset_vertices p₂.comp.vertexSet_nonempty.some_mem)
  refine ⟨R, ClusterHierarchy.mem_joinScaleFinset (Metric.discretizeScale_mem X ⊤) hmR hx₁R hx₂R ?_⟩
  exact componentOf_eq_of_complex_eq heq_R hx₁R hx₂R
    (heq_R ▸ hx₁R) (heq_R ▸ hx₂R) (Subsingleton.elim _ _)

/-- Explicit join construction on `ClusterHierarchy X k`. -/
noncomputable def ClusterHierarchy.supAux [Finite X]
    (p₁ p₂ : ClusterHierarchy X k) : ClusterHierarchy X k := by
  classical
  let m : ℝ≥0∞ := max p₁.scale p₂.scale
  let x₁ : X := p₁.comp.vertexSet_nonempty.some
  let x₂ : X := p₂.comp.vertexSet_nonempty.some
  by_cases hsame :
      ∃ (hx₁m : x₁ ∈ (degreeRipsComplex X m k).vertices)
        (hx₂m : x₂ ∈ (degreeRipsComplex X m k).vertices),
        componentOf (degreeRipsComplex X m k) x₁ hx₁m =
          componentOf (degreeRipsComplex X m k) x₂ hx₂m
  · exact ClusterHierarchy.mkVertex X k m x₁ hsame.choose
  · have hU_ne := ClusterHierarchy.joinScaleFinset_nonempty_of_not_same hsame
    let u : ℝ≥0∞ := (ClusterHierarchy.joinScaleFinset p₁ p₂).min' hU_ne
    have hu_mem := (Finset.mem_filter.1
      (Finset.min'_mem (ClusterHierarchy.joinScaleFinset p₁ p₂) hU_ne)).2
    exact ClusterHierarchy.mkVertex X k u x₁ hu_mem.choose

private lemma ClusterHierarchy.le_supAux_left [Finite X] (p₁ p₂ : ClusterHierarchy X k) :
    p₁ ≤ ClusterHierarchy.supAux p₁ p₂ := by
  classical
  dsimp only [ClusterHierarchy.supAux]
  split_ifs with hsame
  · exact ClusterHierarchy.le_mkVertex_of_le_of_mem _ hsame.choose (le_max_left _ _)
      p₁.comp.vertexSet_nonempty.some_mem
  · have hU_ne := ClusterHierarchy.joinScaleFinset_nonempty_of_not_same hsame
    have hu_mem := (Finset.mem_filter.1
      (Finset.min'_mem (ClusterHierarchy.joinScaleFinset p₁ p₂) hU_ne)).2
    exact ClusterHierarchy.le_mkVertex_of_le_of_mem _ hu_mem.choose
      ((le_max_left _ _).trans hu_mem.choose_spec.choose_spec.1)
      p₁.comp.vertexSet_nonempty.some_mem

private lemma ClusterHierarchy.le_supAux_right [Finite X] (p₁ p₂ : ClusterHierarchy X k) :
    p₂ ≤ ClusterHierarchy.supAux p₁ p₂ := by
  classical
  dsimp only [ClusterHierarchy.supAux]
  split_ifs with hsame
  · have hmk_eq : ClusterHierarchy.mkVertex X k (max p₁.scale p₂.scale)
        p₁.comp.vertexSet_nonempty.some hsame.choose =
        ClusterHierarchy.mkVertex X k (max p₁.scale p₂.scale)
          p₂.comp.vertexSet_nonempty.some hsame.choose_spec.choose :=
      ClusterHierarchy.ext_vertexSet rfl (by
        rw [ClusterHierarchy.mkVertex_vertexSet, ClusterHierarchy.mkVertex_vertexSet]
        exact congrArg PathComponent.vertexSet hsame.choose_spec.choose_spec)
    rw [hmk_eq]
    exact ClusterHierarchy.le_mkVertex_of_le_of_mem _ hsame.choose_spec.choose
      (le_max_right p₁.scale p₂.scale) p₂.comp.vertexSet_nonempty.some_mem
  · have hU_ne := ClusterHierarchy.joinScaleFinset_nonempty_of_not_same hsame
    have hu_mem := (Finset.mem_filter.1
      (Finset.min'_mem (ClusterHierarchy.joinScaleFinset p₁ p₂) hU_ne)).2
    have hmk_eq : ClusterHierarchy.mkVertex X k _ p₁.comp.vertexSet_nonempty.some hu_mem.choose =
        ClusterHierarchy.mkVertex X k _ p₂.comp.vertexSet_nonempty.some
          hu_mem.choose_spec.choose :=
      ClusterHierarchy.ext_vertexSet rfl (by
        rw [ClusterHierarchy.mkVertex_vertexSet, ClusterHierarchy.mkVertex_vertexSet]
        exact congrArg PathComponent.vertexSet hu_mem.choose_spec.choose_spec.2)
    rw [hmk_eq]
    exact ClusterHierarchy.le_mkVertex_of_le_of_mem _ hu_mem.choose_spec.choose
      ((le_max_right p₁.scale p₂.scale).trans hu_mem.choose_spec.choose_spec.1)
      p₂.comp.vertexSet_nonempty.some_mem

private lemma ClusterHierarchy.supAux_le [Finite X] {p₁ p₂ q : ClusterHierarchy X k}
    (h₁ : p₁ ≤ q) (h₂ : p₂ ≤ q) : ClusterHierarchy.supAux p₁ p₂ ≤ q := by
  classical
  let m : ℝ≥0∞ := max p₁.scale p₂.scale
  have hmq : m ≤ q.scale := max_le h₁.1 h₂.1
  let x₁ : X := p₁.comp.vertexSet_nonempty.some
  let x₂ : X := p₂.comp.vertexSet_nonempty.some
  have hx₁q : x₁ ∈ q.comp.vertexSet := h₁.2 p₁.comp.vertexSet_nonempty.some_mem
  have hx₂q : x₂ ∈ q.comp.vertexSet := h₂.2 p₂.comp.vertexSet_nonempty.some_mem
  dsimp only [ClusterHierarchy.supAux]
  split_ifs with hsame
  · exact (ClusterHierarchy.mkVertex_le_iff _ _ _ q).2 ⟨hmq, hx₁q⟩
  · refine (ClusterHierarchy.mkVertex_le_iff _ _ _ q).2 ⟨?_, hx₁q⟩
    let v : ℝ≥0∞ := Metric.discretizeScale X q.scale
    have hmv : m ≤ v := by
      by_contra hlt
      rw [not_le] at hlt
      have heq_mq := ClusterHierarchy.degreeRipsComplex_eq_of_discretizeScale_le hmq hlt.le k
      have hx₁m : x₁ ∈ (degreeRipsComplex X m k).vertices :=
        heq_mq.symm ▸ q.comp.vertexSet_subset_vertices hx₁q
      have hx₂m : x₂ ∈ (degreeRipsComplex X m k).vertices :=
        heq_mq.symm ▸ q.comp.vertexSet_subset_vertices hx₂q
      exact hsame ⟨hx₁m, hx₂m, componentOf_eq_of_complex_eq heq_mq hx₁m hx₂m
        (q.comp.vertexSet_subset_vertices hx₁q) (q.comp.vertexSet_subset_vertices hx₂q)
        ((PathComponent.componentOf_eq_of_mem _ hx₁q).trans
          (PathComponent.componentOf_eq_of_mem _ hx₂q).symm)⟩
    have heq_vq := degreeRipsComplex_discretizeScale_eq X q.scale k
    have hx₁v : x₁ ∈ (degreeRipsComplex X v k).vertices :=
      heq_vq.symm ▸ q.comp.vertexSet_subset_vertices hx₁q
    have hx₂v : x₂ ∈ (degreeRipsComplex X v k).vertices :=
      heq_vq.symm ▸ q.comp.vertexSet_subset_vertices hx₂q
    have hv_mem : v ∈ ClusterHierarchy.joinScaleFinset p₁ p₂ :=
      ClusterHierarchy.mem_joinScaleFinset (Metric.discretizeScale_mem X q.scale) hmv hx₁v hx₂v
        (componentOf_eq_of_complex_eq heq_vq hx₁v hx₂v
          (q.comp.vertexSet_subset_vertices hx₁q) (q.comp.vertexSet_subset_vertices hx₂q)
          ((PathComponent.componentOf_eq_of_mem _ hx₁q).trans
            (PathComponent.componentOf_eq_of_mem _ hx₂q).symm))
    exact (Finset.min'_le _ v hv_mem).trans (Metric.discretizeScale_le X q.scale)

noncomputable instance instSemilatticeSupClusterHierarchy [Finite X] :
    SemilatticeSup (ClusterHierarchy X k) where
  sup := ClusterHierarchy.supAux
  le_sup_left a b := by exact ClusterHierarchy.le_supAux_left a b
  le_sup_right a b := by exact ClusterHierarchy.le_supAux_right a b
  sup_le a b c h₁ h₂ := by exact ClusterHierarchy.supAux_le h₁ h₂

theorem ClusterHierarchy.supAux_eq_sup [Finite X] (p₁ p₂ : ClusterHierarchy X k) :
    p₁.supAux p₂ = p₁ ⊔ p₂ := by
  rfl

private theorem ClusterHierarchy.sup_eq_of_same [Finite X] {p₁ p₂ : ClusterHierarchy X k}
    (hsame : ∃ (hx₁m : p₁.comp.vertexSet_nonempty.some ∈
        (degreeRipsComplex X (max p₁.scale p₂.scale) k).vertices)
      (hx₂m : p₂.comp.vertexSet_nonempty.some ∈
        (degreeRipsComplex X (max p₁.scale p₂.scale) k).vertices),
      componentOf (degreeRipsComplex X (max p₁.scale p₂.scale) k)
          p₁.comp.vertexSet_nonempty.some hx₁m =
        componentOf (degreeRipsComplex X (max p₁.scale p₂.scale) k)
          p₂.comp.vertexSet_nonempty.some hx₂m) :
    p₁ ⊔ p₂ = p₁ ∨ p₁ ⊔ p₂ = p₂ := by
  classical
  have hsup : p₁ ⊔ p₂ = ClusterHierarchy.supAux p₁ p₂ := rfl
  have hscale : (p₁ ⊔ p₂).scale = max p₁.scale p₂.scale := by
    rw [hsup]
    dsimp only [ClusterHierarchy.supAux]
    split_ifs with h
    · rfl
    · exact absurd hsame h
  rcases le_total p₁.scale p₂.scale with h12 | h21
  · exact Or.inr (ClusterHierarchy.eq_of_le_of_scale_le le_sup_right
      (hscale ▸ (max_eq_right h12).le)).symm
  · exact Or.inl (ClusterHierarchy.eq_of_le_of_scale_le le_sup_left
      (hscale ▸ (max_eq_left h21).le)).symm

private theorem ClusterHierarchy.isBranchPoint_sup_of_not_same [Finite X]
    {p₁ p₂ : ClusterHierarchy X k}
    (hsame : ¬ ∃ (hx₁m : p₁.comp.vertexSet_nonempty.some ∈
        (degreeRipsComplex X (max p₁.scale p₂.scale) k).vertices)
      (hx₂m : p₂.comp.vertexSet_nonempty.some ∈
        (degreeRipsComplex X (max p₁.scale p₂.scale) k).vertices),
      componentOf (degreeRipsComplex X (max p₁.scale p₂.scale) k)
          p₁.comp.vertexSet_nonempty.some hx₁m =
        componentOf (degreeRipsComplex X (max p₁.scale p₂.scale) k)
          p₂.comp.vertexSet_nonempty.some hx₂m) :
    (p₁ ⊔ p₂).IsBranchPoint := by
  classical
  let m : ℝ≥0∞ := max p₁.scale p₂.scale
  let x₁ : X := p₁.comp.vertexSet_nonempty.some
  let hx₁ : x₁ ∈ p₁.comp.vertexSet := p₁.comp.vertexSet_nonempty.some_mem
  let x₂ : X := p₂.comp.vertexSet_nonempty.some
  let hx₂ : x₂ ∈ p₂.comp.vertexSet := p₂.comp.vertexSet_nonempty.some_mem
  have hx₁m : x₁ ∈ (degreeRipsComplex X m k).vertices :=
    vertices_mono (degreeRipsComplex_mono_scale (le_max_left _ _) k)
      (p₁.comp.vertexSet_subset_vertices hx₁)
  have hx₂m : x₂ ∈ (degreeRipsComplex X m k).vertices :=
    vertices_mono (degreeRipsComplex_mono_scale (le_max_right _ _) k)
      (p₂.comp.vertexSet_subset_vertices hx₂)
  have hsame' : componentOf (degreeRipsComplex X m k) x₁ hx₁m ≠
      componentOf (degreeRipsComplex X m k) x₂ hx₂m :=
    fun h ↦ hsame ⟨hx₁m, hx₂m, h⟩
  have hsup : p₁ ⊔ p₂ = ClusterHierarchy.supAux p₁ p₂ := rfl
  rw [hsup]
  dsimp only [ClusterHierarchy.supAux]
  split_ifs with h
  · exact absurd h hsame
  · have hU_ne := ClusterHierarchy.joinScaleFinset_nonempty_of_not_same hsame
    let U := ClusterHierarchy.joinScaleFinset p₁ p₂
    let u : ℝ≥0∞ := U.min' hU_ne
    have hu_mem := (Finset.mem_filter.1 (Finset.min'_mem U hU_ne)).2
    have hmu : m < u := by
      refine lt_of_le_of_ne hu_mem.choose_spec.choose_spec.1 fun heq ↦ hsame' ?_
      exact componentOf_eq_of_complex_eq (congrArg (fun s ↦ degreeRipsComplex X s k) heq)
        hx₁m hx₂m hu_mem.choose hu_mem.choose_spec.choose hu_mem.choose_spec.choose_spec.2
    refine Or.inl ⟨m, hmu, fun w hw ↦ ?_⟩
    have hx₁w : x₁ ∈ (degreeRipsComplex X w k).vertices :=
      vertices_mono (degreeRipsComplex_mono_scale ((le_max_left _ _).trans hw.1) k)
        (p₁.comp.vertexSet_subset_vertices hx₁)
    have hx₂w : x₂ ∈ (degreeRipsComplex X w k).vertices :=
      vertices_mono (degreeRipsComplex_mono_scale ((le_max_right _ _).trans hw.1) k)
        (p₂.comp.vertexSet_subset_vertices hx₂)
    let q₁ : ClusterHierarchy X k := ClusterHierarchy.mkVertex X k w x₁ hx₁w
    let q₂ : ClusterHierarchy X k := ClusterHierarchy.mkVertex X k w x₂ hx₂w
    refine ⟨q₁, q₂, fun hq ↦ ?_, rfl, rfl, ?_, ?_⟩
    · have hv := congrArg (fun p : ClusterHierarchy X k ↦ p.comp.vertexSet) hq
      rw [ClusterHierarchy.mkVertex_vertexSet, ClusterHierarchy.mkVertex_vertexSet] at hv
      have hcomp_w : componentOf (degreeRipsComplex X w k) x₁ hx₁w =
          componentOf (degreeRipsComplex X w k) x₂ hx₂w :=
        PathComponent.vertexSet_injective _ hv
      let w' : ℝ≥0∞ := Metric.discretizeScale X w
      have hmw' : m ≤ w' := by
        by_contra hlt
        rw [not_le] at hlt
        have heq_mw := ClusterHierarchy.degreeRipsComplex_eq_of_discretizeScale_le hw.1 hlt.le k
        exact hsame' (componentOf_eq_of_complex_eq heq_mw hx₁m hx₂m hx₁w hx₂w hcomp_w)
      have heq_w'w := degreeRipsComplex_discretizeScale_eq X w k
      have hx₁w' : x₁ ∈ (degreeRipsComplex X w' k).vertices := heq_w'w.symm ▸ hx₁w
      have hx₂w' : x₂ ∈ (degreeRipsComplex X w' k).vertices := heq_w'w.symm ▸ hx₂w
      have hw'_mem : w' ∈ U :=
        ClusterHierarchy.mem_joinScaleFinset (Metric.discretizeScale_mem X w) hmw' hx₁w' hx₂w'
          (componentOf_eq_of_complex_eq heq_w'w hx₁w' hx₂w' hx₁w hx₂w hcomp_w)
      have huw' : u ≤ w' := Finset.min'_le U w' hw'_mem
      exact absurd ((huw'.trans (Metric.discretizeScale_le X w)).trans_lt hw.2) (lt_irrefl u)
    · rw [ClusterHierarchy.mkVertex_le_iff]
      exact ⟨hw.2.le, PathComponent.mem_vertexSet_self _ _ _⟩
    · rw [ClusterHierarchy.mkVertex_le_iff]
      refine ⟨hw.2.le, ?_⟩
      rw [ClusterHierarchy.mkVertex_vertexSet]
      change x₂ ∈
        (componentOf (degreeRipsComplex X (U.min' hU_ne) k) x₁ hu_mem.choose).vertexSet
      rw [congrArg PathComponent.vertexSet hu_mem.choose_spec.choose_spec.2]
      exact PathComponent.mem_vertexSet_self _ _ _

/-- The least upper bound of two layer points in $\Gamma_k(X)$ is a layer point. -/
theorem ClusterHierarchy.IsLayerPoint.sup [Finite X] {p₁ p₂ : ClusterHierarchy X k}
    (h₁ : p₁.IsLayerPoint) (h₂ : p₂.IsLayerPoint) : (p₁ ⊔ p₂).IsLayerPoint := by
  classical
  by_cases hsame :
      ∃ (hx₁m : p₁.comp.vertexSet_nonempty.some ∈
          (degreeRipsComplex X (max p₁.scale p₂.scale) k).vertices)
        (hx₂m : p₂.comp.vertexSet_nonempty.some ∈
          (degreeRipsComplex X (max p₁.scale p₂.scale) k).vertices),
        componentOf (degreeRipsComplex X (max p₁.scale p₂.scale) k)
            p₁.comp.vertexSet_nonempty.some hx₁m =
          componentOf (degreeRipsComplex X (max p₁.scale p₂.scale) k)
            p₂.comp.vertexSet_nonempty.some hx₂m
  · rcases ClusterHierarchy.sup_eq_of_same hsame with h | h <;> rw [h] <;> assumption
  · exact (ClusterHierarchy.isBranchPoint_sup_of_not_same hsame).isLayerPoint

/-- The least upper bound of two branch points in $\Gamma_k(X)$ is a branch point. -/
theorem ClusterHierarchy.IsBranchPoint.sup [Finite X] {p₁ p₂ : ClusterHierarchy X k}
    (h₁ : p₁.IsBranchPoint) (h₂ : p₂.IsBranchPoint) : (p₁ ⊔ p₂).IsBranchPoint := by
  classical
  by_cases hsame :
      ∃ (hx₁m : p₁.comp.vertexSet_nonempty.some ∈
          (degreeRipsComplex X (max p₁.scale p₂.scale) k).vertices)
        (hx₂m : p₂.comp.vertexSet_nonempty.some ∈
          (degreeRipsComplex X (max p₁.scale p₂.scale) k).vertices),
        componentOf (degreeRipsComplex X (max p₁.scale p₂.scale) k)
            p₁.comp.vertexSet_nonempty.some hx₁m =
          componentOf (degreeRipsComplex X (max p₁.scale p₂.scale) k)
            p₂.comp.vertexSet_nonempty.some hx₂m
  · rcases ClusterHierarchy.sup_eq_of_same hsame with h | h <;> rw [h] <;> assumption
  · exact ClusterHierarchy.isBranchPoint_sup_of_not_same hsame

noncomputable instance instSemilatticeSupLayerPoint [Finite X] :
    SemilatticeSup (LayerPoint X k) where
  sup p₁ p₂ := ⟨p₁.1 ⊔ p₂.1, p₁.2.sup p₂.2⟩
  le_sup_left p₁ p₂ := le_sup_left (a := p₁.1) (b := p₂.1)
  le_sup_right p₁ p₂ := le_sup_right (a := p₁.1) (b := p₂.1)
  sup_le p₁ p₂ q h₁ h₂ := sup_le (a := p₁.1) (b := p₂.1) (c := q.1) h₁ h₂

noncomputable instance instSemilatticeSupBranchPoint [Finite X] :
    SemilatticeSup (BranchPoint X k) where
  sup p₁ p₂ := ⟨p₁.1 ⊔ p₂.1, p₁.2.sup p₂.2⟩
  le_sup_left p₁ p₂ := le_sup_left (a := p₁.1) (b := p₂.1)
  le_sup_right p₁ p₂ := le_sup_right (a := p₁.1) (b := p₂.1)
  sup_le p₁ p₂ q h₁ h₂ := sup_le (a := p₁.1) (b := p₂.1) (c := q.1) h₁ h₂

@[simp]
theorem LayerPoint.coe_sup [Finite X] (p₁ p₂ : LayerPoint X k) :
    ((p₁ ⊔ p₂ : LayerPoint X k) : ClusterHierarchy X k) = p₁.1 ⊔ p₂.1 :=
  rfl

@[simp]
theorem BranchPoint.coe_sup [Finite X] (p₁ p₂ : BranchPoint X k) :
    ((p₁ ⊔ p₂ : BranchPoint X k) : ClusterHierarchy X k) = p₁.1 ⊔ p₂.1 :=
  rfl

/-- Finite set of discrete scales realizing `p.comp.vertexSet` below `p`. -/
private noncomputable def ClusterHierarchy.maxLayerPointFinset [Finite X]
    (p : ClusterHierarchy X k) : Finset ℝ≥0∞ := by
  classical
  let x : X := p.comp.vertexSet_nonempty.some
  exact (Metric.extendedDistSet X).filter fun t ↦
    ∃ hxt : x ∈ (degreeRipsComplex X t k).vertices,
      t ≤ p.scale ∧ (componentOf (degreeRipsComplex X t k) x hxt).vertexSet = p.comp.vertexSet

private lemma ClusterHierarchy.maxLayerPointFinset_nonempty [Finite X]
    (p : ClusterHierarchy X k) :
    (ClusterHierarchy.maxLayerPointFinset p).Nonempty := by
  classical
  let x : X := p.comp.vertexSet_nonempty.some
  have hx : x ∈ p.comp.vertexSet := p.comp.vertexSet_nonempty.some_mem
  let t₀ : ℝ≥0∞ := Metric.discretizeScale X p.scale
  have heq : degreeRipsComplex X t₀ k = degreeRipsComplex X p.scale k :=
    degreeRipsComplex_discretizeScale_eq X p.scale k
  have hxt₀ : x ∈ (degreeRipsComplex X t₀ k).vertices :=
    heq.symm ▸ p.comp.vertexSet_subset_vertices hx
  refine ⟨t₀, Finset.mem_filter.2 ⟨Metric.discretizeScale_mem X p.scale, hxt₀,
    Metric.discretizeScale_le X p.scale, ?_⟩⟩
  obtain ⟨hxp_v, hc⟩ := PathComponent.mem_vertexSet_iff.1 hx
  have hvc : (componentOf (degreeRipsComplex X t₀ k) x hxt₀).vertexSet =
      (componentOf (degreeRipsComplex X p.scale k) x hxp_v).vertexSet := by
    generalize degreeRipsComplex X t₀ k = K at heq hxt₀
    subst heq
    rfl
  exact hvc.trans (congrArg PathComponent.vertexSet hc)

/-- The unique greatest layer point below `p : ClusterHierarchy X k`, constructed as the earliest
antecedent `(t, d) ≤ p` having the same vertex set as `p`. -/
noncomputable def ClusterHierarchy.maxLayerPoint [Finite X]
    (p : ClusterHierarchy X k) : LayerPoint X k := by
  classical
  let x : X := p.comp.vertexSet_nonempty.some
  have hx : x ∈ p.comp.vertexSet := p.comp.vertexSet_nonempty.some_mem
  let S : Finset ℝ≥0∞ := ClusterHierarchy.maxLayerPointFinset p
  have hS_ne : S.Nonempty := ClusterHierarchy.maxLayerPointFinset_nonempty p
  let t : ℝ≥0∞ := S.min' hS_ne
  have ht_mem := (Finset.mem_filter.1 (Finset.min'_mem S hS_ne)).2
  let q₀ : ClusterHierarchy X k := ClusterHierarchy.mkVertex X k t x ht_mem.choose
  have hq₀_layer : q₀.IsLayerPoint := by
    rw [ClusterHierarchy.isLayerPoint_iff_forall]
    intro q hqp hlt
    refine Set.ssubset_iff_subset_ne.2 ⟨hqp.2, fun heq ↦ ?_⟩
    have hq_vert : q.comp.vertexSet = p.comp.vertexSet := heq.trans ht_mem.choose_spec.2
    have hxq : x ∈ q.comp.vertexSet := hq_vert ▸ hx
    have hqd_vert : q.discretize.comp.vertexSet = p.comp.vertexSet :=
      q.discretize_vertexSet.trans hq_vert
    have hxq_d : x ∈ (degreeRipsComplex X q.discretize.scale k).vertices :=
      q.discretize.comp.vertexSet_subset_vertices (q.discretize_vertexSet ▸ hxq)
    have hqd_mem : q.discretize.scale ∈ S := by
      refine Finset.mem_filter.2 ⟨Metric.discretizeScale_mem X q.scale, hxq_d,
        (Metric.discretizeScale_le X q.scale).trans (hlt.le.trans ht_mem.choose_spec.1), ?_⟩
      exact (congrArg PathComponent.vertexSet
        (PathComponent.componentOf_eq_of_mem hxq_d (q.discretize_vertexSet ▸ hxq))).trans hqd_vert
    exact absurd ((Finset.min'_le S _ hqd_mem).trans (Metric.discretizeScale_le X q.scale))
      (not_le_of_gt hlt)
  exact ⟨q₀, hq₀_layer⟩

theorem ClusterHierarchy.maxLayerPoint_le [Finite X] (p : ClusterHierarchy X k) :
    (p.maxLayerPoint : ClusterHierarchy X k) ≤ p := by
  classical
  have ht_mem := (Finset.mem_filter.1 (Finset.min'_mem
    (ClusterHierarchy.maxLayerPointFinset p) (ClusterHierarchy.maxLayerPointFinset_nonempty p))).2
  exact (ClusterHierarchy.le_iff _ _).2 ⟨ht_mem.choose_spec.1, ht_mem.choose_spec.2.le⟩

theorem ClusterHierarchy.maxLayerPoint_vertexSet [Finite X] (p : ClusterHierarchy X k) :
    (p.maxLayerPoint : ClusterHierarchy X k).comp.vertexSet = p.comp.vertexSet := by
  classical
  have ht_mem := (Finset.mem_filter.1 (Finset.min'_mem
    (ClusterHierarchy.maxLayerPointFinset p) (ClusterHierarchy.maxLayerPointFinset_nonempty p))).2
  exact ht_mem.choose_spec.2

theorem ClusterHierarchy.le_maxLayerPoint [Finite X] {p : ClusterHierarchy X k}
    {q : LayerPoint X k} (hqp : (q : ClusterHierarchy X k) ≤ p) :
    q ≤ p.maxLayerPoint := by
  obtain ⟨y, hyq⟩ := q.1.comp.vertexSet_nonempty
  have hy_max : y ∈ (p.maxLayerPoint : ClusterHierarchy X k).comp.vertexSet :=
    p.maxLayerPoint_vertexSet ▸ hqp.2 hyq
  rcases le_total q.1.scale (p.maxLayerPoint : ClusterHierarchy X k).scale with hle | hlt
  · exact ClusterHierarchy.le_of_le_of_mem hle hyq hy_max
  · have hmax_q : (p.maxLayerPoint : ClusterHierarchy X k) ≤ q.1 :=
      ClusterHierarchy.le_of_le_of_mem hlt hy_max hyq
    rcases lt_or_eq_of_le hlt with hlt' | heq
    · exfalso
      have hss := (ClusterHierarchy.isLayerPoint_iff_forall q.1).1 q.2 _ hmax_q hlt'
      rw [p.maxLayerPoint_vertexSet] at hss
      exact (Set.ssubset_iff_subset_ne.1 hss).2 (Set.Subset.antisymm hss.subset hqp.2)
    · have h_eq : (p.maxLayerPoint : ClusterHierarchy X k) = q.1 :=
        ClusterHierarchy.eq_of_le_of_scale_le hmax_q heq.symm.le
      exact le_of_eq (Subtype.ext h_eq.symm)

theorem ClusterHierarchy.maxLayerPoint_monotone [Finite X] :
    Monotone (ClusterHierarchy.maxLayerPoint (X := X) (k := k)) :=
  fun a _ hab ↦ ClusterHierarchy.le_maxLayerPoint (a.maxLayerPoint_le.trans hab)

@[simp]
theorem ClusterHierarchy.maxLayerPoint_coe [Finite X] (q : LayerPoint X k) :
    (q : ClusterHierarchy X k).maxLayerPoint = q :=
  le_antisymm (q : ClusterHierarchy X k).maxLayerPoint_le
    (ClusterHierarchy.le_maxLayerPoint (p := (q : ClusterHierarchy X k)) le_rfl)

private lemma ClusterHierarchy.finite_discreteCluster [Finite X] :
    Finite {q : ClusterHierarchy X k // q.scale ∈ Metric.extendedDistSet X} := by
  classical
  let f : {q : ClusterHierarchy X k // q.scale ∈ Metric.extendedDistSet X} →
      Metric.extendedDistSet X × Set X :=
    fun q ↦ (⟨q.1.scale, q.2⟩, q.1.comp.vertexSet)
  refine Finite.of_injective f fun a b h ↦ Subtype.ext (ClusterHierarchy.ext_vertexSet
    (Subtype.ext_iff.1 (Prod.mk.inj h).1) (Prod.mk.inj h).2)

/-- Finite set of branch points bounded above by `p : ClusterHierarchy X k`. -/
private noncomputable def ClusterHierarchy.maxBranchPointFinset [Finite X]
    (p : ClusterHierarchy X k) : Finset (BranchPoint X k) := by
  classical
  exact (@Finset.univ _ (Fintype.ofFinite (BranchPoint X k))).filter
    fun b : BranchPoint X k ↦ (b : ClusterHierarchy X k) ≤ p

private lemma ClusterHierarchy.maxBranchPointFinset_nonempty [Finite X]
    (p : ClusterHierarchy X k) :
    (ClusterHierarchy.maxBranchPointFinset p).Nonempty := by
  classical
  let _ := Fintype.ofFinite (BranchPoint X k)
  let instFin : Fintype {q : ClusterHierarchy X k // q.scale ∈ Metric.extendedDistSet X} :=
    @Fintype.ofFinite _ ClusterHierarchy.finite_discreteCluster
  let M : Finset {q : ClusterHierarchy X k // q.scale ∈ Metric.extendedDistSet X} :=
    (@Finset.univ _ instFin).filter fun q ↦ q.1 ≤ p
  have hM_ne : M.Nonempty :=
    ⟨⟨p.discretize, Metric.discretizeScale_mem X p.scale⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, p.discretize_le⟩⟩
  obtain ⟨q_min, hq_min_mem, hq_min⟩ := Finset.exists_min_image M (fun q ↦ q.1.scale) hM_ne
  have hq_min_le : q_min.1 ≤ p := (Finset.mem_filter.1 hq_min_mem).2
  have hq_br : q_min.1.IsBranchPoint := by
    refine Or.inr ?_
    rintro ⟨q', hlt, hqq'⟩
    have hq'd_mem : (⟨q'.discretize, Metric.discretizeScale_mem X q'.scale⟩ :
        {q : ClusterHierarchy X k // q.scale ∈ Metric.extendedDistSet X}) ∈ M :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, q'.discretize_le.trans (hqq'.trans hq_min_le)⟩
    exact absurd ((hq_min _ hq'd_mem).trans (Metric.discretizeScale_le X q'.scale))
      (not_le_of_gt hlt)
  exact ⟨⟨q_min.1, hq_br⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq_min_le⟩⟩

/-- The unique greatest branch point below `p : ClusterHierarchy X k`. -/
noncomputable def ClusterHierarchy.maxBranchPoint [Finite X]
    (p : ClusterHierarchy X k) : BranchPoint X k :=
  (ClusterHierarchy.maxBranchPointFinset p).sup'
    (ClusterHierarchy.maxBranchPointFinset_nonempty p) id

theorem ClusterHierarchy.maxBranchPoint_le [Finite X] (p : ClusterHierarchy X k) :
    (p.maxBranchPoint : ClusterHierarchy X k) ≤ p := by
  classical
  let _ := Fintype.ofFinite (BranchPoint X k)
  exact Finset.sup'_induction (s := ClusterHierarchy.maxBranchPointFinset p)
    (ClusterHierarchy.maxBranchPointFinset_nonempty p) id
    (p := fun b : BranchPoint X k ↦ (b : ClusterHierarchy X k) ≤ p)
    (fun _ h₁ _ h₂ ↦ sup_le h₁ h₂)
    fun _ hb ↦ (Finset.mem_filter.1 hb).2

theorem ClusterHierarchy.le_maxBranchPoint [Finite X] {p : ClusterHierarchy X k}
    {b : BranchPoint X k} (hbp : (b : ClusterHierarchy X k) ≤ p) :
    b ≤ p.maxBranchPoint := by
  classical
  let _ := Fintype.ofFinite (BranchPoint X k)
  exact Finset.le_sup' id (Finset.mem_filter.2 ⟨Finset.mem_univ b, hbp⟩)

theorem ClusterHierarchy.maxBranchPoint_le_maxLayerPoint [Finite X]
    (p : ClusterHierarchy X k) :
    (p.maxBranchPoint : ClusterHierarchy X k) ≤ p.maxLayerPoint :=
  ClusterHierarchy.le_maxLayerPoint
    (q := ⟨p.maxBranchPoint.1, p.maxBranchPoint.2.isLayerPoint⟩) p.maxBranchPoint_le

theorem ClusterHierarchy.maxBranchPoint_monotone [Finite X] :
    Monotone (ClusterHierarchy.maxBranchPoint (X := X) (k := k)) :=
  fun a _ hab ↦ ClusterHierarchy.le_maxBranchPoint (a.maxBranchPoint_le.trans hab)

@[simp]
theorem ClusterHierarchy.maxBranchPoint_coe [Finite X] (b : BranchPoint X k) :
    (b : ClusterHierarchy X k).maxBranchPoint = b :=
  le_antisymm (b : ClusterHierarchy X k).maxBranchPoint_le
    (ClusterHierarchy.le_maxBranchPoint (p := (b : ClusterHierarchy X k)) le_rfl)

end OrderCalculus

section HierarchyHoms

universe v

/-- Bundled poset retraction $\max_{\mathrm{L}} : \Gamma_k(X) \to \mathrm{L}_k(X)$. -/
@[expose] noncomputable def ClusterHierarchy.maxLayerPointOrderHom (X : Type u)
    [PseudoMetricSpace X] (k : ℕ) [Finite X] :
    ClusterHierarchy X k →o LayerPoint X k where
  toFun := ClusterHierarchy.maxLayerPoint
  monotone' := ClusterHierarchy.maxLayerPoint_monotone

/-- Induced poset morphism $\mathrm{L}_k(X) \to \mathrm{L}_\ell(Y)$ associated to an
order-preserving map $\Gamma_k(X) \to \Gamma_\ell(Y)$. -/
@[expose] noncomputable def ClusterHierarchy.mapLayerPoint {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {k l : ℕ} [Finite Y]
    (f : ClusterHierarchy X k →o ClusterHierarchy Y l) :
    LayerPoint X k →o LayerPoint Y l where
  toFun p := (f p.1).maxLayerPoint
  monotone' _ _ h := ClusterHierarchy.maxLayerPoint_monotone (f.monotone h)

@[simp]
theorem ClusterHierarchy.mapLayerPoint_apply {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {k l : ℕ} [Finite Y]
    (f : ClusterHierarchy X k →o ClusterHierarchy Y l) (p : LayerPoint X k) :
    ClusterHierarchy.mapLayerPoint f p = (f p.1).maxLayerPoint :=
  rfl

/-- Bundled poset retraction $\max_{\mathrm{Br}} : \Gamma_k(X) \to \mathrm{Br}_k(X)$. -/
@[expose] noncomputable def ClusterHierarchy.maxBranchPointOrderHom (X : Type u)
    [PseudoMetricSpace X] (k : ℕ) [Finite X] :
    ClusterHierarchy X k →o BranchPoint X k where
  toFun := ClusterHierarchy.maxBranchPoint
  monotone' := ClusterHierarchy.maxBranchPoint_monotone

end HierarchyHoms

end PreAbstractSimplicialComplex

end PaperLib
