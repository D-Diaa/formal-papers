module

public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyFiniteHomology
public import Mathlib.Topology.MetricSpace.IsometricSMul

import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Regular Maps, Regular Cycles, and Steenrod Homology

This module develops Steenrod homology $\tilde{H}_n^{\mathrm{st}}(X; R)$ on pseudometric spaces
following Steenrod (1940) and Ferry (1995) under standard Lean axioms:

1. **Regular vertex maps and regular cycles** (`AbstractSimplicialComplex.IsRegularVertexMap`,
   `Metric.RegularChain`, `Metric.RegularCycle`): locally finite abstract simplicial complexes
   equipped with vertex maps $f : V \to X$ whose simplices have asymptotically vanishing diameter
   and locally finite oriented chains/cycles over a ring $R$.
2. **Regular homology and reduced Steenrod homology** (`Metric.RegularCycle.IsRegularlyHomologous`,
   `Metric.RegularCycleHomology`, `Metric.ReducedSteenrodHomology`): quotient $R$-module
   $\tilde{H}_n^{\mathrm{st}}(X; R) = H_{n+1}^{\mathrm{reg}}(X; R)$ with single-cycle
   representability, functoriality under uniformly continuous maps, equivariant $R[G]$-module
   structure under isometric group actions, vanishing of unshifted $H_0^{\mathrm{reg}}(X; R)$ via
   infinite ray forests, and nontriviality of $\tilde{H}_0^{\mathrm{st}}(S^0; R)$ on the two-point
   unit $0$-sphere $S^0 \subseteq \mathbb{R}$.

## Main definitions

- `AbstractSimplicialComplex.IsRegularVertexMap`, `Metric.RegularChain`, `Metric.RegularCycle`,
  `Metric.disjointUnionComplex`, `Metric.RegularCycle.IsRegularlyHomologous`,
  `Metric.RegularCycleHomology`, `Metric.ReducedSteenrodHomology`,
  `Metric.RegularCycle.mapUniform`, `Metric.RegularCycleHomology.mapUniformContinuous`,
  `Metric.reducedSteenrodHomologyModuleOfUniformSMul`,
  `Metric.reducedSteenrodHomologyModuleMonoidAlgebra`.

## Main results

- `Metric.isLocallyFinite_disjointUnionComplex`, `Metric.isRegularVertexMap_disjointUnionComplex`,
  `Metric.RegularCycleHomology.mapUniformContinuous_homologyClass`,
  `Metric.reducedSteenrodHomologyModuleOfUniformSMul_single_smul`,
  `Metric.subsingleton_regularCycleHomology_zero`,
  `Metric.subsingleton_reducedSteenrodHomology_of_isEmpty`,
  `Metric.nontrivial_reducedSteenrodHomology_sphere_zero`.

## References

* N. E. Steenrod, *Regular cycles of compact metric spaces*, *Ann. of Math.* (2) **41** (1940),
  833--851, DOI: 10.2307/1968863.
* S. C. Ferry, *Remarks on Steenrod homology*, in *Novikov Conjectures, Index Theorems and
  Rigidity*, Vol. 2, London Math. Soc. Lecture Note Ser. 227, Cambridge Univ. Press (1995),
  148--166.
* J. Milnor, *On the Steenrod homology theory*, in *Novikov Conjectures, Index Theorems and
  Rigidity*, Vol. 1, London Math. Soc. Lecture Note Ser. 226, Cambridge Univ. Press (1995), 79--96.
-/

public section

namespace AbstractSimplicialComplex

universe u w

/-- A vertex map `f : ι → X` from an abstract simplicial complex `K` into a pseudometric space `X`
is **regular** if for every `ε > 0`, all but finitely many simplices of `K` have `f`-diameter
strictly less than `ε`. -/
@[expose]
def IsRegularVertexMap {ι : Type u} {X : Type w} [PseudoMetricSpace X]
    (K : AbstractSimplicialComplex ι) (f : ι → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → {s ∈ K.faces | ¬ ∀ u ∈ s, ∀ v ∈ s, dist (f u) (f v) < ε}.Finite

/-- Definitional unfolding of `IsRegularVertexMap`. -/
theorem isRegularVertexMap_def {ι : Type u} {X : Type w} [PseudoMetricSpace X]
    (K : AbstractSimplicialComplex ι) (f : ι → X) :
    K.IsRegularVertexMap f =
      ∀ ε : ℝ, 0 < ε → {s ∈ K.faces | ¬ ∀ u ∈ s, ∀ v ∈ s, dist (f u) (f v) < ε}.Finite := rfl

/-- Characterization of `IsRegularVertexMap`. -/
@[simp, grind =]
theorem isRegularVertexMap_iff {ι : Type u} {X : Type w} [PseudoMetricSpace X]
    {K : AbstractSimplicialComplex ι} {f : ι → X} :
    K.IsRegularVertexMap f ↔
      ∀ ε : ℝ, 0 < ε → {s ∈ K.faces | ¬ ∀ u ∈ s, ∀ v ∈ s, dist (f u) (f v) < ε}.Finite :=
  Iff.rfl

/-- Every vertex map on a finite vertex set is regular. -/
theorem isRegularVertexMap_of_finite {ι : Type u} [Finite ι] {X : Type w} [PseudoMetricSpace X]
    (K : AbstractSimplicialComplex ι) (f : ι → X) : K.IsRegularVertexMap f := fun _ _ ↦ by
  classical
  have := Fintype.ofFinite ι
  exact Set.toFinite _

/-- Regularity is preserved under post-composition with uniformly continuous maps. -/
theorem IsRegularVertexMap.comp_uniformContinuous {ι : Type u} {X : Type w} {Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {K : AbstractSimplicialComplex ι} {f : ι → X}
    (hf : K.IsRegularVertexMap f) {φ : X → Y} (hφ : UniformContinuous φ) :
    K.IsRegularVertexMap (φ ∘ f) := by
  intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuous_iff.mp hφ ε hε
  refine (hf δ hδ).subset fun s ⟨hsK, hbad⟩ ↦ ⟨hsK, fun hgood ↦ hbad fun u hu v hv ↦ ?_⟩
  exact hdist (hgood u hu v hv)

end AbstractSimplicialComplex

namespace Metric

open AbstractSimplicialComplex

universe u v w w'

/-- A **regular `q`-chain** in a pseudometric space `X` over a ring `R`: a locally finite abstract
simplicial complex `K` on `V`, a regular vertex map `f : V → X`, and a locally finite oriented
`q`-chain on `K`. -/
structure RegularChain (X : Type w) [PseudoMetricSpace X] (R : Type v) [Ring R] (q : ℕ) :
    Type (max (u + 1) v w) where
  /-- Underlying vertex type of the carrier complex. -/
  V : Type u
  /-- Locally finite abstract simplicial complex on `V`. -/
  K : AbstractSimplicialComplex V
  /-- Local finiteness of `K`. -/
  locallyFinite : K.IsLocallyFinite
  /-- Vertex map into the target space `X`. -/
  f : V → X
  /-- Asymptotic vanishing of simplex diameters under `f`. -/
  regular : K.IsRegularVertexMap f
  /-- Locally finite oriented `q`-chain on `K`. -/
  chain : K.LocallyFiniteChain R q

/-- A regular `q`-chain is a **cycle** if `q = 0` or `q = m + 1` and its locally finite boundary
vanishes. -/
@[expose]
def RegularChain.IsCycle {X : Type w} [PseudoMetricSpace X] {R : Type v} [Ring R] :
    {q : ℕ} → RegularChain.{u, v, w} X R q → Prop
  | 0, _ => True
  | m + 1, C => locallyFiniteBoundary C.locallyFinite R m C.chain = 0

/-- A **regular `q`-cycle** in `X` over `R`. -/
structure RegularCycle (X : Type w) [PseudoMetricSpace X] (R : Type v) [Ring R] (q : ℕ) :
    Type (max (u + 1) v w) extends RegularChain.{u, v, w} X R q where
  /-- Cycle condition on the underlying locally finite `q`-chain. -/
  isCycle : toRegularChain.IsCycle

section CycleOperations

private theorem image_face_down_closed {α β : Type u}
    (K : AbstractSimplicialComplex α) (e : α ↪ β) {s : Finset α} (hs : s ∈ K.faces)
    {t : Finset β} (hts : t ⊆ Finset.map e s) (htne : t.Nonempty) :
    t ∈ Finset.map e '' K.faces := by
  classical
  let t₀ := s.filter fun x ↦ e x ∈ t
  have heq : Finset.map e t₀ = t := by
    ext z; simp only [t₀, Finset.mem_map, Finset.mem_filter]
    exact ⟨fun ⟨x, ⟨_, hxt⟩, hzx⟩ ↦ hzx ▸ hxt, fun hzt ↦
      let ⟨x, hx, hzx⟩ := Finset.mem_map.mp (hts hzt); ⟨x, ⟨hx, hzx ▸ hzt⟩, hzx⟩⟩
  obtain ⟨z, hz⟩ := htne
  obtain ⟨x, hx, _⟩ := Finset.mem_map.mp (heq.symm ▸ hz)
  exact ⟨t₀, (K.isRelLowerSet_faces hs).2 (Finset.filter_subset _ _) ⟨x, hx⟩, heq⟩

/-- Disjoint union of two abstract simplicial complexes on `V₁ ⊕ V₂`. -/
abbrev disjointUnionComplex {V₁ V₂ : Type u}
    (K₁ : AbstractSimplicialComplex V₁) (K₂ : AbstractSimplicialComplex V₂) :
    AbstractSimplicialComplex (V₁ ⊕ V₂) where
  faces := (Finset.map ⟨Sum.inl, Sum.inl_injective⟩ '' K₁.faces) ∪
    (Finset.map ⟨Sum.inr, Sum.inr_injective⟩ '' K₂.faces)
  isRelLowerSet_faces := by
    rintro s (⟨s₁, hs₁, rfl⟩ | ⟨s₂, hs₂, rfl⟩)
    · exact ⟨(K₁.isRelLowerSet_faces hs₁).1.map, fun t hts htne ↦
        Or.inl (image_face_down_closed K₁ _ hs₁ hts htne)⟩
    · exact ⟨(K₂.isRelLowerSet_faces hs₂).1.map, fun t hts htne ↦
        Or.inr (image_face_down_closed K₂ _ hs₂ hts htne)⟩
  singleton_mem := by
    rintro (v₁ | v₂)
    · exact Or.inl ⟨{v₁}, K₁.singleton_mem v₁, by simp⟩
    · exact Or.inr ⟨{v₂}, K₂.singleton_mem v₂, by simp⟩

/-- Disjoint union of locally finite simplicial complexes is locally finite. -/
theorem isLocallyFinite_disjointUnionComplex {V₁ V₂ : Type u}
    {K₁ : AbstractSimplicialComplex V₁} {K₂ : AbstractSimplicialComplex V₂}
    (h₁ : K₁.IsLocallyFinite) (h₂ : K₂.IsLocallyFinite) :
    (disjointUnionComplex K₁ K₂).IsLocallyFinite := by
  rintro (v₁ | v₂)
  · refine ((h₁ v₁).image (Finset.map ⟨Sum.inl, Sum.inl_injective⟩)).subset ?_
    rintro s ⟨(⟨s₁, hs₁, rfl⟩ | ⟨s₂, _, rfl⟩), hmem⟩
    · exact ⟨s₁, ⟨hs₁, by simpa using hmem⟩, rfl⟩
    · simp at hmem
  · refine ((h₂ v₂).image (Finset.map ⟨Sum.inr, Sum.inr_injective⟩)).subset ?_
    rintro s ⟨(⟨s₁, _, rfl⟩ | ⟨s₂, hs₂, rfl⟩), hmem⟩
    · simp at hmem
    · exact ⟨s₂, ⟨hs₂, by simpa using hmem⟩, rfl⟩

/-- `Sum.elim` of regular vertex maps is regular on the disjoint union complex. -/
theorem isRegularVertexMap_disjointUnionComplex {V₁ V₂ : Type u}
    {X : Type w} [PseudoMetricSpace X]
    {K₁ : AbstractSimplicialComplex V₁} {K₂ : AbstractSimplicialComplex V₂}
    {f₁ : V₁ → X} {f₂ : V₂ → X}
    (h₁ : K₁.IsRegularVertexMap f₁) (h₂ : K₂.IsRegularVertexMap f₂) :
    (disjointUnionComplex K₁ K₂).IsRegularVertexMap (Sum.elim f₁ f₂) := by
  intro ε hε
  refine (((h₁ ε hε).image (Finset.map ⟨Sum.inl, Sum.inl_injective⟩)).union
    ((h₂ ε hε).image (Finset.map ⟨Sum.inr, Sum.inr_injective⟩))).subset ?_
  rintro s ⟨(⟨s₁, hs₁, rfl⟩ | ⟨s₂, hs₂, rfl⟩), hbad⟩
  · left
    refine ⟨s₁, ⟨hs₁, fun hgood ↦ hbad fun u hu v hv ↦ ?_⟩, rfl⟩
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_map.mp hv
    exact hgood u₁ hu₁ v₁ hv₁
  · right
    refine ⟨s₂, ⟨hs₂, fun hgood ↦ hbad fun u hu v hv ↦ ?_⟩, rfl⟩
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_map.mp hv
    exact hgood u₂ hu₂ v₂ hv₂

/-- The canonical zero regular `q`-cycle on `PEmpty`. -/
noncomputable abbrev RegularCycle.zeroCycle (X : Type w) [PseudoMetricSpace X]
    (R : Type v) [Ring R] (q : ℕ) : RegularCycle.{u, v, w} X R q where
  V := PEmpty.{u + 1}
  K := { faces := ∅, isRelLowerSet_faces := fun _ hs ↦ hs.elim, singleton_mem := fun x ↦ x.elim }
  locallyFinite := fun x ↦ x.elim
  f := PEmpty.elim
  regular := fun _ _ ↦ Set.finite_empty.subset fun _ h ↦ h.1.elim
  chain := 0
  isCycle := by cases q <;> simp [RegularChain.IsCycle]

/-- Scalar multiple `r • C` of a regular `q`-cycle on the same underlying complex. -/
@[expose] noncomputable def RegularCycle.smulCycle {X : Type w} [PseudoMetricSpace X]
    {R : Type v} [Ring R] {q : ℕ} (r : R) (C : RegularCycle.{u, v, w} X R q) :
    RegularCycle.{u, v, w} X R q where
  V := C.V
  K := C.K
  locallyFinite := C.locallyFinite
  f := C.f
  regular := C.regular
  chain := r • C.chain
  isCycle := by
    cases q with
    | zero => trivial
    | succ m =>
      change locallyFiniteBoundary C.locallyFinite R m (r • C.chain) = 0
      have hc : locallyFiniteBoundary C.locallyFinite R m C.chain = 0 := C.isCycle
      rw [map_smul, hc, smul_zero]

/-- Negation `-C` of a regular `q`-cycle on the same underlying complex. -/
@[expose] noncomputable def RegularCycle.negCycle {X : Type w} [PseudoMetricSpace X]
    {R : Type v} [Ring R] {q : ℕ} (C : RegularCycle.{u, v, w} X R q) :
    RegularCycle.{u, v, w} X R q := C.smulCycle (-1)

/-- Disjoint-union sum `C₁ ⊔ C₂` of two regular `q`-cycles. -/
@[expose] noncomputable def RegularCycle.addCycle {X : Type w} [PseudoMetricSpace X]
    {R : Type v} [Ring R] {q : ℕ}
    (C₁ C₂ : RegularCycle.{u, v, w} X R q) : RegularCycle.{u, v, w} X R q :=
  let hInl : ∀ s ∈ C₁.K.faces,
      Finset.map ⟨Sum.inl, Sum.inl_injective⟩ s ∈ (disjointUnionComplex C₁.K C₂.K).faces :=
    fun s hs ↦ Or.inl ⟨s, hs, rfl⟩
  let hInr : ∀ s ∈ C₂.K.faces,
      Finset.map ⟨Sum.inr, Sum.inr_injective⟩ s ∈ (disjointUnionComplex C₁.K C₂.K).faces :=
    fun s hs ↦ Or.inr ⟨s, hs, rfl⟩
  let hLF := isLocallyFinite_disjointUnionComplex C₁.locallyFinite C₂.locallyFinite
  { V := C₁.V ⊕ C₂.V, K := disjointUnionComplex C₁.K C₂.K, locallyFinite := hLF
    f := Sum.elim C₁.f C₂.f
    regular := isRegularVertexMap_disjointUnionComplex C₁.regular C₂.regular
    chain := LocallyFiniteChain.pushforward Sum.inl_injective hInl R q C₁.chain +
      LocallyFiniteChain.pushforward Sum.inr_injective hInr R q C₂.chain
    isCycle := by
      cases q with
      | zero => trivial
      | succ m =>
        change locallyFiniteBoundary hLF R m _ = 0
        rw [map_add,
          locallyFiniteBoundary_pushforward Sum.inl_injective hInl C₁.locallyFinite hLF R m
            C₁.chain,
          locallyFiniteBoundary_pushforward Sum.inr_injective hInr C₂.locallyFinite hLF R m
            C₂.chain]
        have hc₁ : locallyFiniteBoundary C₁.locallyFinite R m C₁.chain = 0 := C₁.isCycle
        have hc₂ : locallyFiniteBoundary C₂.locallyFinite R m C₂.chain = 0 := C₂.isCycle
        rw [hc₁, hc₂, map_zero, map_zero, add_zero] }

/-- Two regular `q`-cycles `C₁` and `C₂` are **regularly homologous** if they embed simplicially
and compatibly into a common locally finite regular complex `(W, B, g)` where the difference of
their pushed-forward chains bounds a locally finite `(q + 1)`-chain. -/
@[expose]
def RegularCycle.IsRegularlyHomologous {X : Type w} [PseudoMetricSpace X]
    {R : Type v} [Ring R] {q : ℕ} (C₁ C₂ : RegularCycle.{u, v, w} X R q) : Prop :=
  ∃ (W : Type u) (B : AbstractSimplicialComplex W) (hB : B.IsLocallyFinite)
    (g : W → X) (_ : B.IsRegularVertexMap g)
    (ι₁ : C₁.V → W) (hι₁ : Function.Injective ι₁)
    (hMap₁ : ∀ s ∈ C₁.K.faces, Finset.map ⟨ι₁, hι₁⟩ s ∈ B.faces)
    (ι₂ : C₂.V → W) (hι₂ : Function.Injective ι₂)
    (hMap₂ : ∀ s ∈ C₂.K.faces, Finset.map ⟨ι₂, hι₂⟩ s ∈ B.faces)
    (w : B.LocallyFiniteChain R (q + 1)),
    (∀ v, g (ι₁ v) = C₁.f v) ∧ (∀ v, g (ι₂ v) = C₂.f v) ∧
      locallyFiniteBoundary hB R q w =
        LocallyFiniteChain.pushforward hι₁ hMap₁ R q C₁.chain -
          LocallyFiniteChain.pushforward hι₂ hMap₂ R q C₂.chain

/-- Regular homology is reflexive on regular `q`-cycles. -/
theorem RegularCycle.isRegularlyHomologous_refl {X : Type w} [PseudoMetricSpace X]
    {R : Type v} [Ring R] {q : ℕ} (C : RegularCycle.{u, v, w} X R q) :
    C.IsRegularlyHomologous C :=
  ⟨C.V, C.K, C.locallyFinite, C.f, C.regular, id, Function.injective_id,
    fun s hs ↦ by simpa using hs, id, Function.injective_id,
    fun s hs ↦ by simpa using hs, 0, fun _ ↦ rfl, fun _ ↦ rfl, by simp⟩

/-- Regular homology is symmetric on regular `q`-cycles. -/
theorem RegularCycle.isRegularlyHomologous_symm {X : Type w} [PseudoMetricSpace X]
    {R : Type v} [Ring R] {q : ℕ} {C₁ C₂ : RegularCycle.{u, v, w} X R q}
    (h : C₁.IsRegularlyHomologous C₂) : C₂.IsRegularlyHomologous C₁ := by
  obtain ⟨W, B, hB, g, hg, ι₁, hι₁, hMap₁, ι₂, hι₂, hMap₂, w, hg₁, hg₂, hdw⟩ := h
  refine ⟨W, B, hB, g, hg, ι₂, hι₂, hMap₂, ι₁, hι₁, hMap₁, -w, hg₂, hg₁, ?_⟩
  rw [map_neg, hdw, neg_sub]

/-- Generating submodule of relations on formal `R`-linear combinations of regular `q`-cycles:
regular homology, vanishing of `zeroCycle`, scalar compatibility, and disjoint-union additivity. -/
@[expose]
noncomputable def regularCycleRelations (X : Type w) [PseudoMetricSpace X]
    (R : Type v) [Ring R] (q : ℕ) : Submodule R (RegularCycle.{u, v, w} X R q →₀ R) :=
  Submodule.span R
    ({x | ∃ C₁ C₂ : RegularCycle.{u, v, w} X R q,
        C₁.IsRegularlyHomologous C₂ ∧ x = Finsupp.single C₁ 1 - Finsupp.single C₂ 1} ∪
     {Finsupp.single (RegularCycle.zeroCycle X R q) 1} ∪
     {x | ∃ (r : R) (C : RegularCycle.{u, v, w} X R q),
        x = Finsupp.single (C.smulCycle r) 1 - r • Finsupp.single C 1} ∪
     {x | ∃ C₁ C₂ : RegularCycle.{u, v, w} X R q,
        x = Finsupp.single (C₁.addCycle C₂) 1 - (Finsupp.single C₁ 1 + Finsupp.single C₂ 1)})

/-- The `q`-th **regular cycle homology** module `H_q^{reg}(X; R)`. -/
abbrev RegularCycleHomology (X : Type w) [PseudoMetricSpace X]
    (R : Type v) [Ring R] (q : ℕ) : Type (max (u + 1) v w) :=
  (RegularCycle.{u, v, w} X R q →₀ R) ⧸ regularCycleRelations.{u, v, w} X R q

/-- Homology class `[C] ∈ H_q^{reg}(X; R)` of a regular `q`-cycle `C`. -/
@[expose]
noncomputable def RegularCycle.homologyClass {X : Type w} [PseudoMetricSpace X]
    {R : Type v} [Ring R] {q : ℕ} (C : RegularCycle.{u, v, w} X R q) :
    RegularCycleHomology.{u, v, w} X R q :=
  Submodule.Quotient.mk (Finsupp.single C 1)

/-- Regularly homologous cycles define the same class in `RegularCycleHomology`. -/
theorem RegularCycle.homologyClass_eq_of_isRegularlyHomologous {X : Type w} [PseudoMetricSpace X]
    {R : Type v} [Ring R] {q : ℕ} {C₁ C₂ : RegularCycle.{u, v, w} X R q}
    (h : C₁.IsRegularlyHomologous C₂) : C₁.homologyClass = C₂.homologyClass := by
  rw [RegularCycle.homologyClass, RegularCycle.homologyClass, Submodule.Quotient.eq]
  exact Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨C₁, C₂, h, rfl⟩)))

/-- The canonical zero cycle represents `0` in `RegularCycleHomology`. -/
@[simp]
theorem RegularCycle.homologyClass_zeroCycle (X : Type w) [PseudoMetricSpace X]
    (R : Type v) [Ring R] (q : ℕ) :
    (RegularCycle.zeroCycle.{u, v, w} X R q).homologyClass = 0 := by
  rw [RegularCycle.homologyClass, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inl (Or.inl (Or.inr rfl)))

/-- Scalar multiplication on a regular cycle agrees with `R`-module scaling in homology. -/
theorem RegularCycle.homologyClass_smulCycle {X : Type w} [PseudoMetricSpace X]
    {R : Type v} [Ring R] {q : ℕ} (r : R) (C : RegularCycle.{u, v, w} X R q) :
    (C.smulCycle r).homologyClass = r • C.homologyClass := by
  change Submodule.Quotient.mk (Finsupp.single (C.smulCycle r) 1) =
    Submodule.Quotient.mk (r • Finsupp.single C 1)
  rw [Submodule.Quotient.eq]
  exact Submodule.subset_span (Or.inl (Or.inr ⟨r, C, rfl⟩))

/-- Disjoint-union addition of regular cycles agrees with addition in `RegularCycleHomology`. -/
theorem RegularCycle.homologyClass_addCycle {X : Type w} [PseudoMetricSpace X]
    {R : Type v} [Ring R] {q : ℕ} (C₁ C₂ : RegularCycle.{u, v, w} X R q) :
    (C₁.addCycle C₂).homologyClass = C₁.homologyClass + C₂.homologyClass := by
  change Submodule.Quotient.mk (Finsupp.single (C₁.addCycle C₂) 1) =
    Submodule.Quotient.mk (Finsupp.single C₁ 1 + Finsupp.single C₂ 1)
  rw [Submodule.Quotient.eq]
  exact Submodule.subset_span (Or.inr ⟨C₁, C₂, rfl⟩)

/-- Every element of `RegularCycleHomology X R q` is represented by a single regular `q`-cycle. -/
theorem RegularCycle.exists_homologyClass_eq {X : Type w} [PseudoMetricSpace X]
    {R : Type v} [Ring R] {q : ℕ} (x : RegularCycleHomology.{u, v, w} X R q) :
    ∃ C : RegularCycle.{u, v, w} X R q, C.homologyClass = x := by
  classical
  refine Submodule.Quotient.induction_on (regularCycleRelations X R q) x fun f ↦ ?_
  induction f using Finsupp.induction with
  | zero => exact ⟨RegularCycle.zeroCycle X R q, by simp [RegularCycle.homologyClass_zeroCycle]⟩
  | single_add C r g _ _ ih =>
    obtain ⟨C_g, hC_g⟩ := ih
    refine ⟨(C.smulCycle r).addCycle C_g, ?_⟩
    rw [RegularCycle.homologyClass_addCycle, RegularCycle.homologyClass_smulCycle, hC_g]
    change r • Submodule.Quotient.mk (Finsupp.single C 1) + Submodule.Quotient.mk g =
      Submodule.Quotient.mk (Finsupp.single C r + g)
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
    congr 1
    simp

/-- The `n`-th **reduced Steenrod homology** module `H̃_n^{st}(X; R) = H_{n+1}^{reg}(X; R)`
following Steenrod (1940) and Ferry (1995). -/
abbrev ReducedSteenrodHomology (X : Type w) [PseudoMetricSpace X]
    (R : Type v) [Ring R] (n : ℕ) : Type (max (u + 1) v w) :=
  RegularCycleHomology.{u, v, w} X R (n + 1)

end CycleOperations

section Functoriality

/-- Push a regular `q`-cycle forward along a uniformly continuous map `φ : X → Y`. -/
@[expose]
noncomputable def RegularCycle.mapUniform {X : Type w} {Y : Type w'}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {R : Type v} [Ring R] {q : ℕ}
    {φ : X → Y} (hφ : UniformContinuous φ) (C : RegularCycle.{u, v, w} X R q) :
    RegularCycle.{u, v, w'} Y R q where
  V := C.V
  K := C.K
  locallyFinite := C.locallyFinite
  f := φ ∘ C.f
  regular := C.regular.comp_uniformContinuous hφ
  chain := C.chain
  isCycle := by cases q <;> exact C.isCycle

private theorem mapUniform_isRegularlyHomologous {X : Type w} {Y : Type w'}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {R : Type v} [Ring R] {q : ℕ}
    {φ : X → Y} (hφ : UniformContinuous φ) {C₁ C₂ : RegularCycle.{u, v, w} X R q}
    (h : C₁.IsRegularlyHomologous C₂) :
    (C₁.mapUniform hφ).IsRegularlyHomologous (C₂.mapUniform hφ) := by
  obtain ⟨W, B, hB, g, hg, ι₁, hι₁, hMap₁, ι₂, hι₂, hMap₂, w, hg₁, hg₂, hdw⟩ := h
  refine ⟨W, B, hB, φ ∘ g, hg.comp_uniformContinuous hφ, ι₁, hι₁, hMap₁, ι₂, hι₂, hMap₂, w,
    fun v ↦ congrArg φ (hg₁ v), fun v ↦ congrArg φ (hg₂ v), hdw⟩

/-- Covariant `R`-linear map on `RegularCycleHomology` induced by a uniformly continuous map
`φ : X → Y`. -/
noncomputable def RegularCycleHomology.mapUniformContinuous {X : Type w} {Y : Type w'}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {φ : X → Y} (hφ : UniformContinuous φ)
    (R : Type v) [Ring R] (q : ℕ) :
    RegularCycleHomology.{u, v, w} X R q →ₗ[R] RegularCycleHomology.{u, v, w'} Y R q :=
  Submodule.mapQ (regularCycleRelations X R q) (regularCycleRelations Y R q)
    (Finsupp.lmapDomain R R (RegularCycle.mapUniform hφ))
    (by
      rw [← Submodule.map_le_iff_le_comap, regularCycleRelations, Submodule.map_span_le]
      rintro _ (((⟨C₁, C₂, h, rfl⟩ | rfl) | ⟨r, C, rfl⟩) | ⟨C₁, C₂, rfl⟩)
      · rw [map_sub, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single, Finsupp.mapDomain_single]
        exact Submodule.subset_span (Or.inl (Or.inl (Or.inl
          ⟨_, _, mapUniform_isRegularlyHomologous hφ h, rfl⟩)))
      · rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        have hz : (RegularCycle.zeroCycle.{u, v, w} X R q).mapUniform hφ =
            RegularCycle.zeroCycle.{u, v, w'} Y R q := by
          dsimp only [RegularCycle.mapUniform, RegularCycle.zeroCycle]
          congr 1; congr 1; funext x; exact x.elim
        rw [hz]
        exact Submodule.subset_span (Or.inl (Or.inl (Or.inr rfl)))
      · rw [map_sub, map_smul, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single, Finsupp.mapDomain_single]
        exact Submodule.subset_span (Or.inl (Or.inr ⟨r, C.mapUniform hφ, rfl⟩))
      · rw [map_sub, map_add, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
          Finsupp.mapDomain_single]
        have hadd : (C₁.addCycle C₂).mapUniform hφ =
            (C₁.mapUniform hφ).addCycle (C₂.mapUniform hφ) := by
          dsimp only [RegularCycle.mapUniform, RegularCycle.addCycle]
          congr 1; congr 1; funext x; rcases x with x | x <;> rfl
        rw [hadd]
        exact Submodule.subset_span (Or.inr ⟨C₁.mapUniform hφ, C₂.mapUniform hφ, rfl⟩))

/-- Action of `RegularCycleHomology.mapUniformContinuous` on a cycle class. -/
theorem RegularCycleHomology.mapUniformContinuous_homologyClass {X : Type w} {Y : Type w'}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {φ : X → Y} (hφ : UniformContinuous φ)
    (R : Type v) [Ring R] (q : ℕ) (C : RegularCycle.{u, v, w} X R q) :
    RegularCycleHomology.mapUniformContinuous hφ R q C.homologyClass =
      (C.mapUniform hφ).homologyClass := by
  change Submodule.Quotient.mk (Finsupp.mapDomain _ (Finsupp.single C 1)) = _
  rw [Finsupp.mapDomain_single]; rfl

/-- A uniformly continuous left `G`-action on `X` equips `ReducedSteenrodHomology X R n` with a
canonical left `MonoidAlgebra R G`-module structure. -/
@[instance_reducible]
noncomputable def reducedSteenrodHomologyModuleOfUniformSMul
    {G : Type*} [Group G] (X : Type w) [PseudoMetricSpace X] [MulAction G X]
    (hus : ∀ g : G, UniformContinuous (g • · : X → X)) (R : Type v) [CommRing R] (n : ℕ) :
    Module (MonoidAlgebra R G) (ReducedSteenrodHomology.{u, v, w} X R n) :=
  Module.compHom (ReducedSteenrodHomology.{u, v, w} X R n)
    (MonoidAlgebra.lift R (Module.End R (ReducedSteenrodHomology.{u, v, w} X R n)) G
      { toFun := fun g ↦ RegularCycleHomology.mapUniformContinuous (hus g) R (n + 1)
        map_one' := by
          have hid : (RegularCycle.mapUniform.{u, v, w, w} (hus 1) :
              RegularCycle.{u, v, w} X R (n + 1) → RegularCycle.{u, v, w} X R (n + 1)) = id := by
            funext ⟨⟨V, K, hK, f, hf, c⟩, hc⟩
            dsimp only [RegularCycle.mapUniform, id]
            have hfeq : ((1 : G) • ·) ∘ f = f := funext fun v ↦ one_smul G (f v)
            congr 1; congr 1
          change Submodule.mapQ _ _ _ _ = LinearMap.id
          have hlmap : Finsupp.lmapDomain R R
              (RegularCycle.mapUniform.{u, v, w, w} (hus 1) :
                RegularCycle.{u, v, w} X R (n + 1) → RegularCycle.{u, v, w} X R (n + 1)) =
              LinearMap.id := by rw [hid, Finsupp.lmapDomain_id]
          simp only [hlmap, Submodule.mapQ_id]
        map_mul' := fun g₁ g₂ ↦ by
          change Submodule.mapQ _ _ _ _ = (Submodule.mapQ _ _ _ _).comp (Submodule.mapQ _ _ _ _)
          rw [← Submodule.mapQ_comp]; congr 1
          have hcomp : (RegularCycle.mapUniform.{u, v, w, w} (hus (g₁ * g₂)) :
              RegularCycle.{u, v, w} X R (n + 1) → RegularCycle.{u, v, w} X R (n + 1)) =
            RegularCycle.mapUniform (hus g₁) ∘ RegularCycle.mapUniform (hus g₂) := by
            funext ⟨⟨V, K, hK, f, hf, c⟩, hc⟩
            dsimp only [RegularCycle.mapUniform, Function.comp_def]
            have hfeq : ((g₁ * g₂) • ·) ∘ f = (g₁ • ·) ∘ ((g₂ • ·) ∘ f) :=
              funext fun v ↦ mul_smul g₁ g₂ (f v)
            congr 1; congr 1
          rw [hcomp, Finsupp.lmapDomain_comp] }).toRingHom

/-- Scalar action of `MonoidAlgebra.single g r` on reduced Steenrod homology. -/
theorem reducedSteenrodHomologyModuleOfUniformSMul_single_smul
    {G : Type*} [Group G] (X : Type w) [PseudoMetricSpace X] [MulAction G X]
    (hus : ∀ g : G, UniformContinuous (g • · : X → X)) (R : Type v) [CommRing R] (n : ℕ)
    (g : G) (r : R) (x : ReducedSteenrodHomology.{u, v, w} X R n) :
    let _ := reducedSteenrodHomologyModuleOfUniformSMul.{u, v, w} X hus R n
    (MonoidAlgebra.single g r : MonoidAlgebra R G) • x =
      r • RegularCycleHomology.mapUniformContinuous (hus g) R (n + 1) x := by
  let _ := reducedSteenrodHomologyModuleOfUniformSMul.{u, v, w} X hus R n
  change (MonoidAlgebra.lift R (Module.End R (ReducedSteenrodHomology.{u, v, w} X R n)) G _)
      (MonoidAlgebra.single g r) x = _
  rw [MonoidAlgebra.lift_single]; rfl

/-- An isometric left `G`-action on `X` equips `ReducedSteenrodHomology X R n` with a canonical
left `MonoidAlgebra R G`-module structure. -/
@[instance_reducible]
noncomputable def reducedSteenrodHomologyModuleMonoidAlgebra
    {G : Type*} [Group G] (X : Type w) [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
    (R : Type v) [CommRing R] (n : ℕ) :
    Module (MonoidAlgebra R G) (ReducedSteenrodHomology.{u, v, w} X R n) :=
  reducedSteenrodHomologyModuleOfUniformSMul X (fun g ↦ (isometry_smul X g).uniformContinuous) R n

end Functoriality

section VanishingAndWitnesses

private theorem perm_fin_two_eq_one {π : Equiv.Perm (Fin 2)}
    (h : π ∈ alternatingGroup (Fin 2)) : π = 1 := by
  rw [Equiv.Perm.mem_alternatingGroup] at h
  revert h π
  decide

private theorem simplexOrdering_equiv_one_eq {V : Type*} {o₁ o₂ : SimplexOrdering V 1}
    (h : o₁.Equiv o₂) : o₁ = o₂ := by
  have h1 : SimplexOrdering.permBetween o₁ o₂ = 1 := perm_fin_two_eq_one h
  have h2 := SimplexOrdering.permute_permBetween o₁ o₂
  rwa [h1, SimplexOrdering.permute_one] at h2

private noncomputable def mkChainOne {ι : Type u} (K : AbstractSimplicialComplex ι)
    {R : Type v} [Ring R] (F : ι → ι → R) (hskew : ∀ a b, F b a = -F a b) :
    K.LocallyFiniteChain R 1 where
  toFun σ :=
    SimplexOrientation.lift
      (fun o ↦ F (o 0).1 (o 1).1)
      (fun o₁ o₂ heq ↦ by rw [simplexOrdering_equiv_one_eq heq])
      σ.orient
  map_opposite' {σ σ'} hopp := by
    have hσ' : σ' = σ.opposite (Nat.le_refl 1) :=
      (OrientedSimplex.isOpposite_iff_eq_opposite (Nat.le_refl 1) σ σ').mp hopp
    subst hσ'
    obtain ⟨o, ho⟩ := σ.exists_ofOrdering
    rw [← ho, OrientedSimplex.opposite_ofOrdering]
    change F (o ((Equiv.swap (0 : Fin 2) 1) 0)).1 (o ((Equiv.swap (0 : Fin 2) 1) 1)).1 =
      -F (o 0).1 (o 1).1
    have hs0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := by decide
    have hs1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := by decide
    rw [hs0, hs1, hskew]

private theorem mkChainOne_ofMap {ι : Type u} (K : AbstractSimplicialComplex ι)
    {R : Type v} [Ring R] (F : ι → ι → R) (hskew : ∀ a b, F b a = -F a b)
    (g : Fin 2 ↪ ι) (hg : Finset.univ.map g ∈ K) :
    mkChainOne K F hskew (OrientedSimplex.ofMap K g hg) = F (g 0) (g 1) := rfl

private def pairEmb {α : Type u} (a b : α) (hne : a ≠ b) : Fin 2 ↪ α where
  toFun i := if i = 0 then a else b
  inj' i j h := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rfl
    · exact False.elim (hne h)
    · exact False.elim (hne h.symm)
    · rfl

private theorem pairEmb_zero {α : Type u} (a b : α) (hne : a ≠ b) :
    pairEmb a b hne 0 = a := rfl

private theorem pairEmb_one {α : Type u} (a b : α) (hne : a ≠ b) :
    pairEmb a b hne 1 = b := rfl

private theorem mem_map_pairEmb_iff {α : Type u} (a b : α) (hne : a ≠ b) (x : α) :
    x ∈ Finset.univ.map (pairEmb a b hne) ↔ x = a ∨ x = b := by
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private theorem pairEmb_subset_cases {α : Type u} {a b : α} (hne : a ≠ b)
    {t : Finset α} (hts : t ⊆ Finset.univ.map (pairEmb a b hne)) (htne : t.Nonempty) :
    t = {a} ∨ t = {b} ∨ t = Finset.univ.map (pairEmb a b hne) := by
  classical
  by_cases ha : a ∈ t
  · by_cases hb : b ∈ t
    · right; right
      refine Finset.Subset.antisymm hts fun x hx ↦ ?_
      rcases (mem_map_pairEmb_iff a b hne x).mp hx with rfl | rfl <;> assumption
    · left
      refine Finset.Subset.antisymm (fun x hx ↦ ?_) (Finset.singleton_subset_iff.mpr ha)
      rcases (mem_map_pairEmb_iff a b hne x).mp (hts hx) with rfl | rfl
      · exact Finset.mem_singleton_self _
      · exact False.elim (hb hx)
  · obtain ⟨x, hx⟩ := htne
    have hxb : x = b := by
      rcases (mem_map_pairEmb_iff a b hne x).mp (hts hx) with rfl | rfl
      · exact False.elim (ha hx)
      · rfl
    right; left
    refine Finset.Subset.antisymm (fun y hy ↦ ?_) (Finset.singleton_subset_iff.mpr (hxb ▸ hx))
    rcases (mem_map_pairEmb_iff a b hne y).mp (hts hy) with rfl | rfl
    · exact False.elim (ha hy)
    · exact Finset.mem_singleton_self _

private noncomputable def singletonSimplex {ι : Type u} (K : AbstractSimplicialComplex ι)
    (v : ι) : K.OrientedSimplex 0 :=
  OrientedSimplex.ofMap K
    ⟨fun _ ↦ v, fun i j _ ↦ (Fin.eq_zero i).trans (Fin.eq_zero j).symm⟩
    (by
      have heq : Finset.univ.map
          ⟨fun _ : Fin 1 ↦ v, fun i j _ ↦ (Fin.eq_zero i).trans (Fin.eq_zero j).symm⟩ = {v} := by
        ext x
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
      rw [heq]; exact K.singleton_mem v)

private theorem orientedSimplexZero_eq_singletonSimplex {ι : Type u}
    {K : AbstractSimplicialComplex ι} (τ : K.OrientedSimplex 0) :
    ∃ v : ι, τ.face.1.1 = {v} ∧ τ = singletonSimplex K v := by
  obtain ⟨o, -⟩ := τ.exists_ofOrdering
  let v : ι := (o 0).1
  have hface : τ.face.1.1 = {v} := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := o.surjective ⟨x, hx⟩
      rw [Fin.eq_zero i] at hi
      exact Finset.mem_singleton.mpr (congrArg Subtype.val hi).symm
    · intro hx
      rw [Finset.mem_singleton.mp hx]
      exact (o 0).2
  refine ⟨v, hface, ?_⟩
  have hcell : τ.face = (singletonSimplex K v).face := by
    apply Subtype.ext; apply Subtype.ext
    change τ.face.1.1 = Finset.univ.map _
    rw [hface]; ext x
    simp only [Finset.mem_singleton, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨0, h.symm⟩, fun ⟨_, h⟩ ↦ h.symm⟩
  have heq0 : ∀ (α β : K.OrientedSimplex 0), α.face = β.face → α = β := by
    rintro ⟨ca, ωa⟩ ⟨cb, ωb⟩ h
    dsimp only at h; subst h
    exact congrArg (OrientedSimplex.mk ca) (Subsingleton.elim ωa ωb)
  exact heq0 τ (singletonSimplex K v) hcell

private theorem orientedBoundarySimplex_one_ofMap {ι : Type u} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι)
    (g : Fin 2 ↪ ι) (hg : Finset.univ.map g ∈ K) (τ : K.OrientedSimplex 0)
    (v : ι) (hv : τ.face.1.1 = {v}) :
    (orientedBoundarySimplex (OrientedSimplex.ofMap K g hg)) τ =
      (if g 1 = v then 1 else 0) - (if g 0 = v then 1 else 0) := by
  let c₁ : K.RealizationCell 1 := ⟨⟨Finset.univ.map g, hg⟩, by simp⟩
  have hfd0 : (OrientedSimplex.faceDelete K c₁ (SimplexOrdering.ofEmbedding g) 0).face.1.1 =
      {g 1} := by
    rw [OrientedSimplex.faceDelete_def, OrientedSimplex.ofMap_face_val]
    ext x; simp [Fin.succAbove]; rfl
  have hfd1 : (OrientedSimplex.faceDelete K c₁ (SimplexOrdering.ofEmbedding g) 1).face.1.1 =
      {g 0} := by
    rw [OrientedSimplex.faceDelete_def, OrientedSimplex.ofMap_face_val]
    ext x; simp [Fin.succAbove]; rfl
  rw [OrientedSimplex.ofMap_def, orientedBoundarySimplex_ofOrdering,
    orientedBoundaryOrdering_def, Fin.sum_univ_two]
  have heval : ∀ (α : K.OrientedSimplex 0) (u : ι), α.face.1.1 = {u} →
      (elementaryChain α) τ = if u = v then 1 else 0 := by
    intro α u hu
    by_cases huv : u = v
    · rw [ite_eq_left huv]
      have hfeq : τ.face = α.face := Subtype.ext (Subtype.ext (hv.trans (huv ▸ hu.symm)))
      have hαeq : τ = α := by
        obtain ⟨ca, ωa⟩ := τ; obtain ⟨cb, ωb⟩ := α
        dsimp only at hfeq; subst hfeq
        exact congrArg (OrientedSimplex.mk ca) (Subsingleton.elim ωa ωb)
      rw [hαeq, elementaryChain_apply_self]
    · rw [ite_eq_right huv]
      refine elementaryChain_apply_of_ne_face fun hfeq ↦ huv ?_
      have hset : ({v} : Finset ι) = {u} :=
        hv.symm.trans ((congrArg (fun z : K.RealizationCell 0 ↦ z.1.1) hfeq).trans hu)
      exact (Finset.singleton_injective hset).symm
  change ((-1 : ℤ) ^ (0 : ℕ) * (elementaryChain _) τ) +
      ((-1 : ℤ) ^ (1 : ℕ) * (elementaryChain _) τ) = _
  rw [heval _ (g 1) hfd0, heval _ (g 0) hfd1]
  ring

private theorem cellBoundaryTerm_eq_of_face {ι : Type u} {K : AbstractSimplicialComplex ι}
    {R : Type v} [Ring R] (ω₁ : K.OrientationChoice 1) (d : K.LocallyFiniteChain R 1)
    (τ : K.OrientedSimplex 0) (σ : K.OrientedSimplex 1) :
    ((orientedBoundarySimplex ⟨σ.face, ω₁ σ.face⟩) τ) • d ⟨σ.face, ω₁ σ.face⟩ =
      ((orientedBoundarySimplex σ) τ) • d σ := by
  rcases SimplexOrientation.eq_or_eq_opposite (Nat.le_refl 1) (ω₁ σ.face) σ.orient with h | h
  · rw [congrArg (OrientedSimplex.mk _) h]
  · have hopp : (⟨σ.face, ω₁ σ.face⟩ : K.OrientedSimplex 1) = σ.opposite (Nat.le_refl 1) :=
      congrArg (OrientedSimplex.mk _) h
    rw [hopp, orientedBoundarySimplex_opposite (hp := Nat.le_refl 1), OrientedChain.neg_apply,
      d.map_opposite_eq_neg (Nat.le_refl 1), neg_smul, smul_neg, neg_neg]

private def rayEdgeEmb {V : Type u} (v : V) (n : ℕ) : Fin 2 ↪ V × ℕ :=
  pairEmb (v, n) (v, n + 1) (fun h ↦ by have := (Prod.mk.inj h).2; omega)

/-- Ray forest attached to `K`: `K × {0}` together with infinite vertical rays `{v} × ℕ`. -/
private def rayForestComplex {V : Type u} (K : AbstractSimplicialComplex V) :
    AbstractSimplicialComplex (V × ℕ) where
  faces :=
    (Finset.map ⟨fun v ↦ (v, 0), fun _ _ h ↦ (Prod.mk.inj h).1⟩ '' K.faces) ∪
    {s | ∃ (v : V) (n : ℕ), s = {(v, n)}} ∪
    {s | ∃ (v : V) (n : ℕ), s = Finset.univ.map (rayEdgeEmb v n)}
  isRelLowerSet_faces := by
    rintro s ((⟨s₀, hs₀, rfl⟩ | ⟨v, n, rfl⟩) | ⟨v, n, rfl⟩)
    · exact ⟨(K.isRelLowerSet_faces hs₀).1.map, fun t hts htne ↦
        Or.inl (Or.inl (image_face_down_closed K _ hs₀ hts htne))⟩
    · refine ⟨Finset.singleton_nonempty _, fun t hts htne ↦ ?_⟩
      obtain ⟨x, hx⟩ := htne
      exact Or.inl (Or.inr ⟨v, n, Finset.Subset.antisymm hts
        (Finset.singleton_subset_iff.mpr ((Finset.mem_singleton.mp (hts hx)) ▸ hx))⟩)
    · refine ⟨Finset.univ_nonempty.map, fun t hts htne ↦ ?_⟩
      rcases pairEmb_subset_cases _ hts htne with h | h | h
      · exact Or.inl (Or.inr ⟨v, n, h⟩)
      · exact Or.inl (Or.inr ⟨v, n + 1, h⟩)
      · exact Or.inr ⟨v, n, h⟩
  singleton_mem := fun ⟨v, n⟩ ↦ Or.inl (Or.inr ⟨v, n, rfl⟩)

private theorem isLocallyFinite_rayForestComplex {V : Type u} {K : AbstractSimplicialComplex V}
    (hK : K.IsLocallyFinite) : (rayForestComplex K).IsLocallyFinite := by
  classical
  rintro ⟨v, n⟩
  let e0 : V ↪ V × ℕ := ⟨fun w ↦ (w, 0), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  let S : Set (Finset (V × ℕ)) :=
    (if n = 0 then Finset.map e0 '' {s ∈ K.faces | v ∈ s} else ∅) ∪
    {{(v, n)}, Finset.univ.map (rayEdgeEmb v n), Finset.univ.map (rayEdgeEmb v (n - 1))}
  have hSfin : S.Finite := by
    refine Set.Finite.union ?_ (by simp)
    split_ifs
    · exact (hK v).image _
    · exact Set.finite_empty
  refine hSfin.subset ?_
  rintro s ⟨((⟨s₀, hs₀, rfl⟩ | ⟨w, m, rfl⟩) | ⟨w, m, rfl⟩), hmem⟩
  · obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp hmem
    cases heq
    left; rw [ite_eq_left rfl]
    exact ⟨s₀, ⟨hs₀, hw⟩, rfl⟩
  · cases Finset.mem_singleton.mp hmem
    right; left; rfl
  · rcases (mem_map_pairEmb_iff _ _ _ _).mp hmem with h | h
    · cases h; right; right; left; rfl
    · cases h; right; right; right; simp

private theorem isRegularVertexMap_rayForestComplex {V : Type u} {X : Type w}
    [PseudoMetricSpace X] {K : AbstractSimplicialComplex V} {f : V → X}
    (hf : K.IsRegularVertexMap f) :
    (rayForestComplex K).IsRegularVertexMap (fun p ↦ f p.1) := by
  intro ε hε
  let e0 : V ↪ V × ℕ := ⟨fun w ↦ (w, 0), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  refine ((hf ε hε).image (Finset.map e0)).subset ?_
  rintro s ⟨((⟨s₀, hs₀, rfl⟩ | ⟨w, m, rfl⟩) | ⟨w, m, rfl⟩), hbad⟩
  · refine ⟨s₀, ⟨hs₀, fun hgood ↦ hbad fun u hu v hv ↦ ?_⟩, rfl⟩
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_map.mp hv
    exact hgood u₀ hu₀ v₀ hv₀
  · refine False.elim (hbad fun u hu v hv ↦ ?_)
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv, dist_self]
    exact hε
  · refine False.elim (hbad fun u hu v hv ↦ ?_)
    have huw : u.1 = w := by
      rcases (mem_map_pairEmb_iff _ _ _ u).mp hu with rfl | rfl <;> rfl
    have hvw : v.1 = w := by
      rcases (mem_map_pairEmb_iff _ _ _ v).mp hv with rfl | rfl <;> rfl
    change dist (f u.1) (f v.1) < ε
    rw [huw, hvw, dist_self]
    exact hε

/-- Unshifted degree-`0` regular cycle homology vanishes identically on every pseudometric space
(`H_0^{reg}(X; R) = 0`), justifying the degree shift in reduced Steenrod homology. -/
theorem subsingleton_regularCycleHomology_zero (X : Type w) [PseudoMetricSpace X]
    (R : Type v) [Ring R] : Subsingleton (RegularCycleHomology.{u, v, w} X R 0) := by
  classical
  have hzero : ∀ C : RegularCycle.{u, v, w} X R 0,
      C.IsRegularlyHomologous (RegularCycle.zeroCycle X R 0) := by
    intro C
    let B := rayForestComplex C.K
    let hB := isLocallyFinite_rayForestComplex C.locallyFinite
    let e0 : C.V ↪ C.V × ℕ := ⟨fun v ↦ (v, 0), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    have hMap₁ : ∀ s ∈ C.K.faces, Finset.map e0 s ∈ B.faces :=
      fun s hs ↦ Or.inl (Or.inl ⟨s, hs, rfl⟩)
    have hMap₂ : ∀ s ∈ (RegularCycle.zeroCycle.{u, v, w} X R 0).K.faces,
        Finset.map ⟨PEmpty.elim, fun x ↦ x.elim⟩ s ∈ B.faces := fun _ hs ↦ False.elim hs
    let coeffV (v : C.V) : R := C.chain (singletonSimplex C.K v)
    let F : C.V × ℕ → C.V × ℕ → R := fun p q ↦
      if p.1 = q.1 then
        (if q.2 = p.2 + 1 then -coeffV p.1 else 0) +
        (if p.2 = q.2 + 1 then coeffV p.1 else 0)
      else 0
    have hskew : ∀ p q, F q p = -F p q := by
      intro p q; dsimp only [F]
      by_cases hpq : p.1 = q.1
      · rw [ite_eq_left hpq.symm, ite_eq_left hpq, hpq]
        by_cases h1 : p.2 = q.2 + 1
        · rw [ite_eq_left h1, ite_eq_right (by omega : ¬ (q.2 = p.2 + 1)),
            ite_eq_right (by omega : ¬ (q.2 = p.2 + 1)), ite_eq_left h1]; abel
        · rw [ite_eq_right h1, ite_eq_right h1]
          by_cases h2 : q.2 = p.2 + 1 <;> [rw [ite_eq_left h2, ite_eq_left h2];
            rw [ite_eq_right h2, ite_eq_right h2]] <;> abel
      · rw [ite_eq_right (Ne.symm hpq), ite_eq_right hpq, neg_zero]
    let w : B.LocallyFiniteChain R 1 := mkChainOne B F hskew
    refine ⟨C.V × ℕ, B, hB, fun p ↦ C.f p.1, isRegularVertexMap_rayForestComplex C.regular,
      e0, e0.injective, hMap₁, PEmpty.elim, fun x ↦ x.elim, hMap₂,
      w, fun _ ↦ rfl, fun x ↦ x.elim, ?_⟩
    rw [show (RegularCycle.zeroCycle.{u, v, w} X R 0).chain = 0 from rfl, map_zero, sub_zero]
    ext τ
    obtain ⟨⟨v, n⟩, hτface, hτeq⟩ := orientedSimplexZero_eq_singletonSimplex τ
    let ω₁ := Classical.choice (B.nonempty_orientationChoice 1)
    rw [locallyFiniteBoundary_apply hB R ω₁ w τ]
    have hedgeMem (m : ℕ) : Finset.univ.map (rayEdgeEmb v m) ∈ B.faces := Or.inr ⟨v, m, rfl⟩
    let edgeCell (m : ℕ) : B.RealizationCell 1 :=
      (OrientedSimplex.ofMap B (rayEdgeEmb v m) (hedgeMem m)).face
    have hcellZero : ∀ s : B.RealizationCell 1, (v, n) ∈ s.1.1 →
        (∀ m : ℕ, s ≠ edgeCell m) →
        ((orientedBoundarySimplex ⟨s, ω₁ s⟩) τ) • w ⟨s, ω₁ s⟩ = 0 := by
      intro s hmem hnotEdge
      rcases s.1.2 with ((⟨s₀, _, hs₀eq⟩ | ⟨w₀, m, heq⟩) | ⟨w₀, m, heq⟩)
      · obtain ⟨o, ho⟩ := (⟨s, ω₁ s⟩ : B.OrientedSimplex 1).exists_ofOrdering
        have ho0 : ((o 0).1).2 = 0 := by
          have h0m : (o 0).1 ∈ Finset.map ⟨fun v ↦ (v, 0), fun _ _ h ↦ (Prod.mk.inj h).1⟩ s₀ := by
            rw [hs₀eq]; exact (o 0).2
          obtain ⟨_, _, hu⟩ := Finset.mem_map.mp h0m
          exact (congrArg Prod.snd hu).symm
        have ho1 : ((o 1).1).2 = 0 := by
          have h1m : (o 1).1 ∈ Finset.map ⟨fun v ↦ (v, 0), fun _ _ h ↦ (Prod.mk.inj h).1⟩ s₀ := by
            rw [hs₀eq]; exact (o 1).2
          obtain ⟨_, _, hu⟩ := Finset.mem_map.mp h1m
          exact (congrArg Prod.snd hu).symm
        have hw0 : w ⟨s, ω₁ s⟩ = 0 := by
          rw [← ho]; change F (o 0).1 (o 1).1 = 0
          dsimp only [F]; rw [ho0, ho1]; simp
        rw [hw0, smul_zero]
      · have hcard := s.2; rw [heq] at hcard; simp at hcard
      · have hvw : w₀ = v := by
          rw [heq] at hmem
          rcases (mem_map_pairEmb_iff _ _ _ _).mp hmem with h | h <;>
            exact (Prod.mk.inj h).1.symm
        subst hvw
        exact False.elim (hnotEdge m (Subtype.ext (Subtype.ext heq)))
    have hcellEval : ∀ m : ℕ,
        ((orientedBoundarySimplex ⟨edgeCell m, ω₁ (edgeCell m)⟩) τ) •
          w ⟨edgeCell m, ω₁ (edgeCell m)⟩ =
          (((if m + 1 = n then 1 else 0) - (if m = n then 1 else 0) : ℤ) • (-coeffV v)) := by
      intro m
      rw [cellBoundaryTerm_eq_of_face ω₁ w τ
          (OrientedSimplex.ofMap B (rayEdgeEmb v m) (hedgeMem m)),
        mkChainOne_ofMap,
        orientedBoundarySimplex_one_ofMap B (rayEdgeEmb v m) (hedgeMem m) τ (v, n) hτface]
      have hwval : F (rayEdgeEmb v m 0) (rayEdgeEmb v m 1) = -coeffV v := by
        change F (v, m) (v, m + 1) = -coeffV v
        dsimp only [F]
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by omega : ¬ (m = m + 1 + 1)),
          add_zero]
      rw [hwval]; congr 1
      simp only [rayEdgeEmb, pairEmb_one, pairEmb_zero, Prod.mk.injEq, true_and]
    cases n with
    | zero =>
      have hmem0 : edgeCell 0 ∈ (hB.finite_coboundaryCells τ).toFinset := by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hτface, Finset.singleton_subset_iff]
        exact (mem_map_pairEmb_iff _ _ _ _).mpr (Or.inl rfl)
      rw [Finset.sum_eq_single (edgeCell 0)]
      · rw [hcellEval 0]
        simp only [Nat.succ_ne_zero, ite_false, ite_true, zero_sub, neg_smul, one_smul, neg_neg]
        have hτmap : τ = OrientedSimplex.mapInjective e0.injective hMap₁
            (singletonSimplex C.K v) := by
          rw [hτeq, singletonSimplex, singletonSimplex, mapInjective_ofMap]
          exact (OrientedSimplex.ofMap_eq_ofMap_iff B _ _).mpr ⟨1, Subgroup.one_mem _, rfl⟩
        rw [hτmap, LocallyFiniteChain.pushforward_apply_mapInjective]
      · intro s hs hne0
        have hmem_s : (v, 0) ∈ s.1.1 :=
          Finset.singleton_subset_iff.mp (hτface ▸ (hB.finite_coboundaryCells τ).mem_toFinset.mp hs)
        refine hcellZero s hmem_s fun m hm ↦ ?_
        cases m with
        | zero => exact hne0 hm
        | succ k =>
          rw [hm] at hmem_s
          rcases (mem_map_pairEmb_iff _ _ _ _).mp hmem_s with h | h <;> simp at h
      · intro habs; exact False.elim (habs hmem0)
    | succ k =>
      have hpush_out : LocallyFiniteChain.pushforward e0.injective hMap₁ R 0 C.chain τ = 0 := by
        refine LocallyFiniteChain.pushforward_apply_of_not_exists e0.injective hMap₁ _ _ ?_
        rintro ⟨σ₀, rfl⟩
        have hm : (v, k + 1) ∈ Finset.map ⟨e0, e0.injective⟩ σ₀.face.1.1 := by
          rw [← mapInjective_face_val e0.injective hMap₁ σ₀, hτface]
          exact Finset.mem_singleton_self _
        obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hm
        have h0 : (0 : ℕ) = k + 1 := congrArg Prod.snd heq; omega
      rw [hpush_out]
      have hmem1 : edgeCell k ∈ (hB.finite_coboundaryCells τ).toFinset := by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hτface, Finset.singleton_subset_iff]
        exact (mem_map_pairEmb_iff _ _ _ _).mpr (Or.inr rfl)
      have hmem2 : edgeCell (k + 1) ∈ (hB.finite_coboundaryCells τ).toFinset := by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hτface, Finset.singleton_subset_iff]
        exact (mem_map_pairEmb_iff _ _ _ _).mpr (Or.inl rfl)
      have hne12 : edgeCell k ≠ edgeCell (k + 1) := by
        intro heq
        have hv0 : (v, k) ∈ (edgeCell (k + 1)).1.1 := by
          rw [← heq]; exact (mem_map_pairEmb_iff _ _ _ _).mpr (Or.inl rfl)
        rcases (mem_map_pairEmb_iff _ _ _ _).mp hv0 with h | h <;>
          { have := (Prod.mk.inj h).2; omega }
      have hsubPair : {edgeCell k, edgeCell (k + 1)} ⊆ (hB.finite_coboundaryCells τ).toFinset := by
        intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact hmem1
        · rw [Finset.mem_singleton.mp hs']; exact hmem2
      rw [← Finset.sum_subset hsubPair]
      · rw [Finset.sum_pair hne12, hcellEval k, hcellEval (k + 1)]
        simp
      · intro s hs hnot
        have hmem_s : (v, k + 1) ∈ s.1.1 :=
          Finset.singleton_subset_iff.mp (hτface ▸ (hB.finite_coboundaryCells τ).mem_toFinset.mp hs)
        refine hcellZero s hmem_s fun m hm ↦ ?_
        rw [hm] at hmem_s
        rcases (mem_map_pairEmb_iff _ _ _ _).mp hmem_s with h | h
        · have hmk : m = k + 1 := (Prod.mk.inj h).2.symm
          exact hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
            (hm.trans (congrArg edgeCell hmk)))))
        · have hmk : m = k := by have := (Prod.mk.inj h).2; omega
          exact hnot (Finset.mem_insert.mpr (Or.inl (hm.trans (congrArg edgeCell hmk))))
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨Cx, rfl⟩ := RegularCycle.exists_homologyClass_eq x
  obtain ⟨Cy, rfl⟩ := RegularCycle.exists_homologyClass_eq y
  rw [RegularCycle.homologyClass_eq_of_isRegularlyHomologous (hzero Cx),
    RegularCycle.homologyClass_eq_of_isRegularlyHomologous (hzero Cy)]

/-- Every empty pseudometric space has trivial reduced Steenrod homology in all degrees. -/
theorem subsingleton_reducedSteenrodHomology_of_isEmpty (X : Type w) [PseudoMetricSpace X]
    [IsEmpty X] (R : Type v) [Ring R] (n : ℕ) :
    Subsingleton (ReducedSteenrodHomology.{u, v, w} X R n) := by
  have hzero : ∀ C : RegularCycle.{u, v, w} X R (n + 1),
      C.IsRegularlyHomologous (RegularCycle.zeroCycle X R (n + 1)) := fun C ↦ by
    have hempty : IsEmpty C.V := ⟨fun v ↦ isEmptyElim (C.f v)⟩
    let Z := RegularCycle.zeroCycle.{u, v, w} X R (n + 1)
    refine ⟨PEmpty.{u + 1}, Z.K, Z.locallyFinite, PEmpty.elim,
      Z.regular, fun v ↦ hempty.elim v, fun v ↦ hempty.elim v,
      fun s hs ↦ by
        obtain ⟨v, _⟩ := (C.K.isRelLowerSet_faces hs).1
        exact hempty.elim v,
      id, Function.injective_id, fun _ hs ↦ False.elim hs, 0,
      fun v ↦ hempty.elim v, fun _ ↦ rfl, ?_⟩
    rw [map_zero]
    ext τ
    obtain ⟨o, -⟩ := τ.exists_ofOrdering
    exact (o 0).1.elim
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨Cx, rfl⟩ := RegularCycle.exists_homologyClass_eq x
  obtain ⟨Cy, rfl⟩ := RegularCycle.exists_homologyClass_eq y
  rw [RegularCycle.homologyClass_eq_of_isRegularlyHomologous (hzero Cx),
    RegularCycle.homologyClass_eq_of_isRegularlyHomologous (hzero Cy)]

section SphereZeroWitness

private abbrev SphereZero : Type := Metric.sphere (0 : ℝ) 1

private def sphereZeroPos : SphereZero :=
  ⟨1, by rw [Metric.mem_sphere, Real.dist_eq]; norm_num⟩

private def sphereZeroNeg : SphereZero :=
  ⟨-1, by rw [Metric.mem_sphere, Real.dist_eq]; norm_num⟩

private theorem sphereZero_eq_pos_or_neg (x : SphereZero) :
    x = sphereZeroPos ∨ x = sphereZeroNeg := by
  have hnorm : |(x : ℝ)| = 1 := by
    have hx := x.2
    rwa [Metric.mem_sphere, Real.dist_eq, sub_zero] at hx
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hnorm with h | h
  · left; exact Subtype.ext h
  · right; exact Subtype.ext h

private theorem dist_sphereZero_of_ne {x y : SphereZero} (hne : x ≠ y) : dist x y = 2 := by
  rcases sphereZero_eq_pos_or_neg x with rfl | rfl <;>
    rcases sphereZero_eq_pos_or_neg y with rfl | rfl
  · exact False.elim (hne rfl)
  · change dist (1 : ℝ) (-1) = 2; rw [Real.dist_eq]; norm_num
  · change dist (-1 : ℝ) 1 = 2; rw [Real.dist_eq]; norm_num
  · exact False.elim (hne rfl)

private noncomputable def posInd (x : SphereZero) : ℤ := by
  classical
  exact if x = sphereZeroPos then 1 else 0

private noncomputable def edgeCocycle {ι : Type u} {K : AbstractSimplicialComplex ι}
    (f : ι → SphereZero) : K.LocallyFiniteChain ℤ 1 :=
  mkChainOne K (fun a b ↦ posInd (f b) - posInd (f a)) (fun a b ↦ by ring)

private theorem edgeCocycle_eq_zero_of_dist_lt_one {ι : Type u}
    {K : AbstractSimplicialComplex ι} {f : ι → SphereZero}
    (σ : K.OrientedSimplex 1)
    (hsmall : ∀ u ∈ σ.face.1.1, ∀ v ∈ σ.face.1.1, dist (f u) (f v) < 1) :
    edgeCocycle f σ = 0 := by
  obtain ⟨o, ho⟩ := σ.exists_ofOrdering
  have heq : f (o 0).1 = f (o 1).1 := by
    by_contra hne
    have hd := dist_sphereZero_of_ne hne
    have hlt := hsmall (o 0).1 (o 0).2 (o 1).1 (o 1).2
    linarith
  rw [← ho]
  change posInd (f (o 1).1) - posInd (f (o 0).1) = 0
  rw [heq, sub_self]

private noncomputable def cellFluxTerm {ι : Type u} {K : AbstractSimplicialComplex ι}
    {R : Type v} [Ring R] (f : ι → SphereZero) (c : K.LocallyFiniteChain R 1)
    (s : K.RealizationCell 1) : R :=
  let ω := Classical.choice (K.nonempty_orientationChoice 1)
  (edgeCocycle f ⟨s, ω s⟩) • c ⟨s, ω s⟩

private theorem cellFluxTerm_orient {ι : Type u} {K : AbstractSimplicialComplex ι}
    {R : Type v} [Ring R] (f : ι → SphereZero) (c : K.LocallyFiniteChain R 1)
    (s : K.RealizationCell 1) (ω' : SimplexOrientation s.1.1 1) :
    cellFluxTerm f c s = (edgeCocycle f ⟨s, ω'⟩) • c ⟨s, ω'⟩ := by
  dsimp only [cellFluxTerm]
  set ω₀ := (Classical.choice (K.nonempty_orientationChoice 1)) s
  rcases SimplexOrientation.eq_or_eq_opposite (Nat.le_refl 1) ω₀ ω' with h | h
  · rw [h]
  · have hopp : (⟨s, ω₀⟩ : K.OrientedSimplex 1) =
        (⟨s, ω'⟩ : K.OrientedSimplex 1).opposite (Nat.le_refl 1) :=
      congrArg (OrientedSimplex.mk s) h
    rw [hopp, (edgeCocycle f).map_opposite_eq_neg (Nat.le_refl 1),
      c.map_opposite_eq_neg (Nat.le_refl 1), neg_smul, smul_neg, neg_neg]

private theorem finite_largeCells {ι : Type u} {K : AbstractSimplicialComplex ι}
    {f : ι → SphereZero} (hf : K.IsRegularVertexMap f) (p : ℕ) :
    {s : K.RealizationCell p | ¬ ∀ u ∈ s.1.1, ∀ v ∈ s.1.1, dist (f u) (f v) < 1}.Finite := by
  have hinj : Function.Injective (fun s : K.RealizationCell p ↦ s.1.1) :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  exact ((hf 1 zero_lt_one).preimage hinj.injOn).subset fun s hs ↦ ⟨s.1.2, hs⟩

private noncomputable def chainFlux {ι : Type u} {K : AbstractSimplicialComplex ι}
    {R : Type v} [Ring R] {f : ι → SphereZero} (hf : K.IsRegularVertexMap f)
    (c : K.LocallyFiniteChain R 1) : R :=
  ∑ s ∈ (finite_largeCells hf 1).toFinset, cellFluxTerm f c s

private theorem chainFlux_zero {ι : Type u} {K : AbstractSimplicialComplex ι}
    {R : Type v} [Ring R] {f : ι → SphereZero} (hf : K.IsRegularVertexMap f) :
    chainFlux hf (0 : K.LocallyFiniteChain R 1) = 0 := by
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  dsimp only [cellFluxTerm]; simp

private theorem chainFlux_add {ι : Type u} {K : AbstractSimplicialComplex ι}
    {R : Type v} [Ring R] {f : ι → SphereZero} (hf : K.IsRegularVertexMap f)
    (c₁ c₂ : K.LocallyFiniteChain R 1) :
    chainFlux hf (c₁ + c₂) = chainFlux hf c₁ + chainFlux hf c₂ := by
  dsimp only [chainFlux, cellFluxTerm]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ smul_add _ _ _

private theorem chainFlux_sub {ι : Type u} {K : AbstractSimplicialComplex ι}
    {R : Type v} [Ring R] {f : ι → SphereZero} (hf : K.IsRegularVertexMap f)
    (c₁ c₂ : K.LocallyFiniteChain R 1) :
    chainFlux hf (c₁ - c₂) = chainFlux hf c₁ - chainFlux hf c₂ := by
  dsimp only [chainFlux, cellFluxTerm]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ smul_sub _ _ _

private theorem chainFlux_smul {ι : Type u} {K : AbstractSimplicialComplex ι}
    {R : Type v} [Ring R] {f : ι → SphereZero} (hf : K.IsRegularVertexMap f)
    (r : R) (c : K.LocallyFiniteChain R 1) :
    chainFlux hf (r • c) = r * chainFlux hf c := by
  dsimp only [chainFlux, cellFluxTerm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  set ωs := (Classical.choice (K.nonempty_orientationChoice 1)) s
  change (edgeCocycle f ⟨s, ωs⟩) • (r • c ⟨s, ωs⟩) =
    r • ((edgeCocycle f ⟨s, ωs⟩) • c ⟨s, ωs⟩)
  exact smul_comm _ r _

private theorem chainFlux_pushforward {ι₁ ι₂ : Type u}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂}
    {R : Type v} [Ring R] {f₁ : ι₁ → SphereZero} {f₂ : ι₂ → SphereZero}
    (hf₁ : K₁.IsRegularVertexMap f₁) (hf₂ : K₂.IsRegularVertexMap f₂)
    {ι : ι₁ → ι₂} (hι : Function.Injective ι)
    (hMap : ∀ s ∈ K₁.faces, Finset.map ⟨ι, hι⟩ s ∈ K₂.faces)
    (hcomp : ∀ v, f₂ (ι v) = f₁ v) (c : K₁.LocallyFiniteChain R 1) :
    chainFlux hf₂ (LocallyFiniteChain.pushforward hι hMap R 1 c) = chainFlux hf₁ c := by
  classical
  let cellMap : K₁.RealizationCell 1 → K₂.RealizationCell 1 := fun s ↦
    ⟨⟨Finset.map ⟨ι, hι⟩ s.1.1, hMap s.1.1 s.1.2⟩, by simp [s.2]⟩
  have hcellInj : Function.Injective cellMap := fun _ _ h ↦
    Subtype.ext (Subtype.ext (Finset.map_injective ⟨ι, hι⟩
      (congrArg (fun z : K₂.RealizationCell 1 ↦ z.1.1) h)))
  let A₁ := (finite_largeCells hf₁ 1).toFinset
  let A₂ := (finite_largeCells hf₂ 1).toFinset
  have himg : A₁.image cellMap ⊆ A₂ := by
    intro s₂ hs₂
    obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hs₂
    have hbad₁ := (finite_largeCells hf₁ 1).mem_toFinset.mp hs₁
    refine (finite_largeCells hf₂ 1).mem_toFinset.mpr fun hgood₂ ↦ hbad₁ fun u hu v hv ↦ ?_
    rw [← hcomp u, ← hcomp v]
    exact hgood₂ (ι u) (Finset.mem_map_of_mem _ hu) (ι v) (Finset.mem_map_of_mem _ hv)
  dsimp only [chainFlux]
  rw [← Finset.sum_subset himg]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ hcellInj h]
    let ω₁ := Classical.choice (K₁.nonempty_orientationChoice 1)
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    let σ₁ : K₁.OrientedSimplex 1 := ⟨s₁, ω₁ s₁⟩
    let σ₂ := OrientedSimplex.mapInjective hι hMap σ₁
    obtain ⟨o₁, ho₁⟩ := σ₁.exists_ofOrdering
    have hσ₁eq : σ₁ = OrientedSimplex.ofMap K₁ (embOfOrdering o₁)
        (by rw [univ_map_embOfOrdering]; exact s₁.1.2) :=
      ho₁.symm.trans (ofOrdering_eq_ofMap K₁ s₁ o₁)
    have hσ₂eq : σ₂ = OrientedSimplex.ofMap K₂ ((embOfOrdering o₁).trans ⟨ι, hι⟩)
        (by rw [← Finset.map_map, univ_map_embOfOrdering]; exact hMap _ s₁.1.2) :=
      (congrArg (OrientedSimplex.mapInjective hι hMap) hσ₁eq).trans
        (mapInjective_ofMap hι hMap _ _)
    have hface₂ : σ₂.face = cellMap s₁ :=
      Subtype.ext (Subtype.ext (mapInjective_face_val hι hMap σ₁))
    have hpair : ∀ (x : K₂.OrientedSimplex 1) (hx : x.face = cellMap s₁),
        (⟨cellMap s₁, hx ▸ x.orient⟩ : K₂.OrientedSimplex 1) = x := by
      rintro ⟨a, b⟩ hx; dsimp only at hx; subst hx; rfl
    rw [cellFluxTerm_orient f₂ _ (cellMap s₁) (hface₂ ▸ σ₂.orient),
      cellFluxTerm_orient f₁ c s₁ (ω₁ s₁), hpair σ₂ hface₂]
    dsimp only [σ₂]
    rw [LocallyFiniteChain.pushforward_apply_mapInjective]
    congr 1
    have hc1 : edgeCocycle f₂ σ₂ =
        posInd (f₂ (ι (o₁ 1).1)) - posInd (f₂ (ι (o₁ 0).1)) :=
      (congrArg (edgeCocycle f₂) hσ₂eq).trans rfl
    have hc2 : edgeCocycle f₁ σ₁ = posInd (f₁ (o₁ 1).1) - posInd (f₁ (o₁ 0).1) :=
      (congrArg (edgeCocycle f₁) hσ₁eq).trans rfl
    change edgeCocycle f₂ σ₂ = edgeCocycle f₁ σ₁
    rw [hc1, hc2, hcomp, hcomp]
  · intro s₂ hs₂ hnot
    dsimp only [cellFluxTerm]
    set ω₂s := (Classical.choice (K₂.nonempty_orientationChoice 1)) s₂
    have h0 : LocallyFiniteChain.pushforward hι hMap R 1 c ⟨s₂, ω₂s⟩ = 0 := by
      refine LocallyFiniteChain.pushforward_apply_of_not_exists hι hMap c ⟨s₂, ω₂s⟩ ?_
      rintro ⟨σ₁, hσ₁⟩
      have hs₂val : s₂ = cellMap σ₁.face := by
        apply Subtype.ext; apply Subtype.ext
        have := congrArg (fun z : K₂.OrientedSimplex 1 ↦ z.face.1.1) hσ₁
        simpa [cellMap, mapInjective_face_val] using this.symm
      apply hnot
      refine Finset.mem_image.mpr ⟨σ₁.face, ?_, hs₂val.symm⟩
      have hbad₂ := (finite_largeCells hf₂ 1).mem_toFinset.mp hs₂
      refine (finite_largeCells hf₁ 1).mem_toFinset.mpr fun hgood₁ ↦ hbad₂ fun u₂ hu₂ v₂ hv₂ ↦ ?_
      rw [hs₂val] at hu₂ hv₂
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp hu₂
      obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_map.mp hv₂
      change dist (f₂ (ι u₁)) (f₂ (ι v₁)) < 1
      rw [hcomp, hcomp]; exact hgood₁ u₁ hu₁ v₁ hv₁
    rw [h0, smul_zero]

private theorem chainFlux_boundary_eq_zero {ι : Type u} {B : AbstractSimplicialComplex ι}
    (hB : B.IsLocallyFinite) {R : Type v} [Ring R] {g : ι → SphereZero}
    (hg : B.IsRegularVertexMap g) (w : B.LocallyFiniteChain R 2) :
    chainFlux hg (locallyFiniteBoundary hB R 1 w) = 0 := by
  classical
  let ω₁ := Classical.choice (B.nonempty_orientationChoice 1)
  let ω₂ := Classical.choice (B.nonempty_orientationChoice 2)
  let S₁ := (finite_largeCells hg 1).toFinset
  let T₂ := (finite_largeCells hg 2).toFinset
  dsimp only [chainFlux]
  have hinner : ∀ s ∈ S₁,
      cellFluxTerm g (locallyFiniteBoundary hB R 1 w) s =
        ∑ t ∈ T₂, ((edgeCocycle g ⟨s, ω₁ s⟩) *
          ((orientedBoundarySimplex ⟨t, ω₂ t⟩) ⟨s, ω₁ s⟩)) • w ⟨t, ω₂ t⟩ := by
    intro s hs
    have hbad_s := (finite_largeCells hg 1).mem_toFinset.mp hs
    rw [cellFluxTerm_orient g _ s (ω₁ s), locallyFiniteBoundary_apply hB R ω₂ w ⟨s, ω₁ s⟩]
    have hsub : (hB.finite_coboundaryCells ⟨s, ω₁ s⟩).toFinset ⊆ T₂ := fun t ht ↦ by
      have hst := (hB.finite_coboundaryCells ⟨s, ω₁ s⟩).mem_toFinset.mp ht
      exact (finite_largeCells hg 2).mem_toFinset.mpr fun hgood_t ↦
        hbad_s fun u hu v hv ↦ hgood_t u (hst hu) v (hst hv)
    rw [Finset.sum_subset hsub]
    · rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ (mul_smul _ _ _).symm
    · intro t _ hnot
      have hnot_sub : ¬ s.1.1 ⊆ t.1.1 := fun hst ↦
        hnot ((hB.finite_coboundaryCells ⟨s, ω₁ s⟩).mem_toFinset.mpr hst)
      rw [orientedBoundarySimplex_eq_zero_of_not_subset ⟨t, ω₂ t⟩ ⟨s, ω₁ s⟩ hnot_sub, zero_smul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [← Finset.sum_smul]
  suffices hcocycle : (∑ s ∈ S₁,
      (edgeCocycle g ⟨s, ω₁ s⟩) * ((orientedBoundarySimplex ⟨t, ω₂ t⟩) ⟨s, ω₁ s⟩)) = 0 by
    rw [hcocycle, zero_smul]
  have helem : ∀ α : B.OrientedSimplex 1,
      (∑ s ∈ S₁, (edgeCocycle g ⟨s, ω₁ s⟩) * ((elementaryChain α) ⟨s, ω₁ s⟩)) =
        edgeCocycle g α := by
    intro α
    by_cases hmem : α.face ∈ S₁
    · rw [Finset.sum_eq_single α.face]
      · rcases SimplexOrientation.eq_or_eq_opposite (Nat.le_refl 1) (ω₁ α.face) α.orient
          with heq | heq
        · have h1 : (⟨α.face, ω₁ α.face⟩ : B.OrientedSimplex 1) = α :=
            congrArg (OrientedSimplex.mk α.face) heq
          rw [h1, elementaryChain_apply_self, mul_one]
        · have h1 : (⟨α.face, ω₁ α.face⟩ : B.OrientedSimplex 1) =
              α.opposite (Nat.le_refl 1) := congrArg (OrientedSimplex.mk α.face) heq
          rw [h1, elementaryChain_apply_opposite (Nat.le_refl 1),
            (edgeCocycle g).map_opposite_eq_neg (Nat.le_refl 1)]
          ring
      · intro s _ hsne
        rw [elementaryChain_apply_of_ne_face hsne, mul_zero]
      · intro habs; exact False.elim (habs hmem)
    · have hsmall : ∀ u ∈ α.face.1.1, ∀ v ∈ α.face.1.1, dist (g u) (g v) < 1 := by
        by_contra hbad
        exact hmem ((finite_largeCells hg 1).mem_toFinset.mpr hbad)
      rw [edgeCocycle_eq_zero_of_dist_lt_one α hsmall]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsne : s ≠ α.face := fun heq ↦ hmem (heq ▸ hs)
      rw [elementaryChain_apply_of_ne_face hsne, mul_zero]
  obtain ⟨o, ho⟩ := (⟨t, ω₂ t⟩ : B.OrientedSimplex 2).exists_ofOrdering
  have hbd : ∀ s : B.RealizationCell 1,
      (orientedBoundarySimplex ⟨t, ω₂ t⟩) ⟨s, ω₁ s⟩ =
        (elementaryChain (OrientedSimplex.faceDelete B t o 0)) ⟨s, ω₁ s⟩ -
        (elementaryChain (OrientedSimplex.faceDelete B t o 1)) ⟨s, ω₁ s⟩ +
        (elementaryChain (OrientedSimplex.faceDelete B t o 2)) ⟨s, ω₁ s⟩ := by
    intro s
    rw [← ho, orientedBoundarySimplex_ofOrdering, orientedBoundaryOrdering_def,
      Fin.sum_univ_three]
    change ((-1 : ℤ) ^ 0 * _) + ((-1 : ℤ) ^ 1 * _) + ((-1 : ℤ) ^ 2 * _) = _
    ring
  have hexp : (∑ s ∈ S₁,
        (edgeCocycle g ⟨s, ω₁ s⟩) * ((orientedBoundarySimplex ⟨t, ω₂ t⟩) ⟨s, ω₁ s⟩)) =
      (∑ s ∈ S₁, (edgeCocycle g ⟨s, ω₁ s⟩) *
        ((elementaryChain (OrientedSimplex.faceDelete B t o 0)) ⟨s, ω₁ s⟩)) -
      (∑ s ∈ S₁, (edgeCocycle g ⟨s, ω₁ s⟩) *
        ((elementaryChain (OrientedSimplex.faceDelete B t o 1)) ⟨s, ω₁ s⟩)) +
      (∑ s ∈ S₁, (edgeCocycle g ⟨s, ω₁ s⟩) *
        ((elementaryChain (OrientedSimplex.faceDelete B t o 2)) ⟨s, ω₁ s⟩)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hbd s]; ring
  rw [hexp, helem, helem, helem]
  have hf_del : ∀ i : Fin 3,
      edgeCocycle g (OrientedSimplex.faceDelete B t o i) =
        posInd (g (o (i.succAbove 1)).1) - posInd (g (o (i.succAbove 0)).1) := fun i ↦ by
    rw [OrientedSimplex.faceDelete_def, edgeCocycle, mkChainOne_ofMap]
    rfl
  rw [hf_del 0, hf_del 1, hf_del 2]
  change (posInd (g (o 2).1) - posInd (g (o 1).1)) -
    (posInd (g (o 2).1) - posInd (g (o 0).1)) +
    (posInd (g (o 1).1) - posInd (g (o 0).1)) = 0
  ring

private def intLineEdgeEmb (m : ℤ) : Fin 2 ↪ ULift.{u} ℤ :=
  pairEmb (ULift.up m) (ULift.up (m + 1)) (fun h ↦ by have := ULift.up.inj h; omega)

/-- Bi-infinite simplicial line complex on `ULift.{u} ℤ` with vertices `{k}` and edges
`{k, k + 1}`. -/
private def intLineComplex : AbstractSimplicialComplex (ULift.{u} ℤ) where
  faces :=
    {s | ∃ k : ℤ, s = {ULift.up k}} ∪
    {s | ∃ k : ℤ, s = Finset.univ.map (intLineEdgeEmb k)}
  isRelLowerSet_faces := by
    rintro s (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · refine ⟨Finset.singleton_nonempty _, fun t hts htne ↦ ?_⟩
      obtain ⟨x, hx⟩ := htne
      exact Or.inl ⟨k, Finset.Subset.antisymm hts
        (Finset.singleton_subset_iff.mpr ((Finset.mem_singleton.mp (hts hx)) ▸ hx))⟩
    · refine ⟨Finset.univ_nonempty.map, fun t hts htne ↦ ?_⟩
      rcases pairEmb_subset_cases _ hts htne with h | h | h
      · exact Or.inl ⟨k, h⟩
      · exact Or.inl ⟨k + 1, h⟩
      · exact Or.inr ⟨k, h⟩
  singleton_mem := fun ⟨k⟩ ↦ Or.inl ⟨k, rfl⟩

private theorem isLocallyFinite_intLineComplex : intLineComplex.{u}.IsLocallyFinite := by
  rintro ⟨k⟩
  have hfin : ({{ULift.up k}, Finset.univ.map (intLineEdgeEmb k),
      Finset.univ.map (intLineEdgeEmb (k - 1))} : Set (Finset (ULift.{u} ℤ))).Finite := by simp
  refine hfin.subset ?_
  rintro s ⟨(⟨m, rfl⟩ | ⟨m, rfl⟩), hmem⟩
  · cases ULift.up.inj (Finset.mem_singleton.mp hmem)
    left; rfl
  · rcases (mem_map_pairEmb_iff _ _ _ _).mp hmem with h | h
    · cases ULift.up.inj h; right; left; rfl
    · have hmk : m = k - 1 := by have := ULift.up.inj h; omega
      subst hmk; right; right; rfl

private def intStepMap (x : ULift.{u} ℤ) : SphereZero :=
  if 0 ≤ x.down then sphereZeroPos else sphereZeroNeg

private theorem intStepMap_eq_of_ne_neg_one {m : ℤ} (hm : m ≠ -1)
    {u v : ULift.{u} ℤ} (hu : u ∈ Finset.univ.map (intLineEdgeEmb m))
    (hv : v ∈ Finset.univ.map (intLineEdgeEmb m)) :
    intStepMap u = intStepMap v := by
  have hm_same : intStepMap (ULift.up m) = intStepMap (ULift.up (m + 1)) := by
    dsimp only [intStepMap]
    by_cases h0 : 0 ≤ m
    · rw [ite_eq_left h0, ite_eq_left (by omega : 0 ≤ m + 1)]
    · rw [ite_eq_right h0, ite_eq_right (by omega : ¬ (0 ≤ m + 1))]
  rcases (mem_map_pairEmb_iff _ _ _ u).mp hu with rfl | rfl <;>
    rcases (mem_map_pairEmb_iff _ _ _ v).mp hv with rfl | rfl
  · rfl
  · exact hm_same
  · exact hm_same.symm
  · rfl

private theorem isRegularVertexMap_intStepMap :
    intLineComplex.{u}.IsRegularVertexMap intStepMap := by
  intro ε hε
  refine (Set.finite_singleton (Finset.univ.map (intLineEdgeEmb (-1)))).subset ?_
  rintro s ⟨(⟨m, rfl⟩ | ⟨m, rfl⟩), hbad⟩
  · refine False.elim (hbad fun u hu v hv ↦ ?_)
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv, dist_self]
    exact hε
  · by_cases hm : m = -1
    · subst hm; rfl
    · refine False.elim (hbad fun u hu v hv ↦ ?_)
      rw [intStepMap_eq_of_ne_neg_one hm hu hv, dist_self]
      exact hε

/-- On the two-point unit `0`-sphere `S⁰ = Metric.sphere (0 : ℝ) 1`, the degree-`0` reduced
Steenrod homology module `ReducedSteenrodHomology (Metric.sphere (0 : ℝ) 1) R 0` is nontrivial
whenever `R` is nontrivial. -/
theorem nontrivial_reducedSteenrodHomology_sphere_zero (R : Type v) [Ring R] [Nontrivial R] :
    Nontrivial (ReducedSteenrodHomology.{u, v, 0} (Metric.sphere (0 : ℝ) 1) R 0) := by
  classical
  let Φ : RegularCycleHomology.{u, v, 0} SphereZero R 1 →ₗ[R] R :=
    Submodule.liftQ (regularCycleRelations SphereZero R 1)
      (Finsupp.linearCombination R fun C : RegularCycle.{u, v, 0} SphereZero R 1 ↦
        chainFlux C.regular C.chain)
      (by
        rw [regularCycleRelations, Submodule.span_le]
        rintro _ (((⟨C₁, C₂, h, rfl⟩ | rfl) | ⟨r, C, rfl⟩) | ⟨C₁, C₂, rfl⟩)
        · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single,
            Finsupp.linearCombination_single, one_smul, one_smul]
          obtain ⟨W, B, hB, g, hg, ι₁, hι₁, hMap₁, ι₂, hι₂, hMap₂, w, hg₁, hg₂, hdw⟩ := h
          have h1 := chainFlux_pushforward C₁.regular hg hι₁ hMap₁ hg₁ C₁.chain
          have h2 := chainFlux_pushforward C₂.regular hg hι₂ hMap₂ hg₂ C₂.chain
          rw [← h1, ← h2, ← chainFlux_sub hg, ← hdw]
          exact chainFlux_boundary_eq_zero hB hg w
        · rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single, one_smul]
          exact chainFlux_zero _
        · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul,
            Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
            smul_eq_mul]
          change chainFlux C.regular (r • C.chain) - r * chainFlux C.regular C.chain = 0
          rw [chainFlux_smul, sub_self]
        · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add,
            Finsupp.linearCombination_single, Finsupp.linearCombination_single,
            Finsupp.linearCombination_single, one_smul, one_smul, one_smul]
          have h1 := chainFlux_pushforward C₁.regular
            (isRegularVertexMap_disjointUnionComplex C₁.regular C₂.regular)
            Sum.inl_injective (fun s hs ↦ Or.inl ⟨s, hs, rfl⟩) (fun _ ↦ rfl) C₁.chain
          have h2 := chainFlux_pushforward C₂.regular
            (isRegularVertexMap_disjointUnionComplex C₁.regular C₂.regular)
            Sum.inr_injective (fun s hs ↦ Or.inr ⟨s, hs, rfl⟩) (fun _ ↦ rfl) C₂.chain
          exact sub_eq_zero.mpr ((chainFlux_add _ _ _).trans (congrArg₂ (· + ·) h1 h2)))
  let lineChain : intLineComplex.{u}.LocallyFiniteChain R 1 :=
    mkChainOne intLineComplex.{u}
      (fun a b ↦
        (if b.down = a.down + 1 then (1 : R) else 0) -
        (if a.down = b.down + 1 then (1 : R) else 0))
      (fun a b ↦ by abel)
  have hlineCycle : locallyFiniteBoundary isLocallyFinite_intLineComplex R 0 lineChain = 0 := by
    ext τ
    obtain ⟨⟨k⟩, hτface, _⟩ := orientedSimplexZero_eq_singletonSimplex τ
    let ω₁ := Classical.choice (intLineComplex.{u}.nonempty_orientationChoice 1)
    rw [locallyFiniteBoundary_apply isLocallyFinite_intLineComplex R ω₁ lineChain τ,
      LocallyFiniteChain.zero_apply]
    have heMem (m : ℤ) : Finset.univ.map (intLineEdgeEmb m) ∈ intLineComplex.{u}.faces :=
      Or.inr ⟨m, rfl⟩
    let eCell (m : ℤ) : intLineComplex.{u}.RealizationCell 1 :=
      (OrientedSimplex.ofMap intLineComplex.{u} (intLineEdgeEmb m) (heMem m)).face
    have heval : ∀ m : ℤ,
        ((orientedBoundarySimplex ⟨eCell m, ω₁ (eCell m)⟩) τ) •
          lineChain ⟨eCell m, ω₁ (eCell m)⟩ =
          (((if m + 1 = k then 1 else 0) - (if m = k then 1 else 0) : ℤ) • (1 : R)) := by
      intro m
      rw [cellBoundaryTerm_eq_of_face ω₁ lineChain τ
          (OrientedSimplex.ofMap intLineComplex.{u} (intLineEdgeEmb m) (heMem m)),
        mkChainOne_ofMap,
        orientedBoundarySimplex_one_ofMap intLineComplex.{u} (intLineEdgeEmb m) (heMem m) τ
          (ULift.up k) hτface]
      have hl :
          (if (intLineEdgeEmb m 1).down = (intLineEdgeEmb m 0).down + 1 then (1 : R) else 0) -
          (if (intLineEdgeEmb m 0).down = (intLineEdgeEmb m 1).down + 1 then 1 else 0) = 1 := by
        change (if m + 1 = m + 1 then (1 : R) else 0) - (if m = m + 1 + 1 then 1 else 0) = 1
        rw [ite_eq_left rfl, ite_eq_right (by omega : ¬ (m = m + 1 + 1)), sub_zero]
      rw [hl]; congr 1
      simp only [intLineEdgeEmb, pairEmb_one, pairEmb_zero, ULift.up.injEq]
    have hmemPrev : eCell (k - 1) ∈
        (isLocallyFinite_intLineComplex.finite_coboundaryCells τ).toFinset := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hτface, Finset.singleton_subset_iff]
      refine (mem_map_pairEmb_iff _ _ _ _).mpr (Or.inr ?_)
      exact congrArg ULift.up (by omega : k = k - 1 + 1)
    have hmemNext : eCell k ∈
        (isLocallyFinite_intLineComplex.finite_coboundaryCells τ).toFinset := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hτface, Finset.singleton_subset_iff]
      exact (mem_map_pairEmb_iff _ _ _ _).mpr (Or.inl rfl)
    have hnePN : eCell (k - 1) ≠ eCell k := by
      intro heq
      have hv0 : ULift.up (k - 1) ∈ (eCell k).1.1 := by
        rw [← heq]; exact (mem_map_pairEmb_iff _ _ _ _).mpr (Or.inl rfl)
      rcases (mem_map_pairEmb_iff _ _ _ _).mp hv0 with h | h <;>
        { have := ULift.up.inj h; omega }
    have hsubPair : {eCell (k - 1), eCell k} ⊆
        (isLocallyFinite_intLineComplex.finite_coboundaryCells τ).toFinset := by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact hmemPrev
      · rw [Finset.mem_singleton.mp hs']; exact hmemNext
    rw [← Finset.sum_subset hsubPair]
    · rw [Finset.sum_pair hnePN, heval (k - 1), heval k]
      have hk1 : k - 1 + 1 = k := by omega
      have hk2 : k - 1 ≠ k := by omega
      have hk3 : k + 1 ≠ k := by omega
      simp [hk1, hk2, hk3]
    · intro s hs hnot
      have hmem_s : ULift.up k ∈ s.1.1 :=
        Finset.singleton_subset_iff.mp
          (hτface ▸ (isLocallyFinite_intLineComplex.finite_coboundaryCells τ).mem_toFinset.mp hs)
      rcases s.1.2 with (⟨m, hm⟩ | ⟨m, hm⟩)
      · have hcard := s.2; rw [hm] at hcard; simp at hcard
      · rw [hm] at hmem_s
        rcases (mem_map_pairEmb_iff _ _ _ _).mp hmem_s with h | h
        · have hmk : m = k := (ULift.up.inj h).symm
          exact False.elim (hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
            (Subtype.ext (Subtype.ext (hm.trans (by subst hmk; rfl))))))))
        · have hmk : m = k - 1 := by have := ULift.up.inj h; omega
          exact False.elim (hnot (Finset.mem_insert.mpr (Or.inl
            (Subtype.ext (Subtype.ext (hm.trans (by subst hmk; rfl)))))))
  let genCycle : RegularCycle.{u, v, 0} SphereZero R 1 :=
    { V := ULift.{u} ℤ
      K := intLineComplex.{u}
      locallyFinite := isLocallyFinite_intLineComplex
      f := intStepMap
      regular := isRegularVertexMap_intStepMap
      chain := lineChain
      isCycle := hlineCycle }
  have hflux_one : Φ genCycle.homologyClass = 1 := by
    dsimp only [Φ, RegularCycle.homologyClass]
    rw [Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]
    dsimp only [genCycle, chainFlux]
    have hcutMem : Finset.univ.map (intLineEdgeEmb (-1)) ∈ intLineComplex.{u}.faces :=
      Or.inr ⟨-1, rfl⟩
    let σCut := OrientedSimplex.ofMap intLineComplex.{u} (intLineEdgeEmb (-1)) hcutMem
    have hmemCut : σCut.face ∈ (finite_largeCells isRegularVertexMap_intStepMap 1).toFinset := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      intro hgood
      have hd := hgood (ULift.up (-1)) ((mem_map_pairEmb_iff _ _ _ _).mpr (Or.inl rfl))
        (ULift.up 0) ((mem_map_pairEmb_iff _ _ _ _).mpr (Or.inr (by simp)))
      have hne : intStepMap (ULift.up (-1)) ≠ intStepMap (ULift.up 0) := by
        dsimp only [intStepMap, sphereZeroPos, sphereZeroNeg]
        intro heq; have hv := congrArg Subtype.val heq; norm_num at hv
      rw [dist_sphereZero_of_ne hne] at hd
      linarith
    rw [Finset.sum_eq_single σCut.face]
    · rw [cellFluxTerm_orient intStepMap lineChain σCut.face σCut.orient]
      have hσ : (⟨σCut.face, σCut.orient⟩ : intLineComplex.{u}.OrientedSimplex 1) = σCut := rfl
      rw [hσ, edgeCocycle, mkChainOne_ofMap]
      have hl : lineChain σCut = 1 := by
        dsimp only [lineChain, σCut]
        rw [mkChainOne_ofMap]
        change (if (-1 : ℤ) + 1 = (-1 : ℤ) + 1 then (1 : R) else 0) -
          (if (-1 : ℤ) = (-1 : ℤ) + 1 + 1 then (1 : R) else 0) = 1
        rw [ite_eq_left rfl, ite_eq_right (by omega : ¬ ((-1 : ℤ) = (-1 : ℤ) + 1 + 1)), sub_zero]
      rw [hl]
      have hp1 : posInd (intStepMap (intLineEdgeEmb (-1) 1)) = 1 := by
        change posInd (intStepMap (ULift.up ((-1 : ℤ) + 1))) = 1
        dsimp only [posInd, intStepMap]; simp
      have hp0 : posInd (intStepMap (intLineEdgeEmb (-1) 0)) = 0 := by
        change posInd (intStepMap (ULift.up (-1))) = 0
        dsimp only [posInd, intStepMap]
        rw [ite_eq_right (by omega : ¬ (0 ≤ (-1 : ℤ))), ite_eq_right]
        intro heq; have hv := congrArg Subtype.val heq
        dsimp only [sphereZeroNeg, sphereZeroPos] at hv; norm_num at hv
      rw [hp1, hp0]; simp
    · intro s hs hsne
      have hbad := (finite_largeCells isRegularVertexMap_intStepMap 1).mem_toFinset.mp hs
      rcases s.1.2 with (⟨m, hm⟩ | ⟨m, hm⟩)
      · have hcard := s.2; rw [hm] at hcard; simp at hcard
      · by_cases hm1 : m = -1
        · subst hm1; exact False.elim (hsne (Subtype.ext (Subtype.ext hm)))
        · refine False.elim (hbad fun u hu v hv ↦ ?_)
          rw [hm] at hu hv
          rw [intStepMap_eq_of_ne_neg_one hm1 hu hv, dist_self]
          exact zero_lt_one
    · intro habs; exact False.elim (habs hmemCut)
  refine ⟨⟨genCycle.homologyClass, 0, fun heq ↦ ?_⟩⟩
  have h10 : (1 : R) = 0 := by rw [← hflux_one, heq, map_zero]
  exact one_ne_zero h10

end SphereZeroWitness

end VanishingAndWitnesses

end Metric
