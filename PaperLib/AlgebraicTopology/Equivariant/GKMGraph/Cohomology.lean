/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicTopology.Equivariant.GKMGraph.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Graph Equivariant Cohomology, Walk Congruence, and Homogeneous Graded Decomposition

This module develops graph equivariant cohomology on generalized graphs (allowing legs /
semi-edges) for arbitrary dart labelings without imposing axial or pairwise linear independence
hypotheses, together with walk congruence, ring-change functoriality, homogeneous polynomial
component decomposition, and concrete equivariant cohomology examples:

1. **Edge congruence and graph equivariant cohomology (`PaperLib.SemiEdgeGraph.IsCongruentOn`,
   `PaperLib.SemiEdgeGraph.graphCohomology`)**: edge divisibility
   `α e ∣ f (G.inc e) - f (G.term e)` along non-semi-edge darts, `S`-subalgebra structure inside
   `V → A`, vertex evaluation `evalAlgHom`, injective localization `locAlgHom`, constant class
   embedding `constAlgHom`, invariance under associate / principal-ideal-equivalent edge weights,
   and restriction to leg subgraphs `PaperLib.SemiEdgeGraph.LegSubgraph.restrictGraphCohomology`.
2. **Walk congruence, constancy modulo edge ideals, and covariant functoriality**: congruence
   `f p - f q ∈ Ideal.span (α '' {e | H.IsEdge e}) ⊆ Ideal.span (α '' H.darts)` across connected
   leg subgraphs, non-membership propagation, constancy in `A ⧸ I` when non-semi-edge weights lie
   in `I` (yielding `G.graphCohomology S 0 ≃ₐ[S] A` on connected graphs), and post-composition
   functoriality `PaperLib.SemiEdgeGraph.graphCohomologyMapRingHom` /
   `PaperLib.SemiEdgeGraph.graphCohomologyMapAlgHom`.
3. **Linear weight forms and homogeneous component decomposition
   (`PaperLib.MvPolynomial.linearWeightForm`,
   `PaperLib.SemiEdgeGraph.IsCongruentOn.homogeneousComponent`,
   `PaperLib.SemiEdgeGraph.homogeneousGraphClass`)**: injective `R`-linear embedding of weight
   tuples `ι → R` into degree-`1` homogeneous polynomials, closure of `IsCongruentOn` under
   `MvPolynomial.homogeneousComponent d` when non-semi-edge weights are homogeneous of degree `1`,
   constant-term constancy on connected graphs, and finite homogeneous sum decomposition when `V`
   is finite.
4. **Concrete equivariant cohomology examples on `PaperLib.SemiEdgeGraph.twoValentLegWitness`**:
   explicit single-vertex Thom-type classes, constant residual class, pre-halfspace / leg-weight
   class, free module decomposition, residual-forgetting functoriality, and a non-congruent
   single-vertex leg counterexample.

## Main definitions

* `PaperLib.SemiEdgeGraph.IsCongruentOn`, `PaperLib.SemiEdgeGraph.graphCohomology`,
  `PaperLib.SemiEdgeGraph.evalAlgHom`, `PaperLib.SemiEdgeGraph.locAlgHom`,
  `PaperLib.SemiEdgeGraph.constAlgHom`,
  `PaperLib.SemiEdgeGraph.LegSubgraph.restrictGraphCohomology`
* `PaperLib.SemiEdgeGraph.Connected.graphCohomologyZeroAlgEquiv`,
  `PaperLib.SemiEdgeGraph.graphCohomologyMapRingHom`,
  `PaperLib.SemiEdgeGraph.graphCohomologyMapAlgHom`
* `PaperLib.MvPolynomial.linearWeightForm`, `PaperLib.SemiEdgeGraph.homogeneousGraphClass`
* `PaperLib.SemiEdgeGraph.twoValentPolyAxial`, `PaperLib.SemiEdgeGraph.twoValentThomFalse`,
  `PaperLib.SemiEdgeGraph.twoValentThomTrue`, `PaperLib.SemiEdgeGraph.twoValentResidualClass`,
  `PaperLib.SemiEdgeGraph.twoValentCotangentClassFalse`,
  `PaperLib.SemiEdgeGraph.twoValentHalfspaceClass`,
  `PaperLib.SemiEdgeGraph.twoValentForgetResidualHom`

## Main results

* `PaperLib.SemiEdgeGraph.LegSubgraph.sub_mem_ideal_span_edges_of_connected`,
  `PaperLib.SemiEdgeGraph.LegSubgraph.sub_mem_ideal_span_darts_of_connected`,
  `PaperLib.SemiEdgeGraph.LegSubgraph.notMem_ideal_span_darts_of_connected`,
  `PaperLib.SemiEdgeGraph.Connected.quotient_mk_eq_of_mem_ideal`
* `PaperLib.MvPolynomial.linearWeightForm_injective`,
  `PaperLib.MvPolynomial.isHomogeneous_linearWeightForm`,
  `PaperLib.MvPolynomial.range_linearWeightForm`,
  `PaperLib.SemiEdgeGraph.IsCongruentOn.homogeneousComponent`,
  `PaperLib.SemiEdgeGraph.exists_finset_sum_homogeneousGraphClass`,
  `PaperLib.SemiEdgeGraph.Connected.constantCoeff_eq_of_constantCoeff_eq_zero`
* `PaperLib.SemiEdgeGraph.not_isCongruentOn_twoValentSingleLegFalse`

## References

* Goresky, M., Kottwitz, R., & MacPherson, R. (1998). Equivariant cohomology, Koszul duality, and
  the localization theorem. *Inventiones mathematicae*, 131(1), 25–83.
  DOI: `10.1007/s002220050197`.
* Guillemin, V. W., & Sternberg, S. (1999). *Supersymmetry and Equivariant de Rham Theory*.
  Springer. DOI: `10.1007/978-3-662-03992-2`.
* Guillemin, V., & Zara, C. (2001). 1-skeleta, Betti numbers, and equivariant cohomology. *Duke
  Mathematical Journal*, 107(2), 283–349. DOI: `10.1215/s0012-7094-01-10724-2`.
* Kuroki, S., & Uma, V. (2024). GKM graph locally modeled by $T^n \times S^1$-action on
  $T^*\mathbb{C}^n$ and its graph equivariant cohomology. *Torus Actions in Topology and
  Combinatorics*. DOI: `10.1007/978-3-031-57204-3_11`.
-/

public section

namespace PaperLib

universe u v

namespace SemiEdgeGraph

/-! ### 1. Edge congruence and graph equivariant cohomology subalgebra -/

section EdgeCongruence

variable {V : Type u} {D : Type v}

/-- A vertex function `f : V → A` satisfies the GKM edge-congruence condition on a generalized
graph `G` with respect to a dart labeling `α : D → A` if `α e` divides `f (G.inc e) - f (G.term e)`
for every non-semi-edge dart `e` of `G` (without requiring linear independence or a connection). -/
@[expose] def IsCongruentOn (G : SemiEdgeGraph V D) {A : Type*} [CommRing A] (α : D → A)
    (f : V → A) : Prop :=
  ∀ ⦃e : D⦄, ¬ G.IsSemiEdge e → α e ∣ (f (G.inc e) - f (G.term e))

/-- Definitional unfolding of `PaperLib.SemiEdgeGraph.IsCongruentOn`. -/
theorem isCongruentOn_def (G : SemiEdgeGraph V D) {A : Type*} [CommRing A] (α : D → A)
    (f : V → A) :
    G.IsCongruentOn α f = ∀ ⦃e : D⦄, ¬ G.IsSemiEdge e → α e ∣ (f (G.inc e) - f (G.term e)) := rfl

/-- Characterization of `PaperLib.SemiEdgeGraph.IsCongruentOn`. -/
theorem isCongruentOn_iff {G : SemiEdgeGraph V D} {A : Type*} [CommRing A]
    {α : D → A} {f : V → A} :
    G.IsCongruentOn α f ↔ ∀ ⦃e : D⦄, ¬ G.IsSemiEdge e → α e ∣ (f (G.inc e) - f (G.term e)) :=
  Iff.rfl

section Closure

variable {G : SemiEdgeGraph V D} {A : Type*} [CommRing A] {α : D → A}

/-- Every constant function `Function.const V a` satisfies `IsCongruentOn`. -/
theorem IsCongruentOn.const (a : A) : G.IsCongruentOn α (Function.const V a) := fun _ _ ↦ by simp

/-- The zero function satisfies `IsCongruentOn`. -/
theorem IsCongruentOn.zero : G.IsCongruentOn α (0 : V → A) := fun _ _ ↦ by simp

/-- The constant-one function satisfies `IsCongruentOn`. -/
theorem IsCongruentOn.one : G.IsCongruentOn α (1 : V → A) := fun _ _ ↦ by simp

/-- `IsCongruentOn` is closed under pointwise addition. -/
theorem IsCongruentOn.add {f g : V → A} (hf : G.IsCongruentOn α f) (hg : G.IsCongruentOn α g) :
    G.IsCongruentOn α (f + g) := fun e he ↦ by
  have hsub : (f + g) (G.inc e) - (f + g) (G.term e) =
      (f (G.inc e) - f (G.term e)) + (g (G.inc e) - g (G.term e)) := by simp [add_sub_add_comm]
  exact hsub ▸ dvd_add (hf he) (hg he)

/-- `IsCongruentOn` is closed under pointwise negation. -/
theorem IsCongruentOn.neg {f : V → A} (hf : G.IsCongruentOn α f) :
    G.IsCongruentOn α (-f) := fun e he ↦ by
  have hsub : (-f) (G.inc e) - (-f) (G.term e) = -(f (G.inc e) - f (G.term e)) := by
    simp only [Pi.neg_apply]; ring
  exact hsub ▸ (hf he).neg_right

/-- `IsCongruentOn` is closed under pointwise subtraction. -/
theorem IsCongruentOn.sub {f g : V → A} (hf : G.IsCongruentOn α f) (hg : G.IsCongruentOn α g) :
    G.IsCongruentOn α (f - g) := by simpa [sub_eq_add_neg] using hf.add hg.neg

/-- `IsCongruentOn` is closed under pointwise multiplication. -/
theorem IsCongruentOn.mul {f g : V → A} (hf : G.IsCongruentOn α f) (hg : G.IsCongruentOn α g) :
    G.IsCongruentOn α (f * g) := fun e he ↦ by
  have hsub : (f * g) (G.inc e) - (f * g) (G.term e) =
      (f (G.inc e) - f (G.term e)) * g (G.inc e) +
        f (G.term e) * (g (G.inc e) - g (G.term e)) := by simp only [Pi.mul_apply]; ring
  exact hsub ▸ dvd_add ((hf he).mul_right _) ((hg he).mul_left _)

/-- `IsCongruentOn` is closed under scalar multiplication by any `S`-algebra scalar. -/
theorem IsCongruentOn.smul {S : Type*} [CommRing S] [Algebra S A] (s : S) {f : V → A}
    (hf : G.IsCongruentOn α f) : G.IsCongruentOn α (s • f) := fun e he ↦ by
  have hsub : (s • f) (G.inc e) - (s • f) (G.term e) =
      algebraMap S A s * (f (G.inc e) - f (G.term e)) := by simp [Algebra.smul_def, mul_sub]
  exact hsub ▸ (hf he).mul_left _

/-- Along opposite darts `e` and `G.mate e` whose weights generate the same principal ideal, edge
congruence along `G.mate e` is equivalent to edge congruence along `e`. -/
theorem dvd_sub_mate_iff_of_span_eq {e : D} (hspan : Ideal.span {α (G.mate e)} = Ideal.span {α e})
    (f : V → A) :
    α (G.mate e) ∣ (f (G.inc (G.mate e)) - f (G.term (G.mate e))) ↔
      α e ∣ (f (G.inc e) - f (G.term e)) := by
  rw [G.term_mate, ← Ideal.mem_span_singleton, hspan, Ideal.mem_span_singleton, ← neg_sub, dvd_neg]
  rfl

/-- `IsCongruentOn` depends only on the principal ideals `Ideal.span {α e}` at non-semi-edges. -/
theorem isCongruentOn_congr_span {α₁ α₂ : D → A}
    (hspan : ∀ ⦃e : D⦄, ¬ G.IsSemiEdge e → Ideal.span {α₁ e} = Ideal.span {α₂ e}) {f : V → A} :
    G.IsCongruentOn α₁ f ↔ G.IsCongruentOn α₂ f :=
  forall_congr' fun _ ↦ imp_congr_right fun he ↦ by
    rw [← Ideal.mem_span_singleton, hspan he, Ideal.mem_span_singleton]

/-- `IsCongruentOn` is invariant when non-semi-edge weights are replaced by associate elements. -/
theorem isCongruentOn_congr_associated {α₁ α₂ : D → A}
    (hassoc : ∀ ⦃e : D⦄, ¬ G.IsSemiEdge e → Associated (α₁ e) (α₂ e)) {f : V → A} :
    G.IsCongruentOn α₁ f ↔ G.IsCongruentOn α₂ f :=
  forall_congr' fun _ ↦ imp_congr_right fun he ↦ (hassoc he).dvd_iff_dvd_left

/-- Restricting an edge-congruent function `f : V → A` to a leg subgraph `H : G.LegSubgraph` yields
an edge-congruent function on `H.toSemiEdgeGraph`. -/
theorem LegSubgraph.isCongruentOn_restrict (H : G.LegSubgraph) {f : V → A}
    (hf : G.IsCongruentOn α f) :
    H.toSemiEdgeGraph.IsCongruentOn (α ∘ Subtype.val) (f ∘ Subtype.val) := fun e he ↦ by
  have heE : H.IsEdge e.1 := H.not_isSemiEdge_toSemiEdgeGraph_iff.mp he
  have hterm : (H.toSemiEdgeGraph.term e : V) = G.term e.1 := by
    rw [SemiEdgeGraph.term_def, H.toSemiEdgeGraph_inc_coe,
      H.toSemiEdgeGraph_mate_coe_of_mem e heE.2.2, SemiEdgeGraph.term_def]
  change α e.1 ∣ f (H.toSemiEdgeGraph.inc e : V) - f (H.toSemiEdgeGraph.term e : V)
  rw [H.toSemiEdgeGraph_inc_coe, hterm]; exact hf heE.2.1

end Closure

section GraphCohomology

variable (G : SemiEdgeGraph V D) (S : Type*) [CommRing S] {A : Type*} [CommRing A] [Algebra S A]
  (α : D → A)

/-- The graph equivariant cohomology `S`-subalgebra $H^*(G, \alpha; A) \subseteq A^V$ of a
generalized graph `G` with dart labeling `α : D → A`, consisting of all vertex functions `f : V → A`
satisfying `G.IsCongruentOn α f`. -/
@[expose] def graphCohomology : Subalgebra S (V → A) where
  carrier := {f | G.IsCongruentOn α f}
  mul_mem' hf hg := hf.mul hg
  one_mem' := IsCongruentOn.one
  add_mem' hf hg := hf.add hg
  zero_mem' := IsCongruentOn.zero
  algebraMap_mem' r := IsCongruentOn.const (algebraMap S A r)

variable {G S α}

@[simp, grind =] theorem mem_graphCohomology_iff {f : V → A} :
    f ∈ G.graphCohomology S α ↔ G.IsCongruentOn α f := Iff.rfl

@[ext] theorem graphCohomology_ext {f g : G.graphCohomology S α} (h : ∀ v : V, f.1 v = g.1 v) :
    f = g := Subtype.ext (funext h)

/-- Pointwise vertex evaluation `ev_v : H^*(G, α; A) →ₐ[S] A` at `v : V`. -/
@[expose] def evalAlgHom (v : V) : G.graphCohomology S α →ₐ[S] A :=
  (Pi.evalAlgHom S (fun _ : V ↦ A) v).comp (G.graphCohomology S α).val

theorem evalAlgHom_def (v : V) :
    (evalAlgHom v : G.graphCohomology S α →ₐ[S] A) =
      (Pi.evalAlgHom S (fun _ : V ↦ A) v).comp (G.graphCohomology S α).val := rfl

@[simp, grind =] theorem evalAlgHom_apply (v : V) (f : G.graphCohomology S α) :
    evalAlgHom v f = f.1 v := rfl

/-- The localization `S`-algebra homomorphism `ι_{G, α} : H^*(G, α; A) →ₐ[S] (V → A)` embedding
graph equivariant cohomology into the product algebra of vertex tuples. -/
@[expose] def locAlgHom : G.graphCohomology S α →ₐ[S] (V → A) := (G.graphCohomology S α).val

theorem locAlgHom_def :
    (locAlgHom : G.graphCohomology S α →ₐ[S] (V → A)) = (G.graphCohomology S α).val := rfl

@[simp, grind =] theorem locAlgHom_apply (f : G.graphCohomology S α) : locAlgHom f = f.1 := rfl

/-- The localization homomorphism `locAlgHom : H^*(G, α; A) →ₐ[S] (V → A)` is injective. -/
theorem locAlgHom_injective :
    Function.Injective (locAlgHom : G.graphCohomology S α →ₐ[S] (V → A)) := Subtype.val_injective

/-- Embedding of constant vertex functions `a ↦ (fun _ ↦ a)` as an `S`-algebra homomorphism
`A →ₐ[S] H^*(G, α; A)`. -/
@[expose] def constAlgHom : A →ₐ[S] G.graphCohomology S α where
  toFun a := ⟨Function.const V a, IsCongruentOn.const a⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem constAlgHom_def (a : A) :
    (constAlgHom a : G.graphCohomology S α).1 = Function.const V a := rfl

@[simp, grind =] theorem constAlgHom_apply_coe (a : A) (v : V) :
    ((constAlgHom a : G.graphCohomology S α) : V → A) v = a := rfl

@[simp] theorem evalAlgHom_comp_constAlgHom (v : V) :
    (evalAlgHom v : G.graphCohomology S α →ₐ[S] A).comp constAlgHom = AlgHom.id S A := by ext; rfl

theorem evalAlgHom_constAlgHom (v : V) (a : A) :
    evalAlgHom v (constAlgHom a : G.graphCohomology S α) = a := rfl

/-- `G.graphCohomology S α` depends only on the principal ideals `Ideal.span {α e}` generated by
non-semi-edge weights. -/
theorem graphCohomology_congr_span {α₁ α₂ : D → A}
    (hspan : ∀ ⦃e : D⦄, ¬ G.IsSemiEdge e → Ideal.span {α₁ e} = Ideal.span {α₂ e}) :
    G.graphCohomology S α₁ = G.graphCohomology S α₂ := by
  ext f; exact isCongruentOn_congr_span hspan

/-- `G.graphCohomology S α` is invariant when non-semi-edge weights are replaced by associate
elements. -/
theorem graphCohomology_congr_associated {α₁ α₂ : D → A}
    (hassoc : ∀ ⦃e : D⦄, ¬ G.IsSemiEdge e → Associated (α₁ e) (α₂ e)) :
    G.graphCohomology S α₁ = G.graphCohomology S α₂ := by
  ext f; exact isCongruentOn_congr_associated hassoc

/-- Restriction of graph equivariant cohomology classes to a leg subgraph `H : G.LegSubgraph`,
yielding an `S`-algebra homomorphism `H^*(G, α; A) →ₐ[S] H^*(H, α|_{H}; A)`. -/
@[expose] noncomputable def LegSubgraph.restrictGraphCohomology (H : G.LegSubgraph) :
    G.graphCohomology S α →ₐ[S] H.toSemiEdgeGraph.graphCohomology S (α ∘ Subtype.val) where
  toFun f := ⟨f.1 ∘ Subtype.val, H.isCongruentOn_restrict f.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp, grind =] theorem LegSubgraph.restrictGraphCohomology_apply_coe (H : G.LegSubgraph)
    (f : G.graphCohomology S α) (v : H.verts) :
    ((H.restrictGraphCohomology f :
        H.toSemiEdgeGraph.graphCohomology S (α ∘ Subtype.val)) : H.verts → A) v = f.1 v.1 := rfl

theorem LegSubgraph.evalAlgHom_restrictGraphCohomology (H : G.LegSubgraph)
    (f : G.graphCohomology S α) (v : H.verts) :
    evalAlgHom v (H.restrictGraphCohomology f) = evalAlgHom v.1 f := rfl

end GraphCohomology

end EdgeCongruence

/-! ### 2. Walk congruence, constancy modulo edge ideals, and functoriality -/

section WalkAndFunctoriality

variable {V : Type u} {D : Type v}

section WalkCongruence

variable {G : SemiEdgeGraph V D} {A : Type*} [CommRing A] {α : D → A} {f : V → A}

/-- Walk congruence on a connected leg subgraph `H`: for any edge-congruent `f : V → A` on `G` and
any vertices `p, q ∈ H.verts`, `f p - f q ∈ Ideal.span (α '' {e : D | H.IsEdge e})`. -/
theorem LegSubgraph.sub_mem_ideal_span_edges_of_connected {H : G.LegSubgraph} (hH : H.Connected)
    (hf : G.IsCongruentOn α f) {p q : V} (hp : p ∈ H.verts) (hq : q ∈ H.verts) :
    f p - f q ∈ Ideal.span (α '' {e : D | H.IsEdge e}) := by
  refine hH.induction_on_edges (P := fun v ↦ f p - f v ∈ Ideal.span (α '' {e : D | H.IsEdge e}))
    hp (by simp) (fun e he hinc ↦ ?_) hq
  obtain ⟨g, hg⟩ := hf he.2.1
  have hstep : f (G.inc e) - f (G.term e) ∈ Ideal.span (α '' {d : D | H.IsEdge d}) :=
    hg ▸ Ideal.mul_mem_right g _ (Ideal.subset_span ⟨e, he, rfl⟩)
  have htel : f p - f (G.term e) = (f p - f (G.inc e)) + (f (G.inc e) - f (G.term e)) := by ring
  exact htel ▸ Ideal.add_mem _ hinc hstep

/-- Walk congruence modulo all dart weights of a connected leg subgraph `H`: for any edge-congruent
`f : V → A` on `G` and `p, q ∈ H.verts`, `f p - f q ∈ Ideal.span (α '' H.darts)`. -/
theorem LegSubgraph.sub_mem_ideal_span_darts_of_connected {H : G.LegSubgraph} (hH : H.Connected)
    (hf : G.IsCongruentOn α f) {p q : V} (hp : p ∈ H.verts) (hq : q ∈ H.verts) :
    f p - f q ∈ Ideal.span (α '' H.darts) :=
  have hsub : {e : D | H.IsEdge e} ⊆ H.darts := fun _ he ↦ he.1
  Ideal.span_mono (Set.image_mono hsub) (H.sub_mem_ideal_span_edges_of_connected hH hf hp hq)

/-- Non-membership propagation on a connected leg subgraph `H`: if `f` is edge-congruent on `G` and
`f p ∉ Ideal.span (α '' H.darts)` at `p ∈ H.verts`, then `f q ∉ Ideal.span (α '' H.darts)` at every
`q ∈ H.verts`. -/
theorem LegSubgraph.notMem_ideal_span_darts_of_connected {H : G.LegSubgraph} (hH : H.Connected)
    (hf : G.IsCongruentOn α f) {p q : V} (hp : p ∈ H.verts) (hq : q ∈ H.verts)
    (hfp : f p ∉ Ideal.span (α '' H.darts)) :
    f q ∉ Ideal.span (α '' H.darts) := fun hfq ↦ hfp <| by
  have hsum : f p = (f p - f q) + f q := by ring
  exact hsum ▸ Ideal.add_mem _ (H.sub_mem_ideal_span_darts_of_connected hH hf hp hq) hfq

/-- On a connected generalized graph `G`, if an ideal `I : Ideal A` contains `α e` for every
non-semi-edge dart `e`, then `f p - f q ∈ I` for every edge-congruent `f` and all `p, q : V`. -/
theorem Connected.sub_mem_ideal_of_mem_ideal (hG : G.Connected) {I : Ideal A}
    (hI : ∀ ⦃e : D⦄, ¬ G.IsSemiEdge e → α e ∈ I) (hf : G.IsCongruentOn α f) (p q : V) :
    f p - f q ∈ I :=
  Ideal.span_le.mpr (by rintro _ ⟨e, he, rfl⟩; exact hI he.2.1) <|
    LegSubgraph.sub_mem_ideal_span_edges_of_connected (LegSubgraph.connected_top_iff.mpr hG) hf
      (Set.mem_univ p) (Set.mem_univ q)

/-- On a connected generalized graph `G`, if an ideal `I : Ideal A` contains `α e` for every
non-semi-edge dart `e`, then every edge-congruent `f : V → A` has constant residue in `A ⧸ I`. -/
theorem Connected.quotient_mk_eq_of_mem_ideal (hG : G.Connected) {I : Ideal A}
    (hI : ∀ ⦃e : D⦄, ¬ G.IsSemiEdge e → α e ∈ I) (hf : G.IsCongruentOn α f) (p q : V) :
    Ideal.Quotient.mk I (f p) = Ideal.Quotient.mk I (f q) :=
  Ideal.Quotient.eq.mpr (hG.sub_mem_ideal_of_mem_ideal hI hf p q)

/-- On a connected generalized graph `G`, if `α e = 0` on every non-semi-edge dart `e`, then every
edge-congruent function `f : V → A` is constant across all vertices. -/
theorem Connected.eq_of_isCongruentOn_of_eq_zero (hG : G.Connected)
    (hα : ∀ ⦃e : D⦄, ¬ G.IsSemiEdge e → α e = 0) (hf : G.IsCongruentOn α f) (p q : V) :
    f p = f q :=
  sub_eq_zero.mp <| Ideal.mem_bot.mp <|
    hG.sub_mem_ideal_of_mem_ideal (fun _ he ↦ by simp [hα he]) hf p q

/-- On a connected generalized graph `G`, graph equivariant cohomology with the zero dart labeling
`0 : D → A` is canonically isomorphic as an `S`-algebra to the coefficient algebra `A`. -/
@[expose] noncomputable def Connected.graphCohomologyZeroAlgEquiv (hG : G.Connected)
    (S : Type*) [CommRing S] [Algebra S A] :
    G.graphCohomology S (0 : D → A) ≃ₐ[S] A :=
  let v₀ : V := Classical.choice hG.nonempty
  AlgEquiv.ofAlgHom (evalAlgHom v₀) constAlgHom (AlgHom.ext fun _ ↦ rfl) <|
    AlgHom.ext fun f ↦ graphCohomology_ext fun v ↦
      hG.eq_of_isCongruentOn_of_eq_zero (fun _ _ ↦ rfl) f.2 v₀ v

/-- Evaluating `graphCohomologyZeroAlgEquiv` agrees with evaluating `f` at any vertex `v`. -/
theorem Connected.graphCohomologyZeroAlgEquiv_apply (hG : G.Connected)
    (S : Type*) [CommRing S] [Algebra S A] (f : G.graphCohomology S (0 : D → A)) (v : V) :
    hG.graphCohomologyZeroAlgEquiv S f = f.1 v :=
  hG.eq_of_isCongruentOn_of_eq_zero (fun _ _ ↦ rfl) f.2 _ v

@[simp] theorem Connected.graphCohomologyZeroAlgEquiv_symm_apply (hG : G.Connected)
    (S : Type*) [CommRing S] [Algebra S A] (a : A) :
    (hG.graphCohomologyZeroAlgEquiv S).symm a = constAlgHom a := rfl

end WalkCongruence

section Functoriality

variable {G : SemiEdgeGraph V D}

/-- Post-composition by any ring homomorphism `φ : A →+* B` maps `G.IsCongruentOn α f` to
`G.IsCongruentOn (φ ∘ α) (φ ∘ f)`. -/
theorem IsCongruentOn.comp_ringHom {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    {α : D → A} {f : V → A} (hf : G.IsCongruentOn α f) :
    G.IsCongruentOn (φ ∘ α) (φ ∘ f) := fun e he ↦ by
  obtain ⟨g, hg⟩ := hf he
  refine ⟨φ g, ?_⟩
  change φ (f (G.inc e)) - φ (f (G.term e)) = φ (α e) * φ g
  rw [← map_sub, hg, map_mul]

/-- Covariant functoriality of integral graph equivariant cohomology along a ring homomorphism
`φ : A →+* B`, sending `f ↦ φ ∘ f`. -/
@[expose] def graphCohomologyMapRingHom {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (α : D → A) : G.graphCohomology ℤ α →+* G.graphCohomology ℤ (φ ∘ α) where
  toFun f := ⟨φ ∘ f.1, f.2.comp_ringHom φ⟩
  map_one' := graphCohomology_ext fun _ ↦ map_one φ
  map_mul' f g := graphCohomology_ext fun v ↦ map_mul φ (f.1 v) (g.1 v)
  map_zero' := graphCohomology_ext fun _ ↦ map_zero φ
  map_add' f g := graphCohomology_ext fun v ↦ map_add φ (f.1 v) (g.1 v)

theorem graphCohomologyMapRingHom_def {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (α : D → A) (f : G.graphCohomology ℤ α) : (G.graphCohomologyMapRingHom φ α f).1 = φ ∘ f.1 := rfl

@[simp, grind =] theorem graphCohomologyMapRingHom_apply_coe {A B : Type*} [CommRing A]
    [CommRing B] (φ : A →+* B) (α : D → A) (f : G.graphCohomology ℤ α) (v : V) :
    ((G.graphCohomologyMapRingHom φ α f : G.graphCohomology ℤ (φ ∘ α)) : V → B) v = φ (f.1 v) :=
  rfl

theorem evalAlgHom_graphCohomologyMapRingHom {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (α : D → A) (f : G.graphCohomology ℤ α) (v : V) :
    evalAlgHom v (G.graphCohomologyMapRingHom φ α f) = φ (evalAlgHom v f) := rfl

@[simp] theorem graphCohomologyMapRingHom_id {A : Type*} [CommRing A] (α : D → A) :
    G.graphCohomologyMapRingHom (RingHom.id A) α = RingHom.id (G.graphCohomology ℤ α) := by
  ext; rfl

@[simp] theorem graphCohomologyMapRingHom_comp {A B C : Type*} [CommRing A] [CommRing B]
    [CommRing C] (ψ : B →+* C) (φ : A →+* B) (α : D → A) :
    G.graphCohomologyMapRingHom (ψ.comp φ) α =
      (G.graphCohomologyMapRingHom ψ (φ ∘ α)).comp (G.graphCohomologyMapRingHom φ α) := by ext; rfl

/-- Covariant functoriality of `S`-algebra graph equivariant cohomology along an `S`-algebra
homomorphism `φ : A →ₐ[S] B`, sending `f ↦ φ ∘ f`. -/
@[expose] def graphCohomologyMapAlgHom {S A B : Type*} [CommRing S] [CommRing A] [CommRing B]
    [Algebra S A] [Algebra S B] (φ : A →ₐ[S] B) (α : D → A) :
    G.graphCohomology S α →ₐ[S] G.graphCohomology S (φ ∘ α) where
  toFun f := ⟨φ ∘ f.1, f.2.comp_ringHom φ.toRingHom⟩
  map_one' := graphCohomology_ext fun _ ↦ map_one φ
  map_mul' f g := graphCohomology_ext fun v ↦ map_mul φ (f.1 v) (g.1 v)
  map_zero' := graphCohomology_ext fun _ ↦ map_zero φ
  map_add' f g := graphCohomology_ext fun v ↦ map_add φ (f.1 v) (g.1 v)
  commutes' r := graphCohomology_ext fun _ ↦ φ.commutes r

theorem graphCohomologyMapAlgHom_def {S A B : Type*} [CommRing S] [CommRing A] [CommRing B]
    [Algebra S A] [Algebra S B] (φ : A →ₐ[S] B) (α : D → A) (f : G.graphCohomology S α) :
    (G.graphCohomologyMapAlgHom φ α f).1 = φ ∘ f.1 := rfl

@[simp, grind =] theorem graphCohomologyMapAlgHom_apply_coe {S A B : Type*} [CommRing S]
    [CommRing A] [CommRing B] [Algebra S A] [Algebra S B] (φ : A →ₐ[S] B) (α : D → A)
    (f : G.graphCohomology S α) (v : V) :
    ((G.graphCohomologyMapAlgHom φ α f : G.graphCohomology S (φ ∘ α)) : V → B) v = φ (f.1 v) :=
  rfl

theorem evalAlgHom_graphCohomologyMapAlgHom {S A B : Type*} [CommRing S] [CommRing A]
    [CommRing B] [Algebra S A] [Algebra S B] (φ : A →ₐ[S] B) (α : D → A)
    (f : G.graphCohomology S α) (v : V) :
    evalAlgHom v (G.graphCohomologyMapAlgHom φ α f) = φ (evalAlgHom v f) := rfl

@[simp] theorem graphCohomologyMapAlgHom_id {S A : Type*} [CommRing S] [CommRing A] [Algebra S A]
    (α : D → A) :
    G.graphCohomologyMapAlgHom (AlgHom.id S A) α = AlgHom.id S (G.graphCohomology S α) := by
  ext; rfl

@[simp] theorem graphCohomologyMapAlgHom_comp {S A B C : Type*} [CommRing S] [CommRing A]
    [CommRing B] [CommRing C] [Algebra S A] [Algebra S B] [Algebra S C] (ψ : B →ₐ[S] C)
    (φ : A →ₐ[S] B) (α : D → A) :
    G.graphCohomologyMapAlgHom (ψ.comp φ) α =
      (G.graphCohomologyMapAlgHom ψ (φ ∘ α)).comp (G.graphCohomologyMapAlgHom φ α) := by ext; rfl

end Functoriality

end WalkAndFunctoriality

end SemiEdgeGraph

/-! ### 3. Linear weight polynomials and homogeneous graded decomposition -/

namespace MvPolynomial

open _root_.MvPolynomial

section LinearWeightForm

/-- Canonical `R`-linear embedding `(ι → R) →ₗ[R] MvPolynomial ι R` sending a finite weight tuple
`w : ι → R` to the homogeneous linear polynomial `∑ i : ι, C (w i) * X i`. -/
noncomputable def linearWeightForm (R : Type*) [CommSemiring R] {ι : Type*} [Fintype ι] :
    (ι → R) →ₗ[R] _root_.MvPolynomial ι R where
  toFun w := ∑ i : ι, C (w i) * X i
  map_add' _ _ := by simp [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def,
      algebraMap_eq, Finset.mul_sum, mul_assoc]

theorem linearWeightForm_apply {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι] (w : ι → R) :
    linearWeightForm R w = ∑ i : ι, C (w i) * X i := by rw [linearWeightForm]; rfl

@[simp] theorem coeff_single_one_linearWeightForm {R : Type*} [CommSemiring R] {ι : Type*}
    [Fintype ι] (w : ι → R) (j : ι) :
    (linearWeightForm R w).coeff (Finsupp.single j 1) = w j := by
  classical
  rw [linearWeightForm_apply, coeff_sum, Finset.sum_eq_single j]
  · simp [coeff_C_mul, coeff_X]
  · intro i _ hij
    have hne : Finsupp.single i (1 : ℕ) ≠ Finsupp.single j 1 := fun h ↦ by
      have hi := congrArg (fun f : ι →₀ ℕ ↦ f i) h
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij] at hi
      exact one_ne_zero hi
    simp [coeff_C_mul, coeff_X, hne]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- `PaperLib.MvPolynomial.linearWeightForm R` is injective for every commutative semiring `R` and
finite index type `ι`. -/
theorem linearWeightForm_injective (R : Type*) [CommSemiring R] {ι : Type*} [Fintype ι] :
    Function.Injective (linearWeightForm R (ι := ι)) := fun _ _ h ↦
  funext fun j ↦ by
    simpa only [coeff_single_one_linearWeightForm] using
      congrArg (fun p : _root_.MvPolynomial ι R ↦ p.coeff (Finsupp.single j 1)) h

/-- Every polynomial in the image of `linearWeightForm` is homogeneous of degree `1`. -/
theorem isHomogeneous_linearWeightForm {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι]
    (w : ι → R) : (linearWeightForm R w).IsHomogeneous 1 :=
  IsHomogeneous.sum Finset.univ _ 1 fun i _ ↦ isHomogeneous_C_mul_X (w i) i

@[simp] theorem linearWeightForm_single {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (i : ι) (c : R) :
    linearWeightForm R (Pi.single i c) = C c * X i := by
  rw [linearWeightForm_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

@[simp] theorem aeval_linearWeightForm {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] {ι : Type*} [Fintype ι] (x : ι → A) (w : ι → R) :
    aeval x (linearWeightForm R w) = ∑ i : ι, algebraMap R A (w i) * x i := by
  simp [linearWeightForm_apply]

/-- The range of `PaperLib.MvPolynomial.linearWeightForm R` is precisely
`MvPolynomial.homogeneousSubmodule ι R 1`. -/
theorem range_linearWeightForm (R : Type*) [CommSemiring R] {ι : Type*} [Fintype ι] :
    LinearMap.range (linearWeightForm R (ι := ι)) = homogeneousSubmodule ι R 1 := by
  refine le_antisymm (by rintro _ ⟨w, rfl⟩; exact isHomogeneous_linearWeightForm w) ?_
  rw [homogeneousSubmodule_one_eq_span_X, Submodule.span_le]
  rintro _ ⟨i, rfl⟩; classical exact ⟨Pi.single i 1, by simp⟩

end LinearWeightForm

end MvPolynomial

namespace SemiEdgeGraph

section GradedDecomposition

variable {V : Type u} {D : Type v}

private lemma homogeneousComponent_mul_of_isHomogeneous_one {R ι : Type*} [CommRing R]
    {a : _root_.MvPolynomial ι R} (ha : a.IsHomogeneous 1) (q : _root_.MvPolynomial ι R) :
    _root_.MvPolynomial.homogeneousComponent 0 (a * q) = 0 ∧
      ∀ k : ℕ, _root_.MvPolynomial.homogeneousComponent (k + 1) (a * q) =
        a * _root_.MvPolynomial.homogeneousComponent k q := by
  have hdecomp : a * q = ∑ m ∈ Finset.range (q.totalDegree + 1),
      a * _root_.MvPolynomial.homogeneousComponent m q := by
    rw [← Finset.mul_sum, _root_.MvPolynomial.sum_homogeneousComponent]
  have hterm : ∀ m : ℕ,
      (a * _root_.MvPolynomial.homogeneousComponent m q).IsHomogeneous (m + 1) :=
    fun m ↦ by
      simpa [add_comm] using ha.mul (_root_.MvPolynomial.homogeneousComponent_isHomogeneous m q)
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [hdecomp, map_sum]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [_root_.MvPolynomial.homogeneousComponent_of_mem (hterm m)]; simp
  · rw [hdecomp, map_sum]
    by_cases hk : k < q.totalDegree + 1
    · rw [Finset.sum_eq_single k]
      · rw [_root_.MvPolynomial.homogeneousComponent_of_mem (hterm k), ite_eq_left rfl]
      · intro m _ hmk
        rw [_root_.MvPolynomial.homogeneousComponent_of_mem (hterm m),
          ite_eq_right (fun h : k + 1 = m + 1 ↦ hmk (Nat.succ.inj h).symm)]
      · exact fun hkmem ↦ absurd (Finset.mem_range.mpr hk) hkmem
    · rw [_root_.MvPolynomial.homogeneousComponent_eq_zero k q (by omega), mul_zero]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmk : k + 1 ≠ m + 1 := by have := Finset.mem_range.mp hm; omega
      rw [_root_.MvPolynomial.homogeneousComponent_of_mem (hterm m), ite_eq_right hmk]

/-- Homogeneous component closure of `IsCongruentOn`: over any commutative ring `R`, if every
non-semi-edge weight `α e` is homogeneous of degree `1` in `MvPolynomial ι R`, then for every
edge-congruent `f : V → MvPolynomial ι R` and every `d : ℕ`, the degree-`d` homogeneous component
`fun v ↦ MvPolynomial.homogeneousComponent d (f v)` is also edge-congruent. -/
theorem IsCongruentOn.homogeneousComponent {G : SemiEdgeGraph V D} {R ι : Type*} [CommRing R]
    {α : D → _root_.MvPolynomial ι R}
    (hα : ∀ ⦃e : D⦄, ¬ G.IsSemiEdge e → (α e).IsHomogeneous 1)
    {f : V → _root_.MvPolynomial ι R} (hf : G.IsCongruentOn α f) (d : ℕ) :
    G.IsCongruentOn α (fun v ↦ _root_.MvPolynomial.homogeneousComponent d (f v)) :=
  fun e he ↦ by
    obtain ⟨q, hq⟩ := hf he
    rw [← map_sub, hq]
    have hmul := homogeneousComponent_mul_of_isHomogeneous_one (hα he) q
    cases d with
    | zero => rw [hmul.1]; exact dvd_zero (α e)
    | succ k => rw [hmul.2 k]; exact dvd_mul_right (α e) _

/-- Degree-`d` homogeneous component projection on `G.graphCohomology S α` over `MvPolynomial ι R`
when all non-semi-edge weights are homogeneous of degree `1`, bundled as an additive monoid
endomorphism. -/
@[expose] noncomputable def homogeneousGraphClass {G : SemiEdgeGraph V D} (S : Type*) [CommRing S]
    {R ι : Type*} [CommRing R] [Algebra S (_root_.MvPolynomial ι R)]
    {α : D → _root_.MvPolynomial ι R}
    (hα : ∀ ⦃e : D⦄, ¬ G.IsSemiEdge e → (α e).IsHomogeneous 1) (d : ℕ) :
    G.graphCohomology S α →+ G.graphCohomology S α where
  toFun f :=
    ⟨fun v ↦ _root_.MvPolynomial.homogeneousComponent d (f.1 v), f.2.homogeneousComponent hα d⟩
  map_zero' := graphCohomology_ext fun _ ↦ map_zero _
  map_add' f g := graphCohomology_ext fun v ↦ map_add _ (f.1 v) (g.1 v)

@[simp, grind =] theorem homogeneousGraphClass_apply_coe {G : SemiEdgeGraph V D} (S : Type*)
    [CommRing S] {R ι : Type*} [CommRing R] [Algebra S (_root_.MvPolynomial ι R)]
    {α : D → _root_.MvPolynomial ι R}
    (hα : ∀ ⦃e : D⦄, ¬ G.IsSemiEdge e → (α e).IsHomogeneous 1) (d : ℕ)
    (f : G.graphCohomology S α) (v : V) :
    ((homogeneousGraphClass S hα d f : G.graphCohomology S α) : V → _root_.MvPolynomial ι R) v =
      _root_.MvPolynomial.homogeneousComponent d (f.1 v) := rfl

theorem evalAlgHom_homogeneousGraphClass {G : SemiEdgeGraph V D} (S : Type*) [CommRing S]
    {R ι : Type*} [CommRing R] [Algebra S (_root_.MvPolynomial ι R)]
    {α : D → _root_.MvPolynomial ι R}
    (hα : ∀ ⦃e : D⦄, ¬ G.IsSemiEdge e → (α e).IsHomogeneous 1) (d : ℕ)
    (f : G.graphCohomology S α) (v : V) :
    evalAlgHom v (homogeneousGraphClass S hα d f) =
      _root_.MvPolynomial.homogeneousComponent d (evalAlgHom v f) := rfl

/-- At every vertex `v`, `homogeneousGraphClass S hα d f` evaluates to a degree-`d` homogeneous
polynomial. -/
theorem isHomogeneous_homogeneousGraphClass {G : SemiEdgeGraph V D} (S : Type*) [CommRing S]
    {R ι : Type*} [CommRing R] [Algebra S (_root_.MvPolynomial ι R)]
    {α : D → _root_.MvPolynomial ι R}
    (hα : ∀ ⦃e : D⦄, ¬ G.IsSemiEdge e → (α e).IsHomogeneous 1) (d : ℕ)
    (f : G.graphCohomology S α) (v : V) :
    ((homogeneousGraphClass S hα d f).1 v).IsHomogeneous d :=
  _root_.MvPolynomial.homogeneousComponent_isHomogeneous d (f.1 v)

/-- Finite homogeneous decomposition of graph equivariant cohomology: when `V` is finite and all
non-semi-edge weights are homogeneous of degree `1`, every class `f : G.graphCohomology S α` is a
finite sum `∑ d ∈ Finset.range (N + 1), homogeneousGraphClass S hα d f`. -/
theorem exists_finset_sum_homogeneousGraphClass {G : SemiEdgeGraph V D} [Finite V] (S : Type*)
    [CommRing S] {R ι : Type*} [CommRing R] [Algebra S (_root_.MvPolynomial ι R)]
    {α : D → _root_.MvPolynomial ι R}
    (hα : ∀ ⦃e : D⦄, ¬ G.IsSemiEdge e → (α e).IsHomogeneous 1)
    (f : G.graphCohomology S α) :
    ∃ N : ℕ, f = ∑ d ∈ Finset.range (N + 1), homogeneousGraphClass S hα d f := by
  cases nonempty_fintype V
  refine ⟨Finset.univ.sup fun v : V ↦ (f.1 v).totalDegree, graphCohomology_ext fun v ↦ ?_⟩
  have hcoe : ((∑ d ∈ Finset.range ((Finset.univ.sup fun w : V ↦ (f.1 w).totalDegree) + 1),
        homogeneousGraphClass S hα d f : G.graphCohomology S α) :
        V → _root_.MvPolynomial ι R) v =
      ∑ d ∈ Finset.range ((Finset.univ.sup fun w : V ↦ (f.1 w).totalDegree) + 1),
        _root_.MvPolynomial.homogeneousComponent d (f.1 v) := by simp
  rw [hcoe]
  have hle : (f.1 v).totalDegree + 1 ≤
      (Finset.univ.sup fun w : V ↦ (f.1 w).totalDegree) + 1 :=
    Nat.add_le_add_right (Finset.le_sup (f := fun w : V ↦ (f.1 w).totalDegree) (Finset.mem_univ v))
      1
  rw [← Finset.sum_subset (Finset.range_mono hle)]
  · exact (_root_.MvPolynomial.sum_homogeneousComponent (f.1 v)).symm
  · intro d _ hnot
    exact _root_.MvPolynomial.homogeneousComponent_eq_zero d (f.1 v)
      (by rw [Finset.mem_range] at hnot; omega)

/-- Constant-term constancy on connected graphs: if `G` is connected and every non-semi-edge weight
`α e` has vanishing constant coefficient in `MvPolynomial ι R`, then `MvPolynomial.constantCoeff` is
constant across all vertices for every edge-congruent `f : V → MvPolynomial ι R`. -/
theorem Connected.constantCoeff_eq_of_constantCoeff_eq_zero {G : SemiEdgeGraph V D}
    (hG : G.Connected) {R ι : Type*} [CommRing R] {α : D → _root_.MvPolynomial ι R}
    (hα : ∀ ⦃e : D⦄, ¬ G.IsSemiEdge e → _root_.MvPolynomial.constantCoeff (α e) = 0)
    {f : V → _root_.MvPolynomial ι R} (hf : G.IsCongruentOn α f) (p q : V) :
    _root_.MvPolynomial.constantCoeff (f p) = _root_.MvPolynomial.constantCoeff (f q) := by
  have hcomp : G.IsCongruentOn (_root_.MvPolynomial.constantCoeff ∘ α)
      (_root_.MvPolynomial.constantCoeff ∘ f) :=
    hf.comp_ringHom _root_.MvPolynomial.constantCoeff
  exact hG.eq_of_isCongruentOn_of_eq_zero hα hcomp p q

/-- On a connected graph `G` whose non-semi-edge weights are homogeneous of degree `1` in
`MvPolynomial ι R`, every edge-congruent `f : V → MvPolynomial ι R` has constant
`MvPolynomial.constantCoeff` across all vertices. -/
theorem Connected.constantCoeff_eq_of_isHomogeneous_one {G : SemiEdgeGraph V D}
    (hG : G.Connected) {R ι : Type*} [CommRing R] {α : D → _root_.MvPolynomial ι R}
    (hα : ∀ ⦃e : D⦄, ¬ G.IsSemiEdge e → (α e).IsHomogeneous 1)
    {f : V → _root_.MvPolynomial ι R} (hf : G.IsCongruentOn α f) (p q : V) :
    _root_.MvPolynomial.constantCoeff (f p) = _root_.MvPolynomial.constantCoeff (f q) :=
  hG.constantCoeff_eq_of_constantCoeff_eq_zero
    (fun _ he ↦ (hα he).coeff_eq_zero (by simp)) hf p q

end GradedDecomposition

/-! ### 4. Concrete equivariant cohomology examples on `twoValentLegWitness` -/

section CohomologyWitness

/-- Degree-`1` homogeneous polynomial dart labeling on `twoValentLegWitness.graph` obtained by
composing `twoValentLegWitness.axial` with `PaperLib.MvPolynomial.linearWeightForm ℤ`
(`0 ↦ X 0`, `1 ↦ -X 0`, `2 ↦ X 1 - X 0`, `3 ↦ X 1 + X 0`). -/
@[expose] noncomputable def twoValentPolyAxial : Fin 4 → _root_.MvPolynomial (Fin 2) ℤ :=
  PaperLib.MvPolynomial.linearWeightForm ℤ ∘ twoValentLegWitness.axial

/-- Explicit evaluation formulas for `twoValentPolyAxial` on all four darts. -/
theorem twoValentPolyAxial_eval :
    twoValentPolyAxial 0 = _root_.MvPolynomial.X 0 ∧
      twoValentPolyAxial 1 = -_root_.MvPolynomial.X 0 ∧
      twoValentPolyAxial 2 = _root_.MvPolynomial.X 1 - _root_.MvPolynomial.X 0 ∧
      twoValentPolyAxial 3 = _root_.MvPolynomial.X 1 + _root_.MvPolynomial.X 0 := by
  have haxial :
      twoValentLegWitness.axial 0 = ![1, 0] ∧ twoValentLegWitness.axial 1 = ![-1, 0] ∧
        twoValentLegWitness.axial 2 = ![-1, 1] ∧ twoValentLegWitness.axial 3 = ![1, 1] :=
    ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨ha0, ha1, ha2, ha3⟩ := haxial
  simp only [twoValentPolyAxial, Function.comp_apply, ha0, ha1, ha2, ha3,
    PaperLib.MvPolynomial.linearWeightForm_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, map_zero, map_neg]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Every dart weight of `twoValentPolyAxial` is homogeneous of degree `1`. -/
theorem isHomogeneous_twoValentPolyAxial (d : Fin 4) :
    (twoValentPolyAxial d).IsHomogeneous 1 :=
  PaperLib.MvPolynomial.isHomogeneous_linearWeightForm _

/-- Edge congruence on `twoValentLegWitness.graph` for `twoValentPolyAxial` holds iff
`X 0 ∣ f false - f true`. -/
theorem isCongruentOn_twoValentPolyAxial_iff {f : Bool → _root_.MvPolynomial (Fin 2) ℤ} :
    twoValentLegWitness.graph.IsCongruentOn twoValentPolyAxial f ↔
      _root_.MvPolynomial.X 0 ∣ f false - f true := by
  obtain ⟨h0, h1, _, _⟩ := twoValentPolyAxial_eval
  have hinc0 : twoValentLegWitness.graph.inc 0 = false := rfl
  have hterm0 : twoValentLegWitness.graph.term 0 = true := rfl
  have hinc1 : twoValentLegWitness.graph.inc 1 = true := rfl
  have hterm1 : twoValentLegWitness.graph.term 1 = false := rfl
  refine ⟨fun hf ↦ ?_, fun hdvd e he ↦ ?_⟩
  · have hdvd := hf (by rw [isSemiEdge_iff]; decide : ¬ twoValentLegWitness.graph.IsSemiEdge 0)
    rwa [hinc0, hterm0, h0] at hdvd
  · rcases e with ⟨_ | _ | _ | _ | _, _⟩
    · change twoValentPolyAxial 0 ∣
        f (twoValentLegWitness.graph.inc 0) - f (twoValentLegWitness.graph.term 0)
      rwa [hinc0, hterm0, h0]
    · obtain ⟨q, hq⟩ := hdvd
      refine ⟨q, ?_⟩
      change f (twoValentLegWitness.graph.inc 1) - f (twoValentLegWitness.graph.term 1) =
        twoValentPolyAxial 1 * q
      rw [hinc1, hterm1, h1]
      calc f true - f false = -(f false - f true) := by ring
        _ = -(_root_.MvPolynomial.X 0 * q) := by rw [hq]
        _ = -_root_.MvPolynomial.X 0 * q := by ring
    · exact absurd rfl he
    · exact absurd rfl he
    · omega

/-- Single-vertex Thom-type class `τ_p` (`false ↦ X 0`, `true ↦ 0`). -/
@[expose] noncomputable def twoValentThomFalse :
    twoValentLegWitness.graph.graphCohomology ℤ twoValentPolyAxial :=
  ⟨fun b ↦ cond b 0 (_root_.MvPolynomial.X 0),
    mem_graphCohomology_iff.mpr <| isCongruentOn_twoValentPolyAxial_iff.mpr ⟨1, by simp⟩⟩

@[simp] theorem twoValentThomFalse_false :
    (twoValentThomFalse : Bool → _root_.MvPolynomial (Fin 2) ℤ) false =
      _root_.MvPolynomial.X 0 := rfl

@[simp] theorem twoValentThomFalse_true :
    (twoValentThomFalse : Bool → _root_.MvPolynomial (Fin 2) ℤ) true = 0 := rfl

/-- Single-vertex Thom-type class `τ_r` (`false ↦ 0`, `true ↦ -X 0`). -/
@[expose] noncomputable def twoValentThomTrue :
    twoValentLegWitness.graph.graphCohomology ℤ twoValentPolyAxial :=
  ⟨fun b ↦ cond b (-_root_.MvPolynomial.X 0) 0,
    mem_graphCohomology_iff.mpr <| isCongruentOn_twoValentPolyAxial_iff.mpr ⟨1, by simp⟩⟩

@[simp] theorem twoValentThomTrue_false :
    (twoValentThomTrue : Bool → _root_.MvPolynomial (Fin 2) ℤ) false = 0 := rfl

@[simp] theorem twoValentThomTrue_true :
    (twoValentThomTrue : Bool → _root_.MvPolynomial (Fin 2) ℤ) true =
      -_root_.MvPolynomial.X 0 := rfl

/-- Constant residual equivariant class `x` taking value `X 1` at both vertices. -/
@[expose] noncomputable def twoValentResidualClass :
    twoValentLegWitness.graph.graphCohomology ℤ twoValentPolyAxial :=
  constAlgHom (_root_.MvPolynomial.X 1)

@[simp] theorem twoValentResidualClass_apply (b : Bool) :
    (twoValentResidualClass : Bool → _root_.MvPolynomial (Fin 2) ℤ) b =
      _root_.MvPolynomial.X 1 := rfl

/-- Cotangent-fiber equivariant class `θ_p = x - τ_p` (`false ↦ X 1 - X 0`, `true ↦ X 1`). -/
noncomputable def twoValentCotangentClassFalse :
    twoValentLegWitness.graph.graphCohomology ℤ twoValentPolyAxial :=
  twoValentResidualClass - twoValentThomFalse

/-- Non-constant pre-halfspace / leg-weight class `θ_leg = x - τ_r - τ_p` (`false ↦ X 1 - X 0`,
`true ↦ X 1 + X 0`). -/
@[expose] noncomputable def twoValentHalfspaceClass :
    twoValentLegWitness.graph.graphCohomology ℤ twoValentPolyAxial :=
  twoValentResidualClass - twoValentThomTrue - twoValentThomFalse

@[simp] theorem twoValentHalfspaceClass_false :
    (twoValentHalfspaceClass : Bool → _root_.MvPolynomial (Fin 2) ℤ) false =
      _root_.MvPolynomial.X 1 - _root_.MvPolynomial.X 0 := by
  change (_root_.MvPolynomial.X 1 : _root_.MvPolynomial (Fin 2) ℤ) - 0 -
      _root_.MvPolynomial.X 0 =
    _root_.MvPolynomial.X 1 - _root_.MvPolynomial.X 0; ring

@[simp] theorem twoValentHalfspaceClass_true :
    (twoValentHalfspaceClass : Bool → _root_.MvPolynomial (Fin 2) ℤ) true =
      _root_.MvPolynomial.X 1 + _root_.MvPolynomial.X 0 := by
  change (_root_.MvPolynomial.X 1 : _root_.MvPolynomial (Fin 2) ℤ) - -_root_.MvPolynomial.X 0 - 0 =
    _root_.MvPolynomial.X 1 + _root_.MvPolynomial.X 0; ring

/-- Multiplicative relations on `twoValentThomFalse` and `twoValentThomTrue`:
orthogonality `τ_p * τ_r = 0`, difference `τ_p - τ_r = X 0 • 1`, and `τ_p ^ 2 = X 0 • τ_p`. -/
theorem twoValentThom_relations :
    twoValentThomFalse * twoValentThomTrue = 0 ∧
      twoValentThomFalse - twoValentThomTrue = constAlgHom (_root_.MvPolynomial.X 0) ∧
      twoValentThomFalse ^ 2 = constAlgHom (_root_.MvPolynomial.X 0) * twoValentThomFalse := by
  refine ⟨graphCohomology_ext fun b ↦ ?_, graphCohomology_ext fun b ↦ ?_,
    graphCohomology_ext fun b ↦ ?_⟩
  · cases b <;> simp
  · cases b <;> simp
  · cases b <;> simp [sq]

/-- Free module decomposition on `twoValentLegWitness`: every class `f` decomposes as
`constAlgHom (f.1 true) + constAlgHom q * twoValentThomFalse` for some polynomial `q`. -/
theorem eq_const_add_mul_twoValentThomFalse
    (f : twoValentLegWitness.graph.graphCohomology ℤ twoValentPolyAxial) :
    ∃ q : _root_.MvPolynomial (Fin 2) ℤ,
      f = constAlgHom (f.1 true) + constAlgHom q * twoValentThomFalse := by
  obtain ⟨q, hq⟩ := isCongruentOn_twoValentPolyAxial_iff.mp f.2
  refine ⟨q, graphCohomology_ext fun b ↦ ?_⟩
  cases b
  · change f.1 false = f.1 true + q * _root_.MvPolynomial.X 0
    calc f.1 false = (f.1 false - f.1 true) + f.1 true := by ring
      _ = _root_.MvPolynomial.X 0 * q + f.1 true := by rw [hq]
      _ = f.1 true + q * _root_.MvPolynomial.X 0 := by ring
  · change f.1 true = f.1 true + q * 0; ring

/-- Residual-forgetting ring homomorphism `ℤ[X_0, X_1] →+* ℤ[X_0]` (`X 0 ↦ X 0`, `X 1 ↦ 0`). -/
noncomputable def twoValentForgetResidualHom :
    _root_.MvPolynomial (Fin 2) ℤ →+* _root_.MvPolynomial (Fin 1) ℤ :=
  (_root_.MvPolynomial.aeval ![_root_.MvPolynomial.X 0, 0]).toRingHom

/-- Under `twoValentForgetResidualHom`, `twoValentResidualClass` maps to `0` while
`twoValentThomFalse` remains non-constant (`false ↦ X 0`, `true ↦ 0`). -/
theorem twoValentForgetResidual_residualClass :
    twoValentLegWitness.graph.graphCohomologyMapRingHom
        twoValentForgetResidualHom twoValentPolyAxial twoValentResidualClass = 0 ∧
      ((twoValentLegWitness.graph.graphCohomologyMapRingHom
          twoValentForgetResidualHom twoValentPolyAxial twoValentThomFalse).1 false =
        _root_.MvPolynomial.X 0) ∧
      ((twoValentLegWitness.graph.graphCohomologyMapRingHom
          twoValentForgetResidualHom twoValentPolyAxial twoValentThomFalse).1 true = 0) := by
  refine ⟨graphCohomology_ext fun b ↦ ?_, ?_, ?_⟩
  · change twoValentForgetResidualHom (twoValentResidualClass.1 b) = 0
    simp [twoValentForgetResidualHom]
  · change twoValentForgetResidualHom (twoValentThomFalse.1 false) = _root_.MvPolynomial.X 0
    simp [twoValentForgetResidualHom]
  · change twoValentForgetResidualHom (twoValentThomFalse.1 true) = 0
    simp [twoValentForgetResidualHom]

/-- After forgetting `X 1 ↦ 0`, the projected dart weights at `false` (`X 0` and `-X 0`) fail
pairwise `ℤ`-linear independence, showing why `graphCohomology` omits `IsPairwiseIndependent`. -/
theorem not_isPairwiseIndependent_twoValentForgetResidual :
    ¬ twoValentLegWitness.graph.IsPairwiseIndependent ℤ
        (twoValentForgetResidualHom ∘ twoValentPolyAxial) := fun hli ↦ by
  obtain ⟨h0, _, h2, _⟩ := twoValentPolyAxial_eval
  have hpair := hli false (rfl : (0 : Fin 4) ∈ twoValentLegWitness.graph.dartSet false)
    (rfl : (2 : Fin 4) ∈ twoValentLegWitness.graph.dartSet false) (by decide)
  have hw0 : twoValentForgetResidualHom (twoValentPolyAxial 0) = _root_.MvPolynomial.X 0 := by
    simp [twoValentForgetResidualHom, h0]
  have hw2 : twoValentForgetResidualHom (twoValentPolyAxial 2) = -_root_.MvPolynomial.X 0 := by
    simp [twoValentForgetResidualHom, h2]
  set w := ![(twoValentForgetResidualHom ∘ twoValentPolyAxial) 0,
    (twoValentForgetResidualHom ∘ twoValentPolyAxial) 2]
  have hrel : ∑ i : Fin 2, (![(1 : ℤ), 1] i) • w i = ∑ i : Fin 2, (0 : Fin 2 → ℤ) i • w i := by
    simp [w, Fin.sum_univ_two, hw0, hw2]
  exact one_ne_zero (Fintype.linearIndependent_iffₛ.mp hpair ![(1 : ℤ), 1] 0 hrel 0)

/-- Non-example: `false ↦ X 1 - X 0, true ↦ 0` is **not** edge-congruent on
`twoValentLegWitness.graph` (`X 0` does not divide `X 1 - X 0`). -/
theorem not_isCongruentOn_twoValentSingleLegFalse :
    ¬ twoValentLegWitness.graph.IsCongruentOn twoValentPolyAxial
        (fun b : Bool ↦ if b then 0 else _root_.MvPolynomial.X 1 - _root_.MvPolynomial.X 0) := by
  rw [isCongruentOn_twoValentPolyAxial_iff]
  rintro ⟨q, hq⟩
  have heval := congrArg (_root_.MvPolynomial.aeval ![(0 : ℤ), 1]) hq
  simp at heval

end CohomologyWitness

end SemiEdgeGraph

end PaperLib
