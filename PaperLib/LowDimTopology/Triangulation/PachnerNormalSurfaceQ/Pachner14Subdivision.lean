/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.GeneralisedTriangulation.VertexLink

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Triangulation Euler Identity and Pachner `1 → 4` Subdivision

Combinatorial three-dimensional triangulation identities and the gluing-level Pachner `1 → 4`
stellar subdivision on `LowDimTopology.GeneralisedTriangulation` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Three-dimensional Euler identity and vertex links**: codimension-one facet pairing
   `2 f₂(T) = 4 f₃(T)`, the vertex-link Euler sum `∑ v, χ(lk_T(v)) = 2 f₁(T) - 2 f₃(T)`,
   the vertex-link degree formula `f₀(lk_T(v)) = ∑ e, edgeEndpointCount T v e`, and `χ(T) = 0`
   when every vertex link has Euler characteristic `2`.
2. **Gluing-level Pachner `1 → 4` stellar subdivision**: explicit gluing construction
   `PaperLib.LowDimTopology.Triangulation.pachner14Subdivide`, preservation of `IsFacetClosed`
   and `IsFaceInjective`, exact $f$-vector transition `Δf = (1, 4, 6, 3)`, invariance of `χ` and
   spherical vertex links, and concrete `S³` triangulations `twoTetSphereThree` and
   `fiveTetSphereThree`.

## Main definitions

* `PaperLib.LowDimTopology.Triangulation.cornerDelta`: indicator for a corner `(s, i)` lying in
  vertex equivalence class `v`.
* `PaperLib.LowDimTopology.Triangulation.subsimplexEndpointCount`,
  `PaperLib.LowDimTopology.Triangulation.edgeEndpointCount`: number of endpoints of a
  `1`-subsimplex or `1`-face lying in vertex equivalence class `v`.
* `PaperLib.LowDimTopology.Triangulation.pachner14Subdivide`: gluing-level Pachner `1 → 4`
  stellar subdivision replacing tetrahedron `s₀` by four tetrahedra around a new central vertex.
* `PaperLib.LowDimTopology.Triangulation.twoTetSphereThree`,
  `PaperLib.LowDimTopology.Triangulation.fiveTetSphereThree`: canonical two- and five-tetrahedron
  generalised triangulations of `S³`.

## Main results

* `PaperLib.LowDimTopology.Triangulation.dim2_two_mul_faceNumber_one`,
  `PaperLib.LowDimTopology.Triangulation.eulerChar_dim2`,
  `PaperLib.LowDimTopology.Triangulation.eulerChar_dim2_add_subdiv`,
  `PaperLib.LowDimTopology.Triangulation.eulerChar_dim3`: two- and three-dimensional $f$-vector
  and Euler characteristic identities.
* `PaperLib.LowDimTopology.Triangulation.threeDim_two_mul_faceNumber_two`,
  `PaperLib.LowDimTopology.Triangulation.threeDim_faceNumber_two_eq_two_mul_three`,
  `PaperLib.LowDimTopology.Triangulation.threeDim_faceNumber_two_eq_two_mul`,
  `PaperLib.LowDimTopology.Triangulation.threeDim_sum_eulerChar_vertexLink`,
  `PaperLib.LowDimTopology.Triangulation.threeDim_eulerChar_eq_zero_of_vertexLink_sphere`:
  facet pairing, vertex-link Euler sum, and three-manifold Euler vanishing under spherical links.
* `PaperLib.LowDimTopology.Triangulation.vertexLink_faceNumber_zero_eq_sum_edgeEndpointCount`:
  identification of `f₀(lk_T(v))` with the sum of edge-endpoint multiplicities at `v`.
* `PaperLib.LowDimTopology.Triangulation.pachner14Subdivide_isFacetClosed`,
  `PaperLib.LowDimTopology.Triangulation.pachner14Subdivide_isFaceInjective`,
  `PaperLib.LowDimTopology.Triangulation.pachner14Move_fVector`,
  `PaperLib.LowDimTopology.Triangulation.pachner14Move_preservesEuler_linkSphere`:
  validity preservation, $f$-vector transition, and Euler/spherical-link invariance under the
  gluing-level `1 → 4` move.
* `PaperLib.LowDimTopology.Triangulation.twoTetSphereThree_fVector_and_eulerChar`,
  `PaperLib.LowDimTopology.Triangulation.twoTetSphereThree_vertexLink_eulerChar`,
  `PaperLib.LowDimTopology.Triangulation.fiveTetSphereThree_isFacetClosed`,
  `PaperLib.LowDimTopology.Triangulation.fiveTetSphereThree_isFaceInjective`,
  `PaperLib.LowDimTopology.Triangulation.fiveTetSphereThree_euler_and_links`:
  verification of `twoTetSphereThree` and `fiveTetSphereThree`.

## References

* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Ch. 2–3, ISBN 0-521-79540-0, Zbl 1044.55001.
* U. Pachner, *P.L. homeomorphic manifolds are equivalent by elementary shellings*, European J.
  Combin. **12** (1991), no. 2, 129–145.
* S. Matveev, *Algorithmic Topology and Classification of 3-Manifolds*, Algorithms and Computation
  in Mathematics **9**, Springer, Berlin, 2003.
* W. H. Jaco and J. H. Rubinstein, *0-efficient triangulations of 3-manifolds*, J. Differential
  Geom. **65** (2003), no. 1, 61–168.

## Tags

three-manifold, generalised triangulation, Pachner move, stellar subdivision, Euler characteristic,
vertex link
-/

public section

open Finset LowDimTopology LowDimTopology.GeneralisedTriangulation

namespace PaperLib.LowDimTopology.Triangulation

/-! ### Part 1: Three-Dimensional Triangulation Euler Identity & Vertex Links -/

section ThreeDimEuler

private theorem faceNumber_eq_card {m d k : ℕ} (T : GeneralisedTriangulation m d) :
    T.faceNumber k = Fintype.card (T.Face k) := rfl

private theorem eqvGen_map {α β : Type*} {r : α → α → Prop} {f : α → β}
    (hf : ∀ a b, r a b → f a = f b) {a b} (h : Relation.EqvGen r a b) : f a = f b :=
  h.rec (fun _ _ ↦ hf _ _) (fun _ ↦ rfl) (fun _ _ _ ih ↦ ih.symm)
    (fun _ _ _ _ _ ↦ Eq.trans)

private theorem eqvGen_mono {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} {f : α → β}
    (hf : ∀ a b, r a b → s (f a) (f b)) {a b} (h : Relation.EqvGen r a b) :
    Relation.EqvGen s (f a) (f b) :=
  h.rec (fun _ _ h ↦ .rel _ _ (hf _ _ h)) (fun _ ↦ .refl _) (fun _ _ _ ih ↦ .symm _ _ ih)
    (fun _ _ _ _ _ h1 h2 ↦ .trans _ _ _ h1 h2)

private theorem mk0_eq_of_gluing {n : ℕ} (T : GeneralisedTriangulation n 3) {s : Fin n}
    {f i : Fin 4} {g : FacetGluing n 3} (hg : T.gluing s f = some g) (hfi : f ≠ i) :
    (Quotient.mk (T.faceSetoid 0) ⟨s, {i}, Finset.card_singleton i⟩ : T.Face 0) =
      Quotient.mk (T.faceSetoid 0) ⟨g.simplex, {g.perm i}, Finset.card_singleton _⟩ :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨f, g, hg, by simp [hfi], by ext <;> simp⟩)

private theorem facetPartner_of_some {m d : ℕ} (T : GeneralisedTriangulation m d)
    {p : Fin m × Fin (d + 1)} {g : FacetGluing m d} (hg : T.gluing p.1 p.2 = some g) :
    T.facetPartner p = (g.simplex, g.perm p.2) := by
  change (match T.gluing p.1 p.2 with | none => p | some g => (g.simplex, g.perm p.2)) = _
  rw [hg]

private noncomputable def faceEquivOfSection {m d k : ℕ} (T : GeneralisedTriangulation m d)
    {β : Type*} (f : Subsimplex m d k → β) (g : β → Subsimplex m d k)
    (hf : ∀ a b, T.FaceStep k a b → f a = f b) (hfg : ∀ y, f (g y) = y)
    (hreach : ∀ a, T.FaceRel k a (g (f a))) : T.Face k ≃ β where
  toFun := Quotient.lift f fun _ _ ↦ eqvGen_map hf
  invFun y := Quotient.mk _ (g y)
  left_inv x := by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x
    exact Quotient.sound (hreach a).symm
  right_inv := hfg

private noncomputable def otherOfCardTwo {σ : Finset (Fin 4)} (hcard : σ.card = 2)
    {i : Fin 4} (hi : i ∈ σ) : Fin 4 :=
  Classical.choose (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi, hcard]; omega) :
    (σ.erase i).Nonempty)

private theorem otherOfCardTwo_spec {σ : Finset (Fin 4)} (hcard : σ.card = 2) {i : Fin 4}
    (hi : i ∈ σ) :
    otherOfCardTwo hcard hi ≠ i ∧
      otherOfCardTwo hcard hi ∈ σ ∧ σ = {i, otherOfCardTwo hcard hi} := by
  have hmem : otherOfCardTwo hcard hi ∈ σ.erase i := Classical.choose_spec
    (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi, hcard]; omega) :
      (σ.erase i).Nonempty)
  obtain ⟨hne, hσ⟩ := Finset.mem_erase.mp hmem
  refine ⟨hne, hσ, ?_⟩
  exact (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption) (by rw [Finset.card_pair hne.symm, hcard])).symm

private theorem codimOne_two_mul_faceNumber {n d : ℕ}
    (T : GeneralisedTriangulation n (d + 1)) [hcl : T.IsFacetClosed] :
    2 * T.faceNumber d = (d + 2) * T.faceNumber (d + 1) := by
  classical
  -- Step 1: Identify codimension-1 subsimplices with `(simplex, opposite_facet)` pairs.
  have hcl' : ∀ s f, (T.gluing s f).isSome := (isFacetClosed_iff T).mp hcl
  let ofFacet (p : Fin n × Fin (d + 2)) : Subsimplex n (d + 1) d :=
    ⟨p.1, Finset.univ.erase p.2, by simp⟩
  have hcompl (a : Subsimplex n (d + 1) d) : ∃ f : Fin (d + 2), a = ofFacet (a.simplex, f) := by
    obtain ⟨f, hf⟩ := Finset.card_eq_one.mp (by
      have hc := Finset.card_compl_add_card a.vertices
      rw [a.card_eq, Fintype.card_fin] at hc
      omega : a.verticesᶜ.card = 1)
    exact ⟨f, by ext <;> simp [ofFacet, show a.vertices = Finset.univ.erase f by
      simpa [Finset.compl_singleton] using congrArg compl hf]⟩
  have hofInj : Function.Injective ofFacet := fun p q h ↦ by
    have hnot : q.2 ∉ (ofFacet p).vertices := by rw [h]; simp [ofFacet]
    simp only [ofFacet, Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hnot
    exact Prod.ext (congrArg Subsimplex.simplex h) hnot.symm
  -- Step 2: Characterize `FaceStep d` and `FaceRel d` as partner pairing.
  have hstep_iff : ∀ p q, T.FaceStep d (ofFacet p) (ofFacet q) ↔ q = T.facetPartner p := by
    intro p q
    refine ⟨fun ⟨f₁, g, hg, hf₁, hsub⟩ ↦ ?_, fun h ↦ ?_⟩
    · have : f₁ = p.2 := by simpa [ofFacet] using hf₁
      subst this
      rw [facetPartner_of_some T hg]
      have hnot : g.perm p.2 ∉ (ofFacet q).vertices := by rw [hsub]; simp [ofFacet]
      simp only [ofFacet, Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hnot
      exact Prod.ext (congrArg Subsimplex.simplex hsub) hnot.symm
    · subst h
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (hcl' p.1 p.2)
      refine ⟨p.2, g, hg, by simp [ofFacet],
        Subsimplex.ext (by simp [ofFacet, facetPartner_of_some T hg]) (Finset.ext fun x ↦ ?_)⟩
      simp only [ofFacet, facetPartner_of_some T hg, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun hx ↦ ⟨g.perm.symm x, fun h ↦ hx (by simp [← h]), g.perm.apply_symm_apply x⟩,
        fun ⟨_, hy, hx⟩ ↦ hx ▸ g.perm.injective.ne hy⟩
  have hinv (p) : T.facetPartner (T.facetPartner p) = p :=
    T.facetPartner_involutive (T.mem_gluedFacets_iff.mpr (hcl' p.1 p.2))
  have hrel_iff (p q) : T.FaceRel d (ofFacet p) (ofFacet q) ↔ q = p ∨ q = T.facetPartner p := by
    refine ⟨fun h ↦ ?_,
      fun h ↦ h.elim (fun h ↦ h ▸ .refl _) fun h ↦ h ▸ .rel _ _ ((hstep_iff p _).mpr rfl)⟩
    have h1 : ∀ a b, T.FaceRel d a b → ∀ p q, a = ofFacet p → b = ofFacet q →
        q = p ∨ q = T.facetPartner p := fun a b hab ↦
      hab.rec (fun _ _ hxy p q hp hq ↦ by subst hp hq; exact Or.inr ((hstep_iff p q).mp hxy))
        (fun _ p q hp hq ↦ Or.inl (hofInj (hp.symm.trans hq)).symm)
        (fun _ _ _ ih p q hp hq ↦ (ih q p hq hp).elim (fun h ↦ Or.inl h.symm)
          fun h ↦ Or.inr (h ▸ (hinv q).symm))
        (fun _ y _ _ _ ih₁ ih₂ p r hp hr ↦ by
          obtain ⟨q, hy⟩ := hcompl y
          rcases ih₁ p (y.simplex, q) hp hy with h1' | h1' <;>
            rcases ih₂ (y.simplex, q) r hy hr with h2' | h2'
          · exact .inl (h2'.trans h1')
          · exact .inr (h2'.trans (congrArg T.facetPartner h1'))
          · exact .inr (h2'.trans h1')
          · exact .inl (by rw [h2', h1', hinv p]))
    exact h1 _ _ h p q rfl rfl
  -- Step 3: Double-count facets across `2`-element equivalence classes in `T.Face d`.
  let proj : Fin n × Fin (d + 2) → T.Face d := fun p ↦ Quotient.mk (T.faceSetoid d) (ofFacet p)
  have hfib (E : T.Face d) : Fintype.card { p : Fin n × Fin (d + 2) // proj p = E } = 2 := by
    obtain ⟨a₀, rfl⟩ := Quotient.exists_rep E
    obtain ⟨f₀, ha₀⟩ := hcompl a₀
    let p₀ := (a₀.simplex, f₀)
    have hne₀ := T.facetPartner_ne_self (T.mem_gluedFacets_iff.mpr (hcl' p₀.1 p₀.2))
    let e : Bool ≃ { p : Fin n × Fin (d + 2) // proj p = proj p₀ } :=
      ⟨fun b ↦ if b then ⟨T.facetPartner p₀, Quotient.sound ((hrel_iff p₀ _).mpr (Or.inr rfl)).symm⟩
        else ⟨p₀, rfl⟩,
       fun p ↦ decide (p.1 = T.facetPartner p₀),
       fun b ↦ by cases b <;> simp [hne₀.symm],
       fun p ↦ by
        rcases (hrel_iff p₀ p.1).mp (Quotient.exact p.2).symm with h | h <;>
          ext <;> simp [h, hne₀.symm]⟩
    rw [ha₀, ← Fintype.card_congr e, Fintype.card_bool]
  rw [← show Fintype.card (Fin n × Fin (d + 2)) = (d + 2) * T.faceNumber (d + 1) by
      rw [T.faceNumber_top, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm],
    ← Fintype.card_congr (Equiv.sigmaFiberEquiv proj), Fintype.card_sigma, faceNumber_eq_card]
  simp [hfib, mul_comm]

/-- Edge-triangle incidence identity in dimension two: `2 f₁(S) = 3 f₂(S)`. -/
theorem dim2_two_mul_faceNumber_one {m : ℕ} (S : GeneralisedTriangulation m 2)
    [S.IsFacetClosed] : 2 * S.faceNumber 1 = 3 * S.faceNumber 2 :=
  codimOne_two_mul_faceNumber S

/-- Explicit alternating-sum formula for the Euler characteristic of a 2-triangulation. -/
theorem eulerChar_dim2 {m : ℕ} (S : GeneralisedTriangulation m 2) :
    S.eulerChar = (S.faceNumber 0 : ℤ) - (S.faceNumber 1 : ℤ) + (S.faceNumber 2 : ℤ) := by
  change ∑ k ∈ Finset.range 3, (-1 : ℤ) ^ k * (S.faceNumber k : ℤ) = _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- Stellar invariance of the Euler characteristic of a facet-closed 2-triangulation under
adding `k` vertices and `2k` triangles. -/
theorem eulerChar_dim2_add_subdiv {m₁ m₂ : ℕ} (S₁ : GeneralisedTriangulation m₁ 2)
    (S₂ : GeneralisedTriangulation m₂ 2) [S₁.IsFacetClosed] [S₂.IsFacetClosed] (k : ℕ)
    (h0 : S₂.faceNumber 0 = S₁.faceNumber 0 + k) (h2 : S₂.faceNumber 2 = S₁.faceNumber 2 + 2 * k) :
    S₂.eulerChar = S₁.eulerChar := by
  have h1 := dim2_two_mul_faceNumber_one S₁
  have h2' := dim2_two_mul_faceNumber_one S₂
  rw [eulerChar_dim2, eulerChar_dim2]
  omega

/-- Explicit alternating-sum formula for the Euler characteristic of a 3-triangulation. -/
theorem eulerChar_dim3 {m : ℕ} (T : GeneralisedTriangulation m 3) :
    T.eulerChar =
      (T.faceNumber 0 : ℤ) - (T.faceNumber 1 : ℤ) +
        (T.faceNumber 2 : ℤ) - (T.faceNumber 3 : ℤ) := by
  change ∑ k ∈ Finset.range 4, (-1 : ℤ) ^ k * (T.faceNumber k : ℤ) = _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- Facet pairing identity in dimension three: `2 f₂(T) = 4 f₃(T)` for every facet-closed `T`. -/
theorem threeDim_two_mul_faceNumber_two {n : ℕ} (T : GeneralisedTriangulation n 3)
    [T.IsFacetClosed] : 2 * T.faceNumber 2 = 4 * T.faceNumber 3 :=
  codimOne_two_mul_faceNumber T

/-- Simplified facet pairing identity `f₂(T) = 2 f₃(T)`. -/
theorem threeDim_faceNumber_two_eq_two_mul_three {n : ℕ} (T : GeneralisedTriangulation n 3)
    [T.IsFacetClosed] : T.faceNumber 2 = 2 * T.faceNumber 3 := by
  have := threeDim_two_mul_faceNumber_two T
  omega

/-- Every facet-closed generalised `3`-triangulation on `n` tetrahedra has `f₂(T) = 2 n`. -/
theorem threeDim_faceNumber_two_eq_two_mul {n : ℕ} (T : GeneralisedTriangulation n 3)
    [T.IsFacetClosed] : T.faceNumber 2 = 2 * n := by
  rw [threeDim_faceNumber_two_eq_two_mul_three T, T.faceNumber_top]

/-- Sum of vertex-link Euler characteristics: `∑ v, χ(lk_T(v)) = 2 f₁(T) - 2 f₃(T)`. -/
theorem threeDim_sum_eulerChar_vertexLink {n : ℕ} (T : GeneralisedTriangulation n 3)
    [hinj : T.IsFaceInjective] [T.IsFacetClosed] :
    ∑ v : T.Face 0, (T.vertexLink v).eulerChar =
      2 * (T.faceNumber 1 : ℤ) - 2 * (T.faceNumber 3 : ℤ) := by
  have hs (k : ℕ) (hk : k ≤ 2) : ∑ v : T.Face 0, ((T.vertexLink v).faceNumber k : ℤ) =
      ((k + 2 : ℕ) : ℤ) * (T.faceNumber (k + 1) : ℤ) :=
    mod_cast T.sum_faceNumber_vertexLink hinj hk
  have hs0 := hs 0 (by omega)
  have hs1 := hs 1 (by omega)
  have hs2 := hs 2 (by omega)
  have hf2 : (T.faceNumber 2 : ℤ) = 2 * T.faceNumber 3 :=
    mod_cast threeDim_faceNumber_two_eq_two_mul_three T
  simp only [eulerChar_dim2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  norm_num at *
  linarith

/-- Three-manifold Euler identity: if every vertex link has Euler characteristic `2`, then
`χ(T) = 0` and `2 f₀(T) - 2 f₁(T) + f₂(T) = 0`. -/
theorem threeDim_eulerChar_eq_zero_of_vertexLink_sphere {n : ℕ} (T : GeneralisedTriangulation n 3)
    [T.IsFaceInjective] [T.IsFacetClosed]
    (hsphere : ∀ v : T.Face 0, (T.vertexLink v).eulerChar = 2) :
    T.eulerChar = 0 ∧
      2 * (T.faceNumber 0 : ℤ) - 2 * (T.faceNumber 1 : ℤ) + (T.faceNumber 2 : ℤ) = 0 := by
  have hsum := threeDim_sum_eulerChar_vertexLink T
  have hconst : ∑ v : T.Face 0, (T.vertexLink v).eulerChar = 2 * (T.faceNumber 0 : ℤ) := by
    rw [Finset.sum_congr rfl fun v _ ↦ hsphere v, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_comm]
    rfl
  have hf2 : (T.faceNumber 2 : ℤ) = 2 * T.faceNumber 3 :=
    mod_cast threeDim_faceNumber_two_eq_two_mul_three T
  have hchi := eulerChar_dim3 T
  exact ⟨by linarith, by linarith⟩

/-- Corner-vertex indicator: `1` if corner `(s, i)` of `T` lies in vertex class `v`, else `0`. -/
noncomputable def cornerDelta {n : ℕ} (T : GeneralisedTriangulation n 3) (s : Fin n) (i : Fin 4)
    (v : T.Face 0) : ℕ := by
  classical
  exact if (Quotient.mk (T.faceSetoid 0) ⟨s, {i}, Finset.card_singleton i⟩ : T.Face 0) = v
    then 1 else 0

/-- Evaluation of `cornerDelta` against any `Decidable` instance for vertex equality. -/
theorem cornerDelta_eq_ite {n : ℕ} (T : GeneralisedTriangulation n 3) (s : Fin n) (i : Fin 4)
    (v : T.Face 0)
    [Decidable ((Quotient.mk (T.faceSetoid 0) ⟨s, {i}, Finset.card_singleton i⟩ : T.Face 0) = v)] :
    cornerDelta T s i v =
      if (Quotient.mk (T.faceSetoid 0) ⟨s, {i}, Finset.card_singleton i⟩ : T.Face 0) = v
        then 1 else 0 := by
  unfold cornerDelta
  split_ifs <;> simp_all

/-- Number of endpoints of a `1`-subsimplex `a` lying in vertex equivalence class `v`. -/
noncomputable def subsimplexEndpointCount {n : ℕ} (T : GeneralisedTriangulation n 3)
    (v : T.Face 0) (a : Subsimplex n 3 1) : ℕ :=
  ∑ i ∈ a.vertices, cornerDelta T a.simplex i v

/-- Evaluation of `subsimplexEndpointCount` as the sum of `cornerDelta` over edge vertices. -/
theorem subsimplexEndpointCount_apply {n : ℕ} (T : GeneralisedTriangulation n 3)
    (v : T.Face 0) (a : Subsimplex n 3 1) :
    subsimplexEndpointCount T v a = ∑ i ∈ a.vertices, cornerDelta T a.simplex i v := by
  unfold subsimplexEndpointCount
  rfl

private theorem subsimplexEndpointCount_invariant {n : ℕ} (T : GeneralisedTriangulation n 3)
    (v : T.Face 0) {a b : Subsimplex n 3 1} (h : T.FaceStep 1 a b) :
    subsimplexEndpointCount T v a = subsimplexEndpointCount T v b := by
  classical
  rcases h with ⟨f₁, g, hg, hf₁, rfl⟩
  simp only [subsimplexEndpointCount, cornerDelta_eq_ite, Finset.sum_map]
  exact Finset.sum_congr rfl fun i hi ↦ by
    simp only [Equiv.coe_toEmbedding, mk0_eq_of_gluing T hg fun h ↦ hf₁ (h ▸ hi)]

/-- Number of endpoints of an edge `e : T.Face 1` equal to vertex `v : T.Face 0` (0, 1, or 2). -/
noncomputable def edgeEndpointCount {n : ℕ} (T : GeneralisedTriangulation n 3) (v : T.Face 0) :
    T.Face 1 → ℕ :=
  Quotient.lift (subsimplexEndpointCount T v) fun _ _ ↦
    eqvGen_map fun _ _ h ↦ subsimplexEndpointCount_invariant T v h

/-- Evaluation of `edgeEndpointCount` on a quotient representative. -/
@[simp] theorem edgeEndpointCount_mk {n : ℕ} (T : GeneralisedTriangulation n 3)
    (v : T.Face 0) (a : Subsimplex n 3 1) :
    edgeEndpointCount T v (Quotient.mk (T.faceSetoid 1) a) =
      subsimplexEndpointCount T v a := by
  unfold edgeEndpointCount
  rfl

private theorem uniqueVertex_map {m d : ℕ} (p : Subsimplex m d 0) (s : Fin m)
    (π : Equiv.Perm (Fin (d + 1))) :
    (⟨s, p.vertices.map π.toEmbedding, by simp [p.card_eq]⟩ : Subsimplex m d 0).uniqueVertex =
      π p.uniqueVertex := by
  obtain ⟨u, hu, heq⟩ := Finset.mem_map.mp
    (⟨s, p.vertices.map π.toEmbedding, by simp [p.card_eq]⟩ : Subsimplex m d 0).uniqueVertex_mem
  rw [p.vertices_eq_singleton, Finset.mem_singleton] at hu
  exact heq.symm.trans (congrArg π hu)

private theorem uniqueVertex_singleton {m d : ℕ} (s : Fin m) (x : Fin (d + 1)) :
    (⟨s, {x}, by simp⟩ : Subsimplex m d 0).uniqueVertex = x := by
  simpa using (⟨s, {x}, by simp⟩ : Subsimplex m d 0).uniqueVertex_mem

private noncomputable def linkGluingOf {n d : ℕ} (T : GeneralisedTriangulation n (d + 1))
    (v : T.Face 0) (c : T.Corner v) (x : Fin (d + 1)) {gT : FacetGluing n (d + 1)}
    (hT : T.gluing c.1.1 (c.1.2.succAbove x) = some gT) :
    FacetGluing (Fintype.card (T.Corner v)) d :=
  ⟨Fintype.equivFin (T.Corner v)
    ⟨(gT.simplex, gT.perm c.1.2), T.corner_gluing_mem c hT (Fin.succAbove_ne c.1.2 x)⟩,
   linkPerm c.1.2 (gT.perm c.1.2) gT.perm rfl⟩

private theorem vertexLink_gluing_eq {n d : ℕ} (T : GeneralisedTriangulation n (d + 1))
    (v : T.Face 0) (c : T.Corner v) (x : Fin (d + 1)) {gT : FacetGluing n (d + 1)}
    (hT : T.gluing c.1.1 (c.1.2.succAbove x) = some gT) :
    (T.vertexLink v).gluing (Fintype.equivFin (T.Corner v) c) x =
      some (linkGluingOf T v c x hT) := by
  have hc' := Equiv.symm_apply_apply (Fintype.equivFin (T.Corner v)) c
  change (match h : T.gluing
      ((Fintype.equivFin (T.Corner v)).symm (Fintype.equivFin (T.Corner v) c)).1.1
      (((Fintype.equivFin (T.Corner v)).symm (Fintype.equivFin (T.Corner v) c)).1.2.succAboveEmb x)
    with | none => none | some g => some (linkGluingOf T v _ x h)) = _
  generalize (Fintype.equivFin (T.Corner v)).symm (Fintype.equivFin (T.Corner v) c) = c' at hc' ⊢
  subst hc'
  split <;> rename_i h <;> rw [Fin.succAboveEmb_apply, hT] at h
  · cases h
  · rcases Option.some.inj h with rfl; rfl

private theorem vertexLink_gluing_some {n d : ℕ} (T : GeneralisedTriangulation n (d + 1))
    (v : T.Face 0) {idx : Fin (Fintype.card (T.Corner v))} {x : Fin (d + 1)}
    {gL : FacetGluing (Fintype.card (T.Corner v)) d}
    (hgL : (T.vertexLink v).gluing idx x = some gL) :
    ∃ (gT : FacetGluing n (d + 1))
      (hT : T.gluing ((Fintype.equivFin (T.Corner v)).symm idx).1.1
        (((Fintype.equivFin (T.Corner v)).symm idx).1.2.succAbove x) = some gT),
      gL = linkGluingOf T v ((Fintype.equivFin (T.Corner v)).symm idx) x hT := by
  let c := (Fintype.equivFin (T.Corner v)).symm idx
  change (match h : T.gluing c.1.1 (c.1.2.succAboveEmb x) with
    | none => none | some g => some (linkGluingOf T v c x h)) = some gL at hgL
  split at hgL <;> rename_i h
  · cases hgL
  · rw [Fin.succAboveEmb_apply] at h
    exact ⟨_, h, (Option.some.inj hgL).symm⟩

private def linkPairEmb (i w : Fin 4) (hne : i ≠ w) : Fin 2 ↪ Fin 4 :=
  ⟨fun k ↦ if k = 0 then i else w, fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all⟩

private noncomputable def linkToEdgeSub {n : ℕ} (T : GeneralisedTriangulation n 3) (v : T.Face 0)
    (p : Subsimplex (Fintype.card (T.Corner v)) 2 0) : Subsimplex n 3 1 :=
  let c := (Fintype.equivFin (T.Corner v)).symm p.simplex
  ⟨c.1.1, {c.1.2, c.1.2.succAbove p.uniqueVertex},
    Finset.card_pair (Fin.succAbove_ne _ p.uniqueVertex).symm⟩

private noncomputable def linkToOrd {n : ℕ} (T : GeneralisedTriangulation n 3) (v : T.Face 0)
    (p : Subsimplex (Fintype.card (T.Corner v)) 2 0) : OrderedSubsimplex n 3 1 :=
  let c := (Fintype.equivFin (T.Corner v)).symm p.simplex
  ⟨c.1.1, linkPairEmb c.1.2 (c.1.2.succAbove p.uniqueVertex) (Fin.succAbove_ne _ _).symm⟩

private theorem link_faceStep_lift {n : ℕ} (T : GeneralisedTriangulation n 3) (v : T.Face 0)
    (a b : Subsimplex (Fintype.card (T.Corner v)) 2 0) (hab : (T.vertexLink v).FaceStep 0 a b) :
    let eFin := Fintype.equivFin (T.Corner v)
    let ca := eFin.symm a.simplex
    let cb := eFin.symm b.simplex
    ∃ (f : Fin 4) (gT : FacetGluing n 3), T.gluing ca.1.1 f = some gT ∧
      f ≠ ca.1.2 ∧ f ≠ ca.1.2.succAbove a.uniqueVertex ∧
      cb.1.1 = gT.simplex ∧ cb.1.2 = gT.perm ca.1.2 ∧
      cb.1.2.succAbove b.uniqueVertex = gT.perm (ca.1.2.succAbove a.uniqueVertex) := by
  rcases hab with ⟨x, gL, hgL, hx, rfl⟩
  obtain ⟨gT, hT, rfl⟩ := vertexLink_gluing_some T v hgL
  set eFin := Fintype.equivFin (T.Corner v)
  set c := eFin.symm a.simplex
  let c' : T.Corner v :=
    ⟨(gT.simplex, gT.perm c.1.2), T.corner_gluing_mem c hT (Fin.succAbove_ne c.1.2 x)⟩
  have hsym := Equiv.symm_apply_apply eFin c'
  refine ⟨c.1.2.succAbove x, gT, hT, Fin.succAbove_ne c.1.2 x,
    fun h ↦ hx (Fin.succAbove_right_injective h ▸ a.uniqueVertex_mem),
    congrArg (fun u : T.Corner v ↦ u.1.1) hsym, congrArg (fun u : T.Corner v ↦ u.1.2) hsym, ?_⟩
  change (eFin.symm (eFin c')).1.2.succAbove _ = _
  dsimp only [linkGluingOf]
  rw [hsym, uniqueVertex_map a (eFin c') (linkPerm c.1.2 (gT.perm c.1.2) gT.perm rfl),
    succAbove_linkPerm]

/-- Exact vertex-link `0`-face formula: in a face-injective generalised `3`-triangulation `T`,
the number of vertices in `lk_T(v)` equals the total number of edge-endpoints incident to `v`. -/
theorem vertexLink_faceNumber_zero_eq_sum_edgeEndpointCount {n : ℕ}
    (T : GeneralisedTriangulation n 3) [hinj : T.IsFaceInjective] (v : T.Face 0) :
    (T.vertexLink v).faceNumber 0 = ∑ e : T.Face 1, edgeEndpointCount T v e := by
  classical
  -- Step 1: Project `0`-faces of `lk_T(v)` to `1`-faces of `T` and lift link relations to `T`.
  let L := T.vertexLink v
  let eFin := Fintype.equivFin (T.Corner v)
  let proj : L.Face 0 → T.Face 1 :=
    Quotient.lift (fun p ↦ Quotient.mk (T.faceSetoid 1) (linkToEdgeSub T v p)) fun _ _ h ↦
      Quotient.sound (eqvGen_mono (fun a b hab ↦ by
        obtain ⟨f, gT, hT, hf1, hf2, hs, h1, h2⟩ := link_faceStep_lift T v a b hab
        exact ⟨f, gT, hT, by simp [linkToEdgeSub, hf1, hf2],
          Subsimplex.ext hs (by dsimp only [linkToEdgeSub]; rw [h2, h1]; ext; simp)⟩) h)
  have hord_of_L : ∀ p q, L.FaceRel 0 p q →
      T.OrderedFaceRel 1 (linkToOrd T v p) (linkToOrd T v q) :=
    fun _ _ ↦ eqvGen_mono (f := linkToOrd T v) (s := T.OrderedFaceStep 1) fun a b hab ↦ by
      obtain ⟨f, gT, hT, hf1, hf2, hs, h1, h2⟩ := link_faceStep_lift T v a b hab
      exact ⟨f, gT, hT, fun ⟨k, hk⟩ ↦ by fin_cases k <;> [exact hf1 hk.symm; exact hf2 hk.symm],
        OrderedSubsimplex.ext hs (Function.Embedding.ext fun k ↦ by
          fin_cases k <;> [exact h1; exact h2])⟩
  -- Step 2: Transport edge endpoints along `T.FaceRel 1` to `L.FaceRel 0`.
  let P (a b : Subsimplex n 3 1) : Prop := ∀ (i : Fin 4) (hi : i ∈ a.vertices)
      (hv : Quotient.mk (T.faceSetoid 0) ⟨a.simplex, {i}, by simp⟩ = v),
    ∃ (j : Fin 4) (hj : j ∈ b.vertices)
      (hvj : Quotient.mk (T.faceSetoid 0) ⟨b.simplex, {j}, by simp⟩ = v),
      L.FaceRel 0
        ⟨eFin ⟨(a.simplex, i), hv⟩, {removeIndex i (otherOfCardTwo a.card_eq hi)}, by simp⟩
        ⟨eFin ⟨(b.simplex, j), hvj⟩, {removeIndex j (otherOfCardTwo b.card_eq hj)}, by simp⟩
  have hstep_P : ∀ x y, T.FaceStep 1 x y → P x y := by
    rintro x _ ⟨f₁, g, hg, hf₁, rfl⟩ i hi hvi
    have hne_fi : f₁ ≠ i := fun h ↦ hf₁ (h ▸ hi)
    have hj : g.perm i ∈ x.vertices.map g.perm.toEmbedding := Finset.mem_map.mpr ⟨i, hi, rfl⟩
    obtain ⟨hwi_ne, hwi_mem, hpair⟩ := otherOfCardTwo_spec x.card_eq hi
    set w := otherOfCardTwo x.card_eq hi
    have hxf := succAbove_removeIndex i f₁ hne_fi
    have hxf_not : removeIndex i f₁ ∉ ({removeIndex i w} : Finset (Fin 3)) := fun h ↦ by
      have := congrArg i.succAbove (Finset.mem_singleton.mp h)
      rw [hxf, succAbove_removeIndex i w hwi_ne] at this
      exact hf₁ (this ▸ hwi_mem)
    have hoth_eq : otherOfCardTwo (by simp [x.card_eq]) hj = g.perm w := by
      obtain ⟨hne', hm', _⟩ := otherOfCardTwo_spec (by simp [x.card_eq]) hj
      obtain ⟨u, hu, hu_eq⟩ := Finset.mem_map.mp hm'
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hu
      exact hu.elim (fun h ↦ absurd (h ▸ hu_eq).symm hne') (fun h ↦ (h ▸ hu_eq).symm)
    refine ⟨g.perm i, hj, (mk0_eq_of_gluing T hg hne_fi).symm.trans hvi, .rel _ _
      ⟨removeIndex i f₁, _, vertexLink_gluing_eq T v ⟨(x.simplex, i), hvi⟩ _ (hxf.symm ▸ hg),
        hxf_not, Subsimplex.ext rfl ?_⟩⟩
    dsimp only [linkGluingOf]
    rw [hoth_eq, Finset.map_singleton, Equiv.coe_toEmbedding]
    congr 1
    exact (g.perm i).succAbove_right_injective (by
      rw [succAbove_linkPerm, succAbove_removeIndex i w hwi_ne,
        succAbove_removeIndex (g.perm i) (g.perm w) (g.perm.injective.ne hwi_ne)])
  have htransport : ∀ a b, T.FaceRel 1 a b → P a b ∧ P b a := fun a b hrel ↦
    hrel.rec (fun x y hxy ↦ ⟨hstep_P x y hxy, hstep_P y x (by
      rcases hxy with ⟨f₁, g, hg, hf₁, rfl⟩
      exact ⟨g.perm f₁, ⟨x.simplex, g.perm.symm⟩, T.symm' x.simplex f₁ g hg,
        by simpa using hf₁, by ext <;> simp [Finset.map_map]⟩)⟩)
      (fun _ ↦ ⟨fun i hi hv ↦ ⟨i, hi, hv, .refl _⟩, fun i hi hv ↦ ⟨i, hi, hv, .refl _⟩⟩)
      (fun _ _ _ ih ↦ ⟨ih.2, ih.1⟩) (fun _ _ _ _ _ ih₁ ih₂ ↦
        ⟨fun i hi hv ↦ let ⟨k, hk, hvk, h1⟩ := ih₁.1 i hi hv
            let ⟨j, hj, hvj, h2⟩ := ih₂.1 k hk hvk
            ⟨j, hj, hvj, .trans _ _ _ h1 h2⟩,
         fun i hi hv ↦ let ⟨k, hk, hvk, h1⟩ := ih₂.2 i hi hv
            let ⟨j, hj, hvj, h2⟩ := ih₁.2 k hk hvk
            ⟨j, hj, hvj, .trans _ _ _ h1 h2⟩⟩)
  -- Step 3: Biject each fiber `proj⁻¹(e)` with the endpoints of `e` lying in vertex class `v`.
  have hfib (e : T.Face 1) :
      Fintype.card { x : L.Face 0 // proj x = e } = edgeEndpointCount T v e := by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep e
    let I := { i : Fin 4 // i ∈ a.vertices ∧
      (Quotient.mk (T.faceSetoid 0) ⟨a.simplex, {i}, Finset.card_singleton i⟩ : T.Face 0) = v }
    have hcardI : Fintype.card I = subsimplexEndpointCount T v a := by
      simp only [subsimplexEndpointCount, cornerDelta_eq_ite]
      rw [Finset.sum_boole (R := ℕ), Nat.cast_id, ← Fintype.card_coe]
      exact Fintype.card_congr ⟨fun x ↦ ⟨x.1, Finset.mem_filter.mpr x.2⟩,
        fun x ↦ ⟨x.1, Finset.mem_filter.mp x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let mkL (idx : I) : Subsimplex (Fintype.card (T.Corner v)) 2 0 :=
      ⟨eFin ⟨(a.simplex, idx.1), idx.2.2⟩, {removeIndex idx.1 (otherOfCardTwo a.card_eq idx.2.1)},
        by simp⟩
    have hsym (idx : I) := Equiv.symm_apply_apply eFin ⟨(a.simplex, idx.1), idx.2.2⟩
    let toFib : I → { x : L.Face 0 // proj x = Quotient.mk (T.faceSetoid 1) a } := fun idx ↦
      ⟨Quotient.mk _ (mkL idx), congrArg (Quotient.mk _) (Subsimplex.ext
        (congrArg (fun u : T.Corner v ↦ u.1.1) (hsym idx)) (by
          dsimp only [linkToEdgeSub, mkL]
          rw [hsym, uniqueVertex_singleton,
            succAbove_removeIndex _ _ (otherOfCardTwo_spec a.card_eq idx.2.1).1]
          exact (otherOfCardTwo_spec a.card_eq idx.2.1).2.2.symm))⟩
    have hbij : Function.Bijective toFib := by
      refine ⟨fun idx₁ idx₂ heq ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
      · have hord := hord_of_L _ _ (Quotient.exact (congrArg Subtype.val heq))
        simp only [linkToOrd, mkL, eFin, hsym, uniqueVertex_singleton,
          succAbove_removeIndex _ _ (otherOfCardTwo_spec a.card_eq idx₁.2.1).1,
          succAbove_removeIndex _ _ (otherOfCardTwo_spec a.card_eq idx₂.2.1).1] at hord
        have hmem_pair (idx : I) (x : Fin 4) : x ∈ Set.range (linkPairEmb idx.1
            (otherOfCardTwo a.card_eq idx.2.1) (otherOfCardTwo_spec a.card_eq idx.2.1).1.symm) ↔
            x ∈ a.vertices := by
          have hp := Finset.ext_iff.mp (otherOfCardTwo_spec a.card_eq idx.2.1).2.2 x
          simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_range, linkPairEmb] at hp ⊢
          rw [hp]
          exact ⟨fun ⟨k, hk⟩ ↦ by fin_cases k <;> simp_all,
            fun h ↦ h.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)⟩
        exact Subtype.ext (congrArg (fun f ↦ f 0) (hinj.eq_of_orderedFaceRel 1 (by omega) a.simplex
          _ _ (Set.ext fun x ↦ (hmem_pair idx₁ x).trans (hmem_pair idx₂ x).symm) hord))
      · obtain ⟨p, rfl⟩ := Quotient.exists_rep x
        set c := eFin.symm p.simplex
        have hi_mem : c.1.2 ∈ (linkToEdgeSub T v p).vertices := Finset.mem_insert_self _ _
        obtain ⟨j, hj, hvj, hL⟩ :=
          (htransport (linkToEdgeSub T v p) a (Quotient.exact hx)).1 c.1.2 hi_mem c.2
        refine ⟨⟨j, hj, hvj⟩, Subtype.ext (Quotient.sound ?_)⟩
        have hp_eq : p = ⟨eFin ⟨(c.1.1, c.1.2), c.2⟩,
            {removeIndex c.1.2 (otherOfCardTwo (linkToEdgeSub T v p).card_eq hi_mem)},
            by simp⟩ := by
          apply Subsimplex.ext (eFin.apply_symm_apply p.simplex).symm
          rw [p.vertices_eq_singleton]
          congr 1
          obtain ⟨hne', hm', _⟩ := otherOfCardTwo_spec (linkToEdgeSub T v p).card_eq hi_mem
          simp only [linkToEdgeSub, Finset.mem_insert, Finset.mem_singleton] at hm'
          exact hm'.elim (fun h ↦ absurd h hne') (fun h ↦ by
            change otherOfCardTwo _ hi_mem = c.1.2.succAbove p.uniqueVertex at h
            rw [h, removeIndex_succAbove])
        exact hp_eq.symm ▸ hL.symm
    rw [← Fintype.card_congr (Equiv.ofBijective toFib hbij), hcardI, edgeEndpointCount_mk]
  rw [faceNumber_eq_card, ← Fintype.card_congr (Equiv.sigmaFiberEquiv proj), Fintype.card_sigma]
  exact Finset.sum_congr rfl fun e _ ↦ hfib e

end ThreeDimEuler

/-! ### Part 2: Gluing-Level Pachner `1 → 4` Stellar Subdivision -/

section PachnerMoves

private theorem card_corner_eq_sum {m : ℕ} (T : GeneralisedTriangulation m 3) (v : T.Face 0) :
    Fintype.card (T.Corner v) = ∑ s : Fin m, ∑ i : Fin 4, cornerDelta T s i v := by
  classical
  rw [← Fintype.sum_prod_type']
  simp only [cornerDelta_eq_ite, Finset.sum_boole (R := ℕ), Nat.cast_id]
  exact Fintype.card_subtype _

private noncomputable def singletonEquiv {α : Type*} : { σ : Finset α // σ.card = 1 } ≃ α :=
  ⟨fun σ ↦ Classical.choose (Finset.card_eq_one.mp σ.2), fun u ↦ ⟨{u}, Finset.card_singleton u⟩,
   fun σ ↦ Subtype.ext (Classical.choose_spec (Finset.card_eq_one.mp σ.2)).symm,
   fun u ↦ Finset.singleton_injective
     (Classical.choose_spec (Finset.card_eq_one.mp (Finset.card_singleton u))).symm⟩

private theorem finset_map_swap_eq_self {α : Type*} [DecidableEq α] {vs : Finset α} {a b : α}
    (ha : a ∉ vs) (hb : b ∉ vs) : vs.map (Equiv.swap a b).toEmbedding = vs := by
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨?_, fun hx ↦ ⟨x, hx, Equiv.swap_apply_of_ne_of_ne (fun h ↦ ha (h ▸ hx))
    (fun h ↦ hb (h ▸ hx))⟩⟩
  rintro ⟨y, hy, rfl⟩
  have hya : y ≠ a := fun h ↦ ha (h ▸ hy)
  have hyb : y ≠ b := fun h ↦ hb (h ▸ hy)
  rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
  exact hy

private theorem eqvGen_inv_rel {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    {P : α → Prop} {f : α → β} (hP : ∀ a b, r a b → (P a ↔ P b))
    (hF : ∀ a b, r a b → P a → Relation.EqvGen s (f a) (f b)) {a b}
    (h : Relation.EqvGen r a b) (ha : P a) : Relation.EqvGen s (f a) (f b) := by
  have hPi {x y} (hxy : Relation.EqvGen r x y) : P x ↔ P y :=
    (eqvGen_map (fun u v huv ↦ propext (hP u v huv)) hxy).to_iff
  exact h.rec (fun _ _ hxy hx ↦ hF _ _ hxy hx) (fun _ _ ↦ .refl _)
    (fun _ _ hxy ih hy ↦ .symm _ _ (ih ((hPi hxy).mpr hy)))
    (fun _ _ _ h1 _ ih1 ih2 hx ↦ .trans _ _ _ (ih1 hx) (ih2 ((hPi h1).mp hx))) ha

private def ordToSub {m k : ℕ} (a : OrderedSubsimplex m 3 k) : Subsimplex m 3 k :=
  ⟨a.simplex, Finset.univ.image a.vertices, by
    rw [Finset.card_image_of_injective _ a.vertices.injective, Finset.card_univ, Fintype.card_fin]⟩

private theorem ordToSub_map {m k : ℕ} (a : OrderedSubsimplex m 3 k) (s : Fin m)
    (π : Equiv.Perm (Fin 4)) :
    ordToSub ⟨s, a.vertices.trans π.toEmbedding⟩ =
      ⟨s, (ordToSub a).vertices.map π.toEmbedding, by simp [(ordToSub a).card_eq]⟩ :=
  Subsimplex.ext rfl (by
    ext x
    simp only [ordToSub, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨a.vertices i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩⟩)

private abbrev Idx14 (n : ℕ) (s₀ : Fin n) := { s : Fin n // s ≠ s₀ } ⊕ Fin 4

private noncomputable def equiv14 {n : ℕ} (s₀ : Fin n) : Idx14 n s₀ ≃ Fin (n + 3) :=
  Fintype.equivOfCardEq (by
    have h1 : Fintype.card { s : Fin n // s ≠ s₀ } = n - 1 := by
      rw [Fintype.card_subtype]
      have : (Finset.univ.filter fun s : Fin n ↦ s ≠ s₀) = Finset.univ.erase s₀ := by ext; simp
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hpos : 0 < n := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 s₀
    simp only [Idx14, Fintype.card_sum, Fintype.card_fin, h1]
    omega)

private def liftOuter14 {n : ℕ} (s₀ : Fin n) (s : Fin n) (f : Fin 4) : Idx14 n s₀ :=
  if h : s = s₀ then .inr f else .inl ⟨s, h⟩

private def oldSimplex14 {n : ℕ} (s₀ : Fin n) : Idx14 n s₀ → Fin n
  | .inl s => s.1
  | .inr _ => s₀

private theorem oldSimplex14_liftOuter14 {n : ℕ} (s₀ s : Fin n) (f : Fin 4) :
    oldSimplex14 s₀ (liftOuter14 s₀ s f) = s := by
  by_cases h : s = s₀ <;> simp [liftOuter14, oldSimplex14, h]

private theorem liftOuter14_ne_inr_of_ne {n : ℕ} (s₀ s : Fin n) {f j : Fin 4} (h : j ≠ f) :
    liftOuter14 s₀ s f ≠ .inr j := by
  by_cases hs : s = s₀ <;> simp [liftOuter14, hs, h.symm]

private def gluing14Aux {n : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n)
    (u : Idx14 n s₀) (f : Fin 4) : Option (Idx14 n s₀ × Equiv.Perm (Fin 4)) :=
  match u with
  | .inl s => (T.gluing s.1 f).map fun g ↦ (liftOuter14 s₀ g.simplex (g.perm f), g.perm)
  | .inr k =>
    if f = k then (T.gluing s₀ k).map fun g ↦ (liftOuter14 s₀ g.simplex (g.perm k), g.perm)
    else some (.inr f, Equiv.swap k f)

private theorem gluing14Aux_liftOuter {n : ℕ} (T : GeneralisedTriangulation n 3) (s₀ s : Fin n)
    (f : Fin 4) : gluing14Aux T s₀ (liftOuter14 s₀ s f) f =
      (T.gluing s f).map fun g ↦ (liftOuter14 s₀ g.simplex (g.perm f), g.perm) := by
  by_cases h : s = s₀ <;> simp [liftOuter14, gluing14Aux, h]

private theorem gluing14Aux_some {n : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n)
    {u u' : Idx14 n s₀} {f : Fin 4} {π : Equiv.Perm (Fin 4)}
    (h : gluing14Aux T s₀ u f = some (u', π)) :
    (∃ k : Fin 4, u = .inr k ∧ f ≠ k ∧ u' = .inr f ∧ π = Equiv.swap k f) ∨
    (u = liftOuter14 s₀ (oldSimplex14 s₀ u) f ∧
      ∃ g : FacetGluing n 3, T.gluing (oldSimplex14 s₀ u) f = some g ∧
        u' = liftOuter14 s₀ g.simplex (g.perm f) ∧ π = g.perm) := by
  cases u with
  | inl s =>
    simp only [gluing14Aux, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨g, hg, h1, h2⟩ := h
    exact Or.inr ⟨by simp [oldSimplex14, liftOuter14, s.2], g, hg, h1.symm, h2.symm⟩
  | inr k =>
    by_cases hfk : f = k
    · subst hfk
      simp only [gluing14Aux, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨g, hg, h1, h2⟩ := h
      exact Or.inr ⟨by simp [oldSimplex14, liftOuter14], g, hg, h1.symm, h2.symm⟩
    · simp only [gluing14Aux, hfk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inl ⟨k, rfl, hfk, h.1.symm, h.2.symm⟩

/-- Gluing-level Pachner `1 → 4` stellar subdivision of tetrahedron `s₀` in `T`, replacing `s₀`
with four tetrahedra glued along six interior triangles around a new central vertex while
redirecting the four outer boundary facets of `s₀` without altering any other gluing. -/
noncomputable def pachner14Subdivide {n : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n) :
    GeneralisedTriangulation (n + 3) 3 where
  gluing s f := (gluing14Aux T s₀ ((equiv14 s₀).symm s) f).map fun p ↦ ⟨equiv14 s₀ p.1, p.2⟩
  symm' s f g hg := by
    simp only [Option.map_eq_some_iff] at hg
    obtain ⟨⟨u', π⟩, haux, rfl⟩ := hg
    simp only [Equiv.symm_apply_apply, Option.map_eq_some_iff]
    rcases gluing14Aux_some T s₀ haux with ⟨k, hu, hfk, rfl, rfl⟩ | ⟨hu, gT, hgT, rfl, rfl⟩
    · exact ⟨(.inr k, Equiv.swap f k), by simp [gluing14Aux, hfk.symm],
        FacetGluing.ext (by rw [← hu, Equiv.apply_symm_apply]) (by simp [Equiv.swap_comm])⟩
    · refine ⟨(liftOuter14 s₀ (oldSimplex14 s₀ ((equiv14 s₀).symm s)) f, gT.perm.symm), ?_,
        FacetGluing.ext (by rw [← hu, Equiv.apply_symm_apply]) rfl⟩
      rw [gluing14Aux_liftOuter, T.symm' _ _ _ hgT]
      simp [Equiv.symm_apply_apply]
  ne_self' s f g hg := by
    simp only [Option.map_eq_some_iff] at hg
    obtain ⟨⟨u', π⟩, haux, rfl⟩ := hg
    intro hself
    have h1 : u' = (equiv14 s₀).symm s := by
      simpa using congrArg (fun p : Fin (n + 3) × Fin 4 ↦ (equiv14 s₀).symm p.1) hself
    have h2 : π f = f := congrArg Prod.snd hself
    rcases gluing14Aux_some T s₀ haux with ⟨k, _, hfk, rfl, rfl⟩ | ⟨_, gT, hgT, rfl, rfl⟩
    · simp at h2; exact hfk h2.symm
    · refine T.ne_self' _ f gT hgT (Prod.ext ?_ h2)
      have := congrArg (oldSimplex14 s₀) h1
      rwa [oldSimplex14_liftOuter14] at this

/-- `pachner14Subdivide T s₀` is facet-closed whenever `T` is facet-closed. -/
theorem pachner14Subdivide_isFacetClosed {n : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n)
    [hcl : T.IsFacetClosed] : (pachner14Subdivide T s₀).IsFacetClosed := by
  have hcl' := (isFacetClosed_iff T).mp hcl
  refine (isFacetClosed_iff _).mpr fun s f ↦ ?_
  dsimp only [pachner14Subdivide, Option.isSome_map]
  cases (equiv14 s₀).symm s with
  | inl u => simp [gluing14Aux, hcl' u.1 f]
  | inr k => by_cases hfk : f = k <;> simp [gluing14Aux, hfk, hcl' s₀ k]

private def isCtr14 {n : ℕ} (s₀ : Fin n) (u : Idx14 n s₀) (vs : Finset (Fin 4)) : Prop :=
  ∃ j : Fin 4, u = .inr j ∧ j ∈ vs

private theorem pachner14_step_core {n : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n)
    {s : Fin (n + 3)} {f : Fin 4} {g : FacetGluing (n + 3) 3}
    (hg : (pachner14Subdivide T s₀).gluing s f = some g) {vs : Finset (Fin 4)} (hf : f ∉ vs) :
    let u := (equiv14 s₀).symm s
    let u' := (equiv14 s₀).symm g.simplex
    let vs' := vs.map g.perm.toEmbedding
    (isCtr14 s₀ u vs ↔ isCtr14 s₀ u' vs') ∧
    (∀ j, u = .inr j → j ∈ vs → u' = .inr f ∧ vs'.erase f = vs.erase j ∧
      ∀ x ∈ vs, (if x = j then (none : Option (Fin 4)) else some x) =
        if g.perm x = f then none else some (g.perm x)) ∧
    (¬ isCtr14 s₀ u vs →
      (oldSimplex14 s₀ u' = oldSimplex14 s₀ u ∧ ∀ x ∈ vs, g.perm x = x) ∨
      ∃ gT : FacetGluing n 3, T.gluing (oldSimplex14 s₀ u) f = some gT ∧
        oldSimplex14 s₀ u' = gT.simplex ∧ g.perm = gT.perm) := by
  dsimp only [pachner14Subdivide] at hg
  simp only [Option.map_eq_some_iff] at hg
  obtain ⟨⟨u₁, π⟩, haux, rfl⟩ := hg
  set u := (equiv14 s₀).symm s
  have hgu : (equiv14 s₀).symm (equiv14 s₀ u₁) = u₁ := Equiv.symm_apply_apply _ _
  rcases gluing14Aux_some T s₀ haux with ⟨k, hu, _, rfl, rfl⟩ | ⟨hu, gT, hgT, rfl, rfl⟩
  · refine ⟨⟨fun ⟨x, hx, hxm⟩ ↦ ⟨f, hgu, Finset.mem_map.mpr
        ⟨x, hxm, by simp [Sum.inr.inj (hu.symm.trans hx)]⟩⟩, fun ⟨y, hy, hym⟩ ↦ ?_⟩,
      fun j hj _ ↦ ?_, fun hnc ↦ Or.inl ⟨by simp [u, hu, hgu, oldSimplex14], fun x hx ↦
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hnc ⟨k, hu, h ▸ hx⟩) (fun h ↦ hf (h ▸ hx))⟩⟩
    · obtain ⟨z, hzm, hzy⟩ := Finset.mem_map.mp hym
      have hzf : Equiv.swap k f z = f := hzy.trans (Sum.inr.inj (hgu.symm.trans hy)).symm
      exact ⟨k, hu, (Equiv.swap k f).injective (hzf.trans (Equiv.swap_apply_left k f).symm) ▸ hzm⟩
    · obtain rfl : j = k := Sum.inr.inj (hj.symm.trans hu)
      refine ⟨hgu, ?_, fun x hx ↦ ?_⟩
      · ext z
        simp only [Finset.mem_erase, Finset.mem_map, Equiv.coe_toEmbedding]
        refine ⟨fun ⟨hzf, w, hwa, hwz⟩ ↦ ?_, fun ⟨hzj, hza⟩ ↦ ⟨fun h ↦ hf (h ▸ hza), z, hza,
          Equiv.swap_apply_of_ne_of_ne hzj fun h ↦ hf (h ▸ hza)⟩⟩
        have hwj : w ≠ j := fun h ↦ hzf (by rw [← hwz, h, Equiv.swap_apply_left])
        have hwf : w ≠ f := fun h ↦ hf (h ▸ hwa)
        rw [Equiv.swap_apply_of_ne_of_ne hwj hwf] at hwz
        subst hwz
        exact ⟨hwj, hwa⟩
      · by_cases hxj : x = j
        · simp [hxj]
        · have hxf : x ≠ f := fun h ↦ hf (h ▸ hx)
          rw [Equiv.swap_apply_of_ne_of_ne hxj hxf]
          simp [hxj, hxf]
  · have hnc : ¬ isCtr14 s₀ u vs := fun ⟨x, hx, hxm⟩ ↦
      absurd (hu.symm.trans hx) (liftOuter14_ne_inr_of_ne s₀ _ fun h ↦ hf (h ▸ hxm))
    have hnc' : ¬ isCtr14 s₀ (liftOuter14 s₀ gT.simplex (gT.perm f))
        (vs.map gT.perm.toEmbedding) := by
      rintro ⟨y, hy, hym⟩
      obtain ⟨z, hzm, hzy⟩ := Finset.mem_map.mp hym
      exact absurd hy
        (liftOuter14_ne_inr_of_ne s₀ _ fun h ↦ hf (gT.perm.injective (hzy.trans h) ▸ hzm))
    exact ⟨by simp only [hgu]; exact iff_of_false hnc hnc', fun j hj hjm ↦ absurd ⟨j, hj, hjm⟩ hnc,
      fun _ ↦ Or.inr ⟨gT, hgT, by rw [hgu, oldSimplex14_liftOuter14], rfl⟩⟩

/-- `pachner14Subdivide T s₀` is face-injective whenever `T` is face-injective. -/
theorem pachner14Subdivide_isFaceInjective {n : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n)
    [hinj : T.IsFaceInjective] : (pachner14Subdivide T s₀).IsFaceInjective := by
  classical
  let T' := pachner14Subdivide T s₀
  let e := equiv14 s₀
  refine (isFaceInjective_iff T').mpr fun k hk s ι₁ ι₂ hrange hrel ↦ ?_
  have hctr_step (a b : OrderedSubsimplex (n + 3) 3 k) (h : T'.OrderedFaceStep k a b) :
      isCtr14 s₀ (e.symm a.simplex) (ordToSub a).vertices ↔
        isCtr14 s₀ (e.symm b.simplex) (ordToSub b).vertices := by
    rcases h with ⟨f, g, hg, hf, rfl⟩
    rw [ordToSub_map]
    exact (pachner14_step_core T s₀ hg (by simpa [ordToSub] using hf)).1
  by_cases hC : isCtr14 s₀ (e.symm s) (ordToSub ⟨s, ι₁⟩).vertices
  · -- Step 1: Central subsimplices preserve vertex tags across interior facet transpositions.
    let tag (a : OrderedSubsimplex (n + 3) 3 k) (m : Fin (k + 1)) : Option (Fin 4) :=
      if e.symm a.simplex = .inr (a.vertices m) then none else some (a.vertices m)
    have htag : Relation.EqvGen Eq (tag ⟨s, ι₁⟩) (tag ⟨s, ι₂⟩) :=
      eqvGen_inv_rel hctr_step (by
        rintro x _ ⟨f, g, hg, hf, rfl⟩ ⟨j, hj, hjm⟩
        obtain ⟨hgu, _, hpt⟩ :=
          (pachner14_step_core T s₀ hg (by simpa [ordToSub] using hf)).2.1 j hj hjm
        exact .rel _ _ (funext fun m ↦ by
          have hm := hpt (x.vertices m) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          simpa [tag, e, hj, hgu, eq_comm] using hm)) hrel hC
    have heq : tag ⟨s, ι₁⟩ = tag ⟨s, ι₂⟩ := eqvGen_map (f := id) (fun _ _ h ↦ h) htag
    ext m
    have htm := congrFun heq m
    dsimp only [tag] at htm
    split_ifs at htm with h1 h2 <;>
      first | exact congrArg Fin.val (Sum.inr.inj (h1.symm.trans h2))
            | exact congrArg Fin.val (Option.some.inj htm)
  · -- Step 2: Non-central subsimplices project to `T`-equivalent ordered subsimplices.
    let projOrd (a : OrderedSubsimplex (n + 3) 3 k) : OrderedSubsimplex n 3 k :=
      ⟨oldSimplex14 s₀ (e.symm a.simplex), a.vertices⟩
    have hproj : T.OrderedFaceRel k (projOrd ⟨s, ι₁⟩) (projOrd ⟨s, ι₂⟩) :=
      eqvGen_inv_rel (P := fun a ↦ ¬ isCtr14 s₀ (e.symm a.simplex) (ordToSub a).vertices)
        (f := projOrd) (fun a b h ↦ not_congr (hctr_step a b h)) (by
          rintro x _ ⟨f, g, hg, hf, rfl⟩ hx
          rcases (pachner14_step_core T s₀ hg (by simpa [ordToSub] using hf)).2.2 hx with
            ⟨hs, hp⟩ | ⟨gT, hgT, hs, hp⟩
          · have heq : projOrd ⟨g.simplex, x.vertices.trans g.perm.toEmbedding⟩ = projOrd x := by
              refine OrderedSubsimplex.ext hs ?_
              ext m
              exact congrArg Fin.val (hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
            rw [heq]
            exact .refl _
          · exact .rel _ _ ⟨f, gT, hgT, hf, OrderedSubsimplex.ext hs (by ext m; simp [projOrd,
              hp])⟩)
        hrel hC
    exact hinj.eq_of_orderedFaceRel k hk _ ι₁ ι₂ hrange hproj

private noncomputable def projSub14 {n k : ℕ} (s₀ : Fin n)
    (a : Subsimplex (n + 3) 3 k) : Subsimplex n 3 k :=
  ⟨oldSimplex14 s₀ ((equiv14 s₀).symm a.simplex), a.vertices, a.card_eq⟩

private theorem pachner14_faceStep_props {n k : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n)
    (a b : Subsimplex (n + 3) 3 k) (h : (pachner14Subdivide T s₀).FaceStep k a b) :
    let e := equiv14 s₀
    (isCtr14 s₀ (e.symm a.simplex) a.vertices ↔ isCtr14 s₀ (e.symm b.simplex) b.vertices) ∧
    (¬ isCtr14 s₀ (e.symm a.simplex) a.vertices →
      T.FaceRel k (projSub14 s₀ a) (projSub14 s₀ b)) ∧
    (∀ x y, e.symm a.simplex = .inr x → x ∈ a.vertices → e.symm b.simplex = .inr y →
      a.vertices.erase x = b.vertices.erase y) := by
  rcases h with ⟨f, g, hg, hf, rfl⟩
  have hc := pachner14_step_core T s₀ hg hf
  refine ⟨hc.1, fun hnc ↦ ?_, fun x y hx hxm hy ↦ ?_⟩
  · rcases hc.2.2 hnc with ⟨hs, hp⟩ | ⟨gT, hgT, hs, hp⟩
    · have : projSub14 s₀ ⟨g.simplex, a.vertices.map g.perm.toEmbedding, by simp [a.card_eq]⟩ =
          projSub14 s₀ a := Subsimplex.ext hs (by
        ext z
        simp only [projSub14, Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨w, hw, h⟩ ↦ by rw [← h, hp w hw]; exact hw, fun hz ↦ ⟨z, hz, hp z hz⟩⟩)
      rw [this]
      exact .refl _
    · exact .rel _ _ ⟨f, gT, hgT, hf, Subsimplex.ext hs (by simp [projSub14, hp])⟩
  · obtain ⟨hgu, her, _⟩ := hc.2.1 x hx hxm
    obtain rfl : y = f := Sum.inr.inj (hy.symm.trans hgu)
    exact her.symm

private theorem pachner14_inner_faceRel {n k : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n)
    {vs : Finset (Fin 4)} (hc : vs.card = k + 1) {j₁ j₂ : Fin 4}
    (h1 : j₁ ∉ vs) (h2 : j₂ ∉ vs) :
    (pachner14Subdivide T s₀).FaceRel k
      ⟨equiv14 s₀ (.inr j₁), vs, hc⟩ ⟨equiv14 s₀ (.inr j₂), vs, hc⟩ := by
  by_cases heq : j₁ = j₂
  · subst heq; exact .refl _
  · exact .rel _ _ ⟨j₂, ⟨equiv14 s₀ (.inr j₂), Equiv.swap j₁ j₂⟩,
      by simp [pachner14Subdivide, gluing14Aux, Ne.symm heq], h2,
      Subsimplex.ext rfl (finset_map_swap_eq_self h1 h2).symm⟩

private theorem pachner14_fiber_faceRel {n k : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n)
    {b₁ b₂ : Subsimplex (n + 3) 3 k}
    (h1 : ¬ isCtr14 s₀ ((equiv14 s₀).symm b₁.simplex) b₁.vertices)
    (h2 : ¬ isCtr14 s₀ ((equiv14 s₀).symm b₂.simplex) b₂.vertices)
    (heq : projSub14 s₀ b₁ = projSub14 s₀ b₂) :
    (pachner14Subdivide T s₀).FaceRel k b₁ b₂ := by
  let e := equiv14 s₀
  have hv : b₁.vertices = b₂.vertices := congrArg (fun a : Subsimplex n 3 k ↦ a.vertices) heq
  have hs : oldSimplex14 s₀ (e.symm b₁.simplex) = oldSimplex14 s₀ (e.symm b₂.simplex) :=
    congrArg Subsimplex.simplex heq
  cases hu1 : e.symm b₁.simplex with
  | inl s₁ =>
    cases hu2 : e.symm b₂.simplex with
    | inl s₂ =>
      have hss : s₁ = s₂ := Subtype.ext (by simpa [hu1, hu2, oldSimplex14] using hs)
      exact (Subsimplex.ext (e.symm.injective (hu1.trans (hss ▸ hu2.symm))) hv : b₁ = b₂) ▸
        .refl _
    | inr _ => exact absurd (by simpa [hu1, hu2, oldSimplex14] using hs) s₁.2
  | inr j₁ =>
    cases hu2 : e.symm b₂.simplex with
    | inl s₂ => exact absurd (by simpa [hu1, hu2, oldSimplex14] using hs.symm) s₂.2
    | inr j₂ =>
      have hb1 : b₁ = ⟨e (.inr j₁), b₁.vertices, b₁.card_eq⟩ :=
        Subsimplex.ext (by rw [← hu1, Equiv.apply_symm_apply]) rfl
      have hb2 : b₂ = ⟨e (.inr j₂), b₁.vertices, b₁.card_eq⟩ :=
        Subsimplex.ext (by rw [← hu2, Equiv.apply_symm_apply]) hv.symm
      exact hb1.symm ▸ hb2.symm ▸
        pachner14_inner_faceRel T s₀ b₁.card_eq (fun h ↦ h1 ⟨j₁, hu1, h⟩)
          (fun h ↦ h2 ⟨j₂, hu2, hv ▸ h⟩)

private theorem pachner14_exists_avoiding_ctr14 {n k : ℕ} (s₀ : Fin n) (hk : k ≤ 1)
    (a : Subsimplex n 3 k) :
    ∃ b : Subsimplex (n + 3) 3 k,
      ¬ isCtr14 s₀ ((equiv14 s₀).symm b.simplex) b.vertices ∧ projSub14 s₀ b = a := by
  let e := equiv14 s₀
  by_cases hs : a.simplex = s₀
  · obtain ⟨j, hj⟩ : ∃ j : Fin 4, j ∉ a.vertices := by
      by_contra h
      push Not at h
      have := a.card_eq
      rw [Finset.eq_univ_iff_forall.mpr h, Finset.card_univ, Fintype.card_fin] at this
      omega
    exact ⟨⟨e (.inr j), a.vertices, a.card_eq⟩, fun ⟨x, hx, hxm⟩ ↦ by
      simp only [e, Equiv.symm_apply_apply, Sum.inr.injEq] at hx
      exact hj (hx ▸ hxm),
      Subsimplex.ext (by simp [projSub14, oldSimplex14, hs, e]) rfl⟩
  · exact ⟨⟨e (.inl ⟨a.simplex, hs⟩), a.vertices, a.card_eq⟩,
      fun ⟨_, hx, _⟩ ↦ by simp [e] at hx,
      Subsimplex.ext (by simp [projSub14, oldSimplex14, e]) rfl⟩

private theorem pachner14_lift_faceRel {n k : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n)
    (hk : k ≤ 1) {b₁ b₂ : Subsimplex (n + 3) 3 k}
    (h1 : ¬ isCtr14 s₀ ((equiv14 s₀).symm b₁.simplex) b₁.vertices)
    (h2 : ¬ isCtr14 s₀ ((equiv14 s₀).symm b₂.simplex) b₂.vertices)
    (hrel : T.FaceRel k (projSub14 s₀ b₁) (projSub14 s₀ b₂)) :
    (pachner14Subdivide T s₀).FaceRel k b₁ b₂ := by
  let e := equiv14 s₀
  have hP : ∀ x y, T.FaceRel k x y → ∀ c₁ c₂,
      ¬ isCtr14 s₀ (e.symm c₁.simplex) c₁.vertices →
      ¬ isCtr14 s₀ (e.symm c₂.simplex) c₂.vertices →
      projSub14 s₀ c₁ = x → projSub14 s₀ c₂ = y →
      (pachner14Subdivide T s₀).FaceRel k c₁ c₂ := fun x y h ↦ h.rec (by
    rintro a _ ⟨f, g, hg, hf, rfl⟩ c₁ c₂ hc1 hc2 h1' h2'
    let a' : Subsimplex (n + 3) 3 k := ⟨e (liftOuter14 s₀ a.simplex f), a.vertices, a.card_eq⟩
    let b' : Subsimplex (n + 3) 3 k :=
      ⟨e (liftOuter14 s₀ g.simplex (g.perm f)), a.vertices.map g.perm.toEmbedding,
        by simp [a.card_eq]⟩
    have ha'_nc : ¬ isCtr14 s₀ (e.symm a'.simplex) a'.vertices := fun ⟨j, hj, hjm⟩ ↦ by
      have hjne : j ≠ f := fun h ↦ hf (h ▸ hjm)
      exact liftOuter14_ne_inr_of_ne s₀ a.simplex hjne (by simpa [a', e] using hj)
    have hb'_nc : ¬ isCtr14 s₀ (e.symm b'.simplex) b'.vertices := fun ⟨j, hj, hjm⟩ ↦ by
      obtain ⟨z, hzm, hzj⟩ := Finset.mem_map.mp hjm
      have hjne : j ≠ g.perm f := fun h ↦ hf (g.perm.injective (hzj.trans h) ▸ hzm)
      exact liftOuter14_ne_inr_of_ne s₀ g.simplex hjne (by simpa [b', e] using hj)
    have ha'_p : projSub14 s₀ a' = a :=
      Subsimplex.ext (by simp [projSub14, a', oldSimplex14_liftOuter14, e]) rfl
    have hb'_p : projSub14 s₀ b' = ⟨g.simplex, a.vertices.map g.perm.toEmbedding,
        by simp [a.card_eq]⟩ :=
      Subsimplex.ext (by simp [projSub14, b', oldSimplex14_liftOuter14, e]) rfl
    have hm : (pachner14Subdivide T s₀).FaceRel k a' b' :=
      .rel _ _ ⟨f, ⟨e (liftOuter14 s₀ g.simplex (g.perm f)), g.perm⟩,
      by simp [pachner14Subdivide, gluing14Aux_liftOuter, hg, a', e], hf, rfl⟩
    exact .trans _ _ _ (.trans _ _ _ (pachner14_fiber_faceRel T s₀ hc1 ha'_nc
      (h1'.trans ha'_p.symm)) hm)
      (pachner14_fiber_faceRel T s₀ hb'_nc hc2 (hb'_p.trans h2'.symm)))
    (fun _ _ _ hc1 hc2 h1' h2' ↦ pachner14_fiber_faceRel T s₀ hc1 hc2 (h1'.trans h2'.symm))
    (fun _ _ _ ih c₁ c₂ hc1 hc2 h1' h2' ↦ (ih c₂ c₁ hc2 hc1 h2' h1').symm)
    (fun _ y _ _ _ ih1 ih2 c₁ c₂ hc1 hc2 h1' h2' ↦ by
      obtain ⟨cm, hcm, hpm⟩ := pachner14_exists_avoiding_ctr14 s₀ hk y
      exact .trans _ _ _ (ih1 c₁ cm hc1 hcm h1' hpm) (ih2 cm c₂ hcm hc2 hpm h2'))
  exact hP _ _ hrel b₁ b₂ h1 h2 rfl rfl

private theorem pachner14_transitions {n : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n) :
    let T' := pachner14Subdivide T s₀
    ∃ (vE : Option (T.Face 0) ≃ T'.Face 0) (eE : T.Face 1 ⊕ Fin 4 ≃ T'.Face 1),
      (∀ v e, edgeEndpointCount T' (vE (some v)) (eE (.inl e)) = edgeEndpointCount T v e) ∧
      (∀ e, edgeEndpointCount T' (vE none) (eE (.inl e)) = 0) ∧
      (∀ v i, edgeEndpointCount T' (vE (some v)) (eE (.inr i)) = cornerDelta T s₀ i v) ∧
      (∀ i, edgeEndpointCount T' (vE none) (eE (.inr i)) = 1) ∧
      Fintype.card (T'.Corner (vE none)) = 4 ∧
      (∀ v, Fintype.card (T'.Corner (vE (some v))) =
        Fintype.card (T.Corner v) + 2 * ∑ i : Fin 4, cornerDelta T s₀ i v) := by
  classical
  let T' := pachner14Subdivide T s₀
  let e := equiv14 s₀
  -- Step 1: Build the vertex bijection `vE : Option (T.Face 0) ≃ T'.Face 0`.
  let toV0 (a : Subsimplex (n + 3) 3 0) : Option (T.Face 0) :=
    if isCtr14 s₀ (e.symm a.simplex) a.vertices then none
    else some (Quotient.mk (T.faceSetoid 0) (projSub14 s₀ a))
  have htoV0 : ∀ a b, T'.FaceStep 0 a b → toV0 a = toV0 b := fun a b h ↦ by
    dsimp only [toV0]
    split_ifs with ha hb hb
    · rfl
    · exact absurd ((pachner14_faceStep_props T s₀ a b h).1.mp ha) hb
    · exact absurd ((pachner14_faceStep_props T s₀ a b h).1.mpr hb) ha
    · exact congrArg some
        (@Quotient.sound _ (T.faceSetoid 0) _ _ ((pachner14_faceStep_props T s₀ a b h).2.1 ha))
  let vInv : T'.Face 0 → Option (T.Face 0) := Quotient.lift toV0 fun _ _ ↦ eqvGen_map htoV0
  have hvBij : Function.Bijective vInv := by
    refine ⟨fun x y hxy ↦ ?_, fun o ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := Quotient.exists_rep x
      obtain ⟨b, rfl⟩ := Quotient.exists_rep y
      change toV0 a = toV0 b at hxy
      dsimp only [toV0] at hxy
      by_cases ha : isCtr14 s₀ (e.symm a.simplex) a.vertices <;>
      by_cases hb : isCtr14 s₀ (e.symm b.simplex) b.vertices <;>
      simp only [ha, hb, ↓reduceIte, reduceCtorEq] at hxy
      · obtain ⟨j₁, hj₁, hm₁⟩ := ha
        obtain ⟨j₂, hj₂, hm₂⟩ := hb
        have h1 : a = ⟨e (.inr j₁), {j₁}, Finset.card_singleton j₁⟩ :=
          Subsimplex.ext (by rw [← hj₁, Equiv.apply_symm_apply]) (by
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp a.card_eq
            rw [hz] at hm₁ ⊢
            rw [Finset.mem_singleton.mp hm₁])
        have h2 : b = ⟨e (.inr j₂), {j₂}, Finset.card_singleton j₂⟩ :=
          Subsimplex.ext (by rw [← hj₂, Equiv.apply_symm_apply]) (by
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp b.card_eq
            rw [hz] at hm₂ ⊢
            rw [Finset.mem_singleton.mp hm₂])
        rw [h1, h2]
        by_cases hj : j₁ = j₂
        · subst hj; rfl
        · exact Quotient.sound (.rel _ _ ⟨j₂, ⟨e (.inr j₂), Equiv.swap j₁ j₂⟩,
            by simp [T', pachner14Subdivide, gluing14Aux, Ne.symm hj, e], by simp [Ne.symm hj],
            Subsimplex.ext rfl (by simp)⟩)
      · exact Quotient.sound (pachner14_lift_faceRel T s₀ (Nat.zero_le 1) ha hb
          (Quotient.exact (Option.some.inj hxy)))
    · rcases o with _ | v
      · exact ⟨Quotient.mk _ ⟨e (.inr 0), {0}, Finset.card_singleton 0⟩,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨0, Equiv.symm_apply_apply _ _, by simp⟩ h⟩
      · obtain ⟨a, rfl⟩ := Quotient.exists_rep v
        obtain ⟨b, hnc, hp⟩ := pachner14_exists_avoiding_ctr14 s₀ (Nat.zero_le 1) a
        have hnc' : ¬isCtr14 s₀ (e.symm b.simplex) b.vertices := hnc
        exact ⟨Quotient.mk _ b, by change toV0 b = _; simp [toV0, hnc', hp]⟩
  let vE : Option (T.Face 0) ≃ T'.Face 0 := (Equiv.ofBijective vInv hvBij).symm
  -- Step 2: Build the edge bijection `eE : T.Face 1 ⊕ Fin 4 ≃ T'.Face 1`.
  let spoke14 (i : Fin 4) : Subsimplex (n + 3) 3 1 :=
    ⟨e (.inr (i.succAbove 0)), {i.succAbove 0, i}, Finset.card_pair (Fin.succAbove_ne i 0)⟩
  let toE1 (a : Subsimplex (n + 3) 3 1) : T.Face 1 ⊕ Fin 4 :=
    if h : isCtr14 s₀ (e.symm a.simplex) a.vertices then
      .inr (singletonEquiv ⟨a.vertices.erase h.choose, by
        rw [Finset.card_erase_of_mem h.choose_spec.2, a.card_eq]⟩)
    else .inl (Quotient.mk (T.faceSetoid 1) (projSub14 s₀ a))
  have htoE1 : ∀ a b, T'.FaceStep 1 a b → toE1 a = toE1 b := fun a b hab ↦ by
    dsimp only [toE1]
    split_ifs with ha hb hb
    · exact congrArg (Sum.inr ∘ singletonEquiv) (Subtype.ext
        ((pachner14_faceStep_props T s₀ a b hab).2.2 _ _
          ha.choose_spec.1 ha.choose_spec.2 hb.choose_spec.1))
    · exact absurd ((pachner14_faceStep_props T s₀ a b hab).1.mp ha) hb
    · exact absurd ((pachner14_faceStep_props T s₀ a b hab).1.mpr hb) ha
    · exact congrArg Sum.inl
        (@Quotient.sound _ (T.faceSetoid 1) _ _ ((pachner14_faceStep_props T s₀ a b hab).2.1 ha))
  let eInv : T'.Face 1 → T.Face 1 ⊕ Fin 4 := Quotient.lift toE1 fun _ _ ↦ eqvGen_map htoE1
  have hspoke_rel (i j : Fin 4) (hji : j ≠ i) :
      T'.FaceRel 1 (spoke14 i) ⟨e (.inr j), {j, i}, Finset.card_pair hji⟩ := by
    by_cases hjs : j = i.succAbove 0
    · exact (Subsimplex.ext (by simp [spoke14, hjs]) (by simp [spoke14, hjs]) :
        spoke14 i = ⟨e (.inr j), {j, i}, Finset.card_pair hji⟩) ▸ .refl _
    · refine .rel _ _ ⟨j, ⟨e (.inr j), Equiv.swap (i.succAbove 0) j⟩,
        by simp [T', pachner14Subdivide, gluing14Aux, hjs, spoke14, e],
        by simp [spoke14, hjs, hji], Subsimplex.ext rfl (by
          ext x
          simp only [spoke14, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
            Equiv.coe_toEmbedding]
          refine ⟨?_, ?_⟩
          · rintro (hx | hx)
            · exact ⟨i.succAbove 0, Or.inl rfl, (Equiv.swap_apply_left _ _).trans hx.symm⟩
            · exact ⟨i, Or.inr rfl,
              (Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne i 0).symm hji.symm).trans hx.symm⟩
          · rintro ⟨y, hy | hy, rfl⟩
            · rw [hy, Equiv.swap_apply_left]; exact Or.inl rfl
            · rw [hy, Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne i 0).symm hji.symm]
              exact Or.inr rfl)⟩
  have htoE1_spoke (i : Fin 4) : toE1 (spoke14 i) = .inr i := by
    have hC : isCtr14 s₀ (e.symm (spoke14 i).simplex) (spoke14 i).vertices :=
      ⟨i.succAbove 0, Equiv.symm_apply_apply _ _, by simp [spoke14]⟩
    simp only [toE1, hC, ↓reduceDIte, Sum.inr.injEq]
    have hch : hC.choose = i.succAbove 0 :=
      Sum.inr.inj (hC.choose_spec.1.symm.trans (Equiv.symm_apply_apply _ _))
    have her : (spoke14 i).vertices.erase hC.choose = {i} := by
      rw [hch]
      ext x
      simp [spoke14, Fin.succAbove_ne i 0]
    exact singletonEquiv.symm.injective
      ((singletonEquiv.symm_apply_apply _).trans (Subtype.ext her))
  have heBij : Function.Bijective eInv := by
    refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := Quotient.exists_rep x
      obtain ⟨b, rfl⟩ := Quotient.exists_rep y
      change toE1 a = toE1 b at hxy
      dsimp only [toE1] at hxy
      by_cases ha : isCtr14 s₀ (e.symm a.simplex) a.vertices <;>
      by_cases hb : isCtr14 s₀ (e.symm b.simplex) b.vertices <;>
      simp only [ha, hb, ↓reduceDIte, reduceCtorEq] at hxy
      · have hci (c : Subsimplex (n + 3) 3 1) (hc : isCtr14 s₀ (e.symm c.simplex) c.vertices) :
            T'.FaceRel 1 (spoke14 (singletonEquiv ⟨c.vertices.erase hc.choose, by
              rw [Finset.card_erase_of_mem hc.choose_spec.2, c.card_eq]⟩)) c := by
          set j := hc.choose
          set i := singletonEquiv ⟨c.vertices.erase j, by
            rw [Finset.card_erase_of_mem hc.choose_spec.2, c.card_eq]⟩
          have her : c.vertices.erase j = {i} :=
            congrArg Subtype.val (singletonEquiv.symm_apply_apply ⟨c.vertices.erase j, _⟩).symm
          have hji : j ≠ i := fun h ↦
            (Finset.mem_erase.mp (show i ∈ c.vertices.erase j by rw [her]; simp)).1 h.symm
          have hvs : c.vertices = {j, i} := by
            have hjmem : j ∈ c.vertices := hc.choose_spec.2
            ext z
            by_cases hzj : z = j
            · rw [hzj]; simp [hjmem]
            · simp [hzj, ← her]
          have hc' : c = ⟨e (.inr j), {j, i}, Finset.card_pair hji⟩ :=
            Subsimplex.ext (by rw [← hc.choose_spec.1, Equiv.apply_symm_apply]) hvs
          exact hc'.symm ▸ hspoke_rel i j hji
        have hi := Sum.inr.inj hxy
        exact Quotient.sound (.trans _ _ _ (hci a ha).symm (hi ▸ hci b hb))
      · exact Quotient.sound
          (pachner14_lift_faceRel T s₀ le_rfl ha hb (Quotient.exact (Sum.inl.inj hxy)))
    · rcases x with f | i
      · obtain ⟨a, rfl⟩ := Quotient.exists_rep f
        obtain ⟨b, hnc, hp⟩ := pachner14_exists_avoiding_ctr14 s₀ le_rfl a
        have hnc' : ¬isCtr14 s₀ (e.symm b.simplex) b.vertices := hnc
        exact ⟨Quotient.mk _ b, by change toE1 b = _; simp [toE1, hnc', hp]⟩
      · exact ⟨Quotient.mk _ (spoke14 i), htoE1_spoke i⟩
  let eE : T.Face 1 ⊕ Fin 4 ≃ T'.Face 1 := (Equiv.ofBijective eInv heBij).symm
  -- Step 3: Evaluate corner indicators, edge-endpoint counts, and corner counts under `vE`, `eE`.
  have hcd_new (s : Fin (n + 3)) (x : Fin 4) :
      cornerDelta T' s x (vE none) = if e.symm s = .inr x then 1 else 0 := by
    rw [cornerDelta_eq_ite]
    congr 1
    apply propext
    have hiff : (Quotient.mk (T'.faceSetoid 0) ⟨s, {x}, Finset.card_singleton x⟩ : T'.Face 0) =
        vE none ↔ toV0 ⟨s, {x}, Finset.card_singleton x⟩ = none :=
      ⟨fun h ↦ (congrArg vE.symm h).trans (vE.symm_apply_apply none),
       fun h ↦ vE.symm.injective (h.trans (vE.symm_apply_apply none).symm)⟩
    rw [hiff]
    simp [toV0, isCtr14]
  have hcd_old (s : Fin (n + 3)) (x : Fin 4) (v : T.Face 0) :
      cornerDelta T' s x (vE (some v)) =
        if e.symm s ≠ .inr x then cornerDelta T (oldSimplex14 s₀ (e.symm s)) x v else 0 := by
    rw [cornerDelta_eq_ite, cornerDelta_eq_ite]
    have hiff : (Quotient.mk (T'.faceSetoid 0) ⟨s, {x}, Finset.card_singleton x⟩ : T'.Face 0) =
        vE (some v) ↔ toV0 ⟨s, {x}, Finset.card_singleton x⟩ = some v :=
      ⟨fun h ↦ (congrArg vE.symm h).trans (vE.symm_apply_apply (some v)),
       fun h ↦ vE.symm.injective (h.trans (vE.symm_apply_apply (some v)).symm)⟩
    rw [hiff]
    dsimp only [toV0]
    by_cases hC : e.symm s = .inr x
    · simp [isCtr14, hC]
    · simp only [isCtr14, projSub14, hC, Finset.mem_singleton, exists_eq_right, ↓reduceIte, ne_eq,
        not_false_eq_true]
      congr 1
      exact propext Option.some_inj
  have heE_spoke (i : Fin 4) : eE (.inr i) = Quotient.mk (T'.faceSetoid 1) (spoke14 i) :=
    eE.symm.injective ((eE.symm_apply_apply _).trans (htoE1_spoke i).symm)
  refine ⟨vE, eE, fun v f ↦ ?_, fun f ↦ ?_, fun v i ↦ ?_, fun i ↦ ?_, ?_, fun v ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := Quotient.exists_rep f
    obtain ⟨b, hnc, hp⟩ := pachner14_exists_avoiding_ctr14 s₀ le_rfl a
    have hnc' : ¬isCtr14 s₀ (e.symm b.simplex) b.vertices := hnc
    have hbe : eE (.inl (Quotient.mk (T.faceSetoid 1) a)) = Quotient.mk (T'.faceSetoid 1) b :=
      eE.symm.injective ((eE.symm_apply_apply _).trans (by
        change _ = toE1 b; simp [toE1, hnc', hp]))
    rw [hbe, edgeEndpointCount_mk, edgeEndpointCount_mk]
    dsimp only [subsimplexEndpointCount]
    have hv : b.vertices = a.vertices := congrArg (fun u : Subsimplex n 3 1 ↦ u.vertices) hp
    have hs : oldSimplex14 s₀ (e.symm b.simplex) = a.simplex := congrArg Subsimplex.simplex hp
    refine Finset.sum_congr hv fun x hx ↦ ?_
    rw [show cornerDelta (pachner14Subdivide T s₀) b.simplex x (vE (some v)) =
      if e.symm b.simplex ≠ .inr x then cornerDelta T (oldSimplex14 s₀ (e.symm b.simplex)) x v
      else 0 from hcd_old b.simplex x v]
    have hne : e.symm b.simplex ≠ .inr x := fun h ↦ hnc ⟨x, h, hv.symm ▸ hx⟩
    simp [hne, hs]
  · obtain ⟨a, rfl⟩ := Quotient.exists_rep f
    obtain ⟨b, hnc, hp⟩ := pachner14_exists_avoiding_ctr14 s₀ le_rfl a
    have hnc' : ¬isCtr14 s₀ (e.symm b.simplex) b.vertices := hnc
    have hbe : eE (.inl (Quotient.mk (T.faceSetoid 1) a)) = Quotient.mk (T'.faceSetoid 1) b :=
      eE.symm.injective ((eE.symm_apply_apply _).trans (by
        change _ = toE1 b; simp [toE1, hnc', hp]))
    rw [hbe, edgeEndpointCount_mk]
    dsimp only [subsimplexEndpointCount]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [show cornerDelta (pachner14Subdivide T s₀) b.simplex x (vE none) =
      if e.symm b.simplex = .inr x then 1 else 0 from hcd_new b.simplex x]
    exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨x, h, hx⟩ hnc
  · rw [heE_spoke, edgeEndpointCount_mk]
    dsimp only [subsimplexEndpointCount, spoke14]
    rw [Finset.sum_pair (Fin.succAbove_ne i 0)]
    rw [show cornerDelta (pachner14Subdivide T s₀) (e (.inr (i.succAbove 0))) (i.succAbove 0)
        (vE (some v)) = _ from hcd_old _ _ _,
      show cornerDelta (pachner14Subdivide T s₀) (e (.inr (i.succAbove 0))) i
        (vE (some v)) = _ from hcd_old _ _ _]
    simp [Equiv.symm_apply_apply, oldSimplex14, Fin.succAbove_ne i 0]
  · rw [heE_spoke, edgeEndpointCount_mk]
    dsimp only [subsimplexEndpointCount, spoke14]
    rw [Finset.sum_pair (Fin.succAbove_ne i 0)]
    rw [show cornerDelta (pachner14Subdivide T s₀) (e (.inr (i.succAbove 0))) (i.succAbove 0)
        (vE none) = _ from hcd_new _ _,
      show cornerDelta (pachner14Subdivide T s₀) (e (.inr (i.succAbove 0))) i
        (vE none) = _ from hcd_new _ _]
    simp [Equiv.symm_apply_apply, Fin.succAbove_ne i 0]
  · rw [card_corner_eq_sum, ← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hcd (u : Idx14 n s₀) (i : Fin 4) : cornerDelta (pachner14Subdivide T s₀)
      (e u) i (vE none) = if u = .inr i then 1 else 0 := by
      simpa only [Equiv.symm_apply_apply] using hcd_new (e u) i
    simp_rw [hcd]
    have h1 : (∑ s : { s : Fin n // s ≠ s₀ }, ∑ i : Fin 4,
        if (Sum.inl s : Idx14 n s₀) = .inr i then 1 else 0) = 0 := by simp
    have h2 : (∑ k : Fin 4, ∑ i : Fin 4,
        if (Sum.inr k : Idx14 n s₀) = .inr i then 1 else 0) = 4 := by simp
    omega
  · let δ (s : Fin n) (i : Fin 4) : ℕ := cornerDelta T s i v
    rw [card_corner_eq_sum T', card_corner_eq_sum T, ← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hcd (u : Idx14 n s₀) (i : Fin 4) :
        cornerDelta T' (e u) i (vE (some v)) =
          if u ≠ .inr i then δ (oldSimplex14 s₀ u) i else 0 := by
      simpa only [Equiv.symm_apply_apply] using hcd_old (e u) i v
    simp_rw [hcd]
    have hT : (∑ s : Fin n, ∑ i : Fin 4, δ s i) =
        (∑ i : Fin 4, δ s₀ i) + ∑ s : { s : Fin n // s ≠ s₀ }, ∑ i : Fin 4, δ s.1 i :=
      Fintype.sum_eq_add_sum_subtype_ne (fun s ↦ ∑ i : Fin 4, δ s i) s₀
    have h4 : (∑ k : Fin 4, ∑ i : Fin 4, if k ≠ i then δ s₀ i else 0) =
        3 * ∑ i : Fin 4, δ s₀ i := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have : (Finset.univ.filter fun k : Fin 4 ↦ k ≠ i) = Finset.univ.erase i := by ext; simp
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, oldSimplex14, Sum.inr.injEq]
    change (∑ s : { s : Fin n // s ≠ s₀ }, ∑ i : Fin 4, δ s.1 i) + _ =
      (∑ s : Fin n, ∑ i : Fin 4, δ s i) + 2 * ∑ i : Fin 4, δ s₀ i
    rw [h4, hT]
    omega

/-- Exact $f$-vector transition `Δf = (1, 4, 6, 3)` for the gluing-level Pachner `1 → 4` move. -/
theorem pachner14Move_fVector {n : ℕ} (T : GeneralisedTriangulation n 3) (s₀ : Fin n)
    [T.IsFacetClosed] :
    let T' := pachner14Subdivide T s₀
    T'.faceNumber 0 = T.faceNumber 0 + 1 ∧ T'.faceNumber 1 = T.faceNumber 1 + 4 ∧
    T'.faceNumber 2 = T.faceNumber 2 + 6 ∧ T'.faceNumber 3 = T.faceNumber 3 + 3 := by
  have := pachner14Subdivide_isFacetClosed T s₀
  let T' := pachner14Subdivide T s₀
  obtain ⟨vE, eE, _⟩ := pachner14_transitions T s₀
  have hf3 : T'.faceNumber 3 = T.faceNumber 3 + 3 := by rw [T'.faceNumber_top, T.faceNumber_top]
  refine ⟨by rw [faceNumber_eq_card, ← Fintype.card_congr vE, Fintype.card_option]; rfl,
    by rw [faceNumber_eq_card, ← Fintype.card_congr eE, Fintype.card_sum, Fintype.card_fin]; rfl,
    by rw [threeDim_faceNumber_two_eq_two_mul_three T',
      threeDim_faceNumber_two_eq_two_mul_three T, hf3]; omega, hf3⟩

/-- The gluing-level Pachner `1 → 4` stellar subdivision preserves the Euler characteristic,
preserves `2 f₃ = f₂`, produces a `∂Δ³` vertex link of Euler characteristic `2` at the new
vertex, preserves `(∀ v, χ(lk v) = 2)`, and forces `χ(T') = 0` under sphere links. -/
theorem pachner14Move_preservesEuler_linkSphere {n : ℕ} (T : GeneralisedTriangulation n 3)
    (s₀ : Fin n) [T.IsFacetClosed] [T.IsFaceInjective] :
    let T' := pachner14Subdivide T s₀
    T'.eulerChar = T.eulerChar ∧ 2 * T'.faceNumber 3 = T'.faceNumber 2 ∧
    ((∀ v : T.Face 0, (T.vertexLink v).eulerChar = 2) ↔
      (∀ v' : T'.Face 0, (T'.vertexLink v').eulerChar = 2)) ∧
    ((∀ v : T.Face 0, (T.vertexLink v).eulerChar = 2) → T'.eulerChar = 0) := by
  have := pachner14Subdivide_isFacetClosed T s₀
  have := pachner14Subdivide_isFaceInjective T s₀
  let T' := pachner14Subdivide T s₀
  obtain ⟨vE, eE, hoo, hno, hon, hnn, hcn, hco⟩ := pachner14_transitions T s₀
  have hf := pachner14Move_fVector T s₀
  have hchi : T'.eulerChar = T.eulerChar := by
    rw [eulerChar_dim3 T', eulerChar_dim3 T, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2]
    push_cast
    ring
  have hlink_new : (T'.vertexLink (vE none)).eulerChar = 2 := by
    have hf0 : (T'.vertexLink (vE none)).faceNumber 0 = 4 := by
      rw [vertexLink_faceNumber_zero_eq_sum_edgeEndpointCount T',
        ← Equiv.sum_comp eE, Fintype.sum_sum_type]
      simp [T', hno, hnn]
    have hf2 := (T'.vertexLink (vE none)).faceNumber_top.trans hcn
    have := dim2_two_mul_faceNumber_one (T'.vertexLink (vE none))
    rw [eulerChar_dim2]
    omega
  have hlink_old (v : T.Face 0) :
      (T'.vertexLink (vE (some v))).eulerChar = (T.vertexLink v).eulerChar :=
    eulerChar_dim2_add_subdiv _ _ _ (by
      rw [vertexLink_faceNumber_zero_eq_sum_edgeEndpointCount T',
        vertexLink_faceNumber_zero_eq_sum_edgeEndpointCount T,
        ← Equiv.sum_comp eE, Fintype.sum_sum_type]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ ↦ hoo v e)
        (Finset.sum_congr rfl fun k _ ↦ hon v k))
      (by simpa [GeneralisedTriangulation.faceNumber_top] using hco v)
  refine ⟨hchi, (threeDim_faceNumber_two_eq_two_mul_three T').symm, ⟨fun h v' ↦ ?_, fun h v ↦ ?_⟩,
    fun hs ↦ hchi ▸ (threeDim_eulerChar_eq_zero_of_vertexLink_sphere T hs).1⟩
  · rw [← vE.apply_symm_apply v']
    cases vE.symm v' with
    | none => exact hlink_new
    | some _ => rw [hlink_old]; exact h _
  · rw [← hlink_old v]
    exact h _

private def powersetCardEquiv {m k : ℕ} :
    { σ : Finset (Fin m) // σ.card = k } ≃
      (Finset.powersetCard k (Finset.univ : Finset (Fin m))) :=
  ⟨fun σ ↦ ⟨σ.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, σ.2⟩⟩,
   fun σ ↦ ⟨σ.1, (Finset.mem_powersetCard.mp σ.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem card_finset_card_eq {m k : ℕ} :
    Fintype.card { σ : Finset (Fin m) // σ.card = k } = Nat.choose m k := by
  rw [Fintype.card_congr powersetCardEquiv, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

private theorem corner_card_of_vertEquiv {m : ℕ} {T : GeneralisedTriangulation m 3} {β : Type*}
    [DecidableEq β] (e : T.Face 0 ≃ β) (f : Fin m → Fin 4 → β)
    (hmk : ∀ s i v,
      (Quotient.mk (T.faceSetoid 0) ⟨s, {i}, Finset.card_singleton i⟩ : T.Face 0) = v ↔
        f s i = e v) (v : T.Face 0) :
    Fintype.card (T.Corner v) = ∑ p : Fin m × Fin 4, if f p.1 p.2 = e v then 1 else 0 := by
  classical
  rw [Finset.sum_boole (R := ℕ), Nat.cast_id, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun p ↦ hmk p.1 p.2 v)

/-- The canonical two-tetrahedron generalised triangulation of `S³`, gluing each facet `f` of
tetrahedron `0` to facet `f` of tetrahedron `1` via the identity permutation. -/
def twoTetSphereThree : GeneralisedTriangulation 2 3 where
  gluing s _ := some ⟨⟨1 - s.1, by omega⟩, Equiv.refl (Fin 4)⟩
  symm' s _ g hg := by
    rcases Option.some.inj hg with rfl
    simp [show (⟨1 - (1 - s.1), by omega⟩ : Fin 2) = s from Fin.ext (by dsimp; omega)]
  ne_self' s _ g hg := by
    rcases Option.some.inj hg with rfl
    intro h
    have h0 := congrArg (fun p : Fin 2 × Fin 4 ↦ p.1.1) h
    dsimp only at h0
    omega

/-- Explicit facet gluing formula for `twoTetSphereThree`. -/
@[simp] theorem twoTetSphereThree_gluing (s : Fin 2) (f : Fin 4) :
    twoTetSphereThree.gluing s f = some ⟨⟨1 - s.1, by omega⟩, Equiv.refl (Fin 4)⟩ := by
  unfold twoTetSphereThree
  rfl

/-- `twoTetSphereThree` is facet-closed. -/
theorem twoTetSphereThree_isFacetClosed : twoTetSphereThree.IsFacetClosed :=
  (GeneralisedTriangulation.isFacetClosed_iff _).mpr fun _ _ ↦ rfl

/-- `twoTetSphereThree` is face-injective. -/
theorem twoTetSphereThree_isFaceInjective : twoTetSphereThree.IsFaceInjective :=
  (GeneralisedTriangulation.isFaceInjective_iff _).mpr fun _ _ _ _ _ _ hrel ↦
    eqvGen_map (f := OrderedSubsimplex.vertices) (fun _ _ ⟨_, _, hg, _, h⟩ ↦ by
      rcases Option.some.inj hg with rfl
      subst h
      ext
      rfl) hrel

private noncomputable def twoTetFaceEquiv {k : ℕ} (hk : k < 3) :
    twoTetSphereThree.Face k ≃ { σ : Finset (Fin 4) // σ.card = k + 1 } :=
  faceEquivOfSection twoTetSphereThree (fun a ↦ ⟨a.vertices, a.card_eq⟩) (fun σ ↦ ⟨0, σ.1, σ.2⟩)
    (by rintro a b ⟨_, _, hg, _, rfl⟩; rcases Option.some.inj hg with rfl; ext; simp)
    (fun _ ↦ rfl) fun ⟨s, vs, hc⟩ ↦ by
      fin_cases s
      · exact .refl _
      · obtain ⟨f₁, hf₁⟩ : ∃ f₁ : Fin 4, f₁ ∉ vs := by
          by_contra h
          push Not at h
          rw [Finset.eq_univ_iff_forall.mpr h, Finset.card_univ, Fintype.card_fin] at hc
          omega
        exact .rel _ _ ⟨f₁, ⟨0, Equiv.refl _⟩, rfl, hf₁, by ext <;> simp⟩

private noncomputable def twoTetVertEquiv : twoTetSphereThree.Face 0 ≃ Fin 4 :=
  (twoTetFaceEquiv (k := 0) (by omega)).trans singletonEquiv

private theorem twoTet_mk0_eq_iff (s : Fin 2) (i : Fin 4) (v : twoTetSphereThree.Face 0) :
    (Quotient.mk (twoTetSphereThree.faceSetoid 0) ⟨s, {i}, Finset.card_singleton i⟩ :
      twoTetSphereThree.Face 0) = v ↔ i = twoTetVertEquiv v :=
  ⟨fun h ↦ h ▸ (singletonEquiv.right_inv i).symm,
    fun h ↦ twoTetVertEquiv.injective ((singletonEquiv.right_inv i).trans h)⟩

private theorem twoTet_edgeEndpoint (v : twoTetSphereThree.Face 0) (e : twoTetSphereThree.Face 1) :
    edgeEndpointCount twoTetSphereThree v e =
      if twoTetVertEquiv v ∈ (twoTetFaceEquiv (k := 1) (by omega) e).1 then 1 else 0 := by
  classical
  obtain ⟨a, rfl⟩ := Quotient.exists_rep e
  simp only [edgeEndpointCount_mk, subsimplexEndpointCount, cornerDelta_eq_ite, twoTet_mk0_eq_iff]
  change (∑ i ∈ a.vertices, if i = twoTetVertEquiv v then 1 else 0) =
    if twoTetVertEquiv v ∈ a.vertices then 1 else 0
  simp

private theorem twoTet_corner_card (v : twoTetSphereThree.Face 0) :
    Fintype.card (twoTetSphereThree.Corner v) = 2 := by
  rw [corner_card_of_vertEquiv twoTetVertEquiv (fun _ i ↦ i) twoTet_mk0_eq_iff]
  generalize twoTetVertEquiv v = u
  fin_cases u <;> decide

/-- Exact $f$-vector `(4, 6, 4, 2)` and vanishing Euler characteristic of `twoTetSphereThree`. -/
theorem twoTetSphereThree_fVector_and_eulerChar :
    twoTetSphereThree.faceNumber 0 = 4 ∧ twoTetSphereThree.faceNumber 1 = 6 ∧
    twoTetSphereThree.faceNumber 2 = 4 ∧ twoTetSphereThree.faceNumber 3 = 2 ∧
    twoTetSphereThree.eulerChar = 0 := by
  have hc (k) (hk : k < 3) : twoTetSphereThree.faceNumber k = Nat.choose 4 (k + 1) := by
    rw [faceNumber_eq_card, Fintype.card_congr (twoTetFaceEquiv hk), card_finset_card_eq]
  refine ⟨hc 0 (by omega), hc 1 (by omega), hc 2 (by omega), twoTetSphereThree.faceNumber_top, ?_⟩
  rw [eulerChar_dim3, hc 0 (by omega), hc 1 (by omega), hc 2 (by omega),
    twoTetSphereThree.faceNumber_top]
  rfl

/-- Every vertex link of `twoTetSphereThree` is a two-triangle `2`-sphere (`χ = 2`). -/
theorem twoTetSphereThree_vertexLink_eulerChar (v : twoTetSphereThree.Face 0) :
    (twoTetSphereThree.vertexLink v).eulerChar = 2 := by
  have := twoTetSphereThree_isFacetClosed
  have := twoTetSphereThree_isFaceInjective
  have hf2 : (twoTetSphereThree.vertexLink v).faceNumber 2 = 2 := by
    rw [(twoTetSphereThree.vertexLink v).faceNumber_top]
    exact twoTet_corner_card v
  have hf1 := dim2_two_mul_faceNumber_one (twoTetSphereThree.vertexLink v)
  have hf0 : (twoTetSphereThree.vertexLink v).faceNumber 0 = 3 := by
    rw [vertexLink_faceNumber_zero_eq_sum_edgeEndpointCount twoTetSphereThree v,
      ← Equiv.sum_comp (twoTetFaceEquiv (k := 1) (by omega)).symm]
    simp_rw [twoTet_edgeEndpoint, Equiv.apply_symm_apply]
    generalize twoTetVertEquiv v = u
    rw [← Equiv.sum_comp (powersetCardEquiv (m := 4) (k := 2)).symm]
    change (∑ s : Finset.powersetCard 2 (Finset.univ : Finset (Fin 4)),
      if u ∈ s.1 then 1 else 0) = 3
    rw [Finset.sum_coe_sort (Finset.powersetCard 2 (Finset.univ : Finset (Fin 4)))
      (fun s ↦ if u ∈ s then 1 else 0)]
    fin_cases u <;> decide
  rw [eulerChar_dim2]
  omega

/-- Five-tetrahedron triangulation of `S³` obtained from `twoTetSphereThree` by applying the
gluing-level Pachner `1 → 4` stellar subdivision to tetrahedron `1`. -/
noncomputable def fiveTetSphereThree : GeneralisedTriangulation 5 3 :=
  pachner14Subdivide twoTetSphereThree 1

/-- `fiveTetSphereThree` is facet-closed. -/
theorem fiveTetSphereThree_isFacetClosed : fiveTetSphereThree.IsFacetClosed :=
  have := twoTetSphereThree_isFacetClosed
  pachner14Subdivide_isFacetClosed twoTetSphereThree 1

/-- `fiveTetSphereThree` is face-injective. -/
theorem fiveTetSphereThree_isFaceInjective : fiveTetSphereThree.IsFaceInjective :=
  have := twoTetSphereThree_isFaceInjective
  pachner14Subdivide_isFaceInjective twoTetSphereThree 1

/-- `fiveTetSphereThree` has vanishing Euler characteristic and sphere vertex links. -/
theorem fiveTetSphereThree_euler_and_links :
    fiveTetSphereThree.eulerChar = 0 ∧
    ∀ v : fiveTetSphereThree.Face 0, (fiveTetSphereThree.vertexLink v).eulerChar = 2 := by
  have := twoTetSphereThree_isFacetClosed
  have := twoTetSphereThree_isFaceInjective
  have h := pachner14Move_preservesEuler_linkSphere twoTetSphereThree 1
  exact ⟨h.2.2.2 twoTetSphereThree_vertexLink_eulerChar,
    h.2.2.1.mp twoTetSphereThree_vertexLink_eulerChar⟩

end PachnerMoves

end PaperLib.LowDimTopology.Triangulation
