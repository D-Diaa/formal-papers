/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.StarComb
public import PaperLib.Combinatorics.SimpleGraph.Tangle.Compactification
public import PaperLib.Combinatorics.SimpleGraph.ReflHomotopy.Basic

/-!
# Dispersed Sets and Strongly Proper Reflexive Graph Homomorphisms

This module develops *dispersed* vertex sets in arbitrary simple graphs and *strongly proper*
reflexive graph homomorphisms, together with the continuous functorial map induced on
Halin--Diestel end spaces `SimpleGraph.GraphEnd`.

A vertex set `U : Set V` is *dispersed* in `G : SimpleGraph V` (`SimpleGraph.IsAdherenceDispersed`)
if no ray of `G` adheres to `U`, equivalently if every ray can be separated from `U` by a finite
vertex set. A reflexive homomorphism `φ : G →ᵣ H` is *strongly proper*
(`SimpleGraph.ReflHom.IsStronglyProper`) if every point fiber `φ ⁻¹' {w}` is dispersed in `G`.
Strongly proper maps pull back dispersed sets to dispersed sets, are closed under composition,
map every ray image onto a unique adhering end, and induce a continuous map
`SimpleGraph.ReflHom.mapEnd : G.GraphEnd → H.GraphEnd`.

## Main declarations

* Dispersed sets: `SimpleGraph.IsAdherenceDispersed`, `SimpleGraph.isAdherenceDispersed_def`,
  `SimpleGraph.isAdherenceDispersed_iff`,
  `SimpleGraph.isAdherenceDispersed_iff_forall_exists_disjoint_endComponent`,
  `SimpleGraph.IsAdherenceDispersed.subset`, `SimpleGraph.IsAdherenceDispersed.union`,
  `SimpleGraph.IsAdherenceDispersed.biUnion_finset`, `SimpleGraph.IsAdherenceDispersed.of_finite`,
  `SimpleGraph.IsAdherenceDispersed.finite_inter_ray`.
* Strongly proper maps: `SimpleGraph.ReflHom.IsStronglyProper`,
  `SimpleGraph.ReflHom.isStronglyProper_def`, `SimpleGraph.ReflHom.isStronglyProper_iff`,
  `SimpleGraph.ReflHom.IsStronglyProper.id`, `SimpleGraph.ReflHom.IsStronglyProper.of_injective`,
  `SimpleGraph.ReflHom.IsStronglyProper.of_finite_preimage`,
  `SimpleGraph.ReflHom.IsStronglyProper.preimage_adherenceDispersed`,
  `SimpleGraph.ReflHom.IsStronglyProper.comp`.
* Walk and end functoriality: `SimpleGraph.ReflHom.mapWalk`,
  `SimpleGraph.ReflHom.support_mapWalk_subset`, `SimpleGraph.ReflHom.exists_ray_image`,
  `SimpleGraph.ReflHom.ray_adheresTo_image_of_map_ray`,
  `SimpleGraph.ReflHom.rayEquiv_image_of_rayEquiv`, `SimpleGraph.ReflHom.mapEnd`,
  `SimpleGraph.ReflHom.mapEnd_toEnd`, `SimpleGraph.ReflHom.mapEnd_id`,
  `SimpleGraph.ReflHom.mapEnd_comp`, `SimpleGraph.ReflHom.continuous_mapEnd`,
  `SimpleGraph.ReflHom.continuousMapEnd`.
* Concrete witnesses: `SimpleGraph.natRayGraphShift`,
  `SimpleGraph.isStronglyProper_natRayGraph_shift`, `SimpleGraph.not_isStronglyProper_const`.

All results are proved under the standard Lean axioms.
-/

public section

universe u v w

namespace SimpleGraph

open SimpleGraph
open scoped PaperLib.SimpleGraph

/-! ### 1. Dispersed Vertex Sets -/

section Dispersed

variable {V : Type u}

/-- Every vertex on a walk starting in `C` and avoiding `K` belongs to `C`. -/
private lemma walk_mem_componentCompl {G : SimpleGraph V} {K : Set V}
    {C : G.ComponentCompl K} {u v : V} (p : G.Walk u v) (hu : u ∈ C)
    (hp : ∀ x ∈ p.support, x ∉ K) : ∀ x ∈ p.support, x ∈ C := by
  induction p with
  | nil => intro x hx; rw [Walk.support_nil, List.mem_singleton] at hx; exact hx ▸ hu
  | @cons a b _ hadj q ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hu
    · exact ih (ComponentCompl.mem_of_adj a b hu
        (hp b (List.mem_cons_of_mem _ q.start_mem_support)) hadj)
        (fun y hy ↦ hp y (List.mem_cons_of_mem _ hy)) x hx'

/-- Walking outside `K` preserves membership in a component `C` of `G - K`. -/
private lemma walk_end_mem_componentCompl {G : SimpleGraph V} {K : Set V}
    {C : G.ComponentCompl K} {u v : V} (p : G.Walk u v) (hu : u ∈ C)
    (hp : ∀ x ∈ p.support, x ∉ K) : v ∈ C :=
  walk_mem_componentCompl p hu hp v p.end_mem_support

/-- Enlarging a finite separator shrinks a ray's end-component. -/
private lemma ray_endComponent_subset_of_subset {G : SimpleGraph V} (r : G.Ray)
    {K₁ K₂ : Set V} (hK₁ : K₁.Finite) (hK₂ : K₂.Finite) (hsub : K₁ ⊆ K₂) :
    (r.endComponent hK₂ : Set V) ⊆ (r.endComponent hK₁ : Set V) := by
  intro x hx
  obtain ⟨N₁, hN₁⟩ := r.eventually_mem_endComponent hK₁
  obtain ⟨N₂, hN₂⟩ := r.eventually_mem_endComponent hK₂
  let N := max N₁ N₂
  obtain ⟨hxK₂, hxeq⟩ := hx
  obtain ⟨hrK₂, hreq⟩ := hN₂ N (le_max_right _ _)
  have hhom := congrArg (fun C : G.ComponentCompl K₂ ↦ C.hom hsub) (hxeq.trans hreq.symm)
  rw [ComponentCompl.hom_mk, ComponentCompl.hom_mk] at hhom
  exact ⟨Set.notMem_subset hsub hxK₂, hhom.trans (hN₁ N (le_max_left _ _)).2⟩

/-- Two vertices in the same component of `G - K` are joined by a walk whose support lies
entirely inside that component. -/
private lemma exists_walk_in_componentCompl {G : SimpleGraph V} {K : Set V}
    {C : G.ComponentCompl K} {u v : V} (hu : u ∈ C) (hv : v ∈ C) :
    ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∈ C := by
  obtain ⟨huK, hueq⟩ := hu
  obtain ⟨hvK, hveq⟩ := hv
  obtain ⟨q⟩ := ConnectedComponent.exact (hueq.trans hveq.symm)
  let p : G.Walk u v := q.map (Embedding.induce Kᶜ).toHom
  refine ⟨p, walk_mem_componentCompl p ⟨huK, hueq⟩ fun y hy ↦ ?_⟩
  rw [show p.support = q.support.map (Embedding.induce Kᶜ).toHom from
    Walk.support_map _ q, List.mem_map] at hy
  obtain ⟨⟨z, hz⟩, _, rfl⟩ := hy
  exact hz

/-- A vertex set `U : Set V` is *dispersed* in `G` if no ray of `G` adheres to `U`. -/
def IsAdherenceDispersed (G : SimpleGraph V) (U : Set V) : Prop :=
  ∀ r : G.Ray, ¬ r.AdheresTo U

/-- Definitional unfolding of `SimpleGraph.IsAdherenceDispersed`. -/
lemma isAdherenceDispersed_def (G : SimpleGraph V) (U : Set V) :
    G.IsAdherenceDispersed U = ∀ r : G.Ray, ¬ r.AdheresTo U := by rfl

/-- Characterization of `SimpleGraph.IsAdherenceDispersed`. -/
@[simp, grind =] lemma isAdherenceDispersed_iff {G : SimpleGraph V} {U : Set V} :
    G.IsAdherenceDispersed U ↔ ∀ r : G.Ray, ¬ r.AdheresTo U := Iff.rfl

/-- A set `U` is dispersed in `G` iff every ray can be separated from `U` by a finite vertex
set. -/
theorem isAdherenceDispersed_iff_forall_exists_disjoint_endComponent {G : SimpleGraph V} {U : Set V}
    :
    G.IsAdherenceDispersed U ↔
      ∀ r : G.Ray, ∃ K : Finset V, Disjoint U (r.endComponent K.finite_toSet : Set V) := by
  simp only [isAdherenceDispersed_iff, Ray.adheresTo_iff_forall_endComponent_nonempty, not_forall,
    Set.not_nonempty_iff_eq_empty, Set.disjoint_iff_inter_eq_empty]

/-- Subsets of dispersed sets are dispersed. -/
theorem IsAdherenceDispersed.subset {G : SimpleGraph V} {U₁ U₂ : Set V}
    (h : G.IsAdherenceDispersed U₂)
    (hsub : U₁ ⊆ U₂) : G.IsAdherenceDispersed U₁ :=
  fun r hr ↦ h r (Ray.adheresTo_mono hsub hr)

/-- Every finite vertex set is dispersed. -/
theorem IsAdherenceDispersed.of_finite {G : SimpleGraph V} {U : Set V} (hU : U.Finite) :
    G.IsAdherenceDispersed U := by
  intro r hr
  rw [Ray.adheresTo_iff] at hr
  obtain ⟨c, _, htip⟩ := hr
  exact c.infinite_range_tip (hU.subset (by rintro _ ⟨n, rfl⟩; exact htip n))

/-- The union of two dispersed sets is dispersed. -/
theorem IsAdherenceDispersed.union {G : SimpleGraph V} {U₁ U₂ : Set V}
    (h₁ : G.IsAdherenceDispersed U₁)
    (h₂ : G.IsAdherenceDispersed U₂) : G.IsAdherenceDispersed (U₁ ∪ U₂) := by
  classical
  rw [isAdherenceDispersed_iff_forall_exists_disjoint_endComponent] at h₁ h₂ ⊢
  intro r
  obtain ⟨K₁, hK₁⟩ := h₁ r
  obtain ⟨K₂, hK₂⟩ := h₂ r
  refine ⟨K₁ ∪ K₂, Set.disjoint_union_left.mpr ⟨?_, ?_⟩⟩
  · exact hK₁.mono_right (ray_endComponent_subset_of_subset r K₁.finite_toSet
      (K₁ ∪ K₂).finite_toSet (by simp))
  · exact hK₂.mono_right (ray_endComponent_subset_of_subset r K₂.finite_toSet
      (K₁ ∪ K₂).finite_toSet (by simp))

/-- Any finite union of dispersed sets is dispersed. -/
theorem IsAdherenceDispersed.biUnion_finset {α : Type*} {G : SimpleGraph V} {s : Finset α}
    {f : α → Set V} (hf : ∀ a ∈ s, G.IsAdherenceDispersed (f a)) :
    G.IsAdherenceDispersed (⋃ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hEmpty : (⋃ a ∈ (∅ : Finset α), f a) = ∅ := by simp
    rw [hEmpty]
    exact IsAdherenceDispersed.of_finite Set.finite_empty
  | @insert a s ha ih =>
    have hEq : (⋃ x ∈ insert a s, f x) = f a ∪ ⋃ x ∈ s, f x := by ext v; simp
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- Every dispersed set meets the range of any ray in only finitely many vertices. -/
theorem IsAdherenceDispersed.finite_inter_ray {G : SimpleGraph V} {U : Set V}
    (hU : G.IsAdherenceDispersed U)
    (r : G.Ray) : (U ∩ Set.range r.1).Finite := by
  obtain ⟨K, hK⟩ := isAdherenceDispersed_iff_forall_exists_disjoint_endComponent.mp hU r
  obtain ⟨N, hN⟩ := r.eventually_mem_endComponent K.finite_toSet
  refine ((Set.finite_Iio N).image r.1).subset ?_
  rintro v ⟨hvU, n, rfl⟩
  refine ⟨n, ?_, rfl⟩
  by_contra hlt
  exact Set.disjoint_left.mp hK hvU (hN n (le_of_not_gt hlt))

end Dispersed

/-! ### 2. Strongly Proper Reflexive Graph Homomorphisms -/

section StronglyProper

variable {V : Type u} {W : Type v} {Z : Type w}

/-- A reflexive homomorphism `φ : G →ᵣ H` is *strongly proper* if every point fiber `φ ⁻¹' {w}`
is dispersed in `G`. -/
def ReflHom.IsStronglyProper {G : SimpleGraph V} {H : SimpleGraph W} (φ : G →ᵣ H) : Prop :=
  ∀ w : W, G.IsAdherenceDispersed (φ ⁻¹' {w})

/-- Definitional unfolding of `SimpleGraph.ReflHom.IsStronglyProper`. -/
lemma ReflHom.isStronglyProper_def {G : SimpleGraph V} {H : SimpleGraph W} (φ : G →ᵣ H) :
    ReflHom.IsStronglyProper φ = ∀ w : W, G.IsAdherenceDispersed (φ ⁻¹' {w}) := by rfl

/-- Characterization of `SimpleGraph.ReflHom.IsStronglyProper`. -/
@[simp, grind =] lemma ReflHom.isStronglyProper_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {φ : G →ᵣ H} :
    ReflHom.IsStronglyProper φ ↔ ∀ w : W, G.IsAdherenceDispersed (φ ⁻¹' {w}) := Iff.rfl

/-- Any reflexive homomorphism with finite point fibers is strongly proper. -/
theorem ReflHom.IsStronglyProper.of_finite_preimage {G : SimpleGraph V} {H : SimpleGraph W}
    {φ : G →ᵣ H} (hφ : ∀ w : W, (φ ⁻¹' {w}).Finite) : ReflHom.IsStronglyProper φ :=
  fun w ↦ IsAdherenceDispersed.of_finite (hφ w)

/-- Every injective reflexive homomorphism is strongly proper. -/
theorem ReflHom.IsStronglyProper.of_injective {G : SimpleGraph V} {H : SimpleGraph W}
    {φ : G →ᵣ H} (hφ : Function.Injective φ) : ReflHom.IsStronglyProper φ :=
  of_finite_preimage fun w ↦ (Set.finite_singleton w).preimage hφ.injOn

/-- The identity reflexive homomorphism is strongly proper. -/
theorem ReflHom.IsStronglyProper.id (G : SimpleGraph V) :
    ReflHom.IsStronglyProper (PaperLib.SimpleGraph.ReflHom.id : G →ᵣ G) :=
  of_injective Function.injective_id

/-! ### 3. Walk Mapping along Reflexive Homomorphisms -/

/-- Push a walk in `G` forward along a reflexive homomorphism `φ : G →ᵣ H`, collapsing steps
whose endpoints map to the same vertex. -/
noncomputable def ReflHom.mapWalk {G : SimpleGraph V} {H : SimpleGraph W} (φ : G →ᵣ H) :
    ∀ {u v : V}, G.Walk u v → H.Walk (φ u) (φ v)
  | _, _, .nil => .nil
  | a, _, .cons (v := c) hadj q =>
      have := Classical.propDecidable (φ a = φ c)
      if h : φ a = φ c then
        (ReflHom.mapWalk φ q).copy h.symm rfl
      else
        .cons ((adjOrEq_iff.mp (φ.map_adjOrEq (adjOrEq_iff.mpr (Or.inl hadj)))).resolve_right h)
          (ReflHom.mapWalk φ q)

/-- Mapping the empty walk yields the empty walk. -/
@[simp, grind =] lemma ReflHom.mapWalk_nil {G : SimpleGraph V} {H : SimpleGraph W} (φ : G →ᵣ H)
    (u : V) : ReflHom.mapWalk φ (Walk.nil : G.Walk u u) = Walk.nil := by rfl

/-- Every vertex in the support of `φ.mapWalk p` is the image under `φ` of a vertex in the
support of `p`. -/
theorem ReflHom.support_mapWalk_subset {G : SimpleGraph V} {H : SimpleGraph W} (φ : G →ᵣ H)
    {u v : V} (p : G.Walk u v) :
    ∀ w ∈ (ReflHom.mapWalk φ p).support, ∃ x ∈ p.support, φ x = w := by
  classical
  induction p with
  | nil =>
    intro w hw
    simp only [ReflHom.mapWalk_nil, Walk.support_nil, List.mem_singleton] at hw
    exact ⟨_, Walk.start_mem_support _, hw.symm⟩
  | @cons a c b hadj q ih =>
    intro w hw
    dsimp only [ReflHom.mapWalk] at hw
    split_ifs at hw with h
    · rw [Walk.support_copy] at hw
      obtain ⟨x, hx, rfl⟩ := ih w hw
      exact ⟨x, List.mem_cons_of_mem _ hx, rfl⟩
    · rw [Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact ⟨a, Walk.start_mem_support _, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := ih w hw'
        exact ⟨x, List.mem_cons_of_mem _ hx, rfl⟩

/-! ### 4. Ray Images and Adherence Uniqueness -/

/-- The preimage of any finite vertex set under a strongly proper reflexive homomorphism is
dispersed. -/
private lemma preimage_finset_dispersed {G : SimpleGraph V} {H : SimpleGraph W} {φ : G →ᵣ H}
    (hφ : ReflHom.IsStronglyProper φ) (F : Finset W) :
    G.IsAdherenceDispersed (φ ⁻¹' (F : Set W)) := by
  have hEq : φ ⁻¹' (F : Set W) = ⋃ w ∈ F, φ ⁻¹' {w} := by ext x; simp
  rw [hEq]
  exact IsAdherenceDispersed.biUnion_finset fun w _ ↦ hφ w

/-- A strongly proper image of a ray contains the vertex set of a ray in `H`. -/
theorem ReflHom.exists_ray_image {G : SimpleGraph V} {H : SimpleGraph W} {φ : G →ᵣ H}
    (hφ : ReflHom.IsStronglyProper φ) (r : G.Ray) :
    ∃ s : H.Ray, Set.range s.1 ⊆ Set.range (φ ∘ r.1) := by
  classical
  let R := Set.range (φ ∘ r.1)
  let S : SimpleGraph R :=
    { Adj x y := x.1 ≠ y.1 ∧
        ∃ n : ℕ, (x.1 = φ (r.1 n) ∧ y.1 = φ (r.1 (n + 1))) ∨
          (y.1 = φ (r.1 n) ∧ x.1 = φ (r.1 (n + 1)))
      symm := ⟨fun _ _ ⟨hne, n, hn⟩ ↦ ⟨hne.symm, n, hn.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hS_sub : ∀ {x y : R}, S.Adj x y → H.Adj x.1 y.1 := by
    intro x y ⟨hne, n, hn⟩
    have hadj := adjOrEq_iff.mp (φ.map_adjOrEq (adjOrEq_iff.mpr (Or.inl (r.adj n))))
    rcases hn with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · rw [hx, hy] at hne ⊢; exact hadj.resolve_right hne
    · rw [hx, hy] at hne ⊢; exact (hadj.resolve_right hne.symm).symm
  have hS_reach0 : ∀ n : ℕ, S.Reachable ⟨φ (r.1 0), 0, rfl⟩ ⟨φ (r.1 n), n, rfl⟩ := by
    intro n
    induction n with
    | zero => exact Reachable.refl _
    | succ n ih =>
      by_cases heq : φ (r.1 n) = φ (r.1 (n + 1))
      · have hsub : (⟨φ (r.1 n), n, rfl⟩ : R) = ⟨φ (r.1 (n + 1)), n + 1, rfl⟩ :=
          Subtype.ext heq
        exact hsub ▸ ih
      · exact ih.trans (Adj.reachable ⟨heq, n, Or.inl ⟨rfl, rfl⟩⟩)
  have hS_conn : S.Connected :=
    { preconnected := fun x y ↦ by
        obtain ⟨m, hm⟩ := x.2
        obtain ⟨n, hn⟩ := y.2
        rw [(Subtype.ext hm.symm : x = ⟨φ (r.1 m), m, rfl⟩),
          (Subtype.ext hn.symm : y = ⟨φ (r.1 n), n, rfl⟩)]
        exact (hS_reach0 m).symm.trans (hS_reach0 n)
      nonempty := ⟨⟨φ (r.1 0), 0, rfl⟩⟩ }
  have hR_inf : R.Infinite := by
    intro hfin
    have hcover : Set.range r.1 ⊆ ⋃ w ∈ R, (φ ⁻¹' {w} ∩ Set.range r.1) := by
      rintro _ ⟨n, rfl⟩; exact Set.mem_biUnion ⟨n, rfl⟩ ⟨rfl, n, rfl⟩
    exact Set.infinite_range_of_injective r.injective
      ((hfin.biUnion fun w _ ↦ (hφ w).finite_inter_ray r).subset hcover)
  have hR_inst : Infinite R := Set.infinite_coe_iff.mpr hR_inf
  have hS_locfin : ∀ x : R, (S.neighborSet x).Finite := by
    intro x
    let I : Set ℕ := {n : ℕ | φ (r.1 n) = x.1}
    have hI_fin : I.Finite := by
      have hsub : r.1 '' I ⊆ (φ ⁻¹' {x.1}) ∩ Set.range r.1 := by
        rintro _ ⟨n, hn, rfl⟩; exact ⟨hn, n, rfl⟩
      exact (((hφ x.1).finite_inter_ray r).subset hsub).of_finite_image r.injective.injOn
    have hnb_sub : Subtype.val '' S.neighborSet x ⊆
        (fun n ↦ φ (r.1 (n + 1))) '' I ∪ (fun n ↦ φ (r.1 (n - 1))) '' I := by
      rintro _ ⟨y, ⟨_, n, hn⟩, rfl⟩
      rcases hn with ⟨hx, hy⟩ | ⟨hy, hx⟩
      · exact Or.inl ⟨n, hx.symm, hy.symm⟩
      · exact Or.inr ⟨n + 1, hx.symm, by simp [hy]⟩
    exact (((hI_fin.image _).union (hI_fin.image _)).subset hnb_sub).of_finite_image
      Subtype.val_injective.injOn
  rcases hS_conn.exists_infinite_neighborSet_or_exists_isRay with ⟨x, hx⟩ | ⟨t, ht⟩
  · exact False.elim (hx (hS_locfin x))
  · refine ⟨⟨fun n ↦ (t n).1, Subtype.val_injective.comp ht.1, fun n ↦ hS_sub (ht.2 n)⟩, ?_⟩
    rintro _ ⟨n, rfl⟩; exact (t n).2

/-- Pick an index `m` along a ray `s` inside `φ(r)` whose vertex lies in `s.endComponent hK` and
equals `φ (r.1 n)` for some `n ≥ N`. -/
private lemma exists_mem_endComponent_image_tail {G : SimpleGraph V} {H : SimpleGraph W}
    {φ : G →ᵣ H} {r : G.Ray} {s : H.Ray} (hs : Set.range s.1 ⊆ Set.range (φ ∘ r.1))
    {K : Set W} (hK : K.Finite) (N : ℕ) :
    ∃ m n : ℕ, N ≤ n ∧ s.1 m ∈ s.endComponent hK ∧ s.1 m = φ (r.1 n) := by
  classical
  let B : Finset W := (Finset.range N).image (fun k ↦ φ (r.1 k))
  obtain ⟨M₁, hM₁⟩ := s.eventually_mem_endComponent hK
  obtain ⟨M₂, hM₂⟩ := s.eventually_notMem_of_finite B.finite_toSet
  let m := max M₁ M₂
  obtain ⟨n, hn⟩ := hs ⟨m, rfl⟩
  have hge : N ≤ n := by
    by_contra hlt
    apply hM₂ m (le_max_right _ _)
    simp only [B, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨n, lt_of_not_ge hlt, hn⟩
  exact ⟨m, n, hge, hM₁ m (le_max_left _ _), hn.symm⟩

/-- Every ray `s` adhering to `φ(r)` is end-equivalent to any ray `s₀` contained in `φ(r)`. -/
theorem ReflHom.ray_adheresTo_image_of_map_ray {G : SimpleGraph V} {H : SimpleGraph W}
    {φ : G →ᵣ H} (hφ : ReflHom.IsStronglyProper φ) {r : G.Ray} {s s₀ : H.Ray}
    (hs : s.AdheresTo (Set.range (φ ∘ r.1))) (hs₀ : Set.range s₀.1 ⊆ Set.range (φ ∘ r.1)) :
    H.RayEquiv s s₀ := by
  classical
  intro K hK
  have hdisp : G.IsAdherenceDispersed (φ ⁻¹' K) := by
    have hEq : K = (hK.toFinset : Set W) := (Set.Finite.coe_toFinset hK).symm
    rw [hEq]; exact preimage_finset_dispersed hφ hK.toFinset
  have hbad : {n : ℕ | φ (r.1 n) ∈ K}.Finite := by
    have hsub : r.1 '' {n : ℕ | φ (r.1 n) ∈ K} ⊆ (φ ⁻¹' K) ∩ Set.range r.1 := by
      rintro _ ⟨n, hn, rfl⟩; exact ⟨hn, n, rfl⟩
    exact ((hdisp.finite_inter_ray r).subset hsub).of_finite_image r.injective.injOn
  obtain ⟨N₀, hN₀⟩ := hbad.bddAbove
  let N := N₀ + 1
  have hN : ∀ n ≥ N, φ (r.1 n) ∉ K := fun n hn hmem ↦ by have := hN₀ hmem; omega
  let C₀ : H.ComponentCompl K := H.componentComplMk (hN N le_rfl)
  have htail_C₀ : ∀ n ≥ N, φ (r.1 n) ∈ C₀ := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction d with
    | zero => exact H.componentComplMk_mem (hN N le_rfl)
    | succ d ih =>
      have hprev := ih (Nat.le_add_right N d)
      rcases adjOrEq_iff.mp (φ.map_adjOrEq (adjOrEq_iff.mpr (Or.inl (r.adj (N + d))))) with
        hadj | heq
      · exact ComponentCompl.mem_of_adj _ _ hprev (hN _ (by omega)) hadj
      · exact heq ▸ hprev
  obtain ⟨m₀, n₀, hn₀_ge, hm₀_comp, hm₀_eq⟩ := exists_mem_endComponent_image_tail hs₀ hK N
  have hs₀_eq : s₀.endComponent hK = C₀ :=
    hm₀_comp.2.symm.trans (hm₀_eq ▸ htail_C₀ n₀ hn₀_ge).2
  let F' : Finset W := hK.toFinset ∪ (Finset.range N).image (fun k ↦ φ (r.1 k))
  obtain ⟨w, ⟨n, rfl⟩, hwF'⟩ := (Ray.adheresTo_iff_forall_endComponent_nonempty.mp hs) F'
  have hn_ge : N ≤ n := by
    by_contra hlt
    apply hwF'.1
    simp only [F', Finset.coe_union, Finset.coe_image, Finset.coe_range, Set.mem_union,
      Set.mem_image, Set.mem_Iio]
    exact Or.inr ⟨n, lt_of_not_ge hlt, rfl⟩
  have hKsub : K ⊆ (F' : Set W) := fun z hz ↦ by
    simp only [F', Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_union]; exact Or.inl hz
  have hw_s : φ (r.1 n) ∈ s.endComponent hK :=
    ray_endComponent_subset_of_subset s hK F'.finite_toSet hKsub hwF'
  exact (hw_s.2.symm.trans (htail_C₀ n hn_ge).2).trans hs₀_eq.symm

/-- Core separation transfer lemma: if `X` separates `r₁` from `φ ⁻¹' K` and `r₂` shares the
same end-component of `G - X`, then any rays `s₁ ⊆ φ(r₁)` and `s₂ ⊆ φ(r₂)` share the same
end-component of `H - K`. -/
private lemma endComponent_image_eq_of_endComponent_eq {G : SimpleGraph V} {H : SimpleGraph W}
    {φ : G →ᵣ H} {r₁ r₂ : G.Ray} {s₁ s₂ : H.Ray}
    (hs₁ : Set.range s₁.1 ⊆ Set.range (φ ∘ r₁.1))
    (hs₂ : Set.range s₂.1 ⊆ Set.range (φ ∘ r₂.1))
    {K : Set W} (hK : K.Finite) {X : Finset V}
    (hdisj : Disjoint (φ ⁻¹' K) (r₁.endComponent X.finite_toSet : Set V))
    (hr : r₁.endComponent X.finite_toSet = r₂.endComponent X.finite_toSet) :
    s₁.endComponent hK = s₂.endComponent hK := by
  obtain ⟨N₁, hN₁⟩ := r₁.eventually_mem_endComponent X.finite_toSet
  obtain ⟨N₂, hN₂⟩ := r₂.eventually_mem_endComponent X.finite_toSet
  obtain ⟨m₁, n₁, hn₁, hm₁_comp, hm₁_eq⟩ := exists_mem_endComponent_image_tail hs₁ hK N₁
  obtain ⟨m₂, n₂, hn₂, hm₂_comp, hm₂_eq⟩ := exists_mem_endComponent_image_tail hs₂ hK N₂
  obtain ⟨p, hp⟩ := exists_walk_in_componentCompl (hN₁ n₁ hn₁) (hr ▸ hN₂ n₂ hn₂)
  have hq_avoid : ∀ w ∈ (ReflHom.mapWalk φ p).support, w ∉ K := by
    intro w hw hwK
    obtain ⟨x, hx, rfl⟩ := ReflHom.support_mapWalk_subset φ p w hw
    exact Set.disjoint_left.mp hdisj hwK (hp x hx)
  have hm₂_in : s₂.1 m₂ ∈ s₁.endComponent hK :=
    hm₂_eq.symm ▸ walk_end_mem_componentCompl (ReflHom.mapWalk φ p) (hm₁_eq ▸ hm₁_comp) hq_avoid
  exact hm₂_in.2.symm.trans hm₂_comp.2

/-- End-equivalent rays in `G` map under a strongly proper reflexive homomorphism to
end-equivalent rays in `H`. -/
theorem ReflHom.rayEquiv_image_of_rayEquiv {G : SimpleGraph V} {H : SimpleGraph W} {φ : G →ᵣ H}
    (hφ : ReflHom.IsStronglyProper φ) {r₁ r₂ : G.Ray} (hr : G.RayEquiv r₁ r₂) {s₁ s₂ : H.Ray}
    (hs₁ : Set.range s₁.1 ⊆ Set.range (φ ∘ r₁.1))
    (hs₂ : Set.range s₂.1 ⊆ Set.range (φ ∘ r₂.1)) : H.RayEquiv s₁ s₂ := by
  classical
  intro K hK
  have hdisp : G.IsAdherenceDispersed (φ ⁻¹' K) := by
    have hEq : K = (hK.toFinset : Set W) := (Set.Finite.coe_toFinset hK).symm
    rw [hEq]; exact preimage_finset_dispersed hφ hK.toFinset
  obtain ⟨X, hX⟩ := isAdherenceDispersed_iff_forall_exists_disjoint_endComponent.mp hdisp r₁
  exact endComponent_image_eq_of_endComponent_eq hs₁ hs₂ hK hX (hr X.finite_toSet)

/-- Strongly proper reflexive homomorphisms pull back dispersed sets to dispersed sets. -/
theorem ReflHom.IsStronglyProper.preimage_adherenceDispersed {G : SimpleGraph V} {H : SimpleGraph W}
    {φ : G →ᵣ H} (hφ : ReflHom.IsStronglyProper φ) {D : Set W} (hD : H.IsAdherenceDispersed D) :
    G.IsAdherenceDispersed (φ ⁻¹' D) := by
  rw [isAdherenceDispersed_iff_forall_exists_disjoint_endComponent]
  intro r
  obtain ⟨s, hs⟩ := ReflHom.exists_ray_image hφ r
  obtain ⟨K, hK⟩ := isAdherenceDispersed_iff_forall_exists_disjoint_endComponent.mp hD s
  obtain ⟨X, hX⟩ := isAdherenceDispersed_iff_forall_exists_disjoint_endComponent.mp
    (preimage_finset_dispersed hφ K) r
  refine ⟨X, Set.disjoint_left.mpr fun x hxD hxC ↦ ?_⟩
  obtain ⟨N, hN⟩ := r.eventually_mem_endComponent X.finite_toSet
  obtain ⟨m, n, hn, hm_comp, hm_eq⟩ := exists_mem_endComponent_image_tail hs K.finite_toSet N
  obtain ⟨p, hp⟩ := exists_walk_in_componentCompl (hN n hn) hxC
  have hq_avoid : ∀ w ∈ (ReflHom.mapWalk φ p).support, w ∉ (K : Set W) := by
    intro w hw hwK
    obtain ⟨y, hy, rfl⟩ := ReflHom.support_mapWalk_subset φ p w hw
    exact Set.disjoint_left.mp hX hwK (hp y hy)
  exact Set.disjoint_left.mp hK hxD
    (walk_end_mem_componentCompl (ReflHom.mapWalk φ p) (hm_eq ▸ hm_comp) hq_avoid)

/-- The composition of two strongly proper reflexive homomorphisms is strongly proper. -/
theorem ReflHom.IsStronglyProper.comp {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph Z} {ψ : H →ᵣ K} {φ : G →ᵣ H}
    (hψ : ReflHom.IsStronglyProper ψ) (hφ : ReflHom.IsStronglyProper φ) :
    ReflHom.IsStronglyProper (ψ.comp φ) :=
  fun z ↦ hφ.preimage_adherenceDispersed (hψ z)

/-! ### 5. Induced Continuous Map on Graph Ends -/

/-- The canonical map on Halin--Diestel end spaces induced by a strongly proper reflexive
homomorphism `φ : G →ᵣ H`. -/
noncomputable def ReflHom.mapEnd {G : SimpleGraph V} {H : SimpleGraph W} (φ : G →ᵣ H)
    (hφ : ReflHom.IsStronglyProper φ) : G.GraphEnd → H.GraphEnd :=
  Quotient.lift (fun r ↦ (ReflHom.exists_ray_image hφ r).choose.toEnd) fun r₁ r₂ hr ↦
    Ray.toEnd_eq_iff.mpr (ReflHom.rayEquiv_image_of_rayEquiv hφ hr
      (ReflHom.exists_ray_image hφ r₁).choose_spec (ReflHom.exists_ray_image hφ r₂).choose_spec)

/-- Evaluation of `SimpleGraph.ReflHom.mapEnd` on a ray end `r.toEnd`: for any ray `s` of `H`
contained in the image `φ(r)`, `(φ.mapEnd hφ) r.toEnd = s.toEnd`. -/
theorem ReflHom.mapEnd_toEnd {G : SimpleGraph V} {H : SimpleGraph W} {φ : G →ᵣ H}
    (hφ : ReflHom.IsStronglyProper φ) {r : G.Ray} {s : H.Ray}
    (hs : Set.range s.1 ⊆ Set.range (φ ∘ r.1)) :
    ReflHom.mapEnd φ hφ r.toEnd = s.toEnd :=
  Ray.toEnd_eq_iff.mpr (ReflHom.rayEquiv_image_of_rayEquiv hφ (RayEquiv.refl r)
    (ReflHom.exists_ray_image hφ r).choose_spec hs)

/-- The identity reflexive homomorphism induces the identity map on ends. -/
@[simp, grind =] theorem ReflHom.mapEnd_id {G : SimpleGraph V} (ω : G.GraphEnd) :
    ReflHom.mapEnd (PaperLib.SimpleGraph.ReflHom.id : G →ᵣ G)
      (ReflHom.IsStronglyProper.id G) ω = ω := by
  induction ω using GraphEnd.ind with
  | h r => exact ReflHom.mapEnd_toEnd (ReflHom.IsStronglyProper.id G) subset_rfl

/-- Functoriality of `SimpleGraph.ReflHom.mapEnd` under composition. -/
theorem ReflHom.mapEnd_comp {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph Z}
    {ψ : H →ᵣ K} {φ : G →ᵣ H} (hψ : ReflHom.IsStronglyProper ψ) (hφ : ReflHom.IsStronglyProper φ)
    (ω : G.GraphEnd) :
    ReflHom.mapEnd (ψ.comp φ) (hψ.comp hφ) ω = ReflHom.mapEnd ψ hψ (ReflHom.mapEnd φ hφ ω) := by
  induction ω using GraphEnd.ind with
  | h r =>
    obtain ⟨s, hs⟩ := ReflHom.exists_ray_image hφ r
    obtain ⟨t, ht⟩ := ReflHom.exists_ray_image hψ s
    have hcomp : Set.range t.1 ⊆ Set.range ((ψ.comp φ) ∘ r.1) := by
      rintro _ ⟨n, rfl⟩
      obtain ⟨m, hm⟩ := ht ⟨n, rfl⟩
      obtain ⟨k, hk⟩ := hs ⟨m, rfl⟩
      dsimp only [Function.comp_apply] at hk hm
      exact ⟨k, by change ψ (φ (r.1 k)) = t.1 n; rw [hk, hm]⟩
    rw [ReflHom.mapEnd_toEnd (hψ.comp hφ) hcomp, ReflHom.mapEnd_toEnd hφ hs,
      ReflHom.mapEnd_toEnd hψ ht]

/-- The induced map `φ.mapEnd hφ : G.GraphEnd → H.GraphEnd` is continuous for the end-space
topology. -/
@[continuity, fun_prop]
theorem ReflHom.continuous_mapEnd {G : SimpleGraph V} {H : SimpleGraph W} {φ : G →ᵣ H}
    (hφ : ReflHom.IsStronglyProper φ) : Continuous (ReflHom.mapEnd φ hφ) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨F, C, rfl⟩
  refine isOpen_iff_forall_mem_open.mpr fun ω hω ↦ ?_
  induction ω using GraphEnd.ind with
  | h r₁ =>
    obtain ⟨s₁, hs₁⟩ := ReflHom.exists_ray_image hφ r₁
    obtain ⟨X, hX⟩ := isAdherenceDispersed_iff_forall_exists_disjoint_endComponent.mp
      (preimage_finset_dispersed hφ F) r₁
    refine ⟨G.endCylinder X (r₁.endComponent X.finite_toSet), ?_, G.isOpen_endCylinder X _, ?_⟩
    · intro η hη
      induction η using GraphEnd.ind with
      | h r₂ =>
        obtain ⟨s₂, hs₂⟩ := ReflHom.exists_ray_image hφ r₂
        simp only [mem_endCylinder_iff, GraphEnd.endComponent_toEnd] at hη
        simp only [Set.mem_preimage, mem_endCylinder_iff] at hω ⊢
        rw [ReflHom.mapEnd_toEnd hφ hs₁, GraphEnd.endComponent_toEnd] at hω
        rw [ReflHom.mapEnd_toEnd hφ hs₂, GraphEnd.endComponent_toEnd]
        exact (endComponent_image_eq_of_endComponent_eq hs₁ hs₂ F.finite_toSet hX
          hη.symm).symm.trans hω
    · simp only [mem_endCylinder_iff, GraphEnd.endComponent_toEnd]

/-- The continuous map `G.GraphEnd → H.GraphEnd` induced by a strongly proper reflexive
homomorphism `φ : G →ᵣ H`. -/
noncomputable def ReflHom.continuousMapEnd {G : SimpleGraph V} {H : SimpleGraph W} (φ : G →ᵣ H)
    (hφ : ReflHom.IsStronglyProper φ) : C(G.GraphEnd, H.GraphEnd) :=
  ⟨ReflHom.mapEnd φ hφ, ReflHom.continuous_mapEnd hφ⟩

/-- Definitional unfolding of `SimpleGraph.ReflHom.continuousMapEnd`. -/
lemma ReflHom.continuousMapEnd_def {G : SimpleGraph V} {H : SimpleGraph W} (φ : G →ᵣ H)
    (hφ : ReflHom.IsStronglyProper φ) :
    ReflHom.continuousMapEnd φ hφ = ⟨ReflHom.mapEnd φ hφ, ReflHom.continuous_mapEnd hφ⟩ := by rfl

/-- Evaluation of `SimpleGraph.ReflHom.continuousMapEnd`. -/
@[simp, grind =] lemma ReflHom.continuousMapEnd_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G →ᵣ H) (hφ : ReflHom.IsStronglyProper φ) (ω : G.GraphEnd) :
    ReflHom.continuousMapEnd φ hφ ω = ReflHom.mapEnd φ hφ ω := by rfl

end StronglyProper

/-! ### 6. Concrete Witnesses -/

section Witnesses

/-- The successor shift `n ↦ n + 1` as a reflexive endomorphism of `SimpleGraph.natRayGraph`. -/
def natRayGraphShift : natRayGraph →ᵣ natRayGraph :=
  ⟨Nat.succ, fun h ↦ by
    rcases adjOrEq_iff.mp h with hadj | rfl
    · rw [natRayGraph_adj] at hadj
      exact adjOrEq_iff.mpr (Or.inl (natRayGraph_adj _ _ |>.mpr (by omega)))
    · exact adjOrEq_refl _ _⟩

/-- Definitional unfolding of `SimpleGraph.natRayGraphShift`. -/
lemma natRayGraphShift_def :
    (natRayGraphShift : ℕ → ℕ) = Nat.succ := by rfl

/-- Evaluation of `SimpleGraph.natRayGraphShift`. -/
@[simp, grind =] lemma natRayGraphShift_apply (n : ℕ) :
    natRayGraphShift n = n + 1 := by rfl

/-- Positive non-degenerate witness: the shift `n ↦ n + 1` on `SimpleGraph.natRayGraph` is
strongly proper. -/
theorem isStronglyProper_natRayGraph_shift : ReflHom.IsStronglyProper natRayGraphShift :=
  ReflHom.IsStronglyProper.of_injective Nat.succ_injective

/-- Negative non-degenerate witness: no constant reflexive endomorphism of
`SimpleGraph.natRayGraph` is strongly proper. -/
theorem not_isStronglyProper_const (k : ℕ) :
    ¬ ReflHom.IsStronglyProper
        (PaperLib.SimpleGraph.ReflHom.const natRayGraph natRayGraph k) := by
  intro h
  let r : natRayGraph.Ray := ⟨id, Function.injective_id, fun _ ↦ Or.inl rfl⟩
  have hfin := (h k).finite_inter_ray r
  have huniv : ((PaperLib.SimpleGraph.ReflHom.const natRayGraph natRayGraph k) ⁻¹' {k}) ∩
      Set.range r.1 = Set.univ := by
    ext n; simp [r]
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

end Witnesses

end SimpleGraph
