module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Cohomology
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Prod.Lex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign

/-!
# Combinatorial Barycentric Subdivision Chain and Cochain Homotopy Equivalence

Constructs the canonical size-lexicographic linear order extending face inclusion on the face poset
of a pre-abstract simplicial complex `K`, the natural max-vertex simplicial map
`barycentricSubdivision K → K.vertexComplex`, the explicit combinatorial barycentric subdivision
chain map `sd`, the explicit chain homotopy `T` witnessing `sd ∘ μ_* ≃ id` and `μ_* ∘ sd = id`
over any ring `R`, and the dual cochain map `sd^#` and cochain homotopy `T^#` on
`orderedBarycentricSubdivision K`.

## Main declarations

- `PreAbstractSimplicialComplex.OrderedFace`,
  `PreAbstractSimplicialComplex.OrderedFace.instLinearOrder`,
  `PreAbstractSimplicialComplex.OrderedFace.lt_of_ssubset`,
  `PreAbstractSimplicialComplex.sizeLexFaceOrder`,
  `PreAbstractSimplicialComplex.sizeLexFaceOrder_lt_of_ssubset`.
- `PreAbstractSimplicialComplex.orderedBarycentricSubdivision`,
  `PreAbstractSimplicialComplex.mem_orderedBarycentricSubdivision_iff`,
  `PreAbstractSimplicialComplex.orderedBarycentricSubdivisionEquiv`,
  `PreAbstractSimplicialComplex.maxVertexMap`,
  `PreAbstractSimplicialComplex.maxVertexMap_natural`,
  `PreAbstractSimplicialComplex.maxVertexMapOrdered`,
  `PreAbstractSimplicialComplex.orderedMaxVertexMap`,
  `PreAbstractSimplicialComplex.maxVertexMapOnVertexComplex`.
- `PreAbstractSimplicialComplex.orderedSubdivisionChainMap`,
  `PreAbstractSimplicialComplex.boundary_comp_orderedSubdivisionChainMap`,
  `PreAbstractSimplicialComplex.map_orderedMaxVertexMap_comp_orderedSubdivisionChainMap`,
  `PreAbstractSimplicialComplex.orderedSubdivisionChainHomotopy`,
  `PreAbstractSimplicialComplex.orderedSubdivisionChainHomotopy_zero`,
  `PreAbstractSimplicialComplex.orderedSubdivisionChainHomotopy_succ`.
- `PreAbstractSimplicialComplex.orderedSubdivisionCochainMap`,
  `PreAbstractSimplicialComplex.orderedCoboundary_comp_orderedSubdivisionCochainMap`,
  `PreAbstractSimplicialComplex.orderedSubdivisionCochainMap_comp_cochainMap`,
  `PreAbstractSimplicialComplex.orderedSubdivisionCochainHomotopy`,
  `PreAbstractSimplicialComplex.orderedSubdivisionCochainHomotopy_zero`,
  `PreAbstractSimplicialComplex.orderedSubdivisionCochainHomotopy_succ`.
-/

public section

noncomputable section

open AbstractSimplicialComplex

universe u v

namespace PreAbstractSimplicialComplex

/-! ### 1. Size-Lexicographic Linear Order on Faces and the Max-Vertex Map -/

section SizeLexAndMaxVertex

variable {α : Type u}

private def redecMap {ι₁ ι₂ : Type*} {d₁ d₂ : DecidableEq ι₂}
    {A : PreAbstractSimplicialComplex ι₁} {B : PreAbstractSimplicialComplex ι₂}
    (f : @SimplicialMap ι₁ ι₂ d₁ A B) : @SimplicialMap ι₁ ι₂ d₂ A B :=
  Subsingleton.elim d₁ d₂ ▸ f

private theorem coe_redecMap {ι₁ ι₂ : Type*} {d₁ d₂ : DecidableEq ι₂}
    {A : PreAbstractSimplicialComplex ι₁} {B : PreAbstractSimplicialComplex ι₂}
    (f : @SimplicialMap ι₁ ι₂ d₁ A B) :
    ⇑(redecMap (d₂ := d₂) f) = ⇑f := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- A face of `K` wrapped as a distinct type so it carries the canonical size-lexicographic linear
order extending proper subset inclusion without clashing with the subset `PartialOrder` on
`TauCeti.SetLike.Face K`. -/
@[ext]
structure OrderedFace (K : PreAbstractSimplicialComplex α) where
  /-- The underlying face of `K`. -/
  toFace : TauCeti.SetLike.Face K

/-- The canonical size-lexicographic `LinearOrder` on `OrderedFace K`, extending `⊂`. -/
instance OrderedFace.instLinearOrder [LinearOrder α] (K : PreAbstractSimplicialComplex α) :
    LinearOrder (OrderedFace K) :=
  LinearOrder.lift'
    (fun σ : OrderedFace K ↦ (toLex (σ.toFace.1.card, σ.toFace.1.sort (· ≤ ·)) : ℕ ×ₗ List α))
    fun σ τ h ↦ by
      have hlist : σ.toFace.1.sort (· ≤ ·) = τ.toFace.1.sort (· ≤ ·) :=
        congrArg (fun p : ℕ ×ₗ List α ↦ (ofLex p).2) h
      have hfin : (σ.toFace.1.sort (· ≤ ·)).toFinset = (τ.toFace.1.sort (· ≤ ·)).toFinset :=
        congrArg List.toFinset hlist
      exact OrderedFace.ext (Subtype.ext (by simpa [Finset.sort_toFinset] using hfin))

/-- Proper face inclusion implies strict inequality in `OrderedFace K`. -/
theorem OrderedFace.lt_of_ssubset [LinearOrder α] {K : PreAbstractSimplicialComplex α}
    {σ τ : OrderedFace K} (h : σ.toFace.1 ⊂ τ.toFace.1) : σ < τ :=
  Prod.Lex.lt_iff.mpr (Or.inl (Finset.card_lt_card h))

/-- The canonical size-lexicographic `LinearOrder` on `TauCeti.SetLike.Face K` extending `⊂`
(provided as a definition rather than a global instance to avoid clashing with the subset
`PartialOrder`). -/
@[instance_reducible]
def sizeLexFaceOrder [LinearOrder α] (K : PreAbstractSimplicialComplex α) :
    LinearOrder (TauCeti.SetLike.Face K) :=
  LinearOrder.lift'
    (fun σ : TauCeti.SetLike.Face K ↦ (toLex (σ.1.card, σ.1.sort (· ≤ ·)) : ℕ ×ₗ List α))
    fun _ _ h ↦ by
      have hlist := congrArg (fun p : ℕ ×ₗ List α ↦ (ofLex p).2) h
      have hfin := congrArg List.toFinset hlist
      exact Subtype.ext (by simpa [Finset.sort_toFinset] using hfin)

/-- Proper face inclusion implies strict inequality in `sizeLexFaceOrder K`. -/
theorem sizeLexFaceOrder_lt_of_ssubset [LinearOrder α] (K : PreAbstractSimplicialComplex α)
    {σ τ : TauCeti.SetLike.Face K} (h : σ.1 ⊂ τ.1) :
    (sizeLexFaceOrder K).lt σ τ :=
  Prod.Lex.lt_iff.mpr (Or.inl (Finset.card_lt_card h))

/-- The barycentric subdivision of `K` on the canonically linearly ordered vertex type
`OrderedFace K`. -/
def orderedBarycentricSubdivision (K : PreAbstractSimplicialComplex α) :
    AbstractSimplicialComplex (OrderedFace K) where
  faces :=
    {ρ | ρ.Nonempty ∧ ∀ σ ∈ ρ, ∀ τ ∈ ρ, σ.toFace.1 ⊆ τ.toFace.1 ∨ τ.toFace.1 ⊆ σ.toFace.1}
  isRelLowerSet_faces := by
    rintro ρ ⟨hne, hch⟩
    exact ⟨hne, fun τ hτρ hτne ↦ ⟨hτne, fun a ha b hb ↦ hch a (hτρ ha) b (hτρ hb)⟩⟩
  singleton_mem σ := by
    classical
    exact ⟨Finset.singleton_nonempty σ, fun a ha b hb ↦ by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact Or.inl Finset.Subset.rfl⟩

/-- Characteristic membership criterion for `orderedBarycentricSubdivision K`. -/
@[simp] theorem mem_orderedBarycentricSubdivision_iff {K : PreAbstractSimplicialComplex α}
    {ρ : Finset (OrderedFace K)} :
    ρ ∈ orderedBarycentricSubdivision K ↔
      ρ.Nonempty ∧ ∀ σ ∈ ρ, ∀ τ ∈ ρ, σ.toFace.1 ⊆ τ.toFace.1 ∨ τ.toFace.1 ⊆ σ.toFace.1 := by
  rfl

/-- Canonical simplicial isomorphism between `orderedBarycentricSubdivision K` and
`TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K`. -/
def orderedBarycentricSubdivisionEquiv (K : PreAbstractSimplicialComplex α) :
    SimplicialEquiv (orderedBarycentricSubdivision K).toPreAbstractSimplicialComplex
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K).toPreAbstractSimplicialComplex :=
  let eqF : OrderedFace K ≃ TauCeti.SetLike.Face K :=
    { toFun := OrderedFace.toFace, invFun := OrderedFace.mk,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  { toEquiv := eqF
    map_mem_iff' := fun ρ ↦ by
      change ρ.map eqF.toEmbedding ∈
          TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K ↔
        ρ ∈ orderedBarycentricSubdivision K
      rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff',
        mem_orderedBarycentricSubdivision_iff]
      simp only [Finset.map_nonempty, Finset.mem_map, Equiv.toEmbedding_apply, eqF,
        Equiv.coe_fn_mk]
      refine and_congr_right fun _ ↦ ⟨fun h a ha b hb ↦ h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩, ?_⟩
      rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact h a ha b hb }

/-- Pointwise evaluation of `orderedBarycentricSubdivisionEquiv`. -/
@[simp] theorem orderedBarycentricSubdivisionEquiv_apply (K : PreAbstractSimplicialComplex α)
    (σ : OrderedFace K) : orderedBarycentricSubdivisionEquiv K σ = σ.toFace := by rfl

/-- Pointwise inverse evaluation of `orderedBarycentricSubdivisionEquiv`. -/
@[simp] theorem orderedBarycentricSubdivisionEquiv_symm_apply (K : PreAbstractSimplicialComplex α)
    (σ : TauCeti.SetLike.Face K) :
    (orderedBarycentricSubdivisionEquiv K).symm σ = ⟨σ⟩ := by rfl

private theorem exists_max_face_in_chain {K : PreAbstractSimplicialComplex α}
    {ρ : Finset (TauCeti.SetLike.Face K)}
    (hne : ρ.Nonempty) (hch : ∀ σ ∈ ρ, ∀ τ ∈ ρ, σ.1 ⊆ τ.1 ∨ τ.1 ⊆ σ.1) :
    ∃ σmax ∈ ρ, ∀ σ ∈ ρ, σ.1 ⊆ σmax.1 := by
  classical
  induction ρ using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert a s has ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmax⟩ := ih hs (fun x hx y hy ↦
        hch x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
      rcases hch a (Finset.mem_insert_self a s) m (Finset.mem_insert_of_mem hm) with h | h
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h
        · exact hmax x hx'
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.Subset.rfl
        · exact (hmax x hx').trans h
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ by rw [Finset.mem_singleton.mp hx]⟩

/-- The canonical max-vertex simplicial map `barycentricSubdivision K → K.vertexComplex`, sending
each face `σ` of `K` to its maximum vertex `σ.max'`. -/
def maxVertexMap [LinearOrder α] (K : PreAbstractSimplicialComplex α) :
    SimplicialMap
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K).toPreAbstractSimplicialComplex
      K.vertexComplex.toPreAbstractSimplicialComplex where
  toFun σ :=
    let hne : σ.1.Nonempty := K.isRelLowerSet_faces.prop_of_mem σ.2
    ⟨σ.1.max' hne, mem_vertices_of_mem σ.2 (Finset.max'_mem σ.1 hne)⟩
  map_face' ρ hρ := by
    obtain ⟨hne, hch⟩ := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp hρ
    obtain ⟨σmax, _, hmax⟩ := exists_max_face_in_chain hne hch
    change (ρ.image _).image Subtype.val ∈ K
    have hsub : (ρ.image (fun σ : TauCeti.SetLike.Face K ↦
        (⟨σ.1.max' (K.isRelLowerSet_faces.prop_of_mem σ.2),
          mem_vertices_of_mem σ.2 (Finset.max'_mem _ _)⟩ : K.vertices))).image Subtype.val ⊆
        σmax.1 := by
      intro v hv
      simp only [Finset.mem_image] at hv
      rcases hv with ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
      exact hmax σ hσ (Finset.max'_mem σ.1 (K.isRelLowerSet_faces.prop_of_mem σ.2))
    exact K.isRelLowerSet_faces.mem_of_le σmax.2 hsub ((hne.image _).image _)

/-- Pointwise evaluation of `maxVertexMap`. -/
@[simp] theorem maxVertexMap_apply [LinearOrder α] (K : PreAbstractSimplicialComplex α)
    (σ : TauCeti.SetLike.Face K) :
    (maxVertexMap K σ).1 = σ.1.max' (K.isRelLowerSet_faces.prop_of_mem σ.2) := by rfl

/-- `maxVertexMap` is strictly natural with respect to subcomplex inclusions `h : K' ≤ K`. -/
theorem maxVertexMap_natural [LinearOrder α] {K' K : PreAbstractSimplicialComplex α} (h : K' ≤ K) :
    (SimplicialMap.inclusion h).onVertexComplex.comp (maxVertexMap K') =
      (maxVertexMap K).comp
        (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
          (SimplicialMap.inclusion h)) := by
  apply DFunLike.ext; intro σ; apply Subtype.ext
  have himg : (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
      (SimplicialMap.inclusion h) σ).1 = σ.1 := by simp
  simp only [SimplicialMap.comp_apply, SimplicialMap.onVertexComplex_apply,
    SimplicialMap.inclusion_apply, maxVertexMap_apply]
  congr 1; exact himg.symm

/-- `maxVertexMap` typed with `LinearOrder.toDecidableEq` on `K.vertices` for direct use with
`TauCeti.OrderedSimplicialChain.map`. -/
def maxVertexMapOrdered [LinearOrder α] (K : PreAbstractSimplicialComplex α) :
    @SimplicialMap (TauCeti.SetLike.Face K) K.vertices LinearOrder.toDecidableEq
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K).toPreAbstractSimplicialComplex
      K.vertexComplex.toPreAbstractSimplicialComplex :=
  redecMap (maxVertexMap K)

/-- Pointwise evaluation of `maxVertexMapOrdered`. -/
@[simp] theorem maxVertexMapOrdered_apply [LinearOrder α] (K : PreAbstractSimplicialComplex α)
    (σ : TauCeti.SetLike.Face K) :
    maxVertexMapOrdered K σ = maxVertexMap K σ :=
  congrFun (coe_redecMap (maxVertexMap K)) σ

/-- The max-vertex simplicial map on `orderedBarycentricSubdivision K`, typed with
`LinearOrder.toDecidableEq` on `K.vertices`. -/
def orderedMaxVertexMap [LinearOrder α] (K : PreAbstractSimplicialComplex α) :
    @SimplicialMap (OrderedFace K) K.vertices LinearOrder.toDecidableEq
      (orderedBarycentricSubdivision K).toPreAbstractSimplicialComplex
      K.vertexComplex.toPreAbstractSimplicialComplex :=
  @SimplicialMap.comp _ _ _ _ LinearOrder.toDecidableEq _ _ _
    (maxVertexMapOrdered K) (orderedBarycentricSubdivisionEquiv K).toSimplicialMap

/-- Pointwise evaluation of `orderedMaxVertexMap`. -/
@[simp] theorem orderedMaxVertexMap_apply [LinearOrder α] (K : PreAbstractSimplicialComplex α)
    (σ : OrderedFace K) :
    (orderedMaxVertexMap K σ).1 =
      σ.toFace.1.max' (K.isRelLowerSet_faces.prop_of_mem σ.toFace.2) := by
  simp [orderedMaxVertexMap, SimplicialEquiv.toSimplicialMap_apply]

/-- The active-vertex version of `maxVertexMap K` for any `LinearOrder` on
`TauCeti.SetLike.Face K`. -/
def maxVertexMapOnVertexComplex [LinearOrder α] (K : PreAbstractSimplicialComplex α)
    (lo : LinearOrder (TauCeti.SetLike.Face K)) :
    SimplicialMap
      (@PreAbstractSimplicialComplex.vertexComplex (TauCeti.SetLike.Face K) lo.toDecidableEq
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          K).toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex
      K.vertexComplex.toPreAbstractSimplicialComplex :=
  (maxVertexMap K).comp
    (@SimplicialEquiv.toSimplicialMap _ _ _ _ _
      (@AbstractSimplicialComplex.vertexComplexEquiv _ lo.toDecidableEq
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K)).symm)

/-- Pointwise evaluation of `maxVertexMapOnVertexComplex`. -/
@[simp] theorem maxVertexMapOnVertexComplex_apply [LinearOrder α]
    (K : PreAbstractSimplicialComplex α) (lo : LinearOrder (TauCeti.SetLike.Face K))
    (σ : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex.vertices) :
    maxVertexMapOnVertexComplex K lo σ = maxVertexMap K σ.1 := by
  simp [maxVertexMapOnVertexComplex, SimplicialEquiv.toSimplicialMap_apply]

end SizeLexAndMaxVertex

/-! ### 2. Coning, Subdivision Chain Map, and Chain Homotopy over `ℤ` -/

section SupportHelpers

variable {α : Type u}

private def SupportedIn {K : PreAbstractSimplicialComplex α} (σ : OrderedFace K) {n : ℕ}
    (z : TauCeti.OrderedSimplicialChain (orderedBarycentricSubdivision K) ℤ n) : Prop :=
  ∀ d ∈ z.support, ∀ τ ∈ d.1.1, τ.toFace.1 ⊆ σ.toFace.1

private theorem SupportedIn.zero {K : PreAbstractSimplicialComplex α} (σ : OrderedFace K)
    {n : ℕ} : SupportedIn σ (0 : TauCeti.OrderedSimplicialChain
      (orderedBarycentricSubdivision K) ℤ n) := fun _ hd ↦ by simp at hd

private theorem SupportedIn.add {K : PreAbstractSimplicialComplex α} {σ : OrderedFace K} {n : ℕ}
    {z₁ z₂ : TauCeti.OrderedSimplicialChain (orderedBarycentricSubdivision K) ℤ n}
    (h₁ : SupportedIn σ z₁) (h₂ : SupportedIn σ z₂) : SupportedIn σ (z₁ + z₂) := by
  classical
  intro d hd
  rcases Finset.mem_union.mp (Finsupp.support_add hd) with h | h
  · exact h₁ d h
  · exact h₂ d h

private theorem SupportedIn.neg {K : PreAbstractSimplicialComplex α} {σ : OrderedFace K} {n : ℕ}
    {z : TauCeti.OrderedSimplicialChain (orderedBarycentricSubdivision K) ℤ n}
    (hz : SupportedIn σ z) : SupportedIn σ (-z) := fun d hd ↦
  hz d (by simpa [Finsupp.support_neg] using hd)

private theorem SupportedIn.sub {K : PreAbstractSimplicialComplex α} {σ : OrderedFace K} {n : ℕ}
    {z₁ z₂ : TauCeti.OrderedSimplicialChain (orderedBarycentricSubdivision K) ℤ n}
    (h₁ : SupportedIn σ z₁) (h₂ : SupportedIn σ z₂) : SupportedIn σ (z₁ - z₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

private theorem SupportedIn.smul {K : PreAbstractSimplicialComplex α} {σ : OrderedFace K} {n : ℕ}
    {z : TauCeti.OrderedSimplicialChain (orderedBarycentricSubdivision K) ℤ n}
    (r : ℤ) (hz : SupportedIn σ z) : SupportedIn σ (r • z) := fun d hd ↦
  hz d (Finsupp.support_smul hd)

private theorem SupportedIn.sum {K : PreAbstractSimplicialComplex α} {σ : OrderedFace K}
    {ι : Type*} {n : ℕ} (s : Finset ι)
    (f : ι → TauCeti.OrderedSimplicialChain (orderedBarycentricSubdivision K) ℤ n)
    (hf : ∀ i ∈ s, SupportedIn σ (f i)) : SupportedIn σ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SupportedIn.zero σ
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem SupportedIn.mono {K : PreAbstractSimplicialComplex α} {σ σ' : OrderedFace K}
    {n : ℕ} {z : TauCeti.OrderedSimplicialChain (orderedBarycentricSubdivision K) ℤ n}
    (hsub : σ.toFace.1 ⊆ σ'.toFace.1) (hz : SupportedIn σ z) : SupportedIn σ' z :=
  fun d hd τ hτ ↦ (hz d hd τ hτ).trans hsub

private theorem SupportedIn.single {K : PreAbstractSimplicialComplex α} {σ : OrderedFace K}
    {n : ℕ} (d : (orderedBarycentricSubdivision K).RealizationCell n) (a : ℤ)
    (hd : ∀ τ ∈ d.1.1, τ.toFace.1 ⊆ σ.toFace.1) : SupportedIn σ (Finsupp.single d a) := by
  intro e he
  have hed : e = d := Finset.mem_singleton.mp (Finsupp.support_single_subset he)
  subst hed; exact hd

end SupportHelpers

section ChainHomotopyInt

variable {α : Type u} [LinearOrder α]

private theorem mem_vertexEmbedding_range {K : PreAbstractSimplicialComplex α} {n : ℕ}
    (c : K.vertexComplex.RealizationCell n) {v : K.vertices} (hv : v ∈ c.1.1) :
    ∃ i : Fin (n + 1), c.vertexEmbedding i = v := by
  have h : v ∈ @Finset.image _ _ LinearOrder.toDecidableEq c.vertexEmbedding Finset.univ := by
    rwa [RealizationCell.image_vertexEmbedding]
  obtain ⟨i, -, hi⟩ := (@Finset.mem_image _ _ LinearOrder.toDecidableEq _ _ _).mp h
  exact ⟨i, hi⟩

private def faceOfCell {K : PreAbstractSimplicialComplex α} {n : ℕ}
    (c : K.vertexComplex.RealizationCell n) : OrderedFace K :=
  ⟨⟨c.1.1.image Subtype.val, c.1.2⟩⟩

private theorem faceOfCell_face_subset {K : PreAbstractSimplicialComplex α} {n : ℕ}
    (c : K.vertexComplex.RealizationCell (n + 1)) (j : Fin (n + 2)) :
    (faceOfCell (c.face j)).toFace.1 ⊆ (faceOfCell c).toFace.1 :=
  Finset.image_subset_image (c.face_val_subset j)

private def topFace {K : PreAbstractSimplicialComplex α} {n : ℕ}
    (d : (orderedBarycentricSubdivision K).RealizationCell n) : OrderedFace K :=
  d.vertexEmbedding (Fin.last n)

private theorem subset_topFace {K : PreAbstractSimplicialComplex α} {n : ℕ}
    (d : (orderedBarycentricSubdivision K).RealizationCell n)
    {τ : OrderedFace K} (hτ : τ ∈ d.1.1) :
    τ.toFace.1 ⊆ (topFace d).toFace.1 := by
  have hch := (mem_orderedBarycentricSubdivision_iff.mp d.1.2).2 τ hτ (topFace d)
    (d.vertexEmbedding_mem (Fin.last n))
  rcases hch with h | h
  · exact h
  · by_cases heq : τ = topFace d
    · rw [heq]
    · have hlt : topFace d < τ := OrderedFace.lt_of_ssubset
        (Finset.ssubset_iff_subset_ne.mpr
          ⟨h, fun h' ↦ heq (OrderedFace.ext (Subtype.ext h'.symm))⟩)
      have hτ' : τ ∈ Finset.univ.image d.vertexEmbedding := by
        rwa [RealizationCell.image_vertexEmbedding]
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hτ'
      exact (lt_irrefl _ (lt_of_lt_of_le hlt
        (d.strictMono_vertexEmbedding.monotone (Fin.le_last i)))).elim

private theorem topFace_face_subset {K : PreAbstractSimplicialComplex α} {n : ℕ}
    (d : (orderedBarycentricSubdivision K).RealizationCell (n + 1)) (j : Fin (n + 2)) :
    (topFace (d.face j)).toFace.1 ⊆ (topFace d).toFace.1 :=
  subset_topFace d (d.face_val_subset j ((d.face j).vertexEmbedding_mem (Fin.last n)))

private theorem image_cons_mem_orderedBarycentricSubdivision {K : PreAbstractSimplicialComplex α}
    (σ : OrderedFace K) {n : ℕ} (d : (orderedBarycentricSubdivision K).RealizationCell n)
    (hd : ∀ τ ∈ d.1.1, τ.toFace.1 ⊆ σ.toFace.1) :
    Finset.univ.image (Fin.cons σ d.vertexEmbedding) ∈ orderedBarycentricSubdivision K := by
  rw [mem_orderedBarycentricSubdivision_iff]
  refine ⟨⟨σ, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩⟩, ?_⟩
  intro a ha b hb
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact Or.inl Finset.Subset.rfl
    | succ j => exact Or.inr (hd _ (d.vertexEmbedding_mem j))
  | succ i =>
    induction j using Fin.cases with
    | zero => exact Or.inl (hd _ (d.vertexEmbedding_mem i))
    | succ j =>
      exact (mem_orderedBarycentricSubdivision_iff.mp d.1.2).2 _
        (d.vertexEmbedding_mem i) _ (d.vertexEmbedding_mem j)

private def joinOp {K : PreAbstractSimplicialComplex α} (σ : OrderedFace K) (n : ℕ) :
    TauCeti.OrderedSimplicialChain (orderedBarycentricSubdivision K) ℤ n →ₗ[ℤ]
      TauCeti.OrderedSimplicialChain (orderedBarycentricSubdivision K) ℤ (n + 1) :=
  Finsupp.linearCombination ℤ fun d ↦
    if ∀ τ ∈ d.1.1, τ.toFace.1 ⊆ σ.toFace.1 then
      TauCeti.OrderedSimplicialChain.tupleChain ℤ (Fin.cons σ d.vertexEmbedding)
    else 0

private theorem joinOp_single_of_subset {K : PreAbstractSimplicialComplex α} (σ : OrderedFace K)
    {n : ℕ} (d : (orderedBarycentricSubdivision K).RealizationCell n)
    (hd : ∀ τ ∈ d.1.1, τ.toFace.1 ⊆ σ.toFace.1) (a : ℤ) :
    joinOp σ n (Finsupp.single d a) =
      a • TauCeti.OrderedSimplicialChain.tupleChain ℤ (Fin.cons σ d.vertexEmbedding) := by
  simp only [joinOp, Finsupp.linearCombination_single]
  rw [ite_eq_left_iff.mpr fun h ↦ (h hd).elim]

private theorem SupportedIn.joinOp {K : PreAbstractSimplicialComplex α} {σ : OrderedFace K}
    {n : ℕ} {z : TauCeti.OrderedSimplicialChain (orderedBarycentricSubdivision K) ℤ n}
    (hz : SupportedIn σ z) : SupportedIn σ (joinOp σ n z) := by
  classical
  have hzsum : z = ∑ d ∈ z.support, Finsupp.single d (z d) := (Finsupp.sum_single z).symm
  rw [hzsum, map_sum]
  refine SupportedIn.sum _ _ fun d hd ↦ ?_
  rw [joinOp_single_of_subset σ d (hz d hd)]
  refine SupportedIn.smul _ ?_
  by_cases hinj : Function.Injective (Fin.cons σ d.vertexEmbedding)
  · have hmem := image_cons_mem_orderedBarycentricSubdivision σ d (hz d hd)
    obtain ⟨e, π, heq⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj hmem
    rw [heq, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def]
    refine SupportedIn.smul _ (SupportedIn.single _ _ fun τ hτ ↦ ?_)
    have hτ' : τ ∈ Finset.univ.image (Fin.cons σ d.vertexEmbedding) := by
      have himg : e.1.1 = Finset.univ.image (Fin.cons σ d.vertexEmbedding) := by
        rw [← e.image_vertexEmbedding, heq]
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨π.symm i, by simpa using hi⟩, fun ⟨i, hi⟩ ↦ ⟨π i, hi⟩⟩
      rwa [← himg]
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hτ'
    induction i using Fin.cases with
    | zero => exact Finset.Subset.rfl
    | succ i => exact hz d hd _ (d.vertexEmbedding_mem i)
  · rw [TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj]
    exact SupportedIn.zero σ

private def augChain {ι : Type u} (A : AbstractSimplicialComplex ι) :
    TauCeti.OrderedSimplicialChain A ℤ 0 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun _ ↦ (1 : ℤ)

private theorem boundary_joinOp_zero {K : PreAbstractSimplicialComplex α} (σ : OrderedFace K)
    {z : TauCeti.OrderedSimplicialChain (orderedBarycentricSubdivision K) ℤ 0}
    (hz : SupportedIn σ z) :
    TauCeti.OrderedSimplicialChain.boundary ℤ 0 (joinOp σ 0 z) =
      z - augChain (orderedBarycentricSubdivision K) z •
        Finsupp.single (RealizationCell.vertex (orderedBarycentricSubdivision K) σ) 1 := by
  classical
  have hzsum : z = ∑ d ∈ z.support, Finsupp.single d (z d) := (Finsupp.sum_single z).symm
  rw [hzsum, map_sum, map_sum, map_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [joinOp_single_of_subset σ d (hz d hd), map_smul,
    TauCeti.OrderedSimplicialChain.boundary_tupleChain
      (image_cons_mem_orderedBarycentricSubdivision σ d (hz d hd)), Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    augChain, Finsupp.linearCombination_single, smul_eq_mul, mul_one]
  have h0 : Fin.cons σ d.vertexEmbedding ∘ (0 : Fin 2).succAbove = d.vertexEmbedding := by
    ext i; simp
  have h1 : Fin.cons σ d.vertexEmbedding ∘ (1 : Fin 2).succAbove =
      (RealizationCell.vertex (orderedBarycentricSubdivision K) σ).vertexEmbedding := by
    ext i; fin_cases i; simp [Fin.succAbove]
  rw [h0, h1, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding,
    TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding, ← sub_eq_add_neg, smul_sub,
    Finsupp.smul_single, smul_eq_mul, mul_one]

private theorem boundary_joinOp_succ {K : PreAbstractSimplicialComplex α} (σ : OrderedFace K)
    {n : ℕ} {z : TauCeti.OrderedSimplicialChain (orderedBarycentricSubdivision K) ℤ (n + 1)}
    (hz : SupportedIn σ z) :
    TauCeti.OrderedSimplicialChain.boundary ℤ (n + 1) (joinOp σ (n + 1) z) =
      z - joinOp σ n (TauCeti.OrderedSimplicialChain.boundary ℤ n z) := by
  classical
  have hzsum : z = ∑ d ∈ z.support, Finsupp.single d (z d) := (Finsupp.sum_single z).symm
  rw [hzsum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [joinOp_single_of_subset σ d (hz d hd), map_smul,
    TauCeti.OrderedSimplicialChain.boundary_tupleChain
      (image_cons_mem_orderedBarycentricSubdivision σ d (hz d hd)), Fin.sum_univ_succ]
  have h0 : Fin.cons σ d.vertexEmbedding ∘ (0 : Fin (n + 3)).succAbove = d.vertexEmbedding := by
    ext i; simp
  rw [Fin.val_zero, pow_zero, one_smul, h0,
    TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding]
  have htail :
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ ((i.succ : Fin (n + 3)) : ℕ) •
        TauCeti.OrderedSimplicialChain.tupleChain (K := orderedBarycentricSubdivision K) ℤ
          (Fin.cons σ d.vertexEmbedding ∘ i.succ.succAbove) =
      - ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          joinOp σ n (Finsupp.single (d.face i) 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hhi : Fin.cons σ d.vertexEmbedding ∘ i.succ.succAbove =
        Fin.cons σ (d.face i).vertexEmbedding := by
      funext j
      induction j using Fin.cases with
      | zero => simp [Fin.succAbove]
      | succ j =>
        simp only [Function.comp_apply, Fin.succ_succAbove_succ, Fin.cons_succ]
        exact (congrFun (RealizationCell.vertexEmbedding_face d i) j).symm
    rw [hhi, joinOp_single_of_subset σ (d.face i) (fun τ hτ ↦ hz d hd τ (d.face_val_subset i hτ)),
      one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
  rw [htail, ← sub_eq_add_neg, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one,
    TauCeti.OrderedSimplicialChain.boundary_single, map_sum]
  congr 1; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_comm, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

private def joinVertex {K : PreAbstractSimplicialComplex α} (v : K.vertices) (n : ℕ) :
    TauCeti.OrderedSimplicialChain K.vertexComplex ℤ n →ₗ[ℤ]
      TauCeti.OrderedSimplicialChain K.vertexComplex ℤ (n + 1) :=
  Finsupp.linearCombination ℤ fun e ↦
    TauCeti.OrderedSimplicialChain.tupleChain ℤ (Fin.cons v e.vertexEmbedding)

private theorem tupleChain_cons_comp_perm {ι : Type u} [LinearOrder ι]
    {A : AbstractSimplicialComplex ι} {n : ℕ} (v : ι) (g : Fin (n + 1) → ι)
    (π : Equiv.Perm (Fin (n + 1))) :
    TauCeti.OrderedSimplicialChain.tupleChain (K := A) ℤ (Fin.cons v (g ∘ π)) =
      Equiv.Perm.sign π • TauCeti.OrderedSimplicialChain.tupleChain ℤ (Fin.cons v g) := by
  let fEmb : Fin (n + 1) ≃ {i : Fin (n + 2) // i ≠ 0} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩,
      invFun := fun j ↦ j.1.pred j.2,
      left_inv := fun i ↦ Fin.pred_succ i,
      right_inv := fun j ↦ Subtype.ext (Fin.succ_pred j.1 j.2) }
  let π' : Equiv.Perm (Fin (n + 2)) := Equiv.Perm.extendDomain π fEmb
  have hcomp : Fin.cons v (g ∘ π) = Fin.cons v g ∘ π' := by
    ext i
    induction i using Fin.cases with
    | zero =>
      have h0 : π' 0 = 0 := Equiv.Perm.extendDomain_apply_not_subtype π fEmb (by simp)
      simp [h0]
    | succ i =>
      have hi : π' i.succ = (π i).succ := by
        simpa [π', fEmb] using Equiv.Perm.extendDomain_apply_image π fEmb i
      simp [hi]
  rw [hcomp, TauCeti.OrderedSimplicialChain.tupleChain_comp_perm, Equiv.Perm.sign_extendDomain]

private theorem map_orderedMaxVertexMap_joinOp {K : PreAbstractSimplicialComplex α}
    (σ : OrderedFace K) {n : ℕ}
    {z : TauCeti.OrderedSimplicialChain (orderedBarycentricSubdivision K) ℤ n}
    (hz : SupportedIn σ z) :
    TauCeti.OrderedSimplicialChain.map ℤ (orderedMaxVertexMap K) (n + 1) (joinOp σ n z) =
      joinVertex (orderedMaxVertexMap K σ) n
        (TauCeti.OrderedSimplicialChain.map ℤ (orderedMaxVertexMap K) n z) := by
  classical
  have hzsum : z = ∑ d ∈ z.support, Finsupp.single d (z d) := (Finsupp.sum_single z).symm
  rw [hzsum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [joinOp_single_of_subset σ d (hz d hd), map_smul,
    TauCeti.OrderedSimplicialChain.map_tupleChain (orderedMaxVertexMap K)
      (image_cons_mem_orderedBarycentricSubdivision σ d (hz d hd)),
    TauCeti.OrderedSimplicialChain.map_single, map_smul]
  congr 1
  have hcons : (orderedMaxVertexMap K : OrderedFace K → K.vertices) ∘
      Fin.cons σ d.vertexEmbedding =
      Fin.cons (orderedMaxVertexMap K σ)
        ((orderedMaxVertexMap K : OrderedFace K → K.vertices) ∘ d.vertexEmbedding) := by
    ext i; induction i using Fin.cases <;> rfl
  rw [hcons]
  let g : Fin (n + 1) → K.vertices :=
    (orderedMaxVertexMap K : OrderedFace K → K.vertices) ∘ d.vertexEmbedding
  by_cases hinj : Function.Injective g
  · have hgmem : @Finset.image _ _ LinearOrder.toDecidableEq g Finset.univ ∈ K.vertexComplex :=
      @SimplicialMap.image_comp_mem _ _ LinearOrder.toDecidableEq _ _ _ _ _
        (orderedMaxVertexMap K) _ (d.image_vertexEmbedding ▸ d.1.2)
    obtain ⟨e, π, heq⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj hgmem
    change TauCeti.OrderedSimplicialChain.tupleChain ℤ (Fin.cons (orderedMaxVertexMap K σ) g) =
      joinVertex (orderedMaxVertexMap K σ) n (TauCeti.OrderedSimplicialChain.tupleChain ℤ g)
    rw [heq, tupleChain_cons_comp_perm,
      TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
      Units.smul_def, map_zsmul, joinVertex, Finsupp.linearCombination_single, one_smul]
  · have hni : ¬ Function.Injective (Fin.cons (orderedMaxVertexMap K σ) g) := fun h ↦
      hinj fun i j hij ↦ Fin.succ_injective _ (h (by simpa using hij))
    change TauCeti.OrderedSimplicialChain.tupleChain ℤ (Fin.cons (orderedMaxVertexMap K σ) g) =
      joinVertex (orderedMaxVertexMap K σ) n (TauCeti.OrderedSimplicialChain.tupleChain ℤ g)
    rw [TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hni,
      TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj, map_zero]

private def sdInt (K : PreAbstractSimplicialComplex α) :
    (n : ℕ) → TauCeti.OrderedSimplicialChain K.vertexComplex ℤ n →ₗ[ℤ]
      TauCeti.OrderedSimplicialChain (orderedBarycentricSubdivision K) ℤ n
  | 0 => Finsupp.linearCombination ℤ fun c ↦
      Finsupp.single (RealizationCell.vertex (orderedBarycentricSubdivision K) (faceOfCell c)) 1
  | n + 1 => Finsupp.linearCombination ℤ fun c ↦
      joinOp (faceOfCell c) n
        (sdInt K n (TauCeti.OrderedSimplicialChain.boundary ℤ n (Finsupp.single c 1)))

private theorem sdInt_zero_single (K : PreAbstractSimplicialComplex α)
    (c : K.vertexComplex.RealizationCell 0) :
    sdInt K 0 (Finsupp.single c 1) =
      Finsupp.single
        (RealizationCell.vertex (orderedBarycentricSubdivision K) (faceOfCell c)) 1 := by
  simp [sdInt]

private theorem sdInt_succ_single (K : PreAbstractSimplicialComplex α) (n : ℕ)
    (c : K.vertexComplex.RealizationCell (n + 1)) :
    sdInt K (n + 1) (Finsupp.single c 1) =
      joinOp (faceOfCell c) n
        (sdInt K n (TauCeti.OrderedSimplicialChain.boundary ℤ n (Finsupp.single c 1))) := by
  simp [sdInt]

private theorem supportedIn_sdInt_single (K : PreAbstractSimplicialComplex α) :
    ∀ (n : ℕ) (c : K.vertexComplex.RealizationCell n),
      SupportedIn (faceOfCell c) (sdInt K n (Finsupp.single c 1))
  | 0, c => by
    rw [sdInt_zero_single]
    exact SupportedIn.single _ _ fun τ hτ ↦ by
      rw [RealizationCell.vertex_val, Finset.mem_singleton] at hτ
      subst hτ
      exact Finset.Subset.rfl
  | n + 1, c => by
    rw [sdInt_succ_single]
    refine SupportedIn.joinOp ?_
    rw [TauCeti.OrderedSimplicialChain.boundary_single, map_sum]
    refine SupportedIn.sum _ _ fun j _ ↦ ?_
    rw [map_smul]
    exact SupportedIn.smul _
      ((supportedIn_sdInt_single K n (c.face j)).mono (faceOfCell_face_subset c j))

private theorem augChain_sdInt_zero (K : PreAbstractSimplicialComplex α)
    (z : TauCeti.OrderedSimplicialChain K.vertexComplex ℤ 0) :
    augChain (orderedBarycentricSubdivision K) (sdInt K 0 z) = augChain K.vertexComplex z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single c a => simp [sdInt, augChain]

private theorem boundary_comp_sdInt (K : PreAbstractSimplicialComplex α) :
    ∀ n : ℕ,
      TauCeti.OrderedSimplicialChain.boundary ℤ n ∘ₗ sdInt K (n + 1) =
        sdInt K n ∘ₗ TauCeti.OrderedSimplicialChain.boundary ℤ n
  | 0 => by
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sdInt_succ_single]
    have hsupp : SupportedIn (faceOfCell c)
        (sdInt K 0 (TauCeti.OrderedSimplicialChain.boundary ℤ 0 (Finsupp.single c 1))) := by
      rw [TauCeti.OrderedSimplicialChain.boundary_single, map_sum]
      exact SupportedIn.sum _ _ fun j _ ↦ by
        rw [map_smul]
        exact SupportedIn.smul _
          ((supportedIn_sdInt_single K 0 (c.face j)).mono (faceOfCell_face_subset c j))
    rw [boundary_joinOp_zero (faceOfCell c) hsupp, augChain_sdInt_zero]
    have haug : augChain K.vertexComplex
        (TauCeti.OrderedSimplicialChain.boundary ℤ 0 (Finsupp.single c 1)) = 0 := by
      simp [augChain]
    rw [haug, zero_smul, sub_zero]
  | n + 1 => by
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sdInt_succ_single]
    have hsupp : SupportedIn (faceOfCell c)
        (sdInt K (n + 1) (TauCeti.OrderedSimplicialChain.boundary ℤ (n + 1)
          (Finsupp.single c 1))) := by
      rw [TauCeti.OrderedSimplicialChain.boundary_single, map_sum]
      exact SupportedIn.sum _ _ fun j _ ↦ by
        rw [map_smul]
        exact SupportedIn.smul _
          ((supportedIn_sdInt_single K (n + 1) (c.face j)).mono (faceOfCell_face_subset c j))
    rw [boundary_joinOp_succ (faceOfCell c) hsupp]
    have hcomm := LinearMap.congr_fun (boundary_comp_sdInt K n)
      (TauCeti.OrderedSimplicialChain.boundary ℤ (n + 1) (Finsupp.single c 1))
    have hbb := LinearMap.congr_fun
      (TauCeti.OrderedSimplicialChain.boundary_boundary (K := K.vertexComplex) ℤ n)
      (Finsupp.single c 1)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hcomm hbb
    rw [hcomm, hbb, map_zero, map_zero, sub_zero]

private theorem orderedMaxVertexMap_faceOfCell {K : PreAbstractSimplicialComplex α} {n : ℕ}
    (c : K.vertexComplex.RealizationCell n) :
    orderedMaxVertexMap K (faceOfCell c) = c.vertexEmbedding (Fin.last n) := by
  apply Subtype.ext
  rw [orderedMaxVertexMap_apply]
  apply le_antisymm
  · rw [Finset.max'_le_iff]
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i, rfl⟩ := mem_vertexEmbedding_range c hv
    exact c.strictMono_vertexEmbedding.monotone (Fin.le_last i)
  · exact Finset.le_max' _ _ (Finset.mem_image_of_mem Subtype.val
      (c.vertexEmbedding_mem (Fin.last n)))

private theorem map_orderedMaxVertexMap_comp_sdInt (K : PreAbstractSimplicialComplex α) :
    ∀ n : ℕ,
      TauCeti.OrderedSimplicialChain.map ℤ (orderedMaxVertexMap K) n ∘ₗ sdInt K n = LinearMap.id
  | 0 => by
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply, sdInt_zero_single,
      TauCeti.OrderedSimplicialChain.map_single, one_smul]
    have hveq : (orderedMaxVertexMap K : OrderedFace K → K.vertices) ∘
        (RealizationCell.vertex (orderedBarycentricSubdivision K) (faceOfCell c)).vertexEmbedding =
        c.vertexEmbedding := by
      funext i
      fin_cases i
      simp only [Function.comp_apply, RealizationCell.vertexEmbedding_vertex]
      exact orderedMaxVertexMap_faceOfCell c
    rw [hveq, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding]
  | n + 1 => by
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply, sdInt_succ_single]
    have hsupp : SupportedIn (faceOfCell c)
        (sdInt K n (TauCeti.OrderedSimplicialChain.boundary ℤ n (Finsupp.single c 1))) := by
      rw [TauCeti.OrderedSimplicialChain.boundary_single, map_sum]
      exact SupportedIn.sum _ _ fun j _ ↦ by
        rw [map_smul]
        exact SupportedIn.smul _
          ((supportedIn_sdInt_single K n (c.face j)).mono (faceOfCell_face_subset c j))
    rw [map_orderedMaxVertexMap_joinOp (faceOfCell c) hsupp]
    have hih := LinearMap.congr_fun (map_orderedMaxVertexMap_comp_sdInt K n)
      (TauCeti.OrderedSimplicialChain.boundary ℤ n (Finsupp.single c 1))
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hih
    rw [hih, orderedMaxVertexMap_faceOfCell c, TauCeti.OrderedSimplicialChain.boundary_single,
      map_sum, Fin.sum_univ_castSucc]
    have hzero : ∑ i : Fin (n + 1),
        joinVertex (c.vertexEmbedding (Fin.last (n + 1))) n
          ((-1 : ℤ) ^ (i.castSucc : ℕ) • Finsupp.single (c.face i.castSucc) 1) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, joinVertex, Finsupp.linearCombination_single, one_smul]
      have hni : ¬ Function.Injective
          (Fin.cons (c.vertexEmbedding (Fin.last (n + 1)))
            (c.face i.castSucc).vertexEmbedding) := by
        intro hinj
        let fcons : Fin (n + 2) → K.vertices :=
          Fin.cons (c.vertexEmbedding (Fin.last (n + 1))) (c.face i.castSucc).vertexEmbedding
        have h0eq : fcons 0 = fcons (Fin.last n).succ := by
          simp [fcons]
        exact Fin.succ_ne_zero (Fin.last n) (hinj h0eq).symm
      rw [TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hni, smul_zero]
    rw [hzero, zero_add, map_smul, joinVertex, Finsupp.linearCombination_single, one_smul]
    have hcons : Fin.cons (c.vertexEmbedding (Fin.last (n + 1)))
        (c.face (Fin.last (n + 1))).vertexEmbedding =
        c.vertexEmbedding ∘ (Fin.last (n + 1)).cycleRange.symm := by
      funext j
      induction j using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Function.comp_apply]
        congr 1
        apply (Fin.last (n + 1)).cycleRange.injective
        simp [Fin.cycleRange_last]
      | succ j =>
        simp only [Fin.cons_succ, Function.comp_apply]
        rw [congrFun (RealizationCell.vertexEmbedding_face c (Fin.last (n + 1))) j]
        simp only [Function.comp_apply, Fin.succAbove_last]
        congr 1
        apply (Fin.last (n + 1)).cycleRange.injective
        simp
    rw [hcons, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp,
      Equiv.Perm.sign_symm, Fin.sign_cycleRange, Units.smul_def, smul_smul]
    simp only [Fin.val_last, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    rw [← pow_add, ← two_mul, pow_mul]; norm_num

private theorem supportedIn_sdInt_map_orderedMaxVertexMap (K : PreAbstractSimplicialComplex α)
    {n : ℕ} (d : (orderedBarycentricSubdivision K).RealizationCell n) :
    SupportedIn (topFace d)
      (sdInt K n
        (TauCeti.OrderedSimplicialChain.map ℤ (orderedMaxVertexMap K) n (Finsupp.single d 1))) := by
  rw [TauCeti.OrderedSimplicialChain.map_single, one_smul]
  let g : Fin (n + 1) → K.vertices :=
    (orderedMaxVertexMap K : OrderedFace K → K.vertices) ∘ d.vertexEmbedding
  by_cases hinj : Function.Injective g
  · have hgmem : @Finset.image _ _ LinearOrder.toDecidableEq g Finset.univ ∈ K.vertexComplex :=
      @SimplicialMap.image_comp_mem _ _ LinearOrder.toDecidableEq _ _ _ _ _
        (orderedMaxVertexMap K) _ (d.image_vertexEmbedding ▸ d.1.2)
    obtain ⟨e, π, heq⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj hgmem
    change SupportedIn (topFace d) (sdInt K n (TauCeti.OrderedSimplicialChain.tupleChain ℤ g))
    rw [heq, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
      map_zsmul]
    refine SupportedIn.smul _ ((supportedIn_sdInt_single K n e).mono ?_)
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨i, rfl⟩ := mem_vertexEmbedding_range e hw
    have hgi : g (π.symm i) = e.vertexEmbedding i := by simpa using congrFun heq (π.symm i)
    rw [← hgi]
    have hmem_face : (orderedMaxVertexMap K (d.vertexEmbedding (π.symm i))).1 ∈
        (d.vertexEmbedding (π.symm i)).toFace.1 := by
      rw [orderedMaxVertexMap_apply]; exact Finset.max'_mem _ _
    exact subset_topFace d (d.vertexEmbedding_mem (π.symm i)) hmem_face
  · change SupportedIn (topFace d) (sdInt K n (TauCeti.OrderedSimplicialChain.tupleChain ℤ g))
    rw [TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj, map_zero]
    exact SupportedIn.zero _

private def homotopyInt (K : PreAbstractSimplicialComplex α) :
    (n : ℕ) → TauCeti.OrderedSimplicialChain (orderedBarycentricSubdivision K) ℤ n →ₗ[ℤ]
      TauCeti.OrderedSimplicialChain (orderedBarycentricSubdivision K) ℤ (n + 1)
  | 0 => Finsupp.linearCombination ℤ fun d ↦
      joinOp (topFace d) 0
        (Finsupp.single d 1 -
          sdInt K 0
            (TauCeti.OrderedSimplicialChain.map ℤ (orderedMaxVertexMap K) 0 (Finsupp.single d 1)))
  | n + 1 => Finsupp.linearCombination ℤ fun d ↦
      joinOp (topFace d) (n + 1)
        (Finsupp.single d 1 -
          sdInt K (n + 1)
            (TauCeti.OrderedSimplicialChain.map ℤ (orderedMaxVertexMap K) (n + 1)
              (Finsupp.single d 1)) -
          homotopyInt K n (TauCeti.OrderedSimplicialChain.boundary ℤ n (Finsupp.single d 1)))

private theorem homotopyInt_zero_single (K : PreAbstractSimplicialComplex α)
    (d : (orderedBarycentricSubdivision K).RealizationCell 0) :
    homotopyInt K 0 (Finsupp.single d 1) =
      joinOp (topFace d) 0
        (Finsupp.single d 1 -
          sdInt K 0
            (TauCeti.OrderedSimplicialChain.map ℤ (orderedMaxVertexMap K) 0
              (Finsupp.single d 1))) := by
  simp [homotopyInt]

private theorem homotopyInt_succ_single (K : PreAbstractSimplicialComplex α) (n : ℕ)
    (d : (orderedBarycentricSubdivision K).RealizationCell (n + 1)) :
    homotopyInt K (n + 1) (Finsupp.single d 1) =
      joinOp (topFace d) (n + 1)
        (Finsupp.single d 1 -
          sdInt K (n + 1)
            (TauCeti.OrderedSimplicialChain.map ℤ (orderedMaxVertexMap K) (n + 1)
              (Finsupp.single d 1)) -
          homotopyInt K n (TauCeti.OrderedSimplicialChain.boundary ℤ n (Finsupp.single d 1))) := by
  simp [homotopyInt]

private theorem supportedIn_homotopyInt_single (K : PreAbstractSimplicialComplex α) :
    ∀ (n : ℕ) (d : (orderedBarycentricSubdivision K).RealizationCell n),
      SupportedIn (topFace d) (homotopyInt K n (Finsupp.single d 1))
  | 0, d => by
    rw [homotopyInt_zero_single]
    exact SupportedIn.joinOp
      ((SupportedIn.single d 1 fun _ hτ ↦ subset_topFace d hτ).sub
        (supportedIn_sdInt_map_orderedMaxVertexMap K d))
  | n + 1, d => by
    rw [homotopyInt_succ_single]
    refine SupportedIn.joinOp (((SupportedIn.single d 1 fun _ hτ ↦ subset_topFace d hτ).sub
      (supportedIn_sdInt_map_orderedMaxVertexMap K d)).sub ?_)
    rw [TauCeti.OrderedSimplicialChain.boundary_single, map_sum]
    refine SupportedIn.sum _ _ fun j _ ↦ ?_
    rw [map_smul]
    exact SupportedIn.smul _
      ((supportedIn_homotopyInt_single K n (d.face j)).mono (topFace_face_subset d j))

private theorem boundary_comp_homotopyInt_zero (K : PreAbstractSimplicialComplex α) :
    TauCeti.OrderedSimplicialChain.boundary ℤ 0 ∘ₗ homotopyInt K 0 =
      LinearMap.id -
        sdInt K 0 ∘ₗ TauCeti.OrderedSimplicialChain.map ℤ (orderedMaxVertexMap K) 0 := by
  refine Finsupp.lhom_ext' fun d ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, Finsupp.lsingle_apply,
    homotopyInt_zero_single]
  have hsupp : SupportedIn (topFace d)
      (Finsupp.single d 1 -
        sdInt K 0
          (TauCeti.OrderedSimplicialChain.map ℤ (orderedMaxVertexMap K) 0
            (Finsupp.single d 1))) :=
    (SupportedIn.single d 1 fun _ hτ ↦ subset_topFace d hτ).sub
      (supportedIn_sdInt_map_orderedMaxVertexMap K d)
  rw [boundary_joinOp_zero (topFace d) hsupp, map_sub, augChain_sdInt_zero]
  have haug_d : augChain (orderedBarycentricSubdivision K) (Finsupp.single d 1) = 1 := by
    simp [augChain]
  have haug_mu : augChain K.vertexComplex
      (TauCeti.OrderedSimplicialChain.map ℤ (orderedMaxVertexMap K) 0
        (Finsupp.single d 1)) = 1 := by
    have hveq : (orderedMaxVertexMap K : OrderedFace K → K.vertices) ∘ d.vertexEmbedding =
        (RealizationCell.vertex K.vertexComplex
          (orderedMaxVertexMap K (d.vertexEmbedding 0))).vertexEmbedding := by
      ext i; fin_cases i; simp
    rw [TauCeti.OrderedSimplicialChain.map_single, one_smul, hveq,
      TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding]
    simp [augChain]
  rw [haug_d, haug_mu, sub_self, zero_smul, sub_zero]

private theorem boundary_comp_homotopyInt_succ (K : PreAbstractSimplicialComplex α) :
    ∀ n : ℕ,
      TauCeti.OrderedSimplicialChain.boundary ℤ (n + 1) ∘ₗ homotopyInt K (n + 1) +
        homotopyInt K n ∘ₗ TauCeti.OrderedSimplicialChain.boundary ℤ n =
      LinearMap.id -
        sdInt K (n + 1) ∘ₗ
          TauCeti.OrderedSimplicialChain.map ℤ (orderedMaxVertexMap K) (n + 1) := by
  intro n
  refine Finsupp.lhom_ext' fun d ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    Finsupp.lsingle_apply, homotopyInt_succ_single]
  let w := Finsupp.single d 1 -
    sdInt K (n + 1)
      (TauCeti.OrderedSimplicialChain.map ℤ (orderedMaxVertexMap K) (n + 1) (Finsupp.single d 1)) -
    homotopyInt K n (TauCeti.OrderedSimplicialChain.boundary ℤ n (Finsupp.single d 1))
  have hsupp_w : SupportedIn (topFace d) w := by
    refine ((SupportedIn.single d 1 fun _ hτ ↦ subset_topFace d hτ).sub
      (supportedIn_sdInt_map_orderedMaxVertexMap K d)).sub ?_
    rw [TauCeti.OrderedSimplicialChain.boundary_single, map_sum]
    refine SupportedIn.sum _ _ fun j _ ↦ ?_
    rw [map_smul]
    exact SupportedIn.smul _
      ((supportedIn_homotopyInt_single K n (d.face j)).mono (topFace_face_subset d j))
  change TauCeti.OrderedSimplicialChain.boundary ℤ (n + 1) (joinOp (topFace d) (n + 1) w) +
      homotopyInt K n (TauCeti.OrderedSimplicialChain.boundary ℤ n (Finsupp.single d 1)) = _
  rw [boundary_joinOp_succ (topFace d) hsupp_w]
  have hdw : TauCeti.OrderedSimplicialChain.boundary ℤ n w = 0 := by
    simp only [w, map_sub]
    have hsd := LinearMap.congr_fun (boundary_comp_sdInt K n)
      (TauCeti.OrderedSimplicialChain.map ℤ (orderedMaxVertexMap K) (n + 1) (Finsupp.single d 1))
    have hmu := LinearMap.congr_fun
      (TauCeti.OrderedSimplicialChain.boundary_comp_map (R := ℤ) (orderedMaxVertexMap K) n)
      (Finsupp.single d 1)
    simp only [LinearMap.comp_apply] at hsd hmu
    rw [hsd, hmu]
    cases n with
    | zero =>
      have h0 := LinearMap.congr_fun (boundary_comp_homotopyInt_zero K)
        (TauCeti.OrderedSimplicialChain.boundary ℤ 0 (Finsupp.single d 1))
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at h0
      rw [h0, sub_self]
    | succ m =>
      have hm := LinearMap.congr_fun (boundary_comp_homotopyInt_succ K m)
        (TauCeti.OrderedSimplicialChain.boundary ℤ (m + 1) (Finsupp.single d 1))
      have hbb := LinearMap.congr_fun
        (TauCeti.OrderedSimplicialChain.boundary_boundary
          (K := orderedBarycentricSubdivision K) ℤ m) (Finsupp.single d 1)
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, LinearMap.zero_apply] at hm hbb
      rw [hbb, map_zero, add_zero] at hm; rw [hm, sub_self]
  rw [hdw, map_zero, sub_zero]; simp only [w, sub_add_cancel]

end ChainHomotopyInt

/-! ### 3. Base Change and Dualization over Arbitrary Rings `R` -/

section BaseChangeAndDual

private theorem finsupp_sum_finset_sum_index {ι A B : Type*} [AddCommMonoid B]
    (s : Finset ι) (f : ι → A →₀ ℤ) (g : A → ℤ → B)
    (hg0 : ∀ a, g a 0 = 0) (hgadd : ∀ a k₁ k₂, g a (k₁ + k₂) = g a k₁ + g a k₂) :
    (∑ i ∈ s, f i).sum g = ∑ i ∈ s, (f i).sum g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Finsupp.sum_zero_index]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finsupp.sum_add_index' hg0 hgadd, ih, Finset.sum_insert hat]

private def baseChangeInt {A B : Type u} (φ : (A →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ))
    (R : Type v) [Ring R] : (A →₀ R) →ₗ[R] (B →₀ R) :=
  Finsupp.linearCombination R fun a ↦
    (φ (Finsupp.single a 1)).mapRange (Int.cast : ℤ → R) Int.cast_zero

private theorem baseChangeInt_single {A B : Type u} (φ : (A →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ))
    (R : Type v) [Ring R] (a : A) (r : R) :
    baseChangeInt φ R (Finsupp.single a r) =
      r • (φ (Finsupp.single a 1)).mapRange (Int.cast : ℤ → R) Int.cast_zero := by
  simp [baseChangeInt]

private theorem baseChangeInt_id {A : Type u} (R : Type v) [Ring R] :
    baseChangeInt (LinearMap.id : (A →₀ ℤ) →ₗ[ℤ] (A →₀ ℤ)) R = LinearMap.id :=
  Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring (by simp [baseChangeInt_single])

private theorem baseChangeInt_add {A B : Type u} (φ ψ : (A →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ))
    (R : Type v) [Ring R] :
    baseChangeInt (φ + ψ) R = baseChangeInt φ R + baseChangeInt ψ R :=
  Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring (by ext; simp [baseChangeInt_single])

private theorem baseChangeInt_sub {A B : Type u} (φ ψ : (A →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ))
    (R : Type v) [Ring R] :
    baseChangeInt (φ - ψ) R = baseChangeInt φ R - baseChangeInt ψ R :=
  Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring (by ext; simp [baseChangeInt_single])

private theorem baseChangeInt_comp {A B C : Type u}
    (ψ : (B →₀ ℤ) →ₗ[ℤ] (C →₀ ℤ)) (φ : (A →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ))
    (R : Type v) [Ring R] :
    baseChangeInt (ψ.comp φ) R = (baseChangeInt ψ R).comp (baseChangeInt φ R) := by
  classical
  refine Finsupp.lhom_ext' fun a ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, baseChangeInt_single, one_smul]
  let z := φ (Finsupp.single a 1)
  have hz : z = ∑ b ∈ z.support, Finsupp.single b (z b) := (Finsupp.sum_single z).symm
  have h1 : ψ z = ∑ b ∈ z.support, (z b) • ψ (Finsupp.single b 1) := by
    conv_lhs => rw [hz]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hsb : Finsupp.single b (z b) = (z b) • Finsupp.single b 1 := by simp
    rw [hsb, map_smul]
  have h2 : z.mapRange (Int.cast : ℤ → R) Int.cast_zero =
      ∑ b ∈ z.support, Finsupp.single b (z b : R) := by
    ext b
    rw [Finsupp.mapRange_apply, Finsupp.finsetSum_apply]
    by_cases hb : b ∈ z.support
    · rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hcb; simp [hcb]
      · intro h; exact (h hb).elim
    · rw [Finsupp.notMem_support_iff.mp hb, Int.cast_zero]
      exact (Finset.sum_eq_zero fun c hc ↦ by
        have hcb : c ≠ b := fun h ↦ hb (h ▸ hc)
        simp [hcb]).symm
  change (ψ z).mapRange (Int.cast : ℤ → R) Int.cast_zero =
    baseChangeInt ψ R (z.mapRange (Int.cast : ℤ → R) Int.cast_zero)
  rw [h1, h2, map_sum]
  ext c
  rw [Finsupp.mapRange_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [baseChangeInt_single, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.mapRange_apply,
    smul_eq_mul, smul_eq_mul, Int.cast_mul]

private theorem baseChangeInt_boundary {ι : Type u} [LinearOrder ι]
    (A : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ) :
    baseChangeInt (TauCeti.OrderedSimplicialChain.boundary (K := A) ℤ n) R =
      TauCeti.OrderedSimplicialChain.boundary (K := A) R n := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  ext d
  change (baseChangeInt (TauCeti.OrderedSimplicialChain.boundary (K := A) ℤ n) R
      (Finsupp.single c 1)) d =
    (TauCeti.OrderedSimplicialChain.boundary (K := A) R n (Finsupp.single c 1)) d
  simp only [baseChangeInt_single, one_smul, Finsupp.mapRange_apply,
    TauCeti.OrderedSimplicialChain.boundary_single, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

private theorem baseChangeInt_map {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
    {A : AbstractSimplicialComplex ι} {B : AbstractSimplicialComplex κ}
    (f : SimplicialMap A.toPreAbstractSimplicialComplex B.toPreAbstractSimplicialComplex)
    (R : Type v) [Ring R] (n : ℕ) :
    baseChangeInt (TauCeti.OrderedSimplicialChain.map ℤ f n) R =
      TauCeti.OrderedSimplicialChain.map R f n := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  change baseChangeInt (TauCeti.OrderedSimplicialChain.map ℤ f n) R (Finsupp.single c 1) =
    TauCeti.OrderedSimplicialChain.map R f n (Finsupp.single c 1)
  simp only [baseChangeInt_single, one_smul, TauCeti.OrderedSimplicialChain.map_single]
  let g := f ∘ c.vertexEmbedding
  by_cases hinj : Function.Injective g
  · have hg : Finset.univ.image g ∈ B := f.image_comp_mem (c.image_vertexEmbedding ▸ c.1.2)
    obtain ⟨e, π, heq⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj hg
    change (TauCeti.OrderedSimplicialChain.tupleChain ℤ g).mapRange (Int.cast : ℤ → R)
        Int.cast_zero = TauCeti.OrderedSimplicialChain.tupleChain R g
    rw [heq, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp,
      TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp]
    ext d
    simp only [Finsupp.mapRange_apply, Units.smul_def, Finsupp.smul_apply, Finsupp.single_apply,
      zsmul_eq_mul]
    split_ifs <;> simp
  · change (TauCeti.OrderedSimplicialChain.tupleChain ℤ g).mapRange (Int.cast : ℤ → R)
        Int.cast_zero = TauCeti.OrderedSimplicialChain.tupleChain R g
    rw [TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj,
      TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj]
    ext d; simp

private def dualOfInt {A B : Type u} (φ : (A →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ))
    (R : Type v) [Ring R] : (B → R) →ₗ[R] (A → R) where
  toFun y a := (φ (Finsupp.single a 1)).sum fun b k ↦ (k : R) * y b
  map_add' y₁ y₂ := by
    ext a
    simp only [Pi.add_apply, Finsupp.sum, mul_add, Finset.sum_add_distrib]
  map_smul' r y := by
    ext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← mul_assoc, Int.cast_comm, mul_assoc]

private theorem dualOfInt_id {A : Type u} (R : Type v) [Ring R] :
    dualOfInt (LinearMap.id : (A →₀ ℤ) →ₗ[ℤ] (A →₀ ℤ)) R = LinearMap.id := by
  ext y a; simp [dualOfInt]

private theorem dualOfInt_add {A B : Type u} (φ ψ : (A →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ))
    (R : Type v) [Ring R] :
    dualOfInt (φ + ψ) R = dualOfInt φ R + dualOfInt ψ R := by
  ext y a
  simp only [dualOfInt, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul])

private theorem dualOfInt_sub {A B : Type u} (φ ψ : (A →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ))
    (R : Type v) [Ring R] :
    dualOfInt (φ - ψ) R = dualOfInt φ R - dualOfInt ψ R := by
  ext y a
  simp only [dualOfInt, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, Pi.sub_apply]
  exact Finsupp.sum_sub_index (fun _ _ _ ↦ by simp [sub_mul])

private theorem dualOfInt_comp {A B C : Type u}
    (ψ : (B →₀ ℤ) →ₗ[ℤ] (C →₀ ℤ)) (φ : (A →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ))
    (R : Type v) [Ring R] :
    dualOfInt (ψ.comp φ) R = (dualOfInt φ R).comp (dualOfInt ψ R) := by
  classical
  ext y a
  simp only [dualOfInt, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
  let z := φ (Finsupp.single a 1)
  have hz : z = ∑ b ∈ z.support, (z b) • Finsupp.single b 1 := by
    conv_lhs => rw [← Finsupp.sum_single z]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  change (ψ z).sum (fun c k ↦ (k : R) * y c) =
    z.sum (fun b k ↦ (k : R) * (ψ (Finsupp.single b 1)).sum (fun c m ↦ (m : R) * y c))
  conv_lhs => rw [hz, map_sum]
  rw [finsupp_sum_finset_sum_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul]),
    Finsupp.sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ by rw [smul_eq_mul, Int.cast_mul, mul_assoc]

private theorem dualOfInt_boundary {ι : Type u} [LinearOrder ι]
    (A : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ) :
    dualOfInt (TauCeti.OrderedSimplicialChain.boundary (K := A) ℤ n) R =
      A.orderedCoboundary R n := by
  ext x c
  simp only [dualOfInt, LinearMap.coe_mk, AddHom.coe_mk,
    AbstractSimplicialComplex.orderedCoboundary_apply,
    TauCeti.OrderedSimplicialChain.boundary_single]
  rw [finsupp_sum_finset_sum_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul])]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single_index (by simp)]
  simp

private theorem dualOfInt_map {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
    {A : AbstractSimplicialComplex ι} {B : AbstractSimplicialComplex κ}
    (f : SimplicialMap A.toPreAbstractSimplicialComplex B.toPreAbstractSimplicialComplex)
    (R : Type v) [Ring R] (n : ℕ) :
    dualOfInt (TauCeti.OrderedSimplicialChain.map ℤ f n) R =
      AbstractSimplicialComplex.cochainMap R f n := by
  ext y c
  simp only [dualOfInt, LinearMap.coe_mk, AddHom.coe_mk,
    AbstractSimplicialComplex.cochainMap_apply, TauCeti.OrderedSimplicialChain.map_single, one_smul]
  let g := f ∘ c.vertexEmbedding
  by_cases hinj : Function.Injective g
  · have hg : Finset.univ.image g ∈ B := f.image_comp_mem (c.image_vertexEmbedding ▸ c.1.2)
    obtain ⟨e, π, heq⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj hg
    change (TauCeti.OrderedSimplicialChain.tupleChain ℤ g).sum (fun b k ↦ (k : R) * y b) =
      B.cochainEval R n y (TauCeti.OrderedSimplicialChain.tupleChain R g)
    rw [heq, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp,
      TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
      Units.smul_def, Finsupp.smul_single, Finsupp.smul_single, zsmul_eq_mul, zsmul_eq_mul,
      mul_one, mul_one, Finsupp.sum_single_index (by simp),
      AbstractSimplicialComplex.cochainEval_single]
    simp
  · change (TauCeti.OrderedSimplicialChain.tupleChain ℤ g).sum (fun b k ↦ (k : R) * y b) =
      B.cochainEval R n y (TauCeti.OrderedSimplicialChain.tupleChain R g)
    rw [TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj,
      TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj, map_zero]
    simp

end BaseChangeAndDual

/-! ### 4. Public Subdivision Chain and Cochain Homotopy over Any Ring `R` -/

section OrderedChainAndCochainHomotopy

variable {α : Type u} [LinearOrder α]

/-- The explicit combinatorial barycentric subdivision chain map
`sd_n : C_n(K.vertexComplex; R) →ₗ[R] C_n(orderedBarycentricSubdivision K; R)`. -/
def orderedSubdivisionChainMap (K : PreAbstractSimplicialComplex α) (R : Type v) [Ring R]
    (n : ℕ) :
    TauCeti.OrderedSimplicialChain K.vertexComplex R n →ₗ[R]
      TauCeti.OrderedSimplicialChain (orderedBarycentricSubdivision K) R n :=
  baseChangeInt (sdInt K n) R

/-- `orderedSubdivisionChainMap` commutes with the ordered simplicial boundary. -/
theorem boundary_comp_orderedSubdivisionChainMap (K : PreAbstractSimplicialComplex α)
    (R : Type v) [Ring R] (n : ℕ) :
    TauCeti.OrderedSimplicialChain.boundary R n ∘ₗ orderedSubdivisionChainMap K R (n + 1) =
      orderedSubdivisionChainMap K R n ∘ₗ TauCeti.OrderedSimplicialChain.boundary R n := by
  rw [orderedSubdivisionChainMap, orderedSubdivisionChainMap,
    ← baseChangeInt_boundary (orderedBarycentricSubdivision K) R n,
    ← baseChangeInt_boundary K.vertexComplex R n,
    ← baseChangeInt_comp, ← baseChangeInt_comp, boundary_comp_sdInt]

/-- `orderedMaxVertexMap` is a strict left inverse to `orderedSubdivisionChainMap` on chains. -/
theorem map_orderedMaxVertexMap_comp_orderedSubdivisionChainMap
    (K : PreAbstractSimplicialComplex α) (R : Type v) [Ring R] (n : ℕ) :
    TauCeti.OrderedSimplicialChain.map R (orderedMaxVertexMap K) n ∘ₗ
        orderedSubdivisionChainMap K R n = LinearMap.id := by
  rw [orderedSubdivisionChainMap, ← baseChangeInt_map, ← baseChangeInt_comp,
    map_orderedMaxVertexMap_comp_sdInt, baseChangeInt_id]

/-- Explicit combinatorial chain homotopy
`T_n : C_n(orderedBarycentricSubdivision K; R) →ₗ[R] C_{n+1}(orderedBarycentricSubdivision K; R)`
between `id` and `sd ∘ μ_*`. -/
def orderedSubdivisionChainHomotopy (K : PreAbstractSimplicialComplex α) (R : Type v) [Ring R]
    (n : ℕ) :
    TauCeti.OrderedSimplicialChain (orderedBarycentricSubdivision K) R n →ₗ[R]
      TauCeti.OrderedSimplicialChain (orderedBarycentricSubdivision K) R (n + 1) :=
  baseChangeInt (homotopyInt K n) R

/-- Degree-`0` chain homotopy equation `∂_0 ∘ T_0 = id - sd_0 ∘ μ_0`. -/
theorem orderedSubdivisionChainHomotopy_zero (K : PreAbstractSimplicialComplex α)
    (R : Type v) [Ring R] :
    TauCeti.OrderedSimplicialChain.boundary R 0 ∘ₗ orderedSubdivisionChainHomotopy K R 0 =
      LinearMap.id -
        orderedSubdivisionChainMap K R 0 ∘ₗ
          TauCeti.OrderedSimplicialChain.map R (orderedMaxVertexMap K) 0 := by
  rw [orderedSubdivisionChainHomotopy, orderedSubdivisionChainMap,
    ← baseChangeInt_boundary (orderedBarycentricSubdivision K) R 0,
    ← baseChangeInt_map, ← baseChangeInt_comp, ← baseChangeInt_comp, ← baseChangeInt_id,
    ← baseChangeInt_sub, boundary_comp_homotopyInt_zero]

/-- Positive-degree chain homotopy equation
`∂_{n+1} ∘ T_{n+1} + T_n ∘ ∂_n = id - sd_{n+1} ∘ μ_{n+1}`. -/
theorem orderedSubdivisionChainHomotopy_succ (K : PreAbstractSimplicialComplex α)
    (R : Type v) [Ring R] (n : ℕ) :
    TauCeti.OrderedSimplicialChain.boundary R (n + 1) ∘ₗ
        orderedSubdivisionChainHomotopy K R (n + 1) +
      orderedSubdivisionChainHomotopy K R n ∘ₗ TauCeti.OrderedSimplicialChain.boundary R n =
      LinearMap.id -
        orderedSubdivisionChainMap K R (n + 1) ∘ₗ
          TauCeti.OrderedSimplicialChain.map R (orderedMaxVertexMap K) (n + 1) := by
  rw [orderedSubdivisionChainHomotopy, orderedSubdivisionChainHomotopy,
    orderedSubdivisionChainMap,
    ← baseChangeInt_boundary (orderedBarycentricSubdivision K) R (n + 1),
    ← baseChangeInt_boundary (orderedBarycentricSubdivision K) R n,
    ← baseChangeInt_map, ← baseChangeInt_comp, ← baseChangeInt_comp, ← baseChangeInt_comp,
    ← baseChangeInt_add, ← baseChangeInt_id, ← baseChangeInt_sub, boundary_comp_homotopyInt_succ]

/-- The explicit combinatorial barycentric subdivision cochain map
`sd^# : C^n(orderedBarycentricSubdivision K; R) →ₗ[R] C^n(K; R)`, obtained by dualizing the
integral subdivision chain map `sd_n` over any associative unital ring `R`. -/
def orderedSubdivisionCochainMap (K : PreAbstractSimplicialComplex α) (R : Type v) [Ring R]
    (n : ℕ) :
    (orderedBarycentricSubdivision K).OrderedSimplicialCochain R n →ₗ[R]
      OrderedSimplicialCochain K R n :=
  dualOfInt (sdInt K n) R

/-- `orderedSubdivisionCochainMap` commutes with the ordered simplicial coboundary. -/
theorem orderedCoboundary_comp_orderedSubdivisionCochainMap
    (K : PreAbstractSimplicialComplex α) (R : Type v) [Ring R] (n : ℕ) :
    (K.vertexComplex.orderedCoboundary R n).comp (orderedSubdivisionCochainMap K R n) =
      (orderedSubdivisionCochainMap K R (n + 1)).comp
        ((orderedBarycentricSubdivision K).orderedCoboundary R n) := by
  rw [orderedSubdivisionCochainMap, orderedSubdivisionCochainMap,
    ← dualOfInt_boundary K.vertexComplex R n,
    ← dualOfInt_boundary (orderedBarycentricSubdivision K) R n,
    ← dualOfInt_comp, ← dualOfInt_comp, boundary_comp_sdInt]

/-- `orderedSubdivisionCochainMap` is a strict left inverse to the pullback along
`orderedMaxVertexMap K`. -/
theorem orderedSubdivisionCochainMap_comp_cochainMap
    (K : PreAbstractSimplicialComplex α) (R : Type v) [Ring R] (n : ℕ) :
    (orderedSubdivisionCochainMap K R n).comp
        (AbstractSimplicialComplex.cochainMap R (orderedMaxVertexMap K) n) = LinearMap.id := by
  rw [orderedSubdivisionCochainMap, ← dualOfInt_map, ← dualOfInt_comp,
    map_orderedMaxVertexMap_comp_sdInt, dualOfInt_id]

/-- Explicit combinatorial cochain homotopy
`T^# : C^{n+1}(orderedBarycentricSubdivision K; R) →ₗ[R] C^n(orderedBarycentricSubdivision K; R)`
between `id` and `μ^# ∘ sd^#`. -/
def orderedSubdivisionCochainHomotopy (K : PreAbstractSimplicialComplex α) (R : Type v) [Ring R]
    (n : ℕ) :
    (orderedBarycentricSubdivision K).OrderedSimplicialCochain R (n + 1) →ₗ[R]
      (orderedBarycentricSubdivision K).OrderedSimplicialCochain R n :=
  dualOfInt (homotopyInt K n) R

/-- Degree-`0` cochain homotopy equation `T^#_0 ∘ δ^0 = id - μ^#_0 ∘ sd^#_0`. -/
theorem orderedSubdivisionCochainHomotopy_zero (K : PreAbstractSimplicialComplex α)
    (R : Type v) [Ring R] :
    (orderedSubdivisionCochainHomotopy K R 0).comp
        ((orderedBarycentricSubdivision K).orderedCoboundary R 0) =
      LinearMap.id -
        (AbstractSimplicialComplex.cochainMap R (orderedMaxVertexMap K) 0).comp
          (orderedSubdivisionCochainMap K R 0) := by
  rw [orderedSubdivisionCochainHomotopy, orderedSubdivisionCochainMap,
    ← dualOfInt_boundary (orderedBarycentricSubdivision K) R 0, ← dualOfInt_map,
    ← dualOfInt_comp, ← dualOfInt_comp, ← dualOfInt_id, ← dualOfInt_sub,
    boundary_comp_homotopyInt_zero]

/-- Positive-degree cochain homotopy equation
`T^#_{n+1} ∘ δ^{n+1} + δ^n ∘ T^#_n = id - μ^#_{n+1} ∘ sd^#_{n+1}`. -/
theorem orderedSubdivisionCochainHomotopy_succ (K : PreAbstractSimplicialComplex α)
    (R : Type v) [Ring R] (n : ℕ) :
    (orderedSubdivisionCochainHomotopy K R (n + 1)).comp
        ((orderedBarycentricSubdivision K).orderedCoboundary R (n + 1)) +
      ((orderedBarycentricSubdivision K).orderedCoboundary R n).comp
        (orderedSubdivisionCochainHomotopy K R n) =
      LinearMap.id -
        (AbstractSimplicialComplex.cochainMap R (orderedMaxVertexMap K) (n + 1)).comp
          (orderedSubdivisionCochainMap K R (n + 1)) := by
  rw [orderedSubdivisionCochainHomotopy, orderedSubdivisionCochainHomotopy,
    orderedSubdivisionCochainMap,
    ← dualOfInt_boundary (orderedBarycentricSubdivision K) R (n + 1),
    ← dualOfInt_boundary (orderedBarycentricSubdivision K) R n,
    ← dualOfInt_map, ← dualOfInt_comp, ← dualOfInt_comp, ← dualOfInt_comp, ← dualOfInt_add,
    ← dualOfInt_id, ← dualOfInt_sub, boundary_comp_homotopyInt_succ]

end OrderedChainAndCochainHomotopy

end PreAbstractSimplicialComplex
