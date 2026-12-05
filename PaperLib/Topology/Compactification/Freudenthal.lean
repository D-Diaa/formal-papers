module

public import PaperLib.Topology.Compactification.EndSpace
public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.FilledHull

/-!
# The Freudenthal End Compactification

Building on the zero-dimensional end-space topology on `TauCeti.EndComponents X`
(`PaperLib.Topology.Compactification.EndSpace`), this module constructs Freudenthal's 1931 end
compactification `FreudenthalEndSpace X` (`X ⊕ TauCeti.EndComponents X`):

1. **Topological well-definedness and dense open embedding**: `FreudenthalEndSpace X` is equipped
   with the Freudenthal topology via `FreudenthalEndSpace.basicNhds`. For every topological space
   `X`, `FreudenthalEndSpace.inl : X → FreudenthalEndSpace X` is a dense open embedding.
2. **Subspace topology on the remainder**: `FreudenthalEndSpace.inr` is continuous onto the closed
   remainder `(range inl)ᶜ` unconditionally, and on locally connected Hausdorff spaces it is a
   closed topological embedding inducing `FreudenthalEndSpace.endComponentsHomeomorphRemainder`.
3. **Compactness, Hausdorffness, and `ℝ` specialization**: on locally connected weakly locally
   compact Hausdorff spaces `FreudenthalEndSpace X` is Hausdorff, and when `X` is also preconnected
   and σ-compact it is compact; for `X = ℝ`, `freudenthalRealHomeomorphEReal` identifies
   `FreudenthalEndSpace ℝ ≃ₜ EReal` with a two-point remainder.
4. **Proper functoriality**: every Bourbaki-proper map `f : C(X, Y)` into a weakly locally compact
   σ-compact space `Y` extends continuously to `FreudenthalEndSpace.map f hf`.

## Main declarations

- `FreudenthalEndSpace`, `FreudenthalEndSpace.inl`, `FreudenthalEndSpace.inr`,
  `FreudenthalEndSpace.elim`, `FreudenthalEndSpace.basicNhds`,
  `FreudenthalEndSpace.instTopologicalSpace`.
- `FreudenthalEndSpace.isOpen_basicNhds`, `FreudenthalEndSpace.isOpenEmbedding_inl`,
  `FreudenthalEndSpace.denseRange_inl`, `FreudenthalEndSpace.isDenseEmbedding_inl`,
  `FreudenthalEndSpace.continuous_inr`, `FreudenthalEndSpace.isClosedEmbedding_inr`,
  `FreudenthalEndSpace.endComponentsHomeomorphRemainder`.
- `FreudenthalEndSpace.instT2Space`, `FreudenthalEndSpace.instCompactSpace`,
  `FreudenthalEndSpace.map`, `freudenthalRealHomeomorphEReal`,
  `FreudenthalEndSpace.natCard_compl_range_inl_real`.
-/

@[expose] public section

open CategoryTheory Filter Set Topology

universe u v w

/-! ### 5. The Freudenthal End Space `FreudenthalEndSpace X` -/

section FreudenthalEndSpace

variable {X : Type u} [TopologicalSpace X]

variable (X) in
/-- The **Freudenthal end space** (or Freudenthal compactification carrier) of a topological space
`X`, formed as the disjoint union `X ⊕ TauCeti.EndComponents X` of `X` with its space of ends. -/
def FreudenthalEndSpace : Type u := X ⊕ TauCeti.EndComponents X

namespace FreudenthalEndSpace

/-- Canonical inclusion of an interior point `x : X` into `FreudenthalEndSpace X`. -/
@[coe, match_pattern] def inl (x : X) : FreudenthalEndSpace X := Sum.inl x

/-- Canonical inclusion of an end `e : TauCeti.EndComponents X` into `FreudenthalEndSpace X`. -/
@[match_pattern] def inr (e : TauCeti.EndComponents X) : FreudenthalEndSpace X := Sum.inr e

/-- Coercion from `X` to `FreudenthalEndSpace X` via `inl`. -/
instance instCoeTC : CoeTC X (FreudenthalEndSpace X) := ⟨inl⟩

/-- `FreudenthalEndSpace X` is nonempty whenever `X` is nonempty. -/
instance instNonemptyOfLeft [Nonempty X] : Nonempty (FreudenthalEndSpace X) :=
  ⟨inl (Classical.arbitrary X)⟩

/-- `FreudenthalEndSpace X` is inhabited whenever `X` is inhabited. -/
instance instInhabitedOfLeft [Inhabited X] : Inhabited (FreudenthalEndSpace X) := ⟨inl default⟩

/-- Recursor for `FreudenthalEndSpace X` splitting into `inl x` and `inr e`. -/
@[elab_as_elim, induction_eliminator, cases_eliminator]
protected def rec {C : FreudenthalEndSpace X → Sort*} (inl : ∀ x : X, C (inl x))
    (inr : ∀ e : TauCeti.EndComponents X, C (inr e)) : ∀ z : FreudenthalEndSpace X, C z
  | .inl x => inl x
  | .inr e => inr e

/-- Case elimination out of `FreudenthalEndSpace X`. -/
def elim {α : Sort*} (f : X → α) (g : TauCeti.EndComponents X → α) :
    FreudenthalEndSpace X → α := Sum.elim f g

/-- Definitional unfolding of `FreudenthalEndSpace.elim`. -/
theorem elim_def {α : Sort*} (f : X → α) (g : TauCeti.EndComponents X → α) :
    elim f g = Sum.elim f g := rfl

@[simp, grind =]
theorem elim_inl {α : Sort*} (f : X → α) (g : TauCeti.EndComponents X → α) (x : X) :
    elim f g (inl x) = f x := rfl

@[simp, grind =]
theorem elim_inr {α : Sort*} (f : X → α) (g : TauCeti.EndComponents X → α)
    (e : TauCeti.EndComponents X) : elim f g (inr e) = g e := rfl

/-- The canonical inclusion `inl : X → FreudenthalEndSpace X` is injective. -/
theorem inl_injective : Function.Injective (inl : X → FreudenthalEndSpace X) := Sum.inl_injective

/-- The canonical inclusion `inr : TauCeti.EndComponents X → FreudenthalEndSpace X` is injective. -/
theorem inr_injective :
    Function.Injective (inr : TauCeti.EndComponents X → FreudenthalEndSpace X) := Sum.inr_injective

@[simp, norm_cast, grind =]
theorem inl_inj {x y : X} : (inl x : FreudenthalEndSpace X) = inl y ↔ x = y := inl_injective.eq_iff

@[simp, grind =]
theorem inr_inj {e₁ e₂ : TauCeti.EndComponents X} :
    (inr e₁ : FreudenthalEndSpace X) = inr e₂ ↔ e₁ = e₂ := inr_injective.eq_iff

@[simp]
theorem inl_ne_inr {x : X} {e : TauCeti.EndComponents X} :
    (inl x : FreudenthalEndSpace X) ≠ inr e := Sum.inl_ne_inr

@[simp]
theorem inr_ne_inl {e : TauCeti.EndComponents X} {x : X} :
    (inr e : FreudenthalEndSpace X) ≠ inl x := Sum.inr_ne_inl

/-- The ranges of `inl` and `inr` are complementary subsets of `FreudenthalEndSpace X`. -/
theorem isCompl_range_inl_range_inr :
    IsCompl (range (inl : X → FreudenthalEndSpace X))
      (range (inr : TauCeti.EndComponents X → FreudenthalEndSpace X)) :=
  Set.isCompl_range_inl_range_inr

@[simp]
theorem compl_range_inl :
    (range (inl : X → FreudenthalEndSpace X))ᶜ =
      range (inr : TauCeti.EndComponents X → FreudenthalEndSpace X) :=
  isCompl_range_inl_range_inr.compl_eq

@[simp]
theorem preimage_inl_image_inl (s : Set X) :
    (inl : X → FreudenthalEndSpace X) ⁻¹' (inl '' s) = s := inl_injective.preimage_image s

/-- Basic extended neighborhood `basicNhds hK U = inl '' U ∪ inr '' {e | e(K) ⊆ U}` in
`FreudenthalEndSpace X`. -/
noncomputable def basicNhds {K : Set X} (hK : IsCompact K) (U : Set X) :
    Set (FreudenthalEndSpace X) :=
  inl '' U ∪ inr '' {e : TauCeti.EndComponents X | e.componentSet hK ⊆ U}

/-- Definitional unfolding of `FreudenthalEndSpace.basicNhds`. -/
theorem basicNhds_def {K : Set X} (hK : IsCompact K) (U : Set X) :
    basicNhds hK U =
      inl '' U ∪ inr '' {e : TauCeti.EndComponents X | e.componentSet hK ⊆ U} := rfl

@[simp, grind =]
theorem inl_mem_basicNhds_iff {K : Set X} {hK : IsCompact K} {U : Set X} {x : X} :
    inl x ∈ basicNhds hK U ↔ x ∈ U := by simp [basicNhds_def]

@[simp, grind =]
theorem inr_mem_basicNhds_iff {K : Set X} {hK : IsCompact K} {U : Set X}
    {e : TauCeti.EndComponents X} :
    inr e ∈ basicNhds hK U ↔ e.componentSet hK ⊆ U := by simp [basicNhds_def]

@[simp]
theorem preimage_inl_basicNhds {K : Set X} (hK : IsCompact K) (U : Set X) :
    (inl : X → FreudenthalEndSpace X) ⁻¹' basicNhds hK U = U := by ext x; simp

@[simp]
theorem preimage_inr_basicNhds {K : Set X} (hK : IsCompact K) (U : Set X) :
    (inr : TauCeti.EndComponents X → FreudenthalEndSpace X) ⁻¹' basicNhds hK U =
      {e | e.componentSet hK ⊆ U} := by ext e; simp

/-- Disjointness of `basicNhds` when the underlying sets in `X` are disjoint. -/
theorem disjoint_basicNhds {K₁ K₂ : Set X} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    {U₁ U₂ : Set X} (hd : Disjoint U₁ U₂) :
    Disjoint (basicNhds hK₁ U₁) (basicNhds hK₂ U₂) := by
  refine disjoint_left.2 fun z hz₁ hz₂ ↦ ?_
  induction z with
  | inl x =>
    exact hd.notMem_of_mem_left (inl_mem_basicNhds_iff.1 hz₁) (inl_mem_basicNhds_iff.1 hz₂)
  | inr e =>
    obtain ⟨x, hx⟩ := e.componentSet_nonempty (hK₁.union hK₂)
    exact hd.notMem_of_mem_left
      (inr_mem_basicNhds_iff.1 hz₁ (e.componentSet_anti hK₁ (hK₁.union hK₂) subset_union_left hx))
      (inr_mem_basicNhds_iff.1 hz₂ (e.componentSet_anti hK₂ (hK₁.union hK₂) subset_union_right hx))

/-- The **Freudenthal topology** on `FreudenthalEndSpace X`: `s` is open iff `inl ⁻¹' s` is open in
`X` and every end `inr e ∈ s` admits a compact set `K ⊆ X` and an open set `U ⊆ X` disjoint from
`K` and clopen in `↥Kᶜ` such that `e(K) ⊆ U` and `basicNhds hK U ⊆ s`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (FreudenthalEndSpace X) where
  IsOpen s :=
    IsOpen ((inl : X → FreudenthalEndSpace X) ⁻¹' s) ∧
      ∀ e : TauCeti.EndComponents X, inr e ∈ s →
        ∃ (K : Set X) (hK : IsCompact K) (U : Set X),
          IsOpen U ∧ Disjoint U K ∧ IsClopen ((Subtype.val : ↥Kᶜ → X) ⁻¹' U) ∧
            e.componentSet hK ⊆ U ∧ basicNhds hK U ⊆ s
  isOpen_univ :=
    ⟨isOpen_univ, fun _ _ ↦ ⟨∅, isCompact_empty, univ, isOpen_univ, disjoint_empty _,
      isClopen_univ, subset_univ _, subset_univ _⟩⟩
  isOpen_inter := by
    rintro s₁ s₂ ⟨ho₁, he₁⟩ ⟨ho₂, he₂⟩
    refine ⟨ho₁.inter ho₂, fun e ⟨hm₁, hm₂⟩ ↦ ?_⟩
    obtain ⟨K₁, hK₁, U₁, hU₁o, hd₁, hU₁c, heU₁, hb₁⟩ := he₁ e hm₁
    obtain ⟨K₂, hK₂, U₂, hU₂o, hd₂, hU₂c, heU₂, hb₂⟩ := he₂ e hm₂
    let K := K₁ ∪ K₂
    have hK : IsCompact K := hK₁.union hK₂
    let U := U₁ ∩ U₂
    have hUc : IsClopen ((Subtype.val : ↥Kᶜ → X) ⁻¹' U) := by
      have hp₁ : (Subtype.val : ↥Kᶜ → X) ⁻¹' U₁ =
          inclusion (compl_subset_compl.2 subset_union_left) ⁻¹'
            ((Subtype.val : ↥K₁ᶜ → X) ⁻¹' U₁) := rfl
      have hp₂ : (Subtype.val : ↥Kᶜ → X) ⁻¹' U₂ =
          inclusion (compl_subset_compl.2 subset_union_right) ⁻¹'
            ((Subtype.val : ↥K₂ᶜ → X) ⁻¹' U₂) := rfl
      rw [preimage_inter, hp₁, hp₂]
      exact (hU₁c.preimage (continuous_inclusion _)).inter
        (hU₂c.preimage (continuous_inclusion _))
    refine ⟨K, hK, U, hU₁o.inter hU₂o,
      (hd₁.mono_left inter_subset_left).union_right (hd₂.mono_left inter_subset_right), hUc,
      subset_inter ((e.componentSet_anti hK₁ hK subset_union_left).trans heU₁)
        ((e.componentSet_anti hK₂ hK subset_union_right).trans heU₂),
      fun z hz ↦ ?_⟩
    induction z with
    | inl x =>
      obtain ⟨hx₁, hx₂⟩ := inl_mem_basicNhds_iff.1 hz
      exact ⟨hb₁ (inl_mem_basicNhds_iff.2 hx₁), hb₂ (inl_mem_basicNhds_iff.2 hx₂)⟩
    | inr e' =>
      have he'U : e'.componentSet hK ⊆ U := inr_mem_basicNhds_iff.1 hz
      obtain ⟨x, hx⟩ := e'.componentSet_nonempty hK
      exact ⟨hb₁ (inr_mem_basicNhds_iff.2 <|
          (TauCeti.EndComponents.componentSet_subset_iff_of_isClopen hK₁ hU₁c).2
            ⟨x, e'.componentSet_anti hK₁ hK subset_union_left hx, (he'U hx).1⟩),
        hb₂ (inr_mem_basicNhds_iff.2 <|
          (TauCeti.EndComponents.componentSet_subset_iff_of_isClopen hK₂ hU₂c).2
            ⟨x, e'.componentSet_anti hK₂ hK subset_union_right hx, (he'U hx).2⟩)⟩
  isOpen_sUnion := by
    intro S hS
    refine ⟨by rw [preimage_sUnion]; exact isOpen_biUnion fun s hs ↦ (hS s hs).1, ?_⟩
    rintro e ⟨s, hsS, hes⟩
    obtain ⟨K, hK, U, hUo, hd, hUc, heU, hb⟩ := (hS s hsS).2 e hes
    exact ⟨K, hK, U, hUo, hd, hUc, heU, hb.trans (subset_sUnion_of_mem hsS)⟩

/-- Characterization of open sets in `FreudenthalEndSpace X`. -/
theorem isOpen_iff {s : Set (FreudenthalEndSpace X)} :
    IsOpen s ↔
      IsOpen ((inl : X → FreudenthalEndSpace X) ⁻¹' s) ∧
        ∀ e : TauCeti.EndComponents X, inr e ∈ s →
          ∃ (K : Set X) (hK : IsCompact K) (U : Set X),
            IsOpen U ∧ Disjoint U K ∧ IsClopen ((Subtype.val : ↥Kᶜ → X) ⁻¹' U) ∧
              e.componentSet hK ⊆ U ∧ basicNhds hK U ⊆ s := Iff.rfl

/-- Every basic extended neighborhood `basicNhds hK U` (for `K` compact, `U` open in `X`,
disjoint from `K`, and clopen in `↥Kᶜ`) is open in `FreudenthalEndSpace X`. -/
theorem isOpen_basicNhds {K : Set X} (hK : IsCompact K) {U : Set X} (hUo : IsOpen U)
    (hd : Disjoint U K) (hUc : IsClopen ((Subtype.val : ↥Kᶜ → X) ⁻¹' U)) :
    IsOpen (basicNhds hK U) := by
  rw [isOpen_iff, preimage_inl_basicNhds]
  exact ⟨hUo, fun e he ↦ ⟨K, hK, U, hUo, hd, hUc, inr_mem_basicNhds_iff.1 he, Subset.rfl⟩⟩

/-- The canonical inclusion `inl : X → FreudenthalEndSpace X` is continuous. -/
theorem continuous_inl : Continuous (inl : X → FreudenthalEndSpace X) :=
  continuous_def.2 fun _ hs ↦ hs.1

/-- Image of an open subset of `X` under `inl` is open in `FreudenthalEndSpace X`. -/
@[simp]
theorem isOpen_image_inl {s : Set X} :
    IsOpen ((inl : X → FreudenthalEndSpace X) '' s) ↔ IsOpen s := by
  rw [isOpen_iff, preimage_inl_image_inl]
  exact ⟨fun h ↦ h.1, fun hs ↦ ⟨hs, by rintro e ⟨x, -, h⟩; exact absurd h inl_ne_inr⟩⟩

/-- The canonical inclusion `inl : X → FreudenthalEndSpace X` is an open map. -/
theorem isOpenMap_inl : IsOpenMap (inl : X → FreudenthalEndSpace X) :=
  fun _ hs ↦ isOpen_image_inl.2 hs

/-- The canonical inclusion `inl : X → FreudenthalEndSpace X` is a topological open embedding. -/
theorem isOpenEmbedding_inl : Topology.IsOpenEmbedding (inl : X → FreudenthalEndSpace X) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    continuous_inl inl_injective isOpenMap_inl

/-- The image of `inl : X → FreudenthalEndSpace X` is open in `FreudenthalEndSpace X`. -/
theorem isOpen_range_inl : IsOpen (range (inl : X → FreudenthalEndSpace X)) :=
  isOpenEmbedding_inl.isOpen_range

/-- The remainder `range inr` is closed in `FreudenthalEndSpace X`. -/
theorem isClosed_range_inr :
    IsClosed (range (inr : TauCeti.EndComponents X → FreudenthalEndSpace X)) := by
  rw [← compl_range_inl]; exact isOpen_range_inl.isClosed_compl

/-- The canonical inclusion `inl : X → FreudenthalEndSpace X` has dense range for every
topological space `X`. -/
theorem denseRange_inl : DenseRange (inl : X → FreudenthalEndSpace X) := by
  rw [denseRange_iff_closure_range]
  refine eq_univ_of_forall fun z ↦ mem_closure_iff.2 fun o ho hzo ↦ ?_
  induction z with
  | inl x => exact ⟨inl x, hzo, mem_range_self x⟩
  | inr e =>
    obtain ⟨K, hK, U, -, -, -, heU, hbo⟩ := (isOpen_iff.1 ho).2 e hzo
    obtain ⟨x, hx⟩ := e.componentSet_nonempty hK
    exact ⟨inl x, hbo (inl_mem_basicNhds_iff.2 (heU hx)), mem_range_self x⟩

/-- The canonical inclusion `inl : X → FreudenthalEndSpace X` is a dense topological embedding. -/
theorem isDenseEmbedding_inl : IsDenseEmbedding (inl : X → FreudenthalEndSpace X) :=
  { isOpenEmbedding_inl.isEmbedding with dense := denseRange_inl }

/-- The canonical inclusion `inr : EndComponents X → FreudenthalEndSpace X` is continuous for every
topological space `X`. -/
theorem continuous_inr :
    Continuous (inr : TauCeti.EndComponents X → FreudenthalEndSpace X) := by
  refine continuous_def.2 fun s hs ↦ isOpen_iff_forall_mem_open.2 fun e hes ↦ ?_
  obtain ⟨K, hK, U, -, -, _, heU, hbs⟩ := (isOpen_iff.1 hs).2 e hes
  refine ⟨TauCeti.EndComponents.cylinder hK (e.component hK), fun e' he' ↦ ?_,
    TauCeti.EndComponents.isOpen_cylinder hK _, rfl⟩
  rw [TauCeti.EndComponents.mem_cylinder_iff] at he'
  exact hbs (inr_mem_basicNhds_iff.2 ((TauCeti.EndComponents.componentSet_subset_componentSet_iff.2
    he').trans heU))

/-- In a locally connected Hausdorff space `X`, the inclusion
`inr : EndComponents X → FreudenthalEndSpace X` is a closed topological embedding. -/
theorem isClosedEmbedding_inr [T2Space X] [LocallyConnectedSpace X] :
    Topology.IsClosedEmbedding (inr : TauCeti.EndComponents X → FreudenthalEndSpace X) := by
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    continuous_inr inr_injective fun F hF ↦ ?_
  suffices IsOpen ((inr '' F)ᶜ : Set (FreudenthalEndSpace X)) from isOpen_compl_iff.1 this
  rw [isOpen_iff]
  refine ⟨?_, fun e he ↦ ?_⟩
  · have hpre : (inl : X → FreudenthalEndSpace X) ⁻¹' (inr '' F)ᶜ = univ := by ext x; simp
    exact hpre ▸ isOpen_univ
  · obtain ⟨B, ⟨K, hK, C, rfl⟩, heB, hBF⟩ :=
      TauCeti.EndComponents.isTopologicalBasis_cylinders.exists_subset_of_mem_open
        (fun h ↦ he ⟨e, h, rfl⟩) hF.isOpen_compl
    rw [TauCeti.EndComponents.mem_cylinder_iff] at heB; subst heB
    refine ⟨K, hK, e.componentSet hK, e.isOpen_componentSet hK, e.disjoint_componentSet hK,
      e.isClopen_preimage_componentSet hK, Subset.rfl, fun z hz ⟨e', he'F, hze'⟩ ↦ ?_⟩
    subst hze'
    exact hBF (TauCeti.EndComponents.mem_cylinder_iff.2 <|
      TauCeti.EndComponents.componentSet_subset_componentSet_iff.1 (inr_mem_basicNhds_iff.1 hz))
      he'F

/-- In a locally connected Hausdorff space `X`, `EndComponents X` is canonically homeomorphic to
the corona `(range (inl : X → FreudenthalEndSpace X))ᶜ`. -/
noncomputable def endComponentsHomeomorphRemainder [T2Space X] [LocallyConnectedSpace X] :
    TauCeti.EndComponents X ≃ₜ ↥(range (inl : X → FreudenthalEndSpace X))ᶜ :=
  (isClosedEmbedding_inr (X := X)).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr compl_range_inl.symm)

@[simp]
theorem endComponentsHomeomorphRemainder_apply_coe [T2Space X] [LocallyConnectedSpace X]
    (e : TauCeti.EndComponents X) :
    ((endComponentsHomeomorphRemainder e : ↥(range (inl : X → FreudenthalEndSpace X))ᶜ) :
      FreudenthalEndSpace X) = inr e := rfl

/-! ### 6. Compactness and Hausdorffness of `FreudenthalEndSpace X` -/

section CompactHausdorff

private lemma exists_disjoint_open_inl_inr [T2Space X] [WeaklyLocallyCompactSpace X]
    [LocallyConnectedSpace X] (x : X) (e : TauCeti.EndComponents X) :
    ∃ U V : Set (FreudenthalEndSpace X),
      IsOpen U ∧ IsOpen V ∧ inl x ∈ U ∧ inr e ∈ V ∧ Disjoint U V := by
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  refine ⟨inl '' interior K, basicNhds hK (e.componentSet hK), isOpenMap_inl _ isOpen_interior,
    isOpen_basicNhds hK (e.isOpen_componentSet hK) (e.disjoint_componentSet hK)
      (e.isClopen_preimage_componentSet hK),
    mem_image_of_mem _ (mem_interior_iff_mem_nhds.2 hxK), inr_mem_basicNhds_iff.2 Subset.rfl,
    disjoint_left.2 ?_⟩
  rintro _ ⟨y, hy, rfl⟩ hz
  exact (e.disjoint_componentSet hK).notMem_of_mem_left
    (inl_mem_basicNhds_iff.1 hz) (interior_subset hy)

/-- In a locally connected, weakly locally compact Hausdorff space `X`, `FreudenthalEndSpace X` is
Hausdorff (`T2Space`). -/
instance instT2Space [T2Space X] [WeaklyLocallyCompactSpace X] [LocallyConnectedSpace X] :
    T2Space (FreudenthalEndSpace X) := by
  refine ⟨fun z₁ z₂ hne ↦ ?_⟩
  induction z₁ with
  | inl x₁ =>
    induction z₂ with
    | inl x₂ =>
      obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hx₂, hd⟩ := t2_separation (inl_inj.not.1 hne)
      exact ⟨inl '' U₁, inl '' U₂, isOpenMap_inl _ hU₁, isOpenMap_inl _ hU₂,
        mem_image_of_mem _ hx₁, mem_image_of_mem _ hx₂,
        disjoint_image_of_injective inl_injective hd⟩
    | inr e => exact exists_disjoint_open_inl_inr x₁ e
  | inr e₁ =>
    induction z₂ with
    | inl x₂ =>
      obtain ⟨U, V, hU, hV, hx₂, he₁, hd⟩ := exists_disjoint_open_inl_inr x₂ e₁
      exact ⟨V, U, hV, hU, he₁, hx₂, hd.symm⟩
    | inr e₂ =>
      have hex : ∃ (K : Set X) (hK : IsCompact K), e₁.component hK ≠ e₂.component hK := by
        by_contra! hall; exact hne (inr_inj.2 (TauCeti.EndComponents.ext_component hall))
      obtain ⟨K, hK, hC⟩ := hex
      have hd : Disjoint (e₁.componentSet hK) (e₂.componentSet hK) :=
        disjoint_left.2 fun x hx₁ hx₂ ↦ hC <|
          (TauCeti.EndComponents.mem_componentSet_iff.1 hx₁).2.symm.trans
            (TauCeti.EndComponents.mem_componentSet_iff.1 hx₂).2
      exact ⟨basicNhds hK (e₁.componentSet hK), basicNhds hK (e₂.componentSet hK),
        isOpen_basicNhds hK (e₁.isOpen_componentSet hK) (e₁.disjoint_componentSet hK)
          (e₁.isClopen_preimage_componentSet hK),
        isOpen_basicNhds hK (e₂.isOpen_componentSet hK) (e₂.disjoint_componentSet hK)
          (e₂.isClopen_preimage_componentSet hK),
        inr_mem_basicNhds_iff.2 Subset.rfl, inr_mem_basicNhds_iff.2 Subset.rfl,
        disjoint_basicNhds hK hK hd⟩

/-- In a preconnected, locally connected, σ-compact, weakly locally compact Hausdorff space `X`,
`FreudenthalEndSpace X` is compact. -/
noncomputable instance instCompactSpace [T2Space X] [WeaklyLocallyCompactSpace X]
    [SigmaCompactSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X] :
    CompactSpace (FreudenthalEndSpace X) := by
  classical
  refine ⟨isCompact_iff_finite_subcover.2 fun {ι} O hO hcov ↦ ?_⟩
  have hcov_inl (x : X) : x ∈ ⋃ i, (inl : X → FreudenthalEndSpace X) ⁻¹' O i := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (mem_univ (inl x))); exact mem_iUnion.2 ⟨i, hi⟩
  by_cases hXcomp : CompactSpace X
  · have hEmpty : IsEmpty (TauCeti.EndComponents X) := inferInstance
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun i ↦ (inl : X → FreudenthalEndSpace X) ⁻¹' O i)
      (fun i ↦ (hO i).preimage continuous_inl) fun x _ ↦ hcov_inl x
    refine ⟨t, fun z _ ↦ ?_⟩
    induction z with
    | inl x =>
      obtain ⟨i, hit, hxi⟩ := mem_iUnion₂.1 (ht (mem_univ x))
      exact mem_iUnion₂.2 ⟨i, hit, hxi⟩
    | inr e => exact hEmpty.elim e
  · have : NoncompactSpace X := not_compactSpace_iff.1 hXcomp
    have hXnc := TauCeti.not_isCompact_connectedComponent (X := X)
    have hex (e : TauCeti.EndComponents X) :
        ∃ (i : ι) (K : Set X) (hK : IsCompact K) (U : Set X),
          IsOpen U ∧ Disjoint U K ∧ IsClopen ((Subtype.val : ↥Kᶜ → X) ⁻¹' U) ∧
            e.componentSet hK ⊆ U ∧ basicNhds hK U ⊆ O i := by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (mem_univ (inr e)))
      obtain ⟨K, hK, U, hUo, hd, hUc, heU, hb⟩ := (isOpen_iff.1 (hO i)).2 e hi
      exact ⟨i, K, hK, U, hUo, hd, hUc, heU, hb⟩
    choose idx K hKc U hUo hd hUc heU hb using hex
    obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover
      (fun e ↦ (inr : TauCeti.EndComponents X → FreudenthalEndSpace X) ⁻¹' basicNhds (hKc e) (U e))
      (fun e ↦ (isOpen_basicNhds (hKc e) (hUo e) (hd e) (hUc e)).preimage continuous_inr)
      (fun e _ ↦ mem_iUnion.2 ⟨e, inr_mem_basicNhds_iff.2 (heU e)⟩)
    obtain ⟨L, hL, hK₀L, -, hLnc⟩ :=
      TauCeti.exists_isCompact_finite_connectedComponents_compl
        (F.isCompact_biUnion fun e _ ↦ hKc e)
    have hRL : (⋃ e ∈ F, U e)ᶜ ⊆ L := fun x hxR ↦ by
      by_contra hxL
      obtain ⟨S, hS0⟩ :=
        TauCeti.exists_endSequence_subset_connectedComponentIn hXnc hL (hLnc x hxL)
      let eS : TauCeti.EndComponents X := .mk S
      obtain ⟨e, heF, heU_mem⟩ := mem_iUnion₂.1 (hFcov (mem_univ eS))
      rw [mem_preimage, inr_mem_basicNhds_iff] at heU_mem
      have hKeL : K e ⊆ L := (subset_biUnion_of_mem heF).trans (hK₀L.trans interior_subset)
      obtain ⟨y, hy0⟩ := S.nonempty 0
      have hyL : y ∈ Lᶜ := connectedComponentIn_subset Lᶜ x (hS0 hy0)
      have hxcomp : x ∈ eS.componentSet hL := by
        refine TauCeti.EndComponents.mem_componentSet_iff.2 ⟨hxL, ?_⟩
        rw [TauCeti.EndComponents.component_mk,
          S.component_eq_mk_of_mem hL
            (disjoint_compl_left.mono_left (hS0.trans (connectedComponentIn_subset Lᶜ x))) hy0,
          ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hxL hyL]
        exact connectedComponentIn_eq (hS0 hy0)
      exact hxR (mem_iUnion₂.2 ⟨e, heF, heU_mem (eS.componentSet_anti (hKc e) hL hKeL hxcomp)⟩)
    obtain ⟨J, hJcov⟩ := (hL.of_isClosed_subset
      (isOpen_biUnion fun e _ ↦ hUo e).isClosed_compl hRL).elim_finite_subcover
      (fun i ↦ (inl : X → FreudenthalEndSpace X) ⁻¹' O i)
      (fun i ↦ (hO i).preimage continuous_inl) fun x _ ↦ hcov_inl x
    refine ⟨J ∪ F.image idx, fun z _ ↦ mem_iUnion₂.2 ?_⟩
    induction z with
    | inl x =>
      by_cases hxU : x ∈ ⋃ e ∈ F, U e
      · obtain ⟨e, heF, hxUe⟩ := mem_iUnion₂.1 hxU
        exact ⟨idx e, Finset.mem_union_right _ (Finset.mem_image_of_mem _ heF),
          hb e (inl_mem_basicNhds_iff.2 hxUe)⟩
      · obtain ⟨j, hjJ, hxj⟩ := mem_iUnion₂.1 (hJcov hxU)
        exact ⟨j, Finset.mem_union_left _ hjJ, hxj⟩
    | inr e' =>
      obtain ⟨e, heF, he'U⟩ := mem_iUnion₂.1 (hFcov (mem_univ e'))
      exact ⟨idx e, Finset.mem_union_right _ (Finset.mem_image_of_mem _ heF), hb e he'U⟩

end CompactHausdorff

/-! ### 7. Proper functoriality on `FreudenthalEndSpace` -/

section ProperExtension

variable {Y : Type v} {Z : Type w} [TopologicalSpace Y] [TopologicalSpace Z]

/-- Continuous extension `C(FreudenthalEndSpace X, FreudenthalEndSpace Y)` of a Bourbaki-proper map
`f : C(X, Y)` into a weakly locally compact σ-compact space `Y`. -/
noncomputable def map [WeaklyLocallyCompactSpace Y] [SigmaCompactSpace Y]
    (f : C(X, Y)) (hf : IsProperMap f) : C(FreudenthalEndSpace X, FreudenthalEndSpace Y) where
  toFun := elim (fun x ↦ inl (f x)) (fun e ↦ inr (e.map f hf))
  continuous_toFun := by
    refine continuous_def.2 fun O hO ↦ ?_
    obtain ⟨hO_inl, hO_inr⟩ := isOpen_iff.1 hO
    rw [isOpen_iff]
    refine ⟨hO_inl.preimage f.continuous, fun e he ↦ ?_⟩
    obtain ⟨L, hL, V, hVo, hdV, hVc, heV, hbV⟩ := hO_inr (e.map f hf) he
    let K : Set X := f ⁻¹' L
    have hK : IsCompact K := hf.isCompact_preimage hL
    let U : Set X := f ⁻¹' V
    have hUc : IsClopen ((Subtype.val : ↥Kᶜ → X) ⁻¹' U) :=
      hVc.preimage (f.restrictPreimage Lᶜ).continuous
    refine ⟨K, hK, U, hVo.preimage f.continuous, hdV.preimage f, hUc,
      fun x hx ↦ heV (e.image_componentSet_subset_componentSet_map f hf hL ⟨x, hx, rfl⟩),
      fun z hz ↦ ?_⟩
    induction z with
    | inl x =>
      exact hbV (inl_mem_basicNhds_iff.2 ((inl_mem_basicNhds_iff (hK := hK) (U := U)).1 hz))
    | inr e' =>
      have he'U : e'.componentSet hK ⊆ U := inr_mem_basicNhds_iff.1 hz
      obtain ⟨x, hx⟩ := e'.componentSet_nonempty hK
      exact hbV <| inr_mem_basicNhds_iff.2 <|
        (TauCeti.EndComponents.componentSet_subset_iff_of_isClopen hL hVc).2
          ⟨f x, e'.image_componentSet_subset_componentSet_map f hf hL ⟨x, hx, rfl⟩, he'U hx⟩

@[simp, grind =]
theorem map_inl [WeaklyLocallyCompactSpace Y] [SigmaCompactSpace Y]
    (f : C(X, Y)) (hf : IsProperMap f) (x : X) : map f hf (inl x) = inl (f x) := rfl

@[simp, grind =]
theorem map_inr [WeaklyLocallyCompactSpace Y] [SigmaCompactSpace Y]
    (f : C(X, Y)) (hf : IsProperMap f) (e : TauCeti.EndComponents X) :
    map f hf (inr e) = inr (e.map f hf) := rfl

@[simp]
theorem map_id [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X]
    (hid : IsProperMap (ContinuousMap.id X) := by simp) :
    map (ContinuousMap.id X) hid = ContinuousMap.id (FreudenthalEndSpace X) := by
  ext z; induction z with
  | inl x => rfl
  | inr e => exact congrArg inr (TauCeti.EndComponents.map_id e)

@[simp]
theorem map_comp [WeaklyLocallyCompactSpace Y] [SigmaCompactSpace Y]
    [WeaklyLocallyCompactSpace Z] [SigmaCompactSpace Z]
    (f : C(X, Y)) (hf : IsProperMap f) (g : C(Y, Z)) (hg : IsProperMap g) :
    (map g hg).comp (map f hf) = map (g.comp f) (hg.comp hf) := by
  ext z; induction z <;> simp

end ProperExtension

end FreudenthalEndSpace

end FreudenthalEndSpace

/-! ### 8. The Freudenthal End Space of `ℝ` and Extended Real Line `EReal` -/

section RealFreudenthal

namespace FreudenthalEndSpace

/-- Forward map `FreudenthalEndSpace ℝ → EReal` sending `inl x ↦ (x : EReal)`,
`inr (.mk .realAtTop) ↦ ⊤`, and `inr (.mk .realAtBot) ↦ ⊥`. -/
noncomputable def realToEReal : FreudenthalEndSpace ℝ → EReal := by
  classical
  exact elim (fun x : ℝ ↦ (x : EReal)) fun e : TauCeti.EndComponents ℝ ↦
    if e = TauCeti.EndComponents.mk TauCeti.EndSequence.realAtTop then (⊤ : EReal) else ⊥

/-- Inverse map `EReal → FreudenthalEndSpace ℝ`. -/
noncomputable def eRealToReal : EReal → FreudenthalEndSpace ℝ
  | ⊥ => inr (.mk .realAtBot)
  | ⊤ => inr (.mk .realAtTop)
  | (x : ℝ) => inl x

@[simp, grind =] theorem realToEReal_inl (x : ℝ) : realToEReal (inl x) = (x : EReal) := rfl

@[simp, grind =]
theorem realToEReal_inr_realAtTop : realToEReal (inr (.mk .realAtTop)) = ⊤ := by
  classical simp [realToEReal]

@[simp, grind =]
theorem realToEReal_inr_realAtBot : realToEReal (inr (.mk .realAtBot)) = ⊥ := by
  classical
  have hne : (TauCeti.EndComponents.mk .realAtBot : TauCeti.EndComponents ℝ) ≠ .mk .realAtTop :=
    fun h ↦ TauCeti.EndSequence.not_realAtTop_equiv_realAtBot
      (TauCeti.EndComponents.mk_eq_mk_iff.1 h.symm)
  simp [realToEReal, hne]

@[simp, grind =] theorem eRealToReal_coe (x : ℝ) : eRealToReal (x : EReal) = inl x := rfl

@[simp, grind =] theorem eRealToReal_top : eRealToReal ⊤ = inr (.mk .realAtTop) := rfl

@[simp, grind =] theorem eRealToReal_bot : eRealToReal ⊥ = inr (.mk .realAtBot) := rfl

end FreudenthalEndSpace

private lemma endComponents_real_eq_top_or_bot (e : TauCeti.EndComponents ℝ) :
    e = .mk .realAtTop ∨ e = .mk .realAtBot :=
  let ⟨U, hU⟩ := TauCeti.EndComponents.mk_surjective e
  hU ▸ U.equiv_realAtTop_or_equiv_realAtBot.imp
    TauCeti.EndComponents.mk_eq_mk_iff.2 TauCeti.EndComponents.mk_eq_mk_iff.2

private lemma realAtTop_componentSet_eq (n : ℕ) :
    (TauCeti.EndComponents.mk .realAtTop).componentSet
      (isCompact_Icc (a := -(n : ℝ)) (b := n)) = Ioi (n : ℝ) := by
  have hd : Disjoint (TauCeti.EndSequence.realAtTop n) (Icc (-(n : ℝ)) n) :=
    disjoint_left.2 fun y hy hyK ↦ by
      rw [TauCeti.EndSequence.realAtTop_apply, mem_Ioi] at hy; exact not_le_of_gt hy hyK.2
  have htop : (TauCeti.EndComponents.mk .realAtTop).component
      (isCompact_Icc (a := -(n : ℝ)) (b := n)) =
      ConnectedComponents.mk ⟨(n : ℝ) + 1, fun h ↦ by linarith [h.2]⟩ := by
    rw [TauCeti.EndComponents.component_mk]
    exact TauCeti.EndSequence.component_eq_mk_of_mem .realAtTop isCompact_Icc (n := n) hd (by simp)
  rw [TauCeti.EndComponents.componentSet_eq_connectedComponentIn isCompact_Icc
    (TauCeti.EndComponents.mem_componentSet_iff.2 ⟨fun h ↦ by linarith [h.2], htop.symm⟩)]
  exact TauCeti.connectedComponentIn_compl_Icc_eq_Ioi
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (lt_add_one _)

private lemma realAtBot_componentSet_eq (n : ℕ) :
    (TauCeti.EndComponents.mk .realAtBot).componentSet
      (isCompact_Icc (a := -(n : ℝ)) (b := n)) = Iio (-(n : ℝ)) := by
  have hd : Disjoint (TauCeti.EndSequence.realAtBot n) (Icc (-(n : ℝ)) n) :=
    disjoint_left.2 fun y hy hyK ↦ by
      rw [TauCeti.EndSequence.realAtBot_apply, mem_Iio] at hy; exact not_le_of_gt hy hyK.1
  have hbot : (TauCeti.EndComponents.mk .realAtBot).component
      (isCompact_Icc (a := -(n : ℝ)) (b := n)) =
      ConnectedComponents.mk ⟨-(n : ℝ) - 1, fun h ↦ by linarith [h.1]⟩ := by
    rw [TauCeti.EndComponents.component_mk]
    exact TauCeti.EndSequence.component_eq_mk_of_mem .realAtBot isCompact_Icc (n := n) hd (by simp)
  rw [TauCeti.EndComponents.componentSet_eq_connectedComponentIn isCompact_Icc
    (TauCeti.EndComponents.mem_componentSet_iff.2 ⟨fun h ↦ by linarith [h.1], hbot.symm⟩)]
  exact TauCeti.connectedComponentIn_compl_Icc_eq_Iio
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by linarith)

private lemma eventually_basicNhds_real (e : TauCeti.EndComponents ℝ) (n : ℕ) :
    FreudenthalEndSpace.basicNhds (isCompact_Icc (a := -(n : ℝ)) (b := n))
      (e.componentSet (isCompact_Icc (a := -(n : ℝ)) (b := n))) ∈
      𝓝 (FreudenthalEndSpace.inr e) := by
  let hK : IsCompact (Icc (-(n : ℝ)) n) := isCompact_Icc
  exact (FreudenthalEndSpace.isOpen_basicNhds hK (e.isOpen_componentSet hK)
    (e.disjoint_componentSet hK) (e.isClopen_preimage_componentSet hK)).mem_nhds
    (FreudenthalEndSpace.inr_mem_basicNhds_iff.2 Subset.rfl)

/-- Continuity of `FreudenthalEndSpace.realToEReal : FreudenthalEndSpace ℝ → EReal`. -/
theorem FreudenthalEndSpace.continuous_realToEReal :
    Continuous FreudenthalEndSpace.realToEReal := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  induction z with
  | inl x =>
    exact FreudenthalEndSpace.isOpenEmbedding_inl.continuousAt_iff.1
      continuous_coe_real_ereal.continuousAt
  | inr e =>
    rcases endComponents_real_eq_top_or_bot e with rfl | rfl
    · rw [ContinuousAt, FreudenthalEndSpace.realToEReal_inr_realAtTop,
        EReal.tendsto_nhds_top_iff_real]
      intro a; let n : ℕ := ⌈max a 0⌉₊
      filter_upwards [eventually_basicNhds_real (.mk .realAtTop) n] with w hw
      induction w with
      | inl y =>
        rw [FreudenthalEndSpace.realToEReal_inl, EReal.coe_lt_coe_iff]
        have hny : y ∈ Ioi (n : ℝ) := realAtTop_componentSet_eq n ▸
          FreudenthalEndSpace.inl_mem_basicNhds_iff.1 hw
        exact lt_of_le_of_lt ((le_max_left a 0).trans (Nat.le_ceil _)) hny
      | inr e' =>
        rcases endComponents_real_eq_top_or_bot e' with rfl | rfl
        · simp
        · exfalso
          have hsub : Iio (-(n : ℝ)) ⊆ Ioi (n : ℝ) := by
            simpa only [realAtBot_componentSet_eq n, realAtTop_componentSet_eq n] using
              FreudenthalEndSpace.inr_mem_basicNhds_iff.1 hw
          linarith [show (n : ℝ) < -(n : ℝ) - 1 from hsub (by simp),
            (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · rw [ContinuousAt, FreudenthalEndSpace.realToEReal_inr_realAtBot,
        EReal.tendsto_nhds_bot_iff_real]
      intro a; let n : ℕ := ⌈max (-a) 0⌉₊
      filter_upwards [eventually_basicNhds_real (.mk .realAtBot) n] with w hw
      induction w with
      | inl y =>
        rw [FreudenthalEndSpace.realToEReal_inl, EReal.coe_lt_coe_iff]
        have hyn : y ∈ Iio (-(n : ℝ)) := realAtBot_componentSet_eq n ▸
          FreudenthalEndSpace.inl_mem_basicNhds_iff.1 hw
        linarith [mem_Iio.1 hyn, (le_max_left (-a) 0).trans (Nat.le_ceil _)]
      | inr e' =>
        rcases endComponents_real_eq_top_or_bot e' with rfl | rfl
        · exfalso
          have hsub : Ioi (n : ℝ) ⊆ Iio (-(n : ℝ)) := by
            simpa only [realAtTop_componentSet_eq n, realAtBot_componentSet_eq n] using
              FreudenthalEndSpace.inr_mem_basicNhds_iff.1 hw
          linarith [show (n : ℝ) + 1 < -(n : ℝ) from hsub (by simp),
            (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        · simp

/-- Underlying bijection between `FreudenthalEndSpace ℝ` and `EReal`. -/
noncomputable def FreudenthalEndSpace.realEquivEReal : FreudenthalEndSpace ℝ ≃ EReal where
  toFun := FreudenthalEndSpace.realToEReal
  invFun := FreudenthalEndSpace.eRealToReal
  left_inv z := by
    induction z with
    | inl x => simp
    | inr e => rcases endComponents_real_eq_top_or_bot e with rfl | rfl <;> simp
  right_inv w := by induction w using EReal.rec <;> simp

/-- The Freudenthal end compactification `FreudenthalEndSpace ℝ` of the real line is canonically
homeomorphic to the extended real line `EReal = [-∞, +∞]`, sending `inl x ↦ (x : EReal)`,
`inr (.mk .realAtTop) ↦ ⊤`, and `inr (.mk .realAtBot) ↦ ⊥`. -/
noncomputable def freudenthalRealHomeomorphEReal : FreudenthalEndSpace ℝ ≃ₜ EReal where
  toEquiv := FreudenthalEndSpace.realEquivEReal
  continuous_toFun := FreudenthalEndSpace.continuous_realToEReal
  continuous_invFun := by
    exact (Continuous.homeoOfEquivCompactToT2 (f := FreudenthalEndSpace.realEquivEReal)
      FreudenthalEndSpace.continuous_realToEReal).continuous_invFun

@[simp] theorem freudenthalRealHomeomorphEReal_inl (x : ℝ) :
    freudenthalRealHomeomorphEReal (.inl x) = (x : EReal) := rfl

@[simp] theorem freudenthalRealHomeomorphEReal_inr_realAtTop :
    freudenthalRealHomeomorphEReal (.inr (.mk .realAtTop)) = ⊤ :=
  FreudenthalEndSpace.realToEReal_inr_realAtTop

@[simp] theorem freudenthalRealHomeomorphEReal_inr_realAtBot :
    freudenthalRealHomeomorphEReal (.inr (.mk .realAtBot)) = ⊥ :=
  FreudenthalEndSpace.realToEReal_inr_realAtBot

@[simp] theorem freudenthalRealHomeomorphEReal_symm_coe (x : ℝ) :
    freudenthalRealHomeomorphEReal.symm (x : EReal) = .inl x := rfl

@[simp] theorem freudenthalRealHomeomorphEReal_symm_top :
    freudenthalRealHomeomorphEReal.symm ⊤ = .inr (.mk .realAtTop) := rfl

@[simp] theorem freudenthalRealHomeomorphEReal_symm_bot :
    freudenthalRealHomeomorphEReal.symm ⊥ = .inr (.mk .realAtBot) := rfl

/-- The Freudenthal remainder `(range (inl : ℝ → FreudenthalEndSpace ℝ))ᶜ` of the real line has
cardinality `2`. -/
theorem FreudenthalEndSpace.natCard_compl_range_inl_real :
    Nat.card ↥(range (FreudenthalEndSpace.inl : ℝ → FreudenthalEndSpace ℝ))ᶜ = 2 := by
  rw [← Nat.card_congr (FreudenthalEndSpace.endComponentsHomeomorphRemainder (X := ℝ)).toEquiv]
  exact TauCeti.natCard_endComponents_real

end RealFreudenthal
