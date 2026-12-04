module

public import Mathlib.Order.Category.PartOrd
public import Mathlib.Topology.Category.DeltaGenerated
public import Mathlib.Topology.Specialization

/-!
# Alexandroff Poset Topologies as Delta-Generated Spaces

Every preordered type equipped with its Alexandroff upper-set topology (`Topology.WithUpperSet`,
whose closed sets are lower sets) or lower-set topology (`Topology.WithLowerSet`), and more
generally every Alexandrov-discrete topological space (`AlexandrovDiscrete`), is unconditionally
delta-generated (`DeltaGeneratedSpace`). Equipping preorders and partially ordered sets with their
Alexandroff upper-set topology yields fully faithful embeddings
`Preord.toDeltaGenerated : Preord.{u} ⥤ DeltaGenerated.{u}` and
`PartOrd.toDeltaGenerated : PartOrd.{u} ⥤ DeltaGenerated.{u}`, with `Preord.toDeltaGenerated` left
adjoint to specialization `DeltaGenerated.toPreord`.

## Main declarations

- `Topology.WithUpperSet.stepContinuousMap`,
  `Topology.WithUpperSet.stepContinuousMap_apply_of_le_zero`,
  `Topology.WithUpperSet.stepContinuousMap_apply_of_pos`: continuous step probe
  `C(Fin 1 → ℝ, WithUpperSet α)` witnessing specialization inequalities.
- `Topology.WithUpperSet.instDeltaGeneratedSpace`, `Topology.IsUpperSet.deltaGeneratedSpace`,
  `Topology.WithLowerSet.instDeltaGeneratedSpace`, `Topology.IsLowerSet.deltaGeneratedSpace`,
  `AlexandrovDiscrete.deltaGeneratedSpace`: unconditional delta-generatedness of upper-set,
  lower-set, and Alexandrov-discrete spaces.
- `Topology.WithUpperSet.prodHomeomorph`: canonical homeomorphism
  `WithUpperSet (α × β) ≃ₜ WithUpperSet α × WithUpperSet β`.
- `Preord.toDeltaGenerated`, `Preord.fullyFaithfulToDeltaGenerated`,
  `DeltaGenerated.toPreord`, `Preord.alexandroffSpecializationAdjunction`,
  `PartOrd.toDeltaGenerated`, `PartOrd.fullyFaithfulToDeltaGenerated`,
  `PartOrd.isTerminalToDeltaGeneratedPUnit`: categorical embeddings and specialization adjunction.
- `Topology.WithUpperSet.instT0SpaceOfPartialOrder`,
  `Topology.WithUpperSet.not_t1Space_fin_two`: separation witness on the Sierpinski two-element
  poset `Fin 2`.
-/

@[expose] public section

universe u v

open CategoryTheory Set TopologicalSpace Topology

namespace Topology.WithUpperSet

section Preorder

variable {α : Type u} [Preorder α]

/-- Continuous step map `(Fin 1 → ℝ) → WithUpperSet α` sending nonpositive coordinates to
`toUpperSet a` and strictly positive coordinates to `toUpperSet b` whenever `a ≤ b`. -/
noncomputable def stepContinuousMap {a b : α} (hab : a ≤ b) :
    C(Fin 1 → ℝ, WithUpperSet α) where
  toFun t := by classical exact if t 0 ≤ 0 then toUpperSet a else toUpperSet b
  continuous_toFun := by
    classical
    rw [continuous_def]
    intro U hU
    have hUpper : _root_.IsUpperSet U := (Topology.IsUpperSet.isOpen_iff_isUpperSet).mp hU
    by_cases ha : toUpperSet a ∈ U
    · have hb : toUpperSet b ∈ U := hUpper (toUpperSet_le_iff.mpr hab) ha
      have heq : (fun t : Fin 1 → ℝ ↦ if t 0 ≤ 0 then toUpperSet a else toUpperSet b) ⁻¹' U =
          Set.univ := by
        ext t
        simp only [mem_preimage, mem_univ, iff_true]
        split_ifs <;> assumption
      rw [heq]
      exact isOpen_univ
    · by_cases hb : toUpperSet b ∈ U
      · have heq : (fun t : Fin 1 → ℝ ↦ if t 0 ≤ 0 then toUpperSet a else toUpperSet b) ⁻¹' U =
            {t : Fin 1 → ℝ | 0 < t 0} := by
          ext t
          simp only [mem_preimage, mem_ofPred_eq]
          split_ifs with ht
          · exact ⟨fun h ↦ False.elim (ha h), fun hlt ↦ False.elim (not_lt_of_ge ht hlt)⟩
          · exact ⟨fun _ ↦ lt_of_not_ge ht, fun _ ↦ hb⟩
        rw [heq]
        exact isOpen_lt continuous_const (continuous_apply 0)
      · have heq : (fun t : Fin 1 → ℝ ↦ if t 0 ≤ 0 then toUpperSet a else toUpperSet b) ⁻¹' U =
            ∅ := by
          ext t
          simp only [mem_preimage, mem_empty_iff_false, iff_false]
          split_ifs <;> assumption
        rw [heq]
        exact isOpen_empty

/-- Definitional formula for `stepContinuousMap`. -/
lemma stepContinuousMap_def {a b : α} (hab : a ≤ b) (t : Fin 1 → ℝ) :
    stepContinuousMap hab t =
      by classical exact if t 0 ≤ 0 then toUpperSet a else toUpperSet b :=
  rfl

/-- On nonpositive coordinates `t 0 ≤ 0`, `stepContinuousMap hab t` evaluates to `toUpperSet a`. -/
@[simp, grind =]
lemma stepContinuousMap_apply_of_le_zero {a b : α} (hab : a ≤ b) {t : Fin 1 → ℝ}
    (ht : t 0 ≤ 0) :
    stepContinuousMap hab t = toUpperSet a := by
  classical
  change (if t 0 ≤ 0 then toUpperSet a else toUpperSet b) = toUpperSet a
  simp [ht]

/-- On strictly positive coordinates `0 < t 0`, `stepContinuousMap hab t` evaluates to
`toUpperSet b`. -/
@[simp, grind =]
lemma stepContinuousMap_apply_of_pos {a b : α} (hab : a ≤ b) {t : Fin 1 → ℝ}
    (ht : 0 < t 0) :
    stepContinuousMap hab t = toUpperSet b := by
  classical
  change (if t 0 ≤ 0 then toUpperSet a else toUpperSet b) = toUpperSet b
  simp [not_le_of_gt ht]

/-- Every preorder equipped with the Alexandroff upper-set topology (`WithUpperSet α`) is a
delta-generated topological space. -/
instance instDeltaGeneratedSpace : DeltaGeneratedSpace (WithUpperSet α) := by
  change IsGeneratedBy (fun n : ℕ ↦ Fin n → ℝ) (WithUpperSet α)
  rw [IsGeneratedBy.iff_le_generatedBy]
  intro U hU
  rw [Topology.IsUpperSet.isOpen_iff_isUpperSet]
  intro x y hxy hxU
  have hab : ofUpperSet x ≤ ofUpperSet y := ofUpperSet_le_iff.mpr hxy
  have hpre : IsOpen ((stepContinuousMap hab) ⁻¹' U) := by
    have hgen :
        IsOpen (X := WithGeneratedByTopology (fun n : ℕ ↦ Fin n → ℝ) (WithUpperSet α))
          (WithGeneratedByTopology.equiv ⁻¹' U) := hU
    rw [WithGeneratedByTopology.isOpen_iff] at hgen
    simpa using hgen (stepContinuousMap hab)
  let c : ℝ → (Fin 1 → ℝ) := fun r _ ↦ r
  have hc : Continuous c := continuous_pi fun _ ↦ continuous_id
  have hR : IsOpen (c ⁻¹' ((stepContinuousMap hab) ⁻¹' U)) := hc.isOpen_preimage _ hpre
  have h0 : (0 : ℝ) ∈ c ⁻¹' ((stepContinuousMap hab) ⁻¹' U) := by
    have hstep0 : stepContinuousMap hab (c 0) = toUpperSet (ofUpperSet x) :=
      stepContinuousMap_apply_of_le_zero hab (show (c 0) 0 ≤ 0 from le_rfl)
    simpa only [mem_preimage, hstep0, toUpperSet_ofUpperSet] using hxU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hR 0 h0
  have hhalf : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hmem := hball hhalf
  have hstepPos : stepContinuousMap hab (c (ε / 2)) = toUpperSet (ofUpperSet y) :=
    stepContinuousMap_apply_of_pos hab (show 0 < (c (ε / 2)) 0 from half_pos hε)
  simpa only [mem_preimage, hstepPos, toUpperSet_ofUpperSet] using hmem

end Preorder

/-- The upper-set topology on a product of preorders is canonically homeomorphic to the product of
their upper-set topologies. -/
def prodHomeomorph (α : Type u) (β : Type v) [Preorder α] [Preorder β] :
    WithUpperSet (α × β) ≃ₜ WithUpperSet α × WithUpperSet β where
  toFun x := (toUpperSet (ofUpperSet x).1, toUpperSet (ofUpperSet x).2)
  invFun y := toUpperSet (ofUpperSet y.1, ofUpperSet y.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · rw [continuous_def]
      intro U hU
      rw [Topology.IsUpperSet.isOpen_iff_isUpperSet] at hU ⊢
      intro x y hxy hx
      exact hU (toUpperSet_le_iff.mpr (ofUpperSet_le_iff.mp hxy).1) hx
    · rw [continuous_def]
      intro U hU
      rw [Topology.IsUpperSet.isOpen_iff_isUpperSet] at hU ⊢
      intro x y hxy hx
      exact hU (toUpperSet_le_iff.mpr (ofUpperSet_le_iff.mp hxy).2) hx
  continuous_invFun := by
    rw [continuous_def]
    intro U hU
    have hUpper : _root_.IsUpperSet U := (Topology.IsUpperSet.isOpen_iff_isUpperSet).mp hU
    rw [isOpen_prod_iff]
    intro a b hab
    refine ⟨{a' : WithUpperSet α | a ≤ a'}, {b' : WithUpperSet β | b ≤ b'}, ?_, ?_,
      le_rfl, le_rfl, ?_⟩
    · rw [Topology.IsUpperSet.isOpen_iff_isUpperSet]
      intro x y hxy hx
      exact le_trans hx hxy
    · rw [Topology.IsUpperSet.isOpen_iff_isUpperSet]
      intro x y hxy hx
      exact le_trans hx hxy
    · rintro ⟨a', b'⟩ ⟨ha', hb'⟩
      dsimp at ha' hb'
      exact hUpper
        (toUpperSet_le_iff.mpr ⟨ofUpperSet_le_iff.mpr ha', ofUpperSet_le_iff.mpr hb'⟩) hab

/-- On a partially ordered set, `WithUpperSet α` is a `T0Space` (`Kolmogorov`). -/
instance instT0SpaceOfPartialOrder {α : Type u} [PartialOrder α] : T0Space (WithUpperSet α) := by
  rw [t0Space_iff_inseparable]
  intro x y hxy
  have hopen (z : WithUpperSet α) : IsOpen {w : WithUpperSet α | z ≤ w} := by
    rw [Topology.IsUpperSet.isOpen_iff_isUpperSet]
    intro a b hab ha
    exact le_trans ha hab
  have hle₁ : ofUpperSet x ≤ ofUpperSet y :=
    ofUpperSet_le_iff.mp ((hxy.mem_open_iff (hopen x)).mp le_rfl)
  have hle₂ : ofUpperSet y ≤ ofUpperSet x :=
    ofUpperSet_le_iff.mp ((hxy.symm.mem_open_iff (hopen y)).mp le_rfl)
  exact ofUpperSet_inj.mp (le_antisymm hle₁ hle₂)

/-- The two-element linearly ordered set `Fin 2` with the Alexandroff upper-set topology is
delta-generated and `T0`, yet fails to be `T1`. -/
theorem not_t1Space_fin_two : ¬ T1Space (WithUpperSet (Fin 2)) := by
  intro hT1
  have hcl : IsClosed ({toUpperSet (1 : Fin 2)} : Set (WithUpperSet (Fin 2))) :=
    hT1.t1 (toUpperSet (1 : Fin 2))
  have hlow : IsLowerSet ({toUpperSet (1 : Fin 2)} : Set (WithUpperSet (Fin 2))) :=
    (Topology.IsUpperSet.isClosed_iff_isLower).mp hcl
  have hle : toUpperSet (0 : Fin 2) ≤ toUpperSet (1 : Fin 2) :=
    toUpperSet_le_iff.mpr (by decide)
  have hmem : toUpperSet (0 : Fin 2) ∈ ({toUpperSet (1 : Fin 2)} : Set (WithUpperSet (Fin 2))) :=
    hlow hle rfl
  have heq : (0 : Fin 2) = 1 := toUpperSet_inj.mp hmem
  exact absurd heq (by decide)

end Topology.WithUpperSet

namespace Topology.IsUpperSet

/-- Every topological space carrying the upper-set topology of a preorder is delta-generated. -/
theorem deltaGeneratedSpace (α : Type u) [Preorder α] [TopologicalSpace α]
    [Topology.IsUpperSet α] : DeltaGeneratedSpace α :=
  (Topology.IsUpperSet.WithUpperSetHomeomorph (α := α)).isQuotientMap.isGeneratedBy

end Topology.IsUpperSet

namespace Topology.WithLowerSet

/-- Every preorder equipped with the lower-set topology (`WithLowerSet α`) is a delta-generated
topological space. -/
instance instDeltaGeneratedSpace {α : Type u} [Preorder α] :
    DeltaGeneratedSpace (WithLowerSet α) :=
  (Topology.WithUpperSet.toDualHomeomorph (α := αᵒᵈ)).isQuotientMap.isGeneratedBy

end Topology.WithLowerSet

namespace Topology.IsLowerSet

/-- Every topological space carrying the lower-set topology of a preorder is delta-generated. -/
theorem deltaGeneratedSpace (α : Type u) [Preorder α] [TopologicalSpace α]
    [Topology.IsLowerSet α] : DeltaGeneratedSpace α := by
  let e : WithLowerSet α ≃ₜ α :=
    WithLowerSet.ofLowerSet.toHomeomorphOfIsInducing
      ⟨Topology.IsLowerSet.topology_eq_lowerSetTopology (α := α) ▸ induced_id.symm⟩
  exact e.isQuotientMap.isGeneratedBy

end Topology.IsLowerSet

/-- Every Alexandrov-discrete topological space is delta-generated. -/
theorem AlexandrovDiscrete.deltaGeneratedSpace (α : Type u) [TopologicalSpace α]
    [AlexandrovDiscrete α] : DeltaGeneratedSpace α :=
  (homeoWithUpperSetTopologyorderIso α).symm.isQuotientMap.isGeneratedBy

namespace DeltaGenerated

/-- Specialization preorder functor `DeltaGenerated.{u} ⥤ Preord.{u}`. -/
abbrev toPreord : DeltaGenerated.{u} ⥤ Preord.{u} :=
  deltaGeneratedToTop.{u} ⋙ topToPreord

end DeltaGenerated

namespace Preord

/-- Continuous map between upper-set topologies induced by an order-preserving map. -/
def upperSetContinuousMap {α β : Type u} [Preorder α] [Preorder β] (f : α →o β) :
    C(Topology.WithUpperSet α, Topology.WithUpperSet β) where
  toFun x := Topology.WithUpperSet.toUpperSet (f (Topology.WithUpperSet.ofUpperSet x))
  continuous_toFun := by
    rw [continuous_def]
    intro U hU
    rw [Topology.IsUpperSet.isOpen_iff_isUpperSet] at hU ⊢
    intro x y hxy hxU
    exact hU (Topology.WithUpperSet.toUpperSet_le_iff.mpr
      (f.monotone (Topology.WithUpperSet.ofUpperSet_le_iff.mp hxy))) hxU

/-- Pointwise evaluation of `upperSetContinuousMap`. -/
@[simp, grind =]
lemma upperSetContinuousMap_apply {α β : Type u} [Preorder α] [Preorder β] (f : α →o β)
    (x : Topology.WithUpperSet α) :
    upperSetContinuousMap f x =
      Topology.WithUpperSet.toUpperSet (f (Topology.WithUpperSet.ofUpperSet x)) :=
  rfl

/-- Order-preserving map extracted from a continuous map between upper-set topologies. -/
def orderHomOfUpperSetContinuousMap {α β : Type u} [Preorder α] [Preorder β]
    (g : C(Topology.WithUpperSet α, Topology.WithUpperSet β)) : α →o β where
  toFun p := Topology.WithUpperSet.ofUpperSet (g (Topology.WithUpperSet.toUpperSet p))
  monotone' := by
    intro a b hab
    have hcl : IsClosed {y : Topology.WithUpperSet β |
        Topology.WithUpperSet.ofUpperSet y ≤
          Topology.WithUpperSet.ofUpperSet (g (Topology.WithUpperSet.toUpperSet b))} := by
      rw [Topology.IsUpperSet.isClosed_iff_isLower]
      intro x y hxy hx
      exact le_trans (Topology.WithUpperSet.ofUpperSet_le_iff.mp hxy) hx
    have hpre := hcl.preimage g.continuous
    have hlow := (Topology.IsUpperSet.isClosed_iff_isLower).mp hpre
    exact hlow (Topology.WithUpperSet.toUpperSet_le_iff.mpr hab) le_rfl

/-- Pointwise evaluation of `orderHomOfUpperSetContinuousMap`. -/
@[simp, grind =]
lemma orderHomOfUpperSetContinuousMap_apply {α β : Type u} [Preorder α] [Preorder β]
    (g : C(Topology.WithUpperSet α, Topology.WithUpperSet β)) (p : α) :
    orderHomOfUpperSetContinuousMap g p =
      Topology.WithUpperSet.ofUpperSet (g (Topology.WithUpperSet.toUpperSet p)) :=
  rfl

/-- Covariant functor equipping each preordered type with its Alexandroff upper-set topology as an
object of `DeltaGenerated`. -/
abbrev toDeltaGenerated : Preord.{u} ⥤ DeltaGenerated.{u} where
  obj P := DeltaGenerated.of (Topology.WithUpperSet P)
  map {P Q} f := ObjectProperty.homMk (TopCat.ofHom (upperSetContinuousMap f.hom))
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

/-- `Preord.toDeltaGenerated` is fully faithful, because continuous maps between upper-set
topologies coincide with monotone maps. -/
def fullyFaithfulToDeltaGenerated : toDeltaGenerated.{u}.FullyFaithful where
  preimage {P Q} g := Preord.ofHom (orderHomOfUpperSetContinuousMap g.hom.hom)
  map_preimage {P Q} g := by ext x; rfl
  preimage_map {P Q} f := by ext p; rfl

/-- Fullness instance for `Preord.toDeltaGenerated`. -/
instance instFullToDeltaGenerated : toDeltaGenerated.{u}.Full :=
  fullyFaithfulToDeltaGenerated.full

/-- Faithfulness instance for `Preord.toDeltaGenerated`. -/
instance instFaithfulToDeltaGenerated : toDeltaGenerated.{u}.Faithful :=
  fullyFaithfulToDeltaGenerated.faithful

/-- Continuous map `WithUpperSet P → X` transposed from a monotone map `P →o Specialization X`. -/
def continuousMapOfSpecializationOrderHom {P X : Type u} [Preorder P]
    [TopologicalSpace X] (f : P →o Specialization X) :
    C(Topology.WithUpperSet P, X) where
  toFun x := Specialization.ofEquiv (f (Topology.WithUpperSet.ofUpperSet x))
  continuous_toFun := by
    rw [continuous_def]
    intro V hV
    rw [Topology.IsUpperSet.isOpen_iff_isUpperSet]
    intro x y hxy hxV
    have hmono :
        f (Topology.WithUpperSet.ofUpperSet x) ≤
          f (Topology.WithUpperSet.ofUpperSet y) :=
      f.monotone (Topology.WithUpperSet.ofUpperSet_le_iff.mpr hxy)
    have hsp :
        Specializes (Specialization.ofEquiv (f (Topology.WithUpperSet.ofUpperSet y)))
          (Specialization.ofEquiv (f (Topology.WithUpperSet.ofUpperSet x))) :=
      Specialization.ofEquiv_specializes_ofEquiv.mpr hmono
    exact hsp.mem_open hV hxV

/-- Pointwise evaluation of `continuousMapOfSpecializationOrderHom`. -/
@[simp, grind =]
lemma continuousMapOfSpecializationOrderHom_apply {P X : Type u} [Preorder P]
    [TopologicalSpace X] (f : P →o Specialization X) (x : Topology.WithUpperSet P) :
    continuousMapOfSpecializationOrderHom f x =
      Specialization.ofEquiv (f (Topology.WithUpperSet.ofUpperSet x)) :=
  rfl

/-- Equipping preorders with their Alexandroff upper-set topology is left adjoint to the
specialization preorder functor `DeltaGenerated.toPreord`. -/
def alexandroffSpecializationAdjunction :
    toDeltaGenerated.{u} ⊣ DeltaGenerated.toPreord.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P X ↦
        { toFun := fun g ↦
            Preord.ofHom
              ((Specialization.map g.hom.hom).comp
                (orderIsoSpecializationWithUpperSetTopology P).toOrderEmbedding.toOrderHom)
          invFun := fun f ↦
            ObjectProperty.homMk (TopCat.ofHom (continuousMapOfSpecializationOrderHom f.hom))
          left_inv := fun g ↦ by ext x; rfl
          right_inv := fun f ↦ by ext p; rfl }
      homEquiv_naturality_left_symm := fun {P' P X} h f ↦ by ext x; rfl
      homEquiv_naturality_right := fun {P X Y} g k ↦ by ext p; rfl }

end Preord

namespace PartOrd

/-- Covariant functor equipping each partially ordered set with its Alexandroff upper-set topology
as an object of `DeltaGenerated`. -/
abbrev toDeltaGenerated : PartOrd.{u} ⥤ DeltaGenerated.{u} where
  obj P := DeltaGenerated.of (Topology.WithUpperSet P)
  map {P Q} f := ObjectProperty.homMk (TopCat.ofHom (Preord.upperSetContinuousMap f.hom))
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

/-- `PartOrd.toDeltaGenerated` is fully faithful. -/
def fullyFaithfulToDeltaGenerated : toDeltaGenerated.{u}.FullyFaithful where
  preimage {P Q} g := PartOrd.ofHom (Preord.orderHomOfUpperSetContinuousMap g.hom.hom)
  map_preimage {P Q} g := by ext x; rfl
  preimage_map {P Q} f := by ext p; rfl

/-- Fullness instance for `PartOrd.toDeltaGenerated`. -/
instance instFullToDeltaGenerated : toDeltaGenerated.{u}.Full :=
  fullyFaithfulToDeltaGenerated.full

/-- Faithfulness instance for `PartOrd.toDeltaGenerated`. -/
instance instFaithfulToDeltaGenerated : toDeltaGenerated.{u}.Faithful :=
  fullyFaithfulToDeltaGenerated.faithful

/-- The Alexandroff space of the one-point poset `PUnit` is terminal in `DeltaGenerated`. -/
def isTerminalToDeltaGeneratedPUnit :
    Limits.IsTerminal (toDeltaGenerated.obj (PartOrd.of PUnit.{u + 1})) :=
  Limits.IsTerminal.ofUniqueHom
    (fun X ↦ ObjectProperty.homMk
      (TopCat.ofHom ⟨fun _ : X.obj ↦ Topology.WithUpperSet.toUpperSet PUnit.unit,
        continuous_const⟩))
    (fun X m ↦ by
      ext x
      exact @Subsingleton.elim (Topology.WithUpperSet PUnit.{u + 1})
        (Topology.WithUpperSet.ofUpperSet.subsingleton) _ _)

end PartOrd
