module

public import PaperLib.Algebra.Group.InverseSemigroup
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.InductiveDimension.Classes
public import TauCeti.Topology.CategoryTheory.ActionGroupoid.Basic
public import TauCeti.Topology.CategoryTheory.Etale
public import TauCeti.Topology.CategoryTheory.Groupoid.Basic
public import TauCeti.Topology.CategoryTheory.Groupoid.Constructions
public import TauCeti.Topology.CategoryTheory.Groupoid.Effective.TrivialGerbe
public import TauCeti.Topology.CategoryTheory.Groupoid.Examples

/-!
# Étale and Ample Groupoids, Bisections, and Canonical Examples

Topological foundations of étale and ample groupoids on top of Mathlib's `CategoryTheory.IsGroupoid`
(`Quiver.Total`) and TauCeti's `TauCeti.IsTopologicalGroupoid`. Following Renault (1980), Paterson
(1999), Steinberg (2010), and Sims (2020), we use the geometric multiplication order: for composable
`γ, η : Quiver.Total C` with `γ.left = η.right`, `mulArrow γ η h` is `η.comp γ h.symm`.

## Main declarations

* `AmpleGroupoid.unitArrow`, `unitSpace`, `invArrow`, `mulArrow`, `SourceFiber`, `RangeFiber`,
  `invFiberEquiv`, `rightTranslateEquiv`, `leftTranslateEquiv`, `quotientLeftEquiv`,
  `quotientRightEquiv`.
* `AmpleGroupoid.IsEtaleGroupoid`, `compactOpenBisectionSets`, `IsAmpleGroupoid`,
  `isLocalHomeomorph_target`, `discreteTopology_sourceFiber`, `discreteTopology_rangeFiber`,
  `isOpen_unitSpace`, `isClopen_unitSpace`, `t2Space_objects`, `locallyCompactSpace_total`,
  `locallyCompactSpace_objects`, `zeroDimensionalSpace_total`, `zeroDimensionalSpace_objects`.
* `AmpleGroupoid.Bisection`, `Bisection.instInverseSemigroup`, `compactOpenBisections`,
  `CompactOpenBisection`, `CompactOpenBisection.instInverseSemigroup`, `CompactOpenBisection.inter`,
  `CompactOpenBisection.sdiff`.
* `AmpleGroupoid.isotropyBundle`, `IsEffectiveGroupoid`, `orbit`, `IsInvariantSet`,
  `IsMinimalGroupoid`, `isMinimalGroupoid_iff_forall_isClosed_invariant`.
* `AmpleGroupoid.instIsEtaleGroupoidSingleObj`, `instIsAmpleGroupoidSingleObj`,
  `isMinimalGroupoid_singleObj`, `isEffectiveGroupoid_singleObj_iff`,
  `instIsEtaleGroupoidDiscrete`, `instIsAmpleGroupoidDiscrete`, `isEffectiveGroupoid_discrete`,
  `instIsEtaleGroupoidActionCategory`, `instIsAmpleGroupoidActionCategory`, and the three
  nontrivial separation witnesses `exists_nontrivial_*_ample`.
-/

public section

open CategoryTheory Filter Set Topology

namespace AmpleGroupoid

universe u v

/-! ### Arrow Algebra and Source / Range Fibers -/

section ArrowAlgebra

variable {C : Type u} [Category.{v} C]

/-- The identity arrow `(x, x, 𝟙 x)` associated to an object `x` of `C`. -/
@[expose] def unitArrow (x : C) : Quiver.Total C := ⟨x, x, 𝟙 x⟩

/-- Definitional unfolding of `AmpleGroupoid.unitArrow`. -/
theorem unitArrow_def (x : C) : unitArrow x = ⟨x, x, 𝟙 x⟩ := rfl

@[simp, grind =] theorem unitArrow_left (x : C) : (unitArrow x).left = x := rfl

@[simp, grind =] theorem unitArrow_right (x : C) : (unitArrow x).right = x := rfl

/-- `unitArrow` is injective because `Quiver.Total.left` is a left inverse. -/
theorem unitArrow_injective : Function.Injective (unitArrow (C := C)) :=
  fun _ _ h ↦ congrArg Quiver.Total.left h

@[simp, grind =]
theorem unitArrow_inj {x y : C} : unitArrow x = unitArrow y ↔ x = y :=
  unitArrow_injective.eq_iff

variable (C) in
/-- The unit space `G^{(0)} ⊆ G`, realized as the range of `unitArrow`. -/
@[expose] def unitSpace : Set (Quiver.Total C) := Set.range (unitArrow (C := C))

/-- Definitional unfolding of `AmpleGroupoid.unitSpace`. -/
theorem unitSpace_def : unitSpace C = Set.range (unitArrow (C := C)) := rfl

theorem mem_unitSpace_iff {γ : Quiver.Total C} :
    γ ∈ unitSpace C ↔ ∃ x : C, unitArrow x = γ := Iff.rfl

theorem unitArrow_mem_unitSpace (x : C) : unitArrow x ∈ unitSpace C := ⟨x, rfl⟩

/-- An arrow belongs to `unitSpace C` iff it equals `unitArrow γ.left`. -/
theorem mem_unitSpace_iff_eq_unitArrow_left {γ : Quiver.Total C} :
    γ ∈ unitSpace C ↔ γ = unitArrow γ.left :=
  ⟨fun ⟨_, hx⟩ ↦ hx ▸ rfl, fun h ↦ ⟨γ.left, h.symm⟩⟩

/-- Geometric composition `γ * η` of composable arrows with `γ.left = η.right` (source of `γ`
equals range of `η`), agreeing with the categorical composite `η.comp γ h.symm`. -/
@[expose] def mulArrow (γ η : Quiver.Total C) (h : γ.left = η.right) : Quiver.Total C :=
  ⟨η.left, γ.right, η.hom ≫ eqToHom h.symm ≫ γ.hom⟩

/-- `mulArrow γ η h` agrees with TauCeti's categorical composite `η.comp γ h.symm`. -/
theorem mulArrow_eq_comp (γ η : Quiver.Total C) (h : γ.left = η.right) :
    mulArrow γ η h = η.comp γ h.symm :=
  (Quiver.Total.comp_def η γ h.symm).symm

@[simp, grind =]
theorem mulArrow_left (γ η : Quiver.Total C) (h : γ.left = η.right) :
    (mulArrow γ η h).left = η.left := rfl

@[simp, grind =]
theorem mulArrow_right (γ η : Quiver.Total C) (h : γ.left = η.right) :
    (mulArrow γ η h).right = γ.right := rfl

/-- Proof irrelevance / congruence for `mulArrow`. -/
theorem mulArrow_congr {γ γ' η η' : Quiver.Total C} (hγ : γ = γ') (hη : η = η')
    (h : γ.left = η.right) (h' : γ'.left = η'.right) :
    mulArrow γ η h = mulArrow γ' η' h' := by
  subst hγ hη; rfl

theorem unitArrow_mulArrow (γ : Quiver.Total C) (h : (unitArrow γ.right).left = γ.right := rfl) :
    mulArrow (unitArrow γ.right) γ h = γ := by
  obtain ⟨x, y, f⟩ := γ; dsimp only [mulArrow, unitArrow]; simp

theorem mulArrow_unitArrow (γ : Quiver.Total C) (h : γ.left = (unitArrow γ.left).right := rfl) :
    mulArrow γ (unitArrow γ.left) h = γ := by
  obtain ⟨x, y, f⟩ := γ; dsimp only [mulArrow, unitArrow]; simp

/-- Associativity of geometric arrow multiplication. -/
theorem mulArrow_assoc (α β γ : Quiver.Total C) (hαβ : α.left = β.right) (hβγ : β.left = γ.right) :
    mulArrow (mulArrow α β hαβ) γ hβγ = mulArrow α (mulArrow β γ hβγ) hαβ := by
  obtain ⟨x₁, y₁, f₁⟩ := α; obtain ⟨x₂, y₂, f₂⟩ := β; obtain ⟨x₃, y₃, f₃⟩ := γ
  dsimp only [mulArrow] at hαβ hβγ ⊢; subst hαβ hβγ; simp

variable [IsGroupoid C]

/-- The inverse arrow `γ⁻¹` of a total arrow `γ` in a groupoid. -/
@[expose] noncomputable def invArrow (γ : Quiver.Total C) : Quiver.Total C :=
  ⟨γ.right, γ.left, inv γ.hom⟩

/-- Definitional unfolding of `AmpleGroupoid.invArrow`. -/
theorem invArrow_def (γ : Quiver.Total C) : invArrow γ = ⟨γ.right, γ.left, inv γ.hom⟩ := rfl

@[simp, grind =] theorem invArrow_left (γ : Quiver.Total C) : (invArrow γ).left = γ.right := rfl

@[simp, grind =] theorem invArrow_right (γ : Quiver.Total C) : (invArrow γ).right = γ.left := rfl

@[simp, grind =]
theorem invArrow_invArrow (γ : Quiver.Total C) : invArrow (invArrow γ) = γ := by
  obtain ⟨x, y, f⟩ := γ; simp [invArrow]

/-- `invArrow` is an involution, hence injective. -/
theorem invArrow_injective : Function.Injective (invArrow (C := C)) :=
  Function.LeftInverse.injective invArrow_invArrow

@[simp, grind =]
theorem invArrow_unitArrow (x : C) : invArrow (unitArrow x) = unitArrow x := by
  simp [invArrow, unitArrow]

theorem invArrow_mulArrow_self (γ : Quiver.Total C) (h : (invArrow γ).left = γ.right := rfl) :
    mulArrow (invArrow γ) γ h = unitArrow γ.left := by
  obtain ⟨x, y, f⟩ := γ; dsimp only [mulArrow, invArrow, unitArrow]; simp

theorem mulArrow_invArrow_self (γ : Quiver.Total C) (h : γ.left = (invArrow γ).right := rfl) :
    mulArrow γ (invArrow γ) h = unitArrow γ.right := by
  obtain ⟨x, y, f⟩ := γ; dsimp only [mulArrow, invArrow, unitArrow]; simp

/-- Inversion reverses geometric arrow multiplication: `(γ η)⁻¹ = η⁻¹ γ⁻¹`. -/
theorem invArrow_mulArrow (γ η : Quiver.Total C) (h : γ.left = η.right) :
    invArrow (mulArrow γ η h) = mulArrow (invArrow η) (invArrow γ) h.symm := by
  obtain ⟨x₁, y₁, f₁⟩ := γ; obtain ⟨x₂, y₂, f₂⟩ := η
  dsimp only [mulArrow, invArrow] at h ⊢; subst h; simp

/-- Left cancellation: `γ⁻¹ (γ η) = η`. -/
theorem invArrow_mul_mulArrow (γ η : Quiver.Total C) (h : γ.left = η.right) :
    mulArrow (invArrow γ) (mulArrow γ η h) rfl = η := by
  obtain ⟨x₁, y₁, f₁⟩ := γ; obtain ⟨x₂, y₂, f₂⟩ := η
  dsimp only [mulArrow, invArrow] at h ⊢; subst h; simp

/-- Right cancellation: `(γ η) η⁻¹ = γ`. -/
theorem mulArrow_mul_invArrow (γ η : Quiver.Total C) (h : γ.left = η.right) :
    mulArrow (mulArrow γ η h) (invArrow η) rfl = γ := by
  obtain ⟨x₁, y₁, f₁⟩ := γ; obtain ⟨x₂, y₂, f₂⟩ := η
  dsimp only [mulArrow, invArrow] at h ⊢; subst h; simp

/-- Left cancellation law for `mulArrow`. -/
theorem mulArrow_cancel_left {γ η₁ η₂ : Quiver.Total C}
    (h₁ : γ.left = η₁.right) (h₂ : γ.left = η₂.right)
    (heq : mulArrow γ η₁ h₁ = mulArrow γ η₂ h₂) : η₁ = η₂ := by
  rw [← invArrow_mul_mulArrow γ η₁ h₁, ← invArrow_mul_mulArrow γ η₂ h₂]
  exact mulArrow_congr rfl heq rfl rfl

/-- Right cancellation law for `mulArrow`. -/
theorem mulArrow_cancel_right {γ₁ γ₂ η : Quiver.Total C}
    (h₁ : γ₁.left = η.right) (h₂ : γ₂.left = η.right)
    (heq : mulArrow γ₁ η h₁ = mulArrow γ₂ η h₂) : γ₁ = γ₂ := by
  rw [← mulArrow_mul_invArrow γ₁ η h₁, ← mulArrow_mul_invArrow γ₂ η h₂]
  exact mulArrow_congr heq rfl rfl rfl

/-- Solving `α β = γ` for `α`: `α = γ β⁻¹`. -/
theorem eq_mulArrow_invArrow_of_mulArrow_eq {α β γ : Quiver.Total C}
    (h : α.left = β.right) (heq : mulArrow α β h = γ) :
    α = mulArrow γ (invArrow β) (by rw [← heq]; rfl) := by
  subst heq; exact (mulArrow_mul_invArrow α β h).symm

/-- Solving `α β = γ` for `β`: `β = α⁻¹ γ`. -/
theorem eq_invArrow_mulArrow_of_mulArrow_eq {α β γ : Quiver.Total C}
    (h : α.left = β.right) (heq : mulArrow α β h = γ) :
    β = mulArrow (invArrow α) γ (by rw [← heq]; rfl) := by
  subst heq; exact (invArrow_mul_mulArrow α β h).symm

end ArrowAlgebra

section Fibers

variable (C : Type u) [Category.{v} C]

/-- The source fiber `G_x = s⁻¹({x}) = {γ ∈ G | s(γ) = x}` at an object `x ∈ C`. -/
abbrev SourceFiber (x : C) : Type max u v := {γ : Quiver.Total C // γ.left = x}

/-- The range fiber `G^x = r⁻¹({x}) = {γ ∈ G | r(γ) = x}` at an object `x ∈ C`. -/
abbrev RangeFiber (x : C) : Type max u v := {γ : Quiver.Total C // γ.right = x}

variable {C}

/-- The canonical unit arrow `1_x` viewed in the source fiber `G_x`. -/
@[expose] def SourceFiber.unit (x : C) : SourceFiber C x := ⟨unitArrow x, rfl⟩

/-- The canonical unit arrow `1_x` viewed in the range fiber `G^x`. -/
@[expose] def RangeFiber.unit (x : C) : RangeFiber C x := ⟨unitArrow x, rfl⟩

@[simp, grind =] theorem SourceFiber.unit_val (x : C) : (SourceFiber.unit x).1 = unitArrow x := rfl

@[simp, grind =] theorem RangeFiber.unit_val (x : C) : (RangeFiber.unit x).1 = unitArrow x := rfl

variable [IsGroupoid C]

/-- Arrow inversion induces a canonical bijection `G_x ≃ G^x` between source and range fibers. -/
noncomputable def invFiberEquiv (x : C) : SourceFiber C x ≃ RangeFiber C x where
  toFun γ := ⟨invArrow γ.1, γ.2⟩
  invFun γ := ⟨invArrow γ.1, γ.2⟩
  left_inv γ := Subtype.ext (invArrow_invArrow γ.1)
  right_inv γ := Subtype.ext (invArrow_invArrow γ.1)

@[simp, grind =]
theorem invFiberEquiv_apply (x : C) (γ : SourceFiber C x) :
    (invFiberEquiv x γ).1 = invArrow γ.1 := by rfl

@[simp, grind =]
theorem invFiberEquiv_symm_apply (x : C) (γ : RangeFiber C x) :
    ((invFiberEquiv x).symm γ).1 = invArrow γ.1 := by rfl

/-- Right translation by an arrow `γ : G` gives a bijection `G_{r(γ)} ≃ G_{s(γ)}` sending
`η ↦ η γ`. -/
noncomputable def rightTranslateEquiv (γ : Quiver.Total C) :
    SourceFiber C γ.right ≃ SourceFiber C γ.left where
  toFun η := ⟨mulArrow η.1 γ η.2, rfl⟩
  invFun β := ⟨mulArrow β.1 (invArrow γ) β.2, rfl⟩
  left_inv η := Subtype.ext (mulArrow_mul_invArrow η.1 γ η.2)
  right_inv β := Subtype.ext (by
    obtain ⟨x₁, y₁, f₁⟩ := γ; obtain ⟨⟨x₂, y₂, f₂⟩, hβ⟩ := β
    dsimp only [mulArrow, invArrow] at hβ ⊢; subst hβ; simp)

@[simp, grind =]
theorem rightTranslateEquiv_apply (γ : Quiver.Total C) (η : SourceFiber C γ.right) :
    (rightTranslateEquiv γ η).1 = mulArrow η.1 γ η.2 := by rfl

@[simp, grind =]
theorem rightTranslateEquiv_symm_apply (γ : Quiver.Total C) (β : SourceFiber C γ.left) :
    ((rightTranslateEquiv γ).symm β).1 = mulArrow β.1 (invArrow γ) β.2 := by rfl

/-- Left translation by an arrow `γ : G` gives a bijection `G^{s(γ)} ≃ G^{r(γ)}` sending
`η ↦ γ η`. -/
noncomputable def leftTranslateEquiv (γ : Quiver.Total C) :
    RangeFiber C γ.left ≃ RangeFiber C γ.right where
  toFun η := ⟨mulArrow γ η.1 η.2.symm, rfl⟩
  invFun β := ⟨mulArrow (invArrow γ) β.1 β.2.symm, rfl⟩
  left_inv η := Subtype.ext (invArrow_mul_mulArrow γ η.1 η.2.symm)
  right_inv β := Subtype.ext (by
    obtain ⟨x₁, y₁, f₁⟩ := γ; obtain ⟨⟨x₂, y₂, f₂⟩, hβ⟩ := β
    dsimp only [mulArrow, invArrow] at hβ ⊢; subst hβ; simp)

@[simp, grind =]
theorem leftTranslateEquiv_apply (γ : Quiver.Total C) (η : RangeFiber C γ.left) :
    (leftTranslateEquiv γ η).1 = mulArrow γ η.1 η.2.symm := by rfl

@[simp, grind =]
theorem leftTranslateEquiv_symm_apply (γ : Quiver.Total C) (β : RangeFiber C γ.right) :
    ((leftTranslateEquiv γ).symm β).1 = mulArrow (invArrow γ) β.1 β.2.symm := by rfl

/-- For fixed `γ ∈ G_x`, the map `β ↦ γ β⁻¹` is a bijection `G_x ≃ G^{r(γ)}`. -/
noncomputable def quotientLeftEquiv {x : C} (γ : SourceFiber C x) :
    SourceFiber C x ≃ RangeFiber C γ.1.right where
  toFun β := ⟨mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm), rfl⟩
  invFun α := ⟨mulArrow (invArrow α.1) γ.1 α.2, γ.2⟩
  left_inv β := Subtype.ext (by
    obtain ⟨⟨x₁, y₁, f₁⟩, hγ⟩ := γ; obtain ⟨⟨x₂, y₂, f₂⟩, hβ⟩ := β
    dsimp only [mulArrow, invArrow] at hγ hβ ⊢; subst hγ hβ; simp)
  right_inv α := Subtype.ext (by
    obtain ⟨⟨x₁, y₁, f₁⟩, hγ⟩ := γ; obtain ⟨⟨x₂, y₂, f₂⟩, hα⟩ := α
    dsimp only [mulArrow, invArrow] at hγ hα ⊢; subst hγ hα; simp)

@[simp, grind =]
theorem quotientLeftEquiv_apply {x : C} (γ β : SourceFiber C x) :
    (quotientLeftEquiv γ β).1 = mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm) := by rfl

/-- For fixed `β ∈ G_x`, the map `γ ↦ γ β⁻¹` is a bijection `G_x ≃ G_{r(β)}`. -/
noncomputable def quotientRightEquiv {x : C} (β : SourceFiber C x) :
    SourceFiber C x ≃ SourceFiber C β.1.right where
  toFun γ := ⟨mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm), rfl⟩
  invFun α := ⟨mulArrow α.1 β.1 α.2, β.2⟩
  left_inv γ := Subtype.ext (by
    obtain ⟨⟨x₁, y₁, f₁⟩, hβ⟩ := β; obtain ⟨⟨x₂, y₂, f₂⟩, hγ⟩ := γ
    dsimp only [mulArrow, invArrow] at hβ hγ ⊢; subst hβ hγ; simp)
  right_inv α := Subtype.ext (mulArrow_mul_invArrow α.1 β.1 α.2)

@[simp, grind =]
theorem quotientRightEquiv_apply {x : C} (β γ : SourceFiber C x) :
    (quotientRightEquiv β γ).1 = mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm) := by rfl

end Fibers

/-! ### Étale and Ample Groupoids -/

section EtaleAndAmple

variable (C : Type u) [Category.{v} C]

/-- The collection of all compact open bisections as subsets of `Quiver.Total C`. -/
@[expose] def compactOpenBisectionSets [TopologicalSpace (Quiver.Total C)] :
    Set (Set (Quiver.Total C)) :=
  {U : Set (Quiver.Total C) | IsCompact U ∧ IsOpen U ∧
    Set.InjOn Quiver.Total.left U ∧ Set.InjOn Quiver.Total.right U}

/-- Definitional unfolding of `AmpleGroupoid.compactOpenBisectionSets`. -/
theorem compactOpenBisectionSets_def [TopologicalSpace (Quiver.Total C)] :
    compactOpenBisectionSets C = {U : Set (Quiver.Total C) | IsCompact U ∧ IsOpen U ∧
      Set.InjOn Quiver.Total.left U ∧ Set.InjOn Quiver.Total.right U} := rfl

@[simp, grind =]
theorem mem_compactOpenBisectionSets_iff [TopologicalSpace (Quiver.Total C)]
    {U : Set (Quiver.Total C)} :
    U ∈ compactOpenBisectionSets C ↔
      IsCompact U ∧ IsOpen U ∧
        Set.InjOn Quiver.Total.left U ∧ Set.InjOn Quiver.Total.right U := Iff.rfl

variable [IsGroupoid C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]

/-- An **étale groupoid** is a topological groupoid (`TauCeti.IsTopologicalGroupoid C`) whose
source map `Quiver.Total.left : Quiver.Total C → C` is a local homeomorphism. -/
class IsEtaleGroupoid : Prop extends TauCeti.IsTopologicalGroupoid C where
  /-- The source map is a local homeomorphism. -/
  isLocalHomeomorph_source :
    IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C)

/-- An **ample groupoid** is an étale groupoid whose arrow space admits a topological basis
consisting of compact open bisections. -/
class IsAmpleGroupoid : Prop extends IsEtaleGroupoid C where
  /-- Compact open bisections form a topological basis for `Quiver.Total C`. -/
  isTopologicalBasis_compactOpenBisections :
    TopologicalSpace.IsTopologicalBasis (compactOpenBisectionSets C)

end EtaleAndAmple

section EtaleProperties

variable {C : Type u} [Category.{v} C] [IsGroupoid C]
  [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]

/-- Arrow inversion equals `TauCeti.IsTopologicalGroupoid.inverseHomeomorph C`. -/
theorem invArrow_eq_inverseHomeomorph [TauCeti.IsTopologicalGroupoid C] (γ : Quiver.Total C) :
    invArrow γ = TauCeti.IsTopologicalGroupoid.inverseHomeomorph C γ :=
  (TauCeti.IsTopologicalGroupoid.inverseHomeomorph_apply C γ).symm

/-- Arrow inversion is continuous in a topological groupoid. -/
theorem continuous_invArrow [TauCeti.IsTopologicalGroupoid C] :
    Continuous (invArrow (C := C)) :=
  TauCeti.IsTopologicalGroupoid.continuous_inverse

/-- Geometric multiplication is continuous on the subspace of composable pairs. -/
theorem continuous_mulArrow [TauCeti.IsTopologicalGroupoid C] :
    Continuous (fun p : {p : Quiver.Total C × Quiver.Total C // p.1.left = p.2.right} ↦
      mulArrow p.1.1 p.1.2 p.2) := by
  let swap : {p : Quiver.Total C × Quiver.Total C // p.1.left = p.2.right} →
      {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} :=
    fun p ↦ ⟨(p.1.2, p.1.1), p.2.symm⟩
  have hswap : Continuous swap :=
    ((continuous_snd.comp continuous_subtype_val).prodMk
      (continuous_fst.comp continuous_subtype_val)).subtype_mk _
  exact (TauCeti.IsTopologicalGroupoid.continuous_comp.comp hswap).congr fun p ↦
    (mulArrow_eq_comp p.1.1 p.1.2 p.2).symm

/-- In a Hausdorff topological groupoid, the object space `C` is Hausdorff. -/
theorem t2Space_objects [TauCeti.IsTopologicalGroupoid C] [T2Space (Quiver.Total C)] :
    T2Space C :=
  (TauCeti.IsTopologicalGroupoid.isEmbedding_unit C).t2Space

variable [IsEtaleGroupoid C]

/-- The target (range) map of an étale groupoid is also a local homeomorphism. -/
theorem isLocalHomeomorph_target :
    IsLocalHomeomorph (Quiver.Total.right : Quiver.Total C → C) :=
  (TauCeti.IsTopologicalGroupoid.isLocalHomeomorph_source_iff_target C).mp
    IsEtaleGroupoid.isLocalHomeomorph_source

/-- The source map of an étale groupoid is an open map. -/
theorem isOpenMap_source : IsOpenMap (Quiver.Total.left : Quiver.Total C → C) :=
  IsEtaleGroupoid.isLocalHomeomorph_source.isOpenMap

/-- The target map of an étale groupoid is an open map. -/
theorem isOpenMap_target : IsOpenMap (Quiver.Total.right : Quiver.Total C → C) :=
  (isLocalHomeomorph_target (C := C)).isOpenMap

/-- The unit space `G^{(0)}` is open in any étale groupoid. -/
theorem isOpen_unitSpace : IsOpen (unitSpace C) :=
  TauCeti.isOpen_range_unit TauCeti.IsTopologicalGroupoid.continuous_unit
    IsEtaleGroupoid.isLocalHomeomorph_source

/-- The unit space `G^{(0)}` is closed in any Hausdorff topological groupoid. -/
theorem isClosed_unitSpace [T2Space (Quiver.Total C)] : IsClosed (unitSpace C) :=
  TauCeti.isClosed_range_unit TauCeti.IsTopologicalGroupoid.continuous_unit
    TauCeti.IsTopologicalGroupoid.continuous_source

/-- The unit space `G^{(0)}` is clopen in any Hausdorff étale groupoid. -/
theorem isClopen_unitSpace [T2Space (Quiver.Total C)] : IsClopen (unitSpace C) :=
  ⟨isClosed_unitSpace, isOpen_unitSpace⟩

/-- The unit map `x ↦ 1_x` is an open embedding in any étale groupoid. -/
theorem isOpenEmbedding_unitArrow : IsOpenEmbedding (unitArrow (C := C)) :=
  ⟨TauCeti.IsTopologicalGroupoid.isEmbedding_unit C, isOpen_unitSpace⟩

/-- Every source fiber `G_x` of an étale groupoid carries the discrete topology. -/
theorem discreteTopology_sourceFiber (x : C) : DiscreteTopology (SourceFiber C x) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro γ
  obtain ⟨U, hU, hinj⟩ :=
    isLocallyInjective_iff_nhds.mp IsEtaleGroupoid.isLocalHomeomorph_source.isLocallyInjective γ.1
  obtain ⟨V, hVU, hVopen, hγV⟩ := mem_nhds_iff.mp hU
  have hEq : ({γ} : Set (SourceFiber C x)) = Subtype.val ⁻¹' V := by
    ext η; simp only [Set.mem_singleton_iff, Set.mem_preimage]
    exact ⟨fun h ↦ h ▸ hγV, fun hηV ↦
      Subtype.ext (hinj (hVU hηV) (hVU hγV) (η.2.trans γ.2.symm))⟩
  rw [hEq]
  exact hVopen.preimage continuous_subtype_val

/-- Every range fiber `G^x` of an étale groupoid carries the discrete topology. -/
theorem discreteTopology_rangeFiber (x : C) : DiscreteTopology (RangeFiber C x) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro γ
  obtain ⟨U, hU, hinj⟩ :=
    isLocallyInjective_iff_nhds.mp (isLocalHomeomorph_target (C := C)).isLocallyInjective γ.1
  obtain ⟨V, hVU, hVopen, hγV⟩ := mem_nhds_iff.mp hU
  have hEq : ({γ} : Set (RangeFiber C x)) = Subtype.val ⁻¹' V := by
    ext η; simp only [Set.mem_singleton_iff, Set.mem_preimage]
    exact ⟨fun h ↦ h ▸ hγV, fun hηV ↦
      Subtype.ext (hinj (hVU hηV) (hVU hγV) (η.2.trans γ.2.symm))⟩
  rw [hEq]
  exact hVopen.preimage continuous_subtype_val

/-- Every compact subset of a Hausdorff étale groupoid intersects each source fiber in finitely
many arrows. -/
theorem finite_sourceFiber_inter_of_isCompact [T2Space (Quiver.Total C)]
    {K : Set (Quiver.Total C)} (hK : IsCompact K) (x : C) :
    Set.Finite {γ : Quiver.Total C | γ ∈ K ∧ γ.left = x} := by
  have : T2Space C := t2Space_objects
  have hclosed : IsClosed (Quiver.Total.left ⁻¹' ({x} : Set C)) :=
    isClosed_singleton.preimage TauCeti.IsTopologicalGroupoid.continuous_source
  have hcomp : IsCompact (K ∩ Quiver.Total.left ⁻¹' {x}) := hK.inter_right hclosed
  have himg : (Subtype.val : SourceFiber C x → Quiver.Total C) ''
      {γ : SourceFiber C x | γ.1 ∈ K} = K ∩ Quiver.Total.left ⁻¹' {x} := by
    ext a
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, Subtype.exists]
    exact ⟨fun ⟨_, hb, hbK, hba⟩ ↦ hba ▸ ⟨hbK, hb⟩, fun ⟨haK, hax⟩ ↦ ⟨a, hax, haK, rfl⟩⟩
  have hsub : IsCompact {γ : SourceFiber C x | γ.1 ∈ K} :=
    (Topology.IsInducing.subtypeVal
      (t := {γ : Quiver.Total C | γ.left = x})).isCompact_iff.mpr (himg.symm ▸ hcomp)
  have : DiscreteTopology (SourceFiber C x) := discreteTopology_sourceFiber x
  have hfin : ({γ : SourceFiber C x | γ.1 ∈ K}).Finite := hsub.finite_of_discrete
  exact (hfin.image Subtype.val).subset fun a ⟨haK, hax⟩ ↦ ⟨⟨a, hax⟩, haK, rfl⟩

/-- Every compact subset of a Hausdorff étale groupoid intersects each range fiber in finitely
many arrows. -/
theorem finite_rangeFiber_inter_of_isCompact [T2Space (Quiver.Total C)]
    {K : Set (Quiver.Total C)} (hK : IsCompact K) (x : C) :
    Set.Finite {γ : Quiver.Total C | γ ∈ K ∧ γ.right = x} := by
  have hfin := finite_sourceFiber_inter_of_isCompact (hK.image continuous_invArrow) x
  exact (hfin.image invArrow).subset fun a ⟨haK, hax⟩ ↦
    ⟨invArrow a, ⟨⟨a, haK, rfl⟩, hax⟩, invArrow_invArrow a⟩

end EtaleProperties

section AmpleProperties

variable {C : Type u} [Category.{v} C] [IsGroupoid C]
  [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]
  [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]

/-- Every Hausdorff ample groupoid has a locally compact arrow space. -/
theorem locallyCompactSpace_total : LocallyCompactSpace (Quiver.Total C) := by
  have : WeaklyLocallyCompactSpace (Quiver.Total C) := ⟨fun γ ↦ by
    obtain ⟨U, hU, hγU, _⟩ :=
      (IsAmpleGroupoid.isTopologicalBasis_compactOpenBisections (C := C)).mem_nhds_iff.mp
        Filter.univ_mem
    exact ⟨U, hU.1, hU.2.1.mem_nhds hγU⟩⟩
  infer_instance

/-- Every Hausdorff ample groupoid has a locally compact unit (object) space. -/
theorem locallyCompactSpace_objects : LocallyCompactSpace C := by
  have : T2Space C := t2Space_objects
  have : WeaklyLocallyCompactSpace C := ⟨fun x ↦ by
    obtain ⟨U, hU, hxU, _⟩ :=
      (IsAmpleGroupoid.isTopologicalBasis_compactOpenBisections (C := C)).mem_nhds_iff.mp
        (isOpen_unitSpace.mem_nhds (unitArrow_mem_unitSpace x))
    exact ⟨Quiver.Total.left '' U,
      hU.1.image TauCeti.IsTopologicalGroupoid.continuous_source,
      (isOpenMap_source U hU.2.1).mem_nhds ⟨unitArrow x, hxU, rfl⟩⟩⟩
  infer_instance

/-- Every Hausdorff ample groupoid has a zero-dimensional arrow space (basis of clopen sets). -/
theorem zeroDimensionalSpace_total : ZeroDimensionalSpace (Quiver.Total C) :=
  ZeroDimensionalSpace.of_isTopologicalBasis
    (fun _ (hU : _ ∈ compactOpenBisectionSets C) ↦ ⟨hU.1.isClosed, hU.2.1⟩)
    (IsAmpleGroupoid.isTopologicalBasis_compactOpenBisections (C := C))

/-- Every Hausdorff ample groupoid has a zero-dimensional unit (object) space. -/
theorem zeroDimensionalSpace_objects : ZeroDimensionalSpace C := by
  have : T2Space C := t2Space_objects
  refine (zeroDimensionalSpace_iff_isTopologicalBasis_isClopen).mpr ?_
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun _ hU ↦ hU.isOpen) fun x V hxV hV ↦ ?_
  have hpre : IsOpen (Quiver.Total.left ⁻¹' V ∩ unitSpace C) :=
    (hV.preimage TauCeti.IsTopologicalGroupoid.continuous_source).inter isOpen_unitSpace
  obtain ⟨U, hU, hxU, hUV⟩ :=
    (IsAmpleGroupoid.isTopologicalBasis_compactOpenBisections (C := C)).mem_nhds_iff.mp
      (hpre.mem_nhds ⟨hxV, unitArrow_mem_unitSpace x⟩)
  refine ⟨Quiver.Total.left '' U,
    ⟨(hU.1.image TauCeti.IsTopologicalGroupoid.continuous_source).isClosed,
      isOpenMap_source U hU.2.1⟩,
    ⟨unitArrow x, hxU, rfl⟩, fun _ ⟨_, hγU, h⟩ ↦ h ▸ (hUV hγU).1⟩

end AmpleProperties

/-! ### Open Bisections and Compact Open Bisections as Inverse Semigroups -/

section Bisections

variable (C : Type u) [Category.{v} C] [TopologicalSpace (Quiver.Total C)]

/-- An **open bisection** of a topological groupoid `C` is an open subset `U ⊆ Quiver.Total C` on
which both the source map `Quiver.Total.left` and the target map `Quiver.Total.right` are
injective. -/
structure Bisection where
  /-- The underlying set of arrows. -/
  carrier : Set (Quiver.Total C)
  /-- Openness of the bisection. -/
  isOpen' : IsOpen carrier
  /-- Injectivity of the source map on the bisection. -/
  injOn_source' : Set.InjOn Quiver.Total.left carrier
  /-- Injectivity of the target map on the bisection. -/
  injOn_target' : Set.InjOn Quiver.Total.right carrier

namespace Bisection

variable {C}

instance instSetLike : SetLike (Bisection C) (Quiver.Total C) where
  coe := Bisection.carrier
  coe_injective U V h := by cases U; cases V; congr

@[simp, grind =] theorem coe_mk (s : Set (Quiver.Total C)) (ho hl hr) :
    ((⟨s, ho, hl, hr⟩ : Bisection C) : Set (Quiver.Total C)) = s := rfl

@[ext] theorem ext {U V : Bisection C} (h : ∀ γ, γ ∈ U ↔ γ ∈ V) : U = V := SetLike.ext h

theorem isOpen (U : Bisection C) : IsOpen (U : Set (Quiver.Total C)) := U.isOpen'

theorem injOn_source (U : Bisection C) : Set.InjOn Quiver.Total.left (U : Set (Quiver.Total C)) :=
  U.injOn_source'

theorem injOn_target (U : Bisection C) : Set.InjOn Quiver.Total.right (U : Set (Quiver.Total C)) :=
  U.injOn_target'

/-- Partial order on open bisections given by set inclusion. -/
instance instPartialOrder : PartialOrder (Bisection C) :=
  PartialOrder.lift (fun U : Bisection C ↦ (U : Set (Quiver.Total C))) SetLike.coe_injective

theorem le_iff {U V : Bisection C} : U ≤ V ↔ (U : Set (Quiver.Total C)) ⊆ V := Iff.rfl

/-- The empty open bisection. -/
instance instBot : Bot (Bisection C) where
  bot := ⟨∅, isOpen_empty, Set.injOn_empty _, Set.injOn_empty _⟩

@[simp, grind =] theorem coe_bot : ((⊥ : Bisection C) : Set (Quiver.Total C)) = ∅ := rfl

@[simp] theorem notMem_bot (γ : Quiver.Total C) : γ ∉ (⊥ : Bisection C) := Set.notMem_empty γ

/-- The binary intersection of two open bisections is an open bisection. -/
def inter (U V : Bisection C) : Bisection C where
  carrier := (U : Set (Quiver.Total C)) ∩ V
  isOpen' := U.isOpen.inter V.isOpen
  injOn_source' := U.injOn_source.mono Set.inter_subset_left
  injOn_target' := U.injOn_target.mono Set.inter_subset_left

@[simp, grind =] theorem coe_inter (U V : Bisection C) :
    ((U.inter V : Bisection C) : Set (Quiver.Total C)) = (U : Set (Quiver.Total C)) ∩ V := by rfl

@[simp, grind =] theorem mem_inter_iff (U V : Bisection C) (γ : Quiver.Total C) :
    γ ∈ U.inter V ↔ γ ∈ U ∧ γ ∈ V := by rfl

variable [IsGroupoid C] [TopologicalSpace C] [IsEtaleGroupoid C]

variable (C) in
/-- The unit space `G^{(0)}` as an open bisection of an étale groupoid. -/
def unitBisection : Bisection C where
  carrier := unitSpace C
  isOpen' := isOpen_unitSpace
  injOn_source' := by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h; exact congrArg unitArrow h
  injOn_target' := by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h; exact congrArg unitArrow h

@[simp, grind =] theorem coe_unitBisection :
    ((unitBisection C : Bisection C) : Set (Quiver.Total C)) = unitSpace C := by rfl

@[simp, grind =] theorem mem_unitBisection_iff (γ : Quiver.Total C) :
    γ ∈ unitBisection C ↔ γ ∈ unitSpace C := by rfl

/-- Product `U * V = {α β | α ∈ U, β ∈ V, s(α) = r(β)}` of two open bisections in an étale
groupoid. -/
def mul (U V : Bisection C) : Bisection C where
  carrier := {γ : Quiver.Total C |
    ∃ α ∈ U, ∃ β ∈ V, ∃ h : α.left = β.right, mulArrow α β h = γ}
  isOpen' := by
    rw [isOpen_iff_mem_nhds]
    rintro γ ⟨α, hαU, β, hβV, h, rfl⟩
    rw [mulArrow_eq_comp]
    have hev := TauCeti.eventually_exists_comp_eq (C := C)
      (isOpenMap_source (C := C)) h.symm (V.isOpen.mem_nhds hβV) (U.isOpen.mem_nhds hαU)
    filter_upwards [hev] with c ⟨β', hβ'V, α', hα'U, h', hc⟩
    exact ⟨α', hα'U, β', hβ'V, h'.symm, (mulArrow_eq_comp α' β' h'.symm).trans hc⟩
  injOn_source' := by
    rintro _ ⟨α₁, hα₁, β₁, hβ₁, h₁, rfl⟩ _ ⟨α₂, hα₂, β₂, hβ₂, h₂, rfl⟩ hsrc
    have hβ : β₁ = β₂ := V.injOn_source hβ₁ hβ₂ hsrc
    have hα : α₁ = α₂ :=
      U.injOn_source hα₁ hα₂ (h₁.trans (congrArg Quiver.Total.right hβ) |>.trans h₂.symm)
    exact mulArrow_congr hα hβ h₁ h₂
  injOn_target' := by
    rintro _ ⟨α₁, hα₁, β₁, hβ₁, h₁, rfl⟩ _ ⟨α₂, hα₂, β₂, hβ₂, h₂, rfl⟩ htgt
    have hα : α₁ = α₂ := U.injOn_target hα₁ hα₂ htgt
    have hβ : β₁ = β₂ :=
      V.injOn_target hβ₁ hβ₂ (h₁.symm.trans (congrArg Quiver.Total.left hα) |>.trans h₂)
    exact mulArrow_congr hα hβ h₁ h₂

/-- Inverse `U⁻¹ = {γ⁻¹ | γ ∈ U}` of an open bisection. -/
noncomputable def star (U : Bisection C) : Bisection C where
  carrier := invArrow '' (U : Set (Quiver.Total C))
  isOpen' := by
    have h : invArrow '' (U : Set (Quiver.Total C)) =
        TauCeti.IsTopologicalGroupoid.inverseHomeomorph C '' (U : Set (Quiver.Total C)) := by
      ext γ; simp [invArrow_eq_inverseHomeomorph]
    rw [h]
    exact (TauCeti.IsTopologicalGroupoid.inverseHomeomorph C).isOpenMap _ U.isOpen
  injOn_source' := by
    rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ h; exact congrArg invArrow (U.injOn_target hα hβ h)
  injOn_target' := by
    rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ h; exact congrArg invArrow (U.injOn_source hα hβ h)

instance instMul : Mul (Bisection C) := ⟨Bisection.mul⟩

noncomputable instance instStar : Star (Bisection C) := ⟨Bisection.star⟩

instance instOne : One (Bisection C) := ⟨unitBisection C⟩

@[simp, grind =]
theorem mem_mul_iff (U V : Bisection C) (γ : Quiver.Total C) :
    γ ∈ U * V ↔ ∃ α ∈ U, ∃ β ∈ V, ∃ h : α.left = β.right, mulArrow α β h = γ := by rfl

@[simp, grind =]
theorem mem_star_iff (U : Bisection C) (γ : Quiver.Total C) :
    γ ∈ Star.star U ↔ invArrow γ ∈ U := by
  change γ ∈ invArrow '' (U : Set (Quiver.Total C)) ↔ invArrow γ ∈ U
  exact ⟨fun ⟨_, hα, h⟩ ↦ by rw [← h, invArrow_invArrow]; exact hα,
    fun h ↦ ⟨invArrow γ, h, invArrow_invArrow γ⟩⟩

@[simp, grind =]
theorem mem_one_iff (γ : Quiver.Total C) : γ ∈ (1 : Bisection C) ↔ γ ∈ unitSpace C := by rfl

theorem mul_assoc (U V W : Bisection C) : (U * V) * W = U * (V * W) := by
  ext γ; simp only [mem_mul_iff]
  constructor
  · rintro ⟨_, ⟨α, hα, β, hβ, hαβ, rfl⟩, η, hη, hβη, rfl⟩
    exact ⟨α, hα, mulArrow β η hβη, ⟨β, hβ, η, hη, hβη, rfl⟩, hαβ,
      (mulArrow_assoc α β η hαβ hβη).symm⟩
  · rintro ⟨α, hα, _, ⟨β, hβ, η, hη, hβη, rfl⟩, hαβ, rfl⟩
    exact ⟨mulArrow α β hαβ, ⟨α, hα, β, hβ, hαβ, rfl⟩, η, hη, hβη,
      mulArrow_assoc α β η hαβ hβη⟩

theorem one_mul (U : Bisection C) : 1 * U = U := by
  ext γ; simp only [mem_mul_iff, mem_one_iff, mem_unitSpace_iff]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, β, hβ, h, rfl⟩
    have hx : x = β.right := h; subst hx; simpa [unitArrow_mulArrow] using hβ
  · intro hγ; exact ⟨unitArrow γ.right, ⟨γ.right, rfl⟩, γ, hγ, rfl, unitArrow_mulArrow γ rfl⟩

theorem mul_one (U : Bisection C) : U * 1 = U := by
  ext γ; simp only [mem_mul_iff, mem_one_iff, mem_unitSpace_iff]
  constructor
  · rintro ⟨α, hα, _, ⟨x, rfl⟩, h, rfl⟩
    have hx : α.left = x := h; subst hx; simpa [mulArrow_unitArrow] using hα
  · intro hγ; exact ⟨γ, hγ, unitArrow γ.left, ⟨γ.left, rfl⟩, rfl, mulArrow_unitArrow γ rfl⟩

instance instMonoid : Monoid (Bisection C) where
  mul_assoc := Bisection.mul_assoc
  one_mul := Bisection.one_mul
  mul_one := Bisection.mul_one

noncomputable instance instStarMul : StarMul (Bisection C) where
  star_involutive U := by ext γ; simp
  star_mul U V := by
    ext γ; simp only [mem_star_iff, mem_mul_iff]
    constructor
    · rintro ⟨α, hα, β, hβ, h, heq⟩
      exact ⟨invArrow β, by simpa using hβ, invArrow α, by simpa using hα, h.symm, by
        rw [← invArrow_mulArrow α β h, heq, invArrow_invArrow]⟩
    · rintro ⟨β', hβ', α', hα', h, rfl⟩
      exact ⟨invArrow α', hα', invArrow β', hβ', h.symm, (invArrow_mulArrow β' α' h).symm⟩

/-- An open bisection is idempotent (`E * E = E`) if and only if it is contained in `G^{(0)}`. -/
theorem mul_self_eq_iff_subset_unitSpace {E : Bisection C} :
    E * E = E ↔ (E : Set (Quiver.Total C)) ⊆ unitSpace C := by
  constructor
  · intro hE γ hγ
    obtain ⟨α, hα, β, hβ, h, rfl⟩ := (hE.symm ▸ hγ : γ ∈ E * E)
    have hβ_eq : β = mulArrow α β h := E.injOn_source hβ hγ rfl
    have hα_eq : α = mulArrow α β h := E.injOn_target hα hγ rfl
    have hα_unit : α = unitArrow β.right :=
      mulArrow_cancel_right h (show (unitArrow β.right).left = β.right from rfl)
        (by rw [← hβ_eq, unitArrow_mulArrow])
    rw [← hα_eq, hα_unit]
    exact unitArrow_mem_unitSpace _
  · intro hsub
    ext γ; simp only [mem_mul_iff]
    constructor
    · rintro ⟨α, hα, β, hβ, h, rfl⟩
      obtain ⟨x, rfl⟩ := hsub hα
      have hx : x = β.right := h; subst hx; simpa [unitArrow_mulArrow] using hβ
    · intro hγ
      obtain ⟨x, rfl⟩ := hsub hγ
      exact ⟨unitArrow x, hγ, unitArrow x, hγ, rfl, unitArrow_mulArrow (unitArrow x) rfl⟩

/-- The product of two open bisections contained in the unit space is their intersection. -/
theorem mul_eq_inter_of_subset_unitSpace {E F : Bisection C}
    (hE : (E : Set (Quiver.Total C)) ⊆ unitSpace C)
    (hF : (F : Set (Quiver.Total C)) ⊆ unitSpace C) :
    E * F = E.inter F := by
  ext γ; simp only [mem_mul_iff, mem_inter_iff]
  constructor
  · rintro ⟨α, hα, β, hβ, h, rfl⟩
    obtain ⟨x, rfl⟩ := hE hα; obtain ⟨y, rfl⟩ := hF hβ
    have hxy : x = y := h; subst hxy
    have heq : mulArrow (unitArrow x) (unitArrow x) rfl = unitArrow x :=
      unitArrow_mulArrow (unitArrow x) rfl
    rw [heq]; exact ⟨hα, hβ⟩
  · rintro ⟨hγE, hγF⟩
    obtain ⟨x, rfl⟩ := hE hγE
    exact ⟨unitArrow x, hγE, unitArrow x, hγF, rfl, unitArrow_mulArrow (unitArrow x) rfl⟩

/-- Open bisections of an étale groupoid form an `InverseSemigroup`. -/
noncomputable instance instInverseSemigroup : InverseSemigroup (Bisection C) where
  mul_star_mul_self U := by
    ext γ; simp only [mem_mul_iff, mem_star_iff]
    constructor
    · rintro ⟨_, ⟨α, hα, β, hβ, h1, rfl⟩, δ, hδ, h2, rfl⟩
      have hα_eq : α = invArrow β := U.injOn_source hα hβ h1
      have hδ_eq : δ = invArrow β := (U.injOn_target hβ hδ h2).symm
      subst hα_eq hδ_eq
      have hmul : mulArrow (mulArrow (invArrow β) β rfl) (invArrow β) rfl = invArrow β := by
        calc mulArrow (mulArrow (invArrow β) β rfl) (invArrow β) rfl
            = mulArrow (invArrow β) (mulArrow β (invArrow β) rfl) rfl :=
              mulArrow_assoc (invArrow β) β (invArrow β) rfl rfl
          _ = mulArrow (invArrow β) (unitArrow β.right) rfl :=
              mulArrow_congr rfl (mulArrow_invArrow_self β rfl) rfl rfl
          _ = invArrow β := mulArrow_unitArrow (invArrow β) rfl
      rwa [hmul]
    · intro hγ
      have hmul : mulArrow (mulArrow γ (invArrow γ) rfl) γ rfl = γ := by
        calc mulArrow (mulArrow γ (invArrow γ) rfl) γ rfl
            = mulArrow γ (mulArrow (invArrow γ) γ rfl) rfl :=
              mulArrow_assoc γ (invArrow γ) γ rfl rfl
          _ = mulArrow γ (unitArrow γ.left) rfl :=
              mulArrow_congr rfl (invArrow_mulArrow_self γ rfl) rfl rfl
          _ = γ := mulArrow_unitArrow γ rfl
      exact ⟨mulArrow γ (invArrow γ) rfl, ⟨γ, hγ, invArrow γ, by simpa using hγ, rfl, rfl⟩,
        γ, hγ, rfl, hmul⟩
  comm_of_idempotent {E F} hE hF := by
    have hE' := mul_self_eq_iff_subset_unitSpace.mp hE
    have hF' := mul_self_eq_iff_subset_unitSpace.mp hF
    rw [mul_eq_inter_of_subset_unitSpace hE' hF', mul_eq_inter_of_subset_unitSpace hF' hE']
    ext γ; simp [and_comm]

end Bisection

/-- The set of compact open bisections inside `Bisection C`. -/
@[expose] def compactOpenBisections : Set (Bisection C) :=
  {U : Bisection C | IsCompact (U : Set (Quiver.Total C))}

/-- Definitional unfolding of `AmpleGroupoid.compactOpenBisections`. -/
theorem compactOpenBisections_def :
    compactOpenBisections C = {U : Bisection C | IsCompact (U : Set (Quiver.Total C))} := rfl

@[simp, grind =]
theorem mem_compactOpenBisections_iff {U : Bisection C} :
    U ∈ compactOpenBisections C ↔ IsCompact (U : Set (Quiver.Total C)) := Iff.rfl

/-- A **compact open bisection** of a topological groupoid `C`. -/
structure CompactOpenBisection extends Bisection C where
  /-- Compactness of the bisection. -/
  isCompact' : IsCompact carrier

namespace CompactOpenBisection

variable {C}

instance instSetLike : SetLike (CompactOpenBisection C) (Quiver.Total C) where
  coe U := U.carrier
  coe_injective U V h := by cases U; cases V; congr; exact SetLike.coe_injective h

@[ext] theorem ext {U V : CompactOpenBisection C} (h : ∀ γ, γ ∈ U ↔ γ ∈ V) : U = V :=
  SetLike.ext h

theorem isCompact (U : CompactOpenBisection C) : IsCompact (U : Set (Quiver.Total C)) :=
  U.isCompact'

theorem isOpen (U : CompactOpenBisection C) : IsOpen (U : Set (Quiver.Total C)) := U.isOpen'

theorem isClosed [T2Space (Quiver.Total C)] (U : CompactOpenBisection C) :
    IsClosed (U : Set (Quiver.Total C)) := U.isCompact.isClosed

theorem isClopen [T2Space (Quiver.Total C)] (U : CompactOpenBisection C) :
    IsClopen (U : Set (Quiver.Total C)) := ⟨U.isClosed, U.isOpen⟩

theorem injOn_source (U : CompactOpenBisection C) :
    Set.InjOn Quiver.Total.left (U : Set (Quiver.Total C)) := U.injOn_source'

theorem injOn_target (U : CompactOpenBisection C) :
    Set.InjOn Quiver.Total.right (U : Set (Quiver.Total C)) := U.injOn_target'

theorem toBisection_mem_compactOpenBisections (U : CompactOpenBisection C) :
    U.toBisection ∈ compactOpenBisections C := U.isCompact'

instance instBot : Bot (CompactOpenBisection C) where
  bot := ⟨⊥, isCompact_empty⟩

@[simp, grind =] theorem coe_bot : ((⊥ : CompactOpenBisection C) : Set (Quiver.Total C)) = ∅ := rfl

@[simp] theorem notMem_bot (γ : Quiver.Total C) : γ ∉ (⊥ : CompactOpenBisection C) :=
  Set.notMem_empty γ

/-- Constructor from a set satisfying the compact open bisection predicate. -/
def mkOfMem {s : Set (Quiver.Total C)} (hs : s ∈ compactOpenBisectionSets C) :
    CompactOpenBisection C :=
  ⟨⟨s, hs.2.1, hs.2.2.1, hs.2.2.2⟩, hs.1⟩

@[simp, grind =] theorem coe_mkOfMem {s : Set (Quiver.Total C)}
    (hs : s ∈ compactOpenBisectionSets C) :
    ((mkOfMem hs : CompactOpenBisection C) : Set (Quiver.Total C)) = s := by rfl

/-- In a Hausdorff groupoid, the intersection of two compact open bisections is a compact open
bisection. -/
def inter [T2Space (Quiver.Total C)] (U V : CompactOpenBisection C) : CompactOpenBisection C :=
  ⟨U.toBisection.inter V.toBisection, U.isCompact.inter_right V.isClosed⟩

@[simp, grind =] theorem coe_inter [T2Space (Quiver.Total C)] (U V : CompactOpenBisection C) :
    ((U.inter V : CompactOpenBisection C) : Set (Quiver.Total C)) =
      (U : Set (Quiver.Total C)) ∩ V := by rfl

@[simp, grind =] theorem mem_inter_iff [T2Space (Quiver.Total C)] (U V : CompactOpenBisection C)
    (γ : Quiver.Total C) : γ ∈ U.inter V ↔ γ ∈ U ∧ γ ∈ V := by rfl

/-- In a Hausdorff groupoid, the set difference `U \ V` of two compact open bisections is a
compact open bisection. -/
def sdiff [T2Space (Quiver.Total C)] (U V : CompactOpenBisection C) : CompactOpenBisection C :=
  ⟨⟨(U : Set (Quiver.Total C)) \ V, U.isOpen.sdiff V.isClosed,
      U.injOn_source.mono Set.sdiff_subset, U.injOn_target.mono Set.sdiff_subset⟩,
    U.isCompact.diff V.isOpen⟩

@[simp, grind =] theorem coe_sdiff [T2Space (Quiver.Total C)] (U V : CompactOpenBisection C) :
    ((U.sdiff V : CompactOpenBisection C) : Set (Quiver.Total C)) =
      (U : Set (Quiver.Total C)) \ V := by rfl

@[simp, grind =] theorem mem_sdiff_iff [T2Space (Quiver.Total C)] (U V : CompactOpenBisection C)
    (γ : Quiver.Total C) : γ ∈ U.sdiff V ↔ γ ∈ U ∧ γ ∉ V := by rfl

variable [IsGroupoid C] [TopologicalSpace C] [IsEtaleGroupoid C]

/-- Any compact open subset `K ⊆ C` of the unit space lifts to a compact open bisection inside
`unitSpace C`. -/
def ofUnitCompactOpen {K : Set C} (hKc : IsCompact K) (hKo : IsOpen K) :
    CompactOpenBisection C :=
  ⟨⟨unitArrow '' K, (isOpenEmbedding_unitArrow (C := C)).isOpenMap K hKo,
      by rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ h; exact congrArg unitArrow h,
      by rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ h; exact congrArg unitArrow h⟩,
    hKc.image TauCeti.IsTopologicalGroupoid.continuous_unit⟩

@[simp, grind =]
theorem coe_ofUnitCompactOpen {K : Set C} (hKc : IsCompact K) (hKo : IsOpen K) :
    ((ofUnitCompactOpen hKc hKo : CompactOpenBisection C) : Set (Quiver.Total C)) =
      unitArrow '' K := by rfl

@[simp, grind =]
theorem mem_ofUnitCompactOpen_iff {K : Set C} (hKc : IsCompact K) (hKo : IsOpen K)
    (γ : Quiver.Total C) :
    γ ∈ ofUnitCompactOpen hKc hKo ↔ ∃ x ∈ K, unitArrow x = γ := by rfl

/-- The inverse of a compact open bisection is a compact open bisection. -/
theorem star_mem_compactOpenBisections {U : Bisection C} (hU : U ∈ compactOpenBisections C) :
    Star.star U ∈ compactOpenBisections C :=
  hU.image continuous_invArrow

/-- In a Hausdorff étale groupoid, the product of two compact open bisections is a compact open
bisection. -/
theorem mul_mem_compactOpenBisections [T2Space (Quiver.Total C)]
    {U V : Bisection C} (hU : U ∈ compactOpenBisections C) (hV : V ∈ compactOpenBisections C) :
    U * V ∈ compactOpenBisections C := by
  have : T2Space C := t2Space_objects
  let P : Set (Quiver.Total C × Quiver.Total C) :=
    ((U : Set (Quiver.Total C)) ×ˢ (V : Set (Quiver.Total C))) ∩
      {p | p.1.left = p.2.right}
  have hPclosed : IsClosed {p : Quiver.Total C × Quiver.Total C | p.1.left = p.2.right} :=
    isClosed_eq
      (TauCeti.IsTopologicalGroupoid.continuous_source.comp continuous_fst)
      (TauCeti.IsTopologicalGroupoid.continuous_target.comp continuous_snd)
  have hPcomp : IsCompact P := (hU.prod hV).inter_right hPclosed
  let subP : Set {p : Quiver.Total C × Quiver.Total C // p.1.left = p.2.right} :=
    Subtype.val ⁻¹' P
  have hsubP : IsCompact subP := by
    have himg : (Subtype.val : {p : Quiver.Total C × Quiver.Total C // p.1.left = p.2.right} →
        Quiver.Total C × Quiver.Total C) '' subP = P := by
      ext p
      simp only [subP, Set.mem_image, Set.mem_preimage, Subtype.exists]
      exact ⟨fun ⟨_, _, hqP, hqp⟩ ↦ hqp ▸ hqP, fun hpP ↦ ⟨p, hpP.2, hpP, rfl⟩⟩
    exact (Topology.IsInducing.subtypeVal
      (t := {p : Quiver.Total C × Quiver.Total C | p.1.left = p.2.right})).isCompact_iff.mpr
        (himg.symm ▸ hPcomp)
  have himg_eq : (fun p : {p : Quiver.Total C × Quiver.Total C // p.1.left = p.2.right} ↦
      mulArrow p.1.1 p.1.2 p.2) '' subP = ((U * V : Bisection C) : Set (Quiver.Total C)) := by
    ext γ
    simp only [Set.mem_image, subP, Set.mem_preimage, P, Set.mem_inter_iff, Set.mem_prod,
      Set.mem_ofPred_eq, Subtype.exists, SetLike.mem_coe, Bisection.mem_mul_iff]
    exact ⟨fun ⟨⟨α, β⟩, h, ⟨⟨hα, hβ⟩, _⟩, heq⟩ ↦ ⟨α, hα, β, hβ, h, heq⟩,
      fun ⟨α, hα, β, hβ, h, heq⟩ ↦ ⟨(α, β), h, ⟨⟨hα, hβ⟩, h⟩, heq⟩⟩
  rw [mem_compactOpenBisections_iff, ← himg_eq]
  exact hsubP.image continuous_mulArrow

instance instMul [T2Space (Quiver.Total C)] : Mul (CompactOpenBisection C) where
  mul U V := ⟨U.toBisection * V.toBisection, mul_mem_compactOpenBisections U.isCompact V.isCompact⟩

noncomputable instance instStar : Star (CompactOpenBisection C) where
  star U := ⟨Star.star U.toBisection, star_mem_compactOpenBisections U.isCompact⟩

@[simp, grind =]
theorem toBisection_mul [T2Space (Quiver.Total C)] (U V : CompactOpenBisection C) :
    (U * V).toBisection = U.toBisection * V.toBisection := rfl

@[simp, grind =]
theorem toBisection_star (U : CompactOpenBisection C) :
    (Star.star U).toBisection = Star.star U.toBisection := rfl

@[simp, grind =]
theorem mem_mul_iff [T2Space (Quiver.Total C)] (U V : CompactOpenBisection C) (γ : Quiver.Total C) :
    γ ∈ U * V ↔ ∃ α ∈ U, ∃ β ∈ V, ∃ h : α.left = β.right, mulArrow α β h = γ := by rfl

@[simp, grind =]
theorem mem_star_iff (U : CompactOpenBisection C) (γ : Quiver.Total C) :
    γ ∈ Star.star U ↔ invArrow γ ∈ U := Bisection.mem_star_iff U.toBisection γ

/-- Compact open bisections of a Hausdorff étale groupoid form an `InverseSemigroup`. -/
noncomputable instance instInverseSemigroup [T2Space (Quiver.Total C)] :
    InverseSemigroup (CompactOpenBisection C) where
  mul_assoc U V W := by
    ext γ
    exact SetLike.ext_iff.mp (Bisection.mul_assoc U.toBisection V.toBisection W.toBisection) γ
  star_involutive U := by ext γ; simp
  star_mul U V := by ext γ; exact SetLike.ext_iff.mp (star_mul U.toBisection V.toBisection) γ
  mul_star_mul_self U := by
    ext γ; exact SetLike.ext_iff.mp (InverseSemigroup.mul_star_mul_self U.toBisection) γ
  comm_of_idempotent {E F} hE hF := by
    have h := InverseSemigroup.comm_of_idempotent
      (congrArg CompactOpenBisection.toBisection hE)
      (congrArg CompactOpenBisection.toBisection hF)
    ext γ; exact SetLike.ext_iff.mp h γ

end CompactOpenBisection

end Bisections

/-! ### Isotropy Bundle, Effectiveness, and Minimality -/

section IsotropyEffectiveMinimal

variable (C : Type u) [Category.{v} C]

/-- The **isotropy bundle** `Iso(G) = {γ ∈ G | s(γ) = r(γ)}` of a groupoid `C`. -/
@[expose] def isotropyBundle : Set (Quiver.Total C) := {γ : Quiver.Total C | γ.left = γ.right}

/-- Definitional unfolding of `AmpleGroupoid.isotropyBundle`. -/
theorem isotropyBundle_def : isotropyBundle C = {γ : Quiver.Total C | γ.left = γ.right} := rfl

@[simp, grind =]
theorem mem_isotropyBundle_iff {γ : Quiver.Total C} :
    γ ∈ isotropyBundle C ↔ γ.left = γ.right := Iff.rfl

/-- The unit space is always contained in the isotropy bundle. -/
theorem unitSpace_subset_isotropyBundle : unitSpace C ⊆ isotropyBundle C := by
  rintro _ ⟨x, rfl⟩; rfl

/-- An étale (or topological) groupoid is **effective** if the interior of its isotropy bundle
equals the unit space `G^{(0)}`. -/
def IsEffectiveGroupoid [TopologicalSpace (Quiver.Total C)] : Prop :=
  interior (isotropyBundle C) = unitSpace C

/-- Definitional unfolding of `AmpleGroupoid.IsEffectiveGroupoid`. -/
theorem isEffectiveGroupoid_def [TopologicalSpace (Quiver.Total C)] :
    IsEffectiveGroupoid C ↔ interior (isotropyBundle C) = unitSpace C := Iff.rfl

/-- Effectiveness coincides with `TauCeti.ineffectiveArrows C = unitSpace C`. -/
theorem isEffectiveGroupoid_iff_ineffectiveArrows_eq_unitSpace
    [TopologicalSpace (Quiver.Total C)] :
    IsEffectiveGroupoid C ↔ TauCeti.ineffectiveArrows C = unitSpace C := by
  have h : interior (isotropyBundle C) = TauCeti.ineffectiveArrows C := by
    ext γ
    rw [mem_interior_iff_mem_nhds, TauCeti.mem_ineffectiveArrows_iff]
    rfl
  rw [isEffectiveGroupoid_def, h]

/-- The orbit `[x] = {y ∈ C | Nonempty (x ⟶ y)}` of an object `x ∈ C`. -/
@[expose] def orbit (x : C) : Set C := {y : C | Nonempty (x ⟶ y)}

/-- Definitional unfolding of `AmpleGroupoid.orbit`. -/
theorem orbit_def (x : C) : orbit C x = {y : C | Nonempty (x ⟶ y)} := rfl

@[simp, grind =]
theorem mem_orbit_iff {x y : C} : y ∈ orbit C x ↔ Nonempty (x ⟶ y) := Iff.rfl

theorem self_mem_orbit (x : C) : x ∈ orbit C x := ⟨𝟙 x⟩

/-- Alternative description of the orbit as `r(G_x)`. -/
theorem orbit_eq_image_sourceFiber (x : C) :
    orbit C x = Quiver.Total.right '' (Quiver.Total.left ⁻¹' ({x} : Set C)) := by
  ext y
  simp only [mem_orbit_iff, Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨fun ⟨f⟩ ↦ ⟨⟨x, y, f⟩, rfl, rfl⟩, fun ⟨⟨_, _, f⟩, h1, h2⟩ ↦ h1 ▸ h2 ▸ ⟨f⟩⟩

/-- A subset `S ⊆ C` is **invariant** if whenever `x ∈ S` and `x ⟶ y` exists, then `y ∈ S`. -/
def IsInvariantSet (S : Set C) : Prop :=
  ∀ ⦃x y : C⦄, x ∈ S → Nonempty (x ⟶ y) → y ∈ S

/-- Definitional unfolding of `AmpleGroupoid.IsInvariantSet`. -/
theorem isInvariantSet_def {S : Set C} :
    IsInvariantSet C S ↔ ∀ ⦃x y : C⦄, x ∈ S → Nonempty (x ⟶ y) → y ∈ S := Iff.rfl

theorem isInvariantSet_empty : IsInvariantSet C ∅ := fun _ _ hx _ ↦ False.elim hx

theorem isInvariantSet_univ : IsInvariantSet C Set.univ := fun _ _ _ _ ↦ trivial

theorem isInvariantSet_orbit (x : C) : IsInvariantSet C (orbit C x) :=
  fun _ _ ⟨f⟩ ⟨g⟩ ↦ ⟨f ≫ g⟩

theorem isInvariantSet_compl [IsGroupoid C] {S : Set C} (hS : IsInvariantSet C S) :
    IsInvariantSet C Sᶜ := fun _ _ hx ⟨f⟩ hy ↦ hx (hS hy ⟨inv f⟩)

/-- A topological groupoid is **minimal** if every orbit `orbit C x` is dense in `C`. -/
def IsMinimalGroupoid [TopologicalSpace C] : Prop := ∀ x : C, Dense (orbit C x)

/-- Definitional unfolding of `AmpleGroupoid.IsMinimalGroupoid`. -/
theorem isMinimalGroupoid_def [TopologicalSpace C] :
    IsMinimalGroupoid C ↔ ∀ x : C, Dense (orbit C x) := Iff.rfl

/-- In any étale groupoid, the closure of an invariant set is invariant. -/
theorem isInvariantSet_closure [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] {S : Set C}
    (hS : IsInvariantSet C S) : IsInvariantSet C (closure S) := by
  rintro x y hx ⟨f⟩
  rw [mem_closure_iff]
  intro U hUo hyU
  have hV : IsOpen (Quiver.Total.left '' (Quiver.Total.right ⁻¹' U)) :=
    isOpenMap_source _ (hUo.preimage TauCeti.IsTopologicalGroupoid.continuous_target)
  obtain ⟨_, ⟨δ, hδU, rfl⟩, hx'S⟩ :=
    mem_closure_iff.mp hx _ hV ⟨⟨x, y, f⟩, hyU, rfl⟩
  exact ⟨δ.right, hδU, hS hx'S ⟨δ.hom⟩⟩

/-- **Minimality characterization**: an étale groupoid is minimal if and only if every closed
invariant subset of `C` is either empty or all of `C`. -/
theorem isMinimalGroupoid_iff_forall_isClosed_invariant [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] :
    IsMinimalGroupoid C ↔
      ∀ S : Set C, IsClosed S → IsInvariantSet C S → S = ∅ ∨ S = Set.univ := by
  constructor
  · intro hmin S hSc hSinv
    by_cases hne : S.Nonempty
    · right
      obtain ⟨x, hxS⟩ := hne
      exact Set.eq_univ_of_univ_subset
        ((hmin x).closure_eq ▸ closure_minimal (fun _ hy ↦ hSinv hxS hy) hSc)
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)
  · intro h x
    rcases h (closure (orbit C x)) isClosed_closure
        (isInvariantSet_closure C (isInvariantSet_orbit C x)) with hemp | huniv
    · have hne : (closure (orbit C x)).Nonempty := ⟨x, subset_closure (self_mem_orbit C x)⟩
      rw [hemp] at hne
      exact False.elim (hne.ne_empty rfl)
    · exact dense_iff_closure_eq.mpr huniv

end IsotropyEffectiveMinimal

/-! ### Canonical Examples and Non-Vacuity Witnesses -/

section CanonicalExamples

section DiscreteGroup

variable (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G]

omit [Group G] in
private lemma discreteTopology_total_singleObj :
    DiscreteTopology (Quiver.Total (SingleObj G)) :=
  DiscreteTopology.of_continuous_injective
    (TauCeti.OneObjectGroupoid.arrowHomeomorph G).continuous
    (TauCeti.OneObjectGroupoid.arrowHomeomorph G).injective

/-- Every discrete group, viewed as the one-object groupoid `SingleObj G`, is an étale groupoid. -/
instance instIsEtaleGroupoidSingleObj : IsEtaleGroupoid (SingleObj G) where
  isLocalHomeomorph_source := by
    have : DiscreteTopology (Quiver.Total (SingleObj G)) := discreteTopology_total_singleObj G
    refine IsLocalHomeomorph.mk _ fun γ ↦ ⟨{
      toFun := Quiver.Total.left
      invFun := fun _ ↦ γ
      source := {γ}
      target := Set.univ
      map_source' := fun _ _ ↦ trivial
      map_target' := fun _ _ ↦ rfl
      left_inv' := fun _ ha ↦ (Set.mem_singleton_iff.mp ha).symm
      right_inv' := fun x _ ↦ Subsingleton.elim _ x
      open_source := isOpen_discrete _
      open_target := isOpen_univ
      continuousOn_toFun := TauCeti.IsTopologicalGroupoid.continuous_source.continuousOn
      continuousOn_invFun := continuous_const.continuousOn }, rfl, fun _ _ ↦ rfl⟩

/-- Every discrete group `SingleObj G` is an ample groupoid (with singleton compact open
bisections). -/
instance instIsAmpleGroupoidSingleObj : IsAmpleGroupoid (SingleObj G) where
  isTopologicalBasis_compactOpenBisections := by
    have : DiscreteTopology (Quiver.Total (SingleObj G)) := discreteTopology_total_singleObj G
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (fun _ hU ↦ hU.2.1) fun γ V hγV _ ↦
        ⟨{γ}, ⟨isCompact_singleton, isOpen_discrete _, Set.injOn_singleton _ _,
          Set.injOn_singleton _ _⟩, rfl, Set.singleton_subset_iff.mpr hγV⟩

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- Every discrete group `SingleObj G` is minimal (its unit space is a singleton). -/
theorem isMinimalGroupoid_singleObj : IsMinimalGroupoid (SingleObj G) := by
  intro x
  have h : orbit (SingleObj G) x = Set.univ := by
    ext y; simp only [mem_orbit_iff, Set.mem_univ, iff_true]
    rw [Subsingleton.elim x y]; exact ⟨𝟙 y⟩
  rw [h]; exact dense_univ

/-- A discrete group `SingleObj G` is effective if and only if `G` is trivial (`Subsingleton G`). -/
theorem isEffectiveGroupoid_singleObj_iff :
    IsEffectiveGroupoid (SingleObj G) ↔ Subsingleton G := by
  have : DiscreteTopology (Quiver.Total (SingleObj G)) := discreteTopology_total_singleObj G
  have hiso : isotropyBundle (SingleObj G) = Set.univ := by
    ext γ; simp [Subsingleton.elim γ.left γ.right]
  rw [isEffectiveGroupoid_def, hiso, interior_univ]
  constructor
  · intro h
    refine ⟨fun g₁ g₂ ↦ ?_⟩
    obtain ⟨_, hx₁⟩ := (h ▸ Set.mem_univ _ :
      (⟨SingleObj.star G, SingleObj.star G, g₁⟩ : Quiver.Total (SingleObj G)) ∈
        unitSpace (SingleObj G))
    obtain ⟨_, hx₂⟩ := (h ▸ Set.mem_univ _ :
      (⟨SingleObj.star G, SingleObj.star G, g₂⟩ : Quiver.Total (SingleObj G)) ∈
        unitSpace (SingleObj G))
    have e1 := congrArg (TauCeti.OneObjectGroupoid.arrowHomeomorph G) hx₁
    have e2 := congrArg (TauCeti.OneObjectGroupoid.arrowHomeomorph G) hx₂
    simp only [TauCeti.OneObjectGroupoid.arrowHomeomorph_apply, unitArrow_def,
      SingleObj.id_as_one] at e1 e2
    exact e1.symm.trans e2
  · intro _
    ext γ; simp only [Set.mem_univ, mem_unitSpace_iff, true_iff]
    exact ⟨SingleObj.star G, (TauCeti.OneObjectGroupoid.arrowHomeomorph G).injective
      (Subsingleton.elim _ _)⟩

end DiscreteGroup

section UnitGroupoidSpace

variable (X : Type u) [TopologicalSpace X]

/-- The unit groupoid `Discrete X` on any topological space `X` is an étale groupoid. -/
instance instIsEtaleGroupoidDiscrete : IsEtaleGroupoid (Discrete X) where
  isLocalHomeomorph_source := by
    have h : (Quiver.Total.left : Quiver.Total (Discrete X) → Discrete X) =
        (TauCeti.UnitGroupoid.objectHomeomorph X).symm ∘
          TauCeti.UnitGroupoid.arrowHomeomorph X := by
      funext ⟨⟨x⟩, ⟨y⟩, f⟩
      simp [TauCeti.UnitGroupoid.arrowHomeomorph_apply,
        TauCeti.UnitGroupoid.objectHomeomorph_symm_apply]
    rw [h]
    exact (TauCeti.UnitGroupoid.objectHomeomorph X).symm.isLocalHomeomorph.comp
      (TauCeti.UnitGroupoid.arrowHomeomorph X).isLocalHomeomorph

/-- The unit groupoid `Discrete X` of any locally compact zero-dimensional space
(in particular, any compact Hausdorff totally disconnected space or discrete space) is ample. -/
instance instIsAmpleGroupoidDiscrete [LocallyCompactSpace X]
    [ZeroDimensionalSpace X] : IsAmpleGroupoid (Discrete X) where
  isTopologicalBasis_compactOpenBisections := by
    let e := TauCeti.UnitGroupoid.arrowHomeomorph X
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (fun _ hU ↦ hU.2.1) fun γ V hγV hVo ↦ ?_
    have hV' : e '' V ∈ 𝓝 (e γ) := (e.isOpenMap V hVo).mem_nhds ⟨γ, hγV, rfl⟩
    obtain ⟨K, hKc, hKnhds⟩ := exists_compact_mem_nhds (e γ)
    obtain ⟨W, hWclopen, hγW, hWsub⟩ :=
      (isTopologicalBasis_isClopen (X := X)).mem_nhds_iff.mp (Filter.inter_mem hV' hKnhds)
    have hWcomp : IsCompact W := hKc.of_isClosed_subset hWclopen.isClosed
      (hWsub.trans Set.inter_subset_right)
    refine ⟨e.symm '' W, ⟨hWcomp.image e.symm.continuous, e.symm.isOpenMap W hWclopen.isOpen,
      ?_, ?_⟩, ⟨e γ, hγW, e.symm_apply_apply γ⟩, ?_⟩
    · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩ h
      simp only [e, TauCeti.UnitGroupoid.arrowHomeomorph_symm_apply] at h
      exact congrArg e.symm (congrArg Discrete.as h)
    · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩ h
      simp only [e, TauCeti.UnitGroupoid.arrowHomeomorph_symm_apply] at h
      exact congrArg e.symm (congrArg Discrete.as h)
    · rintro _ ⟨_, hxW, rfl⟩
      obtain ⟨δ, hδV, hδx⟩ := (hWsub hxW).1
      rwa [← hδx, e.symm_apply_apply]

/-- Every unit groupoid `Discrete X` is effective (every arrow is a unit arrow). -/
theorem isEffectiveGroupoid_discrete : IsEffectiveGroupoid (Discrete X) := by
  have hu : unitSpace (Discrete X) = Set.univ := by
    ext ⟨⟨x⟩, ⟨y⟩, f⟩
    obtain rfl := Discrete.eq_of_hom f
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨Discrete.mk x, rfl⟩⟩
  have hiso : isotropyBundle (Discrete X) = Set.univ :=
    Set.eq_univ_of_univ_subset (hu ▸ unitSpace_subset_isotropyBundle (Discrete X))
  rw [isEffectiveGroupoid_def, hiso, interior_univ, hu]

end UnitGroupoidSpace

section ActionGroupoidSpace

variable (G : Type u) (X : Type v) [Group G] [MulAction G X]
  [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X] [ContinuousConstSMul G X]

private lemma isTopologicalGroup_of_discrete (H : Type u) [Group H]
    [TopologicalSpace H] [DiscreteTopology H] : IsTopologicalGroup H where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

private lemma continuousSMul_of_discrete : ContinuousSMul G X where
  continuous_smul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨g, x⟩
    have hopen : IsOpen (({g} : Set G) ×ˢ (Set.univ : Set X)) :=
      (isOpen_discrete _).prod isOpen_univ
    have heq : Set.EqOn (fun p : G × X ↦ p.1 • p.2) (fun p : G × X ↦ g • p.2)
        (({g} : Set G) ×ˢ Set.univ) := by
      rintro ⟨g', x'⟩ ⟨hg', _⟩
      obtain rfl := Set.mem_singleton_iff.mp hg'
      rfl
    have hc : ContinuousAt (fun p : G × X ↦ g • p.2) (g, x) :=
      ((continuous_const_smul g).comp continuous_snd).continuousAt
    exact hc.congr (Filter.eventuallyEq_of_mem
      (hopen.mem_nhds ⟨Set.mem_singleton g, Set.mem_univ x⟩) heq).symm

/-- The transformation/action groupoid `ActionCategory G X` of a discrete group `G` acting by
homeomorphisms on `X` is an étale groupoid. -/
instance instIsEtaleGroupoidActionCategory : IsEtaleGroupoid (ActionCategory G X) := by
  have : IsTopologicalGroup G := isTopologicalGroup_of_discrete G
  have : ContinuousSMul G X := continuousSMul_of_discrete G X
  exact
    { __ := TauCeti.ActionGroupoid.isTopologicalGroupoid G X
      isLocalHomeomorph_source := TauCeti.ActionGroupoid.isLocalHomeomorph_source G X }

/-- The transformation/action groupoid `ActionCategory G X` of a discrete group `G` acting by
homeomorphisms on a locally compact zero-dimensional space `X` (in particular, any compact
Hausdorff totally disconnected space or discrete space) is an ample groupoid. -/
instance instIsAmpleGroupoidActionCategory [LocallyCompactSpace X]
    [ZeroDimensionalSpace X] : IsAmpleGroupoid (ActionCategory G X) where
  isTopologicalBasis_compactOpenBisections := by
    let e := TauCeti.ActionGroupoid.arrowHomeomorph G X
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (fun _ hU ↦ hU.2.1) fun γ V hγV hVo ↦ ?_
    have hV' : e '' V ∈ 𝓝 (e γ) := (e.isOpenMap V hVo).mem_nhds ⟨γ, hγV, rfl⟩
    obtain ⟨U₁, hU₁, U₂, hU₂, hprod⟩ := mem_nhds_prod_iff.mp hV'
    obtain ⟨K, hKc, hKnhds⟩ := exists_compact_mem_nhds (e γ).2
    obtain ⟨W, hWclopen, hγW, hWsub⟩ :=
      (isTopologicalBasis_isClopen (X := X)).mem_nhds_iff.mp (Filter.inter_mem hU₂ hKnhds)
    have hWcomp : IsCompact W := hKc.of_isClosed_subset hWclopen.isClosed
      (hWsub.trans Set.inter_subset_right)
    let S : Set (G × X) := {(e γ).1} ×ˢ W
    refine ⟨e.symm '' S,
      ⟨(isCompact_singleton.prod hWcomp).image e.symm.continuous,
        e.symm.isOpenMap S ((isOpen_discrete _).prod hWclopen.isOpen), ?_, ?_⟩,
      ⟨e γ, ⟨rfl, hγW⟩, e.symm_apply_apply γ⟩, ?_⟩
    · rintro _ ⟨⟨g₁, x₁⟩, ⟨hg₁, _⟩, rfl⟩ _ ⟨⟨g₂, x₂⟩, ⟨hg₂, _⟩, rfl⟩ hsrc
      have hg12 : g₁ = g₂ :=
        (Set.mem_singleton_iff.mp hg₁).trans (Set.mem_singleton_iff.mp hg₂).symm
      have hx12 : x₁ = x₂ := by
        have h := congrArg ActionCategory.back hsrc
        simp only [e, TauCeti.ActionGroupoid.arrowHomeomorph_symm_apply,
          ActionCategory.totalEquiv_symm_apply_left] at h
        exact h
      subst hg12 hx12; rfl
    · rintro _ ⟨⟨g₁, x₁⟩, ⟨hg₁, _⟩, rfl⟩ _ ⟨⟨g₂, x₂⟩, ⟨hg₂, _⟩, rfl⟩ htgt
      have hg12 : g₁ = g₂ :=
        (Set.mem_singleton_iff.mp hg₁).trans (Set.mem_singleton_iff.mp hg₂).symm
      subst hg12
      have hx12 : x₁ = x₂ := by
        have h := congrArg ActionCategory.back htgt
        simp only [e, TauCeti.ActionGroupoid.arrowHomeomorph_symm_apply,
          ActionCategory.totalEquiv_symm_apply_right] at h
        exact MulAction.injective g₁ h
      subst hx12; rfl
    · rintro _ ⟨⟨g', x'⟩, ⟨hg', hx'W⟩, rfl⟩
      obtain ⟨δ, hδV, hδ⟩ := hprod
        ⟨(Set.mem_singleton_iff.mp hg').symm ▸ mem_of_mem_nhds hU₁, (hWsub hx'W).1⟩
      rwa [← hδ, e.symm_apply_apply]

end ActionGroupoidSpace

section Witnesses

/-- Nontrivial effective minimal ample groupoid witness: the translation action groupoid of
`Multiplicative (ZMod 2)` on `ZMod 2`. -/
theorem exists_nontrivial_effective_minimal_ample :
    ∃ (C : Type) (instCat : Category.{0} C) (instGrp : IsGroupoid C)
      (instTopC : TopologicalSpace C) (instTopT : TopologicalSpace (Quiver.Total C)),
      Nontrivial C ∧ T2Space (Quiver.Total C) ∧
      @IsAmpleGroupoid C instCat instGrp instTopC instTopT ∧
      @IsEffectiveGroupoid C instCat instTopT ∧
      @IsMinimalGroupoid C instCat instTopC := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have : ContinuousConstSMul (Multiplicative (ZMod 2)) (ZMod 2) :=
    ⟨fun _ ↦ continuous_of_discreteTopology⟩
  have : Nontrivial (ActionCategory (Multiplicative (ZMod 2)) (ZMod 2)) :=
    (TauCeti.ActionGroupoid.objectHomeomorph
      (Multiplicative (ZMod 2)) (ZMod 2)).symm.injective.nontrivial
  refine ⟨ActionCategory (Multiplicative (ZMod 2)) (ZMod 2),
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · have hiso : isotropyBundle (ActionCategory (Multiplicative (ZMod 2)) (ZMod 2)) =
        unitSpace (ActionCategory (Multiplicative (ZMod 2)) (ZMod 2)) := by
      ext γ
      obtain ⟨⟨g, x⟩, rfl⟩ :=
        (TauCeti.ActionGroupoid.arrowHomeomorph
          (Multiplicative (ZMod 2)) (ZMod 2)).symm.surjective γ
      simp only [mem_isotropyBundle_iff, mem_unitSpace_iff]
      constructor
      · intro hlr
        have hsmul : g • x = x := by
          have h := congrArg ActionCategory.back hlr.symm
          simp only [TauCeti.ActionGroupoid.arrowHomeomorph_symm_apply,
            ActionCategory.totalEquiv_symm_apply_left,
            ActionCategory.totalEquiv_symm_apply_right] at h
          exact h
        have hg1 : g = 1 := by
          have h1 : Multiplicative.toAdd g + x = x := hsmul
          exact Multiplicative.toAdd.injective (by simpa using h1)
        subst hg1
        refine ⟨ActionCategory.objEquiv (Multiplicative (ZMod 2)) (ZMod 2) x,
          (TauCeti.ActionGroupoid.arrowHomeomorph _ _).injective ?_⟩
        rw [TauCeti.ActionGroupoid.arrowHomeomorph_apply, Homeomorph.apply_symm_apply]
        rfl
      · rintro ⟨_, h⟩; rw [← h]; rfl
    rw [isEffectiveGroupoid_def, hiso, isOpen_unitSpace.interior_eq]
  · intro a
    have horb : orbit (ActionCategory (Multiplicative (ZMod 2)) (ZMod 2)) a = Set.univ := by
      ext b
      simp only [mem_orbit_iff, Set.mem_univ, iff_true]
      let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (b.back - a.back)
      have hg : g • a.back = b.back := sub_add_cancel b.back a.back
      exact ⟨Functor.Elements.homMk g hg⟩
    rw [horb]; exact dense_univ

/-- Nontrivial minimal non-effective ample groupoid witness: the discrete group
`SingleObj (Multiplicative (ZMod 2))`. -/
theorem exists_nontrivial_nonEffective_minimal_ample :
    ∃ (C : Type) (instCat : Category.{0} C) (instGrp : IsGroupoid C)
      (instTopC : TopologicalSpace C) (instTopT : TopologicalSpace (Quiver.Total C)),
      Nontrivial (Quiver.Total C) ∧ T2Space (Quiver.Total C) ∧
      @IsAmpleGroupoid C instCat instGrp instTopC instTopT ∧
      ¬ @IsEffectiveGroupoid C instCat instTopT ∧
      @IsMinimalGroupoid C instCat instTopC := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  have : T2Space (Quiver.Total (SingleObj (Multiplicative (ZMod 2)))) :=
    (TauCeti.OneObjectGroupoid.arrowHomeomorph (Multiplicative (ZMod 2))).symm.t2Space
  have : Nontrivial (Quiver.Total (SingleObj (Multiplicative (ZMod 2)))) :=
    (TauCeti.OneObjectGroupoid.arrowHomeomorph (Multiplicative (ZMod 2))).symm.injective.nontrivial
  refine ⟨SingleObj (Multiplicative (ZMod 2)),
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ?_,
    isMinimalGroupoid_singleObj (Multiplicative (ZMod 2))⟩
  rw [isEffectiveGroupoid_singleObj_iff]
  exact not_subsingleton (Multiplicative (ZMod 2))

/-- Nontrivial effective non-minimal ample groupoid witness: the unit groupoid `Discrete Bool`. -/
theorem exists_nontrivial_effective_nonMinimal_ample :
    ∃ (C : Type) (instCat : Category.{0} C) (instGrp : IsGroupoid C)
      (instTopC : TopologicalSpace C) (instTopT : TopologicalSpace (Quiver.Total C)),
      Nontrivial C ∧ T2Space (Quiver.Total C) ∧
      @IsAmpleGroupoid C instCat instGrp instTopC instTopT ∧
      @IsEffectiveGroupoid C instCat instTopT ∧
      ¬ @IsMinimalGroupoid C instCat instTopC := by
  have : T2Space (Quiver.Total (Discrete Bool)) :=
    (TauCeti.UnitGroupoid.arrowHomeomorph Bool).symm.t2Space
  have : Nontrivial (Discrete Bool) :=
    (TauCeti.UnitGroupoid.objectHomeomorph Bool).symm.injective.nontrivial
  refine ⟨Discrete Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, isEffectiveGroupoid_discrete Bool, ?_⟩
  intro hmin
  have htr : Discrete.mk true ∈ closure (orbit (Discrete Bool) (Discrete.mk false)) := by
    rw [(hmin (Discrete.mk false)).closure_eq]; trivial
  have : DiscreteTopology (Discrete Bool) :=
    DiscreteTopology.of_continuous_injective
      (TauCeti.UnitGroupoid.objectHomeomorph Bool).continuous
      (TauCeti.UnitGroupoid.objectHomeomorph Bool).injective
  rw [closure_eq_iff_isClosed.mpr (isClosed_discrete _)] at htr
  obtain ⟨f⟩ := htr
  exact Bool.false_ne_true (Discrete.eq_of_hom f)

end Witnesses

end CanonicalExamples

end AmpleGroupoid
