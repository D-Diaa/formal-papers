module

public import PaperLib.AlgebraicTopology.UniversalCover.Functoriality
public import PaperLib.Topology.Path.Lifting

/-!
# Semicovering Maps and Compact-Open Lifting

This module develops the point-set and homotopy-theoretic foundations of semicovering maps in the
sense of Brazas under standard Lean axioms: compact-open spaces of endpoint-preserving based
homotopies, parameterized homotopy lifting for local homeomorphisms without separation
assumptions, and the equivalence between continuous lifting of paths and homotopies in the
compact-open topology and set-theoretic path lifting together with unique path lifting.

## Main declarations

- `PaperLib.Topology.BasedHomotopy`: subspace of `C(I × I, Y)` consisting of endpoint-preserving
  path homotopies based at `y₀`, with `PaperLib.Topology.BasedHomotopy.mk`,
  `PaperLib.Topology.BasedHomotopy.continuous_iff`, `PaperLib.Topology.BasedHomotopy.refl`,
  `PaperLib.Topology.BasedHomotopy.mapOfEq`, `PaperLib.Topology.BasedHomotopy.map`,
  `PaperLib.Topology.BasedHomotopy.homeomorphOfEq`, and
  `PaperLib.Topology.BasedHomotopy.homeomorph`.
- `PaperLib.BasedPath.homeomorphOfEq`, `PaperLib.BasedPath.homeomorph`,
  `PaperLib.BasedPath.liftHomeomorph`.
- `PaperLib.Topology.HasUniquePathLiftingProperty`,
  `PaperLib.Topology.hasPathLiftingProperty_iff_continuousMap`,
  `PaperLib.Topology.hasPathLiftingProperty_iff_basedPath`,
  `PaperLib.Topology.HasContinuousPathLifting`, `PaperLib.Topology.HasContinuousHomotopyLifting`,
  `PaperLib.Topology.IsSemicoveringMap`.
- `PaperLib.IsLocallyInjective.eq_of_comp_eq`, `PaperLib.IsLocalHomeomorph.eq_of_comp_eq`,
  `PaperLib.IsLocalHomeomorph.hasUniquePathLiftingProperty`,
  `PaperLib.IsLocalHomeomorph.continuous_lift_of_hasUniquePathLiftingProperty`,
  `PaperLib.IsLocalHomeomorph.existsUnique_homotopy_lift`.
- `PaperLib.Topology.BasedHomotopy.liftHomeomorph`, `PaperLib.Topology.isSemicoveringMap_iff`,
  `PaperLib.IsCoveringMap.isSemicoveringMap`, `PaperLib.IsHomeomorph.isSemicoveringMap`,
  `PaperLib.Homeomorph.isSemicoveringMap`, `PaperLib.Topology.IsSemicoveringMap.id`,
  `PaperLib.Topology.IsSemicoveringMap.comp`.
- Concrete witnesses on `ℝ`: `PaperLib.Topology.isSemicoveringMap_id_real`,
  `PaperLib.Topology.isLocalHomeomorph_val_Ioo_real`,
  `PaperLib.Topology.hasUniquePathLiftingProperty_val_Ioo_real`,
  `PaperLib.Topology.not_hasPathLiftingProperty_val_Ioo_real`,
  `PaperLib.Topology.not_isSemicoveringMap_val_Ioo_real`.
-/

public section

open Filter Function Set
open scoped ContinuousMap Topology unitInterval

namespace PaperLib

/-! ### Part 1: Compact-Open Based-Homotopy Spaces -/

namespace Topology

/-- The space of endpoint-preserving homotopies of paths based at `y₀`, topologized as the
subspace of `C(I × I, Y)` (with the compact-open topology) consisting of continuous maps
`φ : C(I × I, Y)` satisfying `φ (s, 0) = y₀` and `φ (s, 1) = φ (0, 1)` for all `s : I`. -/
@[expose] def BasedHomotopy {Y : Type*} [TopologicalSpace Y] (y₀ : Y) : Type _ :=
  { φ : C(I × I, Y) // (∀ s : I, φ (s, 0) = y₀) ∧ (∀ s : I, φ (s, 1) = φ (0, 1)) }

namespace BasedHomotopy

section
variable {Y X W Z : Type*} [TopologicalSpace Y] [TopologicalSpace X] [TopologicalSpace W]
  [TopologicalSpace Z] {y₀ : Y}

/-- Compact-open subspace topology on `BasedHomotopy y₀`. -/
instance instTopologicalSpace : TopologicalSpace (BasedHomotopy y₀) :=
  inferInstanceAs (TopologicalSpace
    { φ : C(I × I, Y) // (∀ s : I, φ (s, 0) = y₀) ∧ (∀ s : I, φ (s, 1) = φ (0, 1)) })

/-- Evaluation coercion from `BasedHomotopy y₀` to functions `I × I → Y`. -/
instance instFunLike : FunLike (BasedHomotopy y₀) (I × I) Y where
  coe φ := φ.1
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

/-- Joint continuity of evaluation `BasedHomotopy y₀ × (I × I) → Y`. -/
instance instContinuousEval : ContinuousEval (BasedHomotopy y₀) (I × I) Y :=
  .of_continuous_forget continuous_subtype_val

/-- Constructs a `BasedHomotopy y₀` from `φ : C(I × I, Y)` and its left/right endpoint laws. -/
@[expose] def mk (φ : C(I × I, Y)) (h₀ : ∀ s : I, φ (s, 0) = y₀)
    (h₁ : ∀ s : I, φ (s, 1) = φ (0, 1)) : BasedHomotopy y₀ :=
  ⟨φ, h₀, h₁⟩

/-- Forgetful projection from `BasedHomotopy y₀` to `C(I × I, Y)`. -/
@[expose] def toContinuousMap (φ : BasedHomotopy y₀) : C(I × I, Y) := φ.1

@[simp] theorem toContinuousMap_apply (φ : BasedHomotopy y₀) (p : I × I) :
    φ.toContinuousMap p = φ p := by rfl

@[simp] theorem toContinuousMap_mk (φ : C(I × I, Y)) (h₀ : ∀ s : I, φ (s, 0) = y₀)
    (h₁ : ∀ s : I, φ (s, 1) = φ (0, 1)) : (mk φ h₀ h₁).toContinuousMap = φ := by rfl

theorem continuous_toContinuousMap :
    Continuous (toContinuousMap (Y := Y) (y₀ := y₀)) :=
  continuous_subtype_val

@[ext] theorem ext {φ ψ : BasedHomotopy y₀} (h : ∀ p : I × I, φ p = ψ p) : φ = ψ :=
  DFunLike.ext φ ψ h

@[simp] theorem mk_apply (φ : C(I × I, Y)) (h₀ : ∀ s : I, φ (s, 0) = y₀)
    (h₁ : ∀ s : I, φ (s, 1) = φ (0, 1)) (p : I × I) :
    mk φ h₀ h₁ p = φ p := by rfl

/-- A map into `BasedHomotopy y₀` is continuous iff its uncurried evaluation map is continuous. -/
theorem continuous_iff {f : Z → BasedHomotopy y₀} :
    Continuous f ↔ Continuous fun p : Z × (I × I) ↦ f p.1 p.2 :=
  ⟨fun hf ↦ continuous_eval.comp (hf.prodMap continuous_id),
    fun h ↦ Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ h) _⟩

@[simp, grind =] theorem apply_zero_right (φ : BasedHomotopy y₀) (s : I) : φ (s, 0) = y₀ :=
  φ.2.1 s

/-- Every based homotopy `φ : BasedHomotopy y₀` is independent of `s` along `t = 1`. -/
theorem apply_one_right (φ : BasedHomotopy y₀) (s : I) : φ (s, 1) = φ (0, 1) := φ.2.2 s

/-- The stationary based homotopy `(s, t) ↦ γ t` associated to `γ : BasedPath y₀`. -/
def refl (γ : BasedPath y₀) : BasedHomotopy y₀ :=
  mk (γ.1.comp ContinuousMap.snd) (fun _ ↦ γ.source) (fun _ ↦ rfl)

theorem refl_def (γ : BasedPath y₀) :
    refl γ = mk (γ.1.comp ContinuousMap.snd) (fun _ ↦ γ.source) (fun _ ↦ rfl) := by rfl

@[simp, grind =] theorem refl_apply (γ : BasedPath y₀) (p : I × I) : refl γ p = γ p.2 := by rfl

/-- Pushforward `BasedHomotopy y₀ → BasedHomotopy x₀` along `f : C(Y, X)` with `hf : f y₀ = x₀`. -/
def mapOfEq {y₀ : Y} {x₀ : X} (f : C(Y, X)) (hf : f y₀ = x₀) :
    C(BasedHomotopy y₀, BasedHomotopy x₀) where
  toFun φ := mk (f.comp φ.toContinuousMap) (fun s ↦ by simp [hf])
    (fun s ↦ by simp [apply_one_right])
  continuous_toFun := continuous_iff.mpr (f.continuous.comp continuous_eval)

theorem mapOfEq_def {y₀ : Y} {x₀ : X} (f : C(Y, X)) (hf : f y₀ = x₀) :
    mapOfEq f hf = ⟨fun φ ↦ mk (f.comp φ.toContinuousMap) (fun s ↦ by simp [hf])
      (fun s ↦ by simp [apply_one_right]),
      continuous_iff.mpr (f.continuous.comp continuous_eval)⟩ := by rfl

/-- Pushforward `BasedHomotopy y₀ → BasedHomotopy (f y₀)` induced by `f : C(Y, X)`. -/
def map {y₀ : Y} (f : C(Y, X)) : C(BasedHomotopy y₀, BasedHomotopy (f y₀)) := mapOfEq f rfl

theorem map_def {y₀ : Y} (f : C(Y, X)) : map (y₀ := y₀) f = mapOfEq f rfl := by rfl

@[simp, grind =] theorem mapOfEq_rfl {y₀ : Y} (f : C(Y, X)) :
    mapOfEq f (rfl : f y₀ = f y₀) = map f := by rfl

theorem mapOfEq_congr {y₀ : Y} {x₀ : X} {f₁ f₂ : C(Y, X)} (h : f₁ = f₂)
    (hf₁ : f₁ y₀ = x₀) (hf₂ : f₂ y₀ = x₀) : mapOfEq f₁ hf₁ = mapOfEq f₂ hf₂ := by subst h; rfl

@[simp, grind =] theorem mapOfEq_apply {y₀ : Y} {x₀ : X} (f : C(Y, X)) (hf : f y₀ = x₀)
    (φ : BasedHomotopy y₀) (p : I × I) : mapOfEq f hf φ p = f (φ p) := by rfl

@[simp, grind =] theorem map_apply {y₀ : Y} (f : C(Y, X)) (φ : BasedHomotopy y₀) (p : I × I) :
    map f φ p = f (φ p) := by rfl

@[simp] theorem mapOfEq_id {y₀ : Y} (h : ContinuousMap.id Y y₀ = y₀) :
    mapOfEq (.id Y) h = .id (BasedHomotopy y₀) := by ext φ p; rfl

@[simp] theorem map_id (y₀ : Y) : map (y₀ := y₀) (.id Y) = .id (BasedHomotopy y₀) := mapOfEq_id rfl

/-- Composition functoriality for `BasedHomotopy.mapOfEq` along pointed continuous maps. -/
theorem mapOfEq_comp {y₀ : Y} {x₀ : X} {w₀ : W}
    (g : C(X, W)) (f : C(Y, X)) (hf : f y₀ = x₀) (hg : g x₀ = w₀) :
    (mapOfEq g hg).comp (mapOfEq f hf) =
      mapOfEq (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) := by ext φ p; rfl

/-- Composition functoriality for `BasedHomotopy.map` along continuous maps. -/
theorem map_comp {y₀ : Y} (g : C(X, W)) (f : C(Y, X)) :
    (map g).comp (map (y₀ := y₀) f) = map (g.comp f) := by ext φ p; rfl

/-- Pointed homeomorphism `BasedHomotopy y₀ ≃ₜ BasedHomotopy x₀` induced by `h : Y ≃ₜ X` with
`hh : h y₀ = x₀`. -/
def homeomorphOfEq {y₀ : Y} {x₀ : X} (h : Y ≃ₜ X) (hh : h y₀ = x₀) :
    BasedHomotopy y₀ ≃ₜ BasedHomotopy x₀ where
  toFun := mapOfEq (h : C(Y, X)) hh
  invFun := mapOfEq (h.symm : C(X, Y)) (h.symm_apply_eq.mpr hh.symm)
  left_inv φ := by ext p; simp
  right_inv ψ := by ext p; simp
  continuous_toFun := (mapOfEq (h : C(Y, X)) hh).continuous
  continuous_invFun := (mapOfEq (h.symm : C(X, Y)) (h.symm_apply_eq.mpr hh.symm)).continuous

@[simp, grind =] theorem homeomorphOfEq_apply {y₀ : Y} {x₀ : X} (h : Y ≃ₜ X) (hh : h y₀ = x₀)
    (φ : BasedHomotopy y₀) (p : I × I) : homeomorphOfEq h hh φ p = h (φ p) := by rfl

@[simp, grind =] theorem homeomorphOfEq_symm_apply {y₀ : Y} {x₀ : X} (h : Y ≃ₜ X) (hh : h y₀ = x₀)
    (ψ : BasedHomotopy x₀) (p : I × I) : (homeomorphOfEq h hh).symm ψ p = h.symm (ψ p) := by rfl

/-- Homeomorphism `BasedHomotopy y₀ ≃ₜ BasedHomotopy (h y₀)` induced by `h : Y ≃ₜ X`. -/
def homeomorph {y₀ : Y} (h : Y ≃ₜ X) : BasedHomotopy y₀ ≃ₜ BasedHomotopy (h y₀) :=
  homeomorphOfEq h rfl

theorem homeomorph_def {y₀ : Y} (h : Y ≃ₜ X) :
    homeomorph (y₀ := y₀) h = homeomorphOfEq h rfl := by rfl

@[simp] theorem homeomorph_toContinuousMap {y₀ : Y} (h : Y ≃ₜ X) :
    (homeomorph (y₀ := y₀) h : C(BasedHomotopy y₀, BasedHomotopy (h y₀))) = map (h : C(Y, X)) := by
  rfl

@[simp, grind =] theorem homeomorph_apply {y₀ : Y} (h : Y ≃ₜ X) (φ : BasedHomotopy y₀)
    (p : I × I) : homeomorph h φ p = h (φ p) := by rfl

@[simp, grind =] theorem homeomorph_symm_apply {y₀ : Y} (h : Y ≃ₜ X) (ψ : BasedHomotopy (h y₀))
    (p : I × I) : (homeomorph (y₀ := y₀) h).symm ψ p = h.symm (ψ p) := by rfl

@[simp] theorem homeomorph_refl (y₀ : Y) :
    homeomorph (y₀ := y₀) (Homeomorph.refl Y) = Homeomorph.refl (BasedHomotopy y₀) := by
  ext φ p; rfl

theorem homeomorph_trans {y₀ : Y} (h₁ : Y ≃ₜ X) (h₂ : X ≃ₜ W) :
    homeomorph (y₀ := y₀) (h₁.trans h₂) =
      (homeomorph (y₀ := y₀) h₁).trans (homeomorph (y₀ := h₁ y₀) h₂) := by ext φ p; rfl

end
end BasedHomotopy

end Topology

namespace BasedPath

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pointed homeomorphism `BasedPath x₀ ≃ₜ BasedPath y₀` induced by `h : X ≃ₜ Y` with
`hh : h x₀ = y₀`. -/
def homeomorphOfEq {x₀ : X} {y₀ : Y} (h : X ≃ₜ Y) (hh : h x₀ = y₀) :
    _root_.BasedPath x₀ ≃ₜ _root_.BasedPath y₀ where
  toFun := _root_.BasedPath.mapOfEq (h : C(X, Y)) hh
  invFun := _root_.BasedPath.mapOfEq (h.symm : C(Y, X)) (h.symm_apply_eq.mpr hh.symm)
  left_inv α := by ext t; simp
  right_inv β := by ext t; simp
  continuous_toFun := (_root_.BasedPath.mapOfEq (h : C(X, Y)) hh).continuous
  continuous_invFun :=
    (_root_.BasedPath.mapOfEq (h.symm : C(Y, X)) (h.symm_apply_eq.mpr hh.symm)).continuous

@[simp, grind =] theorem homeomorphOfEq_apply {x₀ : X} {y₀ : Y} (h : X ≃ₜ Y) (hh : h x₀ = y₀)
    (α : _root_.BasedPath x₀) (t : I) : homeomorphOfEq h hh α t = h (α t) :=
  _root_.BasedPath.mapOfEq_apply (h : C(X, Y)) hh α t

@[simp, grind =] theorem homeomorphOfEq_symm_apply {x₀ : X} {y₀ : Y} (h : X ≃ₜ Y) (hh : h x₀ = y₀)
    (β : _root_.BasedPath y₀) (t : I) : (homeomorphOfEq h hh).symm β t = h.symm (β t) :=
  _root_.BasedPath.mapOfEq_apply (h.symm : C(Y, X)) (h.symm_apply_eq.mpr hh.symm) β t

/-- Homeomorphism `BasedPath x₀ ≃ₜ BasedPath (h x₀)` induced by `h : X ≃ₜ Y`. -/
def homeomorph {x₀ : X} (h : X ≃ₜ Y) : _root_.BasedPath x₀ ≃ₜ _root_.BasedPath (h x₀) :=
  homeomorphOfEq h rfl

theorem homeomorph_def {x₀ : X} (h : X ≃ₜ Y) :
    homeomorph (x₀ := x₀) h = homeomorphOfEq h rfl := by rfl

@[simp, grind =] theorem homeomorph_apply {x₀ : X} (h : X ≃ₜ Y) (α : _root_.BasedPath x₀) (t : I) :
    homeomorph h α t = h (α t) := homeomorphOfEq_apply h rfl α t

@[simp, grind =] theorem homeomorph_symm_apply {x₀ : X} (h : X ≃ₜ Y) (β : _root_.BasedPath (h x₀))
    (t : I) : (homeomorph (x₀ := x₀) h).symm β t = h.symm (β t) :=
  homeomorphOfEq_symm_apply h rfl β t

end BasedPath

/-! ### Part 2: Lifting Predicates and Semicovering Maps -/

namespace Topology

/-- A map `p : E → X` out of a topological space has the *unique path lifting property* if any two
continuous paths `γ₁, γ₂ : C(I, E)` with `p ∘ γ₁ = p ∘ γ₂` and `γ₁ 0 = γ₂ 0` are equal. -/
def HasUniquePathLiftingProperty {E X : Type*} [TopologicalSpace E] (p : E → X) : Prop :=
  ∀ ⦃γ₁ γ₂ : C(I, E)⦄, p ∘ γ₁ = p ∘ γ₂ → γ₁ 0 = γ₂ 0 → γ₁ = γ₂

section
variable {E X : Type*} [TopologicalSpace E]

theorem hasUniquePathLiftingProperty_def (p : E → X) :
    HasUniquePathLiftingProperty p =
      (∀ ⦃γ₁ γ₂ : C(I, E)⦄, p ∘ γ₁ = p ∘ γ₂ → γ₁ 0 = γ₂ 0 → γ₁ = γ₂) := by rfl

@[grind =] theorem hasUniquePathLiftingProperty_iff {p : E → X} :
    HasUniquePathLiftingProperty p ↔
      ∀ ⦃γ₁ γ₂ : C(I, E)⦄, p ∘ γ₁ = p ∘ γ₂ → γ₁ 0 = γ₂ 0 → γ₁ = γ₂ := by rfl

/-- Characterization of `HasUniquePathLiftingProperty` via real-parameterized `IsPathLift`s. -/
theorem hasUniquePathLiftingProperty_iff_isPathLift {p : E → X} :
    HasUniquePathLiftingProperty p ↔
      ∀ ⦃α : ℝ → X⦄ ⦃e₀ : E⦄ ⦃β₁ β₂ : ℝ → E⦄,
        IsPathLift p α e₀ β₁ → IsPathLift p α e₀ β₂ → EqOn β₁ β₂ (Icc 0 1) := by
  constructor
  · intro huniq α e₀ β₁ β₂ h₁ h₂ s hs
    let γ₁ : C(I, E) :=
      ⟨fun t : I ↦ β₁ t.1, h₁.continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
    let γ₂ : C(I, E) :=
      ⟨fun t : I ↦ β₂ t.1, h₂.continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
    have heq : γ₁ = γ₂ := huniq
      (funext fun t ↦ (h₁.comp_apply t.2).trans (h₂.comp_apply t.2).symm)
      (h₁.map_zero.trans h₂.map_zero.symm)
    exact DFunLike.congr_fun heq ⟨s, hs⟩
  · intro h γ₁ γ₂ hp h0
    let β₁ : ℝ → E := fun t ↦ γ₁ (projIcc 0 1 zero_le_one t)
    let β₂ : ℝ → E := fun t ↦ γ₂ (projIcc 0 1 zero_le_one t)
    have h₁ : IsPathLift p (p ∘ β₁) (γ₁ 0) β₁ :=
      ⟨(γ₁.continuous.comp continuous_projIcc).continuousOn, by simp [β₁], fun _ _ ↦ rfl⟩
    have h₂ : IsPathLift p (p ∘ β₁) (γ₁ 0) β₂ :=
      ⟨(γ₂.continuous.comp continuous_projIcc).continuousOn, by simp [β₂, h0],
        fun s _ ↦ congrFun hp.symm (projIcc 0 1 zero_le_one s)⟩
    ext t; simpa only [β₁, β₂, projIcc_val] using h h₁ h₂ t.2

/-- If `p : E → X` satisfies `HasUniquePathLiftingProperty`, any two curves continuous on `[0, b)`
sharing their value at `0` and composing equally with `p` on `[0, b)` agree on `[0, b)`. -/
theorem HasUniquePathLiftingProperty.eqOn_Ico {p : E → X} (huniq : HasUniquePathLiftingProperty p)
    {b : ℝ} {β₁ β₂ : ℝ → E} (hβ₁ : ContinuousOn β₁ (Ico 0 b))
    (hβ₂ : ContinuousOn β₂ (Ico 0 b)) (hp : EqOn (p ∘ β₁) (p ∘ β₂) (Ico 0 b))
    (h0 : β₁ 0 = β₂ 0) : EqOn β₁ β₂ (Ico 0 b) := by
  intro s hs
  have hmaps : ∀ t : I, t.1 * s ∈ Ico 0 b := fun t ↦
    ⟨mul_nonneg t.2.1 hs.1, (mul_le_of_le_one_left hs.1 t.2.2).trans_lt hs.2⟩
  let γ₁ : C(I, E) := ⟨fun t : I ↦ β₁ (t.1 * s),
    hβ₁.comp_continuous (continuous_subtype_val.mul continuous_const) hmaps⟩
  let γ₂ : C(I, E) := ⟨fun t : I ↦ β₂ (t.1 * s),
    hβ₂.comp_continuous (continuous_subtype_val.mul continuous_const) hmaps⟩
  have hγ : γ₁ = γ₂ := huniq (funext fun t ↦ hp (hmaps t)) (by simpa [γ₁, γ₂] using h0)
  simpa [γ₁, γ₂] using DFunLike.congr_fun hγ 1

/-- Partial path lifts on `[0, b)` along a map with `HasUniquePathLiftingProperty` are unique. -/
theorem HasUniquePathLiftingProperty.eqOn_of_isPartialPathLift {p : E → X}
    (huniq : HasUniquePathLiftingProperty p) {α : ℝ → X} {e₀ : E} {b : ℝ} {β₁ β₂ : ℝ → E}
    (h₁ : IsPartialPathLift p α e₀ b β₁) (h₂ : IsPartialPathLift p α e₀ b β₂) :
    EqOn β₁ β₂ (Ico 0 b) :=
  huniq.eqOn_Ico h₁.continuousOn h₂.continuousOn
    (fun _ hs ↦ (h₁.comp_apply hs).trans (h₂.comp_apply hs).symm)
    (h₁.map_zero.trans h₂.map_zero.symm)

/-- If `p : E → X` has `HasUniquePathLiftingProperty` and `Y` is path-connected, any two
continuous maps `f₁, f₂ : Y → E` with `p ∘ f₁ = p ∘ f₂` agreeing at `y₀ : Y` are equal. -/
theorem HasUniquePathLiftingProperty.eq_of_comp_eq {Y : Type*} [TopologicalSpace Y]
    [PathConnectedSpace Y] {p : E → X} {f₁ f₂ : Y → E}
    (huniq : HasUniquePathLiftingProperty p) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (he : p ∘ f₁ = p ∘ f₂) (y₀ : Y) (hy₀ : f₁ y₀ = f₂ y₀) : f₁ = f₂ := by
  ext y
  obtain ⟨α⟩ := PathConnectedSpace.joined y₀ y
  have hγ : ContinuousMap.mk (f₁ ∘ α) (hf₁.comp α.continuous) =
      ContinuousMap.mk (f₂ ∘ α) (hf₂.comp α.continuous) :=
    huniq (funext fun t ↦ congrFun he (α t)) (by simpa using hy₀)
  simpa using DFunLike.congr_fun hγ 1

end
section
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- Characterization of `HasPathLiftingProperty` via unit-interval maps `C(I, X)` and `C(I, E)`. -/
theorem hasPathLiftingProperty_iff_continuousMap {p : E → X} :
    HasPathLiftingProperty p ↔
      ∀ (γ : C(I, X)) (e₀ : E), p e₀ = γ 0 → ∃ Γ : C(I, E), p ∘ Γ = γ ∧ Γ 0 = e₀ := by
  have hproj0 : projIcc 0 1 zero_le_one 0 = (0 : I) := by ext; simp
  constructor
  · intro h γ e₀ he₀
    let α : ℝ → X := fun t ↦ γ (projIcc 0 1 zero_le_one t)
    have hα : ContinuousOn α (Icc 0 1) := (γ.continuous.comp continuous_projIcc).continuousOn
    have hα0 : p e₀ = α 0 := by dsimp only [α]; rw [hproj0]; exact he₀
    obtain ⟨β, hβ⟩ := h α e₀ hα hα0
    refine ⟨⟨fun t : I ↦ β t.1, hβ.continuousOn.comp_continuous continuous_subtype_val
      fun t ↦ t.2⟩, funext fun t ↦ ?_, hβ.map_zero⟩
    simpa only [Function.comp_apply, ContinuousMap.coe_mk, α, projIcc_val] using hβ.comp_apply t.2
  · intro h α e₀ hα he₀
    let γ : C(I, X) :=
      ⟨fun t : I ↦ α t.1, hα.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
    obtain ⟨Γ, hpΓ, hΓ0⟩ := h γ e₀ he₀
    refine ⟨fun t ↦ Γ (projIcc 0 1 zero_le_one t),
      (Γ.continuous.comp continuous_projIcc).continuousOn, ?_, fun s hs ↦ ?_⟩
    · dsimp only; rw [hproj0]; exact hΓ0
    · dsimp only [Function.comp_apply]
      rw [projIcc_of_mem zero_le_one hs]; exact congrFun hpΓ ⟨s, hs⟩

/-- Characterization of `HasPathLiftingProperty` in terms of `BasedPath`. -/
theorem hasPathLiftingProperty_iff_basedPath {p : E → X} :
    HasPathLiftingProperty p ↔
      ∀ (e₀ : E) (γ : _root_.BasedPath (p e₀)),
        ∃ Γ : _root_.BasedPath e₀, ∀ t : I, p (Γ t) = γ t := by
  rw [hasPathLiftingProperty_iff_continuousMap]
  refine ⟨fun h e₀ γ ↦ ?_, fun h γ e₀ he₀ ↦ ?_⟩
  · obtain ⟨Γ, hpΓ, hΓ0⟩ := h γ.1 e₀ γ.source.symm
    exact ⟨⟨Γ, hΓ0⟩, fun t ↦ congrFun hpΓ t⟩
  · obtain ⟨Γ, hΓ⟩ := h e₀ ⟨γ, he₀.symm⟩
    exact ⟨Γ.1, funext hΓ, Γ.source⟩

/-- A map `p : E → X` has *continuous path lifting* if `p` is continuous and, for every `e : E`,
pushforward `BasedPath.map ⟨p, hp⟩ : BasedPath e → BasedPath (p e)` is a homeomorphism. -/
def HasContinuousPathLifting (p : E → X) : Prop :=
  ∃ hp : Continuous p, ∀ e : E, IsHomeomorph (_root_.BasedPath.map (x₀ := e) ⟨p, hp⟩)

theorem hasContinuousPathLifting_def (p : E → X) :
    HasContinuousPathLifting p =
      (∃ hp : Continuous p, ∀ e : E, IsHomeomorph (_root_.BasedPath.map (x₀ := e) ⟨p, hp⟩)) := by
  rfl

@[grind =] theorem hasContinuousPathLifting_iff {p : E → X} :
    HasContinuousPathLifting p ↔
      ∃ hp : Continuous p, ∀ e : E, IsHomeomorph (_root_.BasedPath.map (x₀ := e) ⟨p, hp⟩) := by rfl

theorem HasContinuousPathLifting.continuous {p : E → X} (h : HasContinuousPathLifting p) :
    Continuous p := h.1

/-- Continuous path lifting implies `HasPathLiftingProperty`. -/
theorem HasContinuousPathLifting.hasPathLiftingProperty {p : E → X}
    (h : HasContinuousPathLifting p) : HasPathLiftingProperty p := by
  obtain ⟨hp, hhomeo⟩ := h
  refine hasPathLiftingProperty_iff_basedPath.mpr fun e₀ γ ↦ ?_
  obtain ⟨Γ, rfl⟩ := (hhomeo e₀).surjective γ
  exact ⟨Γ, fun t ↦ (_root_.BasedPath.map_apply ⟨p, hp⟩ Γ t).symm⟩

/-- Continuous path lifting implies `HasUniquePathLiftingProperty`. -/
theorem HasContinuousPathLifting.hasUniquePathLiftingProperty {p : E → X}
    (h : HasContinuousPathLifting p) : HasUniquePathLiftingProperty p := by
  obtain ⟨hp, hhomeo⟩ := h
  intro γ₁ γ₂ he h0
  let α₁ : _root_.BasedPath (γ₁ 0) := ⟨γ₁, rfl⟩
  let α₂ : _root_.BasedPath (γ₁ 0) := ⟨γ₂, h0.symm⟩
  have heq : α₁ = α₂ := (hhomeo (γ₁ 0)).injective <| _root_.BasedPath.ext fun t ↦
    (_root_.BasedPath.map_apply ⟨p, hp⟩ α₁ t).trans
      ((congrFun he t).trans (_root_.BasedPath.map_apply ⟨p, hp⟩ α₂ t).symm)
  exact congrArg Subtype.val heq

/-- A map `p : E → X` has *continuous homotopy lifting* if `p` is continuous and, for every
`e : E`, pushforward `BasedHomotopy.map ⟨p, hp⟩ : BasedHomotopy e → BasedHomotopy (p e)` is a
homeomorphism. -/
def HasContinuousHomotopyLifting (p : E → X) : Prop :=
  ∃ hp : Continuous p, ∀ e : E, IsHomeomorph (BasedHomotopy.map (y₀ := e) ⟨p, hp⟩)

theorem hasContinuousHomotopyLifting_def (p : E → X) :
    HasContinuousHomotopyLifting p =
      (∃ hp : Continuous p, ∀ e : E, IsHomeomorph (BasedHomotopy.map (y₀ := e) ⟨p, hp⟩)) := by rfl

@[grind =] theorem hasContinuousHomotopyLifting_iff {p : E → X} :
    HasContinuousHomotopyLifting p ↔
      ∃ hp : Continuous p, ∀ e : E, IsHomeomorph (BasedHomotopy.map (y₀ := e) ⟨p, hp⟩) := by rfl

theorem HasContinuousHomotopyLifting.continuous {p : E → X} (h : HasContinuousHomotopyLifting p) :
    Continuous p := h.1

/-- A map `p : E → X` is a *semicovering map* (in the sense of Brazas) if it is a local
homeomorphism with continuous path lifting and continuous homotopy lifting. -/
def IsSemicoveringMap (p : E → X) : Prop :=
  IsLocalHomeomorph p ∧ HasContinuousPathLifting p ∧ HasContinuousHomotopyLifting p

theorem isSemicoveringMap_def (p : E → X) :
    IsSemicoveringMap p =
      (IsLocalHomeomorph p ∧ HasContinuousPathLifting p ∧ HasContinuousHomotopyLifting p) := by rfl

theorem isSemicoveringMap_iff_def {p : E → X} :
    IsSemicoveringMap p ↔
      IsLocalHomeomorph p ∧ HasContinuousPathLifting p ∧ HasContinuousHomotopyLifting p := by rfl

end
end Topology

/-! ### Part 3: Uniqueness, Parameterized Homotopy Lifting, and Semicovering Characterization -/

section
/-- If `p : E → X` is locally injective out of a Hausdorff space `E` and `Y` is preconnected, any
two continuous maps `f₁, f₂ : Y → E` with `p ∘ f₁ = p ∘ f₂` agreeing at `y₀ : Y` are equal. -/
theorem IsLocallyInjective.eq_of_comp_eq {E X Y : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace Y] [PreconnectedSpace Y] {p : E → X} {f₁ f₂ : Y → E}
    (hp : IsLocallyInjective p) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (he : p ∘ f₁ = p ∘ f₂) (y₀ : Y) (hy₀ : f₁ y₀ = f₂ y₀) : f₁ = f₂ :=
  (T2Space.isSeparatedMap p).eq_of_comp_eq hp hf₁ hf₂ he y₀ hy₀

/-- If `p : E → X` is a local homeomorphism from a Hausdorff space `E` and `Y` is preconnected,
any two continuous maps `f₁, f₂ : Y → E` with `p ∘ f₁ = p ∘ f₂` agreeing at `y₀ : Y` are equal. -/
theorem IsLocalHomeomorph.eq_of_comp_eq {E X Y : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace X] [TopologicalSpace Y] [PreconnectedSpace Y] {p : E → X} {f₁ f₂ : Y → E}
    (hp : IsLocalHomeomorph p) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (he : p ∘ f₁ = p ∘ f₂) (y₀ : Y) (hy₀ : f₁ y₀ = f₂ y₀) : f₁ = f₂ :=
  IsLocallyInjective.eq_of_comp_eq hp.isLocallyInjective hf₁ hf₂ he y₀ hy₀

/-- Every local homeomorphism out of a Hausdorff space satisfies
`PaperLib.Topology.HasUniquePathLiftingProperty`. -/
theorem IsLocalHomeomorph.hasUniquePathLiftingProperty {E X : Type*} [TopologicalSpace E]
    [T2Space E] [TopologicalSpace X] {p : E → X} (hp : IsLocalHomeomorph p) :
    Topology.HasUniquePathLiftingProperty p := fun γ₁ γ₂ he h0 ↦
  DFunLike.coe_injective
    (IsLocalHomeomorph.eq_of_comp_eq hp γ₁.continuous γ₂.continuous he 0 h0)

end
section
variable {E X A : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace A]
  {p : E → X}

/-- If `p : E → X` is a local homeomorphism with `PaperLib.Topology.HasUniquePathLiftingProperty`
(requiring no separation assumptions), then any lift `G : I × A → E` of `H : C(I × A, X)` whose
initial slice `a ↦ G (0, a)` and fiberwise paths `t ↦ G (t, a)` are continuous is jointly
continuous. -/
theorem IsLocalHomeomorph.continuous_lift_of_hasUniquePathLiftingProperty
    (hp : IsLocalHomeomorph p) (huniq : Topology.HasUniquePathLiftingProperty p)
    {H : C(I × A, X)} {G : I × A → E} (hG : p ∘ G = H)
    (hG0 : Continuous fun a ↦ G (0, a)) (hGt : ∀ a, Continuous fun t ↦ G (t, a)) :
    Continuous G := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, a⟩
  obtain ⟨N, haN, g', cont_g', g'_lifts, g'_0, -⟩ := hp.exists_lift_nhds hG hG0 a (hGt a)
  refine (cont_g'.congr fun ⟨s, a'⟩ ⟨_, ha'⟩ ↦ ?_).continuousAt (prod_mem_nhds univ_mem haN)
  let γ₁ : C(I, E) := ⟨fun u ↦ g' (u, a'), cont_g'.comp_continuous (.prodMk_left a')
    fun _ ↦ ⟨trivial, ha'⟩⟩
  let γ₂ : C(I, E) := ⟨fun u ↦ G (u, a'), hGt a'⟩
  have hγ : γ₁ = γ₂ := huniq
    (funext fun u ↦ congrFun (g'_lifts.trans hG.symm) (u, a')) (g'_0 a')
  exact (DFunLike.congr_fun hγ s).symm

/-- Parameterized homotopy lifting for local homeomorphisms with `HasPathLiftingProperty` and
`PaperLib.Topology.HasUniquePathLiftingProperty`, with no separation assumptions on `E` or `X`. -/
theorem IsLocalHomeomorph.existsUnique_homotopy_lift (hp : IsLocalHomeomorph p)
    (hpath : HasPathLiftingProperty p) (huniq : Topology.HasUniquePathLiftingProperty p)
    (f : C(A, E)) (H : C(I × A, X)) (hH0 : ∀ a, H (0, a) = p (f a)) :
    ∃! G : C(I × A, E), p ∘ G = H ∧ ∀ a, G (0, a) = f a := by
  have hex : ∀ a : A, ∃ Γ : C(I, E),
      p ∘ Γ = H.comp ((ContinuousMap.id I).prodMk (.const I a)) ∧ Γ 0 = f a := fun a ↦
    Topology.hasPathLiftingProperty_iff_continuousMap.mp hpath
      (H.comp ((ContinuousMap.id I).prodMk (.const I a))) (f a) (hH0 a).symm
  choose Γ hΓ_lifts hΓ_0 using hex
  let g : I × A → E := fun ta ↦ Γ ta.2 ta.1
  have hg_lifts : p ∘ g = H := funext fun ⟨t, a⟩ ↦ congrFun (hΓ_lifts a) t
  have hg_0 : Continuous fun a ↦ g (0, a) := by simpa only [g, hΓ_0] using f.continuous
  have hg_cont : Continuous g :=
    IsLocalHomeomorph.continuous_lift_of_hasUniquePathLiftingProperty hp huniq
      hg_lifts hg_0 fun a ↦ (Γ a).continuous
  refine ⟨⟨g, hg_cont⟩, ⟨hg_lifts, fun a ↦ hΓ_0 a⟩, fun G' ⟨hG'H, hG'0⟩ ↦ ?_⟩
  ext ⟨t, a⟩
  let γ₁ : C(I, E) := G'.comp ((ContinuousMap.id I).prodMk (.const I a))
  have hγ : γ₁ = Γ a := huniq
    (funext fun u ↦ (congrFun hG'H (u, a)).trans (congrFun (hΓ_lifts a) u).symm)
    ((hG'0 a).trans (hΓ_0 a).symm)
  exact DFunLike.congr_fun hγ t

private theorem existsUnique_swapped_lift (hp : IsLocalHomeomorph p)
    (hpath : HasPathLiftingProperty p) (huniq : Topology.HasUniquePathLiftingProperty p)
    (e : E) (F : C(I × I, X)) (hF0 : ∀ s, F (s, 0) = p e) :
    ∃! G : C(I × I, E), p ∘ G = F ∧ ∀ s, G (s, 0) = e := by
  obtain ⟨G, ⟨hGF, hG0⟩, hGuniq⟩ :=
    IsLocalHomeomorph.existsUnique_homotopy_lift hp hpath huniq (.const I e)
      (F.comp ContinuousMap.prodSwap) hF0
  refine ⟨G.comp ContinuousMap.prodSwap,
    ⟨funext fun ⟨s, t⟩ ↦ congrFun hGF (t, s), fun s ↦ hG0 s⟩, fun G' ⟨hG'F, hG'0⟩ ↦ ?_⟩
  have hswap : G'.comp ContinuousMap.prodSwap = G :=
    hGuniq (G'.comp ContinuousMap.prodSwap) ⟨funext fun ⟨t, s⟩ ↦ congrFun hG'F (s, t), hG'0⟩
  ext ⟨s, t⟩
  exact DFunLike.congr_fun hswap (t, s)

end
section
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- For a local homeomorphism `p : E → X` with `HasPathLiftingProperty` and
`PaperLib.Topology.HasUniquePathLiftingProperty`, pushforward of based paths is a homeomorphism
`BasedPath e ≃ₜ BasedPath (p e)` at every `e : E`. -/
noncomputable def BasedPath.liftHomeomorph (hp : IsLocalHomeomorph p)
    (hpath : HasPathLiftingProperty p) (huniq : Topology.HasUniquePathLiftingProperty p) (e : E) :
    _root_.BasedPath e ≃ₜ _root_.BasedPath (p e) where
  toFun := _root_.BasedPath.map (x₀ := e) ⟨p, hp.continuous⟩
  invFun γ := (Topology.hasPathLiftingProperty_iff_basedPath.mp hpath e γ).choose
  left_inv α := by
    set Γ := (Topology.hasPathLiftingProperty_iff_basedPath.mp hpath e
      (_root_.BasedPath.map ⟨p, hp.continuous⟩ α)).choose
    have hΓ := (Topology.hasPathLiftingProperty_iff_basedPath.mp hpath e
      (_root_.BasedPath.map ⟨p, hp.continuous⟩ α)).choose_spec
    refine Subtype.ext (huniq (funext fun t ↦ ?_) (Γ.source.trans α.source.symm))
    have ht := hΓ t; rw [_root_.BasedPath.map_apply] at ht; exact ht
  right_inv γ := _root_.BasedPath.ext fun t ↦ by
    rw [_root_.BasedPath.map_apply]
    exact (Topology.hasPathLiftingProperty_iff_basedPath.mp hpath e γ).choose_spec t
  continuous_toFun := (_root_.BasedPath.map (x₀ := e) ⟨p, hp.continuous⟩).continuous
  continuous_invFun := _root_.BasedPath.continuous_iff.mpr <| by
    let L : _root_.BasedPath (p e) → _root_.BasedPath e :=
      fun γ ↦ (Topology.hasPathLiftingProperty_iff_basedPath.mp hpath e γ).choose
    let H : C(I × _root_.BasedPath (p e), X) :=
      ⟨fun q ↦ q.2 q.1, continuous_eval.comp continuous_swap⟩
    have hspec := fun γ ↦ (Topology.hasPathLiftingProperty_iff_basedPath.mp hpath e γ).choose_spec
    have hG : Continuous (fun q : I × _root_.BasedPath (p e) ↦ L q.2 q.1) :=
      IsLocalHomeomorph.continuous_lift_of_hasUniquePathLiftingProperty hp (H := H) huniq
        (funext fun ⟨t, γ⟩ ↦ hspec γ t)
        (by simpa only [_root_.BasedPath.source] using continuous_const)
        (fun γ ↦ (L γ).1.continuous)
    exact hG.comp continuous_swap

@[simp, grind =] theorem BasedPath.liftHomeomorph_apply (hp : IsLocalHomeomorph p)
    (hpath : HasPathLiftingProperty p) (huniq : Topology.HasUniquePathLiftingProperty p) (e : E)
    (α : _root_.BasedPath e) :
    BasedPath.liftHomeomorph hp hpath huniq e α =
      _root_.BasedPath.map (x₀ := e) ⟨p, hp.continuous⟩ α := by rfl

/-- Evaluating `p` along the inverse of `PaperLib.BasedPath.liftHomeomorph` recovers the base
path. -/
theorem BasedPath.proj_liftHomeomorph_symm_apply (hp : IsLocalHomeomorph p)
    (hpath : HasPathLiftingProperty p) (huniq : Topology.HasUniquePathLiftingProperty p) (e : E)
    (γ : _root_.BasedPath (p e)) (t : I) :
    p ((BasedPath.liftHomeomorph hp hpath huniq e).symm γ t) = γ t :=
  (Topology.hasPathLiftingProperty_iff_basedPath.mp hpath e γ).choose_spec t

namespace Topology

/-- For a local homeomorphism `p : E → X` with `HasPathLiftingProperty` and
`HasUniquePathLiftingProperty`, pushforward of based homotopies is a homeomorphism
`BasedHomotopy e ≃ₜ BasedHomotopy (p e)` at every `e : E`. -/
noncomputable def BasedHomotopy.liftHomeomorph (hp : IsLocalHomeomorph p)
    (hpath : HasPathLiftingProperty p) (huniq : HasUniquePathLiftingProperty p) (e : E) :
    BasedHomotopy e ≃ₜ BasedHomotopy (p e) where
  toFun := BasedHomotopy.map (y₀ := e) ⟨p, hp.continuous⟩
  invFun ψ :=
    let hsq := existsUnique_swapped_lift hp hpath huniq e ψ.toContinuousMap ψ.apply_zero_right
    BasedHomotopy.mk hsq.choose hsq.choose_spec.1.2 fun s ↦ by
      set Ψ := hsq.choose
      have hΨ : p ∘ Ψ = ψ.toContinuousMap := hsq.choose_spec.1.1
      let γ₁ : C(I, E) := Ψ.comp ((ContinuousMap.id I).prodMk (.const I 1))
      let γ₂ : C(I, E) := .const I (Ψ (0, 1))
      have hγ : γ₁ = γ₂ := huniq (funext fun u ↦ (congrFun hΨ (u, 1)).trans
        ((ψ.apply_one_right u).trans (congrFun hΨ (0, 1)).symm)) rfl
      exact DFunLike.congr_fun hγ s
  left_inv φ := by
    let hsq := existsUnique_swapped_lift hp hpath huniq e
      (BasedHomotopy.map (y₀ := e) ⟨p, hp.continuous⟩ φ).toContinuousMap
      (BasedHomotopy.map (y₀ := e) ⟨p, hp.continuous⟩ φ).apply_zero_right
    have heq : hsq.choose = φ.toContinuousMap :=
      (hsq.choose_spec.2 φ.toContinuousMap ⟨rfl, φ.apply_zero_right⟩).symm
    exact BasedHomotopy.ext fun q ↦ DFunLike.congr_fun heq q
  right_inv ψ := BasedHomotopy.ext fun q ↦ congrFun
    (existsUnique_swapped_lift hp hpath huniq e ψ.toContinuousMap
      ψ.apply_zero_right).choose_spec.1.1 q
  continuous_toFun := (BasedHomotopy.map (y₀ := e) ⟨p, hp.continuous⟩).continuous
  continuous_invFun := BasedHomotopy.continuous_iff.mpr <| by
    let L : BasedHomotopy (p e) → C(I × I, E) := fun ψ ↦
      (existsUnique_swapped_lift hp hpath huniq e ψ.toContinuousMap ψ.apply_zero_right).choose
    have hL_lifts : ∀ (ψ : BasedHomotopy (p e)) (q : I × I), p (L ψ q) = ψ q := fun ψ q ↦
      congrFun (existsUnique_swapped_lift hp hpath huniq e ψ.toContinuousMap
        ψ.apply_zero_right).choose_spec.1.1 q
    have hL_zero : ∀ (ψ : BasedHomotopy (p e)) (s : I), L ψ (s, 0) = e := fun ψ s ↦
      (existsUnique_swapped_lift hp hpath huniq e ψ.toContinuousMap
        ψ.apply_zero_right).choose_spec.1.2 s
    let H : C(I × (BasedHomotopy (p e) × I), X) := ⟨fun q ↦ q.2.1 (q.2.2, q.1),
      continuous_eval.comp (continuous_snd.fst.prodMk (continuous_snd.snd.prodMk continuous_fst))⟩
    have hG : Continuous (fun q : I × (BasedHomotopy (p e) × I) ↦ L q.2.1 (q.2.2, q.1)) :=
      IsLocalHomeomorph.continuous_lift_of_hasUniquePathLiftingProperty hp (H := H) huniq
        (funext fun ⟨t, ψ, s⟩ ↦ hL_lifts ψ (s, t))
        (by simpa only [hL_zero] using continuous_const)
        (fun ⟨ψ, s⟩ ↦ (L ψ).continuous.comp (.prodMk_right s))
    exact hG.comp (continuous_snd.snd.prodMk (continuous_fst.prodMk continuous_snd.fst))

@[simp, grind =] theorem BasedHomotopy.liftHomeomorph_apply (hp : IsLocalHomeomorph p)
    (hpath : HasPathLiftingProperty p) (huniq : HasUniquePathLiftingProperty p) (e : E)
    (φ : BasedHomotopy e) :
    BasedHomotopy.liftHomeomorph hp hpath huniq e φ =
      BasedHomotopy.map (y₀ := e) ⟨p, hp.continuous⟩ φ := by rfl

/-- Evaluating `p` along the inverse of `BasedHomotopy.liftHomeomorph` recovers the base
homotopy. -/
theorem BasedHomotopy.proj_liftHomeomorph_symm_apply (hp : IsLocalHomeomorph p)
    (hpath : HasPathLiftingProperty p) (huniq : HasUniquePathLiftingProperty p) (e : E)
    (ψ : BasedHomotopy (p e)) (q : I × I) :
    p ((BasedHomotopy.liftHomeomorph hp hpath huniq e).symm ψ q) = ψ q :=
  congrFun (existsUnique_swapped_lift hp hpath huniq e ψ.toContinuousMap
    ψ.apply_zero_right).choose_spec.1.1 q

/-- Characterization of semicovering maps: `p : E → X` is a semicovering map if and only if `p` is
a local homeomorphism with `HasPathLiftingProperty p` and `HasUniquePathLiftingProperty p`. -/
theorem isSemicoveringMap_iff :
    IsSemicoveringMap p ↔
      IsLocalHomeomorph p ∧ HasPathLiftingProperty p ∧ HasUniquePathLiftingProperty p := by
  refine ⟨fun ⟨hp, hcp, _⟩ ↦ ⟨hp, hcp.hasPathLiftingProperty, hcp.hasUniquePathLiftingProperty⟩,
    fun ⟨hp, hpath, huniq⟩ ↦
      ⟨hp, ⟨hp.continuous, fun e ↦ (BasedPath.liftHomeomorph hp hpath huniq e).isHomeomorph⟩,
        ⟨hp.continuous, fun e ↦ (BasedHomotopy.liftHomeomorph hp hpath huniq e).isHomeomorph⟩⟩⟩

namespace IsSemicoveringMap

theorem isLocalHomeomorph (h : IsSemicoveringMap p) : IsLocalHomeomorph p := h.1

protected theorem continuous (h : IsSemicoveringMap p) : Continuous p := h.1.continuous

protected theorem isOpenMap (h : IsSemicoveringMap p) : IsOpenMap p := h.1.isOpenMap

theorem hasContinuousPathLifting (h : IsSemicoveringMap p) : HasContinuousPathLifting p := h.2.1

theorem hasContinuousHomotopyLifting (h : IsSemicoveringMap p) : HasContinuousHomotopyLifting p :=
  h.2.2

theorem hasPathLiftingProperty (h : IsSemicoveringMap p) : HasPathLiftingProperty p :=
  h.2.1.hasPathLiftingProperty

theorem hasUniquePathLiftingProperty (h : IsSemicoveringMap p) : HasUniquePathLiftingProperty p :=
  h.2.1.hasUniquePathLiftingProperty

/-- Pushforward of based paths at `e` as a homeomorphism `BasedPath e ≃ₜ BasedPath (p e)` for any
semicovering map `p : E → X`. -/
noncomputable def basedPathHomeomorph (h : IsSemicoveringMap p) (e : E) :
    _root_.BasedPath e ≃ₜ _root_.BasedPath (p e) :=
  BasedPath.liftHomeomorph h.isLocalHomeomorph h.hasPathLiftingProperty
    h.hasUniquePathLiftingProperty e

@[simp, grind =] theorem basedPathHomeomorph_apply (h : IsSemicoveringMap p) (e : E)
    (α : _root_.BasedPath e) :
    h.basedPathHomeomorph e α = _root_.BasedPath.map (x₀ := e) ⟨p, h.continuous⟩ α := by rfl

theorem proj_basedPathHomeomorph_symm_apply (h : IsSemicoveringMap p) (e : E)
    (γ : _root_.BasedPath (p e)) (t : I) :
    p ((h.basedPathHomeomorph e).symm γ t) = γ t :=
  BasedPath.proj_liftHomeomorph_symm_apply h.isLocalHomeomorph h.hasPathLiftingProperty
    h.hasUniquePathLiftingProperty e γ t

/-- Pushforward of based homotopies at `e` as a homeomorphism
`BasedHomotopy e ≃ₜ BasedHomotopy (p e)` for any semicovering map `p : E → X`. -/
noncomputable def basedHomotopyHomeomorph (h : IsSemicoveringMap p) (e : E) :
    BasedHomotopy e ≃ₜ BasedHomotopy (p e) :=
  BasedHomotopy.liftHomeomorph h.isLocalHomeomorph h.hasPathLiftingProperty
    h.hasUniquePathLiftingProperty e

@[simp, grind =] theorem basedHomotopyHomeomorph_apply (h : IsSemicoveringMap p) (e : E)
    (φ : BasedHomotopy e) :
    h.basedHomotopyHomeomorph e φ = BasedHomotopy.map (y₀ := e) ⟨p, h.continuous⟩ φ := by rfl

theorem proj_basedHomotopyHomeomorph_symm_apply (h : IsSemicoveringMap p) (e : E)
    (ψ : BasedHomotopy (p e)) (q : I × I) :
    p ((h.basedHomotopyHomeomorph e).symm ψ q) = ψ q :=
  BasedHomotopy.proj_liftHomeomorph_symm_apply h.isLocalHomeomorph h.hasPathLiftingProperty
    h.hasUniquePathLiftingProperty e ψ q

/-- Every continuous path `γ : C(I, X)` with initial lift `e₀` (`p e₀ = γ 0`) lifts uniquely
through a semicovering map `p : E → X`. -/
theorem existsUnique_path_lift (h : IsSemicoveringMap p) (γ : C(I, X)) (e₀ : E)
    (he₀ : p e₀ = γ 0) : ∃! Γ : C(I, E), p ∘ Γ = γ ∧ Γ 0 = e₀ := by
  obtain ⟨Γ, hpΓ, hΓ0⟩ :=
    hasPathLiftingProperty_iff_continuousMap.mp h.hasPathLiftingProperty γ e₀ he₀
  exact ⟨Γ, ⟨hpΓ, hΓ0⟩, fun Γ' ⟨hpΓ', hΓ'0⟩ ↦
    h.hasUniquePathLiftingProperty (hpΓ'.trans hpΓ.symm) (hΓ'0.trans hΓ0.symm)⟩

/-- Every based path `γ : BasedPath (p e₀)` lifts uniquely to `BasedPath e₀` through `p`. -/
theorem existsUnique_basedPath_lift (h : IsSemicoveringMap p) (e₀ : E)
    (γ : _root_.BasedPath (p e₀)) :
    ∃! Γ : _root_.BasedPath e₀, ∀ t : I, p (Γ t) = γ t := by
  obtain ⟨Γ, hΓ⟩ := hasPathLiftingProperty_iff_basedPath.mp h.hasPathLiftingProperty e₀ γ
  exact ⟨Γ, hΓ, fun Γ' hΓ' ↦ Subtype.ext <| h.hasUniquePathLiftingProperty
    (funext fun t ↦ (hΓ' t).trans (hΓ t).symm) (Γ'.source.trans Γ.source.symm)⟩

/-- Parameterized homotopy lifting for semicovering maps. -/
theorem existsUnique_homotopy_lift {A : Type*} [TopologicalSpace A] (h : IsSemicoveringMap p)
    (f : C(A, E)) (H : C(I × A, X)) (hH0 : ∀ a, H (0, a) = p (f a)) :
    ∃! G : C(I × A, E), p ∘ G = H ∧ ∀ a, G (0, a) = f a :=
  IsLocalHomeomorph.existsUnique_homotopy_lift h.isLocalHomeomorph
    h.hasPathLiftingProperty h.hasUniquePathLiftingProperty f H hH0

end IsSemicoveringMap

end Topology

/-- Every covering map between topological spaces is a semicovering map. -/
theorem IsCoveringMap.isSemicoveringMap (hp : IsCoveringMap p) : Topology.IsSemicoveringMap p :=
  Topology.isSemicoveringMap_iff.mpr ⟨hp.isLocalHomeomorph,
    Topology.hasPathLiftingProperty_iff_continuousMap.mpr fun γ e₀ he₀ ↦
      hp.exists_path_lifts γ e₀ he₀.symm,
    fun γ₁ γ₂ he h0 ↦ DFunLike.coe_injective (hp.eq_of_comp_eq γ₁.continuous γ₂.continuous he 0 h0)⟩

/-- Every homeomorphism predicate `IsHomeomorph p` implies
`PaperLib.Topology.IsSemicoveringMap p`. -/
theorem IsHomeomorph.isSemicoveringMap (hp : IsHomeomorph p) : Topology.IsSemicoveringMap p := by
  let e := hp.homeomorph p
  refine Topology.isSemicoveringMap_iff.mpr ⟨e.isLocalHomeomorph, ?_, fun γ₁ γ₂ he _ ↦ ?_⟩
  · refine Topology.hasPathLiftingProperty_iff_continuousMap.mpr fun γ e₀ he₀ ↦
      ⟨(e.symm : C(X, E)).comp γ, funext fun t ↦ e.apply_symm_apply (γ t), ?_⟩
    change e.symm (γ 0) = e₀; rw [← he₀]; exact e.symm_apply_apply e₀
  · ext t; exact hp.injective (congrFun he t)

/-- Every bundled homeomorphism `e : E ≃ₜ X` is a semicovering map. -/
theorem Homeomorph.isSemicoveringMap (e : E ≃ₜ X) : Topology.IsSemicoveringMap e :=
  IsHomeomorph.isSemicoveringMap e.isHomeomorph

namespace Topology

/-- The identity map on any topological space is a semicovering map. -/
protected theorem IsSemicoveringMap.id : IsSemicoveringMap (id : X → X) :=
  IsHomeomorph.isSemicoveringMap IsHomeomorph.id

/-- Semicovering maps are closed under composition without finiteness assumptions on fibers. -/
protected theorem IsSemicoveringMap.comp {F : Type*} [TopologicalSpace F] {q : F → X} {p : E → F}
    (hq : IsSemicoveringMap q) (hp : IsSemicoveringMap p) : IsSemicoveringMap (q ∘ p) := by
  refine isSemicoveringMap_iff.mpr ⟨hq.isLocalHomeomorph.comp hp.isLocalHomeomorph, ?_, ?_⟩
  · refine hasPathLiftingProperty_iff_continuousMap.mpr fun γ e₀ he₀ ↦ ?_
    obtain ⟨δ, hqδ, hδ0⟩ :=
      hasPathLiftingProperty_iff_continuousMap.mp hq.hasPathLiftingProperty γ (p e₀) he₀
    obtain ⟨Γ, hpΓ, hΓ0⟩ :=
      hasPathLiftingProperty_iff_continuousMap.mp hp.hasPathLiftingProperty δ e₀ hδ0.symm
    exact ⟨Γ, by rw [Function.comp_assoc, hpΓ, hqδ], hΓ0⟩
  · intro γ₁ γ₂ he h0
    let pMap : C(E, F) := ⟨p, hp.continuous⟩
    have hmid : pMap.comp γ₁ = pMap.comp γ₂ :=
      hq.hasUniquePathLiftingProperty he (congrArg p h0)
    exact hp.hasUniquePathLiftingProperty (congrArg DFunLike.coe hmid) h0

theorem IsSemicoveringMap.comp_homeomorph {E' : Type*} [TopologicalSpace E']
    (hp : IsSemicoveringMap p) (g : E' ≃ₜ E) : IsSemicoveringMap (p ∘ g) :=
  hp.comp (Homeomorph.isSemicoveringMap g)

theorem IsSemicoveringMap.homeomorph_comp {X' : Type*} [TopologicalSpace X']
    (hp : IsSemicoveringMap p) (h : X ≃ₜ X') : IsSemicoveringMap (h ∘ p) :=
  (Homeomorph.isSemicoveringMap h).comp hp

@[simp] theorem IsSemicoveringMap.comp_homeomorph_iff {E' : Type*} [TopologicalSpace E']
    (g : E' ≃ₜ E) : IsSemicoveringMap (p ∘ g) ↔ IsSemicoveringMap p :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_homeomorph g.symm, fun h ↦ h.comp_homeomorph g⟩

@[simp] theorem IsSemicoveringMap.homeomorph_comp_iff {X' : Type*} [TopologicalSpace X']
    (h : X ≃ₜ X') : IsSemicoveringMap (h ∘ p) ↔ IsSemicoveringMap p :=
  ⟨fun h' ↦ by simpa [Function.comp_def] using h'.homeomorph_comp h.symm,
    fun h' ↦ h'.homeomorph_comp h⟩

end Topology

end
/-! ### Part 4: Concrete Witnesses on `ℝ` -/

namespace Topology

section
/-- The identity map on `ℝ` is a semicovering map. -/
theorem isSemicoveringMap_id_real : IsSemicoveringMap (id : ℝ → ℝ) := IsSemicoveringMap.id

/-- The open-interval inclusion `Ioo (0 : ℝ) 1 → ℝ` is a local homeomorphism. -/
theorem isLocalHomeomorph_val_Ioo_real : IsLocalHomeomorph (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) :=
  isOpen_Ioo.isOpenEmbedding_subtypeVal.isLocalHomeomorph

/-- The open-interval inclusion `Ioo (0 : ℝ) 1 → ℝ` satisfies `HasUniquePathLiftingProperty`. -/
theorem hasUniquePathLiftingProperty_val_Ioo_real :
    HasUniquePathLiftingProperty (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) :=
  IsLocalHomeomorph.hasUniquePathLiftingProperty isLocalHomeomorph_val_Ioo_real

/-- The open-interval inclusion `Ioo (0 : ℝ) 1 → ℝ` fails `HasPathLiftingProperty`. -/
theorem not_hasPathLiftingProperty_val_Ioo_real :
    ¬ HasPathLiftingProperty (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) := by
  intro hpath
  obtain ⟨β, hβ⟩ := hpath (fun t : ℝ ↦ 1 / 2 + t) ⟨1 / 2, by norm_num, by norm_num⟩
    (by fun_prop) (by norm_num)
  linarith [hβ.map_one, (β 1).2.2]

/-- The open-interval inclusion `Ioo (0 : ℝ) 1 → ℝ` is not a semicovering map. -/
theorem not_isSemicoveringMap_val_Ioo_real :
    ¬ IsSemicoveringMap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) := fun h ↦
  not_hasPathLiftingProperty_val_Ioo_real h.hasPathLiftingProperty

end
end Topology

end PaperLib
