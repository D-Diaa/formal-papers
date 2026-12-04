module

public import TauCeti.Topology.Homotopy.FiberHomotopyEquiv.Basic
public import TauCeti.Topology.Homotopy.HurewiczFibration.Basic

/-!
# Fiber Homotopy and the Weak Covering Homotopy Property

This module introduces fiberwise homotopy relative to a continuous map `p : C(E, B)`
(`ContinuousMap.FiberHomotopic`), the weak covering homotopy property
(`Topology.HasWeakCoveringHomotopyProperty`), and Dold / h-fibrations (`Topology.IsHFibration`),
together with their basic equivalence, composition, product, restriction, and witness APIs.

## Main declarations

* `ContinuousMap.FiberHomotopic`: fiberwise homotopy `f₀ ≃_p f₁` relative to `p : C(E, B)`,
  with `fiberHomotopic_def`, `fiberHomotopic_iff`, `fiberHomotopic_iff_exists_homotopy`,
  equivalence-relation lemmas (`refl`, `symm`, `trans`), and composition lemmas (`comp_base`,
  `precomp`, `postcomp`).
* `TauCeti.FiberHomotopyEquiv.ofFiberHomotopic`: constructor for `TauCeti.FiberHomotopyEquiv`
  from fiberwise homotopies `g ∘ f ≃_{p₁} id` and `f ∘ g ≃_{p₂} id`.
* `Topology.HasWeakCoveringHomotopyProperty`: weak covering homotopy property with respect to a
  test space `A`, with `hasWeakCoveringHomotopyProperty_iff_fiberHomotopic` and
  `hasWeakCoveringHomotopyProperty_iff_prodRight`.
* `Topology.IsHFibration`: continuity together with the weak covering homotopy property for all
  test spaces in a universe `w`, with `isHFibration_iff`, `IsHFibration.down`,
  `TauCeti.IsHurewiczFibration.isHFibration`, `Homeomorph.isHFibration`,
  `isHFibration_of_subsingleton`, `isHFibration_fst`, `IsHFibration.comp`,
  `IsHFibration.prodMap`, `IsHFibration.restrictPreimage`, `IsHFibration.comp_subtypeVal`, and
  `[Nontrivial]` witnesses on `ℝ`.
-/

@[expose] public section

open unitInterval

universe w w' u u' v v'

/-! ### Fiber homotopy relative to a continuous map -/

namespace ContinuousMap

section FiberHomotopic

variable {E : Type u} {E' : Type u'} {B : Type v} {X : Type w} {Z : Type w'}
  [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Z]

/-- Two continuous maps `f₀, f₁ : C(X, E)` are **fiber homotopic with respect to** `p : C(E, B)`
when there is a homotopy from `f₀` to `f₁` whose intermediate stages `t ↦ p ∘ F_t` all coincide
with `p ∘ f₀`. -/
def FiberHomotopic (p : C(E, B)) (f₀ f₁ : C(X, E)) : Prop :=
  f₀.HomotopicWith f₁ fun f ↦ p.comp f = p.comp f₀

/-- Definitional unfolding of `ContinuousMap.FiberHomotopic`. -/
theorem fiberHomotopic_def (p : C(E, B)) (f₀ f₁ : C(X, E)) :
    FiberHomotopic p f₀ f₁ = f₀.HomotopicWith f₁ fun f ↦ p.comp f = p.comp f₀ :=
  rfl

/-- Characterization of `ContinuousMap.FiberHomotopic` as `ContinuousMap.HomotopicWith`. -/
@[simp, grind =]
theorem fiberHomotopic_iff {p : C(E, B)} {f₀ f₁ : C(X, E)} :
    FiberHomotopic p f₀ f₁ ↔ f₀.HomotopicWith f₁ fun f ↦ p.comp f = p.comp f₀ :=
  Iff.rfl

/-- Fiber homotopy relative to `p` is equivalent to the existence of a homotopy `F` from `f₀` to
`f₁` satisfying `p (F (t, x)) = p (f₀ x)` and `p (F (t, x)) = p (f₁ x)` for all `x` and `t`. -/
theorem fiberHomotopic_iff_exists_homotopy {p : C(E, B)} {f₀ f₁ : C(X, E)} :
    FiberHomotopic p f₀ f₁ ↔
      ∃ F : f₀.Homotopy f₁, ∀ x t, p (F (t, x)) = p (f₀ x) ∧ p (F (t, x)) = p (f₁ x) := by
  constructor
  · rintro ⟨F⟩
    refine ⟨F.toHomotopy, fun x t ↦ ?_⟩
    have h0 : p (F (t, x)) = p (f₀ x) := congr($(F.prop' t) x)
    have h1 : p (F (1, x)) = p (f₀ x) := congr($(F.prop' 1) x)
    rw [F.apply_one] at h1
    exact ⟨h0, h0.trans h1.symm⟩
  · rintro ⟨F, hF⟩
    exact ⟨{
      toHomotopy := F
      prop' := fun t ↦ ContinuousMap.ext fun x ↦ (hF x t).1 }⟩

namespace FiberHomotopic

/-- Maps that are fiber homotopic with respect to `p` have equal compositions with `p`. -/
theorem comp_eq {p : C(E, B)} {f₀ f₁ : C(X, E)} (h : FiberHomotopic p f₀ f₁) :
    p.comp f₀ = p.comp f₁ := by
  obtain ⟨F⟩ := h
  ext x
  simpa using DFunLike.congr_fun (F.prop' 1).symm x

/-- Maps that are fiber homotopic with respect to `p` agree pointwise after applying `p`. -/
theorem apply_eq {p : C(E, B)} {f₀ f₁ : C(X, E)} (h : FiberHomotopic p f₀ f₁) (x : X) :
    p (f₀ x) = p (f₁ x) :=
  DFunLike.congr_fun h.comp_eq x

/-- Reflexivity of fiber homotopy. -/
@[refl]
theorem refl (p : C(E, B)) (f : C(X, E)) : FiberHomotopic p f f :=
  HomotopicWith.refl f rfl

/-- Symmetry of fiber homotopy. -/
@[symm]
theorem symm {p : C(E, B)} {f₀ f₁ : C(X, E)} (h : FiberHomotopic p f₀ f₁) :
    FiberHomotopic p f₁ f₀ := by
  obtain ⟨F, hF⟩ := fiberHomotopic_iff_exists_homotopy.1 h
  exact fiberHomotopic_iff_exists_homotopy.2
    ⟨F.symm, fun x t ↦ ⟨(hF x (σ t)).2, (hF x (σ t)).1⟩⟩

/-- Transitivity of fiber homotopy. -/
@[trans]
theorem trans {p : C(E, B)} {f₀ f₁ f₂ : C(X, E)}
    (h₀₁ : FiberHomotopic p f₀ f₁) (h₁₂ : FiberHomotopic p f₁ f₂) :
    FiberHomotopic p f₀ f₂ := by
  have hcomp : p.comp f₁ = p.comp f₀ := h₀₁.comp_eq.symm
  have h₀₁' : f₀.HomotopicWith f₁ fun f ↦ p.comp f = p.comp f₀ := fiberHomotopic_iff.1 h₀₁
  have h₁₂' : f₁.HomotopicWith f₂ fun f ↦ p.comp f = p.comp f₀ := by
    simpa [hcomp] using fiberHomotopic_iff.1 h₁₂
  exact fiberHomotopic_iff.2 (ContinuousMap.HomotopicWith.trans h₀₁' h₁₂')

/-- Fiber homotopy with respect to `p : C(E, B)` is an equivalence relation on `C(X, E)`. -/
theorem equivalence (p : C(E, B)) : Equivalence (FiberHomotopic (X := X) p) :=
  ⟨refl p, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- If `f₀` and `f₁` are fiber homotopic with respect to `p' : C(E', E)`, then they are fiber
homotopic with respect to `p.comp p'`. -/
theorem comp_base (p : C(E, B)) {p' : C(E', E)} {f₀ f₁ : C(X, E')}
    (h : FiberHomotopic p' f₀ f₁) : FiberHomotopic (p.comp p') f₀ f₁ := by
  obtain ⟨F⟩ := h
  refine ⟨{
    toHomotopy := F.toHomotopy
    prop' := fun t ↦ by
      rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, F.prop' t] }⟩

/-- Precomposition preserves fiber homotopy: if `f ≃_p g`, then `f ∘ h ≃_p g ∘ h`. -/
theorem precomp {p : C(E, B)} {f g : C(X, E)} (h : FiberHomotopic p f g) (k : C(Z, X)) :
    FiberHomotopic p (f.comp k) (g.comp k) := by
  obtain ⟨F⟩ := h
  refine ⟨{
    toHomotopy := F.toHomotopy.compContinuousMap k
    prop' := fun t ↦ ContinuousMap.ext fun z ↦ DFunLike.congr_fun (F.prop' t) (k z) }⟩

/-- Postcomposition descends fiber homotopy: if `f ≃_{p ∘ p'} g`, then `p' ∘ f ≃_p p' ∘ g`. -/
theorem postcomp {p : C(E, B)} {p' : C(E', E)} {f g : C(X, E')}
    (h : FiberHomotopic (p.comp p') f g) : FiberHomotopic p (p'.comp f) (p'.comp g) := by
  obtain ⟨F⟩ := h
  refine ⟨{
    toFun := fun z ↦ p' (F z)
    continuous_toFun := p'.continuous.comp F.continuous
    map_zero_left := fun x ↦ congrArg p' (F.apply_zero x)
    map_one_left := fun x ↦ congrArg p' (F.apply_one x)
    prop' := fun t ↦ ContinuousMap.ext fun x ↦ by
      simpa [ContinuousMap.comp_apply] using DFunLike.congr_fun (F.prop' t) x }⟩

/-- Forgetting the fiber condition, fiber-homotopic maps are ordinary homotopic. -/
theorem homotopic {p : C(E, B)} {f₀ f₁ : C(X, E)} (h : FiberHomotopic p f₀ f₁) :
    f₀.Homotopic f₁ := by
  obtain ⟨F⟩ := h
  exact ⟨F.toHomotopy⟩

/-- Pairing two fiber homotopies gives a fiber homotopy with respect to `p₁.prodMap p₂`. -/
theorem prodMk {E₁ B₁ E₂ B₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace B₁]
    [TopologicalSpace E₂] [TopologicalSpace B₂] {p₁ : C(E₁, B₁)} {p₂ : C(E₂, B₂)}
    {f₀ f₁ : C(X, E₁)} {g₀ g₁ : C(X, E₂)}
    (hf : FiberHomotopic p₁ f₀ f₁) (hg : FiberHomotopic p₂ g₀ g₁) :
    FiberHomotopic (p₁.prodMap p₂) (f₀.prodMk g₀) (f₁.prodMk g₁) := by
  obtain ⟨F, hF⟩ := fiberHomotopic_iff_exists_homotopy.1 hf
  obtain ⟨G, hG⟩ := fiberHomotopic_iff_exists_homotopy.1 hg
  refine fiberHomotopic_iff_exists_homotopy.2 ⟨{
    toFun := fun q ↦ (F q, G q)
    continuous_toFun := F.continuous.prodMk G.continuous
    map_zero_left := fun x ↦ Prod.ext (F.apply_zero x) (G.apply_zero x)
    map_one_left := fun x ↦ Prod.ext (F.apply_one x) (G.apply_one x) }, fun x t ↦ ?_⟩
  exact ⟨Prod.ext (hF x t).1 (hG x t).1, Prod.ext (hF x t).2 (hG x t).2⟩

end FiberHomotopic

end FiberHomotopic

end ContinuousMap

section FiberEquivBridge

variable {E₁ : Type u} {E₂ : Type u'} {B : Type v}
  [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace B]

/-- Construct a `TauCeti.FiberHomotopyEquiv p₁ p₂` from fiber-preserving maps and fiber homotopies
`g ∘ f ≃_{p₁} id` and `f ∘ g ≃_{p₂} id`. -/
def TauCeti.FiberHomotopyEquiv.ofFiberHomotopic {p₁ : C(E₁, B)} {p₂ : C(E₂, B)}
    (f : C(E₁, E₂)) (g : C(E₂, E₁)) (hf : p₂.comp f = p₁) (hg : p₁.comp g = p₂)
    (hleft : p₁.FiberHomotopic (g.comp f) (.id E₁))
    (hright : p₂.FiberHomotopic (f.comp g) (.id E₂)) :
    TauCeti.FiberHomotopyEquiv p₁ p₂ where
  toFun := f
  invFun := g
  comp_toFun := hf
  comp_invFun := hg
  left_inv := by
    have hcomp : p₁.comp (g.comp f) = p₁ := by
      rw [← ContinuousMap.comp_assoc, hg, hf]
    simpa [ContinuousMap.fiberHomotopic_iff, hcomp] using hleft
  right_inv := by
    have hcomp : p₂.comp (f.comp g) = p₂ := by
      rw [← ContinuousMap.comp_assoc, hf, hg]
    simpa [ContinuousMap.fiberHomotopic_iff, hcomp] using hright

/-- The left homotopy inverse relation of a `TauCeti.FiberHomotopyEquiv` is a fiber homotopy. -/
theorem TauCeti.FiberHomotopyEquiv.left_inv_fiberHomotopic {p₁ : C(E₁, B)} {p₂ : C(E₂, B)}
    (Φ : TauCeti.FiberHomotopyEquiv p₁ p₂) :
    p₁.FiberHomotopic (Φ.invFun.comp Φ.toFun) (.id E₁) := by
  have hcomp : p₁.comp (Φ.invFun.comp Φ.toFun) = p₁ := by
    rw [← ContinuousMap.comp_assoc, Φ.comp_invFun, Φ.comp_toFun]
  simpa [ContinuousMap.fiberHomotopic_iff, hcomp] using Φ.left_inv

/-- The right homotopy inverse relation of a `TauCeti.FiberHomotopyEquiv` is a fiber homotopy. -/
theorem TauCeti.FiberHomotopyEquiv.right_inv_fiberHomotopic {p₁ : C(E₁, B)} {p₂ : C(E₂, B)}
    (Φ : TauCeti.FiberHomotopyEquiv p₁ p₂) :
    p₂.FiberHomotopic (Φ.toFun.comp Φ.invFun) (.id E₂) := by
  have hcomp : p₂.comp (Φ.toFun.comp Φ.invFun) = p₂ := by
    rw [← ContinuousMap.comp_assoc, Φ.comp_toFun, Φ.comp_invFun]
  simpa [ContinuousMap.fiberHomotopic_iff, hcomp] using Φ.right_inv

end FiberEquivBridge

/-! ### Weak covering homotopy property and h-fibrations -/

namespace Topology

section WeakCoveringHomotopy

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

/-- A map `p : E → B` has the **weak covering homotopy property** (`wchp`) with respect to a test
space `A` if every homotopy `H : I × A → B` with initial lift `f : A → E` lifts to a homotopy
`G : I × A → E` whose initial slice `G(0, ·)` is fiber homotopic to `f` with respect to `p`. -/
def HasWeakCoveringHomotopyProperty (p : E → B) (A : Type w)
    [TopologicalSpace A] : Prop :=
  ∀ (f : C(A, E)) (H : C(I × A, B)), (∀ a, H (0, a) = p (f a)) →
    ∃ (G : C(I × A, E))
      (K : ContinuousMap.Homotopy (⟨fun a ↦ G (0, a), by fun_prop⟩ : C(A, E)) f),
      p ∘ G = H ∧ ∀ a t, p (K (t, a)) = p (G (0, a)) ∧ p (K (t, a)) = p (f a)

/-- Definitional unfolding of `Topology.HasWeakCoveringHomotopyProperty`. -/
theorem hasWeakCoveringHomotopyProperty_def (p : E → B) (A : Type w) [TopologicalSpace A] :
    HasWeakCoveringHomotopyProperty p A =
      (∀ (f : C(A, E)) (H : C(I × A, B)), (∀ a, H (0, a) = p (f a)) →
        ∃ (G : C(I × A, E))
          (K : ContinuousMap.Homotopy (⟨fun a ↦ G (0, a), by fun_prop⟩ : C(A, E)) f),
          p ∘ G = H ∧ ∀ a t, p (K (t, a)) = p (G (0, a)) ∧ p (K (t, a)) = p (f a)) :=
  rfl

/-- Every map with the homotopy lifting property with respect to `A` has the weak covering
homotopy property with respect to `A`. -/
theorem HasWeakCoveringHomotopyProperty.of_hasHomotopyLiftingProperty {A : Type w}
    [TopologicalSpace A] (h : TauCeti.HasHomotopyLiftingProperty p A) :
    HasWeakCoveringHomotopyProperty p A := by
  intro f H hH
  obtain ⟨G, hG, hG₀⟩ := h f H hH
  have hG₀' : (⟨fun a ↦ G (0, a), by fun_prop⟩ : C(A, E)) = f :=
    ContinuousMap.ext hG₀
  refine ⟨G, (ContinuousMap.Homotopy.refl f).cast hG₀'.symm rfl, hG, fun a t ↦ ?_⟩
  simp [hG₀ a]

/-- The projection `B × F → B` has the weak covering homotopy property with respect to every space.
-/
theorem hasWeakCoveringHomotopyProperty_fst (F : Type*) [TopologicalSpace F] (A : Type w)
    [TopologicalSpace A] : HasWeakCoveringHomotopyProperty (Prod.fst : B × F → B) A :=
  .of_hasHomotopyLiftingProperty (TauCeti.hasHomotopyLiftingProperty_fst F A)

/-- A map to a subsingleton space has the weak covering homotopy property with respect to every
space. -/
theorem hasWeakCoveringHomotopyProperty_of_subsingleton [Subsingleton B] (A : Type w)
    [TopologicalSpace A] : HasWeakCoveringHomotopyProperty p A :=
  .of_hasHomotopyLiftingProperty (TauCeti.hasHomotopyLiftingProperty_of_subsingleton A)

private theorem homeomorph_hasWeakCoveringHomotopyProperty (e : E ≃ₜ B) (A : Type w)
    [TopologicalSpace A] : HasWeakCoveringHomotopyProperty e A :=
  .of_hasHomotopyLiftingProperty (e.hasHomotopyLiftingProperty A)

section WithTestSpace

variable {A : Type w} [TopologicalSpace A] {A' : Type w'} [TopologicalSpace A']

/-- Characterization of `HasWeakCoveringHomotopyProperty` for a continuous map in terms of
`ContinuousMap.FiberHomotopic`. -/
theorem hasWeakCoveringHomotopyProperty_iff_fiberHomotopic (p : C(E, B)) :
    HasWeakCoveringHomotopyProperty p A ↔
      ∀ (f : C(A, E)) (H : C(I × A, B)), (∀ a, H (0, a) = p (f a)) →
        ∃ G : C(I × A, E), p ∘ G = H ∧
          ContinuousMap.FiberHomotopic p ⟨fun a ↦ G (0, a), by fun_prop⟩ f := by
  constructor
  · intro hp f H hH
    obtain ⟨G, K, hG, hK⟩ := hp f H hH
    exact ⟨G, hG, ContinuousMap.fiberHomotopic_iff_exists_homotopy.2 ⟨K, hK⟩⟩
  · intro hp f H hH
    obtain ⟨G, hG, hfib⟩ := hp f H hH
    obtain ⟨K, hK⟩ := ContinuousMap.fiberHomotopic_iff_exists_homotopy.1 hfib
    exact ⟨G, K, hG, hK⟩

/-- Characterization of `HasWeakCoveringHomotopyProperty` using homotopies `A × I → B`
parametrized with `I` on the right (`J₀(a) = (a, 0)`). -/
theorem hasWeakCoveringHomotopyProperty_iff_prodRight (p : C(E, B)) :
    HasWeakCoveringHomotopyProperty p A ↔
      ∀ (f : C(A, E)) (H : C(A × I, B)), (∀ a, H (a, 0) = p (f a)) →
        ∃ G : C(A × I, E), p ∘ G = H ∧
          ContinuousMap.FiberHomotopic p ⟨fun a ↦ G (a, 0), by fun_prop⟩ f := by
  rw [hasWeakCoveringHomotopyProperty_iff_fiberHomotopic]
  constructor
  · intro h f H hH
    obtain ⟨G, hG, hfib⟩ := h f (H.comp ContinuousMap.prodSwap) hH
    refine ⟨G.comp ContinuousMap.prodSwap, ?_, hfib⟩
    ext ⟨a, t⟩
    exact congrFun hG (t, a)
  · intro h f H hH
    obtain ⟨G, hG, hfib⟩ := h f (H.comp ContinuousMap.prodSwap) hH
    refine ⟨G.comp ContinuousMap.prodSwap, ?_, hfib⟩
    ext ⟨t, a⟩
    exact congrFun hG (a, t)

/-- The weak covering homotopy property is closed under composition. -/
theorem HasWeakCoveringHomotopyProperty.comp {C : Type*} [TopologicalSpace C] {q : B → C}
    (hq : HasWeakCoveringHomotopyProperty q A) (hp : HasWeakCoveringHomotopyProperty p A)
    (hpc : Continuous p) (hqc : Continuous q) :
    HasWeakCoveringHomotopyProperty (q ∘ p) A := by
  let pC : C(E, B) := ⟨p, hpc⟩
  let qC : C(B, C) := ⟨q, hqc⟩
  change HasWeakCoveringHomotopyProperty (qC.comp pC) A
  rw [hasWeakCoveringHomotopyProperty_iff_fiberHomotopic (qC.comp pC)]
  intro f H hH
  obtain ⟨G₁, hG₁, hK₁⟩ :=
    (hasWeakCoveringHomotopyProperty_iff_fiberHomotopic qC).1 hq (pC.comp f) H hH
  obtain ⟨K₁, hK₁prop⟩ := ContinuousMap.fiberHomotopic_iff_exists_homotopy.1 hK₁
  let K₁rev : C(I × A, B) := ⟨fun z ↦ K₁ (σ z.1, z.2), by fun_prop⟩
  have hK₁rev0 : ∀ a, K₁rev (0, a) = p (f a) := fun a ↦ by
    simp [K₁rev, pC]
  obtain ⟨G₂', hG₂', hK₂'⟩ :=
    (hasWeakCoveringHomotopyProperty_iff_fiberHomotopic pC).1 hp f K₁rev hK₁rev0
  let g₂'₁ : C(A, E) := ⟨fun a ↦ G₂' (1, a), by fun_prop⟩
  have hG₂'1 : ∀ a, G₁ (0, a) = p (g₂'₁ a) := fun a ↦ by
    have := congrFun hG₂' (1, a)
    simpa [K₁rev, g₂'₁, pC] using this.symm
  obtain ⟨G₃, hG₃, hK₃⟩ :=
    (hasWeakCoveringHomotopyProperty_iff_fiberHomotopic pC).1 hp g₂'₁ G₁ hG₂'1
  refine ⟨G₃, by rw [ContinuousMap.coe_comp, Function.comp_assoc, hG₃, hG₁], ?_⟩
  let g₃0 : C(A, E) := ⟨fun a ↦ G₃ (0, a), by fun_prop⟩
  let g₂'0 : C(A, E) := ⟨fun a ↦ G₂' (0, a), by fun_prop⟩
  have h1 : (qC.comp pC).FiberHomotopic g₃0 g₂'₁ := hK₃.comp_base qC
  have h2 : (qC.comp pC).FiberHomotopic g₂'₁ g₂'0 := by
    refine ContinuousMap.fiberHomotopic_iff_exists_homotopy.2 ⟨{
      toFun := fun z ↦ G₂' (σ z.1, z.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun a ↦ by simp [g₂'₁]
      map_one_left := fun a ↦ by simp [g₂'0] }, fun a t ↦ ?_⟩
    have hpt : p (G₂' (σ t, a)) = K₁rev (σ t, a) := congrFun hG₂' (σ t, a)
    have hpt0 : p (G₂' (0, a)) = K₁rev (0, a) := congrFun hG₂' (0, a)
    have hpt1 : p (G₂' (1, a)) = K₁rev (1, a) := congrFun hG₂' (1, a)
    have hk : ∀ s, q (K₁ (s, a)) = q (p (f a)) := fun s ↦ (hK₁prop a s).2
    refine ⟨?_, ?_⟩
    · change q (p (G₂' (σ t, a))) = q (p (G₂' (1, a)))
      rw [hpt, hpt1]
      exact (hk (σ (σ t))).trans (hk (σ 1)).symm
    · change q (p (G₂' (σ t, a))) = q (p (G₂' (0, a)))
      rw [hpt, hpt0]
      exact (hk (σ (σ t))).trans (hk (σ 0)).symm
  have h3 : (qC.comp pC).FiberHomotopic g₂'0 f := hK₂'.comp_base qC
  exact (h1.trans h2).trans h3

/-- The product of two maps with the weak covering homotopy property with respect to `A` has it
as well. -/
theorem HasWeakCoveringHomotopyProperty.prodMap {E' B' : Type*} [TopologicalSpace E']
    [TopologicalSpace B'] {q : E' → B'} (hp : HasWeakCoveringHomotopyProperty p A)
    (hq : HasWeakCoveringHomotopyProperty q A) :
    HasWeakCoveringHomotopyProperty (Prod.map p q) A := by
  intro f H hH
  obtain ⟨G₁, K₁, hG₁, hK₁⟩ := hp (ContinuousMap.fst.comp f) (ContinuousMap.fst.comp H)
    fun a ↦ congrArg Prod.fst (hH a)
  obtain ⟨G₂, K₂, hG₂, hK₂⟩ := hq (ContinuousMap.snd.comp f) (ContinuousMap.snd.comp H)
    fun a ↦ congrArg Prod.snd (hH a)
  refine ⟨G₁.prodMk G₂, {
    toFun := fun z ↦ (K₁ z, K₂ z)
    continuous_toFun := K₁.continuous.prodMk K₂.continuous
    map_zero_left := fun a ↦ Prod.ext (K₁.apply_zero a) (K₂.apply_zero a)
    map_one_left := fun a ↦ Prod.ext (K₁.apply_one a) (K₂.apply_one a) },
    funext fun z ↦ Prod.ext (congrFun hG₁ z) (congrFun hG₂ z), fun a t ↦ ?_⟩
  exact ⟨Prod.ext (hK₁ a t).1 (hK₂ a t).1, Prod.ext (hK₁ a t).2 (hK₂ a t).2⟩

/-- The weak covering homotopy property passes to the restriction `p⁻¹(t) → t` over any base
subset `t`. -/
theorem HasWeakCoveringHomotopyProperty.restrictPreimage
    (hp : HasWeakCoveringHomotopyProperty p A) (t : Set B) :
    HasWeakCoveringHomotopyProperty (t.restrictPreimage p) A := by
  intro f H hH
  let valE : C(p ⁻¹' t, E) := ⟨Subtype.val, continuous_subtype_val⟩
  let valB : C(t, B) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨G, K, hG, hK⟩ := hp (valE.comp f) (valB.comp H) fun a ↦ congrArg Subtype.val (hH a)
  have hGt (z : I × A) : p (G z) ∈ t := by
    have hz := congrFun hG z
    change p (G z) = (H z).1 at hz
    rw [hz]
    exact (H z).2
  have hKt (z : I × A) : p (K z) ∈ t := by
    rw [(hK z.2 z.1).2]
    exact (f z.2).2
  refine ⟨⟨fun z ↦ ⟨G z, hGt z⟩, by fun_prop⟩, {
    toFun := fun z ↦ ⟨K z, hKt z⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun a ↦ Subtype.ext (K.apply_zero a)
    map_one_left := fun a ↦ Subtype.ext (K.apply_one a) },
    funext fun z ↦ Subtype.ext (congrFun hG z), fun a s ↦ ?_⟩
  exact ⟨Subtype.ext (hK a s).1, Subtype.ext (hK a s).2⟩

/-- The weak covering homotopy property passes to the restriction `S → B` of `p` to a subset `S`
of the total space closed under joining by paths. -/
theorem HasWeakCoveringHomotopyProperty.comp_subtypeVal
    (hp : HasWeakCoveringHomotopyProperty p A) {S : Set E}
    (hS : ∀ ⦃e e' : E⦄, e ∈ S → Joined e e' → e' ∈ S) :
    HasWeakCoveringHomotopyProperty (p ∘ Subtype.val : S → B) A := by
  intro f H hH
  let valE : C(S, E) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨G, K, hG, hK⟩ := hp (valE.comp f) H hH
  have hKI : PathConnectedSpace I :=
    (Set.projIcc_surjective (zero_le_one : (0 : ℝ) ≤ 1)).pathConnectedSpace continuous_projIcc
  have hKS (z : I × A) : K z ∈ S := by
    have hj : Joined z (1, z.2) := (PathConnectedSpace.joined _ _).prod (Joined.refl z.2)
    have hj' := hj.map K.continuous
    rw [K.apply_one] at hj'
    exact hS (f z.2).2 hj'.symm
  have hGS (z : I × A) : G z ∈ S := by
    have hj : Joined ((0 : I), z.2) z := (PathConnectedSpace.joined _ _).prod (Joined.refl z.2)
    have hj' := hj.map G.continuous
    have h0 : G (0, z.2) = K (0, z.2) := (K.apply_zero z.2).symm
    rw [h0] at hj'
    exact hS (hKS (0, z.2)) hj'
  exact ⟨⟨fun z ↦ ⟨G z, hGS z⟩, by fun_prop⟩, {
    toFun := fun z ↦ ⟨K z, hKS z⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun a ↦ Subtype.ext (K.apply_zero a)
    map_one_left := fun a ↦ Subtype.ext (K.apply_one a) },
    hG, fun a s ↦ hK a s⟩

/-- The weak covering homotopy property with respect to a space passes to every space homeomorphic
to it. -/
theorem HasWeakCoveringHomotopyProperty.of_homeomorph (h : HasWeakCoveringHomotopyProperty p A')
    (e : A ≃ₜ A') : HasWeakCoveringHomotopyProperty p A := by
  intro f H hH
  let φ : C(I × A, I × A') := ⟨fun z ↦ (z.1, e z.2), by fun_prop⟩
  let ψ : C(I × A', I × A) := ⟨fun z ↦ (z.1, e.symm z.2), by fun_prop⟩
  obtain ⟨G, K, hG, hK⟩ := h (f.comp e.symm) (H.comp ψ) fun a' ↦ by
    simpa [ψ] using hH (e.symm a')
  refine ⟨G.comp φ, {
    toFun := fun z ↦ K (z.1, e z.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun a ↦ K.apply_zero (e a)
    map_one_left := fun a ↦ by simp }, funext fun z ↦ ?_, fun a t ↦ ?_⟩
  · simpa [φ, ψ] using congrFun hG (φ z)
  · dsimp [φ]
    exact ⟨(hK (e a) t).1, (hK (e a) t).2.trans (congrArg p (by simp))⟩

/-- If `p` has the weak covering homotopy property with respect to every open subset of `A'`, then
it has it with respect to every space admitting an open embedding into `A'`. -/
theorem HasWeakCoveringHomotopyProperty.of_isOpenEmbedding
    (h : ∀ W : Set A', IsOpen W → HasWeakCoveringHomotopyProperty p W)
    {e : A → A'} (he : IsOpenEmbedding e) :
    HasWeakCoveringHomotopyProperty p A :=
  (h (Set.range e) he.isOpen_range).of_homeomorph he.toHomeomorph

end WithTestSpace

omit [TopologicalSpace E] [TopologicalSpace B] in
/-- A map `p : E → B` is an **h-fibration** (or **Dold fibration**), for test spaces in the
universe `w₀`, when it is continuous and has the weak covering homotopy property with respect to
every space in `Type w₀`. -/
def IsHFibration.{w₀, u₀, v₀} {E : Type u₀} {B : Type v₀} [TopologicalSpace E]
    [TopologicalSpace B] (p : E → B) : Prop :=
  Continuous p ∧ ∀ (A : Type w₀) [TopologicalSpace A], HasWeakCoveringHomotopyProperty p A

/-- A map is an h-fibration, for test spaces in universe `w`, if and only if it is continuous and
has the weak covering homotopy property with respect to every space in `Type w`. -/
theorem isHFibration_iff :
    IsHFibration.{w} p ↔
      Continuous p ∧ ∀ (A : Type w) [TopologicalSpace A], HasWeakCoveringHomotopyProperty p A :=
  Iff.rfl

/-- Every Hurewicz fibration is an h-fibration. -/
theorem _root_.TauCeti.IsHurewiczFibration.isHFibration (h : TauCeti.IsHurewiczFibration.{w} p) :
    IsHFibration.{w} p :=
  ⟨h.continuous, fun A _ ↦ .of_hasHomotopyLiftingProperty (h.hasHomotopyLiftingProperty A)⟩

private theorem homeomorph_isHFibration (e : E ≃ₜ B) : IsHFibration.{w} e :=
  e.isHurewiczFibration.isHFibration

end WeakCoveringHomotopy

end Topology

namespace Homeomorph

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

/-- A homeomorphism has the weak covering homotopy property with respect to every space. -/
theorem hasWeakCoveringHomotopyProperty (e : E ≃ₜ B) (A : Type w)
    [TopologicalSpace A] : Topology.HasWeakCoveringHomotopyProperty e A :=
  Topology.homeomorph_hasWeakCoveringHomotopyProperty e A

/-- A homeomorphism is an h-fibration. -/
theorem isHFibration (e : E ≃ₜ B) : Topology.IsHFibration.{w} e :=
  Topology.homeomorph_isHFibration e

end Homeomorph

namespace Topology

section IsHFibrationOps

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

namespace IsHFibration

/-- An h-fibration is continuous. -/
theorem continuous (h : IsHFibration.{w} p) : Continuous p :=
  h.1

/-- An h-fibration has the weak covering homotopy property with respect to every test space. -/
theorem hasWeakCoveringHomotopyProperty (h : IsHFibration.{w} p) (A : Type w)
    [TopologicalSpace A] : HasWeakCoveringHomotopyProperty p A :=
  h.2 A

/-- An h-fibration for test spaces in a universe is one for every smaller universe. -/
theorem down (h : IsHFibration.{max w w'} p) : IsHFibration.{w} p :=
  ⟨h.1, fun A _ ↦ (h.2 (ULift.{w'} A)).of_homeomorph Homeomorph.ulift.symm⟩

/-- H-fibrations are closed under composition. -/
theorem comp {C : Type*} [TopologicalSpace C] {q : B → C}
    (hq : IsHFibration.{w} q) (hp : IsHFibration.{w} p) :
    IsHFibration.{w} (q ∘ p) :=
  ⟨hq.1.comp hp.1, fun A _ ↦ (hq.2 A).comp (hp.2 A) hp.1 hq.1⟩

/-- The product of two h-fibrations is an h-fibration. -/
theorem prodMap {E' B' : Type*} [TopologicalSpace E'] [TopologicalSpace B']
    {q : E' → B'} (hp : IsHFibration.{w} p) (hq : IsHFibration.{w} q) :
    IsHFibration.{w} (Prod.map p q) :=
  ⟨hp.1.prodMap hq.1, fun A _ ↦ (hp.2 A).prodMap (hq.2 A)⟩

/-- Precomposing an h-fibration with a homeomorphism gives an h-fibration. -/
theorem comp_homeomorph {E' : Type*} [TopologicalSpace E']
    (hp : IsHFibration.{w} p) (e : E' ≃ₜ E) : IsHFibration.{w} (p ∘ e) :=
  hp.comp e.isHFibration

/-- Postcomposing an h-fibration with a homeomorphism gives an h-fibration. -/
theorem homeomorph_comp {B' : Type*} [TopologicalSpace B']
    (hp : IsHFibration.{w} p) (e : B ≃ₜ B') : IsHFibration.{w} (e ∘ p) :=
  e.isHFibration.comp hp

/-- Restricting an h-fibration over any subset of the base yields an h-fibration. -/
theorem restrictPreimage (hp : IsHFibration.{w} p) (t : Set B) :
    IsHFibration.{w} (t.restrictPreimage p) :=
  ⟨hp.1.restrictPreimage, fun A _ ↦ (hp.2 A).restrictPreimage t⟩

/-- Restricting an h-fibration to a subset of the total space closed under joining by paths
yields an h-fibration. -/
theorem comp_subtypeVal (hp : IsHFibration.{w} p) {S : Set E}
    (hS : ∀ ⦃e e' : E⦄, e ∈ S → Joined e e' → e' ∈ S) :
    IsHFibration.{w} (p ∘ Subtype.val : S → B) :=
  ⟨hp.1.comp continuous_subtype_val, fun A _ ↦ (hp.2 A).comp_subtypeVal hS⟩

end IsHFibration

/-- A map to a subsingleton space is an h-fibration. -/
theorem isHFibration_of_subsingleton [Subsingleton B] : IsHFibration.{w} p :=
  (TauCeti.isHurewiczFibration_of_subsingleton (p := p)).isHFibration

/-- The product projection `B × F → B` is an h-fibration. -/
theorem isHFibration_fst (F : Type u') [TopologicalSpace F] :
    IsHFibration.{w} (Prod.fst : B × F → B) :=
  (TauCeti.isHurewiczFibration_fst F).isHFibration

/-! ### Non-vacuity and sharpness witnesses -/

/-- The identity map on any space is an h-fibration. -/
theorem isHFibration_id (X : Type u) [TopologicalSpace X] :
    IsHFibration.{w} (id : X → X) :=
  (Homeomorph.refl X).isHFibration

/-- A constant map `ℝ → ℝ` is not an h-fibration because the unit-interval shift `t ↦ t + c`
cannot be lifted. -/
theorem not_isHFibration_const_real (c : ℝ) : ¬ IsHFibration.{0} (fun _ : ℝ ↦ c) := by
  intro hp
  have hH : Continuous fun q : I × PUnit ↦ (q.1 : ℝ) + c := by fun_prop
  obtain ⟨G, -, hG, -⟩ := hp.hasWeakCoveringHomotopyProperty PUnit
    (ContinuousMap.const PUnit (0 : ℝ)) ⟨fun q ↦ (q.1 : ℝ) + c, hH⟩ fun _ ↦ by simp
  have h1 := congrFun hG (1, PUnit.unit)
  simp at h1

/-- Non-vacuity witness: there exist nontrivial spaces admitting an h-fibration. -/
theorem exists_nontrivial_isHFibration :
    ∃ (E B : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace B)
      (_ : Nontrivial E) (_ : Nontrivial B) (p : E → B), IsHFibration.{0} p :=
  ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, id, isHFibration_id ℝ⟩

/-- Negative nontrivial witness: there exist nontrivial spaces and a continuous map failing to be
an h-fibration. -/
theorem exists_nontrivial_not_isHFibration :
    ∃ (E B : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace B)
      (_ : Nontrivial E) (_ : Nontrivial B) (p : E → B), Continuous p ∧ ¬ IsHFibration.{0} p :=
  ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ ↦ 0, continuous_const, not_isHFibration_const_real 0⟩

end IsHFibrationOps

end Topology
