/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Topology.Homotopy.Extension.Basic
public import PaperLib.Topology.Constructions.AdjunctionSpace

/-!
# Adjunction Spaces and the Homotopy Extension Property

Given topological spaces $X_0, X_1$, a subspace $A \subseteq X_1$, and a continuous attaching map
$f : A \to X_0$, the *adjunction space* `TopologicalSpace.AdjunctionSpace A f` ($X_1 \cup_f X_0$)
is obtained by gluing $X_1$ to $X_0$ along $f$. We also provide the swapped quotient model
`PaperLib.AdjunctionSpace.Space` ($X_0 \sqcup_f X_1$) together with its canonical inclusions
`inl`, `inr`, universal descent map `desc`, and canonical homeomorphism
`homeomorphTopologicalSpace` to `TopologicalSpace.AdjunctionSpace A f`.

We prove directly on `TopologicalSpace.AdjunctionSpace A f` that whenever $(X_1, A)$ satisfies
`TauCeti.HasHomotopyExtensionProperty A`, the pair
`(TopologicalSpace.AdjunctionSpace A f, Set.range (TopologicalSpace.AdjunctionSpace.inr A f))`
also satisfies `TauCeti.HasHomotopyExtensionProperty`
(`PaperLib.AdjunctionSpace.hasHomotopyExtensionProperty_topologicalSpaceAdjunctionSpace`), and
transport this result across `homeomorphTopologicalSpace` to `(Space A f, Set.range (inl A f))`
(`PaperLib.AdjunctionSpace.hasHomotopyExtensionProperty_adjunctionSpace`). The proof works
directly on the quotient space via currying into $C(I, Z)$ and uncurrying against the compact
interval $I$, requiring no closedness or separation hypotheses on $A$, $X_0$, or $X_1$.

## Main definitions

* `PaperLib.AdjunctionSpace.AttachRel`: generating attaching relation on `X₀ ⊕ X₁`.
* `PaperLib.AdjunctionSpace.Space`: concrete quotient space `X₀ ⊔_f X₁`, equipped with quotient
  topology `instTopologicalSpace`.
* `PaperLib.AdjunctionSpace.inl`, `PaperLib.AdjunctionSpace.inr`, `PaperLib.AdjunctionSpace.desc`:
  canonical continuous inclusions and universal continuous descent map.
* `PaperLib.AdjunctionSpace.homeomorphTopologicalSpace`: canonical homeomorphism bridge to
  `TopologicalSpace.AdjunctionSpace A f`.

## Main results

* `PaperLib.AdjunctionSpace.inl_apply_eq_inr`, `PaperLib.AdjunctionSpace.ind`,
  `PaperLib.AdjunctionSpace.desc_inl`, `PaperLib.AdjunctionSpace.desc_inr`,
  `PaperLib.AdjunctionSpace.hom_ext`: gluing identity, induction principle, descent evaluation
  rules, and extensionality.
* `PaperLib.AdjunctionSpace.homeomorphTopologicalSpace_inl`,
  `PaperLib.AdjunctionSpace.homeomorphTopologicalSpace_inr`,
  `PaperLib.AdjunctionSpace.homeomorphTopologicalSpace_symm_inl`,
  `PaperLib.AdjunctionSpace.homeomorphTopologicalSpace_symm_inr`: evaluation of
  `homeomorphTopologicalSpace` and its inverse on canonical inclusions.
* `PaperLib.AdjunctionSpace.hasHomotopyExtensionProperty_topologicalSpaceAdjunctionSpace`,
  `PaperLib.AdjunctionSpace.hasHomotopyExtensionProperty_adjunctionSpace`:
  preservation of `TauCeti.HasHomotopyExtensionProperty` under attaching along any continuous
  `f : C(A, X₀)`.
* `PaperLib.AdjunctionSpace.hasHomotopyExtensionProperty_adjunctionSpace_bool`,
  `PaperLib.AdjunctionSpace.not_hasHomotopyExtensionProperty_Ioo`: an example on `Bool` and a
  non-example on the open unit interval.

## References

* [A. Hatcher, *Algebraic Topology*][hatcher02] (2002), Cambridge University Press, Chapter 0,
  Propositions 0.16 and 0.18, ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

adjunction space, homotopy extension property, cofibration, quotient topology
-/

public section

noncomputable section

namespace PaperLib.AdjunctionSpace

open TauCeti (HasHomotopyExtensionProperty)
open Set Topology unitInterval

universe u

/-! ### Quotient model and universal property -/

/-- The generating relation on `X₀ ⊕ X₁` identifying `Sum.inl (f a)` with `Sum.inr (a : X₁)` for
each `a : A`. -/
inductive AttachRel {X₀ X₁ : Type u} (A : Set X₁) (f : A → X₀) : X₀ ⊕ X₁ → X₀ ⊕ X₁ → Prop
  | attach (a : A) : AttachRel A f (Sum.inl (f a)) (Sum.inr a.1)

/-- The adjunction space `X₀ ⊔_f X₁` obtained by attaching `X₁` to `X₀` along `f : C(A, X₀)`. -/
def Space {X₀ X₁ : Type u} [TopologicalSpace X₀] [TopologicalSpace X₁]
    (A : Set X₁) (f : C(A, X₀)) : Type u :=
  Quot (AttachRel A f)

section Basic

variable {X₀ X₁ : Type u} [TopologicalSpace X₀] [TopologicalSpace X₁]

/-- Quotient topology on `Space A f`. -/
instance instTopologicalSpace (A : Set X₁) (f : C(A, X₀)) :
    TopologicalSpace (Space A f) :=
  inferInstanceAs (TopologicalSpace (Quot (AttachRel A f)))

/-- Canonical continuous map `X₀ → X₀ ⊔_f X₁`. -/
def inl (A : Set X₁) (f : C(A, X₀)) : C(X₀, Space A f) :=
  ⟨Quot.mk (AttachRel A f) ∘ Sum.inl, continuous_quot_mk.comp continuous_inl⟩

/-- Canonical continuous map `X₁ → X₀ ⊔_f X₁`. -/
def inr (A : Set X₁) (f : C(A, X₀)) : C(X₁, Space A f) :=
  ⟨Quot.mk (AttachRel A f) ∘ Sum.inr, continuous_quot_mk.comp continuous_inr⟩

/-- Attaching relation in `Space A f`: `inl A f (f a) = inr A f a` for every `a : A`. -/
@[simp, grind =]
theorem inl_apply_eq_inr (A : Set X₁) (f : C(A, X₀)) (a : A) :
    inl A f (f a) = inr A f a.1 :=
  Quot.sound (AttachRel.attach a)

/-- Induction principle on `Space A f` splitting into `inl` and `inr`. -/
@[elab_as_elim, induction_eliminator]
theorem ind {A : Set X₁} {f : C(A, X₀)} {motive : Space A f → Prop}
    (hinl : ∀ x₀ : X₀, motive (inl A f x₀))
    (hinr : ∀ x₁ : X₁, motive (inr A f x₁))
    (z : Space A f) : motive z := by
  refine Quot.ind (fun s ↦ ?_) z
  rcases s with x₀ | x₁
  · exact hinl x₀
  · exact hinr x₁

end Basic

section Descent

variable {X₀ X₁ Z : Type u} [TopologicalSpace X₀] [TopologicalSpace X₁] [TopologicalSpace Z]

/-- Universal property of `Space A f`: compatible maps `g₀ : C(X₀, Z)` and `g₁ : C(X₁, Z)` with
`g₀ (f a) = g₁ a` descend to a continuous map `C(Space A f, Z)`. -/
def desc {A : Set X₁} {f : C(A, X₀)} (g₀ : C(X₀, Z)) (g₁ : C(X₁, Z))
    (h : ∀ a : A, g₀ (f a) = g₁ a.1) : C(Space A f, Z) :=
  ⟨Quot.lift (Sum.elim g₀ g₁) (by rintro _ _ ⟨a⟩; exact h a),
    continuous_quot_lift _ (g₀.continuous.sumElim g₁.continuous)⟩

/-- Evaluation of `desc` on `inl A f x₀`. -/
@[simp, grind =]
theorem desc_inl {A : Set X₁} {f : C(A, X₀)} (g₀ : C(X₀, Z)) (g₁ : C(X₁, Z))
    (h : ∀ a : A, g₀ (f a) = g₁ a.1) (x₀ : X₀) :
    desc g₀ g₁ h (inl A f x₀) = g₀ x₀ := by
  rfl

/-- Evaluation of `desc` on `inr A f x₁`. -/
@[simp, grind =]
theorem desc_inr {A : Set X₁} {f : C(A, X₀)} (g₀ : C(X₀, Z)) (g₁ : C(X₁, Z))
    (h : ∀ a : A, g₀ (f a) = g₁ a.1) (x₁ : X₁) :
    desc g₀ g₁ h (inr A f x₁) = g₁ x₁ := by
  rfl

/-- Extensionality for continuous maps out of `Space A f`. -/
@[ext]
theorem hom_ext {A : Set X₁} {f : C(A, X₀)} {φ ψ : C(Space A f, Z)}
    (hl : ∀ x₀ : X₀, φ (inl A f x₀) = ψ (inl A f x₀))
    (hr : ∀ x₁ : X₁, φ (inr A f x₁) = ψ (inr A f x₁)) : φ = ψ := by
  ext z
  induction z with
  | hinl x₀ => exact hl x₀
  | hinr x₁ => exact hr x₁

end Descent

/-! ### Canonical homeomorphism bridge to `TopologicalSpace.AdjunctionSpace` -/

section Bridge

variable {X₀ X₁ : Type u} [TopologicalSpace X₀] [TopologicalSpace X₁]

private def homeomorphToMap (A : Set X₁) (f : C(A, X₀)) :
    C(Space A f, TopologicalSpace.AdjunctionSpace A f) :=
  desc
    ⟨TopologicalSpace.AdjunctionSpace.inr A f,
      TopologicalSpace.AdjunctionSpace.continuous_inr A f⟩
    ⟨TopologicalSpace.AdjunctionSpace.inl A f,
      TopologicalSpace.AdjunctionSpace.continuous_inl A f⟩
    (fun a ↦ (TopologicalSpace.AdjunctionSpace.inl_coe_eq_inr A f a).symm)

/-- Canonical homeomorphism between `Space A f` ($X_0 \sqcup_f X_1$) and the canonical binary
adjunction space `TopologicalSpace.AdjunctionSpace A f` ($X_1 \cup_f X_0$), swapping the left and
right canonical inclusions. -/
def homeomorphTopologicalSpace (A : Set X₁) (f : C(A, X₀)) :
    Space A f ≃ₜ TopologicalSpace.AdjunctionSpace A f where
  toFun := homeomorphToMap A f
  invFun :=
    TopologicalSpace.AdjunctionSpace.desc A f (inr A f) (inl A f)
      (fun a ↦ (inl_apply_eq_inr A f a).symm)
  left_inv z := ind (fun _ ↦ rfl) (fun _ ↦ rfl) z
  right_inv z :=
    TopologicalSpace.AdjunctionSpace.induction_on z (fun _ ↦ rfl) (fun _ ↦ rfl)
  continuous_toFun := (homeomorphToMap A f).continuous
  continuous_invFun :=
    TopologicalSpace.AdjunctionSpace.continuous_desc _
      (inr A f).continuous (inl A f).continuous

/-- `homeomorphTopologicalSpace` sends `inl A f x₀` to
`TopologicalSpace.AdjunctionSpace.inr A f x₀`. -/
@[simp, grind =]
theorem homeomorphTopologicalSpace_inl (A : Set X₁) (f : C(A, X₀)) (x₀ : X₀) :
    homeomorphTopologicalSpace A f (inl A f x₀) =
      TopologicalSpace.AdjunctionSpace.inr A f x₀ := by
  rfl

/-- `homeomorphTopologicalSpace` sends `inr A f x₁` to
`TopologicalSpace.AdjunctionSpace.inl A f x₁`. -/
@[simp, grind =]
theorem homeomorphTopologicalSpace_inr (A : Set X₁) (f : C(A, X₀)) (x₁ : X₁) :
    homeomorphTopologicalSpace A f (inr A f x₁) =
      TopologicalSpace.AdjunctionSpace.inl A f x₁ := by
  rfl

/-- The inverse of `homeomorphTopologicalSpace` sends
`TopologicalSpace.AdjunctionSpace.inl A f x₁` to `inr A f x₁`. -/
@[simp, grind =]
theorem homeomorphTopologicalSpace_symm_inl (A : Set X₁) (f : C(A, X₀)) (x₁ : X₁) :
    (homeomorphTopologicalSpace A f).symm (TopologicalSpace.AdjunctionSpace.inl A f x₁) =
      inr A f x₁ := by
  rfl

/-- The inverse of `homeomorphTopologicalSpace` sends
`TopologicalSpace.AdjunctionSpace.inr A f x₀` to `inl A f x₀`. -/
@[simp, grind =]
theorem homeomorphTopologicalSpace_symm_inr (A : Set X₁) (f : C(A, X₀)) (x₀ : X₀) :
    (homeomorphTopologicalSpace A f).symm (TopologicalSpace.AdjunctionSpace.inr A f x₀) =
      inl A f x₀ := by
  rfl

end Bridge

/-! ### Homotopy extension property for adjunction spaces -/

/-- **Preservation of the homotopy extension property under adjunction.** If `(X₁, A)` has the
homotopy extension property `TauCeti.HasHomotopyExtensionProperty A`, then for any topological
space `X₀` and continuous attaching map `f : C(A, X₀)`, the pair
`(Space A f, Set.range (inl A f))` also has the homotopy extension property. -/
theorem hasHomotopyExtensionProperty_adjunctionSpace
    {X₀ X₁ : Type u} [TopologicalSpace X₀] [TopologicalSpace X₁]
    {A : Set X₁} (f : C(A, X₀)) (hHEP : HasHomotopyExtensionProperty A) :
    HasHomotopyExtensionProperty (Set.range (inl A f)) := by
  rw [TauCeti.hasHomotopyExtensionProperty_iff]
  intro Z _ u h hu
  -- Step 1: Pull `h` back along `id × (inl ∘ f)` and extend to a homotopy `H₁` on `I × X₁`.
  let inlRange : C(X₀, Set.range (inl A f)) :=
    ⟨Set.rangeFactorization (inl A f), (inl A f).continuous.rangeFactorization⟩
  let H₀ : C(I × X₀, Z) := h.comp ((ContinuousMap.id I).prodMap inlRange)
  let u₁ : C(X₁, Z) := u.comp (inr A f)
  let h₁ : C(I × A, Z) := H₀.comp ((ContinuousMap.id I).prodMap f)
  have hh₁ : ∀ a : A, h₁ (0, a) = u₁ a.1 := fun a ↦ by
    change h (0, inlRange (f a)) = u (inr A f a.1)
    rw [hu (inlRange (f a))]
    exact congrArg u (inl_apply_eq_inr A f a)
  obtain ⟨H₁, hH₁_zero, hH₁_ext⟩ := hHEP.exists_extension u₁ h₁ hh₁
  -- Step 2: Curry `H₀` and `H₁` into `C(I, Z)`, descend to `Space A f`, and uncurry back.
  let G₀ : C(X₀, C(I, Z)) := (H₀.comp ContinuousMap.prodSwap).curry
  let G₁ : C(X₁, C(I, Z)) := (H₁.comp ContinuousMap.prodSwap).curry
  have hG : ∀ a : A, G₀ (f a) = G₁ a.1 := fun a ↦ by
    ext t
    exact (hH₁_ext t a).symm
  let G_curried : C(Space A f, C(I, Z)) := desc G₀ G₁ hG
  let G : C(I × Space A f, Z) := G_curried.uncurry.comp ContinuousMap.prodSwap
  refine ⟨G, fun z ↦ ?_, fun t q ↦ ?_⟩
  · induction z with
    | hinl x₀ => exact hu (inlRange x₀)
    | hinr x₁ => exact hH₁_zero x₁
  · obtain ⟨y, x₀, rfl⟩ := q
    rfl

/-- **Preservation of the homotopy extension property on `TopologicalSpace.AdjunctionSpace`.**
Transporting `hasHomotopyExtensionProperty_adjunctionSpace` along `homeomorphTopologicalSpace`:
if `(X₁, A)` has the homotopy extension property `TauCeti.HasHomotopyExtensionProperty A`, then
the canonical binary adjunction pair
`(TopologicalSpace.AdjunctionSpace A f, Set.range (TopologicalSpace.AdjunctionSpace.inr A f))`
also has the homotopy extension property. -/
theorem hasHomotopyExtensionProperty_topologicalSpaceAdjunctionSpace
    {X₀ X₁ : Type u} [TopologicalSpace X₀] [TopologicalSpace X₁]
    {A : Set X₁} (f : C(A, X₀)) (hHEP : HasHomotopyExtensionProperty A) :
    HasHomotopyExtensionProperty
      (Set.range (TopologicalSpace.AdjunctionSpace.inr A f)) := by
  have himg :
      homeomorphTopologicalSpace A f '' Set.range (inl A f) =
        Set.range (TopologicalSpace.AdjunctionSpace.inr A f) := by
    ext z
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and,
      homeomorphTopologicalSpace_inl]
  rw [← himg]
  exact (hasHomotopyExtensionProperty_adjunctionSpace f hHEP).image
    (homeomorphTopologicalSpace A f)

/-! ### Positive and negative instantiations -/

/-- `[Nontrivial]` positive instantiation: attaching `Bool` along `{false}` to `Bool` via the
constant map produces a nontrivial adjunction space whose base subspace satisfies the homotopy
extension property. -/
theorem hasHomotopyExtensionProperty_adjunctionSpace_bool :
    let A : Set Bool := {false}
    let f : C(A, Bool) := ContinuousMap.const A false
    Nontrivial (Space A f) ∧
      HasHomotopyExtensionProperty (Set.range (inl A f)) := by
  intro A f
  have hHEP : HasHomotopyExtensionProperty A :=
    (isClopen_discrete A).hasHomotopyExtensionProperty
  refine ⟨?_, hasHomotopyExtensionProperty_adjunctionSpace f hHEP⟩
  let φ : C(Space A f, Bool) :=
    desc (ContinuousMap.id Bool) (ContinuousMap.id Bool) fun a ↦ by
      rw [Set.mem_singleton_iff.1 a.2]
      rfl
  refine ⟨inl A f false, inl A f true, fun h ↦ ?_⟩
  exact Bool.false_ne_true (congrArg φ h)

/-- `[Nontrivial]` negative instantiation: the open interval `Set.Ioo (0 : I) 1` does not satisfy
the homotopy extension property in `I`, since any subset with HEP in a Hausdorff space is
closed. -/
theorem not_hasHomotopyExtensionProperty_Ioo :
    Nontrivial I ∧ ¬ HasHomotopyExtensionProperty (Set.Ioo (0 : I) 1) := by
  refine ⟨inferInstance, fun hHEP ↦ ?_⟩
  have hClosed : IsClosed (Set.Ioo (0 : I) 1) := hHEP.isClosed
  have h0 : (0 : I) ∈ closure (Set.Ioo (0 : I) 1) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : I := ⟨min (ε / 2) (1 / 2), le_min (by linarith) (by norm_num),
      (min_le_right _ _).trans (by norm_num)⟩
    have ht_pos : (0 : ℝ) < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    refine ⟨t, ⟨Subtype.mk_lt_mk.mpr ht_pos,
      Subtype.mk_lt_mk.mpr (lt_of_le_of_lt (min_le_right _ _) (by norm_num))⟩, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(0 : ℝ) - min (ε / 2) (1 / 2)| < ε
    rw [zero_sub, abs_neg, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  rw [hClosed.closure_eq] at h0
  exact lt_irrefl (0 : I) h0.1

end PaperLib.AdjunctionSpace
