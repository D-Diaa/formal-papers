/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SurfaceTopology.Defs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Relative Puncture Arcs, Homotopy Classes, and Mapping-Class Actions

General point-set-topological theory of relative puncture arcs, their relative homotopy classes,
actions of the relative mapping class group `Homeomorph.RelMappingClassGroup X Y` on fundamental
groups and puncture-arc classes, loop–arc concatenation with equivariance, and a concrete
non-homotopic half-plane separation witness on `OnePoint ℂ`:

1. **Relative puncture arcs and homotopy classes** (`PunctureArc`, `AreRelHomotopicPunctureArcs`,
   `punctureArcSetoid`, `RelPathHomotopyClass`): paths in a topological space `X` whose interiors
   avoid a puncture locus `S : Set X`, functorial under homeomorphisms `X ≃ₜ Y`, closed under
   reversal, and receiving a canonical map `puncturedLoopClass` from
   `FundamentalGroup (↥Sᶜ) ⟨a, ha⟩`.
2. **Puncture-arc classes, mapping-class actions, and loop–arc concatenation**
   (`PunctureArcClass`, `loopClass`, `mcgActLoopHom`, `mcgActLoop`, `mcgActArc`, `concatLoopArc`):
   actions of `Homeomorph.RelMappingClassGroup X Y` on `FundamentalGroup (↥Sᶜ) ⟨x₀, hx₀⟩` and
   `PunctureArcClass S x₀` when `S ⊆ Y` and `x₀ ∈ Y`, together with associative and equivariant
   concatenation of loops with puncture arcs.
3. **Concrete non-homotopic witness on `OnePoint ℂ`** (`extendedRealAxis`,
   `upperHalfPunctureArc`, `lowerHalfPunctureArc`, `not_areRelHomotopicPunctureArcs_upper_lower`,
   `relPathHomotopyClass_upper_ne_lower`): upper and lower half-plane arcs from `0` to `0`
   avoiding `extendedRealAxis` represent distinct relative homotopy classes.

## Main definitions

- `PaperLib.LowDimTopology.MappingClassGroup.PunctureArc`,
  `PaperLib.LowDimTopology.MappingClassGroup.PunctureArc.refl`,
  `PaperLib.LowDimTopology.MappingClassGroup.PunctureArc.symm`,
  `PaperLib.LowDimTopology.MappingClassGroup.PunctureArc.map`
- `PaperLib.LowDimTopology.MappingClassGroup.AreRelHomotopicPunctureArcs`,
  `PaperLib.LowDimTopology.MappingClassGroup.punctureArcSetoid`,
  `PaperLib.LowDimTopology.MappingClassGroup.RelPathHomotopyClass`,
  `PaperLib.LowDimTopology.MappingClassGroup.puncturedLoopClass`
- `PaperLib.LowDimTopology.MappingClassGroup.PunctureArcClass`,
  `PaperLib.LowDimTopology.MappingClassGroup.PunctureArcClass.ofArc`,
  `PaperLib.LowDimTopology.MappingClassGroup.loopClass`,
  `PaperLib.LowDimTopology.MappingClassGroup.mcgActLoopHom`,
  `PaperLib.LowDimTopology.MappingClassGroup.mcgActLoop`,
  `PaperLib.LowDimTopology.MappingClassGroup.mcgActArc`,
  `PaperLib.LowDimTopology.MappingClassGroup.concatLoopArc`
- `PaperLib.LowDimTopology.MappingClassGroup.extendedRealAxis`,
  `PaperLib.LowDimTopology.MappingClassGroup.upperHalfPunctureArc`,
  `PaperLib.LowDimTopology.MappingClassGroup.lowerHalfPunctureArc`

## Main results

- `PaperLib.LowDimTopology.MappingClassGroup.AreRelHomotopicPunctureArcs.refl`,
  `PaperLib.LowDimTopology.MappingClassGroup.AreRelHomotopicPunctureArcs.symm`,
  `PaperLib.LowDimTopology.MappingClassGroup.AreRelHomotopicPunctureArcs.trans`,
  `PaperLib.LowDimTopology.MappingClassGroup.AreRelHomotopicPunctureArcs.map`,
  `PaperLib.LowDimTopology.MappingClassGroup.AreRelHomotopicPunctureArcs.symm_arc`
- `PaperLib.LowDimTopology.MappingClassGroup.RelPathHomotopyClass.symm_symm`,
  `PaperLib.LowDimTopology.MappingClassGroup.RelPathHomotopyClass.mk_eq_of_pathHomotopic`,
  `PaperLib.LowDimTopology.MappingClassGroup.puncturedLoopClass_one`
- `PaperLib.LowDimTopology.MappingClassGroup.mcgActLoop_one`,
  `PaperLib.LowDimTopology.MappingClassGroup.mcgActLoop_mul`,
  `PaperLib.LowDimTopology.MappingClassGroup.mcgActLoop_map_mul`,
  `PaperLib.LowDimTopology.MappingClassGroup.mcgActArc_one`,
  `PaperLib.LowDimTopology.MappingClassGroup.mcgActArc_mul`,
  `PaperLib.LowDimTopology.MappingClassGroup.concatLoopArc_one`,
  `PaperLib.LowDimTopology.MappingClassGroup.concatLoopArc_mul`,
  `PaperLib.LowDimTopology.MappingClassGroup.mcgActArc_concatLoopArc`
- `PaperLib.LowDimTopology.MappingClassGroup.not_areRelHomotopicPunctureArcs_upper_lower`,
  `PaperLib.LowDimTopology.MappingClassGroup.relPathHomotopyClass_upper_ne_lower`

## References

- B. Farb and D. Margalit (2011), *A Primer on Mapping Class Groups*, Princeton Mathematical
  Series 49, Princeton University Press, Ch. 1–2. DOI: `10.1515/9781400839049`.
- A. Hatcher (2002), *Algebraic Topology*, Cambridge University Press, Ch. 1.
  ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

puncture arc, relative homotopy, mapping class group, fundamental group, loop-arc concatenation
-/

public section

namespace PaperLib.LowDimTopology.MappingClassGroup

open Set Function
open scoped OnePoint Topology unitInterval

/-! ### 1. Relative Puncture Arcs and Homotopy Classes -/

section PunctureArcs

/-- A continuous puncture arc $\gamma : [0, 1] \to X$ from `a` to `b` whose open interior
$\gamma((0, 1))$ avoids the puncture locus `S : Set X`. -/
@[ext]
structure PunctureArc {X : Type*} [TopologicalSpace X] (S : Set X) (a b : X)
    extends Path a b where
  /-- Every interior parameter $t \in (0, 1)$ avoids the puncture locus `S`. -/
  interior_disjoint' : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → toPath t ∉ S

namespace PunctureArc

section Basic

variable {X : Type*} [TopologicalSpace X] {S : Set X} {a b : X}

/-- Coercion of `PunctureArc` to functions `unitInterval → X`. -/
instance instFunLike : FunLike (PunctureArc S a b) unitInterval X where
  coe γ := γ.toPath
  coe_injective _ _ h := PunctureArc.ext h

/-- Coercion of `γ.toPath` agrees with coercion of `γ`. -/
@[simp]
lemma coe_toPath (γ : PunctureArc S a b) : ⇑γ.toPath = ⇑γ := by rfl

/-- Coercion of `PunctureArc.mk p h` agrees with `⇑p`. -/
@[simp, grind =]
lemma coe_mk (p : Path a b) (h : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → p t ∉ S) :
    ⇑(PunctureArc.mk p h : PunctureArc S a b) = ⇑p := by rfl

/-- A puncture arc is continuous. -/
protected lemma continuous (γ : PunctureArc S a b) : Continuous γ := γ.toPath.continuous

/-- The starting point of a puncture arc `γ : PunctureArc S a b` is `a`. -/
@[simp, grind =]
protected lemma source (γ : PunctureArc S a b) : γ 0 = a := γ.toPath.source

/-- The terminal point of a puncture arc `γ : PunctureArc S a b` is `b`. -/
@[simp, grind =]
protected lemma target (γ : PunctureArc S a b) : γ 1 = b := γ.toPath.target

/-- Interior points of a puncture arc avoid the puncture locus `S`. -/
lemma interior_disjoint (γ : PunctureArc S a b) {t : unitInterval} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    γ t ∉ S := γ.interior_disjoint' t ht0 ht1

/-- Constant puncture arc at a point `a ∉ S`. -/
@[expose]
protected noncomputable def refl (ha : a ∉ S) : PunctureArc S a a where
  toPath := Path.refl a
  interior_disjoint' _ _ _ := ha

/-- Definitional unfolding of `PunctureArc.refl`. -/
lemma refl_def (ha : a ∉ S) : PunctureArc.refl ha = ⟨Path.refl a, fun _ _ _ ↦ ha⟩ := by rfl

/-- Pointwise evaluation of `PunctureArc.refl`. -/
@[simp, grind =]
lemma refl_apply (ha : a ∉ S) (t : unitInterval) : PunctureArc.refl ha t = a := by rfl

/-- Reversal $\bar{\gamma}(t) = \gamma(1 - t)$ of a puncture arc from `a` to `b`. -/
@[expose]
protected noncomputable def symm (γ : PunctureArc S a b) : PunctureArc S b a where
  toPath := γ.toPath.symm
  interior_disjoint' t ht0 ht1 :=
    γ.interior_disjoint' (unitInterval.symm t)
      (fun h ↦ ht1 (by simpa using congrArg unitInterval.symm h))
      (fun h ↦ ht0 (by simpa using congrArg unitInterval.symm h))

/-- Underlying path of a reversed puncture arc. -/
lemma symm_def (γ : PunctureArc S a b) : γ.symm.toPath = γ.toPath.symm := by rfl

/-- Pointwise evaluation of `PunctureArc.symm`. -/
@[simp, grind =]
lemma symm_apply (γ : PunctureArc S a b) (t : unitInterval) :
    γ.symm t = γ (unitInterval.symm t) := by rfl

/-- Double reversal recovers the original puncture arc. -/
@[simp, grind =]
theorem symm_symm (γ : PunctureArc S a b) : γ.symm.symm = γ := by ext t; simp

/-- Reversing the constant puncture arc yields the same constant puncture arc. -/
@[simp, grind =]
theorem symm_refl (ha : a ∉ S) : (PunctureArc.refl ha).symm = PunctureArc.refl ha := by
  ext t; rfl

/-- Pushforward `φ ∘ γ` of a puncture arc along a homeomorphism `φ : X ≃ₜ Y`. -/
@[expose]
protected noncomputable def map {Y : Type*} [TopologicalSpace Y] (γ : PunctureArc S a b)
    (φ : X ≃ₜ Y) : PunctureArc (φ '' S) (φ a) (φ b) where
  toPath := γ.toPath.map φ.continuous
  interior_disjoint' t ht0 ht1 := by
    rintro ⟨x, hxS, hx⟩; exact γ.interior_disjoint' t ht0 ht1 (φ.injective hx ▸ hxS)

/-- Underlying path of a pushed-forward puncture arc. -/
lemma map_def {Y : Type*} [TopologicalSpace Y] (γ : PunctureArc S a b) (φ : X ≃ₜ Y) :
    (γ.map φ).toPath = γ.toPath.map φ.continuous := by rfl

/-- Pointwise evaluation of `PunctureArc.map`. -/
@[simp, grind =]
lemma map_apply {Y : Type*} [TopologicalSpace Y] (γ : PunctureArc S a b) (φ : X ≃ₜ Y)
    (t : unitInterval) : γ.map φ t = φ (γ t) := by rfl

/-- Pushforward along a homeomorphism commutes with arc reversal. -/
@[simp, grind =]
theorem map_symm {Y : Type*} [TopologicalSpace Y] (γ : PunctureArc S a b) (φ : X ≃ₜ Y) :
    γ.symm.map φ = (γ.map φ).symm := by ext t; rfl

end Basic

end PunctureArc

section RelHomotopy

variable {X : Type*} [TopologicalSpace X] {S : Set X} {a b : X}

/-- Relative homotopy between puncture arcs `γ₁, γ₂ : PunctureArc S a b` fixing both endpoints
`a, b` and avoiding `S` for all interior times `t ∈ (0, 1)`. -/
def AreRelHomotopicPunctureArcs (γ₁ γ₂ : PunctureArc S a b) : Prop :=
  ∃ H : C(unitInterval × unitInterval, X),
    (∀ t, H (0, t) = γ₁ t) ∧ (∀ t, H (1, t) = γ₂ t) ∧
    (∀ s, H (s, 0) = a) ∧ (∀ s, H (s, 1) = b) ∧
    (∀ s t, t ≠ 0 → t ≠ 1 → H (s, t) ∉ S)

/-- Definitional unfolding of `AreRelHomotopicPunctureArcs`. -/
theorem areRelHomotopicPunctureArcs_def (γ₁ γ₂ : PunctureArc S a b) :
    AreRelHomotopicPunctureArcs γ₁ γ₂ =
      (∃ H : C(unitInterval × unitInterval, X),
        (∀ t, H (0, t) = γ₁ t) ∧ (∀ t, H (1, t) = γ₂ t) ∧
        (∀ s, H (s, 0) = a) ∧ (∀ s, H (s, 1) = b) ∧
        (∀ s t, t ≠ 0 → t ≠ 1 → H (s, t) ∉ S)) := by rfl

/-- Characterization of `AreRelHomotopicPunctureArcs` in terms of continuous relative homotopies. -/
theorem areRelHomotopicPunctureArcs_iff (γ₁ γ₂ : PunctureArc S a b) :
    AreRelHomotopicPunctureArcs γ₁ γ₂ ↔
      ∃ H : C(unitInterval × unitInterval, X),
        (∀ t, H (0, t) = γ₁ t) ∧ (∀ t, H (1, t) = γ₂ t) ∧
        (∀ s, H (s, 0) = a) ∧ (∀ s, H (s, 1) = b) ∧
        (∀ s t, t ≠ 0 → t ≠ 1 → H (s, t) ∉ S) := by exact Iff.rfl

/-- Reflexivity of `AreRelHomotopicPunctureArcs` via the constant homotopy. -/
theorem AreRelHomotopicPunctureArcs.refl (γ : PunctureArc S a b) :
    AreRelHomotopicPunctureArcs γ γ :=
  ⟨⟨fun p ↦ γ p.2, γ.continuous.comp continuous_snd⟩,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ γ.source, fun _ ↦ γ.target,
    fun _ _ ht0 ht1 ↦ γ.interior_disjoint ht0 ht1⟩

/-- Symmetry of `AreRelHomotopicPunctureArcs` via time reversal `s ↦ 1 - s`. -/
theorem AreRelHomotopicPunctureArcs.symm {γ₁ γ₂ : PunctureArc S a b}
    (h : AreRelHomotopicPunctureArcs γ₁ γ₂) : AreRelHomotopicPunctureArcs γ₂ γ₁ := by
  rcases h with ⟨H, h0, h1, ha, hb, hS⟩
  exact ⟨⟨fun p ↦ H (unitInterval.symm p.1, p.2),
      H.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩,
    fun t ↦ by simpa using h1 t, fun t ↦ by simpa using h0 t,
    fun s ↦ ha _, fun s ↦ hb _, fun s t ht0 ht1 ↦ hS _ t ht0 ht1⟩

/-- Transitivity of `AreRelHomotopicPunctureArcs` via piecewise-linear concatenation. -/
theorem AreRelHomotopicPunctureArcs.trans {γ₁ γ₂ γ₃ : PunctureArc S a b}
    (h₁ : AreRelHomotopicPunctureArcs γ₁ γ₂) (h₂ : AreRelHomotopicPunctureArcs γ₂ γ₃) :
    AreRelHomotopicPunctureArcs γ₁ γ₃ := by
  rcases h₁ with ⟨H₁, h10, h11, ha1, hb1, hS1⟩
  rcases h₂ with ⟨H₂, h20, h21, ha2, hb2, hS2⟩
  let sL : I → I := fun s ↦ ⟨2 * min (s : ℝ) (1 / 2),
    ⟨mul_nonneg zero_le_two (le_min s.2.1 (by norm_num)),
      by linarith [min_le_right (s : ℝ) (1 / 2)]⟩⟩
  let sR : I → I := fun s ↦ ⟨2 * max (1 / 2 : ℝ) (s : ℝ) - 1,
    ⟨by linarith [le_max_left (1 / 2 : ℝ) (s : ℝ)],
      by linarith [max_le (by norm_num : (1 / 2 : ℝ) ≤ 1) s.2.2]⟩⟩
  have hsL_cont : Continuous sL := Continuous.subtype_mk
    (continuous_const.mul (continuous_subtype_val.min continuous_const)) _
  have hsR_cont : Continuous sR := Continuous.subtype_mk
    ((continuous_const.mul (continuous_const.max continuous_subtype_val)).sub continuous_const) _
  let F : I × I → X := fun p ↦
    if (p.1 : ℝ) ≤ 1 / 2 then H₁ (sL p.1, p.2) else H₂ (sR p.1, p.2)
  have hF_cont : Continuous F := by
    refine Continuous.if_le
      (H₁.continuous.comp ((hsL_cont.comp continuous_fst).prodMk continuous_snd))
      (H₂.continuous.comp ((hsR_cont.comp continuous_fst).prodMk continuous_snd))
      (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp ↦ ?_
    have hs1 : sL p.1 = 1 := by ext; simp [sL, hp]
    have hs0 : sR p.1 = 0 := by ext; simp [sR, hp]
    rw [hs1, hs0, h11 p.2, h20 p.2]
  refine ⟨⟨F, hF_cont⟩, fun t ↦ ?_, fun t ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s t ht0 ht1 ↦ ?_⟩
  · have hs0 : sL 0 = 0 := by ext; simp [sL]
    dsimp [F]; rw [ite_eq_left_iff.mpr (fun h ↦ (h (by norm_num)).elim), hs0, h10 t]
  · have hs1 : sR 1 = 1 := by ext; norm_num [sR]
    dsimp [F]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num)), hs1, h21 t]
  · dsimp [F]; split_ifs <;> [exact ha1 _; exact ha2 _]
  · dsimp [F]; split_ifs <;> [exact hb1 _; exact hb2 _]
  · dsimp [F]; split_ifs <;> [exact hS1 _ t ht0 ht1; exact hS2 _ t ht0 ht1]

/-- Pushforward along a homeomorphism preserves relative homotopy of puncture arcs. -/
theorem AreRelHomotopicPunctureArcs.map {Y : Type*} [TopologicalSpace Y]
    {γ₁ γ₂ : PunctureArc S a b} (h : AreRelHomotopicPunctureArcs γ₁ γ₂) (φ : X ≃ₜ Y) :
    AreRelHomotopicPunctureArcs (γ₁.map φ) (γ₂.map φ) := by
  rcases h with ⟨H, h0, h1, ha, hb, hS⟩
  refine ⟨⟨fun p ↦ φ (H p), φ.continuous.comp H.continuous⟩,
    fun t ↦ congrArg φ (h0 t), fun t ↦ congrArg φ (h1 t),
    fun s ↦ congrArg φ (ha s), fun s ↦ congrArg φ (hb s), fun s t ht0 ht1 ↦ ?_⟩
  rintro ⟨x, hxS, hx⟩; exact hS s t ht0 ht1 (φ.injective hx ▸ hxS)

/-- Reversing both puncture arcs preserves relative homotopy. -/
theorem AreRelHomotopicPunctureArcs.symm_arc {γ₁ γ₂ : PunctureArc S a b}
    (h : AreRelHomotopicPunctureArcs γ₁ γ₂) : AreRelHomotopicPunctureArcs γ₁.symm γ₂.symm := by
  rcases h with ⟨H, h0, h1, ha, hb, hS⟩
  refine ⟨⟨fun p ↦ H (p.1, unitInterval.symm p.2),
      H.continuous.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))⟩,
    fun t ↦ h0 (unitInterval.symm t), fun t ↦ h1 (unitInterval.symm t),
    fun s ↦ by simpa using hb s, fun s ↦ by simpa using ha s, fun s t ht0 ht1 ↦ ?_⟩
  exact hS s (unitInterval.symm t)
    (fun h ↦ ht1 (by simpa using congrArg unitInterval.symm h))
    (fun h ↦ ht0 (by simpa using congrArg unitInterval.symm h))

/-- Equivalence setoid on `PunctureArc S a b` induced by `AreRelHomotopicPunctureArcs`. -/
@[expose]
def punctureArcSetoid (S : Set X) (a b : X) :
    Setoid (PunctureArc S a b) where
  r := AreRelHomotopicPunctureArcs
  iseqv := ⟨AreRelHomotopicPunctureArcs.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Definitional unfolding of `(punctureArcSetoid S a b).r`. -/
lemma punctureArcSetoid_def (S : Set X) (a b : X) :
    (punctureArcSetoid S a b).r = AreRelHomotopicPunctureArcs := by rfl

/-- Equivalence characterization for `punctureArcSetoid`. -/
@[simp, grind =]
lemma punctureArcSetoid_r_iff (γ₁ γ₂ : PunctureArc S a b) :
    (punctureArcSetoid S a b).r γ₁ γ₂ ↔ AreRelHomotopicPunctureArcs γ₁ γ₂ := by exact Iff.rfl

/-- Relative homotopy classes of puncture arcs from `a` to `b` avoiding `S` on `(0, 1)`. -/
@[expose]
def RelPathHomotopyClass (S : Set X) (a b : X) : Type _ :=
  Quotient (punctureArcSetoid S a b)

namespace RelPathHomotopyClass

/-- Quotient map from `PunctureArc S a b` to `RelPathHomotopyClass S a b`. -/
@[expose]
def mk (γ : PunctureArc S a b) : RelPathHomotopyClass S a b :=
  Quotient.mk (punctureArcSetoid S a b) γ

/-- Definitional unfolding of `RelPathHomotopyClass.mk`. -/
lemma mk_def (γ : PunctureArc S a b) :
    RelPathHomotopyClass.mk γ = Quotient.mk (punctureArcSetoid S a b) γ := by rfl

/-- Two puncture arcs represent the same class iff they are relatively homotopic. -/
@[simp, grind =]
lemma mk_eq_mk_iff (γ₁ γ₂ : PunctureArc S a b) :
    RelPathHomotopyClass.mk γ₁ = RelPathHomotopyClass.mk γ₂ ↔
      AreRelHomotopicPunctureArcs γ₁ γ₂ := by
  exact Quotient.eq (r := punctureArcSetoid S a b)

/-- Functorial pushforward of a relative puncture-arc homotopy class along a homeomorphism. -/
noncomputable def map {Y : Type*} [TopologicalSpace Y] (c : RelPathHomotopyClass S a b)
    (φ : X ≃ₜ Y) : RelPathHomotopyClass (φ '' S) (φ a) (φ b) :=
  Quotient.liftOn c (fun γ ↦ RelPathHomotopyClass.mk (γ.map φ)) fun _ _ h ↦
    (mk_eq_mk_iff _ _).mpr (h.map φ)

/-- Definitional unfolding of `RelPathHomotopyClass.map`. -/
lemma map_def {Y : Type*} [TopologicalSpace Y] (c : RelPathHomotopyClass S a b) (φ : X ≃ₜ Y) :
    c.map φ = Quotient.liftOn c (fun γ ↦ RelPathHomotopyClass.mk (γ.map φ)) fun _ _ h ↦
      (mk_eq_mk_iff _ _).mpr (h.map φ) := by rfl

/-- Pushforward of a quotient class `RelPathHomotopyClass.mk γ`. -/
@[simp, grind =]
lemma map_mk {Y : Type*} [TopologicalSpace Y] (γ : PunctureArc S a b) (φ : X ≃ₜ Y) :
    (RelPathHomotopyClass.mk γ).map φ = RelPathHomotopyClass.mk (γ.map φ) := by rfl

/-- Reversal of a relative puncture-arc homotopy class. -/
protected noncomputable def symm (c : RelPathHomotopyClass S a b) :
    RelPathHomotopyClass S b a :=
  Quotient.liftOn c (fun γ ↦ RelPathHomotopyClass.mk γ.symm) fun _ _ h ↦
    (mk_eq_mk_iff _ _).mpr h.symm_arc

/-- Definitional unfolding of `RelPathHomotopyClass.symm`. -/
lemma symm_def (c : RelPathHomotopyClass S a b) :
    c.symm = Quotient.liftOn c (fun γ ↦ RelPathHomotopyClass.mk γ.symm) fun _ _ h ↦
      (mk_eq_mk_iff _ _).mpr h.symm_arc := by rfl

/-- Reversal of a quotient class `RelPathHomotopyClass.mk γ`. -/
@[simp, grind =]
lemma symm_mk (γ : PunctureArc S a b) :
    (RelPathHomotopyClass.mk γ).symm = RelPathHomotopyClass.mk γ.symm := by rfl

/-- Reversal of relative puncture-arc homotopy classes is an involution. -/
@[simp, grind =]
theorem symm_symm (c : RelPathHomotopyClass S a b) : c.symm.symm = c := by
  induction c using Quotient.ind with
  | _ γ => exact congrArg RelPathHomotopyClass.mk γ.symm_symm

/-- Constant relative puncture-arc homotopy class at a point `a ∉ S`. -/
protected noncomputable def refl (ha : a ∉ S) : RelPathHomotopyClass S a a :=
  RelPathHomotopyClass.mk (PunctureArc.refl ha)

/-- Definitional unfolding of `RelPathHomotopyClass.refl`. -/
lemma refl_def (ha : a ∉ S) :
    RelPathHomotopyClass.refl ha = RelPathHomotopyClass.mk (PunctureArc.refl ha) := by rfl

/-- Non-emptiness witness: whenever `a ∉ S`, `RelPathHomotopyClass S a a` is nonempty. -/
theorem nonempty_of_notMem (ha : a ∉ S) : Nonempty (RelPathHomotopyClass S a a) :=
  ⟨RelPathHomotopyClass.refl ha⟩

/-- Path-homotopic loops in `↥Sᶜ` induce the same relative puncture-arc homotopy class. -/
theorem mk_eq_of_pathHomotopic (ha : a ∉ S)
    {p₁ p₂ : Path (⟨a, ha⟩ : ↥Sᶜ) ⟨a, ha⟩} (h : Path.Homotopic p₁ p₂) :
    RelPathHomotopyClass.mk ⟨p₁.map continuous_subtype_val, fun t _ _ ↦ (p₁ t).2⟩ =
      RelPathHomotopyClass.mk ⟨p₂.map continuous_subtype_val, fun t _ _ ↦ (p₂ t).2⟩ := by
  rcases h with ⟨F⟩
  rw [RelPathHomotopyClass.mk_eq_mk_iff]
  exact ⟨⟨fun q ↦ (F q).1, continuous_subtype_val.comp F.continuous⟩,
    fun t ↦ congrArg Subtype.val (F.apply_zero t), fun t ↦ congrArg Subtype.val (F.apply_one t),
    fun s ↦ congrArg Subtype.val (F.source s), fun s ↦ congrArg Subtype.val (F.target s),
    fun s t _ _ ↦ (F (s, t)).2⟩

end RelPathHomotopyClass

/-- Canonical map from the fundamental group $\pi_1(X \setminus S, a)$ into
`RelPathHomotopyClass S a a` for any basepoint `a ∉ S`. -/
noncomputable def puncturedLoopClass (ha : a ∉ S) :
    FundamentalGroup (↥Sᶜ) ⟨a, ha⟩ → RelPathHomotopyClass S a a :=
  fun α ↦ Quotient.liftOn α.toPath
    (fun p ↦ RelPathHomotopyClass.mk ⟨p.map continuous_subtype_val, fun t _ _ ↦ (p t).2⟩)
    (fun _ _ h ↦ RelPathHomotopyClass.mk_eq_of_pathHomotopic ha h)

/-- Definitional unfolding of `puncturedLoopClass`. -/
lemma puncturedLoopClass_def (ha : a ∉ S) (α : FundamentalGroup (↥Sᶜ) ⟨a, ha⟩) :
    puncturedLoopClass ha α =
      Quotient.liftOn α.toPath
        (fun p ↦ RelPathHomotopyClass.mk ⟨p.map continuous_subtype_val, fun t _ _ ↦ (p t).2⟩)
        (fun _ _ h ↦ RelPathHomotopyClass.mk_eq_of_pathHomotopic ha h) := by rfl

/-- Evaluation of `puncturedLoopClass` on `FundamentalGroup.fromPath ⟦p⟧`. -/
@[grind =]
lemma puncturedLoopClass_fromPath (ha : a ∉ S) (p : Path (⟨a, ha⟩ : ↥Sᶜ) ⟨a, ha⟩) :
    puncturedLoopClass ha (FundamentalGroup.fromPath ⟦p⟧) =
      RelPathHomotopyClass.mk ⟨p.map continuous_subtype_val, fun t _ _ ↦ (p t).2⟩ := by rfl

/-- `puncturedLoopClass` sends `1` to `RelPathHomotopyClass.refl ha`. -/
@[simp, grind =]
theorem puncturedLoopClass_one (ha : a ∉ S) :
    puncturedLoopClass ha 1 = RelPathHomotopyClass.refl ha := by
  change RelPathHomotopyClass.mk
    ⟨(Path.refl (⟨a, ha⟩ : ↥Sᶜ)).map continuous_subtype_val, _⟩ = RelPathHomotopyClass.refl ha
  rw [RelPathHomotopyClass.refl_def]
  congr 1

end RelHomotopy

end PunctureArcs

/-! ### 2. Puncture-Arc Classes, Mapping-Class Actions, and Loop–Arc Concatenation -/

section PunctureArcClasses

open Homeomorph (RelMappingClassGroup)

/-- Relative homotopy classes $\pi_1(X \setminus S, S, x_0)$ of puncture arcs from `x₀` into the
puncture locus `S`, indexed by their terminal puncture `b : ↥S`. -/
@[expose]
def PunctureArcClass {X : Type*} [TopologicalSpace X] (S : Set X) (x₀ : X) : Type _ :=
  Σ b : ↥S, RelPathHomotopyClass S x₀ b.1

/-- Definitional unfolding of `PunctureArcClass`. -/
lemma punctureArcClass_def {X : Type*} [TopologicalSpace X] (S : Set X) (x₀ : X) :
    PunctureArcClass S x₀ = Σ b : ↥S, RelPathHomotopyClass S x₀ b.1 := by rfl

/-- Canonical class in `PunctureArcClass S x₀` represented by a concrete puncture arc
`γ : PunctureArc S x₀ b` terminating at `b ∈ S`. -/
@[expose]
def PunctureArcClass.ofArc {X : Type*} [TopologicalSpace X] {S : Set X} {x₀ b : X} (hb : b ∈ S)
    (γ : PunctureArc S x₀ b) : PunctureArcClass S x₀ :=
  ⟨⟨b, hb⟩, RelPathHomotopyClass.mk γ⟩

/-- Definitional unfolding of `PunctureArcClass.ofArc`. -/
lemma PunctureArcClass.ofArc_def {X : Type*} [TopologicalSpace X] {S : Set X} {x₀ b : X}
    (hb : b ∈ S) (γ : PunctureArc S x₀ b) :
    PunctureArcClass.ofArc hb γ = ⟨⟨b, hb⟩, RelPathHomotopyClass.mk γ⟩ := by rfl

/-- First projection of `PunctureArcClass.ofArc`. -/
@[simp, grind =]
lemma PunctureArcClass.ofArc_fst {X : Type*} [TopologicalSpace X] {S : Set X} {x₀ b : X}
    (hb : b ∈ S) (γ : PunctureArc S x₀ b) : (PunctureArcClass.ofArc hb γ).1 = ⟨b, hb⟩ := by rfl

/-- Second projection of `PunctureArcClass.ofArc`. -/
@[simp, grind =]
lemma PunctureArcClass.ofArc_snd {X : Type*} [TopologicalSpace X] {S : Set X} {x₀ b : X}
    (hb : b ∈ S) (γ : PunctureArc S x₀ b) :
    (PunctureArcClass.ofArc hb γ).2 = RelPathHomotopyClass.mk γ := by rfl

/-- Fundamental-group loop class in $\pi_1(X \setminus S, x_0)$ represented by a continuous
loop `α : C(unitInterval, X)` based at `x₀` avoiding `S`. -/
noncomputable def loopClass {X : Type*} [TopologicalSpace X] {S : Set X} {x₀ : X}
    (hx₀ : x₀ ∈ Sᶜ) (α : C(unitInterval, X)) (h0 : α 0 = x₀) (h1 : α 1 = x₀)
    (hS : ∀ t : unitInterval, α t ∈ Sᶜ) : FundamentalGroup (↥Sᶜ) ⟨x₀, hx₀⟩ :=
  FundamentalGroup.fromPath
    ⟦⟨⟨fun t ↦ ⟨α t, hS t⟩, α.continuous.subtype_mk hS⟩, Subtype.ext h0, Subtype.ext h1⟩⟧

/-- Definitional unfolding of `loopClass`. -/
lemma loopClass_def {X : Type*} [TopologicalSpace X] {S : Set X} {x₀ : X} (hx₀ : x₀ ∈ Sᶜ)
    (α : C(unitInterval, X)) (h0 : α 0 = x₀) (h1 : α 1 = x₀)
    (hS : ∀ t : unitInterval, α t ∈ Sᶜ) :
    loopClass hx₀ α h0 h1 hS = FundamentalGroup.fromPath
      ⟦⟨⟨fun t ↦ ⟨α t, hS t⟩, α.continuous.subtype_mk hS⟩, Subtype.ext h0, Subtype.ext h1⟩⟧ := by
  rfl

/-- The constant loop at `x₀ ∈ Sᶜ` represents `1 ∈ π₁(↥Sᶜ, ⟨x₀, hx₀⟩)`. -/
@[simp, grind =]
theorem loopClass_const {X : Type*} [TopologicalSpace X] {S : Set X} {x₀ : X} (hx₀ : x₀ ∈ Sᶜ) :
    loopClass hx₀ (ContinuousMap.const unitInterval x₀) rfl rfl (fun _ ↦ hx₀) = 1 := by rfl

/-- Compatibility between `loopClass` and `puncturedLoopClass`. -/
theorem puncturedLoopClass_loopClass {X : Type*} [TopologicalSpace X] {S : Set X} {x₀ : X}
    (hx₀ : x₀ ∈ Sᶜ) (α : C(unitInterval, X)) (h0 : α 0 = x₀) (h1 : α 1 = x₀)
    (hS : ∀ t : unitInterval, α t ∈ Sᶜ) :
    puncturedLoopClass hx₀ (loopClass hx₀ α h0 h1 hS) =
      RelPathHomotopyClass.mk ⟨⟨α, h0, h1⟩, fun t _ _ ↦ hS t⟩ := by
  rw [loopClass_def, puncturedLoopClass_fromPath]; rfl

section CanonicalMcgActions

variable {X : Type*} [TopologicalSpace X] {S Y : Set X} (hSY : S ⊆ Y) {x₀ : X} (hx₀Y : x₀ ∈ Y)

/-- Canonical homomorphism from the relative mapping class group
`Homeomorph.RelMappingClassGroup X Y` to `MulAut (FundamentalGroup (↥Sᶜ) ⟨x₀, hx₀⟩)` induced by
pushing loops forward along relative homeomorphisms (`S ⊆ Y`, `x₀ ∈ Y ∩ Sᶜ`). -/
noncomputable def mcgActLoopHom (hx₀ : x₀ ∈ Sᶜ) :
    RelMappingClassGroup X Y →* MulAut (FundamentalGroup (↥Sᶜ) ⟨x₀, hx₀⟩) :=
  let hnotMem (ψ : fixingSubgroup (X ≃ₜ X) Y) {z : X} (hz : z ∉ S) :
      (ψ : X ≃ₜ X) z ∉ S := fun hmem ↦ hz <|
    ψ.1.injective ((mem_fixingSubgroup_iff (X ≃ₜ X)).mp ψ.2 _ (hSY hmem)).symm ▸ hmem
  let pushPath (ψ : fixingSubgroup (X ≃ₜ X) Y)
      (p : Path (⟨x₀, hx₀⟩ : ↥Sᶜ) ⟨x₀, hx₀⟩) : Path (⟨x₀, hx₀⟩ : ↥Sᶜ) ⟨x₀, hx₀⟩ :=
    { toFun := fun t ↦ ⟨(ψ : X ≃ₜ X) (p t).1, hnotMem ψ (p t).2⟩
      continuous_toFun :=
        (ψ.1.continuous.comp (continuous_subtype_val.comp p.continuous)).subtype_mk _
      source' := Subtype.ext <| by
        change (ψ : X ≃ₜ X) (p 0).1 = x₀; rw [p.source]
        exact (mem_fixingSubgroup_iff (X ≃ₜ X)).mp ψ.2 x₀ hx₀Y
      target' := Subtype.ext <| by
        change (ψ : X ≃ₜ X) (p 1).1 = x₀; rw [p.target]
        exact (mem_fixingSubgroup_iff (X ≃ₜ X)).mp ψ.2 x₀ hx₀Y }
  let pushFun (ψ : fixingSubgroup (X ≃ₜ X) Y)
      (α : FundamentalGroup (↥Sᶜ) ⟨x₀, hx₀⟩) : FundamentalGroup (↥Sᶜ) ⟨x₀, hx₀⟩ :=
    FundamentalGroup.fromPath <| Quotient.liftOn α.toPath (fun p ↦ ⟦pushPath ψ p⟧) <| by
      rintro p₁ p₂ ⟨F⟩
      refine Quotient.sound ⟨{
        toFun := fun q ↦ ⟨(ψ : X ≃ₜ X) (F q).1, hnotMem ψ (F q).2⟩
        continuous_toFun :=
          (ψ.1.continuous.comp (continuous_subtype_val.comp F.continuous)).subtype_mk _
        map_zero_left := fun t ↦ Subtype.ext (congrArg (fun x : ↥Sᶜ ↦ ψ.1 x.1) (F.apply_zero t))
        map_one_left := fun t ↦ Subtype.ext (congrArg (fun x : ↥Sᶜ ↦ ψ.1 x.1) (F.apply_one t))
        prop' := fun s t ht ↦ by
          rcases ht with rfl | rfl
          · exact Subtype.ext <| (congrArg (fun x : ↥Sᶜ ↦ ψ.1 x.1) (F.source s)).trans
              (congrArg (fun x : ↥Sᶜ ↦ ψ.1 x.1) p₁.source).symm
          · exact Subtype.ext <| (congrArg (fun x : ↥Sᶜ ↦ ψ.1 x.1) (F.target s)).trans
              (congrArg (fun x : ↥Sᶜ ↦ ψ.1 x.1) p₁.target).symm }⟩
  let pushAut (ψ : fixingSubgroup (X ≃ₜ X) Y) :
      MulAut (FundamentalGroup (↥Sᶜ) ⟨x₀, hx₀⟩) :=
    { toFun := pushFun ψ, invFun := pushFun ψ⁻¹
      left_inv := fun ⟨q⟩ ↦ Quotient.inductionOn (s := Path.Homotopic.setoid _ _) q fun p ↦
        congrArg (fun r : Path _ _ ↦ FundamentalGroup.fromPath ⟦r⟧)
          (by ext t; exact ψ.1.symm_apply_apply (p t).1)
      right_inv := fun ⟨q⟩ ↦ Quotient.inductionOn (s := Path.Homotopic.setoid _ _) q fun p ↦
        congrArg (fun r : Path _ _ ↦ FundamentalGroup.fromPath ⟦r⟧)
          (by ext t; exact ψ.1.apply_symm_apply (p t).1)
      map_mul' := fun ⟨q₁⟩ ⟨q₂⟩ ↦
        Quotient.inductionOn₂ (s₁ := Path.Homotopic.setoid _ _) (s₂ := Path.Homotopic.setoid _ _)
          q₁ q₂ fun p₁ p₂ ↦ congrArg (fun r : Path _ _ ↦ FundamentalGroup.fromPath ⟦r⟧) <| by
            ext t; dsimp only [pushPath, Path.coe_mk_mk]
            rw [Path.trans_apply, Path.trans_apply]; split_ifs <;> rfl }
  let pushAutHom :
      fixingSubgroup (X ≃ₜ X) Y →* MulAut (FundamentalGroup (↥Sᶜ) ⟨x₀, hx₀⟩) :=
    { toFun := pushAut
      map_one' := MulEquiv.ext fun ⟨q⟩ ↦ Quotient.inductionOn (s := Path.Homotopic.setoid _ _) q
        fun _ ↦ congrArg (fun r : Path _ _ ↦ FundamentalGroup.fromPath ⟦r⟧) (by ext t; rfl)
      map_mul' := fun _ _ ↦ MulEquiv.ext fun ⟨q⟩ ↦
        Quotient.inductionOn (s := Path.Homotopic.setoid _ _) q fun _ ↦
          congrArg (fun r : Path _ _ ↦ FundamentalGroup.fromPath ⟦r⟧) (by ext t; rfl) }
  QuotientGroup.lift (Homeomorph.relIsotopyIdentitySubgroup X Y) pushAutHom <|
    fun ψ hψ ↦ by
      obtain ⟨Φ, hfst, hfix, h0, h1⟩ :=
        (Homeomorph.mem_relIsotopyIdentitySubgroup_iff (X := X)).mp hψ
      refine MulEquiv.ext fun ⟨q⟩ ↦ Quotient.inductionOn (s := Path.Homotopic.setoid _ _) q fun p ↦
        congrArg FundamentalGroup.fromPath (Quotient.sound ?_).symm
      refine ⟨{
        toFun := fun x ↦ ⟨(Φ (x.1, (p x.2).1)).2, fun hmem ↦ (p x.2).2 <| by
          have hA : Φ (x.1, (p x.2).1) = (x.1, (Φ (x.1, (p x.2).1)).2) := Prod.ext (hfst _ _) rfl
          have hB : Φ (x.1, (Φ (x.1, (p x.2).1)).2) = (x.1, (Φ (x.1, (p x.2).1)).2) :=
            Prod.ext (hfst _ _) (hfix x.1 _ (hSY hmem))
          have hC : (p x.2).1 = (Φ (x.1, (p x.2).1)).2 :=
            congrArg Prod.snd (Φ.injective (hA.trans hB.symm))
          exact hC.symm ▸ hmem⟩
        continuous_toFun := (continuous_snd.comp (Φ.continuous.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp
            (p.continuous.comp continuous_snd))))).subtype_mk _
        map_zero_left := fun t ↦ Subtype.ext (h0 (p t).1)
        map_one_left := fun t ↦ Subtype.ext (h1 (p t).1)
        prop' := fun s t ht ↦ by
          rcases ht with rfl | rfl
          · exact Subtype.ext <| by
              change (Φ (s, (p 0).1)).2 = (p 0).1; rw [p.source]; exact hfix s x₀ hx₀Y
          · exact Subtype.ext <| by
              change (Φ (s, (p 1).1)).2 = (p 1).1; rw [p.target]; exact hfix s x₀ hx₀Y }⟩

/-- Canonical action of `Homeomorph.RelMappingClassGroup X Y` on
`FundamentalGroup (↥Sᶜ) ⟨x₀, hx₀⟩` for `S ⊆ Y` and `x₀ ∈ Y ∩ Sᶜ`. -/
noncomputable def mcgActLoop (hx₀ : x₀ ∈ Sᶜ) (c : RelMappingClassGroup X Y)
    (α : FundamentalGroup (↥Sᶜ) ⟨x₀, hx₀⟩) : FundamentalGroup (↥Sᶜ) ⟨x₀, hx₀⟩ :=
  mcgActLoopHom hSY hx₀Y hx₀ c α

/-- Definitional unfolding of `mcgActLoop`. -/
lemma mcgActLoop_def (hx₀ : x₀ ∈ Sᶜ) (c : RelMappingClassGroup X Y)
    (α : FundamentalGroup (↥Sᶜ) ⟨x₀, hx₀⟩) :
    mcgActLoop hSY hx₀Y hx₀ c α = mcgActLoopHom hSY hx₀Y hx₀ c α := by rfl

/-- Identity mapping class acts trivially on fundamental-group loop classes. -/
@[simp, grind =]
theorem mcgActLoop_one (hx₀ : x₀ ∈ Sᶜ) (α : FundamentalGroup (↥Sᶜ) ⟨x₀, hx₀⟩) :
    mcgActLoop hSY hx₀Y hx₀ 1 α = α := by
  rw [mcgActLoop_def, map_one, MulAut.one_apply]

/-- Every mapping class fixes the trivial loop `1`. -/
@[simp, grind =]
theorem mcgActLoop_map_one (hx₀ : x₀ ∈ Sᶜ) (c : RelMappingClassGroup X Y) :
    mcgActLoop hSY hx₀Y hx₀ c 1 = 1 :=
  map_one (mcgActLoopHom hSY hx₀Y hx₀ c)

/-- Multiplicativity of the mapping-class group action on loop classes. -/
@[simp, grind =]
theorem mcgActLoop_mul (hx₀ : x₀ ∈ Sᶜ) (c₁ c₂ : RelMappingClassGroup X Y)
    (α : FundamentalGroup (↥Sᶜ) ⟨x₀, hx₀⟩) :
    mcgActLoop hSY hx₀Y hx₀ (c₁ * c₂) α =
      mcgActLoop hSY hx₀Y hx₀ c₁ (mcgActLoop hSY hx₀Y hx₀ c₂ α) := by
  rw [mcgActLoop_def, map_mul, MulAut.mul_apply]; rfl

/-- Each mapping class acts by a group homomorphism on `FundamentalGroup (↥Sᶜ) ⟨x₀, hx₀⟩`. -/
@[simp, grind =]
theorem mcgActLoop_map_mul (hx₀ : x₀ ∈ Sᶜ) (c : RelMappingClassGroup X Y)
    (α₁ α₂ : FundamentalGroup (↥Sᶜ) ⟨x₀, hx₀⟩) :
    mcgActLoop hSY hx₀Y hx₀ c (α₁ * α₂) =
      mcgActLoop hSY hx₀Y hx₀ c α₁ * mcgActLoop hSY hx₀Y hx₀ c α₂ :=
  map_mul (mcgActLoopHom hSY hx₀Y hx₀ c) α₁ α₂

/-- Left inverse cancellation for `mcgActLoop`. -/
@[simp, grind =]
theorem mcgActLoop_inv_mul_cancel (hx₀ : x₀ ∈ Sᶜ) (c : RelMappingClassGroup X Y)
    (α : FundamentalGroup (↥Sᶜ) ⟨x₀, hx₀⟩) :
    mcgActLoop hSY hx₀Y hx₀ c⁻¹ (mcgActLoop hSY hx₀Y hx₀ c α) = α := by
  rw [← mcgActLoop_mul, inv_mul_cancel, mcgActLoop_one]

/-- Right inverse cancellation for `mcgActLoop`. -/
@[simp, grind =]
theorem mcgActLoop_mul_inv_cancel (hx₀ : x₀ ∈ Sᶜ) (c : RelMappingClassGroup X Y)
    (α : FundamentalGroup (↥Sᶜ) ⟨x₀, hx₀⟩) :
    mcgActLoop hSY hx₀Y hx₀ c (mcgActLoop hSY hx₀Y hx₀ c⁻¹ α) = α := by
  rw [← mcgActLoop_mul, mul_inv_cancel, mcgActLoop_one]

/-- Explicit action of a concrete mapping class `[ψ]` on a loop class represented by `p`. -/
theorem mcgActLoop_mk_fromPath (hx₀ : x₀ ∈ Sᶜ) (ψ : fixingSubgroup (X ≃ₜ X) Y)
    (p : Path (⟨x₀, hx₀⟩ : ↥Sᶜ) ⟨x₀, hx₀⟩) :
    mcgActLoop hSY hx₀Y hx₀ (RelMappingClassGroup.mk ψ) (FundamentalGroup.fromPath ⟦p⟧) =
      loopClass hx₀
        ⟨fun t ↦ (ψ : X ≃ₜ X) (p t).1,
          ψ.1.continuous.comp (continuous_subtype_val.comp p.continuous)⟩
        (by
          change (ψ : X ≃ₜ X) (p 0).1 = x₀; rw [p.source]
          exact (mem_fixingSubgroup_iff (X ≃ₜ X)).mp ψ.2 x₀ hx₀Y)
        (by
          change (ψ : X ≃ₜ X) (p 1).1 = x₀; rw [p.target]
          exact (mem_fixingSubgroup_iff (X ≃ₜ X)).mp ψ.2 x₀ hx₀Y)
        (fun t hmem ↦ (p t).2 <|
          ψ.1.injective ((mem_fixingSubgroup_iff (X ≃ₜ X)).mp ψ.2 _
            (hSY hmem)).symm ▸ hmem) := by rfl

/-- Canonical action of `Homeomorph.RelMappingClassGroup X Y` on puncture-arc classes
`PunctureArcClass S x₀` for `S ⊆ Y` and `x₀ ∈ Y`, induced by pushing arcs forward along relative
homeomorphisms. -/
noncomputable def mcgActArc (c : RelMappingClassGroup X Y) (β : PunctureArcClass S x₀) :
    PunctureArcClass S x₀ :=
  let hnotMem (ψ : fixingSubgroup (X ≃ₜ X) Y) {z : X} (hz : z ∉ S) :
      (ψ : X ≃ₜ X) z ∉ S := fun hmem ↦ hz <|
    ψ.1.injective ((mem_fixingSubgroup_iff (X ≃ₜ X)).mp ψ.2 _ (hSY hmem)).symm ▸ hmem
  let pushArc (ψ : fixingSubgroup (X ≃ₜ X) Y) {b : X} (hb : b ∈ S)
      (γ : PunctureArc S x₀ b) : PunctureArc S x₀ b :=
    { toFun := fun t ↦ (ψ : X ≃ₜ X) (γ t)
      continuous_toFun := ψ.1.continuous.comp γ.continuous
      source' := by
        rw [γ.source]; exact (mem_fixingSubgroup_iff (X ≃ₜ X)).mp ψ.2 x₀ hx₀Y
      target' := by
        rw [γ.target]; exact (mem_fixingSubgroup_iff (X ≃ₜ X)).mp ψ.2 b (hSY hb)
      interior_disjoint' := fun t ht0 ht1 ↦ hnotMem ψ (γ.interior_disjoint ht0 ht1) }
  let pushCls (ψ : fixingSubgroup (X ≃ₜ X) Y) : PunctureArcClass S x₀ :=
    ⟨β.1, Quotient.liftOn β.2 (fun γ ↦ RelPathHomotopyClass.mk (pushArc ψ β.1.2 γ)) <| by
      rintro γ₁ γ₂ ⟨H, h0, h1, ha, hb', hS⟩
      exact (RelPathHomotopyClass.mk_eq_mk_iff _ _).mpr
        ⟨⟨fun q ↦ (ψ : X ≃ₜ X) (H q), ψ.1.continuous.comp H.continuous⟩,
          fun t ↦ congrArg ψ.1 (h0 t), fun t ↦ congrArg ψ.1 (h1 t),
          fun s ↦ (congrArg ψ.1 (ha s)).trans
            ((mem_fixingSubgroup_iff (X ≃ₜ X)).mp ψ.2 x₀ hx₀Y),
          fun s ↦ (congrArg ψ.1 (hb' s)).trans
            ((mem_fixingSubgroup_iff (X ≃ₜ X)).mp ψ.2 β.1.1 (hSY β.1.2)),
          fun s t ht0 ht1 ↦ hnotMem ψ (hS s t ht0 ht1)⟩⟩
  Quotient.liftOn c pushCls <| fun ψ₁ ψ₂ hrel ↦ by
    obtain ⟨Φ, hfst, hfix, h0, h1⟩ :=
      Homeomorph.RelMappingClassGroup.mk_eq_mk_iff.mp (Quotient.sound hrel)
    rcases β with ⟨⟨b, hb⟩, cls⟩
    induction cls using Quotient.ind with
    | _ γ =>
      refine Sigma.ext rfl (heq_of_eq ((RelPathHomotopyClass.mk_eq_mk_iff _ _).mpr ?_))
      refine ⟨⟨fun q ↦ (Φ (q.1, γ q.2)).2, continuous_snd.comp (Φ.continuous.comp
          (continuous_fst.prodMk (γ.continuous.comp continuous_snd)))⟩,
        fun t ↦ h0 (γ t), fun t ↦ h1 (γ t),
        fun s ↦ by change (Φ (s, γ 0)).2 = x₀; rw [γ.source]; exact hfix s x₀ hx₀Y,
        fun s ↦ by change (Φ (s, γ 1)).2 = b; rw [γ.target]; exact hfix s b (hSY hb),
        fun s t ht0 ht1 hmem ↦ γ.interior_disjoint ht0 ht1 <| by
          have hA : Φ (s, γ t) = (s, (Φ (s, γ t)).2) := Prod.ext (hfst s _) rfl
          have hB : Φ (s, (Φ (s, γ t)).2) = (s, (Φ (s, γ t)).2) :=
            Prod.ext (hfst s _) (hfix s _ (hSY hmem))
          have hC : γ t = (Φ (s, γ t)).2 := congrArg Prod.snd (Φ.injective (hA.trans hB.symm))
          exact hC.symm ▸ hmem⟩

/-- `mcgActArc` preserves the terminal puncture coordinate. -/
@[simp, grind =]
theorem mcgActArc_fst (c : RelMappingClassGroup X Y) (β : PunctureArcClass S x₀) :
    (mcgActArc hSY hx₀Y c β).1 = β.1 := by
  obtain ⟨ψ, rfl⟩ := RelMappingClassGroup.mk_surjective Y c; rfl

/-- Explicit formula for `mcgActArc` on a representative homeomorphism `ψ` and arc `γ`. -/
@[simp]
theorem mcgActArc_mk (ψ : fixingSubgroup (X ≃ₜ X) Y) {b : X} (hb : b ∈ S)
    (γ : PunctureArc S x₀ b) :
    mcgActArc hSY hx₀Y (RelMappingClassGroup.mk ψ) (PunctureArcClass.ofArc hb γ) =
      PunctureArcClass.ofArc hb
        { toFun := fun t ↦ (ψ : X ≃ₜ X) (γ t)
          continuous_toFun := ψ.1.continuous.comp γ.continuous
          source' := by
            rw [γ.source]
            exact (mem_fixingSubgroup_iff (X ≃ₜ X)).mp ψ.2 x₀ hx₀Y
          target' := by
            rw [γ.target]
            exact (mem_fixingSubgroup_iff (X ≃ₜ X)).mp ψ.2 b (hSY hb)
          interior_disjoint' := fun t ht0 ht1 hmem ↦ γ.interior_disjoint ht0 ht1 <|
            ψ.1.injective ((mem_fixingSubgroup_iff (X ≃ₜ X)).mp ψ.2 _
              (hSY hmem)).symm ▸ hmem } := by rfl

/-- Identity mapping class acts trivially on puncture-arc classes. -/
@[simp, grind =]
theorem mcgActArc_one (β : PunctureArcClass S x₀) : mcgActArc hSY hx₀Y 1 β = β := by
  rcases β with ⟨⟨b, hb⟩, cls⟩
  induction cls using Quotient.ind with
  | _ γ => exact Sigma.ext rfl (heq_of_eq (congrArg RelPathHomotopyClass.mk (by ext t; rfl)))

/-- Multiplicativity of the mapping-class group action on puncture-arc classes. -/
@[simp, grind =]
theorem mcgActArc_mul (c₁ c₂ : RelMappingClassGroup X Y) (β : PunctureArcClass S x₀) :
    mcgActArc hSY hx₀Y (c₁ * c₂) β = mcgActArc hSY hx₀Y c₁ (mcgActArc hSY hx₀Y c₂ β) := by
  obtain ⟨ψ₁, rfl⟩ := RelMappingClassGroup.mk_surjective Y c₁
  obtain ⟨ψ₂, rfl⟩ := RelMappingClassGroup.mk_surjective Y c₂
  rcases β with ⟨⟨b, hb⟩, cls⟩
  induction cls using Quotient.ind with
  | _ γ =>
    rw [← map_mul]
    exact Sigma.ext rfl (heq_of_eq (congrArg RelPathHomotopyClass.mk (by ext t; rfl)))

/-- Left inverse cancellation for `mcgActArc`. -/
@[simp, grind =]
theorem mcgActArc_inv_mul_cancel (c : RelMappingClassGroup X Y) (β : PunctureArcClass S x₀) :
    mcgActArc hSY hx₀Y c⁻¹ (mcgActArc hSY hx₀Y c β) = β := by
  rw [← mcgActArc_mul, inv_mul_cancel, mcgActArc_one]

/-- Right inverse cancellation for `mcgActArc`. -/
@[simp, grind =]
theorem mcgActArc_mul_inv_cancel (c : RelMappingClassGroup X Y) (β : PunctureArcClass S x₀) :
    mcgActArc hSY hx₀Y c (mcgActArc hSY hx₀Y c⁻¹ β) = β := by
  rw [← mcgActArc_mul, mul_inv_cancel, mcgActArc_one]

end CanonicalMcgActions

section ConcatLoopArc

variable {X : Type*} [TopologicalSpace X] {S : Set X} {x₀ : X} (hx₀ : x₀ ∈ Sᶜ)

/-- Canonical concatenation of a loop class `α ∈ π₁(↥Sᶜ, ⟨x₀, hx₀⟩)` (traversed first on
`[0, 1/2]`) followed by a puncture-arc class `β : PunctureArcClass S x₀` (traversed second on
`[1/2, 1]`). -/
noncomputable def concatLoopArc (α : FundamentalGroup (↥Sᶜ) ⟨x₀, hx₀⟩)
    (β : PunctureArcClass S x₀) : PunctureArcClass S x₀ :=
  let join (p : Path (⟨x₀, hx₀⟩ : ↥Sᶜ) ⟨x₀, hx₀⟩) (γ : PunctureArc S x₀ β.1.1) :
      PunctureArc S x₀ β.1.1 :=
    { toPath := (p.map continuous_subtype_val).trans γ.toPath
      interior_disjoint' := fun t _ ht1 ↦ by
        rw [Path.trans_apply]; split_ifs with ht
        · exact (p _).2
        · refine γ.interior_disjoint (fun h0 ↦ ?_) (fun h1 ↦ ?_)
          · have hval : (2 : ℝ) * (t : ℝ) - 1 = 0 := congrArg Subtype.val h0; linarith
          · have hval : (2 : ℝ) * (t : ℝ) - 1 = 1 := congrArg Subtype.val h1
            exact ht1 (Subtype.ext (show (t : ℝ) = 1 by linarith)) }
  ⟨β.1, Quotient.liftOn₂ α.toPath β.2 (fun p γ ↦ RelPathHomotopyClass.mk (join p γ)) <| by
    rintro p₁ γ₁ p₂ γ₂ ⟨F₁⟩ ⟨H₂, h20, h21, ha2, hb2, hS2⟩
    refine (RelPathHomotopyClass.mk_eq_mk_iff _ _).mpr ?_
    let tL : I → I := fun t ↦ ⟨2 * min (t : ℝ) (1 / 2),
      ⟨mul_nonneg zero_le_two (le_min t.2.1 (by norm_num)),
        by linarith [min_le_right (t : ℝ) (1 / 2)]⟩⟩
    let tR : I → I := fun t ↦ ⟨2 * max (1 / 2 : ℝ) (t : ℝ) - 1,
      ⟨by linarith [le_max_left (1 / 2 : ℝ) (t : ℝ)],
        by linarith [max_le (by norm_num : (1 / 2 : ℝ) ≤ 1) t.2.2]⟩⟩
    have htL_cont : Continuous tL := Continuous.subtype_mk
      (continuous_const.mul (continuous_subtype_val.min continuous_const)) _
    have htR_cont : Continuous tR := Continuous.subtype_mk
      ((continuous_const.mul (continuous_const.max continuous_subtype_val)).sub continuous_const) _
    let H : I × I → X := fun q ↦
      if (q.2 : ℝ) ≤ 1 / 2 then (F₁ (q.1, tL q.2)).1 else H₂ (q.1, tR q.2)
    have hH_cont : Continuous H := Continuous.if_le
      (continuous_subtype_val.comp (F₁.continuous.comp
        (continuous_fst.prodMk (htL_cont.comp continuous_snd))))
      (H₂.continuous.comp (continuous_fst.prodMk (htR_cont.comp continuous_snd)))
      (continuous_subtype_val.comp continuous_snd) continuous_const fun q hq ↦ by
        rw [show tL q.2 = 1 by ext; simp [tL, hq], show tR q.2 = 0 by ext; simp [tR, hq],
          F₁.target q.1, ha2 q.1]
    have htL_le (t : I) (ht : (t : ℝ) ≤ 1 / 2) :
        tL t = ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩ := by
      ext; change 2 * min (t : ℝ) (1 / 2) = 2 * (t : ℝ); rw [min_eq_left ht]
    have htR_gt (t : I) (ht : ¬ (t : ℝ) ≤ 1 / 2) :
        tR t = ⟨2 * (t : ℝ) - 1, ⟨by linarith, by linarith [t.2.2]⟩⟩ := by
      ext; change 2 * max (1 / 2 : ℝ) (t : ℝ) - 1 = 2 * (t : ℝ) - 1
      rw [max_eq_right (le_of_not_ge ht)]
    refine ⟨⟨H, hH_cont⟩, fun t ↦ ?_, fun t ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s t _ ht1 ↦ ?_⟩
    · change H (0, t) = ((p₁.map continuous_subtype_val).trans γ₁.toPath) t
      rw [Path.trans_apply]; dsimp only [H]; split_ifs with ht
      · rw [htL_le t ht]; exact congrArg Subtype.val (F₁.apply_zero _)
      · rw [htR_gt t ht, h20]; rfl
    · change H (1, t) = ((p₂.map continuous_subtype_val).trans γ₂.toPath) t
      rw [Path.trans_apply]; dsimp only [H]; split_ifs with ht
      · rw [htL_le t ht]; exact congrArg Subtype.val (F₁.apply_one _)
      · rw [htR_gt t ht, h21]; rfl
    · change H (s, 0) = x₀; dsimp only [H]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h (by norm_num)).elim),
        show tL 0 = 0 by ext; simp [tL], F₁.source s]
    · change H (s, 1) = β.1.1; dsimp only [H]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num)),
        show tR 1 = 1 by ext; norm_num [tR], hb2 s]
    · change H (s, t) ∉ S; dsimp only [H]; split_ifs with ht
      · exact (F₁ (s, tL t)).2
      · refine hS2 s (tR t) (fun h0 ↦ ?_) (fun h1 ↦ ?_)
        · have hval : (2 : ℝ) * max (1 / 2 : ℝ) (t : ℝ) - 1 = 0 := congrArg Subtype.val h0
          rw [max_eq_right (le_of_not_ge ht)] at hval; linarith
        · have hval : (2 : ℝ) * max (1 / 2 : ℝ) (t : ℝ) - 1 = 1 := congrArg Subtype.val h1
          rw [max_eq_right (le_of_not_ge ht)] at hval
          exact ht1 (Subtype.ext (show (t : ℝ) = 1 by linarith))⟩

/-- `concatLoopArc` preserves the terminal puncture coordinate. -/
@[simp, grind =]
theorem concatLoopArc_fst (α : FundamentalGroup (↥Sᶜ) ⟨x₀, hx₀⟩) (β : PunctureArcClass S x₀) :
    (concatLoopArc hx₀ α β).1 = β.1 := by rfl

/-- Prepending the trivial loop class `1` to a puncture-arc class `β` leaves `β` unchanged. -/
@[simp, grind =]
theorem concatLoopArc_one (β : PunctureArcClass S x₀) : concatLoopArc hx₀ 1 β = β := by
  rcases β with ⟨⟨b, hb⟩, cls⟩
  induction cls using Quotient.ind with
  | _ γ =>
    refine Sigma.ext rfl (heq_of_eq ((RelPathHomotopyClass.mk_eq_mk_iff _ _).mpr ?_))
    let τ : I × I → I := fun q ↦
      ⟨max 0 ((2 * (q.2 : ℝ) - (1 - (q.1 : ℝ))) / (1 + (q.1 : ℝ))),
        ⟨le_max_left _ _, max_le zero_le_one <| (div_le_one (by linarith [q.1.2.1])).mpr
          (by linarith [q.2.2.2])⟩⟩
    have hτ_cont : Continuous τ := Continuous.subtype_mk (continuous_const.max <|
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).div
        (continuous_const.add (continuous_subtype_val.comp continuous_fst))
        (fun q ↦ by change (1 : ℝ) + (q.1 : ℝ) ≠ 0; linarith [q.1.2.1])) _
    refine ⟨⟨fun q ↦ γ (τ q), γ.continuous.comp hτ_cont⟩,
      fun t ↦ ?_, fun t ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s t _ ht1 ↦ ?_⟩
    · change γ (τ (0, t)) = ((Path.refl (⟨x₀, hx₀⟩ : ↥Sᶜ) |>.map continuous_subtype_val).trans
        γ.toPath) t
      rw [Path.trans_apply]; split_ifs with ht
      · rw [show τ (0, t) = 0 by
          ext; change max 0 ((2 * (t : ℝ) - (1 - (0 : ℝ))) / (1 + (0 : ℝ))) = 0
          rw [sub_zero, add_zero, div_one]; exact max_eq_left (by linarith), γ.source]; rfl
      · rw [show τ (0, t) = ⟨2 * (t : ℝ) - 1, ⟨by linarith, by linarith [t.2.2]⟩⟩ by
          ext; change max 0 ((2 * (t : ℝ) - (1 - (0 : ℝ))) / (1 + (0 : ℝ))) = 2 * (t : ℝ) - 1
          rw [sub_zero, add_zero, div_one]; exact max_eq_right (by linarith)]; rfl
    · exact congrArg γ (by
        ext; change max 0 ((2 * (t : ℝ) - (1 - 1)) / (1 + 1)) = (t : ℝ)
        rw [show (2 * (t : ℝ) - (1 - 1)) / (1 + 1) = (t : ℝ) by ring, max_eq_right t.2.1])
    · change γ (τ (s, 0)) = x₀
      rw [show τ (s, 0) = 0 by
        ext; change max 0 ((2 * (0 : ℝ) - (1 - (s : ℝ))) / (1 + (s : ℝ))) = 0
        exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith [s.2.2])
          (by linarith [s.2.1])), γ.source]
    · change γ (τ (s, 1)) = b
      rw [show τ (s, 1) = 1 by
        ext; change max 0 ((2 * (1 : ℝ) - (1 - (s : ℝ))) / (1 + (s : ℝ))) = 1
        have h1 : (2 * (1 : ℝ) - (1 - (s : ℝ))) / (1 + (s : ℝ)) = 1 := by
          field_simp [show (1 : ℝ) + (s : ℝ) ≠ 0 by linarith [s.2.1]]; ring
        rw [h1, max_eq_right zero_le_one], γ.target]
    · change γ (τ (s, t)) ∉ S
      have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h ↦ ht1 (Subtype.ext h))
      have hτne1 : τ (s, t) ≠ 1 := fun h ↦ by
        have hval : max 0 ((2 * (t : ℝ) - (1 - (s : ℝ))) / (1 + (s : ℝ))) = 1 :=
          congrArg Subtype.val h
        have hlt : (2 * (t : ℝ) - (1 - (s : ℝ))) / (1 + (s : ℝ)) < 1 :=
          (div_lt_one (by linarith [s.2.1])).mpr (by linarith)
        linarith [max_lt (by norm_num : (0 : ℝ) < 1) hlt]
      by_cases hτ0 : τ (s, t) = 0
      · rw [hτ0, γ.source]; exact hx₀
      · exact γ.interior_disjoint hτ0 hτne1

/-- Associativity of `concatLoopArc` with Mathlib's `FundamentalGroup` multiplication (where
`α₂ * α₁` traverses `α₁` first and `α₂` second):
`concatLoopArc hx₀ (α₂ * α₁) β = concatLoopArc hx₀ α₁ (concatLoopArc hx₀ α₂ β)`. -/
theorem concatLoopArc_mul (α₁ α₂ : FundamentalGroup (↥Sᶜ) ⟨x₀, hx₀⟩)
    (β : PunctureArcClass S x₀) :
    concatLoopArc hx₀ (α₂ * α₁) β = concatLoopArc hx₀ α₁ (concatLoopArc hx₀ α₂ β) := by
  rcases α₁ with ⟨q₁⟩; rcases α₂ with ⟨q₂⟩
  refine Quotient.inductionOn₂ (s₁ := Path.Homotopic.setoid _ _) (s₂ := Path.Homotopic.setoid _ _)
    q₁ q₂ fun p₁ p₂ ↦ ?_
  rcases β with ⟨⟨b, hb⟩, cls⟩
  induction cls using Quotient.ind with
  | _ γ =>
    refine Sigma.ext rfl (heq_of_eq ((RelPathHomotopyClass.mk_eq_mk_iff _ _).mpr ?_))
    let q : PunctureArc S x₀ b :=
      { toPath := ((p₁.trans p₂).map continuous_subtype_val).trans γ.toPath
        interior_disjoint' := fun t _ ht1 ↦ by
          rw [Path.trans_apply]; split_ifs with ht
          · exact ((p₁.trans p₂) _).2
          · refine γ.interior_disjoint (fun h0 ↦ ?_) (fun h1 ↦ ?_)
            · have hval : (2 : ℝ) * (t : ℝ) - 1 = 0 := congrArg Subtype.val h0; linarith
            · have hval : (2 : ℝ) * (t : ℝ) - 1 = 1 := congrArg Subtype.val h1
              exact ht1 (Subtype.ext (show (t : ℝ) = 1 by linarith)) }
    let f : ℝ → ℝ := fun t ↦ max (t / 2) (max (t - 1 / 4) (2 * t - 1))
    let φ : I × I → I := fun x ↦
      ⟨(1 - (x.1 : ℝ)) * (x.2 : ℝ) + (x.1 : ℝ) * f (x.2 : ℝ), by
        have hf0 : 0 ≤ f (x.2 : ℝ) := le_trans (by linarith [x.2.2.1]) (le_max_left _ _)
        have hf1 : f (x.2 : ℝ) ≤ 1 := max_le (by linarith [x.2.2.2])
          (max_le (by linarith [x.2.2.2]) (by linarith [x.2.2.2]))
        exact ⟨by nlinarith [x.1.2.1, x.1.2.2, x.2.2.1],
          by nlinarith [x.1.2.1, x.1.2.2, x.2.2.2]⟩⟩
    have hf_cont : Continuous f := (continuous_id.div_const 2).max
      ((continuous_id.sub continuous_const).max
        ((continuous_const.mul continuous_id).sub continuous_const))
    have hφ_cont : Continuous φ := Continuous.subtype_mk
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (hf_cont.comp (continuous_subtype_val.comp continuous_snd)))) _
    refine ⟨⟨fun x ↦ q (φ x), q.continuous.comp hφ_cont⟩,
      fun t ↦ ?_, fun t ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s t ht0 ht1 ↦ ?_⟩
    · change q (φ (0, t)) = q t; rw [show φ (0, t) = t by ext; simp [φ]]
    · have hφ1 : (φ (1, t) : ℝ) = f (t : ℝ) := by simp [φ]
      change q (φ (1, t)) =
        ((p₁.map continuous_subtype_val).trans ((p₂.map continuous_subtype_val).trans γ.toPath)) t
      simp only [q, PunctureArc.coe_mk, Path.trans_apply]
      by_cases ht12 : (t : ℝ) ≤ 1 / 2
      · have hft : f (t : ℝ) = (t : ℝ) / 2 := by
          simp only [f]; rw [max_eq_left (by linarith : (2 * (t : ℝ) - 1) ≤ (t : ℝ) - 1 / 4),
            max_eq_left (by linarith)]
        rw [dite_eq_left (by linarith [hφ1, hft]), dite_eq_left ht12]
        change ((p₁.trans p₂) _).1 = (p₁ _).1
        rw [Path.trans_apply, dite_eq_left (by linarith [hφ1, hft])]
        congr 2; ext; change 2 * (2 * (φ (1, t) : ℝ)) = 2 * (t : ℝ); linarith [hφ1, hft]
      · by_cases ht34 : (t : ℝ) ≤ 3 / 4
        · have hft : f (t : ℝ) = (t : ℝ) - 1 / 4 := by
            simp only [f]; rw [max_eq_left (by linarith : (2 * (t : ℝ) - 1) ≤ (t : ℝ) - 1 / 4),
              max_eq_right (by linarith)]
          rw [dite_eq_left (by linarith [hφ1, hft]), dite_eq_right ht12, dite_eq_left (by linarith)]
          change ((p₁.trans p₂) _).1 = (p₂ _).1
          rw [Path.trans_apply, dite_eq_right (by linarith [hφ1, hft])]
          congr 2; ext
          change 2 * (2 * (φ (1, t) : ℝ)) - 1 = 2 * (2 * (t : ℝ) - 1); linarith [hφ1, hft]
        · have hft : f (t : ℝ) = 2 * (t : ℝ) - 1 := by
            simp only [f]; rw [max_eq_right (by linarith : (t : ℝ) - 1 / 4 ≤ 2 * (t : ℝ) - 1),
              max_eq_right (by linarith)]
          rw [dite_eq_right (by linarith [hφ1, hft]), dite_eq_right ht12,
            dite_eq_right (by linarith)]
          congr 1; ext
          change 2 * (φ (1, t) : ℝ) - 1 = 2 * (2 * (t : ℝ) - 1) - 1; linarith [hφ1, hft]
    · change q (φ (s, 0)) = x₀
      rw [show φ (s, 0) = 0 by ext; simp [φ, show f 0 = 0 by norm_num [f]], q.source]
    · change q (φ (s, 1)) = b
      rw [show φ (s, 1) = 1 by ext; simp [φ, show f 1 = 1 by norm_num [f]], q.target]
    · change q (φ (s, t)) ∉ S
      have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun h ↦ ht0 (Subtype.ext h.symm))
      have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h ↦ ht1 (Subtype.ext h))
      have hfpos : 0 < f (t : ℝ) := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hflt : f (t : ℝ) < 1 := max_lt (by linarith) (max_lt (by linarith) (by linarith))
      refine q.interior_disjoint (fun h0 ↦ ?_) (fun h1 ↦ ?_)
      · have hval : (1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) * f (t : ℝ) = 0 := congrArg Subtype.val h0
        by_cases hs : (s : ℝ) = 0
        · nlinarith
        · have hspos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs)
          nlinarith [s.2.2, mul_pos hspos hfpos]
      · have hval : (1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) * f (t : ℝ) = 1 := congrArg Subtype.val h1
        by_cases hs : (s : ℝ) = 0
        · nlinarith
        · have hspos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs)
          nlinarith [s.2.2, mul_pos hspos (sub_pos.mpr hflt)]

/-- Equivariance of loop–arc concatenation under the relative mapping class group action. -/
theorem mcgActArc_concatLoopArc {Y : Set X} (hSY : S ⊆ Y) (hx₀Y : x₀ ∈ Y)
    (c : RelMappingClassGroup X Y) (α : FundamentalGroup (↥Sᶜ) ⟨x₀, hx₀⟩)
    (β : PunctureArcClass S x₀) :
    mcgActArc hSY hx₀Y c (concatLoopArc hx₀ α β) =
      concatLoopArc hx₀ (mcgActLoop hSY hx₀Y hx₀ c α) (mcgActArc hSY hx₀Y c β) := by
  obtain ⟨ψ, rfl⟩ := RelMappingClassGroup.mk_surjective Y c
  rcases α with ⟨q⟩
  refine Quotient.inductionOn (s := Path.Homotopic.setoid _ _) q fun p ↦ ?_
  rcases β with ⟨⟨b, hb⟩, cls⟩
  induction cls using Quotient.ind with
  | _ γ =>
    refine Sigma.ext rfl (heq_of_eq (congrArg RelPathHomotopyClass.mk ?_))
    ext t
    refine (congrArg (ψ : X ≃ₜ X)
      (Path.trans_apply (p.map continuous_subtype_val) γ.toPath t)).trans ?_
    refine Eq.trans ?_ (Path.trans_apply _ _ t).symm
    split_ifs <;> rfl

end ConcatLoopArc

end PunctureArcClasses

/-! ### 3. Concrete Non-Homotopic Witness on `OnePoint ℂ` -/

section PunctureArcWitnesses

/-- The extended real axis $\mathbb{R} \cup \{\infty\} \subseteq \widehat{\mathbb{C}}$. -/
def extendedRealAxis : Set (OnePoint ℂ) :=
  {z : OnePoint ℂ | z = ∞ ∨ ∃ w : ℂ, z = (w : OnePoint ℂ) ∧ w.im = 0}

/-- Definitional unfolding of `extendedRealAxis`. -/
lemma extendedRealAxis_def :
    extendedRealAxis =
      {z : OnePoint ℂ | z = ∞ ∨ ∃ w : ℂ, z = (w : OnePoint ℂ) ∧ w.im = 0} := by rfl

/-- Membership characterization for `extendedRealAxis`. -/
lemma mem_extendedRealAxis_iff (z : OnePoint ℂ) :
    z ∈ extendedRealAxis ↔ z = ∞ ∨ ∃ w : ℂ, z = (w : OnePoint ℂ) ∧ w.im = 0 := by exact Iff.rfl

private lemma unitInterval_mul_one_sub_pos {t : unitInterval} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    0 < (t : ℝ) * (1 - (t : ℝ)) :=
  mul_pos (lt_of_le_of_ne t.2.1 fun h ↦ ht0 (Subtype.ext h.symm))
    (sub_pos.mpr (lt_of_le_of_ne t.2.2 fun h ↦ ht1 (Subtype.ext h)))

/-- Puncture arc from `0` to `0` arching into the upper half-plane, avoiding
`extendedRealAxis` on `(0, 1)`. -/
noncomputable def upperHalfPunctureArc :
    PunctureArc extendedRealAxis ((0 : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) where
  toFun t := ((((t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) * Complex.I : OnePoint ℂ)
  continuous_toFun := OnePoint.continuous_coe.comp
    ((Complex.continuous_ofReal.comp
      (continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val))).mul
      continuous_const)
  source' := by simp
  target' := by simp
  interior_disjoint' t ht0 ht1 := by
    rw [mem_extendedRealAxis_iff]
    rintro (hinf | ⟨w, hw, him⟩)
    · exact OnePoint.coe_ne_infty _ hinf
    · have hpos := unitInterval_mul_one_sub_pos ht0 ht1
      have him' : w.im = (t : ℝ) * (1 - (t : ℝ)) := by rw [← OnePoint.coe_injective hw]; simp
      linarith

/-- Definitional unfolding of `upperHalfPunctureArc`. -/
lemma upperHalfPunctureArc_def (t : unitInterval) :
    upperHalfPunctureArc t =
      ((((t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) * Complex.I : OnePoint ℂ) := by rfl

/-- Pointwise evaluation of `upperHalfPunctureArc`. -/
@[simp, grind =]
lemma upperHalfPunctureArc_apply (t : unitInterval) :
    upperHalfPunctureArc t =
      ((((t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) * Complex.I : OnePoint ℂ) := by rfl

/-- Puncture arc from `0` to `0` arching into the lower half-plane, avoiding
`extendedRealAxis` on `(0, 1)`. -/
noncomputable def lowerHalfPunctureArc :
    PunctureArc extendedRealAxis ((0 : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) where
  toFun t := ((-(((t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) * Complex.I : ℂ) : OnePoint ℂ)
  continuous_toFun := OnePoint.continuous_coe.comp
    (((Complex.continuous_ofReal.comp
      (continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val))).neg).mul
      continuous_const)
  source' := by simp
  target' := by simp
  interior_disjoint' t ht0 ht1 := by
    rw [mem_extendedRealAxis_iff]
    rintro (hinf | ⟨w, hw, him⟩)
    · exact OnePoint.coe_ne_infty _ hinf
    · have hpos := unitInterval_mul_one_sub_pos ht0 ht1
      have him' : w.im = -((t : ℝ) * (1 - (t : ℝ))) := by rw [← OnePoint.coe_injective hw]; simp
      linarith

/-- Definitional unfolding of `lowerHalfPunctureArc`. -/
lemma lowerHalfPunctureArc_def (t : unitInterval) :
    lowerHalfPunctureArc t =
      ((-(((t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) * Complex.I : ℂ) : OnePoint ℂ) := by rfl

/-- Pointwise evaluation of `lowerHalfPunctureArc`. -/
@[simp, grind =]
lemma lowerHalfPunctureArc_apply (t : unitInterval) :
    lowerHalfPunctureArc t =
      ((-(((t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) * Complex.I : ℂ) : OnePoint ℂ) := by rfl

/-- Negative relative-homotopy witness: the upper and lower half-plane puncture arcs avoiding
`extendedRealAxis` are not relatively homotopic. -/
theorem not_areRelHomotopicPunctureArcs_upper_lower :
    ¬ AreRelHomotopicPunctureArcs upperHalfPunctureArc lowerHalfPunctureArc := by
  rintro ⟨H, h0, h1, -, -, hS⟩
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hhalf0 : half ≠ 0 := fun h ↦ by have := congrArg Subtype.val h; norm_num [half] at this
  have hhalf1 : half ≠ 1 := fun h ↦ by have := congrArg Subtype.val h; norm_num [half] at this
  let γ : I → OnePoint ℂ := fun s ↦ H (s, half)
  have hγ_cont : Continuous γ := H.continuous.comp (continuous_id.prodMk continuous_const)
  let U : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | 0 < w.im}
  let V : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | w.im < 0}
  have hU_open : IsOpen U :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_im)
  have hV_open : IsOpen V :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
  have hsub : Set.range γ ⊆ U ∪ V := by
    rintro _ ⟨s, rfl⟩
    have hnotS : γ s ∉ extendedRealAxis := hS s half hhalf0 hhalf1
    induction hγs : γ s using OnePoint.rec with
    | infty => exact (hnotS (by rw [hγs, mem_extendedRealAxis_iff]; exact Or.inl rfl)).elim
    | coe w =>
      have hne : w.im ≠ 0 := fun him ↦
        hnotS (by rw [hγs, mem_extendedRealAxis_iff]; exact Or.inr ⟨w, rfl, him⟩)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨w, hlt, rfl⟩
      · exact Or.inl ⟨w, hgt, rfl⟩
  have h0_mem : γ 0 ∈ U := by
    refine ⟨(((1 / 2 : ℝ) * (1 - 1 / 2) : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · norm_num [Complex.mul_im]
    · simpa [γ, half] using (h0 half).symm
  have h1_mem : γ 1 ∈ V := by
    refine ⟨-(((1 / 2 : ℝ) * (1 - 1 / 2) : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · norm_num [Complex.mul_im]
    · simpa [γ, half] using (h1 half).symm
  obtain ⟨_, ⟨_, ⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, hw⟩⟩⟩ :=
    (isPreconnected_range hγ_cont) U V hU_open hV_open hsub
      ⟨γ 0, ⟨0, rfl⟩, h0_mem⟩ ⟨γ 1, ⟨1, rfl⟩, h1_mem⟩
  rw [OnePoint.coe_injective hw] at hw₂
  linarith [show 0 < w₁.im from hw₁, show w₁.im < 0 from hw₂]

/-- Non-triviality witness for `RelPathHomotopyClass`: the upper and lower half-plane puncture
arcs define distinct relative homotopy classes in
`RelPathHomotopyClass extendedRealAxis 0 0`. -/
theorem relPathHomotopyClass_upper_ne_lower :
    RelPathHomotopyClass.mk upperHalfPunctureArc ≠
      RelPathHomotopyClass.mk lowerHalfPunctureArc := by
  rw [ne_eq, RelPathHomotopyClass.mk_eq_mk_iff]
  exact not_areRelHomotopicPunctureArcs_upper_lower

end PunctureArcWitnesses

end PaperLib.LowDimTopology.MappingClassGroup

end
