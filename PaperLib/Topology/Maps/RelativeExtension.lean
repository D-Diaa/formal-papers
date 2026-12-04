/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.ExtendFrom
public import Mathlib.Topology.TietzeExtension

import TauCeti.Topology.ContinuousOn.Extension
import TauCeti.Topology.TietzeExtension

/-!
# Subtype Extensions and Relative Continuous Extensions

This module develops three complementary mechanisms for extending continuous maps defined on or
continuous on subsets of a topological space, all proved under standard Lean axioms inside
`PaperLib.Topology.Maps`:

1. **Ambient extension of subtype maps** (`PaperLib.Topology.Maps.subtypeExtend`): extending
   `s : A → Y` along `Subtype.val : A → X` by an arbitrary fallback map `g : X → Y` produces an
   ambient function on `X` whose domain restriction to `A` is `s`, upgrading continuity on `A` as
   a subtype to `ContinuousOn` on `X`.
2. **Unbundled Tietze extension** (`PaperLib.Topology.Maps.exists_continuous_eqOn_of_isClosed`,
   `PaperLib.Topology.Maps.exists_continuous_eqOn_const_of_isClosed`): extending `f : X → Y`
   continuous on a closed subset `A` of a normal space `X` into a `TietzeExtension` target `Y`,
   optionally with prescribed constant values on two disjoint closed subsets of `X`.
3. **Canonical trace-limit extension across closures** (`extendFrom`): extending `f : X → Y` from
   `A` to `B` with `A ⊆ B ⊆ closure A` via trace limits on `B \ A` in regular and `T₃` targets,
   together with uniqueness among maps continuous on `B`.

## Main definitions

* `PaperLib.Topology.Maps.subtypeExtend`: extends `s : A → Y` to `X → Y` using a fallback map
  `g : X → Y` outside `A`.

## Main results

* `PaperLib.Topology.Maps.subtypeExtend_def`, `PaperLib.Topology.Maps.subtypeExtend_coe`,
  `PaperLib.Topology.Maps.subtypeExtend_of_mem`, `PaperLib.Topology.Maps.subtypeExtend_of_notMem`,
  `PaperLib.Topology.Maps.domRestrict_subtypeExtend`: evaluation and restriction API for
  `PaperLib.Topology.Maps.subtypeExtend`.
* `PaperLib.Topology.Maps.continuousOn_subtypeExtend_iff`,
  `PaperLib.Topology.Maps.continuousOn_subtypeExtend`,
  `PaperLib.Topology.Maps.continuous_subtype_iff_exists_continuousOn`: relative continuity
  characterizations for subtype maps and `PaperLib.Topology.Maps.subtypeExtend`.
* `PaperLib.Topology.Maps.exists_continuous_eqOn_of_isClosed`: unbundled Tietze extension of maps
  continuous on closed subsets of normal spaces.
* `PaperLib.Topology.Maps.exists_continuous_eqOn_const_of_isClosed`: unbundled relative Tietze
  extension with prescribed constant values on disjoint closed sets.
* `PaperLib.Topology.Maps.continuousOn_extendFrom_of_sdiff`: continuity of `extendFrom A f` on
  `B ⊆ closure A` from `ContinuousOn f A` and trace limits on `B \ A`.
* `PaperLib.Topology.Maps.eqOn_extendFrom_of_continuousOn`: uniqueness of continuous extensions on
  `B` when `A ⊆ B ⊆ closure A`.
* `PaperLib.Topology.Maps.extendFrom_continuousOn_eqOn_and_unique`: combined existence on `B`,
  agreement on `A`, and uniqueness on `B` for `extendFrom A f` into a `T₃` target.
* `PaperLib.Topology.Maps.not_exists_continuous_eqOn_sign_punctured_real`: negative sharpness
  theorem on `ℝ` showing that closedness and trace-limit existence on `{0}ᶜ` cannot be dropped.

## References

* [N. Bourbaki, *Elements of mathematics. General topology. Part 1*][bourbaki1966] (1966), Hermann,
  Paris; Addison-Wesley Publishing Co., Reading, Mass.-London-Don Mills, Ont, vii+437, Ch. I, §8.5,
  Theorem 1, MR205210.
* [R. Engelking, *General topology*][engelking1989] (1989), Sigma Series in Pure Mathematics 6,
  viii+529, §2.1 & §3.2, ISBN 3-88538-006-4, MR1039321.
* [J. R. Munkres, *Topology*][Munkres2000] (2000), Prentice Hall, Inc., Upper Saddle River, NJ,
  xvi+537, §18 & §35, Theorem 35.1, ISBN 0-13-181629-2.

## Tags

subtype extension, continuous on, Tietze extension, trace limit, extendFrom
-/

public section

universe u v

open Filter Function Set Topology

namespace PaperLib.Topology.Maps

section SubtypeExtend

variable {X Y : Type*}

/-- Extends a function `s : A → Y` defined on a subtype `A : Set X` to an ambient function
`X → Y`, taking values `s ⟨x, hx⟩` for `x ∈ A` and falling back to `g x` for `x ∉ A`. -/
noncomputable def subtypeExtend (A : Set X) (s : A → Y) (g : X → Y) : X → Y :=
  extend Subtype.val s g

/-- Unfolds `PaperLib.Topology.Maps.subtypeExtend` to `Function.extend Subtype.val`. -/
theorem subtypeExtend_def (A : Set X) (s : A → Y) (g : X → Y) :
    subtypeExtend A s g = extend Subtype.val s g := by
  rfl

/-- Evaluating `PaperLib.Topology.Maps.subtypeExtend A s g` at a coerced element `a : A` recovers
`s a`. -/
@[simp, grind =]
theorem subtypeExtend_coe (A : Set X) (s : A → Y) (g : X → Y) (a : A) :
    subtypeExtend A s g a = s a :=
  Subtype.val_injective.extend_apply s g a

/-- Evaluating `PaperLib.Topology.Maps.subtypeExtend A s g` at `x ∈ A` recovers `s ⟨x, hx⟩`. -/
theorem subtypeExtend_of_mem {A : Set X} (s : A → Y) (g : X → Y) {x : X} (hx : x ∈ A) :
    subtypeExtend A s g x = s ⟨x, hx⟩ :=
  subtypeExtend_coe A s g ⟨x, hx⟩

/-- Evaluating `PaperLib.Topology.Maps.subtypeExtend A s g` at `x ∉ A` falls back to `g x`. -/
@[simp, grind =]
theorem subtypeExtend_of_notMem {A : Set X} (s : A → Y) (g : X → Y) {x : X} (hx : x ∉ A) :
    subtypeExtend A s g x = g x :=
  extend_apply' s g x fun ⟨a, ha⟩ ↦ hx (ha ▸ a.prop)

/-- Restricting `PaperLib.Topology.Maps.subtypeExtend A s g` back to the subtype `A` recovers
`s`. -/
@[simp]
theorem domRestrict_subtypeExtend (A : Set X) (s : A → Y) (g : X → Y) :
    A.domRestrict (subtypeExtend A s g) = s :=
  funext fun a ↦ subtypeExtend_coe A s g a

end SubtypeExtend

section SubtypeExtendTopology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- `PaperLib.Topology.Maps.subtypeExtend A s g` is continuous on `A` if and only if
`s : A → Y` is continuous. -/
@[simp]
theorem continuousOn_subtypeExtend_iff {A : Set X} {s : A → Y} {g : X → Y} :
    ContinuousOn (subtypeExtend A s g) A ↔ Continuous s := by
  rw [continuousOn_iff_continuous_domRestrict, domRestrict_subtypeExtend]

/-- When the target space `Y` is nonempty, a subtype map `s : A → Y` is continuous if and only if
there exists an ambient map `r : X → Y` that is continuous on `A` and agrees with `s` on `A`. -/
theorem continuous_subtype_iff_exists_continuousOn [Nonempty Y] {A : Set X} {s : A → Y} :
    Continuous s ↔ ∃ r : X → Y, ContinuousOn r A ∧ ∀ a : A, r a = s a :=
  ⟨Continuous.exists_continuousOn_eq,
    fun ⟨_, hr, hrs⟩ ↦ (continuousOn_iff_continuous_domRestrict.mp hr).congr hrs⟩

/-- Extending a continuous map `s : A → Y` on a subtype by an arbitrary fallback map `g : X → Y`
yields an ambient map that is continuous on `A`. -/
@[fun_prop]
theorem continuousOn_subtypeExtend {A : Set X} {s : A → Y} (hs : Continuous s) (g : X → Y) :
    ContinuousOn (subtypeExtend A s g) A :=
  continuousOn_subtypeExtend_iff.mpr hs

end SubtypeExtendTopology

section Tietze

variable {X : Type u} [TopologicalSpace X] [NormalSpace X]
  {Y : Type v} [TopologicalSpace Y] [TietzeExtension.{u, v} Y]

/-- Unbundled Tietze extension: a map `f : X → Y` continuous on a closed subset `A` of a normal
space `X` into a `TietzeExtension` space `Y` extends to a globally continuous map `g : X → Y`
agreeing with `f` on `A`. -/
theorem exists_continuous_eqOn_of_isClosed {A : Set X} {f : X → Y}
    (hA : IsClosed A) (hf : ContinuousOn f A) :
    ∃ g : X → Y, Continuous g ∧ EqOn g f A := by
  obtain ⟨g, hg⟩ := (⟨A.domRestrict f, hf.domRestrict⟩ : C(A, Y)).exists_restrict_eq hA
  exact ⟨g, g.continuous, fun x hx ↦ congr($hg ⟨x, hx⟩)⟩

/-- Unbundled relative Tietze extension with prescribed constants: a map `f : X → Y` continuous on
a closed subset `A` of a normal space `X` into a `TietzeExtension` space `Y`, equal to `a` on
`A ∩ s` and to `b` on `A ∩ t` for disjoint closed sets `s, t ⊆ X`, extends to a globally continuous
map `g : X → Y` agreeing with `f` on `A`, equal to `a` on `s`, and equal to `b` on `t`. -/
theorem exists_continuous_eqOn_const_of_isClosed {A s t : Set X} {f : X → Y}
    {a b : Y} (hA : IsClosed A) (hf : ContinuousOn f A) (hs : IsClosed s) (ht : IsClosed t)
    (hst : Disjoint s t) (hfs : EqOn f (fun _ ↦ a) (A ∩ s))
    (hft : EqOn f (fun _ ↦ b) (A ∩ t)) :
    ∃ g : X → Y, Continuous g ∧ EqOn g f A ∧ EqOn g (fun _ ↦ a) s ∧ EqOn g (fun _ ↦ b) t := by
  let F : C(A, Y) := ⟨A.domRestrict f, hf.domRestrict⟩
  obtain ⟨g, hgf, hgs, hgt⟩ :=
    F.exists_extension_eqOn_const hA.isClosedEmbedding_subtypeVal hs ht hst
      (fun x hx ↦ hfs ⟨x.prop, hx⟩) (fun x hx ↦ hft ⟨x.prop, hx⟩)
  exact ⟨g, g.continuous, fun x hx ↦ congr_fun hgf ⟨x, hx⟩, hgs, hgt⟩

end Tietze

section ExtendFromRegular

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace Y]

/-- If `f : X → Y` into a regular space is continuous on `A`, `B ⊆ closure A`, and `f` admits a
limit along `𝓝[A] x` at every boundary point `x ∈ B \ A`, then `extendFrom A f` is continuous on
`B`. -/
theorem continuousOn_extendFrom_of_sdiff {A B : Set X} {f : X → Y}
    (hf : ContinuousOn f A) (hB : B ⊆ closure A)
    (hlim : ∀ x ∈ B \ A, ∃ y, Tendsto f (𝓝[A] x) (𝓝 y)) :
    ContinuousOn (extendFrom A f) B :=
  continuousOn_extendFrom hB fun x hxB ↦ by
    by_cases hxA : x ∈ A
    · exact ⟨f x, hf x hxA⟩
    · exact hlim x ⟨hxB, hxA⟩

end ExtendFromRegular

section ExtendFromT2

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

/-- When `A ⊆ B ⊆ closure A` and `Y` is Hausdorff, any map `g : X → Y` continuous on `B` and
agreeing with `f` on `A` coincides on all of `B` with `extendFrom A f` whenever `extendFrom A f` is
continuous on `B`. -/
theorem eqOn_extendFrom_of_continuousOn {A B : Set X} {f g : X → Y}
    (hAB : A ⊆ B) (hB : B ⊆ closure A) (hg : ContinuousOn g B)
    (hF : ContinuousOn (extendFrom A f) B) (hgf : EqOn g f A) :
    EqOn g (extendFrom A f) B := by
  have hf : ContinuousOn f A := (hg.mono hAB).congr hgf.symm
  have hA : EqOn g (extendFrom A f) A :=
    fun x hx ↦ (hgf hx).trans (extendFrom_extends hf x hx).symm
  exact hA.of_subset_closure hg hF hAB hB

end ExtendFromT2

section ExtendFromT3

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T3Space Y]

/-- For `A ⊆ B ⊆ closure A` and a map `f : X → Y` into a `T₃` space that is continuous on `A` and
admits limits along `𝓝[A] x` at every `x ∈ B \ A`, `extendFrom A f` is continuous on `B`, agrees
with `f` on `A`, and is the unique continuous extension of `f` from `A` to `B`. -/
theorem extendFrom_continuousOn_eqOn_and_unique {A B : Set X} {f : X → Y}
    (hf : ContinuousOn f A) (hAB : A ⊆ B) (hB : B ⊆ closure A)
    (hlim : ∀ x ∈ B \ A, ∃ y, Tendsto f (𝓝[A] x) (𝓝 y)) :
    ContinuousOn (extendFrom A f) B ∧ EqOn (extendFrom A f) f A ∧
      ∀ g : X → Y, ContinuousOn g B → EqOn g f A → EqOn g (extendFrom A f) B := by
  have hF : ContinuousOn (extendFrom A f) B := continuousOn_extendFrom_of_sdiff hf hB hlim
  exact ⟨hF, extendFrom_extends hf,
    fun g hg hgf ↦ eqOn_extendFrom_of_continuousOn hAB hB hg hF hgf⟩

end ExtendFromT3

section RealSharpness

-- Non-vacuity check on `ℝ`: the square map on `[0, 1]` satisfies all hypotheses of relative
-- Tietze extension with nonempty boundary overlaps `[0, 1] ∩ (-∞, 0] = {0}` and
-- `[0, 1] ∩ [1, ∞) = {1}`, yielding a globally continuous map equal to `x ^ 2` on `[0, 1]`, `0`
-- on `(-∞, 0]`, and `1` on `[1, ∞)`.
example :
    ∃ g : ℝ → ℝ, Continuous g ∧ EqOn g (fun x ↦ x ^ 2) (Icc 0 1) ∧
      EqOn g (fun _ ↦ (0 : ℝ)) (Iic 0) ∧ EqOn g (fun _ ↦ (1 : ℝ)) (Ici 1) := by
  refine exists_continuous_eqOn_const_of_isClosed isClosed_Icc
    (continuous_pow 2).continuousOn isClosed_Iic isClosed_Ici
    (disjoint_left.mpr fun x (hx0 : x ≤ 0) (hx1 : 1 ≤ x) ↦ by linarith) ?_ ?_
  · rintro x ⟨⟨hx0, _⟩, hx0'⟩
    have hx : x = 0 := le_antisymm hx0' hx0
    rw [hx]
    norm_num
  · rintro x ⟨⟨_, hx1⟩, hx1'⟩
    have hx : x = 1 := le_antisymm hx1 hx1'
    rw [hx]
    norm_num

/-- Negative sharpness theorem on `ℝ`: the sign jump map equal to `-1` on `(-∞, 0)` and `1` on
`[0, ∞)` is continuous on the non-closed punctured line `{0}ᶜ`, yet admits no continuous map on
`ℝ` agreeing with it on `{0}ᶜ`. -/
theorem not_exists_continuous_eqOn_sign_punctured_real :
    ∃ f : ℝ → ℝ, ContinuousOn f ({0} : Set ℝ)ᶜ ∧
      ¬ ∃ g : ℝ → ℝ, Continuous g ∧ EqOn g f ({0} : Set ℝ)ᶜ := by
  classical
  let f : ℝ → ℝ := fun x ↦ if x < 0 then -1 else 1
  refine ⟨f, ?_, ?_⟩
  · intro x (hx : x ≠ 0)
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have heq : f =ᶠ[𝓝 x] fun _ ↦ (-1 : ℝ) :=
        eventually_of_mem (Iio_mem_nhds hlt) fun y (hy : y < 0) ↦
          by simp only [f, hy, ↓reduceIte]
      exact (continuousAt_const.congr_of_eventuallyEq heq).continuousWithinAt
    · have heq : f =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        eventually_of_mem (Ioi_mem_nhds hgt) fun y (hy : 0 < y) ↦
          by simp only [f, hy.not_gt, ↓reduceIte]
      exact (continuousAt_const.congr_of_eventuallyEq heq).continuousWithinAt
  · rintro ⟨g, hg, hgf⟩
    have hmem : g ⁻¹' Ioo (g 0 - 1) (g 0 + 1) ∈ 𝓝 (0 : ℝ) :=
      hg.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
    obtain ⟨a, b, hab0, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hmem
    have ha2_neg : a / 2 < 0 := by linarith [hab0.1]
    have hb2_pos : 0 < b / 2 := by linarith [hab0.2]
    have ha2_in : g (a / 2) ∈ Ioo (g 0 - 1) (g 0 + 1) :=
      hab ⟨by linarith [hab0.1], ha2_neg.trans hab0.2⟩
    have hb2_in : g (b / 2) ∈ Ioo (g 0 - 1) (g 0 + 1) :=
      hab ⟨hab0.1.trans hb2_pos, by linarith [hab0.2]⟩
    have hga : g (a / 2) = -1 := (hgf ha2_neg.ne).trans (by simp only [f, ha2_neg, ↓reduceIte])
    have hgb : g (b / 2) = 1 :=
      (hgf hb2_pos.ne').trans (by simp only [f, hb2_pos.not_gt, ↓reduceIte])
    rw [hga] at ha2_in
    rw [hgb] at hb2_in
    linarith [ha2_in.1, hb2_in.2]

end RealSharpness

end PaperLib.Topology.Maps

end
