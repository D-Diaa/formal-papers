/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UnitInterval
public import TauCeti.Analysis.Holder.Normed

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Anchored Global Hölder Spaces

This module defines the Banach space `PaperLib.Analysis.Holder.AnchoredHolderSpace α x₀ Y` of
globally `α`-Hölder functions `f : X → Y` on a metric space `X` normed relative to a distinguished
basepoint `x₀ : X` by the Banaś–Nalepa norm

`‖f‖ = ‖f x₀‖ + [f]_α`,

where `[f]_α` is the global `α`-Hölder seminorm (`nnHolderNorm α f`). Unlike the bounded
Hölder space `TauCeti.HolderSpace α X Y`, no boundedness assumption on `X` is required, so
unbounded domains such as `ℝ` admit unbounded affine Lipschitz functions like `id : ℝ → ℝ`.
When `X` is bounded and `0 < α`, `PaperLib.Analysis.Holder.AnchoredHolderSpace α x₀ Y` is
canonically topologically linear equivalent to `TauCeti.HolderSpace α X Y`.

## Main definitions

- `PaperLib.Analysis.Holder.holderQuotSet`: set of difference quotients
  `dist (f x) (f y) / dist x y ^ α` over `x ≠ y`.
- `PaperLib.Analysis.Holder.anchoredHolderNorm`: basepoint-plus-seminorm function
  `‖f x₀‖ + nnHolderNorm α f`.
- `PaperLib.Analysis.Holder.globalHolderSubmodule`: the `ℝ`-submodule of globally `α`-Hölder
  maps `X → Y`.
- `PaperLib.Analysis.Holder.AnchoredHolderSpace`: Banach space carrier with `FunLike`,
  `NormedAddCommGroup`, `NormedSpace ℝ`, and `CompleteSpace` (when `CompleteSpace Y`).
- `PaperLib.Analysis.Holder.AnchoredHolderSpace.constL`,
  `PaperLib.Analysis.Holder.AnchoredHolderSpace.evalCLM`,
  `PaperLib.Analysis.Holder.AnchoredHolderSpace.changeAnchorCLE`: constant inclusion, point
  evaluation, and basepoint-change continuous linear equivalence.
- `PaperLib.Analysis.Holder.AnchoredHolderSpace.ofHolderSpaceCLM`,
  `PaperLib.Analysis.Holder.AnchoredHolderSpace.toHolderSpaceCLM`,
  `PaperLib.Analysis.Holder.AnchoredHolderSpace.equivHolderSpaceCLE`: canonical maps and
  bounded-domain equivalence with `TauCeti.HolderSpace` (for `0 < α`).
- `PaperLib.Analysis.Holder.AnchoredHolderSpace.compLipschitzL`,
  `PaperLib.Analysis.Holder.AnchoredHolderSpace.compLeftL`: functorial Lipschitz precomposition
  and continuous linear postcomposition.
- `PaperLib.Analysis.Holder.anchoredKernelSubmodule`: the closed subspace of anchored Hölder
  functions vanishing at the basepoint `x₀`.

## Main results

- `PaperLib.Analysis.Holder.nnHolderNorm_eq_sSup_quot`,
  `PaperLib.Analysis.Holder.nnHolderNorm_eq_zero_of_subsingleton`: difference-quotient supremum
  characterization of `nnHolderNorm`.
- `PaperLib.Analysis.Holder.AnchoredHolderSpace.norm_eq_norm_anchor_add_sSup`,
  `PaperLib.Analysis.Holder.AnchoredHolderSpace.norm_apply_le_add`,
  `PaperLib.Analysis.Holder.AnchoredHolderSpace.norm_apply_le_of_dist_le_one`,
  `PaperLib.Analysis.Holder.AnchoredHolderSpace.norm_compLipschitzL_le`,
  `PaperLib.Analysis.Holder.AnchoredHolderSpace.norm_compLeftL_le`: norm, pointwise growth, and
  operator-norm bounds on `AnchoredHolderSpace`.
- `PaperLib.Analysis.Holder.isClosed_anchoredKernelSubmodule`,
  `PaperLib.Analysis.Holder.AnchoredHolderSpace.isClosed_setOf_apply_eq`,
  `PaperLib.Analysis.Holder.AnchoredHolderSpace.isClosed_setOf_apply_eq_pair`: closedness and
  completeness of anchored and pinned subspaces (including `f x₀ = y₀ ∧ f x₁ = y₁`).
- `PaperLib.Analysis.Holder.AnchoredHolderSpace.idAnchoredHolder`,
  `PaperLib.Analysis.Holder.AnchoredHolderSpace.not_exists_holderSpace_id`,
  `PaperLib.Analysis.Holder.not_memHolder_one_sqrt_unitInterval`,
  `PaperLib.Analysis.Holder.stepUnitIntervalAnchoredZero`,
  `PaperLib.Analysis.Holder.not_continuousAt_stepUnitIntervalAnchoredZero_zero`,
  `PaperLib.Analysis.Holder.not_continuous_stepUnitIntervalAnchoredZero`,
  `PaperLib.Analysis.Holder.not_exists_holderSpace_stepUnitIntervalAnchoredZero`: unbounded-domain,
  Lipschitz sharpness, and exponent-zero continuity sharpness benchmarks.

## References

- N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, Graduate Studies
  in Mathematics 12, American Mathematical Society, Providence, RI, 1996,
  doi:10.1090/gsm/012, ISBN 978-0-8218-0569-5.
- Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Universitext, Springer, New York, 2010, doi:10.1007/978-0-387-70914-7,
  ISBN 978-0-387-70913-0.
- George J. Minty, *On the extension of Lipschitz, Lipschitz-Hölder continuous, and monotone
  functions*, Bull. Amer. Math. Soc. **76** (1970), no. 2, 334–339,
  doi:10.1090/s0002-9904-1970-12466-1.
- Piotr Hajłasz and Juha Kinnunen, *Hölder quasicontinuity of Sobolev functions on metric
  spaces*, Rev. Mat. Iberoam. **14** (1998), no. 3, 601–622, doi:10.4171/rmi/246.
- Shin-ichi Ohta, *Extending Lipschitz and Hölder maps between metric spaces*, Positivity **13**
  (2008), no. 2, 407–425, doi:10.1007/s11117-008-2202-2.

## Tags

Hölder space, anchored Hölder space, Lipschitz space, Banach space, basepoint norm
-/

public section

noncomputable section

namespace PaperLib.Analysis.Holder

open Filter Topology TauCeti
open scoped NNReal BoundedContinuousFunction

universe u v

section SubmoduleAndNorm

variable {X : Type u} {Y : Type v} [MetricSpace X] [NormedAddCommGroup Y]

/-- Set of nontrivial `α`-Hölder difference quotients `dist (f x) (f y) / dist x y ^ α`
for distinct pairs `x ≠ y`. -/
def holderQuotSet (α : ℝ≥0) (f : X → Y) : Set ℝ :=
  { q : ℝ | ∃ x y : X, x ≠ y ∧ q = dist (f x) (f y) / dist x y ^ (α : ℝ) }

/-- Defining formula for `PaperLib.Analysis.Holder.holderQuotSet`. -/
theorem holderQuotSet_def (α : ℝ≥0) (f : X → Y) :
    holderQuotSet α f =
      { q : ℝ | ∃ x y : X, x ≠ y ∧ q = dist (f x) (f y) / dist x y ^ (α : ℝ) } := by
  rfl

/-- Membership characterization for `PaperLib.Analysis.Holder.holderQuotSet`. -/
theorem mem_holderQuotSet_iff {α : ℝ≥0} {f : X → Y} {q : ℝ} :
    q ∈ holderQuotSet α f ↔
      ∃ x y : X, x ≠ y ∧ q = dist (f x) (f y) / dist x y ^ (α : ℝ) := by
  rfl

/-- Every difference quotient of a globally `α`-Hölder map is bounded by `nnHolderNorm α f`. -/
theorem div_dist_rpow_le_nnHolderNorm {α : ℝ≥0} {f : X → Y} (hf : MemHolder α f)
    {x y : X} (hxy : x ≠ y) :
    dist (f x) (f y) / dist x y ^ (α : ℝ) ≤ nnHolderNorm α f := by
  have hpos : 0 < dist x y ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr hxy) _
  exact (div_le_iff₀ hpos).mpr (hf.holderWith.dist_le x y)

/-- For a globally `α`-Hölder map, the set of difference quotients is bounded above by
`nnHolderNorm α f`. -/
theorem bddAbove_holderQuotSet {α : ℝ≥0} {f : X → Y} (hf : MemHolder α f) :
    BddAbove (holderQuotSet α f) :=
  ⟨nnHolderNorm α f, fun _ ⟨_, _, hxy, hq⟩ ↦ hq ▸ div_dist_rpow_le_nnHolderNorm hf hxy⟩

/-- On a `Subsingleton` metric space, `nnHolderNorm α f` vanishes unconditionally. -/
theorem nnHolderNorm_eq_zero_of_subsingleton [Subsingleton X] (α : ℝ≥0) (f : X → Y) :
    nnHolderNorm α f = 0 := by
  have hf : MemHolder α f := ⟨0, fun x y ↦ by simp [Subsingleton.elim x y]⟩
  exact hf.nnHolderNorm_eq_zero.mpr fun x y ↦ congrArg f (Subsingleton.elim x y)

/-- On a `Nontrivial` metric space, `nnHolderNorm α f` equals the real supremum of the
difference quotients `dist (f x) (f y) / dist x y ^ α` over `x ≠ y`. -/
theorem nnHolderNorm_eq_sSup_quot [Nontrivial X] {α : ℝ≥0} {f : X → Y} (hf : MemHolder α f) :
    (nnHolderNorm α f : ℝ) = sSup (holderQuotSet α f) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  have hne : (holderQuotSet α f).Nonempty := ⟨_, a, b, hab, rfl⟩
  refine le_antisymm ?_ (csSup_le hne fun _ ⟨_, _, hxy, hq⟩ ↦
    hq ▸ div_dist_rpow_le_nnHolderNorm hf hxy)
  set s : ℝ := sSup (holderQuotSet α f)
  have hs0 : 0 ≤ s := by
    refine le_trans (div_nonneg dist_nonneg (by positivity))
      (le_csSup (bddAbove_holderQuotSet hf) ⟨a, b, hab, rfl⟩)
  let C : ℝ≥0 := ⟨s, hs0⟩
  have hHolder : HolderWith C α f := by
    intro x y
    rcases eq_or_ne x y with rfl | hxy
    · simp only [edist_self, zero_le]
    · have hpos : 0 < dist x y ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr hxy) _
      have hd : dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (α : ℝ) :=
        (div_le_iff₀ hpos).mp (le_csSup (bddAbove_holderQuotSet hf) ⟨x, y, hxy, rfl⟩)
      rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg NNReal.zero_le_coe,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal hd
  exact_mod_cast hHolder.nnholderNorm_le

/-- The basepoint-plus-seminorm function `‖f x₀‖ + nnHolderNorm α f` on `X → Y`. -/
def anchoredHolderNorm (α : ℝ≥0) (x₀ : X) (f : X → Y) : ℝ :=
  ‖f x₀‖ + nnHolderNorm α f

/-- Defining formula for `PaperLib.Analysis.Holder.anchoredHolderNorm`. -/
theorem anchoredHolderNorm_def (α : ℝ≥0) (x₀ : X) (f : X → Y) :
    anchoredHolderNorm α x₀ f = ‖f x₀‖ + nnHolderNorm α f := by
  rfl

/-- The anchored Hölder norm of the zero function is zero. -/
@[simp]
theorem anchoredHolderNorm_zero (α : ℝ≥0) (x₀ : X) :
    anchoredHolderNorm α x₀ (0 : X → Y) = 0 := by
  simp [anchoredHolderNorm_def]

/-- The anchored Hölder norm is nonnegative. -/
theorem anchoredHolderNorm_nonneg {α : ℝ≥0} {x₀ : X} (f : X → Y) :
    0 ≤ anchoredHolderNorm α x₀ f :=
  add_nonneg (norm_nonneg (f x₀)) NNReal.zero_le_coe

/-- The basepoint value norm is controlled by `PaperLib.Analysis.Holder.anchoredHolderNorm`. -/
theorem norm_anchor_le_anchoredHolderNorm {α : ℝ≥0} {x₀ : X} (f : X → Y) :
    ‖f x₀‖ ≤ anchoredHolderNorm α x₀ f :=
  le_add_of_nonneg_right NNReal.zero_le_coe

/-- The Hölder seminorm is controlled by `PaperLib.Analysis.Holder.anchoredHolderNorm`. -/
theorem nnHolderNorm_le_anchoredHolderNorm {α : ℝ≥0} {x₀ : X} (f : X → Y) :
    (nnHolderNorm α f : ℝ) ≤ anchoredHolderNorm α x₀ f :=
  le_add_of_nonneg_left (norm_nonneg (f x₀))

/-- Subadditivity of `PaperLib.Analysis.Holder.anchoredHolderNorm` for globally `α`-Hölder
maps. -/
theorem anchoredHolderNorm_add_le {α : ℝ≥0} {x₀ : X} (f g : X → Y)
    (hf : MemHolder α f) (hg : MemHolder α g) :
    anchoredHolderNorm α x₀ (f + g) ≤
      anchoredHolderNorm α x₀ f + anchoredHolderNorm α x₀ g := by
  simp only [anchoredHolderNorm_def, Pi.add_apply]
  calc
    ‖f x₀ + g x₀‖ + (nnHolderNorm α (f + g) : ℝ)
        ≤ (‖f x₀‖ + ‖g x₀‖) + (nnHolderNorm α f + nnHolderNorm α g) :=
      add_le_add (norm_add_le _ _) (by exact_mod_cast hf.nnHolderNorm_add_le hg)
    _ = (‖f x₀‖ + nnHolderNorm α f) + (‖g x₀‖ + nnHolderNorm α g) :=
      add_add_add_comm _ _ _ _

/-- Scalar homogeneity of `PaperLib.Analysis.Holder.anchoredHolderNorm` for globally `α`-Hölder
maps. -/
theorem anchoredHolderNorm_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 Y]
    {α : ℝ≥0} {x₀ : X} (c : 𝕜) (f : X → Y) (hf : MemHolder α f) :
    anchoredHolderNorm α x₀ (c • f) = ‖c‖ * anchoredHolderNorm α x₀ f := by
  simp only [anchoredHolderNorm_def, Pi.smul_apply, norm_smul, hf.nnHolderNorm_smul c,
    NNReal.coe_mul, coe_nnNorm, mul_add]

variable [NormedSpace ℝ Y]

/-- The `ℝ`-submodule of all globally `α`-Hölder maps `X → Y`, without boundedness
requirements on `X`. -/
def globalHolderSubmodule (α : ℝ≥0) : Submodule ℝ (X → Y) where
  carrier := {f : X → Y | MemHolder α f}
  zero_mem' := memHolder_zero
  add_mem' hf hg := hf.add hg
  smul_mem' _ _ hf := hf.smul

/-- Membership in `PaperLib.Analysis.Holder.globalHolderSubmodule` is `MemHolder α f`. -/
@[simp, grind =]
theorem mem_globalHolderSubmodule_iff {α : ℝ≥0} (f : X → Y) :
    f ∈ globalHolderSubmodule (X := X) (Y := Y) α ↔ MemHolder α f := by
  rfl

namespace globalHolderSubmodule

variable {α : ℝ≥0}

/-- Every element of `PaperLib.Analysis.Holder.globalHolderSubmodule` satisfies `MemHolder α`. -/
theorem memHolder (f : globalHolderSubmodule (X := X) (Y := Y) α) :
    MemHolder α (f : X → Y) :=
  f.2

/-- Every element of `PaperLib.Analysis.Holder.globalHolderSubmodule` is `α`-Hölder with constant
`nnHolderNorm α f`. -/
theorem holderWith (f : globalHolderSubmodule (X := X) (Y := Y) α) :
    HolderWith (nnHolderNorm α (f : X → Y)) α (f : X → Y) :=
  (globalHolderSubmodule.memHolder f).holderWith

/-- Differences of elements of `PaperLib.Analysis.Holder.globalHolderSubmodule` satisfy
`MemHolder α`. -/
theorem memHolder_sub (f g : globalHolderSubmodule (X := X) (Y := Y) α) :
    MemHolder α ((f : X → Y) - (g : X → Y)) :=
  sub_mem f.2 g.2

end globalHolderSubmodule

/-- Triangle inequality for `PaperLib.Analysis.Holder.anchoredHolderNorm` of differences. -/
theorem anchoredHolderNorm_sub_le_anchoredHolderNorm_sub_add_anchoredHolderNorm_sub
    {α : ℝ≥0} {x₀ : X} (f g h : globalHolderSubmodule (X := X) (Y := Y) α) :
    anchoredHolderNorm α x₀ ((f : X → Y) - (h : X → Y)) ≤
      anchoredHolderNorm α x₀ ((f : X → Y) - (g : X → Y)) +
        anchoredHolderNorm α x₀ ((g : X → Y) - (h : X → Y)) := by
  rw [← sub_add_sub_cancel (f : X → Y) g h]
  exact anchoredHolderNorm_add_le _ _
    (globalHolderSubmodule.memHolder_sub f g)
    (globalHolderSubmodule.memHolder_sub g h)

end SubmoduleAndNorm

/-- The Banach space of globally `α`-Hölder functions `X → Y` normed at the anchor `x₀ : X` by
`‖f‖ = ‖f x₀‖ + [f]_α`. -/
structure AnchoredHolderSpace (α : ℝ≥0) {X : Type u} (x₀ : X) (Y : Type v)
    [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  /-- Underlying globally `α`-Hölder function. -/
  toGlobalHolderSubmodule : globalHolderSubmodule (X := X) (Y := Y) α

namespace AnchoredHolderSpace

section Core

variable {α : ℝ≥0} {X : Type u} {x₀ : X} {Y : Type v} [MetricSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

instance instFunLike : FunLike (AnchoredHolderSpace α x₀ Y) X Y where
  coe f := f.toGlobalHolderSubmodule.1
  coe_injective f g h := by
    cases f with
    | mk f =>
      cases g with
      | mk g =>
        congr 1
        exact Subtype.ext h

/-- Package a function `f : X → Y` satisfying `MemHolder α f` as an element of
`PaperLib.Analysis.Holder.AnchoredHolderSpace`. -/
def ofMemHolder (f : X → Y) (hf : MemHolder α f) : AnchoredHolderSpace α x₀ Y :=
  ⟨⟨f, (mem_globalHolderSubmodule_iff f).mpr hf⟩⟩

/-- Package a `K`-Lipschitz function `f : X → Y` as an element of
`PaperLib.Analysis.Holder.AnchoredHolderSpace 1 x₀ Y`. -/
def ofLipschitz (f : X → Y) {K : ℝ≥0} (hf : LipschitzWith K f) :
    AnchoredHolderSpace 1 x₀ Y :=
  ofMemHolder f hf.holderWith.memHolder

@[simp]
theorem ofMemHolder_apply (f : X → Y) (hf : MemHolder α f) (x : X) :
    (ofMemHolder (x₀ := x₀) f hf) x = f x := by
  rfl

theorem coe_ofMemHolder (f : X → Y) (hf : MemHolder α f) :
    ((ofMemHolder (x₀ := x₀) f hf : AnchoredHolderSpace α x₀ Y) : X → Y) = f := by
  rfl

@[simp]
theorem ofLipschitz_apply (f : X → Y) {K : ℝ≥0} (hf : LipschitzWith K f) (x : X) :
    (ofLipschitz (x₀ := x₀) f hf) x = f x := by
  rfl

/-- An anchored Hölder function satisfies `MemHolder α`. -/
theorem memHolder (f : AnchoredHolderSpace α x₀ Y) : MemHolder α (f : X → Y) :=
  globalHolderSubmodule.memHolder f.toGlobalHolderSubmodule

/-- An anchored Hölder function is `α`-Hölder with constant `nnHolderNorm α f`. -/
theorem holderWith (f : AnchoredHolderSpace α x₀ Y) :
    HolderWith (nnHolderNorm α (f : X → Y)) α (f : X → Y) :=
  f.memHolder.holderWith

/-- Every anchored Hölder function of positive exponent `0 < α` is continuous. -/
theorem continuous (hα : 0 < α) (f : AnchoredHolderSpace α x₀ Y) : Continuous (f : X → Y) :=
  f.holderWith.continuous hα

/-- Coercion to `X → Y` is injective on `PaperLib.Analysis.Holder.AnchoredHolderSpace`. -/
theorem coeFn_injective :
    Function.Injective (fun f : AnchoredHolderSpace α x₀ Y ↦ (f : X → Y)) :=
  DFunLike.coe_injective

/-- Two anchored Hölder functions are equal iff they agree pointwise. -/
@[ext]
theorem ext {f g : AnchoredHolderSpace α x₀ Y} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

instance instZero : Zero (AnchoredHolderSpace α x₀ Y) := ⟨⟨0⟩⟩

instance instAdd : Add (AnchoredHolderSpace α x₀ Y) :=
  ⟨fun f g ↦ ⟨f.toGlobalHolderSubmodule + g.toGlobalHolderSubmodule⟩⟩

instance instNeg : Neg (AnchoredHolderSpace α x₀ Y) :=
  ⟨fun f ↦ ⟨-f.toGlobalHolderSubmodule⟩⟩

instance instSub : Sub (AnchoredHolderSpace α x₀ Y) :=
  ⟨fun f g ↦ ⟨f.toGlobalHolderSubmodule - g.toGlobalHolderSubmodule⟩⟩

instance instSMulReal : SMul ℝ (AnchoredHolderSpace α x₀ Y) :=
  ⟨fun c f ↦ ⟨c • f.toGlobalHolderSubmodule⟩⟩

instance instSMulNat : SMul ℕ (AnchoredHolderSpace α x₀ Y) :=
  ⟨fun n f ↦ ⟨n • f.toGlobalHolderSubmodule⟩⟩

instance instSMulInt : SMul ℤ (AnchoredHolderSpace α x₀ Y) :=
  ⟨fun n f ↦ ⟨n • f.toGlobalHolderSubmodule⟩⟩

theorem coe_zero : ((0 : AnchoredHolderSpace α x₀ Y) : X → Y) = 0 := by rfl

theorem coe_add (f g : AnchoredHolderSpace α x₀ Y) :
    ((f + g : AnchoredHolderSpace α x₀ Y) : X → Y) = (f : X → Y) + g := by rfl

theorem coe_neg (f : AnchoredHolderSpace α x₀ Y) :
    ((-f : AnchoredHolderSpace α x₀ Y) : X → Y) = -f := by rfl

theorem coe_sub (f g : AnchoredHolderSpace α x₀ Y) :
    ((f - g : AnchoredHolderSpace α x₀ Y) : X → Y) = (f : X → Y) - g := by rfl

theorem coe_smul (c : ℝ) (f : AnchoredHolderSpace α x₀ Y) :
    ((c • f : AnchoredHolderSpace α x₀ Y) : X → Y) = c • (f : X → Y) := by rfl

@[simp] theorem zero_apply (x : X) : (0 : AnchoredHolderSpace α x₀ Y) x = 0 := by rfl

@[simp] theorem add_apply (f g : AnchoredHolderSpace α x₀ Y) (x : X) :
    (f + g) x = f x + g x := by rfl

@[simp] theorem neg_apply (f : AnchoredHolderSpace α x₀ Y) (x : X) : (-f) x = -f x := by rfl

@[simp] theorem sub_apply (f g : AnchoredHolderSpace α x₀ Y) (x : X) :
    (f - g) x = f x - g x := by rfl

@[simp] theorem smul_apply (c : ℝ) (f : AnchoredHolderSpace α x₀ Y) (x : X) :
    (c • f) x = c • f x := by rfl

instance instAddCommGroup : AddCommGroup (AnchoredHolderSpace α x₀ Y) :=
  Function.Injective.addCommGroup (fun f : AnchoredHolderSpace α x₀ Y ↦ (f : X → Y))
    coeFn_injective coe_zero coe_add coe_neg coe_sub (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module ℝ (AnchoredHolderSpace α x₀ Y) :=
  Function.Injective.module ℝ
    ({ toFun := fun f : AnchoredHolderSpace α x₀ Y ↦ (f : X → Y)
       map_zero' := coe_zero
       map_add' := coe_add } : AnchoredHolderSpace α x₀ Y →+ (X → Y))
    coeFn_injective coe_smul

/-- The anchored basepoint-plus-Hölder norm `‖f‖ = ‖f x₀‖ + nnHolderNorm α f`. -/
instance instNorm : Norm (AnchoredHolderSpace α x₀ Y) where
  norm f := anchoredHolderNorm α x₀ f

/-- Relation between `‖f‖` and `PaperLib.Analysis.Holder.anchoredHolderNorm`. -/
theorem norm_eq_anchoredHolderNorm (f : AnchoredHolderSpace α x₀ Y) :
    ‖f‖ = anchoredHolderNorm α x₀ f := by
  rfl

/-- Expanded formula for the norm on `PaperLib.Analysis.Holder.AnchoredHolderSpace`. -/
theorem norm_def (f : AnchoredHolderSpace α x₀ Y) :
    ‖f‖ = ‖f x₀‖ + nnHolderNorm α (f : X → Y) := by
  rfl

/-- `PaperLib.Analysis.Holder.AnchoredHolderSpace` is a normed additive commutative group under
`‖f x₀‖ + [f]_α`. -/
instance instNormedAddCommGroup :
    NormedAddCommGroup (AnchoredHolderSpace α x₀ Y) :=
  let core : NormedSpace.Core ℝ (AnchoredHolderSpace α x₀ Y) :=
    { norm_nonneg := fun f ↦ anchoredHolderNorm_nonneg (f : X → Y)
      norm_smul := fun c f ↦ by
        rw [norm_eq_anchoredHolderNorm, norm_eq_anchoredHolderNorm, coe_smul]
        exact anchoredHolderNorm_smul c (f : X → Y) f.memHolder
      norm_triangle := fun f g ↦ by
        rw [norm_eq_anchoredHolderNorm, norm_eq_anchoredHolderNorm,
          norm_eq_anchoredHolderNorm, coe_add]
        exact anchoredHolderNorm_add_le (f : X → Y) g f.memHolder g.memHolder
      norm_eq_zero_iff := fun f ↦ by
        refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
        · have hf0 : ‖f x₀‖ + nnHolderNorm α (f : X → Y) = 0 := hf
          have h0 : f x₀ = 0 := norm_eq_zero.mp (le_antisymm
            ((norm_anchor_le_anchoredHolderNorm (f : X → Y)).trans_eq hf0) (norm_nonneg _))
          have hH : nnHolderNorm α (f : X → Y) = 0 := by
            apply NNReal.coe_eq_zero.mp
            exact le_antisymm
              ((nnHolderNorm_le_anchoredHolderNorm (f : X → Y)).trans_eq hf0)
              NNReal.zero_le_coe
          have hconst := f.memHolder.nnHolderNorm_eq_zero.mp hH
          exact ext fun x ↦ (hconst x x₀).trans h0
        · rw [hf, norm_eq_anchoredHolderNorm, coe_zero, anchoredHolderNorm_zero] }
  NormedAddCommGroup.ofCore core

/-- `PaperLib.Analysis.Holder.AnchoredHolderSpace` is a real normed vector space. -/
instance instNormedSpace : NormedSpace ℝ (AnchoredHolderSpace α x₀ Y) where
  toModule := inferInstance
  norm_smul_le c f := by
    rw [norm_eq_anchoredHolderNorm, norm_eq_anchoredHolderNorm, coe_smul]
    exact (anchoredHolderNorm_smul c (f : X → Y) f.memHolder).le

/-- The basepoint value norm is at most `‖f‖`. -/
theorem norm_apply_anchor_le (f : AnchoredHolderSpace α x₀ Y) : ‖f x₀‖ ≤ ‖f‖ :=
  norm_anchor_le_anchoredHolderNorm (f : X → Y)

/-- The Hölder seminorm is at most `‖f‖`. -/
theorem nnHolderNorm_le (f : AnchoredHolderSpace α x₀ Y) :
    (nnHolderNorm α (f : X → Y) : ℝ) ≤ ‖f‖ :=
  nnHolderNorm_le_anchoredHolderNorm (f : X → Y)

/-- Every element of `PaperLib.Analysis.Holder.AnchoredHolderSpace` is `α`-Hölder with constant
`‖f‖₊`. -/
theorem holderWith_nnnorm (f : AnchoredHolderSpace α x₀ Y) :
    HolderWith ‖f‖₊ α (f : X → Y) :=
  f.holderWith.mono f.nnHolderNorm_le

/-- Distance to the basepoint value in terms of the Hölder seminorm. -/
theorem dist_apply_anchor_le (f : AnchoredHolderSpace α x₀ Y) (x : X) :
    dist (f x) (f x₀) ≤ nnHolderNorm α (f : X → Y) * dist x x₀ ^ (α : ℝ) :=
  f.holderWith.dist_le x x₀

/-- Growth bound away from the basepoint: `‖f x‖ ≤ ‖f x₀‖ + [f]_α * dist x x₀ ^ α`. -/
theorem norm_apply_le_add (f : AnchoredHolderSpace α x₀ Y) (x : X) :
    ‖f x‖ ≤ ‖f x₀‖ + nnHolderNorm α (f : X → Y) * dist x x₀ ^ (α : ℝ) := by
  calc
    ‖f x‖ = ‖f x₀ + (f x - f x₀)‖ := by rw [add_sub_cancel]
    _ ≤ ‖f x₀‖ + ‖f x - f x₀‖ := norm_add_le _ _
    _ ≤ ‖f x₀‖ + nnHolderNorm α (f : X → Y) * dist x x₀ ^ (α : ℝ) := by
      gcongr
      rw [← dist_eq_norm]
      exact f.dist_apply_anchor_le x

/-- When every point lies within distance `1` of the anchor `x₀` (for instance `x₀ = 0` on
the unit interval), `‖f x‖ ≤ ‖f‖` uniformly on `X`. -/
theorem norm_apply_le_of_dist_le_one (f : AnchoredHolderSpace α x₀ Y)
    (hX : ∀ x : X, dist x x₀ ≤ 1) (x : X) : ‖f x‖ ≤ ‖f‖ := by
  refine (f.norm_apply_le_add x).trans ?_
  rw [norm_def]
  gcongr
  calc
    (nnHolderNorm α (f : X → Y) : ℝ) * dist x x₀ ^ (α : ℝ)
        ≤ nnHolderNorm α (f : X → Y) * (1 : ℝ) ^ (α : ℝ) := by
      gcongr
      exact hX x
    _ = nnHolderNorm α (f : X → Y) := by simp

/-- Norm upper bound from a basepoint value bound and an explicit `HolderWith` constant. -/
theorem norm_le_of_norm_anchor_le_of_holderWith {f : AnchoredHolderSpace α x₀ Y}
    {M : ℝ} {K : ℝ≥0} (hM : ‖f x₀‖ ≤ M) (hK : HolderWith K α (f : X → Y)) :
    ‖f‖ ≤ M + K := by
  rw [norm_def]
  exact add_le_add hM (by exact_mod_cast hK.nnholderNorm_le)

/-- Supremum-of-quotients formula for the norm when `X` is `Nontrivial`. -/
theorem norm_eq_norm_anchor_add_sSup [Nontrivial X] (f : AnchoredHolderSpace α x₀ Y) :
    ‖f‖ = ‖f x₀‖ + sSup (holderQuotSet α (f : X → Y)) := by
  rw [norm_def, nnHolderNorm_eq_sSup_quot f.memHolder]

/-- When `X` is a `Subsingleton`, `‖f‖ = ‖f x₀‖`. -/
theorem norm_eq_norm_anchor [Subsingleton X] (f : AnchoredHolderSpace α x₀ Y) :
    ‖f‖ = ‖f x₀‖ := by
  rw [norm_def, nnHolderNorm_eq_zero_of_subsingleton, NNReal.coe_zero, add_zero]

private theorem cauchySeq_eval {u : ℕ → AnchoredHolderSpace α x₀ Y}
    (hu : CauchySeq u) (x : X) : CauchySeq (fun n ↦ u n x) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
  let M : ℝ := max 1 (dist x x₀ ^ (α : ℝ))
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / M) (div_pos hε hM)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [dist_eq_norm]
  calc
    ‖u m x - u n x‖ = ‖(u m - u n) x‖ := rfl
    _ ≤ ‖(u m - u n) x₀‖ + nnHolderNorm α ((u m - u n : AnchoredHolderSpace α x₀ Y) : X → Y) *
          dist x x₀ ^ (α : ℝ) := (u m - u n).norm_apply_le_add x
    _ ≤ M * ‖(u m - u n) x₀‖ +
          M * nnHolderNorm α ((u m - u n : AnchoredHolderSpace α x₀ Y) : X → Y) := by
      have h1 : (1 : ℝ) ≤ M := le_max_left _ _
      have h2 : dist x x₀ ^ (α : ℝ) ≤ M := le_max_right _ _
      refine add_le_add (le_mul_of_one_le_left (norm_nonneg _) h1) ?_
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left h2 NNReal.zero_le_coe
    _ = M * ‖u m - u n‖ := by rw [← mul_add, ← norm_def]
    _ = M * dist (u m) (u n) := by rw [dist_eq_norm]
    _ < M * (ε / M) := mul_lt_mul_of_pos_left (hN m hm n hn) hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

private theorem holderWith_sub_limit {u : ℕ → AnchoredHolderSpace α x₀ Y}
    {F : X → Y} (hF : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (F x)))
    (N : ℕ) (C : ℝ≥0) (hbound : ∀ n ≥ N, ‖u n - u N‖ ≤ C) :
    HolderWith C α (fun x ↦ F x - u N x) := by
  intro x y
  refine le_of_tendsto (((hF x).sub tendsto_const_nhds).edist ((hF y).sub tendsto_const_nhds)) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hsem : nnHolderNorm α ((u n - u N : AnchoredHolderSpace α x₀ Y) : X → Y) ≤ C := by
    exact_mod_cast (nnHolderNorm_le (u n - u N)).trans (hbound n hn)
  exact ((u n - u N).holderWith x y).trans (by gcongr)

/-- `PaperLib.Analysis.Holder.AnchoredHolderSpace` is a Banach space whenever the codomain `Y` is
complete, with no boundedness assumption on `X`. -/
instance instCompleteSpace [CompleteSpace Y] :
    CompleteSpace (AnchoredHolderSpace α x₀ Y) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hpt : ∀ x : X, ∃ y : Y, Tendsto (fun n ↦ u n x) atTop (𝓝 y) :=
      fun x ↦ cauchySeq_tendsto_of_complete (cauchySeq_eval hu x)
    choose F hF using hpt
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
    have hbd₁ : ∀ n ≥ N₁, ‖u n - u N₁‖ ≤ (1 : ℝ≥0) := fun n hn ↦ by
      simpa only [NNReal.coe_one, dist_eq_norm] using (hN₁ n hn N₁ le_rfl).le
    have hFholder : MemHolder α F := by
      have hsub := (holderWith_sub_limit hF N₁ 1 hbd₁).memHolder.add (u N₁).memHolder
      have heq : (fun x ↦ F x - u N₁ x) + (u N₁ : X → Y) = F := by
        funext x; exact sub_add_cancel _ _
      rwa [heq] at hsub
    refine ⟨ofMemHolder F hFholder, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    let C : ℝ≥0 := ⟨ε / 3, div_nonneg hε.le (by norm_num)⟩
    have hC : (C : ℝ) = ε / 3 := rfl
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 3) (div_pos hε (by norm_num))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hbd : ∀ m ≥ n, ‖u m - u n‖ ≤ (C : ℝ) := fun m hm ↦ by
      rw [hC, ← dist_eq_norm]
      exact (hN m (hn.trans hm) n hn).le
    have hsem : nnHolderNorm α ((ofMemHolder (x₀ := x₀) F hFholder - u n :
        AnchoredHolderSpace α x₀ Y) : X → Y) ≤ C := by
      have heq_sub : ((ofMemHolder (x₀ := x₀) F hFholder - u n :
          AnchoredHolderSpace α x₀ Y) : X → Y) = fun x ↦ F x - u n x := rfl
      rw [heq_sub]
      exact (holderWith_sub_limit hF n C hbd).nnholderNorm_le
    have hanchor : ‖(ofMemHolder (x₀ := x₀) F hFholder - u n) x₀‖ ≤ (C : ℝ) := by
      rw [sub_apply, ofMemHolder_apply, ← dist_eq_norm, dist_comm]
      refine le_of_tendsto (tendsto_const_nhds.dist (hF x₀)) ?_
      filter_upwards [eventually_ge_atTop n] with m hm
      rw [dist_eq_norm, norm_sub_rev]
      exact (norm_apply_anchor_le (u m - u n)).trans (hbd m hm)
    rw [dist_comm, dist_eq_norm, norm_def]
    calc
      ‖(ofMemHolder (x₀ := x₀) F hFholder - u n) x₀‖ +
          (nnHolderNorm α ((ofMemHolder (x₀ := x₀) F hFholder - u n :
            AnchoredHolderSpace α x₀ Y) : X → Y) : ℝ)
          ≤ C + C := add_le_add hanchor (by exact_mod_cast hsem)
      _ < ε := by rw [hC]; linarith

/-- Constant function as an element of `PaperLib.Analysis.Holder.AnchoredHolderSpace`. -/
def const (c : Y) : AnchoredHolderSpace α x₀ Y :=
  ofMemHolder (fun _ ↦ c) memHolder_const

@[simp]
theorem const_apply (c : Y) (x : X) : const (α := α) (x₀ := x₀) c x = c := by
  rfl

/-- Norm of a constant function in `PaperLib.Analysis.Holder.AnchoredHolderSpace`. -/
@[simp]
theorem norm_const (c : Y) : ‖const (α := α) (x₀ := x₀) c‖ = ‖c‖ := by
  rw [norm_def, const_apply]
  have h : nnHolderNorm α (fun _ : X ↦ c) = 0 := nnHolderNorm_const X α c
  change ‖c‖ + (nnHolderNorm α (fun _ : X ↦ c) : ℝ) = ‖c‖
  rw [h, NNReal.coe_zero, add_zero]

@[simp] theorem const_zero : const (α := α) (x₀ := x₀) (0 : Y) = 0 := by ext; rfl

@[simp] theorem const_add (c d : Y) :
    const (α := α) (x₀ := x₀) (c + d) = const c + const d := by ext; rfl

@[simp] theorem const_smul (c : ℝ) (d : Y) :
    const (α := α) (x₀ := x₀) (c • d) = c • const d := by ext; rfl

/-- Constant inclusion as a continuous linear map into
`PaperLib.Analysis.Holder.AnchoredHolderSpace`. -/
def constL : Y →L[ℝ] AnchoredHolderSpace α x₀ Y :=
  LinearMap.mkContinuous
    { toFun := const
      map_add' := const_add
      map_smul' := const_smul }
    1 fun c ↦ by simp

@[simp]
theorem constL_apply (c : Y) : constL (α := α) (x₀ := x₀) c = const c := by
  rfl

/-- The constant inclusion has operator norm `1` when `Y` is nontrivial. -/
@[simp]
theorem norm_constL [Nontrivial Y] :
    ‖constL (α := α) (x₀ := x₀) (Y := Y)‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  have h := (constL (α := α) (x₀ := x₀)).le_opNorm y
  simpa only [constL_apply, norm_const, le_mul_iff_one_le_left (norm_pos_iff.mpr hy)] using h

/-- Point evaluation at `x : X` as a continuous linear map on
`PaperLib.Analysis.Holder.AnchoredHolderSpace`. -/
def evalCLM (x : X) : AnchoredHolderSpace α x₀ Y →L[ℝ] Y :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (max 1 (dist x x₀ ^ (α : ℝ)))
    fun f ↦ by
      have h1 : (1 : ℝ) ≤ max 1 (dist x x₀ ^ (α : ℝ)) := le_max_left _ _
      have h2 : dist x x₀ ^ (α : ℝ) ≤ max 1 (dist x x₀ ^ (α : ℝ)) := le_max_right _ _
      refine (f.norm_apply_le_add x).trans ?_
      rw [norm_def, mul_add]
      exact add_le_add
        (le_mul_of_one_le_left (norm_nonneg _) h1)
        (by rw [mul_comm]; gcongr)

@[simp]
theorem evalCLM_apply (x : X) (f : AnchoredHolderSpace α x₀ Y) : evalCLM x f = f x := by
  rfl

@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → AnchoredHolderSpace α x₀ Y) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  simpa only [evalCLM_apply] using map_sum (evalCLM (α := α) (x₀ := x₀) (Y := Y) x) f s

/-- Operator norm bound for point evaluation at `x`. -/
theorem norm_evalCLM_le (x : X) :
    ‖evalCLM (α := α) (x₀ := x₀) (Y := Y) x‖ ≤ max 1 (dist x x₀ ^ (α : ℝ)) :=
  LinearMap.mkContinuous_norm_le _ (le_trans zero_le_one (le_max_left _ _)) _

/-- Operator norm of evaluation at the basepoint `x₀` is at most `1`. -/
theorem norm_evalCLM_anchor_le_one :
    ‖evalCLM (α := α) (x₀ := x₀) (Y := Y) x₀‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  simpa only [evalCLM_apply, one_mul] using f.norm_apply_anchor_le

/-- When `Y` is nontrivial, evaluation at the basepoint has operator norm `1`. -/
@[simp]
theorem norm_evalCLM_anchor [Nontrivial Y] :
    ‖evalCLM (α := α) (x₀ := x₀) (Y := Y) x₀‖ = 1 := by
  refine le_antisymm norm_evalCLM_anchor_le_one ?_
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  have h := (evalCLM (α := α) (x₀ := x₀) x₀).le_opNorm (const y)
  simpa only [evalCLM_apply, const_apply, norm_const,
    le_mul_iff_one_le_left (norm_pos_iff.mpr hy)] using h

/-- Changing the basepoint from `x₀` to `x₁` defines a continuous linear equivalence between
the corresponding anchored Hölder spaces. -/
def changeAnchorCLE (x₁ : X) :
    AnchoredHolderSpace α x₀ Y ≃L[ℝ] AnchoredHolderSpace α x₁ Y :=
  let toL : AnchoredHolderSpace α x₀ Y →L[ℝ] AnchoredHolderSpace α x₁ Y :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ofMemHolder (f : X → Y) f.memHolder
        map_add' := fun _ _ ↦ ext fun _ ↦ rfl
        map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
      (1 + dist x₁ x₀ ^ (α : ℝ))
      fun f ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, norm_def, coe_ofMemHolder]
        have h1 : ‖f x₁‖ ≤ ‖f x₀‖ + nnHolderNorm α (f : X → Y) * dist x₁ x₀ ^ (α : ℝ) :=
          f.norm_apply_le_add x₁
        have h0 : 0 ≤ dist x₁ x₀ ^ (α : ℝ) * ‖f x₀‖ :=
          mul_nonneg (by positivity) (norm_nonneg _)
        rw [norm_def]
        linarith
  let invL : AnchoredHolderSpace α x₁ Y →L[ℝ] AnchoredHolderSpace α x₀ Y :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ofMemHolder (f : X → Y) f.memHolder
        map_add' := fun _ _ ↦ ext fun _ ↦ rfl
        map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
      (1 + dist x₀ x₁ ^ (α : ℝ))
      fun f ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, norm_def, coe_ofMemHolder]
        have h1 : ‖f x₀‖ ≤ ‖f x₁‖ + nnHolderNorm α (f : X → Y) * dist x₀ x₁ ^ (α : ℝ) :=
          f.norm_apply_le_add x₀
        have h0 : 0 ≤ dist x₀ x₁ ^ (α : ℝ) * ‖f x₁‖ :=
          mul_nonneg (by positivity) (norm_nonneg _)
        rw [norm_def]
        linarith
  { toLinearEquiv :=
      { toFun := toL
        invFun := invL
        map_add' := toL.map_add
        map_smul' := toL.map_smul
        left_inv := fun f ↦ ext fun _ ↦ rfl
        right_inv := fun f ↦ ext fun _ ↦ rfl }
    continuous_toFun := toL.continuous
    continuous_invFun := invL.continuous }

@[simp]
theorem changeAnchorCLE_apply (x₁ : X) (f : AnchoredHolderSpace α x₀ Y) (x : X) :
    changeAnchorCLE x₁ f x = f x := by
  rfl

@[simp]
theorem changeAnchorCLE_symm_apply (x₁ : X) (f : AnchoredHolderSpace α x₁ Y) (x : X) :
    (changeAnchorCLE (x₀ := x₀) x₁).symm f x = f x := by
  rfl

/-- Quantitative norm bound under basepoint change `x₀ ↦ x₁`. -/
theorem norm_changeAnchorCLE_apply_le (x₁ : X) (f : AnchoredHolderSpace α x₀ Y) :
    ‖changeAnchorCLE x₁ f‖ ≤ (1 + dist x₁ x₀ ^ (α : ℝ)) * ‖f‖ := by
  rw [norm_def, norm_def]
  have h1 : ‖f x₁‖ ≤
      ‖f x₀‖ + nnHolderNorm α (f : X → Y) * dist x₁ x₀ ^ (α : ℝ) :=
    f.norm_apply_le_add x₁
  have h0 : 0 ≤ dist x₁ x₀ ^ (α : ℝ) * ‖f x₀‖ := mul_nonneg (by positivity) (norm_nonneg _)
  change ‖f x₁‖ + (nnHolderNorm α (f : X → Y) : ℝ) ≤
    (1 + dist x₁ x₀ ^ (α : ℝ)) * (‖f x₀‖ + nnHolderNorm α (f : X → Y))
  linarith

/-- Continuous linear map forgetting the uniform bound in `TauCeti.HolderSpace α X Y`
to obtain an element of `PaperLib.Analysis.Holder.AnchoredHolderSpace α x₀ Y`, of operator norm
at most `1`. -/
def ofHolderSpaceCLM : HolderSpace α X Y →L[ℝ] AnchoredHolderSpace α x₀ Y :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ofMemHolder (f : X → Y) (by
        simpa only [HolderSpace.coe_toBoundedContinuousFunction] using f.memHolder)
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
    1 fun f ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, norm_def, coe_ofMemHolder,
        HolderSpace.norm_def]
      refine add_le_add ?_ ?_
      · simpa using f.toBoundedContinuousFunction.norm_coe_le_norm x₀
      · rw [HolderSpace.coe_toBoundedContinuousFunction]

@[simp]
theorem ofHolderSpaceCLM_apply (f : HolderSpace α X Y) (x : X) :
    ofHolderSpaceCLM (x₀ := x₀) f x = f x := by
  rfl

/-- `ofHolderSpaceCLM` has operator norm at most `1`. -/
theorem norm_ofHolderSpaceCLM_le_one :
    ‖ofHolderSpaceCLM (α := α) (x₀ := x₀) (Y := Y)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Uniform pointwise norm bound on a bounded metric space in terms of the diameter and
`PaperLib.Analysis.Holder.AnchoredHolderSpace` norm. -/
theorem norm_apply_le_diam_mul [BoundedSpace X]
    (f : AnchoredHolderSpace α x₀ Y) (x : X) :
    ‖f x‖ ≤ max 1 ((Metric.diam (Set.univ : Set X)) ^ (α : ℝ)) * ‖f‖ := by
  have hdiam : dist x x₀ ≤ Metric.diam (Set.univ : Set X) :=
    Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr ‹BoundedSpace X›)
      (Set.mem_univ _) (Set.mem_univ _)
  have h1 : (1 : ℝ) ≤ max 1 ((Metric.diam (Set.univ : Set X)) ^ (α : ℝ)) := le_max_left _ _
  have h2 : dist x x₀ ^ (α : ℝ) ≤ max 1 ((Metric.diam (Set.univ : Set X)) ^ (α : ℝ)) :=
    (Real.rpow_le_rpow dist_nonneg hdiam α.coe_nonneg).trans (le_max_right _ _)
  refine (f.norm_apply_le_add x).trans ?_
  rw [norm_def, mul_add]
  refine add_le_add (le_mul_of_one_le_left (norm_nonneg _) h1) ?_
  rw [mul_comm (max 1 _)]
  exact mul_le_mul_of_nonneg_left h2 NNReal.zero_le_coe

/-- On a bounded metric space with positive exponent `0 < α`, every element of
`PaperLib.Analysis.Holder.AnchoredHolderSpace α x₀ Y` is continuous and bounded, giving a
continuous linear map into `TauCeti.HolderSpace α X Y`. -/
def toHolderSpaceCLM [BoundedSpace X] (hα : 0 < α) :
    AnchoredHolderSpace α x₀ Y →L[ℝ] HolderSpace α X Y :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        HolderSpace.ofBoundedContinuousFunction
          (BoundedContinuousFunction.ofNormedAddCommGroup (f : X → Y) (f.continuous hα)
            (max 1 ((Metric.diam (Set.univ : Set X)) ^ (α : ℝ)) * ‖f‖)
            (norm_apply_le_diam_mul f))
          (by simpa only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using f.memHolder)
      map_add' := fun _ _ ↦ HolderSpace.ext fun _ ↦ by
        simp only [HolderSpace.add_apply, HolderSpace.ofBoundedContinuousFunction_apply,
          BoundedContinuousFunction.coe_ofNormedAddCommGroup, add_apply]
      map_smul' := fun _ _ ↦ HolderSpace.ext fun _ ↦ by
        simp only [RingHom.id_apply, HolderSpace.smul_apply,
          HolderSpace.ofBoundedContinuousFunction_apply,
          BoundedContinuousFunction.coe_ofNormedAddCommGroup, smul_apply] }
    (max 1 ((Metric.diam (Set.univ : Set X)) ^ (α : ℝ)) + 1)
    fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, HolderSpace.norm_def,
        HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction,
        add_mul, one_mul, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      have hsup :
          ‖BoundedContinuousFunction.ofNormedAddCommGroup (f : X → Y) (f.continuous hα)
            (max 1 ((Metric.diam (Set.univ : Set X)) ^ (α : ℝ)) * ‖f‖)
            (norm_apply_le_diam_mul f)‖ ≤
          max 1 ((Metric.diam (Set.univ : Set X)) ^ (α : ℝ)) * ‖f‖ :=
        BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _
      exact add_le_add hsup f.nnHolderNorm_le

@[simp]
theorem toHolderSpaceCLM_apply [BoundedSpace X] (hα : 0 < α)
    (f : AnchoredHolderSpace α x₀ Y) (x : X) :
    toHolderSpaceCLM hα f x = f x :=
  HolderSpace.ofBoundedContinuousFunction_apply _ _ x

/-- When all points lie within distance `1` of `x₀` (for instance `x₀ = 0` on `unitInterval`)
and `0 < α`, the uniform norm of `toHolderSpaceCLM hα f` is at most `‖f‖`. -/
theorem norm_toBoundedContinuousFunction_toHolderSpaceCLM_le [BoundedSpace X] (hα : 0 < α)
    (f : AnchoredHolderSpace α x₀ Y) (hX : ∀ x : X, dist x x₀ ≤ 1) :
    ‖(toHolderSpaceCLM hα f).toBoundedContinuousFunction‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x ↦ by
    simpa [toHolderSpaceCLM_apply] using f.norm_apply_le_of_dist_le_one hX x

/-- Continuous linear equivalence between `PaperLib.Analysis.Holder.AnchoredHolderSpace α x₀ Y`
and `TauCeti.HolderSpace α X Y` on any bounded metric space `X` when `0 < α`. -/
def equivHolderSpaceCLE [BoundedSpace X] (hα : 0 < α) :
    AnchoredHolderSpace α x₀ Y ≃L[ℝ] HolderSpace α X Y where
  toLinearEquiv :=
    { toFun := toHolderSpaceCLM hα
      invFun := ofHolderSpaceCLM
      map_add' := (toHolderSpaceCLM hα).map_add
      map_smul' := (toHolderSpaceCLM hα).map_smul
      left_inv := fun _ ↦ ext fun _ ↦ by
        rw [ofHolderSpaceCLM_apply, toHolderSpaceCLM_apply]
      right_inv := fun _ ↦ HolderSpace.ext fun x ↦ by
        rw [toHolderSpaceCLM_apply, ofHolderSpaceCLM_apply] }
  continuous_toFun := (toHolderSpaceCLM hα).continuous
  continuous_invFun := ofHolderSpaceCLM.continuous

@[simp]
theorem equivHolderSpaceCLE_apply [BoundedSpace X] (hα : 0 < α)
    (f : AnchoredHolderSpace α x₀ Y) (x : X) :
    equivHolderSpaceCLE (x₀ := x₀) hα f x = f x :=
  toHolderSpaceCLM_apply hα f x

@[simp]
theorem equivHolderSpaceCLE_symm_apply [BoundedSpace X] (hα : 0 < α)
    (f : HolderSpace α X Y) (x : X) :
    (equivHolderSpaceCLE (x₀ := x₀) hα).symm f x = f x :=
  ofHolderSpaceCLM_apply f x

/-- Precomposition with a `K`-Lipschitz map `g : X' → X` sends
`PaperLib.Analysis.Holder.AnchoredHolderSpace α (g x₀') Y` continuously linearly into
`PaperLib.Analysis.Holder.AnchoredHolderSpace α x₀' Y` with operator norm at most
`max 1 (K ^ α)`. -/
def compLipschitzL {X' : Type*} [MetricSpace X'] (g : X' → X) {K : ℝ≥0}
    (hg : LipschitzWith K g) (x₀' : X') :
    AnchoredHolderSpace α (g x₀') Y →L[ℝ] AnchoredHolderSpace α x₀' Y :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ofMemHolder (f ∘ g)
        (by simpa only [mul_one] using (f.holderWith.comp (holderWith_one.mpr hg)).memHolder)
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
    (max 1 ((K : ℝ) ^ (α : ℝ)))
    fun f ↦ by
      have hH : HolderWith (nnHolderNorm α (f : X → Y) * K ^ (α : ℝ)) α (f ∘ g) := by
        simpa only [mul_one] using f.holderWith.comp (holderWith_one.mpr hg)
      have h1 : (1 : ℝ) ≤ max 1 ((K : ℝ) ^ (α : ℝ)) := le_max_left _ _
      have hK : (K : ℝ) ^ (α : ℝ) ≤ max 1 ((K : ℝ) ^ (α : ℝ)) := le_max_right _ _
      rw [LinearMap.coe_mk, AddHom.coe_mk, norm_def, ofMemHolder_apply, coe_ofMemHolder]
      calc
        ‖f (g x₀')‖ + (nnHolderNorm α ((f : X → Y) ∘ g) : ℝ)
            ≤ ‖f (g x₀')‖ + ((nnHolderNorm α (f : X → Y) * K ^ (α : ℝ) : ℝ≥0) : ℝ) := by
          gcongr
          exact hH.nnholderNorm_le
        _ ≤ max 1 ((K : ℝ) ^ (α : ℝ)) * ‖f (g x₀')‖ +
              max 1 ((K : ℝ) ^ (α : ℝ)) * (nnHolderNorm α (f : X → Y) : ℝ) := by
          refine add_le_add (le_mul_of_one_le_left (norm_nonneg _) h1) ?_
          rw [mul_comm, NNReal.coe_mul, NNReal.coe_rpow]
          exact mul_le_mul_of_nonneg_right hK NNReal.zero_le_coe
        _ = max 1 ((K : ℝ) ^ (α : ℝ)) * ‖f‖ := by rw [← mul_add, ← norm_def]

@[simp]
theorem compLipschitzL_apply {X' : Type*} [MetricSpace X'] (g : X' → X) {K : ℝ≥0}
    (hg : LipschitzWith K g) (x₀' : X') (f : AnchoredHolderSpace α (g x₀') Y) (x : X') :
    compLipschitzL g hg x₀' f x = f (g x) := by
  rfl

/-- Operator norm bound for Lipschitz precomposition on
`PaperLib.Analysis.Holder.AnchoredHolderSpace`. -/
theorem norm_compLipschitzL_le {X' : Type*} [MetricSpace X'] (g : X' → X) {K : ℝ≥0}
    (hg : LipschitzWith K g) (x₀' : X') :
    ‖compLipschitzL (α := α) (Y := Y) g hg x₀'‖ ≤ max 1 ((K : ℝ) ^ (α : ℝ)) :=
  LinearMap.mkContinuous_norm_le _ (le_trans zero_le_one (le_max_left _ _)) _

/-- Postcomposition with a continuous linear map `g : Y →L[ℝ] Y'` acts boundedly on
`PaperLib.Analysis.Holder.AnchoredHolderSpace` with operator norm at most `‖g‖`. -/
def compLeftL {Y' : Type*} [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] (g : Y →L[ℝ] Y') :
    AnchoredHolderSpace α x₀ Y →L[ℝ] AnchoredHolderSpace α x₀ Y' :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ofMemHolder (g ∘ f) (by
        simpa only [one_mul, NNReal.coe_one, NNReal.rpow_one] using
          ((holderWith_one.mpr g.lipschitzWith).comp f.holderWith).memHolder)
      map_add' := fun _ _ ↦ ext fun x ↦ map_add g _ _
      map_smul' := fun c f ↦ ext fun x ↦ map_smul g c _ }
    ‖g‖
    fun f ↦ by
      have hH : HolderWith (‖g‖₊ * nnHolderNorm α (f : X → Y)) α (g ∘ f) := by
        simpa only [one_mul, NNReal.coe_one, NNReal.rpow_one] using
          (holderWith_one.mpr g.lipschitzWith).comp f.holderWith
      refine (norm_le_of_norm_anchor_le_of_holderWith (M := ‖g‖ * ‖f x₀‖)
        (K := ‖g‖₊ * nnHolderNorm α (f : X → Y)) (g.le_opNorm _) hH).trans ?_
      rw [norm_def, mul_add, NNReal.coe_mul, coe_nnNorm]

@[simp]
theorem compLeftL_apply {Y' : Type*} [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    (g : Y →L[ℝ] Y') (f : AnchoredHolderSpace α x₀ Y) (x : X) :
    compLeftL g f x = g (f x) := by
  rfl

/-- Operator norm bound for postcomposition on
`PaperLib.Analysis.Holder.AnchoredHolderSpace`. -/
theorem norm_compLeftL_le {Y' : Type*} [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    (g : Y →L[ℝ] Y') :
    ‖compLeftL (α := α) (x₀ := x₀) g‖ ≤ ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg g) _

/-- Closedness of single-point value constraints `{f | f x₁ = y₁}` in
`PaperLib.Analysis.Holder.AnchoredHolderSpace`. -/
theorem isClosed_setOf_apply_eq (x₁ : X) (y₁ : Y) :
    IsClosed { f : AnchoredHolderSpace α x₀ Y | f x₁ = y₁ } :=
  isClosed_singleton.preimage (evalCLM x₁).continuous

/-- When `Y` is complete, the single-point pinned subspace `{f : AnchoredHolderSpace α x₀ Y //
f x₁ = y₁}` is a complete metric space. -/
theorem completeSpace_setOf_apply_eq [CompleteSpace Y] (x₁ : X) (y₁ : Y) :
    CompleteSpace { f : AnchoredHolderSpace α x₀ Y // f x₁ = y₁ } :=
  (isClosed_setOf_apply_eq x₁ y₁).completeSpace_coe

/-- Closedness of two-point pinned value constraints `{f | f x₀ = y₀ ∧ f x₁ = y₁}` in
`PaperLib.Analysis.Holder.AnchoredHolderSpace`. -/
theorem isClosed_setOf_apply_eq_pair (x₁ : X) (y₀ y₁ : Y) :
    IsClosed { f : AnchoredHolderSpace α x₀ Y | f x₀ = y₀ ∧ f x₁ = y₁ } :=
  (isClosed_setOf_apply_eq x₀ y₀).inter (isClosed_setOf_apply_eq x₁ y₁)

/-- When `Y` is complete, the pinned subspace `{f : AnchoredHolderSpace α x₀ Y // f x₀ = y₀ ∧
f x₁ = y₁}` is a complete metric space. -/
theorem completeSpace_setOf_apply_eq_pair [CompleteSpace Y] (x₁ : X) (y₀ y₁ : Y) :
    CompleteSpace { f : AnchoredHolderSpace α x₀ Y // f x₀ = y₀ ∧ f x₁ = y₁ } :=
  (isClosed_setOf_apply_eq_pair x₁ y₀ y₁).completeSpace_coe

end Core

end AnchoredHolderSpace

section KernelAndBenchmarks

/-- The closed linear subspace of anchored Hölder functions vanishing at the basepoint `x₀`,
on which `‖f‖ = [f]_α`. -/
def anchoredKernelSubmodule (α : ℝ≥0) {X : Type u} (x₀ : X) (Y : Type v)
    [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Submodule ℝ (AnchoredHolderSpace α x₀ Y) where
  carrier := { f : AnchoredHolderSpace α x₀ Y | f x₀ = 0 }
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change (a + b) x₀ = 0
    rw [AnchoredHolderSpace.add_apply, ha, hb, add_zero]
  smul_mem' c {a} ha := by
    change (c • a) x₀ = 0
    rw [AnchoredHolderSpace.smul_apply, ha, smul_zero]

/-- Membership in `PaperLib.Analysis.Holder.anchoredKernelSubmodule` is vanishing at the
basepoint `x₀`. -/
@[simp, grind =]
theorem mem_anchoredKernelSubmodule_iff {α : ℝ≥0} {X : Type u} {x₀ : X} {Y : Type v}
    [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : AnchoredHolderSpace α x₀ Y} :
    f ∈ anchoredKernelSubmodule α x₀ Y ↔ f x₀ = 0 := by
  rfl

/-- On `PaperLib.Analysis.Holder.anchoredKernelSubmodule`, the norm reduces to the Hölder
seminorm. -/
theorem norm_coe_anchoredKernelSubmodule {α : ℝ≥0} {X : Type u} {x₀ : X} {Y : Type v}
    [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : anchoredKernelSubmodule α x₀ Y) :
    ‖(f : AnchoredHolderSpace α x₀ Y)‖ =
      nnHolderNorm α ((f : AnchoredHolderSpace α x₀ Y) : X → Y) := by
  rw [AnchoredHolderSpace.norm_def, f.2, norm_zero, zero_add]

/-- `PaperLib.Analysis.Holder.anchoredKernelSubmodule` is closed in
`PaperLib.Analysis.Holder.AnchoredHolderSpace`. -/
theorem isClosed_anchoredKernelSubmodule (α : ℝ≥0) {X : Type u} (x₀ : X) (Y : Type v)
    [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    IsClosed (anchoredKernelSubmodule α x₀ Y : Set (AnchoredHolderSpace α x₀ Y)) :=
  AnchoredHolderSpace.isClosed_setOf_apply_eq x₀ 0

/-- `PaperLib.Analysis.Holder.anchoredKernelSubmodule` is a Banach space when `Y` is complete. -/
instance instCompleteSpaceAnchoredKernelSubmodule {α : ℝ≥0} {X : Type u} {x₀ : X} {Y : Type v}
    [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    CompleteSpace (anchoredKernelSubmodule α x₀ Y) :=
  (isClosed_anchoredKernelSubmodule α x₀ Y).completeSpace_coe

/-- Positive unbounded-domain benchmark: `id : ℝ → ℝ` belongs to
`PaperLib.Analysis.Holder.AnchoredHolderSpace 1 (0 : ℝ) ℝ` (whereas `TauCeti.HolderSpace 1 ℝ ℝ`
excludes it) and has norm `1`. -/
def AnchoredHolderSpace.idAnchoredHolder : AnchoredHolderSpace 1 (0 : ℝ) ℝ :=
  AnchoredHolderSpace.ofLipschitz id LipschitzWith.id

theorem AnchoredHolderSpace.idAnchoredHolder_apply (x : ℝ) :
    AnchoredHolderSpace.idAnchoredHolder x = x := by
  rfl

@[simp]
theorem AnchoredHolderSpace.norm_idAnchoredHolder :
    ‖AnchoredHolderSpace.idAnchoredHolder‖ = 1 := by
  rw [AnchoredHolderSpace.norm_def, AnchoredHolderSpace.idAnchoredHolder_apply, norm_zero, zero_add]
  have hle : nnHolderNorm 1 (AnchoredHolderSpace.idAnchoredHolder : ℝ → ℝ) ≤ 1 :=
    (LipschitzWith.id.holderWith).nnholderNorm_le
  have hge : (1 : ℝ≥0) ≤ nnHolderNorm 1 (AnchoredHolderSpace.idAnchoredHolder : ℝ → ℝ) := by
    have hd := AnchoredHolderSpace.idAnchoredHolder.holderWith.dist_le 0 1
    simpa [Real.dist_eq, AnchoredHolderSpace.idAnchoredHolder_apply] using hd
  exact_mod_cast le_antisymm hle hge

/-- The identity map on `ℝ` does not belong to the bounded Hölder space
`TauCeti.HolderSpace 1 ℝ ℝ`. -/
theorem AnchoredHolderSpace.not_exists_holderSpace_id :
    ¬ ∃ f : HolderSpace 1 ℝ ℝ, (f : ℝ → ℝ) = id := by
  rintro ⟨f, hf⟩
  let M : ℝ := ‖f.toBoundedContinuousFunction‖ + 1
  have hbd := f.toBoundedContinuousFunction.norm_coe_le_norm M
  have hval : (f : ℝ → ℝ) M = M := congrFun hf M
  have hle : |M| ≤ ‖f.toBoundedContinuousFunction‖ := by
    simpa [HolderSpace.coe_toBoundedContinuousFunction, Real.norm_eq_abs, hval] using hbd
  have hM_nonneg : 0 ≤ M :=
    add_nonneg (norm_nonneg f.toBoundedContinuousFunction) zero_le_one
  rw [abs_of_nonneg hM_nonneg] at hle
  linarith

/-- Negative Lipschitz sharpness benchmark: `x ↦ Real.sqrt x` on `unitInterval` fails to lie
in `MemHolder 1` (and hence lies outside
`PaperLib.Analysis.Holder.AnchoredHolderSpace 1 (0 : unitInterval) ℝ`). -/
theorem not_memHolder_one_sqrt_unitInterval :
    ¬ MemHolder 1 (fun x : unitInterval ↦ Real.sqrt (x : ℝ)) := by
  intro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (C : ℝ)
  have hn1 : (1 : ℝ) ≤ n := by
    have : (0 : ℝ) < n := lt_of_le_of_lt C.coe_nonneg hn
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast this : 0 < n)
  have hmem : (1 / (n : ℝ) ^ 2) ∈ unitInterval :=
    ⟨by positivity, div_le_one_of_le₀ (one_le_pow₀ hn1) (by positivity)⟩
  let x : unitInterval := ⟨1 / (n : ℝ) ^ 2, hmem⟩
  have hd := hC.dist_le x 0
  have hL : dist (Real.sqrt (x : ℝ)) (Real.sqrt ((0 : unitInterval) : ℝ)) = 1 / (n : ℝ) := by
    simp only [x, Real.dist_eq, Set.Icc.coe_zero, Real.sqrt_zero, sub_zero,
      Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (le_trans zero_le_one hn1),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / n)]
  have hR : (C : ℝ) * dist x 0 ^ ((1 : ℝ≥0) : ℝ) = (C : ℝ) * (1 / (n : ℝ) ^ 2) := by
    simp only [x, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, NNReal.coe_one,
      Real.rpow_one, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2)]
  rw [hL, hR] at hd
  have hpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hmul : (n : ℝ) ≤ (C : ℝ) := by
    have : (1 / (n : ℝ)) * (n : ℝ) ^ 2 ≤ ((C : ℝ) * (1 / (n : ℝ) ^ 2)) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    field_simp at this
    exact this
  linarith

/-- Exponent-zero sharpness benchmark: at `α = 0`, the discontinuous step indicator
`if x = 0 then 0 else 1` belongs to
`PaperLib.Analysis.Holder.AnchoredHolderSpace 0 (0 : unitInterval) ℝ`,
showing why continuity requires `0 < α` in `toHolderSpaceCLM`. -/
def stepUnitIntervalAnchoredZero : AnchoredHolderSpace 0 (0 : unitInterval) ℝ :=
  AnchoredHolderSpace.ofMemHolder (fun x : unitInterval ↦ if x = 0 then 0 else 1)
    ⟨2, fun x y ↦ by
      rw [edist_dist, Real.dist_eq, NNReal.coe_zero, ENNReal.rpow_zero, mul_one]
      have hab : |((if x = 0 then (0 : ℝ) else 1) - if y = 0 then 0 else 1)| ≤ 2 := by
        split_ifs <;> norm_num
      exact (ENNReal.ofReal_le_ofReal hab).trans_eq (by norm_num)⟩

theorem stepUnitIntervalAnchoredZero_apply (x : unitInterval) :
    stepUnitIntervalAnchoredZero x = if x = 0 then 0 else 1 := by
  rfl

/-- The exponent-zero step indicator is discontinuous at `0 : unitInterval`. -/
theorem not_continuousAt_stepUnitIntervalAnchoredZero_zero :
    ¬ ContinuousAt (stepUnitIntervalAnchoredZero : unitInterval → ℝ) 0 := by
  intro hcont
  let seq : ℕ → unitInterval := fun n ↦
    ⟨1 / ((n : ℝ) + 1), ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩
  have htend : Tendsto seq atTop (𝓝 (0 : unitInterval)) := by
    rw [tendsto_subtype_rng]
    simpa only [seq, Set.Icc.coe_zero] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n : ℕ ↦ stepUnitIntervalAnchoredZero (seq n)) atTop (𝓝 (0 : ℝ)) := by
    have hcomp := hcont.tendsto.comp htend
    rwa [show stepUnitIntervalAnchoredZero 0 = 0 from by
      simp [stepUnitIntervalAnchoredZero_apply]] at hcomp
  have hval : ∀ n : ℕ, stepUnitIntervalAnchoredZero (seq n) = 1 := fun n ↦ by
    rw [stepUnitIntervalAnchoredZero_apply]
    have hne : seq n ≠ 0 := by
      intro heq
      have hcoe := congrArg Subtype.val heq
      simp only [seq, Set.Icc.coe_zero] at hcoe
      exact (div_pos zero_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).ne' hcoe
    simp [hne]
  simp only [hval, tendsto_const_nhds_iff] at hlim
  exact one_ne_zero hlim

/-- The exponent-zero step indicator is not continuous on `unitInterval`. -/
theorem not_continuous_stepUnitIntervalAnchoredZero :
    ¬ Continuous (stepUnitIntervalAnchoredZero : unitInterval → ℝ) :=
  fun h ↦ not_continuousAt_stepUnitIntervalAnchoredZero_zero h.continuousAt

/-- Consequently, `stepUnitIntervalAnchoredZero` does not belong to the bounded Hölder space
`TauCeti.HolderSpace 0 unitInterval ℝ`. -/
theorem not_exists_holderSpace_stepUnitIntervalAnchoredZero :
    ¬ ∃ f : HolderSpace 0 unitInterval ℝ,
      (f : unitInterval → ℝ) = stepUnitIntervalAnchoredZero := by
  rintro ⟨f, hf⟩
  have hc : Continuous (stepUnitIntervalAnchoredZero : unitInterval → ℝ) := by
    rw [← hf]
    simpa only [HolderSpace.coe_toBoundedContinuousFunction] using
      f.toBoundedContinuousFunction.continuous
  exact not_continuous_stepUnitIntervalAnchoredZero hc

end KernelAndBenchmarks

end PaperLib.Analysis.Holder
