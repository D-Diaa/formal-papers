/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Center-Unstable Blender Reference Boxes and Strict `C¹`-Open Criteria

Geometric reference boxes, horizontal slabs, cone fields, curves, surfaces, invariant sets, and
the strictly `C¹`-open criterion for three-dimensional center-unstable (cu-)blender-horseshoes
following Bonatti and Díaz (Trans. Amer. Math. Soc. 364 (2012), §3.2 and Lemma 3.9).

Given a reference box `B : Dynamics.CuBlenderBox` in `ℝ³` with two disjoint horizontal slabs
`S₀`, `S₁`, strong-unstable (`uu`), unstable (`u`), and stable (`s`) cones, and a central
superposition interval, `Dynamics.IsStrictCuBlenderMap B F` states a strictly `C¹`-open
criterion for `C¹` maps `F : ℝ³ → ℝ³`. We establish the basic geometry of boxes and slabs,
coordinate matrix-entry bounds for continuous linear maps, sharpness via the identity map
(`not_isStrictCuBlenderMap_id`), and `C¹`-openness on `B.box`
(`IsStrictCuBlenderMap.exists_c1_ball`).

## Main declarations

* `Dynamics.CuBlenderBox`, `Dynamics.CuBlenderBox.box`, `Dynamics.CuBlenderBox.slabYLo`,
  `Dynamics.CuBlenderBox.slabYHi`, `Dynamics.CuBlenderBox.slabSign`, `Dynamics.CuBlenderBox.slab`,
  `Dynamics.CuBlenderBox.uuCone`, `Dynamics.CuBlenderBox.uCone`, `Dynamics.CuBlenderBox.sCone`,
  `Dynamics.CuBlenderBox.uWeightNorm`: reference box, disjoint slabs, cones, adapted norm.
* `Dynamics.IsUuCurve`, `Dynamics.InSuperposition`, `Dynamics.IsUSurface`,
  `Dynamics.CuBlenderBox.localStableSet`, `Dynamics.maximalInvariantSet`: curves, surfaces,
  invariant sets.
* `Dynamics.clmEntry`, `Dynamics.clmEntry_apply`, `Dynamics.abs_clmEntry_sub_le`:
  coordinate matrix entries of continuous linear endomorphisms on `ℝ³`.
* `Dynamics.CuBlenderBox.HasConeCompatibility`, `Dynamics.HasBlenderMatrixBounds`,
  `Dynamics.IsStrictCuBlenderMap`: strict `C¹`-open cu-blender criterion.
* `Dynamics.not_isStrictCuBlenderMap_id`: sharpness witness on the identity map.
* `Dynamics.IsStrictCuBlenderMap.exists_c1_ball`: `C¹`-openness on `B.box`.
-/

public section

open Filter Set Topology
open scoped ContDiff Topology

namespace Dynamics

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Reference box, slabs, and cones -/

/-- Reference 3-box in `ℝ³` with two disjoint horizontal `y`-slabs, `uu`/`u`/`s` cone slopes,
an adapted unstable norm weight, and a central `z`-superposition interval. -/
@[ext]
structure CuBlenderBox where
  /-- Lower `x`-bound of the reference box. -/
  xLo : ℝ
  /-- Upper `x`-bound of the reference box. -/
  xHi : ℝ
  /-- Lower `y`-bound of the reference box. -/
  yLo : ℝ
  /-- Upper `y`-bound of the reference box. -/
  yHi : ℝ
  /-- Lower `z`-bound of the reference box. -/
  zLo : ℝ
  /-- Upper `z`-bound of the reference box. -/
  zHi : ℝ
  /-- Lower `y`-bound of slab `S₀`. -/
  y0Lo : ℝ
  /-- Upper `y`-bound of slab `S₀`. -/
  y0Hi : ℝ
  /-- Lower `y`-bound of slab `S₁`. -/
  y1Lo : ℝ
  /-- Upper `y`-bound of slab `S₁`. -/
  y1Hi : ℝ
  /-- Reference `y`-coordinate between `S₀` and `S₁`. -/
  yMid : ℝ
  /-- Lower `z`-bound of the superposition interval. -/
  zSupLo : ℝ
  /-- Upper `z`-bound of the superposition interval. -/
  zSupHi : ℝ
  /-- Midpoint `z`-coordinate splitting the superposition interval. -/
  zMid : ℝ
  /-- `x`-slope bound for the `uu`-cone. -/
  αx : ℝ
  /-- `z`-slope bound for the `uu`-cone. -/
  αz : ℝ
  /-- `x`-slope bound for the `u`-cone (and reciprocal slope bound for the `s`-cone). -/
  β : ℝ
  /-- Positive weight on `|v₂|` in the adapted unstable norm `|v₁| + cWeight * |v₂|`. -/
  cWeight : ℝ
  hx : xLo < xHi
  hy0Lo : yLo < y0Lo
  hy0 : y0Lo < y0Hi
  hy0Mid : y0Hi < yMid
  hyMid1 : yMid < y1Lo
  hy1 : y1Lo < y1Hi
  hy1Hi : y1Hi < yHi
  hzSupMidLo : zSupLo < zMid
  hzSupMidHi : zMid < zSupHi
  hαx : 0 < αx
  hαz : 0 < αz
  hβ : 0 < β
  hcWeight : 0 < cWeight
  hzSpanLo : zLo ≤ zSupLo - αz * max (yMid - yLo) (yHi - yMid)
  hzSpanHi : zSupHi + αz * max (yMid - yLo) (yHi - yMid) ≤ zHi

namespace CuBlenderBox

/-- The closed reference box `[xLo, xHi] × [yLo, yHi] × [zLo, zHi]` in `ℝ³`. -/
def box (B : CuBlenderBox) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ Icc B.xLo B.xHi ∧ p 1 ∈ Icc B.yLo B.yHi ∧ p 2 ∈ Icc B.zLo B.zHi}

/-- Lower `y`-bound of the slab indexed by `b : Bool`. -/
def slabYLo (B : CuBlenderBox) (b : Bool) : ℝ := if b then B.y1Lo else B.y0Lo

/-- Upper `y`-bound of the slab indexed by `b : Bool`. -/
def slabYHi (B : CuBlenderBox) (b : Bool) : ℝ := if b then B.y1Hi else B.y0Hi

/-- Orientation sign `+1` on `S₁` (`b = true`) and `-1` on `S₀` (`b = false`). -/
def slabSign (b : Bool) : ℝ := if b then 1 else -1

/-- The closed horizontal slab `S₀` (`b = false`) or `S₁` (`b = true`) inside `B.box`. -/
def slab (B : CuBlenderBox) (b : Bool) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ Icc B.xLo B.xHi ∧ p 1 ∈ Icc (B.slabYLo b) (B.slabYHi b) ∧ p 2 ∈ Icc B.zLo B.zHi}

/-- Strong-unstable (`uu`) cone: `|v₀| ≤ αx |v₁|` and `|v₂| ≤ αz |v₁|`. -/
def uuCone (B : CuBlenderBox) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | |v 0| ≤ B.αx * |v 1| ∧ |v 2| ≤ B.αz * |v 1|}

/-- Center-unstable (`u`) cone: `|v₀| ≤ β max(|v₁|, |v₂|)`. -/
def uCone (B : CuBlenderBox) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | |v 0| ≤ B.β * max |v 1| |v 2|}

/-- Stable (`s`) cone: `max(|v₁|, |v₂|) ≤ β⁻¹ |v₀|`. -/
def sCone (B : CuBlenderBox) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | max |v 1| |v 2| ≤ B.β⁻¹ * |v 0|}

/-- Adapted unstable seminorm `|v₁| + cWeight * |v₂|` on `ℝ³`. -/
def uWeightNorm (B : CuBlenderBox) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  |v 1| + B.cWeight * |v 2|

theorem box_def (B : CuBlenderBox) :
    B.box = {p | p 0 ∈ Icc B.xLo B.xHi ∧ p 1 ∈ Icc B.yLo B.yHi ∧ p 2 ∈ Icc B.zLo B.zHi} := by rfl

theorem slabYLo_def (B : CuBlenderBox) (b : Bool) :
    B.slabYLo b = if b then B.y1Lo else B.y0Lo := by rfl

@[simp] theorem slabYLo_false (B : CuBlenderBox) : B.slabYLo false = B.y0Lo := by rfl

@[simp] theorem slabYLo_true (B : CuBlenderBox) : B.slabYLo true = B.y1Lo := by rfl

theorem slabYHi_def (B : CuBlenderBox) (b : Bool) :
    B.slabYHi b = if b then B.y1Hi else B.y0Hi := by rfl

@[simp] theorem slabYHi_false (B : CuBlenderBox) : B.slabYHi false = B.y0Hi := by rfl

@[simp] theorem slabYHi_true (B : CuBlenderBox) : B.slabYHi true = B.y1Hi := by rfl

theorem slabSign_def (b : Bool) : slabSign b = if b then 1 else -1 := by rfl

@[simp] theorem slabSign_false : slabSign false = -1 := by rfl

@[simp] theorem slabSign_true : slabSign true = 1 := by rfl

@[simp] theorem abs_slabSign (b : Bool) : |slabSign b| = 1 := by
  cases b <;> simp

theorem slab_def (B : CuBlenderBox) (b : Bool) :
    B.slab b =
      {p | p 0 ∈ Icc B.xLo B.xHi ∧ p 1 ∈ Icc (B.slabYLo b) (B.slabYHi b) ∧
        p 2 ∈ Icc B.zLo B.zHi} := by rfl

theorem uuCone_def (B : CuBlenderBox) :
    B.uuCone = {v | |v 0| ≤ B.αx * |v 1| ∧ |v 2| ≤ B.αz * |v 1|} := by rfl

theorem uCone_def (B : CuBlenderBox) :
    B.uCone = {v | |v 0| ≤ B.β * max |v 1| |v 2|} := by rfl

theorem sCone_def (B : CuBlenderBox) :
    B.sCone = {v | max |v 1| |v 2| ≤ B.β⁻¹ * |v 0|} := by rfl

theorem uWeightNorm_def (B : CuBlenderBox) :
    B.uWeightNorm = fun v ↦ |v 1| + B.cWeight * |v 2| := by rfl

@[simp] theorem uWeightNorm_apply (B : CuBlenderBox) (v : EuclideanSpace ℝ (Fin 3)) :
    B.uWeightNorm v = |v 1| + B.cWeight * |v 2| := by rfl

@[simp] theorem mem_box {B : CuBlenderBox} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ B.box ↔ p 0 ∈ Icc B.xLo B.xHi ∧ p 1 ∈ Icc B.yLo B.yHi ∧ p 2 ∈ Icc B.zLo B.zHi := Iff.rfl

@[simp] theorem mem_slab {B : CuBlenderBox} {b : Bool} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ B.slab b ↔
      p 0 ∈ Icc B.xLo B.xHi ∧ p 1 ∈ Icc (B.slabYLo b) (B.slabYHi b) ∧ p 2 ∈ Icc B.zLo B.zHi :=
  Iff.rfl

@[simp] theorem mem_uuCone {B : CuBlenderBox} {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ B.uuCone ↔ |v 0| ≤ B.αx * |v 1| ∧ |v 2| ≤ B.αz * |v 1| := Iff.rfl

@[simp] theorem mem_uCone {B : CuBlenderBox} {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ B.uCone ↔ |v 0| ≤ B.β * max |v 1| |v 2| := Iff.rfl

@[simp] theorem mem_sCone {B : CuBlenderBox} {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ B.sCone ↔ max |v 1| |v 2| ≤ B.β⁻¹ * |v 0| := Iff.rfl

/-- Lower box `y`-bound strictly precedes the reference midpoint `yMid`. -/
theorem yLo_lt_yMid (B : CuBlenderBox) : B.yLo < B.yMid := B.hy0Lo.trans (B.hy0.trans B.hy0Mid)

/-- The reference midpoint `yMid` strictly precedes the upper box `y`-bound. -/
theorem yMid_lt_yHi (B : CuBlenderBox) : B.yMid < B.yHi := B.hyMid1.trans (B.hy1.trans B.hy1Hi)

/-- Lower box `y`-bound strictly precedes the upper box `y`-bound. -/
theorem yLo_lt_yHi (B : CuBlenderBox) : B.yLo < B.yHi := B.yLo_lt_yMid.trans B.yMid_lt_yHi

/-- Lower box `z`-bound strictly precedes the lower superposition `z`-bound. -/
theorem zLo_lt_zSupLo (B : CuBlenderBox) : B.zLo < B.zSupLo := by
  have h : 0 < B.αz * max (B.yMid - B.yLo) (B.yHi - B.yMid) :=
    mul_pos B.hαz (lt_max_of_lt_left (sub_pos.mpr B.yLo_lt_yMid))
  linarith [B.hzSpanLo]

/-- Upper superposition `z`-bound strictly precedes the upper box `z`-bound. -/
theorem zSupHi_lt_zHi (B : CuBlenderBox) : B.zSupHi < B.zHi := by
  have h : 0 < B.αz * max (B.yMid - B.yLo) (B.yHi - B.yMid) :=
    mul_pos B.hαz (lt_max_of_lt_left (sub_pos.mpr B.yLo_lt_yMid))
  linarith [B.hzSpanHi]

/-- Lower box `z`-bound strictly precedes the upper box `z`-bound. -/
theorem zLo_lt_zHi (B : CuBlenderBox) : B.zLo < B.zHi :=
  B.zLo_lt_zSupLo.trans (B.hzSupMidLo.trans (B.hzSupMidHi.trans B.zSupHi_lt_zHi))

/-- Each horizontal slab has nonempty interior in the `y`-coordinate. -/
theorem slabYLo_lt_slabYHi (B : CuBlenderBox) (b : Bool) : B.slabYLo b < B.slabYHi b := by
  cases b <;> simp [B.hy0, B.hy1]

/-- The `y`-interval of slab `b` is contained in `[B.yLo, B.yHi]`. -/
theorem slabY_subset (B : CuBlenderBox) (b : Bool) :
    Icc (B.slabYLo b) (B.slabYHi b) ⊆ Icc B.yLo B.yHi := by
  cases b
  · exact Icc_subset_Icc B.hy0Lo.le (B.hy0Mid.trans B.yMid_lt_yHi).le
  · exact Icc_subset_Icc (B.yLo_lt_yMid.trans B.hyMid1).le B.hy1Hi.le

/-- Each horizontal slab `B.slab b` is a subset of `B.box`. -/
theorem slab_subset_box (B : CuBlenderBox) (b : Bool) : B.slab b ⊆ B.box := fun _ hp ↦
  ⟨hp.1, B.slabY_subset b hp.2.1, hp.2.2⟩

/-- The two horizontal slabs `B.slab false` and `B.slab true` are disjoint. -/
theorem disjoint_slab_false_true (B : CuBlenderBox) : Disjoint (B.slab false) (B.slab true) := by
  rw [Set.disjoint_left]; intro p h0 h1
  simp only [mem_slab, slabYLo_false, slabYHi_false, slabYLo_true, slabYHi_true, mem_Icc] at h0 h1
  linarith [B.hy0Mid, B.hyMid1, h0.2.1.2, h1.2.1.1]

private lemma isCompact_coordBox (xLo xHi yLo yHi zLo zHi : ℝ) :
    IsCompact ({p : E3 | p 0 ∈ Icc xLo xHi ∧ p 1 ∈ Icc yLo yHi ∧ p 2 ∈ Icc zLo zHi}) := by
  let S : Fin 3 → Set ℝ := ![Icc xLo xHi, Icc yLo yHi, Icc zLo zHi]
  have heq : {p : E3 | p 0 ∈ Icc xLo xHi ∧ p 1 ∈ Icc yLo yHi ∧ p 2 ∈ Icc zLo zHi} =
      (EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹' Set.pi univ S := by
    ext p; simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi]
    exact ⟨fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1, h 2⟩⟩
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc)

private lemma convex_coordBox (xLo xHi yLo yHi zLo zHi : ℝ) :
    Convex ℝ ({p : E3 | p 0 ∈ Icc xLo xHi ∧ p 1 ∈ Icc yLo yHi ∧ p 2 ∈ Icc zLo zHi}) := by
  intro p hp q hq a b ha hb hab
  exact ⟨by simpa [PiLp.add_apply, PiLp.smul_apply] using convex_Icc xLo xHi hp.1 hq.1 ha hb hab,
    by simpa [PiLp.add_apply, PiLp.smul_apply] using convex_Icc yLo yHi hp.2.1 hq.2.1 ha hb hab,
    by simpa [PiLp.add_apply, PiLp.smul_apply] using convex_Icc zLo zHi hp.2.2 hq.2.2 ha hb hab⟩

/-- The reference box `B.box` is compact. -/
theorem isCompact_box (B : CuBlenderBox) : IsCompact B.box :=
  isCompact_coordBox B.xLo B.xHi B.yLo B.yHi B.zLo B.zHi

/-- Each horizontal slab `B.slab b` is compact. -/
theorem isCompact_slab (B : CuBlenderBox) (b : Bool) : IsCompact (B.slab b) :=
  isCompact_coordBox B.xLo B.xHi (B.slabYLo b) (B.slabYHi b) B.zLo B.zHi

/-- The reference box `B.box` is convex. -/
theorem convex_box (B : CuBlenderBox) : Convex ℝ B.box :=
  convex_coordBox B.xLo B.xHi B.yLo B.yHi B.zLo B.zHi

/-- Each horizontal slab `B.slab b` is convex. -/
theorem convex_slab (B : CuBlenderBox) (b : Bool) : Convex ℝ (B.slab b) :=
  convex_coordBox B.xLo B.xHi (B.slabYLo b) (B.slabYHi b) B.zLo B.zHi

/-- The adapted unstable seminorm `B.uWeightNorm` is nonnegative. -/
theorem uWeightNorm_nonneg (B : CuBlenderBox) (v : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ B.uWeightNorm v := add_nonneg (abs_nonneg _) (mul_nonneg B.hcWeight.le (abs_nonneg _))

end CuBlenderBox

/-! ### 2. Strong-unstable curves, unstable surfaces, and invariant sets -/

/-- A `uu`-curve in `B` is a continuous `y`-graph over `[B.yLo, B.yHi]` in `B.box` with secants
in `B.uuCone`. -/
def IsUuCurve (B : CuBlenderBox) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContinuousOn γ (Icc B.yLo B.yHi) ∧ (∀ y ∈ Icc B.yLo B.yHi, (γ y) 1 = y) ∧
  (∀ y ∈ Icc B.yLo B.yHi, γ y ∈ B.box) ∧
  (∀ y₁ ∈ Icc B.yLo B.yHi, ∀ y₂ ∈ Icc B.yLo B.yHi, γ y₁ - γ y₂ ∈ B.uuCone)

theorem isUuCurve_iff {B : CuBlenderBox} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsUuCurve B γ ↔
      ContinuousOn γ (Icc B.yLo B.yHi) ∧ (∀ y ∈ Icc B.yLo B.yHi, (γ y) 1 = y) ∧
      (∀ y ∈ Icc B.yLo B.yHi, γ y ∈ B.box) ∧
      (∀ y₁ ∈ Icc B.yLo B.yHi, ∀ y₂ ∈ Icc B.yLo B.yHi, γ y₁ - γ y₂ ∈ B.uuCone) := Iff.rfl

/-- A `uu`-curve `γ` lies in the superposition region when `(γ B.yMid) 2 ∈ [B.zSupLo, B.zSupHi]`. -/
def InSuperposition (B : CuBlenderBox) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsUuCurve B γ ∧ (γ B.yMid) 2 ∈ Icc B.zSupLo B.zSupHi

theorem inSuperposition_iff {B : CuBlenderBox} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} :
    InSuperposition B γ ↔ IsUuCurve B γ ∧ (γ B.yMid) 2 ∈ Icc B.zSupLo B.zSupHi := Iff.rfl

/-- A `u`-surface in `B` is a continuous `(y, z)`-graph over `[B.yLo, B.yHi] × [B.zLo, B.zHi]`
in `B.box` with secants in `B.uCone`. -/
def IsUSurface (B : CuBlenderBox) (S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContinuousOn S (Icc B.yLo B.yHi ×ˢ Icc B.zLo B.zHi) ∧
  (∀ p ∈ Icc B.yLo B.yHi ×ˢ Icc B.zLo B.zHi, (S p) 1 = p.1 ∧ (S p) 2 = p.2) ∧
  (∀ p ∈ Icc B.yLo B.yHi ×ˢ Icc B.zLo B.zHi, S p ∈ B.box) ∧
  (∀ p₁ ∈ Icc B.yLo B.yHi ×ˢ Icc B.zLo B.zHi,
    ∀ p₂ ∈ Icc B.yLo B.yHi ×ˢ Icc B.zLo B.zHi, S p₁ - S p₂ ∈ B.uCone)

theorem isUSurface_iff {B : CuBlenderBox} {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsUSurface B S ↔
      ContinuousOn S (Icc B.yLo B.yHi ×ˢ Icc B.zLo B.zHi) ∧
      (∀ p ∈ Icc B.yLo B.yHi ×ˢ Icc B.zLo B.zHi, (S p) 1 = p.1 ∧ (S p) 2 = p.2) ∧
      (∀ p ∈ Icc B.yLo B.yHi ×ˢ Icc B.zLo B.zHi, S p ∈ B.box) ∧
      (∀ p₁ ∈ Icc B.yLo B.yHi ×ˢ Icc B.zLo B.zHi,
        ∀ p₂ ∈ Icc B.yLo B.yHi ×ˢ Icc B.zLo B.zHi, S p₁ - S p₂ ∈ B.uCone) := Iff.rfl

/-- The local stable set of `F` in `B`: points whose forward orbit remains in `B.box`. -/
def CuBlenderBox.localStableSet (B : CuBlenderBox)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∀ n : ℕ, F^[n] p ∈ B.box}

theorem CuBlenderBox.localStableSet_def (B : CuBlenderBox)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    B.localStableSet F = {p | ∀ n : ℕ, F^[n] p ∈ B.box} := by rfl

@[simp] theorem CuBlenderBox.mem_localStableSet {B : CuBlenderBox}
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ B.localStableSet F ↔ ∀ n : ℕ, F^[n] p ∈ B.box := Iff.rfl

/-- The maximal invariant set of `F` in `B`: points admitting a bi-infinite orbit in `B.box`. -/
def maximalInvariantSet (B : CuBlenderBox)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ orb : ℤ → EuclideanSpace ℝ (Fin 3),
    orb 0 = p ∧ (∀ n : ℤ, orb n ∈ B.box) ∧ (∀ n : ℤ, F (orb n) = orb (n + 1))}

theorem maximalInvariantSet_def (B : CuBlenderBox)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    maximalInvariantSet B F =
      {p | ∃ orb : ℤ → EuclideanSpace ℝ (Fin 3),
        orb 0 = p ∧ (∀ n : ℤ, orb n ∈ B.box) ∧ (∀ n : ℤ, F (orb n) = orb (n + 1))} := by rfl

@[simp] theorem mem_maximalInvariantSet {B : CuBlenderBox}
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ maximalInvariantSet B F ↔
      ∃ orb : ℤ → EuclideanSpace ℝ (Fin 3),
        orb 0 = p ∧ (∀ n : ℤ, orb n ∈ B.box) ∧ (∀ n : ℤ, F (orb n) = orb (n + 1)) := Iff.rfl

/-! ### 3. Coordinate matrix entries and strict `C¹`-open cu-blender criterion -/

/-- The `(i, j)` matrix entry `(L e_j)_i` of a continuous linear endomorphism `L` of `ℝ³`. -/
noncomputable def clmEntry (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) : ℝ := (L (EuclideanSpace.single j 1)) i

theorem clmEntry_def (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    clmEntry L = fun i j ↦ (L (EuclideanSpace.single j 1)) i := by rfl

@[simp] theorem clmEntry_eq (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) : clmEntry L i j = (L (EuclideanSpace.single j 1)) i := by rfl

/-- Coordinate expansion of a continuous linear map on `ℝ³` in terms of `clmEntry`. -/
theorem clmEntry_apply (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (L v) i = clmEntry L i 0 * v 0 + clmEntry L i 1 * v 1 + clmEntry L i 2 * v 2 := by
  have hv : v = v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      v 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext k; fin_cases k <;> simp [EuclideanSpace.single]
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, clmEntry_eq]; ring

/-- Each matrix entry of `L - L'` is bounded in absolute value by the operator norm `‖L - L'‖`. -/
theorem abs_clmEntry_sub_le (L L' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) : |clmEntry L i j - clmEntry L' i j| ≤ ‖L - L'‖ := by
  have h1 : |clmEntry L i j - clmEntry L' i j| =
      ‖((L - L') (EuclideanSpace.single j (1 : ℝ))) i‖ := by
    rw [Real.norm_eq_abs]; simp [clmEntry_eq]
  rw [h1]
  calc ‖((L - L') (EuclideanSpace.single j (1 : ℝ))) i‖
      ≤ ‖(L - L') (EuclideanSpace.single j (1 : ℝ))‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖L - L'‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖L - L'‖ := by simp [EuclideanSpace.single, PiLp.norm_single]

/-- Pure algebraic compatibility between the cone parameters of `B` and derivative constants. -/
def CuBlenderBox.HasConeCompatibility (B : CuBlenderBox) (εL mY MY mZ MZ tU : ℝ) : Prop :=
  0 < εL ∧ 0 < mY ∧ mY < MY ∧ 1 < mZ ∧ mZ < MZ ∧ 0 < tU ∧ tU < 1 ∧
  1 < mY - εL * (B.αx + B.αz) ∧
  1 + εL * (1 + B.αx + B.αz) < B.αx * (mY - εL * (B.αx + B.αz)) ∧
  1 + εL * (1 + B.αx + B.αz) + MZ * B.αz < B.αz * (mY - εL * (B.αx + B.αz)) ∧
  1 + εL + εL * (B.β + 1) / tU < B.β * (mY - εL * (B.β + 1) / tU) ∧
  (1 + εL) * tU + εL * (B.β + 1) < B.β * (mZ - (1 + εL) * tU - εL * B.β) ∧
  1 < mY - εL * B.β - B.cWeight * (1 + εL * (1 + B.β)) ∧
  1 < mZ - εL * B.β - εL * (1 + B.β) / B.cWeight ∧
  B.β⁻¹ * (1 + εL) < mY ∧
  (1 + εL) * (εL * (1 + B.β⁻¹) ^ 2 / (mY - B.β⁻¹ * (1 + εL))) + εL * (1 + B.β⁻¹) < 1 ∧
  εL * (1 + B.β) < mY - εL * B.β ∧
  (1 + εL) * (εL * (1 + B.β) / (mY - εL * B.β)) + εL * B.β < mZ

theorem CuBlenderBox.hasConeCompatibility_iff (B : CuBlenderBox) (εL mY MY mZ MZ tU : ℝ) :
    B.HasConeCompatibility εL mY MY mZ MZ tU ↔
      0 < εL ∧ 0 < mY ∧ mY < MY ∧ 1 < mZ ∧ mZ < MZ ∧ 0 < tU ∧ tU < 1 ∧
      1 < mY - εL * (B.αx + B.αz) ∧
      1 + εL * (1 + B.αx + B.αz) < B.αx * (mY - εL * (B.αx + B.αz)) ∧
      1 + εL * (1 + B.αx + B.αz) + MZ * B.αz < B.αz * (mY - εL * (B.αx + B.αz)) ∧
      1 + εL + εL * (B.β + 1) / tU < B.β * (mY - εL * (B.β + 1) / tU) ∧
      (1 + εL) * tU + εL * (B.β + 1) < B.β * (mZ - (1 + εL) * tU - εL * B.β) ∧
      1 < mY - εL * B.β - B.cWeight * (1 + εL * (1 + B.β)) ∧
      1 < mZ - εL * B.β - εL * (1 + B.β) / B.cWeight ∧
      B.β⁻¹ * (1 + εL) < mY ∧
      (1 + εL) * (εL * (1 + B.β⁻¹) ^ 2 / (mY - B.β⁻¹ * (1 + εL))) + εL * (1 + B.β⁻¹) < 1 ∧
      εL * (1 + B.β) < mY - εL * B.β ∧
      (1 + εL) * (εL * (1 + B.β) / (mY - εL * B.β)) + εL * B.β < mZ := Iff.rfl

/-- Strict entrywise derivative bounds for a `3 × 3` matrix `M` on slab `b`. -/
def HasBlenderMatrixBounds (b : Bool) (εL mY MY mZ MZ : ℝ) (M : Fin 3 → Fin 3 → ℝ) : Prop :=
  |M 0 0| < εL ∧ |M 0 1 - 1| < εL ∧ |M 0 2| < εL ∧
  |M 1 0| < εL ∧ mY < CuBlenderBox.slabSign b * M 1 1 ∧
  CuBlenderBox.slabSign b * M 1 1 < MY ∧ |M 1 2| < εL ∧
  |M 2 0| < εL ∧ |M 2 1 - 1| < εL ∧ mZ < M 2 2 ∧ M 2 2 < MZ

theorem hasBlenderMatrixBounds_iff (b : Bool) (εL mY MY mZ MZ : ℝ) (M : Fin 3 → Fin 3 → ℝ) :
    HasBlenderMatrixBounds b εL mY MY mZ MZ M ↔
      |M 0 0| < εL ∧ |M 0 1 - 1| < εL ∧ |M 0 2| < εL ∧
      |M 1 0| < εL ∧ mY < CuBlenderBox.slabSign b * M 1 1 ∧
      CuBlenderBox.slabSign b * M 1 1 < MY ∧ |M 1 2| < εL ∧
      |M 2 0| < εL ∧ |M 2 1 - 1| < εL ∧ mZ < M 2 2 ∧ M 2 2 < MZ := Iff.rfl

/-- Strictly `C¹`-open criterion for `F : ℝ³ → ℝ³` to define a cu-blender-horseshoe on `B`. -/
def IsStrictCuBlenderMap (B : CuBlenderBox)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ (U : Set (EuclideanSpace ℝ (Fin 3)))
    (δGap εL mY MY mZ MZ ηBdy ηSup y0MidLo y0MidHi y1MidLo y1MidHi tU : ℝ),
    IsOpen U ∧ B.box ⊆ U ∧ ContDiffOn ℝ 1 F U ∧
    0 < δGap ∧ 0 < ηBdy ∧ 0 < ηSup ∧
    B.y0Lo < y0MidLo ∧ y0MidLo < y0MidHi ∧ y0MidHi < B.y0Hi ∧
    B.y1Lo < y1MidLo ∧ y1MidLo < y1MidHi ∧ y1MidHi < B.y1Hi ∧
    B.HasConeCompatibility εL mY MY mZ MZ tU ∧
    (∀ p ∈ B.box, p 1 ≤ B.y0Lo → B.yHi + δGap < (F p) 1) ∧
    (∀ p ∈ B.box, B.y0Hi ≤ p 1 → p 1 ≤ B.y1Lo → (F p) 1 < B.yLo - δGap) ∧
    (∀ p ∈ B.box, B.y1Hi ≤ p 1 → B.yHi + δGap < (F p) 1) ∧
    (∀ b : Bool, ∀ p ∈ B.slab b,
      HasBlenderMatrixBounds b εL mY MY mZ MZ (fun i j ↦ clmEntry (fderiv ℝ F p) i j)) ∧
    (∀ b : Bool, ∀ p ∈ B.slab b,
      B.xLo + ηBdy < (F p) 0 ∧ (F p) 0 < B.xHi - ηBdy ∧
      (p 2 = B.zLo → (F p) 2 < B.zLo - ηBdy) ∧ (p 2 = B.zHi → B.zHi + ηBdy < (F p) 2)) ∧
    (∀ p ∈ B.slab false, p 1 = y0MidLo → B.yMid + ηBdy < (F p) 1) ∧
    (∀ p ∈ B.slab false, p 1 = y0MidHi → (F p) 1 < B.yMid - ηBdy) ∧
    (∀ p ∈ B.slab true, p 1 = y1MidLo → (F p) 1 < B.yMid - ηBdy) ∧
    (∀ p ∈ B.slab true, p 1 = y1MidHi → B.yMid + ηBdy < (F p) 1) ∧
    (∀ p ∈ B.slab true, p 1 ∈ Icc y1MidLo y1MidHi →
      p 2 ∈ Icc (B.zSupLo - B.αz * (y1MidHi - B.yMid)) (B.zMid + B.αz * (y1MidHi - B.yMid)) →
      B.zSupLo + ηSup < (F p) 2 ∧ (F p) 2 < B.zSupHi - ηSup) ∧
    (∀ p ∈ B.slab false, p 1 ∈ Icc y0MidLo y0MidHi →
      p 2 ∈ Icc (B.zMid - B.αz * (B.yMid - y0MidLo)) (B.zSupHi + B.αz * (B.yMid - y0MidLo)) →
      B.zSupLo + ηSup < (F p) 2 ∧ (F p) 2 < B.zSupHi - ηSup)

theorem isStrictCuBlenderMap_iff (B : CuBlenderBox)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsStrictCuBlenderMap B F ↔
      ∃ (U : Set (EuclideanSpace ℝ (Fin 3)))
        (δGap εL mY MY mZ MZ ηBdy ηSup y0MidLo y0MidHi y1MidLo y1MidHi tU : ℝ),
        IsOpen U ∧ B.box ⊆ U ∧ ContDiffOn ℝ 1 F U ∧
        0 < δGap ∧ 0 < ηBdy ∧ 0 < ηSup ∧
        B.y0Lo < y0MidLo ∧ y0MidLo < y0MidHi ∧ y0MidHi < B.y0Hi ∧
        B.y1Lo < y1MidLo ∧ y1MidLo < y1MidHi ∧ y1MidHi < B.y1Hi ∧
        B.HasConeCompatibility εL mY MY mZ MZ tU ∧
        (∀ p ∈ B.box, p 1 ≤ B.y0Lo → B.yHi + δGap < (F p) 1) ∧
        (∀ p ∈ B.box, B.y0Hi ≤ p 1 → p 1 ≤ B.y1Lo → (F p) 1 < B.yLo - δGap) ∧
        (∀ p ∈ B.box, B.y1Hi ≤ p 1 → B.yHi + δGap < (F p) 1) ∧
        (∀ b : Bool, ∀ p ∈ B.slab b,
          HasBlenderMatrixBounds b εL mY MY mZ MZ (fun i j ↦ clmEntry (fderiv ℝ F p) i j)) ∧
        (∀ b : Bool, ∀ p ∈ B.slab b,
          B.xLo + ηBdy < (F p) 0 ∧ (F p) 0 < B.xHi - ηBdy ∧
          (p 2 = B.zLo → (F p) 2 < B.zLo - ηBdy) ∧ (p 2 = B.zHi → B.zHi + ηBdy < (F p) 2)) ∧
        (∀ p ∈ B.slab false, p 1 = y0MidLo → B.yMid + ηBdy < (F p) 1) ∧
        (∀ p ∈ B.slab false, p 1 = y0MidHi → (F p) 1 < B.yMid - ηBdy) ∧
        (∀ p ∈ B.slab true, p 1 = y1MidLo → (F p) 1 < B.yMid - ηBdy) ∧
        (∀ p ∈ B.slab true, p 1 = y1MidHi → B.yMid + ηBdy < (F p) 1) ∧
        (∀ p ∈ B.slab true, p 1 ∈ Icc y1MidLo y1MidHi →
          p 2 ∈ Icc (B.zSupLo - B.αz * (y1MidHi - B.yMid))
            (B.zMid + B.αz * (y1MidHi - B.yMid)) →
          B.zSupLo + ηSup < (F p) 2 ∧ (F p) 2 < B.zSupHi - ηSup) ∧
        (∀ p ∈ B.slab false, p 1 ∈ Icc y0MidLo y0MidHi →
          p 2 ∈ Icc (B.zMid - B.αz * (B.yMid - y0MidLo))
            (B.zSupHi + B.αz * (B.yMid - y0MidLo)) →
          B.zSupLo + ηSup < (F p) 2 ∧ (F p) 2 < B.zSupHi - ηSup) := Iff.rfl

/-- Sharpness witness: the identity map on `ℝ³` is never a strict cu-blender map on any box. -/
theorem not_isStrictCuBlenderMap_id (B : CuBlenderBox) : ¬ IsStrictCuBlenderMap B id := by
  intro hF
  rcases hF with ⟨_, δGap, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hδ, _, _, _, _, _, _, _,
    _, _, _, hGapMid, _⟩
  let p0 : E3 := WithLp.toLp 2 ![B.xLo, B.yMid, B.zMid]
  have hp0 : p0 ∈ B.box :=
    ⟨⟨le_rfl, B.hx.le⟩, ⟨B.yLo_lt_yMid.le, B.yMid_lt_yHi.le⟩,
      ⟨(B.zLo_lt_zSupLo.trans B.hzSupMidLo).le, (B.hzSupMidHi.trans B.zSupHi_lt_zHi).le⟩⟩
  have hlt := hGapMid p0 hp0 B.hy0Mid.le B.hyMid1.le
  simp only [id_eq, p0, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero] at hlt
  linarith [B.yLo_lt_yMid, hδ]

/-! ### 4. Internal core and `C¹`-openness -/

private structure Core (B : CuBlenderBox) (F : E3 → E3) where
  U : Set E3
  δGap : ℝ
  εL : ℝ
  mY : ℝ
  MY : ℝ
  mZ : ℝ
  MZ : ℝ
  ηBdy : ℝ
  ηSup : ℝ
  y0MidLo : ℝ
  y0MidHi : ℝ
  y1MidLo : ℝ
  y1MidHi : ℝ
  tU : ℝ
  hU_open : IsOpen U
  hU_sub : B.box ⊆ U
  hF_diff : ContDiffOn ℝ 1 F U
  hPos : 0 < δGap ∧ 0 < ηBdy ∧ 0 < ηSup
  hMidOrd : B.y0Lo < y0MidLo ∧ y0MidLo < y0MidHi ∧ y0MidHi < B.y0Hi ∧
    B.y1Lo < y1MidLo ∧ y1MidLo < y1MidHi ∧ y1MidHi < B.y1Hi
  hCompat : B.HasConeCompatibility εL mY MY mZ MZ tU
  hGap : (∀ p ∈ B.box, p 1 ≤ B.y0Lo → B.yHi + δGap < (F p) 1) ∧
    (∀ p ∈ B.box, B.y0Hi ≤ p 1 → p 1 ≤ B.y1Lo → (F p) 1 < B.yLo - δGap) ∧
    (∀ p ∈ B.box, B.y1Hi ≤ p 1 → B.yHi + δGap < (F p) 1)
  hDeriv : ∀ b : Bool, ∀ p ∈ B.slab b,
    HasBlenderMatrixBounds b εL mY MY mZ MZ (fun i j ↦ clmEntry (fderiv ℝ F p) i j)
  hBdy : ∀ b : Bool, ∀ p ∈ B.slab b,
    B.xLo + ηBdy < (F p) 0 ∧ (F p) 0 < B.xHi - ηBdy ∧
    (p 2 = B.zLo → (F p) 2 < B.zLo - ηBdy) ∧ (p 2 = B.zHi → B.zHi + ηBdy < (F p) 2)
  hMid : (∀ p ∈ B.slab false, p 1 = y0MidLo → B.yMid + ηBdy < (F p) 1) ∧
    (∀ p ∈ B.slab false, p 1 = y0MidHi → (F p) 1 < B.yMid - ηBdy) ∧
    (∀ p ∈ B.slab true, p 1 = y1MidLo → (F p) 1 < B.yMid - ηBdy) ∧
    (∀ p ∈ B.slab true, p 1 = y1MidHi → B.yMid + ηBdy < (F p) 1)
  hSup : (∀ p ∈ B.slab true, p 1 ∈ Icc y1MidLo y1MidHi →
      p 2 ∈ Icc (B.zSupLo - B.αz * (y1MidHi - B.yMid)) (B.zMid + B.αz * (y1MidHi - B.yMid)) →
      B.zSupLo + ηSup < (F p) 2 ∧ (F p) 2 < B.zSupHi - ηSup) ∧
    (∀ p ∈ B.slab false, p 1 ∈ Icc y0MidLo y0MidHi →
      p 2 ∈ Icc (B.zMid - B.αz * (B.yMid - y0MidLo)) (B.zSupHi + B.αz * (B.yMid - y0MidLo)) →
      B.zSupLo + ηSup < (F p) 2 ∧ (F p) 2 < B.zSupHi - ηSup)

private lemma Core.of_isStrict {B : CuBlenderBox} {F : E3 → E3} (hF : IsStrictCuBlenderMap B F) :
    Nonempty (Core B F) := by
  rcases hF with ⟨U, δGap, εL, mY, MY, mZ, MZ, ηBdy, ηSup, y0MidLo, y0MidHi, y1MidLo, y1MidHi, tU,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24⟩
  exact ⟨⟨U, δGap, εL, mY, MY, mZ, MZ, ηBdy, ηSup, y0MidLo, y0MidHi, y1MidLo, y1MidHi, tU,
    h1, h2, h3, ⟨h4, h5, h6⟩, ⟨h7, h8, h9, h10, h11, h12⟩, h13, ⟨h14, h15, h16⟩, h17, h18,
    ⟨h19, h20, h21, h22⟩, ⟨h23, h24⟩⟩⟩

private lemma Core.to_isStrict {B : CuBlenderBox} {F : E3 → E3} (c : Core B F) :
    IsStrictCuBlenderMap B F :=
  ⟨c.U, c.δGap, c.εL, c.mY, c.MY, c.mZ, c.MZ, c.ηBdy, c.ηSup, c.y0MidLo, c.y0MidHi, c.y1MidLo,
    c.y1MidHi, c.tU, c.hU_open, c.hU_sub, c.hF_diff, c.hPos.1, c.hPos.2.1, c.hPos.2.2,
    c.hMidOrd.1, c.hMidOrd.2.1, c.hMidOrd.2.2.1, c.hMidOrd.2.2.2.1, c.hMidOrd.2.2.2.2.1,
    c.hMidOrd.2.2.2.2.2, c.hCompat, c.hGap.1, c.hGap.2.1, c.hGap.2.2, c.hDeriv, c.hBdy,
    c.hMid.1, c.hMid.2.1, c.hMid.2.2.1, c.hMid.2.2.2, c.hSup.1, c.hSup.2⟩

private lemma Core.continuousOn_F {B : CuBlenderBox} {F : E3 → E3} (c : Core B F) :
    ContinuousOn F B.box := c.hF_diff.continuousOn.mono c.hU_sub

private lemma Core.continuousOn_entry {B : CuBlenderBox} {F : E3 → E3} (c : Core B F)
    (i j : Fin 3) : ContinuousOn (fun p ↦ clmEntry (fderiv ℝ F p) i j) B.box :=
  ((EuclideanSpace.proj i).continuous.comp
    (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j 1)).continuous).comp_continuousOn
    ((c.hF_diff.continuousOn_fderiv_of_isOpen c.hU_open le_rfl).mono c.hU_sub)

private lemma exists_margin_lt {K : Set E3} (hK : IsCompact K) {φ : E3 → ℝ} (hφ : ContinuousOn φ K)
    {r : ℝ} (hlt : ∀ p ∈ K, φ p < r) : ∃ δ > 0, ∀ p ∈ K, φ p + δ < r := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, by simp⟩
  · obtain ⟨p0, hp0, hmax⟩ := hK.exists_isMaxOn hne hφ
    exact ⟨(r - φ p0) / 2, half_pos (sub_pos.mpr (hlt p0 hp0)),
      fun p hp ↦ by linarith [isMaxOn_iff.mp hmax p hp, hlt p0 hp0]⟩

private lemma exists_c0_lt {B : CuBlenderBox} {F : E3 → E3} (c : Core B F) {K : Set E3}
    (hK : IsCompact K) (hKB : K ⊆ B.box) (i : Fin 3) {r : ℝ} (hlt : ∀ p ∈ K, (F p) i < r) :
    ∃ δ > 0, ∀ G : E3 → E3, (∀ p ∈ B.box, ‖G p - F p‖ < δ) → ∀ p ∈ K, (G p) i < r := by
  obtain ⟨δ, hδ, h⟩ := exists_margin_lt hK (φ := fun p ↦ (F p) i)
    (((EuclideanSpace.proj i).continuous.comp_continuousOn c.continuousOn_F).mono hKB) hlt
  refine ⟨δ, hδ, fun G hG p hp ↦ ?_⟩
  have h1 : |(G p) i - (F p) i| < δ := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using
      (PiLp.norm_apply_le (G p - F p) i).trans_lt (hG p (hKB hp))
  linarith [(abs_lt.mp h1).2, h p hp]

private lemma exists_c0_gt {B : CuBlenderBox} {F : E3 → E3} (c : Core B F) {K : Set E3}
    (hK : IsCompact K) (hKB : K ⊆ B.box) (i : Fin 3) {r : ℝ} (hgt : ∀ p ∈ K, r < (F p) i) :
    ∃ δ > 0, ∀ G : E3 → E3, (∀ p ∈ B.box, ‖G p - F p‖ < δ) → ∀ p ∈ K, r < (G p) i := by
  obtain ⟨δ, hδ, h⟩ := exists_margin_lt hK (φ := fun p ↦ -(F p) i)
    (((EuclideanSpace.proj i).continuous.comp_continuousOn c.continuousOn_F).mono hKB).neg
    (r := -r) (fun p hp ↦ neg_lt_neg (hgt p hp))
  refine ⟨δ, hδ, fun G hG p hp ↦ ?_⟩
  have h1 : |(G p) i - (F p) i| < δ := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using
      (PiLp.norm_apply_le (G p - F p) i).trans_lt (hG p (hKB hp))
  linarith [(abs_lt.mp h1).1, h p hp]

private lemma exists_margin_slab_deriv {B : CuBlenderBox} {F : E3 → E3} (c : Core B F) (b : Bool) :
    ∃ δ > 0, ∀ G : E3 → E3, (∀ p ∈ B.box, ‖fderiv ℝ G p - fderiv ℝ F p‖ < δ) →
      ∀ p ∈ B.slab b, HasBlenderMatrixBounds b c.εL c.mY c.MY c.mZ c.MZ
        (fun i j ↦ clmEntry (fderiv ℝ G p) i j) := by
  have hK := B.isCompact_slab b
  have hce (i j : Fin 3) := (c.continuousOn_entry i j).mono (B.slab_subset_box b)
  obtain ⟨d00, _, h00⟩ := exists_margin_lt hK (hce 0 0).abs (fun p hp ↦ (c.hDeriv b p hp).1)
  obtain ⟨d01, _, h01⟩ := exists_margin_lt hK
    (φ := fun p ↦ |clmEntry (fderiv ℝ F p) 0 1 - 1|)
    (fun p hp ↦ ((hce 0 1 p hp).sub continuousWithinAt_const).abs)
    (fun p hp ↦ (c.hDeriv b p hp).2.1)
  obtain ⟨d02, _, h02⟩ := exists_margin_lt hK (hce 0 2).abs (fun p hp ↦ (c.hDeriv b p hp).2.2.1)
  obtain ⟨d10, _, h10⟩ := exists_margin_lt hK (hce 1 0).abs (fun p hp ↦ (c.hDeriv b p hp).2.2.2.1)
  obtain ⟨d11a, _, h11a⟩ := exists_margin_lt hK
    (φ := fun p ↦ -(CuBlenderBox.slabSign b * clmEntry (fderiv ℝ F p) 1 1))
    (fun p hp ↦ (continuousWithinAt_const.mul (hce 1 1 p hp)).neg) (r := -c.mY)
    (fun p hp ↦ neg_lt_neg (c.hDeriv b p hp).2.2.2.2.1)
  obtain ⟨d11b, _, h11b⟩ := exists_margin_lt hK
    (φ := fun p ↦ CuBlenderBox.slabSign b * clmEntry (fderiv ℝ F p) 1 1)
    (fun p hp ↦ continuousWithinAt_const.mul (hce 1 1 p hp))
    (fun p hp ↦ (c.hDeriv b p hp).2.2.2.2.2.1)
  obtain ⟨d12, _, h12⟩ := exists_margin_lt hK (hce 1 2).abs
    (fun p hp ↦ (c.hDeriv b p hp).2.2.2.2.2.2.1)
  obtain ⟨d20, _, h20⟩ := exists_margin_lt hK (hce 2 0).abs
    (fun p hp ↦ (c.hDeriv b p hp).2.2.2.2.2.2.2.1)
  obtain ⟨d21, _, h21⟩ := exists_margin_lt hK
    (φ := fun p ↦ |clmEntry (fderiv ℝ F p) 2 1 - 1|)
    (fun p hp ↦ ((hce 2 1 p hp).sub continuousWithinAt_const).abs)
    (fun p hp ↦ (c.hDeriv b p hp).2.2.2.2.2.2.2.2.1)
  obtain ⟨d22a, _, h22a⟩ := exists_margin_lt hK
    (φ := fun p ↦ -clmEntry (fderiv ℝ F p) 2 2) (hce 2 2).neg (r := -c.mZ)
    (fun p hp ↦ neg_lt_neg (c.hDeriv b p hp).2.2.2.2.2.2.2.2.2.1)
  obtain ⟨d22b, _, h22b⟩ := exists_margin_lt hK (hce 2 2)
    (fun p hp ↦ (c.hDeriv b p hp).2.2.2.2.2.2.2.2.2.2)
  let δ := min (min (min d00 d01) (min d02 d10))
    (min (min (min d11a d11b) (min d12 d20)) (min d21 (min d22a d22b)))
  refine ⟨δ, by positivity, fun G hG p hp ↦ ?_⟩
  have he (i j : Fin 3) := (abs_clmEntry_sub_le (fderiv ℝ G p) (fderiv ℝ F p) i j).trans_lt
    (hG p (B.slab_subset_box b hp))
  have hsgn : |CuBlenderBox.slabSign b| = 1 := CuBlenderBox.abs_slabSign b
  have h11d : |CuBlenderBox.slabSign b * clmEntry (fderiv ℝ G p) 1 1 -
      CuBlenderBox.slabSign b * clmEntry (fderiv ℝ F p) 1 1| < δ := by
    rw [← mul_sub, abs_mul, hsgn, one_mul]; exact he 1 1
  have habs {a x m r : ℝ} (h1 : |x - a| < δ) (h2 : |a| + m < r) (h3 : δ ≤ m) : |x| < r := by
    linarith [abs_sub_abs_le_abs_sub x a]
  have habs1 {a x m r : ℝ} (h1 : |x - a| < δ) (h2 : |a - 1| + m < r) (h3 : δ ≤ m) :
      |x - 1| < r := by
    have := abs_sub_abs_le_abs_sub (x - 1) (a - 1)
    rw [show (x - 1) - (a - 1) = x - a by ring] at this; linarith
  refine ⟨habs (he 0 0) (h00 p hp) (by simp [δ]), habs1 (he 0 1) (h01 p hp) (by simp [δ]),
    habs (he 0 2) (h02 p hp) (by simp [δ]), habs (he 1 0) (h10 p hp) (by simp [δ]),
    by linarith [(abs_lt.mp h11d).1, h11a p hp, (by simp [δ] : δ ≤ d11a)],
    by linarith [(abs_lt.mp h11d).2, h11b p hp, (by simp [δ] : δ ≤ d11b)],
    habs (he 1 2) (h12 p hp) (by simp [δ]), habs (he 2 0) (h20 p hp) (by simp [δ]),
    habs1 (he 2 1) (h21 p hp) (by simp [δ]),
    by linarith [(abs_lt.mp (he 2 2)).1, h22a p hp, (by simp [δ] : δ ≤ d22a)],
    by linarith [(abs_lt.mp (he 2 2)).2, h22b p hp, (by simp [δ] : δ ≤ d22b)]⟩

/-- `C¹`-openness of `IsStrictCuBlenderMap` on `B.box`. -/
theorem IsStrictCuBlenderMap.exists_c1_ball {B : CuBlenderBox}
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : IsStrictCuBlenderMap B F) :
    ∃ δ > 0, ∀ G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      (∃ V : Set (EuclideanSpace ℝ (Fin 3)), IsOpen V ∧ B.box ⊆ V ∧ ContDiffOn ℝ 1 G V) →
      (∀ p ∈ B.box, ‖G p - F p‖ < δ) →
      (∀ p ∈ B.box, ‖fderiv ℝ G p - fderiv ℝ F p‖ < δ) →
      IsStrictCuBlenderMap B G := by
  obtain ⟨c⟩ := Core.of_isStrict hF
  have hci (i : Fin 3) : Continuous (fun p : E3 ↦ p i) := (EuclideanSpace.proj i).continuous
  have hKb {S : Set E3} (h : IsClosed S) : IsCompact (B.box ∩ S) := B.isCompact_box.inter_right h
  have hKs (b : Bool) {S : Set E3} (h : IsClosed S) : IsCompact (B.slab b ∩ S) :=
    (B.isCompact_slab b).inter_right h
  have hSub (b : Bool) (S : Set E3) : B.slab b ∩ S ⊆ B.box :=
    inter_subset_left.trans (B.slab_subset_box b)
  obtain ⟨dg0, _, hg0⟩ := exists_c0_gt c (hKb (isClosed_le (hci 1) continuous_const))
    inter_subset_left 1 (fun p hp ↦ c.hGap.1 p hp.1 hp.2)
  obtain ⟨dgM, _, hgM⟩ := exists_c0_lt c
    (hKb ((isClosed_le continuous_const (hci 1)).inter (isClosed_le (hci 1) continuous_const)))
    inter_subset_left 1 (fun p hp ↦ c.hGap.2.1 p hp.1 hp.2.1 hp.2.2)
  obtain ⟨dg1, _, hg1⟩ := exists_c0_gt c (hKb (isClosed_le continuous_const (hci 1)))
    inter_subset_left 1 (fun p hp ↦ c.hGap.2.2 p hp.1 hp.2)
  obtain ⟨dd0, _, hd0⟩ := exists_margin_slab_deriv c false
  obtain ⟨dd1, _, hd1⟩ := exists_margin_slab_deriv c true
  have hBdyM (b : Bool) : ∃ δ > 0, ∀ G : E3 → E3, (∀ p ∈ B.box, ‖G p - F p‖ < δ) →
      ∀ p ∈ B.slab b, B.xLo + c.ηBdy < (G p) 0 ∧ (G p) 0 < B.xHi - c.ηBdy ∧
        (p 2 = B.zLo → (G p) 2 < B.zLo - c.ηBdy) ∧ (p 2 = B.zHi → B.zHi + c.ηBdy < (G p) 2) := by
    obtain ⟨d1, _, h1⟩ := exists_c0_gt c (B.isCompact_slab b) (B.slab_subset_box b) 0
      (fun p hp ↦ (c.hBdy b p hp).1)
    obtain ⟨d2, _, h2⟩ := exists_c0_lt c (B.isCompact_slab b) (B.slab_subset_box b) 0
      (fun p hp ↦ (c.hBdy b p hp).2.1)
    obtain ⟨d3, _, h3⟩ := exists_c0_lt c (hKs b (isClosed_eq (hci 2) continuous_const))
      (hSub b _) 2 (fun p hp ↦ (c.hBdy b p hp.1).2.2.1 hp.2)
    obtain ⟨d4, _, h4⟩ := exists_c0_gt c (hKs b (isClosed_eq (hci 2) continuous_const))
      (hSub b _) 2 (fun p hp ↦ (c.hBdy b p hp.1).2.2.2 hp.2)
    refine ⟨min (min d1 d2) (min d3 d4), by positivity, fun G hG p hp ↦
      ⟨h1 G (fun q hq ↦ (hG q hq).trans_le (by simp)) p hp,
       h2 G (fun q hq ↦ (hG q hq).trans_le (by simp)) p hp,
       fun hz ↦ h3 G (fun q hq ↦ (hG q hq).trans_le (by simp)) p ⟨hp, hz⟩,
       fun hz ↦ h4 G (fun q hq ↦ (hG q hq).trans_le (by simp)) p ⟨hp, hz⟩⟩⟩
  obtain ⟨db0, _, hb0⟩ := hBdyM false; obtain ⟨db1, _, hb1⟩ := hBdyM true
  obtain ⟨dm0l, _, hm0l⟩ := exists_c0_gt c (hKs false (isClosed_eq (hci 1) continuous_const))
    (hSub false _) 1 (fun p hp ↦ c.hMid.1 p hp.1 hp.2)
  obtain ⟨dm0h, _, hm0h⟩ := exists_c0_lt c (hKs false (isClosed_eq (hci 1) continuous_const))
    (hSub false _) 1 (fun p hp ↦ c.hMid.2.1 p hp.1 hp.2)
  obtain ⟨dm1l, _, hm1l⟩ := exists_c0_lt c (hKs true (isClosed_eq (hci 1) continuous_const))
    (hSub true _) 1 (fun p hp ↦ c.hMid.2.2.1 p hp.1 hp.2)
  obtain ⟨dm1h, _, hm1h⟩ := exists_c0_gt c (hKs true (isClosed_eq (hci 1) continuous_const))
    (hSub true _) 1 (fun p hp ↦ c.hMid.2.2.2 p hp.1 hp.2)
  have hK1 := hKs true ((isClosed_Icc.preimage (hci 1)).inter (isClosed_Icc.preimage (hci 2)))
    (S := {p | p 1 ∈ Icc c.y1MidLo c.y1MidHi ∧ p 2 ∈
      Icc (B.zSupLo - B.αz * (c.y1MidHi - B.yMid)) (B.zMid + B.αz * (c.y1MidHi - B.yMid))})
  have hK0 := hKs false ((isClosed_Icc.preimage (hci 1)).inter (isClosed_Icc.preimage (hci 2)))
    (S := {p | p 1 ∈ Icc c.y0MidLo c.y0MidHi ∧ p 2 ∈
      Icc (B.zMid - B.αz * (B.yMid - c.y0MidLo)) (B.zSupHi + B.αz * (B.yMid - c.y0MidLo))})
  obtain ⟨ds1l, _, hs1l⟩ := exists_c0_gt c hK1 (hSub true _) 2
    (fun p hp ↦ (c.hSup.1 p hp.1 hp.2.1 hp.2.2).1)
  obtain ⟨ds1h, _, hs1h⟩ := exists_c0_lt c hK1 (hSub true _) 2
    (fun p hp ↦ (c.hSup.1 p hp.1 hp.2.1 hp.2.2).2)
  obtain ⟨ds0l, _, hs0l⟩ := exists_c0_gt c hK0 (hSub false _) 2
    (fun p hp ↦ (c.hSup.2 p hp.1 hp.2.1 hp.2.2).1)
  obtain ⟨ds0h, _, hs0h⟩ := exists_c0_lt c hK0 (hSub false _) 2
    (fun p hp ↦ (c.hSup.2 p hp.1 hp.2.1 hp.2.2).2)
  let δ := min (min (min dg0 dgM) (min dg1 (min dd0 dd1)))
    (min (min (min db0 db1) (min dm0l dm0h))
      (min (min dm1l dm1h) (min (min ds1l ds1h) (min ds0l ds0h))))
  refine ⟨δ, by positivity, fun G ⟨V, hVo, hVs, hGd⟩ hG0 hG1 ↦ ?_⟩
  have h0 {m : ℝ} (hm : δ ≤ m) : ∀ p ∈ B.box, ‖G p - F p‖ < m := fun p hp ↦ (hG0 p hp).trans_le hm
  have h1 {m : ℝ} (hm : δ ≤ m) : ∀ p ∈ B.box, ‖fderiv ℝ G p - fderiv ℝ F p‖ < m :=
    fun p hp ↦ (hG1 p hp).trans_le hm
  exact Core.to_isStrict
    { c with
      U := V, hU_open := hVo, hU_sub := hVs, hF_diff := hGd
      hGap := ⟨fun p hp h ↦ hg0 G (h0 (by simp [δ])) p ⟨hp, h⟩,
        fun p hp ha hb ↦ hgM G (h0 (by simp [δ])) p ⟨hp, ha, hb⟩,
        fun p hp h ↦ hg1 G (h0 (by simp [δ])) p ⟨hp, h⟩⟩
      hDeriv := fun b ↦ match b with
        | false => hd0 G (h1 (by simp [δ]))
        | true => hd1 G (h1 (by simp [δ]))
      hBdy := fun b ↦ match b with
        | false => hb0 G (h0 (by simp [δ]))
        | true => hb1 G (h0 (by simp [δ]))
      hMid := ⟨fun p hp h ↦ hm0l G (h0 (by simp [δ])) p ⟨hp, h⟩,
        fun p hp h ↦ hm0h G (h0 (by simp [δ])) p ⟨hp, h⟩,
        fun p hp h ↦ hm1l G (h0 (by simp [δ])) p ⟨hp, h⟩,
        fun p hp h ↦ hm1h G (h0 (by simp [δ])) p ⟨hp, h⟩⟩
      hSup := ⟨fun p hp ha hb ↦
        ⟨hs1l G (h0 (by simp [δ])) p ⟨hp, ha, hb⟩, hs1h G (h0 (by simp [δ])) p ⟨hp, ha, hb⟩⟩,
        fun p hp ha hb ↦
        ⟨hs0l G (h0 (by simp [δ])) p ⟨hp, ha, hb⟩, hs0h G (h0 (by simp [δ])) p ⟨hp, ha, hb⟩⟩⟩ }

end Dynamics
