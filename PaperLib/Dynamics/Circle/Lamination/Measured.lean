/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Circle.Lamination.Defs
public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.MeasureTheory.Measure.Support

/-!
# Measured Geodesic Laminations, Projectivized Laminations, and Ending Laminations

This module develops measure-theoretic geodesic lamination infrastructure on circularly ordered
spaces in `namespace PaperLib.Dynamics.Circle`.

## Main definitions

- `PaperLib.Dynamics.Circle.IsMeasuredLamination`,
  `PaperLib.Dynamics.Circle.MeasuredLamination`: $\Gamma$-invariant locally finite Borel
  measures on `Symm2 S` whose topological support is a circle lamination, together with the
  nonempty-support subspace $\mathcal{ML}^*(S, \Gamma)$ and its positive real scaling action.
- `PaperLib.Dynamics.Circle.ProjMeasuredLamination`: the projectivized lamination space
  $\mathcal{PML}(S, \Gamma) = \mathcal{ML}^*(S, \Gamma) / \mathbb{R}_{>0}$ and descended support.
- `PaperLib.Dynamics.Circle.IsMinimalCircleLamination`,
  `PaperLib.Dynamics.Circle.IsMinimalLamination`,
  `PaperLib.Dynamics.Circle.IsFillingLamination`,
  `PaperLib.Dynamics.Circle.IsFillingMinimalLamination`,
  `PaperLib.Dynamics.Circle.ProjFillingLamination`,
  `PaperLib.Dynamics.Circle.fillingSupportSetoid`,
  `PaperLib.Dynamics.Circle.EndingLamination`,
  `PaperLib.Dynamics.Circle.toEndingLamination`: minimal closed $\Gamma$-invariant circle
  laminations, filling and minimal measured laminations relative to an essential-curve family
  `C_ess`, and the ending lamination quotient $\mathcal{EL}(S, \Gamma, \mathcal{C}_{\mathrm{ess}})$.

## Main results

- `PaperLib.Dynamics.Circle.IsMeasuredLamination.isInvariantLamination_support`,
  `PaperLib.Dynamics.Circle.MeasuredLamination.isInvariantLamination_support`: continuous
  $\Gamma$-actions preserve the topological support of a $\Gamma$-invariant measured lamination.
- `PaperLib.Dynamics.Circle.MeasuredLamination.support_smul`,
  `PaperLib.Dynamics.Circle.MeasuredLamination.smul_right_injective`: positive real scaling
  preserves topological support and acts freely on $\mathcal{ML}^*(S, \Gamma)$.
- `PaperLib.Dynamics.Circle.isMinimalCircleLamination_iff_forall_subset_closure_orbit`: under a
  continuous $\Gamma$-action, minimality (no proper nonempty closed $\Gamma$-invariant
  sublamination) is equivalent to density of every $\Gamma$-orbit inside the lamination.
- `PaperLib.Dynamics.Circle.EndingLamination.support_injective`,
  `PaperLib.Dynamics.Circle.toEndingLamination_surjective`: topological support is injective on
  $\mathcal{EL}(S, \Gamma, \mathcal{C}_{\mathrm{ess}})$, and the measure-forgetting projection
  $\mathcal{PML}_{\mathrm{fill}} \twoheadrightarrow \mathcal{EL}$ is surjective.

## References

- A. J. Casson and S. A. Bleiler, *Automorphisms of Surfaces after Nielsen and Thurston*,
  London Math. Soc. Stud. Texts **9**, Cambridge Univ. Press, Cambridge, 1988,
  ISBN 978-0-521-34203-2, doi:10.1017/cbo9780511623912.
- A. Fathi, F. Laudenbach, and V. Poénaru, *Thurston's Work on Surfaces*, Math. Notes **48**,
  Princeton Univ. Press, Princeton, NJ, 2012, ISBN 978-1-4008-3903-2,
  doi:10.1515/9781400839032.
- B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton Math. Ser. **49**,
  Princeton Univ. Press, Princeton, NJ, 2011, ISBN 978-1-4008-3904-9,
  doi:10.1515/9781400839049.
- D. Calegari, *Foliations and the Geometry of 3-Manifolds*, Oxford Math. Monogr.,
  Oxford Univ. Press, Oxford, 2007, Chapter 2.

## Tags

measured lamination, projectivized measured lamination, minimal lamination, ending lamination,
circular order
-/

public section

namespace PaperLib.Dynamics.Circle

open Set Order.Circular
open scoped ENNReal NNReal

attribute [local instance] Symm2.instSMul Symm2.instMulAction Symm2.instContinuousConstSMul

section MeasuredLaminations
variable {S Γ : Type*} [TopologicalSpace S] [CircularOrder S] [MeasurableSpace (Symm2 S)]
  [Group Γ] [MulAction Γ S]

private lemma measure_pos_of_isOpen_of_mem_support {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : MeasureTheory.Measure X} {U : Set X} (hU : IsOpen U) {x : X}
    (hxU : x ∈ U) (hx : x ∈ μ.support) : 0 < μ U := by
  by_contra hle
  have hU0 : μ U = 0 := le_antisymm (not_lt.mp hle) zero_le
  have hnot : x ∉ μ.support := by
    rw [MeasureTheory.Measure.notMem_support_iff, Filter.eventually_smallSets]
    refine ⟨U, hU.mem_nhds hxU, fun V hVU ↦ ?_⟩
    exact le_antisymm ((MeasureTheory.measure_mono hVU).trans_eq hU0) zero_le
  exact hnot hx

variable (Γ) in
/-- A locally finite Borel measure `μ` on `Symm2 S` is a *`Γ`-invariant measured lamination*
(allowing `0`) if `Symm2 S` carries `OpensMeasurableSpace`, `μ` is locally finite, every `g ∈ Γ`
acts `μ`-a.e. measurably with `μ.map (g • ·) = μ`, and `μ.support` is a circle lamination. -/
def IsMeasuredLamination (μ : MeasureTheory.Measure (Symm2 S)) : Prop :=
  OpensMeasurableSpace (Symm2 S) ∧
    MeasureTheory.IsLocallyFiniteMeasure μ ∧
    (∀ g : Γ, AEMeasurable (g • ·) μ ∧ MeasureTheory.Measure.map (g • ·) μ = μ) ∧
    IsCircleLamination μ.support

/-- Definitional unfolding of `PaperLib.Dynamics.Circle.IsMeasuredLamination`. -/
theorem isMeasuredLamination_def (μ : MeasureTheory.Measure (Symm2 S)) :
    IsMeasuredLamination Γ μ = (OpensMeasurableSpace (Symm2 S) ∧
      MeasureTheory.IsLocallyFiniteMeasure μ ∧
      (∀ g : Γ, AEMeasurable (g • ·) μ ∧ MeasureTheory.Measure.map (g • ·) μ = μ) ∧
      IsCircleLamination μ.support) := by rfl

/-- Logical characterization of `PaperLib.Dynamics.Circle.IsMeasuredLamination`. -/
@[grind =] theorem isMeasuredLamination_iff {μ : MeasureTheory.Measure (Symm2 S)} :
    IsMeasuredLamination Γ μ ↔ OpensMeasurableSpace (Symm2 S) ∧
      MeasureTheory.IsLocallyFiniteMeasure μ ∧
      (∀ g : Γ, AEMeasurable (g • ·) μ ∧ MeasureTheory.Measure.map (g • ·) μ = μ) ∧
      IsCircleLamination μ.support := by rfl

/-- Characterization of `IsMeasuredLamination` when `[OpensMeasurableSpace (Symm2 S)]` is in
context. -/
theorem isMeasuredLamination_iff_of_opensMeasurableSpace [OpensMeasurableSpace (Symm2 S)]
    {μ : MeasureTheory.Measure (Symm2 S)} :
    IsMeasuredLamination Γ μ ↔ MeasureTheory.IsLocallyFiniteMeasure μ ∧
      (∀ g : Γ, AEMeasurable (g • ·) μ ∧ MeasureTheory.Measure.map (g • ·) μ = μ) ∧
      IsCircleLamination μ.support :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨inferInstance, h⟩⟩

/-- Extract `OpensMeasurableSpace (Symm2 S)` from `IsMeasuredLamination`. -/
theorem IsMeasuredLamination.opensMeasurableSpace {μ : MeasureTheory.Measure (Symm2 S)}
    (hμ : IsMeasuredLamination Γ μ) : OpensMeasurableSpace (Symm2 S) := hμ.1

/-- Extract `MeasureTheory.IsLocallyFiniteMeasure μ` from `IsMeasuredLamination`. -/
theorem IsMeasuredLamination.isLocallyFiniteMeasure {μ : MeasureTheory.Measure (Symm2 S)}
    (hμ : IsMeasuredLamination Γ μ) : MeasureTheory.IsLocallyFiniteMeasure μ := hμ.2.1

/-- The zero measure belongs to $\mathcal{ML}(S, \Gamma)$ when open sets in `Symm2 S` are
measurable. -/
theorem isMeasuredLamination_zero [OpensMeasurableSpace (Symm2 S)] :
    IsMeasuredLamination Γ (0 : MeasureTheory.Measure (Symm2 S)) :=
  ⟨inferInstance, inferInstance,
    fun _ ↦ ⟨aemeasurable_zero_measure, MeasureTheory.Measure.map_zero _⟩,
    by rw [MeasureTheory.Measure.support_zero, isCircleLamination_iff]
       exact ⟨isClosed_empty, isPairwiseUnlinked_iff.mpr fun _ h ↦ h.elim⟩⟩

/-- Every locally finite Borel measure on `Symm2 S` whose support is a circle lamination is
`Γ`-invariant when `Γ` is a subsingleton. -/
theorem isMeasuredLamination_of_subsingleton [OpensMeasurableSpace (Symm2 S)] [Subsingleton Γ]
    (μ : MeasureTheory.Measure (Symm2 S)) [MeasureTheory.IsLocallyFiniteMeasure μ]
    (hsupp : IsCircleLamination μ.support) : IsMeasuredLamination Γ μ :=
  ⟨inferInstance, inferInstance, fun g ↦ by
    have hg : (g • · : Symm2 S → Symm2 S) = id :=
      funext fun x ↦ Subsingleton.elim g 1 ▸ one_smul Γ x
    refine ⟨?_, (congrArg (fun f ↦ MeasureTheory.Measure.map f μ) hg).trans
      MeasureTheory.Measure.map_id⟩
    change AEMeasurable (g • · : Symm2 S → Symm2 S) μ
    rw [hg]; exact measurable_id.aemeasurable, hsupp⟩

/-- Under a continuous `Γ`-action on `S`, the topological support of a `Γ`-invariant measured
lamination is `Γ`-invariant. -/
theorem IsMeasuredLamination.isInvariantLamination_support [ContinuousConstSMul Γ S]
    {μ : MeasureTheory.Measure (Symm2 S)} (hμ : IsMeasuredLamination Γ μ) :
    Symm2.IsInvariantLamination Γ μ.support := by
  have := hμ.opensMeasurableSpace
  intro g p hp
  by_contra hnot
  rw [MeasureTheory.Measure.notMem_support_iff, Filter.eventually_smallSets] at hnot
  obtain ⟨U, hU_nhds, hU_zero⟩ := hnot
  obtain ⟨W, hWU, hW_open, hgpW⟩ := mem_nhds_iff.mp hU_nhds
  have hW_zero : μ W = 0 := hU_zero W hWU
  have hV_open : IsOpen ((g • · : Symm2 S → Symm2 S) ⁻¹' W) :=
    hW_open.preimage (continuous_const_smul g)
  have hV_pos : 0 < μ ((g • · : Symm2 S → Symm2 S) ⁻¹' W) :=
    measure_pos_of_isOpen_of_mem_support hV_open hgpW hp
  have hmap := (hμ.2.2.1 g).2
  have hae := (hμ.2.2.1 g).1
  have hW_eq : μ W = μ ((g • · : Symm2 S → Symm2 S) ⁻¹' W) := by
    conv_lhs => rw [← hmap]
    exact MeasureTheory.Measure.map_apply_of_aemeasurable hae hW_open.measurableSet
  rw [← hW_eq, hW_zero] at hV_pos
  exact lt_irrefl _ hV_pos

omit [CircularOrder S] [Group Γ] [MulAction Γ S] in
/-- On a hereditarily Lindelöf (in particular, second-countable) space `Symm2 S`, any nonzero
measure has nonempty topological support. -/
theorem support_nonempty_of_ne_zero [HereditarilyLindelofSpace (Symm2 S)]
    {μ : MeasureTheory.Measure (Symm2 S)} (hμ : μ ≠ 0) : μ.support.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro hemp
  exact hμ (MeasureTheory.Measure.support_eq_empty_iff.mp hemp)

variable (S Γ) in
/-- Space $\mathcal{ML}^*(S, \Gamma)$ of `Γ`-invariant locally finite Borel measured laminations
on `S` with nonempty topological support. -/
@[expose] def MeasuredLamination : Type _ :=
  {μ : MeasureTheory.Measure (Symm2 S) // IsMeasuredLamination Γ μ ∧ μ.support.Nonempty}

namespace MeasuredLamination

/-- Underlying measure on `Symm2 S` of a measured lamination. -/
def measure (μ : MeasuredLamination S Γ) : MeasureTheory.Measure (Symm2 S) := μ.1

/-- Definitional equality for `MeasuredLamination.measure`. -/
theorem measure_def :
    (measure : MeasuredLamination S Γ → MeasureTheory.Measure (Symm2 S)) = fun μ ↦ μ.1 := by rfl

/-- Extensionality of `MeasuredLamination` by equality of underlying measures. -/
@[ext] theorem ext {μ₁ μ₂ : MeasuredLamination S Γ} (h : μ₁.measure = μ₂.measure) : μ₁ = μ₂ :=
  Subtype.ext h

/-- `OpensMeasurableSpace (Symm2 S)` extracted from a `MeasuredLamination`. -/
theorem opensMeasurableSpace (μ : MeasuredLamination S Γ) :
    OpensMeasurableSpace (Symm2 S) := μ.2.1.1

/-- Local finiteness instance on `μ.measure`. -/
instance instIsLocallyFiniteMeasure (μ : MeasuredLamination S Γ) :
    MeasureTheory.IsLocallyFiniteMeasure μ.measure := μ.2.1.2.1

/-- Almost-everywhere measurability of `(g • ·)` under `μ.measure`. -/
theorem aemeasurable_smul (μ : MeasuredLamination S Γ) (g : Γ) :
    AEMeasurable (g • ·) μ.measure := (μ.2.1.2.2.1 g).1

/-- Diagonal `Γ`-invariance of `μ.measure`. -/
theorem map_smul_eq (μ : MeasuredLamination S Γ) (g : Γ) :
    MeasureTheory.Measure.map (g • ·) μ.measure = μ.measure := (μ.2.1.2.2.1 g).2

/-- Topological support $\mathrm{supp}(\mu) \subseteq \mathrm{Symm}_2(S)$ of `μ`. -/
def support (μ : MeasuredLamination S Γ) : Set (Symm2 S) := μ.measure.support

/-- Definitional equality for `MeasuredLamination.support`. -/
theorem support_def :
    (support : MeasuredLamination S Γ → Set (Symm2 S)) = fun μ ↦ μ.measure.support := by rfl

/-- Nonemptiness of the topological support of `μ`. -/
theorem support_nonempty (μ : MeasuredLamination S Γ) : μ.support.Nonempty := μ.2.2

/-- Nonvanishing `μ.measure ≠ 0`. -/
theorem measure_ne_zero (μ : MeasuredLamination S Γ) : μ.measure ≠ 0 := by
  obtain ⟨x, hx⟩ := μ.support_nonempty
  intro h0
  change x ∈ μ.measure.support at hx
  rw [h0, MeasureTheory.Measure.support_zero] at hx
  exact hx

/-- The topological support of `μ` is a circle lamination on `S`. -/
theorem isCircleLamination_support (μ : MeasuredLamination S Γ) :
    IsCircleLamination μ.support := μ.2.1.2.2.2

/-- Under a continuous `Γ`-action on `S`, `μ.support` is `Γ`-invariant. -/
theorem isInvariantLamination_support [ContinuousConstSMul Γ S] (μ : MeasuredLamination S Γ) :
    Symm2.IsInvariantLamination Γ μ.support :=
  μ.2.1.isInvariantLamination_support

/-- Construct a `MeasuredLamination` from a nonzero `IsMeasuredLamination` on a
hereditarily Lindelöf (in particular, second-countable) space `Symm2 S`. -/
def ofNeZero [HereditarilyLindelofSpace (Symm2 S)] (μ : MeasureTheory.Measure (Symm2 S))
    (hmeas : IsMeasuredLamination Γ μ) (hμ : μ ≠ 0) : MeasuredLamination S Γ :=
  ⟨μ, hmeas, support_nonempty_of_ne_zero hμ⟩

/-- Definitional equality for `MeasuredLamination.ofNeZero`. -/
theorem ofNeZero_def [HereditarilyLindelofSpace (Symm2 S)] (μ : MeasureTheory.Measure (Symm2 S))
    (hmeas : IsMeasuredLamination Γ μ) (hμ : μ ≠ 0) :
    ofNeZero μ hmeas hμ = ⟨μ, hmeas, support_nonempty_of_ne_zero hμ⟩ := by rfl

/-- Underlying measure of `MeasuredLamination.ofNeZero μ hmeas hμ`. -/
@[simp, grind =] theorem measure_ofNeZero [HereditarilyLindelofSpace (Symm2 S)]
    (μ : MeasureTheory.Measure (Symm2 S)) (hmeas : IsMeasuredLamination Γ μ) (hμ : μ ≠ 0) :
    (ofNeZero μ hmeas hμ).measure = μ := by rfl

/-- Topological support of `MeasuredLamination.ofNeZero μ hmeas hμ`. -/
@[simp, grind =] theorem support_ofNeZero [HereditarilyLindelofSpace (Symm2 S)]
    (μ : MeasureTheory.Measure (Symm2 S)) (hmeas : IsMeasuredLamination Γ μ) (hμ : μ ≠ 0) :
    (ofNeZero μ hmeas hμ).support = μ.support := by rfl

omit [CircularOrder S] [Group Γ] [MulAction Γ S] in
private lemma isLocallyFiniteMeasure_smul_ofReal (r : {r : ℝ // 0 < r})
    (μ : MeasureTheory.Measure (Symm2 S)) [MeasureTheory.IsLocallyFiniteMeasure μ] :
    MeasureTheory.IsLocallyFiniteMeasure (ENNReal.ofReal r.1 • μ) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, hxU, hU_open, hU_lt⟩ := MeasureTheory.Measure.exists_isOpen_measure_lt_top μ x
  refine ⟨U, hU_open.mem_nhds hxU, ?_⟩
  rw [_root_.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU_lt

/-- Positive real scaling preserves `IsMeasuredLamination` and nonemptiness of topological
support. -/
theorem smul_measure_isMeasuredLamination (r : {r : ℝ // 0 < r}) (μ : MeasuredLamination S Γ) :
    IsMeasuredLamination Γ (ENNReal.ofReal r.1 • μ.measure) ∧
      (ENNReal.ofReal r.1 • μ.measure).support.Nonempty := by
  have hsupp_eq : (ENNReal.ofReal r.1 • μ.measure).support = μ.measure.support :=
    MeasureTheory.Measure.support_smul_measure _ _ (ENNReal.ofReal_pos.mpr r.2).ne'
  refine ⟨⟨μ.opensMeasurableSpace, isLocallyFiniteMeasure_smul_ofReal r μ.measure,
      fun g ↦ ⟨(μ.aemeasurable_smul g).smul_measure _,
        by rw [MeasureTheory.Measure.map_smul _ (μ.aemeasurable_smul g), μ.map_smul_eq g]⟩,
      by rw [hsupp_eq]; exact μ.isCircleLamination_support⟩, ?_⟩
  rw [hsupp_eq]
  exact μ.support_nonempty

/-- Positive real scaling action of `{r : ℝ // 0 < r}` on `MeasuredLamination S Γ`. -/
noncomputable instance instMulActionPosReal :
    MulAction {r : ℝ // 0 < r} (MeasuredLamination S Γ) where
  smul r μ := ⟨ENNReal.ofReal r.1 • μ.measure, smul_measure_isMeasuredLamination r μ⟩
  one_smul μ := ext <| by
    change ENNReal.ofReal 1 • μ.measure = μ.measure
    rw [ENNReal.ofReal_one, one_smul]
  mul_smul r₁ r₂ μ := ext <| by
    change ENNReal.ofReal (r₁.1 * r₂.1) • μ.measure =
      ENNReal.ofReal r₁.1 • (ENNReal.ofReal r₂.1 • μ.measure)
    rw [ENNReal.ofReal_mul r₁.2.le, mul_smul]

/-- Underlying measure of `r • μ`. -/
@[simp, grind =] theorem measure_smul (r : {r : ℝ // 0 < r}) (μ : MeasuredLamination S Γ) :
    (r • μ).measure = ENNReal.ofReal r.1 • μ.measure := by rfl

/-- Positive real scaling preserves topological support: `(r • μ).support = μ.support`. -/
@[simp, grind =] theorem support_smul (r : {r : ℝ // 0 < r}) (μ : MeasuredLamination S Γ) :
    (r • μ).support = μ.support :=
  MeasureTheory.Measure.support_smul_measure _ _ (ENNReal.ofReal_pos.mpr r.2).ne'

/-- Positive real scaling acts freely on `MeasuredLamination S Γ`. -/
theorem smul_right_injective (μ : MeasuredLamination S Γ) :
    Function.Injective (· • μ : {r : ℝ // 0 < r} → MeasuredLamination S Γ) := by
  intro r₁ r₂ h
  obtain ⟨x, hx⟩ := μ.support_nonempty
  obtain ⟨U, hxU, hU_open, hU_lt⟩ :=
    MeasureTheory.Measure.exists_isOpen_measure_lt_top μ.measure x
  have hU_pos : 0 < μ.measure U := measure_pos_of_isOpen_of_mem_support hU_open hxU hx
  have hU_eq := congrArg (fun ν : MeasuredLamination S Γ ↦ ν.measure U) h
  simp only [measure_smul, _root_.smul_apply, smul_eq_mul] at hU_eq
  have hofReal := (ENNReal.mul_left_inj hU_pos.ne' hU_lt.ne).mp hU_eq
  exact Subtype.ext ((ENNReal.ofReal_eq_ofReal_iff r₁.2.le r₂.2.le).mp hofReal)

end MeasuredLamination

variable (S Γ) in
/-- Projectivized measured lamination space
$\mathcal{PML}(S, \Gamma) = \mathcal{ML}^*(S, \Gamma) / \mathbb{R}_{>0}$. -/
@[expose] def ProjMeasuredLamination : Type _ :=
  MulAction.orbitRel.Quotient {r : ℝ // 0 < r} (MeasuredLamination S Γ)

namespace ProjMeasuredLamination

/-- Quotient projection $\mathcal{ML}^*(S, \Gamma) \twoheadrightarrow \mathcal{PML}(S, \Gamma)$. -/
@[expose] noncomputable def mk (μ : MeasuredLamination S Γ) : ProjMeasuredLamination S Γ :=
  Quotient.mk (MulAction.orbitRel {r : ℝ // 0 < r} (MeasuredLamination S Γ)) μ

/-- Equality characterization for `ProjMeasuredLamination.mk`: two measured laminations have the
same projectivized class iff one is a positive real scalar multiple of the other. -/
theorem mk_eq_iff {μ₁ μ₂ : MeasuredLamination S Γ} :
    mk μ₁ = mk μ₂ ↔ ∃ r : {r : ℝ // 0 < r}, r • μ₂ = μ₁ :=
  Quotient.eq.trans MulAction.orbitRel_apply

/-- Surjectivity of `ProjMeasuredLamination.mk`. -/
theorem mk_surjective : Function.Surjective (mk (S := S) (Γ := Γ)) := Quotient.exists_rep

/-- Positive scaling invariance `mk (r • μ) = mk μ`. -/
@[simp, grind =] theorem mk_smul (r : {r : ℝ // 0 < r}) (μ : MeasuredLamination S Γ) :
    mk (r • μ) = mk μ :=
  Quotient.sound (s := MulAction.orbitRel {r : ℝ // 0 < r} (MeasuredLamination S Γ)) ⟨r, rfl⟩

/-- Topological support descended to $\mathcal{PML}(S, \Gamma)$. -/
noncomputable def support : ProjMeasuredLamination S Γ → Set (Symm2 S) :=
  Quotient.lift MeasuredLamination.support fun _ _ ⟨r, hr⟩ ↦
    hr ▸ MeasuredLamination.support_smul r _

/-- Evaluation of `ProjMeasuredLamination.support` on `mk μ`. -/
@[simp, grind =] theorem support_mk (μ : MeasuredLamination S Γ) :
    (mk μ).support = μ.support := by rfl

/-- The support of every projectivized measured lamination is nonempty. -/
theorem support_nonempty (x : ProjMeasuredLamination S Γ) : x.support.Nonempty := by
  obtain ⟨μ, rfl⟩ := mk_surjective x; exact μ.support_nonempty

/-- The support of every projectivized measured lamination is a circle lamination. -/
theorem isCircleLamination_support (x : ProjMeasuredLamination S Γ) :
    IsCircleLamination x.support := by
  obtain ⟨μ, rfl⟩ := mk_surjective x; exact μ.isCircleLamination_support

/-- Under a continuous `Γ`-action on `S`, the support of every projectivized measured lamination
is `Γ`-invariant. -/
theorem isInvariantLamination_support [ContinuousConstSMul Γ S] (x : ProjMeasuredLamination S Γ) :
    Symm2.IsInvariantLamination Γ x.support := by
  obtain ⟨μ, rfl⟩ := mk_surjective x; exact μ.isInvariantLamination_support

end ProjMeasuredLamination

section MinimalityAndEnding

omit [MeasurableSpace (Symm2 S)] in
variable (Γ) in
/-- A subset `Ξ ⊆ Symm2 S` is a *minimal `Γ`-invariant circle lamination* if it is nonempty,
a closed pairwise-unlinked circle lamination, `Γ`-invariant, and contains no proper nonempty
closed `Γ`-invariant sublamination. -/
def IsMinimalCircleLamination (Ξ : Set (Symm2 S)) : Prop :=
  Ξ.Nonempty ∧ IsCircleLamination Ξ ∧ Symm2.IsInvariantLamination Γ Ξ ∧
    ∀ Λ : Set (Symm2 S), Λ.Nonempty → IsCircleLamination Λ →
      Symm2.IsInvariantLamination Γ Λ → Λ ⊆ Ξ → Λ = Ξ

omit [MeasurableSpace (Symm2 S)] in
/-- Definitional unfolding of `PaperLib.Dynamics.Circle.IsMinimalCircleLamination`. -/
theorem isMinimalCircleLamination_def (Ξ : Set (Symm2 S)) :
    IsMinimalCircleLamination Γ Ξ = (Ξ.Nonempty ∧ IsCircleLamination Ξ ∧
      Symm2.IsInvariantLamination Γ Ξ ∧ ∀ Λ : Set (Symm2 S), Λ.Nonempty → IsCircleLamination Λ →
        Symm2.IsInvariantLamination Γ Λ → Λ ⊆ Ξ → Λ = Ξ) := by rfl

omit [MeasurableSpace (Symm2 S)] in
/-- Logical characterization of `PaperLib.Dynamics.Circle.IsMinimalCircleLamination`. -/
@[grind =] theorem isMinimalCircleLamination_iff {Ξ : Set (Symm2 S)} :
    IsMinimalCircleLamination Γ Ξ ↔ Ξ.Nonempty ∧ IsCircleLamination Ξ ∧
      Symm2.IsInvariantLamination Γ Ξ ∧ ∀ Λ : Set (Symm2 S), Λ.Nonempty → IsCircleLamination Λ →
        Symm2.IsInvariantLamination Γ Λ → Λ ⊆ Ξ → Λ = Ξ := by rfl

omit [MeasurableSpace (Symm2 S)] in
/-- Under a continuous `Γ`-action on `S`, a nonempty `Γ`-invariant circle lamination is minimal
if and only if every `Γ`-orbit in `Ξ` is dense in `Ξ`. -/
theorem isMinimalCircleLamination_iff_forall_subset_closure_orbit [ContinuousConstSMul Γ S]
    {Ξ : Set (Symm2 S)} :
    IsMinimalCircleLamination Γ Ξ ↔ Ξ.Nonempty ∧ IsCircleLamination Ξ ∧
      Symm2.IsInvariantLamination Γ Ξ ∧ ∀ p ∈ Ξ, Ξ ⊆ closure (MulAction.orbit Γ p) := by
  refine ⟨fun ⟨hne, hlam, hinv, hmin⟩ ↦ ⟨hne, hlam, hinv, fun p hp ↦ ?_⟩,
    fun ⟨hne, hlam, hinv, hdense⟩ ↦ ⟨hne, hlam, hinv, fun Λ hΛne hΛlam hΛinv hΛsub ↦ ?_⟩⟩
  · have horb_sub : MulAction.orbit Γ p ⊆ Ξ := by
      rintro q ⟨g, rfl⟩
      exact hinv g hp
    have hclos_sub : closure (MulAction.orbit Γ p) ⊆ Ξ :=
      closure_minimal horb_sub (isCircleLamination_iff.mp hlam).1
    have hclos_lam : IsCircleLamination (closure (MulAction.orbit Γ p)) :=
      isCircleLamination_iff.mpr ⟨isClosed_closure,
        (isCircleLamination_iff.mp hlam).2.mono hclos_sub⟩
    have horb_inv : Symm2.IsInvariantLamination Γ (MulAction.orbit Γ p) := by
      rintro g q ⟨h, rfl⟩
      refine ⟨g * h, ?_⟩
      change (g * h) • p = g • (h • p)
      exact mul_smul g h p
    have hclos_inv : Symm2.IsInvariantLamination Γ (closure (MulAction.orbit Γ p)) :=
      horb_inv.closure
    have hclos_ne : (closure (MulAction.orbit Γ p)).Nonempty :=
      ⟨p, subset_closure (MulAction.mem_orbit_self p)⟩
    have heq := hmin _ hclos_ne hclos_lam hclos_inv hclos_sub
    exact heq ▸ subset_rfl
  · obtain ⟨p, hpΛ⟩ := hΛne
    have horb_sub : MulAction.orbit Γ p ⊆ Λ := by
      rintro q ⟨g, rfl⟩
      exact hΛinv g hpΛ
    have hclos_sub : closure (MulAction.orbit Γ p) ⊆ Λ :=
      closure_minimal horb_sub (isCircleLamination_iff.mp hΛlam).1
    exact Subset.antisymm hΛsub ((hdense p (hΛsub hpΛ)).trans hclos_sub)

namespace ProjMeasuredLamination

/-- Filling predicate on `ProjMeasuredLamination S Γ` relative to an essential-curve family
`C_ess`: `x.support` is disjoint from `C_ess` and links every `c ∈ C_ess`. -/
def IsFilling (C_ess : Set (Symm2 S)) (x : ProjMeasuredLamination S Γ) : Prop :=
  Disjoint x.support C_ess ∧ ∀ c ∈ C_ess, ∃ l ∈ x.support, AreLinked c l

/-- Logical characterization of `ProjMeasuredLamination.IsFilling`. -/
@[grind =] theorem isFilling_iff (C_ess : Set (Symm2 S)) (x : ProjMeasuredLamination S Γ) :
    x.IsFilling C_ess ↔
      Disjoint x.support C_ess ∧ ∀ c ∈ C_ess, ∃ l ∈ x.support, AreLinked c l := by rfl

/-- Minimality predicate on `ProjMeasuredLamination S Γ`: `x.support` is a minimal
`Γ`-invariant circle lamination. -/
def IsMinimal (x : ProjMeasuredLamination S Γ) : Prop :=
  IsMinimalCircleLamination Γ x.support

/-- Logical characterization of `ProjMeasuredLamination.IsMinimal`. -/
@[grind =] theorem isMinimal_iff (x : ProjMeasuredLamination S Γ) :
    x.IsMinimal ↔ IsMinimalCircleLamination Γ x.support := by rfl

/-- Filling-minimality predicate on `ProjMeasuredLamination S Γ` relative to `C_ess`. -/
def IsFillingMinimal (C_ess : Set (Symm2 S)) (x : ProjMeasuredLamination S Γ) : Prop :=
  x.IsFilling C_ess ∧ x.IsMinimal

/-- Logical characterization of `ProjMeasuredLamination.IsFillingMinimal`. -/
@[grind =] theorem isFillingMinimal_iff (C_ess : Set (Symm2 S))
    (x : ProjMeasuredLamination S Γ) : x.IsFillingMinimal C_ess ↔
      x.IsFilling C_ess ∧ x.IsMinimal := by rfl

end ProjMeasuredLamination

/-- A measured lamination `μ` is *filling* relative to `C_ess ⊆ Symm2 S` if `μ.support` is
disjoint from `C_ess` and links every `c ∈ C_ess`. -/
def IsFillingLamination (C_ess : Set (Symm2 S)) (μ : MeasuredLamination S Γ) : Prop :=
  Disjoint μ.support C_ess ∧ ∀ c ∈ C_ess, ∃ l ∈ μ.support, AreLinked c l

/-- Definitional unfolding of `PaperLib.Dynamics.Circle.IsFillingLamination`. -/
theorem isFillingLamination_def (C_ess : Set (Symm2 S)) (μ : MeasuredLamination S Γ) :
    IsFillingLamination C_ess μ =
      (Disjoint μ.support C_ess ∧ ∀ c ∈ C_ess, ∃ l ∈ μ.support, AreLinked c l) := by rfl

/-- Logical characterization of `PaperLib.Dynamics.Circle.IsFillingLamination`. -/
@[grind =] theorem isFillingLamination_iff {C_ess : Set (Symm2 S)}
    {μ : MeasuredLamination S Γ} : IsFillingLamination C_ess μ ↔
      Disjoint μ.support C_ess ∧ ∀ c ∈ C_ess, ∃ l ∈ μ.support, AreLinked c l := by rfl

/-- Scaling invariance of `IsFillingLamination`. -/
@[simp, grind =] theorem isFillingLamination_smul_iff (C_ess : Set (Symm2 S))
    (r : {r : ℝ // 0 < r}) (μ : MeasuredLamination S Γ) :
    IsFillingLamination C_ess (r • μ) ↔ IsFillingLamination C_ess μ := by
  simp [isFillingLamination_iff]

/-- `ProjMeasuredLamination.mk μ` is filling iff `μ` is filling. -/
@[simp, grind =] theorem ProjMeasuredLamination.isFilling_mk_iff (C_ess : Set (Symm2 S))
    (μ : MeasuredLamination S Γ) :
    (ProjMeasuredLamination.mk μ).IsFilling C_ess ↔ IsFillingLamination C_ess μ := by rfl

/-- A measured lamination `μ` is *minimal* if `μ.support` is a minimal `Γ`-invariant circle
lamination. -/
def IsMinimalLamination (μ : MeasuredLamination S Γ) : Prop :=
  IsMinimalCircleLamination Γ μ.support

/-- Definitional unfolding of `PaperLib.Dynamics.Circle.IsMinimalLamination`. -/
theorem isMinimalLamination_def (μ : MeasuredLamination S Γ) :
    IsMinimalLamination μ = IsMinimalCircleLamination Γ μ.support := by rfl

/-- Logical characterization of `PaperLib.Dynamics.Circle.IsMinimalLamination`. -/
@[grind =] theorem isMinimalLamination_iff {μ : MeasuredLamination S Γ} :
    IsMinimalLamination μ ↔ IsMinimalCircleLamination Γ μ.support := by rfl

/-- Scaling invariance of `IsMinimalLamination`. -/
@[simp, grind =] theorem isMinimalLamination_smul_iff (r : {r : ℝ // 0 < r})
    (μ : MeasuredLamination S Γ) :
    IsMinimalLamination (r • μ) ↔ IsMinimalLamination μ := by
  simp [isMinimalLamination_iff]

/-- `ProjMeasuredLamination.mk μ` is minimal iff `μ` is minimal. -/
@[simp, grind =] theorem ProjMeasuredLamination.isMinimal_mk_iff (μ : MeasuredLamination S Γ) :
    (ProjMeasuredLamination.mk μ).IsMinimal ↔ IsMinimalLamination μ := by rfl

/-- Under a continuous `Γ`-action on `S`, minimality of `μ` reduces to having no proper nonempty
closed `Γ`-invariant sublamination of `μ.support`. -/
theorem isMinimalLamination_iff_of_continuousConstSMul [ContinuousConstSMul Γ S]
    {μ : MeasuredLamination S Γ} :
    IsMinimalLamination μ ↔
      ∀ Λ : Set (Symm2 S), Λ.Nonempty → IsCircleLamination Λ →
        Symm2.IsInvariantLamination Γ Λ → Λ ⊆ μ.support → Λ = μ.support := by
  rw [isMinimalLamination_iff, isMinimalCircleLamination_iff]
  exact ⟨fun h ↦ h.2.2.2,
    fun h ↦ ⟨μ.support_nonempty, μ.isCircleLamination_support, μ.isInvariantLamination_support, h⟩⟩

/-- Under a continuous `Γ`-action on `S`, `μ` is minimal iff every `Γ`-orbit in `μ.support` is
dense in `μ.support`. -/
theorem isMinimalLamination_iff_dense_orbit [ContinuousConstSMul Γ S]
    {μ : MeasuredLamination S Γ} :
    IsMinimalLamination μ ↔ ∀ p ∈ μ.support, μ.support ⊆ closure (MulAction.orbit Γ p) := by
  rw [isMinimalLamination_iff, isMinimalCircleLamination_iff_forall_subset_closure_orbit]
  exact ⟨fun h ↦ h.2.2.2,
    fun h ↦ ⟨μ.support_nonempty, μ.isCircleLamination_support, μ.isInvariantLamination_support, h⟩⟩

/-- A measured lamination `μ` is *filling and minimal* relative to `C_ess ⊆ Symm2 S`. -/
def IsFillingMinimalLamination (C_ess : Set (Symm2 S)) (μ : MeasuredLamination S Γ) : Prop :=
  IsFillingLamination C_ess μ ∧ IsMinimalLamination μ

/-- Definitional unfolding of `PaperLib.Dynamics.Circle.IsFillingMinimalLamination`. -/
theorem isFillingMinimalLamination_def (C_ess : Set (Symm2 S)) (μ : MeasuredLamination S Γ) :
    IsFillingMinimalLamination C_ess μ = (IsFillingLamination C_ess μ ∧ IsMinimalLamination μ) :=
  by rfl

/-- Logical characterization of `PaperLib.Dynamics.Circle.IsFillingMinimalLamination`. -/
@[grind =] theorem isFillingMinimalLamination_iff {C_ess : Set (Symm2 S)}
    {μ : MeasuredLamination S Γ} : IsFillingMinimalLamination C_ess μ ↔
      IsFillingLamination C_ess μ ∧ IsMinimalLamination μ := by rfl

/-- Scaling invariance of `IsFillingMinimalLamination`. -/
@[simp, grind =] theorem isFillingMinimalLamination_smul_iff (C_ess : Set (Symm2 S))
    (r : {r : ℝ // 0 < r}) (μ : MeasuredLamination S Γ) :
    IsFillingMinimalLamination C_ess (r • μ) ↔ IsFillingMinimalLamination C_ess μ := by
  simp [isFillingMinimalLamination_iff]

/-- `ProjMeasuredLamination.mk μ` is filling-minimal iff `μ` is filling-minimal. -/
@[simp, grind =] theorem ProjMeasuredLamination.isFillingMinimal_mk_iff (C_ess : Set (Symm2 S))
    (μ : MeasuredLamination S Γ) :
    (ProjMeasuredLamination.mk μ).IsFillingMinimal C_ess ↔
      IsFillingMinimalLamination C_ess μ := by rfl

variable (S Γ) in
/-- Subspace $\mathcal{PML}_{\mathrm{fill}}(S, \Gamma, \mathcal{C}_{\mathrm{ess}})$ of
projectivized filling minimal measured laminations. -/
@[expose] def ProjFillingLamination (C_ess : Set (Symm2 S)) : Type _ :=
  {x : ProjMeasuredLamination S Γ // x.IsFillingMinimal C_ess}

variable (S Γ) in
/-- Support-equivalence setoid on `ProjFillingLamination S Γ C_ess`. -/
@[expose] def fillingSupportSetoid (C_ess : Set (Symm2 S)) :
    Setoid (ProjFillingLamination S Γ C_ess) where
  r x₁ x₂ := x₁.1.support = x₂.1.support
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩

variable (S Γ) in
/-- Ending lamination space $\mathcal{EL}(S, \Gamma, \mathcal{C}_{\mathrm{ess}})$ identifying
projectivized filling minimal laminations with identical support. -/
@[expose] def EndingLamination (C_ess : Set (Symm2 S)) : Type _ :=
  Quotient (fillingSupportSetoid S Γ C_ess)

/-- Underlying circle lamination support of an ending lamination. -/
noncomputable def EndingLamination.support {C_ess : Set (Symm2 S)} :
    EndingLamination S Γ C_ess → Set (Symm2 S) :=
  Quotient.lift (fun x ↦ x.1.support) fun _ _ h ↦ h

/-- Support injectivity on `EndingLamination`. -/
theorem EndingLamination.support_injective {C_ess : Set (Symm2 S)} :
    Function.Injective (EndingLamination.support (S := S) (Γ := Γ) (C_ess := C_ess)) := by
  intro x₁ x₂ h
  obtain ⟨y₁, rfl⟩ := Quotient.exists_rep x₁; obtain ⟨y₂, rfl⟩ := Quotient.exists_rep x₂
  exact Quotient.sound h

/-- Canonical measure-forgetting projection
$\Phi_{\mathcal{EL}} : \mathcal{PML}_{\mathrm{fill}} \twoheadrightarrow \mathcal{EL}$. -/
@[expose] def toEndingLamination {C_ess : Set (Symm2 S)} (x : ProjFillingLamination S Γ C_ess) :
    EndingLamination S Γ C_ess := Quotient.mk (fillingSupportSetoid S Γ C_ess) x

/-- Equality characterization for `toEndingLamination`: two projectivized filling minimal
laminations have the same ending lamination iff they have equal topological support. -/
theorem toEndingLamination_eq_iff {C_ess : Set (Symm2 S)}
    {x₁ x₂ : ProjFillingLamination S Γ C_ess} :
    toEndingLamination x₁ = toEndingLamination x₂ ↔ x₁.1.support = x₂.1.support :=
  Quotient.eq

/-- Support compatibility `(toEndingLamination x).support = x.1.support`. -/
@[simp, grind =] theorem support_toEndingLamination {C_ess : Set (Symm2 S)}
    (x : ProjFillingLamination S Γ C_ess) :
    (toEndingLamination x).support = x.1.support := by rfl

/-- Surjectivity of the measure-forgetting map `toEndingLamination`. -/
theorem toEndingLamination_surjective {C_ess : Set (Symm2 S)} :
    Function.Surjective (toEndingLamination (S := S) (Γ := Γ) (C_ess := C_ess)) :=
  Quotient.exists_rep

end MinimalityAndEnding
end MeasuredLaminations

section NonVacuityExamples

attribute [local instance] decidableBtwFin decidableSbtwFin

example :
    ∃ (Γ : Type) (_ : Group Γ) (_ : MulAction Γ ℤ) (_ : TopologicalSpace ℤ)
      (_ : CircularOrder ℤ) (_ : MeasurableSpace (Symm2 ℤ))
      (μ : MeasureTheory.Measure (Symm2 ℤ)) (C_ess : Set (Symm2 ℤ))
      (μ_lam : MeasuredLamination ℤ Γ),
      Nontrivial Γ ∧
      IsMeasuredLamination Γ μ ∧
      ¬ MeasureTheory.IsFiniteMeasure μ ∧
      μ_lam.measure = μ ∧
      IsFillingMinimalLamination C_ess μ_lam ∧
      Nonempty (EndingLamination ℤ Γ C_ess) := by
  let _ : TopologicalSpace ℤ := ⊥
  let _ : DiscreteTopology ℤ := ⟨rfl⟩
  let _ : CircularOrder ℤ := LinearOrder.toCircularOrder ℤ
  let _ : MeasurableSpace (Symm2 ℤ) := ⊤
  have hopen_symm : ∀ s : Set (Symm2 ℤ), IsOpen s := fun s ↦ by
    rw [isOpen_induced_iff]
    refine ⟨Subtype.val '' s, ?_, Subtype.coe_injective.preimage_image s⟩
    change IsOpen (Quot.mk (Sym2.Rel ℤ) ⁻¹' (Subtype.val '' s))
    exact isOpen_discrete _
  have _ : OpensMeasurableSpace (Symm2 ℤ) := ⟨fun _ _ ↦ trivial⟩
  have hmeas_set : ∀ s : Set (Symm2 ℤ), MeasurableSet s := fun _ ↦ trivial
  let p : ℤ → Symm2 ℤ := fun n ↦ Symm2.mkOfNe (by omega : 3 * n ≠ 3 * n + 2)
  let c : ℤ → Symm2 ℤ := fun n ↦ Symm2.mkOfNe (by omega : 3 * n + 1 ≠ 3 * n + 3)
  have hp_inj : Function.Injective p := by
    intro m n h
    rcases (Symm2.mkOfNe_eq_mkOfNe_iff _ _).mp h with ⟨hm, _⟩ | ⟨hm, _⟩ <;> omega
  let g0 : Equiv.Perm ℤ := Equiv.addRight (3 : ℤ)
  let Γ := Subgroup.zpowers g0
  have _ : Nontrivial Γ := ⟨⟨1, Subgroup.one_mem _⟩, ⟨g0, Subgroup.mem_zpowers _⟩, fun h ↦ by
    have h0 := Equiv.congr_fun (congrArg Subtype.val h) 0
    simp [g0] at h0⟩
  let μ : MeasureTheory.Measure (Symm2 ℤ) :=
    MeasureTheory.Measure.sum (fun n : ℤ ↦ MeasureTheory.Measure.dirac (p n))
  have hμ_sing : ∀ q : Symm2 ℤ, μ {q} ≤ 1 := fun q ↦ by
    rw [MeasureTheory.Measure.sum_apply _ (hmeas_set _)]
    have hdir : ∀ n : ℤ, MeasureTheory.Measure.dirac (p n) {q} =
        if p n = q then (1 : ℝ≥0∞) else 0 := fun n ↦ by
      rw [MeasureTheory.Measure.dirac_apply' _ (hmeas_set _)]
      by_cases h : p n = q <;> simp [h]
    simp_rw [hdir]
    by_cases hq : ∃ n : ℤ, p n = q
    · obtain ⟨n₀, rfl⟩ := hq
      rw [tsum_eq_single n₀ (fun n hn ↦ by simp [hp_inj.ne hn])]
      simp
    · push Not at hq
      simp [hq]
  have _ : MeasureTheory.IsLocallyFiniteMeasure μ := ⟨fun q ↦
    ⟨{q}, (hopen_symm {q}).mem_nhds rfl, (hμ_sing q).trans_lt ENNReal.one_lt_top⟩⟩
  have hnot_fin : ¬ MeasureTheory.IsFiniteMeasure μ := by
    intro hfin
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (@MeasureTheory.measure_lt_top _ _ μ hfin Set.univ).ne
    have hle : (k : ℝ≥0∞) ≤ μ Set.univ := by
      rw [MeasureTheory.Measure.sum_apply _ MeasurableSet.univ]
      calc (k : ℝ≥0∞) = ∑ _n ∈ Finset.range k, (1 : ℝ≥0∞) := by simp
        _ = ∑ n ∈ (Finset.range k).image Int.ofNat, MeasureTheory.Measure.dirac (p n) Set.univ := by
            rw [Finset.sum_image (by intro a _ b _ hab; exact Int.ofNat.inj hab)]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ]
            simp
        _ ≤ ∑' n : ℤ, MeasureTheory.Measure.dirac (p n) Set.univ := sum_le_tsum _
    exact (lt_of_lt_of_le hk hle).false
  have hg_pow : ∀ k : ℤ, ((g0 ^ k : Equiv.Perm ℤ) : ℤ → ℤ) = fun x ↦ x + 3 * k := by
    intro k
    refine Int.induction_on k (by ext x; simp) ?_ ?_
    · intro i ih
      ext x
      simp only [zpow_add, zpow_one, Equiv.Perm.coe_mul, Function.comp_apply]
      rw [ih]
      change (x + 3) + 3 * i = x + 3 * (i + 1)
      ring
    · intro i ih
      ext x
      simp only [zpow_sub, zpow_one, Equiv.Perm.coe_mul, Function.comp_apply]
      have hinv : ((g0⁻¹ : Equiv.Perm ℤ) : ℤ → ℤ) = fun y ↦ y - 3 := by
        ext y
        change (Equiv.addRight (3 : ℤ)).symm y = y - 3
        rw [Equiv.symm_apply_eq]
        change y = y - 3 + 3
        ring
      rw [hinv, ih]
      ring
  have hg_act : ∀ (g : Γ), ∃ k : ℤ, ∀ n : ℤ, g • p n = p (n + k) := fun g ↦ by
    rcases Subgroup.mem_zpowers_iff.mp g.2 with ⟨k, hk⟩
    refine ⟨k, fun n ↦ ?_⟩
    change (g.1 : Equiv.Perm ℤ) • p n = p (n + k)
    rw [← hk]
    apply Subtype.ext
    change Sym2.map (g0 ^ k) s(3 * n, 3 * n + 2) = s(3 * (n + k), 3 * (n + k) + 2)
    rw [Sym2.map_mk, hg_pow k]
    dsimp only
    have h1 : 3 * n + 3 * k = 3 * (n + k) := by ring
    have h2 : 3 * n + 2 + 3 * k = 3 * (n + k) + 2 := by ring
    rw [h1, h2]
  have hinv_map : ∀ g : Γ, AEMeasurable (g • ·) μ ∧ MeasureTheory.Measure.map (g • ·) μ = μ := by
    intro g
    have hmeas_g : Measurable (g • · : Symm2 ℤ → Symm2 ℤ) := fun _ _ ↦ trivial
    have hae : AEMeasurable (g • · : Symm2 ℤ → Symm2 ℤ) μ := hmeas_g.aemeasurable
    refine ⟨hae, ?_⟩
    obtain ⟨k, hk⟩ := hg_act g
    rw [MeasureTheory.Measure.map_sum hae]
    have _ : MeasurableSingletonClass (Symm2 ℤ) := ⟨fun _ ↦ trivial⟩
    have hterm :
        (fun n : ℤ ↦ MeasureTheory.Measure.map (g • ·) (MeasureTheory.Measure.dirac (p n))) =
        (fun n : ℤ ↦ MeasureTheory.Measure.dirac (p (n + k))) := by
      funext n
      rw [MeasureTheory.Measure.map_dirac (p n), hk n]
    rw [hterm]
    refine MeasureTheory.Measure.ext fun s _ ↦ ?_
    rw [MeasureTheory.Measure.sum_apply _ (hmeas_set _),
      MeasureTheory.Measure.sum_apply _ (hmeas_set _)]
    exact (Equiv.addRight k).tsum_eq (fun n ↦ MeasureTheory.Measure.dirac (p n) s)
  have hsupp_eq : μ.support = Set.range p := by
    ext q
    constructor
    · intro hq
      by_contra hnot
      have h0 : μ {q} = 0 := by
        rw [MeasureTheory.Measure.sum_apply _ (hmeas_set _)]
        have hdir : ∀ n : ℤ, MeasureTheory.Measure.dirac (p n) {q} = 0 := fun n ↦ by
          rw [MeasureTheory.Measure.dirac_apply' _ (hmeas_set _)]
          simp [show p n ≠ q from fun h ↦ hnot ⟨n, h⟩]
        simp [hdir]
      exact (lt_irrefl (0 : ℝ≥0∞))
        (h0 ▸ measure_pos_of_isOpen_of_mem_support (hopen_symm {q}) rfl hq)
    · rintro ⟨n, rfl⟩
      by_contra hnot
      rw [MeasureTheory.Measure.notMem_support_iff, Filter.eventually_smallSets] at hnot
      obtain ⟨U, hU, hU0⟩ := hnot
      have hpU := mem_of_mem_nhds hU
      have hpn0 : μ {p n} = 0 := hU0 {p n} (Set.singleton_subset_iff.mpr hpU)
      have hpn_ge : (1 : ℝ≥0∞) ≤ μ {p n} := by
        rw [MeasureTheory.Measure.sum_apply _ (hmeas_set _)]
        refine le_trans ?_ (le_tsum (fun k ↦ MeasureTheory.Measure.dirac (p k) {p n}) n)
        rw [MeasureTheory.Measure.dirac_apply' _ (hmeas_set _)]
        simp
      rw [hpn0] at hpn_ge
      exact absurd hpn_ge (by simp)
  have hlam : IsCircleLamination (Set.range p) := by
    rw [isCircleLamination_iff]
    refine ⟨isOpen_compl_iff.mp (hopen_symm (Set.range p)ᶜ), isPairwiseUnlinked_iff.mpr ?_⟩
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    rcases lt_trichotomy m n with hmn | rfl | hmn
    · rw [areUnlinked_iff_areUnlinkedSide, areUnlinkedSide_mkOfNe_iff]
      refine Or.inr ⟨?_, ?_⟩
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact AreUnlinked.refl _
    · refine AreUnlinked.symm ?_
      rw [areUnlinked_iff_areUnlinkedSide, areUnlinkedSide_mkOfNe_iff]
      refine Or.inr ⟨?_, ?_⟩
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hmeas_lam : IsMeasuredLamination Γ μ :=
    ⟨inferInstance, inferInstance, hinv_map, hsupp_eq ▸ hlam⟩
  let μ_lam : MeasuredLamination ℤ Γ := ⟨μ, hmeas_lam, hsupp_eq ▸ ⟨p 0, 0, rfl⟩⟩
  have hμ_supp : μ_lam.support = Set.range p := hsupp_eq
  have hmin : IsMinimalLamination μ_lam := by
    rw [isMinimalLamination_iff, hμ_supp, isMinimalCircleLamination_iff]
    refine ⟨⟨p 0, 0, rfl⟩, hlam, ?_, fun Λ hΛne _ hΛinv hΛsub ↦ ?_⟩
    · intro g q hq
      obtain ⟨n, rfl⟩ := hq
      obtain ⟨k, hk⟩ := hg_act g
      exact ⟨n + k, (hk n).symm⟩
    · refine Subset.antisymm hΛsub ?_
      obtain ⟨q, hqΛ⟩ := hΛne
      obtain ⟨m, rfl⟩ := hΛsub hqΛ
      rintro _ ⟨n, rfl⟩
      let g : Γ := ⟨g0 ^ (n - m), Subgroup.mem_zpowers_iff.mpr ⟨n - m, rfl⟩⟩
      have hgm : g • p m = p n := by
        apply Subtype.ext
        change Sym2.map (g0 ^ (n - m)) s(3 * m, 3 * m + 2) = s(3 * n, 3 * n + 2)
        rw [Sym2.map_mk, hg_pow (n - m)]
        dsimp only
        have h1 : 3 * m + 3 * (n - m) = 3 * n := by ring
        have h2 : 3 * m + 2 + 3 * (n - m) = 3 * n + 2 := by ring
        rw [h1, h2]
      exact hgm ▸ hΛinv g hqΛ
  have hfill : IsFillingLamination (Set.range c) μ_lam := by
    rw [isFillingLamination_iff, hμ_supp]
    refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩ ⟨m, hm⟩
      dsimp only [c, p] at hm
      rcases (Symm2.mkOfNe_eq_mkOfNe_iff _ _).mp hm with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    · rintro _ ⟨n, rfl⟩
      refine ⟨p n, ⟨n, rfl⟩, ?_⟩
      rw [areLinked_mkOfNe_iff]
      refine Or.inl ⟨?_, ?_⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hfill_min : IsFillingMinimalLamination (Set.range c) μ_lam := ⟨hfill, hmin⟩
  refine ⟨Γ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    μ, Set.range c, μ_lam, inferInstance, hmeas_lam, hnot_fin, rfl, hfill_min,
    ⟨toEndingLamination ⟨ProjMeasuredLamination.mk μ_lam,
      (ProjMeasuredLamination.isFillingMinimal_mk_iff _ _).mpr hfill_min⟩⟩⟩

example :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : CircularOrder S) (_ : MeasurableSpace (Symm2 S))
      (μ : MeasureTheory.Measure (Symm2 S)), ¬ IsMeasuredLamination Unit μ := by
  let _ : TopologicalSpace (Fin 4) := ⊥
  let _ : MeasurableSpace (Symm2 (Fin 4)) := ⊤
  let p₀ : Symm2 (Fin 4) := Symm2.mkOfNe (by decide : (0 : Fin 4) ≠ 2)
  let c₀ : Symm2 (Fin 4) := Symm2.mkOfNe (by decide : (1 : Fin 4) ≠ 3)
  let μ : MeasureTheory.Measure (Symm2 (Fin 4)) :=
    MeasureTheory.Measure.dirac p₀ + MeasureTheory.Measure.dirac c₀
  have _ : MeasurableSingletonClass (Symm2 (Fin 4)) := ⟨fun _ ↦ trivial⟩
  have hmem_dirac : ∀ q : Symm2 (Fin 4), q ∈ (MeasureTheory.Measure.dirac q).support := by
    intro q
    by_contra hnot
    rw [MeasureTheory.Measure.notMem_support_iff, Filter.eventually_smallSets] at hnot
    obtain ⟨U, hU, hU0⟩ := hnot
    have h0 := hU0 {q} (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU))
    rw [MeasureTheory.Measure.dirac_apply' _ (MeasurableSet.singleton _)] at h0
    simp at h0
  refine ⟨Fin 4, inferInstance, inferInstance, inferInstance, μ, fun h ↦ ?_⟩
  have hsupp : μ.support = (MeasureTheory.Measure.dirac p₀).support ∪
      (MeasureTheory.Measure.dirac c₀).support := MeasureTheory.Measure.support_add _ _
  have hp : p₀ ∈ μ.support := hsupp ▸ Or.inl (hmem_dirac p₀)
  have hc : c₀ ∈ μ.support := hsupp ▸ Or.inr (hmem_dirac c₀)
  have hlink : AreLinked p₀ c₀ := by
    rw [areLinked_mkOfNe_iff]; simp only [Set.mem_cIoo]; decide
  exact hlink ((isCircleLamination_iff.mp h.2.2.2).2 hp hc)

end NonVacuityExamples

end PaperLib.Dynamics.Circle
