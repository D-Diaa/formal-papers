/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Topology.MetricSpace.UniformlyProper

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import PaperLib.MeasureTheory.Measure.QuasiInvariantMap
import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Fiber Volume Densities, RN-Lipschitz Maps, and Bounded $L^p$ Pullback Operators

Reusable theory of extended and real-valued fiber-volume Radon--Nikodym densities
$\mathrm{Vol}_{f,-1} = \mathrm{d}(f_*\nu)/\mathrm{d}\mu$, volume-bounded measurable maps
($f_* \nu \le C \mu$), Radon--Nikodym-Lipschitz (`IsRNLipschitz`) maps between pseudometric
measure spaces, their exact characterization via $L^\infty$ fiber volume under $\sigma$-finiteness,
functorial closure under identity, composition, and Cartesian products, contravariant continuous
linear $L^p$ pullback operators `PaperLib.MeasureTheory.IsVolumeBoundedMap.compLpCLM` built on
`MeasureTheory.Lp.compOfMapLeSmul`, and separating witnesses on $(\mathbb{R}, \mathrm{volume})$,
all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.MeasureTheory.fiberVolume`, `PaperLib.MeasureTheory.realFiberVolume`: extended and
  real-valued pushforward Radon--Nikodym densities $\mathrm{d}(f_*\nu)/\mathrm{d}\mu$.
- `PaperLib.MeasureTheory.IsVolumeBoundedMap`: measurability of $f$ together with
  $f_* \nu \le C \mu$ for some finite constant $C \in \mathbb{R}_{\ge 0}$.
- `PaperLib.MeasureTheory.HasBoundedFiberVolume`: measurability of $f$, $\sigma$-finiteness and
  absolute continuity $f_* \nu \ll \mu$, and $L^\infty(\mu)$ membership of `realFiberVolume`.
- `PaperLib.MeasureTheory.IsRNLipschitz`: globally Lipschitz and volume-bounded maps between
  pseudometric measure spaces.
- `PaperLib.MeasureTheory.IsVolumeBoundedMap.compLpCLM`: contravariant bounded $\mathbb{K}$-linear
  pullback operator $L^p(\mu; E) \to L^p(\nu; E)$ for $1 \le p \le \infty$.

## Main results

- `PaperLib.MeasureTheory.isVolumeBoundedMap_iff_hasBoundedFiberVolume`: Radon--Nikodym
  equivalence between `IsVolumeBoundedMap` and `HasBoundedFiberVolume` when $\mu$ is
  $\sigma$-finite.
- `PaperLib.MeasureTheory.IsVolumeBoundedMap.id`, `.comp`, `.prodMap` and
  `PaperLib.MeasureTheory.IsRNLipschitz.id`, `.comp`, `.prodMap`: closure under identity,
  composition, and products.
- `PaperLib.MeasureTheory.MemLp.comp_of_isVolumeBoundedMap`, `.coeFn_compLpCLM`, `.compLpCLM_id`,
  `.compLpCLM_comp`, `.opNorm_compLpCLM_le_of_map_le_smul`: $L^p$ stability, functoriality, and
  operator-norm bound $\le C^{1/p}$.
- `PaperLib.MeasureTheory.isRNLipschitz_mul_two_real`,
  `PaperLib.MeasureTheory.not_measurePreserving_mul_two_real`,
  `PaperLib.MeasureTheory.not_isVolumeBoundedMap_const_zero_real`: separating witnesses on
  $(\mathbb{R}, \mathrm{volume})$.

## References

* R. K. Singh and J. S. Manhas, *Composition Operators on Function Spaces*, North-Holland
  Mathematics Studies, Vol. 179, North-Holland, Amsterdam, 1993.
* V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007.
* H. Federer, *Geometric Measure Theory*, Classics in Mathematics, Springer-Verlag, Berlin, 1996.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### 1. Fiber volume densities and volume-bounded measurable maps -/

section FiberVolumeDefs

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [MeasurableSpace δ]

/-- The **extended fiber volume** of a map `f : α → β` with respect to source measure `ν` and target
measure `μ` is the Radon–Nikodym derivative `(ν.map f).rnDeriv μ : β → ℝ≥0∞`. -/
def fiberVolume (f : α → β) (ν : Measure α) (μ : Measure β) : β → ℝ≥0∞ :=
  (ν.map f).rnDeriv μ

/-- Pointwise evaluation of `fiberVolume` as the Radon–Nikodym derivative `(ν.map f).rnDeriv μ`. -/
theorem fiberVolume_apply (f : α → β) (ν : Measure α) (μ : Measure β) (y : β) :
    fiberVolume f ν μ y = (ν.map f).rnDeriv μ y := by rfl

/-- The extended fiber volume function is measurable. -/
@[fun_prop]
theorem measurable_fiberVolume (f : α → β) (ν : Measure α) (μ : Measure β) :
    Measurable (fiberVolume f ν μ) :=
  Measure.measurable_rnDeriv (ν.map f) μ

/-- The extended fiber volume of the zero source measure vanishes `μ`-almost everywhere. -/
theorem fiberVolume_zero_left_ae (f : α → β) (μ : Measure β) :
    fiberVolume f 0 μ =ᵐ[μ] 0 := by
  change ((0 : Measure α).map f).rnDeriv μ =ᵐ[μ] 0
  rw [Measure.map_zero]
  exact Measure.rnDeriv_zero μ

/-- The **real fiber volume** of `f : α → β` with respect to `(ν, μ)` is the real-valued truncation
`y ↦ (fiberVolume f ν μ y).toReal`. -/
def realFiberVolume (f : α → β) (ν : Measure α) (μ : Measure β) : β → ℝ :=
  fun y ↦ (fiberVolume f ν μ y).toReal

/-- Pointwise evaluation of `realFiberVolume` in terms of `fiberVolume`. -/
theorem realFiberVolume_apply (f : α → β) (ν : Measure α) (μ : Measure β) (y : β) :
    realFiberVolume f ν μ y = (fiberVolume f ν μ y).toReal := by rfl

/-- The real fiber volume takes nonnegative values everywhere. -/
theorem realFiberVolume_nonneg (f : α → β) (ν : Measure α) (μ : Measure β) (y : β) :
    0 ≤ realFiberVolume f ν μ y :=
  ENNReal.toReal_nonneg

/-- The real fiber volume function is measurable. -/
@[fun_prop]
theorem measurable_realFiberVolume (f : α → β) (ν : Measure α) (μ : Measure β) :
    Measurable (realFiberVolume f ν μ) :=
  (measurable_fiberVolume f ν μ).ennreal_toReal

/-- The real fiber volume of the zero source measure vanishes `μ`-almost everywhere. -/
theorem realFiberVolume_zero_left_ae (f : α → β) (μ : Measure β) :
    realFiberVolume f 0 μ =ᵐ[μ] 0 := by
  filter_upwards [fiberVolume_zero_left_ae f μ] with y hy
  simp [realFiberVolume_apply, hy]

/-- The extended fiber volume of the identity map on a $\sigma$-finite space equals `1` a.e. -/
theorem fiberVolume_id_ae (μ : Measure α) [SigmaFinite μ] :
    fiberVolume (_root_.id : α → α) μ μ =ᵐ[μ] 1 := by
  change (μ.map _root_.id).rnDeriv μ =ᵐ[μ] 1
  rw [Measure.map_id]
  exact Measure.rnDeriv_self μ

/-- The real fiber volume of the identity map on a $\sigma$-finite space equals `1` a.e. -/
theorem realFiberVolume_id_ae (μ : Measure α) [SigmaFinite μ] :
    realFiberVolume (_root_.id : α → α) μ μ =ᵐ[μ] 1 := by
  filter_upwards [fiberVolume_id_ae μ] with y hy
  simp [realFiberVolume_apply, hy]

/-- If `μ` is $\sigma$-finite and `ν.map f ≤ C • μ`, then `fiberVolume f ν μ ≤ C` holds
`μ`-almost everywhere. -/
theorem fiberVolume_le_of_map_le_smul {f : α → β} {ν : Measure α} {μ : Measure β} [SigmaFinite μ]
    {C : ℝ≥0∞} (h : ν.map f ≤ C • μ) :
    ∀ᵐ y ∂μ, fiberVolume f ν μ y ≤ C :=
  _root_.MeasureTheory.rnDeriv_le_of_le_smul h

/-- If `μ` is $\sigma$-finite and `ν.map f ≤ (C : ℝ≥0∞) • μ`, then `realFiberVolume f ν μ ≤ C`
holds `μ`-almost everywhere. -/
theorem realFiberVolume_le_of_map_le_smul {f : α → β} {ν : Measure α} {μ : Measure β}
    [SigmaFinite μ] {C : ℝ≥0} (h : ν.map f ≤ (C : ℝ≥0∞) • μ) :
    ∀ᵐ y ∂μ, realFiberVolume f ν μ y ≤ C := by
  filter_upwards [fiberVolume_le_of_map_le_smul h] with y hy
  simpa [realFiberVolume_apply] using ENNReal.toReal_mono ENNReal.coe_ne_top hy

/-- A map `f : α → β` is **volume-bounded** with respect to `(ν, μ)` if `f` is measurable and
`ν.map f ≤ (C : ℝ≥0∞) • μ` for some finite constant `C : ℝ≥0`. -/
def IsVolumeBoundedMap (f : α → β) (ν : Measure α) (μ : Measure β) : Prop :=
  Measurable f ∧ ∃ C : ℝ≥0, ν.map f ≤ (C : ℝ≥0∞) • μ

/-- Characterization of `IsVolumeBoundedMap` by measurability and pushforward domination. -/
theorem isVolumeBoundedMap_iff {f : α → β} {ν : Measure α} {μ : Measure β} :
    IsVolumeBoundedMap f ν μ ↔ Measurable f ∧ ∃ C : ℝ≥0, ν.map f ≤ (C : ℝ≥0∞) • μ := by
  rfl

/-- A map `f : α → β` **has bounded fiber volume** with respect to `(ν, μ)` if `f` is measurable,
the pushforward `ν.map f` is $\sigma$-finite and absolutely continuous with respect to `μ`, and its
real fiber volume belongs to `L^∞(μ)`. Explicit $\sigma$-finiteness of `ν.map f` guards against
Mathlib's `rnDeriv = 0` totalization when `ν.map f` lacks a Lebesgue decomposition. -/
def HasBoundedFiberVolume (f : α → β) (ν : Measure α) (μ : Measure β) : Prop :=
  Measurable f ∧ SigmaFinite (ν.map f) ∧ ν.map f ≪ μ ∧ MemLp (realFiberVolume f ν μ) ∞ μ

/-- Characterization of `HasBoundedFiberVolume` by its four defining conditions. -/
theorem hasBoundedFiberVolume_iff {f : α → β} {ν : Measure α} {μ : Measure β} :
    HasBoundedFiberVolume f ν μ ↔
      Measurable f ∧ SigmaFinite (ν.map f) ∧ ν.map f ≪ μ ∧ MemLp (realFiberVolume f ν μ) ∞ μ := by
  rfl

namespace HasBoundedFiberVolume

/-- A map with bounded fiber volume is measurable. -/
@[fun_prop]
theorem measurable {f : α → β} {ν : Measure α} {μ : Measure β}
    (hf : HasBoundedFiberVolume f ν μ) : Measurable f := hf.1

/-- The pushforward of the source measure under a map with bounded fiber volume is
$\sigma$-finite. -/
theorem sigmaFinite_map {f : α → β} {ν : Measure α} {μ : Measure β}
    (hf : HasBoundedFiberVolume f ν μ) : SigmaFinite (ν.map f) := hf.2.1

/-- The pushforward of the source measure under a map with bounded fiber volume is absolutely
continuous with respect to the target measure. -/
theorem absolutelyContinuous {f : α → β} {ν : Measure α} {μ : Measure β}
    (hf : HasBoundedFiberVolume f ν μ) : ν.map f ≪ μ := hf.2.2.1

/-- The real fiber volume of a map with bounded fiber volume belongs to `L^∞(μ)`. -/
theorem memLp_realFiberVolume {f : α → β} {ν : Measure α} {μ : Measure β}
    (hf : HasBoundedFiberVolume f ν μ) : MemLp (realFiberVolume f ν μ) ∞ μ := hf.2.2.2

end HasBoundedFiberVolume

namespace IsVolumeBoundedMap

/-- Every volume-bounded map is measurable. -/
@[fun_prop]
theorem measurable {f : α → β} {ν : Measure α} {μ : Measure β}
    (hf : IsVolumeBoundedMap f ν μ) : Measurable f := hf.1

/-- Every volume-bounded map is quasi-measure-preserving. -/
theorem quasiMeasurePreserving {f : α → β} {ν : Measure α} {μ : Measure β}
    (hf : IsVolumeBoundedMap f ν μ) : QuasiMeasurePreserving f ν μ := by
  rcases hf with ⟨hfm, C, hC⟩
  exact QuasiMeasurePreserving.of_map_le_smul hfm hC

/-- Every volume-bounded map pushes `ν` forward to a measure absolutely continuous with respect to
`μ`. -/
theorem absolutelyContinuous {f : α → β} {ν : Measure α} {μ : Measure β}
    (hf : IsVolumeBoundedMap f ν μ) : ν.map f ≪ μ :=
  hf.quasiMeasurePreserving.absolutelyContinuous

/-- If `μ` is $\sigma$-finite and `f` is volume-bounded, then `ν.map f` is $\sigma$-finite. -/
theorem sigmaFinite_map {f : α → β} {ν : Measure α} {μ : Measure β} [SigmaFinite μ]
    (hf : IsVolumeBoundedMap f ν μ) : SigmaFinite (ν.map f) := by
  rcases hf with ⟨_, C, hC⟩
  exact _root_.MeasureTheory.sigmaFinite_of_le_smul ENNReal.coe_ne_top hC

/-- If `μ` is $\sigma$-finite and `f` is volume-bounded, then `realFiberVolume f ν μ` lies in
`L^∞(μ)`. -/
theorem memLp_realFiberVolume_top {f : α → β} {ν : Measure α} {μ : Measure β} [SigmaFinite μ]
    (hf : IsVolumeBoundedMap f ν μ) : MemLp (realFiberVolume f ν μ) ∞ μ := by
  rcases hf with ⟨_, C, hC⟩
  exact _root_.MeasureTheory.memLp_toReal_rnDeriv_top_of_le_smul ENNReal.coe_ne_top hC

/-- Any measurable map is volume-bounded with respect to the zero source measure. -/
@[simp]
theorem zero_left {f : α → β} (hf : Measurable f) (μ : Measure β) :
    IsVolumeBoundedMap f 0 μ :=
  ⟨hf, 0, by simp⟩

/-- Every measure-preserving map is volume-bounded (with constant `1`). -/
theorem of_measurePreserving {f : α → β} {ν : Measure α} {μ : Measure β}
    (hf : MeasurePreserving f ν μ) : IsVolumeBoundedMap f ν μ :=
  ⟨hf.measurable, 1, by simp [hf.map_eq]⟩

/-- The identity map is volume-bounded on any measure space. -/
@[simp]
protected theorem id (μ : Measure α) : IsVolumeBoundedMap (_root_.id : α → α) μ μ :=
  of_measurePreserving (MeasurePreserving.id μ)

/-- Composition of volume-bounded maps is volume-bounded. -/
protected theorem comp {g : β → γ} {f : α → β} {ν : Measure α} {μ : Measure β} {ξ : Measure γ}
    (hg : IsVolumeBoundedMap g μ ξ) (hf : IsVolumeBoundedMap f ν μ) :
    IsVolumeBoundedMap (g ∘ f) ν ξ := by
  rcases hf with ⟨hfm, C₁, hC₁⟩
  rcases hg with ⟨hgm, C₂, hC₂⟩
  refine ⟨hgm.comp hfm, C₁ * C₂, ?_⟩
  rw [← Measure.map_map hgm hfm]
  calc (ν.map f).map g
      ≤ ((C₁ : ℝ≥0∞) • μ).map g := Measure.map_mono hC₁ hgm
    _ = (C₁ : ℝ≥0∞) • μ.map g := Measure.map_smul (C₁ : ℝ≥0∞) hgm.aemeasurable
    _ ≤ (C₁ : ℝ≥0∞) • ((C₂ : ℝ≥0∞) • ξ) :=
        Measure.le_iff.mpr fun s _ ↦ mul_le_mul_right (hC₂ s) (C₁ : ℝ≥0∞)
    _ = ((C₁ * C₂ : ℝ≥0) : ℝ≥0∞) • ξ := by rw [smul_smul, ENNReal.coe_mul]

/-- Cartesian product of volume-bounded maps is volume-bounded when `ν₂` is $s$-finite and `μ₂` is
$\sigma$-finite. -/
theorem prodMap {f₁ : α → β} {f₂ : γ → δ} {ν₁ : Measure α} {μ₁ : Measure β}
    {ν₂ : Measure γ} {μ₂ : Measure δ} [SFinite ν₂] [SigmaFinite μ₂]
    (hf₁ : IsVolumeBoundedMap f₁ ν₁ μ₁) (hf₂ : IsVolumeBoundedMap f₂ ν₂ μ₂) :
    IsVolumeBoundedMap (Prod.map f₁ f₂) (ν₁.prod ν₂) (μ₁.prod μ₂) := by
  have : SigmaFinite (ν₂.map f₂) := hf₂.sigmaFinite_map
  rcases hf₁ with ⟨hfm₁, C₁, hC₁⟩
  rcases hf₂ with ⟨hfm₂, C₂, hC₂⟩
  refine ⟨hfm₁.prodMap hfm₂, C₁ * C₂, ?_⟩
  rw [← Measure.map_prod_map ν₁ ν₂ hfm₁ hfm₂]
  calc (ν₁.map f₁).prod (ν₂.map f₂)
      ≤ ((C₁ : ℝ≥0∞) • μ₁).prod ((C₂ : ℝ≥0∞) • μ₂) := Measure.prod_mono hC₁ hC₂
    _ = ((C₁ * C₂ : ℝ≥0) : ℝ≥0∞) • (μ₁.prod μ₂) := by
        rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ENNReal.coe_mul]

/-- Volume-boundedness is monotone downward in the source measure. -/
theorem mono_left {f : α → β} {ν ν' : Measure α} {μ : Measure β}
    (hf : IsVolumeBoundedMap f ν μ) (hν : ν' ≤ ν) : IsVolumeBoundedMap f ν' μ := by
  rcases hf with ⟨hfm, C, hC⟩
  exact ⟨hfm, C, (Measure.map_mono hν hfm).trans hC⟩

/-- Volume-boundedness is monotone upward in the target measure. -/
theorem mono_right {f : α → β} {ν : Measure α} {μ μ' : Measure β}
    (hf : IsVolumeBoundedMap f ν μ) (hμ : μ ≤ μ') : IsVolumeBoundedMap f ν μ' := by
  rcases hf with ⟨hfm, C, hC⟩
  refine ⟨hfm, C, hC.trans (Measure.le_iff.mpr fun s _ ↦ ?_)⟩
  exact mul_le_mul_right (hμ s) (C : ℝ≥0∞)

/-- Volume-boundedness is preserved under scaling the source measure by a finite scalar `c : ℝ≥0`.
-/
theorem smul_left {f : α → β} {ν : Measure α} {μ : Measure β}
    (hf : IsVolumeBoundedMap f ν μ) (c : ℝ≥0) : IsVolumeBoundedMap f ((c : ℝ≥0∞) • ν) μ := by
  rcases hf with ⟨hfm, C, hC⟩
  refine ⟨hfm, c * C, ?_⟩
  rw [Measure.map_smul (c : ℝ≥0∞) hfm.aemeasurable]
  calc (c : ℝ≥0∞) • ν.map f
      ≤ (c : ℝ≥0∞) • ((C : ℝ≥0∞) • μ) :=
        Measure.le_iff.mpr fun s _ ↦ mul_le_mul_right (hC s) (c : ℝ≥0∞)
    _ = ((c * C : ℝ≥0) : ℝ≥0∞) • μ := by rw [smul_smul, ENNReal.coe_mul]

end IsVolumeBoundedMap

/-- **Radon–Nikodym characterization of volume-bounded maps**: when the target measure `μ` is
$\sigma$-finite, `IsVolumeBoundedMap f ν μ` holds if and only if `HasBoundedFiberVolume f ν μ`. -/
theorem isVolumeBoundedMap_iff_hasBoundedFiberVolume {f : α → β} {ν : Measure α} {μ : Measure β}
    [SigmaFinite μ] :
    IsVolumeBoundedMap f ν μ ↔ HasBoundedFiberVolume f ν μ := by
  refine ⟨fun hf ↦ ⟨hf.measurable, hf.sigmaFinite_map, hf.absolutelyContinuous,
    hf.memLp_realFiberVolume_top⟩, fun ⟨hfm, hsf, hac, hmem⟩ ↦ ?_⟩
  have : SigmaFinite (ν.map f) := hsf
  let M : ℝ≥0 := (eLpNormEssSup (realFiberVolume f ν μ) μ).toNNReal
  have hlt_top : eLpNormEssSup (realFiberVolume f ν μ) μ < ∞ := by
    simpa [eLpNorm_exponent_top hmem.aestronglyMeasurable] using hmem.eLpNorm_lt_top
  have hae_enorm :
      ∀ᵐ y ∂μ, ‖realFiberVolume f ν μ y‖ₑ ≤ eLpNormEssSup (realFiberVolume f ν μ) μ :=
    ae_le_eLpNormEssSup
  have hae_fin : ∀ᵐ y ∂μ, (ν.map f).rnDeriv μ y ≠ ∞ := Measure.rnDeriv_ne_top (ν.map f) μ
  have hae_le : ∀ᵐ y ∂μ, (ν.map f).rnDeriv μ y ≤ (M : ℝ≥0∞) := by
    filter_upwards [hae_enorm, hae_fin] with y hy hy_fin
    have hnonneg : 0 ≤ realFiberVolume f ν μ y := ENNReal.toReal_nonneg
    rw [Real.eNorm_eq_ofReal hnonneg] at hy
    rw [← ENNReal.ofReal_toReal hy_fin]
    exact hy.trans_eq (ENNReal.coe_toNNReal hlt_top.ne).symm
  exact ⟨hfm, M, (_root_.MeasureTheory.rnDeriv_le_iff_le_smul hac).mp hae_le⟩

end FiberVolumeDefs

/-! ### 2. Radon–Nikodym-Lipschitz (`IsRNLipschitz`) maps on metric measure spaces -/

section RNLipschitz

variable {α β γ δ : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
  [PseudoMetricSpace γ] [PseudoMetricSpace δ]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]

/-- A map `f : α → β` between pseudometric measurable spaces is **Radon–Nikodym-Lipschitz**
(`IsRNLipschitz`) with respect to `(ν, μ)` if `f` is globally Lipschitz and volume-bounded with
respect to `(ν, μ)`. -/
def IsRNLipschitz (f : α → β) (ν : Measure α) (μ : Measure β) : Prop :=
  Metric.IsLipschitzMap f ∧ IsVolumeBoundedMap f ν μ

/-- Characterization of `IsRNLipschitz` as global Lipschitzness together with volume-boundedness. -/
theorem isRNLipschitz_iff {f : α → β} {ν : Measure α} {μ : Measure β} :
    IsRNLipschitz f ν μ ↔ Metric.IsLipschitzMap f ∧ IsVolumeBoundedMap f ν μ :=
  Iff.rfl

/-- Characterization of `IsRNLipschitz` via `HasBoundedFiberVolume` when `μ` is $\sigma$-finite. -/
theorem isRNLipschitz_iff_hasBoundedFiberVolume {f : α → β} {ν : Measure α} {μ : Measure β}
    [SigmaFinite μ] :
    IsRNLipschitz f ν μ ↔ Metric.IsLipschitzMap f ∧ HasBoundedFiberVolume f ν μ := by
  rw [isRNLipschitz_iff, isVolumeBoundedMap_iff_hasBoundedFiberVolume]

namespace IsRNLipschitz

/-- Every RN-Lipschitz map is globally Lipschitz. -/
theorem isLipschitzMap {f : α → β} {ν : Measure α} {μ : Measure β}
    (hf : IsRNLipschitz f ν μ) : Metric.IsLipschitzMap f := hf.1

/-- Every RN-Lipschitz map is volume-bounded. -/
theorem isVolumeBoundedMap {f : α → β} {ν : Measure α} {μ : Measure β}
    (hf : IsRNLipschitz f ν μ) : IsVolumeBoundedMap f ν μ := hf.2

/-- Every RN-Lipschitz map is measurable. -/
@[fun_prop]
theorem measurable {f : α → β} {ν : Measure α} {μ : Measure β}
    (hf : IsRNLipschitz f ν μ) : Measurable f := hf.2.measurable

/-- Every RN-Lipschitz map is uniformly continuous. -/
theorem uniformContinuous {f : α → β} {ν : Measure α} {μ : Measure β}
    (hf : IsRNLipschitz f ν μ) : UniformContinuous f := hf.1.uniformContinuous

/-- Every RN-Lipschitz map is continuous. -/
@[fun_prop]
theorem continuous {f : α → β} {ν : Measure α} {μ : Measure β}
    (hf : IsRNLipschitz f ν μ) : Continuous f := hf.1.continuous

/-- The identity map is RN-Lipschitz on any pseudometric measure space. -/
@[simp]
protected theorem id (μ : Measure α) : IsRNLipschitz (_root_.id : α → α) μ μ :=
  ⟨.id, .id μ⟩

/-- Composition of RN-Lipschitz maps is RN-Lipschitz. -/
protected theorem comp {g : β → γ} {f : α → β} {ν : Measure α} {μ : Measure β} {ξ : Measure γ}
    (hg : IsRNLipschitz g μ ξ) (hf : IsRNLipschitz f ν μ) :
    IsRNLipschitz (g ∘ f) ν ξ :=
  ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩

/-- Cartesian product of RN-Lipschitz maps is RN-Lipschitz when `ν₂` is $s$-finite and `μ₂` is
$\sigma$-finite. -/
theorem prodMap {f₁ : α → β} {f₂ : γ → δ} {ν₁ : Measure α} {μ₁ : Measure β}
    {ν₂ : Measure γ} {μ₂ : Measure δ} [SFinite ν₂] [SigmaFinite μ₂]
    (hf₁ : IsRNLipschitz f₁ ν₁ μ₁) (hf₂ : IsRNLipschitz f₂ ν₂ μ₂) :
    IsRNLipschitz (Prod.map f₁ f₂) (ν₁.prod ν₂) (μ₁.prod μ₂) :=
  ⟨hf₁.1.prodMap hf₂.1, hf₁.2.prodMap hf₂.2⟩

end IsRNLipschitz

end RNLipschitz

/-! ### 3. Contravariant bounded $L^p$ pullback functor of `IsVolumeBoundedMap` -/

section LpPullback

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {ν : Measure α} {μ : Measure β} {ξ : Measure γ}

/-- `MemLp` stability under precomposition by any volume-bounded map `IsVolumeBoundedMap f ν μ`. -/
theorem MemLp.comp_of_isVolumeBoundedMap {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {f : α → β} {g : β → ε} {p : ℝ≥0∞}
    (hg : MemLp g p μ) (hf : IsVolumeBoundedMap f ν μ) :
    MemLp (g ∘ f) p ν := by
  rcases hf with ⟨hfm, C, hC⟩
  rw [memLp_iff]
  have hpow_lt : ((C : ℝ≥0∞) ^ (1 / p).toReal) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.coe_ne_top
  exact (eLpNorm_comp_le_of_map_le_smul hfm.aemeasurable hC p).trans_lt
    (ENNReal.mul_lt_top hpow_lt hg.eLpNorm_lt_top)

namespace IsVolumeBoundedMap

/-- Contravariant continuous `𝕜`-linear pullback operator `f^* : Lp E p μ →L[𝕜] Lp E p ν` attached
to a volume-bounded map `hf : IsVolumeBoundedMap f ν μ` (`1 ≤ p`). -/
def compLpCLM (𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : α → β} (hf : IsVolumeBoundedMap f ν μ) :
    Lp E p μ →L[𝕜] Lp E p ν :=
  Lp.compOfMapLeSmul 𝕜 hf.1 (ENNReal.coe_ne_top (r := hf.2.choose)) hf.2.choose_spec

/-- Almost-everywhere evaluation rule `hf.compLpCLM 𝕜 E p g =ᵐ[ν] g ∘ f`. -/
theorem coeFn_compLpCLM (𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : α → β}
    (hf : IsVolumeBoundedMap f ν μ) (g : Lp E p μ) :
    hf.compLpCLM 𝕜 E p g =ᵐ[ν] g ∘ f :=
  Lp.coeFn_compOfMapLeSmul hf.1 ENNReal.coe_ne_top hf.2.choose_spec g

/-- Functorial identity law `(IsVolumeBoundedMap.id μ).compLpCLM = id`. -/
@[simp]
theorem compLpCLM_id (𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (h : IsVolumeBoundedMap (_root_.id : α → α) ν ν) :
    h.compLpCLM 𝕜 E p = ContinuousLinearMap.id 𝕜 (Lp E p ν) :=
  Lp.compOfMapLeSmul_id ENNReal.coe_ne_top h.2.choose_spec

/-- Contravariant functoriality `(hg.comp hf).compLpCLM = hf.compLpCLM ∘L hg.compLpCLM`. -/
theorem compLpCLM_comp (𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {g : β → γ} {f : α → β}
    (hg : IsVolumeBoundedMap g μ ξ) (hf : IsVolumeBoundedMap f ν μ)
    (hgf : IsVolumeBoundedMap (g ∘ f) ν ξ) :
    hgf.compLpCLM 𝕜 E p = (hf.compLpCLM 𝕜 E p).comp (hg.compLpCLM 𝕜 E p) :=
  Lp.compOfMapLeSmul_comp hf.1 ENNReal.coe_ne_top hf.2.choose_spec
    hg.1 ENNReal.coe_ne_top hg.2.choose_spec ENNReal.coe_ne_top hgf.2.choose_spec

/-- Explicit operator-norm bound for `IsVolumeBoundedMap.compLpCLM` from any witness
`ν.map f ≤ (C : ℝ≥0∞) • μ`. -/
theorem opNorm_compLpCLM_le_of_map_le_smul (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : α → β}
    (hf : IsVolumeBoundedMap f ν μ) {C : ℝ≥0} (hC : ν.map f ≤ (C : ℝ≥0∞) • μ) :
    ‖hf.compLpCLM 𝕜 E p‖ ≤ ((C : ℝ≥0∞) ^ (1 / p).toReal).toReal := by
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun g ↦ ?_
  have heq : hf.compLpCLM 𝕜 E p g = Lp.compOfMapLeSmul 𝕜 hf.1 ENNReal.coe_ne_top hC g := by
    refine Subtype.ext ?_
    simp [compLpCLM]
  rw [heq]
  exact Lp.norm_compOfMapLeSmul_le hf.1 ENNReal.coe_ne_top hC g

end IsVolumeBoundedMap

end LpPullback

/-! ### 4. Concrete separating witnesses on `(ℝ, volume)` -/

section RealWitnesses

/-- Positive witness: `x ↦ 2 * x` on `(ℝ, volume)` is RN-Lipschitz with constant `C = 1 / 2`. -/
theorem isRNLipschitz_mul_two_real :
    IsRNLipschitz (fun x : ℝ ↦ (2 : ℝ) * x) volume volume := by
  refine ⟨Metric.isLipschitzMap_iff.mpr ⟨2, ?_⟩, measurable_const_mul 2, (1 / 2 : ℝ≥0), ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_ofNat]
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  · rw [Real.map_volume_mul_left (by norm_num : (2 : ℝ) ≠ 0)]
    have hcoef : ENNReal.ofReal |(2 : ℝ)⁻¹| = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
        show (2 : ℝ)⁻¹ = ((1 / 2 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
    rw [hcoef]

/-- `x ↦ 2 * x` on `(ℝ, volume)` is not measure-preserving (`IsRNLipschitz` strictly generalizes
Lipschitz measure-preserving maps). -/
theorem not_measurePreserving_mul_two_real :
    ¬ MeasurePreserving (fun x : ℝ ↦ (2 : ℝ) * x) volume volume := by
  intro hmp
  have h1 := hmp.measure_preimage (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc.nullMeasurableSet
  rw [Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0), Real.volume_Icc] at h1
  norm_num at h1

/-- Negative witness: the constant map `x ↦ 0` on `(ℝ, volume)` is globally Lipschitz and
measurable, yet not volume-bounded (hence not RN-Lipschitz). -/
theorem not_isVolumeBoundedMap_const_zero_real :
    ¬ IsVolumeBoundedMap (fun _ : ℝ ↦ (0 : ℝ)) volume volume := by
  rintro ⟨_, C, hC⟩
  have h0 := hC {(0 : ℝ)}
  rw [Measure.map_apply measurable_const (measurableSet_singleton 0)] at h0
  have huniv : ((fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' {(0 : ℝ)}) = Set.univ := by ext; simp
  rw [huniv, Real.volume_univ, smul_apply, Real.volume_singleton, smul_zero, top_le_iff] at h0
  exact ENNReal.top_ne_zero h0.symm

end RealWitnesses

end PaperLib.MeasureTheory
