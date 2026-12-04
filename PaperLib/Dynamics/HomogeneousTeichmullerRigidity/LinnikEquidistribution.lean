module

public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.LinearAlgebra.Matrix.Alternating
public import TauCeti.NumberTheory.IntegralLattice.ProperClassNumber
public import TauCeti.NumberTheory.LocalField.QuadraticForm.Hasse

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Linnik Equidistribution on Homogeneous Level Sets and Cone Co-Area Formulas

Pure-formalization under standard Lean axioms of the Borovoi–Rudnick / Bateman–Horn cone measure
and radial co-area
integration foundations, canonical matrix spaces, orbits, $p$-adic densities, and counting functions
on `Mat_n`, `Skew_{2n}`, and `Sym_n`, the four canonical homogeneous-dynamics Linnik
equidistribution predicates (Oh 2004/2005, Eskin–Oh 2006, Borovoi–Rudnick 1995,
Einsiedler–Margulis–Mohammadi–Venkatesh 2009). Conditional ratio and negative-level
equidistribution theorems and base-case/sharpness witnesses live in
`PaperLib.Dynamics.HomogeneousTeichmullerRigidity.LinnikSymmetricOrbits`.

## Main declarations

- **Cone geometry & co-area**: `Dynamics.levelSet`, `Dynamics.coneInterval`, `Dynamics.coneRay`,
  `Dynamics.batemanHornMeasure`, `Dynamics.IsNiceCompact`, `Dynamics.invLogPlus`,
  `Dynamics.volume_coneInterval_zero`, `Dynamics.volume_coneRay_levelSet_Icc`,
  `Dynamics.tendsto_shell_volume_div_two_mul_batemanHornMeasure`,
  `Dynamics.tendsto_coneInterval_integral_invLogPlus`.
- **Matrix spaces, orbits, densities, counts**: `Dynamics.matCoordEquiv`, `Dynamics.SkewSubmodule`,
  `Dynamics.skewCoordEquiv`, `Dynamics.SymSubmodule`, `Dynamics.symCoordEquiv`,
  `Dynamics.symSignature`, `Dynamics.symOrbit`, `Dynamics.detLocalDensity`,
  `Dynamics.detSingularSeries`, `Dynamics.pfaffianLocalDensity`, `Dynamics.pfaffianSingularSeries`,
  `Dynamics.detLevelCount`, `Dynamics.detNegLevelCount`, `Dynamics.pfaffianLevelCount`,
  `Dynamics.pfaffianNegLevelCount`, `Dynamics.symLevelCount`, `Dynamics.symPadicOrbitDensity`,
  `Dynamics.symPadicTotalDensity`, `Dynamics.symSignedPadicTotalDensity`,
  `Dynamics.symPadicHasseInvariant`, `Dynamics.SymSignedPadicOrbit`,
  `Dynamics.symIndefiniteTamagawaFactor`, `Dynamics.symNegIndefiniteTamagawaFactor`,
  `Dynamics.posDefDetProperClassCount`.
- **Equidistribution predicates**: `Dynamics.IsDetHardyLittlewoodSystem`,
  `Dynamics.IsPfaffianHardyLittlewoodSystem`, `Dynamics.HasSymIndefiniteEquidistribution`,
  `Dynamics.HasPosDefLevelEquidistribution` (with `_def` and `_iff` lemmas).
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set Topology
open scoped BigOperators Matrix Pointwise

namespace Dynamics

/-! ### 1. Level Sets, Cones, and the Bateman–Horn / Borovoi–Rudnick Cone Measure -/

section ConeMeasure

/-- The level set `{v | F v = m}` of a real-valued function `F : E → ℝ` at value `m : ℝ`. -/
def levelSet {E : Type*} (F : E → ℝ) (m : ℝ) : Set E := {v | F v = m}

/-- Membership characterization for `Dynamics.levelSet`. -/
@[simp] theorem mem_levelSet {E : Type*} {F : E → ℝ} {m : ℝ} {v : E} :
    v ∈ levelSet F m ↔ F v = m := Iff.rfl

/-- The radial cone interval `{t • ω | t ∈ [a, b], ω ∈ Ω}` over a set `Ω : Set E`. -/
def coneInterval {E : Type*} [SMul ℝ E] (a b : ℝ) (Ω : Set E) : Set E :=
  {v | ∃ t ∈ Set.Icc a b, ∃ ω ∈ Ω, v = t • ω}

/-- Membership characterization for `Dynamics.coneInterval`. -/
@[simp] theorem mem_coneInterval {E : Type*} [SMul ℝ E] {a b : ℝ} {Ω : Set E} {v : E} :
    v ∈ coneInterval a b Ω ↔ ∃ t ∈ Set.Icc a b, ∃ ω ∈ Ω, v = t • ω := Iff.rfl

/-- The radial cone interval over the empty set is empty. -/
@[simp] theorem coneInterval_empty {E : Type*} [SMul ℝ E] (a b : ℝ) :
    coneInterval a b (∅ : Set E) = ∅ := by
  ext v; simp

/-- The nonnegative radial cone `{t • ω | 0 ≤ t, ω ∈ Ω}` over a set `Ω : Set E`. -/
def coneRay {E : Type*} [SMul ℝ E] (Ω : Set E) : Set E :=
  {v | ∃ t : ℝ, 0 ≤ t ∧ ∃ ω ∈ Ω, v = t • ω}

/-- Membership characterization for `Dynamics.coneRay`. -/
@[simp] theorem mem_coneRay {E : Type*} [SMul ℝ E] {Ω : Set E} {v : E} :
    v ∈ coneRay Ω ↔ ∃ t : ℝ, 0 ≤ t ∧ ∃ ω ∈ Ω, v = t • ω := Iff.rfl

/-- The Bateman–Horn / Borovoi–Rudnick cone measure `μ_∞(Ω) = (dim E / d) · vol([0, 1] · Ω)`. -/
noncomputable def batemanHornMeasure {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasureSpace E]
    (d : ℕ) (Ω : Set E) : ℝ :=
  ((Module.finrank ℝ E : ℝ) / (d : ℝ)) * (volume (coneInterval 0 1 Ω)).toReal

/-- Definitional unfolding of `Dynamics.batemanHornMeasure`. -/
theorem batemanHornMeasure_def {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasureSpace E]
    (d : ℕ) (Ω : Set E) :
    batemanHornMeasure d Ω =
      ((Module.finrank ℝ E : ℝ) / (d : ℝ)) * (volume (coneInterval 0 1 Ω)).toReal := rfl

/-- The Bateman–Horn cone measure of the empty set is `0`. -/
@[simp] theorem batemanHornMeasure_empty {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasureSpace E] (d : ℕ) : batemanHornMeasure d (∅ : Set E) = 0 := by
  simp [batemanHornMeasure_def]

/-- A subset `Ω ⊆ {F = 1}` is **nice compact** if `Ω` is compact and the unit cone over its
topological frontier inside `{F = 1}` has ambient measure zero. -/
def IsNiceCompact {E : Type*} [TopologicalSpace E] [SMul ℝ E] [MeasureSpace E]
    (F : E → ℝ) (Ω : Set E) : Prop :=
  IsCompact Ω ∧ Ω ⊆ levelSet F 1 ∧
    volume (coneInterval 0 1
      (Subtype.val '' frontier ((Subtype.val ⁻¹' Ω) : Set (levelSet F 1)))) = 0

/-- Definitional equivalence for `Dynamics.IsNiceCompact`. -/
theorem isNiceCompact_iff {E : Type*} [TopologicalSpace E] [SMul ℝ E] [MeasureSpace E]
    (F : E → ℝ) (Ω : Set E) :
    IsNiceCompact F Ω ↔
      IsCompact Ω ∧ Ω ⊆ levelSet F 1 ∧
        volume (coneInterval 0 1
          (Subtype.val '' frontier ((Subtype.val ⁻¹' Ω) : Set (levelSet F 1)))) = 0 := Iff.rfl

/-- The reciprocal truncated logarithm `(log⁺ y)⁻¹ = (max 2 (log y))⁻¹` for `y > 0`, else `0`. -/
noncomputable def invLogPlus (y : ℝ) : ℝ := if 0 < y then (max 2 (Real.log y))⁻¹ else 0

/-- Definitional unfolding of `Dynamics.invLogPlus`. -/
theorem invLogPlus_def (y : ℝ) :
    invLogPlus y = if 0 < y then (max 2 (Real.log y))⁻¹ else 0 := rfl

private lemma invLogPlus_nonneg (y : ℝ) : 0 ≤ invLogPlus y := by
  unfold invLogPlus; split_ifs
  · exact inv_nonneg.mpr (le_trans (by norm_num) (le_max_left 2 _))
  · exact le_rfl

private lemma invLogPlus_le_half (y : ℝ) : invLogPlus y ≤ 1 / 2 := by
  unfold invLogPlus; split_ifs
  · rw [one_div]; exact inv_anti₀ (by norm_num) (le_max_left 2 _)
  · norm_num

private lemma measurable_invLogPlus : Measurable invLogPlus :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id)
    ((measurable_const.max Real.measurable_log).inv) measurable_const

/-- The radial cone interval `[a, b] · Ω` over a compact set `Ω` is compact. -/
theorem isCompact_coneInterval {E : Type*} [TopologicalSpace E] [SMul ℝ E]
    [ContinuousSMul ℝ E] {a b : ℝ} {Ω : Set E} (hΩ : IsCompact Ω) :
    IsCompact (coneInterval a b Ω) := by
  have heq : coneInterval a b Ω = (fun p : ℝ × E ↦ p.1 • p.2) '' (Set.Icc a b ×ˢ Ω) := by
    ext v; simp only [mem_coneInterval, mem_image, mem_prod, Prod.exists]
    exact ⟨fun ⟨t, ht, ω, hω, hv⟩ ↦ ⟨t, ω, ⟨ht, hω⟩, hv.symm⟩,
      fun ⟨t, ω, ⟨ht, hω⟩, hv⟩ ↦ ⟨t, ht, ω, hω, hv.symm⟩⟩
  rw [heq]; exact (isCompact_Icc.prod hΩ).image continuous_smul

private lemma coneInterval_mono_right {E : Type*} [SMul ℝ E] {a b : ℝ} (hab : a ≤ b) (Ω : Set E) :
    coneInterval 0 a Ω ⊆ coneInterval 0 b Ω :=
  fun _ ⟨t, ⟨ht0, hta⟩, ω, hω, hv⟩ ↦ ⟨t, ⟨ht0, hta.trans hab⟩, ω, hω, hv⟩

private lemma coneInterval_zero_eq_smul {E : Type*} [MulAction ℝ E] {r : ℝ} (hr : 0 < r)
    (Ω : Set E) : coneInterval 0 r Ω = r • coneInterval 0 1 Ω := by
  ext v; simp only [mem_coneInterval, Set.mem_smul_set]
  refine ⟨fun ⟨t, ⟨ht0, htr⟩, ω, hω, hv⟩ ↦
      ⟨(t / r) • ω, ⟨t / r, ⟨div_nonneg ht0 hr.le, (div_le_one hr).mpr htr⟩, ω, hω, rfl⟩,
        by rw [hv, smul_smul, mul_div_cancel₀ _ hr.ne']⟩,
    fun ⟨_, ⟨t, ⟨ht0, ht1⟩, ω, hω, rfl⟩, hv⟩ ↦
      ⟨r * t, ⟨mul_nonneg hr.le ht0, by nlinarith⟩, ω, hω, by rw [← hv, smul_smul]⟩⟩

private lemma coneInterval_sdiff_eq_Ioc {E : Type*} [SMul ℝ E] {F : E → ℝ} {d : ℕ} (hd : 0 < d)
    (hF : ∀ (t : ℝ) (v : E), F (t • v) = t ^ d * F v) {Ω : Set E} (hΩ : Ω ⊆ levelSet F 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    coneInterval 0 b Ω \ coneInterval 0 a Ω =
      {v ∈ coneRay Ω | F v ∈ Set.Ioc (a ^ d) (b ^ d)} := by
  ext v; simp only [Set.mem_sdiff, mem_coneInterval, Set.mem_ofPred_eq, mem_coneRay, mem_Ioc,
    mem_Icc]
  constructor
  · rintro ⟨⟨t, ⟨ht0, htb⟩, ω, hω, rfl⟩, hnot⟩
    have hFv : F (t • ω) = t ^ d := by rw [hF, hΩ hω, mul_one]
    have hat : a < t := by by_contra hle; exact hnot ⟨t, ⟨ht0, not_lt.mp hle⟩, ω, hω, rfl⟩
    exact ⟨⟨t, ht0, ω, hω, rfl⟩, hFv ▸ pow_lt_pow_left₀ hat ha hd.ne',
      hFv ▸ pow_le_pow_left₀ ht0 htb d⟩
  · rintro ⟨⟨t, ht0, ω, hω, rfl⟩, hlt, hle⟩
    have hFv : F (t • ω) = t ^ d := by rw [hF, hΩ hω, mul_one]
    rw [hFv] at hlt hle
    have htb : t ≤ b := by by_contra hbt; linarith [pow_lt_pow_left₀ (not_le.mp hbt) hb hd.ne']
    refine ⟨⟨t, ⟨ht0, htb⟩, ω, hω, rfl⟩, ?_⟩
    rintro ⟨s, ⟨hs0, hsa⟩, ω', hω', heq⟩
    have := congrArg F heq; rw [hF, hF, hΩ hω, hΩ hω', mul_one, mul_one] at this
    linarith [pow_le_pow_left₀ hs0 hsa d]

section HaarTVS

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

private lemma finrankEquiv_haar :
    ∃ e : E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ),
      (Measure.map e (volume : Measure E)).IsAddHaarMeasure ∧
      ∀ t : Set E, (Measure.map e (volume : Measure E)) (e '' t) = volume t := by
  let e : E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    LinearEquiv.ofFinrankEq E (Fin (Module.finrank ℝ E) → ℝ) (by simp)
  have Ce : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have Ces : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  let eh : E ≃ₜ (Fin (Module.finrank ℝ E) → ℝ) :=
    { toEquiv := e.toEquiv, continuous_toFun := Ce, continuous_invFun := Ces }
  refine ⟨e, e.toAddEquiv.isAddHaarMeasure_map volume Ce Ces, fun t ↦ ?_⟩
  change (Measure.map eh.toMeasurableEquiv (volume : Measure E)) (e '' t) = volume t
  rw [eh.toMeasurableEquiv.map_apply]
  exact congrArg volume (Set.preimage_image_eq t e.injective)

/-- **Linear pushforward of additive Haar measure.** For any linear automorphism `f : E ≃ₗ[ℝ] E`
of a finite-dimensional real topological vector space `E`,
`volume (f '' s) = |det f| · volume s`. -/
theorem volume_image_linearEquiv (f : E ≃ₗ[ℝ] E) (s : Set E) :
    volume (f '' s) = ENNReal.ofReal |f.toLinearMap.det| * volume s := by
  obtain ⟨e, heH, hmap⟩ := finrankEquiv_haar (E := E)
  let g := (e.toLinearMap.comp f.toLinearMap).comp e.symm.toLinearMap
  have himg : e '' (f '' s) = g '' (e '' s) := by
    ext y; simp only [mem_image]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨e x, ⟨x, hx, rfl⟩, by simp [g, hy]⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, by simpa [g] using hy⟩⟩
  rw [← hmap (f '' s), himg, Measure.addHaar_image_linearMap, hmap s]
  have hg : g.det = f.toLinearMap.det := by
    change ((e.toLinearMap.comp f.toLinearMap).comp e.symm.toLinearMap).det = f.toLinearMap.det
    rw [LinearMap.comp_assoc, LinearMap.det_conj]
  rw [hg]

/-- **Radial scaling of cone volume.** For any additive Haar measure on a finite-dimensional real
topological vector space `E` and `0 ≤ r`, scaling `[0, 1] · Ω` by `r` scales its volume by
`r ^ finrank ℝ E`. -/
theorem volume_coneInterval_zero {r : ℝ} (hr : 0 ≤ r) (Ω : Set E) :
    volume (coneInterval 0 r Ω) =
      ENNReal.ofReal (r ^ Module.finrank ℝ E) * volume (coneInterval 0 1 Ω) := by
  rcases hr.eq_or_lt with rfl | hrpos
  · by_cases hdim : Module.finrank ℝ E = 0
    · have : Subsingleton E := Module.finrank_zero_iff.mp hdim
      simp only [hdim, pow_zero, ENNReal.ofReal_one, one_mul]
      congr 1; ext v; simp only [mem_coneInterval]
      exact ⟨fun ⟨_, _, ω, hω, _⟩ ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, ω, hω, Subsingleton.elim _ _⟩,
        fun ⟨_, _, ω, hω, _⟩ ↦ ⟨0, ⟨le_rfl, le_rfl⟩, ω, hω, Subsingleton.elim _ _⟩⟩
    · rw [zero_pow hdim, ENNReal.ofReal_zero, zero_mul]
      obtain ⟨e, heH, hmap⟩ := finrankEquiv_haar (E := E)
      have : Nonempty (Fin (Module.finrank ℝ E)) := ⟨⟨0, Nat.pos_of_ne_zero hdim⟩⟩
      have h0 : volume ({(0 : E)} : Set E) = 0 := by
        rw [← hmap {(0 : E)}, Set.image_singleton, map_zero]; simp
      refine measure_mono_null (t := {(0 : E)}) ?_ h0
      rintro v ⟨t, ⟨ht0, ht0'⟩, ω, _, rfl⟩; simp [le_antisymm ht0' ht0]
  · let f : E ≃ₗ[ℝ] E := LinearEquiv.smulOfNeZero ℝ E r hrpos.ne'
    have hdet : f.toLinearMap.det = r ^ Module.finrank ℝ E := by
      change (r • (LinearMap.id : E →ₗ[ℝ] E)).det = _
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    have himg : coneInterval 0 r Ω = f '' coneInterval 0 1 Ω := by
      rw [coneInterval_zero_eq_smul hrpos]; rfl
    rw [himg, volume_image_linearEquiv, hdet, abs_of_nonneg (pow_nonneg hrpos.le _)]

private lemma measure_coneRay_levelSet_eq_zero {F : E → ℝ} {d : ℕ} (hd : 0 < d)
    (hF : ∀ (t : ℝ) (v : E), F (t • v) = t ^ d * F v) {Ω : Set E}
    (hΩc : IsCompact Ω) (hΩ : Ω ⊆ levelSet F 1) {a : ℝ} (ha : 0 < a) :
    volume {v ∈ coneRay Ω | F v = a ^ d} = 0 := by
  let N := Module.finrank ℝ E; let V₁ := volume (coneInterval 0 1 Ω)
  have hV₁_lt : V₁ < ⊤ := (isCompact_coneInterval hΩc).measure_lt_top
  have hlim : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (a ^ N - (a - δ) ^ N) * V₁)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun δ : ℝ ↦ a ^ N - (a - δ) ^ N) := by fun_prop
    have h0 : Tendsto (fun δ : ℝ ↦ a ^ N - (a - δ) ^ N) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp h0
    rw [ENNReal.ofReal_zero] at h1
    simpa [zero_mul] using ENNReal.Tendsto.mul_const h1 (Or.inr hV₁_lt.ne)
  have hev : ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
      volume {v ∈ coneRay Ω | F v = a ^ d} ≤ ENNReal.ofReal (a ^ N - (a - δ) ^ N) * V₁ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)] with δ h0 ha'
    rw [mem_Ioi] at h0; rw [mem_Iio] at ha'
    have hsub : {v ∈ coneRay Ω | F v = a ^ d} ⊆ coneInterval 0 a Ω \ coneInterval 0 (a - δ) Ω := by
      rw [coneInterval_sdiff_eq_Ioc hd hF hΩ (by linarith) ha.le]
      rintro v ⟨hv, hFv⟩
      exact ⟨hv, hFv ▸ pow_lt_pow_left₀ (by linarith) (by linarith) hd.ne', hFv ▸ le_rfl⟩
    calc volume {v ∈ coneRay Ω | F v = a ^ d}
        ≤ volume (coneInterval 0 a Ω \ coneInterval 0 (a - δ) Ω) := measure_mono hsub
      _ = ENNReal.ofReal (a ^ N) * V₁ - ENNReal.ofReal ((a - δ) ^ N) * V₁ := by
          rw [measure_sdiff (coneInterval_mono_right (by linarith) Ω)
            (isCompact_coneInterval hΩc).isClosed.nullMeasurableSet
            (isCompact_coneInterval hΩc).measure_lt_top.ne,
            volume_coneInterval_zero (r := a) ha.le,
            volume_coneInterval_zero (r := a - δ) (by linarith)]
      _ = ENNReal.ofReal (a ^ N - (a - δ) ^ N) * V₁ := by
          rw [← ENNReal.sub_mul (fun _ _ ↦ hV₁_lt.ne),
            ← ENNReal.ofReal_sub _ (pow_nonneg (by linarith) _)]
  exact le_antisymm (ge_of_tendsto hlim hev) bot_le

/-- **Exact shell volume identity.** For a homogeneous function `F : E → ℝ` of degree `d ≥ 1`,
compact `Ω ⊆ {F = 1}`, and `0 < ε < 1`, the Haar volume of `{v ∈ coneRay Ω | 1 - ε ≤ F v ≤ 1 + ε}`
is `((1 + ε)^(dim E / d) - (1 - ε)^(dim E / d)) · vol([0, 1] · Ω)`. -/
theorem volume_coneRay_levelSet_Icc {F : E → ℝ} {d : ℕ} (hd : 0 < d)
    (hF : ∀ (t : ℝ) (v : E), F (t • v) = t ^ d * F v) {Ω : Set E}
    (hΩc : IsCompact Ω) (hΩ : Ω ⊆ levelSet F 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    volume {v ∈ coneRay Ω | F v ∈ Set.Icc (1 - ε) (1 + ε)} =
      ENNReal.ofReal (((1 + ε) ^ ((Module.finrank ℝ E : ℝ) / (d : ℝ))) -
        ((1 - ε) ^ ((Module.finrank ℝ E : ℝ) / (d : ℝ)))) *
      volume (coneInterval 0 1 Ω) := by
  set N := Module.finrank ℝ E; set a := (1 - ε) ^ ((d : ℝ)⁻¹); set b := (1 + ε) ^ ((d : ℝ)⁻¹)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by linarith) _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos (by linarith) _
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have had : a ^ d = 1 - ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), inv_mul_cancel₀ hd', Real.rpow_one]
  have hbd : b ^ d = 1 + ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), inv_mul_cancel₀ hd', Real.rpow_one]
  have hunion : {v ∈ coneRay Ω | F v ∈ Set.Icc (1 - ε) (1 + ε)} =
      {v ∈ coneRay Ω | F v = a ^ d} ∪ (coneInterval 0 b Ω \ coneInterval 0 a Ω) := by
    rw [coneInterval_sdiff_eq_Ioc hd hF hΩ ha_pos.le hb_pos.le, had, hbd]
    ext v; simp only [Set.mem_ofPred_eq, mem_union, mem_Icc, mem_Ioc]
    exact ⟨fun ⟨hv, h1, h2⟩ ↦ h1.eq_or_lt.elim (fun h ↦ Or.inl ⟨hv, h.symm⟩)
        (fun h ↦ Or.inr ⟨hv, h, h2⟩),
      fun h ↦ h.elim (fun ⟨hv, h1⟩ ↦ ⟨hv, by linarith, by linarith⟩)
        (fun ⟨hv, h1, h2⟩ ↦ ⟨hv, h1.le, h2⟩)⟩
  have hV₁_lt : volume (coneInterval 0 1 Ω) < ⊤ := (isCompact_coneInterval hΩc).measure_lt_top
  have hunion_vol : volume ({v ∈ coneRay Ω | F v = a ^ d} ∪
      (coneInterval 0 b Ω \ coneInterval 0 a Ω)) =
      volume (coneInterval 0 b Ω \ coneInterval 0 a Ω) :=
    le_antisymm ((measure_union_le _ _).trans
      (by rw [measure_coneRay_levelSet_eq_zero hd hF hΩc hΩ ha_pos, zero_add]))
      (measure_mono subset_union_right)
  rw [hunion, hunion_vol,
    measure_sdiff (coneInterval_mono_right (Real.rpow_le_rpow (by linarith) (by linarith)
      (by positivity)) Ω) (isCompact_coneInterval hΩc).isClosed.nullMeasurableSet
      (isCompact_coneInterval hΩc).measure_lt_top.ne,
    volume_coneInterval_zero (r := b) hb_pos.le, volume_coneInterval_zero (r := a) ha_pos.le,
    ← ENNReal.sub_mul (fun _ _ ↦ hV₁_lt.ne), ← ENNReal.ofReal_sub _ (pow_nonneg ha_pos.le _),
    ← Real.rpow_natCast b N, ← Real.rpow_mul (by linarith), inv_mul_eq_div,
    ← Real.rpow_natCast a N, ← Real.rpow_mul (by linarith), inv_mul_eq_div]

/-- **Borovoi–Rudnick derivative identity.** For a homogeneous function `F : E → ℝ` of degree
`d ≥ 1` and compact `Ω ⊆ {F = 1}`, `vol({v ∈ coneRay Ω | 1 - ε ≤ F v ≤ 1 + ε}) / (2ε) → μ_∞(Ω)`
as `ε → 0+`. -/
theorem tendsto_shell_volume_div_two_mul_batemanHornMeasure {F : E → ℝ} {d : ℕ} (hd : 0 < d)
    (hF : ∀ (t : ℝ) (v : E), F (t • v) = t ^ d * F v) {Ω : Set E}
    (hΩc : IsCompact Ω) (hΩ : Ω ⊆ levelSet F 1) :
    Tendsto
      (fun ε : ℝ ↦ (volume {v ∈ coneRay Ω | F v ∈ Set.Icc (1 - ε) (1 + ε)}).toReal / (2 * ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (batemanHornMeasure d Ω)) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) / (d : ℝ)
  have hderiv : HasDerivAt (fun x : ℝ ↦ x ^ α) α 1 := by
    simpa [Real.one_rpow, mul_one] using Real.hasDerivAt_rpow_const (p := α) (Or.inl one_ne_zero)
  have hslope_pos : Tendsto (fun ε : ℝ ↦ ((1 + ε) ^ α - 1 ^ α) / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds α) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
        (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  have hslope_neg : Tendsto (fun ε : ℝ ↦ (1 ^ α - (1 - ε) ^ α) / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds α) := by
    have hneg : Tendsto (fun ε : ℝ ↦ -ε) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact neg_ne_zero.mpr (ne_of_gt hε))
    refine ((hasDerivAt_iff_tendsto_slope_zero.mp hderiv).comp hneg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Function.comp_apply, smul_eq_mul, show (1 : ℝ) + -ε = 1 - ε by ring]
    field_simp [hε.ne']; ring
  have havg : Tendsto (fun ε : ℝ ↦ ((1 + ε) ^ α - (1 - ε) ^ α) / (2 * ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds α) := by
    have hadd := (hslope_pos.add hslope_neg).div_const 2
    rw [show (α + α) / 2 = α by ring] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε; field_simp [hε.ne']; ring
  rw [batemanHornMeasure_def]
  refine (havg.mul_const (volume (coneInterval 0 1 Ω)).toReal).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with ε hε0 hε1
  rw [mem_Ioi] at hε0; rw [mem_Iio] at hε1
  rw [volume_coneRay_levelSet_Icc hd hF hΩc hΩ hε0 hε1, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.rpow_le_rpow (by linarith) (by linarith)
      (by positivity)))]
  ring

end HaarTVS

private lemma tendsto_integral_rpow_invLogPlus {α : ℝ} (hα : 0 < α) :
    Tendsto
      (fun X : ℝ ↦
        (∫ r in (0 : ℝ)..X, r ^ (α - 1) * invLogPlus r) / (X ^ α / (α * Real.log X)))
      atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]; intro η hη
  set ε : ℝ := min (1 / 4) (η / (4 + 2 * η))
  have hε0 : 0 < ε := by positivity
  have h1mε : 0 < 1 - ε := by linarith [min_le_left (1 / 4 : ℝ) (η / (4 + 2 * η))]
  have hε_bound : (1 - ε)⁻¹ - 1 < η / 2 := by
    have hle : ε ≤ η / (4 + 2 * η) := min_le_right _ _
    have hpos2 : 0 < 1 - η / (4 + 2 * η) := by
      have : η / (4 + 2 * η) < 1 := (div_lt_one (by positivity)).mpr (by linarith); linarith
    have heq : (1 - η / (4 + 2 * η))⁻¹ - 1 = η / (4 + η) := by
      have h42 : (4 : ℝ) + 2 * η ≠ 0 := by linarith
      have h41 : (4 : ℝ) + η ≠ 0 := by linarith
      rw [show (1 : ℝ) - η / (4 + 2 * η) = (4 + η) / (4 + 2 * η) by field_simp [h42]; ring,
        inv_div]; field_simp [h41]; ring
    calc (1 - ε)⁻¹ - 1 ≤ (1 - η / (4 + 2 * η))⁻¹ - 1 := by gcongr
      _ = η / (4 + η) := heq
      _ < η / 2 := div_lt_div_of_pos_left hη (by norm_num) (by linarith)
  have hdec : Tendsto (fun X : ℝ ↦ (1 / 2) * (X ^ (-(α * ε)) * Real.log X)) atTop (nhds 0) := by
    rw [← mul_zero (1 / 2 : ℝ)]
    refine (((isLittleO_log_rpow_atTop (show 0 < α * ε by positivity)).tendsto_div_nhds_zero).congr'
      ?_).const_mul _
    filter_upwards [eventually_gt_atTop 0] with X hX; rw [Real.rpow_neg hX.le, div_eq_inv_mul]
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp <|
    ((tendsto_rpow_atTop h1mε).eventually_gt_atTop (Real.exp 2)).and <|
    (eventually_gt_atTop 1).and <|
    ((tendsto_rpow_neg_atTop (show 0 < α * ε by positivity)).eventually (gt_mem_nhds hη)).and
    (hdec.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 2)))
  refine ⟨M, fun X hXM ↦ ?_⟩
  obtain ⟨hY_exp, hX1, hpow_lt, hlog_lt⟩ := hM X hXM
  set Y := X ^ (1 - ε)
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by positivity
  have hYX : Y ≤ X := by
    simpa [Y, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith : 1 - ε ≤ 1)
  have hlogX : 0 < Real.log X := Real.log_pos hX1
  have hdenom_pos : 0 < X ^ α / (α * Real.log X) := by positivity
  have hint_rpow : ∀ a b : ℝ, IntervalIntegrable (fun r : ℝ ↦ r ^ (α - 1)) volume a b :=
    fun _ _ ↦ intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_prod : ∀ a b : ℝ,
      IntervalIntegrable (fun r : ℝ ↦ r ^ (α - 1) * invLogPlus r) volume a b := fun a b ↦ by
    have hdom := (hint_rpow a b).norm.mul_const (1 / 2)
    have hmeas : Measurable (fun r : ℝ ↦ r ^ (α - 1) * invLogPlus r) :=
      (measurable_id.pow_const (α - 1)).mul measurable_invLogPlus
    have hpt : ∀ r : ℝ, ‖r ^ (α - 1) * invLogPlus r‖ ≤ ‖r ^ (α - 1)‖ * (1 / 2) := fun r ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (by rw [abs_of_nonneg (invLogPlus_nonneg r)]; exact invLogPlus_le_half r) (abs_nonneg _)
    exact ⟨hdom.1.mono' hmeas.aestronglyMeasurable (ae_of_all _ hpt),
      hdom.2.mono' hmeas.aestronglyMeasurable (ae_of_all _ hpt)⟩
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hint_prod 0 Y) (hint_prod Y X)).symm
  have hI0Y_nonneg : 0 ≤ ∫ r in (0 : ℝ)..Y, r ^ (α - 1) * invLogPlus r :=
    intervalIntegral.integral_nonneg hY0.le fun r hr ↦
      mul_nonneg (Real.rpow_nonneg hr.1 _) (invLogPlus_nonneg r)
  have hI0Y_upper : (∫ r in (0 : ℝ)..Y, r ^ (α - 1) * invLogPlus r) ≤ (1 / 2) * (Y ^ α / α) :=
    (intervalIntegral.integral_mono_on hY0.le (hint_prod 0 Y) ((hint_rpow 0 Y).mul_const _)
      fun r hr ↦ mul_le_mul_of_nonneg_left (invLogPlus_le_half r)
        (Real.rpow_nonneg hr.1 _)).trans_eq <| by
      rw [intervalIntegral.integral_mul_const,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1)), sub_add_cancel,
        Real.zero_rpow hα.ne', sub_zero, mul_comm]
  have h2log : ∀ r ∈ Set.Icc Y X, 0 < r ∧ 2 ≤ Real.log r := fun r hr ↦ by
    have hlt := Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le hY_exp hr.1)
    rw [Real.log_exp] at hlt; exact ⟨lt_of_lt_of_le hY0 hr.1, hlt.le⟩
  have hIYX_lower :
      (X ^ α - Y ^ α) / α * (Real.log X)⁻¹ ≤ ∫ r in Y..X, r ^ (α - 1) * invLogPlus r := by
    rw [show (X ^ α - Y ^ α) / α * (Real.log X)⁻¹ = ∫ r in Y..X, r ^ (α - 1) * (Real.log X)⁻¹ by
      rw [intervalIntegral.integral_mul_const,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1)), sub_add_cancel]]
    exact intervalIntegral.integral_mono_on hYX ((hint_rpow Y X).mul_const _) (hint_prod Y X)
      fun r hr ↦ by
        obtain ⟨hr0, h2⟩ := h2log r hr
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr0.le _)
        simp only [invLogPlus, hr0, ↓reduceIte, max_eq_right h2]
        exact inv_anti₀ (by linarith) (Real.log_le_log hr0 hr.2)
  have hIYX_upper : (∫ r in Y..X, r ^ (α - 1) * invLogPlus r) ≤
      (X ^ α - Y ^ α) / α * ((1 - ε) * Real.log X)⁻¹ :=
    (intervalIntegral.integral_mono_on hYX (hint_prod Y X)
      ((hint_rpow Y X).mul_const ((1 - ε) * Real.log X)⁻¹) fun r hr ↦ by
        obtain ⟨hr0, h2⟩ := h2log r hr
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr0.le _)
        simp only [invLogPlus, hr0, ↓reduceIte, max_eq_right h2]
        exact inv_anti₀ (by positivity)
          ((Real.log_rpow hX0 (y := 1 - ε)).symm ▸ Real.log_le_log hY0 hr.1)).trans_eq <| by
      rw [intervalIntegral.integral_mul_const,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1)), sub_add_cancel]
  have hYX_ratio : Y ^ α / X ^ α = X ^ (-(α * ε)) := by
    rw [show Y ^ α = X ^ ((1 - ε) * α) from (Real.rpow_mul hX0.le (1 - ε) α).symm,
      ← Real.rpow_sub hX0]; congr 1; ring
  have hXα_pos : 0 < X ^ α := Real.rpow_pos_of_pos hX0 α
  have hlow : 1 - X ^ (-(α * ε)) ≤
      (∫ r in (0 : ℝ)..X, r ^ (α - 1) * invLogPlus r) / (X ^ α / (α * Real.log X)) := by
    rw [le_div_iff₀ hdenom_pos, hsplit]
    have : (1 - X ^ (-(α * ε))) * (X ^ α / (α * Real.log X)) =
        (X ^ α - Y ^ α) / α * (Real.log X)⁻¹ := by
      rw [← hYX_ratio]; field_simp [hXα_pos.ne', hα.ne', hlogX.ne']
    linarith
  have hup : (∫ r in (0 : ℝ)..X, r ^ (α - 1) * invLogPlus r) / (X ^ α / (α * Real.log X)) ≤
      (1 / 2) * (X ^ (-(α * ε)) * Real.log X) + (1 - ε)⁻¹ := by
    rw [div_le_iff₀ hdenom_pos, hsplit]
    have h1 : (1 / 2) * (Y ^ α / α) =
        ((1 / 2) * (X ^ (-(α * ε)) * Real.log X)) * (X ^ α / (α * Real.log X)) := by
      rw [← hYX_ratio]; field_simp [hXα_pos.ne', hα.ne', hlogX.ne']
    have h2 : (X ^ α - Y ^ α) / α * ((1 - ε) * Real.log X)⁻¹ ≤
        (1 - ε)⁻¹ * (X ^ α / (α * Real.log X)) := by
      have hYα : 0 ≤ Y ^ α := Real.rpow_nonneg hY0.le α
      calc (X ^ α - Y ^ α) / α * ((1 - ε) * Real.log X)⁻¹
          ≤ X ^ α / α * ((1 - ε) * Real.log X)⁻¹ :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hα.le)
              (by positivity)
        _ = (1 - ε)⁻¹ * (X ^ α / (α * Real.log X)) := by
            field_simp [h1mε.ne', hα.ne', hlogX.ne']
    linarith
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Co-area radial integration on cones.** For a continuous homogeneous function
`F : E → ℝ` of degree `d ≥ 1` on a finite-dimensional real topological vector space `E` with
additive Haar measure `volume`, and any compact `Ω ⊆ {F = 1}` with `0 < batemanHornMeasure d Ω`,
`∫_{x ∈ [0, T] · Ω} (log⁺ F(x))⁻¹ dx ~ μ_∞(Ω) · T^(dim E) / (dim E · log T)` as `T → ∞`. -/
theorem tendsto_coneInterval_integral_invLogPlus
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure]
    {F : E → ℝ} (hFc : Continuous F) {d : ℕ} (hd : 0 < d)
    (hF : ∀ (t : ℝ) (v : E), F (t • v) = t ^ d * F v)
    {Ω : Set E} (hΩc : IsCompact Ω) (hΩ : Ω ⊆ levelSet F 1)
    (hμpos : 0 < batemanHornMeasure d Ω) :
    Tendsto
      (fun T : ℝ ↦
        (∫ x in coneInterval 0 T Ω, invLogPlus (F x)) /
          (batemanHornMeasure d Ω *
            (T ^ Module.finrank ℝ E / ((Module.finrank ℝ E : ℝ) * Real.log T))))
      atTop (nhds 1) := by
  set N := Module.finrank ℝ E; set α : ℝ := (N : ℝ) / (d : ℝ); set μΩ : ℝ := batemanHornMeasure d Ω
  have hNpos : 0 < N := by
    by_contra hN0
    have : μΩ = 0 := by simp [μΩ, batemanHornMeasure_def, N, Nat.eq_zero_of_not_pos hN0]
    linarith
  have hαpos : 0 < α := by positivity
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hV₁_lt : volume (coneInterval 0 1 Ω) < ⊤ := (isCompact_coneInterval hΩc).measure_lt_top
  have hmap_eq : ∀ T : ℝ, 0 < T →
      Measure.map F (volume.restrict (coneInterval 0 T Ω)) =
        (volume.restrict (Set.Ioc 0 (T ^ d))).withDensity
          (fun r ↦ ENNReal.ofReal (μΩ * r ^ (α - 1))) := by
    intro T hT
    set νT : Measure ℝ := Measure.map F (volume.restrict (coneInterval 0 T Ω))
    set ρT : Measure ℝ := (volume.restrict (Set.Ioc 0 (T ^ d))).withDensity
      (fun r ↦ ENNReal.ofReal (μΩ * r ^ (α - 1)))
    have : IsFiniteMeasure (volume.restrict (coneInterval 0 T Ω)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_coneInterval hΩc).measure_lt_top⟩
    have : IsFiniteMeasure νT := Measure.isFiniteMeasure_map _ _
    have hρT_Iic : ∀ s : ℝ, ρT (Set.Iic s) =
        if s ≤ 0 then 0
        else ENNReal.ofReal ((min s (T ^ d)) ^ α) * volume (coneInterval 0 1 Ω) := by
      intro s
      rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        Set.inter_comm]
      by_cases hs0 : s ≤ 0
      · simp only [hs0, ↓reduceIte]
        rw [show Set.Ioc 0 (T ^ d) ∩ Set.Iic s = ∅ by
          ext r; simp only [mem_inter_iff, mem_Ioc, mem_Iic, mem_empty_iff_false, iff_false]
          rintro ⟨⟨hr0, _⟩, hrs⟩; linarith, setLIntegral_empty]
      · simp only [hs0, ↓reduceIte]
        set c := min s (T ^ d); have hc0 : 0 < c := lt_min (not_le.mp hs0) (pow_pos hT d)
        rw [show Set.Ioc 0 (T ^ d) ∩ Set.Iic s = Set.Ioc 0 c by
          ext r; simp [c, and_assoc, le_min_iff, and_comm]]
        have hint : IntegrableOn (fun r : ℝ ↦ μΩ * r ^ (α - 1)) (Set.Ioc 0 c) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hc0.le).mp <|
            (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul μΩ
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
            mul_nonneg hμpos.le (Real.rpow_nonneg hr.1.le _)),
          ← intervalIntegral.integral_of_le hc0.le, intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1)), sub_add_cancel,
          Real.zero_rpow hαpos.ne', sub_zero,
          show μΩ * (c ^ α / α) = c ^ α * (volume (coneInterval 0 1 Ω)).toReal by
            change ((N : ℝ) / (d : ℝ)) * (volume (coneInterval 0 1 Ω)).toReal * (c ^ α / α) = _
            simp only [α]; field_simp [hN', hd'],
          ENNReal.ofReal_mul (Real.rpow_nonneg hc0.le _), ENNReal.ofReal_toReal hV₁_lt.ne]
    have : IsFiniteMeasure ρT := ⟨by
      have htop : ρT Set.univ = ρT (Set.Iic (T ^ d)) := by
        rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ measurableSet_Iic,
          Measure.restrict_univ, Measure.restrict_restrict measurableSet_Iic,
          Set.inter_eq_right.mpr fun r (hr : r ∈ Set.Ioc 0 (T ^ d)) ↦ hr.2]
      have hTd_not : ¬ (T ^ d ≤ 0) := not_le.mpr (pow_pos hT d)
      rw [htop, hρT_Iic]; simp only [hTd_not, ↓reduceIte]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV₁_lt⟩
    refine Measure.ext_of_Iic νT ρT fun s ↦ ?_
    rw [hρT_Iic s, Measure.map_apply hFc.measurable measurableSet_Iic,
      Measure.restrict_apply (hFc.measurable measurableSet_Iic)]
    by_cases hs0 : s ≤ 0
    · simp only [hs0, ↓reduceIte]
      refine measure_mono_null (t := coneInterval 0 0 Ω) ?_
        (by rw [volume_coneInterval_zero le_rfl, zero_pow hNpos.ne', ENNReal.ofReal_zero, zero_mul])
      rintro x ⟨hxF, ⟨t, ⟨ht0, _⟩, ω, hω, rfl⟩⟩
      have ht0' : t = 0 := by
        by_contra hne
        have hpos : 0 < t ^ d := pow_pos (lt_of_le_of_ne ht0 (Ne.symm hne)) d
        have : F (t • ω) ≤ s := hxF; rw [hF, hΩ hω, mul_one] at this; linarith
      exact ⟨0, ⟨le_rfl, le_rfl⟩, ω, hω, by simp [ht0']⟩
    · simp only [hs0, ↓reduceIte]
      set c := min s (T ^ d); have hc0 : 0 < c := lt_min (not_le.mp hs0) (pow_pos hT d)
      set r := c ^ ((d : ℝ)⁻¹); have hr0 : 0 < r := Real.rpow_pos_of_pos hc0 _
      have hrT : r ≤ T := (Real.rpow_le_rpow hc0.le (min_le_right _ _) (by positivity)).trans_eq <|
        by rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le, mul_inv_cancel₀ hd', Real.rpow_one]
      have hrd : r ^ d = c := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le, inv_mul_cancel₀ hd', Real.rpow_one]
      have hset : F ⁻¹' Set.Iic s ∩ coneInterval 0 T Ω = coneInterval 0 r Ω := by
        ext x; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_coneInterval, mem_Icc]
        constructor
        · rintro ⟨hxF, ⟨t, ⟨ht0, htT⟩, ω, hω, rfl⟩⟩
          have htc : t ^ d ≤ c :=
            le_min (by rwa [hF, hΩ hω, mul_one] at hxF) (pow_le_pow_left₀ ht0 htT d)
          have htr : t ≤ r := by
            by_contra hgt; linarith [pow_lt_pow_left₀ (not_le.mp hgt) hr0.le hd.ne']
          exact ⟨t, ⟨ht0, htr⟩, ω, hω, rfl⟩
        · rintro ⟨t, ⟨ht0, htr⟩, ω, hω, rfl⟩
          have hFt : F (t • ω) ≤ s := by
            rw [hF, hΩ hω, mul_one]
            exact (pow_le_pow_left₀ ht0 htr d).trans (hrd.le.trans (min_le_left _ _))
          exact ⟨hFt, t, ⟨ht0, htr.trans hrT⟩, ω, hω, rfl⟩
      rw [hset, volume_coneInterval_zero hr0.le, ← Real.rpow_natCast r N,
        ← Real.rpow_mul hc0.le, inv_mul_eq_div]
  have hint_eq : ∀ T : ℝ, 0 < T →
      (∫ x in coneInterval 0 T Ω, invLogPlus (F x)) =
        μΩ * ∫ r in (0 : ℝ)..(T ^ d), r ^ (α - 1) * invLogPlus r := fun T hT ↦ by
    have hf_meas : Measurable (fun r : ℝ ↦ ENNReal.ofReal (μΩ * r ^ (α - 1))) :=
      (measurable_const.mul (measurable_id.pow_const (α - 1))).ennreal_ofReal
    rw [(MeasureTheory.integral_map hFc.measurable.aemeasurable
        measurable_invLogPlus.aestronglyMeasurable).symm,
      hmap_eq T hT,
      integral_withDensity_eq_integral_toReal_smul hf_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
        rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg hμpos.le (Real.rpow_nonneg hr.1.le _)),
          mul_assoc],
      integral_const_mul, ← intervalIntegral.integral_of_le (pow_pos hT d).le]
  refine ((tendsto_integral_rpow_invLogPlus hαpos).comp (tendsto_pow_atTop hd.ne')).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with T hT1
  have hT0 : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos hT1
  simp only [Function.comp_apply]
  rw [hint_eq T hT0,
    show (T ^ d) ^ α = T ^ N by
      rw [← Real.rpow_natCast T d, ← Real.rpow_mul hT0.le,
        show (d : ℝ) * α = (N : ℝ) by simp only [α]; field_simp [hd'], Real.rpow_natCast],
    show α * Real.log (T ^ d) = (N : ℝ) * Real.log T by
      rw [Real.log_pow]; simp only [α]; field_simp [hd']]
  field_simp [hμpos.ne', hN', hlogT.ne']

end ConeMeasure

/-! ### 2. Canonical Matrix Submodules, Orbits, Local Densities, and Level Counts -/

section MatrixSpaces

/-- Coordinate linear equivalence `Matrix (Fin n) (Fin n) R ≃ₗ[R] (Fin n × Fin n → R)`. -/
def matCoordEquiv (n : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin n) (Fin n) R ≃ₗ[R] (Fin n × Fin n → R) where
  toFun A p := A p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun b := Matrix.of fun i j ↦ b (i, j)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem matCoordEquiv_apply {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (p : Fin n × Fin n) :
    matCoordEquiv n R A p = A p.1 p.2 := rfl

@[simp] theorem matCoordEquiv_symm_apply {n : ℕ} {R : Type*} [CommRing R]
    (b : Fin n × Fin n → R) (i j : Fin n) :
    (matCoordEquiv n R).symm b i j = b (i, j) := rfl

/-- Canonical Euclidean coordinate Lebesgue measure on `Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def matVolume (n : ℕ) : Measure (Matrix (Fin n) (Fin n) ℝ) :=
  Measure.map (matCoordEquiv n ℝ).symm volume

/-- Definitional unfolding of `Dynamics.matVolume`. -/
theorem matVolume_def (n : ℕ) :
    matVolume n = Measure.map (matCoordEquiv n ℝ).symm volume := rfl

/-- `MeasureSpace` instance on `Matrix (Fin n) (Fin n) ℝ` given by `Dynamics.matVolume`. -/
noncomputable instance instMeasureSpaceMatrixReal (n : ℕ) :
    MeasureSpace (Matrix (Fin n) (Fin n) ℝ) where
  toMeasurableSpace := inferInstance
  volume := matVolume n

instance instIsAddHaarMeasureMatrixReal (n : ℕ) :
    (volume : Measure (Matrix (Fin n) (Fin n) ℝ)).IsAddHaarMeasure :=
  (matCoordEquiv n ℝ).symm.isAddHaarMeasure_map volume
    (LinearMap.continuous_of_finiteDimensional _) (LinearMap.continuous_of_finiteDimensional _)

/-- The submodule of alternating (skew-symmetric with zero diagonal) `2n × 2n` matrices. -/
def SkewSubmodule (n : ℕ) (R : Type*) [CommRing R] :
    Submodule R (Matrix (Fin (2 * n)) (Fin (2 * n)) R) where
  carrier := {A | Aᵀ = -A ∧ ∀ i, A i i = 0}
  add_mem' {A B} hA hB :=
    ⟨by rw [Matrix.transpose_add, hA.1, hB.1, neg_add], fun i ↦ by simp [hA.2 i, hB.2 i]⟩
  zero_mem' := ⟨by simp, fun _ ↦ rfl⟩
  smul_mem' c {A} hA :=
    ⟨by rw [Matrix.transpose_smul, hA.1, smul_neg], fun i ↦ by simp [hA.2 i]⟩

/-- Membership characterization for `Dynamics.SkewSubmodule`. -/
@[simp] theorem mem_skewSubmodule_iff {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) R} :
    A ∈ SkewSubmodule n R ↔ Aᵀ = -A ∧ ∀ i, A i i = 0 := Iff.rfl

/-- Strict-upper coordinate linear equivalence for `Dynamics.SkewSubmodule`. -/
def skewCoordEquiv (n : ℕ) (R : Type*) [CommRing R] :
    SkewSubmodule n R ≃ₗ[R] ({p : Fin (2 * n) × Fin (2 * n) // p.1 < p.2} → R) where
  toFun A p := A.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun b :=
    ⟨Matrix.ofStrictUpper b, Matrix.transpose_ofStrictUpper b, Matrix.ofStrictUpper_apply_diag b⟩
  left_inv A := Subtype.ext <|
    Matrix.ext_of_lt_of_transpose_eq_neg (Matrix.transpose_ofStrictUpper _) A.2.1
      (Matrix.ofStrictUpper_apply_diag _) A.2.2
      fun r s hrs ↦ Matrix.ofStrictUpper_apply_of_lt (fun p ↦ A.1 p.1.1 p.1.2) ⟨(r, s), hrs⟩
  right_inv b := funext (Matrix.ofStrictUpper_apply_of_lt b)

@[simp] theorem skewCoordEquiv_apply {n : ℕ} {R : Type*} [CommRing R]
    (A : SkewSubmodule n R) (p : {p : Fin (2 * n) × Fin (2 * n) // p.1 < p.2}) :
    skewCoordEquiv n R A p = A.1 p.1.1 p.1.2 := rfl

@[simp] theorem skewCoordEquiv_symm_coe {n : ℕ} {R : Type*} [CommRing R]
    (b : {p : Fin (2 * n) × Fin (2 * n) // p.1 < p.2} → R) :
    ((skewCoordEquiv n R).symm b).1 = Matrix.ofStrictUpper b := rfl

/-- Canonical Euclidean coordinate Lebesgue measure on `SkewSubmodule n ℝ`. -/
noncomputable def skewVolume (n : ℕ) : Measure (SkewSubmodule n ℝ) :=
  Measure.map (skewCoordEquiv n ℝ).symm volume

/-- Definitional unfolding of `Dynamics.skewVolume`. -/
theorem skewVolume_def (n : ℕ) :
    skewVolume n = Measure.map (skewCoordEquiv n ℝ).symm volume := rfl

/-- `MeasureSpace` instance on `SkewSubmodule n ℝ` given by `Dynamics.skewVolume`. -/
noncomputable instance instMeasureSpaceSkewSubmodule (n : ℕ) :
    MeasureSpace (SkewSubmodule n ℝ) where
  toMeasurableSpace := Subtype.instMeasurableSpace
  volume := skewVolume n

instance instIsAddHaarMeasureSkewSubmodule (n : ℕ) :
    (volume : Measure (SkewSubmodule n ℝ)).IsAddHaarMeasure :=
  (skewCoordEquiv n ℝ).symm.isAddHaarMeasure_map volume
    (LinearMap.continuous_of_finiteDimensional _) (LinearMap.continuous_of_finiteDimensional _)

/-- Casting an integral alternating `2n × 2n` matrix to `SkewSubmodule n ℝ`. -/
def skewIntCast {n : ℕ} (A : SkewSubmodule n ℤ) : SkewSubmodule n ℝ :=
  ⟨A.1.map (Int.castRingHom ℝ), ⟨by
      ext i j
      simpa [Matrix.transpose_apply, Matrix.map_apply] using
        congrArg (Int.castRingHom ℝ) (congrFun (congrFun A.2.1 i) j),
    fun i ↦ by simp [A.2.2 i]⟩⟩

/-- The underlying real matrix of `Dynamics.skewIntCast A`. -/
@[simp] theorem coe_skewIntCast {n : ℕ} (A : SkewSubmodule n ℤ) :
    (skewIntCast A).1 = A.1.map (Int.castRingHom ℝ) := rfl

/-- The submodule of symmetric `n × n` matrices over a commutative ring `R`. -/
def SymSubmodule (n : ℕ) (R : Type*) [CommRing R] :
    Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {A | A.IsSymm}
  add_mem' {A B} hA hB := hA.add hB
  zero_mem' := Matrix.isSymm_zero
  smul_mem' c {A} hA := by change (c • A)ᵀ = c • A; rw [Matrix.transpose_smul, hA.eq]

/-- Membership characterization for `Dynamics.SymSubmodule`. -/
@[simp] theorem mem_symSubmodule_iff {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} : A ∈ SymSubmodule n R ↔ A.IsSymm := Iff.rfl

/-- Upper-triangular coordinate linear equivalence for `Dynamics.SymSubmodule`. -/
def symCoordEquiv (n : ℕ) (R : Type*) [CommRing R] :
    SymSubmodule n R ≃ₗ[R] ({p : Fin n × Fin n // p.1 ≤ p.2} → R) where
  toFun A p := A.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun b :=
    ⟨Matrix.of fun i j ↦ if h : i ≤ j then b ⟨(i, j), h⟩ else b ⟨(j, i), le_of_not_ge h⟩, by
      ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij.le, not_le_of_gt hij]
      · simp
      · simp [hji.le, not_le_of_gt hji]⟩
  left_inv A := Subtype.ext <| Matrix.ext fun i j ↦ by
    change (if h : i ≤ j then A.1 i j else A.1 j i) = A.1 i j
    by_cases h : i ≤ j
    · simp [h]
    · simp only [h, ↓reduceDIte]; exact (A.2.apply j i).symm
  right_inv b := funext fun p ↦ by
    change (if h : p.1.1 ≤ p.1.2 then b ⟨(p.1.1, p.1.2), h⟩ else _) = b p; simp [p.2]

@[simp] theorem symCoordEquiv_apply {n : ℕ} {R : Type*} [CommRing R]
    (A : SymSubmodule n R) (p : {p : Fin n × Fin n // p.1 ≤ p.2}) :
    symCoordEquiv n R A p = A.1 p.1.1 p.1.2 := rfl

@[simp] theorem symCoordEquiv_symm_apply {n : ℕ} {R : Type*} [CommRing R]
    (b : {p : Fin n × Fin n // p.1 ≤ p.2} → R) (i j : Fin n) :
    ((symCoordEquiv n R).symm b).1 i j =
      if h : i ≤ j then b ⟨(i, j), h⟩ else b ⟨(j, i), le_of_not_ge h⟩ := rfl

/-- Canonical Euclidean coordinate Lebesgue measure on `SymSubmodule n ℝ`. -/
noncomputable def symVolume (n : ℕ) : Measure (SymSubmodule n ℝ) :=
  Measure.map (symCoordEquiv n ℝ).symm volume

/-- Definitional unfolding of `Dynamics.symVolume`. -/
theorem symVolume_def (n : ℕ) :
    symVolume n = Measure.map (symCoordEquiv n ℝ).symm volume := rfl

/-- `MeasureSpace` instance on `SymSubmodule n ℝ` given by `Dynamics.symVolume`. -/
noncomputable instance instMeasureSpaceSymSubmodule (n : ℕ) :
    MeasureSpace (SymSubmodule n ℝ) where
  toMeasurableSpace := Subtype.instMeasurableSpace
  volume := symVolume n

instance instIsAddHaarMeasureSymSubmodule (n : ℕ) :
    (volume : Measure (SymSubmodule n ℝ)).IsAddHaarMeasure :=
  (symCoordEquiv n ℝ).symm.isAddHaarMeasure_map volume
    (LinearMap.continuous_of_finiteDimensional _) (LinearMap.continuous_of_finiteDimensional _)

/-- Casting an integral symmetric `n × n` matrix to `SymSubmodule n ℝ`. -/
def symIntCast {n : ℕ} (A : SymSubmodule n ℤ) : SymSubmodule n ℝ :=
  ⟨A.1.map (Int.castRingHom ℝ), by
    ext i j; simpa only [Matrix.transpose_apply, Matrix.map_apply] using
      congrArg (Int.castRingHom ℝ) (A.2.apply i j)⟩

/-- The underlying real matrix of `Dynamics.symIntCast A`. -/
@[simp] theorem coe_symIntCast {n : ℕ} (A : SymSubmodule n ℤ) :
    (symIntCast A).1 = A.1.map (Int.castRingHom ℝ) := rfl

/-- Every real symmetric matrix is Hermitian (`Aᴴ = A`). -/
theorem isHermitian_of_isSymm_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by
  ext i j; simpa [Matrix.conjTranspose_apply] using hA.apply i j

/-- The real inertia signature `(p, q)` (positive and negative eigenvalue counts) of a real
symmetric `n × n` matrix `A`. -/
noncomputable def symSignature {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) : ℕ × ℕ :=
  ((Finset.univ.filter fun i ↦ 0 < (isHermitian_of_isSymm_real hA).eigenvalues i).card,
    (Finset.univ.filter fun i ↦ (isHermitian_of_isSymm_real hA).eigenvalues i < 0).card)

/-- Definitional unfolding of `Dynamics.symSignature`. -/
theorem symSignature_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) :
    symSignature A hA =
      ((Finset.univ.filter fun i ↦ 0 < (isHermitian_of_isSymm_real hA).eigenvalues i).card,
        (Finset.univ.filter fun i ↦ (isHermitian_of_isSymm_real hA).eigenvalues i < 0).card) := rfl

/-- The `SL_n(ℝ)`-orbit `𝒪_{p, q} ⊆ Sym_n(ℝ)` of determinant-`1` real symmetric matrices with
signature `(p, q)`. -/
def symOrbit (n p q : ℕ) : Set (SymSubmodule n ℝ) :=
  {A | A.1.det = 1 ∧ symSignature A.1 (mem_symSubmodule_iff.mp A.2) = (p, q)}

/-- Membership characterization for `Dynamics.symOrbit`. -/
@[simp] theorem mem_symOrbit_iff {n p q : ℕ} {A : SymSubmodule n ℝ} :
    A ∈ symOrbit n p q ↔
      A.1.det = 1 ∧ symSignature A.1 (mem_symSubmodule_iff.mp A.2) = (p, q) := Iff.rfl

/-- The `SL_n(ℝ)`-orbit `𝒪⁻_{p, q} ⊆ Sym_n(ℝ)` of determinant-`-1` real symmetric matrices with
signature `(p, q)`. -/
def symNegOrbit (n p q : ℕ) : Set (SymSubmodule n ℝ) :=
  {A | A.1.det = -1 ∧ symSignature A.1 (mem_symSubmodule_iff.mp A.2) = (p, q)}

/-- Membership characterization for `Dynamics.symNegOrbit`. -/
@[simp] theorem mem_symNegOrbit_iff {n p q : ℕ} {A : SymSubmodule n ℝ} :
    A ∈ symNegOrbit n p q ↔
      A.1.det = -1 ∧ symSignature A.1 (mem_symSubmodule_iff.mp A.2) = (p, q) := Iff.rfl

/-- The `q`-adic Hardy–Littlewood local density for `{X ∈ Mat_n : det X = m}`. -/
noncomputable def detLocalDensity (n q m : ℕ) : ℝ :=
  Filter.limUnder atTop fun k : ℕ ↦
    (Nat.card {X : Matrix (Fin n) (Fin n) (ZMod (q ^ k)) // X.det = (m : ZMod (q ^ k))} : ℝ) /
      ((q : ℝ) ^ (k * (n ^ 2 - 1)))

/-- Definitional unfolding of `Dynamics.detLocalDensity`. -/
theorem detLocalDensity_def (n q m : ℕ) :
    detLocalDensity n q m =
      Filter.limUnder atTop fun k : ℕ ↦
        (Nat.card {X : Matrix (Fin n) (Fin n) (ZMod (q ^ k)) //
          X.det = (m : ZMod (q ^ k))} : ℝ) / ((q : ℝ) ^ (k * (n ^ 2 - 1))) := rfl

/-- The Hardy–Littlewood singular series `𝔖_m = ∏_q σ_q(m)` for `{X ∈ Mat_n : det X = m}`. -/
noncomputable def detSingularSeries (n m : ℕ) : ℝ :=
  ∏' q : Nat.Primes, detLocalDensity n q m

/-- Definitional unfolding of `Dynamics.detSingularSeries`. -/
theorem detSingularSeries_def (n m : ℕ) :
    detSingularSeries n m = ∏' q : Nat.Primes, detLocalDensity n q m := rfl

/-- The `q`-adic Hardy–Littlewood local density for `{X ∈ Skew_{2n} : Pf(X) = m}`. -/
noncomputable def pfaffianLocalDensity (n q m : ℕ) : ℝ :=
  Filter.limUnder atTop fun k : ℕ ↦
    (Nat.card {X : SkewSubmodule n (ZMod (q ^ k)) // X.1.pfaffian = (m : ZMod (q ^ k))} : ℝ) /
      ((q : ℝ) ^ (k * (2 * n ^ 2 - n - 1)))

/-- Definitional unfolding of `Dynamics.pfaffianLocalDensity`. -/
theorem pfaffianLocalDensity_def (n q m : ℕ) :
    pfaffianLocalDensity n q m =
      Filter.limUnder atTop fun k : ℕ ↦
        (Nat.card {X : SkewSubmodule n (ZMod (q ^ k)) //
          X.1.pfaffian = (m : ZMod (q ^ k))} : ℝ) / ((q : ℝ) ^ (k * (2 * n ^ 2 - n - 1))) := rfl

/-- The Hardy–Littlewood singular series `𝔖_m = ∏_q σ_q(m)` for `{X ∈ Skew_{2n} : Pf(X) = m}`. -/
noncomputable def pfaffianSingularSeries (n m : ℕ) : ℝ :=
  ∏' q : Nat.Primes, pfaffianLocalDensity n q m

/-- Definitional unfolding of `Dynamics.pfaffianSingularSeries`. -/
theorem pfaffianSingularSeries_def (n m : ℕ) :
    pfaffianSingularSeries n m = ∏' q : Nat.Primes, pfaffianLocalDensity n q m := rfl

/-- Count of integral `n × n` matrices with `det A = m` inside `[0, m^(1/n)] · Ω`. -/
noncomputable def detLevelCount (n m : ℕ) (Ω : Set (Matrix (Fin n) (Fin n) ℝ)) : ℕ :=
  Set.ncard {A : Matrix (Fin n) (Fin n) ℤ |
    A.det = (m : ℤ) ∧ A.map (Int.castRingHom ℝ) ∈ coneInterval 0 ((m : ℝ) ^ ((n : ℝ)⁻¹)) Ω}

/-- Definitional unfolding of `Dynamics.detLevelCount`. -/
theorem detLevelCount_def (n m : ℕ) (Ω : Set (Matrix (Fin n) (Fin n) ℝ)) :
    detLevelCount n m Ω = Set.ncard {A : Matrix (Fin n) (Fin n) ℤ |
      A.det = (m : ℤ) ∧
        A.map (Int.castRingHom ℝ) ∈ coneInterval 0 ((m : ℝ) ^ ((n : ℝ)⁻¹)) Ω} := rfl

/-- Count of integral `n × n` matrices with `det A = -m` inside `[0, m^(1/n)] · Ω`. -/
noncomputable def detNegLevelCount (n m : ℕ) (Ω : Set (Matrix (Fin n) (Fin n) ℝ)) : ℕ :=
  Set.ncard {A : Matrix (Fin n) (Fin n) ℤ |
    A.det = -(m : ℤ) ∧ A.map (Int.castRingHom ℝ) ∈ coneInterval 0 ((m : ℝ) ^ ((n : ℝ)⁻¹)) Ω}

/-- Definitional unfolding of `Dynamics.detNegLevelCount`. -/
theorem detNegLevelCount_def (n m : ℕ) (Ω : Set (Matrix (Fin n) (Fin n) ℝ)) :
    detNegLevelCount n m Ω = Set.ncard {A : Matrix (Fin n) (Fin n) ℤ |
      A.det = -(m : ℤ) ∧
        A.map (Int.castRingHom ℝ) ∈ coneInterval 0 ((m : ℝ) ^ ((n : ℝ)⁻¹)) Ω} := rfl

/-- Count of integral alternating `2n × 2n` matrices with `Pf(A) = m` in `[0, m^(1/n)] · Ω`. -/
noncomputable def pfaffianLevelCount (n m : ℕ) (Ω : Set (SkewSubmodule n ℝ)) : ℕ :=
  Set.ncard {A : SkewSubmodule n ℤ |
    A.1.pfaffian = (m : ℤ) ∧ skewIntCast A ∈ coneInterval 0 ((m : ℝ) ^ ((n : ℝ)⁻¹)) Ω}

/-- Definitional unfolding of `Dynamics.pfaffianLevelCount`. -/
theorem pfaffianLevelCount_def (n m : ℕ) (Ω : Set (SkewSubmodule n ℝ)) :
    pfaffianLevelCount n m Ω = Set.ncard {A : SkewSubmodule n ℤ |
      A.1.pfaffian = (m : ℤ) ∧ skewIntCast A ∈ coneInterval 0 ((m : ℝ) ^ ((n : ℝ)⁻¹)) Ω} := rfl

/-- Count of integral alternating `2n × 2n` matrices with `Pf(A) = -m` in `[0, m^(1/n)] · Ω`. -/
noncomputable def pfaffianNegLevelCount (n m : ℕ) (Ω : Set (SkewSubmodule n ℝ)) : ℕ :=
  Set.ncard {A : SkewSubmodule n ℤ |
    A.1.pfaffian = -(m : ℤ) ∧ skewIntCast A ∈ coneInterval 0 ((m : ℝ) ^ ((n : ℝ)⁻¹)) Ω}

/-- Definitional unfolding of `Dynamics.pfaffianNegLevelCount`. -/
theorem pfaffianNegLevelCount_def (n m : ℕ) (Ω : Set (SkewSubmodule n ℝ)) :
    pfaffianNegLevelCount n m Ω = Set.ncard {A : SkewSubmodule n ℤ |
      A.1.pfaffian = -(m : ℤ) ∧
        skewIntCast A ∈ coneInterval 0 ((m : ℝ) ^ ((n : ℝ)⁻¹)) Ω} := rfl

/-- Count of integral symmetric `n × n` matrices with `det A = m` inside `[0, m^(1/n)] · Ω`. -/
noncomputable def symLevelCount (n m : ℕ) (Ω : Set (SymSubmodule n ℝ)) : ℕ :=
  Set.ncard {A : SymSubmodule n ℤ |
    A.1.det = (m : ℤ) ∧ symIntCast A ∈ coneInterval 0 ((m : ℝ) ^ ((n : ℝ)⁻¹)) Ω}

/-- Definitional unfolding of `Dynamics.symLevelCount`. -/
theorem symLevelCount_def (n m : ℕ) (Ω : Set (SymSubmodule n ℝ)) :
    symLevelCount n m Ω = Set.ncard {A : SymSubmodule n ℤ |
      A.1.det = (m : ℤ) ∧ symIntCast A ∈ coneInterval 0 ((m : ℝ) ^ ((n : ℝ)⁻¹)) Ω} := rfl

/-- Count of integral symmetric `n × n` matrices with `det A = -m` inside `[0, m^(1/n)] · Ω`. -/
noncomputable def symNegLevelCount (n m : ℕ) (Ω : Set (SymSubmodule n ℝ)) : ℕ :=
  Set.ncard {A : SymSubmodule n ℤ |
    A.1.det = -(m : ℤ) ∧ symIntCast A ∈ coneInterval 0 ((m : ℝ) ^ ((n : ℝ)⁻¹)) Ω}

/-- Definitional unfolding of `Dynamics.symNegLevelCount`. -/
theorem symNegLevelCount_def (n m : ℕ) (Ω : Set (SymSubmodule n ℝ)) :
    symNegLevelCount n m Ω = Set.ncard {A : SymSubmodule n ℤ |
      A.1.det = -(m : ℤ) ∧ symIntCast A ∈ coneInterval 0 ((m : ℝ) ^ ((n : ℝ)⁻¹)) Ω} := rfl

/-- Local `p`-adic density of the `SL_n(ℤ_p)`-orbit of a symmetric matrix `S ∈ Mat_n(ℤ_p)`,
computed via the determinant-preserving `GL_n(ℤ / p^k ℤ)` congruence orbit of `S mod p^k`
(matching the true `p`-adic Tamagawa density at `p = 2` for both Type I and Type II forms). -/
noncomputable def symPadicOrbitDensity (n p : ℕ) [Fact p.Prime]
    (S : Matrix (Fin n) (Fin n) ℤ_[p]) : ℝ :=
  Filter.limUnder atTop fun k : ℕ ↦
    (Nat.card {X : SymSubmodule n (ZMod (p ^ k)) //
      ∃ g : Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ k)),
        g.val.det ^ 2 * (S.map (PadicInt.toZModPow k)).det =
          (S.map (PadicInt.toZModPow k)).det ∧
        X.1 = g.valᵀ * S.map (PadicInt.toZModPow k) * g.val} : ℝ) /
      ((p : ℝ) ^ (k * (n * (n + 1) / 2 - 1)))

/-- Definitional unfolding of `Dynamics.symPadicOrbitDensity`. -/
theorem symPadicOrbitDensity_def (n p : ℕ) [Fact p.Prime] (S : Matrix (Fin n) (Fin n) ℤ_[p]) :
    symPadicOrbitDensity n p S = Filter.limUnder atTop fun k : ℕ ↦
      (Nat.card {X : SymSubmodule n (ZMod (p ^ k)) //
        ∃ g : Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ k)),
          g.val.det ^ 2 * (S.map (PadicInt.toZModPow k)).det =
            (S.map (PadicInt.toZModPow k)).det ∧
          X.1 = g.valᵀ * S.map (PadicInt.toZModPow k) * g.val} : ℝ) /
        ((p : ℝ) ^ (k * (n * (n + 1) / 2 - 1))) := rfl

/-- Total `p`-adic density of `{X ∈ Sym_n(ℤ_p) : det X = m}`. -/
noncomputable def symPadicTotalDensity (n p m : ℕ) : ℝ :=
  Filter.limUnder atTop fun k : ℕ ↦
    (Nat.card {X : SymSubmodule n (ZMod (p ^ k)) // X.1.det = (m : ZMod (p ^ k))} : ℝ) /
      ((p : ℝ) ^ (k * (n * (n + 1) / 2 - 1)))

/-- Definitional unfolding of `Dynamics.symPadicTotalDensity`. -/
theorem symPadicTotalDensity_def (n p m : ℕ) :
    symPadicTotalDensity n p m = Filter.limUnder atTop fun k : ℕ ↦
      (Nat.card {X : SymSubmodule n (ZMod (p ^ k)) // X.1.det = (m : ZMod (p ^ k))} : ℝ) /
        ((p : ℝ) ^ (k * (n * (n + 1) / 2 - 1))) := rfl

/-- Total `p`-adic density of `{X ∈ Sym_n(ℤ_p) : det X = d}` for a signed integer `d : ℤ`. -/
noncomputable def symSignedPadicTotalDensity (n p : ℕ) (d : ℤ) : ℝ :=
  Filter.limUnder atTop fun k : ℕ ↦
    (Nat.card {X : SymSubmodule n (ZMod (p ^ k)) // X.1.det = (d : ZMod (p ^ k))} : ℝ) /
      ((p : ℝ) ^ (k * (n * (n + 1) / 2 - 1)))

/-- Definitional unfolding of `Dynamics.symSignedPadicTotalDensity`. -/
theorem symSignedPadicTotalDensity_def (n p : ℕ) (d : ℤ) :
    symSignedPadicTotalDensity n p d = Filter.limUnder atTop fun k : ℕ ↦
      (Nat.card {X : SymSubmodule n (ZMod (p ^ k)) // X.1.det = (d : ZMod (p ^ k))} : ℝ) /
        ((p : ℝ) ^ (k * (n * (n + 1) / 2 - 1))) := rfl

/-- For a nonnegative determinant `m : ℕ`, `symSignedPadicTotalDensity n p m` equals
`symPadicTotalDensity n p m`. -/
@[simp] theorem symSignedPadicTotalDensity_natCast (n p m : ℕ) :
    symSignedPadicTotalDensity n p (m : ℤ) = symPadicTotalDensity n p m := by
  simp only [symSignedPadicTotalDensity_def, symPadicTotalDensity_def, Int.cast_natCast]

/-- Local `p`-adic Hasse–Minkowski invariant `c_p(S) ∈ {±1}` of `S ∈ Mat_n(ℤ_p)` via
`TauCeti.RegularFormClass.localHasse` on `ℚ_[p]`. -/
noncomputable def symPadicHasseInvariant (n p : ℕ) [Fact p.Prime]
    (S : Matrix (Fin n) (Fin n) ℤ_[p]) : ℤˣ := by
  classical
  let inst : Invertible (2 : ℚ_[p]) := invertibleOfNonzero two_ne_zero
  let Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p]) :=
    (Matrix.toBilin' (S.map (algebraMap ℤ_[p] ℚ_[p]))).toQuadraticMap
  exact if hQ : Q.Nondegenerate then
    TauCeti.RegularFormClass.localHasse (TauCeti.formClass Q hQ)
  else 1

/-- Definitional unfolding of `Dynamics.symPadicHasseInvariant`. -/
theorem symPadicHasseInvariant_def (n p : ℕ) [Fact p.Prime]
    (S : Matrix (Fin n) (Fin n) ℤ_[p]) :
    symPadicHasseInvariant n p S = by
      classical
      let inst : Invertible (2 : ℚ_[p]) := invertibleOfNonzero two_ne_zero
      let Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p]) :=
        (Matrix.toBilin' (S.map (algebraMap ℤ_[p] ℚ_[p]))).toQuadraticMap
      exact if hQ : Q.Nondegenerate then
        TauCeti.RegularFormClass.localHasse (TauCeti.formClass Q hQ)
      else 1 := rfl

/-- The `SL_n(ℤ_p)`-congruence equivalence relation on symmetric `ℤ_p`-matrices of det `r`. -/
def symPadicOrbitSetoid (n p r : ℕ) [Fact p.Prime] :
    Setoid {S : SymSubmodule n ℤ_[p] // S.1.det = (r : ℤ_[p])} where
  r S₁ S₂ := ∃ g : Matrix.SpecialLinearGroup (Fin n) ℤ_[p],
    S₂.1.1 = (g : Matrix _ _ _)ᵀ * S₁.1.1 * (g : Matrix _ _ _)
  iseqv :=
    { refl := fun _ ↦ ⟨1, by simp⟩
      symm := fun {S₁ S₂} ⟨g, hg⟩ ↦ ⟨g⁻¹, by
        let g' : Matrix.SpecialLinearGroup (Fin n) ℤ_[p] := g⁻¹
        have h2 : (g : Matrix _ _ _) * (g' : Matrix _ _ _) = (1 : Matrix (Fin n) (Fin n) ℤ_[p]) :=
          by rw [← Matrix.SpecialLinearGroup.coe_mul]; exact congrArg Subtype.val (mul_inv_cancel g)
        calc S₁.1.1 = (1 : Matrix (Fin n) (Fin n) ℤ_[p])ᵀ * S₁.1.1 * 1 := by simp
          _ = ((g : Matrix _ _ _) * (g' : Matrix _ _ _))ᵀ * S₁.1.1 *
                ((g : Matrix _ _ _) * (g' : Matrix _ _ _)) := by rw [h2]
          _ = (g' : Matrix _ _ _)ᵀ * S₂.1.1 * (g' : Matrix _ _ _) := by
                rw [hg, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]⟩
      trans := fun {S₁ S₂ S₃} ⟨g, hg⟩ ⟨h, hh⟩ ↦ ⟨g * h, by
        rw [hh, hg]
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]⟩ }

/-- The type of `SL_n(ℤ_p)`-orbits inside `{S ∈ Sym_n(ℤ_p) : det S = r}`. -/
abbrev SymPadicOrbit (n p r : ℕ) [Fact p.Prime] : Type :=
  Quotient (symPadicOrbitSetoid n p r)

/-- The Hasse–Minkowski coupled finite-place Tamagawa factor for odd prime determinant `r` and
real Hasse sign `cInf ∈ {±1}`. -/
noncomputable def symIndefiniteTamagawaFactor (n r : ℕ) (cInf : ℤˣ) : ℝ :=
  if hr : r.Prime then
    have : Fact r.Prime := ⟨hr⟩
    (∏' p : {p : Nat.Primes // (p : ℕ) ≠ 2 ∧ (p : ℕ) ≠ r}, symPadicTotalDensity n p.1 r) *
      ∑' o₂ : SymPadicOrbit n 2 r, ∑' oᵣ : SymPadicOrbit n r r,
        if symPadicHasseInvariant n 2 o₂.out.1.1 * symPadicHasseInvariant n r oᵣ.out.1.1 = cInf
        then symPadicOrbitDensity n 2 o₂.out.1.1 * symPadicOrbitDensity n r oᵣ.out.1.1
        else 0
  else 0

/-- Definitional unfolding of `Dynamics.symIndefiniteTamagawaFactor`. -/
theorem symIndefiniteTamagawaFactor_def (n r : ℕ) (cInf : ℤˣ) :
    symIndefiniteTamagawaFactor n r cInf =
      if hr : r.Prime then
        have : Fact r.Prime := ⟨hr⟩
        (∏' p : {p : Nat.Primes // (p : ℕ) ≠ 2 ∧ (p : ℕ) ≠ r}, symPadicTotalDensity n p.1 r) *
          ∑' o₂ : SymPadicOrbit n 2 r, ∑' oᵣ : SymPadicOrbit n r r,
            if symPadicHasseInvariant n 2 o₂.out.1.1 * symPadicHasseInvariant n r oᵣ.out.1.1 = cInf
            then symPadicOrbitDensity n 2 o₂.out.1.1 * symPadicOrbitDensity n r oᵣ.out.1.1
            else 0
      else 0 := rfl

/-- The `SL_n(ℤ_p)`-congruence equivalence relation on symmetric `ℤ_p`-matrices of signed
determinant `d : ℤ`. -/
def symSignedPadicOrbitSetoid (n p : ℕ) (d : ℤ) [Fact p.Prime] :
    Setoid {S : SymSubmodule n ℤ_[p] // S.1.det = (d : ℤ_[p])} where
  r S₁ S₂ := ∃ g : Matrix.SpecialLinearGroup (Fin n) ℤ_[p],
    S₂.1.1 = (g : Matrix _ _ _)ᵀ * S₁.1.1 * (g : Matrix _ _ _)
  iseqv :=
    { refl := fun _ ↦ ⟨1, by simp⟩
      symm := fun {S₁ S₂} ⟨g, hg⟩ ↦ ⟨g⁻¹, by
        let g' : Matrix.SpecialLinearGroup (Fin n) ℤ_[p] := g⁻¹
        have h2 : (g : Matrix _ _ _) * (g' : Matrix _ _ _) = (1 : Matrix (Fin n) (Fin n) ℤ_[p]) :=
          by rw [← Matrix.SpecialLinearGroup.coe_mul]; exact congrArg Subtype.val (mul_inv_cancel g)
        calc S₁.1.1 = (1 : Matrix (Fin n) (Fin n) ℤ_[p])ᵀ * S₁.1.1 * 1 := by simp
          _ = ((g : Matrix _ _ _) * (g' : Matrix _ _ _))ᵀ * S₁.1.1 *
                ((g : Matrix _ _ _) * (g' : Matrix _ _ _)) := by rw [h2]
          _ = (g' : Matrix _ _ _)ᵀ * S₂.1.1 * (g' : Matrix _ _ _) := by
                rw [hg, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]⟩
      trans := fun {S₁ S₂ S₃} ⟨g, hg⟩ ⟨h, hh⟩ ↦ ⟨g * h, by
        rw [hh, hg]
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]⟩ }

/-- The type of `SL_n(ℤ_p)`-orbits inside `{S ∈ Sym_n(ℤ_p) : det S = d}` for a signed integer
`d : ℤ`. -/
abbrev SymSignedPadicOrbit (n p : ℕ) (d : ℤ) [Fact p.Prime] : Type :=
  Quotient (symSignedPadicOrbitSetoid n p d)

/-- The Hasse–Minkowski coupled finite-place Tamagawa factor for negative odd prime determinant
`-r` and real Hasse sign `cInf ∈ {±1}`. -/
noncomputable def symNegIndefiniteTamagawaFactor (n r : ℕ) (cInf : ℤˣ) : ℝ :=
  if hr : r.Prime then
    have : Fact r.Prime := ⟨hr⟩
    (∏' p : {p : Nat.Primes // (p : ℕ) ≠ 2 ∧ (p : ℕ) ≠ r},
        symSignedPadicTotalDensity n p.1 (-(r : ℤ))) *
      ∑' o₂ : SymSignedPadicOrbit n 2 (-(r : ℤ)), ∑' oᵣ : SymSignedPadicOrbit n r (-(r : ℤ)),
        if symPadicHasseInvariant n 2 o₂.out.1.1 * symPadicHasseInvariant n r oᵣ.out.1.1 = cInf
        then symPadicOrbitDensity n 2 o₂.out.1.1 * symPadicOrbitDensity n r oᵣ.out.1.1
        else 0
  else 0

/-- Definitional unfolding of `Dynamics.symNegIndefiniteTamagawaFactor`. -/
theorem symNegIndefiniteTamagawaFactor_def (n r : ℕ) (cInf : ℤˣ) :
    symNegIndefiniteTamagawaFactor n r cInf =
      if hr : r.Prime then
        have : Fact r.Prime := ⟨hr⟩
        (∏' p : {p : Nat.Primes // (p : ℕ) ≠ 2 ∧ (p : ℕ) ≠ r},
            symSignedPadicTotalDensity n p.1 (-(r : ℤ))) *
          ∑' o₂ : SymSignedPadicOrbit n 2 (-(r : ℤ)), ∑' oᵣ : SymSignedPadicOrbit n r (-(r : ℤ)),
            if symPadicHasseInvariant n 2 o₂.out.1.1 * symPadicHasseInvariant n r oᵣ.out.1.1 = cInf
            then symPadicOrbitDensity n 2 o₂.out.1.1 * symPadicOrbitDensity n r oᵣ.out.1.1
            else 0
      else 0 := rfl

/-- The class number `h_n(m)` of proper (`SL_n(ℤ)`) isometry classes of rank-`n` positive-definite
integral lattices of determinant `m`. -/
noncomputable def posDefDetProperClassCount (n m : ℕ) : ℕ :=
  Set.ncard {c : TauCeti.IntegralLattice.ProperIsometryQuotient (Fin n → ℚ) |
    c.out.IsPosDef ∧ c.out.determinant = (m : ℤ)}

/-- Definitional unfolding of `Dynamics.posDefDetProperClassCount`. -/
theorem posDefDetProperClassCount_def (n m : ℕ) :
    posDefDetProperClassCount n m =
      Set.ncard {c : TauCeti.IntegralLattice.ProperIsometryQuotient (Fin n → ℚ) |
        c.out.IsPosDef ∧ c.out.determinant = (m : ℤ)} := rfl

end MatrixSpaces

/-! ### 3. standard Lean axioms Homogeneous-Dynamics Linnik Equidistribution Predicates -/

section EquidistributionPredicates

/-- The determinant level-set Hardy–Littlewood equidistribution property for `n × n` matrices:
for every nice compact `Ω ⊆ {X ∈ Mat_n(ℝ) : det X = 1}` with `0 < batemanHornMeasure n Ω`,
`detLevelCount n m Ω ~ μ_∞(Ω) · m^(n - 1) · detSingularSeries n m` as `m → ∞`
(proved for `n ≥ 2` by Borovoi–Rudnick 1995, Oh 2004/2005, and Eskin–Oh 2006). -/
def IsDetHardyLittlewoodSystem (n : ℕ) : Prop :=
  ∀ {Ω : Set (Matrix (Fin n) (Fin n) ℝ)},
    IsNiceCompact (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X.det) Ω →
    0 < batemanHornMeasure n Ω →
    (fun m : ℕ ↦ (detLevelCount n m Ω : ℝ)) ~[atTop]
      (fun m : ℕ ↦ batemanHornMeasure n Ω * (m : ℝ) ^ (n - 1 : ℕ) * detSingularSeries n m)

/-- Definitional unfolding of `Dynamics.IsDetHardyLittlewoodSystem`. -/
theorem isDetHardyLittlewoodSystem_def (n : ℕ) :
    IsDetHardyLittlewoodSystem n =
      (∀ {Ω : Set (Matrix (Fin n) (Fin n) ℝ)},
        IsNiceCompact (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X.det) Ω →
        0 < batemanHornMeasure n Ω →
        (fun m : ℕ ↦ (detLevelCount n m Ω : ℝ)) ~[atTop]
          (fun m : ℕ ↦
            batemanHornMeasure n Ω * (m : ℝ) ^ (n - 1 : ℕ) * detSingularSeries n m)) := rfl

/-- Logical characterization of `Dynamics.IsDetHardyLittlewoodSystem`. -/
@[simp, grind =]
theorem isDetHardyLittlewoodSystem_iff (n : ℕ) :
    IsDetHardyLittlewoodSystem n ↔
      ∀ {Ω : Set (Matrix (Fin n) (Fin n) ℝ)},
        IsNiceCompact (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X.det) Ω →
        0 < batemanHornMeasure n Ω →
        (fun m : ℕ ↦ (detLevelCount n m Ω : ℝ)) ~[atTop]
          (fun m : ℕ ↦
            batemanHornMeasure n Ω * (m : ℝ) ^ (n - 1 : ℕ) * detSingularSeries n m) := Iff.rfl

/-- The Pfaffian level-set Hardy–Littlewood equidistribution property on `Skew_{2n}`:
for every nice compact `Ω ⊆ {X ∈ Skew_{2n}(ℝ) : Pf(X) = 1}` with `0 < batemanHornMeasure n Ω`,
`pfaffianLevelCount n m Ω ~ μ_∞(Ω) · m^(2n - 2) · pfaffianSingularSeries n m` as `m → ∞`
(proved for `n ≥ 2` by Oh 2004/2005 and Eskin–Oh 2006). -/
def IsPfaffianHardyLittlewoodSystem (n : ℕ) : Prop :=
  ∀ {Ω : Set (SkewSubmodule n ℝ)},
    IsNiceCompact (fun X : SkewSubmodule n ℝ ↦ X.1.pfaffian) Ω →
    0 < batemanHornMeasure n Ω →
    (fun m : ℕ ↦ (pfaffianLevelCount n m Ω : ℝ)) ~[atTop]
      (fun m : ℕ ↦
        batemanHornMeasure n Ω * (m : ℝ) ^ (2 * n - 2 : ℕ) * pfaffianSingularSeries n m)

/-- Definitional unfolding of `Dynamics.IsPfaffianHardyLittlewoodSystem`. -/
theorem isPfaffianHardyLittlewoodSystem_def (n : ℕ) :
    IsPfaffianHardyLittlewoodSystem n =
      (∀ {Ω : Set (SkewSubmodule n ℝ)},
        IsNiceCompact (fun X : SkewSubmodule n ℝ ↦ X.1.pfaffian) Ω →
        0 < batemanHornMeasure n Ω →
        (fun m : ℕ ↦ (pfaffianLevelCount n m Ω : ℝ)) ~[atTop]
          (fun m : ℕ ↦
            batemanHornMeasure n Ω * (m : ℝ) ^ (2 * n - 2 : ℕ) *
              pfaffianSingularSeries n m)) := rfl

/-- Logical characterization of `Dynamics.IsPfaffianHardyLittlewoodSystem`. -/
@[simp, grind =]
theorem isPfaffianHardyLittlewoodSystem_iff (n : ℕ) :
    IsPfaffianHardyLittlewoodSystem n ↔
      ∀ {Ω : Set (SkewSubmodule n ℝ)},
        IsNiceCompact (fun X : SkewSubmodule n ℝ ↦ X.1.pfaffian) Ω →
        0 < batemanHornMeasure n Ω →
        (fun m : ℕ ↦ (pfaffianLevelCount n m Ω : ℝ)) ~[atTop]
          (fun m : ℕ ↦
            batemanHornMeasure n Ω * (m : ℝ) ^ (2 * n - 2 : ℕ) *
              pfaffianSingularSeries n m) := Iff.rfl

/-- The indefinite symmetric orbit Linnik equidistribution property on `Sym_n`:
* for every indefinite signature `(p, q)` with `p + q = n`, `0 < p`, `0 < q`, `Even q`, and every
  connected nice compact `Ω ⊆ 𝒪_{p, q}` with `0 < batemanHornMeasure n Ω`, as odd primes `r → ∞`,
  `symLevelCount n r Ω ~ 2 · r^((n - 1)/2) · μ_∞(Ω) ·`
  `symIndefiniteTamagawaFactor n r ((-1)^(q choose 2))`;
* for every indefinite signature `(p, q)` with `p + q = n`, `0 < p`, `0 < q`, `Odd q`, and every
  connected nice compact `Ω ⊆ 𝒪⁻_{p, q}` with `0 < batemanHornMeasure n Ω`, as odd primes `r → ∞`,
  `symNegLevelCount n r Ω ~ 2 · r^((n - 1)/2) · μ_∞(Ω) ·`
  `symNegIndefiniteTamagawaFactor n r ((-1)^(q choose 2))`
(proved for `n ≥ 3` by Borovoi–Rudnick 1995 and Oh 2004/2005). -/
def HasSymIndefiniteEquidistribution (n : ℕ) : Prop :=
  (∀ {p q : ℕ}, p + q = n → 0 < p → 0 < q → Even q →
    ∀ {Ω : Set (SymSubmodule n ℝ)},
      IsNiceCompact (fun X : SymSubmodule n ℝ ↦ X.1.det) Ω →
      IsConnected Ω → Ω ⊆ symOrbit n p q → 0 < batemanHornMeasure n Ω →
      (fun r : ℕ ↦ (symLevelCount n r Ω : ℝ))
        ~[atTop ⊓ Filter.principal {r : ℕ | r.Prime ∧ r ≠ 2}]
        (fun r : ℕ ↦
          2 * (r : ℝ) ^ (((n : ℝ) - 1) / 2) * batemanHornMeasure n Ω *
            symIndefiniteTamagawaFactor n r ((-1 : ℤˣ) ^ (q.choose 2)))) ∧
  (∀ {p q : ℕ}, p + q = n → 0 < p → 0 < q → Odd q →
    ∀ {Ω : Set (SymSubmodule n ℝ)},
      IsNiceCompact (fun X : SymSubmodule n ℝ ↦ -X.1.det) Ω →
      IsConnected Ω → Ω ⊆ symNegOrbit n p q → 0 < batemanHornMeasure n Ω →
      (fun r : ℕ ↦ (symNegLevelCount n r Ω : ℝ))
        ~[atTop ⊓ Filter.principal {r : ℕ | r.Prime ∧ r ≠ 2}]
        (fun r : ℕ ↦
          2 * (r : ℝ) ^ (((n : ℝ) - 1) / 2) * batemanHornMeasure n Ω *
            symNegIndefiniteTamagawaFactor n r ((-1 : ℤˣ) ^ (q.choose 2))))

/-- Definitional unfolding of `Dynamics.HasSymIndefiniteEquidistribution`. -/
theorem hasSymIndefiniteEquidistribution_def (n : ℕ) :
    HasSymIndefiniteEquidistribution n =
      ((∀ {p q : ℕ}, p + q = n → 0 < p → 0 < q → Even q →
        ∀ {Ω : Set (SymSubmodule n ℝ)},
          IsNiceCompact (fun X : SymSubmodule n ℝ ↦ X.1.det) Ω →
          IsConnected Ω → Ω ⊆ symOrbit n p q → 0 < batemanHornMeasure n Ω →
          (fun r : ℕ ↦ (symLevelCount n r Ω : ℝ))
            ~[atTop ⊓ Filter.principal {r : ℕ | r.Prime ∧ r ≠ 2}]
            (fun r : ℕ ↦
              2 * (r : ℝ) ^ (((n : ℝ) - 1) / 2) * batemanHornMeasure n Ω *
                symIndefiniteTamagawaFactor n r ((-1 : ℤˣ) ^ (q.choose 2)))) ∧
      (∀ {p q : ℕ}, p + q = n → 0 < p → 0 < q → Odd q →
        ∀ {Ω : Set (SymSubmodule n ℝ)},
          IsNiceCompact (fun X : SymSubmodule n ℝ ↦ -X.1.det) Ω →
          IsConnected Ω → Ω ⊆ symNegOrbit n p q → 0 < batemanHornMeasure n Ω →
          (fun r : ℕ ↦ (symNegLevelCount n r Ω : ℝ))
            ~[atTop ⊓ Filter.principal {r : ℕ | r.Prime ∧ r ≠ 2}]
            (fun r : ℕ ↦
              2 * (r : ℝ) ^ (((n : ℝ) - 1) / 2) * batemanHornMeasure n Ω *
                symNegIndefiniteTamagawaFactor n r
                  ((-1 : ℤˣ) ^ (q.choose 2))))) := rfl

/-- Logical characterization of `Dynamics.HasSymIndefiniteEquidistribution`. -/
@[simp, grind =]
theorem hasSymIndefiniteEquidistribution_iff (n : ℕ) :
    HasSymIndefiniteEquidistribution n ↔
      (∀ {p q : ℕ}, p + q = n → 0 < p → 0 < q → Even q →
        ∀ {Ω : Set (SymSubmodule n ℝ)},
          IsNiceCompact (fun X : SymSubmodule n ℝ ↦ X.1.det) Ω →
          IsConnected Ω → Ω ⊆ symOrbit n p q → 0 < batemanHornMeasure n Ω →
          (fun r : ℕ ↦ (symLevelCount n r Ω : ℝ))
            ~[atTop ⊓ Filter.principal {r : ℕ | r.Prime ∧ r ≠ 2}]
            (fun r : ℕ ↦
              2 * (r : ℝ) ^ (((n : ℝ) - 1) / 2) * batemanHornMeasure n Ω *
                symIndefiniteTamagawaFactor n r ((-1 : ℤˣ) ^ (q.choose 2)))) ∧
      (∀ {p q : ℕ}, p + q = n → 0 < p → 0 < q → Odd q →
        ∀ {Ω : Set (SymSubmodule n ℝ)},
          IsNiceCompact (fun X : SymSubmodule n ℝ ↦ -X.1.det) Ω →
          IsConnected Ω → Ω ⊆ symNegOrbit n p q → 0 < batemanHornMeasure n Ω →
          (fun r : ℕ ↦ (symNegLevelCount n r Ω : ℝ))
            ~[atTop ⊓ Filter.principal {r : ℕ | r.Prime ∧ r ≠ 2}]
            (fun r : ℕ ↦
              2 * (r : ℝ) ^ (((n : ℝ) - 1) / 2) * batemanHornMeasure n Ω *
                symNegIndefiniteTamagawaFactor n r
                  ((-1 : ℤˣ) ^ (q.choose 2)))) := Iff.rfl

/-- The positive-definite symmetric orbit Linnik equidistribution property on `Sym_n`: for every
nice compact `Ω ⊆ 𝒪_{n, 0}` with `0 < batemanHornMeasure n Ω`,
`symLevelCount n m Ω / posDefDetProperClassCount n m` converges to
`c_n⁻¹ · π^(n(n+1)/4) · (∏_{j=2}^n ζ(j)⁻¹) · (∏_{k=1}^n Γ(k/2)⁻¹) · μ_∞(Ω)`
(proved for `n ≥ 3` by Einsiedler–Margulis–Mohammadi–Venkatesh 2009). -/
def HasPosDefLevelEquidistribution (n : ℕ) : Prop :=
  ∀ {Ω : Set (SymSubmodule n ℝ)},
    IsNiceCompact (fun X : SymSubmodule n ℝ ↦ X.1.det) Ω →
    Ω ⊆ symOrbit n n 0 → 0 < batemanHornMeasure n Ω →
    Tendsto
      (fun m : ℕ ↦ (symLevelCount n m Ω : ℝ) / (posDefDetProperClassCount n m : ℝ))
      atTop
      (nhds
        ((if Odd n then (1 : ℝ) else (1 / 2 : ℝ)) *
          Real.pi ^ (((n : ℝ) * ((n : ℝ) + 1)) / 4) *
          (∏ j ∈ Finset.Icc 2 n, (riemannZeta (j : ℂ)).re⁻¹) *
          (∏ k ∈ Finset.Icc 1 n, (Real.Gamma ((k : ℝ) / 2))⁻¹) *
          batemanHornMeasure n Ω))

/-- Definitional unfolding of `Dynamics.HasPosDefLevelEquidistribution`. -/
theorem hasPosDefLevelEquidistribution_def (n : ℕ) :
    HasPosDefLevelEquidistribution n =
      (∀ {Ω : Set (SymSubmodule n ℝ)},
        IsNiceCompact (fun X : SymSubmodule n ℝ ↦ X.1.det) Ω →
        Ω ⊆ symOrbit n n 0 → 0 < batemanHornMeasure n Ω →
        Tendsto
          (fun m : ℕ ↦ (symLevelCount n m Ω : ℝ) / (posDefDetProperClassCount n m : ℝ))
          atTop
          (nhds
            ((if Odd n then (1 : ℝ) else (1 / 2 : ℝ)) *
              Real.pi ^ (((n : ℝ) * ((n : ℝ) + 1)) / 4) *
              (∏ j ∈ Finset.Icc 2 n, (riemannZeta (j : ℂ)).re⁻¹) *
              (∏ k ∈ Finset.Icc 1 n, (Real.Gamma ((k : ℝ) / 2))⁻¹) *
              batemanHornMeasure n Ω))) := rfl

/-- Logical characterization of `Dynamics.HasPosDefLevelEquidistribution`. -/
@[simp, grind =]
theorem hasPosDefLevelEquidistribution_iff (n : ℕ) :
    HasPosDefLevelEquidistribution n ↔
      ∀ {Ω : Set (SymSubmodule n ℝ)},
        IsNiceCompact (fun X : SymSubmodule n ℝ ↦ X.1.det) Ω →
        Ω ⊆ symOrbit n n 0 → 0 < batemanHornMeasure n Ω →
        Tendsto
          (fun m : ℕ ↦ (symLevelCount n m Ω : ℝ) / (posDefDetProperClassCount n m : ℝ))
          atTop
          (nhds
            ((if Odd n then (1 : ℝ) else (1 / 2 : ℝ)) *
              Real.pi ^ (((n : ℝ) * ((n : ℝ) + 1)) / 4) *
              (∏ j ∈ Finset.Icc 2 n, (riemannZeta (j : ℂ)).re⁻¹) *
              (∏ k ∈ Finset.Icc 1 n, (Real.Gamma ((k : ℝ) / 2))⁻¹) *
              batemanHornMeasure n Ω)) := Iff.rfl

end EquidistributionPredicates

end Dynamics
