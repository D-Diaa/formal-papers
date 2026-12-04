/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.GelfandBloch.Basic
public import PaperLib.Analysis.NormaloidOperator.StrongDirectIntegral

import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis

/-!
# Unitary `L²` Zak and Gelfand–Bloch Equivalences

This module establishes the `L²` unitary Hilbert-space theory for the Zak and periodic
Gelfand–Bloch transforms on a finite-dimensional real inner product space `E` with full lattice `L`,
fundamental domain `Ω`, dual lattice `L^∨ = ZLattice.dual L`, and Brillouin zone `ΩDual`:

* `MeasureTheory.Lp.smulMeasureL2Equiv`, `MeasureTheory.Lp.fundamentalDomainMeasureL2Equiv`:
  unitary `L²` measure-rescaling equivalences relating `fundamentalDomainMeasure Ω` to
  `volume.restrict Ω`.
* `MeasureTheory.Lp.latticeTileEquiv`: unitary lattice tiling decomposition
  `L²(E; H) ≃ₗᵢ[ℂ] ℓ²(L; L²(Ω; H))`.
* `MeasureTheory.Lp.dualFourierSeriesEquiv`: vector-valued dual Fourier series equivalence
  `ℓ²(L; ℋ) ≃ₗᵢ[ℂ] L²(ΩDual, μ_{ΩDual}; ℋ)`.
* `MeasureTheory.Lp.zakEquiv`, `MeasureTheory.Lp.gelfandBlochEquiv`,
  `MeasureTheory.Lp.zakEquivVolume`, `MeasureTheory.Lp.gelfandBlochEquivVolume`: unitary
  `L²` Zak and periodic Gelfand–Bloch equivalences (both normalized probability and Lebesgue
  Brillouin-zone measures), Plancherel/Parseval identities, and `L²` inversion.
* `MeasureTheory.Lp.zakEquiv_coeFn_of_memLp`,
  `MeasureTheory.Lp.gelfandBlochEquiv_coeFn_of_memLp`: almost-everywhere fiber agreement between
  the `L²` transforms and the pointwise series on `L¹ ∩ L²` and on Schwartz space `𝓢(E, H)`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Module
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Pointwise FourierTransform
  SchwartzMap

namespace MeasureTheory

namespace Lp

open PaperLib.MeasureTheory (fundamentalDomainMeasure fundamentalDomainMeasure_def
  isProbabilityMeasure_fundamentalDomainMeasure volume_fundamentalDomain_eq_ofReal_covolume
  volume_fundamentalDomain_lt_top ae_fundamentalDomainMeasure_iff fourierCoeffFD fourierCoeffFD_def
  tsum_norm_fourierCoeffFD_sq_eq)

section MeasureScaling

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]

private lemma memLp_of_memLp_smul_measure {c : ℝ≥0} (hc : c ≠ 0) {f : α → F}
    (hf : MemLp f 2 ((c : ℝ≥0∞) • μ)) : MemLp f 2 μ := by
  have h1 : MemLp f 2 (((c : ℝ≥0∞)⁻¹) • ((c : ℝ≥0∞) • μ)) :=
    hf.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr hc))
  rwa [smul_smul, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top,
    one_smul] at h1

variable [NormedSpace ℂ F]

/-- Rescaling the measure by a positive `ℝ≥0` constant `c` induces a unitary `L²` equivalence
`Lp F 2 ((c : ℝ≥0∞) • μ) ≃ₗᵢ[ℂ] Lp F 2 μ` multiplying functions by `√c`. -/
def smulMeasureL2Equiv (c : ℝ≥0) (hc : c ≠ 0) (μ : Measure α) :
    Lp F 2 ((c : ℝ≥0∞) • μ) ≃ₗᵢ[ℂ] Lp F 2 μ where
  toFun f := (Real.sqrt (c : ℝ) : ℂ) • (memLp_of_memLp_smul_measure hc (Lp.memLp f)).toLp f
  invFun g :=
    ((Real.sqrt (c : ℝ))⁻¹ : ℂ) • ((Lp.memLp g).smul_measure ENNReal.coe_ne_top).toLp g
  map_add' f g := by
    apply Lp.ext
    have hsm' : μ ≪ ((c : ℝ≥0∞) • μ) :=
      Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.mpr hc)
    let hf := memLp_of_memLp_smul_measure hc (Lp.memLp f)
    let hg := memLp_of_memLp_smul_measure hc (Lp.memLp g)
    let hfg := memLp_of_memLp_smul_measure hc (Lp.memLp (f + g))
    filter_upwards [Lp.coeFn_smul (Real.sqrt (c : ℝ) : ℂ) (hfg.toLp (f + g)),
      Lp.coeFn_add ((Real.sqrt (c : ℝ) : ℂ) • hf.toLp f) ((Real.sqrt (c : ℝ) : ℂ) • hg.toLp g),
      Lp.coeFn_smul (Real.sqrt (c : ℝ) : ℂ) (hf.toLp f),
      Lp.coeFn_smul (Real.sqrt (c : ℝ) : ℂ) (hg.toLp g),
      hfg.coeFn_toLp, hf.coeFn_toLp, hg.coeFn_toLp,
      hsm'.ae_eq (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5 h6 h7 h8
    simp only [Pi.smul_apply, Pi.add_apply] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
    rw [h1, h2, h3, h4, h5, h6, h7, h8, smul_add]
  map_smul' a f := by
    apply Lp.ext
    have hsm' : μ ≪ ((c : ℝ≥0∞) • μ) :=
      Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.mpr hc)
    let hf := memLp_of_memLp_smul_measure hc (Lp.memLp f)
    let haf := memLp_of_memLp_smul_measure hc (Lp.memLp (a • f))
    filter_upwards [Lp.coeFn_smul (Real.sqrt (c : ℝ) : ℂ) (haf.toLp (a • f)),
      Lp.coeFn_smul a ((Real.sqrt (c : ℝ) : ℂ) • hf.toLp f),
      Lp.coeFn_smul (Real.sqrt (c : ℝ) : ℂ) (hf.toLp f),
      haf.coeFn_toLp, hf.coeFn_toLp,
      hsm'.ae_eq (Lp.coeFn_smul a f)] with x h1 h2 h3 h4 h5 h6
    simp only [RingHom.id_apply, Pi.smul_apply] at h1 h2 h3 h4 h5 h6 ⊢
    rw [h1, h2, h3, h4, h5, h6, smul_comm]
  left_inv f := by
    apply Lp.ext
    have hsm : ((c : ℝ≥0∞) • μ) ≪ μ := Measure.smul_absolutelyContinuous
    have hc_pos : 0 < Real.sqrt (c : ℝ) :=
      Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc))
    let hf := memLp_of_memLp_smul_measure hc (Lp.memLp f)
    let hinv := (Lp.memLp ((Real.sqrt (c : ℝ) : ℂ) • hf.toLp f)).smul_measure
      (c := (c : ℝ≥0∞)) ENNReal.coe_ne_top
    filter_upwards [Lp.coeFn_smul ((Real.sqrt (c : ℝ))⁻¹ : ℂ) (hinv.toLp _),
      hinv.coeFn_toLp, hsm.ae_eq (Lp.coeFn_smul (Real.sqrt (c : ℝ) : ℂ) (hf.toLp f)),
      hsm.ae_eq hf.coeFn_toLp] with x h1 h2 h3 h4
    simp only [Pi.smul_apply] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hc_pos.ne', Complex.ofReal_one, one_smul]
  right_inv g := by
    apply Lp.ext
    have hsm' : μ ≪ ((c : ℝ≥0∞) • μ) :=
      Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.mpr hc)
    have hc_pos : 0 < Real.sqrt (c : ℝ) :=
      Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc))
    let hg := (Lp.memLp g).smul_measure (c := (c : ℝ≥0∞)) ENNReal.coe_ne_top
    let hfwd := memLp_of_memLp_smul_measure hc
      (Lp.memLp (((Real.sqrt (c : ℝ))⁻¹ : ℂ) • hg.toLp g))
    filter_upwards [Lp.coeFn_smul (Real.sqrt (c : ℝ) : ℂ) (hfwd.toLp _), hfwd.coeFn_toLp,
      hsm'.ae_eq (Lp.coeFn_smul ((Real.sqrt (c : ℝ))⁻¹ : ℂ) (hg.toLp g)),
      hsm'.ae_eq hg.coeFn_toLp] with x h1 h2 h3 h4
    simp only [Pi.smul_apply] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hc_pos.ne', Complex.ofReal_one, one_smul]
  norm_map' f := by
    have hsqrt_nn : 0 ≤ Real.sqrt (c : ℝ) := Real.sqrt_nonneg _
    change ‖(Real.sqrt (c : ℝ) : ℂ) • (memLp_of_memLp_smul_measure hc (Lp.memLp f)).toLp f‖ = ‖f‖
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hsqrt_nn, Lp.norm_toLp, Lp.norm_def,
      eLpNorm_smul_measure_of_ne_zero (ENNReal.coe_ne_zero.mpr hc) (f : α → F) 2 μ,
      smul_eq_mul, ENNReal.toReal_mul, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ← ENNReal.toReal_rpow, ENNReal.coe_toReal, Real.sqrt_eq_rpow, one_div]

theorem smulMeasureL2Equiv_coeFn (c : ℝ≥0) (hc : c ≠ 0) (μ : Measure α)
    (f : Lp F 2 ((c : ℝ≥0∞) • μ)) :
    ⇑(smulMeasureL2Equiv c hc μ f) =ᵐ[μ] fun x ↦ (Real.sqrt (c : ℝ) : ℂ) • f x := by
  let hf := memLp_of_memLp_smul_measure hc (Lp.memLp f)
  refine (Lp.coeFn_smul (Real.sqrt (c : ℝ) : ℂ) (hf.toLp f)).trans ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [hx]

theorem smulMeasureL2Equiv_symm_coeFn (c : ℝ≥0) (hc : c ≠ 0) (μ : Measure α)
    (g : Lp F 2 μ) :
    ⇑((smulMeasureL2Equiv c hc μ).symm g) =ᵐ[μ] fun x ↦ ((Real.sqrt (c : ℝ))⁻¹ : ℂ) • g x := by
  have hsm' : μ ≪ ((c : ℝ≥0∞) • μ) :=
    Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.mpr hc)
  let hg := (Lp.memLp g).smul_measure (c := (c : ℝ≥0∞)) ENNReal.coe_ne_top
  refine (hsm'.ae_eq (Lp.coeFn_smul ((Real.sqrt (c : ℝ))⁻¹ : ℂ) (hg.toLp g))).trans ?_
  filter_upwards [hsm'.ae_eq hg.coeFn_toLp] with x hx
  simp [hx]

end MeasureScaling

section FundamentalDomainScaling

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Unitary `L²` equivalence identifying `Lp F 2 (fundamentalDomainMeasure Ω)` with
`Lp F 2 (volume.restrict Ω)` via scaling by `(covol(L))⁻¹/²`. -/
def fundamentalDomainMeasureL2Equiv (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume) :
    Lp F 2 (fundamentalDomainMeasure Ω) ≃ₗᵢ[ℂ] Lp F 2 (volume.restrict Ω) :=
  let hcov : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  let hvol_eq : volume Ω = ENNReal.ofReal (ZLattice.covolume L volume) :=
    volume_fundamentalDomain_eq_ofReal_covolume hΩ
  let c : ℝ≥0 := (ZLattice.covolume L volume)⁻¹.toNNReal
  have hc : c ≠ 0 := by
    intro h0
    have hle : (ZLattice.covolume L volume)⁻¹ ≤ 0 := Real.toNNReal_eq_zero.mp h0
    exact (inv_pos.mpr hcov).not_ge hle
  have hmeas : fundamentalDomainMeasure Ω = (c : ℝ≥0∞) • volume.restrict Ω := by
    rw [fundamentalDomainMeasure_def, hvol_eq, ← ENNReal.ofReal_inv_of_pos hcov]
    rfl
  (TauCeti.castLpₗᵢ hmeas).trans (smulMeasureL2Equiv c hc (volume.restrict Ω))

theorem fundamentalDomainMeasureL2Equiv_coeFn (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (f : Lp F 2 (fundamentalDomainMeasure Ω)) :
    ⇑(fundamentalDomainMeasureL2Equiv L hΩ f) =ᵐ[volume.restrict Ω]
      fun x ↦ (Real.sqrt (ZLattice.covolume L volume)⁻¹ : ℂ) • f x := by
  have hcov : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  let c : ℝ≥0 := (ZLattice.covolume L volume)⁻¹.toNNReal
  have hc : c ≠ 0 := fun h0 ↦ (inv_pos.mpr hcov).not_ge (Real.toNNReal_eq_zero.mp h0)
  dsimp [fundamentalDomainMeasureL2Equiv]
  filter_upwards [smulMeasureL2Equiv_coeFn (F := F) c hc (volume.restrict Ω)
    (TauCeti.castLpₗᵢ (𝕜 := ℂ) _ f)] with x hx
  rw [hx, TauCeti.coeFn_castLpₗᵢ, Complex.coe_smul]
  simp only [c, Real.coe_toNNReal _ (inv_nonneg.mpr hcov.le)]

theorem fundamentalDomainMeasureL2Equiv_symm_coeFn (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (g : Lp F 2 (volume.restrict Ω)) :
    ⇑((fundamentalDomainMeasureL2Equiv L hΩ).symm g) =ᵐ[volume.restrict Ω]
      fun x ↦ (Real.sqrt (ZLattice.covolume L volume) : ℂ) • g x := by
  dsimp [fundamentalDomainMeasureL2Equiv]
  have hcov : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  let c : ℝ≥0 := (ZLattice.covolume L volume)⁻¹.toNNReal
  have hc : c ≠ 0 := fun h0 ↦ (inv_pos.mpr hcov).not_ge (Real.toNNReal_eq_zero.mp h0)
  filter_upwards [smulMeasureL2Equiv_symm_coeFn c hc (volume.restrict Ω) g] with x hx
  change ((TauCeti.castLpₗᵢ _).symm ((smulMeasureL2Equiv c hc (volume.restrict Ω)).symm g)) x = _
  rw [TauCeti.castLpₗᵢ_symm, TauCeti.coeFn_castLpₗᵢ, hx]
  simp [c, Real.coe_toNNReal _ (inv_nonneg.mpr hcov.le)]

theorem norm_fundamentalDomainMeasureL2Equiv (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (f : Lp F 2 (fundamentalDomainMeasure Ω)) :
    ‖fundamentalDomainMeasureL2Equiv L hΩ f‖ = ‖f‖ :=
  (fundamentalDomainMeasureL2Equiv L hΩ).norm_map f

theorem inner_fundamentalDomainMeasureL2Equiv {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (f g : Lp G 2 (fundamentalDomainMeasure Ω)) :
    ⟪fundamentalDomainMeasureL2Equiv L hΩ f, fundamentalDomainMeasureL2Equiv L hΩ g⟫_ℂ =
      ⟪f, g⟫_ℂ :=
  (fundamentalDomainMeasureL2Equiv L hΩ).inner_map_map f g

end FundamentalDomainScaling

section LatticeTiling

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma latticeInstances (L : Submodule ℤ E) [DiscreteTopology L] :
    Countable L ∧ MeasurableVAdd L E ∧ VAddInvariantMeasure L E volume :=
  ⟨(Free.chooseBasis ℤ L).repr.toEquiv.countable_iff.mpr inferInstance,
    (inferInstance : MeasurableVAdd L.toAddSubgroup E),
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup E volume)⟩

/-- Extend an `L²(Ω; H)` function by zero outside the fundamental domain `Ω` into `L²(E; H)`. -/
def extendFundamentalDomainₗᵢ (L : Submodule ℤ E)
    {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume) :
    Lp H 2 (volume.restrict Ω) →ₗᵢ[ℂ] Lp H 2 (volume : Measure E) where
  toFun u :=
    ((memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr (Lp.memLp u)).toLp (Ω.indicator u)
  map_add' u v := by
    apply Lp.ext
    let hu := (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr (Lp.memLp u)
    let hv := (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr (Lp.memLp v)
    let huv := (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr (Lp.memLp (u + v))
    filter_upwards [huv.coeFn_toLp, Lp.coeFn_add (hu.toLp _) (hv.toLp _), hu.coeFn_toLp,
      hv.coeFn_toLp, (ae_restrict_iff'₀ hΩ.nullMeasurableSet).mp (Lp.coeFn_add u v)]
      with x h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h2 h5
    rw [h1, h2, h3, h4]
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      exact h5 hx
    · simp [hx]
  map_smul' c u := by
    apply Lp.ext
    let hu := (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr (Lp.memLp u)
    let hcu := (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr (Lp.memLp (c • u))
    filter_upwards [hcu.coeFn_toLp, Lp.coeFn_smul c (hu.toLp _), hu.coeFn_toLp,
      (ae_restrict_iff'₀ hΩ.nullMeasurableSet).mp (Lp.coeFn_smul c u)] with x h1 h2 h3 h4
    simp only [RingHom.id_apply, Pi.smul_apply] at h2 h4 ⊢
    rw [h1, h2, h3]
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      exact h4 hx
    · simp [hx]
  norm_map' u := by
    change ‖((memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr
      (Lp.memLp u)).toLp (Ω.indicator u)‖ = ‖u‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet]

theorem coeFn_extendFundamentalDomainₗᵢ (L : Submodule ℤ E)
    {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (u : Lp H 2 (volume.restrict Ω)) :
    ⇑(extendFundamentalDomainₗᵢ L hΩ u) =ᵐ[volume] Ω.indicator u :=
  ((memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr (Lp.memLp u)).coeFn_toLp

/-- Embed `L²(Ω; H)` onto the `γ`-tile `γ +ᵥ Ω` in `L²(E; H)`. -/
def latticeTileEmbed (L : Submodule ℤ E)
    {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume) (γ : L) :
    Lp H 2 (volume.restrict Ω) →ₗᵢ[ℂ] Lp H 2 (volume : Measure E) :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun y : E ↦ y - (γ : E))
    (measurePreserving_sub_right (volume : Measure E) (γ : E))).comp
    (extendFundamentalDomainₗᵢ L hΩ)

theorem coeFn_latticeTileEmbed (L : Submodule ℤ E)
    {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume) (γ : L)
    (u : Lp H 2 (volume.restrict Ω)) :
    ⇑(latticeTileEmbed L hΩ γ u) =ᵐ[volume] fun y ↦ Ω.indicator (u : E → H) (y - (γ : E)) := by
  change ⇑(Lp.compMeasurePreserving (fun y : E ↦ y - (γ : E))
    (measurePreserving_sub_right (volume : Measure E) (γ : E))
    (extendFundamentalDomainₗᵢ L hΩ u)) =ᵐ[volume] _
  refine (Lp.coeFn_compMeasurePreserving _ (measurePreserving_sub_right volume (γ : E))).trans ?_
  exact (measurePreserving_sub_right volume (γ : E)).quasiMeasurePreserving.ae_eq_comp
    (coeFn_extendFundamentalDomainₗᵢ L hΩ u)

/-- Restriction of the `γ`-translate `x ↦ f (x + γ)` of `f ∈ L²(E; H)` to `L²(Ω; H)`. -/
def latticeTileSection (L : Submodule ℤ E) (Ω : Set E) (γ : L)
    (f : Lp H 2 (volume : Measure E)) : Lp H 2 (volume.restrict Ω) :=
  LpToLpRestrictCLM E H ℂ (volume : Measure E) 2 Ω
    (Lp.compMeasurePreserving (fun x : E ↦ x + (γ : E))
      (measurePreserving_add_right (volume : Measure E) (γ : E)) f)

theorem coeFn_latticeTileSection (L : Submodule ℤ E) (Ω : Set E) (γ : L)
    (f : Lp H 2 (volume : Measure E)) :
    ⇑(latticeTileSection L Ω γ f) =ᵐ[volume.restrict Ω] fun x ↦ f (x + (γ : E)) := by
  rw [latticeTileSection]
  refine (LpToLpRestrictCLM_coeFn ℂ Ω _).trans ?_
  exact ae_restrict_of_ae (Lp.coeFn_compMeasurePreserving _
    (measurePreserving_add_right volume (γ : E)))

private lemma inner_latticeTileEmbed_eq (L : Submodule ℤ E)
    {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume) (γ : L)
    (u : Lp H 2 (volume.restrict Ω)) (f : Lp H 2 (volume : Measure E)) :
    ⟪latticeTileEmbed L hΩ γ u, f⟫_ℂ = ⟪u, latticeTileSection L Ω γ f⟫_ℂ := by
  let Ω₀ : Set E := toMeasurable (volume : Measure E) Ω
  have hΩ₀_meas : MeasurableSet Ω₀ := measurableSet_toMeasurable (volume : Measure E) Ω
  have hΩ₀_ae : Ω₀ =ᵐ[volume] Ω := hΩ.nullMeasurableSet.toMeasurable_ae_eq
  rw [L2.inner_def, L2.inner_def]
  have h1 : (∫ y, ⟪latticeTileEmbed L hΩ γ u y, f y⟫_ℂ) =
      ∫ y, ⟪Ω.indicator (u : E → H) (y - (γ : E)), f y⟫_ℂ := by
    refine integral_congr_ae ((coeFn_latticeTileEmbed L hΩ γ u).mono fun y hy ↦ ?_)
    dsimp only at hy ⊢
    rw [hy]
  rw [h1]
  have h2 : (∫ y, ⟪Ω.indicator (u : E → H) (y - (γ : E)), f y⟫_ℂ) =
      ∫ x, ⟪Ω.indicator (u : E → H) x, f (x + (γ : E))⟫_ℂ := by
    have hmp := (measurePreserving_add_right (volume : Measure E) (γ : E)).integral_comp'
      (f := MeasurableEquiv.addRight (γ : E))
      (fun y ↦ ⟪Ω.indicator (u : E → H) (y - (γ : E)), f y⟫_ℂ)
    simpa [MeasurableEquiv.addRight] using hmp.symm
  rw [h2]
  have h3 : (fun x ↦ ⟪Ω.indicator (u : E → H) x, f (x + (γ : E))⟫_ℂ) =ᵐ[volume]
      Ω₀.indicator (fun x ↦ ⟪u x, f (x + (γ : E))⟫_ℂ) := by
    filter_upwards [hΩ₀_ae] with x hx
    by_cases hxΩ : x ∈ Ω
    · rw [Set.indicator_of_mem hxΩ, Set.indicator_of_mem (hx.mpr hxΩ)]
    · rw [Set.indicator_of_notMem hxΩ, Set.indicator_of_notMem (mt hx.mp hxΩ), inner_zero_left]
  rw [integral_congr_ae h3, integral_indicator hΩ₀_meas]
  change ∫ x, ⟪u x, f (x + (γ : E))⟫_ℂ ∂(volume.restrict Ω₀) = _
  rw [Measure.restrict_congr_set hΩ₀_ae]
  refine integral_congr_ae ((coeFn_latticeTileSection L Ω γ f).mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [hx]

private lemma orthogonalFamily_latticeTileEmbed (L : Submodule ℤ E)
    {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume) :
    OrthogonalFamily ℂ (fun _ : L ↦ Lp H 2 (volume.restrict Ω)) (latticeTileEmbed L hΩ) := by
  intro γ₁ γ₂ hne u₁ u₂
  rw [L2.inner_def]
  have hdisj : ∀ᵐ y ∂(volume : Measure E), ¬ (y ∈ (γ₁ : E) +ᵥ Ω ∧ y ∈ (γ₂ : E) +ᵥ Ω) := by
    have had := hΩ.aedisjoint hne
    change volume ((γ₁ +ᵥ Ω) ∩ (γ₂ +ᵥ Ω)) = 0 at had
    rw [Set.inter_def] at had
    simpa only [ae_iff, not_not, Submodule.vadd_def] using had
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_latticeTileEmbed L hΩ γ₁ u₁, coeFn_latticeTileEmbed L hΩ γ₂ u₂, hdisj]
    with y hy₁ hy₂ hy_disj
  rw [hy₁, hy₂]
  have hmem (γ : L) : y - (γ : E) ∈ Ω ↔ y ∈ (γ : E) +ᵥ Ω :=
    ⟨fun h ↦ ⟨y - (γ : E), h, by simp⟩, fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx⟩
  by_cases h1 : y - (γ₁ : E) ∈ Ω
  · have h2 : y - (γ₂ : E) ∉ Ω := fun h2 ↦ hy_disj ⟨(hmem γ₁).mp h1, (hmem γ₂).mp h2⟩
    simp [h2]
  · simp [h1]

variable [CompleteSpace H]

private lemma isHilbertSum_latticeTileEmbed (L : Submodule ℤ E) [DiscreteTopology L]
    {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume) :
    IsHilbertSum ℂ (fun _ : L ↦ Lp H 2 (volume.restrict Ω)) (latticeTileEmbed L hΩ) := by
  obtain ⟨_, _, _⟩ := latticeInstances L
  refine IsHilbertSum.mk (orthogonalFamily_latticeTileEmbed L hΩ) ?_
  refine (Submodule.topologicalClosure_eq_top_iff.mpr ?_).ge
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal] at hf
  have hsec_zero (γ : L) : latticeTileSection L Ω γ f = 0 := by
    have h0 := hf (latticeTileEmbed L hΩ γ (latticeTileSection L Ω γ f))
      (Submodule.mem_iSup_of_mem γ ⟨latticeTileSection L Ω γ f, rfl⟩)
    rw [inner_latticeTileEmbed_eq, inner_self_eq_zero] at h0
    exact h0
  have hlint (γ : L) : ∫⁻ x in Ω, ‖f ((γ : E) + x)‖ₑ ^ (2 : ℝ) ∂volume = 0 := by
    have hae : (fun x ↦ f ((γ : E) + x)) =ᵐ[volume.restrict Ω] 0 := by
      have hsec := (coeFn_latticeTileSection L Ω γ f).symm
      rw [hsec_zero γ] at hsec
      simpa [add_comm] using hsec.trans (Lp.coeFn_zero H 2 (volume.restrict Ω))
    have hzero : ∫⁻ x in Ω, ‖f ((γ : E) + x)‖ₑ ^ (2 : ℝ) ∂volume =
        ∫⁻ _ in Ω, (0 : ℝ≥0∞) ∂volume := by
      refine lintegral_congr_ae (hae.mono fun x hx ↦ ?_)
      simp [hx]
    simpa using hzero
  have htot : ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(volume : Measure E) = 0 := by
    rw [hΩ.lintegral_eq_tsum'' (fun y ↦ ‖f y‖ₑ ^ (2 : ℝ)), tsum_eq_zero_iff]
    intro γ
    simpa [Submodule.vadd_def, vadd_eq_add] using hlint γ
  apply norm_eq_zero.mp
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable f), ENNReal.toReal_ofNat, htot]
  simp

/-- **Lattice tiling decomposition**: `L²(E; H) ≃ₗᵢ[ℂ] ℓ²(L; L²(Ω; H))`. -/
def latticeTileEquiv (L : Submodule ℤ E) [DiscreteTopology L]
    {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume) :
    Lp H 2 (volume : Measure E) ≃ₗᵢ[ℂ] lp (fun _ : L ↦ Lp H 2 (volume.restrict Ω)) 2 :=
  (isHilbertSum_latticeTileEmbed L hΩ).linearIsometryEquiv

theorem latticeTileEquiv_apply (L : Submodule ℤ E) [DiscreteTopology L]
    {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume) (f : Lp H 2 (volume : Measure E))
    (γ : L) :
    latticeTileEquiv L hΩ f γ = latticeTileSection L Ω γ f := by
  classical
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [← lp.inner_single_left (𝕜 := ℂ) γ u (latticeTileEquiv L hΩ f)]
  have hsymm := (isHilbertSum_latticeTileEmbed L hΩ).linearIsometryEquiv_symm_apply_single
    (i := γ) u
  have hmap := (latticeTileEquiv (H := H) L hΩ).symm.inner_map_map (lp.single 2 γ u)
    (latticeTileEquiv (H := H) L hΩ f)
  rw [LinearIsometryEquiv.symm_apply_apply] at hmap
  change ⟪(isHilbertSum_latticeTileEmbed L hΩ).linearIsometryEquiv.symm (lp.single 2 γ u), f⟫_ℂ =
    ⟪lp.single 2 γ u, latticeTileEquiv L hΩ f⟫_ℂ at hmap
  rw [← hmap, hsymm]
  exact inner_latticeTileEmbed_eq L hΩ γ u f

theorem coeFn_latticeTileEquiv_apply (L : Submodule ℤ E) [DiscreteTopology L]
    {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume) (f : Lp H 2 (volume : Measure E))
    (γ : L) :
    ⇑(latticeTileEquiv L hΩ f γ) =ᵐ[volume.restrict Ω] fun x ↦ f (x + (γ : E)) := by
  rw [latticeTileEquiv_apply]
  exact coeFn_latticeTileSection L Ω γ f

theorem hasSum_latticeTileEquiv_symm (L : Submodule ℤ E) [DiscreteTopology L]
    {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (w : lp (fun _ : L ↦ Lp H 2 (volume.restrict Ω)) 2) :
    HasSum (fun γ : L ↦ latticeTileEmbed L hΩ γ (w γ)) ((latticeTileEquiv L hΩ).symm w) :=
  (isHilbertSum_latticeTileEmbed L hΩ).hasSum_linearIsometryEquiv_symm w

end LatticeTiling

section DualFourierEmbed

variable {E ℋ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup ℋ] [NormedSpace ℂ ℋ]

private lemma memLp_dualFourierEmbed (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ΩDual : Set E} (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume) (γ : L)
    (u : ℋ) :
    MemLp (fun k ↦ (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • u) 2
      (fundamentalDomainMeasure ΩDual) := by
  have : IsProbabilityMeasure (fundamentalDomainMeasure ΩDual) :=
    isProbabilityMeasure_fundamentalDomainMeasure hΩDual
  have hmeas : AEStronglyMeasurable
      (fun k ↦ (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • u) (fundamentalDomainMeasure ΩDual) :=
    (by fun_prop : Continuous fun k : E ↦
      (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • u).aestronglyMeasurable
  exact (memLp_top_of_bound hmeas ‖u‖ (.of_forall fun k ↦ by
    simp [norm_smul, Circle.norm_coe])).mono_exponent le_top

/-- Embed a vector `u : ℋ` into `L²(ΩDual, μ_{ΩDual}; ℋ)` as `k ↦ 𝐞(-⟪k, γ⟫) • u`. -/
def dualFourierEmbed (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ΩDual : Set E} (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume) (γ : L) :
    ℋ →ₗᵢ[ℂ] Lp ℋ 2 (fundamentalDomainMeasure ΩDual) where
  toFun u := (memLp_dualFourierEmbed L hΩDual γ u).toLp _
  map_add' u v := by
    apply Lp.ext
    let hu := memLp_dualFourierEmbed L hΩDual γ u
    let hv := memLp_dualFourierEmbed L hΩDual γ v
    let huv := memLp_dualFourierEmbed L hΩDual γ (u + v)
    filter_upwards [huv.coeFn_toLp, Lp.coeFn_add (hu.toLp _) (hv.toLp _), hu.coeFn_toLp,
      hv.coeFn_toLp] with k h1 h2 h3 h4
    simp only [Pi.add_apply] at h2 ⊢
    rw [h1, h2, h3, h4, smul_add]
  map_smul' c u := by
    apply Lp.ext
    let hu := memLp_dualFourierEmbed L hΩDual γ u
    let hcu := memLp_dualFourierEmbed L hΩDual γ (c • u)
    filter_upwards [hcu.coeFn_toLp, Lp.coeFn_smul c (hu.toLp _), hu.coeFn_toLp] with k h1 h2 h3
    simp only [RingHom.id_apply, Pi.smul_apply] at h2 ⊢
    rw [h1, h2, h3, smul_comm]
  norm_map' u := by
    have : IsProbabilityMeasure (fundamentalDomainMeasure ΩDual) :=
      isProbabilityMeasure_fundamentalDomainMeasure hΩDual
    change ‖(memLp_dualFourierEmbed L hΩDual γ u).toLp _‖ = ‖u‖
    rw [Lp.norm_toLp]
    have hnorm : eLpNorm (fun k ↦ (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • u) 2
        (fundamentalDomainMeasure ΩDual) = eLpNorm (fun _ : E ↦ u) 2
        (fundamentalDomainMeasure ΩDual) := by
      refine eLpNorm_congr_norm_ae
        (memLp_dualFourierEmbed L hΩDual γ u).aestronglyMeasurable
        aestronglyMeasurable_const (.of_forall fun k ↦ ?_)
      simp [norm_smul, Circle.norm_coe]
    rw [hnorm, eLpNorm_const _ two_ne_zero (NeZero.ne (fundamentalDomainMeasure ΩDual))]
    simp

theorem coeFn_dualFourierEmbed (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ΩDual : Set E} (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (γ : L) (u : ℋ) :
    ⇑(dualFourierEmbed L hΩDual γ u) =ᵐ[fundamentalDomainMeasure ΩDual]
      fun k ↦ (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • u :=
  (memLp_dualFourierEmbed L hΩDual γ u).coeFn_toLp

end DualFourierEmbed

section DualFourierSeries

variable {E ℋ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

private lemma orthogonalFamily_dualFourierEmbed (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {ΩDual : Set E}
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume) :
    OrthogonalFamily ℂ (fun _ : L ↦ ℋ) (dualFourierEmbed L hΩDual) := by
  intro γ₁ γ₂ hne u₁ u₂
  have : IsProbabilityMeasure (fundamentalDomainMeasure ΩDual) :=
    isProbabilityMeasure_fundamentalDomainMeasure hΩDual
  rw [L2.inner_def]
  have hint : (∫ k, ⟪dualFourierEmbed L hΩDual γ₁ u₁ k, dualFourierEmbed L hΩDual γ₂ u₂ k⟫_ℂ
        ∂(fundamentalDomainMeasure ΩDual)) =
      (∫ k, (Real.fourierChar (-⟪((⟨(γ₂ : E) - (γ₁ : E),
          ZLattice.le_dual_dual L (L.sub_mem γ₂.2 γ₁.2)⟩ :
          ZLattice.dual (ZLattice.dual L)) : E), k⟫_ℝ) : ℂ)
        ∂(fundamentalDomainMeasure ΩDual)) * ⟪u₁, u₂⟫_ℂ := by
    rw [← smul_eq_mul, ← integral_smul_const]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_dualFourierEmbed L hΩDual γ₁ u₁,
      coeFn_dualFourierEmbed L hΩDual γ₂ u₂] with k h1 h2
    rw [h1, h2, inner_smul_left, inner_smul_right, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj,
      starRingEnd_self_apply, smul_eq_mul, ← mul_assoc, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul]
    congr 2
    rw [real_inner_comm k _, inner_sub_right]
    congr 1; ring
  have hne' : (⟨(γ₂ : E) - (γ₁ : E), ZLattice.le_dual_dual L (L.sub_mem γ₂.2 γ₁.2)⟩ :
      ZLattice.dual (ZLattice.dual L)) ≠ 0 := fun h ↦ by
    apply hne
    apply Subtype.ext
    have h0 : (γ₂ : E) - (γ₁ : E) = 0 :=
      congrArg (fun z : ZLattice.dual (ZLattice.dual L) ↦ (z : E)) h
    exact (sub_eq_zero.mp h0).symm
  rw [hint, integral_fundamentalDomainMeasure_latticeChar_ne_zero (ZLattice.dual L) hΩDual hne',
    zero_mul]

variable [CompleteSpace ℋ]

private lemma isHilbertSum_dualFourierEmbed (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {ΩDual : Set E}
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume) :
    IsHilbertSum ℂ (fun _ : L ↦ ℋ) (dualFourierEmbed L hΩDual) := by
  refine IsHilbertSum.mk (orthogonalFamily_dualFourierEmbed L hΩDual) ?_
  refine (Submodule.topologicalClosure_eq_top_iff.mpr ?_).ge
  rw [Submodule.eq_bot_iff]
  intro F hF
  rw [Submodule.mem_orthogonal] at hF
  have : IsProbabilityMeasure (fundamentalDomainMeasure ΩDual) :=
    isProbabilityMeasure_fundamentalDomainMeasure hΩDual
  have hinner_ae (u : ℋ) :
      ∀ᵐ k ∂(fundamentalDomainMeasure ΩDual), ⟪u, F k⟫_ℂ = 0 := by
    have hmem : MemLp (fun k ↦ ⟪u, F k⟫_ℂ) 2 (fundamentalDomainMeasure ΩDual) :=
      (Lp.memLp F).const_inner u
    have hcoeff_zero (κ : ZLattice.dual (ZLattice.dual L)) :
        fourierCoeffFD (ZLattice.dual L) ΩDual (fun k ↦ ⟪u, F k⟫_ℂ) κ = 0 := by
      let γ : L := ⟨-(κ : E), L.neg_mem ((ZLattice.dual_dual L).le κ.2)⟩
      have h0 := hF (dualFourierEmbed L hΩDual γ u)
        (Submodule.mem_iSup_of_mem γ ⟨u, rfl⟩)
      rw [fourierCoeffFD_def, ← h0, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_dualFourierEmbed L hΩDual γ u] with k hk
      rw [hk, inner_smul_left]
      congr 3
      simp [γ, real_inner_comm]
    have hparseval := tsum_norm_fourierCoeffFD_sq_eq (ZLattice.dual L) hΩDual hmem
    have hsum0 : ∑' κ : ZLattice.dual (ZLattice.dual L),
        ‖fourierCoeffFD (ZLattice.dual L) ΩDual (fun k ↦ ⟪u, F k⟫_ℂ) κ‖ ^ 2 = 0 := by
      simp [hcoeff_zero]
    rw [hsum0] at hparseval
    have hint0 : ∫ k, ‖⟪u, F k⟫_ℂ‖ ^ 2 ∂(fundamentalDomainMeasure ΩDual) = 0 :=
      hparseval.symm
    rw [integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      ((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem)] at hint0
    exact hint0.mono fun k hk ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hk)
  let g := (Lp.aestronglyMeasurable F).mk F
  have hsep : TopologicalSpace.SeparableSpace ↥(Set.range g ∪ {0}) :=
    (Lp.aestronglyMeasurable F).stronglyMeasurable_mk.separableSpace_range_union_singleton
  obtain ⟨D, hDc, _, hDd⟩ := TopologicalSpace.exists_countable_dense_subset (Set.range g ∪ {0})
  have hD_ae : ∀ᵐ k ∂(fundamentalDomainMeasure ΩDual), ∀ d ∈ D, ⟪d, g k⟫_ℂ = 0 :=
    (ae_ball_iff hDc).mpr fun d _ ↦ by
      filter_upwards [hinner_ae d, (Lp.aestronglyMeasurable F).ae_eq_mk] with k hk1 hk2
      simpa [g, hk2] using hk1
  apply Lp.ext
  filter_upwards [hD_ae, (Lp.aestronglyMeasurable F).ae_eq_mk,
    Lp.coeFn_zero ℋ 2 (fundamentalDomainMeasure ΩDual)] with k hkD hk_mk hk0
  have hself : ⟪g k, g k⟫_ℂ = 0 := by
    have hmem : g k ∈ closure D := hDd (Set.mem_union_left _ ⟨k, rfl⟩)
    have hcont : Continuous fun d : ℋ ↦ ⟪d, g k⟫_ℂ :=
      continuous_id.inner continuous_const
    exact (isClosed_singleton.preimage hcont).closure_subset_iff.mpr (fun d hd ↦ hkD d hd) hmem
  have hg0 : g k = 0 := inner_self_eq_zero.mp hself
  rw [hk_mk]
  change g k = (0 : Lp ℋ 2 (fundamentalDomainMeasure ΩDual)) k
  rw [hg0, hk0, Pi.zero_apply]

/-- **Vector-valued dual Fourier series equivalence**:
`ℓ²(L; ℋ) ≃ₗᵢ[ℂ] L²(ΩDual, μ_{ΩDual}; ℋ)`. -/
def dualFourierSeriesEquiv (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ΩDual : Set E} (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume) :
    lp (fun _ : L ↦ ℋ) 2 ≃ₗᵢ[ℂ] Lp ℋ 2 (fundamentalDomainMeasure ΩDual) :=
  (isHilbertSum_dualFourierEmbed L hΩDual).linearIsometryEquiv.symm

@[simp]
theorem dualFourierSeriesEquiv_single (L : Submodule ℤ E) [DecidableEq L]
    [DiscreteTopology L] [IsZLattice ℝ L] {ΩDual : Set E}
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume) (γ : L) (u : ℋ) :
    dualFourierSeriesEquiv L hΩDual (lp.single 2 γ u) = dualFourierEmbed L hΩDual γ u :=
  (isHilbertSum_dualFourierEmbed L hΩDual).linearIsometryEquiv_symm_apply_single (i := γ) u

theorem hasSum_dualFourierSeriesEquiv (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ΩDual : Set E} (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (w : lp (fun _ : L ↦ ℋ) 2) :
    HasSum (fun γ : L ↦ dualFourierEmbed L hΩDual γ (w γ)) (dualFourierSeriesEquiv L hΩDual w) :=
  (isHilbertSum_dualFourierEmbed L hΩDual).hasSum_linearIsometryEquiv_symm w

private lemma integrable_fourierChar_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {ΩDual : Set E}
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (F : Lp G 2 (fundamentalDomainMeasure ΩDual)) (γ : L) :
    Integrable (fun k ↦ (Real.fourierChar ⟪k, (γ : E)⟫_ℝ : ℂ) • F k)
      (fundamentalDomainMeasure ΩDual) := by
  have : IsProbabilityMeasure (fundamentalDomainMeasure ΩDual) :=
    isProbabilityMeasure_fundamentalDomainMeasure hΩDual
  have hmul : MemLp (fun k ↦ (Real.fourierChar ⟪k, (γ : E)⟫_ℝ : ℂ) • F k) 2
      (fundamentalDomainMeasure ΩDual) := by
    refine (Lp.memLp F).of_le_mul (c := 1) ?_ (.of_forall fun k ↦ by
      simp [norm_smul, Circle.norm_coe])
    exact (by fun_prop : Continuous fun k : E ↦
      (Real.fourierChar ⟪k, (γ : E)⟫_ℝ : ℂ)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable F)
  exact hmul.integrable one_le_two

theorem inner_dualFourierSeriesEquiv_symm (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {ΩDual : Set E}
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (F : Lp ℋ 2 (fundamentalDomainMeasure ΩDual)) (γ : L) (u : ℋ) :
    ⟪u, (dualFourierSeriesEquiv L hΩDual).symm F γ⟫_ℂ =
      ∫ k, ⟪u, (Real.fourierChar ⟪k, (γ : E)⟫_ℝ : ℂ) • F k⟫_ℂ
        ∂(fundamentalDomainMeasure ΩDual) := by
  classical
  have h1 : ⟪u, (dualFourierSeriesEquiv L hΩDual).symm F γ⟫_ℂ =
      ⟪lp.single 2 γ u, (dualFourierSeriesEquiv L hΩDual).symm F⟫_ℂ := by
    rw [lp.inner_single_left]
  have h2 : ⟪lp.single 2 γ u, (dualFourierSeriesEquiv L hΩDual).symm F⟫_ℂ =
      ⟪dualFourierEmbed L hΩDual γ u, F⟫_ℂ := by
    have hmap := (dualFourierSeriesEquiv L hΩDual).inner_map_map (lp.single 2 γ u)
      ((dualFourierSeriesEquiv L hΩDual).symm F)
    rw [LinearIsometryEquiv.apply_symm_apply, dualFourierSeriesEquiv_single] at hmap
    exact hmap.symm
  rw [h1, h2, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_dualFourierEmbed L hΩDual γ u] with k hk
  rw [hk, inner_smul_left, inner_smul_right, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj,
    starRingEnd_self_apply]

theorem dualFourierSeriesEquiv_symm_apply (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {ΩDual : Set E}
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (F : Lp ℋ 2 (fundamentalDomainMeasure ΩDual)) (γ : L) :
    (dualFourierSeriesEquiv L hΩDual).symm F γ =
      ∫ k, (Real.fourierChar ⟪k, (γ : E)⟫_ℝ : ℂ) • F k ∂(fundamentalDomainMeasure ΩDual) := by
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [inner_dualFourierSeriesEquiv_symm,
    ← integral_inner (integrable_fourierChar_smul L hΩDual F γ) u]

end DualFourierSeries

section ZakAndBlochL2

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- **Unitary `L²` Zak (quasiperiodic Floquet–Bloch) transform**:
`L²(E; H) ≃ₗᵢ[ℂ] L²(ΩDual, μ_{ΩDual}; L²(Ω; H))`. -/
@[expose] def zakEquiv (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume) :
    Lp H 2 (volume : Measure E) ≃ₗᵢ[ℂ]
      Lp (Lp H 2 (volume.restrict Ω)) 2 (fundamentalDomainMeasure ΩDual) :=
  (latticeTileEquiv L hΩ).trans
    (dualFourierSeriesEquiv (ℋ := Lp H 2 (volume.restrict Ω)) L hΩDual)

theorem zakEquiv_def (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume) :
    zakEquiv (H := H) L hΩ hΩDual =
      (latticeTileEquiv L hΩ).trans
        (dualFourierSeriesEquiv (ℋ := Lp H 2 (volume.restrict Ω)) L hΩDual) := by
  ext f; rfl

@[simp]
theorem zakEquiv_apply (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (f : Lp H 2 (volume : Measure E)) :
    zakEquiv (H := H) L hΩ hΩDual f =
      dualFourierSeriesEquiv L hΩDual (latticeTileEquiv L hΩ f) := by
  rfl

theorem zakEquiv_symm_apply (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (F : Lp (Lp H 2 (volume.restrict Ω)) 2 (fundamentalDomainMeasure ΩDual)) :
    (zakEquiv (H := H) L hΩ hΩDual).symm F =
      (latticeTileEquiv L hΩ).symm ((dualFourierSeriesEquiv L hΩDual).symm F) := by
  rfl

/-- Plancherel norm identity for `zakEquiv`. -/
theorem norm_zakEquiv (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (f : Lp H 2 (volume : Measure E)) :
    ‖zakEquiv L hΩ hΩDual f‖ = ‖f‖ :=
  (zakEquiv L hΩ hΩDual).norm_map f

/-- Parseval inner-product identity for `zakEquiv`. -/
theorem inner_zakEquiv (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (f g : Lp H 2 (volume : Measure E)) :
    ⟪zakEquiv L hΩ hΩDual f, zakEquiv L hΩ hΩDual g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (zakEquiv L hΩ hΩDual).inner_map_map f g

/-- **`L²` Brillouin-zone inversion on each lattice tile** for `zakEquiv`. -/
theorem latticeTileEquiv_zakEquiv_symm (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (F : Lp (Lp H 2 (volume.restrict Ω)) 2 (fundamentalDomainMeasure ΩDual)) (γ : L) :
    latticeTileEquiv L hΩ ((zakEquiv L hΩ hΩDual).symm F) γ =
      ∫ k, (Real.fourierChar ⟪k, (γ : E)⟫_ℝ : ℂ) • F k ∂(fundamentalDomainMeasure ΩDual) := by
  change latticeTileEquiv L hΩ ((latticeTileEquiv L hΩ).symm
    ((dualFourierSeriesEquiv L hΩDual).symm F)) γ = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [inner_dualFourierSeriesEquiv_symm,
    ← integral_inner (integrable_fourierChar_smul L hΩDual F γ) u]

omit [CompleteSpace H] in
private lemma memLp_blochGauge (Ω : Set E) (k : E) (u : Lp H 2 (volume.restrict Ω)) :
    MemLp (fun x ↦ (Real.fourierChar (-⟪k, x⟫_ℝ) : ℂ) • u x) 2 (volume.restrict Ω) :=
  (Lp.memLp u).of_le_mul (c := 1)
    ((by fun_prop : Continuous fun x : E ↦
      (Real.fourierChar (-⟪k, x⟫_ℝ) : ℂ)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable u))
    (.of_forall fun x ↦ by simp [norm_smul, Circle.norm_coe])

/-- Fiberwise unitary gauge operator `u ↦ (x ↦ 𝐞(-⟪k, x⟫) • u x)` on `L²(Ω; H)`. -/
def blochGauge (Ω : Set E) (k : E) :
    Lp H 2 (volume.restrict Ω) ≃ₗᵢ[ℂ] Lp H 2 (volume.restrict Ω) where
  toFun u := (memLp_blochGauge Ω k u).toLp _
  invFun v := (memLp_blochGauge Ω (-k) v).toLp _
  map_add' u₁ u₂ := by
    apply Lp.ext
    let h1 := memLp_blochGauge Ω k u₁
    let h2 := memLp_blochGauge Ω k u₂
    let h12 := memLp_blochGauge Ω k (u₁ + u₂)
    filter_upwards [h12.coeFn_toLp, Lp.coeFn_add (h1.toLp _) (h2.toLp _), h1.coeFn_toLp,
      h2.coeFn_toLp, Lp.coeFn_add u₁ u₂] with x hx1 hx2 hx3 hx4 hx5
    simp only [Pi.add_apply] at hx2 hx5
    rw [hx1, hx2, hx3, hx4, hx5, smul_add]
  map_smul' c u := by
    apply Lp.ext
    let hu := memLp_blochGauge Ω k u
    let hcu := memLp_blochGauge Ω k (c • u)
    filter_upwards [hcu.coeFn_toLp, Lp.coeFn_smul c (hu.toLp _), hu.coeFn_toLp,
      Lp.coeFn_smul c u] with x hx1 hx2 hx3 hx4
    simp only [RingHom.id_apply, Pi.smul_apply] at hx2 hx4 ⊢
    rw [hx1, hx2, hx3, hx4, smul_comm]
  left_inv u := by
    apply Lp.ext
    let hu := memLp_blochGauge Ω k u
    let hinv := memLp_blochGauge Ω (-k) (hu.toLp _)
    filter_upwards [hinv.coeFn_toLp, hu.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
    simp [smul_smul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_neg_left]
  right_inv v := by
    apply Lp.ext
    let hv := memLp_blochGauge Ω (-k) v
    let hfwd := memLp_blochGauge Ω k (hv.toLp _)
    filter_upwards [hfwd.coeFn_toLp, hv.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
    simp [smul_smul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_neg_left]
  norm_map' u := by
    change ‖(memLp_blochGauge Ω k u).toLp _‖ = ‖u‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae
      (memLp_blochGauge Ω k u).aestronglyMeasurable
      (Lp.aestronglyMeasurable u) (.of_forall fun x ↦ ?_)
    simp [norm_smul, Circle.norm_coe]

omit [CompleteSpace H] in
theorem coeFn_blochGauge (Ω : Set E) (k : E) (u : Lp H 2 (volume.restrict Ω)) :
    ⇑(blochGauge Ω k u) =ᵐ[volume.restrict Ω]
      fun x ↦ (Real.fourierChar (-⟪k, x⟫_ℝ) : ℂ) • u x :=
  (memLp_blochGauge Ω k u).coeFn_toLp

omit [CompleteSpace H] in
theorem coeFn_blochGauge_symm (Ω : Set E) (k : E) (v : Lp H 2 (volume.restrict Ω)) :
    ⇑((blochGauge Ω k).symm v) =ᵐ[volume.restrict Ω]
      fun x ↦ (Real.fourierChar ⟪k, x⟫_ℝ : ℂ) • v x := by
  filter_upwards [(memLp_blochGauge Ω (-k) v).coeFn_toLp] with x hx
  change ((memLp_blochGauge Ω (-k) v).toLp _ : E → H) x = _
  rw [hx, inner_neg_left, neg_neg]

omit [CompleteSpace H] in
@[simp]
theorem blochGauge_symm (Ω : Set E) (k : E) :
    (blochGauge (H := H) Ω k).symm = blochGauge Ω (-k) := by
  refine LinearIsometryEquiv.ext fun v ↦ Lp.ext ?_
  filter_upwards [coeFn_blochGauge_symm Ω k v, coeFn_blochGauge Ω (-k) v] with x h1 h2
  rw [h1, h2, inner_neg_left, neg_neg]

omit [CompleteSpace H] in
@[simp]
theorem blochGauge_zero (Ω : Set E) :
    blochGauge (H := H) Ω 0 = LinearIsometryEquiv.refl ℂ (Lp H 2 (volume.restrict Ω)) := by
  refine LinearIsometryEquiv.ext fun u ↦ Lp.ext ?_
  filter_upwards [coeFn_blochGauge Ω 0 u] with x hx
  simp [hx]

omit [CompleteSpace H] in
theorem blochGauge_trans (Ω : Set E) (k₁ k₂ : E) :
    (blochGauge (H := H) Ω k₁).trans (blochGauge Ω k₂) = blochGauge Ω (k₁ + k₂) := by
  refine LinearIsometryEquiv.ext fun u ↦ Lp.ext ?_
  filter_upwards [coeFn_blochGauge Ω k₂ (blochGauge Ω k₁ u), coeFn_blochGauge Ω k₁ u,
    coeFn_blochGauge Ω (k₁ + k₂) u] with x h1 h2 h3
  rw [LinearIsometryEquiv.trans_apply, h1, h2, h3, smul_smul, ← Circle.coe_mul,
    ← AddChar.map_add_eq_mul, inner_add_left]
  congr 3; ring

omit [CompleteSpace H] in
theorem norm_blochGauge (Ω : Set E) (k : E) (u : Lp H 2 (volume.restrict Ω)) :
    ‖blochGauge Ω k u‖ = ‖u‖ :=
  (blochGauge Ω k).norm_map u

omit [CompleteSpace H] in
theorem inner_blochGauge (Ω : Set E) (k : E) (u v : Lp H 2 (volume.restrict Ω)) :
    ⟪blochGauge Ω k u, blochGauge Ω k v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (blochGauge Ω k).inner_map_map u v

omit [CompleteSpace H] in
/-- The map `k ↦ blochGauge Ω k u` is strongly continuous in `k : E` for every `u ∈ L²(Ω; H)`. -/
theorem continuous_blochGauge_apply (Ω : Set E) (u : Lp H 2 (volume.restrict Ω)) :
    Continuous fun k : E ↦ blochGauge Ω k u := by
  rw [continuous_iff_seqContinuous]
  intro seq k₀ hk
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n ↦ ‖blochGauge Ω (seq n) u - blochGauge Ω k₀ u‖ ^ 2)
      atTop (𝓝 0) := by
    have heq (n : ℕ) : ‖blochGauge Ω (seq n) u - blochGauge Ω k₀ u‖ ^ 2 =
        ∫ x in Ω, ‖((Real.fourierChar (-⟪seq n, x⟫_ℝ) : ℂ) -
          (Real.fourierChar (-⟪k₀, x⟫_ℝ) : ℂ)) • u x‖ ^ 2 ∂volume := by
      have hre : RCLike.re ⟪blochGauge Ω (seq n) u - blochGauge Ω k₀ u,
          blochGauge Ω (seq n) u - blochGauge Ω k₀ u⟫_ℂ =
          ‖blochGauge Ω (seq n) u - blochGauge Ω k₀ u‖ ^ 2 := by
        rw [inner_self_eq_norm_sq]
      rw [← hre, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (blochGauge Ω (seq n) u) (blochGauge Ω k₀ u),
        coeFn_blochGauge Ω (seq n) u, coeFn_blochGauge Ω k₀ u] with x hsub h1 h2
      have hpt : (blochGauge Ω (seq n) u - blochGauge Ω k₀ u) x =
          ((Real.fourierChar (-⟪seq n, x⟫_ℝ) : ℂ) -
            (Real.fourierChar (-⟪k₀, x⟫_ℝ) : ℂ)) • u x := by
        rw [hsub, Pi.sub_apply, h1, h2, sub_smul]
      rw [hpt, inner_self_eq_norm_sq]
    simp_rw [heq]
    have hbound : Integrable (fun x ↦ 4 * ‖u x‖ ^ 2) (volume.restrict Ω) :=
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)).const_mul 4
    have hdom : Tendsto (fun n ↦ ∫ x in Ω, ‖((Real.fourierChar (-⟪seq n, x⟫_ℝ) : ℂ) -
        (Real.fourierChar (-⟪k₀, x⟫_ℝ) : ℂ)) • u x‖ ^ 2 ∂volume) atTop
        (𝓝 (∫ _ in Ω, (0 : ℝ) ∂volume)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ 4 * ‖u x‖ ^ 2)
        (fun n ↦ ?_) hbound (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
      · have hcont : Continuous fun x : E ↦
            (Real.fourierChar (-⟪seq n, x⟫_ℝ) : ℂ) - (Real.fourierChar (-⟪k₀, x⟫_ℝ) : ℂ) := by
          fun_prop
        exact (hcont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u)).norm.pow 2
      · rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, mul_pow]
        have hle : ‖(Real.fourierChar (-⟪seq n, x⟫_ℝ) : ℂ) -
            (Real.fourierChar (-⟪k₀, x⟫_ℝ) : ℂ)‖ ^ 2 ≤ 4 := by
          have htri : ‖(Real.fourierChar (-⟪seq n, x⟫_ℝ) : ℂ) -
              (Real.fourierChar (-⟪k₀, x⟫_ℝ) : ℂ)‖ ≤ 2 :=
            (norm_sub_le _ _).trans (by simp [Circle.norm_coe]; norm_num)
          nlinarith [norm_nonneg ((Real.fourierChar (-⟪seq n, x⟫_ℝ) : ℂ) -
            (Real.fourierChar (-⟪k₀, x⟫_ℝ) : ℂ))]
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      · have hchar : Tendsto (fun n ↦ (Real.fourierChar (-⟪seq n, x⟫_ℝ) : ℂ)) atTop
            (𝓝 (Real.fourierChar (-⟪k₀, x⟫_ℝ) : ℂ)) :=
          ((by fun_prop : Continuous fun k : E ↦
            (Real.fourierChar (-⟪k, x⟫_ℝ) : ℂ)).continuousAt.tendsto).comp hk
        have hdiff : Tendsto (fun n ↦ (Real.fourierChar (-⟪seq n, x⟫_ℝ) : ℂ) -
            (Real.fourierChar (-⟪k₀, x⟫_ℝ) : ℂ)) atTop
            (𝓝 ((Real.fourierChar (-⟪k₀, x⟫_ℝ) : ℂ) -
              (Real.fourierChar (-⟪k₀, x⟫_ℝ) : ℂ))) :=
          hchar.sub tendsto_const_nhds
        rw [sub_self] at hdiff
        simpa using ((hdiff.smul_const (u x)).norm.pow 2)
    simpa using hdom
  have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖blochGauge Ω (seq n) u - blochGauge Ω k₀ u‖ ^ 2))
      atTop (𝓝 (Real.sqrt 0)) := hsq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

omit [CompleteSpace H] in
/-- Strong measurability of the unitary `blochGauge` fiber field. -/
lemma isStronglyMeasurableOpField_blochGauge (Ω : Set E) (ΩDual : Set E) :
    ContinuousLinearMap.IsStronglyMeasurableOpField (fundamentalDomainMeasure ΩDual)
      (fun k : E ↦ (blochGauge (H := H) Ω k).toLinearIsometry.toContinuousLinearMap) :=
  ⟨fun u ↦ (continuous_blochGauge_apply Ω u).aestronglyMeasurable,
    1, .of_forall fun k ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      simp⟩

omit [CompleteSpace H] in
/-- Strong measurability of the inverse `blochGauge` fiber field. -/
lemma isStronglyMeasurableOpField_blochGauge_neg (Ω : Set E) (ΩDual : Set E) :
    ContinuousLinearMap.IsStronglyMeasurableOpField (fundamentalDomainMeasure ΩDual)
      (fun k : E ↦ (blochGauge (H := H) Ω (-k)).toLinearIsometry.toContinuousLinearMap) :=
  ⟨fun u ↦ ((continuous_blochGauge_apply Ω u).comp continuous_neg).aestronglyMeasurable,
    1, .of_forall fun k ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      simp⟩

/-- Unitary gauge equivalence on the direct integral `L²(ΩDual, μ_{ΩDual}; L²(Ω; H))`,
intertwining the quasiperiodic Zak transform and the periodic Gelfand–Bloch transform. -/
def directIntegralGauge (Ω ΩDual : Set E) :
    Lp (Lp H 2 (volume.restrict Ω)) 2 (fundamentalDomainMeasure ΩDual) ≃ₗᵢ[ℂ]
      Lp (Lp H 2 (volume.restrict Ω)) 2 (fundamentalDomainMeasure ΩDual) :=
  let T := ContinuousLinearMap.strongDecomposableOp (fundamentalDomainMeasure ΩDual)
    (fun k : E ↦ (blochGauge (H := H) Ω k).toLinearIsometry.toContinuousLinearMap)
    (isStronglyMeasurableOpField_blochGauge Ω ΩDual)
  let S := ContinuousLinearMap.strongDecomposableOp (fundamentalDomainMeasure ΩDual)
    (fun k : E ↦ (blochGauge (H := H) Ω (-k)).toLinearIsometry.toContinuousLinearMap)
    (isStronglyMeasurableOpField_blochGauge_neg Ω ΩDual)
  { toLinearMap := T.toLinearMap
    invFun := S
    left_inv := fun F ↦ Lp.ext <| by
      filter_upwards [ContinuousLinearMap.strongDecomposableOp_apply_ae _ _ (T F),
        ContinuousLinearMap.strongDecomposableOp_apply_ae _ _ F] with k h1 h2
      change (S (T F) : E → Lp H 2 (volume.restrict Ω)) k = F k
      rw [h1, h2]
      change blochGauge Ω (-k) (blochGauge Ω k (F k)) = F k
      rw [← blochGauge_symm]
      exact (blochGauge Ω k).left_inv (F k)
    right_inv := fun G ↦ Lp.ext <| by
      filter_upwards [ContinuousLinearMap.strongDecomposableOp_apply_ae _ _ (S G),
        ContinuousLinearMap.strongDecomposableOp_apply_ae _ _ G] with k h1 h2
      change (T (S G) : E → Lp H 2 (volume.restrict Ω)) k = G k
      rw [h1, h2]
      change blochGauge Ω k (blochGauge Ω (-k) (G k)) = G k
      rw [← blochGauge_symm]
      exact (blochGauge Ω k).right_inv (G k)
    norm_map' := fun F ↦ by
      have hae := ContinuousLinearMap.strongDecomposableOp_apply_ae
        (μ := fundamentalDomainMeasure ΩDual)
        (fun k : E ↦ (blochGauge (H := H) Ω k).toLinearIsometry.toContinuousLinearMap)
        (isStronglyMeasurableOpField_blochGauge Ω ΩDual) F
      have hnorm : eLpNorm (⇑(T F)) 2 (fundamentalDomainMeasure ΩDual) =
          eLpNorm (⇑F) 2 (fundamentalDomainMeasure ΩDual) := by
        refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (T F)) (Lp.aestronglyMeasurable F)
          (hae.mono fun k hk ↦ ?_)
        change ‖(T F : E → Lp H 2 (volume.restrict Ω)) k‖ = ‖F k‖
        rw [hk]
        exact (blochGauge Ω k).norm_map (F k)
      change ‖T F‖ = ‖F‖
      rw [Lp.norm_def, hnorm, ← Lp.norm_def] }

omit [CompleteSpace H] in
theorem directIntegralGauge_apply (Ω ΩDual : Set E)
    (F : Lp (Lp H 2 (volume.restrict Ω)) 2 (fundamentalDomainMeasure ΩDual)) :
    directIntegralGauge Ω ΩDual F =
      ContinuousLinearMap.strongDecomposableOp (fundamentalDomainMeasure ΩDual)
        (fun k : E ↦ (blochGauge (H := H) Ω k).toLinearIsometry.toContinuousLinearMap)
        (isStronglyMeasurableOpField_blochGauge Ω ΩDual) F := by
  rfl

omit [CompleteSpace H] in
theorem directIntegralGauge_symm_apply (Ω ΩDual : Set E)
    (G : Lp (Lp H 2 (volume.restrict Ω)) 2 (fundamentalDomainMeasure ΩDual)) :
    (directIntegralGauge (H := H) Ω ΩDual).symm G =
      ContinuousLinearMap.strongDecomposableOp (fundamentalDomainMeasure ΩDual)
        (fun k : E ↦ (blochGauge (H := H) Ω (-k)).toLinearIsometry.toContinuousLinearMap)
        (isStronglyMeasurableOpField_blochGauge_neg Ω ΩDual) G := by
  rfl

omit [CompleteSpace H] in
theorem norm_directIntegralGauge (Ω ΩDual : Set E)
    (F : Lp (Lp H 2 (volume.restrict Ω)) 2 (fundamentalDomainMeasure ΩDual)) :
    ‖directIntegralGauge Ω ΩDual F‖ = ‖F‖ :=
  (directIntegralGauge Ω ΩDual).norm_map F

omit [CompleteSpace H] in
theorem inner_directIntegralGauge (Ω ΩDual : Set E)
    (F G : Lp (Lp H 2 (volume.restrict Ω)) 2 (fundamentalDomainMeasure ΩDual)) :
    ⟪directIntegralGauge Ω ΩDual F, directIntegralGauge Ω ΩDual G⟫_ℂ = ⟪F, G⟫_ℂ :=
  (directIntegralGauge Ω ΩDual).inner_map_map F G

omit [CompleteSpace H] in
theorem coeFn_directIntegralGauge (Ω ΩDual : Set E)
    (F : Lp (Lp H 2 (volume.restrict Ω)) 2 (fundamentalDomainMeasure ΩDual)) :
    ∀ᵐ k ∂(fundamentalDomainMeasure ΩDual),
      directIntegralGauge Ω ΩDual F k = blochGauge Ω k (F k) :=
  ContinuousLinearMap.strongDecomposableOp_apply_ae
    (fun k : E ↦ (blochGauge (H := H) Ω k).toLinearIsometry.toContinuousLinearMap)
    (isStronglyMeasurableOpField_blochGauge Ω ΩDual) F

omit [CompleteSpace H] in
theorem coeFn_directIntegralGauge_symm (Ω ΩDual : Set E)
    (G : Lp (Lp H 2 (volume.restrict Ω)) 2 (fundamentalDomainMeasure ΩDual)) :
    ∀ᵐ k ∂(fundamentalDomainMeasure ΩDual),
      (directIntegralGauge Ω ΩDual).symm G k = (blochGauge Ω k).symm (G k) := by
  have hae := ContinuousLinearMap.strongDecomposableOp_apply_ae
    (fun k : E ↦ (blochGauge (H := H) Ω (-k)).toLinearIsometry.toContinuousLinearMap)
    (isStronglyMeasurableOpField_blochGauge_neg Ω ΩDual) G
  refine hae.mono fun k hk ↦ ?_
  rw [blochGauge_symm]
  exact hk

/-- **Unitary `L²` periodic Gelfand–Bloch transform**:
`L²(E; H) ≃ₗᵢ[ℂ] L²(ΩDual, μ_{ΩDual}; L²(Ω; H))`. -/
@[expose] def gelfandBlochEquiv (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume) :
    Lp H 2 (volume : Measure E) ≃ₗᵢ[ℂ]
      Lp (Lp H 2 (volume.restrict Ω)) 2 (fundamentalDomainMeasure ΩDual) :=
  (zakEquiv L hΩ hΩDual).trans (directIntegralGauge Ω ΩDual)

theorem gelfandBlochEquiv_def (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume) :
    gelfandBlochEquiv (H := H) L hΩ hΩDual =
      (zakEquiv L hΩ hΩDual).trans (directIntegralGauge Ω ΩDual) := by
  ext f; rfl

@[simp]
theorem gelfandBlochEquiv_apply (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (f : Lp H 2 (volume : Measure E)) :
    gelfandBlochEquiv (H := H) L hΩ hΩDual f =
      directIntegralGauge Ω ΩDual (zakEquiv L hΩ hΩDual f) := by
  rfl

theorem gelfandBlochEquiv_symm_apply (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (F : Lp (Lp H 2 (volume.restrict Ω)) 2 (fundamentalDomainMeasure ΩDual)) :
    (gelfandBlochEquiv (H := H) L hΩ hΩDual).symm F =
      (zakEquiv L hΩ hΩDual).symm ((directIntegralGauge Ω ΩDual).symm F) := by
  rfl

/-- Plancherel norm identity for `gelfandBlochEquiv`. -/
theorem norm_gelfandBlochEquiv (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (f : Lp H 2 (volume : Measure E)) :
    ‖gelfandBlochEquiv L hΩ hΩDual f‖ = ‖f‖ :=
  (gelfandBlochEquiv L hΩ hΩDual).norm_map f

/-- Parseval inner-product identity for `gelfandBlochEquiv`. -/
theorem inner_gelfandBlochEquiv (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (f g : Lp H 2 (volume : Measure E)) :
    ⟪gelfandBlochEquiv L hΩ hΩDual f, gelfandBlochEquiv L hΩ hΩDual g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (gelfandBlochEquiv L hΩ hΩDual).inner_map_map f g

/-- **Unnormalized Lebesgue Brillouin-zone Zak equivalence**:
`L²(E; H) ≃ₗᵢ[ℂ] L²(ΩDual, vol|_{ΩDual}; L²(Ω; H))`. -/
@[expose] def zakEquivVolume (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume) :
    Lp H 2 (volume : Measure E) ≃ₗᵢ[ℂ]
      Lp (Lp H 2 (volume.restrict Ω)) 2 (volume.restrict ΩDual) :=
  (zakEquiv L hΩ hΩDual).trans (fundamentalDomainMeasureL2Equiv (ZLattice.dual L) hΩDual)

theorem zakEquivVolume_def (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume) :
    zakEquivVolume (H := H) L hΩ hΩDual =
      (zakEquiv L hΩ hΩDual).trans
        (fundamentalDomainMeasureL2Equiv (F := Lp H 2 (volume.restrict Ω))
          (ZLattice.dual L) hΩDual) := by
  ext f; rfl

theorem zakEquivVolume_apply (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (f : Lp H 2 (volume : Measure E)) :
    zakEquivVolume (H := H) L hΩ hΩDual f =
      fundamentalDomainMeasureL2Equiv (ZLattice.dual L) hΩDual (zakEquiv L hΩ hΩDual f) := by
  rfl

theorem zakEquivVolume_symm_apply (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (F : Lp (Lp H 2 (volume.restrict Ω)) 2 (volume.restrict ΩDual)) :
    (zakEquivVolume (H := H) L hΩ hΩDual).symm F =
      (zakEquiv L hΩ hΩDual).symm
        ((fundamentalDomainMeasureL2Equiv (ZLattice.dual L) hΩDual).symm F) := by
  rfl

/-- Plancherel norm identity for `zakEquivVolume`. -/
theorem norm_zakEquivVolume (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (f : Lp H 2 (volume : Measure E)) :
    ‖zakEquivVolume L hΩ hΩDual f‖ = ‖f‖ :=
  (zakEquivVolume L hΩ hΩDual).norm_map f

/-- Parseval inner-product identity for `zakEquivVolume`. -/
theorem inner_zakEquivVolume (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (f g : Lp H 2 (volume : Measure E)) :
    ⟪zakEquivVolume L hΩ hΩDual f, zakEquivVolume L hΩ hΩDual g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (zakEquivVolume L hΩ hΩDual).inner_map_map f g

/-- **Unnormalized Lebesgue Brillouin-zone periodic Gelfand–Bloch equivalence**:
`L²(E; H) ≃ₗᵢ[ℂ] L²(ΩDual, vol|_{ΩDual}; L²(Ω; H))`. -/
@[expose] def gelfandBlochEquivVolume (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume) :
    Lp H 2 (volume : Measure E) ≃ₗᵢ[ℂ]
      Lp (Lp H 2 (volume.restrict Ω)) 2 (volume.restrict ΩDual) :=
  (gelfandBlochEquiv L hΩ hΩDual).trans
    (fundamentalDomainMeasureL2Equiv (F := Lp H 2 (volume.restrict Ω)) (ZLattice.dual L) hΩDual)

theorem gelfandBlochEquivVolume_def (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume) :
    gelfandBlochEquivVolume (H := H) L hΩ hΩDual =
      (gelfandBlochEquiv L hΩ hΩDual).trans
        (fundamentalDomainMeasureL2Equiv (F := Lp H 2 (volume.restrict Ω))
          (ZLattice.dual L) hΩDual) := by
  ext f; rfl

theorem gelfandBlochEquivVolume_apply (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (f : Lp H 2 (volume : Measure E)) :
    gelfandBlochEquivVolume (H := H) L hΩ hΩDual f =
      fundamentalDomainMeasureL2Equiv (ZLattice.dual L) hΩDual
        (gelfandBlochEquiv L hΩ hΩDual f) := by
  rfl

theorem gelfandBlochEquivVolume_symm_apply (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (F : Lp (Lp H 2 (volume.restrict Ω)) 2 (volume.restrict ΩDual)) :
    (gelfandBlochEquivVolume (H := H) L hΩ hΩDual).symm F =
      (gelfandBlochEquiv L hΩ hΩDual).symm
        ((fundamentalDomainMeasureL2Equiv (ZLattice.dual L) hΩDual).symm F) := by
  rfl

/-- Plancherel norm identity for `gelfandBlochEquivVolume`. -/
theorem norm_gelfandBlochEquivVolume (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (f : Lp H 2 (volume : Measure E)) :
    ‖gelfandBlochEquivVolume L hΩ hΩDual f‖ = ‖f‖ :=
  (gelfandBlochEquivVolume L hΩ hΩDual).norm_map f

/-- Parseval inner-product identity for `gelfandBlochEquivVolume`. -/
theorem inner_gelfandBlochEquivVolume (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume)
    (f g : Lp H 2 (volume : Measure E)) :
    ⟪gelfandBlochEquivVolume L hΩ hΩDual f, gelfandBlochEquivVolume L hΩ hΩDual g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (gelfandBlochEquivVolume L hΩ hΩDual).inner_map_map f g

end ZakAndBlochL2

section L1L2Agreement

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

private def lpTwoToLpOneCLM (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume) :
    Lp H 2 (volume.restrict Ω) →L[ℂ] Lp H 1 (volume.restrict Ω) :=
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using volume_fundamentalDomain_lt_top hΩ⟩
  let toL1 : Lp H 2 (volume.restrict Ω) →ₗ[ℂ] Lp H 1 (volume.restrict Ω) :=
    { toFun := fun u ↦ ((Lp.memLp u).mono_exponent one_le_two).toLp u
      map_add' := fun u v ↦ by
        apply Lp.ext
        let hu := (Lp.memLp u).mono_exponent one_le_two
        let hv := (Lp.memLp v).mono_exponent one_le_two
        let huv := (Lp.memLp (u + v)).mono_exponent one_le_two
        filter_upwards [huv.coeFn_toLp, Lp.coeFn_add (hu.toLp _) (hv.toLp _), hu.coeFn_toLp,
          hv.coeFn_toLp, Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5
        rw [h1, h2, h3, h4, h5]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        let hu := (Lp.memLp u).mono_exponent one_le_two
        let hcu := (Lp.memLp (c • u)).mono_exponent one_le_two
        filter_upwards [hcu.coeFn_toLp, Lp.coeFn_smul c (hu.toLp _), hu.coeFn_toLp,
          Lp.coeFn_smul c u] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply] at h2 h4 ⊢
        rw [h1, h2, h3, h4] }
  let C : ℝ := ((volume.restrict Ω) Set.univ ^ (1 / (1 : ℝ) - 1 / (2 : ℝ))).toReal
  toL1.mkContinuous C fun u ↦ by
    change ‖((Lp.memLp u).mono_exponent one_le_two).toLp u‖ ≤ C * ‖u‖
    rw [Lp.norm_toLp, Lp.norm_def]
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two
      (Lp.aestronglyMeasurable u)
    rw [ENNReal.toReal_one, ENNReal.toReal_ofNat] at hle
    have hfin : (volume.restrict Ω) Set.univ ≠ ∞ := by
      simpa using (volume_fundamentalDomain_lt_top hΩ).ne
    have hle_toReal := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin).ne) hle
    simpa only [ENNReal.toReal_mul, C, mul_comm] using hle_toReal

omit [CompleteSpace H] in
private lemma coeFn_lpTwoToLpOneCLM (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω : Set E} (hΩ : IsAddFundamentalDomain L Ω volume) (u : Lp H 2 (volume.restrict Ω)) :
    ⇑(lpTwoToLpOneCLM L hΩ u) =ᵐ[volume.restrict Ω] u :=
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using volume_fundamentalDomain_lt_top hΩ⟩
  ((Lp.memLp u).mono_exponent one_le_two).coeFn_toLp

/-- **Agreement of the `L²` Zak transform with the pointwise series on `L¹ ∩ L²`**: if
`f : E → H` is both integrable and square-integrable on `E`, then for a.e. `k ∈ ΩDual` the
`L²(Ω; H)` fiber `zakEquiv L hΩ hΩDual (hf₂.toLp f) k` equals `zakTransform L f k` a.e. on `Ω`. -/
theorem zakEquiv_coeFn_of_memLp (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume) {f : E → H}
    (hf₁ : Integrable f (volume : Measure E)) (hf₂ : MemLp f 2 (volume : Measure E)) :
    ∀ᵐ k ∂(fundamentalDomainMeasure ΩDual),
      ⇑(zakEquiv L hΩ hΩDual (hf₂.toLp f) k) =ᵐ[volume.restrict Ω] zakTransform L f k := by
  obtain ⟨_, _, _⟩ := latticeInstances L
  have : IsProbabilityMeasure (fundamentalDomainMeasure ΩDual) :=
    isProbabilityMeasure_fundamentalDomainMeasure hΩDual
  let fLp : Lp H 2 (volume : Measure E) := hf₂.toLp f
  let toL1 : Lp H 2 (volume.restrict Ω) →L[ℂ] Lp H 1 (volume.restrict Ω) :=
    lpTwoToLpOneCLM L hΩ
  let T : Lp (Lp H 2 (volume.restrict Ω)) 2 (fundamentalDomainMeasure ΩDual) →L[ℂ]
      Lp (Lp H 1 (volume.restrict Ω)) 2 (fundamentalDomainMeasure ΩDual) :=
    toL1.compLpL 2 (fundamentalDomainMeasure ΩDual)
  let u : L → Lp H 2 (volume.restrict Ω) := fun γ ↦ latticeTileEquiv L hΩ fLp γ
  have hu_ae (γ : L) : ⇑(u γ) =ᵐ[volume.restrict Ω] fun x ↦ f (x + (γ : E)) := by
    refine (coeFn_latticeTileEquiv_apply L hΩ fLp γ).trans ?_
    exact ae_restrict_of_ae
      ((measurePreserving_add_right (volume : Measure E) (γ : E)).quasiMeasurePreserving.ae_eq_comp
        hf₂.coeFn_toLp)
  have hT_embed (γ : L) : T (dualFourierEmbed L hΩDual γ (u γ)) =
      dualFourierEmbed L hΩDual γ (toL1 (u γ)) := by
    apply Lp.ext
    filter_upwards [toL1.coeFn_compLpL (dualFourierEmbed L hΩDual γ (u γ)),
      coeFn_dualFourierEmbed L hΩDual γ (u γ),
      coeFn_dualFourierEmbed L hΩDual γ (toL1 (u γ))] with k h1 h2 h3
    rw [h1, h2, h3, map_smul]
  have henorm_sum : ∑' γ : L, ‖T (dualFourierEmbed L hΩDual γ (u γ))‖ₑ ≠ ∞ := by
    have hterm (γ : L) :
        ‖T (dualFourierEmbed L hΩDual γ (u γ))‖ₑ = ∫⁻ x in Ω, ‖f ((γ : E) + x)‖ₑ ∂volume := by
      rw [hT_embed, eNorm_eq_nnNorm, LinearIsometry.nnNorm_map, ← eNorm_eq_nnNorm, Lp.eNorm_def,
        eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
      refine lintegral_congr_ae ?_
      filter_upwards [(coeFn_lpTwoToLpOneCLM L hΩ (u γ)).trans (hu_ae γ)] with x hx
      rw [hx, add_comm]
    simp_rw [hterm]
    have htot : ∑' γ : L, ∫⁻ x in Ω, ‖f ((γ : E) + x)‖ₑ ∂volume =
        ∫⁻ y, ‖f y‖ₑ ∂(volume : Measure E) := by
      rw [hΩ.lintegral_eq_tsum'' (fun y ↦ ‖f y‖ₑ)]
      simp [Submodule.vadd_def, vadd_eq_add]
    rw [htot]
    exact hf₁.2.ne
  have hhas : HasSum (fun γ : L ↦ T (dualFourierEmbed L hΩDual γ (u γ)))
      (T (zakEquiv L hΩ hΩDual fLp)) := by
    change HasSum (fun γ : L ↦ T (dualFourierEmbed L hΩDual γ (u γ)))
      (T (dualFourierSeriesEquiv L hΩDual (latticeTileEquiv L hΩ fLp)))
    exact (hasSum_dualFourierSeriesEquiv L hΩDual (latticeTileEquiv L hΩ fLp)).map T T.continuous
  have htsum_eq : T (zakEquiv L hΩ hΩDual fLp) =
      ∑' γ : L, T (dualFourierEmbed L hΩDual γ (u γ)) := hhas.tsum_eq.symm
  have hae_k : (fun k ↦ toL1 (zakEquiv L hΩ hΩDual fLp k)) =ᵐ[fundamentalDomainMeasure ΩDual]
      fun k ↦ ∑' γ : L,
        (T (dualFourierEmbed L hΩDual γ (u γ)) : E → Lp H 1 (volume.restrict Ω)) k := by
    have hae1 := (toL1.coeFn_compLpL (zakEquiv L hΩ hΩDual fLp)).symm
    have hae2 := Lp.coeFn_tsum henorm_sum
    rw [← htsum_eq] at hae2
    exact hae1.trans hae2
  have hterms_k : ∀ᵐ k ∂(fundamentalDomainMeasure ΩDual), ∀ γ : L,
      (T (dualFourierEmbed L hΩDual γ (u γ)) : E → Lp H 1 (volume.restrict Ω)) k =
        (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • toL1 (u γ) := by
    rw [ae_all_iff]
    intro γ
    filter_upwards [toL1.coeFn_compLpL (dualFourierEmbed L hΩDual γ (u γ)),
      coeFn_dualFourierEmbed L hΩDual γ (u γ)] with k h1 h2
    rw [h1, h2, map_smul]
  filter_upwards [hae_k, hterms_k] with k hk_tsum hk_terms
  have hk_L1 : toL1 (zakEquiv L hΩ hΩDual fLp k) =
      ∑' γ : L, (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • toL1 (u γ) := by
    rw [hk_tsum]
    exact tsum_congr fun γ ↦ hk_terms γ
  have hk_enorm : ∑' γ : L, ‖(Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • toL1 (u γ)‖ₑ ≠ ∞ := by
    have hsame (γ : L) : ‖(Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • toL1 (u γ)‖ₑ =
        ‖T (dualFourierEmbed L hΩDual γ (u γ))‖ₑ := by
      rw [hT_embed]
      simp only [eNorm_eq_nnNorm, LinearIsometry.nnNorm_map, nnNorm_smul, ENNReal.coe_mul]
      have h1 : (‖(Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ)‖₊ : ℝ≥0∞) = 1 :=
        ENNReal.coe_eq_one.mpr (NNReal.coe_inj.mp (Circle.norm_coe _))
      rw [h1, one_mul]
    simp_rw [hsame]
    exact henorm_sum
  have hk_ae_x := Lp.coeFn_tsum hk_enorm
  have hk_term_x : ∀ᵐ x ∂(volume.restrict Ω), ∀ γ : L,
      ⇑((Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • toL1 (u γ)) x =
        (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) • f (x + (γ : E)) := by
    rw [ae_all_iff]
    intro γ
    filter_upwards [Lp.coeFn_smul (Real.fourierChar (-⟪k, (γ : E)⟫_ℝ) : ℂ) (toL1 (u γ)),
      coeFn_lpTwoToLpOneCLM L hΩ (u γ), hu_ae γ] with x h1 h2 h3
    rw [h1, Pi.smul_apply, h2, h3]
  filter_upwards [coeFn_lpTwoToLpOneCLM L hΩ (zakEquiv L hΩ hΩDual fLp k), hk_ae_x,
    hk_term_x] with x hx1 hx2 hx3
  rw [← hx1, hk_L1, hx2]
  simp_rw [hx3]
  rfl

/-- **Agreement of the `L²` periodic Gelfand–Bloch transform with the pointwise series on
`L¹ ∩ L²`**. -/
theorem gelfandBlochEquiv_coeFn_of_memLp (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume) {f : E → H}
    (hf₁ : Integrable f (volume : Measure E)) (hf₂ : MemLp f 2 (volume : Measure E)) :
    ∀ᵐ k ∂(fundamentalDomainMeasure ΩDual),
      ⇑(gelfandBlochEquiv L hΩ hΩDual (hf₂.toLp f) k) =ᵐ[volume.restrict Ω]
        gelfandBlochTransform L f k := by
  filter_upwards [coeFn_directIntegralGauge Ω ΩDual (zakEquiv L hΩ hΩDual (hf₂.toLp f)),
    zakEquiv_coeFn_of_memLp L hΩ hΩDual hf₁ hf₂] with k hk_gauge hk_zak
  have h1 : gelfandBlochEquiv L hΩ hΩDual (hf₂.toLp f) k =
      blochGauge Ω k (zakEquiv L hΩ hΩDual (hf₂.toLp f) k) := hk_gauge
  rw [h1]
  filter_upwards [coeFn_blochGauge Ω k (zakEquiv L hΩ hΩDual (hf₂.toLp f) k), hk_zak]
    with x hx1 hx2
  rw [hx1, hx2, gelfandBlochTransform_eq_fourierChar_smul_zakTransform]

/-- On Schwartz space `𝓢(E, H)`, the `L²` Zak transform agrees a.e. with `zakTransform`. -/
theorem zakEquiv_coeFn_schwartz (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume) (f : 𝓢(E, H)) :
    ∀ᵐ k ∂(fundamentalDomainMeasure ΩDual),
      ⇑(zakEquiv L hΩ hΩDual ((f.memLp 2).toLp f) k) =ᵐ[volume.restrict Ω]
        zakTransform L (f : E → H) k :=
  zakEquiv_coeFn_of_memLp L hΩ hΩDual f.integrable (f.memLp 2)

/-- On Schwartz space `𝓢(E, H)`, the `L²` periodic Gelfand–Bloch transform agrees a.e. with
`gelfandBlochTransform`. -/
theorem gelfandBlochEquiv_coeFn_schwartz (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume) (f : 𝓢(E, H)) :
    ∀ᵐ k ∂(fundamentalDomainMeasure ΩDual),
      ⇑(gelfandBlochEquiv L hΩ hΩDual ((f.memLp 2).toLp f) k) =ᵐ[volume.restrict Ω]
        gelfandBlochTransform L (f : E → H) k :=
  gelfandBlochEquiv_coeFn_of_memLp L hΩ hΩDual f.integrable (f.memLp 2)

/-- Agreement of the unnormalized `L²` Zak transform `zakEquivVolume` with the pointwise series
(scaled by `√(covol(L))`) on `L¹ ∩ L²`. -/
theorem zakEquivVolume_coeFn_of_memLp (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume) {f : E → H}
    (hf₁ : Integrable f (volume : Measure E)) (hf₂ : MemLp f 2 (volume : Measure E)) :
    ∀ᵐ k ∂(volume.restrict ΩDual),
      ⇑(zakEquivVolume L hΩ hΩDual (hf₂.toLp f) k) =ᵐ[volume.restrict Ω]
        fun x ↦ (Real.sqrt (ZLattice.covolume L volume) : ℂ) • zakTransform L f k x := by
  have hzak := (ae_fundamentalDomainMeasure_iff hΩDual).mp
    (zakEquiv_coeFn_of_memLp L hΩ hΩDual hf₁ hf₂)
  filter_upwards [fundamentalDomainMeasureL2Equiv_coeFn (F := Lp H 2 (volume.restrict Ω))
    (ZLattice.dual L) hΩDual (zakEquiv L hΩ hΩDual (hf₂.toLp f)), hzak] with k hk_sc hk_zak
  rw [zakEquivVolume_apply, hk_sc, ZLattice.covolume_dual, inv_inv]
  filter_upwards [Lp.coeFn_smul (Real.sqrt (ZLattice.covolume L volume) : ℂ)
    (zakEquiv L hΩ hΩDual (hf₂.toLp f) k), hk_zak] with x h1 h2
  rw [h1, Pi.smul_apply, h2]

/-- Agreement of the unnormalized `L²` periodic Gelfand–Bloch transform `gelfandBlochEquivVolume`
with the pointwise series (scaled by `√(covol(L))`) on `L¹ ∩ L²`. -/
theorem gelfandBlochEquivVolume_coeFn_of_memLp (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume) {f : E → H}
    (hf₁ : Integrable f (volume : Measure E)) (hf₂ : MemLp f 2 (volume : Measure E)) :
    ∀ᵐ k ∂(volume.restrict ΩDual),
      ⇑(gelfandBlochEquivVolume L hΩ hΩDual (hf₂.toLp f) k) =ᵐ[volume.restrict Ω]
        fun x ↦ (Real.sqrt (ZLattice.covolume L volume) : ℂ) •
          gelfandBlochTransform L f k x := by
  have hgb := (ae_fundamentalDomainMeasure_iff hΩDual).mp
    (gelfandBlochEquiv_coeFn_of_memLp L hΩ hΩDual hf₁ hf₂)
  filter_upwards [fundamentalDomainMeasureL2Equiv_coeFn (F := Lp H 2 (volume.restrict Ω))
    (ZLattice.dual L) hΩDual (gelfandBlochEquiv L hΩ hΩDual (hf₂.toLp f)), hgb] with k hk_sc hk_gb
  rw [gelfandBlochEquivVolume_apply, hk_sc, ZLattice.covolume_dual, inv_inv]
  filter_upwards [Lp.coeFn_smul (Real.sqrt (ZLattice.covolume L volume) : ℂ)
    (gelfandBlochEquiv L hΩ hΩDual (hf₂.toLp f) k), hk_gb] with x h1 h2
  rw [h1, Pi.smul_apply, h2]

/-- On Schwartz space `𝓢(E, H)`, `zakEquivVolume` agrees a.e. with `√(covol(L)) • zakTransform`. -/
theorem zakEquivVolume_coeFn_schwartz (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume) (f : 𝓢(E, H)) :
    ∀ᵐ k ∂(volume.restrict ΩDual),
      ⇑(zakEquivVolume L hΩ hΩDual ((f.memLp 2).toLp f) k) =ᵐ[volume.restrict Ω]
        fun x ↦ (Real.sqrt (ZLattice.covolume L volume) : ℂ) •
          zakTransform L (f : E → H) k x :=
  zakEquivVolume_coeFn_of_memLp L hΩ hΩDual f.integrable (f.memLp 2)

/-- On Schwartz space `𝓢(E, H)`, `gelfandBlochEquivVolume` agrees a.e. with
`√(covol(L)) • gelfandBlochTransform`. -/
theorem gelfandBlochEquivVolume_coeFn_schwartz (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {Ω ΩDual : Set E} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hΩDual : IsAddFundamentalDomain (ZLattice.dual L) ΩDual volume) (f : 𝓢(E, H)) :
    ∀ᵐ k ∂(volume.restrict ΩDual),
      ⇑(gelfandBlochEquivVolume L hΩ hΩDual ((f.memLp 2).toLp f) k) =ᵐ[volume.restrict Ω]
        fun x ↦ (Real.sqrt (ZLattice.covolume L volume) : ℂ) •
          gelfandBlochTransform L (f : E → H) k x :=
  gelfandBlochEquivVolume_coeFn_of_memLp L hΩ hΩDual f.integrable (f.memLp 2)

end L1L2Agreement

end Lp

end MeasureTheory
