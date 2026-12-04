/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.BarycenterRigidity
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.HyperbolicErgodicity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Dynamics.Homogeneous.FurstenbergBundle
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Equivariant Furstenberg Boundary Maps for Hyperbolic Lattices

Given a lattice `Γ₁ ≤ SO⁺(n, 1)` (`n ≥ 2`) and a homomorphism `φ : Γ₁ →* Γ₂` into another subgroup
`Γ₂ ≤ SO⁺(n, 1)`, this module constructs a Borel measurable `φ`-equivariant Furstenberg map
`μ : S → ProbabilityMeasure S` (`S = ∂∞ ℍⁿ = Metric.sphere (0 : V) 1`):
`∀ γ : Γ₁, ∀ᵐ θ ∂sphereProbMeasure V, μ (γ • θ) = (μ θ).map (φ γ • ·)`.

## Strategy
1. **Box Følner averaging**: `tendsto_integral_boxProbMeasure_add_sub` proves that averaging any
   bounded continuous function over `[-R, R]^d` is asymptotically translation-invariant as `R → ∞`.
2. **Three-step `P⁻`-averaging on `FurstenbergBundle S φ'`** (`φ' : Γ₁ →* O⁺(n, 1)`): by Prokhorov
   compactness of fiber measures projecting to the right-`G`-invariant probability measure `mX` on
   `LeftCosetSpace Γ₁`, sequential averaging along `N⁻ ≃ E`, `A ≃ ℝ` (which normalizes `N⁻`), and
   compact `M` yields a right-`P⁻`-invariant probability measure `ν₃` projecting to `mX`.
3. **Disintegration and Bruhat descent**: trivialize
   `FurstenbergBundle S φ' ≃ᵐ LeftCosetSpace Γ₁ × S` via a global Borel section, disintegrate `ν₃`
   via `Measure.condKernel`, lift to a strictly `Γ₁`-equivariant, a.e. right-`P⁻`-invariant map
   `Φ : G → ProbabilityMeasure S`, and descend along `bruhatHomeomorph : E × P⁻ ≃ₜ U` to obtain
   `μ : S → ProbabilityMeasure S`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise Real

namespace TauCeti

open PaperLib.Dynamics.Homogeneous

section BoxFolnerAveraging

/-- Normalized uniform probability measure on the centered cube `[-R, R]^d` in `Fin d → ℝ`. -/
private def boxProbMeasure {d : ℕ} (R : ℝ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ (ENNReal.ofReal (2 * R))⁻¹ • volume.restrict (Icc (-R) R)

private theorem isProbabilityMeasure_boxProbMeasure {d : ℕ} {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (boxProbMeasure (d := d) R) := by
  have h1 : ((ENNReal.ofReal (2 * R))⁻¹ •
      (volume : Measure ℝ).restrict (Icc (-R) R)) Set.univ = 1 := by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
    have h2R : R - -R = 2 * R := by ring
    rw [h2R,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top]
  let _ : IsProbabilityMeasure ((ENNReal.ofReal (2 * R))⁻¹ •
      (volume : Measure ℝ).restrict (Icc (-R) R)) := ⟨h1⟩
  refine ⟨?_⟩
  rw [boxProbMeasure, Measure.pi_univ]
  simp only [h1, Finset.prod_const_one]

/-- Quantitative Følner shift error bound for `boxProbMeasure R` on `Fin d → ℝ`. -/
private theorem tendsto_integral_boxProbMeasure_add_sub {d : ℕ} (w : Fin d → ℝ)
    (g : (Fin d → ℝ) → ℝ) (hg_cont : Continuous g) (C : ℝ) (hC : ∀ u, |g u| ≤ C) :
    Tendsto (fun n : ℕ ↦
        ∫ u, g (u + w) ∂boxProbMeasure (n + 1 : ℝ) - ∫ u, g u ∂boxProbMeasure (n + 1 : ℝ))
      atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  have hbound : ∀ n : ℕ, (∀ i : Fin d, |w i| ≤ (n + 1 : ℝ)) →
      |∫ u, g (u + w) ∂boxProbMeasure (n + 1 : ℝ) - ∫ u, g u ∂boxProbMeasure (n + 1 : ℝ)| ≤
        2 * C * (1 - ∏ i : Fin d, (1 - |w i| / (2 * (n + 1 : ℝ)))) := by
    intro n hw
    let R : ℝ := (n + 1 : ℝ)
    have hR : 0 < R := by positivity
    have h2R : 0 < 2 * R := by positivity
    let Q : Set (Fin d → ℝ) := Set.univ.pi fun _ ↦ Icc (-R) R
    have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hbox_eq : boxProbMeasure (d := d) R =
        (ENNReal.ofReal ((2 * R) ^ d))⁻¹ • (volume : Measure (Fin d → ℝ)).restrict Q := by
      have hvol_pi : (volume : Measure (Fin d → ℝ)) = Measure.pi fun _ : Fin d ↦ volume := rfl
      let ν0 : Measure ℝ :=
        (ENNReal.ofReal (2 * R))⁻¹ • (volume : Measure ℝ).restrict (Icc (-R) R)
      let _ : IsFiniteMeasure ν0 :=
        ⟨by
          rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
          exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr h2R))
            ENNReal.ofReal_lt_top⟩
      let _ : ∀ _ : Fin d, SigmaFinite ν0 := fun _ ↦ inferInstance
      change Measure.pi (fun _ : Fin d ↦ ν0) = _
      refine Measure.pi_eq (μ := fun _ : Fin d ↦ ν0) fun s hs ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hs),
        ← Set.pi_inter_distrib, hvol_pi, Measure.pi_pi]
      have hfactor : ∀ i : Fin d,
          ν0 (s i) = (ENNReal.ofReal (2 * R))⁻¹ * volume (s i ∩ Icc (-R) R) := fun i ↦ by
        rw [smul_apply, smul_eq_mul, Measure.restrict_apply (hs i)]
      simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← ENNReal.inv_pow, ← ENNReal.ofReal_pow h2R.le]
    have hvolQ : (volume : Measure (Fin d → ℝ)) Q = ENNReal.ofReal ((2 * R) ^ d) := by
      change Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) Q = _
      rw [Measure.pi_pi]
      simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← ENNReal.ofReal_pow h2R.le]
    have hQ_fin : (volume : Measure (Fin d → ℝ)) Q ≠ ⊤ := by rw [hvolQ]; exact ENNReal.ofReal_ne_top
    let Qw : Set (Fin d → ℝ) := (· + (-w)) ⁻¹' Q
    have hQw_meas : MeasurableSet Qw := hQ_meas.preimage (measurable_add_const (-w))
    have hvol_Qw : (volume : Measure (Fin d → ℝ)) Qw = ENNReal.ofReal ((2 * R) ^ d) := by
      rw [measure_preimage_add_right, hvolQ]
    have hQw_fin : (volume : Measure (Fin d → ℝ)) Qw ≠ ⊤ := by
      rw [hvol_Qw]; exact ENNReal.ofReal_ne_top
    have hg_int_Q : IntegrableOn g Q volume := by
      have hfin : IsFiniteMeasure ((volume : Measure (Fin d → ℝ)).restrict Q) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hQ_fin.lt_top⟩
      exact Integrable.of_bound hg_cont.aestronglyMeasurable C
        (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hC u)
    have hg_int_Qw : IntegrableOn g Qw volume := by
      have hfin : IsFiniteMeasure ((volume : Measure (Fin d → ℝ)).restrict Qw) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hQw_fin.lt_top⟩
      exact Integrable.of_bound hg_cont.aestronglyMeasurable C
        (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hC u)
    have hint1 : ∫ u, g (u + w) ∂boxProbMeasure (d := d) R =
        ((2 * R) ^ d)⁻¹ * ∫ u in Qw, g u ∂volume := by
      rw [hbox_eq, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)]
      congr 1
      have hmap : Measure.map (· + w) ((volume : Measure (Fin d → ℝ)).restrict Q) =
          (volume : Measure (Fin d → ℝ)).restrict Qw := by
        ext s hs
        rw [Measure.map_apply (measurable_add_const w) hs,
          Measure.restrict_apply (hs.preimage (measurable_add_const w)),
          Measure.restrict_apply hs]
        have heq : (· + w) ⁻¹' s ∩ Q = (· + w) ⁻¹' (s ∩ Qw) := by
          ext u; simp [Qw]
        rw [heq, measure_preimage_add_right]
      rw [← hmap, integral_map (measurable_add_const w).aemeasurable hg_cont.aestronglyMeasurable]
    have hint2 : ∫ u, g u ∂boxProbMeasure (d := d) R =
        ((2 * R) ^ d)⁻¹ * ∫ u in Q, g u ∂volume := by
      rw [hbox_eq, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)]
      rfl
    rw [hint1, hint2, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos h2R d))]
    have hsplit1 : ∫ u in Qw, g u ∂volume =
        (∫ u in (Qw ∩ Q), g u ∂volume) + (∫ u in (Qw \ Q), g u ∂volume) := by
      rw [← setIntegral_union (Disjoint.mono_left inter_subset_right disjoint_sdiff_self_right)
        (hQw_meas.diff hQ_meas) (hg_int_Qw.mono_set inter_subset_left)
        (hg_int_Qw.mono_set sdiff_subset), inter_union_sdiff]
    have hsplit2 : ∫ u in Q, g u ∂volume =
        (∫ u in (Qw ∩ Q), g u ∂volume) + (∫ u in (Q \ Qw), g u ∂volume) := by
      rw [← setIntegral_union (Disjoint.mono_left inter_subset_left disjoint_sdiff_self_right)
        (hQ_meas.diff hQw_meas) (hg_int_Q.mono_set inter_subset_right)
        (hg_int_Q.mono_set sdiff_subset), inter_comm, inter_union_sdiff]
    rw [hsplit1, hsplit2, add_sub_add_left_eq_sub]
    have hsub_le : |∫ u in (Qw \ Q), g u ∂volume - ∫ u in (Q \ Qw), g u ∂volume| ≤
        C * ((volume (Qw \ Q)).toReal + (volume (Q \ Qw)).toReal) := by
      have h1 : |∫ u in (Qw \ Q), g u ∂volume| ≤ C * (volume (Qw \ Q)).toReal := by
        let _ : IsFiniteMeasure ((volume : Measure (Fin d → ℝ)).restrict (Qw \ Q)) :=
          ⟨by rw [Measure.restrict_apply_univ]
              exact (ne_top_of_le_ne_top hQw_fin (measure_mono sdiff_subset)).lt_top⟩
        have h := norm_integral_le_of_norm_le_const (μ := volume.restrict (Qw \ Q)) (f := g)
          (C := C) (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hC u)
        simpa [Real.norm_eq_abs, Measure.real_def, Measure.restrict_apply_univ] using h
      have h2 : |∫ u in (Q \ Qw), g u ∂volume| ≤ C * (volume (Q \ Qw)).toReal := by
        let _ : IsFiniteMeasure ((volume : Measure (Fin d → ℝ)).restrict (Q \ Qw)) :=
          ⟨by rw [Measure.restrict_apply_univ]
              exact (ne_top_of_le_ne_top hQ_fin (measure_mono sdiff_subset)).lt_top⟩
        have h := norm_integral_le_of_norm_le_const (μ := volume.restrict (Q \ Qw)) (f := g)
          (C := C) (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hC u)
        simpa [Real.norm_eq_abs, Measure.real_def, Measure.restrict_apply_univ] using h
      linarith [abs_sub (∫ u in (Qw \ Q), g u ∂volume) (∫ u in (Q \ Qw), g u ∂volume)]
    have hinter_eq : Qw ∩ Q =
        Set.univ.pi fun i : Fin d ↦ Icc (max (-R) (-R + w i)) (min R (R + w i)) := by
      ext u
      simp only [mem_inter_iff, mem_preimage, Qw, Q, mem_univ_pi, mem_Icc, Pi.add_apply,
        Pi.neg_apply, max_le_iff, le_min_iff]
      constructor
      · intro ⟨h1, h2⟩ i
        exact ⟨⟨(h2 i).1, by linarith [(h1 i).1]⟩, ⟨(h2 i).2, by linarith [(h1 i).2]⟩⟩
      · intro h
        exact ⟨fun i ↦ ⟨by linarith [(h i).1.2], by linarith [(h i).2.2]⟩,
          fun i ↦ ⟨(h i).1.1, (h i).2.1⟩⟩
    have hvol_inter : (volume (Qw ∩ Q)).toReal = ∏ i : Fin d, (2 * R - |w i|) := by
      rw [hinter_eq]
      change (Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) _).toReal = _
      rw [Measure.pi_pi, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Real.volume_Icc]
      have hlen : min R (R + w i) - max (-R) (-R + w i) = 2 * R - |w i| := by
        rcases le_total 0 (w i) with hwi | hwi
        · rw [abs_of_nonneg hwi, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
        · rw [abs_of_nonpos hwi, min_eq_right (by linarith), max_eq_left (by linarith)]; ring
      rw [hlen, ENNReal.toReal_ofReal (by linarith [hw i])]
    have hdiff1 : (volume (Qw \ Q)).toReal = (2 * R) ^ d - ∏ i : Fin d, (2 * R - |w i|) := by
      have hadd := measure_inter_add_sdiff Qw hQ_meas (μ := volume)
      have htr := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add (ne_top_of_le_ne_top hQw_fin (measure_mono inter_subset_left))
        (ne_top_of_le_ne_top hQw_fin (measure_mono sdiff_subset)),
        hvol_Qw, ENNReal.toReal_ofReal (by positivity), hvol_inter] at htr
      linarith
    have hdiff2 : (volume (Q \ Qw)).toReal = (2 * R) ^ d - ∏ i : Fin d, (2 * R - |w i|) := by
      have hadd := measure_inter_add_sdiff Q hQw_meas (μ := volume)
      have htr := congrArg ENNReal.toReal hadd
      rw [inter_comm,
        ENNReal.toReal_add (ne_top_of_le_ne_top hQ_fin (measure_mono inter_subset_right))
          (ne_top_of_le_ne_top hQ_fin (measure_mono sdiff_subset)),
        hvolQ, ENNReal.toReal_ofReal (by positivity), hvol_inter] at htr
      linarith
    have hprod_div : ((2 * R) ^ d)⁻¹ * ∏ i : Fin d, (2 * R - |w i|) =
        ∏ i : Fin d, (1 - |w i| / (2 * R)) := by
      have h2R_ne : 2 * R ≠ 0 := h2R.ne'
      calc ((2 * R) ^ d)⁻¹ * ∏ i : Fin d, (2 * R - |w i|)
          = (∏ _ : Fin d, (2 * R)⁻¹) * ∏ i : Fin d, (2 * R - |w i|) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
        _ = ∏ i : Fin d, ((2 * R)⁻¹ * (2 * R - |w i|)) := (Finset.prod_mul_distrib).symm
        _ = ∏ i : Fin d, (1 - |w i| / (2 * R)) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              field_simp [h2R_ne]
    calc ((2 * R) ^ d)⁻¹ * |∫ u in (Qw \ Q), g u ∂volume - ∫ u in (Q \ Qw), g u ∂volume|
        ≤ ((2 * R) ^ d)⁻¹ * (C * ((volume (Qw \ Q)).toReal + (volume (Q \ Qw)).toReal)) := by
            gcongr
      _ = 2 * C * (((2 * R) ^ d)⁻¹ * ((2 * R) ^ d - ∏ i : Fin d, (2 * R - |w i|))) := by
            rw [hdiff1, hdiff2]; ring
      _ = 2 * C * (1 - ∏ i : Fin d, (1 - |w i| / (2 * R))) := by
            rw [mul_sub, inv_mul_cancel₀ (pow_pos h2R d).ne', hprod_div]
  have hrhs_tend : Tendsto (fun n : ℕ ↦
        2 * C * (1 - ∏ i : Fin d, (1 - |w i| / (2 * (n + 1 : ℝ))))) atTop (𝓝 0) := by
    have hprod_tend : ∀ s : Finset (Fin d),
        Tendsto (fun n : ℕ ↦ ∏ i ∈ s, (1 - |w i| / (2 * (n + 1 : ℝ)))) atTop (𝓝 1) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => exact tendsto_const_nhds
      | cons a s ha ih =>
        simp only [Finset.prod_cons]
        have ha_tend : Tendsto (fun n : ℕ ↦ 1 - |w a| / (2 * (n + 1 : ℝ))) atTop (𝓝 1) := by
          have hden : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1)) atTop atTop :=
            (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop two_pos
          have hdiv := tendsto_const_nhds (x := |w a|).div_atTop hden
          have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hdiv
          simpa using hsub
        simpa using ha_tend.mul ih
    have hsub := (tendsto_const_nhds (x := (1 : ℝ)).sub (hprod_tend Finset.univ)).const_mul (2 * C)
    simpa [sub_self, mul_zero] using hsub
  have hev : ∀ᶠ n : ℕ in atTop, ∀ i : Fin d, |w i| ≤ (n + 1 : ℝ) := by
    rw [Filter.eventually_all]
    intro i
    obtain ⟨N, hN⟩ := exists_nat_gt |w i|
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  refine squeeze_zero_norm' ?_ hrhs_tend
  filter_upwards [hev] with n hn
  simpa [Real.norm_eq_abs] using hbound n hn

end BoxFolnerAveraging

section SphereMeasureBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "V" => WithLp 2 (E × ℝ)
local notation "G" => SpecialOrthochronousLorentz (WithLp 2 (E × ℝ))
local notation "S" => Metric.sphere (0 : WithLp 2 (E × ℝ)) 1

/-- The `SO(n)`-Haar-pushforward measure `sphereMeasure E` agrees with the Euclidean normalized
surface measure `sphereProbMeasure V` on `S = ∂∞ ℍⁿ`. -/
theorem sphereMeasure_eq_sphereProbMeasure
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace G] [BorelSpace G]
    (hdim : 1 ≤ Module.finrank ℝ E) :
    sphereMeasure E = sphereProbMeasure V := by
  have hdimV : 2 ≤ Module.finrank ℝ V := by
    have h1 : Module.finrank ℝ V = Module.finrank ℝ (E × ℝ) :=
      (WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq
    rw [h1, Module.finrank_prod, Module.finrank_self]
    omega
  have _ : IsProbabilityMeasure (sphereMeasure E) :=
    instIsProbabilityMeasureSphereMeasure (E := E)
  have _ : SMulInvariantMeasure (specialLorentzBaseStabilizer V) S (sphereMeasure E) :=
    instSMulInvariantMeasureKSphereMeasure (E := E)
  exact sphereProbMeasure_eq_of_isInvariant hdimV fun k ↦
    (measurePreserving_smul k (sphereMeasure E)).map_eq

end SphereMeasureBridge

section FurstenbergExistence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "V" => WithLp 2 (E × ℝ)
local notation "G" => SpecialOrthochronousLorentz (WithLp 2 (E × ℝ))
local notation "S" => Metric.sphere (0 : WithLp 2 (E × ℝ)) 1
local notation "Pminus" => lowerParabolicSubgroup E
local notation "Mgrp" => boostCentralizerK E

private def twistSphereHom {Γ₁ Γ₂ : Subgroup G} (φ : Γ₁ →* Γ₂) :
    Γ₁ →* OrthochronousLorentz V where
  toFun γ := (φ γ).1.1
  map_one' := by simp
  map_mul' _ _ := by simp

/-- Average of a probability measure `ν` on `FurstenbergBundle S φ` along a continuous family
`T : Ω → G` weighted by a probability measure `ρ` on `Ω`. -/
private def avgBundleMeasure {Γ₁ : Subgroup G} (φ : Γ₁ →* OrthochronousLorentz V)
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (T : Ω → G) (hT : Continuous T)
    (ν : ProbabilityMeasure (FurstenbergBundle S φ)) :
    ProbabilityMeasure (FurstenbergBundle S φ) :=
  ⟨(ρ.prod ν.toMeasure).map
      (fun p : Ω × FurstenbergBundle S φ ↦ furstenbergMulRight φ p.2 (T p.1)),
    by
      have _ : IsProbabilityMeasure ν.toMeasure := ν.prop
      have hact : Measurable (fun p : Ω × FurstenbergBundle S φ ↦
          furstenbergMulRight φ p.2 (T p.1)) :=
        ((continuous_furstenbergMulRight φ).comp
          (continuous_snd.prodMk (hT.comp continuous_fst))).measurable
      exact ⟨by rw [Measure.map_apply hact MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩

private theorem integral_avgBundleMeasure {Γ₁ : Subgroup G} (φ : Γ₁ →* OrthochronousLorentz V)
    {Ω : Type*} [TopologicalSpace Ω] [SecondCountableTopology Ω]
    [MeasurableSpace Ω] [BorelSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (T : Ω → G) (hT : Continuous T)
    (ν : ProbabilityMeasure (FurstenbergBundle S φ))
    (f : FurstenbergBundle S φ →ᵇ ℝ) :
    ∫ z, f z ∂(avgBundleMeasure φ ρ T hT ν : Measure (FurstenbergBundle S φ)) =
      ∫ ω, (∫ z, f (furstenbergMulRight φ z (T ω))
        ∂(ν : Measure (FurstenbergBundle S φ))) ∂ρ := by
  have _ : IsProbabilityMeasure ν.toMeasure := ν.prop
  have hact_cont : Continuous (fun p : Ω × FurstenbergBundle S φ ↦
      furstenbergMulRight φ p.2 (T p.1)) :=
    (continuous_furstenbergMulRight φ).comp (continuous_snd.prodMk (hT.comp continuous_fst))
  change ∫ z, f z ∂Measure.map (fun p : Ω × FurstenbergBundle S φ ↦
      furstenbergMulRight φ p.2 (T p.1)) (ρ.prod ν.toMeasure) = _
  rw [integral_map hact_cont.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  have hint : Integrable (fun p : Ω × FurstenbergBundle S φ ↦
      f (furstenbergMulRight φ p.2 (T p.1))) (ρ.prod ν.toMeasure) :=
    Integrable.of_bound (f.continuous.comp hact_cont).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun p ↦ f.norm_coe_le_norm _)
  exact integral_prod _ hint

private theorem avgBundleMeasure_map_proj {Γ₁ : Subgroup G} (φ : Γ₁ →* OrthochronousLorentz V)
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (T : Ω → G) (hT : Continuous T)
    (ν : ProbabilityMeasure (FurstenbergBundle S φ))
    (mX : Measure (LeftCosetSpace Γ₁))
    (hmX_inv : ∀ h : G, mX.map (fun x ↦ leftCosetMulRight x h) = mX)
    (hν : ν.toMeasure.map (furstenbergProj φ) = mX) :
    (avgBundleMeasure φ ρ T hT ν).toMeasure.map (furstenbergProj φ) = mX := by
  have _ : IsProbabilityMeasure ν.toMeasure := ν.prop
  have hact_cont : Continuous (fun p : Ω × FurstenbergBundle S φ ↦
      furstenbergMulRight φ p.2 (T p.1)) :=
    (continuous_furstenbergMulRight φ).comp (continuous_snd.prodMk (hT.comp continuous_fst))
  ext A hA
  change Measure.map (furstenbergProj φ) (Measure.map _ (ρ.prod ν.toMeasure)) A = mX A
  rw [Measure.map_map (continuous_furstenbergProj φ).measurable hact_cont.measurable,
    Measure.map_apply ((continuous_furstenbergProj φ).comp hact_cont).measurable hA,
    Measure.prod_apply (hA.preimage ((continuous_furstenbergProj φ).comp hact_cont).measurable)]
  have hslice : ∀ ω : Ω,
      ν.toMeasure (Prod.mk ω ⁻¹' ((furstenbergProj φ ∘
        fun p : Ω × FurstenbergBundle S φ ↦ furstenbergMulRight φ p.2 (T p.1)) ⁻¹' A)) = mX A := by
    intro ω
    have hpre : Prod.mk ω ⁻¹' ((furstenbergProj φ ∘
        fun p : Ω × FurstenbergBundle S φ ↦ furstenbergMulRight φ p.2 (T p.1)) ⁻¹' A) =
        furstenbergProj φ ⁻¹' ((fun x ↦ leftCosetMulRight x (T ω)) ⁻¹' A) := by
      ext z; simp [furstenbergProj_mulRight]
    have hmr_meas : Measurable (fun x : LeftCosetSpace Γ₁ ↦ leftCosetMulRight x (T ω)) :=
      ((continuous_leftCosetMulRight Γ₁).comp (continuous_id.prodMk continuous_const)).measurable
    rw [hpre, ← Measure.map_apply (continuous_furstenbergProj φ).measurable (hA.preimage hmr_meas),
      hν, ← Measure.map_apply hmr_meas hA, hmX_inv (T ω)]
  simp_rw [hslice, lintegral_const, measure_univ, mul_one]

/-- Averaging along `T` preserves right-invariance under any subgroup `H` normalized by `T`. -/
private theorem avgBundleMeasure_invariant_of_normalizes
    {Γ₁ : Subgroup G} (φ : Γ₁ →* OrthochronousLorentz V) [DiscreteTopology Γ₁]
    {Ω : Type*} [TopologicalSpace Ω] [SecondCountableTopology Ω]
    [MeasurableSpace Ω] [BorelSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (T : Ω → G) (hT : Continuous T)
    (ν : ProbabilityMeasure (FurstenbergBundle S φ))
    (H : Set G)
    (hν_inv : ∀ h ∈ H, ν.toMeasure.map (fun z ↦ furstenbergMulRight φ z h) = ν.toMeasure)
    (hnorm : ∀ h ∈ H, ∀ ω : Ω, T ω * h * (T ω)⁻¹ ∈ H)
    {h : G} (hh : h ∈ H) :
    (avgBundleMeasure φ ρ T hT ν).toMeasure.map (fun z ↦ furstenbergMulRight φ z h) =
      (avgBundleMeasure φ ρ T hT ν).toMeasure := by
  have _ : T2Space (FurstenbergBundle S φ) := t2Space_furstenbergBundle φ
  have _ : LocallyCompactSpace (FurstenbergBundle S φ) := locallyCompactSpace_furstenbergBundle φ
  have _ : TopologicalSpace.MetrizableSpace (FurstenbergBundle S φ) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  let μavg := avgBundleMeasure φ ρ T hT ν
  have hmul_cont : Continuous (fun z : FurstenbergBundle S φ ↦ furstenbergMulRight φ z h) :=
    (continuous_furstenbergMulRight φ).comp (continuous_id.prodMk continuous_const)
  have heq : (ProbabilityMeasure.map μavg (fun z ↦ furstenbergMulRight φ z h)).toFiniteMeasure =
      μavg.toFiniteMeasure := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    change ∫ z, f z ∂Measure.map (fun z ↦ furstenbergMulRight φ z h) μavg.toMeasure =
      ∫ z, f z ∂μavg.toMeasure
    rw [integral_map hmul_cont.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    let fh : FurstenbergBundle S φ →ᵇ ℝ := f.compContinuous ⟨_, hmul_cont⟩
    have h1 : ∫ z, f (furstenbergMulRight φ z h) ∂μavg.toMeasure =
        ∫ z, fh z ∂μavg.toMeasure := rfl
    rw [h1, integral_avgBundleMeasure, integral_avgBundleMeasure]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    let h' : G := T ω * h * (T ω)⁻¹
    have hh' : h' ∈ H := hnorm h hh ω
    have hT_cont : Continuous (fun z : FurstenbergBundle S φ ↦ furstenbergMulRight φ z (T ω)) :=
      (continuous_furstenbergMulRight φ).comp (continuous_id.prodMk continuous_const)
    have hh'_cont : Continuous (fun z : FurstenbergBundle S φ ↦ furstenbergMulRight φ z h') :=
      (continuous_furstenbergMulRight φ).comp (continuous_id.prodMk continuous_const)
    have hcomp : ∀ z : FurstenbergBundle S φ,
        fh (furstenbergMulRight φ z (T ω)) =
          f (furstenbergMulRight φ (furstenbergMulRight φ z h') (T ω)) := fun z ↦ by
      simp only [fh, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
        furstenbergMulRight_mul, h']
      congr 1; group
    simp_rw [hcomp]
    have hpush := integral_map hh'_cont.measurable.aemeasurable
      (f.continuous.comp hT_cont).aestronglyMeasurable (μ := ν.toMeasure)
    rw [hν_inv h' hh'] at hpush
    exact hpush.symm
  exact congrArg Subtype.val heq

/-- Testing right-`h`-invariance at a cluster point of measures on `FurstenbergBundle S φ`. -/
private theorem map_mulRight_eq_of_mapClusterPt {Γ₁ : Subgroup G}
    (φ : Γ₁ →* OrthochronousLorentz V) [DiscreteTopology Γ₁]
    {seq : ℕ → ProbabilityMeasure (FurstenbergBundle S φ)}
    {ν : ProbabilityMeasure (FurstenbergBundle S φ)}
    (hcl : MapClusterPt ν atTop seq) (h : G)
    (htend : ∀ f : FurstenbergBundle S φ →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ z, f (furstenbergMulRight φ z h) ∂(seq n : Measure _) -
        ∫ z, f z ∂(seq n : Measure _)) atTop (𝓝 0)) :
    ν.toMeasure.map (fun z ↦ furstenbergMulRight φ z h) = ν.toMeasure := by
  have _ : T2Space (FurstenbergBundle S φ) := t2Space_furstenbergBundle φ
  have _ : LocallyCompactSpace (FurstenbergBundle S φ) := locallyCompactSpace_furstenbergBundle φ
  have _ : TopologicalSpace.MetrizableSpace (FurstenbergBundle S φ) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  have hmul_cont : Continuous (fun z : FurstenbergBundle S φ ↦ furstenbergMulRight φ z h) :=
    (continuous_furstenbergMulRight φ).comp (continuous_id.prodMk continuous_const)
  have heq : (ProbabilityMeasure.map ν (fun z ↦ furstenbergMulRight φ z h)).toFiniteMeasure =
      ν.toFiniteMeasure := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    change ∫ z, f z ∂Measure.map (fun z ↦ furstenbergMulRight φ z h) ν.toMeasure =
      ∫ z, f z ∂ν.toMeasure
    rw [integral_map hmul_cont.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    let fh : FurstenbergBundle S φ →ᵇ ℝ := f.compContinuous ⟨_, hmul_cont⟩
    let Φ : ProbabilityMeasure (FurstenbergBundle S φ) → ℝ :=
      fun μ ↦ ∫ z, fh z ∂(μ : Measure _) - ∫ z, f z ∂(μ : Measure _)
    have hΦ_cont : Continuous Φ :=
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction fh).sub
        (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f)
    have hcl_val : ClusterPt (Φ ν) (Filter.map (Φ ∘ seq) atTop) :=
      hcl.map hΦ_cont.continuousAt tendsto_id
    have hcl' : ClusterPt (Φ ν) (𝓝 0) := hcl_val.mono (htend f)
    have h0 : Φ ν = 0 := eq_of_nhds_neBot hcl'
    exact sub_eq_zero.mp h0
  exact congrArg Subtype.val heq

/-- Følner shift difference tends to `0` for `boxProbMeasure` averages along additive `T`. -/
private theorem tendsto_avgBundleMeasure_box_sub {Γ₁ : Subgroup G}
    (φ : Γ₁ →* OrthochronousLorentz V) {d : ℕ}
    (T : (Fin d → ℝ) → G) (hT_cont : Continuous T)
    (hT_add : ∀ u w, T (u + w) = T u * T w)
    (ν_in : ProbabilityMeasure (FurstenbergBundle S φ))
    (w : Fin d → ℝ) (f : FurstenbergBundle S φ →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦
      let _ : IsProbabilityMeasure (boxProbMeasure (d := d) (n + 1 : ℝ)) :=
        isProbabilityMeasure_boxProbMeasure (by positivity)
      let μn := avgBundleMeasure φ (boxProbMeasure (d := d) (n + 1 : ℝ)) T hT_cont ν_in
      ∫ z, f (furstenbergMulRight φ z (T w)) ∂(μn : Measure _) -
        ∫ z, f z ∂(μn : Measure _)) atTop (𝓝 0) := by
  have _ : IsProbabilityMeasure ν_in.toMeasure := ν_in.prop
  let g : (Fin d → ℝ) → ℝ := fun u ↦
    ∫ z, f (furstenbergMulRight φ z (T u)) ∂(ν_in : Measure (FurstenbergBundle S φ))
  have hg_cont : Continuous g := by
    refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ ‖f‖) ?_ ?_ ?_ ?_
    · intro u
      exact (f.continuous.comp ((continuous_furstenbergMulRight φ).comp
        (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    · intro u; exact ae_of_all _ fun z ↦ f.norm_coe_le_norm _
    · exact integrable_const ‖f‖
    · exact ae_of_all _ fun z ↦
        f.continuous.comp ((continuous_furstenbergMulRight φ).comp
          (continuous_const.prodMk hT_cont))
  have hg_bound : ∀ u, |g u| ≤ ‖f‖ := fun u ↦ by
    have h1 : ‖g u‖ ≤ ‖f‖ * (ν_in.toMeasure Set.univ).toReal :=
      norm_integral_le_of_norm_le_const (ae_of_all _ fun z ↦ f.norm_coe_le_norm _)
    simpa [Real.norm_eq_abs, measure_univ] using h1
  have hmul_cont : Continuous (fun z : FurstenbergBundle S φ ↦ furstenbergMulRight φ z (T w)) :=
    (continuous_furstenbergMulRight φ).comp (continuous_id.prodMk continuous_const)
  let fw : FurstenbergBundle S φ →ᵇ ℝ := f.compContinuous ⟨_, hmul_cont⟩
  have heq_fn : (fun n : ℕ ↦
      let _ : IsProbabilityMeasure (boxProbMeasure (d := d) (n + 1 : ℝ)) :=
        isProbabilityMeasure_boxProbMeasure (by positivity)
      let μn := avgBundleMeasure φ (boxProbMeasure (d := d) (n + 1 : ℝ)) T hT_cont ν_in
      ∫ z, f (furstenbergMulRight φ z (T w)) ∂(μn : Measure _) -
        ∫ z, f z ∂(μn : Measure _)) =
      fun n : ℕ ↦ ∫ u, g (u + w) ∂boxProbMeasure (n + 1 : ℝ) -
        ∫ u, g u ∂boxProbMeasure (n + 1 : ℝ) := by
    ext n
    dsimp only
    let _ : IsProbabilityMeasure (boxProbMeasure (d := d) (n + 1 : ℝ)) :=
      isProbabilityMeasure_boxProbMeasure (by positivity)
    let μn := avgBundleMeasure φ (boxProbMeasure (d := d) (n + 1 : ℝ)) T hT_cont ν_in
    have h1 : ∫ z, f (furstenbergMulRight φ z (T w)) ∂(μn : Measure _) =
        ∫ z, fw z ∂(μn : Measure _) := rfl
    change ∫ z, f (furstenbergMulRight φ z (T w)) ∂(μn : Measure _) -
        ∫ z, f z ∂(μn : Measure _) = _
    rw [h1, integral_avgBundleMeasure, integral_avgBundleMeasure]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun u ↦ integral_congr_ae (ae_of_all _ fun z ↦ ?_))
    simp only [fw, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
      furstenbergMulRight_mul, hT_add]
  rw [heq_fn]
  exact tendsto_integral_boxProbMeasure_add_sub w g hg_cont ‖f‖ hg_bound

/-- Prokhorov compactness of the fiber probability measures projecting to `mX`. -/
private theorem isCompact_fiberProbMeasures {Γ₁ : Subgroup G} (φ : Γ₁ →* OrthochronousLorentz V)
    [DiscreteTopology Γ₁]
    (mX : Measure (LeftCosetSpace Γ₁)) [IsProbabilityMeasure mX] :
    IsCompact {ν : ProbabilityMeasure (FurstenbergBundle S φ) |
      ν.toMeasure.map (furstenbergProj φ) = mX} := by
  have _ : T2Space (LeftCosetSpace Γ₁) := t2Space_leftCosetSpace Γ₁
  have _ : LocallyCompactSpace (LeftCosetSpace Γ₁) := locallyCompactSpace_leftCosetSpace Γ₁
  have _ : TopologicalSpace.MetrizableSpace (LeftCosetSpace Γ₁) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  have _ : T2Space (FurstenbergBundle S φ) := t2Space_furstenbergBundle φ
  have _ : LocallyCompactSpace (FurstenbergBundle S φ) := locallyCompactSpace_furstenbergBundle φ
  have _ : TopologicalSpace.MetrizableSpace (FurstenbergBundle S φ) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  let mX_prob : ProbabilityMeasure (LeftCosetSpace Γ₁) := ⟨mX, inferInstance⟩
  let 𝒦 : Set (ProbabilityMeasure (FurstenbergBundle S φ)) :=
    {ν | ν.toMeasure.map (furstenbergProj φ) = mX}
  have h𝒦_closed : IsClosed 𝒦 := by
    have heq : 𝒦 = (fun ν : ProbabilityMeasure (FurstenbergBundle S φ) ↦
        ProbabilityMeasure.map ν (furstenbergProj φ)) ⁻¹' {mX_prob} := by
      ext ν
      simp only [𝒦, mem_ofPred_eq, mem_preimage, mX_prob]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    rw [heq]
    exact isClosed_singleton.preimage
      (ProbabilityMeasure.continuous_map (continuous_furstenbergProj φ))
  have h𝒦_tight : IsTightMeasureSet {μ | ∃ ν ∈ 𝒦, ν.toMeasure = μ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    let L : ℕ → Set (LeftCosetSpace Γ₁) := fun n ↦ leftCosetMk Γ₁ '' compactCovering G n
    have hL_comp : ∀ n, IsCompact (L n) := fun n ↦
      (isCompact_compactCovering G n).image (continuous_leftCosetMk Γ₁)
    have hL_mono : Monotone L := fun m n hmn ↦ image_mono (compactCovering_subset G hmn)
    have hL_iUnion : ⋃ n, L n = Set.univ := by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨g, rfl⟩ := Quotient.mk_surjective x
      obtain ⟨n, hn⟩ := mem_iUnion.mp (iUnion_compactCovering G ▸ mem_univ g)
      exact ⟨n, g, hn, rfl⟩
    have hL_inter : ⋂ n, (L n)ᶜ = ∅ := by rw [← compl_iUnion, hL_iUnion, compl_univ]
    have htend : Tendsto (fun n ↦ mX (L n)ᶜ) atTop (𝓝 0) := by
      have h1 := tendsto_measure_iInter_atTop (μ := mX)
        (fun n ↦ (hL_comp n).isClosed.isOpen_compl.measurableSet.nullMeasurableSet)
        (fun m n hmn ↦ compl_subset_compl.mpr (hL_mono hmn))
        ⟨0, measure_ne_top mX _⟩
      rw [hL_inter, measure_empty] at h1
      exact h1
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    refine ⟨furstenbergProj φ ⁻¹' L n, isCompact_preimage_furstenbergProj φ (hL_comp n), ?_⟩
    rintro _ ⟨ν, hν, rfl⟩
    rw [← preimage_compl,
      ← Measure.map_apply (continuous_furstenbergProj φ).measurable
        (hL_comp n).isClosed.isOpen_compl.measurableSet, hν]
    exact hn.le
  change IsCompact 𝒦
  rw [← h𝒦_closed.closure_eq]
  exact isCompact_closure_of_isTightMeasureSet h𝒦_tight

private theorem continuous_furstenbergMulRight_const {Γ₁ : Subgroup G}
    (φ : Γ₁ →* OrthochronousLorentz V) (h : G) :
    Continuous (fun z : FurstenbergBundle S φ ↦ furstenbergMulRight φ z h) :=
  (continuous_furstenbergMulRight φ).comp (Continuous.prodMk continuous_id continuous_const)

/-- Closedness of right-`h`-invariant probability measures on `FurstenbergBundle S φ`. -/
private theorem isClosed_mulRight_invariant_probMeasures {Γ₁ : Subgroup G}
    (φ : Γ₁ →* OrthochronousLorentz V) [DiscreteTopology Γ₁] (h : G) :
    IsClosed {ν : ProbabilityMeasure (FurstenbergBundle S φ) |
      ν.toMeasure.map (fun z ↦ furstenbergMulRight φ z h) = ν.toMeasure} := by
  have _ : T2Space (FurstenbergBundle S φ) := t2Space_furstenbergBundle φ
  have _ : LocallyCompactSpace (FurstenbergBundle S φ) := locallyCompactSpace_furstenbergBundle φ
  have _ : TopologicalSpace.MetrizableSpace (FurstenbergBundle S φ) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  have hmul_cont := continuous_furstenbergMulRight_const φ h
  have heq : {ν : ProbabilityMeasure (FurstenbergBundle S φ) |
      ν.toMeasure.map (fun z ↦ furstenbergMulRight φ z h) = ν.toMeasure} =
      ⋂ f : FurstenbergBundle S φ →ᵇ ℝ,
        (fun ν : ProbabilityMeasure (FurstenbergBundle S φ) ↦
          ∫ z, f.compContinuous ⟨_, hmul_cont⟩ z ∂(ν : Measure _) -
            ∫ z, f z ∂(ν : Measure _)) ⁻¹' {0} := by
    ext ν
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff, sub_eq_zero]
    constructor
    · intro hinv f
      have hpush := integral_map hmul_cont.measurable.aemeasurable
        f.continuous.aestronglyMeasurable (μ := ν.toMeasure)
      rw [hinv] at hpush
      exact hpush.symm
    · intro hint
      have heqF : (ProbabilityMeasure.map ν
          (fun z ↦ furstenbergMulRight φ z h)).toFiniteMeasure = ν.toFiniteMeasure := by
        apply FiniteMeasure.ext_of_forall_integral_eq
        intro f
        change ∫ z, f z ∂Measure.map (fun z ↦ furstenbergMulRight φ z h) ν.toMeasure =
          ∫ z, f z ∂ν.toMeasure
        rw [integral_map hmul_cont.measurable.aemeasurable f.continuous.aestronglyMeasurable]
        exact hint f
      exact congrArg Subtype.val heqF
  rw [heq]
  exact isClosed_iInter fun f ↦ isClosed_singleton.preimage <|
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (f.compContinuous ⟨_, hmul_cont⟩)).sub
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f)

/-- Step 1–2 of `P⁻`-averaging: existence of an `N⁻`- and `A`-invariant probability measure on
`FurstenbergBundle S φ` projecting to `mX`. -/
private theorem exists_AN_invariant_bundle_measure
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace V] [BorelSpace V]
    (Γ₁ : Subgroup G) [DiscreteTopology Γ₁] (φ : Γ₁ →* OrthochronousLorentz V)
    (mX : Measure (LeftCosetSpace Γ₁)) [IsProbabilityMeasure mX]
    (hmX_inv : ∀ h : G, mX.map (fun x ↦ leftCosetMulRight x h) = mX) :
    ∃ ν : ProbabilityMeasure (FurstenbergBundle S φ),
      ν.toMeasure.map (furstenbergProj φ) = mX ∧
      (∀ y : E,
        ν.toMeasure.map (fun z ↦ furstenbergMulRight φ z (lorentzLowerHorocycleSO y)) =
          ν.toMeasure) ∧
      (∀ t : ℝ,
        ν.toMeasure.map (fun z ↦ furstenbergMulRight φ z (lorentzBoostSO t)) = ν.toMeasure) := by
  let 𝒦 : Set (ProbabilityMeasure (FurstenbergBundle S φ)) :=
    {ν | ν.toMeasure.map (furstenbergProj φ) = mX}
  have h𝒦_compact : IsCompact 𝒦 := isCompact_fiberProbMeasures φ mX
  obtain ⟨σ, hσ_meas, hσ_sec⟩ := exists_measurable_section_leftCosetMk Γ₁
  let sec_map : LeftCosetSpace Γ₁ → FurstenbergBundle S φ :=
    fun x ↦ furstenbergMk φ (σ x, sphereInfinity)
  have hsec_meas : Measurable sec_map :=
    (continuous_furstenbergMk φ).measurable.comp (hσ_meas.prodMk measurable_const)
  let ν₀ : ProbabilityMeasure (FurstenbergBundle S φ) :=
    ⟨mX.map sec_map,
      ⟨by rw [Measure.map_apply hsec_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩
  have hν₀_mem : ν₀ ∈ 𝒦 := by
    change (mX.map sec_map).map (furstenbergProj φ) = mX
    rw [Measure.map_map (continuous_furstenbergProj φ).measurable hsec_meas]
    have hcomp : furstenbergProj φ ∘ sec_map = id := funext fun x ↦ by
      simp [sec_map, hσ_sec x]
    rw [hcomp, Measure.map_id]
  let d := Module.finrank ℝ E
  let b := Module.finBasis ℝ E
  let T_N : (Fin d → ℝ) → G := fun u ↦ lorentzLowerHorocycleSO (b.equivFun.symm u)
  have hT_N_cont : Continuous T_N :=
    continuous_lorentzLowerHorocycleSO.comp
      b.equivFun.symm.toContinuousLinearEquiv.continuous
  have hT_N_add : ∀ u w : Fin d → ℝ, T_N (u + w) = T_N u * T_N w := fun u w ↦ by
    simp only [T_N, map_add]; exact lorentzLowerHorocycleSO_add _ _
  let seq₁ : ℕ → ProbabilityMeasure (FurstenbergBundle S φ) := fun n ↦
    let _ : IsProbabilityMeasure (boxProbMeasure (d := d) (n + 1 : ℝ)) :=
      isProbabilityMeasure_boxProbMeasure (by positivity)
    avgBundleMeasure φ (boxProbMeasure (d := d) (n + 1 : ℝ)) T_N hT_N_cont ν₀
  have hseq₁_mem : ∀ n, seq₁ n ∈ 𝒦 := fun n ↦ by
    let _ : IsProbabilityMeasure (boxProbMeasure (d := d) (n + 1 : ℝ)) :=
      isProbabilityMeasure_boxProbMeasure (by positivity)
    exact avgBundleMeasure_map_proj φ _ T_N hT_N_cont ν₀ mX hmX_inv hν₀_mem
  obtain ⟨ν₁, hν₁_mem, hν₁_cl⟩ := h𝒦_compact.exists_mapClusterPt
    (f := atTop) (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hseq₁_mem))
  have hν₁_N : ∀ y : E,
      ν₁.toMeasure.map (fun z ↦ furstenbergMulRight φ z (lorentzLowerHorocycleSO y)) =
        ν₁.toMeasure := fun y ↦ by
    let w : Fin d → ℝ := b.equivFun y
    have hTw : T_N w = lorentzLowerHorocycleSO y := by simp [T_N, w]
    rw [← hTw]
    exact map_mulRight_eq_of_mapClusterPt φ hν₁_cl (T_N w)
      (tendsto_avgBundleMeasure_box_sub φ T_N hT_N_cont hT_N_add ν₀ w)
  let T_A : (Fin 1 → ℝ) → G := fun u ↦ lorentzBoostSO (u 0)
  have hT_A_cont : Continuous T_A := continuous_lorentzBoostSO.comp (continuous_apply 0)
  have hT_A_add : ∀ u w : Fin 1 → ℝ, T_A (u + w) = T_A u * T_A w := fun u w ↦ by
    simp only [T_A, Pi.add_apply]; exact lorentzBoostSO_add (u 0) (w 0)
  let Nset : Set G := Set.range (lorentzLowerHorocycleSO (E := E))
  let 𝒦₁ : Set (ProbabilityMeasure (FurstenbergBundle S φ)) :=
    𝒦 ∩ ⋂ y : E, {ν | ν.toMeasure.map (fun z ↦ furstenbergMulRight φ z (lorentzLowerHorocycleSO y))
      = ν.toMeasure}
  have h𝒦₁_compact : IsCompact 𝒦₁ :=
    h𝒦_compact.inter_right (isClosed_iInter fun y ↦
      isClosed_mulRight_invariant_probMeasures φ (lorentzLowerHorocycleSO y))
  let seq₂ : ℕ → ProbabilityMeasure (FurstenbergBundle S φ) := fun n ↦
    let _ : IsProbabilityMeasure (boxProbMeasure (d := 1) (n + 1 : ℝ)) :=
      isProbabilityMeasure_boxProbMeasure (by positivity)
    avgBundleMeasure φ (boxProbMeasure (d := 1) (n + 1 : ℝ)) T_A hT_A_cont ν₁
  have hseq₂_mem : ∀ n, seq₂ n ∈ 𝒦₁ := fun n ↦ by
    let _ : IsProbabilityMeasure (boxProbMeasure (d := 1) (n + 1 : ℝ)) :=
      isProbabilityMeasure_boxProbMeasure (by positivity)
    refine ⟨avgBundleMeasure_map_proj φ _ T_A hT_A_cont ν₁ mX hmX_inv hν₁_mem,
      mem_iInter.mpr fun y ↦ ?_⟩
    refine avgBundleMeasure_invariant_of_normalizes φ _ T_A hT_A_cont ν₁ Nset
      (by rintro _ ⟨z, rfl⟩; exact hν₁_N z) (by
        rintro _ ⟨z, rfl⟩ u
        refine ⟨Real.exp (-u 0) • z, Subtype.ext ?_⟩
        exact (lorentzBoost_conj_lowerHorocycle (u 0) z).symm) ⟨y, rfl⟩
  obtain ⟨ν₂, hν₂_mem, hν₂_cl⟩ := h𝒦₁_compact.exists_mapClusterPt
    (f := atTop) (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hseq₂_mem))
  refine ⟨ν₂, hν₂_mem.1, fun y ↦ mem_iInter.mp hν₂_mem.2 y, fun t ↦ ?_⟩
  let w : Fin 1 → ℝ := fun _ ↦ t
  have hTw : T_A w = lorentzBoostSO t := rfl
  rw [← hTw]
  exact map_mulRight_eq_of_mapClusterPt φ hν₂_cl (T_A w)
    (tendsto_avgBundleMeasure_box_sub φ T_A hT_A_cont hT_A_add ν₁ w)

/-- Right-invariance of the normalized Haar probability measure on compact `M`. -/
private theorem map_mul_right_boostCentralizerK_haar [MeasurableSpace G] [BorelSpace G] (m : Mgrp) :
    Measure.map (· * m) (Measure.haarMeasure (boostCentralizerKPositiveCompacts (E := E))) =
      Measure.haarMeasure (boostCentralizerKPositiveCompacts (E := E)) := by
  let μM : Measure Mgrp := Measure.haarMeasure (boostCentralizerKPositiveCompacts (E := E))
  have _ : IsProbabilityMeasure μM := ⟨Measure.haarMeasure_self⟩
  let νr : Measure Mgrp := Measure.map (· * m) μM
  have _ : IsProbabilityMeasure νr :=
    ⟨by rw [Measure.map_apply (continuous_mul_const m).measurable MeasurableSet.univ,
        preimage_univ, measure_univ]⟩
  have _ : νr.IsMulLeftInvariant := ⟨fun a ↦ by
    change Measure.map (a * ·) (Measure.map (· * m) μM) = Measure.map (· * m) μM
    rw [Measure.map_map (continuous_const_mul a).measurable (continuous_mul_const m).measurable]
    have hcomm : (a * ·) ∘ (· * m) = (· * m) ∘ (a * ·) := funext fun x ↦ by simp [mul_assoc]
    rw [hcomm, ← Measure.map_map (continuous_mul_const m).measurable
      (continuous_const_mul a).measurable, (measurePreserving_mul_left μM a).map_eq]⟩
  have _ : νr.Regular := Measure.regular_of_isMulLeftInvariant isCompact_univ
    ⟨1, by rw [interior_univ]; trivial⟩ (by simp)
  have hsc : νr = (Measure.haarScalarFactor νr μM : ℝ≥0∞) • μM :=
    Measure.isMulLeftInvariant_eq_smul_of_regular νr μM
  have huniv := congrArg (fun μ : Measure Mgrp ↦ μ Set.univ) hsc
  simp only [measure_univ, smul_apply, smul_eq_mul, mul_one] at huniv
  change νr = μM
  rw [hsc, ← huniv, one_smul]

/-- Existence of a right-`P⁻`-invariant probability measure on `FurstenbergBundle S φ` projecting to
the right-`G`-invariant probability measure `mX` on `LeftCosetSpace Γ₁`. -/
private theorem exists_lowerParabolic_invariant_bundle_measure
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace V] [BorelSpace V]
    (Γ₁ : Subgroup G) [DiscreteTopology Γ₁] (φ : Γ₁ →* OrthochronousLorentz V)
    (mX : Measure (LeftCosetSpace Γ₁)) [IsProbabilityMeasure mX]
    (hmX_inv : ∀ h : G, mX.map (fun x ↦ leftCosetMulRight x h) = mX) :
    ∃ ν : ProbabilityMeasure (FurstenbergBundle S φ),
      ν.toMeasure.map (furstenbergProj φ) = mX ∧
      ∀ p : Pminus,
        ν.toMeasure.map (fun z ↦ furstenbergMulRight φ z p.1) = ν.toMeasure := by
  have _ : T2Space (FurstenbergBundle S φ) := t2Space_furstenbergBundle φ
  have _ : LocallyCompactSpace (FurstenbergBundle S φ) := locallyCompactSpace_furstenbergBundle φ
  have _ : TopologicalSpace.MetrizableSpace (FurstenbergBundle S φ) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  obtain ⟨ν₂, hν₂_proj, hν₂_N, hν₂_A⟩ :=
    exists_AN_invariant_bundle_measure Γ₁ φ mX hmX_inv
  let Nset : Set G := Set.range (lorentzLowerHorocycleSO (E := E))
  let μM : Measure Mgrp := Measure.haarMeasure (boostCentralizerKPositiveCompacts (E := E))
  have _ : IsProbabilityMeasure μM := ⟨Measure.haarMeasure_self⟩
  let ν₃ := avgBundleMeasure φ μM (Subtype.val : Mgrp → G) continuous_subtype_val ν₂
  have hν₃_proj : ν₃.toMeasure.map (furstenbergProj φ) = mX :=
    avgBundleMeasure_map_proj φ μM Subtype.val continuous_subtype_val ν₂ mX hmX_inv hν₂_proj
  have hν₃_N : ∀ y : E,
      ν₃.toMeasure.map (fun z ↦ furstenbergMulRight φ z (lorentzLowerHorocycleSO y)) =
        ν₃.toMeasure := fun y ↦
    avgBundleMeasure_invariant_of_normalizes φ μM Subtype.val continuous_subtype_val ν₂ Nset
      (by rintro _ ⟨z, rfl⟩; exact hν₂_N z) (by
        rintro _ ⟨z, rfl⟩ m
        obtain ⟨A, hA, -⟩ := boostCentralizerK_conj_lowerHorocycleSO m
        exact ⟨A z, (hA z).symm⟩) ⟨y, rfl⟩
  have hν₃_A : ∀ t : ℝ,
      ν₃.toMeasure.map (fun z ↦ furstenbergMulRight φ z (lorentzBoostSO t)) = ν₃.toMeasure := by
    let Aset : Set G := Set.range (lorentzBoostSO (E := E))
    intro t
    exact avgBundleMeasure_invariant_of_normalizes φ μM Subtype.val continuous_subtype_val ν₂ Aset
      (by rintro _ ⟨s, rfl⟩; exact hν₂_A s) (by
        rintro _ ⟨s, rfl⟩ m
        refine ⟨s, ?_⟩
        rw [boostCentralizerK_comm_boost m s]; group) ⟨t, rfl⟩
  have hν₃_M : ∀ m : Mgrp,
      ν₃.toMeasure.map (fun z ↦ furstenbergMulRight φ z m.1) = ν₃.toMeasure := fun m ↦ by
    have hmul_cont := continuous_furstenbergMulRight_const φ m.1
    have heq : (ProbabilityMeasure.map ν₃ (fun z ↦ furstenbergMulRight φ z m.1)).toFiniteMeasure =
        ν₃.toFiniteMeasure := by
      apply FiniteMeasure.ext_of_forall_integral_eq
      intro f
      change ∫ z, f z ∂Measure.map (fun z ↦ furstenbergMulRight φ z m.1) ν₃.toMeasure =
        ∫ z, f z ∂ν₃.toMeasure
      rw [integral_map hmul_cont.measurable.aemeasurable f.continuous.aestronglyMeasurable]
      let fm : FurstenbergBundle S φ →ᵇ ℝ := f.compContinuous ⟨_, hmul_cont⟩
      have h1 : ∫ z, f (furstenbergMulRight φ z m.1) ∂ν₃.toMeasure =
          ∫ z, fm z ∂ν₃.toMeasure := rfl
      rw [h1, integral_avgBundleMeasure, integral_avgBundleMeasure]
      have hcomp : (fun m' : Mgrp ↦
          ∫ z, fm (furstenbergMulRight φ z m'.1) ∂(ν₂ : Measure (FurstenbergBundle S φ))) =
          (fun m' : Mgrp ↦
            ∫ z, f (furstenbergMulRight φ z (m' * m).1)
              ∂(ν₂ : Measure (FurstenbergBundle S φ))) :=
        funext fun m' ↦ integral_congr_ae (ae_of_all _ fun z ↦ by
          simp [fm, furstenbergMulRight_mul])
      rw [hcomp]
      have _ : IsProbabilityMeasure ν₂.toMeasure := ν₂.prop
      let gM : Mgrp → ℝ := fun m' ↦
        ∫ z, f (furstenbergMulRight φ z m'.1) ∂(ν₂ : Measure (FurstenbergBundle S φ))
      have hgM_cont : Continuous gM := by
        refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ ‖f‖) ?_ ?_ ?_ ?_
        · intro m'
          exact (f.continuous.comp
            (continuous_furstenbergMulRight_const φ m'.1)).aestronglyMeasurable
        · intro m'; exact ae_of_all _ fun z ↦ f.norm_coe_le_norm _
        · exact integrable_const ‖f‖
        · exact ae_of_all _ fun z ↦
            f.continuous.comp ((continuous_furstenbergMulRight φ).comp
              (continuous_const.prodMk continuous_subtype_val))
      have hmap_int := integral_map (continuous_mul_const m).measurable.aemeasurable
        hgM_cont.aestronglyMeasurable (μ := μM)
      rw [map_mul_right_boostCentralizerK_haar m] at hmap_int
      exact hmap_int.symm
    exact congrArg Subtype.val heq
  refine ⟨ν₃, hν₃_proj, fun p ↦ ?_⟩
  obtain ⟨⟨y, t, m⟩, rfl⟩ := lowerParabolicHomeomorph.surjective p
  have hcomp : (fun z : FurstenbergBundle S φ ↦
      furstenbergMulRight φ z (lowerParabolicHomeomorph (y, t, m)).1) =
      (fun z ↦ furstenbergMulRight φ z m.1) ∘
        ((fun z ↦ furstenbergMulRight φ z (lorentzBoostSO t)) ∘
          (fun z ↦ furstenbergMulRight φ z (lorentzLowerHorocycleSO y))) := by
    ext z; change furstenbergMulRight φ z (lorentzLowerHorocycleSO y * lorentzBoostSO t * m.1) = _
    simp [furstenbergMulRight_mul]
  have hmr : ∀ g : G, Measurable (fun z : FurstenbergBundle S φ ↦ furstenbergMulRight φ z g) :=
    fun g ↦ (continuous_furstenbergMulRight_const φ g).measurable
  rw [hcomp, ← Measure.map_map (hmr m.1) ((hmr (lorentzBoostSO t)).comp
    (hmr (lorentzLowerHorocycleSO y))),
    ← Measure.map_map (hmr (lorentzBoostSO t)) (hmr (lorentzLowerHorocycleSO y)),
    hν₃_N y, hν₃_A t, hν₃_M m]

/-- Disintegration lift: produces a Borel measurable map `Φ : G → ProbabilityMeasure S` that is
strictly `Γ₁`-equivariant everywhere and a.e. right-`P⁻`-invariant. -/
private theorem exists_equivariant_lowerParabolic_invariant_map
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace G] [BorelSpace G]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (Γ₁ Γ₂ : Subgroup G)
    (hlat₁ : Γ₁.IsMeasureLattice (specialLorentzHaarMeasure (E' := E)))
    (φ : Γ₁ →* Γ₂) :
    ∃ Φ : G → ProbabilityMeasure S,
      Measurable Φ ∧
      (∀ (γ : Γ₁) (g : G), Φ (γ.1 * g) = (Φ g).map ((φ γ).1.1 • ·)) ∧
      (∀ p : Pminus, ∀ᵐ g ∂specialLorentzHaarMeasure (E' := E), Φ (g * p.1) = Φ g) := by
  classical
  let μG := specialLorentzHaarMeasure (E' := E)
  have _ : μG.IsMulRightInvariant := isMulRightInvariant_specialLorentzHaarMeasure (E := E) hdim
  have _ : μG.IsInvInvariant := isInvInvariant_specialLorentzHaarMeasure (E := E) hdim
  have hlat₁' := hlat₁
  rw [Subgroup.isMeasureLattice_iff] at hlat₁'
  obtain ⟨hdisc, hcnt, -, -, -⟩ := hlat₁'
  obtain ⟨𝓕, h𝓕_meas, h𝓕, hzero, htop⟩ := exists_measurable_fundamentalDomain_op hdim Γ₁ hlat₁
  let νQ := QuotientGroup.quotientProbMeasure Γ₁ μG 𝓕
  have _ : IsProbabilityMeasure νQ :=
    QuotientGroup.isProbabilityMeasure_quotientProbMeasure hzero htop
  have _ : SMulInvariantMeasure G (G ⧸ Γ₁) νQ :=
    QuotientGroup.smulInvariantMeasure_quotientProbMeasure h𝓕
  have _ : BorelSpace (G ⧸ Γ₁) := borelSpace_quotientGroup_of_discrete Γ₁
  let eX : LeftCosetSpace Γ₁ ≃ₜ (G ⧸ Γ₁) := leftCosetHomeomorphQuotientGroup Γ₁
  let mX : Measure (LeftCosetSpace Γ₁) := Measure.map eX.symm νQ
  have _ : IsProbabilityMeasure mX :=
    ⟨by rw [Measure.map_apply eX.symm.continuous.measurable MeasurableSet.univ,
        preimage_univ, measure_univ]⟩
  have hmX_inv : ∀ h : G, mX.map (fun x ↦ leftCosetMulRight x h) = mX := fun h ↦ by
    have hmul_meas : Measurable (fun x : LeftCosetSpace Γ₁ ↦ leftCosetMulRight x h) :=
      ((continuous_leftCosetMulRight Γ₁).comp (continuous_id.prodMk continuous_const)).measurable
    change (Measure.map eX.symm νQ).map (fun x ↦ leftCosetMulRight x h) = Measure.map eX.symm νQ
    rw [Measure.map_map hmul_meas eX.symm.continuous.measurable]
    have hcomp : (fun x ↦ leftCosetMulRight x h) ∘ eX.symm = eX.symm ∘ (h⁻¹ • ·) := by
      ext y
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      change leftCosetMk Γ₁ (g⁻¹ * h) = leftCosetMk Γ₁ (h⁻¹ * g)⁻¹
      rw [mul_inv_rev, inv_inv]
    rw [hcomp, ← Measure.map_map eX.symm.continuous.measurable
      (continuous_const_smul h⁻¹).measurable, (measurePreserving_smul h⁻¹ νQ).map_eq]
  have hmX_null : ∀ {A : Set (LeftCosetSpace Γ₁)}, MeasurableSet A →
      (mX A = 0 ↔ μG (leftCosetMk Γ₁ ⁻¹' A) = 0) := fun {A} hA ↦ by
    let T : Set (G ⧸ Γ₁) := eX.symm ⁻¹' A
    have hT : MeasurableSet T := hA.preimage eX.symm.continuous.measurable
    have hmX_T : mX A = νQ T := Measure.map_apply eX.symm.continuous.measurable hA
    rw [hmX_T, QuotientGroup.quotientProbMeasure_apply_of_ne_zero_ne_top hzero htop hT,
      mul_eq_zero, ENNReal.inv_eq_zero]
    simp only [htop, false_or]
    have hpre_eq : QuotientGroup.mk ⁻¹' T = Inv.inv ⁻¹' (leftCosetMk Γ₁ ⁻¹' A) := by
      ext g; rfl
    have hinv_iff : μG (QuotientGroup.mk ⁻¹' T) = 0 ↔ μG (leftCosetMk Γ₁ ⁻¹' A) = 0 := by
      rw [hpre_eq, Measure.measure_preimage_inv]
    rw [← hinv_iff]
    constructor
    · intro hT𝓕
      have hsub : ∀ᵐ g ∂μG, g ∈ QuotientGroup.mk ⁻¹' T →
          ∃ γ : Γ₁.op, g ∈ (γ • ·) ⁻¹' (QuotientGroup.mk ⁻¹' T ∩ 𝓕) := by
        filter_upwards [h𝓕.ae_covers] with g ⟨γ, hγ⟩ hgT
        refine ⟨γ, ?_, hγ⟩
        change QuotientGroup.mk (g * MulOpposite.unop γ.1) ∈ T
        rwa [QuotientGroup.mk_mul_of_mem g γ.2]
      have hnull_u : μG (⋃ γ : Γ₁.op, (γ • ·) ⁻¹' (QuotientGroup.mk ⁻¹' T ∩ 𝓕)) = 0 := by
        refine measure_iUnion_null fun γ ↦ ?_
        have hmp := measurePreserving_mul_right μG (MulOpposite.unop γ.1)
        change μG ((· * MulOpposite.unop γ.1) ⁻¹' (QuotientGroup.mk ⁻¹' T ∩ 𝓕)) = 0
        rw [hmp.measure_preimage ((measurableSet_quotient.mp hT).inter h𝓕_meas).nullMeasurableSet]
        exact hT𝓕
      have hsub_ae : (QuotientGroup.mk ⁻¹' T : Set G) ≤ᵐ[μG]
          ⋃ γ : Γ₁.op, (γ • ·) ⁻¹' (QuotientGroup.mk ⁻¹' T ∩ 𝓕) := by
        filter_upwards [hsub] with g hg hgT
        exact mem_iUnion.mpr (hg hgT)
      exact measure_mono_null_ae hsub_ae hnull_u
    · exact measure_mono_null inter_subset_left
  let φ' := twistSphereHom φ
  obtain ⟨ν₃, hν₃_proj, hν₃_P⟩ :=
    exists_lowerParabolic_invariant_bundle_measure Γ₁ φ' mX hmX_inv
  have _ : IsProbabilityMeasure ν₃.toMeasure := ν₃.prop
  obtain ⟨σ, hσ_meas, hσ_sec⟩ := exists_measurable_section_leftCosetMk Γ₁
  have hcoc_mem : ∀ g : G, g * (σ (leftCosetMk Γ₁ g))⁻¹ ∈ Γ₁ := fun g ↦ by
    obtain ⟨γ, hγ⟩ := (leftCosetMk_eq_iff Γ₁).mp (hσ_sec (leftCosetMk Γ₁ g))
    have hmul : g * (σ (leftCosetMk Γ₁ g))⁻¹ = γ.1 := by
      calc g * (σ (leftCosetMk Γ₁ g))⁻¹
          = (γ.1 * σ (leftCosetMk Γ₁ g)) * (σ (leftCosetMk Γ₁ g))⁻¹ := by rw [hγ]
        _ = γ.1 := by group
    rw [hmul]; exact γ.2
  let coc : G → Γ₁ := fun g ↦ ⟨g * (σ (leftCosetMk Γ₁ g))⁻¹, hcoc_mem g⟩
  have hcoc_mul_left : ∀ (γ : Γ₁) (g : G), coc (γ.1 * g) = γ * coc g := fun γ g ↦ Subtype.ext <| by
    simp only [coc, leftCosetMk_mul_left, Subgroup.coe_mul, mul_assoc]
  have hcoc_sec : ∀ x : LeftCosetSpace Γ₁, coc (σ x) = 1 := fun x ↦ Subtype.ext <| by
    simp [coc, hσ_sec x]
  have hcoc_meas : ∀ γ : Γ₁, MeasurableSet (coc ⁻¹' {γ}) := fun γ ↦ by
    have heq : coc ⁻¹' {γ} = (fun g : G ↦ g * (σ (leftCosetMk Γ₁ g))⁻¹) ⁻¹' {γ.1} := by
      ext g; simp [coc, Subtype.ext_iff]
    rw [heq]
    exact (measurable_id.mul
      (measurable_inv.comp (hσ_meas.comp (continuous_leftCosetMk Γ₁).measurable)))
      (measurableSet_singleton γ.1)
  let τ_fun : FurstenbergBundle S φ' → LeftCosetSpace Γ₁ × S :=
    Quotient.lift (fun p : G × S ↦ (leftCosetMk Γ₁ p.1, (φ (coc p.1)⁻¹).1.1 • p.2))
      fun ⟨g₁, ξ₁⟩ ⟨g₂, ξ₂⟩ ⟨γ, h₁, h₂⟩ ↦ by
        dsimp only at h₁ h₂
        refine Prod.ext ((leftCosetMk_eq_iff Γ₁).mpr ⟨γ, h₁⟩) ?_
        change φ' (coc g₁)⁻¹ • ξ₁ = φ' (coc g₂)⁻¹ • ξ₂
        rw [← h₁, ← h₂, hcoc_mul_left, mul_inv_rev, map_mul, mul_smul]
        congr 1
        rw [map_inv, inv_smul_smul]
  let τ_inv : LeftCosetSpace Γ₁ × S → FurstenbergBundle S φ' :=
    fun p ↦ furstenbergMk φ' (σ p.1, p.2)
  have hτ_left : ∀ z : FurstenbergBundle S φ', τ_inv (τ_fun z) = z := fun z ↦
    Quotient.inductionOn z fun ⟨g, ξ⟩ ↦ by
      change furstenbergMk φ' (σ (leftCosetMk Γ₁ g), (φ (coc g)⁻¹).1.1 • ξ) =
        furstenbergMk φ' (g, ξ)
      refine (furstenbergMk_eq_iff φ').mpr ⟨coc g, ?_, ?_⟩
      · change g * (σ (leftCosetMk Γ₁ g))⁻¹ * σ (leftCosetMk Γ₁ g) = g; simp
      · change (φ (coc g)).1.1 • ((φ (coc g)⁻¹).1.1 • ξ) = ξ
        simp [map_inv, smul_inv_smul]
  have hτ_right : ∀ p : LeftCosetSpace Γ₁ × S, τ_fun (τ_inv p) = p := fun ⟨x, ξ⟩ ↦ by
    change (leftCosetMk Γ₁ (σ x), (φ (coc (σ x))⁻¹).1.1 • ξ) = (x, ξ)
    simp [hσ_sec x, hcoc_sec x]
  have hτ_inv_meas : Measurable τ_inv :=
    (continuous_furstenbergMk φ').measurable.comp
      ((hσ_meas.comp measurable_fst).prodMk measurable_snd)
  have hτ_fun_meas : Measurable τ_fun := by
    refine measurable_of_comp_furstenbergMk φ' ?_
    refine ((continuous_leftCosetMk Γ₁).measurable.comp measurable_fst).prodMk ?_
    intro A hA
    have hpre : (fun p : G × S ↦ (φ (coc p.1)⁻¹).1.1 • p.2) ⁻¹' A =
        ⋃ γ : Γ₁, ((coc ⁻¹' {γ}) ×ˢ (Set.univ : Set S)) ∩
          (fun p : G × S ↦ (φ γ⁻¹).1.1 • p.2) ⁻¹' A := by
      ext ⟨g, ξ⟩
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_prod, mem_singleton_iff, mem_univ,
        and_true]
      exact ⟨fun h ↦ ⟨coc g, rfl, h⟩, fun ⟨γ, hγ, h⟩ ↦ by rwa [hγ]⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun γ ↦
      ((hcoc_meas γ).prod MeasurableSet.univ).inter
        (hA.preimage ((continuous_const_smul (φ γ⁻¹).1.1).comp continuous_snd).measurable)
  let τ : FurstenbergBundle S φ' ≃ᵐ LeftCosetSpace Γ₁ × S :=
    { toFun := τ_fun, invFun := τ_inv, left_inv := hτ_left, right_inv := hτ_right,
      measurable_toFun := hτ_fun_meas, measurable_invFun := hτ_inv_meas }
  have _ : Nonempty S := ⟨sphereInfinity⟩
  have _ : StandardBorelSpace S := inferInstance
  let ρ : Measure (LeftCosetSpace Γ₁ × S) := ν₃.toMeasure.map τ
  have _ : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply τ.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hρ_fst : ρ.fst = mX := by
    change Measure.map Prod.fst (ν₃.toMeasure.map τ) = mX
    rw [Measure.map_map measurable_fst τ.measurable]
    have hcomp : Prod.fst ∘ τ = furstenbergProj φ' := funext fun z ↦
      Quotient.inductionOn z fun _ ↦ rfl
    rw [hcomp, hν₃_proj]
  let κ : Kernel (LeftCosetSpace Γ₁) S := ρ.condKernel
  have hκ_disint : mX ⊗ₘ κ = ρ := by rw [← hρ_fst]; exact Measure.disintegrate ρ ρ.condKernel
  have hκ_P : ∀ p : Pminus, ∀ᵐ x ∂mX,
      κ (leftCosetMulRight x p.1) =
        (κ x).map ((φ (coc (σ x * p.1))⁻¹).1.1 • ·) := fun p ↦ by
    let Rp : LeftCosetSpace Γ₁ × S → LeftCosetSpace Γ₁ × S :=
      fun q ↦ (leftCosetMulRight q.1 p.1, (φ (coc (σ q.1 * p.1))⁻¹).1.1 • q.2)
    have hRp_eq : Rp = τ ∘ (fun z ↦ furstenbergMulRight φ' z p.1) ∘ τ.symm := by
      ext ⟨x, ξ⟩
      · change leftCosetMulRight x p.1 = leftCosetMulRight (leftCosetMk Γ₁ (σ x)) p.1
        rw [hσ_sec x]
      · rfl
    have hRp_meas : Measurable Rp := by
      rw [hRp_eq]
      exact τ.measurable.comp
        (((continuous_furstenbergMulRight φ').comp
          (continuous_id.prodMk continuous_const)).measurable.comp τ.symm.measurable)
    have hρ_Rp : ρ.map Rp = ρ := by
      have hmr_p : Measurable (fun z : FurstenbergBundle S φ' ↦ furstenbergMulRight φ' z p.1) :=
        ((continuous_furstenbergMulRight φ').comp
          (continuous_id.prodMk continuous_const)).measurable
      change (ν₃.toMeasure.map τ).map Rp = ν₃.toMeasure.map τ
      rw [Measure.map_map hRp_meas τ.measurable]
      have hcomp : Rp ∘ τ = τ ∘ (fun z ↦ furstenbergMulRight φ' z p.1) := by
        rw [hRp_eq]; ext z <;> simp
      rw [hcomp, ← Measure.map_map τ.measurable hmr_p, hν₃_P p]
    let c_fun : LeftCosetSpace Γ₁ → Γ₁ :=
      fun x ↦ coc (σ (leftCosetMulRight x p.1⁻¹) * p.1)
    have hc_meas : ∀ γ : Γ₁, MeasurableSet (c_fun ⁻¹' {γ}) := fun γ ↦ by
      have harg : Measurable (fun x : LeftCosetSpace Γ₁ ↦ σ (leftCosetMulRight x p.1⁻¹) * p.1) :=
        (hσ_meas.comp ((continuous_leftCosetMulRight Γ₁).comp
          (continuous_id.prodMk continuous_const)).measurable).mul measurable_const
      exact harg (hcoc_meas γ)
    let κp : Kernel (LeftCosetSpace Γ₁) S :=
      { toFun := fun x ↦ (κ (leftCosetMulRight x p.1⁻¹)).map ((φ (c_fun x)⁻¹).1.1 • ·)
        measurable' := by
          refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
          have hκ_shift : Measurable (fun x : LeftCosetSpace Γ₁ ↦
              κ (leftCosetMulRight x p.1⁻¹)) :=
            κ.measurable.comp ((continuous_leftCosetMulRight Γ₁).comp
              (continuous_id.prodMk continuous_const)).measurable
          have heval : (fun x : LeftCosetSpace Γ₁ ↦
              ((κ (leftCosetMulRight x p.1⁻¹)).map ((φ (c_fun x)⁻¹).1.1 • ·)) A) =
              fun x ↦ κ (leftCosetMulRight x p.1⁻¹) (((φ (c_fun x)⁻¹).1.1 • ·) ⁻¹' A) :=
            funext fun x ↦ Measure.map_apply (continuous_const_smul _).measurable hA
          rw [heval]
          intro B hB
          have hpre : (fun x ↦ κ (leftCosetMulRight x p.1⁻¹)
                (((φ (c_fun x)⁻¹).1.1 • ·) ⁻¹' A)) ⁻¹' B =
              ⋃ γ : Γ₁, c_fun ⁻¹' {γ} ∩
                (fun x ↦ κ (leftCosetMulRight x p.1⁻¹) (((φ γ⁻¹).1.1 • ·) ⁻¹' A)) ⁻¹' B := by
            ext x
            simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
            exact ⟨fun h ↦ ⟨c_fun x, rfl, h⟩, fun ⟨γ, hγ, h⟩ ↦ by rwa [hγ]⟩
          rw [hpre]
          exact MeasurableSet.iUnion fun γ ↦
            (hc_meas γ).inter
              ((Measure.measurable_coe (hA.preimage (continuous_const_smul _).measurable)).comp
                hκ_shift hB) }
    have _ : IsMarkovKernel κp := ⟨fun x ↦
      ⟨by
        change ((κ (leftCosetMulRight x p.1⁻¹)).map ((φ (c_fun x)⁻¹).1.1 • ·)) Set.univ = 1
        rw [Measure.map_apply (continuous_const_smul _).measurable MeasurableSet.univ,
          preimage_univ, measure_univ]⟩⟩
    have hcomp_eq : ρ = ρ.fst ⊗ₘ κp := by
      rw [hρ_fst, ← hρ_Rp, ← hκ_disint]
      ext B hB
      rw [Measure.map_apply hRp_meas hB, Measure.compProd_apply (hB.preimage hRp_meas),
        Measure.compProd_apply hB]
      have hmp : MeasurePreserving (fun x ↦ leftCosetMulRight x p.1) mX mX :=
        ⟨((continuous_leftCosetMulRight Γ₁).comp
          (continuous_id.prodMk continuous_const)).measurable, hmX_inv p.1⟩
      have hmeas_g : Measurable (fun x : LeftCosetSpace Γ₁ ↦ κp x (Prod.mk x ⁻¹' B)) :=
        Kernel.measurable_kernel_prodMk_left hB
      rw [← hmp.lintegral_comp hmeas_g]
      refine lintegral_congr fun x ↦ ?_
      have hshift : leftCosetMulRight (leftCosetMulRight x p.1) p.1⁻¹ = x := by
        rw [leftCosetMulRight_mul, mul_inv_cancel, leftCosetMulRight_one]
      change κ x (Prod.mk x ⁻¹' (Rp ⁻¹' B)) =
        ((κ (leftCosetMulRight (leftCosetMulRight x p.1) p.1⁻¹)).map
          ((φ (c_fun (leftCosetMulRight x p.1))⁻¹).1.1 • ·))
          (Prod.mk (leftCosetMulRight x p.1) ⁻¹' B)
      rw [Measure.map_apply (continuous_const_smul _).measurable
        (hB.preimage measurable_prodMk_left)]
      simp only [c_fun, hshift]
      rfl
    have hae := eq_condKernel_of_measure_eq_compProd κp hcomp_eq
    rw [hρ_fst] at hae
    have hmp : MeasurePreserving (fun x ↦ leftCosetMulRight x p.1) mX mX :=
      ⟨((continuous_leftCosetMulRight Γ₁).comp
        (continuous_id.prodMk continuous_const)).measurable, hmX_inv p.1⟩
    filter_upwards [hmp.quasiMeasurePreserving.ae hae] with x hx
    have hshift : leftCosetMulRight (leftCosetMulRight x p.1) p.1⁻¹ = x := by
      rw [leftCosetMulRight_mul, mul_inv_cancel, leftCosetMulRight_one]
    change ((κ (leftCosetMulRight (leftCosetMulRight x p.1) p.1⁻¹)).map
      ((φ (c_fun (leftCosetMulRight x p.1))⁻¹).1.1 • ·)) =
      κ (leftCosetMulRight x p.1) at hx
    simp only [c_fun, hshift] at hx
    exact hx.symm
  let Φ : G → ProbabilityMeasure S := fun g ↦
    ProbabilityMeasure.map (⟨κ (leftCosetMk Γ₁ g), inferInstance⟩ : ProbabilityMeasure S)
      ((φ (coc g)).1.1 • ·)
  have hΦ_meas : Measurable Φ := by
    have hbase : Measurable (fun g : G ↦ (⟨κ (leftCosetMk Γ₁ g), inferInstance⟩ :
        ProbabilityMeasure S)) :=
      (κ.measurable.comp (continuous_leftCosetMk Γ₁).measurable).subtype_mk
    intro A hA
    have hpre : Φ ⁻¹' A = ⋃ γ : Γ₁, coc ⁻¹' {γ} ∩
        (fun g : G ↦ ProbabilityMeasure.map
          (⟨κ (leftCosetMk Γ₁ g), inferInstance⟩ : ProbabilityMeasure S)
          ((φ γ).1.1 • ·)) ⁻¹' A := by
      ext g
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, Φ]
      exact ⟨fun h ↦ ⟨coc g, rfl, h⟩, fun ⟨γ, hγ, h⟩ ↦ by rwa [hγ]⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun γ ↦
      (hcoc_meas γ).inter
        (((ProbabilityMeasure.continuous_map (continuous_const_smul (φ γ).1.1)).measurable.comp
          hbase) hA)
  have hΦ_equiv : ∀ (γ : Γ₁) (g : G), Φ (γ.1 * g) = (Φ g).map ((φ γ).1.1 • ·) := fun γ g ↦ by
    apply Subtype.ext
    change (κ (leftCosetMk Γ₁ (γ.1 * g))).map ((φ (coc (γ.1 * g))).1.1 • ·) =
      ((κ (leftCosetMk Γ₁ g)).map ((φ (coc g)).1.1 • ·)).map ((φ γ).1.1 • ·)
    rw [leftCosetMk_mul_left, hcoc_mul_left, map_mul, Subgroup.coe_mul, Subgroup.coe_mul,
      Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable]
    congr 1; ext ξ; simp [mul_smul]
  have hΦ_P : ∀ p : Pminus, ∀ᵐ g ∂μG, Φ (g * p.1) = Φ g := fun p ↦ by
    have hnull_X : mX {x : LeftCosetSpace Γ₁ |
        κ (leftCosetMulRight x p.1) ≠ (κ x).map ((φ (coc (σ x * p.1))⁻¹).1.1 • ·)} = 0 :=
      ae_iff.mp (hκ_P p)
    have hnull_X_meas : MeasurableSet {x : LeftCosetSpace Γ₁ |
        κ (leftCosetMulRight x p.1) ≠ (κ x).map ((φ (coc (σ x * p.1))⁻¹).1.1 • ·)} := by
      let κP : LeftCosetSpace Γ₁ → ProbabilityMeasure S := fun x ↦ ⟨κ x, inferInstance⟩
      have hκP_meas : Measurable κP := κ.measurable.subtype_mk
      let c_x : LeftCosetSpace Γ₁ → Γ₁ := fun x ↦ coc (σ x * p.1)
      have hc_x_meas : ∀ γ : Γ₁, MeasurableSet (c_x ⁻¹' {γ}) := fun γ ↦
        (hσ_meas.mul measurable_const) (hcoc_meas γ)
      let rhs : LeftCosetSpace Γ₁ → ProbabilityMeasure S :=
        fun x ↦ ProbabilityMeasure.map (κP x) ((φ (c_x x)⁻¹).1.1 • ·)
      have hrhs_meas : Measurable rhs := by
        intro A hA
        have hpre : rhs ⁻¹' A = ⋃ γ : Γ₁, c_x ⁻¹' {γ} ∩
            (fun x ↦ ProbabilityMeasure.map (κP x) ((φ γ⁻¹).1.1 • ·)) ⁻¹' A := by
          ext x
          simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, rhs]
          exact ⟨fun h ↦ ⟨c_x x, rfl, h⟩, fun ⟨γ, hγ, h⟩ ↦ by rwa [hγ]⟩
        rw [hpre]
        exact MeasurableSet.iUnion fun γ ↦
          (hc_x_meas γ).inter
            (((ProbabilityMeasure.continuous_map
              (continuous_const_smul (φ γ⁻¹).1.1)).measurable.comp hκP_meas) hA)
      have hdiag : MeasurableSet {q : ProbabilityMeasure S × ProbabilityMeasure S | q.1 ≠ q.2} :=
        isClosed_diagonal.isOpen_compl.measurableSet
      have heq_set : {x : LeftCosetSpace Γ₁ |
          κ (leftCosetMulRight x p.1) ≠ (κ x).map ((φ (coc (σ x * p.1))⁻¹).1.1 • ·)} =
          (fun x ↦ (κP (leftCosetMulRight x p.1), rhs x)) ⁻¹'
            {q : ProbabilityMeasure S × ProbabilityMeasure S | q.1 ≠ q.2} := by
        ext x
        simp only [mem_ofPred_eq, mem_preimage, ne_eq, κP, rhs, c_x]
        exact not_congr ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      rw [heq_set]
      exact hdiag.preimage ((hκP_meas.comp ((continuous_leftCosetMulRight Γ₁).comp
        (continuous_id.prodMk continuous_const)).measurable).prodMk hrhs_meas)
    have hgood : ∀ᵐ g ∂μG,
        κ (leftCosetMulRight (leftCosetMk Γ₁ g) p.1) =
          (κ (leftCosetMk Γ₁ g)).map ((φ (coc (σ (leftCosetMk Γ₁ g) * p.1))⁻¹).1.1 • ·) := by
      rw [ae_iff]
      exact (hmX_null hnull_X_meas).mp hnull_X
    filter_upwards [hgood] with g hg
    apply Subtype.ext
    change (κ (leftCosetMulRight (leftCosetMk Γ₁ g) p.1)).map ((φ (coc (g * p.1))).1.1 • ·) =
      (κ (leftCosetMk Γ₁ g)).map ((φ (coc g)).1.1 • ·)
    rw [hg, Measure.map_map (continuous_const_smul _).measurable
      (continuous_const_smul _).measurable]
    have hcoc_rel : coc (g * p.1) = coc g * coc (σ (leftCosetMk Γ₁ g) * p.1) := by
      apply Subtype.ext
      change g * p.1 * (σ (leftCosetMk Γ₁ (g * p.1)))⁻¹ =
        (g * (σ (leftCosetMk Γ₁ g))⁻¹) *
          (σ (leftCosetMk Γ₁ g) * p.1 * (σ (leftCosetMk Γ₁ (σ (leftCosetMk Γ₁ g) * p.1)))⁻¹)
      have hsame : leftCosetMk Γ₁ (σ (leftCosetMk Γ₁ g) * p.1) = leftCosetMk Γ₁ (g * p.1) := by
        change leftCosetMulRight (leftCosetMk Γ₁ (σ (leftCosetMk Γ₁ g))) p.1 = _
        rw [hσ_sec]; rfl
      rw [hsame]; group
    congr 1; ext ξ
    simp only [Function.comp_apply, hcoc_rel, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv,
      ← mul_smul]
    congr 1; group
  exact ⟨Φ, hΦ_meas, hΦ_equiv, hΦ_P⟩

/-- **Existence of a measurable `φ`-equivariant Furstenberg boundary map**:
for any lattice `Γ₁ ≤ SO⁺(n, 1)` (`n ≥ 2`) and any group homomorphism `φ : Γ₁ →* Γ₂` into a
subgroup `Γ₂ ≤ SO⁺(n, 1)`, there exists a Borel measurable map `μ : S → ProbabilityMeasure S`
such that `∀ γ : Γ₁, ∀ᵐ θ ∂sphereProbMeasure V, μ (γ • θ) = (μ θ).map (φ γ • ·)`. -/
theorem exists_equivariant_furstenbergMap
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace G] [BorelSpace G]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (Γ₁ Γ₂ : Subgroup G)
    (hlat₁ : Γ₁.IsMeasureLattice (specialLorentzHaarMeasure (E' := E)))
    (φ : Γ₁ →* Γ₂) :
    ∃ μ : S → ProbabilityMeasure S,
      Measurable μ ∧
      ∀ γ : Γ₁, ∀ᵐ θ ∂sphereProbMeasure V,
        μ (γ.1.1 • θ) = (μ θ).map ((φ γ).1.1 • ·) := by
  classical
  have _ : StandardBorelSpace S := inferInstance
  let μG := specialLorentzHaarMeasure (E' := E)
  obtain ⟨Φ, hΦ_meas, hΦ_equiv, hΦ_P⟩ :=
    exists_equivariant_lowerParabolic_invariant_map hdim Γ₁ Γ₂ hlat₁ φ
  -- Bruhat descent via `map_bruhatHomeomorph_symm_haar` and Fubini.
  let μP := lowerParabolicRightHaar E
  let F : E × Pminus → ProbabilityMeasure S :=
    fun q ↦ Φ (lorentzUpperHorocycleSO q.1 * q.2.1)
  have hF_meas : Measurable F :=
    hΦ_meas.comp ((continuous_lorentzUpperHorocycleSO.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).measurable
  have hdiag : MeasurableSet {p : ProbabilityMeasure S × ProbabilityMeasure S | p.1 ≠ p.2} :=
    isClosed_diagonal.isOpen_compl.measurableSet
  have hF_right : ∀ q : Pminus, ∀ᵐ xp ∂((volume : Measure E).prod μP),
      F (xp.1, xp.2 * q) = F xp := fun q ↦ by
    obtain ⟨c, hc0, _, hbruhat⟩ := map_bruhatHomeomorph_symm_haar (E := E) hdim
    let Dq : Set (E × Pminus) := {xp | F (xp.1, xp.2 * q) ≠ F xp}
    have hDq_meas : MeasurableSet Dq := by
      have hpair : Measurable (fun xp : E × Pminus ↦ (F (xp.1, xp.2 * q), F xp)) :=
        (hF_meas.comp (measurable_fst.prodMk (measurable_snd.mul measurable_const))).prodMk hF_meas
      exact hdiag.preimage hpair
    have hμG_zero : μG {g : G | Φ (g * q.1) ≠ Φ g} = 0 := ae_iff.mp (hΦ_P q)
    have hval := congrArg (fun m : Measure (E × Pminus) ↦ m Dq) hbruhat
    rw [Measure.map_apply bruhatHomeomorph.symm.continuous.measurable hDq_meas,
      smul_apply, smul_eq_mul] at hval
    have hU_zero : Measure.comap (Subtype.val : bruhatOpenSet E → G) μG
        (bruhatHomeomorph.symm ⁻¹' Dq) = 0 := by
      have hEmb := (isOpen_bruhatOpenSet (E := E)).isOpenEmbedding_subtypeVal.measurableEmbedding
      rw [Measure.comap_apply _ Subtype.val_injective (fun _ hs ↦ hEmb.measurableSet_image.mpr hs)
        μG (hDq_meas.preimage bruhatHomeomorph.symm.continuous.measurable)]
      refine measure_mono_null ?_ hμG_zero
      rintro g ⟨⟨u, hu⟩, hmem, rfl⟩
      have hsymm : bruhatHomeomorph (bruhatHomeomorph.symm ⟨u, hu⟩) = ⟨u, hu⟩ :=
        Homeomorph.apply_symm_apply _ _
      have hu_eq : u = lorentzUpperHorocycleSO (bruhatHomeomorph.symm ⟨u, hu⟩).1 *
          (bruhatHomeomorph.symm ⟨u, hu⟩).2.1 :=
        (congrArg Subtype.val hsymm).symm
      change Φ (u * q.1) ≠ Φ u
      rw [hu_eq, mul_assoc]
      exact hmem
    rw [hU_zero] at hval
    exact ae_iff.mpr ((mul_eq_zero.mp hval.symm).resolve_left hc0)
  let D : Set ((E × Pminus) × Pminus) := {r | F (r.1.1, r.1.2 * r.2) ≠ F r.1}
  have hD_meas : MeasurableSet D := by
    have hdiag : MeasurableSet {p : ProbabilityMeasure S × ProbabilityMeasure S | p.1 ≠ p.2} :=
      isClosed_diagonal.isOpen_compl.measurableSet
    have hpair : Measurable (fun r : (E × Pminus) × Pminus ↦ (F (r.1.1, r.1.2 * r.2), F r.1)) :=
      (hF_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).mul measurable_snd))).prodMk
        (hF_meas.comp measurable_fst)
    exact hdiag.preimage hpair
  have hD_zero : ((volume.prod μP).prod μP) D = 0 := by
    rw [Measure.prod_apply_symm hD_meas]
    exact (lintegral_eq_zero_iff (measurable_measure_prodMk_right hD_meas)).mpr
      (ae_of_all _ fun q ↦ ae_iff.mp (hF_right q))
  have hae_xp : ∀ᵐ xp ∂((volume : Measure E).prod μP), ∀ᵐ q ∂μP, F (xp.1, xp.2 * q) = F xp := by
    rw [Measure.prod_apply hD_meas, lintegral_eq_zero_iff (measurable_measure_prodMk_left hD_meas)]
      at hD_zero
    filter_upwards [hD_zero] with xp hxp
    exact ae_iff.mpr hxp
  let Bad : Set (E × Pminus) := {xp | μP {q : Pminus | F (xp.1, xp.2 * q) ≠ F xp} ≠ 0}
  have hBad_meas : MeasurableSet Bad :=
    (measurable_measure_prodMk_left hD_meas) (measurableSet_singleton 0).compl
  have hBad_zero : ((volume : Measure E).prod μP) Bad = 0 := ae_iff.mp hae_xp
  rw [Measure.prod_apply_symm hBad_meas,
    lintegral_eq_zero_iff (measurable_measure_prodMk_right hBad_meas)] at hBad_zero
  have hμP_ne : μP Set.univ ≠ 0 := by
    let μM : Measure Mgrp := Measure.haarMeasure (boostCentralizerKPositiveCompacts (E := E))
    have _ : IsProbabilityMeasure μM := ⟨Measure.haarMeasure_self⟩
    change Measure.map lowerParabolicHomeomorph (volume.prod (volume.prod μM)) Set.univ ≠ 0
    rw [Measure.map_apply lowerParabolicHomeomorph.continuous.measurable MeasurableSet.univ,
      preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ,
      Measure.prod_prod, measure_univ (μ := μM), mul_one]
    exact mul_ne_zero (isOpen_univ.measure_pos volume ⟨0, trivial⟩).ne'
      (isOpen_univ.measure_pos volume ⟨0, trivial⟩).ne'
  have hex_p0 : ∃ p₀ : Pminus, (volume : Measure E) {x : E | (x, p₀) ∈ Bad} = 0 := by
    by_contra hnot
    push Not at hnot
    have hall : ∀ᵐ p₀ ∂μP, False := by
      filter_upwards [hBad_zero] with p₀ hp₀
      exact hnot p₀ hp₀
    have : μP Set.univ = 0 := by simpa using ae_iff.mp hall
    exact hμP_ne this
  obtain ⟨p₀, hp₀⟩ := hex_p0
  let st0 : S → E := fun θ ↦ if θ = sphereInfinity then 0 else stereoInv θ
  let μ : S → ProbabilityMeasure S := fun θ ↦ F (st0 θ, p₀)
  have hμ_meas : Measurable μ := by
    let U : Set S := {sphereInfinity}ᶜ
    have hst_meas : Measurable st0 := by
      refine measurable_of_isOpen fun W hW ↦ ?_
      have hpre : st0 ⁻¹' W =
          (U ∩ stereoInv ⁻¹' W) ∪ ({sphereInfinity} ∩ if (0 : E) ∈ W then Set.univ else ∅) := by
        ext θ
        by_cases hθ : θ = sphereInfinity
        · subst hθ
          have hst0 : st0 (sphereInfinity (E := E)) = 0 := by simp [st0]
          simp [U, hst0]
        · have hst0 : st0 θ = stereoInv θ := by
            simp only [st0, ite_eq_right_iff]; exact fun h ↦ absurd h hθ
          simp [U, hθ, hst0]
      rw [hpre]
      refine MeasurableSet.union ?_ ((measurableSet_singleton _).inter (by split_ifs <;> simp))
      exact (continuousOn_stereoInv.isOpen_inter_preimage isOpen_compl_singleton hW).measurableSet
    exact hF_meas.comp (hst_meas.prodMk measurable_const)
  have hμ_stereo : ∀ x : E, μ (stereoToSphere x) = F (x, p₀) := fun x ↦ by
    have hne := stereoToSphere_ne_sphereInfinity x
    have hstx : st0 (stereoToSphere x) = stereoInv (stereoToSphere x) := by
      simp only [st0, ite_eq_right_iff]
      exact fun h ↦ absurd h hne
    have hinv : stereoInv (stereoToSphere x) = x := by
      apply stereoToSphere_injective
      exact stereoToSphere_stereoInv hne
    change F (st0 (stereoToSphere x), p₀) = F (x, p₀)
    rw [hstx, hinv]
  have hΦ_eq_μ : ∀ᵐ g ∂μG, Φ g = μ (g.1 • sphereZero) := by
    have hgood_xp : ∀ᵐ xp ∂((volume : Measure E).prod μP), F xp = F (xp.1, p₀) := by
      have hbad2 : MeasurableSet {xp : E × Pminus | F xp ≠ F (xp.1, p₀)} := by
        exact hdiag.preimage
          (hF_meas.prodMk (hF_meas.comp (measurable_fst.prodMk measurable_const)))
      rw [ae_iff, Measure.prod_apply hbad2,
        lintegral_eq_zero_iff (measurable_measure_prodMk_left hbad2)]
      filter_upwards [ae_iff.mpr hp₀] with x hx
      have hq0 : μP {q : Pminus | F (x, p₀ * q) ≠ F (x, p₀)} = 0 := hx
      have hmeas_q : MeasurableSet {p : Pminus | F (x, p) ≠ F (x, p₀)} :=
        hdiag.preimage ((hF_meas.comp (measurable_const.prodMk measurable_id)).prodMk
          measurable_const)
      exact (lowerParabolicRightHaar_preimage_mul_left_eq_zero_iff p₀ hmeas_q).mp hq0
    obtain ⟨c, hc0, _, hbruhat⟩ := map_bruhatHomeomorph_symm_haar (E := E) hdim
    let BadG : Set G := {g : G | Φ g ≠ μ (g.1 • sphereZero)}
    have hBadG_meas : MeasurableSet BadG :=
      hdiag.preimage (hΦ_meas.prodMk (hμ_meas.comp (continuous_smul.comp
        (continuous_subtype_val.prodMk continuous_const)).measurable))
    have hcompl0 : μG (bruhatOpenSet E)ᶜ = 0 := by
      have heq : (bruhatOpenSet E)ᶜ =
          {g : G | g.1 • sphereZero ∈ ({sphereInfinity} : Set S)} := by
        ext g
        exact not_not
      rw [heq,
        ← sphereMeasure_eq_zero_iff_haar_preimage_sphereZero hdim (measurableSet_singleton _)]
      exact sphereMeasure_singleton hdim sphereInfinity
    have hBadG_U : μG (BadG ∩ bruhatOpenSet E) = 0 := by
      have hEmb := (isOpen_bruhatOpenSet (E := E)).isOpenEmbedding_subtypeVal.measurableEmbedding
      have hsub_eq : Subtype.val '' (Subtype.val ⁻¹' BadG : Set (bruhatOpenSet E)) =
          BadG ∩ bruhatOpenSet E := by
        ext g
        exact ⟨by rintro ⟨⟨_, hg⟩, hmem, rfl⟩; exact ⟨hmem, hg⟩,
          fun ⟨hmem, hg⟩ ↦ ⟨⟨g, hg⟩, hmem, rfl⟩⟩
      rw [← hsub_eq, ← Measure.comap_apply _ Subtype.val_injective
        (fun _ hs ↦ hEmb.measurableSet_image.mpr hs) μG
        (hBadG_meas.preimage continuous_subtype_val.measurable)]
      let B_prod : Set (E × Pminus) := bruhatHomeomorph ⁻¹' (Subtype.val ⁻¹' BadG)
      have hB_prod_meas : MeasurableSet B_prod :=
        (hBadG_meas.preimage continuous_subtype_val.measurable).preimage
          bruhatHomeomorph.continuous.measurable
      have hval := congrArg (fun m : Measure (E × Pminus) ↦ m B_prod) hbruhat
      rw [Measure.map_apply bruhatHomeomorph.symm.continuous.measurable hB_prod_meas,
        smul_apply, smul_eq_mul] at hval
      have hpre_symm : bruhatHomeomorph.symm ⁻¹' B_prod = Subtype.val ⁻¹' BadG := by
        ext u; simp [B_prod]
      rw [hpre_symm] at hval
      rw [hval]
      have hB_eq : B_prod = {xp : E × Pminus | F xp ≠ F (xp.1, p₀)} := by
        ext ⟨x, p⟩
        simp only [B_prod, mem_preimage, BadG, mem_ofPred_eq, F]
        have h0 : (lorentzUpperHorocycleSO x * p.1).1 • (sphereZero (E := E)) =
            stereoToSphere x := by
          change (lorentzUpperHorocycle x * p.1.1) • (sphereZero (E := E)) = stereoToSphere x
          rw [mul_smul, p.2, lorentzUpperHorocycle_eq_similarity, ← stereoToSphere_zero,
            lorentzSimilarity_smul_stereoToSphere]; simp
        change Φ (lorentzUpperHorocycleSO x * p.1) ≠
            μ ((lorentzUpperHorocycleSO x * p.1).1 • sphereZero) ↔ _
        rw [h0, hμ_stereo x]
      rw [hB_eq, ae_iff.mp hgood_xp, mul_zero]
    rw [ae_iff]
    have hsplit := measure_inter_add_sdiff BadG (isOpen_bruhatOpenSet (E := E)).measurableSet
      (μ := μG)
    rw [hBadG_U, zero_add] at hsplit
    rw [← hsplit]
    exact measure_mono_null (fun _ hg ↦ hg.2) hcompl0
  refine ⟨μ, hμ_meas, fun γ ↦ ?_⟩
  rw [← sphereMeasure_eq_sphereProbMeasure hdim, ae_iff]
  let Eγ : Set S := {θ : S | μ (γ.1.1 • θ) ≠ (μ θ).map ((φ γ).1.1 • ·)}
  have hEγ_meas : MeasurableSet Eγ := by
    have hdiag : MeasurableSet {p : ProbabilityMeasure S × ProbabilityMeasure S | p.1 ≠ p.2} :=
      isClosed_diagonal.isOpen_compl.measurableSet
    exact hdiag.preimage ((hμ_meas.comp (continuous_const_smul γ.1.1).measurable).prodMk
      ((ProbabilityMeasure.continuous_map (continuous_const_smul (φ γ).1.1)).measurable.comp
        hμ_meas))
  rw [sphereMeasure_eq_zero_iff_haar_preimage_sphereZero hdim hEγ_meas]
  have hshift := (measurePreserving_mul_left μG γ.1).quasiMeasurePreserving.ae hΦ_eq_μ
  have hgood_g : ∀ᵐ g ∂μG, g.1 • sphereZero ∉ Eγ := by
    filter_upwards [hΦ_eq_μ, hshift] with g hg1 hg2
    simp only [Eγ, mem_ofPred_eq, not_not]
    have hmul : (γ.1 * g).1 • (sphereZero (E := E)) = γ.1.1 • (g.1 • sphereZero) := by
      simp [mul_smul]
    rw [← hmul, ← hg2, hΦ_equiv γ g, hg1]
  simpa only [Eγ, mem_ofPred_eq, not_not] using ae_iff.mp hgood_g

end FurstenbergExistence

end TauCeti
