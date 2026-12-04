/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Sublevel-Set Homothetic Inclusion and Volume Bounds in Lipschitz Optimization

For a convex feasible region `S` in a real normed space `E` of bounded diameter `≤ D` and an
`L`-Lipschitz objective `f : E → ℝ` on `S`, every sublevel set `{x ∈ S | f x ≤ f x₀ + ε}` around a
base point `x₀ ∈ S` (in particular a global minimizer) contains the homothetic contraction
`x₀ +ᵥ (θ • ((-x₀) +ᵥ S))` for `θ = ε / (L * D)` whenever `0 ≤ ε ≤ L * D`.

Under any additive Haar measure `μ` on a finite-dimensional real normed space `E`, translation
invariance and Haar volume scaling (`MeasureTheory.Measure.addHaar_smul_of_nonneg`) give the
explicit dimension-dependent sublevel volume ratio lower bound
`μ.real {x ∈ S | f x ≤ f x₀ + ε} / μ.real S ≥ (ε / (L * D)) ^ Module.finrank ℝ E`
and the linear-in-dimension logarithmic bound
`Real.log (μ.real S / μ.real {x ∈ S | f x ≤ f x₀ + ε}) ≤ dim E * Real.log (L * D / ε)`,
specializing to `EuclideanSpace ℝ (Fin d)` with `Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d`.

## Main declarations

- `PaperLib.LipschitzOpt.homotheticContract`: the homothetic contraction
  `x₀ +ᵥ ((ε / (L * D)) • ((-x₀) +ᵥ S))` centered at `x₀`.
- `PaperLib.LipschitzOpt.homotheticContract_subset_sublevel`: homothetic inclusion into
  `{x ∈ S | f x ≤ f x₀ + ε}` for convex `S` and `0 ≤ ε ≤ L * D`.
- `PaperLib.LipschitzOpt.homotheticContract_subset_sublevel_of_diam`: variant using
  `Metric.diam S ≤ D` on a bounded convex set.
- `PaperLib.LipschitzOpt.mul_pow_le_measure_sublevel`: `ENNReal` Haar measure lower bound on
  sublevel sets.
- `PaperLib.LipschitzOpt.pow_le_measureReal_sublevel_div`: real Haar volume ratio lower bound.
- `PaperLib.LipschitzOpt.log_measureReal_div_sublevel_le`: logarithmic volume-ratio bound linear in
  `Module.finrank ℝ E`.
- `PaperLib.LipschitzOpt.log_measureReal_div_sublevel_le_euclidean`: specialization to
  `EuclideanSpace ℝ (Fin d)`.
- `PaperLib.LipschitzOpt.exists_sublevel_volume_ratio_eq_euclidean`,
  `PaperLib.LipschitzOpt.exists_sublevel_volume_bound_fails_of_gt`: non-vacuity and `ε ≤ L * D`
  sharpness witnesses.
-/

public section

open Set Metric MeasureTheory
open scoped Pointwise

namespace PaperLib.LipschitzOpt

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Homothetic contraction of `S` toward `x₀` by scalar factor `θ`. -/
def homotheticContract (x₀ : E) (θ : ℝ) (S : Set E) : Set E :=
  x₀ +ᵥ (θ • ((-x₀) +ᵥ S))

/-- Definitional unfolding of `PaperLib.LipschitzOpt.homotheticContract`. -/
theorem homotheticContract_def (x₀ : E) (θ : ℝ) (S : Set E) :
    homotheticContract x₀ θ S = x₀ +ᵥ (θ • ((-x₀) +ᵥ S)) := (rfl)

/-- Image characterization of `PaperLib.LipschitzOpt.homotheticContract`. -/
@[simp, grind =]
theorem homotheticContract_eq_image (x₀ : E) (θ : ℝ) (S : Set E) :
    homotheticContract x₀ θ S = (fun x : E ↦ x₀ + θ • (x - x₀)) '' S := by
  ext y
  simp only [homotheticContract_def, mem_vadd_set, mem_smul_set, vadd_eq_add, mem_image]
  constructor
  · rintro ⟨w, ⟨z, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
    exact ⟨u, hu, by rw [neg_add_eq_sub]⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨θ • (-x₀ + u), ⟨-x₀ + u, ⟨u, hu, rfl⟩, rfl⟩, by rw [neg_add_eq_sub]⟩

/-- For a convex set `S`, base point `x₀ ∈ S` with `dist x x₀ ≤ D` on `S`, and `f : E → ℝ`
satisfying `|f y - f x₀| ≤ L * dist y x₀` on `S`, the homothetic contraction by `ε / (L * D)` lies
inside `{x ∈ S | f x ≤ f x₀ + ε}` whenever `0 < L`, `0 < D`, `0 ≤ ε`, and `ε ≤ L * D`. -/
theorem homotheticContract_subset_sublevel {S : Set E} (hS_conv : Convex ℝ S) {x₀ : E}
    (hx₀ : x₀ ∈ S) {f : E → ℝ} {L D ε : ℝ} (hL : 0 < L) (hD : 0 < D) (hε : 0 ≤ ε)
    (hεLD : ε ≤ L * D) (hbound : ∀ x ∈ S, dist x x₀ ≤ D)
    (hlip : ∀ y ∈ S, |f y - f x₀| ≤ L * dist y x₀) :
    homotheticContract x₀ (ε / (L * D)) S ⊆ {x ∈ S | f x ≤ f x₀ + ε} := by
  rw [homotheticContract_eq_image]
  rintro _ ⟨x, hx, rfl⟩
  set θ : ℝ := ε / (L * D)
  have hLD_pos : 0 < L * D := mul_pos hL hD
  have hθ_nonneg : 0 ≤ θ := div_nonneg hε hLD_pos.le
  have hθ_le_one : θ ≤ 1 := (div_le_one hLD_pos).mpr hεLD
  have hmem : x₀ + θ • (x - x₀) ∈ S := by
    have hcomb : x₀ + θ • (x - x₀) = (1 - θ) • x₀ + θ • x := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [hcomb]
    exact hS_conv hx₀ hx (sub_nonneg.mpr hθ_le_one) hθ_nonneg (sub_add_cancel 1 θ)
  refine ⟨hmem, ?_⟩
  have hdist : dist (x₀ + θ • (x - x₀)) x₀ ≤ ε / L := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ_nonneg, ← dist_eq_norm]
    calc θ * dist x x₀ ≤ (ε / (L * D)) * D := mul_le_mul_of_nonneg_left (hbound x hx) hθ_nonneg
      _ = ε / L := by field_simp [hL.ne', hD.ne']
  have hf_le : f (x₀ + θ • (x - x₀)) - f x₀ ≤ ε := by
    calc f (x₀ + θ • (x - x₀)) - f x₀ ≤ |f (x₀ + θ • (x - x₀)) - f x₀| := le_abs_self _
      _ ≤ L * dist (x₀ + θ • (x - x₀)) x₀ := hlip _ hmem
      _ ≤ L * (ε / L) := mul_le_mul_of_nonneg_left hdist hL.le
      _ = ε := mul_div_cancel₀ ε hL.ne'
  linarith

/-- Bounded-diameter variant of `PaperLib.LipschitzOpt.homotheticContract_subset_sublevel` using
`Metric.diam S ≤ D` and `L`-Lipschitz continuity on `S`. -/
theorem homotheticContract_subset_sublevel_of_diam {S : Set E} (hS_conv : Convex ℝ S)
    (hS_bdd : Bornology.IsBounded S) {x₀ : E} (hx₀ : x₀ ∈ S) {f : E → ℝ} {L D ε : ℝ}
    (hL : 0 < L) (hD : 0 < D) (hε : 0 ≤ ε) (hεLD : ε ≤ L * D) (hdiam : Metric.diam S ≤ D)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ L * dist x y) :
    homotheticContract x₀ (ε / (L * D)) S ⊆ {x ∈ S | f x ≤ f x₀ + ε} :=
  homotheticContract_subset_sublevel hS_conv hx₀ hL hD hε hεLD
    (fun _ hx ↦ (Metric.dist_le_diam_of_mem hS_bdd hx hx₀).trans hdiam)
    (fun y hy ↦ hlip y hy x₀ hx₀)

end NormedSpace

section HaarVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `ENNReal` additive Haar measure lower bound on Lipschitz sublevel sets of convex domains. -/
theorem mul_pow_le_measure_sublevel (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set E}
    (hS_conv : Convex ℝ S) (hS_bdd : Bornology.IsBounded S) {x₀ : E} (hx₀ : x₀ ∈ S) {f : E → ℝ}
    {L D ε : ℝ} (hL : 0 < L) (hD : 0 < D) (hε : 0 ≤ ε) (hεLD : ε ≤ L * D)
    (hdiam : Metric.diam S ≤ D) (hlip : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ L * dist x y) :
    ENNReal.ofReal ((ε / (L * D)) ^ Module.finrank ℝ E) * μ S ≤
      μ {x ∈ S | f x ≤ f x₀ + ε} := by
  have hsub :=
    homotheticContract_subset_sublevel_of_diam hS_conv hS_bdd hx₀ hL hD hε hεLD hdiam hlip
  have hθ_nonneg : 0 ≤ ε / (L * D) := div_nonneg hε (mul_pos hL hD).le
  have hvol : μ (homotheticContract x₀ (ε / (L * D)) S) =
      ENNReal.ofReal ((ε / (L * D)) ^ Module.finrank ℝ E) * μ S := by
    rw [homotheticContract_def, measure_vadd, μ.addHaar_smul_of_nonneg hθ_nonneg,
      measure_vadd]
  exact hvol ▸ measure_mono hsub

/-- Real additive Haar volume ratio lower bound:
`μ.real {x ∈ S | f x ≤ f x₀ + ε} / μ.real S ≥ (ε / (L * D)) ^ finrank ℝ E`. -/
theorem pow_le_measureReal_sublevel_div (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set E}
    (hS_conv : Convex ℝ S) (hS_bdd : Bornology.IsBounded S) (hS_pos : 0 < μ.real S) {x₀ : E}
    (hx₀ : x₀ ∈ S) {f : E → ℝ} {L D ε : ℝ} (hL : 0 < L) (hD : 0 < D) (hε : 0 ≤ ε)
    (hεLD : ε ≤ L * D) (hdiam : Metric.diam S ≤ D)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ L * dist x y) :
    (ε / (L * D)) ^ Module.finrank ℝ E ≤ μ.real {x ∈ S | f x ≤ f x₀ + ε} / μ.real S := by
  have hsub_ne_top : μ {x ∈ S | f x ≤ f x₀ + ε} ≠ ⊤ :=
    (measure_mono (fun x (hx : x ∈ {y ∈ S | f y ≤ f x₀ + ε}) ↦ hx.1)).trans_lt
      hS_bdd.measure_lt_top |>.ne
  have hmul := mul_pow_le_measure_sublevel μ hS_conv hS_bdd hx₀ hL hD hε hεLD hdiam hlip
  have hreal : (ε / (L * D)) ^ Module.finrank ℝ E * μ.real S ≤
      μ.real {x ∈ S | f x ≤ f x₀ + ε} := by
    have hθ_nonneg : 0 ≤ (ε / (L * D)) ^ Module.finrank ℝ E :=
      pow_nonneg (div_nonneg hε (mul_pos hL hD).le) _
    have hto := ENNReal.toReal_mono hsub_ne_top hmul
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ_nonneg] at hto
    exact hto
  exact (le_div_iff₀ hS_pos).mpr hreal

/-- Logarithmic sublevel volume ratio bound, linear in `Module.finrank ℝ E`:
`Real.log (μ.real S / μ.real {x ∈ S | f x ≤ f x₀ + ε}) ≤ finrank ℝ E * Real.log (L * D / ε)`. -/
theorem log_measureReal_div_sublevel_le (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set E}
    (hS_conv : Convex ℝ S) (hS_bdd : Bornology.IsBounded S) (hS_pos : 0 < μ.real S) {x₀ : E}
    (hx₀ : x₀ ∈ S) {f : E → ℝ} {L D ε : ℝ} (hL : 0 < L) (hD : 0 < D) (hε : 0 < ε)
    (hεLD : ε ≤ L * D) (hdiam : Metric.diam S ≤ D)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ L * dist x y) :
    Real.log (μ.real S / μ.real {x ∈ S | f x ≤ f x₀ + ε}) ≤
      (Module.finrank ℝ E : ℝ) * Real.log (L * D / ε) := by
  have hpow := pow_le_measureReal_sublevel_div μ hS_conv hS_bdd hS_pos hx₀ hL hD hε.le hεLD hdiam
    hlip
  have hLD_pos : 0 < L * D := mul_pos hL hD
  have hθ_pos : 0 < ε / (L * D) := div_pos hε hLD_pos
  have hpow_pos : 0 < (ε / (L * D)) ^ Module.finrank ℝ E := pow_pos hθ_pos _
  have hratio_pos : 0 < μ.real {x ∈ S | f x ≤ f x₀ + ε} / μ.real S := lt_of_lt_of_le hpow_pos hpow
  have hsub_pos : 0 < μ.real {x ∈ S | f x ≤ f x₀ + ε} :=
    (div_pos_iff_of_pos_right hS_pos).mp hratio_pos
  have hinv_le : μ.real S / μ.real {x ∈ S | f x ≤ f x₀ + ε} ≤ (L * D / ε) ^ Module.finrank ℝ E := by
    have hinv := inv_anti₀ hpow_pos hpow
    rwa [inv_div, ← inv_pow, inv_div] at hinv
  have hlog : Real.log (μ.real S / μ.real {x ∈ S | f x ≤ f x₀ + ε}) ≤
      Real.log ((L * D / ε) ^ Module.finrank ℝ E) :=
    Real.log_le_log (div_pos hS_pos hsub_pos) hinv_le
  rwa [Real.log_pow] at hlog

/-- Specialization of `PaperLib.LipschitzOpt.log_measureReal_div_sublevel_le` to
`EuclideanSpace ℝ (Fin d)` under Lebesgue measure `volume`. -/
theorem log_measureReal_div_sublevel_le_euclidean {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_conv : Convex ℝ S) (hS_bdd : Bornology.IsBounded S) (hS_pos : 0 < volume.real S)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ S) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L D ε : ℝ} (hL : 0 < L) (hD : 0 < D) (hε : 0 < ε) (hεLD : ε ≤ L * D)
    (hdiam : Metric.diam S ≤ D) (hlip : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ L * dist x y) :
    Real.log (volume.real S / volume.real {x ∈ S | f x ≤ f x₀ + ε}) ≤
      (d : ℝ) * Real.log (L * D / ε) := by
  have h := log_measureReal_div_sublevel_le (volume : Measure (EuclideanSpace ℝ (Fin d)))
    hS_conv hS_bdd hS_pos hx₀ hL hD hε hεLD hdiam hlip
  rwa [finrank_euclideanSpace_fin] at h

end HaarVolume

section Witnesses

/-- Non-vacuity and tightness witness on `EuclideanSpace ℝ (Fin 1)`: on `S = [0, 1]` (`D = 1`)
with linear objective `f(x) = x 0` (`L = 1`), `x₀ = 0`, and `ε = 1/2`, the sublevel volume ratio
equals `(ε / (L * D)) ^ 1 = 1/2` and the logarithmic bound holds with equality `log 2 = log 2`. -/
theorem exists_sublevel_volume_ratio_eq_euclidean :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 1))) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 1)),
      Convex ℝ S ∧ Bornology.IsBounded S ∧ 0 < volume.real S ∧ x₀ ∈ S ∧
      Metric.diam S ≤ 1 ∧ (∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ 1 * dist x y) ∧
      volume.real {x ∈ S | f x ≤ f x₀ + 1 / 2} / volume.real S = 1 / 2 ∧
      Real.log (volume.real S / volume.real {x ∈ S | f x ≤ f x₀ + 1 / 2}) =
        (1 : ℝ) * Real.log (1 * 1 / (1 / 2)) := by
  let e : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toLinearMap :=
        { toFun := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
          map_add' := fun t₁ t₂ ↦ by ext i; rfl
          map_smul' := fun c t ↦ by ext i; rfl }
      norm_map' := fun t ↦ by
        rw [EuclideanSpace.norm_eq]
        simp [Finset.univ_unique, Real.sqrt_sq_eq_abs] }
  let S : Set (EuclideanSpace ℝ (Fin 1)) := e '' Icc (0 : ℝ) 1
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  have he_iso : Isometry e := e.isometry
  have hS_conv : Convex ℝ S := (convex_Icc (0 : ℝ) 1).linear_image e.toLinearMap
  have hS_bdd : Bornology.IsBounded S :=
    he_iso.lipschitzWith.isBounded_image (Metric.isBounded_Icc (0 : ℝ) 1)
  have hvol_img : ∀ a b : ℝ, a ≤ b →
      volume.real (e '' Icc a b) = b - a := fun a b hab ↦ by
    let φ : (Fin 1 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
    have hφ_mp : MeasurePreserving φ volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm
    let ψ : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
    have hψ_mp : MeasurePreserving ψ volume volume :=
      (volume_preserving_funUnique (Fin 1) ℝ).symm
    have he_eq : (e : ℝ → EuclideanSpace ℝ (Fin 1)) = φ ∘ ψ := funext fun t ↦ rfl
    have h1 : volume (φ '' (ψ '' Icc a b)) = volume (Icc a b) := by
      have hm1 : MeasurableSet (ψ '' Icc a b) :=
        ψ.measurableEmbedding.measurableSet_image.mpr measurableSet_Icc
      have hm2 : MeasurableSet (φ '' (ψ '' Icc a b)) :=
        φ.measurableEmbedding.measurableSet_image.mpr hm1
      calc volume (φ '' (ψ '' Icc a b))
          = (Measure.map φ volume) (φ '' (ψ '' Icc a b)) := by rw [hφ_mp.map_eq]
        _ = volume (ψ '' Icc a b) := by
          rw [Measure.map_apply φ.measurable hm2, φ.injective.preimage_image]
        _ = (Measure.map ψ volume) (ψ '' Icc a b) := by rw [hψ_mp.map_eq]
        _ = volume (Icc a b) := by
          rw [Measure.map_apply ψ.measurable hm1, ψ.injective.preimage_image]
    rw [he_eq, Set.image_comp, measureReal_def, h1, ← measureReal_def, Real.volume_real_Icc]
    simp [hab]
  have hS_vol : volume.real S = 1 := by
    simpa [S] using hvol_img 0 1 zero_le_one
  have hx₀ : x₀ ∈ S := ⟨0, ⟨le_rfl, zero_le_one⟩, by ext i; rfl⟩
  have hdiam : Metric.diam S ≤ 1 := by
    rw [show S = e '' Icc (0 : ℝ) 1 from rfl, he_iso.diam_image]
    simp [Real.diam_Icc zero_le_one]
  have hlip : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ 1 * dist x y := fun x _ y _ ↦ by
    simpa [f, one_mul, Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (x - y) 0
  have hsub_eq : {x ∈ S | f x ≤ f x₀ + 1 / 2} = e '' Icc (0 : ℝ) (1 / 2) := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_image, mem_Icc, S, f, x₀, PiLp.zero_apply, zero_add]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hle⟩
      exact ⟨t, ⟨ht.1, hle⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ⟨ht.1, ht.2.trans (by norm_num)⟩, rfl⟩, ht.2⟩
  have hsub_vol : volume.real {x ∈ S | f x ≤ f x₀ + 1 / 2} = 1 / 2 := by
    rw [hsub_eq, hvol_img 0 (1 / 2) (by norm_num)]
    norm_num
  refine ⟨S, f, x₀, hS_conv, hS_bdd, by linarith, hx₀, hdiam, hlip, ?_, ?_⟩
  · rw [hsub_vol, hS_vol, div_one]
  · rw [hsub_vol, hS_vol]
    norm_num

/-- Sharpness witness for the regime bound `ε ≤ L * D`: on `S = [0, 1] ⊆ ℝ` (`D = 1`), `f = id`
(`L = 1`), `x₀ = 0`, and `ε = 2 > L * D`, the homothetic expansion `homotheticContract 0 2 [0, 1]`
equals `[0, 2] ⊈ [0, 1]` and the logarithmic volume bound fails (`log 1 = 0 > -log 2`). -/
theorem exists_sublevel_volume_bound_fails_of_gt :
    ∃ (S : Set ℝ) (f : ℝ → ℝ) (x₀ L D ε : ℝ),
      Convex ℝ S ∧ Bornology.IsBounded S ∧ 0 < volume.real S ∧ x₀ ∈ S ∧
      0 < L ∧ 0 < D ∧ L * D < ε ∧ Metric.diam S ≤ D ∧
      (∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ L * dist x y) ∧
      ¬ homotheticContract x₀ (ε / (L * D)) S ⊆ {x ∈ S | f x ≤ f x₀ + ε} ∧
      (Module.finrank ℝ ℝ : ℝ) * Real.log (L * D / ε) <
        Real.log (volume.real S / volume.real {x ∈ S | f x ≤ f x₀ + ε}) := by
  refine ⟨Icc (0 : ℝ) 1, id, 0, 1, 1, 2, convex_Icc 0 1, Metric.isBounded_Icc 0 1,
    by simp [Real.volume_real_Icc], ⟨le_rfl, zero_le_one⟩, one_pos, one_pos, by norm_num,
    by simp [Real.diam_Icc zero_le_one], fun x _ y _ ↦ by simp [Real.dist_eq], ?_, ?_⟩
  · intro hsub
    have h2 : (2 : ℝ) ∈ homotheticContract (0 : ℝ) (2 / (1 * 1)) (Icc 0 1) := by
      rw [homotheticContract_eq_image]
      refine ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num⟩
    have hmem := (hsub h2).1
    norm_num at hmem
  · have hsub_eq : {x ∈ Icc (0 : ℝ) 1 | id x ≤ id 0 + 2} = Icc (0 : ℝ) 1 := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_Icc, id_eq, zero_add, and_iff_left_iff_imp]
      intro hx
      linarith [hx.2]
    rw [hsub_eq, div_self (by norm_num [Real.volume_real_Icc]), Real.log_one, Module.finrank_self,
      Nat.cast_one, one_mul, show (1 * 1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
    exact neg_lt_zero.mpr (Real.log_pos (by norm_num))

end Witnesses

end PaperLib.LipschitzOpt
