/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SobolevSymmetrization.QuantitativePolyaSzego

import PaperLib.Analysis.Sobolev.Symmetrization.CenterCurveRigidity
import PaperLib.Analysis.Sobolev.Symmetrization.SphericalSuperlevel
import PaperLib.Analysis.SobolevSymmetrization.RadialPLaplacian
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Sobolev.W1p.Extension

/-!
# Brothers–Ziemer Equality Theorem and Domain-Symmetry Sharpness

This module proves the Pólya–Szegő equality characterization of J. E. Brothers and W. P. Ziemer,
*Minimal rearrangements of Sobolev functions*, J. Reine Angew. Math. **384** (1988), 153–179,
Theorem 1.1, completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Brothers–Ziemer equality theorem (`SobolevSymmetrization.brothers_ziemer_eq`)**: for `n ≥ 2`,
   `1 < p < ∞`, any bounded open set `Ω ⊆ ℝⁿ`, and any almost-everywhere nonnegative
   `u ∈ W^{1,p}_0(Ω)` attaining equality in the Pólya–Szegő inequality whose Schwarz symmetrization
   `u*` has measure-zero flat-gradient set inside `{0 < u* < essSup_Ω u}` (compared in `ℝ≥0∞` so
   unbounded `u` when `1 < p ≤ n` are handled soundly), there exists `x₀ ∈ ℝⁿ` such that the
   zero-extensions of `u` and `u*(· + x₀)` agree almost everywhere on `ℝⁿ`.
2. **Domain-rigidity and specialization corollaries**:
   * `SobolevSymmetrization.exists_translate_ae_eq_of_polyaSzego_eq_of_pos_ae`: when `0 < u` almost
     everywhere on `Ω`, domain translation equality `volume (symmDiff Ω ((-x₀) +ᵥ Ω*)) = 0`
     (equivalently `Ω =ᵐ[volume] (-x₀) +ᵥ Ω*`) holds in addition to function translation equality.
   * `SobolevSymmetrization.exists_translate_ae_eq_of_polyaSzego_eq_of_essSup_ne_top` and
     `SobolevSymmetrization.exists_translate_ae_eq_of_polyaSzego_eq_two`: ergonomic interfaces when
     `essSup_Ω u` is finite and for `p = 2`.
3. **Base-case and hypothesis-sharpness theorems**:
   * `SobolevSymmetrization.polyaSzego_and_translate_eq_of_radial_antitone`: unconditional radial
     equality base case on `B(0, R)` for all `n ≥ 1` and `1 < p < ∞`.
   * `SobolevSymmetrization.exists_domain_asymmetry_polyaSzego_eq_witness` and
     `SobolevSymmetrization.not_brothersZiemerStatement_two`: on the connected planar open set
     `Ω = B(0, 2) ∪ B((2, 0), 1) ⊆ ℝ²`, the zero-extension of the radial unit cone on `B(0, 1)`
     satisfies Pólya–Szegő equality, `0 < volume {u > 0}`, and measure-zero flat-gradient set on
     `{0 < u*}` (hence inside `{0 < u* < essSup u}`), yet
     `0 < volume (symmDiff Ω ((-x₀) +ᵥ Ω*))` for every `x₀ ∈ ℝ²`, refuting
     `BrothersZiemerStatement 2 p hp1 hp_top` for all `1 < p < ∞` when almost-everywhere positivity
     on `Ω` is omitted.

## Main results

* `SobolevSymmetrization.brothers_ziemer_eq`,
  `SobolevSymmetrization.exists_translate_ae_eq_of_polyaSzego_eq_of_pos_ae`,
  `SobolevSymmetrization.exists_translate_ae_eq_of_polyaSzego_eq_of_essSup_ne_top`,
  `SobolevSymmetrization.exists_translate_ae_eq_of_polyaSzego_eq_two`.
* `SobolevSymmetrization.polyaSzego_and_translate_eq_of_radial_antitone`,
  `SobolevSymmetrization.exists_domain_asymmetry_polyaSzego_eq_witness`,
  `SobolevSymmetrization.not_brothersZiemerStatement_two`.

## References

* J. E. Brothers and W. P. Ziemer, *Minimal rearrangements of Sobolev functions*,
  J. Reine Angew. Math. **384** (1988), 153–179, Theorem 1.1.
-/

public section

noncomputable section

namespace SobolevSymmetrization

open Bornology Filter _root_.MeasureTheory Metric Module PaperLib.Analysis.SobolevSymmetrization
  PaperLib.SobolevSymmetrization Set TauCeti TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise

/-! ### 1. Brothers–Ziemer Equality Theorem and Corollaries -/

section BrothersZiemerTheorem

/-- **Brothers–Ziemer Equality Theorem** (J. E. Brothers and W. P. Ziemer, *Minimal rearrangements
of Sobolev functions*, J. Reine Angew. Math. **384** (1988), 153–179): for `n ≥ 2` and `1 < p < ∞`,
if `Ω ⊆ ℝⁿ` is a bounded open set and `u ∈ W^{1,p}_0(Ω)` is almost everywhere nonnegative on `Ω`,
has measure-zero flat-gradient set `{∇u* = 0}` inside `{0 < u* < essSup_Ω u}`, and attains equality
`∫_Ω ‖∇u‖^p = ∫_{Ω*} ‖∇u*‖^p` in the Pólya–Szegő inequality, then there exists `x₀ ∈ ℝⁿ` such that
the zero-extensions of `u` and `u*(· + x₀)` agree almost everywhere on `ℝⁿ`. -/
theorem brothers_ziemer_eq (n : ℕ) (hn : 2 ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω p)
    (hu_nn : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (u : W1p volume Ω p))
    (hflat : volume {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x = 0 ∧
      0 < W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x ∧
      ENNReal.ofReal (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x) <
        essSup (fun y ↦ ENNReal.ofReal (W1p.value (u : W1p volume Ω p) y))
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} = 0)
    (heq : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal) =
      ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal) :
    ∃ x₀ : EuclideanSpace ℝ (Fin n),
      ∀ᵐ x ∂volume,
        (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (W1p.value (u : W1p volume Ω p)) x =
        (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
          (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
            W1p volume (symmetrizedBallOpens volume Ω) p)) (x + x₀) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ωs := symmetrizedBallOpens volume Ω
  by_cases hvol0 : volume (Ω : Set E) = 0
  · refine ⟨0, ?_⟩
    have hΩ_ae : ∀ᵐ x : E ∂volume, x ∉ (Ω : Set E) := measure_eq_zero_iff_ae_notMem.mp hvol0
    have hΩs0 : volume (Ωs : Set E) = 0 := by rw [measure_symmetrizedBallOpens, hvol0]
    have hΩs_ae : ∀ᵐ x : E ∂volume, x ∉ (Ωs : Set E) := measure_eq_zero_iff_ae_notMem.mp hΩs0
    filter_upwards [hΩ_ae, hΩs_ae] with x hx hx'
    rw [add_zero, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  have hpos_vol : 0 < volume (Ω : Set E) := pos_iff_ne_zero.mpr hvol0
  by_cases hM0 : essSup (fun y ↦ ENNReal.ofReal (W1p.value (u : W1p volume Ω p) y))
      (volume.restrict (Ω : Set E)) = 0
  · refine ⟨-(0 : E), indicator_ae_eq_schwarzSymmetrization_of_const_center
      hp1 hp_top hΩ u hu_nn (rM := 0) (Rpos := 0) (v := fun _ ↦ 0) (c₀ := 0) ?_ ?_ ?_⟩
    · intro t _ hlt
      rw [hM0] at hlt
      exact (not_lt_of_ge zero_le hlt).elim
    · intro r hr
      exact (hr.1.not_ge hr.2.le).elim
    · intro r hr
      exact (hr.1.not_ge hr.2.le).elim
  have hM_pos : 0 < essSup (fun y ↦ ENNReal.ofReal (W1p.value (u : W1p volume Ω p) y))
      (volume.restrict (Ω : Set E)) := pos_iff_ne_zero.mpr hM0
  obtain ⟨rM, Rpos, v, g', c, hrM_nn, hrM_lt, _, _, hv_anti, _, hv_surj, hderiv_neg,
      hpow_int, hc_lip, hu_ball, huStar_ball, henergy⟩ :=
    exists_spherical_superlevel_family_of_polyaSzego_eq hn hp1 hp_top hΩ u hu_nn
      hpos_vol hM_pos hflat heq
  obtain ⟨c₀, hc₀⟩ :=
    centerCurve_const_of_eccentric_energy_le hn hp1 hp_top u hrM_nn hrM_lt
      hv_anti hderiv_neg hpow_int hc_lip hu_ball henergy
  have hu_ball_const : ∀ r ∈ Ioo rM Rpos,
      {x : E | v r < (Ω : Set E).indicator (W1p.value (u : W1p volume Ω p)) x} =ᵐ[volume]
        Metric.ball c₀ r := fun r hr ↦ by
    simpa [hc₀ r hr] using hu_ball r hr
  exact ⟨-c₀, indicator_ae_eq_schwarzSymmetrization_of_const_center
    hp1 hp_top hΩ u hu_nn hv_surj hu_ball_const huStar_ball⟩

/-- **Brothers–Ziemer domain and function rigidity under almost-everywhere positivity**: if in
addition `0 < u` almost everywhere on `Ω`, then `Ω` agrees up to a Lebesgue-null set with the
translate `(-x₀) +ᵥ Ω*` of its symmetrized ball (`volume (symmDiff Ω ((-x₀) +ᵥ Ω*)) = 0`). -/
theorem exists_translate_ae_eq_of_polyaSzego_eq_of_pos_ae (n : ℕ) (hn : 2 ≤ n) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω p)
    (hu_pos : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      0 < W1p.value (u : W1p volume Ω p) x)
    (hflat : volume {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x = 0 ∧
      0 < W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x ∧
      ENNReal.ofReal (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x) <
        essSup (fun y ↦ ENNReal.ofReal (W1p.value (u : W1p volume Ω p) y))
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} = 0)
    (heq : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal) =
      ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal) :
    ∃ x₀ : EuclideanSpace ℝ (Fin n),
      volume (symmDiff (Ω : Set (EuclideanSpace ℝ (Fin n)))
        ((-x₀) +ᵥ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))))) = 0 ∧
      (Ω : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume]
        (-x₀) +ᵥ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∀ᵐ x ∂volume,
        (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (W1p.value (u : W1p volume Ω p)) x =
        (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
          (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
            W1p volume (symmetrizedBallOpens volume Ω) p)) (x + x₀) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨x₀, hind⟩ := brothers_ziemer_eq n hn p hp1 hp_top Ω hΩ u (hu_pos.mono fun _ h ↦ h.le)
    hflat heq
  let A : Set E := (Ω : Set E)
  let B : Set E := (-x₀) +ᵥ (symmetrizedBallOpens volume Ω : Set E)
  have hA_meas : MeasurableSet A := Ω.isOpen.measurableSet
  have hB_meas : MeasurableSet B :=
    (symmetrizedBallOpens volume Ω).isOpen.measurableSet.const_vadd _
  have hAB_null : volume (A \ B) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hind, (ae_restrict_iff' hA_meas).1 hu_pos] with x hval hpos ⟨hxA, hxB⟩
    have hx_not : x + x₀ ∉ (symmetrizedBallOpens volume Ω : Set E) := fun hmem ↦
      hxB (by simpa [B, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm] using hmem)
    have hval' : A.indicator (W1p.value (u : W1p volume Ω p)) x =
        (symmetrizedBallOpens volume Ω : Set E).indicator
          (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
            W1p volume (symmetrizedBallOpens volume Ω) p)) (x + x₀) := hval
    rw [indicator_of_mem hxA, indicator_of_notMem hx_not] at hval'
    exact (hpos hxA).ne' hval'
  have hvol_eq : volume B = volume A := by
    rw [measure_vadd, measure_symmetrizedBallOpens]
  have hA_fin : volume A ≠ ∞ := hΩ.measure_lt_top.ne
  have hBA_null : volume (B \ A) = 0 := by
    have h1 := measure_inter_add_sdiff A hB_meas (μ := volume)
    have h2 := measure_inter_add_sdiff B hA_meas (μ := volume)
    rw [hAB_null, add_zero] at h1
    rw [inter_comm, h1, hvol_eq] at h2
    have hsub := congrArg (· - volume A) h2
    rwa [ENNReal.add_sub_cancel_left hA_fin, tsub_self] at hsub
  have hsymm : volume (symmDiff A B) = 0 := by
    rw [symmDiff_def]
    exact le_antisymm
      ((measure_union_le _ _).trans (by rw [hAB_null, hBA_null, add_zero])) zero_le
  exact ⟨x₀, hsymm, measure_symmDiff_eq_zero_iff.1 hsymm, hind⟩

private lemma measure_sep_mono_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {P Q : α → Prop} (hPQ : ∀ x ∈ S, P x → Q x)
    (hQ : μ {x ∈ S | Q x} = 0) : μ {x ∈ S | P x} = 0 :=
  measure_mono_null (fun x hx ↦ by
    rw [mem_sep_iff] at hx ⊢
    exact ⟨hx.1, hPQ x hx.1 hx.2⟩) hQ

/-- Finite-`essSup` interface for `exists_translate_ae_eq_of_polyaSzego_eq_of_pos_ae`, writing the
strict upper level bound via `(essSup ...).toReal` when `essSup_Ω u ≠ ∞`. -/
theorem exists_translate_ae_eq_of_polyaSzego_eq_of_essSup_ne_top (n : ℕ) (hn : 2 ≤ n) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω p)
    (hu_pos : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      0 < W1p.value (u : W1p volume Ω p) x)
    (hess : essSup (fun y ↦ ENNReal.ofReal (W1p.value (u : W1p volume Ω p) y))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≠ ∞)
    (hflat : volume {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x = 0 ∧
      0 < W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x ∧
      W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x <
        (essSup (fun y ↦ ENNReal.ofReal (W1p.value (u : W1p volume Ω p) y))
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal} = 0)
    (heq : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal) =
      ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal) :
    ∃ x₀ : EuclideanSpace ℝ (Fin n),
      volume (symmDiff (Ω : Set (EuclideanSpace ℝ (Fin n)))
        ((-x₀) +ᵥ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))))) = 0 ∧
      (Ω : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume]
        (-x₀) +ᵥ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∀ᵐ x ∂volume,
        (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (W1p.value (u : W1p volume Ω p)) x =
        (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
          (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
            W1p volume (symmetrizedBallOpens volume Ω) p)) (x + x₀) := by
  refine exists_translate_ae_eq_of_polyaSzego_eq_of_pos_ae n hn p hp1 hp_top Ω hΩ u hu_pos ?_ heq
  refine measure_sep_mono_null (fun x _ hx ↦ ⟨hx.1, hx.2.1, ?_⟩) hflat
  have hlt := hx.2.2
  rw [← ENNReal.ofReal_toReal hess] at hlt
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.2.1.le).1 hlt

/-- Quadratic (`p = 2`) specialization of `exists_translate_ae_eq_of_polyaSzego_eq_of_essSup_ne_top`
for bounded `W^{1,2}_0(Ω)` torsion and eigenfunction applications. -/
theorem exists_translate_ae_eq_of_polyaSzego_eq_two (n : ℕ) (hn : 2 ≤ n)
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2)
    (hu_pos : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      0 < W1p.value (u : W1p volume Ω 2) x)
    (hess : essSup (fun y ↦ ENNReal.ofReal (W1p.value (u : W1p volume Ω 2) y))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≠ ∞)
    (hflat : volume {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.gradient (W1p0.schwarzSymmetrization hΩ (by norm_num) ENNReal.ofNat_ne_top u :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x = 0 ∧
      0 < W1p.value (W1p0.schwarzSymmetrization hΩ (by norm_num) ENNReal.ofNat_ne_top u :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x ∧
      W1p.value (W1p0.schwarzSymmetrization hΩ (by norm_num) ENNReal.ofNat_ne_top u :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x <
        (essSup (fun y ↦ ENNReal.ofReal (W1p.value (u : W1p volume Ω 2) y))
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal} = 0)
    (heq : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2) =
      ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ (by norm_num) ENNReal.ofNat_ne_top u :
          W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2) :
    ∃ x₀ : EuclideanSpace ℝ (Fin n),
      volume (symmDiff (Ω : Set (EuclideanSpace ℝ (Fin n)))
        ((-x₀) +ᵥ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))))) = 0 ∧
      (Ω : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume]
        (-x₀) +ᵥ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∀ᵐ x ∂volume,
        (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (W1p.value (u : W1p volume Ω 2)) x =
        (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
          (W1p.value (W1p0.schwarzSymmetrization hΩ (by norm_num) ENNReal.ofNat_ne_top u :
            W1p volume (symmetrizedBallOpens volume Ω) 2)) (x + x₀) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  refine exists_translate_ae_eq_of_polyaSzego_eq_of_essSup_ne_top n hn 2 (by norm_num)
    ENNReal.ofNat_ne_top Ω hΩ u hu_pos hess hflat ?_
  simpa only [h2, Real.rpow_two] using heq

end BrothersZiemerTheorem

/-! ### 2. Radial Equality Base Case (`1 < p < ∞`) -/

section RadialBaseCase

/-- **Radial equality base case**: for `n ≥ 1`, `1 < p < ∞`, and any radial continuous nonnegative
nonincreasing function `u ∈ W^{1,p}_0(B(0, R))`, Pólya–Szegő equality holds under standard Lean
axioms and both domain and function coincide with their symmetrizations at `x₀ = 0`. -/
theorem polyaSzego_and_translate_eq_of_radial_antitone {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 volume (PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R) p)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 R)) (hf_nn : ∀ r ∈ Icc 0 R, 0 ≤ f r)
    (hf_anti : AntitoneOn f (Icc 0 R))
    (hu : W1p.value (u : W1p volume (PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R) p)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)] fun x ↦ f ‖x‖) :
    let B := PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R
    let hB := PDE.isBounded_ballOpen (0 : EuclideanSpace ℝ (Fin n)) R
    ((∫ x in (B : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (u : W1p volume B p) x‖ ^ p.toReal) =
      ∫ x in (symmetrizedBallOpens volume B : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (W1p0.schwarzSymmetrization hB hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume B) p) x‖ ^ p.toReal) ∧
    volume (symmDiff (B : Set (EuclideanSpace ℝ (Fin n)))
      ((-(0 : EuclideanSpace ℝ (Fin n))) +ᵥ
        (symmetrizedBallOpens volume B : Set (EuclideanSpace ℝ (Fin n))))) = 0 ∧
    (∀ᵐ x ∂volume,
      (B : Set (EuclideanSpace ℝ (Fin n))).indicator (W1p.value (u : W1p volume B p)) x =
      (symmetrizedBallOpens volume B : Set (EuclideanSpace ℝ (Fin n))).indicator
        (W1p.value (W1p0.schwarzSymmetrization hB hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume B) p)) (x + 0)) := by
  intro B hB
  have hB_set : (B : Set (EuclideanSpace ℝ (Fin n))) = ball 0 R := PDE.coe_ballOpen 0 R
  have hS_set : (symmetrizedBallOpens volume B : Set (EuclideanSpace ℝ (Fin n))) = ball 0 R := by
    rw [symmetrizedBallOpens_ballOpen_zero R, hB_set]
  obtain ⟨hval_eq, hgrad_eq⟩ := schwarzSymmetrization_ballOpen_of_radial_antitone
    (Nat.pos_of_ne_zero (by omega)) hp1 hp_top u hf_cont hf_nn hf_anti hu
  refine ⟨?_, ?_, ?_⟩
  · rw [setIntegral_congr_set
        (Eventually.of_forall fun x ↦ iff_of_eq (congrArg (x ∈ ·) hB_set)),
      setIntegral_congr_set
        (Eventually.of_forall fun x ↦ iff_of_eq (congrArg (x ∈ ·) hS_set))]
    exact integral_congr_ae (hgrad_eq.symm.mono fun _ hx ↦ congrArg (‖·‖ ^ p.toReal) hx)
  · rw [neg_zero, zero_vadd, hB_set, hS_set, symmDiff_self]; exact measure_empty
  · filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hval_eq.symm] with x hx
    rw [add_zero]
    by_cases hxb : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
    · rw [indicator_of_mem (hB_set.symm ▸ hxb), indicator_of_mem (hS_set.symm ▸ hxb), hx hxb]
    · rw [indicator_of_notMem (fun h ↦ hxb (hB_set ▸ h)),
        indicator_of_notMem (fun h ↦ hxb (hS_set ▸ h))]

end RadialBaseCase

/-! ### 3. Domain-Symmetry Sharpness Counterexample (`1 < p < ∞`) -/

section DomainCounterexample

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma ae_eq_of_measure_eq' {α β : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} (hμ : μ₁ = μ₂) {f g : α → β} (h : f =ᵐ[μ₂] g) : f =ᵐ[μ₁] g := hμ ▸ h

private abbrev shiftCenter : E2 := !₂[(2 : ℝ), 0]

private lemma volume_real_ball_e2 (c : E2) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball c r) = r ^ 2 * Real.pi := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_nonneg]

private def coneProf (r : ℝ) : ℝ := max (1 - r) 0

private lemma coneProf_nonneg (r : ℝ) : 0 ≤ coneProf r := le_max_right _ _

private lemma coneProf_lipschitz : LipschitzOnWith 1 coneProf (Icc 0 1) := by
  refine (LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ ?_).lipschitzOnWith
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  exact (abs_max_sub_max_le_abs _ _ 0).trans (by rw [abs_sub_comm]; ring_nf; rfl)

private lemma coneProf_deriv_ae :
    ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1), HasDerivAt coneProf (-1) r := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hrIoo
  refine (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).congr_deriv
    (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hrIoo.1 hrIoo.2] with s ⟨_, hs2⟩
  dsimp [coneProf]; exact max_eq_left (by linarith)

private def asymmDomain : Opens E2 :=
  PDE.ballOpen (0 : E2) 2 ⊔ PDE.ballOpen shiftCenter 1

private lemma coe_asymmDomain : (asymmDomain : Set E2) = ball (0 : E2) 2 ∪ ball shiftCenter 1 := by
  change ((PDE.ballOpen (0 : E2) 2 : Set E2) ∪ (PDE.ballOpen shiftCenter 1 : Set E2)) = _
  rw [PDE.coe_ballOpen, PDE.coe_ballOpen]

private lemma isBounded_asymmDomain : IsBounded (asymmDomain : Set E2) := by
  rw [coe_asymmDomain]; exact isBounded_ball.union isBounded_ball

private lemma isConnected_asymmDomain : IsConnected (asymmDomain : Set E2) := by
  rw [coe_asymmDomain]
  have hp : (!₂[(3 / 2 : ℝ), 0] : E2) ∈ ball (0 : E2) 2 ∩ ball shiftCenter 1 := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have hsq : ‖(!₂[(3 / 2 : ℝ), 0] : E2)‖ ^ 2 = (3 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg (!₂[(3 / 2 : ℝ), 0] : E2)]
    · rw [mem_ball, dist_eq_norm]
      have hsq : ‖(!₂[(3 / 2 : ℝ), 0] : E2) - shiftCenter‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [shiftCenter]
      nlinarith [norm_nonneg ((!₂[(3 / 2 : ℝ), 0] : E2) - shiftCenter)]
  exact ⟨⟨_, Or.inl hp.1⟩, (convex_ball (0 : E2) 2).isPreconnected.union' ⟨_, hp⟩
    (convex_ball shiftCenter 1).isPreconnected⟩

private lemma symmRadius_asymmDomain_bounds :
    2 ≤ symmetrizedRadius volume (asymmDomain : Set E2) ∧
      symmetrizedRadius volume (asymmDomain : Set E2) ^ 2 ≤ 5 := by
  let R := symmetrizedRadius volume (asymmDomain : Set E2)
  have hfin : volume (asymmDomain : Set E2) ≠ ∞ := isBounded_asymmDomain.measure_lt_top.ne
  have hR_nn : 0 ≤ R := symmetrizedRadius_nonneg volume _
  have hvol_R : volume.real (asymmDomain : Set E2) = R ^ 2 * Real.pi := by
    have h1 : volume.real (symmetrizedBall volume (asymmDomain : Set E2)) =
        volume.real (asymmDomain : Set E2) := by
      rw [measureReal_def, measureReal_def, measure_symmetrizedBall]
    rw [← h1, symmetrizedBall_eq_ball_symmetrizedRadius volume hfin, volume_real_ball_e2 0 hR_nn]
  have hlow : 4 * Real.pi ≤ R ^ 2 * Real.pi := by
    rw [← hvol_R, show (4 : ℝ) * Real.pi = 2 ^ 2 * Real.pi by ring,
      ← volume_real_ball_e2 0 (by norm_num : (0 : ℝ) ≤ 2)]
    exact measureReal_mono (by rw [coe_asymmDomain]; exact subset_union_left) hfin
  have hhigh : R ^ 2 * Real.pi ≤ 5 * Real.pi := by
    rw [← hvol_R, coe_asymmDomain]
    calc volume.real (ball (0 : E2) 2 ∪ ball shiftCenter 1)
        ≤ volume.real (ball (0 : E2) 2) + volume.real (ball shiftCenter 1) :=
          measureReal_union_le _ _
      _ = 2 ^ 2 * Real.pi + 1 ^ 2 * Real.pi := by
          rw [volume_real_ball_e2 0 (by norm_num), volume_real_ball_e2 shiftCenter (by norm_num)]
      _ = 5 * Real.pi := by ring
  have hR2_ge : 4 ≤ R ^ 2 := le_of_mul_le_mul_right hlow Real.pi_pos
  have hR2_le : R ^ 2 ≤ 5 := le_of_mul_le_mul_right hhigh Real.pi_pos
  exact ⟨by nlinarith, hR2_le⟩

private lemma volume_symmDiff_asymmDomain_pos (x₀ : E2) :
    0 < volume (symmDiff (asymmDomain : Set E2)
      ((-x₀) +ᵥ (symmetrizedBallOpens volume asymmDomain : Set E2))) := by
  let R := symmetrizedRadius volume (asymmDomain : Set E2)
  have hbounds : 2 ≤ R ∧ R ^ 2 ≤ 5 := symmRadius_asymmDomain_bounds
  obtain ⟨_, hR2_le⟩ := hbounds
  have hfin : volume (asymmDomain : Set E2) ≠ ∞ := isBounded_asymmDomain.measure_lt_top.ne
  let c : E2 := -x₀
  have hvadd : c +ᵥ (symmetrizedBallOpens volume asymmDomain : Set E2) = ball c R := by
    rw [coe_symmetrizedBallOpens, symmetrizedBall_eq_ball_symmetrizedRadius volume hfin]
    ext y; simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_ball, dist_eq_norm,
      sub_zero, R]
    rw [show -c + y = y - c by abel]
  rw [hvadd]
  let pL : E2 := !₂[(-15 / 8 : ℝ), 0]
  let pR : E2 := !₂[(23 / 8 : ℝ), 0]
  have hBL_sub : ball pL (1 / 8) ⊆ (asymmDomain : Set E2) := fun y hy ↦ by
    rw [coe_asymmDomain]; left; rw [mem_ball_zero_iff]
    rw [mem_ball, dist_eq_norm] at hy
    have hpL : ‖pL‖ = 15 / 8 := by
      have hsq : ‖pL‖ ^ 2 = (15 / 8 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [pL]
      nlinarith [norm_nonneg pL]
    have htri := norm_add_le (y - pL) pL
    rw [sub_add_cancel, hpL] at htri; linarith
  have hBR_sub : ball pR (1 / 8) ⊆ (asymmDomain : Set E2) := fun z hz ↦ by
    rw [coe_asymmDomain]; right; rw [mem_ball, dist_eq_norm]
    rw [mem_ball, dist_eq_norm] at hz
    have hpR : ‖pR - shiftCenter‖ = 7 / 8 := by
      have hsq : ‖pR - shiftCenter‖ ^ 2 = (7 / 8 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [pR, shiftCenter]
      nlinarith [norm_nonneg (pR - shiftCenter)]
    have htri := norm_add_le (z - pR) (pR - shiftCenter)
    rw [sub_add_sub_cancel, hpR] at htri; linarith
  have hdisj : ¬ ((ball pL (1 / 8) ∩ ball c R).Nonempty ∧
      (ball pR (1 / 8) ∩ ball c R).Nonempty) := by
    rintro ⟨⟨y, hyL, hyC⟩, ⟨z, hzR, hzC⟩⟩
    rw [mem_ball, dist_eq_norm] at hyL hyC hzR hzC
    have hpLR : ‖pR - pL‖ = 19 / 4 := by
      have hsq : ‖pR - pL‖ ^ 2 = (19 / 4 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [pL, pR]
      nlinarith [norm_nonneg (pR - pL)]
    have hzy_upper : ‖z - y‖ < 2 * R := by
      have htri := norm_add_le (z - c) (c - y)
      rw [sub_add_sub_cancel, norm_sub_rev c y] at htri; linarith
    have hzy_lower : 9 / 2 ≤ ‖z - y‖ := by
      have heq_vec : pR - pL = (z - y) + (pR - z) + (y - pL) := by abel
      have h1 := norm_add_le ((z - y) + (pR - z)) (y - pL)
      have h2 := norm_add_le (z - y) (pR - z)
      rw [← heq_vec, hpLR] at h1
      rw [norm_sub_rev pR z] at h2
      linarith
    have hsq_lt : ‖z - y‖ ^ 2 < 4 * R ^ 2 := by nlinarith [norm_nonneg (z - y)]
    have hsq_ge : (81 : ℝ) / 4 ≤ ‖z - y‖ ^ 2 := by nlinarith
    linarith
  by_cases hL : (ball pL (1 / 8) ∩ ball c R).Nonempty
  · have hR_emp : ball pR (1 / 8) ∩ ball c R = ∅ :=
      not_nonempty_iff_eq_empty.1 fun hRn ↦ hdisj ⟨hL, hRn⟩
    refine (measure_ball_pos volume pR (by norm_num : (0 : ℝ) < 1 / 8)).trans_le
      (measure_mono fun z hz ↦ ?_)
    exact Or.inl ⟨hBR_sub hz, fun hzC ↦ by
      have hmem : z ∈ ball pR (1 / 8) ∩ ball c R := ⟨hz, hzC⟩
      rw [hR_emp] at hmem; exact hmem⟩
  · have hL_emp : ball pL (1 / 8) ∩ ball c R = ∅ := not_nonempty_iff_eq_empty.1 hL
    refine (measure_ball_pos volume pL (by norm_num : (0 : ℝ) < 1 / 8)).trans_le
      (measure_mono fun y hy ↦ ?_)
    exact Or.inl ⟨hBL_sub hy, fun hyC ↦ by
      have hmem : y ∈ ball pL (1 / 8) ∩ ball c R := ⟨hy, hyC⟩
      rw [hL_emp] at hmem; exact hmem⟩

private lemma symmDecreasingRearr_cone_on_asymmDomain {x : E2} :
    symmDecreasingRearr volume (asymmDomain : Set E2)
      (fun y ↦ ENNReal.ofReal |coneProf ‖y‖|) x = ENNReal.ofReal (coneProf ‖x‖) := by
  refine eq_of_forall_lt_iff fun t ↦ ?_
  rw [lt_symmDecreasingRearr_iff]
  rcases eq_or_ne t ∞ with rfl | ht_ne
  · simp
  have ht_eq : t = ENNReal.ofReal t.toReal := (ENNReal.ofReal_toReal ht_ne).symm
  let s : ℝ := t.toReal
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hsc : ∀ r : ℝ, 0 ≤ r → (t < ENNReal.ofReal r ↔ s < r) := fun r hr ↦ by
    rcases hr.eq_or_lt with rfl | hr_pos
    · simp [hs0]
    · rw [ht_eq, ENNReal.ofReal_lt_ofReal_iff hr_pos]
  have hsup : {y : E2 | t < ENNReal.ofReal |coneProf ‖y‖|} ∩ (asymmDomain : Set E2) =
      if s < 1 then ball (0 : E2) (1 - s) else ∅ := by
    ext y; simp only [mem_inter_iff, mem_ofPred_eq, abs_of_nonneg (coneProf_nonneg ‖y‖),
      hsc _ (coneProf_nonneg ‖y‖), coe_asymmDomain]
    dsimp [coneProf]
    split_ifs with hs1
    · rw [mem_ball_zero_iff]
      refine ⟨fun ⟨hlt, _⟩ ↦ ?_, fun hlt ↦ ⟨?_, Or.inl (mem_ball_zero_iff.2 (by linarith))⟩⟩
      · by_cases hy1 : ‖y‖ < 1
        · rw [max_eq_left (by linarith)] at hlt; linarith
        · rw [max_eq_right (by linarith)] at hlt; linarith
      · rw [max_eq_left (by linarith)]; linarith
    · simp only [mem_empty_iff_false, iff_false, not_and]
      rintro hlt -
      linarith [max_le (sub_le_self (1 : ℝ) (norm_nonneg y)) zero_le_one]
  rw [hsup, hsc _ (coneProf_nonneg ‖x‖)]
  split_ifs with hs1
  · have hrad : volume (ball (0 : E2) ‖x‖) < volume (ball (0 : E2) (1 - s)) ↔ ‖x‖ < 1 - s := by
      rw [← ENNReal.toReal_lt_toReal measure_ball_lt_top.ne measure_ball_lt_top.ne,
        ← measureReal_def, ← measureReal_def, volume_real_ball_e2 0 (norm_nonneg x),
        volume_real_ball_e2 0 (by linarith), mul_lt_mul_iff_left₀ Real.pi_pos,
        sq_lt_sq₀ (norm_nonneg x) (by linarith)]
    rw [hrad]; dsimp [coneProf]
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
    · rw [max_eq_left (by linarith)]; linarith
    · by_cases hx1 : ‖x‖ < 1
      · rw [max_eq_left (by linarith)] at hlt; linarith
      · rw [max_eq_right (by linarith)] at hlt; linarith
  · simp only [measure_empty, not_lt_zero, false_iff, not_lt]
    dsimp [coneProf]
    exact max_le (by linarith [norm_nonneg x, not_lt.1 hs1]) hs0

private lemma extendByZeroL_value_and_gradient {U V : Opens E2} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hsub : U ≤ V) (u₀ : W1p0 volume U p) :
    ∃ w : W1p0 volume V p,
      (W1p.value (w : W1p volume V p) =ᵐ[volume.restrict (V : Set E2)]
        (U : Set E2).indicator (W1p.value (u₀ : W1p volume U p))) ∧
      (W1p.gradient (w : W1p volume V p) =ᵐ[volume.restrict (V : Set E2)]
        (U : Set E2).indicator (W1p.gradient (u₀ : W1p volume U p))) := by
  obtain ⟨w, hw⟩ : ∃ w : W1p0 volume V p, w = W1p0.extendByZeroL hsub u₀ := ⟨_, rfl⟩
  refine ⟨w, ?_, ?_⟩
  · rw [hw, W1p0.value_extendByZeroL]
    exact coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.2 hsub) _
  · rw [hw, W1p0.gradient_extendByZeroL]
    exact coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.2 hsub) _

private lemma measure_sep_eq_zero_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {P : α → Prop} (h : ∀ᵐ x ∂μ, x ∈ S → ¬ P x) :
    μ {x ∈ S | P x} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h] with x hx hmem
  exact hx hmem.1 hmem.2

private lemma measure_le_measure_sep_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T S : Set α} {P : α → Prop} (h : ∀ᵐ x ∂μ, x ∈ T → x ∈ S ∧ P x) :
    μ T ≤ μ {x ∈ S | P x} :=
  measure_mono_ae (h.mono fun _ hx hT ↦ hx hT)

private lemma exists_unitCone_on_opens {B₁ : Opens E2} (hB₁_set : (B₁ : Set E2) = ball 0 1)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    ∃ u₀ : W1p0 volume B₁ p,
      (W1p.value (u₀ : W1p volume B₁ p) =ᵐ[volume.restrict (ball (0 : E2) 1)]
        fun x ↦ coneProf ‖x‖) ∧
      (W1p.gradient (u₀ : W1p volume B₁ p) =ᵐ[volume.restrict (ball (0 : E2) 1)]
        fun x ↦ ((-1 : ℝ) / ‖x‖) • x) := by
  let B₀ : Opens E2 := ⟨ball (0 : E2) 1, isOpen_ball⟩
  have hsub : B₀ ≤ B₁ := SetLike.coe_subset_coe.1 hB₁_set.ge
  have hres : volume.restrict (ball (0 : E2) 1) = volume.restrict (B₁ : Set E2) :=
    congrArg volume.restrict hB₁_set.symm
  let w₀ : W1p0 volume B₀ p := PDE.radialW1p0OfLipschitz (n := 2) (R := 1) (p := p) (by decide)
    one_pos hp_top coneProf_lipschitz (by simp [coneProf]) coneProf_deriv_ae
  have hv₀ := PDE.value_radialW1p0OfLipschitz_ae (n := 2) (R := 1) (p := p) (by decide) one_pos
    hp_top coneProf_lipschitz (by simp [coneProf]) coneProf_deriv_ae
  have hg₀ := PDE.gradient_radialW1p0OfLipschitz_ae (n := 2) (R := 1) (p := p) (by decide) one_pos
    hp_top coneProf_lipschitz (by simp [coneProf]) coneProf_deriv_ae
  obtain ⟨u₀, hv_ind, hg_ind⟩ := extendByZeroL_value_and_gradient hsub w₀
  refine ⟨u₀, ?_, ?_⟩
  · filter_upwards [ae_eq_of_measure_eq' hres hv_ind, hv₀, ae_restrict_mem measurableSet_ball]
      with x hx1 hx2 hxb
    have hxb₀ : x ∈ (B₀ : Set E2) := hxb
    rw [hx1, indicator_of_mem hxb₀, hx2]
  · filter_upwards [ae_eq_of_measure_eq' hres hg_ind, hg₀, ae_restrict_mem measurableSet_ball]
      with x hx1 hx2 hxb
    have hxb₀ : x ∈ (B₀ : Set E2) := hxb
    rw [hx1, indicator_of_mem hxb₀, hx2]

private lemma cone_extend_properties {B₁ U : Opens E2} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hB₁_set : (B₁ : Set E2) = ball (0 : E2) 1) (hsub : B₁ ≤ U)
    {u₀ : W1p0 volume B₁ p}
    (hu₀_val : W1p.value (u₀ : W1p volume B₁ p) =ᵐ[volume.restrict (ball (0 : E2) 1)]
      fun x ↦ coneProf ‖x‖)
    {w : W1p0 volume U p}
    (hw_val_ind : W1p.value (w : W1p volume U p) =ᵐ[volume.restrict (U : Set E2)]
      (B₁ : Set E2).indicator (W1p.value (u₀ : W1p volume B₁ p))) :
    (W1p.value (w : W1p volume U p) =ᵐ[volume.restrict (U : Set E2)] fun x ↦ coneProf ‖x‖) ∧
      (∀ᵐ x ∂volume,
        (U : Set E2).indicator (W1p.value (w : W1p volume U p)) x = coneProf ‖x‖) := by
  have hcone_ind : ∀ᵐ x ∂volume,
      (B₁ : Set E2).indicator (W1p.value (u₀ : W1p volume B₁ p)) x = coneProf ‖x‖ := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hu₀_val] with x hx
    by_cases hxb : x ∈ ball (0 : E2) 1
    · rw [indicator_of_mem (hB₁_set.symm ▸ hxb), hx hxb]
    · rw [indicator_of_notMem (fun h ↦ hxb (hB₁_set ▸ h))]; dsimp [coneProf]
      rw [mem_ball_zero_iff, not_lt] at hxb
      exact (max_eq_right (by linarith)).symm
  have hw_val : W1p.value (w : W1p volume U p) =ᵐ[volume.restrict (U : Set E2)]
      fun x ↦ coneProf ‖x‖ := hw_val_ind.trans (ae_restrict_of_ae hcone_ind)
  refine ⟨hw_val, ?_⟩
  filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).1 hw_val] with x hwx
  by_cases hxU : x ∈ (U : Set E2)
  · rw [indicator_of_mem hxU, hwx hxU]
  · rw [indicator_of_notMem hxU]
    have hxb : x ∉ ball (0 : E2) 1 :=
      fun h ↦ hxU ((SetLike.coe_subset_coe.2 hsub) (hB₁_set.symm ▸ h))
    rw [mem_ball_zero_iff, not_lt] at hxb
    dsimp [coneProf]; exact (max_eq_right (by linarith)).symm

private lemma cone_flat_eq_zero {B₁ Ωs : Opens E2} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hB₁_set : (B₁ : Set E2) = ball (0 : E2) 1)
    {u₀ : W1p0 volume B₁ p} {v : W1p volume Ωs p}
    (hu₀_grad : W1p.gradient (u₀ : W1p volume B₁ p) =ᵐ[volume.restrict (ball (0 : E2) 1)]
      fun x ↦ ((-1 : ℝ) / ‖x‖) • x)
    (hv_val : W1p.value v =ᵐ[volume.restrict (Ωs : Set E2)] fun x ↦ coneProf ‖x‖)
    (hv_grad : W1p.gradient v =ᵐ[volume.restrict (Ωs : Set E2)]
      (B₁ : Set E2).indicator (W1p.gradient (u₀ : W1p volume B₁ p))) :
    volume {x ∈ (Ωs : Set E2) | W1p.gradient v x = 0 ∧ 0 < W1p.value v x} = 0 := by
  refine measure_sep_eq_zero_of_ae ?_
  filter_upwards [(ae_restrict_iff' Ωs.isOpen.measurableSet).1 hv_val,
    (ae_restrict_iff' Ωs.isOpen.measurableSet).1 hv_grad,
    (ae_restrict_iff' measurableSet_ball).1 hu₀_grad,
    compl_mem_ae_iff.2 (measure_singleton (0 : E2))] with x hval hgrad hgrad₀ hx0 hxΩs ⟨hg, hvpos⟩
  rw [hval hxΩs] at hvpos
  have hxb : x ∈ ball (0 : E2) 1 := by
    rw [mem_ball_zero_iff]; by_contra hle; rw [not_lt] at hle
    dsimp [coneProf] at hvpos; rw [max_eq_right (by linarith)] at hvpos; linarith
  rw [hgrad hxΩs, indicator_of_mem (hB₁_set.symm ▸ hxb), hgrad₀ hxb] at hg
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
  have hnorm0 : ‖((-1 : ℝ) / ‖x‖) • x‖ = 0 := by rw [hg, norm_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_nonneg (norm_nonneg x),
    div_mul_cancel₀ 1 hnx] at hnorm0
  norm_num at hnorm0

private lemma cone_setIntegral_grad_eq {B₁ U : Opens E2} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hsub : B₁ ≤ U)
    {g₀ : E2 → E2} {w : W1p volume U p}
    (hw_grad : W1p.gradient w =ᵐ[volume.restrict (U : Set E2)] (B₁ : Set E2).indicator g₀) :
    (∫ x in (U : Set E2), ‖W1p.gradient w x‖ ^ p.toReal) =
      ∫ x in (B₁ : Set E2), ‖g₀ x‖ ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hpw : (fun x ↦ ‖W1p.gradient w x‖ ^ p.toReal) =ᵐ[volume.restrict (U : Set E2)]
      (B₁ : Set E2).indicator (fun x ↦ ‖g₀ x‖ ^ p.toReal) := by
    filter_upwards [hw_grad] with x hx
    rw [hx]
    by_cases hxb : x ∈ (B₁ : Set E2)
    · rw [indicator_of_mem hxb, indicator_of_mem hxb]
    · rw [indicator_of_notMem hxb, indicator_of_notMem hxb, norm_zero, Real.zero_rpow hp_pos.ne']
  rw [integral_congr_ae hpw, setIntegral_indicator B₁.isOpen.measurableSet,
    inter_eq_right.2 (SetLike.coe_subset_coe.2 hsub)]

private lemma cone_schwarzSymm_eq {Ω : Opens E2} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hΩ : IsBounded (Ω : Set E2))
    (u : W1p0 volume Ω p) (v : W1p0 volume (symmetrizedBallOpens volume Ω) p)
    (hu_val : W1p.value (u : W1p volume Ω p) =ᵐ[volume.restrict (Ω : Set E2)]
      fun x ↦ coneProf ‖x‖)
    (hv_val : W1p.value (v : W1p volume (symmetrizedBallOpens volume Ω) p)
      =ᵐ[volume.restrict (symmetrizedBallOpens volume Ω : Set E2)] fun x ↦ coneProf ‖x‖)
    (hrearr : ∀ x : E2, symmDecreasingRearr volume (Ω : Set E2)
      (fun y ↦ ENNReal.ofReal |coneProf ‖y‖|) x = ENNReal.ofReal (coneProf ‖x‖)) :
    (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
      W1p volume (symmetrizedBallOpens volume Ω) p) = v := by
  refine congrArg Subtype.val (W1p0.schwarzSymmetrization_eq_of_value_ae hΩ hp1 hp_top u ?_)
  have hcongr := symmDecreasingRearr_congr_ae_restrict volume
    Ω.isOpen.measurableSet.nullMeasurableSet
    (hu_val.mono fun _ hy ↦ congrArg (fun t ↦ ENNReal.ofReal |t|) hy)
  rw [hcongr]
  filter_upwards [ae_eq_of_measure_eq'
    (congrArg volume.restrict (coe_symmetrizedBallOpens volume Ω).symm) hv_val] with x hx
  rw [hx, hrearr x, ENNReal.toReal_ofReal (coneProf_nonneg ‖x‖)]

private lemma cone_pos_vol {B₁ Ω : Opens E2} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hB₁_set : (B₁ : Set E2) = ball (0 : E2) 1) (hsub : B₁ ≤ Ω) {u : W1p volume Ω p}
    (hu_val : W1p.value u =ᵐ[volume.restrict (Ω : Set E2)] fun x ↦ coneProf ‖x‖) :
    0 < volume {x ∈ (Ω : Set E2) | 0 < W1p.value u x} := by
  refine (measure_ball_pos volume (0 : E2) one_pos).trans_le (measure_le_measure_sep_of_ae ?_)
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hu_val] with x hx hxb
  have hxΩ : x ∈ (Ω : Set E2) := (SetLike.coe_subset_coe.2 hsub) (hB₁_set.symm ▸ hxb)
  refine ⟨hxΩ, ?_⟩
  rw [hx hxΩ]; dsimp [coneProf]
  rw [mem_ball_zero_iff] at hxb
  exact lt_max_of_lt_left (by linarith)

private lemma flat_eq_zero_of_w1p_eq {Ωs : Opens E2} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u₁ u₂ : W1p volume Ωs p} (h : u₁ = u₂)
    (h0 : volume {x ∈ (Ωs : Set E2) | W1p.gradient u₂ x = 0 ∧ 0 < W1p.value u₂ x} = 0) :
    volume {x ∈ (Ωs : Set E2) | W1p.gradient u₁ x = 0 ∧ 0 < W1p.value u₁ x} = 0 :=
  h ▸ h0

private lemma setIntegral_grad_eq_of_w1p_eq {Ωs : Opens E2} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u₁ u₂ : W1p volume Ωs p} (h : u₁ = u₂) :
    (∫ x in (Ωs : Set E2), ‖W1p.gradient u₁ x‖ ^ p.toReal) =
      ∫ x in (Ωs : Set E2), ‖W1p.gradient u₂ x‖ ^ p.toReal :=
  h ▸ rfl

private lemma indicator_value_ae_of_w1p_eq {Ω Ωs : Opens E2} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : W1p volume Ω p} {v₁ v₂ : W1p volume Ωs p} (h : v₁ = v₂)
    (hae : ∀ᵐ x ∂volume,
      (Ω : Set E2).indicator (W1p.value u) x = (Ωs : Set E2).indicator (W1p.value v₂) x) :
    ∀ᵐ x ∂volume,
      (Ω : Set E2).indicator (W1p.value u) x = (Ωs : Set E2).indicator (W1p.value v₁) x :=
  h ▸ hae

private lemma ballOpen_one_le_asymmDomain : PDE.ballOpen (0 : E2) 1 ≤ asymmDomain :=
  SetLike.coe_subset_coe.1 <| by
    rw [PDE.coe_ballOpen, coe_asymmDomain]
    exact (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)).trans subset_union_left

private lemma ballOpen_one_le_symmAsymmDomain :
    PDE.ballOpen (0 : E2) 1 ≤ symmetrizedBallOpens volume asymmDomain :=
  SetLike.coe_subset_coe.1 <| by
    obtain ⟨hR_ge, _⟩ := symmRadius_asymmDomain_bounds
    rw [PDE.coe_ballOpen, coe_symmetrizedBallOpens,
      symmetrizedBall_eq_ball_symmetrizedRadius volume isBounded_asymmDomain.measure_lt_top.ne]
    exact ball_subset_ball (by linarith)

private def coneU₀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    W1p0 volume (PDE.ballOpen (0 : E2) 1) p :=
  (exists_unitCone_on_opens (PDE.coe_ballOpen (0 : E2) 1) (p := p) hp_top).choose

private def asymmU (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) : W1p0 volume asymmDomain p :=
  (extendByZeroL_value_and_gradient ballOpen_one_le_asymmDomain (coneU₀ p hp_top)).choose

private def asymmV (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    W1p0 volume (symmetrizedBallOpens volume asymmDomain) p :=
  (extendByZeroL_value_and_gradient ballOpen_one_le_symmAsymmDomain (coneU₀ p hp_top)).choose

private lemma asymmU_val_and_ind (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    (W1p.value (asymmU p hp_top : W1p volume asymmDomain p)
      =ᵐ[volume.restrict (asymmDomain : Set E2)] fun x ↦ coneProf ‖x‖) ∧
    (∀ᵐ x ∂volume, (asymmDomain : Set E2).indicator
      (W1p.value (asymmU p hp_top : W1p volume asymmDomain p)) x = coneProf ‖x‖) :=
  cone_extend_properties (PDE.coe_ballOpen 0 1) ballOpen_one_le_asymmDomain
    (exists_unitCone_on_opens (PDE.coe_ballOpen (0 : E2) 1) (p := p) hp_top).choose_spec.1
    (extendByZeroL_value_and_gradient ballOpen_one_le_asymmDomain (coneU₀ p hp_top)).choose_spec.1

private lemma asymmV_val_and_ind (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    (W1p.value (asymmV p hp_top : W1p volume (symmetrizedBallOpens volume asymmDomain) p)
      =ᵐ[volume.restrict (symmetrizedBallOpens volume asymmDomain : Set E2)]
      fun x ↦ coneProf ‖x‖) ∧
    (∀ᵐ x ∂volume, (symmetrizedBallOpens volume asymmDomain : Set E2).indicator
      (W1p.value (asymmV p hp_top : W1p volume (symmetrizedBallOpens volume asymmDomain) p)) x =
      coneProf ‖x‖) :=
  cone_extend_properties (PDE.coe_ballOpen 0 1) ballOpen_one_le_symmAsymmDomain
    (exists_unitCone_on_opens (PDE.coe_ballOpen (0 : E2) 1) (p := p) hp_top).choose_spec.1
    (extendByZeroL_value_and_gradient ballOpen_one_le_symmAsymmDomain
      (coneU₀ p hp_top)).choose_spec.1

private lemma asymmU_schwarzSymm_w1p_eq (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    (W1p0.schwarzSymmetrization isBounded_asymmDomain hp1 hp_top (asymmU p hp_top) :
      W1p volume (symmetrizedBallOpens volume asymmDomain) p) = asymmV p hp_top :=
  cone_schwarzSymm_eq hp1 hp_top isBounded_asymmDomain (asymmU p hp_top) (asymmV p hp_top)
    (asymmU_val_and_ind p hp_top).1 (asymmV_val_and_ind p hp_top).1
    fun _ ↦ symmDecreasingRearr_cone_on_asymmDomain

private lemma asymmU_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    0 ≤ᵐ[volume.restrict (asymmDomain : Set E2)]
      W1p.value (asymmU p hp_top : W1p volume asymmDomain p) :=
  (asymmU_val_and_ind p hp_top).1.mono fun x hx ↦ hx.symm ▸ coneProf_nonneg ‖x‖

private lemma asymmU_pos_vol (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    0 < volume {x ∈ (asymmDomain : Set E2) |
      0 < W1p.value (asymmU p hp_top : W1p volume asymmDomain p) x} :=
  cone_pos_vol (PDE.coe_ballOpen 0 1) ballOpen_one_le_asymmDomain (asymmU_val_and_ind p hp_top).1

private lemma asymmU_flat_eq_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    let Ωs := symmetrizedBallOpens volume asymmDomain
    let uStar : W1p volume Ωs p :=
      W1p0.schwarzSymmetrization isBounded_asymmDomain hp1 hp_top (asymmU p hp_top)
    volume {x ∈ (Ωs : Set E2) | W1p.gradient uStar x = 0 ∧ 0 < W1p.value uStar x} = 0 :=
  flat_eq_zero_of_w1p_eq (asymmU_schwarzSymm_w1p_eq p hp1 hp_top)
    (cone_flat_eq_zero (PDE.coe_ballOpen 0 1)
      (exists_unitCone_on_opens (PDE.coe_ballOpen (0 : E2) 1) (p := p) hp_top).choose_spec.2
      (asymmV_val_and_ind p hp_top).1
      (extendByZeroL_value_and_gradient ballOpen_one_le_symmAsymmDomain
        (coneU₀ p hp_top)).choose_spec.2)

private lemma asymmU_energy_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    let Ωs := symmetrizedBallOpens volume asymmDomain
    let uW : W1p volume asymmDomain p := asymmU p hp_top
    let uStar : W1p volume Ωs p :=
      W1p0.schwarzSymmetrization isBounded_asymmDomain hp1 hp_top (asymmU p hp_top)
    (∫ x in (asymmDomain : Set E2), ‖W1p.gradient uW x‖ ^ p.toReal) =
      ∫ x in (Ωs : Set E2), ‖W1p.gradient uStar x‖ ^ p.toReal :=
  (cone_setIntegral_grad_eq hp1 hp_top ballOpen_one_le_asymmDomain
      (extendByZeroL_value_and_gradient ballOpen_one_le_asymmDomain
        (coneU₀ p hp_top)).choose_spec.2).trans
    ((cone_setIntegral_grad_eq hp1 hp_top ballOpen_one_le_symmAsymmDomain
        (extendByZeroL_value_and_gradient ballOpen_one_le_symmAsymmDomain
          (coneU₀ p hp_top)).choose_spec.2).symm.trans
      (setIntegral_grad_eq_of_w1p_eq (asymmU_schwarzSymm_w1p_eq p hp1 hp_top)).symm)

private lemma asymmU_indicator_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    let Ωs := symmetrizedBallOpens volume asymmDomain
    let uW : W1p volume asymmDomain p := asymmU p hp_top
    let uStar : W1p volume Ωs p :=
      W1p0.schwarzSymmetrization isBounded_asymmDomain hp1 hp_top (asymmU p hp_top)
    ∀ᵐ x ∂volume, (asymmDomain : Set E2).indicator (W1p.value uW) x =
      (Ωs : Set E2).indicator (W1p.value uStar) x := by
  refine indicator_value_ae_of_w1p_eq (asymmU_schwarzSymm_w1p_eq p hp1 hp_top) ?_
  filter_upwards [(asymmU_val_and_ind p hp_top).2, (asymmV_val_and_ind p hp_top).2] with x hux hvx
  exact hux.trans hvx.symm

/-- **Domain-symmetry counterexample without almost-everywhere positivity**: for every `1 < p < ∞`,
on the connected bounded planar open set `Ω = B(0, 2) ∪ B((2, 0), 1) ⊆ ℝ²`, the zero-extension
`u ∈ W^{1,p}_0(Ω)` of the radial unit cone on `B(0, 1)` satisfies `0 ≤ u` a.e.,
`0 < volume {u > 0}`, vanishing flat-gradient measure on `{0 < u*}` (hence inside
`{0 < u* < essSup_Ω u}`), Pólya–Szegő Dirichlet equality, and `u = u*` a.e. on `ℝ²`, yet
`0 < volume (symmDiff Ω ((-x₀) +ᵥ Ω*))` for every `x₀ ∈ ℝ²`. -/
theorem exists_domain_asymmetry_polyaSzego_eq_witness (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
      PDE.ballOpen 0 2 ⊔ PDE.ballOpen (!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1
    ∃ (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
      (u : W1p0 volume Ω p),
      let Ωs := symmetrizedBallOpens volume Ω
      let uW : W1p volume Ω p := u
      let uStar : W1p volume Ωs p := W1p0.schwarzSymmetrization hΩ hp1 hp_top u
      IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] W1p.value uW) ∧
      0 < volume {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) | 0 < W1p.value uW x} ∧
      volume {x ∈ (Ωs : Set (EuclideanSpace ℝ (Fin 2))) |
        W1p.gradient uStar x = 0 ∧ 0 < W1p.value uStar x} = 0 ∧
      ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖W1p.gradient uW x‖ ^ p.toReal) =
        ∫ x in (Ωs : Set (EuclideanSpace ℝ (Fin 2))), ‖W1p.gradient uStar x‖ ^ p.toReal) ∧
      (∀ᵐ x ∂volume,
        (Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (W1p.value uW) x =
        (Ωs : Set (EuclideanSpace ℝ (Fin 2))).indicator (W1p.value uStar) x) ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin 2),
        0 < volume (symmDiff (Ω : Set (EuclideanSpace ℝ (Fin 2)))
          ((-x₀) +ᵥ (Ωs : Set (EuclideanSpace ℝ (Fin 2)))))) :=
  ⟨isBounded_asymmDomain, asymmU p hp_top, isConnected_asymmDomain,
    asymmU_nonneg p hp_top, asymmU_pos_vol p hp_top, asymmU_flat_eq_zero p hp1 hp_top,
    asymmU_energy_eq p hp1 hp_top, asymmU_indicator_eq p hp1 hp_top,
    volume_symmDiff_asymmDomain_pos⟩

/-- **Disproof of `BrothersZiemerStatement 2 p` without almost-everywhere positivity**: for every
`1 < p < ∞`, `BrothersZiemerStatement 2 p hp1 hp_top` is false under standard Lean axioms because a
nonnegative `u ∈ W^{1,p}_0(Ω)` supported on a strict sub-ball of a connected asymmetric domain
`Ω ⊆ ℝ²` can attain Pólya–Szegő equality with vanishing interior flat-gradient measure while `Ω`
is not almost everywhere equal to any translate of `Ω*`. -/
theorem not_brothersZiemerStatement_two (p : ℝ≥0∞) (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ¬ BrothersZiemerStatement 2 p hp1 hp_top := by
  intro hBZ
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  obtain ⟨hΩ, u, -, hu_nn, hpos_vol, hflat_all, heq, -, hsymm_pos⟩ :=
    exists_domain_asymmetry_polyaSzego_eq_witness p hp1 hp_top
  rw [brothersZiemerStatement_iff] at hBZ
  obtain ⟨x₀, hx₀_symm, -⟩ := hBZ _ hΩ u hu_nn hpos_vol
    (measure_sep_mono_null (fun _ _ hx ↦ ⟨hx.1, hx.2.1⟩) hflat_all) heq
  exact (hsymm_pos x₀).ne' hx₀_symm

end DomainCounterexample

end SobolevSymmetrization

end
