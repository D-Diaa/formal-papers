/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SobolevSymmetrization.PolyaSzego
public import PaperLib.Analysis.Spectral.TorsionalRigidity.Basic

import PaperLib.Analysis.SobolevSymmetrization.RadialPLaplacian

/-!
# Quantitative Pólya–Szegő Deficit, Flat-Gradient Ratio, and Brothers–Ziemer Rigidity

This module provides domain-agnostic definitions and foundational properties for quantitative
stability and equality characterization in the Pólya–Szegő symmetrization inequality on bounded
open subsets `Ω ⊆ ℝⁿ`:

1. **Pólya–Szegő deficit, flat-gradient ratio, and `L¹` symmetrization distance**:
   `polyaSzegoDeficit` (for `1 < p < ∞`), `flatGradientRatio`, `schwarzL1Distance`, and
   `schwarzL1DistanceNonneg`, together with simplification, nonnegativity, upper-bound,
   monotonicity, and sign-reduction properties proved under standard Lean axioms.
2. **Canonical `Prop` statements**: `BrothersZiemerStatement` (Brothers–Ziemer equality
   characterization for `1 < p < ∞`) and `QuantitativePolyaSzegoStatement`
   (Cianchi–Esposito–Fusco–Trombetti quantitative Pólya–Szegő stability for `p = 2`).
3. **Radial invariance and concrete examples**: exact Schwarz symmetrization of radial
   nonincreasing functions on open balls, the planar unit-disk torsion stress function
   (`polyaSzegoDeficit = 0`, `schwarzL1DistanceNonneg = 0`,
   `flatGradientRatio hΩ u δ ≤ 4 * δ ^ 2`), and a truncated radial plateau function on
   `B(0, 2) ⊆ ℝ²` with strictly positive flat-gradient ratio.

## Main declarations

* `PaperLib.Analysis.SobolevSymmetrization.polyaSzegoDeficit`,
  `PaperLib.Analysis.SobolevSymmetrization.polyaSzegoDeficit_eq_of_pos`,
  `PaperLib.Analysis.SobolevSymmetrization.polyaSzegoDeficit_eq_zero_of_energy_eq`,
  `PaperLib.Analysis.SobolevSymmetrization.polyaSzegoDeficit_zero`,
  `PaperLib.Analysis.SobolevSymmetrization.polyaSzegoDeficit_nonneg`.
* `PaperLib.Analysis.SobolevSymmetrization.flatGradientRatio`,
  `PaperLib.Analysis.SobolevSymmetrization.flatGradientRatio_eq_of_essSup_ne_top`,
  `PaperLib.Analysis.SobolevSymmetrization.flatGradientRatio_nonpos`,
  `PaperLib.Analysis.SobolevSymmetrization.flatGradientRatio_nonneg`,
  `PaperLib.Analysis.SobolevSymmetrization.flatGradientRatio_mono`,
  `PaperLib.Analysis.SobolevSymmetrization.flatGradientRatio_le_one`,
  `PaperLib.Analysis.SobolevSymmetrization.flatGradientRatio_le_measureReal_div`.
* `PaperLib.Analysis.SobolevSymmetrization.schwarzL1Distance`,
  `PaperLib.Analysis.SobolevSymmetrization.schwarzL1Distance_zero`,
  `PaperLib.Analysis.SobolevSymmetrization.schwarzL1Distance_nonneg`,
  `PaperLib.Analysis.SobolevSymmetrization.schwarzL1Distance_le`,
  `PaperLib.Analysis.SobolevSymmetrization.schwarzL1DistanceNonneg`,
  `PaperLib.Analysis.SobolevSymmetrization.schwarzL1DistanceNonneg_zero`,
  `PaperLib.Analysis.SobolevSymmetrization.schwarzL1DistanceNonneg_nonneg`,
  `PaperLib.Analysis.SobolevSymmetrization.schwarzL1DistanceNonneg_le`,
  `PaperLib.Analysis.SobolevSymmetrization.le_schwarzL1DistanceNonneg`,
  `PaperLib.Analysis.SobolevSymmetrization.schwarzL1Distance_le_schwarzL1DistanceNonneg`,
  `PaperLib.Analysis.SobolevSymmetrization.schwarzL1Distance_eq_schwarzL1DistanceNonneg_of_nonneg`.
* `PaperLib.Analysis.SobolevSymmetrization.BrothersZiemerStatement`,
  `PaperLib.Analysis.SobolevSymmetrization.brothersZiemerStatement_iff`.
* `PaperLib.Analysis.SobolevSymmetrization.QuantitativePolyaSzegoStatement`,
  `PaperLib.Analysis.SobolevSymmetrization.quantitativePolyaSzegoStatement_iff`.
* `PaperLib.Analysis.SobolevSymmetrization.symmetrizedBallOpens_ballOpen_zero`,
  `PaperLib.Analysis.SobolevSymmetrization.schwarzSymmetrization_ballOpen_of_radial_antitone`,
  `PaperLib.Analysis.SobolevSymmetrization.torsionStress_unitDisk_polyaSzego`,
  `PaperLib.Analysis.SobolevSymmetrization.exists_radialPlateau_positive_flatGradientRatio`.

## References

* J. E. Brothers and W. P. Ziemer, *Minimal rearrangements of Sobolev functions*,
  J. Reine Angew. Math. **384** (1988), 153–179.
* A. Cianchi, L. Esposito, N. Fusco, and C. Trombetti, *A quantitative Pólya–Szegő principle*,
  J. Reine Angew. Math. **614** (2008), 153–189.
-/

public section

noncomputable section

namespace PaperLib.Analysis.SobolevSymmetrization

open Bornology Filter _root_.MeasureTheory Metric Module Set TauCeti TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise

/-! ### 1. Pólya–Szegő Deficit, Flat-Gradient Ratio, and `L¹` Symmetrization Distance -/

section QuantitativeAPIs

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- The **Pólya–Szegő `p`-Dirichlet deficit** `∫_Ω ‖∇u‖^p / ∫_{Ω*} ‖∇u*‖^p - 1` for
`u ∈ W^{1,p}_0(Ω)` (`1 < p < ∞`), guarded cleanly by `0` when the symmetrized gradient energy
vanishes. -/
@[expose] def polyaSzegoDeficit {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p)
    (hp1 : 1 < p) (hp_top : p ≠ ∞) : ℝ :=
  if (∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal) = 0 then 0
  else (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal) /
    (∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal) - 1

/-- When the symmetrized `p`-Dirichlet energy is positive, `polyaSzegoDeficit` equals the
energy ratio minus `1`. -/
theorem polyaSzegoDeficit_eq_of_pos {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p)
    (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hpos : 0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal) :
    polyaSzegoDeficit hΩ u hp1 hp_top =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal) /
      (∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal) - 1 := by
  dsimp only [polyaSzegoDeficit]; exact ite_eq_right hpos.ne'

/-- When the symmetrized `p`-Dirichlet energy equals the original `p`-Dirichlet energy,
`polyaSzegoDeficit` vanishes. -/
theorem polyaSzegoDeficit_eq_zero_of_energy_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p)
    (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (heq : (∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal) :
    polyaSzegoDeficit hΩ u hp1 hp_top = 0 := by
  dsimp only [polyaSzegoDeficit]
  rw [heq]
  split_ifs with h0
  · rfl
  · rw [div_self h0, sub_self]

/-- The Pólya–Szegő deficit is unconditionally nonnegative. -/
theorem polyaSzegoDeficit_nonneg {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p)
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    0 ≤ polyaSzegoDeficit hΩ u hp1 hp_top := by
  dsimp only [polyaSzegoDeficit]
  split_ifs with h0
  · exact le_rfl
  · have hden_nn : 0 ≤ ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal :=
      setIntegral_nonneg (symmetrizedBallOpens volume Ω).isOpen.measurableSet
        (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    have hden_pos := lt_of_le_of_ne hden_nn (Ne.symm h0)
    have hps := W1p0.integral_norm_gradient_schwarzSymmetrization_rpow_le hΩ hp1 hp_top u
    rw [← coe_symmetrizedBallOpens] at hps
    exact sub_nonneg.2 ((one_le_div hden_pos).2 hps)

/-- The Pólya–Szegő deficit vanishes at `0`. -/
@[simp]
theorem polyaSzegoDeficit_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    polyaSzegoDeficit hΩ (0 : W1p0 volume Ω p) hp1 hp_top = 0 := by
  have hpr : p.toReal ≠ 0 := (ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top).ne'
  dsimp only [polyaSzegoDeficit]
  rw [W1p0.schwarzSymmetrization_zero]
  have hden0 : ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient ((0 : W1p0 volume (symmetrizedBallOpens volume Ω) p) :
        W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal = 0 := by
    rw [Submodule.coe_zero, ← W1p.gradientL_apply, map_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) p
      (volume.restrict (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))))]
      with x hx
    rw [hx, Pi.zero_apply, norm_zero, Real.zero_rpow hpr, Pi.zero_apply]
  exact ite_eq_left hden0

/-- The **flat-gradient ratio** at threshold `δ`: the `volume.real`-measure fraction of the
interior positivity region `{0 < u* < essSup |u|}` (comparing `ENNReal.ofReal (u*(x))` against
`essSup |u|` in `ℝ≥0∞` so essentially unbounded functions are handled faithfully) where
`‖∇u*‖ < δ`, normalized by `volume.real {x ∈ Ω | u x ≠ 0}`. -/
@[expose] def flatGradientRatio
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2) (δ : ℝ) : ℝ :=
  let uStar := W1p0.schwarzSymmetrization hΩ (by norm_num) (by norm_num) u
  volume.real {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
      ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ < δ ∧
      0 < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x ∧
      ENNReal.ofReal (W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x) <
        essSup (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) y|)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} /
    volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | W1p.value (u : W1p volume Ω 2) x ≠ 0}

/-- Whenever `u` is essentially bounded on `Ω` (`essSup |u| ≠ ∞`), `flatGradientRatio` reduces
to comparing `u*(x)` against `(essSup |u|).toReal`. -/
theorem flatGradientRatio_eq_of_essSup_ne_top
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2) (δ : ℝ)
    (hM : essSup (fun x ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) x|)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≠ ∞) :
    flatGradientRatio hΩ u δ =
      (let uStar := W1p0.schwarzSymmetrization hΩ (by norm_num) (by norm_num) u
      volume.real {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
          ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ < δ ∧
          0 < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x ∧
          W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x <
            (essSup (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) y|)
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal} /
        volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          W1p.value (u : W1p volume Ω 2) x ≠ 0}) := by
  dsimp only [flatGradientRatio]
  congr 2
  ext x
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hx_pos ↦ ?_
  rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx_pos.le, ENNReal.ofReal_toReal hM]

/-- The flat-gradient ratio vanishes whenever `δ ≤ 0`. -/
@[simp]
theorem flatGradientRatio_nonpos
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2) {δ : ℝ} (hδ : δ ≤ 0) :
    flatGradientRatio hΩ u δ = 0 := by
  dsimp only [flatGradientRatio]
  have hempty : {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
      ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ (by norm_num) (by norm_num) u :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ < δ ∧
      0 < W1p.value (W1p0.schwarzSymmetrization hΩ (by norm_num) (by norm_num) u :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x ∧
      ENNReal.ofReal (W1p.value (W1p0.schwarzSymmetrization hΩ (by norm_num) (by norm_num) u :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x) <
        essSup (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) y|)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} = ∅ := by
    ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    rintro _ hlt _
    exact ((lt_of_le_of_lt (norm_nonneg _) hlt).not_ge hδ).elim
  rw [hempty, measureReal_empty, zero_div]

/-- The flat-gradient ratio is always nonnegative. -/
theorem flatGradientRatio_nonneg
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2) (δ : ℝ) :
    0 ≤ flatGradientRatio hΩ u δ := by
  dsimp only [flatGradientRatio]; exact div_nonneg measureReal_nonneg measureReal_nonneg

/-- The flat-gradient ratio is monotone in the gradient threshold `δ`. -/
theorem flatGradientRatio_mono
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    flatGradientRatio hΩ u δ₁ ≤ flatGradientRatio hΩ u δ₂ := by
  dsimp only [flatGradientRatio]
  have hsub : {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
      ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ (by norm_num) (by norm_num) u :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ < δ₂ ∧
      0 < W1p.value (W1p0.schwarzSymmetrization hΩ (by norm_num) (by norm_num) u :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x ∧
      ENNReal.ofReal (W1p.value (W1p0.schwarzSymmetrization hΩ (by norm_num) (by norm_num) u :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x) <
        essSup (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) y|)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} ⊆
      (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    fun _ hx ↦ hx.1
  refine div_le_div_of_nonneg_right (measureReal_mono ?_ ?_) measureReal_nonneg
  · exact fun _ hx ↦ ⟨hx.1, hx.2.1.trans_le hδ, hx.2.2⟩
  · exact ((measure_mono hsub).trans_lt
      (isBounded_symmetrizedBallOpens volume hΩ).measure_lt_top).ne

private lemma flatGradientRatio_le_one_aux
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2) (δ : ℝ)
    (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (hequi : Equimeasurable
      (fun x ↦ ‖W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ₑ)
      (volume.restrict (symmetrizedBall volume (Ω : Set (EuclideanSpace ℝ (Fin n)))))
      (fun y ↦ ‖W1p.value (u : W1p volume Ω 2) y‖ₑ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    volume.real {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
        ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ < δ ∧
        0 < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x ∧
        ENNReal.ofReal (W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x) <
          essSup (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) y|)
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} /
      volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        W1p.value (u : W1p volume Ω 2) x ≠ 0} ≤ 1 := by
  set D := {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | W1p.value (u : W1p volume Ω 2) x ≠ 0}
  by_cases hD0 : volume.real D = 0
  · rw [hD0, div_zero]; exact zero_le_one
  have hD_pos : 0 < volume.real D := lt_of_le_of_ne measureReal_nonneg (Ne.symm hD0)
  have hD_fin : volume D ≠ ∞ := ((measure_mono (sep_subset _ _)).trans_lt hΩ.measure_lt_top).ne
  rw [equimeasurable_iff] at hequi
  have hzero := hequi 0
  have hS_le : volume {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
      ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ < δ ∧
      0 < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x ∧
      ENNReal.ofReal (W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x) <
        essSup (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) y|)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} ≤
      volume D := by
    have hsub : {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
        ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ < δ ∧
        0 < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x ∧
        ENNReal.ofReal (W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x) <
          essSup (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) y|)
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} ⊆
        {x | 0 < ‖W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ₑ} ∩
          symmetrizedBall volume (Ω : Set (EuclideanSpace ℝ (Fin n))) := fun x hx ↦
      ⟨by rw [mem_ofPred_eq, eNorm_pos]; exact hx.2.2.1.ne',
        coe_symmetrizedBallOpens volume Ω ▸ hx.1⟩
    have hvol2 : volume ({x | 0 < ‖W1p.value (uStar :
          W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ₑ} ∩
          symmetrizedBall volume (Ω : Set (EuclideanSpace ℝ (Fin n)))) =
        volume.restrict (symmetrizedBall volume (Ω : Set (EuclideanSpace ℝ (Fin n))))
          {x | 0 < ‖W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ₑ} := by
      rw [Measure.restrict_apply' (measurableSet_symmetrizedBall volume _)]
    have hvol3 : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
          {y | 0 < ‖W1p.value (u : W1p volume Ω 2) y‖ₑ} = volume D := by
      rw [Measure.restrict_apply' Ω.isOpen.measurableSet]
      congr 1; ext y; simp [D, eNorm_pos, and_comm]
    exact (measure_mono hsub).trans (hvol2.trans (hzero.trans hvol3)).le
  exact (div_le_one hD_pos).2 (ENNReal.toReal_mono hD_fin hS_le)

/-- The flat-gradient ratio is always at most `1`. -/
theorem flatGradientRatio_le_one
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2) (δ : ℝ) :
    flatGradientRatio hΩ u δ ≤ 1 := by
  dsimp only [flatGradientRatio]
  exact flatGradientRatio_le_one_aux hΩ u δ _
    (W1p0.equimeasurable_schwarzSymmetrization hΩ (by norm_num) (by norm_num) u)

/-- Comparison upper bound on `flatGradientRatio` against any larger predicate on `Ω*`. -/
theorem flatGradientRatio_le_measureReal_div
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2) (δ : ℝ)
    {P : EuclideanSpace ℝ (Fin n) → Prop}
    (hP : ∀ x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ (by norm_num) (by norm_num) u :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ < δ →
      0 < W1p.value (W1p0.schwarzSymmetrization hΩ (by norm_num) (by norm_num) u :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x →
      ENNReal.ofReal (W1p.value (W1p0.schwarzSymmetrization hΩ (by norm_num) (by norm_num) u :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x) <
        essSup (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) y|)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
      P x) :
    flatGradientRatio hΩ u δ ≤
      volume.real {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) | P x} /
        volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          W1p.value (u : W1p volume Ω 2) x ≠ 0} := by
  dsimp only [flatGradientRatio]
  refine div_le_div_of_nonneg_right ?_ measureReal_nonneg
  exact measureReal_mono (fun x hx ↦ ⟨hx.1, hP x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2⟩)
    ((measure_mono (sep_subset _ _)).trans_lt
      (isBounded_symmetrizedBallOpens volume hΩ).measure_lt_top).ne

/-- The **sign-and-translation-minimized `L¹` symmetrization distance** between `u` and `±u*`
on `ℝⁿ`: `inf_{(s, x₀) ∈ {±1} × ℝⁿ} ∫ |u(x) + s · u*(x + x₀)| dx`. -/
@[expose] def schwarzL1Distance
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2) : ℝ :=
  sInf (Set.range fun p : Bool × EuclideanSpace ℝ (Fin n) ↦
    ∫ x, |(Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (W1p.value (u : W1p volume Ω 2)) x +
      (if p.1 then (1 : ℝ) else -1) *
        (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
          (W1p.value (W1p0.schwarzSymmetrization hΩ (by norm_num) (by norm_num) u :
            W1p volume (symmetrizedBallOpens volume Ω) 2)) (x + p.2)|)

/-- `schwarzL1Distance` is always nonnegative. -/
theorem schwarzL1Distance_nonneg
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2) :
    0 ≤ schwarzL1Distance hΩ u := by
  dsimp only [schwarzL1Distance]
  exact Real.sInf_nonneg fun _ ⟨_, hy⟩ ↦ hy ▸ integral_nonneg fun _ ↦ abs_nonneg _

/-- Upper bound on `schwarzL1Distance` by any concrete sign `s` and translation `x₀`. -/
theorem schwarzL1Distance_le
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2)
    (s : Bool) (x₀ : EuclideanSpace ℝ (Fin n)) :
    schwarzL1Distance hΩ u ≤
      ∫ x, |(Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (W1p.value (u : W1p volume Ω 2)) x +
        (if s then (1 : ℝ) else -1) *
          (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
            (W1p.value (W1p0.schwarzSymmetrization hΩ (by norm_num) (by norm_num) u :
              W1p volume (symmetrizedBallOpens volume Ω) 2)) (x + x₀)| := by
  dsimp only [schwarzL1Distance]
  exact csInf_le ⟨0, fun _ ⟨_, hy⟩ ↦ hy ▸ integral_nonneg fun _ ↦ abs_nonneg _⟩ ⟨(s, x₀), rfl⟩

/-- The **translation-minimized `L¹` symmetrization distance** between `u` and `u*` on `ℝⁿ`:
`inf_{x₀ ∈ ℝⁿ} ∫ |u(x) - u*(x + x₀)| dx`. -/
@[expose] def schwarzL1DistanceNonneg
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2) : ℝ :=
  sInf (Set.range fun x₀ : EuclideanSpace ℝ (Fin n) ↦
    ∫ x, |(Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (W1p.value (u : W1p volume Ω 2)) x -
      (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
        (W1p.value (W1p0.schwarzSymmetrization hΩ (by norm_num) (by norm_num) u :
          W1p volume (symmetrizedBallOpens volume Ω) 2)) (x + x₀)|)

/-- `schwarzL1DistanceNonneg` is always nonnegative. -/
theorem schwarzL1DistanceNonneg_nonneg
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2) :
    0 ≤ schwarzL1DistanceNonneg hΩ u := by
  dsimp only [schwarzL1DistanceNonneg]
  exact Real.sInf_nonneg fun _ ⟨_, hy⟩ ↦ hy ▸ integral_nonneg fun _ ↦ abs_nonneg _

/-- Upper bound on `schwarzL1DistanceNonneg` by any concrete translation `x₀`. -/
theorem schwarzL1DistanceNonneg_le
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2) (x₀ : EuclideanSpace ℝ (Fin n)) :
    schwarzL1DistanceNonneg hΩ u ≤
      ∫ x, |(Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (W1p.value (u : W1p volume Ω 2)) x -
        (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
          (W1p.value (W1p0.schwarzSymmetrization hΩ (by norm_num) (by norm_num) u :
            W1p volume (symmetrizedBallOpens volume Ω) 2)) (x + x₀)| := by
  dsimp only [schwarzL1DistanceNonneg]
  exact csInf_le ⟨0, fun _ ⟨_, hy⟩ ↦ hy ▸ integral_nonneg fun _ ↦ abs_nonneg _⟩ ⟨x₀, rfl⟩

/-- Lower bound on `schwarzL1DistanceNonneg` from a uniform lower bound across translations `x₀`. -/
theorem le_schwarzL1DistanceNonneg
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2) {c : ℝ}
    (hc : ∀ x₀ : EuclideanSpace ℝ (Fin n),
      c ≤ ∫ x, |(Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (W1p.value (u : W1p volume Ω 2)) x -
        (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
          (W1p.value (W1p0.schwarzSymmetrization hΩ (by norm_num) (by norm_num) u :
            W1p volume (symmetrizedBallOpens volume Ω) 2)) (x + x₀)|) :
    c ≤ schwarzL1DistanceNonneg hΩ u := by
  dsimp only [schwarzL1DistanceNonneg]
  exact le_csInf (range_nonempty _) (forall_mem_range.2 hc)

/-- `schwarzL1Distance` is always at most `schwarzL1DistanceNonneg`. -/
theorem schwarzL1Distance_le_schwarzL1DistanceNonneg
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2) :
    schwarzL1Distance hΩ u ≤ schwarzL1DistanceNonneg hΩ u := by
  dsimp only [schwarzL1Distance, schwarzL1DistanceNonneg]
  refine le_csInf ⟨_, 0, rfl⟩ ?_
  rintro _ ⟨x₀, rfl⟩
  refine (csInf_le ⟨0, fun _ ⟨_, hy⟩ ↦ hy ▸ integral_nonneg fun _ ↦ abs_nonneg _⟩
    ⟨(false, x₀), ?_⟩)
  simp [sub_eq_add_neg]

/-- `schwarzL1DistanceNonneg` vanishes at `0`. -/
@[simp]
theorem schwarzL1DistanceNonneg_zero (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    schwarzL1DistanceNonneg hΩ (0 : W1p0 volume Ω 2) = 0 := by
  refine le_antisymm ?_ (schwarzL1DistanceNonneg_nonneg hΩ 0)
  refine (schwarzL1DistanceNonneg_le hΩ 0 0).trans_eq ?_
  rw [show W1p0.schwarzSymmetrization hΩ (by norm_num) (by norm_num) (0 : W1p0 volume Ω 2) = 0 from
    W1p0.schwarzSymmetrization_zero hΩ (by norm_num) (by norm_num)]
  refine integral_eq_zero_of_ae ?_
  have hval0 : W1p.value ((0 : W1p0 volume Ω 2) : W1p volume Ω 2) = 0 := by
    rw [Submodule.coe_zero, ← W1p.valueL_apply, map_zero]
  have hval0S : W1p.value ((0 : W1p0 volume (symmetrizedBallOpens volume Ω) 2) :
      W1p volume (symmetrizedBallOpens volume Ω) 2) = 0 := by
    rw [Submodule.coe_zero, ← W1p.valueL_apply, map_zero]
  have hx1 : ∀ᵐ x ∂volume, x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
      W1p.value ((0 : W1p0 volume Ω 2) : W1p volume Ω 2) x = 0 := by
    rw [hval0]; exact (ae_restrict_iff' Ω.isOpen.measurableSet).1 (Lp.coeFn_zero ℝ 2 _)
  have hx2 : ∀ᵐ x ∂volume,
      x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) →
      W1p.value ((0 : W1p0 volume (symmetrizedBallOpens volume Ω) 2) :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x = 0 := by
    rw [hval0S]
    exact (ae_restrict_iff' (symmetrizedBallOpens volume Ω).isOpen.measurableSet).1
      (Lp.coeFn_zero ℝ 2 _)
  filter_upwards [hx1, hx2] with x h1 h2
  have h1x : (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
      (W1p.value ((0 : W1p0 volume Ω 2) : W1p volume Ω 2)) x = 0 := by
    by_cases h1m : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · rw [indicator_of_mem h1m, h1 h1m]
    · rw [indicator_of_notMem h1m]
  have h2x : (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
      (W1p.value ((0 : W1p0 volume (symmetrizedBallOpens volume Ω) 2) :
        W1p volume (symmetrizedBallOpens volume Ω) 2)) x = 0 := by
    by_cases h2m : x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n)))
    · rw [indicator_of_mem h2m, h2 h2m]
    · rw [indicator_of_notMem h2m]
  rw [add_zero, h1x, h2x, sub_zero, abs_zero, Pi.zero_apply]

/-- `schwarzL1Distance` vanishes at `0`. -/
@[simp]
theorem schwarzL1Distance_zero (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    schwarzL1Distance hΩ (0 : W1p0 volume Ω 2) = 0 :=
  le_antisymm ((schwarzL1Distance_le_schwarzL1DistanceNonneg hΩ 0).trans_eq
    (schwarzL1DistanceNonneg_zero hΩ)) (schwarzL1Distance_nonneg hΩ 0)

private lemma integrable_indicator_value_w1p0
    {U : Opens (EuclideanSpace ℝ (Fin n))} (hU : IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    (v : W1p0 volume U 2) :
    Integrable ((U : Set (EuclideanSpace ℝ (Fin n))).indicator
      (W1p.value (v : W1p volume U 2))) volume := by
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  exact (integrable_indicator_iff U.isOpen.measurableSet).2
    ((Lp.memLp (W1p.value (v : W1p volume U 2))).integrable one_le_two)

private lemma schwarzL1Distance_eq_schwarzL1DistanceNonneg_aux
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2)
    (hu : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (u : W1p volume Ω 2))
    (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (hnn : 0 ≤ᵐ[volume.restrict (symmetrizedBall volume (Ω : Set (EuclideanSpace ℝ (Fin n))))]
      W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2)) :
    sInf (Set.range fun x₀ : EuclideanSpace ℝ (Fin n) ↦
        ∫ x, |(Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (W1p.value (u : W1p volume Ω 2)) x -
          (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
            (W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2)) (x + x₀)|) ≤
      sInf (Set.range fun p : Bool × EuclideanSpace ℝ (Fin n) ↦
        ∫ x, |(Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (W1p.value (u : W1p volume Ω 2)) x +
          (if p.1 then (1 : ℝ) else -1) *
            (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
              (W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2)) (x + p.2)|) := by
  have hu_int := integrable_indicator_value_w1p0 hΩ u
  have huS_int := integrable_indicator_value_w1p0 (isBounded_symmetrizedBallOpens volume hΩ) uStar
  have hu_nn : ∀ᵐ x ∂volume,
      0 ≤ (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (W1p.value (u : W1p volume Ω 2)) x := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hu] with x hx
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · rw [indicator_of_mem hxΩ]; exact hx hxΩ
    · rw [indicator_of_notMem hxΩ]
  have huS_nn0 : ∀ᵐ x ∂volume,
      0 ≤ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
        (W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2)) x := by
    rw [← coe_symmetrizedBallOpens] at hnn
    filter_upwards [(ae_restrict_iff'
      (symmetrizedBallOpens volume Ω).isOpen.measurableSet).1 hnn] with x hx
    by_cases hxΩ : x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n)))
    · rw [indicator_of_mem hxΩ]; exact hx hxΩ
    · rw [indicator_of_notMem hxΩ]
  refine le_csInf ⟨_, (false, 0), rfl⟩ ?_
  rintro _ ⟨⟨b, x₀⟩, rfl⟩
  have hle_pt : sInf (Set.range fun x₀ : EuclideanSpace ℝ (Fin n) ↦
      ∫ x, |(Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (W1p.value (u : W1p volume Ω 2)) x -
        (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
          (W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2)) (x + x₀)|) ≤
      ∫ x, |(Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (W1p.value (u : W1p volume Ω 2)) x -
        (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
          (W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2)) (x + x₀)| :=
    csInf_le ⟨0, fun _ ⟨_, hy⟩ ↦ hy ▸ integral_nonneg fun _ ↦ abs_nonneg _⟩ ⟨x₀, rfl⟩
  cases b
  · exact hle_pt.trans_eq (by simp [sub_eq_add_neg])
  · have huS_shift_int := huS_int.comp_add_right x₀
    have huS_shift_nn : ∀ᵐ x ∂volume,
        0 ≤ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
          (W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2)) (x + x₀) :=
      (measurePreserving_add_right volume x₀).quasiMeasurePreserving.ae huS_nn0
    have hle_ae : (fun x ↦ |(Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
          (W1p.value (u : W1p volume Ω 2)) x -
          (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
            (W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2)) (x + x₀)|) ≤ᵐ[volume]
        fun x ↦ |(Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
          (W1p.value (u : W1p volume Ω 2)) x +
          (if true then (1 : ℝ) else -1) *
            (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
              (W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2)) (x + x₀)| := by
      filter_upwards [hu_nn, huS_shift_nn] with x h1 h2
      simp only [ite_true, one_mul]
      rw [abs_of_nonneg (add_nonneg h1 h2)]
      exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    refine hle_pt.trans (integral_mono_ae (hu_int.sub huS_shift_int).abs ?_ hle_ae)
    convert (hu_int.add huS_shift_int).abs using 1
    ext x; simp

/-- For almost-everywhere nonnegative `u ∈ W^{1,2}_0(Ω)`, `schwarzL1Distance` coincides with
`schwarzL1DistanceNonneg`. -/
theorem schwarzL1Distance_eq_schwarzL1DistanceNonneg_of_nonneg
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {u : W1p0 volume Ω 2}
    (hu : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (u : W1p volume Ω 2)) :
    schwarzL1Distance hΩ u = schwarzL1DistanceNonneg hΩ u := by
  refine le_antisymm (schwarzL1Distance_le_schwarzL1DistanceNonneg hΩ u) ?_
  dsimp only [schwarzL1Distance, schwarzL1DistanceNonneg]
  exact schwarzL1Distance_eq_schwarzL1DistanceNonneg_aux hΩ u hu _
    (W1p0.schwarzSymmetrization_nonneg_ae hΩ (by norm_num) (by norm_num) u)

end QuantitativeAPIs

/-! ### 2. Canonical Statements: Brothers–Ziemer Rigidity and Quantitative Pólya–Szegő -/

section CanonicalStatements

/-- **Brothers–Ziemer (1988) equality characterization in the Pólya–Szegő inequality**: for
`n : ℕ` and `1 < p < ∞`, if a nonnegative `u ∈ W^{1,p}_0(Ω)` (not a.e. zero) attains equality in
the Pólya–Szegő inequality and its Schwarz symmetrization `u*` has no flat region inside
`{0 < u* < essSup u}` (compared in `ℝ≥0∞`), then `Ω` is a translate of `Ω*` up to a null set and
`u(x) = u*(x + x₀)` almost everywhere on `ℝⁿ`. -/
@[expose] def BrothersZiemerStatement (n : ℕ) (p : ℝ≥0∞) (hp1 : 1 < p) (hp_top : p ≠ ∞) : Prop :=
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  ∀ (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω p),
    0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] W1p.value (u : W1p volume Ω p) →
    0 < volume {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
      0 < W1p.value (u : W1p volume Ω p) x} →
    volume {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x = 0 ∧
      0 < W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x ∧
      ENNReal.ofReal (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p) x) <
        essSup (fun y ↦ ENNReal.ofReal (W1p.value (u : W1p volume Ω p) y))
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} = 0 →
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal =
      ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal →
    ∃ x₀ : EuclideanSpace ℝ (Fin n),
      volume (symmDiff (Ω : Set (EuclideanSpace ℝ (Fin n)))
        ((-x₀) +ᵥ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))))) = 0 ∧
      ∀ᵐ x ∂volume,
        (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (W1p.value (u : W1p volume Ω p)) x =
        (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
          (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
            W1p volume (symmetrizedBallOpens volume Ω) p)) (x + x₀)

/-- Characterization of `BrothersZiemerStatement`. -/
theorem brothersZiemerStatement_iff (n : ℕ) (p : ℝ≥0∞) (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    BrothersZiemerStatement n p hp1 hp_top ↔
      (have : Fact (1 ≤ p) := ⟨hp1.le⟩
      ∀ (Ω : Opens (EuclideanSpace ℝ (Fin n)))
        (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p),
        0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
          W1p.value (u : W1p volume Ω p) →
        0 < volume {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          0 < W1p.value (u : W1p volume Ω p) x} →
        volume {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
          W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
            W1p volume (symmetrizedBallOpens volume Ω) p) x = 0 ∧
          0 < W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
            W1p volume (symmetrizedBallOpens volume Ω) p) x ∧
          ENNReal.ofReal (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
            W1p volume (symmetrizedBallOpens volume Ω) p) x) <
            essSup (fun y ↦ ENNReal.ofReal (W1p.value (u : W1p volume Ω p) y))
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} = 0 →
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal =
          ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
              W1p volume (symmetrizedBallOpens volume Ω) p) x‖ ^ p.toReal →
        ∃ x₀ : EuclideanSpace ℝ (Fin n),
          volume (symmDiff (Ω : Set (EuclideanSpace ℝ (Fin n)))
            ((-x₀) +ᵥ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))))) = 0 ∧
          ∀ᵐ x ∂volume,
            (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (W1p.value (u : W1p volume Ω p)) x =
            (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
              (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
                W1p volume (symmetrizedBallOpens volume Ω) p)) (x + x₀)) := Iff.rfl

/-- **Cianchi–Esposito–Fusco–Trombetti (2008) quantitative Pólya–Szegő inequality** in dimension
`n` for `p = 2`: there exist `r, s, C > 0` depending only on `n` such that for every bounded open
`Ω ⊆ ℝⁿ` and `u ∈ W^{1,2}_0(Ω)` with nonzero support and positive symmetrized Dirichlet energy,
the scale-invariant `L¹` symmetrization distance is controlled by
`C * (flatGradientRatio hΩ u (polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) ^ r) +`
`  polyaSzegoDeficit hΩ u (by norm_num) (by norm_num)) ^ s`. -/
@[expose] def QuantitativePolyaSzegoStatement (n : ℕ) : Prop :=
  ∃ r s C : ℝ, 0 < r ∧ 0 < s ∧ 0 < C ∧
    ∀ (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (u : W1p0 volume Ω 2),
      0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        W1p.value (u : W1p volume Ω 2) x ≠ 0} →
      0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ (by norm_num) (by norm_num) u :
          W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2 →
      schwarzL1Distance hΩ u /
        (volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
            W1p.value (u : W1p volume Ω 2) x ≠ 0} ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) *
          Real.sqrt (∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ (by norm_num) (by norm_num) u :
              W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2)) ≤
        C * (flatGradientRatio hΩ u
              (polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) ^ r) +
            polyaSzegoDeficit hΩ u (by norm_num) (by norm_num)) ^ s

/-- Characterization of `QuantitativePolyaSzegoStatement`. -/
theorem quantitativePolyaSzegoStatement_iff (n : ℕ) :
    QuantitativePolyaSzegoStatement n ↔
      (∃ r s C : ℝ, 0 < r ∧ 0 < s ∧ 0 < C ∧
        ∀ (Ω : Opens (EuclideanSpace ℝ (Fin n)))
          (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2),
          0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
            W1p.value (u : W1p volume Ω 2) x ≠ 0} →
          0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ (by norm_num) (by norm_num) u :
              W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2 →
          schwarzL1Distance hΩ u /
            (volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
                W1p.value (u : W1p volume Ω 2) x ≠ 0} ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) *
              Real.sqrt (∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
                ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ (by norm_num) (by norm_num) u :
                  W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2)) ≤
            C * (flatGradientRatio hΩ u
                  (polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) ^ r) +
                polyaSzegoDeficit hΩ u (by norm_num) (by norm_num)) ^ s) := Iff.rfl

end CanonicalStatements

/-! ### 3. Radial Invariance and Concrete Examples -/

section RadialSymmetrizationInvariance

/-- The symmetrized open ball of a centered Euclidean ball `PDE.ballOpen 0 R` is itself. -/
theorem symmetrizedBallOpens_ballOpen_zero {n : ℕ} (R : ℝ) :
    symmetrizedBallOpens volume (PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R) =
      PDE.ballOpen 0 R := by
  refine SetLike.coe_injective ?_
  rw [coe_symmetrizedBallOpens, PDE.coe_ballOpen]
  exact symmetrizedBall_eq_ball_of_measure_ball_eq volume rfl

private lemma volume_ball_lt_volume_ball {n : ℕ} (hn : 0 < n) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) :
    volume (ball (0 : EuclideanSpace ℝ (Fin n)) r₁) <
      volume (ball (0 : EuclideanSpace ℝ (Fin n)) r₂) := by
  have hr₂ : 0 < r₂ := hr₁.trans_lt hr
  rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
  · rw [ball_zero, measure_empty]; exact measure_ball_pos volume 0 hr₂
  · rw [Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin n))) 0 hr₁_pos,
      Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin n))) 0 hr₂,
      finrank_euclideanSpace_fin]
    refine ENNReal.mul_lt_mul_left
      (measure_ball_pos (volume : Measure (EuclideanSpace ℝ (Fin n))) 0 one_pos).ne'
      measure_ball_lt_top.ne ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (pow_pos hr₂ n)]
    exact pow_lt_pow_left₀ hr hr₁ (Nat.ne_of_gt hn)

private lemma symmDecreasingRearr_radial_eq {n : ℕ} (hn : 0 < n) {R : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 R)) (hf_nn : ∀ r ∈ Icc 0 R, 0 ≤ f r)
    (hf_anti : AntitoneOn f (Icc 0 R)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R) :
    (symmDecreasingRearr volume (ball (0 : EuclideanSpace ℝ (Fin n)) R)
      (fun y ↦ ENNReal.ofReal |f ‖y‖|)) x = ENNReal.ofReal (f ‖x‖) := by
  have hx_mem : ‖x‖ ∈ Icc 0 R := ⟨norm_nonneg x, (mem_ball_zero_iff.1 hx).le⟩
  refine eq_of_forall_lt_iff fun t ↦ ?_
  rw [lt_symmDecreasingRearr_iff]
  constructor
  · intro hlt
    by_contra hle; rw [not_lt] at hle
    have hsub : {y : EuclideanSpace ℝ (Fin n) | t < ENNReal.ofReal |f ‖y‖|} ∩ ball 0 R ⊆
        ball (0 : EuclideanSpace ℝ (Fin n)) ‖x‖ := fun y ⟨hty, hyR⟩ ↦ by
      have hy_mem : ‖y‖ ∈ Icc 0 R := ⟨norm_nonneg y, (mem_ball_zero_iff.1 hyR).le⟩
      have hlt_ofReal : ENNReal.ofReal (f ‖x‖) < ENNReal.ofReal |f ‖y‖| := hle.trans_lt hty
      have hlt_f : f ‖x‖ < f ‖y‖ := by
        rw [abs_of_nonneg (hf_nn _ hy_mem)] at hlt_ofReal
        by_contra hle'; rw [not_lt] at hle'
        exact hlt_ofReal.not_ge (ENNReal.ofReal_le_ofReal hle')
      by_contra hnot; rw [mem_ball_zero_iff, not_lt] at hnot
      exact hlt_f.not_ge (hf_anti hx_mem hy_mem hnot)
    exact hlt.not_ge (measure_mono hsub)
  · intro hlt
    have ht_fin : t ≠ ∞ := ne_top_of_lt (hlt.trans ENNReal.ofReal_lt_top)
    have ht_lt : t.toReal < f ‖x‖ := by
      by_contra hle; rw [not_lt] at hle
      exact hlt.not_ge ((ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.ofReal_toReal ht_fin))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1 (hf_cont ‖x‖ hx_mem)
      ((f ‖x‖ - t.toReal) / 2) (by linarith)
    have hx_lt_R : ‖x‖ < R := mem_ball_zero_iff.1 hx
    let r' : ℝ := min ((‖x‖ + R) / 2) (‖x‖ + δ / 2)
    have hxr' : ‖x‖ < r' := lt_min (by linarith) (by linarith)
    have hr'R : r' < R := (min_le_left _ _).trans_lt (by linarith)
    have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) r' ⊆
        {y : EuclideanSpace ℝ (Fin n) | t < ENNReal.ofReal |f ‖y‖|} ∩ ball 0 R := by
      intro y hy
      have hy_r' : ‖y‖ < r' := mem_ball_zero_iff.1 hy
      have hyR : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R :=
        mem_ball_zero_iff.2 (hy_r'.trans hr'R)
      have hy_mem : ‖y‖ ∈ Icc 0 R := ⟨norm_nonneg y, (mem_ball_zero_iff.1 hyR).le⟩
      refine ⟨?_, hyR⟩
      rw [mem_ofPred_eq, abs_of_nonneg (hf_nn _ hy_mem)]
      by_cases hyx : ‖y‖ ≤ ‖x‖
      · exact hlt.trans_le (ENNReal.ofReal_le_ofReal (hf_anti hy_mem hx_mem hyx))
      · push Not at hyx
        have hdist : dist ‖y‖ ‖x‖ < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 hyx)]
          linarith [hy_r'.trans_le (min_le_right _ _)]
        have hf_diff := hδ hy_mem hdist
        rw [Real.dist_eq, abs_lt] at hf_diff
        have ht_fy : t.toReal < f ‖y‖ := by linarith
        rw [← ENNReal.ofReal_toReal ht_fin,
          ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg ht_fy)]
        exact ht_fy
    exact (volume_ball_lt_volume_ball hn (norm_nonneg x) hxr').trans_le (measure_mono hsub)

private lemma hasWeakFDerivOn_cast_opens {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure E} {Ω₁ Ω₂ : Opens E} (h : Ω₁ = Ω₂)
    {f : E → ℝ} {D : E → E →L[ℝ] ℝ} (hf : HasWeakFDerivOn μ Ω₁ f D) :
    HasWeakFDerivOn μ Ω₂ f D := by subst h; exact hf

private lemma eventuallyEq_of_measure_eq' {α β : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} (hμ : μ₁ = μ₂) {f g : α → β} (h : f =ᵐ[μ₂] g) : f =ᵐ[μ₁] g := hμ ▸ h

private lemma eventuallyLE_of_measure_eq' {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} (hμ : μ₁ = μ₂) {f g : α → ℝ} (h : f ≤ᵐ[μ₂] g) : f ≤ᵐ[μ₁] g := hμ ▸ h

private lemma setIntegral_congr_set_ae' {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {s t : Set E} (hst : s = t) {f g : E → ℝ} (hfg : f =ᵐ[μ.restrict t] g) :
    ∫ x in s, f x ∂μ = ∫ x in t, g x ∂μ := by subst hst; exact integral_congr_ae hfg

private lemma essSup_congr_measure' {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} (hμ : μ₁ = μ₂) (f : α → ℝ≥0∞) : essSup f μ₁ = essSup f μ₂ := hμ ▸ rfl

private lemma gradient_ae_eq_of_value_ae_eq_ballOpen {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p0 volume (PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R) p)
    (uStar : W1p0 volume
      (symmetrizedBallOpens volume (PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R)) p)
    (hΩeq : symmetrizedBallOpens volume (PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R) =
      PDE.ballOpen 0 R)
    (hres : volume.restrict (PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R :
        Set (EuclideanSpace ℝ (Fin n))) =
      volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hval_eq_Ω :
      W1p.value (uStar : W1p volume
          (symmetrizedBallOpens volume (PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R)) p)
        =ᵐ[volume.restrict (PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R :
          Set (EuclideanSpace ℝ (Fin n)))]
      W1p.value (u : W1p volume (PDE.ballOpen 0 R) p)) :
    W1p.gradient (uStar : W1p volume
        (symmetrizedBallOpens volume (PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R)) p)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)]
      W1p.gradient (u : W1p volume (PDE.ballOpen 0 R) p) := by
  have hw1 := hasWeakFDerivOn_cast_opens hΩeq
    (W1p.hasWeakFDerivOn (uStar : W1p volume
      (symmetrizedBallOpens volume (PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R)) p))
  have hw2 := (W1p.hasWeakFDerivOn (u : W1p volume
    (PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R) p)).congr_ae hval_eq_Ω.symm
  have hderiv :
      (fun x ↦ innerSL ℝ (W1p.gradient (uStar : W1p volume
        (symmetrizedBallOpens volume (PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R)) p) x))
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)]
      fun x ↦ innerSL ℝ (W1p.gradient (u : W1p volume (PDE.ballOpen 0 R) p) x) :=
    eventuallyEq_of_measure_eq' hres.symm (hw1.ae_eq hw2)
  filter_upwards [hderiv] with x hx
  exact innerSL_inj.mp hx

/-- A radial continuous nonnegative nonincreasing `W^{1,p}_0(B(0, R))` function agrees almost
everywhere (both in value and in weak gradient) with its Schwarz symmetrization on `B(0, R)`. -/
theorem schwarzSymmetrization_ballOpen_of_radial_antitone {n : ℕ} (hn : 0 < n) {R : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 volume (PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R) p)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 R)) (hf_nn : ∀ r ∈ Icc 0 R, 0 ≤ f r)
    (hf_anti : AntitoneOn f (Icc 0 R))
    (hu : W1p.value (u : W1p volume (PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R) p)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)] fun x ↦ f ‖x‖) :
    (W1p.value (W1p0.schwarzSymmetrization
        (PDE.isBounded_ballOpen (0 : EuclideanSpace ℝ (Fin n)) R) hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume (PDE.ballOpen 0 R)) p)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)]
      W1p.value (u : W1p volume (PDE.ballOpen 0 R) p)) ∧
    (W1p.gradient (W1p0.schwarzSymmetrization
        (PDE.isBounded_ballOpen (0 : EuclideanSpace ℝ (Fin n)) R) hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume (PDE.ballOpen 0 R)) p)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)]
      W1p.gradient (u : W1p volume (PDE.ballOpen 0 R) p)) := by
  have hΩset : (PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R : Set (EuclideanSpace ℝ (Fin n))) =
      ball 0 R := PDE.coe_ballOpen 0 R
  have hΩeq : symmetrizedBallOpens volume (PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R) =
      PDE.ballOpen 0 R := symmetrizedBallOpens_ballOpen_zero R
  have hset : symmetrizedBall volume
      (PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R : Set (EuclideanSpace ℝ (Fin n))) =
      ball (0 : EuclideanSpace ℝ (Fin n)) R := by
    rw [← coe_symmetrizedBallOpens, hΩeq, hΩset]
  set uStar := W1p0.schwarzSymmetrization
    (PDE.isBounded_ballOpen (0 : EuclideanSpace ℝ (Fin n)) R) hp1 hp_top u
  have hval_uStar :
      W1p.value (uStar :
        W1p volume (symmetrizedBallOpens volume (PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R)) p)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)] fun x ↦ f ‖x‖ := by
    have hae := W1p0.schwarzSymmetrization_value_ae
      (PDE.isBounded_ballOpen (0 : EuclideanSpace ℝ (Fin n)) R) hp1 hp_top u
    change W1p.value (uStar :
        W1p volume (symmetrizedBallOpens volume (PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R)) p)
      =ᵐ[volume.restrict (symmetrizedBall volume
        (PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R : Set (EuclideanSpace ℝ (Fin n))))] _
      at hae
    rw [hset] at hae
    have hcongr_inner : symmDecreasingRearr volume (ball (0 : EuclideanSpace ℝ (Fin n)) R)
        (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume (PDE.ballOpen 0 R) p) y|) =
        symmDecreasingRearr volume (ball (0 : EuclideanSpace ℝ (Fin n)) R)
          (fun y ↦ ENNReal.ofReal |f ‖y‖|) :=
      symmDecreasingRearr_congr_ae_restrict volume measurableSet_ball.nullMeasurableSet
        (hu.mono fun y hy ↦ by simp [hy])
    have hcongr : symmDecreasingRearr volume
        (PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R : Set (EuclideanSpace ℝ (Fin n)))
        (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume (PDE.ballOpen 0 R) p) y|) =
        symmDecreasingRearr volume (ball (0 : EuclideanSpace ℝ (Fin n)) R)
          (fun y ↦ ENNReal.ofReal |f ‖y‖|) :=
      (congrArg (fun s ↦ symmDecreasingRearr volume s
        (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume (PDE.ballOpen 0 R) p) y|))
          hΩset).trans hcongr_inner
    rw [hcongr] at hae
    filter_upwards [hae, ae_restrict_mem measurableSet_ball] with x hx hxb
    rw [hx, symmDecreasingRearr_radial_eq hn hf_cont hf_nn hf_anti hxb,
      ENNReal.toReal_ofReal (hf_nn _ ⟨norm_nonneg x, (mem_ball_zero_iff.1 hxb).le⟩)]
  have hval_eq := hval_uStar.trans hu.symm
  have hres : volume.restrict
      (PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R : Set (EuclideanSpace ℝ (Fin n))) =
      volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R) := by rw [hΩset]
  exact ⟨hval_eq, gradient_ae_eq_of_value_ae_eq_ballOpen u uStar hΩeq hres
    (eventuallyEq_of_measure_eq' hres hval_eq)⟩

end RadialSymmetrizationInvariance

section RadialExamples

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

private lemma schwarzSymmetrization_eq_canonical
    {hΩ₁ hΩ₂ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {f : Fact ((1 : ℝ≥0∞) ≤ 2)} {p₁ : (1 : ℝ≥0∞) < 2} {q₁ : (2 : ℝ≥0∞) ≠ ∞}
    (u : W1p0 volume Ω 2) :
    @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
      volume _ Ω 2 f hΩ₁ p₁ q₁ u =
      W1p0.schwarzSymmetrization hΩ₂ (by norm_num) (by norm_num) u := by
  rw [Subsingleton.elim hΩ₁ hΩ₂, Subsingleton.elim f ⟨(by norm_num : (1 : ℝ≥0∞) < 2).le⟩,
    Subsingleton.elim p₁ (by norm_num), Subsingleton.elim q₁ (by norm_num)]

private lemma schwarzL1DistanceNonneg_eq_zero_of_ae_eq
    {n : ℕ} {B : Opens (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hB : IsBounded (B : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume B 2)
    (hB_set : (B : Set (EuclideanSpace ℝ (Fin n))) = ball 0 R)
    (hset_eq : (symmetrizedBallOpens volume B : Set (EuclideanSpace ℝ (Fin n))) = ball 0 R)
    (hval_eq : W1p.value (W1p0.schwarzSymmetrization hB (by norm_num) (by norm_num) u :
        W1p volume (symmetrizedBallOpens volume B) 2)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)] W1p.value (u : W1p volume B 2)) :
    schwarzL1DistanceNonneg hB u = 0 := by
  refine le_antisymm ?_ (schwarzL1DistanceNonneg_nonneg hB u)
  refine (schwarzL1DistanceNonneg_le hB u 0).trans_eq (integral_eq_zero_of_ae ?_)
  have hval_ae : ∀ᵐ x ∂volume, x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R →
      W1p.value (u : W1p volume B 2) x =
        W1p.value (W1p0.schwarzSymmetrization hB (by norm_num) (by norm_num) u :
          W1p volume (symmetrizedBallOpens volume B) 2) x :=
    (ae_restrict_iff' measurableSet_ball).1 hval_eq.symm
  filter_upwards [hval_ae] with x hx
  rw [add_zero]
  by_cases hxb : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
  · rw [indicator_of_mem (hB_set.symm ▸ hxb), indicator_of_mem (hset_eq.symm ▸ hxb), hx hxb,
      sub_self, abs_zero, Pi.zero_apply]
  · have h1m : x ∉ (B : Set (EuclideanSpace ℝ (Fin n))) := fun h ↦ hxb (hB_set ▸ h)
    have h2m : x ∉ (symmetrizedBallOpens volume B : Set (EuclideanSpace ℝ (Fin n))) :=
      fun h ↦ hxb (hset_eq ▸ h)
    rw [indicator_of_notMem h1m, indicator_of_notMem h2m, sub_self, abs_zero, Pi.zero_apply]

private lemma polyaSzegoDeficit_eq_zero_of_ball_grad_ae_eq
    {n : ℕ} {B : Opens (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hB : IsBounded (B : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume B 2)
    (hB_set : (B : Set (EuclideanSpace ℝ (Fin n))) = ball 0 R)
    (hset_eq : (symmetrizedBallOpens volume B : Set (EuclideanSpace ℝ (Fin n))) = ball 0 R)
    (hgrad_eq : W1p.gradient (W1p0.schwarzSymmetrization hB (by norm_num) (by norm_num) u :
        W1p volume (symmetrizedBallOpens volume B) 2)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)]
      W1p.gradient (u : W1p volume B 2)) :
    polyaSzegoDeficit hB u (by norm_num) (by norm_num) = 0 := by
  refine polyaSzegoDeficit_eq_zero_of_energy_eq hB u (by norm_num) (by norm_num) ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have h1 : ∫ x in (symmetrizedBallOpens volume B : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (W1p0.schwarzSymmetrization hB (by norm_num) (by norm_num) u :
          W1p volume (symmetrizedBallOpens volume B) 2) x‖ ^ 2 =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖W1p.gradient (W1p0.schwarzSymmetrization hB (by norm_num) (by norm_num) u :
          W1p volume (symmetrizedBallOpens volume B) 2) x‖ ^ 2 :=
    setIntegral_congr_set_ae' hset_eq (.of_eq rfl)
  have h2 : ∫ x in (B : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (u : W1p volume B 2) x‖ ^ 2 =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖W1p.gradient (W1p0.schwarzSymmetrization hB (by norm_num) (by norm_num) u :
          W1p volume (symmetrizedBallOpens volume B) 2) x‖ ^ 2 :=
    setIntegral_congr_set_ae' hB_set (hgrad_eq.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  exact h1.trans h2.symm

private lemma torsionStress_unitDisk_flatGradientRatio_le
    (B : Opens (EuclideanSpace ℝ (Fin 2)))
    (hB : IsBounded (B : Set (EuclideanSpace ℝ (Fin 2)))) (u : W1p0 volume B 2)
    (hB_set : (B : Set (EuclideanSpace ℝ (Fin 2))) = ball 0 1)
    (hset_eq : (symmetrizedBallOpens volume B : Set (EuclideanSpace ℝ (Fin 2))) = ball 0 1)
    (hu_val : W1p.value (u : W1p volume B 2)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)] fun x ↦ (1 - ‖x‖ ^ 2) / 4)
    (hu_grad : W1p.gradient (u : W1p volume B 2)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)] fun x ↦ -(1 / 2 : ℝ) • x)
    (hgrad_eq : W1p.gradient (W1p0.schwarzSymmetrization hB (by norm_num) (by norm_num) u :
        W1p volume (symmetrizedBallOpens volume B) 2)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)] W1p.gradient (u : W1p volume B 2))
    {δ : ℝ} (hδ : 0 < δ) : flatGradientRatio hB u δ ≤ 4 * δ ^ 2 := by
  let uStar := W1p0.schwarzSymmetrization hB (by norm_num) (by norm_num) u
  have hD_eq : volume.real {x ∈ (B : Set (EuclideanSpace ℝ (Fin 2))) |
      W1p.value (u : W1p volume B 2) x ≠ 0} =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    refine measureReal_congr (ae_eq_set.2 ⟨?_, ?_⟩)
    · have hsub : {x | x ∈ (B : Set (EuclideanSpace ℝ (Fin 2))) ∧
          W1p.value (u : W1p volume B 2) x ≠ 0} \ ball 0 1 = ∅ :=
        sdiff_eq_empty.2 fun _ hx ↦ hB_set ▸ hx.1
      rw [hsub, measure_empty]
    · rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hu_val] with x hx hmem
      have hnorm : ‖x‖ ^ 2 < 1 := by
        have := mem_ball_zero_iff.1 hmem.1; nlinarith [norm_nonneg x]
      exact hmem.2 ⟨hB_set ▸ hmem.1, by rw [hx hmem.1]; linarith⟩
  have hnum_le : volume.real
      {x ∈ (symmetrizedBallOpens volume B : Set (EuclideanSpace ℝ (Fin 2))) |
        ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume B) 2) x‖ < δ ∧
        0 < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume B) 2) x ∧
        ENNReal.ofReal (W1p.value (uStar : W1p volume (symmetrizedBallOpens volume B) 2) x) <
          essSup (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume B 2) y|)
            (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2))))} ≤
      volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * δ)) := by
    have hgrad_uStar := (ae_restrict_iff' measurableSet_ball).1 (hgrad_eq.trans hu_grad)
    have hsub_ae : {x ∈ (symmetrizedBallOpens volume B : Set (EuclideanSpace ℝ (Fin 2))) |
        ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume B) 2) x‖ < δ ∧
        0 < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume B) 2) x ∧
        ENNReal.ofReal (W1p.value (uStar : W1p volume (symmetrizedBallOpens volume B) 2) x) <
          essSup (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume B 2) y|)
            (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2))))} ≤ᵐ[volume]
        ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * δ) := by
      filter_upwards [hgrad_uStar] with x hx hmem
      have hlt := hmem.2.1
      rw [hx (hset_eq ▸ hmem.1), neg_smul, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)] at hlt
      rw [mem_ball_zero_iff]; linarith
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono_ae hsub_ae)
  have hball_vol : volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * δ)) =
      4 * δ ^ 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [measureReal_def,
      Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin 2))) 0 (by positivity),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      finrank_euclideanSpace_fin, ← measureReal_def]
    ring
  have hb1_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) one_pos).ne'
      measure_ball_lt_top.ne
  dsimp only [flatGradientRatio]
  rw [hD_eq]
  exact (div_le_div_of_nonneg_right hnum_le hb1_pos.le).trans_eq
    (by rw [hball_vol, mul_div_cancel_right₀ _ hb1_pos.ne'])

private lemma torsionStress_unitDisk_polyaSzego_of_uStar
    (B : Opens (EuclideanSpace ℝ (Fin 2)))
    (hB : IsBounded (B : Set (EuclideanSpace ℝ (Fin 2)))) (u : W1p0 volume B 2)
    (hB_set : (B : Set (EuclideanSpace ℝ (Fin 2))) = ball 0 1)
    (hΩeq : symmetrizedBallOpens volume B = B)
    (hu_ne : u ≠ 0)
    (hu_nn : 0 ≤ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))]
      W1p.value (u : W1p volume B 2))
    (hu_val : W1p.value (u : W1p volume B 2)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)] fun x ↦ (1 - ‖x‖ ^ 2) / 4)
    (hu_grad : W1p.gradient (u : W1p volume B 2)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)] fun x ↦ -(1 / 2 : ℝ) • x)
    (hval_eq : W1p.value (W1p0.schwarzSymmetrization hB (by norm_num) (by norm_num) u :
        W1p volume (symmetrizedBallOpens volume B) 2)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)] W1p.value (u : W1p volume B 2))
    (hgrad_eq : W1p.gradient (W1p0.schwarzSymmetrization hB (by norm_num) (by norm_num) u :
        W1p volume (symmetrizedBallOpens volume B) 2)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)]
      W1p.gradient (u : W1p volume B 2)) :
    u ≠ 0 ∧
    (0 ≤ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))]
      W1p.value (u : W1p volume B 2)) ∧
    (W1p.value (W1p0.schwarzSymmetrization hB (by norm_num) (by norm_num) u :
        W1p volume (symmetrizedBallOpens volume B) 2)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)] W1p.value (u : W1p volume B 2)) ∧
    polyaSzegoDeficit hB u (by norm_num) (by norm_num) = 0 ∧
    schwarzL1DistanceNonneg hB u = 0 ∧
    (∀ δ : ℝ, 0 < δ → flatGradientRatio hB u δ ≤ 4 * δ ^ 2) := by
  have hset_eq : (symmetrizedBallOpens volume B : Set (EuclideanSpace ℝ (Fin 2))) = ball 0 1 := by
    rw [hΩeq, hB_set]
  exact ⟨hu_ne, hu_nn, hval_eq,
    polyaSzegoDeficit_eq_zero_of_ball_grad_ae_eq hB u hB_set hset_eq hgrad_eq,
    schwarzL1DistanceNonneg_eq_zero_of_ae_eq hB u hB_set hset_eq hval_eq,
    fun _ hδ ↦ torsionStress_unitDisk_flatGradientRatio_le B hB u hB_set hset_eq
      hu_val hu_grad hgrad_eq hδ⟩

/-- **Planar unit-disk torsion stress example**: on `Ω = B(0, 1) ⊆ ℝ²`, the weak torsion stress
function `u = torsionStressFunction hΩ` is nonzero, nonnegative a.e., agrees with its Schwarz
symmetrization a.e., satisfies `polyaSzegoDeficit = 0` and `schwarzL1DistanceNonneg = 0` (hence
`schwarzL1Distance = 0`), and obeys `flatGradientRatio hΩ u δ ≤ 4 * δ ^ 2` for every `δ > 0`. -/
theorem torsionStress_unitDisk_polyaSzego :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := PDE.ballOpen 0 1
    let hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) := PDE.isBounded_ballOpen 0 1
    let u : W1p0 volume Ω 2 := PDE.torsionStressFunction hΩ
    u ≠ 0 ∧
    (0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      W1p.value (u : W1p volume Ω 2)) ∧
    (W1p.value (W1p0.schwarzSymmetrization hΩ (by norm_num) (by norm_num) u :
        W1p volume (symmetrizedBallOpens volume Ω) 2)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)] W1p.value (u : W1p volume Ω 2)) ∧
    polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) = 0 ∧
    schwarzL1DistanceNonneg hΩ u = 0 ∧
    (∀ δ : ℝ, 0 < δ → flatGradientRatio hΩ u δ ≤ 4 * δ ^ 2) := by
  intro Ω hΩ u
  let f : ℝ → ℝ := fun r ↦ (1 - r ^ 2) / 4
  have hf_cont : ContinuousOn f (Icc 0 1) :=
    ((continuous_const.sub (continuous_pow 2)).div_const 4).continuousOn
  have hf_nn : ∀ r ∈ Icc 0 1, 0 ≤ f r := fun r hr ↦ by
    dsimp only [f]
    have : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
    linarith
  have hf_anti : AntitoneOn f (Icc 0 1) := fun r₁ hr₁ r₂ hr₂ hle ↦ by
    dsimp only [f]; nlinarith [hr₁.1, hr₂.1]
  have hu_val : W1p.value (u : W1p volume Ω 2)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)] fun x ↦ f ‖x‖ := by
    filter_upwards [PDE.value_torsionStressFunction_ball_ae (d := 2) (0 : EuclideanSpace ℝ (Fin 2))
      zero_lt_one] with x hx
    dsimp only [f]; rw [hx, sub_zero, one_pow]; norm_num
  have hu_grad : W1p.gradient (u : W1p volume Ω 2)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)] fun x ↦ -(1 / 2 : ℝ) • x := by
    filter_upwards [PDE.gradient_torsionStressFunction_ball_ae (d := 2)
      (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one] with x hx
    simpa [sub_zero] using hx
  obtain ⟨hval_eq, hgrad_eq⟩ := schwarzSymmetrization_ballOpen_of_radial_antitone
    (by decide : 0 < 2) (by norm_num : (1 : ℝ≥0∞) < 2) (by decide : (2 : ℝ≥0∞) ≠ ∞)
    u hf_cont hf_nn hf_anti hu_val
  rw [schwarzSymmetrization_eq_canonical (hΩ₂ := hΩ) u] at hval_eq hgrad_eq
  exact torsionStress_unitDisk_polyaSzego_of_uStar Ω hΩ u (PDE.coe_ballOpen 0 1)
    (symmetrizedBallOpens_ballOpen_zero 1)
    (PDE.torsionStressFunction_ne_zero hΩ
      ((PDE.coe_ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 1).symm ▸ nonempty_ball.2 zero_lt_one))
    (PDE.value_torsionStressFunction_ae_nonneg hΩ) hu_val hu_grad hval_eq hgrad_eq

private def radialPlateauFn (r : ℝ) : ℝ :=
  if r ≤ 1 / 2 then 1 - r else if r ≤ 3 / 2 then 1 / 2 else 2 - r

private lemma radialPlateauFn_eq (r : ℝ) :
    radialPlateauFn r = max (1 / 2 : ℝ) (1 - r) + min (0 : ℝ) (3 / 2 - r) := by
  dsimp only [radialPlateauFn]; split_ifs with h1 h2
  · rw [max_eq_right (by linarith), min_eq_left (by linarith), add_zero]
  · rw [max_eq_left (by linarith), min_eq_left (by linarith), add_zero]
  · rw [max_eq_left (by linarith), min_eq_right (by linarith)]; ring

private lemma abs_max_sub_max_le_abs' (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  rw [max_comm c a, max_comm c b]; exact abs_max_sub_max_le_abs a b c

private lemma abs_min_sub_min_le_abs' (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
  · simp [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (sub_nonneg.2 hb)]
    exact (sub_le_sub ha le_rfl).trans (le_abs_self _)
  · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (sub_nonpos.2 ha), neg_sub]
    exact (sub_le_sub hb le_rfl).trans ((le_abs_self (b - a)).trans_eq (abs_sub_comm b a))
  · simp [min_eq_right ha, min_eq_right hb]

private lemma radialPlateauFn_lipschitz : LipschitzWith 2 radialPlateauFn := by
  refine LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, radialPlateauFn_eq r₁, radialPlateauFn_eq r₂]
  have h1 : |max (1 / 2 : ℝ) (1 - r₁) - max (1 / 2 : ℝ) (1 - r₂)| ≤ |r₁ - r₂| := by
    simpa [sub_sub_sub_cancel_left, abs_sub_comm] using
      abs_max_sub_max_le_abs' (1 / 2 : ℝ) (1 - r₁) (1 - r₂)
  have h2 : |min (0 : ℝ) (3 / 2 - r₁) - min (0 : ℝ) (3 / 2 - r₂)| ≤ |r₁ - r₂| := by
    simpa [sub_sub_sub_cancel_left, abs_sub_comm] using
      abs_min_sub_min_le_abs' (0 : ℝ) (3 / 2 - r₁) (3 / 2 - r₂)
  have htri := abs_add_le (max (1 / 2 : ℝ) (1 - r₁) - max (1 / 2 : ℝ) (1 - r₂))
    (min (0 : ℝ) (3 / 2 - r₁) - min (0 : ℝ) (3 / 2 - r₂))
  have hrew : (max (1 / 2 : ℝ) (1 - r₁) + min (0 : ℝ) (3 / 2 - r₁)) -
      (max (1 / 2 : ℝ) (1 - r₂) + min (0 : ℝ) (3 / 2 - r₂)) =
      (max (1 / 2 : ℝ) (1 - r₁) - max (1 / 2 : ℝ) (1 - r₂)) +
      (min (0 : ℝ) (3 / 2 - r₁) - min (0 : ℝ) (3 / 2 - r₂)) := by ring
  rw [hrew]; push_cast; linarith

private lemma radialPlateauFn_antitone : Antitone radialPlateauFn := by
  intro r₁ r₂ hle; rw [radialPlateauFn_eq r₁, radialPlateauFn_eq r₂]
  exact add_le_add (max_le_max_left _ (by linarith)) (min_le_min_left _ (by linarith))

private lemma radialPlateauFn_deriv_ae :
    ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 2),
      HasDerivAt radialPlateauFn
        (if r ≤ 1 / 2 then (-1 : ℝ) else if r ≤ 3 / 2 then 0 else -1) r := by
  have hne1 : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 2), r ≠ (1 / 2 : ℝ) :=
    ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton _))
  have hne2 : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 2), r ≠ (3 / 2 : ℝ) :=
    ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton _))
  filter_upwards [hne1, hne2] with r hr1 hr2
  rcases lt_or_gt_of_ne hr1 with hlt1 | hgt1
  · rw [show (if r ≤ 1 / 2 then (-1 : ℝ) else if r ≤ 3 / 2 then 0 else -1) = -1 by
      split_ifs <;> linarith]
    have hd : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) r := by
      simpa using (hasDerivAt_id (r : ℝ)).const_sub (1 : ℝ)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt1] with s (hs : s < 1 / 2)
    dsimp only [radialPlateauFn]; split_ifs <;> linarith
  · rcases lt_or_gt_of_ne hr2 with hlt2 | hgt2
    · rw [show (if r ≤ 1 / 2 then (-1 : ℝ) else if r ≤ 3 / 2 then 0 else -1) = 0 by
        split_ifs <;> linarith]
      refine (hasDerivAt_const r (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt1 hlt2] with s ⟨hs1, hs2⟩
      dsimp only [radialPlateauFn]; split_ifs <;> linarith
    · rw [show (if r ≤ 1 / 2 then (-1 : ℝ) else if r ≤ 3 / 2 then 0 else -1) = -1 by
        split_ifs <;> linarith]
      have hd : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) r := by
        simpa using (hasDerivAt_id (r : ℝ)).const_sub (2 : ℝ)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt2] with s (hs : 3 / 2 < s)
      dsimp only [radialPlateauFn]; split_ifs <;> linarith

private lemma schwarzSymmetrization_of_opens_eq {n : ℕ} (hn : 0 < n) {R : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {B : Opens (EuclideanSpace ℝ (Fin n))}
    (hB : B = PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R)
    (hB_bdd : IsBounded (B : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume B p)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 R)) (hf_nn : ∀ r ∈ Icc 0 R, 0 ≤ f r)
    (hf_anti : AntitoneOn f (Icc 0 R))
    (hu : W1p.value (u : W1p volume B p)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)] fun x ↦ f ‖x‖) :
    (W1p.value (W1p0.schwarzSymmetrization hB_bdd hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume B) p)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)] W1p.value (u : W1p volume B p)) ∧
    (W1p.gradient (W1p0.schwarzSymmetrization hB_bdd hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume B) p)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)]
      W1p.gradient (u : W1p volume B p)) := by
  subst hB; exact schwarzSymmetrization_ballOpen_of_radial_antitone hn hp1 hp_top u
    hf_cont hf_nn hf_anti hu

private lemma exists_radialPlateau_positive_flatGradientRatio_of_uStar
    (B : Opens (EuclideanSpace ℝ (Fin 2))) (hB_eq : B = PDE.ballOpen 0 2)
    (hB : IsBounded (B : Set (EuclideanSpace ℝ (Fin 2)))) (u : W1p0 volume B 2)
    (hu_val : W1p.value (u : W1p volume B 2)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 2)] fun x ↦ radialPlateauFn ‖x‖)
    (hu_grad : W1p.gradient (u : W1p volume B 2)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 2)]
      fun x ↦ ((if ‖x‖ ≤ 1 / 2 then (-1 : ℝ) else if ‖x‖ ≤ 3 / 2 then 0 else -1) / ‖x‖) • x)
    (hval_eq : W1p.value (W1p0.schwarzSymmetrization hB (by norm_num) (by norm_num) u :
        W1p volume (symmetrizedBallOpens volume B) 2)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 2)] W1p.value (u : W1p volume B 2))
    (hgrad_eq : W1p.gradient (W1p0.schwarzSymmetrization hB (by norm_num) (by norm_num) u :
        W1p volume (symmetrizedBallOpens volume B) 2)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 2)]
      W1p.gradient (u : W1p volume B 2)) :
    (0 ≤ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))]
      W1p.value (u : W1p volume B 2)) ∧
    0 < volume.real {x ∈ (B : Set (EuclideanSpace ℝ (Fin 2))) |
      W1p.value (u : W1p volume B 2) x ≠ 0} ∧
    polyaSzegoDeficit hB u (by norm_num) (by norm_num) = 0 ∧
    (∀ δ : ℝ, 0 < δ → 0 < flatGradientRatio hB u δ) := by
  let uStar := W1p0.schwarzSymmetrization hB (by norm_num) (by norm_num) u
  have hB_set : (B : Set (EuclideanSpace ℝ (Fin 2))) = ball 0 2 := by rw [hB_eq, PDE.coe_ballOpen]
  have hresB : volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2))) =
      volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 2) := by rw [hB_set]
  have hΩeq : symmetrizedBallOpens volume B = B := by
    rw [hB_eq, symmetrizedBallOpens_ballOpen_zero 2]
  have hset_eq : (symmetrizedBallOpens volume B : Set (EuclideanSpace ℝ (Fin 2))) = ball 0 2 := by
    rw [hΩeq, hB_set]
  have hf_nn : ∀ r ∈ Icc (0 : ℝ) 2, 0 ≤ radialPlateauFn r := fun r hr ↦ by
    have hz : radialPlateauFn 2 = 0 := by norm_num [radialPlateauFn]
    exact hz ▸ radialPlateauFn_antitone hr.2
  have hu_nn : 0 ≤ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))]
      W1p.value (u : W1p volume B 2) := by
    refine eventuallyLE_of_measure_eq' hresB ?_
    filter_upwards [hu_val, ae_restrict_mem measurableSet_ball] with x hx hxb
    rw [hx]; exact hf_nn _ ⟨norm_nonneg x, (mem_ball_zero_iff.1 hxb).le⟩
  have hD_fin : volume {x ∈ (B : Set (EuclideanSpace ℝ (Fin 2))) |
      W1p.value (u : W1p volume B 2) x ≠ 0} ≠ ∞ :=
    ((measure_mono (sep_subset _ _)).trans_lt hB.measure_lt_top).ne
  have hD_pos : 0 < volume.real {x ∈ (B : Set (EuclideanSpace ℝ (Fin 2))) |
      W1p.value (u : W1p volume B 2) x ≠ 0} := by
    refine ENNReal.toReal_pos ?_ hD_fin
    have hsub_ae : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 ≤ᵐ[volume]
        {x ∈ (B : Set (EuclideanSpace ℝ (Fin 2))) | W1p.value (u : W1p volume B 2) x ≠ 0} := by
      filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hu_val] with x hx hxb
      refine ⟨hB_set ▸ hxb, ?_⟩
      rw [hx hxb]; dsimp only [radialPlateauFn]
      have hnorm : ‖x‖ < 2 := mem_ball_zero_iff.1 hxb
      split_ifs <;> linarith
    exact ((measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num)).trans_le
      (measure_mono_ae hsub_ae)).ne'
  have hdef : polyaSzegoDeficit hB u (by norm_num) (by norm_num) = 0 :=
    polyaSzegoDeficit_eq_zero_of_ball_grad_ae_eq hB u hB_set hset_eq hgrad_eq
  refine ⟨hu_nn, hD_pos, hdef, ?_⟩
  intro δ hδ
  have hess_gt : ENNReal.ofReal (1 / 2) <
      essSup (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume B 2) y|)
        (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [essSup_congr_measure' hresB]
    have hess_ge : ENNReal.ofReal (3 / 4) ≤
        essSup (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume B 2) y|)
          (volume.restrict (ball 0 2)) := by
      have hball_sub : ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) ⊆ ball 0 2 :=
        ball_subset_ball (by norm_num)
      have hne0 : NeZero (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4))) :=
        ⟨fun hzero ↦ (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2))
          (r := 1 / 4) (by norm_num)).ne'
          (by simpa using congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ univ) hzero)⟩
      have hu_small := ae_restrict_of_ae_restrict_of_subset hball_sub hu_val
      have hess_small : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)),
          ENNReal.ofReal |W1p.value (u : W1p volume B 2) x| ≤
            essSup (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume B 2) y|)
              (volume.restrict (ball 0 2)) :=
        ae_restrict_of_ae_restrict_of_subset hball_sub ae_le_essSup
      obtain ⟨x, hx_val, hx_ess, hx_ball⟩ :=
        (hu_small.and (hess_small.and (ae_restrict_mem measurableSet_ball))).exists
      have hx_norm : ‖x‖ < 1 / 4 := mem_ball_zero_iff.1 hx_ball
      have hval_gt : 3 / 4 < radialPlateauFn ‖x‖ := by
        dsimp only [radialPlateauFn]; split_ifs <;> linarith
      have habs_gt : (3 / 4 : ℝ) < |W1p.value (u : W1p volume B 2) x| := by
        rw [hx_val, abs_of_pos (by linarith)]; exact hval_gt
      exact (ENNReal.ofReal_le_ofReal habs_gt.le).trans hx_ess
    exact ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)).trans_le hess_ge
  let A : Set (EuclideanSpace ℝ (Fin 2)) :=
    ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) \ closedBall 0 (1 / 2)
  have hA_ne : A.Nonempty := by
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hnorm : ‖p₀‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [p₀]
    exact ⟨p₀, mem_ball_zero_iff.2 (by linarith),
      by rw [mem_closedBall_zero_iff, not_le]; linarith⟩
  have hA_sub : A ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := fun x hx ↦
    mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hx.1).trans (by norm_num))
  have hA_real_pos : 0 < volume.real A :=
    ENNReal.toReal_pos ((isOpen_ball.sdiff isClosed_closedBall).measure_pos volume hA_ne).ne'
      ((measure_mono hA_sub).trans_lt measure_ball_lt_top).ne
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x ∈ (symmetrizedBallOpens volume B : Set (EuclideanSpace ℝ (Fin 2))) |
      ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume B) 2) x‖ < δ ∧
      0 < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume B) 2) x ∧
      ENNReal.ofReal (W1p.value (uStar : W1p volume (symmetrizedBallOpens volume B) 2) x) <
        essSup (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume B 2) y|)
          (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2))))}
  have hnum_fin : volume S ≠ ∞ :=
    ((measure_mono (sep_subset _ _)).trans_lt
      (isBounded_symmetrizedBallOpens volume hB).measure_lt_top).ne
  have hsub_ae : A ≤ᵐ[volume] S := by
    have h1 := (ae_restrict_iff' measurableSet_ball).1 (hval_eq.trans hu_val)
    have h2 := (ae_restrict_iff' measurableSet_ball).1 (hgrad_eq.trans hu_grad)
    filter_upwards [h1, h2] with x hx1 hx2 hxA
    have hxB : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := hA_sub hxA
    have hx_lo : 1 / 2 < ‖x‖ := not_le.1 ((mem_closedBall_zero_iff).not.1 hxA.2)
    have hx_hi : ‖x‖ < 3 / 2 := mem_ball_zero_iff.1 hxA.1
    have hval_x : W1p.value (uStar : W1p volume (symmetrizedBallOpens volume B) 2) x = 1 / 2 := by
      rw [hx1 hxB]; dsimp only [radialPlateauFn]; split_ifs <;> linarith
    have hgrad_x : W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume B) 2) x = 0 := by
      rw [hx2 hxB]
      rw [show (if ‖x‖ ≤ 1 / 2 then (-1 : ℝ) else if ‖x‖ ≤ 3 / 2 then 0 else -1) = 0 by
        split_ifs <;> linarith, zero_div, zero_smul]
    refine ⟨hset_eq.symm ▸ hxB, ?_, ?_, ?_⟩
    · rw [hgrad_x, norm_zero]; exact hδ
    · rw [hval_x]; norm_num
    · rw [hval_x]; exact hess_gt
  have hnum_pos : 0 < volume.real S := by
    refine hA_real_pos.trans_le ?_
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono hnum_fin (measure_mono_ae hsub_ae)
  dsimp only [flatGradientRatio]
  exact div_pos hnum_pos hD_pos

private lemma exists_radialPlateau_positive_flatGradientRatio_aux
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩeq_ball : Ω = ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 2, isOpen_ball⟩) :
    ∃ u : W1p0 volume Ω 2,
      (0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
        W1p.value (u : W1p volume Ω 2)) ∧
      0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) |
        W1p.value (u : W1p volume Ω 2) x ≠ 0} ∧
      polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) = 0 ∧
      (∀ δ : ℝ, 0 < δ → 0 < flatGradientRatio hΩ u δ) := by
  subst hΩeq_ball
  have hlipOn : LipschitzOnWith 2 radialPlateauFn (Icc 0 2) :=
    radialPlateauFn_lipschitz.lipschitzOnWith
  have hzero : radialPlateauFn 2 = 0 := by norm_num [radialPlateauFn]
  let u : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 2, isOpen_ball⟩ 2 :=
    PDE.radialW1p0OfLipschitz (n := 2) (R := 2) (p := 2)
      (by decide) (by norm_num) (by decide) hlipOn hzero radialPlateauFn_deriv_ae
  have hf_nn : ∀ r ∈ Icc (0 : ℝ) 2, 0 ≤ radialPlateauFn r := fun r hr ↦
    hzero ▸ radialPlateauFn_antitone hr.2
  have hu_val := PDE.value_radialW1p0OfLipschitz_ae (n := 2) (R := 2) (p := 2)
    (by decide) (by norm_num) (by decide) hlipOn hzero radialPlateauFn_deriv_ae
  have hu_grad := PDE.gradient_radialW1p0OfLipschitz_ae (n := 2) (R := 2) (p := 2)
    (by decide) (by norm_num) (by decide) hlipOn hzero radialPlateauFn_deriv_ae
  have hB_eq : (⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 2, isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin 2))) = PDE.ballOpen 0 2 :=
    (PDE.ballOpen_def (0 : EuclideanSpace ℝ (Fin 2)) 2).symm
  obtain ⟨hval_eq, hgrad_eq⟩ := schwarzSymmetrization_of_opens_eq
    (by decide : 0 < 2) (by norm_num : (1 : ℝ≥0∞) < 2) (by decide : (2 : ℝ≥0∞) ≠ ∞)
    hB_eq hΩ u radialPlateauFn_lipschitz.continuous.continuousOn hf_nn
    (radialPlateauFn_antitone.antitoneOn (Icc 0 2)) hu_val
  rw [schwarzSymmetrization_eq_canonical (hΩ₂ := hΩ) u] at hval_eq hgrad_eq
  exact ⟨u, exists_radialPlateau_positive_flatGradientRatio_of_uStar _ hB_eq hΩ u
    hu_val hu_grad hval_eq hgrad_eq⟩

/-- **Radial plateau positive-flat-gradient example**: on `Ω = B(0, 2) ⊆ ℝ²`, the radial
plateau Sobolev function `u ∈ W^{1,2}_0(Ω)` (decreasing from `1` at `0` to a flat plateau `1/2`
on `[1/2, 3/2]`, then decreasing linearly to `0` at `2`) has `u = u*` a.e.,
`polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) = 0`, positive support measure, and strictly
positive `flatGradientRatio hΩ u δ` for every `δ > 0`. -/
theorem exists_radialPlateau_positive_flatGradientRatio :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := PDE.ballOpen 0 2
    let hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) := PDE.isBounded_ballOpen 0 2
    ∃ u : W1p0 volume Ω 2,
      (0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
        W1p.value (u : W1p volume Ω 2)) ∧
      0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) |
        W1p.value (u : W1p volume Ω 2) x ≠ 0} ∧
      polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) = 0 ∧
      (∀ δ : ℝ, 0 < δ → 0 < flatGradientRatio hΩ u δ) :=
  exists_radialPlateau_positive_flatGradientRatio_aux
    (PDE.ballOpen 0 2) (PDE.isBounded_ballOpen 0 2) (PDE.ballOpen_def 0 2)

end RadialExamples

end PaperLib.Analysis.SobolevSymmetrization

end
