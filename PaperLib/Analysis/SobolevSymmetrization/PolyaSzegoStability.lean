/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.NormalizedPolyaSzego

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PaperLib.Analysis.Sobolev.LevelSetAlignment
import PaperLib.Analysis.SobolevSymmetrization.RadialPLaplacian
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.Extension

/-!
# Cianchi–Esposito–Fusco–Trombetti Quantitative Pólya–Szegő Theorem

This module provides the canonical pillar leaf for the scale-invariant quantitative
Pólya–Szegő inequality of A. Cianchi, L. Esposito, N. Fusco, and C. Trombetti, *A quantitative
Pólya–Szegő principle*, J. Reine Angew. Math. **614** (2008), 153–189, Theorem 1.1:

1. **Main quantitative Pólya–Szegő theorem
   (`SobolevSymmetrization.cianchi_esposito_fusco_trombetti_polyaSzego`)**: for every dimension
   `n ≥ 2`, `NormalizedQuantitativePolyaSzegoStatement n` holds on bounded open domains `Ω ⊆ ℝⁿ`
   and zero-boundary Sobolev functions `u ∈ W^{1,2}_0(Ω)`.
2. **Corollary interfaces**: the planar specialization
   `SobolevSymmetrization.cianchi_esposito_fusco_trombetti_polyaSzego_two`, the cleared-denominator
   bound `SobolevSymmetrization.exists_constants_schwarzL1Distance_le`, and the nonnegative-function
   bound `SobolevSymmetrization.exists_constants_schwarzL1DistanceNonneg_le`.
3. **Base-case and hypothesis-sharpness theorems**:
   * `SobolevSymmetrization.schwarzL1Distance_and_polyaSzegoDeficit_eq_zero_of_radial_antitone`:
     exact vanishing of `schwarzL1DistanceNonneg`, `schwarzL1Distance`, and `polyaSzegoDeficit` for
     radial continuous nonnegative nonincreasing functions `u ∈ W^{1,2}_0(B(0, R))` (`n ≥ 1`).
   * `SobolevSymmetrization.exists_eccentric_plateau_polyaSzego_sharpness_witness` and
     `SobolevSymmetrization.not_exists_schwarzL1Distance_le_polyaSzegoDeficit_rpow_two`: planar
     eccentric plateau-shift construction
     `u = u₁ + W1p0.extendByZeroL hsub u₂ ∈ W^{1,2}_0(B(0, 3))` having `polyaSzegoDeficit hΩ u = 0`
     yet `0 < schwarzL1Distance hΩ u` (and `0 < normalizedFlatGradientRatio hΩ u 0`), refuting any
     quantitative Pólya–Szegő bound that omits `normalizedFlatGradientRatio`.

## Main declarations

* `SobolevSymmetrization.cianchi_esposito_fusco_trombetti_polyaSzego`,
  `SobolevSymmetrization.cianchi_esposito_fusco_trombetti_polyaSzego_two`,
  `SobolevSymmetrization.exists_constants_schwarzL1Distance_le`,
  `SobolevSymmetrization.exists_constants_schwarzL1DistanceNonneg_le`.
* `SobolevSymmetrization.schwarzL1Distance_and_polyaSzegoDeficit_eq_zero_of_radial_antitone`,
  `SobolevSymmetrization.exists_eccentric_plateau_polyaSzego_sharpness_witness`,
  `SobolevSymmetrization.not_exists_schwarzL1Distance_le_polyaSzegoDeficit_rpow_two`.
-/

public section

noncomputable section

namespace SobolevSymmetrization

open Bornology Filter _root_.MeasureTheory Metric Module PaperLib.Analysis.Sobolev
  PaperLib.Analysis.SobolevSymmetrization Set TauCeti TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise

/-! ### 1. Main Theorem and Corollaries -/

section MainTheorem

/-- **Cianchi–Esposito–Fusco–Trombetti Quantitative Pólya–Szegő Theorem** (A. Cianchi, L. Esposito,
N. Fusco, and C. Trombetti, *A quantitative Pólya–Szegő principle*, J. Reine Angew. Math. **614**
(2008), 153–189): for every dimension `n ≥ 2`, there exist dimensional constants
`r, s, C > 0` such that for every bounded open set `Ω ⊆ ℝⁿ` and every `u ∈ W^{1,2}_0(Ω)` with
positive support measure and positive symmetrized Dirichlet energy, the normalized `L¹`
symmetrization distance `schwarzL1Distance hΩ u / (|{u ≠ 0}|^(1/n + 1/2) * ‖∇u*‖₂)` is bounded by
`C * (normalizedFlatGradientRatio hΩ u`
`    (polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) ^ r) +`
`  polyaSzegoDeficit hΩ u (by norm_num) (by norm_num)) ^ s`. -/
theorem cianchi_esposito_fusco_trombetti_polyaSzego (n : ℕ) (hn : 2 ≤ n) :
    NormalizedQuantitativePolyaSzegoStatement n :=
  PaperLib.Analysis.Sobolev.normalizedQuantitativePolyaSzego_of_two_le n hn

/-- Planar (`n = 2`) specialization of the Cianchi–Esposito–Fusco–Trombetti quantitative
Pólya–Szegő theorem (`cianchi_esposito_fusco_trombetti_polyaSzego`). -/
theorem cianchi_esposito_fusco_trombetti_polyaSzego_two :
    NormalizedQuantitativePolyaSzegoStatement 2 :=
  cianchi_esposito_fusco_trombetti_polyaSzego 2 (by decide)

/-- Cleared-denominator form of the Cianchi–Esposito–Fusco–Trombetti quantitative Pólya–Szegő
inequality (`n ≥ 2`), bounding `schwarzL1Distance hΩ u` directly without division. -/
theorem exists_constants_schwarzL1Distance_le (n : ℕ) (hn : 2 ≤ n) :
    ∃ r s C : ℝ, 0 < r ∧ 0 < s ∧ 0 < C ∧
      ∀ (Ω : Opens (EuclideanSpace ℝ (Fin n)))
        (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2),
        0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          W1p.value (u : W1p volume Ω 2) x ≠ 0} →
        0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
            volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
            W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2 →
        schwarzL1Distance hΩ u ≤
          C * (volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
              W1p.value (u : W1p volume Ω 2) x ≠ 0} ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) *
            Real.sqrt (∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
              ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
                volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
                W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2)) *
            (normalizedFlatGradientRatio hΩ u
                (polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) ^ r) +
              polyaSzegoDeficit hΩ u (by norm_num) (by norm_num)) ^ s := by
  have hceft := cianchi_esposito_fusco_trombetti_polyaSzego n hn
  rw [normalizedQuantitativePolyaSzegoStatement_def] at hceft
  obtain ⟨_, r, s, C, hr, hs, hC, hbound⟩ := hceft
  refine ⟨r, s, C, hr, hs, hC, fun Ω hΩ u hsupp hE ↦ ?_⟩
  have hden := mul_pos (Real.rpow_pos_of_pos hsupp ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹)) (Real.sqrt_pos.2 hE)
  linarith [(div_le_iff₀ hden).1 (hbound Ω hΩ u hsupp hE)]

/-- Nonnegative-function specialization of the Cianchi–Esposito–Fusco–Trombetti quantitative
Pólya–Szegő inequality (`n ≥ 2`): when `0 ≤ u` almost everywhere on `Ω`, the sign ambiguity
vanishes and `schwarzL1DistanceNonneg hΩ u` is controlled by the scale-invariant flat-gradient
ratio and Dirichlet deficit. -/
theorem exists_constants_schwarzL1DistanceNonneg_le (n : ℕ) (hn : 2 ≤ n) :
    ∃ r s C : ℝ, 0 < r ∧ 0 < s ∧ 0 < C ∧
      ∀ (Ω : Opens (EuclideanSpace ℝ (Fin n)))
        (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2),
        (0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
          W1p.value (u : W1p volume Ω 2)) →
        0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          W1p.value (u : W1p volume Ω 2) x ≠ 0} →
        0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
            volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
            W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2 →
        schwarzL1DistanceNonneg hΩ u ≤
          C * (volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
              W1p.value (u : W1p volume Ω 2) x ≠ 0} ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) *
            Real.sqrt (∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
              ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
                volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
                W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2)) *
            (normalizedFlatGradientRatio hΩ u
                (polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) ^ r) +
              polyaSzegoDeficit hΩ u (by norm_num) (by norm_num)) ^ s := by
  obtain ⟨r, s, C, hr, hs, hC, hbound⟩ := exists_constants_schwarzL1Distance_le n hn
  refine ⟨r, s, C, hr, hs, hC, fun Ω hΩ u hnn hsupp hE ↦ ?_⟩
  rw [← schwarzL1Distance_eq_schwarzL1DistanceNonneg_of_nonneg hΩ hnn]
  exact hbound Ω hΩ u hsupp hE

end MainTheorem

/-! ### 2. Radial Equality Base Case -/

section RadialBaseCase

private lemma schwarzSymm_eq_canonical {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ₁ hΩ₂ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {f₁ f₂ : Fact ((1 : ℝ≥0∞) ≤ 2)} {p₁ p₂ : (1 : ℝ≥0∞) < 2} {q₁ q₂ : (2 : ℝ≥0∞) ≠ ∞}
    (u : W1p0 volume Ω 2) (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (huStar : uStar = @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
      volume _ Ω 2 f₂ hΩ₂ p₂ q₂ u) :
    @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
      volume _ Ω 2 f₁ hΩ₁ p₁ q₁ u = uStar := by
  rw [Subsingleton.elim hΩ₁ hΩ₂, Subsingleton.elim f₁ f₂, Subsingleton.elim p₁ p₂,
    Subsingleton.elim q₁ q₂, huStar]

/-- **Radial equality base case**: for `n ≥ 1` and any radial continuous nonnegative nonincreasing
function `u ∈ W^{1,2}_0(B(0, R))`, both `L¹` symmetrization distances (`schwarzL1DistanceNonneg`
and `schwarzL1Distance`) and the Pólya–Szegő Dirichlet deficit `polyaSzegoDeficit` vanish
identically under standard Lean axioms. -/
theorem schwarzL1Distance_and_polyaSzegoDeficit_eq_zero_of_radial_antitone
    {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    (u : W1p0 volume (PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R) 2)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 R)) (hf_nn : ∀ r ∈ Icc 0 R, 0 ≤ f r)
    (hf_anti : AntitoneOn f (Icc 0 R))
    (hu : W1p.value (u : W1p volume (PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R) 2)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)] fun x ↦ f ‖x‖) :
    schwarzL1DistanceNonneg (PDE.isBounded_ballOpen 0 R) u = 0 ∧
      schwarzL1Distance (PDE.isBounded_ballOpen 0 R) u = 0 ∧
      polyaSzegoDeficit (PDE.isBounded_ballOpen 0 R) u (by norm_num) (by norm_num) = 0 := by
  let B := PDE.ballOpen (0 : EuclideanSpace ℝ (Fin n)) R
  let hB := PDE.isBounded_ballOpen (0 : EuclideanSpace ℝ (Fin n)) R
  have hB_set : (B : Set (EuclideanSpace ℝ (Fin n))) = ball 0 R := PDE.coe_ballOpen 0 R
  have hS_set : (symmetrizedBallOpens volume B : Set (EuclideanSpace ℝ (Fin n))) = ball 0 R := by
    rw [symmetrizedBallOpens_ballOpen_zero R, hB_set]
  obtain ⟨hval_eq, hgrad_eq⟩ := schwarzSymmetrization_ballOpen_of_radial_antitone
    (Nat.pos_of_ne_zero (by omega)) (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top
    u hf_cont hf_nn hf_anti hu
  set uStar := W1p0.schwarzSymmetrization hB (by norm_num) ENNReal.ofNat_ne_top u
  have hd_nn : schwarzL1DistanceNonneg hB u = 0 := by
    refine le_antisymm ((schwarzL1DistanceNonneg_le hB u 0).trans_eq (integral_eq_zero_of_ae ?_))
      (schwarzL1DistanceNonneg_nonneg hB u)
    filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hval_eq.symm] with x hx
    rw [schwarzSymm_eq_canonical u uStar rfl, add_zero]
    by_cases hxb : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
    · rw [indicator_of_mem (hB_set.symm ▸ hxb), indicator_of_mem (hS_set.symm ▸ hxb), hx hxb,
        sub_self, abs_zero, Pi.zero_apply]
    · rw [indicator_of_notMem (fun h ↦ hxb (hB_set ▸ h)),
        indicator_of_notMem (fun h ↦ hxb (hS_set ▸ h)), sub_self, abs_zero, Pi.zero_apply]
  have hd : schwarzL1Distance hB u = 0 :=
    le_antisymm ((schwarzL1Distance_le_schwarzL1DistanceNonneg hB u).trans_eq hd_nn)
      (schwarzL1Distance_nonneg hB u)
  refine ⟨hd_nn, hd, ?_⟩
  refine polyaSzegoDeficit_eq_zero_of_energy_eq hB u (by norm_num) (by norm_num) ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, schwarzSymm_eq_canonical u uStar rfl]
  rw [setIntegral_congr_set
      (Eventually.of_forall fun x ↦ iff_of_eq (congrArg (x ∈ ·) hS_set)),
    setIntegral_congr_set
      (Eventually.of_forall fun x ↦ iff_of_eq (congrArg (x ∈ ·) hB_set))]
  exact integral_congr_ae (hgrad_eq.mono fun _ hx ↦ congrArg (‖·‖ ^ 2) hx)

end RadialBaseCase

/-! ### 3. Eccentric Plateau-Shift Sharpness Theorem (`n = 2`) -/

section EccentricPlateauSharpness

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma ae_eq_of_measure_eq {α β : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} (hμ : μ₁ = μ₂) {f g : α → β} (h : f =ᵐ[μ₂] g) : f =ᵐ[μ₁] g := hμ ▸ h

private lemma ae_le_of_measure_eq {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} (hμ : μ₁ = μ₂) {f g : α → ℝ} (h : f ≤ᵐ[μ₂] g) : f ≤ᵐ[μ₁] g := hμ ▸ h

private abbrev eccCenter : E2 := !₂[(1 / 2 : ℝ), 0]

private lemma norm_eccCenter : ‖eccCenter‖ = 1 / 2 := by
  have hsq : ‖eccCenter‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [eccCenter]
  nlinarith [norm_nonneg eccCenter]

private lemma volume_real_ball_e2 (c : E2) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball c r) = r ^ 2 * Real.pi := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_nonneg]

private lemma ball_eccCenter_subset_ball2 : ball eccCenter 1 ⊆ ball (0 : E2) 2 := fun x hx ↦ by
  rw [mem_ball, dist_eq_norm] at hx; rw [mem_ball_zero_iff]
  have htri := norm_add_le (x - eccCenter) eccCenter
  rw [sub_add_cancel, norm_eccCenter] at htri; linarith

private def truncConeProfile (r : ℝ) : ℝ := min (max (3 - r) 0) 1

private def unitConeProfile (r : ℝ) : ℝ := max (1 - r) 0

private def symmPlateauProfile (r : ℝ) : ℝ := truncConeProfile r + unitConeProfile r

private def shiftedPlateau (c x : E2) : ℝ := truncConeProfile ‖x‖ + unitConeProfile ‖x - c‖

private lemma shiftedPlateau_nonneg (c x : E2) : 0 ≤ shiftedPlateau c x :=
  add_nonneg (le_min (le_max_right _ _) zero_le_one) (le_max_right _ _)

private lemma symmPlateauProfile_nonneg (r : ℝ) : 0 ≤ symmPlateauProfile r :=
  add_nonneg (le_min (le_max_right _ _) zero_le_one) (le_max_right _ _)

private lemma symmPlateauProfile_antitone : Antitone symmPlateauProfile := fun _ _ hr ↦
  add_le_add (min_le_min_right 1 (max_le_max_right 0 (by linarith)))
    (max_le_max_right 0 (by linarith))

private lemma truncConeProfile_lipschitz : LipschitzOnWith 1 truncConeProfile (Icc 0 3) := by
  refine (LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ ?_).lipschitzOnWith
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]; dsimp [truncConeProfile]
  have hm : ∀ a b : ℝ, |min a 1 - min b 1| ≤ |a - b| := fun a b ↦ by
    rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
    · simp [min_eq_left ha, min_eq_left hb]
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonpos (sub_nonpos.2 ha), neg_sub]
      exact (sub_le_sub hb le_rfl).trans ((le_abs_self (b - a)).trans_eq (abs_sub_comm b a))
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonneg (sub_nonneg.2 hb)]
      exact (sub_le_sub ha le_rfl).trans (le_abs_self _)
    · simp [min_eq_right ha, min_eq_right hb]
  exact (hm _ _).trans ((abs_max_sub_max_le_abs _ _ 0).trans (by rw [abs_sub_comm]; ring_nf; rfl))

private lemma unitConeProfile_lipschitz : LipschitzOnWith 1 unitConeProfile (Icc 0 1) := by
  refine (LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ ?_).lipschitzOnWith
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  exact (abs_max_sub_max_le_abs _ _ 0).trans (by rw [abs_sub_comm]; ring_nf; rfl)

private lemma symmPlateauProfile_lipschitz : LipschitzOnWith 2 symmPlateauProfile (Icc 0 3) := by
  refine LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]; dsimp [symmPlateauProfile]
  have h1 : |truncConeProfile r₁ - truncConeProfile r₂| ≤ |r₁ - r₂| := by
    simpa [Real.dist_eq] using truncConeProfile_lipschitz.dist_le_mul r₁ hr₁ r₂ hr₂
  have h2 : |unitConeProfile r₁ - unitConeProfile r₂| ≤ |r₁ - r₂| :=
    (abs_max_sub_max_le_abs _ _ 0).trans (by rw [abs_sub_comm]; ring_nf; rfl)
  have htri := abs_add_le (truncConeProfile r₁ - truncConeProfile r₂)
    (unitConeProfile r₁ - unitConeProfile r₂)
  rw [show (truncConeProfile r₁ + unitConeProfile r₁) -
      (truncConeProfile r₂ + unitConeProfile r₂) =
      (truncConeProfile r₁ - truncConeProfile r₂) +
      (unitConeProfile r₁ - unitConeProfile r₂) by ring]
  linarith

private lemma truncConeProfile_deriv_ae :
    ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 3),
      HasDerivAt truncConeProfile (if r ≤ 2 then 0 else -1) r := by
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (2 : ℝ))),
    ae_restrict_mem measurableSet_Ioo] with r hr2 hrIoo
  rcases lt_or_gt_of_ne hr2 with hlt | hgt
  · rw [ite_eq_left hlt.le]
    refine (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s (hs : s < 2)
    dsimp [truncConeProfile]; rw [max_eq_left (by linarith), min_eq_right (by linarith)]
  · rw [ite_eq_right (not_le.2 hgt)]
    refine (((hasDerivAt_const r (3 : ℝ)).sub (hasDerivAt_id r)).congr_deriv
      (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hgt hrIoo.2] with s ⟨hs1, hs2⟩
    dsimp [truncConeProfile]; rw [max_eq_left (by linarith), min_eq_left (by linarith)]

private lemma unitConeProfile_deriv_ae :
    ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1), HasDerivAt unitConeProfile (-1) r := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hrIoo
  refine (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).congr_deriv
    (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hrIoo.1 hrIoo.2] with s ⟨_, hs2⟩
  dsimp [unitConeProfile]; exact max_eq_left (by linarith)

private lemma symmPlateauProfile_deriv_ae :
    ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 3),
      HasDerivAt symmPlateauProfile (if r ≤ 1 then -1 else if r ≤ 2 then 0 else -1) r := by
  filter_upwards [truncConeProfile_deriv_ae,
    ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (1 : ℝ)))] with r hd1 hr1
  have hd2 : HasDerivAt unitConeProfile (if r ≤ 1 then -1 else 0) r := by
    rcases lt_or_gt_of_ne hr1 with hlt | hgt
    · rw [ite_eq_left hlt.le]
      refine (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).congr_deriv
        (by ring)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with s (hs : s < 1)
      dsimp [unitConeProfile]; exact max_eq_left (by linarith)
    · rw [ite_eq_right (not_le.2 hgt)]
      refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with s (hs : 1 < s)
      dsimp [unitConeProfile]; exact max_eq_right (by linarith)
  refine (hd1.add hd2).congr_deriv ?_; split_ifs <;> linarith

private lemma superlevel_shiftedPlateau_eq {c : E2} (hc : ball c 1 ⊆ ball (0 : E2) 2)
    {s : ℝ} (hs : 0 ≤ s) :
    {x : E2 | s < shiftedPlateau c x} ∩ ball 0 3 =
      if s < 1 then ball 0 (3 - s) else if s < 2 then ball c (2 - s) else ∅ := by
  ext x; simp only [mem_inter_iff, mem_ofPred_eq]
  dsimp [shiftedPlateau, truncConeProfile, unitConeProfile]
  split_ifs with h1 h2
  · rw [mem_ball_zero_iff, mem_ball_zero_iff]
    by_cases hx2 : ‖x‖ < 2
    · exact ⟨fun _ ↦ by linarith, fun _ ↦ ⟨by
        rw [max_eq_left (by linarith), min_eq_right (by linarith)]
        linarith [le_max_right (1 - ‖x - c‖) 0], by linarith⟩⟩
    · have hx_out : 1 ≤ ‖x - c‖ := not_lt.1 fun hlt ↦
        hx2 (mem_ball_zero_iff.1 (hc (by rwa [mem_ball, dist_eq_norm])))
      rw [max_eq_right (by linarith : 1 - ‖x - c‖ ≤ 0), add_zero]
      refine ⟨fun ⟨hlt, _⟩ ↦ ?_, fun hlt ↦ ?_⟩
      · rw [max_eq_left (by linarith), min_eq_left (by linarith)] at hlt; linarith
      · have hx3 : ‖x‖ < 3 := by linarith
        rw [max_eq_left (by linarith), min_eq_left (by linarith)]; exact ⟨by linarith, hx3⟩
  · push Not at h1; rw [mem_ball_zero_iff, mem_ball, dist_eq_norm]
    by_cases hxc : ‖x - c‖ < 1
    · have hx2 : ‖x‖ < 2 := mem_ball_zero_iff.1 (hc (by rwa [mem_ball, dist_eq_norm]))
      rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_left (by linarith)]
      exact ⟨fun ⟨hlt, _⟩ ↦ by linarith, fun hlt ↦ ⟨by linarith, by linarith⟩⟩
    · rw [max_eq_right (by linarith : 1 - ‖x - c‖ ≤ 0), add_zero]
      exact ⟨fun ⟨hlt, _⟩ ↦ by linarith [min_le_right (max (3 - ‖x‖) 0) 1],
        fun hlt ↦ False.elim (hxc (by linarith))⟩
  · push Not at h1 h2; simp only [mem_empty_iff_false, iff_false, not_and]
    rintro hlt -
    linarith [min_le_right (max (3 - ‖x‖) 0) 1,
      max_le (sub_le_self (1 : ℝ) (norm_nonneg (x - c))) zero_le_one]

private lemma symmDecreasingRearr_eccPlateau {x : E2} (hx : x ∈ ball (0 : E2) 3) :
    symmDecreasingRearr volume (ball (0 : E2) 3)
      (fun y ↦ ENNReal.ofReal |shiftedPlateau eccCenter y|) x =
      ENNReal.ofReal (symmPlateauProfile ‖x‖) := by
  refine eq_of_forall_lt_iff fun t ↦ ?_; rw [lt_symmDecreasingRearr_iff]
  rcases eq_or_ne t ∞ with rfl | ht_ne
  · simp
  have ht_eq : t = ENNReal.ofReal t.toReal := (ENNReal.ofReal_toReal ht_ne).symm
  let s : ℝ := t.toReal; have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hsc : ∀ r : ℝ, 0 ≤ r → (t < ENNReal.ofReal r ↔ s < r) := fun r hr ↦ by
    rcases hr.eq_or_lt with rfl | hr_pos
    · simp [hs0]
    · rw [ht_eq, ENNReal.ofReal_lt_ofReal_iff hr_pos]
  have hset1 : {y : E2 | t < ENNReal.ofReal |shiftedPlateau eccCenter y|} ∩ ball 0 3 =
      {y : E2 | s < shiftedPlateau eccCenter y} ∩ ball 0 3 := by
    ext y; simp only [mem_inter_iff, mem_ofPred_eq,
      abs_of_nonneg (shiftedPlateau_nonneg eccCenter y), hsc _ (shiftedPlateau_nonneg eccCenter y)]
  have hrad (c' : E2) {r : ℝ} (hr : 0 ≤ r) :
      volume (ball (0 : E2) ‖x‖) < volume (ball c' r) ↔ ‖x‖ < r := by
    rw [← ENNReal.toReal_lt_toReal measure_ball_lt_top.ne measure_ball_lt_top.ne, ← measureReal_def,
      ← measureReal_def, volume_real_ball_e2 0 (norm_nonneg x), volume_real_ball_e2 c' hr,
      mul_lt_mul_iff_left₀ Real.pi_pos, sq_lt_sq₀ (norm_nonneg x) hr]
  have hsup2 : (s < symmPlateauProfile ‖x‖) ↔
      x ∈ {y : E2 | s < shiftedPlateau 0 y} ∩ ball 0 3 := by
    simp only [mem_inter_iff, mem_ofPred_eq, shiftedPlateau, symmPlateauProfile, sub_zero]
    exact ⟨(⟨·, hx⟩), (·.1)⟩
  rw [hset1, superlevel_shiftedPlateau_eq ball_eccCenter_subset_ball2 hs0,
    hsc _ (symmPlateauProfile_nonneg ‖x‖), hsup2,
    superlevel_shiftedPlateau_eq (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)) hs0]
  split_ifs
  · rw [mem_ball_zero_iff]; exact hrad 0 (by linarith)
  · rw [mem_ball_zero_iff]; exact hrad eccCenter (by linarith)
  · simp

private lemma extend_ball_w1p0 {U : Opens E2} {R : ℝ} (hU_set : (U : Set E2) = ball 0 R)
    {f g : ℝ → ℝ} (w₀ : W1p0 volume ⟨ball (0 : E2) R, isOpen_ball⟩ 2)
    (hv₀ : W1p.value (w₀ : W1p volume ⟨ball (0 : E2) R, isOpen_ball⟩ 2)
      =ᵐ[volume.restrict (ball (0 : E2) R)] fun x ↦ f ‖x‖)
    (hg₀ : W1p.gradient (w₀ : W1p volume ⟨ball (0 : E2) R, isOpen_ball⟩ 2)
      =ᵐ[volume.restrict (ball (0 : E2) R)] fun x ↦ (g ‖x‖ / ‖x‖) • x) :
    ∃ w : W1p0 volume U 2,
      (W1p.value (w : W1p volume U 2) =ᵐ[volume.restrict (ball (0 : E2) R)] fun x ↦ f ‖x‖) ∧
      (W1p.gradient (w : W1p volume U 2) =ᵐ[volume.restrict (ball (0 : E2) R)]
        fun x ↦ (g ‖x‖ / ‖x‖) • x) := by
  let B0 : Opens E2 := ⟨ball 0 R, isOpen_ball⟩
  have hsub : B0 ≤ U := SetLike.coe_subset_coe.1 hU_set.ge
  have hres : volume.restrict (ball (0 : E2) R) = volume.restrict (U : Set E2) :=
    congrArg volume.restrict hU_set.symm
  obtain ⟨w, hw⟩ : ∃ w : W1p0 volume U 2, w = W1p0.extendByZeroL hsub w₀ := ⟨_, rfl⟩
  have hv_ext : W1p.value (w : W1p volume U 2) =ᵐ[volume.restrict (ball (0 : E2) R)]
      (ball (0 : E2) R).indicator (W1p.value (w₀ : W1p volume B0 2)) := by
    rw [hw, W1p0.value_extendByZeroL]
    exact ae_eq_of_measure_eq hres
      (coeFn_extendByZeroLpₗᵢ ℝ B0.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.2 hsub) _)
  have hg_ext : W1p.gradient (w : W1p volume U 2) =ᵐ[volume.restrict (ball (0 : E2) R)]
      (ball (0 : E2) R).indicator (W1p.gradient (w₀ : W1p volume B0 2)) := by
    rw [hw, W1p0.gradient_extendByZeroL]
    exact ae_eq_of_measure_eq hres
      (coeFn_extendByZeroLpₗᵢ ℝ B0.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.2 hsub) _)
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [hv_ext, hv₀, ae_restrict_mem measurableSet_ball] with x hx1 hx2 hxb
    rw [hx1, indicator_of_mem hxb, hx2]
  · filter_upwards [hg_ext, hg₀, ae_restrict_mem measurableSet_ball] with x hx1 hx2 hxb
    rw [hx1, indicator_of_mem hxb, hx2]

private lemma exists_radial_w1p0_on_opens {U : Opens E2} {R : ℝ} (hR : 0 < R)
    (hU_set : (U : Set E2) = ball 0 R) {K : ℝ≥0} {f f' : ℝ → ℝ}
    (hf_lip : LipschitzOnWith K f (Icc 0 R)) (hf_zero : f R = 0)
    (hf_deriv : ∀ᵐ r ∂volume.restrict (Ioo 0 R), HasDerivAt f (f' r) r) :
    ∃ w : W1p0 volume U 2,
      (W1p.value (w : W1p volume U 2) =ᵐ[volume.restrict (ball (0 : E2) R)] fun x ↦ f ‖x‖) ∧
      (W1p.gradient (w : W1p volume U 2) =ᵐ[volume.restrict (ball (0 : E2) R)]
        fun x ↦ (f' ‖x‖ / ‖x‖) • x) :=
  extend_ball_w1p0 hU_set
    (PDE.radialW1p0OfLipschitz (n := 2) (R := R) (p := 2) (by decide) hR
      ENNReal.ofNat_ne_top hf_lip hf_zero hf_deriv)
    (PDE.value_radialW1p0OfLipschitz_ae (n := 2) (R := R) (p := 2) (by decide) hR
      ENNReal.ofNat_ne_top hf_lip hf_zero hf_deriv)
    (PDE.gradient_radialW1p0OfLipschitz_ae (n := 2) (R := R) (p := 2) (by decide) hR
      ENNReal.ofNat_ne_top hf_lip hf_zero hf_deriv)

private lemma exists_shiftedUnitCone_w1p0 {B₁ : Opens E2}
    (hB₁_set : (B₁ : Set E2) = ball eccCenter 1) :
    ∃ u₂ : W1p0 volume B₁ 2,
      (W1p.value (u₂ : W1p volume B₁ 2) =ᵐ[volume.restrict (ball eccCenter 1)]
        fun x ↦ unitConeProfile ‖x - eccCenter‖) ∧
      (W1p.gradient (u₂ : W1p volume B₁ 2) =ᵐ[volume.restrict (ball eccCenter 1)]
        fun x ↦ ((-1 : ℝ) / ‖x - eccCenter‖) • (x - eccCenter)) := by
  let V : Opens E2 := ⟨ball 0 1, isOpen_ball⟩
  obtain ⟨cone₀, hval₀, hgrad₀⟩ := exists_radial_w1p0_on_opens (U := V) one_pos rfl
    unitConeProfile_lipschitz (by simp [unitConeProfile]) unitConeProfile_deriv_ae
  let Φ : E2 → E2 := fun y ↦ y - eccCenter
  have hUV : (B₁ : Set E2) = Φ ⁻¹' (V : Set E2) := by
    ext y; simp [hB₁_set, V, Φ, mem_ball, dist_eq_norm]
  have hΦ_diff : DifferentiableOn ℝ Φ B₁ :=
    (differentiable_id.sub (differentiable_const eccCenter)).differentiableOn
  have hΦ_fd (y : E2) : fderiv ℝ Φ y = ContinuousLinearMap.id ℝ E2 :=
    ((hasFDerivAt_id y).sub_const eccCenter).fderiv
  have hΦ_inj : InjOn Φ B₁ := fun _ _ _ _ h ↦ sub_left_inj.1 h
  have hΦ_maps : MapsTo Φ B₁ V := fun _ hy ↦ by rwa [hUV] at hy
  have hΦ_L : ∀ y ∈ (B₁ : Set E2), ‖fderiv ℝ Φ y‖ ≤ 1 := fun y _ ↦
    (hΦ_fd y).symm ▸ ContinuousLinearMap.norm_id_le
  have hΦ_det : ∀ y ∈ (B₁ : Set E2), (1 : ℝ) ≤ |(fderiv ℝ Φ y).det| := fun y _ ↦ by
    simp [hΦ_fd y, ContinuousLinearMap.det]
  obtain ⟨u₂, hu₂_coe⟩ : ∃ u₂ : W1p0 volume B₁ 2,
      (u₂ : W1p volume B₁ 2) = W1p.compL Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_L
        one_pos hΦ_det (cone₀ : W1p volume V 2) :=
    ⟨⟨_, W1p.compL_mem_w1p0Submodule Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_L one_pos
      hΦ_det (Homeomorph.subRight eccCenter).isProperMap hUV cone₀.2⟩, rfl⟩
  have hqmp : QuasiMeasurePreserving Φ (volume.restrict (ball eccCenter 1))
      (volume.restrict (ball (0 : E2) 1)) := by
    have hpre : Φ ⁻¹' ball (0 : E2) 1 = ball eccCenter 1 := by
      ext y; simp [Φ, mem_ball, dist_eq_norm]
    rw [← hpre]
    exact ((measurePreserving_sub_right (volume : Measure E2) eccCenter).restrict_preimage
      measurableSet_ball).quasiMeasurePreserving
  have hresB₁ : volume.restrict (ball eccCenter 1) = volume.restrict (B₁ : Set E2) :=
    congrArg volume.restrict hB₁_set.symm
  have hval_comp : W1p.value (u₂ : W1p volume B₁ 2) =ᵐ[volume.restrict (ball eccCenter 1)]
      fun y ↦ W1p.value (cone₀ : W1p volume V 2) (Φ y) := by
    rw [hu₂_coe]; exact ae_eq_of_measure_eq hresB₁
      (W1p.value_compL_ae Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_L one_pos hΦ_det _)
  have hgrad_comp : W1p.gradient (u₂ : W1p volume B₁ 2) =ᵐ[volume.restrict (ball eccCenter 1)]
      fun y ↦ (ContinuousLinearMap.adjoint (fderiv ℝ Φ y))
        (W1p.gradient (cone₀ : W1p volume V 2) (Φ y)) := by
    rw [hu₂_coe]; exact ae_eq_of_measure_eq hresB₁
      (W1p.gradient_compL_ae Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_L one_pos hΦ_det _)
  refine ⟨u₂, hval_comp.trans (hqmp.ae hval₀), ?_⟩
  filter_upwards [hgrad_comp, hqmp.ae hgrad₀] with y hy1 hy2
  rw [hy1, hΦ_fd y, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, hy2]

private lemma gradient_add_ae {U : Opens E2} (w₁ w₂ : W1p volume U 2) :
    ⇑(W1p.gradient (w₁ + w₂)) =ᵐ[volume.restrict (U : Set E2)]
      fun x ↦ W1p.gradient w₁ x + W1p.gradient w₂ x := by
  rw [W1p.gradient_add]
  exact (Lp.coeFn_add (W1p.gradient w₁) (W1p.gradient w₂)).mono fun x hx ↦
    hx.trans (Pi.add_apply _ _ x)

private lemma eccentric_sum_value_grad_ae {Ω B₁ : Opens E2}
    (hΩ_set : (Ω : Set E2) = ball 0 3) (hB₁_set : (B₁ : Set E2) = ball eccCenter 1)
    (hsub : B₁ ≤ Ω) (u₁ u : W1p0 volume Ω 2) (u₂ : W1p0 volume B₁ 2)
    (hu_eq : u = u₁ + W1p0.extendByZeroL hsub u₂)
    (hu₁_val : W1p.value (u₁ : W1p volume Ω 2) =ᵐ[volume.restrict (ball (0 : E2) 3)]
      fun x ↦ truncConeProfile ‖x‖)
    (hu₁_grad : W1p.gradient (u₁ : W1p volume Ω 2) =ᵐ[volume.restrict (ball (0 : E2) 3)]
      fun x ↦ ((if ‖x‖ ≤ 2 then (0 : ℝ) else -1) / ‖x‖) • x)
    (hu₂_val : W1p.value (u₂ : W1p volume B₁ 2) =ᵐ[volume.restrict (ball eccCenter 1)]
      fun x ↦ unitConeProfile ‖x - eccCenter‖)
    (hu₂_grad : W1p.gradient (u₂ : W1p volume B₁ 2) =ᵐ[volume.restrict (ball eccCenter 1)]
      fun x ↦ ((-1 : ℝ) / ‖x - eccCenter‖) • (x - eccCenter)) :
    (W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict (ball (0 : E2) 3)]
      shiftedPlateau eccCenter) ∧
    (W1p.gradient (u : W1p volume Ω 2) =ᵐ[volume.restrict (ball (0 : E2) 3)]
      fun x ↦ ((if ‖x‖ ≤ 2 then (0 : ℝ) else -1) / ‖x‖) • x +
        (ball eccCenter 1).indicator
          (fun y ↦ ((-1 : ℝ) / ‖y - eccCenter‖) • (y - eccCenter)) x) := by
  have hresΩ : volume.restrict (ball (0 : E2) 3) = volume.restrict (Ω : Set E2) :=
    congrArg volume.restrict hΩ_set.symm
  obtain ⟨u₂_ext, hu₂_ext_eq⟩ : ∃ w : W1p0 volume Ω 2, w = W1p0.extendByZeroL hsub u₂ := ⟨_, rfl⟩
  have hext₂_val : W1p.value (u₂_ext : W1p volume Ω 2)
      =ᵐ[volume.restrict (ball (0 : E2) 3)] fun x ↦ unitConeProfile ‖x - eccCenter‖ := by
    have hext : W1p.value (u₂_ext : W1p volume Ω 2) =ᵐ[volume.restrict (ball (0 : E2) 3)]
        (B₁ : Set E2).indicator (W1p.value (u₂ : W1p volume B₁ 2)) := by
      rw [hu₂_ext_eq, W1p0.value_extendByZeroL]
      exact ae_eq_of_measure_eq hresΩ
        (coeFn_extendByZeroLpₗᵢ ℝ B₁.isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.2 hsub) _)
    filter_upwards [hext, ae_restrict_of_ae ((ae_restrict_iff' measurableSet_ball).1 hu₂_val)]
      with x hx1 hx2
    rw [hx1]
    by_cases hxb : x ∈ ball eccCenter 1
    · rw [indicator_of_mem (hB₁_set.symm ▸ hxb), hx2 hxb]
    · rw [indicator_of_notMem (fun h ↦ hxb (hB₁_set ▸ h))]; dsimp [unitConeProfile]
      rw [mem_ball, dist_eq_norm, not_lt] at hxb; symm; exact max_eq_right (by linarith)
  have hext₂_grad : W1p.gradient (u₂_ext : W1p volume Ω 2) =ᵐ[volume.restrict (ball (0 : E2) 3)]
      (ball eccCenter 1).indicator (fun x ↦ ((-1 : ℝ) / ‖x - eccCenter‖) • (x - eccCenter)) := by
    have hext : W1p.gradient (u₂_ext : W1p volume Ω 2) =ᵐ[volume.restrict (ball (0 : E2) 3)]
        (B₁ : Set E2).indicator (W1p.gradient (u₂ : W1p volume B₁ 2)) := by
      rw [hu₂_ext_eq, W1p0.gradient_extendByZeroL]
      exact ae_eq_of_measure_eq hresΩ
        (coeFn_extendByZeroLpₗᵢ ℝ B₁.isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.2 hsub) _)
    filter_upwards [hext, ae_restrict_of_ae ((ae_restrict_iff' measurableSet_ball).1 hu₂_grad)]
      with x hx1 hx2
    rw [hx1]
    by_cases hxb : x ∈ ball eccCenter 1
    · rw [indicator_of_mem (hB₁_set.symm ▸ hxb), indicator_of_mem hxb, hx2 hxb]
    · rw [indicator_of_notMem (fun h ↦ hxb (hB₁_set ▸ h)), indicator_of_notMem hxb]
  have hcoe : (u : W1p volume Ω 2) = (u₁ : W1p volume Ω 2) + (u₂_ext : W1p volume Ω 2) := by
    rw [hu_eq, ← hu₂_ext_eq]; rfl
  have hv_add : W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict (ball (0 : E2) 3)]
      fun x ↦ W1p.value (u₁ : W1p volume Ω 2) x + W1p.value (u₂_ext : W1p volume Ω 2) x := by
    rw [hcoe]
    exact ae_eq_of_measure_eq hresΩ
      ((W1p.value_add_ae _ _).mono fun x hx ↦ hx.trans (Pi.add_apply _ _ x))
  have hg_add : W1p.gradient (u : W1p volume Ω 2) =ᵐ[volume.restrict (ball (0 : E2) 3)]
      fun x ↦ W1p.gradient (u₁ : W1p volume Ω 2) x +
        W1p.gradient (u₂_ext : W1p volume Ω 2) x := by
    rw [hcoe]; exact ae_eq_of_measure_eq hresΩ (gradient_add_ae _ _)
  refine ⟨?_, ?_⟩
  · filter_upwards [hv_add, hu₁_val, hext₂_val] with x hx h1 h2
    exact hx.trans (congrArg₂ (· + ·) h1 h2)
  · filter_upwards [hg_add, hu₁_grad, hext₂_grad] with x hx h1 h2
    exact hx.trans (congrArg₂ (· + ·) h1 h2)

private lemma norm_unit_radial_sq {z : E2} (hz : z ≠ 0) : ‖((-1 : ℝ) / ‖z‖) • z‖ ^ 2 = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_pos (norm_pos_iff.2 hz),
    one_div_mul_cancel (norm_ne_zero_iff.2 hz), one_pow]

private lemma grad_sq_shiftedPlateau_ae {U : Opens E2} {c : E2} (hc : ball c 1 ⊆ ball (0 : E2) 2)
    (w : W1p0 volume U 2)
    (hw : W1p.gradient (w : W1p volume U 2) =ᵐ[volume.restrict (ball (0 : E2) 3)]
      fun x ↦ ((if ‖x‖ ≤ 2 then (0 : ℝ) else -1) / ‖x‖) • x +
        (ball c 1).indicator (fun y ↦ ((-1 : ℝ) / ‖y - c‖) • (y - c)) x) :
    (fun x ↦ ‖W1p.gradient (w : W1p volume U 2) x‖ ^ 2) =ᵐ[volume.restrict (ball (0 : E2) 3)]
      fun x ↦ (ball c 1).indicator (fun _ ↦ (1 : ℝ)) x +
        (ball (0 : E2) 3 \ closedBall 0 2).indicator (fun _ ↦ (1 : ℝ)) x := by
  filter_upwards [hw, ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (0 : E2))),
    ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton c)),
    ae_restrict_mem measurableSet_ball] with x hxg hx0 hxc hxb
  rw [hxg]
  by_cases hxe : x ∈ ball c 1
  · have hx2 : ‖x‖ ≤ 2 := (mem_ball_zero_iff.1 (hc hxe)).le
    have hxnot : x ∉ ball (0 : E2) 3 \ closedBall 0 2 :=
      fun h ↦ h.2 (mem_closedBall_zero_iff.2 hx2)
    rw [ite_eq_left hx2, zero_div, zero_smul, zero_add, indicator_of_mem hxe,
      indicator_of_mem hxe, indicator_of_notMem hxnot, add_zero,
      norm_unit_radial_sq (sub_ne_zero.2 hxc)]
  · rw [indicator_of_notMem hxe, indicator_of_notMem hxe, add_zero, zero_add]
    by_cases hx2 : ‖x‖ ≤ 2
    · have hxnot : x ∉ ball (0 : E2) 3 \ closedBall 0 2 :=
        fun h ↦ h.2 (mem_closedBall_zero_iff.2 hx2)
      rw [ite_eq_left hx2, zero_div, zero_smul, norm_zero, zero_pow two_ne_zero,
        indicator_of_notMem hxnot]
    · have hmem : x ∈ ball (0 : E2) 3 \ closedBall 0 2 :=
        ⟨hxb, fun h ↦ hx2 (mem_closedBall_zero_iff.1 h)⟩
      rw [ite_eq_right hx2, indicator_of_mem hmem, norm_unit_radial_sq hx0]

private lemma eccentric_grad_energy_eq {Ω S : Opens E2}
    (hΩ_set : (Ω : Set E2) = ball 0 3) (hS_set : (S : Set E2) = ball 0 3)
    (u : W1p0 volume Ω 2) (v : W1p0 volume S 2)
    (hu_grad : W1p.gradient (u : W1p volume Ω 2) =ᵐ[volume.restrict (ball (0 : E2) 3)]
      fun x ↦ ((if ‖x‖ ≤ 2 then (0 : ℝ) else -1) / ‖x‖) • x +
        (ball eccCenter 1).indicator (fun y ↦ ((-1 : ℝ) / ‖y - eccCenter‖) • (y - eccCenter)) x)
    (hv_grad : W1p.gradient (v : W1p volume S 2) =ᵐ[volume.restrict (ball (0 : E2) 3)]
      fun x ↦ ((if ‖x‖ ≤ 1 then (-1 : ℝ) else if ‖x‖ ≤ 2 then 0 else -1) / ‖x‖) • x) :
    0 < (∫ x in (S : Set E2), ‖W1p.gradient (v : W1p volume S 2) x‖ ^ 2) ∧
      (∫ x in (S : Set E2), ‖W1p.gradient (v : W1p volume S 2) x‖ ^ 2) =
        ∫ x in (Ω : Set E2), ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2 := by
  have hv_grad' : W1p.gradient (v : W1p volume S 2) =ᵐ[volume.restrict (ball (0 : E2) 3)]
      fun x ↦ ((if ‖x‖ ≤ 2 then (0 : ℝ) else -1) / ‖x‖) • x +
        (ball (0 : E2) 1).indicator (fun y ↦ ((-1 : ℝ) / ‖y - 0‖) • (y - 0)) x := by
    filter_upwards [hv_grad,
      ae_restrict_of_ae (compl_mem_ae_iff.2 (volume.addHaar_sphere (0 : E2) 1))] with x hxg hxs1
    rw [hxg]; simp only [sub_zero]
    by_cases hx1 : x ∈ ball (0 : E2) 1
    · have h1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.1 hx1).le
      rw [ite_eq_left h1, ite_eq_left (by linarith : ‖x‖ ≤ 2), zero_div, zero_smul, zero_add,
        indicator_of_mem hx1]
    · have hnot1 : ¬ ‖x‖ ≤ 1 := fun hle ↦
        hle.lt_or_eq.elim (fun h ↦ hx1 (mem_ball_zero_iff.2 h))
          (fun h ↦ hxs1 (mem_sphere_zero_iff_norm.2 h))
      rw [ite_eq_right hnot1, indicator_of_notMem hx1, add_zero]
  have hu_sq := grad_sq_shiftedPlateau_ae ball_eccCenter_subset_ball2 u hu_grad
  have hv_sq := grad_sq_shiftedPlateau_ae (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)) v hv_grad'
  have hint_ind (s : Set E2) (hs : MeasurableSet s) (hsub_s : s ⊆ ball (0 : E2) 3) :
      IntegrableOn (s.indicator fun _ ↦ (1 : ℝ)) (ball (0 : E2) 3) volume ∧
      ∫ x in ball (0 : E2) 3, s.indicator (fun _ ↦ (1 : ℝ)) x = volume.real s := by
    have hfin : volume s ≠ ∞ := ((measure_mono hsub_s).trans_lt measure_ball_lt_top).ne
    refine ⟨(integrable_indicator_iff hs).2 (integrableOn_const (hs := hfin)) |>.integrableOn, ?_⟩
    rw [setIntegral_indicator hs, inter_eq_right.2 hsub_s, setIntegral_const, smul_eq_mul, mul_one]
  have hmA : MeasurableSet (ball (0 : E2) 3 \ closedBall 0 2) :=
    (isOpen_ball.sdiff isClosed_closedBall).measurableSet
  have hEu : ∫ x in (Ω : Set E2), ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2 =
      volume.real (ball eccCenter 1) + volume.real (ball (0 : E2) 3 \ closedBall 0 2) := by
    have hsub_e : ball eccCenter 1 ⊆ ball (0 : E2) 3 :=
      ball_eccCenter_subset_ball2.trans (ball_subset_ball (by norm_num))
    rw [setIntegral_congr_set
        (Eventually.of_forall fun x ↦ iff_of_eq (congrArg (x ∈ ·) hΩ_set)),
      integral_congr_ae hu_sq, integral_add (hint_ind _ measurableSet_ball hsub_e).1
        (hint_ind _ hmA sdiff_subset).1,
      (hint_ind _ measurableSet_ball hsub_e).2, (hint_ind _ hmA sdiff_subset).2]
  have hEv : ∫ x in (S : Set E2), ‖W1p.gradient (v : W1p volume S 2) x‖ ^ 2 =
      volume.real (ball (0 : E2) 1) + volume.real (ball (0 : E2) 3 \ closedBall 0 2) := by
    have hsub_1 : ball (0 : E2) 1 ⊆ ball 0 3 := ball_subset_ball (by norm_num)
    rw [setIntegral_congr_set
        (Eventually.of_forall fun x ↦ iff_of_eq (congrArg (x ∈ ·) hS_set)),
      integral_congr_ae hv_sq, integral_add (hint_ind _ measurableSet_ball hsub_1).1
        (hint_ind _ hmA sdiff_subset).1,
      (hint_ind _ measurableSet_ball hsub_1).2, (hint_ind _ hmA sdiff_subset).2]
  exact ⟨by rw [hEv, volume_real_ball_e2 0 zero_le_one]
            linarith [Real.pi_pos, @measureReal_nonneg E2 _ volume (ball 0 3 \ closedBall 0 2)],
    by rw [hEu, hEv, volume_real_ball_e2 eccCenter zero_le_one, volume_real_ball_e2 0 zero_le_one]⟩

private lemma eccentric_l1_integral_ge {Ω S : Opens E2}
    (hΩ_set : (Ω : Set E2) = ball 0 3) (hS_set : (S : Set E2) = ball 0 3)
    (u : W1p0 volume Ω 2) (v : W1p0 volume S 2)
    (hu_val : W1p.value (u : W1p volume Ω 2)
      =ᵐ[volume.restrict (ball (0 : E2) 3)] shiftedPlateau eccCenter)
    (hv_val : W1p.value (v : W1p volume S 2) =ᵐ[volume.restrict (ball (0 : E2) 3)]
      fun x ↦ symmPlateauProfile ‖x‖) (z₀ : E2) :
    Real.pi / 4096 ≤ ∫ x,
      |(Ω : Set E2).indicator (W1p.value (u : W1p volume Ω 2)) x -
        (S : Set E2).indicator (W1p.value (v : W1p volume S 2)) (x + z₀)| := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E2)) :=
    isFiniteMeasure_restrict.mpr (by rw [hΩ_set]; exact measure_ball_lt_top.ne)
  have : IsFiniteMeasure (volume.restrict (S : Set E2)) :=
    isFiniteMeasure_restrict.mpr (by rw [hS_set]; exact measure_ball_lt_top.ne)
  have hu_int : Integrable ((Ω : Set E2).indicator (W1p.value (u : W1p volume Ω 2))) volume :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).2
      ((Lp.memLp (W1p.value (u : W1p volume Ω 2))).integrable one_le_two)
  have hv_int : Integrable ((S : Set E2).indicator (W1p.value (v : W1p volume S 2))) volume :=
    (integrable_indicator_iff S.isOpen.measurableSet).2
      ((Lp.memLp (W1p.value (v : W1p volume S 2))).integrable one_le_two)
  have hdiff_int := (hu_int.sub (hv_int.comp_add_right z₀)).abs
  have hball_lb (q : E2)
      (hae : ∀ᵐ x ∂volume.restrict (ball q (1 / 16)), (1 / 16 : ℝ) ≤
        |(Ω : Set E2).indicator (W1p.value (u : W1p volume Ω 2)) x -
          (S : Set E2).indicator (W1p.value (v : W1p volume S 2)) (x + z₀)|) :
      Real.pi / 4096 ≤ ∫ x,
        |(Ω : Set E2).indicator (W1p.value (u : W1p volume Ω 2)) x -
          (S : Set E2).indicator (W1p.value (v : W1p volume S 2)) (x + z₀)| :=
    (show Real.pi / 4096 = ∫ _x in ball q (1 / 16), (1 / 16 : ℝ) by
        rw [setIntegral_const, volume_real_ball_e2 q (by norm_num), smul_eq_mul]; ring).trans_le
      ((integral_mono_ae (integrableOn_const (hs := measure_ball_lt_top.ne))
        hdiff_int.integrableOn hae).trans
        (setIntegral_le_integral hdiff_int (.of_forall fun _ ↦ abs_nonneg _)))
  by_cases hz : 1 / 4 ≤ ‖z₀‖
  · have hz_pos : 0 < ‖z₀‖ := by linarith
    let p : E2 := ((23 / 8 : ℝ) / ‖z₀‖) • z₀
    have hp_norm : ‖p‖ = 23 / 8 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hz_pos.ne']
    have hpz_norm : 25 / 8 ≤ ‖p + z₀‖ := by
      rw [show p + z₀ = ((23 / 8 : ℝ) / ‖z₀‖ + 1) • z₀ by rw [add_smul, one_smul], norm_smul,
        Real.norm_of_nonneg (by positivity), add_mul, one_mul, div_mul_cancel₀ _ hz_pos.ne']
      linarith
    have hsub_p : ball p (1 / 16) ⊆ ball 0 3 := fun y hy ↦ by
      rw [mem_ball_zero_iff]
      have hyp : ‖y - p‖ < 1 / 16 := by simpa [mem_ball, dist_eq_norm] using hy
      have htri := norm_add_le (y - p) p; rw [sub_add_cancel] at htri; linarith
    refine hball_lb p ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_p hu_val,
      ae_restrict_mem measurableSet_ball] with x hx_val hx_ball
    have hxp : ‖x - p‖ < 1 / 16 := by simpa [mem_ball, dist_eq_norm] using hx_ball
    have hx_out : x + z₀ ∉ (S : Set E2) := by
      rw [hS_set, mem_ball_zero_iff, not_lt]
      have htri := norm_add_le (x + z₀) (p - x)
      rw [show (x + z₀) + (p - x) = p + z₀ by abel, norm_sub_rev] at htri; linarith
    rw [indicator_of_mem (hΩ_set.symm ▸ hsub_p hx_ball), indicator_of_notMem hx_out, sub_zero,
      hx_val, abs_of_nonneg (shiftedPlateau_nonneg eccCenter x)]
    have hx_norm : ‖x‖ < 47 / 16 := by
      have htri := norm_add_le (x - p) p; rw [sub_add_cancel] at htri; linarith
    have htc_ge : 1 / 16 ≤ truncConeProfile ‖x‖ :=
      le_min (le_max_of_le_left (by linarith)) (by norm_num)
    have huc_nn : 0 ≤ unitConeProfile ‖x - eccCenter‖ := le_max_right _ _
    dsimp [shiftedPlateau]; linarith
  · rw [not_le] at hz
    have hsub_c : ball eccCenter (1 / 16) ⊆ ball 0 3 :=
      (ball_subset_ball (by norm_num)).trans (ball_eccCenter_subset_ball2.trans
        (ball_subset_ball (by norm_num)))
    have hv_shift : ∀ᵐ x ∂volume.restrict (ball eccCenter (1 / 16)),
        x + z₀ ∈ ball (0 : E2) 3 →
          W1p.value (v : W1p volume S 2) (x + z₀) = symmPlateauProfile ‖x + z₀‖ :=
      ae_restrict_of_ae ((measurePreserving_add_right (volume : Measure E2)
        z₀).quasiMeasurePreserving.ae ((ae_restrict_iff' measurableSet_ball).1 hv_val))
    refine hball_lb eccCenter ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_c hu_val, hv_shift,
      ae_restrict_mem measurableSet_ball] with x hx_val hxS_val hx_ball
    have hxc : ‖x - eccCenter‖ < 1 / 16 := by simpa [mem_ball, dist_eq_norm] using hx_ball
    have hx_norm : ‖x‖ < 9 / 16 := by
      have htri := norm_add_le (x - eccCenter) eccCenter
      rw [sub_add_cancel, norm_eccCenter] at htri; linarith
    have hu_ge : 31 / 16 ≤ shiftedPlateau eccCenter x := by
      dsimp [shiftedPlateau, truncConeProfile, unitConeProfile]
      rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_left (by linarith)]
      linarith
    have hxz_ge : 3 / 16 < ‖x + z₀‖ := by
      have htri := norm_add_le (x + z₀) ((eccCenter - x) - z₀)
      have htri2 := norm_sub_le (eccCenter - x) z₀
      rw [show (x + z₀) + ((eccCenter - x) - z₀) = eccCenter by abel, norm_eccCenter] at htri
      rw [norm_sub_rev eccCenter x] at htri2; linarith
    have hv_le : (S : Set E2).indicator (W1p.value (v : W1p volume S 2)) (x + z₀) ≤ 29 / 16 := by
      by_cases hxz : x + z₀ ∈ (S : Set E2)
      · rw [indicator_of_mem hxz, hxS_val (by rwa [hS_set] at hxz)]
        have hanti := symmPlateauProfile_antitone hxz_ge.le
        have hval : symmPlateauProfile (3 / 16) = 29 / 16 := by
          dsimp [symmPlateauProfile, truncConeProfile, unitConeProfile]
          rw [max_eq_left (by norm_num), min_eq_right (by norm_num), max_eq_left (by norm_num)]
          norm_num
        linarith
      · rw [indicator_of_notMem hxz]; norm_num
    rw [indicator_of_mem (hΩ_set.symm ▸ hsub_c hx_ball), hx_val]
    exact (by linarith : (1 / 16 : ℝ) ≤ shiftedPlateau eccCenter x - _).trans (le_abs_self _)

private lemma eccentric_flat0_pos {Ω : Opens E2} (hΩ : IsBounded (Ω : Set E2))
    (hΩ_set : (Ω : Set E2) = ball 0 3)
    (hS_set : (symmetrizedBallOpens volume Ω : Set E2) = ball 0 3)
    (u : W1p0 volume Ω 2) (v : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (huStar_eq : @W1p0.schwarzSymmetrization E2 _ _ _ _ _ volume _ Ω 2
      ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u = v)
    (hsupp_pos : 0 < volume.real {x ∈ (Ω : Set E2) | W1p.value (u : W1p volume Ω 2) x ≠ 0})
    (hu_val : W1p.value (u : W1p volume Ω 2)
      =ᵐ[volume.restrict (ball (0 : E2) 3)] shiftedPlateau eccCenter)
    (hv_val : W1p.value (v : W1p volume (symmetrizedBallOpens volume Ω) 2)
      =ᵐ[volume.restrict (ball (0 : E2) 3)] fun x ↦ symmPlateauProfile ‖x‖)
    (hv_grad : W1p.gradient (v : W1p volume (symmetrizedBallOpens volume Ω) 2)
      =ᵐ[volume.restrict (ball (0 : E2) 3)]
      fun x ↦ ((if ‖x‖ ≤ 1 then (-1 : ℝ) else if ‖x‖ ≤ 2 then 0 else -1) / ‖x‖) • x) :
    0 < normalizedFlatGradientRatio hΩ u 0 := by
  rw [normalizedFlatGradientRatio_def]
  simp_rw [schwarzSymm_eq_canonical u v huStar_eq.symm, zero_mul]
  have hess_gt : ENNReal.ofReal 1 <
      essSup (fun x ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) x|)
        (volume.restrict (Ω : Set E2)) := by
    rw [congrArg (essSup _) (congrArg volume.restrict hΩ_set)]
    have hsmall : ball eccCenter (1 / 4) ⊆ ball (0 : E2) 3 :=
      (ball_subset_ball (by norm_num)).trans
        (ball_eccCenter_subset_ball2.trans (ball_subset_ball (by norm_num)))
    have : NeZero (volume.restrict (ball eccCenter (1 / 4))) :=
      ⟨fun hz ↦ (measure_ball_pos volume eccCenter (r := 1 / 4) (by norm_num)).ne'
        (by simpa using congrArg (fun μ : Measure E2 ↦ μ univ) hz)⟩
    obtain ⟨x, hx_val, hx_ess, hxb⟩ :=
      ((ae_restrict_of_ae_restrict_of_subset hsmall hu_val).and
        ((ae_restrict_of_ae_restrict_of_subset hsmall
          (ae_le_essSup (f := fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) y|))).and
          (ae_restrict_mem measurableSet_ball))).exists
    have hxc : ‖x - eccCenter‖ < 1 / 4 := by simpa [mem_ball, dist_eq_norm] using hxb
    have hx2 : ‖x‖ < 2 := mem_ball_zero_iff.1
      (ball_eccCenter_subset_ball2 (ball_subset_ball (by norm_num) hxb))
    have hgt : (3 / 2 : ℝ) < |W1p.value (u : W1p volume Ω 2) x| := by
      rw [hx_val, abs_of_nonneg (shiftedPlateau_nonneg eccCenter x)]
      dsimp [shiftedPlateau, truncConeProfile, unitConeProfile]
      rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_left (by linarith)]
      linarith
    exact ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2
      (by norm_num : (1 : ℝ) < 3 / 2)).trans_le ((ENNReal.ofReal_le_ofReal hgt.le).trans hx_ess)
  let A : Set E2 := ball 0 2 \ closedBall 0 1
  have hn32 : ‖(!₂[(3 / 2 : ℝ), 0] : E2)‖ = 3 / 2 := by
    have hsq : ‖(!₂[(3 / 2 : ℝ), 0] : E2)‖ ^ 2 = (3 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (!₂[(3 / 2 : ℝ), 0] : E2)]
  have hA_ne : A.Nonempty := ⟨!₂[(3 / 2 : ℝ), 0],
    mem_ball_zero_iff.2 (by linarith), fun h ↦ by linarith [mem_closedBall_zero_iff.1 h]⟩
  have hA_sub : A ⊆ ball (0 : E2) 3 := sdiff_subset.trans (ball_subset_ball (by norm_num))
  have hA_pos : 0 < volume.real A :=
    ENNReal.toReal_pos ((isOpen_ball.sdiff isClosed_closedBall).measure_pos volume hA_ne).ne'
      ((measure_mono hA_sub).trans_lt measure_ball_lt_top).ne
  have hsub_ae : A ≤ᵐ[volume] {x ∈ (symmetrizedBallOpens volume Ω : Set E2) |
      ‖W1p.gradient (v : W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ≤ 0 ∧
      0 < W1p.value (v : W1p volume (symmetrizedBallOpens volume Ω) 2) x ∧
      ENNReal.ofReal (W1p.value (v : W1p volume (symmetrizedBallOpens volume Ω) 2) x) <
        essSup (fun x ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) x|)
          (volume.restrict (Ω : Set E2))} := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hv_val,
      (ae_restrict_iff' measurableSet_ball).1 hv_grad] with x hxv hxg hxA
    have hx3 := hA_sub hxA
    have hx1 : 1 < ‖x‖ := not_le.1 (mem_closedBall_zero_iff.not.1 hxA.2)
    have hx2 : ‖x‖ < 2 := mem_ball_zero_iff.1 hxA.1
    have hv1 : W1p.value (v : W1p volume (symmetrizedBallOpens volume Ω) 2) x = 1 := by
      rw [hxv hx3]; dsimp [symmPlateauProfile, truncConeProfile, unitConeProfile]
      rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_right (by linarith),
        add_zero]
    have hg0 : W1p.gradient (v : W1p volume (symmetrizedBallOpens volume Ω) 2) x = 0 := by
      rw [hxg hx3, ite_eq_right (not_le.2 hx1), ite_eq_left hx2.le, zero_div, zero_smul]
    exact ⟨hS_set.symm ▸ hx3, by rw [hg0, norm_zero], by rw [hv1]; exact one_pos,
      by rw [hv1]; exact hess_gt⟩
  exact div_pos (hA_pos.trans_le (ENNReal.toReal_mono
    (((measure_mono (sep_subset _ _)).trans_lt
      (isBounded_symmetrizedBallOpens volume hΩ).measure_lt_top).ne)
    (measure_mono_ae hsub_ae))) hsupp_pos

private lemma eccentric_witness_core {Ω : Opens E2} (hΩ : IsBounded (Ω : Set E2))
    (hΩ_set : (Ω : Set E2) = ball 0 3)
    (hS_set : (symmetrizedBallOpens volume Ω : Set E2) = ball 0 3)
    (u : W1p0 volume Ω 2)
    (hu_val : W1p.value (u : W1p volume Ω 2)
      =ᵐ[volume.restrict (ball (0 : E2) 3)] shiftedPlateau eccCenter)
    (hu_grad : W1p.gradient (u : W1p volume Ω 2) =ᵐ[volume.restrict (ball (0 : E2) 3)]
      fun x ↦ ((if ‖x‖ ≤ 2 then (0 : ℝ) else -1) / ‖x‖) • x +
        (ball eccCenter 1).indicator
          (fun y ↦ ((-1 : ℝ) / ‖y - eccCenter‖) • (y - eccCenter)) x) :
    0 < volume.real {x ∈ (Ω : Set E2) | W1p.value (u : W1p volume Ω 2) x ≠ 0} ∧
    0 < (∫ x in (symmetrizedBallOpens volume Ω : Set E2),
      ‖W1p.gradient ((@W1p0.schwarzSymmetrization E2 _ _ _ _ _
        volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2) ∧
    polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) = 0 ∧
    0 < normalizedFlatGradientRatio hΩ u 0 ∧
    0 < schwarzL1Distance hΩ u := by
  obtain ⟨v, hv_val, hv_grad⟩ := exists_radial_w1p0_on_opens
    (U := symmetrizedBallOpens volume Ω) (by norm_num) hS_set symmPlateauProfile_lipschitz
    (by simp [symmPlateauProfile, truncConeProfile, unitConeProfile]) symmPlateauProfile_deriv_ae
  have huStar_eq : @W1p0.schwarzSymmetrization E2 _ _ _ _ _ volume _ Ω 2
      ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u = v := by
    rw [schwarzSymm_eq_canonical u
      (W1p0.schwarzSymmetrization hΩ (by norm_num) ENNReal.ofNat_ne_top u) rfl]
    refine W1p0.schwarzSymmetrization_eq_of_value_ae hΩ (by norm_num) ENNReal.ofNat_ne_top u ?_
    have hsym_set : symmetrizedBall volume (Ω : Set E2) = ball (0 : E2) 3 := by
      rw [← coe_symmetrizedBallOpens, hS_set]
    have hcongr : symmDecreasingRearr volume (Ω : Set E2)
          (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) y|) =
        symmDecreasingRearr volume (ball (0 : E2) 3)
          (fun y ↦ ENNReal.ofReal |shiftedPlateau eccCenter y|) :=
      (congrArg (fun s ↦ symmDecreasingRearr volume s
        (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) y|)) hΩ_set).trans
        (symmDecreasingRearr_congr_ae_restrict volume measurableSet_ball.nullMeasurableSet
          (hu_val.mono fun _ hy ↦ congrArg (fun t ↦ ENNReal.ofReal |t|) hy))
    rw [hcongr]
    refine ae_eq_of_measure_eq (congrArg volume.restrict hsym_set) ?_
    filter_upwards [hv_val, ae_restrict_mem measurableSet_ball] with x hx hxb
    rw [hx, symmDecreasingRearr_eccPlateau hxb, ENNReal.toReal_ofReal (symmPlateauProfile_nonneg _)]
  obtain ⟨hEv_pos, hE_eq⟩ := eccentric_grad_energy_eq hΩ_set hS_set u v hu_grad hv_grad
  have hsupp_pos : 0 < volume.real {x ∈ (Ω : Set E2) | W1p.value (u : W1p volume Ω 2) x ≠ 0} := by
    have hsub_supp : ball (0 : E2) 3 ≤ᵐ[volume]
        {x ∈ (Ω : Set E2) | W1p.value (u : W1p volume Ω 2) x ≠ 0} := by
      filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hu_val] with x hx hxb
      refine ⟨hΩ_set.symm ▸ hxb, ?_⟩
      rw [hx hxb]; dsimp [shiftedPlateau, truncConeProfile, unitConeProfile]
      have hx3 : ‖x‖ < 3 := mem_ball_zero_iff.1 hxb
      have hpos : 0 < min (max (3 - ‖x‖) 0) 1 := lt_min (lt_max_of_lt_left (by linarith)) one_pos
      linarith [le_max_right (1 - ‖x - eccCenter‖) 0]
    exact ENNReal.toReal_pos
      (((measure_ball_pos volume (0 : E2) (by norm_num : (0 : ℝ) < 3)).trans_le
        (measure_mono_ae hsub_supp)).ne')
      (((measure_mono (sep_subset _ _)).trans_lt hΩ.measure_lt_top).ne)
  have hdef0 : polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) = 0 := by
    refine polyaSzegoDeficit_eq_zero_of_energy_eq hΩ u (by norm_num) (by norm_num) ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, schwarzSymm_eq_canonical u v huStar_eq.symm]
    exact hE_eq
  have hd_pos : 0 < schwarzL1Distance hΩ u := by
    have hu_nn : 0 ≤ᵐ[volume.restrict (Ω : Set E2)] W1p.value (u : W1p volume Ω 2) :=
      ae_le_of_measure_eq (congrArg volume.restrict hΩ_set)
        (hu_val.mono fun x hx ↦ hx.symm ▸ shiftedPlateau_nonneg eccCenter x)
    rw [schwarzL1Distance_eq_schwarzL1DistanceNonneg_of_nonneg hΩ hu_nn]
    refine lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.pi / 4096)
      (le_schwarzL1DistanceNonneg hΩ u fun z₀ ↦ ?_)
    rw [schwarzSymm_eq_canonical u v huStar_eq.symm]
    exact eccentric_l1_integral_ge hΩ_set hS_set u v hu_val hv_val z₀
  have hflat0 := eccentric_flat0_pos hΩ hΩ_set hS_set u v huStar_eq hsupp_pos hu_val hv_val hv_grad
  refine ⟨hsupp_pos, ?_, hdef0, hflat0, hd_pos⟩
  rw [schwarzSymm_eq_canonical u v huStar_eq.symm]; exact hEv_pos

/-- Inclusion `B((1/2, 0), 1) ⊆ B(0, 3)` in `ℝ²` as open sets, used to zero-extend the shifted
unit cone in `exists_eccentric_plateau_polyaSzego_sharpness_witness`. -/
theorem ballOpen_eccentric_le_ballOpen_three :
    PDE.ballOpen (!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1 ≤ PDE.ballOpen 0 3 := by
  refine SetLike.coe_subset_coe.1 ?_
  rw [PDE.coe_ballOpen, PDE.coe_ballOpen]
  exact ball_eccCenter_subset_ball2.trans (ball_subset_ball (by norm_num))

private lemma exists_truncCone_w1p0 :
    ∃ u₁ : W1p0 volume (PDE.ballOpen (0 : E2) 3) 2,
      (W1p.value (u₁ : W1p volume (PDE.ballOpen (0 : E2) 3) 2)
        =ᵐ[volume.restrict (ball (0 : E2) 3)] fun x ↦ truncConeProfile ‖x‖) ∧
      (W1p.gradient (u₁ : W1p volume (PDE.ballOpen (0 : E2) 3) 2)
        =ᵐ[volume.restrict (ball (0 : E2) 3)]
        fun x ↦ ((if ‖x‖ ≤ 2 then (0 : ℝ) else -1) / ‖x‖) • x) :=
  exists_radial_w1p0_on_opens (U := PDE.ballOpen (0 : E2) 3) (R := 3) (by norm_num)
    (PDE.coe_ballOpen 0 3) truncConeProfile_lipschitz (by simp [truncConeProfile])
    truncConeProfile_deriv_ae

private def eccU₁ : W1p0 volume (PDE.ballOpen (0 : E2) 3) 2 :=
  exists_truncCone_w1p0.choose

private def eccU₂ : W1p0 volume (PDE.ballOpen (!₂[(1 / 2 : ℝ), 0] : E2) 1) 2 :=
  (exists_shiftedUnitCone_w1p0 (PDE.coe_ballOpen eccCenter 1)).choose

private def eccU : W1p0 volume (PDE.ballOpen (0 : E2) 3) 2 :=
  eccU₁ + W1p0.extendByZeroL ballOpen_eccentric_le_ballOpen_three eccU₂

private lemma eccU_value_grad_ae :
    (W1p.value (eccU : W1p volume (PDE.ballOpen (0 : E2) 3) 2)
      =ᵐ[volume.restrict (ball (0 : E2) 3)] shiftedPlateau eccCenter) ∧
    (W1p.gradient (eccU : W1p volume (PDE.ballOpen (0 : E2) 3) 2)
      =ᵐ[volume.restrict (ball (0 : E2) 3)]
      fun x ↦ ((if ‖x‖ ≤ 2 then (0 : ℝ) else -1) / ‖x‖) • x +
        (ball eccCenter 1).indicator
          (fun y ↦ ((-1 : ℝ) / ‖y - eccCenter‖) • (y - eccCenter)) x) :=
  eccentric_sum_value_grad_ae (PDE.coe_ballOpen 0 3) (PDE.coe_ballOpen eccCenter 1)
    ballOpen_eccentric_le_ballOpen_three eccU₁ eccU eccU₂ rfl
    exists_truncCone_w1p0.choose_spec.1 exists_truncCone_w1p0.choose_spec.2
    (exists_shiftedUnitCone_w1p0 (PDE.coe_ballOpen eccCenter 1)).choose_spec.1
    (exists_shiftedUnitCone_w1p0 (PDE.coe_ballOpen eccCenter 1)).choose_spec.2

private lemma eccU₁_value_ae :
    W1p.value (eccU₁ : W1p volume (PDE.ballOpen (0 : E2) 3) 2)
      =ᵐ[volume.restrict (ball (0 : E2) 3)] fun x ↦ min (max (3 - ‖x‖) 0) 1 :=
  EventuallyEq.trans exists_truncCone_w1p0.choose_spec.1 (Eventually.of_forall fun _ ↦ rfl)

private lemma eccU₂_value_ae :
    W1p.value (eccU₂ : W1p volume (PDE.ballOpen (!₂[(1 / 2 : ℝ), 0] : E2) 1) 2)
      =ᵐ[volume.restrict (ball (!₂[(1 / 2 : ℝ), 0] : E2) 1)]
      fun x ↦ max (1 - ‖x - (!₂[(1 / 2 : ℝ), 0] : E2)‖) 0 :=
  EventuallyEq.trans (exists_shiftedUnitCone_w1p0 (PDE.coe_ballOpen eccCenter 1)).choose_spec.1
    (Eventually.of_forall fun _ ↦ rfl)

/-- **Planar eccentric plateau-shift sharpness witness**: on `Ω = B(0, 3) ⊆ ℝ²` and
`B₁ = B(!₂[1/2, 0], 1) ⊆ Ω`, summing the truncated radial cone
`u₁(x) = min(max(3 - ‖x‖, 0), 1) ∈ W^{1,2}_0(Ω)` and the zero-extension
`W1p0.extendByZeroL ballOpen_eccentric_le_ballOpen_three u₂` of the shifted unit cone
`u₂(x) = max(1 - ‖x - !₂[1/2, 0]‖, 0)` produces `u ∈ W^{1,2}_0(Ω)` with positive support measure,
positive symmetrized Dirichlet energy, `polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) = 0`,
`0 < normalizedFlatGradientRatio hΩ u 0`, and `0 < schwarzL1Distance hΩ u`. -/
theorem exists_eccentric_plateau_polyaSzego_sharpness_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := PDE.ballOpen 0 3
    let hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) := PDE.isBounded_ballOpen 0 3
    let B₁ : Opens (EuclideanSpace ℝ (Fin 2)) :=
      PDE.ballOpen (!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1
    ∃ u : W1p0 volume Ω 2,
      (∃ (u₁ : W1p0 volume Ω 2) (u₂ : W1p0 volume B₁ 2),
        u = u₁ + W1p0.extendByZeroL ballOpen_eccentric_le_ballOpen_three u₂ ∧
        (W1p.value (u₁ : W1p volume Ω 2)
          =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 3)]
          fun x ↦ min (max (3 - ‖x‖) 0) 1) ∧
        (W1p.value (u₂ : W1p volume B₁ 2)
          =ᵐ[volume.restrict (ball (!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1)]
          fun x ↦ max (1 - ‖x - (!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖) 0)) ∧
      0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) |
        W1p.value (u : W1p volume Ω 2) x ≠ 0} ∧
      0 < (∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin 2)) _ _ _ _ _
          volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
          W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2) ∧
      polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) = 0 ∧
      0 < normalizedFlatGradientRatio hΩ u 0 ∧
      0 < schwarzL1Distance hΩ u := by
  have hS : (symmetrizedBallOpens volume (PDE.ballOpen (0 : E2) 3) : Set E2) = ball 0 3 := by
    rw [symmetrizedBallOpens_ballOpen_zero 3, PDE.coe_ballOpen]
  exact ⟨eccU, ⟨eccU₁, eccU₂, rfl, eccU₁_value_ae, eccU₂_value_ae⟩,
    eccentric_witness_core (PDE.isBounded_ballOpen 0 3) (PDE.coe_ballOpen 0 3) hS eccU
      eccU_value_grad_ae.1 eccU_value_grad_ae.2⟩

/-- **Hypothesis-sharpness of `normalizedFlatGradientRatio` in dimension `n = 2`**: omitting the
flat-gradient term from the Cianchi–Esposito–Fusco–Trombetti quantitative Pólya–Szegő inequality
renders the inequality false, because the eccentric plateau-shift witness on `B(0, 3) ⊆ ℝ²` has
`polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) = 0` while `0 < schwarzL1Distance hΩ u`. -/
theorem not_exists_schwarzL1Distance_le_polyaSzegoDeficit_rpow_two :
    ¬ ∃ s C : ℝ, 0 < s ∧ 0 < C ∧
      ∀ (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
        (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (u : W1p0 volume Ω 2),
        0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) |
          W1p.value (u : W1p volume Ω 2) x ≠ 0} →
        0 < (∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin 2))),
          ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin 2)) _ _ _ _ _
            volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
            W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2) →
        schwarzL1Distance hΩ u /
          (volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) |
              W1p.value (u : W1p volume Ω 2) x ≠ 0} *
            Real.sqrt (∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin 2))),
              ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin 2)) _ _ _ _ _
                volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
                W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2)) ≤
          C * polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) ^ s := by
  rintro ⟨s, C, hs, _, hbound⟩
  obtain ⟨u, -, hsupp, hE, hdef, -, hd⟩ :=
    exists_eccentric_plateau_polyaSzego_sharpness_witness
  have hle := hbound (PDE.ballOpen 0 3) (PDE.isBounded_ballOpen 0 3) u hsupp hE
  rw [hdef, Real.zero_rpow hs.ne', mul_zero] at hle
  exact (div_pos hd (mul_pos hsupp (Real.sqrt_pos.2 hE))).not_ge hle

end EccentricPlateauSharpness

end SobolevSymmetrization

end
