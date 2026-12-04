/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Integral.TwoCenterBipolar

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Prolate Elliptic and Dispersion Coordinate Integration in Three Dimensions

Prolate elliptic coordinate transformations `(t, s) = (p + l, p - l)`, ellipsoidal cutoff
rectification on `{p | ‖p‖ + ‖kVec - p‖ < Λ}`, monotone $C^1$ dispersion coordinate changes
`(u, w) = (φ p, φ l)` and `(x, y) = (u + w, u - w)`, and exact solid prolate ellipsoid volume and
acoustic dispersion benchmarks on `EuclideanSpace ℝ (Fin 3)`, proved under standard Lean axioms.

## Main definitions

* `MeasureTheory.ellipticToBipolar`, `MeasureTheory.bipolarToElliptic`: inverse prolate elliptic
  coordinate maps between `(p, l)` and `(t, s) = (p + l, p - l)`.
* `MeasureTheory.sqCoordJacobian`: squared-coordinate dispersion Jacobian
  `ψ u / (u * φ' (ψ u))`.
* `MeasureTheory.dispersionBipolarRegion`, `MeasureTheory.dispersionBipolarCutoffRegion`,
  `MeasureTheory.dispersionEllipticRegion`, `MeasureTheory.dispersionEllipticCutoffRegion`:
  transformed two-center domains in monotone dispersion coordinates.

## Main results

* `MeasureTheory.integrable_twoCenter_elliptic_iff`, `MeasureTheory.integral_twoCenter_elliptic`,
  `MeasureTheory.setIntegral_twoCenter_elliptic_cutoff`,
  `MeasureTheory.setIntegral_twoCenter_elliptic_cutoff_intervalIntegral`,
  `MeasureTheory.setIntegral_twoCenter_cutoff_eq_zero_of_le`: full-space and
  ellipsoidal-cutoff Bochner integral formulas in prolate elliptic coordinates.
* `MeasureTheory.setIntegral_twoCenterRegion_dispersion_bipolar`,
  `MeasureTheory.setIntegral_twoCenterRegion_dispersion_bipolar_cutoff`,
  `MeasureTheory.setIntegral_twoCenterRegion_dispersion_elliptic`,
  `MeasureTheory.setIntegral_twoCenterRegion_dispersion_elliptic_cutoff`: monotone $C^1$
  dispersion coordinate change-of-variables formulas.
* `MeasureTheory.volumeReal_twoCenter_cutoff`,
  `MeasureTheory.volumeReal_twoCenter_cutoff_eq_zero_of_le`,
  `MeasureTheory.volume_twoCenter_cutoff`,
  `MeasureTheory.setIntegral_acousticRadial_ellipsoid_volume`: exact volume
  $\frac{\pi}{6}\Lambda(\Lambda^2 - \|\mathbf{k}\|^2)$ of a solid prolate ellipsoid and acoustic
  Bogoliubov dispersion benchmark.

## References

* V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007, ISBN 978-3-540-34513-8,
  doi:10.1007/978-3-540-34514-5.
* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, Wiley, 1984.
-/

public section
noncomputable section

open Set Metric MeasureTheory intervalIntegral
open scoped Real ENNReal InnerProductSpace Topology

namespace MeasureTheory

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private def prodCLM (a b c d : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearMap.prod
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma det_prodCLM (a b c d : ℝ) : (prodCLM a b c d).det = a * d - b * c := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]; simp [prodCLM, LinearMap.toMatrix_apply]

/-! ## Prolate Elliptic Coordinates and Ellipsoidal Cutoffs -/

/-- Inverse prolate-elliptic map `(t, s) ↦ ((t + s) / 2, (t - s) / 2)`. -/
@[expose] def ellipticToBipolar (ts : ℝ × ℝ) : ℝ × ℝ :=
  ((ts.1 + ts.2) / 2, (ts.1 - ts.2) / 2)

/-- Unfolding formula for `ellipticToBipolar`. -/
lemma ellipticToBipolar_def (ts : ℝ × ℝ) :
    ellipticToBipolar ts = ((ts.1 + ts.2) / 2, (ts.1 - ts.2) / 2) := rfl

/-- First coordinate of `ellipticToBipolar ts`. -/
@[simp, grind =] lemma fst_ellipticToBipolar (ts : ℝ × ℝ) :
    (ellipticToBipolar ts).1 = (ts.1 + ts.2) / 2 := rfl

/-- Second coordinate of `ellipticToBipolar ts`. -/
@[simp, grind =] lemma snd_ellipticToBipolar (ts : ℝ × ℝ) :
    (ellipticToBipolar ts).2 = (ts.1 - ts.2) / 2 := rfl

/-- Prolate-elliptic coordinate map `(p, l) ↦ (p + l, p - l)`. -/
@[expose] def bipolarToElliptic (pl : ℝ × ℝ) : ℝ × ℝ := (pl.1 + pl.2, pl.1 - pl.2)

/-- Unfolding formula for `bipolarToElliptic`. -/
lemma bipolarToElliptic_def (pl : ℝ × ℝ) : bipolarToElliptic pl = (pl.1 + pl.2, pl.1 - pl.2) := rfl

/-- First coordinate of `bipolarToElliptic pl`. -/
@[simp, grind =] lemma fst_bipolarToElliptic (pl : ℝ × ℝ) :
    (bipolarToElliptic pl).1 = pl.1 + pl.2 := rfl

/-- Second coordinate of `bipolarToElliptic pl`. -/
@[simp, grind =] lemma snd_bipolarToElliptic (pl : ℝ × ℝ) :
    (bipolarToElliptic pl).2 = pl.1 - pl.2 := rfl

/-- `bipolarToElliptic` is a left inverse to `ellipticToBipolar`. -/
@[simp, grind =] theorem bipolarToElliptic_ellipticToBipolar (ts : ℝ × ℝ) :
    bipolarToElliptic (ellipticToBipolar ts) = ts :=
  Prod.ext (by dsimp [bipolarToElliptic, ellipticToBipolar]; ring)
    (by dsimp [bipolarToElliptic, ellipticToBipolar]; ring)

/-- `ellipticToBipolar` is a left inverse to `bipolarToElliptic`. -/
@[simp, grind =] theorem ellipticToBipolar_bipolarToElliptic (pl : ℝ × ℝ) :
    ellipticToBipolar (bipolarToElliptic pl) = pl :=
  Prod.ext (by dsimp [bipolarToElliptic, ellipticToBipolar]; ring)
    (by dsimp [bipolarToElliptic, ellipticToBipolar]; ring)

/-- `bipolarToElliptic` is a left inverse of `ellipticToBipolar`. -/
theorem leftInverse_bipolarToElliptic :
    Function.LeftInverse bipolarToElliptic ellipticToBipolar := bipolarToElliptic_ellipticToBipolar

/-- `bipolarToElliptic` is a right inverse of `ellipticToBipolar`. -/
theorem rightInverse_bipolarToElliptic :
    Function.RightInverse bipolarToElliptic ellipticToBipolar := ellipticToBipolar_bipolarToElliptic

/-- `ellipticToBipolar` is bijective on `ℝ × ℝ`. -/
theorem bijective_ellipticToBipolar : Function.Bijective ellipticToBipolar :=
  ⟨leftInverse_bipolarToElliptic.injective, rightInverse_bipolarToElliptic.surjective⟩

/-- `bipolarToElliptic` is bijective on `ℝ × ℝ`. -/
theorem bijective_bipolarToElliptic : Function.Bijective bipolarToElliptic :=
  ⟨rightInverse_bipolarToElliptic.injective, leftInverse_bipolarToElliptic.surjective⟩

private lemma continuous_ellipticToBipolar : Continuous ellipticToBipolar :=
  ((continuous_fst.add continuous_snd).div_const 2).prodMk
    ((continuous_fst.sub continuous_snd).div_const 2)

private lemma hasFDerivAt_ellipticToBipolar (ts : ℝ × ℝ) :
    HasFDerivAt ellipticToBipolar (prodCLM (1 / 2) (1 / 2) (1 / 2) (-(1 / 2))) ts := by
  have heq : ellipticToBipolar = prodCLM (1 / 2) (1 / 2) (1 / 2) (-(1 / 2)) :=
    funext fun q ↦ Prod.ext (by simp [ellipticToBipolar_def, prodCLM]; ring)
      (by simp [ellipticToBipolar_def, prodCLM]; ring)
  rw [heq]; exact (prodCLM (1 / 2) (1 / 2) (1 / 2) (-(1 / 2))).hasFDerivAt

private lemma abs_det_ellipticToBipolar :
    |(prodCLM (1 / 2) (1 / 2) (1 / 2) (-(1 / 2))).det| = 1 / 2 := by rw [det_prodCLM]; norm_num

/-- Membership of `ellipticToBipolar ts` in `twoCenterRegion k` is `(k, ∞) × (-k, k)`. -/
@[grind =] theorem ellipticToBipolar_mem_twoCenterRegion_iff (k : ℝ) (ts : ℝ × ℝ) :
    ellipticToBipolar ts ∈ twoCenterRegion k ↔ ts ∈ Set.Ioi k ×ˢ Set.Ioo (-k) k := by
  rw [mem_twoCenterRegion_iff, fst_ellipticToBipolar, snd_ellipticToBipolar,
    show (ts.1 + ts.2) / 2 - (ts.1 - ts.2) / 2 = ts.2 by ring,
    show (ts.1 + ts.2) / 2 + (ts.1 - ts.2) / 2 = ts.1 by ring,
    Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo, abs_lt, and_comm]

/-- `ellipticToBipolar` maps `(k, ∞) × (-k, k)` onto `twoCenterRegion k`. -/
theorem image_ellipticToBipolar_twoCenter (k : ℝ) :
    ellipticToBipolar '' (Set.Ioi k ×ˢ Set.Ioo (-k) k) = twoCenterRegion k := by
  ext pl; refine ⟨?_, fun hpl ↦ ⟨bipolarToElliptic pl, ?_, ellipticToBipolar_bipolarToElliptic pl⟩⟩
  · rintro ⟨ts, hts, rfl⟩; exact (ellipticToBipolar_mem_twoCenterRegion_iff k ts).mpr hts
  · rwa [← ellipticToBipolar_mem_twoCenterRegion_iff, ellipticToBipolar_bipolarToElliptic]

/-- `ellipticToBipolar` maps `(k, Λ) × (-k, k)` onto `{q ∈ twoCenterRegion k | q.1 + q.2 < Λ}`. -/
theorem image_ellipticToBipolar_cutoff (k Λ : ℝ) :
    ellipticToBipolar '' (Set.Ioo k Λ ×ˢ Set.Ioo (-k) k) =
      {q ∈ twoCenterRegion k | q.1 + q.2 < Λ} := by
  ext pl; constructor
  · rintro ⟨ts, ⟨⟨ht1, ht2⟩, hs⟩, rfl⟩
    exact ⟨(ellipticToBipolar_mem_twoCenterRegion_iff k ts).mpr ⟨ht1, hs⟩,
      by simp only [fst_ellipticToBipolar, snd_ellipticToBipolar]; linarith⟩
  · rintro ⟨hpl, hsum⟩
    have hmem : bipolarToElliptic pl ∈ Set.Ioi k ×ˢ Set.Ioo (-k) k := by
      rwa [← ellipticToBipolar_mem_twoCenterRegion_iff, ellipticToBipolar_bipolarToElliptic]
    exact ⟨bipolarToElliptic pl, ⟨⟨hmem.1, hsum⟩, hmem.2⟩, ellipticToBipolar_bipolarToElliptic pl⟩

/-- For `Λ ≤ ‖kVec‖`, the prolate ellipsoidal cutoff `{p | ‖p‖ + ‖kVec - p‖ < Λ}` is empty. -/
theorem twoCenter_cutoff_eq_empty_of_le {kVec : E3} {Λ : ℝ} (hΛ : Λ ≤ ‖kVec‖) :
    {p : E3 | ‖p‖ + ‖kVec - p‖ < Λ} = ∅ := by
  ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
  calc Λ ≤ ‖kVec‖ := hΛ
    _ = ‖p + (kVec - p)‖ := by rw [add_sub_cancel]
    _ ≤ ‖p‖ + ‖kVec - p‖ := norm_add_le p (kVec - p)

section ProlateElliptic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For `Λ ≤ ‖kVec‖`, every two-center integral over `{p | ‖p‖ + ‖kVec - p‖ < Λ}` vanishes. -/
theorem setIntegral_twoCenter_cutoff_eq_zero_of_le {kVec : E3} {Λ : ℝ} (hΛ : Λ ≤ ‖kVec‖)
    (F : ℝ × ℝ → E) :
    (∫ p in {p : E3 | ‖p‖ + ‖kVec - p‖ < Λ}, F (‖p‖, ‖kVec - p‖)) = 0 := by
  rw [twoCenter_cutoff_eq_empty_of_le hΛ, setIntegral_empty]

private lemma elliptic_image_eq {k : ℝ} (hk0 : k ≠ 0) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (F : ℝ × ℝ → E) :
    (IntegrableOn (fun q : ℝ × ℝ ↦ (q.1 * q.2) • F q) (ellipticToBipolar '' S) volume ↔
      IntegrableOn (fun q : ℝ × ℝ ↦ (q.1 ^ 2 - q.2 ^ 2) • F (ellipticToBipolar q)) S volume) ∧
    (∫ q in ellipticToBipolar '' S, (2 * π * q.1 * q.2 / k) • F q) =
      ∫ q in S, (π * (q.1 ^ 2 - q.2 ^ 2) / (4 * k)) • F (ellipticToBipolar q) := by
  have hfd (q : ℝ × ℝ) (_ : q ∈ S) := (hasFDerivAt_ellipticToBipolar q).hasFDerivWithinAt (s := S)
  have hinj := bijective_ellipticToBipolar.injective.injOn (s := S)
  refine ⟨?_, ?_⟩
  · rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hfd hinj,
      integrableOn_congr_fun (g := fun q : ℝ × ℝ ↦
        (1 / 8 : ℝ) • ((q.1 ^ 2 - q.2 ^ 2) • F (ellipticToBipolar q))) (fun q _ ↦ by
        dsimp only; rw [abs_det_ellipticToBipolar, fst_ellipticToBipolar, snd_ellipticToBipolar,
          smul_smul, smul_smul]; congr 1; ring) hS]
    exact integrable_smul_iff (by norm_num : (1 / 8 : ℝ) ≠ 0) _
  · rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS hfd hinj]
    refine setIntegral_congr_fun hS fun q _ ↦ ?_
    rw [abs_det_ellipticToBipolar, fst_ellipticToBipolar, snd_ellipticToBipolar, smul_smul]
    congr 1; field_simp [hk0]; ring

private lemma elliptic_fubini {k : ℝ} {A B : Set ℝ} (hAB : MeasurableSet (A ×ˢ B)) {F : ℝ × ℝ → E}
    (h : IntegrableOn (fun q : ℝ × ℝ ↦ (q.1 ^ 2 - q.2 ^ 2) • F (ellipticToBipolar q))
      (A ×ˢ B) volume) :
    (∫ q in A ×ˢ B, (π * (q.1 ^ 2 - q.2 ^ 2) / (4 * k)) • F (ellipticToBipolar q)) =
      ∫ t in A, ∫ s in B, (π * (t ^ 2 - s ^ 2) / (4 * k)) • F ((t + s) / 2, (t - s) / 2) := by
  have h1 : IntegrableOn
      (fun q : ℝ × ℝ ↦ (π / (4 * k)) • ((q.1 ^ 2 - q.2 ^ 2) • F (ellipticToBipolar q)))
      (A ×ˢ B) volume := h.smul (π / (4 * k))
  have hprod : IntegrableOn
      (fun q : ℝ × ℝ ↦ (π * (q.1 ^ 2 - q.2 ^ 2) / (4 * k)) • F (ellipticToBipolar q))
      (A ×ˢ B) volume :=
    h1.congr_fun (fun _ _ ↦ by dsimp only; rw [smul_smul]; congr 1; ring) hAB
  rw [Measure.volume_eq_prod] at hprod ⊢; exact setIntegral_prod _ hprod

/-- Integrability characterization in prolate elliptic coordinates `(t, s) = (p + l, p - l)`. -/
theorem integrable_twoCenter_elliptic_iff {kVec : E3} (hk : kVec ≠ 0) (F : ℝ × ℝ → E) :
    Integrable (fun p : E3 ↦ F (‖p‖, ‖kVec - p‖)) volume ↔
      IntegrableOn (fun q : ℝ × ℝ ↦ (q.1 ^ 2 - q.2 ^ 2) • F (ellipticToBipolar q))
        (Set.Ioi ‖kVec‖ ×ˢ Set.Ioo (-‖kVec‖) ‖kVec‖) volume := by
  rw [integrable_twoCenter_bipolar_iff hk F, ← image_ellipticToBipolar_twoCenter ‖kVec‖]
  exact (elliptic_image_eq (norm_ne_zero_iff.mpr hk) (measurableSet_Ioi.prod measurableSet_Ioo) F).1

/-- Integrability characterization on `{p | ‖p‖ + ‖kVec - p‖ < Λ}` in prolate elliptic
coordinates. -/
theorem integrableOn_twoCenter_elliptic_cutoff_iff {kVec : E3} (hk : kVec ≠ 0) (Λ : ℝ)
    (F : ℝ × ℝ → E) :
    IntegrableOn (fun p : E3 ↦ F (‖p‖, ‖kVec - p‖)) {p : E3 | ‖p‖ + ‖kVec - p‖ < Λ} volume ↔
      IntegrableOn (fun q : ℝ × ℝ ↦ (q.1 ^ 2 - q.2 ^ 2) • F (ellipticToBipolar q))
        (Set.Ioo ‖kVec‖ Λ ×ˢ Set.Ioo (-‖kVec‖) ‖kVec‖) volume := by
  rw [integrableOn_twoCenter_bipolar_cutoff_iff hk Λ F, ← image_ellipticToBipolar_cutoff ‖kVec‖ Λ]
  exact (elliptic_image_eq (norm_ne_zero_iff.mpr hk) (measurableSet_Ioo.prod measurableSet_Ioo) F).1

/-- Exact two-center Bochner integral formula in prolate elliptic coordinates on
`(‖kVec‖, ∞) × (-‖kVec‖, ‖kVec‖)`. -/
theorem integral_twoCenter_elliptic {kVec : E3} (hk : kVec ≠ 0) (F : ℝ × ℝ → E) :
    (∫ p : E3, F (‖p‖, ‖kVec - p‖)) =
      ∫ q in Set.Ioi ‖kVec‖ ×ˢ Set.Ioo (-‖kVec‖) ‖kVec‖,
        (π * (q.1 ^ 2 - q.2 ^ 2) / (4 * ‖kVec‖)) • F (ellipticToBipolar q) := by
  rw [integral_twoCenter_bipolar hk F, ← image_ellipticToBipolar_twoCenter ‖kVec‖]
  exact (elliptic_image_eq (norm_ne_zero_iff.mpr hk) (measurableSet_Ioi.prod measurableSet_Ioo) F).2

/-- Iterated prolate elliptic Bochner integral formula for integrable two-center functions. -/
theorem integral_twoCenter_elliptic_iterated {kVec : E3} (hk : kVec ≠ 0) {F : ℝ × ℝ → E}
    (hF : Integrable (fun p : E3 ↦ F (‖p‖, ‖kVec - p‖)) volume) :
    (∫ p : E3, F (‖p‖, ‖kVec - p‖)) =
      ∫ t in Set.Ioi ‖kVec‖, ∫ s in Set.Ioo (-‖kVec‖) ‖kVec‖,
        (π * (t ^ 2 - s ^ 2) / (4 * ‖kVec‖)) • F ((t + s) / 2, (t - s) / 2) :=
  (integral_twoCenter_elliptic hk F).trans (elliptic_fubini
    (measurableSet_Ioi.prod measurableSet_Ioo) ((integrable_twoCenter_elliptic_iff hk F).mp hF))

/-- Exact ellipsoidal-cutoff two-center Bochner integral formula in prolate elliptic coordinates on
`(‖kVec‖, Λ) × (-‖kVec‖, ‖kVec‖)`. -/
theorem setIntegral_twoCenter_elliptic_cutoff {kVec : E3} (hk : kVec ≠ 0) (Λ : ℝ)
    (F : ℝ × ℝ → E) :
    (∫ p in {p : E3 | ‖p‖ + ‖kVec - p‖ < Λ}, F (‖p‖, ‖kVec - p‖)) =
      ∫ q in Set.Ioo ‖kVec‖ Λ ×ˢ Set.Ioo (-‖kVec‖) ‖kVec‖,
        (π * (q.1 ^ 2 - q.2 ^ 2) / (4 * ‖kVec‖)) • F (ellipticToBipolar q) := by
  rw [setIntegral_twoCenter_bipolar_cutoff hk Λ F, ← image_ellipticToBipolar_cutoff ‖kVec‖ Λ]
  exact (elliptic_image_eq (norm_ne_zero_iff.mpr hk) (measurableSet_Ioo.prod measurableSet_Ioo) F).2

/-- Iterated open-interval prolate elliptic Bochner integral formula on
`{p | ‖p‖ + ‖kVec - p‖ < Λ}` for integrable functions. -/
theorem setIntegral_twoCenter_elliptic_cutoff_iterated {kVec : E3} (hk : kVec ≠ 0) (Λ : ℝ)
    {F : ℝ × ℝ → E} (hF : IntegrableOn (fun p : E3 ↦ F (‖p‖, ‖kVec - p‖))
      {p : E3 | ‖p‖ + ‖kVec - p‖ < Λ} volume) :
    (∫ p in {p : E3 | ‖p‖ + ‖kVec - p‖ < Λ}, F (‖p‖, ‖kVec - p‖)) =
      ∫ t in Set.Ioo ‖kVec‖ Λ, ∫ s in Set.Ioo (-‖kVec‖) ‖kVec‖,
        (π * (t ^ 2 - s ^ 2) / (4 * ‖kVec‖)) • F ((t + s) / 2, (t - s) / 2) :=
  (setIntegral_twoCenter_elliptic_cutoff hk Λ F).trans (elliptic_fubini
    (measurableSet_Ioo.prod measurableSet_Ioo)
    ((integrableOn_twoCenter_elliptic_cutoff_iff hk Λ F).mp hF))

/-- Oriented `intervalIntegral` prolate elliptic Bochner integral formula on
`{p | ‖p‖ + ‖kVec - p‖ < Λ}` for integrable functions and `‖kVec‖ ≤ Λ`. -/
theorem setIntegral_twoCenter_elliptic_cutoff_intervalIntegral {kVec : E3} (hk : kVec ≠ 0) {Λ : ℝ}
    (hΛ : ‖kVec‖ ≤ Λ) {F : ℝ × ℝ → E} (hF : IntegrableOn (fun p : E3 ↦ F (‖p‖, ‖kVec - p‖))
      {p : E3 | ‖p‖ + ‖kVec - p‖ < Λ} volume) :
    (∫ p in {p : E3 | ‖p‖ + ‖kVec - p‖ < Λ}, F (‖p‖, ‖kVec - p‖)) =
      ∫ t in ‖kVec‖..Λ, ∫ s in (-‖kVec‖)..‖kVec‖,
        (π * (t ^ 2 - s ^ 2) / (4 * ‖kVec‖)) • F ((t + s) / 2, (t - s) / 2) := by
  rw [setIntegral_twoCenter_elliptic_cutoff_iterated hk Λ hF,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hΛ]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [norm_nonneg kVec])]

end ProlateElliptic

/-! ## Monotone Dispersion Coordinate Transformations -/

/-- Squared-coordinate dispersion Jacobian `ψ u / (u * φ' (ψ u)) = d(ψ(u)²)/d(u²)`. -/
@[expose] def sqCoordJacobian (ψ φ' : ℝ → ℝ) (u : ℝ) : ℝ := ψ u / (u * φ' (ψ u))

/-- Unfolding formula for `sqCoordJacobian`. -/
lemma sqCoordJacobian_def (ψ φ' : ℝ → ℝ) (u : ℝ) :
    sqCoordJacobian ψ φ' u = ψ u / (u * φ' (ψ u)) := rfl

/-- Transformed two-center bipolar domain in dispersion coordinates `(u, w) = (φ p, φ l)`. -/
@[expose] def dispersionBipolarRegion (ψ : ℝ → ℝ) (k : ℝ) : Set (ℝ × ℝ) :=
  {uw | 0 < uw.1 ∧ 0 < uw.2 ∧ (ψ uw.1, ψ uw.2) ∈ twoCenterRegion k}

/-- Unfolding formula for `dispersionBipolarRegion`. -/
lemma dispersionBipolarRegion_def (ψ : ℝ → ℝ) (k : ℝ) :
    dispersionBipolarRegion ψ k =
      {uw : ℝ × ℝ | 0 < uw.1 ∧ 0 < uw.2 ∧ (ψ uw.1, ψ uw.2) ∈ twoCenterRegion k} := rfl

/-- Membership characterization for `dispersionBipolarRegion`. -/
@[simp, grind =] lemma mem_dispersionBipolarRegion_iff (ψ : ℝ → ℝ) (k : ℝ) (uw : ℝ × ℝ) :
    uw ∈ dispersionBipolarRegion ψ k ↔
      0 < uw.1 ∧ 0 < uw.2 ∧ (ψ uw.1, ψ uw.2) ∈ twoCenterRegion k := Iff.rfl

/-- Cutoff transformed two-center bipolar domain
`{uw ∈ dispersionBipolarRegion ψ k | ψ uw.1 + ψ uw.2 < Λ}`. -/
@[expose] def dispersionBipolarCutoffRegion (ψ : ℝ → ℝ) (k Λ : ℝ) : Set (ℝ × ℝ) :=
  {uw | uw ∈ dispersionBipolarRegion ψ k ∧ ψ uw.1 + ψ uw.2 < Λ}

/-- Unfolding formula for `dispersionBipolarCutoffRegion`. -/
lemma dispersionBipolarCutoffRegion_def (ψ : ℝ → ℝ) (k Λ : ℝ) :
    dispersionBipolarCutoffRegion ψ k Λ =
      {uw : ℝ × ℝ | uw ∈ dispersionBipolarRegion ψ k ∧ ψ uw.1 + ψ uw.2 < Λ} := rfl

/-- Membership characterization for `dispersionBipolarCutoffRegion`. -/
@[simp, grind =] lemma mem_dispersionBipolarCutoffRegion_iff (ψ : ℝ → ℝ) (k Λ : ℝ) (uw : ℝ × ℝ) :
    uw ∈ dispersionBipolarCutoffRegion ψ k Λ ↔
      uw ∈ dispersionBipolarRegion ψ k ∧ ψ uw.1 + ψ uw.2 < Λ := Iff.rfl

/-- Transformed two-center sum-and-difference dispersion domain `(x, y) = (u + w, u - w)`. -/
@[expose] def dispersionEllipticRegion (ψ : ℝ → ℝ) (k : ℝ) : Set (ℝ × ℝ) :=
  {xy | ellipticToBipolar xy ∈ dispersionBipolarRegion ψ k}

/-- Unfolding formula for `dispersionEllipticRegion`. -/
lemma dispersionEllipticRegion_def (ψ : ℝ → ℝ) (k : ℝ) :
    dispersionEllipticRegion ψ k =
      {xy : ℝ × ℝ | ellipticToBipolar xy ∈ dispersionBipolarRegion ψ k} := rfl

/-- Membership characterization for `dispersionEllipticRegion`. -/
@[simp, grind =] lemma mem_dispersionEllipticRegion_iff (ψ : ℝ → ℝ) (k : ℝ) (xy : ℝ × ℝ) :
    xy ∈ dispersionEllipticRegion ψ k ↔ ellipticToBipolar xy ∈ dispersionBipolarRegion ψ k :=
  Iff.rfl

/-- Cutoff transformed two-center sum-and-difference dispersion domain. -/
@[expose] def dispersionEllipticCutoffRegion (ψ : ℝ → ℝ) (k Λ : ℝ) : Set (ℝ × ℝ) :=
  {xy | ellipticToBipolar xy ∈ dispersionBipolarCutoffRegion ψ k Λ}

/-- Unfolding formula for `dispersionEllipticCutoffRegion`. -/
lemma dispersionEllipticCutoffRegion_def (ψ : ℝ → ℝ) (k Λ : ℝ) :
    dispersionEllipticCutoffRegion ψ k Λ =
      {xy : ℝ × ℝ | ellipticToBipolar xy ∈ dispersionBipolarCutoffRegion ψ k Λ} := rfl

/-- Membership characterization for `dispersionEllipticCutoffRegion`. -/
@[simp, grind =] lemma mem_dispersionEllipticCutoffRegion_iff (ψ : ℝ → ℝ) (k Λ : ℝ) (xy : ℝ × ℝ) :
    xy ∈ dispersionEllipticCutoffRegion ψ k Λ ↔
      ellipticToBipolar xy ∈ dispersionBipolarCutoffRegion ψ k Λ := Iff.rfl

private lemma measurableSet_twoCenterCutoff (k Λ : ℝ) :
    MeasurableSet {q ∈ twoCenterRegion k | q.1 + q.2 < Λ} :=
  (measurableSet_twoCenterRegion k).inter
    (isOpen_lt (continuous_fst.add continuous_snd) continuous_const).measurableSet

section DispersionCoords
variable {φ ψ φ' : ℝ → ℝ}

/-- `Prod.map φ φ` maps `twoCenterRegion k` bijectively onto `dispersionBipolarRegion ψ k`. -/
theorem image_prodMap_twoCenterRegion_eq (hφ0 : φ 0 = 0) (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hψφ : ∀ r ≥ 0, ψ (φ r) = r) (hφψ : ∀ u ≥ 0, φ (ψ u) = u) (k : ℝ) :
    Prod.map φ φ '' twoCenterRegion k = dispersionBipolarRegion ψ k := by
  ext ⟨u, w⟩; constructor
  · rintro ⟨⟨p, l⟩, hpl, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨hp, hl, _⟩ := pos_of_mem_twoCenterRegion hpl
    exact ⟨hφ0 ▸ hφ_mono (le_refl 0) hp.le hp, hφ0 ▸ hφ_mono (le_refl 0) hl.le hl,
      by rwa [hψφ p hp.le, hψφ l hl.le]⟩
  · rintro ⟨hu, hw, hψ⟩; exact ⟨(ψ u, ψ w), hψ, Prod.ext (hφψ u hu.le) (hφψ w hw.le)⟩

/-- `Prod.map φ φ` maps `{q ∈ twoCenterRegion k | q.1 + q.2 < Λ}` onto
`dispersionBipolarCutoffRegion ψ k Λ`. -/
theorem image_prodMap_twoCenterCutoff_eq (hφ0 : φ 0 = 0)
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hψφ : ∀ r ≥ 0, ψ (φ r) = r)
    (hφψ : ∀ u ≥ 0, φ (ψ u) = u) (k Λ : ℝ) :
    Prod.map φ φ '' {q ∈ twoCenterRegion k | q.1 + q.2 < Λ} =
      dispersionBipolarCutoffRegion ψ k Λ := by
  ext ⟨u, w⟩; constructor
  · rintro ⟨⟨p, l⟩, ⟨hpl, hsum⟩, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨hp, hl, _⟩ := pos_of_mem_twoCenterRegion hpl
    exact ⟨⟨hφ0 ▸ hφ_mono (le_refl 0) hp.le hp, hφ0 ▸ hφ_mono (le_refl 0) hl.le hl,
      by rwa [hψφ p hp.le, hψφ l hl.le]⟩, by rwa [hψφ p hp.le, hψφ l hl.le]⟩
  · rintro ⟨⟨hu, hw, hψ⟩, hsum⟩
    exact ⟨(ψ u, ψ w), ⟨hψ, hsum⟩, Prod.ext (hφψ u hu.le) (hφψ w hw.le)⟩

private lemma injOn_prodMap_twoCenter (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (k : ℝ) :
    Set.InjOn (Prod.map φ φ) (twoCenterRegion k) := by
  rintro ⟨p₁, l₁⟩ h₁ ⟨p₂, l₂⟩ h₂ heq
  obtain ⟨hp₁, hl₁, _⟩ := pos_of_mem_twoCenterRegion h₁
  obtain ⟨hp₂, hl₂, _⟩ := pos_of_mem_twoCenterRegion h₂
  exact Prod.ext (hφ_mono.injOn hp₁.le hp₂.le (congrArg Prod.fst heq))
    (hφ_mono.injOn hl₁.le hl₂.le (congrArg Prod.snd heq))

private lemma hasFDerivAt_prodMap_disp (hφ' : ∀ r > 0, HasDerivAt φ (φ' r) r ∧ 0 < φ' r)
    {q : ℝ × ℝ} (hp : 0 < q.1) (hl : 0 < q.2) :
    HasFDerivAt (Prod.map φ φ) (prodCLM (φ' q.1) 0 0 (φ' q.2)) q :=
  (((hφ' q.1 hp).1.comp_hasFDerivAt q hasFDerivAt_fst).prodMk
    ((hφ' q.2 hl).1.comp_hasFDerivAt q hasFDerivAt_snd)).congr_fderiv
    (ContinuousLinearMap.ext fun u ↦ by ext <;> simp [prodCLM, mul_comm])

private lemma measurableSet_prodMap_sub (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hφ' : ∀ r > 0, HasDerivAt φ (φ' r) r ∧ 0 < φ' r) {k : ℝ} {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) (hsub : S ⊆ twoCenterRegion k) : MeasurableSet (Prod.map φ φ '' S) :=
  measurable_image_of_fderivWithin hS
    (fun _ hq ↦ (hasFDerivAt_prodMap_disp hφ' (pos_of_mem_twoCenterRegion (hsub hq)).1
      (pos_of_mem_twoCenterRegion (hsub hq)).2.1).hasFDerivWithinAt)
    ((injOn_prodMap_twoCenter hφ_mono k).mono hsub)

/-- `dispersionBipolarRegion ψ k` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_dispersionBipolarRegion (hφ0 : φ 0 = 0)
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hψφ : ∀ r ≥ 0, ψ (φ r) = r)
    (hφψ : ∀ u ≥ 0, φ (ψ u) = u) (hφ' : ∀ r > 0, HasDerivAt φ (φ' r) r ∧ 0 < φ' r) (k : ℝ) :
    MeasurableSet (dispersionBipolarRegion ψ k) :=
  image_prodMap_twoCenterRegion_eq hφ0 hφ_mono hψφ hφψ k ▸
    measurableSet_prodMap_sub hφ_mono hφ' (measurableSet_twoCenterRegion k) Subset.rfl

/-- `dispersionBipolarCutoffRegion ψ k Λ` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_dispersionBipolarCutoffRegion (hφ0 : φ 0 = 0)
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hψφ : ∀ r ≥ 0, ψ (φ r) = r)
    (hφψ : ∀ u ≥ 0, φ (ψ u) = u) (hφ' : ∀ r > 0, HasDerivAt φ (φ' r) r ∧ 0 < φ' r) (k Λ : ℝ) :
    MeasurableSet (dispersionBipolarCutoffRegion ψ k Λ) :=
  image_prodMap_twoCenterCutoff_eq hφ0 hφ_mono hψφ hφψ k Λ ▸
    measurableSet_prodMap_sub hφ_mono hφ' (measurableSet_twoCenterCutoff k Λ) fun _ h ↦ h.1

/-- `dispersionEllipticRegion ψ k` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_dispersionEllipticRegion (hφ0 : φ 0 = 0)
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hψφ : ∀ r ≥ 0, ψ (φ r) = r)
    (hφψ : ∀ u ≥ 0, φ (ψ u) = u) (hφ' : ∀ r > 0, HasDerivAt φ (φ' r) r ∧ 0 < φ' r) (k : ℝ) :
    MeasurableSet (dispersionEllipticRegion ψ k) :=
  continuous_ellipticToBipolar.measurable
    (measurableSet_dispersionBipolarRegion hφ0 hφ_mono hψφ hφψ hφ' k)

/-- `dispersionEllipticCutoffRegion ψ k Λ` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_dispersionEllipticCutoffRegion (hφ0 : φ 0 = 0)
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hψφ : ∀ r ≥ 0, ψ (φ r) = r)
    (hφψ : ∀ u ≥ 0, φ (ψ u) = u) (hφ' : ∀ r > 0, HasDerivAt φ (φ' r) r ∧ 0 < φ' r) (k Λ : ℝ) :
    MeasurableSet (dispersionEllipticCutoffRegion ψ k Λ) :=
  continuous_ellipticToBipolar.measurable
    (measurableSet_dispersionBipolarCutoffRegion hφ0 hφ_mono hψφ hφψ hφ' k Λ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma dispersion_bipolar_sub_eq (hφ0 : φ 0 = 0) (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hψφ : ∀ r ≥ 0, ψ (φ r) = r) (hφ' : ∀ r > 0, HasDerivAt φ (φ' r) r ∧ 0 < φ' r)
    {k : ℝ} (hk : 0 < k) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (hsub : S ⊆ twoCenterRegion k)
    (F : ℝ × ℝ → E) :
    (IntegrableOn (fun q : ℝ × ℝ ↦ (2 * π * q.1 * q.2 / k) • F q) S volume ↔
      IntegrableOn (fun uw : ℝ × ℝ ↦ (2 * π / k * uw.1 * uw.2 * sqCoordJacobian ψ φ' uw.1 *
        sqCoordJacobian ψ φ' uw.2) • F (ψ uw.1, ψ uw.2)) (Prod.map φ φ '' S) volume) ∧
    (∫ q in S, (2 * π * q.1 * q.2 / k) • F q) = ∫ uw in Prod.map φ φ '' S,
      (2 * π / k * uw.1 * uw.2 * sqCoordJacobian ψ φ' uw.1 * sqCoordJacobian ψ φ' uw.2) •
        F (ψ uw.1, ψ uw.2) := by
  have hj (q : ℝ × ℝ) (hq : q ∈ S) :
      |(prodCLM (φ' q.1) 0 0 (φ' q.2)).det| • ((2 * π / k * (Prod.map φ φ q).1 *
        (Prod.map φ φ q).2 * sqCoordJacobian ψ φ' (Prod.map φ φ q).1 *
        sqCoordJacobian ψ φ' (Prod.map φ φ q).2) •
        F (ψ (Prod.map φ φ q).1, ψ (Prod.map φ φ q).2)) = (2 * π * q.1 * q.2 / k) • F q := by
    obtain ⟨hp, hl, _⟩ := pos_of_mem_twoCenterRegion (hsub hq)
    have hu : 0 < φ q.1 := hφ0 ▸ hφ_mono (le_refl 0) hp.le hp
    have hw : 0 < φ q.2 := hφ0 ▸ hφ_mono (le_refl 0) hl.le hl
    have hd1 : 0 < φ' q.1 := (hφ' q.1 hp).2; have hd2 : 0 < φ' q.2 := (hφ' q.2 hl).2
    have hdet : |(prodCLM (φ' q.1) 0 0 (φ' q.2)).det| = φ' q.1 * φ' q.2 := by
      rw [det_prodCLM, mul_zero, sub_zero, abs_of_pos (mul_pos hd1 hd2)]
    dsimp only [Prod.map, sqCoordJacobian]; rw [hdet, hψφ q.1 hp.le, hψφ q.2 hl.le, smul_smul]
    congr 1; field_simp [hk.ne', hu.ne', hw.ne', hd1.ne', hd2.ne']
  have hfd (q : ℝ × ℝ) (hq : q ∈ S) := (hasFDerivAt_prodMap_disp hφ'
    (pos_of_mem_twoCenterRegion (hsub hq)).1
    (pos_of_mem_twoCenterRegion (hsub hq)).2.1).hasFDerivWithinAt (s := S)
  have hinj := (injOn_prodMap_twoCenter hφ_mono k).mono hsub
  refine ⟨?_, ?_⟩
  · rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hfd hinj]
    exact (integrableOn_congr_fun hj hS).symm
  · rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS hfd hinj]
    exact (setIntegral_congr_fun hS hj).symm

/-- Integrability equivalence for `(u, w) = (φ p, φ l)` on `twoCenterRegion k`. -/
theorem integrableOn_twoCenterRegion_dispersion_bipolar_iff (hφ0 : φ 0 = 0)
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hψφ : ∀ r ≥ 0, ψ (φ r) = r)
    (hφψ : ∀ u ≥ 0, φ (ψ u) = u) (hφ' : ∀ r > 0, HasDerivAt φ (φ' r) r ∧ 0 < φ' r)
    {k : ℝ} (hk : 0 < k) (F : ℝ × ℝ → E) :
    IntegrableOn (fun q : ℝ × ℝ ↦ (2 * π * q.1 * q.2 / k) • F q) (twoCenterRegion k) volume ↔
      IntegrableOn (fun uw : ℝ × ℝ ↦ (2 * π / k * uw.1 * uw.2 * sqCoordJacobian ψ φ' uw.1 *
        sqCoordJacobian ψ φ' uw.2) • F (ψ uw.1, ψ uw.2)) (dispersionBipolarRegion ψ k) volume :=
  image_prodMap_twoCenterRegion_eq hφ0 hφ_mono hψφ hφψ k ▸
    (dispersion_bipolar_sub_eq hφ0 hφ_mono hψφ hφ' hk (measurableSet_twoCenterRegion k)
      Subset.rfl F).1

/-- Exact 2D Bochner integral formula in `(u, w) = (φ p, φ l)` dispersion coordinates. -/
theorem setIntegral_twoCenterRegion_dispersion_bipolar (hφ0 : φ 0 = 0)
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hψφ : ∀ r ≥ 0, ψ (φ r) = r)
    (hφψ : ∀ u ≥ 0, φ (ψ u) = u) (hφ' : ∀ r > 0, HasDerivAt φ (φ' r) r ∧ 0 < φ' r)
    {k : ℝ} (hk : 0 < k) (F : ℝ × ℝ → E) :
    (∫ q in twoCenterRegion k, (2 * π * q.1 * q.2 / k) • F q) =
      ∫ uw in dispersionBipolarRegion ψ k, (2 * π / k * uw.1 * uw.2 * sqCoordJacobian ψ φ' uw.1 *
        sqCoordJacobian ψ φ' uw.2) • F (ψ uw.1, ψ uw.2) :=
  image_prodMap_twoCenterRegion_eq hφ0 hφ_mono hψφ hφψ k ▸
    (dispersion_bipolar_sub_eq hφ0 hφ_mono hψφ hφ' hk (measurableSet_twoCenterRegion k)
      Subset.rfl F).2

/-- Integrability equivalence for `(u, w) = (φ p, φ l)` on
`{q ∈ twoCenterRegion k | q.1 + q.2 < Λ}`. -/
theorem integrableOn_twoCenterRegion_dispersion_bipolar_cutoff_iff (hφ0 : φ 0 = 0)
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hψφ : ∀ r ≥ 0, ψ (φ r) = r)
    (hφψ : ∀ u ≥ 0, φ (ψ u) = u) (hφ' : ∀ r > 0, HasDerivAt φ (φ' r) r ∧ 0 < φ' r)
    {k : ℝ} (hk : 0 < k) (Λ : ℝ) (F : ℝ × ℝ → E) :
    IntegrableOn (fun q : ℝ × ℝ ↦ (2 * π * q.1 * q.2 / k) • F q)
        {q ∈ twoCenterRegion k | q.1 + q.2 < Λ} volume ↔
      IntegrableOn (fun uw : ℝ × ℝ ↦ (2 * π / k * uw.1 * uw.2 * sqCoordJacobian ψ φ' uw.1 *
        sqCoordJacobian ψ φ' uw.2) • F (ψ uw.1, ψ uw.2))
        (dispersionBipolarCutoffRegion ψ k Λ) volume :=
  image_prodMap_twoCenterCutoff_eq hφ0 hφ_mono hψφ hφψ k Λ ▸
    (dispersion_bipolar_sub_eq hφ0 hφ_mono hψφ hφ' hk (measurableSet_twoCenterCutoff k Λ)
      (fun _ hq ↦ hq.1) F).1

/-- Exact cutoff 2D Bochner integral formula in `(u, w) = (φ p, φ l)` dispersion coordinates. -/
theorem setIntegral_twoCenterRegion_dispersion_bipolar_cutoff (hφ0 : φ 0 = 0)
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hψφ : ∀ r ≥ 0, ψ (φ r) = r)
    (hφψ : ∀ u ≥ 0, φ (ψ u) = u) (hφ' : ∀ r > 0, HasDerivAt φ (φ' r) r ∧ 0 < φ' r)
    {k : ℝ} (hk : 0 < k) (Λ : ℝ) (F : ℝ × ℝ → E) :
    (∫ q in {q ∈ twoCenterRegion k | q.1 + q.2 < Λ}, (2 * π * q.1 * q.2 / k) • F q) =
      ∫ uw in dispersionBipolarCutoffRegion ψ k Λ,
        (2 * π / k * uw.1 * uw.2 * sqCoordJacobian ψ φ' uw.1 *
          sqCoordJacobian ψ φ' uw.2) • F (ψ uw.1, ψ uw.2) :=
  image_prodMap_twoCenterCutoff_eq hφ0 hφ_mono hψφ hφψ k Λ ▸
    (dispersion_bipolar_sub_eq hφ0 hφ_mono hψφ hφ' hk (measurableSet_twoCenterCutoff k Λ)
      (fun _ hq ↦ hq.1) F).2

private lemma dispersion_elliptic_sub_eq {k : ℝ} (hk : 0 < k) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) (F : ℝ × ℝ → E) :
    (IntegrableOn (fun uw : ℝ × ℝ ↦ (2 * π / k * uw.1 * uw.2 * sqCoordJacobian ψ φ' uw.1 *
        sqCoordJacobian ψ φ' uw.2) • F (ψ uw.1, ψ uw.2)) (ellipticToBipolar '' S) volume ↔
      IntegrableOn (fun xy : ℝ × ℝ ↦ (π / (4 * k) * sqCoordJacobian ψ φ' ((xy.1 + xy.2) / 2) *
        sqCoordJacobian ψ φ' ((xy.1 - xy.2) / 2) * (xy.1 ^ 2 - xy.2 ^ 2)) •
        F (ψ ((xy.1 + xy.2) / 2), ψ ((xy.1 - xy.2) / 2))) S volume) ∧
    (∫ uw in ellipticToBipolar '' S, (2 * π / k * uw.1 * uw.2 * sqCoordJacobian ψ φ' uw.1 *
        sqCoordJacobian ψ φ' uw.2) • F (ψ uw.1, ψ uw.2)) =
      ∫ xy in S, (π / (4 * k) * sqCoordJacobian ψ φ' ((xy.1 + xy.2) / 2) *
        sqCoordJacobian ψ φ' ((xy.1 - xy.2) / 2) * (xy.1 ^ 2 - xy.2 ^ 2)) •
        F (ψ ((xy.1 + xy.2) / 2), ψ ((xy.1 - xy.2) / 2)) := by
  have hj (xy : ℝ × ℝ) (_ : xy ∈ S) :
      |(prodCLM (1 / 2) (1 / 2) (1 / 2) (-(1 / 2))).det| •
        ((2 * π / k * (ellipticToBipolar xy).1 * (ellipticToBipolar xy).2 *
          sqCoordJacobian ψ φ' (ellipticToBipolar xy).1 *
          sqCoordJacobian ψ φ' (ellipticToBipolar xy).2) •
          F (ψ (ellipticToBipolar xy).1, ψ (ellipticToBipolar xy).2)) =
      (π / (4 * k) * sqCoordJacobian ψ φ' ((xy.1 + xy.2) / 2) *
        sqCoordJacobian ψ φ' ((xy.1 - xy.2) / 2) * (xy.1 ^ 2 - xy.2 ^ 2)) •
        F (ψ ((xy.1 + xy.2) / 2), ψ ((xy.1 - xy.2) / 2)) := by
    rw [abs_det_ellipticToBipolar, fst_ellipticToBipolar, snd_ellipticToBipolar, smul_smul]
    congr 1; field_simp [hk.ne']; ring
  have hfd (q : ℝ × ℝ) (_ : q ∈ S) := (hasFDerivAt_ellipticToBipolar q).hasFDerivWithinAt (s := S)
  have hinj := bijective_ellipticToBipolar.injective.injOn (s := S)
  exact ⟨(integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hfd hinj _).trans
      (integrableOn_congr_fun hj hS),
    (integral_image_eq_integral_abs_det_fderiv_smul volume hS hfd hinj _).trans
      (setIntegral_congr_fun hS hj)⟩

private lemma image_elliptic_preimage (T : Set (ℝ × ℝ)) :
    ellipticToBipolar '' {xy | ellipticToBipolar xy ∈ T} = T := by
  ext uw; refine ⟨by rintro ⟨_, h, rfl⟩; exact h, fun h ↦ ⟨bipolarToElliptic uw, ?_,
    ellipticToBipolar_bipolarToElliptic uw⟩⟩
  simpa using h

/-- Integrability equivalence for `(x, y) = (u + w, u - w)` on `twoCenterRegion k`. -/
theorem integrableOn_twoCenterRegion_dispersion_elliptic_iff (hφ0 : φ 0 = 0)
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hψφ : ∀ r ≥ 0, ψ (φ r) = r)
    (hφψ : ∀ u ≥ 0, φ (ψ u) = u) (hφ' : ∀ r > 0, HasDerivAt φ (φ' r) r ∧ 0 < φ' r)
    {k : ℝ} (hk : 0 < k) (F : ℝ × ℝ → E) :
    IntegrableOn (fun q : ℝ × ℝ ↦ (2 * π * q.1 * q.2 / k) • F q) (twoCenterRegion k) volume ↔
      IntegrableOn (fun xy : ℝ × ℝ ↦ (π / (4 * k) * sqCoordJacobian ψ φ' ((xy.1 + xy.2) / 2) *
        sqCoordJacobian ψ φ' ((xy.1 - xy.2) / 2) * (xy.1 ^ 2 - xy.2 ^ 2)) •
        F (ψ ((xy.1 + xy.2) / 2), ψ ((xy.1 - xy.2) / 2)))
        (dispersionEllipticRegion ψ k) volume := by
  rw [integrableOn_twoCenterRegion_dispersion_bipolar_iff hφ0 hφ_mono hψφ hφψ hφ' hk F,
    ← image_elliptic_preimage (dispersionBipolarRegion ψ k)]
  exact (dispersion_elliptic_sub_eq hk
    (measurableSet_dispersionEllipticRegion hφ0 hφ_mono hψφ hφψ hφ' k) F).1

/-- Exact 2D Bochner integral formula in `(x, y) = (u + w, u - w)` dispersion coordinates. -/
theorem setIntegral_twoCenterRegion_dispersion_elliptic (hφ0 : φ 0 = 0)
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hψφ : ∀ r ≥ 0, ψ (φ r) = r)
    (hφψ : ∀ u ≥ 0, φ (ψ u) = u) (hφ' : ∀ r > 0, HasDerivAt φ (φ' r) r ∧ 0 < φ' r)
    {k : ℝ} (hk : 0 < k) (F : ℝ × ℝ → E) :
    (∫ q in twoCenterRegion k, (2 * π * q.1 * q.2 / k) • F q) =
      ∫ xy in dispersionEllipticRegion ψ k,
        (π / (4 * k) * sqCoordJacobian ψ φ' ((xy.1 + xy.2) / 2) *
          sqCoordJacobian ψ φ' ((xy.1 - xy.2) / 2) * (xy.1 ^ 2 - xy.2 ^ 2)) •
          F (ψ ((xy.1 + xy.2) / 2), ψ ((xy.1 - xy.2) / 2)) := by
  rw [setIntegral_twoCenterRegion_dispersion_bipolar hφ0 hφ_mono hψφ hφψ hφ' hk F,
    ← image_elliptic_preimage (dispersionBipolarRegion ψ k)]
  exact (dispersion_elliptic_sub_eq hk
    (measurableSet_dispersionEllipticRegion hφ0 hφ_mono hψφ hφψ hφ' k) F).2

/-- Integrability equivalence for `(x, y) = (u + w, u - w)` on
`{q ∈ twoCenterRegion k | q.1 + q.2 < Λ}`. -/
theorem integrableOn_twoCenterRegion_dispersion_elliptic_cutoff_iff (hφ0 : φ 0 = 0)
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hψφ : ∀ r ≥ 0, ψ (φ r) = r)
    (hφψ : ∀ u ≥ 0, φ (ψ u) = u) (hφ' : ∀ r > 0, HasDerivAt φ (φ' r) r ∧ 0 < φ' r)
    {k : ℝ} (hk : 0 < k) (Λ : ℝ) (F : ℝ × ℝ → E) :
    IntegrableOn (fun q : ℝ × ℝ ↦ (2 * π * q.1 * q.2 / k) • F q)
        {q ∈ twoCenterRegion k | q.1 + q.2 < Λ} volume ↔
      IntegrableOn (fun xy : ℝ × ℝ ↦ (π / (4 * k) * sqCoordJacobian ψ φ' ((xy.1 + xy.2) / 2) *
        sqCoordJacobian ψ φ' ((xy.1 - xy.2) / 2) * (xy.1 ^ 2 - xy.2 ^ 2)) •
        F (ψ ((xy.1 + xy.2) / 2), ψ ((xy.1 - xy.2) / 2)))
        (dispersionEllipticCutoffRegion ψ k Λ) volume := by
  rw [integrableOn_twoCenterRegion_dispersion_bipolar_cutoff_iff hφ0 hφ_mono hψφ hφψ hφ' hk Λ F,
    ← image_elliptic_preimage (dispersionBipolarCutoffRegion ψ k Λ)]
  exact (dispersion_elliptic_sub_eq hk
    (measurableSet_dispersionEllipticCutoffRegion hφ0 hφ_mono hψφ hφψ hφ' k Λ) F).1

/-- Exact cutoff 2D Bochner integral formula in `(x, y) = (u + w, u - w)` dispersion coordinates. -/
theorem setIntegral_twoCenterRegion_dispersion_elliptic_cutoff (hφ0 : φ 0 = 0)
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hψφ : ∀ r ≥ 0, ψ (φ r) = r)
    (hφψ : ∀ u ≥ 0, φ (ψ u) = u) (hφ' : ∀ r > 0, HasDerivAt φ (φ' r) r ∧ 0 < φ' r)
    {k : ℝ} (hk : 0 < k) (Λ : ℝ) (F : ℝ × ℝ → E) :
    (∫ q in {q ∈ twoCenterRegion k | q.1 + q.2 < Λ}, (2 * π * q.1 * q.2 / k) • F q) =
      ∫ xy in dispersionEllipticCutoffRegion ψ k Λ,
        (π / (4 * k) * sqCoordJacobian ψ φ' ((xy.1 + xy.2) / 2) *
          sqCoordJacobian ψ φ' ((xy.1 - xy.2) / 2) * (xy.1 ^ 2 - xy.2 ^ 2)) •
          F (ψ ((xy.1 + xy.2) / 2), ψ ((xy.1 - xy.2) / 2)) := by
  rw [setIntegral_twoCenterRegion_dispersion_bipolar_cutoff hφ0 hφ_mono hψφ hφψ hφ' hk Λ F,
    ← image_elliptic_preimage (dispersionBipolarCutoffRegion ψ k Λ)]
  exact (dispersion_elliptic_sub_eq hk
    (measurableSet_dispersionEllipticCutoffRegion hφ0 hφ_mono hψφ hφψ hφ' k Λ) F).2

end DispersionCoords

/-! ## Volume of Solid Prolate Ellipsoids and Acoustic Dispersion Benchmarks -/

private lemma twoCenterCutoff_subset_ball (kVec : E3) (Λ : ℝ) :
    {p : E3 | ‖p‖ + ‖kVec - p‖ < Λ} ⊆ Metric.ball 0 Λ := fun p hp ↦
  mem_ball_zero_iff.mpr (lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg (kVec - p))) hp)

private lemma volume_twoCenterCutoff_lt_top (kVec : E3) (Λ : ℝ) :
    volume {p : E3 | ‖p‖ + ‖kVec - p‖ < Λ} < ⊤ :=
  (measure_mono (twoCenterCutoff_subset_ball kVec Λ)).trans_lt measure_ball_lt_top

/-- When `Λ ≤ ‖kVec‖`, the real-valued 3D Lebesgue volume of `{p | ‖p‖ + ‖kVec - p‖ < Λ}` is `0`. -/
theorem volumeReal_twoCenter_cutoff_eq_zero_of_le {kVec : E3} {Λ : ℝ} (hΛ : Λ ≤ ‖kVec‖) :
    volume.real {p : E3 | ‖p‖ + ‖kVec - p‖ < Λ} = 0 := by
  rw [twoCenter_cutoff_eq_empty_of_le hΛ, measureReal_empty]

/-- Exact three-dimensional Lebesgue volume `π / 6 * Λ * (Λ ^ 2 - ‖kVec‖ ^ 2)` of the solid prolate
ellipsoid `{p : EuclideanSpace ℝ (Fin 3) | ‖p‖ + ‖kVec - p‖ < Λ}` (`kVec ≠ 0`, `‖kVec‖ ≤ Λ`). -/
theorem volumeReal_twoCenter_cutoff {kVec : E3} (hk : kVec ≠ 0) {Λ : ℝ} (hΛ : ‖kVec‖ ≤ Λ) :
    volume.real {p : E3 | ‖p‖ + ‖kVec - p‖ < Λ} = π / 6 * Λ * (Λ ^ 2 - ‖kVec‖ ^ 2) := by
  have hkpos : 0 < ‖kVec‖ := norm_pos_iff.mpr hk
  have hint : IntegrableOn (fun _ : E3 ↦ (1 : ℝ)) {p : E3 | ‖p‖ + ‖kVec - p‖ < Λ} volume :=
    integrableOn_const (hs := (volume_twoCenterCutoff_lt_top kVec Λ).ne)
  have h1 : (∫ _ in {p : E3 | ‖p‖ + ‖kVec - p‖ < Λ}, (1 : ℝ)) =
      volume.real {p : E3 | ‖p‖ + ‖kVec - p‖ < Λ} := by rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [← h1,
    setIntegral_twoCenter_elliptic_cutoff_intervalIntegral hk hΛ (F := fun _ ↦ (1 : ℝ)) hint]
  have hinner (t : ℝ) :
      (∫ s in (-‖kVec‖)..‖kVec‖, (π * (t ^ 2 - s ^ 2) / (4 * ‖kVec‖)) • (1 : ℝ)) =
        π / 2 * t ^ 2 - π * ‖kVec‖ ^ 2 / 6 := by
    rw [show (fun s : ℝ ↦ (π * (t ^ 2 - s ^ 2) / (4 * ‖kVec‖)) • (1 : ℝ)) =
        fun s ↦ (π * t ^ 2 / (4 * ‖kVec‖)) - (π / (4 * ‖kVec‖)) * s ^ 2 from
        funext fun s ↦ by change (π * (t ^ 2 - s ^ 2) / (4 * ‖kVec‖)) * 1 = _; ring,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((intervalIntegrable_pow 2).const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow,
      smul_eq_mul]
    field_simp [hkpos.ne']; ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_sub ((intervalIntegrable_pow 2).const_mul _)
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const,
    smul_eq_mul]; ring

/-- `ℝ≥0∞`-valued Lebesgue measure of `{p | ‖p‖ + ‖kVec - p‖ < Λ}` (`kVec ≠ 0`, `‖kVec‖ ≤ Λ`). -/
theorem volume_twoCenter_cutoff {kVec : E3} (hk : kVec ≠ 0) {Λ : ℝ} (hΛ : ‖kVec‖ ≤ Λ) :
    volume {p : E3 | ‖p‖ + ‖kVec - p‖ < Λ} = ENNReal.ofReal (π / 6 * Λ * (Λ ^ 2 - ‖kVec‖ ^ 2)) := by
  rw [← ofReal_measureReal (volume_twoCenterCutoff_lt_top kVec Λ).ne,
    volumeReal_twoCenter_cutoff hk hΛ]

/-- Strict positivity of the volume of a non-degenerate solid prolate ellipsoid (`‖kVec‖ < Λ`). -/
theorem volumeReal_twoCenter_cutoff_pos {kVec : E3} (hk : kVec ≠ 0) {Λ : ℝ} (hΛ : ‖kVec‖ < Λ) :
    0 < volume.real {p : E3 | ‖p‖ + ‖kVec - p‖ < Λ} := by
  rw [volumeReal_twoCenter_cutoff hk hΛ.le]
  have hkpos : 0 < ‖kVec‖ := norm_pos_iff.mpr hk; have hΛpos : 0 < Λ := lt_trans hkpos hΛ
  have hdiff : 0 < Λ ^ 2 - ‖kVec‖ ^ 2 := by nlinarith
  positivity

private def acousticRadialDispersion (μ r : ℝ) : ℝ := r * Real.sqrt (μ + r ^ 2 / 4)

private lemma acousticRadialDispersion_def (μ r : ℝ) :
    acousticRadialDispersion μ r = r * Real.sqrt (μ + r ^ 2 / 4) := rfl

private def acousticRadialInvDispersion (μ u : ℝ) : ℝ :=
  Real.sqrt (2 * (Real.sqrt (u ^ 2 + μ ^ 2) - μ))

private lemma acousticRadialInvDispersion_def (μ u : ℝ) :
    acousticRadialInvDispersion μ u = Real.sqrt (2 * (Real.sqrt (u ^ 2 + μ ^ 2) - μ)) := rfl

private def acousticRadialDispersionDeriv (μ r : ℝ) : ℝ :=
  (μ + r ^ 2 / 2) / Real.sqrt (μ + r ^ 2 / 4)

private lemma acousticRadialDispersionDeriv_def (μ r : ℝ) :
    acousticRadialDispersionDeriv μ r = (μ + r ^ 2 / 2) / Real.sqrt (μ + r ^ 2 / 4) := rfl

private lemma acousticRadialInvDispersion_sq {μ : ℝ} (hμ : 0 < μ) (u : ℝ) :
    acousticRadialInvDispersion μ u ^ 2 = 2 * (Real.sqrt (u ^ 2 + μ ^ 2) - μ) := by
  have hge : μ ≤ Real.sqrt (u ^ 2 + μ ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq hμ.le]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg u))
  rw [acousticRadialInvDispersion_def]
  exact Real.sq_sqrt (by linarith)

private lemma acousticRadialDispersion_props {μ : ℝ} (hμ : 0 < μ) :
    acousticRadialDispersion μ 0 = 0 ∧ StrictMonoOn (acousticRadialDispersion μ) (Set.Ici 0) ∧
    (∀ r ≥ 0, acousticRadialInvDispersion μ (acousticRadialDispersion μ r) = r) ∧
    (∀ u ≥ 0, acousticRadialDispersion μ (acousticRadialInvDispersion μ u) = u) ∧
    (∀ r > 0, HasDerivAt (acousticRadialDispersion μ) (acousticRadialDispersionDeriv μ r) r ∧
      0 < acousticRadialDispersionDeriv μ r) := by
  refine ⟨by simp [acousticRadialDispersion_def], ?_, ?_, ?_, ?_⟩
  · -- Step 1: strict monotonicity on `[0, ∞)`.
    intro r₁ hr₁ r₂ hr₂ hlt
    have hr₁0 : 0 ≤ r₁ := hr₁; have hr₂0 : 0 ≤ r₂ := hr₂; dsimp only [acousticRadialDispersion]
    have hrad₁ : 0 < Real.sqrt (μ + r₁ ^ 2 / 4) := Real.sqrt_pos.mpr (by positivity)
    have hrad_lt : Real.sqrt (μ + r₁ ^ 2 / 4) < Real.sqrt (μ + r₂ ^ 2 / 4) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    calc r₁ * Real.sqrt (μ + r₁ ^ 2 / 4) < r₂ * Real.sqrt (μ + r₁ ^ 2 / 4) :=
          mul_lt_mul_of_pos_right hlt hrad₁
      _ ≤ r₂ * Real.sqrt (μ + r₂ ^ 2 / 4) := mul_le_mul_of_nonneg_left hrad_lt.le hr₂0
  · -- Step 2: left inverse on `[0, ∞)`.
    intro r hr; dsimp only [acousticRadialDispersion, acousticRadialInvDispersion]
    have hsq : (r * Real.sqrt (μ + r ^ 2 / 4)) ^ 2 + μ ^ 2 = (r ^ 2 / 2 + μ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hsq, Real.sqrt_sq (by positivity), show 2 * (r ^ 2 / 2 + μ - μ) = r ^ 2 by ring,
      Real.sqrt_sq hr]
  · -- Step 3: right inverse on `[0, ∞)`.
    intro u hu
    have hrsq := acousticRadialInvDispersion_sq hμ u
    have hinside : μ + acousticRadialInvDispersion μ u ^ 2 / 4 =
        (Real.sqrt (u ^ 2 + μ ^ 2) + μ) / 2 := by linarith
    have hge : μ ≤ Real.sqrt (u ^ 2 + μ ^ 2) := by
      linarith [sq_nonneg (acousticRadialInvDispersion μ u)]
    have hprod_sq : acousticRadialDispersion μ (acousticRadialInvDispersion μ u) ^ 2 = u ^ 2 := by
      rw [acousticRadialDispersion_def, mul_pow, hinside, hrsq, Real.sq_sqrt (by linarith)]
      linear_combination Real.sq_sqrt (by positivity : 0 ≤ u ^ 2 + μ ^ 2)
    have hnn : 0 ≤ acousticRadialDispersion μ (acousticRadialInvDispersion μ u) := by
      rw [acousticRadialDispersion_def, acousticRadialInvDispersion_def]
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hnn, hprod_sq, Real.sqrt_sq hu]
  · -- Step 4: positive derivative on `(0, ∞)`.
    intro r _
    have hpos : 0 < μ + r ^ 2 / 4 := by positivity
    set s : ℝ := Real.sqrt (μ + r ^ 2 / 4); have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
    have hs_sq : s ^ 2 = μ + r ^ 2 / 4 := Real.sq_sqrt hpos.le
    refine ⟨?_, by rw [acousticRadialDispersionDeriv_def]; positivity⟩
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) (r / 2) r :=
      ((hasDerivAt_pow 2 r).div_const 4).congr_deriv (by ring)
    have hinner : HasDerivAt (fun t : ℝ ↦ μ + t ^ 2 / 4) (r / 2) r :=
      ((hasDerivAt_const r μ).add hp).congr_deriv (by ring)
    have hmul := (hasDerivAt_id r).mul (hinner.sqrt hpos.ne')
    change HasDerivAt (acousticRadialDispersion μ) _ r at hmul; refine hmul.congr_deriv ?_
    change 1 * s + r * (r / 2 / (2 * s)) = (μ + r ^ 2 / 2) / s
    field_simp [hs_pos.ne']; linear_combination 4 * hs_sq

private lemma sqCoordJacobian_acousticRadialDispersion {μ u : ℝ} (hμ : 0 < μ) (hu : 0 < u) :
    sqCoordJacobian (acousticRadialInvDispersion μ) (acousticRadialDispersionDeriv μ) u =
      1 / Real.sqrt (u ^ 2 + μ ^ 2) := by
  obtain ⟨h0, _, _, hφψ, _⟩ := acousticRadialDispersion_props hμ
  set r : ℝ := acousticRadialInvDispersion μ u
  have hr_eq : acousticRadialDispersion μ r = u := hφψ u hu.le
  have hr_ne : r ≠ 0 := fun hr0 ↦ hu.ne' (by rw [← hr_eq, hr0, h0])
  have hrsq : r ^ 2 = 2 * (Real.sqrt (u ^ 2 + μ ^ 2) - μ) := acousticRadialInvDispersion_sq hμ u
  set s : ℝ := Real.sqrt (μ + r ^ 2 / 4)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hprod : u * acousticRadialDispersionDeriv μ r = r * Real.sqrt (u ^ 2 + μ ^ 2) := by
    calc u * acousticRadialDispersionDeriv μ r = (r * s) * ((μ + r ^ 2 / 2) / s) := by
            rw [← hr_eq, acousticRadialDispersion_def, acousticRadialDispersionDeriv_def]
      _ = r * (μ + r ^ 2 / 2) := by field_simp [hs_ne]
      _ = r * Real.sqrt (u ^ 2 + μ ^ 2) := by congr 1; linarith
  rw [sqCoordJacobian_def, show acousticRadialInvDispersion μ u = r from rfl, hprod]
  field_simp [hr_ne, (Real.sqrt_pos.mpr (by positivity : 0 < u ^ 2 + μ ^ 2)).ne']

/-- End-to-end benchmark evaluating the acoustic-Bogoliubov transformed `(x, y)` integral over
`dispersionEllipticCutoffRegion (fun u ↦ √(2 * (√(u² + μ²) - μ))) ‖kVec‖ Λ` to
`π / 6 * Λ * (Λ ^ 2 - ‖kVec‖ ^ 2)`. -/
theorem setIntegral_acousticRadial_ellipsoid_volume {kVec : E3} (hk : kVec ≠ 0) {Λ μ : ℝ}
    (hΛ : ‖kVec‖ ≤ Λ) (hμ : 0 < μ) :
    (∫ xy in dispersionEllipticCutoffRegion
        (fun u ↦ Real.sqrt (2 * (Real.sqrt (u ^ 2 + μ ^ 2) - μ))) ‖kVec‖ Λ,
      π * (xy.1 ^ 2 - xy.2 ^ 2) /
        (4 * ‖kVec‖ * Real.sqrt (((xy.1 + xy.2) / 2) ^ 2 + μ ^ 2) *
          Real.sqrt (((xy.1 - xy.2) / 2) ^ 2 + μ ^ 2))) =
      π / 6 * Λ * (Λ ^ 2 - ‖kVec‖ ^ 2) := by
  change (∫ xy in dispersionEllipticCutoffRegion (acousticRadialInvDispersion μ) ‖kVec‖ Λ, _) = _
  obtain ⟨hφ0, hφ_mono, hψφ, hφψ, hφ'⟩ := acousticRadialDispersion_props hμ
  have hkpos : 0 < ‖kVec‖ := norm_pos_iff.mpr hk
  have hmE := measurableSet_dispersionEllipticCutoffRegion hφ0 hφ_mono hψφ hφψ hφ' ‖kVec‖ Λ
  have h1 : volume.real {p : E3 | ‖p‖ + ‖kVec - p‖ < Λ} =
      ∫ _ in {p : E3 | ‖p‖ + ‖kVec - p‖ < Λ}, (1 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [← volumeReal_twoCenter_cutoff hk hΛ, h1,
    setIntegral_twoCenter_bipolar_cutoff hk Λ (fun _ ↦ (1 : ℝ)),
    setIntegral_twoCenterRegion_dispersion_elliptic_cutoff hφ0 hφ_mono hψφ hφψ hφ' hkpos Λ
      (fun _ ↦ (1 : ℝ))]
  refine (setIntegral_congr_fun hmE fun xy hxy ↦ ?_).symm
  have hu : 0 < (xy.1 + xy.2) / 2 := hxy.1.1; have hw : 0 < (xy.1 - xy.2) / 2 := hxy.1.2.1
  rw [sqCoordJacobian_acousticRadialDispersion hμ hu,
    sqCoordJacobian_acousticRadialDispersion hμ hw, smul_eq_mul, mul_one]
  field_simp [hkpos.ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < ((xy.1 + xy.2) / 2) ^ 2 + μ ^ 2)).ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < ((xy.1 - xy.2) / 2) ^ 2 + μ ^ 2)).ne']

end MeasureTheory
