/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Euclidean 2-Capacity on $\mathbb{R}^n$

Sobolev $2$-capacity on `EuclideanSpace ℝ (Fin n)` (`n ≥ 3`): translation invariance, dilation and
ball scaling, whole-space Gagliardo–Nirenberg–Sobolev bound, finiteness and strict positivity on
unit balls, compactly supported Lipschitz upper bounds, and dimension-`3` witnesses under standard
Lean axioms.

## Main declarations
* `PaperLib.IsCapacityAdmissible`, `PaperLib.eEuclideanCapacity`, `PaperLib.euclideanCapacity`.
* `PaperLib.eEuclideanCapacity_image_add`, `PaperLib.eEuclideanCapacity_image_smul`,
  `PaperLib.euclideanCapacity_ball`, `PaperLib.eLpNorm_le_mul_eLpNorm_of_isCapacityAdmissible`.
* `PaperLib.eEuclideanCapacity_ball_lt_top`, `PaperLib.euclideanCapacity_ball_pos`,
  `PaperLib.eEuclideanCapacity_univ`, `PaperLib.isCapacityAdmissible_fderiv_of_lipschitzWith`,
  `PaperLib.euclideanCapacity_le_integral_fderiv_sq_of_lipschitzWith`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace Module TauCeti
open scoped ContDiff ENNReal NNReal Topology

namespace PaperLib

/-- Admissibility of `(f, G)` for Euclidean $2$-capacity in dimension `n ≥ 3`:
`f ≥ 0`, `f ∈ L^{2n/(n-2)}(ℝⁿ)`, `HasWeakFDerivOn volume ⊤ f G`, and `G ∈ L^2(ℝⁿ)`. -/
def IsCapacityAdmissible (n : ℕ) (_hn : 3 ≤ n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ MemLp f (ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) - 2))) volume ∧
    HasWeakFDerivOn volume ⊤ f G ∧ MemLp G 2 volume

/-- Definitional unfolding lemma for `IsCapacityAdmissible`. -/
theorem isCapacityAdmissible_def (n : ℕ) (hn : 3 ≤ n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    IsCapacityAdmissible n hn f G ↔
      (∀ x, 0 ≤ f x) ∧ MemLp f (ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) - 2))) volume ∧
        HasWeakFDerivOn volume ⊤ f G ∧ MemLp G 2 volume := Iff.rfl

/-- Extended-real Euclidean $2$-capacity of `A ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 3`). -/
def eEuclideanCapacity (n : ℕ) (hn : 3 ≤ n) (A : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨅ (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (_ : IsCapacityAdmissible n hn f G) (_ : A ⊆ interior {x | 1 ≤ f x}), ∫⁻ x, ‖G x‖ₑ ^ 2 ∂volume

/-- Definitional formula for `eEuclideanCapacity`. -/
theorem eEuclideanCapacity_def (n : ℕ) (hn : 3 ≤ n) (A : Set (EuclideanSpace ℝ (Fin n))) :
    eEuclideanCapacity n hn A = ⨅ (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (_ : IsCapacityAdmissible n hn f G) (_ : A ⊆ interior {x | 1 ≤ f x}),
      ∫⁻ x, ‖G x‖ₑ ^ 2 ∂volume := by rw [eEuclideanCapacity]

/-- Real-valued Euclidean $2$-capacity of `A ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 3`). -/
def euclideanCapacity (n : ℕ) (hn : 3 ≤ n) (A : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (eEuclideanCapacity n hn A).toReal

/-- Definitional formula for `euclideanCapacity`. -/
theorem euclideanCapacity_def (n : ℕ) (hn : 3 ≤ n) (A : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanCapacity n hn A = (eEuclideanCapacity n hn A).toReal := by rw [euclideanCapacity]

/-- The Euclidean $2$-capacity is nonnegative. -/
theorem euclideanCapacity_nonneg (n : ℕ) (hn : 3 ≤ n) (A : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ euclideanCapacity n hn A := ENNReal.toReal_nonneg

/-- Any admissible pair `(f, G)` with `A ⊆ interior {x | 1 ≤ f x}` bounds `eEuclideanCapacity`. -/
theorem eEuclideanCapacity_le_of_isCapacityAdmissible {n : ℕ} {hn : 3 ≤ n}
    {A : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hf : IsCapacityAdmissible n hn f G) (hA : A ⊆ interior {x | 1 ≤ f x}) :
    eEuclideanCapacity n hn A ≤ ∫⁻ x, ‖G x‖ₑ ^ 2 ∂volume :=
  iInf_le_of_le f <| iInf_le_of_le G <| iInf_le_of_le hf <| iInf_le_of_le hA le_rfl

/-- Lower-bound principle for `eEuclideanCapacity`. -/
theorem le_eEuclideanCapacity {n : ℕ} {hn : 3 ≤ n} {A : Set (EuclideanSpace ℝ (Fin n))} {c : ℝ≥0∞}
    (hc : ∀ f G, IsCapacityAdmissible n hn f G → A ⊆ interior {x | 1 ≤ f x} →
      c ≤ ∫⁻ x, ‖G x‖ₑ ^ 2 ∂volume) : c ≤ eEuclideanCapacity n hn A :=
  le_iInf fun f ↦ le_iInf fun G ↦ le_iInf fun hf ↦ le_iInf fun hA ↦ hc f G hf hA

/-- The zero pair `(0, 0)` is capacity-admissible in every dimension `n ≥ 3`. -/
theorem isCapacityAdmissible_zero (n : ℕ) (hn : 3 ≤ n) :
    IsCapacityAdmissible n hn (0 : EuclideanSpace ℝ (Fin n) → ℝ) 0 := by
  refine ⟨fun _ ↦ le_rfl, MemLp.zero, ?_, MemLp.zero⟩; exact hasWeakFDerivOn_zero

@[simp]
theorem eEuclideanCapacity_empty (n : ℕ) (hn : 3 ≤ n) : eEuclideanCapacity n hn ∅ = 0 :=
  le_antisymm ((eEuclideanCapacity_le_of_isCapacityAdmissible (isCapacityAdmissible_zero n hn)
    (empty_subset _)).trans_eq (by simp)) zero_le

@[simp]
theorem euclideanCapacity_empty (n : ℕ) (hn : 3 ≤ n) : euclideanCapacity n hn ∅ = 0 := by
  simp [euclideanCapacity_def]

/-- Extended capacity is monotone with respect to set inclusion. -/
theorem eEuclideanCapacity_mono {n : ℕ} {hn : 3 ≤ n} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAB : A ⊆ B) :
    eEuclideanCapacity n hn A ≤ eEuclideanCapacity n hn B :=
  le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hf ↦ le_iInf fun hB ↦
    eEuclideanCapacity_le_of_isCapacityAdmissible hf (hAB.trans hB)

/-- Real capacity is monotone on sets of finite capacity. -/
theorem euclideanCapacity_mono {n : ℕ} {hn : 3 ≤ n} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAB : A ⊆ B) (hB : eEuclideanCapacity n hn B ≠ ⊤) :
    euclideanCapacity n hn A ≤ euclideanCapacity n hn B :=
  ENNReal.toReal_mono hB (eEuclideanCapacity_mono hAB)

private lemma pstar_eq_props {n : ℕ} (hn : 3 ≤ n) :
    let pstar : ℝ≥0∞ := ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) - 2))
    pstar ≠ ⊤ ∧ pstar ≠ 0 ∧ (2 : ℝ≥0∞) ≤ pstar ∧
      pstar⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  intro pstar; have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) - 2 := by linarith
  have hp_gt2 : (2 : ℝ) < 2 * n / (n - 2) := by rw [lt_div_iff₀ hden]; linarith
  have hp_pos : 0 < 2 * (n : ℝ) / (n - 2) := by positivity
  refine ⟨ENNReal.ofReal_ne_top, (ENNReal.ofReal_pos.mpr hp_pos).ne',
    by rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal hp_gt2.le, ?_⟩
  have hreal_inv : (2 * (n : ℝ) / (n - 2))⁻¹ + (n : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by
    field_simp [hden.ne', (by linarith : (n : ℝ) ≠ 0)]; ring
  rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < n),
    ← ENNReal.ofReal_add (by positivity) (by positivity), hreal_inv,
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

private lemma lintegral_enorm_sq_eq_eLpNorm_sq {E F : Type*} [MeasurableSpace E]
    {μ : Measure E} [NormedAddCommGroup F] {g : E → F}
    (hg : AEStronglyMeasurable g μ) : ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ = eLpNorm g 2 μ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg,
    ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private lemma memLp_comp_add_right {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] {μ : Measure E} [μ.IsAddRightInvariant]
    {g : E → F} {p : ℝ≥0∞} (hg : MemLp g p μ) (v : E) : MemLp (fun x ↦ g (x + v)) p μ := by
  simpa only [MemLp, Function.comp_def] using (eLpNorm_comp_measurePreserving
    hg.aestronglyMeasurable (measurePreserving_add_right μ v)).trans_lt hg.eLpNorm_lt_top

private lemma memLp_comp_inv_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    {μ : Measure E} [μ.IsAddHaarMeasure] {g : E → F} {p : ℝ≥0∞} (hg : MemLp g p μ)
    {r : ℝ} (hr : r ≠ 0) : MemLp (fun x ↦ g (r⁻¹ • x)) p μ := by
  rw [MemLp, Measure.eLpNorm_comp_inv_smul μ g hr p]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top

private lemma lintegral_enorm_sq_comp_inv_smul {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y, ‖r⁻¹ • G (r⁻¹ • y)‖ₑ ^ 2 ∂volume =
      ENNReal.ofReal (r ^ n * (r⁻¹) ^ 2) * ∫⁻ x, ‖G x‖ₑ ^ 2 ∂volume := by
  have h1 : (fun y ↦ ‖r⁻¹ • G (r⁻¹ • y)‖ₑ ^ 2) =
      fun y ↦ ENNReal.ofReal ((r⁻¹) ^ 2) * ‖G (r⁻¹ • y)‖ₑ ^ 2 := funext fun y ↦ by
    rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hr), mul_pow,
      ← ENNReal.ofReal_pow (inv_pos.mpr hr).le]
  rw [h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Measure.lintegral_comp_inv_smul volume (fun x ↦ ‖G x‖ₑ ^ 2) hr.ne',
    finrank_euclideanSpace_fin, abs_of_pos (pow_pos hr n), ← mul_assoc,
    ← ENNReal.ofReal_mul (pow_nonneg (inv_pos.mpr hr).le 2), mul_comm ((r⁻¹) ^ 2) (r ^ n)]

private lemma isCapacityAdmissible_contDiffBump {n : ℕ} (hn : 3 ≤ n)
    (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) :
    IsCapacityAdmissible n hn χ (fderiv ℝ χ) :=
  ⟨fun _ ↦ χ.nonneg, χ.continuous.memLp_of_hasCompactSupport χ.hasCompactSupport,
    χ.contDiff.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv,
    (χ.contDiff.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
      (χ.hasCompactSupport.fderiv ℝ)⟩

private def smulCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ} (hr : r ≠ 0) :
    E ≃L[ℝ] E :=
  { LinearEquiv.smulOfNeZero ℝ E r hr with
    continuous_toFun := continuous_const_smul r, continuous_invFun := continuous_const_smul r⁻¹ }

/-- Translation invariance of admissibility. -/
theorem isCapacityAdmissible_comp_add_right {n : ℕ} {hn : 3 ≤ n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hf : IsCapacityAdmissible n hn f G) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsCapacityAdmissible n hn (fun y ↦ f (y + x₀)) (fun y ↦ G (y + x₀)) :=
  ⟨fun y ↦ hf.1 (y + x₀), memLp_comp_add_right hf.2.1 x₀,
    hf.2.2.1.comp_add_right (fun _ _ ↦ Opens.mem_top _), memLp_comp_add_right hf.2.2.2 x₀⟩

/-- Translation invariance of extended Euclidean $2$-capacity. -/
theorem eEuclideanCapacity_image_add (n : ℕ) (hn : 3 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    eEuclideanCapacity n hn ((x₀ + ·) '' A) = eEuclideanCapacity n hn A := by
  have le_one (v : EuclideanSpace ℝ (Fin n)) (B : Set (EuclideanSpace ℝ (Fin n))) :
      eEuclideanCapacity n hn ((v + ·) '' B) ≤ eEuclideanCapacity n hn B :=
    le_eEuclideanCapacity fun f G hf hB ↦ by
      have hB' : (v + ·) '' B ⊆ interior {y | 1 ≤ f (y + -v)} := by
        rintro _ ⟨z, hz, rfl⟩
        have hm : v + z ∈ (Homeomorph.addRight (-v)) ⁻¹' interior {x | 1 ≤ f x} := by
          simpa [add_assoc, add_comm v z] using hB hz
        rwa [(Homeomorph.addRight (-v)).preimage_interior {x | 1 ≤ f x}] at hm
      exact (eEuclideanCapacity_le_of_isCapacityAdmissible
        (isCapacityAdmissible_comp_add_right hf (-v)) hB').trans_eq
        (lintegral_add_right_eq_self (fun x ↦ ‖G x‖ₑ ^ 2) (-v))
  refine le_antisymm (le_one x₀ A) ?_
  have hback : ((-x₀) + ·) '' ((x₀ + ·) '' A) = A := by ext z; simp [add_left_comm (-x₀) x₀ z]
  simpa only [hback] using le_one (-x₀) ((x₀ + ·) '' A)

/-- Translation invariance of real Euclidean $2$-capacity. -/
theorem euclideanCapacity_image_add (n : ℕ) (hn : 3 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanCapacity n hn ((x₀ + ·) '' A) = euclideanCapacity n hn A := by
  rw [euclideanCapacity_def, eEuclideanCapacity_image_add, euclideanCapacity_def]

/-- Dilation invariance of admissibility. -/
theorem isCapacityAdmissible_comp_inv_smul {n : ℕ} {hn : 3 ≤ n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hf : IsCapacityAdmissible n hn f G) {r : ℝ} (hr : r ≠ 0) :
    IsCapacityAdmissible n hn (fun y ↦ f (r⁻¹ • y)) (fun y ↦ r⁻¹ • G (r⁻¹ • y)) := by
  rcases hf with ⟨hnn, hf_mem, hweak, hG_mem⟩
  have hc := hweak.comp_continuousLinearEquiv_add (U := ⊤) (smulCLE (inv_ne_zero hr)) 0
    (fun x _ ↦ Opens.mem_top x)
  refine ⟨fun y ↦ hnn (r⁻¹ • y), memLp_comp_inv_smul hf_mem hr,
    (hc.congr_ae (w := fun y ↦ f (r⁻¹ • y))
        (.of_forall fun _ ↦ by dsimp [smulCLE]; rw [add_zero]; rfl))
      |>.congr_ae_deriv (W := fun y ↦ r⁻¹ • G (r⁻¹ • y)) (.of_forall fun y ↦ by
        ext v; dsimp [smulCLE]; change G (r⁻¹ • y + 0) (r⁻¹ • v) = r⁻¹ * G (r⁻¹ • y) v
        rw [add_zero, map_smul, smul_eq_mul]),
    by simpa only [Pi.smul_def] using (memLp_comp_inv_smul hG_mem hr).const_smul r⁻¹⟩

/-- Dilation scaling of extended Euclidean $2$-capacity in dimension `n ≥ 3`. -/
theorem eEuclideanCapacity_image_smul {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    eEuclideanCapacity n hn ((r • ·) '' A) =
      ENNReal.ofReal (r ^ (n - 2)) * eEuclideanCapacity n hn A := by
  have le_one {s : ℝ} (hs : 0 < s) (B : Set (EuclideanSpace ℝ (Fin n))) :
      eEuclideanCapacity n hn ((s • ·) '' B) ≤
        ENNReal.ofReal (s ^ (n - 2)) * eEuclideanCapacity n hn B := by
    have hs_pos : ENNReal.ofReal (s ^ (n - 2)) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hs _)).ne'
    have hdiv : (ENNReal.ofReal (s ^ (n - 2)))⁻¹ * eEuclideanCapacity n hn ((s • ·) '' B) ≤
        eEuclideanCapacity n hn B := le_eEuclideanCapacity fun f G hf hB ↦ by
      have hB' : (s • ·) '' B ⊆ interior {y | 1 ≤ f (s⁻¹ • y)} := by
        rintro _ ⟨z, hz, rfl⟩
        let hsm := (smulCLE (E := EuclideanSpace ℝ (Fin n)) (inv_ne_zero hs.ne')).toHomeomorph
        have hmem : hsm (s • z) = z := by
          change s⁻¹ • (s • z) = z; rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
        have hm : s • z ∈ hsm ⁻¹' interior {x | 1 ≤ f x} := by simpa [hmem] using hB hz
        rwa [hsm.preimage_interior {x | 1 ≤ f x}] at hm
      have hle := eEuclideanCapacity_le_of_isCapacityAdmissible
        (isCapacityAdmissible_comp_inv_smul hf hs.ne') hB'
      rw [lintegral_enorm_sq_comp_inv_smul G hs,
        show s ^ n * (s⁻¹) ^ 2 = s ^ (n - 2) by rw [inv_pow, ← pow_sub₀ s hs.ne' (by omega)]] at hle
      exact (mul_le_mul_right hle _).trans_eq (by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hs_pos ENNReal.ofReal_ne_top, one_mul])
    exact (by rw [← mul_assoc, ENNReal.mul_inv_cancel hs_pos ENNReal.ofReal_ne_top, one_mul] :
      eEuclideanCapacity n hn ((s • ·) '' B) = _).trans_le (mul_le_mul_right hdiv _)
  refine le_antisymm (le_one hr A) ?_
  have hback : (r⁻¹ • ·) '' ((r • ·) '' A) = A := by
    ext z; exact ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa [smul_smul, hr.ne'] using hw,
      fun hz ↦ ⟨r • z, ⟨z, hz, rfl⟩, by simp [smul_smul, hr.ne']⟩⟩
  have hrev := le_one (inv_pos.mpr hr) ((r • ·) '' A); rw [hback] at hrev
  exact (mul_le_mul_right hrev (ENNReal.ofReal (r ^ (n - 2)))).trans_eq (by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le _), ← mul_pow,
      mul_inv_cancel₀ hr.ne', one_pow, ENNReal.ofReal_one, one_mul])

/-- Dilation scaling of real Euclidean $2$-capacity in dimension `n ≥ 3`. -/
theorem euclideanCapacity_image_smul {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanCapacity n hn ((r • ·) '' A) = r ^ (n - 2) * euclideanCapacity n hn A := by
  simp only [euclideanCapacity_def, eEuclideanCapacity_image_smul hn hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)]

/-- **Ball scaling law for Euclidean $2$-capacity**: for `n ≥ 3`, `x ∈ ℝⁿ`, and `r > 0`,
`euclideanCapacity n hn (ball x r) = r ^ (n - 2) * euclideanCapacity n hn (ball 0 1)`. -/
theorem euclideanCapacity_ball {n : ℕ} (hn : 3 ≤ n) (x : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r) :
    euclideanCapacity n hn (ball x r) =
      r ^ (n - 2) * euclideanCapacity n hn (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hball : ball x r = (x + ·) '' ((r • ·) '' ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    ext y; simp only [mem_ball, dist_eq_norm, mem_image]; refine ⟨fun hy ↦ ?_, ?_⟩
    · refine ⟨y - x, ⟨r⁻¹ • (y - x), ?_, by simp [smul_smul, hr.ne']⟩, add_sub_cancel x y⟩
      simpa [norm_smul, abs_of_pos hr, inv_mul_lt_iff₀ hr] using hy
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      simpa [norm_smul, abs_of_pos hr] using mul_lt_mul_of_pos_left hz hr
  rw [hball, euclideanCapacity_image_add, euclideanCapacity_image_smul hn hr]

/-- The extended Euclidean $2$-capacity of the unit ball is finite in every dimension `n ≥ 3`. -/
theorem eEuclideanCapacity_ball_lt_top (n : ℕ) (hn : 3 ≤ n) :
    eEuclideanCapacity n hn (ball (0 : EuclideanSpace ℝ (Fin n)) 1) < ⊤ := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ := isCapacityAdmissible_contDiffBump hn χ
  refine (eEuclideanCapacity_le_of_isCapacityAdmissible hχ
    (interior_maximal (ball_subset_closedBall.trans fun x hx ↦
      (χ.one_of_mem_closedBall hx).ge) isOpen_ball)).trans_lt ?_
  rw [lintegral_enorm_sq_eq_eLpNorm_sq hχ.2.2.2.aestronglyMeasurable]
  exact ENNReal.pow_lt_top hχ.2.2.2.eLpNorm_lt_top

private lemma cutoff_fderiv_zero_off_annulus {n : ℕ}
    (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (hrIn : χ.rIn = 1) (hrOut : χ.rOut = 2)
    (k : ℕ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ closedBall 0 (2 * ((k : ℝ) + 1)) \ ball 0 ((k : ℝ) + 1)) :
    fderiv ℝ (fun y ↦ χ (((k : ℝ) + 1)⁻¹ • y)) x = 0 := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  by_cases hx1 : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1)
  · have hev : (fun y ↦ (χ (((k : ℝ) + 1)⁻¹ • y) : ℝ)) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hx1] with y hy
      exact χ.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hk).le,
          inv_mul_le_iff₀ hk, hrIn, mul_one]; exact (mem_ball_zero_iff.mp hy).le)
    rw [hev.fderiv_eq, fderiv_const_apply]
  · have hx2 : 2 * ((k : ℝ) + 1) < ‖x‖ := by
      by_contra hle; push Not at hle; exact hx ⟨mem_closedBall_zero_iff.mpr hle, hx1⟩
    have hev : (fun y ↦ (χ (((k : ℝ) + 1)⁻¹ • y) : ℝ)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx2] with y hy
      exact χ.zero_of_le_dist (by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hk).le, le_inv_mul_iff₀ hk,
          hrOut]; linarith [hy.le])
    rw [hev.fderiv_eq, fderiv_const_apply]

private lemma cutoff_err_eLpNorm_le {n : ℕ} (hn : 3 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {pstar : ℝ≥0∞} (hpstar_ne0 : pstar ≠ 0)
    (h2_le_pstar : 2 ≤ pstar)
    (hexp : pstar⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (hf : AEStronglyMeasurable f volume)
    (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (hrIn : χ.rIn = 1) (hrOut : χ.rOut = 2)
    {Cχ : ℝ} (hCχ_bd : Cχ ∈ upperBounds (range fun x ↦ ‖fderiv ℝ (χ : _ → ℝ) x‖))
    (hCχ_nn : 0 ≤ Cχ) (k : ℕ) :
    eLpNorm (fun x ↦ (fderiv ℝ (fun y ↦ χ (((k : ℝ) + 1)⁻¹ • y)) x).smulRight (f x)) 2 volume ≤
      (ENNReal.ofReal (2 * Cχ) *
        volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ^ ((1 : ℝ) / n)) *
        eLpNorm ((ball 0 ((k : ℝ) + 1))ᶜ.indicator f) pstar volume := by
  let R : ℝ := (k : ℝ) + 1; let A := closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) \ ball 0 R
  have hR : 0 < R := by positivity
  have hcd : ContDiff ℝ 1 (fun y ↦ χ (R⁻¹ • y)) := χ.contDiff.comp (contDiff_const_smul R⁻¹)
  have herr_asm : AEStronglyMeasurable
      (fun x ↦ (fderiv ℝ (fun y ↦ χ (R⁻¹ • y)) x).smulRight (f x)) volume :=
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) ℝ).aestronglyMeasurable_comp₂
      (hcd.continuous_fderiv one_ne_zero).aestronglyMeasurable hf
  have h1 : eLpNorm (fun x ↦ (fderiv ℝ (fun y ↦ χ (R⁻¹ • y)) x).smulRight (f x)) 2 volume ≤
      ENNReal.ofReal (R⁻¹ * Cχ) * eLpNorm f 2 (volume.restrict A) := by
    have hle : eLpNorm (fun x ↦ (fderiv ℝ (fun y ↦ χ (R⁻¹ • y)) x).smulRight (f x)) 2 volume ≤
        eLpNorm ((R⁻¹ * Cχ) • A.indicator f) 2 volume :=
      eLpNorm_mono_eNorm_ae herr_asm (.of_forall fun x ↦ by
        rw [Pi.smul_apply, eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
        by_cases hxA : x ∈ A
        · rw [indicator_of_mem hxA, ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_; rw [ContinuousLinearMap.norm_smulRight_apply]
          have hfd : ‖fderiv ℝ (fun y ↦ χ (R⁻¹ • y)) x‖ ≤ R⁻¹ * Cχ := by
            rw [fderiv_comp_smul (f := (χ : _ → ℝ)), norm_smul,
              Real.norm_of_nonneg (inv_pos.mpr hR).le]
            exact mul_le_mul_of_nonneg_left (hCχ_bd ⟨_, rfl⟩) (inv_pos.mpr hR).le
          exact mul_le_mul hfd le_rfl (norm_nonneg _) (by positivity)
        · rw [cutoff_fderiv_zero_off_annulus χ hrIn hrOut k hxA]; simp)
    rwa [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity),
      eLpNorm_indicator_eq_eLpNorm_restrict
        (measurableSet_closedBall.diff measurableSet_ball).nullMeasurableSet] at hle
  have h2 : eLpNorm f 2 (volume.restrict A) ≤
      eLpNorm f pstar (volume.restrict A) * (volume A) ^ (1 / (n : ℝ)) := by
    have hfin : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    have hto := congrArg ENNReal.toReal hexp
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hpstar_ne0)
      (ENNReal.inv_ne_top.mpr (by rw [hfin]; exact Nat.cast_ne_zero.mpr (by omega))),
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv, hfin,
      ENNReal.toReal_natCast] at hto
    simpa only [Measure.restrict_apply_univ, show 1 / (2 : ℝ≥0∞).toReal - 1 / pstar.toReal =
      1 / (n : ℝ) by simp only [one_div]; linarith] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ h2_le_pstar hf.restrict (μ := volume.restrict A)
  have hvol : (volume A) ^ (1 / (n : ℝ)) ≤ ENNReal.ofReal (2 * R) *
      volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ^ (1 / (n : ℝ)) := by
    refine (ENNReal.rpow_le_rpow (measure_mono Set.sdiff_subset) (by positivity)).trans ?_
    rw [Measure.addHaar_closedBall volume 0 (by positivity), finrank_euclideanSpace_fin,
      Measure.addHaar_closedBall volume 0 zero_le_one, one_pow, ENNReal.ofReal_one, one_mul,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← Real.rpow_natCast,
      ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (by positivity : (n : ℝ) ≠ 0), Real.rpow_one]
  have hfp : eLpNorm f pstar (volume.restrict A) ≤
      eLpNorm ((ball 0 R)ᶜ.indicator f) pstar volume := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.compl.nullMeasurableSet]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono (Set.sdiff_subset_compl _ _) le_rfl)
  have hmul : ENNReal.ofReal (R⁻¹ * Cχ) * ENNReal.ofReal (2 * R) = ENNReal.ofReal (2 * Cχ) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hR.ne']
  exact (h1.trans (mul_le_mul_right (h2.trans (mul_le_mul hfp hvol zero_le zero_le)) _)).trans_eq
    (by rw [mul_comm (eLpNorm _ pstar volume) _, ← mul_assoc, ← mul_assoc, hmul])

/-- **Whole-space Gagliardo–Nirenberg–Sobolev inequality** for capacity-admissible pairs
in dimension `n ≥ 3`. -/
theorem eLpNorm_le_mul_eLpNorm_of_isCapacityAdmissible {n : ℕ} (hn : 3 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hf : IsCapacityAdmissible n hn f G) :
    eLpNorm f (ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) - 2))) volume ≤
      SNormLESNormFDerivOfEqConst ℝ (volume : Measure (EuclideanSpace ℝ (Fin n))) 2 *
        eLpNorm G 2 volume := by
  let pstar : ℝ≥0∞ := ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) - 2))
  obtain ⟨hpstar_top, hpstar_ne0, h2_le_pstar, hexp⟩ := pstar_eq_props hn
  rcases hf with ⟨_, hf_memLp, hf_weak, hG_memLp⟩
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨Cχ, hCχ_bd⟩ := ((χ.contDiff.continuous_fderiv one_ne_zero).norm)
    |>.bddAbove_range_of_hasCompactSupport (χ.hasCompactSupport.fderiv ℝ).norm
  let ψ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := χ (((k : ℝ) + 1)⁻¹ • x)
  let u (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := ψ k x * f x
  let err (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) := (fderiv ℝ (ψ k) x).smulRight (f x)
  let Du (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) := ψ k x • G x + err k x
  have hψ_cd (k : ℕ) : ContDiff ℝ ∞ (ψ k) := χ.contDiff.comp (contDiff_const_smul _)
  have hψG_le (k : ℕ) : eLpNorm (fun x ↦ ψ k x • G x) 2 volume ≤ eLpNorm G 2 volume :=
    eLpNorm_mono_eNorm_ae
      ((hψ_cd k).continuous.aestronglyMeasurable.smul hG_memLp.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg χ.nonneg]
        exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr χ.le_one))
  have herr_le (k : ℕ) := cutoff_err_eLpNorm_le hn hpstar_ne0 h2_le_pstar hexp
    hf_memLp.aestronglyMeasurable χ rfl rfl hCχ_bd ((norm_nonneg _).trans (hCχ_bd ⟨0, rfl⟩)) k
  have hu_mem2 (k : ℕ) : MemLp (u k) 2 volume := by
    let K := closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ((k : ℝ) + 1))
    have : Fact (volume K < ⊤) := ⟨measure_closedBall_lt_top⟩
    have hf_ind : eLpNorm (K.indicator f) 2 volume < (⊤ : ℝ≥0∞) := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall.nullMeasurableSet]
      exact ((hf_memLp.restrict K).mono_exponent h2_le_pstar).eLpNorm_lt_top
    refine lt_of_le_of_lt (eLpNorm_mono_eNorm_ae
      ((hψ_cd k).continuous.aestronglyMeasurable.mul hf_memLp.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)) hf_ind
    by_cases hxK : x ∈ K
    · dsimp only [u]; rw [indicator_of_mem hxK, eNorm_mul, Real.eNorm_eq_ofReal_abs (ψ k x)]
      exact mul_le_of_le_one_left zero_le
        (ENNReal.ofReal_le_one.mpr (abs_of_nonneg χ.nonneg ▸ χ.le_one))
    · have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h0 : ψ k x = 0 := χ.zero_of_le_dist (by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hk).le, le_inv_mul_iff₀ hk]
        dsimp only [χ]; linarith [show 2 * ((k : ℝ) + 1) < ‖x‖ by
          simpa [K, mem_closedBall_zero_iff, not_le] using hxK])
      simp [u, h0]
  have hDu_mem2 (k : ℕ) : MemLp (Du k) 2 volume := by
    have h1 : MemLp (fun x ↦ ψ k x • G x) 2 volume := (hψG_le k).trans_lt hG_memLp.eLpNorm_lt_top
    exact h1.add (lt_of_le_of_lt (herr_le k) (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
        measure_closedBall_lt_top.ne))
      (hf_memLp.indicator measurableSet_ball.compl.nullMeasurableSet).eLpNorm_lt_top))
  have hsob (k : ℕ) : eLpNorm (u k) pstar volume ≤
      SNormLESNormFDerivOfEqConst ℝ (volume : Measure (EuclideanSpace ℝ (Fin n))) 2 *
        (eLpNorm G 2 volume + eLpNorm (err k) 2 volume) := by
    have hwk : HasWeakFDerivOn volume ⊤ (u k) (Du k) := by
      simpa only [u, smul_eq_mul] using hf_weak.contDiff_smul (hψ_cd k)
    obtain ⟨w, hwv, hwg⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      (by simpa using hu_mem2 k) (by simpa using hDu_mem2 k) hwk
    have hgrad_eq : ENNReal.ofReal ‖W1p.gradient w‖ = eLpNorm (Du k) 2 volume := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top _).ne,
        eLpNorm_congr_ae hwg, Opens.coe_top, Measure.restrict_univ]
      exact eLpNorm_congr_norm_ae
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous
          |>.comp_aestronglyMeasurable (hDu_mem2 k).aestronglyMeasurable)
        (hDu_mem2 k).aestronglyMeasurable (.of_forall fun _ ↦ LinearIsometryEquiv.norm_map _ _)
    calc eLpNorm (u k) pstar volume
        = ENNReal.ofReal ‖W1p.sobolevEmbeddingTopL hpstar_top hexp w‖ := by
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top _).ne,
            eLpNorm_congr_ae (W1p.coeFn_sobolevEmbeddingTopL hpstar_top hexp w),
            eLpNorm_congr_ae hwv, Opens.coe_top, Measure.restrict_univ]
      _ ≤ ENNReal.ofReal (SNormLESNormFDerivOfEqConst ℝ
            (volume : Measure (EuclideanSpace ℝ (Fin n))) 2 * ‖W1p.gradient w‖) :=
          ENNReal.ofReal_le_ofReal (W1p.norm_sobolevEmbeddingTopL_le hpstar_top hexp w)
      _ = SNormLESNormFDerivOfEqConst ℝ
            (volume : Measure (EuclideanSpace ℝ (Fin n))) 2 * eLpNorm (Du k) 2 volume := by
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, hgrad_eq]
      _ ≤ _ := mul_le_mul_right ((eLpNorm_add_le (p := 2) (μ := volume)
          (f := fun x ↦ ψ k x • G x) (g := err k) one_le_two).trans
          (add_le_add (hψG_le k) le_rfl)) _
  have htend_u : Tendsto (fun k ↦ eLpNorm (u k - f) pstar volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_sub_of_ae_tendsto hpstar_top
      (Eventually.of_forall fun k ↦ (hu_mem2 k).aestronglyMeasurable) hf_memLp
      (Eventually.of_forall fun k ↦ .of_forall fun x ↦ by
        change ‖u k x - f x‖ₑ ≤ (1 : ℝ≥0∞) * ‖f x‖ₑ; rw [one_mul, ← sub_one_mul, eNorm_mul]
        exact mul_le_of_le_one_left zero_le (by
          rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_one.mpr (abs_le.mpr
            ⟨by linarith [χ.nonneg (x := ((k : ℝ) + 1)⁻¹ • x)],
             by linarith [χ.le_one (x := ((k : ℝ) + 1)⁻¹ • x)]⟩)))
      (.of_forall fun x ↦ tendsto_const_nhds.congr' <|
        (tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖x‖).mono fun k hk ↦ by
          have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hone : ψ k x = 1 := χ.one_of_mem_closedBall (by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hkpos).le,
              inv_mul_le_iff₀ hkpos, mul_one]; linarith)
          simp [u, hone])
  have htend_tail : Tendsto (fun k : ℕ ↦
      eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1))ᶜ.indicator f) pstar volume)
      atTop (𝓝 0) := by
    simpa only [sub_zero] using tendsto_eLpNorm_sub_of_ae_tendsto (m := volume) (l := atTop)
      (C := 1) hpstar_top
      (f := fun k : ℕ ↦ (ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1))ᶜ.indicator f) (g := 0)
      (Eventually.of_forall fun _ ↦
        hf_memLp.aestronglyMeasurable.indicator measurableSet_ball.compl)
      hf_memLp (Eventually.of_forall fun _ ↦ .of_forall fun x ↦ by
        rw [Pi.zero_apply, sub_zero, ENNReal.coe_one, one_mul]
        exact eNorm_indicator_le_eNorm_self _ x)
      (.of_forall fun x ↦ tendsto_const_nhds.congr' <|
        (tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖x‖).mono fun k hk ↦
          (indicator_of_notMem (notMem_compl_iff.mpr (by rw [mem_ball_zero_iff]; linarith)) f).symm)
  have htend_err : Tendsto (fun k ↦ eLpNorm (err k) 2 volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) herr_le
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul htend_tail
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne).ne))
  exact ge_of_tendsto (by simpa only [add_zero] using
    (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add htend_err)
      (a := (SNormLESNormFDerivOfEqConst ℝ
        (volume : Measure (EuclideanSpace ℝ (Fin n))) 2 : ℝ≥0∞))
      (Or.inr ENNReal.coe_ne_top)).add htend_u) (.of_forall fun k ↦ by
    have htri : eLpNorm f pstar volume ≤
        eLpNorm (u k) pstar volume + eLpNorm (f - u k) pstar volume := by
      conv_lhs => rw [show f = u k + (f - u k) from (add_sub_cancel _ _).symm]
      exact eLpNorm_add_le (one_le_of_inv_add_eq_inv hexp)
    rw [show f - u k = -(u k - f) from (neg_sub _ _).symm, eLpNorm_neg] at htri
    exact htri.trans (add_le_add (hsob k) le_rfl))

/-- **Strict positivity of the Euclidean $2$-capacity of the unit ball** in dimension `n ≥ 3`. -/
theorem euclideanCapacity_ball_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < euclideanCapacity n hn (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  let pstar : ℝ≥0∞ := ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) - 2))
  obtain ⟨hpstar_top, hpstar_ne0, _, _⟩ := pstar_eq_props hn
  let c₀ : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ (1 / pstar.toReal)
  have hc₀_pos : 0 < c₀ := ENNReal.rpow_pos
    (isOpen_ball.measure_pos volume (nonempty_ball.mpr one_pos)) measure_ball_lt_top.ne
  let C : ℝ≥0∞ :=
    (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (EuclideanSpace ℝ (Fin n))) 2 : ℝ≥0)
  have hball_lb (f G) (hf : IsCapacityAdmissible n hn f G)
      (hball : ball (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ interior {x | 1 ≤ f x}) :
      c₀ ≤ C * eLpNorm G 2 volume := by
    have hconst : eLpNorm (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) pstar
        (volume.restrict (ball 0 1)) = c₀ := by
      dsimp only [c₀, pstar]; rw [eLpNorm_const' (1 : ℝ) hpstar_ne0 hpstar_top,
        Measure.restrict_apply_univ, eNorm_one, one_mul, one_div]
    have h1 : c₀ ≤ eLpNorm f pstar (volume.restrict (ball 0 1)) := by
      rw [← hconst]; refine eLpNorm_mono_eNorm_ae aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [eNorm_one, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf.1 x), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hball.trans interior_subset hx)
    exact h1.trans ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (eLpNorm_le_mul_eLpNorm_of_isCapacityAdmissible hn hf))
  have he_pos :
      (c₀ / C) ^ 2 ≤ eEuclideanCapacity n hn (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    le_eEuclideanCapacity fun f G hf hball ↦ by
      rw [lintegral_enorm_sq_eq_eLpNorm_sq hf.2.2.2.aestronglyMeasurable]
      gcongr; exact ENNReal.div_le_of_le_mul' (hball_lb f G hf hball)
  rw [euclideanCapacity_def]
  exact ENNReal.toReal_pos (ENNReal.pow_pos (ENNReal.div_pos hc₀_pos.ne' ENNReal.coe_ne_top) 2
    |>.trans_le he_pos).ne' (eEuclideanCapacity_ball_lt_top n hn).ne

/-- In dimension `n ≥ 3`, the extended Euclidean $2$-capacity of the entire space is `⊤`. -/
theorem eEuclideanCapacity_univ {n : ℕ} (hn : 3 ≤ n) :
    eEuclideanCapacity n hn (univ : Set (EuclideanSpace ℝ (Fin n))) = ⊤ := by
  by_contra hne; have hpos := euclideanCapacity_ball_pos hn
  let cap1 := euclideanCapacity n hn (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  let capU := euclideanCapacity n hn (univ : Set (EuclideanSpace ℝ (Fin n)))
  let R : ℝ := max 1 (capU / cap1 + 1)
  have hmono : euclideanCapacity n hn (ball (0 : EuclideanSpace ℝ (Fin n)) R) ≤ capU :=
    euclideanCapacity_mono (subset_univ _) hne
  rw [euclideanCapacity_ball hn 0 (zero_lt_one.trans_le (le_max_left _ _))] at hmono
  have hpow_ge : R ≤ R ^ (n - 2) := le_self_pow₀ (le_max_left _ _) (by omega)
  have h1 : capU < (capU / cap1 + 1) * cap1 := by
    rw [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul]; linarith
  linarith [h1.trans_le (mul_le_mul_of_nonneg_right (le_max_right 1 _) hpos.le),
    mul_le_mul_of_nonneg_right hpow_ge hpos.le]

/-- A nonnegative compactly supported Lipschitz function on `ℝⁿ` (`n ≥ 3`) is capacity-admissible
with weak derivative `fderiv ℝ f`. -/
theorem isCapacityAdmissible_fderiv_of_lipschitzWith {n : ℕ} (hn : 3 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_lip : LipschitzWith K f) (hf_cpt : HasCompactSupport f) :
    IsCapacityAdmissible n hn f (fderiv ℝ f) := by
  refine ⟨hf_nonneg, hf_lip.continuous.memLp_of_hasCompactSupport hf_cpt,
    hf_lip.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv, ?_⟩
  let S := tsupport f
  have hle : eLpNorm (fderiv ℝ f) 2 volume ≤
      eLpNorm ((K : ℝ) • S.indicator (fun _ ↦ (1 : ℝ))) 2 volume :=
    eLpNorm_mono_eNorm_ae (measurable_fderiv ℝ f).aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Pi.smul_apply, eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg K.coe_nonneg]
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, eNorm_one, mul_one, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (norm_fderiv_le_of_lipschitz ℝ hf_lip)
      · rw [fderiv_of_notMem_tsupport ℝ hx, indicator_of_notMem hx]; simp)
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg K.coe_nonneg,
    eLpNorm_indicator_eq_eLpNorm_restrict hf_cpt.isCompact.measurableSet.nullMeasurableSet,
    eLpNorm_const' (1 : ℝ) two_ne_zero ENNReal.ofNat_ne_top, Measure.restrict_apply_univ,
    eNorm_one, one_mul, ENNReal.toReal_ofNat] at hle
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hf_cpt.isCompact.measure_lt_top.ne))

/-- Capacity upper bound for a nonnegative compactly supported Lipschitz function (`n ≥ 3`). -/
theorem euclideanCapacity_le_integral_fderiv_sq_of_lipschitzWith {n : ℕ} (hn : 3 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_lip : LipschitzWith K f) (hf_cpt : HasCompactSupport f)
    (hA : A ⊆ {x | 1 < f x}) :
    euclideanCapacity n hn A ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂volume := by
  have hadm := isCapacityAdmissible_fderiv_of_lipschitzWith hn hf_nonneg hf_lip hf_cpt
  have hle := eEuclideanCapacity_le_of_isCapacityAdmissible hadm
    (hA.trans (interior_maximal (fun _ (hx : (1 : ℝ) < f _) ↦ hx.le)
      (isOpen_lt continuous_const hf_lip.continuous)))
  have hsq_int : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hadm.2.2.2.aestronglyMeasurable).mp hadm.2.2.2
  have hint_eq : ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ 2 ∂volume =
      ENNReal.ofReal (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂volume) := by
    conv_lhs => arg 2; ext x; rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact (ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _)).symm
  rw [hint_eq] at hle; rw [euclideanCapacity_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _))

-- Active positive witness for `IsCapacityAdmissible` in dimension `3`.
example :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ)
      (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ),
      IsCapacityAdmissible 3 le_rfl f G :=
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1, 2, one_pos, one_lt_two⟩
  ⟨χ, fderiv ℝ χ, isCapacityAdmissible_contDiffBump le_rfl χ⟩

/-- Active negative witness for `IsCapacityAdmissible` in dimension `3`: `1` fails `L^6`. -/
theorem not_isCapacityAdmissible_const_one_three :
    ¬ IsCapacityAdmissible 3 le_rfl (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) 0 := by
  rintro ⟨-, hmem, -, -⟩
  have hp6 : ENNReal.ofReal (2 * ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 2)) = (6 : ℝ≥0∞) := by norm_num
  rw [MemLp, hp6] at hmem
  have h60 : (6 : ℝ≥0∞) ≠ 0 := by norm_num
  have h6t : (6 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞) := by norm_num
  have hnorm : eLpNorm (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) 6 volume = ⊤ := by
    simp [eLpNorm_const' (1 : ℝ) h60 h6t, measure_univ_of_isAddLeftInvariant volume]
  exact hmem.ne hnorm

/-- Non-vacuous positive witness: the unit ball in `ℝ³` has strictly positive capacity. -/
theorem euclideanCapacity_ball_three_pos :
    0 < euclideanCapacity 3 le_rfl (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  euclideanCapacity_ball_pos le_rfl

/-- Non-tautology witness: the entire space `ℝ³` has infinite extended capacity. -/
theorem eEuclideanCapacity_univ_three_eq_top :
    eEuclideanCapacity 3 le_rfl (univ : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ :=
  eEuclideanCapacity_univ le_rfl

end PaperLib
