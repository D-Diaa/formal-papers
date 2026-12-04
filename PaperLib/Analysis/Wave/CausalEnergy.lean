/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.MovingConeCutoff
public import PaperLib.Analysis.Wave.WeakLaplacianIBP

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Moving Backward-Cone Energy Identities and Differential Inequalities

This module develops the smoothly localized moving-cone kinetic+gradient and full wave energy
functionals on whole-space Bochner–Sobolev wave fields `TauCeti.SpacetimeSobolev ⊤ s T` (`2 ≤ s`)
and proves their differential inequalities along `[0, max 0 T]`:

1. **Moving-Cone Energy Functionals (`kineticGradConeEnergy`, `movingConeEnergy`)**:
   packages
   $$\mathcal{E}_{\mathrm{kg}}(t) = \frac{1}{2} \int_{\mathbb{R}^3} \chi(t, x)
     \bigl((\partial_t u(t, x))^2 + \|\nabla u(t, x)\|^2\bigr)\,dx$$
   and $\mathcal{E}(t) = \mathcal{E}_{\mathrm{kg}}(t) + \frac{1}{2}\int_{\mathbb{R}^3} \chi(t, x)\,
   u(t, x)^2\,dx$, proving time continuity and nonnegativity.
2. **Differential Inequalities (`hasDerivWithinAt_kineticGradConeEnergy_le`,
   `hasDerivWithinAt_movingConeL2_le`)**:
   differentiates the smoothly weighted `L²` pairings via `HasDerivWithinAt.clm_apply` and
   `WeakLaplacianIBP.integral_weakLaplacianL_mul_cutoff_eq`, cancelling the lateral cone boundary
   flux against `‖∇_x χ‖ = -∂_t χ`.

## Main declarations

* `HyperbolicWave.kineticGradConeEnergy`
* `HyperbolicWave.movingConeEnergy`
* `HyperbolicWave.continuous_kineticGradConeEnergy`
* `HyperbolicWave.continuous_movingConeEnergy`
* `HyperbolicWave.kineticGradConeEnergy_nonneg`
* `HyperbolicWave.movingConeEnergy_nonneg`
* `HyperbolicWave.hasDerivWithinAt_kineticGradConeEnergy_le`
* `HyperbolicWave.hasDerivWithinAt_movingConeL2_le`

## Source correspondence

* L. C. Evans, *Partial Differential Equations*, 2nd ed. (AMS, 2010), §2.4.3 & §7.2.
* J. Rauch, *Hyperbolic Partial Differential Equations and Geometric Optics* (AMS, 2012), Ch. 4.
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff Gradient RealInnerProductSpace

namespace HyperbolicWave

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Moving-cone energy functionals, continuity, and nonnegativity -/

section MovingConeEnergy

private lemma ae_of_ae_top {P : E3 → Prop}
    (h : ∀ᵐ x ∂(volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3), P x) :
    ∀ᵐ x ∂(volume : Measure E3), P x := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using h

private lemma aestronglyMeasurable_of_top {F : Type*} [NormedAddCommGroup F] {f : E3 → F}
    (h : AEStronglyMeasurable f ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))) :
    AEStronglyMeasurable f volume := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using h

private noncomputable def waveDt1Lp {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (u : TauCeti.SpacetimeSobolev ⊤ s T) (t : ℝ) :
    Lp ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) :=
  TauCeti.Wkp.value (s - 1) (u.dt1 (Nat.le_of_succ_le hs) t)

private noncomputable def waveGradLp {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (u : TauCeti.SpacetimeSobolev ⊤ s T) (t : ℝ) :
    Lp E3 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) :=
  TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.lowerOrderIter hs (u.evalTime t)))

private noncomputable def waveValLp {s : ℕ} {T : ℝ}
    (u : TauCeti.SpacetimeSobolev ⊤ s T) (t : ℝ) :
    Lp ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) :=
  TauCeti.Wkp.value s (u.evalTime t)

/-- Smooth moving-cone kinetic plus spatial-gradient energy
`(1 / 2) * ∫ χ(t, x) ((∂_t u(t, x))^2 + ‖∇ u(t, x)‖^2) dx`. -/
def kineticGradConeEnergy {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (u : TauCeti.SpacetimeSobolev ⊤ s T) (x₀ : E3) (R₀ δ : ℝ) (hδ : 0 < δ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (⟪bcfSmulL2 volume (movingConeCutoffBcf x₀ R₀ δ t hδ)
        (TauCeti.Wkp.value (s - 1) (u.dt1 (Nat.le_of_succ_le hs) t)),
        TauCeti.Wkp.value (s - 1) (u.dt1 (Nat.le_of_succ_le hs) t)⟫_ℝ +
      ⟪bcfSmulL2 volume (movingConeCutoffBcf x₀ R₀ δ t hδ)
        (TauCeti.W1p.gradient
          (TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.lowerOrderIter hs (u.evalTime t)))),
        TauCeti.W1p.gradient
          (TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.lowerOrderIter hs (u.evalTime t)))⟫_ℝ)

/-- Definitional unfolding of `HyperbolicWave.kineticGradConeEnergy`. -/
theorem kineticGradConeEnergy_def {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (u : TauCeti.SpacetimeSobolev ⊤ s T) (x₀ : E3) (R₀ δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    kineticGradConeEnergy hs u x₀ R₀ δ hδ t =
      (1 / 2 : ℝ) *
        (⟪bcfSmulL2 volume (movingConeCutoffBcf x₀ R₀ δ t hδ)
            (TauCeti.Wkp.value (s - 1) (u.dt1 (Nat.le_of_succ_le hs) t)),
            TauCeti.Wkp.value (s - 1) (u.dt1 (Nat.le_of_succ_le hs) t)⟫_ℝ +
          ⟪bcfSmulL2 volume (movingConeCutoffBcf x₀ R₀ δ t hδ)
            (TauCeti.W1p.gradient
              (TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.lowerOrderIter hs (u.evalTime t)))),
            TauCeti.W1p.gradient
              (TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.lowerOrderIter hs (u.evalTime t)))⟫_ℝ) :=
  (rfl)

/-- Full moving-cone wave energy
`(1 / 2) * ∫ χ(t, x) ((∂_t u(t, x))^2 + ‖∇ u(t, x)‖^2 + u(t, x)^2) dx`. -/
def movingConeEnergy {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (u : TauCeti.SpacetimeSobolev ⊤ s T) (x₀ : E3) (R₀ δ : ℝ) (hδ : 0 < δ) (t : ℝ) : ℝ :=
  kineticGradConeEnergy hs u x₀ R₀ δ hδ t +
    (1 / 2 : ℝ) *
      ⟪bcfSmulL2 volume (movingConeCutoffBcf x₀ R₀ δ t hδ)
        (TauCeti.Wkp.value s (u.evalTime t)),
        TauCeti.Wkp.value s (u.evalTime t)⟫_ℝ

/-- Definitional unfolding of `HyperbolicWave.movingConeEnergy`. -/
theorem movingConeEnergy_def {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (u : TauCeti.SpacetimeSobolev ⊤ s T) (x₀ : E3) (R₀ δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    movingConeEnergy hs u x₀ R₀ δ hδ t =
      kineticGradConeEnergy hs u x₀ R₀ δ hδ t +
        (1 / 2 : ℝ) *
          ⟪bcfSmulL2 volume (movingConeCutoffBcf x₀ R₀ δ t hδ)
            (TauCeti.Wkp.value s (u.evalTime t)),
            TauCeti.Wkp.value s (u.evalTime t)⟫_ℝ := (rfl)

private lemma kineticGradConeEnergy_eq_helpers {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (u : TauCeti.SpacetimeSobolev ⊤ s T) (x₀ : E3) (R₀ δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    kineticGradConeEnergy hs u x₀ R₀ δ hδ t =
      (1 / 2 : ℝ) *
        (⟪bcfSmulL2 volume (movingConeCutoffBcf x₀ R₀ δ t hδ) (waveDt1Lp hs u t),
            waveDt1Lp hs u t⟫_ℝ +
          ⟪bcfSmulL2 volume (movingConeCutoffBcf x₀ R₀ δ t hδ) (waveGradLp hs u t),
            waveGradLp hs u t⟫_ℝ) := rfl

private lemma movingConeEnergy_eq_helpers {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (u : TauCeti.SpacetimeSobolev ⊤ s T) (x₀ : E3) (R₀ δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    movingConeEnergy hs u x₀ R₀ δ hδ t =
      kineticGradConeEnergy hs u x₀ R₀ δ hδ t +
        (1 / 2 : ℝ) *
          ⟪bcfSmulL2 volume (movingConeCutoffBcf x₀ R₀ δ t hδ) (waveValLp u t),
            waveValLp u t⟫_ℝ := rfl

private lemma hasDerivWithinAt_waveDt1Lp {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (u : TauCeti.SpacetimeSobolev ⊤ s T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (max 0 T)) :
    HasDerivWithinAt (waveDt1Lp hs u) (TauCeti.Wkp.value (s - 2) (u.dt2 hs t))
      (Set.Icc 0 (max 0 T)) t := by
  let L : TauCeti.Wkp (volume : Measure E3) ⊤ 2 (s - 2) →L[ℝ]
      Lp ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) :=
    TauCeti.Wkp.valueL (s - 2)
  have hd := L.hasFDerivAt.comp_hasDerivWithinAt t (u.hasDerivWithinAt_slice 1 hs t ht)
  have hfun : ∀ τ : ℝ, L (TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ 1) s)
      (u.slice 1 (Nat.le_of_succ_le hs) τ)) = waveDt1Lp hs u τ := fun τ ↦ by
    dsimp only [L, waveDt1Lp]
    rw [TauCeti.Wkp.valueL_apply, TauCeti.Wkp.value_lowerOrderIter,
      TauCeti.SpacetimeSobolev.dt1_def]
  have hder : L (u.slice (1 + 1) hs t) = TauCeti.Wkp.value (s - 2) (u.dt2 hs t) := by
    dsimp only [L]
    rw [TauCeti.Wkp.valueL_apply, TauCeti.SpacetimeSobolev.dt2_def]
  exact (hd.congr (fun τ _ ↦ (hfun τ).symm) (hfun t).symm).congr_deriv hder

private lemma hasDerivWithinAt_waveGradLp {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (u : TauCeti.SpacetimeSobolev ⊤ s T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (max 0 T)) :
    HasDerivWithinAt (waveGradLp hs u)
      (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 0
        (TauCeti.Wkp.lowerOrderIter (by omega : 1 ≤ s - 1)
          (u.dt1 (Nat.le_of_succ_le hs) t))))
      (Set.Icc 0 (max 0 T)) t := by
  let L : TauCeti.Wkp (volume : Measure E3) ⊤ 2 (s - 1) →L[ℝ]
      Lp E3 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) :=
    TauCeti.W1p.gradientL.comp
      ((TauCeti.Wkp.firstOrderL 0).comp (TauCeti.Wkp.lowerOrderIterL 1 (by omega : 1 ≤ s - 1)))
  have hd := L.hasFDerivAt.comp_hasDerivWithinAt t
    (u.hasDerivWithinAt_slice 0 (Nat.le_of_succ_le hs) t ht)
  have heq : ∀ τ : ℝ, L (TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ 0) s)
      (u.slice 0 (Nat.zero_le s) τ)) = waveGradLp hs u τ := fun τ ↦ by
    dsimp only [L, waveGradLp, ContinuousLinearMap.comp_apply]
    rw [TauCeti.Wkp.lowerOrderIterL_apply, TauCeti.Wkp.firstOrderL_apply,
      TauCeti.W1p.gradientL_apply, TauCeti.Wkp.lowerOrderIter_lowerOrderIter]
    congr 1
    have h1 : TauCeti.Wkp.lowerOrderIter (by omega : 1 ≤ s) (u.slice 0 (Nat.zero_le s) τ) =
        TauCeti.Wkp.lowerOrderIter (by omega : 1 ≤ 2)
          (TauCeti.Wkp.lowerOrderIter hs (u.evalTime τ)) := by
      rw [← TauCeti.SpacetimeSobolev.evalTime_def,
        TauCeti.Wkp.lowerOrderIter_lowerOrderIter (by omega : 1 ≤ 2) hs (u.evalTime τ)]
    rw [h1, TauCeti.Wkp.firstOrder_succ, TauCeti.Wkp.lowerOrderIter_step]
  have hder : L (u.slice (0 + 1) (Nat.le_of_succ_le hs) t) =
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 0
        (TauCeti.Wkp.lowerOrderIter (by omega : 1 ≤ s - 1)
          (u.dt1 (Nat.le_of_succ_le hs) t))) := by
    dsimp only [L, ContinuousLinearMap.comp_apply]
    rw [TauCeti.Wkp.lowerOrderIterL_apply, TauCeti.Wkp.firstOrderL_apply,
      TauCeti.W1p.gradientL_apply, TauCeti.SpacetimeSobolev.dt1_def]
  exact (hd.congr (fun τ _ ↦ (heq τ).symm) (heq t).symm).congr_deriv hder

private lemma hasDerivWithinAt_waveValLp {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (u : TauCeti.SpacetimeSobolev ⊤ s T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (max 0 T)) :
    HasDerivWithinAt (waveValLp u) (waveDt1Lp hs u t) (Set.Icc 0 (max 0 T)) t := by
  let L : TauCeti.Wkp (volume : Measure E3) ⊤ 2 (s - 1) →L[ℝ]
      Lp ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) :=
    TauCeti.Wkp.valueL (s - 1)
  have hd := L.hasFDerivAt.comp_hasDerivWithinAt t
    (u.hasDerivWithinAt_slice 0 (Nat.le_of_succ_le hs) t ht)
  have hfun : ∀ τ : ℝ, L (TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ 0) s)
      (u.slice 0 (Nat.zero_le s) τ)) = waveValLp u τ := fun τ ↦ by
    dsimp only [L, waveValLp]
    rw [TauCeti.Wkp.valueL_apply, TauCeti.Wkp.value_lowerOrderIter,
      TauCeti.SpacetimeSobolev.evalTime_def]
    rfl
  have hder : L (u.slice (0 + 1) (Nat.le_of_succ_le hs) t) = waveDt1Lp hs u t := by
    dsimp only [L, waveDt1Lp]
    rw [TauCeti.Wkp.valueL_apply, TauCeti.SpacetimeSobolev.dt1_def]
  exact (hd.congr (fun τ _ ↦ (hfun τ).symm) (hfun t).symm).congr_deriv hder

private lemma hasDerivWithinAt_weightedInner_real
    {g' : E3 →ᵇ ℝ} {f : ℝ → E3 →ᵇ ℝ}
    {v : ℝ → Lp ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))}
    {v' : Lp ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))} {S : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f g' S t) (hv : HasDerivWithinAt v v' S t) :
    HasDerivWithinAt (fun τ ↦ ⟪bcfSmulL2 (E := E3) (F := ℝ) volume (f τ) (v τ), v τ⟫_ℝ)
      (∫ x : E3, g' x * ‖(v t : E3 → ℝ) x‖ ^ 2 ∂volume +
        2 * ∫ x : E3, (f t) x * ⟪v' x, (v t : E3 → ℝ) x⟫_ℝ ∂volume) S t := by
  have hB_fd : HasFDerivAt (bcfSmulL2 (E := E3) (F := ℝ) volume)
      (bcfSmulL2 (E := E3) (F := ℝ) volume) (f t) :=
    (bcfSmulL2 (E := E3) (F := ℝ) volume).hasFDerivAt
  have hB : HasDerivWithinAt (fun τ ↦ bcfSmulL2 (E := E3) (F := ℝ) volume (f τ))
      (bcfSmulL2 (E := E3) (F := ℝ) volume g') S t :=
    hB_fd.comp_hasDerivWithinAt t hf
  have hBv := hB.clm_apply hv
  have hin := hBv.inner ℝ hv
  have hadd := inner_add_left (𝕜 := ℝ)
    (bcfSmulL2 (E := E3) (F := ℝ) volume g' (v t))
    (bcfSmulL2 (E := E3) (F := ℝ) volume (f t) v') (v t)
  have hi1 := inner_bcfSmulL2_eq_integral volume (f t) (v t) v'
  have hi2 := inner_bcfSmulL2_eq_integral volume g' (v t) (v t)
  have hi3 := inner_bcfSmulL2_eq_integral volume (f t) v' (v t)
  have h1 : ∫ x : E3, (f t) x * ⟪(v t : E3 → ℝ) x, v' x⟫_ℝ ∂volume =
      ∫ x : E3, (f t) x * ⟪v' x, (v t : E3 → ℝ) x⟫_ℝ ∂volume :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [real_inner_comm])
  have h2 : ∫ x : E3, g' x * ⟪(v t : E3 → ℝ) x, (v t : E3 → ℝ) x⟫_ℝ ∂volume =
      ∫ x : E3, g' x * ‖(v t : E3 → ℝ) x‖ ^ 2 ∂volume :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [real_inner_self_eq_norm_sq])
  exact hin.congr_deriv (by linarith)

private lemma hasDerivWithinAt_weightedInner_E3
    {g' : E3 →ᵇ ℝ} {f : ℝ → E3 →ᵇ ℝ}
    {v : ℝ → Lp E3 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))}
    {v' : Lp E3 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))} {S : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f g' S t) (hv : HasDerivWithinAt v v' S t) :
    HasDerivWithinAt (fun τ ↦ ⟪bcfSmulL2 (E := E3) (F := E3) volume (f τ) (v τ), v τ⟫_ℝ)
      (∫ x : E3, g' x * ‖(v t : E3 → E3) x‖ ^ 2 ∂volume +
        2 * ∫ x : E3, (f t) x * ⟪v' x, (v t : E3 → E3) x⟫_ℝ ∂volume) S t := by
  have hB_fd : HasFDerivAt (bcfSmulL2 (E := E3) (F := E3) volume)
      (bcfSmulL2 (E := E3) (F := E3) volume) (f t) :=
    (bcfSmulL2 (E := E3) (F := E3) volume).hasFDerivAt
  have hB : HasDerivWithinAt (fun τ ↦ bcfSmulL2 (E := E3) (F := E3) volume (f τ))
      (bcfSmulL2 (E := E3) (F := E3) volume g') S t :=
    hB_fd.comp_hasDerivWithinAt t hf
  have hBv := hB.clm_apply hv
  have hin := hBv.inner ℝ hv
  have hadd := inner_add_left (𝕜 := ℝ)
    (bcfSmulL2 (E := E3) (F := E3) volume g' (v t))
    (bcfSmulL2 (E := E3) (F := E3) volume (f t) v') (v t)
  have hi1 := inner_bcfSmulL2_eq_integral volume (f t) (v t) v'
  have hi2 := inner_bcfSmulL2_eq_integral volume g' (v t) (v t)
  have hi3 := inner_bcfSmulL2_eq_integral volume (f t) v' (v t)
  have h1 : ∫ x : E3, (f t) x * ⟪(v t : E3 → E3) x, v' x⟫_ℝ ∂volume =
      ∫ x : E3, (f t) x * ⟪v' x, (v t : E3 → E3) x⟫_ℝ ∂volume :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [real_inner_comm])
  have h2 : ∫ x : E3, g' x * ⟪(v t : E3 → E3) x, (v t : E3 → E3) x⟫_ℝ ∂volume =
      ∫ x : E3, g' x * ‖(v t : E3 → E3) x‖ ^ 2 ∂volume :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [real_inner_self_eq_norm_sq])
  exact hin.congr_deriv (by linarith)

/-- Time continuity of `HyperbolicWave.kineticGradConeEnergy`. -/
theorem continuous_kineticGradConeEnergy {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (u : TauCeti.SpacetimeSobolev ⊤ s T) (x₀ : E3) (R₀ δ : ℝ) (hδ : 0 < δ) :
    Continuous (kineticGradConeEnergy hs u x₀ R₀ δ hδ) := by
  have hcut : Continuous (fun t ↦ movingConeCutoffBcf x₀ R₀ δ t hδ) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_movingConeCutoffBcf x₀ R₀ hδ t).continuousAt
  have hdt1 : Continuous (waveDt1Lp hs u) := by
    have hcomp : Continuous ((TauCeti.Wkp.valueL (s - 1)) ∘
        (u.slice 1 (Nat.le_of_succ_le hs))) :=
      (TauCeti.Wkp.valueL (s - 1)).continuous.comp (u.continuous_slice 1 (Nat.le_of_succ_le hs))
    refine hcomp.congr fun t ↦ ?_
    dsimp only [Function.comp_apply, waveDt1Lp]
    rw [TauCeti.Wkp.valueL_apply, TauCeti.SpacetimeSobolev.dt1_def]
  have hgrad : Continuous (waveGradLp hs u) := by
    have hcomp : Continuous ((TauCeti.W1p.gradientL.comp ((TauCeti.Wkp.firstOrderL 1).comp
        (TauCeti.Wkp.lowerOrderIterL 2 hs))) ∘ (u.slice 0 (Nat.zero_le s))) :=
      (TauCeti.W1p.gradientL.comp ((TauCeti.Wkp.firstOrderL 1).comp
        (TauCeti.Wkp.lowerOrderIterL 2 hs))).continuous.comp (u.continuous_slice 0 (Nat.zero_le s))
    refine hcomp.congr fun t ↦ ?_
    dsimp only [Function.comp_apply, ContinuousLinearMap.comp_apply, waveGradLp]
    rw [TauCeti.Wkp.lowerOrderIterL_apply, TauCeti.Wkp.firstOrderL_apply,
      TauCeti.W1p.gradientL_apply, TauCeti.SpacetimeSobolev.evalTime_def]
  have hc1 : Continuous (fun t ↦
      bcfSmulL2 (F := ℝ) volume (movingConeCutoffBcf x₀ R₀ δ t hδ) (waveDt1Lp hs u t)) :=
    ((bcfSmulL2 (F := ℝ) volume).continuous.comp hcut).clm_apply hdt1
  have hc2 : Continuous (fun t ↦
      bcfSmulL2 (F := E3) volume (movingConeCutoffBcf x₀ R₀ δ t hδ) (waveGradLp hs u t)) :=
    ((bcfSmulL2 (F := E3) volume).continuous.comp hcut).clm_apply hgrad
  have heq : kineticGradConeEnergy hs u x₀ R₀ δ hδ = fun t ↦ (1 / 2 : ℝ) *
      (⟪bcfSmulL2 volume (movingConeCutoffBcf x₀ R₀ δ t hδ) (waveDt1Lp hs u t),
          waveDt1Lp hs u t⟫_ℝ +
        ⟪bcfSmulL2 volume (movingConeCutoffBcf x₀ R₀ δ t hδ) (waveGradLp hs u t),
          waveGradLp hs u t⟫_ℝ) :=
    funext (kineticGradConeEnergy_eq_helpers hs u x₀ R₀ δ hδ)
  rw [heq]
  exact continuous_const.mul ((hc1.inner hdt1).add (hc2.inner hgrad))

/-- Time continuity of `HyperbolicWave.movingConeEnergy`. -/
theorem continuous_movingConeEnergy {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (u : TauCeti.SpacetimeSobolev ⊤ s T) (x₀ : E3) (R₀ δ : ℝ) (hδ : 0 < δ) :
    Continuous (movingConeEnergy hs u x₀ R₀ δ hδ) := by
  have hcut : Continuous (fun t ↦ movingConeCutoffBcf x₀ R₀ δ t hδ) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_movingConeCutoffBcf x₀ R₀ hδ t).continuousAt
  have hval : Continuous (waveValLp u) := by
    have hcomp : Continuous ((TauCeti.Wkp.valueL s) ∘ (u.slice 0 (Nat.zero_le s))) :=
      (TauCeti.Wkp.valueL s).continuous.comp (u.continuous_slice 0 (Nat.zero_le s))
    refine hcomp.congr fun t ↦ ?_
    dsimp only [Function.comp_apply, waveValLp]
    rw [TauCeti.Wkp.valueL_apply, TauCeti.SpacetimeSobolev.evalTime_def]
  have hc : Continuous (fun t ↦
      bcfSmulL2 (F := ℝ) volume (movingConeCutoffBcf x₀ R₀ δ t hδ) (waveValLp u t)) :=
    ((bcfSmulL2 (F := ℝ) volume).continuous.comp hcut).clm_apply hval
  have heq : movingConeEnergy hs u x₀ R₀ δ hδ = fun t ↦
      kineticGradConeEnergy hs u x₀ R₀ δ hδ t +
        (1 / 2 : ℝ) * ⟪bcfSmulL2 volume (movingConeCutoffBcf x₀ R₀ δ t hδ) (waveValLp u t),
          waveValLp u t⟫_ℝ :=
    funext (movingConeEnergy_eq_helpers hs u x₀ R₀ δ hδ)
  rw [heq]
  exact (continuous_kineticGradConeEnergy hs u x₀ R₀ δ hδ).add
    (continuous_const.mul (hc.inner hval))

/-- Nonnegativity of `HyperbolicWave.kineticGradConeEnergy`. -/
theorem kineticGradConeEnergy_nonneg {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (u : TauCeti.SpacetimeSobolev ⊤ s T) (x₀ : E3) (R₀ δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    0 ≤ kineticGradConeEnergy hs u x₀ R₀ δ hδ t := by
  rw [kineticGradConeEnergy_eq_helpers,
    inner_bcfSmulL2_eq_integral volume _ (waveDt1Lp hs u t) (waveDt1Lp hs u t),
    inner_bcfSmulL2_eq_integral volume _ (waveGradLp hs u t) (waveGradLp hs u t)]
  refine mul_nonneg (by positivity) (add_nonneg (integral_nonneg fun x ↦ ?_)
    (integral_nonneg fun x ↦ ?_))
  · rw [movingConeCutoffBcf_apply, real_inner_self_eq_norm_sq]
    exact mul_nonneg (movingConeCutoff_nonneg x₀ R₀ δ t x) (sq_nonneg _)
  · rw [movingConeCutoffBcf_apply, real_inner_self_eq_norm_sq]
    exact mul_nonneg (movingConeCutoff_nonneg x₀ R₀ δ t x) (sq_nonneg _)

/-- Nonnegativity of `HyperbolicWave.movingConeEnergy`. -/
theorem movingConeEnergy_nonneg {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (u : TauCeti.SpacetimeSobolev ⊤ s T) (x₀ : E3) (R₀ δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    0 ≤ movingConeEnergy hs u x₀ R₀ δ hδ t := by
  rw [movingConeEnergy_eq_helpers,
    inner_bcfSmulL2_eq_integral volume _ (waveValLp u t) (waveValLp u t)]
  refine add_nonneg (kineticGradConeEnergy_nonneg hs u x₀ R₀ δ hδ t)
    (mul_nonneg (by positivity) (integral_nonneg fun x ↦ ?_))
  rw [movingConeCutoffBcf_apply, real_inner_self_eq_norm_sq]
  exact mul_nonneg (movingConeCutoff_nonneg x₀ R₀ δ t x) (sq_nonneg _)

/-! ### 2. Moving-cone energy differential inequalities -/

private lemma integrable_gradient_inner_cutoff_mul {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (u : TauCeti.SpacetimeSobolev ⊤ s T) (g : E3 → ℝ) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (t : ℝ) :
    Integrable (fun x : E3 ↦ ⟪∇ g x, (waveGradLp hs u t : E3 → E3) x⟫_ℝ *
      (waveDt1Lp hs u t : E3 → ℝ) x) volume := by
  have hgradg_cont : Continuous (∇ g) :=
    (InnerProductSpace.toDual ℝ E3).symm.continuous.comp (hg.continuous_fderiv one_ne_zero)
  have hgradg_supp : HasCompactSupport (∇ g) := by
    refine HasCompactSupport.of_support_subset_isCompact hgc.isCompact fun x hx ↦ ?_
    by_contra hx0
    apply hx
    have hev : g =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx0
    have hfd0 : fderiv ℝ g x = 0 := by simp [hev.fderiv_eq]
    rw [gradient, hfd0, map_zero]
  let normBcf : E3 →ᵇ ℝ :=
    bcfOfHasCompactSupport (fun x ↦ ‖∇ g x‖) hgradg_cont.norm hgradg_supp.norm
  let gradNormLp : Lp ℝ 2 ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3)) :=
    (Lp.memLp (waveGradLp hs u t)).norm.toLp _
  have hi := integrable_bcf_mul_inner volume normBcf gradNormLp (waveDt1Lp hs u t)
  have hdom : Integrable (fun x : E3 ↦ ‖∇ g x‖ * ‖(waveGradLp hs u t : E3 → E3) x‖ *
      |(waveDt1Lp hs u t : E3 → ℝ) x|) volume := by
    refine hi.abs.congr ?_
    filter_upwards [ae_of_ae_top ((Lp.memLp (waveGradLp hs u t)).norm.coeFn_toLp)] with x hx
    rw [bcfOfHasCompactSupport_apply, hx, RCLike.inner_apply, conj_trivial, abs_mul, abs_mul,
      abs_of_nonneg (norm_nonneg (∇ g x)), abs_of_nonneg (norm_nonneg _),
      mul_comm |((waveDt1Lp hs u t : E3 → ℝ) x)|, ← mul_assoc]
  refine hdom.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
  · exact aestronglyMeasurable_of_top
      ((hgradg_cont.aestronglyMeasurable.inner (Lp.aestronglyMeasurable (waveGradLp hs u t))).mul
        (Lp.aestronglyMeasurable (waveDt1Lp hs u t)))
  · rw [Real.norm_eq_abs, abs_mul]
    calc |⟪∇ g x, (waveGradLp hs u t : E3 → E3) x⟫_ℝ| * |(waveDt1Lp hs u t : E3 → ℝ) x|
        ≤ (‖∇ g x‖ * ‖(waveGradLp hs u t : E3 → E3) x‖) * |(waveDt1Lp hs u t : E3 → ℝ) x| :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ = ‖∇ g x‖ * ‖(waveGradLp hs u t : E3 → E3) x‖ * |(waveDt1Lp hs u t : E3 → ℝ) x| := rfl

/-- Pointwise differential inequality for `kineticGradConeEnergy`: whenever `t ∈ [0, max 0 T]`
and `δ < R₀ - t`, the derivative of `kineticGradConeEnergy` within `[0, max 0 T]` is at most
`∫ χ(t, x) * □u(t, x) * ∂_t u(t, x) dx`. -/
theorem hasDerivWithinAt_kineticGradConeEnergy_le {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (u : TauCeti.SpacetimeSobolev ⊤ s T) (x₀ : E3) (R₀ δ : ℝ) (hδ : 0 < δ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (max 0 T)) (hcone : δ < R₀ - t) :
    ∃ d : ℝ, HasDerivWithinAt (kineticGradConeEnergy hs u x₀ R₀ δ hδ) d
        (Set.Icc 0 (max 0 T)) t ∧
      d ≤ ∫ x : E3, movingConeCutoff x₀ R₀ δ t x * (u.boxSlice hs t : E3 → ℝ) x *
        (TauCeti.Wkp.value (s - 1) (u.dt1 (Nat.le_of_succ_le hs) t) : E3 → ℝ) x ∂volume := by
  let χ := movingConeCutoffBcf x₀ R₀ δ t hδ
  let χ' := movingConeCutoffTimeDerivBcf x₀ R₀ δ t hδ
  have hχ_der : HasDerivWithinAt (fun τ ↦ movingConeCutoffBcf x₀ R₀ δ τ hδ) χ'
      (Set.Icc 0 (max 0 T)) t :=
    (hasDerivAt_movingConeCutoffBcf x₀ R₀ hδ t).hasDerivWithinAt
  have hd1 := hasDerivWithinAt_weightedInner_real hχ_der (hasDerivWithinAt_waveDt1Lp hs u ht)
  have hd2 := hasDerivWithinAt_weightedInner_E3 hχ_der (hasDerivWithinAt_waveGradLp hs u ht)
  have hd_sum := ((hd1.add hd2).const_mul (1 / 2 : ℝ)).congr
    (fun τ _ ↦ (kineticGradConeEnergy_eq_helpers hs u x₀ R₀ δ hδ τ).symm)
    (kineticGradConeEnergy_eq_helpers hs u x₀ R₀ δ hδ t).symm
  let d : ℝ := (1 / 2 : ℝ) *
    ((∫ x : E3, χ' x * ‖(waveDt1Lp hs u t : E3 → ℝ) x‖ ^ 2 ∂volume +
        2 * ∫ x : E3, χ x * ⟪(TauCeti.Wkp.value (s - 2) (u.dt2 hs t) : E3 → ℝ) x,
          (waveDt1Lp hs u t : E3 → ℝ) x⟫_ℝ ∂volume) +
      (∫ x : E3, χ' x * ‖(waveGradLp hs u t : E3 → E3) x‖ ^ 2 ∂volume +
        2 * ∫ x : E3, χ x *
          ⟪(TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 0
              (TauCeti.Wkp.lowerOrderIter (by omega : 1 ≤ s - 1)
                (u.dt1 (Nat.le_of_succ_le hs) t))) : E3 → E3) x,
            (waveGradLp hs u t : E3 → E3) x⟫_ℝ ∂volume))
  refine ⟨d, hd_sum, ?_⟩
  let u2 := TauCeti.Wkp.lowerOrderIter hs (u.evalTime t)
  let vt := TauCeti.Wkp.firstOrder 0
    (TauCeti.Wkp.lowerOrderIter (by omega : 1 ≤ s - 1) (u.dt1 (Nat.le_of_succ_le hs) t))
  have hvt_val : TauCeti.W1p.value vt = waveDt1Lp hs u t := by
    dsimp only [vt, waveDt1Lp]
    rw [TauCeti.Wkp.value_firstOrder, TauCeti.Wkp.value_lowerOrderIter]
  have hχ_cd : ContDiff ℝ 1 (movingConeCutoff x₀ R₀ δ t) :=
    contDiff_movingConeCutoff (n := 1) x₀ R₀ hδ hcone
  have hχ_supp : HasCompactSupport (movingConeCutoff x₀ R₀ δ t) :=
    hasCompactSupport_movingConeCutoff x₀ R₀ hδ t
  have hibp := integral_weakLaplacianL_mul_cutoff_eq (mu := volume) u2 vt hχ_cd hχ_supp
  have hgrad_ibp : ∫ x : E3, χ x * ⟪TauCeti.W1p.gradient vt x,
        (waveGradLp hs u t : E3 → E3) x⟫_ℝ ∂volume =
      -∫ x : E3, χ x * (u.spatialLaplacianSlice hs t : E3 → ℝ) x *
          (waveDt1Lp hs u t : E3 → ℝ) x ∂volume -
        ∫ x : E3, ⟪∇ (movingConeCutoff x₀ R₀ δ t) x,
          (waveGradLp hs u t : E3 → E3) x⟫_ℝ * (waveDt1Lp hs u t : E3 → ℝ) x ∂volume := by
    have hl : ∫ x : E3, χ x * ⟪TauCeti.W1p.gradient vt x,
          (waveGradLp hs u t : E3 → E3) x⟫_ℝ ∂volume =
        ∫ x : E3, movingConeCutoff x₀ R₀ δ t x *
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u2) x,
            TauCeti.W1p.gradient vt x⟫_ℝ ∂volume :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [χ]
        rw [movingConeCutoffBcf_apply, real_inner_comm]
        rfl)
    have hr1 : ∫ x : E3, movingConeCutoff x₀ R₀ δ t x *
          (TauCeti.Wkp.weakLaplacianL u2 : E3 → ℝ) x *
          (TauCeti.W1p.value vt : E3 → ℝ) x ∂volume =
        ∫ x : E3, χ x * (u.spatialLaplacianSlice hs t : E3 → ℝ) x *
          (waveDt1Lp hs u t : E3 → ℝ) x ∂volume :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [χ]
        rw [movingConeCutoffBcf_apply, hvt_val,
          ← TauCeti.SpacetimeSobolev.spatialLaplacianSlice_def])
    have hr2 : ∫ x : E3, ⟪∇ (movingConeCutoff x₀ R₀ δ t) x,
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u2) x⟫_ℝ *
          (TauCeti.W1p.value vt : E3 → ℝ) x ∂volume =
        ∫ x : E3, ⟪∇ (movingConeCutoff x₀ R₀ δ t) x, (waveGradLp hs u t : E3 → E3) x⟫_ℝ *
          (waveDt1Lp hs u t : E3 → ℝ) x ∂volume :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by rw [hvt_val]; rfl)
    rw [hl, ← hr1, ← hr2]
    linarith [hibp]
  have hint_t : Integrable (fun x : E3 ↦ χ' x * ‖(waveDt1Lp hs u t : E3 → ℝ) x‖ ^ 2) volume := by
    refine (integrable_bcf_mul_inner volume χ' (waveDt1Lp hs u t) (waveDt1Lp hs u t)).congr ?_
    exact Eventually.of_forall fun x ↦ by dsimp only; rw [real_inner_self_eq_norm_sq]
  have hint_g : Integrable (fun x : E3 ↦ χ' x * ‖(waveGradLp hs u t : E3 → E3) x‖ ^ 2) volume := by
    refine (integrable_bcf_mul_inner volume χ' (waveGradLp hs u t) (waveGradLp hs u t)).congr ?_
    exact Eventually.of_forall fun x ↦ by dsimp only; rw [real_inner_self_eq_norm_sq]
  have hint_flux : Integrable (fun x : E3 ↦
      ⟪∇ (movingConeCutoff x₀ R₀ δ t) x, (waveGradLp hs u t : E3 → E3) x⟫_ℝ *
        (waveDt1Lp hs u t : E3 → ℝ) x) volume :=
    integrable_gradient_inner_cutoff_mul hs u (movingConeCutoff x₀ R₀ δ t) hχ_cd hχ_supp t
  have hint_dt2 : Integrable (fun x : E3 ↦
      χ x * (TauCeti.Wkp.value (s - 2) (u.dt2 hs t) : E3 → ℝ) x *
        (waveDt1Lp hs u t : E3 → ℝ) x) volume := by
    refine (integrable_bcf_mul_inner volume χ (TauCeti.Wkp.value (s - 2) (u.dt2 hs t))
      (waveDt1Lp hs u t)).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial]
    ring
  have hint_lap : Integrable (fun x : E3 ↦
      χ x * (u.spatialLaplacianSlice hs t : E3 → ℝ) x *
        (waveDt1Lp hs u t : E3 → ℝ) x) volume := by
    refine (integrable_bcf_mul_inner volume χ (u.spatialLaplacianSlice hs t)
      (waveDt1Lp hs u t)).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial]
    ring
  have hdt2_inner : ∫ x : E3, χ x * ⟪(TauCeti.Wkp.value (s - 2) (u.dt2 hs t) : E3 → ℝ) x,
        (waveDt1Lp hs u t : E3 → ℝ) x⟫_ℝ ∂volume =
      ∫ x : E3, χ x * (TauCeti.Wkp.value (s - 2) (u.dt2 hs t) : E3 → ℝ) x *
        (waveDt1Lp hs u t : E3 → ℝ) x ∂volume :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial]; ring)
  have hbox_int : ∫ x : E3, χ x * (u.boxSlice hs t : E3 → ℝ) x *
        (waveDt1Lp hs u t : E3 → ℝ) x ∂volume =
      ∫ x : E3, χ x * (TauCeti.Wkp.value (s - 2) (u.dt2 hs t) : E3 → ℝ) x *
          (waveDt1Lp hs u t : E3 → ℝ) x ∂volume -
        ∫ x : E3, χ x * (u.spatialLaplacianSlice hs t : E3 → ℝ) x *
          (waveDt1Lp hs u t : E3 → ℝ) x ∂volume := by
    rw [← integral_sub hint_dt2 hint_lap]
    refine integral_congr_ae ?_
    filter_upwards [ae_of_ae_top (Lp.coeFn_sub
      (TauCeti.Wkp.value (s - 2) (u.dt2 hs t)) (u.spatialLaplacianSlice hs t))] with x hx
    rw [TauCeti.SpacetimeSobolev.boxSlice_def, hx, Pi.sub_apply]
    ring
  have hbox_int' : ∫ x : E3, movingConeCutoff x₀ R₀ δ t x * (u.boxSlice hs t : E3 → ℝ) x *
        (waveDt1Lp hs u t : E3 → ℝ) x ∂volume =
      ∫ x : E3, χ x * (u.boxSlice hs t : E3 → ℝ) x * (waveDt1Lp hs u t : E3 → ℝ) x ∂volume :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [χ]; rw [movingConeCutoffBcf_apply])
  have hflux_nonpos : (1 / 2 : ℝ) *
        (∫ x : E3, χ' x * ‖(waveDt1Lp hs u t : E3 → ℝ) x‖ ^ 2 ∂volume +
          ∫ x : E3, χ' x * ‖(waveGradLp hs u t : E3 → E3) x‖ ^ 2 ∂volume) -
        ∫ x : E3, ⟪∇ (movingConeCutoff x₀ R₀ δ t) x, (waveGradLp hs u t : E3 → E3) x⟫_ℝ *
          (waveDt1Lp hs u t : E3 → ℝ) x ∂volume ≤ 0 := by
    have hint_sum : Integrable (fun x : E3 ↦ (1 / 2 : ℝ) *
        (χ' x * ‖(waveDt1Lp hs u t : E3 → ℝ) x‖ ^ 2 +
          χ' x * ‖(waveGradLp hs u t : E3 → E3) x‖ ^ 2)) volume := by
      simpa only [Pi.add_apply] using (hint_t.add hint_g).const_mul (1 / 2 : ℝ)
    rw [← integral_add hint_t hint_g, ← integral_const_mul]
    change (∫ x : E3, (1 / 2 : ℝ) * (χ' x * ‖(waveDt1Lp hs u t : E3 → ℝ) x‖ ^ 2 +
        χ' x * ‖(waveGradLp hs u t : E3 → E3) x‖ ^ 2) ∂volume) -
      ∫ x : E3, ⟪∇ (movingConeCutoff x₀ R₀ δ t) x, (waveGradLp hs u t : E3 → E3) x⟫_ℝ *
        (waveDt1Lp hs u t : E3 → ℝ) x ∂volume ≤ 0
    rw [← integral_sub hint_sum hint_flux]
    refine integral_nonpos fun x ↦ ?_
    let a := (waveDt1Lp hs u t : E3 → ℝ) x
    let b := (waveGradLp hs u t : E3 → E3) x
    have hgrad_norm := norm_gradient_movingConeCutoff_eq x₀ R₀ hδ hcone x
    have hχ'x : χ' x = movingConeCutoffTimeDeriv x₀ R₀ δ t x := by
      dsimp only [χ']; rw [movingConeCutoffTimeDerivBcf_apply]
    have hcs : -⟪∇ (movingConeCutoff x₀ R₀ δ t) x, b⟫_ℝ * a ≤
        ‖∇ (movingConeCutoff x₀ R₀ δ t) x‖ * ‖b‖ * |a| := by
      have h1 := neg_le_abs (⟪∇ (movingConeCutoff x₀ R₀ δ t) x, b⟫_ℝ * a)
      rw [abs_mul] at h1
      calc -⟪∇ (movingConeCutoff x₀ R₀ δ t) x, b⟫_ℝ * a
          = -(⟪∇ (movingConeCutoff x₀ R₀ δ t) x, b⟫_ℝ * a) := by ring
        _ ≤ |⟪∇ (movingConeCutoff x₀ R₀ δ t) x, b⟫_ℝ| * |a| := h1
        _ ≤ (‖∇ (movingConeCutoff x₀ R₀ δ t) x‖ * ‖b‖) * |a| :=
            mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (abs_nonneg a)
        _ = ‖∇ (movingConeCutoff x₀ R₀ δ t) x‖ * ‖b‖ * |a| := rfl
    have ham : ‖∇ (movingConeCutoff x₀ R₀ δ t) x‖ * ‖b‖ * |a| ≤
        -(1 / 2 : ℝ) * (χ' x * ‖a‖ ^ 2 + χ' x * ‖b‖ ^ 2) := by
      have hneg : χ' x = -‖∇ (movingConeCutoff x₀ R₀ δ t) x‖ := by linarith
      rw [hneg]
      have hsq : |a| * ‖b‖ ≤ (1 / 2 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
        rw [Real.norm_eq_abs a]
        nlinarith [sq_nonneg (|a| - ‖b‖)]
      calc ‖∇ (movingConeCutoff x₀ R₀ δ t) x‖ * ‖b‖ * |a|
          = ‖∇ (movingConeCutoff x₀ R₀ δ t) x‖ * (|a| * ‖b‖) := by ring
        _ ≤ ‖∇ (movingConeCutoff x₀ R₀ δ t) x‖ * ((1 / 2 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
        _ = -(1 / 2 : ℝ) * ((-‖∇ (movingConeCutoff x₀ R₀ δ t) x‖) * ‖a‖ ^ 2 +
              (-‖∇ (movingConeCutoff x₀ R₀ δ t) x‖) * ‖b‖ ^ 2) := by ring
    change (1 / 2 : ℝ) * (χ' x * ‖a‖ ^ 2 + χ' x * ‖b‖ ^ 2) -
        ⟪∇ (movingConeCutoff x₀ R₀ δ t) x, b⟫_ℝ * a ≤ 0
    linarith
  have hd_eq : d = ((1 / 2 : ℝ) *
      (∫ x : E3, χ' x * ‖(waveDt1Lp hs u t : E3 → ℝ) x‖ ^ 2 ∂volume +
        ∫ x : E3, χ' x * ‖(waveGradLp hs u t : E3 → E3) x‖ ^ 2 ∂volume) -
      ∫ x : E3, ⟪∇ (movingConeCutoff x₀ R₀ δ t) x, (waveGradLp hs u t : E3 → E3) x⟫_ℝ *
        (waveDt1Lp hs u t : E3 → ℝ) x ∂volume) +
      ∫ x : E3, movingConeCutoff x₀ R₀ δ t x * (u.boxSlice hs t : E3 → ℝ) x *
        (waveDt1Lp hs u t : E3 → ℝ) x ∂volume := by
    dsimp only [d]
    rw [hdt2_inner, hgrad_ibp, hbox_int', hbox_int]
    ring
  change d ≤ ∫ x : E3, movingConeCutoff x₀ R₀ δ t x * (u.boxSlice hs t : E3 → ℝ) x *
    (waveDt1Lp hs u t : E3 → ℝ) x ∂volume
  rw [hd_eq]
  linarith

/-- Pointwise differential inequality for the `L²` part `movingConeEnergy - kineticGradConeEnergy`:
at every `t ∈ [0, max 0 T]`, its derivative within `[0, max 0 T]` is at most
`∫ χ(t, x) * ∂_t u(t, x) * u(t, x) dx`. -/
theorem hasDerivWithinAt_movingConeL2_le {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    (u : TauCeti.SpacetimeSobolev ⊤ s T) (x₀ : E3) (R₀ δ : ℝ) (hδ : 0 < δ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (max 0 T)) :
    ∃ d : ℝ, HasDerivWithinAt
        (fun τ ↦ movingConeEnergy hs u x₀ R₀ δ hδ τ -
          kineticGradConeEnergy hs u x₀ R₀ δ hδ τ)
        d (Set.Icc 0 (max 0 T)) t ∧
      d ≤ ∫ x : E3, movingConeCutoff x₀ R₀ δ t x *
        (TauCeti.Wkp.value (s - 1) (u.dt1 (Nat.le_of_succ_le hs) t) : E3 → ℝ) x *
        (TauCeti.Wkp.value s (u.evalTime t) : E3 → ℝ) x ∂volume := by
  let χ := movingConeCutoffBcf x₀ R₀ δ t hδ
  let χ' := movingConeCutoffTimeDerivBcf x₀ R₀ δ t hδ
  have hχ_der : HasDerivWithinAt (fun τ ↦ movingConeCutoffBcf x₀ R₀ δ τ hδ) χ'
      (Set.Icc 0 (max 0 T)) t := (hasDerivAt_movingConeCutoffBcf x₀ R₀ hδ t).hasDerivWithinAt
  have hd_v := (hasDerivWithinAt_weightedInner_real hχ_der
    (hasDerivWithinAt_waveValLp hs u ht)).const_mul (1 / 2 : ℝ)
  have heq : ∀ τ : ℝ, (1 / 2 : ℝ) * ⟪bcfSmulL2 volume (movingConeCutoffBcf x₀ R₀ δ τ hδ)
      (waveValLp u τ), waveValLp u τ⟫_ℝ =
      movingConeEnergy hs u x₀ R₀ δ hδ τ - kineticGradConeEnergy hs u x₀ R₀ δ hδ τ := fun τ ↦ by
    rw [movingConeEnergy_eq_helpers]; ring
  refine ⟨_, hd_v.congr (fun τ _ ↦ (heq τ).symm) (heq t).symm, ?_⟩
  have hχ'_nonpos : ∫ x : E3, χ' x * ‖(waveValLp u t : E3 → ℝ) x‖ ^ 2 ∂volume ≤ 0 := by
    refine integral_nonpos fun x ↦ ?_
    have hle : χ' x ≤ 0 := by
      dsimp only [χ']; rw [movingConeCutoffTimeDerivBcf_apply]
      exact movingConeCutoffTimeDeriv_nonpos x₀ R₀ hδ t x
    exact mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _)
  have hint_eq : ∫ x : E3, χ x * ⟪(waveDt1Lp hs u t : E3 → ℝ) x,
        (waveValLp u t : E3 → ℝ) x⟫_ℝ ∂volume =
      ∫ x : E3, movingConeCutoff x₀ R₀ δ t x *
        (TauCeti.Wkp.value (s - 1) (u.dt1 (Nat.le_of_succ_le hs) t) : E3 → ℝ) x *
        (TauCeti.Wkp.value s (u.evalTime t) : E3 → ℝ) x ∂volume :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [χ, waveDt1Lp, waveValLp]
      rw [movingConeCutoffBcf_apply, RCLike.inner_apply, conj_trivial]
      ring)
  rw [hint_eq]
  linarith

end MovingConeEnergy

end HyperbolicWave

end
