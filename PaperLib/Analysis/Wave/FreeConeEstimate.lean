/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.CausalEnergy
public import PaperLib.Analysis.Wave.LinearForwardMap

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Free-Wave `L²` Backward Causal-Cone Energy Estimate

This module establishes the quantitative `L²` causal-cone energy inequality for solutions of the
whole-space free wave equation `□w = G` (`V = 0`, `w(0) = ∂_t w(0) = 0`) on an interior
observation cylinder `innerObsCylinder T t₁ ρ₁`:

$$\int_{\mho_i(T, t_1, \rho_1)} w(t, x)^2\,dx\,dt
  \le T^4 \int_{\{(t, x) : t \in [0, T - t_1],\; \|x\| \le \rho_1 + (T - t_1) - t\}}
      G(t, x)^2\,dx\,dt.$$

The proof routes cleanly through the smooth moving backward-cone kinetic-plus-gradient energy
functional `HyperbolicWave.kineticGradConeEnergy` from `PaperLib.Analysis.Wave.CausalEnergy`
with `R₀ = ρ₁ + (T - t₁) + δ`, avoids any Grönwall exponential constant by pairing
`d/dt √(K_δ + ε²)` with weighted Cauchy–Schwarz, recovers the spatial `L²(B(0, ρ₁))` norm via
Bochner–Sobolev integration in time on `spatialBallOpens ρ₁`, decomposes spacetime integrals via
`WithLp.volume_preserving_symm_measurableEquiv_toLp_prod` and Fubini, and passes to the sharp-cone
limit `δₙ = ρ₁ / (n + 1) → 0⁺` by dominated convergence.

## Main declarations

* `HyperbolicWave.freeWave_l2_cone_energy_le`

## Source correspondence

* L. C. Evans, *Partial Differential Equations*, 2nd ed. (AMS, 2010), §2.4.3.
* J. Rauch, *Hyperbolic Partial Differential Equations and Geometric Optics* (AMS, 2012), Ch. 4.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology WithLp
open scoped ContDiff InnerProductSpace RealInnerProductSpace

namespace HyperbolicWave

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private lemma ae_of_ae_top'' {P : E3 → Prop}
    (h : ∀ᵐ x ∂(volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3), P x) :
    ∀ᵐ x ∂(volume : Measure E3), P x := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using h

private lemma integral_sq_le_of_nonneg_quadratic {A B C : ℝ} (hA : 0 ≤ A)
    (hquad : ∀ r : ℝ, 0 ≤ A * r ^ 2 + 2 * B * r + C) : B ^ 2 ≤ A * C := by
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · have hB0 : B = 0 := by
      by_contra hB
      have h0 := hquad (-(C + 1) / (2 * B))
      have heq : 0 * (-(C + 1) / (2 * B)) ^ 2 + 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by
        field_simp [hB]; ring
      linarith
    rw [hB0]; simp
  · have hmin := hquad (-B / A)
    have hcalc : A * (A * (-B / A) ^ 2 + 2 * B * (-B / A) + C) = A * C - B ^ 2 := by
      field_simp [hA_pos.ne']; ring
    have hpos_mul : 0 ≤ A * (A * (-B / A) ^ 2 + 2 * B * (-B / A) + C) :=
      mul_nonneg hA_pos.le hmin
    linarith

private lemma weighted_integral_cauchy_schwarz {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {χ g f : α → ℝ} (hχ : ∀ x, 0 ≤ χ x)
    (hgg : Integrable (fun x ↦ χ x * g x ^ 2) μ)
    (hff : Integrable (fun x ↦ χ x * f x ^ 2) μ)
    (hgf : Integrable (fun x ↦ χ x * g x * f x) μ) :
    (∫ x, χ x * g x * f x ∂μ) ^ 2 ≤ (∫ x, χ x * g x ^ 2 ∂μ) * (∫ x, χ x * f x ^ 2 ∂μ) := by
  refine integral_sq_le_of_nonneg_quadratic
    (integral_nonneg fun x ↦ mul_nonneg (hχ x) (sq_nonneg (g x))) fun r ↦ ?_
  have hnonneg : 0 ≤ ∫ x, (r ^ 2 * (χ x * g x ^ 2) + 2 * r * (χ x * g x * f x) +
      χ x * f x ^ 2) ∂μ := integral_nonneg fun x ↦ by
    have hsq : r ^ 2 * (χ x * g x ^ 2) + 2 * r * (χ x * g x * f x) + χ x * f x ^ 2 =
        χ x * (r * g x + f x) ^ 2 := by ring
    rw [hsq]
    exact mul_nonneg (hχ x) (sq_nonneg _)
  have ha1 := integral_add (hgg.const_mul (r ^ 2)) (hgf.const_mul (2 * r))
  have ha2 := integral_add ((hgg.const_mul (r ^ 2)).add (hgf.const_mul (2 * r))) hff
  simp only [Pi.add_apply, integral_const_mul] at ha1 ha2
  linarith

private lemma intervalIntegral_sq_le {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hf : Continuous f) :
    (∫ σ in (0 : ℝ)..t, f σ) ^ 2 ≤ t * ∫ σ in (0 : ℝ)..t, (f σ) ^ 2 := by
  have hf1 : IntervalIntegrable f volume 0 t := hf.intervalIntegrable 0 t
  have hf2 : IntervalIntegrable (fun σ ↦ (f σ) ^ 2) volume 0 t := (hf.pow 2).intervalIntegrable 0 t
  refine integral_sq_le_of_nonneg_quadratic ht fun r ↦ ?_
  have hexp : (fun σ : ℝ ↦ (r + f σ) ^ 2) =
      fun σ ↦ (r ^ 2 : ℝ) + (2 * r) * f σ + (f σ) ^ 2 := funext fun σ ↦ by ring
  have hnonneg : 0 ≤ ∫ σ in (0 : ℝ)..t, (r + f σ) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun σ _ ↦ sq_nonneg _
  have hdec : ∫ σ in (0 : ℝ)..t, (r + f σ) ^ 2 =
      t * r ^ 2 + 2 * (∫ σ in (0 : ℝ)..t, f σ) * r + ∫ σ in (0 : ℝ)..t, (f σ) ^ 2 := by
    have ha1 := intervalIntegral.integral_add (μ := volume)
      (intervalIntegrable_const (c := r ^ 2)) (hf1.const_mul (2 * r))
    have ha2 := intervalIntegral.integral_add (μ := volume)
      ((intervalIntegrable_const (c := r ^ 2)).add (hf1.const_mul (2 * r))) hf2
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul] at ha1 ha2
    have heq : ∫ σ in (0 : ℝ)..t, (r + f σ) ^ 2 =
        ∫ σ in (0 : ℝ)..t, ((r ^ 2 + (2 * r) * f σ) + (f σ) ^ 2) :=
      intervalIntegral.integral_congr fun σ _ ↦ by ring
    rw [heq, ha2, ha1]
    ring
  linarith

private def coneSourcePairing {s : ℕ} {T : ℝ} (G : TauCeti.SpacetimeSobolev ⊤ s T)
    (R₀ δ : ℝ) (hδ : 0 < δ) (τ : ℝ) : ℝ :=
  ⟪bcfSmulL2 volume (movingConeCutoffBcf (0 : E3) R₀ δ τ hδ)
      (TauCeti.Wkp.value s (G.evalTime τ)),
    TauCeti.Wkp.value s (G.evalTime τ)⟫_ℝ

private lemma coneSourcePairing_eq_integral {s : ℕ} {T : ℝ} (G : TauCeti.SpacetimeSobolev ⊤ s T)
    (R₀ δ : ℝ) (hδ : 0 < δ) (τ : ℝ) :
    coneSourcePairing G R₀ δ hδ τ = ∫ x : E3, movingConeCutoff (0 : E3) R₀ δ τ x *
      (TauCeti.Wkp.value s (G.evalTime τ) : E3 → ℝ) x ^ 2 ∂volume := by
  rw [coneSourcePairing, inner_bcfSmulL2_eq_integral volume _ _ _]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [movingConeCutoffBcf_apply, RCLike.inner_apply, conj_trivial]
  ring

private lemma coneSourcePairing_nonneg {s : ℕ} {T : ℝ} (G : TauCeti.SpacetimeSobolev ⊤ s T)
    (R₀ δ : ℝ) (hδ : 0 < δ) (τ : ℝ) : 0 ≤ coneSourcePairing G R₀ δ hδ τ := by
  rw [coneSourcePairing_eq_integral]
  exact integral_nonneg fun x ↦ mul_nonneg (movingConeCutoff_nonneg (0 : E3) R₀ δ τ x) (sq_nonneg _)

private lemma continuous_coneSourcePairing {s : ℕ} {T : ℝ} (G : TauCeti.SpacetimeSobolev ⊤ s T)
    (R₀ δ : ℝ) (hδ : 0 < δ) : Continuous (coneSourcePairing G R₀ δ hδ) := by
  have hcut : Continuous (fun τ ↦ movingConeCutoffBcf (0 : E3) R₀ δ τ hδ) :=
    continuous_iff_continuousAt.mpr fun τ ↦
      (hasDerivAt_movingConeCutoffBcf (0 : E3) R₀ hδ τ).continuousAt
  have hG : Continuous (fun τ ↦ TauCeti.Wkp.value s (G.evalTime τ)) := by
    have hcomp : Continuous ((TauCeti.Wkp.valueL s) ∘ (G.slice 0 (Nat.zero_le s))) :=
      (TauCeti.Wkp.valueL s).continuous.comp (G.continuous_slice 0 (Nat.zero_le s))
    exact hcomp.congr fun τ ↦ by
      dsimp only [Function.comp_apply]
      rw [TauCeti.Wkp.valueL_apply, TauCeti.SpacetimeSobolev.evalTime_def]
  have hsmul : Continuous (fun τ ↦
      bcfSmulL2 (F := ℝ) volume (movingConeCutoffBcf (0 : E3) R₀ δ τ hδ)
        (TauCeti.Wkp.value s (G.evalTime τ))) :=
    ((bcfSmulL2 (F := ℝ) volume).continuous.comp hcut).clm_apply hG
  exact hsmul.inner hG

private lemma freeWave_kineticGradConeEnergy_at_zero {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    {G w : TauCeti.SpacetimeSobolev ⊤ s T} (hw : TauCeti.IsLinearWaveSolution 0 hs G w)
    (R₀ δ : ℝ) (hδ : 0 < δ) :
    kineticGradConeEnergy hs w (0 : E3) R₀ δ hδ 0 = 0 := by
  obtain ⟨hw0, hw_dt0, _⟩ := (TauCeti.isLinearWaveSolution_iff 0 hs G w).mp hw
  have hdt0 : TauCeti.Wkp.value (s - 1) (w.dt1 (Nat.le_of_succ_le hs) 0) = 0 := by
    rw [hw_dt0, ← TauCeti.Wkp.valueL_apply, map_zero]
  have hgrad0 : TauCeti.W1p.gradient
      (TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.lowerOrderIter hs (w.evalTime 0))) = 0 := by
    have hlow : TauCeti.Wkp.lowerOrderIter hs (w.evalTime 0) = 0 := by
      rw [hw0, TauCeti.Wkp.lowerOrderIter_zero]
    rw [hlow, ← TauCeti.Wkp.firstOrderL_apply, map_zero, ← TauCeti.W1p.gradientL_apply, map_zero]
  have hi1 : ⟪bcfSmulL2 volume (movingConeCutoffBcf (0 : E3) R₀ δ 0 hδ)
      (TauCeti.Wkp.value (s - 1) (w.dt1 (Nat.le_of_succ_le hs) 0)),
      TauCeti.Wkp.value (s - 1) (w.dt1 (Nat.le_of_succ_le hs) 0)⟫_ℝ = 0 := by
    rw [hdt0]
    exact inner_zero_right _
  have hi2 : ⟪bcfSmulL2 volume (movingConeCutoffBcf (0 : E3) R₀ δ 0 hδ)
      (TauCeti.W1p.gradient
        (TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.lowerOrderIter hs (w.evalTime 0)))),
      TauCeti.W1p.gradient
        (TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.lowerOrderIter hs (w.evalTime 0)))⟫_ℝ = 0 := by
    rw [hgrad0]
    exact inner_zero_right _
  have hdef := kineticGradConeEnergy_def hs w (0 : E3) R₀ δ hδ 0
  linarith [hdef, hi1, hi2]

private lemma freeWave_kineticGradConeEnergy_deriv_cs {s : ℕ} (hs : 2 ≤ s) {T : ℝ}
    {G w : TauCeti.SpacetimeSobolev ⊤ s T} (hw : TauCeti.IsLinearWaveSolution 0 hs G w)
    {R₀ δ τ dK : ℝ} (hδ : 0 < δ) (hτ_ioo : τ ∈ Set.Ioo (0 : ℝ) T) (hdK_pos : 0 < dK)
    (hdK_le : dK ≤ ∫ x : E3, movingConeCutoff (0 : E3) R₀ δ τ x *
      (w.boxSlice hs τ : E3 → ℝ) x *
      (TauCeti.Wkp.value (s - 1) (w.dt1 (Nat.le_of_succ_le hs) τ) : E3 → ℝ) x ∂volume) :
    dK ^ 2 ≤ coneSourcePairing G R₀ δ hδ τ *
      (2 * kineticGradConeEnergy hs w (0 : E3) R₀ δ hδ τ) := by
  let χB := movingConeCutoffBcf (0 : E3) R₀ δ τ hδ
  let gLp := TauCeti.Wkp.value s (G.evalTime τ)
  let fLp := TauCeti.Wkp.value (s - 1) (w.dt1 (Nat.le_of_succ_le hs) τ)
  let gradLp := TauCeti.W1p.gradient
    (TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.lowerOrderIter hs (w.evalTime τ)))
  have hw_pde : ∀ᵐ x : E3 ∂volume, (w.boxSlice hs τ : E3 → ℝ) x = (gLp : E3 → ℝ) x := by
    filter_upwards [((TauCeti.isLinearWaveSolution_iff 0 hs G w).mp hw).2.2 τ hτ_ioo]
      with x hx
    simpa only [Pi.zero_apply, zero_mul, add_zero] using hx
  have hdK_le' : dK ≤ ∫ x : E3, movingConeCutoff (0 : E3) R₀ δ τ x *
      (gLp : E3 → ℝ) x * (fLp : E3 → ℝ) x ∂volume := by
    have hint_eq : ∫ x : E3, movingConeCutoff (0 : E3) R₀ δ τ x *
          (w.boxSlice hs τ : E3 → ℝ) x * (fLp : E3 → ℝ) x ∂volume =
        ∫ x : E3, movingConeCutoff (0 : E3) R₀ δ τ x *
          (gLp : E3 → ℝ) x * (fLp : E3 → ℝ) x ∂volume := by
      refine integral_congr_ae (hw_pde.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx]
    exact hint_eq ▸ hdK_le
  have hgg : Integrable (fun x : E3 ↦
      movingConeCutoff (0 : E3) R₀ δ τ x * (gLp : E3 → ℝ) x ^ 2) volume := by
    refine (integrable_bcf_mul_inner volume χB gLp gLp).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [χB]
    rw [movingConeCutoffBcf_apply, RCLike.inner_apply, conj_trivial, sq]
  have hff : Integrable (fun x : E3 ↦
      movingConeCutoff (0 : E3) R₀ δ τ x * (fLp : E3 → ℝ) x ^ 2) volume := by
    refine (integrable_bcf_mul_inner volume χB fLp fLp).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [χB]
    rw [movingConeCutoffBcf_apply, RCLike.inner_apply, conj_trivial, sq]
  have hgf : Integrable (fun x : E3 ↦
      movingConeCutoff (0 : E3) R₀ δ τ x * (gLp : E3 → ℝ) x * (fLp : E3 → ℝ) x) volume := by
    refine (integrable_bcf_mul_inner volume χB gLp fLp).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [χB]
    rw [movingConeCutoffBcf_apply, RCLike.inner_apply, conj_trivial]
    ring
  have hcs := weighted_integral_cauchy_schwarz
    (movingConeCutoff_nonneg (0 : E3) R₀ δ τ) hgg hff hgf
  have hA_eq : ∫ x : E3, movingConeCutoff (0 : E3) R₀ δ τ x * (gLp : E3 → ℝ) x ^ 2 ∂volume =
      coneSourcePairing G R₀ δ hδ τ := (coneSourcePairing_eq_integral G R₀ δ hδ τ).symm
  have hf_eq : ∫ x : E3, movingConeCutoff (0 : E3) R₀ δ τ x * (fLp : E3 → ℝ) x ^ 2 ∂volume =
      ⟪bcfSmulL2 volume χB fLp, fLp⟫_ℝ := by
    rw [inner_bcfSmulL2_eq_integral volume χB fLp fLp]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [χB]
    rw [movingConeCutoffBcf_apply, RCLike.inner_apply, conj_trivial, sq]
  have hgrad_nn : 0 ≤ ⟪bcfSmulL2 volume χB gradLp, gradLp⟫_ℝ := by
    rw [inner_bcfSmulL2_eq_integral volume χB gradLp gradLp]
    refine integral_nonneg fun x ↦ mul_nonneg ?_ ?_
    · dsimp only [χB]; rw [movingConeCutoffBcf_apply]; exact movingConeCutoff_nonneg _ _ _ _ _
    · rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _
  have hK_def := kineticGradConeEnergy_def hs w (0 : E3) R₀ δ hδ τ
  have hf_le : ∫ x : E3, movingConeCutoff (0 : E3) R₀ δ τ x * (fLp : E3 → ℝ) x ^ 2 ∂volume ≤
      2 * kineticGradConeEnergy hs w (0 : E3) R₀ δ hδ τ := by
    dsimp only [χB, fLp, gradLp] at hf_eq hgrad_nn
    linarith [hK_def, hf_eq, hgrad_nn]
  have hpow : dK ^ 2 ≤ (∫ x : E3, movingConeCutoff (0 : E3) R₀ δ τ x *
      (gLp : E3 → ℝ) x * (fLp : E3 → ℝ) x ∂volume) ^ 2 :=
    pow_le_pow_left₀ hdK_pos.le hdK_le' 2
  rw [hA_eq] at hcs
  exact (hpow.trans hcs).trans
    (mul_le_mul_of_nonneg_left hf_le (coneSourcePairing_nonneg G R₀ δ hδ τ))

private lemma freeWave_kineticGradConeEnergy_bound {s : ℕ} (hs : 2 ≤ s) {T T₁ ρ₁ δ : ℝ}
    (hT : 0 < T) (hT₁ : T₁ ≤ T) (hρ : 0 < ρ₁) (hδ : 0 < δ) {G w : TauCeti.SpacetimeSobolev ⊤ s T}
    (hw : TauCeti.IsLinearWaveSolution 0 hs G w) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T₁) :
    2 * kineticGradConeEnergy hs w 0 (ρ₁ + T₁ + δ) δ hδ t ≤
      t * ∫ σ in (0 : ℝ)..T₁,
        ⟪bcfSmulL2 volume (movingConeCutoffBcf 0 (ρ₁ + T₁ + δ) δ σ hδ)
          (TauCeti.Wkp.value s (G.evalTime σ)),
          TauCeti.Wkp.value s (G.evalTime σ)⟫_ℝ := by
  let R₀ : ℝ := ρ₁ + T₁ + δ
  let K : ℝ → ℝ := kineticGradConeEnergy hs w (0 : E3) R₀ δ hδ
  let A : ℝ → ℝ := coneSourcePairing G R₀ δ hδ
  have hA_nonneg : ∀ τ : ℝ, 0 ≤ A τ := coneSourcePairing_nonneg G R₀ δ hδ
  have hA_cont : Continuous A := continuous_coneSourcePairing G R₀ δ hδ
  have hK_cont : Continuous K := continuous_kineticGradConeEnergy hs w (0 : E3) R₀ δ hδ
  have hK_nonneg : ∀ τ : ℝ, 0 ≤ K τ := kineticGradConeEnergy_nonneg hs w (0 : E3) R₀ δ hδ
  have hK0 : K 0 = 0 := freeWave_kineticGradConeEnergy_at_zero hs hw R₀ δ hδ
  have hsqrtK_le : √(K t) ≤ (1 / √2) * ∫ σ in (0 : ℝ)..t, √(A σ) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let Φ : ℝ → ℝ := fun τ ↦ √(K τ + ε ^ 2) - (1 / √2) * ∫ σ in (0 : ℝ)..τ, √(A σ)
    have hΦ_cont : ContinuousOn Φ (Set.Icc 0 t) :=
      (((hK_cont.add continuous_const).sqrt).sub
        (continuous_const.mul (intervalIntegral.continuous_primitive
          (fun a b ↦ (hA_cont.sqrt).intervalIntegrable a b) 0))).continuousOn
    have hΦ_deriv : ∀ τ ∈ interior (Set.Icc (0 : ℝ) t),
        ∃ dΦ : ℝ, HasDerivWithinAt Φ dΦ (interior (Set.Icc 0 t)) τ ∧ dΦ ≤ 0 := fun τ hτ ↦ by
      rw [interior_Icc] at hτ
      have hτ_icc : τ ∈ Set.Icc (0 : ℝ) (max 0 T) := by
        rw [max_eq_right hT.le]
        exact ⟨hτ.1.le, hτ.2.le.trans (ht.2.trans hT₁)⟩
      have hτ_ioo : τ ∈ Set.Ioo (0 : ℝ) T := ⟨hτ.1, lt_of_lt_of_le hτ.2 (ht.2.trans hT₁)⟩
      have hcone : δ < R₀ - τ := by
        dsimp only [R₀]
        linarith [hτ.2, ht.2]
      obtain ⟨dK, hdK, hdK_le⟩ :=
        hasDerivWithinAt_kineticGradConeEnergy_le hs w 0 R₀ δ hδ hτ_icc hcone
      have hdK_ioo : HasDerivWithinAt K dK (Set.Ioo 0 t) τ :=
        hdK.mono (fun _ hx ↦ by
          rw [max_eq_right hT.le]; exact ⟨hx.1.le, hx.2.le.trans (ht.2.trans hT₁)⟩)
      have hpos_Ke : K τ + ε ^ 2 ≠ 0 :=
        ne_of_gt (add_pos_of_nonneg_of_pos (hK_nonneg τ) (sq_pos_of_pos hε))
      have hsqrt_d : HasDerivWithinAt (fun s_ ↦ √(K s_ + ε ^ 2))
          (1 / (2 * √(K τ + ε ^ 2)) * dK) (Set.Ioo 0 t) τ :=
        (Real.hasDerivAt_sqrt hpos_Ke).comp_hasDerivWithinAt τ (hdK_ioo.add_const (ε ^ 2))
      have hint_d : HasDerivWithinAt (fun s_ ↦ (1 / √2) * ∫ σ in (0 : ℝ)..s_, √(A σ))
          ((1 / √2) * √(A τ)) (Set.Ioo 0 t) τ :=
        (((hA_cont.sqrt).integral_hasStrictDerivAt 0 τ).hasDerivAt.hasDerivWithinAt).const_mul _
      refine ⟨1 / (2 * √(K τ + ε ^ 2)) * dK - (1 / √2) * √(A τ), ?_, ?_⟩
      · rw [interior_Icc]
        exact (hsqrt_d.sub hint_d).congr (fun _ _ ↦ rfl) rfl
      · rcases le_or_gt dK 0 with hdK_le0 | hdK_pos
        · have h1 : 1 / (2 * √(K τ + ε ^ 2)) * dK ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) hdK_le0
          have h2 : 0 ≤ (1 / √2) * √(A τ) := by positivity
          linarith
        · have hdK_cs : dK ^ 2 ≤ A τ * (2 * K τ) :=
            freeWave_kineticGradConeEnergy_deriv_cs hs hw hδ hτ_ioo hdK_pos hdK_le
          have hdK_sq_e : dK ^ 2 ≤ (√2 * √(A τ) * √(K τ + ε ^ 2)) ^ 2 := by
            have h2sq : (√2) ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
            have hAsq : (√(A τ)) ^ 2 = A τ := Real.sq_sqrt (hA_nonneg τ)
            have hKsq : (√(K τ + ε ^ 2)) ^ 2 = K τ + ε ^ 2 :=
              Real.sq_sqrt (add_nonneg (hK_nonneg τ) (sq_nonneg ε))
            have hprod_sq : (√2 * √(A τ) * √(K τ + ε ^ 2)) ^ 2 =
                2 * A τ * (K τ + ε ^ 2) := by
              calc (√2 * √(A τ) * √(K τ + ε ^ 2)) ^ 2
                  = (√2) ^ 2 * (√(A τ)) ^ 2 * (√(K τ + ε ^ 2)) ^ 2 := by ring
                _ = 2 * A τ * (K τ + ε ^ 2) := by rw [h2sq, hAsq, hKsq]
            rw [hprod_sq]
            have hle : A τ * (2 * K τ) ≤ 2 * A τ * (K τ + ε ^ 2) := by
              nlinarith [hA_nonneg τ, sq_nonneg ε]
            exact hdK_cs.trans hle
          have hdK_le_rhs : dK ≤ √2 * √(A τ) * √(K τ + ε ^ 2) := by
            have hsq := Real.sqrt_le_sqrt hdK_sq_e
            rwa [Real.sqrt_sq hdK_pos.le, Real.sqrt_sq (by positivity)] at hsq
          have hpos_denom : 0 < √(K τ + ε ^ 2) :=
            Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (hK_nonneg τ) (sq_pos_of_pos hε))
          have hdiv : 1 / (2 * √(K τ + ε ^ 2)) * dK ≤ (1 / √2) * √(A τ) := by
            calc 1 / (2 * √(K τ + ε ^ 2)) * dK
                ≤ 1 / (2 * √(K τ + ε ^ 2)) * (√2 * √(A τ) * √(K τ + ε ^ 2)) :=
                  mul_le_mul_of_nonneg_left hdK_le_rhs (by positivity)
              _ = (1 / √2) * √(A τ) := by
                  have hsqrt2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
                  field_simp [hpos_denom.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
                  rw [hsqrt2]
          linarith
    have hanti : AntitoneOn Φ (Set.Icc 0 t) := by
      classical
      let Φ' : ℝ → ℝ := fun τ ↦
        if hτ : τ ∈ interior (Set.Icc (0 : ℝ) t) then (hΦ_deriv τ hτ).choose else 0
      exact antitoneOn_of_hasDerivWithinAt_nonpos (f' := Φ') (convex_Icc 0 t) hΦ_cont
        (fun τ hτ ↦ by
          dsimp only [Φ']
          split_ifs with h_
          · exact (hΦ_deriv τ h_).choose_spec.1
          · exact False.elim (h_ hτ))
        (fun τ hτ ↦ by
          dsimp only [Φ']
          split_ifs with h_
          · exact (hΦ_deriv τ h_).choose_spec.2
          · exact False.elim (h_ hτ))
    have hΦ_le := hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    have hΦ0 : Φ 0 = ε := by
      dsimp only [Φ]
      rw [hK0, zero_add, intervalIntegral.integral_same, mul_zero, sub_zero, Real.sqrt_sq hε.le]
    have hsqrt_mono : √(K t) ≤ √(K t + ε ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    have hstep : √(K t + ε ^ 2) ≤ (1 / √2) * (∫ σ in (0 : ℝ)..t, √(A σ)) + ε := by
      dsimp only [Φ] at hΦ_le
      linarith
    exact hsqrt_mono.trans hstep
  have hK_sq : K t ≤ (1 / 2 : ℝ) * (∫ σ in (0 : ℝ)..t, √(A σ)) ^ 2 := by
    have h2sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hnonneg_r : 0 ≤ (1 / √2) * ∫ σ in (0 : ℝ)..t, √(A σ) :=
      mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg ht.1 fun σ _ ↦ Real.sqrt_nonneg _)
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg (K t)) hsqrtK_le 2
    rw [Real.sq_sqrt (hK_nonneg t), mul_pow, div_pow, one_pow, h2sq] at hpow
    exact hpow
  have hcs_t : (∫ σ in (0 : ℝ)..t, √(A σ)) ^ 2 ≤ t * ∫ σ in (0 : ℝ)..t, A σ := by
    have h := intervalIntegral_sq_le ht.1 hA_cont.sqrt
    have hsq_eq : (fun σ ↦ (√(A σ)) ^ 2) = A := funext fun σ ↦ Real.sq_sqrt (hA_nonneg σ)
    rwa [hsq_eq] at h
  have hint_mono : ∫ σ in (0 : ℝ)..t, A σ ≤ ∫ σ in (0 : ℝ)..T₁, A σ := by
    have h1 : IntervalIntegrable A volume 0 t := hA_cont.intervalIntegrable 0 t
    have h2 : IntervalIntegrable A volume t T₁ := hA_cont.intervalIntegrable t T₁
    have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have htail : 0 ≤ ∫ σ in t..T₁, A σ :=
      intervalIntegral.integral_nonneg ht.2 fun σ _ ↦ hA_nonneg σ
    linarith
  have hmul : K t ≤ (1 / 2 : ℝ) * (t * ∫ σ in (0 : ℝ)..T₁, A σ) := by
    have ht_mono : t * ∫ σ in (0 : ℝ)..t, A σ ≤ t * ∫ σ in (0 : ℝ)..T₁, A σ :=
      mul_le_mul_of_nonneg_left hint_mono ht.1
    linarith [hK_sq, hcs_t, ht_mono]
  change 2 * K t ≤ t * ∫ σ in (0 : ℝ)..T₁, A σ
  linarith [hmul]

private lemma freeWave_ball_sq_le {s : ℕ} (hs : 2 ≤ s) {T T₁ ρ₁ δ : ℝ}
    (hT : 0 < T) (hT₁ : T₁ ≤ T) (hρ : 0 < ρ₁) (hδ : 0 < δ) {G w : TauCeti.SpacetimeSobolev ⊤ s T}
    (hw : TauCeti.IsLinearWaveSolution 0 hs G w) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T₁) :
    ∫ x in Metric.ball (0 : E3) ρ₁, (w.continuousRep hs (TauCeti.mkSpacetime t x)) ^ 2 ∂volume ≤
      T ^ 3 * ∫ σ in (0 : ℝ)..T₁,
        ⟪bcfSmulL2 volume (movingConeCutoffBcf 0 (ρ₁ + T₁ + δ) δ σ hδ)
          (TauCeti.Wkp.value s (G.evalTime σ)),
          TauCeti.Wkp.value s (G.evalTime σ)⟫_ℝ := by
  let B : Opens E3 := TauCeti.spatialBallOpens ρ₁
  let μB : Measure E3 := (volume : Measure E3).restrict (B : Set E3)
  let I_δ : ℝ := ∫ σ in (0 : ℝ)..T₁,
    ⟪bcfSmulL2 volume (movingConeCutoffBcf 0 (ρ₁ + T₁ + δ) δ σ hδ)
      (TauCeti.Wkp.value s (G.evalTime σ)),
      TauCeti.Wkp.value s (G.evalTime σ)⟫_ℝ
  have hI_nonneg : 0 ≤ I_δ := by
    refine intervalIntegral.integral_nonneg (ht.1.trans ht.2) fun σ _ ↦ ?_
    rw [inner_bcfSmulL2_eq_integral volume _ _ _]
    exact integral_nonneg fun x ↦ by
      rw [movingConeCutoffBcf_apply, real_inner_self_eq_norm_sq]
      exact mul_nonneg (movingConeCutoff_nonneg 0 (ρ₁ + T₁ + δ) δ σ x) (sq_nonneg _)
  let L_B : TauCeti.Wkp (volume : Measure E3) ⊤ 2 (s - 1) →L[ℝ] Lp ℝ 2 μB :=
    (TauCeti.Wkp.valueL 0).comp
      ((TauCeti.Wkp.restrictL (le_top : B ≤ ⊤) 0).comp
        (TauCeti.Wkp.lowerOrderIterL 0 (Nat.zero_le (s - 1))))
  let u_B : ℝ → Lp ℝ 2 μB := fun τ ↦
    TauCeti.Wkp.value 0 (TauCeti.Wkp.restrictL (le_top : B ≤ ⊤) 0
      (TauCeti.Wkp.lowerOrderIter (Nat.zero_le s) (w.evalTime τ)))
  let du_B : ℝ → Lp ℝ 2 μB := fun τ ↦
    L_B (w.dt1 (by omega : 1 ≤ s) τ)
  have hu_B_eq : ∀ τ : ℝ, u_B τ =
      L_B (TauCeti.Wkp.lowerOrderIter (Nat.sub_le s 1) (w.evalTime τ)) := fun τ ↦ by
    dsimp only [u_B, L_B, ContinuousLinearMap.comp_apply]
    rw [TauCeti.Wkp.lowerOrderIterL_apply, TauCeti.Wkp.valueL_apply,
      TauCeti.Wkp.lowerOrderIter_lowerOrderIter]
  have hu_B_cont : Continuous u_B := by
    have hcomp : Continuous (L_B ∘ (TauCeti.Wkp.lowerOrderIterL (s - 1) (Nat.sub_le s 1)) ∘
        (w.slice 0 (Nat.zero_le s))) :=
      L_B.continuous.comp ((TauCeti.Wkp.lowerOrderIterL (s - 1) (Nat.sub_le s 1)).continuous.comp
        (w.continuous_slice 0 (Nat.zero_le s)))
    exact hcomp.congr fun τ ↦ by
      dsimp only [Function.comp_apply]
      rw [TauCeti.Wkp.lowerOrderIterL_apply, ← TauCeti.SpacetimeSobolev.evalTime_def, hu_B_eq τ]
  have hdu_B_cont : Continuous du_B := by
    have hcomp : Continuous (L_B ∘ (w.slice 1 (by omega : 1 ≤ s))) :=
      L_B.continuous.comp (w.continuous_slice 1 (by omega : 1 ≤ s))
    exact hcomp.congr fun τ ↦ by
      dsimp only [Function.comp_apply, du_B]
      rw [← TauCeti.SpacetimeSobolev.dt1_def]
  have hw0 : w.evalTime 0 = 0 := ((TauCeti.isLinearWaveSolution_iff 0 hs G w).mp hw).1
  have hu_B0 : u_B 0 = 0 := by
    rw [hu_B_eq 0, hw0, TauCeti.Wkp.lowerOrderIter_zero, map_zero]
  have hu_B_int : u_B t = ∫ τ in (0 : ℝ)..t, du_B τ := by
    have hd_all : ∀ τ ∈ Set.Ioo (0 : ℝ) t, HasDerivAt u_B (du_B τ) τ := fun τ hτ ↦ by
      have hτ_icc : τ ∈ Set.Icc (0 : ℝ) (max 0 T) := by
        rw [max_eq_right hT.le]; exact ⟨hτ.1.le, hτ.2.le.trans (ht.2.trans hT₁)⟩
      have hnhds : Set.Icc (0 : ℝ) (max 0 T) ∈ 𝓝 τ := by
        rw [max_eq_right hT.le]
        exact Icc_mem_nhds hτ.1 (lt_of_lt_of_le hτ.2 (ht.2.trans hT₁))
      have hd_w := (w.hasDerivWithinAt_slice 0 (by omega : 1 ≤ s) τ hτ_icc).hasDerivAt hnhds
      have hd_L := L_B.hasFDerivAt.comp_hasDerivAt τ hd_w
      have hev : (⇑L_B ∘ fun τ ↦ TauCeti.Wkp.lowerOrderIter (Nat.sub_le_sub_left (Nat.le_succ 0) s)
          (w.slice 0 (Nat.zero_le s) τ)) = u_B := funext fun σ ↦ by
        dsimp only [Function.comp_apply]
        rw [← TauCeti.SpacetimeSobolev.evalTime_def]
        exact (hu_B_eq σ).symm
      have hder_eq : L_B (w.slice (0 + 1) (by omega : 1 ≤ s) τ) = du_B τ := by
        dsimp only [du_B]
        rw [TauCeti.SpacetimeSobolev.dt1_def]
      exact (hd_L.congr_of_eventuallyEq
        (Eventually.of_forall fun σ ↦ (congrFun hev σ).symm)).congr_deriv hder_eq
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      hu_B_cont.continuousOn hd_all (hdu_B_cont.intervalIntegrable 0 t)
    rw [hu_B0, sub_zero] at hftc
    exact hftc.symm
  have hnorm_uB : ‖u_B t‖ ^ 2 ≤ t * ∫ τ in (0 : ℝ)..t, ‖du_B τ‖ ^ 2 := by
    have h1 : ‖u_B t‖ ≤ ∫ τ in (0 : ℝ)..t, ‖du_B τ‖ := by
      rw [hu_B_int]
      exact intervalIntegral.norm_integral_le_integral_norm ht.1
    have h2 : ‖u_B t‖ ^ 2 ≤ (∫ τ in (0 : ℝ)..t, ‖du_B τ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact h2.trans (intervalIntegral_sq_le ht.1 hdu_B_cont.norm)
  have hdu_B_bd : ∀ τ ∈ Set.Icc (0 : ℝ) t, ‖du_B τ‖ ^ 2 ≤ T * I_δ := fun τ hτ ↦ by
    let g := TauCeti.Wkp.value (s - 1) (w.dt1 (Nat.le_of_succ_le hs) τ)
    have hdu_ae : (du_B τ : E3 → ℝ) =ᵐ[μB] (g : E3 → ℝ) := by
      dsimp only [du_B, L_B, ContinuousLinearMap.comp_apply]
      rw [TauCeti.Wkp.valueL_apply, TauCeti.Wkp.lowerOrderIterL_apply]
      have hae1 := TauCeti.Wkp.value_restrictL_ae (mu := volume) (p := 2) (le_top : B ≤ ⊤) 0
        (TauCeti.Wkp.lowerOrderIter (Nat.zero_le (s - 1)) (w.dt1 (by omega : 1 ≤ s) τ))
      have hval_low : TauCeti.Wkp.value 0
          (TauCeti.Wkp.lowerOrderIter (Nat.zero_le (s - 1)) (w.dt1 (by omega : 1 ≤ s) τ)) = g := by
        rw [TauCeti.Wkp.value_lowerOrderIter]
      rwa [hval_low] at hae1
    have hnorm_eq : ‖du_B τ‖ ^ 2 = ∫ x in (B : Set E3), (g : E3 → ℝ) x ^ 2 ∂volume := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (hdu_ae.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, RCLike.inner_apply, conj_trivial, sq]
    have hsub_le : ∫ x in (B : Set E3), (g : E3 → ℝ) x ^ 2 ∂volume ≤
        ∫ x : E3, movingConeCutoff 0 (ρ₁ + T₁ + δ) δ τ x * (g : E3 → ℝ) x ^ 2 ∂volume := by
      have hg2_top : Integrable (fun x : E3 ↦ (g : E3 → ℝ) x ^ 2) volume := by
        have hi := integrable_of_integrable_restrict_top_aux <|
          (L2.integrable_inner (𝕜 := ℝ) g g)
        refine hi.congr (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      rw [← integral_indicator B.isOpen.measurableSet]
      refine integral_mono (hg2_top.indicator B.isOpen.measurableSet) ?_ fun x ↦ ?_
      · refine (integrable_bcf_mul_inner volume
          (movingConeCutoffBcf (0 : E3) (ρ₁ + T₁ + δ) δ τ hδ) g g).congr
          (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [movingConeCutoffBcf_apply, RCLike.inner_apply, conj_trivial, sq]
      · by_cases hxB : x ∈ (B : Set E3)
        · rw [Set.indicator_of_mem hxB]
          have hx_lt : ‖x‖ < ρ₁ := by
            rw [TauCeti.coe_spatialBallOpens, Metric.mem_ball, dist_zero_right] at hxB
            exact hxB
          have hcut1 : movingConeCutoff (0 : E3) (ρ₁ + T₁ + δ) δ τ x = 1 :=
            movingConeCutoff_eq_one_of_le (0 : E3) (ρ₁ + T₁ + δ) hδ
              (by simp only [sub_zero]; linarith [hτ.2, ht.2])
          rw [hcut1, one_mul]
        · rw [Set.indicator_of_notMem hxB]
          exact mul_nonneg (movingConeCutoff_nonneg 0 (ρ₁ + T₁ + δ) δ τ x) (sq_nonneg _)
    have hK_le : ∫ x : E3, movingConeCutoff 0 (ρ₁ + T₁ + δ) δ τ x * (g : E3 → ℝ) x ^ 2 ∂volume ≤
        2 * kineticGradConeEnergy hs w 0 (ρ₁ + T₁ + δ) δ hδ τ := by
      have heq_in : ∫ x : E3, movingConeCutoff 0 (ρ₁ + T₁ + δ) δ τ x * (g : E3 → ℝ) x ^ 2 ∂volume =
          ⟪bcfSmulL2 volume (movingConeCutoffBcf (0 : E3) (ρ₁ + T₁ + δ) δ τ hδ) g, g⟫_ℝ := by
        rw [inner_bcfSmulL2_eq_integral volume _ g g]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [movingConeCutoffBcf_apply, RCLike.inner_apply, conj_trivial, sq]
      have hgrad_nn : 0 ≤ ⟪bcfSmulL2 volume (movingConeCutoffBcf (0 : E3) (ρ₁ + T₁ + δ) δ τ hδ)
          (TauCeti.W1p.gradient
            (TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.lowerOrderIter hs (w.evalTime τ)))),
          TauCeti.W1p.gradient
            (TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.lowerOrderIter hs (w.evalTime τ)))⟫_ℝ := by
        rw [inner_bcfSmulL2_eq_integral volume _ _ _]
        exact integral_nonneg fun x ↦ mul_nonneg
          (by rw [movingConeCutoffBcf_apply]; exact movingConeCutoff_nonneg 0 (ρ₁ + T₁ + δ) δ τ x)
          (by rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _)
      have hKdef := kineticGradConeEnergy_def hs w 0 (ρ₁ + T₁ + δ) δ hδ τ
      dsimp only [g] at heq_in
      linarith [hKdef, heq_in, hgrad_nn]
    have hE_τ := freeWave_kineticGradConeEnergy_bound hs hT hT₁ hρ hδ hw ⟨hτ.1, hτ.2.trans ht.2⟩
    have hτT : τ * I_δ ≤ T * I_δ :=
      mul_le_mul_of_nonneg_right (hτ.2.trans (ht.2.trans hT₁)) hI_nonneg
    linarith [hnorm_eq, hsub_le, hK_le, hE_τ, hτT]
  have hint_du : ∫ τ in (0 : ℝ)..t, ‖du_B τ‖ ^ 2 ≤ t * (T * I_δ) := by
    have hmono : ∫ τ in (0 : ℝ)..t, ‖du_B τ‖ ^ 2 ≤ ∫ _ in (0 : ℝ)..t, T * I_δ :=
      intervalIntegral.integral_mono_on ht.1 ((hdu_B_cont.norm.pow 2).intervalIntegrable 0 t)
        intervalIntegrable_const hdu_B_bd
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    exact hmono
  have hnorm_sq_bd : ‖u_B t‖ ^ 2 ≤ T ^ 3 * I_δ := by
    have h1 : t * ∫ τ in (0 : ℝ)..t, ‖du_B τ‖ ^ 2 ≤ t * (t * (T * I_δ)) :=
      mul_le_mul_of_nonneg_left hint_du ht.1
    have htT : t ≤ T := ht.2.trans hT₁
    have h2 : t * (t * (T * I_δ)) ≤ T * (T * (T * I_δ)) :=
      mul_le_mul htT (mul_le_mul_of_nonneg_right htT (mul_nonneg hT.le hI_nonneg))
        (mul_nonneg ht.1 (mul_nonneg hT.le hI_nonneg)) hT.le
    exact (hnorm_uB.trans h1).trans (h2.trans_eq (by ring))
  have hu_ae : (u_B t : E3 → ℝ) =ᵐ[μB]
      fun x ↦ w.continuousRep hs (TauCeti.mkSpacetime t x) := by
    dsimp only [u_B]
    have h1 := TauCeti.Wkp.value_restrictL_ae (mu := volume) (p := 2) (le_top : B ≤ ⊤) 0
      (TauCeti.Wkp.lowerOrderIter (Nat.zero_le s) (w.evalTime t))
    have h2 : (TauCeti.Wkp.value s (w.evalTime t) : E3 → ℝ) =ᵐ[μB]
        fun x ↦ w.continuousRep hs (TauCeti.mkSpacetime t x) :=
      ae_restrict_of_ae (w.evalTime_ae_eq_continuousRep hs t)
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, TauCeti.Wkp.value_lowerOrderIter]
    exact hx2
  have hball_eq : ∫ x in Metric.ball (0 : E3) ρ₁,
        (w.continuousRep hs (TauCeti.mkSpacetime t x)) ^ 2 ∂volume =
      ‖u_B t‖ ^ 2 := by
    rw [← TauCeti.coe_spatialBallOpens ρ₁, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (hu_ae.symm.mono fun x hx ↦ ?_)
    dsimp only
    rw [← hx, RCLike.inner_apply, conj_trivial, sq]
  rwa [hball_eq]
where
  integrable_of_integrable_restrict_top_aux {f : E3 → ℝ}
      (hf : Integrable f ((volume : Measure E3).restrict ((⊤ : Opens E3) : Set E3))) :
      Integrable f volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hf

/-- **Quantitative free-wave `L²` backward causal-cone energy estimate**: for `0 ≤ t₁`,
`2 * t₁ < T`, `0 < ρ₁`, `2 ≤ s`, and any whole-space free wave `IsLinearWaveSolution 0 hs G w`
(`□w = G`), `(w.continuousRep hs)^2` is integrable on `innerObsCylinder T t₁ ρ₁` and bounded in `L¹`
by `T ^ 4` times the integral of `(G.continuousRep hs)^2` over the truncated backward causal cone
`{q : Spacetime3 | q.snd ∈ Set.Icc 0 (T - t₁) ∧ ‖q.fst‖ ≤ ρ₁ + T - t₁ - q.snd}`. -/
theorem freeWave_l2_cone_energy_le {T t₁ ρ₁ : ℝ} (ht0 : 0 ≤ t₁) (ht : 2 * t₁ < T) (hρ : 0 < ρ₁)
    {s : ℕ} (hs : 2 ≤ s) (G w : TauCeti.SpacetimeSobolev ⊤ s T)
    (hw : TauCeti.IsLinearWaveSolution 0 hs G w) :
    IntegrableOn (fun p ↦ (w.continuousRep hs p) ^ 2) (TauCeti.innerObsCylinder T t₁ ρ₁) volume ∧
      ∫ p in TauCeti.innerObsCylinder T t₁ ρ₁, (w.continuousRep hs p) ^ 2 ∂volume ≤
        T ^ 4 * ∫ p in {q : TauCeti.Spacetime3 |
            q.snd ∈ Set.Icc 0 (T - t₁) ∧ ‖q.fst‖ ≤ ρ₁ + T - t₁ - q.snd},
          (G.continuousRep hs p) ^ 2 ∂volume := by
  let T₁ : ℝ := T - t₁
  have hT : 0 < T := by linarith
  have hT₁_le : T₁ ≤ T := by dsimp only [T₁]; linarith
  have hT₁_pos : 0 < T₁ := by dsimp only [T₁]; linarith
  let S_lhs : Set TauCeti.Spacetime3 := TauCeti.innerObsCylinder T t₁ ρ₁
  have hcf : Continuous (fun z : TauCeti.Spacetime3 ↦ z.fst) := (WithLp.fstL 2 ℝ E3 ℝ).continuous
  have hcs : Continuous (fun z : TauCeti.Spacetime3 ↦ z.snd) := (WithLp.sndL 2 ℝ E3 ℝ).continuous
  have hS_lhs_open : IsOpen S_lhs := by
    have heq : S_lhs = {z : TauCeti.Spacetime3 | t₁ < z.snd} ∩
        ({z : TauCeti.Spacetime3 | z.snd < T - t₁} ∩ {z : TauCeti.Spacetime3 | ‖z.fst‖ < ρ₁}) := by
      ext z; simp [S_lhs, TauCeti.mem_innerObsCylinder_iff]
    rw [heq]
    exact (isOpen_lt continuous_const hcs).inter
      ((isOpen_lt hcs continuous_const).inter (isOpen_lt hcf.norm continuous_const))
  have hS_lhs_meas : MeasurableSet S_lhs := hS_lhs_open.measurableSet
  have hInt_lhs : IntegrableOn (fun p ↦ (w.continuousRep hs p) ^ 2) S_lhs volume := by
    have hcomp : IntegrableOn (fun p ↦ (w.continuousRep hs p) ^ 2)
        (closure (TauCeti.innerCausalDiamond T t₁ ρ₁)) volume :=
      ((w.continuous_continuousRep hs).pow 2).continuousOn.integrableOn_compact
        (TauCeti.isCompact_closure_innerCausalDiamond T t₁ ρ₁)
    exact hcomp.mono_set ((TauCeti.innerObsCylinder_subset_innerCausalDiamond T t₁ ρ₁).trans
      subset_closure)
  refine ⟨hInt_lhs, ?_⟩
  let e : E3 × ℝ ≃ᵐ TauCeti.Spacetime3 := MeasurableEquiv.toLp 2 (E3 × ℝ)
  have he_mp : MeasurePreserving e
      (volume : Measure (E3 × ℝ)) (volume : Measure TauCeti.Spacetime3) :=
    (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E3 ℝ).symm
  have he_apply : ∀ (x : E3) (t : ℝ), e (x, t) = TauCeti.mkSpacetime t x := fun x t ↦
    (TauCeti.mkSpacetime_def t x).symm
  let lhsVal : ℝ := ∫ p in S_lhs, (w.continuousRep hs p) ^ 2 ∂volume
  have hlhs_fubini : lhsVal =
      ∫ t in Set.Ioo t₁ T₁,
        ∫ x in Metric.ball (0 : E3) ρ₁, (w.continuousRep hs (TauCeti.mkSpacetime t x)) ^ 2
          ∂volume ∂volume := by
    have hint_ind : Integrable (S_lhs.indicator fun p ↦ (w.continuousRep hs p) ^ 2) volume :=
      (integrable_indicator_iff hS_lhs_meas).mpr hInt_lhs
    have hint_prod : Integrable (fun z : E3 × ℝ ↦
        S_lhs.indicator (fun p ↦ (w.continuousRep hs p) ^ 2) (e z)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hint_ind
    calc lhsVal
        = ∫ p : TauCeti.Spacetime3,
            S_lhs.indicator (fun q ↦ (w.continuousRep hs q) ^ 2) p ∂volume :=
          (integral_indicator hS_lhs_meas).symm
      _ = ∫ z : E3 × ℝ,
            S_lhs.indicator (fun q ↦ (w.continuousRep hs q) ^ 2) (e z) ∂volume :=
          (he_mp.integral_comp' _).symm
      _ = ∫ t : ℝ, ∫ x : E3,
            S_lhs.indicator (fun q ↦ (w.continuousRep hs q) ^ 2) (TauCeti.mkSpacetime t x)
              ∂volume ∂volume := by
          rw [Measure.volume_eq_prod]
          simpa only [he_apply] using integral_prod_symm _ hint_prod
      _ = ∫ t : ℝ, (Set.Ioo t₁ T₁).indicator
            (fun τ ↦ ∫ x in Metric.ball (0 : E3) ρ₁,
              (w.continuousRep hs (TauCeti.mkSpacetime τ x)) ^ 2 ∂volume) t ∂volume := by
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          by_cases ht_mem : t ∈ Set.Ioo t₁ T₁
          · rw [Set.indicator_of_mem ht_mem, ← integral_indicator measurableSet_ball]
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            dsimp only
            by_cases hx : x ∈ Metric.ball (0 : E3) ρ₁
            · have hmem : TauCeti.mkSpacetime t x ∈ S_lhs := by
                rw [TauCeti.mem_innerObsCylinder_iff, TauCeti.mkSpacetime_snd,
                  TauCeti.mkSpacetime_fst]
                rw [Metric.mem_ball, dist_zero_right] at hx
                exact ⟨ht_mem.1, ht_mem.2, hx⟩
              rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hx]
            · have hnot : TauCeti.mkSpacetime t x ∉ S_lhs := by
                rw [TauCeti.mem_innerObsCylinder_iff, TauCeti.mkSpacetime_snd,
                  TauCeti.mkSpacetime_fst]
                rw [Metric.mem_ball, dist_zero_right] at hx
                exact fun hmem ↦ hx hmem.2.2
              rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hx]
          · rw [Set.indicator_of_notMem ht_mem]
            have heq0 : (fun x : E3 ↦ S_lhs.indicator (fun q ↦ (w.continuousRep hs q) ^ 2)
                (TauCeti.mkSpacetime t x)) = fun _ ↦ (0 : ℝ) := funext fun x ↦ by
              have hnot : TauCeti.mkSpacetime t x ∉ S_lhs := by
                rw [TauCeti.mem_innerObsCylinder_iff, TauCeti.mkSpacetime_snd]
                exact fun hmem ↦ ht_mem ⟨hmem.1, hmem.2.1⟩
              exact Set.indicator_of_notMem hnot _
            dsimp only
            rw [heq0, integral_zero]
      _ = ∫ t in Set.Ioo t₁ T₁,
            ∫ x in Metric.ball (0 : E3) ρ₁,
              (w.continuousRep hs (TauCeti.mkSpacetime t x)) ^ 2 ∂volume ∂volume :=
          integral_indicator measurableSet_Ioo
  have hstep_delta : ∀ (δ : ℝ) (hδ : 0 < δ),
      lhsVal ≤ T ^ 4 * ∫ σ in (0 : ℝ)..T₁,
        ⟪bcfSmulL2 volume (movingConeCutoffBcf 0 (ρ₁ + T₁ + δ) δ σ hδ)
          (TauCeti.Wkp.value s (G.evalTime σ)),
          TauCeti.Wkp.value s (G.evalTime σ)⟫_ℝ := fun δ hδ ↦ by
    let I_δ : ℝ := ∫ σ in (0 : ℝ)..T₁,
      ⟪bcfSmulL2 volume (movingConeCutoffBcf 0 (ρ₁ + T₁ + δ) δ σ hδ)
        (TauCeti.Wkp.value s (G.evalTime σ)),
        TauCeti.Wkp.value s (G.evalTime σ)⟫_ℝ
    have hint_lhs_t : IntegrableOn (fun t : ℝ ↦
        ∫ x in Metric.ball (0 : E3) ρ₁, (w.continuousRep hs (TauCeti.mkSpacetime t x)) ^ 2
          ∂volume) (Set.Ioo t₁ T₁) volume := by
      have hint_ind : Integrable (S_lhs.indicator fun p ↦ (w.continuousRep hs p) ^ 2) volume :=
        (integrable_indicator_iff hS_lhs_meas).mpr hInt_lhs
      have hint_prod : Integrable (fun z : E3 × ℝ ↦
          S_lhs.indicator (fun p ↦ (w.continuousRep hs p) ^ 2) (e z)) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hint_ind
      have hint_outer := hint_prod.integral_prod_right
      refine (integrable_indicator_iff measurableSet_Ioo).mp ?_
      refine hint_outer.congr (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      by_cases ht_mem : t ∈ Set.Ioo t₁ T₁
      · rw [Set.indicator_of_mem ht_mem, ← integral_indicator measurableSet_ball]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        by_cases hx : x ∈ Metric.ball (0 : E3) ρ₁
        · have hmem : TauCeti.mkSpacetime t x ∈ S_lhs := by
            rw [TauCeti.mem_innerObsCylinder_iff, TauCeti.mkSpacetime_snd,
              TauCeti.mkSpacetime_fst]
            rw [Metric.mem_ball, dist_zero_right] at hx
            exact ⟨ht_mem.1, ht_mem.2, hx⟩
          rw [he_apply x t, Set.indicator_of_mem hmem, Set.indicator_of_mem hx]
        · have hnot : TauCeti.mkSpacetime t x ∉ S_lhs := by
            rw [TauCeti.mem_innerObsCylinder_iff, TauCeti.mkSpacetime_snd,
              TauCeti.mkSpacetime_fst]
            rw [Metric.mem_ball, dist_zero_right] at hx
            exact fun hmem ↦ hx hmem.2.2
          rw [he_apply x t, Set.indicator_of_notMem hnot, Set.indicator_of_notMem hx]
      · rw [Set.indicator_of_notMem ht_mem]
        have heq0 : (fun x : E3 ↦ S_lhs.indicator (fun q ↦ (w.continuousRep hs q) ^ 2)
            (e (x, t))) = fun _ ↦ (0 : ℝ) := funext fun x ↦ by
          have hnot : TauCeti.mkSpacetime t x ∉ S_lhs := by
            rw [TauCeti.mem_innerObsCylinder_iff, TauCeti.mkSpacetime_snd]
            exact fun hmem ↦ ht_mem ⟨hmem.1, hmem.2.1⟩
          rw [he_apply x t, Set.indicator_of_notMem hnot]
        rw [heq0, integral_zero]
    have hvol_lt : volume (Set.Ioo t₁ T₁) < ⊤ := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ T ^ 3 * I_δ) (Set.Ioo t₁ T₁) volume :=
      integrableOn_const hvol_lt.ne
    have hpt : ∀ t ∈ Set.Ioo t₁ T₁,
        ∫ x in Metric.ball (0 : E3) ρ₁, (w.continuousRep hs (TauCeti.mkSpacetime t x)) ^ 2 ∂volume ≤
          T ^ 3 * I_δ := fun t ht_mem ↦
      freeWave_ball_sq_le hs hT hT₁_le hρ hδ hw
        ⟨ht0.trans ht_mem.1.le, ht_mem.2.le⟩
    have hmono := setIntegral_mono_on hint_lhs_t hconst_int measurableSet_Ioo hpt
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by dsimp only [T₁]; linarith)] at hmono
    have hI_nn : 0 ≤ I_δ := by
      refine intervalIntegral.integral_nonneg hT₁_pos.le fun σ _ ↦ ?_
      rw [inner_bcfSmulL2_eq_integral volume _ _ _]
      exact integral_nonneg fun x ↦ by
        rw [movingConeCutoffBcf_apply, real_inner_self_eq_norm_sq]
        exact mul_nonneg (movingConeCutoff_nonneg 0 (ρ₁ + T₁ + δ) δ σ x) (sq_nonneg _)
    have hlen : T₁ - t₁ ≤ T := by dsimp only [T₁]; linarith
    have hfin : (T₁ - t₁) * (T ^ 3 * I_δ) ≤ T * (T ^ 3 * I_δ) :=
      mul_le_mul_of_nonneg_right hlen (by positivity)
    rw [hlhs_fubini]
    exact (hmono.trans hfin).trans_eq (by ring)
  let S₀ : Set TauCeti.Spacetime3 :=
    {q : TauCeti.Spacetime3 | q.snd ∈ Set.Icc 0 T₁ ∧ ‖q.fst‖ ≤ ρ₁ + T₁ - q.snd}
  let K_dom : Set TauCeti.Spacetime3 := TauCeti.spacetimeCylinderCompact T₁ (ρ₁ + T₁ + ρ₁)
  let δn : ℕ → ℝ := fun n ↦ ρ₁ / ((n : ℝ) + 1)
  have hδn_pos : ∀ n : ℕ, 0 < δn n := fun n ↦ by dsimp only [δn]; positivity
  have hδn_le : ∀ n : ℕ, δn n ≤ ρ₁ := fun n ↦
    div_le_self hρ.le (by exact_mod_cast Nat.succ_pos n)
  let Fn : ℕ → TauCeti.Spacetime3 → ℝ := fun n q ↦
    (Set.Icc (0 : ℝ) T₁).indicator
      (fun τ ↦ movingConeCutoff (0 : E3) (ρ₁ + T₁ + δn n) (δn n) τ q.fst *
        (G.continuousRep hs q) ^ 2) q.snd
  let F₀ : TauCeti.Spacetime3 → ℝ :=
    S₀.indicator fun q ↦ (G.continuousRep hs q) ^ 2
  have hK_meas : MeasurableSet K_dom :=
    (TauCeti.isClosed_spacetimeCylinderCompact T₁ (ρ₁ + T₁ + ρ₁)).measurableSet
  have hK_dom_on : IntegrableOn (fun q ↦ (G.continuousRep hs q) ^ 2) K_dom volume :=
    ((G.continuous_continuousRep hs).pow 2).continuousOn.integrableOn_compact
      (TauCeti.isCompact_spacetimeCylinderCompact T₁ (ρ₁ + T₁ + ρ₁))
  have hK_dom_int : Integrable (K_dom.indicator fun q ↦ (G.continuousRep hs q) ^ 2) volume :=
    (integrable_indicator_iff hK_meas).mpr hK_dom_on
  have hFn_meas : ∀ n : ℕ, AEStronglyMeasurable (Fn n) volume := fun n ↦ by
    have hFn_cont : Continuous (fun q : TauCeti.Spacetime3 ↦
        movingConeCutoff (0 : E3) (ρ₁ + T₁ + δn n) (δn n) q.snd q.fst *
          (G.continuousRep hs q) ^ 2) := by
      have hcut : Continuous (fun q : TauCeti.Spacetime3 ↦
          movingConeCutoff (0 : E3) (ρ₁ + T₁ + δn n) (δn n) q.snd q.fst) := by
        simp_rw [movingConeCutoff_def, sub_zero]
        exact Real.smoothTransition.continuous.comp
          (((continuous_const.sub hcs).sub hcf.norm).div_const (δn n))
      exact hcut.mul ((G.continuous_continuousRep hs).pow 2)
    have hind : Fn n = {q : TauCeti.Spacetime3 | q.snd ∈ Set.Icc (0 : ℝ) T₁}.indicator
        (fun q ↦ movingConeCutoff (0 : E3) (ρ₁ + T₁ + δn n) (δn n) q.snd q.fst *
          (G.continuousRep hs q) ^ 2) := funext fun q ↦ by
      dsimp only [Fn]
      by_cases hq : q.snd ∈ Set.Icc (0 : ℝ) T₁
      · rw [Set.indicator_of_mem hq,
          Set.indicator_of_mem (show q ∈ {q : TauCeti.Spacetime3 | q.snd ∈ Set.Icc 0 T₁} from hq)]
      · rw [Set.indicator_of_notMem hq,
          Set.indicator_of_notMem
            (show q ∉ {q : TauCeti.Spacetime3 | q.snd ∈ Set.Icc 0 T₁} from hq)]
    rw [hind]
    exact hFn_cont.aestronglyMeasurable.indicator (isClosed_Icc.preimage hcs).measurableSet
  have hFn_eq_int : ∀ n : ℕ,
      ∫ σ in (0 : ℝ)..T₁,
        ⟪bcfSmulL2 volume (movingConeCutoffBcf 0 (ρ₁ + T₁ + δn n) (δn n) σ (hδn_pos n))
          (TauCeti.Wkp.value s (G.evalTime σ)),
          TauCeti.Wkp.value s (G.evalTime σ)⟫_ℝ =
      ∫ q : TauCeti.Spacetime3, Fn n q ∂volume := fun n ↦ by
    have hFn_int : Integrable (Fn n) volume := by
      refine hK_dom_int.mono' (hFn_meas n) (Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · by_cases hq_t : q.snd ∈ Set.Icc (0 : ℝ) T₁
        · dsimp only [Fn]
          rw [Set.indicator_of_mem hq_t]
          by_cases hq_x : ‖q.fst‖ ≤ ρ₁ + T₁ + ρ₁
          · have hmemK : q ∈ K_dom := TauCeti.mem_spacetimeCylinderCompact_iff.mpr ⟨hq_t, hq_x⟩
            rw [Set.indicator_of_mem hmemK]
            exact mul_le_of_le_one_left (sq_nonneg _) (movingConeCutoff_le_one _ _ _ _ _)
          · push Not at hq_x
            have hcut0 : movingConeCutoff (0 : E3) (ρ₁ + T₁ + δn n) (δn n) q.snd q.fst = 0 :=
              movingConeCutoff_eq_zero_of_le (0 : E3) (ρ₁ + T₁ + δn n) (hδn_pos n)
                (by simp only [sub_zero]; linarith [hq_t.1, hδn_le n])
            rw [hcut0, zero_mul]
            exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) q
        · dsimp only [Fn]
          rw [Set.indicator_of_notMem hq_t]
          exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) q
      · dsimp only [Fn]
        by_cases hq_t : q.snd ∈ Set.Icc (0 : ℝ) T₁
        · rw [Set.indicator_of_mem hq_t]
          exact mul_nonneg (movingConeCutoff_nonneg _ _ _ _ _) (sq_nonneg _)
        · rw [Set.indicator_of_notMem hq_t]
    have hFn_prod : Integrable (fun z : E3 × ℝ ↦ Fn n (e z)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hFn_int
    have hfub : ∫ q : TauCeti.Spacetime3, Fn n q ∂volume =
        ∫ σ : ℝ, ∫ x : E3, Fn n (TauCeti.mkSpacetime σ x) ∂volume ∂volume := by
      rw [← he_mp.integral_comp' (Fn n), Measure.volume_eq_prod]
      simpa only [he_apply] using integral_prod_symm (fun z : E3 × ℝ ↦ Fn n (e z)) hFn_prod
    rw [intervalIntegral.integral_of_le hT₁_pos.le, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc, hfub]
    refine integral_congr_ae (Eventually.of_forall fun σ ↦ ?_)
    dsimp only
    by_cases hσ : σ ∈ Set.Icc (0 : ℝ) T₁
    · rw [Set.indicator_of_mem hσ, inner_bcfSmulL2_eq_integral volume _ _ _]
      refine integral_congr_ae ?_
      filter_upwards [G.evalTime_ae_eq_continuousRep hs σ] with x hx
      dsimp only [Fn]
      rw [TauCeti.mkSpacetime_snd, TauCeti.mkSpacetime_fst, Set.indicator_of_mem hσ,
        movingConeCutoffBcf_apply, RCLike.inner_apply, conj_trivial, hx, sq]
    · rw [Set.indicator_of_notMem hσ]
      have heq0 : (fun x : E3 ↦ Fn n (TauCeti.mkSpacetime σ x)) = fun _ ↦ (0 : ℝ) :=
          funext fun x ↦ by
        dsimp only [Fn]; rw [TauCeti.mkSpacetime_snd, Set.indicator_of_notMem hσ]
      rw [heq0, integral_zero]
  have hFn_dom : ∀ n : ℕ, ∀ᵐ q : TauCeti.Spacetime3 ∂volume,
      ‖Fn n q‖ ≤ K_dom.indicator (fun p ↦ (G.continuousRep hs p) ^ 2) q := fun n ↦
    Eventually.of_forall fun q ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · by_cases hq_t : q.snd ∈ Set.Icc (0 : ℝ) T₁
        · dsimp only [Fn]
          rw [Set.indicator_of_mem hq_t]
          by_cases hq_x : ‖q.fst‖ ≤ ρ₁ + T₁ + ρ₁
          · rw [Set.indicator_of_mem
              (TauCeti.mem_spacetimeCylinderCompact_iff.mpr ⟨hq_t, hq_x⟩ : q ∈ K_dom)]
            exact mul_le_of_le_one_left (sq_nonneg _) (movingConeCutoff_le_one _ _ _ _ _)
          · push Not at hq_x
            rw [movingConeCutoff_eq_zero_of_le (0 : E3) (ρ₁ + T₁ + δn n) (hδn_pos n)
              (by simp only [sub_zero]; linarith [hq_t.1, hδn_le n]), zero_mul]
            exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) q
        · dsimp only [Fn]
          rw [Set.indicator_of_notMem hq_t]
          exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) q
      · dsimp only [Fn]
        by_cases hq_t : q.snd ∈ Set.Icc (0 : ℝ) T₁
        · rw [Set.indicator_of_mem hq_t]
          exact mul_nonneg (movingConeCutoff_nonneg _ _ _ _ _) (sq_nonneg _)
        · rw [Set.indicator_of_notMem hq_t]
  have hFn_tend : ∀ᵐ q : TauCeti.Spacetime3 ∂volume,
      Tendsto (fun n ↦ Fn n q) atTop (𝓝 (F₀ q)) := Eventually.of_forall fun q ↦ by
    by_cases hq_t : q.snd ∈ Set.Icc (0 : ℝ) T₁
    · by_cases hq_x : ‖q.fst‖ ≤ ρ₁ + T₁ - q.snd
      · have heq : (fun n ↦ Fn n q) = fun _ ↦ F₀ q := funext fun n ↦ by
          dsimp only [Fn, F₀]
          have hmem : q ∈ S₀ := ⟨hq_t, hq_x⟩
          have hcut1 : movingConeCutoff (0 : E3) (ρ₁ + T₁ + δn n) (δn n) q.snd q.fst = 1 :=
            movingConeCutoff_eq_one_of_le (0 : E3) (ρ₁ + T₁ + δn n) (hδn_pos n)
              (by simp only [sub_zero]; linarith)
          rw [Set.indicator_of_mem hq_t, hcut1, one_mul, Set.indicator_of_mem hmem]
        rw [heq]
        exact tendsto_const_nhds
      · push Not at hq_x
        have hnot : q ∉ S₀ := fun hmem ↦ by linarith [hmem.2]
        have hF0_eq : F₀ q = 0 := Set.indicator_of_notMem hnot _
        rw [hF0_eq]
        obtain ⟨N, hN⟩ := exists_nat_gt (ρ₁ / (‖q.fst‖ - (ρ₁ + T₁ - q.snd)))
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
        have hgap : 0 < ‖q.fst‖ - (ρ₁ + T₁ - q.snd) := sub_pos.mpr hq_x
        have hn1 : ρ₁ / (‖q.fst‖ - (ρ₁ + T₁ - q.snd)) < (n : ℝ) + 1 :=
          hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
        have hδ_lt : δn n < ‖q.fst‖ - (ρ₁ + T₁ - q.snd) := by
          dsimp only [δn]
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          rw [div_lt_iff₀ hgap] at hn1
          linarith
        have hcut0 : movingConeCutoff (0 : E3) (ρ₁ + T₁ + δn n) (δn n) q.snd q.fst = 0 :=
          movingConeCutoff_eq_zero_of_le (0 : E3) (ρ₁ + T₁ + δn n) (hδn_pos n)
            (by simp only [sub_zero]; linarith)
        dsimp only [Fn]
        rw [Set.indicator_of_mem hq_t, hcut0, zero_mul]
    · have hnot : q ∉ S₀ := fun hmem ↦ hq_t hmem.1
      have heq : (fun n ↦ Fn n q) = fun _ ↦ F₀ q := funext fun n ↦ by
        dsimp only [Fn, F₀]
        rw [Set.indicator_of_notMem hq_t, Set.indicator_of_notMem hnot]
      rw [heq]
      exact tendsto_const_nhds
  have htend_int := tendsto_integral_of_dominated_convergence _ hFn_meas hK_dom_int hFn_dom hFn_tend
  have hS₀_closed : IsClosed S₀ :=
    (isClosed_Icc.preimage hcs).inter
      (isClosed_le hcf.norm ((continuous_const.sub hcs)))
  have h_all : ∀ n : ℕ, lhsVal ≤ T ^ 4 * ∫ q : TauCeti.Spacetime3, Fn n q ∂volume := fun n ↦ by
    rw [← hFn_eq_int n]
    exact hstep_delta (δn n) (hδn_pos n)
  have hlim : lhsVal ≤ T ^ 4 * ∫ q : TauCeti.Spacetime3, F₀ q ∂volume :=
    ge_of_tendsto (tendsto_const_nhds.mul htend_int) (Eventually.of_forall h_all)
  have hS₀_eq : S₀ =
      {q : TauCeti.Spacetime3 | q.snd ∈ Set.Icc 0 (T - t₁) ∧ ‖q.fst‖ ≤ ρ₁ + T - t₁ - q.snd} := by
    ext q
    dsimp only [S₀, T₁]
    simp only [Set.mem_ofPred, add_sub_assoc]
  dsimp only [lhsVal, F₀] at hlim
  rwa [integral_indicator hS₀_closed.measurableSet, hS₀_eq] at hlim

end HyperbolicWave

end
