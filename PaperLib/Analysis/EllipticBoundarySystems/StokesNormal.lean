/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.StokesFlux
import TauCeti.Analysis.Sobolev.Trace.Kernel

/-!
# Normal-Derivative Recovery for Flattened Half-Space Stokes Systems

This module proves `stokes_halfSpace_normal_recovery`: given a weak flattened Stokes solution
`(u₀, u', p) ∈ H^{m+1}(H) × H^m(H)` whose tangential derivatives lie in `H^{m+1}(H) × H^m(H)`,
the Stokes fluxes lift to `H^{m+1}(H)` and algebraic inversion yields
`(U₀, U', P) ∈ H^{m+2}(H) × H^{m+1}(H)`
with a uniform constant independent of any smallness assumption on `a`.
-/

public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace Real Topology ContDiff Distributions
open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap

namespace TauCeti.PDE

section NormalRecovery

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem normal_flux_norm_bound {ι X Y : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ma : ι → X →L[ℝ] X) (Mda : ι → ι → X →L[ℝ] X) (Ms : X →L[ℝ] X) (Mds : ι → X →L[ℝ] X)
    (Dt : Y →L[ℝ] X) (Dτ : ι → Y →L[ℝ] X) {ν Cr : ℝ} (hν : 0 < ν) (hCr0 : 0 < Cr)
    (f₀ p : X) (f' dp : ι → X) (g u₀ : Y) (u' du₀ : ι → Y) (du' : ι → ι → Y)
    (nW₀ : ℝ) (nW' : ι → ℝ) :
    let dBfun : Y → (ι → Y) → ι → ι → X :=
      fun u du γ β => Dτ γ (du β) - (Ma β (Dt (du γ)) + Mda γ β (Dt u))
    let Afun : Y → X := fun u => Ms (Dt u) - ∑ β : ι, Ma β (Dτ β u)
    let dAfun : Y → (ι → Y) → ι → X :=
      fun u du γ => (Ms (Dt (du γ)) + Mds γ (Dt u)) -
        ∑ β : ι, (Ma β (Dτ γ (du β)) + Mda γ β (Dτ β u))
    let W₀_m : X := ν • Afun u₀ - p
    let W'_m : ι → X := fun i => ν • Afun (u' i) + Ma i p
    let dW₀_t : X := -(f₀ + ν • ∑ β : ι, dBfun u₀ du₀ β β)
    let dW'_t : ι → X := fun i =>
      -(f' i + ν • ∑ β : ι, dBfun (u' i) (fun γ => du' γ i) β β - dp i)
    let dW₀_τ : ι → X := fun γ => ν • dAfun u₀ du₀ γ - dp γ
    let dW'_τ : ι → ι → X := fun i γ =>
      ν • dAfun (u' i) (fun δ => du' δ i) γ + (Ma i (dp γ) + Mda γ i p)
    let Kcoeff : ℝ := ‖Ms‖ + (∑ γ : ι, ‖Mds γ‖) + (∑ β : ι, ‖Ma β‖) +
      (∑ γ : ι, ∑ β : ι, ‖Mda γ β‖) + 1
    let Kder : ℝ := ‖Dt‖ + (∑ γ : ι, ‖Dτ γ‖) + 1
    let n : ℝ := (Fintype.card ι : ℝ)
    let KW : ℝ := Cr * (1 + ν * (5 * Kcoeff * Kder + Kder + 3 * Kcoeff * Kder) +
      (1 + (1 + n) * Kcoeff) + (2 + n * Kcoeff)) + 1
    nW₀ ≤ Cr * (‖W₀_m‖ + (‖dW₀_t‖ + ∑ γ : ι, ‖dW₀_τ γ‖)) →
    (∀ i, nW' i ≤ Cr * (‖W'_m i‖ + ‖dW'_t i‖ + ∑ γ : ι, ‖dW'_τ i γ‖)) →
    nW₀ + ∑ i : ι, nW' i ≤
      KW * ((‖f₀‖ + ∑ i, ‖f' i‖) + ‖g‖ + (‖u₀‖ + ∑ i, ‖u' i‖) + ‖p‖ +
        (∑ γ, ‖du₀ γ‖) + (∑ γ, ∑ i, ‖du' γ i‖) + (∑ γ, ‖dp γ‖)) := by
  intro dBfun Afun dAfun W₀_m W'_m dW₀_t dW'_t dW₀_τ dW'_τ Kcoeff Kder n KW hW₀_norm hW'_norm
  have hKcoeff_pos : 0 < Kcoeff := by
    have h1 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (Mds γ)
    have h2 := Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => norm_nonneg (Ma β)
    have h3 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) =>
      Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => norm_nonneg (Mda γ β)
    have := norm_nonneg Ms; linarith
  have hKder_pos : 0 < Kder := by
    have h1 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (Dτ γ)
    have := norm_nonneg Dt; linarith
  let R := (‖f₀‖ + ∑ i : ι, ‖f' i‖) + ‖g‖ + (‖u₀‖ + ∑ i : ι, ‖u' i‖) + ‖p‖ +
    (∑ γ : ι, ‖du₀ γ‖) + (∑ γ : ι, ∑ i : ι, ‖du' γ i‖) + (∑ γ : ι, ‖dp γ‖)
  have hR_nn : 0 ≤ R := by
    dsimp only [R]
    have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (f' i)
    have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (u' i)
    have h3 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (du₀ γ)
    have h4 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) =>
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (du' γ i)
    have h5 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (dp γ)
    linarith only [norm_nonneg f₀, norm_nonneg g, norm_nonneg u₀, norm_nonneg p, h1, h2, h3, h4, h5]
  have hMs_le : ∀ z, ‖Ms z‖ ≤ Kcoeff * ‖z‖ := fun z =>
    (Ms.le_opNorm z).trans (mul_le_mul_of_nonneg_right (by
      have h1 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (Mds γ)
      have h2 := Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => norm_nonneg (Ma β)
      have h3 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) =>
        Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => norm_nonneg (Mda γ β)
      dsimp only [Kcoeff]; linarith) (norm_nonneg z))
  have hMa_le : ∀ β z, ‖Ma β z‖ ≤ Kcoeff * ‖z‖ := fun β z =>
    ((Ma β).le_opNorm z).trans (mul_le_mul_of_nonneg_right (by
      have hb : ‖Ma β‖ ≤ ∑ δ : ι, ‖Ma δ‖ :=
        Finset.single_le_sum (fun δ _ => norm_nonneg (Ma δ)) (Finset.mem_univ β)
      have h1 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (Mds γ)
      have h3 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) =>
        Finset.sum_nonneg fun δ (_ : δ ∈ Finset.univ) => norm_nonneg (Mda γ δ)
      dsimp only [Kcoeff]; linarith [norm_nonneg Ms]) (norm_nonneg z))
  have hDt_le : ∀ z, ‖Dt z‖ ≤ Kder * ‖z‖ := fun z =>
    (Dt.le_opNorm z).trans (mul_le_mul_of_nonneg_right (by
      have h1 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (Dτ γ)
      dsimp only [Kder]; linarith) (norm_nonneg z))
  have hDτ_le : ∀ γ z, ‖Dτ γ z‖ ≤ Kder * ‖z‖ := fun γ z =>
    ((Dτ γ).le_opNorm z).trans (mul_le_mul_of_nonneg_right (by
      have hg : ‖Dτ γ‖ ≤ ∑ δ : ι, ‖Dτ δ‖ :=
        Finset.single_le_sum (fun δ _ => norm_nonneg (Dτ δ)) (Finset.mem_univ γ)
      dsimp only [Kder]; linarith [norm_nonneg Dt]) (norm_nonneg z))
  have hA_le : ∀ u : Y, ‖Afun u‖ ≤ 2 * Kcoeff * Kder * ‖u‖ := fun u => by
    have h1 : ‖Ms (Dt u)‖ ≤ Kcoeff * Kder * ‖u‖ :=
      (hMs_le (Dt u)).trans
        ((mul_le_mul_of_nonneg_left (hDt_le u) hKcoeff_pos.le).trans_eq (by ring))
    have h2 : ‖∑ β : ι, Ma β (Dτ β u)‖ ≤ Kcoeff * Kder * ‖u‖ := by
      calc ‖∑ β : ι, Ma β (Dτ β u)‖ ≤ ∑ β : ι, ‖Ma β (Dτ β u)‖ := norm_sum_le _ _
        _ ≤ ∑ β : ι, ‖Ma β‖ * ‖Dτ β u‖ := Finset.sum_le_sum fun β _ => (Ma β).le_opNorm _
        _ ≤ ∑ β : ι, ‖Ma β‖ * (Kder * ‖u‖) :=
            Finset.sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (hDτ_le β u) (norm_nonneg _)
        _ = (∑ β : ι, ‖Ma β‖) * (Kder * ‖u‖) := (Finset.sum_mul ..).symm
        _ ≤ Kcoeff * (Kder * ‖u‖) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have h1 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (Mds γ)
            have h3 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) =>
              Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => norm_nonneg (Mda γ β)
            dsimp only [Kcoeff]; linarith [norm_nonneg Ms]
        _ = Kcoeff * Kder * ‖u‖ := by ring
    exact (norm_sub_le _ _).trans (by linarith only [h1, h2])
  have hdB_sum_le : ∀ (u : Y) (du : ι → Y),
      ‖∑ β : ι, dBfun u du β β‖ ≤ Kder * (∑ β : ι, ‖du β‖) +
        Kcoeff * Kder * (∑ β : ι, ‖du β‖) + Kcoeff * Kder * ‖u‖ := fun u du => by
    have hcomp : ∀ β : ι, ‖dBfun u du β β‖ ≤
        Kder * ‖du β‖ + Kcoeff * Kder * ‖du β‖ + ‖Mda β β‖ * (Kder * ‖u‖) := fun β => by
      have h1 : ‖Dτ β (du β)‖ ≤ Kder * ‖du β‖ := hDτ_le β (du β)
      have h2 : ‖Ma β (Dt (du β))‖ ≤ Kcoeff * Kder * ‖du β‖ :=
        (hMa_le β _).trans
          ((mul_le_mul_of_nonneg_left (hDt_le _) hKcoeff_pos.le).trans_eq (by ring))
      have h3 : ‖Mda β β (Dt u)‖ ≤ ‖Mda β β‖ * (Kder * ‖u‖) :=
        ((Mda β β).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hDt_le u) (norm_nonneg _))
      have htri : ‖dBfun u du β β‖ ≤ ‖Dτ β (du β)‖ + (‖Ma β (Dt (du β))‖ + ‖Mda β β (Dt u)‖) :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      linarith only [htri, h1, h2, h3]
    have hsum1 := (norm_sum_le _ _).trans (Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => hcomp β)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul] at hsum1
    have hdiag : ∑ β : ι, ‖Mda β β‖ ≤ Kcoeff := by
      have h1 : ∑ β : ι, ‖Mda β β‖ ≤ ∑ γ : ι, ∑ β : ι, ‖Mda γ β‖ :=
        Finset.sum_le_sum fun β _ =>
          Finset.single_le_sum (fun δ _ => norm_nonneg (Mda β δ)) (Finset.mem_univ β)
      have h2 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (Mds γ)
      have h3 := Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => norm_nonneg (Ma β)
      dsimp only [Kcoeff]; linarith [norm_nonneg Ms]
    have h3 : (∑ β : ι, ‖Mda β β‖) * (Kder * ‖u‖) ≤ Kcoeff * Kder * ‖u‖ :=
      (mul_le_mul_of_nonneg_right hdiag (by positivity)).trans_eq (by ring)
    linarith only [hsum1, h3]
  have hdA_sum_le : ∀ (u : Y) (du : ι → Y),
      ∑ γ : ι, ‖dAfun u du γ‖ ≤
        2 * Kcoeff * Kder * (∑ γ : ι, ‖du γ‖) + 2 * Kcoeff * Kder * ‖u‖ := fun u du => by
    have hcomp : ∀ γ : ι, ‖dAfun u du γ‖ ≤
        Kcoeff * Kder * ‖du γ‖ + ‖Mds γ‖ * (Kder * ‖u‖) +
        (∑ β : ι, ‖Ma β‖ * (‖Dτ γ‖ * ‖du β‖)) + (∑ β : ι, ‖Mda γ β‖ * (Kder * ‖u‖)) := fun γ => by
      have h1 : ‖Ms (Dt (du γ))‖ ≤ Kcoeff * Kder * ‖du γ‖ :=
        (hMs_le _).trans ((mul_le_mul_of_nonneg_left (hDt_le _) hKcoeff_pos.le).trans_eq (by ring))
      have h2 : ‖Mds γ (Dt u)‖ ≤ ‖Mds γ‖ * (Kder * ‖u‖) :=
        ((Mds γ).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hDt_le u) (norm_nonneg _))
      have h3 : ‖∑ β : ι, (Ma β (Dτ γ (du β)) + Mda γ β (Dτ β u))‖ ≤
          (∑ β : ι, ‖Ma β‖ * (‖Dτ γ‖ * ‖du β‖)) + (∑ β : ι, ‖Mda γ β‖ * (Kder * ‖u‖)) := by
        calc ‖∑ β : ι, (Ma β (Dτ γ (du β)) + Mda γ β (Dτ β u))‖
            ≤ ∑ β : ι, (‖Ma β (Dτ γ (du β))‖ + ‖Mda γ β (Dτ β u)‖) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => norm_add_le _ _)
          _ ≤ ∑ β : ι, (‖Ma β‖ * (‖Dτ γ‖ * ‖du β‖) + ‖Mda γ β‖ * (Kder * ‖u‖)) :=
              Finset.sum_le_sum fun β _ => add_le_add
                (((Ma β).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((Dτ γ).le_opNorm _)
                  (norm_nonneg _)))
                (((Mda γ β).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hDτ_le β u)
                  (norm_nonneg _)))
          _ = _ := Finset.sum_add_distrib
      have htri : ‖dAfun u du γ‖ ≤ ‖Ms (Dt (du γ))‖ + ‖Mds γ (Dt u)‖ +
          ‖∑ β : ι, (Ma β (Dτ γ (du β)) + Mda γ β (Dτ β u))‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      linarith only [htri, h1, h2, h3]
    have hsum1 := Finset.sum_le_sum fun γ (_ : γ ∈ Finset.univ) => hcomp γ
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul] at hsum1
    have hmds : (∑ γ : ι, ‖Mds γ‖) * (Kder * ‖u‖) ≤ Kcoeff * Kder * ‖u‖ := by
      have hle : ∑ γ : ι, ‖Mds γ‖ ≤ Kcoeff := by
        have h2 := Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => norm_nonneg (Ma β)
        have h3 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) =>
          Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => norm_nonneg (Mda γ β)
        dsimp only [Kcoeff]; linarith [norm_nonneg Ms]
      exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (by ring)
    have hmda : ∑ γ : ι, ∑ β : ι, ‖Mda γ β‖ * (Kder * ‖u‖) ≤ Kcoeff * Kder * ‖u‖ := by
      have heq : ∑ γ : ι, ∑ β : ι, ‖Mda γ β‖ * (Kder * ‖u‖) =
          (∑ γ : ι, ∑ β : ι, ‖Mda γ β‖) * (Kder * ‖u‖) := by
        simp_rw [← Finset.sum_mul]
      have hle : ∑ γ : ι, ∑ β : ι, ‖Mda γ β‖ ≤ Kcoeff := by
        have h1 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (Mds γ)
        have h2 := Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => norm_nonneg (Ma β)
        dsimp only [Kcoeff]; linarith [norm_nonneg Ms]
      rw [heq]
      exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (by ring)
    have hma_d : ∑ γ : ι, ∑ β : ι, ‖Ma β‖ * (‖Dτ γ‖ * ‖du β‖) ≤
        Kcoeff * Kder * ∑ β : ι, ‖du β‖ := by
      rw [Finset.sum_comm]
      calc ∑ β : ι, ∑ γ : ι, ‖Ma β‖ * (‖Dτ γ‖ * ‖du β‖)
          = ∑ β : ι, (‖Ma β‖ * (∑ γ : ι, ‖Dτ γ‖)) * ‖du β‖ :=
            Finset.sum_congr rfl fun β _ => by
              rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
        _ ≤ ∑ β : ι, (Kcoeff * Kder) * ‖du β‖ := Finset.sum_le_sum fun β _ => by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            refine mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hKcoeff_pos.le
            · have hb : ‖Ma β‖ ≤ ∑ δ : ι, ‖Ma δ‖ :=
                Finset.single_le_sum (fun δ _ => norm_nonneg (Ma δ)) (Finset.mem_univ β)
              have h1 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (Mds γ)
              have h3 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) =>
                Finset.sum_nonneg fun δ (_ : δ ∈ Finset.univ) => norm_nonneg (Mda γ δ)
              dsimp only [Kcoeff]; linarith [norm_nonneg Ms]
            · dsimp only [Kder]; linarith [norm_nonneg Dt]
        _ = Kcoeff * Kder * ∑ β : ι, ‖du β‖ := (Finset.mul_sum ..).symm
    linarith only [hsum1, hmds, hmda, hma_d]
  have hW0_m_le : ‖W₀_m‖ ≤ ν * (2 * Kcoeff * Kder * ‖u₀‖) + ‖p‖ :=
    (norm_sub_le _ _).trans (add_le_add
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hν]
          exact mul_le_mul_of_nonneg_left (hA_le u₀) hν.le)
      le_rfl)
  have hdW0_t_le : ‖dW₀_t‖ ≤ ‖f₀‖ + ν * (Kder * (∑ β : ι, ‖du₀ β‖) +
      Kcoeff * Kder * (∑ β : ι, ‖du₀ β‖) + Kcoeff * Kder * ‖u₀‖) := by
    dsimp only [dW₀_t]; rw [norm_neg]
    exact (norm_add_le _ _).trans (add_le_add le_rfl
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hν]
          exact mul_le_mul_of_nonneg_left (hdB_sum_le u₀ du₀) hν.le))
  have hdW0_τ_le : ∑ γ : ι, ‖dW₀_τ γ‖ ≤
      ν * (2 * Kcoeff * Kder * (∑ γ : ι, ‖du₀ γ‖) + 2 * Kcoeff * Kder * ‖u₀‖) +
      ∑ γ : ι, ‖dp γ‖ := by
    have h1 : ∑ γ : ι, ‖dW₀_τ γ‖ ≤ ν * (∑ γ : ι, ‖dAfun u₀ du₀ γ‖) + ∑ γ : ι, ‖dp γ‖ := by
      calc ∑ γ : ι, ‖dW₀_τ γ‖
          ≤ ∑ γ : ι, (ν * ‖dAfun u₀ du₀ γ‖ + ‖dp γ‖) :=
            Finset.sum_le_sum fun γ _ => (norm_sub_le _ _).trans (add_le_add
              (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hν]) le_rfl)
        _ = ν * (∑ γ : ι, ‖dAfun u₀ du₀ γ‖) + ∑ γ : ι, ‖dp γ‖ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left (hdA_sum_le u₀ du₀) hν.le) le_rfl)
  have hWi_sum : ∑ i : ι, (‖W'_m i‖ + ‖dW'_t i‖ + ∑ γ : ι, ‖dW'_τ i γ‖) ≤
      (∑ i : ι, ‖f' i‖) +
      ν * (5 * Kcoeff * Kder * (∑ i : ι, ‖u' i‖) +
        (Kder + 3 * Kcoeff * Kder) * (∑ γ : ι, ∑ i : ι, ‖du' γ i‖)) +
      (n * Kcoeff + Kcoeff) * ‖p‖ + (1 + n * Kcoeff) * (∑ γ : ι, ‖dp γ‖) := by
    have h1 : ∑ i : ι, ‖W'_m i‖ ≤
        ν * (2 * Kcoeff * Kder * (∑ i : ι, ‖u' i‖)) + n * Kcoeff * ‖p‖ := by
      calc ∑ i : ι, ‖W'_m i‖
          ≤ ∑ i : ι, (ν * (2 * Kcoeff * Kder * ‖u' i‖) + Kcoeff * ‖p‖) :=
            Finset.sum_le_sum fun i _ => (norm_add_le _ _).trans (add_le_add
              (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hν]
                  exact mul_le_mul_of_nonneg_left (hA_le (u' i)) hν.le)
              (hMa_le i p))
        _ = ν * (2 * Kcoeff * Kder * (∑ i : ι, ‖u' i‖)) + n * Kcoeff * ‖p‖ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.mul_sum, ← Finset.mul_sum]; ring
    have h2 : ∑ i : ι, ‖dW'_t i‖ ≤
        (∑ i : ι, ‖f' i‖) +
        ν * ((Kder + Kcoeff * Kder) * (∑ γ : ι, ∑ i : ι, ‖du' γ i‖) +
          Kcoeff * Kder * (∑ i : ι, ‖u' i‖)) + ∑ i : ι, ‖dp i‖ := by
      have hcomp : ∀ i : ι, ‖dW'_t i‖ ≤ ‖f' i‖ +
          ν * (Kder * (∑ β : ι, ‖du' β i‖) + Kcoeff * Kder * (∑ β : ι, ‖du' β i‖) +
            Kcoeff * Kder * ‖u' i‖) + ‖dp i‖ := fun i => by
        dsimp only [dW'_t]; rw [norm_neg]
        exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl
          (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hν]
              exact mul_le_mul_of_nonneg_left
                (hdB_sum_le (u' i) (fun γ => du' γ i)) hν.le))) le_rfl)
      calc ∑ i : ι, ‖dW'_t i‖
          ≤ (∑ i : ι, ‖f' i‖) +
            ν * (Kder * (∑ i : ι, ∑ β : ι, ‖du' β i‖) +
              Kcoeff * Kder * (∑ i : ι, ∑ β : ι, ‖du' β i‖) +
              Kcoeff * Kder * (∑ i : ι, ‖u' i‖)) + ∑ i : ι, ‖dp i‖ := by
            have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcomp i
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
            exact hs
        _ = _ := by rw [Finset.sum_comm]; ring
    have h3 : ∑ i : ι, ∑ γ : ι, ‖dW'_τ i γ‖ ≤
        ν * (2 * Kcoeff * Kder * (∑ γ : ι, ∑ i : ι, ‖du' γ i‖) +
          2 * Kcoeff * Kder * (∑ i : ι, ‖u' i‖)) +
        n * Kcoeff * (∑ γ : ι, ‖dp γ‖) + Kcoeff * ‖p‖ := by
      have hcomp : ∀ i : ι, ∑ γ : ι, ‖dW'_τ i γ‖ ≤
          ν * (2 * Kcoeff * Kder * (∑ γ : ι, ‖du' γ i‖) + 2 * Kcoeff * Kder * ‖u' i‖) +
          Kcoeff * (∑ γ : ι, ‖dp γ‖) + (∑ γ : ι, ‖Mda γ i‖) * ‖p‖ := fun i => by
        have hstep : ∑ γ : ι, ‖dW'_τ i γ‖ ≤
            ν * (∑ γ : ι, ‖dAfun (u' i) (fun δ => du' δ i) γ‖) +
            (∑ γ : ι, Kcoeff * ‖dp γ‖) + (∑ γ : ι, ‖Mda γ i‖ * ‖p‖) := by
          calc ∑ γ : ι, ‖dW'_τ i γ‖
              ≤ ∑ γ : ι, (ν * ‖dAfun (u' i) (fun δ => du' δ i) γ‖ +
                  (Kcoeff * ‖dp γ‖ + ‖Mda γ i‖ * ‖p‖)) :=
                Finset.sum_le_sum fun γ _ => (norm_add_le _ _).trans (add_le_add
                  (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hν])
                  ((norm_add_le _ _).trans
                    (add_le_add (hMa_le i (dp γ)) ((Mda γ i).le_opNorm p))))
            _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
        rw [← Finset.mul_sum, ← Finset.sum_mul] at hstep
        exact hstep.trans (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (hdA_sum_le (u' i) (fun δ => du' δ i)) hν.le) le_rfl) le_rfl)
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcomp i
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hs
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
      have hcomm2 : ∑ i : ι, ∑ γ : ι, ‖du' γ i‖ = ∑ γ : ι, ∑ i : ι, ‖du' γ i‖ := Finset.sum_comm
      have hmda : (∑ i : ι, ∑ γ : ι, ‖Mda γ i‖) * ‖p‖ ≤ Kcoeff * ‖p‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg p)
        rw [Finset.sum_comm]
        have h1 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (Mds γ)
        have h2 := Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => norm_nonneg (Ma β)
        dsimp only [Kcoeff]; linarith [norm_nonneg Ms]
      have hconst' : Kcoeff * ∑ _i : ι, ∑ γ : ι, ‖dp γ‖ = n * Kcoeff * ∑ γ : ι, ‖dp γ‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp only [n]; ring
      rw [hconst', hcomm2] at hs
      linarith only [hs, hmda]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith only [h1, h2, h3]
  have hsum_all := add_le_add hW₀_norm
    ((Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hW'_norm i).trans_eq
      (Finset.mul_sum ..).symm)
  rw [← mul_add] at hsum_all
  have hfR : ‖f₀‖ + ∑ i : ι, ‖f' i‖ ≤ R := by
    dsimp only [R]
    have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (u' i)
    have h3 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (du₀ γ)
    have h4 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) =>
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (du' γ i)
    have h5 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (dp γ)
    linarith only [norm_nonneg g, norm_nonneg u₀, norm_nonneg p, h2, h3, h4, h5]
  have huR : ‖u₀‖ + ∑ i : ι, ‖u' i‖ ≤ R := by
    dsimp only [R]
    have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (f' i)
    have h3 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (du₀ γ)
    have h4 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) =>
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (du' γ i)
    have h5 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (dp γ)
    linarith only [norm_nonneg f₀, norm_nonneg g, norm_nonneg p, h1, h3, h4, h5]
  have hduR : (∑ γ : ι, ‖du₀ γ‖) + ∑ γ : ι, ∑ i : ι, ‖du' γ i‖ ≤ R := by
    dsimp only [R]
    have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (f' i)
    have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (u' i)
    have h5 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (dp γ)
    linarith only [norm_nonneg f₀, norm_nonneg g, norm_nonneg u₀, norm_nonneg p, h1, h2, h5]
  have hpR : ‖p‖ ≤ R := by
    dsimp only [R]
    have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (f' i)
    have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (u' i)
    have h3 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (du₀ γ)
    have h4 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) =>
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (du' γ i)
    have h5 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (dp γ)
    linarith only [norm_nonneg f₀, norm_nonneg g, norm_nonneg u₀, h1, h2, h3, h4, h5]
  have hdpR : ∑ γ : ι, ‖dp γ‖ ≤ R := by
    dsimp only [R]
    have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (f' i)
    have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (u' i)
    have h3 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (du₀ γ)
    have h4 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) =>
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (du' γ i)
    linarith only [norm_nonneg f₀, norm_nonneg g, norm_nonneg u₀, norm_nonneg p, h1, h2, h3, h4]
  have hbrack : (‖W₀_m‖ + (‖dW₀_t‖ + ∑ γ : ι, ‖dW₀_τ γ‖)) +
      ∑ i : ι, (‖W'_m i‖ + ‖dW'_t i‖ + ∑ γ : ι, ‖dW'_τ i γ‖) ≤
      (1 + ν * (5 * Kcoeff * Kder + Kder + 3 * Kcoeff * Kder) +
        (1 + (1 + n) * Kcoeff) + (2 + n * Kcoeff)) * R := by
    have h1 : (‖W₀_m‖ + (‖dW₀_t‖ + ∑ γ : ι, ‖dW₀_τ γ‖)) +
        ∑ i : ι, (‖W'_m i‖ + ‖dW'_t i‖ + ∑ γ : ι, ‖dW'_τ i γ‖) ≤
        (‖f₀‖ + ∑ i : ι, ‖f' i‖) +
        ν * (5 * Kcoeff * Kder * (‖u₀‖ + ∑ i : ι, ‖u' i‖) +
          (Kder + 3 * Kcoeff * Kder) * ((∑ γ : ι, ‖du₀ γ‖) + ∑ γ : ι, ∑ i : ι, ‖du' γ i‖)) +
        (1 + (1 + n) * Kcoeff) * ‖p‖ + (2 + n * Kcoeff) * (∑ γ : ι, ‖dp γ‖) := by
      linarith only [hW0_m_le, hdW0_t_le, hdW0_τ_le, hWi_sum]
    have h2 : ν * (5 * Kcoeff * Kder * (‖u₀‖ + ∑ i : ι, ‖u' i‖) +
          (Kder + 3 * Kcoeff * Kder) * ((∑ γ : ι, ‖du₀ γ‖) + ∑ γ : ι, ∑ i : ι, ‖du' γ i‖)) ≤
        ν * (5 * Kcoeff * Kder * R + (Kder + 3 * Kcoeff * Kder) * R) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left huR (by positivity))
          (mul_le_mul_of_nonneg_left hduR (by positivity))) hν.le
    have h3 : (1 + (1 + n) * Kcoeff) * ‖p‖ ≤ (1 + (1 + n) * Kcoeff) * R :=
      mul_le_mul_of_nonneg_left hpR (by positivity)
    have h4 : (2 + n * Kcoeff) * (∑ γ : ι, ‖dp γ‖) ≤ (2 + n * Kcoeff) * R :=
      mul_le_mul_of_nonneg_left hdpR (by positivity)
    linarith only [h1, hfR, h2, h3, h4]
  exact hsum_all.trans ((mul_le_mul_of_nonneg_left hbrack hCr0.le).trans (by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hR_nn
    dsimp only [KW]; linarith))

private lemma real_eq_of_add_zero {a b c : ℝ} (h : a = b + c) (hc : c = 0) : a = b := by
  rw [hc, add_zero] at h; exact h

private lemma integral_halfSpaceTrace_mul_ofTestFunctionₗ
    (G : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (φ : 𝓓(normalHalfSpace (E := E) 0, ℝ)) :
    ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 G y *
      W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0
        (W1p.ofTestFunctionₗ volume (normalHalfSpace (E := E) 0) 2 φ) y = 0 := by
  have htr0 : W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0
      (W1p.ofTestFunctionₗ volume (normalHalfSpace (E := E) 0) 2 φ) = 0 :=
    (W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero (p := 2) ENNReal.ofNat_ne_top 0 _).1
      (W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)
  exact integral_eq_zero_of_ae
    ((htr0 ▸ Lp.coeFn_zero ℝ 2 (volume : Measure E)).mono fun y hy => by
      dsimp only [Pi.zero_apply]; rw [hy, Pi.zero_apply, mul_zero])

private theorem normal_flux_zero_dt {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (m : ℕ) {a : E → E} (ha : IsBoundedContDiffVec b (m + 1) a)
    {ν : ℝ} {isDirichlet : Bool}
    {f₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 m}
    {f' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 m}
    {g : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 1)}
    {G₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2}
    {G' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2}
    {u₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 1)}
    {u' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 1)}
    {p : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 m}
    {du₀ : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 1)}
    (hsol : IsWeakFlattenedStokes b a ν isDirichlet
      (Wkp.value m f₀) (fun i => Wkp.value m (f' i)) (Wkp.value (m + 1) g) G₀ G'
      (Wkp.firstOrder m u₀) (fun i => Wkp.firstOrder m (u' i)) (Wkp.value m p))
    (hDτ_u₀ : ∀ β, wkpLineDerivL (Ω := normalHalfSpace (E := E) 0) m
      (WithLp.toLp 2 ((0 : ℝ), b β)) u₀ = Wkp.lowerOrder m (du₀ β))
    {A₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 m}
    {B₀ dB₀ : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 m}
    (hA₀_ae : ∀ᵐ x ∂volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      Wkp.value m A₀ x = (1 + ‖a x.snd‖ ^ 2) * (W1p.gradient (Wkp.firstOrder m u₀) x).fst -
        ∑ β : ι, ⟪a x.snd, b β⟫_ℝ * Wkp.value (m + 1) (du₀ β) x)
    (hB₀_ae : ∀ β, ∀ᵐ x ∂volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      Wkp.value m (B₀ β) x = ⟪(W1p.gradient (Wkp.firstOrder m u₀) x).snd, b β⟫_ℝ -
        ⟪a x.snd, b β⟫_ℝ * (W1p.gradient (Wkp.firstOrder m u₀) x).fst)
    (hdB₀_weak : ∀ β, HasWeakLineDerivOn volume (normalHalfSpace (E := E) 0)
      (Wkp.value m (B₀ β) : _ → ℝ) (Wkp.value m (dB₀ β) : _ → ℝ)
      (WithLp.toLp 2 ((0 : ℝ), b β))) :
    HasWeakLineDerivOn volume (normalHalfSpace (E := E) 0)
      (Wkp.value m (ν • A₀ - p) : _ → ℝ)
      (Wkp.value m (-(f₀ + ν • ∑ β : ι, dB₀ β)) : _ → ℝ)
      (WithLp.toLp 2 ((1 : ℝ), (0 : E))) := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  have hpair : ∀ φ : 𝓓(H, ℝ),
      (∫ x in H, (Wkp.value m (ν • A₀ - p) x * fderiv ℝ (φ : _ → ℝ) x e₀ +
        ∑ β : ι, (ν • Wkp.value m (B₀ β)) x *
          fderiv ℝ (φ : _ → ℝ) x (WithLp.toLp 2 ((0 : ℝ), b β)))) =
      ∫ x in H, Wkp.value m f₀ x * φ x := fun φ => by
    have hcomp' := real_eq_of_add_zero
      (isWeakFlattenedStokes_comp_zero b hsol (W1p.ofTestFunctionₗ volume H 2 φ)
        (fun _ => W1p.ofTestFunctionₗ_mem_w1p0Submodule φ))
      (integral_halfSpaceTrace_mul_ofTestFunctionₗ G₀ φ)
    have hgrad_φ : (W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) : _ → WithLp 2 (ℝ × E)) =ᵐ[μH]
        _root_.gradient (φ : WithLp 2 (ℝ × E) → ℝ) := by
      rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae 2 φ
    have hval_φ : (W1p.value (W1p.ofTestFunctionₗ volume H 2 φ) : _ → ℝ) =ᵐ[μH] φ :=
      W1p.value_ofTestFunctionₗ_ae φ
    have hW0_ae : (Wkp.value m (ν • A₀ - p) : _ → ℝ) =ᵐ[μH]
        fun x => ν * ((1 + ‖a x.snd‖ ^ 2) * (W1p.gradient (Wkp.firstOrder m u₀) x).fst -
          ∑ β : ι, ⟪a x.snd, b β⟫_ℝ * ⟪(W1p.gradient (Wkp.firstOrder m u₀) x).snd, b β⟫_ℝ) -
          Wkp.value m p x := by
      have hall_du : ∀ᵐ x ∂μH, ∀ β ∈ (Finset.univ : Finset ι),
          Wkp.value (m + 1) (du₀ β) x = ⟪(W1p.gradient (Wkp.firstOrder m u₀) x).snd, b β⟫_ℝ :=
        (ae_ball_iff (Finset.countable_toSet _)).2 fun β _ => by
          have h1 := value_wkpLineDerivL_eq_inner_gradient m (WithLp.toLp 2 ((0 : ℝ), b β)) u₀
          exact h1.mono fun x hx => by
            rw [hDτ_u₀ β, ← Wkp.value_succ] at hx
            simpa [WithLp.prod_inner_apply] using hx
      filter_upwards [wkp_value_sub_ae m (ν • A₀) p, wkp_value_smul_ae m ν A₀, hA₀_ae, hall_du]
        with x h1 h2 h3 h4
      rw [h1, h2, h3]
      congr 2; congr 1
      exact Finset.sum_congr rfl fun β hβ => by rw [h4 β hβ]
    have hall_B : ∀ᵐ x ∂μH, ∀ β ∈ (Finset.univ : Finset ι),
        (ν • Wkp.value m (B₀ β)) x =
          ν * (⟪(W1p.gradient (Wkp.firstOrder m u₀) x).snd, b β⟫_ℝ -
            ⟪a x.snd, b β⟫_ℝ * (W1p.gradient (Wkp.firstOrder m u₀) x).fst) :=
      (ae_ball_iff (Finset.countable_toSet _)).2 fun β _ => by
        filter_upwards [Lp.coeFn_smul ν (Wkp.value m (B₀ β)), hB₀_ae β] with x h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    have h_rhs : ∫ x in H, Wkp.value m f₀ x * W1p.value (W1p.ofTestFunctionₗ volume H 2 φ) x =
        ∫ x in H, Wkp.value m f₀ x * φ x :=
      integral_congr_ae (hval_φ.mono fun x hx => by dsimp only; rw [hx])
    have h_lhs : ν * (∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient (Wkp.firstOrder m u₀) x),
          shearGrad (a x.snd) (W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x)⟫_ℝ) -
        ∫ x in H, Wkp.value m p x * (W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x).fst =
        ∫ x in H, (Wkp.value m (ν • A₀ - p) x * fderiv ℝ (φ : _ → ℝ) x e₀ +
          ∑ β : ι, (ν • Wkp.value m (B₀ β)) x *
            fderiv ℝ (φ : _ → ℝ) x (WithLp.toLp 2 ((0 : ℝ), b β))) := by
      obtain ⟨M, _, hM⟩ := ha.bounded
      have hi1 : Integrable (fun x => ⟪shearGrad (a x.snd) (W1p.gradient (Wkp.firstOrder m u₀) x),
          shearGrad (a x.snd) (W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x)⟫_ℝ) μH :=
        integrable_real_inner_of_memLp
          (by simpa only [add_zero] using memLp_shearGrad_shift ha.continuous hM 0 _)
          (by simpa only [add_zero] using memLp_shearGrad_shift ha.continuous hM 0 _)
      have hi2 : Integrable (fun x => Wkp.value m p x *
          (W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x).fst) μH :=
        (Lp.memLp _).integrable_mul
          ((WithLp.fstL 2 ℝ ℝ E).comp_memLp (W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ)))
      rw [← integral_const_mul, ← integral_sub (hi1.const_mul ν) hi2]
      refine integral_congr_ae ?_
      filter_upwards [hgrad_φ, hW0_ae, hall_B] with x hg hW0x hBx
      rw [inner_shearGrad_eq b (a x.snd), hg, hW0x]
      have hfst : (_root_.gradient (φ : _ → ℝ) x).fst = fderiv ℝ (φ : _ → ℝ) x e₀ := by
        rw [← inner_gradient_left, WithLp.prod_inner_apply]; simp [e₀]
      have hsnd : ∀ β : ι, ⟪(_root_.gradient (φ : _ → ℝ) x).snd, b β⟫_ℝ =
          fderiv ℝ (φ : _ → ℝ) x (WithLp.toLp 2 ((0 : ℝ), b β)) := fun β => by
        rw [← inner_gradient_left, WithLp.prod_inner_apply]; simp
      rw [hfst]
      have hsum_eq : ∑ β : ι, (ν • Wkp.value m (B₀ β)) x *
            fderiv ℝ (φ : _ → ℝ) x (WithLp.toLp 2 ((0 : ℝ), b β)) =
          ν * ∑ β : ι, (⟪(W1p.gradient (Wkp.firstOrder m u₀) x).snd, b β⟫_ℝ -
            ⟪a x.snd, b β⟫_ℝ * (W1p.gradient (Wkp.firstOrder m u₀) x).fst) *
            ⟪(_root_.gradient (φ : _ → ℝ) x).snd, b β⟫_ℝ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun β hβ => by rw [hBx β hβ, hsnd β]; ring
      rw [hsum_eq]; ring
    rw [← h_lhs, hcomp', h_rhs]
  have hweak := hasWeakLineDerivOn_normal_of_pairing b (Wkp.value m (ν • A₀ - p)) (Wkp.value m f₀)
    (fun β => ν • Wkp.value m (B₀ β)) (fun β => ν • Wkp.value m (dB₀ β))
    (fun β => ((hdB₀_weak β).const_smul ν).congr_ae
      (Lp.coeFn_smul ν (Wkp.value m (B₀ β))).symm |>.congr_ae_deriv
        (Lp.coeFn_smul ν (Wkp.value m (dB₀ β))).symm)
    hpair
  refine hweak.congr_ae_deriv ?_
  have hall : ∀ᵐ x ∂μH, ∀ β ∈ (Finset.univ : Finset ι),
      (ν • Wkp.value m (dB₀ β)) x = ν * Wkp.value m (dB₀ β) x :=
    (ae_ball_iff (Finset.countable_toSet _)).2 fun β _ =>
      (Lp.coeFn_smul ν (Wkp.value m (dB₀ β))).mono fun x hx => by
        simpa only [Pi.smul_apply, smul_eq_mul] using hx
  filter_upwards [wkp_value_neg_ae m (f₀ + ν • ∑ β : ι, dB₀ β),
    wkp_value_add_ae m f₀ (ν • ∑ β : ι, dB₀ β),
    wkp_value_smul_ae m ν (∑ β : ι, dB₀ β),
    Wkp.value_finsetSum_ae m Finset.univ dB₀, hall] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, Finset.mul_sum]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun β hβ => h5 β hβ

private theorem normal_flux_tang_dt {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (m : ℕ) {a : E → E} (ha : IsBoundedContDiffVec b (m + 1) a)
    {ν : ℝ} {isDirichlet : Bool}
    {f₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 m}
    {f' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 m}
    {g : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 1)}
    {G₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2}
    {G' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2}
    {u₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 1)}
    {u' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 1)}
    {p : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 m}
    {du' : ι → ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 1)}
    {dp : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 m}
    (hsol : IsWeakFlattenedStokes b a ν isDirichlet
      (Wkp.value m f₀) (fun i => Wkp.value m (f' i)) (Wkp.value (m + 1) g) G₀ G'
      (Wkp.firstOrder m u₀) (fun i => Wkp.firstOrder m (u' i)) (Wkp.value m p))
    (hdp : ∀ γ, HasWeakLineDerivOn volume (normalHalfSpace (E := E) 0)
      (Wkp.value m p : _ → ℝ) (Wkp.value m (dp γ) : _ → ℝ) (WithLp.toLp 2 ((0 : ℝ), b γ)))
    (i : ι)
    (hDτ_u' : ∀ β, wkpLineDerivL (Ω := normalHalfSpace (E := E) 0) m
      (WithLp.toLp 2 ((0 : ℝ), b β)) (u' i) = Wkp.lowerOrder m (du' β i))
    {Ai : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 m}
    {Bi dBi : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 m}
    (hAi_ae : ∀ᵐ x ∂volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      Wkp.value m Ai x = (1 + ‖a x.snd‖ ^ 2) * (W1p.gradient (Wkp.firstOrder m (u' i)) x).fst -
        ∑ β : ι, ⟪a x.snd, b β⟫_ℝ * Wkp.value (m + 1) (du' β i) x)
    (hBi_ae : ∀ β, ∀ᵐ x ∂volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      Wkp.value m (Bi β) x = ⟪(W1p.gradient (Wkp.firstOrder m (u' i)) x).snd, b β⟫_ℝ -
        ⟪a x.snd, b β⟫_ℝ * (W1p.gradient (Wkp.firstOrder m (u' i)) x).fst)
    (hdBi_weak : ∀ β, HasWeakLineDerivOn volume (normalHalfSpace (E := E) 0)
      (Wkp.value m (Bi β) : _ → ℝ) (Wkp.value m (dBi β) : _ → ℝ)
      (WithLp.toLp 2 ((0 : ℝ), b β))) :
    HasWeakLineDerivOn volume (normalHalfSpace (E := E) 0)
      (Wkp.value m (ν • Ai + wkpBoundedSMulL (Ω := normalHalfSpace (E := E) 0) m
        ((ha.coord_comp_snd i).of_le (Nat.le_succ m)) p) : _ → ℝ)
      (Wkp.value m (-(f' i + ν • ∑ β : ι, dBi β - dp i)) : _ → ℝ)
      (WithLp.toLp 2 ((1 : ℝ), (0 : E))) := by
  classical
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  let Mai : Wkp volume H 2 m →L[ℝ] Wkp volume H 2 m :=
    wkpBoundedSMulL (Ω := H) m ((ha.coord_comp_snd i).of_le (Nat.le_succ m))
  let B' : ι → Lp ℝ 2 μH := fun β =>
    ν • Wkp.value m (Bi β) - (if β = i then Wkp.value m p else 0)
  let dB' : ι → Lp ℝ 2 μH := fun β =>
    ν • Wkp.value m (dBi β) - (if β = i then Wkp.value m (dp i) else 0)
  have hB'_weak : ∀ β : ι, HasWeakLineDerivOn volume H (B' β : _ → ℝ) (dB' β : _ → ℝ)
      (WithLp.toLp 2 ((0 : ℝ), b β)) := fun β => by
    have h1 := ((hdBi_weak β).const_smul ν).congr_ae
      (Lp.coeFn_smul ν (Wkp.value m (Bi β))).symm |>.congr_ae_deriv
        (Lp.coeFn_smul ν (Wkp.value m (dBi β))).symm
    by_cases hβi : β = i
    · subst hβi
      have hsub := h1.sub (hdp β)
      refine (hsub.congr_ae ?_).congr_ae_deriv ?_
      · dsimp only [B']; simp only [↓reduceIte]
        exact (Lp.coeFn_sub (ν • Wkp.value m (Bi β)) (Wkp.value m p)).symm
      · dsimp only [dB']; simp only [↓reduceIte]
        exact (Lp.coeFn_sub (ν • Wkp.value m (dBi β)) (Wkp.value m (dp β))).symm
    · dsimp only [B', dB']; simp only [hβi, ↓reduceIte, sub_zero]; exact h1
  have hpair : ∀ φ : 𝓓(H, ℝ),
      (∫ x in H, (Wkp.value m (ν • Ai + Mai p) x * fderiv ℝ (φ : _ → ℝ) x e₀ +
        ∑ β : ι, B' β x * fderiv ℝ (φ : _ → ℝ) x (WithLp.toLp 2 ((0 : ℝ), b β)))) =
      ∫ x in H, Wkp.value m (f' i) x * φ x := fun φ => by
    have hcomp' := real_eq_of_add_zero
      (isWeakFlattenedStokes_comp_tang b hsol i (W1p.ofTestFunctionₗ volume H 2 φ)
        (fun _ => W1p.ofTestFunctionₗ_mem_w1p0Submodule φ))
      (integral_halfSpaceTrace_mul_ofTestFunctionₗ (G' i) φ)
    have hgrad_φ : (W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) : _ → WithLp 2 (ℝ × E)) =ᵐ[μH]
        _root_.gradient (φ : WithLp 2 (ℝ × E) → ℝ) := by
      rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae 2 φ
    have hval_φ : (W1p.value (W1p.ofTestFunctionₗ volume H 2 φ) : _ → ℝ) =ᵐ[μH] φ :=
      W1p.value_ofTestFunctionₗ_ae φ
    have hWi_ae : (Wkp.value m (ν • Ai + Mai p) : _ → ℝ) =ᵐ[μH]
        fun x => ν * ((1 + ‖a x.snd‖ ^ 2) * (W1p.gradient (Wkp.firstOrder m (u' i)) x).fst -
          ∑ β : ι, ⟪a x.snd, b β⟫_ℝ * ⟪(W1p.gradient (Wkp.firstOrder m (u' i)) x).snd, b β⟫_ℝ) +
          ⟪a x.snd, b i⟫_ℝ * Wkp.value m p x := by
      have hall_du : ∀ᵐ x ∂μH, ∀ β ∈ (Finset.univ : Finset ι),
          Wkp.value (m + 1) (du' β i) x =
            ⟪(W1p.gradient (Wkp.firstOrder m (u' i)) x).snd, b β⟫_ℝ :=
        (ae_ball_iff (Finset.countable_toSet _)).2 fun β _ => by
          have h1 := value_wkpLineDerivL_eq_inner_gradient m (WithLp.toLp 2 ((0 : ℝ), b β)) (u' i)
          exact h1.mono fun x hx => by
            rw [hDτ_u' β, ← Wkp.value_succ] at hx
            simpa [WithLp.prod_inner_apply] using hx
      filter_upwards [wkp_value_add_ae m (ν • Ai) (Mai p), wkp_value_smul_ae m ν Ai, hAi_ae,
        value_wkpBoundedSMulL_ae (Ω := H) m ((ha.coord_comp_snd i).of_le (Nat.le_succ m)) p,
        hall_du] with x h1 h2 h3 h4 h5
      rw [h1, h2, h3, h4]
      congr 1; congr 1; congr 1
      exact Finset.sum_congr rfl fun β hβ => by rw [h5 β hβ]
    have hall_B' : ∀ᵐ x ∂μH, ∀ β ∈ (Finset.univ : Finset ι),
        B' β x = ν * (⟪(W1p.gradient (Wkp.firstOrder m (u' i)) x).snd, b β⟫_ℝ -
          ⟪a x.snd, b β⟫_ℝ * (W1p.gradient (Wkp.firstOrder m (u' i)) x).fst) -
          (if β = i then Wkp.value m p x else 0) :=
      (ae_ball_iff (Finset.countable_toSet _)).2 fun β _ => by
        by_cases hβi : β = i
        · subst hβi; dsimp only [B']; simp only [↓reduceIte]
          filter_upwards [Lp.coeFn_sub (ν • Wkp.value m (Bi β)) (Wkp.value m p),
            Lp.coeFn_smul ν (Wkp.value m (Bi β)), hBi_ae β] with x h1 h2 h3
          rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3]
        · dsimp only [B']; simp only [hβi, ↓reduceIte, sub_zero]
          filter_upwards [Lp.coeFn_smul ν (Wkp.value m (Bi β)), hBi_ae β] with x h1 h2
          rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    have h_rhs : ∫ x in H, Wkp.value m (f' i) x * W1p.value (W1p.ofTestFunctionₗ volume H 2 φ) x =
        ∫ x in H, Wkp.value m (f' i) x * φ x :=
      integral_congr_ae (hval_φ.mono fun x hx => by dsimp only; rw [hx])
    have h_lhs : ν * (∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient (Wkp.firstOrder m (u' i)) x),
          shearGrad (a x.snd) (W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x)⟫_ℝ) -
        ∫ x in H, Wkp.value m p x *
          (⟪(W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x).snd, b i⟫_ℝ -
            (W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x).fst * ⟪a x.snd, b i⟫_ℝ) =
        ∫ x in H, (Wkp.value m (ν • Ai + Mai p) x * fderiv ℝ (φ : _ → ℝ) x e₀ +
          ∑ β : ι, B' β x * fderiv ℝ (φ : _ → ℝ) x (WithLp.toLp 2 ((0 : ℝ), b β))) := by
      obtain ⟨M, _, hM⟩ := ha.bounded
      have hi1 : Integrable
          (fun x => ⟪shearGrad (a x.snd) (W1p.gradient (Wkp.firstOrder m (u' i)) x),
          shearGrad (a x.snd) (W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x)⟫_ℝ) μH :=
        integrable_real_inner_of_memLp
          (by simpa only [add_zero] using memLp_shearGrad_shift ha.continuous hM 0 _)
          (by simpa only [add_zero] using memLp_shearGrad_shift ha.continuous hM 0 _)
      have hi2 : Integrable (fun x => Wkp.value m p x *
          (⟪(W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x).snd, b i⟫_ℝ -
            (W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x).fst * ⟪a x.snd, b i⟫_ℝ)) μH := by
        have hm1 : MemLp
            (fun x => ⟪(W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x).snd, b i⟫_ℝ) 2 μH :=
          (((innerSL ℝ (b i)).comp (WithLp.sndL 2 ℝ ℝ E)).comp_memLp
            (W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ))).ae_eq
              (Eventually.of_forall fun x => by
                dsimp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
                  WithLp.sndL_apply, innerSL_apply_apply]
                exact real_inner_comm _ _)
        have hm2 : MemLp (fun x => (W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x).fst *
            ⟪a x.snd, b i⟫_ℝ) 2 μH := by
          have hf := (WithLp.fstL 2 ℝ ℝ E).comp_memLp
            (W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ))
          refine (hf.norm.const_mul M).mono'
            (hf.aestronglyMeasurable.mul (((ha.coord_comp_snd i).continuous).aestronglyMeasurable))
            (Eventually.of_forall fun x => ?_)
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm M]
          exact mul_le_mul_of_nonneg_left
            ((abs_real_inner_le_norm (a x.snd) (b i)).trans
              (by rw [b.orthonormal.1 i, mul_one]; exact hM x.snd)) (abs_nonneg _)
        exact (Lp.memLp _).integrable_mul (hm1.sub hm2)
      rw [← integral_const_mul, ← integral_sub (hi1.const_mul ν) hi2]
      refine integral_congr_ae ?_
      filter_upwards [hgrad_φ, hWi_ae, hall_B'] with x hg hWix hB'x
      rw [inner_shearGrad_eq b (a x.snd), hg, hWix]
      have hfst : (_root_.gradient (φ : _ → ℝ) x).fst = fderiv ℝ (φ : _ → ℝ) x e₀ := by
        rw [← inner_gradient_left, WithLp.prod_inner_apply]; simp [e₀]
      have hsnd : ∀ β : ι, ⟪(_root_.gradient (φ : _ → ℝ) x).snd, b β⟫_ℝ =
          fderiv ℝ (φ : _ → ℝ) x (WithLp.toLp 2 ((0 : ℝ), b β)) := fun β => by
        rw [← inner_gradient_left, WithLp.prod_inner_apply]; simp
      rw [hfst]
      have hsum_eq : ∑ β : ι, B' β x * fderiv ℝ (φ : _ → ℝ) x (WithLp.toLp 2 ((0 : ℝ), b β)) =
          ν * (∑ β : ι, (⟪(W1p.gradient (Wkp.firstOrder m (u' i)) x).snd, b β⟫_ℝ -
            ⟪a x.snd, b β⟫_ℝ * (W1p.gradient (Wkp.firstOrder m (u' i)) x).fst) *
            ⟪(_root_.gradient (φ : _ → ℝ) x).snd, b β⟫_ℝ) -
          Wkp.value m p x * ⟪(_root_.gradient (φ : _ → ℝ) x).snd, b i⟫_ℝ := by
        have h1 : ∑ β : ι, B' β x * fderiv ℝ (φ : _ → ℝ) x (WithLp.toLp 2 ((0 : ℝ), b β)) =
            ∑ β : ι, (ν * ((⟪(W1p.gradient (Wkp.firstOrder m (u' i)) x).snd, b β⟫_ℝ -
              ⟪a x.snd, b β⟫_ℝ * (W1p.gradient (Wkp.firstOrder m (u' i)) x).fst) *
              ⟪(_root_.gradient (φ : _ → ℝ) x).snd, b β⟫_ℝ) -
              (if β = i then Wkp.value m p x * ⟪(_root_.gradient (φ : _ → ℝ) x).snd, b i⟫_ℝ
                else 0)) :=
          Finset.sum_congr rfl fun β hβ => by
            rw [hB'x β hβ, hsnd β]
            by_cases hβi : β = i
            · subst hβi; simp only [↓reduceIte, hsnd β]; ring
            · simp only [hβi, ↓reduceIte, sub_zero]; ring
        rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ i]
        simp
      rw [hsum_eq]; ring
    rw [← h_lhs, hcomp', h_rhs]
  have hweak := hasWeakLineDerivOn_normal_of_pairing b (Wkp.value m (ν • Ai + Mai p))
    (Wkp.value m (f' i)) B' dB' hB'_weak hpair
  refine hweak.congr_ae_deriv ?_
  have hall : ∀ᵐ x ∂μH, ∀ β ∈ (Finset.univ : Finset ι),
      dB' β x = ν * Wkp.value m (dBi β) x - (if β = i then Wkp.value m (dp i) x else 0) :=
    (ae_ball_iff (Finset.countable_toSet _)).2 fun β _ => by
      by_cases hβi : β = i
      · subst hβi; dsimp only [dB']; simp only [↓reduceIte]
        filter_upwards [Lp.coeFn_sub (ν • Wkp.value m (dBi β)) (Wkp.value m (dp β)),
          Lp.coeFn_smul ν (Wkp.value m (dBi β))] with x h1 h2
        rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul]
      · dsimp only [dB']; simp only [hβi, ↓reduceIte, sub_zero]
        exact (Lp.coeFn_smul ν (Wkp.value m (dBi β))).mono fun x hx => by
          simpa only [Pi.smul_apply, smul_eq_mul] using hx
  filter_upwards [wkp_value_neg_ae m (f' i + ν • ∑ β : ι, dBi β - dp i),
    wkp_value_sub_ae m (f' i + ν • ∑ β : ι, dBi β) (dp i),
    wkp_value_add_ae m (f' i) (ν • ∑ β : ι, dBi β),
    wkp_value_smul_ae m ν (∑ β : ι, dBi β),
    Wkp.value_finsetSum_ae m Finset.univ dBi, hall] with x h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, h5]
  have hsum : ∑ β : ι, dB' β x =
      ν * (∑ β : ι, Wkp.value m (dBi β) x) - Wkp.value m (dp i) x := by
    calc ∑ β : ι, dB' β x
        = ∑ β : ι, (ν * Wkp.value m (dBi β) x - (if β = i then Wkp.value m (dp i) x else 0)) :=
          Finset.sum_congr rfl fun β hβ => h6 β hβ
      _ = ν * (∑ β : ι, Wkp.value m (dBi β) x) - Wkp.value m (dp i) x := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ i]
          simp
  rw [hsum]; ring

/-- **Normal-derivative recovery at every order `m : ℕ`**: given a weak flattened Stokes solution
`(u₀, u', p) ∈ H^{m+1}(H) × H^m(H)` whose tangential derivatives lie in `H^{m+1}(H) × H^m(H)`,
the solution lifts to `H^{m+2}(H) × H^{m+1}(H)` with a uniform constant independent of any
smallness assumption on `a`. -/
theorem stokes_halfSpace_normal_recovery {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (m : ℕ)
    {a : E → E} (ha : IsBoundedContDiffVec b (m + 1) a)
    {ν : ℝ} (hν : 0 < ν) (isDirichlet : Bool) :
    let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
    ∃ C : ℝ, 0 < C ∧
      ∀ (f₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 m)
        (f' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 m)
        (g : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1))
        (G₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) H 2)
        (G' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) H 2)
        (u₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1))
        (u' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1))
        (p : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 m)
        (du₀ : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1))
        (du' : ι → ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1))
        (dp : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 m),
        IsWeakFlattenedStokes b a ν isDirichlet
          (Wkp.value m f₀) (fun i => Wkp.value m (f' i)) (Wkp.value (m + 1) g) G₀ G'
          (Wkp.firstOrder m u₀) (fun i => Wkp.firstOrder m (u' i)) (Wkp.value m p) →
        (∀ γ, HasWeakLineDerivOn volume H (Wkp.value (m + 1) u₀ : WithLp 2 (ℝ × E) → ℝ)
          (Wkp.value (m + 1) (du₀ γ) : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 ((0 : ℝ), b γ))) →
        (∀ γ i, HasWeakLineDerivOn volume H (Wkp.value (m + 1) (u' i) : WithLp 2 (ℝ × E) → ℝ)
          (Wkp.value (m + 1) (du' γ i) : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 ((0 : ℝ), b γ))) →
        (∀ γ, HasWeakLineDerivOn volume H (Wkp.value m p : WithLp 2 (ℝ × E) → ℝ)
          (Wkp.value m (dp γ) : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 ((0 : ℝ), b γ))) →
        ∃ (U₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 2))
          (U' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 2))
          (P : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1)),
          Wkp.lowerOrder (m + 1) U₀ = u₀ ∧
          (∀ i, Wkp.lowerOrder (m + 1) (U' i) = u' i) ∧
          Wkp.lowerOrder m P = p ∧
          (‖U₀‖ + ∑ i, ‖U' i‖) + ‖P‖ ≤
            C * ((‖f₀‖ + ∑ i, ‖f' i‖) + ‖g‖ + (‖u₀‖ + ∑ i, ‖u' i‖) + ‖p‖ +
              (∑ γ, ‖du₀ γ‖) + (∑ γ, ∑ i, ‖du' γ i‖) + (∑ γ, ‖dp γ‖)) := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  have ha_coord : ∀ β : ι, IsBoundedContDiff (m + 1)
      (fun x : WithLp 2 (ℝ × E) => ⟪a x.snd, b β⟫_ℝ) := fun β => ha.coord_comp_snd β
  have hs_bcd : IsBoundedContDiff (m + 1) (fun x : WithLp 2 (ℝ × E) => 1 + ‖a x.snd‖ ^ 2) :=
    ha.one_add_norm_sq_comp_snd
  let Ma : ι → Wkp volume H 2 m →L[ℝ] Wkp volume H 2 m :=
    fun β => wkpBoundedSMulL (Ω := H) m ((ha_coord β).of_le (Nat.le_succ m))
  let Mda : ι → ι → Wkp volume H 2 m →L[ℝ] Wkp volume H 2 m :=
    fun γ β => wkpBoundedSMulL (Ω := H) m ((ha_coord β).deriv (WithLp.toLp 2 ((0 : ℝ), b γ)))
  let Ms : Wkp volume H 2 m →L[ℝ] Wkp volume H 2 m :=
    wkpBoundedSMulL (Ω := H) m (hs_bcd.of_le (Nat.le_succ m))
  let Mds : ι → Wkp volume H 2 m →L[ℝ] Wkp volume H 2 m :=
    fun γ => wkpBoundedSMulL (Ω := H) m (hs_bcd.deriv (WithLp.toLp 2 ((0 : ℝ), b γ)))
  let Dt : Wkp volume H 2 (m + 1) →L[ℝ] Wkp volume H 2 m := wkpLineDerivL (Ω := H) m e₀
  let Dτ : ι → Wkp volume H 2 (m + 1) →L[ℝ] Wkp volume H 2 m :=
    fun γ => wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b γ))
  obtain ⟨Cr, hCr0, hCr⟩ := exists_wkp_reassemble_bound (Ω := H) (halfSpaceBasis b) m
  obtain ⟨Calg, hCalg0, hCalg⟩ := normal_recovery_algebraic_lift b m ha hν
  let Kcoeff : ℝ := ‖Ms‖ + (∑ γ : ι, ‖Mds γ‖) + (∑ β : ι, ‖Ma β‖) +
    (∑ γ : ι, ∑ β : ι, ‖Mda γ β‖) + 1
  let Kder : ℝ := ‖Dt‖ + (∑ γ : ι, ‖Dτ γ‖) + 1
  let n : ℝ := (Fintype.card ι : ℝ)
  let KW : ℝ := Cr * (1 + ν * (5 * Kcoeff * Kder + Kder + 3 * Kcoeff * Kder) +
    (1 + (1 + n) * Kcoeff) + (2 + n * Kcoeff)) + 1
  let C : ℝ := Calg * (1 + KW) + 1
  have hKcoeff_pos : 0 < Kcoeff := by
    have h1 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (Mds γ)
    have h2 := Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => norm_nonneg (Ma β)
    have h3 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) =>
      Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => norm_nonneg (Mda γ β)
    have := norm_nonneg Ms; linarith
  have hKder_pos : 0 < Kder := by
    have h1 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (Dτ γ)
    have := norm_nonneg Dt; linarith
  have hKW_pos : 0 < KW := by positivity
  refine ⟨C, by positivity, fun f₀ f' g G₀ G' u₀ u' p du₀ du' dp hsol hdu₀ hdu' hdp => ?_⟩
  let R := (‖f₀‖ + ∑ i : ι, ‖f' i‖) + ‖g‖ + (‖u₀‖ + ∑ i : ι, ‖u' i‖) + ‖p‖ +
    (∑ γ : ι, ‖du₀ γ‖) + (∑ γ : ι, ∑ i : ι, ‖du' γ i‖) + (∑ γ : ι, ‖dp γ‖)
  have hR_nn : 0 ≤ R := by
    dsimp only [R]
    have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (f' i)
    have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (u' i)
    have h3 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (du₀ γ)
    have h4 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) =>
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (du' γ i)
    have h5 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (dp γ)
    linarith only [norm_nonneg f₀, norm_nonneg g, norm_nonneg u₀, norm_nonneg p, h1, h2, h3, h4, h5]
  have hDτ_u₀ : ∀ β, Dτ β u₀ = Wkp.lowerOrder m (du₀ β) := fun β =>
    (eq_wkpLineDerivL_of_hasWeakLineDerivOn
      (by simpa only [← Wkp.value_succ] using hdu₀ β)).symm
  have hDτ_u' : ∀ β i, Dτ β (u' i) = Wkp.lowerOrder m (du' β i) := fun β i =>
    (eq_wkpLineDerivL_of_hasWeakLineDerivOn
      (by simpa only [← Wkp.value_succ] using hdu' β i)).symm
  let Bfun : (Wkp volume H 2 (m + 1)) → ι → Wkp volume H 2 m :=
    fun u β => Dτ β u - Ma β (Dt u)
  let dBfun : (Wkp volume H 2 (m + 1)) → (ι → Wkp volume H 2 (m + 1)) → ι → ι → Wkp volume H 2 m :=
    fun u du γ β => Dτ γ (du β) - (Ma β (Dt (du γ)) + Mda γ β (Dt u))
  have hdBfun_weak : ∀ (u : Wkp volume H 2 (m + 1)) (du : ι → Wkp volume H 2 (m + 1)),
      (∀ γ, HasWeakLineDerivOn volume H (Wkp.value (m + 1) u : _ → ℝ)
        (Wkp.value (m + 1) (du γ) : _ → ℝ) (WithLp.toLp 2 ((0 : ℝ), b γ))) →
      ∀ γ β, HasWeakLineDerivOn volume H (Wkp.value m (Bfun u β) : _ → ℝ)
        (Wkp.value m (dBfun u du γ β) : _ → ℝ) (WithLp.toLp 2 ((0 : ℝ), b γ)) :=
      fun u du hdu γ β => by
    have hDτ_eq : Dτ β u = Wkp.lowerOrder m (du β) :=
      (eq_wkpLineDerivL_of_hasWeakLineDerivOn
        (by simpa only [← Wkp.value_succ] using hdu β)).symm
    have h1 : HasWeakLineDerivOn volume H (Wkp.value m (Dτ β u) : _ → ℝ)
        (Wkp.value m (Dτ γ (du β)) : _ → ℝ) (WithLp.toLp 2 ((0 : ℝ), b γ)) := by
      rw [hDτ_eq, ← Wkp.value_succ]
      exact hasWeakLineDerivOn_wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b γ)) (du β)
    have h2 : HasWeakLineDerivOn volume H (Wkp.value m (Ma β (Dt u)) : _ → ℝ)
        (Wkp.value m (Ma β (Dt (du γ)) + Mda γ β (Dt u)) : _ → ℝ) (WithLp.toLp 2 ((0 : ℝ), b γ)) :=
      hasWeakLineDerivOn_wkpBoundedSMulL (ha_coord β)
        (hasWeakLineDerivOn_wkpLineDerivL_of_hasWeakLineDerivOn (hdu γ))
    exact ((h1.sub h2).congr_ae (wkp_value_sub_ae m (Dτ β u) (Ma β (Dt u))).symm).congr_ae_deriv
      (wkp_value_sub_ae m (Dτ γ (du β)) (Ma β (Dt (du γ)) + Mda γ β (Dt u))).symm
  let Afun : (Wkp volume H 2 (m + 1)) → Wkp volume H 2 m :=
    fun u => Ms (Dt u) - ∑ β : ι, Ma β (Dτ β u)
  let dAfun : (Wkp volume H 2 (m + 1)) → (ι → Wkp volume H 2 (m + 1)) → ι → Wkp volume H 2 m :=
    fun u du γ => (Ms (Dt (du γ)) + Mds γ (Dt u)) -
      ∑ β : ι, (Ma β (Dτ γ (du β)) + Mda γ β (Dτ β u))
  have hdAfun_weak : ∀ (u : Wkp volume H 2 (m + 1)) (du : ι → Wkp volume H 2 (m + 1)),
      (∀ γ, HasWeakLineDerivOn volume H (Wkp.value (m + 1) u : _ → ℝ)
        (Wkp.value (m + 1) (du γ) : _ → ℝ) (WithLp.toLp 2 ((0 : ℝ), b γ))) →
      ∀ γ, HasWeakLineDerivOn volume H (Wkp.value m (Afun u) : _ → ℝ)
        (Wkp.value m (dAfun u du γ) : _ → ℝ) (WithLp.toLp 2 ((0 : ℝ), b γ)) := fun u du hdu γ => by
    have h1 : HasWeakLineDerivOn volume H (Wkp.value m (Ms (Dt u)) : _ → ℝ)
        (Wkp.value m (Ms (Dt (du γ)) + Mds γ (Dt u)) : _ → ℝ) (WithLp.toLp 2 ((0 : ℝ), b γ)) :=
      hasWeakLineDerivOn_wkpBoundedSMulL hs_bcd
        (hasWeakLineDerivOn_wkpLineDerivL_of_hasWeakLineDerivOn (hdu γ))
    have h2 : HasWeakLineDerivOn volume H
        (Wkp.value m (∑ β : ι, Ma β (Dτ β u)) : _ → ℝ)
        (Wkp.value m (∑ β : ι, (Ma β (Dτ γ (du β)) + Mda γ β (Dτ β u))) : _ → ℝ)
        (WithLp.toLp 2 ((0 : ℝ), b γ)) := by
      have hterm : ∀ β ∈ (Finset.univ : Finset ι),
          HasWeakLineDerivOn volume H (Wkp.value m (Ma β (Dτ β u)) : _ → ℝ)
            (Wkp.value m (Ma β (Dτ γ (du β)) + Mda γ β (Dτ β u)) : _ → ℝ)
            (WithLp.toLp 2 ((0 : ℝ), b γ)) := fun β _ => by
        have hDτ_eq : Dτ β u = Wkp.lowerOrder m (du β) :=
          (eq_wkpLineDerivL_of_hasWeakLineDerivOn
            (by simpa only [← Wkp.value_succ] using hdu β)).symm
        have hd : HasWeakLineDerivOn volume H (Wkp.value m (Dτ β u) : _ → ℝ)
            (Wkp.value m (Dτ γ (du β)) : _ → ℝ) (WithLp.toLp 2 ((0 : ℝ), b γ)) := by
          rw [hDτ_eq, ← Wkp.value_succ]
          exact hasWeakLineDerivOn_wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b γ)) (du β)
        exact hasWeakLineDerivOn_wkpBoundedSMulL (ha_coord β) hd
      exact ((HasWeakLineDerivOn.sum Finset.univ hterm).congr_ae
        ((Wkp.value_finsetSum_ae m Finset.univ (fun β => Ma β (Dτ β u))).mono
          fun _ hx => hx.symm)).congr_ae_deriv
        ((Wkp.value_finsetSum_ae m Finset.univ
          (fun β => Ma β (Dτ γ (du β)) + Mda γ β (Dτ β u))).mono fun _ hx => hx.symm)
    exact ((h1.sub h2).congr_ae
      (wkp_value_sub_ae m (Ms (Dt u)) (∑ β : ι, Ma β (Dτ β u))).symm).congr_ae_deriv
      (wkp_value_sub_ae m (Ms (Dt (du γ)) + Mds γ (Dt u))
        (∑ β : ι, (Ma β (Dτ γ (du β)) + Mda γ β (Dτ β u)))).symm
  have hAfun_ae : ∀ (u : Wkp volume H 2 (m + 1)) (du : ι → Wkp volume H 2 (m + 1)),
      (∀ β, Dτ β u = Wkp.lowerOrder m (du β)) →
      ∀ᵐ x ∂μH, Wkp.value m (Afun u) x =
        (1 + ‖a x.snd‖ ^ 2) * (W1p.gradient (Wkp.firstOrder m u) x).fst -
        ∑ β : ι, ⟪a x.snd, b β⟫_ℝ * Wkp.value (m + 1) (du β) x := fun u du hDτ => by
    have hall : ∀ᵐ x ∂μH, ∀ β ∈ (Finset.univ : Finset ι),
        Wkp.value m (Ma β (Dτ β u)) x = ⟪a x.snd, b β⟫_ℝ * Wkp.value (m + 1) (du β) x :=
      (ae_ball_iff (Finset.countable_toSet _)).2 fun β _ =>
        (value_wkpBoundedSMulL_ae (Ω := H) m ((ha_coord β).of_le (Nat.le_succ m)) (Dτ β u)).mono
          fun x hx => by rw [hx, hDτ β, ← Wkp.value_succ]
    filter_upwards [wkp_value_sub_ae m (Ms (Dt u)) (∑ β : ι, Ma β (Dτ β u)),
      Wkp.value_finsetSum_ae m Finset.univ (fun β => Ma β (Dτ β u)),
      value_wkpBoundedSMulL_ae (Ω := H) m (hs_bcd.of_le (Nat.le_succ m)) (Dt u),
      value_wkpLineDerivL_eq_inner_gradient m e₀ u, hall] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4]
    have hfst : ⟪W1p.gradient (Wkp.firstOrder m u) x, e₀⟫_ℝ =
        (W1p.gradient (Wkp.firstOrder m u) x).fst := by simp [WithLp.prod_inner_apply, e₀]
    rw [hfst]
    congr 1
    exact Finset.sum_congr rfl fun β hβ => h5 β hβ
  have hBfun_ae : ∀ (u : Wkp volume H 2 (m + 1)) (β : ι),
      ∀ᵐ x ∂μH, Wkp.value m (Bfun u β) x =
        ⟪(W1p.gradient (Wkp.firstOrder m u) x).snd, b β⟫_ℝ -
        ⟪a x.snd, b β⟫_ℝ * (W1p.gradient (Wkp.firstOrder m u) x).fst := fun u β => by
    filter_upwards [wkp_value_sub_ae m (Dτ β u) (Ma β (Dt u)),
      value_wkpLineDerivL_eq_inner_gradient m (WithLp.toLp 2 ((0 : ℝ), b β)) u,
      value_wkpBoundedSMulL_ae (Ω := H) m ((ha_coord β).of_le (Nat.le_succ m)) (Dt u),
      value_wkpLineDerivL_eq_inner_gradient m e₀ u] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    simp [WithLp.prod_inner_apply, e₀]
  let W₀_m : Wkp volume H 2 m := ν • Afun u₀ - p
  let W'_m : ι → Wkp volume H 2 m := fun i => ν • Afun (u' i) + Ma i p
  let dW₀_t : Wkp volume H 2 m := -(f₀ + ν • ∑ β : ι, dBfun u₀ du₀ β β)
  let dW'_t : ι → Wkp volume H 2 m := fun i =>
    -(f' i + ν • ∑ β : ι, dBfun (u' i) (fun γ => du' γ i) β β - dp i)
  let dW₀_τ : ι → Wkp volume H 2 m := fun γ => ν • dAfun u₀ du₀ γ - dp γ
  let dW'_τ : ι → ι → Wkp volume H 2 m := fun i γ =>
    ν • dAfun (u' i) (fun δ => du' δ i) γ + (Ma i (dp γ) + Mda γ i p)
  have hW₀_dt : HasWeakLineDerivOn volume H (Wkp.value m W₀_m : _ → ℝ)
      (Wkp.value m dW₀_t : _ → ℝ) e₀ :=
    normal_flux_zero_dt b m ha hsol hDτ_u₀ (hAfun_ae u₀ du₀ hDτ_u₀) (hBfun_ae u₀)
      (fun β => hdBfun_weak u₀ du₀ hdu₀ β β)
  have hW'_dt : ∀ i : ι, HasWeakLineDerivOn volume H (Wkp.value m (W'_m i) : _ → ℝ)
      (Wkp.value m (dW'_t i) : _ → ℝ) e₀ := fun i =>
    normal_flux_tang_dt b m ha hsol hdp i (fun β => hDτ_u' β i)
      (hAfun_ae (u' i) (fun γ => du' γ i) (fun β => hDτ_u' β i)) (hBfun_ae (u' i))
      (fun β => hdBfun_weak (u' i) (fun γ => du' γ i) (fun γ => hdu' γ i) β β)
  have hW₀_dτ : ∀ γ : ι, HasWeakLineDerivOn volume H (Wkp.value m W₀_m : _ → ℝ)
      (Wkp.value m (dW₀_τ γ) : _ → ℝ) (WithLp.toLp 2 ((0 : ℝ), b γ)) := fun γ => by
    have h1 := ((hdAfun_weak u₀ du₀ hdu₀ γ).const_smul ν).sub (hdp γ)
    refine (h1.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [wkp_value_sub_ae m (ν • Afun u₀) p, wkp_value_smul_ae m ν (Afun u₀)]
        with x h1 h2; rw [h1, h2]; rfl
    · filter_upwards [wkp_value_sub_ae m (ν • dAfun u₀ du₀ γ) (dp γ),
        wkp_value_smul_ae m ν (dAfun u₀ du₀ γ)] with x h1 h2; rw [h1, h2]; rfl
  have hW'_dτ : ∀ i γ : ι, HasWeakLineDerivOn volume H (Wkp.value m (W'_m i) : _ → ℝ)
      (Wkp.value m (dW'_τ i γ) : _ → ℝ) (WithLp.toLp 2 ((0 : ℝ), b γ)) := fun i γ => by
    have h1 := ((hdAfun_weak (u' i) (fun δ => du' δ i) (fun δ => hdu' δ i) γ).const_smul ν).add
      (hasWeakLineDerivOn_wkpBoundedSMulL (ha_coord i) (hdp γ))
    refine (h1.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [wkp_value_add_ae m (ν • Afun (u' i)) (Ma i p),
        wkp_value_smul_ae m ν (Afun (u' i))] with x h1 h2; rw [h1, h2]; rfl
    · filter_upwards [wkp_value_add_ae m (ν • dAfun (u' i) (fun δ => du' δ i) γ)
          (Ma i (dp γ) + Mda γ i p),
        wkp_value_smul_ae m ν (dAfun (u' i) (fun δ => du' δ i) γ)] with x h1 h2; rw [h1, h2]; rfl
  obtain ⟨W₀_lift, hW₀_val, hW₀_norm⟩ :=
    hCr (Wkp.value m W₀_m) (Option.elim' dW₀_t dW₀_τ) fun k => by
    cases k with
    | none => simpa [halfSpaceBasis_none, e₀] using hW₀_dt
    | some γ => simpa [halfSpaceBasis_some] using hW₀_dτ γ
  have hW'_ex : ∀ i : ι, ∃ W : Wkp volume H 2 (m + 1),
      Wkp.value (m + 1) W = Wkp.value m (W'_m i) ∧
      ‖W‖ ≤ Cr * (‖W'_m i‖ + ‖dW'_t i‖ + ∑ γ : ι, ‖dW'_τ i γ‖) := fun i => by
    obtain ⟨W, hWv, hWn⟩ :=
      hCr (Wkp.value m (W'_m i)) (Option.elim' (dW'_t i) (dW'_τ i)) fun k => by
      cases k with
      | none => simpa [halfSpaceBasis_none, e₀] using hW'_dt i
      | some γ => simpa [halfSpaceBasis_some] using hW'_dτ i γ
    rw [Fintype.sum_option] at hWn
    simp only [Option.elim'_none, Option.elim'_some] at hWn
    refine ⟨W, hWv, hWn.trans (mul_le_mul_of_nonneg_left ?_ hCr0.le)⟩
    have hv := Wkp.norm_value_le m (W'_m i); linarith only [hv]
  choose W'_lift hW'_val hW'_norm using hW'_ex
  have hW₀_ae_alg : ∀ᵐ x ∂μH, Wkp.value (m + 1) W₀_lift x =
      ν * ((1 + ‖a x.snd‖ ^ 2) * (W1p.gradient (Wkp.firstOrder m u₀) x).fst -
        ∑ β : ι, ⟪a x.snd, b β⟫_ℝ * Wkp.value (m + 1) (du₀ β) x) - Wkp.value m p x := by
    rw [hW₀_val]
    filter_upwards [wkp_value_sub_ae m (ν • Afun u₀) p, wkp_value_smul_ae m ν (Afun u₀),
      hAfun_ae u₀ du₀ hDτ_u₀] with x h1 h2 h3; rw [h1, h2, h3]
  have hW'_ae_alg : ∀ i : ι, ∀ᵐ x ∂μH, Wkp.value (m + 1) (W'_lift i) x =
      ν * ((1 + ‖a x.snd‖ ^ 2) * (W1p.gradient (Wkp.firstOrder m (u' i)) x).fst -
        ∑ β : ι, ⟪a x.snd, b β⟫_ℝ * Wkp.value (m + 1) (du' β i) x) +
        ⟪a x.snd, b i⟫_ℝ * Wkp.value m p x := fun i => by
    rw [hW'_val i]
    filter_upwards [wkp_value_add_ae m (ν • Afun (u' i)) (Ma i p),
      wkp_value_smul_ae m ν (Afun (u' i)),
      hAfun_ae (u' i) (fun γ => du' γ i) (fun β => hDτ_u' β i),
      value_wkpBoundedSMulL_ae (Ω := H) m ((ha_coord i).of_le (Nat.le_succ m)) p]
      with x h1 h2 h3 h4; rw [h1, h2, h3, h4]
  obtain ⟨U₀, U', P, hU₀_low, hU'_low, hP_low, hU_alg⟩ :=
    hCalg g u₀ u' p du₀ du' W₀_lift W'_lift hdu₀ hdu'
      ((isWeakFlattenedStokes_iff ..).mp hsol).2.2 hW₀_ae_alg hW'_ae_alg
  rw [Fintype.sum_option] at hW₀_norm
  simp only [Option.elim'_none, Option.elim'_some] at hW₀_norm
  have hW₀_norm' : ‖W₀_lift‖ ≤ Cr * (‖W₀_m‖ + (‖dW₀_t‖ + ∑ γ : ι, ‖dW₀_τ γ‖)) := by
    refine hW₀_norm.trans (mul_le_mul_of_nonneg_left ?_ hCr0.le)
    have hv := Wkp.norm_value_le m W₀_m; linarith only [hv]
  have hW_total : ‖W₀_lift‖ + ∑ i : ι, ‖W'_lift i‖ ≤ KW * R :=
    normal_flux_norm_bound Ma Mda Ms Mds Dt Dτ hν hCr0 f₀ p f' dp g u₀ u' du₀ du'
      ‖W₀_lift‖ (fun i => ‖W'_lift i‖) hW₀_norm' hW'_norm
  refine ⟨U₀, U', P, hU₀_low, hU'_low, hP_low, ?_⟩
  have hR_alg : ‖g‖ + (‖u₀‖ + ∑ i : ι, ‖u' i‖) + (∑ γ : ι, ‖du₀ γ‖) +
      (∑ γ : ι, ∑ i : ι, ‖du' γ i‖) + (‖W₀_lift‖ + ∑ i : ι, ‖W'_lift i‖) ≤ (1 + KW) * R := by
    have hrest : ‖g‖ + (‖u₀‖ + ∑ i : ι, ‖u' i‖) + (∑ γ : ι, ‖du₀ γ‖) +
        (∑ γ : ι, ∑ i : ι, ‖du' γ i‖) ≤ R := by
      dsimp only [R]
      have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (f' i)
      have h5 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) => norm_nonneg (dp γ)
      linarith only [norm_nonneg f₀, norm_nonneg p, h1, h5]
    linarith only [hrest, hW_total]
  calc (‖U₀‖ + ∑ i : ι, ‖U' i‖) + ‖P‖
      ≤ Calg * ((1 + KW) * R) := hU_alg.trans (mul_le_mul_of_nonneg_left hR_alg hCalg0.le)
    _ = (Calg * (1 + KW)) * R := by ring
    _ ≤ C * R := mul_le_mul_of_nonneg_right (by linarith) hR_nn

end NormalRecovery

end TauCeti.PDE
