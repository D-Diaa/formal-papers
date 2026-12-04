/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.NeumannSpectrum.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import PaperLib.Analysis.PDE.NeumannSemigroup.Regularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Essential Boundedness of Neumann Eigenfunctions on Bounded Lipschitz Domains

Proves that every weak Neumann eigenfunction `u ∈ W^{1,2}(Ω)` on a nonempty bounded Lipschitz
domain `Ω ⊆ ℝ^n` (`1 ≤ n`) is essentially bounded (`∃ M ≥ 0, ∀ᵐ x ∈ Ω, |u(x)| ≤ M`).

The proof runs a finite-step Moser–Sobolev `L^p` bootstrap using the `C¹` truncated power
test functions `s ↦ ∫_0^s (r + 1) (min |t| M)^r dt` together with the subcritical Lipschitz
Sobolev embedding `W^{1,2}(Ω) ↪ L^{2(n+1)/n}(Ω)`
(`TauCeti.W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith`),
iterating until `u ∈ L^q(Ω)` with `n < 2 q`, and then invoking boundary continuity of the
`L^q`-Neumann resolvent (`TauCeti.PDE.neumannResolventToContinuous_ae_w1p`).

## Main declarations

* `TauCeti.PDE.exists_ae_abs_le_of_neumann_eigenfunction`: essential boundedness of weak Neumann
  eigenfunctions on nonempty bounded Lipschitz domains.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Bornology Filter _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

section EigenfunctionBoundedness

variable {n : ℕ}

/-- Smooth (`C¹`) truncated power antiderivative `s ↦ ∫_0^s (r + 1) (min |t| M)^r dt` for `r ≥ 0`
and `M > 0`, used as a globally Lipschitz Moser test function in `W^{1,2}(Ω)`. -/
private def truncPow (r M s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, (r + 1) * (min |t| M) ^ r

private theorem continuous_truncPowIntegrand {r M : ℝ} (hr : 0 ≤ r) :
    Continuous fun t : ℝ ↦ (r + 1) * (min |t| M) ^ r := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [Real.rpow_zero, mul_one]
    exact continuous_const
  · refine continuous_const.mul
      ((continuous_abs.min continuous_const).rpow_const fun _ ↦ Or.inr hr)

private theorem hasDerivAt_truncPow {r M : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    HasDerivAt (truncPow r M) ((r + 1) * (min |s| M) ^ r) s :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_truncPowIntegrand hr).intervalIntegrable 0 s)
    ((continuous_truncPowIntegrand hr).stronglyMeasurableAtFilter volume (𝓝 s))
    (continuous_truncPowIntegrand hr).continuousAt

private theorem deriv_truncPow {r M : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    deriv (truncPow r M) s = (r + 1) * (min |s| M) ^ r :=
  (hasDerivAt_truncPow hr s).deriv

private theorem contDiff_truncPow {r M : ℝ} (hr : 0 ≤ r) :
    ContDiff ℝ 1 (truncPow r M) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_truncPow hr s).differentiableAt, ?_⟩
  have h : deriv (truncPow r M) = fun s ↦ (r + 1) * (min |s| M) ^ r :=
    funext (deriv_truncPow hr)
  rw [h]
  exact continuous_truncPowIntegrand hr

private theorem truncPow_zero (r M : ℝ) : truncPow r M 0 = 0 :=
  intervalIntegral.integral_same

private theorem nnnorm_deriv_truncPow_le {r M : ℝ} (hr : 0 ≤ r) (hM : 0 < M) (t : ℝ) :
    ‖deriv (truncPow r M) t‖₊ ≤ Real.toNNReal ((r + 1) * M ^ r) := by
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity),
    deriv_truncPow hr t, Real.norm_of_nonneg (by
      have hmin : 0 ≤ min |t| M := le_min (abs_nonneg t) hM.le
      positivity)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (le_min (abs_nonneg t) hM.le) (min_le_right _ _) hr) (by linarith)

private theorem deriv_truncPow_sq_le {r M : ℝ} (hr : 0 ≤ r) (hM : 0 < M) (t : ℝ) :
    (deriv (truncPow r M) t) ^ 2 ≤ (r + 1) * deriv (truncPow (2 * r) M) t := by
  rw [deriv_truncPow hr t, deriv_truncPow (by linarith) t]
  have hmin : 0 ≤ min |t| M := le_min (abs_nonneg t) hM.le
  have hpow : ((min |t| M) ^ r) ^ 2 = (min |t| M) ^ (2 * r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmin]
    congr 1; ring
  have hcoeff : (r + 1) ^ 2 ≤ (r + 1) * (2 * r + 1) := by nlinarith
  calc ((r + 1) * (min |t| M) ^ r) ^ 2
      = (r + 1) ^ 2 * ((min |t| M) ^ r) ^ 2 := by ring
    _ = (r + 1) ^ 2 * (min |t| M) ^ (2 * r) := by rw [hpow]
    _ ≤ ((r + 1) * (2 * r + 1)) * (min |t| M) ^ (2 * r) :=
        mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hmin _)
    _ = (r + 1) * ((2 * r + 1) * (min |t| M) ^ (2 * r)) := by ring

private theorem abs_truncPow_le {r M : ℝ} (hr : 0 ≤ r) (hM : 0 < M) (s : ℝ) :
    |truncPow r M s| ≤ (r + 1) * |s| ^ (r + 1) := by
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) s, ‖(r + 1) * (min |t| M) ^ r‖ ≤ (r + 1) * |s| ^ r := by
    intro t ht
    have hmin : 0 ≤ min |t| M := le_min (abs_nonneg t) hM.le
    rw [Real.norm_of_nonneg (by positivity)]
    have hts : |t| ≤ |s| := by
      rcases le_or_gt 0 s with hs | hs
      · rw [Set.uIoc_of_le hs] at ht
        rw [abs_of_pos ht.1, abs_of_nonneg hs]
        exact ht.2
      · rw [Set.uIoc_of_ge hs.le] at ht
        rw [abs_of_nonpos ht.2, abs_of_neg hs]
        linarith [ht.1]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hmin ((min_le_left _ _).trans hts) hr) (by linarith)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, sub_zero] at hle
  have hpow : |s| ^ r * |s| = |s| ^ (r + 1) := by
    by_cases hs0 : s = 0
    · subst hs0; simp [Real.zero_rpow (by linarith : r + 1 ≠ 0)]
    · rw [Real.rpow_add_one (abs_pos.mpr hs0).ne']
  calc |truncPow r M s| ≤ (r + 1) * |s| ^ r * |s| := hle
    _ = (r + 1) * |s| ^ (r + 1) := by rw [mul_assoc, hpow]

private theorem truncPow_neg (r M s : ℝ) : truncPow r M (-s) = -truncPow r M s := by
  unfold truncPow
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := s)
    (fun t ↦ (r + 1) * (min |t| M) ^ r)
  simp only [neg_zero, abs_neg] at h
  rw [intervalIntegral.integral_symm (-s) 0, ← h]

private theorem min_rpow_le_abs_truncPow {r M : ℝ} (hr : 0 ≤ r) (hM : 0 < M) (s : ℝ) :
    (min |s| M) ^ (r + 1) ≤ |truncPow r M s| := by
  suffices hnonneg : ∀ t : ℝ, 0 ≤ t → (min t M) ^ (r + 1) ≤ truncPow r M t by
    rcases le_or_gt 0 s with hs | hs
    · have h := hnonneg s hs
      rw [abs_of_nonneg hs]
      exact h.trans (le_abs_self _)
    · have h := hnonneg (-s) (by linarith)
      rw [abs_of_neg hs]
      calc (min (-s) M) ^ (r + 1) ≤ truncPow r M (-s) := h
        _ ≤ |truncPow r M (-s)| := le_abs_self _
        _ = |truncPow r M s| := by rw [truncPow_neg, abs_neg]
  intro t ht
  set a : ℝ := min t M
  have ha0 : 0 ≤ a := le_min ht hM.le
  have hat : a ≤ t := min_le_left t M
  have hsplit : truncPow r M t =
      (∫ x in (0 : ℝ)..a, (r + 1) * (min |x| M) ^ r) +
        ∫ x in a..t, (r + 1) * (min |x| M) ^ r := by
    unfold truncPow
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_truncPowIntegrand hr).intervalIntegrable 0 a)
      ((continuous_truncPowIntegrand hr).intervalIntegrable a t)).symm
  have htail : 0 ≤ ∫ x in a..t, (r + 1) * (min |x| M) ^ r :=
    intervalIntegral.integral_nonneg hat fun x _ ↦ by
      have hmin : 0 ≤ min |x| M := le_min (abs_nonneg x) hM.le
      positivity
  have hhead : ∫ x in (0 : ℝ)..a, (r + 1) * (min |x| M) ^ r = a ^ (r + 1) := by
    have hcongr : ∫ x in (0 : ℝ)..a, (r + 1) * (min |x| M) ^ r =
        ∫ x in (0 : ℝ)..a, (r + 1) * x ^ r := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le ha0] at hx
      have habs : |x| = x := abs_of_nonneg hx.1
      have hleM : x ≤ M := hx.2.trans (min_le_right t M)
      rw [habs, min_eq_left hleM]
    rw [hcongr, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < r)),
      Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero]
    field_simp [show r + 1 ≠ 0 by linarith]
  linarith

/-- Subcritical Lipschitz Sobolev embedding `W^{1,2}(Ω) ↪ L^{2(n+1)/n}(Ω)` on any nonempty bounded
Lipschitz domain `Ω ⊆ ℝ^n` (`1 ≤ n`). -/
private theorem exists_subcritical_sobolev_bound (hn : 1 ≤ n)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hlip : (Ω : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain E) :
    let s : ℝ≥0 := (2 * ((n : ℝ≥0) + 1)) / (n : ℝ≥0)
    ∃ C : ℝ≥0, ∀ u : W1p volume Ω 2,
      eLpNorm (W1p.value u) (s : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≤
        (C : ℝ≥0∞) * ‖u‖ₑ := by
  intro s
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  have hfr : (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hcl : IsClosed (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [← closure_subset_iff_isClosed, closure_eq_self_union_frontier, h, union_empty]
    rcases isClopen_iff.mp ⟨hcl, Ω.isOpen⟩ with hbot | htop
    · exact hne.ne_empty hbot
    · rw [htop] at hbd
      obtain ⟨x, hx⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
      obtain ⟨R, hR⟩ := hbd.subset_ball 0
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmem : ((max R 0 + 1) / ‖x‖) • x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R :=
        hR (mem_univ _)
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hpos.ne'] at hmem
      linarith [le_max_left R 0]
  obtain ⟨x₀, hx₀⟩ := hfr
  obtain ⟨e, -, -, -, -, -, -⟩ :=
    Set.isLipschitzDomain_iff_exists_mem_normalCylinder.mp hlip x₀ hx₀
  let Ω' : Opens (WithLp 2 (ℝ × E)) := ⟨e.symm ⁻¹' Ω, Ω.isOpen.preimage e.symm.continuous⟩
  have hΩ'_eq : (Ω' : Set (WithLp 2 (ℝ × E))) = e '' (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    ext z
    exact ⟨fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩,
      fun ⟨x, hx, hxz⟩ ↦ by simpa [Ω', ← hxz] using hx⟩
  have hΩ'_lip : (Ω' : Set (WithLp 2 (ℝ × E))).IsLipschitzDomain E := by
    rw [hΩ'_eq]; exact hlip.image e
  have hΩ'_bd : IsBounded (Ω' : Set (WithLp 2 (ℝ × E))) := by
    rw [hΩ'_eq]; exact e.lipschitzWith.isBounded_image hbd
  obtain ⟨L, hΩ'_lipW⟩ := hΩ'_lip.exists_isLipschitzDomainWith
    (isCompact_of_isClosed_isBounded isClosed_frontier
      (hΩ'_bd.closure.subset frontier_subset_closure))
  have hdim : finrank ℝ (WithLp 2 (ℝ × E)) = n := by
    rw [← e.linearIsometryEquiv.toLinearEquiv.finrank_eq, finrank_euclideanSpace, Fintype.card_fin]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hs_pos : (0 : ℝ) < s := by
    change 0 < (2 * ((n : ℝ) + 1)) / (n : ℝ)
    positivity
  have hgap : (2 : ℝ≥0∞)⁻¹ < ((s : ℝ≥0∞))⁻¹ + (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹ := by
    rw [hdim]
    have hreal : (2 : ℝ)⁻¹ < (s : ℝ)⁻¹ + (n : ℝ)⁻¹ := by
      have hs_coe : (s : ℝ) = (2 * ((n : ℝ) + 1)) / (n : ℝ) := by
        simp [s]
      rw [hs_coe, inv_div]
      have hdiff : (n : ℝ) / (2 * ((n : ℝ) + 1)) + (n : ℝ)⁻¹ - (2 : ℝ)⁻¹ =
          ((n : ℝ) + 2) / (2 * (n : ℝ) * ((n : ℝ) + 1)) := by
        field_simp [hn_pos.ne', show (n : ℝ) + 1 ≠ 0 by linarith]
        ring
      have hpos : 0 < ((n : ℝ) + 2) / (2 * (n : ℝ) * ((n : ℝ) + 1)) := by positivity
      linarith
    have hs_ne : (s : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (show (s : ℝ) ≠ 0 from hs_pos.ne')
    have hn_ne : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← ENNReal.ofReal_toReal (show (2 : ℝ≥0∞)⁻¹ ≠ ∞ by simp),
      ← ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr
        ⟨ENNReal.inv_ne_top.mpr hs_ne, ENNReal.inv_ne_top.mpr hn_ne⟩)]
    refine (ENNReal.ofReal_lt_ofReal_iff (by
      rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hs_ne) (ENNReal.inv_ne_top.mpr hn_ne),
        ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.coe_toReal, ENNReal.toReal_natCast]
      positivity)).mpr ?_
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hs_ne) (ENNReal.inv_ne_top.mpr hn_ne),
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.coe_toReal, ENNReal.toReal_natCast]
    exact hreal
  obtain ⟨C, hC⟩ :=
    W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith
      (p := 2) ENNReal.coe_ne_top hgap hΩ'_lipW hΩ'_bd
  refine ⟨C, fun u ↦ ?_⟩
  let u' := W1p.compAffineIsometryEquivL e.symm (U := Ω') rfl u
  have hmp : MeasurePreserving e.symm (volume.restrict (Ω' : Set (WithLp 2 (ℝ × E))))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    e.symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
  have hval : eLpNorm (W1p.value u) (s : ℝ≥0∞) (volume.restrict (Ω : Set _)) =
      eLpNorm (W1p.value u') (s : ℝ≥0∞) (volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))) := by
    rw [eLpNorm_congr_ae (W1p.value_compAffineIsometryEquivL_ae e.symm (U := Ω') rfl u)]
    exact (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hmp).symm
  rw [hval]
  refine (hC u').trans ?_
  gcongr
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (W1p.norm_compAffineIsometryEquivL_le e.symm rfl u)

/-- One Moser–Sobolev integrability bootstrap step for a weak Neumann eigenfunction `u`:
`u ∈ L^{2(r+1)}(Ω)` implies `u ∈ L^{s(r+1)}(Ω)` with `s = 2(n+1)/n > 2`. -/
private theorem memLp_step_of_neumann_eigenfunction (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {C : ℝ≥0}
    (hsob : ∀ w : W1p volume Ω 2,
      eLpNorm (W1p.value w) ((((2 * ((n : ℝ≥0) + 1)) / (n : ℝ≥0) : ℝ≥0) : ℝ≥0∞))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≤ (C : ℝ≥0∞) * ‖w‖ₑ)
    {μ : ℝ} {u : W1p volume Ω 2}
    (heig : ∀ v : W1p volume Ω 2,
      neumannDirichletBilin Ω u v = μ * neumannL2Bilin Ω u v)
    {r : ℝ} (hr : 0 ≤ r)
    (hu : MemLp (W1p.value u) (ENNReal.ofReal (2 * (r + 1)))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    MemLp (W1p.value u) (ENNReal.ofReal ((2 * ((n : ℝ) + 1) / (n : ℝ)) * (r + 1)))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let s : ℝ≥0 := (2 * ((n : ℝ≥0) + 1)) / (n : ℝ≥0)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hs_coe : (s : ℝ) = 2 * ((n : ℝ) + 1) / (n : ℝ) := by simp [s]
  have hs_pos : (0 : ℝ) < s := by rw [hs_coe]; positivity
  have hr1 : (0 : ℝ) < r + 1 := by linarith
  have h2r : (0 : ℝ) < 2 * (r + 1) := by positivity
  -- Finite integral of `|u|^{2(r+1)}` on `Ω`.
  have hint_pow : Integrable (fun x ↦ |W1p.value u x| ^ (2 * (r + 1))) ν := by
    have h1 := hu.integrable_norm_rpow (by
      exact (ENNReal.ofReal_pos.mpr h2r).ne') ENNReal.ofReal_ne_top
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal h2r.le] using h1
  set I : ℝ := ∫ x in (Ω : Set _), |W1p.value u x| ^ (2 * (r + 1))
  have hI_nonneg : 0 ≤ I := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  set K : ℝ := Real.sqrt (((r + 1) ^ 2 + (r + 1) * |μ| * (2 * r + 1)) * I)
  -- Uniform `L^s` bound on `(min |u| M)^{r+1}` for every `M > 0`.
  have hM_bound (M : ℝ) (hM : 0 < M) :
      ∫⁻ x, ‖(min |W1p.value u x| M) ^ (r + 1)‖ₑ ^ (s : ℝ) ∂ν ≤
        ((C : ℝ≥0∞) * ENNReal.ofReal K) ^ (s : ℝ) := by
    let fM : W1p volume Ω 2 := W1p.contDiffComp ENNReal.ofNat_ne_top (contDiff_truncPow hr)
      (nnnorm_deriv_truncPow_le hr hM) (truncPow_zero r M) u
    let gM : W1p volume Ω 2 := W1p.contDiffComp ENNReal.ofNat_ne_top
      (contDiff_truncPow (by linarith : 0 ≤ 2 * r))
      (nnnorm_deriv_truncPow_le (by linarith) hM) (truncPow_zero (2 * r) M) u
    have hgrad_bound : ‖W1p.gradient fM‖ ^ 2 ≤ (r + 1) * |μ| * (2 * r + 1) * I := by
      have htest := heig gM
      rw [neumannDirichletBilin_apply, neumannL2Bilin_apply, L2.inner_def, L2.inner_def] at htest
      have hLHS : ∫ x, ⟪W1p.gradient u x, W1p.gradient gM x⟫_ℝ ∂ν =
          ∫ x, deriv (truncPow (2 * r) M) (W1p.value u x) * ‖W1p.gradient u x‖ ^ 2 ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top
          (contDiff_truncPow (by linarith : 0 ≤ 2 * r))
          (nnnorm_deriv_truncPow_le (by linarith) hM) (truncPow_zero (2 * r) M) u] with x hx
        rw [hx, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hRHS : ∫ x, ⟪W1p.value u x, W1p.value gM x⟫_ℝ ∂ν =
          ∫ x, W1p.value u x * truncPow (2 * r) M (W1p.value u x) ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top
          (contDiff_truncPow (by linarith : 0 ≤ 2 * r))
          (nnnorm_deriv_truncPow_le (by linarith) hM) (truncPow_zero (2 * r) M) u] with x hx
        rw [hx, real_inner_eq_re_inner, RCLike.re_to_real, RCLike.inner_apply, conj_trivial,
          mul_comm]
      have hnorm_f : ‖W1p.gradient fM‖ ^ 2 =
          ∫ x, (deriv (truncPow r M) (W1p.value u x)) ^ 2 * ‖W1p.gradient u x‖ ^ 2 ∂ν := by
        rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
        refine integral_congr_ae ?_
        filter_upwards [W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top (contDiff_truncPow hr)
          (nnnorm_deriv_truncPow_le hr hM) (truncPow_zero r M) u] with x hx
        rw [hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hint_g : Integrable (fun x ↦ deriv (truncPow (2 * r) M) (W1p.value u x) *
          ‖W1p.gradient u x‖ ^ 2) ν := by
        have h1 : Integrable (fun x ↦ ⟪W1p.gradient u x, W1p.gradient gM x⟫_ℝ) ν :=
          L2.integrable_inner _ _
        exact h1.congr (by
          filter_upwards [W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top
            (contDiff_truncPow (by linarith : 0 ≤ 2 * r))
            (nnnorm_deriv_truncPow_le (by linarith) hM) (truncPow_zero (2 * r) M) u] with x hx
          rw [hx, real_inner_smul_right, real_inner_self_eq_norm_sq])
      have hint_f : Integrable (fun x ↦ (deriv (truncPow r M) (W1p.value u x)) ^ 2 *
          ‖W1p.gradient u x‖ ^ 2) ν := by
        exact (Lp.memLp (W1p.gradient fM)).norm.integrable_sq.congr (by
          filter_upwards [W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top (contDiff_truncPow hr)
            (nnnorm_deriv_truncPow_le hr hM) (truncPow_zero r M) u] with x hx
          rw [hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs])
      have hstep1 : ‖W1p.gradient fM‖ ^ 2 ≤
          (r + 1) * ∫ x, deriv (truncPow (2 * r) M) (W1p.value u x) *
            ‖W1p.gradient u x‖ ^ 2 ∂ν := by
        rw [hnorm_f, ← integral_const_mul]
        refine integral_mono_ae hint_f (hint_g.const_mul (r + 1)) (.of_forall fun x ↦ ?_)
        dsimp only
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (deriv_truncPow_sq_le hr hM _) (sq_nonneg _)
      have hstep2 : |∫ x, W1p.value u x * truncPow (2 * r) M (W1p.value u x) ∂ν| ≤
          (2 * r + 1) * I := by
        have hint_ug : Integrable (fun x ↦ W1p.value u x * truncPow (2 * r) M (W1p.value u x)) ν :=
          (L2.integrable_inner (W1p.value u) (W1p.value gM)).congr (by
            filter_upwards [W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top
              (contDiff_truncPow (by linarith : 0 ≤ 2 * r))
              (nnnorm_deriv_truncPow_le (by linarith) hM) (truncPow_zero (2 * r) M) u] with x hx
            rw [hx, RCLike.inner_apply, conj_trivial, mul_comm])
        calc |∫ x, W1p.value u x * truncPow (2 * r) M (W1p.value u x) ∂ν|
            ≤ ∫ x, |W1p.value u x * truncPow (2 * r) M (W1p.value u x)| ∂ν :=
              abs_integral_le_integral_abs
          _ ≤ ∫ x, (2 * r + 1) * |W1p.value u x| ^ (2 * (r + 1)) ∂ν := by
              refine integral_mono_ae hint_ug.abs (hint_pow.const_mul _) (.of_forall fun x ↦ ?_)
              dsimp only
              rw [abs_mul]
              have habs := abs_truncPow_le (by linarith : 0 ≤ 2 * r) hM (W1p.value u x)
              have hpow : |W1p.value u x| * |W1p.value u x| ^ (2 * r + 1) =
                  |W1p.value u x| ^ (2 * (r + 1)) := by
                by_cases hx0 : W1p.value u x = 0
                · simp [hx0, Real.zero_rpow (by linarith : 2 * (r + 1) ≠ 0)]
                · rw [mul_comm, show (2 : ℝ) * (r + 1) = (2 * r + 1) + 1 by ring,
                    ← Real.rpow_add_one (abs_pos.mpr hx0).ne']
              calc |W1p.value u x| * |truncPow (2 * r) M (W1p.value u x)|
                  ≤ |W1p.value u x| * ((2 * r + 1) * |W1p.value u x| ^ (2 * r + 1)) :=
                    mul_le_mul_of_nonneg_left habs (abs_nonneg _)
                _ = (2 * r + 1) * (|W1p.value u x| * |W1p.value u x| ^ (2 * r + 1)) := by ring
                _ = (2 * r + 1) * |W1p.value u x| ^ (2 * (r + 1)) := by rw [hpow]
          _ = (2 * r + 1) * I := integral_const_mul _ _
      have heq_int : ∫ x, deriv (truncPow (2 * r) M) (W1p.value u x) * ‖W1p.gradient u x‖ ^ 2 ∂ν =
          μ * ∫ x, W1p.value u x * truncPow (2 * r) M (W1p.value u x) ∂ν := by
        rw [← hLHS, ← hRHS]
        exact htest
      calc ‖W1p.gradient fM‖ ^ 2
          ≤ (r + 1) * (μ * ∫ x, W1p.value u x * truncPow (2 * r) M (W1p.value u x) ∂ν) := by
            rw [← heq_int]; exact hstep1
        _ ≤ (r + 1) * (|μ| * |∫ x, W1p.value u x * truncPow (2 * r) M (W1p.value u x) ∂ν|) := by
            refine mul_le_mul_of_nonneg_left ?_ hr1.le
            rw [← abs_mul]
            exact le_abs_self _
        _ ≤ (r + 1) * (|μ| * ((2 * r + 1) * I)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep2 (abs_nonneg _)) hr1.le
        _ = (r + 1) * |μ| * (2 * r + 1) * I := by ring
    have hval_bound : ‖W1p.value fM‖ ^ 2 ≤ (r + 1) ^ 2 * I := by
      rw [← W1p.integral_value_sq_eq_norm_value_sq, show (r + 1) ^ 2 * I =
          ∫ x, (r + 1) ^ 2 * |W1p.value u x| ^ (2 * (r + 1)) ∂ν from (integral_const_mul _ _).symm]
      refine integral_mono_ae (Lp.memLp (W1p.value fM)).integrable_sq (hint_pow.const_mul _) ?_
      filter_upwards [W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top (contDiff_truncPow hr)
        (nnnorm_deriv_truncPow_le hr hM) (truncPow_zero r M) u] with x hx
      rw [hx]
      have habs := abs_truncPow_le hr hM (W1p.value u x)
      have hpow : (|W1p.value u x| ^ (r + 1)) ^ 2 = |W1p.value u x| ^ (2 * (r + 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
        congr 1; ring
      calc (truncPow r M (W1p.value u x)) ^ 2
          = |truncPow r M (W1p.value u x)| ^ 2 := (sq_abs _).symm
        _ ≤ ((r + 1) * |W1p.value u x| ^ (r + 1)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (r + 1) ^ 2 * (|W1p.value u x| ^ (r + 1)) ^ 2 := by ring
        _ = (r + 1) ^ 2 * |W1p.value u x| ^ (2 * (r + 1)) := by rw [hpow]
    have hnorm_fM : ‖fM‖ ≤ K := by
      rw [Real.le_sqrt (norm_nonneg _) (by positivity),
        W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      linarith
    have hsob_fM : eLpNorm (W1p.value fM) (s : ℝ≥0∞) ν ≤ (C : ℝ≥0∞) * ENNReal.ofReal K := by
      refine (hsob fM).trans ?_
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hnorm_fM
    have hs_ne0 : (s : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show (s : ℝ) ≠ 0 from hs_pos.ne')
    have hmeas_min : AEStronglyMeasurable
        (fun x ↦ (min |W1p.value u x| M) ^ (r + 1)) ν :=
      ((continuous_abs.min continuous_const).rpow_const fun _ ↦ Or.inr hr1.le)
        |>.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
    have hle_eLp : eLpNorm (fun x ↦ (min |W1p.value u x| M) ^ (r + 1)) (s : ℝ≥0∞) ν ≤
        eLpNorm (W1p.value fM) (s : ℝ≥0∞) ν := by
      refine eLpNorm_mono_ae hmeas_min ?_
      filter_upwards [W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top (contDiff_truncPow hr)
        (nnnorm_deriv_truncPow_le hr hM) (truncPow_zero r M) u] with x hx
      rw [hx, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (le_min (abs_nonneg _) hM.le) _)]
      exact min_rpow_le_abs_truncPow hr hM (W1p.value u x)
    have hle_total := hle_eLp.trans hsob_fM
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs_ne0 ENNReal.coe_ne_top hmeas_min] at hle_total
    have hpow := ENNReal.rpow_le_rpow hle_total hs_pos.le
    rw [ENNReal.coe_toReal, ← ENNReal.rpow_mul, one_div_mul_cancel hs_pos.ne',
      ENNReal.rpow_one] at hpow
    exact hpow
  -- Pass to the limit `M = k + 1 → ∞` by monotone convergence.
  let p' : ℝ := (s : ℝ) * (r + 1)
  have hp'_pos : 0 < p' := by positivity
  have hmeas_seq (k : ℕ) :
      AEMeasurable (fun x ↦ ‖(min |W1p.value u x| ((k : ℝ) + 1)) ^ (r + 1)‖ₑ ^ (s : ℝ)) ν := by
    have h1 : AEStronglyMeasurable (W1p.value u) ν := Lp.aestronglyMeasurable _
    have h2 : AEStronglyMeasurable
        (fun x ↦ (min |W1p.value u x| ((k : ℝ) + 1)) ^ (r + 1)) ν :=
      ((continuous_abs.min continuous_const).rpow_const fun _ ↦ Or.inr hr1.le)
        |>.comp_aestronglyMeasurable h1
    exact h2.eNorm.pow_const (s : ℝ)
  have hmono_seq : Monotone fun (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) ↦
      ‖(min |W1p.value u x| ((k : ℝ) + 1)) ^ (r + 1)‖ₑ ^ (s : ℝ) := by
    intro a b hab x
    have hab' : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
    have hmin_le : min |W1p.value u x| ((a : ℝ) + 1) ≤ min |W1p.value u x| ((b : ℝ) + 1) :=
      min_le_min le_rfl hab'
    have hmin_nn : 0 ≤ min |W1p.value u x| ((a : ℝ) + 1) := le_min (abs_nonneg _) (by positivity)
    refine ENNReal.rpow_le_rpow ?_ hs_pos.le
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hmin_nn _),
      Real.eNorm_eq_ofReal (Real.rpow_nonneg (hmin_nn.trans hmin_le) _)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hmin_nn hmin_le hr1.le)
  have hsup_eq (x : EuclideanSpace ℝ (Fin n)) :
      (⨆ k : ℕ, ‖(min |W1p.value u x| ((k : ℝ) + 1)) ^ (r + 1)‖ₑ ^ (s : ℝ)) =
        ‖W1p.value u x‖ₑ ^ p' := by
    obtain ⟨N, hN⟩ := exists_nat_gt |W1p.value u x|
    have hle_top (k : ℕ) :
        ‖(min |W1p.value u x| ((k : ℝ) + 1)) ^ (r + 1)‖ₑ ^ (s : ℝ) ≤ ‖W1p.value u x‖ₑ ^ p' := by
      have hmin_nn : 0 ≤ min |W1p.value u x| ((k : ℝ) + 1) := le_min (abs_nonneg _) (by positivity)
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hmin_nn _),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hmin_nn _) hs_pos.le,
        ← Real.rpow_mul hmin_nn, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp'_pos.le,
        show (r + 1) * (s : ℝ) = p' by ring]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hmin_nn (min_le_left _ _) hp'_pos.le)
    refine le_antisymm (iSup_le hle_top) ?_
    refine le_iSup_of_le N ?_
    have hleN : |W1p.value u x| ≤ (N : ℝ) + 1 := by linarith
    rw [min_eq_left hleN, Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hs_pos.le,
      ← Real.rpow_mul (abs_nonneg _), Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp'_pos.le,
      show (r + 1) * (s : ℝ) = p' by ring]
  have hlint : ∫⁻ x, ‖W1p.value u x‖ₑ ^ p' ∂ν ≤ ((C : ℝ≥0∞) * ENNReal.ofReal K) ^ (s : ℝ) := by
    have hcongr : (∫⁻ x, ‖W1p.value u x‖ₑ ^ p' ∂ν) =
        ∫⁻ x, ⨆ k : ℕ, ‖(min |W1p.value u x| ((k : ℝ) + 1)) ^ (r + 1)‖ₑ ^ (s : ℝ) ∂ν := by
      congr 1; ext x; exact (hsup_eq x).symm
    rw [hcongr, lintegral_iSup' hmeas_seq (.of_forall fun x _ _ h ↦ hmono_seq h x)]
    exact iSup_le fun k ↦ hM_bound ((k : ℝ) + 1) (by positivity)
  rw [memLp_iff, ← hs_coe]
  change eLpNorm (W1p.value u) (ENNReal.ofReal p') ν < ⊤
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp'_pos).ne'
    ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable _), ENNReal.toReal_ofReal hp'_pos.le]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  refine (hlint.trans_lt ?_).ne
  exact ENNReal.rpow_lt_top_of_nonneg hs_pos.le
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)

/-- **Essential boundedness of weak Neumann eigenfunctions on bounded Lipschitz domains**: every
`u ∈ W^{1,2}(Ω)` solving `⟪∇u, ∇v⟫ = μ ⟪u, v⟫` for all `v ∈ W^{1,2}(Ω)` on a nonempty bounded
Lipschitz domain `Ω ⊆ ℝ^n` (`1 ≤ n`) is essentially bounded on `Ω`. -/
theorem exists_ae_abs_le_of_neumann_eigenfunction (hn : 1 ≤ n)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hlip : (Ω : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain E)
    {μ : ℝ} {u : W1p volume Ω 2}
    (heig : ∀ v : W1p volume Ω 2,
      neumannDirichletBilin Ω u v = μ * neumannL2Bilin Ω u v) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |W1p.value u x| ≤ M := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨C, hsob⟩ := exists_subcritical_sobolev_bound hn hne hbd hlip
  let θ : ℝ := ((n : ℝ) + 1) / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hθ_gt1 : 1 < θ := by
    have hθ_eq : θ = 1 + (n : ℝ)⁻¹ := by
      dsimp only [θ]; rw [add_div, div_self hn_pos.ne', one_div]
    rw [hθ_eq]
    linarith [inv_pos.mpr hn_pos]
  have hmem_iter : ∀ m : ℕ, MemLp (W1p.value u) (ENNReal.ofReal (2 * θ ^ m))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    intro m
    induction m with
    | zero =>
      simpa only [pow_zero, mul_one, ENNReal.ofReal_ofNat] using Lp.memLp (W1p.value u)
    | succ m ih =>
      have hr : 0 ≤ θ ^ m - 1 := by
        have h1 : (1 : ℝ) ≤ θ ^ m := one_le_pow₀ hθ_gt1.le
        linarith
      have ih' : MemLp (W1p.value u) (ENNReal.ofReal (2 * (θ ^ m - 1 + 1)))
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
        simpa only [sub_add_cancel] using ih
      have hnext := memLp_step_of_neumann_eigenfunction hn hsob heig hr ih'
      have hexp : (2 * ((n : ℝ) + 1) / (n : ℝ)) * (θ ^ m - 1 + 1) = 2 * θ ^ (m + 1) := by
        simp only [θ, pow_succ, sub_add_cancel]
        ring
      rwa [hexp] at hnext
  -- Choose `m` large enough so `q := 2 θ^m` satisfies `n < 2 q`.
  have htend : Tendsto (fun m : ℕ ↦ 2 * θ ^ m) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hθ_gt1).const_mul_atTop two_pos
  obtain ⟨m, hm⟩ := (tendsto_atTop.mp htend (n : ℝ)).exists
  let q : ℝ≥0 := ⟨2 * θ ^ m, by positivity⟩
  have hq1 : (1 : ℝ≥0) < q := by
    change (1 : ℝ) < 2 * θ ^ m
    have h1 : (1 : ℝ) ≤ θ ^ m := one_le_pow₀ hθ_gt1.le
    linarith
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq1.le⟩
  have hdq : (Fintype.card (Fin n) : ℝ) < 2 * (q : ℝ) := by
    rw [Fintype.card_fin]
    change (n : ℝ) < 2 * (2 * θ ^ m)
    linarith
  have huq : MemLp (W1p.value u) (q : ℝ≥0∞) (volume.restrict (Ω : Set _)) := by
    have hq_eq : (q : ℝ≥0∞) = ENNReal.ofReal (2 * θ ^ m) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl
    rw [hq_eq]
    exact hmem_iter m
  let f : Lp ℝ (q : ℝ≥0∞) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (μ + 1) • huq.toLp (W1p.value u)
  have hdq' : (2 : ℝ) * Fintype.card (Fin n) < (Fintype.card (Fin n) + 2 : ℝ) * q := by
    have : (1 : ℝ) < q := by exact_mod_cast hq1
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin n))]
  have hu_res : u =
      PaperLib.Analysis.PDE.NeumannSemigroup.neumannResolventLpToW1p
        hne hbd hlip hq1 hdq' one_pos f := by
    refine PaperLib.Analysis.PDE.NeumannSemigroup.eq_neumannResolventLpToW1p
      hne hbd hlip hq1 hdq' one_pos fun v ↦ ?_
    have hform : neumannForm Ω 1 u v = (μ + 1) * neumannL2Bilin Ω u v := by
      have h := heig v
      simp only [neumannForm_apply, one_mul, neumannDirichletBilin_apply,
        neumannL2Bilin_apply] at h ⊢
      linarith
    rw [hform, neumannL2Bilin_apply, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (μ + 1) (huq.toLp (W1p.value u)),
      huq.coeFn_toLp] with x hsmul htoLp
    rw [hsmul, Pi.smul_apply, smul_eq_mul, htoLp, RCLike.inner_apply, conj_trivial]
    ring
  let _ : CompactSpace (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isCompact_iff_compactSpace.mp (isCompact_of_isClosed_isBounded isClosed_closure hbd.closure)
  let g : C(closure (Ω : Set (EuclideanSpace ℝ (Fin n))), ℝ) :=
    neumannResolventToContinuous hne hbd hlip hq1 hdq one_pos f
  refine ⟨‖g‖, norm_nonneg g, ?_⟩
  filter_upwards [neumannResolventToContinuous_ae_w1p hne hbd hlip hq1 hdq one_pos f,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  have hxcl : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))) := subset_closure hxΩ
  rw [hu_res, ← hx hxcl]
  simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm g ⟨x, hxcl⟩

end EigenfunctionBoundedness

end TauCeti.PDE
