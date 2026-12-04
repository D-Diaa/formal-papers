/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.CurvedBilinearHilbert.WavePacket

import PaperLib.Analysis.Fourier.VanDerCorput
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Oscillatory Stationary-Phase Branch Kernels and Pairwise Decay Bounds

This module proves Ingredients 3 and 5A/5B of the self-contained proof of Victor Lie's midpoint
$L^2$ exponential decay theorem:

* `PaperLib.MeasureTheory.psiBranch`: positive and negative half-line branches of the normalized
  curved stationary-phase kernel $\widetilde{\Psi}_{j, m, p_0}(u) = e^{i \vartheta_{p_0}(u)}
  \phi_j^*((p_0 / 2^m) r_j^{-1}(u))$.
* `PaperLib.MeasureTheory.exists_norm_fourierTransformPaper_psiBranch_le`: uniform
  $O(2^{-m/2})$ Van der Corput Fourier-multiplier bound on each branch.
* `PaperLib.MeasureTheory.norm_integral_mul_exp_I_le_of_deriv_add_second_deriv_ge`: general $C^3$
  subdivision oscillatory integral bound whenever $|F'| + |F''| \ge \Lambda > 0$ and
  $|F'''| \le M_3$.
* `PaperLib.MeasureTheory.pairwiseKernel` and
  `PaperLib.MeasureTheory.exists_norm_pairwiseKernel_le`: compact support in $|w| < 2 C_\gamma$
  and uniform $O(2^m |p_0 - p_1|^{-3/2})$ off-diagonal decay for the $T T^*$ branch kernel
  $K_{p_0, p_1}^\varepsilon(w) = \int \widetilde{\Psi}_{p_0}^\varepsilon(y)
  \overline{\widetilde{\Psi}_{p_1}^\varepsilon(y - w)}\,dy$.
-/

public section

open MeasureTheory Filter Set intervalIntegral
open scoped Topology ContDiff

namespace PaperLib.MeasureTheory

section BranchDefinition

/-- Positive (`ε = true`) or negative (`ε = false`) half-line branch of the normalized curved
stationary-phase kernel `u ↦ exp (I * θ_{p₀}(u)) * ϕStar ((p₀ / 2^m) * rInv u)`. -/
noncomputable def psiBranch (r rInv : ℝ → ℝ) (ϕStar : ℝ → ℂ) (m : ℕ) (p₀ : ℝ) (ε : Bool)
    (u : ℝ) : ℂ :=
  if cond ε (0 < u) (u < 0) then
    Complex.exp (Complex.I * (stationaryPhaseTheta r rInv p₀ u : ℂ)) *
      ϕStar ((p₀ / (2 : ℝ) ^ m) * rInv u)
  else 0

theorem psiBranch_def (r rInv : ℝ → ℝ) (ϕStar : ℝ → ℂ) (m : ℕ) (p₀ : ℝ) (ε : Bool) (u : ℝ) :
    psiBranch r rInv ϕStar m p₀ ε u =
      if cond ε (0 < u) (u < 0) then
        Complex.exp (Complex.I * (stationaryPhaseTheta r rInv p₀ u : ℂ)) *
          ϕStar ((p₀ / (2 : ℝ) ^ m) * rInv u)
      else 0 := by
  rfl

@[simp]
theorem psiBranch_zero (r rInv : ℝ → ℝ) (ϕStar : ℝ → ℂ) (m : ℕ) (p₀ : ℝ) (ε : Bool) :
    psiBranch r rInv ϕStar m p₀ ε 0 = 0 := by
  cases ε <;> simp [psiBranch]

/-- Lower endpoint of the branch support interval `[Cγ⁻¹, Cγ]` (`true`) or `[-Cγ, -Cγ⁻¹]`
(`false`). -/
private noncomputable def branchLo (Cγ : ℝ) (ε : Bool) : ℝ := cond ε Cγ⁻¹ (-Cγ)

/-- Upper endpoint of the branch support interval `[Cγ⁻¹, Cγ]` (`true`) or `[-Cγ, -Cγ⁻¹]`
(`false`). -/
private noncomputable def branchHi (Cγ : ℝ) (ε : Bool) : ℝ := cond ε Cγ (-Cγ⁻¹)

private lemma branchLo_lt_branchHi {Cγ : ℝ} (hC : 1 < Cγ) (ε : Bool) :
    branchLo Cγ ε < branchHi Cγ ε := by
  have hinv : Cγ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hC
  cases ε <;> simp only [branchLo, branchHi, Bool.cond_false, Bool.cond_true] <;> linarith

private lemma branchHi_sub_branchLo_le {Cγ : ℝ} (hC : 1 < Cγ) (ε : Bool) :
    branchHi Cγ ε - branchLo Cγ ε ≤ Cγ := by
  have hpos : 0 < Cγ⁻¹ := inv_pos.mpr (by linarith)
  cases ε <;> simp only [branchLo, branchHi, Bool.cond_false, Bool.cond_true] <;> linarith

private lemma branchIcc_subset_active {Cγ : ℝ} (hC : 1 < Cγ) (ε : Bool) :
    Set.Icc (branchLo Cγ ε) (branchHi Cγ ε) ⊆ curvedPhaseActiveAnnulus Cγ := by
  intro u hu
  rw [mem_curvedPhaseActiveAnnulus_iff]
  have hpos : 0 < Cγ := by linarith
  have hinv_le : (4 * Cγ)⁻¹ ≤ Cγ⁻¹ := inv_anti₀ hpos (by linarith)
  cases ε
  · simp only [branchLo, branchHi, Bool.cond_false, Set.mem_Icc] at hu
    have hu_neg : u < 0 := lt_of_le_of_lt hu.2 (neg_lt_zero.mpr (inv_pos.mpr hpos))
    rw [abs_of_neg hu_neg]
    exact ⟨hinv_le.trans (by linarith), by linarith⟩
  · simp only [branchLo, branchHi, Bool.cond_true, Set.mem_Icc] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le (inv_pos.mpr hpos) hu.1
    rw [abs_of_pos hu_pos]
    exact ⟨hinv_le.trans hu.1, by linarith⟩

private lemma branchIcc_subset_open {Cγ : ℝ} (hC : 1 < Cγ) (ε : Bool) :
    Set.Icc (branchLo Cγ ε) (branchHi Cγ ε) ⊆ curvedPhaseOpenAnnulus Cγ :=
  (branchIcc_subset_active hC ε).trans (curvedPhaseActiveAnnulus_subset_open hC)

private lemma cond_sign_of_mem_branchIcc {Cγ : ℝ} (hC : 1 < Cγ) (ε : Bool) {u : ℝ}
    (hu : u ∈ Set.Icc (branchLo Cγ ε) (branchHi Cγ ε)) : cond ε (0 < u) (u < 0) := by
  have hpos : 0 < Cγ⁻¹ := inv_pos.mpr (by linarith)
  cases ε
  · simp only [branchLo, branchHi, Bool.cond_false, Set.mem_Icc] at hu ⊢; linarith
  · simp only [branchLo, branchHi, Bool.cond_true, Set.mem_Icc] at hu ⊢; linarith

private lemma mem_branchIcc_of_psiBranch_ne_zero
    {Cγ : ℝ} {rFam rInvFam : ℤ → ℝ → ℝ} {ϕStarFam : ℤ → ℝ → ℂ}
    (hPhase : IsUniformCurvedStationaryPhaseFamily Cγ rFam rInvFam ϕStarFam)
    (j : ℤ) {m p₀ : ℕ} (hp₀ : p₀ ∈ dyadicIndexSet m) (ε : Bool) {u : ℝ}
    (hne : psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) ε u ≠ 0) :
    u ∈ Set.Icc (branchLo Cγ ε) (branchHi Cγ ε) := by
  obtain ⟨_, _, _, _, _, _, hsupp, _, _, _, _⟩ := hPhase
  rw [psiBranch_def] at hne
  split_ifs at hne with hsign
  · have hphi_ne : ϕStarFam j (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j u) ≠ 0 := fun h0 ↦
      hne (by rw [h0, mul_zero])
    have hb := hsupp j m p₀ hp₀ u hphi_ne
    cases ε
    · dsimp only [Bool.cond_false] at hsign
      rw [abs_of_neg hsign] at hb
      simp only [branchLo, branchHi, Bool.cond_false, Set.mem_Icc]
      exact ⟨by linarith, by linarith⟩
    · dsimp only [Bool.cond_true] at hsign
      rw [abs_of_pos hsign] at hb
      simp only [branchLo, branchHi, Bool.cond_true, Set.mem_Icc]
      exact ⟨hb.1.le, hb.2.le⟩
  · exact absurd rfl hne

private lemma psiBranch_eq_zero_of_notMem_branchIcc
    {Cγ : ℝ} {rFam rInvFam : ℤ → ℝ → ℝ} {ϕStarFam : ℤ → ℝ → ℂ}
    (hPhase : IsUniformCurvedStationaryPhaseFamily Cγ rFam rInvFam ϕStarFam)
    (j : ℤ) {m p₀ : ℕ} (hp₀ : p₀ ∈ dyadicIndexSet m) (ε : Bool) {u : ℝ}
    (hnot : u ∉ Set.Icc (branchLo Cγ ε) (branchHi Cγ ε)) :
    psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) ε u = 0 := by
  by_contra hne
  exact hnot (mem_branchIcc_of_psiBranch_ne_zero hPhase j hp₀ ε hne)

/-- The two half-line branches sum to the full normalized stationary-phase kernel. -/
theorem psiBranch_add_eq
    {Cγ : ℝ} {rFam rInvFam : ℤ → ℝ → ℝ} {ϕStarFam : ℤ → ℝ → ℂ}
    (hPhase : IsUniformCurvedStationaryPhaseFamily Cγ rFam rInvFam ϕStarFam)
    (j : ℤ) {m p₀ : ℕ} (hp₀ : p₀ ∈ dyadicIndexSet m) (u : ℝ) :
    psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) true u +
        psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) false u =
      Complex.exp (Complex.I * (stationaryPhaseTheta (rFam j) (rInvFam j) (p₀ : ℝ) u : ℂ)) *
        ϕStarFam j (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j u) := by
  obtain ⟨hCγ, _, _, _, _, _, hsupp, _, _, _, _⟩ := hPhase
  rw [psiBranch_def, psiBranch_def]
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · simp [hu, not_lt.mpr hu.le]
  · have hphi0 : ϕStarFam j (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j 0) = 0 := by
      by_contra hne
      have hb := (hsupp j m p₀ hp₀ 0 hne).1
      rw [abs_zero] at hb
      exact (inv_pos.mpr (by linarith : 0 < Cγ)).not_gt hb
    simp [hphi0]
  · simp [hu, not_lt.mpr hu.le]

/-- Continuity and integrability of each branch `psiBranch`. -/
theorem continuous_and_integrable_psiBranch
    {Cγ : ℝ} {rFam rInvFam : ℤ → ℝ → ℝ} {ϕStarFam : ℤ → ℝ → ℂ}
    (hPhase : IsUniformCurvedStationaryPhaseFamily Cγ rFam rInvFam ϕStarFam)
    (j : ℤ) {m p₀ : ℕ} (hp₀ : p₀ ∈ dyadicIndexSet m) (ε : Bool) :
    Continuous (psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) ε) ∧
      Integrable (psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) ε) volume := by
  obtain ⟨hCγ, hcut, hcont_tr, hcdInv, _, _, _, _, _, _, _⟩ := id hPhase
  have hcont : Continuous (psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) ε) := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu : u ∈ curvedPhaseOpenAnnulus Cγ ∧ cond ε (0 < u) (u < 0)
    · have hsign_open : IsOpen {v : ℝ | cond ε (0 < v) (v < 0)} := by
        cases ε
        · exact isOpen_lt continuous_id continuous_const
        · exact isOpen_lt continuous_const continuous_id
      have hU_open : IsOpen (curvedPhaseOpenAnnulus Cγ ∩ {v : ℝ | cond ε (0 < v) (v < 0)}) :=
        (isOpen_curvedPhaseOpenAnnulus Cγ).inter hsign_open
      have hnhds_open : curvedPhaseOpenAnnulus Cγ ∈ 𝓝 u :=
        (isOpen_curvedPhaseOpenAnnulus Cγ).mem_nhds hu.1
      have hrInv_ca : ContinuousAt (rInvFam j) u :=
        ((hcdInv j).continuousOn.continuousWithinAt hu.1).continuousAt hnhds_open
      have hint_cont : Continuous (fun w : ℝ ↦ ∫ t in (0 : ℝ)..w, t * deriv (rFam j) t) :=
        intervalIntegral.continuous_primitive (fun a b ↦ (hcont_tr j).intervalIntegrable a b) 0
      have htheta_ca : ContinuousAt (stationaryPhaseTheta (rFam j) (rInvFam j) (p₀ : ℝ)) u :=
        continuousAt_const.mul (hint_cont.continuousAt.comp hrInv_ca)
      have hexp_ca : ContinuousAt
          (fun v : ℝ ↦ Complex.exp (Complex.I *
            (stationaryPhaseTheta (rFam j) (rInvFam j) (p₀ : ℝ) v : ℂ))) u :=
        Complex.continuous_exp.continuousAt.comp
          (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp htheta_ca))
      have hphi_ca : ContinuousAt
          (fun v : ℝ ↦ ϕStarFam j (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j v)) u :=
        (hcut j).contDiff.continuous.continuousAt.comp (continuousAt_const.mul hrInv_ca)
      refine (hexp_ca.mul hphi_ca).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨curvedPhaseOpenAnnulus Cγ ∩ {v : ℝ | cond ε (0 < v) (v < 0)},
            hU_open.mem_nhds hu, fun v hv ↦ ?_⟩)
      have hv2 : cond ε (0 < v) (v < 0) := hv.2
      simp only [psiBranch_def, hv2, ↓reduceIte, Pi.mul_apply]
    · let V : Set ℝ := (Set.Icc (branchLo Cγ ε) (branchHi Cγ ε))ᶜ
      have hV_open : IsOpen V := isClosed_Icc.isOpen_compl
      have huV : u ∈ V := by
        intro hmem
        exact hu ⟨branchIcc_subset_open hCγ ε hmem, cond_sign_of_mem_branchIcc hCγ ε hmem⟩
      refine (continuousAt_const (y := (0 : ℂ))).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_open.mem_nhds huV, fun v hv ↦ ?_⟩)
      exact (psiBranch_eq_zero_of_notMem_branchIcc hPhase j hp₀ ε hv).symm
  have hcs : HasCompactSupport (psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) ε) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun u hu ↦
      mem_branchIcc_of_psiBranch_ne_zero hPhase j hp₀ ε hu
  exact ⟨hcont, hcont.integrable_of_hasCompactSupport hcs⟩

end BranchDefinition

section PhaseSmoothness

/-- Helper: rewriting the Bochner integral of a function supported in `[a, b]` (`a ≤ b`) as the
interval integral `∫ x in a..b, f x`. -/
private lemma integral_eq_intervalIntegral_of_support_subset_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hzero : ∀ x, x ∉ Set.Icc a b → f x = 0) :
    (∫ x : ℝ, f x) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ← MeasureTheory.integral_indicator measurableSet_Icc]
  congr 1 with x
  by_cases hx : x ∈ Set.Icc a b
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, hzero x hx]

/-- Smoothness and derivatives of `stationaryPhaseTheta (rFam j) (rInvFam j) p₀` on
`curvedPhaseOpenAnnulus Cγ`. -/
private lemma contDiffOn_and_derivs_stationaryPhaseTheta
    {Cγ : ℝ} {rFam rInvFam : ℤ → ℝ → ℝ} {ϕStarFam : ℤ → ℝ → ℂ}
    (hPhase : IsUniformCurvedStationaryPhaseFamily Cγ rFam rInvFam ϕStarFam)
    (j : ℤ) (p₀ : ℝ) :
    ContDiffOn ℝ 3 (stationaryPhaseTheta (rFam j) (rInvFam j) p₀) (curvedPhaseOpenAnnulus Cγ) ∧
      (∀ u ∈ curvedPhaseOpenAnnulus Cγ,
        deriv (stationaryPhaseTheta (rFam j) (rInvFam j) p₀) u = p₀ * rInvFam j u) ∧
      (∀ u ∈ curvedPhaseOpenAnnulus Cγ,
        iteratedDeriv 2 (stationaryPhaseTheta (rFam j) (rInvFam j) p₀) u =
          p₀ * deriv (rInvFam j) u) ∧
      (∀ u ∈ curvedPhaseOpenAnnulus Cγ,
        iteratedDeriv 3 (stationaryPhaseTheta (rFam j) (rInvFam j) p₀) u =
          p₀ * iteratedDeriv 2 (rInvFam j) u) := by
  obtain ⟨_, _, hcont_tr, hcdInv, _, hinv, _, _, _, _, _⟩ := hPhase
  let U := curvedPhaseOpenAnnulus Cγ
  have hU_open : IsOpen U := isOpen_curvedPhaseOpenAnnulus Cγ
  have hderiv1 : ∀ u ∈ U,
      HasDerivAt (stationaryPhaseTheta (rFam j) (rInvFam j) p₀) (p₀ * rInvFam j u) u := by
    intro u hu
    have hrInv_da : DifferentiableAt ℝ (rInvFam j) u :=
      ((hcdInv j).differentiableOn (by norm_num)).differentiableAt (hU_open.mem_nhds hu)
    exact hasDerivAt_stationaryPhaseTheta (hcont_tr j) hrInv_da.hasDerivAt (hinv j u hu).2.1
  have hderiv1_eq : ∀ u ∈ U,
      deriv (stationaryPhaseTheta (rFam j) (rInvFam j) p₀) u = p₀ * rInvFam j u :=
    fun u hu ↦ (hderiv1 u hu).deriv
  have hdiff : DifferentiableOn ℝ (stationaryPhaseTheta (rFam j) (rInvFam j) p₀) U :=
    fun u hu ↦ (hderiv1 u hu).differentiableAt.differentiableWithinAt
  have hcd_deriv : ContDiffOn ℝ 2 (deriv (stationaryPhaseTheta (rFam j) (rInvFam j) p₀)) U := by
    refine ((contDiffOn_const (c := p₀)).mul ((hcdInv j).of_le (by norm_num))).congr fun u hu ↦ ?_
    exact hderiv1_eq u hu
  have hcd3 : ContDiffOn ℝ 3 (stationaryPhaseTheta (rFam j) (rInvFam j) p₀) U := by
    have hsucc :=
      (contDiffOn_succ_iff_deriv_of_isOpen (n := 2) hU_open).mpr ⟨hdiff, by simp, hcd_deriv⟩
    simpa only [show (2 : WithTop ℕ∞) + 1 = 3 by norm_num] using hsucc
  have hderiv2 : ∀ u ∈ U,
      iteratedDeriv 2 (stationaryPhaseTheta (rFam j) (rInvFam j) p₀) u =
        p₀ * deriv (rInvFam j) u := by
    intro u hu
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv (stationaryPhaseTheta (rFam j) (rInvFam j) p₀) =ᶠ[𝓝 u]
        fun v ↦ p₀ * rInvFam j v :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hu, hderiv1_eq⟩
    rw [hev.deriv_eq, deriv_const_mul_field]
  have hderiv3 : ∀ u ∈ U,
      iteratedDeriv 3 (stationaryPhaseTheta (rFam j) (rInvFam j) p₀) u =
        p₀ * iteratedDeriv 2 (rInvFam j) u := by
    intro u hu
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv 2 (stationaryPhaseTheta (rFam j) (rInvFam j) p₀) =ᶠ[𝓝 u]
        fun v ↦ p₀ * deriv (rInvFam j) v :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hu, hderiv2⟩
    rw [hev.deriv_eq, deriv_const_mul_field, iteratedDeriv_succ, iteratedDeriv_one]
  exact ⟨hcd3, hderiv1_eq, hderiv2, hderiv3⟩

/-- **Bound 5A (Branch Fourier-multiplier Van der Corput decay)**: there exists `C₃ ≥ 0`
(depending only on the uniform curved stationary-phase family) such that for all `j : ℤ`, `m : ℕ`,
`p₀ ∈ dyadicIndexSet m`, `ε : Bool`, and `ξ : ℝ`,
`‖fourierTransformPaper (psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m p₀ ε) ξ‖ ≤ C₃ * 2^(-m/2)`. -/
theorem exists_norm_fourierTransformPaper_psiBranch_le
    {Cγ : ℝ} {rFam rInvFam : ℤ → ℝ → ℝ} {ϕStarFam : ℤ → ℝ → ℂ}
    (hPhase : IsUniformCurvedStationaryPhaseFamily Cγ rFam rInvFam ϕStarFam) :
    ∃ C₃ ≥ (0 : ℝ), ∀ (j : ℤ) (m : ℕ), ∀ p₀ ∈ dyadicIndexSet m, ∀ (ε : Bool) (ξ : ℝ),
      ‖fourierTransformPaper (psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) ε) ξ‖ ≤
        C₃ * (2 : ℝ) ^ (-(m : ℝ) / 2) := by
  obtain ⟨hCγ, hcut, _, hcdInv, _, hinv, _, ⟨c₀, hc₀, hlow⟩, ⟨B, hB_nn, hB⟩, _, _⟩ := id hPhase
  have h1_active : (1 : ℝ) ∈ curvedPhaseActiveAnnulus Cγ := by
    rw [mem_curvedPhaseActiveAnnulus_iff, abs_one]
    exact ⟨inv_le_one_of_one_le₀ (by linarith), by linarith⟩
  have hB_pos : 0 < B := by
    have h1 := (hlow 0).1 1 (curvedPhaseActiveAnnulus_subset_open hCγ h1_active)
    have h2 : |deriv (rFam 0) (rInvFam 0 1)| ≤ B := by
      simpa only [iteratedDeriv_one] using (hB 0).2.1 1 (by norm_num) 1 h1_active
    linarith
  let C₃ : ℝ := 4 * Real.sqrt 2 * Real.sqrt B * (B + Cγ * (2 * B ^ 2))
  refine ⟨C₃, by dsimp [C₃]; positivity, fun j m p₀ hp₀ ε ξ ↦ ?_⟩
  let a := branchLo Cγ ε
  let b := branchHi Cγ ε
  have hab : a < b := branchLo_lt_branchHi hCγ ε
  have hsub_act : Set.Icc a b ⊆ curvedPhaseActiveAnnulus Cγ := branchIcc_subset_active hCγ ε
  have hsub_open : Set.Icc a b ⊆ curvedPhaseOpenAnnulus Cγ := branchIcc_subset_open hCγ ε
  have hU_open : IsOpen (curvedPhaseOpenAnnulus Cγ) := isOpen_curvedPhaseOpenAnnulus Cγ
  let F : ℝ → ℝ := fun u ↦ stationaryPhaseTheta (rFam j) (rInvFam j) (p₀ : ℝ) u - ξ * u
  let ψ : ℝ → ℂ := fun u ↦ ϕStarFam j (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j u)
  let ψ' : ℝ → ℂ := fun u ↦
    ((((p₀ : ℝ) / (2 : ℝ) ^ m) * deriv (rInvFam j) u : ℝ) : ℂ) *
      deriv (ϕStarFam j) (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j u)
  have hft_eq :
      fourierTransformPaper (psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) ε) ξ =
        ∫ u in a..b, ψ u * Complex.exp (Complex.I * (((1 : ℝ) * F u : ℝ) : ℂ)) := by
    rw [fourierTransformPaper_def, integral_eq_intervalIntegral_of_support_subset_Icc hab.le]
    · refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hab.le] at hu
      have hsign := cond_sign_of_mem_branchIcc hCγ ε hu
      simp only [psiBranch_def, hsign, ↓reduceIte]
      dsimp [F, ψ]
      rw [one_mul, mul_assoc, mul_comm (ϕStarFam j _), ← mul_assoc, ← Complex.exp_add, mul_comm]
      congr 2
      push_cast; ring
    · intro u hu
      rw [psiBranch_eq_zero_of_notMem_branchIcc hPhase j hp₀ ε hu, zero_mul]
  rw [hft_eq]
  obtain ⟨hθ_cd3, _, hθ_d2, _⟩ := contDiffOn_and_derivs_stationaryPhaseTheta hPhase j (p₀ : ℝ)
  have hF_cd2_open : ContDiffOn ℝ 2 F (curvedPhaseOpenAnnulus Cγ) :=
    (hθ_cd3.of_le (by norm_num)).sub (contDiffOn_const.mul contDiffOn_id)
  have hF_cd2 : ContDiffOn ℝ 2 F (Set.Icc a b) := hF_cd2_open.mono hsub_open
  have hμ_pos : 0 < (2 : ℝ) ^ m / B := by positivity
  have hF2_ge : ∀ u ∈ Set.Icc a b,
      (2 : ℝ) ^ m / B ≤ |iteratedDerivWithin 2 F (Set.Icc a b) u| := by
    intro u hu
    have hu_open : u ∈ curvedPhaseOpenAnnulus Cγ := hsub_open hu
    have hu_act : u ∈ curvedPhaseActiveAnnulus Cγ := hsub_act hu
    have hF_ca : ContDiffAt ℝ 2 F u := hF_cd2_open.contDiffAt (hU_open.mem_nhds hu_open)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hF_ca hu]
    have hlin2 : iteratedDeriv 2 (fun v : ℝ ↦ ξ * v) u = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have h1 : deriv (fun v : ℝ ↦ ξ * v) = fun _ ↦ ξ := by
        ext v; rw [deriv_const_mul_field, deriv_id'', mul_one]
      rw [h1, deriv_const]
    have hsub2 : iteratedDeriv 2 F u =
        iteratedDeriv 2 (stationaryPhaseTheta (rFam j) (rInvFam j) (p₀ : ℝ)) u := by
      have hθ_ca : ContDiffAt ℝ 2 (stationaryPhaseTheta (rFam j) (rInvFam j) (p₀ : ℝ)) u :=
        (hθ_cd3.of_le (by norm_num)).contDiffAt (hU_open.mem_nhds hu_open)
      have hl_ca : ContDiffAt ℝ 2 (fun v : ℝ ↦ ξ * v) u :=
        (contDiff_const.mul contDiff_id).contDiffAt
      have heq := iteratedDeriv_sub (n := 2) hθ_ca hl_ca
      change iteratedDeriv 2 (stationaryPhaseTheta (rFam j) (rInvFam j) (p₀ : ℝ) -
        fun v : ℝ ↦ ξ * v) u = _
      rw [heq, hlin2, sub_zero]
    rw [hsub2, hθ_d2 u hu_open]
    have hchain := (hinv j u hu_open).2.1
    have hr'_ne : deriv (rFam j) (rInvFam j u) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hchain; exact zero_ne_one hchain
    have hd_eq : deriv (rInvFam j) u = (deriv (rFam j) (rInvFam j u))⁻¹ :=
      eq_inv_of_mul_eq_one_right hchain
    rw [hd_eq, abs_mul, abs_inv, Nat.abs_cast, ← div_eq_mul_inv]
    have hp₀_ge : (2 : ℝ) ^ m ≤ (p₀ : ℝ) := by
      exact_mod_cast (mem_dyadicIndexSet_iff.mp hp₀).1
    have hr'_le : |deriv (rFam j) (rInvFam j u)| ≤ B := by
      simpa only [iteratedDeriv_one] using (hB j).2.1 1 (by norm_num) u hu_act
    have hr'_pos : 0 < |deriv (rFam j) (rInvFam j u)| := abs_pos.mpr hr'_ne
    exact div_le_div₀ (by positivity) hp₀_ge hr'_pos hr'_le
  have hψ_deriv : ∀ u ∈ Set.Icc a b, HasDerivAt ψ (ψ' u) u := by
    intro u hu
    have hu_open : u ∈ curvedPhaseOpenAnnulus Cγ := hsub_open hu
    have hrInv_da : HasDerivAt (rInvFam j) (deriv (rInvFam j) u) u :=
      (((hcdInv j).differentiableOn (by norm_num)).differentiableAt
        (hU_open.mem_nhds hu_open)).hasDerivAt
    have hinner : HasDerivAt (fun v : ℝ ↦ ((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j v)
        (((p₀ : ℝ) / (2 : ℝ) ^ m) * deriv (rInvFam j) u) u := hrInv_da.const_mul _
    have houter : HasDerivAt (ϕStarFam j)
        (deriv (ϕStarFam j) (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j u))
        (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j u) :=
      ((hcut j).contDiff.differentiable (by simp) _).hasDerivAt
    have hcomp := houter.scomp u hinner
    simpa only [ψ, ψ', Function.comp_def, Complex.real_smul] using hcomp
  have hψ'_cont : ContinuousOn ψ' (Set.Icc a b) := by
    have hrInv_cont : ContinuousOn (rInvFam j) (Set.Icc a b) :=
      (hcdInv j).continuousOn.mono hsub_open
    have hdrInv_cont : ContinuousOn (deriv (rInvFam j)) (Set.Icc a b) := by
      have hcd1 : ContDiffOn ℝ 2 (deriv (rInvFam j)) (curvedPhaseOpenAnnulus Cγ) :=
        ((contDiffOn_succ_iff_deriv_of_isOpen (n := 2) hU_open).mp (by
          simpa only [show (2 : WithTop ℕ∞) + 1 = 3 by norm_num] using hcdInv j)).2.2
      exact hcd1.continuousOn.mono hsub_open
    have hdphi_cont : Continuous (deriv (ϕStarFam j)) :=
      ((contDiff_succ_iff_deriv (n := 0)).mp ((hcut j).contDiff.of_le (by simp))).2.2.continuous
    exact (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul hdrInv_cont)).mul
      (hdphi_cont.comp_continuousOn (continuousOn_const.mul hrInv_cont))
  have hvdc := norm_integral_mul_exp_I_mul_le_of_iteratedDerivWithin_ge_c1
    (k := 2) (ξ := 1) (μ := (2 : ℝ) ^ m / B) (by norm_num) hab.le one_ne_zero hμ_pos
    hF_cd2 hF2_ge hψ_deriv hψ'_cont
  have hψb_le : ‖ψ b‖ ≤ B := by
    simpa only [ψ, iteratedDeriv_zero] using (hB j).2.2.2 0 (Nat.zero_le 2) _
  have hψ'_le : ∀ u ∈ Set.Icc a b, ‖ψ' u‖ ≤ 2 * B ^ 2 := by
    intro u hu
    have hu_act : u ∈ curvedPhaseActiveAnnulus Cγ := hsub_act hu
    dsimp [ψ']
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hratio_le : |(p₀ : ℝ) / (2 : ℝ) ^ m| ≤ 2 := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      have hlt := (mem_dyadicIndexSet_iff.mp hp₀).2
      rw [pow_succ, mul_comm] at hlt
      exact_mod_cast hlt.le
    have hdr_le : |deriv (rInvFam j) u| ≤ B := by
      simpa only [iteratedDeriv_one] using (hB j).1 1 (by norm_num) u hu_act
    have hdphi_le : ‖deriv (ϕStarFam j) (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j u)‖ ≤ B := by
      simpa only [iteratedDeriv_one] using (hB j).2.2.2 1 (by norm_num) _
    calc |(p₀ : ℝ) / (2 : ℝ) ^ m| * |deriv (rInvFam j) u| *
            ‖deriv (ϕStarFam j) (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j u)‖
        ≤ 2 * B * B := by gcongr
      _ = 2 * B ^ 2 := by ring
  have hint_le : (∫ u in a..b, ‖ψ' u‖) ≤ Cγ * (2 * B ^ 2) := by
    have h1 : (∫ u in a..b, ‖ψ' u‖) ≤ ∫ _u in a..b, (2 * B ^ 2) :=
      intervalIntegral.integral_mono_on hab.le (hψ'_cont.norm.intervalIntegrable_of_Icc hab.le)
        intervalIntegrable_const hψ'_le
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (branchHi_sub_branchLo_le hCγ ε) (by positivity))
  have hrpow_eq : (|1| * ((2 : ℝ) ^ m / B)) ^ (-(((2 : ℕ) : ℝ)⁻¹)) =
      Real.sqrt B * (2 : ℝ) ^ (-(m : ℝ) / 2) := by
    rw [abs_one, one_mul, Real.div_rpow (by positivity) hB_nn,
      div_eq_mul_inv, ← Real.rpow_neg hB_nn, neg_neg,
      show ((2 : ℕ) : ℝ)⁻¹ = (1 : ℝ) / 2 by norm_num, ← Real.sqrt_eq_rpow,
      mul_comm, ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul two_pos.le]
    congr 2; ring
  rw [vanDerCorputConst_two, hrpow_eq] at hvdc
  calc ‖∫ u in a..b, ψ u * Complex.exp (Complex.I * (((1 : ℝ) * F u : ℝ) : ℂ))‖
      ≤ 4 * Real.sqrt 2 * (Real.sqrt B * (2 : ℝ) ^ (-(m : ℝ) / 2)) *
          (‖ψ b‖ + ∫ u in a..b, ‖ψ' u‖) := hvdc
    _ ≤ 4 * Real.sqrt 2 * (Real.sqrt B * (2 : ℝ) ^ (-(m : ℝ) / 2)) *
          (B + Cγ * (2 * B ^ 2)) := by
        gcongr
    _ = C₃ * (2 : ℝ) ^ (-(m : ℝ) / 2) := by dsimp [C₃]; ring

end PhaseSmoothness

section SubdivisionAndPairwiseKernel

/-- **General $C^3$ subdivision oscillatory integral lemma**: if `F ∈ C³(U)` and `G ∈ C¹(U)` on an
open set `U ⊇ [a, b]` (`a ≤ b`) satisfy `|F'| + |F''| ≥ Λ > 0`, `|F'''| ≤ M₃`, `‖G‖ ≤ M₀`, and
`‖G'‖ ≤ M₁` on `[a, b]`, then subdividing `[a, b]` into intervals of length `≤ Λ / (4 (M₃ + 1))`
and applying Van der Corput (`k = 2`) or $C^2$ integration by parts on each subinterval yields an
explicit quantitative bound. -/
theorem norm_integral_mul_exp_I_le_of_deriv_add_second_deriv_ge
    {F : ℝ → ℝ} {G : ℝ → ℂ} {U : Set ℝ} {a b Λ M₃ M₀ M₁ : ℝ}
    (hab : a ≤ b) (hU : IsOpen U) (hsub : Set.Icc a b ⊆ U)
    (hΛ : 0 < Λ) (hM₃ : 0 ≤ M₃) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hF : ContDiffOn ℝ 3 F U) (hG : ContDiffOn ℝ 1 G U)
    (hlow : ∀ x ∈ Set.Icc a b, Λ ≤ |deriv F x| + |iteratedDeriv 2 F x|)
    (hF3 : ∀ x ∈ Set.Icc a b, |iteratedDeriv 3 F x| ≤ M₃)
    (hG0 : ∀ x ∈ Set.Icc a b, ‖G x‖ ≤ M₀)
    (hG1 : ∀ x ∈ Set.Icc a b, ‖deriv G x‖ ≤ M₁) :
    ‖∫ x in a..b, G x * Complex.exp (Complex.I * (F x : ℂ))‖ ≤
      (8 * Real.sqrt 2 * Λ ^ (-(1 : ℝ) / 2) + 4 * Λ⁻¹) *
        ((4 * (b - a) * (M₃ + 1) / Λ + 1) * M₀ + (b - a) * (M₀ + M₁)) := by
  by_cases heq : a = b
  · subst heq
    rw [intervalIntegral.integral_same, norm_zero]
    positivity
  have hlt : a < b := lt_of_le_of_ne hab heq
  let hstep : ℝ := Λ / (4 * (M₃ + 1))
  have hhstep_pos : 0 < hstep := by dsimp [hstep]; positivity
  let N : ℕ := Nat.floor ((b - a) / hstep) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  have hstep_le : (b - a) / (N : ℝ) ≤ hstep := by
    rw [div_le_iff₀ hN_pos]
    have hlt_floor : (b - a) / hstep < (N : ℝ) := by
      dsimp [N]
      exact_mod_cast Nat.lt_floor_add_one ((b - a) / hstep)
    have hmul := mul_lt_mul_of_pos_right hlt_floor hhstep_pos
    rw [div_mul_cancel₀ _ hhstep_pos.ne'] at hmul
    linarith
  have hN_le : (N : ℝ) ≤ 4 * (b - a) * (M₃ + 1) / Λ + 1 := by
    dsimp [N, hstep]
    have hfl : (Nat.floor ((b - a) / (Λ / (4 * (M₃ + 1)))) : ℝ) ≤
        (b - a) / (Λ / (4 * (M₃ + 1))) := Nat.floor_le (by positivity)
    have hrew : (b - a) / (Λ / (4 * (M₃ + 1))) = 4 * (b - a) * (M₃ + 1) / Λ := by
      field_simp [hΛ.ne']
    push_cast
    linarith
  let pts : ℕ → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / (N : ℝ))
  have hpts0 : pts 0 = a := by simp [pts]
  have hptsN : pts N = b := by
    dsimp [pts]
    rw [mul_div_cancel₀ _ hN_pos.ne']
    ring
  have hpts_lt : ∀ k : ℕ, pts k < pts (k + 1) := fun k ↦ by
    dsimp [pts]
    have hd_pos : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hlt) hN_pos
    push_cast
    linarith
  have hpts_sub : ∀ k : ℕ, pts (k + 1) - pts k = (b - a) / (N : ℝ) := fun k ↦ by
    dsimp [pts]; push_cast; ring
  have hpts_mem : ∀ k ≤ N, pts k ∈ Set.Icc a b := fun k hk ↦ by
    dsimp [pts]
    have h0 : 0 ≤ (k : ℝ) * ((b - a) / (N : ℝ)) := by positivity
    have h1 : (k : ℝ) * ((b - a) / (N : ℝ)) ≤ b - a := by
      have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
      calc (k : ℝ) * ((b - a) / (N : ℝ))
          ≤ (N : ℝ) * ((b - a) / (N : ℝ)) := by gcongr
        _ = b - a := mul_div_cancel₀ _ hN_pos.ne'
    exact ⟨by linarith, by linarith⟩
  have hint_sub : ∀ k < N,
      IntervalIntegrable (fun x ↦ G x * Complex.exp (Complex.I * (F x : ℂ))) volume
        (pts k) (pts (k + 1)) := by
    intro k hk
    have hsub_k : Set.Icc (pts k) (pts (k + 1)) ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (hpts_mem k hk.le).1 (hpts_mem (k + 1) hk).2
    have hcont_k : ContinuousOn (fun x ↦ G x * Complex.exp (Complex.I * (F x : ℂ)))
        (Set.Icc (pts k) (pts (k + 1))) :=
      (hG.continuousOn.mono (hsub_k.trans hsub)).mul
        (Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul
            (Complex.continuous_ofReal.comp_continuousOn
              (hF.continuousOn.mono (hsub_k.trans hsub)))))
    exact hcont_k.intervalIntegrable_of_Icc (hpts_lt k).le
  have hsum_int :
      (∫ x in a..b, G x * Complex.exp (Complex.I * (F x : ℂ))) =
        ∑ k ∈ Finset.range N,
          ∫ x in pts k..pts (k + 1), G x * Complex.exp (Complex.I * (F x : ℂ)) := by
    rw [← hpts0, ← hptsN]
    exact (intervalIntegral.sum_integral_adjacent_intervals hint_sub).symm
  have hpiece : ∀ k ∈ Finset.range N,
      ‖∫ x in pts k..pts (k + 1), G x * Complex.exp (Complex.I * (F x : ℂ))‖ ≤
        (8 * Real.sqrt 2 * Λ ^ (-(1 : ℝ) / 2) + 4 * Λ⁻¹) *
          (M₀ + (pts (k + 1) - pts k) * (M₀ + M₁)) := by
    intro k hk
    have hk_lt : k < N := Finset.mem_range.mp hk
    let c := pts k
    let d := pts (k + 1)
    have hcd : c < d := hpts_lt k
    have hcd_le : d - c ≤ hstep := by
      simpa only [c, d, hpts_sub k] using hstep_le
    have hsub_cd : Set.Icc c d ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (hpts_mem k hk_lt.le).1 (hpts_mem (k + 1) hk_lt).2
    have hsub_cdU : Set.Icc c d ⊆ U := hsub_cd.trans hsub
    have hF_cd2 : ContDiffOn ℝ 2 F (Set.Icc c d) := (hF.of_le (by norm_num)).mono hsub_cdU
    have hG_cd1 : ContDiffOn ℝ 1 G (Set.Icc c d) := hG.mono hsub_cdU
    have hF_d1_eq : ∀ x ∈ Set.Icc c d, derivWithin F (Set.Icc c d) x = deriv F x := fun x hx ↦
      ((hF.differentiableOn (by norm_num)).differentiableAt
        (hU.mem_nhds (hsub_cdU hx))).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hcd x hx)
    have hF_d2_eq : ∀ x ∈ Set.Icc c d,
        iteratedDerivWithin 2 F (Set.Icc c d) x = iteratedDeriv 2 F x := fun x hx ↦
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hcd)
        ((hF.of_le (by norm_num)).contDiffAt (hU.mem_nhds (hsub_cdU hx))) hx
    have hG_d1_eq : ∀ x ∈ Set.Icc c d, derivWithin G (Set.Icc c d) x = deriv G x := fun x hx ↦
      (hG.differentiableOn (by norm_num) |>.differentiableAt
        (hU.mem_nhds (hsub_cdU hx))).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hcd x hx)
    have hexp_rew :
        (∫ x in c..d, G x * Complex.exp (Complex.I * (F x : ℂ))) =
          ∫ x in c..d, G x * Complex.exp (Complex.I * (((1 : ℝ) * F x : ℝ) : ℂ)) := by
      congr 1 with x; rw [one_mul]
    by_cases hex : ∃ y₀ ∈ Set.Icc c d, Λ / 2 ≤ |iteratedDeriv 2 F y₀|
    · obtain ⟨y₀, hy₀, hge0⟩ := hex
      have hF2_ge : ∀ x ∈ Set.Icc c d,
          Λ / 4 ≤ |iteratedDerivWithin 2 F (Set.Icc c d) x| := by
        intro x hx
        rw [hF_d2_eq x hx]
        have hF2_cd : ContDiffOn ℝ 1 (iteratedDeriv 2 F) U := by
          have h1 := ((contDiffOn_succ_iff_deriv_of_isOpen (n := 2) hU).mp (by
            simpa only [show (2 : WithTop ℕ∞) + 1 = 3 by norm_num] using hF)).2.2
          have h2 := ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hU).mp (by
            simpa only [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num] using h1)).2.2
          refine h2.congr fun t _ ↦ ?_
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hdiff_F2 : ∀ t ∈ Set.Icc c d,
            HasDerivAt (iteratedDeriv 2 F) (iteratedDeriv 3 F t) t := by
          intro t ht
          have hda := (hF2_cd.differentiableOn (by norm_num)).differentiableAt
            (hU.mem_nhds (hsub_cdU ht))
          simpa only [iteratedDeriv_succ] using hda.hasDerivAt
        have hmvt : ‖iteratedDeriv 2 F x - iteratedDeriv 2 F y₀‖ ≤ M₃ * ‖x - y₀‖ := by
          refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := iteratedDeriv 3 F)
            (fun t ht ↦ (hdiff_F2 t ht).hasDerivWithinAt) (fun t ht ↦ ?_)
            (convex_Icc c d) hy₀ hx
          rw [Real.norm_eq_abs]
          exact hF3 t (hsub_cd ht)
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
        have hdist : |x - y₀| ≤ d - c := by
          rw [abs_le]
          constructor <;> linarith [hx.1, hx.2, hy₀.1, hy₀.2]
        have hlip : |iteratedDeriv 2 F x - iteratedDeriv 2 F y₀| ≤ Λ / 4 := by
          calc |iteratedDeriv 2 F x - iteratedDeriv 2 F y₀|
              ≤ M₃ * |x - y₀| := hmvt
            _ ≤ M₃ * (d - c) := mul_le_mul_of_nonneg_left hdist hM₃
            _ ≤ M₃ * hstep := mul_le_mul_of_nonneg_left hcd_le hM₃
            _ = (M₃ / (M₃ + 1)) * (Λ / 4) := by dsimp [hstep]; field_simp
            _ ≤ 1 * (Λ / 4) := by
                gcongr
                rw [div_le_one (by linarith)]
                linarith
            _ = Λ / 4 := one_mul _
        have htri := abs_sub_abs_le_abs_sub (iteratedDeriv 2 F y₀) (iteratedDeriv 2 F x)
        rw [abs_sub_comm] at htri
        linarith
      have hG_deriv : ∀ x ∈ Set.Icc c d, HasDerivAt G (deriv G x) x := fun x hx ↦
        ((hG.differentiableOn (by norm_num)).differentiableAt
          (hU.mem_nhds (hsub_cdU hx))).hasDerivAt
      have hG'_cont : ContinuousOn (deriv G) (Set.Icc c d) := by
        have hcd0 := ((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hU).mp (by
          simpa only [show (0 : WithTop ℕ∞) + 1 = 1 by norm_num] using hG)).2.2
        exact hcd0.continuousOn.mono hsub_cdU
      rw [hexp_rew]
      have hvdc := norm_integral_mul_exp_I_mul_le_of_iteratedDerivWithin_ge_c1
        (k := 2) (ξ := 1) (μ := Λ / 4) (by norm_num) hcd.le one_ne_zero (by positivity)
        hF_cd2 hF2_ge hG_deriv hG'_cont
      have hrpow : (|1| * (Λ / 4)) ^ (-(((2 : ℕ) : ℝ)⁻¹)) = 2 * Λ ^ (-(1 : ℝ) / 2) := by
        rw [abs_one, one_mul, Real.div_rpow hΛ.le (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), neg_neg,
          show ((2 : ℕ) : ℝ)⁻¹ = (1 : ℝ) / 2 by norm_num,
          ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
        congr 2; ring
      rw [vanDerCorputConst_two, hrpow] at hvdc
      have hGb : ‖G d‖ ≤ M₀ := hG0 d (hsub_cd (Set.right_mem_Icc.mpr hcd.le))
      have hintG' : (∫ x in c..d, ‖deriv G x‖) ≤ (d - c) * M₁ := by
        have h1 : (∫ x in c..d, ‖deriv G x‖) ≤ ∫ _x in c..d, M₁ :=
          intervalIntegral.integral_mono_on hcd.le (hG'_cont.norm.intervalIntegrable_of_Icc hcd.le)
            intervalIntegrable_const fun x hx ↦ hG1 x (hsub_cd hx)
        rwa [intervalIntegral.integral_const, smul_eq_mul] at h1
      calc ‖∫ x in c..d, G x * Complex.exp (Complex.I * (((1 : ℝ) * F x : ℝ) : ℂ))‖
          ≤ 4 * Real.sqrt 2 * (2 * Λ ^ (-(1 : ℝ) / 2)) * (‖G d‖ + ∫ x in c..d, ‖deriv G x‖) :=
            hvdc
        _ ≤ 8 * Real.sqrt 2 * Λ ^ (-(1 : ℝ) / 2) * (M₀ + (d - c) * (M₀ + M₁)) := by
            have hcoeff : 4 * Real.sqrt 2 * (2 * Λ ^ (-(1 : ℝ) / 2)) =
                8 * Real.sqrt 2 * Λ ^ (-(1 : ℝ) / 2) := by ring
            rw [hcoeff]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            nlinarith [hcd.le]
        _ ≤ (8 * Real.sqrt 2 * Λ ^ (-(1 : ℝ) / 2) + 4 * Λ⁻¹) *
              (M₀ + (d - c) * (M₀ + M₁)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by nlinarith [hcd.le])
            linarith [inv_nonneg.mpr hΛ.le]
    · push Not at hex
      have hF1_ge : ∀ x ∈ Set.Icc c d, Λ / 2 ≤ |derivWithin F (Set.Icc c d) x| := by
        intro x hx
        rw [hF_d1_eq x hx]
        have h1 := hlow x (hsub_cd hx)
        have h2 := hex x hx
        linarith
      have hF2_le : ∀ x ∈ Set.Icc c d, |iteratedDerivWithin 2 F (Set.Icc c d) x| ≤ Λ / 2 := by
        intro x hx
        rw [hF_d2_eq x hx]
        exact (hex x hx).le
      rw [hexp_rew]
      have hibp := norm_integral_mul_exp_I_le_of_c2_ibp (ξ := 1) (m := Λ / 2)
        (M₀ := M₀) (M₁ := M₁) (M₂ := Λ / 2)
        hcd.le one_ne_zero (by positivity) hM₀ hM₁ (by positivity)
        hF_cd2 hF1_ge hF2_le hG_cd1 (fun x hx ↦ hG0 x (hsub_cd hx))
        (fun x hx ↦ by rw [hG_d1_eq x hx]; exact hG1 x (hsub_cd hx))
      have hsimp_ibp :
          1 / |(1 : ℝ)| *
              (2 * M₀ / (Λ / 2) + (d - c) * (M₁ / (Λ / 2) + M₀ * (Λ / 2) / (Λ / 2) ^ 2)) =
            Λ⁻¹ * (4 * M₀ + 2 * (d - c) * (M₀ + M₁)) := by
        rw [abs_one, div_one]
        field_simp [hΛ.ne']
        ring
      rw [hsimp_ibp] at hibp
      calc ‖∫ x in c..d, G x * Complex.exp (Complex.I * (((1 : ℝ) * F x : ℝ) : ℂ))‖
          ≤ Λ⁻¹ * (4 * M₀ + 2 * (d - c) * (M₀ + M₁)) := hibp
        _ ≤ 4 * Λ⁻¹ * (M₀ + (d - c) * (M₀ + M₁)) := by
            have h0 : 0 ≤ (d - c) * (M₀ + M₁) := by nlinarith [hcd.le]
            nlinarith [inv_nonneg.mpr hΛ.le]
        _ ≤ (8 * Real.sqrt 2 * Λ ^ (-(1 : ℝ) / 2) + 4 * Λ⁻¹) *
              (M₀ + (d - c) * (M₀ + M₁)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by nlinarith [hcd.le])
            have : 0 ≤ 8 * Real.sqrt 2 * Λ ^ (-(1 : ℝ) / 2) := by positivity
            linarith
  rw [hsum_int]
  calc ‖∑ k ∈ Finset.range N,
          ∫ x in pts k..pts (k + 1), G x * Complex.exp (Complex.I * (F x : ℂ))‖
      ≤ ∑ k ∈ Finset.range N,
          ‖∫ x in pts k..pts (k + 1), G x * Complex.exp (Complex.I * (F x : ℂ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range N,
          (8 * Real.sqrt 2 * Λ ^ (-(1 : ℝ) / 2) + 4 * Λ⁻¹) *
            (M₀ + (pts (k + 1) - pts k) * (M₀ + M₁)) :=
        Finset.sum_le_sum hpiece
    _ = (8 * Real.sqrt 2 * Λ ^ (-(1 : ℝ) / 2) + 4 * Λ⁻¹) *
          ((N : ℝ) * M₀ + (b - a) * (M₀ + M₁)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, ← Finset.sum_mul]
        congr 2
        simp_rw [hpts_sub]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hN_pos.ne']
    _ ≤ (8 * Real.sqrt 2 * Λ ^ (-(1 : ℝ) / 2) + 4 * Λ⁻¹) *
          ((4 * (b - a) * (M₃ + 1) / Λ + 1) * M₀ + (b - a) * (M₀ + M₁)) := by
        gcongr

/-- Pairwise $T T^*$ branch kernel
`K_{p₀, p₁}^ε(w) := ∫ y, psiBranch ... p₀ ε y * conj (psiBranch ... p₁ ε (y - w))`. -/
noncomputable def pairwiseKernel (r rInv : ℝ → ℝ) (ϕStar : ℝ → ℂ)
    (m : ℕ) (p₀ p₁ : ℝ) (ε : Bool) (w : ℝ) : ℂ :=
  ∫ y : ℝ, psiBranch r rInv ϕStar m p₀ ε y * starRingEnd ℂ (psiBranch r rInv ϕStar m p₁ ε (y - w))

theorem pairwiseKernel_def (r rInv : ℝ → ℝ) (ϕStar : ℝ → ℂ)
    (m : ℕ) (p₀ p₁ : ℝ) (ε : Bool) (w : ℝ) :
    pairwiseKernel r rInv ϕStar m p₀ p₁ ε w =
      ∫ y : ℝ, psiBranch r rInv ϕStar m p₀ ε y *
        starRingEnd ℂ (psiBranch r rInv ϕStar m p₁ ε (y - w)) := by
  rfl

/-- Compact support of `pairwiseKernel`: vanishes identically whenever `2 * Cγ ≤ |w|`. -/
theorem pairwiseKernel_eq_zero_of_two_mul_le
    {Cγ : ℝ} {rFam rInvFam : ℤ → ℝ → ℝ} {ϕStarFam : ℤ → ℝ → ℂ}
    (hPhase : IsUniformCurvedStationaryPhaseFamily Cγ rFam rInvFam ϕStarFam)
    (j : ℤ) {m p₀ p₁ : ℕ} (hp₀ : p₀ ∈ dyadicIndexSet m) (hp₁ : p₁ ∈ dyadicIndexSet m)
    (ε : Bool) {w : ℝ} (hw : 2 * Cγ ≤ |w|) :
    pairwiseKernel (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) (p₁ : ℝ) ε w = 0 := by
  obtain ⟨_, _, _, _, _, _, hsupp, _, _, _, _⟩ := hPhase
  rw [pairwiseKernel_def]
  refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
  change psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) ε y *
      starRingEnd ℂ (psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₁ : ℝ) ε (y - w)) = 0
  by_contra hne
  have h1 : psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) ε y ≠ 0 :=
    left_ne_zero_of_mul hne
  have h2 : psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₁ : ℝ) ε (y - w) ≠ 0 := fun h0 ↦
    right_ne_zero_of_mul hne (by rw [h0, map_zero])
  rw [psiBranch_def] at h1 h2
  split_ifs at h1 with hs1
  · split_ifs at h2 with hs2
    · have hp1 : ϕStarFam j (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j y) ≠ 0 := fun h0 ↦
        h1 (by rw [h0, mul_zero])
      have hp2 : ϕStarFam j (((p₁ : ℝ) / (2 : ℝ) ^ m) * rInvFam j (y - w)) ≠ 0 := fun h0 ↦
        h2 (by rw [h0, mul_zero])
      have hb1 := (hsupp j m p₀ hp₀ y hp1).2
      have hb2 := (hsupp j m p₁ hp₁ (y - w) hp2).2
      have htri : |w| ≤ |y| + |y - w| := by
        simpa only [sub_sub_cancel] using abs_sub y (y - w)
      linarith
    · exact h2 rfl
  · exact h1 rfl

/-- **Bound 5B (Off-diagonal pairwise kernel decay)**: there exists `C₄ ≥ 0` (depending only on
the uniform curved stationary-phase family) such that for all `j : ℤ`, `m : ℕ`,
`p₀, p₁ ∈ dyadicIndexSet m` with `p₀ ≠ p₁`, `ε : Bool`, and `w : ℝ`,
`‖pairwiseKernel (rFam j) (rInvFam j) (ϕStarFam j) m p₀ p₁ ε w‖ ≤ C₄ * 2^m * |p₀ - p₁|^(-3/2)`. -/
theorem exists_norm_pairwiseKernel_le
    {Cγ : ℝ} {rFam rInvFam : ℤ → ℝ → ℝ} {ϕStarFam : ℤ → ℝ → ℂ}
    (hPhase : IsUniformCurvedStationaryPhaseFamily Cγ rFam rInvFam ϕStarFam) :
    ∃ C₄ ≥ (0 : ℝ), ∀ (j : ℤ) (m : ℕ), ∀ p₀ ∈ dyadicIndexSet m, ∀ p₁ ∈ dyadicIndexSet m,
      p₀ ≠ p₁ → ∀ (ε : Bool) (w : ℝ),
        ‖pairwiseKernel (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) (p₁ : ℝ) ε w‖ ≤
          C₄ * (2 : ℝ) ^ m * |(p₀ : ℝ) - (p₁ : ℝ)| ^ (-(3 : ℝ) / 2) := by
  obtain ⟨hCγ, hcut, _, hcdInv, _, hinv, _, ⟨c₀, hc₀, hlow⟩, ⟨B, hB_nn, hB⟩, _, _⟩ := id hPhase
  have h1_active : (1 : ℝ) ∈ curvedPhaseActiveAnnulus Cγ := by
    rw [mem_curvedPhaseActiveAnnulus_iff, abs_one]
    exact ⟨inv_le_one_of_one_le₀ (by linarith), by linarith⟩
  have hB_pos : 0 < B := by
    have h1 := (hlow 0).1 1 (curvedPhaseActiveAnnulus_subset_open hCγ h1_active)
    have h2 : |deriv (rFam 0) (rInvFam 0 1)| ≤ B := by
      simpa only [iteratedDeriv_one] using (hB 0).2.1 1 (by norm_num) 1 h1_active
    linarith
  let c₁ : ℝ := c₀ ^ 2 / (c₀ + B + B ^ 3)
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  let A₁ : ℝ := 8 * Real.sqrt 2 + 4 * c₁ ^ (-(1 : ℝ) / 2)
  let A₂ : ℝ := (4 * Cγ * (4 * B + 1) + c₁) * B ^ 2 + Cγ * c₁ * (B ^ 2 + 4 * B ^ 3)
  let C₄ : ℝ := A₁ * A₂ * c₁ ^ (-(3 : ℝ) / 2)
  refine ⟨C₄, by dsimp [C₄, A₁, A₂]; positivity, fun j m p₀ hp₀ p₁ hp₁ hne ε w ↦ ?_⟩
  let a₀ : ℝ := max (branchLo Cγ ε) (branchLo Cγ ε + w)
  let b₀ : ℝ := min (branchHi Cγ ε) (branchHi Cγ ε + w)
  by_cases hba : b₀ ≤ a₀
  · have hzero : pairwiseKernel (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) (p₁ : ℝ) ε w = 0 := by
      rw [pairwiseKernel_def]
      have hne_pt : ∀ y : ℝ, y ≠ a₀ →
          psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) ε y *
            starRingEnd ℂ (psiBranch (rFam j) (rInvFam j) (ϕStarFam j) m (p₁ : ℝ) ε (y - w)) =
              0 := by
        intro y hy
        by_cases h1 : y ∈ Set.Icc (branchLo Cγ ε) (branchHi Cγ ε)
        · have h2 : y - w ∉ Set.Icc (branchLo Cγ ε) (branchHi Cγ ε) := by
            intro hm2
            have ha_le : a₀ ≤ y := max_le h1.1 (by linarith [hm2.1])
            have hy_le : y ≤ b₀ := le_min h1.2 (by linarith [hm2.2])
            exact hy (le_antisymm (hy_le.trans hba) ha_le)
          rw [psiBranch_eq_zero_of_notMem_branchIcc hPhase j hp₁ ε h2, map_zero, mul_zero]
        · rw [psiBranch_eq_zero_of_notMem_branchIcc hPhase j hp₀ ε h1, zero_mul]
      refine integral_eq_zero_of_ae ?_
      have hae : ∀ᵐ y ∂volume, y ≠ a₀ := by
        rw [ae_iff]; simp
      exact hae.mono fun y hy ↦ hne_pt y hy
    rw [hzero, norm_zero]
    positivity
  push Not at hba
  have hsub1 : Set.Icc a₀ b₀ ⊆ Set.Icc (branchLo Cγ ε) (branchHi Cγ ε) :=
    Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hsub2 : ∀ y ∈ Set.Icc a₀ b₀, y - w ∈ Set.Icc (branchLo Cγ ε) (branchHi Cγ ε) :=
    fun y hy ↦ ⟨by linarith [le_max_right (branchLo Cγ ε) (branchLo Cγ ε + w), hy.1],
      by linarith [min_le_right (branchHi Cγ ε) (branchHi Cγ ε + w), hy.2]⟩
  have hlen_le : b₀ - a₀ ≤ Cγ := by
    have h1 : b₀ ≤ branchHi Cγ ε := min_le_left _ _
    have h2 : branchLo Cγ ε ≤ a₀ := le_max_left _ _
    linarith [branchHi_sub_branchLo_le hCγ ε]
  let U : Set ℝ :=
    curvedPhaseOpenAnnulus Cγ ∩ ((fun y : ℝ ↦ y - w) ⁻¹' curvedPhaseOpenAnnulus Cγ)
  have hU_open : IsOpen U :=
    (isOpen_curvedPhaseOpenAnnulus Cγ).inter
      ((isOpen_curvedPhaseOpenAnnulus Cγ).preimage (continuous_id.sub continuous_const))
  have hsubU : Set.Icc a₀ b₀ ⊆ U := fun y hy ↦
    ⟨branchIcc_subset_open hCγ ε (hsub1 hy), branchIcc_subset_open hCγ ε (hsub2 y hy)⟩
  let Φ : ℝ → ℝ := fun y ↦
    stationaryPhaseTheta (rFam j) (rInvFam j) (p₀ : ℝ) y -
      stationaryPhaseTheta (rFam j) (rInvFam j) (p₁ : ℝ) (y - w)
  let G : ℝ → ℂ := fun y ↦
    ϕStarFam j (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j y) *
      starRingEnd ℂ (ϕStarFam j (((p₁ : ℝ) / (2 : ℝ) ^ m) * rInvFam j (y - w)))
  have hker_eq :
      pairwiseKernel (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) (p₁ : ℝ) ε w =
        ∫ y in a₀..b₀, G y * Complex.exp (Complex.I * (Φ y : ℂ)) := by
    rw [pairwiseKernel_def, integral_eq_intervalIntegral_of_support_subset_Icc hba.le]
    · refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hba.le] at hy
      have hs1 := cond_sign_of_mem_branchIcc hCγ ε (hsub1 hy)
      have hs2 := cond_sign_of_mem_branchIcc hCγ ε (hsub2 y hy)
      simp only [psiBranch_def, hs1, hs2, ↓reduceIte]
      dsimp [G, Φ]
      rw [map_mul, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [show (Complex.exp
              (Complex.I * (stationaryPhaseTheta (rFam j) (rInvFam j) (p₀ : ℝ) y : ℂ)) *
              ϕStarFam j (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j y)) *
            (Complex.exp (-Complex.I *
              (stationaryPhaseTheta (rFam j) (rInvFam j) (p₁ : ℝ) (y - w) : ℂ)) *
              starRingEnd ℂ (ϕStarFam j (((p₁ : ℝ) / (2 : ℝ) ^ m) * rInvFam j (y - w)))) =
          (ϕStarFam j (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j y) *
            starRingEnd ℂ (ϕStarFam j (((p₁ : ℝ) / (2 : ℝ) ^ m) * rInvFam j (y - w)))) *
          (Complex.exp (Complex.I * (stationaryPhaseTheta (rFam j) (rInvFam j) (p₀ : ℝ) y : ℂ)) *
            Complex.exp (-Complex.I *
              (stationaryPhaseTheta (rFam j) (rInvFam j) (p₁ : ℝ) (y - w) : ℂ))) by ring,
        ← Complex.exp_add]
      congr 2; push_cast; ring
    · intro y hy
      by_cases h1 : y ∈ Set.Icc (branchLo Cγ ε) (branchHi Cγ ε)
      · have h2 : y - w ∉ Set.Icc (branchLo Cγ ε) (branchHi Cγ ε) := fun hm2 ↦
          hy ⟨max_le h1.1 (by linarith [hm2.1]), le_min h1.2 (by linarith [hm2.2])⟩
        rw [psiBranch_eq_zero_of_notMem_branchIcc hPhase j hp₁ ε h2, map_zero, mul_zero]
      · rw [psiBranch_eq_zero_of_notMem_branchIcc hPhase j hp₀ ε h1, zero_mul]
  rw [hker_eq]
  obtain ⟨hθ0_cd3, hθ0_d1, hθ0_d2, hθ0_d3⟩ :=
    contDiffOn_and_derivs_stationaryPhaseTheta hPhase j (p₀ : ℝ)
  obtain ⟨hθ1_cd3, hθ1_d1, hθ1_d2, hθ1_d3⟩ :=
    contDiffOn_and_derivs_stationaryPhaseTheta hPhase j (p₁ : ℝ)
  have hθ1_shift_cd3 : ContDiffOn ℝ 3
      (fun y : ℝ ↦ stationaryPhaseTheta (rFam j) (rInvFam j) (p₁ : ℝ) (y - w)) U :=
    hθ1_cd3.comp (contDiffOn_id.sub contDiffOn_const) fun y hy ↦ hy.2
  have hΦ_cd3 : ContDiffOn ℝ 3 Φ U :=
    (hθ0_cd3.mono Set.inter_subset_left).sub hθ1_shift_cd3
  have hG_cd1 : ContDiffOn ℝ 1 G U := by
    have h1 : ContDiffOn ℝ 1 (fun y : ℝ ↦ ϕStarFam j (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j y)) U :=
      ((hcut j).contDiff.of_le (by simp)).comp_contDiffOn
        (contDiffOn_const.mul (((hcdInv j).of_le (by norm_num)).mono Set.inter_subset_left))
    have h2 : ContDiffOn ℝ 1
        (fun y : ℝ ↦ starRingEnd ℂ (ϕStarFam j (((p₁ : ℝ) / (2 : ℝ) ^ m) * rInvFam j (y - w))))
        U := by
      have hcomp : ContDiffOn ℝ 1
          (fun y : ℝ ↦ ϕStarFam j (((p₁ : ℝ) / (2 : ℝ) ^ m) * rInvFam j (y - w))) U :=
        ((hcut j).contDiff.of_le (by simp)).comp_contDiffOn
          (contDiffOn_const.mul
            (((hcdInv j).of_le (by norm_num)).comp (contDiffOn_id.sub contDiffOn_const)
              fun y hy ↦ hy.2))
      exact Complex.conjCLE.contDiff.comp_contDiffOn hcomp
    exact h1.mul h2
  have hΦ_d1 : ∀ y ∈ U, deriv Φ y = (p₀ : ℝ) * rInvFam j y - (p₁ : ℝ) * rInvFam j (y - w) := by
    intro y hy
    have h1 : HasDerivAt (stationaryPhaseTheta (rFam j) (rInvFam j) (p₀ : ℝ))
        ((p₀ : ℝ) * rInvFam j y) y := by
      rw [← hθ0_d1 y hy.1]
      exact ((hθ0_cd3.differentiableOn (by norm_num)).differentiableAt
        ((isOpen_curvedPhaseOpenAnnulus Cγ).mem_nhds hy.1)).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ stationaryPhaseTheta (rFam j) (rInvFam j) (p₁ : ℝ) (t - w))
        ((p₁ : ℝ) * rInvFam j (y - w)) y := by
      have ha : HasDerivAt (stationaryPhaseTheta (rFam j) (rInvFam j) (p₁ : ℝ))
          ((p₁ : ℝ) * rInvFam j (y - w)) (y - w) := by
        rw [← hθ1_d1 (y - w) hy.2]
        exact ((hθ1_cd3.differentiableOn (by norm_num)).differentiableAt
          ((isOpen_curvedPhaseOpenAnnulus Cγ).mem_nhds hy.2)).hasDerivAt
      simpa only [Function.comp_def, mul_one] using ha.comp y ((hasDerivAt_id' y).sub_const w)
    exact (h1.sub h2).deriv
  have hΦ_d2 : ∀ y ∈ U,
      iteratedDeriv 2 Φ y =
        (p₀ : ℝ) * deriv (rInvFam j) y - (p₁ : ℝ) * deriv (rInvFam j) (y - w) := by
    intro y hy
    have hev : deriv Φ =ᶠ[𝓝 y]
        fun t ↦ (p₀ : ℝ) * rInvFam j t - (p₁ : ℝ) * rInvFam j (t - w) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hy, hΦ_d1⟩
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
    have h1 : HasDerivAt (fun t : ℝ ↦ (p₀ : ℝ) * rInvFam j t) ((p₀ : ℝ) * deriv (rInvFam j) y) y :=
      ((((hcdInv j).differentiableOn (by norm_num)).differentiableAt
        ((isOpen_curvedPhaseOpenAnnulus Cγ).mem_nhds hy.1)).hasDerivAt).const_mul _
    have h2 : HasDerivAt (fun t : ℝ ↦ (p₁ : ℝ) * rInvFam j (t - w))
        ((p₁ : ℝ) * deriv (rInvFam j) (y - w)) y := by
      have ha : HasDerivAt (rInvFam j) (deriv (rInvFam j) (y - w)) (y - w) :=
        (((hcdInv j).differentiableOn (by norm_num)).differentiableAt
          ((isOpen_curvedPhaseOpenAnnulus Cγ).mem_nhds hy.2)).hasDerivAt
      simpa only [Function.comp_def, mul_one] using
        (ha.comp y ((hasDerivAt_id' y).sub_const w)).const_mul _
    exact (h1.sub h2).deriv
  have hΦ_d3 : ∀ y ∈ U,
      iteratedDeriv 3 Φ y =
        (p₀ : ℝ) * iteratedDeriv 2 (rInvFam j) y -
          (p₁ : ℝ) * iteratedDeriv 2 (rInvFam j) (y - w) := by
    intro y hy
    have hev : iteratedDeriv 2 Φ =ᶠ[𝓝 y]
        fun t ↦ (p₀ : ℝ) * deriv (rInvFam j) t - (p₁ : ℝ) * deriv (rInvFam j) (t - w) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hy, hΦ_d2⟩
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hdr_cd2 : ContDiffOn ℝ 2 (deriv (rInvFam j)) (curvedPhaseOpenAnnulus Cγ) :=
      ((contDiffOn_succ_iff_deriv_of_isOpen (n := 2) (isOpen_curvedPhaseOpenAnnulus Cγ)).mp (by
        simpa only [show (2 : WithTop ℕ∞) + 1 = 3 by norm_num] using hcdInv j)).2.2
    have h1 : HasDerivAt (fun t : ℝ ↦ (p₀ : ℝ) * deriv (rInvFam j) t)
        ((p₀ : ℝ) * iteratedDeriv 2 (rInvFam j) y) y := by
      have ha := ((hdr_cd2.differentiableOn (by norm_num)).differentiableAt
        ((isOpen_curvedPhaseOpenAnnulus Cγ).mem_nhds hy.1)).hasDerivAt
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ha.const_mul (p₀ : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ (p₁ : ℝ) * deriv (rInvFam j) (t - w))
        ((p₁ : ℝ) * iteratedDeriv 2 (rInvFam j) (y - w)) y := by
      have ha := ((hdr_cd2.differentiableOn (by norm_num)).differentiableAt
        ((isOpen_curvedPhaseOpenAnnulus Cγ).mem_nhds hy.2)).hasDerivAt
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      simpa only [Function.comp_def, mul_one] using
        (ha.comp y ((hasDerivAt_id' y).sub_const w)).const_mul (p₁ : ℝ)
    exact (h1.sub h2).deriv
  have hdiff_ge1 : (1 : ℝ) ≤ |(p₀ : ℝ) - (p₁ : ℝ)| := by
    have hne_int : (p₀ : ℤ) - (p₁ : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    have h1 : (1 : ℤ) ≤ |(p₀ : ℤ) - (p₁ : ℤ)| := Int.one_le_abs hne_int
    exact_mod_cast h1
  have hdiff_le : |(p₀ : ℝ) - (p₁ : ℝ)| ≤ (2 : ℝ) ^ m := by
    have h0_lo : (2 : ℝ) ^ m ≤ (p₀ : ℝ) := by exact_mod_cast (mem_dyadicIndexSet_iff.mp hp₀).1
    have h0_hi : (p₀ : ℝ) < 2 * (2 : ℝ) ^ m := by
      have := (mem_dyadicIndexSet_iff.mp hp₀).2
      rw [pow_succ, mul_comm] at this
      exact_mod_cast this
    have h1_lo : (2 : ℝ) ^ m ≤ (p₁ : ℝ) := by exact_mod_cast (mem_dyadicIndexSet_iff.mp hp₁).1
    have h1_hi : (p₁ : ℝ) < 2 * (2 : ℝ) ^ m := by
      have := (mem_dyadicIndexSet_iff.mp hp₁).2
      rw [pow_succ, mul_comm] at this
      exact_mod_cast this
    rw [abs_le]
    constructor <;> linarith
  let Λ : ℝ := c₁ * |(p₀ : ℝ) - (p₁ : ℝ)|
  have hΛ_pos : 0 < Λ := by dsimp [Λ]; positivity
  have hlow_Φ : ∀ y ∈ Set.Icc a₀ b₀, Λ ≤ |deriv Φ y| + |iteratedDeriv 2 Φ y| := by
    intro y hy
    have hyU : y ∈ U := hsubU hy
    have hy_act1 : y ∈ curvedPhaseActiveAnnulus Cγ := branchIcc_subset_active hCγ ε (hsub1 hy)
    have hy_act2 : y - w ∈ curvedPhaseActiveAnnulus Cγ := branchIcc_subset_active hCγ ε (hsub2 y hy)
    set s₁ : ℝ := rInvFam j y
    set s₂ : ℝ := rInvFam j (y - w)
    set r'₁ : ℝ := deriv (rFam j) s₁
    set r'₂ : ℝ := deriv (rFam j) s₂
    set d₁ : ℝ := deriv (rInvFam j) y
    set d₂ : ℝ := deriv (rInvFam j) (y - w)
    have hc1 : r'₁ * d₁ = 1 := (hinv j y hyU.1).2.1
    have hc2 : r'₂ * d₂ = 1 := (hinv j (y - w) hyU.2).2.1
    have hs₁_ge : c₀ ≤ |s₁| := (hlow j).2.1 y hy_act1
    have hs₁_le : |s₁| ≤ B := by
      simpa only [iteratedDeriv_zero] using (hB j).1 0 (by norm_num) y hy_act1
    have hr'₁_le : |r'₁| ≤ B := by
      simpa only [iteratedDeriv_one] using (hB j).2.1 1 (by norm_num) y hy_act1
    have hr'₂_le : |r'₂| ≤ B := by
      simpa only [iteratedDeriv_one] using (hB j).2.1 1 (by norm_num) (y - w) hy_act2
    have hprod_pos : 0 < y * (y - w) := by
      have hsg1 := cond_sign_of_mem_branchIcc hCγ ε (hsub1 hy)
      have hsg2 := cond_sign_of_mem_branchIcc hCγ ε (hsub2 y hy)
      cases ε
      · dsimp only [Bool.cond_false] at hsg1 hsg2; exact mul_pos_of_neg_of_neg hsg1 hsg2
      · dsimp only [Bool.cond_true] at hsg1 hsg2; exact mul_pos hsg1 hsg2
    have hbilip : c₀ * |s₁ - s₂| ≤ |s₁ * r'₁ - s₂ * r'₂| := by
      by_cases hs : s₁ = s₂
      · simp [hs]
      · have hq := (hlow j).2.2 y hyU.1 (y - w) hyU.2 hprod_pos hs
        exact (le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hs))).mp hq
    have halg : r'₂ * (s₁ * r'₁ * iteratedDeriv 2 Φ y - deriv Φ y) =
        -((p₁ : ℝ) * (s₁ * r'₁ - s₂ * r'₂)) := by
      rw [hΦ_d1 y hyU, hΦ_d2 y hyU]
      linear_combination (p₀ : ℝ) * s₁ * r'₂ * hc1 - (p₁ : ℝ) * s₁ * r'₁ * hc2
    have hp1_bilip : c₀ * ((p₁ : ℝ) * |s₁ - s₂|) ≤
        B * (B ^ 2 * |iteratedDeriv 2 Φ y| + |deriv Φ y|) := by
      have hstep1 : c₀ * ((p₁ : ℝ) * |s₁ - s₂|) ≤ |(p₁ : ℝ) * (s₁ * r'₁ - s₂ * r'₂)| := by
        rw [abs_mul, Nat.abs_cast]
        calc c₀ * ((p₁ : ℝ) * |s₁ - s₂|)
            = (p₁ : ℝ) * (c₀ * |s₁ - s₂|) := by ring
          _ ≤ (p₁ : ℝ) * |s₁ * r'₁ - s₂ * r'₂| :=
              mul_le_mul_of_nonneg_left hbilip (Nat.cast_nonneg p₁)
      have hstep2 : |(p₁ : ℝ) * (s₁ * r'₁ - s₂ * r'₂)| =
          |r'₂| * |s₁ * r'₁ * iteratedDeriv 2 Φ y - deriv Φ y| := by
        rw [← abs_neg, ← halg, abs_mul]
      have hstep3 : |s₁ * r'₁ * iteratedDeriv 2 Φ y - deriv Φ y| ≤
          B ^ 2 * |iteratedDeriv 2 Φ y| + |deriv Φ y| := by
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        rw [abs_mul, abs_mul]
        calc |s₁| * |r'₁| * |iteratedDeriv 2 Φ y|
            ≤ B * B * |iteratedDeriv 2 Φ y| := by gcongr
          _ = B ^ 2 * |iteratedDeriv 2 Φ y| := by ring
      calc c₀ * ((p₁ : ℝ) * |s₁ - s₂|)
          ≤ |r'₂| * |s₁ * r'₁ * iteratedDeriv 2 Φ y - deriv Φ y| := hstep1.trans_eq hstep2
        _ ≤ B * (B ^ 2 * |iteratedDeriv 2 Φ y| + |deriv Φ y|) := by gcongr
    have hdiff_id : ((p₀ : ℝ) - (p₁ : ℝ)) * s₁ = deriv Φ y - (p₁ : ℝ) * (s₁ - s₂) := by
      rw [hΦ_d1 y hyU]; ring
    have hstep_main : c₀ * |(p₀ : ℝ) - (p₁ : ℝ)| ≤ |deriv Φ y| + (p₁ : ℝ) * |s₁ - s₂| := by
      calc c₀ * |(p₀ : ℝ) - (p₁ : ℝ)|
          ≤ |s₁| * |(p₀ : ℝ) - (p₁ : ℝ)| := mul_le_mul_of_nonneg_right hs₁_ge (abs_nonneg _)
        _ = |((p₀ : ℝ) - (p₁ : ℝ)) * s₁| := by rw [abs_mul, mul_comm]
        _ = |deriv Φ y - (p₁ : ℝ) * (s₁ - s₂)| := by rw [hdiff_id]
        _ ≤ |deriv Φ y| + |(p₁ : ℝ) * (s₁ - s₂)| := abs_sub _ _
        _ = |deriv Φ y| + (p₁ : ℝ) * |s₁ - s₂| := by rw [abs_mul, Nat.abs_cast]
    have hcomb : c₀ ^ 2 * |(p₀ : ℝ) - (p₁ : ℝ)| ≤
        (c₀ + B + B ^ 3) * (|deriv Φ y| + |iteratedDeriv 2 Φ y|) := by
      have hmul := mul_le_mul_of_nonneg_left hstep_main hc₀.le
      nlinarith [hp1_bilip, abs_nonneg (deriv Φ y), abs_nonneg (iteratedDeriv 2 Φ y),
        pow_nonneg hB_nn 3]
    dsimp [Λ, c₁]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hΦ3_le : ∀ y ∈ Set.Icc a₀ b₀, |iteratedDeriv 3 Φ y| ≤ 4 * B * (2 : ℝ) ^ m := by
    intro y hy
    rw [hΦ_d3 y (hsubU hy)]
    have hy1 := branchIcc_subset_active hCγ ε (hsub1 hy)
    have hy2 := branchIcc_subset_active hCγ ε (hsub2 y hy)
    have h0_hi : (p₀ : ℝ) ≤ 2 * (2 : ℝ) ^ m := by
      have := (mem_dyadicIndexSet_iff.mp hp₀).2; rw [pow_succ, mul_comm] at this
      exact_mod_cast this.le
    have h1_hi : (p₁ : ℝ) ≤ 2 * (2 : ℝ) ^ m := by
      have := (mem_dyadicIndexSet_iff.mp hp₁).2; rw [pow_succ, mul_comm] at this
      exact_mod_cast this.le
    have hd1 : |iteratedDeriv 2 (rInvFam j) y| ≤ B := (hB j).1 2 (by norm_num) y hy1
    have hd2 : |iteratedDeriv 2 (rInvFam j) (y - w)| ≤ B := (hB j).1 2 (by norm_num) (y - w) hy2
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    have hm1 : (p₀ : ℝ) * |iteratedDeriv 2 (rInvFam j) y| ≤ 2 * (2 : ℝ) ^ m * B := by gcongr
    have hm2 : (p₁ : ℝ) * |iteratedDeriv 2 (rInvFam j) (y - w)| ≤ 2 * (2 : ℝ) ^ m * B := by gcongr
    linarith
  have hG0_le : ∀ y ∈ Set.Icc a₀ b₀, ‖G y‖ ≤ B ^ 2 := fun y _ ↦ by
    dsimp [G]
    rw [norm_mul, Complex.norm_conj]
    have h1 : ‖ϕStarFam j (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j y)‖ ≤ B := by
      simpa only [iteratedDeriv_zero] using (hB j).2.2.2 0 (Nat.zero_le 2) _
    have h2 : ‖ϕStarFam j (((p₁ : ℝ) / (2 : ℝ) ^ m) * rInvFam j (y - w))‖ ≤ B := by
      simpa only [iteratedDeriv_zero] using (hB j).2.2.2 0 (Nat.zero_le 2) _
    calc ‖ϕStarFam j (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j y)‖ *
            ‖ϕStarFam j (((p₁ : ℝ) / (2 : ℝ) ^ m) * rInvFam j (y - w))‖
        ≤ B * B := by gcongr
      _ = B ^ 2 := by ring
  have hG1_le : ∀ y ∈ Set.Icc a₀ b₀, ‖deriv G y‖ ≤ 4 * B ^ 3 := by
    intro y hy
    have hyU : y ∈ U := hsubU hy
    have hy1 := branchIcc_subset_active hCγ ε (hsub1 hy)
    have hy2 := branchIcc_subset_active hCγ ε (hsub2 y hy)
    let g₁ : ℝ → ℂ := fun t ↦ ϕStarFam j (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j t)
    let g₂ : ℝ → ℂ := fun t ↦
      starRingEnd ℂ (ϕStarFam j (((p₁ : ℝ) / (2 : ℝ) ^ m) * rInvFam j (t - w)))
    have hg₁ : HasDerivAt g₁
        (((((p₀ : ℝ) / (2 : ℝ) ^ m) * deriv (rInvFam j) y : ℝ) : ℂ) *
          deriv (ϕStarFam j) (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j y)) y := by
      have ha := ((((hcdInv j).differentiableOn (by norm_num)).differentiableAt
        ((isOpen_curvedPhaseOpenAnnulus Cγ).mem_nhds hyU.1)).hasDerivAt).const_mul
        ((p₀ : ℝ) / (2 : ℝ) ^ m)
      have hb := ((hcut j).contDiff.differentiable (by simp)
        (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j y)).hasDerivAt
      simpa only [g₁, Function.comp_def, Complex.real_smul] using hb.scomp y ha
    have hg₂ : HasDerivAt g₂
        (starRingEnd ℂ ((((p₁ : ℝ) / (2 : ℝ) ^ m) * deriv (rInvFam j) (y - w) : ℝ) : ℂ) *
          starRingEnd ℂ (deriv (ϕStarFam j) (((p₁ : ℝ) / (2 : ℝ) ^ m) * rInvFam j (y - w)))) y := by
      have ha0 := (((hcdInv j).differentiableOn (by norm_num)).differentiableAt
        ((isOpen_curvedPhaseOpenAnnulus Cγ).mem_nhds hyU.2)).hasDerivAt
      have ha : HasDerivAt (fun t : ℝ ↦ ((p₁ : ℝ) / (2 : ℝ) ^ m) * rInvFam j (t - w))
          (((p₁ : ℝ) / (2 : ℝ) ^ m) * deriv (rInvFam j) (y - w)) y := by
        simpa only [Function.comp_def, mul_one] using
          (ha0.comp y ((hasDerivAt_id' y).sub_const w)).const_mul ((p₁ : ℝ) / (2 : ℝ) ^ m)
      have hb := ((hcut j).contDiff.differentiable (by simp)
        (((p₁ : ℝ) / (2 : ℝ) ^ m) * rInvFam j (y - w))).hasDerivAt
      have hc := hb.scomp y ha
      have hd := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt y hc)
      simpa only [g₂, Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
        Complex.real_smul, map_mul] using hd
    have hG_d : deriv G y =
        ((((p₀ : ℝ) / (2 : ℝ) ^ m) * deriv (rInvFam j) y : ℝ) : ℂ) *
          deriv (ϕStarFam j) (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j y) * g₂ y +
        g₁ y * (starRingEnd ℂ ((((p₁ : ℝ) / (2 : ℝ) ^ m) * deriv (rInvFam j) (y - w) : ℝ) : ℂ) *
          starRingEnd ℂ (deriv (ϕStarFam j) (((p₁ : ℝ) / (2 : ℝ) ^ m) * rInvFam j (y - w)))) :=
      (hg₁.mul hg₂).deriv
    rw [hG_d]
    have hr0 : |(p₀ : ℝ) / (2 : ℝ) ^ m| ≤ 2 := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      have := (mem_dyadicIndexSet_iff.mp hp₀).2; rw [pow_succ, mul_comm] at this
      exact_mod_cast this.le
    have hr1 : |(p₁ : ℝ) / (2 : ℝ) ^ m| ≤ 2 := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      have := (mem_dyadicIndexSet_iff.mp hp₁).2; rw [pow_succ, mul_comm] at this
      exact_mod_cast this.le
    have hd1 : |deriv (rInvFam j) y| ≤ B := by
      simpa only [iteratedDeriv_one] using (hB j).1 1 (by norm_num) y hy1
    have hd2 : |deriv (rInvFam j) (y - w)| ≤ B := by
      simpa only [iteratedDeriv_one] using (hB j).1 1 (by norm_num) (y - w) hy2
    have hphi0_1 : ‖g₁ y‖ ≤ B := by
      simpa only [g₁, iteratedDeriv_zero] using (hB j).2.2.2 0 (Nat.zero_le 2) _
    have hphi0_2 : ‖g₂ y‖ ≤ B := by
      rw [Complex.norm_conj]
      simpa only [iteratedDeriv_zero] using (hB j).2.2.2 0 (Nat.zero_le 2) _
    have hphi1_1 : ‖deriv (ϕStarFam j) (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j y)‖ ≤ B := by
      simpa only [iteratedDeriv_one] using (hB j).2.2.2 1 (by norm_num) _
    have hphi1_2 : ‖deriv (ϕStarFam j) (((p₁ : ℝ) / (2 : ℝ) ^ m) * rInvFam j (y - w))‖ ≤ B := by
      simpa only [iteratedDeriv_one] using (hB j).2.2.2 1 (by norm_num) _
    refine (norm_add_le _ _).trans ?_
    have ht1 :
        ‖((((p₀ : ℝ) / (2 : ℝ) ^ m) * deriv (rInvFam j) y : ℝ) : ℂ) *
            deriv (ϕStarFam j) (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j y) * g₂ y‖ ≤ 2 * B ^ 3 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      calc |(p₀ : ℝ) / (2 : ℝ) ^ m| * |deriv (rInvFam j) y| *
              ‖deriv (ϕStarFam j) (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j y)‖ * ‖g₂ y‖
          ≤ 2 * B * B * B := by gcongr
        _ = 2 * B ^ 3 := by ring
    have ht2 :
        ‖g₁ y * (starRingEnd ℂ ((((p₁ : ℝ) / (2 : ℝ) ^ m) * deriv (rInvFam j) (y - w) : ℝ) : ℂ) *
            starRingEnd ℂ (deriv (ϕStarFam j) (((p₁ : ℝ) / (2 : ℝ) ^ m) * rInvFam j (y - w))))‖ ≤
          2 * B ^ 3 := by
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, Complex.norm_real,
        Real.norm_eq_abs, abs_mul]
      calc ‖g₁ y‖ * (|(p₁ : ℝ) / (2 : ℝ) ^ m| * |deriv (rInvFam j) (y - w)| *
              ‖deriv (ϕStarFam j) (((p₁ : ℝ) / (2 : ℝ) ^ m) * rInvFam j (y - w))‖)
          ≤ B * (2 * B * B) := by gcongr
        _ = 2 * B ^ 3 := by ring
    linarith
  have hsubd := norm_integral_mul_exp_I_le_of_deriv_add_second_deriv_ge
    (F := Φ) (G := G) (U := U) (a := a₀) (b := b₀) (Λ := Λ)
    (M₃ := 4 * B * (2 : ℝ) ^ m) (M₀ := B ^ 2) (M₁ := 4 * B ^ 3)
    hba.le hU_open hsubU hΛ_pos (by positivity) (by positivity) (by positivity)
    hΦ_cd3 hG_cd1 hlow_Φ hΦ3_le hG0_le hG1_le
  have hΛ_ge : c₁ ≤ Λ := by
    dsimp [Λ]
    nlinarith [hc₁_pos, hdiff_ge1]
  have hΛ_le : Λ ≤ c₁ * (2 : ℝ) ^ m := by
    dsimp [Λ]
    exact mul_le_mul_of_nonneg_left hdiff_le hc₁_pos.le
  have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
  have hfac1 : 8 * Real.sqrt 2 * Λ ^ (-(1 : ℝ) / 2) + 4 * Λ⁻¹ ≤ A₁ * Λ ^ (-(1 : ℝ) / 2) := by
    have hinv_le : Λ⁻¹ ≤ c₁ ^ (-(1 : ℝ) / 2) * Λ ^ (-(1 : ℝ) / 2) := by
      have h1 : Λ ^ (-(1 : ℝ) / 2) ≤ c₁ ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos hc₁_pos hΛ_ge (by norm_num)
      have hsq : Λ⁻¹ = Λ ^ (-(1 : ℝ) / 2) * Λ ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_add hΛ_pos, show -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -1 by ring,
          Real.rpow_neg_one]
      rw [hsq]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    dsimp [A₁]
    nlinarith
  have hfac2 :
      (4 * (b₀ - a₀) * (4 * B * (2 : ℝ) ^ m + 1) / Λ + 1) * B ^ 2 +
          (b₀ - a₀) * (B ^ 2 + 4 * B ^ 3) ≤
        A₂ * ((2 : ℝ) ^ m / Λ) := by
    have hone_le : 1 ≤ c₁ * ((2 : ℝ) ^ m / Λ) := by
      rw [← mul_div_assoc, one_le_div hΛ_pos]
      exact hΛ_le
    have hterm1 : 4 * (b₀ - a₀) * (4 * B * (2 : ℝ) ^ m + 1) / Λ + 1 ≤
        (4 * Cγ * (4 * B + 1) + c₁) * ((2 : ℝ) ^ m / Λ) := by
      have hnum : 4 * (b₀ - a₀) * (4 * B * (2 : ℝ) ^ m + 1) ≤
          4 * Cγ * (4 * B + 1) * (2 : ℝ) ^ m := by
        have hba_nn : 0 ≤ b₀ - a₀ := sub_nonneg.mpr hba.le
        have h4b : 4 * B * (2 : ℝ) ^ m + 1 ≤ (4 * B + 1) * (2 : ℝ) ^ m := by linarith
        calc 4 * (b₀ - a₀) * (4 * B * (2 : ℝ) ^ m + 1)
            ≤ 4 * Cγ * ((4 * B + 1) * (2 : ℝ) ^ m) := by gcongr
          _ = 4 * Cγ * (4 * B + 1) * (2 : ℝ) ^ m := by ring
      have hdiv : 4 * (b₀ - a₀) * (4 * B * (2 : ℝ) ^ m + 1) / Λ ≤
          4 * Cγ * (4 * B + 1) * ((2 : ℝ) ^ m / Λ) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hnum hΛ_pos.le
      linarith
    have hterm2 : (b₀ - a₀) * (B ^ 2 + 4 * B ^ 3) ≤
        Cγ * c₁ * (B ^ 2 + 4 * B ^ 3) * ((2 : ℝ) ^ m / Λ) := by
      calc (b₀ - a₀) * (B ^ 2 + 4 * B ^ 3)
          ≤ Cγ * (B ^ 2 + 4 * B ^ 3) * 1 := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_right hlen_le (by positivity)
        _ ≤ Cγ * (B ^ 2 + 4 * B ^ 3) * (c₁ * ((2 : ℝ) ^ m / Λ)) := by gcongr
        _ = Cγ * c₁ * (B ^ 2 + 4 * B ^ 3) * ((2 : ℝ) ^ m / Λ) := by ring
    dsimp [A₂]
    have hmul1 : (4 * (b₀ - a₀) * (4 * B * (2 : ℝ) ^ m + 1) / Λ + 1) * B ^ 2 ≤
        (4 * Cγ * (4 * B + 1) + c₁) * B ^ 2 * ((2 : ℝ) ^ m / Λ) := by
      calc (4 * (b₀ - a₀) * (4 * B * (2 : ℝ) ^ m + 1) / Λ + 1) * B ^ 2
          ≤ (4 * Cγ * (4 * B + 1) + c₁) * ((2 : ℝ) ^ m / Λ) * B ^ 2 := by gcongr
        _ = (4 * Cγ * (4 * B + 1) + c₁) * B ^ 2 * ((2 : ℝ) ^ m / Λ) := by ring
    linarith
  have hΛ_pow : Λ ^ (-(1 : ℝ) / 2) * ((2 : ℝ) ^ m / Λ) =
      c₁ ^ (-(3 : ℝ) / 2) * (2 : ℝ) ^ m * |(p₀ : ℝ) - (p₁ : ℝ)| ^ (-(3 : ℝ) / 2) := by
    have h1 : Λ ^ (-(1 : ℝ) / 2) * ((2 : ℝ) ^ m / Λ) = (2 : ℝ) ^ m * Λ ^ (-(3 : ℝ) / 2) := by
      rw [div_eq_mul_inv ((2 : ℝ) ^ m) Λ, ← Real.rpow_neg_one Λ]
      calc Λ ^ (-(1 : ℝ) / 2) * ((2 : ℝ) ^ m * Λ ^ (-1 : ℝ))
          = (2 : ℝ) ^ m * (Λ ^ (-(1 : ℝ) / 2) * Λ ^ (-1 : ℝ)) := by ring
        _ = (2 : ℝ) ^ m * Λ ^ (-(3 : ℝ) / 2) := by
            rw [← Real.rpow_add hΛ_pos]; congr 2; ring
    rw [h1]
    dsimp [Λ]
    rw [Real.mul_rpow hc₁_pos.le (abs_nonneg _)]
    ring
  calc ‖∫ y in a₀..b₀, G y * Complex.exp (Complex.I * (Φ y : ℂ))‖
      ≤ (8 * Real.sqrt 2 * Λ ^ (-(1 : ℝ) / 2) + 4 * Λ⁻¹) *
          ((4 * (b₀ - a₀) * (4 * B * (2 : ℝ) ^ m + 1) / Λ + 1) * B ^ 2 +
            (b₀ - a₀) * (B ^ 2 + 4 * B ^ 3)) := hsubd
    _ ≤ (A₁ * Λ ^ (-(1 : ℝ) / 2)) * (A₂ * ((2 : ℝ) ^ m / Λ)) := by
        refine mul_le_mul hfac1 hfac2 ?_ (by positivity)
        have hba_nn : 0 ≤ b₀ - a₀ := sub_nonneg.mpr hba.le
        positivity
    _ = A₁ * A₂ * (Λ ^ (-(1 : ℝ) / 2) * ((2 : ℝ) ^ m / Λ)) := by ring
    _ = C₄ * (2 : ℝ) ^ m * |(p₀ : ℝ) - (p₁ : ℝ)| ^ (-(3 : ℝ) / 2) := by
        rw [hΛ_pow]; dsimp [C₄]; ring

end SubdivisionAndPairwiseKernel

end PaperLib.MeasureTheory
