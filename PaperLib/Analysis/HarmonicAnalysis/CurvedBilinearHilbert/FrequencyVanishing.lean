/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.CurvedBilinearHilbert.WavePacketOrthogonality

import Mathlib.MeasureTheory.Integral.Prod

/-!
# High-Slope Exact Frequency Vanishing for Curved Wave-Packet Pieces

This module proves Ingredient 2 of the self-contained proof of Victor Lie's midpoint $L^2$
exponential decay theorem:

* `PaperLib.MeasureTheory.continuous_and_integrable_stationaryPhasePsiMain`: continuity and
  integrability of the curved stationary-phase kernel `stationaryPhasePsiMain` under
  `IsUniformCurvedStationaryPhaseFamily`.
* `PaperLib.MeasureTheory.generalWavePacketFamilyPiece_eq_zero_of_large_deriv`: whenever $m \ge 4$
  and $|\gamma'(2^{-j})| \ge 60$, the frequency supports of $f$, $g$, and $h$ are disjoint in
  Fourier space, so `generalWavePacketFamilyPiece` vanishes identically for all
  $f, g \in L^2(\mathbb{R})$ and $h \in L^\infty(\mathbb{R})$.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace ContDiff

namespace PaperLib.MeasureTheory

/-- Continuity and integrability of
`stationaryPhasePsiMain (rFam j) (rInvFam j) (ϕStarFam j) m p₀ j` under
`IsUniformCurvedStationaryPhaseFamily`. -/
theorem continuous_and_integrable_stationaryPhasePsiMain
    {Cγ : ℝ} {rFam rInvFam : ℤ → ℝ → ℝ} {ϕStarFam : ℤ → ℝ → ℂ}
    (hPhase : IsUniformCurvedStationaryPhaseFamily Cγ rFam rInvFam ϕStarFam)
    (j : ℤ) {m : ℕ} {p₀ : ℕ} (hp₀ : p₀ ∈ dyadicIndexSet m) :
    Continuous (stationaryPhasePsiMain (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) j) ∧
      Integrable (stationaryPhasePsiMain (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) j)
        volume := by
  obtain ⟨hCγ, hcut, hcont_tr, hcdInv, _, _, hsupp, _, _, _, _⟩ := hPhase
  let PsiTilde : ℝ → ℂ := fun u ↦
    Complex.exp (Complex.I * (stationaryPhaseTheta (rFam j) (rInvFam j) (p₀ : ℝ) u : ℂ)) *
      ϕStarFam j (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j u)
  have hPsiTilde_cont : Continuous PsiTilde := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu : u ∈ curvedPhaseOpenAnnulus Cγ
    · have hnhds : curvedPhaseOpenAnnulus Cγ ∈ 𝓝 u :=
        (isOpen_curvedPhaseOpenAnnulus Cγ).mem_nhds hu
      have hrInv_ca : ContinuousAt (rInvFam j) u :=
        ((hcdInv j).continuousOn.continuousWithinAt hu).continuousAt hnhds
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
      exact hexp_ca.mul hphi_ca
    · let V : Set ℝ := {v : ℝ | |v| < Cγ⁻¹ ∨ Cγ < |v|}
      have hV_open : IsOpen V :=
        (isOpen_lt continuous_abs continuous_const).union
          (isOpen_lt continuous_const continuous_abs)
      have huV : u ∈ V := by
        rw [mem_curvedPhaseOpenAnnulus_iff, not_and_or, not_lt, not_lt] at hu
        rcases hu with hlo | hhi
        · left
          exact hlo.trans_lt (inv_strictAnti₀ (by positivity) (by linarith))
        · right
          linarith
      have hzero : ∀ v ∈ V, PsiTilde v = 0 := fun v hv ↦ by
        have hphi0 : ϕStarFam j (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j v) = 0 := by
          by_contra hne
          have hb := hsupp j m p₀ hp₀ v hne
          rcases hv with hlt | hgt <;> linarith
        simp [PsiTilde, hphi0]
      exact (continuousAt_const (y := (0 : ℂ))).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_open.mem_nhds huV,
          fun v hv ↦ (hzero v hv).symm⟩)
  have hΨ_eq : stationaryPhasePsiMain (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) j =
      fun x ↦ (((2 : ℝ) ^ j : ℝ) : ℂ) * PsiTilde ((2 : ℝ) ^ j * x) := by
    ext x; rw [stationaryPhasePsiMain_def]; dsimp [PsiTilde]; ring
  have hΨ_cont : Continuous
      (stationaryPhasePsiMain (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) j) := by
    rw [hΨ_eq]
    exact continuous_const.mul (hPsiTilde_cont.comp (continuous_const.mul continuous_id))
  have hΨ_cs : HasCompactSupport
      (stationaryPhasePsiMain (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) j) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(Cγ / (2 : ℝ) ^ j)) (b := Cγ / (2 : ℝ) ^ j)) fun x hx ↦ ?_
    have hphi_ne : ϕStarFam j (((p₀ : ℝ) / (2 : ℝ) ^ m) * rInvFam j ((2 : ℝ) ^ j * x)) ≠ 0 := by
      intro h0; apply hx; rw [stationaryPhasePsiMain_def, h0, mul_zero]
    have hlt := (hsupp j m p₀ hp₀ ((2 : ℝ) ^ j * x) hphi_ne).2
    have hpow : 0 < (2 : ℝ) ^ j := zpow_pos two_pos j
    rw [abs_mul, abs_of_pos hpow] at hlt
    have habs : |x| ≤ Cγ / (2 : ℝ) ^ j := by
      rw [le_div_iff₀ hpow, mul_comm]; exact hlt.le
    exact abs_le.mp habs
  exact ⟨hΨ_cont, hΨ_cont.integrable_of_hasCompactSupport hΨ_cs⟩

/-- Conjugation commutes with `convOp`. -/
private theorem conj_convOp (f K : ℝ → ℂ) (x : ℝ) :
    starRingEnd ℂ (convOp f K x) =
      convOp (fun t ↦ starRingEnd ℂ (f t)) (fun t ↦ starRingEnd ℂ (K t)) x := by
  rw [convOp_def, convOp_def, ← integral_conj]
  congr 1 with y
  rw [map_mul]

/-- Fourier transform of `conj ∘ K` equals the conjugate of `fourierTransformPaper K (-ξ)`. -/
private theorem fourierTransformPaper_conj (K : ℝ → ℂ) (ξ : ℝ) :
    fourierTransformPaper (fun t ↦ starRingEnd ℂ (K t)) ξ =
      starRingEnd ℂ (fourierTransformPaper K (-ξ)) := by
  rw [fourierTransformPaper_def, fourierTransformPaper_def, ← integral_conj]
  congr 1 with t
  rw [map_mul, ← Complex.exp_conj]
  congr 2
  simp [Complex.conj_I]

/-- For `G = convOp g K_g` (`g ∈ L²`, `K_g ∈ L¹`) and `K_h ∈ L¹ ∩ L²`, the Bochner–Fourier
transform of `V x := G x * K_h (x - y)` vanishes at every `ξ` where the frequency supports of
`K_g` and `K_h` do not add to `ξ`. -/
private theorem bochnerFourier_mul_translate_eq_zero
    {g K_g K_h : ℝ → ℂ} (hg : MemLp g 2 volume) (hKg : Integrable K_g volume)
    (hKh_int : Integrable K_h volume) (hKh_mem2 : MemLp K_h 2 volume)
    (y ξ : ℝ)
    (hdisj : ∀ η : ℝ, fourierTransformPaper K_h (ξ - η) * fourierTransformPaper K_g η = 0) :
    bochnerFourier (fun x : ℝ ↦ convOp g K_g x * K_h (x - y)) ξ = 0 := by
  let G : ℝ → ℂ := convOp g K_g
  have hG₂ : MemLp G 2 volume := memLp_convOp_two hg hKg
  let W : ℝ → ℂ := fun x ↦
    Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * starRingEnd ℂ (K_h (x - y))
  have hKh_shift_int : Integrable (fun x : ℝ ↦ K_h (x - y)) volume :=
    hKh_int.comp_sub_right y
  have hKh_shift_mem2 : MemLp (fun x : ℝ ↦ K_h (x - y)) 2 volume :=
    hKh_mem2.comp_measurePreserving (measurePreserving_sub_right volume y)
  have hW_int : Integrable W volume := by
    have hmeas : AEStronglyMeasurable W volume :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.mul
        (Complex.continuous_conj.comp_aestronglyMeasurable hKh_shift_int.aestronglyMeasurable)
    refine Integrable.mono' hKh_shift_int.norm hmeas (.of_forall fun x ↦ ?_)
    dsimp [W]
    rw [norm_mul, show Complex.I * (ξ : ℂ) * (x : ℂ) = Complex.I * ((ξ * x : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_conj]
  have hW_mem2 : MemLp W 2 volume := by
    refine hKh_shift_mem2.mono hW_int.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    dsimp [W]
    rw [norm_mul, show Complex.I * (ξ : ℂ) * (x : ℂ) = Complex.I * ((ξ * x : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_conj]
  have hboch_eq : bochnerFourier (fun x : ℝ ↦ G x * K_h (x - y)) ξ =
      (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ⟪hW_mem2.toLp W, hG₂.toLp G⟫_ℂ := by
    rw [bochnerFourier_def, L2.inner_def, Module.finrank_self, Nat.cast_one, Complex.real_smul]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hW_mem2.coeFn_toLp, hG₂.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply]
    dsimp [W]
    rw [map_mul, ← Complex.exp_conj, starRingEnd_self_apply]
    simp only [Complex.conj_I, map_mul, Complex.conj_ofReal, conj_trivial]
    have hexp : Complex.exp (-(↑(ξ * x) : ℂ) * Complex.I) =
        Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) := by
      congr 1; push_cast; ring
    rw [hexp]
    ring
  rw [hboch_eq]
  have hinner_zero : ⟪hW_mem2.toLp W, hG₂.toLp G⟫_ℂ = 0 := by
    rw [← Lp.inner_bochnerPlancherelEquiv (E := ℝ) (H := ℂ), L2.inner_def]
    have hW_ft := hW_int.coeFn_bochnerPlancherelEquiv_toLp hW_mem2
    have hG_ft := coeFn_bochnerPlancherelEquiv_convOp hg hKg
    have hae0 : (fun η : ℝ ↦
        ⟪(Lp.bochnerPlancherelEquivReal ℂ (hW_mem2.toLp W)) η,
          (Lp.bochnerPlancherelEquivReal ℂ (hG₂.toLp G)) η⟫_ℂ) =ᵐ[volume] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hW_ft, hG_ft] with η hη1 hη2
      rw [hη1, hη2, RCLike.inner_apply]
      have hconj_W : starRingEnd ℂ (bochnerFourier W η) =
          (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((ξ - η : ℝ) : ℂ) * (y : ℂ)) *
            fourierTransformPaper K_h (ξ - η) := by
        rw [bochnerFourier_def, Module.finrank_self, Nat.cast_one, Complex.real_smul, map_mul,
          Complex.conj_ofReal, ← integral_conj, mul_assoc]
        congr 1
        rw [fourierTransformPaper_def, ← integral_const_mul,
          ← integral_add_right_eq_self (μ := volume) _ y]
        congr 1 with x
        dsimp [W]
        rw [map_mul, map_mul, ← Complex.exp_conj, ← Complex.exp_conj, starRingEnd_self_apply]
        simp only [Complex.conj_I, map_neg, map_mul, Complex.conj_ofReal, conj_trivial,
          add_sub_cancel_right]
        rw [← mul_assoc, ← Complex.exp_add, mul_comm (K_h x), ← mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast; ring
      rw [hconj_W]
      have h0 := hdisj η
      calc (fourierTransformPaper K_g η *
              (Lp.bochnerPlancherelEquivReal ℂ (hg.toLp g)) η) *
            ((((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((ξ - η : ℝ) : ℂ) * (y : ℂ)) *
              fourierTransformPaper K_h (ξ - η))
          = (fourierTransformPaper K_h (ξ - η) * fourierTransformPaper K_g η) *
              ((Lp.bochnerPlancherelEquivReal ℂ (hg.toLp g)) η *
                (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
                Complex.exp (-Complex.I * ((ξ - η : ℝ) : ℂ) * (y : ℂ))) := by ring
        _ = 0 := by rw [h0, zero_mul]
    rw [integral_congr_ae hae0, integral_zero]
  rw [hinner_zero, mul_zero]

/-- **Ingredient 2 (Exact high-slope frequency vanishing)**: when `4 ≤ m` and
`60 ≤ |deriv γ (2 ^ (-j))|`, every summand of `generalWavePacketFamilyPiece` vanishes identically
by Parseval's identity and disjointness of frequency supports. -/
theorem generalWavePacketFamilyPiece_eq_zero_of_large_deriv
    {γ : ℝ → ℝ} {Cγ : ℝ} {rFam rInvFam : ℤ → ℝ → ℝ} {ϕf ϕg ϕh : ℝ → ℂ} {ϕStarFam : ℤ → ℝ → ℂ}
    (hϕf : IsWavePacketCutoff ϕf) (hϕg : IsWavePacketCutoff ϕg) (hϕh : IsWavePacketCutoff ϕh)
    (hPhase : IsUniformCurvedStationaryPhaseFamily Cγ rFam rInvFam ϕStarFam)
    (reflectH : Bool) {j : ℤ} {m : ℕ} (hm : 4 ≤ m)
    (hbig : 60 ≤ |deriv γ ((2 : ℝ) ^ (-j))|)
    {f g h : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hh : MemLp h ⊤ volume) :
    generalWavePacketFamilyPiece γ rFam rInvFam ϕf ϕg ϕh ϕStarFam reflectH j m f g h = 0 := by
  have hd : deriv γ ((2 : ℝ) ^ (-j)) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hbig; linarith
  rw [generalWavePacketFamilyPiece_def]
  refine Finset.sum_eq_zero fun p₀ hp₀ ↦ ?_
  let K_f : ℝ → ℂ := invFourierTransformPaper (wavePacketPhiScale ϕf ((m : ℤ) + j))
  let Ψ : ℝ → ℂ := stationaryPhasePsiMain (rFam j) (rInvFam j) (ϕStarFam j) m (p₀ : ℝ) j
  let K_g : ℝ → ℂ := invFourierTransformPaper (wavePacketPhiFreq γ ϕg j (p₀ : ℝ))
  let γ_h : ℝ → ℝ := cond reflectH (-γ) γ
  let K_h : ℝ → ℂ := invFourierTransformPaper (wavePacketPhiFreq γ_h ϕh j (p₀ : ℝ))
  have hKh_eq : cond reflectH
      (fun y ↦ invFourierTransformPaper (wavePacketPhiFreq γ ϕh j (p₀ : ℝ)) (-y))
      (invFourierTransformPaper (wavePacketPhiFreq γ ϕh j (p₀ : ℝ))) = K_h := by
    cases reflectH
    · rfl
    · exact funext (invFourierTransformPaper_wavePacketPhiFreq_neg_arg γ ϕh j (p₀ : ℝ))
  rw [hKh_eq]
  have hd_h : deriv γ_h ((2 : ℝ) ^ (-j)) ≠ 0 := by
    cases reflectH
    · exact hd
    · simpa [γ_h, deriv.neg] using hd
  have hKf_int : Integrable K_f volume :=
    integrable_invFourierTransformPaper_wavePacketPhiScale hϕf ((m : ℤ) + j)
  have hΨ_int : Integrable Ψ volume :=
    (continuous_and_integrable_stationaryPhasePsiMain hPhase j hp₀).2
  have hKg_int : Integrable K_g volume :=
    integrable_invFourierTransformPaper_wavePacketPhiFreq hϕg hd (p₀ : ℝ)
  have hKh_int : Integrable K_h volume :=
    integrable_invFourierTransformPaper_wavePacketPhiFreq hϕh hd_h (p₀ : ℝ)
  have hmh_int : Integrable (wavePacketPhiFreq γ_h ϕh j (p₀ : ℝ)) volume := by
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (wavePacketPhiFreq γ_h ϕh j (p₀ : ℝ)) :=
      hϕh.contDiff.comp (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)
    have hcs : HasCompactSupport (wavePacketPhiFreq γ_h ϕh j (p₀ : ℝ)) := by
      have heq : wavePacketPhiFreq γ_h ϕh j (p₀ : ℝ) =
          ϕh ∘ fun η ↦ (deriv γ_h ((2 : ℝ) ^ (-j)) / (2 : ℝ) ^ j) * η - (p₀ : ℝ) := by
        ext η; rw [wavePacketPhiFreq_def]; congr 1; ring
      rw [heq]
      exact hϕh.hasCompactSupport.comp_homeomorph
        ((Homeomorph.mulLeft₀ _ (div_ne_zero hd_h (zpow_pos two_pos j).ne')).trans
          (Homeomorph.subRight (p₀ : ℝ)))
    exact hcd.continuous.integrable_of_hasCompactSupport hcs
  have hKh_cont : Continuous K_h := by
    have heq : K_h = fun z ↦ fourierTransformPaper (wavePacketPhiFreq γ_h ϕh j (p₀ : ℝ)) (-z) := by
      ext z; dsimp [K_h]; rw [invFourierTransformPaper_def, fourierTransformPaper_def]
      congr 1 with τ; congr 2; push_cast; ring
    rw [heq]
    exact (continuous_fourierTransformPaper hmh_int).comp continuous_neg
  let C_h : ℝ := ∫ τ : ℝ, ‖wavePacketPhiFreq γ_h ϕh j (p₀ : ℝ) τ‖
  have hCh_nn : 0 ≤ C_h := integral_nonneg fun _ ↦ norm_nonneg _
  have hCh : ∀ z : ℝ, ‖K_h z‖ ≤ C_h := fun z ↦ by
    dsimp [K_h, C_h]
    rw [invFourierTransformPaper_def]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (.of_forall fun τ ↦ ?_)
    dsimp only
    rw [norm_mul, show Complex.I * (τ : ℂ) * (z : ℂ) = Complex.I * ((τ * z : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_exp_I_mul_ofReal, mul_one]
  have hKh_mem2 : MemLp K_h 2 volume := by
    have hle : eLpNorm K_h 2 volume ^ (2 : ℝ) ≤
        ENNReal.ofReal C_h * ENNReal.ofReal (∫ z : ℝ, ‖K_h z‖) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        hKh_int.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
        ofReal_integral_norm_eq_lintegral_eNorm hKh_int,
        ← lintegral_const_mul'' _ hKh_int.aestronglyMeasurable.eNorm]
      refine lintegral_mono fun z ↦ ?_
      rw [ENNReal.rpow_two, sq]
      gcongr
      rw [← eNorm_norm (K_h z), Real.eNorm_eq_ofReal (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hCh z)
    rw [memLp_iff]
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] at hle
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).not_ge hle
  let A : ℝ → ℂ := convOp (convOp f K_f) Ψ
  let G : ℝ → ℂ := convOp g K_g
  have hA₂ : MemLp A 2 volume := memLp_convOp_two (memLp_convOp_two hf hKf_int) hΨ_int
  have hG₂ : MemLp G 2 volume := memLp_convOp_two hg hKg_int
  have hAG_int : Integrable (fun x : ℝ ↦ A x * G x) volume := hA₂.integrable_mul hG₂
  have hfubini : (∫ x : ℝ, A x * G x * convOp h K_h x) =
      ∫ y : ℝ, h y * ∫ x : ℝ, A x * G x * K_h (x - y) := by
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ A p.1 * G p.1 * h p.2 * K_h (p.1 - p.2))
        (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ A p.1 * G p.1 * h p.2 * K_h (p.1 - p.2)) (volume.prod volume) :=
        ((hAG_int.aestronglyMeasurable.comp_fst).mul
          (hh.aestronglyMeasurable.comp_snd)).mul
          (hKh_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      refine ⟨hmeas, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod]
      swap
      · exact hmeas.eNorm
      have hH_ae : ∀ᵐ y ∂volume, ‖h y‖ₑ ≤ eLpNorm h ⊤ volume := by
        filter_upwards [ae_le_eLpNormEssSup (f := h) (μ := volume)] with y hy
        rw [eLpNorm_exponent_top]
        · exact hy
        · exact hh.aestronglyMeasurable
      have hbd : (∫⁻ x : ℝ, ∫⁻ y : ℝ, ‖A x * G x * h y * K_h (x - y)‖ₑ) ≤
          (∫⁻ x : ℝ, ‖A x * G x‖ₑ) * eLpNorm h ⊤ volume * (∫⁻ z : ℝ, ‖K_h z‖ₑ) := by
        calc (∫⁻ x : ℝ, ∫⁻ y : ℝ, ‖A x * G x * h y * K_h (x - y)‖ₑ)
            ≤ ∫⁻ x : ℝ, ∫⁻ y : ℝ, ‖A x * G x‖ₑ * eLpNorm h ⊤ volume * ‖K_h (x - y)‖ₑ := by
              refine lintegral_mono fun x ↦ lintegral_mono_ae (hH_ae.mono fun y hy ↦ ?_)
              rw [eNorm_mul, eNorm_mul]; gcongr
          _ = ∫⁻ x : ℝ, ‖A x * G x‖ₑ * eLpNorm h ⊤ volume * ∫⁻ y : ℝ, ‖K_h (x - y)‖ₑ := by
              refine lintegral_congr fun x ↦ ?_
              exact lintegral_const_mul'' _
                (hKh_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.eNorm
          _ = ∫⁻ x : ℝ, ‖A x * G x‖ₑ * eLpNorm h ⊤ volume * ∫⁻ z : ℝ, ‖K_h z‖ₑ := by
              refine lintegral_congr fun x ↦ ?_
              congr 1
              exact (Measure.measurePreserving_sub_left volume x).lintegral_comp_emb
                (Homeomorph.subLeft x).measurableEmbedding (fun z : ℝ ↦ ‖K_h z‖ₑ)
          _ = (∫⁻ x : ℝ, ‖A x * G x‖ₑ) * eLpNorm h ⊤ volume * (∫⁻ z : ℝ, ‖K_h z‖ₑ) := by
              have h1 := lintegral_mul_const'' (eLpNorm h ⊤ volume * ∫⁻ z : ℝ, ‖K_h z‖ₑ)
                hAG_int.aestronglyMeasurable.eNorm
              simp_rw [mul_assoc]
              exact h1
      exact hbd.trans_lt (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top hAG_int.2 hh.eLpNorm_lt_top) hKh_int.2)
    have h1 : (∫ x : ℝ, A x * G x * convOp h K_h x) =
        ∫ x : ℝ, ∫ y : ℝ, A x * G x * h y * K_h (x - y) := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [convOp_eq_integral_mul_sub, ← integral_const_mul]
      congr 1 with y; ring
    rw [h1, integral_integral_swap hprod_int]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    congr 1 with x; ring
  rw [hfubini]
  refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
  change h y * (∫ x : ℝ, A x * G x * K_h (x - y)) = 0
  let U : ℝ → ℂ := fun x ↦ starRingEnd ℂ (A x)
  let V : ℝ → ℂ := fun x ↦ G x * K_h (x - y)
  have hU₂ : MemLp U 2 volume := by
    refine hA₂.mono (Complex.continuous_conj.comp_aestronglyMeasurable hA₂.aestronglyMeasurable)
      (.of_forall fun x ↦ by simp [U])
  have hV_int : Integrable V volume :=
    hG₂.integrable_mul (hKh_mem2.comp_measurePreserving (measurePreserving_sub_right volume y))
  have hV₂ : MemLp V 2 volume := by
    refine (hG₂.const_mul (C_h : ℂ)).mono hV_int.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    dsimp [V]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hCh_nn, mul_comm C_h]
    exact mul_le_mul_of_nonneg_left (hCh (x - y)) (norm_nonneg _)
  have hinner_eq : (∫ x : ℝ, A x * G x * K_h (x - y)) = ⟪hU₂.toLp U, hV₂.toLp V⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hU₂.coeFn_toLp, hV₂.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply]
    dsimp [U, V]
    rw [starRingEnd_self_apply]
    ring
  rw [hinner_eq, ← Lp.inner_bochnerPlancherelEquiv (E := ℝ) (H := ℂ), L2.inner_def]
  have hU_eq : U = convOp (convOp (fun t ↦ starRingEnd ℂ (f t)) (fun t ↦ starRingEnd ℂ (K_f t)))
      (fun t ↦ starRingEnd ℂ (Ψ t)) := by
    ext x; dsimp [U, A]; rw [conj_convOp]
    congr 1; ext t; exact conj_convOp f K_f t
  have hf_conj : MemLp (fun t ↦ starRingEnd ℂ (f t)) 2 volume :=
    hf.mono (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (.of_forall fun _ ↦ by simp)
  have hKf_conj : Integrable (fun t ↦ starRingEnd ℂ (K_f t)) volume :=
    hKf_int.mono (Complex.continuous_conj.comp_aestronglyMeasurable hKf_int.aestronglyMeasurable)
      (.of_forall fun _ ↦ by simp)
  have hΨ_conj : Integrable (fun t ↦ starRingEnd ℂ (Ψ t)) volume :=
    hΨ_int.mono (Complex.continuous_conj.comp_aestronglyMeasurable hΨ_int.aestronglyMeasurable)
      (.of_forall fun _ ↦ by simp)
  have hU_toLp_eq : hU₂.toLp U =
      (memLp_convOp_two (memLp_convOp_two hf_conj hKf_conj) hΨ_conj).toLp
        (convOp (convOp (fun t ↦ starRingEnd ℂ (f t)) (fun t ↦ starRingEnd ℂ (K_f t)))
          (fun t ↦ starRingEnd ℂ (Ψ t))) := by
    apply Lp.ext_iff.mpr
    filter_upwards [hU₂.coeFn_toLp,
      (memLp_convOp_two (memLp_convOp_two hf_conj hKf_conj) hΨ_conj).coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, hU_eq]
  have hU_ft1 := coeFn_bochnerPlancherelEquiv_convOp (memLp_convOp_two hf_conj hKf_conj) hΨ_conj
  have hU_ft2 := coeFn_bochnerPlancherelEquiv_convOp hf_conj hKf_conj
  have hV_ft := hV_int.coeFn_bochnerPlancherelEquiv_toLp hV₂
  have hae_zero : (fun ξ : ℝ ↦
      ⟪(Lp.bochnerPlancherelEquivReal ℂ (hU₂.toLp U)) ξ,
        (Lp.bochnerPlancherelEquivReal ℂ (hV₂.toLp V)) ξ⟫_ℂ) =ᵐ[volume] fun _ ↦ (0 : ℂ) := by
    rw [hU_toLp_eq]
    filter_upwards [hU_ft1, hU_ft2, hV_ft] with ξ hξ1 hξ2 hξ3
    rw [hξ1, hξ2, hξ3, RCLike.inner_apply]
    by_cases hsmall : |ξ| ≤ (1 : ℝ) / 10 * (2 : ℝ) ^ ((m : ℤ) + j)
    · have hKf_zero : fourierTransformPaper (fun t ↦ starRingEnd ℂ (K_f t)) ξ = 0 := by
        rw [fourierTransformPaper_conj,
          fourierTransformPaper_invFourierTransformPaper_wavePacketPhiScale hϕf,
          wavePacketPhiScale_def]
        have hnot : -ξ / (2 : ℝ) ^ ((m : ℤ) + j) ∉ frequencyAnnulus := by
          rw [mem_frequencyAnnulus_iff, not_and_or, not_lt]
          left
          rw [abs_div, abs_neg,
            show |(2 : ℝ) ^ ((m : ℤ) + j)| = (2 : ℝ) ^ ((m : ℤ) + j) from
              abs_of_pos (zpow_pos two_pos _),
            div_le_iff₀ (zpow_pos two_pos _)]
          exact hsmall
        rw [hϕf.apply_eq_zero_of_notMem hnot, mul_zero, map_zero]
      rw [hKf_zero, zero_mul, mul_zero, map_zero, mul_zero]
    · push Not at hsmall
      have hV0 : bochnerFourier V ξ = 0 := by
        refine bochnerFourier_mul_translate_eq_zero hg hKg_int hKh_int hKh_mem2 y ξ fun η ↦ ?_
        rw [fourierTransformPaper_invFourierTransformPaper_wavePacketPhiFreq hϕh hd_h,
          fourierTransformPaper_invFourierTransformPaper_wavePacketPhiFreq hϕg hd]
        by_contra hne
        have hne1 : wavePacketPhiFreq γ_h ϕh j (p₀ : ℝ) (ξ - η) ≠ 0 := by
          intro h0; apply hne; simp [h0]
        have hne2 : wavePacketPhiFreq γ ϕg j (p₀ : ℝ) η ≠ 0 := by
          intro h0; apply hne; simp [h0]
        have h1 : |deriv γ_h ((2 : ℝ) ^ (-j)) * (ξ - η) / (2 : ℝ) ^ j - (p₀ : ℝ)| < 10 :=
          (hϕh.support_subset hne1).2
        have h2 : |deriv γ ((2 : ℝ) ^ (-j)) * η / (2 : ℝ) ^ j - (p₀ : ℝ)| < 10 :=
          (hϕg.support_subset hne2).2
        have h2m_ge : (16 : ℝ) ≤ (2 : ℝ) ^ m := by
          have : (2 ^ 4 : ℕ) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
          exact_mod_cast this
        have hp₀_lt : (p₀ : ℝ) < 2 * (2 : ℝ) ^ m := by
          have hlt := (mem_dyadicIndexSet_iff.mp hp₀).2
          rw [pow_succ, mul_comm] at hlt
          exact_mod_cast hlt
        set β : ℝ := deriv γ ((2 : ℝ) ^ (-j))
        have hβξ : |β * ξ / (2 : ℝ) ^ j| < 6 * (2 : ℝ) ^ m := by
          cases reflectH
          · dsimp only [γ_h, Bool.cond_false] at h1
            have hadd : |β * ξ / (2 : ℝ) ^ j - 2 * (p₀ : ℝ)| < 20 := by
              have hsum : β * ξ / (2 : ℝ) ^ j - 2 * (p₀ : ℝ) =
                  (β * (ξ - η) / (2 : ℝ) ^ j - (p₀ : ℝ)) +
                    (β * η / (2 : ℝ) ^ j - (p₀ : ℝ)) := by ring
              rw [hsum]
              exact (abs_add_le _ _).trans_lt (by linarith)
            have htri := (abs_le.mp hadd.le).2
            have htri2 := (abs_le.mp hadd.le).1
            rw [abs_lt]
            constructor <;> linarith
          · have hdh : deriv γ_h ((2 : ℝ) ^ (-j)) = -β := by
              simp [γ_h, β, deriv.neg]
            rw [hdh] at h1
            have hadd : |β * ξ / (2 : ℝ) ^ j| < 20 := by
              have hsum : β * ξ / (2 : ℝ) ^ j =
                  (β * η / (2 : ℝ) ^ j - (p₀ : ℝ)) -
                    (-β * (ξ - η) / (2 : ℝ) ^ j - (p₀ : ℝ)) := by ring
              rw [hsum]
              exact (abs_sub _ _).trans_lt (by linarith)
            linarith
        have hpow_pos : 0 < (2 : ℝ) ^ j := zpow_pos two_pos j
        rw [abs_div, abs_mul, abs_of_pos hpow_pos, div_lt_iff₀ hpow_pos] at hβξ
        have hpow_eq : (2 : ℝ) ^ m * (2 : ℝ) ^ j = (2 : ℝ) ^ ((m : ℤ) + j) := by
          rw [zpow_add₀ two_ne_zero, zpow_natCast]
        rw [mul_assoc, hpow_eq] at hβξ
        have h60 : 60 * |ξ| ≤ |β| * |ξ| := mul_le_mul_of_nonneg_right hbig (abs_nonneg ξ)
        linarith
      rw [hV0, zero_mul]
  rw [integral_congr_ae hae_zero, integral_zero, mul_zero]

end PaperLib.MeasureTheory
