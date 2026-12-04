module

public import PaperLib.Dynamics.Ergodic.NilfactorGowers.MajorArcFactor

import PaperLib.Dynamics.NilfactorGowers.ContPolySquare

/-!
# Major-Arc Shell Parameter Package and $\ell^p$ Approximation Bounds

This module proves `exists_majorArc_shell_params`, which combines `ArcParams`, `IonescuWainger`,
`PeriodicSampling`, `PeriodicShellModel`, `ShellGaussBound`, and `MajorArcFactor` into a single
consistent parameter and estimate package consumed by both `DyadicLatticeBound` and
`ShortLatticeBound`.
-/

open scoped ENNReal NNReal BigOperators
open MeasureTheory
open MeasureTheory.ContPolyCurve MeasureTheory.GaussSampling MeasureTheory.AnisoBump
open MeasureTheory.MajorArcApprox MeasureTheory.IonescuWainger MeasureTheory.PolyArcBridge
open MeasureTheory.PrimeGaussSplit MeasureTheory.DiscDensity MeasureTheory.ArcParams
open MeasureTheory.ShortStepBounds MeasureTheory.PeriodicShellModel MeasureTheory.ShellGaussBound
open MeasureTheory.LatticeTransference
open PaperLib.Dynamics.NilfactorGowers

namespace MeasureTheory.MajorArcShells

public section

private lemma exists_outside_symmCube {d : ℕ} {R : ℝ} {ξ : Fin d → ℝ}
    (hξ : ξ ∉ symmCube d R) : ∃ i : Fin d, R < |ξ i| := by
  by_contra hall; push Not at hall
  exact hξ fun i _ ↦ abs_le.mp (hall i)

private lemma eLpNorm_sqrt_fin1_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ≥0∞} {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x ↦ Real.sqrt (∑ _ : Fin 1, ‖f x‖ ^ 2)) q μ = eLpNorm f q μ := by
  simp_rw [Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
  exact eLpNorm_norm f hf

private lemma anisoRadius_le_shellRadius {d M k s N : ℕ} {C_r ρ : ℝ} {j : Fin d}
    (h1 : 4 * anisoRadius d M k N j ≤ (1 / 8 : ℝ) * Real.exp (-C_r * ((2 ^ s : ℕ) : ℝ) ^ ρ)) :
    anisoRadius d M k N j ≤ shellRadius (1 / 16) C_r ρ s := by
  rw [shellRadius_apply]
  linarith [Real.exp_pos (-C_r * ((2 ^ s : ℕ) : ℝ) ^ ρ)]

/-- Uniform `ℓ^q` operator bounds for `minorArcRem`, `shellMajorA`, `shellMajorB`, and
`shellMajorC` (at both `shellRadius` and `shellBigRadius`), used as the `ℓ^q` endpoints in
Riesz–Thorin interpolation. -/
private lemma majorArc_Lq_endpoints {d M K_init K₃ : ℕ} (hd : 1 ≤ d) (isPrime : Bool)
    {ρ C_r : ℝ} (hρ : 0 < ρ) (hC_r_pos : 0 < C_r) (hK₃_le : K₃ ≤ K_init)
    {q : ℝ≥0∞} (hq1 : 1 < q)
    {C_exp_Gq C_exp_iw_q C_Gq C_avg : ℝ} (hC_avg : 0 < C_avg)
    {C_iw_q C_sb C_cp C_per : ℝ≥0}
    (hCe_Gq : C_exp_Gq ≤ C_r) (hCe_iwq : C_exp_iw_q ≤ C_r)
    (hrad : ∀ (k s N : ℕ), K₃ ≤ k → s ≤ activeShell M k → 2 ^ k ≤ N → ∀ j : Fin d,
      4 * anisoRadius d M k N j ≤ (1 / 8 : ℝ) * Real.exp (-C_r * ((2 ^ s : ℕ) : ℝ) ^ ρ))
    (h2r_le_exp : ∀ (s : ℕ) (C_e : ℝ), C_e ≤ C_r →
      2 * shellRadius (1 / 16) C_r ρ s ≤ (1 / 4) * Real.exp (-C_e * ((2 ^ s : ℕ) : ℝ) ^ ρ))
    (h2r_le_iw : ∀ (s : ℕ) (C_e : ℝ), C_e ≤ C_r →
      2 * shellRadius (1 / 16) C_r ρ s ≤ Real.exp (-C_e * ((2 ^ s : ℕ) : ℝ) ^ ρ))
    (hrG_le_exp : ∀ (s : ℕ) (C_e : ℝ), C_e ≤ C_r →
      shellGaussRadius d (1 / 16) (1 / 8) C_r ρ s ≤
        (1 / 4) * Real.exp (-C_e * ((2 ^ s : ℕ) : ℝ) ^ ρ))
    (hsep_rs : ∀ s : ℕ, ∀ θ₁ ∈ iwSet d (2 ^ s) ρ, ∀ θ₂ ∈ iwSet d (2 ^ s) ρ, θ₁ ≠ θ₂ →
      ∀ ℓ : Fin d → ℤ, ∃ i : Fin d,
        8 * shellRadius (1 / 16) C_r ρ s ≤ |(θ₁ i : ℝ) - (θ₂ i : ℝ) - (ℓ i : ℝ)|)
    (hBigQ : ∀ s : ℕ,
      2 * shellBigRadius d (1 / 16) (1 / 8) C_r ρ s ≤ 1 / (4 * (shellQ d ρ s : ℝ)))
    (hProp4 : ∀ s N : ℕ, ∀ f : (Fin d → ℤ) → ℂ, f.support.Finite → ∀ n : Fin d → ℤ,
      discMult (shellMajorC d isPrime ρ s (shellRadius (1 / 16) C_r ρ s) N) f n =
        discMult (multiFreqMult (iwSet d (2 ^ s) ρ)
          (fun β ↦ contPolyMult d (N : ℝ) β * smoothBump d (shellRadius (1 / 16) C_r ρ s) β))
          (discMult (shellGaussMult d isPrime ρ s (2 * shellRadius (1 / 16) C_r ρ s)) f) n ∧
      discMult (shellMajorC d isPrime ρ s (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) N) f n =
        discMult (periodize (shellQ d ρ s)
          (fun β ↦ contPolyMult d (N : ℝ) β *
            smoothBump d (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) β))
          (discMult (shellGaussMult d isPrime ρ s
            (shellGaussRadius d (1 / 16) (1 / 8) C_r ρ s)) f) n)
    (hGq_unif : ∀ (s : ℕ) (r : ℝ), 0 < r →
      r ≤ (1 / 4) * Real.exp (-C_exp_Gq * ((2 ^ s : ℕ) : ℝ) ^ ρ) →
      ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
        eLpNorm (discMult (shellGaussMult d isPrime ρ s r) g) q Measure.count ≤
          ENNReal.ofReal C_Gq * eLpNorm g q Measure.count)
    (hIW_q_aniso : ∀ (N_iw : ℕ), 1 ≤ N_iw → ∀ (R : ℝ), 0 < R →
      R ≤ Real.exp (-C_exp_iw_q * (N_iw : ℝ) ^ ρ) →
      ∀ (η : Fin d → ℝ), (∀ i, 0 < η i) → (∀ i, 2 * η i ≤ R) →
      ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
        eLpNorm (discMult (multiFreqMult (iwSet d N_iw ρ) (anisoSmoothBump d η)) g)
            q Measure.count ≤ ((C_iw_q * C_sb : ℝ≥0) : ℝ≥0∞) * eLpNorm g q Measure.count)
    (hIW_q_cp : ∀ (s N : ℕ) (η : Fin d → ℝ), (∀ i, 0 < η i) →
      (∀ i, η i ≤ shellRadius (1 / 16) C_r ρ s) →
      ∀ {h : (Fin d → ℤ) → ℂ}, (Summable fun n : Fin d → ℤ ↦ ‖h n‖) →
        eLpNorm (discMult (multiFreqMult (iwSet d (2 ^ s) ρ)
            (fun β ↦ contPolyMult d (N : ℝ) β * anisoSmoothBump d η β)) h) q Measure.count ≤
          ((C_iw_q * C_cp : ℝ≥0) : ℝ≥0∞) * eLpNorm h q Measure.count)
    (hAvg_bd : ∀ N : ℕ, 1 ≤ N → ∀ g : (Fin d → ℤ) → ℂ,
      eLpNorm (arithAvg d isPrime N g) q Measure.count ≤
        ENNReal.ofReal C_avg * eLpNorm g q Measure.count)
    (hC_per : ∀ {Q : ℕ}, 0 < Q → ∀ {r : ℝ}, 0 < r → 2 * r ≤ 1 / (4 * (Q : ℝ)) →
      ∀ (N : ℕ) {h : (Fin d → ℤ) → ℂ}, (Summable fun n : Fin d → ℤ ↦ ‖h n‖) →
        eLpNorm (discMult (periodize Q
            (fun β ↦ contPolyMult d (N : ℝ) β * smoothBump d r β)) h) q Measure.count ≤
          (C_per : ℝ≥0∞) * eLpNorm h q Measure.count) :
    let Mq_min : ℝ := (1 + ((C_iw_q * C_sb : ℝ≥0) : ℝ)) * C_avg + 1
    let Mq_A : ℝ := 2 * ((C_iw_q * C_sb : ℝ≥0) : ℝ) * C_avg + 1
    let Mq_B : ℝ := ((C_iw_q * C_cp : ℝ≥0) : ℝ) * C_Gq + 1
    let Mq_Cbig : ℝ := (C_per : ℝ) * C_Gq + 1
    (∀ (k N : ℕ), K_init ≤ k → 2 ^ k ≤ N → ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
      eLpNorm (discMult (minorArcRem d isPrime M ρ k N) g) q Measure.count ≤
        ENNReal.ofReal Mq_min * eLpNorm g q Measure.count) ∧
    (∀ (k s N : ℕ), K_init ≤ k → s ≤ activeShell M k → 2 ^ k ≤ N →
      ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
        eLpNorm (discMult (shellMajorA d isPrime M ρ s k N) g) q Measure.count ≤
          ENNReal.ofReal Mq_A * eLpNorm g q Measure.count) ∧
    (∀ (k s N : ℕ), K_init ≤ k → s ≤ activeShell M k → 2 ^ k ≤ N →
      ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
        eLpNorm (discMult (shellMajorB d isPrime M ρ s k N) g) q Measure.count ≤
          ENNReal.ofReal Mq_B * eLpNorm g q Measure.count) ∧
    (∀ (s N : ℕ) (g : (Fin d → ℤ) → ℂ), g.support.Finite →
      eLpNorm (discMult (shellMajorC d isPrime ρ s (shellRadius (1 / 16) C_r ρ s) N) g)
          q Measure.count ≤ ENNReal.ofReal Mq_B * eLpNorm g q Measure.count) ∧
    (∀ (s N : ℕ) (g : (Fin d → ℤ) → ℂ), g.support.Finite →
      eLpNorm (discMult (shellMajorC d isPrime ρ s
            (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) N) g)
          q Measure.count ≤ ENNReal.ofReal Mq_Cbig * eLpNorm g q Measure.count) := by
  intro Mq_min Mq_A Mq_B Mq_Cbig
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- minorArcRem
    intro k N hk hNlo g hg
    have hN1 : 1 ≤ N := (Nat.one_le_pow k 2 (by decide)).trans hNlo
    have hk3 : K₃ ≤ k := hK₃_le.trans hk
    set S := activeShell M k
    set η := anisoRadius d M k N
    have hηpos : ∀ i, 0 < η i := anisoRadius_pos hN1
    have hηle : ∀ i, η i ≤ shellRadius (1 / 16) C_r ρ S := fun i ↦
      anisoRadius_le_shellRadius (hrad k S N hk3 le_rfl hNlo i)
    have hsym : minorArcRem d isPrime M ρ k N = fun ξ ↦ arithMult d isPrime N ξ -
        multiFreqMult (iwSet d (2 ^ S) ρ) (anisoSmoothBump d η) ξ * arithMult d isPrime N ξ :=
      funext fun ξ ↦ by
        rw [minorArcRem_apply]
        change arithMult d isPrime N ξ *
            (1 - multiFreqMult (iwSet d (2 ^ S) ρ) (anisoSmoothBump d η) ξ) = _
        ring
    obtain ⟨Ca, _, hA⟩ := exists_norm_arithMult_le isPrime
    have hA_props : AEStronglyMeasurable (arithMult d isPrime N) (volume.restrict (unitCube d)) ∧
        ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖arithMult d isPrime N ξ‖ ≤ B :=
      ⟨(continuous_arithMult d isPrime N).aestronglyMeasurable, Ca, ae_of_all _ (hA d N)⟩
    have hmf_props := unitCube_props_anisoMultiFreq hd (iwSet d (2 ^ S) ρ) hηpos
    obtain ⟨Bmf, hBmf⟩ := hmf_props.2
    have hprod_props : AEStronglyMeasurable (fun ξ ↦
          multiFreqMult (iwSet d (2 ^ S) ρ) (anisoSmoothBump d η) ξ * arithMult d isPrime N ξ)
          (volume.restrict (unitCube d)) ∧
        ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
          ‖multiFreqMult (iwSet d (2 ^ S) ρ) (anisoSmoothBump d η) ξ *
            arithMult d isPrime N ξ‖ ≤ B := by
      refine ⟨hmf_props.1.mul hA_props.1, max Bmf 0 * Ca, ?_⟩
      filter_upwards [hBmf] with ξ hξ
      rw [norm_mul]
      exact mul_le_mul (hξ.trans (le_max_left _ _)) (hA d N ξ) (norm_nonneg _) (le_max_right _ _)
    obtain ⟨Bp, hBp⟩ := hprod_props.2
    have havg_eq : discMult (arithMult d isPrime N) g = arithAvg d isPrime N g :=
      funext fun m ↦ (arithAvg_eq_discMult isPrime hg m).symm
    have havg_fin : (arithAvg d isPrime N g).support.Finite := support_arithAvg_finite isPrime hg
    have hdisc : discMult (minorArcRem d isPrime M ρ k N) g =
        arithAvg d isPrime N g -
          discMult (multiFreqMult (iwSet d (2 ^ S) ρ) (anisoSmoothBump d η))
            (arithAvg d isPrime N g) := by
      ext m
      rw [hsym, discMult_sub_mult hA_props.1 (ae_of_all _ (hA d N)) hprod_props.1 hBp
        (summable_of_finSupport hg) m, Pi.sub_apply, ← havg_eq,
        discMult_comp hA_props.1 hA_props.2 hg
          (by rw [havg_eq]; exact summable_of_finSupport havg_fin) m]
    rw [hdisc, sub_eq_add_neg]
    have hbd1 := hAvg_bd N hN1 g
    have hbd2 := (hIW_q_aniso (2 ^ S) (Nat.one_le_pow S 2 (by decide))
      (2 * shellRadius (1 / 16) C_r ρ S)
      (mul_pos zero_lt_two (shellRadius_pos (by norm_num) C_r ρ S))
      (h2r_le_iw S C_exp_iw_q hCe_iwq) η hηpos
      (fun i ↦ by linarith [hηle i]) _ havg_fin).trans (mul_le_mul_right hbd1 _)
    refine ((eLpNorm_add_le (f := _) (g := -_) hq1.le).trans
      (add_le_add hbd1 ((eLpNorm_neg ..).trans_le hbd2))).trans ?_
    rw [← mul_assoc, ← add_mul]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_add hC_avg.le (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [Mq_min]; linarith)
  · -- shellMajorA
    intro k s N hk hs hNlo g hg
    have hN1 : 1 ≤ N := (Nat.one_le_pow k 2 (by decide)).trans hNlo
    have hk3 : K₃ ≤ k := hK₃_le.trans hk
    set η := anisoRadius d M k N
    have hηpos : ∀ i, 0 < η i := anisoRadius_pos hN1
    have hηle : ∀ i, η i ≤ shellRadius (1 / 16) C_r ρ s := fun i ↦
      anisoRadius_le_shellRadius (hrad k s N hk3 hs hNlo i)
    obtain ⟨Ca, _, hA⟩ := exists_norm_arithMult_le isPrime
    have hA_props : AEStronglyMeasurable (arithMult d isPrime N) (volume.restrict (unitCube d)) ∧
        ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖arithMult d isPrime N ξ‖ ≤ B :=
      ⟨(continuous_arithMult d isPrime N).aestronglyMeasurable, Ca, ae_of_all _ (hA d N)⟩
    have havg_eq : discMult (arithMult d isPrime N) g = arithAvg d isPrime N g :=
      funext fun m ↦ (arithAvg_eq_discMult isPrime hg m).symm
    have havg_fin : (arithAvg d isPrime N g).support.Finite := support_arithAvg_finite isPrime hg
    have hcomp : discMult (shellMajorA d isPrime M ρ s k N) g =
        discMult (multiFreqMult (iwShell d ρ s) (anisoSmoothBump d η))
          (arithAvg d isPrime N g) := by
      ext m
      have hsym : shellMajorA d isPrime M ρ s k N = fun ξ ↦
          multiFreqMult (iwShell d ρ s) (anisoSmoothBump d η) ξ * arithMult d isPrime N ξ :=
        funext fun ξ ↦ by
          rw [shellMajorA_apply]
          change arithMult d isPrime N ξ *
            multiFreqMult (iwShell d ρ s) (anisoSmoothBump d η) ξ = _
          ring
      rw [hsym, ← havg_eq,
        discMult_comp hA_props.1 hA_props.2 hg
          (by rw [havg_eq]; exact summable_of_finSupport havg_fin) m]
    rw [hcomp]
    have hRle := h2r_le_iw s C_exp_iw_q hCe_iwq
    have hbd_avg := hAvg_bd N hN1 g
    cases s with
    | zero =>
      rw [iwShell_zero]
      have h1 := (hIW_q_aniso 1 le_rfl (2 * shellRadius (1 / 16) C_r ρ 0)
        (mul_pos zero_lt_two (shellRadius_pos (by norm_num) C_r ρ 0))
        (by simpa using hRle) η hηpos (fun i ↦ by linarith [hηle i]) _ havg_fin).trans
        (mul_le_mul_right hbd_avg _)
      refine h1.trans ?_
      rw [← mul_assoc]; refine mul_le_mul_left ?_ _
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by
        dsimp only [Mq_A]
        have : 0 ≤ ((C_iw_q * C_sb : ℝ≥0) : ℝ) * C_avg := by positivity
        linarith)
    | succ s' =>
      have hsub : iwSet d (2 ^ s') ρ ⊆ iwSet d (2 ^ (s' + 1)) ρ :=
        iwSet_mono hρ (Nat.one_le_pow s' 2 (by decide))
          (Nat.pow_le_pow_right (by decide) (Nat.le_succ s'))
      have hsym_diff : multiFreqMult (iwShell d ρ (s' + 1)) (anisoSmoothBump d η) =
          fun ξ ↦ multiFreqMult (iwSet d (2 ^ (s' + 1)) ρ) (anisoSmoothBump d η) ξ -
            multiFreqMult (iwSet d (2 ^ s') ρ) (anisoSmoothBump d η) ξ := funext fun ξ ↦ by
        change (∑ θ ∈ iwShell d ρ (s' + 1), _) = (∑ θ ∈ iwSet d (2 ^ (s' + 1)) ρ, _) -
          ∑ θ ∈ iwSet d (2 ^ s') ρ, _
        rw [iwShell_succ_eq_sdiff d hρ s', Finset.sum_sdiff_eq_sub hsub]
      have hp1 := unitCube_props_anisoMultiFreq hd (iwSet d (2 ^ (s' + 1)) ρ) hηpos
      have hp2 := unitCube_props_anisoMultiFreq hd (iwSet d (2 ^ s') ρ) hηpos
      obtain ⟨B₁, hB₁⟩ := hp1.2; obtain ⟨B₂, hB₂⟩ := hp2.2
      have hdisc_diff : discMult (multiFreqMult (iwShell d ρ (s' + 1)) (anisoSmoothBump d η))
            (arithAvg d isPrime N g) =
          discMult (multiFreqMult (iwSet d (2 ^ (s' + 1)) ρ) (anisoSmoothBump d η))
              (arithAvg d isPrime N g) -
            discMult (multiFreqMult (iwSet d (2 ^ s') ρ) (anisoSmoothBump d η))
              (arithAvg d isPrime N g) := by
        ext m; rw [hsym_diff, discMult_sub_mult hp1.1 hB₁ hp2.1 hB₂
          (summable_of_finSupport havg_fin) m, Pi.sub_apply]
      rw [hdisc_diff, sub_eq_add_neg]
      have hRle_prev : 2 * shellRadius (1 / 16) C_r ρ (s' + 1) ≤
          Real.exp (-C_exp_iw_q * ((2 ^ s' : ℕ) : ℝ) ^ ρ) := by
        have hmono : ((2 ^ s' : ℕ) : ℝ) ^ ρ ≤ ((2 ^ (s' + 1) : ℕ) : ℝ) ^ ρ :=
          Real.rpow_le_rpow (Nat.cast_nonneg _)
            (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (Nat.le_succ s'))) hρ.le
        by_cases hCe0 : 0 ≤ C_exp_iw_q
        · exact hRle.trans (Real.exp_le_exp.mpr (by nlinarith))
        · have h1 : (2 * shellRadius (1 / 16) C_r ρ (s' + 1)) ≤ 1 := by
            linarith [shellRadius_le (r₀ := 1 / 16) (by norm_num) hC_r_pos.le (ρ := ρ) (s' + 1)]
          have h2 : 1 ≤ Real.exp (-C_exp_iw_q * ((2 ^ s' : ℕ) : ℝ) ^ ρ) :=
            Real.one_le_exp (by have : 0 ≤ ((2 ^ s' : ℕ) : ℝ) ^ ρ := (by positivity); nlinarith)
          exact h1.trans h2
      have hb1 := (hIW_q_aniso (2 ^ (s' + 1)) (Nat.one_le_pow _ 2 (by decide))
        (2 * shellRadius (1 / 16) C_r ρ (s' + 1))
        (mul_pos zero_lt_two (shellRadius_pos (by norm_num) C_r ρ (s' + 1)))
        hRle η hηpos (fun i ↦ by linarith [hηle i]) _ havg_fin).trans (mul_le_mul_right hbd_avg _)
      have hb2 := (hIW_q_aniso (2 ^ s') (Nat.one_le_pow _ 2 (by decide))
        (2 * shellRadius (1 / 16) C_r ρ (s' + 1))
        (mul_pos zero_lt_two (shellRadius_pos (by norm_num) C_r ρ (s' + 1)))
        hRle_prev η hηpos (fun i ↦ by linarith [hηle i]) _ havg_fin).trans
        (mul_le_mul_right hbd_avg _)
      refine ((eLpNorm_add_le (f := _) (g := -_) hq1.le).trans
        (add_le_add hb1 ((eLpNorm_neg ..).trans_le hb2))).trans ?_
      rw [← mul_assoc, ← add_mul]; refine mul_le_mul_left ?_ _
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by dsimp only [Mq_A]; linarith)
  · -- shellMajorB
    intro k s N hk hs hNlo g hg
    have hN1 : 1 ≤ N := (Nat.one_le_pow k 2 (by decide)).trans hNlo
    have hk3 : K₃ ≤ k := hK₃_le.trans hk
    set η := anisoRadius d M k N
    have hηpos : ∀ i, 0 < η i := anisoRadius_pos hN1
    have hηle : ∀ i, η i ≤ shellRadius (1 / 16) C_r ρ s := fun i ↦
      anisoRadius_le_shellRadius (hrad k s N hk3 hs hNlo i)
    set r := shellRadius (1 / 16) C_r ρ s
    have hr : 0 < r := shellRadius_pos (by norm_num) C_r ρ s
    have h2r4 : 2 * r ≤ 1 / 4 := by
      linarith [shellRadius_le (r₀ := 1 / 16) (by norm_num) hC_r_pos.le (ρ := ρ) s]
    have hG_props := unitCube_props_shellGaussMult (d := d) isPrime ρ s (by positivity : 0 < 2 * r)
    have hG_summ := summable_norm_discMult_shellGaussMult (d := d) isPrime ρ s
      (by positivity : 0 < 2 * r) h2r4 hg
    have hfac : discMult (shellMajorB d isPrime M ρ s k N) g =
        discMult (multiFreqMult (iwSet d (2 ^ s) ρ)
          (fun β ↦ contPolyMult d (N : ℝ) β * anisoSmoothBump d η β))
          (discMult (shellGaussMult d isPrime ρ s (2 * r)) g) := by
      ext m
      rw [discMult_comp hG_props.1 hG_props.2 hg hG_summ m]
      congr 1; ext ξ; rw [mul_comm]
      have h1 := sum_periodize_smoothBump_mul_eq_inter
        (Θ := iwSet d (2 ^ s) ρ) (Θ₁ := iwShell d ρ s) (Θ₂ := iwSet d (2 ^ s) ρ)
        (iwShell_subset_iwSet d ρ s) Finset.Subset.rfl (r₂ := 2 * r) (by positivity)
        (by linarith)
        (fun θ₁ h₁ θ₂ h₂ hne ℓ ↦ by
          obtain ⟨i, hi⟩ := hsep_rs s θ₁ h₁ θ₂ h₂ hne ℓ
          exact ⟨i, by linarith⟩)
        (arithGaussAt d isPrime)
        (m := fun β ↦ contPolyMult d (N : ℝ) β * anisoSmoothBump d η β)
        (fun β ⟨i, hi⟩ ↦ by rw [anisoSmoothBump_eq_zero hηpos ⟨i, by linarith [hηle i]⟩, mul_zero])
        ξ
      rw [Finset.inter_eq_left.mpr (iwShell_subset_iwSet d ρ s)] at h1
      exact h1.symm
    rw [hfac]
    have hb1 := hIW_q_cp s N η hηpos hηle hG_summ
    have hb2 := hGq_unif s (2 * r) (by positivity) (h2r_le_exp s C_exp_Gq hCe_Gq) g hg
    refine (hb1.trans (mul_le_mul_right hb2 _)).trans ?_
    rw [← mul_assoc]; refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [Mq_B]; linarith)
  · -- shellMajorC (shellRadius)
    intro s N g hg
    have hfac : discMult (shellMajorC d isPrime ρ s (shellRadius (1 / 16) C_r ρ s) N) g =
        discMult (multiFreqMult (iwSet d (2 ^ s) ρ)
          (fun β ↦ contPolyMult d (N : ℝ) β *
            anisoSmoothBump d (fun _ ↦ shellRadius (1 / 16) C_r ρ s) β))
          (discMult (shellGaussMult d isPrime ρ s (2 * shellRadius (1 / 16) C_r ρ s)) g) := by
      ext m; simp_rw [anisoSmoothBump_const]; exact (hProp4 s N g hg m).1
    rw [hfac]
    have h2r4 : 2 * shellRadius (1 / 16) C_r ρ s ≤ 1 / 4 := by
      linarith [shellRadius_le (r₀ := 1 / 16) (by norm_num) hC_r_pos.le (ρ := ρ) s]
    have hG_summ := summable_norm_discMult_shellGaussMult (d := d) isPrime ρ s
      (mul_pos zero_lt_two (shellRadius_pos (by norm_num) C_r ρ s)) h2r4 hg
    have hb1 := hIW_q_cp s N (fun _ ↦ shellRadius (1 / 16) C_r ρ s)
      (fun _ ↦ shellRadius_pos (by norm_num) C_r ρ s) (fun _ ↦ le_rfl) hG_summ
    have hb2 := hGq_unif s (2 * shellRadius (1 / 16) C_r ρ s)
      (mul_pos zero_lt_two (shellRadius_pos (by norm_num) C_r ρ s))
      (h2r_le_exp s C_exp_Gq hCe_Gq) g hg
    refine (hb1.trans (mul_le_mul_right hb2 _)).trans ?_
    rw [← mul_assoc]; refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [Mq_B]; linarith)
  · -- shellMajorC (shellBigRadius)
    intro s N g hg
    rw [funext fun m ↦ (hProp4 s N g hg m).2]
    have hrG4 : shellGaussRadius d (1 / 16) (1 / 8) C_r ρ s ≤ 1 / 4 :=
      (min_le_left _ _).trans
        ((shellRadius_le (by norm_num) hC_r_pos.le s).trans (by norm_num))
    have hG_summ := summable_norm_discMult_shellGaussMult (d := d) isPrime ρ s
      (shellGaussRadius_pos d (by norm_num) (by norm_num) C_r ρ s) hrG4 hg
    have hb1 := hC_per (shellQ_pos d ρ s)
      (shellBigRadius_pos d (by norm_num) (by norm_num) C_r ρ s) (hBigQ s) N hG_summ
    have hb2 := hGq_unif s (shellGaussRadius d (1 / 16) (1 / 8) C_r ρ s)
      (shellGaussRadius_pos d (by norm_num) (by norm_num) C_r ρ s)
      (hrG_le_exp s C_exp_Gq hCe_Gq) g hg
    refine (hb1.trans (mul_le_mul_right hb2 _)).trans ?_
    rw [← mul_assoc]; refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [Mq_Cbig]; linarith)

/-- Interpolated `ℓ^p` difference bound `‖A - C(r)‖_p ≤ C_err * 2^(-c_s * s) * k^(-B_err) * ‖f‖_p`
combining `A - B` and `B - C(r)` interpolation estimates. -/
private lemma majorArc_AC_interp_bound {d M K_init K₂ : ℕ} (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (hK_init2 : 2 ≤ K_init) (hK₂_le : K₂ ≤ K_init) (isPrime : Bool)
    {p q : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) (hq1 : 1 < q) (hqt : q ≠ ⊤)
    {ρ C_r B_err B₀ C_int θ C_AB_inf C_BC_inf σ_BC Mq_A Mq_B C_err : ℝ}
    (hC_r_pos : 0 < C_r) (hB_err_pos : 0 < B_err) (hC_int : 0 < C_int)
    (hθB₀ : 2 * B_err ≤ θ * B₀) (hθMd : B_err ≤ θ * ((M : ℝ) / (d : ℝ)))
    (hC_AB_inf : 0 < C_AB_inf) (hC_BC_inf : 0 < C_BC_inf) (hMqA : 0 < Mq_A) (hMqB : 0 < Mq_B)
    (hreg : (q < p ∧ p < 2 ∧ C_int = interpConst q.toReal p.toReal 2 ∧
        θ = interpTheta q.toReal p.toReal 2) ∨
      (p = 2 ∧ 1 ≤ C_int ∧ θ = 1) ∨
      (2 < p ∧ p < q ∧ C_int = interpConst 2 p.toReal q.toReal ∧
        θ = 1 - interpTheta 2 p.toReal q.toReal))
    (hab_inf : ∀ (k s N : ℕ), K₂ ≤ k → s ≤ activeShell M k → 2 ^ k ≤ N → N ≤ 2 ^ (k + 1) →
      ∀ ξ : Fin d → ℝ,
        ‖shellMajorA d isPrime M ρ s k N ξ - shellMajorB d isPrime M ρ s k N ξ‖ ≤
          C_AB_inf * (k : ℝ) ^ (-B₀))
    (hbc_inf : ∀ (s k N : ℕ) (r : ℝ), 1 ≤ k → 2 ^ k ≤ N → 0 < r → 4 * r ≤ 1 →
      (∀ θ₁ ∈ iwShell d ρ s, ∀ θ₂ ∈ iwShell d ρ s, θ₁ ≠ θ₂ →
        ∀ ℓ : Fin d → ℤ, ∃ i : Fin d, 4 * r ≤ |(θ₁ i : ℝ) - (θ₂ i : ℝ) - (ℓ i : ℝ)|) →
      (∀ j : Fin d, anisoRadius d M k N j ≤ r) →
      ∀ ξ : Fin d → ℝ,
        ‖shellMajorB d isPrime M ρ s k N ξ - shellMajorC d isPrime ρ s r N ξ‖ ≤
          C_BC_inf * (2 : ℝ) ^ (-σ_BC * (s : ℝ)) * (k : ℝ) ^ (-((M : ℝ) / (d : ℝ))))
    (hsep_rs : ∀ s : ℕ, ∀ θ₁ ∈ iwSet d (2 ^ s) ρ, ∀ θ₂ ∈ iwSet d (2 ^ s) ρ, θ₁ ≠ θ₂ →
      ∀ ℓ : Fin d → ℤ, ∃ i : Fin d,
        8 * shellRadius (1 / 16) C_r ρ s ≤ |(θ₁ i : ℝ) - (θ₂ i : ℝ) - (ℓ i : ℝ)|)
    (hA_q : ∀ (k s N : ℕ), K_init ≤ k → s ≤ activeShell M k → 2 ^ k ≤ N →
      ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
        eLpNorm (discMult (shellMajorA d isPrime M ρ s k N) g) q Measure.count ≤
          ENNReal.ofReal Mq_A * eLpNorm g q Measure.count)
    (hB_q : ∀ (k s N : ℕ), K_init ≤ k → s ≤ activeShell M k → 2 ^ k ≤ N →
      ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
        eLpNorm (discMult (shellMajorB d isPrime M ρ s k N) g) q Measure.count ≤
          ENNReal.ofReal Mq_B * eLpNorm g q Measure.count)
    (k s N : ℕ) (r Mq_C : ℝ) (hk : K_init ≤ k) (hs : s ≤ activeShell M k)
    (hNlo : 2 ^ k ≤ N) (hNhi : N ≤ 2 ^ (k + 1)) (hr : 0 < r)
    (hr_le : r ≤ shellRadius (1 / 16) C_r ρ s)
    (hMqC : 0 < Mq_C)
    (hsum_le : C_int * C_AB_inf ^ θ * (Mq_A + Mq_B) ^ (1 - θ) *
        (3 * (2 : ℝ) ^ M) ^ (B_err / (M : ℝ)) +
        C_int * C_BC_inf ^ θ * (Mq_B + Mq_C) ^ (1 - θ) ≤ C_err)
    (hηr : ∀ j : Fin d, anisoRadius d M k N j ≤ r)
    (hCq : ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
      eLpNorm (discMult (shellMajorC d isPrime ρ s r N) g) q Measure.count ≤
        ENNReal.ofReal Mq_C * eLpNorm g q Measure.count)
    (f : (Fin d → ℤ) → ℂ) (hf : f.support.Finite) :
    eLpNorm (discMult (shellMajorA d isPrime M ρ s k N) f -
        discMult (shellMajorC d isPrime ρ s r N) f) p Measure.count ≤
      ENNReal.ofReal (C_err * (2 : ℝ) ^ (-min (B_err / (M : ℝ)) (θ * σ_BC) * (s : ℝ)) *
        (k : ℝ) ^ (-B_err)) * eLpNorm f p Measure.count := by
  let c_s : ℝ := min (B_err / (M : ℝ)) (θ * σ_BC)
  let C_sh_fac : ℝ := (3 * (2 : ℝ) ^ M) ^ (B_err / (M : ℝ))
  let C_AB_p : ℝ := C_int * C_AB_inf ^ θ * (Mq_A + Mq_B) ^ (1 - θ) * C_sh_fac
  have hN1 : 1 ≤ N := (Nat.one_le_pow k 2 (by decide)).trans hNlo
  have hk2 : K₂ ≤ k := hK₂_le.trans hk
  have hk_ge2 : 2 ≤ k := hK_init2.trans hk
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hAp := unitCube_props_shellMajorA hd isPrime M ρ s (k := k) hN1
  have hBp := unitCube_props_shellMajorB hd isPrime M ρ s (k := k) hN1
  have hCp := unitCube_props_shellMajorC (d := d) isPrime ρ s hr N
  obtain ⟨Ba, hBa⟩ := hAp.2; obtain ⟨Bb, hBb⟩ := hBp.2; obtain ⟨Bc, hBc⟩ := hCp.2
  have hAB : eLpNorm (discMult (shellMajorA d isPrime M ρ s k N) f -
        discMult (shellMajorB d isPrime M ρ s k N) f) p Measure.count ≤
      ENNReal.ofReal (C_AB_p * (2 : ℝ) ^ (-c_s * (s : ℝ)) * (k : ℝ) ^ (-B_err)) *
        eLpNorm f p Measure.count := by
    have hdiff_eq : ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
        discMult (shellMajorA d isPrime M ρ s k N) g -
          discMult (shellMajorB d isPrime M ρ s k N) g =
        discMult (fun ξ ↦ shellMajorA d isPrime M ρ s k N ξ -
          shellMajorB d isPrime M ρ s k N ξ) g := fun g hg ↦ funext fun m ↦
      (discMult_sub_mult hAp.1 hBa hBp.1 hBb (summable_of_finSupport hg) m).symm
    rw [hdiff_eq f hf]
    have hint := eLpNorm_discMult_interp_of_Linf_Lq hp hpt hq1 hqt
      (m := fun ξ ↦ shellMajorA d isPrime M ρ s k N ξ - shellMajorB d isPrime M ρ s k N ξ)
      (M₂ := C_AB_inf * (k : ℝ) ^ (-B₀)) (Mq := Mq_A + Mq_B) (by positivity) (by positivity)
      hreg (hAp.1.sub hBp.1) (hab_inf k s N hk2 hs hNlo hNhi)
      (fun g hg ↦ by
        rw [← hdiff_eq g hg, sub_eq_add_neg]
        refine ((eLpNorm_add_le (f := _) (g := -_) hq1.le).trans
          (add_le_add (hA_q k s N hk hs hNlo g hg)
            ((eLpNorm_neg ..).trans_le (hB_q k s N hk hs hNlo g hg)))).trans_eq ?_
        rw [← add_mul, ← ENNReal.ofReal_add hMqA.le hMqB.le]) hf
    refine hint.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have hk_rpow : ((k : ℝ) ^ (-B₀)) ^ θ ≤
        C_sh_fac * (2 : ℝ) ^ (-c_s * (s : ℝ)) * (k : ℝ) ^ (-B_err) := by
      have h1 : ((k : ℝ) ^ (-B₀)) ^ θ ≤ (k : ℝ) ^ (-B_err) * (k : ℝ) ^ (-B_err) := by
        rw [← Real.rpow_mul hk_pos.le, ← Real.rpow_add hk_pos]
        exact Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith)
      have h2 := rpow_neg_le_of_le_activeShell hM1 hk_ge2 hs hB_err_pos
      have h3 : (2 : ℝ) ^ (-(B_err / (M : ℝ)) * (s : ℝ)) ≤ (2 : ℝ) ^ (-c_s * (s : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have hcs : c_s ≤ B_err / (M : ℝ) := min_le_left _ _
          have hs_nn : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
          nlinarith)
      calc ((k : ℝ) ^ (-B₀)) ^ θ
          ≤ (k : ℝ) ^ (-B_err) * (k : ℝ) ^ (-B_err) := h1
        _ ≤ (C_sh_fac * (2 : ℝ) ^ (-(B_err / (M : ℝ)) * (s : ℝ))) * (k : ℝ) ^ (-B_err) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ ≤ C_sh_fac * (2 : ℝ) ^ (-c_s * (s : ℝ)) * (k : ℝ) ^ (-B_err) := by gcongr
    rw [Real.mul_rpow hC_AB_inf.le (by positivity)]
    calc C_int * (C_AB_inf ^ θ * ((k : ℝ) ^ (-B₀)) ^ θ) * (Mq_A + Mq_B) ^ (1 - θ)
        = (C_int * C_AB_inf ^ θ * (Mq_A + Mq_B) ^ (1 - θ)) * ((k : ℝ) ^ (-B₀)) ^ θ := by ring
      _ ≤ (C_int * C_AB_inf ^ θ * (Mq_A + Mq_B) ^ (1 - θ)) *
            (C_sh_fac * (2 : ℝ) ^ (-c_s * (s : ℝ)) * (k : ℝ) ^ (-B_err)) := by gcongr
      _ = C_AB_p * (2 : ℝ) ^ (-c_s * (s : ℝ)) * (k : ℝ) ^ (-B_err) := by dsimp only [C_AB_p]; ring
  have hBC : eLpNorm (discMult (shellMajorB d isPrime M ρ s k N) f -
        discMult (shellMajorC d isPrime ρ s r N) f) p Measure.count ≤
      ENNReal.ofReal ((C_int * C_BC_inf ^ θ * (Mq_B + Mq_C) ^ (1 - θ)) *
          (2 : ℝ) ^ (-c_s * (s : ℝ)) * (k : ℝ) ^ (-B_err)) * eLpNorm f p Measure.count := by
    have hr4 : 4 * r ≤ 1 := by
      linarith [hr_le, shellRadius_le (r₀ := 1 / 16) (by norm_num) hC_r_pos.le (ρ := ρ) s]
    have hsep_r : ∀ θ₁ ∈ iwShell d ρ s, ∀ θ₂ ∈ iwShell d ρ s, θ₁ ≠ θ₂ →
        ∀ ℓ : Fin d → ℤ, ∃ i : Fin d, 4 * r ≤ |(θ₁ i : ℝ) - (θ₂ i : ℝ) - (ℓ i : ℝ)| := by
      intro θ₁ h₁ θ₂ h₂ hne ℓ
      obtain ⟨i, hi⟩ := hsep_rs s θ₁ (iwShell_subset_iwSet d ρ s h₁)
        θ₂ (iwShell_subset_iwSet d ρ s h₂) hne ℓ
      exact ⟨i, by linarith⟩
    have hdiff_eq : ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
        discMult (shellMajorB d isPrime M ρ s k N) g -
          discMult (shellMajorC d isPrime ρ s r N) g =
        discMult (fun ξ ↦ shellMajorB d isPrime M ρ s k N ξ -
          shellMajorC d isPrime ρ s r N ξ) g := fun g hg ↦ funext fun m ↦
      (discMult_sub_mult hBp.1 hBb hCp.1 hBc (summable_of_finSupport hg) m).symm
    rw [hdiff_eq f hf]
    let M₂ := C_BC_inf * (2 : ℝ) ^ (-σ_BC * (s : ℝ)) * (k : ℝ) ^ (-((M : ℝ) / (d : ℝ)))
    have hint := eLpNorm_discMult_interp_of_Linf_Lq hp hpt hq1 hqt
      (m := fun ξ ↦ shellMajorB d isPrime M ρ s k N ξ - shellMajorC d isPrime ρ s r N ξ)
      (M₂ := M₂) (Mq := Mq_B + Mq_C) (by positivity) (by positivity) hreg (hBp.1.sub hCp.1)
      (hbc_inf s k N r hk1 hNlo hr hr4 hsep_r hηr)
      (fun g hg ↦ by
        rw [← hdiff_eq g hg, sub_eq_add_neg]
        refine ((eLpNorm_add_le (f := _) (g := -_) hq1.le).trans
          (add_le_add (hB_q k s N hk hs hNlo g hg)
            ((eLpNorm_neg ..).trans_le (hCq g hg)))).trans_eq ?_
        rw [← add_mul, ← ENNReal.ofReal_add hMqB.le hMqC.le]) hf
    refine hint.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have hM₂_pow : M₂ ^ θ ≤ C_BC_inf ^ θ * (2 : ℝ) ^ (-c_s * (s : ℝ)) * (k : ℝ) ^ (-B_err) := by
      dsimp only [M₂]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hC_BC_inf.le (by positivity),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul hk_pos.le]
      have h2s : (2 : ℝ) ^ (-σ_BC * (s : ℝ) * θ) ≤ (2 : ℝ) ^ (-c_s * (s : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have hcs : c_s ≤ θ * σ_BC := min_le_right _ _
          have hs_nn : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
          nlinarith)
      have hkd : (k : ℝ) ^ (-((M : ℝ) / (d : ℝ)) * θ) ≤ (k : ℝ) ^ (-B_err) :=
        Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith)
      gcongr
    calc C_int * M₂ ^ θ * (Mq_B + Mq_C) ^ (1 - θ)
        ≤ C_int * (C_BC_inf ^ θ * (2 : ℝ) ^ (-c_s * (s : ℝ)) * (k : ℝ) ^ (-B_err)) *
            (Mq_B + Mq_C) ^ (1 - θ) := by gcongr
      _ = (C_int * C_BC_inf ^ θ * (Mq_B + Mq_C) ^ (1 - θ)) *
            (2 : ℝ) ^ (-c_s * (s : ℝ)) * (k : ℝ) ^ (-B_err) := by ring
  have hsplit : discMult (shellMajorA d isPrime M ρ s k N) f -
        discMult (shellMajorC d isPrime ρ s r N) f =
      (discMult (shellMajorA d isPrime M ρ s k N) f -
        discMult (shellMajorB d isPrime M ρ s k N) f) +
      (discMult (shellMajorB d isPrime M ρ s k N) f -
        discMult (shellMajorC d isPrime ρ s r N) f) := by ext n; simp
  rw [hsplit]
  have htri := eLpNorm_add_le
    (f := discMult (shellMajorA d isPrime M ρ s k N) f -
      discMult (shellMajorB d isPrime M ρ s k N) f)
    (g := discMult (shellMajorB d isPrime M ρ s k N) f -
      discMult (shellMajorC d isPrime ρ s r N) f)
    (μ := Measure.count) hp.le
  refine (htri.trans (add_le_add hAB hBC)).trans ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have hnn : 0 ≤ (2 : ℝ) ^ (-c_s * (s : ℝ)) * (k : ℝ) ^ (-B_err) := by positivity
  dsimp only [C_AB_p, C_sh_fac] at hsum_le ⊢
  nlinarith

/-- **Master major-arc shell package**: for $d \ge 1$, `isPrime : Bool`, $1 < p < \infty$, and
any target error exponent $B_{\mathrm{err}} \ge 2$, yields parameters $(M, K_{\mathrm{init}},
K_{\mathrm{dom}}, C_K, C_{K0}, \rho, C_r, c_s, c_G, C_{\mathrm{err}}, C_G, C_{\mathrm{iw}},
C_{\mathrm{single}}, q_0, q_1)$ satisfying all radius, separation, Gauss-decay, Hilbert
Ionescu–Wainger, exact factorization, single-scale, and $\ell^p$ approximation bounds needed for
both dyadic oscillation/jump and short-variation assembly. -/
theorem exists_majorArc_shell_params (d : ℕ) (hd : 1 ≤ d) (isPrime : Bool)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) {B_err : ℝ} (hB_err : 2 ≤ B_err) :
    ∃ (M K_init K_dom C_K C_K0 : ℕ) (ρ C_r c_s c_G C_err C_G C_single : ℝ)
      (C_iw : ℝ≥0) (q₀ q₁ : ℝ≥0∞),
      2 ≤ M ∧ 2 ≤ K_init ∧ 0 < ρ ∧ (M : ℝ) * ρ < 1 ∧
      0 < C_r ∧ 0 < c_s ∧ 0 < c_G ∧ 0 < C_err ∧ 0 < C_G ∧ 0 < C_single ∧
      1 < q₀ ∧ q₀ ≤ q₁ ∧ q₁ ≠ ⊤ ∧
      -- (1) Scale & radius bounds for every shell `s`
      (∀ s : ℕ,
        K_init ≤ shellBigScale K_init K_dom C_K s ∧
        shellStart M s ≤ shellBigScale K_init K_dom C_K s ∧
        shellBigScale K_init K_dom C_K s ≤ 2 ^ (C_K0 + 2 * s) ∧
        2 * shellBigRadius d (1 / 16) (1 / 8) C_r ρ s ≤ 1 / (4 * (shellQ d ρ s : ℝ)) ∧
        1 ≤ (2 : ℝ) ^ (shellBigScale K_init K_dom C_K s) *
          shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) ∧
      -- (2) Hilbert-valued Ionescu–Wainger bound on `ℓ^1(ℤ^d)` inputs at radius `2 * shellRadius`
      (∀ s : ℕ, ∀ {M_v : ℕ} {m : Fin M_v → (Fin d → ℝ) → ℂ} {A : ℝ≥0},
        (∀ j, AEStronglyMeasurable (m j) volume) →
        (∀ j, ∃ B : ℝ, ∀ ξ, ‖m j ξ‖ ≤ B) →
        (∀ j ξ, ξ ∉ symmCube d (2 * shellRadius (1 / 16) C_r ρ s) → m j ξ = 0) →
        (∀ q' ∈ ({q₀, q₁} : Finset ℝ≥0∞),
          ∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
            Integrable (contFourier F) volume →
            eLpNorm (fun x ↦ Real.sqrt (∑ j : Fin M_v, ‖contMult (m j) F x‖ ^ 2)) q' volume ≤
              (A : ℝ≥0∞) * eLpNorm F q' volume) →
        ∀ {h : (Fin d → ℤ) → ℂ}, (Summable fun n : Fin d → ℤ ↦ ‖h n‖) →
          eLpNorm (fun n ↦ Real.sqrt (∑ j : Fin M_v,
            ‖discMult (multiFreqMult (iwSet d (2 ^ s) ρ) (m j)) h n‖ ^ 2)) p Measure.count ≤
            ((C_iw * A : ℝ≥0) : ℝ≥0∞) * eLpNorm h p Measure.count) ∧
      -- (3) Shell Gauss multiplier `ℓ^p` exponential decay (both radii)
      (∀ s : ℕ, ∀ f : (Fin d → ℤ) → ℂ, f.support.Finite →
        eLpNorm (discMult (shellGaussMult d isPrime ρ s (2 * shellRadius (1 / 16) C_r ρ s)) f)
            p Measure.count ≤
          ENNReal.ofReal (C_G * (2 : ℝ) ^ (-c_G * (s : ℝ))) * eLpNorm f p Measure.count ∧
        eLpNorm (discMult (shellGaussMult d isPrime ρ s
              (shellGaussRadius d (1 / 16) (1 / 8) C_r ρ s)) f)
            p Measure.count ≤
          ENNReal.ofReal (C_G * (2 : ℝ) ^ (-c_G * (s : ℝ))) * eLpNorm f p Measure.count) ∧
      -- (4) Exact factorizations of `shellMajorC` at `shellRadius` and `shellBigRadius`
      (∀ s N : ℕ, ∀ f : (Fin d → ℤ) → ℂ, f.support.Finite → ∀ n : Fin d → ℤ,
        discMult (shellMajorC d isPrime ρ s (shellRadius (1 / 16) C_r ρ s) N) f n =
          discMult (multiFreqMult (iwSet d (2 ^ s) ρ)
            (fun β ↦ contPolyMult d (N : ℝ) β * smoothBump d (shellRadius (1 / 16) C_r ρ s) β))
            (discMult (shellGaussMult d isPrime ρ s (2 * shellRadius (1 / 16) C_r ρ s)) f) n ∧
        discMult (shellMajorC d isPrime ρ s (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) N) f n =
          discMult (periodize (shellQ d ρ s)
            (fun β ↦ contPolyMult d (N : ℝ) β *
              smoothBump d (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) β))
            (discMult (shellGaussMult d isPrime ρ s
              (shellGaussRadius d (1 / 16) (1 / 8) C_r ρ s)) f) n) ∧
      -- (5) Uniform single-scale `ℓ^p` bounds for `shellMajorC` at both radii
      (∀ s N : ℕ, ∀ f : (Fin d → ℤ) → ℂ, f.support.Finite →
        eLpNorm (discMult (shellMajorC d isPrime ρ s (shellRadius (1 / 16) C_r ρ s) N) f)
            p Measure.count ≤
          ENNReal.ofReal (C_single * (2 : ℝ) ^ (-c_G * (s : ℝ))) * eLpNorm f p Measure.count ∧
        eLpNorm (discMult (shellMajorC d isPrime ρ s
              (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) N) f)
            p Measure.count ≤
          ENNReal.ofReal (C_single * (2 : ℝ) ^ (-c_G * (s : ℝ))) * eLpNorm f p Measure.count) ∧
      -- (6) `ℓ^p` approximation error bounds (`minorArcRem`, `A - C(r_s)`, `A - C(r_big)`)
      (∀ k N : ℕ, K_init ≤ k → 2 ^ k ≤ N → N ≤ 2 ^ (k + 1) →
        ∀ f : (Fin d → ℤ) → ℂ, f.support.Finite →
          eLpNorm (discMult (minorArcRem d isPrime M ρ k N) f) p Measure.count ≤
            ENNReal.ofReal (C_err * (k : ℝ) ^ (-B_err)) * eLpNorm f p Measure.count) ∧
      (∀ k s N : ℕ, K_init ≤ k → s ≤ activeShell M k → 2 ^ k ≤ N → N ≤ 2 ^ (k + 1) →
        ∀ f : (Fin d → ℤ) → ℂ, f.support.Finite →
          eLpNorm (discMult (shellMajorA d isPrime M ρ s k N) f -
              discMult (shellMajorC d isPrime ρ s (shellRadius (1 / 16) C_r ρ s) N) f)
              p Measure.count ≤
            ENNReal.ofReal (C_err * (2 : ℝ) ^ (-c_s * (s : ℝ)) * (k : ℝ) ^ (-B_err)) *
              eLpNorm f p Measure.count) ∧
      (∀ k s N : ℕ, shellBigScale K_init K_dom C_K s ≤ k → 2 ^ k ≤ N → N ≤ 2 ^ (k + 1) →
        ∀ f : (Fin d → ℤ) → ℂ, f.support.Finite →
          eLpNorm (discMult (shellMajorA d isPrime M ρ s k N) f -
              discMult (shellMajorC d isPrime ρ s
                (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) N) f)
              p Measure.count ≤
            ENNReal.ofReal (C_err * (2 : ℝ) ^ (-c_s * (s : ℝ)) * (k : ℝ) ^ (-B_err)) *
              eLpNorm f p Measure.count) := by
  -- Step 1: Interpolation exponent `q` and parameters `M`, `ρ`
  obtain ⟨q, C_int, θ, hq1, hqt, hC_int, hθ0, _, hreg⟩ :=
    exists_discMult_interp_exponents hp hpt
  have hB_err_pos : 0 < B_err := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let B₀ : ℝ := max 2 (2 * B_err / θ)
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hθB₀ : 2 * B_err ≤ θ * B₀ := by
    have h1 : 2 * B_err / θ ≤ B₀ := le_max_right _ _
    exact (div_le_iff₀ hθ0).mp h1 |>.trans_eq (mul_comm _ _)
  obtain ⟨M₁, hM₁, hMin_inf⟩ := exists_norm_minorArcRem_le d hd isPrime hB₀_pos
  obtain ⟨M₂, hM₂, hAB_inf⟩ := exists_norm_shellMajorA_sub_shellMajorB_le d hd isPrime hB₀_pos
  let M : ℕ := max (max M₁ M₂) (Nat.ceil ((d : ℝ) * B_err / θ) + 2)
  have hM2 : 2 ≤ M := le_trans hM₁ ((le_max_left M₁ M₂).trans (le_max_left _ _))
  have hM1 : 1 ≤ M := by omega
  have hM_ge1 : M₁ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM_ge2 : M₂ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hθMd : B_err ≤ θ * ((M : ℝ) / (d : ℝ)) := by
    have h1 : (d : ℝ) * B_err / θ ≤ (M : ℝ) := by
      have hceil : (d : ℝ) * B_err / θ ≤ (Nat.ceil ((d : ℝ) * B_err / θ) : ℝ) := Nat.le_ceil _
      have hnat : Nat.ceil ((d : ℝ) * B_err / θ) ≤ M :=
        (Nat.le_add_right _ 2).trans (le_max_right _ _)
      exact hceil.trans (Nat.cast_le.mpr hnat)
    have h2 : (d : ℝ) * B_err ≤ (M : ℝ) * θ := (div_le_iff₀ hθ0).mp h1
    rw [mul_div_assoc', le_div_iff₀ hd_pos]; linarith
  let ρ : ℝ := 1 / (2 * (M : ℝ))
  have hρ : 0 < ρ := by positivity
  have hMρ : (M : ℝ) * ρ < 1 := by
    dsimp only [ρ]
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [mul_one_div, div_lt_one (by positivity)]; linarith
  have hρ_le1 : ρ ≤ 1 := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    nlinarith
  -- Step 2: Gather all `M, ρ`-dependent constants
  obtain ⟨C_min_inf, K₁, hC_min_inf, hK₁, hmin_inf⟩ := hMin_inf hM_ge1 hρ hMρ
  obtain ⟨C_AB_inf, K₂, hC_AB_inf, hK₂, hab_inf⟩ := hAB_inf hM_ge2 hρ hMρ
  obtain ⟨C_BC_inf, σ_BC, hC_BC_inf, hσ_BC, hbc_inf⟩ :=
    exists_norm_shellMajorB_sub_shellMajorC_le d hd isPrime M hρ
  obtain ⟨C_Gp, C_exp_Gp, c_G, hC_Gp, hC_exp_Gp, hc_G, hGauss_p⟩ :=
    exists_eLpNorm_shellGaussMult_le d hd isPrime hp hpt hρ
  obtain ⟨C_Gq, C_exp_Gq, c_Gq, hC_Gq, hC_exp_Gq, hc_Gq, hGauss_q⟩ :=
    exists_eLpNorm_shellGaussMult_le d hd isPrime hq1 hqt hρ
  obtain ⟨C_iw_q, C_exp_iw_q, q₀_q, q₁_q, hC_exp_iw_q, hq₀_q, hq₀₁_q, hq₁_q, hIW_q⟩ :=
    exists_ionescu_wainger_scalar_le d hq1 hqt hρ
  obtain ⟨C_iw_h, C_exp_iw_h, q₀, q₁, hC_exp_iw_h, hq₀, hq₀₁, hq₁, hIW_h⟩ :=
    exists_ionescu_wainger_hilbert_le d hp hpt hρ
  obtain ⟨C_per, hC_per⟩ := exists_eLpNorm_discMult_periodize_contPoly_smoothBump_le d
  obtain ⟨C_sb, hC_sb⟩ := exists_eLpNorm_contMult_anisoSmoothBump_le d
  obtain ⟨C_cp, hC_cp⟩ := exists_eLpNorm_contMult_contPolyMult_anisoSmoothBump_le d
  obtain ⟨C_avg, hC_avg, hAvg_bd⟩ := exists_eLpNorm_arithAvg_le isPrime
  obtain ⟨C_qDen, hC_qDen, hqDen_bd⟩ := exists_iwSet_qDen_bound d hρ
  -- Step 3: Define `C_r`, `K_init`, and high-scale geometry `K_dom, C_K`
  let C_r1 : ℝ := max C_exp_Gp C_exp_Gq
  let C_r2 : ℝ := max (max (C_exp_iw_q : ℝ) (C_exp_iw_h : ℝ)) (2 * (C_qDen : ℝ))
  let C_r : ℝ := max C_r1 C_r2 + 2
  have hC_r_pos : 0 < C_r := by
    have : 0 < max C_r1 C_r2 := lt_of_lt_of_le hC_exp_Gp ((le_max_left _ _).trans (le_max_left _ _))
    dsimp only [C_r]; linarith
  have hCe_Gp : C_exp_Gp ≤ C_r := by
    have h1 : C_exp_Gp ≤ max C_r1 C_r2 := (le_max_left _ _).trans (le_max_left _ _)
    dsimp only [C_r]; linarith
  have hCe_Gq : C_exp_Gq ≤ C_r := by
    have h1 : C_exp_Gq ≤ max C_r1 C_r2 := (le_max_right _ _).trans (le_max_left _ _)
    dsimp only [C_r]; linarith
  have hCe_iwq : (C_exp_iw_q : ℝ) ≤ C_r := by
    have h1 : (C_exp_iw_q : ℝ) ≤ max C_r1 C_r2 :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    dsimp only [C_r]; linarith
  have hCe_iwh : (C_exp_iw_h : ℝ) ≤ C_r := by
    have h1 : (C_exp_iw_h : ℝ) ≤ max C_r1 C_r2 :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    dsimp only [C_r]; linarith
  have hCe_qDen : 2 * (C_qDen : ℝ) ≤ C_r := by
    have h1 : 2 * (C_qDen : ℝ) ≤ max C_r1 C_r2 := (le_max_right _ _).trans (le_max_right _ _)
    dsimp only [C_r]; linarith
  obtain ⟨K₃, hK₃, hrad⟩ := exists_K_init_anisoRadius_le_exp d hM1 hρ hMρ (C := C_r) hC_r_pos.le
  let K_init : ℕ := max K₁ (max K₂ K₃)
  have hK_init2 : 2 ≤ K_init := hK₁.trans (le_max_left _ _)
  obtain ⟨K_dom, C_K, hProp1, haniso_le_rbig⟩ :=
    exists_shellBigScale_geometry d M K_init hM1 (r₀ := 1 / 16) (κ := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num) hρ hρ_le1 hC_r_pos
  -- Useful radius inequalities for all `s`
  have h2r_le_exp : ∀ (s : ℕ) (C_e : ℝ), C_e ≤ C_r →
      2 * shellRadius (1 / 16) C_r ρ s ≤ (1 / 4) * Real.exp (-C_e * ((2 ^ s : ℕ) : ℝ) ^ ρ) := by
    intro s C_e hCe
    rw [shellRadius_apply]
    have hnn : 0 ≤ ((2 ^ s : ℕ) : ℝ) ^ ρ := by positivity
    have hexp : Real.exp (-C_r * ((2 ^ s : ℕ) : ℝ) ^ ρ) ≤
        Real.exp (-C_e * ((2 ^ s : ℕ) : ℝ) ^ ρ) := Real.exp_le_exp.mpr (by nlinarith)
    linarith [Real.exp_pos (-C_e * ((2 ^ s : ℕ) : ℝ) ^ ρ)]
  have h2r_le_iw : ∀ (s : ℕ) (C_e : ℝ), C_e ≤ C_r →
      2 * shellRadius (1 / 16) C_r ρ s ≤ Real.exp (-C_e * ((2 ^ s : ℕ) : ℝ) ^ ρ) :=
    fun s C_e hCe ↦
      (h2r_le_exp s C_e hCe).trans (by linarith [Real.exp_pos (-C_e * ((2 ^ s : ℕ) : ℝ) ^ ρ)])
  have hrG_le_exp : ∀ (s : ℕ) (C_e : ℝ), C_e ≤ C_r →
      shellGaussRadius d (1 / 16) (1 / 8) C_r ρ s ≤
        (1 / 4) * Real.exp (-C_e * ((2 ^ s : ℕ) : ℝ) ^ ρ) :=
    fun s C_e hCe ↦
    (min_le_left _ _).trans
      (by linarith [h2r_le_exp s C_e hCe, shellRadius_pos (r₀ := 1 / 16) (by norm_num) C_r ρ s])
  have hsep_rs : ∀ s : ℕ, ∀ θ₁ ∈ iwSet d (2 ^ s) ρ, ∀ θ₂ ∈ iwSet d (2 ^ s) ρ, θ₁ ≠ θ₂ →
      ∀ ℓ : Fin d → ℤ, ∃ i : Fin d,
        8 * shellRadius (1 / 16) C_r ρ s ≤ |(θ₁ i : ℝ) - (θ₂ i : ℝ) - (ℓ i : ℝ)| := by
    intro s θ₁ h₁ θ₂ h₂ hne ℓ
    obtain ⟨i, hi⟩ := rat_separated_mod_int (mem_iwSet_bounds h₁) (mem_iwSet_bounds h₂) hne ℓ
    refine ⟨i, le_trans ?_ hi⟩
    have h2s : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
    have hqprod : (qDen θ₁ : ℝ) * (qDen θ₂ : ℝ) ≤
        Real.exp (2 * (C_qDen : ℝ) * ((2 ^ s : ℕ) : ℝ) ^ ρ) := by
      calc (qDen θ₁ : ℝ) * (qDen θ₂ : ℝ)
          ≤ Real.exp ((C_qDen : ℝ) * ((2 ^ s : ℕ) : ℝ) ^ ρ) *
              Real.exp ((C_qDen : ℝ) * ((2 ^ s : ℕ) : ℝ) ^ ρ) :=
            mul_le_mul (hqDen_bd (2 ^ s) h2s θ₁ h₁) (hqDen_bd (2 ^ s) h2s θ₂ h₂)
              (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (2 * (C_qDen : ℝ) * ((2 ^ s : ℕ) : ℝ) ^ ρ) := by
            rw [← Real.exp_add]; congr 1; ring
    have hq12pos : (0 : ℝ) < (qDen θ₁ : ℝ) * (qDen θ₂ : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (qDen_pos θ₁)) (Nat.cast_pos.mpr (qDen_pos θ₂))
    calc 8 * shellRadius (1 / 16) C_r ρ s = 4 * (2 * shellRadius (1 / 16) C_r ρ s) := by ring
      _ ≤ Real.exp (-(2 * (C_qDen : ℝ)) * ((2 ^ s : ℕ) : ℝ) ^ ρ) := by
          linarith [h2r_le_exp s (2 * (C_qDen : ℝ)) hCe_qDen]
      _ = (Real.exp (2 * (C_qDen : ℝ) * ((2 ^ s : ℕ) : ℝ) ^ ρ))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
      _ ≤ ((qDen θ₁ : ℝ) * (qDen θ₂ : ℝ))⁻¹ := inv_anti₀ hq12pos hqprod
      _ = 1 / ((qDen θ₁ : ℝ) * (qDen θ₂ : ℝ)) := (one_div _).symm
  -- Step 4: Properties (2), (3), (4), (5)
  have hProp2 : ∀ s : ℕ, ∀ {M_v : ℕ} {m : Fin M_v → (Fin d → ℝ) → ℂ} {A : ℝ≥0},
      (∀ j, AEStronglyMeasurable (m j) volume) →
      (∀ j, ∃ B : ℝ, ∀ ξ, ‖m j ξ‖ ≤ B) →
      (∀ j ξ, ξ ∉ symmCube d (2 * shellRadius (1 / 16) C_r ρ s) → m j ξ = 0) →
      (∀ q' ∈ ({q₀, q₁} : Finset ℝ≥0∞),
        ∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
          Integrable (contFourier F) volume →
          eLpNorm (fun x ↦ Real.sqrt (∑ j : Fin M_v, ‖contMult (m j) F x‖ ^ 2)) q' volume ≤
            (A : ℝ≥0∞) * eLpNorm F q' volume) →
      ∀ {h : (Fin d → ℤ) → ℂ}, (Summable fun n : Fin d → ℤ ↦ ‖h n‖) →
        eLpNorm (fun n ↦ Real.sqrt (∑ j : Fin M_v,
          ‖discMult (multiFreqMult (iwSet d (2 ^ s) ρ) (m j)) h n‖ ^ 2)) p Measure.count ≤
          ((C_iw_h * A : ℝ≥0) : ℝ≥0∞) * eLpNorm h p Measure.count := by
    intro s M_v m A hm hmb hsupp hcont h hh
    have hRle := h2r_le_iw s (C_exp_iw_h : ℝ) hCe_iwh
    have hprops : ∀ j, AEStronglyMeasurable (multiFreqMult (iwSet d (2 ^ s) ρ) (m j))
          (volume.restrict (unitCube d)) ∧
        ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
          ‖multiFreqMult (iwSet d (2 ^ s) ρ) (m j) ξ‖ ≤ B := fun j ↦ by
      obtain ⟨B, hB⟩ := hmb j
      exact unitCube_props_of_multiFreq (iwSet d (2 ^ s) ρ)
        (R := 4 * shellRadius (1 / 16) C_r ρ s)
        (hm j) hB (fun ξ ⟨i, hi⟩ ↦ hsupp j ξ fun hmem ↦ by
          have hle : |ξ i| ≤ 2 * shellRadius (1 / 16) C_r ρ s :=
            abs_le.mpr (hmem i (Set.mem_univ i))
          linarith [shellRadius_pos (r₀ := 1 / 16) (by norm_num) C_r ρ s])
    exact eLpNorm_discMult_sq_le_of_finSupport hp.le hpt
      (fun j ↦ (hprops j).1) (fun j ↦ (hprops j).2)
      (fun g hg ↦ hIW_h (2 ^ s) (Nat.one_le_pow s 2 (by decide))
        (2 * shellRadius (1 / 16) C_r ρ s)
        (mul_pos zero_lt_two (shellRadius_pos (by norm_num) C_r ρ s))
        hRle hm hmb hsupp hcont hg) hh
  have hProp3 : ∀ s : ℕ, ∀ f : (Fin d → ℤ) → ℂ, f.support.Finite →
      eLpNorm (discMult (shellGaussMult d isPrime ρ s (2 * shellRadius (1 / 16) C_r ρ s)) f)
          p Measure.count ≤
        ENNReal.ofReal (C_Gp * (2 : ℝ) ^ (-c_G * (s : ℝ))) * eLpNorm f p Measure.count ∧
      eLpNorm (discMult (shellGaussMult d isPrime ρ s
            (shellGaussRadius d (1 / 16) (1 / 8) C_r ρ s)) f)
          p Measure.count ≤
        ENNReal.ofReal (C_Gp * (2 : ℝ) ^ (-c_G * (s : ℝ))) * eLpNorm f p Measure.count :=
    fun s f hf ↦
      ⟨hGauss_p s (2 * shellRadius (1 / 16) C_r ρ s)
          (mul_pos zero_lt_two (shellRadius_pos (by norm_num) C_r ρ s))
          (h2r_le_exp s C_exp_Gp hCe_Gp) f hf,
        hGauss_p s (shellGaussRadius d (1 / 16) (1 / 8) C_r ρ s)
          (shellGaussRadius_pos d (by norm_num) (by norm_num) C_r ρ s)
          (hrG_le_exp s C_exp_Gp hCe_Gp) f hf⟩
  have hProp4 : ∀ s N : ℕ, ∀ f : (Fin d → ℤ) → ℂ, f.support.Finite → ∀ n : Fin d → ℤ,
      discMult (shellMajorC d isPrime ρ s (shellRadius (1 / 16) C_r ρ s) N) f n =
        discMult (multiFreqMult (iwSet d (2 ^ s) ρ)
          (fun β ↦ contPolyMult d (N : ℝ) β * smoothBump d (shellRadius (1 / 16) C_r ρ s) β))
          (discMult (shellGaussMult d isPrime ρ s (2 * shellRadius (1 / 16) C_r ρ s)) f) n ∧
      discMult (shellMajorC d isPrime ρ s (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) N) f n =
        discMult (periodize (shellQ d ρ s)
          (fun β ↦ contPolyMult d (N : ℝ) β *
            smoothBump d (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) β))
          (discMult (shellGaussMult d isPrime ρ s
            (shellGaussRadius d (1 / 16) (1 / 8) C_r ρ s)) f) n := by
    intro s N f hf n
    refine ⟨discMult_shellMajorC_eq_comp_iwSet isPrime s N
        (shellRadius_pos (by norm_num) C_r ρ s)
        (by linarith [shellRadius_le (r₀ := 1 / 16) (by norm_num) hC_r_pos.le (ρ := ρ) s])
        (hsep_rs s) hf n, ?_⟩
    rw [shellBigRadius_apply]
    exact discMult_shellMajorC_eq_comp_periodize isPrime s N
      (shellGaussRadius_pos d (by norm_num) (by norm_num) C_r ρ s)
      (by rw [shellGaussRadius_apply]
          have h1 : min (shellRadius (1 / 16) C_r ρ s) ((1 / 8 : ℝ) / (shellQ d ρ s : ℝ)) ≤
              (1 / 8 : ℝ) / (shellQ d ρ s : ℝ) := min_le_right _ _
          have hq : (0 : ℝ) < (shellQ d ρ s : ℝ) := Nat.cast_pos.mpr (shellQ_pos d ρ s)
          have h2 : 4 * ((1 / 8 : ℝ) / (shellQ d ρ s : ℝ)) = 1 / (2 * (shellQ d ρ s : ℝ)) := by
            field_simp [hq.ne']; ring
          have h3 : 1 / (2 * (shellQ d ρ s : ℝ)) ≤ 1 / (shellQ d ρ s : ℝ) := by
            gcongr; linarith
          linarith)
      hf n
  let C_single : ℝ := max (((C_iw_h * C_cp : ℝ≥0) : ℝ) * C_Gp) ((C_per : ℝ) * C_Gp) + 1
  have hC_single_pos : 0 < C_single := by positivity
  have hProp5 : ∀ s N : ℕ, ∀ f : (Fin d → ℤ) → ℂ, f.support.Finite →
      eLpNorm (discMult (shellMajorC d isPrime ρ s (shellRadius (1 / 16) C_r ρ s) N) f)
          p Measure.count ≤
        ENNReal.ofReal (C_single * (2 : ℝ) ^ (-c_G * (s : ℝ))) * eLpNorm f p Measure.count ∧
      eLpNorm (discMult (shellMajorC d isPrime ρ s
            (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) N) f)
          p Measure.count ≤
        ENNReal.ofReal (C_single * (2 : ℝ) ^ (-c_G * (s : ℝ))) * eLpNorm f p Measure.count := by
    intro s N f hf
    constructor
    · rw [funext fun n ↦ (hProp4 s N f hf n).1]
      set r := shellRadius (1 / 16) C_r ρ s
      have hr : 0 < r := shellRadius_pos (by norm_num) C_r ρ s
      have h2r4 : 2 * r ≤ 1 / 4 := by
        linarith [shellRadius_le (r₀ := 1 / 16) (by norm_num) hC_r_pos.le (ρ := ρ) s]
      have hGsumm := summable_norm_discMult_shellGaussMult (d := d) isPrime ρ s
        (by positivity : 0 < 2 * r) h2r4 hf
      let m : (Fin d → ℝ) → ℂ := fun β ↦ contPolyMult d (N : ℝ) β * smoothBump d r β
      have hiw := hProp2 s (M_v := 1) (m := fun _ ↦ m) (A := C_cp)
        (fun _ ↦ ((continuous_contPolyMult d _).mul
          (continuous_smoothBump d r)).aestronglyMeasurable)
        (fun _ ↦ ⟨1, norm_contPoly_mul_smoothBump_le_one d _ r⟩)
        (fun _ β hβ ↦ by
          obtain ⟨i, hi⟩ := exists_outside_symmCube hβ
          dsimp only [m]; rw [smoothBump_eq_zero hr ⟨i, hi.le⟩, mul_zero])
        (fun q' hq' F hFc hFi hFh ↦ by
          have ⟨hq'1, hq't⟩ : 1 ≤ q' ∧ q' ≠ ⊤ := by
            rcases Finset.mem_insert.mp hq' with rfl | hq'
            · exact ⟨hq₀.le, ne_top_of_le_ne_top hq₁ hq₀₁⟩
            · rw [Finset.mem_singleton.mp hq']; exact ⟨(hq₀.trans_le hq₀₁).le, hq₁⟩
          have hnorm : eLpNorm (fun x ↦ Real.sqrt (∑ _ : Fin 1, ‖contMult m F x‖ ^ 2)) q' volume =
              eLpNorm (contMult m F) q' volume :=
            eLpNorm_sqrt_fin1_eq (continuous_contMult_of_bdd (m := m)
              ((continuous_contPolyMult d _).mul (continuous_smoothBump d r)).aestronglyMeasurable
              (norm_contPoly_mul_smoothBump_le_one d _ r) hFh).aestronglyMeasurable
          rw [hnorm]
          have hm_eq : m = fun β ↦ contPolyMult d (N : ℝ) β * anisoSmoothBump d (fun _ ↦ r) β :=
            funext fun β ↦ by dsimp only [m]; rw [anisoSmoothBump_const]
          rw [hm_eq]; exact hC_cp hq'1 hq't (N : ℝ) (fun _ ↦ hr) F hFc hFi hFh)
        hGsumm
      rw [eLpNorm_sqrt_fin1_eq (measurable_of_countable _).aestronglyMeasurable] at hiw
      refine (hiw.trans (mul_le_mul_right (hProp3 s f hf).1 _)).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_left ?_ _
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle : (((C_iw_h * C_cp : ℝ≥0) : ℝ) * C_Gp) ≤ C_single := by
        dsimp only [C_single]
        linarith [le_max_left (((C_iw_h * C_cp : ℝ≥0) : ℝ) * C_Gp) ((C_per : ℝ) * C_Gp)]
      calc (((C_iw_h * C_cp : ℝ≥0) : ℝ) * (C_Gp * (2 : ℝ) ^ (-c_G * (s : ℝ))))
          = (((C_iw_h * C_cp : ℝ≥0) : ℝ) * C_Gp) * (2 : ℝ) ^ (-c_G * (s : ℝ)) := by ring
        _ ≤ C_single * (2 : ℝ) ^ (-c_G * (s : ℝ)) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
    · rw [funext fun n ↦ (hProp4 s N f hf n).2]
      have hrG4 : shellGaussRadius d (1 / 16) (1 / 8) C_r ρ s ≤ 1 / 4 :=
        (min_le_left _ _).trans
          ((shellRadius_le (by norm_num) hC_r_pos.le s).trans (by norm_num))
      have hGsumm := summable_norm_discMult_shellGaussMult (d := d) isPrime ρ s
        (shellGaussRadius_pos d (by norm_num) (by norm_num) C_r ρ s) hrG4 hf
      have hper := hC_per hp.le hpt (shellQ_pos d ρ s)
        (shellBigRadius_pos d (by norm_num) (by norm_num) C_r ρ s) (hProp1 s).2.2.2.1 N hGsumm
      refine (hper.trans (mul_le_mul_right (hProp3 s f hf).2 _)).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_left ?_ _
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle : (C_per : ℝ) * C_Gp ≤ C_single := by
        dsimp only [C_single]
        linarith [le_max_right (((C_iw_h * C_cp : ℝ≥0) : ℝ) * C_Gp) ((C_per : ℝ) * C_Gp)]
      calc (C_per : ℝ) * (C_Gp * (2 : ℝ) ^ (-c_G * (s : ℝ)))
          = ((C_per : ℝ) * C_Gp) * (2 : ℝ) ^ (-c_G * (s : ℝ)) := by ring
        _ ≤ C_single * (2 : ℝ) ^ (-c_G * (s : ℝ)) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
  -- Step 5: `ℓ^q` endpoint bounds via `majorArc_Lq_endpoints`
  have hGq_unif : ∀ (s : ℕ) (r : ℝ), 0 < r →
      r ≤ (1 / 4) * Real.exp (-C_exp_Gq * ((2 ^ s : ℕ) : ℝ) ^ ρ) →
      ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
        eLpNorm (discMult (shellGaussMult d isPrime ρ s r) g) q Measure.count ≤
          ENNReal.ofReal C_Gq * eLpNorm g q Measure.count := fun s r hr hre g hg ↦
    (hGauss_q s r hr hre g hg).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by
      have h2le : (2 : ℝ) ^ (-c_Gq * (s : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos one_le_two
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc_Gq.le) (Nat.cast_nonneg s))
      nlinarith)) _)
  have hIW_q_aniso : ∀ (N_iw : ℕ), 1 ≤ N_iw → ∀ (R : ℝ), 0 < R →
      R ≤ Real.exp (-(C_exp_iw_q : ℝ) * (N_iw : ℝ) ^ ρ) →
      ∀ (η : Fin d → ℝ), (∀ i, 0 < η i) → (∀ i, 2 * η i ≤ R) →
      ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
        eLpNorm (discMult (multiFreqMult (iwSet d N_iw ρ) (anisoSmoothBump d η)) g)
            q Measure.count ≤ ((C_iw_q * C_sb : ℝ≥0) : ℝ≥0∞) * eLpNorm g q Measure.count := by
    intro N_iw hN R hR hRexp η hη hηR g hg
    exact hIW_q N_iw hN R hR hRexp (continuous_anisoSmoothBump d η).aestronglyMeasurable
      ⟨1, norm_anisoSmoothBump_le_one d η⟩
      (fun ξ hξ ↦ by
        obtain ⟨i, hi⟩ := exists_outside_symmCube hξ
        exact anisoSmoothBump_eq_zero hη ⟨i, by linarith [hηR i]⟩)
      (fun q' hq' F hFc hFi hFh ↦ by
        have ⟨hq'1, hq't⟩ : 1 ≤ q' ∧ q' ≠ ⊤ := by
          rcases Finset.mem_insert.mp hq' with rfl | hq'
          · exact ⟨hq₀_q.le, ne_top_of_le_ne_top hq₁_q hq₀₁_q⟩
          · rw [Finset.mem_singleton.mp hq']; exact ⟨(hq₀_q.trans_le hq₀₁_q).le, hq₁_q⟩
        exact hC_sb hq'1 hq't hη F hFc hFi hFh) hg
  have hIW_q_cp : ∀ (s N : ℕ) (η : Fin d → ℝ), (∀ i, 0 < η i) →
      (∀ i, η i ≤ shellRadius (1 / 16) C_r ρ s) →
      ∀ {h : (Fin d → ℤ) → ℂ}, (Summable fun n : Fin d → ℤ ↦ ‖h n‖) →
        eLpNorm (discMult (multiFreqMult (iwSet d (2 ^ s) ρ)
            (fun β ↦ contPolyMult d (N : ℝ) β * anisoSmoothBump d η β)) h) q Measure.count ≤
          ((C_iw_q * C_cp : ℝ≥0) : ℝ≥0∞) * eLpNorm h q Measure.count := by
    intro s N η hη hηr h hh
    set r := shellRadius (1 / 16) C_r ρ s
    have hr : 0 < r := shellRadius_pos (by norm_num) C_r ρ s
    have hRle := h2r_le_iw s (C_exp_iw_q : ℝ) hCe_iwq
    let m_cp : (Fin d → ℝ) → ℂ := fun β ↦ contPolyMult d (N : ℝ) β * anisoSmoothBump d η β
    have hmb := unitCube_props_of_multiFreq (iwSet d (2 ^ s) ρ) (m := m_cp) (R := 2 * r) (B := 1)
      ((continuous_contPolyMult d _).mul (continuous_anisoSmoothBump d η)).aestronglyMeasurable
      (norm_contPoly_mul_anisoSmoothBump_le_one d _ η)
      (fun β ⟨i, hi⟩ ↦ by
        dsimp only [m_cp]
        rw [anisoSmoothBump_eq_zero hη ⟨i, by linarith [hηr i]⟩, mul_zero])
    obtain ⟨B, hB⟩ := hmb.2
    refine eLpNorm_discMult_le_of_finSupport hq1.le hqt hmb.1 hB (fun g hg ↦ ?_) hh
    exact hIW_q (2 ^ s) (Nat.one_le_pow s 2 (by decide)) (2 * r) (by positivity) hRle (m := m_cp)
      ((continuous_contPolyMult d _).mul (continuous_anisoSmoothBump d η)).aestronglyMeasurable
      ⟨1, norm_contPoly_mul_anisoSmoothBump_le_one d _ η⟩
      (fun β hβ ↦ by
        obtain ⟨i, hi⟩ := exists_outside_symmCube hβ
        dsimp only [m_cp]
        rw [anisoSmoothBump_eq_zero hη ⟨i, by linarith [hηr i]⟩, mul_zero])
      (fun q' hq' F hFc hFi hFh ↦ by
        have ⟨hq'1, hq't⟩ : 1 ≤ q' ∧ q' ≠ ⊤ := by
          rcases Finset.mem_insert.mp hq' with rfl | hq'
          · exact ⟨hq₀_q.le, ne_top_of_le_ne_top hq₁_q hq₀₁_q⟩
          · rw [Finset.mem_singleton.mp hq']; exact ⟨(hq₀_q.trans_le hq₀₁_q).le, hq₁_q⟩
        exact hC_cp hq'1 hq't (N : ℝ) hη F hFc hFi hFh)
      hg
  obtain ⟨hMin_q, hA_q, hB_q, hCrs_q, hCbig_q⟩ :=
    majorArc_Lq_endpoints (M := M) (K_init := K_init) (K₃ := K₃) hd isPrime hρ hC_r_pos
      ((le_max_right K₂ K₃).trans (le_max_right K₁ _)) hq1 hC_avg hCe_Gq hCe_iwq
      hrad h2r_le_exp h2r_le_iw hrG_le_exp hsep_rs (fun s ↦ (hProp1 s).2.2.2.1) hProp4
      hGq_unif hIW_q_aniso hIW_q_cp (fun N hN g ↦ hAvg_bd d N hN hq1.le hqt g)
      (hC_per hq1.le hqt)
  -- Step 6: Interpolate all error bounds into property (6)
  let Mq_min : ℝ := (1 + ((C_iw_q * C_sb : ℝ≥0) : ℝ)) * C_avg + 1
  let Mq_A : ℝ := 2 * ((C_iw_q * C_sb : ℝ≥0) : ℝ) * C_avg + 1
  let Mq_B : ℝ := ((C_iw_q * C_cp : ℝ≥0) : ℝ) * C_Gq + 1
  let Mq_Cbig : ℝ := (C_per : ℝ) * C_Gq + 1
  let c_s : ℝ := min (B_err / (M : ℝ)) (θ * σ_BC)
  have hc_s_pos : 0 < c_s := lt_min (by positivity) (mul_pos hθ0 hσ_BC)
  let C_min_p : ℝ := C_int * C_min_inf ^ θ * Mq_min ^ (1 - θ)
  let C_sh_fac : ℝ := (3 * (2 : ℝ) ^ M) ^ (B_err / (M : ℝ))
  let C_AB_p : ℝ := C_int * C_AB_inf ^ θ * (Mq_A + Mq_B) ^ (1 - θ) * C_sh_fac
  let C_BC_rs_p : ℝ := C_int * C_BC_inf ^ θ * (Mq_B + Mq_B) ^ (1 - θ)
  let C_BC_big_p : ℝ := C_int * C_BC_inf ^ θ * (Mq_B + Mq_Cbig) ^ (1 - θ)
  let C_err : ℝ := max C_min_p (C_AB_p + max C_BC_rs_p C_BC_big_p) + 1
  have hC_err_pos : 0 < C_err := by positivity
  -- Step 7: Package all conclusions
  refine ⟨M, K_init, K_dom, C_K, K_init + K_dom + C_K, ρ, C_r, c_s, c_G, C_err, C_Gp, C_single,
    C_iw_h, q₀, q₁, hM2, hK_init2, hρ, hMρ, hC_r_pos, hc_s_pos, hc_G, hC_err_pos, hC_Gp,
    hC_single_pos, hq₀, hq₀₁, hq₁, hProp1, hProp2, hProp3, hProp4, hProp5, ?_, ?_, ?_⟩
  · intro k N hk hNlo hNhi f hf
    have hN1 : 1 ≤ N := (Nat.one_le_pow k 2 (by decide)).trans hNlo
    have hk1 : K₁ ≤ k := (le_max_left _ _).trans hk
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hmp := unitCube_props_minorArcRem hd isPrime M ρ (k := k) hN1
    have hint := eLpNorm_discMult_interp_of_Linf_Lq hp hpt hq1 hqt
      (M₂ := C_min_inf * (k : ℝ) ^ (-B₀)) (Mq := Mq_min) (by positivity) (by positivity)
      hreg hmp.1 (hmin_inf k N hk1 hNlo hNhi) (hMin_q k N hk hNlo) hf
    refine hint.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    rw [Real.mul_rpow hC_min_inf.le (by positivity), ← Real.rpow_mul hk_pos.le]
    have hkr : (k : ℝ) ^ (-B₀ * θ) ≤ (k : ℝ) ^ (-B_err) :=
      Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith)
    have hle : C_min_p ≤ C_err := by
      dsimp only [C_err]; linarith [le_max_left C_min_p (C_AB_p + max C_BC_rs_p C_BC_big_p)]
    calc C_int * (C_min_inf ^ θ * (k : ℝ) ^ (-B₀ * θ)) * Mq_min ^ (1 - θ)
        = C_min_p * (k : ℝ) ^ (-B₀ * θ) := by dsimp only [C_min_p]; ring
      _ ≤ C_err * (k : ℝ) ^ (-B_err) := mul_le_mul hle hkr (by positivity) hC_err_pos.le
  · intro k s N hk hs hNlo hNhi f hf
    have hk3 : K₃ ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
    have hηr : ∀ j : Fin d, anisoRadius d M k N j ≤ shellRadius (1 / 16) C_r ρ s := fun j ↦
      anisoRadius_le_shellRadius (hrad k s N hk3 hs hNlo j)
    have hsum_le : C_AB_p + C_BC_rs_p ≤ C_err := by
      dsimp only [C_err]
      have h1 : C_AB_p + C_BC_rs_p ≤ C_AB_p + max C_BC_rs_p C_BC_big_p :=
        add_le_add le_rfl (le_max_left _ _)
      linarith [h1.trans (le_max_right C_min_p _)]
    exact majorArc_AC_interp_bound hd hM1 hK_init2 ((le_max_left K₂ K₃).trans (le_max_right K₁ _))
      isPrime hp hpt hq1 hqt hC_r_pos hB_err_pos hC_int hθB₀ hθMd hC_AB_inf hC_BC_inf
      (by positivity) (by positivity) hreg hab_inf hbc_inf hsep_rs hA_q hB_q
      k s N (shellRadius (1 / 16) C_r ρ s) Mq_B hk hs hNlo hNhi
      (shellRadius_pos (by norm_num) C_r ρ s) le_rfl
      (by positivity) hsum_le hηr (hCrs_q s N) f hf
  · intro k s N hk_big hNlo hNhi f hf
    have hk : K_init ≤ k := (hProp1 s).1.trans hk_big
    have hs : s ≤ activeShell M k :=
      (shellStart_le_iff_le_activeShell hM1).mp ((hProp1 s).2.1.trans hk_big)
    have hrbig_le : shellBigRadius d (1 / 16) (1 / 8) C_r ρ s ≤ shellRadius (1 / 16) C_r ρ s := by
      rw [shellBigRadius_apply, shellGaussRadius_apply]
      linarith [min_le_left (shellRadius (1 / 16) C_r ρ s) ((1 / 8 : ℝ) / (shellQ d ρ s : ℝ)),
        shellRadius_pos (r₀ := 1 / 16) (by norm_num) C_r ρ s]
    have hsum_le : C_AB_p + C_BC_big_p ≤ C_err := by
      dsimp only [C_err]
      have h1 : C_AB_p + C_BC_big_p ≤ C_AB_p + max C_BC_rs_p C_BC_big_p :=
        add_le_add le_rfl (le_max_right _ _)
      linarith [h1.trans (le_max_right C_min_p _)]
    exact majorArc_AC_interp_bound hd hM1 hK_init2 ((le_max_left K₂ K₃).trans (le_max_right K₁ _))
      isPrime hp hpt hq1 hqt hC_r_pos hB_err_pos hC_int hθB₀ hθMd hC_AB_inf hC_BC_inf
      (by positivity) (by positivity) hreg hab_inf hbc_inf hsep_rs hA_q hB_q
      k s N (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) Mq_Cbig hk hs hNlo hNhi
      (shellBigRadius_pos d (by norm_num) (by norm_num) C_r ρ s)
      hrbig_le (by positivity) hsum_le (haniso_le_rbig s k N hk_big hNlo) (hCbig_q s N) f hf

end

end MeasureTheory.MajorArcShells
