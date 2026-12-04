module

public import PaperLib.Analysis.SeveralComplexVariables.HartogsLemma

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Laurent.Basic
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Multivariate Hartogs's Lemma and Separate Analyticity

Extends the one-dimensional area-average deficit bound and Hartogs's lemma to polydiscs in
`Fin d → ℂ` and arbitrary finite-dimensional complex normed spaces `E` via Tonelli's theorem, proves
the Hartogs–Terada separate analyticity extension theorem on products `E₁ × E₂` of
finite-dimensional complex normed spaces, and constructs explicit sharpness counterexamples for
empty subdomains and disconnected bases.

## Main declarations

* `Complex.lintegral_pi_ball_logModulusDeficit_le`: polydisc area-average submean inequality for
  the nonnegative logarithmic modulus deficit on `Fin d → ℂ`.
* `Complex.eventually_forall_norm_le_of_limsup_norm_le_of_finiteDimensional`: **multivariate
  Hartogs's lemma** on any finite-dimensional complex normed space `E`.
* `Complex.differentiableOn_prod_of_differentiableOn_open_and_slice`,
  `Complex.differentiableOn_prod_of_differentiableOn_open_and_slice_right`: **Hartogs–Terada
  separate analyticity extension** from an open subdomain `U₁' ×ˢ U₂` (resp. `U₁ ×ˢ U₂'`) and
  slice holomorphy on preconnected `U₁` (resp. `U₂`) to joint holomorphy on `U₁ ×ˢ U₂`.
* `Complex.not_differentiableOn_prod_of_empty_subdomain`,
  `Complex.not_differentiableOn_prod_of_not_isPreconnected`: explicit sharpness counterexamples
  showing that neither nonemptiness of `U₁'` nor preconnectedness of `U₁` can be dropped.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace Complex

/-! ### Polydisc area-average deficit bound and multivariate Hartogs's lemma -/

section MultivariateHartogs

private lemma continuous_const_sub_ereal (c : ℝ) :
    Continuous (fun x : EReal ↦ (c : EReal) - x) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  have hadd : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) ((c : EReal), -x) :=
    EReal.continuousAt_add (.inl (EReal.coe_ne_top c)) (.inl (EReal.coe_ne_bot c))
  have hcomp : ContinuousAt (fun y : EReal ↦ ((c : EReal), -y)) x :=
    continuousAt_const.prodMk continuous_neg.continuousAt
  simpa only [sub_eq_add_neg, Function.comp_def] using
    ContinuousAt.comp (f := fun y : EReal ↦ ((c : EReal), -y)) hadd hcomp

private lemma measurable_indicator_deficit {V : Type*} [TopologicalSpace V] [MeasurableSpace V]
    [OpensMeasurableSpace V] {U s : Set V} {g : V → ℂ} (B : ℝ)
    (hs : MeasurableSet s) (hsU : s ⊆ U) (hg : ContinuousOn g U) :
    Measurable (s.indicator fun w ↦
      (((Real.log B : ℝ) : EReal) - ENNReal.log (ENNReal.ofReal ‖g w‖)).toENNReal) := by
  classical
  let g_ext : V → ℂ := s.indicator g
  have hg_ext_meas : Measurable g_ext :=
    (hg.mono hsU).measurable_piecewise continuous_zero.continuousOn hs
  have hF_eq :
      s.indicator (fun w ↦
        (((Real.log B : ℝ) : EReal) - ENNReal.log (ENNReal.ofReal ‖g w‖)).toENNReal) =
      s.indicator (fun w ↦
        (((Real.log B : ℝ) : EReal) - ENNReal.log (ENNReal.ofReal ‖g_ext w‖)).toENNReal) := by
    ext w
    by_cases hw : w ∈ s <;> simp [g_ext, hw]
  rw [hF_eq]
  refine Measurable.indicator ?_ hs
  exact EReal.continuous_toENNReal.measurable.comp
    ((continuous_const_sub_ereal (Real.log B)).measurable.comp
      (ENNReal.continuous_log.measurable.comp
        (ENNReal.continuous_ofReal.measurable.comp hg_ext_meas.norm)))

private lemma differentiable_finCons_left {d : ℕ} (ζ : ℂ) :
    Differentiable ℂ (fun w' : Fin d → ℂ ↦ (Fin.cons ζ w' : Fin (d + 1) → ℂ)) :=
  differentiable_pi.2 fun i ↦
    Fin.cases (by simp) (fun j ↦ by simpa using differentiable_apply j) i

private lemma differentiable_finCons_right {d : ℕ} (w' : Fin d → ℂ) :
    Differentiable ℂ (fun ζ : ℂ ↦ (Fin.cons ζ w' : Fin (d + 1) → ℂ)) :=
  differentiable_pi.2 fun i ↦
    Fin.cases (by simp) (fun j ↦ by simp) i

/-- **Polydisc area-average submean inequality for the logarithmic modulus deficit.** If
`g : (Fin d → ℂ) → ℂ` is holomorphic on an open set `U` containing `closedBall z R` (`0 < R`) and
satisfies `‖g w‖ ≤ B` on `ball z R`, then the Lebesgue integral of
`(((Real.log B : ℝ) : EReal) - ENNReal.log (ENNReal.ofReal ‖g w‖)).toENNReal` over `ball z R` is
at most `(ENNReal.ofReal (Real.pi * R ^ 2)) ^ d` times its value at `z`. -/
theorem lintegral_pi_ball_logModulusDeficit_le {d : ℕ} {g : (Fin d → ℂ) → ℂ}
    {U : Set (Fin d → ℂ)} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    {z : Fin d → ℂ} {R B : ℝ} (hR : 0 < R) (hsub : closedBall z R ⊆ U)
    (hbdd : ∀ w ∈ ball z R, ‖g w‖ ≤ B) :
    (∫⁻ w in ball z R,
        (((Real.log B : ℝ) : EReal) - ENNReal.log (ENNReal.ofReal ‖g w‖)).toENNReal) ≤
      ENNReal.ofReal (Real.pi * R ^ 2) ^ d *
        (((Real.log B : ℝ) : EReal) - ENNReal.log (ENNReal.ofReal ‖g z‖)).toENNReal := by
  induction d with
  | zero =>
    let F : (Fin 0 → ℂ) → ℝ≥0∞ := fun w ↦
      (((Real.log B : ℝ) : EReal) - ENNReal.log (ENNReal.ofReal ‖g w‖)).toENNReal
    have hF_meas : Measurable ((ball z R).indicator F) :=
      measurable_indicator_deficit B measurableSet_ball (ball_subset_closedBall.trans hsub)
        hg.continuousOn
    rw [← lintegral_indicator measurableSet_ball, Measure.volume_pi_eq_dirac z,
      lintegral_dirac' _ hF_meas, indicator_of_mem (mem_ball_self hR), pow_zero, one_mul]
  | succ d ih =>
    let F : (Fin (d + 1) → ℂ) → ℝ≥0∞ := fun w ↦
      (((Real.log B : ℝ) : EReal) - ENNReal.log (ENNReal.ofReal ‖g w‖)).toENNReal
    have hF_meas : Measurable ((ball z R).indicator F) :=
      measurable_indicator_deficit B measurableSet_ball (ball_subset_closedBall.trans hsub)
        hg.continuousOn
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0
    have he_symm_eq : ∀ p : ℂ × (Fin d → ℂ), e.symm p = Fin.cons p.1 p.2 := by
      intro p
      ext i
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hmem_ball : ∀ p : ℂ × (Fin d → ℂ),
        Fin.cons p.1 p.2 ∈ ball z R ↔ p.1 ∈ ball (z 0) R ∧ p.2 ∈ ball (Fin.tail z) R := by
      intro p
      rw [ball_pi z hR, ball_pi (Fin.tail z) hR, mem_univ_pi, mem_univ_pi, Fin.forall_fin_succ]
      simp [Fin.tail]
    have hmem_closedBall : ∀ p : ℂ × (Fin d → ℂ),
        Fin.cons p.1 p.2 ∈ closedBall z R ↔
          p.1 ∈ closedBall (z 0) R ∧ p.2 ∈ closedBall (Fin.tail z) R := by
      intro p
      rw [closedBall_pi z hR.le, closedBall_pi (Fin.tail z) hR.le, mem_univ_pi, mem_univ_pi,
        Fin.forall_fin_succ]
      simp [Fin.tail]
    have he_mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0).symm
    have hsplit : (∫⁻ w in ball z R, F w) =
        ∫⁻ ζ in ball (z 0) R, ∫⁻ w' in ball (Fin.tail z) R, F (Fin.cons ζ w') := by
      rw [← lintegral_indicator measurableSet_ball,
        ← he_mp.lintegral_comp_emb e.symm.measurableEmbedding]
      have hind_eq : (fun p : ℂ × (Fin d → ℂ) ↦ (ball z R).indicator F (e.symm p)) =
          (ball (z 0) R ×ˢ ball (Fin.tail z) R).indicator (fun p ↦ F (Fin.cons p.1 p.2)) := by
        ext p
        rw [he_symm_eq p]
        by_cases hp : p ∈ ball (z 0) R ×ˢ ball (Fin.tail z) R
        · rw [indicator_of_mem hp, indicator_of_mem ((hmem_ball p).2 hp)]
        · rw [indicator_of_notMem hp, indicator_of_notMem (mt (hmem_ball p).1 hp)]
      have hmeas_prod : Measurable
          ((ball (z 0) R ×ˢ ball (Fin.tail z) R).indicator (fun p ↦ F (Fin.cons p.1 p.2))) := by
        rw [← hind_eq]
        exact hF_meas.comp e.symm.measurable
      rw [hind_eq, Measure.volume_eq_prod, lintegral_prod _ hmeas_prod.aemeasurable]
      symm
      rw [← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun ζ ↦ ?_
      by_cases hζ : ζ ∈ ball (z 0) R
      · rw [indicator_of_mem hζ, ← lintegral_indicator measurableSet_ball]
        refine lintegral_congr fun w' ↦ ?_
        by_cases hw' : w' ∈ ball (Fin.tail z) R <;> simp [hζ, hw']
      · rw [indicator_of_notMem hζ]
        simp [hζ]
    have hslice_le : ∀ ζ ∈ ball (z 0) R,
        (∫⁻ w' in ball (Fin.tail z) R, F (Fin.cons ζ w')) ≤
          ENNReal.ofReal (Real.pi * R ^ 2) ^ d * F (Fin.cons ζ (Fin.tail z)) := by
      intro ζ hζ
      let φ : (Fin d → ℂ) → (Fin (d + 1) → ℂ) := fun w' ↦ Fin.cons ζ w'
      have hφ_diff : Differentiable ℂ φ := differentiable_finCons_left ζ
      have hU' : IsOpen (φ ⁻¹' U) := hU.preimage hφ_diff.continuous
      have hg' : DifferentiableOn ℂ (g ∘ φ) (φ ⁻¹' U) :=
        hg.comp hφ_diff.differentiableOn (mapsTo_preimage φ U)
      have hsub' : closedBall (Fin.tail z) R ⊆ φ ⁻¹' U := fun w' hw' ↦
        hsub ((hmem_closedBall (ζ, w')).2 ⟨ball_subset_closedBall hζ, hw'⟩)
      have hbdd' : ∀ w' ∈ ball (Fin.tail z) R, ‖(g ∘ φ) w'‖ ≤ B := fun w' hw' ↦
        hbdd _ ((hmem_ball (ζ, w')).2 ⟨hζ, hw'⟩)
      exact ih hU' hg' hsub' hbdd'
    have houter : (∫⁻ ζ in ball (z 0) R, F (Fin.cons ζ (Fin.tail z))) ≤
        ENNReal.ofReal (Real.pi * R ^ 2) * F z := by
      let ψ : ℂ → (Fin (d + 1) → ℂ) := fun ζ ↦ Fin.cons ζ (Fin.tail z)
      have hψ_diff : Differentiable ℂ ψ := differentiable_finCons_right (Fin.tail z)
      have hU' : IsOpen (ψ ⁻¹' U) := hU.preimage hψ_diff.continuous
      have hg' : DifferentiableOn ℂ (g ∘ ψ) (ψ ⁻¹' U) :=
        hg.comp hψ_diff.differentiableOn (mapsTo_preimage ψ U)
      have hsub' : closedBall (z 0) R ⊆ ψ ⁻¹' U := fun ζ hζ ↦
        hsub ((hmem_closedBall (ζ, Fin.tail z)).2 ⟨hζ, mem_closedBall_self hR.le⟩)
      have hbdd' : ∀ ζ ∈ ball (z 0) R, ‖(g ∘ ψ) ζ‖ ≤ B := fun ζ hζ ↦
        hbdd _ ((hmem_ball (ζ, Fin.tail z)).2 ⟨hζ, mem_ball_self hR⟩)
      have h1d := lintegral_ball_logModulusDeficit_le hU' hg' hR hsub' hbdd'
      have hz_eq : ψ (z 0) = z := Fin.cons_self_tail z
      simpa only [F, logModulusDeficit_def, Function.comp_apply, ψ, hz_eq] using h1d
    calc (∫⁻ w in ball z R, F w)
        = ∫⁻ ζ in ball (z 0) R, ∫⁻ w' in ball (Fin.tail z) R, F (Fin.cons ζ w') := hsplit
      _ ≤ ∫⁻ ζ in ball (z 0) R,
            ENNReal.ofReal (Real.pi * R ^ 2) ^ d * F (Fin.cons ζ (Fin.tail z)) :=
          setLIntegral_mono' measurableSet_ball hslice_le
      _ = ENNReal.ofReal (Real.pi * R ^ 2) ^ d *
            ∫⁻ ζ in ball (z 0) R, F (Fin.cons ζ (Fin.tail z)) :=
          lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal (Real.pi * R ^ 2) ^ d * (ENNReal.ofReal (Real.pi * R ^ 2) * F z) :=
          mul_le_mul_right houter _
      _ = ENNReal.ofReal (Real.pi * R ^ 2) ^ (d + 1) * F z := by
          rw [pow_succ _ d, mul_assoc]

private lemma exists_delta_for_hartogs_pi (d : ℕ) {R A B : ℝ} (hR : 0 < R) (hAB : A < B) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * δ < R ∧ A < ((R - 2 * δ) / (R - δ)) ^ (2 * d) * B := by
  by_cases hB : B ≤ 0
  · refine ⟨R / 4, by positivity, by linarith, ?_⟩
    have hq : (R - 2 * (R / 4)) / (R - R / 4) = 2 / 3 := by
      field_simp [hR.ne']
      ring
    rw [hq]
    have hpow_le : ((2 : ℝ) / 3) ^ (2 * d) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    nlinarith
  · push Not at hB
    have htend :
        Tendsto (fun δ : ℝ ↦ ((R - 2 * δ) / (R - δ)) ^ (2 * d) * B) (𝓝[>] 0) (𝓝 B) := by
      have hcont : ContinuousAt (fun δ : ℝ ↦ ((R - 2 * δ) / (R - δ)) ^ (2 * d) * B) 0 := by
        have hne : R - (0 : ℝ) ≠ 0 := by simpa using hR.ne'
        fun_prop (disch := assumption)
      have hval : ((R - 2 * (0 : ℝ)) / (R - 0)) ^ (2 * d) * B = B := by
        simp [hR.ne']
      have ht := (hcont.continuousWithinAt (s := Ioi 0)).tendsto
      rwa [hval] at ht
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        0 < δ ∧ 2 * δ < R ∧ A < ((R - 2 * δ) / (R - δ)) ^ (2 * d) * B := by
      have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (0 : ℝ) < δ := self_mem_nhdsWithin
      have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 2 * δ < R := by
        have hc : ContinuousAt (fun δ : ℝ ↦ 2 * δ) 0 := by fun_prop
        exact hc.continuousWithinAt.tendsto.eventually (gt_mem_nhds (by simpa using hR))
      exact h1.and (h2.and (htend.eventually (lt_mem_nhds hAB)))
    exact hev.exists

private lemma volume_pi_ball_complex {d : ℕ} (z : Fin d → ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    volume (ball z ρ) = ENNReal.ofReal (Real.pi * ρ ^ 2) ^ d := by
  rw [volume_pi_ball z hρ]
  simp only [Complex.volume_ball, Finset.prod_const, Finset.card_fin]
  rw [ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hρ.le,
    ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal, mul_comm]

private lemma norm_le_of_threshold_lt_scaled_deficit_pt {w : ℂ} {M c A : ℝ} {n : ℕ}
    (hn_pos : 0 < n) (hc : 0 < c) (hA : 0 < A) (hw : ‖w‖ ≤ M ^ n)
    (hlt : ENNReal.ofReal (A * (Real.log M - Real.log c)) <
      ENNReal.ofReal A * (ENNReal.ofReal (n : ℝ)⁻¹ *
        (((Real.log (M ^ n) : ℝ) : EReal) - ENNReal.log (ENNReal.ofReal ‖w‖)).toENNReal)) :
    ‖w‖ ≤ c ^ n := by
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
  rw [ENNReal.ofReal_mul hA.le] at hlt
  have hlt_def : ENNReal.ofReal (Real.log M - Real.log c) <
      ENNReal.ofReal (n : ℝ)⁻¹ *
        (((Real.log (M ^ n) : ℝ) : EReal) - ENNReal.log (ENNReal.ofReal ‖w‖)).toENNReal :=
    (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 hA).ne' ENNReal.ofReal_ne_top).1 hlt
  have hdef_n : ENNReal.ofReal (Real.log (M ^ n) - Real.log (c ^ n)) ≤
      logModulusDeficit (fun _ : ℂ ↦ w) (M ^ n) 0 := by
    have hmul := mul_le_mul_right hlt_def.le (ENNReal.ofReal (n : ℝ))
    have hrhs : ENNReal.ofReal (n : ℝ) *
        (ENNReal.ofReal (n : ℝ)⁻¹ *
          (((Real.log (M ^ n) : ℝ) : EReal) - ENNReal.log (ENNReal.ofReal ‖w‖)).toENNReal) =
        logModulusDeficit (fun _ : ℂ ↦ w) (M ^ n) 0 := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hn_real_pos.le,
        mul_inv_cancel₀ hn_real_pos.ne', ENNReal.ofReal_one, one_mul, logModulusDeficit_def]
    have hlhs : ENNReal.ofReal (n : ℝ) * ENNReal.ofReal (Real.log M - Real.log c) =
        ENNReal.ofReal (Real.log (M ^ n) - Real.log (c ^ n)) := by
      rw [← ENNReal.ofReal_mul hn_real_pos.le, Real.log_pow, Real.log_pow]
      ring_nf
    exact hlhs ▸ hrhs ▸ hmul
  exact norm_le_of_ofReal_sub_le_logModulusDeficit (g := fun _ : ℂ ↦ w) (z := 0)
    (pow_pos hc n) hw hdef_n

private lemma local_eventually_forall_norm_le_ball_pi {d : ℕ} {U : Set (Fin d → ℂ)}
    (hU : IsOpen U) {f : ℕ → (Fin d → ℂ) → ℂ} (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    {M r : ℝ} (hM : 0 < M) (hr : 0 ≤ r)
    (hbdd : ∀ᶠ n in atTop, ∀ z ∈ U, ‖f n z‖ ≤ M ^ n)
    (hpt : ∀ z ∈ U, ∀ η > 0, ∀ᶠ n in atTop, ‖f n z‖ ≤ (r + η) ^ n)
    {z₀ : Fin d → ℂ} (hz₀ : z₀ ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ball z₀ δ ⊆ U ∧ ∀ᶠ n in atTop, ∀ z ∈ ball z₀ δ, ‖f n z‖ ≤ (r + ε) ^ n := by
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz₀)
  by_cases hMr : M ≤ r + ε
  · refine ⟨R, hR, ball_subset_closedBall.trans hRU, ?_⟩
    filter_upwards [hbdd] with n hn z hz
    exact (hn z (ball_subset_closedBall.trans hRU hz)).trans
      (pow_le_pow_left₀ hM.le hMr n)
  push Not at hMr
  have hrε4_pos : 0 < r + ε / 4 := by linarith
  have hlog_strict : Real.log M - Real.log (r + ε / 2) < Real.log M - Real.log (r + ε / 4) := by
    linarith [Real.log_lt_log hrε4_pos (by linarith : r + ε / 4 < r + ε / 2)]
  obtain ⟨δ, hδ_pos, h2δR, hδ_ineq⟩ := exists_delta_for_hartogs_pi d hR hlog_strict
  have hδU : ball z₀ δ ⊆ U :=
    (ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hRU)
  refine ⟨δ, hδ_pos, hδU, ?_⟩
  let B_in : Set (Fin d → ℂ) := ball z₀ (R - 2 * δ)
  have hR2δ_pos : 0 < R - 2 * δ := by linarith
  have hRδ_pos : 0 < R - δ := by linarith
  have hB_in_U : B_in ⊆ U :=
    (ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hRU)
  let defic : ℕ → (Fin d → ℂ) → ℝ≥0∞ := fun n w ↦
    (((Real.log (M ^ n) : ℝ) : EReal) - ENNReal.log (ENNReal.ofReal ‖f n w‖)).toENNReal
  let u : ℕ → (Fin d → ℂ) → ℝ≥0∞ := fun n w ↦
    B_in.indicator (fun w ↦ if n = 0 then 0 else ENNReal.ofReal (n : ℝ)⁻¹ * defic n w) w
  have hu_meas : ∀ n, Measurable (u n) := fun n ↦ by
    by_cases hn0 : n = 0
    · simp [u, hn0]
    · have heq : u n = fun w ↦ ENNReal.ofReal (n : ℝ)⁻¹ * B_in.indicator (defic n) w := by
        ext w
        by_cases hw : w ∈ B_in <;> simp [u, hn0, hw]
      rw [heq]
      exact measurable_const.mul
        (measurable_indicator_deficit (M ^ n) measurableSet_ball hB_in_U (hf n).continuousOn)
  have hliminf_pt : ∀ w, B_in.indicator
      (fun _ ↦ ENNReal.ofReal (Real.log M - Real.log (r + ε / 4))) w ≤
      liminf (fun n ↦ u n w) atTop := by
    intro w
    by_cases hw : w ∈ B_in
    · rw [indicator_of_mem hw]
      refine le_liminf_of_le (f := atTop) (u := fun n ↦ u n w) (h := ?_)
      filter_upwards [eventually_gt_atTop 0, hpt w (hB_in_U hw) (ε / 4) (by positivity)]
        with n hn_pos hfn
      simp only [u, indicator_of_mem hw, hn_pos.ne', ↓reduceIte]
      have hdef_le := ofReal_sub_le_logModulusDeficit (g := fun _ : ℂ ↦ f n w)
        (B := M ^ n) (C := (r + ε / 4) ^ n) (z := 0) hfn
      rw [logModulusDeficit_def] at hdef_le
      have hmul := mul_le_mul_right hdef_le (ENNReal.ofReal (n : ℝ)⁻¹)
      have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
      have hlhs : ENNReal.ofReal (n : ℝ)⁻¹ *
          ENNReal.ofReal (Real.log (M ^ n) - Real.log ((r + ε / 4) ^ n)) =
          ENNReal.ofReal (Real.log M - Real.log (r + ε / 4)) := by
        rw [Real.log_pow, Real.log_pow, ← ENNReal.ofReal_mul (inv_nonneg.2 hn_real_pos.le)]
        congr 1
        field_simp [hn_real_pos.ne']
      exact hlhs ▸ hmul
    · simp [hw]
  have hfatou : ENNReal.ofReal ((Real.pi * (R - 2 * δ) ^ 2) ^ d) *
      ENNReal.ofReal (Real.log M - Real.log (r + ε / 4)) ≤
      liminf (fun n ↦ ∫⁻ w, u n w) atTop := by
    calc ENNReal.ofReal ((Real.pi * (R - 2 * δ) ^ 2) ^ d) *
            ENNReal.ofReal (Real.log M - Real.log (r + ε / 4))
        = ENNReal.ofReal (Real.log M - Real.log (r + ε / 4)) * volume B_in := by
          rw [volume_pi_ball_complex z₀ hR2δ_pos, ENNReal.ofReal_pow (by positivity), mul_comm]
      _ = ∫⁻ w, B_in.indicator
            (fun _ ↦ ENNReal.ofReal (Real.log M - Real.log (r + ε / 4))) w :=
          (lintegral_indicator_const measurableSet_ball _).symm
      _ ≤ ∫⁻ w, liminf (fun n ↦ u n w) atTop := lintegral_mono hliminf_pt
      _ ≤ liminf (fun n ↦ ∫⁻ w, u n w) atTop := lintegral_liminf_le hu_meas
  let A : ℝ := (Real.pi * (R - δ) ^ 2) ^ d
  have hA_pos : 0 < A := by positivity
  let threshold : ℝ := A * (Real.log M - Real.log (r + ε / 2))
  have hthresh_lt : ENNReal.ofReal threshold <
      ENNReal.ofReal ((Real.pi * (R - 2 * δ) ^ 2) ^ d) *
        ENNReal.ofReal (Real.log M - Real.log (r + ε / 4)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ?_).2 ?_
    · refine mul_nonneg (by positivity) ?_
      linarith [Real.log_lt_log (by linarith : 0 < r + ε / 2) (by linarith : r + ε / 2 < M)]
    · dsimp only [threshold, A]
      have hrel : (Real.pi * (R - 2 * δ) ^ 2) ^ d * (Real.log M - Real.log (r + ε / 4)) =
          (Real.pi * (R - δ) ^ 2) ^ d *
            (((R - 2 * δ) / (R - δ)) ^ (2 * d) * (Real.log M - Real.log (r + ε / 4))) := by
        have hbase : Real.pi * (R - 2 * δ) ^ 2 =
            (Real.pi * (R - δ) ^ 2) * ((R - 2 * δ) / (R - δ)) ^ 2 := by
          field_simp [hRδ_pos.ne']
        rw [hbase, mul_pow, pow_mul ((R - 2 * δ) / (R - δ)) 2 d, mul_assoc]
      rw [hrel]
      exact mul_lt_mul_of_pos_left hδ_ineq hA_pos
  have hev_int : ∀ᶠ n in atTop, ENNReal.ofReal threshold < ∫⁻ w, u n w :=
    eventually_lt_of_lt_liminf (hthresh_lt.trans_le hfatou)
  filter_upwards [eventually_gt_atTop 0, hbdd, hev_int] with n hn_pos hn_bdd hn_int z hz
  have hz_in : B_in ⊆ ball z (R - δ) := by
    intro w hw
    rw [mem_ball] at hw hz ⊢
    calc dist w z ≤ dist w z₀ + dist z₀ z := dist_triangle w z₀ z
      _ = dist w z₀ + dist z z₀ := by rw [dist_comm z₀ z]
      _ < (R - 2 * δ) + δ := add_lt_add hw hz
      _ = R - δ := by ring
  have hz_cl : closedBall z (R - δ) ⊆ U :=
    (closedBall_subset_closedBall' (by linarith [mem_ball.1 hz])).trans hRU
  have harea := lintegral_pi_ball_logModulusDeficit_le hU (hf n) hRδ_pos hz_cl
    fun w hw ↦ hn_bdd w (hz_cl (ball_subset_closedBall hw))
  have hA_eq : ENNReal.ofReal (Real.pi * (R - δ) ^ 2) ^ d = ENNReal.ofReal A :=
    (ENNReal.ofReal_pow (by positivity) d).symm
  have hu_le : ∫⁻ w, u n w ≤
      ENNReal.ofReal A * (ENNReal.ofReal (n : ℝ)⁻¹ * defic n z) := by
    calc ∫⁻ w, u n w
        = ∫⁻ w in B_in, ENNReal.ofReal (n : ℝ)⁻¹ * defic n w := by
          dsimp only [u]
          simp only [hn_pos.ne', ↓reduceIte]
          exact lintegral_indicator measurableSet_ball _
      _ = ENNReal.ofReal (n : ℝ)⁻¹ * ∫⁻ w in B_in, defic n w :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (n : ℝ)⁻¹ * ∫⁻ w in ball z (R - δ), defic n w :=
          mul_le_mul_right (lintegral_mono_set hz_in) _
      _ ≤ ENNReal.ofReal (n : ℝ)⁻¹ *
            (ENNReal.ofReal (Real.pi * (R - δ) ^ 2) ^ d * defic n z) :=
          mul_le_mul_right harea _
      _ = ENNReal.ofReal A * (ENNReal.ofReal (n : ℝ)⁻¹ * defic n z) := by
          rw [hA_eq]; ring
  have hnorm_half : ‖f n z‖ ≤ (r + ε / 2) ^ n :=
    norm_le_of_threshold_lt_scaled_deficit_pt hn_pos (by linarith) hA_pos
      (hn_bdd z (hδU hz)) (hn_int.trans_le hu_le)
  exact hnorm_half.trans (pow_le_pow_left₀ (by linarith) (by linarith) n)

private lemma eventually_forall_norm_le_of_limsup_norm_le_pi {d : ℕ} {U K : Set (Fin d → ℂ)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {f : ℕ → (Fin d → ℂ) → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) U) {M r ε : ℝ} (hM : 0 < M) (hr : 0 ≤ r) (hε : 0 < ε)
    (hBound : ∀ᶠ n in atTop, ∀ z ∈ U, ‖f n z‖ ≤ M ^ n)
    (hLimsup : ∀ z ∈ U, ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ‖f n z‖ ≤ (r + η) ^ n) :
    ∀ᶠ n in atTop, ∀ z ∈ K, ‖f n z‖ ≤ (r + ε) ^ n := by
  have hloc : ∀ z ∈ K, ∃ δ > 0, ball z δ ⊆ U ∧
      ∀ᶠ n in atTop, ∀ w ∈ ball z δ, ‖f n w‖ ≤ (r + ε) ^ n :=
    fun z hz ↦ local_eventually_forall_norm_le_ball_pi hU hf hM hr hBound hLimsup (hKU hz) hε
  choose! δ hδ_pos _ hδ_ev using hloc
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover (fun z ↦ ball z (δ z))
    fun z hz ↦ ball_mem_nhds z (hδ_pos z hz)
  have hall : ∀ᶠ n in atTop, ∀ z ∈ t, ∀ w ∈ ball z (δ z), ‖f n w‖ ≤ (r + ε) ^ n :=
    (eventually_all_finset t).2 fun z hz ↦ hδ_ev z (htK z hz)
  filter_upwards [hall] with n hn w hw
  obtain ⟨z, hzt, hwz⟩ := mem_iUnion₂.1 (hcover hw)
  exact hn z hzt w hwz

/-- **Multivariate Hartogs's lemma.** Let `E` be a finite-dimensional complex normed space, let
`U ⊆ E` be open, let `K ⊆ U` be compact, and let `f : ℕ → E → ℂ` be a sequence of functions
holomorphic on `U`. Suppose `M > 0` and `r ≥ 0` satisfy `‖f n z‖ ≤ M ^ n` uniformly on `U`
eventually in `n`, and for each `z ∈ U` and `η > 0`, `‖f n z‖ ≤ (r + η) ^ n` eventually in `n`.
Then for every `ε > 0`, `‖f n z‖ ≤ (r + ε) ^ n` holds simultaneously for all `z ∈ K` eventually
in `n`. -/
theorem eventually_forall_norm_le_of_limsup_norm_le_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : ℕ → E → ℂ} (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    {M r ε : ℝ} (hM : 0 < M) (hr : 0 ≤ r) (hε : 0 < ε)
    (hBound : ∀ᶠ n in atTop, ∀ z ∈ U, ‖f n z‖ ≤ M ^ n)
    (hLimsup : ∀ z ∈ U, ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ‖f n z‖ ≤ (r + η) ^ n) :
    ∀ᶠ n in atTop, ∀ z ∈ K, ‖f n z‖ ≤ (r + ε) ^ n := by
  let e := (Module.finBasis ℂ E).equivFunL
  let U' : Set (Fin (Module.finrank ℂ E) → ℂ) := e.symm ⁻¹' U
  let K' : Set (Fin (Module.finrank ℂ E) → ℂ) := e '' K
  have hU' : IsOpen U' := hU.preimage e.symm.continuous
  have hK' : IsCompact K' := hK.image e.continuous
  have hK'U' : K' ⊆ U' := by
    rintro _ ⟨z, hz, rfl⟩
    change e.symm (e z) ∈ U
    simpa only [e.symm_apply_apply] using hKU hz
  have hf' : ∀ n, DifferentiableOn ℂ (fun w ↦ f n (e.symm w)) U' := fun n ↦
    (hf n).comp e.symm.differentiableOn (mapsTo_preimage e.symm U)
  have hBound' : ∀ᶠ n in atTop, ∀ w ∈ U', ‖f n (e.symm w)‖ ≤ M ^ n := by
    filter_upwards [hBound] with n hn w hw
    exact hn (e.symm w) hw
  have hLimsup' : ∀ w ∈ U', ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ‖f n (e.symm w)‖ ≤ (r + η) ^ n :=
    fun w hw η hη ↦ hLimsup (e.symm w) hw η hη
  have hpi := eventually_forall_norm_le_of_limsup_norm_le_pi hU' hK' hK'U' hf'
    hM hr hε hBound' hLimsup'
  filter_upwards [hpi] with n hn z hz
  simpa only [e.symm_apply_apply] using hn (e z) (mem_image_of_mem e hz)

end MultivariateHartogs

/-! ### Hartogs–Terada separate analyticity extension -/

section HartogsSeparate

private lemma norm_smul_lt_of_mem_ball {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    {v : E₁} {τ : ℂ} {ρ₁ R : ℝ} (hρ₁ : 0 < ρ₁) (hv : v ∈ ball (0 : E₁) ρ₁)
    (hτ : τ ∈ ball (0 : ℂ) (R / ρ₁)) :
    ‖τ • v‖ < R := by
  have hv_norm : ‖v‖ < ρ₁ := mem_ball_zero_iff.1 hv
  have hτ_norm : ‖τ‖ < R / ρ₁ := mem_ball_zero_iff.1 hτ
  have hR : 0 < R := by
    have hRρ : 0 < R / ρ₁ := (norm_nonneg τ).trans_lt hτ_norm
    exact (div_pos_iff_of_pos_right hρ₁).1 hRρ
  rw [norm_smul]
  by_cases hτ0 : ‖τ‖ = 0
  · simp [hτ0, hR]
  · have hτ_pos : 0 < ‖τ‖ := lt_of_le_of_ne (norm_nonneg τ) (Ne.symm hτ0)
    calc ‖τ‖ * ‖v‖ < ‖τ‖ * ρ₁ := mul_lt_mul_of_pos_left hv_norm hτ_pos
      _ < (R / ρ₁) * ρ₁ := mul_lt_mul_of_pos_right hτ_norm hρ₁
      _ = R := div_mul_cancel₀ R hρ₁.ne'

private lemma eventually_norm_radialCoeff_le_of_slice {E₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] {U₁ : Set E₁} {p₀ v : E₁} {r₁ ρ₁ R σ : ℝ}
    (hr₁ : 0 < r₁) (hr₁σ : r₁ < σ) (hσ_lt : σ < R / ρ₁) (hρ₁ : 0 < ρ₁)
    (hballU₁ : ball p₀ R ⊆ U₁) (hv : v ∈ ball (0 : E₁) ρ₁)
    {g : E₁ → ℂ} (hg : DifferentiableOn ℂ g U₁) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop,
      ‖TauCeti.circleLaurentCoeff (fun τ ↦ g (p₀ + τ • v)) 0 r₁ k‖ ≤ (σ⁻¹ + η) ^ k := by
  have hσ_pos : 0 < σ := hr₁.trans hr₁σ
  let h : ℂ → ℂ := fun τ ↦ g (p₀ + τ • v)
  have hmap_ball : ∀ τ ∈ closedBall (0 : ℂ) σ, p₀ + τ • v ∈ ball p₀ R := by
    intro τ hτ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hτ_in : τ ∈ ball (0 : ℂ) (R / ρ₁) := by
      rw [mem_ball_zero_iff]
      exact (mem_closedBall_zero_iff.1 hτ).trans_lt hσ_lt
    exact norm_smul_lt_of_mem_ball hρ₁ hv hτ_in
  have hmap_diff : Differentiable ℂ (fun τ : ℂ ↦ p₀ + τ • v) :=
    (differentiable_const p₀).add (differentiable_id.smul_const v)
  have hh_diff_on : DifferentiableOn ℂ h (ball (0 : ℂ) (R / ρ₁)) :=
    hg.comp hmap_diff.differentiableOn fun τ hτ ↦ by
      refine hballU₁ ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact norm_smul_lt_of_mem_ball hρ₁ hv hτ
  have hh_cl : DifferentiableOn ℂ h (closedBall (0 : ℂ) σ) :=
    hh_diff_on.mono (closedBall_subset_ball hσ_lt)
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) σ).exists_bound_of_continuousOn
    (hh_cl.continuousOn.mono sphere_subset_closedBall)
  let B' : ℝ := max B 1
  have hratio_lt1 : σ⁻¹ / (σ⁻¹ + η) < 1 :=
    (div_lt_one (by positivity)).2 (lt_add_of_pos_right σ⁻¹ hη)
  have hpow_ev : ∀ᶠ k : ℕ in atTop, B' * (σ⁻¹ / (σ⁻¹ + η)) ^ k ≤ 1 := by
    have ht0 : Tendsto (fun k : ℕ ↦ B' * (σ⁻¹ / (σ⁻¹ + η)) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt1).const_mul B'
    exact (tendsto_order.1 ht0).2 1 zero_lt_one |>.mono fun _ h ↦ h.le
  filter_upwards [hpow_ev] with k hk_pow
  have heq_coeff :
      TauCeti.circleLaurentCoeff h 0 r₁ k = TauCeti.circleLaurentCoeff h 0 σ k :=
    (TauCeti.circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable
      hr₁ hr₁σ.le countable_empty
      (hh_cl.continuousOn.mono fun τ hτ ↦ hτ.1)
      (fun τ hτ ↦ hh_diff_on.differentiableAt
        (isOpen_ball.mem_nhds ((closedBall_subset_ball hσ_lt) (ball_subset_closedBall hτ.1.1))))
      (k : ℤ)).symm
  rw [heq_coeff]
  have hle_σ := TauCeti.norm_circleLaurentCoeff_le hσ_pos.le
    (fun ζ hζ ↦ (hB ζ hζ).trans (le_max_left B 1)) (k : ℤ)
  rw [zpow_neg, zpow_natCast, ← inv_pow] at hle_σ
  have hpos_ση : 0 < σ⁻¹ + η := by positivity
  calc ‖TauCeti.circleLaurentCoeff h 0 σ k‖
      ≤ B' * σ⁻¹ ^ k := hle_σ
    _ = (B' * (σ⁻¹ / (σ⁻¹ + η)) ^ k) * (σ⁻¹ + η) ^ k := by
        rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero k hpos_ση.ne')]
    _ ≤ 1 * (σ⁻¹ + η) ^ k := mul_le_mul_of_nonneg_right hk_pow (by positivity)
    _ = (σ⁻¹ + η) ^ k := one_mul _

private lemma local_differentiableOn_ball_prod_of_smaller_ball
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [FiniteDimensional ℂ E₂]
    {U₁ : Set E₁} {U₂ : Set E₂} (hU₂ : IsOpen U₂)
    {p₀ : E₁} {r₀ R : ℝ} (hr₀ : 0 < r₀) (hrR : r₀ ≤ R) (hballU₁ : ball p₀ R ⊆ U₁)
    {f : E₁ × E₂ → ℂ}
    (hf_joint : DifferentiableOn ℂ f (ball p₀ r₀ ×ˢ U₂))
    (hf_slice : ∀ w ∈ U₂, DifferentiableOn ℂ (fun z ↦ f (z, w)) U₁) :
    DifferentiableOn ℂ f (ball p₀ R ×ˢ U₂) := by
  intro pw₀ hpw₀
  rcases pw₀ with ⟨p₁, w₀⟩
  rcases hpw₀ with ⟨hp₁R, hw₀U₂⟩
  have hR_pos : 0 < R := hr₀.trans_le hrR
  let v₁ : E₁ := p₁ - p₀
  have hv₁_lt_R : ‖v₁‖ < R := by simpa only [v₁, mem_ball, dist_eq_norm] using hp₁R
  let ρ : ℝ := (‖v₁‖ + R) / 2
  have hρ_gt_v₁ : ‖v₁‖ < ρ := by dsimp only [ρ]; linarith
  have hρ_pos : 0 < ρ := (norm_nonneg v₁).trans_lt hρ_gt_v₁
  have hρ_lt_R : ρ < R := by dsimp only [ρ]; linarith
  let ρ₁ : ℝ := (ρ + R) / 2
  have hρ₁_gt_ρ : ρ < ρ₁ := by dsimp only [ρ₁]; linarith
  have hρ₁_pos : 0 < ρ₁ := hρ_pos.trans hρ₁_gt_ρ
  have hρ₁_lt_R : ρ₁ < R := by dsimp only [ρ₁]; linarith
  obtain ⟨δ, hδ_pos, hδU₂⟩ := nhds_basis_closedBall.mem_iff.1 (hU₂.mem_nhds hw₀U₂)
  let r₁ : ℝ := r₀ / (2 * R)
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_le_half : r₁ ≤ 1 / 2 := by
    dsimp only [r₁]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hr₁_lt_one : r₁ < 1 := hr₁_le_half.trans_lt (by norm_num)
  let P : ℕ → E₁ × E₂ → ℂ := fun k q ↦
    TauCeti.circleLaurentCoeff (fun τ ↦ f (p₀ + τ • q.1, q.2)) 0 r₁ k
  have hP_anal : ∀ k, AnalyticOnNhd ℂ (P k) (ball (0 : E₁) R ×ˢ U₂) := by
    intro k
    simp_rw [P, TauCeti.circleLaurentCoeff_def]
    refine analyticOnNhd_const.smul
      (TauCeti.analyticOnNhd_circleIntegral (V := E₁ × E₂) (c := (0 : ℂ)) (R := r₁)
        (f := fun b : (E₁ × E₂) × ℂ ↦
          (b.2 - 0) ^ (-(k : ℤ) - 1) • f (p₀ + b.2 • b.1.1, b.1.2)) fun b hb ↦ ?_)
    have hsp : b.2 ∈ sphere (0 : ℂ) r₁ := by simpa [abs_of_pos hr₁_pos] using hb.2
    have hne : b.2 - 0 ≠ 0 := sub_ne_zero.2 (ne_of_mem_sphere hsp hr₁_pos.ne')
    have hnorm_τ : ‖b.2‖ = r₁ := by simpa [mem_sphere_iff_norm, sub_zero] using hsp
    have hv_norm : ‖b.1.1‖ < R := by simpa [mem_ball_zero_iff] using hb.1.1
    have hmem_r₀ : p₀ + b.2 • b.1.1 ∈ ball p₀ r₀ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hnorm_τ]
      calc r₁ * ‖b.1.1‖ ≤ r₁ * R := mul_le_mul_of_nonneg_left hv_norm.le hr₁_pos.le
        _ = r₀ / 2 := by dsimp only [r₁]; field_simp [hR_pos.ne']
        _ < r₀ := half_lt_self hr₀
    have hf_anal_at : AnalyticAt ℂ f (p₀ + b.2 • b.1.1, b.1.2) :=
      (hf_joint.analyticOnNhd_of_finiteDimensional (isOpen_ball.prod hU₂)) _ ⟨hmem_r₀, hb.1.2⟩
    have harg_anal : AnalyticAt ℂ (fun b' : (E₁ × E₂) × ℂ ↦ (p₀ + b'.2 • b'.1.1, b'.1.2)) b := by
      have h1 : AnalyticAt ℂ (fun b' : (E₁ × E₂) × ℂ ↦ b'.1.1) b :=
        analyticAt_fst.comp analyticAt_fst
      have h2 : AnalyticAt ℂ (fun b' : (E₁ × E₂) × ℂ ↦ b'.1.2) b :=
        analyticAt_snd.comp analyticAt_fst
      exact (analyticAt_const.add (analyticAt_snd.smul h1)).prod h2
    exact ((analyticAt_snd.sub analyticAt_const).zpow hne).smul
      (hf_anal_at.comp_of_eq harg_anal rfl)
  have hP_diff : ∀ k, DifferentiableOn ℂ (P k) (ball (0 : E₁) R ×ˢ U₂) :=
    fun k ↦ (hP_anal k).differentiableOn
  have hK_prod : IsCompact ((closedBall (0 : E₁) ρ₁ ×ˢ closedBall w₀ δ) ×ˢ sphere (0 : ℂ) r₁) :=
    ((isCompact_closedBall (0 : E₁) ρ₁).prod (isCompact_closedBall w₀ δ)).prod
      (isCompact_sphere (0 : ℂ) r₁)
  let φ : (E₁ × E₂) × ℂ → E₁ × E₂ := fun b ↦ (p₀ + b.2 • b.1.1, b.1.2)
  have hφ_cont : Continuous φ :=
    (continuous_const.add (continuous_snd.smul (continuous_fst.comp continuous_fst))).prodMk
      (continuous_snd.comp continuous_fst)
  have hφ_maps : MapsTo φ ((closedBall (0 : E₁) ρ₁ ×ˢ closedBall w₀ δ) ×ˢ sphere (0 : ℂ) r₁)
      (ball p₀ r₀ ×ˢ U₂) := by
    rintro ⟨⟨v, w⟩, τ⟩ ⟨⟨hv, hw⟩, hτ⟩
    refine ⟨?_, hδU₂ hw⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    have hτ_norm : ‖τ‖ = r₁ := by simpa [mem_sphere_iff_norm, sub_zero] using hτ
    have hv_norm : ‖v‖ ≤ ρ₁ := mem_closedBall_zero_iff.1 hv
    rw [hτ_norm]
    calc r₁ * ‖v‖ ≤ r₁ * ρ₁ := mul_le_mul_of_nonneg_left hv_norm hr₁_pos.le
      _ ≤ r₁ * R := mul_le_mul_of_nonneg_left hρ₁_lt_R.le hr₁_pos.le
      _ = r₀ / 2 := by dsimp only [r₁]; field_simp [hR_pos.ne']
      _ < r₀ := half_lt_self hr₀
  have hfφ_cont : ContinuousOn (fun b ↦ f (φ b))
      ((closedBall (0 : E₁) ρ₁ ×ˢ closedBall w₀ δ) ×ˢ sphere (0 : ℂ) r₁) :=
    hf_joint.continuousOn.comp hφ_cont.continuousOn hφ_maps
  obtain ⟨C₀, hC₀⟩ := hK_prod.exists_bound_of_continuousOn hfφ_cont
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  have hC_ge1 : 1 ≤ C := le_max_right C₀ 1
  let M : ℝ := C * r₁⁻¹
  have hM_pos : 0 < M := mul_pos hC_pos (inv_pos.2 hr₁_pos)
  let U_sub : Set (E₁ × E₂) := ball (0 : E₁) ρ₁ ×ˢ ball w₀ δ
  have hU_sub_open : IsOpen U_sub := isOpen_ball.prod isOpen_ball
  have hU_sub_big : U_sub ⊆ ball (0 : E₁) R ×ˢ U₂ :=
    prod_mono (ball_subset_ball hρ₁_lt_R.le) (ball_subset_closedBall.trans hδU₂)
  have hP_bdd : ∀ᶠ k in atTop, ∀ q ∈ U_sub, ‖P k q‖ ≤ M ^ k := by
    filter_upwards [eventually_gt_atTop 0] with k hk_pos q hq
    have hq_cl : q ∈ closedBall (0 : E₁) ρ₁ ×ˢ closedBall w₀ δ :=
      ⟨ball_subset_closedBall hq.1, ball_subset_closedBall hq.2⟩
    have hle := TauCeti.norm_circleLaurentCoeff_le hr₁_pos.le
      (fun τ hτ ↦ (hC₀ (q, τ) ⟨hq_cl, hτ⟩).trans (le_max_left C₀ 1)) (k : ℤ)
    rw [zpow_neg, zpow_natCast, ← inv_pow] at hle
    calc ‖P k q‖ ≤ C * r₁⁻¹ ^ k := hle
      _ ≤ C ^ k * r₁⁻¹ ^ k :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hC_ge1 hk_pos.ne') (by positivity)
      _ = M ^ k := (mul_pow C r₁⁻¹ k).symm
  have hR_div_gt1 : 1 < R / ρ₁ := (one_lt_div hρ₁_pos).2 hρ₁_lt_R
  let σ : ℝ := (1 + R / ρ₁) / 2
  have hσ_gt1 : 1 < σ := by dsimp only [σ]; linarith
  have hσ_lt : σ < R / ρ₁ := by dsimp only [σ]; linarith
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ_gt1
  have hr₁_lt_σ : r₁ < σ := hr₁_lt_one.trans hσ_gt1
  have hP_pt : ∀ q ∈ U_sub, ∀ η > 0, ∀ᶠ k in atTop, ‖P k q‖ ≤ (σ⁻¹ + η) ^ k := by
    intro q hq η hη
    have hw_U₂ : q.2 ∈ U₂ := hδU₂ (ball_subset_closedBall hq.2)
    exact eventually_norm_radialCoeff_le_of_slice hr₁_pos hr₁_lt_σ hσ_lt hρ₁_pos
      hballU₁ hq.1 (hf_slice q.2 hw_U₂) hη
  let K_sub : Set (E₁ × E₂) := closedBall (0 : E₁) ρ ×ˢ closedBall w₀ (δ / 2)
  have hK_sub_compact : IsCompact K_sub :=
    (isCompact_closedBall (0 : E₁) ρ).prod (isCompact_closedBall w₀ (δ / 2))
  have hK_sub_U : K_sub ⊆ U_sub :=
    prod_mono (closedBall_subset_ball hρ₁_gt_ρ) (closedBall_subset_ball (half_lt_self hδ_pos))
  let q_rate : ℝ := (1 + σ⁻¹) / 2
  have hσ_inv_lt1 : σ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hσ_gt1
  have hε_hartogs : 0 < q_rate - σ⁻¹ := by dsimp only [q_rate]; linarith
  have hq_nonneg : 0 ≤ q_rate := by dsimp only [q_rate]; positivity
  have hq_lt1 : q_rate < 1 := by dsimp only [q_rate]; linarith
  have hhartogs := eventually_forall_norm_le_of_limsup_norm_le_of_finiteDimensional
    hU_sub_open hK_sub_compact hK_sub_U (fun k ↦ (hP_diff k).mono hU_sub_big)
    hM_pos (inv_nonneg.2 hσ_pos.le) hε_hartogs hP_bdd hP_pt
  rw [add_sub_cancel] at hhartogs
  let Ω : Set (E₁ × E₂) := ball (0 : E₁) ρ ×ˢ ball w₀ (δ / 2)
  have hΩ_open : IsOpen Ω := isOpen_ball.prod isOpen_ball
  have hΩ_K : Ω ⊆ K_sub := prod_mono ball_subset_closedBall ball_subset_closedBall
  have hΩ_big : Ω ⊆ ball (0 : E₁) R ×ˢ U₂ := (hΩ_K.trans hK_sub_U).trans hU_sub_big
  let S_N : ℕ → E₁ × E₂ → ℂ := fun N q ↦ ∑ k ∈ Finset.range N, P k q
  have hS_diff : ∀ N, DifferentiableOn ℂ (S_N N) Ω := fun N ↦
    DifferentiableOn.fun_sum fun k _ ↦ (hP_diff k).mono hΩ_big
  have hhasSum_f : ∀ q ∈ Ω, HasSum (fun k : ℕ ↦ P k q) (f (p₀ + q.1, q.2)) := by
    intro q hq
    have hq_sub : q ∈ U_sub := hK_sub_U (hΩ_K hq)
    have hw_U₂ : q.2 ∈ U₂ := hδU₂ (ball_subset_closedBall hq_sub.2)
    let g_sl : ℂ → ℂ := fun τ ↦ f (p₀ + τ • q.1, q.2)
    have hmap_diff : Differentiable ℂ (fun τ : ℂ ↦ p₀ + τ • q.1) :=
      (differentiable_const p₀).add (differentiable_id.smul_const q.1)
    have hg_ball : DifferentiableOn ℂ g_sl (ball (0 : ℂ) (R / ρ₁)) :=
      (hf_slice q.2 hw_U₂).comp hmap_diff.differentiableOn fun τ hτ ↦ by
        refine hballU₁ ?_
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact norm_smul_lt_of_mem_ball hρ₁_pos hq_sub.1 hτ
    have hg_cl : DifferentiableOn ℂ g_sl (closedBall (0 : ℂ) σ) :=
      hg_ball.mono (closedBall_subset_ball hσ_lt)
    have hc_int : CircleIntegrable g_sl 0 σ :=
      (hg_cl.continuousOn.mono sphere_subset_closedBall).circleIntegrable hσ_pos.le
    have h1_ball : (1 : ℂ) ∈ ball (0 : ℂ) σ := by simpa [mem_ball_zero_iff] using hσ_gt1
    have hsum := TauCeti.hasSum_circleLaurentCoeff_natCast hc_int h1_ball
    have hcauchy : (2 * π * I : ℂ)⁻¹ • ∮ τ in C(0, σ), (τ - 1)⁻¹ • g_sl τ = g_sl 1 :=
      (hg_cl.mono closure_ball_subset_closedBall).diffContOnCl
        |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul h1_ball
    rw [hcauchy] at hsum
    have hg1 : g_sl 1 = f (p₀ + q.1, q.2) := by simp [g_sl]
    rw [hg1] at hsum
    refine hsum.congr_fun fun k ↦ ?_
    have heq_c : TauCeti.circleLaurentCoeff g_sl 0 σ k = P k q :=
      TauCeti.circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable
        hr₁_pos hr₁_lt_σ.le countable_empty
        (hg_cl.continuousOn.mono fun τ hτ ↦ hτ.1)
        (fun τ hτ ↦ hg_ball.differentiableAt
          (isOpen_ball.mem_nhds ((closedBall_subset_ball hσ_lt) (ball_subset_closedBall hτ.1.1))))
        (k : ℤ)
    rw [heq_c, sub_zero, one_pow, one_smul]
  have htend_unif : TendstoUniformlyOn S_N (fun q ↦ f (p₀ + q.1, q.2)) atTop Ω := by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hhartogs
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    have ht0 : Tendsto (fun N : ℕ ↦ q_rate ^ N / (1 - q_rate)) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt1).div_const (1 - q_rate)
    filter_upwards [eventually_ge_atTop N₀, (tendsto_order.1 ht0).2 ε hε] with N hNN₀ hNε q hq
    rw [dist_eq_norm]
    have hshift :
        HasSum (fun k : ℕ ↦ P (k + N) q) (f (p₀ + q.1, q.2) - S_N N q) := by
      simpa [S_N] using (hasSum_nat_add_iff' N).2 (hhasSum_f q hq)
    have hterm_le : ∀ k : ℕ, ‖P (k + N) q‖ ≤ q_rate ^ N * q_rate ^ k := by
      intro k
      calc ‖P (k + N) q‖ ≤ q_rate ^ (k + N) :=
            hN₀ (k + N) (Nat.le_add_left_of_le hNN₀) q (hΩ_K hq)
        _ = q_rate ^ N * q_rate ^ k := by rw [add_comm k N, pow_add]
    have hgeom : HasSum (fun k : ℕ ↦ q_rate ^ N * q_rate ^ k) (q_rate ^ N * (1 - q_rate)⁻¹) :=
      (hasSum_geometric_of_lt_one hq_nonneg hq_lt1).mul_left (q_rate ^ N)
    have hnorm_tail : ‖f (p₀ + q.1, q.2) - S_N N q‖ ≤ q_rate ^ N / (1 - q_rate) := by
      rw [← hshift.tsum_eq, div_eq_mul_inv, ← hgeom.tsum_eq]
      exact (norm_tsum_le_tsum_norm hshift.summable.norm).trans
        (Summable.tsum_le_tsum hterm_le hshift.summable.norm hgeom.summable)
    exact hnorm_tail.trans_lt hNε
  have hf_shift_diff : DifferentiableOn ℂ (fun q : E₁ × E₂ ↦ f (p₀ + q.1, q.2)) Ω :=
    htend_unif.differentiableOn (Eventually.of_forall hS_diff) hΩ_open
  let trans_inv : E₁ × E₂ → E₁ × E₂ := fun pw ↦ (pw.1 - p₀, pw.2)
  have htrans_diff : Differentiable ℂ trans_inv :=
    (differentiable_fst.sub_const p₀).prodMk differentiable_snd
  have hv₁w₀_in : (v₁, w₀) ∈ Ω := ⟨mem_ball_zero_iff.2 hρ_gt_v₁, mem_ball_self (half_pos hδ_pos)⟩
  have hf_at_p₁w₀ : DifferentiableAt ℂ f (p₁, w₀) := by
    have h_comp := (hf_shift_diff.differentiableAt (hΩ_open.mem_nhds hv₁w₀_in)).comp
      (p₁, w₀) htrans_diff.differentiableAt
    have h_eq : (fun q ↦ f (p₀ + q.1, q.2)) ∘ trans_inv = f := by
      ext pw
      simp [trans_inv, add_sub_cancel]
    rwa [h_eq] at h_comp
  exact hf_at_p₁w₀.differentiableWithinAt

/-- **Hartogs–Terada separate analyticity extension.** Let `E₁` and `E₂` be finite-dimensional
complex normed spaces, let `U₁ ⊆ E₁` be open and preconnected, let `U₁' ⊆ U₁` be nonempty and
open, and let `U₂ ⊆ E₂` be open. If `f : E₁ × E₂ → ℂ` is jointly holomorphic on `U₁' ×ˢ U₂` and
each slice `z ↦ f (z, w)` (`w ∈ U₂`) is holomorphic on `U₁`, then `f` is jointly holomorphic on
`U₁ ×ˢ U₂`. -/
theorem differentiableOn_prod_of_differentiableOn_open_and_slice
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [FiniteDimensional ℂ E₂]
    {U₁ U₁' : Set E₁} {U₂ : Set E₂} {f : E₁ × E₂ → ℂ}
    (hU₁ : IsOpen U₁) (hConn : IsPreconnected U₁) (hU₁' : IsOpen U₁')
    (hNonempty : U₁'.Nonempty) (hSub : U₁' ⊆ U₁) (hU₂ : IsOpen U₂)
    (hJoint : DifferentiableOn ℂ f (U₁' ×ˢ U₂))
    (hSlice : ∀ w ∈ U₂, DifferentiableOn ℂ (fun z ↦ f (z, w)) U₁) :
    DifferentiableOn ℂ f (U₁ ×ˢ U₂) := by
  let W : Set E₁ := {z ∈ U₁ | ∃ ρ > 0, ball z ρ ⊆ U₁ ∧ DifferentiableOn ℂ f (ball z ρ ×ˢ U₂)}
  obtain ⟨z₀, hz₀⟩ := hNonempty
  obtain ⟨r₀, hr₀, hr₀U₁'⟩ := Metric.isOpen_iff.1 hU₁' z₀ hz₀
  have hz₀W : z₀ ∈ W := ⟨hSub hz₀, r₀, hr₀, hr₀U₁'.trans hSub,
    hJoint.mono (prod_mono hr₀U₁' Subset.rfl)⟩
  have hW_open : IsOpen W := by
    refine isOpen_iff_forall_mem_open.2 fun z ⟨_, ρ, hρ, hρU₁, hfρ⟩ ↦
      ⟨ball z ρ, fun z' hz' ↦ ?_, isOpen_ball, mem_ball_self hρ⟩
    have hsub : ball z' (ρ - dist z' z) ⊆ ball z ρ := ball_subset_ball' (by linarith)
    exact ⟨hρU₁ hz', ρ - dist z' z, sub_pos.2 hz', hsub.trans hρU₁,
      hfρ.mono (prod_mono hsub Subset.rfl)⟩
  have hUW_open : IsOpen (U₁ \ W) := by
    refine isOpen_iff_forall_mem_open.2 fun z hz ↦ ?_
    rcases Metric.isOpen_iff.1 hU₁ z hz.1 with ⟨R, hR, hRU₁⟩
    refine ⟨ball z (R / 2), fun z' hz' ↦ ?_, isOpen_ball, mem_ball_self (half_pos hR)⟩
    refine ⟨hRU₁ (ball_subset_ball (half_le_self hR.le) hz'), fun ⟨_, ρ, hρ, _, hfρ⟩ ↦ hz.2 ?_⟩
    have hball_z' : ball z' (R / 2) ⊆ U₁ :=
      (ball_subset_ball' (by linarith [mem_ball.1 hz'])).trans hRU₁
    have hf_big : DifferentiableOn ℂ f (ball z' (R / 2) ×ˢ U₂) :=
      local_differentiableOn_ball_prod_of_smaller_ball hU₂ (lt_min hρ (half_pos hR))
        (min_le_right ρ (R / 2)) hball_z'
        (hfρ.mono (prod_mono (ball_subset_ball (min_le_left ρ (R / 2))) Subset.rfl)) hSlice
    have hz_in : z ∈ ball z' (R / 2) := by rwa [mem_ball, dist_comm]
    have hsub : ball z (R / 2 - dist z z') ⊆ ball z' (R / 2) := ball_subset_ball' (by linarith)
    exact ⟨hz.1, R / 2 - dist z z', sub_pos.2 hz_in, hsub.trans hball_z',
      hf_big.mono (prod_mono hsub Subset.rfl)⟩
  have hU₁_sub_W : U₁ ⊆ W := by
    have hcov : U₁ ⊆ W ∪ (U₁ \ W) := fun z hz ↦ by
      by_cases hzW : z ∈ W
      · exact Or.inl hzW
      · exact Or.inr ⟨hz, hzW⟩
    rcases hConn.subset_or_subset hW_open hUW_open disjoint_sdiff_self_right hcov with h | h
    · exact h
    · exact False.elim ((h (hSub hz₀)).2 hz₀W)
  intro pw hpw
  rcases hU₁_sub_W hpw.1 with ⟨_, ρ, hρ, _, hfρ⟩
  exact (hfρ.differentiableAt ((isOpen_ball.prod hU₂).mem_nhds ⟨mem_ball_self hρ, hpw.2⟩))
    |>.differentiableWithinAt

/-- **Symmetric Hartogs–Terada separate analyticity extension.** Let `E₁` and `E₂` be
finite-dimensional complex normed spaces, let `U₁ ⊆ E₁` be open, let `U₂ ⊆ E₂` be open and
preconnected, and let `U₂' ⊆ U₂` be nonempty and open. If `f : E₁ × E₂ → ℂ` is jointly holomorphic
on `U₁ ×ˢ U₂'` and each slice `w ↦ f (z, w)` (`z ∈ U₁`) is holomorphic on `U₂`, then `f` is jointly
holomorphic on `U₁ ×ˢ U₂`. -/
theorem differentiableOn_prod_of_differentiableOn_open_and_slice_right
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [FiniteDimensional ℂ E₂]
    {U₁ : Set E₁} {U₂ U₂' : Set E₂} {f : E₁ × E₂ → ℂ}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hConn : IsPreconnected U₂) (hU₂' : IsOpen U₂')
    (hNonempty : U₂'.Nonempty) (hSub : U₂' ⊆ U₂)
    (hJoint : DifferentiableOn ℂ f (U₁ ×ˢ U₂'))
    (hSlice : ∀ z ∈ U₁, DifferentiableOn ℂ (fun w ↦ f (z, w)) U₂) :
    DifferentiableOn ℂ f (U₁ ×ˢ U₂) := by
  let e := ContinuousLinearEquiv.prodComm ℂ E₁ E₂
  have hJoint' : DifferentiableOn ℂ (f ∘ e.symm) (U₂' ×ˢ U₁) :=
    hJoint.comp e.symm.differentiableOn fun ⟨w, z⟩ hwz ↦ ⟨hwz.2, hwz.1⟩
  have hSlice' : ∀ z ∈ U₁, DifferentiableOn ℂ (fun w ↦ (f ∘ e.symm) (w, z)) U₂ := fun z hz ↦ by
    simpa [e] using hSlice z hz
  have hmain := differentiableOn_prod_of_differentiableOn_open_and_slice
    hU₂ hConn hU₂' hNonempty hSub hU₁ hJoint' hSlice'
  have hcomp : DifferentiableOn ℂ ((f ∘ e.symm) ∘ e) (U₁ ×ˢ U₂) :=
    hmain.comp e.differentiableOn fun ⟨z, w⟩ hzw ↦ ⟨hzw.2, hzw.1⟩
  have heq : (f ∘ e.symm) ∘ e = f := by
    ext ⟨z, w⟩
    simp [e]
  rwa [heq] at hcomp

end HartogsSeparate

/-! ### Explicit sharpness counterexamples -/

section Sharpness

private lemma not_differentiableAt_starRingEnd (w : ℂ) :
    ¬ DifferentiableAt ℂ (starRingEnd ℂ) w := by
  intro hw
  have hr₁ : HasFDerivAt (starRingEnd ℂ)
      ((fderiv ℂ (starRingEnd ℂ) w).restrictScalars ℝ) w :=
    hw.hasFDerivAt.restrictScalars ℝ
  have hr₂ : HasFDerivAt (starRingEnd ℂ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) w :=
    Complex.conjCLE.hasFDerivAt
  have hfeq := hr₁.unique hr₂
  have h1 : fderiv ℂ (starRingEnd ℂ) w 1 = 1 := by
    have := DFunLike.congr_fun hfeq 1
    simpa using this
  have hI : fderiv ℂ (starRingEnd ℂ) w Complex.I = -Complex.I := by
    have := DFunLike.congr_fun hfeq Complex.I
    simpa using this
  have hlin : fderiv ℂ (starRingEnd ℂ) w Complex.I = Complex.I * fderiv ℂ (starRingEnd ℂ) w 1 := by
    rw [← smul_eq_mul, ← ContinuousLinearMap.map_smul]
    simp
  rw [h1, mul_one, hI] at hlin
  have h2I : (2 : ℂ) * Complex.I = 0 := by
    calc (2 : ℂ) * Complex.I = Complex.I - (-Complex.I) := by ring
      _ = Complex.I - Complex.I := by rw [hlin]
      _ = 0 := sub_self Complex.I
  exact Complex.I_ne_zero ((mul_eq_zero.1 h2I).resolve_left (by norm_num))

/-- **Sharpness of nonemptiness of `U₁'` in Hartogs–Terada separate analyticity.** When
`U₁' = ∅`, on `U₁ = U₂ = Set.univ` the function `f (z, w) = starRingEnd ℂ w` is vacuously
holomorphic on `∅ ×ˢ U₂` and slice-holomorphic in `z` for every `w ∈ U₂`, yet is not jointly
holomorphic on `U₁ ×ˢ U₂`. -/
theorem not_differentiableOn_prod_of_empty_subdomain :
    ∃ (U₁ U₁' U₂ : Set ℂ) (f : ℂ × ℂ → ℂ),
      IsOpen U₁ ∧ IsPreconnected U₁ ∧ IsOpen U₁' ∧ U₁' = ∅ ∧ U₁' ⊆ U₁ ∧ IsOpen U₂ ∧
      DifferentiableOn ℂ f (U₁' ×ˢ U₂) ∧
      (∀ w ∈ U₂, DifferentiableOn ℂ (fun z ↦ f (z, w)) U₁) ∧
      ¬ DifferentiableOn ℂ f (U₁ ×ˢ U₂) := by
  refine ⟨univ, ∅, univ, fun p ↦ starRingEnd ℂ p.2, isOpen_univ, isPreconnected_univ,
    isOpen_empty, rfl, empty_subset _, isOpen_univ, ?_,
    fun w _ ↦ differentiableOn_const (starRingEnd ℂ w), fun hf ↦ ?_⟩
  · exact fun _ hx ↦ False.elim hx.1
  · have hf_at : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ starRingEnd ℂ p.2) (0, 0) :=
      hf.differentiableAt ((isOpen_univ.prod isOpen_univ).mem_nhds ⟨mem_univ _, mem_univ _⟩)
    have hcomp : DifferentiableAt ℂ (starRingEnd ℂ) 0 :=
      hf_at.comp 0 ((differentiableAt_const (0 : ℂ)).prodMk differentiableAt_id)
    exact not_differentiableAt_starRingEnd 0 hcomp

/-- **Sharpness of preconnectedness of `U₁` in Hartogs–Terada separate analyticity.** When
`U₁ = ball (0 : ℂ) 1 ∪ ball 3 1` is disconnected, `U₁' = ball 0 1`, `U₂ = Set.univ`, and `f` equals
`0` on `ball 0 1 ×ˢ univ` and `starRingEnd ℂ w` on `ball 3 1 ×ˢ univ`, then `f` is jointly
holomorphic on `U₁' ×ˢ U₂` and slice-holomorphic in `z` on `U₁` for every `w ∈ U₂`, yet fails to
be jointly holomorphic on `U₁ ×ˢ U₂`. -/
theorem not_differentiableOn_prod_of_not_isPreconnected :
    ∃ (U₁ U₁' U₂ : Set ℂ) (f : ℂ × ℂ → ℂ),
      IsOpen U₁ ∧ ¬ IsPreconnected U₁ ∧ IsOpen U₁' ∧ U₁'.Nonempty ∧ U₁' ⊆ U₁ ∧ IsOpen U₂ ∧
      DifferentiableOn ℂ f (U₁' ×ˢ U₂) ∧
      (∀ w ∈ U₂, DifferentiableOn ℂ (fun z ↦ f (z, w)) U₁) ∧
      ¬ DifferentiableOn ℂ f (U₁ ×ˢ U₂) := by
  classical
  let U₁ : Set ℂ := ball (0 : ℂ) 1 ∪ ball (3 : ℂ) 1
  let U₁' : Set ℂ := ball (0 : ℂ) 1
  let U₂ : Set ℂ := univ
  let f : ℂ × ℂ → ℂ := fun p ↦ if p.1 ∈ ball (0 : ℂ) 1 then 0 else starRingEnd ℂ p.2
  have hdisj : Disjoint (ball (0 : ℂ) 1) (ball (3 : ℂ) 1) := by
    rw [disjoint_left]
    intro z hz0 hz3
    have h0 : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz0
    have h3 : ‖z - 3‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hz3
    have hnorm3 : (3 : ℝ) = ‖(3 : ℂ)‖ := by norm_num
    have htri : ‖(3 : ℂ)‖ ≤ ‖z‖ + ‖z - 3‖ := by
      calc ‖(3 : ℂ)‖ = ‖z - (z - 3)‖ := by ring_nf
        _ ≤ ‖z‖ + ‖z - 3‖ := norm_sub_le z (z - 3)
    linarith
  have hnot_conn : ¬ IsPreconnected U₁ := by
    intro hconn
    rcases hconn.subset_or_subset isOpen_ball isOpen_ball hdisj Subset.rfl with hsub | hsub
    · have h3 : (3 : ℂ) ∈ ball (0 : ℂ) 1 := hsub (Or.inr (mem_ball_self zero_lt_one))
      rw [mem_ball_zero_iff] at h3
      norm_num at h3
    · have h0 : (0 : ℂ) ∈ ball (3 : ℂ) 1 := hsub (Or.inl (mem_ball_self zero_lt_one))
      rw [mem_ball, dist_zero_left] at h0
      norm_num at h0
  refine ⟨U₁, U₁', U₂, f, isOpen_ball.union isOpen_ball, hnot_conn, isOpen_ball,
    ⟨0, mem_ball_self zero_lt_one⟩, subset_union_left, isOpen_univ, ?_, ?_, ?_⟩
  · refine (differentiableOn_const (0 : ℂ)).congr fun p hp ↦ ?_
    dsimp only [f]
    split_ifs with hp1
    · rfl
    · exact absurd hp.1 hp1
  · intro w _ z hz
    rcases hz with hz0 | hz3
    · have heq : (fun z' ↦ f (z', w)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
        filter_upwards [isOpen_ball.mem_nhds hz0] with z' hz'
        dsimp only [f]
        split_ifs
        rfl
      exact (heq.differentiableAt_iff.2 (differentiableAt_const 0)).differentiableWithinAt
    · have heq : (fun z' ↦ f (z', w)) =ᶠ[𝓝 z] fun _ ↦ starRingEnd ℂ w := by
        filter_upwards [isOpen_ball.mem_nhds hz3] with z' hz'
        have hz'_not : z' ∉ ball (0 : ℂ) 1 := disjoint_right.1 hdisj hz'
        dsimp only [f]
        split_ifs
        rfl
      exact (heq.differentiableAt_iff.2 (differentiableAt_const _)).differentiableWithinAt
  · intro hf
    have h3U₁ : (3 : ℂ) ∈ U₁ := Or.inr (mem_ball_self zero_lt_one)
    have hf_at : DifferentiableAt ℂ f (3, 0) :=
      hf.differentiableAt (((isOpen_ball.union isOpen_ball).prod isOpen_univ).mem_nhds
        ⟨h3U₁, mem_univ _⟩)
    have hcomp : DifferentiableAt ℂ (fun w : ℂ ↦ f (3, w)) 0 :=
      hf_at.comp 0 ((differentiableAt_const (3 : ℂ)).prodMk differentiableAt_id)
    have h3_not : (3 : ℂ) ∉ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      norm_num
    have heq_conj : (fun w : ℂ ↦ f (3, w)) = starRingEnd ℂ := by
      ext w
      dsimp only [f]
      split_ifs
      rfl
    rw [heq_conj] at hcomp
    exact not_differentiableAt_starRingEnd 0 hcomp

end Sharpness

end Complex
