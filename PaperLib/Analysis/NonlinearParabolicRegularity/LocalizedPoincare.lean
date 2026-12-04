module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSpectrum

import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannHeatBounds

/-!
# Localized Poincaré and Gagliardo–Nirenberg `L²`–`H¹`–`L¹` Inequalities on Smooth Domains

This module establishes (under standard Lean axioms) Sobolev and interpolation inequalities on
smooth
bounded and
smooth connected Euclidean domains `Ω ⊆ ℝⁿ` (`n ≥ 2`):

1. **Localized Poincaré inequalities in `W^{1,2}(Ω)`**
   (`TauCeti.PDE.exists_localized_poincare_w1p_smoothDomain`,
   `TauCeti.PDE.exists_localized_poincare_w1p_sq_smoothDomain`):
   on any smooth connected domain `Ω`, the `L²(Ω)` norm of `φ ∈ W^{1,2}(Ω)` is controlled uniformly
   by its Dirichlet energy `‖∇φ‖_{L²(Ω)}` and its integral `|∫_E φ|` over any subset `E ⊆ Ω`
   whose Lebesgue measure satisfies `ι ≤ volume.real E` (`0 < ι`).
2. **Classical `C¹(closure Ω)` Sobolev lift and squared localized Poincaré inequalities**
   (`TauCeti.PDE.exists_w1p_of_continuousOn_closure_differentiableOn`,
   `TauCeti.PDE.exists_localized_poincare_sq_smoothDomain`,
   `TauCeti.PDE.exists_localized_poincare_sq_smoothDomain_of_measure_ge`):
   lifting `C¹(closure Ω)` functions into `W^{1,2}(Ω)` and translating the localized Poincaré
   bound into classical `L²` integrals over `Ω` and `E` (both in `volume.real` and `ENNReal`
   measure forms).
3. **Gagliardo–Nirenberg `L²`–`H¹`–`L¹` interpolation on smooth bounded domains**
   (`TauCeti.PDE.exists_gagliardoNirenberg_l2_h1_l1_smoothDomain`):
   deduced directly from `TauCeti.PDE.nash_inequality_smoothDomain` via fractional-power
   subadditivity and Young's inequality absorption.
4. **Non-vacuity and sharpness witnesses** on the 2D unit ball and on two disjoint 2D unit balls:
   exhibiting an active `C¹(closure Ω)` witness with strictly positive `L²` norm, refuting the
   localized Poincaré inequality when `ι = 0` (`E = ∅`), and refuting it when connectedness is
   dropped.

## Main declarations

* `TauCeti.PDE.exists_localized_poincare_w1p_smoothDomain`
* `TauCeti.PDE.exists_localized_poincare_w1p_sq_smoothDomain`
* `TauCeti.PDE.exists_w1p_of_continuousOn_closure_differentiableOn`
* `TauCeti.PDE.exists_localized_poincare_sq_smoothDomain`
* `TauCeti.PDE.exists_localized_poincare_sq_smoothDomain_of_measure_ge`
* `TauCeti.PDE.exists_gagliardoNirenberg_l2_h1_l1_smoothDomain`
* `TauCeti.PDE.localized_poincare_nonvacuity_unitBall_fin2`
* `TauCeti.PDE.not_localized_poincare_of_empty_subset_unitBall_fin2`
* `TauCeti.PDE.not_localized_poincare_of_disconnected_twoBalls_fin2`
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Topology Real
open scoped ENNReal ContDiff Gradient

namespace TauCeti.PDE

/-! ### Section 1: Localized Poincaré Inequality in `W^{1,2}(Ω)` -/

section LocalizedPoincareW1p

variable {n : ℕ}

/-- For `f ∈ L²(Ω)`, the set integral of `(f x)²` over `Ω` equals `‖f‖²`. -/
private theorem setIntegral_sq_eq_norm_sq {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (f x) ^ 2 = ‖f‖ ^ 2 := by
  have hinner : inner ℝ f f =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), inner ℝ (f x) (f x) :=
    L2.inner_def f f
  rw [real_inner_self_eq_norm_sq] at hinner
  rw [hinner]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [sq])

/-- Elementary Cauchy–Schwarz inequality on a finite-measure subset `E ⊆ Ω`:
`|∫_E f| ≤ √(volume.real E) * ‖f‖_{L²(Ω)}` for every `f ∈ L²(Ω)`. -/
private theorem abs_setIntegral_le_sqrt_measureReal_mul_norm
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE_sub : E ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    |∫ x in E, f x| ≤ Real.sqrt (volume.real E) * ‖f‖ := by
  have hE_fin : volume E < ⊤ := lt_of_le_of_lt (measure_mono hE_sub) hΩ_fin
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by simpa using hΩ_fin⟩
  have hf_memΩ : MemLp (f : EuclideanSpace ℝ (Fin n) → ℝ) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := Lp.memLp f
  have hf_intΩ : IntegrableOn (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume := hf_memΩ.integrable one_le_two
  have hf_intE : IntegrableOn (f : EuclideanSpace ℝ (Fin n) → ℝ) E volume :=
    hf_intΩ.mono_set hE_sub
  have hf_sq_intΩ : IntegrableOn (fun x ↦ (f x) ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume := by
    have hsq := (memLp_two_iff_integrable_sq_norm hf_memΩ.aestronglyMeasurable).mp hf_memΩ
    exact hsq.congr (Filter.Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hf_sq_intE : IntegrableOn (fun x ↦ (f x) ^ 2) E volume := hf_sq_intΩ.mono_set hE_sub
  have hI2_le : ∫ x in E, (f x) ^ 2 ≤ ‖f‖ ^ 2 :=
    (setIntegral_mono_set hf_sq_intΩ (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      hE_sub.eventuallySubset).trans_eq (setIntegral_sq_eq_norm_sq f)
  have hvolE_nn : 0 ≤ volume.real E := ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le hvolE_nn with hvol0 | hvol_pos
  · have hμE0 : volume E = 0 :=
      ((ENNReal.toReal_eq_zero_iff (volume E)).mp hvol0.symm).resolve_right hE_fin.ne
    rw [← hvol0, Real.sqrt_zero, zero_mul]
    simp [Measure.restrict_eq_zero.mpr hμE0]
  · let A : ℝ := ∫ x in E, |f x|
    let t : ℝ := A / volume.real E
    have hA_nn : 0 ≤ A := integral_nonneg fun x ↦ abs_nonneg (f x)
    have hquad_nonneg : 0 ≤ ∫ x in E, ((f x) ^ 2 - (2 * t) * |f x| + t ^ 2) :=
      integral_nonneg fun x ↦ by
        have hsq : (|f x| - t) ^ 2 = (f x) ^ 2 - (2 * t) * |f x| + t ^ 2 := by
          rw [sub_sq, sq_abs]; ring
        rw [← hsq]; exact sq_nonneg _
    have hquad_eq :
        ∫ x in E, ((f x) ^ 2 - (2 * t) * |f x| + t ^ 2) =
          (∫ x in E, (f x) ^ 2) - 2 * t * A + volume.real E * t ^ 2 := by
      have h1 : IntegrableOn (fun x ↦ (2 * t) * |f x|) E volume := hf_intE.abs.const_mul (2 * t)
      have h12 : IntegrableOn (fun x ↦ (f x) ^ 2 - (2 * t) * |f x|) E volume := hf_sq_intE.sub h1
      have h2 : IntegrableOn (fun _ ↦ t ^ 2) E volume := integrableOn_const (hs := hE_fin.ne)
      rw [integral_add h12 h2, integral_sub hf_sq_intE h1,
        integral_const_mul, setIntegral_const, smul_eq_mul]
    rw [hquad_eq] at hquad_nonneg
    have hmul := mul_nonneg hvol_pos.le hquad_nonneg
    have hsimp :
        volume.real E * ((∫ x in E, (f x) ^ 2) - 2 * t * A + volume.real E * t ^ 2) =
          volume.real E * (∫ x in E, (f x) ^ 2) - A ^ 2 := by
      dsimp only [t]; field_simp [hvol_pos.ne']; ring
    rw [hsimp] at hmul
    have hA_sq : A ^ 2 ≤ (Real.sqrt (volume.real E) * ‖f‖) ^ 2 := by
      calc
        A ^ 2 ≤ volume.real E * ∫ x in E, (f x) ^ 2 := by linarith
        _ ≤ volume.real E * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left hI2_le hvol_pos.le
        _ = (Real.sqrt (volume.real E) * ‖f‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hvol_pos.le]
    have hA_le : A ≤ Real.sqrt (volume.real E) * ‖f‖ := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg (volume.real E)) (norm_nonneg f), hA_nn]
    have habs_le : |∫ x in E, f x| ≤ A := by
      simpa [Real.norm_eq_abs, A] using
        norm_integral_le_integral_norm (μ := volume.restrict E) (f := fun x ↦ f x)
    exact habs_le.trans hA_le

/-- The `L²(Ω)` norm of a constant function `c` equals `|c| * √(volume.real Ω)`. -/
private theorem norm_lp_const_eq_abs_mul_sqrt
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] (c : ℝ) :
    ‖Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) c‖ =
      |c| * Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hsq :
      ‖Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) c‖ ^ 2 =
        (|c| * Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))))) ^ 2 := by
    rw [← setIntegral_sq_eq_norm_sq]
    have hcongr :
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ((Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) c :
            EuclideanSpace ℝ (Fin n) → ℝ) x) ^ 2 =
        ∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin n))), c ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards
        [Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) c] with x hx
      rw [hx, Function.const_apply]
    have hvol_nn : 0 ≤ volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) := ENNReal.toReal_nonneg
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_pow, sq_abs, Real.sq_sqrt hvol_nn, mul_comm]
  have hrhs_nn : 0 ≤ |c| * Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    mul_nonneg (abs_nonneg c) (Real.sqrt_nonneg _)
  nlinarith [norm_nonneg (Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) c)]

/-- **Localized Poincaré inequality in `W^{1,2}(Ω)` on smooth connected domains**:
for every `n ≥ 2`, every smooth connected domain `Ω ⊆ ℝⁿ`, and every measure lower bound `ι > 0`,
there exists a constant `C > 0` (depending only on `Ω` and `ι`) such that for every subset
`E ⊆ Ω` with `ι ≤ volume.real E` and every `φ ∈ W^{1,2}(Ω)`,
`‖φ‖_{L²(Ω)} ≤ C ‖∇φ‖_{L²(Ω)} + C |∫_E φ|`. -/
theorem exists_localized_poincare_w1p_smoothDomain (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ι : ℝ} (hι : 0 < ι) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {E : Set (EuclideanSpace ℝ (Fin n))},
        E ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        ι ≤ volume.real E →
        ∀ φ : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2,
          ‖W1p.value φ‖ ≤
            C * ‖W1p.gradient φ‖ + C * |∫ x in E, W1p.value φ x| := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    hΩ.isFiniteMeasure_restrict
  obtain ⟨Cpw, hCpw_nn, hPW⟩ := exists_poincare_wirtinger_smoothDomain hn hΩ
  let M : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hM_pos : 0 < M := ENNReal.toReal_pos hΩ.measure_pos.ne' hΩ.measure_lt_top.ne
  let C : ℝ := max ((1 + Real.sqrt M / Real.sqrt ι) * Cpw) (Real.sqrt M / ι)
  have hC_pos : 0 < C := lt_of_lt_of_le (div_pos (Real.sqrt_pos.mpr hM_pos) hι) (le_max_right _ _)
  refine ⟨C, hC_pos, fun {E} hE_sub hE_vol φ ↦ ?_⟩
  have hE_fin : volume E < ⊤ := lt_of_le_of_lt (measure_mono hE_sub) hΩ.measure_lt_top
  have hvolE_pos : 0 < volume.real E := lt_of_lt_of_le hι hE_vol
  let μΩ : Measure (EuclideanSpace ℝ (Fin n)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let avg : ℝ := ⨍ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), W1p.value φ y
  let c : Lp ℝ 2 μΩ := Lp.const 2 μΩ avg
  let d : Lp ℝ 2 μΩ := W1p.value φ - c
  have hd_pw : ‖d‖ ≤ Cpw * ‖W1p.gradient φ‖ := hPW φ
  have hd_ae_Ω :
      (d : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μΩ] fun x ↦ W1p.value φ x - avg := by
    filter_upwards [Lp.coeFn_sub (W1p.value φ) c, Lp.coeFn_const 2 μΩ avg] with x hsub hc
    dsimp only [d, c] at hsub ⊢
    rw [hsub, Pi.sub_apply, hc, Function.const_apply]
  have hd_ae_E :
      (d : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict E] fun x ↦ W1p.value φ x - avg :=
    ae_restrict_of_ae_restrict_of_subset hE_sub hd_ae_Ω
  have hφ_intΩ : IntegrableOn (W1p.value φ : EuclideanSpace ℝ (Fin n) → ℝ)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
    (Lp.memLp (W1p.value φ)).integrable one_le_two
  have hφ_intE : IntegrableOn (W1p.value φ : EuclideanSpace ℝ (Fin n) → ℝ) E volume :=
    hφ_intΩ.mono_set hE_sub
  have havg_intE : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ avg) E volume :=
    integrableOn_const (hs := hE_fin.ne)
  have hint_d :
      ∫ x in E, d x = (∫ x in E, W1p.value φ x) - volume.real E * avg := by
    rw [integral_congr_ae hd_ae_E, integral_sub hφ_intE havg_intE, setIntegral_const, smul_eq_mul]
  have havg_mul_le :
      |avg| * volume.real E ≤
        |∫ x in E, W1p.value φ x| + Real.sqrt (volume.real E) * ‖d‖ := by
    have hsplit : volume.real E * avg = (∫ x in E, W1p.value φ x) - ∫ x in E, d x := by linarith
    calc
      |avg| * volume.real E = |volume.real E * avg| := by
        rw [abs_mul, abs_of_pos hvolE_pos, mul_comm]
      _ = |(∫ x in E, W1p.value φ x) - ∫ x in E, d x| := by rw [hsplit]
      _ ≤ |∫ x in E, W1p.value φ x| + |∫ x in E, d x| := abs_sub _ _
      _ ≤ |∫ x in E, W1p.value φ x| + Real.sqrt (volume.real E) * ‖d‖ :=
        add_le_add le_rfl (abs_setIntegral_le_sqrt_measureReal_mul_norm hΩ.measure_lt_top hE_sub d)
  have havg_le :
      |avg| ≤ |∫ x in E, W1p.value φ x| / ι + (1 / Real.sqrt ι) * ‖d‖ := by
    have hdiv :
        |avg| ≤
          (|∫ x in E, W1p.value φ x| + Real.sqrt (volume.real E) * ‖d‖) / volume.real E :=
      (le_div_iff₀ hvolE_pos).mpr havg_mul_le
    have hterm1 : |∫ x in E, W1p.value φ x| / volume.real E ≤ |∫ x in E, W1p.value φ x| / ι :=
      div_le_div_of_nonneg_left (abs_nonneg _) hι hE_vol
    have hsqrt_div : Real.sqrt (volume.real E) / volume.real E = 1 / Real.sqrt (volume.real E) := by
      have hsq : Real.sqrt (volume.real E) * Real.sqrt (volume.real E) = volume.real E :=
        Real.mul_self_sqrt hvolE_pos.le
      have hne : Real.sqrt (volume.real E) ≠ 0 := (Real.sqrt_pos.mpr hvolE_pos).ne'
      field_simp [hne, hvolE_pos.ne']
      linarith
    have hterm2 :
        Real.sqrt (volume.real E) * ‖d‖ / volume.real E ≤ (1 / Real.sqrt ι) * ‖d‖ := by
      rw [mul_div_right_comm, hsqrt_div]
      exact mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hι) (Real.sqrt_le_sqrt hE_vol))
        (norm_nonneg d)
    calc
      |avg| ≤ |∫ x in E, W1p.value φ x| / volume.real E +
          Real.sqrt (volume.real E) * ‖d‖ / volume.real E := by
        simpa [add_div] using hdiv
      _ ≤ |∫ x in E, W1p.value φ x| / ι + (1 / Real.sqrt ι) * ‖d‖ := add_le_add hterm1 hterm2
  have htri : ‖W1p.value φ‖ ≤ ‖d‖ + |avg| * Real.sqrt M := by
    have heq : W1p.value φ = d + c := by simp [d]
    rw [heq]
    calc
      ‖d + c‖ ≤ ‖d‖ + ‖c‖ := norm_add_le d c
      _ = ‖d‖ + |avg| * Real.sqrt M := by
        rw [norm_lp_const_eq_abs_mul_sqrt avg]
  have hbound :
      ‖W1p.value φ‖ ≤
        (1 + Real.sqrt M / Real.sqrt ι) * Cpw * ‖W1p.gradient φ‖ +
          (Real.sqrt M / ι) * |∫ x in E, W1p.value φ x| := by
    have hmul_avg := mul_le_mul_of_nonneg_right havg_le (Real.sqrt_nonneg M)
    have hcoef_nn : 0 ≤ 1 + Real.sqrt M / Real.sqrt ι := by positivity
    have hstep1 :
        ‖W1p.value φ‖ ≤
          (1 + Real.sqrt M / Real.sqrt ι) * ‖d‖ +
            (Real.sqrt M / ι) * |∫ x in E, W1p.value φ x| := by
      have hring :
          ‖d‖ + (|∫ x in E, W1p.value φ x| / ι + (1 / Real.sqrt ι) * ‖d‖) * Real.sqrt M =
            (1 + Real.sqrt M / Real.sqrt ι) * ‖d‖ +
              (Real.sqrt M / ι) * |∫ x in E, W1p.value φ x| := by ring
      linarith
    have hstep2 :
        (1 + Real.sqrt M / Real.sqrt ι) * ‖d‖ ≤
          (1 + Real.sqrt M / Real.sqrt ι) * Cpw * ‖W1p.gradient φ‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hd_pw hcoef_nn
    linarith
  exact hbound.trans (add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))

/-- **Squared localized Poincaré inequality in `W^{1,2}(Ω)` on smooth connected domains**:
for every `n ≥ 2`, every smooth connected domain `Ω ⊆ ℝⁿ`, and every `ι > 0`, there exists
`C > 0` such that for every subset `E ⊆ Ω` with `ι ≤ volume.real E` and every
`φ ∈ W^{1,2}(Ω)`, `‖φ‖_{L²(Ω)}² ≤ C ‖∇φ‖_{L²(Ω)}² + C |∫_E φ|²`. -/
theorem exists_localized_poincare_w1p_sq_smoothDomain (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ι : ℝ} (hι : 0 < ι) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {E : Set (EuclideanSpace ℝ (Fin n))},
        E ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        ι ≤ volume.real E →
        ∀ φ : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2,
          ‖W1p.value φ‖ ^ 2 ≤
            C * ‖W1p.gradient φ‖ ^ 2 + C * |∫ x in E, W1p.value φ x| ^ 2 := by
  obtain ⟨C₁, hC₁_pos, hLP⟩ := exists_localized_poincare_w1p_smoothDomain hn hΩ hι
  refine ⟨2 * C₁ ^ 2, by positivity, fun {E} hE_sub hE_vol φ ↦ ?_⟩
  have h1 := hLP hE_sub hE_vol φ
  nlinarith [norm_nonneg (W1p.value φ),
    sq_nonneg (C₁ * ‖W1p.gradient φ‖ - C₁ * |∫ x in E, W1p.value φ x|)]

end LocalizedPoincareW1p

/-! ### Section 2: Classical `C¹(closure Ω)` Bridge and Squared Localized Poincaré Inequality -/

section LocalizedPoincareClassical

variable {n : ℕ}

/-- Any function `φ` that is continuous on `closure Ω`, differentiable on the open bounded set `Ω`,
and has continuous gradient on `closure Ω` is represented by an element `U ∈ W^{1,2}(Ω)` whose
value and weak gradient agree with `φ` and `gradient φ` almost everywhere on `Ω`. -/
theorem exists_w1p_of_continuousOn_closure_differentiableOn
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_cont : ContinuousOn φ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hφ_diff : DifferentiableOn ℝ φ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hφ_grad : ContinuousOn (gradient φ) (closure (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∃ U : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2,
      (W1p.value U : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] φ ∧
      (W1p.gradient U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] gradient φ := by
  have hfderiv_eq : fderiv ℝ φ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) ∘ gradient φ := by
    funext x
    simp [gradient]
  have hfderiv_cont :
      ContinuousOn (fderiv ℝ φ) (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hfderiv_eq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp_continuousOn
      (hφ_grad.mono subset_closure)
  have hφ_cd : ContDiffOn ℝ 1 φ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen Ω.isOpen]
    refine ⟨hφ_diff, by simp, ?_⟩
    simpa [contDiffOn_zero] using hfderiv_cont
  have hφ_mem : MemLp φ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    hφ_cont.memLp_restrict_of_subset_isCompact hΩ.isCompact_closure Ω.isOpen.measurableSet
      subset_closure 2
  have hgrad_mem : MemLp (gradient φ) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    hφ_grad.memLp_restrict_of_subset_isCompact hΩ.isCompact_closure Ω.isOpen.measurableSet
      subset_closure 2
  exact W1p.exists_value_gradient_ae_eq_of_contDiffOn hφ_cd hφ_mem hgrad_mem

/-- **Squared localized Poincaré inequality for classical `C¹(closure Ω)` functions**:
for every `n ≥ 2`, every smooth connected domain `Ω ⊆ ℝⁿ`, and every `ι > 0`, there exists
`C > 0` such that for every subset `E ⊆ Ω` with `ι ≤ volume.real E` and every
`φ ∈ C¹(closure Ω)`,
`∫_Ω φ² ≤ C ∫_Ω ‖∇φ‖² + C |∫_E φ|²`. -/
theorem exists_localized_poincare_sq_smoothDomain (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ι : ℝ} (hι : 0 < ι) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {E : Set (EuclideanSpace ℝ (Fin n))},
        E ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        ι ≤ volume.real E →
        ∀ {φ : EuclideanSpace ℝ (Fin n) → ℝ},
          ContinuousOn φ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
          DifferentiableOn ℝ φ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
          ContinuousOn (gradient φ) (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (φ x) ^ 2 ≤
            C * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖gradient φ x‖ ^ 2) +
              C * |∫ x in E, φ x| ^ 2 := by
  obtain ⟨C, hC_pos, hLP⟩ := exists_localized_poincare_w1p_sq_smoothDomain hn hΩ hι
  refine ⟨C, hC_pos, fun {E} hE_sub hE_vol {φ} hφ_cont hφ_diff hφ_grad ↦ ?_⟩
  obtain ⟨U, hU_val, hU_grad⟩ :=
    exists_w1p_of_continuousOn_closure_differentiableOn hΩ.isBounded hφ_cont hφ_diff hφ_grad
  have hval_sq :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (φ x) ^ 2 = ‖W1p.value U‖ ^ 2 := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq U]
    exact integral_congr_ae (hU_val.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  have hgrad_sq :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖gradient φ x‖ ^ 2 = ‖W1p.gradient U‖ ^ 2 := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq U]
    exact integral_congr_ae (hU_grad.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  have hE_int : ∫ x in E, φ x = ∫ x in E, W1p.value U x :=
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hE_sub hU_val.symm)
  rw [hval_sq, hgrad_sq, hE_int]
  exact hLP hE_sub hE_vol U

/-- **Squared localized Poincaré inequality for `C¹(closure Ω)` functions** stated with the
`ENNReal` measure lower bound `ENNReal.ofReal ι ≤ volume E`. -/
theorem exists_localized_poincare_sq_smoothDomain_of_measure_ge (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ι : ℝ} (hι : 0 < ι) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {E : Set (EuclideanSpace ℝ (Fin n))},
        E ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        ENNReal.ofReal ι ≤ volume E →
        ∀ {φ : EuclideanSpace ℝ (Fin n) → ℝ},
          ContinuousOn φ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
          DifferentiableOn ℝ φ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
          ContinuousOn (gradient φ) (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (φ x) ^ 2 ≤
            C * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖gradient φ x‖ ^ 2) +
              C * |∫ x in E, φ x| ^ 2 := by
  obtain ⟨C, hC_pos, hLP⟩ := exists_localized_poincare_sq_smoothDomain hn hΩ hι
  refine ⟨C, hC_pos, fun {E} hE_sub hE_vol {φ} hφ_cont hφ_diff hφ_grad ↦ ?_⟩
  have hE_ne_top : volume E ≠ ⊤ := (lt_of_le_of_lt (measure_mono hE_sub) hΩ.measure_lt_top).ne
  have hE_real : ι ≤ volume.real E := (ENNReal.ofReal_le_iff_le_toReal hE_ne_top).mp hE_vol
  exact hLP hE_sub hE_real hφ_cont hφ_diff hφ_grad

end LocalizedPoincareClassical

/-! ### Section 3: Gagliardo–Nirenberg `L²`–`H¹`–`L¹` Interpolation on Smooth Bounded Domains -/

section GagliardoNirenbergL2H1L1

variable {n : ℕ}

/-- Subadditivity of `x ↦ x ^ θ` on `[0, ∞)` for `0 < θ ≤ 1`. -/
private theorem rpow_add_le_add_rpow_of_nonneg {a b θ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1) :
    (a + b) ^ θ ≤ a ^ θ + b ^ θ := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    rw [ha0, hb0, add_zero, Real.zero_rpow hθ_pos.ne', add_zero]
  · have hstep : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 → u ≤ u ^ θ := fun {u} hu hu1 ↦ by
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · rw [Real.zero_rpow hθ_pos.ne']
      · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 hθ_le
    have hu : a / (a + b) ≤ (a / (a + b)) ^ θ :=
      hstep (div_nonneg ha hab_pos.le) ((div_le_one hab_pos).mpr (by linarith))
    have hv : b / (a + b) ≤ (b / (a + b)) ^ θ :=
      hstep (div_nonneg hb hab_pos.le) ((div_le_one hab_pos).mpr (by linarith))
    have hsum1 : a / (a + b) + b / (a + b) = 1 := by
      rw [← add_div, div_self hab_pos.ne']
    have h1 : 1 ≤ (a ^ θ + b ^ θ) / (a + b) ^ θ := by
      rw [add_div, ← Real.div_rpow ha hab_pos.le, ← Real.div_rpow hb hab_pos.le]
      linarith
    exact (one_le_div (Real.rpow_pos_of_pos hab_pos θ)).mp h1

/-- **Gagliardo–Nirenberg `L²`–`H¹`–`L¹` interpolation inequality on smooth bounded domains**:
for every `n ≥ 2` and every smooth bounded domain `Ω ⊆ ℝⁿ`, there exists `C > 0` such that
every `φ ∈ C¹(closure Ω)` satisfies
`∫_Ω φ² ≤ C (∫_Ω ‖∇φ‖²)^{n/(n+2)} (∫_Ω |φ|)^{4/(n+2)} + C (∫_Ω |φ|)²`. -/
theorem exists_gagliardoNirenberg_l2_h1_l1_smoothDomain (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn φ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
        DifferentiableOn ℝ φ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        ContinuousOn (gradient φ) (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (φ x) ^ 2 ≤
          C * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖gradient φ x‖ ^ 2) ^
              ((n : ℝ) / ((n : ℝ) + 2)) *
            (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |φ x|) ^
              (4 / ((n : ℝ) + 2)) +
          C * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |φ x|) ^ 2 := by
  obtain ⟨CN, hCN_pos, hNash⟩ := nash_inequality_smoothDomain hn hΩ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnp2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  let θ : ℝ := (n : ℝ) / ((n : ℝ) + 2)
  have hθ_pos : 0 < θ := div_pos hn_pos hnp2_pos
  have hθ_le : θ ≤ 1 := (div_le_one hnp2_pos).mpr (by linarith)
  let p : ℝ := ((n : ℝ) + 2) / (n : ℝ)
  let q : ℝ := ((n : ℝ) + 2) / 2
  have hp_pos : 0 < p := div_pos hnp2_pos hn_pos
  have hq_pos : 0 < q := by positivity
  have hpq : p.HolderConjugate q := by
    refine ⟨?_, hp_pos, hq_pos⟩
    dsimp only [p, q]
    field_simp [hn_pos.ne', hnp2_pos.ne']
  let B : ℝ := (p / 2) ^ (1 / p)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (by positivity) _
  let A : ℝ := CN ^ θ / B
  have hA_pos : 0 < A := div_pos (Real.rpow_pos_of_pos hCN_pos _) hB_pos
  let C : ℝ := max (2 * CN ^ θ) (2 * A ^ q / q)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {φ} hφ_cont hφ_diff hφ_grad ↦ ?_⟩
  let I₂ : ℝ := ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (φ x) ^ 2
  let I₁ : ℝ := ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |φ x|
  let Id : ℝ := ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖gradient φ x‖ ^ 2
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ abs_nonneg _
  have hId_nn : 0 ≤ Id := integral_nonneg fun _ ↦ sq_nonneg _
  change I₂ ≤ C * Id ^ θ * I₁ ^ (4 / ((n : ℝ) + 2)) + C * I₁ ^ 2
  have h1 : I₂ ^ (1 + 2 / (n : ℝ)) ≤ CN * I₁ ^ (4 / (n : ℝ)) * (Id + I₂) :=
    hNash hφ_cont hφ_diff hφ_grad
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hI₂_nn _) h1 hθ_pos.le
  have hlhs_exp : (1 + 2 / (n : ℝ)) * θ = 1 := by
    dsimp only [θ]; field_simp [hn_pos.ne', hnp2_pos.ne']
  have hI1_exp : (4 / (n : ℝ)) * θ = 4 / ((n : ℝ) + 2) := by
    dsimp only [θ]; field_simp [hn_pos.ne', hnp2_pos.ne']
  rw [← Real.rpow_mul hI₂_nn, hlhs_exp, Real.rpow_one,
    Real.mul_rpow (mul_nonneg hCN_pos.le (Real.rpow_nonneg hI₁_nn _)) (add_nonneg hId_nn hI₂_nn),
    Real.mul_rpow hCN_pos.le (Real.rpow_nonneg hI₁_nn _),
    ← Real.rpow_mul hI₁_nn, hI1_exp] at hpow
  have hsub : (Id + I₂) ^ θ ≤ Id ^ θ + I₂ ^ θ :=
    rpow_add_le_add_rpow_of_nonneg hId_nn hI₂_nn hθ_pos hθ_le
  have hsplit :
      I₂ ≤ CN ^ θ * I₁ ^ (4 / ((n : ℝ) + 2)) * Id ^ θ +
        CN ^ θ * I₁ ^ (4 / ((n : ℝ) + 2)) * I₂ ^ θ := by
    have hmul := mul_le_mul_of_nonneg_left hsub
      (mul_nonneg (Real.rpow_nonneg hCN_pos.le θ) (Real.rpow_nonneg hI₁_nn (4 / ((n : ℝ) + 2))))
    linarith
  have hyoung :
      CN ^ θ * I₁ ^ (4 / ((n : ℝ) + 2)) * I₂ ^ θ ≤ (1 / 2) * I₂ + (A ^ q / q) * I₁ ^ 2 := by
    have hx_nn : 0 ≤ B * I₂ ^ θ := mul_nonneg hB_pos.le (Real.rpow_nonneg hI₂_nn _)
    have hy_nn : 0 ≤ A * I₁ ^ (4 / ((n : ℝ) + 2)) :=
      mul_nonneg hA_pos.le (Real.rpow_nonneg hI₁_nn _)
    have hy := Real.young_inequality_of_nonneg hx_nn hy_nn hpq
    have hprod_eq :
        (B * I₂ ^ θ) * (A * I₁ ^ (4 / ((n : ℝ) + 2))) =
          CN ^ θ * I₁ ^ (4 / ((n : ℝ) + 2)) * I₂ ^ θ := by
      have hBA : B * A = CN ^ θ := mul_div_cancel₀ _ hB_pos.ne'
      calc
        (B * I₂ ^ θ) * (A * I₁ ^ (4 / ((n : ℝ) + 2))) =
            (B * A) * I₁ ^ (4 / ((n : ℝ) + 2)) * I₂ ^ θ := by ring
        _ = CN ^ θ * I₁ ^ (4 / ((n : ℝ) + 2)) * I₂ ^ θ := by rw [hBA]
    have hterm1 : (B * I₂ ^ θ) ^ p / p = (1 / 2) * I₂ := by
      have hBp : B ^ p = p / 2 := by
        dsimp only [B]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      have hθp : θ * p = 1 := by
        dsimp only [θ, p]; field_simp [hn_pos.ne', hnp2_pos.ne']
      rw [Real.mul_rpow hB_pos.le (Real.rpow_nonneg hI₂_nn _), hBp, ← Real.rpow_mul hI₂_nn,
        hθp, Real.rpow_one]
      field_simp [hp_pos.ne']
    have hterm2 : (A * I₁ ^ (4 / ((n : ℝ) + 2))) ^ q / q = (A ^ q / q) * I₁ ^ 2 := by
      have hq4 : 4 / ((n : ℝ) + 2) * q = 2 := by
        dsimp only [q]; field_simp [hnp2_pos.ne']; ring
      rw [Real.mul_rpow hA_pos.le (Real.rpow_nonneg hI₁_nn _), ← Real.rpow_mul hI₁_nn,
        hq4, Real.rpow_two]
      ring
    rw [hprod_eq, hterm1, hterm2] at hy
    exact hy
  have hfinal :
      I₂ ≤ (2 * CN ^ θ) * Id ^ θ * I₁ ^ (4 / ((n : ℝ) + 2)) + (2 * A ^ q / q) * I₁ ^ 2 := by
    have h1' :
        2 * (CN ^ θ * I₁ ^ (4 / ((n : ℝ) + 2)) * Id ^ θ) =
          (2 * CN ^ θ) * Id ^ θ * I₁ ^ (4 / ((n : ℝ) + 2)) := by ring
    have h2' : 2 * (A ^ q / q * I₁ ^ 2) = (2 * A ^ q / q) * I₁ ^ 2 := by ring
    linarith
  have h1_le : (2 * CN ^ θ) * Id ^ θ * I₁ ^ (4 / ((n : ℝ) + 2)) ≤
      C * Id ^ θ * I₁ ^ (4 / ((n : ℝ) + 2)) := by
    have hprod_nn : 0 ≤ Id ^ θ * I₁ ^ (4 / ((n : ℝ) + 2)) :=
      mul_nonneg (Real.rpow_nonneg hId_nn _) (Real.rpow_nonneg hI₁_nn _)
    have hm := mul_le_mul_of_nonneg_right (le_max_left (2 * CN ^ θ) (2 * A ^ q / q)) hprod_nn
    simpa [C, mul_assoc] using hm
  have h2_le : (2 * A ^ q / q) * I₁ ^ 2 ≤ C * I₁ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_right (2 * CN ^ θ) (2 * A ^ q / q)) (sq_nonneg _)
  linarith

end GagliardoNirenbergL2H1L1

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness on the 2D open unit ball**: `Ω = Metric.ball 0 1 ⊆ ℝ²` is a smooth
connected domain, and the coordinate function `φ(x) = x 0` satisfies all `C¹(closure Ω)`
hypotheses with strictly positive `L²(Ω)` integral `0 < ∫_Ω (φ x)²`. -/
theorem localized_poincare_nonvacuity_unitBall_fin2 :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ContinuousOn φ (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      DifferentiableOn ℝ φ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ContinuousOn (gradient φ) (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), (φ x) ^ 2 := by
  dsimp only
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩
  let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hφ_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) = p := rfl
  have hgrad_const :
      gradient (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) =
        fun _ ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm p := by
    rw [hφ_eq]
    exact gradient_eq fun _ ↦ hasGradientAt_iff_hasFDerivAt.mpr (by simpa using p.hasFDerivAt)
  refine ⟨isSmoothConnectedDomain_ball 0 zero_lt_one,
    p.continuous.continuousOn,
    p.differentiable.differentiableOn,
    by rw [hgrad_const]; exact continuousOn_const, ?_⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 / 2)
  have hx₀_ball : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp only [x₀, Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs]
    norm_num
  have hsq_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2) :=
    p.continuous.pow 2
  have hU_open : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
      {x : EuclideanSpace ℝ (Fin 2) | (1 / 16 : ℝ) < (x 0) ^ 2}) :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const hsq_cont)
  have hU_ne : (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
      {x : EuclideanSpace ℝ (Fin 2) | (1 / 16 : ℝ) < (x 0) ^ 2}).Nonempty := by
    refine ⟨x₀, hx₀_ball, ?_⟩
    simp only [Set.mem_ofPred_eq, x₀, PiLp.ofLp_single, Pi.single_eq_same]
    norm_num
  have hU_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
      {x : EuclideanSpace ℝ (Fin 2) | (1 / 16 : ℝ) < (x 0) ^ 2}) :=
    ENNReal.toReal_pos (hU_open.measure_pos volume hU_ne).ne'
      (lt_of_le_of_lt (measure_mono Set.inter_subset_left) Metric.isBounded_ball.measure_lt_top).ne
  have hsq_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) volume :=
    (hsq_cont.continuousOn.integrableOn_compact
      Metric.isBounded_ball.isCompact_closure).mono_set subset_closure
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 / 16 : ℝ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
        {x : EuclideanSpace ℝ (Fin 2) | (1 / 16 : ℝ) < (x 0) ^ 2}) volume :=
    integrableOn_const
      (hs := (lt_of_le_of_lt (measure_mono Set.inter_subset_left)
        Metric.isBounded_ball.measure_lt_top).ne)
  have hlow :
      (1 / 16 : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
          {x : EuclideanSpace ℝ (Fin 2) | (1 / 16 : ℝ) < (x 0) ^ 2}) ≤
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, (x 0) ^ 2 := by
    calc
      (1 / 16 : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
            {x : EuclideanSpace ℝ (Fin 2) | (1 / 16 : ℝ) < (x 0) ^ 2})
          = ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
              {x : EuclideanSpace ℝ (Fin 2) | (1 / 16 : ℝ) < (x 0) ^ 2}, (1 / 16 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
            {x : EuclideanSpace ℝ (Fin 2) | (1 / 16 : ℝ) < (x 0) ^ 2}, (x 0) ^ 2 :=
        setIntegral_mono_on hconst_int (hsq_int.mono_set Set.inter_subset_left)
          hU_open.measurableSet fun x hx ↦ le_of_lt hx.2
      _ ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, (x 0) ^ 2 :=
        setIntegral_mono_set hsq_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          Set.inter_subset_left.eventuallySubset
  exact lt_of_lt_of_le (mul_pos (by norm_num) hU_pos) hlow

/-- **Sharpness witness for the measure lower bound `0 < ι`**: on the 2D open unit ball `Ω`,
taking `E = ∅` and the constant function `φ ≡ 1` gives `∇φ = 0` and `∫_E φ = 0`, while
`∫_Ω φ² = volume.real Ω > 0`, refuting the localized Poincaré inequality for every `C : ℝ`. -/
theorem not_localized_poincare_of_empty_subset_unitBall_fin2 :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩
    ¬ ∃ C : ℝ, ∀ {E : Set (EuclideanSpace ℝ (Fin 2))},
      MeasurableSet E → E ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
      ∀ {φ : EuclideanSpace ℝ (Fin 2) → ℝ},
        ContinuousOn φ (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) →
        DifferentiableOn ℝ φ (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
        ContinuousOn (gradient φ) (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) →
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), (φ x) ^ 2 ≤
          C * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖gradient φ x‖ ^ 2) +
            C * |∫ x in E, φ x| ^ 2 := by
  dsimp only
  rintro ⟨C, hC⟩
  have hgrad1 : gradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) = fun _ ↦ 0 := by
    funext x; simp [gradient]
  have hineq := hC MeasurableSet.empty (Set.empty_subset _)
    (φ := fun _ ↦ (1 : ℝ)) continuousOn_const (differentiableOn_const (1 : ℝ))
    (by rw [hgrad1]; exact continuousOn_const)
  rw [hgrad1] at hineq
  simp only [Opens.coe_mk, one_pow, norm_zero, zero_pow two_ne_zero, setIntegral_const,
    smul_eq_mul, mul_one, integral_zero, mul_zero, Measure.restrict_empty, integral_zero_measure,
    abs_zero, add_zero] at hineq
  have hpos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  linarith

/-- **Sharpness witness for connectedness**: on the disconnected smooth bounded domain
`Ω = B(0, 1) ∪ B(4 e₀, 1) ⊆ ℝ²`, the subset `E = B(0, 1) ⊆ Ω` has strictly positive measure,
yet no constant `C : ℝ` satisfies the localized Poincaré inequality for all `C¹(closure Ω)`
functions (refuted by `φ = 0` on `B(0, 1)` and `φ = 1` on `B(4 e₀, 1)`). -/
theorem not_localized_poincare_of_disconnected_twoBalls_fin2 :
    let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 4
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∪ Metric.ball p 1,
        Metric.isOpen_ball.union Metric.isOpen_ball⟩
    let E : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      MeasurableSet E ∧ E ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧ 0 < volume.real E ∧
      ¬ ∃ C : ℝ, ∀ {φ : EuclideanSpace ℝ (Fin 2) → ℝ},
        ContinuousOn φ (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) →
        DifferentiableOn ℝ φ (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
        ContinuousOn (gradient φ) (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) →
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), (φ x) ^ 2 ≤
          C * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖gradient φ x‖ ^ 2) +
            C * |∫ x in E, φ x| ^ 2 := by
  dsimp only
  let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 4
  let U₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  let U₂ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball p 1
  have hU₁_pos : 0 < volume.real U₁ :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  have hU₂_pos : 0 < volume.real U₂ :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  refine ⟨isSmoothBoundedDomain_twoDisjointBalls_fin2, Metric.isOpen_ball.measurableSet,
    Set.subset_union_left, hU₁_pos, ?_⟩
  rintro ⟨C, hC⟩
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if x 0 < 2 then 0 else 1
  have hlt2_cl1 : ∀ x ∈ closure U₁, x 0 < 2 := fun x hx ↦ by
    have hnorm : ‖x‖ ≤ 1 := by
      simpa [dist_zero_right] using Metric.closure_ball_subset_closedBall hx
    have hcoord : |x 0| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2)
    linarith [(abs_le.mp (hcoord.trans hnorm)).2]
  have hgt2_cl2 : ∀ x ∈ closure U₂, 2 < x 0 := fun x hx ↦ by
    have hnorm : ‖x - p‖ ≤ 1 := by
      simpa [dist_eq_norm] using Metric.closure_ball_subset_closedBall hx
    have hcoord : |x 0 - 4| ≤ ‖x - p‖ := by
      have h := PiLp.norm_apply_le (x - p) (0 : Fin 2)
      simpa [p, Real.norm_eq_abs] using h
    linarith [(abs_le.mp (hcoord.trans hnorm)).1]
  have hloc_const : ∀ x ∈ closure (U₁ ∪ U₂),
      (φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ)) ∨ (φ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ)) := fun x hx ↦ by
    rw [closure_union] at hx
    rcases hx with hx1 | hx2
    · left
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | y 0 < 2} :=
        isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const
      filter_upwards [hopen.mem_nhds (hlt2_cl1 x hx1)] with y hy
      simp [φ, show y 0 < 2 from hy]
    · right
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | 2 < y 0} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
      filter_upwards [hopen.mem_nhds (hgt2_cl2 x hx2)] with y hy
      simp [φ, not_lt.mpr (le_of_lt (show 2 < y 0 from hy))]
  have hφ_cont : ContinuousOn φ (closure (U₁ ∪ U₂)) := fun x hx ↦ by
    rcases hloc_const x hx with h0 | h1
    · exact (continuousAt_const.congr h0.symm).continuousWithinAt
    · exact (continuousAt_const.congr h1.symm).continuousWithinAt
  have hφ_diff : DifferentiableOn ℝ φ (U₁ ∪ U₂) := fun x hx ↦ by
    rcases hloc_const x (subset_closure hx) with h0 | h1
    · exact ((differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq h0).differentiableWithinAt
    · exact ((differentiableAt_const (1 : ℝ)).congr_of_eventuallyEq h1).differentiableWithinAt
  have hgrad_zero : ∀ x ∈ closure (U₁ ∪ U₂), gradient φ x = 0 := fun x hx ↦ by
    rcases hloc_const x hx with h0 | h1
    · simp [gradient, h0.fderiv_eq]
    · simp [gradient, h1.fderiv_eq]
  have hgrad_cont : ContinuousOn (gradient φ) (closure (U₁ ∪ U₂)) :=
    continuousOn_const.congr hgrad_zero
  have hineq :
      ∫ x in U₁ ∪ U₂, (φ x) ^ 2 ≤
        C * (∫ x in U₁ ∪ U₂, ‖gradient φ x‖ ^ 2) + C * |∫ x in U₁, φ x| ^ 2 :=
    hC hφ_cont hφ_diff hgrad_cont
  have hgrad_int : ∫ x in U₁ ∪ U₂, ‖gradient φ x‖ ^ 2 = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [hgrad_zero x (subset_closure hx), norm_zero, zero_pow two_ne_zero]
  have hE_int : ∫ x in U₁, φ x = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    simp [φ, hlt2_cl1 x (subset_closure hx)]
  have hφ_sq_int : IntegrableOn (fun x ↦ (φ x) ^ 2) (U₁ ∪ U₂) volume :=
    ((hφ_cont.pow 2).integrableOn_compact
      isSmoothBoundedDomain_twoDisjointBalls_fin2.isCompact_closure).mono_set subset_closure
  have hL2_ge : volume.real U₂ ≤ ∫ x in U₁ ∪ U₂, (φ x) ^ 2 := by
    calc
      volume.real U₂ = ∫ _ in U₂, (1 : ℝ) := by rw [setIntegral_const, smul_eq_mul, mul_one]
      _ = ∫ x in U₂, (φ x) ^ 2 := by
        refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
        simp [φ, not_lt.mpr (le_of_lt (hgt2_cl2 x (subset_closure hx)))]
      _ ≤ ∫ x in U₁ ∪ U₂, (φ x) ^ 2 :=
        setIntegral_mono_set hφ_sq_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          Set.subset_union_right.eventuallySubset
  rw [hgrad_int, hE_int] at hineq
  simp only [mul_zero, abs_zero, zero_pow two_ne_zero, add_zero] at hineq
  linarith

end Witnesses

end TauCeti.PDE
