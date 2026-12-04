module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiTilt

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Dyadic Time Derivative, Iterated Tilted Pullback, and Abel Summation

Defines the dyadic $t$-derivative recursion `parisiDyadicDt` for
`t ↦ parisiDyadicBackward (Function.update β p (Real.sqrt t)) ζ n m x`, establishes its
exact `HasDerivWithinAt` on `Set.Ici 0`, defines the iterated tilted Markov pullback
`parisiTiltPullback`, and proves the Abel summation identity expressing `parisiDyadicDt`
in terms of squared-gradient pullbacks.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section ParisiDyadicTimeDerivative

/-- Recursive dyadic $t$-derivative of
`t ↦ parisiDyadicBackward (Function.update β p (Real.sqrt t)) ζ n m x`. -/
noncomputable def parisiDyadicDt (β : ℕ → ℝ) (p : ℕ) (ζ : ParisiMeasure) (t : ℝ)
    (n : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | m + 1 =>
    if m < 2 ^ n then
      let r : ℕ := 2 ^ n - 1 - m
      let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
      let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
      let βt := Function.update β p (Real.sqrt t)
      let α : ℝ := parisiCDF ζ qR
      let v : ℝ := pSpinCovDeriv βt qNext - pSpinCovDeriv βt qR
      let f := parisiDyadicBackward βt ζ n m
      let g := parisiDyadicBackward βt ζ n (m + 1)
      fun x ↦
        (1 / 2 : ℝ) * (p : ℝ) * (qNext ^ (p - 1) - qR ^ (p - 1)) *
          (deriv (deriv g) x + α * (deriv g x) ^ 2) +
          tiltStep α v f (parisiDyadicDt β p ζ t n m) x
    else
      parisiDyadicDt β p ζ t n m

lemma parisiDyadicDt_zero (β : ℕ → ℝ) (p : ℕ) (ζ : ParisiMeasure) (t : ℝ) (n : ℕ) (x : ℝ) :
    parisiDyadicDt β p ζ t n 0 x = 0 := rfl

lemma parisiDyadicDt_succ_lt (β : ℕ → ℝ) (p : ℕ) (ζ : ParisiMeasure) (t : ℝ) (n m : ℕ)
    (hm : m < 2 ^ n) (x : ℝ) :
    parisiDyadicDt β p ζ t n (m + 1) x =
      let r : ℕ := 2 ^ n - 1 - m
      let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
      let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
      let βt := Function.update β p (Real.sqrt t)
      let α : ℝ := parisiCDF ζ qR
      let v : ℝ := pSpinCovDeriv βt qNext - pSpinCovDeriv βt qR
      let f := parisiDyadicBackward βt ζ n m
      let g := parisiDyadicBackward βt ζ n (m + 1)
      (1 / 2 : ℝ) * (p : ℝ) * (qNext ^ (p - 1) - qR ^ (p - 1)) *
        (deriv (deriv g) x + α * (deriv g x) ^ 2) +
        tiltStep α v f (parisiDyadicDt β p ζ t n m) x := by
  dsimp only [parisiDyadicDt]
  split_ifs
  rfl

lemma parisiDyadicDt_succ_of_not_lt (β : ℕ → ℝ) (p : ℕ) (ζ : ParisiMeasure) (t : ℝ) (n m : ℕ)
    (hm : ¬ m < 2 ^ n) :
    parisiDyadicDt β p ζ t n (m + 1) = parisiDyadicDt β p ζ t n m := by
  dsimp only [parisiDyadicDt]
  split_ifs
  rfl

private lemma continuous_and_bounded_parisiDyadicDt {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (p : ℕ) (ζ : ParisiMeasure) (t : ℝ) (n m : ℕ) (hm : m ≤ 2 ^ n) :
    Continuous (parisiDyadicDt β p ζ t n m) ∧ ∃ B : ℝ, ∀ y, |parisiDyadicDt β p ζ t n m y| ≤ B := by
  let βt := Function.update β p (Real.sqrt t)
  have hadm := isAdmissiblePSpinWeights_update hβ p (Real.sqrt t)
  induction m with
  | zero =>
    refine ⟨by simp only [parisiDyadicDt]; exact continuous_const, 0, fun y ↦ ?_⟩
    simp [parisiDyadicDt_zero]
  | succ m ih =>
    have hlt : m < 2 ^ n := Nat.lt_of_succ_le hm
    obtain ⟨ih_cont, B, hB⟩ := ih hlt.le
    have hbd_g := hasParisiBounds_parisiDyadicBackward hadm ζ n (m + 1) hm
    have hg1_cont : Continuous (deriv (parisiDyadicBackward βt ζ n (m + 1))) :=
      ((contDiff_succ_iff_deriv (n := 2)).mp hbd_g.contDiff).2.2.continuous
    have hg2_cont : Continuous (deriv (deriv (parisiDyadicBackward βt ζ n (m + 1)))) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp
        ((contDiff_succ_iff_deriv (n := 2)).mp hbd_g.contDiff).2.2).2.2.continuous
    let r : ℕ := 2 ^ n - 1 - m
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    have hEq : parisiDyadicDt β p ζ t n (m + 1) = fun x ↦
        (1 / 2 : ℝ) * (p : ℝ) * (qNext ^ (p - 1) - qR ^ (p - 1)) *
          (deriv (deriv (parisiDyadicBackward βt ζ n (m + 1))) x +
            parisiCDF ζ qR * (deriv (parisiDyadicBackward βt ζ n (m + 1)) x) ^ 2) +
          tiltStep (parisiCDF ζ qR) (pSpinCovDeriv βt qNext - pSpinCovDeriv βt qR)
            (parisiDyadicBackward βt ζ n m) (parisiDyadicDt β p ζ t n m) x :=
      funext fun x ↦ parisiDyadicDt_succ_lt β p ζ t n m hlt x
    have hcont_succ : Continuous (parisiDyadicDt β p ζ t n (m + 1)) := by
      rw [hEq]
      refine (continuous_const.mul (hg2_cont.add (continuous_const.mul (hg1_cont.pow 2)))).add ?_
      exact continuous_tiltStep (parisiDyadicBackward_lipschitz_one βt ζ n m) ih_cont hB
    refine ⟨hcont_succ, (1 / 2 : ℝ) * (p : ℝ) * |qNext ^ (p - 1) - qR ^ (p - 1)| + |B|, fun y ↦ ?_⟩
    rw [parisiDyadicDt_succ_lt β p ζ t n m hlt y]
    have hg_le : |deriv (deriv (parisiDyadicBackward βt ζ n (m + 1))) y +
        parisiCDF ζ qR * (deriv (parisiDyadicBackward βt ζ n (m + 1)) y) ^ 2| ≤ 1 := by
      have h0 : 0 ≤ deriv (deriv (parisiDyadicBackward βt ζ n (m + 1))) y +
          parisiCDF ζ qR * (deriv (parisiDyadicBackward βt ζ n (m + 1)) y) ^ 2 :=
        add_nonneg (hbd_g.deriv2_nonneg y) (mul_nonneg (parisiCDF_nonnegGen ζ qR) (sq_nonneg _))
      have h1 : deriv (deriv (parisiDyadicBackward βt ζ n (m + 1))) y +
          parisiCDF ζ qR * (deriv (parisiDyadicBackward βt ζ n (m + 1)) y) ^ 2 ≤ 1 := by
        nlinarith [hbd_g.deriv2_le_one_sub_sq y, parisiCDF_le_oneGen ζ qR,
          sq_nonneg (deriv (parisiDyadicBackward βt ζ n (m + 1)) y)]
      exact abs_le.mpr ⟨by linarith, h1⟩
    have ht_le : |tiltStep (parisiCDF ζ qR) (pSpinCovDeriv βt qNext - pSpinCovDeriv βt qR)
        (parisiDyadicBackward βt ζ n m) (parisiDyadicDt β p ζ t n m) y| ≤ |B| :=
      abs_tiltStep_le (parisiDyadicBackward_lipschitz_one βt ζ n m)
        ih_cont (abs_nonneg B) (fun z ↦ (hB z).trans (le_abs_self B)) y
    refine (abs_add_le _ _).trans (add_le_add ?_ ht_le)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (Nat.cast_nonneg p)]
    calc (1 / 2 : ℝ) * (p : ℝ) * |qNext ^ (p - 1) - qR ^ (p - 1)| *
          |deriv (deriv (parisiDyadicBackward βt ζ n (m + 1))) y +
            parisiCDF ζ qR * (deriv (parisiDyadicBackward βt ζ n (m + 1)) y) ^ 2|
        ≤ (1 / 2 : ℝ) * (p : ℝ) * |qNext ^ (p - 1) - qR ^ (p - 1)| * 1 :=
          mul_le_mul_of_nonneg_left hg_le (by positivity)
      _ = _ := mul_one _

lemma continuous_parisiDyadicDt {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (p : ℕ) (ζ : ParisiMeasure) (t : ℝ) (n m : ℕ) (hm : m ≤ 2 ^ n) :
    Continuous (parisiDyadicDt β p ζ t n m) :=
  (continuous_and_bounded_parisiDyadicDt hβ p ζ t n m hm).1

lemma parisiDyadicDt_bounds {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (p : ℕ) (ζ : ParisiMeasure) (t : ℝ) (n m : ℕ) (hm : m ≤ 2 ^ n) (x : ℝ) :
    0 ≤ parisiDyadicDt β p ζ t n m x ∧
      parisiDyadicDt β p ζ t n m x ≤
        (1 / 2 : ℝ) * (p : ℝ) * (1 - (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)) := by
  let βt := Function.update β p (Real.sqrt t)
  have hadm := isAdmissiblePSpinWeights_update hβ p (Real.sqrt t)
  induction m generalizing x with
  | zero =>
    have hq1 : (((2 ^ n - 0 : ℕ) : ℝ) / (2 : ℝ) ^ n) = 1 := by simp
    simp only [parisiDyadicDt_zero, hq1, one_pow, sub_self, mul_zero, le_refl, and_self]
  | succ m ih =>
    have hlt : m < 2 ^ n := Nat.lt_of_succ_le hm
    set r : ℕ := 2 ^ n - 1 - m
    have hrSucc : r + 1 = 2 ^ n - m := by omega
    have hrEq : 2 ^ n - (m + 1) = r := by omega
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    have hqR0 : 0 ≤ qR := by positivity
    have hqLe : qR ≤ qNext := by dsimp only [qR, qNext]; gcongr; exact_mod_cast Nat.le_succ r
    have hpow_nn : 0 ≤ qNext ^ (p - 1) - qR ^ (p - 1) :=
      sub_nonneg.mpr (pow_le_pow_left₀ hqR0 hqLe _)
    have hbd_g := hasParisiBounds_parisiDyadicBackward hadm ζ n (m + 1) hm
    have hg0 : 0 ≤ deriv (deriv (parisiDyadicBackward βt ζ n (m + 1))) x +
        parisiCDF ζ qR * (deriv (parisiDyadicBackward βt ζ n (m + 1)) x) ^ 2 :=
      add_nonneg (hbd_g.deriv2_nonneg x) (mul_nonneg (parisiCDF_nonnegGen ζ qR) (sq_nonneg _))
    have hg1 : deriv (deriv (parisiDyadicBackward βt ζ n (m + 1))) x +
        parisiCDF ζ qR * (deriv (parisiDyadicBackward βt ζ n (m + 1)) x) ^ 2 ≤ 1 := by
      nlinarith [hbd_g.deriv2_le_one_sub_sq x, parisiCDF_le_oneGen ζ qR,
        sq_nonneg (deriv (parisiDyadicBackward βt ζ n (m + 1)) x)]
    let B := (1 / 2 : ℝ) * (p : ℝ) * (1 - qNext ^ (p - 1))
    have hqNext1 : qNext ≤ 1 := by
      dsimp only [qNext]; rw [div_le_one (by positivity)]; exact_mod_cast (by omega : r + 1 ≤ 2 ^ n)
    have hB0 : 0 ≤ B := by
      have h1 : qNext ^ (p - 1) ≤ 1 := pow_le_one₀ (hqR0.trans hqLe) hqNext1
      dsimp only [B]; nlinarith [Nat.cast_nonneg (α := ℝ) p]
    have hih_bd : ∀ y, |parisiDyadicDt β p ζ t n m y| ≤ B := fun y ↦ by
      have hy := ih hlt.le y
      rw [abs_of_nonneg hy.1]
      exact hy.2.trans_eq (by dsimp only [B, qNext]; rw [hrSucc])
    have ht_nn : 0 ≤ tiltStep (parisiCDF ζ qR)
        (pSpinCovDeriv βt qNext - pSpinCovDeriv βt qR)
        (parisiDyadicBackward βt ζ n m) (parisiDyadicDt β p ζ t n m) x :=
      tiltStep_nonneg (parisiDyadicBackward_lipschitz_one βt ζ n m) (fun y ↦ (ih hlt.le y).1) x
    have ht_le : tiltStep (parisiCDF ζ qR)
        (pSpinCovDeriv βt qNext - pSpinCovDeriv βt qR)
        (parisiDyadicBackward βt ζ n m) (parisiDyadicDt β p ζ t n m) x ≤ B :=
      (le_abs_self _).trans (abs_tiltStep_le (parisiDyadicBackward_lipschitz_one βt ζ n m)
        (continuous_parisiDyadicDt hβ p ζ t n m hlt.le) hB0 hih_bd x)
    rw [parisiDyadicDt_succ_lt β p ζ t n m hlt x, hrEq]
    refine ⟨add_nonneg (mul_nonneg (by positivity) hg0) ht_nn, ?_⟩
    have h1 : (1 / 2 : ℝ) * (p : ℝ) * (qNext ^ (p - 1) - qR ^ (p - 1)) *
        (deriv (deriv (parisiDyadicBackward βt ζ n (m + 1))) x +
          parisiCDF ζ qR * (deriv (parisiDyadicBackward βt ζ n (m + 1)) x) ^ 2) ≤
        (1 / 2 : ℝ) * (p : ℝ) * (qNext ^ (p - 1) - qR ^ (p - 1)) := by
      have hfac : 0 ≤ (1 / 2 : ℝ) * (p : ℝ) * (qNext ^ (p - 1) - qR ^ (p - 1)) := by positivity
      calc _ ≤ (1 / 2 : ℝ) * (p : ℝ) * (qNext ^ (p - 1) - qR ^ (p - 1)) * 1 :=
            mul_le_mul_of_nonneg_left hg1 hfac
        _ = _ := mul_one _
    calc (1 / 2 : ℝ) * (p : ℝ) * (qNext ^ (p - 1) - qR ^ (p - 1)) *
          (deriv (deriv (parisiDyadicBackward βt ζ n (m + 1))) x +
            parisiCDF ζ qR * (deriv (parisiDyadicBackward βt ζ n (m + 1)) x) ^ 2) +
          tiltStep (parisiCDF ζ qR) (pSpinCovDeriv βt qNext - pSpinCovDeriv βt qR)
            (parisiDyadicBackward βt ζ n m) (parisiDyadicDt β p ζ t n m) x
        ≤ (1 / 2 : ℝ) * (p : ℝ) * (qNext ^ (p - 1) - qR ^ (p - 1)) + B :=
          add_le_add h1 ht_le
      _ = (1 / 2 : ℝ) * (p : ℝ) * (1 - qR ^ (p - 1)) := by dsimp only [B]; ring

lemma abs_parisiDyadicDt_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (p : ℕ) (ζ : ParisiMeasure) (t : ℝ) (n m : ℕ) (hm : m ≤ 2 ^ n) (x : ℝ) :
    |parisiDyadicDt β p ζ t n m x| ≤ (1 / 2 : ℝ) * (p : ℝ) := by
  have h := parisiDyadicDt_bounds hβ p ζ t n m hm x
  rw [abs_of_nonneg h.1]
  have hq0 : 0 ≤ (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) := by positivity
  calc parisiDyadicDt β p ζ t n m x
      ≤ (1 / 2 : ℝ) * (p : ℝ) * (1 - (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)) := h.2
    _ ≤ (1 / 2 : ℝ) * (p : ℝ) * 1 := by gcongr; linarith
    _ = (1 / 2 : ℝ) * (p : ℝ) := mul_one _

private lemma hasDerivWithinAt_parisiStepOp_const_var {α v₀ L B : ℝ}
    (hα0 : 0 ≤ α) (_hv₀ : 0 ≤ v₀) (hL : 0 ≤ L) (hB : 0 ≤ B)
    {f : ℝ → ℝ → ℝ} {f' : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hf_lip : ∀ t ∈ Set.Ici (0 : ℝ), ∀ a b, |f t a - f t b| ≤ |a - b|)
    (hf_t_lip : ∀ t ∈ Set.Ici (0 : ℝ), ∀ y, |f t y - f t₀ y| ≤ L * |t - t₀|)
    (hf_diff : ∀ y, HasDerivWithinAt (fun t ↦ f t y) (f' y) (Set.Ici 0) t₀)
    (hf'_cont : Continuous f') (hf'_bd : ∀ y, |f' y| ≤ B) (x : ℝ) :
    HasDerivWithinAt (fun t ↦ parisiStepOp α v₀ (f t) x) (tiltStep α v₀ (f t₀) f' x)
      (Set.Ici 0) t₀ := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hcont₀ : Continuous (f t₀) := continuous_iff_continuousAt.mpr fun s ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun r hr ↦ (hf_lip t₀ ht₀ r s).trans_lt (by simpa [Real.dist_eq] using hr)⟩
  have hcont_t : ∀ t ∈ Set.Ici (0 : ℝ), Continuous (f t) := fun t ht ↦
    continuous_iff_continuousAt.mpr fun s ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun r hr ↦ (hf_lip t ht r s).trans_lt (by simpa [Real.dist_eq] using hr)⟩
  have hnhds : Set.Ico 0 (t₀ + 1) ∈ 𝓝[Set.Ici 0 \ {t₀}] t₀ := by
    refine mem_nhdsWithin.mpr ⟨Set.Iio (t₀ + 1), isOpen_Iio, by simp, fun t ht ↦ ?_⟩
    exact ⟨ht.2.1, ht.1⟩
  have hnhds_ne : (Set.Ico 0 (t₀ + 1) \ {t₀}) ∈ 𝓝[Set.Ici 0 \ {t₀}] t₀ := by
    refine mem_nhdsWithin.mpr ⟨Set.Iio (t₀ + 1), isOpen_Iio, by simp, fun t ht ↦ ?_⟩
    exact ⟨⟨ht.2.1, ht.1⟩, ht.2.2⟩
  rcases hα0.eq_or_lt with rfl | hαpos
  · rw [hasDerivWithinAt_iff_tendsto_slope]
    let G : ℝ → ℝ → ℝ := fun t z ↦
      (t - t₀)⁻¹ * (f t (x + z * Real.sqrt v₀) - f t₀ (x + z * Real.sqrt v₀))
    have htendG : Tendsto (fun t ↦ ∫ z, G t z ∂γ) (𝓝[Set.Ici 0 \ {t₀}] t₀)
        (𝓝 (∫ z, f' (x + z * Real.sqrt v₀) ∂γ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ L) ?_ ?_
        (integrable_const L) (ae_of_all _ fun z ↦ ?_)
      · filter_upwards [hnhds] with t ht
        have hm := ((hcont_t t ht.1).sub hcont₀).comp
          (by fun_prop : Continuous fun z ↦ x + z * Real.sqrt v₀)
        exact (continuous_const.mul hm).aestronglyMeasurable
      · filter_upwards [hnhds_ne] with t ht
        refine ae_of_all _ fun z ↦ ?_
        have hne : t - t₀ ≠ 0 := sub_ne_zero.mpr ht.2
        rw [Real.norm_eq_abs, abs_mul, abs_inv]
        calc |t - t₀|⁻¹ * |f t (x + z * Real.sqrt v₀) - f t₀ (x + z * Real.sqrt v₀)|
            ≤ |t - t₀|⁻¹ * (L * |t - t₀|) :=
              mul_le_mul_of_nonneg_left (hf_t_lip t ht.1.1 _) (inv_nonneg.mpr (abs_nonneg _))
          _ = L := by
              rw [mul_comm L _, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hne), one_mul]
      · exact hasDerivWithinAt_iff_tendsto_slope.mp (hf_diff (x + z * Real.sqrt v₀))
          |>.congr (fun t ↦ by simp only [slope_def_field, G]; ring)
    have heq_tilt : ∫ z, f' (x + z * Real.sqrt v₀) ∂γ = tiltStep 0 v₀ (f t₀) f' x := by
      rw [tiltStep_def, parisiTiltExpect_zero_alpha]
    rw [heq_tilt] at htendG
    refine htendG.congr' ?_
    filter_upwards [hnhds] with t ht
    have hint_t : Integrable (fun z ↦ f t (x + z * Real.sqrt v₀)) γ := by
      refine ((integrable_const |f t x|).add
        ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul
          (Real.sqrt v₀))).mono'
        ((hcont_t t ht.1).comp
          (by fun_prop : Continuous fun z ↦ x + z * Real.sqrt v₀)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
      have hd := hf_lip t ht.1 (x + z * Real.sqrt v₀) x
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v₀)] at hd
      linarith [abs_sub_abs_le_abs_sub (f t (x + z * Real.sqrt v₀)) (f t x)]
    have hint_0 : Integrable (fun z ↦ f t₀ (x + z * Real.sqrt v₀)) γ := by
      refine ((integrable_const |f t₀ x|).add
        ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul
          (Real.sqrt v₀))).mono'
        (hcont₀.comp
          (by fun_prop : Continuous fun z ↦ x + z * Real.sqrt v₀)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
      have hd := hf_lip t₀ ht₀ (x + z * Real.sqrt v₀) x
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v₀)] at hd
      linarith [abs_sub_abs_le_abs_sub (f t₀ (x + z * Real.sqrt v₀)) (f t₀ x)]
    simp only [G, slope_def_field, parisiStepOp_zero_left]
    rw [div_eq_inv_mul, ← integral_sub hint_t hint_0, ← integral_const_mul]
  · have hZ_deriv : HasDerivWithinAt (fun t ↦ parisiTiltZ α v₀ (f t) x)
        (∫ z, Real.exp (α * f t₀ (x + z * Real.sqrt v₀)) *
          (α * f' (x + z * Real.sqrt v₀)) ∂γ) (Set.Ici 0) t₀ := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      let G : ℝ → ℝ → ℝ := fun t z ↦
        (t - t₀)⁻¹ * (Real.exp (α * f t (x + z * Real.sqrt v₀)) -
          Real.exp (α * f t₀ (x + z * Real.sqrt v₀)))
      let bnd : ℝ → ℝ := fun z ↦
        (α * L * Real.exp (α * (|f t₀ x| + L * (t₀ + 1)))) *
          Real.exp (α * Real.sqrt v₀ * |z|)
      have hbm : Integrable bnd γ := (integrable_exp_mul_abs_gaussianReal _).const_mul _
      have htendG : Tendsto (fun t ↦ ∫ z, G t z ∂γ) (𝓝[Set.Ici 0 \ {t₀}] t₀)
          (𝓝 (∫ z, Real.exp (α * f t₀ (x + z * Real.sqrt v₀)) *
            (α * f' (x + z * Real.sqrt v₀)) ∂γ)) := by
        refine tendsto_integral_filter_of_dominated_convergence bnd ?_ ?_ hbm
          (ae_of_all _ fun z ↦ ?_)
        · filter_upwards [hnhds] with t ht
          have he₁ : Continuous fun z ↦ Real.exp (α * f t (x + z * Real.sqrt v₀)) :=
            Real.continuous_exp.comp (continuous_const.mul ((hcont_t t ht.1).comp
              (by fun_prop : Continuous fun z ↦ x + z * Real.sqrt v₀)))
          have he₀ : Continuous fun z ↦ Real.exp (α * f t₀ (x + z * Real.sqrt v₀)) :=
            Real.continuous_exp.comp (continuous_const.mul (hcont₀.comp
              (by fun_prop : Continuous fun z ↦ x + z * Real.sqrt v₀)))
          exact (continuous_const.mul (he₁.sub he₀)).aestronglyMeasurable
        · filter_upwards [hnhds_ne] with t ht
          refine ae_of_all _ fun z ↦ ?_
          have hne : t - t₀ ≠ 0 := sub_ne_zero.mpr ht.2
          have ht_le : |t - t₀| ≤ t₀ + 1 := by
            rw [abs_le]; constructor <;> linarith [ht.1.1, ht.1.2]
          let a := α * f t (x + z * Real.sqrt v₀)
          let b := α * f t₀ (x + z * Real.sqrt v₀)
          have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (s := Set.Icc (min a b) (max a b)) (f := Real.exp) (f' := Real.exp)
            (C := Real.exp (max a b))
            (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt)
            (fun u hu ↦ by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; gcongr; exact hu.2)
            (convex_Icc _ _)
            (mem_Icc.mpr ⟨min_le_right a b, le_max_right a b⟩)
            (mem_Icc.mpr ⟨min_le_left a b, le_max_left a b⟩)
          simp only [Real.norm_eq_abs] at hmvt
          have hf₀_bd : f t₀ (x + z * Real.sqrt v₀) ≤ |f t₀ x| + Real.sqrt v₀ * |z| := by
            have hd := hf_lip t₀ ht₀ (x + z * Real.sqrt v₀) x
            rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v₀)] at hd
            linarith [le_abs_self (f t₀ x), le_abs_self (f t₀ (x + z * Real.sqrt v₀) - f t₀ x)]
          have hft_bd : f t (x + z * Real.sqrt v₀) ≤
              |f t₀ x| + L * (t₀ + 1) + Real.sqrt v₀ * |z| := by
            have hdt := hf_t_lip t ht.1.1 (x + z * Real.sqrt v₀)
            have hdt2 : f t (x + z * Real.sqrt v₀) - f t₀ (x + z * Real.sqrt v₀) ≤
                L * (t₀ + 1) :=
              (le_abs_self _).trans (hdt.trans (mul_le_mul_of_nonneg_left ht_le hL))
            linarith [hf₀_bd]
          have hmax_le : max a b ≤ α * (|f t₀ x| + L * (t₀ + 1)) + α * Real.sqrt v₀ * |z| := by
            have hl0 : 0 ≤ L * (t₀ + 1) := mul_nonneg hL (by linarith)
            refine max_le ?_ ?_
            · dsimp only [a]; nlinarith [hαpos]
            · dsimp only [b]; nlinarith [hαpos, hl0]
          have hexp_le : Real.exp (max a b) ≤
              Real.exp (α * (|f t₀ x| + L * (t₀ + 1))) * Real.exp (α * Real.sqrt v₀ * |z|) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hmax_le
          have hab_diff : |a - b| ≤ α * L * |t - t₀| := by
            dsimp only [a, b]; rw [← mul_sub, abs_mul, abs_of_pos hαpos]
            calc α * |f t (x + z * Real.sqrt v₀) - f t₀ (x + z * Real.sqrt v₀)|
                ≤ α * (L * |t - t₀|) := mul_le_mul_of_nonneg_left (hf_t_lip t ht.1.1 _) hαpos.le
              _ = α * L * |t - t₀| := by ring
          rw [Real.norm_eq_abs, abs_mul, abs_inv]
          calc |t - t₀|⁻¹ * |Real.exp a - Real.exp b|
              ≤ |t - t₀|⁻¹ * (Real.exp (max a b) * |a - b|) :=
                mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg _))
            _ ≤ |t - t₀|⁻¹ * ((Real.exp (α * (|f t₀ x| + L * (t₀ + 1))) *
                  Real.exp (α * Real.sqrt v₀ * |z|)) * (α * L * |t - t₀|)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hexp_le hab_diff (abs_nonneg _)
                    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
                  (inv_nonneg.mpr (abs_nonneg _))
            _ = bnd z := by
                dsimp only [bnd]
                calc |t - t₀|⁻¹ * ((Real.exp (α * (|f t₀ x| + L * (t₀ + 1))) *
                      Real.exp (α * Real.sqrt v₀ * |z|)) * (α * L * |t - t₀|))
                    = (|t - t₀|⁻¹ * |t - t₀|) *
                        (α * L * Real.exp (α * (|f t₀ x| + L * (t₀ + 1))) *
                          Real.exp (α * Real.sqrt v₀ * |z|)) := by ring
                  _ = _ := by rw [inv_mul_cancel₀ (abs_ne_zero.mpr hne), one_mul]
        · have hd := ((hf_diff (x + z * Real.sqrt v₀)).const_mul α).exp
          exact hasDerivWithinAt_iff_tendsto_slope.mp hd |>.congr
            (fun t ↦ by simp only [slope_def_field, G]; ring)
      refine htendG.congr' ?_
      filter_upwards [hnhds] with t ht
      have hi1 := integrable_exp_alpha_step (α := α) (v := v₀) (hf_lip t ht.1) x
      have hi0 := integrable_exp_alpha_step (α := α) (v := v₀) (hf_lip t₀ ht₀) x
      simp only [G, slope_def_field, parisiTiltZ_def]
      rw [div_eq_inv_mul, ← integral_sub hi1 hi0, ← integral_const_mul]
    have hpar_eq : (fun t ↦ parisiStepOp α v₀ (f t) x) =
        fun t ↦ α⁻¹ * Real.log (parisiTiltZ α v₀ (f t) x) :=
      funext fun t ↦ parisiStepOp_eq_log_tiltZ hαpos v₀ (f t) x
    rw [hpar_eq]
    have hlog := (hZ_deriv.log (parisiTiltZ_pos (hf_lip t₀ ht₀) x).ne').const_mul α⁻¹
    refine hlog.congr_deriv ?_
    rw [tiltStep_def, parisiTiltExpect_def]
    have hint_f' : Integrable (fun z ↦ Real.exp (α * f t₀ (x + z * Real.sqrt v₀)) *
        f' (x + z * Real.sqrt v₀)) γ :=
      integrable_exp_alpha_step_mul_pow (hf_lip t₀ ht₀) x
        (hf'_cont.comp
          (by fun_prop : Continuous fun z ↦ x + z * Real.sqrt v₀)).aestronglyMeasurable
        (C := B) (k := 0) fun z ↦ by simp only [pow_zero]; linarith [hf'_bd (x + z * Real.sqrt v₀)]
    have hIeq : (∫ z, Real.exp (α * f t₀ (x + z * Real.sqrt v₀)) *
        (α * f' (x + z * Real.sqrt v₀)) ∂γ) =
        α * ∫ z, Real.exp (α * f t₀ (x + z * Real.sqrt v₀)) * f' (x + z * Real.sqrt v₀) ∂γ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    rw [hIeq]
    have hZne := (parisiTiltZ_pos (α := α) (v := v₀) (hf_lip t₀ ht₀) x).ne'
    have hαne := hαpos.ne'
    set Z := parisiTiltZ α v₀ (f t₀) x
    set I := ∫ z, Real.exp (α * f t₀ (x + z * Real.sqrt v₀)) * f' (x + z * Real.sqrt v₀) ∂γ
    change α⁻¹ * (α * I / Z) = Z⁻¹ * I
    field_simp [hαne, hZne]

private lemma tendsto_parisiStepOp_slope_var {α v₀ c L M : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hv₀ : 0 ≤ v₀) (hc : 0 < c) (hL : 0 ≤ L) (hM : 0 ≤ M)
    {f : ℝ → ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hv_all : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ v₀ + c * (t - t₀))
    (hf_bd : ∀ t ∈ Set.Icc 0 (t₀ + 1), HasParisiBounds M (f t))
    (hf_t_lip : ∀ t ∈ Set.Icc 0 (t₀ + 1), ∀ y, |f t y - f t₀ y| ≤ L * |t - t₀|)
    (x : ℝ) :
    Tendsto (fun t ↦ (t - t₀)⁻¹ *
        (parisiStepOp α (v₀ + c * (t - t₀)) (f t) x - parisiStepOp α v₀ (f t) x))
      (𝓝[Set.Ici 0 \ {t₀}] t₀)
      (𝓝 ((1 / 2 : ℝ) * c * (deriv (deriv (parisiStepOp α v₀ (f t₀))) x +
        α * (deriv (parisiStepOp α v₀ (f t₀)) x) ^ 2))) := by
  let γ : Measure ℝ := gaussianReal 0 1
  have ht₀_mem : t₀ ∈ Set.Icc 0 (t₀ + 1) := ⟨ht₀, by linarith⟩
  have hδpos : 0 < (1 : ℝ) := zero_lt_one
  let δ : ℝ := 1
  have hδ1 : δ ≤ 1 := le_rfl
  have hnhds : (Set.Ico 0 (t₀ + δ) ∩ Metric.ball t₀ δ) \ {t₀} ∈ 𝓝[Set.Ici 0 \ {t₀}] t₀ := by
    refine mem_nhdsWithin.mpr ⟨Metric.ball t₀ δ, Metric.isOpen_ball,
      Metric.mem_ball_self hδpos, fun t ht ↦ ?_⟩
    have hball : t ∈ Metric.ball t₀ δ := ht.1
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
    exact ⟨⟨⟨ht.2.1, by linarith⟩, ht.1⟩, ht.2.2⟩
  have hv_nn : ∀ t ∈ (Set.Ico 0 (t₀ + δ) ∩ Metric.ball t₀ δ) \ {t₀}, 0 ≤ v₀ + c * (t - t₀) :=
    fun t ht ↦ hv_all t ht.1.1.1
  let v : ℝ → ℝ := fun t ↦ v₀ + c * (t - t₀)
  have hex_ξ_all : ∀ t : ℝ, ∃ ξ : ℝ,
      t ∈ (Set.Ico 0 (t₀ + δ) ∩ Metric.ball t₀ δ) \ {t₀} →
        0 < ξ ∧ |ξ - v₀| ≤ c * |t - t₀| ∧
          (t - t₀)⁻¹ * (parisiStepOp α (v t) (f t) x - parisiStepOp α v₀ (f t) x) =
            (1 / 2 : ℝ) * c * parisiTiltExpect α ξ (f t) x (fun z ↦
              deriv (deriv (f t)) (x + z * Real.sqrt ξ) +
                α * (deriv (f t) (x + z * Real.sqrt ξ)) ^ 2) := by
    intro t
    by_cases ht : t ∈ (Set.Ico 0 (t₀ + δ) ∩ Metric.ball t₀ δ) \ {t₀}
    · have ht_icc : t ∈ Set.Icc 0 (t₀ + 1) := ⟨ht.1.1.1, by linarith [ht.1.1.2, hδ1]⟩
      have hft_bd := hf_bd t ht_icc
      let D : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * (deriv (deriv (parisiStepOp α u (f t))) x +
        α * (deriv (parisiStepOp α u (f t)) x) ^ 2)
      have hcont : ∀ u ∈ Set.Ici (0 : ℝ),
          ContinuousWithinAt (fun w ↦ parisiStepOp α w (f t) x) (Set.Ici 0) u := fun u hu ↦
        (hasDerivWithinAt_parisiStepOp_var hα0 hα1 hft_bd hu x).continuousWithinAt
      have hvt_nn := hv_nn t ht
      rcases lt_or_gt_of_ne ht.2 with hlt | hgt
      · have hv_lt : v t < v₀ := by dsimp only [v]; nlinarith [hc, hlt]
        have hcont_on : ContinuousOn (fun w ↦ parisiStepOp α w (f t) x) (Set.Icc (v t) v₀) :=
          fun u hu ↦ (hcont u (hvt_nn.trans hu.1)).mono (fun w hw ↦ hvt_nn.trans hw.1)
        have hderiv_on : ∀ u ∈ Set.Ioo (v t) v₀,
            HasDerivAt (fun w ↦ parisiStepOp α w (f t) x) (D u) u := fun u hu ↦
          hasDerivAt_parisiStepOp_var_pos hα0 hα1 hft_bd (hvt_nn.trans_lt hu.1) x
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun w ↦ parisiStepOp α w (f t) x)
          D hv_lt hcont_on hderiv_on
        refine ⟨ξ, fun _ ↦ ⟨hvt_nn.trans_lt hξ_mem.1, ?_, ?_⟩⟩
        · have hvt_eq : v t - v₀ = c * (t - t₀) := by dsimp only [v]; ring
          calc |ξ - v₀| = v₀ - ξ := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hξ_mem.2)]
            _ ≤ v₀ - v t := by linarith [hξ_mem.1]
            _ = |v t - v₀| := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hv_lt.le)]
            _ = c * |t - t₀| := by rw [hvt_eq, abs_mul, abs_of_pos hc]
        · have hvt_eq : v t - v₀ = c * (t - t₀) := by dsimp only [v]; ring
          have hslope : (v t - v₀)⁻¹ *
              (parisiStepOp α (v t) (f t) x - parisiStepOp α v₀ (f t) x) = D ξ := by
            have := hξ_eq
            rw [show (parisiStepOp α v₀ (f t) x - parisiStepOp α (v t) (f t) x) / (v₀ - v t) =
              (parisiStepOp α (v t) (f t) x - parisiStepOp α v₀ (f t) x) / (v t - v₀) by
              have hne : v₀ - v t ≠ 0 := sub_ne_zero.mpr hv_lt.ne'
              have hne2 : v t - v₀ ≠ 0 := sub_ne_zero.mpr hv_lt.ne
              field_simp [hne, hne2]; ring] at this
            rw [← div_eq_inv_mul]; exact this.symm
          calc (t - t₀)⁻¹ * (parisiStepOp α (v t) (f t) x - parisiStepOp α v₀ (f t) x)
              = c * ((v t - v₀)⁻¹ *
                  (parisiStepOp α (v t) (f t) x - parisiStepOp α v₀ (f t) x)) := by
                rw [hvt_eq]; field_simp [hc.ne', sub_ne_zero.mpr ht.2]
            _ = c * D ξ := by rw [hslope]
            _ = (1 / 2 : ℝ) * c * parisiTiltExpect α ξ (f t) x (fun z ↦
                  deriv (deriv (f t)) (x + z * Real.sqrt ξ) +
                    α * (deriv (f t) (x + z * Real.sqrt ξ)) ^ 2) := by
                dsimp only [D]; rw [parisiStepOp_pde_identity hα0 hft_bd x]; ring
      · have hv_lt : v₀ < v t := by dsimp only [v]; nlinarith [hc, hgt]
        have hcont_on : ContinuousOn (fun w ↦ parisiStepOp α w (f t) x) (Set.Icc v₀ (v t)) :=
          fun u hu ↦ (hcont u (hv₀.trans hu.1)).mono (fun w hw ↦ hv₀.trans hw.1)
        have hderiv_on : ∀ u ∈ Set.Ioo v₀ (v t),
            HasDerivAt (fun w ↦ parisiStepOp α w (f t) x) (D u) u := fun u hu ↦
          hasDerivAt_parisiStepOp_var_pos hα0 hα1 hft_bd (hv₀.trans_lt hu.1) x
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun w ↦ parisiStepOp α w (f t) x)
          D hv_lt hcont_on hderiv_on
        refine ⟨ξ, fun _ ↦ ⟨hv₀.trans_lt hξ_mem.1, ?_, ?_⟩⟩
        · have hvt_eq : v t - v₀ = c * (t - t₀) := by dsimp only [v]; ring
          calc |ξ - v₀| = ξ - v₀ := abs_of_pos (sub_pos.mpr hξ_mem.1)
            _ ≤ v t - v₀ := by linarith [hξ_mem.2]
            _ = |v t - v₀| := (abs_of_pos (sub_pos.mpr hv_lt)).symm
            _ = c * |t - t₀| := by rw [hvt_eq, abs_mul, abs_of_pos hc]
        · have hvt_eq : v t - v₀ = c * (t - t₀) := by dsimp only [v]; ring
          have hslope : (v t - v₀)⁻¹ *
              (parisiStepOp α (v t) (f t) x - parisiStepOp α v₀ (f t) x) = D ξ := by
            rw [← div_eq_inv_mul]; exact hξ_eq.symm
          calc (t - t₀)⁻¹ * (parisiStepOp α (v t) (f t) x - parisiStepOp α v₀ (f t) x)
              = c * ((v t - v₀)⁻¹ *
                  (parisiStepOp α (v t) (f t) x - parisiStepOp α v₀ (f t) x)) := by
                rw [hvt_eq]; field_simp [hc.ne', sub_ne_zero.mpr ht.2]
            _ = c * D ξ := by rw [hslope]
            _ = (1 / 2 : ℝ) * c * parisiTiltExpect α ξ (f t) x (fun z ↦
                  deriv (deriv (f t)) (x + z * Real.sqrt ξ) +
                    α * (deriv (f t) (x + z * Real.sqrt ξ)) ^ 2) := by
                dsimp only [D]; rw [parisiStepOp_pde_identity hα0 hft_bd x]; ring
    · exact ⟨v₀, fun hmem ↦ False.elim (ht hmem)⟩
  choose ξ hξ_fn using hex_ξ_all
  have hξ_tendsto : Tendsto ξ (𝓝[Set.Ici 0 \ {t₀}] t₀) (𝓝 v₀) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min δ (ε / c), lt_min hδpos (div_pos hε hc), fun t ht_mem ht_dist ↦ ?_⟩
    have ht_nhds : t ∈ (Set.Ico 0 (t₀ + δ) ∩ Metric.ball t₀ δ) \ {t₀} := by
      rw [Real.dist_eq] at ht_dist
      have hd1 : |t - t₀| < δ := lt_of_lt_of_le ht_dist (min_le_left _ _)
      refine ⟨⟨⟨ht_mem.1, by linarith [(abs_lt.mp hd1).2]⟩, ?_⟩, ht_mem.2⟩
      rw [Metric.mem_ball, Real.dist_eq]; exact hd1
    rw [Real.dist_eq]
    have hbd := (hξ_fn t ht_nhds).2.1
    rw [Real.dist_eq] at ht_dist
    have hd2 : |t - t₀| < ε / c := lt_of_lt_of_le ht_dist (min_le_right _ _)
    calc |ξ t - v₀| ≤ c * |t - t₀| := hbd
      _ < c * (ε / c) := mul_lt_mul_of_pos_left hd2 hc
      _ = ε := mul_div_cancel₀ ε hc.ne'
  have hsqrt_tendsto : Tendsto (fun t ↦ Real.sqrt (ξ t)) (𝓝[Set.Ici 0 \ {t₀}] t₀)
      (𝓝 (Real.sqrt v₀)) := (Real.continuous_sqrt.tendsto v₀).comp hξ_tendsto
  let f₀ := f t₀
  have hf₀_bd := hf_bd t₀ ht₀_mem
  have hf_diff1_tendsto : Tendsto (fun t ↦ 2 * Real.sqrt (2 * (L * |t - t₀|) * 2))
      (𝓝[Set.Ici 0 \ {t₀}] t₀) (𝓝 0) := by
    have ht0 : Tendsto (fun t ↦ t - t₀) (𝓝[Set.Ici 0 \ {t₀}] t₀) (𝓝 0) := by
      have h : Tendsto (fun t ↦ t - t₀) (𝓝[Set.Ici 0 \ {t₀}] t₀) (𝓝 (t₀ - t₀)) :=
        tendsto_nhdsWithin_of_tendsto_nhds
          ((continuous_id.sub continuous_const).tendsto t₀)
      simpa [sub_self] using h
    have ht1 : Tendsto (fun t ↦ 2 * Real.sqrt (2 * (L * |t - t₀|) * 2))
        (𝓝[Set.Ici 0 \ {t₀}] t₀) (𝓝 (2 * Real.sqrt (2 * (L * |0|) * 2))) :=
      (continuous_const.mul (Real.continuous_sqrt.comp
        ((continuous_const.mul (continuous_const.mul continuous_abs)).mul
          continuous_const))).tendsto 0 |>.comp ht0
    simpa using ht1
  have hderiv1_unif : ∀ t ∈ Set.Icc 0 (t₀ + 1), ∀ y,
      |deriv (f t) y - deriv f₀ y| ≤ 2 * Real.sqrt (2 * (L * |t - t₀|) * 2) := by
    intro t ht y
    have hft := hf_bd t ht
    let g := fun z ↦ f t z - f₀ z
    have hft2 : ContDiff ℝ 2 (deriv (f t)) :=
      (contDiff_succ_iff_deriv (n := 2)).mp hft.contDiff |>.2.2
    have hf₀2 : ContDiff ℝ 2 (deriv f₀) :=
      (contDiff_succ_iff_deriv (n := 2)).mp hf₀_bd.contDiff |>.2.2
    have hg_diff : Differentiable ℝ g :=
      (hft.contDiff.differentiable (by decide)).sub (hf₀_bd.contDiff.differentiable (by decide))
    have hdeq : deriv g = fun w ↦ deriv (f t) w - deriv f₀ w := funext fun w ↦
      deriv_sub (hft.contDiff.differentiable (by decide) w)
        (hf₀_bd.contDiff.differentiable (by decide) w)
    have hg1_diff : Differentiable ℝ (deriv g) := by
      rw [hdeq]; exact (hft2.differentiable (by decide)).sub (hf₀2.differentiable (by decide))
    have hg2_bd : ∀ z, |deriv (deriv g) z| ≤ 2 := fun z ↦ by
      have hdeq2 : deriv (deriv g) z = deriv (deriv (f t)) z - deriv (deriv f₀) z := by
        rw [hdeq]
        exact deriv_sub (hft2.differentiable (by decide) z) (hf₀2.differentiable (by decide) z)
      rw [hdeq2]
      have hb1 : |deriv (deriv (f t)) z| ≤ 1 := by
        rw [abs_of_nonneg (hft.deriv2_nonneg z)]
        linarith [hft.deriv2_le_one_sub_sq z, sq_nonneg (deriv (f t) z)]
      have hb0 : |deriv (deriv f₀) z| ≤ 1 := by
        rw [abs_of_nonneg (hf₀_bd.deriv2_nonneg z)]
        linarith [hf₀_bd.deriv2_le_one_sub_sq z, sq_nonneg (deriv f₀ z)]
      exact (abs_sub _ _).trans (by linarith)
    have hsup := abs_deriv_le_of_sup_and_deriv2 hg_diff hg1_diff
      (mul_nonneg hL (abs_nonneg _)) (by norm_num : (0 : ℝ) < 2) (hf_t_lip t ht) hg2_bd y
    have hdy : deriv g y = deriv (f t) y - deriv f₀ y :=
      deriv_sub (hft.contDiff.differentiable (by decide) y)
        (hf₀_bd.contDiff.differentiable (by decide) y)
    rwa [hdy] at hsup
  let K₂ := 2 * max M 1
  have hK₂ : 0 < K₂ := by positivity
  have hderiv2_unif : ∀ t ∈ Set.Icc 0 (t₀ + 1), ∀ y,
      |deriv (deriv (f t)) y - deriv (deriv f₀) y| ≤
        2 * Real.sqrt (2 * (2 * Real.sqrt (2 * (L * |t - t₀|) * 2)) * K₂) := by
    intro t ht y
    have hft := hf_bd t ht
    let E₁ := 2 * Real.sqrt (2 * (L * |t - t₀|) * 2)
    have hE₁ : 0 ≤ E₁ := by positivity
    let g := fun z ↦ deriv (f t) z - deriv f₀ z
    have hft_cd2 : ContDiff ℝ 2 (deriv (f t)) :=
      (contDiff_succ_iff_deriv (n := 2)).mp hft.contDiff |>.2.2
    have hf₀_cd2 : ContDiff ℝ 2 (deriv f₀) :=
      (contDiff_succ_iff_deriv (n := 2)).mp hf₀_bd.contDiff |>.2.2
    have hft_cd1 : ContDiff ℝ 1 (deriv (deriv (f t))) :=
      (contDiff_succ_iff_deriv (n := 1)).mp hft_cd2 |>.2.2
    have hf₀_cd1 : ContDiff ℝ 1 (deriv (deriv f₀)) :=
      (contDiff_succ_iff_deriv (n := 1)).mp hf₀_cd2 |>.2.2
    have hg_diff : Differentiable ℝ g :=
      (hft_cd2.differentiable (by decide)).sub (hf₀_cd2.differentiable (by decide))
    have hdeq : deriv g = fun z ↦ deriv (deriv (f t)) z - deriv (deriv f₀) z := funext fun z ↦
      deriv_sub (hft_cd2.differentiable (by decide) z) (hf₀_cd2.differentiable (by decide) z)
    have hg1_diff : Differentiable ℝ (deriv g) := by
      rw [hdeq]; exact (hft_cd1.differentiable (by decide)).sub (hf₀_cd1.differentiable (by decide))
    have hg2_bd : ∀ z, |deriv (deriv g) z| ≤ K₂ := fun z ↦ by
      have hdeq2 : deriv (deriv g) z =
          deriv (deriv (deriv (f t))) z - deriv (deriv (deriv f₀)) z := by
        rw [hdeq]
        exact deriv_sub (hft_cd1.differentiable (by decide) z)
          (hf₀_cd1.differentiable (by decide) z)
      rw [hdeq2]
      calc |deriv (deriv (deriv (f t))) z - deriv (deriv (deriv f₀)) z|
          ≤ |deriv (deriv (deriv (f t))) z| + |deriv (deriv (deriv f₀)) z| := abs_sub _ _
        _ ≤ M + M := add_le_add (hft.abs_deriv3_le z) (hf₀_bd.abs_deriv3_le z)
        _ ≤ 2 * max M 1 := by linarith [le_max_left M 1]
    have hsup := abs_deriv_le_of_sup_and_deriv2 hg_diff hg1_diff hE₁ hK₂
      (hderiv1_unif t ht) hg2_bd y
    have hdy : deriv g y = deriv (deriv (f t)) y - deriv (deriv f₀) y :=
      deriv_sub (hft_cd2.differentiable (by decide) y) (hf₀_cd2.differentiable (by decide) y)
    rwa [hdy] at hsup
  have hderiv2_tendsto :
      Tendsto (fun t ↦ 2 * Real.sqrt (2 * (2 * Real.sqrt (2 * (L * |t - t₀|) * 2)) * K₂))
        (𝓝[Set.Ici 0 \ {t₀}] t₀) (𝓝 0) := by
    have h0 := (hf_diff1_tendsto.const_mul (2 : ℝ)).mul_const K₂
    have h1 := ((Real.continuous_sqrt.tendsto 0).comp (by simpa using h0)).const_mul (2 : ℝ)
    simpa using h1
  let Vmax := v₀ + c * 1
  let bndZ : ℝ → ℝ := fun z ↦
    Real.exp (α * (|f₀ x| + L * 1)) * Real.exp (α * Real.sqrt Vmax * |z|)
  have hbmZ : Integrable bndZ γ := (integrable_exp_mul_abs_gaussianReal _).const_mul _
  let Z : ℝ → ℝ := fun t ↦ ∫ z, Real.exp (α * f t (x + z * Real.sqrt (ξ t))) ∂γ
  have hZ_lim : Tendsto Z (𝓝[Set.Ici 0 \ {t₀}] t₀) (𝓝 (parisiTiltZ α v₀ f₀ x)) := by
    rw [parisiTiltZ_def]
    refine tendsto_integral_filter_of_dominated_convergence bndZ ?_ ?_ hbmZ
      (ae_of_all _ fun z ↦ ?_)
    · filter_upwards [hnhds] with t ht
      have ht_icc : t ∈ Set.Icc 0 (t₀ + 1) := ⟨ht.1.1.1, by linarith [ht.1.1.2]⟩
      have hcont := (hf_bd t ht_icc).contDiff.continuous
      exact (Real.continuous_exp.comp (continuous_const.mul (hcont.comp
        (by fun_prop : Continuous fun z ↦ x + z * Real.sqrt (ξ t))))).aestronglyMeasurable
    · filter_upwards [hnhds] with t ht
      refine ae_of_all _ fun z ↦ ?_
      have ht_icc : t ∈ Set.Icc 0 (t₀ + 1) := ⟨ht.1.1.1, by linarith [ht.1.1.2]⟩
      have hdt1 : |t - t₀| ≤ 1 := by
        have htb := ht.1.2
        rw [Metric.mem_ball, Real.dist_eq] at htb
        exact htb.le
      have hxi_le : ξ t ≤ Vmax := by
        have h1 := (hξ_fn t ht).2.1
        linarith [(abs_le.mp h1).2, mul_le_mul_of_nonneg_left hdt1 hc.le]
      have hsq_le : Real.sqrt (ξ t) ≤ Real.sqrt Vmax := Real.sqrt_le_sqrt hxi_le
      have hft_lip := (hf_bd t ht_icc).lipschitz_one
      have hf_diff := hf_t_lip t ht_icc x
      have hf_pt : f t (x + z * Real.sqrt (ξ t)) ≤
          |f₀ x| + L * 1 + Real.sqrt Vmax * |z| := by
        have h1 := hft_lip (x + z * Real.sqrt (ξ t)) x
        rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
        have h2 : f t (x + z * Real.sqrt (ξ t)) - f t x ≤ |z| * Real.sqrt Vmax :=
          (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left hsq_le (abs_nonneg _)))
        have h3 : f t x - f₀ x ≤ L * 1 :=
          (le_abs_self _).trans (hf_diff.trans (mul_le_mul_of_nonneg_left hdt1 hL))
        linarith [le_abs_self (f₀ x)]
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hmul : α * f t (x + z * Real.sqrt (ξ t)) ≤
          α * (|f₀ x| + L * 1) + α * Real.sqrt Vmax * |z| := by
        nlinarith [hα0]
      calc Real.exp (α * f t (x + z * Real.sqrt (ξ t)))
          ≤ Real.exp (α * (|f₀ x| + L * 1) + α * Real.sqrt Vmax * |z|) :=
            Real.exp_le_exp.mpr hmul
        _ = bndZ z := by dsimp only [bndZ]; rw [Real.exp_add]
    · have htend_pt : Tendsto (fun t ↦ f t (x + z * Real.sqrt (ξ t)))
          (𝓝[Set.Ici 0 \ {t₀}] t₀) (𝓝 (f₀ (x + z * Real.sqrt v₀))) := by
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        have h1 : ∀ᶠ t in 𝓝[Set.Ici 0 \ {t₀}] t₀, L * |t - t₀| < ε / 2 := by
          have ht0 : Tendsto (fun t ↦ L * |t - t₀|) (𝓝[Set.Ici 0 \ {t₀}] t₀) (𝓝 0) := by
            have h : Tendsto (fun t ↦ L * |t - t₀|) (𝓝[Set.Ici 0 \ {t₀}] t₀) (𝓝 (L * |t₀ - t₀|)) :=
              tendsto_nhdsWithin_of_tendsto_nhds
                ((continuous_const.mul ((continuous_id.sub continuous_const).abs)).tendsto t₀)
            simpa [sub_self] using h
          exact ht0.eventually (gt_mem_nhds (half_pos hε))
        have h2 : ∀ᶠ t in 𝓝[Set.Ici 0 \ {t₀}] t₀,
            |z| * |Real.sqrt (ξ t) - Real.sqrt v₀| < ε / 2 := by
          have hs0 : Tendsto (fun t ↦ |z| * |Real.sqrt (ξ t) - Real.sqrt v₀|)
              (𝓝[Set.Ici 0 \ {t₀}] t₀) (𝓝 0) := by
            simpa [sub_self, abs_zero, mul_zero] using
              (tendsto_const_nhds.mul (hsqrt_tendsto.sub tendsto_const_nhds).abs :
                Tendsto (fun t ↦ |z| * |Real.sqrt (ξ t) - Real.sqrt v₀|)
                  (𝓝[Set.Ici 0 \ {t₀}] t₀) (𝓝 (|z| * |Real.sqrt v₀ - Real.sqrt v₀|)))
          exact hs0.eventually (gt_mem_nhds (half_pos hε))
        have h3 : ∀ᶠ t in 𝓝[Set.Ici 0 \ {t₀}] t₀, t ∈ Set.Icc 0 (t₀ + 1) := by
          refine mem_nhdsWithin.mpr ⟨Set.Iio (t₀ + 1), isOpen_Iio, by simp, fun t ht ↦ ?_⟩
          exact ⟨ht.2.1, ht.1.le⟩
        obtain ⟨r, hrpos, hr⟩ := Metric.mem_nhdsWithin_iff.mp (h1.and (h2.and h3))
        refine ⟨r, hrpos, fun t ht_mem ht_dist ↦ ?_⟩
        obtain ⟨ha, hb, hticc⟩ := hr ⟨ht_dist, ht_mem⟩
        rw [Real.dist_eq]
        have hA : |f t (x + z * Real.sqrt (ξ t)) - f₀ (x + z * Real.sqrt (ξ t))| ≤ L * |t - t₀| :=
          hf_t_lip t hticc _
        have hB : |f₀ (x + z * Real.sqrt (ξ t)) - f₀ (x + z * Real.sqrt v₀)| ≤
            |z| * |Real.sqrt (ξ t) - Real.sqrt v₀| := by
          calc |f₀ (x + z * Real.sqrt (ξ t)) - f₀ (x + z * Real.sqrt v₀)|
              ≤ |(x + z * Real.sqrt (ξ t)) - (x + z * Real.sqrt v₀)| := hf₀_bd.lipschitz_one _ _
            _ = |z| * |Real.sqrt (ξ t) - Real.sqrt v₀| := by
                rw [show (x + z * Real.sqrt (ξ t)) - (x + z * Real.sqrt v₀) =
                  z * (Real.sqrt (ξ t) - Real.sqrt v₀) by ring, abs_mul]
        calc |f t (x + z * Real.sqrt (ξ t)) - f₀ (x + z * Real.sqrt v₀)|
            ≤ |f t (x + z * Real.sqrt (ξ t)) - f₀ (x + z * Real.sqrt (ξ t))| +
                |f₀ (x + z * Real.sqrt (ξ t)) - f₀ (x + z * Real.sqrt v₀)| := abs_sub_le _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add (hA.trans_lt ha) (hB.trans_lt hb)
          _ = ε := add_halves ε
      exact (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul htend_pt)
  let Ψ : ℝ → ℝ → ℝ := fun t z ↦
    deriv (deriv (f t)) (x + z * Real.sqrt (ξ t)) + α * (deriv (f t) (x + z * Real.sqrt (ξ t))) ^ 2
  let Ψ₀ : ℝ → ℝ := fun z ↦
    deriv (deriv f₀) (x + z * Real.sqrt v₀) + α * (deriv f₀ (x + z * Real.sqrt v₀)) ^ 2
  let bndN : ℝ → ℝ := fun z ↦ 2 * bndZ z
  have hbmN : Integrable bndN γ := hbmZ.const_mul 2
  let N : ℝ → ℝ := fun t ↦ ∫ z, Real.exp (α * f t (x + z * Real.sqrt (ξ t))) * Ψ t z ∂γ
  have hN_lim : Tendsto N (𝓝[Set.Ici 0 \ {t₀}] t₀)
      (𝓝 (∫ z, Real.exp (α * f₀ (x + z * Real.sqrt v₀)) * Ψ₀ z ∂γ)) := by
    refine tendsto_integral_filter_of_dominated_convergence bndN ?_ ?_ hbmN
      (ae_of_all _ fun z ↦ ?_)
    · filter_upwards [hnhds] with t ht
      have ht_icc : t ∈ Set.Icc 0 (t₀ + 1) := ⟨ht.1.1.1, by linarith [ht.1.1.2]⟩
      have hft := hf_bd t ht_icc
      have hcont := hft.contDiff.continuous
      have hcd2 : ContDiff ℝ 2 (deriv (f t)) :=
        (contDiff_succ_iff_deriv (n := 2)).mp hft.contDiff |>.2.2
      have hcd1 : ContDiff ℝ 1 (deriv (deriv (f t))) :=
        (contDiff_succ_iff_deriv (n := 1)).mp hcd2 |>.2.2
      have hlin : Continuous (fun z ↦ x + z * Real.sqrt (ξ t)) :=
        by fun_prop
      exact ((Real.continuous_exp.comp (continuous_const.mul (hcont.comp hlin))).mul
        ((hcd1.continuous.comp hlin).add (continuous_const.mul
          ((hcd2.continuous.comp hlin).pow 2)))).aestronglyMeasurable
    · filter_upwards [hnhds] with t ht
      refine ae_of_all _ fun z ↦ ?_
      have ht_icc : t ∈ Set.Icc 0 (t₀ + 1) := ⟨ht.1.1.1, by linarith [ht.1.1.2]⟩
      have hdt1 : |t - t₀| ≤ 1 := by
        have htb := ht.1.2
        rw [Metric.mem_ball, Real.dist_eq] at htb
        exact htb.le
      have hxi_le : ξ t ≤ Vmax := by
        have h1 := (hξ_fn t ht).2.1
        linarith [(abs_le.mp h1).2, mul_le_mul_of_nonneg_left hdt1 hc.le]
      have hsq_le : Real.sqrt (ξ t) ≤ Real.sqrt Vmax := Real.sqrt_le_sqrt hxi_le
      have hft := hf_bd t ht_icc
      have hf_diff := hf_t_lip t ht_icc x
      have hexp_le : Real.exp (α * f t (x + z * Real.sqrt (ξ t))) ≤ bndZ z := by
        have hf_pt : f t (x + z * Real.sqrt (ξ t)) ≤
            |f₀ x| + L * 1 + Real.sqrt Vmax * |z| := by
          have h1 := hft.lipschitz_one (x + z * Real.sqrt (ξ t)) x
          rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
          have h2 : f t (x + z * Real.sqrt (ξ t)) - f t x ≤ |z| * Real.sqrt Vmax :=
            (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left hsq_le (abs_nonneg _)))
          have h3 : f t x - f₀ x ≤ L * 1 :=
            (le_abs_self _).trans (hf_diff.trans (mul_le_mul_of_nonneg_left hdt1 hL))
          linarith [le_abs_self (f₀ x)]
        have hmul : α * f t (x + z * Real.sqrt (ξ t)) ≤
            α * (|f₀ x| + L * 1) + α * Real.sqrt Vmax * |z| := by nlinarith [hα0]
        exact (Real.exp_le_exp.mpr hmul).trans_eq (by dsimp only [bndZ]; rw [Real.exp_add])
      have hpsi_le : |Ψ t z| ≤ 2 := by
        dsimp only [Ψ]
        have h0 : 0 ≤ deriv (deriv (f t)) (x + z * Real.sqrt (ξ t)) +
            α * (deriv (f t) (x + z * Real.sqrt (ξ t))) ^ 2 :=
          add_nonneg (hft.deriv2_nonneg _) (mul_nonneg hα0 (sq_nonneg _))
        have h1 : deriv (deriv (f t)) (x + z * Real.sqrt (ξ t)) +
            α * (deriv (f t) (x + z * Real.sqrt (ξ t))) ^ 2 ≤ 2 := by
          nlinarith [hft.deriv2_le_one_sub_sq (x + z * Real.sqrt (ξ t)), hα1,
            sq_nonneg (deriv (f t) (x + z * Real.sqrt (ξ t)))]
        rw [abs_of_nonneg h0]; exact h1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hbZ0 : 0 ≤ bndZ z := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      calc Real.exp (α * f t (x + z * Real.sqrt (ξ t))) * |Ψ t z|
          ≤ bndZ z * 2 := mul_le_mul hexp_le hpsi_le (abs_nonneg _) hbZ0
        _ = bndN z := by dsimp only [bndN]; ring
    · have h3_icc : ∀ᶠ t in 𝓝[Set.Ici 0 \ {t₀}] t₀, t ∈ Set.Icc 0 (t₀ + 1) := by
        refine mem_nhdsWithin.mpr ⟨Set.Iio (t₀ + 1), isOpen_Iio, by simp, fun t ht ↦ ?_⟩
        exact ⟨ht.2.1, ht.1.le⟩
      have h_fpt : Tendsto (fun t ↦ f t (x + z * Real.sqrt (ξ t)))
          (𝓝[Set.Ici 0 \ {t₀}] t₀) (𝓝 (f₀ (x + z * Real.sqrt v₀))) := by
        rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
        have ht0 : Tendsto (fun t ↦ L * |t - t₀|) (𝓝[Set.Ici 0 \ {t₀}] t₀) (𝓝 0) := by
          have h : Tendsto (fun t ↦ L * |t - t₀|) (𝓝[Set.Ici 0 \ {t₀}] t₀) (𝓝 (L * |t₀ - t₀|)) :=
            tendsto_nhdsWithin_of_tendsto_nhds
              ((continuous_const.mul ((continuous_id.sub continuous_const).abs)).tendsto t₀)
          simpa [sub_self] using h
        have h1' := ht0.eventually (gt_mem_nhds (half_pos hε))
        have hs0 : Tendsto (fun t ↦ |z| * |Real.sqrt (ξ t) - Real.sqrt v₀|)
            (𝓝[Set.Ici 0 \ {t₀}] t₀) (𝓝 0) := by
          simpa [sub_self, abs_zero, mul_zero] using
            (tendsto_const_nhds.mul (hsqrt_tendsto.sub tendsto_const_nhds).abs :
              Tendsto (fun t ↦ |z| * |Real.sqrt (ξ t) - Real.sqrt v₀|)
                (𝓝[Set.Ici 0 \ {t₀}] t₀) (𝓝 (|z| * |Real.sqrt v₀ - Real.sqrt v₀|)))
        have h2' := hs0.eventually (gt_mem_nhds (half_pos hε))
        obtain ⟨r, hrpos, hr⟩ := Metric.mem_nhdsWithin_iff.mp (h1'.and (h2'.and h3_icc))
        refine ⟨r, hrpos, fun t ht_mem ht_dist ↦ ?_⟩
        obtain ⟨ha, hb, hticc⟩ := hr ⟨ht_dist, ht_mem⟩
        rw [Real.dist_eq]
        have hA := hf_t_lip t hticc (x + z * Real.sqrt (ξ t))
        have hB : |f₀ (x + z * Real.sqrt (ξ t)) - f₀ (x + z * Real.sqrt v₀)| ≤
            |z| * |Real.sqrt (ξ t) - Real.sqrt v₀| := by
          calc |f₀ (x + z * Real.sqrt (ξ t)) - f₀ (x + z * Real.sqrt v₀)|
              ≤ |(x + z * Real.sqrt (ξ t)) - (x + z * Real.sqrt v₀)| := hf₀_bd.lipschitz_one _ _
            _ = |z| * |Real.sqrt (ξ t) - Real.sqrt v₀| := by
                rw [show (x + z * Real.sqrt (ξ t)) - (x + z * Real.sqrt v₀) =
                  z * (Real.sqrt (ξ t) - Real.sqrt v₀) by ring, abs_mul]
        calc |f t (x + z * Real.sqrt (ξ t)) - f₀ (x + z * Real.sqrt v₀)|
            ≤ _ := abs_sub_le _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add (hA.trans_lt ha) (hB.trans_lt hb)
          _ = ε := add_halves ε
      have h_d1pt : Tendsto (fun t ↦ deriv (f t) (x + z * Real.sqrt (ξ t)))
          (𝓝[Set.Ici 0 \ {t₀}] t₀) (𝓝 (deriv f₀ (x + z * Real.sqrt v₀))) := by
        rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
        have h1' := hf_diff1_tendsto.eventually (gt_mem_nhds (half_pos hε))
        have hs0 : Tendsto (fun t ↦ |z| * |Real.sqrt (ξ t) - Real.sqrt v₀|)
            (𝓝[Set.Ici 0 \ {t₀}] t₀) (𝓝 0) := by
          simpa [sub_self, abs_zero, mul_zero] using
            (tendsto_const_nhds.mul (hsqrt_tendsto.sub tendsto_const_nhds).abs :
              Tendsto (fun t ↦ |z| * |Real.sqrt (ξ t) - Real.sqrt v₀|)
                (𝓝[Set.Ici 0 \ {t₀}] t₀) (𝓝 (|z| * |Real.sqrt v₀ - Real.sqrt v₀|)))
        have h2' := hs0.eventually (gt_mem_nhds (half_pos hε))
        obtain ⟨r, hrpos, hr⟩ := Metric.mem_nhdsWithin_iff.mp (h1'.and (h2'.and h3_icc))
        refine ⟨r, hrpos, fun t ht_mem ht_dist ↦ ?_⟩
        obtain ⟨ha, hb, hticc⟩ := hr ⟨ht_dist, ht_mem⟩
        rw [Real.dist_eq]
        have hA := hderiv1_unif t hticc (x + z * Real.sqrt (ξ t))
        have hB : |deriv f₀ (x + z * Real.sqrt (ξ t)) - deriv f₀ (x + z * Real.sqrt v₀)| ≤
            |z| * |Real.sqrt (ξ t) - Real.sqrt v₀| := by
          calc |deriv f₀ (x + z * Real.sqrt (ξ t)) - deriv f₀ (x + z * Real.sqrt v₀)|
              ≤ |(x + z * Real.sqrt (ξ t)) - (x + z * Real.sqrt v₀)| :=
                hf₀_bd.deriv_lipschitz_one _ _
            _ = |z| * |Real.sqrt (ξ t) - Real.sqrt v₀| := by
                rw [show (x + z * Real.sqrt (ξ t)) - (x + z * Real.sqrt v₀) =
                  z * (Real.sqrt (ξ t) - Real.sqrt v₀) by ring, abs_mul]
        calc |deriv (f t) (x + z * Real.sqrt (ξ t)) - deriv f₀ (x + z * Real.sqrt v₀)|
            ≤ _ := abs_sub_le _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add (hA.trans_lt ha) (hB.trans_lt hb)
          _ = ε := add_halves ε
      have h_d2pt : Tendsto (fun t ↦ deriv (deriv (f t)) (x + z * Real.sqrt (ξ t)))
          (𝓝[Set.Ici 0 \ {t₀}] t₀) (𝓝 (deriv (deriv f₀) (x + z * Real.sqrt v₀))) := by
        rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
        have h1' := hderiv2_tendsto.eventually (gt_mem_nhds (half_pos hε))
        have hs0 : Tendsto (fun t ↦ M * |z| * |Real.sqrt (ξ t) - Real.sqrt v₀|)
            (𝓝[Set.Ici 0 \ {t₀}] t₀) (𝓝 0) := by
          simpa [sub_self, abs_zero, mul_zero] using
            (tendsto_const_nhds.mul (hsqrt_tendsto.sub tendsto_const_nhds).abs :
              Tendsto (fun t ↦ M * |z| * |Real.sqrt (ξ t) - Real.sqrt v₀|)
                (𝓝[Set.Ici 0 \ {t₀}] t₀) (𝓝 (M * |z| * |Real.sqrt v₀ - Real.sqrt v₀|)))
        have h2' := hs0.eventually (gt_mem_nhds (half_pos hε))
        obtain ⟨r, hrpos, hr⟩ := Metric.mem_nhdsWithin_iff.mp (h1'.and (h2'.and h3_icc))
        refine ⟨r, hrpos, fun t ht_mem ht_dist ↦ ?_⟩
        obtain ⟨ha, hb, hticc⟩ := hr ⟨ht_dist, ht_mem⟩
        rw [Real.dist_eq]
        have hA := hderiv2_unif t hticc (x + z * Real.sqrt (ξ t))
        have hB : |deriv (deriv f₀) (x + z * Real.sqrt (ξ t)) -
              deriv (deriv f₀) (x + z * Real.sqrt v₀)| ≤
            M * |z| * |Real.sqrt (ξ t) - Real.sqrt v₀| := by
          calc |deriv (deriv f₀) (x + z * Real.sqrt (ξ t)) -
                  deriv (deriv f₀) (x + z * Real.sqrt v₀)|
              ≤ M * |(x + z * Real.sqrt (ξ t)) - (x + z * Real.sqrt v₀)| :=
                hf₀_bd.deriv2_lipschitz hM _ _
            _ = M * |z| * |Real.sqrt (ξ t) - Real.sqrt v₀| := by
                rw [show (x + z * Real.sqrt (ξ t)) - (x + z * Real.sqrt v₀) =
                  z * (Real.sqrt (ξ t) - Real.sqrt v₀) by ring, abs_mul]; ring
        calc |deriv (deriv (f t)) (x + z * Real.sqrt (ξ t)) -
                deriv (deriv f₀) (x + z * Real.sqrt v₀)|
            ≤ _ := abs_sub_le _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add (hA.trans_lt ha) (hB.trans_lt hb)
          _ = ε := add_halves ε
      have h_psi : Tendsto (fun t ↦ Ψ t z) (𝓝[Set.Ici 0 \ {t₀}] t₀) (𝓝 (Ψ₀ z)) :=
        h_d2pt.add (tendsto_const_nhds.mul (h_d1pt.pow 2))
      exact ((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul h_fpt)).mul h_psi
  have hZpos := parisiTiltZ_pos (α := α) (v := v₀) hf₀_bd.lipschitz_one x
  have hratio : Tendsto (fun t ↦ (1 / 2 : ℝ) * c * ((Z t)⁻¹ * N t))
      (𝓝[Set.Ici 0 \ {t₀}] t₀)
      (𝓝 ((1 / 2 : ℝ) * c * ((parisiTiltZ α v₀ f₀ x)⁻¹ *
        ∫ z, Real.exp (α * f₀ (x + z * Real.sqrt v₀)) * Ψ₀ z ∂γ))) :=
    ((hZ_lim.inv₀ hZpos.ne').mul hN_lim).const_mul _
  have hrhs_eq : (1 / 2 : ℝ) * c * ((parisiTiltZ α v₀ f₀ x)⁻¹ *
        ∫ z, Real.exp (α * f₀ (x + z * Real.sqrt v₀)) * Ψ₀ z ∂γ) =
      (1 / 2 : ℝ) * c * (deriv (deriv (parisiStepOp α v₀ f₀)) x +
        α * (deriv (parisiStepOp α v₀ f₀) x) ^ 2) := by
    rw [parisiStepOp_pde_identity hα0 hf₀_bd x, parisiTiltExpect_def]
  rw [hrhs_eq] at hratio
  refine hratio.congr' ?_
  filter_upwards [hnhds] with t ht
  rw [(hξ_fn t ht).2.2]
  simp only [γ, Z, N, Ψ, parisiTiltExpect_def, parisiTiltZ_def]

theorem hasDerivWithinAt_parisiDyadicBackward {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) (ζ : ParisiMeasure) (n m : ℕ) (hm : m ≤ 2 ^ n)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (x : ℝ) :
    HasDerivWithinAt
      (fun t ↦ parisiDyadicBackward (Function.update β p (Real.sqrt t)) ζ n m x)
      (parisiDyadicDt β p ζ t₀ n m x) (Set.Ici 0) t₀ := by
  induction m generalizing x with
  | zero =>
    simp only [parisiDyadicBackward_zero, parisiDyadicDt_zero]
    exact hasDerivWithinAt_const t₀ (Set.Ici 0) (parisiTerminal x)
  | succ m ih =>
    have hlt : m < 2 ^ n := Nat.lt_of_succ_le hm
    set r : ℕ := 2 ^ n - 1 - m
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    have hqR0 : 0 ≤ qR := by positivity
    have hqLt : qR < qNext := by
      dsimp only [qR, qNext]
      exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self r) (by positivity)
    have hqLe : qR ≤ qNext := hqLt.le
    have hqNext1 : qNext ≤ 1 := by
      dsimp only [qNext]; rw [div_le_one (by positivity)]; exact_mod_cast (by omega : r + 1 ≤ 2 ^ n)
    have hqRabs : |qR| ≤ 1 := abs_le.mpr ⟨by linarith, hqLe.trans hqNext1⟩
    have hqNextabs : |qNext| ≤ 1 := abs_le.mpr ⟨by linarith [hqR0.trans hqLe], hqNext1⟩
    let α : ℝ := parisiCDF ζ qR
    let c : ℝ := (p : ℝ) * (qNext ^ (p - 1) - qR ^ (p - 1))
    have hc : 0 < c := by
      have hp1 : 0 < p - 1 := by omega
      have hpow : qR ^ (p - 1) < qNext ^ (p - 1) := pow_lt_pow_left₀ hqLt hqR0 hp1.ne'
      have hp0 : (0 : ℝ) < p := by positivity
      dsimp only [c]; exact mul_pos hp0 (sub_pos.mpr hpow)
    let f : ℝ → ℝ → ℝ := fun t y ↦
      parisiDyadicBackward (Function.update β p (Real.sqrt t)) ζ n m y
    let v : ℝ → ℝ := fun t ↦
      pSpinCovDeriv (Function.update β p (Real.sqrt t)) qNext -
        pSpinCovDeriv (Function.update β p (Real.sqrt t)) qR
    have hv_eq : ∀ t ∈ Set.Ici (0 : ℝ), v t = v t₀ + c * (t - t₀) := fun t ht ↦ by
      dsimp only [v, c]
      rw [pSpinCovDeriv_update hβ hp (Real.sqrt t) hqNextabs,
        pSpinCovDeriv_update hβ hp (Real.sqrt t) hqRabs,
        pSpinCovDeriv_update hβ hp (Real.sqrt t₀) hqNextabs,
        pSpinCovDeriv_update hβ hp (Real.sqrt t₀) hqRabs,
        Real.sq_sqrt ht, Real.sq_sqrt ht₀]
      ring
    have hv_all : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ v t₀ + c * (t - t₀) := fun t ht ↦ by
      rw [← hv_eq t ht]
      exact sub_nonneg.mpr (monotoneOn_pSpinCovDeriv
        (isAdmissiblePSpinWeights_update hβ p (Real.sqrt t))
        ⟨hqR0, hqLe.trans hqNext1⟩ ⟨hqR0.trans hqLe, hqNext1⟩ hqLe)
    have hv₀ : 0 ≤ v t₀ := by simpa using hv_all t₀ ht₀
    let L := (1 / 2 : ℝ) * (p : ℝ)
    have hL : 0 ≤ L := by positivity
    have hf_lip : ∀ t ∈ Set.Ici (0 : ℝ), ∀ a b, |f t a - f t b| ≤ |a - b| := fun t _ a b ↦
      parisiDyadicBackward_lipschitz_one _ ζ n m a b
    have hf_t_lip : ∀ t ∈ Set.Ici (0 : ℝ), ∀ y, |f t y - f t₀ y| ≤ L * |t - t₀| := fun t ht y ↦ by
      have hsub := abs_parisiDyadicBackward_update_sub_le hβ hp ζ ht ht₀ n m hlt.le y
      have hq0 : 0 ≤ (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) := by positivity
      have h1 : 1 - (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) ≤ 1 := by linarith
      exact hsub.trans (mul_le_of_le_one_right (by positivity) h1)
    have hd_var : Tendsto (fun t ↦ (t - t₀)⁻¹ *
          (parisiStepOp α (v t) (f t) x - parisiStepOp α (v t₀) (f t) x))
        (𝓝[Set.Ici 0 \ {t₀}] t₀)
        (𝓝 ((1 / 2 : ℝ) * c * (deriv (deriv (parisiStepOp α (v t₀) (f t₀))) x +
          α * (deriv (parisiStepOp α (v t₀) (f t₀)) x) ^ 2))) := by
      have hsub := tendsto_parisiStepOp_slope_var
        (parisiCDF_nonnegGen ζ qR) (parisiCDF_le_oneGen ζ qR)
        hv₀ hc hL (parisiUpdateBound_nonneg p (by linarith : 0 ≤ t₀ + 1)) ht₀ hv_all
        (fun t ht ↦ hasParisiBounds_parisiDyadicBackward_update hβ hp ζ n m hlt.le ht.1 ht.2)
        (fun t ht y ↦ hf_t_lip t ht.1 y) x
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hv_eq t ht.1]
    have hd_f : HasDerivWithinAt (fun t ↦ parisiStepOp α (v t₀) (f t) x)
        (tiltStep α (v t₀) (f t₀) (parisiDyadicDt β p ζ t₀ n m) x) (Set.Ici 0) t₀ :=
      hasDerivWithinAt_parisiStepOp_const_var (parisiCDF_nonnegGen ζ qR) hv₀ hL hL ht₀
        hf_lip hf_t_lip (fun y ↦ ih hlt.le y)
        (continuous_parisiDyadicDt hβ p ζ t₀ n m hlt.le)
        (fun y ↦ abs_parisiDyadicDt_le hβ p ζ t₀ n m hlt.le y) x
    have hd_f_slope := hasDerivWithinAt_iff_tendsto_slope.mp hd_f
    have hsum := hd_var.add hd_f_slope
    have hpar_succ : ∀ t, parisiDyadicBackward (Function.update β p (Real.sqrt t)) ζ n (m + 1) x =
        parisiStepOp α (v t) (f t) x := fun t ↦
      congrFun (parisiDyadicBackward_succ_lt _ ζ n m hlt) x
    have hdt_succ : parisiDyadicDt β p ζ t₀ n (m + 1) x =
        (1 / 2 : ℝ) * c * (deriv (deriv (parisiStepOp α (v t₀) (f t₀))) x +
          α * (deriv (parisiStepOp α (v t₀) (f t₀)) x) ^ 2) +
          tiltStep α (v t₀) (f t₀) (parisiDyadicDt β p ζ t₀ n m) x := by
      rw [parisiDyadicDt_succ_lt β p ζ t₀ n m hlt x]
      have hbw := parisiDyadicBackward_succ_lt (Function.update β p (Real.sqrt t₀)) ζ n m hlt
      let g₀ := parisiDyadicBackward (Function.update β p (Real.sqrt t₀)) ζ n (m + 1)
      change (1 / 2 : ℝ) * (p : ℝ) * (qNext ^ (p - 1) - qR ^ (p - 1)) *
          (deriv (deriv g₀) x + α * (deriv g₀ x) ^ 2) +
          tiltStep α (v t₀) (f t₀) (parisiDyadicDt β p ζ t₀ n m) x = _
      have hg₀_eq : g₀ = parisiStepOp α (v t₀) (f t₀) := hbw
      rw [hg₀_eq]
      dsimp only [c, α, v, f]
      ring
    rw [hdt_succ]
    refine hasDerivWithinAt_iff_tendsto_slope.mpr (hsum.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [hpar_succ, slope_def_field]
    ring

end ParisiDyadicTimeDerivative

end ProbabilityTheory
