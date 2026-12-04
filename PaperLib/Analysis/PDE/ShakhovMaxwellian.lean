module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollision
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian Maxwellian Moments and the Shakhov Relaxation Target

Exact velocity moment identities for the $d$-dimensional global Maxwellian
$\mathcal{M}_{\rho, u, T}(v) = \rho (2 \pi T)^{-d/2} \exp(-\lVert v - u \rVert^2 / (2 T))$
and collision-invariant conservation and heat-flux relaxation for the three-dimensional
Shakhov (1968) kinetic relaxation target
$$\mathcal{G}_{\mathrm{Shakhov}}(\xi)
  = \mathcal{M}_{\rho, u, R T}(\xi)
    \left[ 1 + (1 - \mathrm{Pr}) \frac{\langle \xi - u, q \rangle}{5 \rho R^2 T^2}
      \left( \frac{\lVert \xi - u \rVert^2}{R T} - 5 \right) \right].$$

## Main declarations

- `MeasureTheory`: `integral_globalMaxwellian`, `integral_coord_mul_globalMaxwellian`,
  `integral_coord_sq_mul_globalMaxwellian`, `integral_kineticEnergy_mul_globalMaxwellian`,
  `integral_coord_mul_coord_mul_globalMaxwellian`,
  `integral_kineticEnergy_flux_globalMaxwellian`.
- `KineticTransport`: `shakhovTarget`, `shakhovTarget_def`,
  `integral_shakhovTarget`, `integral_coord_mul_shakhovTarget`,
  `integral_kineticEnergy_mul_shakhovTarget`, `integral_heatFlux_mul_shakhovTarget`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace MeasureTheory

section Helpers

private lemma integrable_and_integral_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    obtain ⟨hfs_int, hfs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨?_, ?_⟩
    · simp_rw [Finset.sum_insert ha]
      exact hfa.add hfs_int
    · simp_rw [Finset.sum_insert ha]
      rw [integral_add hfa hfs_int, hfs_eq]

end Helpers

section OneDimGaussian

private noncomputable def gaussian1D (T x : ℝ) : ℝ :=
  (2 * Real.pi * T) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / (2 * T))

private lemma integrable_pow_mul_exp_neg_div (n : ℕ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun x : ℝ ↦ x ^ n * Real.exp (-x ^ 2 / (2 * T))) volume := by
  have hb : (0 : ℝ) < (4 * T)⁻¹ := by positivity
  have hbase : Integrable (fun x : ℝ ↦ Real.exp (-(4 * T)⁻¹ * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq hb
  have hcont : Continuous (fun x : ℝ ↦ x ^ n * Real.exp (-x ^ 2 / (2 * T))) := by
    fun_prop
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x : ℝ, |x| ^ n * Real.exp (-(4 * T)⁻¹ * x ^ 2) ≤ C := by
    have ht_top : Tendsto (fun x : ℝ ↦ x ^ n * Real.exp (-(4 * T)⁻¹ * x)) atTop (nhds 0) := by
      have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
        (tendsto_id.const_mul_atTop hb)
      have h1 := h0.const_mul (((4 * T)⁻¹) ^ n)⁻¹
      rw [mul_zero] at h1
      refine h1.congr fun x ↦ ?_
      dsimp only [Function.comp_def, id_eq]
      rw [mul_pow, ← mul_assoc, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero n (ne_of_gt hb)), one_mul, neg_mul]
    obtain ⟨R, hR⟩ := eventually_atTop.mp (ht_top.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
    let M : ℝ := max 1 (max (4 * T) R)
    refine ⟨max 1 (M ^ n), fun x ↦ ?_⟩
    by_cases hx : |x| ≤ M
    · have hexp1 : Real.exp (-(4 * T)⁻¹ * x ^ 2) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        nlinarith [sq_nonneg x]
      have hpow : |x| ^ n ≤ M ^ n := pow_le_pow_left₀ (abs_nonneg x) hx n
      have hmul : |x| ^ n * Real.exp (-(4 * T)⁻¹ * x ^ 2) ≤ M ^ n * 1 :=
        mul_le_mul hpow hexp1 (Real.exp_nonneg _) (pow_nonneg (by positivity) n)
      linarith [le_max_right (1 : ℝ) (M ^ n)]
    · push Not at hx
      have hR_le : R ≤ |x| :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_of_lt hx)
      have h1_le : 1 ≤ |x| := le_trans (le_max_left _ _) (le_of_lt hx)
      have hball := hR |x| hR_le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hball
      have hexp_le : Real.exp (-(4 * T)⁻¹ * x ^ 2) ≤ Real.exp (-(4 * T)⁻¹ * |x|) := by
        apply Real.exp_le_exp.mpr
        have hsq : |x| ≤ x ^ 2 := by
          rw [← sq_abs]
          nlinarith
        nlinarith
      have hmul : |x| ^ n * Real.exp (-(4 * T)⁻¹ * x ^ 2) ≤
          |x| ^ n * Real.exp (-(4 * T)⁻¹ * |x|) :=
        mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (abs_nonneg x) n)
      linarith [le_max_left (1 : ℝ) (M ^ n)]
  refine (hbase.const_mul C).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hexp_split : Real.exp (-x ^ 2 / (2 * T)) =
      Real.exp (-(4 * T)⁻¹ * x ^ 2) * Real.exp (-(4 * T)⁻¹ * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [hexp_split, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC x) (Real.exp_nonneg _)

private lemma integrable_pow_mul_gaussian1D (n : ℕ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun x : ℝ ↦ x ^ n * gaussian1D T x) volume := by
  have h1 := (integrable_pow_mul_exp_neg_div n hT).const_mul ((2 * Real.pi * T) ^ (-(1 / 2 : ℝ)))
  refine h1.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [gaussian1D]
  ring

private lemma integrable_gaussian1D {T : ℝ} (hT : 0 < T) :
    Integrable (gaussian1D T) volume := by
  simpa using integrable_pow_mul_gaussian1D 0 hT

private lemma integral_gaussian1D {T : ℝ} (hT : 0 < T) :
    ∫ x : ℝ, gaussian1D T x = 1 := by
  dsimp only [gaussian1D]
  rw [integral_const_mul]
  have hrewrite : (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * T))) =
      fun x : ℝ ↦ Real.exp (-(2 * T)⁻¹ * x ^ 2) := by
    ext x; congr 1; ring
  rw [hrewrite, integral_gaussian (2 * T)⁻¹]
  have hpi : Real.pi / (2 * T)⁻¹ = 2 * Real.pi * T := by field_simp
  rw [hpi, Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
  norm_num

private lemma integral_odd_pow_mul_gaussian1D (k : ℕ) (T : ℝ) :
    ∫ x : ℝ, x ^ (2 * k + 1) * gaussian1D T x = 0 := by
  have hneg : (∫ x : ℝ, (-x) ^ (2 * k + 1) * gaussian1D T (-x)) =
      ∫ x : ℝ, x ^ (2 * k + 1) * gaussian1D T x :=
    integral_neg_eq_self (fun x ↦ x ^ (2 * k + 1) * gaussian1D T x) volume
  have hodd : (fun x : ℝ ↦ (-x) ^ (2 * k + 1) * gaussian1D T (-x)) =
      fun x : ℝ ↦ -(x ^ (2 * k + 1) * gaussian1D T x) := by
    ext x
    dsimp only [gaussian1D]
    rw [Odd.neg_pow ⟨k, rfl⟩, neg_sq]
    ring
  rw [hodd, integral_neg] at hneg
  linarith

private lemma integral_id_mul_gaussian1D (T : ℝ) :
    ∫ x : ℝ, x * gaussian1D T x = 0 := by
  simpa using integral_odd_pow_mul_gaussian1D 0 T

private lemma integral_pow_three_mul_gaussian1D (T : ℝ) :
    ∫ x : ℝ, x ^ 3 * gaussian1D T x = 0 := by
  simpa using integral_odd_pow_mul_gaussian1D 1 T

private lemma integral_pow_five_mul_gaussian1D (T : ℝ) :
    ∫ x : ℝ, x ^ 5 * gaussian1D T x = 0 := by
  simpa using integral_odd_pow_mul_gaussian1D 2 T

private lemma tendsto_pow_mul_gaussian1D_atTop (k : ℕ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun x : ℝ ↦ x ^ k * gaussian1D T x) atTop (nhds 0) := by
  have hdom : Tendsto (fun x : ℝ ↦ (2 * Real.pi * T) ^ (-(1 / 2 : ℝ)) * (x ^ k * Real.exp (-x)))
      atTop (nhds 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul
      ((2 * Real.pi * T) ^ (-(1 / 2 : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    dsimp only [gaussian1D]
    positivity
  · filter_upwards [eventually_ge_atTop (2 * T)] with x hx
    dsimp only [gaussian1D]
    have hT0 : 0 ≤ T := le_of_lt hT
    have hx0 : 0 ≤ x := by linarith
    have hexp_le : Real.exp (-x ^ 2 / (2 * T)) ≤ Real.exp (-x) := by
      apply Real.exp_le_exp.mpr
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hcoeff : 0 ≤ (2 * Real.pi * T) ^ (-(1 / 2 : ℝ)) := by positivity
    have hpow : 0 ≤ x ^ k := pow_nonneg hx0 k
    calc
      x ^ k * ((2 * Real.pi * T) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / (2 * T))) =
          (2 * Real.pi * T) ^ (-(1 / 2 : ℝ)) * (x ^ k * Real.exp (-x ^ 2 / (2 * T))) := by ring
      _ ≤ (2 * Real.pi * T) ^ (-(1 / 2 : ℝ)) * (x ^ k * Real.exp (-x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hpow) hcoeff

private lemma tendsto_pow_mul_gaussian1D_atBot (k : ℕ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun x : ℝ ↦ x ^ k * gaussian1D T x) atBot (nhds 0) := by
  have hcomp : Tendsto (fun x : ℝ ↦ (-x) ^ k * gaussian1D T (-x)) atBot (nhds 0) :=
    (tendsto_pow_mul_gaussian1D_atTop k hT).comp tendsto_neg_atBot_atTop
  have hneg : Tendsto (fun x : ℝ ↦ (-1 : ℝ) ^ k * ((-x) ^ k * gaussian1D T (-x)))
      atBot (nhds 0) := by
    simpa using hcomp.const_mul ((-1 : ℝ) ^ k)
  refine hneg.congr fun x ↦ ?_
  dsimp only [Function.comp_def, gaussian1D]
  rw [neg_sq, ← mul_assoc, ← mul_pow]
  ring

private lemma integral_ibp_gaussian1D (m : ℕ) {T : ℝ} (hT : 0 < T) :
    ∫ x : ℝ, (((m : ℝ) + 1) * x ^ m - T⁻¹ * x ^ (m + 2)) * gaussian1D T x = 0 := by
  let F : ℝ → ℝ := fun x ↦ x ^ (m + 1) * gaussian1D T x
  let f' : ℝ → ℝ := fun x ↦ (((m : ℝ) + 1) * x ^ m - T⁻¹ * x ^ (m + 2)) * gaussian1D T x
  have hderiv : ∀ x : ℝ, HasDerivAt F (f' x) x := fun x ↦ by
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * x ^ m) x :=
      hasDerivAt_pow (m + 1) x
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2 / (2 * T)))
        (Real.exp (-x ^ 2 / (2 * T)) * (-2 * x / (2 * T))) x := by
      have hinner : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / (2 * T)) (-2 * x / (2 * T)) x := by
        simpa [mul_comm] using ((hasDerivAt_pow 2 x).neg.div_const (2 * T))
      exact hinner.exp
    have hg : HasDerivAt (gaussian1D T) (gaussian1D T x * (-x / T)) x := by
      have hg0 := hexp.const_mul ((2 * Real.pi * T) ^ (-(1 / 2 : ℝ)))
      convert hg0 using 1
      · unfold gaussian1D; ext y; ring
      · dsimp only [gaussian1D]; field_simp
    convert hp.mul hg using 1
    dsimp only [f', gaussian1D]
    push_cast
    field_simp
    ring
  have hint : Integrable f' volume := by
    have h1 := (integrable_pow_mul_gaussian1D m hT).const_mul ((m : ℝ) + 1)
    have h2 := (integrable_pow_mul_gaussian1D (m + 2) hT).const_mul T⁻¹
    refine (h1.sub h2).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [f', Pi.sub_apply]
    ring
  have h0 := integral_of_hasDerivAt_of_tendsto hderiv hint
    (tendsto_pow_mul_gaussian1D_atBot (m + 1) hT)
    (tendsto_pow_mul_gaussian1D_atTop (m + 1) hT)
  simpa [f'] using h0

private lemma integral_sq_mul_gaussian1D {T : ℝ} (hT : 0 < T) :
    ∫ x : ℝ, x ^ 2 * gaussian1D T x = T := by
  have hibp := integral_ibp_gaussian1D 0 hT
  have h1 : Integrable (fun x : ℝ ↦ (1 : ℝ) * gaussian1D T x) volume := by
    simpa using integrable_gaussian1D hT
  have h2 : Integrable (fun x : ℝ ↦ T⁻¹ * (x ^ 2 * gaussian1D T x)) volume :=
    (integrable_pow_mul_gaussian1D 2 hT).const_mul T⁻¹
  have hsplit : ∀ x : ℝ, ((((0 : ℕ) : ℝ) + 1) * x ^ 0 - T⁻¹ * x ^ (0 + 2)) * gaussian1D T x =
      (1 : ℝ) * gaussian1D T x - T⁻¹ * (x ^ 2 * gaussian1D T x) := fun x ↦ by
    push_cast; ring
  simp_rw [hsplit] at hibp
  rw [integral_sub h1 h2, integral_const_mul, integral_const_mul, integral_gaussian1D hT] at hibp
  have hinv : T⁻¹ * (∫ x : ℝ, x ^ 2 * gaussian1D T x) = 1 := by linarith
  calc
    ∫ x : ℝ, x ^ 2 * gaussian1D T x = T * (T⁻¹ * ∫ x : ℝ, x ^ 2 * gaussian1D T x) := by
      field_simp
    _ = T * 1 := by rw [hinv]
    _ = T := mul_one T

private lemma integral_pow_four_mul_gaussian1D {T : ℝ} (hT : 0 < T) :
    ∫ x : ℝ, x ^ 4 * gaussian1D T x = 3 * T ^ 2 := by
  have hibp := integral_ibp_gaussian1D 2 hT
  have h1 : Integrable (fun x : ℝ ↦ (3 : ℝ) * (x ^ 2 * gaussian1D T x)) volume :=
    (integrable_pow_mul_gaussian1D 2 hT).const_mul 3
  have h2 : Integrable (fun x : ℝ ↦ T⁻¹ * (x ^ 4 * gaussian1D T x)) volume :=
    (integrable_pow_mul_gaussian1D 4 hT).const_mul T⁻¹
  have hsplit : ∀ x : ℝ, ((((2 : ℕ) : ℝ) + 1) * x ^ 2 - T⁻¹ * x ^ (2 + 2)) * gaussian1D T x =
      (3 : ℝ) * (x ^ 2 * gaussian1D T x) - T⁻¹ * (x ^ 4 * gaussian1D T x) := fun x ↦ by
    push_cast; ring
  simp_rw [hsplit] at hibp
  rw [integral_sub h1 h2, integral_const_mul, integral_const_mul,
    integral_sq_mul_gaussian1D hT] at hibp
  have hinv : T⁻¹ * (∫ x : ℝ, x ^ 4 * gaussian1D T x) = 3 * T := by linarith
  calc
    ∫ x : ℝ, x ^ 4 * gaussian1D T x = T * (T⁻¹ * ∫ x : ℝ, x ^ 4 * gaussian1D T x) := by
      field_simp
    _ = T * (3 * T) := by rw [hinv]
    _ = 3 * T ^ 2 := by ring

private lemma integral_pow_six_mul_gaussian1D {T : ℝ} (hT : 0 < T) :
    ∫ x : ℝ, x ^ 6 * gaussian1D T x = 15 * T ^ 3 := by
  have hibp := integral_ibp_gaussian1D 4 hT
  have h1 : Integrable (fun x : ℝ ↦ (5 : ℝ) * (x ^ 4 * gaussian1D T x)) volume :=
    (integrable_pow_mul_gaussian1D 4 hT).const_mul 5
  have h2 : Integrable (fun x : ℝ ↦ T⁻¹ * (x ^ 6 * gaussian1D T x)) volume :=
    (integrable_pow_mul_gaussian1D 6 hT).const_mul T⁻¹
  have hsplit : ∀ x : ℝ, ((((4 : ℕ) : ℝ) + 1) * x ^ 4 - T⁻¹ * x ^ (4 + 2)) * gaussian1D T x =
      (5 : ℝ) * (x ^ 4 * gaussian1D T x) - T⁻¹ * (x ^ 6 * gaussian1D T x) := fun x ↦ by
    push_cast; ring
  simp_rw [hsplit] at hibp
  rw [integral_sub h1 h2, integral_const_mul, integral_const_mul,
    integral_pow_four_mul_gaussian1D hT] at hibp
  have hinv : T⁻¹ * (∫ x : ℝ, x ^ 6 * gaussian1D T x) = 15 * T ^ 2 := by linarith
  calc
    ∫ x : ℝ, x ^ 6 * gaussian1D T x = T * (T⁻¹ * ∫ x : ℝ, x ^ 6 * gaussian1D T x) := by
      field_simp
    _ = T * (15 * T ^ 2) := by rw [hinv]
    _ = 15 * T ^ 3 := by ring

end OneDimGaussian

section MultiDimMaxwellian

private lemma globalMaxwellian_zero_eq_prod {d : ℕ} (ρ : ℝ) {T : ℝ} (hT : 0 < T)
    (w : EuclideanSpace ℝ (Fin d)) :
    globalMaxwellian ρ 0 T w = ρ * ∏ i : Fin d, gaussian1D T (w.ofLp i) := by
  simp only [globalMaxwellian_apply, sub_zero, gaussian1D, Finset.prod_mul_distrib]
  have hpi : ∏ _i : Fin d, (2 * Real.pi * T) ^ (-(1 / 2 : ℝ)) =
      (2 * Real.pi * T) ^ (-(d : ℝ) / 2) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hexp : ∏ i : Fin d, Real.exp (-(w.ofLp i) ^ 2 / (2 * T)) =
      Real.exp (-‖w‖ ^ 2 / (2 * T)) := by
    rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs, ← Finset.sum_div, Finset.sum_neg_distrib]
  rw [hpi, hexp]
  ring

private lemma integrable_centered_prod_globalMaxwellian {d : ℕ} (ρ : ℝ) {T : ℝ} (hT : 0 < T)
    (m : Fin d → ℕ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (∏ i : Fin d, (w.ofLp i) ^ (m i)) * globalMaxwellian ρ 0 T w) volume := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ))
      volume (Measure.pi fun _ : Fin d ↦ volume) :=
    PiLp.volume_preserving_ofLp (Fin d)
  have hpi : Integrable (fun z : Fin d → ℝ ↦
      ∏ i : Fin d, (z i ^ (m i) * gaussian1D T (z i))) (Measure.pi fun _ : Fin d ↦ volume) :=
    Integrable.fintype_prod fun i ↦ integrable_pow_mul_gaussian1D (m i) hT
  have hcomp : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      ∏ i : Fin d, (w.ofLp i ^ (m i) * gaussian1D T (w.ofLp i))) volume :=
    hmp.integrable_comp_of_integrable hpi
  refine (hcomp.const_mul ρ).congr (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [globalMaxwellian_zero_eq_prod ρ hT w, Finset.prod_mul_distrib]
  ring

private lemma integral_centered_prod_globalMaxwellian {d : ℕ} (ρ : ℝ) {T : ℝ} (hT : 0 < T)
    (m : Fin d → ℕ) :
    (∫ w : EuclideanSpace ℝ (Fin d),
      (∏ i : Fin d, (w.ofLp i) ^ (m i)) * globalMaxwellian ρ 0 T w) =
      ρ * ∏ i : Fin d, ∫ x : ℝ, x ^ (m i) * gaussian1D T x := by
  have hrew : (fun w : EuclideanSpace ℝ (Fin d) ↦
      (∏ i : Fin d, (w.ofLp i) ^ (m i)) * globalMaxwellian ρ 0 T w) =
      fun w ↦ ρ * ∏ i : Fin d, ((w.ofLp i) ^ (m i) * gaussian1D T (w.ofLp i)) := by
    ext w
    rw [globalMaxwellian_zero_eq_prod ρ hT w, Finset.prod_mul_distrib]
    ring
  rw [hrew, integral_const_mul]
  congr 1
  have hmp : MeasurePreserving (@WithLp.toLp 2 (Fin d → ℝ))
      (Measure.pi fun _ : Fin d ↦ volume) volume :=
    PiLp.volume_preserving_toLp (Fin d)
  have hpi : (∫ z : Fin d → ℝ,
      ∏ i : Fin d, (z i ^ (m i) * gaussian1D T (z i)) ∂Measure.pi fun _ : Fin d ↦ volume) =
      ∏ i : Fin d, ∫ x : ℝ, x ^ (m i) * gaussian1D T x :=
    integral_fintype_prod_eq_prod (fun i x ↦ x ^ (m i) * gaussian1D T x)
  rw [← hpi, ← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]

private lemma integral_shift_globalMaxwellian {d : ℕ} (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ v : EuclideanSpace ℝ (Fin d), g (v - u) * globalMaxwellian ρ u T v) =
      ∫ w : EuclideanSpace ℝ (Fin d), g w * globalMaxwellian ρ 0 T w := by
  have hadd := integral_add_right_eq_self (μ := volume)
    (fun w : EuclideanSpace ℝ (Fin d) ↦ g w * globalMaxwellian ρ 0 T w) (-u)
  rw [← hadd]
  congr 1 with v
  simp [globalMaxwellian_apply, sub_eq_add_neg]

private lemma integrable_centered_single_globalMaxwellian {d : ℕ} (ρ : ℝ) {T : ℝ} (hT : 0 < T)
    (i : Fin d) (k : ℕ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (w.ofLp i) ^ k * globalMaxwellian ρ 0 T w) volume := by
  refine (integrable_centered_prod_globalMaxwellian ρ hT (Pi.single i k)).congr
    (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  congr 1
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma integral_centered_single_globalMaxwellian {d : ℕ} (ρ : ℝ) {T : ℝ} (hT : 0 < T)
    (i : Fin d) (k : ℕ) :
    (∫ w : EuclideanSpace ℝ (Fin d), (w.ofLp i) ^ k * globalMaxwellian ρ 0 T w) =
      ρ * ∫ x : ℝ, x ^ k * gaussian1D T x := by
  have hm := integral_centered_prod_globalMaxwellian ρ hT (Pi.single i k)
  have hprod_lhs : (fun w : EuclideanSpace ℝ (Fin d) ↦
      (∏ j : Fin d, (w.ofLp j) ^ (Pi.single i k j)) * globalMaxwellian ρ 0 T w) =
      fun w ↦ (w.ofLp i) ^ k * globalMaxwellian ρ 0 T w := by
    ext w
    congr 1
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hprod_lhs] at hm
  rw [hm, Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [hji, integral_gaussian1D hT]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma integrable_centered_pair_globalMaxwellian {d : ℕ} (ρ : ℝ) {T : ℝ} (hT : 0 < T)
    {i j : Fin d} (hij : i ≠ j) (a b : ℕ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (w.ofLp i) ^ a * (w.ofLp j) ^ b * globalMaxwellian ρ 0 T w) volume := by
  let m : Fin d → ℕ := fun r ↦ if r = i then a else if r = j then b else 0
  refine (integrable_centered_prod_globalMaxwellian ρ hT m).congr
    (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : ∏ r ∈ (Finset.univ.erase i).erase j, (w.ofLp r) ^ (m r) = 1 := by
    refine Finset.prod_eq_one fun r hr ↦ ?_
    have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
    have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    simp [m, hri, hrj]
  rw [hrest, mul_one]
  simp [m, hij.symm]

private lemma integral_centered_pair_globalMaxwellian {d : ℕ} (ρ : ℝ) {T : ℝ} (hT : 0 < T)
    {i j : Fin d} (hij : i ≠ j) (a b : ℕ) :
    (∫ w : EuclideanSpace ℝ (Fin d),
      (w.ofLp i) ^ a * (w.ofLp j) ^ b * globalMaxwellian ρ 0 T w) =
      ρ * (∫ x : ℝ, x ^ a * gaussian1D T x) * (∫ x : ℝ, x ^ b * gaussian1D T x) := by
  let m : Fin d → ℕ := fun r ↦ if r = i then a else if r = j then b else 0
  have hm := integral_centered_prod_globalMaxwellian ρ hT m
  have hprod_lhs : (fun w : EuclideanSpace ℝ (Fin d) ↦
      (∏ r : Fin d, (w.ofLp r) ^ (m r)) * globalMaxwellian ρ 0 T w) =
      fun w ↦ (w.ofLp i) ^ a * (w.ofLp j) ^ b * globalMaxwellian ρ 0 T w := by
    ext w
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∏ r ∈ (Finset.univ.erase i).erase j, (w.ofLp r) ^ (m r) = 1 := by
      refine Finset.prod_eq_one fun r hr ↦ ?_
      have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
      have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [m, hri, hrj]
    rw [hrest, mul_one]
    simp [m, hij.symm]
  rw [hprod_lhs] at hm
  rw [hm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : ∏ r ∈ (Finset.univ.erase i).erase j, ∫ x : ℝ, x ^ (m r) * gaussian1D T x = 1 := by
    refine Finset.prod_eq_one fun r hr ↦ ?_
    have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
    have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    simp [m, hri, hrj, integral_gaussian1D hT]
  rw [hrest, mul_one]
  simp [m, hij.symm, mul_assoc]

/-- Total mass moment of `globalMaxwellian`:
$\int_{\mathbb{R}^d} \mathcal{M}_{\rho, u, T}(v)\,\mathrm{d}v = \rho$ for $T > 0$. -/
theorem integral_globalMaxwellian {d : ℕ} (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {T : ℝ}
    (hT : 0 < T) :
    ∫ v : EuclideanSpace ℝ (Fin d), globalMaxwellian ρ u T v = ρ := by
  have h0 : (∫ v : EuclideanSpace ℝ (Fin d), globalMaxwellian ρ u T v) =
      ∫ w : EuclideanSpace ℝ (Fin d), globalMaxwellian ρ 0 T w := by
    simpa using integral_shift_globalMaxwellian ρ u T (fun _ ↦ 1)
  have h1 := integral_centered_prod_globalMaxwellian (d := d) ρ hT (fun _ ↦ 0)
  simp only [pow_zero, Finset.prod_const_one, one_mul, integral_gaussian1D hT] at h1
  rw [h0, h1, mul_one]

/-- First velocity coordinate moment of `globalMaxwellian`:
$\int_{\mathbb{R}^d} v_i \mathcal{M}_{\rho, u, T}(v)\,\mathrm{d}v = \rho u_i$ for $T > 0$. -/
theorem integral_coord_mul_globalMaxwellian {d : ℕ} (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 < T) (i : Fin d) :
    ∫ v : EuclideanSpace ℝ (Fin d), v.ofLp i * globalMaxwellian ρ u T v = ρ * u.ofLp i := by
  have hrew : (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i * globalMaxwellian ρ u T v) =
      fun v ↦ ((v - u).ofLp i + u.ofLp i) * globalMaxwellian ρ u T v := by
    ext v; simp
  rw [hrew, integral_shift_globalMaxwellian ρ u T (fun w ↦ w.ofLp i + u.ofLp i)]
  have hint1 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      w.ofLp i * globalMaxwellian ρ 0 T w) volume := by
    simpa using integrable_centered_single_globalMaxwellian ρ hT i 1
  have hint2 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      u.ofLp i * globalMaxwellian ρ 0 T w) volume := by
    simpa using (integrable_centered_single_globalMaxwellian ρ hT i 0).const_mul (u.ofLp i)
  have hsplit : ∀ w : EuclideanSpace ℝ (Fin d),
      (w.ofLp i + u.ofLp i) * globalMaxwellian ρ 0 T w =
      w.ofLp i * globalMaxwellian ρ 0 T w + u.ofLp i * globalMaxwellian ρ 0 T w := fun w ↦ by ring
  simp_rw [hsplit]
  rw [integral_add hint1 hint2]
  have hw0 : ∫ w : EuclideanSpace ℝ (Fin d), w.ofLp i * globalMaxwellian ρ 0 T w = 0 := by
    simpa [integral_id_mul_gaussian1D T] using integral_centered_single_globalMaxwellian ρ hT i 1
  rw [hw0, zero_add, integral_const_mul, integral_globalMaxwellian ρ 0 hT]
  ring

/-- Second-order diagonal velocity moment of `globalMaxwellian`:
$\int_{\mathbb{R}^d} v_i^2 \mathcal{M}_{\rho, u, T}(v)\,\mathrm{d}v = \rho (u_i^2 + T)$
for $T > 0$. -/
theorem integral_coord_sq_mul_globalMaxwellian {d : ℕ} (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 < T) (i : Fin d) :
    ∫ v : EuclideanSpace ℝ (Fin d), (v.ofLp i) ^ 2 * globalMaxwellian ρ u T v =
      ρ * (u.ofLp i ^ 2 + T) := by
  have hrew : (fun v : EuclideanSpace ℝ (Fin d) ↦ (v.ofLp i) ^ 2 * globalMaxwellian ρ u T v) =
      fun v ↦ ((v - u).ofLp i + u.ofLp i) ^ 2 * globalMaxwellian ρ u T v := by
    ext v; simp
  rw [hrew, integral_shift_globalMaxwellian ρ u T (fun w ↦ (w.ofLp i + u.ofLp i) ^ 2)]
  have hint_sq : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (w.ofLp i) ^ 2 * globalMaxwellian ρ 0 T w) volume :=
    integrable_centered_single_globalMaxwellian ρ hT i 2
  have hint_lin : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (2 * u.ofLp i) * (w.ofLp i * globalMaxwellian ρ 0 T w)) volume := by
    simpa using (integrable_centered_single_globalMaxwellian ρ hT i 1).const_mul (2 * u.ofLp i)
  have hint_const : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (u.ofLp i ^ 2) * globalMaxwellian ρ 0 T w) volume := by
    simpa using (integrable_centered_single_globalMaxwellian ρ hT i 0).const_mul (u.ofLp i ^ 2)
  have hint12 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (w.ofLp i) ^ 2 * globalMaxwellian ρ 0 T w +
        (2 * u.ofLp i) * (w.ofLp i * globalMaxwellian ρ 0 T w)) volume :=
    hint_sq.add hint_lin
  have hsplit : ∀ w : EuclideanSpace ℝ (Fin d),
      (w.ofLp i + u.ofLp i) ^ 2 * globalMaxwellian ρ 0 T w =
      ((w.ofLp i) ^ 2 * globalMaxwellian ρ 0 T w +
        (2 * u.ofLp i) * (w.ofLp i * globalMaxwellian ρ 0 T w)) +
        (u.ofLp i ^ 2) * globalMaxwellian ρ 0 T w := fun w ↦ by ring
  simp_rw [hsplit]
  rw [integral_add hint12 hint_const, integral_add hint_sq hint_lin]
  have hval_sq : ∫ w : EuclideanSpace ℝ (Fin d),
      (w.ofLp i) ^ 2 * globalMaxwellian ρ 0 T w = ρ * T := by
    simpa [integral_sq_mul_gaussian1D hT] using integral_centered_single_globalMaxwellian ρ hT i 2
  have hval_lin : ∫ w : EuclideanSpace ℝ (Fin d),
      (2 * u.ofLp i) * (w.ofLp i * globalMaxwellian ρ 0 T w) = 0 := by
    rw [integral_const_mul, integral_coord_mul_globalMaxwellian ρ 0 hT i]
    simp
  rw [hval_sq, hval_lin, integral_const_mul, integral_globalMaxwellian ρ 0 hT]
  ring

/-- Second-order velocity moment tensor of `globalMaxwellian`:
$\int_{\mathbb{R}^d} v_i v_j \mathcal{M}_{\rho, u, T}(v)\,\mathrm{d}v
= \rho u_i u_j + \rho T \delta_{ij}$ for $T > 0$. -/
theorem integral_coord_mul_coord_mul_globalMaxwellian {d : ℕ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) (i j : Fin d) :
    ∫ v : EuclideanSpace ℝ (Fin d), v.ofLp i * v.ofLp j * globalMaxwellian ρ u T v =
      ρ * u.ofLp i * u.ofLp j + if i = j then ρ * T else 0 := by
  rcases eq_or_ne i j with rfl | hij
  · simp only [↓reduceIte, ← sq]
    rw [integral_coord_sq_mul_globalMaxwellian ρ u hT i]
    ring
  · simp only [hij, ↓reduceIte, add_zero]
    have hrew : (fun v : EuclideanSpace ℝ (Fin d) ↦
        v.ofLp i * v.ofLp j * globalMaxwellian ρ u T v) =
        fun v ↦ ((v - u).ofLp i + u.ofLp i) * ((v - u).ofLp j + u.ofLp j) *
          globalMaxwellian ρ u T v := by
      ext v; simp
    rw [hrew, integral_shift_globalMaxwellian ρ u T
      (fun w ↦ (w.ofLp i + u.ofLp i) * (w.ofLp j + u.ofLp j))]
    have h1 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        (w.ofLp i) ^ 1 * (w.ofLp j) ^ 1 * globalMaxwellian ρ 0 T w) volume :=
      integrable_centered_pair_globalMaxwellian ρ hT hij 1 1
    have h2 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        u.ofLp j * (w.ofLp i * globalMaxwellian ρ 0 T w)) volume := by
      simpa using (integrable_centered_single_globalMaxwellian ρ hT i 1).const_mul (u.ofLp j)
    have h3 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        u.ofLp i * (w.ofLp j * globalMaxwellian ρ 0 T w)) volume := by
      simpa using (integrable_centered_single_globalMaxwellian ρ hT j 1).const_mul (u.ofLp i)
    have h4 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        (u.ofLp i * u.ofLp j) * globalMaxwellian ρ 0 T w) volume := by
      simpa using
        (integrable_centered_single_globalMaxwellian ρ hT i 0).const_mul (u.ofLp i * u.ofLp j)
    have h12 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        (w.ofLp i) ^ 1 * (w.ofLp j) ^ 1 * globalMaxwellian ρ 0 T w +
          u.ofLp j * (w.ofLp i * globalMaxwellian ρ 0 T w)) volume :=
      h1.add h2
    have h123 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        ((w.ofLp i) ^ 1 * (w.ofLp j) ^ 1 * globalMaxwellian ρ 0 T w +
          u.ofLp j * (w.ofLp i * globalMaxwellian ρ 0 T w)) +
          u.ofLp i * (w.ofLp j * globalMaxwellian ρ 0 T w)) volume :=
      h12.add h3
    have hsplit : ∀ w : EuclideanSpace ℝ (Fin d),
        (w.ofLp i + u.ofLp i) * (w.ofLp j + u.ofLp j) * globalMaxwellian ρ 0 T w =
        (((w.ofLp i) ^ 1 * (w.ofLp j) ^ 1 * globalMaxwellian ρ 0 T w) +
          u.ofLp j * (w.ofLp i * globalMaxwellian ρ 0 T w)) +
          u.ofLp i * (w.ofLp j * globalMaxwellian ρ 0 T w) +
          (u.ofLp i * u.ofLp j) * globalMaxwellian ρ 0 T w := fun w ↦ by ring
    simp_rw [hsplit]
    rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2]
    have hv1 : ∫ w : EuclideanSpace ℝ (Fin d),
        (w.ofLp i) ^ 1 * (w.ofLp j) ^ 1 * globalMaxwellian ρ 0 T w = 0 := by
      simpa [integral_id_mul_gaussian1D T] using
        integral_centered_pair_globalMaxwellian ρ hT hij 1 1
    have hv2 : ∫ w : EuclideanSpace ℝ (Fin d),
        u.ofLp j * (w.ofLp i * globalMaxwellian ρ 0 T w) = 0 := by
      rw [integral_const_mul, integral_coord_mul_globalMaxwellian ρ 0 hT i]
      simp
    have hv3 : ∫ w : EuclideanSpace ℝ (Fin d),
        u.ofLp i * (w.ofLp j * globalMaxwellian ρ 0 T w) = 0 := by
      rw [integral_const_mul, integral_coord_mul_globalMaxwellian ρ 0 hT j]
      simp
    rw [hv1, hv2, hv3, zero_add, zero_add, zero_add, integral_const_mul,
      integral_globalMaxwellian ρ 0 hT]
    ring

/-- Kinetic energy moment of `globalMaxwellian`:
$\int_{\mathbb{R}^d} \frac{1}{2}\lVert v \rVert^2 \mathcal{M}_{\rho, u, T}(v)\,\mathrm{d}v
= \frac{1}{2}\rho \lVert u \rVert^2 + \frac{d}{2}\rho T$ for $T > 0$. -/
theorem integral_kineticEnergy_mul_globalMaxwellian {d : ℕ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) :
    ∫ v : EuclideanSpace ℝ (Fin d), (1 / 2 : ℝ) * ‖v‖ ^ 2 * globalMaxwellian ρ u T v =
      (1 / 2 : ℝ) * ρ * ‖u‖ ^ 2 + (d : ℝ) / 2 * ρ * T := by
  have hint_coord : ∀ i : Fin d, Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (v.ofLp i) ^ 2 * globalMaxwellian ρ u T v) volume := fun i ↦ by
    have hshift : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        (w.ofLp i + u.ofLp i) ^ 2 * globalMaxwellian ρ 0 T w) volume := by
      have h1 := integrable_centered_single_globalMaxwellian ρ hT i 2
      have h2 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
          (2 * u.ofLp i) * (w.ofLp i * globalMaxwellian ρ 0 T w)) volume := by
        simpa using (integrable_centered_single_globalMaxwellian ρ hT i 1).const_mul (2 * u.ofLp i)
      have h3 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
          (u.ofLp i ^ 2) * globalMaxwellian ρ 0 T w) volume := by
        simpa using (integrable_centered_single_globalMaxwellian ρ hT i 0).const_mul (u.ofLp i ^ 2)
      refine ((h1.add h2).add h3).congr (Eventually.of_forall fun w ↦ ?_)
      dsimp only [Pi.add_apply]; ring
    have hcomp := (MeasurePreserving.id volume).integrable_comp_of_integrable hshift
    have hsub := hcomp.comp_sub_right u
    refine hsub.congr (Eventually.of_forall fun v ↦ ?_)
    simp [globalMaxwellian_apply]
  have hsum : ∀ v : EuclideanSpace ℝ (Fin d), (1 / 2 : ℝ) * ‖v‖ ^ 2 * globalMaxwellian ρ u T v =
      (1 / 2 : ℝ) * ∑ i : Fin d, (v.ofLp i) ^ 2 * globalMaxwellian ρ u T v := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq, mul_assoc, Finset.sum_mul]
    simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hsum]
  rw [integral_const_mul, (integrable_and_integral_finset_sum_real _ (fun i _ ↦ hint_coord i)).2]
  simp_rw [integral_coord_sq_mul_globalMaxwellian ρ u hT, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  have hunorm : ∑ i : Fin d, u.ofLp i ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hunorm, nsmul_eq_mul]
  ring

/-- Kinetic energy flux moment of `globalMaxwellian`:
$\int_{\mathbb{R}^d} \frac{1}{2}\lVert v \rVert^2 v_i \mathcal{M}_{\rho, u, T}(v)\,\mathrm{d}v
= \left(\frac{1}{2}\rho \lVert u \rVert^2 + \frac{d + 2}{2}\rho T\right) u_i$ for $T > 0$. -/
theorem integral_kineticEnergy_flux_globalMaxwellian {d : ℕ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) (i : Fin d) :
    ∫ v : EuclideanSpace ℝ (Fin d),
        (1 / 2 : ℝ) * ‖v‖ ^ 2 * v.ofLp i * globalMaxwellian ρ u T v =
      ((1 / 2 : ℝ) * ρ * ‖u‖ ^ 2 + ((d : ℝ) + 2) / 2 * ρ * T) * u.ofLp i := by
  have hrew : (fun v : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ‖v‖ ^ 2 * v.ofLp i * globalMaxwellian ρ u T v) =
      fun v ↦ ((1 / 2 : ℝ) * ‖(v - u) + u‖ ^ 2 * ((v - u).ofLp i + u.ofLp i)) *
        globalMaxwellian ρ u T v := by
    ext v; simp
  rw [hrew, integral_shift_globalMaxwellian ρ u T
    (fun w ↦ (1 / 2 : ℝ) * ‖w + u‖ ^ 2 * (w.ofLp i + u.ofLp i))]
  have hterm : ∀ j : Fin d, Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (w.ofLp j + u.ofLp j) ^ 2 * (w.ofLp i + u.ofLp i) * globalMaxwellian ρ 0 T w) volume ∧
      (∫ w : EuclideanSpace ℝ (Fin d),
        (w.ofLp j + u.ofLp j) ^ 2 * (w.ofLp i + u.ofLp i) * globalMaxwellian ρ 0 T w) =
      ρ * (u.ofLp j ^ 2 + T) * u.ofLp i + if j = i then 2 * ρ * T * u.ofLp i else 0 := by
    intro j
    rcases eq_or_ne j i with rfl | hji
    · simp only [↓reduceIte]
      have ha := integrable_centered_single_globalMaxwellian ρ hT j 3
      have hb : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
          (3 * u.ofLp j) * ((w.ofLp j) ^ 2 * globalMaxwellian ρ 0 T w)) volume :=
        (integrable_centered_single_globalMaxwellian ρ hT j 2).const_mul (3 * u.ofLp j)
      have hc : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
          (3 * u.ofLp j ^ 2) * ((w.ofLp j) ^ 1 * globalMaxwellian ρ 0 T w)) volume :=
        (integrable_centered_single_globalMaxwellian ρ hT j 1).const_mul (3 * u.ofLp j ^ 2)
      have hd : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
          (u.ofLp j ^ 3) * ((w.ofLp j) ^ 0 * globalMaxwellian ρ 0 T w)) volume :=
        (integrable_centered_single_globalMaxwellian ρ hT j 0).const_mul (u.ofLp j ^ 3)
      have hab : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
          (w.ofLp j) ^ 3 * globalMaxwellian ρ 0 T w +
            (3 * u.ofLp j) * ((w.ofLp j) ^ 2 * globalMaxwellian ρ 0 T w)) volume := ha.add hb
      have habc : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
          ((w.ofLp j) ^ 3 * globalMaxwellian ρ 0 T w +
            (3 * u.ofLp j) * ((w.ofLp j) ^ 2 * globalMaxwellian ρ 0 T w)) +
            (3 * u.ofLp j ^ 2) * ((w.ofLp j) ^ 1 * globalMaxwellian ρ 0 T w)) volume := hab.add hc
      have hsp : ∀ w : EuclideanSpace ℝ (Fin d),
          (w.ofLp j + u.ofLp j) ^ 2 * (w.ofLp j + u.ofLp j) * globalMaxwellian ρ 0 T w =
          (((w.ofLp j) ^ 3 * globalMaxwellian ρ 0 T w +
            (3 * u.ofLp j) * ((w.ofLp j) ^ 2 * globalMaxwellian ρ 0 T w)) +
            (3 * u.ofLp j ^ 2) * ((w.ofLp j) ^ 1 * globalMaxwellian ρ 0 T w)) +
            (u.ofLp j ^ 3) * ((w.ofLp j) ^ 0 * globalMaxwellian ρ 0 T w) := fun w ↦ by ring
      refine ⟨(habc.add hd).congr (Eventually.of_forall fun w ↦ (hsp w).symm), ?_⟩
      simp_rw [hsp]
      rw [integral_add habc hd, integral_add hab hc, integral_add ha hb,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_centered_single_globalMaxwellian ρ hT j 3,
        integral_centered_single_globalMaxwellian ρ hT j 2,
        integral_centered_single_globalMaxwellian ρ hT j 1,
        integral_centered_single_globalMaxwellian ρ hT j 0]
      simp only [pow_one, pow_zero, one_mul]
      rw [integral_pow_three_mul_gaussian1D T, integral_sq_mul_gaussian1D hT,
        integral_id_mul_gaussian1D T, integral_gaussian1D hT]
      ring
    · simp only [hji, ↓reduceIte, add_zero]
      have ha := integrable_centered_pair_globalMaxwellian ρ hT hji 2 1
      have hb : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
          u.ofLp i * ((w.ofLp j) ^ 2 * globalMaxwellian ρ 0 T w)) volume :=
        (integrable_centered_single_globalMaxwellian ρ hT j 2).const_mul (u.ofLp i)
      have hc : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
          (2 * u.ofLp j) * ((w.ofLp j) ^ 1 * (w.ofLp i) ^ 1 * globalMaxwellian ρ 0 T w)) volume :=
        (integrable_centered_pair_globalMaxwellian ρ hT hji 1 1).const_mul (2 * u.ofLp j)
      have hd : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
          (2 * u.ofLp j * u.ofLp i) * ((w.ofLp j) ^ 1 * globalMaxwellian ρ 0 T w)) volume :=
        (integrable_centered_single_globalMaxwellian ρ hT j 1).const_mul (2 * u.ofLp j * u.ofLp i)
      have he : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
          (u.ofLp j ^ 2) * ((w.ofLp i) ^ 1 * globalMaxwellian ρ 0 T w)) volume :=
        (integrable_centered_single_globalMaxwellian ρ hT i 1).const_mul (u.ofLp j ^ 2)
      have hf : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
          (u.ofLp j ^ 2 * u.ofLp i) * ((w.ofLp j) ^ 0 * globalMaxwellian ρ 0 T w)) volume :=
        (integrable_centered_single_globalMaxwellian ρ hT j 0).const_mul (u.ofLp j ^ 2 * u.ofLp i)
      have hab : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
          (w.ofLp j) ^ 2 * (w.ofLp i) ^ 1 * globalMaxwellian ρ 0 T w +
            u.ofLp i * ((w.ofLp j) ^ 2 * globalMaxwellian ρ 0 T w)) volume := ha.add hb
      have habc : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
          ((w.ofLp j) ^ 2 * (w.ofLp i) ^ 1 * globalMaxwellian ρ 0 T w +
            u.ofLp i * ((w.ofLp j) ^ 2 * globalMaxwellian ρ 0 T w)) +
            (2 * u.ofLp j) * ((w.ofLp j) ^ 1 * (w.ofLp i) ^ 1 * globalMaxwellian ρ 0 T w)) volume :=
        hab.add hc
      have habcd : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
          (((w.ofLp j) ^ 2 * (w.ofLp i) ^ 1 * globalMaxwellian ρ 0 T w +
            u.ofLp i * ((w.ofLp j) ^ 2 * globalMaxwellian ρ 0 T w)) +
            (2 * u.ofLp j) * ((w.ofLp j) ^ 1 * (w.ofLp i) ^ 1 * globalMaxwellian ρ 0 T w)) +
            (2 * u.ofLp j * u.ofLp i) * ((w.ofLp j) ^ 1 * globalMaxwellian ρ 0 T w)) volume :=
        habc.add hd
      have habcde : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
          ((((w.ofLp j) ^ 2 * (w.ofLp i) ^ 1 * globalMaxwellian ρ 0 T w +
            u.ofLp i * ((w.ofLp j) ^ 2 * globalMaxwellian ρ 0 T w)) +
            (2 * u.ofLp j) * ((w.ofLp j) ^ 1 * (w.ofLp i) ^ 1 * globalMaxwellian ρ 0 T w)) +
            (2 * u.ofLp j * u.ofLp i) * ((w.ofLp j) ^ 1 * globalMaxwellian ρ 0 T w)) +
            (u.ofLp j ^ 2) * ((w.ofLp i) ^ 1 * globalMaxwellian ρ 0 T w)) volume :=
        habcd.add he
      have hsp : ∀ w : EuclideanSpace ℝ (Fin d),
          (w.ofLp j + u.ofLp j) ^ 2 * (w.ofLp i + u.ofLp i) * globalMaxwellian ρ 0 T w =
          (((((w.ofLp j) ^ 2 * (w.ofLp i) ^ 1 * globalMaxwellian ρ 0 T w +
            u.ofLp i * ((w.ofLp j) ^ 2 * globalMaxwellian ρ 0 T w)) +
            (2 * u.ofLp j) * ((w.ofLp j) ^ 1 * (w.ofLp i) ^ 1 * globalMaxwellian ρ 0 T w)) +
            (2 * u.ofLp j * u.ofLp i) * ((w.ofLp j) ^ 1 * globalMaxwellian ρ 0 T w)) +
            (u.ofLp j ^ 2) * ((w.ofLp i) ^ 1 * globalMaxwellian ρ 0 T w)) +
            (u.ofLp j ^ 2 * u.ofLp i) * ((w.ofLp j) ^ 0 * globalMaxwellian ρ 0 T w) := fun w ↦ by
        ring
      refine ⟨(habcde.add hf).congr (Eventually.of_forall fun w ↦ (hsp w).symm), ?_⟩
      simp_rw [hsp]
      rw [integral_add habcde hf, integral_add habcd he, integral_add habc hd,
        integral_add hab hc, integral_add ha hb,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul,
        integral_centered_pair_globalMaxwellian ρ hT hji 2 1,
        integral_centered_single_globalMaxwellian ρ hT j 2,
        integral_centered_pair_globalMaxwellian ρ hT hji 1 1,
        integral_centered_single_globalMaxwellian ρ hT j 1,
        integral_centered_single_globalMaxwellian ρ hT i 1,
        integral_centered_single_globalMaxwellian ρ hT j 0]
      simp only [pow_one, pow_zero, one_mul]
      rw [integral_sq_mul_gaussian1D hT, integral_id_mul_gaussian1D T, integral_gaussian1D hT]
      ring
  have hsum : ∀ w : EuclideanSpace ℝ (Fin d),
      (1 / 2 : ℝ) * ‖w + u‖ ^ 2 * (w.ofLp i + u.ofLp i) * globalMaxwellian ρ 0 T w =
      (1 / 2 : ℝ) * ∑ j : Fin d,
        (w.ofLp j + u.ofLp j) ^ 2 * (w.ofLp i + u.ofLp i) * globalMaxwellian ρ 0 T w := fun w ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [WithLp.ofLp_add, Pi.add_apply, Real.norm_eq_abs, sq_abs]
    simp_rw [mul_assoc, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
    rw [Finset.mul_sum]
    simp_rw [mul_assoc]
  simp_rw [hsum]
  rw [integral_const_mul,
    (integrable_and_integral_finset_sum_real _ (fun j _ ↦ (hterm j).1)).2]
  simp_rw [fun j ↦ (hterm j).2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [↓reduceIte]
  have hsum1 : ∑ j : Fin d, ρ * (u.ofLp j ^ 2 + T) * u.ofLp i =
      (ρ * ‖u‖ ^ 2 + (d : ℝ) * ρ * T) * u.ofLp i := by
    have hfactor : ∀ j : Fin d, ρ * (u.ofLp j ^ 2 + T) * u.ofLp i =
        (ρ * u.ofLp i) * u.ofLp j ^ 2 + (ρ * T * u.ofLp i) := fun j ↦ by ring
    simp_rw [hfactor]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hunorm : ∑ j : Fin d, u.ofLp j ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hunorm]
    ring
  rw [hsum1]
  ring

end MultiDimMaxwellian

section ThreeDimMoments

private def mono3Exp (a b c : ℕ) : Fin 3 → ℕ
  | 0 => a
  | 1 => b
  | 2 => c

private lemma integrable_centered_mono3_globalMaxwellian (ρ : ℝ) {T : ℝ} (hT : 0 < T)
    (a b c : ℕ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      (w.ofLp 0) ^ a * (w.ofLp 1) ^ b * (w.ofLp 2) ^ c * globalMaxwellian ρ 0 T w) volume := by
  refine (integrable_centered_prod_globalMaxwellian ρ hT (mono3Exp a b c)).congr
    (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [Fin.prod_univ_three]
  simp [mono3Exp, mul_assoc]

private lemma integral_centered_mono3_globalMaxwellian (ρ : ℝ) {T : ℝ} (hT : 0 < T)
    (a b c : ℕ) :
    (∫ w : EuclideanSpace ℝ (Fin 3),
      (w.ofLp 0) ^ a * (w.ofLp 1) ^ b * (w.ofLp 2) ^ c * globalMaxwellian ρ 0 T w) =
      ρ * (∫ x : ℝ, x ^ a * gaussian1D T x) *
        (∫ x : ℝ, x ^ b * gaussian1D T x) * (∫ x : ℝ, x ^ c * gaussian1D T x) := by
  have hm := integral_centered_prod_globalMaxwellian ρ hT (mono3Exp a b c)
  have hprod : (fun w : EuclideanSpace ℝ (Fin 3) ↦
      (∏ i : Fin 3, (w.ofLp i) ^ (mono3Exp a b c i)) * globalMaxwellian ρ 0 T w) =
      fun w ↦ (w.ofLp 0) ^ a * (w.ofLp 1) ^ b * (w.ofLp 2) ^ c * globalMaxwellian ρ 0 T w := by
    ext w
    rw [Fin.prod_univ_three]
    simp [mono3Exp, mul_assoc]
  rw [hprod] at hm
  rw [hm, Fin.prod_univ_three]
  simp [mono3Exp, mul_assoc]

private lemma odd_mono3_integral_zero (ρ : ℝ) {T : ℝ} (hT : 0 < T) {a b c : ℕ}
    (hodd : Odd (a + b + c)) :
    (∫ w : EuclideanSpace ℝ (Fin 3),
      (w.ofLp 0) ^ a * (w.ofLp 1) ^ b * (w.ofLp 2) ^ c * globalMaxwellian ρ 0 T w) = 0 := by
  rw [integral_centered_mono3_globalMaxwellian ρ hT]
  have hor : Odd a ∨ Odd b ∨ Odd c := by
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨ha, hb, hc⟩
    exact Nat.not_odd_iff_even.mpr ((ha.add hb).add hc) hodd
  rcases hor with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp [integral_odd_pow_mul_gaussian1D k T]
  · simp [integral_odd_pow_mul_gaussian1D k T]
  · simp [integral_odd_pow_mul_gaussian1D k T]

private lemma integrable_and_integral_shakhov_even_poly_centered (ρ : ℝ) {T : ℝ} (hT : 0 < T)
    (q : EuclideanSpace ℝ (Fin 3)) {p0 p1 p2 : ℕ}
    (hp0 : Even p0) (hp1 : Even p1) (hp2 : Even p2) :
    Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      (w.ofLp 0) ^ p0 * (w.ofLp 1) ^ p1 * (w.ofLp 2) ^ p2 *
        inner ℝ w q * (‖w‖ ^ 2 - 5 * T) * globalMaxwellian ρ 0 T w) volume ∧
      (∫ w : EuclideanSpace ℝ (Fin 3),
        (w.ofLp 0) ^ p0 * (w.ofLp 1) ^ p1 * (w.ofLp 2) ^ p2 *
          inner ℝ w q * (‖w‖ ^ 2 - 5 * T) * globalMaxwellian ρ 0 T w) = 0 := by
  let terms : Fin 3 × Fin 4 → EuclideanSpace ℝ (Fin 3) → ℝ := fun idx w ↦
    let k := idx.1
    let m := idx.2
    let a0 := p0 + (if k = 0 then 1 else 0) + (if m = 0 then 2 else 0)
    let b0 := p1 + (if k = 1 then 1 else 0) + (if m = 1 then 2 else 0)
    let c0 := p2 + (if k = 2 then 1 else 0) + (if m = 2 then 2 else 0)
    let scale := q.ofLp k * (if m = 3 then -5 * T else 1)
    scale * ((w.ofLp 0) ^ a0 * (w.ofLp 1) ^ b0 * (w.ofLp 2) ^ c0 * globalMaxwellian ρ 0 T w)
  have hint_t : ∀ idx : Fin 3 × Fin 4, Integrable (terms idx) volume := fun idx ↦
    (integrable_centered_mono3_globalMaxwellian ρ hT _ _ _).const_mul _
  have hint_sum := integrable_and_integral_finset_sum_real Finset.univ (fun idx _ ↦ hint_t idx)
  have hdecomp : ∀ w : EuclideanSpace ℝ (Fin 3),
      (w.ofLp 0) ^ p0 * (w.ofLp 1) ^ p1 * (w.ofLp 2) ^ p2 *
        inner ℝ w q * (‖w‖ ^ 2 - 5 * T) * globalMaxwellian ρ 0 T w =
      ∑ idx : Fin 3 × Fin 4, terms idx w := by
    intro w
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, terms]
    rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, ↓reduceIte,
      zero_ne_one, one_ne_zero, Fin.reduceEq, pow_add, pow_one, add_zero]
    ring
  refine ⟨hint_sum.1.congr (Eventually.of_forall fun w ↦ (hdecomp w).symm), ?_⟩
  simp_rw [hdecomp]
  rw [hint_sum.2]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  dsimp only [terms]
  rw [integral_const_mul, odd_mono3_integral_zero ρ hT, mul_zero]
  rcases idx with ⟨k, m⟩
  rcases hp0 with ⟨r0, rfl⟩
  rcases hp1 with ⟨r1, rfl⟩
  rcases hp2 with ⟨r2, rfl⟩
  fin_cases k <;> fin_cases m <;> simp [Nat.odd_iff] <;> omega

private lemma integrable_and_integral_shakhov_zero_centered (ρ : ℝ) {T : ℝ} (hT : 0 < T)
    (q : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      inner ℝ w q * (‖w‖ ^ 2 - 5 * T) * globalMaxwellian ρ 0 T w) volume ∧
      (∫ w : EuclideanSpace ℝ (Fin 3),
        inner ℝ w q * (‖w‖ ^ 2 - 5 * T) * globalMaxwellian ρ 0 T w) = 0 := by
  simpa using
    integrable_and_integral_shakhov_even_poly_centered ρ hT q Even.zero Even.zero Even.zero

private lemma integrable_and_integral_shakhov_mom_centered (ρ : ℝ) {T : ℝ} (hT : 0 < T)
    (q : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      w.ofLp i * inner ℝ w q * (‖w‖ ^ 2 - 5 * T) * globalMaxwellian ρ 0 T w) volume ∧
      (∫ w : EuclideanSpace ℝ (Fin 3),
        w.ofLp i * inner ℝ w q * (‖w‖ ^ 2 - 5 * T) * globalMaxwellian ρ 0 T w) = 0 := by
  let terms : Fin 3 × Fin 4 → EuclideanSpace ℝ (Fin 3) → ℝ := fun idx w ↦
    let a0 := (if i = 0 then 1 else 0) + (if idx.1 = 0 then 1 else 0) +
      (if idx.2 = 0 then 2 else 0)
    let b0 := (if i = 1 then 1 else 0) + (if idx.1 = 1 then 1 else 0) +
      (if idx.2 = 1 then 2 else 0)
    let c0 := (if i = 2 then 1 else 0) + (if idx.1 = 2 then 1 else 0) +
      (if idx.2 = 2 then 2 else 0)
    (q.ofLp idx.1 * (if idx.2 = 3 then -5 * T else 1)) *
      ((w.ofLp 0) ^ a0 * (w.ofLp 1) ^ b0 * (w.ofLp 2) ^ c0 * globalMaxwellian ρ 0 T w)
  have hint_t : ∀ idx : Fin 3 × Fin 4, Integrable (terms idx) volume := fun idx ↦
    (integrable_centered_mono3_globalMaxwellian ρ hT _ _ _).const_mul _
  have hint_sum := integrable_and_integral_finset_sum_real Finset.univ (fun idx _ ↦ hint_t idx)
  have hdecomp : ∀ w : EuclideanSpace ℝ (Fin 3),
      w.ofLp i * inner ℝ w q * (‖w‖ ^ 2 - 5 * T) * globalMaxwellian ρ 0 T w =
      ∑ idx : Fin 3 × Fin 4, terms idx w := by
    intro w
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, terms]
    rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    fin_cases i <;> simp <;> ring
  refine ⟨hint_sum.1.congr (Eventually.of_forall fun w ↦ (hdecomp w).symm), ?_⟩
  simp_rw [hdecomp]
  rw [hint_sum.2, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, terms, integral_const_mul,
    integral_centered_mono3_globalMaxwellian ρ hT]
  fin_cases i <;>
    simp only [↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq] <;>
    norm_num [pow_zero, pow_one, integral_pow_four_mul_gaussian1D hT,
      integral_pow_three_mul_gaussian1D T, integral_sq_mul_gaussian1D hT,
      integral_id_mul_gaussian1D T, integral_gaussian1D hT] <;>
    ring

private lemma integrable_and_integral_shakhov_energy_centered (ρ : ℝ) {T : ℝ} (hT : 0 < T)
    (q : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      ‖w‖ ^ 2 * inner ℝ w q * (‖w‖ ^ 2 - 5 * T) * globalMaxwellian ρ 0 T w) volume ∧
      (∫ w : EuclideanSpace ℝ (Fin 3),
        ‖w‖ ^ 2 * inner ℝ w q * (‖w‖ ^ 2 - 5 * T) * globalMaxwellian ρ 0 T w) = 0 := by
  have hpart : ∀ j : Fin 3, Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      (w.ofLp j) ^ 2 * inner ℝ w q * (‖w‖ ^ 2 - 5 * T) * globalMaxwellian ρ 0 T w) volume ∧
      (∫ w : EuclideanSpace ℝ (Fin 3),
        (w.ofLp j) ^ 2 * inner ℝ w q * (‖w‖ ^ 2 - 5 * T) * globalMaxwellian ρ 0 T w) = 0 := by
    intro j
    fin_cases j
    · simpa using integrable_and_integral_shakhov_even_poly_centered ρ hT q
        (by decide : Even 2) Even.zero Even.zero
    · simpa using integrable_and_integral_shakhov_even_poly_centered ρ hT q
        Even.zero (by decide : Even 2) Even.zero
    · simpa using integrable_and_integral_shakhov_even_poly_centered ρ hT q
        Even.zero Even.zero (by decide : Even 2)
  have hsum : ∀ w : EuclideanSpace ℝ (Fin 3),
      ‖w‖ ^ 2 * inner ℝ w q * (‖w‖ ^ 2 - 5 * T) * globalMaxwellian ρ 0 T w =
      ∑ j : Fin 3, (w.ofLp j) ^ 2 * inner ℝ w q * (‖w‖ ^ 2 - 5 * T) * globalMaxwellian ρ 0 T w := by
    intro w
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    simp_rw [Finset.sum_mul]
  have hint_s := integrable_and_integral_finset_sum_real Finset.univ (fun j _ ↦ (hpart j).1)
  refine ⟨hint_s.1.congr (Eventually.of_forall fun w ↦ (hsum w).symm), ?_⟩
  simp_rw [hsum]
  rw [hint_s.2]
  exact Finset.sum_eq_zero fun j _ ↦ (hpart j).2

private lemma integrable_and_integral_shakhov_heatFlux_centered (ρ : ℝ) {T : ℝ} (hT : 0 < T)
    (q : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2 : ℝ) * ‖w‖ ^ 2 * w.ofLp i * inner ℝ w q * (‖w‖ ^ 2 - 5 * T) *
        globalMaxwellian ρ 0 T w) volume ∧
      (∫ w : EuclideanSpace ℝ (Fin 3),
        (1 / 2 : ℝ) * ‖w‖ ^ 2 * w.ofLp i * inner ℝ w q * (‖w‖ ^ 2 - 5 * T) *
          globalMaxwellian ρ 0 T w) =
      5 * ρ * T ^ 3 * q.ofLp i := by
  let terms : Fin 3 × Fin 3 × Fin 4 → EuclideanSpace ℝ (Fin 3) → ℝ := fun idx w ↦
    let j := idx.1
    let k := idx.2.1
    let m := idx.2.2
    let a0 := (if i = 0 then 1 else 0) + (if j = 0 then 2 else 0) +
      (if k = 0 then 1 else 0) + (if m = 0 then 2 else 0)
    let b0 := (if i = 1 then 1 else 0) + (if j = 1 then 2 else 0) +
      (if k = 1 then 1 else 0) + (if m = 1 then 2 else 0)
    let c0 := (if i = 2 then 1 else 0) + (if j = 2 then 2 else 0) +
      (if k = 2 then 1 else 0) + (if m = 2 then 2 else 0)
    let scale := (1 / 2 : ℝ) * q.ofLp k * (if m = 3 then -5 * T else 1)
    scale * ((w.ofLp 0) ^ a0 * (w.ofLp 1) ^ b0 * (w.ofLp 2) ^ c0 * globalMaxwellian ρ 0 T w)
  have hint_t : ∀ idx : Fin 3 × Fin 3 × Fin 4, Integrable (terms idx) volume := fun idx ↦
    (integrable_centered_mono3_globalMaxwellian ρ hT _ _ _).const_mul _
  have hint_sum := integrable_and_integral_finset_sum_real Finset.univ (fun idx _ ↦ hint_t idx)
  have hdecomp : ∀ w : EuclideanSpace ℝ (Fin 3),
      (1 / 2 : ℝ) * ‖w‖ ^ 2 * w.ofLp i * inner ℝ w q * (‖w‖ ^ 2 - 5 * T) *
        globalMaxwellian ρ 0 T w =
      ∑ idx : Fin 3 × Fin 3 × Fin 4, terms idx w := by
    intro w
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, terms]
    rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    fin_cases i <;> simp <;> ring
  refine ⟨hint_sum.1.congr (Eventually.of_forall fun w ↦ (hdecomp w).symm), ?_⟩
  simp_rw [hdecomp]
  rw [hint_sum.2, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, terms, integral_const_mul,
    integral_centered_mono3_globalMaxwellian ρ hT]
  fin_cases i <;>
    simp only [↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq] <;>
    norm_num [pow_zero, pow_one, integral_pow_six_mul_gaussian1D hT,
      integral_pow_five_mul_gaussian1D T, integral_pow_four_mul_gaussian1D hT,
      integral_pow_three_mul_gaussian1D T, integral_sq_mul_gaussian1D hT,
      integral_id_mul_gaussian1D T, integral_gaussian1D hT] <;>
    ring

end ThreeDimMoments

end MeasureTheory

namespace KineticTransport

open MeasureTheory Set Filter

/-- Three-dimensional Shakhov (1968) kinetic relaxation target distribution:
$$\mathcal{G}_{\mathrm{Shakhov}}(\xi)
  = \mathcal{M}_{\rho, u, R T}(\xi)
    \left[ 1 + (1 - \mathrm{Pr}) \frac{\langle \xi - u, q \rangle}{5 \rho R^2 T^2}
      \left( \frac{\lVert \xi - u \rVert^2}{R T} - 5 \right) \right].$$ -/
noncomputable def shakhovTarget (Pr ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (T R : ℝ)
    (q ξ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  globalMaxwellian ρ u (R * T) ξ *
    (1 + (1 - Pr) * (inner ℝ (ξ - u) q / (5 * ρ * R ^ 2 * T ^ 2)) *
      (‖ξ - u‖ ^ 2 / (R * T) - 5))

theorem shakhovTarget_def (Pr ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (T R : ℝ)
    (q ξ : EuclideanSpace ℝ (Fin 3)) :
    shakhovTarget Pr ρ u T R q ξ =
      globalMaxwellian ρ u (R * T) ξ *
        (1 + (1 - Pr) * (inner ℝ (ξ - u) q / (5 * ρ * R ^ 2 * T ^ 2)) *
          (‖ξ - u‖ ^ 2 / (R * T) - 5)) := by
  unfold shakhovTarget; rfl

/-- Mass conservation of the Shakhov relaxation target:
$\int_{\mathbb{R}^3} \mathcal{G}_{\mathrm{Shakhov}}(\xi)\,\mathrm{d}\xi = \rho$
for $\rho \ne 0$, $R > 0$, $T > 0$. -/
theorem integral_shakhovTarget (Pr : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin 3)) {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    (q : EuclideanSpace ℝ (Fin 3)) :
    ∫ ξ : EuclideanSpace ℝ (Fin 3), shakhovTarget Pr ρ u T R q ξ = ρ := by
  have hRT : 0 < R * T := mul_pos hR hT
  let c : ℝ := (1 - Pr) / (5 * ρ * (R * T) ^ 3)
  have hrew : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ shakhovTarget Pr ρ u T R q ξ) =
      fun ξ ↦ (1 + c * (inner ℝ (ξ - u) q * (‖ξ - u‖ ^ 2 - 5 * (R * T)))) *
        globalMaxwellian ρ u (R * T) ξ := by
    ext ξ
    rw [shakhovTarget_def]
    dsimp only [c]
    field_simp
  rw [hrew, integral_shift_globalMaxwellian ρ u (R * T)
    (fun w ↦ 1 + c * (inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T))))]
  have hint1 : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      globalMaxwellian ρ 0 (R * T) w) volume := by
    refine (integrable_centered_single_globalMaxwellian ρ hRT 0 0).congr
      (Eventually.of_forall fun w ↦ ?_)
    simp
  obtain ⟨hint2_base, hint2_val⟩ := integrable_and_integral_shakhov_zero_centered ρ hRT q
  have hint2 : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      c * (inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)) * globalMaxwellian ρ 0 (R * T) w)) volume :=
    hint2_base.const_mul c
  have hsplit : ∀ w : EuclideanSpace ℝ (Fin 3),
      (1 + c * (inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)))) * globalMaxwellian ρ 0 (R * T) w =
      globalMaxwellian ρ 0 (R * T) w +
        c * (inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)) * globalMaxwellian ρ 0 (R * T) w) := fun w ↦ by
    ring
  simp_rw [hsplit]
  rw [integral_add hint1 hint2, integral_const_mul, hint2_val, mul_zero, add_zero,
    integral_globalMaxwellian ρ 0 hRT]

/-- Momentum conservation of the Shakhov relaxation target:
$\int_{\mathbb{R}^3} \xi_i \mathcal{G}_{\mathrm{Shakhov}}(\xi)\,\mathrm{d}\xi = \rho u_i$
for $\rho \ne 0$, $R > 0$, $T > 0$. -/
theorem integral_coord_mul_shakhovTarget (Pr : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin 3)) {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    (q : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    ∫ ξ : EuclideanSpace ℝ (Fin 3), ξ.ofLp i * shakhovTarget Pr ρ u T R q ξ = ρ * u.ofLp i := by
  have hRT : 0 < R * T := mul_pos hR hT
  let c : ℝ := (1 - Pr) / (5 * ρ * (R * T) ^ 3)
  have hrew : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ξ.ofLp i * shakhovTarget Pr ρ u T R q ξ) =
      fun ξ ↦ (((ξ - u).ofLp i + u.ofLp i) *
        (1 + c * (inner ℝ (ξ - u) q * (‖ξ - u‖ ^ 2 - 5 * (R * T))))) *
        globalMaxwellian ρ u (R * T) ξ := by
    ext ξ
    rw [shakhovTarget_def]
    dsimp only [c]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, sub_add_cancel]
    field_simp
  rw [hrew, integral_shift_globalMaxwellian ρ u (R * T)
    (fun w ↦ (w.ofLp i + u.ofLp i) * (1 + c * (inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)))))]
  have h1 : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      w.ofLp i * globalMaxwellian ρ 0 (R * T) w) volume := by
    simpa using integrable_centered_single_globalMaxwellian ρ hRT i 1
  have h2 : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      u.ofLp i * globalMaxwellian ρ 0 (R * T) w) volume := by
    simpa using (integrable_centered_single_globalMaxwellian ρ hRT i 0).const_mul (u.ofLp i)
  obtain ⟨h3_base, h3_val⟩ := integrable_and_integral_shakhov_mom_centered ρ hRT q i
  obtain ⟨h4_base, h4_val⟩ := integrable_and_integral_shakhov_zero_centered ρ hRT q
  have h3 : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      c * (w.ofLp i * inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)) *
        globalMaxwellian ρ 0 (R * T) w)) volume := h3_base.const_mul c
  have h4 : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      (c * u.ofLp i) * (inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)) *
        globalMaxwellian ρ 0 (R * T) w)) volume := h4_base.const_mul (c * u.ofLp i)
  have h12 : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      w.ofLp i * globalMaxwellian ρ 0 (R * T) w +
        u.ofLp i * globalMaxwellian ρ 0 (R * T) w) volume := h1.add h2
  have h123 : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      (w.ofLp i * globalMaxwellian ρ 0 (R * T) w +
        u.ofLp i * globalMaxwellian ρ 0 (R * T) w) +
        c * (w.ofLp i * inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)) *
          globalMaxwellian ρ 0 (R * T) w)) volume := h12.add h3
  have hsplit : ∀ w : EuclideanSpace ℝ (Fin 3),
      (w.ofLp i + u.ofLp i) * (1 + c * (inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)))) *
        globalMaxwellian ρ 0 (R * T) w =
      ((w.ofLp i * globalMaxwellian ρ 0 (R * T) w +
          u.ofLp i * globalMaxwellian ρ 0 (R * T) w) +
        c * (w.ofLp i * inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)) *
          globalMaxwellian ρ 0 (R * T) w)) +
      (c * u.ofLp i) * (inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)) *
        globalMaxwellian ρ 0 (R * T) w) := fun w ↦ by ring
  simp_rw [hsplit]
  rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2]
  simp_rw [integral_const_mul]
  rw [h3_val, h4_val, mul_zero, mul_zero, add_zero, add_zero,
    integral_coord_mul_globalMaxwellian ρ 0 hRT i, integral_globalMaxwellian ρ 0 hRT]
  simp only [WithLp.ofLp_zero, Pi.zero_apply, mul_zero, zero_add]
  exact mul_comm _ _

/-- Total kinetic energy conservation of the Shakhov relaxation target:
$\int_{\mathbb{R}^3} \frac{1}{2}\lVert \xi \rVert^2 \mathcal{G}_{\mathrm{Shakhov}}(\xi)\,
\mathrm{d}\xi = \frac{1}{2}\rho \lVert u \rVert^2 + \frac{3}{2}\rho R T$
for $\rho \ne 0$, $R > 0$, $T > 0$. -/
theorem integral_kineticEnergy_mul_shakhovTarget (Pr : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin 3)) {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    (q : EuclideanSpace ℝ (Fin 3)) :
    ∫ ξ : EuclideanSpace ℝ (Fin 3), (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * shakhovTarget Pr ρ u T R q ξ =
      (1 / 2 : ℝ) * ρ * ‖u‖ ^ 2 + (3 / 2 : ℝ) * ρ * (R * T) := by
  have hRT : 0 < R * T := mul_pos hR hT
  let c : ℝ := (1 - Pr) / (5 * ρ * (R * T) ^ 3)
  have hrew : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * shakhovTarget Pr ρ u T R q ξ) =
      fun ξ ↦ ((1 / 2 : ℝ) * ‖(ξ - u) + u‖ ^ 2 *
        (1 + c * (inner ℝ (ξ - u) q * (‖ξ - u‖ ^ 2 - 5 * (R * T))))) *
        globalMaxwellian ρ u (R * T) ξ := by
    ext ξ
    rw [shakhovTarget_def]
    dsimp only [c]
    simp only [sub_add_cancel]
    field_simp
  rw [hrew, integral_shift_globalMaxwellian ρ u (R * T)
    (fun w ↦ (1 / 2 : ℝ) * ‖w + u‖ ^ 2 * (1 + c * (inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)))))]
  have hbase : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2 : ℝ) * ‖w + u‖ ^ 2 * globalMaxwellian ρ 0 (R * T) w) volume := by
    have hc : ∀ j : Fin 3, Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
        (w.ofLp j + u.ofLp j) ^ 2 * globalMaxwellian ρ 0 (R * T) w) volume := fun j ↦ by
      have ha := integrable_centered_single_globalMaxwellian ρ hRT j 2
      have hb : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
          (2 * u.ofLp j) * (w.ofLp j * globalMaxwellian ρ 0 (R * T) w)) volume := by
        simpa using (integrable_centered_single_globalMaxwellian ρ hRT j 1).const_mul (2 * u.ofLp j)
      have hd : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
          (u.ofLp j ^ 2) * globalMaxwellian ρ 0 (R * T) w) volume := by
        simpa using (integrable_centered_single_globalMaxwellian ρ hRT j 0).const_mul (u.ofLp j ^ 2)
      refine ((ha.add hb).add hd).congr (Eventually.of_forall fun w ↦ ?_)
      dsimp only [Pi.add_apply]; ring
    obtain ⟨hs, _⟩ := integrable_and_integral_finset_sum_real Finset.univ (fun j _ ↦ hc j)
    refine (hs.const_mul (1 / 2 : ℝ)).congr (Eventually.of_forall fun w ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [EuclideanSpace.norm_sq_eq]
    simp only [WithLp.ofLp_add, Pi.add_apply, Real.norm_eq_abs, sq_abs, mul_assoc,
      Finset.mul_sum, Finset.sum_mul]
  obtain ⟨he_base, he_val⟩ := integrable_and_integral_shakhov_energy_centered ρ hRT q
  obtain ⟨hz_base, hz_val⟩ := integrable_and_integral_shakhov_zero_centered ρ hRT q
  have hm_parts : ∀ j : Fin 3, Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      u.ofLp j * (w.ofLp j * inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)) *
        globalMaxwellian ρ 0 (R * T) w)) volume ∧
      (∫ w : EuclideanSpace ℝ (Fin 3),
        u.ofLp j * (w.ofLp j * inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)) *
          globalMaxwellian ρ 0 (R * T) w)) = 0 := fun j ↦ by
    obtain ⟨hb, hv⟩ := integrable_and_integral_shakhov_mom_centered ρ hRT q j
    exact ⟨hb.const_mul (u.ofLp j), by rw [integral_const_mul, hv, mul_zero]⟩
  obtain ⟨hm_int, hm_val⟩ := integrable_and_integral_finset_sum_real Finset.univ
    (fun j _ ↦ (hm_parts j).1)
  have he : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      ((1 / 2 : ℝ) * c) * (‖w‖ ^ 2 * inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)) *
        globalMaxwellian ρ 0 (R * T) w)) volume := he_base.const_mul ((1 / 2 : ℝ) * c)
  have hm : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      c * ∑ j : Fin 3, u.ofLp j * (w.ofLp j * inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)) *
        globalMaxwellian ρ 0 (R * T) w)) volume := hm_int.const_mul c
  have hz : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      ((1 / 2 : ℝ) * c * ‖u‖ ^ 2) * (inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)) *
        globalMaxwellian ρ 0 (R * T) w)) volume :=
    hz_base.const_mul ((1 / 2 : ℝ) * c * ‖u‖ ^ 2)
  have h12 : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2 : ℝ) * ‖w + u‖ ^ 2 * globalMaxwellian ρ 0 (R * T) w +
        ((1 / 2 : ℝ) * c) * (‖w‖ ^ 2 * inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)) *
          globalMaxwellian ρ 0 (R * T) w)) volume := hbase.add he
  have h123 : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      ((1 / 2 : ℝ) * ‖w + u‖ ^ 2 * globalMaxwellian ρ 0 (R * T) w +
        ((1 / 2 : ℝ) * c) * (‖w‖ ^ 2 * inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)) *
          globalMaxwellian ρ 0 (R * T) w)) +
        c * ∑ j : Fin 3, u.ofLp j * (w.ofLp j * inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)) *
          globalMaxwellian ρ 0 (R * T) w)) volume := h12.add hm
  have hsplit : ∀ w : EuclideanSpace ℝ (Fin 3),
      (1 / 2 : ℝ) * ‖w + u‖ ^ 2 * (1 + c * (inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)))) *
        globalMaxwellian ρ 0 (R * T) w =
      (((1 / 2 : ℝ) * ‖w + u‖ ^ 2 * globalMaxwellian ρ 0 (R * T) w +
          ((1 / 2 : ℝ) * c) * (‖w‖ ^ 2 * inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)) *
            globalMaxwellian ρ 0 (R * T) w)) +
        c * ∑ j : Fin 3, u.ofLp j * (w.ofLp j * inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)) *
          globalMaxwellian ρ 0 (R * T) w)) +
      ((1 / 2 : ℝ) * c * ‖u‖ ^ 2) * (inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)) *
        globalMaxwellian ρ 0 (R * T) w) := by
    intro w
    have hnorm_expand : ‖w + u‖ ^ 2 =
        ‖w‖ ^ 2 + 2 * ∑ j : Fin 3, u.ofLp j * w.ofLp j + ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [WithLp.ofLp_add, Pi.add_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
      ring
    rw [hnorm_expand]
    simp only [Fin.sum_univ_three]
    ring
  simp_rw [hsplit]
  rw [integral_add h123 hz, integral_add h12 hm, integral_add hbase he,
    integral_const_mul, integral_const_mul, integral_const_mul, he_val, hm_val, hz_val]
  have hbase_val : (∫ w : EuclideanSpace ℝ (Fin 3),
      (1 / 2 : ℝ) * ‖w + u‖ ^ 2 * globalMaxwellian ρ 0 (R * T) w) =
      (1 / 2 : ℝ) * ρ * ‖u‖ ^ 2 + (3 / 2 : ℝ) * ρ * (R * T) := by
    have hadd := integral_add_right_eq_self (μ := volume)
      (fun w : EuclideanSpace ℝ (Fin 3) ↦
        (1 / 2 : ℝ) * ‖w + u‖ ^ 2 * globalMaxwellian ρ 0 (R * T) w) (-u)
    rw [← hadd]
    have hcongr : (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (1 / 2 : ℝ) * ‖x + -u + u‖ ^ 2 * globalMaxwellian ρ 0 (R * T) (x + -u)) =
        fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 * globalMaxwellian ρ u (R * T) x := by
      ext x
      simp [globalMaxwellian_apply, sub_eq_add_neg]
    rw [hcongr]
    simpa using integral_kineticEnergy_mul_globalMaxwellian (d := 3) ρ u hRT
  rw [hbase_val]
  have hsum_zero : ∑ j : Fin 3, ∫ x : EuclideanSpace ℝ (Fin 3),
      u.ofLp j * (x.ofLp j * inner ℝ x q * (‖x‖ ^ 2 - 5 * (R * T)) *
        globalMaxwellian ρ 0 (R * T) x) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ (hm_parts j).2
  rw [hsum_zero]
  ring

/-- Heat-flux relaxation identity of the Shakhov target:
$\int_{\mathbb{R}^3} \frac{1}{2}\lVert \xi - u \rVert^2 (\xi_i - u_i)
\mathcal{G}_{\mathrm{Shakhov}}(\xi)\,\mathrm{d}\xi = (1 - \mathrm{Pr}) q_i$
for $\rho \ne 0$, $R > 0$, $T > 0$. -/
theorem integral_heatFlux_mul_shakhovTarget (Pr : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin 3)) {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    (q : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    ∫ ξ : EuclideanSpace ℝ (Fin 3),
        (1 / 2 : ℝ) * ‖ξ - u‖ ^ 2 * (ξ - u).ofLp i * shakhovTarget Pr ρ u T R q ξ =
      (1 - Pr) * q.ofLp i := by
  have hRT : 0 < R * T := mul_pos hR hT
  let c : ℝ := (1 - Pr) / (5 * ρ * (R * T) ^ 3)
  have hrew : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2 : ℝ) * ‖ξ - u‖ ^ 2 * (ξ - u).ofLp i * shakhovTarget Pr ρ u T R q ξ) =
      fun ξ ↦ ((1 / 2 : ℝ) * ‖ξ - u‖ ^ 2 * (ξ - u).ofLp i *
        (1 + c * (inner ℝ (ξ - u) q * (‖ξ - u‖ ^ 2 - 5 * (R * T))))) *
        globalMaxwellian ρ u (R * T) ξ := by
    ext ξ
    rw [shakhovTarget_def]
    dsimp only [c]
    field_simp
  rw [hrew, integral_shift_globalMaxwellian ρ u (R * T)
    (fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 * w.ofLp i *
      (1 + c * (inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)))))]
  have hbase : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2 : ℝ) * ‖w‖ ^ 2 * w.ofLp i * globalMaxwellian ρ 0 (R * T) w) volume := by
    have hj : ∀ j : Fin 3, Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
        (w.ofLp j) ^ 2 * w.ofLp i * globalMaxwellian ρ 0 (R * T) w) volume := fun j ↦ by
      rcases eq_or_ne j i with rfl | hji
      · simpa [pow_succ] using integrable_centered_single_globalMaxwellian ρ hRT j 3
      · simpa using integrable_centered_pair_globalMaxwellian ρ hRT hji 2 1
    obtain ⟨hs, _⟩ := integrable_and_integral_finset_sum_real Finset.univ (fun j _ ↦ hj j)
    refine (hs.const_mul (1 / 2 : ℝ)).congr (Eventually.of_forall fun w ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    simp_rw [mul_assoc, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
    rw [Finset.mul_sum]
    simp_rw [mul_assoc]
  obtain ⟨hf_base, hf_val⟩ := integrable_and_integral_shakhov_heatFlux_centered ρ hRT q i
  have hf : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
      c * ((1 / 2 : ℝ) * ‖w‖ ^ 2 * w.ofLp i * inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)) *
        globalMaxwellian ρ 0 (R * T) w)) volume := hf_base.const_mul c
  have hsplit : ∀ w : EuclideanSpace ℝ (Fin 3),
      (1 / 2 : ℝ) * ‖w‖ ^ 2 * w.ofLp i *
        (1 + c * (inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)))) * globalMaxwellian ρ 0 (R * T) w =
      (1 / 2 : ℝ) * ‖w‖ ^ 2 * w.ofLp i * globalMaxwellian ρ 0 (R * T) w +
        c * ((1 / 2 : ℝ) * ‖w‖ ^ 2 * w.ofLp i * inner ℝ w q * (‖w‖ ^ 2 - 5 * (R * T)) *
          globalMaxwellian ρ 0 (R * T) w) := fun w ↦ by ring
  simp_rw [hsplit]
  rw [integral_add hbase hf, integral_const_mul, hf_val]
  have hbase_val : (∫ w : EuclideanSpace ℝ (Fin 3),
      (1 / 2 : ℝ) * ‖w‖ ^ 2 * w.ofLp i * globalMaxwellian ρ 0 (R * T) w) = 0 := by
    simpa using integral_kineticEnergy_flux_globalMaxwellian (d := 3) ρ 0 hRT i
  rw [hbase_val, zero_add]
  dsimp only [c]
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hT0 : T ≠ 0 := ne_of_gt hT
  field_simp

end KineticTransport
