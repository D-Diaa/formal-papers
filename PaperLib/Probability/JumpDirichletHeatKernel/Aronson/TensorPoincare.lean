module

public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.WeightedPoincare

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tensorized Exponential Poincaré Inequality and Weighted Nonlocal Poincaré Inequality

Tensorizes the one-dimensional discrete exponential Poincaré inequality
(`WeightedPoincare.poincare_1d_expWeight1D`) across $\mathbb{R}^d$ via Efron–Stein induction on
product exponential weights, then bridges coordinate shifts through hypercubes into the truncated
nonlocal Dirichlet form to establish `ProbabilityTheory.weighted_nonlocal_poincare` for all
admissible jump kernels ($\beta \in [0, \infty]$) and all radii $R > 0$.

## Main declarations

* `ProbabilityTheory.prodExpWeight`: product exponential weight on `Fin n → ℝ`.
* `ProbabilityTheory.poincare_prodExpWeight`: Efron–Stein tensorized discrete exponential
  Poincaré inequality on `Fin n → ℝ`.
* `ProbabilityTheory.weighted_nonlocal_poincare`: weighted nonlocal Poincaré inequality for
  `expWeight x₀ R` at scale `stableLikeScale β α R`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Efron–Stein Tensorization on Product Exponential Weights -/

section TensorExpPoincare

/-- Product exponential probability density on `Fin n → ℝ` at scale $R > 0$. -/
noncomputable def prodExpWeight (n : ℕ) (R : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, expWeight1D R (x i)

lemma prodExpWeight_pos (n : ℕ) {R : ℝ} (hR : 0 < R) (x : Fin n → ℝ) :
    0 < prodExpWeight n R x :=
  Finset.prod_pos fun _ _ ↦ expWeight1D_pos hR _

lemma prodExpWeight_nonneg (n : ℕ) {R : ℝ} (hR : 0 < R) (x : Fin n → ℝ) :
    0 ≤ prodExpWeight n R x :=
  (prodExpWeight_pos n hR x).le

lemma measurable_prodExpWeight (n : ℕ) (R : ℝ) : Measurable (prodExpWeight n R) :=
  Finset.measurable_prod _ fun i _ ↦ (measurable_expWeight1D R).comp (measurable_pi_apply i)

lemma integrable_prodExpWeight (n : ℕ) {R : ℝ} (hR : 0 < R) :
    Integrable (prodExpWeight n R) volume :=
  Integrable.fintype_prod (f := fun _ : Fin n ↦ expWeight1D R) (fun _ ↦ integrable_expWeight1D hR)

lemma integral_prodExpWeight_eq_one (n : ℕ) {R : ℝ} (hR : 0 < R) :
    ∫ x : Fin n → ℝ, prodExpWeight n R x = 1 := by
  dsimp only [prodExpWeight]
  rw [integral_fintype_prod_volume_eq_pow, integral_expWeight1D hR, one_pow]

lemma integrable_prodExpWeight_mul_bounded (n : ℕ) {R B : ℝ} (hR : 0 < R)
    {g : (Fin n → ℝ) → ℝ} (hg_m : Measurable g) (hg_bd : ∀ x, |g x| ≤ B) :
    Integrable (fun x : Fin n → ℝ ↦ prodExpWeight n R x * g x) volume := by
  refine ((integrable_prodExpWeight n hR).const_mul B).mono'
    ((measurable_prodExpWeight n R).mul hg_m).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prodExpWeight_nonneg n hR x), mul_comm]
  exact mul_le_mul_of_nonneg_right (hg_bd x) (prodExpWeight_nonneg n hR x)

private lemma integrable_expWeight1D_mul_sq_aux {R B : ℝ} (hR : 0 < R) {h : ℝ → ℝ}
    (hh_m : Measurable h) (hh_bd : ∀ t, |h t| ≤ B) :
    Integrable (fun t : ℝ ↦ expWeight1D R t * (h t) ^ 2) volume := by
  refine ((integrable_expWeight1D hR).const_mul (B ^ 2)).mono'
    ((measurable_expWeight1D R).mul (hh_m.pow_const 2)).aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (expWeight1D_nonneg hR t) (sq_nonneg _)), mul_comm (B ^ 2)]
  have hsq : (h t) ^ 2 ≤ B ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hh_bd t) 2
  exact mul_le_mul_of_nonneg_left hsq (expWeight1D_nonneg hR t)

/-- Elementary 1D weighted Cauchy–Schwarz inequality for `expWeight1D R`. -/
private lemma sq_integral_expWeight1D_mul_le {R B : ℝ} (hR : 0 < R)
    {u : ℝ → ℝ} (hu_m : Measurable u) (hu_bd : ∀ t, |u t| ≤ B) :
    (∫ t : ℝ, expWeight1D R t * u t) ^ 2 ≤ ∫ t : ℝ, expWeight1D R t * (u t) ^ 2 := by
  have hu_int : Integrable (fun t : ℝ ↦ expWeight1D R t * u t) volume := by
    refine ((integrable_expWeight1D hR).const_mul B).mono'
      ((measurable_expWeight1D R).mul hu_m).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (expWeight1D_nonneg hR t), mul_comm]
    exact mul_le_mul_of_nonneg_right (hu_bd t) (expWeight1D_nonneg hR t)
  have hu2_int : Integrable (fun t : ℝ ↦ expWeight1D R t * (u t) ^ 2) volume :=
    integrable_expWeight1D_mul_sq_aux hR hu_m hu_bd
  have hsub_int : Integrable
      (fun t : ℝ ↦ expWeight1D R t * (u t) ^ 2 - (2 * ∫ s, expWeight1D R s * u s) *
        (expWeight1D R t * u t)) volume :=
    hu2_int.sub (hu_int.const_mul _)
  let c : ℝ := ∫ t : ℝ, expWeight1D R t * u t
  have hnn : 0 ≤ ∫ t : ℝ, expWeight1D R t * (u t - c) ^ 2 :=
    integral_nonneg fun t ↦ mul_nonneg (expWeight1D_nonneg hR t) (sq_nonneg _)
  have hexp : (fun t : ℝ ↦ expWeight1D R t * (u t - c) ^ 2) =
      fun t ↦ (expWeight1D R t * (u t) ^ 2 - (2 * c) * (expWeight1D R t * u t)) +
        c ^ 2 * expWeight1D R t := by
    ext t; ring
  rw [hexp,
    integral_add (f := fun t ↦ expWeight1D R t * (u t) ^ 2 - (2 * c) * (expWeight1D R t * u t))
      (g := fun t ↦ c ^ 2 * expWeight1D R t) hsub_int ((integrable_expWeight1D hR).const_mul _),
    integral_sub (f := fun t ↦ expWeight1D R t * (u t) ^ 2)
      (g := fun t ↦ (2 * c) * (expWeight1D R t * u t)) hu2_int (hu_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_expWeight1D hR, mul_one] at hnn
  dsimp only [c] at hnn
  nlinarith

private lemma integrable_prod_expWeight1D_mul {n : ℕ} {R B : ℝ} (hR : 0 < R)
    {H : ℝ × (Fin n → ℝ) → ℝ} (hH_m : Measurable H) (hH_bd : ∀ p, |H p| ≤ B) :
    Integrable (fun p : ℝ × (Fin n → ℝ) ↦
      expWeight1D R p.1 * prodExpWeight n R p.2 * H p) (volume.prod volume) := by
  have hbase : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
      expWeight1D R p.1 * prodExpWeight n R p.2) (volume.prod volume) :=
    (integrable_expWeight1D hR).mul_prod (integrable_prodExpWeight n hR)
  refine (hbase.const_mul B).mono'
    ((((measurable_expWeight1D R).comp measurable_fst).mul
      ((measurable_prodExpWeight n R).comp measurable_snd)).mul hH_m).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  have hw_nn : 0 ≤ expWeight1D R p.1 * prodExpWeight n R p.2 :=
    mul_nonneg (expWeight1D_nonneg hR p.1) (prodExpWeight_nonneg n hR p.2)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn, mul_comm]
  exact mul_le_mul_of_nonneg_right (hH_bd p) hw_nn

/-- Efron–Stein tensorized discrete exponential Poincaré inequality on `Fin n → ℝ` at step
$h \in (0, R]$. -/
theorem poincare_prodExpWeight (n : ℕ) {R h M : ℝ} (hR : 0 < R) (hh : 0 < h) (hhR : h ≤ R)
    {g : (Fin n → ℝ) → ℝ} (hg_m : Measurable g) (hg_bd : ∀ x, |g x| ≤ M) :
    let μ_g : ℝ := ∫ x : Fin n → ℝ, prodExpWeight n R x * g x
    ∫ x : Fin n → ℝ, prodExpWeight n R x * (g x - μ_g) ^ 2 ≤
      ∑ i : Fin n,
        (128 * (R / h) ^ 2 *
          (∫ x : Fin n → ℝ, prodExpWeight n R x *
            (g x - g (Function.update x i (x i - h))) ^ 2) +
        (4 * R / h) * (2 * h)⁻¹ *
          ∫ s in Ioo (-2 * h) (2 * h),
            ∫ x : Fin n → ℝ, prodExpWeight n R x *
              (g x - g (Function.update x i (x i + s))) ^ 2) := by
  induction n generalizing M with
  | zero =>
    intro μ_g
    have hconst : ∀ x : Fin 0 → ℝ, g x = g default := fun x ↦ congrArg g (Subsingleton.elim x _)
    have hμ : μ_g = g default := by
      dsimp only [μ_g]
      have heq : (fun x : Fin 0 → ℝ ↦ prodExpWeight 0 R x * g x) =
          fun x ↦ prodExpWeight 0 R x * g default := funext fun x ↦ by rw [hconst x]
      rw [heq, integral_mul_const, integral_prodExpWeight_eq_one 0 hR, one_mul]
    have hlhs : ∫ x : Fin 0 → ℝ, prodExpWeight 0 R x * (g x - μ_g) ^ 2 = 0 := by
      have h0 : (fun x : Fin 0 → ℝ ↦ prodExpWeight 0 R x * (g x - μ_g) ^ 2) = fun _ ↦ 0 := by
        ext x; rw [hconst x, hμ, sub_self, zero_pow two_ne_zero, mul_zero]
      rw [h0, integral_zero]
    rw [hlhs]
    simp
  | succ n ih =>
    intro μ_g
    have hM : 0 ≤ M := le_trans (abs_nonneg (g 0)) (hg_bd 0)
    let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have he_mp : MeasurePreserving e.symm (volume.prod volume) volume :=
      MeasurePreserving.symm e (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0)
    have hcomp_eq : ∀ F : (Fin (n + 1) → ℝ) → ℝ,
        ∫ x : Fin (n + 1) → ℝ, F x = ∫ p : ℝ × (Fin n → ℝ), F (e.symm p) ∂(volume.prod volume) :=
      fun F ↦ (he_mp.integral_comp e.symm.measurableEmbedding F).symm
    have he0 : ∀ (t : ℝ) (y : Fin n → ℝ), e.symm (t, y) 0 = t := fun t y ↦ by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hes : ∀ (t : ℝ) (y : Fin n → ℝ) (j : Fin n), e.symm (t, y) j.succ = y j := fun t y j ↦ by
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [← Fin.succAbove_zero]
      exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 1) ↦ ℝ) 0 t y j
    have hw_split : ∀ p : ℝ × (Fin n → ℝ),
        prodExpWeight (n + 1) R (e.symm p) = expWeight1D R p.1 * prodExpWeight n R p.2 := by
      rintro ⟨t, y⟩
      dsimp only [prodExpWeight]
      rw [Fin.prod_univ_succ, he0 t y]
      exact congrArg (expWeight1D R t * ·) (Finset.prod_congr rfl fun j _ ↦ by rw [hes t y j])
    have hupd0 : ∀ (t s : ℝ) (y : Fin n → ℝ),
        Function.update (e.symm (t, y)) 0 (e.symm (t, y) 0 + s) = e.symm (t + s, y) := by
      intro t s y; ext k
      refine Fin.cases ?_ ?_ k
      · rw [Function.update_self, he0, he0]
      · intro j
        rw [Function.update_of_ne (Fin.succ_ne_zero j), hes, hes]
    have hupd_succ : ∀ (t s : ℝ) (y : Fin n → ℝ) (j : Fin n),
        Function.update (e.symm (t, y)) j.succ (e.symm (t, y) j.succ + s) =
          e.symm (t, Function.update y j (y j + s)) := by
      intro t s y j; ext k
      refine Fin.cases ?_ ?_ k
      · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, he0, he0]
      · intro l
        by_cases hlj : l = j
        · subst hlj
          rw [Function.update_self, hes, hes, Function.update_self]
        · rw [Function.update_of_ne (fun h ↦ hlj (Fin.succ_injective _ h)), hes, hes,
            Function.update_of_ne hlj]
    let G : ℝ × (Fin n → ℝ) → ℝ := fun p ↦ g (e.symm p)
    have hG_m : Measurable G := hg_m.comp e.symm.measurable
    have hG_bd : ∀ p, |G p| ≤ M := fun p ↦ hg_bd (e.symm p)
    let m : (Fin n → ℝ) → ℝ := fun y ↦ ∫ t : ℝ, expWeight1D R t * G (t, y)
    have hm_m : Measurable m := by
      have hsm : StronglyMeasurable (fun p : ℝ × (Fin n → ℝ) ↦ expWeight1D R p.1 * G p) :=
        (((measurable_expWeight1D R).comp measurable_fst).mul hG_m).stronglyMeasurable
      exact hsm.integral_prod_left'.measurable
    have hm_bd : ∀ y, |m y| ≤ M := fun y ↦ by
      dsimp only [m]
      calc |∫ t : ℝ, expWeight1D R t * G (t, y)|
          ≤ ∫ t : ℝ, |expWeight1D R t * G (t, y)| := abs_integral_le_integral_abs
        _ ≤ ∫ t : ℝ, expWeight1D R t * M := by
            refine integral_mono ?_ ((integrable_expWeight1D hR).mul_const M) fun t ↦ ?_
            · refine (((integrable_expWeight1D hR).mul_const M).mono'
                (continuous_abs.measurable.comp ((measurable_expWeight1D R).mul
                  (hG_m.comp (measurable_id.prodMk measurable_const)))).aestronglyMeasurable
                (ae_of_all _ fun t ↦ ?_))
              rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (expWeight1D_nonneg hR t)]
              exact mul_le_mul_of_nonneg_left (hG_bd (t, y)) (expWeight1D_nonneg hR t)
            · rw [abs_mul, abs_of_nonneg (expWeight1D_nonneg hR t)]
              exact mul_le_mul_of_nonneg_left (hG_bd (t, y)) (expWeight1D_nonneg hR t)
        _ = M := by rw [integral_mul_const, integral_expWeight1D hR, one_mul]
    have hμ_eq : μ_g = ∫ y : Fin n → ℝ, prodExpWeight n R y * m y := by
      dsimp only [μ_g]
      rw [hcomp_eq]
      have hrew : (fun p : ℝ × (Fin n → ℝ) ↦ prodExpWeight (n + 1) R (e.symm p) * g (e.symm p)) =
          fun p ↦ expWeight1D R p.1 * prodExpWeight n R p.2 * G p :=
        funext fun p ↦ by rw [hw_split p]
      rw [hrew, integral_prod_symm _ (integrable_prod_expWeight1D_mul hR hG_m hG_bd)]
      congr 1; ext y
      have hrew2 : (fun t : ℝ ↦ expWeight1D R t * prodExpWeight n R y * G (t, y)) =
          fun t ↦ prodExpWeight n R y * (expWeight1D R t * G (t, y)) := funext fun t ↦ by ring
      rw [hrew2, integral_const_mul]
    -- Law of Total Variance: `Var_{n+1}(g) = E_y[Var_t(G(·, y))] + Var_n(m)`
    have hltv : ∫ x : Fin (n + 1) → ℝ, prodExpWeight (n + 1) R x * (g x - μ_g) ^ 2 =
        (∫ y : Fin n → ℝ, prodExpWeight n R y *
          ∫ t : ℝ, expWeight1D R t * (G (t, y) - m y) ^ 2) +
        ∫ y : Fin n → ℝ, prodExpWeight n R y * (m y - μ_g) ^ 2 := by
      rw [hcomp_eq]
      have hrew : (fun p : ℝ × (Fin n → ℝ) ↦
          prodExpWeight (n + 1) R (e.symm p) * (g (e.symm p) - μ_g) ^ 2) =
          fun p ↦ expWeight1D R p.1 * prodExpWeight n R p.2 * (G p - μ_g) ^ 2 :=
        funext fun p ↦ by rw [hw_split p]
      have hsq_m : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ (G p - μ_g) ^ 2) :=
        (hG_m.sub measurable_const).pow_const 2
      have hsq_bd : ∀ p : ℝ × (Fin n → ℝ), |(G p - μ_g) ^ 2| ≤ (M + |μ_g|) ^ 2 := fun p ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        have hab : |G p - μ_g| ≤ M + |μ_g| := (abs_sub _ _).trans (add_le_add (hG_bd p) le_rfl)
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
      rw [hrew, integral_prod_symm _ (integrable_prod_expWeight1D_mul hR hsq_m hsq_bd)]
      have hinner : ∀ y : Fin n → ℝ,
          ∫ t : ℝ, expWeight1D R t * prodExpWeight n R y * (G (t, y) - μ_g) ^ 2 =
            prodExpWeight n R y * (∫ t : ℝ, expWeight1D R t * (G (t, y) - m y) ^ 2) +
              prodExpWeight n R y * (m y - μ_g) ^ 2 := by
        intro y
        have hGy_m : Measurable (fun t : ℝ ↦ G (t, y)) :=
          hG_m.comp (measurable_id.prodMk measurable_const)
        have h1 : Integrable (fun t : ℝ ↦ expWeight1D R t * (G (t, y) - m y) ^ 2) volume :=
          integrable_expWeight1D_mul_sq_aux hR (hGy_m.sub measurable_const)
            (fun t ↦ (abs_sub _ _).trans (add_le_add (hG_bd (t, y)) le_rfl))
        have hG_int : Integrable (fun t : ℝ ↦ expWeight1D R t * G (t, y)) volume := by
          refine ((integrable_expWeight1D hR).const_mul M).mono'
            ((measurable_expWeight1D R).mul hGy_m).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (expWeight1D_nonneg hR t), mul_comm]
          exact mul_le_mul_of_nonneg_right (hG_bd (t, y)) (expWeight1D_nonneg hR t)
        have hcross_int : Integrable (fun t : ℝ ↦
            (2 * (m y - μ_g)) * (expWeight1D R t * G (t, y) - m y * expWeight1D R t)) volume :=
          (hG_int.sub ((integrable_expWeight1D hR).const_mul (m y))).const_mul _
        have h1c_int : Integrable (fun t : ℝ ↦
            expWeight1D R t * (G (t, y) - m y) ^ 2 +
              (2 * (m y - μ_g)) * (expWeight1D R t * G (t, y) - m y * expWeight1D R t)) volume :=
          h1.add hcross_int
        have hcross_zero : ∫ t : ℝ,
            (2 * (m y - μ_g)) * (expWeight1D R t * G (t, y) - m y * expWeight1D R t) = 0 := by
          rw [integral_const_mul, integral_sub hG_int ((integrable_expWeight1D hR).const_mul (m y)),
            integral_const_mul, integral_expWeight1D hR, mul_one]
          change (2 * (m y - μ_g)) * (m y - m y) = 0; ring
        have hfact : (fun t : ℝ ↦ expWeight1D R t * prodExpWeight n R y * (G (t, y) - μ_g) ^ 2) =
            fun t ↦ prodExpWeight n R y *
              ((expWeight1D R t * (G (t, y) - m y) ^ 2 +
                (2 * (m y - μ_g)) * (expWeight1D R t * G (t, y) - m y * expWeight1D R t)) +
                (m y - μ_g) ^ 2 * expWeight1D R t) := funext fun t ↦ by ring
        rw [hfact, integral_const_mul,
          integral_add
            (f := fun t ↦ expWeight1D R t * (G (t, y) - m y) ^ 2 +
              (2 * (m y - μ_g)) * (expWeight1D R t * G (t, y) - m y * expWeight1D R t))
            (g := fun t ↦ (m y - μ_g) ^ 2 * expWeight1D R t)
            h1c_int ((integrable_expWeight1D hR).const_mul _),
          integral_add h1 hcross_int, hcross_zero, add_zero, integral_const_mul,
          integral_expWeight1D hR, mul_one, mul_add]
      simp_rw [hinner]
      have hterm1_int : Integrable (fun y : Fin n → ℝ ↦
          prodExpWeight n R y * ∫ t : ℝ, expWeight1D R t * (G (t, y) - m y) ^ 2) volume := by
        have hm1 : Measurable (fun y : Fin n → ℝ ↦
            ∫ t : ℝ, expWeight1D R t * (G (t, y) - m y) ^ 2) :=
          ((((measurable_expWeight1D R).comp measurable_fst).mul
            ((hG_m.sub (hm_m.comp measurable_snd)).pow_const 2)).stronglyMeasurable)
          |>.integral_prod_left'.measurable
        refine integrable_prodExpWeight_mul_bounded n hR hm1 (B := (2 * M) ^ 2) fun y ↦ ?_
        rw [abs_of_nonneg (integral_nonneg fun t ↦
          mul_nonneg (expWeight1D_nonneg hR t) (sq_nonneg _))]
        calc ∫ t : ℝ, expWeight1D R t * (G (t, y) - m y) ^ 2
            ≤ ∫ t : ℝ, expWeight1D R t * (2 * M) ^ 2 := by
              refine integral_mono (integrable_expWeight1D_mul_sq_aux hR
                ((hG_m.comp (measurable_id.prodMk measurable_const)).sub measurable_const)
                (fun t ↦ (abs_sub _ _).trans (add_le_add (hG_bd (t, y)) le_rfl)))
                ((integrable_expWeight1D hR).mul_const _) fun t ↦
                mul_le_mul_of_nonneg_left ?_ (expWeight1D_nonneg hR t)
              have hab : |G (t, y) - m y| ≤ 2 * M :=
                (abs_sub _ _).trans (by linarith [hG_bd (t, y), hm_bd y])
              simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
          _ = (2 * M) ^ 2 := by rw [integral_mul_const, integral_expWeight1D hR, one_mul]
      have hterm2_int : Integrable (fun y : Fin n → ℝ ↦
          prodExpWeight n R y * (m y - μ_g) ^ 2) volume :=
        integrable_prodExpWeight_mul_bounded n hR ((hm_m.sub measurable_const).pow_const 2)
          (B := (M + |μ_g|) ^ 2) fun y ↦ by
            rw [abs_of_nonneg (sq_nonneg _)]
            have hab : |m y - μ_g| ≤ M + |μ_g| := (abs_sub _ _).trans (add_le_add (hm_bd y) le_rfl)
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
      exact integral_add hterm1_int hterm2_int
    -- Bound term 1 using `poincare_1d_expWeight1D` along coordinate `0`
    have hshift0_eq : ∀ s : ℝ,
        ∫ y : Fin n → ℝ, prodExpWeight n R y *
          (∫ t : ℝ, expWeight1D R t * (G (t, y) - G (t + s, y)) ^ 2) =
        ∫ x : Fin (n + 1) → ℝ, prodExpWeight (n + 1) R x *
          (g x - g (Function.update x 0 (x 0 + s))) ^ 2 := by
      intro s
      rw [hcomp_eq]
      have hH_m : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ (G p - G (p.1 + s, p.2)) ^ 2) :=
        (hG_m.sub (hG_m.comp ((measurable_fst.add measurable_const).prodMk
          measurable_snd))).pow_const 2
      have hH_bd : ∀ p : ℝ × (Fin n → ℝ), |(G p - G (p.1 + s, p.2)) ^ 2| ≤ (2 * M) ^ 2 := fun p ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        have hab : |G p - G (p.1 + s, p.2)| ≤ 2 * M :=
          (abs_sub _ _).trans (by linarith [hG_bd p, hG_bd (p.1 + s, p.2)])
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
      have hrew : (fun p : ℝ × (Fin n → ℝ) ↦ prodExpWeight (n + 1) R (e.symm p) *
          (g (e.symm p) - g (Function.update (e.symm p) 0 (e.symm p 0 + s))) ^ 2) =
          fun p ↦ expWeight1D R p.1 * prodExpWeight n R p.2 * (G p - G (p.1 + s, p.2)) ^ 2 := by
        ext ⟨t, y⟩; rw [hw_split (t, y), hupd0 t s y]
      rw [hrew, integral_prod_symm _ (integrable_prod_expWeight1D_mul hR hH_m hH_bd)]
      congr 1; ext y
      have hrew2 : (fun t : ℝ ↦ expWeight1D R t * prodExpWeight n R y *
          (G (t, y) - G (t + s, y)) ^ 2) =
          fun t ↦ prodExpWeight n R y * (expWeight1D R t * (G (t, y) - G (t + s, y)) ^ 2) :=
        funext fun t ↦ by ring
      rw [hrew2, integral_const_mul]
    have hcoord0 : ∫ y : Fin n → ℝ, prodExpWeight n R y *
        (∫ t : ℝ, expWeight1D R t * (G (t, y) - m y) ^ 2) ≤
        128 * (R / h) ^ 2 *
          (∫ x : Fin (n + 1) → ℝ, prodExpWeight (n + 1) R x *
            (g x - g (Function.update x 0 (x 0 - h))) ^ 2) +
        (4 * R / h) * (2 * h)⁻¹ *
          ∫ s in Ioo (-2 * h) (2 * h),
            ∫ x : Fin (n + 1) → ℝ, prodExpWeight (n + 1) R x *
              (g x - g (Function.update x 0 (x 0 + s))) ^ 2 := by
      let A : (Fin n → ℝ) → ℝ := fun y ↦
        ∫ t : ℝ, expWeight1D R t * (G (t, y) - G (t + (-h), y)) ^ 2
      let B_fn : (Fin n → ℝ) → ℝ → ℝ := fun y s ↦
        ∫ t : ℝ, expWeight1D R t * (G (t, y) - G (t + s, y)) ^ 2
      have hA_int : Integrable (fun y ↦ prodExpWeight n R y * A y) volume := by
        have hmA : Measurable A :=
          ((((measurable_expWeight1D R).comp measurable_fst).mul
            ((hG_m.sub (hG_m.comp ((measurable_fst.add measurable_const).prodMk
              measurable_snd))).pow_const 2)).stronglyMeasurable).integral_prod_left'.measurable
        refine integrable_prodExpWeight_mul_bounded n hR hmA (B := (2 * M) ^ 2) fun y ↦ ?_
        rw [abs_of_nonneg (integral_nonneg fun t ↦
          mul_nonneg (expWeight1D_nonneg hR t) (sq_nonneg _))]
        calc A y ≤ ∫ t : ℝ, expWeight1D R t * (2 * M) ^ 2 := by
              refine integral_mono (integrable_expWeight1D_mul_sq_aux hR
                ((hG_m.comp (measurable_id.prodMk measurable_const)).sub
                  (hG_m.comp ((measurable_id.add_const (-h)).prodMk measurable_const)))
                (fun t ↦ (abs_sub _ _).trans (add_le_add (hG_bd _) (hG_bd _))))
                ((integrable_expWeight1D hR).mul_const _) fun t ↦
                mul_le_mul_of_nonneg_left ?_ (expWeight1D_nonneg hR t)
              have hab : |G (t, y) - G (t + (-h), y)| ≤ 2 * M :=
                (abs_sub _ _).trans (by linarith [hG_bd (t, y), hG_bd (t + (-h), y)])
              simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
          _ = (2 * M) ^ 2 := by rw [integral_mul_const, integral_expWeight1D hR, one_mul]
      have hB_m : Measurable (Function.uncurry B_fn) := by
        let H3 : ℝ × ((Fin n → ℝ) × ℝ) → ℝ := fun q ↦
          expWeight1D R q.1 * (G (q.1, q.2.1) - G (q.1 + q.2.2, q.2.1)) ^ 2
        have hH3_m : Measurable H3 :=
          ((measurable_expWeight1D R).comp measurable_fst).mul
            (((hG_m.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
              (hG_m.comp ((measurable_fst.add (measurable_snd.comp measurable_snd)).prodMk
                (measurable_fst.comp measurable_snd)))).pow_const 2)
        exact hH3_m.stronglyMeasurable.integral_prod_left'.measurable
      have hB_bd : ∀ y s, |B_fn y s| ≤ (2 * M) ^ 2 := fun y s ↦ by
        rw [abs_of_nonneg (integral_nonneg fun t ↦
          mul_nonneg (expWeight1D_nonneg hR t) (sq_nonneg _))]
        calc B_fn y s ≤ ∫ t : ℝ, expWeight1D R t * (2 * M) ^ 2 := by
              refine integral_mono (integrable_expWeight1D_mul_sq_aux hR
                ((hG_m.comp (measurable_id.prodMk measurable_const)).sub
                  (hG_m.comp ((measurable_id.add_const s).prodMk measurable_const)))
                (fun t ↦ (abs_sub _ _).trans (add_le_add (hG_bd _) (hG_bd _))))
                ((integrable_expWeight1D hR).mul_const _) fun t ↦
                mul_le_mul_of_nonneg_left ?_ (expWeight1D_nonneg hR t)
              have hab : |G (t, y) - G (t + s, y)| ≤ 2 * M :=
                (abs_sub _ _).trans (by linarith [hG_bd (t, y), hG_bd (t + s, y)])
              simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
          _ = (2 * M) ^ 2 := by rw [integral_mul_const, integral_expWeight1D hR, one_mul]
      have hB_prod : Integrable (fun q : (Fin n → ℝ) × ℝ ↦ prodExpWeight n R q.1 * B_fn q.1 q.2)
          (volume.prod (volume.restrict (Ioo (-2 * h) (2 * h)))) := by
        have hdom : Integrable (fun q : (Fin n → ℝ) × ℝ ↦
            ((2 * M) ^ 2 * prodExpWeight n R q.1) * (1 : ℝ))
            (volume.prod (volume.restrict (Ioo (-2 * h) (2 * h)))) :=
          ((integrable_prodExpWeight n hR).const_mul ((2 * M) ^ 2)).mul_prod
            (integrableOn_const (by simp : volume (Ioo (-2 * h) (2 * h)) ≠ ⊤))
        refine hdom.mono'
          (((measurable_prodExpWeight n R).comp measurable_fst).mul hB_m).aestronglyMeasurable
          (ae_of_all _ fun q ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prodExpWeight_nonneg n hR q.1), mul_one,
          mul_comm ((2 * M) ^ 2)]
        exact mul_le_mul_of_nonneg_left (hB_bd q.1 q.2) (prodExpWeight_nonneg n hR q.1)
      have hB_int_y : Integrable (fun y : Fin n → ℝ ↦
          prodExpWeight n R y * ∫ s in Ioo (-2 * h) (2 * h), B_fn y s) volume := by
        have h1 := hB_prod.integral_prod_left
        refine h1.congr (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [integral_const_mul]
      have hterm1_int : Integrable (fun y : Fin n → ℝ ↦
          prodExpWeight n R y * ∫ t : ℝ, expWeight1D R t * (G (t, y) - m y) ^ 2) volume := by
        have hm1 : Measurable (fun y : Fin n → ℝ ↦
            ∫ t : ℝ, expWeight1D R t * (G (t, y) - m y) ^ 2) :=
          ((((measurable_expWeight1D R).comp measurable_fst).mul
            ((hG_m.sub (hm_m.comp measurable_snd)).pow_const 2)).stronglyMeasurable)
          |>.integral_prod_left'.measurable
        refine integrable_prodExpWeight_mul_bounded n hR hm1 (B := (2 * M) ^ 2) fun y ↦ ?_
        rw [abs_of_nonneg (integral_nonneg fun t ↦
          mul_nonneg (expWeight1D_nonneg hR t) (sq_nonneg _))]
        calc ∫ t : ℝ, expWeight1D R t * (G (t, y) - m y) ^ 2
            ≤ ∫ t : ℝ, expWeight1D R t * (2 * M) ^ 2 := by
              refine integral_mono (integrable_expWeight1D_mul_sq_aux hR
                ((hG_m.comp (measurable_id.prodMk measurable_const)).sub measurable_const)
                (fun t ↦ (abs_sub _ _).trans (add_le_add (hG_bd (t, y)) le_rfl)))
                ((integrable_expWeight1D hR).mul_const _) fun t ↦
                mul_le_mul_of_nonneg_left ?_ (expWeight1D_nonneg hR t)
              have hab : |G (t, y) - m y| ≤ 2 * M :=
                (abs_sub _ _).trans (by linarith [hG_bd (t, y), hm_bd y])
              simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
          _ = (2 * M) ^ 2 := by rw [integral_mul_const, integral_expWeight1D hR, one_mul]
      have hpt : ∀ y : Fin n → ℝ,
          prodExpWeight n R y * (∫ t : ℝ, expWeight1D R t * (G (t, y) - m y) ^ 2) ≤
            128 * (R / h) ^ 2 * (prodExpWeight n R y * A y) +
              (4 * R / h) * (2 * h)⁻¹ *
                (prodExpWeight n R y * ∫ s in Ioo (-2 * h) (2 * h), B_fn y s) := by
        intro y
        have h1d := poincare_1d_expWeight1D hR hh hhR
          (g := fun t ↦ G (t, y)) (hG_m.comp (measurable_id.prodMk measurable_const))
          (fun t ↦ hG_bd (t, y))
        have hrew : (∫ u : ℝ, expWeight1D R u * (G (u, y) - G (u - h, y)) ^ 2) = A y := by
          dsimp only [A]; congr 1
        dsimp only at h1d
        rw [hrew] at h1d
        have hmul := mul_le_mul_of_nonneg_left h1d (prodExpWeight_nonneg n hR y)
        calc prodExpWeight n R y * (∫ t : ℝ, expWeight1D R t * (G (t, y) - m y) ^ 2)
            ≤ prodExpWeight n R y * (128 * (R / h) ^ 2 * A y +
                (4 * R / h) * (2 * h)⁻¹ * ∫ s in Ioo (-2 * h) (2 * h), B_fn y s) := hmul
          _ = 128 * (R / h) ^ 2 * (prodExpWeight n R y * A y) +
                (4 * R / h) * (2 * h)⁻¹ *
                  (prodExpWeight n R y * ∫ s in Ioo (-2 * h) (2 * h), B_fn y s) := by ring
      have hrhs_int : Integrable (fun y : Fin n → ℝ ↦
          128 * (R / h) ^ 2 * (prodExpWeight n R y * A y) +
            (4 * R / h) * (2 * h)⁻¹ *
              (prodExpWeight n R y * ∫ s in Ioo (-2 * h) (2 * h), B_fn y s)) volume :=
        (hA_int.const_mul _).add (hB_int_y.const_mul _)
      have hmono := integral_mono hterm1_int hrhs_int hpt
      rw [integral_add (f := fun y ↦ 128 * (R / h) ^ 2 * (prodExpWeight n R y * A y))
          (g := fun y ↦ (4 * R / h) * (2 * h)⁻¹ *
            (prodExpWeight n R y * ∫ s in Ioo (-2 * h) (2 * h), B_fn y s))
          (hA_int.const_mul _) (hB_int_y.const_mul _),
        integral_const_mul, integral_const_mul] at hmono
      have hA_eq : ∫ y : Fin n → ℝ, prodExpWeight n R y * A y =
          ∫ x : Fin (n + 1) → ℝ, prodExpWeight (n + 1) R x *
            (g x - g (Function.update x 0 (x 0 - h))) ^ 2 := by
        dsimp only [A]
        have h1 := hshift0_eq (-h)
        simpa only [← sub_eq_add_neg] using h1
      have hB_eq : ∫ y : Fin n → ℝ, (prodExpWeight n R y *
            ∫ s in Ioo (-2 * h) (2 * h), B_fn y s) =
          ∫ s in Ioo (-2 * h) (2 * h),
            ∫ x : Fin (n + 1) → ℝ, prodExpWeight (n + 1) R x *
              (g x - g (Function.update x 0 (x 0 + s))) ^ 2 := by
        have hpull : (fun y : Fin n → ℝ ↦
            prodExpWeight n R y * ∫ s in Ioo (-2 * h) (2 * h), B_fn y s) =
            fun y ↦ ∫ s in Ioo (-2 * h) (2 * h), prodExpWeight n R y * B_fn y s :=
          funext fun y ↦ (integral_const_mul _ _).symm
        rw [hpull, integral_integral_swap (f := fun y s ↦ prodExpWeight n R y * B_fn y s) hB_prod]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ hshift0_eq s
      rwa [hA_eq, hB_eq] at hmono
    -- Bound term 2 using the induction hypothesis on `m` and 1D Cauchy–Schwarz
    have hshift_succ_le : ∀ (j : Fin n) (s : ℝ),
        ∫ y : Fin n → ℝ, prodExpWeight n R y *
          (m y - m (Function.update y j (y j + s))) ^ 2 ≤
        ∫ x : Fin (n + 1) → ℝ, prodExpWeight (n + 1) R x *
          (g x - g (Function.update x j.succ (x j.succ + s))) ^ 2 := by
      intro j s
      let upd : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦ Function.update y j (y j + s)
      have hupd_m : Measurable upd :=
        measurable_pi_iff.mpr fun l ↦ by
          by_cases hlj : l = j
          · subst hlj
            have heq : (fun y : Fin n → ℝ ↦ upd y l) = fun y ↦ y l + s :=
              funext fun y ↦ Function.update_self l (y l + s) y
            rw [heq]
            exact (measurable_pi_apply l).add measurable_const
          · have heq : (fun y : Fin n → ℝ ↦ upd y l) = fun y ↦ y l :=
              funext fun y ↦ Function.update_of_ne hlj (y j + s) y
            rw [heq]
            exact measurable_pi_apply l
      have hH_m : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ (G p - G (p.1, upd p.2)) ^ 2) :=
        (hG_m.sub (hG_m.comp (measurable_fst.prodMk (hupd_m.comp measurable_snd)))).pow_const 2
      have hH_bd : ∀ p : ℝ × (Fin n → ℝ), |(G p - G (p.1, upd p.2)) ^ 2| ≤ (2 * M) ^ 2 := fun p ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        have hab : |G p - G (p.1, upd p.2)| ≤ 2 * M :=
          (abs_sub _ _).trans (by linarith [hG_bd p, hG_bd (p.1, upd p.2)])
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
      have hrhs_eq : ∫ x : Fin (n + 1) → ℝ, prodExpWeight (n + 1) R x *
            (g x - g (Function.update x j.succ (x j.succ + s))) ^ 2 =
          ∫ y : Fin n → ℝ, prodExpWeight n R y *
            ∫ t : ℝ, expWeight1D R t * (G (t, y) - G (t, upd y)) ^ 2 := by
        rw [hcomp_eq]
        have hrew : (fun p : ℝ × (Fin n → ℝ) ↦ prodExpWeight (n + 1) R (e.symm p) *
            (g (e.symm p) - g (Function.update (e.symm p) j.succ (e.symm p j.succ + s))) ^ 2) =
            fun p ↦ expWeight1D R p.1 * prodExpWeight n R p.2 * (G p - G (p.1, upd p.2)) ^ 2 := by
          ext ⟨t, y⟩; rw [hw_split (t, y), hupd_succ t s y j]
        rw [hrew, integral_prod_symm _ (integrable_prod_expWeight1D_mul hR hH_m hH_bd)]
        congr 1; ext y
        have hrew2 : (fun t : ℝ ↦ expWeight1D R t * prodExpWeight n R y *
            (G (t, y) - G (t, upd y)) ^ 2) =
            fun t ↦ prodExpWeight n R y * (expWeight1D R t * (G (t, y) - G (t, upd y)) ^ 2) :=
          funext fun t ↦ by ring
        rw [hrew2, integral_const_mul]
      rw [hrhs_eq]
      have hlhs_int : Integrable (fun y : Fin n → ℝ ↦
          prodExpWeight n R y * (m y - m (upd y)) ^ 2) volume :=
        integrable_prodExpWeight_mul_bounded n hR ((hm_m.sub (hm_m.comp hupd_m)).pow_const 2)
          (B := (2 * M) ^ 2) fun y ↦ by
            rw [abs_of_nonneg (sq_nonneg _)]
            have hab : |m y - m (upd y)| ≤ 2 * M :=
              (abs_sub _ _).trans (by linarith [hm_bd y, hm_bd (upd y)])
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
      have hrhs_int : Integrable (fun y : Fin n → ℝ ↦
          prodExpWeight n R y *
            ∫ t : ℝ, expWeight1D R t * (G (t, y) - G (t, upd y)) ^ 2) volume := by
        have h1 := (integrable_prod_expWeight1D_mul hR hH_m hH_bd).integral_prod_right
        refine h1.congr (ae_of_all _ fun y ↦ ?_)
        dsimp only
        have hrew2 : (fun t : ℝ ↦ expWeight1D R t * prodExpWeight n R y *
            (G (t, y) - G (t, upd y)) ^ 2) =
            fun t ↦ prodExpWeight n R y * (expWeight1D R t * (G (t, y) - G (t, upd y)) ^ 2) :=
          funext fun t ↦ by ring
        rw [hrew2, integral_const_mul]
      refine integral_mono hlhs_int hrhs_int fun y ↦
        mul_le_mul_of_nonneg_left ?_ (prodExpWeight_nonneg n hR y)
      have hdiff : m y - m (upd y) = ∫ t : ℝ, expWeight1D R t * (G (t, y) - G (t, upd y)) := by
        dsimp only [m]
        have hG1 : Integrable (fun t : ℝ ↦ expWeight1D R t * G (t, y)) volume := by
          refine ((integrable_expWeight1D hR).const_mul M).mono'
            ((measurable_expWeight1D R).mul
              (hG_m.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
            (ae_of_all _ fun t ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (expWeight1D_nonneg hR t), mul_comm]
          exact mul_le_mul_of_nonneg_right (hG_bd _) (expWeight1D_nonneg hR t)
        have hG2 : Integrable (fun t : ℝ ↦ expWeight1D R t * G (t, upd y)) volume := by
          refine ((integrable_expWeight1D hR).const_mul M).mono'
            ((measurable_expWeight1D R).mul
              (hG_m.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
            (ae_of_all _ fun t ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (expWeight1D_nonneg hR t), mul_comm]
          exact mul_le_mul_of_nonneg_right (hG_bd _) (expWeight1D_nonneg hR t)
        rw [← integral_sub hG1 hG2]
        congr 1; ext t; ring
      rw [hdiff]
      exact sq_integral_expWeight1D_mul_le hR (B := 2 * M)
        ((hG_m.comp (measurable_id.prodMk measurable_const)).sub
          (hG_m.comp (measurable_id.prodMk measurable_const)))
        (fun t ↦ (abs_sub _ _).trans (by linarith [hG_bd (t, y), hG_bd (t, upd y)]))
    have hih := ih hm_m hm_bd
    dsimp only at hih
    rw [← hμ_eq] at hih
    have hsum_succ : ∑ j : Fin n,
          (128 * (R / h) ^ 2 *
            (∫ y : Fin n → ℝ, prodExpWeight n R y *
              (m y - m (Function.update y j (y j - h))) ^ 2) +
          (4 * R / h) * (2 * h)⁻¹ *
            ∫ s in Ioo (-2 * h) (2 * h),
              ∫ y : Fin n → ℝ, prodExpWeight n R y *
                (m y - m (Function.update y j (y j + s))) ^ 2) ≤
        ∑ j : Fin n,
          (128 * (R / h) ^ 2 *
            (∫ x : Fin (n + 1) → ℝ, prodExpWeight (n + 1) R x *
              (g x - g (Function.update x j.succ (x j.succ - h))) ^ 2) +
          (4 * R / h) * (2 * h)⁻¹ *
            ∫ s in Ioo (-2 * h) (2 * h),
              ∫ x : Fin (n + 1) → ℝ, prodExpWeight (n + 1) R x *
                (g x - g (Function.update x j.succ (x j.succ + s))) ^ 2) := by
      refine Finset.sum_le_sum fun j _ ↦ add_le_add ?_ ?_
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa only [← sub_eq_add_neg] using hshift_succ_le j (-h)
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hfin : volume (Ioo (-2 * h) (2 * h)) < ⊤ := by simp
        have hint_bd : ∀ {k : ℕ} {f : (Fin k → ℝ) → ℝ} (hf_m : Measurable f)
            (hf_bd : ∀ x, |f x| ≤ M) (idx : Fin k),
            IntegrableOn (fun s : ℝ ↦ ∫ x : Fin k → ℝ, prodExpWeight k R x *
              (f x - f (Function.update x idx (x idx + s))) ^ 2) (Ioo (-2 * h) (2 * h)) volume := by
          intro k f hf_m hf_bd idx
          have hupd_k : Measurable (fun q : (Fin k → ℝ) × ℝ ↦
              Function.update q.1 idx (q.1 idx + q.2)) :=
            measurable_pi_iff.mpr fun l ↦ by
              by_cases hl : l = idx
              · subst hl
                have heq : (fun q : (Fin k → ℝ) × ℝ ↦
                    Function.update q.1 l (q.1 l + q.2) l) = fun q ↦ q.1 l + q.2 :=
                  funext fun q ↦ Function.update_self l (q.1 l + q.2) q.1
                rw [heq]
                exact ((measurable_pi_apply l).comp measurable_fst).add measurable_snd
              · have heq : (fun q : (Fin k → ℝ) × ℝ ↦
                    Function.update q.1 idx (q.1 idx + q.2) l) = fun q ↦ q.1 l :=
                  funext fun q ↦ Function.update_of_ne hl (q.1 idx + q.2) q.1
                rw [heq]
                exact (measurable_pi_apply l).comp measurable_fst
          have hsm : StronglyMeasurable (fun q : (Fin k → ℝ) × ℝ ↦ prodExpWeight k R q.1 *
              (f q.1 - f (Function.update q.1 idx (q.1 idx + q.2))) ^ 2) :=
            (((measurable_prodExpWeight k R).comp measurable_fst).mul
              (((hf_m.comp measurable_fst).sub (hf_m.comp hupd_k)).pow_const 2)).stronglyMeasurable
          refine (integrableOn_const hfin.ne (C := (2 * M) ^ 2)).mono'
            hsm.integral_prod_left'.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun x ↦
            mul_nonneg (prodExpWeight_nonneg k hR x) (sq_nonneg _))]
          calc ∫ x : Fin k → ℝ, prodExpWeight k R x *
                  (f x - f (Function.update x idx (x idx + s))) ^ 2
              ≤ ∫ x : Fin k → ℝ, prodExpWeight k R x * (2 * M) ^ 2 := by
                refine integral_mono ?_ ((integrable_prodExpWeight k hR).mul_const _) fun x ↦
                  mul_le_mul_of_nonneg_left ?_ (prodExpWeight_nonneg k hR x)
                · refine integrable_prodExpWeight_mul_bounded k hR (B := (2 * M) ^ 2)
                    ((hf_m.sub (hf_m.comp (hupd_k.comp
                      (measurable_id.prodMk measurable_const)))).pow_const 2) fun x ↦ ?_
                  rw [abs_of_nonneg (sq_nonneg _)]
                  have hab : |f x - f (Function.update x idx (x idx + s))| ≤ 2 * M :=
                    (abs_sub _ _).trans (by
                      linarith [hf_bd x, hf_bd (Function.update x idx (x idx + s))])
                  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
                · have hab : |f x - f (Function.update x idx (x idx + s))| ≤ 2 * M :=
                    (abs_sub _ _).trans (by
                      linarith [hf_bd x, hf_bd (Function.update x idx (x idx + s))])
                  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
            _ = (2 * M) ^ 2 := by
                rw [integral_mul_const, integral_prodExpWeight_eq_one k hR, one_mul]
        exact setIntegral_mono_on (hint_bd hm_m hm_bd j) (hint_bd hg_m hg_bd j.succ)
          measurableSet_Ioo fun s _ ↦ hshift_succ_le j s
    rw [hltv, Fin.sum_univ_succ]
    linarith [hcoord0, hih, hsum_succ]

end TensorExpPoincare

/-! ### 2. Cube-Bridging Shift Bound and Weighted Nonlocal Poincaré Inequality -/

section WeightedNonlocalPoincare

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Uniform lower bound on the jump kernel $J(u, v) \ge c_J (R')^{-d-\alpha}$ for pairs with
$0 < \|u - v\| \le R'$, where $R' = R$ if $\beta = 0$ and $R' = \min(R, 1)$ otherwise. -/
private lemma exists_jumpKernel_lower_on_effectiveScale
    (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ c_J > 0, ∀ {R : ℝ}, 0 < R →
      let R' : ℝ := if β = 0 then R else min R 1
      ∀ u v : EuclideanSpace ℝ (Fin d), 0 < ‖u - v‖ → ‖u - v‖ ≤ R' →
        c_J * R' ^ (-(d : ℝ) - α) ≤ stableLikeJumpKernel β α ψ κ u v := by
  obtain ⟨L₁, L₂, γ₁, γ₂, htemp⟩ := hadm.hasTemperingProfile
  obtain ⟨L₃, L₄, ρ, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  have hL₂ : 0 < L₂ := htemp.L₂_pos
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have hα : 0 < α := hadm.alpha_pos
  have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  let c_ψ : ℝ := if β = 0 then min 1 (L₂ * Real.exp γ₂)⁻¹ else 1
  have hc_ψ : 0 < c_ψ := by
    dsimp only [c_ψ]
    split_ifs
    · exact lt_min zero_lt_one (inv_pos.mpr (mul_pos hL₂ (Real.exp_pos γ₂)))
    · exact zero_lt_one
  refine ⟨L₃⁻¹ * c_ψ, mul_pos (inv_pos.mpr hL₃) hc_ψ, ?_⟩
  intro R hR R' u v hpos hle
  have hR' : 0 < R' := by
    dsimp only [R']
    split_ifs
    · exact hR
    · exact lt_min hR zero_lt_one
  have hrp_mono : R' ^ (-(d : ℝ) - α) ≤ ‖u - v‖ ^ (-(d : ℝ) - α) :=
    Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)
  have hrad : c_ψ * ‖u - v‖ ^ (-(d : ℝ) - α) ≤ stableLikeRadialProfile β d α ψ ‖u - v‖ := by
    by_cases hβ0 : β = 0
    · subst hβ0
      simp only [c_ψ, ↓reduceIte]
      rw [stableLikeRadialProfile_of_ne_top_of_pos ENNReal.zero_ne_top d α ψ hpos]
      by_cases hr1 : ‖u - v‖ ≤ 1
      · rw [htemp.eq_one_of_mem_Ioc ⟨hpos, hr1⟩, inv_one, mul_one]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hpos.le _) (min_le_left _ _)
      · push Not at hr1
        have hψ_le : ψ ‖u - v‖ ≤ L₂ * Real.exp γ₂ := by
          have hb := (htemp.bounds_of_ne_top ENNReal.zero_ne_top hr1).2
          simpa only [ENNReal.toReal_zero, Real.rpow_zero, mul_one] using hb
        have hinv : (L₂ * Real.exp γ₂)⁻¹ ≤ (ψ ‖u - v‖)⁻¹ :=
          inv_anti₀ (htemp.pos_of_pos hpos) hψ_le
        calc min 1 (L₂ * Real.exp γ₂)⁻¹ * ‖u - v‖ ^ (-(d : ℝ) - α)
            ≤ (L₂ * Real.exp γ₂)⁻¹ * ‖u - v‖ ^ (-(d : ℝ) - α) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hpos.le _)
          _ ≤ (ψ ‖u - v‖)⁻¹ * ‖u - v‖ ^ (-(d : ℝ) - α) :=
              mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hpos.le _)
          _ = ‖u - v‖ ^ (-(d : ℝ) - α) * (ψ ‖u - v‖)⁻¹ := mul_comm _ _
    · simp only [c_ψ, hβ0, ↓reduceIte, one_mul]
      have hr1 : ‖u - v‖ ≤ 1 := hle.trans (by dsimp only [R']; simp [hβ0])
      by_cases htop : β = ⊤
      · subst htop
        rw [stableLikeRadialProfile_top_of_mem_Ioc d α ψ ⟨hpos, hr1⟩]
      · rw [stableLikeRadialProfile_of_ne_top_of_pos htop d α ψ hpos,
          htemp.eq_one_of_mem_Ioc ⟨hpos, hr1⟩, inv_one, mul_one]
  rw [stableLikeJumpKernel_apply]
  calc (L₃⁻¹ * c_ψ) * R' ^ (-(d : ℝ) - α)
      = L₃⁻¹ * (c_ψ * R' ^ (-(d : ℝ) - α)) := by ring
    _ ≤ L₃⁻¹ * (c_ψ * ‖u - v‖ ^ (-(d : ℝ) - α)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrp_mono hc_ψ.le)
          (inv_nonneg.mpr hL₃.le)
    _ ≤ κ u v * stableLikeRadialProfile β d α ψ ‖u - v‖ :=
        mul_le_mul (hκ.lower_le u v) hrad
          (mul_nonneg hc_ψ.le (Real.rpow_nonneg hpos.le _)) (hκ.pos u v).le

/-- Cube-bridging shift-to-energy bound: for any displacement $v \in \mathbb{R}^d$ with
$\|v\| \le 2 h$ ($h = R' / 4$), the weighted squared shift difference is controlled by
$C_{\mathrm{br}} (R')^\alpha$ times the truncated weighted nonlocal energy. -/
private lemma shift_integral_le_nonlocal_energy
    (hadm : IsAdmissibleJumpKernel β α ψ κ) {c_J : ℝ} (hcJ : 0 < c_J)
    (hJ_lo : ∀ {R : ℝ}, 0 < R →
      let R' : ℝ := if β = 0 then R else min R 1
      ∀ u v : EuclideanSpace ℝ (Fin d), 0 < ‖u - v‖ → ‖u - v‖ ≤ R' →
        c_J * R' ^ (-(d : ℝ) - α) ≤ stableLikeJumpKernel β α ψ κ u v)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R M : ℝ} (hR : 0 < R)
    {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ ≤ 2 * ((if β = 0 then R else min R 1) / 4))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_m : Measurable f) (hf_bd : ∀ z, |f z| ≤ M)
    (hf_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      if ‖q.1 - q.2‖ ≤ R then
        Real.sqrt (expWeight x₀ R q.1 * expWeight x₀ R q.2) * (f q.1 - f q.2) ^ 2 *
          stableLikeJumpKernel β α ψ κ q.1 q.2
      else 0) (volume.prod volume)) :
    let R' : ℝ := if β = 0 then R else min R 1
    ∫ z : EuclideanSpace ℝ (Fin d), expWeight x₀ R z * (f z - f (z + v)) ^ 2 ≤
      (4 * Real.exp (Real.sqrt d) * (4 * Real.sqrt d) ^ d * c_J⁻¹) * R' ^ α *
        ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (if ‖q.1 - q.2‖ ≤ R then
            Real.sqrt (expWeight x₀ R q.1 * expWeight x₀ R q.2) * (f q.1 - f q.2) ^ 2 *
              stableLikeJumpKernel β α ψ κ q.1 q.2
          else 0) ∂(volume.prod volume) := by
  intro R'
  have hd1 : 1 ≤ d := hadm.one_le_dim
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hR' : 0 < R' := by
    dsimp only [R']
    split_ifs
    · exact hR
    · exact lt_min hR zero_lt_one
  have hR'_le : R' ≤ R := by
    dsimp only [R']
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  let h : ℝ := R' / 4
  have hh : 0 < h := by positivity
  let δ : ℝ := h / (2 * Real.sqrt d)
  have hδ : 0 < δ := by positivity
  let φ := expWeight x₀ R
  let J := stableLikeJumpKernel β α ψ κ
  let D : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    if ‖q.1 - q.2‖ ≤ R then
      Real.sqrt (φ q.1 * φ q.2) * (f q.1 - f q.2) ^ 2 * J q.1 q.2
    else 0
  have hD_nn : ∀ q, 0 ≤ D q := fun q ↦ by
    dsimp only [D]
    split_ifs
    · exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
        (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff _ _)
    · exact le_rfl
  let Q : Set (EuclideanSpace ℝ (Fin d)) :=
    {w : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, w j ∈ Icc (-δ) δ}
  have hQ_pre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' Q =
      Set.univ.pi (fun _ : Fin d ↦ Icc (-δ) δ) := by
    ext x; simp [Q, Pi.le_def, forall_and]
  have hQ_meas : MeasurableSet Q := by
    have heq : Q = ⋂ j : Fin d, (fun w : EuclideanSpace ℝ (Fin d) ↦ w j) ⁻¹' Icc (-δ) δ := by
      ext w; simp [Q]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ j).measurable
  have hQ_vol : volume.real Q = (R' / (4 * Real.sqrt d)) ^ d := by
    have hmp := PiLp.volume_preserving_toLp (Fin d)
    have hvol_e : volume Q = (ENNReal.ofReal (2 * δ)) ^ d := by
      rw [← hmp.measure_preimage hQ_meas.nullMeasurableSet, hQ_pre, volume_pi_pi]
      simp [Real.volume_Icc, show δ - -δ = 2 * δ by ring]
    rw [Measure.real, hvol_e, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
    congr 1; dsimp only [δ, h]; field_simp [hsd_pos.ne']
  have hQ_vol_pos : 0 < volume.real Q := by rw [hQ_vol]; positivity
  have hQ_fin : volume Q ≠ ⊤ := by
    have hmp := PiLp.volume_preserving_toLp (Fin d)
    rw [← hmp.measure_preimage hQ_meas.nullMeasurableSet, hQ_pre, volume_pi_pi]
    exact (ENNReal.prod_lt_top fun _ _ ↦ by simp [Real.volume_Icc]).ne
  have hQ_norm : ∀ w ∈ Q, ‖w‖ ≤ h / 2 := by
    intro w hw
    have hsq : ‖w‖ ^ 2 ≤ (h / 2) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      calc ∑ j : Fin d, ‖w j‖ ^ 2
          ≤ ∑ _j : Fin d, δ ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs]
            have hab : |w j| ≤ δ := abs_le.mpr (hw j)
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
        _ = (d : ℝ) * δ ^ 2 := by simp
        _ = (h / 2) ^ 2 := by
            dsimp only [δ]
            rw [div_pow, mul_pow, Real.sq_sqrt hd_pos.le]
            field_simp [hd_pos.ne']
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg w), Real.sqrt_sq (by positivity)] at h1
  -- Pointwise bridging inequality for `z : E` and `w ∈ Q`
  let K_c : ℝ := 2 * Real.exp (Real.sqrt d) * c_J⁻¹ * R' ^ ((d : ℝ) + α)
  have hK_c_pos : 0 < K_c := by positivity
  have hbridge_pt : ∀ (z : EuclideanSpace ℝ (Fin d)), ∀ w ∈ Q,
      φ z * (f z - f (z + v)) ^ 2 ≤ K_c * (D (z, z + w) + D (z + w, z + v)) := by
    intro z w hw
    have hw_h : ‖w‖ ≤ h / 2 := hQ_norm w hw
    have hw_le : ‖w‖ ≤ R' := by dsimp only [h] at hw_h; linarith
    have hv_h : ‖v‖ ≤ 2 * h := hv
    have hv_le : ‖v‖ ≤ R := by dsimp only [h] at hv_h; linarith
    have hvw_le : ‖w - v‖ ≤ R' := by
      calc ‖w - v‖ ≤ ‖w‖ + ‖v‖ := norm_sub_le w v
        _ ≤ h / 2 + 2 * h := add_le_add hw_h hv_h
        _ ≤ R' := by dsimp only [h]; linarith
    have hφ_w : φ z ≤ Real.exp (Real.sqrt d) * φ (z + w) := by
      have h0 := expWeight_le_mul_exp x₀ hR z (z + w)
      have hnr : ‖z - (z + w)‖ = ‖w‖ := by rw [sub_add_cancel_left, norm_neg]
      rw [hnr] at h0
      have hexp_le : Real.sqrt d * ‖w‖ / R ≤ Real.sqrt d := by
        rw [mul_div_assoc]
        exact mul_le_of_le_one_right hsd_pos.le ((div_le_one hR).mpr (hw_le.trans hR'_le))
      exact h0.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le)
        (expWeight_nonneg x₀ hR _))
    have hφ_v : φ z ≤ Real.exp (Real.sqrt d) * φ (z + v) := by
      have h0 := expWeight_le_mul_exp x₀ hR z (z + v)
      have hnr : ‖z - (z + v)‖ = ‖v‖ := by rw [sub_add_cancel_left, norm_neg]
      rw [hnr] at h0
      have hexp_le : Real.sqrt d * ‖v‖ / R ≤ Real.sqrt d := by
        rw [mul_div_assoc]
        exact mul_le_of_le_one_right hsd_pos.le ((div_le_one hR).mpr hv_le)
      exact h0.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le)
        (expWeight_nonneg x₀ hR _))
    have hφ_sqrt1 : φ z ≤ Real.exp (Real.sqrt d) * Real.sqrt (φ z * φ (z + w)) := by
      have hsq : (φ z) ^ 2 ≤ (Real.exp (Real.sqrt d) * Real.sqrt (φ z * φ (z + w))) ^ 2 := by
        rw [mul_pow,
          Real.sq_sqrt (mul_nonneg (expWeight_nonneg x₀ hR _) (expWeight_nonneg x₀ hR _))]
        have hexp1 : 1 ≤ Real.exp (Real.sqrt d) := Real.one_le_exp hsd_pos.le
        have h1 : φ z ≤ Real.exp (Real.sqrt d) * φ z :=
          le_mul_of_one_le_left (expWeight_nonneg x₀ hR z) hexp1
        calc (φ z) ^ 2 = φ z * φ z := sq _
          _ ≤ (Real.exp (Real.sqrt d) * φ z) * (Real.exp (Real.sqrt d) * φ (z + w)) :=
              mul_le_mul h1 hφ_w (expWeight_nonneg x₀ hR z)
                (mul_nonneg (Real.exp_nonneg _) (expWeight_nonneg x₀ hR z))
          _ = Real.exp (Real.sqrt d) ^ 2 * (φ z * φ (z + w)) := by ring
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (expWeight_nonneg x₀ hR z),
        Real.sqrt_sq (mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _))] at h1
    have hφ_sqrt2 : φ z ≤ Real.exp (Real.sqrt d) * Real.sqrt (φ (z + w) * φ (z + v)) := by
      have hsq : (φ z) ^ 2 ≤
          (Real.exp (Real.sqrt d) * Real.sqrt (φ (z + w) * φ (z + v))) ^ 2 := by
        rw [mul_pow,
          Real.sq_sqrt (mul_nonneg (expWeight_nonneg x₀ hR _) (expWeight_nonneg x₀ hR _))]
        have hmul := mul_le_mul hφ_w hφ_v (expWeight_nonneg x₀ hR z)
          (mul_nonneg (Real.exp_nonneg _) (expWeight_nonneg x₀ hR _))
        dsimp only [φ] at *
        linarith
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (expWeight_nonneg x₀ hR z),
        Real.sqrt_sq (mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _))] at h1
    have hJ_pair : ∀ a b : EuclideanSpace ℝ (Fin d), ‖a - b‖ ≤ R' →
        Real.sqrt (φ a * φ b) * (f a - f b) ^ 2 ≤ c_J⁻¹ * R' ^ ((d : ℝ) + α) * D (a, b) := by
      intro a b hab
      have habR : ‖a - b‖ ≤ R := hab.trans hR'_le
      dsimp only [D]
      simp only [habR, ↓reduceIte]
      by_cases h0 : a = b
      · subst h0; simp
      · have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
        have hlo := hJ_lo hR a b hpos hab
        have h1 : 1 ≤ c_J⁻¹ * R' ^ ((d : ℝ) + α) * J a b := by
          calc (1 : ℝ) = (c_J⁻¹ * R' ^ ((d : ℝ) + α)) * (c_J * R' ^ (-(d : ℝ) - α)) := by
                rw [show -(d : ℝ) - α = -((d : ℝ) + α) by ring, Real.rpow_neg hR'.le]
                field_simp [hcJ.ne', (Real.rpow_pos_of_pos hR' ((d : ℝ) + α)).ne']
            _ ≤ (c_J⁻¹ * R' ^ ((d : ℝ) + α)) * J a b :=
                mul_le_mul_of_nonneg_left hlo (by positivity)
        have hnn : 0 ≤ Real.sqrt (φ a * φ b) * (f a - f b) ^ 2 :=
          mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
        calc Real.sqrt (φ a * φ b) * (f a - f b) ^ 2
            = (Real.sqrt (φ a * φ b) * (f a - f b) ^ 2) * 1 := (mul_one _).symm
          _ ≤ (Real.sqrt (φ a * φ b) * (f a - f b) ^ 2) *
                (c_J⁻¹ * R' ^ ((d : ℝ) + α) * J a b) := mul_le_mul_of_nonneg_left h1 hnn
          _ = c_J⁻¹ * R' ^ ((d : ℝ) + α) *
                (Real.sqrt (φ a * φ b) * (f a - f b) ^ 2 * J a b) := by ring
    have htri : (f z - f (z + v)) ^ 2 ≤
        2 * (f z - f (z + w)) ^ 2 + 2 * (f (z + w) - f (z + v)) ^ 2 := by
      nlinarith [sq_nonneg ((f z - f (z + w)) - (f (z + w) - f (z + v)))]
    have h1 : φ z * (f z - f (z + w)) ^ 2 ≤
        Real.exp (Real.sqrt d) * c_J⁻¹ * R' ^ ((d : ℝ) + α) * D (z, z + w) := by
      have hdist : ‖z - (z + w)‖ ≤ R' := by rwa [sub_add_cancel_left, norm_neg]
      calc φ z * (f z - f (z + w)) ^ 2
          ≤ (Real.exp (Real.sqrt d) * Real.sqrt (φ z * φ (z + w))) * (f z - f (z + w)) ^ 2 :=
            mul_le_mul_of_nonneg_right hφ_sqrt1 (sq_nonneg _)
        _ = Real.exp (Real.sqrt d) *
              (Real.sqrt (φ z * φ (z + w)) * (f z - f (z + w)) ^ 2) := by ring
        _ ≤ Real.exp (Real.sqrt d) * (c_J⁻¹ * R' ^ ((d : ℝ) + α) * D (z, z + w)) :=
            mul_le_mul_of_nonneg_left (hJ_pair z (z + w) hdist) (Real.exp_nonneg _)
        _ = Real.exp (Real.sqrt d) * c_J⁻¹ * R' ^ ((d : ℝ) + α) * D (z, z + w) := by ring
    have h2 : φ z * (f (z + w) - f (z + v)) ^ 2 ≤
        Real.exp (Real.sqrt d) * c_J⁻¹ * R' ^ ((d : ℝ) + α) * D (z + w, z + v) := by
      have hdist : ‖(z + w) - (z + v)‖ ≤ R' := by rwa [add_sub_add_left_eq_sub]
      calc φ z * (f (z + w) - f (z + v)) ^ 2
          ≤ (Real.exp (Real.sqrt d) * Real.sqrt (φ (z + w) * φ (z + v))) *
              (f (z + w) - f (z + v)) ^ 2 := mul_le_mul_of_nonneg_right hφ_sqrt2 (sq_nonneg _)
        _ = Real.exp (Real.sqrt d) *
              (Real.sqrt (φ (z + w) * φ (z + v)) * (f (z + w) - f (z + v)) ^ 2) := by ring
        _ ≤ Real.exp (Real.sqrt d) * (c_J⁻¹ * R' ^ ((d : ℝ) + α) * D (z + w, z + v)) :=
            mul_le_mul_of_nonneg_left (hJ_pair (z + w) (z + v) hdist) (Real.exp_nonneg _)
        _ = Real.exp (Real.sqrt d) * c_J⁻¹ * R' ^ ((d : ℝ) + α) * D (z + w, z + v) := by ring
    have hmul := mul_le_mul_of_nonneg_left htri (expWeight_nonneg x₀ hR z)
    dsimp only [K_c]; linarith
  -- Integrate over `w ∈ Q` and `z ∈ ℝ^d`
  have hD_prod := (integrable_prod_iff hf_int.aestronglyMeasurable).mp hf_int
  have hD_symm := (integrable_prod_iff hf_int.swap.aestronglyMeasurable).mp hf_int.swap
  have hD1_int_z : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ∫ w in Q, D (z, z + w)) volume := by
    have hT1 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        D (q.1, q.1 + q.2)) (volume.prod volume) := by
      have hT1_m : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (q.1, q.1 + q.2)) := measurable_fst.prodMk (measurable_fst.add measurable_snd)
      have hmp : MeasurePreserving
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (q.1, q.1 + q.2))
          (volume.prod volume) (volume.prod volume) := by
        refine ⟨hT1_m, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
        rw [Measure.map_apply hT1_m (hs.prod ht), Measure.prod_apply (hT1_m (hs.prod ht))]
        have hsec : ∀ z : EuclideanSpace ℝ (Fin d),
            volume (Prod.mk z ⁻¹' ((fun q : EuclideanSpace ℝ (Fin d) ×
              EuclideanSpace ℝ (Fin d) ↦ (q.1, q.1 + q.2)) ⁻¹' (s ×ˢ t))) =
            s.indicator (fun _ ↦ volume t) z := fun z ↦ by
          by_cases hz : z ∈ s
          · rw [indicator_of_mem hz]
            have heq : (Prod.mk z ⁻¹' ((fun q : EuclideanSpace ℝ (Fin d) ×
                EuclideanSpace ℝ (Fin d) ↦ (q.1, q.1 + q.2)) ⁻¹' (s ×ˢ t))) =
                (fun w ↦ z + w) ⁻¹' t := by ext w; simp [hz]
            rw [heq]
            exact (measurePreserving_add_left volume z).measure_preimage ht.nullMeasurableSet
          · rw [indicator_of_notMem hz]
            have heq : (Prod.mk z ⁻¹' ((fun q : EuclideanSpace ℝ (Fin d) ×
                EuclideanSpace ℝ (Fin d) ↦ (q.1, q.1 + q.2)) ⁻¹' (s ×ˢ t))) = ∅ := by
              ext w; simp [hz]
            rw [heq, measure_empty]
        simp_rw [hsec]
        rw [lintegral_indicator_const hs, mul_comm]
      have hsm : AEStronglyMeasurable
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ D (q.1, q.1 + q.2))
          (volume.prod volume) :=
        hf_int.aestronglyMeasurable.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
      rw [integrable_prod_iff hsm]
      refine ⟨hD_prod.1.mono fun z hz ↦ hz.comp_add_left z, ?_⟩
      refine hD_prod.2.congr (ae_of_all _ fun z ↦ ?_)
      exact (MeasureTheory.integral_add_left_eq_self (fun u ↦ ‖D (z, u)‖) z).symm
    exact (hT1.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_left
  have hD2_int_z : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ∫ w in Q, D (z + w, z + v)) volume := by
    let eT2 : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃ᵐ
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      { toFun := fun q ↦ (q.1 + q.2, q.1 + v)
        invFun := fun q ↦ (q.2 - v, q.1 - q.2 + v)
        left_inv := fun ⟨z, w⟩ ↦ by ext <;> simp
        right_inv := fun ⟨a, b⟩ ↦ by ext <;> simp
        measurable_toFun :=
          (measurable_fst.add measurable_snd).prodMk (measurable_fst.add measurable_const)
        measurable_invFun :=
          (measurable_snd.sub measurable_const).prodMk
            ((measurable_fst.sub measurable_snd).add measurable_const) }
    have hT2_mp : MeasurePreserving eT2 (volume.prod volume) (volume.prod volume) := by
      refine ⟨eT2.measurable, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
      rw [Measure.map_apply eT2.measurable (hs.prod ht),
        Measure.prod_apply (eT2.measurable (hs.prod ht))]
      have hsec : ∀ z : EuclideanSpace ℝ (Fin d),
          volume (Prod.mk z ⁻¹' (eT2 ⁻¹' (s ×ˢ t))) =
          ((fun z ↦ z + v) ⁻¹' t).indicator (fun _ ↦ volume s) z := fun z ↦ by
        by_cases hz : z ∈ (fun z ↦ z + v) ⁻¹' t
        · rw [indicator_of_mem hz]
          have heq : (Prod.mk z ⁻¹' (eT2 ⁻¹' (s ×ˢ t))) = (fun w ↦ z + w) ⁻¹' s := by
            ext w; simp [eT2, show z + v ∈ t from hz]
          rw [heq]
          exact (measurePreserving_add_left volume z).measure_preimage hs.nullMeasurableSet
        · rw [indicator_of_notMem hz]
          have heq : (Prod.mk z ⁻¹' (eT2 ⁻¹' (s ×ˢ t))) = ∅ := by
            ext w; simp [eT2, show z + v ∉ t from hz]
          rw [heq, measure_empty]
      simp_rw [hsec]
      have htv_m : MeasurableSet ((fun z : EuclideanSpace ℝ (Fin d) ↦ z + v) ⁻¹' t) :=
        ht.preimage (measurable_id.add_const v)
      rw [lintegral_indicator_const htv_m,
        (measurePreserving_add_right volume v).measure_preimage ht.nullMeasurableSet]
    have hT2 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        D (q.1 + q.2, q.1 + v)) (volume.prod volume) :=
      (hT2_mp.integrable_comp_emb eT2.measurableEmbedding).mpr hf_int
    exact (hT2.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_left
  have hlhs_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      φ z * (f z - f (z + v)) ^ 2) volume := by
    have hM : 0 ≤ M := le_trans (abs_nonneg (f 0)) (hf_bd 0)
    refine ((integrable_expWeight x₀ hR).const_mul (4 * M ^ 2)).mono'
      ((measurable_expWeight x₀ R).mul
        ((hf_m.sub (hf_m.comp (measurable_id.add_const v))).pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (expWeight_nonneg x₀ hR z) (sq_nonneg _))]
    have hab : |f z - f (z + v)| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hf_bd z, hf_bd (z + v)])
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
    rw [sq_abs, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
    nlinarith [expWeight_nonneg x₀ hR z]
  have hstep_ae : ∀ᵐ z : EuclideanSpace ℝ (Fin d),
      volume.real Q * (φ z * (f z - f (z + v)) ^ 2) ≤
        K_c * ((∫ w in Q, D (z, z + w)) + ∫ w in Q, D (z + w, z + v)) := by
    have hT1_ae : ∀ᵐ z : EuclideanSpace ℝ (Fin d),
        IntegrableOn (fun w ↦ D (z, z + w)) Q volume :=
      hD_prod.1.mono fun z hz ↦ (hz.comp_add_left z).integrableOn
    have hT2_ae : ∀ᵐ z : EuclideanSpace ℝ (Fin d),
        IntegrableOn (fun w ↦ D (z + w, z + v)) Q volume := by
      have h1 : ∀ᵐ z' : EuclideanSpace ℝ (Fin d), Integrable (fun u ↦ D (u, z')) volume :=
        hD_symm.1
      have h2 := (measurePreserving_add_right volume v).quasiMeasurePreserving.ae h1
      exact h2.mono fun z hz ↦ (hz.comp_add_left z).integrableOn
    filter_upwards [hT1_ae, hT2_ae] with z hz1 hz2
    have hsum12 : IntegrableOn (fun w ↦ K_c * (D (z, z + w) + D (z + w, z + v))) Q volume :=
      (hz1.add hz2).const_mul K_c
    have hmono := setIntegral_mono_on (integrableOn_const hQ_fin) hsum12 hQ_meas
      (fun w hw ↦ hbridge_pt z w hw)
    rwa [setIntegral_const, smul_eq_mul, integral_const_mul,
      integral_add (f := fun w ↦ D (z, z + w)) (g := fun w ↦ D (z + w, z + v)) hz1 hz2] at hmono
  have hD12_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      K_c * ((∫ w in Q, D (z, z + w)) + ∫ w in Q, D (z + w, z + v))) volume :=
    (hD1_int_z.add hD2_int_z).const_mul K_c
  have htot := integral_mono_ae (hlhs_int.const_mul (volume.real Q)) hD12_int hstep_ae
  rw [integral_const_mul, integral_const_mul,
    integral_add (f := fun z ↦ ∫ w in Q, D (z, z + w))
      (g := fun z ↦ ∫ w in Q, D (z + w, z + v)) hD1_int_z hD2_int_z] at htot
  have hD1_le : ∫ z : EuclideanSpace ℝ (Fin d), (∫ w in Q, D (z, z + w)) ≤
      ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), D q ∂(volume.prod volume) := by
    rw [integral_prod _ hf_int]
    refine integral_mono_ae hD1_int_z hf_int.integral_prod_left (hD_prod.1.mono fun z hz ↦ ?_)
    calc ∫ w in Q, D (z, z + w)
        ≤ ∫ w : EuclideanSpace ℝ (Fin d), D (z, z + w) :=
          setIntegral_le_integral (hz.comp_add_left z) (ae_of_all _ fun w ↦ hD_nn _)
      _ = ∫ u : EuclideanSpace ℝ (Fin d), D (z, u) :=
          MeasureTheory.integral_add_left_eq_self (fun u ↦ D (z, u)) z
  have hD2_le : ∫ z : EuclideanSpace ℝ (Fin d), (∫ w in Q, D (z + w, z + v)) ≤
      ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), D q ∂(volume.prod volume) := by
    have hsymm_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        ∫ u : EuclideanSpace ℝ (Fin d), D (u, z + v)) volume :=
      (hf_int.swap.integral_prod_left).comp_add_right v
    have h1 : ∀ᵐ z : EuclideanSpace ℝ (Fin d),
        ∫ w in Q, D (z + w, z + v) ≤ ∫ u : EuclideanSpace ℝ (Fin d), D (u, z + v) := by
      have h2 := (measurePreserving_add_right volume v).quasiMeasurePreserving.ae hD_symm.1
      exact h2.mono fun z hz ↦ by
        calc ∫ w in Q, D (z + w, z + v)
            ≤ ∫ w : EuclideanSpace ℝ (Fin d), D (z + w, z + v) :=
              setIntegral_le_integral (hz.comp_add_left z) (ae_of_all _ fun w ↦ hD_nn _)
          _ = ∫ u : EuclideanSpace ℝ (Fin d), D (u, z + v) :=
              MeasureTheory.integral_add_left_eq_self (fun u ↦ D (u, z + v)) z
    calc ∫ z : EuclideanSpace ℝ (Fin d), (∫ w in Q, D (z + w, z + v))
        ≤ ∫ z : EuclideanSpace ℝ (Fin d), ∫ u : EuclideanSpace ℝ (Fin d), D (u, z + v) :=
          integral_mono_ae hD2_int_z hsymm_int h1
      _ = ∫ z' : EuclideanSpace ℝ (Fin d), ∫ u : EuclideanSpace ℝ (Fin d), D (u, z') :=
          MeasureTheory.integral_add_right_eq_self (fun z' ↦ ∫ u, D (u, z')) v
      _ = ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), D q ∂(volume.prod volume) :=
          (integral_prod_symm _ hf_int).symm
  have hcomb : volume.real Q * ∫ z, φ z * (f z - f (z + v)) ^ 2 ≤
      2 * K_c * ∫ q, D q ∂(volume.prod volume) := by
    have hsum : (∫ z, ∫ w in Q, D (z, z + w)) + (∫ z, ∫ w in Q, D (z + w, z + v)) ≤
        2 * ∫ q, D q ∂(volume.prod volume) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hK_c_pos.le
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hQ_vol_pos.le)
  rw [inv_mul_cancel_left₀ hQ_vol_pos.ne'] at hdiv
  refine hdiv.trans_eq ?_
  dsimp only [K_c]
  rw [hQ_vol, div_pow, ← Real.rpow_natCast R' d, Real.rpow_add hR']
  have hR'd_ne : R' ^ (d : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hR' (d : ℝ)).ne'
  have h4sd_ne : (4 * Real.sqrt d) ^ d ≠ 0 := by positivity
  field_simp [hR'd_ne, h4sd_ne, hcJ.ne']
  ring

/-- **Weighted Nonlocal Poincaré Inequality**: for every admissible jump kernel
($\beta \in [0, \infty]$), there exists $C_P > 0$ such that for all centers $x_0 \in \mathbb{R}^d$,
radii $R > 0$, and bounded measurable functions $f : \mathbb{R}^d \to \mathbb{R}$ with integrable
truncated weighted energy,
$$\int_{\mathbb{R}^d} \varphi_{x_0, R}(z) (f(z) - \mu_f)^2 \, dz \le C_P \, \Phi_{\beta,\alpha}(R)
  \iint_{\|z - w\| \le R} \sqrt{\varphi_{x_0, R}(z)\,\varphi_{x_0, R}(w)} (f(z) - f(w))^2
    J(z, w) \, dz \, dw.$$ -/
theorem weighted_nonlocal_poincare (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C_P > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {R M : ℝ}, 0 < R →
      ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable f → (∀ z, |f z| ≤ M) →
        Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          if ‖q.1 - q.2‖ ≤ R then
            Real.sqrt (expWeight x₀ R q.1 * expWeight x₀ R q.2) * (f q.1 - f q.2) ^ 2 *
              stableLikeJumpKernel β α ψ κ q.1 q.2
          else 0) (volume.prod volume) →
        let μ_f : ℝ := ∫ z : EuclideanSpace ℝ (Fin d), expWeight x₀ R z * f z
        ∫ z : EuclideanSpace ℝ (Fin d), expWeight x₀ R z * (f z - μ_f) ^ 2 ≤
          C_P * stableLikeScale β α R *
            ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
              (if ‖q.1 - q.2‖ ≤ R then
                Real.sqrt (expWeight x₀ R q.1 * expWeight x₀ R q.2) * (f q.1 - f q.2) ^ 2 *
                  stableLikeJumpKernel β α ψ κ q.1 q.2
              else 0) ∂(volume.prod volume) := by
  obtain ⟨c_J, hcJ, hJ_lo⟩ := exists_jumpKernel_lower_on_effectiveScale hadm
  have hd1 : 1 ≤ d := hadm.one_le_dim
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  let C_br : ℝ := 4 * Real.exp (Real.sqrt d) * (4 * Real.sqrt d) ^ d * c_J⁻¹
  have hCbr : 0 < C_br := by positivity
  let C_P : ℝ := (d : ℝ) * 136 * 16 * C_br
  have hCP : 0 < C_P := by positivity
  refine ⟨C_P, hCP, ?_⟩
  intro x₀ R M hR f hf_m hf_bd hf_int μ_f
  let R' : ℝ := if β = 0 then R else min R 1
  have hR' : 0 < R' := by
    dsimp only [R']
    split_ifs
    · exact hR
    · exact lt_min hR zero_lt_one
  have hR'_le : R' ≤ R := by
    dsimp only [R']
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  let h : ℝ := R' / 4
  have hh : 0 < h := by positivity
  have hhR : h ≤ R := by dsimp only [h]; linarith
  let g : (Fin d → ℝ) → ℝ := fun x ↦ f (x₀ + WithLp.toLp 2 x)
  have hg_m : Measurable g :=
    hf_m.comp (measurable_const.add (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable)
  have hg_bd : ∀ x, |g x| ≤ M := fun x ↦ hf_bd _
  have htrans : ∀ F : EuclideanSpace ℝ (Fin d) → ℝ,
      ∫ z : EuclideanSpace ℝ (Fin d), expWeight x₀ R z * F z =
        ∫ x : Fin d → ℝ, prodExpWeight d R x * F (x₀ + WithLp.toLp 2 x) := by
    intro F
    rw [← MeasureTheory.integral_add_left_eq_self (fun z ↦ expWeight x₀ R z * F z) x₀]
    rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
      (fun u ↦ expWeight x₀ R (x₀ + u) * F (x₀ + u))]
    congr 1; ext x
    have hw : expWeight x₀ R (x₀ + WithLp.toLp 2 x) = prodExpWeight d R x := by
      change (∏ i : Fin d, expWeight1D R ((x₀ + WithLp.toLp 2 x) i - x₀ i)) =
        ∏ i : Fin d, expWeight1D R (x i)
      exact Finset.prod_congr rfl fun i _ ↦ by simp [PiLp.add_apply]
    rw [hw]
  have hμ_eq : μ_f = ∫ x : Fin d → ℝ, prodExpWeight d R x * g x := htrans f
  have hlhs_eq : ∫ z : EuclideanSpace ℝ (Fin d), expWeight x₀ R z * (f z - μ_f) ^ 2 =
      ∫ x : Fin d → ℝ, prodExpWeight d R x * (g x - μ_f) ^ 2 :=
    htrans (fun z ↦ (f z - μ_f) ^ 2)
  have hshift_eq : ∀ (i : Fin d) (s : ℝ),
      ∫ x : Fin d → ℝ, prodExpWeight d R x * (g x - g (Function.update x i (x i + s))) ^ 2 =
      ∫ z : EuclideanSpace ℝ (Fin d), expWeight x₀ R z *
        (f z - f (z + s • EuclideanSpace.single i (1 : ℝ))) ^ 2 := by
    intro i s
    rw [htrans (fun z ↦ (f z - f (z + s • EuclideanSpace.single i (1 : ℝ))) ^ 2)]
    congr 1; ext x
    have hpt : x₀ + WithLp.toLp 2 (Function.update x i (x i + s)) =
        x₀ + WithLp.toLp 2 x + s • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases hji : j = i
      · subst hji; simp [Function.update_self, add_assoc]
      · simp [hji]
    dsimp only [g]; rw [hpt]
  let E_int : ℝ := ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
    (if ‖q.1 - q.2‖ ≤ R then
      Real.sqrt (expWeight x₀ R q.1 * expWeight x₀ R q.2) * (f q.1 - f q.2) ^ 2 *
        stableLikeJumpKernel β α ψ κ q.1 q.2
    else 0) ∂(volume.prod volume)
  have hE_nn : 0 ≤ E_int := integral_nonneg fun q ↦ by
    split_ifs
    · exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
        (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff _ _)
    · exact le_rfl
  have hcoord_shift : ∀ (i : Fin d) {s : ℝ}, |s| ≤ 2 * h →
      ∫ x : Fin d → ℝ, prodExpWeight d R x * (g x - g (Function.update x i (x i + s))) ^ 2 ≤
        C_br * R' ^ α * E_int := by
    intro i s hs
    rw [hshift_eq i s]
    have hnv : ‖s • EuclideanSpace.single i (1 : ℝ)‖ ≤ 2 * h := by
      rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]; exact hs
    exact shift_integral_le_nonlocal_energy hadm hcJ hJ_lo x₀ hR hnv hf_m hf_bd hf_int
  have hten := poincare_prodExpWeight d hR hh hhR hg_m hg_bd
  dsimp only at hten
  rw [← hμ_eq, ← hlhs_eq] at hten
  have hterm_le : ∀ i : Fin d,
      128 * (R / h) ^ 2 *
        (∫ x : Fin d → ℝ, prodExpWeight d R x * (g x - g (Function.update x i (x i - h))) ^ 2) +
      (4 * R / h) * (2 * h)⁻¹ *
        ∫ s in Ioo (-2 * h) (2 * h),
          ∫ x : Fin d → ℝ, prodExpWeight d R x * (g x - g (Function.update x i (x i + s))) ^ 2 ≤
      136 * (R / h) ^ 2 * (C_br * R' ^ α * E_int) := by
    intro i
    have h1 : ∫ x : Fin d → ℝ, prodExpWeight d R x *
        (g x - g (Function.update x i (x i - h))) ^ 2 ≤ C_br * R' ^ α * E_int := by
      simpa only [← sub_eq_add_neg] using
        hcoord_shift i (s := -h) (by rw [abs_neg, abs_of_pos hh]; linarith)
    have h2 : (2 * h)⁻¹ * ∫ s in Ioo (-2 * h) (2 * h),
        ∫ x : Fin d → ℝ, prodExpWeight d R x * (g x - g (Function.update x i (x i + s))) ^ 2 ≤
        2 * (C_br * R' ^ α * E_int) := by
      have hfin : volume (Ioo (-2 * h) (2 * h)) < ⊤ := by simp
      have hvol : volume.real (Ioo (-2 * h) (2 * h)) = 4 * h := by
        rw [Real.volume_real_Ioo_of_le (by linarith)]; ring
      have hint_s : IntegrableOn (fun s : ℝ ↦ ∫ x : Fin d → ℝ, prodExpWeight d R x *
          (g x - g (Function.update x i (x i + s))) ^ 2) (Ioo (-2 * h) (2 * h)) volume := by
        have hM : 0 ≤ M := le_trans (abs_nonneg (g 0)) (hg_bd 0)
        have hupd : Measurable (fun q : (Fin d → ℝ) × ℝ ↦
            Function.update q.1 i (q.1 i + q.2)) :=
          measurable_pi_iff.mpr fun l ↦ by
            by_cases hl : l = i
            · subst hl
              have heq : (fun q : (Fin d → ℝ) × ℝ ↦
                  Function.update q.1 l (q.1 l + q.2) l) = fun q ↦ q.1 l + q.2 :=
                funext fun q ↦ Function.update_self l (q.1 l + q.2) q.1
              rw [heq]
              exact ((measurable_pi_apply l).comp measurable_fst).add measurable_snd
            · have heq : (fun q : (Fin d → ℝ) × ℝ ↦
                  Function.update q.1 i (q.1 i + q.2) l) = fun q ↦ q.1 l :=
                funext fun q ↦ Function.update_of_ne hl (q.1 i + q.2) q.1
              rw [heq]
              exact (measurable_pi_apply l).comp measurable_fst
        have hsm : StronglyMeasurable (fun q : (Fin d → ℝ) × ℝ ↦ prodExpWeight d R q.1 *
            (g q.1 - g (Function.update q.1 i (q.1 i + q.2))) ^ 2) :=
          (((measurable_prodExpWeight d R).comp measurable_fst).mul
            (((hg_m.comp measurable_fst).sub (hg_m.comp hupd)).pow_const 2)).stronglyMeasurable
        refine (integrableOn_const hfin.ne (C := (2 * M) ^ 2)).mono'
          hsm.integral_prod_left'.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun x ↦
          mul_nonneg (prodExpWeight_nonneg d hR x) (sq_nonneg _))]
        calc ∫ x : Fin d → ℝ, prodExpWeight d R x *
                (g x - g (Function.update x i (x i + s))) ^ 2
            ≤ ∫ x : Fin d → ℝ, prodExpWeight d R x * (2 * M) ^ 2 := by
              refine integral_mono ?_ ((integrable_prodExpWeight d hR).mul_const _) fun x ↦
                mul_le_mul_of_nonneg_left ?_ (prodExpWeight_nonneg d hR x)
              · refine integrable_prodExpWeight_mul_bounded d hR (B := (2 * M) ^ 2)
                  ((hg_m.sub (hg_m.comp (hupd.comp
                    (measurable_id.prodMk measurable_const)))).pow_const 2) fun x ↦ ?_
                rw [abs_of_nonneg (sq_nonneg _)]
                have hab : |g x - g (Function.update x i (x i + s))| ≤ 2 * M :=
                  (abs_sub _ _).trans (by
                    linarith [hg_bd x, hg_bd (Function.update x i (x i + s))])
                simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
              · have hab : |g x - g (Function.update x i (x i + s))| ≤ 2 * M :=
                  (abs_sub _ _).trans (by
                    linarith [hg_bd x, hg_bd (Function.update x i (x i + s))])
                simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
          _ = (2 * M) ^ 2 := by rw [integral_mul_const, integral_prodExpWeight_eq_one d hR, one_mul]
      have hmono := setIntegral_mono_on hint_s (integrableOn_const hfin.ne) measurableSet_Ioo
        fun s hs ↦ hcoord_shift i (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)
      rw [setIntegral_const, smul_eq_mul, hvol] at hmono
      have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr (by positivity : 0 ≤ 2 * h))
      refine hmul.trans_eq ?_
      field_simp [hh.ne']; ring
    have hRh_ge1 : 1 ≤ R / h := (one_le_div hh).mpr hhR
    have hRh_le_sq : R / h ≤ (R / h) ^ 2 := by nlinarith
    have hC_nn : 0 ≤ C_br * R' ^ α * E_int := by positivity
    have hterm1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 128 * (R / h) ^ 2)
    have hterm2 : (4 * R / h) * (2 * h)⁻¹ * ∫ s in Ioo (-2 * h) (2 * h),
        ∫ x : Fin d → ℝ, prodExpWeight d R x * (g x - g (Function.update x i (x i + s))) ^ 2 ≤
        8 * (R / h) ^ 2 * (C_br * R' ^ α * E_int) := by
      rw [mul_assoc]
      calc (4 * R / h) * ((2 * h)⁻¹ * ∫ s in Ioo (-2 * h) (2 * h),
              ∫ x : Fin d → ℝ, prodExpWeight d R x * (g x - g (Function.update x i (x i + s))) ^ 2)
          ≤ (4 * R / h) * (2 * (C_br * R' ^ α * E_int)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 8 * (R / h) * (C_br * R' ^ α * E_int) := by ring
        _ ≤ 8 * (R / h) ^ 2 * (C_br * R' ^ α * E_int) := by
            exact mul_le_mul_of_nonneg_right (by linarith) hC_nn
    linarith
  have hscale : (R / h) ^ 2 * R' ^ α = 16 * stableLikeScale β α R := by
    by_cases hβ0 : β = 0
    · subst hβ0
      have hR'eq : R' = R := by simp [R']
      rw [stableLikeScale_zero_left, stableLikeAsymptoticScale_zero_of_pos α hR]
      dsimp only [h]; rw [hR'eq]
      field_simp [hR.ne']; ring
    · by_cases hR1 : R ≤ 1
      · have hR'eq : R' = R := by simp [R', hβ0, min_eq_left hR1]
        rw [stableLikeScale_of_mem_Ioc β α ⟨hR, hR1⟩]
        dsimp only [h]; rw [hR'eq]
        field_simp [hR.ne']; ring
      · push Not at hR1
        have hR'eq : R' = 1 := by simp [R', hβ0, min_eq_right hR1.le]
        rw [stableLikeScale_of_one_lt β α hR1,
          stableLikeAsymptoticScale_of_ne_zero_of_pos hβ0 α hR,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        dsimp only [h]; rw [hR'eq, Real.one_rpow, mul_one]; ring
  calc ∫ z : EuclideanSpace ℝ (Fin d), expWeight x₀ R z * (f z - μ_f) ^ 2
      ≤ ∑ _i : Fin d, 136 * (R / h) ^ 2 * (C_br * R' ^ α * E_int) :=
        hten.trans (Finset.sum_le_sum fun i _ ↦ hterm_le i)
    _ = (d : ℝ) * 136 * ((R / h) ^ 2 * R' ^ α) * C_br * E_int := by simp; ring
    _ = C_P * stableLikeScale β α R * E_int := by rw [hscale]; dsimp only [C_P]; ring

end WeightedNonlocalPoincare

end ProbabilityTheory
