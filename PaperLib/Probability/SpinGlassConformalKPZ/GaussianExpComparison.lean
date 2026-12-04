module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Smooth Exponential-Moment Slepian–Kahane Gaussian Comparison

Proves the non-asymptotic exponential-moment Gaussian comparison inequality for finite-index
linear Gaussian processes under equal variances and one-sided covariance dominance.

## Main declarations

- `ProbabilityTheory.integral_rpow_sum_exp_le_of_cov_le`: smooth `(∑_i exp(β X_i))^{c / β}`
  comparison via trigonometric Gaussian interpolation and coordinatewise Gaussian integration by
  parts (`0 < c ≤ β`).
- `ProbabilityTheory.integral_exp_mul_sup'_le_of_cov_le`: exponential-moment Slepian–Kahane
  inequality `∫ exp(c * sup'_i X_i) ≤ ∫ exp(c * sup'_i Y_i)` for `c > 0`, obtained in the
  `β → ∞` limit from `integral_rpow_sum_exp_le_of_cov_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators NNReal Topology

namespace ProbabilityTheory

section GaussianExpComparison

private lemma integrable_exp_abs_mul_gaussianReal'' (c : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (c * |z|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))).mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  dsimp only [Pi.add_apply]
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz]; linarith [Real.exp_pos (-c * z)]
  · rw [abs_of_neg hz, mul_neg, ← neg_mul]; linarith [Real.exp_pos (c * z)]

private lemma integral_eval_mul_eq_integral_deriv_pi_gaussianReal_of_integrable
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) {f g : (ι → ℝ) → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hxf : Integrable (fun x ↦ x a * f x) (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
    (hg_int : Integrable g (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
    (hderiv : ∀ x t, HasDerivAt (fun s ↦ f (Function.update x a s))
      (g (Function.update x a t)) t) :
    ∫ x, x a * f x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ x, g x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  set γ : Measure ℝ := gaussianReal 0 1
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ γ
  have hmp : MeasurePreserving (fun q : (ι → ℝ) × ℝ ↦ Function.update q.1 a q.2) (μ.prod γ) μ :=
    TauCeti.measurePreserving_update_prod_pi (fun _ : ι ↦ γ) a
  have hLHS_int : Integrable (fun q : (ι → ℝ) × ℝ ↦ q.2 * f (Function.update q.1 a q.2))
      (μ.prod γ) := by
    simpa [Function.comp_def, Function.update_self] using hmp.integrable_comp_of_integrable hxf
  have hRHS_int :
      Integrable (fun q : (ι → ℝ) × ℝ ↦ g (Function.update q.1 a q.2)) (μ.prod γ) :=
    hmp.integrable_comp_of_integrable hg_int
  have heqL : ∫ x, x a * f x ∂μ =
      ∫ q : (ι → ℝ) × ℝ, q.2 * f (Function.update q.1 a q.2) ∂(μ.prod γ) := by
    conv_lhs => rw [← hmp.map_eq]
    have hm : AEStronglyMeasurable (fun x : ι → ℝ ↦ x a * f x) (μ.prod γ |>.map fun q ↦
        Function.update q.1 a q.2) := by
      rw [hmp.map_eq]; exact ((continuous_apply a).mul hf_cont).aestronglyMeasurable
    rw [integral_map hmp.measurable.aemeasurable hm]
    simp only [Function.update_self]
  have heqR : ∫ x, g x ∂μ =
      ∫ q : (ι → ℝ) × ℝ, g (Function.update q.1 a q.2) ∂(μ.prod γ) := by
    conv_lhs => rw [← hmp.map_eq]
    have hm : AEStronglyMeasurable g ((μ.prod γ).map fun q ↦ Function.update q.1 a q.2) := by
      rw [hmp.map_eq]; exact hg_cont.aestronglyMeasurable
    rw [integral_map hmp.measurable.aemeasurable hm]
  rw [heqL, heqR, integral_prod _ hLHS_int, integral_prod _ hRHS_int]
  refine integral_congr_ae ?_
  filter_upwards [hLHS_int.prod_right_ae, hRHS_int.prod_right_ae] with x hx_xf hx_g
  have hder_eq : deriv (fun s : ℝ ↦ f (Function.update x a s)) =
      fun t ↦ g (Function.update x a t) := funext fun t ↦ (hderiv x t).deriv
  have hslice_g : Integrable (deriv (fun s : ℝ ↦ f (Function.update x a s))) γ := by rwa [hder_eq]
  rw [TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    (fun s ↦ f (Function.update x a s)) (fun t ↦ (hderiv x t).differentiableAt) hx_xf hslice_g,
    hder_eq]

private lemma integrable_pi_prod_exp_abs {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ ∏ a : ι, Real.exp (w a * |x a|))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  Integrable.fintype_prod fun a ↦ integrable_exp_abs_mul_gaussianReal'' (w a)

private lemma abs_eval_mul_sum_prod_exp_abs_le {I ι : Type*} [Fintype I] [Fintype ι]
    (w : I → ι → ℝ) (k : ℝ) (a : ι) (g : ι → ℝ) :
    |g a| * (∑ j : I, ∏ b : ι, Real.exp ((w j b + k) * |g b|)) ≤
      ∑ j : I, ∏ b : ι, Real.exp ((w j b + k + 1) * |g b|) := by
  classical
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← Finset.prod_erase_mul Finset.univ (fun b ↦ Real.exp ((w j b + k) * |g b|))
    (Finset.mem_univ a)]
  have h1 : |g a| * Real.exp ((w j a + k) * |g a|) ≤ Real.exp ((w j a + k + 1) * |g a|) := by
    calc |g a| * Real.exp ((w j a + k) * |g a|)
        ≤ Real.exp |g a| * Real.exp ((w j a + k) * |g a|) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp |g a|]) (Real.exp_pos _).le
      _ = Real.exp ((w j a + k + 1) * |g a|) := by rw [← Real.exp_add]; congr 1; ring
  have hprod : ∏ b ∈ Finset.univ.erase a, Real.exp ((w j b + k) * |g b|) ≤
      ∏ b ∈ Finset.univ.erase a, Real.exp ((w j b + k + 1) * |g b|) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun b _ ↦
      Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (g b)])
  calc |g a| * ((∏ b ∈ Finset.univ.erase a, Real.exp ((w j b + k) * |g b|)) *
          Real.exp ((w j a + k) * |g a|))
      = (∏ b ∈ Finset.univ.erase a, Real.exp ((w j b + k) * |g b|)) *
          (|g a| * Real.exp ((w j a + k) * |g a|)) := by ring
    _ ≤ (∏ b ∈ Finset.univ.erase a, Real.exp ((w j b + k + 1) * |g b|)) *
          Real.exp ((w j a + k + 1) * |g a|) :=
        mul_le_mul hprod h1 (by positivity) (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    _ = ∏ b : ι, Real.exp ((w j b + k + 1) * |g b|) :=
        Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ a)

private lemma sum_prod_exp_abs_mono {I ι : Type*} [Fintype I] [Fintype ι]
    (w : I → ι → ℝ) {k₁ k₂ : ℝ} (hk : k₁ ≤ k₂) (g : ι → ℝ) :
    (∑ j : I, ∏ b : ι, Real.exp ((w j b + k₁) * |g b|)) ≤
      ∑ j : I, ∏ b : ι, Real.exp ((w j b + k₂) * |g b|) :=
  Finset.sum_le_sum fun _ _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun b _ ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

private lemma linear_sum_abs_mul_sum_prod_le {I ι : Type*} [Fintype I] [Fintype ι]
    (C : I → ι → ℝ) (w : I → ι → ℝ) (k : ℝ) (i : I) (g : ι → ℝ) :
    |∑ a : ι, C i a * g a| * (∑ j : I, ∏ b : ι, Real.exp ((w j b + k) * |g b|)) ≤
      (∑ a : ι, |C i a|) * ∑ j : I, ∏ b : ι, Real.exp ((w j b + k + 1) * |g b|) := by
  have h1 : |∑ a : ι, C i a * g a| ≤ ∑ a : ι, |C i a| * |g a| :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
  refine (mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun _ _ ↦
    Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ ↦ by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
      (abs_eval_mul_sum_prod_exp_abs_le w k a g) (abs_nonneg _)

private noncomputable def rpowExpS {I : Type*} [Fintype I] (β : ℝ) (z : I → ℝ) : ℝ :=
  ∑ j : I, Real.exp (β * z j)

private noncomputable def rpowExpP {I : Type*} [Fintype I] (β c : ℝ) (z : I → ℝ) (i : I) : ℝ :=
  Real.exp (β * z i) * (rpowExpS β z) ^ (c / β - 1)

private noncomputable def rpowExpQ {I : Type*} [Fintype I] (β c : ℝ) (z : I → ℝ) (i k : I) : ℝ :=
  Real.exp (β * z i) * Real.exp (β * z k) * (rpowExpS β z) ^ (c / β - 2)

private lemma rpowExpS_pos {I : Type*} [Fintype I] [Nonempty I] (β : ℝ) (z : I → ℝ) :
    0 < rpowExpS β z := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

private lemma rpowExpP_bounds {I : Type*} [Fintype I] [Nonempty I] (β c : ℝ) (z : I → ℝ) (i : I) :
    0 ≤ rpowExpP β c z i ∧ rpowExpP β c z i ≤ (rpowExpS β z) ^ (c / β) := by
  have hS0 := rpowExpS_pos β z
  have hid : rpowExpS β z * (rpowExpS β z) ^ (c / β - 1) = (rpowExpS β z) ^ (c / β) := by
    conv_lhs => lhs; rw [← Real.rpow_one (rpowExpS β z)]
    rw [← Real.rpow_add hS0]; congr 1; ring
  have hle : Real.exp (β * z i) ≤ rpowExpS β z :=
    Finset.single_le_sum (f := fun j ↦ Real.exp (β * z j)) (fun _ _ ↦ (Real.exp_pos _).le)
      (Finset.mem_univ i)
  exact ⟨mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hS0.le _),
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hS0.le _)).trans_eq hid⟩

private lemma rpowExpQ_bounds {I : Type*} [Fintype I] [Nonempty I] (β c : ℝ) (z : I → ℝ)
    (i k : I) :
    0 ≤ rpowExpQ β c z i k ∧ rpowExpQ β c z i k ≤ (rpowExpS β z) ^ (c / β) := by
  have hS0 := rpowExpS_pos β z
  have hle (u : I) : Real.exp (β * z u) ≤ rpowExpS β z :=
    Finset.single_le_sum (f := fun j ↦ Real.exp (β * z j)) (fun _ _ ↦ (Real.exp_pos _).le)
      (Finset.mem_univ u)
  have hmul : Real.exp (β * z i) * Real.exp (β * z k) ≤ rpowExpS β z ^ 2 := by
    rw [sq]; exact mul_le_mul (hle i) (hle k) (Real.exp_pos _).le hS0.le
  have hid : rpowExpS β z ^ 2 * (rpowExpS β z) ^ (c / β - 2) = (rpowExpS β z) ^ (c / β) := by
    rw [← Real.rpow_natCast (rpowExpS β z) 2, ← Real.rpow_add hS0]; congr 1; norm_num
  exact ⟨mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (Real.rpow_nonneg hS0.le _),
    (mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hS0.le _)).trans_eq hid⟩

private lemma rpowExpS_rpow_le_comb {I : Type*} [Fintype I] [Nonempty I]
    {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) (z : I → ℝ) :
    (rpowExpS β z) ^ (c / β) ≤
      (Fintype.card I : ℝ) ^ (c / β) * Real.exp (c * Finset.univ.sup' Finset.univ_nonempty z) := by
  set M := Finset.univ.sup' Finset.univ_nonempty z
  have hS_le : rpowExpS β z ≤ (Fintype.card I : ℝ) * Real.exp (β * M) := by
    calc rpowExpS β z ≤ ∑ _ : I, Real.exp (β * M) := Finset.sum_le_sum fun j _ ↦
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (Finset.le_sup' z (Finset.mem_univ j)) hβ.le)
      _ = (Fintype.card I : ℝ) * Real.exp (β * M) := by simp
  have hpow := Real.rpow_le_rpow (rpowExpS_pos β z).le hS_le (div_nonneg hc.le hβ.le)
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul,
    show β * M * (c / β) = c * M by field_simp [hβ.ne']] at hpow
  exact hpow

private lemma exp_mul_linear_le_prod_exp {ι : Type*} [Fintype ι]
    (v : ι → ℝ) {c s : ℝ} (hc : 0 ≤ c) (hs : |s| ≤ 1) (g : ι → ℝ) :
    Real.exp (c * (s * ∑ a : ι, v a * g a)) ≤
      ∏ a : ι, Real.exp ((c * |v a| + 1) * |g a|) := by
  rw [show c * (s * ∑ a : ι, v a * g a) = ∑ a : ι, c * s * v a * g a by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun a _ ↦
    Real.exp_le_exp.mpr ?_
  have h1 : c * s * v a * g a ≤ c * |v a| * |g a| := calc
    c * s * v a * g a ≤ |c * s * v a * g a| := le_abs_self _
    _ = c * |s| * |v a| * |g a| := by rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc]
    _ ≤ c * 1 * |v a| * |g a| := by gcongr
    _ = c * |v a| * |g a| := by ring
  linarith [abs_nonneg (g a)]

private lemma rpowExp_slice_bound {I ι : Type*} [Fintype I] [Nonempty I] [Fintype ι]
    (C : I → ι → ℝ) (y : I → ℝ) {s c β : ℝ} (hc : 0 < c) (hβ : 0 < β) (hs : |s| ≤ 1)
    (g : ι → ℝ) :
    let Z : I → ℝ := fun j ↦ s * (∑ a : ι, C j a * g a) + y j
    (rpowExpS β Z) ^ (c / β) ≤ (Fintype.card I : ℝ) ^ (c / β) *
      Real.exp (c * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |y j|)) *
      ∑ j : I, ∏ a : ι, Real.exp ((c * |C j a| + 1) * |g a|) := by
  intro Z
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty Z
  refine (rpowExpS_rpow_le_comb hc hβ Z).trans ?_
  rw [hj₀, show Z j₀ = s * (∑ a, C j₀ a * g a) + y j₀ from rfl, mul_add, Real.exp_add]
  have hy0 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (Finset.le_sup' (fun j ↦ |y j|) (Finset.mem_univ j₀))) hc.le)
  have h1 := (mul_le_mul (exp_mul_linear_le_prod_exp (C j₀) hc.le hs g) hy0
    (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun j ↦ ∏ a : ι,
      Real.exp ((c * |C j a| + 1) * |g a|)) (fun _ _ ↦ Finset.prod_nonneg
      fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀)) (Real.exp_pos _).le)
  exact (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq (by ring)

private lemma rpowExp_slice_ibp {I ι : Type*} [Fintype I] [Nonempty I] [Fintype ι]
    (C : I → ι → ℝ) (y : I → ℝ) (s w c β : ℝ) (hc : 0 < c) (hβ : 0 < β) (hs : |s| ≤ 1) :
    let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    let Z : (ι → ℝ) → I → ℝ := fun g j ↦ s * (∑ a : ι, C j a * g a) + y j
    w * ∫ g, ∑ i : I, ∑ a : ι, C i a * (g a * rpowExpP β c (Z g) i) ∂μ =
      ∫ g, w * s * (β * ∑ i : I, rpowExpP β c (Z g) i * (∑ a : ι, C i a ^ 2) -
        (β - c) * ∑ i : I, ∑ k : I, rpowExpQ β c (Z g) i k * (∑ a : ι, C i a * C k a)) ∂μ := by
  classical
  intro μ Z
  set K := (Fintype.card I : ℝ) ^ (c / β) *
    Real.exp (c * Finset.univ.sup' Finset.univ_nonempty fun j ↦ |y j|)
  let E₂ : (ι → ℝ) → ℝ := fun g ↦ ∑ j : I, ∏ a : ι, Real.exp ((c * |C j a| + 2) * |g a|)
  have hE₂ : Integrable E₂ μ :=
    integrable_finsetSum Finset.univ fun _ _ ↦ integrable_pi_prod_exp_abs _
  have hΨ₂ (g : ι → ℝ) : (rpowExpS β (Z g)) ^ (c / β) ≤ K * E₂ g :=
    (rpowExp_slice_bound C y hc hβ hs g).trans (mul_le_mul_of_nonneg_left
      (sum_prod_exp_abs_mono _ (by norm_num) g) (by positivity))
  have hZ_cont (j : I) : Continuous (fun g ↦ Z g j) := by dsimp [Z]; fun_prop
  have hS_cont : Continuous (fun g ↦ rpowExpS β (Z g)) :=
    continuous_finsetSum _ fun j _ ↦ Real.continuous_exp.comp (continuous_const.mul (hZ_cont j))
  have hP_cont (i : I) : Continuous (fun g ↦ rpowExpP β c (Z g) i) :=
    (Real.continuous_exp.comp (continuous_const.mul (hZ_cont i))).mul
      (hS_cont.rpow_const fun _ ↦ Or.inl (rpowExpS_pos _ _).ne')
  have hQ_cont (i k : I) : Continuous (fun g ↦ rpowExpQ β c (Z g) i k) :=
    ((Real.continuous_exp.comp (continuous_const.mul (hZ_cont i))).mul
      (Real.continuous_exp.comp (continuous_const.mul (hZ_cont k)))).mul
      (hS_cont.rpow_const fun _ ↦ Or.inl (rpowExpS_pos _ _).ne')
  have hP_int (i : I) : Integrable (fun g ↦ rpowExpP β c (Z g) i) μ :=
    (hE₂.const_mul K).mono' (hP_cont i).aestronglyMeasurable (ae_of_all _ fun g ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (rpowExpP_bounds β c (Z g) i).1]
      exact (rpowExpP_bounds β c (Z g) i).2.trans (hΨ₂ g))
  have hQ_int (i k : I) : Integrable (fun g ↦ rpowExpQ β c (Z g) i k) μ :=
    (hE₂.const_mul K).mono' (hQ_cont i k).aestronglyMeasurable (ae_of_all _ fun g ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (rpowExpQ_bounds β c (Z g) i k).1]
      exact (rpowExpQ_bounds β c (Z g) i k).2.trans (hΨ₂ g))
  have hgaP_int (i : I) (a : ι) : Integrable (fun g ↦ g a * rpowExpP β c (Z g) i) μ :=
    (hE₂.const_mul K).mono' ((continuous_apply a).mul (hP_cont i)).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rpowExpP_bounds β c (Z g) i).1]
        have h1 := mul_le_mul_of_nonneg_left ((rpowExpP_bounds β c (Z g) i).2.trans
          (rpowExp_slice_bound C y hc hβ hs g)) (abs_nonneg (g a))
        rw [← mul_assoc, mul_comm |g a| K, mul_assoc] at h1
        have h2 : |g a| * (∑ j : I, ∏ b : ι, Real.exp ((c * |C j b| + 1) * |g b|)) ≤ E₂ g := by
          refine (abs_eval_mul_sum_prod_exp_abs_le (fun j b ↦ c * |C j b|) 1 a g).trans_eq ?_
          exact Finset.sum_congr rfl fun j _ ↦ Finset.prod_congr rfl fun b _ ↦ by
            rw [show c * |C j b| + 1 + 1 = c * |C j b| + 2 by ring]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
  have hIBP (i : I) (a : ι) : ∫ g, g a * rpowExpP β c (Z g) i ∂μ =
      ∫ g, ((s * β * C i a) * rpowExpP β c (Z g) i -
        (β - c) * ∑ k : I, rpowExpQ β c (Z g) i k * (s * C k a)) ∂μ := by
    refine integral_eval_mul_eq_integral_deriv_pi_gaussianReal_of_integrable a (hP_cont i)
      ((continuous_const.mul (hP_cont i)).sub (continuous_const.mul
        (continuous_finsetSum _ fun k _ ↦ (hQ_cont i k).mul continuous_const)))
      (hgaP_int i a) (((hP_int i).const_mul _).sub ((integrable_finsetSum Finset.univ fun k _ ↦
        (hQ_int i k).mul_const _).const_mul _)) fun g t ↦ ?_
    have hZ_der (j : I) : HasDerivAt (fun u ↦ Z (Function.update g a u) j) (s * C j a) t := by
      have hdec (u : ℝ) : ∑ a' : ι, C j a' * Function.update g a u a' =
          C j a * u + ∑ a' ∈ Finset.univ.erase a, C j a' * g a' := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
        exact congrArg _ (Finset.sum_congr rfl fun a' ha' ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase ha')])
      have hsum : HasDerivAt (fun u ↦ ∑ a' : ι, C j a' * Function.update g a u a') (C j a) t := by
        simp_rw [hdec]
        simpa using ((hasDerivAt_id t).const_mul (C j a)).add_const
          (∑ a' ∈ Finset.univ.erase a, C j a' * g a')
      exact (hsum.const_mul s).add_const (y j)
    have hS_der : HasDerivAt (fun u ↦ rpowExpS β (Z (Function.update g a u)))
        (∑ k : I, Real.exp (β * Z (Function.update g a t) k) * (β * (s * C k a))) t :=
      HasDerivAt.fun_sum fun k _ ↦ (Real.hasDerivAt_exp _).comp t ((hZ_der k).const_mul β)
    have hd := ((Real.hasDerivAt_exp _).comp t ((hZ_der i).const_mul β)).mul
      (hS_der.rpow_const (p := c / β - 1) (Or.inl (rpowExpS_pos _ _).ne'))
    refine hd.congr_deriv ?_
    dsimp only [rpowExpP, rpowExpQ]
    have hcoef : (c / β - 1) * β = -(β - c) := by field_simp [hβ.ne']; ring
    rw [show c / β - 1 - 1 = c / β - 2 by ring]
    dsimp only [Function.comp_def]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    have h2 : ∑ k : I, Real.exp (β * Z (Function.update g a t) i) *
          (Real.exp (β * Z (Function.update g a t) k) * (β * (s * C k a)) * (c / β - 1) *
            rpowExpS β (Z (Function.update g a t)) ^ (c / β - 2)) =
        - ∑ k : I, (β - c) * (Real.exp (β * Z (Function.update g a t) i) *
          Real.exp (β * Z (Function.update g a t) k) *
          rpowExpS β (Z (Function.update g a t)) ^ (c / β - 2) * (s * C k a)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc _ = ((c / β - 1) * β) * (Real.exp (β * Z (Function.update g a t) i) *
              Real.exp (β * Z (Function.update g a t) k) *
              rpowExpS β (Z (Function.update g a t)) ^ (c / β - 2) * (s * C k a)) := by ring
        _ = _ := by rw [hcoef]; ring
    rw [h2]; ring
  have hsum_i_int (i : I) (a : ι) : Integrable (fun g ↦ C i a * ((s * β * C i a) *
      rpowExpP β c (Z g) i - (β - c) * ∑ k : I, rpowExpQ β c (Z g) i k * (s * C k a))) μ :=
    (((hP_int i).const_mul _).sub ((integrable_finsetSum Finset.univ fun k _ ↦
      (hQ_int i k).mul_const _).const_mul _)).const_mul _
  have houter_int (i : I) : Integrable (fun g ↦ w * s * (β * rpowExpP β c (Z g) i *
      (∑ a : ι, C i a ^ 2) - (β - c) * ∑ k : I, rpowExpQ β c (Z g) i k *
      (∑ a : ι, C i a * C k a))) μ :=
    ((((hP_int i).const_mul β).mul_const _).sub ((integrable_finsetSum Finset.univ fun k _ ↦
      (hQ_int i k).mul_const _).const_mul _)).const_mul _
  rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦ (hgaP_int i a).const_mul _,
    Finset.mul_sum]
  have hsum_i : ∑ i : I, w * ∫ g, ∑ a : ι, C i a * (g a * rpowExpP β c (Z g) i) ∂μ =
      ∑ i : I, ∫ g, w * s * (β * rpowExpP β c (Z g) i * (∑ a : ι, C i a ^ 2) -
        (β - c) * ∑ k : I, rpowExpQ β c (Z g) i k * (∑ a : ι, C i a * C k a)) ∂μ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun a _ ↦ (hgaP_int i a).const_mul (C i a)]
    have hsum_a : ∑ a : ι, ∫ g, C i a * (g a * rpowExpP β c (Z g) i) ∂μ =
        ∑ a : ι, ∫ g, C i a * ((s * β * C i a) * rpowExpP β c (Z g) i -
          (β - c) * ∑ k : I, rpowExpQ β c (Z g) i k * (s * C k a)) ∂μ :=
      Finset.sum_congr rfl fun a _ ↦ by rw [integral_const_mul, hIBP i a, ← integral_const_mul]
    rw [hsum_a, ← integral_finsetSum Finset.univ (fun a _ ↦ hsum_i_int i a), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    dsimp only; simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ a : ι, C i a * (s * β * C i a * rpowExpP β c (Z g) i) =
        s * (β * rpowExpP β c (Z g) i * ∑ a : ι, C i a ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : ∑ a : ι, C i a * ((β - c) * ∑ k : I, rpowExpQ β c (Z g) i k * (s * C k a)) =
        s * ((β - c) * ∑ k : I, rpowExpQ β c (Z g) i k * ∑ a : ι, C i a * C k a) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, h2]; ring
  rw [hsum_i, ← integral_finsetSum Finset.univ fun i _ ↦ houter_int i]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  dsimp only
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hβ_pull : ∑ x : I, β * rpowExpP β c (Z g) x * ∑ a : ι, C x a ^ 2 =
      β * ∑ x : I, rpowExpP β c (Z g) x * ∑ a : ι, C x a ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hβ_pull]

/-- Smooth `(∑_i exp(β X_i))^{c / β}` Gaussian comparison inequality for `0 < c ≤ β`. -/
theorem integral_rpow_sum_exp_le_of_cov_le
    {I ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hdiag : ∀ i : I, ∑ b : ι₂, B i b ^ 2 = ∑ a : ι₁, A i a ^ 2)
    (hcov : ∀ i j : I, ∑ b : ι₂, B i b * B j b ≤ ∑ a : ι₁, A i a * A j a)
    {c β : ℝ} (hc : 0 < c) (hβ : c ≤ β) :
    ∫ g, (∑ i : I, Real.exp (β * ∑ a : ι₁, A i a * g a)) ^ (c / β)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ h, (∑ i : I, Real.exp (β * ∑ b : ι₂, B i b * h b)) ^ (c / β)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  classical
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  have hβ_pos : 0 < β := lt_of_lt_of_le hc hβ
  let X : I → (ι₁ → ℝ) → ℝ := fun i g ↦ ∑ a : ι₁, A i a * g a
  let Y : I → (ι₂ → ℝ) → ℝ := fun i h ↦ ∑ b : ι₂, B i b * h b
  let Z : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → I → ℝ :=
    fun θ p i ↦ Real.cos θ * X i p.1 + Real.sin θ * Y i p.2
  let φ : ℝ → ℝ := fun θ ↦ ∫ p, (rpowExpS β (Z θ p)) ^ (c / β) ∂(μ₁.prod μ₂)
  let E₁₁ : (ι₁ → ℝ) → ℝ := fun g ↦ ∑ j : I, ∏ a : ι₁, Real.exp ((c * |A j a| + 1) * |g a|)
  let E₁₂ : (ι₁ → ℝ) → ℝ := fun g ↦ ∑ j : I, ∏ a : ι₁, Real.exp ((c * |A j a| + 2) * |g a|)
  let E₂₁ : (ι₂ → ℝ) → ℝ := fun h ↦ ∑ j : I, ∏ b : ι₂, Real.exp ((c * |B j b| + 1) * |h b|)
  let E₂₂ : (ι₂ → ℝ) → ℝ := fun h ↦ ∑ j : I, ∏ b : ι₂, Real.exp ((c * |B j b| + 2) * |h b|)
  have hE₁₂_mul (a : ι₁) (g : ι₁ → ℝ) : |g a| * E₁₁ g ≤ E₁₂ g :=
    (abs_eval_mul_sum_prod_exp_abs_le (fun j a' ↦ c * |A j a'|) 1 a g).trans_eq
      (Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by
        rw [show c * |A _ _| + 1 + 1 = c * |A _ _| + 2 by ring])
  have hE₂₂_mul (b : ι₂) (h : ι₂ → ℝ) : |h b| * E₂₁ h ≤ E₂₂ h :=
    (abs_eval_mul_sum_prod_exp_abs_le (fun j b' ↦ c * |B j b'|) 1 b h).trans_eq
      (Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by
        rw [show c * |B _ _| + 1 + 1 = c * |B _ _| + 2 by ring])
  have hE_base_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ E₁₂ p.1 * E₂₂ p.2) (μ₁.prod μ₂) :=
    (integrable_finsetSum Finset.univ fun _ _ ↦ integrable_pi_prod_exp_abs _).mul_prod
      (integrable_finsetSum Finset.univ fun _ _ ↦ integrable_pi_prod_exp_abs _)
  have hΨ_le (θ : ℝ) (p : (ι₁ → ℝ) × (ι₂ → ℝ)) :
      (rpowExpS β (Z θ p)) ^ (c / β) ≤ (Fintype.card I : ℝ) ^ (c / β) * (E₁₁ p.1 * E₂₁ p.2) := by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Z θ p)
    refine (rpowExpS_rpow_le_comb hc hβ_pos (Z θ p)).trans ?_
    rw [hj₀, show Z θ p j₀ = Real.cos θ * X j₀ p.1 + Real.sin θ * Y j₀ p.2 from rfl,
      mul_add, Real.exp_add]
    have hX := (exp_mul_linear_le_prod_exp (A j₀) hc.le (Real.abs_cos_le_one θ) p.1).trans
      (Finset.single_le_sum (f := fun j ↦ ∏ a : ι₁, Real.exp ((c * |A j a| + 1) * |p.1 a|))
        (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀))
    have hY := (exp_mul_linear_le_prod_exp (B j₀) hc.le (Real.abs_sin_le_one θ) p.2).trans
      (Finset.single_le_sum (f := fun j ↦ ∏ b : ι₂, Real.exp ((c * |B j b| + 1) * |p.2 b|))
        (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀))
    exact mul_le_mul_of_nonneg_left (mul_le_mul hX hY (Real.exp_pos _).le
      (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hΨ_le₂ (θ : ℝ) (p : (ι₁ → ℝ) × (ι₂ → ℝ)) :
      (rpowExpS β (Z θ p)) ^ (c / β) ≤ (Fintype.card I : ℝ) ^ (c / β) * (E₁₂ p.1 * E₂₂ p.2) :=
    (hΨ_le θ p).trans (mul_le_mul_of_nonneg_left (mul_le_mul
      (sum_prod_exp_abs_mono _ (by norm_num) p.1) (sum_prod_exp_abs_mono _ (by norm_num) p.2)
      (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hZ_cont (θ : ℝ) (i : I) : Continuous (fun p ↦ Z θ p i) := by dsimp [Z, X, Y]; fun_prop
  have hS_cont (θ : ℝ) : Continuous (fun p ↦ rpowExpS β (Z θ p)) :=
    continuous_finsetSum _ fun i _ ↦ Real.continuous_exp.comp (continuous_const.mul (hZ_cont θ i))
  have hΨ_cont (θ : ℝ) : Continuous (fun p ↦ (rpowExpS β (Z θ p)) ^ (c / β)) :=
    (hS_cont θ).rpow_const fun p ↦ Or.inl (rpowExpS_pos _ _).ne'
  have hP_cont (θ : ℝ) (i : I) : Continuous (fun p ↦ rpowExpP β c (Z θ p) i) :=
    (Real.continuous_exp.comp (continuous_const.mul (hZ_cont θ i))).mul
      ((hS_cont θ).rpow_const fun p ↦ Or.inl (rpowExpS_pos _ _).ne')
  have hΨ_int (θ : ℝ) : Integrable (fun p ↦ (rpowExpS β (Z θ p)) ^ (c / β)) (μ₁.prod μ₂) :=
    (hE_base_int.const_mul _).mono' (hΨ_cont θ).aestronglyMeasurable (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (rpowExpS_pos _ _) _)]
      exact hΨ_le₂ θ p)
  have hP_int (θ : ℝ) (i : I) : Integrable (fun p ↦ rpowExpP β c (Z θ p) i) (μ₁.prod μ₂) :=
    (hE_base_int.const_mul _).mono' (hP_cont θ i).aestronglyMeasurable (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (rpowExpP_bounds β c (Z θ p) i).1]
      exact (rpowExpP_bounds β c (Z θ p) i).2.trans (hΨ_le₂ θ p))
  have hQ_int (θ : ℝ) (i k : I) : Integrable (fun p ↦ rpowExpQ β c (Z θ p) i k) (μ₁.prod μ₂) :=
    (hE_base_int.const_mul _).mono'
      (((Real.continuous_exp.comp (continuous_const.mul (hZ_cont θ i))).mul
        (Real.continuous_exp.comp (continuous_const.mul (hZ_cont θ k)))).mul
        ((hS_cont θ).rpow_const fun p ↦ Or.inl (rpowExpS_pos _ _).ne')).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (rpowExpQ_bounds β c (Z θ p) i k).1]
        exact (rpowExpQ_bounds β c (Z θ p) i k).2.trans (hΨ_le₂ θ p))
  let F' : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun θ p ↦
    ∑ i : I, c * rpowExpP β c (Z θ p) i * (-Real.sin θ * X i p.1 + Real.cos θ * Y i p.2)
  let K_dom : ℝ := c * (Fintype.card I : ℝ) * (Fintype.card I : ℝ) ^ (c / β) *
    ((∑ i : I, ∑ a : ι₁, |A i a|) + (∑ i : I, ∑ b : ι₂, |B i b|))
  have hderiv_φ (θ : ℝ) : HasDerivAt φ (∫ p, F' θ p ∂(μ₁.prod μ₂)) θ := by
    have hF'_cont : Continuous (F' θ) := continuous_finsetSum _ fun i _ ↦
      (continuous_const.mul (hP_cont θ i)).mul (by dsimp [X, Y]; fun_prop)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun t ↦ (hΨ_cont t).aestronglyMeasurable)
      (hΨ_int θ) hF'_cont.aestronglyMeasurable (ae_of_all _ fun p t _ ↦ ?_)
      (hE_base_int.const_mul K_dom) (ae_of_all _ fun p t _ ↦ ?_)).2
    · rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm (i : I) : |c * rpowExpP β c (Z t p) i * (-Real.sin t * X i p.1 +
          Real.cos t * Y i p.2)| ≤ c * (Fintype.card I : ℝ) ^ (c / β) *
            ((∑ i' : I, ∑ a : ι₁, |A i' a|) + (∑ i' : I, ∑ b : ι₂, |B i' b|)) *
            (E₁₂ p.1 * E₂₂ p.2) := by
        rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg (rpowExpP_bounds β c (Z t p) i).1]
        have htri : |-Real.sin t * X i p.1 + Real.cos t * Y i p.2| ≤ |X i p.1| + |Y i p.2| := by
          calc |-Real.sin t * X i p.1 + Real.cos t * Y i p.2|
              ≤ |Real.sin t| * |X i p.1| + |Real.cos t| * |Y i p.2| := by
                simpa [abs_mul, abs_neg] using
                  abs_add_le (-Real.sin t * X i p.1) (Real.cos t * Y i p.2)
            _ ≤ 1 * |X i p.1| + 1 * |Y i p.2| := by
                gcongr
                · exact Real.abs_sin_le_one t
                · exact Real.abs_cos_le_one t
            _ = |X i p.1| + |Y i p.2| := by ring
        have hX_bnd : |X i p.1| * E₁₁ p.1 ≤ (∑ a : ι₁, |A i a|) * E₁₂ p.1 :=
          (linear_sum_abs_mul_sum_prod_le A (fun j a ↦ c * |A j a|) 1 i p.1).trans_eq
            (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by
              rw [show c * |A _ _| + 1 + 1 = c * |A _ _| + 2 by ring]))
        have hY_bnd : |Y i p.2| * E₂₁ p.2 ≤ (∑ b : ι₂, |B i b|) * E₂₂ p.2 :=
          (linear_sum_abs_mul_sum_prod_le B (fun j b ↦ c * |B j b|) 1 i p.2).trans_eq
            (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by
              rw [show c * |B _ _| + 1 + 1 = c * |B _ _| + 2 by ring]))
        have h1 : rpowExpP β c (Z t p) i * (|X i p.1| + |Y i p.2|) ≤
            (Fintype.card I : ℝ) ^ (c / β) * ((∑ a : ι₁, |A i a|) + (∑ b : ι₂, |B i b|)) *
              (E₁₂ p.1 * E₂₂ p.2) := by
          calc rpowExpP β c (Z t p) i * (|X i p.1| + |Y i p.2|)
              ≤ (Fintype.card I : ℝ) ^ (c / β) * (E₁₁ p.1 * E₂₁ p.2) * (|X i p.1| + |Y i p.2|) :=
                mul_le_mul_of_nonneg_right ((rpowExpP_bounds β c (Z t p) i).2.trans (hΨ_le t p))
                  (by positivity)
            _ = (Fintype.card I : ℝ) ^ (c / β) * ((|X i p.1| * E₁₁ p.1) * E₂₁ p.2 +
                  E₁₁ p.1 * (|Y i p.2| * E₂₁ p.2)) := by ring
            _ ≤ (Fintype.card I : ℝ) ^ (c / β) * (((∑ a : ι₁, |A i a|) * E₁₂ p.1) * E₂₂ p.2 +
                  E₁₂ p.1 * ((∑ b : ι₂, |B i b|) * E₂₂ p.2)) := by
                gcongr
                · exact sum_prod_exp_abs_mono _ (by norm_num) p.2
                · exact sum_prod_exp_abs_mono _ (by norm_num) p.1
            _ = _ := by ring
        have hsum_A : ∑ a : ι₁, |A i a| ≤ ∑ i' : I, ∑ a : ι₁, |A i' a| :=
          Finset.single_le_sum (f := fun i' : I ↦ ∑ a : ι₁, |A i' a|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
        have hsum_B : ∑ b : ι₂, |B i b| ≤ ∑ i' : I, ∑ b : ι₂, |B i' b| :=
          Finset.single_le_sum (f := fun i' : I ↦ ∑ b : ι₂, |B i' b|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
        have hE_nn : 0 ≤ E₁₂ p.1 * E₂₂ p.2 := mul_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
          (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
        calc c * rpowExpP β c (Z t p) i * |-Real.sin t * X i p.1 + Real.cos t * Y i p.2|
            ≤ c * rpowExpP β c (Z t p) i * (|X i p.1| + |Y i p.2|) :=
              mul_le_mul_of_nonneg_left htri (mul_nonneg hc.le (rpowExpP_bounds β c (Z t p) i).1)
          _ = c * (rpowExpP β c (Z t p) i * (|X i p.1| + |Y i p.2|)) := by ring
          _ ≤ c * ((Fintype.card I : ℝ) ^ (c / β) * ((∑ a : ι₁, |A i a|) + (∑ b : ι₂, |B i b|)) *
                (E₁₂ p.1 * E₂₂ p.2)) := mul_le_mul_of_nonneg_left h1 hc.le
          _ ≤ c * ((Fintype.card I : ℝ) ^ (c / β) *
                ((∑ i' : I, ∑ a : ι₁, |A i' a|) + (∑ i' : I, ∑ b : ι₂, |B i' b|)) *
                (E₁₂ p.1 * E₂₂ p.2)) := by gcongr
          _ = _ := by ring
      exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp [K_dom]; ring)
    · have hS_der : HasDerivAt (fun r ↦ rpowExpS β (Z r p))
          (∑ i : I, Real.exp (β * Z t p i) *
            (β * (-Real.sin t * X i p.1 + Real.cos t * Y i p.2))) t :=
        HasDerivAt.fun_sum fun i _ ↦ (Real.hasDerivAt_exp _).comp t
          ((((Real.hasDerivAt_cos t).mul_const (X i p.1)).add
            ((Real.hasDerivAt_sin t).mul_const (Y i p.2))).const_mul β)
      refine (hS_der.rpow_const (Or.inl (rpowExpS_pos _ _).ne')).congr_deriv ?_
      dsimp only [F', rpowExpP]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcβ : (c / β) * β = c := by field_simp [hβ_pos.ne']
      calc Real.exp (β * Z t p i) * (β * (-Real.sin t * X i p.1 + Real.cos t * Y i p.2)) *
            (c / β) * rpowExpS β (Z t p) ^ (c / β - 1)
          = ((c / β) * β) * (Real.exp (β * Z t p i) * rpowExpS β (Z t p) ^ (c / β - 1)) *
              (-Real.sin t * X i p.1 + Real.cos t * Y i p.2) := by ring
        _ = _ := by rw [hcβ]
  have hderiv_nonneg (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) : 0 ≤ deriv φ θ := by
    rw [(hderiv_φ θ).deriv]
    have hX_sum_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        ∑ i : I, ∑ a : ι₁, A i a * (p.1 a * rpowExpP β c (Z θ p) i)) (μ₁.prod μ₂) :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun a _ ↦
        (hE_base_int.const_mul (|A i a| * (Fintype.card I : ℝ) ^ (c / β))).mono'
          ((continuous_const.mul ((continuous_apply a |>.comp continuous_fst).mul
            (hP_cont θ i))).aestronglyMeasurable) (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (rpowExpP_bounds β c (Z θ p) i).1]
          have h1 := mul_le_mul_of_nonneg_left ((rpowExpP_bounds β c (Z θ p) i).2.trans
            (hΨ_le θ p)) (abs_nonneg (p.1 a))
          have h2 : |p.1 a| * ((Fintype.card I : ℝ) ^ (c / β) * (E₁₁ p.1 * E₂₁ p.2)) ≤
              (Fintype.card I : ℝ) ^ (c / β) * (E₁₂ p.1 * E₂₂ p.2) := by
            calc |p.1 a| * ((Fintype.card I : ℝ) ^ (c / β) * (E₁₁ p.1 * E₂₁ p.2))
                = (Fintype.card I : ℝ) ^ (c / β) * ((|p.1 a| * E₁₁ p.1) * E₂₁ p.2) := by ring
              _ ≤ (Fintype.card I : ℝ) ^ (c / β) * (E₁₂ p.1 * E₂₂ p.2) := by
                  gcongr
                  · exact hE₁₂_mul a p.1
                  · exact sum_prod_exp_abs_mono _ (by norm_num) p.2
          exact (mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)).trans_eq (by ring))
    have hY_sum_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        ∑ i : I, ∑ b : ι₂, B i b * (p.2 b * rpowExpP β c (Z θ p) i)) (μ₁.prod μ₂) :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
        (hE_base_int.const_mul (|B i b| * (Fintype.card I : ℝ) ^ (c / β))).mono'
          ((continuous_const.mul ((continuous_apply b |>.comp continuous_snd).mul
            (hP_cont θ i))).aestronglyMeasurable) (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (rpowExpP_bounds β c (Z θ p) i).1]
          have h1 := mul_le_mul_of_nonneg_left ((rpowExpP_bounds β c (Z θ p) i).2.trans
            (hΨ_le θ p)) (abs_nonneg (p.2 b))
          have h2 : |p.2 b| * ((Fintype.card I : ℝ) ^ (c / β) * (E₁₁ p.1 * E₂₁ p.2)) ≤
              (Fintype.card I : ℝ) ^ (c / β) * (E₁₂ p.1 * E₂₂ p.2) := by
            calc |p.2 b| * ((Fintype.card I : ℝ) ^ (c / β) * (E₁₁ p.1 * E₂₁ p.2))
                = (Fintype.card I : ℝ) ^ (c / β) * (E₁₁ p.1 * (|p.2 b| * E₂₁ p.2)) := by ring
              _ ≤ (Fintype.card I : ℝ) ^ (c / β) * (E₁₂ p.1 * E₂₂ p.2) := by
                  gcongr
                  · exact sum_prod_exp_abs_mono _ (by norm_num) p.1
                  · exact hE₂₂_mul b p.2
          exact (mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)).trans_eq (by ring))
    have hsub_int (d₁ : I → ℝ) (d₂ : I → I → ℝ) :
        Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
          Real.cos θ * Real.sin θ * (β * ∑ i : I, rpowExpP β c (Z θ p) i * d₁ i -
            (β - c) * ∑ i : I, ∑ k : I, rpowExpQ β c (Z θ p) i k * d₂ i k)) (μ₁.prod μ₂) :=
      (((integrable_finsetSum Finset.univ fun i _ ↦ (hP_int θ i).mul_const (d₁ i)).const_mul β).sub
        ((integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
          (hQ_int θ i k).mul_const (d₂ i k)).const_mul (β - c))).const_mul _
    have hY_part : Real.cos θ * ∫ p, ∑ i : I, ∑ b : ι₂, B i b * (p.2 b * rpowExpP β c (Z θ p) i)
          ∂(μ₁.prod μ₂) =
        ∫ p, Real.cos θ * Real.sin θ *
          (β * ∑ i : I, rpowExpP β c (Z θ p) i * (∑ b : ι₂, B i b ^ 2) -
            (β - c) * ∑ i : I, ∑ k : I, rpowExpQ β c (Z θ p) i k * (∑ b : ι₂, B i b * B k b))
          ∂(μ₁.prod μ₂) := by
      rw [integral_prod _ hY_sum_int, ← integral_const_mul, integral_prod _ (hsub_int _ _)]
      refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only
      have hZ_eq (h : ι₂ → ℝ) : (fun j ↦ Real.sin θ * (∑ b : ι₂, B j b * h b) +
          Real.cos θ * X j g) = Z θ (g, h) := by funext j; simp [Z, Y, add_comm]
      simpa [hZ_eq] using rpowExp_slice_ibp B (fun j ↦ Real.cos θ * X j g) (Real.sin θ)
        (Real.cos θ) c β hc hβ_pos (Real.abs_sin_le_one θ)
    have hX_part : Real.sin θ * ∫ p, ∑ i : I, ∑ a : ι₁, A i a * (p.1 a * rpowExpP β c (Z θ p) i)
          ∂(μ₁.prod μ₂) =
        ∫ p, Real.cos θ * Real.sin θ *
          (β * ∑ i : I, rpowExpP β c (Z θ p) i * (∑ a : ι₁, A i a ^ 2) -
            (β - c) * ∑ i : I, ∑ k : I, rpowExpQ β c (Z θ p) i k * (∑ a : ι₁, A i a * A k a))
          ∂(μ₁.prod μ₂) := by
      rw [integral_prod_symm _ hX_sum_int, ← integral_const_mul,
        integral_prod_symm _ (hsub_int _ _)]
      refine integral_congr_ae (ae_of_all _ fun h ↦ ?_); dsimp only
      have hZ_eq (g : ι₁ → ℝ) : (fun j ↦ Real.cos θ * (∑ a : ι₁, A j a * g a) +
          Real.sin θ * Y j h) = Z θ (g, h) := rfl
      simpa [hZ_eq, mul_comm (Real.sin θ) (Real.cos θ)] using rpowExp_slice_ibp A
        (fun j ↦ Real.sin θ * Y j h) (Real.cos θ) (Real.sin θ) c β hc hβ_pos
        (Real.abs_cos_le_one θ)
    have hF'_eq (p : (ι₁ → ℝ) × (ι₂ → ℝ)) : F' θ p =
        c * (Real.cos θ * ∑ i : I, ∑ b : ι₂, B i b * (p.2 b * rpowExpP β c (Z θ p) i) -
          Real.sin θ * ∑ i : I, ∑ a : ι₁, A i a * (p.1 a * rpowExpP β c (Z θ p) i)) := by
      dsimp only [F', X, Y]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show -Real.sin θ * (∑ a : ι₁, A i a * p.1 a) + Real.cos θ * (∑ b : ι₂, B i b * p.2 b) =
          Real.cos θ * (∑ b : ι₂, B i b * p.2 b) - Real.sin θ * (∑ a : ι₁, A i a * p.1 a) by ring,
        mul_sub, mul_sub]
      simp_rw [Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun b _ ↦ by ring
      · refine Finset.sum_congr rfl fun a _ ↦ by ring
    simp_rw [hF'_eq]
    rw [integral_const_mul, integral_sub (hY_sum_int.const_mul _) (hX_sum_int.const_mul _),
      integral_const_mul, integral_const_mul, hY_part, hX_part,
      ← integral_sub (hsub_int _ _) (hsub_int _ _), ← integral_const_mul]
    refine integral_nonneg fun p ↦ ?_
    have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hβc : 0 ≤ β - c := sub_nonneg.mpr hβ
    have hdiag_eq : ∑ i : I, rpowExpP β c (Z θ p) i * (∑ b : ι₂, B i b ^ 2) =
        ∑ i : I, rpowExpP β c (Z θ p) i * (∑ a : ι₁, A i a ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hdiag i]
    have hdiff : Real.cos θ * Real.sin θ *
          (β * ∑ i : I, rpowExpP β c (Z θ p) i * (∑ b : ι₂, B i b ^ 2) -
            (β - c) * ∑ i : I, ∑ k : I, rpowExpQ β c (Z θ p) i k * (∑ b : ι₂, B i b * B k b)) -
        Real.cos θ * Real.sin θ *
          (β * ∑ i : I, rpowExpP β c (Z θ p) i * (∑ a : ι₁, A i a ^ 2) -
            (β - c) * ∑ i : I, ∑ k : I, rpowExpQ β c (Z θ p) i k * (∑ a : ι₁, A i a * A k a)) =
        Real.cos θ * Real.sin θ * (β - c) * ∑ i : I, ∑ k : I,
          rpowExpQ β c (Z θ p) i k * (∑ a : ι₁, A i a * A k a - ∑ b : ι₂, B i b * B k b) := by
      rw [hdiag_eq]
      set S₁ := ∑ i : I, rpowExpP β c (Z θ p) i * ∑ a : ι₁, A i a ^ 2
      have hsub_sum : (∑ i : I, ∑ k : I, rpowExpQ β c (Z θ p) i k * ∑ a : ι₁, A i a * A k a) -
          (∑ i : I, ∑ k : I, rpowExpQ β c (Z θ p) i k * ∑ b : ι₂, B i b * B k b) =
          ∑ i : I, ∑ k : I, rpowExpQ β c (Z θ p) i k *
            (∑ a : ι₁, A i a * A k a - ∑ b : ι₂, B i b * B k b) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      calc Real.cos θ * Real.sin θ * (β * S₁ - (β - c) * ∑ i : I, ∑ k : I,
              rpowExpQ β c (Z θ p) i k * ∑ b : ι₂, B i b * B k b) -
            Real.cos θ * Real.sin θ * (β * S₁ - (β - c) * ∑ i : I, ∑ k : I,
              rpowExpQ β c (Z θ p) i k * ∑ a : ι₁, A i a * A k a)
          = Real.cos θ * Real.sin θ * (β - c) *
              ((∑ i : I, ∑ k : I, rpowExpQ β c (Z θ p) i k * ∑ a : ι₁, A i a * A k a) -
               (∑ i : I, ∑ k : I, rpowExpQ β c (Z θ p) i k * ∑ b : ι₂, B i b * B k b)) := by ring
        _ = _ := by rw [hsub_sum]
    change 0 ≤ c * (_ - _); rw [hdiff]
    refine mul_nonneg hc.le (mul_nonneg (mul_nonneg (mul_nonneg hcos hsin) hβc)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (rpowExpQ_bounds β c (Z θ p) i k).1 (sub_nonneg.mpr (hcov i k))))
  have hmono : MonotoneOn φ (Set.Icc 0 (Real.pi / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun θ _ ↦ (hderiv_φ θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hderiv_φ θ).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ hderiv_nonneg θ (interior_subset hθ))
  have h0le := hmono ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
  have hφ0 : φ 0 = ∫ g, (rpowExpS β fun i ↦ X i g) ^ (c / β) ∂μ₁ := by
    dsimp only [φ, Z]; simp only [Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero]
    rw [integral_prod _ (by simpa [Z] using hΨ_int 0)]; simp [integral_const]
  have hφpi : φ (Real.pi / 2) = ∫ h, (rpowExpS β fun i ↦ Y i h) ^ (c / β) ∂μ₂ := by
    dsimp only [φ, Z]
    simp only [Real.cos_pi_div_two, zero_mul, Real.sin_pi_div_two, one_mul, zero_add]
    rw [integral_prod_symm _ (by simpa [Z] using hΨ_int (Real.pi / 2))]; simp [integral_const]
  simpa [rpowExpS, X, Y] using (hφ0 ▸ hφpi ▸ h0le)

/-- **Exponential-moment Slepian–Kahane Gaussian comparison inequality**: if centered finite-index
linear Gaussian fields `X_i = ∑ a, A i a g_a` and `Y_i = ∑ b, B i b h_b` satisfy equal variances
`∑ b, B i b ^ 2 = ∑ a, A i a ^ 2` and one-sided covariance dominance
`∑ b, B i b * B j b ≤ ∑ a, A i a * A j a`, then for every `c > 0`,
`∫ exp(c * sup'_i X_i) ≤ ∫ exp(c * sup'_i Y_i)`. -/
theorem integral_exp_mul_sup'_le_of_cov_le
    {I ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hdiag : ∀ i : I, ∑ b : ι₂, B i b ^ 2 = ∑ a : ι₁, A i a ^ 2)
    (hcov : ∀ i j : I, ∑ b : ι₂, B i b * B j b ≤ ∑ a : ι₁, A i a * A j a)
    {c : ℝ} (hc : 0 < c) :
    ∫ g, Real.exp (c * Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι₁, A i a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ h, Real.exp (c * Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ b : ι₂, B i b * h b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  classical
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  let M₁ : (ι₁ → ℝ) → ℝ :=
    fun g ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι₁, A i a * g a
  let M₂ : (ι₂ → ℝ) → ℝ :=
    fun h ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ b : ι₂, B i b * h b
  have hM₂_cont : Continuous M₂ :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun _ _ ↦ by fun_prop
  have hM₁_cont : Continuous M₁ :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun _ _ ↦ by fun_prop
  have hM₂_int : Integrable (fun h ↦ Real.exp (c * M₂ h)) μ₂ := by
    refine (integrable_finsetSum Finset.univ fun j _ ↦
        integrable_pi_prod_exp_abs (fun b ↦ c * |B j b| + 1)).mono'
      (Real.continuous_exp.comp (continuous_const.mul hM₂_cont)).aestronglyMeasurable
      (ae_of_all _ fun h ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun i ↦ ∑ b : ι₂, B i b * h b
    refine (Real.exp_le_exp.mpr (by rw [show M₂ h = ∑ b, B j₀ b * h b from hj₀])).trans ?_
    have hexp := exp_mul_linear_le_prod_exp (B j₀) hc.le (by norm_num : |(1 : ℝ)| ≤ 1) h
    rw [one_mul] at hexp
    exact hexp.trans (Finset.single_le_sum
      (f := fun j ↦ ∏ b : ι₂, Real.exp ((c * |B j b| + 1) * |h b|))
      (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀))
  have hstep (k : ℕ) :
      ∫ g, Real.exp (c * M₁ g) ∂μ₁ ≤
        (Fintype.card I : ℝ) ^ (c / (c + (k : ℝ))) * ∫ h, Real.exp (c * M₂ h) ∂μ₂ := by
    have hk : c ≤ c + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hβ : 0 < c + (k : ℝ) := lt_of_lt_of_le hc hk
    have hS_int : Integrable (fun g ↦ (rpowExpS (c + (k : ℝ)) fun i ↦ ∑ a : ι₁, A i a * g a) ^
        (c / (c + (k : ℝ)))) μ₁ :=
      ((integrable_finsetSum Finset.univ fun j _ ↦
          integrable_pi_prod_exp_abs (fun a ↦ c * |A j a| + 1)).const_mul _).mono'
        ((continuous_finsetSum _ fun _ _ ↦ Real.continuous_exp.comp (by fun_prop)).rpow_const
          fun _ ↦ Or.inl (rpowExpS_pos _ _).ne').aestronglyMeasurable (ae_of_all _ fun g ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (rpowExpS_pos _ _) _)]
            simpa using rpowExp_slice_bound A 0 hc hβ (by norm_num : |(1 : ℝ)| ≤ 1) g)
    have hL : ∫ g, Real.exp (c * M₁ g) ∂μ₁ ≤
        ∫ g, (rpowExpS (c + (k : ℝ)) fun i ↦ ∑ a : ι₁, A i a * g a) ^ (c / (c + (k : ℝ))) ∂μ₁ := by
      have hpt (g : ι₁ → ℝ) : Real.exp (c * M₁ g) ≤
          (rpowExpS (c + (k : ℝ)) fun i ↦ ∑ a : ι₁, A i a * g a) ^ (c / (c + (k : ℝ))) := by
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          fun i ↦ ∑ a : ι₁, A i a * g a
        have hle := Finset.single_le_sum (f := fun i ↦ Real.exp ((c + (k : ℝ)) * ∑ a : ι₁,
          A i a * g a)) (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)
        have hpow := Real.rpow_le_rpow (Real.exp_pos _).le hle (div_nonneg hc.le hβ.le)
        rw [← Real.exp_mul, show (c + (k : ℝ)) * (∑ a, A i₀ a * g a) * (c / (c + (k : ℝ))) =
            c * M₁ g by rw [show M₁ g = ∑ a, A i₀ a * g a from hi₀]; field_simp [hβ.ne']] at hpow
        exact hpow
      refine integral_mono ?_ hS_int hpt
      exact hS_int.mono'
        (Real.continuous_exp.comp (continuous_const.mul hM₁_cont)).aestronglyMeasurable
        (ae_of_all _ fun g ↦ by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt g)
    have hR : ∫ h, (rpowExpS (c + (k : ℝ)) fun i ↦ ∑ b : ι₂, B i b * h b) ^ (c / (c + (k : ℝ)))
          ∂μ₂ ≤
        (Fintype.card I : ℝ) ^ (c / (c + (k : ℝ))) * ∫ h, Real.exp (c * M₂ h) ∂μ₂ := by
      rw [← integral_const_mul]
      refine integral_mono ?_ (hM₂_int.const_mul _) fun h ↦ rpowExpS_rpow_le_comb hc hβ _
      exact (hM₂_int.const_mul _).mono'
        ((continuous_finsetSum _ fun _ _ ↦ Real.continuous_exp.comp (by fun_prop)).rpow_const
          fun _ ↦ Or.inl (rpowExpS_pos _ _).ne').aestronglyMeasurable (ae_of_all _ fun h ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (rpowExpS_pos _ _) _)]
            exact rpowExpS_rpow_le_comb hc hβ _)
    exact hL.trans ((integral_rpow_sum_exp_le_of_cov_le A B hdiag hcov hc hk).trans hR)
  have htend : Tendsto (fun k : ℕ ↦ (Fintype.card I : ℝ) ^ (c / (c + (k : ℝ))) *
      ∫ h, Real.exp (c * M₂ h) ∂μ₂) atTop (𝓝 (∫ h, Real.exp (c * M₂ h) ∂μ₂)) := by
    have hden : Tendsto (fun k : ℕ ↦ c + (k : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop c tendsto_natCast_atTop_atTop
    have hexp0 : Tendsto (fun k : ℕ ↦ c / (c + (k : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    have hcard_pos : (0 : ℝ) < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hpow1 : Tendsto (fun k : ℕ ↦ (Fintype.card I : ℝ) ^ (c / (c + (k : ℝ)))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using
        (Real.continuousAt_const_rpow hcard_pos.ne' (b := 0)).tendsto.comp hexp0
    simpa using hpow1.mul_const (∫ h, Real.exp (c * M₂ h) ∂μ₂)
  exact ge_of_tendsto htend (Eventually.of_forall hstep)

end GaussianExpComparison

end ProbabilityTheory
