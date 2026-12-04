module

public import PaperLib.Geometry.IsotropicConvex.LogConcavePillars
public import PaperLib.Probability.Concentration.PoincareExponential
public import TauCeti.Probability.Concentration.Poincare.Lipschitz

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Concentration.Poincare.Tensorization
import TauCeti.Probability.Concentration.Poincare.Transport

/-!
# Isotropic Norm Concentration under Poincaré Inequalities and KLS Sharpness

Radial concentration theory (proved under standard Lean axioms) for probabilistically isotropic
measures under a Poincaré inequality (`MeasureTheory.Measure.PoincareInequality`) on
finite-dimensional real inner product spaces, building on
`PaperLib.Probability.Concentration.PoincareExponential`,
`TauCeti.Probability.Concentration.Poincare.Lipschitz`, and
`PaperLib.Geometry.IsotropicConvex.LogConcavePillars`, together with dimension-$0$ base cases,
$1$D-to-$2$D tensorization monotonicity, and hypothesis-sharpness witnesses for
`MeasureTheory.klsConstantSq`:

1. **Isotropic norm expectation proximity, linear norm concentration, and thin-shell bounds**:
   for any probability measure $\mu$ on $E$ ($d = \dim_{\mathbb{R}} E \ge 1$) satisfying
   `MeasureTheory.Measure.PoincareInequality μ C` ($C \ge 0$) and $\int \|x\|^2\,d\mu = d$
   (automatic under `MeasureTheory.IsProbIsotropicMeasure μ` via
   `MeasureTheory.IsProbIsotropicMeasure.integral_norm_sq`), the Poincaré variance bound on the
   $1$-Lipschitz Euclidean norm $x \mapsto \|x\|$ yields
   $$0 \le \sqrt{d} - \int_E \|x\|\,d\mu(x) \le \sqrt{C},$$
   and combining this with the Gromov–Milman / Bobkov–Ledoux sub-gamma quantile bound from
   `PaperLib.Probability.Concentration.PoincareExponential` gives:
   - an **all-$u \ge 1$** linear radial tail bound
     $\mu(\{x \mid |\|x\|/\sqrt{d} - 1| > 3 u \sqrt{C/d}\}) \le 2\exp(-u)$ (with no upper cap on
     the deviation level),
   - a **bounded-regime** squared thin-shell tail bound
     $\mu(\{x \mid |\|x\|^2/d - 1| > 9 u \sqrt{C/d}\}) \le 2\exp(-u)$ whenever
     $9 u \sqrt{C/d} \le 1$, and
   - finite i.i.d. product concentration bounds under `MeasureTheory.Measure.pi`.
2. **Base cases, $1$D-to-$2$D monotonicity, and hypothesis-sharpness witnesses for
   `klsConstantSq`** (under standard Lean axioms):
   - `MeasureTheory.klsConstantSq_zero` ($m = 0$),
   - `MeasureTheory.klsConstantSq_one_le_two` ($\Psi_1^2 \le \Psi_2^2$ via product lifting
     $\mu \mapsto \mu \otimes \mu$ on $\mathbb{R}^2$ and marginal projection),
   - `MeasureTheory.exists_isProbIsotropicMeasure_poincareConstant_eq_top` (symmetric Rademacher law
     on $\mathbb{R}^1$ refuting KLS finiteness when `IsLogConcaveMeasure` is omitted), and
   - `MeasureTheory.iSup_poincareConstant_isLogConcave_isCentered_eq_top` (dilated Gaussians
     refuting KLS finiteness when `IsProbIsotropicMeasure` is weakened to `IsCenteredMeasure`).

## Main declarations

- `MeasureTheory.Measure.PoincareInequality.sqrt_sub_integral_norm_le`,
  `MeasureTheory.Measure.PoincareInequality.abs_integral_norm_sub_sqrt_le`.
- `MeasureTheory.Measure.PoincareInequality.measureReal_norm_div_sqrt_sub_one_gt_le`,
  `MeasureTheory.Measure.PoincareInequality.measureReal_norm_sq_div_sub_one_gt_le`,
  `MeasureTheory.Measure.PoincareInequality.pi_measureReal_norm_div_sqrt_le`,
  `MeasureTheory.Measure.PoincareInequality.pi_measureReal_norm_sq_div_le`.
- Base cases, dimension monotonicity, and sharpness witnesses:
  `MeasureTheory.klsConstantSq_zero`,
  `MeasureTheory.klsConstantSq_one_le_two`,
  `MeasureTheory.exists_isProbIsotropicMeasure_poincareConstant_eq_top`,
  `MeasureTheory.iSup_poincareConstant_isLogConcave_isCentered_eq_top`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Isotropic Norm Expectation Proximity and Thin-Shell Concentration -/

private lemma lipschitzWith_one_norm_fn {E : Type*} [NormedAddCommGroup E] :
    LipschitzWith 1 (fun x : E ↦ ‖x‖) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y

section IsotropicNormConcentration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Under `Measure.PoincareInequality μ C` ($C \ge 0$) and $\int \|x\|^2\,d\mu = d$, the expected
Euclidean norm satisfies $0 \le \sqrt{d} - \int \|x\|\,d\mu \le \sqrt{C}$. -/
theorem Measure.PoincareInequality.sqrt_sub_integral_norm_le
    {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ} (hC : 0 ≤ C)
    (hP : Measure.PoincareInequality μ C) (hL2 : MemLp (id : E → E) 2 μ)
    (hsq : ∫ x, ‖x‖ ^ 2 ∂μ = (Module.finrank ℝ E : ℝ)) :
    0 ≤ Real.sqrt (Module.finrank ℝ E : ℝ) - ∫ x, ‖x‖ ∂μ ∧
      Real.sqrt (Module.finrank ℝ E : ℝ) - ∫ x, ‖x‖ ∂μ ≤ Real.sqrt C := by
  have hL2_norm : MemLp (fun x : E ↦ ‖x‖) 2 μ := hL2.norm
  have hvar := hP.variance_le_of_lipschitzWith hC lipschitzWith_one_norm_fn hL2_norm
  rw [variance_eq_sub hL2_norm] at hvar
  simp only [Pi.pow_apply, NNReal.coe_one, one_pow, mul_one] at hvar
  rw [hsq] at hvar
  have hv_nn : 0 ≤ (Module.finrank ℝ E : ℝ) - (∫ x, ‖x‖ ∂μ) ^ 2 := by
    have hv := variance_nonneg (fun x : E ↦ ‖x‖) μ
    rw [variance_eq_sub hL2_norm] at hv
    simp only [Pi.pow_apply] at hv
    rwa [hsq] at hv
  set m1 : ℝ := ∫ x, ‖x‖ ∂μ
  set s : ℝ := Real.sqrt (Module.finrank ℝ E : ℝ)
  have hm1_nn : 0 ≤ m1 := integral_nonneg fun _ ↦ norm_nonneg _
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = (Module.finrank ℝ E : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hm1_le_s : m1 ≤ s := by nlinarith [hv_nn, hs_sq]
  refine ⟨sub_nonneg.mpr hm1_le_s, ?_⟩
  refine Real.le_sqrt_of_sq_le ?_
  calc (s - m1) ^ 2 ≤ (s - m1) * (s + m1) := by nlinarith
    _ = (Module.finrank ℝ E : ℝ) - m1 ^ 2 := by rw [← hs_sq]; ring
    _ ≤ C := hvar

/-- Two-sided form of `Measure.PoincareInequality.sqrt_sub_integral_norm_le`:
$|\int \|x\|\,d\mu - \sqrt{d}| \le \sqrt{C}$. -/
theorem Measure.PoincareInequality.abs_integral_norm_sub_sqrt_le
    {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ} (hC : 0 ≤ C)
    (hP : Measure.PoincareInequality μ C) (hL2 : MemLp (id : E → E) 2 μ)
    (hsq : ∫ x, ‖x‖ ^ 2 ∂μ = (Module.finrank ℝ E : ℝ)) :
    |∫ x, ‖x‖ ∂μ - Real.sqrt (Module.finrank ℝ E : ℝ)| ≤ Real.sqrt C := by
  obtain ⟨h1, h2⟩ := hP.sqrt_sub_integral_norm_le hC hL2 hsq
  rw [abs_sub_comm, abs_of_nonneg h1]
  exact h2

/-- **All-$u$ linear norm concentration under a Poincaré inequality**: for
$d = \dim_{\mathbb{R}} E \ge 1$, $C \ge 0$, $\int \|x\|^2\,d\mu = d$, and **every** $u \ge 1$,
$$\mu\!\left(\left\{x \in E \;\middle|\; \left|\frac{\|x\|}{\sqrt{d}} - 1\right|
  > 3 u \sqrt{\frac{C}{d}}\right\}\right) \le 2 \exp(-u).$$ -/
theorem Measure.PoincareInequality.measureReal_norm_div_sqrt_sub_one_gt_le
    {μ : Measure E} [IsProbabilityMeasure μ] (hd : 1 ≤ Module.finrank ℝ E)
    {C : ℝ} (hC : 0 ≤ C) (hP : Measure.PoincareInequality μ C)
    (hL2 : MemLp (id : E → E) 2 μ)
    (hsq : ∫ x, ‖x‖ ^ 2 ∂μ = (Module.finrank ℝ E : ℝ))
    {u : ℝ} (hu : 1 ≤ u) :
    μ.real {x | 3 * u * Real.sqrt (C / (Module.finrank ℝ E : ℝ)) <
      |‖x‖ / Real.sqrt (Module.finrank ℝ E : ℝ) - 1|} ≤
      2 * Real.exp (-u) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  have hmean := hP.abs_integral_norm_sub_sqrt_le hC hL2 hsq
  let C₀ : ℝ≥0 := ⟨C, hC⟩
  have hP₀ : Measure.PoincareInequality μ C₀ := hP
  have htail := hP₀.measureReal_abs_sub_integral_gt_quantile_le_of_lipschitzWith
    (lipschitzWith_one_norm_fn (E := E)) hu0
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsqrt_u : Real.sqrt u ≤ u :=
    Real.sqrt_le_iff.mpr ⟨hu0, by nlinarith⟩
  have hq_le : Real.sqrt (2 * (C₀ : ℝ)) * ((1 : ℝ≥0) : ℝ) * Real.sqrt u +
      Real.sqrt (C₀ : ℝ) * ((1 : ℝ≥0) : ℝ) * u / 2 ≤ 2 * u * Real.sqrt C := by
    have hC₀ : (C₀ : ℝ) = C := rfl
    rw [hC₀, NNReal.coe_one, mul_one, mul_one, Real.sqrt_mul zero_le_two]
    have hmul_u := mul_le_mul hsqrt2 hsqrt_u (Real.sqrt_nonneg u) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have hfactor : Real.sqrt 2 * Real.sqrt u + u / 2 ≤ 2 * u := by linarith
    calc Real.sqrt 2 * Real.sqrt C * Real.sqrt u + Real.sqrt C * u / 2
        = (Real.sqrt 2 * Real.sqrt u + u / 2) * Real.sqrt C := by ring
      _ ≤ (2 * u) * Real.sqrt C := mul_le_mul_of_nonneg_right hfactor (Real.sqrt_nonneg C)
  have hsub : {x : E | 3 * u * Real.sqrt (C / d) < |‖x‖ / Real.sqrt d - 1|} ⊆
      {x : E | Real.sqrt (2 * (C₀ : ℝ)) * ((1 : ℝ≥0) : ℝ) * Real.sqrt u +
        Real.sqrt (C₀ : ℝ) * ((1 : ℝ≥0) : ℝ) * u / 2 < |‖x‖ - ∫ y, ‖y‖ ∂μ|} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    rw [Real.sqrt_div hC, ← mul_div_assoc] at hx
    have hmul := mul_lt_mul_of_pos_right hx hsd_pos
    have h1 : 3 * u * Real.sqrt C / Real.sqrt d * Real.sqrt d = 3 * u * Real.sqrt C :=
      div_mul_cancel₀ _ hsd_pos.ne'
    have h2 : |‖x‖ / Real.sqrt d - 1| * Real.sqrt d = |‖x‖ - Real.sqrt d| := by
      calc |‖x‖ / Real.sqrt d - 1| * Real.sqrt d
          = |‖x‖ / Real.sqrt d - 1| * |Real.sqrt d| := by rw [abs_of_pos hsd_pos]
        _ = |(‖x‖ / Real.sqrt d - 1) * Real.sqrt d| := (abs_mul _ _).symm
        _ = |‖x‖ - Real.sqrt d| := by rw [sub_mul, div_mul_cancel₀ _ hsd_pos.ne', one_mul]
    rw [h1, h2] at hmul
    have htri : |‖x‖ - Real.sqrt d| ≤ |‖x‖ - ∫ y, ‖y‖ ∂μ| + |∫ y, ‖y‖ ∂μ - Real.sqrt d| :=
      abs_sub_le ‖x‖ (∫ y, ‖y‖ ∂μ) (Real.sqrt d)
    have hu_sqrt : Real.sqrt C ≤ u * Real.sqrt C :=
      le_mul_of_one_le_left (Real.sqrt_nonneg C) hu
    linarith
  exact (measureReal_mono hsub).trans htail

/-- **Bounded-regime squared thin-shell concentration under a Poincaré inequality**: when
$d = \dim_{\mathbb{R}} E \ge 1$, $C \ge 0$, $\int \|x\|^2\,d\mu = d$, $u \ge 1$, and
$9 u \sqrt{C/d} \le 1$,
$$\mu\!\left(\left\{x \in E \;\middle|\; \left|\frac{\|x\|^2}{d} - 1\right|
  > 9 u \sqrt{\frac{C}{d}}\right\}\right) \le 2 \exp(-u).$$ -/
theorem Measure.PoincareInequality.measureReal_norm_sq_div_sub_one_gt_le
    {μ : Measure E} [IsProbabilityMeasure μ] (hd : 1 ≤ Module.finrank ℝ E)
    {C : ℝ} (hC : 0 ≤ C) (hP : Measure.PoincareInequality μ C)
    (hL2 : MemLp (id : E → E) 2 μ)
    (hsq : ∫ x, ‖x‖ ^ 2 ∂μ = (Module.finrank ℝ E : ℝ))
    {u : ℝ} (hu : 1 ≤ u)
    (hδ : 9 * u * Real.sqrt (C / (Module.finrank ℝ E : ℝ)) ≤ 1) :
    μ.real {x | 9 * u * Real.sqrt (C / (Module.finrank ℝ E : ℝ)) <
      |‖x‖ ^ 2 / (Module.finrank ℝ E : ℝ) - 1|} ≤
      2 * Real.exp (-u) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsub : {x : E | 9 * u * Real.sqrt (C / d) < |‖x‖ ^ 2 / d - 1|} ⊆
      {x : E | 3 * u * Real.sqrt (C / d) < |‖x‖ / Real.sqrt d - 1|} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    by_contra hle
    push Not at hle
    set a : ℝ := ‖x‖ / Real.sqrt d
    have ha_sq : a ^ 2 = ‖x‖ ^ 2 / d := by
      dsimp [a]; rw [div_pow, Real.sq_sqrt hd_pos.le]
    have ha_1 : |a - 1| ≤ 1 / 3 := by linarith
    have ha_plus : |a + 1| ≤ 3 := by
      rw [abs_le] at ha_1 ⊢
      constructor <;> linarith
    have hprod : |a ^ 2 - 1| ≤ 9 * u * Real.sqrt (C / d) := by
      calc |a ^ 2 - 1| = |a - 1| * |a + 1| := by rw [← abs_mul]; congr 1; ring
        _ ≤ (3 * u * Real.sqrt (C / d)) * 3 :=
            mul_le_mul hle ha_plus (abs_nonneg _) (by positivity)
        _ = 9 * u * Real.sqrt (C / d) := by ring
    rw [ha_sq] at hprod
    linarith
  exact (measureReal_mono hsub).trans
    (hP.measureReal_norm_div_sqrt_sub_one_gt_le hd hC hL2 hsq hu)

private lemma log_two_exp_one_mul_div_bounds {n : ℕ} (hn : 1 ≤ n) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ Real.log (2 * Real.exp 1 * (n : ℝ) / γ) ∧
      Real.log (2 * Real.exp 1 * (n : ℝ) / γ) ≤
        2 * Real.log (Real.exp 1 * (n : ℝ) / γ) ∧
      (n : ℝ) * (2 * Real.exp (-Real.log (2 * Real.exp 1 * (n : ℝ) / γ))) ≤ γ := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have harg1 : Real.exp 1 ≤ Real.exp 1 * (n : ℝ) / γ := by
    rw [le_div_iff₀ hγ.1]
    nlinarith [Real.exp_pos 1, hγ.2]
  have hlog1 : 1 ≤ Real.log (Real.exp 1 * (n : ℝ) / γ) := by
    conv_lhs => rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) harg1
  have harg2_pos : 0 < 2 * Real.exp 1 * (n : ℝ) / γ := by
    have := hγ.1; positivity
  have hsplit : Real.log (2 * Real.exp 1 * (n : ℝ) / γ) =
      Real.log 2 + Real.log (Real.exp 1 * (n : ℝ) / γ) := by
    rw [show 2 * Real.exp 1 * (n : ℝ) / γ = 2 * (Real.exp 1 * (n : ℝ) / γ) by ring,
      Real.log_mul two_ne_zero (by have := hγ.1; positivity)]
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log two_pos (by linarith [Real.add_one_le_exp 1])
  refine ⟨by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)], by linarith, ?_⟩
  rw [Real.exp_neg, Real.exp_log harg2_pos]
  have heq : (n : ℝ) * (2 * (2 * Real.exp 1 * (n : ℝ) / γ)⁻¹) = γ / Real.exp 1 := by
    field_simp [hγ.1.ne', hn_pos.ne', (Real.exp_pos 1).ne']
  rw [heq]
  exact div_le_self hγ.1.le (by linarith [Real.add_one_le_exp 1])

/-- **Finite i.i.d. linear norm concentration under a Poincaré inequality**: for $n \ge 1$,
$d = \dim_{\mathbb{R}} E \ge 1$, $C \ge 0$, $\gamma \in (0, 1)$, and $\int \|x\|^2\,d\mu = d$, with
`Measure.pi`-probability at least $1 - \gamma$ all $n$ independent copies $X_i \sim \mu$ satisfy
$|\|X_i\|/\sqrt{d} - 1| \le 6 \sqrt{C/d}\,\log(\mathrm{e} n / \gamma)$ (with no upper cap on the
deviation level). -/
theorem Measure.PoincareInequality.pi_measureReal_norm_div_sqrt_le
    {μ : Measure E} [IsProbabilityMeasure μ] (hd : 1 ≤ Module.finrank ℝ E)
    {C : ℝ} (hC : 0 ≤ C) (hP : Measure.PoincareInequality μ C)
    (hL2 : MemLp (id : E → E) 2 μ)
    (hsq : ∫ x, ‖x‖ ^ 2 ∂μ = (Module.finrank ℝ E : ℝ))
    {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - γ ≤ (Measure.pi fun _ : Fin n ↦ μ).real
      {X : Fin n → E | ∀ i : Fin n,
        |‖X i‖ / Real.sqrt (Module.finrank ℝ E : ℝ) - 1| ≤
          6 * Real.sqrt (C / (Module.finrank ℝ E : ℝ)) *
            Real.log (Real.exp 1 * (n : ℝ) / γ)} := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set P : Measure (Fin n → E) := Measure.pi fun _ : Fin n ↦ μ
  set u : ℝ := Real.log (2 * Real.exp 1 * (n : ℝ) / γ)
  obtain ⟨hu1, hu_le, hsum_γ⟩ := log_two_exp_one_mul_div_bounds hn hγ
  set B : ℝ := 6 * Real.sqrt (C / d) * Real.log (Real.exp 1 * (n : ℝ) / γ)
  have h3u_le_B : 3 * u * Real.sqrt (C / d) ≤ B := by
    dsimp [B]
    calc 3 * u * Real.sqrt (C / d)
        ≤ 3 * (2 * Real.log (Real.exp 1 * (n : ℝ) / γ)) * Real.sqrt (C / d) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_le (by norm_num))
            (Real.sqrt_nonneg _)
      _ = 6 * Real.sqrt (C / d) * Real.log (Real.exp 1 * (n : ℝ) / γ) := by ring
  let G : Set (Fin n → E) := {X | ∀ i : Fin n, |‖X i‖ / Real.sqrt d - 1| ≤ B}
  have hG_meas : MeasurableSet G := by
    have heq : G = ⋂ i : Fin n, {X | |‖X i‖ / Real.sqrt d - 1| ≤ B} := by ext X; simp [G]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ (isClosed_le ?_ continuous_const).measurableSet
    exact (((continuous_apply i).norm.div_const (Real.sqrt d)).sub continuous_const).abs
  have hGc_eq : Gᶜ = ⋃ i ∈ (Finset.univ : Finset (Fin n)),
      {X : Fin n → E | B < |‖X i‖ / Real.sqrt d - 1|} := by
    ext X; simp [G]
  have hi_bad (i : Fin n) :
      P.real {X : Fin n → E | B < |‖X i‖ / Real.sqrt d - 1|} ≤
        2 * Real.exp (-u) := by
    let S_i : Set E := {x | B < |‖x‖ / Real.sqrt d - 1|}
    have hS_meas : MeasurableSet S_i :=
      (isOpen_lt continuous_const
        ((continuous_norm.div_const (Real.sqrt d)).sub continuous_const).abs).measurableSet
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) i
    have heval : P.real {X : Fin n → E | B < |‖X i‖ / Real.sqrt d - 1|} = μ.real S_i := by
      change P.real ((Function.eval i) ⁻¹' S_i) = μ.real S_i
      rw [Measure.real, Measure.real, hmp.measure_preimage hS_meas.nullMeasurableSet]
    rw [heval]
    have hsub_i : S_i ⊆ {x | 3 * u * Real.sqrt (C / d) < |‖x‖ / Real.sqrt d - 1|} :=
      fun x hx ↦ h3u_le_B.trans_lt hx
    exact (measureReal_mono hsub_i).trans
      (hP.measureReal_norm_div_sqrt_sub_one_gt_le hd hC hL2 hsq hu1)
  have hGc_le : P.real Gᶜ ≤ γ := by
    rw [hGc_eq]
    calc P.real (⋃ i ∈ (Finset.univ : Finset (Fin n)),
            {X : Fin n → E | B < |‖X i‖ / Real.sqrt d - 1|})
        ≤ ∑ i : Fin n, P.real {X : Fin n → E | B < |‖X i‖ / Real.sqrt d - 1|} :=
          measureReal_biUnion_finset_le Finset.univ _
      _ ≤ ∑ _i : Fin n, (2 * Real.exp (-u)) :=
          Finset.sum_le_sum fun i _ ↦ hi_bad i
      _ = (n : ℝ) * (2 * Real.exp (-u)) := by simp
      _ ≤ γ := hsum_γ
  have hcompl := measureReal_compl (μ := P) hG_meas
  rw [probReal_univ] at hcompl
  linarith

/-- **Finite i.i.d. squared thin-shell concentration under a Poincaré inequality**: when
$18 \sqrt{C/d}\,\log(\mathrm{e} n / \gamma) \le 1$, with `Measure.pi`-probability at least
$1 - \gamma$ all $n$ independent copies $X_i \sim \mu$ satisfy
$|\|X_i\|^2 / d - 1| \le 18 \sqrt{C/d}\,\log(\mathrm{e} n / \gamma)$. -/
theorem Measure.PoincareInequality.pi_measureReal_norm_sq_div_le
    {μ : Measure E} [IsProbabilityMeasure μ] (hd : 1 ≤ Module.finrank ℝ E)
    {C : ℝ} (hC : 0 ≤ C) (hP : Measure.PoincareInequality μ C)
    (hL2 : MemLp (id : E → E) 2 μ)
    (hsq : ∫ x, ‖x‖ ^ 2 ∂μ = (Module.finrank ℝ E : ℝ))
    {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : 18 * Real.sqrt (C / (Module.finrank ℝ E : ℝ)) *
      Real.log (Real.exp 1 * (n : ℝ) / γ) ≤ 1) :
    1 - γ ≤ (Measure.pi fun _ : Fin n ↦ μ).real
      {X : Fin n → E | ∀ i : Fin n,
        |‖X i‖ ^ 2 / (Module.finrank ℝ E : ℝ) - 1| ≤
          18 * Real.sqrt (C / (Module.finrank ℝ E : ℝ)) *
            Real.log (Real.exp 1 * (n : ℝ) / γ)} := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 * (n : ℝ) / γ) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hγ.1]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [Real.add_one_le_exp 1, hγ.2]
  have hlin := hP.pi_measureReal_norm_div_sqrt_le hd hC hL2 hsq hn hγ
  refine hlin.trans (measureReal_mono fun X hX i ↦ ?_)
  set a : ℝ := ‖X i‖ / Real.sqrt d
  have ha_sq : a ^ 2 = ‖X i‖ ^ 2 / d := by
    dsimp [a]; rw [div_pow, Real.sq_sqrt hd_pos.le]
  have hi := hX i
  have ha_1 : |a - 1| ≤ 1 / 3 := by linarith
  have ha_plus : |a + 1| ≤ 3 := by
    rw [abs_le] at ha_1 ⊢
    constructor <;> linarith
  rw [← ha_sq]
  calc |a ^ 2 - 1| = |a - 1| * |a + 1| := by rw [← abs_mul]; congr 1; ring
    _ ≤ (6 * Real.sqrt (C / d) * Real.log (Real.exp 1 * (n : ℝ) / γ)) * 3 :=
        mul_le_mul hi ha_plus (abs_nonneg _) (by positivity)
    _ = 18 * Real.sqrt (C / d) * Real.log (Real.exp 1 * (n : ℝ) / γ) := by ring

end IsotropicNormConcentration

/-! ### 2. Base Cases, 1D-to-2D Monotonicity, and Sharpness Witnesses for `klsConstantSq` -/

section KLSSharpness

/-- **Dimension-$0$ base case**: on $\mathbb{R}^0$, the KLS constant squared vanishes
(`klsConstantSq 0 = 0`). -/
@[simp, grind =]
theorem klsConstantSq_zero : klsConstantSq 0 = 0 := by
  refine le_antisymm ?_ bot_le
  rw [klsConstantSq_def]
  refine iSup₂_le fun μ hlc ↦ iSup_le fun _ ↦ ?_
  have := hlc.isProbabilityMeasure
  have hP0 : Measure.PoincareInequality μ (0 : ℝ≥0) := by
    rw [Measure.PoincareInequality_def]
    intro f _ _ _
    have hconst : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
    rw [hconst, variance_eq_sub (memLp_const (f 0)), NNReal.coe_zero, zero_mul]
    simp
  exact hP0.poincareConstant_le.trans_eq ENNReal.coe_zero

/-- **$1$D-to-$2$D KLS monotonicity**: $\Psi_1^2 \le \Psi_2^2$
(`klsConstantSq 1 ≤ klsConstantSq 2`), proved by lifting any probabilistically isotropic
log-concave probability measure $\mu$ on $\mathbb{R}^1$ to $\mu \otimes \mu$ on $\mathbb{R}^2$ and
projecting back onto the first coordinate via `Measure.PoincareInequality.of_piLp`. -/
theorem klsConstantSq_one_le_two : klsConstantSq 1 ≤ klsConstantSq 2 := by
  rw [klsConstantSq_def]
  refine iSup₂_le fun μ hlc ↦ iSup_le fun hiso ↦ ?_
  have hprob_μ : IsProbabilityMeasure μ := hlc.isProbabilityMeasure
  let e1 : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    { toFun := fun x ↦ x 0
      invFun := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp
      left_inv := fun x ↦ by ext i; rw [Subsingleton.elim i 0]
      right_inv := fun _ ↦ rfl
      norm_map' := fun x ↦ by
        dsimp
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
          Real.sqrt_sq_eq_abs]
        rfl }
  let μ₁ : Measure ℝ := μ.map e1
  have hprob₁ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff e1.continuous.measurable.aemeasurable).mpr hprob_μ
  let π₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ μ₁
  let ρ : Measure (EuclideanSpace ℝ (Fin 2)) := π₂.map (WithLp.toLp 2)
  have hpc_le : μ.poincareConstant ≤ ρ.poincareConstant :=
    Measure.le_poincareConstant fun C hP ↦
      ((Measure.poincareInequality_map_linearIsometryEquiv_iff e1).mp
        (hP.of_piLp (0 : Fin 2))).poincareConstant_le
  obtain ⟨_, f, hf, hflc, hμf⟩ := (isLogConcaveMeasure_def μ).mp hlc
  let g : ℝ → ℝ≥0∞ := fun t ↦ f (e1.symm t)
  have hg : Measurable g := hf.comp e1.symm.continuous.measurable
  have hμ₁_dens : μ₁ = volume.withDensity g := by
    change μ.map e1.toHomeomorph.toMeasurableEquiv = volume.withDensity g
    rw [hμf, MeasurableEquiv.map_withDensity]
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 1))).map
        e1.toHomeomorph.toMeasurableEquiv = volume :=
      e1.measurePreserving.map_eq
    rw [hvol]
    rfl
  have hπ₂_prod : π₂ = (μ₁.prod μ₁).map MeasurableEquiv.finTwoArrow.symm :=
    (measurePreserving_finTwoArrow μ₁).symm.map_eq.symm
  have hπ₂_dens : π₂ = volume.withDensity (fun y : Fin 2 → ℝ ↦ g (y 0) * g (y 1)) := by
    rw [hπ₂_prod, hμ₁_dens, prod_withDensity hg hg]
    have hvprod : (volume : Measure ℝ).prod (volume : Measure ℝ) = (volume : Measure (ℝ × ℝ)) :=
      rfl
    rw [hvprod, MeasurableEquiv.map_withDensity,
      (volume_preserving_finTwoArrow ℝ).symm.map_eq]
    rfl
  have hρ_prob : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_toLp 2 _).aemeasurable).mpr
      inferInstance
  have hρ_lc : IsLogConcaveMeasure ρ := by
    refine ⟨hρ_prob, fun z ↦ g (z 0) * g (z 1), ?_, ?_, ?_⟩
    · exact (hg.comp (PiLp.continuous_apply 2 _ 0).measurable).mul
        (hg.comp (PiLp.continuous_apply 2 _ 1).measurable)
    · have hlc_coord (i : Fin 2) :
          TauCeti.LogConcave (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (z i)) := by
        refine TauCeti.logConcave_def.mpr fun x y a b ha hb hab ↦ ?_
        dsimp [g]
        have hlin : e1.symm (a * x.ofLp i + b * y.ofLp i) =
            a • e1.symm (x.ofLp i) + b • e1.symm (y.ofLp i) := by
          rw [map_add, ← smul_eq_mul, ← smul_eq_mul, map_smul, map_smul]
        rw [hlin]
        exact hflc.rpow_mul_rpow_le ha hb hab
      exact (hlc_coord 0).mul (hlc_coord 1)
    · change π₂.map (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) = _
      rw [hπ₂_dens, MeasurableEquiv.map_withDensity]
      have hv_lp : (volume : Measure (Fin 2 → ℝ)).map (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) =
          volume :=
        (PiLp.volume_preserving_toLp (Fin 2)).map_eq
      rw [hv_lp]
      rfl
  let u₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hu₀_left (x : EuclideanSpace ℝ (Fin 1)) : ⟪u₀, x⟫ = e1 x := by
    change ⟪u₀, x⟫ = x 0
    simp [u₀, PiLp.inner_apply]
  have hu₀_inner (x : EuclideanSpace ℝ (Fin 1)) : ⟪x, u₀⟫ = e1 x := by
    rw [real_inner_comm, hu₀_left]
  have hint_id₁ : Integrable (fun t : ℝ ↦ t) μ₁ := by
    change Integrable (id : ℝ → ℝ) μ₁
    rw [integrable_map_measure aestronglyMeasurable_id e1.continuous.measurable.aemeasurable]
    have hcomp : ((id : ℝ → ℝ) ∘ e1) = fun x : EuclideanSpace ℝ (Fin 1) ↦ innerSL ℝ u₀ x := by
      ext x; exact (hu₀_left x).symm
    rw [hcomp]
    exact (innerSL ℝ u₀).integrable_comp hlc.integrable_id
  have hm1_zero : ∫ t : ℝ, t ∂μ₁ = 0 := by
    change ∫ t : ℝ, id t ∂μ₁ = 0
    rw [integral_map e1.continuous.measurable.aemeasurable aestronglyMeasurable_id]
    simpa [← hu₀_inner] using hiso.isCenteredMeasure.integral_inner u₀
  have hint_sq₁ : Integrable (fun t : ℝ ↦ t ^ 2) μ₁ := by
    rw [integrable_map_measure (by fun_prop) e1.continuous.measurable.aemeasurable]
    have hsq_eq : ((fun t : ℝ ↦ t ^ 2) ∘ e1) = fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 := by
      ext x
      change e1 x ^ 2 = ‖x‖ ^ 2
      rw [← sq_abs (e1 x), ← Real.norm_eq_abs, e1.norm_map]
    rw [hsq_eq]
    exact hlc.integrable_norm_pow 2
  have hm2_one : ∫ t : ℝ, t ^ 2 ∂μ₁ = 1 := by
    rw [integral_map e1.continuous.measurable.aemeasurable (by fun_prop)]
    have h1 := hiso.2.2 u₀
    have hu₀_norm : ‖u₀‖ ^ 2 = 1 := by simp [u₀]
    simpa [← hu₀_inner, hu₀_norm] using h1
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ∘ MeasurableEquiv.finTwoArrow.symm
  have hφ_meas : Measurable φ :=
    (WithLp.measurable_toLp 2 _).comp MeasurableEquiv.finTwoArrow.symm.measurable
  have hρ_map : ρ = (μ₁.prod μ₁).map φ := by
    dsimp [ρ, φ]
    rw [hπ₂_prod, Measure.map_map (WithLp.measurable_toLp 2 _)
      MeasurableEquiv.finTwoArrow.symm.measurable]
  have hφ0 (p : ℝ × ℝ) : (φ p) 0 = p.1 := by simp [φ]
  have hφ1 (p : ℝ × ℝ) : (φ p) 1 = p.2 := by simp [φ]
  have hρ_cent : IsCenteredMeasure ρ := by
    refine ⟨hρ_prob, hρ_lc.integrable_id, ?_⟩
    apply ext_inner_right ℝ
    intro w
    rw [inner_zero_left, real_inner_comm]
    change innerSL ℝ w (∫ x : EuclideanSpace ℝ (Fin 2), id x ∂ρ) = 0
    rw [← (innerSL ℝ w).integral_comp_comm hρ_lc.integrable_id]
    simp only [innerSL_apply_apply, id_eq]
    rw [hρ_map, integral_map hφ_meas.aemeasurable (by fun_prop)]
    have hexp (p : ℝ × ℝ) : ⟪w, φ p⟫ = (w 0 * p.1) * 1 + 1 * (w 1 * p.2) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two, hφ0, hφ1]
      simp [mul_comm]
    simp_rw [hexp]
    have hi1 : Integrable (fun p : ℝ × ℝ ↦ (w 0 * p.1) * (1 : ℝ)) (μ₁.prod μ₁) :=
      (hint_id₁.const_mul (w 0)).mul_prod (integrable_const 1)
    have hi2 : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * (w 1 * p.2)) (μ₁.prod μ₁) :=
      (integrable_const 1).mul_prod (hint_id₁.const_mul (w 1))
    rw [integral_add hi1 hi2,
      integral_prod_mul (f := fun t : ℝ ↦ w 0 * t) (g := fun _ : ℝ ↦ (1 : ℝ)),
      integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ w 1 * t),
      integral_const_mul, integral_const_mul, hm1_zero]
    ring
  have hρ_iso : IsProbIsotropicMeasure ρ := by
    refine ⟨hρ_cent, by simpa using hρ_lc.memLp_id_nat 2, fun v ↦ ?_⟩
    rw [hρ_map, integral_map hφ_meas.aemeasurable (by fun_prop)]
    have hexp (p : ℝ × ℝ) : ⟪φ p, v⟫ ^ 2 =
        ((v 0 ^ 2 * p.1 ^ 2) * 1 + (2 * v 0 * v 1 * p.1) * p.2) + 1 * (v 1 ^ 2 * p.2 ^ 2) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two, hφ0, hφ1]
      simp
      ring
    simp_rw [hexp]
    have ha : Integrable (fun p : ℝ × ℝ ↦ (v 0 ^ 2 * p.1 ^ 2) * (1 : ℝ)) (μ₁.prod μ₁) :=
      (hint_sq₁.const_mul (v 0 ^ 2)).mul_prod (integrable_const 1)
    have hb : Integrable (fun p : ℝ × ℝ ↦ (2 * v 0 * v 1 * p.1) * p.2) (μ₁.prod μ₁) :=
      (hint_id₁.const_mul (2 * v 0 * v 1)).mul_prod hint_id₁
    have hc : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * (v 1 ^ 2 * p.2 ^ 2)) (μ₁.prod μ₁) :=
      (integrable_const 1).mul_prod (hint_sq₁.const_mul (v 1 ^ 2))
    have hab : Integrable (fun p : ℝ × ℝ ↦
        (v 0 ^ 2 * p.1 ^ 2) * (1 : ℝ) + (2 * v 0 * v 1 * p.1) * p.2) (μ₁.prod μ₁) := ha.add hb
    rw [integral_add hab hc, integral_add ha hb,
      integral_prod_mul (f := fun t : ℝ ↦ v 0 ^ 2 * t ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ)),
      integral_prod_mul (f := fun t : ℝ ↦ 2 * v 0 * v 1 * t) (g := fun t : ℝ ↦ t),
      integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ v 1 ^ 2 * t ^ 2),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
      hm1_zero, hm2_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  exact hpc_le.trans (le_klsConstantSq hρ_lc hρ_iso)

private lemma integrable_and_integral_symmDirac {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (a b : E) (g : E → F) :
    Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) ∧
      ∫ x, g x ∂((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) =
        (1 / 2 : ℝ) • g a + (1 / 2 : ℝ) • g b := by
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac a) := ⟨by simp⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := ⟨by simp⟩
  have hi1 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac a) :=
    (integrable_dirac (a := a) (by simp)).smul_measure (by simp)
  have hi2 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
    (integrable_dirac (a := b) (by simp)).smul_measure (by simp)
  refine ⟨hi1.add_measure hi2, ?_⟩
  rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
  rw [hhalf]

/-- **Sharpness of `IsLogConcaveMeasure` in KLS**: on `EuclideanSpace ℝ (Fin 1)`, the symmetric
Rademacher law $\mu = \frac{1}{2}\delta_{e_0} + \frac{1}{2}\delta_{-e_0}$ is negation-invariant and
probabilistically isotropic (`IsProbIsotropicMeasure μ`), yet satisfies no finite Poincaré
inequality (`μ.poincareConstant = ⊤`). Hence `IsLogConcaveMeasure` cannot be omitted when bounding
`poincareConstant` over probabilistically isotropic measures. -/
theorem exists_isProbIsotropicMeasure_poincareConstant_eq_top :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 1)),
      μ.IsNegInvariant ∧ IsProbIsotropicMeasure μ ∧ μ.poincareConstant = ⊤ := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀)
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  have hneg : μ.IsNegInvariant := ⟨by
    change Measure.map Neg.neg μ = μ
    ext s hs
    rw [Measure.map_apply measurable_neg hs]
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ (measurable_neg hs)]
    by_cases h1 : e₀ ∈ s <;> by_cases h2 : -e₀ ∈ s <;>
      simp [h1, h2, add_comm]⟩
  have hiso : IsProbIsotropicMeasure μ := by
    obtain ⟨hid_int, hid_val⟩ := integrable_and_integral_symmDirac e₀ (-e₀)
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ x)
    have hcent : IsCenteredMeasure μ :=
      ⟨hprob, hid_int, by dsimp [μ]; rw [hid_val]; simp⟩
    have hmem2 : MemLp (id : EuclideanSpace ℝ (Fin 1) → _) 2 μ := by
      rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
      exact (integrable_and_integral_symmDirac e₀ (-e₀)
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2)).1
    refine ⟨hcent, hmem2, fun v ↦ ?_⟩
    obtain ⟨_, hval⟩ := integrable_and_integral_symmDirac e₀ (-e₀)
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪x, v⟫ ^ 2)
    dsimp [μ]; rw [hval]
    have hev : ⟪e₀, v⟫ = v 0 := by simp [e₀, PiLp.inner_apply]
    have hnorm : ‖v‖ ^ 2 = (v 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    simp only [inner_neg_left, hev, hnorm, smul_eq_mul]
    ring
  have htop : μ.poincareConstant = ⊤ := by
    rw [Measure.poincareConstant_eq_top_iff]
    intro C hP
    let coord : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hce₀ : coord e₀ = 1 := by simp [coord, e₀]
    have hce₀_neg : coord (-e₀) = -1 := by rw [map_neg, hce₀]
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.smoothTransition (coord x + 1 / 2)
    have hφs : ContDiff ℝ ∞ φ :=
      Real.smoothTransition.contDiff.comp (coord.contDiff.add contDiff_const)
    have hφL : MemLp φ 2 μ :=
      MemLp.of_bound hφs.continuous.aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by
          dsimp [φ]
          rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
          exact Real.smoothTransition.le_one _)
    have hfd_pos : fderiv ℝ φ e₀ = 0 := by
      have hev : φ =ᶠ[𝓝 e₀] fun _ ↦ (1 : ℝ) := by
        have hop : IsOpen {x : EuclideanSpace ℝ (Fin 1) | (1 / 2 : ℝ) < coord x} :=
          isOpen_lt continuous_const coord.continuous
        have hmem : e₀ ∈ {x : EuclideanSpace ℝ (Fin 1) | (1 / 2 : ℝ) < coord x} := by
          simp only [mem_ofPred_eq, hce₀]; norm_num
        filter_upwards [hop.mem_nhds hmem] with x hx
        change (1 / 2 : ℝ) < coord x at hx
        exact Real.smoothTransition.one_of_one_le (by linarith)
      exact hev.fderiv_eq.trans (fderiv_const_apply (1 : ℝ))
    have hfd_neg : fderiv ℝ φ (-e₀) = 0 := by
      have hev : φ =ᶠ[𝓝 (-e₀)] fun _ ↦ (0 : ℝ) := by
        have hop : IsOpen {x : EuclideanSpace ℝ (Fin 1) | coord x < -(1 / 2 : ℝ)} :=
          isOpen_lt coord.continuous continuous_const
        have hmem : -e₀ ∈ {x : EuclideanSpace ℝ (Fin 1) | coord x < -(1 / 2 : ℝ)} := by
          simp only [mem_ofPred_eq, hce₀_neg]; norm_num
        filter_upwards [hop.mem_nhds hmem] with x hx
        change coord x < -(1 / 2 : ℝ) at hx
        exact Real.smoothTransition.zero_of_nonpos (by linarith)
      exact hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
    have hfdL : MemLp (fun x ↦ ‖fderiv ℝ φ x‖) 2 μ := by
      rw [memLp_two_iff_integrable_sq_norm
        ((hφs.continuous_fderiv (by simp)).norm.aestronglyMeasurable)]
      exact (integrable_and_integral_symmDirac e₀ (-e₀)
        (fun x ↦ ‖‖fderiv ℝ φ x‖‖ ^ 2)).1
    have hpoinc := hP.apply φ hφs hφL hfdL
    obtain ⟨_, hgrad_val⟩ := integrable_and_integral_symmDirac e₀ (-e₀)
      (fun x ↦ ‖fderiv ℝ φ x‖ ^ 2)
    dsimp [μ] at hpoinc
    rw [hgrad_val, hfd_pos, hfd_neg] at hpoinc
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, smul_zero,
      add_zero, mul_zero] at hpoinc
    rw [variance_eq_sub hφL] at hpoinc
    simp only [Pi.pow_apply] at hpoinc
    obtain ⟨_, hm1⟩ := integrable_and_integral_symmDirac e₀ (-e₀) φ
    obtain ⟨_, hm2⟩ := integrable_and_integral_symmDirac e₀ (-e₀) (fun x ↦ φ x ^ 2)
    have hφ_pos : φ e₀ = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [hce₀]; norm_num)
    have hφ_neg : φ (-e₀) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by rw [hce₀_neg]; norm_num)
    rw [hm1, hm2, hφ_pos, hφ_neg] at hpoinc
    simp only [smul_eq_mul] at hpoinc
    norm_num at hpoinc
  exact ⟨μ, hneg, hiso, htop⟩

/-- **Sharpness of `IsProbIsotropicMeasure` in KLS**: in every positive dimension $m \ge 1$, the
supremum of `μ.poincareConstant` over centered log-concave probability measures
(`IsLogConcaveMeasure` and `IsCenteredMeasure`, without unit covariance `IsProbIsotropicMeasure`)
is `⊤`. -/
theorem iSup_poincareConstant_isLogConcave_isCentered_eq_top {m : ℕ} (hm : 1 ≤ m) :
    (⨆ (μ : Measure (EuclideanSpace ℝ (Fin m))) (_ : IsLogConcaveMeasure μ)
      (_ : IsCenteredMeasure μ), μ.poincareConstant) = ⊤ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  set S := ⨆ (μ : Measure (EuclideanSpace ℝ (Fin m))) (_ : IsLogConcaveMeasure μ)
    (_ : IsCenteredMeasure μ), μ.poincareConstant
  by_contra hne
  have hS_fin : S < ⊤ := lt_top_iff_ne_top.mpr hne
  set r : ℝ := S.toReal + 1
  have hr_pos : 0 < r := by positivity
  set a : ℝ := Real.sqrt r
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hr_pos
  let L : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun x ↦ a • x
      invFun := fun x ↦ a⁻¹ • x
      map_add' := fun x y ↦ smul_add a x y
      map_smul' := fun c x ↦ smul_comm a c x
      left_inv := fun x ↦ by simp [smul_smul, inv_mul_cancel₀ ha_pos.ne']
      right_inv := fun x ↦ by simp [smul_smul, mul_inv_cancel₀ ha_pos.ne'] }
  let γm : Measure (EuclideanSpace ℝ (Fin m)) := stdGaussian (EuclideanSpace ℝ (Fin m))
  let μa : Measure (EuclideanSpace ℝ (Fin m)) := γm.map L
  have hlc_a : IsLogConcaveMeasure μa := (isLogConcaveMeasure_stdGaussian _).map_linearEquiv L
  have hcent_a : IsCenteredMeasure μa :=
    (isProbIsotropicMeasure_stdGaussian _).isCenteredMeasure.map_linearMap L.toLinearMap
  have hle_S : μa.poincareConstant ≤ S :=
    le_iSup_of_le μa (le_iSup_of_le hlc_a (le_iSup_of_le hcent_a le_rfl))
  have hr_le : ENNReal.ofReal r ≤ μa.poincareConstant := by
    refine Measure.le_poincareConstant fun C hP ↦ ?_
    have hmap_eq : μa = γm.map (fun x ↦ a • x) := rfl
    rw [hmap_eq] at hP
    have hback := hP.map_smul (a := a⁻¹)
    have hid_map :
        (γm.map (fun x : EuclideanSpace ℝ (Fin m) ↦ a • x)).map (fun x ↦ a⁻¹ • x) = γm := by
      rw [Measure.map_map (measurable_const_smul a⁻¹) (measurable_const_smul a)]
      have hcomp :
          ((fun x : EuclideanSpace ℝ (Fin m) ↦ a⁻¹ • x) ∘ fun x ↦ a • x) = id := by
        ext x; simp [Function.comp_apply, smul_smul, inv_mul_cancel₀ ha_pos.ne']
      rw [hcomp, Measure.map_id]
    rw [hid_map] at hback
    have h1 : (1 : ℝ) ≤ a⁻¹ ^ 2 * (C : ℝ) :=
      (TauCeti.Probability.poincareInequality_stdGaussian_iff _).mp hback
    have hrC : r ≤ (C : ℝ) := by
      have ha2 : a ^ 2 = r := Real.sq_sqrt hr_pos.le
      have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
      rw [mul_one, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha_pos.ne', one_pow, one_mul,
        ha2] at hmul
      exact hmul
    exact (ENNReal.ofReal_le_ofReal hrC).trans_eq ENNReal.ofReal_coe_nnreal
  have hcontra : ENNReal.ofReal (S.toReal + 1) ≤ S := hr_le.trans hle_S
  have hgt : S < ENNReal.ofReal (S.toReal + 1) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hS_fin.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  exact not_lt_of_ge hcontra hgt

end KLSSharpness

end MeasureTheory
