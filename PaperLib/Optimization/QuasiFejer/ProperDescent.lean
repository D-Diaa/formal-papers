/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Module.Basic

import PaperLib.Optimization.QuasiFejer.QuasiFejer
import Mathlib.Analysis.PSeries

/-!
# Proper-Space Quasi-Fejér Descent Convergence

Reusable convergence theory for deterministic quasi-Fejér descent recurrences on proper metric
spaces and proper normed additive commutative groups, building on the deterministic Robbins–Siegmund
recurrence theorems re-exported by `PaperLib.Optimization.QuasiFejer.QuasiFejer`:

1. **Subsequence extraction and cluster-point convergence**: extraction of a strictly increasing
   vanishing subsequence from `¬ Summable a` and `Summable (fun t ↦ a t * g t)`
   (`Optimization.exists_strictMono_tendsto_zero_of_summable_mul`), and full-sequence convergence
   from any quasi-Fejér cluster point (`Optimization.tendsto_of_subseq_tendsto_of_quasiFejer`).
2. **Global descent convergence on proper spaces**: global convergence of continuous-objective
   quasi-Fejér descent iterates to a global minimizer on any proper metric space
   (`Optimization.tendsto_of_quasiFejer_descent`), together with its squared-norm specialization on
   proper normed additive commutative groups
   (`Optimization.tendsto_of_quasiFejer_norm_sq_descent`).
3. **Concrete `[Nontrivial]` witnesses and sharpness counterexamples**: explicit positive witnesses
   for `f(z) = z ^ 2` on `ℝ` (`Optimization.quasiFejer_descent_real_sq_witness`) and on arbitrary
   nontrivial proper normed additive commutative groups
   (`Optimization.exists_quasiFejer_norm_sq_descent_witness`), together with sharpness
   counterexamples showing failure of convergence when `¬ Summable a` is dropped
   (`Optimization.quasiFejer_sharpness_summable_step_weights`), when `Summable c` is dropped via
   bounded oscillation with `c t → 0`
   (`Optimization.quasiFejer_sharpness_oscillating_nonsummable_error`) or unbounded divergence
   (`Optimization.quasiFejer_sharpness_divergent_nonsummable_error`), and when `Summable b` is
   dropped (`Optimization.quasiFejer_sharpness_nonsummable_mult_error`).

## Main declarations

- `Optimization.exists_strictMono_tendsto_zero_of_summable_mul`
- `Optimization.tendsto_of_subseq_tendsto_of_quasiFejer`
- `Optimization.tendsto_of_quasiFejer_descent`
- `Optimization.tendsto_of_quasiFejer_norm_sq_descent`
- `Optimization.quasiFejer_descent_real_sq_witness`
- `Optimization.exists_quasiFejer_norm_sq_descent_witness`
- `Optimization.quasiFejer_sharpness_summable_step_weights`
- `Optimization.quasiFejer_sharpness_oscillating_nonsummable_error`
- `Optimization.quasiFejer_sharpness_divergent_nonsummable_error`
- `Optimization.quasiFejer_sharpness_nonsummable_mult_error`
-/

public section

open Filter Finset Metric Set
open scoped Topology

namespace Optimization

/-! ### 1. Vanishing Subsequences and Cluster-Point Convergence -/

section ProperSpaceDescent

/-- **Vanishing subsequence from non-summable weights**: if `a, g : ℕ → ℝ` are pointwise
nonnegative, `¬ Summable a`, and `Summable (fun t ↦ a t * g t)`, then there exists a strictly
increasing index map `φ : ℕ → ℕ` such that `Tendsto (g ∘ φ) atTop (𝓝 0)`. -/
theorem exists_strictMono_tendsto_zero_of_summable_mul {a g : ℕ → ℝ}
    (ha : ∀ t, 0 ≤ a t) (hg : ∀ t, 0 ≤ g t)
    (ha_nsum : ¬ Summable a) (hag_sum : Summable (fun t ↦ a t * g t)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 0) := by
  have hsmall : ∀ (ε : ℝ), 0 < ε → ∀ N : ℕ, ∃ t ≥ N, g t < ε := by
    intro ε hε N
    by_contra h
    push Not at h
    have htail_sum : Summable (fun t ↦ a (t + N)) := by
      have hrhs_sum : Summable (fun t ↦ ε⁻¹ * (a (t + N) * g (t + N))) :=
        ((summable_nat_add_iff N).mpr hag_sum).mul_left ε⁻¹
      refine Summable.of_nonneg_of_le (fun t ↦ ha (t + N)) (fun t ↦ ?_) hrhs_sum
      have hεg : ε ≤ g (t + N) := h (t + N) (Nat.le_add_left N t)
      have hmul : ε * a (t + N) ≤ a (t + N) * g (t + N) := by
        nlinarith [ha (t + N)]
      calc a (t + N)
          = ε⁻¹ * (ε * a (t + N)) := by field_simp [hε.ne']
        _ ≤ ε⁻¹ * (a (t + N) * g (t + N)) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hε.le)
    exact ha_nsum ((summable_nat_add_iff N).mp htail_sum)
  let step : ℕ → ℕ → ℕ := fun k m ↦ (hsmall (1 / ((k : ℝ) + 1)) (by positivity) m).choose
  have hstep_ge : ∀ k m, m ≤ step k m := fun k m ↦
    (hsmall (1 / ((k : ℝ) + 1)) (by positivity) m).choose_spec.1
  have hstep_lt : ∀ k m, g (step k m) < 1 / ((k : ℝ) + 1) := fun k m ↦
    (hsmall (1 / ((k : ℝ) + 1)) (by positivity) m).choose_spec.2
  let φ : ℕ → ℕ := Nat.rec (step 0 0) (fun k prev ↦ step (k + 1) (prev + 1))
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hstep_ge (k + 1) (φ k + 1))
  have hφ_lt : ∀ k, g (φ k) ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    cases k with
    | zero => exact (hstep_lt 0 0).le
    | succ k => exact (hstep_lt (k + 1) (φ k + 1)).le
  exact ⟨φ, hφ_mono,
    squeeze_zero (fun k ↦ hg (φ k)) hφ_lt tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- **Full-sequence convergence from a quasi-Fejér cluster point**: in a pseudometric space `E`,
if `b, c : ℕ → ℝ` are nonnegative and summable, `x : ℕ → E` satisfies
`dist (x (t + 1)) xStar ^ 2 ≤ (1 + b t) * dist (x t) xStar ^ 2 + c t` for all `t`, and some
subsequence `x ∘ φ` (`Tendsto φ atTop atTop`) converges to `xStar`, then the full sequence `x`
converges to `xStar`. -/
theorem tendsto_of_subseq_tendsto_of_quasiFejer {E : Type*} [PseudoMetricSpace E]
    {x : ℕ → E} {xStar : E} {b c : ℕ → ℝ}
    (hb : ∀ t, 0 ≤ b t) (hc : ∀ t, 0 ≤ c t) (hb_sum : Summable b) (hc_sum : Summable c)
    (hrec : ∀ t, dist (x (t + 1)) xStar ^ 2 ≤ (1 + b t) * dist (x t) xStar ^ 2 + c t)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (hsub : Tendsto (x ∘ φ) atTop (𝓝 xStar)) :
    Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨L, -, hL⟩ := robbins_siegmund_exists_tendsto
    (fun t ↦ sq_nonneg (dist (x t) xStar)) hb (fun _ ↦ le_rfl) hc
    (fun t ↦ by simpa only [sub_zero] using hrec t) hb_sum hc_sum
  have hcomp : Tendsto (fun k ↦ dist (x (φ k)) xStar ^ 2) atTop (𝓝 L) := hL.comp hφ
  have hdist_sub : Tendsto (fun k ↦ dist (x (φ k)) xStar) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hsub
  have hzero : Tendsto (fun k ↦ dist (x (φ k)) xStar ^ 2) atTop (𝓝 (0 ^ 2)) :=
    hdist_sub.pow 2
  have hL0 : L = 0 := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      tendsto_nhds_unique hcomp hzero
  have hsq_zero : Tendsto (fun t ↦ dist (x t) xStar ^ 2) atTop (𝓝 0) := hL0 ▸ hL
  have hdist_zero : Tendsto (fun t ↦ dist (x t) xStar) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun t ↦ Real.sqrt (dist (x t) xStar ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun t ↦ Real.sqrt_sq dist_nonneg
  exact tendsto_iff_dist_tendsto_zero.mpr hdist_zero

/-! ### 2. Global Descent Convergence on Proper Metric Spaces -/

/-- **Quasi-Fejér descent convergence on proper metric spaces**: let `f : E → ℝ` be continuous on
a proper metric space `E` with a global minimizer, and let `x : ℕ → E` and `a, b, c : ℕ → ℝ`
satisfy `0 ≤ a t`, `0 ≤ b t`, `0 ≤ c t`, `¬ Summable a`, `Summable b`, `Summable c`, and
`dist (x (t + 1)) xStar ^ 2 ≤ (1 + b t) * dist (x t) xStar ^ 2 - a t * (f (x t) - f xStar) + c t`
for every global minimizer `xStar` and every `t`. Then `x` converges to a global minimizer of
`f`. -/
theorem tendsto_of_quasiFejer_descent {E : Type*} [MetricSpace E] [ProperSpace E]
    {f : E → ℝ} (hf : Continuous f) (hmin : ∃ x₀ : E, IsMinOn f Set.univ x₀)
    {x : ℕ → E} {a b c : ℕ → ℝ}
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hc : ∀ t, 0 ≤ c t)
    (ha_nsum : ¬ Summable a) (hb_sum : Summable b) (hc_sum : Summable c)
    (hrec : ∀ xStar : E, IsMinOn f Set.univ xStar → ∀ t,
      dist (x (t + 1)) xStar ^ 2 ≤
        (1 + b t) * dist (x t) xStar ^ 2 - a t * (f (x t) - f xStar) + c t) :
    ∃ xStar : E, IsMinOn f Set.univ xStar ∧ Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨x₀, hx₀⟩ := hmin
  have hg_nonneg : ∀ t, 0 ≤ f (x t) - f x₀ := fun t ↦ sub_nonneg.mpr (hx₀ (mem_univ (x t)))
  have he_nonneg : ∀ t, 0 ≤ a t * (f (x t) - f x₀) := fun t ↦ mul_nonneg (ha t) (hg_nonneg t)
  obtain ⟨hbdd, hag_sum, -, -⟩ := robbins_siegmund_deterministic
    (fun t ↦ sq_nonneg (dist (x t) x₀)) hb he_nonneg hc (hrec x₀ hx₀) hb_sum hc_sum
  obtain ⟨φ, hφ, hgap_lim⟩ :=
    exists_strictMono_tendsto_zero_of_summable_mul ha hg_nonneg ha_nsum hag_sum
  obtain ⟨R, hR⟩ := hbdd
  let r : ℝ := Real.sqrt (max R 0)
  have hball : ∀ t, x t ∈ closedBall x₀ r := fun t ↦ by
    rw [mem_closedBall]
    have hsq : dist (x t) x₀ ^ 2 ≤ max R 0 := (hR (mem_range_self t)).trans (le_max_left R 0)
    calc dist (x t) x₀
        = Real.sqrt (dist (x t) x₀ ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (max R 0) := Real.sqrt_le_sqrt hsq
  have hcomp : IsCompact (closedBall x₀ r) := isCompact_closedBall x₀ r
  obtain ⟨xStar, -, ψ, hψ, hxψ⟩ :=
    hcomp.tendsto_subseq (x := fun k ↦ x (φ k)) fun k ↦ hball (φ k)
  have hxStar_min : IsMinOn f Set.univ xStar := by
    have hf_sub : Tendsto (fun m ↦ f (x (φ (ψ m)))) atTop (𝓝 (f xStar)) :=
      (hf.tendsto xStar).comp hxψ
    have hf_lim0 : Tendsto (fun k ↦ f (x (φ k))) atTop (𝓝 (f x₀)) := by
      have hadd : Tendsto (fun k ↦ (f (x (φ k)) - f x₀) + f x₀) atTop (𝓝 (0 + f x₀)) :=
        hgap_lim.add_const (f x₀)
      rw [zero_add] at hadd
      exact hadd.congr fun k ↦ sub_add_cancel _ _
    have hf_comp : Tendsto (fun m ↦ f (x (φ (ψ m)))) atTop (𝓝 (f x₀)) :=
      hf_lim0.comp hψ.tendsto_atTop
    have hf_eq : f xStar = f x₀ := tendsto_nhds_unique hf_sub hf_comp
    intro y hy
    rw [hf_eq]
    exact hx₀ hy
  have hrec_star : ∀ t, dist (x (t + 1)) xStar ^ 2 ≤ (1 + b t) * dist (x t) xStar ^ 2 + c t :=
    fun t ↦ by
      have hnonneg : 0 ≤ a t * (f (x t) - f xStar) :=
        mul_nonneg (ha t) (sub_nonneg.mpr (hxStar_min (mem_univ (x t))))
      linarith [hrec xStar hxStar_min t]
  exact ⟨xStar, hxStar_min,
    tendsto_of_subseq_tendsto_of_quasiFejer hb hc hb_sum hc_sum hrec_star
      (hφ.comp hψ).tendsto_atTop hxψ⟩

/-- **Normed-group quasi-Fejér descent convergence**: specialization of
`Optimization.tendsto_of_quasiFejer_descent` to proper normed additive commutative groups using
squared norms `‖x t - xStar‖ ^ 2`. -/
theorem tendsto_of_quasiFejer_norm_sq_descent {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {f : E → ℝ} (hf : Continuous f) (hmin : ∃ x₀ : E, IsMinOn f Set.univ x₀)
    {x : ℕ → E} {a b c : ℕ → ℝ}
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hc : ∀ t, 0 ≤ c t)
    (ha_nsum : ¬ Summable a) (hb_sum : Summable b) (hc_sum : Summable c)
    (hrec : ∀ xStar : E, IsMinOn f Set.univ xStar → ∀ t,
      ‖x (t + 1) - xStar‖ ^ 2 ≤
        (1 + b t) * ‖x t - xStar‖ ^ 2 - a t * (f (x t) - f xStar) + c t) :
    ∃ xStar : E, IsMinOn f Set.univ xStar ∧ Tendsto x atTop (𝓝 xStar) :=
  tendsto_of_quasiFejer_descent hf hmin ha hb hc ha_nsum hb_sum hc_sum (by
    simpa only [dist_eq_norm] using hrec)

end ProperSpaceDescent

/-! ### 3. Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

private lemma isMinOn_real_sq_iff {xStar : ℝ} :
    IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ xStar ↔ xStar = 0 := by
  constructor
  · intro hmin
    have h0 : xStar ^ 2 ≤ (0 : ℝ) ^ 2 := hmin (mem_univ 0)
    nlinarith [sq_nonneg xStar]
  · rintro rfl z _
    change (0 : ℝ) ^ 2 ≤ z ^ 2
    rw [zero_pow two_ne_zero]
    exact sq_nonneg z

private lemma not_summable_one_div_nat_add_one :
    ¬ Summable (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 1)) := by
  exact_mod_cast mt (summable_nat_add_iff 1).mp Real.not_summable_one_div_natCast

private lemma not_summable_one_div_nat_add_two :
    ¬ Summable (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 2)) := by
  intro hsum
  have h1 : Summable (fun t : ℕ ↦ (1 : ℝ) / (((t + 1 : ℕ) : ℝ) + 1)) := by
    refine hsum.congr fun t ↦ ?_
    push_cast
    ring
  exact not_summable_one_div_nat_add_one ((summable_nat_add_iff 1).mp h1)

private lemma summable_half_pow_succ :
    Summable (fun t : ℕ ↦ (2⁻¹ : ℝ) ^ (t + 1)) := by
  simpa only [one_div, pow_succ] using summable_geometric_two.mul_right (2⁻¹ : ℝ)

private lemma summable_half_pow :
    Summable (fun t : ℕ ↦ (2⁻¹ : ℝ) ^ t) := by
  simpa only [one_div] using summable_geometric_two

/-- **Positive quasi-Fejér descent witness on `ℝ`**: for `f(z) = z ^ 2`, the trajectory
`x t = 2⁻ᵗ`, step weights `a t = 1 / (t + 2)`, and geometric perturbations
`b t = c t = 2⁻⁽ᵗ⁺¹⁾` jointly satisfy all hypotheses of
`Optimization.tendsto_of_quasiFejer_descent` with strict positivity of `a, b, c`, non-constant
iterates (`x 0 ≠ x 1`), and convergence to the global minimizer `0`. -/
theorem quasiFejer_descent_real_sq_witness :
    Continuous (fun z : ℝ ↦ z ^ 2) ∧
      (∃ x₀ : ℝ, IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ x₀) ∧
      (∀ t : ℕ, 0 < (1 : ℝ) / ((t : ℝ) + 2)) ∧
      (∀ t : ℕ, 0 < (2⁻¹ : ℝ) ^ (t + 1)) ∧
      (∀ t : ℕ, 0 < (2⁻¹ : ℝ) ^ (t + 1)) ∧
      ¬ Summable (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 2)) ∧
      Summable (fun t : ℕ ↦ (2⁻¹ : ℝ) ^ (t + 1)) ∧
      Summable (fun t : ℕ ↦ (2⁻¹ : ℝ) ^ (t + 1)) ∧
      (∀ xStar : ℝ, IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ xStar →
        ∀ t : ℕ, dist ((2⁻¹ : ℝ) ^ (t + 1)) xStar ^ 2 ≤
          (1 + (2⁻¹ : ℝ) ^ (t + 1)) * dist ((2⁻¹ : ℝ) ^ t) xStar ^ 2 -
            (1 / ((t : ℝ) + 2)) * (((2⁻¹ : ℝ) ^ t) ^ 2 - xStar ^ 2) + (2⁻¹ : ℝ) ^ (t + 1)) ∧
      (2⁻¹ : ℝ) ^ 0 ≠ (2⁻¹ : ℝ) ^ 1 ∧
      IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ 0 ∧
      Tendsto (fun t : ℕ ↦ (2⁻¹ : ℝ) ^ t) atTop (𝓝 0) := by
  have hcont : Continuous (fun z : ℝ ↦ z ^ 2) := continuous_pow 2
  have hmin0 : IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ 0 := isMinOn_real_sq_iff.mpr rfl
  have ha_pos : ∀ t : ℕ, 0 < (1 : ℝ) / ((t : ℝ) + 2) := fun t ↦ by positivity
  have hb_pos : ∀ t : ℕ, 0 < (2⁻¹ : ℝ) ^ (t + 1) := fun t ↦ by positivity
  have ha_nsum : ¬ Summable (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 2)) :=
    not_summable_one_div_nat_add_two
  have hb_sum : Summable (fun t : ℕ ↦ (2⁻¹ : ℝ) ^ (t + 1)) := summable_half_pow_succ
  have hrec : ∀ xStar : ℝ, IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ xStar →
      ∀ t : ℕ, dist ((2⁻¹ : ℝ) ^ (t + 1)) xStar ^ 2 ≤
        (1 + (2⁻¹ : ℝ) ^ (t + 1)) * dist ((2⁻¹ : ℝ) ^ t) xStar ^ 2 -
          (1 / ((t : ℝ) + 2)) * (((2⁻¹ : ℝ) ^ t) ^ 2 - xStar ^ 2) + (2⁻¹ : ℝ) ^ (t + 1) := by
    intro xStar hxStar t
    rw [isMinOn_real_sq_iff.mp hxStar]
    simp only [dist_zero_right, Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, sub_zero]
    have ha_le : (1 : ℝ) / ((t : ℝ) + 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hpow_nn : 0 ≤ ((2⁻¹ : ℝ) ^ t) ^ 2 := sq_nonneg _
    have hstep : ((2⁻¹ : ℝ) ^ (t + 1)) ^ 2 = (1 / 4 : ℝ) * ((2⁻¹ : ℝ) ^ t) ^ 2 := by
      rw [pow_succ]
      ring
    nlinarith [hb_pos t]
  obtain ⟨xStar, hxStar, hlim⟩ := tendsto_of_quasiFejer_descent hcont ⟨0, hmin0⟩
    (fun t ↦ (ha_pos t).le) (fun t ↦ (hb_pos t).le) (fun t ↦ (hb_pos t).le)
    ha_nsum hb_sum hb_sum hrec
  rw [isMinOn_real_sq_iff.mp hxStar] at hlim
  exact ⟨hcont, ⟨0, hmin0⟩, ha_pos, hb_pos, hb_pos, ha_nsum, hb_sum, hb_sum, hrec,
    by norm_num, hmin0, hlim⟩

/-- **Nontrivial normed-group quasi-Fejér witness**: on any nontrivial proper normed additive
commutative group `E`, taking `f z = ‖z‖ ^ 2`, a nonzero vector `v ≠ 0`, `x t = 2⁻ᵗ • v`,
`a t = 1 / (t + 2)`, and `b t = c t = 2⁻⁽ᵗ⁺¹⁾` yields an active non-constant trajectory satisfying
all hypotheses of `Optimization.tendsto_of_quasiFejer_norm_sq_descent` and converging to `0`. -/
theorem exists_quasiFejer_norm_sq_descent_witness {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E] :
    ∃ (f : E → ℝ) (x : ℕ → E) (a b c : ℕ → ℝ),
      Continuous f ∧
        (∃ x₀ : E, IsMinOn f Set.univ x₀) ∧
        (∀ t, 0 < a t) ∧
        (∀ t, 0 < b t) ∧
        (∀ t, 0 < c t) ∧
        ¬ Summable a ∧
        Summable b ∧
        Summable c ∧
        (∀ xStar : E, IsMinOn f Set.univ xStar →
          ∀ t, ‖x (t + 1) - xStar‖ ^ 2 ≤
            (1 + b t) * ‖x t - xStar‖ ^ 2 - a t * (f (x t) - f xStar) + c t) ∧
        x 0 ≠ x 1 ∧
        IsMinOn f Set.univ 0 ∧
        Tendsto x atTop (𝓝 0) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let f : E → ℝ := fun z ↦ ‖z‖ ^ 2
  let x : ℕ → E := fun t ↦ (2⁻¹ : ℝ) ^ t • v
  let a : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 2)
  let b : ℕ → ℝ := fun t ↦ (2⁻¹ : ℝ) ^ (t + 1)
  let c : ℕ → ℝ := fun t ↦ (2⁻¹ : ℝ) ^ (t + 1)
  have hmin_iff : ∀ xStar : E, IsMinOn f Set.univ xStar ↔ xStar = 0 := fun xStar ↦ by
    constructor
    · intro hmin
      have h0 : ‖xStar‖ ^ 2 ≤ ‖(0 : E)‖ ^ 2 := hmin (mem_univ 0)
      rw [norm_zero, zero_pow two_ne_zero] at h0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))
    · rintro rfl z _
      change ‖(0 : E)‖ ^ 2 ≤ ‖z‖ ^ 2
      rw [norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
  have hcont : Continuous f := continuous_norm.pow 2
  have hmin0 : IsMinOn f Set.univ 0 := (hmin_iff 0).mpr rfl
  have ha_pos : ∀ t, 0 < a t := fun t ↦ by positivity
  have hb_pos : ∀ t, 0 < b t := fun t ↦ by positivity
  have ha_nsum : ¬ Summable a := not_summable_one_div_nat_add_two
  have hb_sum : Summable b := summable_half_pow_succ
  have hrec : ∀ xStar : E, IsMinOn f Set.univ xStar →
      ∀ t, ‖x (t + 1) - xStar‖ ^ 2 ≤
        (1 + b t) * ‖x t - xStar‖ ^ 2 - a t * (f (x t) - f xStar) + c t := by
    intro xStar hxStar t
    rw [(hmin_iff xStar).mp hxStar]
    simp only [sub_zero, f, norm_zero, zero_pow two_ne_zero]
    have ha_le : a t ≤ 1 / 2 := by
      dsimp [a]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hnorm_t : ‖x t‖ ^ 2 = ((2⁻¹ : ℝ) ^ t * ‖v‖) ^ 2 := by
      simp [x, norm_smul]
    have hnorm_succ : ‖x (t + 1)‖ ^ 2 = (1 / 4 : ℝ) * ‖x t‖ ^ 2 := by
      have hs : ‖x (t + 1)‖ = 2⁻¹ * ‖x t‖ := by
        simp [x, pow_succ', mul_smul, norm_smul]
        ring
      rw [hs]
      ring
    have hnn : 0 ≤ ‖x t‖ ^ 2 := sq_nonneg _
    nlinarith [hb_pos t]
  have hx01 : x 0 ≠ x 1 := by
    intro heq
    have hnorm := congrArg norm heq
    simp only [x, pow_zero, one_smul, pow_one, norm_smul] at hnorm
    have hinv : ‖(2⁻¹ : ℝ)‖ = 2⁻¹ := by norm_num
    rw [hinv] at hnorm
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    linarith
  obtain ⟨xStar, hxStar, hlim⟩ := tendsto_of_quasiFejer_norm_sq_descent hcont ⟨0, hmin0⟩
    (fun t ↦ (ha_pos t).le) (fun t ↦ (hb_pos t).le) (fun t ↦ (hb_pos t).le)
    ha_nsum hb_sum hb_sum hrec
  rw [(hmin_iff xStar).mp hxStar] at hlim
  exact ⟨f, x, a, b, c, hcont, ⟨0, hmin0⟩, ha_pos, hb_pos, hb_pos, ha_nsum, hb_sum, hb_sum,
    hrec, hx01, hmin0, hlim⟩

/-- **Sharpness counterexample for non-summable step weights (`¬ Summable a`)**: for
`f(z) = z ^ 2` on `ℝ`, if `x t = 1 + 2⁻ᵗ`, `a t = 2⁻ᵗ`, `b t = 2⁻⁽ᵗ⁺¹⁾`, and
`c t = 4 * 2⁻ᵗ`, then every hypothesis of `Optimization.tendsto_of_quasiFejer_descent` except
`¬ Summable a` holds, `x` is non-constant (`x 0 ≠ x 1`), stays at distance `≥ 1` from every
minimizer, and fails to converge to any minimizer. -/
theorem quasiFejer_sharpness_summable_step_weights :
    Continuous (fun z : ℝ ↦ z ^ 2) ∧
      (∃ x₀ : ℝ, IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ x₀) ∧
      (∀ t : ℕ, 0 < (2⁻¹ : ℝ) ^ t) ∧
      (∀ t : ℕ, 0 < (2⁻¹ : ℝ) ^ (t + 1)) ∧
      (∀ t : ℕ, 0 < 4 * (2⁻¹ : ℝ) ^ t) ∧
      Summable (fun t : ℕ ↦ (2⁻¹ : ℝ) ^ t) ∧
      Summable (fun t : ℕ ↦ (2⁻¹ : ℝ) ^ (t + 1)) ∧
      Summable (fun t : ℕ ↦ 4 * (2⁻¹ : ℝ) ^ t) ∧
      (∀ xStar : ℝ, IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ xStar →
        ∀ t : ℕ, dist (1 + (2⁻¹ : ℝ) ^ (t + 1)) xStar ^ 2 ≤
          (1 + (2⁻¹ : ℝ) ^ (t + 1)) * dist (1 + (2⁻¹ : ℝ) ^ t) xStar ^ 2 -
            (2⁻¹ : ℝ) ^ t * ((1 + (2⁻¹ : ℝ) ^ t) ^ 2 - xStar ^ 2) + 4 * (2⁻¹ : ℝ) ^ t) ∧
      (1 + (2⁻¹ : ℝ) ^ 0 ≠ 1 + (2⁻¹ : ℝ) ^ 1) ∧
      (∀ xStar : ℝ, IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ xStar →
        ∀ t : ℕ, 1 ≤ dist (1 + (2⁻¹ : ℝ) ^ t) xStar) ∧
      ¬ ∃ xStar : ℝ, IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ xStar ∧
        Tendsto (fun t : ℕ ↦ 1 + (2⁻¹ : ℝ) ^ t) atTop (𝓝 xStar) := by
  have hcont : Continuous (fun z : ℝ ↦ z ^ 2) := continuous_pow 2
  have hmin0 : IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ 0 := isMinOn_real_sq_iff.mpr rfl
  have ha_pos : ∀ t : ℕ, 0 < (2⁻¹ : ℝ) ^ t := fun t ↦ by positivity
  have hb_pos : ∀ t : ℕ, 0 < (2⁻¹ : ℝ) ^ (t + 1) := fun t ↦ by positivity
  have hc_pos : ∀ t : ℕ, 0 < 4 * (2⁻¹ : ℝ) ^ t := fun t ↦ by positivity
  have ha_sum : Summable (fun t : ℕ ↦ (2⁻¹ : ℝ) ^ t) := summable_half_pow
  have hb_sum : Summable (fun t : ℕ ↦ (2⁻¹ : ℝ) ^ (t + 1)) := summable_half_pow_succ
  have hc_sum : Summable (fun t : ℕ ↦ 4 * (2⁻¹ : ℝ) ^ t) := ha_sum.mul_left 4
  have hx_ge : ∀ t : ℕ, 1 ≤ 1 + (2⁻¹ : ℝ) ^ t := fun t ↦ le_add_of_nonneg_right (ha_pos t).le
  have hx_le : ∀ t : ℕ, 1 + (2⁻¹ : ℝ) ^ t ≤ 2 := fun t ↦ by
    have hpow : (2⁻¹ : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hx_anti : ∀ t : ℕ, 1 + (2⁻¹ : ℝ) ^ (t + 1) ≤ 1 + (2⁻¹ : ℝ) ^ t := fun t ↦ by
    rw [pow_succ]
    nlinarith [ha_pos t]
  have hrec : ∀ xStar : ℝ, IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ xStar →
      ∀ t : ℕ, dist (1 + (2⁻¹ : ℝ) ^ (t + 1)) xStar ^ 2 ≤
        (1 + (2⁻¹ : ℝ) ^ (t + 1)) * dist (1 + (2⁻¹ : ℝ) ^ t) xStar ^ 2 -
          (2⁻¹ : ℝ) ^ t * ((1 + (2⁻¹ : ℝ) ^ t) ^ 2 - xStar ^ 2) + 4 * (2⁻¹ : ℝ) ^ t := by
    intro xStar hxStar t
    rw [isMinOn_real_sq_iff.mp hxStar]
    simp only [dist_zero_right, Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, sub_zero]
    have hsq_anti : (1 + (2⁻¹ : ℝ) ^ (t + 1)) ^ 2 ≤ (1 + (2⁻¹ : ℝ) ^ t) ^ 2 :=
      pow_le_pow_left₀ (by linarith [hx_ge (t + 1)]) (hx_anti t) 2
    have hfx_le : (1 + (2⁻¹ : ℝ) ^ t) ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (by linarith [hx_ge t]) (hx_le t) 2
      linarith
    have hcancel : (2⁻¹ : ℝ) ^ t * (1 + (2⁻¹ : ℝ) ^ t) ^ 2 ≤ 4 * (2⁻¹ : ℝ) ^ t := by
      nlinarith [ha_pos t]
    have hbd : 0 ≤ (2⁻¹ : ℝ) ^ (t + 1) * (1 + (2⁻¹ : ℝ) ^ t) ^ 2 :=
      mul_nonneg (hb_pos t).le (sq_nonneg _)
    linarith
  have hdist_ge : ∀ xStar : ℝ, IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ xStar →
      ∀ t : ℕ, 1 ≤ dist (1 + (2⁻¹ : ℝ) ^ t) xStar := by
    intro xStar hxStar t
    rw [isMinOn_real_sq_iff.mp hxStar, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hx_ge t])]
    exact hx_ge t
  have hnot_lim : ¬ ∃ xStar : ℝ, IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ xStar ∧
      Tendsto (fun t : ℕ ↦ 1 + (2⁻¹ : ℝ) ^ t) atTop (𝓝 xStar) := by
    rintro ⟨xStar, hxStar, hlim⟩
    have hpow0 : Tendsto (fun t : ℕ ↦ (2⁻¹ : ℝ) ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlim1 : Tendsto (fun t : ℕ ↦ 1 + (2⁻¹ : ℝ) ^ t) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hpow0
    rw [add_zero] at hlim1
    have hx_eq : xStar = 1 := tendsto_nhds_unique hlim hlim1
    rw [isMinOn_real_sq_iff.mp hxStar] at hx_eq
    norm_num at hx_eq
  exact ⟨hcont, ⟨0, hmin0⟩, ha_pos, hb_pos, hc_pos, ha_sum, hb_sum, hc_sum, hrec,
    by norm_num, hdist_ge, hnot_lim⟩

/-- **Sharpness counterexample for `Summable c` (bounded oscillation with vanishing error)**:
for `f(z) = z ^ 2` on `ℝ`, if `x t = (-1) ^ t`, `a t = c t = 1 / (t + 1)`, and `b t = 2⁻⁽ᵗ⁺¹⁾`,
then every hypothesis of `Optimization.tendsto_of_quasiFejer_descent` except `Summable c` holds,
even `Tendsto c atTop (𝓝 0)` holds, yet `x` oscillates between `1` and `-1` and has no limit. -/
theorem quasiFejer_sharpness_oscillating_nonsummable_error :
    Continuous (fun z : ℝ ↦ z ^ 2) ∧
      (∃ x₀ : ℝ, IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ x₀) ∧
      (∀ t : ℕ, 0 < (1 : ℝ) / ((t : ℝ) + 1)) ∧
      (∀ t : ℕ, 0 < (2⁻¹ : ℝ) ^ (t + 1)) ∧
      (∀ t : ℕ, 0 < (1 : ℝ) / ((t : ℝ) + 1)) ∧
      ¬ Summable (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 1)) ∧
      Summable (fun t : ℕ ↦ (2⁻¹ : ℝ) ^ (t + 1)) ∧
      ¬ Summable (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 1)) ∧
      Tendsto (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 1)) atTop (𝓝 0) ∧
      (∀ xStar : ℝ, IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ xStar →
        ∀ t : ℕ, dist ((-1 : ℝ) ^ (t + 1)) xStar ^ 2 ≤
          (1 + (2⁻¹ : ℝ) ^ (t + 1)) * dist ((-1 : ℝ) ^ t) xStar ^ 2 -
            (1 / ((t : ℝ) + 1)) * (((-1 : ℝ) ^ t) ^ 2 - xStar ^ 2) + 1 / ((t : ℝ) + 1)) ∧
      (∀ t : ℕ, (-1 : ℝ) ^ (2 * t) = 1 ∧ (-1 : ℝ) ^ (2 * t + 1) = -1) ∧
      ¬ ∃ L : ℝ, Tendsto (fun t : ℕ ↦ (-1 : ℝ) ^ t) atTop (𝓝 L) := by
  have hcont : Continuous (fun z : ℝ ↦ z ^ 2) := continuous_pow 2
  have hmin0 : IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ 0 := isMinOn_real_sq_iff.mpr rfl
  have ha_pos : ∀ t : ℕ, 0 < (1 : ℝ) / ((t : ℝ) + 1) := fun t ↦ by positivity
  have hb_pos : ∀ t : ℕ, 0 < (2⁻¹ : ℝ) ^ (t + 1) := fun t ↦ by positivity
  have ha_nsum : ¬ Summable (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 1)) :=
    not_summable_one_div_nat_add_one
  have hb_sum : Summable (fun t : ℕ ↦ (2⁻¹ : ℝ) ^ (t + 1)) := summable_half_pow_succ
  have hc_lim : Tendsto (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hrec : ∀ xStar : ℝ, IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ xStar →
      ∀ t : ℕ, dist ((-1 : ℝ) ^ (t + 1)) xStar ^ 2 ≤
        (1 + (2⁻¹ : ℝ) ^ (t + 1)) * dist ((-1 : ℝ) ^ t) xStar ^ 2 -
          (1 / ((t : ℝ) + 1)) * (((-1 : ℝ) ^ t) ^ 2 - xStar ^ 2) + 1 / ((t : ℝ) + 1) := by
    intro xStar hxStar t
    rw [isMinOn_real_sq_iff.mp hxStar]
    have hsq1 : ((-1 : ℝ) ^ (t + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hsq0 : ((-1 : ℝ) ^ t) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    simp only [dist_zero_right, Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, sub_zero,
      hsq1, hsq0]
    linarith [hb_pos t]
  have hosc : ∀ t : ℕ, (-1 : ℝ) ^ (2 * t) = 1 ∧ (-1 : ℝ) ^ (2 * t + 1) = -1 := fun t ↦ by
    constructor
    · rw [pow_mul]; norm_num
    · rw [pow_succ, pow_mul]; norm_num
  have hno_lim : ¬ ∃ L : ℝ, Tendsto (fun t : ℕ ↦ (-1 : ℝ) ^ t) atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have heven : Tendsto (fun t : ℕ ↦ (-1 : ℝ) ^ (2 * t)) atTop (𝓝 L) :=
      hL.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
    have hodd : Tendsto (fun t : ℕ ↦ (-1 : ℝ) ^ (2 * t + 1)) atTop (𝓝 L) :=
      hL.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
    have hev1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 L) :=
      heven.congr fun t ↦ (hosc t).1
    have hod1 : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (𝓝 L) :=
      hodd.congr fun t ↦ (hosc t).2
    have h1 : (1 : ℝ) = L := tendsto_nhds_unique tendsto_const_nhds hev1
    have h2 : (-1 : ℝ) = L := tendsto_nhds_unique tendsto_const_nhds hod1
    linarith
  exact ⟨hcont, ⟨0, hmin0⟩, ha_pos, hb_pos, ha_pos, ha_nsum, hb_sum, ha_nsum, hc_lim,
    hrec, hosc, hno_lim⟩

/-- **Sharpness counterexample for `Summable c` (unbounded divergence)**: for `f(z) = z ^ 2`
on `ℝ`, if `x t = (t : ℝ) + 1`, `a t = 1 / (t + 1)`, `b t = 2⁻⁽ᵗ⁺¹⁾`, and
`c t = 3 * (t : ℝ) + 4`, then every hypothesis of `Optimization.tendsto_of_quasiFejer_descent`
except `Summable c` holds, while `x` diverges to `+∞`. -/
theorem quasiFejer_sharpness_divergent_nonsummable_error :
    Continuous (fun z : ℝ ↦ z ^ 2) ∧
      (∃ x₀ : ℝ, IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ x₀) ∧
      (∀ t : ℕ, 0 < (1 : ℝ) / ((t : ℝ) + 1)) ∧
      (∀ t : ℕ, 0 < (2⁻¹ : ℝ) ^ (t + 1)) ∧
      (∀ t : ℕ, 0 < 3 * (t : ℝ) + 4) ∧
      ¬ Summable (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 1)) ∧
      Summable (fun t : ℕ ↦ (2⁻¹ : ℝ) ^ (t + 1)) ∧
      ¬ Summable (fun t : ℕ ↦ 3 * (t : ℝ) + 4) ∧
      (∀ xStar : ℝ, IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ xStar →
        ∀ t : ℕ, dist (((t + 1 : ℕ) : ℝ) + 1) xStar ^ 2 ≤
          (1 + (2⁻¹ : ℝ) ^ (t + 1)) * dist ((t : ℝ) + 1) xStar ^ 2 -
            (1 / ((t : ℝ) + 1)) * (((t : ℝ) + 1) ^ 2 - xStar ^ 2) + (3 * (t : ℝ) + 4)) ∧
      Tendsto (fun t : ℕ ↦ (t : ℝ) + 1) atTop atTop ∧
      ¬ BddAbove (Set.range fun t : ℕ ↦ (t : ℝ) + 1) ∧
      ¬ ∃ L : ℝ, Tendsto (fun t : ℕ ↦ (t : ℝ) + 1) atTop (𝓝 L) := by
  have hcont : Continuous (fun z : ℝ ↦ z ^ 2) := continuous_pow 2
  have hmin0 : IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ 0 := isMinOn_real_sq_iff.mpr rfl
  have ha_pos : ∀ t : ℕ, 0 < (1 : ℝ) / ((t : ℝ) + 1) := fun t ↦ by positivity
  have hb_pos : ∀ t : ℕ, 0 < (2⁻¹ : ℝ) ^ (t + 1) := fun t ↦ by positivity
  have hc_pos : ∀ t : ℕ, 0 < 3 * (t : ℝ) + 4 := fun t ↦ by positivity
  have ha_nsum : ¬ Summable (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 1)) :=
    not_summable_one_div_nat_add_one
  have hb_sum : Summable (fun t : ℕ ↦ (2⁻¹ : ℝ) ^ (t + 1)) := summable_half_pow_succ
  have hc_nsum : ¬ Summable (fun t : ℕ ↦ 3 * (t : ℝ) + 4) := by
    intro hsum
    have hlim : Tendsto (fun t : ℕ ↦ 3 * (t : ℝ) + 4) atTop (𝓝 0) := hsum.tendsto_atTop_zero
    have hev := (tendsto_order.mp hlim).2 1 zero_lt_one
    obtain ⟨N, hN⟩ := hev.exists
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hrec : ∀ xStar : ℝ, IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ xStar →
      ∀ t : ℕ, dist (((t + 1 : ℕ) : ℝ) + 1) xStar ^ 2 ≤
        (1 + (2⁻¹ : ℝ) ^ (t + 1)) * dist ((t : ℝ) + 1) xStar ^ 2 -
          (1 / ((t : ℝ) + 1)) * (((t : ℝ) + 1) ^ 2 - xStar ^ 2) + (3 * (t : ℝ) + 4) := by
    intro xStar hxStar t
    rw [isMinOn_real_sq_iff.mp hxStar]
    simp only [dist_zero_right, Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, sub_zero]
    have ht1_ne : (t : ℝ) + 1 ≠ 0 := by positivity
    have ha_mul : (1 / ((t : ℝ) + 1)) * ((t : ℝ) + 1) ^ 2 = (t : ℝ) + 1 := by
      field_simp
    have hbd : 0 ≤ (2⁻¹ : ℝ) ^ (t + 1) * ((t : ℝ) + 1) ^ 2 :=
      mul_nonneg (hb_pos t).le (sq_nonneg _)
    push_cast
    nlinarith [ha_mul, hbd]
  have hx_div : Tendsto (fun t : ℕ ↦ (t : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hnot_bdd : ¬ BddAbove (Set.range fun t : ℕ ↦ (t : ℝ) + 1) := by
    rintro ⟨M, hM⟩
    obtain ⟨t, ht⟩ := (tendsto_atTop.mp hx_div (M + 1)).exists
    linarith [hM (mem_range_self t)]
  have hno_lim : ¬ ∃ L : ℝ, Tendsto (fun t : ℕ ↦ (t : ℝ) + 1) atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    exact hnot_bdd hL.bddAbove_range
  exact ⟨hcont, ⟨0, hmin0⟩, ha_pos, hb_pos, hc_pos, ha_nsum, hb_sum, hc_nsum, hrec,
    hx_div, hnot_bdd, hno_lim⟩

/-- **Sharpness counterexample for `Summable b`**: for `f(z) = z ^ 2` on `ℝ`, if `x t = 2 ^ t`,
`a t = 1 / (t + 1)`, `b t = 4`, and `c t = 2⁻⁽ᵗ⁺¹⁾`, then every hypothesis of
`Optimization.tendsto_of_quasiFejer_descent` except `Summable b` holds, while `x` diverges to
`+∞`. -/
theorem quasiFejer_sharpness_nonsummable_mult_error :
    Continuous (fun z : ℝ ↦ z ^ 2) ∧
      (∃ x₀ : ℝ, IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ x₀) ∧
      (∀ t : ℕ, 0 < (1 : ℝ) / ((t : ℝ) + 1)) ∧
      (∀ _ : ℕ, (0 : ℝ) < 4) ∧
      (∀ t : ℕ, 0 < (2⁻¹ : ℝ) ^ (t + 1)) ∧
      ¬ Summable (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 1)) ∧
      ¬ Summable (fun _ : ℕ ↦ (4 : ℝ)) ∧
      Summable (fun t : ℕ ↦ (2⁻¹ : ℝ) ^ (t + 1)) ∧
      (∀ xStar : ℝ, IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ xStar →
        ∀ t : ℕ, dist ((2 : ℝ) ^ (t + 1)) xStar ^ 2 ≤
          (1 + 4) * dist ((2 : ℝ) ^ t) xStar ^ 2 -
            (1 / ((t : ℝ) + 1)) * (((2 : ℝ) ^ t) ^ 2 - xStar ^ 2) + (2⁻¹ : ℝ) ^ (t + 1)) ∧
      Tendsto (fun t : ℕ ↦ (2 : ℝ) ^ t) atTop atTop ∧
      ¬ BddAbove (Set.range fun t : ℕ ↦ (2 : ℝ) ^ t) ∧
      ¬ ∃ L : ℝ, Tendsto (fun t : ℕ ↦ (2 : ℝ) ^ t) atTop (𝓝 L) := by
  have hcont : Continuous (fun z : ℝ ↦ z ^ 2) := continuous_pow 2
  have hmin0 : IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ 0 := isMinOn_real_sq_iff.mpr rfl
  have ha_pos : ∀ t : ℕ, 0 < (1 : ℝ) / ((t : ℝ) + 1) := fun t ↦ by positivity
  have hb_pos : ∀ _ : ℕ, (0 : ℝ) < 4 := fun _ ↦ by norm_num
  have hc_pos : ∀ t : ℕ, 0 < (2⁻¹ : ℝ) ^ (t + 1) := fun t ↦ by positivity
  have ha_nsum : ¬ Summable (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 1)) :=
    not_summable_one_div_nat_add_one
  have hb_nsum : ¬ Summable (fun _ : ℕ ↦ (4 : ℝ)) := by
    rw [summable_const_iff]
    norm_num
  have hc_sum : Summable (fun t : ℕ ↦ (2⁻¹ : ℝ) ^ (t + 1)) := summable_half_pow_succ
  have hrec : ∀ xStar : ℝ, IsMinOn (fun z : ℝ ↦ z ^ 2) Set.univ xStar →
      ∀ t : ℕ, dist ((2 : ℝ) ^ (t + 1)) xStar ^ 2 ≤
        (1 + 4) * dist ((2 : ℝ) ^ t) xStar ^ 2 -
          (1 / ((t : ℝ) + 1)) * (((2 : ℝ) ^ t) ^ 2 - xStar ^ 2) + (2⁻¹ : ℝ) ^ (t + 1) := by
    intro xStar hxStar t
    rw [isMinOn_real_sq_iff.mp hxStar]
    simp only [dist_zero_right, Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, sub_zero]
    have ha_le : (1 : ℝ) / ((t : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) t]) (by positivity)
    have hpow_nn : 0 ≤ ((2 : ℝ) ^ t) ^ 2 := sq_nonneg _
    have hsucc : ((2 : ℝ) ^ (t + 1)) ^ 2 = 4 * ((2 : ℝ) ^ t) ^ 2 := by
      rw [pow_succ]
      ring
    nlinarith [hc_pos t]
  have hx_div : Tendsto (fun t : ℕ ↦ (2 : ℝ) ^ t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hnot_bdd : ¬ BddAbove (Set.range fun t : ℕ ↦ (2 : ℝ) ^ t) := by
    rintro ⟨M, hM⟩
    obtain ⟨t, ht⟩ := (tendsto_atTop.mp hx_div (M + 1)).exists
    linarith [hM (mem_range_self t)]
  have hno_lim : ¬ ∃ L : ℝ, Tendsto (fun t : ℕ ↦ (2 : ℝ) ^ t) atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    exact hnot_bdd hL.bddAbove_range
  exact ⟨hcont, ⟨0, hmin0⟩, ha_pos, hb_pos, hc_pos, ha_nsum, hb_nsum, hc_sum, hrec,
    hx_div, hnot_bdd, hno_lim⟩

end Witnesses

end Optimization
