module

public import PaperLib.Analysis.CompressibleNavierStokes.VelocityBounds

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Sobolev Energy and Higher-Derivative Bootstrap Tools

This module provides reusable $L^2(\mathbb{R})$ energy-estimate primitives on smooth closed slabs
`[0, T₁] × ℝ` for the higher-order Sobolev bootstrap of the 1D Lagrangian compressible
Navier–Stokes system, proved under standard Lean axioms.

## Main declarations

- `CompressibleNavierStokes.finset_sum_sq_le_card_mul_sum_sq`: finite-sum Cauchy–Schwarz
  inequality `(∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, (f i)^2`.
- `CompressibleNavierStokes.memLp_two_and_integral_sq_le_of_abs_le_sum`: pointwise-sum
  $L^2(\mathbb{R})$ transfer lemma for continuous functions bounded by finite nonnegative linear
  combinations of $|f_i|$.
- `CompressibleNavierStokes.rpow_iteratedDeriv_l2_bound`: uniform $L^2(\mathbb{R})$ bound for
  `∂_x^j (v^p)` (`j ≥ 1`) in terms of lower-order $L^\infty$ bounds and $L^2$ bounds on
  `∂_x^m v` (`1 ≤ m ≤ j`).
- `CompressibleNavierStokes.slab_l2_ode_bound`: constant-coefficient $L^2(\mathbb{R})$ Grönwall
  bound for ODE-type inequalities `2 w w_t ≤ A w^2 + r^2` on `[0, T₁] × ℝ`.
- `CompressibleNavierStokes.slab_l2_parabolic_deriv_bound`: constant-coefficient
  $L^2(\mathbb{R})$ parabolic gradient energy estimate for `∂_t φ = a φ_{xx} + f`
  (`a ≥ a_min > 0`) via whole-line integration by parts.
- `CompressibleNavierStokes.slab_rpow_mul_iteratedDeriv_l2`: qualitative uniform-in-time
  $L^2(\mathbb{R})$ bound for `∂_x^n (v^p * f)` on a smooth slab.
- `CompressibleNavierStokes.slab_qualitative_deriv_l2`: qualitative uniform-in-time
  $L^2(\mathbb{R})$ membership and bounds for spatial derivatives of the Bresch–Desjardins
  effective velocity `h`, its time derivative `h_t`, and the velocity time derivative `u_t` on
  any admissible smooth slab solution.
-/

public section

noncomputable section

namespace CompressibleNavierStokes

open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal

section SobolevBootstrapTools

/-- Finite-sum Cauchy–Schwarz inequality: `(∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, (f i)^2`. -/
theorem finset_sum_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  classical
  refine Finset.induction_on s (by simp) fun a s' ha ih ↦ ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
    Nat.cast_add, Nat.cast_one]
  have hcross : 2 * f a * ∑ m ∈ s', f m ≤ (s'.card : ℝ) * f a ^ 2 + ∑ m ∈ s', f m ^ 2 := by
    calc 2 * f a * ∑ m ∈ s', f m
      _ = ∑ m ∈ s', 2 * f a * f m := by rw [Finset.mul_sum]
      _ ≤ ∑ m ∈ s', (f a ^ 2 + f m ^ 2) := Finset.sum_le_sum fun m _ ↦ by
          have hr : 2 * f a * f m + (f a - f m) ^ 2 = f a ^ 2 + f m ^ 2 := by ring
          linarith [sq_nonneg (f a - f m)]
      _ = (s'.card : ℝ) * f a ^ 2 + ∑ m ∈ s', f m ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hr1 : (f a + ∑ m ∈ s', f m) ^ 2 =
      f a ^ 2 + 2 * f a * (∑ m ∈ s', f m) + (∑ m ∈ s', f m) ^ 2 := by ring
  have hr2 : ((s'.card : ℝ) + 1) * (f a ^ 2 + ∑ m ∈ s', f m ^ 2) =
      f a ^ 2 + ((s'.card : ℝ) * f a ^ 2 + ∑ m ∈ s', f m ^ 2) +
        (s'.card : ℝ) * ∑ m ∈ s', f m ^ 2 := by ring
  linarith

/-- Pointwise-sum $L^2(\mathbb{R})$ transfer: if `g` is continuous and bounded pointwise by a
finite nonnegative linear combination `∑ i ∈ s, C i * |f i x|` of `L²` functions with
`∫ (f i)^2 ≤ M i`, then `g ∈ L²(ℝ)` with `∫ g^2 ≤ s.card * ∑ i ∈ s, (C i)^2 * M i`. -/
theorem memLp_two_and_integral_sq_le_of_abs_le_sum {ι : Type*} (s : Finset ι)
    {g : ℝ → ℝ} (hg_cont : Continuous g) {C M : ι → ℝ} {f : ι → ℝ → ℝ}
    (hC : ∀ i ∈ s, 0 ≤ C i)
    (hf : ∀ i ∈ s, MemLp (f i) 2 volume ∧ (∫ x : ℝ, f i x ^ 2) ≤ M i)
    (hpt : ∀ x : ℝ, |g x| ≤ ∑ i ∈ s, C i * |f i x|) :
    MemLp g 2 volume ∧ (∫ x : ℝ, g x ^ 2) ≤ (s.card : ℝ) * ∑ i ∈ s, C i ^ 2 * M i := by
  classical
  have hsum_mem : MemLp (fun x ↦ ∑ i ∈ s, C i * |f i x|) 2 volume := by
    clear hpt
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact MemLp.zero
    | insert a s' ha ih =>
      have h1 : (fun x ↦ ∑ i ∈ insert a s', C i * |f i x|) =
          (fun x ↦ C a * |f a x|) + (fun x ↦ ∑ i ∈ s', C i * |f i x|) := by
        ext x; exact Finset.sum_insert ha
      rw [h1]
      refine ((hf a (Finset.mem_insert_self a s')).1.norm.const_mul (C a)).add ?_
      exact ih (fun i hi ↦ hC i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hg_mem : MemLp g 2 volume := by
    refine hsum_mem.mono' hg_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hpt x
  have hsq_pt : ∀ x : ℝ, g x ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, C i ^ 2 * f i x ^ 2 := fun x ↦ by
    have hnn : 0 ≤ ∑ i ∈ s, C i * |f i x| :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (hC i hi) (abs_nonneg _)
    have h1 : g x ^ 2 ≤ (∑ i ∈ s, C i * |f i x|) ^ 2 := by
      rw [← sq_abs (g x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hpt x) 2
    have h2 := finset_sum_sq_le_card_mul_sum_sq s (fun i ↦ C i * |f i x|)
    have heq : (∑ i ∈ s, (C i * |f i x|) ^ 2) = ∑ i ∈ s, C i ^ 2 * f i x ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, sq_abs]
    rw [heq] at h2
    exact h1.trans h2
  have hint_sum : Integrable (fun x ↦ ∑ i ∈ s, C i ^ 2 * f i x ^ 2) volume ∧
      (∫ x : ℝ, ∑ i ∈ s, C i ^ 2 * f i x ^ 2) = ∑ i ∈ s, C i ^ 2 * ∫ x : ℝ, f i x ^ 2 := by
    clear hpt hsum_mem hg_mem hsq_pt
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s' ha ih =>
      have h1 : (fun x ↦ ∑ i ∈ insert a s', C i ^ 2 * f i x ^ 2) =
          fun x ↦ C a ^ 2 * f a x ^ 2 + ∑ i ∈ s', C i ^ 2 * f i x ^ 2 := by
        ext x; exact Finset.sum_insert ha
      have ha_int : Integrable (fun x ↦ C a ^ 2 * f a x ^ 2) volume :=
        (hf a (Finset.mem_insert_self a s')).1.integrable_sq.const_mul _
      have ih' := ih (fun i hi ↦ hC i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      refine ⟨h1 ▸ ha_int.add ih'.1, ?_⟩
      rw [h1, integral_add ha_int ih'.1, integral_const_mul, ih'.2, Finset.sum_insert ha]
  refine ⟨hg_mem, ?_⟩
  calc (∫ x : ℝ, g x ^ 2)
    _ ≤ ∫ x : ℝ, (s.card : ℝ) * ∑ i ∈ s, C i ^ 2 * f i x ^ 2 :=
        integral_mono hg_mem.integrable_sq (hint_sum.1.const_mul _) hsq_pt
    _ = (s.card : ℝ) * ∑ i ∈ s, C i ^ 2 * ∫ x : ℝ, f i x ^ 2 := by
        rw [integral_const_mul, hint_sum.2]
    _ ≤ (s.card : ℝ) * ∑ i ∈ s, C i ^ 2 * M i :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left (hf i hi).2 (sq_nonneg _))
          (Nat.cast_nonneg _)

/-- Uniform $L^2(\mathbb{R})$ bound on the `j`-th spatial derivative (`j ≥ 1`) of `x ↦ v(x)^p`,
depending only on `(j, p, c, C)`, $L^\infty$ bounds on derivatives of order `< j`, and $L^2$
bounds on derivatives of orders `1 ≤ m ≤ j`. -/
theorem rpow_iteratedDeriv_l2_bound (j : ℕ) (hj : 1 ≤ j) (p c C M_inf M_l2 : ℝ)
    (hc : 0 < c) (hMinf : 0 ≤ M_inf) (hMl2 : 0 ≤ M_l2) :
    ∃ K_l2 ≥ 0, ∀ (v : ℝ → ℝ), ContDiff ℝ ∞ v →
      (∀ x, c ≤ v x ∧ v x ≤ C) →
      (∀ m < j, ∀ x, |iteratedDeriv m v x| ≤ M_inf) →
      (∀ m ∈ Finset.Icc 1 j,
        MemLp (iteratedDeriv m v) 2 volume ∧ (∫ x : ℝ, iteratedDeriv m v x ^ 2) ≤ M_l2) →
      MemLp (iteratedDeriv j (fun y ↦ v y ^ p)) 2 volume ∧
        (∫ x : ℝ, iteratedDeriv j (fun y ↦ v y ^ p) x ^ 2) ≤ K_l2 := by
  obtain ⟨_, hlin⟩ := exists_iteratedDeriv_rpow_bounds j p c C M_inf hc hMinf
  obtain ⟨K_lin, hKlin_nn, hKlin_bd⟩ := hlin hj
  let K_l2 : ℝ := ((Finset.Icc 1 j).card : ℝ) * ∑ _m ∈ Finset.Icc 1 j, K_lin ^ 2 * M_l2
  refine ⟨K_l2, by dsimp only [K_l2]; positivity, fun v hv hvc hMinf_v hMl2_v ↦ ?_⟩
  have hv_pos : ∀ x, 0 < v x := fun x ↦ hc.trans_le (hvc x).1
  have hpow_cd : ContDiff ℝ ∞ (fun y ↦ v y ^ p) :=
    contDiffOn_univ.1 (contDiffOn_rpow_of_pos hv.contDiffOn (fun y _ ↦ hv_pos y) p)
  have hcont : Continuous (iteratedDeriv j (fun y ↦ v y ^ p)) :=
    (contDiff_iteratedDeriv_infty hpow_cd j).continuous
  refine memLp_two_and_integral_sq_le_of_abs_le_sum (Finset.Icc 1 j) hcont
    (C := fun _ ↦ K_lin) (M := fun _ ↦ M_l2) (f := fun m ↦ iteratedDeriv m v)
    (fun _ _ ↦ hKlin_nn) hMl2_v fun x ↦ ?_
  rw [← Finset.mul_sum]
  exact hKlin_bd v hv hvc hMinf_v x

/-- Constant-coefficient $L^2(\mathbb{R})$ Grönwall bound for ODE-type differential inequalities
`2 w w_t ≤ A w^2 + r^2` on a closed smooth slab `[0, T₁] × ℝ` (`0 < T₁ ≤ T`). -/
theorem slab_l2_ode_bound {T₁ T A B : ℝ}
    (hT₁ : 0 < T₁) (hT₁_le : T₁ ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {w wt r : ℝ × ℝ → ℝ}
    (hw_cd : ContDiffOn ℝ ∞ w (Icc 0 T₁ ×ˢ univ))
    (hwt_cd : ContDiffOn ℝ ∞ wt (Icc 0 T₁ ×ˢ univ))
    (hdt : ∀ t ∈ Icc 0 T₁, ∀ x, HasDerivWithinAt (fun s ↦ w (s, x)) (wt (t, x)) (Icc 0 T₁) t)
    (hqual : ∃ K_s ≥ 0, ∀ t ∈ Icc 0 T₁,
      MemLp (fun x ↦ w (t, x)) 2 volume ∧ MemLp (fun x ↦ wt (t, x)) 2 volume ∧
      (∫ x : ℝ, w (t, x) ^ 2) ≤ K_s ∧ (∫ x : ℝ, wt (t, x) ^ 2) ≤ K_s)
    (hr : ∀ t ∈ Icc 0 T₁,
      MemLp (fun x ↦ r (t, x)) 2 volume ∧ (∫ x : ℝ, r (t, x) ^ 2) ≤ B)
    (hpt : ∀ t ∈ Icc 0 T₁, ∀ x, 2 * w (t, x) * wt (t, x) ≤ A * w (t, x) ^ 2 + r (t, x) ^ 2) :
    ∀ t ∈ Icc 0 T₁,
      (∫ x : ℝ, w (t, x) ^ 2) ≤ ((∫ x : ℝ, w (0, x) ^ 2) + B * T) * Real.exp (A * T) := by
  obtain ⟨K_s, hKs_nn, hKs_bd⟩ := hqual
  let e : ℝ × ℝ → ℝ := fun p ↦ w p ^ 2
  let et : ℝ × ℝ → ℝ := fun p ↦ 2 * w p * wt p
  have he_cont : ContinuousOn e (Icc 0 T₁ ×ˢ univ) := (hw_cd.pow 2).continuousOn
  have het_cont : ContinuousOn et (Icc 0 T₁ ×ˢ univ) :=
    ((contDiffOn_const.mul hw_cd).mul hwt_cd).continuousOn
  have hdt_e : ∀ t ∈ Icc 0 T₁, ∀ x, HasDerivWithinAt (fun s ↦ e (s, x)) (et (t, x)) (Icc 0 T₁) t :=
    fun t ht x ↦ ((hdt t ht x).pow 2).congr_deriv (by dsimp only [et]; ring)
  have he_int : ∀ t ∈ Icc 0 T₁, Integrable (fun x ↦ e (t, x)) volume := fun t ht ↦
    (hKs_bd t ht).1.integrable_sq
  have het_int : ∀ t ∈ Icc 0 T₁, Integrable (fun x ↦ et (t, x)) volume := fun t ht ↦ by
    have hmul := (hKs_bd t ht).1.integrable_mul (hKs_bd t ht).2.1
    simpa only [et, Pi.mul_apply, mul_assoc] using hmul.const_mul (2 : ℝ)
  have het_bd : ∃ M ≥ 0, ∀ t ∈ Icc 0 T₁, (∫ x : ℝ, |et (t, x)|) ≤ M := by
    refine ⟨2 * K_s, by positivity, fun t ht ↦ ?_⟩
    have h1 : ∀ x : ℝ, |et (t, x)| ≤ w (t, x) ^ 2 + wt (t, x) ^ 2 := fun x ↦ by
      dsimp only [et]
      rw [mul_assoc, abs_mul, abs_of_pos two_pos, abs_mul]
      have hsq : 2 * |w (t, x)| * |wt (t, x)| ≤ |w (t, x)| ^ 2 + |wt (t, x)| ^ 2 := by
        linarith [sq_nonneg (|w (t, x)| - |wt (t, x)|)]
      rw [sq_abs, sq_abs] at hsq
      linarith
    have hint_rhs : Integrable (fun x ↦ w (t, x) ^ 2 + wt (t, x) ^ 2) volume :=
      (hKs_bd t ht).1.integrable_sq.add (hKs_bd t ht).2.1.integrable_sq
    calc (∫ x : ℝ, |et (t, x)|)
      _ ≤ ∫ x : ℝ, (w (t, x) ^ 2 + wt (t, x) ^ 2) :=
          integral_mono (het_int t ht).abs hint_rhs h1
      _ = (∫ x : ℝ, w (t, x) ^ 2) + (∫ x : ℝ, wt (t, x) ^ 2) :=
          integral_add (hKs_bd t ht).1.integrable_sq (hKs_bd t ht).2.1.integrable_sq
      _ ≤ K_s + K_s := add_le_add (hKs_bd t ht).2.2.1 (hKs_bd t ht).2.2.2
      _ = 2 * K_s := by ring
  obtain ⟨hE_cont, hslice_int, hE_id⟩ :=
    integral_sub_eq_integral_time_deriv hT₁ he_cont het_cont hdt_e he_int het_int het_bd
  let E : ℝ → ℝ := fun t ↦ ∫ x : ℝ, e (t, x)
  have hineq : ∀ t ∈ Icc 0 T₁, E t + ∫ _ in (0 : ℝ)..t, (0 : ℝ) ≤
      E 0 + B * (t - 0) + A * ∫ s in (0 : ℝ)..t, E s := by
    intro t ht
    rw [intervalIntegral.integral_zero, add_zero, sub_zero]
    have hstep : ∀ s ∈ Icc 0 t, (∫ x : ℝ, et (s, x)) ≤ A * E s + B := fun s hs ↦ by
      have hs_m : s ∈ Icc 0 T₁ := ⟨hs.1, hs.2.trans ht.2⟩
      have hint_rhs : Integrable (fun x ↦ A * w (s, x) ^ 2 + r (s, x) ^ 2) volume :=
        ((hKs_bd s hs_m).1.integrable_sq.const_mul A).add (hr s hs_m).1.integrable_sq
      calc (∫ x : ℝ, et (s, x))
        _ ≤ ∫ x : ℝ, (A * w (s, x) ^ 2 + r (s, x) ^ 2) :=
            integral_mono (het_int s hs_m) hint_rhs (hpt s hs_m)
        _ = A * E s + ∫ x : ℝ, r (s, x) ^ 2 := by
            rw [integral_add ((hKs_bd s hs_m).1.integrable_sq.const_mul A)
              (hr s hs_m).1.integrable_sq, integral_const_mul]
        _ ≤ A * E s + B := add_le_add le_rfl (hr s hs_m).2
    have hInt1 : IntervalIntegrable (fun s ↦ ∫ x : ℝ, et (s, x)) volume 0 t := by
      have h1 : IntegrableOn (fun s ↦ ∫ x : ℝ, et (s, x)) (uIcc 0 t) volume := by
        rw [uIcc_of_le ht.1]; exact hslice_int.mono_set (Icc_subset_Icc_right ht.2)
      exact h1.intervalIntegrable
    have hInt2 : IntervalIntegrable (fun s ↦ A * E s + B) volume 0 t :=
      ContinuousOn.intervalIntegrable_of_Icc ht.1
        (((continuousOn_const.mul hE_cont).add continuousOn_const).mono (Icc_subset_Icc_right ht.2))
    have hmono := intervalIntegral.integral_mono_on ht.1 hInt1 hInt2 hstep
    have hsplit : (∫ s in (0 : ℝ)..t, (A * E s + B)) = A * (∫ s in (0 : ℝ)..t, E s) + B * t := by
      have hAE : IntervalIntegrable (fun s ↦ A * E s) volume 0 t :=
        ContinuousOn.intervalIntegrable_of_Icc ht.1
          ((continuousOn_const.mul hE_cont).mono (Icc_subset_Icc_right ht.2))
      rw [intervalIntegral.integral_add hAE intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith [hE_id t ht]
  have hgron := integral_gronwall_with_dissipation hT₁.le hA hB hE_cont continuousOn_const
    (fun _ _ ↦ le_rfl) hineq
  intro t ht
  have h1 := hgron t ht
  rw [intervalIntegral.integral_zero, add_zero, sub_zero, sub_zero] at h1
  have hE0_nn : 0 ≤ E 0 := integral_nonneg fun _ ↦ sq_nonneg _
  have hT_nn : 0 ≤ T := hT₁.le.trans hT₁_le
  have hBT : E 0 + B * T₁ ≤ E 0 + B * T := by nlinarith
  have hexp : Real.exp (A * t) ≤ Real.exp (A * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ht.2.trans hT₁_le) hA)
  exact h1.trans (mul_le_mul hBT hexp (Real.exp_pos _).le (by positivity))

/-- Constant-coefficient $L^2(\mathbb{R})$ parabolic gradient energy estimate: if
`∂_t φ = a φ_{xx} + f` on `[0, T₁] × ℝ` (`0 < T₁ ≤ T`) with `a ≥ a_min > 0` and
`∫ f(t)^2 ≤ C₁ ∫ φ_x(t)^2 + C₂`, then
`∫ φ_x(t)^2 ≤ (∫ φ_x(0)^2 + (C₂ / (2 * a_min)) * T) * exp ((C₁ / (2 * a_min)) * T)`. -/
theorem slab_l2_parabolic_deriv_bound {T₁ T a_min C₁ C₂ : ℝ}
    (hT₁ : 0 < T₁) (hT₁_le : T₁ ≤ T) (ha_min : 0 < a_min) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {φ φt a f : ℝ × ℝ → ℝ}
    (hφ_cd : ContDiffOn ℝ ∞ φ (Icc 0 T₁ ×ˢ univ))
    (hφt_cd : ContDiffOn ℝ ∞ φt (Icc 0 T₁ ×ˢ univ))
    (hdt_φx : ∀ t ∈ Icc 0 T₁, ∀ x,
      HasDerivWithinAt (fun s ↦ deriv (fun y ↦ φ (s, y)) x)
        (deriv (fun y ↦ φt (t, y)) x) (Icc 0 T₁) t)
    (hpde : ∀ t ∈ Icc 0 T₁, ∀ x,
      φt (t, x) = a (t, x) * deriv (deriv (fun y ↦ φ (t, y))) x + f (t, x))
    (ha_lo : ∀ t ∈ Icc 0 T₁, ∀ x, a_min ≤ a (t, x))
    (hqual : ∃ K_s ≥ 0, ∀ t ∈ Icc 0 T₁,
      MemLp (fun x ↦ deriv (fun y ↦ φ (t, y)) x) 2 volume ∧
      MemLp (fun x ↦ deriv (deriv (fun y ↦ φ (t, y))) x) 2 volume ∧
      MemLp (fun x ↦ φt (t, x)) 2 volume ∧
      MemLp (fun x ↦ deriv (fun y ↦ φt (t, y)) x) 2 volume ∧
      (∫ x : ℝ, deriv (fun y ↦ φ (t, y)) x ^ 2) ≤ K_s ∧
      (∫ x : ℝ, deriv (fun y ↦ φt (t, y)) x ^ 2) ≤ K_s)
    (hf_bd : ∀ t ∈ Icc 0 T₁,
      MemLp (fun x ↦ f (t, x)) 2 volume ∧
      (∫ x : ℝ, f (t, x) ^ 2) ≤ C₁ * (∫ x : ℝ, deriv (fun y ↦ φ (t, y)) x ^ 2) + C₂) :
    ∀ t ∈ Icc 0 T₁,
      (∫ x : ℝ, deriv (fun y ↦ φ (t, y)) x ^ 2) ≤
        ((∫ x : ℝ, deriv (fun y ↦ φ (0, y)) x ^ 2) + (C₂ / (2 * a_min)) * T) *
          Real.exp ((C₁ / (2 * a_min)) * T) := by
  obtain ⟨K_s, hKs_nn, hKs_bd⟩ := hqual
  let φx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ φ (p.1, y)) p.2
  let φtx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ φt (p.1, y)) p.2
  have hφx_cd : ContDiffOn ℝ ∞ φx (Icc 0 T₁ ×ˢ univ) := by
    simpa only [φx, iteratedDeriv_one] using contDiffOn_iteratedDeriv_snd_of_contDiffOn hT₁ hφ_cd 1
  have hφtx_cd : ContDiffOn ℝ ∞ φtx (Icc 0 T₁ ×ˢ univ) := by
    simpa only [φtx, iteratedDeriv_one] using
      contDiffOn_iteratedDeriv_snd_of_contDiffOn hT₁ hφt_cd 1
  let e : ℝ × ℝ → ℝ := fun p ↦ φx p ^ 2
  let et : ℝ × ℝ → ℝ := fun p ↦ 2 * φx p * φtx p
  have he_cont : ContinuousOn e (Icc 0 T₁ ×ˢ univ) := (hφx_cd.pow 2).continuousOn
  have het_cont : ContinuousOn et (Icc 0 T₁ ×ˢ univ) :=
    ((contDiffOn_const.mul hφx_cd).mul hφtx_cd).continuousOn
  have hdt_e : ∀ t ∈ Icc 0 T₁, ∀ x, HasDerivWithinAt (fun s ↦ e (s, x)) (et (t, x)) (Icc 0 T₁) t :=
    fun t ht x ↦ ((hdt_φx t ht x).pow 2).congr_deriv (by dsimp only [et, φx, φtx]; ring)
  have he_int : ∀ t ∈ Icc 0 T₁, Integrable (fun x ↦ e (t, x)) volume := fun t ht ↦
    (hKs_bd t ht).1.integrable_sq
  have het_int : ∀ t ∈ Icc 0 T₁, Integrable (fun x ↦ et (t, x)) volume := fun t ht ↦ by
    have hmul := (hKs_bd t ht).1.integrable_mul (hKs_bd t ht).2.2.2.1
    simpa only [et, φx, φtx, Pi.mul_apply, mul_assoc] using hmul.const_mul (2 : ℝ)
  have het_bd : ∃ M ≥ 0, ∀ t ∈ Icc 0 T₁, (∫ x : ℝ, |et (t, x)|) ≤ M := by
    refine ⟨2 * K_s, by positivity, fun t ht ↦ ?_⟩
    have h1 : ∀ x : ℝ, |et (t, x)| ≤ φx (t, x) ^ 2 + φtx (t, x) ^ 2 := fun x ↦ by
      dsimp only [et]
      rw [mul_assoc, abs_mul, abs_of_pos two_pos, abs_mul]
      have hsq : 2 * |φx (t, x)| * |φtx (t, x)| ≤ |φx (t, x)| ^ 2 + |φtx (t, x)| ^ 2 := by
        linarith [sq_nonneg (|φx (t, x)| - |φtx (t, x)|)]
      rw [sq_abs, sq_abs] at hsq
      linarith
    have hint_rhs : Integrable (fun x ↦ φx (t, x) ^ 2 + φtx (t, x) ^ 2) volume :=
      (hKs_bd t ht).1.integrable_sq.add (hKs_bd t ht).2.2.2.1.integrable_sq
    calc (∫ x : ℝ, |et (t, x)|)
      _ ≤ ∫ x : ℝ, (φx (t, x) ^ 2 + φtx (t, x) ^ 2) :=
          integral_mono (het_int t ht).abs hint_rhs h1
      _ = (∫ x : ℝ, φx (t, x) ^ 2) + (∫ x : ℝ, φtx (t, x) ^ 2) :=
          integral_add (hKs_bd t ht).1.integrable_sq (hKs_bd t ht).2.2.2.1.integrable_sq
      _ ≤ K_s + K_s := add_le_add (hKs_bd t ht).2.2.2.2.1 (hKs_bd t ht).2.2.2.2.2
      _ = 2 * K_s := by ring
  obtain ⟨hE_cont, hslice_int, hE_id⟩ :=
    integral_sub_eq_integral_time_deriv hT₁ he_cont het_cont hdt_e he_int het_int het_bd
  let E : ℝ → ℝ := fun t ↦ ∫ x : ℝ, e (t, x)
  let A : ℝ := C₁ / (2 * a_min)
  let B : ℝ := C₂ / (2 * a_min)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hineq : ∀ t ∈ Icc 0 T₁, E t + ∫ _ in (0 : ℝ)..t, (0 : ℝ) ≤
      E 0 + B * (t - 0) + A * ∫ s in (0 : ℝ)..t, E s := by
    intro t ht
    rw [intervalIntegral.integral_zero, add_zero, sub_zero]
    have hstep : ∀ s ∈ Icc 0 t, (∫ x : ℝ, et (s, x)) ≤ A * E s + B := fun s hs ↦ by
      have hs_m : s ∈ Icc 0 T₁ := ⟨hs.1, hs.2.trans ht.2⟩
      have hφx_sl := contDiff_snd_slice_slab hφx_cd hs_m
      have hφt_sl := contDiff_snd_slice_slab hφt_cd hs_m
      have hq := hKs_bd s hs_m
      have hibp : (∫ x : ℝ, φx (s, x) * deriv (fun y ↦ φt (s, y)) x) =
          -∫ x : ℝ, deriv (fun y ↦ φx (s, y)) x * φt (s, x) :=
        integral_mul_deriv_eq_neg_integral_deriv_mul
          (hφx_sl.differentiable (by simp)) (hφt_sl.differentiable (by simp))
          (hq.1.integrable_mul hq.2.2.1) (hq.2.1.integrable_mul hq.2.2.1)
          (hq.1.integrable_mul hq.2.2.2.1)
      have het_eq : (∫ x : ℝ, et (s, x)) =
          ∫ x : ℝ, (-2) * (deriv (fun y ↦ φx (s, y)) x * φt (s, x)) := by
        have h1 : (fun x ↦ et (s, x)) = fun x ↦ 2 * (φx (s, x) * deriv (fun y ↦ φt (s, y)) x) := by
          ext x; dsimp only [et, φtx]; ring
        rw [h1, integral_const_mul, hibp, integral_const_mul]
        ring
      have hpt_le : ∀ x : ℝ,
          (-2) * (deriv (fun y ↦ φx (s, y)) x * φt (s, x)) ≤
            (1 / (2 * a_min)) * f (s, x) ^ 2 := fun x ↦ by
        rw [hpde s hs_m x]
        set d2 := deriv (deriv (fun y ↦ φ (s, y))) x
        have h1 : 2 * a_min * d2 ^ 2 ≤ 2 * a (s, x) * d2 ^ 2 := by
          have := mul_le_mul_of_nonneg_right (ha_lo s hs_m x) (sq_nonneg d2)
          linarith
        have h2 : (2 * a_min * d2 + f (s, x)) ^ 2 ≥ 0 := sq_nonneg _
        have h3 : (2 * a_min) * (2 * a_min * d2 ^ 2 + 2 * d2 * f (s, x) +
            (1 / (2 * a_min)) * f (s, x) ^ 2) = (2 * a_min * d2 + f (s, x)) ^ 2 := by
          field_simp [ha_min.ne']; ring
        have h4 : 0 ≤ 2 * a_min * d2 ^ 2 + 2 * d2 * f (s, x) +
            (1 / (2 * a_min)) * f (s, x) ^ 2 := by
          nlinarith [ha_min]
        linarith
      have hint_l : Integrable (fun x ↦ (-2) * (deriv (fun y ↦ φx (s, y)) x * φt (s, x))) volume :=
        (hq.2.1.integrable_mul hq.2.2.1).const_mul (-2)
      have hint_r : Integrable (fun x ↦ (1 / (2 * a_min)) * f (s, x) ^ 2) volume :=
        (hf_bd s hs_m).1.integrable_sq.const_mul _
      calc (∫ x : ℝ, et (s, x))
        _ = ∫ x : ℝ, (-2) * (deriv (fun y ↦ φx (s, y)) x * φt (s, x)) := het_eq
        _ ≤ ∫ x : ℝ, (1 / (2 * a_min)) * f (s, x) ^ 2 := integral_mono hint_l hint_r hpt_le
        _ = (1 / (2 * a_min)) * (∫ x : ℝ, f (s, x) ^ 2) := integral_const_mul _ _
        _ ≤ (1 / (2 * a_min)) * (C₁ * E s + C₂) :=
            mul_le_mul_of_nonneg_left (hf_bd s hs_m).2 (by positivity)
        _ = A * E s + B := by dsimp only [A, B]; ring
    have hInt1 : IntervalIntegrable (fun s ↦ ∫ x : ℝ, et (s, x)) volume 0 t := by
      have h1 : IntegrableOn (fun s ↦ ∫ x : ℝ, et (s, x)) (uIcc 0 t) volume := by
        rw [uIcc_of_le ht.1]; exact hslice_int.mono_set (Icc_subset_Icc_right ht.2)
      exact h1.intervalIntegrable
    have hInt2 : IntervalIntegrable (fun s ↦ A * E s + B) volume 0 t :=
      ContinuousOn.intervalIntegrable_of_Icc ht.1
        (((continuousOn_const.mul hE_cont).add continuousOn_const).mono (Icc_subset_Icc_right ht.2))
    have hmono := intervalIntegral.integral_mono_on ht.1 hInt1 hInt2 hstep
    have hsplit : (∫ s in (0 : ℝ)..t, (A * E s + B)) = A * (∫ s in (0 : ℝ)..t, E s) + B * t := by
      have hAE : IntervalIntegrable (fun s ↦ A * E s) volume 0 t :=
        ContinuousOn.intervalIntegrable_of_Icc ht.1
          ((continuousOn_const.mul hE_cont).mono (Icc_subset_Icc_right ht.2))
      rw [intervalIntegral.integral_add hAE intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith [hE_id t ht]
  have hgron := integral_gronwall_with_dissipation hT₁.le hA hB hE_cont continuousOn_const
    (fun _ _ ↦ le_rfl) hineq
  intro t ht
  have h1 := hgron t ht
  rw [intervalIntegral.integral_zero, add_zero, sub_zero, sub_zero] at h1
  have hE0_nn : 0 ≤ E 0 := integral_nonneg fun _ ↦ sq_nonneg _
  have hT_nn : 0 ≤ T := hT₁.le.trans hT₁_le
  have hBT : E 0 + B * T₁ ≤ E 0 + B * T := by nlinarith
  have hexp : Real.exp (A * t) ≤ Real.exp (A * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ht.2.trans hT₁_le) hA)
  exact h1.trans (mul_le_mul hBT hexp (Real.exp_pos _).le (by positivity))

/-- Qualitative uniform-in-time $L^2(\mathbb{R})$ bound for `∂_x^n (v^p * f)` on a smooth slab
when `v` is uniformly positive with bounded derivatives and `∂_x^j f` is uniformly in $L^2$ for all
`j ≤ n`. -/
theorem slab_rpow_mul_iteratedDeriv_l2 {T₁ c_s C_s : ℝ} (hc_s : 0 < c_s)
    {v f : ℝ × ℝ → ℝ} (p : ℝ) (n : ℕ)
    (hv_cd : ContDiffOn ℝ ∞ v (Icc 0 T₁ ×ˢ univ))
    (hf_cd : ContDiffOn ℝ ∞ f (Icc 0 T₁ ×ˢ univ))
    (hv_bd : ∀ t ∈ Icc 0 T₁, ∀ x, c_s ≤ v (t, x) ∧ v (t, x) ≤ C_s)
    (hv_M : ∀ k : ℕ, ∃ M ≥ 0, ∀ t ∈ Icc 0 T₁, ∀ x, |iteratedDeriv k (fun y ↦ v (t, y)) x| ≤ M)
    (hf_l2 : ∀ j ≤ n, ∃ K ≥ 0, ∀ t ∈ Icc 0 T₁,
      MemLp (iteratedDeriv j (fun y ↦ f (t, y))) 2 volume ∧
      (∫ x : ℝ, iteratedDeriv j (fun y ↦ f (t, y)) x ^ 2) ≤ K) :
    ∃ K ≥ 0, ∀ t ∈ Icc 0 T₁,
      MemLp (iteratedDeriv n (fun y ↦ v (t, y) ^ p * f (t, y))) 2 volume ∧
      (∫ x : ℝ, iteratedDeriv n (fun y ↦ v (t, y) ^ p * f (t, y)) x ^ 2) ≤ K := by
  choose Mv hMv_nn hMv_bd using hv_M
  let M_sup : ℝ := ∑ m ∈ Finset.range (n + 1), Mv m
  have hMsup_nn : 0 ≤ M_sup := Finset.sum_nonneg fun m _ ↦ hMv_nn m
  have hMsup_bd : ∀ m ≤ n, ∀ t ∈ Icc 0 T₁, ∀ x, |iteratedDeriv m (fun y ↦ v (t, y)) x| ≤ M_sup :=
    fun m hm t ht x ↦ (hMv_bd m t ht x).trans
      (Finset.single_le_sum (f := Mv) (fun k _ ↦ hMv_nn k) (Finset.mem_range.2 (by omega)))
  have hK_inf_ex : ∀ i : Fin (n + 1), ∃ K ≥ 0, ∀ t ∈ Icc 0 T₁, ∀ x,
      |iteratedDeriv i.1 (fun y ↦ v (t, y) ^ p) x| ≤ K := fun i ↦ by
    obtain ⟨⟨K, hK_nn, hK_bd⟩, _⟩ :=
      exists_iteratedDeriv_rpow_bounds i.1 p c_s C_s M_sup hc_s hMsup_nn
    exact ⟨K, hK_nn, fun t ht x ↦ hK_bd (fun y ↦ v (t, y)) (contDiff_snd_slice_slab hv_cd ht)
      (hv_bd t ht) (fun m hm y ↦ hMsup_bd m (hm.trans (Nat.le_of_lt_succ i.2)) t ht y) x⟩
  choose Ki hKi_nn hKi_bd using hK_inf_ex
  have hKf_ex : ∀ i : Fin (n + 1), ∃ K ≥ 0, ∀ t ∈ Icc 0 T₁,
      MemLp (iteratedDeriv (n - i.1) (fun y ↦ f (t, y))) 2 volume ∧
      (∫ x : ℝ, iteratedDeriv (n - i.1) (fun y ↦ f (t, y)) x ^ 2) ≤ K :=
    fun i ↦ hf_l2 (n - i.1) (Nat.sub_le n i.1)
  choose Kf hKf_nn hKf_bd using hKf_ex
  let K_tot : ℝ := ((Finset.univ : Finset (Fin (n + 1))).card : ℝ) *
    ∑ i : Fin (n + 1), ((n.choose i.1 : ℝ) * Ki i) ^ 2 * Kf i
  refine ⟨K_tot, mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hKf_nn i)), fun t ht ↦ ?_⟩
  have hv_sl := contDiff_snd_slice_slab hv_cd ht
  have hf_sl := contDiff_snd_slice_slab hf_cd ht
  have hv_pos : ∀ y, 0 < v (t, y) := fun y ↦ hc_s.trans_le (hv_bd t ht y).1
  have hpow_sl : ContDiff ℝ ∞ (fun y ↦ v (t, y) ^ p) :=
    contDiffOn_univ.1 (contDiffOn_rpow_of_pos hv_sl.contDiffOn (fun y _ ↦ hv_pos y) p)
  have hcont : Continuous (iteratedDeriv n (fun y ↦ v (t, y) ^ p * f (t, y))) :=
    (contDiff_iteratedDeriv_infty (hpow_sl.mul hf_sl) n).continuous
  refine memLp_two_and_integral_sq_le_of_abs_le_sum (Finset.univ : Finset (Fin (n + 1))) hcont
    (C := fun i ↦ (n.choose i.1 : ℝ) * Ki i) (M := Kf)
    (f := fun i ↦ iteratedDeriv (n - i.1) (fun y ↦ f (t, y)))
    (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hKi_nn i))
    (fun i _ ↦ hKf_bd i t ht) fun x ↦ ?_
  rw [iteratedDeriv_fun_mul (hpow_sl.of_le (by simp)).contDiffAt (hf_sl.of_le (by simp)).contDiffAt]
  calc |∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          iteratedDeriv i (fun y ↦ v (t, y) ^ p) x *
          iteratedDeriv (n - i) (fun y ↦ f (t, y)) x|
    _ ≤ ∑ i ∈ Finset.range (n + 1), |(n.choose i : ℝ) *
          iteratedDeriv i (fun y ↦ v (t, y) ^ p) x *
          iteratedDeriv (n - i) (fun y ↦ f (t, y)) x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (n + 1), |(n.choose i.1 : ℝ) *
          iteratedDeriv i.1 (fun y ↦ v (t, y) ^ p) x *
          iteratedDeriv (n - i.1) (fun y ↦ f (t, y)) x| := (Fin.sum_univ_eq_sum_range _ _).symm
    _ ≤ ∑ i : Fin (n + 1), ((n.choose i.1 : ℝ) * Ki i) *
          |iteratedDeriv (n - i.1) (fun y ↦ f (t, y)) x| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hKi_bd i t ht x) (Nat.cast_nonneg _)) (abs_nonneg _)

/-- Qualitative uniform-in-time $L^2(\mathbb{R})$ membership and bounds on a smooth admissible slab
for spatial derivatives of the Bresch–Desjardins effective velocity `h`, its time derivative `h_t`,
and the velocity time derivative `u_t`. -/
theorem slab_qualitative_deriv_l2 {γ α v_minus u_minus v_plus u_plus T₁ : ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hT₁ : 0 < T₁) {v u : ℝ × ℝ → ℝ}
    (hsol : IsSmoothSlabSolution γ α 0 T₁ v u)
    (hadm : SlabAdmissible v_minus u_minus v_plus u_plus 0 T₁ v u)
    (n : ℕ) :
    let h_eff : ℝ × ℝ → ℝ := bdEffectiveVelocity γ α 1 v u
    let ht_fn : ℝ × ℝ → ℝ := fun p ↦ -deriv (fun y ↦ v (p.1, y) ^ (-γ)) p.2
    let ut_fn : ℝ × ℝ → ℝ := fun p ↦
      deriv (fun y ↦ γ * v (p.1, y) ^ (-α - 1) * deriv (fun z ↦ u (p.1, z)) y -
        v (p.1, y) ^ (-γ)) p.2
    (∃ K ≥ 0, ∀ t ∈ Icc 0 T₁,
      MemLp (iteratedDeriv (n + 1) (fun y ↦ h_eff (t, y))) 2 volume ∧
      MemLp (iteratedDeriv (n + 1) (fun y ↦ ht_fn (t, y))) 2 volume ∧
      (∫ x : ℝ, iteratedDeriv (n + 1) (fun y ↦ h_eff (t, y)) x ^ 2) ≤ K ∧
      (∫ x : ℝ, iteratedDeriv (n + 1) (fun y ↦ ht_fn (t, y)) x ^ 2) ≤ K) ∧
    (∃ K ≥ 0, ∀ t ∈ Icc 0 T₁,
      MemLp (iteratedDeriv n (fun y ↦ ut_fn (t, y))) 2 volume ∧
      MemLp (iteratedDeriv (n + 1) (fun y ↦ ut_fn (t, y))) 2 volume ∧
      (∫ x : ℝ, iteratedDeriv n (fun y ↦ ut_fn (t, y)) x ^ 2) ≤ K ∧
      (∫ x : ℝ, iteratedDeriv (n + 1) (fun y ↦ ut_fn (t, y)) x ^ 2) ≤ K) := by
  intro h_eff ht_fn ut_fn
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  rcases hsol with ⟨hv_cd, hu_cd, ⟨c_s, hc_s, C_s, _, hv_bd⟩, hM, _, _⟩
  have hv_pos : ∀ t ∈ Icc 0 T₁, ∀ x, 0 < v (t, x) := fun t ht x ↦
    hc_s.trans_le (hv_bd t ht x).1
  have hv_M : ∀ k : ℕ, ∃ M ≥ 0, ∀ t ∈ Icc 0 T₁, ∀ x, |iteratedDeriv k (fun y ↦ v (t, y)) x| ≤ M :=
    fun k ↦ let ⟨M, hM0, h⟩ := hM k; ⟨M, hM0, fun t ht x ↦ (h t ht x).1⟩
  let vx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ v (p.1, y)) p.2
  let ux : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ u (p.1, y)) p.2
  have hvx_cd : ContDiffOn ℝ ∞ vx (Icc 0 T₁ ×ˢ univ) := by
    simpa only [vx, iteratedDeriv_one] using contDiffOn_iteratedDeriv_snd_of_contDiffOn hT₁ hv_cd 1
  have hux_cd : ContDiffOn ℝ ∞ ux (Icc 0 T₁ ×ˢ univ) := by
    simpa only [ux, iteratedDeriv_one] using contDiffOn_iteratedDeriv_snd_of_contDiffOn hT₁ hu_cd 1
  have hvx_l2 : ∀ j : ℕ, ∃ K ≥ 0, ∀ t ∈ Icc 0 T₁,
      MemLp (iteratedDeriv j (fun y ↦ vx (t, y))) 2 volume ∧
      (∫ x : ℝ, iteratedDeriv j (fun y ↦ vx (t, y)) x ^ 2) ≤ K := fun j ↦ by
    obtain ⟨K, hK_nn, hK_bd⟩ := hadm.2 (j + 1) (by omega)
    refine ⟨K, hK_nn, fun t ht ↦ ?_⟩
    have heq : iteratedDeriv j (fun y ↦ vx (t, y)) = iteratedDeriv (j + 1) (fun y ↦ v (t, y)) :=
      (iteratedDeriv_succ' (f := fun y ↦ v (t, y)) (n := j)).symm
    rw [heq]
    have h1 := hK_bd t ht
    have hle : (∫ x : ℝ, iteratedDeriv (j + 1) (fun y ↦ v (t, y)) x ^ 2) ≤ K := by
      have hsub := integral_mono h1.1.integrable_sq (h1.1.integrable_sq.add h1.2.1.integrable_sq)
        (fun x ↦ le_add_of_nonneg_right (sq_nonneg _))
      exact hsub.trans h1.2.2
    exact ⟨h1.1, hle⟩
  have hux_l2 : ∀ j : ℕ, ∃ K ≥ 0, ∀ t ∈ Icc 0 T₁,
      MemLp (iteratedDeriv j (fun y ↦ ux (t, y))) 2 volume ∧
      (∫ x : ℝ, iteratedDeriv j (fun y ↦ ux (t, y)) x ^ 2) ≤ K := fun j ↦ by
    obtain ⟨K, hK_nn, hK_bd⟩ := hadm.2 (j + 1) (by omega)
    refine ⟨K, hK_nn, fun t ht ↦ ?_⟩
    have heq : iteratedDeriv j (fun y ↦ ux (t, y)) = iteratedDeriv (j + 1) (fun y ↦ u (t, y)) :=
      (iteratedDeriv_succ' (f := fun y ↦ u (t, y)) (n := j)).symm
    rw [heq]
    have h1 := hK_bd t ht
    have hle : (∫ x : ℝ, iteratedDeriv (j + 1) (fun y ↦ u (t, y)) x ^ 2) ≤ K := by
      have hsub := integral_mono h1.2.1.integrable_sq (h1.1.integrable_sq.add h1.2.1.integrable_sq)
        (fun x ↦ le_add_of_nonneg_left (sq_nonneg _))
      exact hsub.trans h1.2.2
    exact ⟨h1.2.1, hle⟩
  have hrpow_l2 : ∀ (j : ℕ), 1 ≤ j → ∀ (p : ℝ), ∃ K ≥ 0, ∀ t ∈ Icc 0 T₁,
      MemLp (iteratedDeriv j (fun y ↦ v (t, y) ^ p)) 2 volume ∧
      (∫ x : ℝ, iteratedDeriv j (fun y ↦ v (t, y) ^ p) x ^ 2) ≤ K := fun j hj p ↦ by
    choose Mv hMv_nn hMv_bd using hv_M
    let M_inf : ℝ := ∑ m ∈ Finset.range j, Mv m
    have hMinf_nn : 0 ≤ M_inf := Finset.sum_nonneg fun m _ ↦ hMv_nn m
    choose Kv hKv_nn hKv_bd using fun m : Fin j ↦ hadm.2 (m.1 + 1) (by omega)
    let M_l2 : ℝ := ∑ m : Fin j, Kv m
    have hMl2_nn : 0 ≤ M_l2 := Finset.sum_nonneg fun m _ ↦ hKv_nn m
    obtain ⟨K, hK_nn, hK_bd⟩ := rpow_iteratedDeriv_l2_bound j hj p c_s C_s M_inf M_l2
      hc_s hMinf_nn hMl2_nn
    refine ⟨K, hK_nn, fun t ht ↦ hK_bd (fun y ↦ v (t, y)) (contDiff_snd_slice_slab hv_cd ht)
      (hv_bd t ht) (fun m hm y ↦ (hMv_bd m t ht y).trans
        (Finset.single_le_sum (f := Mv) (fun k _ ↦ hMv_nn k) (Finset.mem_range.2 hm)))
      fun m hm ↦ ?_⟩
    have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
    have hmj : m ≤ j := (Finset.mem_Icc.1 hm).2
    let idx : Fin j := ⟨m - 1, by omega⟩
    have hidx_eq : idx.1 + 1 = m := by dsimp only [idx]; omega
    have h1 := hKv_bd idx t ht
    rw [hidx_eq] at h1
    have hle : (∫ x : ℝ, iteratedDeriv m (fun y ↦ v (t, y)) x ^ 2) ≤ M_l2 := by
      have hsub := integral_mono h1.1.integrable_sq (h1.1.integrable_sq.add h1.2.1.integrable_sq)
        (fun x ↦ le_add_of_nonneg_right (sq_nonneg _))
      exact (hsub.trans h1.2.2).trans
        (Finset.single_le_sum (f := Kv) (fun k _ ↦ hKv_nn k) (Finset.mem_univ idx))
    exact ⟨h1.1, hle⟩
  obtain ⟨K_a_vx, hKavx_nn, hKavx_bd⟩ := slab_rpow_mul_iteratedDeriv_l2 hc_s (-α - 1) (n + 1)
    hv_cd hvx_cd hv_bd hv_M (fun j _ ↦ hvx_l2 j)
  obtain ⟨K_u, hKu_nn, hKu_bd⟩ := hadm.2 (n + 1) (by omega)
  obtain ⟨K_ht, hKht_nn, hKht_bd⟩ := hrpow_l2 (n + 2) (by omega) (-γ)
  obtain ⟨K_aux1, hKaux1_nn, hKaux1_bd⟩ := slab_rpow_mul_iteratedDeriv_l2 hc_s (-α - 1) (n + 1)
    hv_cd hux_cd hv_bd hv_M (fun j _ ↦ hux_l2 j)
  obtain ⟨K_aux2, hKaux2_nn, hKaux2_bd⟩ := slab_rpow_mul_iteratedDeriv_l2 hc_s (-α - 1) (n + 2)
    hv_cd hux_cd hv_bd hv_M (fun j _ ↦ hux_l2 j)
  obtain ⟨K_p1, hKp1_nn, hKp1_bd⟩ := hrpow_l2 (n + 1) (by omega) (-γ)
  obtain ⟨K_p2, hKp2_nn, hKp2_bd⟩ := hrpow_l2 (n + 2) (by omega) (-γ)
  have hsub_l2 : ∀ {f₁ f₂ : ℝ → ℝ} {c₁ c₂ M₁ M₂ : ℝ}, 0 ≤ c₁ → 0 ≤ c₂ →
      MemLp f₁ 2 volume → MemLp f₂ 2 volume →
      (∫ x : ℝ, f₁ x ^ 2) ≤ M₁ → (∫ x : ℝ, f₂ x ^ 2) ≤ M₂ →
      MemLp (fun x ↦ c₁ * f₁ x - c₂ * f₂ x) 2 volume ∧
      (∫ x : ℝ, (c₁ * f₁ x - c₂ * f₂ x) ^ 2) ≤ 2 * (c₁ ^ 2 * M₁ + c₂ ^ 2 * M₂) := by
    intro f₁ f₂ c₁ c₂ M₁ M₂ _ _ hf₁ hf₂ hM₁ hM₂
    have hmem : MemLp (fun x ↦ c₁ * f₁ x - c₂ * f₂ x) 2 volume :=
      (hf₁.const_mul c₁).sub (hf₂.const_mul c₂)
    refine ⟨hmem, ?_⟩
    have hpt : ∀ x : ℝ, (c₁ * f₁ x - c₂ * f₂ x) ^ 2 ≤
        2 * c₁ ^ 2 * f₁ x ^ 2 + 2 * c₂ ^ 2 * f₂ x ^ 2 := fun x ↦ by
      linarith [sq_nonneg (c₁ * f₁ x + c₂ * f₂ x)]
    have hint_r : Integrable (fun x ↦ 2 * c₁ ^ 2 * f₁ x ^ 2 + 2 * c₂ ^ 2 * f₂ x ^ 2) volume :=
      (hf₁.integrable_sq.const_mul _).add (hf₂.integrable_sq.const_mul _)
    calc (∫ x : ℝ, (c₁ * f₁ x - c₂ * f₂ x) ^ 2)
      _ ≤ ∫ x : ℝ, (2 * c₁ ^ 2 * f₁ x ^ 2 + 2 * c₂ ^ 2 * f₂ x ^ 2) :=
          integral_mono hmem.integrable_sq hint_r hpt
      _ = 2 * c₁ ^ 2 * (∫ x : ℝ, f₁ x ^ 2) + 2 * c₂ ^ 2 * (∫ x : ℝ, f₂ x ^ 2) := by
          rw [integral_add (hf₁.integrable_sq.const_mul _) (hf₂.integrable_sq.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * (c₁ ^ 2 * M₁ + c₂ ^ 2 * M₂) := by nlinarith
  refine ⟨⟨max (2 * (1 ^ 2 * K_u + γ ^ 2 * K_a_vx)) K_ht,
      le_trans hKht_nn (le_max_right _ _), fun t ht ↦ ?_⟩,
    ⟨max (2 * (γ ^ 2 * K_aux1 + 1 ^ 2 * K_p1)) (2 * (γ ^ 2 * K_aux2 + 1 ^ 2 * K_p2)),
      le_trans (by positivity) (le_max_left _ _), fun t ht ↦ ?_⟩⟩
  · have hv_sl := contDiff_snd_slice_slab hv_cd ht
    have hu_sl := contDiff_snd_slice_slab hu_cd ht
    have hpow_sl : ContDiff ℝ ∞ (fun y ↦ v (t, y) ^ (-α - 1)) :=
      contDiffOn_univ.1 (contDiffOn_rpow_of_pos hv_sl.contDiffOn (fun y _ ↦ hv_pos t ht y) (-α - 1))
    have hterm_sl : ContDiff ℝ ∞ (fun y ↦ v (t, y) ^ (-α - 1) * vx (t, y)) :=
      hpow_sl.mul (contDiff_snd_slice_slab hvx_cd ht)
    have hh_eq : iteratedDeriv (n + 1) (fun y ↦ h_eff (t, y)) =
        fun x ↦ 1 * iteratedDeriv (n + 1) (fun y ↦ u (t, y)) x -
          γ * iteratedDeriv (n + 1) (fun y ↦ v (t, y) ^ (-α - 1) * vx (t, y)) x := by
      have hslice : (fun y ↦ h_eff (t, y)) =
          fun y ↦ u (t, y) - γ * (v (t, y) ^ (-α - 1) * vx (t, y)) := by
        ext y
        have hbd := bdEffectiveVelocity_eq_sub_rpow_deriv (ν := 1) (v := v) (p := (t, y))
          hγ_pos.ne' hα.ne' u (Eventually.of_forall fun z ↦ hv_pos t ht z)
          (hv_sl.differentiable (by simp) y)
        dsimp only [h_eff, vx]
        rw [hbd]; ring
      ext x
      rw [hslice, iteratedDeriv_fun_sub (hu_sl.of_le (by simp)).contDiffAt
        ((contDiff_const.mul hterm_sl).of_le (by simp)).contDiffAt,
        iteratedDeriv_const_mul_field, one_mul]
    have hht_eq : iteratedDeriv (n + 1) (fun y ↦ ht_fn (t, y)) =
        fun x ↦ -iteratedDeriv (n + 2) (fun y ↦ v (t, y) ^ (-γ)) x := by
      have hslice : (fun y ↦ ht_fn (t, y)) = fun y ↦ -deriv (fun z ↦ v (t, z) ^ (-γ)) y := rfl
      ext x
      rw [hslice, iteratedDeriv_fun_neg, ← iteratedDeriv_succ']
    have hu_t := hKu_bd t ht
    have hu_le : (∫ x : ℝ, iteratedDeriv (n + 1) (fun y ↦ u (t, y)) x ^ 2) ≤ K_u :=
      (integral_mono hu_t.2.1.integrable_sq (hu_t.1.integrable_sq.add hu_t.2.1.integrable_sq)
        (fun x ↦ le_add_of_nonneg_left (sq_nonneg _))).trans hu_t.2.2
    have hhh := hsub_l2 zero_le_one hγ_pos.le hu_t.2.1 (hKavx_bd t ht).1 hu_le (hKavx_bd t ht).2
    have hht_m := hKht_bd t ht
    refine ⟨hh_eq ▸ hhh.1, hht_eq ▸ hht_m.1.neg, ?_, ?_⟩
    · rw [hh_eq]; exact hhh.2.trans (le_max_left _ _)
    · rw [hht_eq]
      simpa only [neg_sq] using hht_m.2.trans (le_max_right _ _)
  · have hv_sl := contDiff_snd_slice_slab hv_cd ht
    have hux_sl := contDiff_snd_slice_slab hux_cd ht
    have hpow_a : ContDiff ℝ ∞ (fun y ↦ v (t, y) ^ (-α - 1)) :=
      contDiffOn_univ.1 (contDiffOn_rpow_of_pos hv_sl.contDiffOn (fun y _ ↦ hv_pos t ht y) (-α - 1))
    have hpow_p : ContDiff ℝ ∞ (fun y ↦ v (t, y) ^ (-γ)) :=
      contDiffOn_univ.1 (contDiffOn_rpow_of_pos hv_sl.contDiffOn (fun y _ ↦ hv_pos t ht y) (-γ))
    have hterm_sl : ContDiff ℝ ∞ (fun y ↦ v (t, y) ^ (-α - 1) * ux (t, y)) := hpow_a.mul hux_sl
    have hut_iter : ∀ m : ℕ, iteratedDeriv m (fun y ↦ ut_fn (t, y)) =
        fun x ↦ γ * iteratedDeriv (m + 1) (fun y ↦ v (t, y) ^ (-α - 1) * ux (t, y)) x -
          1 * iteratedDeriv (m + 1) (fun y ↦ v (t, y) ^ (-γ)) x := fun m ↦ by
      have hslice : (fun y ↦ ut_fn (t, y)) =
          deriv (fun y ↦ γ * (v (t, y) ^ (-α - 1) * ux (t, y)) - v (t, y) ^ (-γ)) := by
        ext y; dsimp only [ut_fn, ux]
        congr 1; ext z; ring
      ext x
      rw [hslice, ← iteratedDeriv_succ',
        iteratedDeriv_fun_sub ((contDiff_const.mul hterm_sl).of_le (by simp)).contDiffAt
          (hpow_p.of_le (by simp)).contDiffAt,
        iteratedDeriv_const_mul_field, one_mul]
    have h1 := hsub_l2 hγ_pos.le zero_le_one (hKaux1_bd t ht).1 (hKp1_bd t ht).1
      (hKaux1_bd t ht).2 (hKp1_bd t ht).2
    have h2 := hsub_l2 hγ_pos.le zero_le_one (hKaux2_bd t ht).1 (hKp2_bd t ht).1
      (hKaux2_bd t ht).2 (hKp2_bd t ht).2
    refine ⟨hut_iter n ▸ h1.1, hut_iter (n + 1) ▸ h2.1, ?_, ?_⟩
    · rw [hut_iter n]; exact h1.2.trans (le_max_left _ _)
    · rw [hut_iter (n + 1)]; exact h2.2.trans (le_max_right _ _)

end SobolevBootstrapTools

end CompressibleNavierStokes

end
