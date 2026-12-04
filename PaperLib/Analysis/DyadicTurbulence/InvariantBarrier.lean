module

public import PaperLib.Analysis.DyadicTurbulence.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mode-by-Mode Invariant Critical-to-Superexponential Barrier

This module (under standard Lean axioms) proves that whenever $\lambda > 1$, $\beta \ge 2$, and
nonnegative unforced
initial data $\{a_{n+1}\}$ vanishes above shell $J$ and satisfies the small scaling-critical bound
$a_{n+1} \le \eta \lambda^{-(\beta - 2)(n + 1)}$ on shells $n < J$, the Duhamel positivity
representation propagates:
1. the scaling-critical envelope $0 \le u_{n+1}(t) \le 2\eta \lambda^{-(\beta - 2)(n + 1)}$ on
   shells $n < J$;
2. the superexponential cutoff $0 \le u_{J + m + 1}(t) \le 2\eta \lambda^{-(\beta - 2) J -
   R(m + 1)}$ for all $m \in \mathbb{N}$; and
3. the global uniform decay $0 \le u_{n+1}(t) \le 2\eta \lambda^{(R - (\beta - 2)) J}
   \lambda^{-\gamma(n + 1)}$ for all $\gamma \le R$, $n \in \mathbb{N}$, and $t \in [0, T]$.

## Main declarations

* `DyadicModel.dyadic_invariant_barrier_low`
* `DyadicModel.dyadic_invariant_barrier_high`
* `DyadicModel.dyadic_invariant_barrier`
-/

@[expose] public section

namespace DyadicModel

open MeasureTheory Set

private lemma dyadic_unforced_step_bound {lam beta T B : ℝ} {a : ℕ → ℝ} {u : ℕ → ℝ → ℝ}
    (hlam : 0 < lam) (ha : ∀ m : ℕ, 0 ≤ a (m + 1))
    (hu : IsDyadicSolution lam beta T a (fun _ _ ↦ 0) u)
    (n : ℕ) (hB_nonneg : 0 ≤ B) (hB : ∀ s ∈ Icc 0 T, u n s ≤ B) :
    ∀ t ∈ Icc 0 T,
      u (n + 1) t ≤ a (n + 1) + lam ^ ((beta - 2) * ((n + 1 : ℕ) : ℝ)) * B ^ 2 := by
  intro t ht
  have hT : 0 ≤ T := le_trans ht.1 ht.2
  have hunonneg := dyadic_nonneg_all hu (le_of_lt hlam) ha
  rw [dyadic_positivity_formula hu n (fun _ _ ↦ rfl) ⟨le_rfl, hT⟩ ⟨ht.1, ht.2⟩, hu.2.2.1 n]
  set c : ℝ := lam ^ (2 * ((n + 1 : ℕ) : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hlam _
  set p : ℝ → ℝ := fun σ ↦ c + lam ^ (beta * ((n + 2 : ℕ) : ℝ)) * u (n + 2) σ
  have hp_cont : ContinuousOn p (Icc 0 T) :=
    continuousOn_const.add (continuousOn_const.mul (hu.continuousOn (n + 2)))
  have hp_ge : ∀ σ ∈ Icc 0 T, c ≤ p σ := fun σ hσ ↦ by
    dsimp only [p]
    linarith [mul_nonneg (Real.rpow_nonneg (le_of_lt hlam) (beta * ((n + 2 : ℕ) : ℝ)))
      (hunonneg (n + 2) σ hσ)]
  have h_first : a (n + 1) * Real.exp (-∫ σ in (0 : ℝ)..t, p σ) ≤ a (n + 1) := by
    have hp_nonneg : 0 ≤ ∫ σ in (0 : ℝ)..t, p σ :=
      intervalIntegral.integral_nonneg ht.1 (fun σ hσ ↦
        le_trans (le_of_lt hc_pos) (hp_ge σ ⟨hσ.1, le_trans hσ.2 ht.2⟩))
    have hexp_le : Real.exp (-∫ σ in (0 : ℝ)..t, p σ) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith)
    nlinarith [ha n]
  have h_exp_int : ∫ s in (0 : ℝ)..t, Real.exp (c * (s - t)) ≤ c⁻¹ := by
    set G : ℝ → ℝ := fun s ↦ c⁻¹ * Real.exp (c * (s - t))
    have hG_cont : ContinuousOn G (Icc 0 t) :=
      continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
    have hG_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt G (Real.exp (c * (s - t))) s := by
      intro s _
      have hd1 : HasDerivAt (fun x ↦ c * (x - t)) (c * 1) s :=
        ((hasDerivAt_id s).sub_const t).const_mul c
      have hd2 : HasDerivAt G (c⁻¹ * (Real.exp (c * (s - t)) * (c * 1))) s :=
        hd1.exp.const_mul c⁻¹
      have hsimp : c⁻¹ * (Real.exp (c * (s - t)) * (c * 1)) = Real.exp (c * (s - t)) := by
        field_simp [ne_of_gt hc_pos]
      rwa [hsimp] at hd2
    have h_int_exp : IntervalIntegrable (fun s ↦ Real.exp (c * (s - t))) volume 0 t :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
        |>.intervalIntegrable 0 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hG_cont hG_deriv h_int_exp]
    have hGt : G t = c⁻¹ := by simp [G]
    have hG0 : 0 ≤ G 0 := mul_nonneg (inv_nonneg.2 (le_of_lt hc_pos)) (le_of_lt (Real.exp_pos _))
    linarith
  have h_second :
      (∫ s in (0 : ℝ)..t, Real.exp (-∫ σ in s..t, p σ) *
        (lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * u n s ^ 2)) ≤
      lam ^ ((beta - 2) * ((n + 1 : ℕ) : ℝ)) * B ^ 2 := by
    have hp_int_0t : IntervalIntegrable p volume 0 t :=
      (hp_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hP_cont : ContinuousOn (fun s ↦ ∫ σ in (0 : ℝ)..s, p σ) (Icc 0 t) := by
      have hp_u : IntegrableOn p (uIcc 0 t) volume := by
        rw [uIcc_of_le ht.1, integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).1 hp_int_0t
      simpa [uIcc_of_le ht.1] using intervalIntegral.continuousOn_primitive_interval hp_u
    have h_lhs_cont : ContinuousOn
        (fun s ↦ Real.exp (-∫ σ in s..t, p σ) *
          (lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * u n s ^ 2)) (Icc 0 t) := by
      have hexp_eq : ContinuousOn
          (fun s ↦ Real.exp ((∫ σ in (0 : ℝ)..s, p σ) - ∫ σ in (0 : ℝ)..t, p σ)) (Icc 0 t) :=
        Real.continuous_exp.comp_continuousOn (hP_cont.sub continuousOn_const)
      refine (hexp_eq.congr (fun s hs ↦ ?_)).mul
        (continuousOn_const.mul (((hu.continuousOn n).mono (Icc_subset_Icc_right ht.2)).pow 2))
      have h1 : IntervalIntegrable p volume 0 s :=
        hp_int_0t.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le ht.1]))
      have h2 : IntervalIntegrable p volume s t :=
        hp_int_0t.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le ht.1]) right_mem_uIcc)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
      congr 1; linarith
    have h_rhs_int : IntervalIntegrable
        (fun s ↦ Real.exp (c * (s - t)) * (lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * B ^ 2))
        volume 0 t :=
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
        continuous_const).intervalIntegrable 0 t
    have h_mono : (∫ s in (0 : ℝ)..t, Real.exp (-∫ σ in s..t, p σ) *
          (lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * u n s ^ 2)) ≤
        ∫ s in (0 : ℝ)..t,
          Real.exp (c * (s - t)) * (lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * B ^ 2) := by
      refine intervalIntegral.integral_mono_on ht.1
        (h_lhs_cont.intervalIntegrable_of_Icc ht.1) h_rhs_int (fun s hs ↦ ?_)
      have hs0T : s ∈ Icc 0 T := ⟨hs.1, le_trans hs.2 ht.2⟩
      have hp_st : IntervalIntegrable p volume s t :=
        hp_int_0t.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le ht.1]) right_mem_uIcc)
      have hp_low : (t - s) * c ≤ ∫ σ in s..t, p σ := by
        have hconst : ∫ _ in s..t, c = (t - s) * c := by simp
        rw [← hconst]
        exact intervalIntegral.integral_mono_on hs.2 intervalIntegrable_const hp_st
          (fun σ hσ ↦ hp_ge σ ⟨le_trans hs.1 hσ.1, le_trans hσ.2 ht.2⟩)
      have hexp_le : Real.exp (-∫ σ in s..t, p σ) ≤ Real.exp (c * (s - t)) :=
        Real.exp_le_exp.2 (by linarith)
      have hsq_le : u n s ^ 2 ≤ B ^ 2 :=
        sq_le_sq' (by linarith [hunonneg n s hs0T, hB_nonneg]) (hB s hs0T)
      have hfac_le : lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * u n s ^ 2 ≤
          lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * B ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (Real.rpow_nonneg (le_of_lt hlam) _)
      exact mul_le_mul hexp_le hfac_le
        (mul_nonneg (Real.rpow_nonneg (le_of_lt hlam) _) (sq_nonneg _))
        (le_of_lt (Real.exp_pos _))
    have hpow_combine : c⁻¹ * (lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * B ^ 2) =
        lam ^ ((beta - 2) * ((n + 1 : ℕ) : ℝ)) * B ^ 2 := by
      have hc_inv : c⁻¹ = lam ^ (-(2 * ((n + 1 : ℕ) : ℝ))) := by
        dsimp only [c]; rw [← Real.rpow_neg (le_of_lt hlam)]
      rw [← mul_assoc, hc_inv, ← Real.rpow_add hlam]
      congr 2; ring
    calc (∫ s in (0 : ℝ)..t, Real.exp (-∫ σ in s..t, p σ) *
            (lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * u n s ^ 2))
        ≤ ∫ s in (0 : ℝ)..t,
            Real.exp (c * (s - t)) * (lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * B ^ 2) := h_mono
      _ = (∫ s in (0 : ℝ)..t, Real.exp (c * (s - t))) *
            (lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * B ^ 2) :=
          intervalIntegral.integral_mul_const _ _
      _ ≤ c⁻¹ * (lam ^ (beta * ((n + 1 : ℕ) : ℝ)) * B ^ 2) :=
          mul_le_mul_of_nonneg_right h_exp_int
            (mul_nonneg (Real.rpow_nonneg (le_of_lt hlam) _) (sq_nonneg _))
      _ = lam ^ ((beta - 2) * ((n + 1 : ℕ) : ℝ)) * B ^ 2 := hpow_combine
  linarith

/-- Low-shell critical barrier: on shells $n < J$, small scaling-critical initial data
$0 \le a_{n+1} \le \eta \lambda^{-(\beta - 2)(n + 1)}$ propagates to
$0 \le u_{n+1}(t) \le 2\eta \lambda^{-(\beta - 2)(n + 1)}$ on $[0, T]$. -/
theorem dyadic_invariant_barrier_low {lam beta T η : ℝ} {J : ℕ} {a : ℕ → ℝ} {u : ℕ → ℝ → ℝ}
    (hlam : 1 < lam) (hη : 0 ≤ η)
    (hη1 : 4 * η * lam ^ (2 * (beta - 2)) ≤ 1)
    (ha_low : ∀ n < J, 0 ≤ a (n + 1) ∧
      a (n + 1) ≤ η * lam ^ (-(beta - 2) * ((n + 1 : ℕ) : ℝ)))
    (ha_high : ∀ n ≥ J, a (n + 1) = 0)
    (hu : IsDyadicSolution lam beta T a (fun _ _ ↦ 0) u) :
    ∀ n < J, ∀ t ∈ Set.Icc 0 T,
      0 ≤ u (n + 1) t ∧ u (n + 1) t ≤ 2 * η * lam ^ (-(beta - 2) * ((n + 1 : ℕ) : ℝ)) := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have ha_nonneg : ∀ m : ℕ, 0 ≤ a (m + 1) := fun m ↦ by
    by_cases hm : m < J
    · exact (ha_low m hm).1
    · rw [ha_high m (le_of_not_gt hm)]
  have hunonneg := dyadic_nonneg_all hu (le_of_lt hlam0) ha_nonneg
  intro n
  induction n with
  | zero =>
    intro hn t ht
    refine ⟨hunonneg 1 t ht, ?_⟩
    have hstep := dyadic_unforced_step_bound hlam0 ha_nonneg hu 0 le_rfl
      (fun s hs ↦ by rw [hu.1 s hs]) t ht
    have hpow_pos : 0 ≤ lam ^ (-(beta - 2) * ((0 + 1 : ℕ) : ℝ)) :=
      Real.rpow_nonneg (le_of_lt hlam0) _
    have ha0 := (ha_low 0 hn).2
    nlinarith
  | succ r ih =>
    intro hr t ht
    refine ⟨hunonneg (r + 2) t ht, ?_⟩
    have ih_r := ih (Nat.lt_of_succ_lt hr)
    set B : ℝ := 2 * η * lam ^ (-(beta - 2) * ((r + 1 : ℕ) : ℝ))
    have hB_nonneg : 0 ≤ B :=
      mul_nonneg (mul_nonneg (by norm_num) hη) (Real.rpow_nonneg (le_of_lt hlam0) _)
    have hstep := dyadic_unforced_step_bound hlam0 ha_nonneg hu (r + 1) hB_nonneg
      (fun s hs ↦ (ih_r s hs).2) t ht
    have hB_sq : lam ^ ((beta - 2) * ((r + 2 : ℕ) : ℝ)) * B ^ 2 =
        (4 * η * lam ^ (2 * (beta - 2))) *
          (η * lam ^ (-(beta - 2) * ((r + 2 : ℕ) : ℝ))) := by
      dsimp only [B]
      rw [mul_pow, ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul (le_of_lt hlam0)]
      have hexp : lam ^ ((beta - 2) * ((r + 2 : ℕ) : ℝ)) *
          lam ^ (-(beta - 2) * ((r + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) =
          lam ^ (2 * (beta - 2)) *
            lam ^ (-(beta - 2) * ((r + 2 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hlam0, ← Real.rpow_add hlam0]
        congr 1; push_cast; ring
      calc lam ^ ((beta - 2) * ((r + 2 : ℕ) : ℝ)) *
              ((2 * η) ^ 2 * lam ^ (-(beta - 2) * ((r + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)))
          = (2 * η) ^ 2 * (lam ^ ((beta - 2) * ((r + 2 : ℕ) : ℝ)) *
              lam ^ (-(beta - 2) * ((r + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))) := by ring
        _ = (2 * η) ^ 2 * (lam ^ (2 * (beta - 2)) *
              lam ^ (-(beta - 2) * ((r + 2 : ℕ) : ℝ))) := by rw [hexp]
        _ = _ := by ring
    have htail_nonneg : 0 ≤ η * lam ^ (-(beta - 2) * ((r + 2 : ℕ) : ℝ)) :=
      mul_nonneg hη (Real.rpow_nonneg (le_of_lt hlam0) _)
    have hquad_le : lam ^ ((beta - 2) * ((r + 2 : ℕ) : ℝ)) * B ^ 2 ≤
        η * lam ^ (-(beta - 2) * ((r + 2 : ℕ) : ℝ)) := by
      rw [hB_sq]
      nlinarith
    have ha_r := (ha_low (r + 1) hr).2
    change u (r + 2) t ≤ 2 * η * lam ^ (-(beta - 2) * ((r + 2 : ℕ) : ℝ))
    linarith

/-- High-shell superexponential barrier: above the cutoff shell $J$,
$0 \le u_{J + m + 1}(t) \le 2\eta \lambda^{-(\beta - 2) J - R(m + 1)}$ holds on $[0, T]$ for all
$m \in \mathbb{N}$. -/
theorem dyadic_invariant_barrier_high {lam beta T R η : ℝ} {J : ℕ} {a : ℕ → ℝ}
    {u : ℕ → ℝ → ℝ} (hlam : 1 < lam) (hR : beta - 2 ≤ R) (hη : 0 ≤ η)
    (hη1 : 4 * η * lam ^ (2 * (beta - 2)) ≤ 1)
    (hη2 : 2 * η * lam ^ (beta - 2 + R) ≤ 1)
    (ha_low : ∀ n < J, 0 ≤ a (n + 1) ∧
      a (n + 1) ≤ η * lam ^ (-(beta - 2) * ((n + 1 : ℕ) : ℝ)))
    (ha_high : ∀ n ≥ J, a (n + 1) = 0)
    (hu : IsDyadicSolution lam beta T a (fun _ _ ↦ 0) u) :
    ∀ m : ℕ, ∀ t ∈ Set.Icc 0 T,
      0 ≤ u (J + m + 1) t ∧
        u (J + m + 1) t ≤ 2 * η * lam ^ (-(beta - 2) * (J : ℝ) - R * ((m + 1 : ℕ) : ℝ)) := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a (k + 1) := fun k ↦ by
    by_cases hk : k < J
    · exact (ha_low k hk).1
    · rw [ha_high k (le_of_not_gt hk)]
  have hunonneg := dyadic_nonneg_all hu (le_of_lt hlam0) ha_nonneg
  have hlow := dyadic_invariant_barrier_low hlam hη hη1 ha_low ha_high hu
  intro m
  induction m with
  | zero =>
    intro t ht
    refine ⟨hunonneg (J + 1) t ht, ?_⟩
    cases J with
    | zero =>
      have hstep := dyadic_unforced_step_bound hlam0 ha_nonneg hu 0 le_rfl
        (fun s hs ↦ by rw [hu.1 s hs]) t ht
      rw [ha_high 0 le_rfl] at hstep
      have hrhs_nonneg :
          0 ≤ 2 * η * lam ^ (-(beta - 2) * ((0 : ℕ) : ℝ) - R * ((0 + 1 : ℕ) : ℝ)) :=
        mul_nonneg (mul_nonneg (by norm_num) hη) (Real.rpow_nonneg (le_of_lt hlam0) _)
      change u 1 t ≤ _
      linarith
    | succ r =>
      set B : ℝ := 2 * η * lam ^ (-(beta - 2) * ((r + 1 : ℕ) : ℝ))
      have hB_nonneg : 0 ≤ B :=
        mul_nonneg (mul_nonneg (by norm_num) hη) (Real.rpow_nonneg (le_of_lt hlam0) _)
      have hstep := dyadic_unforced_step_bound hlam0 ha_nonneg hu (r + 1) hB_nonneg
        (fun s hs ↦ (hlow r (Nat.lt_succ_self r) s hs).2) t ht
      rw [ha_high (r + 1) le_rfl, zero_add] at hstep
      have hB_sq : lam ^ ((beta - 2) * ((r + 2 : ℕ) : ℝ)) * B ^ 2 =
          (2 * η * lam ^ (beta - 2 + R)) *
            (2 * η * lam ^ (-(beta - 2) * ((r + 1 : ℕ) : ℝ) - R * ((0 + 1 : ℕ) : ℝ))) := by
        dsimp only [B]
        rw [mul_pow, ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul (le_of_lt hlam0)]
        have hexp : lam ^ ((beta - 2) * ((r + 2 : ℕ) : ℝ)) *
            lam ^ (-(beta - 2) * ((r + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) =
            lam ^ (beta - 2 + R) *
              lam ^ (-(beta - 2) * ((r + 1 : ℕ) : ℝ) - R * ((0 + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add hlam0, ← Real.rpow_add hlam0]
          congr 1; push_cast; ring
        calc lam ^ ((beta - 2) * ((r + 2 : ℕ) : ℝ)) *
                ((2 * η) ^ 2 * lam ^ (-(beta - 2) * ((r + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)))
            = (2 * η) ^ 2 * (lam ^ ((beta - 2) * ((r + 2 : ℕ) : ℝ)) *
                lam ^ (-(beta - 2) * ((r + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))) := by ring
          _ = (2 * η) ^ 2 * (lam ^ (beta - 2 + R) *
                lam ^ (-(beta - 2) * ((r + 1 : ℕ) : ℝ) - R * ((0 + 1 : ℕ) : ℝ))) := by rw [hexp]
          _ = _ := by ring
      have htail_nonneg :
          0 ≤ 2 * η * lam ^ (-(beta - 2) * ((r + 1 : ℕ) : ℝ) - R * ((0 + 1 : ℕ) : ℝ)) :=
        mul_nonneg (mul_nonneg (by norm_num) hη) (Real.rpow_nonneg (le_of_lt hlam0) _)
      rw [hB_sq] at hstep
      change u (r + 2) t ≤ 2 * η * lam ^ (-(beta - 2) * ((r + 1 : ℕ) : ℝ) - R * ((0 + 1 : ℕ) : ℝ))
      nlinarith
  | succ m ih =>
    intro t ht
    refine ⟨hunonneg (J + m + 2) t ht, ?_⟩
    set B : ℝ := 2 * η * lam ^ (-(beta - 2) * (J : ℝ) - R * ((m + 1 : ℕ) : ℝ))
    have hB_nonneg : 0 ≤ B :=
      mul_nonneg (mul_nonneg (by norm_num) hη) (Real.rpow_nonneg (le_of_lt hlam0) _)
    have hstep := dyadic_unforced_step_bound hlam0 ha_nonneg hu (J + m + 1) hB_nonneg
      (fun s hs ↦ (ih s hs).2) t ht
    rw [ha_high (J + m + 1) (by omega), zero_add] at hstep
    have hB_sq : lam ^ ((beta - 2) * ((J + m + 2 : ℕ) : ℝ)) * B ^ 2 =
        (2 * η * lam ^ (beta - 2 + R + (beta - 2 - R) * ((m + 1 : ℕ) : ℝ))) *
          (2 * η * lam ^ (-(beta - 2) * (J : ℝ) - R * ((m + 2 : ℕ) : ℝ))) := by
      dsimp only [B]
      rw [mul_pow, ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul (le_of_lt hlam0)]
      have hexp : lam ^ ((beta - 2) * ((J + m + 2 : ℕ) : ℝ)) *
          lam ^ ((-(beta - 2) * (J : ℝ) - R * ((m + 1 : ℕ) : ℝ)) * ((2 : ℕ) : ℝ)) =
          lam ^ (beta - 2 + R + (beta - 2 - R) * ((m + 1 : ℕ) : ℝ)) *
            lam ^ (-(beta - 2) * (J : ℝ) - R * ((m + 2 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hlam0, ← Real.rpow_add hlam0]
        congr 1; push_cast; ring
      calc lam ^ ((beta - 2) * ((J + m + 2 : ℕ) : ℝ)) *
              ((2 * η) ^ 2 *
                lam ^ ((-(beta - 2) * (J : ℝ) - R * ((m + 1 : ℕ) : ℝ)) * ((2 : ℕ) : ℝ)))
          = (2 * η) ^ 2 * (lam ^ ((beta - 2) * ((J + m + 2 : ℕ) : ℝ)) *
              lam ^ ((-(beta - 2) * (J : ℝ) - R * ((m + 1 : ℕ) : ℝ)) * ((2 : ℕ) : ℝ))) := by ring
        _ = (2 * η) ^ 2 *
              (lam ^ (beta - 2 + R + (beta - 2 - R) * ((m + 1 : ℕ) : ℝ)) *
                lam ^ (-(beta - 2) * (J : ℝ) - R * ((m + 2 : ℕ) : ℝ))) := by rw [hexp]
        _ = _ := by ring
    have hexp_le :
        beta - 2 + R + (beta - 2 - R) * ((m + 1 : ℕ) : ℝ) ≤ beta - 2 + R := by
      have hm1 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hfac_le :
        2 * η * lam ^ (beta - 2 + R + (beta - 2 - R) * ((m + 1 : ℕ) : ℝ)) ≤ 1 := by
      calc 2 * η * lam ^ (beta - 2 + R + (beta - 2 - R) * ((m + 1 : ℕ) : ℝ))
          ≤ 2 * η * lam ^ (beta - 2 + R) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (le_of_lt hlam) hexp_le) (by linarith)
        _ ≤ 1 := hη2
    have htail_nonneg : 0 ≤ 2 * η * lam ^ (-(beta - 2) * (J : ℝ) - R * ((m + 2 : ℕ) : ℝ)) :=
      mul_nonneg (mul_nonneg (by norm_num) hη) (Real.rpow_nonneg (le_of_lt hlam0) _)
    rw [hB_sq] at hstep
    change u (J + m + 2) t ≤ 2 * η * lam ^ (-(beta - 2) * (J : ℝ) - R * ((m + 2 : ℕ) : ℝ))
    nlinarith

/-- Global uniform rapid-decay bound across all shells: under the hypotheses of
`dyadic_invariant_barrier_high`, for every $\gamma \le R$, every dyadic solution $u$ on $[0, T]$
satisfies $0 \le u_{n+1}(t) \le 2\eta \lambda^{(R - (\beta - 2)) J} \lambda^{-\gamma(n + 1)}$ for
all $n \in \mathbb{N}$ and $t \in [0, T]$. -/
theorem dyadic_invariant_barrier {lam beta T R γ η : ℝ} {J : ℕ} {a : ℕ → ℝ}
    {u : ℕ → ℝ → ℝ} (hlam : 1 < lam) (hR : beta - 2 ≤ R) (hγ : γ ≤ R)
    (hη : 0 ≤ η) (hη1 : 4 * η * lam ^ (2 * (beta - 2)) ≤ 1)
    (hη2 : 2 * η * lam ^ (beta - 2 + R) ≤ 1)
    (ha_low : ∀ n < J, 0 ≤ a (n + 1) ∧
      a (n + 1) ≤ η * lam ^ (-(beta - 2) * ((n + 1 : ℕ) : ℝ)))
    (ha_high : ∀ n ≥ J, a (n + 1) = 0)
    (hu : IsDyadicSolution lam beta T a (fun _ _ ↦ 0) u) :
    ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T,
      0 ≤ u (n + 1) t ∧
        u (n + 1) t ≤
          (2 * η * lam ^ ((R - (beta - 2)) * (J : ℝ))) *
            lam ^ (-γ * ((n + 1 : ℕ) : ℝ)) := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have hlow := dyadic_invariant_barrier_low hlam hη hη1 ha_low ha_high hu
  have hhigh := dyadic_invariant_barrier_high hlam hR hη hη1 hη2 ha_low ha_high hu
  intro n t ht
  by_cases hn : n < J
  · rcases hlow n hn t ht with ⟨h0, hle⟩
    refine ⟨h0, le_trans hle ?_⟩
    rw [mul_assoc (2 * η), ← Real.rpow_add hlam0]
    refine mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (le_of_lt hlam) ?_) (by linarith)
    have hnJ : ((n + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
    have hn1 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have hJn : J ≤ n := le_of_not_gt hn
    set m : ℕ := n - J
    have hnm : n = J + m := (Nat.add_sub_of_le hJn).symm
    rw [hnm]
    rcases hhigh m t ht with ⟨h0, hle⟩
    refine ⟨h0, le_trans hle ?_⟩
    rw [mul_assoc (2 * η), ← Real.rpow_add hlam0]
    refine mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (le_of_lt hlam) ?_) (by linarith)
    have hm1 : (0 : ℝ) ≤ ((J + m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hcast : ((J + m + 1 : ℕ) : ℝ) = (J : ℝ) + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast] at hm1 ⊢
    nlinarith

end DyadicModel

end
