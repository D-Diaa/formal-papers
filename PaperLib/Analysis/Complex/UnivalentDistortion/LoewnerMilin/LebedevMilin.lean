module

public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.Prestarlike.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville

/-!
# Lebedev-Milin Exponential Inequality and Logarithmic Coefficient Bounds

Proves the finite second Lebedev-Milin exponential inequality for sequences linked by the
exponential-derivative recurrence, deduces the Milin-Robertson reduction of de Branges'
coefficient bound $|f^{(n)}(0) / n!| \le n$ ($n \ge 1$) for $f \in \mathcal{S}$ to Milin's
logarithmic coefficient inequality, establishes a uniform Cauchy bound
$|\gamma_k(g)| \le 2^{k+1} / k$ across all $g \in \mathcal{S}$, and proves the exact radial
dilation scaling $\gamma_k(f_\rho) = \rho^k \gamma_k(f)$ ($0 < \rho < 1$).

## Main declarations

* `Complex.lebedev_milin_exp_inequality`: finite second Lebedev-Milin exponential inequality.
* `Complex.norm_iteratedDeriv_le_of_milin_inequality`: Milin-Robertson reduction from Milin's
  logarithmic coefficient inequality to $|f^{(n)}(0) / n!| \le n$.
* `Complex.norm_logCoeff_le_of_isSchlicht`: uniform bound `‖logCoeff g k‖ ≤ 2 ^ (k + 1) / k`
  across all `g ∈ IsSchlicht` and `1 ≤ k`.
* `Complex.isSchlicht_radialDilation`, `Complex.logCoeff_radialDilation`: radial dilation
  invariance of `IsSchlicht` and homogeneous scaling of `logCoeff`.
-/

@[expose] public section

noncomputable section

open Filter Finset Metric Set
open scoped Topology

namespace Complex

section Helpers

private lemma finset_cauchy_schwarz {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    let U := ∑ i ∈ s, u i ^ 2
    let V := ∑ i ∈ s, v i ^ 2
    let P := ∑ i ∈ s, u i * v i
    have hnonneg : 0 ≤ ∑ i ∈ s, (v a * u i - u a * v i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hexpand :
        (∑ i ∈ s, (v a * u i - u a * v i) ^ 2) =
          v a ^ 2 * U - 2 * u a * v a * P + u a ^ 2 * V := by
      have hterm : ∀ i : ι,
          (v a * u i - u a * v i) ^ 2 =
            v a ^ 2 * u i ^ 2 - 2 * u a * v a * (u i * v i) + u a ^ 2 * v i ^ 2 :=
        fun i ↦ by ring
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    nlinarith [ih, hnonneg, hexpand]

private lemma iteratedDeriv_mul_div_factorial_eq_sum_aux {F G H : ℂ → ℂ}
    (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0)
    (heq : (fun z ↦ F z * G z) =ᶠ[𝓝 (0 : ℂ)] H) (n : ℕ) :
    iteratedDeriv n H 0 / (n.factorial : ℂ) =
      ∑ i ∈ Finset.range (n + 1),
        (iteratedDeriv i F 0 / (i.factorial : ℂ)) *
          (iteratedDeriv (n - i) G 0 / ((n - i).factorial : ℂ)) := by
  rw [← heq.iteratedDeriv_eq n]
  change iteratedDeriv n (F * G) 0 / (n.factorial : ℂ) = _
  rw [iteratedDeriv_mul hF.contDiffAt hG.contDiffAt, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfac :
      ((n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ)) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hcho : (n.choose i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hin).ne'
  have hine : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hnjne : ((n - i).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  rw [← hfac]
  field_simp [hcho, hine, hnjne]

private lemma iteratedDeriv_id_mul_div_factorial_aux {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0)
    (k : ℕ) :
    iteratedDeriv (k + 1) (fun z ↦ z * G z) 0 / ((k + 1).factorial : ℂ) =
      iteratedDeriv k G 0 / (k.factorial : ℂ) := by
  have h1 := iteratedDeriv_mul_div_factorial_eq_sum_aux (F := fun z : ℂ ↦ z)
    analyticAt_id hG EventuallyEq.rfl (k + 1)
  rw [h1, Finset.sum_eq_single 1]
  · simp [iteratedDeriv_fun_id_zero]
  · intro i _ hi
    simp [iteratedDeriv_fun_id_zero, hi]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by omega)) hmem

private lemma iteratedDeriv_deriv_div_factorial_aux (F : ℂ → ℂ) (k : ℕ) :
    iteratedDeriv k (deriv F) 0 / (k.factorial : ℂ) =
      ((k + 1 : ℕ) : ℂ) * (iteratedDeriv (k + 1) F 0 / ((k + 1).factorial : ℂ)) := by
  rw [← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
  have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  field_simp [hne]

private lemma milin_exp_arg_step (α : ℕ → ℂ) (r : ℕ) :
    (1 / ((r + 2 : ℕ) : ℝ)) *
        (∑ k ∈ Finset.Icc 1 (r + 1),
          (((r + 2 - k : ℕ) : ℝ)) * ((k : ℝ) * ‖α k‖ ^ 2 - 1 / (k : ℝ))) -
      (1 / ((r + 1 : ℕ) : ℝ)) *
        (∑ k ∈ Finset.Icc 1 r,
          (((r + 1 - k : ℕ) : ℝ)) * ((k : ℝ) * ‖α k‖ ^ 2 - 1 / (k : ℝ))) =
      (1 / (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ))) *
        (∑ k ∈ Finset.Icc 1 (r + 1), (k : ℝ) ^ 2 * ‖α k‖ ^ 2) -
        1 / ((r + 2 : ℕ) : ℝ) := by
  have hr1_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hr2_ne : ((r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hdiff_sum :
      (1 / ((r + 2 : ℕ) : ℝ)) *
          (∑ k ∈ Finset.Icc 1 (r + 1),
            (((r + 2 - k : ℕ) : ℝ)) * ((k : ℝ) * ‖α k‖ ^ 2 - 1 / (k : ℝ))) -
        (1 / ((r + 1 : ℕ) : ℝ)) *
          (∑ k ∈ Finset.Icc 1 r,
            (((r + 1 - k : ℕ) : ℝ)) * ((k : ℝ) * ‖α k‖ ^ 2 - 1 / (k : ℝ))) =
      ∑ k ∈ Finset.Icc 1 (r + 1),
        ((k : ℝ) / (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ))) *
          ((k : ℝ) * ‖α k‖ ^ 2 - 1 / (k : ℝ)) := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1)]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : k ≤ r := (Finset.mem_Icc.mp hk).2
      have hc1 : (((r + 2 - k : ℕ) : ℝ)) = ((r + 2 : ℕ) : ℝ) - (k : ℝ) := by
        rw [Nat.cast_sub (by omega : k ≤ r + 2)]
      have hc2 : (((r + 1 - k : ℕ) : ℝ)) = ((r + 1 : ℕ) : ℝ) - (k : ℝ) := by
        rw [Nat.cast_sub (by omega : k ≤ r + 1)]
      have hc12 : ((r + 2 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + 1 := by
        push_cast
        ring
      rw [hc1, hc2]
      have hrat :
          1 / ((r + 2 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) - (k : ℝ)) -
            1 / ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) - (k : ℝ)) =
          (k : ℝ) / (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ)) := by
        apply mul_left_cancel₀ hr1_ne
        apply mul_left_cancel₀ hr2_ne
        calc
          ((r + 2 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) *
              (1 / ((r + 2 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) - (k : ℝ)) -
                1 / ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) - (k : ℝ))))
              = ((r + 1 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) * (1 / ((r + 2 : ℕ) : ℝ))) *
                  (((r + 2 : ℕ) : ℝ) - (k : ℝ)) -
                ((r + 2 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (1 / ((r + 1 : ℕ) : ℝ))) *
                  (((r + 1 : ℕ) : ℝ) - (k : ℝ)) := by ring
          _ = ((r + 1 : ℕ) : ℝ) * 1 * (((r + 1 : ℕ) : ℝ) + 1 - (k : ℝ)) -
                ((r + 2 : ℕ) : ℝ) * 1 * (((r + 1 : ℕ) : ℝ) - (k : ℝ)) := by
                rw [mul_one_div_cancel hr2_ne, mul_one_div_cancel hr1_ne, hc12]
          _ = (((r + 1 : ℕ) : ℝ) + 1) * (((r + 1 : ℕ) : ℝ) *
                ((k : ℝ) / (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) + 1)))) := by
                have hprod_ne : ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) + 1) ≠ 0 :=
                  hc12 ▸ mul_ne_zero hr1_ne hr2_ne
                have hcan :
                    (((r + 1 : ℕ) : ℝ) + 1) * (((r + 1 : ℕ) : ℝ) *
                      ((k : ℝ) / (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) + 1)))) = (k : ℝ) := by
                  calc
                    _ = (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) + 1)) *
                          ((k : ℝ) / (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) + 1))) := by ring
                    _ = (k : ℝ) := mul_div_cancel₀ _ hprod_ne
                rw [hcan, hc12]
                ring
          _ = _ := by rw [← hc12]
      linear_combination ((k : ℝ) * ‖α k‖ ^ 2 - 1 / (k : ℝ)) * hrat
    · rw [show r + 2 - (r + 1) = 1 by omega, Nat.cast_one, one_mul]
      have hrat2 :
          1 / ((r + 2 : ℕ) : ℝ) =
            ((r + 1 : ℕ) : ℝ) / (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ)) := by
        have h1 := (mul_div_mul_left (1 : ℝ) ((r + 2 : ℕ) : ℝ) hr1_ne).symm
        rwa [mul_one] at h1
      rw [hrat2]
  rw [hdiff_sum]
  have hterm : ∀ k ∈ Finset.Icc 1 (r + 1),
      ((k : ℝ) / (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ))) *
          ((k : ℝ) * ‖α k‖ ^ 2 - 1 / (k : ℝ)) =
        (1 / (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ))) * ((k : ℝ) ^ 2 * ‖α k‖ ^ 2) -
          1 / (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ)) := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc
      ((k : ℝ) / (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ))) *
          ((k : ℝ) * ‖α k‖ ^ 2 - 1 / (k : ℝ))
          = (1 / (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ))) * ((k : ℝ) ^ 2 * ‖α k‖ ^ 2) -
              ((k : ℝ) * (1 / (k : ℝ))) / (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ)) := by ring
      _ = _ := by rw [mul_one_div_cancel hk_ne]
  have hcan_last :
      ((r + 1 : ℕ) : ℝ) / (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ)) =
        1 / ((r + 2 : ℕ) : ℝ) := by
    have h1 := mul_div_mul_left (1 : ℝ) ((r + 2 : ℕ) : ℝ) hr1_ne
    rwa [mul_one] at h1
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Nat.card_Icc, show r + 1 + 1 - 1 = r + 1 by omega, nsmul_eq_mul, mul_one_div, hcan_last]

end Helpers

/-- **Second Lebedev-Milin exponential inequality:** if `β 0 = 1` and
`((p + 1 : ℕ) : ℂ) * β (p + 1) = ∑ k ∈ Finset.Icc 1 (p + 1), (k : ℂ) * α k * β (p + 1 - k)`
for all `p : ℕ`, then for every `r : ℕ`,
`∑ m ∈ Finset.range (r + 1), ‖β m‖ ^ 2 ≤
  (r + 1) * exp ((1 / (r + 1)) * ∑ k ∈ Finset.Icc 1 r, (r + 1 - k) * (k * ‖α k‖ ^ 2 - 1 / k))`. -/
theorem lebedev_milin_exp_inequality (α β : ℕ → ℂ) (hβ0 : β 0 = 1)
    (hrec : ∀ p : ℕ,
      ((p + 1 : ℕ) : ℂ) * β (p + 1) =
        ∑ k ∈ Finset.Icc 1 (p + 1), (k : ℂ) * α k * β (p + 1 - k))
    (r : ℕ) :
    ∑ m ∈ Finset.range (r + 1), ‖β m‖ ^ 2 ≤
      ((r + 1 : ℕ) : ℝ) *
        Real.exp
          ((1 / ((r + 1 : ℕ) : ℝ)) *
            ∑ k ∈ Finset.Icc 1 r,
              (((r + 1 - k : ℕ) : ℝ)) * ((k : ℝ) * ‖α k‖ ^ 2 - 1 / (k : ℝ))) := by
  induction r with
  | zero =>
    simp [hβ0]
  | succ r ih =>
    set S_r : ℝ := ∑ m ∈ Finset.range (r + 1), ‖β m‖ ^ 2
    set Q_r : ℝ := ∑ k ∈ Finset.Icc 1 (r + 1), (k : ℝ) ^ 2 * ‖α k‖ ^ 2
    have hstep_b : (((r + 1 : ℕ) : ℝ)) ^ 2 * ‖β (r + 1)‖ ^ 2 ≤ Q_r * S_r := by
      have hn1 : ‖((r + 1 : ℕ) : ℂ) * β (r + 1)‖ ≤
          ∑ k ∈ Finset.Icc 1 (r + 1), ((k : ℝ) * ‖α k‖) * ‖β (r + 1 - k)‖ := by
        rw [hrec r]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [norm_mul, norm_mul, Complex.norm_natCast]
      have hsq : ‖((r + 1 : ℕ) : ℂ) * β (r + 1)‖ ^ 2 ≤
          (∑ k ∈ Finset.Icc 1 (r + 1), ((k : ℝ) * ‖α k‖) * ‖β (r + 1 - k)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn1 2
      rw [norm_mul, Complex.norm_natCast, mul_pow] at hsq
      have hcs := finset_cauchy_schwarz (Finset.Icc 1 (r + 1))
        (fun k ↦ (k : ℝ) * ‖α k‖) (fun k ↦ ‖β (r + 1 - k)‖)
      have hA : (∑ k ∈ Finset.Icc 1 (r + 1), ((k : ℝ) * ‖α k‖) ^ 2) = Q_r := by
        dsimp only [Q_r]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hB : (∑ k ∈ Finset.Icc 1 (r + 1), ‖β (r + 1 - k)‖ ^ 2) = S_r := by
        have hIcc : Finset.Icc 1 (r + 1) = Finset.Ico (0 + 1) ((r + 1) + 1) := by
          rw [zero_add, ← Finset.Ico_add_one_right_eq_Icc]
        rw [hIcc, ← Finset.sum_Ico_add' (fun k ↦ ‖β (r + 1 - k)‖ ^ 2) 0 (r + 1) 1,
          Nat.Ico_zero_eq_range]
        have hcong : (∑ j ∈ Finset.range (r + 1), ‖β (r + 1 - (j + 1))‖ ^ 2) =
            ∑ j ∈ Finset.range (r + 1), ‖β (r - j)‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [show r + 1 - (j + 1) = r - j by omega]
        rw [hcong]
        simpa [S_r] using Finset.sum_range_reflect (fun m ↦ ‖β m‖ ^ 2) (r + 1)
      exact hsq.trans (hA ▸ hB ▸ hcs)
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hr1_sq_pos : (0 : ℝ) < (((r + 1 : ℕ) : ℝ)) ^ 2 := sq_pos_of_pos hr1_pos
    have hb_le : ‖β (r + 1)‖ ^ 2 ≤ (Q_r / (((r + 1 : ℕ) : ℝ)) ^ 2) * S_r := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr1_sq_pos]
      linarith [hstep_b]
    have hS_next :
        ∑ m ∈ Finset.range (r + 2), ‖β m‖ ^ 2 ≤
          S_r * (1 + Q_r / (((r + 1 : ℕ) : ℝ)) ^ 2) := by
      rw [Finset.sum_range_succ]
      change S_r + ‖β (r + 1)‖ ^ 2 ≤ S_r * (1 + Q_r / (((r + 1 : ℕ) : ℝ)) ^ 2)
      linarith [hb_le]
    have hfac_exp :
        1 + Q_r / (((r + 1 : ℕ) : ℝ)) ^ 2 ≤
          (((r + 2 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) *
            Real.exp
              ((1 / (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ))) * Q_r -
                1 / ((r + 2 : ℕ) : ℝ)) := by
      have hr2_pos : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := by positivity
      have halg :
          1 + Q_r / (((r + 1 : ℕ) : ℝ)) ^ 2 =
            (((r + 2 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) *
              (1 + ((1 / (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ))) * Q_r -
                1 / ((r + 2 : ℕ) : ℝ))) := by
        have hc2 : ((r + 2 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + 1 := by
          push_cast
          ring
        have hr1_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := hr1_pos.ne'
        have hr1p_ne : ((r + 1 : ℕ) : ℝ) + 1 ≠ 0 := hc2 ▸ hr2_pos.ne'
        rw [hc2]
        field_simp [hr1_ne, hr1p_ne]
        ring
      rw [halg]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hr2_pos.le hr1_pos.le)
      linarith [Real.add_one_le_exp
        ((1 / (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ))) * Q_r - 1 / ((r + 2 : ℕ) : ℝ))]
    have h1_nonneg : 0 ≤ 1 + Q_r / (((r + 1 : ℕ) : ℝ)) ^ 2 := by
      have hQ0 : 0 ≤ Q_r := Finset.sum_nonneg fun k _ ↦ by positivity
      positivity
    set E_r : ℝ :=
      (1 / ((r + 1 : ℕ) : ℝ)) *
        ∑ k ∈ Finset.Icc 1 r,
          (((r + 1 - k : ℕ) : ℝ)) * ((k : ℝ) * ‖α k‖ ^ 2 - 1 / (k : ℝ))
    set E_r1 : ℝ :=
      (1 / ((r + 2 : ℕ) : ℝ)) *
        ∑ k ∈ Finset.Icc 1 (r + 1),
          (((r + 2 - k : ℕ) : ℝ)) * ((k : ℝ) * ‖α k‖ ^ 2 - 1 / (k : ℝ))
    have hE_step :
        E_r + ((1 / (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ))) * Q_r -
          1 / ((r + 2 : ℕ) : ℝ)) = E_r1 := by
      have h := milin_exp_arg_step α r
      dsimp only [E_r, E_r1, Q_r] at h ⊢
      linarith
    calc
      ∑ m ∈ Finset.range (r + 2), ‖β m‖ ^ 2
          ≤ S_r * (1 + Q_r / (((r + 1 : ℕ) : ℝ)) ^ 2) := hS_next
      _ ≤ (((r + 1 : ℕ) : ℝ) * Real.exp E_r) * (1 + Q_r / (((r + 1 : ℕ) : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right ih h1_nonneg
      _ ≤ (((r + 1 : ℕ) : ℝ) * Real.exp E_r) *
            ((((r + 2 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) *
              Real.exp
                ((1 / (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ))) * Q_r -
                  1 / ((r + 2 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hfac_exp (by positivity)
      _ = (((r + 1 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ))) *
            (Real.exp E_r *
              Real.exp
                ((1 / (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ))) * Q_r -
                  1 / ((r + 2 : ℕ) : ℝ))) := by ring
      _ = ((r + 2 : ℕ) : ℝ) * Real.exp E_r1 := by
            rw [mul_div_cancel₀ _ hr1_pos.ne', ← Real.exp_add, hE_step]

/-- **Milin-Robertson reduction:** if $f \in \mathcal{S}$ satisfies Milin's logarithmic coefficient
inequality $\sum_{k=1}^r (r + 1 - k)(k |\gamma_k(f)|^2 - 1/k) \le 0$ for every integer $r \ge 1$,
then $|f^{(n)}(0) / n!| \le n$ for every integer $n \ge 1$. -/
theorem norm_iteratedDeriv_le_of_milin_inequality {f : ℂ → ℂ} (hf : IsSchlicht f)
    (hmilin : ∀ r : ℕ, 1 ≤ r →
      ∑ k ∈ Finset.Icc 1 r,
        (((r + 1 - k : ℕ) : ℝ)) * ((k : ℝ) * ‖logCoeff f k‖ ^ 2 - 1 / (k : ℝ)) ≤ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ (n : ℝ) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨r, rfl⟩
  cases r with
  | zero =>
    simp [hf.deriv_zero]
  | succ r0 =>
    set r := r0 + 1
    have hr1 : 1 ≤ r := Nat.succ_pos r0
    obtain ⟨L, hL_diff, hL0, hL_exp, hL_sum⟩ := hf.exists_holomorphic_half_log_dslope
    have h0_nhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) :=
      isOpen_ball.mem_nhds (mem_ball_self one_pos)
    have hL_an : AnalyticAt ℂ L 0 := hL_diff.analyticAt h0_nhds
    have hL_coeff : ∀ k : ℕ, iteratedDeriv k L 0 / (k.factorial : ℂ) = logCoeff f k :=
      fun k ↦ taylorCoeffZero_eq_of_hasSum_on_ball hL_sum k
    let B : ℂ → ℂ := fun z ↦ Complex.exp (L z)
    have hB_an : AnalyticAt ℂ B 0 := hL_an.cexp
    let β : ℕ → ℂ := fun m ↦ iteratedDeriv m B 0 / (m.factorial : ℂ)
    have hβ0 : β 0 = 1 := by
      simp [β, B, hL0]
    have hB_deriv_ev : deriv B =ᶠ[𝓝 (0 : ℂ)] fun z ↦ deriv L z * B z := by
      filter_upwards [h0_nhds] with z hz
      have hdL : HasDerivAt L (deriv L z) z := (hL_diff.differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt
      exact (hdL.cexp.congr_deriv (mul_comm _ _)).deriv
    have hrec : ∀ p : ℕ,
        ((p + 1 : ℕ) : ℂ) * β (p + 1) =
          ∑ k ∈ Finset.Icc 1 (p + 1), (k : ℂ) * logCoeff f k * β (p + 1 - k) := fun p ↦ by
      have h1 := iteratedDeriv_deriv_div_factorial_aux B p
      have h2 := iteratedDeriv_mul_div_factorial_eq_sum_aux hL_an.deriv hB_an
        hB_deriv_ev.symm p
      rw [h1] at h2
      dsimp only [β]
      rw [h2]
      have hIcc : Finset.Icc 1 (p + 1) = Finset.Ico (0 + 1) ((p + 1) + 1) := by
        rw [zero_add, ← Finset.Ico_add_one_right_eq_Icc]
      rw [hIcc, ← Finset.sum_Ico_add'
        (fun k : ℕ ↦ (k : ℂ) * logCoeff f k *
          (iteratedDeriv (p + 1 - k) B 0 / ((p + 1 - k).factorial : ℂ))) 0 (p + 1) 1,
        Nat.Ico_zero_eq_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [iteratedDeriv_deriv_div_factorial_aux L j, hL_coeff (j + 1),
        show p + 1 - (j + 1) = p - j by omega]
    have hf_ev : (fun z ↦ z * (B z * B z)) =ᶠ[𝓝 (0 : ℂ)] f := by
      filter_upwards [h0_nhds] with z hz
      have hsq : B z * B z = dslope f 0 z := by
        dsimp only [B]
        rw [← Complex.exp_add, ← two_mul, hL_exp z hz]
      rw [hsq, ← hf.isNormalizedAnalytic.eq_mul_dslope z]
    have hf_coeff :
        iteratedDeriv (r + 1) f 0 / ((r + 1).factorial : ℂ) =
          ∑ m ∈ Finset.range (r + 1), β m * β (r - m) := by
      rw [← hf_ev.iteratedDeriv_eq (r + 1),
        iteratedDeriv_id_mul_div_factorial_aux (hB_an.fun_mul hB_an) r,
        iteratedDeriv_mul_div_factorial_eq_sum_aux hB_an hB_an EventuallyEq.rfl r]
    have hnorm_le_S :
        ‖iteratedDeriv (r + 1) f 0 / ((r + 1).factorial : ℂ)‖ ≤
          ∑ m ∈ Finset.range (r + 1), ‖β m‖ ^ 2 := by
      rw [hf_coeff]
      have htri : ‖∑ m ∈ Finset.range (r + 1), β m * β (r - m)‖ ≤
          ∑ m ∈ Finset.range (r + 1), ‖β m‖ * ‖β (r - m)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ (norm_mul _ _).le)
      have hamgm :
          2 * (∑ m ∈ Finset.range (r + 1), ‖β m‖ * ‖β (r - m)‖) ≤
            (∑ m ∈ Finset.range (r + 1), ‖β m‖ ^ 2) +
              (∑ m ∈ Finset.range (r + 1), ‖β (r - m)‖ ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun m _ ↦ ?_
        nlinarith [sq_nonneg (‖β m‖ - ‖β (r - m)‖)]
      have hrefl :
          (∑ m ∈ Finset.range (r + 1), ‖β (r - m)‖ ^ 2) =
            ∑ m ∈ Finset.range (r + 1), ‖β m‖ ^ 2 :=
        Finset.sum_range_reflect (fun m ↦ ‖β m‖ ^ 2) (r + 1)
      linarith
    have hlm := lebedev_milin_exp_inequality (logCoeff f) β hβ0 hrec r
    have hexp_le :
        Real.exp
          ((1 / ((r + 1 : ℕ) : ℝ)) *
            ∑ k ∈ Finset.Icc 1 r,
              (((r + 1 - k : ℕ) : ℝ)) * ((k : ℝ) * ‖logCoeff f k‖ ^ 2 - 1 / (k : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hmilin r hr1)
    calc
      ‖iteratedDeriv (r + 1) f 0 / ((r + 1).factorial : ℂ)‖
          ≤ ∑ m ∈ Finset.range (r + 1), ‖β m‖ ^ 2 := hnorm_le_S
      _ ≤ ((r + 1 : ℕ) : ℝ) *
            Real.exp
              ((1 / ((r + 1 : ℕ) : ℝ)) *
                ∑ k ∈ Finset.Icc 1 r,
                  (((r + 1 - k : ℕ) : ℝ)) *
                    ((k : ℝ) * ‖logCoeff f k‖ ^ 2 - 1 / (k : ℝ))) := hlm
      _ ≤ ((r + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = ((r + 1 : ℕ) : ℝ) := mul_one _

/-- **Uniform Cauchy bound on logarithmic coefficients:** for every $g \in \mathcal{S}$ and every
integer $k \ge 1$, $|\gamma_k(g)| \le 2^{k+1} / k$. -/
theorem norm_logCoeff_le_of_isSchlicht {g : ℂ → ℂ} (hg : IsSchlicht g) {k : ℕ} (hk : 1 ≤ k) :
    ‖logCoeff g k‖ ≤ (2 : ℝ) ^ (k + 1) / (k : ℝ) := by
  obtain ⟨L, hL_diff, _, hL_exp, hL_sum⟩ := hg.exists_holomorphic_half_log_dslope
  have h0_nhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) :=
    isOpen_ball.mem_nhds (mem_ball_self one_pos)
  have hL_an : AnalyticAt ℂ L 0 := hL_diff.analyticAt h0_nhds
  have hL_coeff : iteratedDeriv k L 0 / (k.factorial : ℂ) = logCoeff g k :=
    taylorCoeffZero_eq_of_hasSum_on_ball hL_sum k
  let F : ℂ → ℂ := fun z ↦ 2 * (z * deriv L z)
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    (differentiableOn_id.mul (hL_diff.deriv isOpen_ball)).const_mul 2
  have hsub_cl : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hF_dc : DiffContOnCl ℂ F (Metric.ball 0 (1 / 2)) :=
    (hF_diff.mono (closure_ball_subset_closedBall.trans hsub_cl)).diffContOnCl
  have hF_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 2), ‖F z‖ ≤ 4 := fun z hz ↦ by
    have hnorm : ‖z‖ = 1 / 2 := mem_sphere_zero_iff_norm.mp hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hnorm]
      norm_num
    have hz_ne : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    have hg_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1, g w = w * Complex.exp (2 * L w) := fun w hw ↦ by
      rw [hL_exp w hw, ← hg.isNormalizedAnalytic.eq_mul_dslope w]
    have hg_ev : g =ᶠ[𝓝 z] fun w ↦ w * Complex.exp (2 * L w) := by
      filter_upwards [isOpen_ball.mem_nhds hz_ball] with w hw using hg_eq w hw
    have hdL : HasDerivAt L (deriv L z) z :=
      (hL_diff.differentiableAt (isOpen_ball.mem_nhds hz_ball)).hasDerivAt
    have hd_prod : HasDerivAt (fun w ↦ w * Complex.exp (2 * L w))
        (1 * Complex.exp (2 * L z) + z * (Complex.exp (2 * L z) * (2 * deriv L z))) z :=
      (hasDerivAt_id' z).fun_mul ((hdL.const_mul 2).cexp)
    have hdg : deriv g z = Complex.exp (2 * L z) * (1 + 2 * z * deriv L z) := by
      rw [hg_ev.deriv_eq, hd_prod.deriv]
      ring
    have hexp_ne : Complex.exp (2 * L z) ≠ 0 := Complex.exp_ne_zero _
    have hF_val : F z = z * deriv g z / g z - 1 := by
      rw [hg_eq z hz_ball, hdg]
      dsimp only [F]
      have hden_ne : z * Complex.exp (2 * L z) ≠ 0 := mul_ne_zero hz_ne hexp_ne
      calc
        2 * (z * deriv L z) =
            (z * Complex.exp (2 * L z)) * (1 + 2 * z * deriv L z) /
              (z * Complex.exp (2 * L z)) - 1 := by
          rw [mul_div_cancel_left₀ _ hden_ne]
          ring
        _ = z * (Complex.exp (2 * L z) * (1 + 2 * z * deriv L z)) /
              (z * Complex.exp (2 * L z)) - 1 := by ring
    have hkoebe := (norm_mul_deriv_div_bounds_of_isSchlicht hg hz_ball hz_ne).2
    rw [hnorm] at hkoebe
    calc
      ‖F z‖ = ‖z * deriv g z / g z - 1‖ := by rw [hF_val]
      _ ≤ ‖z * deriv g z / g z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ (1 + 1 / 2) / (1 - 1 / 2) + 1 := by
            rw [norm_one]
            linarith
      _ = 4 := by norm_num
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
    (by norm_num : (0 : ℝ) < 1 / 2) hF_dc hF_sphere
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have hF_coeff :
      iteratedDeriv (m + 1) F 0 / ((m + 1).factorial : ℂ) =
        2 * (((m + 1 : ℕ) : ℂ) * logCoeff g (m + 1)) := by
    have hcd : ContDiffAt ℂ (m + 1) (fun z : ℂ ↦ z * deriv L z) 0 :=
      contDiffAt_id.mul hL_an.deriv.contDiffAt
    dsimp only [F]
    rw [iteratedDeriv_const_mul _ hcd, mul_div_assoc,
      iteratedDeriv_id_mul_div_factorial_aux hL_an.deriv m,
      iteratedDeriv_deriv_div_factorial_aux L m, hL_coeff]
  have hfac_pos : (0 : ℝ) < (((m + 1).factorial : ℕ) : ℝ) := by positivity
  have hcauchy_div :
      ‖iteratedDeriv (m + 1) F 0 / ((m + 1).factorial : ℂ)‖ ≤ (2 : ℝ) ^ (m + 3) := by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hfac_pos]
    have hrhs_eq :
        (((m + 1).factorial : ℕ) : ℝ) * 4 / (1 / 2 : ℝ) ^ (m + 1) =
          (2 : ℝ) ^ (m + 3) * (((m + 1).factorial : ℕ) : ℝ) := by
      rw [one_div, inv_pow, div_inv_eq_mul]
      ring
    linarith [hcauchy, hrhs_eq]
  rw [hF_coeff, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast] at hcauchy_div
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hm1_pos]
  have hpow : (2 : ℝ) ^ (m + 3) = 2 * (2 : ℝ) ^ (m + 1 + 1) := by ring
  linarith [hcauchy_div, hpow]

/-- For `hf : IsSchlicht f` and `0 < ρ < 1`, the radial dilation
`fun z ↦ (ρ : ℂ)⁻¹ * f ((ρ : ℂ) * z)` belongs to `Complex.IsSchlicht`. -/
theorem isSchlicht_radialDilation {f : ℂ → ℂ} (hf : IsSchlicht f) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    IsSchlicht (fun z ↦ (ρ : ℂ)⁻¹ * f ((ρ : ℂ) * z)) := by
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  have hmaps : Set.MapsTo (fun z : ℂ ↦ (ρ : ℂ) * z) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have hdiff : DifferentiableOn ℂ (fun z ↦ (ρ : ℂ)⁻¹ * f ((ρ : ℂ) * z)) (Metric.ball 0 1) :=
    (hf.differentiableOn.comp (differentiableOn_id.const_mul (ρ : ℂ)) hmaps).const_mul (ρ : ℂ)⁻¹
  have hinj : Set.InjOn (fun z ↦ (ρ : ℂ)⁻¹ * f ((ρ : ℂ) * z)) (Metric.ball 0 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 : f ((ρ : ℂ) * z₁) = f ((ρ : ℂ) * z₂) := mul_left_cancel₀ (inv_ne_zero hρ_ne) heq
    exact mul_left_cancel₀ hρ_ne (hf.injOn (hmaps hz₁) (hmaps hz₂) h1)
  have hd0 : deriv (fun z ↦ (ρ : ℂ)⁻¹ * f ((ρ : ℂ) * z)) 0 = 1 := by
    have hdf0 : HasDerivAt f 1 ((ρ : ℂ) * 0) := by
      rw [mul_zero, ← hf.deriv_zero]
      exact (hf.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hd_comp := ((hdf0.comp (0 : ℂ)
      ((hasDerivAt_id' (0 : ℂ)).const_mul (ρ : ℂ))).const_mul (ρ : ℂ)⁻¹)
    change HasDerivAt (fun z ↦ (ρ : ℂ)⁻¹ * f ((ρ : ℂ) * z)) _ 0 at hd_comp
    rw [hd_comp.deriv]
    field_simp [hρ_ne]
  exact isSchlicht_iff.mpr ⟨hdiff, hinj, by simp [hf.map_zero], hd0⟩

/-- Homogeneous radial scaling of logarithmic coefficients: for `hf : IsSchlicht f`, `0 < ρ < 1`,
and every `k : ℕ`,
`logCoeff (fun z ↦ (ρ : ℂ)⁻¹ * f ((ρ : ℂ) * z)) k = (ρ : ℂ) ^ k * logCoeff f k`. -/
theorem logCoeff_radialDilation {f : ℂ → ℂ} (hf : IsSchlicht f) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k : ℕ) :
    logCoeff (fun z ↦ (ρ : ℂ)⁻¹ * f ((ρ : ℂ) * z)) k = (ρ : ℂ) ^ k * logCoeff f k := by
  let fρ : ℂ → ℂ := fun z ↦ (ρ : ℂ)⁻¹ * f ((ρ : ℂ) * z)
  have hfρ : IsSchlicht fρ := isSchlicht_radialDilation hf hρ0 hρ1
  obtain ⟨L, hL_diff, hL0, hL_exp, hL_sum⟩ := hf.exists_holomorphic_half_log_dslope
  obtain ⟨Lρ, hLρ_diff, hLρ0, hLρ_exp, hLρ_sum⟩ := hfρ.exists_holomorphic_half_log_dslope
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  have hmaps : Set.MapsTo (fun z : ℂ ↦ (ρ : ℂ) * z) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have hdslope : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope fρ 0 z = dslope f 0 ((ρ : ℂ) * z) := by
    intro z _
    by_cases hz0 : z = 0
    · subst hz0
      rw [mul_zero, dslope_same, dslope_same, hfρ.deriv_zero, hf.deriv_zero]
    · have hρz : (ρ : ℂ) * z ≠ 0 := mul_ne_zero hρ_ne hz0
      rw [dslope_of_ne _ hz0, dslope_of_ne _ hρz, slope_def_field, slope_def_field,
        hfρ.map_zero, hf.map_zero, sub_zero, sub_zero, sub_zero]
      dsimp only [fρ]
      field_simp [hρ_ne, hz0]
      ring
  have h0_nhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) :=
    isOpen_ball.mem_nhds (mem_ball_self one_pos)
  have h2L_cont : ContinuousAt (fun z ↦ 2 * L ((ρ : ℂ) * z)) 0 := by
    have hL0_cont : ContinuousAt L ((ρ : ℂ) * 0) := by
      rw [mul_zero]
      exact (hL_diff.differentiableAt h0_nhds).continuousAt
    exact continuousAt_const.mul (hL0_cont.comp (continuous_const.mul continuous_id).continuousAt)
  have h2Lρ_cont : ContinuousAt (fun z ↦ 2 * Lρ z) 0 :=
    continuousAt_const.mul (hLρ_diff.differentiableAt h0_nhds).continuousAt
  have him1 : ∀ᶠ z in 𝓝 (0 : ℂ), (2 * L ((ρ : ℂ) * z)).im ∈ Set.Ioo (-Real.pi) Real.pi :=
    (Complex.continuous_im.continuousAt.comp h2L_cont).eventually
      (isOpen_Ioo.mem_nhds ⟨by simp [hL0, Real.pi_pos], by simp [hL0, Real.pi_pos]⟩)
  have him2 : ∀ᶠ z in 𝓝 (0 : ℂ), (2 * Lρ z).im ∈ Set.Ioo (-Real.pi) Real.pi :=
    (Complex.continuous_im.continuousAt.comp h2Lρ_cont).eventually
      (isOpen_Ioo.mem_nhds ⟨by simp [hLρ0, Real.pi_pos], by simp [hLρ0, Real.pi_pos]⟩)
  have hev : Lρ =ᶠ[𝓝 (0 : ℂ)] fun z ↦ L ((ρ : ℂ) * z) := by
    filter_upwards [h0_nhds, him1, him2] with z hz hI1 hI2
    have hexp_eq : Complex.exp (2 * Lρ z) = Complex.exp (2 * L ((ρ : ℂ) * z)) := by
      rw [hLρ_exp z hz, hdslope z hz, hL_exp ((ρ : ℂ) * z) (hmaps hz)]
    have h2eq : 2 * Lρ z = 2 * L ((ρ : ℂ) * z) := by
      have hlog := congrArg Complex.log hexp_eq
      rwa [Complex.log_exp hI2.1 hI2.2.le, Complex.log_exp hI1.1 hI1.2.le] at hlog
    exact mul_left_cancel₀ two_ne_zero h2eq
  have hsum_scaled : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ ((ρ : ℂ) ^ n * logCoeff f n) * z ^ n) (L ((ρ : ℂ) * z)) := by
    intro z hz
    exact (hL_sum ((ρ : ℂ) * z) (hmaps hz)).congr_fun fun n ↦ by
      rw [mul_pow]
      ring
  have hc1 := taylorCoeffZero_eq_of_hasSum_on_ball hLρ_sum k
  have hc2 := taylorCoeffZero_eq_of_hasSum_on_ball hsum_scaled k
  rw [taylorCoeffZero_def, hev.iteratedDeriv_eq k] at hc1
  rw [taylorCoeffZero_def] at hc2
  exact hc1.symm.trans hc2

end Complex
