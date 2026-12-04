module

public import PaperLib.NumericalAnalysis.CompactFiniteDifference.PadeCompact.Basic
public import Mathlib.Analysis.Calculus.Taylor

import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Taylor
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Quantitative Peano-Cauchy and Asymptotic Truncation Error Bounds for Padé Schemes

This module proves sharp non-asymptotic Peano-Cauchy Taylor remainder bounds and asymptotic
consistency (`IsBigO` on `𝓝[≠] 0`) for the 1D and 2D fourth-order compact operators and third-order
one-sided boundary operators defined in `PadeCompact.Basic`:

1. **1D centered and Padé compact operators**:
   - `abs_centeredDiff1D_sub_deriv_le`: $\frac{1}{6} M_3 h^2$.
   - `abs_padeCompactOp_sub_centeredDiff1D_le_of_isOpen` and
     `abs_padeCompactOp_sub_centeredDiff1D_le`: $\frac{1}{180} M_5 h^4$.
   - `abs_compactSecondDeriv_sub_iteratedDeriv2_le_of_isOpen` and
     `abs_compactSecondDeriv_sub_iteratedDeriv2_le`: $\frac{1}{360} M_6 h^4$.
2. **2D compact mixed derivative**:
   - `abs_compactMixedDeriv_sub_mixedPartial_le_of_isOpen` and
     `abs_compactMixedDeriv_sub_mixedPartial_le`: $\frac{1}{36} M_{3,3} h_x^2 h_y^2$.
3. **Asymptotic consistency (`𝓝[≠] 0`)**:
   - `centeredDiff1D_sub_deriv_isBigO` ($\mathcal{O}(h^2)$),
   - `padeCompactOp_sub_centeredDiff1D_isBigO` ($\mathcal{O}(h^4)$),
   - `compactSecondDeriv_sub_iteratedDeriv2_isBigO` ($\mathcal{O}(h^4)$),
   - `oneSidedFirstDeriv3_sub_deriv_isBigO` ($\mathcal{O}(h^3)$),
   - `oneSidedSecondDeriv3_sub_iteratedDeriv2_isBigO` ($\mathcal{O}(h^3)$).

## Main declarations

* `NumericalAnalysis.abs_centeredDiff1D_sub_deriv_le`,
  `NumericalAnalysis.abs_padeCompactOp_sub_centeredDiff1D_le_of_isOpen`,
  `NumericalAnalysis.abs_padeCompactOp_sub_centeredDiff1D_le`,
  `NumericalAnalysis.abs_compactSecondDeriv_sub_iteratedDeriv2_le_of_isOpen`,
  `NumericalAnalysis.abs_compactSecondDeriv_sub_iteratedDeriv2_le`,
  `NumericalAnalysis.abs_compactMixedDeriv_sub_mixedPartial_le_of_isOpen`,
  `NumericalAnalysis.abs_compactMixedDeriv_sub_mixedPartial_le`.
* `NumericalAnalysis.centeredDiff1D_sub_deriv_isBigO`,
  `NumericalAnalysis.padeCompactOp_sub_centeredDiff1D_isBigO`,
  `NumericalAnalysis.compactSecondDeriv_sub_iteratedDeriv2_isBigO`,
  `NumericalAnalysis.oneSidedFirstDeriv3_sub_deriv_isBigO`,
  `NumericalAnalysis.oneSidedSecondDeriv3_sub_iteratedDeriv2_isBigO`.
-/

@[expose] public section

open Filter Set
open scoped Asymptotics Topology

namespace NumericalAnalysis

section TaylorBounds

private lemma pow_four_eq_abs_pow_four (h : ℝ) : h ^ 4 = |h| ^ 4 := by
  calc h ^ 4 = (h ^ 2) ^ 2 := by ring
    _ = (|h| ^ 2) ^ 2 := by rw [sq_abs]
    _ = |h| ^ 4 := by ring

private lemma taylorWithinEval_two_eq_sum {f : ℝ → ℝ} {a x : ℝ} (hx : a ≠ x)
    (hf : ContDiffAt ℝ 3 f a) :
    taylorWithinEval f 2 (Set.uIcc a x) a x =
      f a + iteratedDeriv 1 f a * (x - a) + (1 / 2 : ℝ) * iteratedDeriv 2 f a * (x - a) ^ 2 := by
  have hu : UniqueDiffOn ℝ (Set.uIcc a x) := uniqueDiffOn_uIcc hx
  have hmem : a ∈ Set.uIcc a x := Set.left_mem_uIcc
  have hid : ∀ k ≤ 2, iteratedDerivWithin k f (Set.uIcc a x) a = iteratedDeriv k f a := by
    intro k hk
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv hu (hf.of_le (by exact_mod_cast Nat.le_succ_of_le hk))
        hmem]
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  simp only [smul_eq_mul, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, inv_one, mul_one,
    hid 0 (by omega), hid 1 (by omega), hid 2 (by omega), iteratedDeriv_zero]
  ring

private theorem abs_centeredDiff1D_sub_deriv_le_of_pos {f : ℝ → ℝ} {x h M₃ : ℝ}
    (hh : 0 < h) (hf : ContDiffOn ℝ 3 f (Set.Icc (x - h) (x + h)))
    (hM : ∀ t ∈ Set.Icc (x - h) (x + h), |iteratedDeriv 3 f t| ≤ M₃) :
    |centeredDiff1D h f x - deriv f x| ≤ (M₃ / 6) * h ^ 2 := by
  have hfx : ContDiffAt ℝ 3 f x :=
    hf.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  have hsub_p : Set.uIcc x (x + h) ⊆ Set.Icc (x - h) (x + h) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc (by linarith) le_rfl
  have hsub_m : Set.uIcc x (x - h) ⊆ Set.Icc (x - h) (x + h) := by
    rw [Set.uIcc_of_ge (by linarith)]
    exact Set.Icc_subset_Icc le_rfl (by linarith)
  have hne_p : x ≠ x + h := by linarith
  have hne_m : x ≠ x - h := by linarith
  obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne_p (hf.mono hsub_p)
  obtain ⟨ξ₂, hξ₂_mem, hξ₂⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne_m (hf.mono hsub_m)
  rw [taylorWithinEval_two_eq_sum hne_p hfx] at hξ₁
  rw [taylorWithinEval_two_eq_sum hne_m hfx] at hξ₂
  have hξ₁_bound : |iteratedDeriv 3 f ξ₁| ≤ M₃ :=
    hM ξ₁ (hsub_p (Set.Ioo_subset_Icc_self hξ₁_mem))
  have hξ₂_bound : |iteratedDeriv 3 f ξ₂| ≤ M₃ :=
    hM ξ₂ (hsub_m (Set.Ioo_subset_Icc_self hξ₂_mem))
  have hh_ne : h ≠ 0 := hh.ne'
  have hdiff_eq :
      centeredDiff1D h f x - deriv f x =
        (iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂) * h ^ 2 / 12 := by
    have hfac : ((2 + 1 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    have hrem1 :
        f (x + h) - (f x + iteratedDeriv 1 f x * h + (1 / 2 : ℝ) * iteratedDeriv 2 f x * h ^ 2) =
          iteratedDeriv 3 f ξ₁ * h ^ 3 / 6 := by
      simpa only [add_sub_cancel_left, hfac] using hξ₁
    have hrem2 :
        f (x - h) - (f x - iteratedDeriv 1 f x * h + (1 / 2 : ℝ) * iteratedDeriv 2 f x * h ^ 2) =
          -iteratedDeriv 3 f ξ₂ * h ^ 3 / 6 := by
      have hsub : (x - h) - x = -h := by ring
      rw [hsub] at hξ₂
      calc f (x - h) - (f x - iteratedDeriv 1 f x * h +
              (1 / 2 : ℝ) * iteratedDeriv 2 f x * h ^ 2)
          = f (x - h) - (f x + iteratedDeriv 1 f x * (-h) +
              (1 / 2 : ℝ) * iteratedDeriv 2 f x * (-h) ^ 2) := by ring
        _ = iteratedDeriv 3 f ξ₂ * (-h) ^ (2 + 1) / ((2 + 1 : ℕ).factorial : ℝ) := hξ₂
        _ = -iteratedDeriv 3 f ξ₂ * h ^ 3 / 6 := by rw [hfac]; ring
    rw [centeredDiff1D_apply, ← iteratedDeriv_one]
    have hnum : f (x + h) - f (x - h) - 2 * iteratedDeriv 1 f x * h =
        (iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂) * h ^ 3 / 6 := by
      linarith
    field_simp
    linarith
  rw [hdiff_eq, abs_div, abs_mul, abs_pow, abs_of_pos hh, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  calc |iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂| * h ^ 2 / 12
      ≤ (|iteratedDeriv 3 f ξ₁| + |iteratedDeriv 3 f ξ₂|) * h ^ 2 / 12 := by
        gcongr
        exact abs_add_le _ _
    _ ≤ (M₃ + M₃) * h ^ 2 / 12 := by gcongr
    _ = (M₃ / 6) * h ^ 2 := by ring

/-- Quantitative `O(h^2)` error bound for `centeredDiff1D h f x - deriv f x`. -/
theorem abs_centeredDiff1D_sub_deriv_le {f : ℝ → ℝ} {x h M₃ : ℝ}
    (hh : h ≠ 0) (hf : ContDiffOn ℝ 3 f (Set.Icc (x - |h|) (x + |h|)))
    (hM : ∀ t ∈ Set.Icc (x - |h|) (x + |h|), |iteratedDeriv 3 f t| ≤ M₃) :
    |centeredDiff1D h f x - deriv f x| ≤ (M₃ / 6) * h ^ 2 := by
  rcases lt_trichotomy h 0 with hneg | rfl | hpos
  · have habs : |h| = -h := abs_of_neg hneg
    rw [← centeredDiff1D_neg_step, ← habs, ← sq_abs h]
    exact abs_centeredDiff1D_sub_deriv_le_of_pos (abs_pos.mpr hh) hf hM
  · exact (hh rfl).elim
  · have habs : |h| = h := abs_of_pos hpos
    rw [habs] at hf hM
    exact abs_centeredDiff1D_sub_deriv_le_of_pos hpos hf hM

private lemma cauchy_mvt_zero {F G F' G' : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hF_cont : ContinuousOn F (Set.Icc 0 b)) (hG_cont : ContinuousOn G (Set.Icc 0 b))
    (hF_diff : ∀ t ∈ Set.Ioo 0 b, HasDerivAt F (F' t) t)
    (hG_diff : ∀ t ∈ Set.Ioo 0 b, HasDerivAt G (G' t) t)
    (hF0 : F 0 = 0) (hG0 : G 0 = 0) :
    ∃ t ∈ Set.Ioo 0 b, F b * G' t = G b * F' t := by
  obtain ⟨t, ht, hratio⟩ :=
    exists_ratio_hasDerivAt_eq_ratio_slope F F' hb hF_cont hF_diff G G' hG_cont hG_diff
  refine ⟨t, ht, ?_⟩
  rw [hF0, hG0, sub_zero, sub_zero] at hratio
  exact hratio.symm

private lemma iteratedDeriv_odd_symm {u : ℝ → ℝ} {k : ℕ} {x t : ℝ}
    (hplus : ContDiffAt ℝ k u (x + t)) (hminus : ContDiffAt ℝ k u (x - t)) :
    iteratedDeriv k (fun s ↦ (u (x + s) - u (x - s)) / 2) t =
      (iteratedDeriv k u (x + t) - (-1 : ℝ) ^ k * iteratedDeriv k u (x - t)) / 2 := by
  have hp : ContDiffAt ℝ k (fun s ↦ u (x + s)) t :=
    hplus.comp t (contDiff_const.add contDiff_id).contDiffAt
  have hm : ContDiffAt ℝ k (fun s ↦ u (x - s)) t :=
    hminus.comp t (contDiff_const.sub contDiff_id).contDiffAt
  rw [iteratedDeriv_div_const, iteratedDeriv_fun_sub hp hm,
    iteratedDeriv_comp_const_add, iteratedDeriv_comp_const_sub]
  dsimp only
  rw [smul_eq_mul]

private lemma iteratedDeriv_even_symm {u : ℝ → ℝ} {k : ℕ} {x t : ℝ}
    (hplus : ContDiffAt ℝ k u (x + t)) (hminus : ContDiffAt ℝ k u (x - t)) :
    iteratedDeriv k (fun s ↦ (u (x + s) + u (x - s)) / 2) t =
      (iteratedDeriv k u (x + t) + (-1 : ℝ) ^ k * iteratedDeriv k u (x - t)) / 2 := by
  have hp : ContDiffAt ℝ k (fun s ↦ u (x + s)) t :=
    hplus.comp t (contDiff_const.add contDiff_id).contDiffAt
  have hm : ContDiffAt ℝ k (fun s ↦ u (x - s)) t :=
    hminus.comp t (contDiff_const.sub contDiff_id).contDiffAt
  rw [iteratedDeriv_div_const, iteratedDeriv_fun_add hp hm,
    iteratedDeriv_comp_const_add, iteratedDeriv_comp_const_sub]
  dsimp only
  rw [smul_eq_mul]

private lemma hasDerivAt_iteratedDeriv_of_contDiffAt {f : ℝ → ℝ} {k n : ℕ} {b : ℝ}
    (hk : k + 1 ≤ n) (hf : ∀ t ∈ Set.Icc 0 b, ContDiffAt ℝ n f t) :
    ∀ t ∈ Set.Ioo 0 b, HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  intro t ht
  have hcont : ContDiffAt ℝ (k + 1) f t :=
    (hf t ⟨ht.1.le, ht.2.le⟩).of_le (by exact_mod_cast hk)
  have hfd : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) t :=
    (hcont.iteratedFDeriv_right (m := 1) (by rw [add_comm])).differentiableAt one_ne_zero
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) ℝ (fun _ ↦ 1)
  have hfun : iteratedDeriv k f = fun y ↦ ev (iteratedFDeriv ℝ k f y) :=
    funext fun _ ↦ iteratedDeriv_eq_iteratedFDeriv
  have hdiff : DifferentiableAt ℝ (iteratedDeriv k f) t := by
    rw [hfun]
    exact ev.differentiableAt.comp t hfd
  rw [iteratedDeriv_succ]
  exact hdiff.hasDerivAt

private lemma continuousOn_iteratedDeriv_of_contDiffAt {f : ℝ → ℝ} {k n : ℕ} {b : ℝ}
    (hk : k ≤ n) (hf : ∀ t ∈ Set.Icc 0 b, ContDiffAt ℝ n f t) :
    ContinuousOn (iteratedDeriv k f) (Set.Icc 0 b) := by
  intro t ht
  have hcont : ContDiffAt ℝ k f t := (hf t ht).of_le (by exact_mod_cast hk)
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) ℝ (fun _ ↦ 1)
  have hfun : iteratedDeriv k f = fun y ↦ ev (iteratedFDeriv ℝ k f y) :=
    funext fun _ ↦ iteratedDeriv_eq_iteratedFDeriv
  rw [hfun]
  have hca : ContinuousAt (fun y ↦ ev (iteratedFDeriv ℝ k f y)) t :=
    ev.continuous.continuousAt.comp (hcont.continuousAt_iteratedFDeriv le_rfl)
  exact hca.continuousWithinAt

private theorem abs_padeCompactOp_sub_centeredDiff1D_le_of_pos {u : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) {x h M₅ : ℝ} (hh : 0 < h)
    (hsub : Set.Icc (x - h) (x + h) ⊆ U) (hu : ContDiffOn ℝ 5 u U)
    (hM : ∀ t ∈ Set.Icc (x - h) (x + h), |iteratedDeriv 5 u t| ≤ M₅) :
    |padeCompactOp h (deriv u) x - centeredDiff1D h u x| ≤ (M₅ / 180) * h ^ 4 := by
  let φ : ℝ → ℝ := fun s ↦ (u (x + s) - u (x - s)) / 2
  have hu_at : ∀ t ∈ Set.Icc (x - h) (x + h), ContDiffAt ℝ 5 u t := fun t ht ↦
    hu.contDiffAt (hU.mem_nhds (hsub ht))
  have hφ_at : ∀ s ∈ Set.Icc 0 h, ContDiffAt ℝ 5 φ s := fun s hs ↦ by
    have hp : ContDiffAt ℝ 5 (fun r ↦ u (x + r)) s :=
      (hu_at (x + s) ⟨by linarith [hs.1, hh], by linarith [hs.2]⟩).comp s
        (contDiff_const.add contDiff_id).contDiffAt
    have hm : ContDiffAt ℝ 5 (fun r ↦ u (x - r)) s :=
      (hu_at (x - s) ⟨by linarith [hs.2], by linarith [hs.1, hh]⟩).comp s
        (contDiff_const.sub contDiff_id).contDiffAt
    exact (hp.sub hm).div_const 2
  have hux : ContDiffAt ℝ 5 u x := hu_at x ⟨by linarith, by linarith⟩
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : ∀ s ∈ Set.Icc 0 h,
      iteratedDeriv 1 φ s = (deriv u (x + s) + deriv u (x - s)) / 2 := fun s hs ↦ by
    have hp : ContDiffAt ℝ 1 u (x + s) :=
      (hu_at (x + s) ⟨by linarith [hs.1, hh], by linarith [hs.2]⟩).of_le (by norm_num)
    have hm : ContDiffAt ℝ 1 u (x - s) :=
      (hu_at (x - s) ⟨by linarith [hs.2], by linarith [hs.1, hh]⟩).of_le (by norm_num)
    rw [iteratedDeriv_odd_symm hp hm]
    simp only [iteratedDeriv_one, pow_one, neg_one_mul]
    ring
  have hφ2_0 : iteratedDeriv 2 φ 0 = 0 := by
    have h0 := iteratedDeriv_odd_symm (k := 2) (x := x) (t := 0)
      (by simpa using hux.of_le (by norm_num)) (by simpa using hux.of_le (by norm_num))
    simpa [φ] using h0
  have hφ4_0 : iteratedDeriv 4 φ 0 = 0 := by
    have h0 := iteratedDeriv_odd_symm (k := 4) (x := x) (t := 0)
      (by simpa using hux.of_le (by norm_num)) (by simpa using hux.of_le (by norm_num))
    change iteratedDeriv 4 φ 0 = _ at h0
    rw [h0]
    norm_num
  let c : ℝ := (2 / 3 : ℝ) * iteratedDeriv 1 φ 0
  let F : ℝ → ℝ := fun s ↦ s * (c + (1 / 3 : ℝ) * iteratedDeriv 1 φ s) - φ s
  let F1 : ℝ → ℝ := fun s ↦ c - (2 / 3 : ℝ) * iteratedDeriv 1 φ s +
    (1 / 3 : ℝ) * s * iteratedDeriv 2 φ s
  let F2 : ℝ → ℝ := fun s ↦ -(1 / 3 : ℝ) * iteratedDeriv 2 φ s +
    (1 / 3 : ℝ) * s * iteratedDeriv 3 φ s
  let F3 : ℝ → ℝ := fun s ↦ (1 / 3 : ℝ) * s * iteratedDeriv 4 φ s
  have hF0 : F 0 = 0 := by simp [F, hφ0]
  have hF1_0 : F1 0 = 0 := by simp [F1, c]
  have hF2_0 : F2 0 = 0 := by simp [F2, hφ2_0]
  have hF_diff : ∀ s ∈ Set.Ioo 0 h, HasDerivAt F (F1 s) s := fun s hs ↦ by
    have hdφ : HasDerivAt φ (iteratedDeriv 1 φ s) s := by
      simpa using hasDerivAt_iteratedDeriv_of_contDiffAt (k := 0) (n := 5) (by omega) hφ_at s hs
    have hdφ1 : HasDerivAt (iteratedDeriv 1 φ) (iteratedDeriv 2 φ s) s :=
      hasDerivAt_iteratedDeriv_of_contDiffAt (k := 1) (n := 5) (by omega) hφ_at s hs
    refine (((hasDerivAt_id s).mul ((hdφ1.const_mul (1 / 3 : ℝ)).const_add c)).sub
      hdφ).congr_deriv ?_
    simp only [id_eq, F1]
    ring
  have hF1_diff : ∀ s ∈ Set.Ioo 0 h, HasDerivAt F1 (F2 s) s := fun s hs ↦ by
    have hdφ1 : HasDerivAt (iteratedDeriv 1 φ) (iteratedDeriv 2 φ s) s :=
      hasDerivAt_iteratedDeriv_of_contDiffAt (k := 1) (n := 5) (by omega) hφ_at s hs
    have hdφ2 : HasDerivAt (iteratedDeriv 2 φ) (iteratedDeriv 3 φ s) s :=
      hasDerivAt_iteratedDeriv_of_contDiffAt (k := 2) (n := 5) (by omega) hφ_at s hs
    refine (((hdφ1.const_mul (2 / 3 : ℝ)).const_sub c).add
      (((hasDerivAt_id s).const_mul (1 / 3 : ℝ)).mul hdφ2)).congr_deriv ?_
    simp only [id_eq, F2]
    ring
  have hF2_diff : ∀ s ∈ Set.Ioo 0 h, HasDerivAt F2 (F3 s) s := fun s hs ↦ by
    have hdφ2 : HasDerivAt (iteratedDeriv 2 φ) (iteratedDeriv 3 φ s) s :=
      hasDerivAt_iteratedDeriv_of_contDiffAt (k := 2) (n := 5) (by omega) hφ_at s hs
    have hdφ3 : HasDerivAt (iteratedDeriv 3 φ) (iteratedDeriv 4 φ s) s :=
      hasDerivAt_iteratedDeriv_of_contDiffAt (k := 3) (n := 5) (by omega) hφ_at s hs
    refine ((hdφ2.const_mul (-(1 / 3 : ℝ))).add
      (((hasDerivAt_id s).const_mul (1 / 3 : ℝ)).mul hdφ3)).congr_deriv ?_
    simp only [id_eq, F3]
    ring
  have hF_cont : ContinuousOn F (Set.Icc 0 h) := by
    have h0 := continuousOn_iteratedDeriv_of_contDiffAt (k := 0) (n := 5) (by omega) hφ_at
    have h1 := continuousOn_iteratedDeriv_of_contDiffAt (k := 1) (n := 5) (by omega) hφ_at
    exact (continuousOn_id.mul (continuousOn_const.add (continuousOn_const.mul h1))).sub
      (by simpa using h0)
  have hF1_cont : ContinuousOn F1 (Set.Icc 0 h) := by
    have h1 := continuousOn_iteratedDeriv_of_contDiffAt (k := 1) (n := 5) (by omega) hφ_at
    have h2 := continuousOn_iteratedDeriv_of_contDiffAt (k := 2) (n := 5) (by omega) hφ_at
    exact (continuousOn_const.sub (continuousOn_const.mul h1)).add
      ((continuousOn_const.mul continuousOn_id).mul h2)
  have hF2_cont : ContinuousOn F2 (Set.Icc 0 h) := by
    have h2 := continuousOn_iteratedDeriv_of_contDiffAt (k := 2) (n := 5) (by omega) hφ_at
    have h3 := continuousOn_iteratedDeriv_of_contDiffAt (k := 3) (n := 5) (by omega) hφ_at
    exact (continuousOn_const.mul h2).add ((continuousOn_const.mul continuousOn_id).mul h3)
  obtain ⟨t₁, ht₁, hmvt1⟩ := cauchy_mvt_zero (G := fun t ↦ t ^ 5) (G' := fun t ↦ 5 * t ^ 4)
    hh hF_cont (continuousOn_id.pow 5) hF_diff
    (fun t _ ↦ by simpa using hasDerivAt_pow 5 t) hF0 (by simp)
  have hsub1 : Set.Icc 0 t₁ ⊆ Set.Icc 0 h := Set.Icc_subset_Icc_right ht₁.2.le
  obtain ⟨t₂, ht₂, hmvt2⟩ := cauchy_mvt_zero (G := fun t ↦ 5 * t ^ 4) (G' := fun t ↦ 20 * t ^ 3)
    ht₁.1 (hF1_cont.mono hsub1) (continuousOn_const.mul (continuousOn_id.pow 4))
    (fun t ht ↦ hF1_diff t ⟨ht.1, ht.2.trans ht₁.2⟩)
    (fun t _ ↦ by convert (hasDerivAt_pow 4 t).const_mul (5 : ℝ) using 1; ring)
    hF1_0 (by simp)
  have hsub2 : Set.Icc 0 t₂ ⊆ Set.Icc 0 h :=
    Set.Icc_subset_Icc_right (ht₂.2.le.trans ht₁.2.le)
  obtain ⟨t₃, ht₃, hmvt3⟩ := cauchy_mvt_zero (G := fun t ↦ 20 * t ^ 3) (G' := fun t ↦ 60 * t ^ 2)
    ht₂.1 (hF2_cont.mono hsub2) (continuousOn_const.mul (continuousOn_id.pow 3))
    (fun t ht ↦ hF2_diff t ⟨ht.1, ht.2.trans (ht₂.2.trans ht₁.2)⟩)
    (fun t _ ↦ by convert (hasDerivAt_pow 3 t).const_mul (20 : ℝ) using 1; ring)
    hF2_0 (by simp)
  have hsub3 : Set.Icc 0 t₃ ⊆ Set.Icc 0 h :=
    Set.Icc_subset_Icc_right (ht₃.2.le.trans (ht₂.2.le.trans ht₁.2.le))
  obtain ⟨t₄, ht₄, hmvt4⟩ := exists_hasDerivAt_eq_slope (iteratedDeriv 4 φ) (iteratedDeriv 5 φ)
    ht₃.1 ((continuousOn_iteratedDeriv_of_contDiffAt (k := 4) (n := 5) (by omega) hφ_at).mono
      hsub3)
    (fun t ht ↦ hasDerivAt_iteratedDeriv_of_contDiffAt (k := 4) (n := 5) (by omega) hφ_at t
      ⟨ht.1, ht.2.trans (ht₃.2.trans (ht₂.2.trans ht₁.2))⟩)
  rw [hφ4_0, sub_zero, sub_zero] at hmvt4
  have ht₄_pos : 0 < t₄ := ht₄.1
  have ht₄_lt : t₄ < h := ht₄.2.trans (ht₃.2.trans (ht₂.2.trans ht₁.2))
  have hφ4_t₃ : iteratedDeriv 4 φ t₃ = iteratedDeriv 5 φ t₄ * t₃ :=
    ((eq_div_iff ht₃.1.ne').mp hmvt4).symm
  have hF_eq : F h = (iteratedDeriv 5 φ t₄ / 180) * h ^ 5 := by
    have hF3_val : F3 t₃ = (1 / 3 : ℝ) * t₃ ^ 2 * iteratedDeriv 5 φ t₄ := by
      dsimp [F3]
      rw [hφ4_t₃]
      ring
    rw [hF3_val] at hmvt3
    have h1 : F h * (5 * t₁ ^ 4) = h ^ 5 * F1 t₁ := hmvt1
    have h2 : F1 t₁ * (20 * t₂ ^ 3) = 5 * t₁ ^ 4 * F2 t₂ := hmvt2
    have h3 :
        F2 t₂ * (60 * t₃ ^ 2) = 20 * t₂ ^ 3 * ((1 / 3 : ℝ) * t₃ ^ 2 * iteratedDeriv 5 φ t₄) :=
      hmvt3
    have hF2_val : F2 t₂ = (1 / 9 : ℝ) * t₂ ^ 3 * iteratedDeriv 5 φ t₄ := by
      have h60 : (60 : ℝ) * t₃ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 ht₃.1.ne')
      apply mul_right_cancel₀ h60
      linarith
    rw [hF2_val] at h2
    have hF1_val : F1 t₁ = (1 / 36 : ℝ) * t₁ ^ 4 * iteratedDeriv 5 φ t₄ := by
      have h20 : (20 : ℝ) * t₂ ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 ht₂.1.ne')
      apply mul_right_cancel₀ h20
      linarith
    rw [hF1_val] at h1
    have h5 : (5 : ℝ) * t₁ ^ 4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 ht₁.1.ne')
    apply mul_right_cancel₀ h5
    linarith
  have hdiff_eq :
      padeCompactOp h (deriv u) x - centeredDiff1D h u x = F h / h := by
    have hst := padeCompactOp_eq_stencil hh.ne' (deriv u) x
    have hφ1_0 : iteratedDeriv 1 φ 0 = deriv u x := by
      rw [hφ1 0 ⟨le_rfl, hh.le⟩]
      simp only [add_zero, sub_zero]
      ring
    have hφ1_h : iteratedDeriv 1 φ h = (deriv u (x + h) + deriv u (x - h)) / 2 :=
      hφ1 h ⟨hh.le, le_rfl⟩
    have hFh :
        F h = h * ((2 / 3 : ℝ) * iteratedDeriv 1 φ 0 + (1 / 3 : ℝ) * iteratedDeriv 1 φ h) - φ h :=
      rfl
    rw [hst, centeredDiff1D_apply, hFh, hφ1_0, hφ1_h]
    dsimp [φ]
    field_simp [hh.ne']
    ring
  have hφ5_bound : |iteratedDeriv 5 φ t₄| ≤ M₅ := by
    have hp5 : ContDiffAt ℝ 5 u (x + t₄) := hu_at (x + t₄) ⟨by linarith, by linarith⟩
    have hm5 : ContDiffAt ℝ 5 u (x - t₄) := hu_at (x - t₄) ⟨by linarith, by linarith⟩
    rw [iteratedDeriv_odd_symm hp5 hm5]
    have hp_b : |iteratedDeriv 5 u (x + t₄)| ≤ M₅ :=
      hM (x + t₄) ⟨by linarith, by linarith⟩
    have hm_b : |iteratedDeriv 5 u (x - t₄)| ≤ M₅ :=
      hM (x - t₄) ⟨by linarith, by linarith⟩
    calc |(iteratedDeriv 5 u (x + t₄) - (-1 : ℝ) ^ 5 * iteratedDeriv 5 u (x - t₄)) / 2|
        ≤ (|iteratedDeriv 5 u (x + t₄)| + |(-1 : ℝ) ^ 5 * iteratedDeriv 5 u (x - t₄)|) / 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
      _ = (|iteratedDeriv 5 u (x + t₄)| + |iteratedDeriv 5 u (x - t₄)|) / 2 := by
          simp
      _ ≤ (M₅ + M₅) / 2 := by gcongr
      _ = M₅ := by ring
  have hdivh : (iteratedDeriv 5 φ t₄ / 180) * h ^ 5 / h = iteratedDeriv 5 φ t₄ / 180 * h ^ 4 := by
    field_simp [hh.ne']
  rw [hdiff_eq, hF_eq, hdivh,
    abs_mul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 180), abs_of_pos hh]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hφ5_bound (by norm_num)) (by positivity)

/-- Local Peano-Cauchy `O(h^4)` error bound for `padeCompactOp h (deriv u) x - centeredDiff1D h u x`
on an open set `U` containing `[x - |h|, x + |h|]`. -/
theorem abs_padeCompactOp_sub_centeredDiff1D_le_of_isOpen {u : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) {x h M₅ : ℝ} (hh : h ≠ 0)
    (hsub : Set.Icc (x - |h|) (x + |h|) ⊆ U) (hu : ContDiffOn ℝ 5 u U)
    (hM : ∀ t ∈ Set.Icc (x - |h|) (x + |h|), |iteratedDeriv 5 u t| ≤ M₅) :
    |padeCompactOp h (deriv u) x - centeredDiff1D h u x| ≤ (M₅ / 180) * h ^ 4 := by
  rcases lt_trichotomy h 0 with hneg | rfl | hpos
  · have habs : |h| = -h := abs_of_neg hneg
    rw [← padeCompactOp_neg_step, ← centeredDiff1D_neg_step, ← habs, pow_four_eq_abs_pow_four h]
    exact abs_padeCompactOp_sub_centeredDiff1D_le_of_pos hU (abs_pos.mpr hh) hsub hu hM
  · exact (hh rfl).elim
  · have habs : |h| = h := abs_of_pos hpos
    rw [habs] at hsub hM
    exact abs_padeCompactOp_sub_centeredDiff1D_le_of_pos hU hpos hsub hu hM

/-- Global Peano-Cauchy `O(h^4)` error bound for
`padeCompactOp h (deriv u) x - centeredDiff1D h u x` for `ContDiff ℝ 5 u`. -/
theorem abs_padeCompactOp_sub_centeredDiff1D_le {u : ℝ → ℝ}
    (hu : ContDiff ℝ 5 u) {x h M₅ : ℝ} (hh : h ≠ 0)
    (hM : ∀ t ∈ Set.Icc (x - |h|) (x + |h|), |iteratedDeriv 5 u t| ≤ M₅) :
    |padeCompactOp h (deriv u) x - centeredDiff1D h u x| ≤ (M₅ / 180) * h ^ 4 :=
  abs_padeCompactOp_sub_centeredDiff1D_le_of_isOpen isOpen_univ hh
    (Set.subset_univ _) hu.contDiffOn hM

private theorem abs_compactSecondDeriv_sub_iteratedDeriv2_le_of_pos {u : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) {x h M₆ : ℝ} (hh : 0 < h)
    (hsub : Set.Icc (x - h) (x + h) ⊆ U) (hu : ContDiffOn ℝ 6 u U)
    (hM : ∀ t ∈ Set.Icc (x - h) (x + h), |iteratedDeriv 6 u t| ≤ M₆) :
    |compactSecondDeriv h u (deriv u) x - iteratedDeriv 2 u x| ≤ (M₆ / 360) * h ^ 4 := by
  let ψ : ℝ → ℝ := fun s ↦ (u (x + s) + u (x - s)) / 2 - u x
  have hu_at : ∀ t ∈ Set.Icc (x - h) (x + h), ContDiffAt ℝ 6 u t := fun t ht ↦
    hu.contDiffAt (hU.mem_nhds (hsub ht))
  have hψ_at : ∀ s ∈ Set.Icc 0 h, ContDiffAt ℝ 6 ψ s := fun s hs ↦ by
    have hp : ContDiffAt ℝ 6 (fun r ↦ u (x + r)) s :=
      (hu_at (x + s) ⟨by linarith [hs.1, hh], by linarith [hs.2]⟩).comp s
        (contDiff_const.add contDiff_id).contDiffAt
    have hm : ContDiffAt ℝ 6 (fun r ↦ u (x - r)) s :=
      (hu_at (x - s) ⟨by linarith [hs.2], by linarith [hs.1, hh]⟩).comp s
        (contDiff_const.sub contDiff_id).contDiffAt
    exact ((hp.add hm).div_const 2).sub contDiffAt_const
  have hux : ContDiffAt ℝ 6 u x := hu_at x ⟨by linarith, by linarith⟩
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ_deriv_pos : ∀ k ≥ 1, ∀ s : ℝ,
      iteratedDeriv k ψ s = iteratedDeriv k (fun t ↦ (u (x + t) + u (x - t)) / 2) s := by
    intro k hk s
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show ψ = fun t ↦ -u x + (u (x + t) + u (x - t)) / 2 from funext fun t ↦ by dsimp [ψ]; ring]
    exact iteratedDeriv_const_add (by omega) (-u x)
  have hψ1 : ∀ s ∈ Set.Icc 0 h,
      iteratedDeriv 1 ψ s = (deriv u (x + s) - deriv u (x - s)) / 2 := fun s hs ↦ by
    have hp : ContDiffAt ℝ 1 u (x + s) :=
      (hu_at (x + s) ⟨by linarith [hs.1, hh], by linarith [hs.2]⟩).of_le (by norm_num)
    have hm : ContDiffAt ℝ 1 u (x - s) :=
      (hu_at (x - s) ⟨by linarith [hs.2], by linarith [hs.1, hh]⟩).of_le (by norm_num)
    rw [hψ_deriv_pos 1 le_rfl, iteratedDeriv_even_symm hp hm]
    simp only [iteratedDeriv_one, pow_one, neg_one_mul]
    ring
  have hψ1_0 : iteratedDeriv 1 ψ 0 = 0 := by
    rw [hψ1 0 ⟨le_rfl, hh.le⟩]
    simp only [add_zero, sub_zero]
    ring
  have hψ2_0 : iteratedDeriv 2 ψ 0 = iteratedDeriv 2 u x := by
    rw [hψ_deriv_pos 2 (by omega)]
    have h0 := iteratedDeriv_even_symm (k := 2) (x := x) (t := 0)
      (by simpa using hux.of_le (by norm_num)) (by simpa using hux.of_le (by norm_num))
    simpa using h0
  have hψ3_0 : iteratedDeriv 3 ψ 0 = 0 := by
    rw [hψ_deriv_pos 3 (by omega)]
    have h0 := iteratedDeriv_even_symm (k := 3) (x := x) (t := 0)
      (by simpa using hux.of_le (by norm_num)) (by simpa using hux.of_le (by norm_num))
    change iteratedDeriv 3 (fun s ↦ (u (x + s) + u (x - s)) / 2) 0 = _ at h0
    rw [h0]
    norm_num
  have hψ5_0 : iteratedDeriv 5 ψ 0 = 0 := by
    rw [hψ_deriv_pos 5 (by omega)]
    have h0 := iteratedDeriv_even_symm (k := 5) (x := x) (t := 0)
      (by simpa using hux.of_le (by norm_num)) (by simpa using hux.of_le (by norm_num))
    change iteratedDeriv 5 (fun s ↦ (u (x + s) + u (x - s)) / 2) 0 = _ at h0
    rw [h0]
    norm_num
  let c₂ : ℝ := iteratedDeriv 2 ψ 0
  let H : ℝ → ℝ := fun s ↦ 4 * ψ s - s * iteratedDeriv 1 ψ s - c₂ * s ^ 2
  let H1 : ℝ → ℝ := fun s ↦ 3 * iteratedDeriv 1 ψ s - s * iteratedDeriv 2 ψ s - 2 * c₂ * s
  let H2 : ℝ → ℝ := fun s ↦ 2 * (iteratedDeriv 2 ψ s - c₂) - s * iteratedDeriv 3 ψ s
  let H3 : ℝ → ℝ := fun s ↦ iteratedDeriv 3 ψ s - s * iteratedDeriv 4 ψ s
  let H4 : ℝ → ℝ := fun s ↦ -s * iteratedDeriv 5 ψ s
  have hH0 : H 0 = 0 := by simp [H, hψ0]
  have hH1_0 : H1 0 = 0 := by simp only [H1]; rw [hψ1_0]; ring
  have hH2_0 : H2 0 = 0 := by simp [H2, c₂]
  have hH3_0 : H3 0 = 0 := by simp [H3, hψ3_0]
  have hH_diff : ∀ s ∈ Set.Ioo 0 h, HasDerivAt H (H1 s) s := fun s hs ↦ by
    have hd0 : HasDerivAt ψ (iteratedDeriv 1 ψ s) s := by
      simpa using hasDerivAt_iteratedDeriv_of_contDiffAt (k := 0) (n := 6) (by omega) hψ_at s hs
    have hd1 : HasDerivAt (iteratedDeriv 1 ψ) (iteratedDeriv 2 ψ s) s :=
      hasDerivAt_iteratedDeriv_of_contDiffAt (k := 1) (n := 6) (by omega) hψ_at s hs
    refine (((hd0.const_mul 4).sub ((hasDerivAt_id s).mul hd1)).sub
      ((hasDerivAt_pow 2 s).const_mul c₂)).congr_deriv ?_
    simp only [id_eq, H1]
    ring
  have hH1_diff : ∀ s ∈ Set.Ioo 0 h, HasDerivAt H1 (H2 s) s := fun s hs ↦ by
    have hd1 : HasDerivAt (iteratedDeriv 1 ψ) (iteratedDeriv 2 ψ s) s :=
      hasDerivAt_iteratedDeriv_of_contDiffAt (k := 1) (n := 6) (by omega) hψ_at s hs
    have hd2 : HasDerivAt (iteratedDeriv 2 ψ) (iteratedDeriv 3 ψ s) s :=
      hasDerivAt_iteratedDeriv_of_contDiffAt (k := 2) (n := 6) (by omega) hψ_at s hs
    refine (((hd1.const_mul 3).sub ((hasDerivAt_id s).mul hd2)).sub
      ((hasDerivAt_id s).const_mul (2 * c₂))).congr_deriv ?_
    simp only [id_eq, H2]
    ring
  have hH2_diff : ∀ s ∈ Set.Ioo 0 h, HasDerivAt H2 (H3 s) s := fun s hs ↦ by
    have hd2 : HasDerivAt (iteratedDeriv 2 ψ) (iteratedDeriv 3 ψ s) s :=
      hasDerivAt_iteratedDeriv_of_contDiffAt (k := 2) (n := 6) (by omega) hψ_at s hs
    have hd3 : HasDerivAt (iteratedDeriv 3 ψ) (iteratedDeriv 4 ψ s) s :=
      hasDerivAt_iteratedDeriv_of_contDiffAt (k := 3) (n := 6) (by omega) hψ_at s hs
    refine (((hd2.sub_const c₂).const_mul 2).sub ((hasDerivAt_id s).mul hd3)).congr_deriv ?_
    simp only [id_eq, H3]
    ring
  have hH3_diff : ∀ s ∈ Set.Ioo 0 h, HasDerivAt H3 (H4 s) s := fun s hs ↦ by
    have hd3 : HasDerivAt (iteratedDeriv 3 ψ) (iteratedDeriv 4 ψ s) s :=
      hasDerivAt_iteratedDeriv_of_contDiffAt (k := 3) (n := 6) (by omega) hψ_at s hs
    have hd4 : HasDerivAt (iteratedDeriv 4 ψ) (iteratedDeriv 5 ψ s) s :=
      hasDerivAt_iteratedDeriv_of_contDiffAt (k := 4) (n := 6) (by omega) hψ_at s hs
    refine (hd3.sub ((hasDerivAt_id s).mul hd4)).congr_deriv ?_
    simp only [id_eq, H4]
    ring
  have hH_cont : ContinuousOn H (Set.Icc 0 h) := by
    have h0 := continuousOn_iteratedDeriv_of_contDiffAt (k := 0) (n := 6) (by omega) hψ_at
    have h1 := continuousOn_iteratedDeriv_of_contDiffAt (k := 1) (n := 6) (by omega) hψ_at
    exact ((continuousOn_const.mul (by simpa using h0)).sub (continuousOn_id.mul h1)).sub
      (continuousOn_const.mul (continuousOn_id.pow 2))
  have hH1_cont : ContinuousOn H1 (Set.Icc 0 h) := by
    have h1 := continuousOn_iteratedDeriv_of_contDiffAt (k := 1) (n := 6) (by omega) hψ_at
    have h2 := continuousOn_iteratedDeriv_of_contDiffAt (k := 2) (n := 6) (by omega) hψ_at
    exact ((continuousOn_const.mul h1).sub (continuousOn_id.mul h2)).sub
      (continuousOn_const.mul continuousOn_id)
  have hH2_cont : ContinuousOn H2 (Set.Icc 0 h) := by
    have h2 := continuousOn_iteratedDeriv_of_contDiffAt (k := 2) (n := 6) (by omega) hψ_at
    have h3 := continuousOn_iteratedDeriv_of_contDiffAt (k := 3) (n := 6) (by omega) hψ_at
    exact (continuousOn_const.mul (h2.sub continuousOn_const)).sub (continuousOn_id.mul h3)
  have hH3_cont : ContinuousOn H3 (Set.Icc 0 h) := by
    have h3 := continuousOn_iteratedDeriv_of_contDiffAt (k := 3) (n := 6) (by omega) hψ_at
    have h4 := continuousOn_iteratedDeriv_of_contDiffAt (k := 4) (n := 6) (by omega) hψ_at
    exact h3.sub (continuousOn_id.mul h4)
  obtain ⟨t₁, ht₁, hmvt1⟩ := cauchy_mvt_zero (G := fun t ↦ t ^ 6) (G' := fun t ↦ 6 * t ^ 5)
    hh hH_cont (continuousOn_id.pow 6) hH_diff
    (fun t _ ↦ by simpa using hasDerivAt_pow 6 t) hH0 (by simp)
  have hsub1 : Set.Icc 0 t₁ ⊆ Set.Icc 0 h := Set.Icc_subset_Icc_right ht₁.2.le
  obtain ⟨t₂, ht₂, hmvt2⟩ := cauchy_mvt_zero (G := fun t ↦ 6 * t ^ 5) (G' := fun t ↦ 30 * t ^ 4)
    ht₁.1 (hH1_cont.mono hsub1) (continuousOn_const.mul (continuousOn_id.pow 5))
    (fun t ht ↦ hH1_diff t ⟨ht.1, ht.2.trans ht₁.2⟩)
    (fun t _ ↦ by convert (hasDerivAt_pow 5 t).const_mul (6 : ℝ) using 1; ring)
    hH1_0 (by simp)
  have hsub2 : Set.Icc 0 t₂ ⊆ Set.Icc 0 h :=
    Set.Icc_subset_Icc_right (ht₂.2.le.trans ht₁.2.le)
  obtain ⟨t₃, ht₃, hmvt3⟩ := cauchy_mvt_zero (G := fun t ↦ 30 * t ^ 4) (G' := fun t ↦ 120 * t ^ 3)
    ht₂.1 (hH2_cont.mono hsub2) (continuousOn_const.mul (continuousOn_id.pow 4))
    (fun t ht ↦ hH2_diff t ⟨ht.1, ht.2.trans (ht₂.2.trans ht₁.2)⟩)
    (fun t _ ↦ by convert (hasDerivAt_pow 4 t).const_mul (30 : ℝ) using 1; ring)
    hH2_0 (by simp)
  have hsub3 : Set.Icc 0 t₃ ⊆ Set.Icc 0 h :=
    Set.Icc_subset_Icc_right (ht₃.2.le.trans (ht₂.2.le.trans ht₁.2.le))
  obtain ⟨t₄, ht₄, hmvt4⟩ := cauchy_mvt_zero (G := fun t ↦ 120 * t ^ 3) (G' := fun t ↦ 360 * t ^ 2)
    ht₃.1 (hH3_cont.mono hsub3) (continuousOn_const.mul (continuousOn_id.pow 3))
    (fun t ht ↦ hH3_diff t ⟨ht.1, ht.2.trans (ht₃.2.trans (ht₂.2.trans ht₁.2))⟩)
    (fun t _ ↦ by convert (hasDerivAt_pow 3 t).const_mul (120 : ℝ) using 1; ring)
    hH3_0 (by simp)
  have hsub4 : Set.Icc 0 t₄ ⊆ Set.Icc 0 h :=
    Set.Icc_subset_Icc_right (ht₄.2.le.trans (ht₃.2.le.trans (ht₂.2.le.trans ht₁.2.le)))
  obtain ⟨t₅, ht₅, hmvt5⟩ := exists_hasDerivAt_eq_slope (iteratedDeriv 5 ψ) (iteratedDeriv 6 ψ)
    ht₄.1 ((continuousOn_iteratedDeriv_of_contDiffAt (k := 5) (n := 6) (by omega) hψ_at).mono
      hsub4)
    (fun t ht ↦ hasDerivAt_iteratedDeriv_of_contDiffAt (k := 5) (n := 6) (by omega) hψ_at t
      ⟨ht.1, ht.2.trans (ht₄.2.trans (ht₃.2.trans (ht₂.2.trans ht₁.2)))⟩)
  rw [hψ5_0, sub_zero, sub_zero] at hmvt5
  have ht₅_pos : 0 < t₅ := ht₅.1
  have ht₅_lt : t₅ < h := ht₅.2.trans (ht₄.2.trans (ht₃.2.trans (ht₂.2.trans ht₁.2)))
  have hψ5_t₄ : iteratedDeriv 5 ψ t₄ = iteratedDeriv 6 ψ t₅ * t₄ :=
    ((eq_div_iff ht₄.1.ne').mp hmvt5).symm
  have hH_eq : H h = -(iteratedDeriv 6 ψ t₅ / 360) * h ^ 6 := by
    have hH4_val : H4 t₄ = -t₄ ^ 2 * iteratedDeriv 6 ψ t₅ := by
      dsimp [H4]
      rw [hψ5_t₄]
      ring
    rw [hH4_val] at hmvt4
    have h1 : H h * (6 * t₁ ^ 5) = h ^ 6 * H1 t₁ := hmvt1
    have h2 : H1 t₁ * (30 * t₂ ^ 4) = 6 * t₁ ^ 5 * H2 t₂ := hmvt2
    have h3 : H2 t₂ * (120 * t₃ ^ 3) = 30 * t₂ ^ 4 * H3 t₃ := hmvt3
    have h4 : H3 t₃ * (360 * t₄ ^ 2) = 120 * t₃ ^ 3 * (-t₄ ^ 2 * iteratedDeriv 6 ψ t₅) := hmvt4
    have hH3_val : H3 t₃ = -(1 / 3 : ℝ) * t₃ ^ 3 * iteratedDeriv 6 ψ t₅ := by
      have h360 : (360 : ℝ) * t₄ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 ht₄.1.ne')
      apply mul_right_cancel₀ h360
      linarith
    rw [hH3_val] at h3
    have hH2_val : H2 t₂ = -(1 / 12 : ℝ) * t₂ ^ 4 * iteratedDeriv 6 ψ t₅ := by
      have h120 : (120 : ℝ) * t₃ ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 ht₃.1.ne')
      apply mul_right_cancel₀ h120
      linarith
    rw [hH2_val] at h2
    have hH1_val : H1 t₁ = -(1 / 60 : ℝ) * t₁ ^ 5 * iteratedDeriv 6 ψ t₅ := by
      have h30 : (30 : ℝ) * t₂ ^ 4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 ht₂.1.ne')
      apply mul_right_cancel₀ h30
      linarith
    rw [hH1_val] at h1
    have h6 : (6 : ℝ) * t₁ ^ 5 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 5 ht₁.1.ne')
    apply mul_right_cancel₀ h6
    linarith
  have hdiff_eq :
      compactSecondDeriv h u (deriv u) x - iteratedDeriv 2 u x = H h / h ^ 2 := by
    have hψ1_h := hψ1 h ⟨hh.le, le_rfl⟩
    have hHh : H h = 4 * ψ h - h * iteratedDeriv 1 ψ h - iteratedDeriv 2 ψ 0 * h ^ 2 := rfl
    rw [compactSecondDeriv_apply, hHh, hψ2_0, hψ1_h]
    dsimp [ψ]
    field_simp [hh.ne']
    ring
  have hψ6_bound : |iteratedDeriv 6 ψ t₅| ≤ M₆ := by
    have hp6 : ContDiffAt ℝ 6 u (x + t₅) := hu_at (x + t₅) ⟨by linarith, by linarith⟩
    have hm6 : ContDiffAt ℝ 6 u (x - t₅) := hu_at (x - t₅) ⟨by linarith, by linarith⟩
    rw [hψ_deriv_pos 6 (by omega), iteratedDeriv_even_symm hp6 hm6]
    have hp_b : |iteratedDeriv 6 u (x + t₅)| ≤ M₆ :=
      hM (x + t₅) ⟨by linarith, by linarith⟩
    have hm_b : |iteratedDeriv 6 u (x - t₅)| ≤ M₆ :=
      hM (x - t₅) ⟨by linarith, by linarith⟩
    calc |(iteratedDeriv 6 u (x + t₅) + (-1 : ℝ) ^ 6 * iteratedDeriv 6 u (x - t₅)) / 2|
        ≤ (|iteratedDeriv 6 u (x + t₅)| + |(-1 : ℝ) ^ 6 * iteratedDeriv 6 u (x - t₅)|) / 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
      _ = (|iteratedDeriv 6 u (x + t₅)| + |iteratedDeriv 6 u (x - t₅)|) / 2 := by
          simp
      _ ≤ (M₆ + M₆) / 2 := by gcongr
      _ = M₆ := by ring
  have hdivh2 : -(iteratedDeriv 6 ψ t₅ / 360) * h ^ 6 / h ^ 2 =
      -(iteratedDeriv 6 ψ t₅ / 360) * h ^ 4 := by
    field_simp [hh.ne']
  rw [hdiff_eq, hH_eq, hdivh2,
    abs_mul, abs_neg, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 360), abs_of_pos hh]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hψ6_bound (by norm_num)) (by positivity)

/-- Local Peano-Cauchy `O(h^4)` error bound for
`compactSecondDeriv h u (deriv u) x - iteratedDeriv 2 u x` on an open set `U` containing
`[x - |h|, x + |h|]`. -/
theorem abs_compactSecondDeriv_sub_iteratedDeriv2_le_of_isOpen {u : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) {x h M₆ : ℝ} (hh : h ≠ 0)
    (hsub : Set.Icc (x - |h|) (x + |h|) ⊆ U) (hu : ContDiffOn ℝ 6 u U)
    (hM : ∀ t ∈ Set.Icc (x - |h|) (x + |h|), |iteratedDeriv 6 u t| ≤ M₆) :
    |compactSecondDeriv h u (deriv u) x - iteratedDeriv 2 u x| ≤ (M₆ / 360) * h ^ 4 := by
  rcases lt_trichotomy h 0 with hneg | rfl | hpos
  · have habs : |h| = -h := abs_of_neg hneg
    rw [← compactSecondDeriv_neg_step, ← habs, pow_four_eq_abs_pow_four h]
    exact abs_compactSecondDeriv_sub_iteratedDeriv2_le_of_pos hU (abs_pos.mpr hh) hsub hu hM
  · exact (hh rfl).elim
  · have habs : |h| = h := abs_of_pos hpos
    rw [habs] at hsub hM
    exact abs_compactSecondDeriv_sub_iteratedDeriv2_le_of_pos hU hpos hsub hu hM

/-- Global Peano-Cauchy `O(h^4)` error bound for
`compactSecondDeriv h u (deriv u) x - iteratedDeriv 2 u x` for `ContDiff ℝ 6 u`. -/
theorem abs_compactSecondDeriv_sub_iteratedDeriv2_le {u : ℝ → ℝ}
    (hu : ContDiff ℝ 6 u) {x h M₆ : ℝ} (hh : h ≠ 0)
    (hM : ∀ t ∈ Set.Icc (x - |h|) (x + |h|), |iteratedDeriv 6 u t| ≤ M₆) :
    |compactSecondDeriv h u (deriv u) x - iteratedDeriv 2 u x| ≤ (M₆ / 360) * h ^ 4 :=
  abs_compactSecondDeriv_sub_iteratedDeriv2_le_of_isOpen isOpen_univ hh
    (Set.subset_univ _) hu.contDiffOn hM

private noncomputable def sliceDerivX (u : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun ξ η ↦ deriv (fun s ↦ u s η) ξ

private noncomputable def sliceDerivY (u : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun ξ η ↦ deriv (fun t ↦ u ξ t) η

private lemma contDiffAt_sliceDerivX {n : ℕ} {u : ℝ → ℝ → ℝ} {x y : ℝ}
    (hu : ContDiffAt ℝ (n + 1 : ℕ) (Function.uncurry u) (x, y)) :
    ContDiffAt ℝ n (Function.uncurry (sliceDerivX u)) (x, y) := by
  let F : ℝ × ℝ → ℝ := Function.uncurry u
  have hnear : ∀ᶠ p in 𝓝 (x, y), DifferentiableAt ℝ F p :=
    ((hu.of_le (by exact_mod_cast Nat.le_add_left 1 n)).eventually (by simp)).mono
      fun _ hz ↦ hz.differentiableAt one_ne_zero
  have heq : Function.uncurry (sliceDerivX u) =ᶠ[𝓝 (x, y)] fun p ↦ fderiv ℝ F p (1, 0) := by
    filter_upwards [hnear] with p hp
    have hline : HasDerivAt (fun s ↦ F (s, p.2)) (fderiv ℝ F p (1, 0)) p.1 := by
      have harg : HasDerivAt (fun s ↦ (s, p.2)) (1, 0) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact hp.hasFDerivAt.comp_hasDerivAt p.1 harg
    exact hline.deriv
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  exact (hu.fderiv_right le_rfl).clm_apply contDiffAt_const

private lemma contDiffAt_sliceDerivY {n : ℕ} {u : ℝ → ℝ → ℝ} {x y : ℝ}
    (hu : ContDiffAt ℝ (n + 1 : ℕ) (Function.uncurry u) (x, y)) :
    ContDiffAt ℝ n (Function.uncurry (sliceDerivY u)) (x, y) := by
  let F : ℝ × ℝ → ℝ := Function.uncurry u
  have hnear : ∀ᶠ p in 𝓝 (x, y), DifferentiableAt ℝ F p :=
    ((hu.of_le (by exact_mod_cast Nat.le_add_left 1 n)).eventually (by simp)).mono
      fun _ hz ↦ hz.differentiableAt one_ne_zero
  have heq : Function.uncurry (sliceDerivY u) =ᶠ[𝓝 (x, y)] fun p ↦ fderiv ℝ F p (0, 1) := by
    filter_upwards [hnear] with p hp
    have hline : HasDerivAt (fun t ↦ F (p.1, t)) (fderiv ℝ F p (0, 1)) p.2 := by
      have harg : HasDerivAt (fun t ↦ (p.1, t)) (0, 1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact hp.hasFDerivAt.comp_hasDerivAt p.2 harg
    exact hline.deriv
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  exact (hu.fderiv_right le_rfl).clm_apply contDiffAt_const

private lemma contDiffAt_iterate_sliceDerivX (k n : ℕ) {u : ℝ → ℝ → ℝ} {x y : ℝ}
    (hu : ContDiffAt ℝ (n + k : ℕ) (Function.uncurry u) (x, y)) :
    ContDiffAt ℝ n (Function.uncurry (sliceDerivX^[k] u)) (x, y) := by
  induction k generalizing u with
  | zero => simpa using hu
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine ih (contDiffAt_sliceDerivX ?_)
    convert hu using 1

private lemma iteratedDeriv_eq_iterate_sliceDerivX (k : ℕ) (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    iteratedDeriv k (fun s ↦ u s y) x = (sliceDerivX^[k] u) x y := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    exact ih (sliceDerivX u)

private lemma iteratedDeriv_eq_iterate_sliceDerivY (k : ℕ) (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    iteratedDeriv k (fun t ↦ u x t) y = (sliceDerivY^[k] u) x y := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    exact ih (sliceDerivY u)

private lemma iterate_sliceDerivX_sliceDerivY_comm (k : ℕ) {u : ℝ → ℝ → ℝ} {x y : ℝ}
    (hu : ContDiffAt ℝ (k + 1 : ℕ) (Function.uncurry u) (x, y)) :
    (sliceDerivX^[k] (sliceDerivY u)) x y = sliceDerivY (sliceDerivX^[k] u) x y := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, y),
        ContDiffAt ℝ (k + 1 + 1 : ℕ) (Function.uncurry u) p :=
      hu.eventually (by simp)
    have hline : ∀ᶠ ξ in 𝓝 x,
        sliceDerivX (sliceDerivY u) ξ y = sliceDerivY (sliceDerivX u) ξ y := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hnear]
        with ξ hξ
      have h2 : ContDiffAt ℝ (minSmoothness ℝ 2) (Function.uncurry u) (ξ, y) := by
        have hle : minSmoothness ℝ 2 ≤ ((k + 1 + 1 : ℕ) : WithTop ℕ∞) := by
          rw [minSmoothness_of_isRCLikeNormedField]
          exact_mod_cast (by omega : 2 ≤ k + 1 + 1)
        exact hξ.of_le hle
      have hcomm := deriv_deriv_comm (g := Function.uncurry u) (t := ξ) (x := y) h2
      simpa [sliceDerivX, sliceDerivY] using hcomm
    have heq_it : iteratedDeriv k (fun ξ ↦ sliceDerivX (sliceDerivY u) ξ y) x =
        iteratedDeriv k (fun ξ ↦ sliceDerivY (sliceDerivX u) ξ y) x :=
      Filter.EventuallyEq.iteratedDeriv_eq k hline
    rw [iteratedDeriv_eq_iterate_sliceDerivX, iteratedDeriv_eq_iterate_sliceDerivX] at heq_it
    rw [heq_it]
    exact ih (contDiffAt_sliceDerivX hu)

/-- Local `O(hx^2 * hy^2)` error bound for `compactMixedDeriv` on an open set `U` containing
`[x - |hx|, x + |hx|] × [y - |hy|, y + |hy|]`. -/
theorem abs_compactMixedDeriv_sub_mixedPartial_le_of_isOpen {u : ℝ → ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {x y hx hy M : ℝ}
    (hhx : hx ≠ 0) (hhy : hy ≠ 0)
    (hbox : Set.Icc (x - |hx|) (x + |hx|) ×ˢ Set.Icc (y - |hy|) (y + |hy|) ⊆ U)
    (hu : ContDiffOn ℝ 6 (Function.uncurry u) U)
    (hM : ∀ ξ ∈ Set.Icc (x - |hx|) (x + |hx|), ∀ η ∈ Set.Icc (y - |hy|) (y + |hy|),
      |iteratedDeriv 3 (fun t ↦ iteratedDeriv 3 (fun s ↦ u s t) ξ) η| ≤ M) :
    |compactMixedDeriv hx hy u (fun s t ↦ deriv (fun ξ ↦ u ξ t) s)
        (fun s t ↦ deriv (fun η ↦ u s η) t) x y -
      deriv (fun ξ ↦ deriv (fun η ↦ u ξ η) y) x| ≤ (M / 36) * hx ^ 2 * hy ^ 2 := by
  have hx_mem : x ∈ Set.Icc (x - |hx|) (x + |hx|) :=
    ⟨by linarith [abs_nonneg hx], by linarith [abs_nonneg hx]⟩
  have hy_mem : y ∈ Set.Icc (y - |hy|) (y + |hy|) :=
    ⟨by linarith [abs_nonneg hy], by linarith [abs_nonneg hy]⟩
  have hyp_mem : y + hy ∈ Set.Icc (y - |hy|) (y + |hy|) :=
    ⟨by linarith [neg_abs_le hy], by linarith [le_abs_self hy]⟩
  have hym_mem : y - hy ∈ Set.Icc (y - |hy|) (y + |hy|) :=
    ⟨by linarith [le_abs_self hy], by linarith [neg_abs_le hy]⟩
  have hu_at : ∀ ξ ∈ Set.Icc (x - |hx|) (x + |hx|), ∀ η ∈ Set.Icc (y - |hy|) (y + |hy|),
      ContDiffAt ℝ 6 (Function.uncurry u) (ξ, η) := fun ξ hξ η hη ↦
    hu.contDiffAt (hU.mem_nhds (hbox ⟨hξ, hη⟩))
  let w : ℝ → ℝ := fun ξ ↦ centeredDiffY hy u ξ y - sliceDerivY u ξ y
  have hw_deriv : deriv w x =
      centeredDiffY hy (sliceDerivX u) x y - sliceDerivX (sliceDerivY u) x y := by
    have hdiff_p : DifferentiableAt ℝ (fun ξ ↦ u ξ (y + hy)) x := by
      have hcd := ((hu_at x hx_mem (y + hy) hyp_mem).of_le (m := 1) (by norm_num)).comp x
        (contDiff_id.prodMk contDiff_const).contDiffAt
      exact hcd.differentiableAt one_ne_zero
    have hdiff_m : DifferentiableAt ℝ (fun ξ ↦ u ξ (y - hy)) x := by
      have hcd := ((hu_at x hx_mem (y - hy) hym_mem).of_le (m := 1) (by norm_num)).comp x
        (contDiff_id.prodMk contDiff_const).contDiffAt
      exact hcd.differentiableAt one_ne_zero
    have hdiff_y : DifferentiableAt ℝ (fun ξ ↦ sliceDerivY u ξ y) x := by
      have hcd := ((contDiffAt_sliceDerivY (n := 5) (hu_at x hx_mem y hy_mem)).of_le
        (m := 1) (by norm_num)).comp x (contDiff_id.prodMk contDiff_const).contDiffAt
      exact hcd.differentiableAt one_ne_zero
    have h1 : HasDerivAt (fun ξ ↦ (u ξ (y + hy) - u ξ (y - hy)) / (2 * hy))
        ((sliceDerivX u x (y + hy) - sliceDerivX u x (y - hy)) / (2 * hy)) x :=
      (hdiff_p.hasDerivAt.sub hdiff_m.hasDerivAt).div_const (2 * hy)
    exact (h1.sub hdiff_y.hasDerivAt).deriv
  have hmain_eq :
      compactMixedDeriv hx hy u (fun s t ↦ deriv (fun ξ ↦ u ξ t) s)
          (fun s t ↦ deriv (fun η ↦ u s η) t) x y -
        deriv (fun ξ ↦ deriv (fun η ↦ u ξ η) y) x =
      -(centeredDiff1D hx w x - deriv w x) := by
    change compactMixedDeriv hx hy u (sliceDerivX u) (sliceDerivY u) x y -
      sliceDerivX (sliceDerivY u) x y = -(centeredDiff1D hx w x - deriv w x)
    rw [hw_deriv]
    simp only [compactMixedDeriv_apply, centeredDiff1D_apply, centeredDiffY_apply, w]
    ring
  have hw_cd : ContDiffOn ℝ 3 w (Set.Icc (x - |hx|) (x + |hx|)) := by
    intro ξ hξ
    have hcd_p : ContDiffAt ℝ 3 (fun s ↦ u s (y + hy)) ξ :=
      ((hu_at ξ hξ (y + hy) hyp_mem).of_le (m := 3) (by norm_num)).comp ξ
        (contDiff_id.prodMk contDiff_const).contDiffAt
    have hcd_m : ContDiffAt ℝ 3 (fun s ↦ u s (y - hy)) ξ :=
      ((hu_at ξ hξ (y - hy) hym_mem).of_le (m := 3) (by norm_num)).comp ξ
        (contDiff_id.prodMk contDiff_const).contDiffAt
    have hcd_y : ContDiffAt ℝ 3 (fun s ↦ sliceDerivY u s y) ξ :=
      ((contDiffAt_sliceDerivY (n := 5) (hu_at ξ hξ y hy_mem)).of_le
        (m := 3) (by norm_num)).comp ξ (contDiff_id.prodMk contDiff_const).contDiffAt
    exact (((hcd_p.sub hcd_m).div_const (2 * hy)).sub hcd_y).contDiffWithinAt
  have hw_bound : ∀ ξ ∈ Set.Icc (x - |hx|) (x + |hx|),
      |iteratedDeriv 3 w ξ| ≤ (M / 6) * hy ^ 2 := by
    intro ξ hξ
    have hcd_p : ContDiffAt ℝ 3 (fun s ↦ u s (y + hy)) ξ :=
      ((hu_at ξ hξ (y + hy) hyp_mem).of_le (m := 3) (by norm_num)).comp ξ
        (contDiff_id.prodMk contDiff_const).contDiffAt
    have hcd_m : ContDiffAt ℝ 3 (fun s ↦ u s (y - hy)) ξ :=
      ((hu_at ξ hξ (y - hy) hym_mem).of_le (m := 3) (by norm_num)).comp ξ
        (contDiff_id.prodMk contDiff_const).contDiffAt
    have hcd_y : ContDiffAt ℝ 3 (fun s ↦ sliceDerivY u s y) ξ :=
      ((contDiffAt_sliceDerivY (n := 5) (hu_at ξ hξ y hy_mem)).of_le
        (m := 3) (by norm_num)).comp ξ (contDiff_id.prodMk contDiff_const).contDiffAt
    have hw3 : iteratedDeriv 3 w ξ =
        centeredDiff1D hy (fun η ↦ (sliceDerivX^[3] u) ξ η) y -
          deriv (fun η ↦ (sliceDerivX^[3] u) ξ η) y := by
      have hsub := iteratedDeriv_sub ((hcd_p.sub hcd_m).div_const (2 * hy)) hcd_y
      change iteratedDeriv 3 w ξ =
        iteratedDeriv 3 (fun s ↦ (u s (y + hy) - u s (y - hy)) / (2 * hy)) ξ -
          iteratedDeriv 3 (fun s ↦ sliceDerivY u s y) ξ at hsub
      rw [hsub, iteratedDeriv_div_const, iteratedDeriv_fun_sub hcd_p hcd_m,
        iteratedDeriv_eq_iterate_sliceDerivX, iteratedDeriv_eq_iterate_sliceDerivX,
        iteratedDeriv_eq_iterate_sliceDerivX,
        iterate_sliceDerivX_sliceDerivY_comm 3
          ((hu_at ξ hξ y hy_mem).of_le (m := (4 : ℕ)) (by norm_num))]
      rfl
    rw [hw3]
    have hslice_cd : ContDiffOn ℝ 3 (fun η ↦ (sliceDerivX^[3] u) ξ η)
        (Set.Icc (y - |hy|) (y + |hy|)) := fun η hη ↦
      ((contDiffAt_iterate_sliceDerivX 3 3 (hu_at ξ hξ η hη)).comp η
        (contDiff_const.prodMk contDiff_id).contDiffAt).contDiffWithinAt
    have hslice_bound : ∀ η ∈ Set.Icc (y - |hy|) (y + |hy|),
        |iteratedDeriv 3 (fun t ↦ (sliceDerivX^[3] u) ξ t) η| ≤ M := fun η hη ↦ by
      rw [iteratedDeriv_eq_iterate_sliceDerivY]
      have h33 : (sliceDerivY^[3] (sliceDerivX^[3] u)) ξ η =
          iteratedDeriv 3 (fun t ↦ iteratedDeriv 3 (fun s ↦ u s t) ξ) η := by
        rw [← iteratedDeriv_eq_iterate_sliceDerivY]
        refine Filter.EventuallyEq.iteratedDeriv_eq 3 ?_
        filter_upwards with t
        rw [iteratedDeriv_eq_iterate_sliceDerivX]
      rw [h33]
      exact hM ξ hξ η hη
    exact abs_centeredDiff1D_sub_deriv_le hhy hslice_cd hslice_bound
  rw [hmain_eq, abs_neg]
  calc |centeredDiff1D hx w x - deriv w x|
      ≤ (((M / 6) * hy ^ 2) / 6) * hx ^ 2 :=
        abs_centeredDiff1D_sub_deriv_le hhx hw_cd hw_bound
    _ = (M / 36) * hx ^ 2 * hy ^ 2 := by ring

/-- Quantitative `O(hx^2 * hy^2)` error bound for `compactMixedDeriv` on globally `C^6` bivariate
functions. -/
theorem abs_compactMixedDeriv_sub_mixedPartial_le {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 6 (Function.uncurry u)) {x y hx hy M : ℝ}
    (hhx : hx ≠ 0) (hhy : hy ≠ 0)
    (hM : ∀ ξ ∈ Set.Icc (x - |hx|) (x + |hx|), ∀ η ∈ Set.Icc (y - |hy|) (y + |hy|),
      |iteratedDeriv 3 (fun t ↦ iteratedDeriv 3 (fun s ↦ u s t) ξ) η| ≤ M) :
    |compactMixedDeriv hx hy u (fun s t ↦ deriv (fun ξ ↦ u ξ t) s)
        (fun s t ↦ deriv (fun η ↦ u s η) t) x y -
      deriv (fun ξ ↦ deriv (fun η ↦ u ξ η) y) x| ≤ (M / 36) * hx ^ 2 * hy ^ 2 :=
  abs_compactMixedDeriv_sub_mixedPartial_le_of_isOpen isOpen_univ hhx hhy
    (Set.subset_univ _) hu.contDiffOn hM

private lemma taylor_shift_isBigO {u : ℝ → ℝ} {N : ℕ}
    (hu : ContDiff ℝ (N + 1) u) (x c : ℝ) :
    (fun h : ℝ ↦ u (x + c * h) - ∑ r ∈ Finset.range (N + 1),
      ((r.factorial : ℝ)⁻¹ * iteratedDeriv r u x) * (c * h) ^ r)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ (N + 1)) := by
  have htay_O : (fun y : ℝ ↦ u y - taylorWithinEval u N univ x y) =O[𝓝 x]
      (fun y : ℝ ↦ (y - x) ^ (N + 1)) := by
    refine ((taylor_isLittleO_univ hu).isBigO.add ((Asymptotics.isBigO_refl _ _).const_mul_left
      (((N + 1).factorial : ℝ)⁻¹ * iteratedDeriv (N + 1) u x))).congr_left fun _ ↦ ?_
    rw [taylorWithinEval_succ, iteratedDerivWithin_univ, smul_eq_mul, Nat.factorial_succ]
    push_cast
    ring
  have htend : Tendsto (fun h : ℝ ↦ x + c * h) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun h : ℝ ↦ x + c * h) :=
      continuous_const.add (continuous_const.mul continuous_id)
    simpa using hc.tendsto 0
  have hpow : (fun h : ℝ ↦ (x + c * h - x) ^ (N + 1)) =O[𝓝 0] (fun h : ℝ ↦ h ^ (N + 1)) := by
    rw [show (fun h : ℝ ↦ (x + c * h - x) ^ (N + 1)) = fun h ↦ c ^ (N + 1) * h ^ (N + 1) by
      ext h; rw [add_sub_cancel_left, mul_pow]]
    exact (Asymptotics.isBigO_refl _ _).const_mul_left _
  refine ((htay_O.comp_tendsto htend).trans hpow).congr_left fun _ ↦ ?_
  simp only [Function.comp_apply, taylor_within_apply]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [iteratedDerivWithin_univ, add_sub_cancel_left, smul_eq_mul]
    ring

/-- Asymptotic `O(h^2)` consistency of `centeredDiff1D` via `oddAvgDiff_taylor_isBigO`. -/
theorem centeredDiff1D_sub_deriv_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 5 u) (x : ℝ) :
    (fun h : ℝ ↦ centeredDiff1D h u x - deriv u x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 2) := by
  have h1 : (fun h : ℝ ↦ oddAvgDiff h u x - iteratedDeriv 1 u x * h) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 3) := by
    have h5 := oddAvgDiff_taylor_isBigO hu x
    have h3 : (fun h : ℝ ↦ (1 / 6 : ℝ) * iteratedDeriv 3 u x * h ^ 3) =O[𝓝 0]
        (fun h : ℝ ↦ h ^ 3) :=
      (Asymptotics.isBigO_refl _ _).const_mul_left _
    refine ((h5.trans (Asymptotics.isLittleO_pow_pow (by omega : 3 < 5)).isBigO).add
      h3).congr_left fun _ ↦ ?_
    ring
  refine ((h1.mono nhdsWithin_le_nhds).mul
    (Asymptotics.isBigO_refl (fun h : ℝ ↦ h⁻¹) (𝓝[≠] 0))).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [centeredDiff1D_eq_oddAvgDiff_div, iteratedDeriv_one]
    field_simp [hh]
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [show h ^ 3 * h⁻¹ = h ^ 2 by field_simp [hh]]

/-- Asymptotic `O(h^4)` consistency of `padeCompactOp h (deriv u) x - centeredDiff1D h u x` for
`ContDiff ℝ 5 u`. -/
theorem padeCompactOp_sub_centeredDiff1D_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 5 u) (x : ℝ) :
    (fun h : ℝ ↦ padeCompactOp h (deriv u) x - centeredDiff1D h u x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 4) := by
  have hcont : ContinuousOn (fun t ↦ |iteratedDeriv 5 u t|) (Set.Icc (x - 1) (x + 1)) :=
    (continuous_abs.comp (hu.continuous_iteratedDeriv 5 (by norm_num))).continuousOn
  obtain ⟨M₅, hM₅⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine Asymptotics.IsBigO.of_bound (M₅ / 180) ?_
  have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
  filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with h hmem (hh : h ≠ 0)
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
  have hsub : Set.Icc (x - |h|) (x + |h|) ⊆ Set.Icc (x - 1) (x + 1) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hbound : ∀ t ∈ Set.Icc (x - |h|) (x + |h|), |iteratedDeriv 5 u t| ≤ M₅ := fun t ht ↦ by
    simpa only [Real.norm_eq_abs, abs_abs] using hM₅ t (hsub ht)
  have hle := abs_padeCompactOp_sub_centeredDiff1D_le hu hh hbound
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, ← pow_four_eq_abs_pow_four h]
  exact hle

/-- Asymptotic `O(h^4)` consistency of `compactSecondDeriv h u (deriv u) x - iteratedDeriv 2 u x`
for `ContDiff ℝ 6 u`. -/
theorem compactSecondDeriv_sub_iteratedDeriv2_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 6 u) (x : ℝ) :
    (fun h : ℝ ↦ compactSecondDeriv h u (deriv u) x - iteratedDeriv 2 u x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 4) := by
  have hcont : ContinuousOn (fun t ↦ |iteratedDeriv 6 u t|) (Set.Icc (x - 1) (x + 1)) :=
    (continuous_abs.comp (hu.continuous_iteratedDeriv 6 (by norm_num))).continuousOn
  obtain ⟨M₆, hM₆⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine Asymptotics.IsBigO.of_bound (M₆ / 360) ?_
  have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
  filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with h hmem (hh : h ≠ 0)
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
  have hsub : Set.Icc (x - |h|) (x + |h|) ⊆ Set.Icc (x - 1) (x + 1) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hbound : ∀ t ∈ Set.Icc (x - |h|) (x + |h|), |iteratedDeriv 6 u t| ≤ M₆ := fun t ht ↦ by
    simpa only [Real.norm_eq_abs, abs_abs] using hM₆ t (hsub ht)
  have hle := abs_compactSecondDeriv_sub_iteratedDeriv2_le hu hh hbound
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, ← pow_four_eq_abs_pow_four h]
  exact hle

/-- Asymptotic `O(h^3)` consistency of `oneSidedFirstDeriv3 h u x - deriv u x` for
`ContDiff ℝ 4 u`. -/
theorem oneSidedFirstDeriv3_sub_deriv_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 4 u) (x : ℝ) :
    (fun h : ℝ ↦ oneSidedFirstDeriv3 h u x - deriv u x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 3) := by
  have hu' : ContDiff ℝ (3 + 1) u := hu
  have hnum : (fun h : ℝ ↦
        (-11 * u x + 18 * u (x + h) - 9 * u (x + 2 * h) + 2 * u (x + 3 * h)) -
          6 * deriv u x * h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) := by
    have h0 := (taylor_shift_isBigO (N := 3) hu' x 0).const_mul_left (-11 : ℝ)
    have h1 := (taylor_shift_isBigO (N := 3) hu' x 1).const_mul_left (18 : ℝ)
    have h2 := (taylor_shift_isBigO (N := 3) hu' x 2).const_mul_left (-9 : ℝ)
    have h3 := (taylor_shift_isBigO (N := 3) hu' x 3).const_mul_left (2 : ℝ)
    refine (((h0.add h1).add h2).add h3).congr_left fun _ ↦ ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, iteratedDeriv_zero, iteratedDeriv_one]
    norm_num
    ring
  have hinv : (fun h : ℝ ↦ (6 * h)⁻¹) =O[𝓝[≠] 0] (fun h : ℝ ↦ h⁻¹) := by
    refine ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h⁻¹) (𝓝[≠] 0)).const_mul_left
      (1 / 6 : ℝ)).congr_left fun _ ↦ ?_
    ring
  refine ((hnum.mono nhdsWithin_le_nhds).mul hinv).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [oneSidedFirstDeriv3_apply]
    field_simp [hh]
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [show h ^ 4 * h⁻¹ = h ^ 3 by field_simp [hh]]

/-- Asymptotic `O(h^3)` consistency of `oneSidedSecondDeriv3 h u x - iteratedDeriv 2 u x` for
`ContDiff ℝ 5 u`. -/
theorem oneSidedSecondDeriv3_sub_iteratedDeriv2_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 5 u)
    (x : ℝ) :
    (fun h : ℝ ↦ oneSidedSecondDeriv3 h u x - iteratedDeriv 2 u x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 3) := by
  have hu' : ContDiff ℝ (4 + 1) u := hu
  have hnum : (fun h : ℝ ↦
        (35 * u x - 104 * u (x + h) + 114 * u (x + 2 * h) - 56 * u (x + 3 * h) +
          11 * u (x + 4 * h)) - 12 * iteratedDeriv 2 u x * h ^ 2) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 5) := by
    have h0 := (taylor_shift_isBigO (N := 4) hu' x 0).const_mul_left (35 : ℝ)
    have h1 := (taylor_shift_isBigO (N := 4) hu' x 1).const_mul_left (-104 : ℝ)
    have h2 := (taylor_shift_isBigO (N := 4) hu' x 2).const_mul_left (114 : ℝ)
    have h3 := (taylor_shift_isBigO (N := 4) hu' x 3).const_mul_left (-56 : ℝ)
    have h4 := (taylor_shift_isBigO (N := 4) hu' x 4).const_mul_left (11 : ℝ)
    refine ((((h0.add h1).add h2).add h3).add h4).congr_left fun _ ↦ ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, iteratedDeriv_zero, iteratedDeriv_one]
    norm_num
    ring
  have hinv : (fun h : ℝ ↦ (12 * h ^ 2)⁻¹) =O[𝓝[≠] 0] (fun h : ℝ ↦ (h ^ 2)⁻¹) := by
    refine ((Asymptotics.isBigO_refl (fun h : ℝ ↦ (h ^ 2)⁻¹) (𝓝[≠] 0)).const_mul_left
      (1 / 12 : ℝ)).congr_left fun _ ↦ ?_
    ring
  refine ((hnum.mono nhdsWithin_le_nhds).mul hinv).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [oneSidedSecondDeriv3_apply]
    field_simp [hh]
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [show h ^ 5 * (h ^ 2)⁻¹ = h ^ 3 by field_simp [hh]]

end TaylorBounds

end NumericalAnalysis
