/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Approximation.KolmogorovLandau.EulerSpline

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Kolmogorov's Sharp Derivative Inequality and Sharpness

This module proves Kolmogorov's 1939 sharp derivative interpolation inequality on `ℝ` and on
arbitrary real normed vector spaces `E`, together with sharpness for the Landau–Hadamard case
`k = 1`, `n = 2`, all proved under standard Lean axioms.

## Main results

* `PaperLib.Real.abs_iteratedDeriv_pow_le_kolmogorov`: Kolmogorov's sharp derivative inequality
  for `C^n` real-valued functions `f : ℝ → ℝ`:
  `|iteratedDeriv k f t| ^ n ≤ PaperLib.Real.kolmogorovConst k n * Mₙ ^ k * M₀ ^ (n - k)`.
* `PaperLib.Real.norm_iteratedDeriv_pow_le_kolmogorov`: extension via Hahn–Banach duality to any
  real normed vector space `E`.
* `PaperLib.Real.exists_contDiff_sharpness_kolmogorov_one_two`: sharpness of
  `PaperLib.Real.kolmogorovConst 1 2 = 2` within `C^∞(ℝ)` (in particular `ContDiff ℝ 2`).

## References

* N. P. Korneichuk, *Exact Constants in Approximation Theory*, Cambridge University Press, 1991,
  doi:10.1017/cbo9781107325791.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer-Verlag, Berlin, 1993,
  doi:10.1007/978-3-662-02888-9.
* D. S. Mitrinović, J. E. Pečarić, and A. M. Fink, *Inequalities Involving Functions and Their
  Integrals and Derivatives*, Kluwer Academic Publishers, Dordrecht, 1991,
  doi:10.1007/978-94-011-3562-7.
* A. S. Cavaretta, *An Elementary Proof of Kolmogorov's Theorem*, The American Mathematical
  Monthly (1974), doi:10.1080/00029890.1974.11993590.
* I. J. Schoenberg, *The Elementary Cases of Landau's Problem of Inequalities Between
  Derivatives*, The American Mathematical Monthly (1973), doi:10.1080/00029890.1973.11993247.
* S. B. Stechkin, *Inequalities between the upper bounds of the derivatives of an arbitrary
  function on the half-line*, Mathematical Notes of the Academy of Sciences of the USSR (1967),
  doi:10.1007/bf01093072.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Interval Nat

namespace PaperLib.Real

open scoped _root_.Real

private lemma iteratedDeriv_add_apply (i j : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) :
    iteratedDeriv i (iteratedDeriv j f) = iteratedDeriv (i + j) f := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
    iteratedDeriv_eq_iterate]

private lemma contDiff_iteratedDeriv {n j : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ n f)
    (hj : j ≤ n) : ContDiff ℝ ((n - j : ℕ)) (iteratedDeriv j f) := by
  rw [show ((n - j : ℕ) : WithTop ℕ∞) = ((n - j : ℕ) : ℕ∞) from rfl, contDiff_iff_iteratedDeriv]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hi' : i ≤ n - j := Nat.cast_le.mp hi; rw [iteratedDeriv_add_apply]
    exact hf.continuous_iteratedDeriv (i + j) (by exact_mod_cast (by omega : i + j ≤ n))
  · have hi' : i < n - j := Nat.cast_lt.mp hi; rw [iteratedDeriv_add_apply]
    exact hf.differentiable_iteratedDeriv (i + j) (by exact_mod_cast (by omega : i + j < n))

private lemma bounded_iteratedDeriv_of_bounded {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f)
    {M₀ Mₙ : ℝ} (hM₀ : ∀ t : ℝ, |f t| ≤ M₀) (hMₙ : ∀ t : ℝ, |iteratedDeriv n f t| ≤ Mₙ)
    {k : ℕ} (hk : k ≤ n) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |iteratedDeriv k f t| ≤ B := by
  rcases eq_or_ne k 0 with rfl | _hk0; · exact ⟨M₀, (abs_nonneg _).trans (hM₀ 0), hM₀⟩
  rcases eq_or_ne k n with rfl | hkn; · exact ⟨Mₙ, (abs_nonneg _).trans (hMₙ 0), hMₙ⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let V : Matrix (Fin n) (Fin n) ℝ := Matrix.vandermonde fun j : Fin n ↦ (j : ℝ)
  have hinv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr fun _ _ h ↦ Fin.ext (by exact_mod_cast h)))
  let k' : Fin n := ⟨k, lt_of_le_of_ne hk hkn⟩
  let B : ℝ := (k ! : ℝ) * ∑ j : Fin n, |V⁻¹ k' j| * (M₀ + Mₙ * (j : ℝ) ^ n / (m ! : ℝ))
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ 0)
  have hMₙ_nn : 0 ≤ Mₙ := (abs_nonneg _).trans (hMₙ 0)
  refine ⟨B, mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _)
    (add_nonneg hM₀_nn (by positivity))), fun t ↦ ?_⟩
  let v : Fin n → ℝ := fun r ↦ iteratedDeriv r f t / (r ! : ℝ)
  have htn : t ≤ t + (n : ℝ) := by linarith [show (0 : ℝ) ≤ n by positivity]
  have htn_lt : t < t + (n : ℝ) := by
    linarith [show (0 : ℝ) < n by exact_mod_cast (by omega : 0 < n)]
  have hVv : ∀ j : Fin n, |Matrix.mulVec V v j| ≤ M₀ + Mₙ * (j : ℝ) ^ n / (m ! : ℝ) := fun j ↦ by
    have hrem := taylor_mean_remainder_bound (f := f) (a := t) (b := t + n) (C := Mₙ)
      (x := t + (j : ℝ)) (n := m) (hm ▸ hf).contDiffOn
      ⟨by linarith [show (0 : ℝ) ≤ j by positivity],
       by linarith [show (j : ℝ) ≤ n by exact_mod_cast j.isLt.le]⟩ fun y hy ↦ by
        rw [_root_.Real.norm_eq_abs, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc htn_lt)
          (hm ▸ hf).contDiffAt hy, show m + 1 = n by omega]
        exact hMₙ y
    have htay : taylorWithinEval f m (Set.Icc t (t + (n : ℝ))) t (t + (j : ℝ)) =
        Matrix.mulVec V v j := by
      rw [taylor_within_apply, show m + 1 = n by omega]
      simp only [add_sub_cancel_left, smul_eq_mul, Matrix.mulVec, dotProduct, V,
        Matrix.vandermonde_apply, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc htn_lt)
        ((hf.of_le (by exact_mod_cast r.isLt.le)).contDiffAt) (left_mem_Icc.mpr htn)]
      simp only [v]; ring
    rw [htay, _root_.Real.norm_eq_abs, add_sub_cancel_left, show m + 1 = n by omega] at hrem
    calc |Matrix.mulVec V v j| = |f (t + (j : ℝ)) - (f (t + (j : ℝ)) - Matrix.mulVec V v j)| := by
          ring_nf
      _ ≤ |f (t + (j : ℝ))| + |f (t + (j : ℝ)) - Matrix.mulVec V v j| := abs_sub _ _
      _ ≤ M₀ + Mₙ * (j : ℝ) ^ n / (m ! : ℝ) := add_le_add (hM₀ _) hrem
  have hv_eq : v = Matrix.mulVec V⁻¹ (Matrix.mulVec V v) := by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hvk : |v k'| ≤ ∑ j : Fin n, |V⁻¹ k' j| * (M₀ + Mₙ * (j : ℝ) ^ n / (m ! : ℝ)) := by
    rw [hv_eq, Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hVv j) (abs_nonneg _)
  have hfact : 0 < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  calc |iteratedDeriv k f t| = (k ! : ℝ) * |v k'| := by
        simp only [v, k', abs_div, abs_of_pos hfact]; field_simp [hfact.ne']
    _ ≤ B := mul_le_mul_of_nonneg_left hvk hfact.le

private lemma rolle_circle_step {P : ℝ} {m : ℕ} (hm : 1 ≤ m) {F F' : ℝ → ℝ}
    (hper : Function.Periodic F P) (hd : ∀ x : ℝ, HasDerivAt F (F' x) x) {z : Fin m → ℝ}
    (hz : StrictMono z) (hspan : z ⟨m - 1, by omega⟩ < z ⟨0, hm⟩ + P)
    (hz0 : ∀ i : Fin m, F (z i) = 0) :
    ∃ w : Fin m → ℝ, StrictMono w ∧ w ⟨m - 1, by omega⟩ < w ⟨0, hm⟩ + P ∧
      ∀ i : Fin m, F' (w i) = 0 := by
  let u : Fin (m + 1) → ℝ := fun i ↦ if hi : i.val < m then z ⟨i.val, hi⟩ else z ⟨0, hm⟩ + P
  have hu_lt : ∀ i : Fin m, u i.castSucc < u i.succ := fun i ↦ by
    simp only [u, Fin.val_castSucc, Fin.val_succ, i.isLt, ↓reduceDIte]
    split_ifs
    · exact hz (by simp [Fin.lt_def])
    · exact (hz.monotone (by simp [Fin.le_def]; omega)).trans_lt hspan
  have hrol : ∀ i : Fin m, ∃ c ∈ Set.Ioo (u i.castSucc) (u i.succ), F' c = 0 := fun i ↦ by
    have hFeq : F (u i.castSucc) = F (u i.succ) := by
      simp only [u, Fin.val_castSucc, Fin.val_succ, i.isLt, ↓reduceDIte]
      split_ifs <;> simp only [hz0, hper (z ⟨0, hm⟩)]
    obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero (hu_lt i)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) hFeq
    exact ⟨c, hc, (hd c).deriv ▸ hdc⟩
  choose w hw_mem hw0 using hrol
  have hu_mono : Monotone u := Fin.monotone_iff_le_succ.mpr fun i ↦ (hu_lt i).le
  refine ⟨w, fun i j hij ↦ (hw_mem i).2.trans_le
    ((hu_mono (by simpa [Fin.le_def] using hij)).trans_lt (hw_mem j).1 |>.le), ?_, hw0⟩
  have hlast : u ⟨m, Nat.lt_succ_self m⟩ = z ⟨0, hm⟩ + P := by simp [u]
  have h0 : u (⟨0, hm⟩ : Fin m).castSucc = z ⟨0, hm⟩ := by
    have hlt0 : (⟨0, hm⟩ : Fin m).castSucc.val < m := hm
    change (if hi : (⟨0, hm⟩ : Fin m).castSucc.val < m then z ⟨_, hi⟩ else _) = z ⟨0, hm⟩
    rw [dite_eq_left hlt0]; rfl
  have hltm : w ⟨m - 1, by omega⟩ < u ⟨m, Nat.lt_succ_self m⟩ := by
    simpa only [show (⟨m - 1, by omega⟩ : Fin m).succ = ⟨m, Nat.lt_succ_self m⟩ from
      Fin.ext (by simp; omega)] using (hw_mem ⟨m - 1, by omega⟩).2
  linarith [hlast, h0, (hw_mem ⟨0, hm⟩).1, hltm]

private lemma rolle_circle_iter {P : ℝ} {m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    (F : ℕ → ℝ → ℝ) (hper : ∀ j < k, Function.Periodic (F j) P)
    (hd : ∀ j < k, ∀ x : ℝ, HasDerivAt (F j) (F (j + 1) x) x) {z : Fin m → ℝ}
    (hz : StrictMono z) (hspan : z ⟨m - 1, by omega⟩ < z ⟨0, hm⟩ + P)
    (hz0 : ∀ i : Fin m, F 0 (z i) = 0) :
    ∃ w : Fin m → ℝ, StrictMono w ∧ w ⟨m - 1, by omega⟩ < w ⟨0, hm⟩ + P ∧
      ∀ i : Fin m, F k (w i) = 0 := by
  induction k with
  | zero => exact ⟨z, hz, hspan, hz0⟩
  | succ k ih =>
    obtain ⟨w, hw, hwspan, hw0⟩ := ih (fun j hj ↦ hper j (hj.trans k.lt_succ_self))
      (fun j hj ↦ hd j (hj.trans k.lt_succ_self))
    exact rolle_circle_step hm (hper k k.lt_succ_self) (hd k k.lt_succ_self) hw hwspan hw0

private lemma periodic_eulerSpline_sub_deriv_pigeonhole {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N)
    {gShift : ℝ → ℝ} (hgS_cd : ContDiff ℝ n gShift)
    (hgS_per : Function.Periodic gShift (2 * (N : ℝ) * π))
    (hgn : ∀ t : ℝ, |iteratedDeriv n gShift t| < 1) {w : Fin (2 * N + 2) → ℝ}
    (hw_strict : StrictMono w)
    (hw_span : w ⟨2 * N + 1, by omega⟩ < w ⟨0, by omega⟩ + 2 * (N : ℝ) * π)
    (hw0 : ∀ i : Fin (2 * N + 2), eulerSpline 1 (w i) - iteratedDeriv (n - 1) gShift (w i) = 0) :
    False := by
  let P : ℝ := 2 * (N : ℝ) * π
  have hP : 0 < P := by positivity
  have hpi : 0 < π := _root_.Real.pi_pos
  let h1 : ℝ → ℝ := fun t ↦ eulerSpline 1 t - iteratedDeriv (n - 1) gShift t
  have hh1_per : Function.Periodic h1 P := fun t ↦ by
    have hp1 : eulerSpline 1 (t + P) = eulerSpline 1 t := by
      simpa [P, mul_assoc, mul_left_comm] using (eulerSpline_periodic 1).nat_mul N t
    have hp2 : iteratedDeriv (n - 1) gShift (t + P) = iteratedDeriv (n - 1) gShift t :=
      (hgS_per.iteratedDeriv (n - 1)) t
    simp only [h1, hp1, hp2]
  let y : Fin (2 * N + 2) → ℝ := fun i ↦ w i - P * ↑⌊w i / P⌋
  have hy_mem : ∀ i, y i ∈ Set.Ico 0 P := fun i ↦
    ⟨by linarith [(le_div_iff₀' hP).mp (Int.floor_le (w i / P))],
     by linarith [(div_lt_iff₀' hP).mp (Int.lt_floor_add_one (w i / P))]⟩
  have hy0 : ∀ i, h1 (y i) = 0 := fun i ↦ by
    simpa only [y, mul_comm P, ← hw0 i] using (hh1_per.sub_int_mul_eq (x := w i) ⌊w i / P⌋)
  have hy_inj : Function.Injective y := by
    have hlt_abs : ∀ {a b : Fin (2 * N + 2)}, a < b → y a = y b → False := fun {a b} hab heq ↦ by
      have hdiff : w b - w a = P * ↑(⌊w b / P⌋ - ⌊w a / P⌋) := by
        have : w a - P * ↑⌊w a / P⌋ = w b - P * ↑⌊w b / P⌋ := heq; push_cast; linarith
      have hpos : 0 < w b - w a := sub_pos.mpr (hw_strict hab)
      have hltP : w b - w a < P := by
        have h1' : w b ≤ w ⟨2 * N + 1, by omega⟩ := hw_strict.monotone (Fin.mk_le_mk.mpr (by omega))
        have h2' : w ⟨0, by omega⟩ ≤ w a := hw_strict.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
        linarith
      have hz1 : (0 : ℤ) < ⌊w b / P⌋ - ⌊w a / P⌋ := by
        exact_mod_cast (by nlinarith : (0 : ℝ) < ↑(⌊w b / P⌋ - ⌊w a / P⌋))
      have hz2 : ⌊w b / P⌋ - ⌊w a / P⌋ < 1 := by
        exact_mod_cast (by nlinarith : (↑(⌊w b / P⌋ - ⌊w a / P⌋) : ℝ) < 1)
      omega
    intro i₁ i₂ heq
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact False.elim (hlt_abs hlt heq)
    · rfl
    · exact False.elim (hlt_abs hgt heq.symm)
  have hj_lt : ∀ i, ⌊y i / π⌋.toNat < 2 * N := fun i ↦ by
    have hlt_P : y i < (2 * N : ℤ) * π := by
      simpa [P, mul_comm, mul_assoc] using (hy_mem i).2
    have h2' : ⌊y i / π⌋ < (2 * N : ℤ) := Int.floor_lt.mpr ((div_lt_iff₀ hpi).mpr hlt_P)
    omega
  let bucket : Fin (2 * N + 2) → Fin (2 * N) := fun i ↦ ⟨⌊y i / π⌋.toNat, hj_lt i⟩
  have hbucket_inj : Function.Injective bucket := fun i₁ i₂ hbeq ↦ by
    have hb_eq : ⌊y i₁ / π⌋.toNat = ⌊y i₂ / π⌋.toNat := congrArg Fin.val hbeq
    set j : ℕ := ⌊y i₁ / π⌋.toNat
    have hj_mem : ∀ i, ⌊y i / π⌋.toNat = j →
        y i ∈ Set.Icc ((j : ℝ) * π) (((j : ℝ) + 1) * π) := fun i hij ↦ by
      have hnn := Int.floor_nonneg.mpr (div_nonneg (hy_mem i).1 hpi.le)
      have hjz : ⌊y i / π⌋ = (j : ℤ) := by omega
      have h1' := (le_div_iff₀ hpi).mp (hjz ▸ Int.floor_le (y i / π))
      have h2' := (div_lt_iff₀ hpi).mp (hjz ▸ Int.lt_floor_add_one (y i / π))
      push_cast at h1' h2'; exact ⟨h1', h2'.le⟩
    have hcont_hm : Continuous h1 := (continuous_eulerSpline le_rfl).sub
      (hgS_cd.continuous_iteratedDeriv (n - 1) (by exact_mod_cast (by omega : n - 1 ≤ n)))
    have hd_hm : ∀ t ∈ Set.Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π),
        HasDerivAt h1 ((-1 : ℝ) ^ j - iteratedDeriv n gShift t) t := fun t ht ↦ by
      have h2' : HasDerivAt (iteratedDeriv (n - 1) gShift) (iteratedDeriv n gShift t) t := by
        rw [show n = (n - 1) + 1 by omega, iteratedDeriv_succ]
        exact (hgS_cd.differentiable_iteratedDeriv (n - 1)
          (by exact_mod_cast (by omega : n - 1 < n)) t).hasDerivAt
      exact (hasDerivAt_eulerSpline_one_Ioo j ht).sub h2'
    refine hy_inj ?_
    rcases Nat.even_or_odd j with hj | hj
    · exact (strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont_hm.continuousOn fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hd_hm t ht).deriv, hj.neg_one_pow]
        linarith [(abs_lt.mp (hgn t)).2]).injOn
        (hj_mem i₁ rfl) (hj_mem i₂ hb_eq.symm) ((hy0 i₁).trans (hy0 i₂).symm)
    · exact (strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont_hm.continuousOn fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hd_hm t ht).deriv, hj.neg_one_pow]
        linarith [(abs_lt.mp (hgn t)).1]).injOn
        (hj_mem i₁ rfl) (hj_mem i₂ hb_eq.symm) ((hy0 i₁).trans (hy0 i₂).symm)
  have hcard := Fintype.card_le_of_injective bucket hbucket_inj
  simp only [Fintype.card_fin] at hcard; omega

private lemma periodic_deriv_le_favard_upper {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) {g : ℝ → ℝ}
    (hg_cd : ContDiff ℝ n g) (hg_per : Function.Periodic g (2 * (N : ℝ) * π))
    (hg0 : ∀ x : ℝ, |g x| < favardConst n) (hgn : ∀ x : ℝ, |iteratedDeriv n g x| < 1)
    (x₀ : ℝ) : deriv g x₀ ≤ favardConst (n - 1) := by
  by_contra hlt; push Not at hlt
  obtain ⟨a, ha⟩ := exists_eulerSpline_neg_favard_anchor (by omega : 1 ≤ n)
  have hap : eulerSpline n (a + π) = favardConst n := by rw [eulerSpline_add_pi, ha, neg_neg]
  have hpi : 0 < π := _root_.Real.pi_pos
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := intermediate_value_Ioo (by linarith : a ≤ a + π)
    (continuous_eulerSpline (by omega : 1 ≤ n)).continuousOn
    (by rw [ha, hap]; exact abs_lt.mp (hg0 x₀))
  let P : ℝ := 2 * (N : ℝ) * π
  let gShift : ℝ → ℝ := fun t ↦ g (t + (x₀ - y₀))
  have hgS_cd : ContDiff ℝ n gShift := hg_cd.comp (contDiff_id.add contDiff_const)
  have hgS_per : Function.Periodic gShift P := fun t ↦ by
    simp only [gShift, add_right_comm t P (x₀ - y₀)]; exact hg_per _
  have hgS_id : ∀ j : ℕ, ∀ t : ℝ,
      iteratedDeriv j gShift t = iteratedDeriv j g (t + (x₀ - y₀)) :=
    fun j t ↦ by simp only [gShift, iteratedDeriv_comp_add_const]
  let h : ℕ → ℝ → ℝ := fun k t ↦ eulerSpline (n - k) t - iteratedDeriv k gShift t
  have hh_per : ∀ k : ℕ, Function.Periodic (h k) P := fun k t ↦ by
    have hp1 : eulerSpline (n - k) (t + P) = eulerSpline (n - k) t := by
      simpa [P, mul_assoc, mul_left_comm] using (eulerSpline_periodic (n - k)).nat_mul N t
    simp only [h, hp1, (hgS_per.iteratedDeriv k) t]
  have hh_hd : ∀ k < n - 1, ∀ t : ℝ, HasDerivAt (h k) (h (k + 1) t) t := fun k hk t ↦ by
    have hd1 : HasDerivAt (eulerSpline (n - k)) (eulerSpline (n - (k + 1)) t) t := by
      simpa [show n - (k + 1) + 1 = n - k by omega] using
        hasDerivAt_eulerSpline_succ (by omega : 1 ≤ n - (k + 1)) t
    have hd2 : HasDerivAt (iteratedDeriv k gShift) (iteratedDeriv (k + 1) gShift t) t := by
      rw [iteratedDeriv_succ]
      exact (hgS_cd.differentiable_iteratedDeriv k
        (by exact_mod_cast (by omega : k < n)) t).hasDerivAt
    exact hd1.sub hd2
  have hh0_y₀ : h 0 y₀ = 0 := by simp [h, hgS_id 0, hy₀_eq]
  have hhd_y₀ : HasDerivAt (h 0) (eulerSpline (n - 1) y₀ - deriv g x₀) y₀ := by
    simpa [h, iteratedDeriv_one, hgS_id 1] using hh_hd 0 (by omega) y₀
  have hlt_y₀ : eulerSpline (n - 1) y₀ - deriv g x₀ < 0 := by
    linarith [(abs_le.mp (abs_eulerSpline_le_favardConst (n - 1) y₀)).2]
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hhd_y₀.tendsto_slope (Iio_mem_nhds hlt_y₀))
  let δ' : ℝ := min (δ / 2) (min ((y₀ - a) / 2) ((a + π - y₀) / 2))
  have hδ'_pos : 0 < δ' := lt_min (by positivity)
    (lt_min (div_pos (sub_pos.mpr hy₀_mem.1) two_pos) (div_pos (sub_pos.mpr hy₀_mem.2) two_pos))
  have hu₁_pos : 0 < h 0 (y₀ - δ') := by
    have hs : slope (h 0) y₀ (y₀ - δ') < 0 := hδ_ball ⟨by
      rw [Metric.mem_ball, _root_.Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ'_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith),
      fun h' : y₀ - δ' ∈ ({y₀} : Set ℝ) ↦ by simp only [Set.mem_singleton_iff] at h'; linarith⟩
    rw [slope_def_field, hh0_y₀, sub_zero, sub_sub_cancel_left, div_neg_iff] at hs
    rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exfalso; linarith
  have hu₂_neg : h 0 (y₀ + δ') < 0 := by
    have hs : slope (h 0) y₀ (y₀ + δ') < 0 := hδ_ball ⟨by
      rw [Metric.mem_ball, _root_.Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ'_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith),
      fun h' : y₀ + δ' ∈ ({y₀} : Set ℝ) ↦ by simp only [Set.mem_singleton_iff] at h'; linarith⟩
    rw [slope_def_field, hh0_y₀, sub_zero, add_sub_cancel_left, div_neg_iff] at hs
    rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩
    · exfalso; linarith
    · exact h1
  have hh0_cont : Continuous (h 0) :=
    (continuous_eulerSpline (by omega : 1 ≤ n)).sub (hgS_cd.continuous_iteratedDeriv 0 (by simp))
  have hnode_sign : ∀ j : ℕ,
      (Even j → h 0 (a + (j : ℝ) * π) < 0) ∧ (Odd j → 0 < h 0 (a + (j : ℝ) * π)) := fun j ↦ by
    have hev : eulerSpline n (a + (j : ℝ) * π) = (-1 : ℝ) ^ j * (-favardConst n) := by
      have hs := eulerSpline_add_int_mul_pi n j a; rwa [ha, zpow_natCast] at hs
    rcases abs_lt.mp (by simpa [gShift] using hg0 (a + (j : ℝ) * π + (x₀ - y₀))) with ⟨hgl, hgu⟩
    simp only [h, Nat.sub_zero, iteratedDeriv_zero, hev]
    exact ⟨fun hj ↦ by rw [hj.neg_one_pow]; linarith [hgl, hgu],
      fun hj ↦ by rw [hj.neg_one_pow]; linarith [hgl, hgu]⟩
  have hδa : a ≤ y₀ - δ' := by
    have : δ' ≤ (y₀ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hy₀_mem.1]
  have hδb : y₀ + δ' ≤ a + π := by
    have : δ' ≤ (a + π - y₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hy₀_mem.2]
  obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := intermediate_value_Ioo hδa hh0_cont.continuousOn
    ⟨by simpa using (hnode_sign 0).1 Even.zero, hu₁_pos⟩
  obtain ⟨z₂, hz₂_mem, hz₂_eq⟩ := intermediate_value_Ioo hδb hh0_cont.continuousOn
    ⟨hu₂_neg, by simpa using (hnode_sign 1).2 odd_one⟩
  have hw_ex : ∀ j : ℕ, ∃ wj ∈ Set.Ioo (a + (j : ℝ) * π) (a + ((j : ℝ) + 1) * π), h 0 wj = 0 := by
    intro j; rcases Nat.even_or_odd j with hj | hj
    · exact intermediate_value_Ioo (by linarith) hh0_cont.continuousOn
        ⟨(hnode_sign j).1 hj,
          by simpa [add_assoc, add_mul] using (hnode_sign (j + 1)).2 hj.add_one⟩
    · exact intermediate_value_Ioo' (by linarith) hh0_cont.continuousOn
        ⟨by simpa [add_assoc, add_mul] using (hnode_sign (j + 1)).1 hj.add_one,
          (hnode_sign j).2 hj⟩
  choose wj hwj_mem hwj_eq using hw_ex
  let z : Fin (2 * N + 2) → ℝ := fun i ↦
    if i.val = 0 then z₀ else if i.val = 1 then y₀ else if i.val = 2 then z₂ else wj (i.val - 2)
  have hz_strict : StrictMono z := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    dsimp only [z]; simp only [Fin.val_castSucc, Fin.val_succ]
    rcases eq_or_ne i.val 0 with hi0 | hi0
    · simp only [hi0, zero_add, ↓reduceIte, Nat.one_ne_zero]; linarith [hz₀_mem.2]
    rcases eq_or_ne i.val 1 with hi1 | hi1
    · simp only [hi1, ↓reduceIte, Nat.reduceAdd, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
        OfNat.ofNat_ne_one]; linarith [hz₂_mem.1]
    rcases eq_or_ne i.val 2 with hi2 | hi2
    · simp only [hi2, ↓reduceIte, Nat.reduceAdd, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
        show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
        Nat.reduceSub]
      have h1 := (hwj_mem 1).1; push_cast at h1; linarith [hz₂_mem.2]
    · have h3 : 3 ≤ i.val := by omega
      have hi1' : i.val + 1 ≠ 0 ∧ i.val + 1 ≠ 1 ∧ i.val + 1 ≠ 2 := by omega
      simp only [hi0, hi1, hi2, hi1'.1, hi1'.2.1, hi1'.2.2, ↓reduceIte]
      have ha' := (hwj_mem (i.val - 2)).2; have hb' := (hwj_mem (i.val + 1 - 2)).1
      rw [show i.val + 1 - 2 = (i.val - 2) + 1 by omega] at hb' ⊢; push_cast at hb'; linarith
  have hz_span : z ⟨2 * N + 1, by omega⟩ < z ⟨0, by omega⟩ + P := by
    have h1 : 2 * N + 1 ≠ 0 ∧ 2 * N + 1 ≠ 1 ∧ 2 * N + 1 ≠ 2 := by omega
    simp only [z, h1.1, h1.2.1, h1.2.2, ↓reduceIte]
    have h2 := (hwj_mem (2 * N + 1 - 2)).2
    have hcast : ((2 * N + 1 - 2 : ℕ) : ℝ) + 1 = 2 * (N : ℝ) := by
      exact_mod_cast (by omega : 2 * N + 1 - 2 + 1 = 2 * N)
    rw [hcast] at h2; linarith [hz₀_mem.1]
  have hz0 : ∀ i : Fin (2 * N + 2), h 0 (z i) = 0 := fun i ↦ by
    simp only [z]; split_ifs <;> first | exact hz₀_eq | exact hh0_y₀ | exact hz₂_eq | exact hwj_eq _
  obtain ⟨w, hw_strict, hw_span, hw0⟩ := rolle_circle_iter (by omega : 1 ≤ 2 * N + 2)
    (n - 1) h (fun j _ ↦ hh_per j) hh_hd hz_strict hz_span hz0
  have hw0' : ∀ i : Fin (2 * N + 2),
      eulerSpline 1 (w i) - iteratedDeriv (n - 1) gShift (w i) = 0 := fun i ↦ by
    simpa only [h, show n - (n - 1) = 1 by omega] using hw0 i
  exact periodic_eulerSpline_sub_deriv_pigeonhole hn hN hgS_cd hgS_per
    (fun t ↦ by rw [hgS_id n t]; exact hgn _) hw_strict
    (by simpa only [show 2 * N + 2 - 1 = 2 * N + 1 by omega] using hw_span) hw0'

private lemma periodic_deriv_le_favard_of_lt {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) {g : ℝ → ℝ}
    (hg_cd : ContDiff ℝ n g) (hg_per : Function.Periodic g (2 * (N : ℝ) * π))
    (hg0 : ∀ x : ℝ, |g x| < favardConst n) (hgn : ∀ x : ℝ, |iteratedDeriv n g x| < 1)
    (x₀ : ℝ) : |deriv g x₀| ≤ favardConst (n - 1) := by
  refine abs_le.mpr ⟨?_, periodic_deriv_le_favard_upper hn hN hg_cd hg_per hg0 hgn x₀⟩
  have hneg := periodic_deriv_le_favard_upper hn hN hg_cd.neg (fun x ↦ by dsimp; rw [hg_per x])
    (fun x ↦ by simpa using hg0 x) (fun x ↦ by simpa [iteratedDeriv_fun_neg] using hgn x) x₀
  rw [deriv.fun_neg] at hneg; linarith

private def smoothBump (u : ℝ) : ℝ :=
  _root_.Real.smoothTransition (2 - 2 * u) * _root_.Real.smoothTransition (2 + 2 * u)

private lemma smoothBump_contDiff (n : ℕ) : ContDiff ℝ n smoothBump :=
  (_root_.Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
    (_root_.Real.smoothTransition.contDiff.comp
      (contDiff_const.add (contDiff_const.mul contDiff_id)))

private lemma smoothBump_nonneg (u : ℝ) : 0 ≤ smoothBump u :=
  mul_nonneg (_root_.Real.smoothTransition.nonneg _) (_root_.Real.smoothTransition.nonneg _)

private lemma smoothBump_le_one (u : ℝ) : smoothBump u ≤ 1 :=
  (mul_le_of_le_one_left (_root_.Real.smoothTransition.nonneg _)
    (_root_.Real.smoothTransition.le_one _)).trans
    (_root_.Real.smoothTransition.le_one _)

private lemma smoothBump_one {u : ℝ} (hu : |u| ≤ 1 / 2) : smoothBump u = 1 := by
  obtain ⟨hu1, hu2⟩ := abs_le.mp hu
  simp only [smoothBump, _root_.Real.smoothTransition.one_of_one_le (by linarith [hu2] : 1 ≤
    2 - 2 * u),
    _root_.Real.smoothTransition.one_of_one_le (by linarith [hu1] : 1 ≤ 2 + 2 * u), mul_one]

private lemma smoothBump_zero {u : ℝ} (hu : 1 ≤ |u|) : smoothBump u = 0 := by
  rcases le_abs.mp hu with h1 | h2
  · simp [smoothBump, _root_.Real.smoothTransition.zero_of_nonpos (by linarith : 2 - 2 * u ≤ 0)]
  · simp [smoothBump, _root_.Real.smoothTransition.zero_of_nonpos (by linarith : 2 + 2 * u ≤ 0)]

private lemma smoothBump_iteratedDeriv_bound (n k : ℕ) (hk : k ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |iteratedDeriv k smoothBump u| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((smoothBump_contDiff n).continuous_iteratedDeriv k (by exact_mod_cast hk)).continuousOn
      (s := Set.Icc (-1) 1))
  refine ⟨max 0 C, le_max_left _ _, fun u ↦ ?_⟩
  by_cases hu : |u| ≤ 1
  · exact (hC u (abs_le.mp hu)).trans (le_max_right _ _)
  · have hev : smoothBump =ᶠ[𝓝 u] 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds
        (by simpa [Set.mem_Icc, abs_le] using hu)] with v hv
      exact smoothBump_zero (not_le.mp fun hle ↦ hv (abs_le.mp hle)).le
    rw [hev.iteratedDeriv_eq k]; simp

private lemma periodize_compact_fun {n N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR_pos : 0 < R)
    (hR_lt : R < (N : ℝ) * π) {gR : ℝ → ℝ} (hgR_cd : ContDiff ℝ n gR)
    (hgR_zero : ∀ t, R ≤ |t| → gR t = 0) :
    ∃ fR : ℝ → ℝ, ContDiff ℝ n fR ∧ Function.Periodic fR (2 * (N : ℝ) * π) ∧
      (∀ x : ℝ, (∃ k : ℤ, fR =ᶠ[𝓝 x] fun y ↦ gR (y - (k : ℝ) * (2 * (N : ℝ) * π))) ∨
        fR =ᶠ[𝓝 x] 0) ∧
      (∀ x : ℝ, ∃ t : ℝ, fR x = gR t) ∧ (fR =ᶠ[𝓝 0] gR) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let H : ℝ := (N : ℝ) * π
  let P : ℝ := 2 * H
  have hH_pos : 0 < H := mul_pos hN_pos _root_.Real.pi_pos
  have hP_pos : 0 < P := by positivity
  let wrapH : ℝ → ℝ := fun x ↦ x - P * ↑⌊(x + H) / P⌋
  let fR : ℝ → ℝ := fun x ↦ gR (wrapH x)
  have hfR_per : Function.Periodic fR P := fun x ↦ by
    have hw : wrapH (x + P) = wrapH x := by
      simp only [wrapH]
      rw [show x + P + H = (x + H) + P by ring, add_div, div_self hP_pos.ne', Int.floor_add_one]
      push_cast; ring
    simp [fR, hw]
  have hwrap_Ico : ∀ x, wrapH x ∈ Set.Ico (-H) H := fun x ↦
    ⟨by linarith [(le_div_iff₀ hP_pos).mp (Int.floor_le ((x + H) / P))],
     by linarith [(div_lt_iff₀ hP_pos).mp (Int.lt_floor_add_one ((x + H) / P))]⟩
  have hfR_local : ∀ x : ℝ, (∃ k : ℤ, fR =ᶠ[𝓝 x] fun y ↦ gR (y - (k : ℝ) * P)) ∨
      fR =ᶠ[𝓝 x] 0 := fun x ↦ by
    set k : ℤ := ⌊(x + H) / P⌋
    rcases eq_or_lt_of_le (hwrap_Ico x).1 with hx_end | hx_int
    · right; filter_upwards [Ioo_mem_nhds (by linarith : x - (H - R) < x)
        (by linarith [sub_pos.mpr hR_lt] : x < x + (H - R))] with y hy
      rcases le_or_gt x y with hxy | hyx
      · have hfl : ⌊(y + H) / P⌋ = k := Int.floor_eq_iff.mpr
          ⟨(le_div_iff₀ hP_pos).mpr (by linarith),
           (div_lt_iff₀ hP_pos).mpr (by linarith [hy.2, hR_pos])⟩
        have hwr : wrapH y ≤ -R := by simp only [wrapH, hfl]; linarith [hy.2]
        exact hgR_zero (wrapH y) (le_abs.mpr (Or.inr (by linarith)))
      · have hfl : ⌊(y + H) / P⌋ = k - 1 := Int.floor_eq_iff.mpr
          ⟨(le_div_iff₀ hP_pos).mpr (by push_cast; linarith [hy.1, hR_pos]),
           (div_lt_iff₀ hP_pos).mpr (by push_cast; linarith)⟩
        have hwr : R ≤ wrapH y := by simp only [wrapH, hfl]; push_cast; linarith [hy.1]
        exact hgR_zero (wrapH y) (le_abs.mpr (Or.inl hwr))
    · left; refine ⟨k, ?_⟩
      have hx1 : (k : ℝ) * P - H < x := by simp only [wrapH] at hx_int; linarith
      have hx2 : x < (k : ℝ) * P + H := by
        have := (hwrap_Ico x).2; simp only [wrapH] at this; linarith
      filter_upwards [Ioo_mem_nhds hx1 hx2] with y hy
      have hfl : ⌊(y + H) / P⌋ = k := Int.floor_eq_iff.mpr
        ⟨(le_div_iff₀ hP_pos).mpr (by linarith [hy.1]),
         (div_lt_iff₀ hP_pos).mpr (by linarith [hy.2, show P = 2 * H from rfl])⟩
      simp only [fR, wrapH, hfl, mul_comm P]
  have hfR_cd : ContDiff ℝ n fR := contDiff_iff_contDiffAt.mpr fun x ↦ by
    rcases hfR_local x with ⟨k, hev⟩ | hev
    · exact (hgR_cd.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq hev
    · exact contDiffAt_const.congr_of_eventuallyEq hev
  have hfR_0 : fR =ᶠ[𝓝 0] gR := by
    filter_upwards [Ioo_mem_nhds (by linarith : -H < 0) hH_pos] with y hy
    have hfl : ⌊(y + H) / P⌋ = 0 := Int.floor_eq_zero_iff.mpr
      ⟨div_nonneg (by linarith [hy.1]) hP_pos.le,
       (div_lt_one hP_pos).mpr (by linarith [hy.2, show P = 2 * H from rfl])⟩
    simp [fR, wrapH, hfl]
  refine ⟨fR, hfR_cd, ?_, ?_, fun x ↦ ⟨wrapH x, rfl⟩, hfR_0⟩
  · simpa [P, H, mul_assoc] using hfR_per
  · simpa [P, H, mul_assoc] using hfR_local

private lemma real_deriv_le_favard_of_lt {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) {M₀ Mₙ : ℝ} (hM₀ : ∀ t : ℝ, |f t| ≤ M₀)
    (hMₙ : ∀ t : ℝ, |iteratedDeriv n f t| ≤ Mₙ) (hM₀_lt : M₀ < favardConst n) (hMₙ_lt : Mₙ < 1)
    (t₀ : ℝ) : |deriv f t₀| ≤ favardConst (n - 1) := by
  let f₀ : ℝ → ℝ := fun t ↦ f (t + t₀)
  have hf₀ : ContDiff ℝ n f₀ := hf.comp (contDiff_id.add contDiff_const)
  have hM₀' : ∀ t : ℝ, |f₀ t| ≤ M₀ := fun t ↦ hM₀ _
  have hMₙ' : ∀ t : ℝ, |iteratedDeriv n f₀ t| ≤ Mₙ := fun t ↦ by
    simpa [f₀, iteratedDeriv_comp_add_const] using hMₙ _
  have hd_eq : deriv f t₀ = deriv f₀ 0 := by simp only [f₀, deriv_comp_add_const, zero_add]
  rw [hd_eq]
  choose Cη hCη0 hCη using fun k : Fin (n + 1) ↦
    smoothBump_iteratedDeriv_bound n k.val (by omega)
  choose Bf hBf0 hBf using fun i : Fin n ↦ bounded_iteratedDeriv_of_bounded hf₀ hM₀' hMₙ' i.isLt.le
  let En : ℝ := ∑ k : Fin n,
    (n.choose (k.val + 1) : ℝ) * Cη ⟨k.val + 1, by omega⟩ * Bf ⟨n - (k.val + 1), by omega⟩
  have hEn0 : 0 ≤ En := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCη0 _)) (hBf0 _)
  let R : ℝ := max 1 (2 * En / (1 - Mₙ) + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  let gR : ℝ → ℝ := fun t ↦ smoothBump (R⁻¹ * t) * f₀ t
  have hgR_cd : ContDiff ℝ n gR :=
    ((smoothBump_contDiff n).comp (contDiff_const.mul contDiff_id)).mul hf₀
  have hgR_zero : ∀ t, R ≤ |t| → gR t = 0 := fun t ht ↦ by
    have h1 : 1 ≤ |R⁻¹ * t| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hR_pos), ← div_eq_inv_mul, one_le_div hR_pos]; exact ht
    simp [gR, smoothBump_zero h1]
  have hgR_b0 : ∀ t, |gR t| ≤ M₀ := fun t ↦ by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (by rw [abs_of_nonneg (smoothBump_nonneg _)]; exact smoothBump_le_one _)).trans (hM₀' t)
  have hgR_bn : ∀ t, |iteratedDeriv n gR t| ≤ Mₙ + En / R := fun t ↦ by
    let ηR : ℝ → ℝ := fun x ↦ smoothBump (R⁻¹ * x)
    have hηR_cd : ContDiff ℝ n ηR := (smoothBump_contDiff n).comp (contDiff_const.mul contDiff_id)
    have hmul := iteratedDeriv_fun_mul (hηR_cd.contDiffAt (x := t)) (hf₀.contDiffAt (x := t))
    change iteratedDeriv n gR t = _ at hmul
    rw [hmul, Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      iteratedDeriv_zero, ← Fin.sum_univ_eq_sum_range]
    have hrem : |∑ k : Fin n, (n.choose (k.val + 1) : ℝ) *
        iteratedDeriv (k.val + 1) ηR t * iteratedDeriv (n - (k.val + 1)) f₀ t| ≤ En / R := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [iteratedDeriv_comp_const_mul
        ((smoothBump_contDiff n).of_le (by exact_mod_cast (by omega : k.val + 1 ≤ n))) R⁻¹,
        abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hR_pos.le) _)]
      have hpow_le : (R⁻¹) ^ (k.val + 1) ≤ R⁻¹ :=
        pow_le_of_le_one (inv_nonneg.mpr hR_pos.le) (inv_le_one_of_one_le₀ hR1) (by omega)
      have hCnn := hCη0 ⟨k.val + 1, by omega⟩
      calc (n.choose (k.val + 1) : ℝ) *
              ((R⁻¹) ^ (k.val + 1) * |iteratedDeriv (k.val + 1) smoothBump (R⁻¹ * t)|) *
            |iteratedDeriv (n - (k.val + 1)) f₀ t|
          ≤ (n.choose (k.val + 1) : ℝ) * (R⁻¹ * Cη ⟨k.val + 1, by omega⟩) *
              Bf ⟨n - (k.val + 1), by omega⟩ := by
            gcongr
            · exact hCη ⟨k.val + 1, by omega⟩ _
            · exact hBf ⟨n - (k.val + 1), by omega⟩ t
        _ = (n.choose (k.val + 1) : ℝ) * Cη ⟨k.val + 1, by omega⟩ *
              Bf ⟨n - (k.val + 1), by omega⟩ * R⁻¹ := by ring
    have hlead : |ηR t * iteratedDeriv n f₀ t| ≤ Mₙ := by
      rw [abs_mul, abs_of_nonneg (smoothBump_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (smoothBump_le_one _)).trans (hMₙ' t)
    exact (abs_add_le _ _).trans (add_le_add hrem hlead) |>.trans_eq (add_comm _ _)
  have hbn_lt : Mₙ + En / R < 1 := by
    have hMₙ_rem : 0 < 1 - Mₙ := sub_pos.mpr hMₙ_lt
    have hR2 : 2 * En / (1 - Mₙ) < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rcases eq_or_lt_of_le hEn0 with hE0 | _hEpos
    · rw [← hE0, zero_div, add_zero]; exact hMₙ_lt
    · have : En / R < (1 - Mₙ) / 2 := by
        rw [div_lt_div_iff₀ hR_pos two_pos]
        have : 2 * En < R * (1 - Mₙ) := (div_lt_iff₀ hMₙ_rem).mp hR2; linarith
      linarith
  let N : ℕ := Nat.ceil (R / π) + 1; have hN1 : 1 ≤ N := by omega
  have hR_lt_H : R < (N : ℝ) * π := (div_lt_iff₀ _root_.Real.pi_pos).mp (by
    have hc : R / π ≤ (Nat.ceil (R / π) : ℝ) := Nat.le_ceil _
    have hlt : (Nat.ceil (R / π) : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self _
    linarith)
  obtain ⟨fR, hfR_cd, hfR_per, hfR_local, hfR_range, hfR_0⟩ :=
    periodize_compact_fun hN1 hR_pos hR_lt_H hgR_cd hgR_zero
  have hgR_0 : gR =ᶠ[𝓝 0] f₀ := by
    filter_upwards [Ioo_mem_nhds (by linarith : -(R / 2) < 0) (by positivity : 0 < R / 2)] with y hy
    have hη1 : smoothBump (R⁻¹ * y) = 1 := smoothBump_one (by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hR_pos), ← div_eq_inv_mul, div_le_iff₀ hR_pos, abs_le]
      constructor <;> linarith [hy.1, hy.2])
    simp [gR, hη1]
  have hfR_d0 : deriv fR 0 = deriv f₀ 0 := (hfR_0.trans hgR_0).deriv_eq
  rw [← hfR_d0]
  refine periodic_deriv_le_favard_of_lt hn hN1 hfR_cd hfR_per
    (fun x ↦ let ⟨t, ht⟩ := hfR_range x; ht ▸ (hgR_b0 t).trans_lt hM₀_lt) (fun x ↦ ?_) 0
  rcases hfR_local x with ⟨k, hev⟩ | hev
  · rw [hev.iteratedDeriv_eq n, iteratedDeriv_comp_sub_const]; exact (hgR_bn _).trans_lt hbn_lt
  · rw [hev.iteratedDeriv_eq n]; simp

private lemma abs_deriv_pow_le_kolmogorov_one {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) {M₀ Mₙ : ℝ} (hM₀ : ∀ t : ℝ, |f t| ≤ M₀)
    (hMₙ : ∀ t : ℝ, |iteratedDeriv n f t| ≤ Mₙ) (t : ℝ) :
    |deriv f t| ^ n ≤ kolmogorovConst 1 n * Mₙ * M₀ ^ (n - 1) := by
  have hε : ∀ ε > 0, |deriv f t| ^ n ≤ kolmogorovConst 1 n * (Mₙ + ε) * (M₀ + 2 * ε) ^ (n - 1) :=
    fun ε hε_pos ↦ by
      have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ 0)
      have hMₙ_nn : 0 ≤ Mₙ := (abs_nonneg _).trans (hMₙ 0)
      let A : ℝ := M₀ + 2 * ε; let B : ℝ := Mₙ + ε
      have hA : 0 < A := by linarith
      have hB : 0 < B := by linarith
      let α : ℝ := favardConst n / A; let β : ℝ := (A / (favardConst n * B)) ^ ((n : ℝ)⁻¹)
      have hα : 0 < α := div_pos (favardConst_pos n) hA
      have hβ : 0 < β := _root_.Real.rpow_pos_of_pos (div_pos hA (mul_pos (favardConst_pos n) hB)) _
      have hβ_pow : β ^ n = A / (favardConst n * B) := by
        rw [← _root_.Real.rpow_natCast β n, ← _root_.Real.rpow_mul (div_pos hA
          (mul_pos (favardConst_pos n) hB)).le,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), _root_.Real.rpow_one]
      let g : ℝ → ℝ := fun s ↦ α * f (β * s)
      have hlt0 : α * M₀ < favardConst n := by
        simpa [α, div_mul_eq_mul_div] using (div_lt_iff₀ hA).mpr
          (mul_lt_mul_of_pos_left (by linarith : M₀ < A) (favardConst_pos n))
      have hltn : α * β ^ n * Mₙ < 1 := by
        have h1 : α * β ^ n = 1 / B := by
          simp only [α]; rw [hβ_pow]; field_simp [(favardConst_pos n).ne']
        rw [h1, one_div_mul_eq_div, div_lt_one hB]; linarith
      have hg_cd : ContDiff ℝ n g :=
        contDiff_const.mul (hf.comp (contDiff_const.mul contDiff_id))
      have hd := real_deriv_le_favard_of_lt hn hg_cd
        (fun s ↦ by
          change |α * f (β * s)| ≤ α * M₀
          rw [abs_mul, abs_of_pos hα]; exact mul_le_mul_of_nonneg_left (hM₀ _) hα.le)
        (fun s ↦ by
          have hgs : iteratedDeriv n g s = α * (β ^ n * iteratedDeriv n f (β * s)) := by
            have hg1 : g = fun u ↦ α * f (β * u) := rfl
            rw [hg1, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hf β]
          change |iteratedDeriv n g s| ≤ α * β ^ n * Mₙ
          rw [hgs, abs_mul, abs_mul, abs_of_pos hα, abs_of_pos (pow_pos hβ n), ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (hMₙ _) (mul_nonneg hα.le (pow_nonneg hβ.le n)))
        hlt0 hltn (t / β)
      have hdg : deriv g (t / β) = α * β * deriv f t := by
        have hfd := ((hf.differentiable (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))
          (β * (t / β))).hasDerivAt.comp (t / β) ((hasDerivAt_id (t / β)).const_mul β)).const_mul α
        rw [mul_div_cancel₀ _ hβ.ne'] at hfd
        have hg_eq : g = fun y ↦ α * (f ∘ fun z ↦ β * z) y := rfl
        rw [hg_eq, hfd.deriv]; ring
      rw [hdg, abs_mul, abs_mul, abs_of_pos hα, abs_of_pos hβ] at hd
      have hpow : (α * β * |deriv f t|) ^ n ≤ (favardConst (n - 1)) ^ n :=
        pow_le_pow_left₀ (by positivity) hd n
      have hfn : (favardConst n) ^ n = (favardConst n) ^ (n - 1) * favardConst n := by
        rw [show n = (n - 1) + 1 by omega, pow_succ, show (n - 1) + 1 - 1 = n - 1 by omega]
      have hAn : A ^ n = A ^ (n - 1) * A := by
        rw [show n = (n - 1) + 1 by omega, pow_succ, show (n - 1) + 1 - 1 = n - 1 by omega]
      have hcoef : α ^ n * β ^ n = (favardConst n) ^ (n - 1) / (A ^ (n - 1) * B) := by
        simp only [α]; rw [hβ_pow, div_pow, hfn, hAn]
        field_simp [(favardConst_pos n).ne', hA.ne', hB.ne']
      rw [mul_pow, mul_pow, hcoef, div_mul_eq_mul_div,
        div_le_iff₀ (mul_pos (pow_pos hA _) hB)] at hpow
      refine ((le_div_iff₀' (pow_pos (favardConst_pos n) (n - 1))).mpr hpow).trans_eq ?_
      simp only [kolmogorovConst_def, A, B]; ring
  have hc : Continuous fun ε : ℝ ↦ kolmogorovConst 1 n * (Mₙ + ε) * (M₀ + 2 * ε) ^ (n - 1) := by
    fun_prop
  exact ge_of_tendsto
    (by simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
    (eventually_nhdsWithin_of_forall fun ε hε_pos ↦ hε ε hε_pos)

/-- **Kolmogorov's sharp derivative inequality on `ℝ` (`1939`)**: for `f : ℝ → ℝ` of class `C^n`
with `|f t| ≤ M₀` and `|iteratedDeriv n f t| ≤ Mₙ` everywhere, every `k ≤ n` satisfies
`|iteratedDeriv k f t| ^ n ≤ kolmogorovConst k n * Mₙ ^ k * M₀ ^ (n - k)`. -/
theorem abs_iteratedDeriv_pow_le_kolmogorov {f : ℝ → ℝ} {k n : ℕ} (hf : ContDiff ℝ n f)
    (hkn : k ≤ n) {M₀ Mₙ : ℝ} (hM₀ : ∀ t : ℝ, |f t| ≤ M₀)
    (hMₙ : ∀ t : ℝ, |iteratedDeriv n f t| ≤ Mₙ) (t : ℝ) :
    |iteratedDeriv k f t| ^ n ≤ kolmogorovConst k n * Mₙ ^ k * M₀ ^ (n - k) := by
  rcases eq_or_ne k 0 with rfl | _hk0
  · simp only [iteratedDeriv_zero, kolmogorovConst_zero, one_mul, pow_zero, Nat.sub_zero]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM₀ t) n
  rcases eq_or_ne k n with rfl | hkn'
  · simp only [kolmogorovConst_self, one_mul, Nat.sub_self, pow_zero, mul_one]
    exact pow_le_pow_left₀ (abs_nonneg _) (hMₙ t) k
  have hk_lt : k < n := lt_of_le_of_ne hkn hkn'
  let M : ℕ → ℝ := fun j ↦
    if j = 0 then M₀ else if j = n then Mₙ else sSup (Set.range fun s ↦ |iteratedDeriv j f s|)
  have hM_bdd : ∀ j ≤ n, BddAbove (Set.range fun s ↦ |iteratedDeriv j f s|) := fun j hj ↦ by
    obtain ⟨B, _, hB⟩ := bounded_iteratedDeriv_of_bounded hf hM₀ hMₙ hj
    exact ⟨B, by rintro _ ⟨u, rfl⟩; exact hB u⟩
  have hM_bound : ∀ j ≤ n, ∀ s, |iteratedDeriv j f s| ≤ M j := fun j hj s ↦ by
    simp only [M]; split_ifs with h0 hn
    · subst h0; exact hM₀ s
    · subst hn; exact hMₙ s
    · exact le_csSup (hM_bdd j hj) ⟨s, rfl⟩
  have hM_nn : ∀ j ≤ n, 0 ≤ M j := fun j hj ↦ (abs_nonneg _).trans (hM_bound j hj 0)
  let Z : ℕ → ℝ := fun j ↦ M j / favardConst (n - j)
  have hZ_nn : ∀ j ≤ n, 0 ≤ Z j := fun j hj ↦ div_nonneg (hM_nn j hj) (favardConst_pos _).le
  have hZ_ind : ∀ j ≤ k, Z j ^ n ≤ Z n ^ j * Z 0 ^ (n - j) := by
    intro j hj; induction j with
    | zero => simp
    | succ j ih =>
      have hnj : 2 ≤ n - j := by omega
      have hstep : Z (j + 1) ^ (n - j) ≤ Z n * Z j ^ (n - j - 1) := by
        have h1 : ∀ s, |deriv (iteratedDeriv j f) s| ^ (n - j) ≤
            kolmogorovConst 1 (n - j) * M n * M j ^ (n - j - 1) := fun s ↦
          abs_deriv_pow_le_kolmogorov_one hnj (contDiff_iteratedDeriv hf (by omega))
            (hM_bound j (by omega)) (fun u ↦ by
              rw [iteratedDeriv_add_apply, show n - j + j = n by omega]
              exact hM_bound n le_rfl u) s
        have hsup : M (j + 1) ^ (n - j) ≤ kolmogorovConst 1 (n - j) * M n * M j ^ (n - j - 1) := by
          have hne : j + 1 ≠ 0 ∧ j + 1 ≠ n := by omega
          have hMj1 : M (j + 1) = sSup (Set.range fun s ↦ |iteratedDeriv (j + 1) f s|) := by
            simp [M, hne.2]
          rw [hMj1]
          let C : ℝ := kolmogorovConst 1 (n - j) * M n * M j ^ (n - j - 1)
          have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (kolmogorovConst_pos _ _).le (hM_nn n le_rfl))
            (pow_nonneg (hM_nn j (by omega)) _)
          have hm_ne : n - j ≠ 0 := by omega
          have hC_pow : (C ^ ((n - j : ℝ)⁻¹)) ^ (n - j) = C := by
            rw [← _root_.Real.rpow_natCast _ (n - j), ← _root_.Real.rpow_mul hC0,
              (Nat.cast_sub (by omega : j ≤ n)).symm,
              inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm_ne), _root_.Real.rpow_one]
          have hle_root : sSup (Set.range fun s ↦ |iteratedDeriv (j + 1) f s|) ≤
              C ^ ((n - j : ℝ)⁻¹) := by
            refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨s, rfl⟩
            have hs : |iteratedDeriv (j + 1) f s| ^ (n - j) ≤ C := by
              simpa [iteratedDeriv_succ] using h1 s
            rw [← hC_pow] at hs
            exact le_of_pow_le_pow_left₀ hm_ne (_root_.Real.rpow_nonneg hC0 _) hs
          exact (pow_le_pow_left₀ (le_csSup_of_le (hM_bdd (j + 1) (by omega)) ⟨0, rfl⟩
            (abs_nonneg _)) hle_root (n - j)).trans_eq hC_pow
        simp only [Z, kolmogorovConst_def, show n - j - 1 = n - (j + 1) by omega,
          Nat.sub_self, favardConst_zero, div_one] at hsup ⊢
        rw [div_pow, div_le_iff₀ (pow_pos (favardConst_pos _) _)]
        refine hsup.trans_eq ?_; rw [div_pow]; field_simp [(favardConst_pos (n - j)).ne']
      have hpow_n :
          Z (j + 1) ^ (n * (n - j)) ≤ (Z n ^ (j + 1) * Z 0 ^ (n - (j + 1))) ^ (n - j) := by
        calc Z (j + 1) ^ (n * (n - j)) = (Z (j + 1) ^ (n - j)) ^ n := by rw [mul_comm, pow_mul]
          _ ≤ (Z n * Z j ^ (n - j - 1)) ^ n :=
              pow_le_pow_left₀ (pow_nonneg (hZ_nn _ (by omega)) _) hstep n
          _ = Z n ^ n * (Z j ^ n) ^ (n - j - 1) := by
              rw [mul_pow, ← pow_mul, mul_comm (n - j - 1) n, pow_mul]
          _ ≤ Z n ^ n * (Z n ^ j * Z 0 ^ (n - j)) ^ (n - j - 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (hZ_nn _ (by omega)) _)
                (ih (by omega)) _) (pow_nonneg (hZ_nn n le_rfl) _)
          _ = (Z n ^ (j + 1) * Z 0 ^ (n - (j + 1))) ^ (n - j) := by
              have he1 : n + j * (n - (j + 1)) = (j + 1) * (n - j) := by
                zify [show j ≤ n by omega, show j + 1 ≤ n by omega]; ring
              rw [show n - j - 1 = n - (j + 1) by omega, mul_pow, ← pow_mul, ← pow_mul,
                ← mul_assoc, ← pow_add, he1, mul_pow, ← pow_mul, ← pow_mul,
                mul_comm (n - (j + 1)) (n - j)]
      rw [pow_mul] at hpow_n
      exact le_of_pow_le_pow_left₀ (by omega : n - j ≠ 0) (mul_nonneg
        (pow_nonneg (hZ_nn n le_rfl) _) (pow_nonneg (hZ_nn 0 (Nat.zero_le _)) _)) hpow_n
  have hZk := hZ_ind k le_rfl
  have hM0_eq : M 0 = M₀ := by simp [M]
  have hMn_eq : M n = Mₙ := by simp [M, show n ≠ 0 by omega]
  simp only [Z, Nat.sub_zero, Nat.sub_self, favardConst_zero, div_one, hM0_eq, hMn_eq] at hZk
  rw [div_pow, div_pow, div_le_iff₀ (pow_pos (favardConst_pos _) _)] at hZk
  refine (pow_le_pow_left₀ (abs_nonneg _) (hM_bound k hkn t) n).trans (hZk.trans_eq ?_)
  simp only [kolmogorovConst_def]; field_simp [(favardConst_pos n).ne']

/-- **Kolmogorov's sharp derivative inequality (`1939`) for any real normed space `E`**
(including `ℝ`, `ℂ`, and Banach spaces): if `f : ℝ → E` is `C^n` with `‖f t‖ ≤ M₀` and
`‖iteratedDeriv n f t‖ ≤ Mₙ` everywhere, then for all `k ≤ n` and `t : ℝ`,
`‖iteratedDeriv k f t‖ ^ n ≤ kolmogorovConst k n * Mₙ ^ k * M₀ ^ (n - k)`. -/
theorem norm_iteratedDeriv_pow_le_kolmogorov {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {k n : ℕ} (hf : ContDiff ℝ n f) (hkn : k ≤ n)
    {M₀ Mₙ : ℝ} (hM₀ : ∀ t : ℝ, ‖f t‖ ≤ M₀) (hMₙ : ∀ t : ℝ, ‖iteratedDeriv n f t‖ ≤ Mₙ)
    (t : ℝ) :
    ‖iteratedDeriv k f t‖ ^ n ≤ kolmogorovConst k n * Mₙ ^ k * M₀ ^ (n - k) := by
  obtain ⟨g, hg_norm, hg_eq⟩ := exists_dual_vector'' ℝ (iteratedDeriv k f t)
  have hcomp_deriv : ∀ j ≤ n, ∀ s : ℝ,
      iteratedDeriv j (fun u ↦ g (f u)) s = g (iteratedDeriv j f s) := fun j hj s ↦ by
    induction j generalizing s with
    | zero => simp
    | succ j ih =>
      rw [iteratedDeriv_succ, iteratedDeriv_succ,
        show iteratedDeriv j (fun u ↦ g (f u)) = fun u ↦ g (iteratedDeriv j f u) from
          funext (ih (by omega))]
      have hdf := (hf.differentiable_iteratedDeriv j
        (by exact_mod_cast (by omega : j < n)) s).hasDerivAt
      exact (g.hasFDerivAt.comp_hasDerivAt s hdf).deriv
  have hφ := abs_iteratedDeriv_pow_le_kolmogorov (g.contDiff.comp hf) hkn
    (fun s ↦ (g.le_opNorm (f s)).trans ((mul_le_of_le_one_left (norm_nonneg _) hg_norm).trans
      (hM₀ s)))
    (fun s ↦ (by
      have heq := hcomp_deriv n le_rfl s; change |iteratedDeriv n (fun u ↦ g (f u)) s| ≤ Mₙ
      rw [heq]; exact (g.le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hg_norm).trans (hMₙ s)))) t
  change |iteratedDeriv k (fun u ↦ g (f u)) t| ^ n ≤ _ at hφ
  simpa [hcomp_deriv k hkn t, hg_eq] using hφ

/-- Non-vacuity witness for `abs_iteratedDeriv_pow_le_kolmogorov` on `Real.cos (2 * ·)` at
`k = 1`, `n = 2` (where `kolmogorovConst 1 2 = 2`), together with the concrete evaluation at
`t = π / 4`. -/
private theorem cos_two_mul_kolmogorov_witness :
    (∀ t : ℝ, |iteratedDeriv 1 (fun s ↦ _root_.Real.cos (2 * s)) t| ^ 2 ≤
        kolmogorovConst 1 2 * 4 ^ 1 * 1 ^ (2 - 1)) ∧
      |iteratedDeriv 1 (fun s ↦ _root_.Real.cos (2 * s)) (π / 4)| ^ 2 = 4 := by
  let f : ℝ → ℝ := fun s ↦ _root_.Real.cos (2 * s)
  have h1 : ∀ s : ℝ, iteratedDeriv 1 f s = -2 * _root_.Real.sin (2 * s) := fun s ↦ by
    rw [iteratedDeriv_one]
    have hd := (_root_.Real.hasDerivAt_cos (2 * s)).comp s
      (by simpa using (hasDerivAt_id s).const_mul 2)
    rw [show deriv f s = deriv (_root_.Real.cos ∘ (2 * ·)) s from rfl, hd.deriv]; ring
  have h2 : ∀ s : ℝ, iteratedDeriv 2 f s = -4 * _root_.Real.cos (2 * s) := fun s ↦ by
    rw [iteratedDeriv_succ, show iteratedDeriv 1 f =
      fun u ↦ -2 * _root_.Real.sin (2 * u) from funext h1]
    have hd := ((_root_.Real.hasDerivAt_sin (2 * s)).comp s
      (by simpa using (hasDerivAt_id s).const_mul 2)).const_mul (-2)
    simpa [show (-2 : ℝ) * (_root_.Real.cos (2 * s) * 2) =
      -4 * _root_.Real.cos (2 * s) by ring] using hd.deriv
  refine ⟨fun t ↦ abs_iteratedDeriv_pow_le_kolmogorov (f := f)
    (_root_.Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)) (by decide)
    (fun s ↦ _root_.Real.abs_cos_le_one _)
    (fun s ↦ by rw [h2 s, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
                exact mul_le_of_le_one_right (by norm_num) (_root_.Real.abs_cos_le_one _)) t, ?_⟩
  rw [h1 (π / 4), show 2 * (π / 4) = π / 2 by ring, _root_.Real.sin_pi_div_two]; norm_num

/-- Non-vacuity witness on `Real.sin` at `k = 1`, `n = 2`. -/
private theorem sin_kolmogorov_witness (t : ℝ) :
    |iteratedDeriv 1 _root_.Real.sin t| ^ 2 ≤ kolmogorovConst 1 2 * 1 ^ 1 * 1 ^ (2 - 1) := by
  have h2 : ∀ s : ℝ, iteratedDeriv 2 _root_.Real.sin s = -_root_.Real.sin s := fun s ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, _root_.Real.deriv_sin, _root_.Real.deriv_cos]
  exact abs_iteratedDeriv_pow_le_kolmogorov _root_.Real.contDiff_sin (by omega)
    _root_.Real.abs_sin_le_one (fun s ↦ by rw [h2 s, abs_neg]; exact _root_.Real.abs_sin_le_one s) t

/-- Exact Euler-spline sharpness witness for `k = 1`, `n = 2`: `eulerSpline 2` attains equality
in Kolmogorov's inequality at `t = 0`, `|deriv (eulerSpline 2) 0| ^ 2 = kolmogorovConst 1 2 * 1 *
favardConst 2`. -/
private theorem eulerSpline_two_sharp_witness :
    |deriv (eulerSpline 2) 0| ^ 2 = kolmogorovConst 1 2 * 1 ^ 1 * (favardConst 2) ^ (2 - 1) := by
  rw [deriv_eulerSpline_succ le_rfl 0, eulerSpline_one_of_mem_Icc_zero_pi
    ⟨le_rfl, _root_.Real.pi_nonneg⟩, kolmogorovConst_one_two, favardConst_two]
  norm_num; ring

private lemma exists_sharpness_vel {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 8) :
    ∃ v : ℝ → ℝ, ContDiff ℝ 1 v ∧ (∀ x, |deriv v x| ≤ 1) ∧ (∀ x, v (-x) = v x) ∧
      (∀ x, 0 ≤ v x ∧ v x ≤ max 0 (1 - |x|)) ∧ 1 - 2 * δ ≤ v 0 := by
  let q : ℝ → ℝ :=
    fun t ↦ _root_.Real.smoothTransition (t / δ) * _root_.Real.smoothTransition ((1 - t) / δ)
  have hq_cd : ContDiff ℝ 2 q :=
    (_root_.Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ)).mul
      (_root_.Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ))
  have hq_01 : ∀ t, 0 ≤ q t ∧ q t ≤ 1 := fun t ↦
    ⟨mul_nonneg (_root_.Real.smoothTransition.nonneg _) (_root_.Real.smoothTransition.nonneg _),
     (mul_le_of_le_one_left (_root_.Real.smoothTransition.nonneg _)
       (_root_.Real.smoothTransition.le_one _)).trans (_root_.Real.smoothTransition.le_one _)⟩
  have hq_nonpos : ∀ t ≤ 0, q t = 0 := fun t ht ↦ by
    dsimp only [q]
    rw [_root_.Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hδ_pos.le),
      zero_mul]
  have hq_one_le : ∀ t, 1 ≤ t → q t = 0 := fun t ht ↦ by
    dsimp only [q]
    have h0 : _root_.Real.smoothTransition ((1 - t) / δ) = 0 :=
      _root_.Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le)
    rw [h0, mul_zero]
  have hq_mid : ∀ t ∈ Set.Icc δ (1 - δ), q t = 1 := fun t ht ↦ by
    dsimp only [q]; rw [_root_.Real.smoothTransition.one_of_one_le ((one_le_div hδ_pos).mpr ht.1),
      _root_.Real.smoothTransition.one_of_one_le ((one_le_div hδ_pos).mpr (by linarith [ht.2])),
        mul_one]
  let h : ℝ → ℝ := fun t ↦ q (-t) - q t
  have hh_cd : ContDiff ℝ 2 h := (hq_cd.comp contDiff_neg).sub hq_cd
  have hh_odd : ∀ t, h (-t) = -h t := fun t ↦ by simp only [h, neg_neg]; ring
  have hh_abs : ∀ t, |h t| ≤ 1 := fun t ↦ by
    rcases le_or_gt 0 t with ht | ht
    · simp only [h, hq_nonpos (-t) (by linarith), zero_sub, abs_neg, abs_of_nonneg (hq_01 t).1]
      exact (hq_01 t).2
    · simp only [h, hq_nonpos t ht.le, sub_zero, abs_of_nonneg (hq_01 (-t)).1]; exact (hq_01 (-t)).2
  let v : ℝ → ℝ := fun x ↦ -∫ t in x..1, h t
  have hv_deriv : ∀ x, HasDerivAt v (h x) x := fun x ↦
    (intervalIntegral.integral_hasDerivAt_left (hh_cd.continuous.intervalIntegrable x 1)
      (hh_cd.continuous.stronglyMeasurableAtFilter _ _)
      hh_cd.continuous.continuousAt).fun_neg.congr_deriv (neg_neg _)
  have hv_cd : ContDiff ℝ 1 v := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hv_deriv x).differentiableAt, by simp, ?_⟩
    rw [show deriv v = h from funext fun x ↦ (hv_deriv x).deriv]
    exact contDiff_zero.mpr hh_cd.continuous
  have hv_even : ∀ x, v (-x) = v x := fun x ↦ by
    have hdiff : ∀ t, HasDerivAt (fun u ↦ v (-u) - v u) 0 t := fun t ↦
      (((hv_deriv (-t)).comp t (hasDerivAt_id t).neg).fun_sub (hv_deriv t)).congr_deriv
        (by simp [hh_odd t])
    have hct := is_const_of_deriv_eq_zero (fun u ↦ (hdiff u).differentiableAt)
      (fun u ↦ (hdiff u).deriv) x 0
    simp only [neg_zero, sub_self] at hct; exact sub_eq_zero.mp hct
  have hv_bound : ∀ x, 0 ≤ v x ∧ v x ≤ max 0 (1 - |x|) := fun x ↦ by
    have hpos_half : ∀ y : ℝ, 0 ≤ y → 0 ≤ v y ∧ v y ≤ max 0 (1 - y) := fun y hy ↦ by
      rcases le_or_gt 1 y with hy1 | hy1
      · have hc : Set.EqOn h (fun _ ↦ 0) (Set.uIcc y 1) := fun t ht ↦ by
          have ht1 : 1 ≤ t := by
            rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [h1]
          simp only [h, hq_nonpos (-t) (by linarith), hq_one_le t ht1, sub_zero]
        have hv0 : v y = 0 := by simp [v, intervalIntegral.integral_congr hc]
        rw [hv0]; exact ⟨le_rfl, le_max_left _ _⟩
      · have hv_eq : v y = ∫ t in y..1, q t := by
          simp only [v, ← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr fun t ht ↦ by
            rw [Set.uIcc_of_le hy1.le] at ht; simp [h, hq_nonpos (-t) (by linarith [ht.1])]
        rw [hv_eq]
        refine ⟨intervalIntegral.integral_nonneg hy1.le fun t _ ↦ (hq_01 t).1, ?_⟩
        calc ∫ t in y..1, q t ≤ ∫ _ in y..1, (1 : ℝ) :=
              intervalIntegral.integral_mono_on hy1.le (hq_cd.continuous.intervalIntegrable _ _)
                intervalIntegrable_const fun t _ ↦ (hq_01 t).2
          _ = 1 - y := by simp
          _ ≤ max 0 (1 - y) := le_max_right _ _
    rcases le_or_gt 0 x with hx | hx
    · simpa [abs_of_nonneg hx] using hpos_half x hx
    · rw [← hv_even x, abs_of_neg hx]; exact hpos_half (-x) (by linarith)
  have hv0 : v 0 = ∫ t in (0 : ℝ)..1, q t := by
    simp only [v, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht; simp [h, hq_nonpos (-t) (by linarith [ht.1])]
  have hv0_ge : 1 - 2 * δ ≤ v 0 := by
    rw [hv0]
    have h0δ : 0 ≤ ∫ t in (0 : ℝ)..δ, q t :=
      intervalIntegral.integral_nonneg hδ_pos.le fun t _ ↦ (hq_01 t).1
    have h1δ : 0 ≤ ∫ t in (1 - δ : ℝ)..1, q t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ (hq_01 t).1
    have hmid : ∫ t in δ..(1 - δ), q t = 1 - 2 * δ := by
      rw [intervalIntegral.integral_congr fun t ht ↦
        hq_mid t (by rwa [Set.uIcc_of_le (by linarith)] at ht)]; simp; ring
    have hs1 : (∫ t in (0 : ℝ)..1, q t) = (∫ t in (0 : ℝ)..δ, q t) + ∫ t in δ..1, q t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hq_cd.continuous.intervalIntegrable 0 δ) (hq_cd.continuous.intervalIntegrable δ 1)).symm
    have hs2 : (∫ t in δ..1, q t) = (∫ t in δ..(1 - δ), q t) + ∫ t in (1 - δ)..1, q t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hq_cd.continuous.intervalIntegrable δ (1 - δ))
        (hq_cd.continuous.intervalIntegrable (1 - δ) 1)).symm
    linarith
  exact ⟨v, hv_cd, fun x ↦ by rw [(hv_deriv x).deriv]; exact hh_abs x, hv_even, hv_bound, hv0_ge⟩

/-- Sharpness of the Landau–Hadamard constant `kolmogorovConst 1 2 = 2` within `C^∞(ℝ)`: for every
`c < kolmogorovConst 1 2`, there exists `f : ℝ → ℝ` with `ContDiff ℝ 2 f` and uniform bounds
`M₀, M₂ > 0` on `f` and `iteratedDeriv 2 f` violating `|iteratedDeriv 1 f 0| ^ 2 ≤ c * M₂ * M₀`. -/
theorem exists_contDiff_sharpness_kolmogorov_one_two {c : ℝ} (hc : c < kolmogorovConst 1 2) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ ∃ M₀ M₂ : ℝ, 0 < M₀ ∧ 0 < M₂ ∧
      (∀ t : ℝ, |f t| ≤ M₀) ∧ (∀ t : ℝ, |iteratedDeriv 2 f t| ≤ M₂) ∧
      c * M₂ * M₀ < |iteratedDeriv 1 f 0| ^ 2 := by
  rw [kolmogorovConst_one_two] at hc
  let δ : ℝ := if c ≤ 0 then 1 / 8 else min (1 / 8) ((2 - c) / 16)
  have hδ_pos : 0 < δ := by
    simp only [δ]; split_ifs with h; · norm_num
    exact lt_min (by norm_num) (div_pos (sub_pos.mpr hc) (by norm_num))
  have hδ_le : δ ≤ 1 / 8 := by simp only [δ]; split_ifs <;> [norm_num; exact min_le_left _ _]
  obtain ⟨v, hv_cd, hv_d1, hv_even, hv_bound, hv0_ge⟩ := exists_sharpness_vel hδ_pos hδ_le
  have hv_cont : Continuous v := hv_cd.continuous
  let f : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, v t
  have hf_deriv : ∀ x, HasDerivAt f (v x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hv_cont.intervalIntegrable 0 x)
      (hv_cont.stronglyMeasurableAtFilter _ _) hv_cont.continuousAt
  have hf_cd : ContDiff ℝ 2 f := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hf_deriv x).differentiableAt, by simp, ?_⟩
    rwa [show deriv f = v from funext fun x ↦ (hf_deriv x).deriv]
  have hf_b0 : ∀ t, |f t| ≤ 1 / 2 := fun t ↦ by
    have hf1 : f 1 ≤ 1 / 2 := by
      have hle : ∫ s in (0 : ℝ)..1, v s ≤ ∫ s in (0 : ℝ)..1, (1 - s) :=
        intervalIntegral.integral_mono_on zero_le_one (hv_cont.intervalIntegrable _ _)
          ((continuous_const.sub continuous_id).intervalIntegrable _ _) fun s hs ↦
            (hv_bound s).2.trans_eq (by
              rw [abs_of_nonneg hs.1]; exact max_eq_right (by linarith [hs.2]))
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ ↦ u - u ^ 2 / 2) (1 - x) x :=
        fun x _ ↦ (((hasDerivAt_id x).fun_sub ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv
          (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub continuous_id).intervalIntegrable _ _)] at hle
      linarith
    have hnonneg : ∀ y, 0 ≤ y → |f y| ≤ 1 / 2 := fun y hy ↦ by
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg hy fun s _ ↦ (hv_bound s).1)]
      rcases le_or_gt y 1 with hy1 | hy1
      · have hsp : (∫ s in (0 : ℝ)..1, v s) = (∫ s in (0 : ℝ)..y, v s) + ∫ s in y..1, v s :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hv_cont.intervalIntegrable 0 y) (hv_cont.intervalIntegrable y 1)).symm
        have hy1_nn : 0 ≤ ∫ s in y..1, v s :=
          intervalIntegral.integral_nonneg hy1 fun s _ ↦ (hv_bound s).1
        change f y ≤ 1 / 2; change f 1 = f y + ∫ s in y..1, v s at hsp; linarith
      · have hsp : (∫ s in (0 : ℝ)..y, v s) = (∫ s in (0 : ℝ)..1, v s) + ∫ s in (1 : ℝ)..y, v s :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hv_cont.intervalIntegrable 0 1) (hv_cont.intervalIntegrable 1 y)).symm
        have h0y : ∫ s in (1 : ℝ)..y, v s = 0 := by
          have hc : Set.EqOn v (fun _ ↦ 0) (Set.uIcc 1 y) := fun s hs ↦ by
            rw [Set.uIcc_of_le hy1.le] at hs; have hb := hv_bound s
            have hmax : max 0 (1 - |s|) = 0 := max_eq_left
              (by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.1])
            linarith [hb.1, hb.2]
          rw [intervalIntegral.integral_congr hc]; simp only [intervalIntegral.integral_zero]
        change f y ≤ 1 / 2; change f y = f 1 + ∫ s in (1 : ℝ)..y, v s at hsp; linarith
    rcases le_or_gt 0 t with ht | ht; · exact hnonneg t ht
    · have hdiff : ∀ u, HasDerivAt (fun s ↦ f (-s) + f s) 0 u := fun u ↦
        (((hf_deriv (-u)).comp u (hasDerivAt_id u).neg).fun_add (hf_deriv u)).congr_deriv
          (by simp [hv_even u])
      have hct := is_const_of_deriv_eq_zero (fun s ↦ (hdiff s).differentiableAt)
        (fun s ↦ (hdiff s).deriv) (-t) 0
      have hf0 : f 0 = 0 := by simp [f]
      simp only [neg_neg, neg_zero, hf0, add_zero] at hct
      rw [show f t = -f (-t) by linarith, abs_neg]; exact hnonneg (-t) (by linarith)
  have hf_b2 : ∀ t, |iteratedDeriv 2 f t| ≤ 1 := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv f = v from funext fun x ↦ (hf_deriv x).deriv]; exact hv_d1 t
  have hf_d1 : 1 - 2 * δ ≤ iteratedDeriv 1 f 0 := by
    rw [iteratedDeriv_one, (hf_deriv 0).deriv]; exact hv0_ge
  refine ⟨f, hf_cd, 1 / 2, 1, by norm_num, by norm_num, hf_b0, hf_b2, ?_⟩
  have h12 : (1 - 2 * δ) ^ 2 ≤ |iteratedDeriv 1 f 0| ^ 2 :=
    pow_le_pow_left₀ (by linarith) (hf_d1.trans (le_abs_self _)) 2
  have hcmp : c * 1 * (1 / 2) < (1 - 2 * δ) ^ 2 := by
    simp only [δ]; split_ifs with hc0
    · nlinarith
    · have h4δ : 4 * (min (1 / 8 : ℝ) ((2 - c) / 16)) ≤ (2 - c) / 4 := by
        linarith [min_le_right (1 / 8 : ℝ) ((2 - c) / 16)]
      nlinarith [sq_nonneg (min (1 / 8 : ℝ) ((2 - c) / 16))]
  linarith

end PaperLib.Real
