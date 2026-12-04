module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Order.Basic
public import PaperLib.Analysis.SemilinearEllipticSplitting.KwongRadialShot
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Kwong Shooting Partition for the Radial Ground-State ODE

Establishes the shooting partition $(1, \infty) = N \sqcup P \sqcup G$ for radial solutions
of $u'' + \frac{n}{r} u' - u + |u|^{q-1} u = 0$, openness and disjointness of $N$ and $P$,
characterization of $G$ (positive strictly decreasing decaying solutions), and exponential
decay on $G$.
-/

public section
noncomputable section

namespace TauCeti

open Filter Metric Set Topology

section KwongRadialODE

private def radialEnergy (n : ℕ) (q α r : ℝ) : ℝ :=
  (kwongRadialShotDeriv n q α r) ^ 2 / 2 + kwongRadialPot q (kwongRadialShot n q α r)

/-- Integrating-factor derivative for radial second-order ODEs:
$(r^n g')' = r^n (g'' + \frac{n}{r} g')$. -/
theorem kwong_pow_mul_deriv_hasDerivAt {n : ℕ} {g' a : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hg' : HasDerivAt g' (a r - (n : ℝ) * g' r / r) r) :
    HasDerivAt (fun s : ℝ ↦ s ^ n * g' s) (r ^ n * a r) r := by
  refine ((hasDerivAt_pow n r).mul hg').congr_deriv ?_
  cases n with
  | zero => simp
  | succ k =>
    have hpow : r ^ (k + 1) = r ^ k * r := pow_succ r k
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hdiv : (k + 1 : ℝ) * g' r / r * r = (k + 1 : ℝ) * g' r := div_mul_cancel₀ _ hr.ne'
    rw [hpow]
    linear_combination -r ^ k * hdiv

/-- Integrating-factor derivative $(r^n u')' = -r^n f(u)$ for `kwongRadialShot`. -/
theorem kwong_radialShot_mul_pow_hasDerivAt {n : ℕ} {q : ℝ} (hq : 1 < q) (α : ℝ) {r : ℝ}
    (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ s ^ n * kwongRadialShotDeriv n q α s)
      (-r ^ n * kwongRadialNonlin q (kwongRadialShot n q α r)) r := by
  have h := kwong_pow_mul_deriv_hasDerivAt (n := n)
    (a := fun s ↦ -kwongRadialNonlin q (kwongRadialShot n q α s)) hr
    (kwong_radialShotDeriv_hasDerivAt hq α hr)
  exact h.congr_deriv (by ring)

private lemma exists_gt_right_of_hasDerivAt_pos {f : ℝ → ℝ} {r₀ d : ℝ}
    (hd : HasDerivAt f d r₀) (hdpos : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo r₀ (r₀ + ε), f r₀ < f s := by
  have hev := (hasDerivAt_iff_tendsto_slope.mp hd).eventually (Ioi_mem_nhds hdpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hεpos, hε⟩ := hev
  refine ⟨ε, hεpos, fun s hs ↦ ?_⟩
  have hsl : 0 < slope f r₀ s := hε (by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2]) hs.1.ne'
  rw [slope_def_field] at hsl
  have hdiff : 0 < s - r₀ := sub_pos.mpr hs.1
  have hmul := mul_pos hsl hdiff
  rw [div_mul_cancel₀ _ hdiff.ne'] at hmul
  linarith

private lemma exists_lt_right_of_hasDerivAt_neg {f : ℝ → ℝ} {r₀ d : ℝ}
    (hd : HasDerivAt f d r₀) (hdneg : d < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo r₀ (r₀ + ε), f s < f r₀ := by
  obtain ⟨ε, hε, h⟩ := exists_gt_right_of_hasDerivAt_pos hd.neg (neg_pos.mpr hdneg)
  refine ⟨ε, hε, fun s hs ↦ ?_⟩
  have hlt := h s hs; dsimp only [Pi.neg_apply] at hlt; linarith

private lemma exists_lt_left_of_hasDerivAt_pos {f : ℝ → ℝ} {r₀ d : ℝ}
    (hd : HasDerivAt f d r₀) (hdpos : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo (r₀ - ε) r₀, f s < f r₀ := by
  have hev := (hasDerivAt_iff_tendsto_slope.mp hd).eventually (Ioi_mem_nhds hdpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hεpos, hε⟩ := hev
  refine ⟨ε, hεpos, fun s hs ↦ ?_⟩
  have hsl : 0 < slope f r₀ s := hε (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]; linarith [hs.1]) hs.2.ne
  rw [slope_def_field] at hsl
  have hdiff : s - r₀ < 0 := sub_neg.mpr hs.2
  have hmul := mul_neg_of_pos_of_neg hsl hdiff
  rw [div_mul_cancel₀ _ hdiff.ne] at hmul
  linarith

private lemma exists_gt_left_of_hasDerivAt_neg {f : ℝ → ℝ} {r₀ d : ℝ}
    (hd : HasDerivAt f d r₀) (hdneg : d < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo (r₀ - ε) r₀, f r₀ < f s := by
  obtain ⟨ε, hε, h⟩ := exists_lt_left_of_hasDerivAt_pos hd.neg (neg_pos.mpr hdneg)
  refine ⟨ε, hε, fun s hs ↦ ?_⟩
  have hlt := h s hs; dsimp only [Pi.neg_apply] at hlt; linarith

private lemma radialEnergy_hasDerivAt {n : ℕ} {q : ℝ} (hq : 1 < q) (α : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialEnergy n q α) (-(n : ℝ) * (kwongRadialShotDeriv n q α r) ^ 2 / r) r := by
  have hu := kwong_radialShot_hasDerivAt (n := n) hq α hr
  have hu' := kwong_radialShotDeriv_hasDerivAt (n := n) hq α hr
  have h1 : HasDerivAt (fun s ↦ (kwongRadialShotDeriv n q α s) ^ 2 / 2)
      (kwongRadialShotDeriv n q α r *
        (-kwongRadialNonlin q (kwongRadialShot n q α r) -
          (n : ℝ) * kwongRadialShotDeriv n q α r / r)) r :=
    ((hu'.pow 2).div_const 2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s ↦ kwongRadialPot q (kwongRadialShot n q α s))
      (kwongRadialNonlin q (kwongRadialShot n q α r) * kwongRadialShotDeriv n q α r) r :=
    (kwong_radialPot_hasDerivAt hq (kwongRadialShot n q α r)).comp r hu
  exact (h1.add h2).congr_deriv (by ring)

private lemma radialEnergy_antitoneOn {n : ℕ} {q : ℝ} (hq : 1 < q) (α : ℝ) :
    AntitoneOn (radialEnergy n q α) (Ici 0) := by
  have hcont : ContinuousOn (radialEnergy n q α) (Ici 0) := by
    have hpot_cont : Continuous (kwongRadialPot q) :=
      ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).div_const _).sub
        ((continuous_pow 2).div_const 2)
    exact (((kwong_radialShotDeriv_continuousOn hq α).pow 2).div_const 2).add
      (hpot_cont.comp_continuousOn (kwong_radialShot_continuousOn hq α))
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont ?_ ?_
  · intro r hr
    rw [interior_Ici, mem_Ioi] at hr
    exact (radialEnergy_hasDerivAt hq α hr).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Ici, mem_Ioi] at hr
    rw [(radialEnergy_hasDerivAt hq α hr).deriv, neg_mul, neg_div]
    have hnn : 0 ≤ (n : ℝ) * (kwongRadialShotDeriv n q α r) ^ 2 / r := by positivity
    linarith

private lemma radialPot_neg_of_mem_Ioc {q t : ℝ} (hq : 1 < q) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    kwongRadialPot q t < 0 := by
  rw [kwong_radialPot_def]
  rw [abs_of_pos ht0]
  have hle : t ^ (q + 1) ≤ t ^ 2 := by
    rw [show t ^ (q + 1) = t ^ (q - 1) * t ^ (2 : ℝ) by
      rw [← Real.rpow_add ht0]; congr 1; ring, Real.rpow_two]
    have h1 : t ^ (q - 1) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by linarith)
    nlinarith [sq_nonneg t]
  have hdiv : t ^ 2 / (q + 1) < t ^ 2 / 2 :=
    div_lt_div_of_pos_left (sq_pos_of_pos ht0) zero_lt_two (by linarith)
  have h1 : t ^ (q + 1) / (q + 1) ≤ t ^ 2 / (q + 1) :=
    div_le_div_of_nonneg_right hle (by linarith)
  linarith

/-- Two-sided Gronwall uniqueness on $[a, b]$: if $y(r_0) = y'(r_0) = 0$ and
$|y''| \le M (|y| + |y'|)$, then $y \equiv y' \equiv 0$ on $[a, b]$. -/
theorem kwong_gronwall_zero_of_ode {y y' y'' : ℝ → ℝ} {a b r₀ M : ℝ}
    (ha : a ≤ r₀) (hb : r₀ ≤ b) (hM : 0 ≤ M)
    (hy_cont : ContinuousOn y (Icc a b)) (hy'_cont : ContinuousOn y' (Icc a b))
    (hdy : ∀ r ∈ Ioo a b, HasDerivAt y (y' r) r)
    (hdy' : ∀ r ∈ Ioo a b, HasDerivAt y' (y'' r) r)
    (hbd : ∀ r ∈ Ioo a b, |y'' r| ≤ M * (|y r| + |y' r|))
    (hy0 : y r₀ = 0) (hy'0 : y' r₀ = 0) :
    ∀ r ∈ Icc a b, y r = 0 ∧ y' r = 0 := by
  let H : ℝ → ℝ := fun r ↦ (y r) ^ 2 + (y' r) ^ 2
  let K : ℝ := 3 * M + 1
  have hH_nn : ∀ r, 0 ≤ H r := fun r ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hH_r0 : H r₀ = 0 := by dsimp only [H]; rw [hy0, hy'0]; ring
  have hH_cont : ContinuousOn H (Icc a b) := (hy_cont.pow 2).add (hy'_cont.pow 2)
  have hH_deriv : ∀ r ∈ Ioo a b, HasDerivAt H (2 * y r * y' r + 2 * y' r * y'' r) r := fun r hr ↦
    (((hdy r hr).pow 2).add ((hdy' r hr).pow 2)).congr_deriv (by ring)
  have hH_ineq : ∀ r ∈ Ioo a b, |2 * y r * y' r + 2 * y' r * y'' r| ≤ K * H r := fun r hr ↦ by
    have h1 : |2 * y r * y' r| ≤ (y r) ^ 2 + (y' r) ^ 2 := by
      have : |2 * y r * y' r| = 2 * |y r| * |y' r| := by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
      rw [this]; nlinarith [sq_nonneg (|y r| - |y' r|), sq_abs (y r), sq_abs (y' r)]
    have h2 : |2 * y' r * y'' r| ≤ 3 * M * ((y r) ^ 2 + (y' r) ^ 2) := by
      have hmul : |2 * y' r * y'' r| = 2 * |y' r| * |y'' r| := by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
      rw [hmul]
      have h3 := mul_le_mul_of_nonneg_left (hbd r hr) (show 0 ≤ 2 * |y' r| by positivity)
      have h4 : 2 * |y' r| * (|y r| + |y' r|) ≤ 3 * ((y r) ^ 2 + (y' r) ^ 2) := by
        nlinarith [sq_nonneg (|y r| - |y' r|), sq_abs (y r), sq_abs (y' r)]
      calc 2 * |y' r| * |y'' r| ≤ 2 * |y' r| * (M * (|y r| + |y' r|)) := h3
        _ = M * (2 * |y' r| * (|y r| + |y' r|)) := by ring
        _ ≤ M * (3 * ((y r) ^ 2 + (y' r) ^ 2)) := mul_le_mul_of_nonneg_left h4 hM
        _ = 3 * M * ((y r) ^ 2 + (y' r) ^ 2) := by ring
    calc |2 * y r * y' r + 2 * y' r * y'' r|
        ≤ |2 * y r * y' r| + |2 * y' r * y'' r| := abs_add_le _ _
      _ ≤ ((y r) ^ 2 + (y' r) ^ 2) + 3 * M * ((y r) ^ 2 + (y' r) ^ 2) := add_le_add h1 h2
      _ = K * H r := by dsimp only [K, H]; ring
  have hright : ∀ r ∈ Icc r₀ b, H r = 0 := fun r hr ↦ by
    let F : ℝ → ℝ := fun s ↦ Real.exp (-K * s) * H s
    have hF_anti : AntitoneOn F (Icc r₀ b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc r₀ b)
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          (hH_cont.mono (Icc_subset_Icc_left ha))) ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        have hs' : s ∈ Ioo a b := ⟨lt_of_le_of_lt ha hs.1, hs.2⟩
        have hd1 : HasDerivAt (fun t ↦ Real.exp (-K * t)) (-K * Real.exp (-K * s)) s :=
          (((hasDerivAt_id s).const_mul (-K)).exp).congr_deriv (by simp only [id_eq]; ring)
        exact (hd1.mul (hH_deriv s hs')).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs' : s ∈ Ioo a b := ⟨lt_of_le_of_lt ha hs.1, hs.2⟩
        have hd1 : HasDerivAt (fun t ↦ Real.exp (-K * t)) (-K * Real.exp (-K * s)) s :=
          (((hasDerivAt_id s).const_mul (-K)).exp).congr_deriv (by simp only [id_eq]; ring)
        have hF_d : HasDerivAt F
            ((-K * Real.exp (-K * s)) * H s +
              Real.exp (-K * s) * (2 * y s * y' s + 2 * y' s * y'' s)) s :=
          hd1.mul (hH_deriv s hs')
        rw [hF_d.deriv]
        have hle := (abs_le.mp (hH_ineq s hs')).2
        have hexp : 0 < Real.exp (-K * s) := Real.exp_pos _
        nlinarith
    have hFr : F r ≤ F r₀ := hF_anti ⟨le_rfl, hb⟩ hr hr.1
    dsimp only [F] at hFr
    rw [hH_r0, mul_zero] at hFr
    have hnn := mul_nonneg (Real.exp_pos (-K * r)).le (hH_nn r)
    exact (mul_eq_zero.mp (le_antisymm hFr hnn)).resolve_left (Real.exp_pos _).ne'
  have hleft : ∀ r ∈ Icc a r₀, H r = 0 := fun r hr ↦ by
    let G : ℝ → ℝ := fun s ↦ Real.exp (K * s) * H s
    have hG_mono : MonotoneOn G (Icc a r₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a r₀)
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          (hH_cont.mono (Icc_subset_Icc_right hb))) ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        have hs' : s ∈ Ioo a b := ⟨hs.1, lt_of_lt_of_le hs.2 hb⟩
        have hd1 : HasDerivAt (fun t ↦ Real.exp (K * t)) (K * Real.exp (K * s)) s :=
          (((hasDerivAt_id s).const_mul K).exp).congr_deriv (by simp only [id_eq]; ring)
        exact (hd1.mul (hH_deriv s hs')).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs' : s ∈ Ioo a b := ⟨hs.1, lt_of_lt_of_le hs.2 hb⟩
        have hd1 : HasDerivAt (fun t ↦ Real.exp (K * t)) (K * Real.exp (K * s)) s :=
          (((hasDerivAt_id s).const_mul K).exp).congr_deriv (by simp only [id_eq]; ring)
        have hG_d : HasDerivAt G
            ((K * Real.exp (K * s)) * H s +
              Real.exp (K * s) * (2 * y s * y' s + 2 * y' s * y'' s)) s :=
          hd1.mul (hH_deriv s hs')
        rw [hG_d.deriv]
        have hge := (abs_le.mp (hH_ineq s hs')).1
        have hexp : 0 < Real.exp (K * s) := Real.exp_pos _
        nlinarith
    have hGr : G r ≤ G r₀ := hG_mono hr ⟨ha, le_rfl⟩ hr.2
    dsimp only [G] at hGr
    rw [hH_r0, mul_zero] at hGr
    have hnn := mul_nonneg (Real.exp_pos (K * r)).le (hH_nn r)
    exact (mul_eq_zero.mp (le_antisymm hGr hnn)).resolve_left (Real.exp_pos _).ne'
  intro r hr
  have hHr : H r = 0 := by
    rcases le_total r r₀ with hle | hge
    · exact hleft r ⟨hr.1, hle⟩
    · exact hright r ⟨hge, hr.2⟩
  dsimp only [H] at hHr
  exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (y r), sq_nonneg (y' r)]),
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (y r), sq_nonneg (y' r)])⟩

private lemma abs_nat_mul_div_le {n : ℕ} {a s v : ℝ} (ha : 0 < a) (has : a ≤ s) :
    |(n : ℝ) * v / s| ≤ ((n : ℝ) / a) * |v| := by
  have hspos : 0 < s := lt_of_lt_of_le ha has
  rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos hspos,
    mul_div_right_comm]
  have hdiv : (n : ℝ) / s ≤ (n : ℝ) / a := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact div_le_div_of_nonneg_left (by positivity) ha has
  exact mul_le_mul_of_nonneg_right hdiv (abs_nonneg v)

private lemma radialShot_eq_zero_of_zero_deriv {n : ℕ} {q α r₀ : ℝ} (hq : 1 < q) (hr₀ : 0 < r₀)
    (hu0 : kwongRadialShot n q α r₀ = 0) (hu'0 : kwongRadialShotDeriv n q α r₀ = 0) :
    α = 0 := by
  let u := kwongRadialShot n q α
  let u' := kwongRadialShotDeriv n q α
  have hu_eq : ∀ a : ℝ, 0 < a → a ≤ r₀ → u a = 0 := fun a ha har ↦ by
    have hsub : Icc a r₀ ⊆ Ici (0 : ℝ) := fun s hs ↦ le_trans ha.le hs.1
    obtain ⟨tM, _, htM⟩ := (isCompact_Icc (a := a) (b := r₀)).exists_isMaxOn
      (nonempty_Icc.mpr har) ((kwong_radialShot_continuousOn (n := n) hq α).mono hsub).abs
    let B : ℝ := max |u tM| 1
    let M : ℝ := (B ^ (q - 1) + 1) + (n : ℝ) / a
    have hM : 0 ≤ M := by dsimp only [M, B]; positivity
    have hzero := kwong_gronwall_zero_of_ode (y := u) (y' := u')
      (y'' := fun s ↦ -kwongRadialNonlin q (u s) - (n : ℝ) * u' s / s)
      har le_rfl hM
      ((kwong_radialShot_continuousOn hq α).mono hsub)
      ((kwong_radialShotDeriv_continuousOn hq α).mono hsub)
      (fun s hs ↦ kwong_radialShot_hasDerivAt hq α (lt_of_lt_of_le ha hs.1.le))
      (fun s hs ↦ kwong_radialShotDeriv_hasDerivAt hq α (lt_of_lt_of_le ha hs.1.le))
      (fun s hs ↦ by
        have hus : |u s| ≤ B := (htM ⟨hs.1.le, hs.2.le⟩).trans (le_max_left _ _)
        have hf : |kwongRadialNonlin q (u s)| ≤ (B ^ (q - 1) + 1) * |u s| := by
          rw [kwong_radialNonlin_def]
          have hpow : |u s| ^ (q - 1) ≤ B ^ (q - 1) :=
            Real.rpow_le_rpow (abs_nonneg _) hus (by linarith)
          calc |(|u s| ^ (q - 1) * u s - u s)|
              ≤ |(|u s| ^ (q - 1) * u s)| + |u s| := abs_sub _ _
            _ = |u s| ^ (q - 1) * |u s| + |u s| := by
              rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
            _ ≤ B ^ (q - 1) * |u s| + |u s| := by gcongr
            _ = (B ^ (q - 1) + 1) * |u s| := by ring
        have hdiv : |(n : ℝ) * u' s / s| ≤ ((n : ℝ) / a) * |u' s| :=
          abs_nat_mul_div_le ha hs.1.le
        calc |-kwongRadialNonlin q (u s) - (n : ℝ) * u' s / s|
            ≤ |-kwongRadialNonlin q (u s)| + |(n : ℝ) * u' s / s| := abs_sub _ _
          _ = |kwongRadialNonlin q (u s)| + |(n : ℝ) * u' s / s| := by rw [abs_neg]
          _ ≤ (B ^ (q - 1) + 1) * |u s| + ((n : ℝ) / a) * |u' s| := add_le_add hf hdiv
          _ ≤ M * (|u s| + |u' s|) := by
            dsimp only [M]; nlinarith [abs_nonneg (u s), abs_nonneg (u' s),
              show 0 ≤ B ^ (q - 1) + 1 by dsimp only [B]; positivity,
              show 0 ≤ (n : ℝ) / a by positivity])
      hu0 hu'0
    exact (hzero a ⟨le_rfl, har⟩).1
  have hlim : Tendsto u (𝓝[>] 0) (𝓝 α) := by
    rw [← kwong_radialShot_zero (n := n) hq α]
    exact ((kwong_radialShot_continuousOn (n := n) hq α) 0 (mem_Ici.mpr le_rfl)).mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hlim0 : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr₀] with a ha
    exact (hu_eq a ha.1 ha.2.le).symm
  exact tendsto_nhds_unique hlim hlim0

private lemma radialShot_eq_one_of_one_deriv {n : ℕ} {q α r₀ : ℝ} (hq : 1 < q) (hr₀ : 0 < r₀)
    (hu1 : kwongRadialShot n q α r₀ = 1) (hu'0 : kwongRadialShotDeriv n q α r₀ = 0) :
    α = 1 := by
  let u := kwongRadialShot n q α
  let u' := kwongRadialShotDeriv n q α
  have hu_eq : ∀ a : ℝ, 0 < a → a ≤ r₀ → u a = 1 := fun a ha har ↦ by
    have hsub : Icc a r₀ ⊆ Ici (0 : ℝ) := fun s hs ↦ le_trans ha.le hs.1
    obtain ⟨tM, _, htM⟩ := (isCompact_Icc (a := a) (b := r₀)).exists_isMaxOn
      (nonempty_Icc.mpr har) ((kwong_radialShot_continuousOn (n := n) hq α).mono hsub).abs
    let B : ℝ := max |u tM| 1
    let L : ℝ := q * B ^ (q - 1) + 1
    let M : ℝ := L + (n : ℝ) / a
    have hM : 0 ≤ M := by dsimp only [M, L, B]; positivity
    have hzero := kwong_gronwall_zero_of_ode (y := fun s ↦ u s - 1) (y' := u')
      (y'' := fun s ↦ -kwongRadialNonlin q (u s) - (n : ℝ) * u' s / s)
      har le_rfl hM
      (((kwong_radialShot_continuousOn hq α).mono hsub).sub continuousOn_const)
      ((kwong_radialShotDeriv_continuousOn hq α).mono hsub)
      (fun s hs ↦ ((kwong_radialShot_hasDerivAt hq α (lt_of_lt_of_le ha hs.1.le)).sub_const 1))
      (fun s hs ↦ kwong_radialShotDeriv_hasDerivAt hq α (lt_of_lt_of_le ha hs.1.le))
      (fun s hs ↦ by
        have hus : |u s| ≤ B := (htM ⟨hs.1.le, hs.2.le⟩).trans (le_max_left _ _)
        have h1B : |(1 : ℝ)| ≤ B := by rw [abs_one]; exact le_max_right _ _
        have hf : |kwongRadialNonlin q (u s)| ≤ L * |u s - 1| := by
          have hf1 : kwongRadialNonlin q 1 = 0 := by
            rw [kwong_radialNonlin_pos zero_lt_one, Real.one_rpow, sub_self]
          rw [← sub_zero (kwongRadialNonlin q (u s)), ← hf1]
          have hlip : ∀ x y : ℝ, |x| ≤ B → |y| ≤ B →
              |kwongRadialNonlin q x - kwongRadialNonlin q y| ≤ L * |x - y| := fun x y hx hy ↦ by
            have hconv : Convex ℝ (Icc (-B) B) := convex_Icc (-B) B
            have hnorm : ∀ t ∈ Icc (-B) B, ‖kwongRadialNonlinDeriv q t‖ ≤ L := fun t ht ↦ by
              rw [Real.norm_eq_abs, kwong_radialNonlinDeriv_def]; dsimp only [L]
              have htB : |t| ≤ B := abs_le.mpr ht
              have hp : |t| ^ (q - 1) ≤ B ^ (q - 1) :=
                Real.rpow_le_rpow (abs_nonneg _) htB (by linarith)
              calc |q * |t| ^ (q - 1) - 1| ≤ |q * |t| ^ (q - 1)| + 1 := by
                    simpa only [abs_one] using abs_sub (q * |t| ^ (q - 1)) 1
                _ = q * |t| ^ (q - 1) + 1 := by
                  rw [abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) _))]
                _ ≤ q * B ^ (q - 1) + 1 := by gcongr
            have hbd_lip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
              (f := kwongRadialNonlin q) (f' := kwongRadialNonlinDeriv q) (s := Icc (-B) B)
              (fun t _ ↦ (kwong_radialNonlin_hasDerivAt hq t).hasDerivWithinAt)
              hnorm hconv (abs_le.mp hy) (abs_le.mp hx)
            simpa only [Real.norm_eq_abs] using hbd_lip
          exact hlip (u s) 1 hus h1B
        have hdiv : |(n : ℝ) * u' s / s| ≤ ((n : ℝ) / a) * |u' s| :=
          abs_nat_mul_div_le ha hs.1.le
        calc |-kwongRadialNonlin q (u s) - (n : ℝ) * u' s / s|
            ≤ |-kwongRadialNonlin q (u s)| + |(n : ℝ) * u' s / s| := abs_sub _ _
          _ = |kwongRadialNonlin q (u s)| + |(n : ℝ) * u' s / s| := by rw [abs_neg]
          _ ≤ L * |u s - 1| + ((n : ℝ) / a) * |u' s| := add_le_add hf hdiv
          _ ≤ M * (|u s - 1| + |u' s|) := by
            dsimp only [M]; nlinarith [abs_nonneg (u s - 1), abs_nonneg (u' s),
              show 0 ≤ L by dsimp only [L, B]; positivity,
              show 0 ≤ (n : ℝ) / a by positivity])
      (sub_eq_zero.mpr hu1) hu'0
    exact sub_eq_zero.mp (hzero a ⟨le_rfl, har⟩).1
  have hlim : Tendsto u (𝓝[>] 0) (𝓝 α) := by
    rw [← kwong_radialShot_zero (n := n) hq α]
    exact ((kwong_radialShot_continuousOn (n := n) hq α) 0 (mem_Ici.mpr le_rfl)).mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hlim1 : Tendsto u (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr₀] with a ha
    exact (hu_eq a ha.1 ha.2.le).symm
  exact tendsto_nhds_unique hlim hlim1

private lemma radialShotDeriv_neg_near_zero {n : ℕ} {q α : ℝ} (hq : 1 < q) (hα : 1 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0 : ℝ) δ, kwongRadialShotDeriv n q α r < 0 := by
  let f := fun r ↦ kwongRadialNonlin q (kwongRadialShot n q α r)
  have hf0 : 0 < f 0 := by
    dsimp only [f]
    rw [kwong_radialShot_zero hq α, kwong_radialNonlin_pos (by linarith)]
    have hpow : α < α ^ q := by
      calc α = α ^ (1 : ℝ) := (Real.rpow_one α).symm
        _ < α ^ q := Real.rpow_lt_rpow_of_exponent_lt hα hq
    linarith
  have hf_cont : ContinuousWithinAt f (Ici 0) 0 :=
    ((kwong_radialNonlin_continuous hq).continuousAt).comp_continuousWithinAt
      ((kwong_radialShot_continuousOn hq α) 0 (mem_Ici.mpr le_rfl))
  have hev := hf_cont.eventually (Ioi_mem_nhds hf0)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := hev
  refine ⟨δ, hδpos, fun r hr ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ s ^ n * kwongRadialShotDeriv n q α s
  have hg_cont : ContinuousOn g (Icc 0 r) :=
    ((continuous_pow n).continuousOn).mul
      ((kwong_radialShotDeriv_continuousOn hq α).mono (fun s hs ↦ hs.1))
  have hg_anti : StrictAntiOn g (Icc 0 r) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 r) hg_cont fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(kwong_radialShot_mul_pow_hasDerivAt hq α hs.1).deriv]
    have hfs : 0 < f s := hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact lt_trans hs.2 hr.2) hs.1.le
    have hspos : 0 < s ^ n := pow_pos hs.1 n
    dsimp only [f] at hfs; nlinarith
  have hlt : g r < g 0 := hg_anti ⟨le_rfl, hr.1.le⟩ ⟨hr.1.le, le_rfl⟩ hr.1
  have hg0 : g 0 = 0 := by dsimp only [g]; rw [kwong_radialShotDeriv_zero hq α, mul_zero]
  rw [hg0] at hlt
  exact (mul_neg_iff.mp hlt).resolve_right (fun h ↦ not_lt_of_ge (pow_pos hr.1 n).le h.1) |>.2

/-! ### Shooting Partition of $(1, \infty)$ -/

/-- Shooting set $N$: initial values $\alpha > 1$ whose radial solution crosses $0$. -/
@[expose] def kwongNset (n : ℕ) (q : ℝ) : Set ℝ :=
  {α | 1 < α ∧ ∃ r : ℝ, 0 < r ∧ kwongRadialShot n q α r < 0}

/-- Shooting set $P$: initial values $\alpha > 1$ whose radial solution turns upward while
positive. -/
@[expose] def kwongPset (n : ℕ) (q : ℝ) : Set ℝ :=
  {α | 1 < α ∧ ∃ r : ℝ, 0 < r ∧ 0 < kwongRadialShotDeriv n q α r ∧
    ∀ s ∈ Icc (0 : ℝ) r, 0 < kwongRadialShot n q α s}

/-- Shooting set $G$: initial values $\alpha > 1$ yielding positive strictly decreasing decaying
solutions. -/
@[expose] def kwongGset (n : ℕ) (q : ℝ) : Set ℝ :=
  {α | 1 < α ∧ (∀ r : ℝ, 0 ≤ r → 0 < kwongRadialShot n q α r) ∧
    (∀ r : ℝ, 0 < r → kwongRadialShotDeriv n q α r < 0) ∧
    Tendsto (kwongRadialShot n q α) atTop (𝓝 0)}

/-- Zero does not belong to `kwongGset n q`. -/
@[simp] theorem zero_notMem_kwongGset (n : ℕ) (q : ℝ) : (0 : ℝ) ∉ kwongGset n q :=
  fun h ↦ by linarith [h.1]

/-- The crossing set `kwongNset n q` is open. -/
theorem kwong_Nset_isOpen {n : ℕ} {q : ℝ} (hq : 1 < q) : IsOpen (kwongNset n q) := by
  rw [Metric.isOpen_iff]
  intro α hα
  obtain ⟨hα1, r, hr, hur⟩ := hα
  obtain ⟨C, hCpos, hLip⟩ := kwong_radialShot_lipschitz (n := n) hq (|α| + 1) r hr
  let ε : ℝ := min (min (α - 1) 1) ((-kwongRadialShot n q α r) / (2 * C))
  have hεpos : 0 < ε := by
    dsimp only [ε]
    exact lt_min (lt_min (by linarith) zero_lt_one) (div_pos (by linarith) (by positivity))
  refine ⟨ε, hεpos, fun β hβ ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hβ
  have h1 : |β - α| < α - 1 := lt_of_lt_of_le hβ ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : |β - α| < 1 := lt_of_lt_of_le hβ ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : |β - α| < (-kwongRadialShot n q α r) / (2 * C) :=
    lt_of_lt_of_le hβ (min_le_right _ _)
  have hαA : |α| ≤ |α| + 1 := by linarith
  have hβA : |β| ≤ |α| + 1 := by
    calc |β| = |(β - α) + α| := by ring_nf
      _ ≤ |β - α| + |α| := abs_add_le _ _
      _ ≤ 1 + |α| := by linarith
      _ = |α| + 1 := by ring
  have hdiff := (hLip β α hβA hαA r ⟨hr.le, le_rfl⟩).1
  have hbound : C * |β - α| < -kwongRadialShot n q α r / 2 := by
    have := mul_lt_mul_of_pos_left h3 hCpos
    field_simp [hCpos.ne'] at this ⊢; linarith
  refine ⟨by linarith [(abs_lt.mp h1).1], r, hr, ?_⟩
  linarith [(abs_le.mp hdiff).2]

/-- The positive-turning set `kwongPset n q` is open. -/
theorem kwong_Pset_isOpen {n : ℕ} {q : ℝ} (hq : 1 < q) : IsOpen (kwongPset n q) := by
  rw [Metric.isOpen_iff]
  intro α hα
  obtain ⟨hα1, r, hr, hu'r, hupos⟩ := hα
  obtain ⟨tm, htm, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := r)).exists_isMinOn
    (nonempty_Icc.mpr hr.le)
    ((kwong_radialShot_continuousOn (n := n) hq α).mono (fun s hs ↦ hs.1))
  let m : ℝ := kwongRadialShot n q α tm
  have hmpos : 0 < m := hupos tm htm
  obtain ⟨C, hCpos, hLip⟩ := kwong_radialShot_lipschitz (n := n) hq (|α| + 1) r hr
  let ε : ℝ := min (min (α - 1) 1) (min (m / (2 * C)) (kwongRadialShotDeriv n q α r / (2 * C)))
  have hεpos : 0 < ε := by
    dsimp only [ε]
    exact lt_min (lt_min (by linarith) zero_lt_one)
      (lt_min (div_pos hmpos (by positivity)) (div_pos hu'r (by positivity)))
  refine ⟨ε, hεpos, fun β hβ ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hβ
  have h1 : |β - α| < α - 1 := lt_of_lt_of_le hβ ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : |β - α| < 1 := lt_of_lt_of_le hβ ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : |β - α| < m / (2 * C) :=
    lt_of_lt_of_le hβ ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : |β - α| < kwongRadialShotDeriv n q α r / (2 * C) :=
    lt_of_lt_of_le hβ ((min_le_right _ _).trans (min_le_right _ _))
  have hαA : |α| ≤ |α| + 1 := by linarith
  have hβA : |β| ≤ |α| + 1 := by
    calc |β| = |(β - α) + α| := by ring_nf
      _ ≤ |β - α| + |α| := abs_add_le _ _
      _ ≤ 1 + |α| := by linarith
      _ = |α| + 1 := by ring
  refine ⟨by linarith [(abs_lt.mp h1).1], r, hr, ?_, fun s hs ↦ ?_⟩
  · have hdiff := (hLip β α hβA hαA r ⟨hr.le, le_rfl⟩).2
    have hbd : C * |β - α| < kwongRadialShotDeriv n q α r / 2 := by
      have := mul_lt_mul_of_pos_left h4 hCpos
      field_simp [hCpos.ne'] at this ⊢; linarith
    linarith [(abs_le.mp hdiff).1]
  · have hdiff := (hLip β α hβA hαA s hs).1
    have hbd : C * |β - α| < m / 2 := by
      have := mul_lt_mul_of_pos_left h3 hCpos
      field_simp [hCpos.ne'] at this ⊢; linarith
    have hms : m ≤ kwongRadialShot n q α s := hmin hs
    linarith [(abs_le.mp hdiff).1]

/-- Disjointness of `kwongNset n q` and `kwongPset n q` via energy monotonicity. -/
theorem kwong_Nset_disjoint_Pset {n : ℕ} {q α : ℝ} (hq : 1 < q)
    (hN : α ∈ kwongNset n q) (hP : α ∈ kwongPset n q) : False := by
  obtain ⟨hα1, r₂, hr₂, hu₂⟩ := hN
  obtain ⟨_, r₁, hr₁, hu'₁, hupos₁⟩ := hP
  obtain ⟨δ, hδpos, hneg⟩ := radialShotDeriv_neg_near_zero (n := n) hq hα1
  let S : Set ℝ := {r ∈ Ioc (0 : ℝ) r₁ | 0 ≤ kwongRadialShotDeriv n q α r}
  have hSne : S.Nonempty := ⟨r₁, ⟨hr₁, le_rfl⟩, hu'₁.le⟩
  have hSbdd : BddBelow S := ⟨0, fun _ hr ↦ hr.1.1.le⟩
  let r₀ : ℝ := sInf S
  have hr₀_ge : min δ r₁ ≤ r₀ := by
    refine le_csInf hSne fun r hr ↦ ?_
    by_contra hlt; push Not at hlt
    have hneg_r := hneg r ⟨hr.1.1, lt_of_lt_of_le hlt (min_le_left _ _)⟩
    linarith [hr.2]
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (lt_min hδpos hr₁) hr₀_ge
  have hr₀_le : r₀ ≤ r₁ := csInf_le hSbdd ⟨⟨hr₁, le_rfl⟩, hu'₁.le⟩
  have hu'r₀_nn : 0 ≤ kwongRadialShotDeriv n q α r₀ := by
    by_contra hlt; push Not at hlt
    have hev := ((kwong_radialShotDeriv_continuousOn (n := n) hq α).continuousAt
      (Ici_mem_nhds hr₀_pos)).eventually (Iio_mem_nhds hlt)
    obtain ⟨ε, hεpos, hε⟩ := Metric.eventually_nhds_iff.mp hev
    obtain ⟨r, hrS, hrr⟩ := Real.lt_sInf_add_pos hSne hεpos
    have hge : r₀ ≤ r := csInf_le hSbdd hrS
    have hlt_r : kwongRadialShotDeriv n q α r < 0 := hε (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]; linarith)
    linarith [hrS.2]
  have hu'r₀_np : kwongRadialShotDeriv n q α r₀ ≤ 0 := by
    by_contra hgt; push Not at hgt
    have hev := ((kwong_radialShotDeriv_continuousOn (n := n) hq α).continuousAt
      (Ici_mem_nhds hr₀_pos)).eventually (Ioi_mem_nhds hgt)
    obtain ⟨ε, hεpos, hε⟩ := Metric.eventually_nhds_iff.mp hev
    let r' : ℝ := r₀ - min (ε / 2) (r₀ / 2)
    have hr'pos : 0 < r' := by dsimp only [r']; linarith [min_le_right (ε / 2) (r₀ / 2)]
    have hr'lt : r' < r₀ := by
      dsimp only [r']; linarith [lt_min (half_pos hεpos) (half_pos hr₀_pos)]
    have hgt' : 0 < kwongRadialShotDeriv n q α r' := hε (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr'lt)]
      dsimp only [r']; linarith [min_le_left (ε / 2) (r₀ / 2)])
    have hmem : r' ∈ S := ⟨⟨hr'pos, hr'lt.le.trans hr₀_le⟩, hgt'.le⟩
    exact not_lt_of_ge (csInf_le hSbdd hmem) hr'lt
  have hu'r₀ : kwongRadialShotDeriv n q α r₀ = 0 := le_antisymm hu'r₀_np hu'r₀_nn
  have hur₀_pos : 0 < kwongRadialShot n q α r₀ := hupos₁ r₀ ⟨hr₀_pos.le, hr₀_le⟩
  have hur₀_le1 : kwongRadialShot n q α r₀ ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hfpos : 0 < kwongRadialNonlin q (kwongRadialShot n q α r₀) := by
      rw [kwong_radialNonlin_pos hur₀_pos]
      have : kwongRadialShot n q α r₀ < kwongRadialShot n q α r₀ ^ q := by
        calc kwongRadialShot n q α r₀ = kwongRadialShot n q α r₀ ^ (1 : ℝ) :=
              (Real.rpow_one _).symm
          _ < kwongRadialShot n q α r₀ ^ q := Real.rpow_lt_rpow_of_exponent_lt hgt hq
      linarith
    have hd := kwong_radialShotDeriv_hasDerivAt (n := n) hq α hr₀_pos
    rw [hu'r₀, mul_zero, zero_div, sub_zero] at hd
    obtain ⟨ε, hεpos, hε⟩ := exists_gt_left_of_hasDerivAt_neg hd (by linarith)
    let r' : ℝ := r₀ - min (ε / 2) (r₀ / 2)
    have hr'pos : 0 < r' := by dsimp only [r']; linarith [min_le_right (ε / 2) (r₀ / 2)]
    have hr'lt : r' < r₀ := by
      dsimp only [r']; linarith [lt_min (half_pos hεpos) (half_pos hr₀_pos)]
    have hpos' : 0 < kwongRadialShotDeriv n q α r' := by
      have hgt' := hε r' ⟨by dsimp only [r']; linarith [min_le_left (ε / 2) (r₀ / 2)], hr'lt⟩
      linarith
    exact not_lt_of_ge (csInf_le hSbdd ⟨⟨hr'pos, hr'lt.le.trans hr₀_le⟩, hpos'.le⟩) hr'lt
  have hE₀ : radialEnergy n q α r₀ < 0 := by
    dsimp only [radialEnergy]; rw [hu'r₀]; simp only [sq, mul_zero, zero_div, zero_add]
    exact radialPot_neg_of_mem_Ioc hq hur₀_pos hur₀_le1
  have hr₀_lt_r₂ : r₀ < r₂ := by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (hupos₁ r₂ ⟨hr₂.le, hle.trans hr₀_le⟩).le hu₂
  have h0mem : (0 : ℝ) ∈ Icc (kwongRadialShot n q α r₂) (kwongRadialShot n q α r₀) :=
    ⟨hu₂.le, hur₀_pos.le⟩
  obtain ⟨r₃, hr₃, hur₃⟩ := intermediate_value_Icc' hr₀_lt_r₂.le
    ((kwong_radialShot_continuousOn (n := n) hq α).mono
      (fun s hs ↦ le_trans hr₀_pos.le hs.1)) h0mem
  have hE₃_nn : 0 ≤ radialEnergy n q α r₃ := by
    dsimp only [radialEnergy]
    rw [hur₃]; rw [kwong_radialPot_def]
    rw [abs_zero, Real.zero_rpow (by linarith : q + 1 ≠ 0)]; norm_num; positivity
  have hE₃_le : radialEnergy n q α r₃ ≤ radialEnergy n q α r₀ :=
    radialEnergy_antitoneOn hq α hr₀_pos.le (le_trans hr₀_pos.le hr₃.1) hr₃.1
  linarith

private lemma hasDerivAt_const_mul_pow_succ_div (n : ℕ) (c r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * s ^ (n + 1) / (n + 1 : ℝ)) (c * r ^ n) r := by
  refine (((hasDerivAt_pow (n + 1) r).const_mul c).div_const (n + 1 : ℝ)).congr_deriv ?_
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]

private lemma tendsto_zero_of_monotone_limit {n : ℕ} {q α : ℝ} (hq : 1 < q) (hα1 : 1 < α)
    (hpos : ∀ r : ℝ, 0 ≤ r → 0 < kwongRadialShot n q α r)
    (hneg : ∀ r : ℝ, 0 < r → kwongRadialShotDeriv n q α r < 0) :
    Tendsto (kwongRadialShot n q α) atTop (𝓝 0) := by
  let u := kwongRadialShot n q α
  let u' := kwongRadialShotDeriv n q α
  have hu_anti : AntitoneOn u (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (kwong_radialShot_continuousOn hq α)
      (fun r hr ↦ by
        rw [interior_Ici, mem_Ioi] at hr
        exact (kwong_radialShot_hasDerivAt hq α hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [interior_Ici, mem_Ioi] at hr
        rw [(kwong_radialShot_hasDerivAt hq α hr).deriv]
        exact (hneg r hr).le)
  let L : ℝ := sInf (u '' Ici 0)
  have hbdd : BddBelow (u '' Ici 0) := ⟨0, by rintro _ ⟨r, hr, rfl⟩; exact (hpos r hr).le⟩
  have hneU : (u '' Ici 0).Nonempty := ⟨u 0, 0, le_rfl, rfl⟩
  have hL_nn : 0 ≤ L := le_csInf hneU (by rintro _ ⟨r, hr, rfl⟩; exact (hpos r hr).le)
  have hL_le : ∀ r : ℝ, 0 ≤ r → L ≤ u r := fun r hr ↦ csInf_le hbdd ⟨r, hr, rfl⟩
  have hlim : Tendsto u atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨R, hR, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos hneU hε
    refine ⟨R, fun r hr ↦ ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hL_le r (hR.trans hr)))]
    linarith [hu_anti hR (hR.trans hr) hr]
  suffices hL0 : L = 0 by rwa [hL0] at hlim
  rcases eq_or_lt_of_le hL_nn with h0 | hLpos
  · exact h0.symm
  · exfalso
    rcases lt_trichotomy L 1 with hLlt1 | hL1 | hLgt1
    · -- Case 0 < L < 1: f(u(r)) ≤ -c < 0 for r ≥ R₀, so (r^n u')' ≥ c r^n ⇒ u' becomes positive
      have hfL : kwongRadialNonlin q L < 0 := by
        rw [kwong_radialNonlin_pos hLpos]
        have : L ^ q < L := by
          calc L ^ q < L ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_gt hLpos hLlt1 hq
            _ = L := Real.rpow_one L
        linarith
      have hev := ((kwong_radialNonlin_continuous hq).tendsto L |>.comp hlim).eventually
        (Iio_mem_nhds (show kwongRadialNonlin q L < kwongRadialNonlin q L / 2 by linarith))
      rw [eventually_atTop] at hev
      obtain ⟨R₀, hR₀⟩ := hev
      let R : ℝ := max R₀ 1
      have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      let c : ℝ := -kwongRadialNonlin q L / 2
      have hcpos : 0 < c := by dsimp only [c]; linarith
      let φ : ℝ → ℝ := fun r ↦ r ^ n * u' r - c * r ^ (n + 1) / (n + 1 : ℝ)
      have hφ_mono : MonotoneOn φ (Ici R) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici R)
          ((((continuous_pow n).continuousOn).mul
            ((kwong_radialShotDeriv_continuousOn hq α).mono
              (fun r hr ↦ le_trans hRpos.le hr))).sub
            (((continuous_const.mul (continuous_pow (n + 1))).div_const _).continuousOn)) ?_ ?_
        · intro r hr
          rw [interior_Ici, mem_Ioi] at hr
          have hd : HasDerivAt φ
              (-r ^ n * kwongRadialNonlin q (u r) - c * r ^ n) r :=
            (kwong_radialShot_mul_pow_hasDerivAt (n := n) hq α (lt_trans hRpos hr)).sub
              (hasDerivAt_const_mul_pow_succ_div n c r)
          exact hd.differentiableAt.differentiableWithinAt
        · intro r hr
          rw [interior_Ici, mem_Ioi] at hr
          have hd : HasDerivAt φ
              (-r ^ n * kwongRadialNonlin q (u r) - c * r ^ n) r :=
            (kwong_radialShot_mul_pow_hasDerivAt (n := n) hq α (lt_trans hRpos hr)).sub
              (hasDerivAt_const_mul_pow_succ_div n c r)
          rw [hd.deriv]
          have hfr : kwongRadialNonlin q (u r) < -c := by
            have := hR₀ r (le_trans (le_max_left R₀ 1) hr.le)
            dsimp only [Function.comp_def, c] at this ⊢; linarith
          have hrn : 0 < r ^ n := pow_pos (lt_trans hRpos hr) n
          nlinarith
      have hgrow : Tendsto (fun r : ℝ ↦ c * r ^ (n + 1) / (n + 1 : ℝ)) atTop atTop :=
        ((tendsto_pow_atTop (Nat.succ_ne_zero n)).const_mul_atTop hcpos).atTop_div_const
          (by positivity)
      obtain ⟨r₁, hr₁R, hr₁big⟩ : ∃ r₁ ≥ R, -φ R < c * r₁ ^ (n + 1) / (n + 1 : ℝ) := by
        have hev1 := hgrow.eventually (Ioi_mem_atTop (-φ R))
        rw [eventually_atTop] at hev1
        obtain ⟨M, hM⟩ := hev1
        exact ⟨max R M, le_max_left _ _, hM _ (le_max_right _ _)⟩
      have hφle : φ R ≤ φ r₁ := hφ_mono le_rfl hr₁R hr₁R
      have hr₁pos : 0 < r₁ := lt_of_lt_of_le hRpos hr₁R
      have hneg1 : r₁ ^ n * u' r₁ < 0 :=
        mul_neg_of_pos_of_neg (pow_pos hr₁pos n) (hneg r₁ hr₁pos)
      dsimp only [φ] at hφle; linarith
    · -- Case L = 1: Sturm comparison against z(r) = r^(-n/2) sin(ω (r - R))
      let ω : ℝ := √((q - 1) / 2)
      have hωpos : 0 < ω := Real.sqrt_pos.mpr (by linarith)
      have hωsq : ω ^ 2 = (q - 1) / 2 := Real.sq_sqrt (by linarith)
      let a : ℝ := (n : ℝ) / 2
      have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
      let R : ℝ := max 1 (a / ω + 1)
      have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hRgt : a / ω < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have haR : a ^ 2 / R ^ 2 < (q - 1) / 2 := by
        have h1 : a < ω * R := by
          have := mul_lt_mul_of_pos_left hRgt hωpos
          rwa [mul_div_cancel₀ _ hωpos.ne'] at this
        have h2 : a ^ 2 < (ω * R) ^ 2 := by nlinarith
        rw [div_lt_iff₀ (sq_pos_of_pos hRpos), ← hωsq]; nlinarith
      let B : ℝ := R + Real.pi / ω
      have hRB : R < B := by dsimp only [B]; linarith [div_pos Real.pi_pos hωpos]
      let y : ℝ → ℝ := fun r ↦ u r - 1
      have hy_pos : ∀ r : ℝ, 0 ≤ r → 0 < y r := fun r hr ↦ by
        dsimp only [y]
        have h1 : 1 ≤ u (r + 1) := hL1 ▸ hL_le (r + 1) (by linarith)
        have h2 : u (r + 1) < u r := by
          obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope u u' (show r < r + 1 by linarith)
            ((kwong_radialShot_continuousOn hq α).mono (fun s hs ↦ le_trans hr hs.1))
            (fun s hs ↦ kwong_radialShot_hasDerivAt hq α (lt_of_le_of_lt hr hs.1))
          have hnegξ := hneg ξ (lt_of_le_of_lt hr hξ.1)
          rw [show r + 1 - r = 1 by ring, div_one] at hsl; linarith
        linarith
      let z : ℝ → ℝ := fun r ↦ r ^ (-a) * Real.sin (ω * (r - R))
      let z' : ℝ → ℝ := fun r ↦
        -a * r ^ (-a - 1) * Real.sin (ω * (r - R)) +
          r ^ (-a) * (ω * Real.cos (ω * (r - R)))
      let rn_z' : ℝ → ℝ := fun r ↦
        -a * r ^ (a - 1) * Real.sin (ω * (r - R)) +
          r ^ a * (ω * Real.cos (ω * (r - R)))
      have hrn_z'_eq : ∀ r : ℝ, 0 < r → r ^ n * z' r = rn_z' r := fun r hr ↦ by
        dsimp only [z', rn_z']
        have hrn_rpow : (r : ℝ) ^ n = r ^ (n : ℝ) := (Real.rpow_natCast r n).symm
        have h1 : r ^ (n : ℝ) * r ^ (-a - 1) = r ^ (a - 1) := by
          rw [← Real.rpow_add hr]; congr 1; dsimp only [a]; ring
        have h2 : r ^ (n : ℝ) * r ^ (-a) = r ^ a := by
          rw [← Real.rpow_add hr]; congr 1; dsimp only [a]; ring
        rw [hrn_rpow]; linear_combination
          (-a * Real.sin (ω * (r - R))) * h1 + (ω * Real.cos (ω * (r - R))) * h2
      have hz_deriv : ∀ r : ℝ, 0 < r → HasDerivAt z (z' r) r := fun r hr ↦ by
        have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ (-a)) (-a * r ^ (-a - 1)) r :=
          ((hasDerivAt_id r).rpow_const (p := -a) (Or.inl hr.ne')).congr_deriv
            (by simp only [id_eq]; ring)
        have hd2 : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * (s - R)))
            (ω * Real.cos (ω * (r - R))) r := by
          have hlin : HasDerivAt (fun s : ℝ ↦ ω * (s - R)) ω r :=
            (((hasDerivAt_id r).sub_const R).const_mul ω).congr_deriv (by ring)
          exact (hlin.sin).congr_deriv (by ring)
        exact (hd1.mul hd2).congr_deriv (by dsimp only [z'])
      have hrn_z'_deriv : ∀ r : ℝ, 0 < r →
          HasDerivAt rn_z'
            ((-a * (a - 1) * r ^ (a - 2) - ω ^ 2 * r ^ a) * Real.sin (ω * (r - R))) r :=
        fun r hr ↦ by
          have hlin : HasDerivAt (fun s : ℝ ↦ ω * (s - R)) ω r :=
            (((hasDerivAt_id r).sub_const R).const_mul ω).congr_deriv (by ring)
          have hds : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * (s - R)))
              (ω * Real.cos (ω * (r - R))) r := (hlin.sin).congr_deriv (by ring)
          have hdc : HasDerivAt (fun s : ℝ ↦ ω * Real.cos (ω * (s - R)))
              (-(ω ^ 2) * Real.sin (ω * (r - R))) r :=
            ((hlin.cos).const_mul ω).congr_deriv (by ring)
          have hdp1 : HasDerivAt (fun s : ℝ ↦ -a * s ^ (a - 1))
              (-a * (a - 1) * r ^ (a - 2)) r :=
            ((((hasDerivAt_id r).rpow_const (p := a - 1) (Or.inl hr.ne')).const_mul
              (-a)).congr_deriv (by simp only [id_eq, show a - 1 - 1 = a - 2 by ring]; ring))
          have hdp2 : HasDerivAt (fun s : ℝ ↦ s ^ a) (a * r ^ (a - 1)) r :=
            ((hasDerivAt_id r).rpow_const (p := a) (Or.inl hr.ne')).congr_deriv
              (by simp only [id_eq]; ring)
          exact ((hdp1.mul hds).add (hdp2.mul hdc)).congr_deriv (by ring)
      let W : ℝ → ℝ := fun r ↦ (r ^ n * u' r) * z r - y r * rn_z' r
      have hW_cont : ContinuousOn W (Icc R B) := by
        have hposI : ∀ r ∈ Icc R B, r ≠ 0 := fun r hr ↦ (lt_of_lt_of_le hRpos hr.1).ne'
        have hsin_c : Continuous (fun s : ℝ ↦ Real.sin (ω * (s - R))) :=
          Real.continuous_sin.comp (continuous_const.mul (continuous_id.sub continuous_const))
        have hcos_c : Continuous (fun s : ℝ ↦ ω * Real.cos (ω * (s - R))) :=
          continuous_const.mul
            (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const)))
        have hz_c : ContinuousOn z (Icc R B) :=
          (continuousOn_id.rpow_const fun r hr ↦ Or.inl (hposI r hr)).mul hsin_c.continuousOn
        have hrnz_c : ContinuousOn rn_z' (Icc R B) :=
          ((continuousOn_const.mul
            (continuousOn_id.rpow_const fun r hr ↦ Or.inl (hposI r hr))).mul
            hsin_c.continuousOn).add
            ((continuousOn_id.rpow_const fun r hr ↦ Or.inl (hposI r hr)).mul hcos_c.continuousOn)
        have hsub : Icc R B ⊆ Ici (0 : ℝ) := fun r hr ↦ le_trans hRpos.le hr.1
        exact ((((continuous_pow n).continuousOn).mul
          ((kwong_radialShotDeriv_continuousOn hq α).mono hsub)).mul hz_c).sub
          ((((kwong_radialShot_continuousOn hq α).mono hsub).sub continuousOn_const).mul hrnz_c)
      have hW_anti : AntitoneOn W (Icc R B) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc R B) hW_cont ?_ ?_
        · intro r hr
          rw [interior_Icc] at hr
          have hrpos : 0 < r := lt_trans hRpos hr.1
          have hd1 :=
            (kwong_radialShot_mul_pow_hasDerivAt (n := n) hq α hrpos).mul (hz_deriv r hrpos)
          have hd2 := ((kwong_radialShot_hasDerivAt (n := n) hq α hrpos).sub_const 1).mul
            (hrn_z'_deriv r hrpos)
          exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
        · intro r hr
          rw [interior_Icc] at hr
          have hrpos : 0 < r := lt_trans hRpos hr.1
          have hd1 :=
            (kwong_radialShot_mul_pow_hasDerivAt (n := n) hq α hrpos).mul (hz_deriv r hrpos)
          have hd2 := ((kwong_radialShot_hasDerivAt (n := n) hq α hrpos).sub_const 1).mul
            (hrn_z'_deriv r hrpos)
          have hWd : HasDerivAt W _ r := hd1.sub hd2
          rw [hWd.deriv]
          have hcancel : (r ^ n * u' r) * z' r - u' r * rn_z' r = 0 := by
            rw [← hrn_z'_eq r hrpos]; ring
          have hsin_pos : 0 < Real.sin (ω * (r - R)) := by
            refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hωpos (sub_pos.mpr hr.1)) ?_
            have hlt : r - R < Real.pi / ω := by dsimp only [B] at hr; linarith [hr.2]
            have := mul_lt_mul_of_pos_left hlt hωpos
            rwa [mul_div_cancel₀ _ hωpos.ne'] at this
          have hbern : (q - 1) * y r ≤ kwongRadialNonlin q (u r) := by
            have hyr : 0 < y r := hy_pos r hrpos.le
            have hur : 1 < u r := by dsimp only [y] at hyr; linarith
            rw [kwong_radialNonlin_pos (lt_trans zero_lt_one hur)]
            obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q)
              (fun t ↦ q * t ^ (q - 1)) hur
              (continuousOn_id.rpow_const fun t ht ↦
                Or.inl (lt_of_lt_of_le zero_lt_one ht.1).ne')
              (fun t ht ↦ ((hasDerivAt_id t).rpow_const (p := q)
                (Or.inl (lt_trans zero_lt_one ht.1).ne')).congr_deriv
                (by simp only [id_eq]; ring))
            rw [Real.one_rpow] at hsl
            have hξ1 : 1 ≤ ξ ^ (q - 1) := Real.one_le_rpow hξ.1.le (by linarith)
            have hqle : q ≤ (u r ^ q - 1) / (u r - 1) := by nlinarith [hsl]
            have hmul := (le_div_iff₀ (sub_pos.mpr hur)).mp hqle
            dsimp only [y]; linarith
          have hrn_z : r ^ n * z r = r ^ a * Real.sin (ω * (r - R)) := by
            dsimp only [z]
            rw [← mul_assoc, ← Real.rpow_natCast r n, ← Real.rpow_add hrpos]
            congr 2; dsimp only [a]; ring
          have hra2 : r ^ (a - 2) = r ^ a / r ^ 2 := by
            rw [eq_div_iff (sq_pos_of_pos hrpos).ne', ← Real.rpow_two, ← Real.rpow_add hrpos]
            congr 1; ring
          have ha_ineq : a * (a - 1) / r ^ 2 < (q - 1) / 2 := by
            have h1 : a * (a - 1) ≤ a ^ 2 := by nlinarith
            have h2 : a * (a - 1) / r ^ 2 ≤ a ^ 2 / r ^ 2 :=
              div_le_div_of_nonneg_right h1 (sq_nonneg r)
            have h3 : a ^ 2 / r ^ 2 ≤ a ^ 2 / R ^ 2 :=
              div_le_div_of_nonneg_left (sq_nonneg a) (sq_pos_of_pos hRpos)
                (sq_le_sq' (by linarith) hr.1.le)
            linarith
          have hderiv_eq : (-r ^ n * kwongRadialNonlin q (u r)) * z r + (r ^ n * u' r) * z' r -
              (u' r * rn_z' r + y r * ((-a * (a - 1) * r ^ (a - 2) - ω ^ 2 * r ^ a) *
                Real.sin (ω * (r - R)))) =
              (r ^ a * Real.sin (ω * (r - R))) *
                (-kwongRadialNonlin q (u r) + y r * (a * (a - 1) / r ^ 2 + ω ^ 2)) := by
            have hmul := congrArg (· * (-kwongRadialNonlin q (u r))) hrn_z
            rw [hra2]
            linear_combination hcancel + hmul
          rw [hderiv_eq]
          have hfac : 0 < r ^ a * Real.sin (ω * (r - R)) :=
            mul_pos (Real.rpow_pos_of_pos hrpos a) hsin_pos
          have hyr : 0 < y r := hy_pos r hrpos.le
          have hneg_br : -kwongRadialNonlin q (u r) + y r * (a * (a - 1) / r ^ 2 + ω ^ 2) < 0 := by
            nlinarith
          exact (mul_neg_of_pos_of_neg hfac hneg_br).le
      have hWR : W R < 0 := by
        dsimp only [W, z, rn_z']
        rw [sub_self, mul_zero, Real.sin_zero, Real.cos_zero]
        have hyR : 0 < y R := hy_pos R hRpos.le
        have hRa : 0 < R ^ a := Real.rpow_pos_of_pos hRpos a
        have hposW : 0 < y R * (R ^ a * ω) := by positivity
        linarith
      have hWB : 0 < W B := by
        dsimp only [W, z, rn_z']
        have harg : ω * (B - R) = Real.pi := by
          dsimp only [B]; rw [add_sub_cancel_left]; exact mul_div_cancel₀ _ hωpos.ne'
        rw [harg, Real.sin_pi, Real.cos_pi]
        have hBpos : 0 < B := lt_trans hRpos hRB
        have hyB : 0 < y B := hy_pos B hBpos.le
        have hBa : 0 < B ^ a := Real.rpow_pos_of_pos hBpos a
        have hposW : 0 < y B * (B ^ a * ω) := by positivity
        linarith
      have hle := hW_anti ⟨le_rfl, hRB.le⟩ ⟨hRB.le, le_rfl⟩ hRB.le
      linarith
    · -- Case L > 1: f(u(r)) ≥ c > 0 for all r ≥ 0, so (r^n u')' ≤ -c r^n ⇒ u(r) → -∞
      have hfL : 0 < kwongRadialNonlin q L := by
        rw [kwong_radialNonlin_pos hLpos]
        have : L < L ^ q := by
          calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
            _ < L ^ q := Real.rpow_lt_rpow_of_exponent_lt hLgt1 hq
        linarith
      have hf_ge : ∀ r : ℝ, 0 ≤ r → kwongRadialNonlin q L ≤ kwongRadialNonlin q (u r) :=
        fun r hr ↦ by
          have hmono : MonotoneOn (kwongRadialNonlin q) (Ici 1) := by
            refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
              (kwong_radialNonlin_continuous hq).continuousOn
              (fun t _ ↦
                (kwong_radialNonlin_hasDerivAt hq t).differentiableAt.differentiableWithinAt)
              (fun t ht ↦ by
                rw [interior_Ici, mem_Ioi] at ht
                rw [(kwong_radialNonlin_hasDerivAt hq t).deriv]
                rw [kwong_radialNonlinDeriv_def]
                rw [abs_of_pos (lt_trans zero_lt_one ht)]
                have : 1 ≤ t ^ (q - 1) := Real.one_le_rpow ht.le (by linarith)
                nlinarith)
          exact hmono hLgt1.le (le_trans hLgt1.le (hL_le r hr)) (hL_le r hr)
      let c : ℝ := kwongRadialNonlin q L
      have hcpos : 0 < c := hfL
      have hu'_le : ∀ r : ℝ, 0 < r → u' r ≤ -(c / (n + 1 : ℝ)) * r := fun r hr ↦ by
        let ψ : ℝ → ℝ := fun s ↦ s ^ n * u' s + c * s ^ (n + 1) / (n + 1 : ℝ)
        have hψ_anti : AntitoneOn ψ (Ici 0) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
            ((((continuous_pow n).continuousOn).mul
              (kwong_radialShotDeriv_continuousOn hq α)).add
              (((continuous_const.mul (continuous_pow (n + 1))).div_const _).continuousOn)) ?_ ?_
          · intro s hs
            rw [interior_Ici, mem_Ioi] at hs
            have hd : HasDerivAt ψ (-s ^ n * kwongRadialNonlin q (u s) + c * s ^ n) s :=
              (kwong_radialShot_mul_pow_hasDerivAt (n := n) hq α hs).add
                (hasDerivAt_const_mul_pow_succ_div n c s)
            exact hd.differentiableAt.differentiableWithinAt
          · intro s hs
            rw [interior_Ici, mem_Ioi] at hs
            have hd : HasDerivAt ψ (-s ^ n * kwongRadialNonlin q (u s) + c * s ^ n) s :=
              (kwong_radialShot_mul_pow_hasDerivAt (n := n) hq α hs).add
                (hasDerivAt_const_mul_pow_succ_div n c s)
            rw [hd.deriv]
            have hcs := hf_ge s hs.le
            have hsn : 0 < s ^ n := pow_pos hs n
            nlinarith
        have hψle : ψ r ≤ ψ 0 := hψ_anti le_rfl hr.le hr.le
        have hψ0 : ψ 0 = 0 := by
          dsimp only [ψ, u']
          rw [kwong_radialShotDeriv_zero hq α, mul_zero, zero_pow (Nat.succ_ne_zero n)]
          ring
        rw [hψ0] at hψle
        dsimp only [ψ] at hψle
        have hrn : 0 < r ^ n := pow_pos hr n
        rw [pow_succ] at hψle
        nlinarith [show c * (r ^ n * r) / (n + 1 : ℝ) = r ^ n * (c / (n + 1 : ℝ) * r) by ring]
      let R : ℝ := max 2 (4 * α * (n + 1 : ℝ) / c + 1)
      have hR2 : 2 ≤ R := le_max_left _ _
      have hRpos : 0 < R := by linarith
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope u u' (show R / 2 < R by linarith)
        ((kwong_radialShot_continuousOn hq α).mono (fun s hs ↦ le_trans (by linarith) hs.1))
        (fun s hs ↦ kwong_radialShot_hasDerivAt hq α (lt_of_le_of_lt (by linarith) hs.1))
      have hξpos : 0 < ξ := lt_trans (by linarith) hξ.1
      have hξle : u' ξ ≤ -(c / (n + 1 : ℝ)) * (R / 2) := by
        have h1 := hu'_le ξ hξpos
        have h2 : 0 ≤ c / (n + 1 : ℝ) := by positivity
        nlinarith [hξ.1]
      have huR2 : u (R / 2) ≤ α := by
        rw [← kwong_radialShot_zero (n := n) hq α]
        exact hu_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by linarith)) (by linarith)
      have hsub : u R - u (R / 2) ≤ -(c / (n + 1 : ℝ)) * (R / 2) * (R / 2) := by
        have hdiff : R - R / 2 = R / 2 := by ring
        rw [hdiff, eq_div_iff (show R / 2 ≠ 0 by linarith)] at hslope
        nlinarith
      have hRbig : 4 * α * (n + 1 : ℝ) / c < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hprod : α < (c / (n + 1 : ℝ)) * (R / 2) * (R / 2) := by
        have h1 : 1 ≤ R / 2 := by linarith
        have h2 : 4 * α * (n + 1 : ℝ) < c * R := by
          have := mul_lt_mul_of_pos_left hRbig hcpos
          rwa [mul_div_cancel₀ _ hcpos.ne'] at this
        have h3 : α < (c / (n + 1 : ℝ)) * (R / 2) := by
          rw [div_mul_eq_mul_div, lt_div_iff₀ (show (0 : ℝ) < (n : ℝ) + 1 by positivity)]
          have hpos_an : 0 < α * ((n : ℝ) + 1) := by positivity
          linarith [show c * (R / 2) = c * R / 2 by ring]
        nlinarith [show 0 < (c / (n + 1 : ℝ)) * (R / 2) by positivity]
      exact not_lt_of_ge (hpos R hRpos.le).le (by linarith)

private lemma hasDerivAt_eq_zero_of_min_Ici {f : ℝ → ℝ} {a r₀ d : ℝ} (hr₀ : a < r₀)
    (hd : HasDerivAt f d r₀) (hmin : ∀ r ≥ a, f r₀ ≤ f r) : d = 0 := by
  rcases lt_trichotomy d 0 with hlt | rfl | hgt
  · obtain ⟨ε, hεpos, hε⟩ := exists_lt_right_of_hasDerivAt_neg hd hlt
    exact absurd (hmin (r₀ + ε / 2) (by linarith))
      (not_le.mpr (hε (r₀ + ε / 2) ⟨by linarith, by linarith⟩))
  · rfl
  · obtain ⟨ε, hεpos, hε⟩ := exists_lt_left_of_hasDerivAt_pos hd hgt
    let δ : ℝ := min (ε / 2) ((r₀ - a) / 2)
    have hδpos : 0 < δ := lt_min (half_pos hεpos) (half_pos (sub_pos.mpr hr₀))
    have hlt' := hε (r₀ - δ) ⟨by dsimp only [δ]; linarith [min_le_left (ε / 2) ((r₀ - a) / 2)],
      by linarith⟩
    have hra : a ≤ r₀ - δ := by dsimp only [δ]; linarith [min_le_right (ε / 2) ((r₀ - a) / 2)]
    exact absurd (hmin (r₀ - δ) hra) (not_le.mpr hlt')

/-- Every initial value $\alpha > 1$ outside `kwongNset n q ∪ kwongPset n q` lies in
`kwongGset n q`. -/
theorem kwong_mem_Gset_of_not_mem {n : ℕ} {q α : ℝ} (hq : 1 < q) (hα1 : 1 < α)
    (hnotN : α ∉ kwongNset n q) (hnotP : α ∉ kwongPset n q) :
    α ∈ kwongGset n q := by
  let u := kwongRadialShot n q α
  let u' := kwongRadialShotDeriv n q α
  have hu_nn : ∀ r : ℝ, 0 ≤ r → 0 ≤ u r := fun r hr ↦ by
    rcases eq_or_lt_of_le hr with rfl | hrpos
    · dsimp only [u]; rw [kwong_radialShot_zero hq α]; linarith
    · by_contra hlt; push Not at hlt
      exact hnotN ⟨hα1, r, hrpos, hlt⟩
  have hu_pos : ∀ r : ℝ, 0 ≤ r → 0 < u r := fun r hr ↦ by
    rcases eq_or_lt_of_le (hu_nn r hr) with h0 | hpos
    · exfalso
      rcases eq_or_lt_of_le hr with rfl | hrpos
      · dsimp only [u] at h0; rw [kwong_radialShot_zero hq α] at h0; linarith
      · have hu'0 : u' r = 0 := hasDerivAt_eq_zero_of_min_Ici hrpos
          (kwong_radialShot_hasDerivAt hq α hrpos) (fun s hs ↦ by linarith [hu_nn s hs])
        have hα0 := radialShot_eq_zero_of_zero_deriv hq hrpos h0.symm hu'0
        linarith
    · exact hpos
  have hu'_np : ∀ r : ℝ, 0 < r → u' r ≤ 0 := fun r hr ↦ by
    by_contra hgt; push Not at hgt
    exact hnotP ⟨hα1, r, hr, hgt, fun s hs ↦ hu_pos s hs.1⟩
  have hu'_neg : ∀ r : ℝ, 0 < r → u' r < 0 := fun r hr ↦ by
    rcases eq_or_lt_of_le (hu'_np r hr) with h0 | hneg
    · exfalso
      rcases lt_trichotomy (u r) 1 with hlt1 | heq1 | hgt1
      · have hfneg : kwongRadialNonlin q (u r) < 0 := by
          rw [kwong_radialNonlin_pos (hu_pos r hr.le)]
          have : u r ^ q < u r := by
            calc u r ^ q < u r ^ (1 : ℝ) :=
                  Real.rpow_lt_rpow_of_exponent_gt (hu_pos r hr.le) hlt1 hq
              _ = u r := Real.rpow_one _
          linarith
        have hd := kwong_radialShotDeriv_hasDerivAt (n := n) hq α hr
        rw [show kwongRadialShotDeriv n q α r = 0 from h0, mul_zero, zero_div, sub_zero] at hd
        obtain ⟨ε, hεpos, hε⟩ := exists_gt_right_of_hasDerivAt_pos hd (by linarith)
        have hpos' : 0 < u' (r + ε / 2) := by
          have := hε (r + ε / 2) ⟨by linarith, by linarith⟩
          linarith
        exact not_lt_of_ge (hu'_np (r + ε / 2) (by linarith)) hpos'
      · have hαeq := radialShot_eq_one_of_one_deriv hq hr heq1 h0
        linarith
      · have hfpos : 0 < kwongRadialNonlin q (u r) := by
          rw [kwong_radialNonlin_pos (hu_pos r hr.le)]
          have : u r < u r ^ q := by
            calc u r = u r ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ < u r ^ q := Real.rpow_lt_rpow_of_exponent_lt hgt1 hq
          linarith
        have hd := kwong_radialShotDeriv_hasDerivAt (n := n) hq α hr
        rw [show kwongRadialShotDeriv n q α r = 0 from h0, mul_zero, zero_div, sub_zero] at hd
        obtain ⟨ε, hεpos, hε⟩ := exists_gt_left_of_hasDerivAt_neg hd (by linarith)
        let δ : ℝ := min (ε / 2) (r / 2)
        have hδpos : 0 < δ := lt_min (half_pos hεpos) (half_pos hr)
        have hr'pos : 0 < r - δ := by dsimp only [δ]; linarith [min_le_right (ε / 2) (r / 2)]
        have hpos' : 0 < u' (r - δ) := by
          have := hε (r - δ) ⟨by dsimp only [δ]; linarith [min_le_left (ε / 2) (r / 2)],
            by linarith⟩
          linarith
        exact not_lt_of_ge (hu'_np (r - δ) hr'pos) hpos'
    · exact hneg
  exact ⟨hα1, hu_pos, hu'_neg, tendsto_zero_of_monotone_limit hq hα1 hu_pos hu'_neg⟩

/-- Exponential decay of both $u$ and $u'$ at rate $e^{-r/2}$ for every $\alpha \in G$. -/
theorem kwong_Gset_exp_decay {n : ℕ} {q α : ℝ} (hq : 1 < q) (hG : α ∈ kwongGset n q) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r →
      kwongRadialShot n q α r ≤ C * Real.exp (-(1 / 2) * r) ∧
      |kwongRadialShotDeriv n q α r| ≤ C * Real.exp (-(1 / 2) * r) := by
  obtain ⟨_, hu_pos, hu'_neg, hu_lim⟩ := hG
  let u := kwongRadialShot n q α
  let u' := kwongRadialShotDeriv n q α
  have hpow0 : Tendsto (fun r : ℝ ↦ (u r) ^ (q - 1)) atTop (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ t ^ (q - 1)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
    simpa only [Function.comp_def, Real.zero_rpow (by linarith : q - 1 ≠ 0)] using
      (hc.tendsto 0).comp hu_lim
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
    (hpow0.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  let R₀ : ℝ := max R₁ 1
  have hR₀pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsmall : ∀ r : ℝ, R₀ ≤ r → (u r) ^ (q - 1) ≤ 1 / 2 := fun r hr ↦
    (hR₁ r (le_trans (le_max_left R₁ 1) hr)).le
  have hnf_ge : ∀ r : ℝ, R₀ ≤ r → (1 / 2) * u r ≤ -kwongRadialNonlin q (u r) := fun r hr ↦ by
    have hpos := hu_pos r (le_trans hR₀pos.le hr)
    rw [kwong_radialNonlin_pos hpos]
    have hmul : (u r) ^ q = (u r) ^ (q - 1) * u r := by
      rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
    have hle := mul_le_mul_of_nonneg_right (hsmall r hr) hpos.le
    linarith
  let b : ℝ → ℝ := fun r ↦ u R₀ * Real.exp (-(1 / 2) * (r - R₀))
  let b' : ℝ → ℝ := fun r ↦ -(1 / 2) * b r
  have hb_d1 : ∀ r : ℝ, HasDerivAt b (b' r) r := fun r ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(1 / 2) * (s - R₀)) (-(1 / 2)) r :=
      (((hasDerivAt_id r).sub_const R₀).const_mul (-(1 / 2))).congr_deriv (by ring)
    exact ((h1.exp).const_mul (u R₀)).congr_deriv (by dsimp only [b, b']; ring)
  have hb_d2 : ∀ r : ℝ, HasDerivAt b' ((1 / 4) * b r) r := fun r ↦
    ((hb_d1 r).const_mul (-(1 / 2))).congr_deriv (by dsimp only [b']; ring)
  have hu_le_b : ∀ r : ℝ, R₀ ≤ r → u r ≤ b r := by
    let φ : ℝ → ℝ := fun r ↦ u r - b r
    have hφ_lim : Tendsto φ atTop (𝓝 0) := by
      have hb_lim : Tendsto b atTop (𝓝 0) := by
        have hlin : Tendsto (fun r : ℝ ↦ -(1 / 2) * (r - R₀)) atTop atBot := by
          have hsub : Tendsto (fun r : ℝ ↦ r - R₀) atTop atTop :=
            tendsto_atTop_add_const_right atTop (-R₀) tendsto_id
          exact Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0) hsub
        simpa only [Function.comp_def, mul_zero] using
          (Real.tendsto_exp_atBot.comp hlin).const_mul (u R₀)
      simpa only [sub_self] using hu_lim.sub hb_lim
    intro r hr
    by_contra hgt; push Not at hgt
    have hφr : 0 < φ r := sub_pos.mpr hgt
    obtain ⟨R₃, hR₃⟩ := eventually_atTop.mp (hφ_lim.eventually (Iio_mem_nhds (half_pos hφr)))
    let R₂ : ℝ := max (r + 1) R₃
    have hR₀R₂ : R₀ ≤ R₂ := le_trans hr (le_trans (by linarith) (le_max_left _ _))
    have hsubR : Icc R₀ R₂ ⊆ Ici (0 : ℝ) := fun s hs ↦ le_trans hR₀pos.le hs.1
    have hφ_cont : ContinuousOn φ (Icc R₀ R₂) :=
      ((kwong_radialShot_continuousOn (n := n) hq α).mono hsubR).sub
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn)
    obtain ⟨rM, hrM, hmax⟩ := (isCompact_Icc (a := R₀) (b := R₂)).exists_isMaxOn
      (nonempty_Icc.mpr hR₀R₂) hφ_cont
    have hr_mem : r ∈ Icc R₀ R₂ := ⟨hr, le_trans (by linarith) (le_max_left _ _)⟩
    have hφM_pos : 0 < φ rM := lt_of_lt_of_le hφr (hmax hr_mem)
    have hrM_gt : R₀ < rM := lt_of_le_of_ne hrM.1 fun heq ↦ by
      rw [← heq] at hφM_pos
      dsimp only [φ, b] at hφM_pos
      rw [sub_self, mul_zero, Real.exp_zero, mul_one, sub_self] at hφM_pos
      exact lt_irrefl 0 hφM_pos
    have hrM_lt : rM < R₂ := lt_of_le_of_ne hrM.2 fun heq ↦ by
      rw [heq] at hφM_pos
      have h1 : φ R₂ < φ r / 2 := hR₃ R₂ (le_max_right _ _)
      have h2 : φ r ≤ φ R₂ := heq ▸ hmax hr_mem
      linarith
    have hrMpos : 0 < rM := lt_trans hR₀pos hrM_gt
    have hφ'_zero : u' rM - b' rM = 0 := by
      have hd : HasDerivAt φ (u' rM - b' rM) rM :=
        (kwong_radialShot_hasDerivAt (n := n) hq α hrMpos).sub (hb_d1 rM)
      rcases lt_trichotomy (u' rM - b' rM) 0 with hlt | heq | hgt'
      · obtain ⟨ε, hεpos, hε⟩ := exists_gt_left_of_hasDerivAt_neg hd hlt
        let δ : ℝ := min (ε / 2) ((rM - R₀) / 2)
        have hδpos : 0 < δ := lt_min (half_pos hεpos) (half_pos (sub_pos.mpr hrM_gt))
        have hgt1 := hε (rM - δ) ⟨by dsimp only [δ]; linarith [min_le_left (ε / 2) ((rM - R₀) / 2)],
          by linarith⟩
        have hs_mem : rM - δ ∈ Icc R₀ R₂ :=
          ⟨by dsimp only [δ]; linarith [min_le_right (ε / 2) ((rM - R₀) / 2)], by linarith⟩
        exact absurd hgt1 (not_lt_of_ge (hmax hs_mem))
      · exact heq
      · obtain ⟨ε, hεpos, hε⟩ := exists_gt_right_of_hasDerivAt_pos hd hgt'
        let δ : ℝ := min (ε / 2) ((R₂ - rM) / 2)
        have hδpos : 0 < δ := lt_min (half_pos hεpos) (half_pos (sub_pos.mpr hrM_lt))
        have hgt1 := hε (rM + δ) ⟨by linarith,
          by dsimp only [δ]; linarith [min_le_left (ε / 2) ((R₂ - rM) / 2)]⟩
        have hs_mem : rM + δ ∈ Icc R₀ R₂ :=
          ⟨by linarith, by dsimp only [δ]; linarith [min_le_right (ε / 2) ((R₂ - rM) / 2)]⟩
        exact absurd hgt1 (not_lt_of_ge (hmax hs_mem))
    have hd2 := (kwong_radialShotDeriv_hasDerivAt (n := n) hq α hrMpos).sub (hb_d2 rM)
    have hdd_pos : 0 < (-kwongRadialNonlin q (u rM) - (n : ℝ) * u' rM / rM) - (1 / 4) * b rM := by
      have hb_pos : 0 < b rM := mul_pos (hu_pos R₀ hR₀pos.le) (Real.exp_pos _)
      have h1 : (1 / 2) * u rM ≤ -kwongRadialNonlin q (u rM) := hnf_ge rM hrM_gt.le
      have h2 : 0 ≤ -((n : ℝ) * u' rM / rM) := by
        have hnegM : u' rM < 0 := hu'_neg rM hrMpos
        have hnum : 0 ≤ -(n : ℝ) * u' rM := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have h3 : 0 ≤ -(n : ℝ) * u' rM / rM := div_nonneg hnum hrMpos.le
        linarith [show -((n : ℝ) * u' rM / rM) = -(n : ℝ) * u' rM / rM by ring]
      dsimp only [φ] at hφM_pos; linarith
    obtain ⟨ε, hεpos, hε⟩ := exists_gt_right_of_hasDerivAt_pos hd2 hdd_pos
    let δ : ℝ := min (ε / 2) ((R₂ - rM) / 2)
    have hδpos : 0 < δ := lt_min (half_pos hεpos) (half_pos (sub_pos.mpr hrM_lt))
    have hδleR₂ : rM + δ ≤ R₂ := by dsimp only [δ]; linarith [min_le_right (ε / 2) ((R₂ - rM) / 2)]
    have hφ'_pos : ∀ s ∈ Ioo rM (rM + δ), 0 < u' s - b' s := fun s hs ↦ by
      have hgt1 := hε s ⟨hs.1,
        lt_of_lt_of_le hs.2 (by dsimp only [δ]; linarith [min_le_left (ε / 2) ((R₂ - rM) / 2)])⟩
      dsimp only [Pi.sub_apply] at hgt1
      change u' rM - b' rM < u' s - b' s at hgt1
      linarith
    obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope φ (fun s ↦ u' s - b' s)
      (show rM < rM + δ by linarith)
      (hφ_cont.mono (Icc_subset_Icc hrM_gt.le hδleR₂))
      (fun s hs ↦
        (kwong_radialShot_hasDerivAt (n := n) hq α (lt_trans hrMpos hs.1)).sub (hb_d1 s))
    have hgtM : φ rM < φ (rM + δ) := by
      have hposξ := hφ'_pos ξ hξ
      rw [show rM + δ - rM = δ by ring, eq_div_iff hδpos.ne'] at hsl; nlinarith
    have hmem2 : rM + δ ∈ Icc R₀ R₂ := ⟨by linarith, hδleR₂⟩
    exact not_lt_of_ge (hmax hmem2) hgtM
  have hu_anti : AntitoneOn u (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) (kwong_radialShot_continuousOn hq α)
      (fun r hr ↦ by
        rw [interior_Ici, mem_Ioi] at hr
        exact (kwong_radialShot_hasDerivAt hq α hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [interior_Ici, mem_Ioi] at hr
        rw [(kwong_radialShot_hasDerivAt hq α hr).deriv]
        exact (hu'_neg r hr).le)
  let C₁ : ℝ := max (u R₀ * Real.exp ((1 / 2) * R₀)) (α * Real.exp ((1 / 2) * R₀))
  have hC₁pos : 0 < C₁ := lt_of_lt_of_le (mul_pos (hu_pos R₀ hR₀pos.le) (Real.exp_pos _))
    (le_max_left _ _)
  have hu_exp : ∀ r : ℝ, 0 ≤ r → u r ≤ C₁ * Real.exp (-(1 / 2) * r) := fun r hr ↦ by
    by_cases hR : R₀ ≤ r
    · calc u r ≤ b r := hu_le_b r hR
        _ = (u R₀ * Real.exp ((1 / 2) * R₀)) * Real.exp (-(1 / 2) * r) := by
          dsimp only [b]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ C₁ * Real.exp (-(1 / 2) * r) := by gcongr; exact le_max_left _ _
    · push Not at hR
      have hur : u r ≤ α := by
        rw [← kwong_radialShot_zero (n := n) hq α]; exact hu_anti le_rfl hr hr
      have hexp1 : (1 : ℝ) ≤ Real.exp ((1 / 2) * R₀) * Real.exp (-(1 / 2) * r) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      have hαpos : 0 ≤ α := by
        have := hu_pos 0 le_rfl
        rw [kwong_radialShot_zero (n := n) hq α] at this; linarith
      calc u r ≤ α * 1 := by linarith
        _ ≤ α * (Real.exp ((1 / 2) * R₀) * Real.exp (-(1 / 2) * r)) :=
          mul_le_mul_of_nonneg_left hexp1 hαpos
        _ = (α * Real.exp ((1 / 2) * R₀)) * Real.exp (-(1 / 2) * r) := by ring
        _ ≤ C₁ * Real.exp (-(1 / 2) * r) := by gcongr; exact le_max_right _ _
  have hu'_mono : MonotoneOn u' (Ici R₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici R₀)
      ((kwong_radialShotDeriv_continuousOn hq α).mono (fun s hs ↦ le_trans hR₀pos.le hs))
      (fun r hr ↦ by
        rw [interior_Ici, mem_Ioi] at hr
        exact (kwong_radialShotDeriv_hasDerivAt hq α
          (lt_trans hR₀pos hr)).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [interior_Ici, mem_Ioi] at hr
        have hrpos : 0 < r := lt_trans hR₀pos hr
        rw [(kwong_radialShotDeriv_hasDerivAt hq α hrpos).deriv]
        have h1 : (1 / 2) * u r ≤ -kwongRadialNonlin q (u r) := hnf_ge r hr.le
        have h2 : 0 ≤ -((n : ℝ) * u' r / r) := by
          have h3 : 0 ≤ -(n : ℝ) * u' r / r :=
            div_nonneg (by nlinarith [hu'_neg r hrpos, Nat.cast_nonneg (α := ℝ) n]) hrpos.le
          linarith [show -((n : ℝ) * u' r / r) = -(n : ℝ) * u' r / r by ring]
        linarith [hu_pos r hrpos.le])
  have hsubI : Icc (0 : ℝ) (R₀ + 1) ⊆ Ici (0 : ℝ) := fun s hs ↦ hs.1
  obtain ⟨tM, _, htM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R₀ + 1)).exists_isMaxOn
    (nonempty_Icc.mpr (by linarith))
    ((kwong_radialShotDeriv_continuousOn (n := n) hq α).mono hsubI).abs
  let M' : ℝ := max |u' tM| 1
  let C : ℝ := max C₁ (max (C₁ * Real.exp (1 / 2)) (M' * Real.exp ((1 / 2) * (R₀ + 1))))
  have hCpos : 0 < C := lt_of_lt_of_le hC₁pos (le_max_left _ _)
  refine ⟨C, hCpos, fun r hr ↦ ⟨(hu_exp r hr).trans (by gcongr; exact le_max_left _ _), ?_⟩⟩
  by_cases hbig : R₀ + 1 ≤ r
  · have hrpos : 0 < r := by linarith
    obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope u u' (show r - 1 < r by linarith)
      ((kwong_radialShot_continuousOn hq α).mono (fun s hs ↦ le_trans (by linarith) hs.1))
      (fun s hs ↦ kwong_radialShot_hasDerivAt hq α (lt_of_le_of_lt (by linarith) hs.1))
    rw [show r - (r - 1) = 1 by ring, div_one] at hsl
    have hξmem : ξ ∈ Ici R₀ := by rw [mem_Ici]; linarith [hξ.1, hbig]
    have hrmem : r ∈ Ici R₀ := by rw [mem_Ici]; linarith [hbig]
    have hmonoξ : u' ξ ≤ u' r := hu'_mono hξmem hrmem hξ.2.le
    rw [abs_of_neg (hu'_neg r hrpos)]
    have h1 : -u' r ≤ u (r - 1) := by linarith [hu_pos r hrpos.le]
    have h2 : u (r - 1) ≤ (C₁ * Real.exp (1 / 2)) * Real.exp (-(1 / 2) * r) := by
      have h3 := hu_exp (r - 1) (by linarith)
      refine h3.trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    exact (h1.trans h2).trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  · push Not at hbig
    have hbd : |u' r| ≤ M' := (htM ⟨hr, hbig.le⟩).trans (le_max_left _ _)
    have hexp1 : (1 : ℝ) ≤ Real.exp ((1 / 2) * (R₀ + 1)) * Real.exp (-(1 / 2) * r) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc |u' r| ≤ M' * 1 := by linarith
      _ ≤ M' * (Real.exp ((1 / 2) * (R₀ + 1)) * Real.exp (-(1 / 2) * r)) :=
        mul_le_mul_of_nonneg_left hexp1 (le_trans zero_le_one (le_max_right _ _))
      _ = (M' * Real.exp ((1 / 2) * (R₀ + 1))) * Real.exp (-(1 / 2) * r) := by ring
      _ ≤ C * Real.exp (-(1 / 2) * r) := by
        gcongr; exact (le_max_right _ _).trans (le_max_right _ _)

end KwongRadialODE
end TauCeti
end
end
