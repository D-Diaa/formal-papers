module

public import PaperLib.NumericalAnalysis.RootFinding.ITP.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# ITP Root-Finding Method: Global Convergence, Superlinear Contraction, and Complexity

Convergence and complexity theory of the Interpolate--Truncate--Project (ITP) scalar root-finding
method (Oliveira and Takahashi, 2020) on compact real intervals $[a, b]$: unprojected ITP and its
invariants, unconditional global convergence ($W_k^{\mathrm{unp}} \to 0$ and limit root existence),
local quadratic Regula Falsi MVT bounds, two-step superlinear contraction for $\kappa_2 \in (1, 2]$
near a locally $C^{1,1}$ simple root, tolerance-uniform non-clipping threshold $N_*$, asymptotic
$O(\log\log(1/\mu))$ worst-case-preserving complexity, a positive $C^2$ witness on $x^2 - 1/4$,
and an insufficient-slack sharpness witness on $x^5 - (3/5)^5$.

## Main declarations

- **Unprojected ITP**: `PaperLib.NumericalAnalysis.itpUnprojStep`,
  `PaperLib.NumericalAnalysis.itpUnprojStep_def`,
  `PaperLib.NumericalAnalysis.itpUnprojBracket`,
  `PaperLib.NumericalAnalysis.itpUnprojBracket_zero`,
  `PaperLib.NumericalAnalysis.itpUnprojBracket_succ`,
  `PaperLib.NumericalAnalysis.itpUnprojBracket_invariants`,
  `PaperLib.NumericalAnalysis.itpUnprojBracket_nested`,
  `PaperLib.NumericalAnalysis.itpUnprojBracket_width_step`.
- **Global convergence**: `PaperLib.NumericalAnalysis.tendsto_itpUnprojBracket_width_zero`,
  `PaperLib.NumericalAnalysis.exists_root_tendsto_itpUnprojBracket`.
- **Local Regula Falsi**: `PaperLib.NumericalAnalysis.abs_sub_deriv_mul_le_of_lipDeriv`,
  `PaperLib.NumericalAnalysis.abs_sub_ge_of_lipDeriv`,
  `PaperLib.NumericalAnalysis.abs_itpRegulaFalsi_sub_le_of_lipDeriv`.
- **Superlinear contraction & complexity**:
  `PaperLib.NumericalAnalysis.exists_two_step_contraction_itpUnprojBracket`,
  `PaperLib.NumericalAnalysis.exists_two_step_contraction_itpUnprojBracket_of_contDiff`,
  `PaperLib.NumericalAnalysis.exists_nonClipping_threshold_itpBracket`,
  `PaperLib.NumericalAnalysis.exists_itpStopStep_loglog_bound`,
  `PaperLib.NumericalAnalysis.exists_itpStopStep_loglog_bound_of_contDiff`.
- **Witnesses**: `PaperLib.NumericalAnalysis.itpStopStep_sq_sub_quarter_loglog`,
  `PaperLib.NumericalAnalysis.itpBracket_insufficient_slack_poly`.
-/

public section

namespace PaperLib.NumericalAnalysis

open Filter Topology

section UnprojectedIteration

/-- Single unprojected ITP bracket update on `ab : ℝ × ℝ`: truncates the Regula Falsi estimate
toward the midpoint without minmax projection, then updates the bracket preserving sign changes or
collapsing to `(x, x)` on an exact root $f(x) = 0$. -/
noncomputable def itpUnprojStep (f : ℝ → ℝ) (κ₁ κ₂ : ℝ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  let x := itpTruncate ab.1 ab.2 (itpRegulaFalsi f ab.1 ab.2) κ₁ κ₂
  if f x = 0 then (x, x)
  else if 0 < f ab.1 * f x ∨ (f ab.1 = 0 ∧ f x * f ab.2 ≤ 0) then (x, ab.2)
  else (ab.1, x)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.itpUnprojStep`. -/
lemma itpUnprojStep_def (f : ℝ → ℝ) (κ₁ κ₂ : ℝ) (ab : ℝ × ℝ) :
    itpUnprojStep f κ₁ κ₂ ab =
      let x := itpTruncate ab.1 ab.2 (itpRegulaFalsi f ab.1 ab.2) κ₁ κ₂
      if f x = 0 then (x, x)
      else if 0 < f ab.1 * f x ∨ (f ab.1 = 0 ∧ f x * f ab.2 ≤ 0) then (x, ab.2)
      else (ab.1, x) := by rfl

private lemma itpUnprojStep_of_eq_zero {f : ℝ → ℝ} (κ₁ κ₂ : ℝ) (ab : ℝ × ℝ)
    (hx : f (itpTruncate ab.1 ab.2 (itpRegulaFalsi f ab.1 ab.2) κ₁ κ₂) = 0) :
    itpUnprojStep f κ₁ κ₂ ab =
      (itpTruncate ab.1 ab.2 (itpRegulaFalsi f ab.1 ab.2) κ₁ κ₂,
        itpTruncate ab.1 ab.2 (itpRegulaFalsi f ab.1 ab.2) κ₁ κ₂) := by
  rw [itpUnprojStep_def]; dsimp only; simp only [hx, ↓reduceIte]

private lemma itpUnprojStep_of_zero_lt {f : ℝ → ℝ} (κ₁ κ₂ : ℝ) (ab : ℝ × ℝ)
    (hx : 0 < f ab.1 * f (itpTruncate ab.1 ab.2 (itpRegulaFalsi f ab.1 ab.2) κ₁ κ₂)) :
    itpUnprojStep f κ₁ κ₂ ab =
      (itpTruncate ab.1 ab.2 (itpRegulaFalsi f ab.1 ab.2) κ₁ κ₂, ab.2) := by
  have hne : f (itpTruncate ab.1 ab.2 (itpRegulaFalsi f ab.1 ab.2) κ₁ κ₂) ≠ 0 :=
    fun h0 ↦ by rw [h0, mul_zero] at hx; exact (lt_irrefl 0) hx
  rw [itpUnprojStep_def]; dsimp only; simp only [hne, hx, true_or, ↓reduceIte]

private lemma itpUnprojStep_of_le_zero_lt {f : ℝ → ℝ} (κ₁ κ₂ : ℝ) (ab : ℝ × ℝ)
    (hleft : f ab.1 * f (itpTruncate ab.1 ab.2 (itpRegulaFalsi f ab.1 ab.2) κ₁ κ₂) ≤ 0)
    (hright : 0 < f (itpTruncate ab.1 ab.2 (itpRegulaFalsi f ab.1 ab.2) κ₁ κ₂) * f ab.2) :
    itpUnprojStep f κ₁ κ₂ ab =
      (ab.1, itpTruncate ab.1 ab.2 (itpRegulaFalsi f ab.1 ab.2) κ₁ κ₂) := by
  have hx_ne : f (itpTruncate ab.1 ab.2 (itpRegulaFalsi f ab.1 ab.2) κ₁ κ₂) ≠ 0 :=
    fun h0 ↦ by rw [h0, zero_mul] at hright; exact (lt_irrefl 0) hright
  rw [itpUnprojStep_def]; dsimp only
  split_ifs with h0 hcond
  · exact absurd h0 hx_ne
  · rcases hcond with hpos | ⟨_, hle⟩
    · exact absurd hpos (not_lt_of_ge hleft)
    · exact absurd hle (not_le_of_gt hright)
  · rfl

private lemma itpStep_eq_itpUnprojStep_of_abs_le {f : ℝ → ℝ} (κ₁ κ₂ μ nMax : ℝ)
    (k : ℕ) (ab : ℝ × ℝ)
    (hr : |itpTruncate ab.1 ab.2 (itpRegulaFalsi f ab.1 ab.2) κ₁ κ₂ -
        (ab.1 + ab.2) / 2| ≤ itpRadius μ nMax k ab.1 ab.2) :
    itpStep f κ₁ κ₂ μ nMax k ab = itpUnprojStep f κ₁ κ₂ ab := by
  have hq : itpQueryPoint f κ₁ κ₂ μ nMax k ab.1 ab.2 =
      itpTruncate ab.1 ab.2 (itpRegulaFalsi f ab.1 ab.2) κ₁ κ₂ := by
    rw [itpQueryPoint_def]; exact itpProject_of_abs_le hr
  rw [itpStep_def, itpUnprojStep_def]; dsimp only; rw [hq]

/-- Unprojected ITP bracket sequence $(a_k^{\mathrm{unp}}, b_k^{\mathrm{unp}})_{k \in \mathbb{N}}$
starting from $(a, b)$. -/
noncomputable def itpUnprojBracket (f : ℝ → ℝ) (κ₁ κ₂ a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | k + 1 => itpUnprojStep f κ₁ κ₂ (itpUnprojBracket f κ₁ κ₂ a b k)

/-- Initial unprojected ITP bracket $(a_0^{\mathrm{unp}}, b_0^{\mathrm{unp}}) = (a, b)$. -/
@[simp, grind =]
lemma itpUnprojBracket_zero (f : ℝ → ℝ) (κ₁ κ₂ a b : ℝ) :
    itpUnprojBracket f κ₁ κ₂ a b 0 = (a, b) := by rfl

/-- Recursive step identity for `PaperLib.NumericalAnalysis.itpUnprojBracket`. -/
lemma itpUnprojBracket_succ (f : ℝ → ℝ) (κ₁ κ₂ a b : ℝ) (k : ℕ) :
    itpUnprojBracket f κ₁ κ₂ a b (k + 1) =
      itpUnprojStep f κ₁ κ₂ (itpUnprojBracket f κ₁ κ₂ a b k) := by rfl

/-- Unprojected ITP bracket invariants: under $a \le b$, $f(a) f(b) \le 0$, and $0 \le \kappa_1$,
every iterate satisfies $a \le a_k \le b_k \le b$ and $f(a_k) f(b_k) \le 0$. -/
theorem itpUnprojBracket_invariants {f : ℝ → ℝ} {κ₁ : ℝ} (κ₂ : ℝ) {a b : ℝ}
    (hab : a ≤ b) (hsign : f a * f b ≤ 0) (hκ₁ : 0 ≤ κ₁) (k : ℕ) :
    a ≤ (itpUnprojBracket f κ₁ κ₂ a b k).1 ∧
      (itpUnprojBracket f κ₁ κ₂ a b k).1 ≤ (itpUnprojBracket f κ₁ κ₂ a b k).2 ∧
      (itpUnprojBracket f κ₁ κ₂ a b k).2 ≤ b ∧
      f (itpUnprojBracket f κ₁ κ₂ a b k).1 * f (itpUnprojBracket f κ₁ κ₂ a b k).2 ≤ 0 := by
  induction k with
  | zero => exact ⟨le_rfl, hab, le_rfl, hsign⟩
  | succ k ih =>
    obtain ⟨ha_k, hab_k, hb_k, hsign_k⟩ := ih
    set u := (itpUnprojBracket f κ₁ κ₂ a b k).1
    set v := (itpUnprojBracket f κ₁ κ₂ a b k).2
    set x := itpTruncate u v (itpRegulaFalsi f u v) κ₁ κ₂
    have hx := itpTruncate_mem_Icc hab_k (itpRegulaFalsi_mem_Icc hab_k hsign_k) hκ₁ κ₂
    rw [itpUnprojBracket_succ, itpUnprojStep_def]; dsimp only
    split_ifs with hfx hcond
    · exact ⟨ha_k.trans hx.1, le_rfl, hx.2.trans hb_k, by rw [hfx, mul_zero]⟩
    · refine ⟨ha_k.trans hx.1, hx.2, hb_k, ?_⟩
      rcases hcond with hpos | ⟨_, hle⟩
      · have hfu_sq : 0 < f u ^ 2 :=
          sq_pos_of_ne_zero fun hu0 ↦ by rw [hu0, zero_mul] at hpos; exact (lt_irrefl 0) hpos
        exact nonpos_of_mul_nonpos_left (by
          rw [show (f x * f v) * f u ^ 2 = (f u * f x) * (f u * f v) by ring]
          exact mul_nonpos_of_nonneg_of_nonpos hpos.le hsign_k) hfu_sq
      · exact hle
    · push Not at hcond; exact ⟨ha_k, hx.1, hx.2.trans hb_k, hcond.1⟩

/-- Nestedness of unprojected ITP brackets: when $a \le b$, $f(a) f(b) \le 0$, and
$0 \le \kappa_1$, $[a_{k+1}, b_{k+1}] \subseteq [a_k, b_k]$ for all $k \in \mathbb{N}$. -/
theorem itpUnprojBracket_nested {f : ℝ → ℝ} {κ₁ : ℝ} (κ₂ : ℝ) {a b : ℝ}
    (hab : a ≤ b) (hsign : f a * f b ≤ 0) (hκ₁ : 0 ≤ κ₁) (k : ℕ) :
    (itpUnprojBracket f κ₁ κ₂ a b k).1 ≤ (itpUnprojBracket f κ₁ κ₂ a b (k + 1)).1 ∧
      (itpUnprojBracket f κ₁ κ₂ a b (k + 1)).2 ≤ (itpUnprojBracket f κ₁ κ₂ a b k).2 := by
  obtain ⟨_, hab_k, _, hsign_k⟩ := itpUnprojBracket_invariants κ₂ hab hsign hκ₁ k
  set u := (itpUnprojBracket f κ₁ κ₂ a b k).1; set v := (itpUnprojBracket f κ₁ κ₂ a b k).2
  have hx := itpTruncate_mem_Icc hab_k (itpRegulaFalsi_mem_Icc hab_k hsign_k) hκ₁ κ₂
  rw [itpUnprojBracket_succ, itpUnprojStep_def]; dsimp only
  split_ifs <;> exact ⟨by first | exact hx.1 | exact le_rfl,
    by first | exact hx.2 | exact le_rfl⟩

private lemma itpUnprojBracket_width_antitone {f : ℝ → ℝ} {κ₁ : ℝ} (κ₂ : ℝ) {a b : ℝ}
    (hab : a ≤ b) (hsign : f a * f b ≤ 0) (hκ₁ : 0 ≤ κ₁) :
    Antitone (fun k ↦ (itpUnprojBracket f κ₁ κ₂ a b k).2 -
      (itpUnprojBracket f κ₁ κ₂ a b k).1) :=
  antitone_nat_of_succ_le fun k ↦ by
    have h := itpUnprojBracket_nested (f := f) κ₂ hab hsign hκ₁ k; linarith

private lemma itpTruncate_abs_sub_midpoint_le_sub_min {u v x_f κ₁ κ₂ : ℝ}
    (hx : x_f ∈ Set.Icc u v) :
    |itpTruncate u v x_f κ₁ κ₂ - (u + v) / 2| ≤
      (v - u) / 2 - min (κ₁ * (v - u) ^ κ₂) ((v - u) / 2) := by
  rw [itpTruncate_abs_sub_midpoint_eq]
  have hmid : |x_f - (u + v) / 2| ≤ (v - u) / 2 :=
    abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact max_le (by linarith [min_le_left (κ₁ * (v - u) ^ κ₂) ((v - u) / 2)])
    (by linarith [min_le_right (κ₁ * (v - u) ^ κ₂) ((v - u) / 2)])

/-- Single-step width contraction for unprojected ITP: whenever $a \le b$, $f(a) f(b) \le 0$,
$0 < \kappa_1$, and $a_k < b_k$, the next iterate either collapses to an exact root
$a_{k+1} = b_{k+1}$ or strictly contracts the width by at least
$\min(\kappa_1 W_k^{\kappa_2}, W_k / 2)$. -/
theorem itpUnprojBracket_width_step {f : ℝ → ℝ} {κ₁ κ₂ a b : ℝ}
    (hab : a ≤ b) (hsign : f a * f b ≤ 0) (hκ₁ : 0 < κ₁) (k : ℕ)
    (hk : (itpUnprojBracket f κ₁ κ₂ a b k).1 < (itpUnprojBracket f κ₁ κ₂ a b k).2) :
    let ab' := itpUnprojBracket f κ₁ κ₂ a b (k + 1)
    let w := (itpUnprojBracket f κ₁ κ₂ a b k).2 - (itpUnprojBracket f κ₁ κ₂ a b k).1
    (ab'.1 = ab'.2 ∧ f ab'.1 = 0) ∨
      (0 < ab'.2 - ab'.1 ∧ ab'.2 - ab'.1 ≤ w - min (κ₁ * w ^ κ₂) (w / 2)) := by
  intro ab' w
  obtain ⟨_, _, _, hsign_k⟩ := itpUnprojBracket_invariants (f := f) κ₂ hab hsign hκ₁.le k
  set u := (itpUnprojBracket f κ₁ κ₂ a b k).1; set v := (itpUnprojBracket f κ₁ κ₂ a b k).2
  have hdist := itpTruncate_abs_sub_midpoint_le_sub_min (κ₁ := κ₁) (κ₂ := κ₂)
    (itpRegulaFalsi_mem_Icc hk.le hsign_k)
  have hmin_pos : 0 < min (κ₁ * w ^ κ₂) (w / 2) :=
    lt_min (mul_pos hκ₁ (Real.rpow_pos_of_pos (sub_pos.mpr hk) κ₂)) (half_pos (sub_pos.mpr hk))
  have hx_lt := abs_lt.mp (hdist.trans_lt (by linarith : w / 2 - min (κ₁ * w ^ κ₂) (w / 2) < w / 2))
  rw [abs_le] at hdist
  rw [show ab' = itpUnprojStep f κ₁ κ₂ (u, v) from itpUnprojBracket_succ f κ₁ κ₂ a b k,
    itpUnprojStep_def]; dsimp only
  split_ifs with hfx
  · exact Or.inl ⟨rfl, hfx⟩
  · exact Or.inr ⟨by linarith [hx_lt.2], by linarith [hdist.1]⟩
  · exact Or.inr ⟨by linarith [hx_lt.1], by linarith [hdist.2]⟩

end UnprojectedIteration

section GlobalConvergence

/-- Unconditional global width convergence of unprojected ITP: for any $f : \mathbb{R} \to
\mathbb{R}$ with $a \le b$, $f(a) f(b) \le 0$, $\kappa_1 > 0$, and $\kappa_2 > 0$, the bracket
widths $b_k^{\mathrm{unp}} - a_k^{\mathrm{unp}}$ converge to $0$ as $k \to \infty$. -/
theorem tendsto_itpUnprojBracket_width_zero {f : ℝ → ℝ} {κ₁ κ₂ a b : ℝ}
    (hab : a ≤ b) (hsign : f a * f b ≤ 0) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) :
    Tendsto
      (fun k ↦ (itpUnprojBracket f κ₁ κ₂ a b k).2 - (itpUnprojBracket f κ₁ κ₂ a b k).1)
      atTop (𝓝 0) := by
  let W : ℕ → ℝ := fun k ↦
    (itpUnprojBracket f κ₁ κ₂ a b k).2 - (itpUnprojBracket f κ₁ κ₂ a b k).1
  have hW_nn : ∀ k : ℕ, 0 ≤ W k := fun k ↦
    sub_nonneg.mpr (itpUnprojBracket_invariants (f := f) κ₂ hab hsign hκ₁.le k).2.1
  have hW_bdd : BddBelow (Set.range W) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hW_nn k⟩
  have htend : Tendsto W atTop (𝓝 (⨅ k, W k)) :=
    tendsto_atTop_ciInf (itpUnprojBracket_width_antitone κ₂ hab hsign hκ₁.le) hW_bdd
  rcases (le_ciInf hW_nn).eq_or_lt with h0 | hpos
  · change Tendsto W atTop (𝓝 0); rwa [← h0] at htend
  · exfalso
    set L : ℝ := ⨅ k, W k
    set c₀ : ℝ := min (κ₁ * L ^ κ₂) (L / 2)
    have hc₀_pos : 0 < c₀ := lt_min (mul_pos hκ₁ (Real.rpow_pos_of_pos hpos κ₂)) (half_pos hpos)
    have hstep_dec : ∀ k : ℕ, W (k + 1) ≤ W k - c₀ := fun k ↦ by
      have hL_le : L ≤ W k := ciInf_le hW_bdd k
      have hL_succ : L ≤ W (k + 1) := ciInf_le hW_bdd (k + 1)
      rcases itpUnprojBracket_width_step hab hsign hκ₁ k (sub_pos.mp (hpos.trans_le hL_le)) with
        ⟨heq, _⟩ | ⟨_, hdec⟩
      · have hW0 : W (k + 1) = 0 := sub_eq_zero.mpr heq.symm; linarith
      · have hc₀_le : c₀ ≤ min (κ₁ * (W k) ^ κ₂) (W k / 2) := le_min
          ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hpos.le hL_le hκ₂.le) hκ₁.le))
          ((min_le_right _ _).trans (by linarith))
        exact hdec.trans (by linarith)
    have hbound : ∀ k : ℕ, W k ≤ W 0 - (k : ℝ) * c₀ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => have h := hstep_dec k; push_cast; linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (W 0 / c₀)
    linarith [(div_lt_iff₀ hc₀_pos).mp hK, hbound K, hW_nn K]

/-- Nested-interval convergence to a limit root: if $f$ is continuous on $[a, b]$ with $a \le b$,
$f(a) f(b) \le 0$, $\kappa_1 > 0$, and $\kappa_2 > 0$, then there exists a root $x^* \in [a, b]$
belonging to every unprojected ITP bracket $[a_k, b_k]$ such that $a_k \to x^*$ and
$b_k \to x^*$. -/
theorem exists_root_tendsto_itpUnprojBracket {f : ℝ → ℝ} {κ₁ κ₂ a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hab : a ≤ b) (hsign : f a * f b ≤ 0)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) :
    ∃ x_star ∈ Set.Icc a b, f x_star = 0 ∧
      (∀ k : ℕ, x_star ∈ Set.Icc (itpUnprojBracket f κ₁ κ₂ a b k).1
        (itpUnprojBracket f κ₁ κ₂ a b k).2) ∧
      Tendsto (fun k ↦ (itpUnprojBracket f κ₁ κ₂ a b k).1) atTop (𝓝 x_star) ∧
      Tendsto (fun k ↦ (itpUnprojBracket f κ₁ κ₂ a b k).2) atTop (𝓝 x_star) := by
  let lhs : ℕ → ℝ := fun k ↦ (itpUnprojBracket f κ₁ κ₂ a b k).1
  let rhs : ℕ → ℝ := fun k ↦ (itpUnprojBracket f κ₁ κ₂ a b k).2
  have hlhs_mono : Monotone lhs :=
    monotone_nat_of_le_succ fun k ↦ (itpUnprojBracket_nested κ₂ hab hsign hκ₁.le k).1
  have hrhs_anti : Antitone rhs :=
    antitone_nat_of_succ_le fun k ↦ (itpUnprojBracket_nested κ₂ hab hsign hκ₁.le k).2
  have hbdd : BddAbove (Set.range lhs) := ⟨b, by
    rintro _ ⟨k, rfl⟩
    obtain ⟨_, hab_k, hb_k, _⟩ := itpUnprojBracket_invariants (f := f) κ₂ hab hsign hκ₁.le k
    exact hab_k.trans hb_k⟩
  let x_star : ℝ := ⨆ k : ℕ, lhs k
  have hx_mem_all : ∀ k : ℕ, x_star ∈ Set.Icc (lhs k) (rhs k) := fun k ↦
    ⟨le_ciSup hbdd k, ciSup_le fun i ↦
      (hlhs_mono (le_max_left i k)).trans ((itpUnprojBracket_invariants (f := f) κ₂ hab hsign
        hκ₁.le (max i k)).2.1.trans (hrhs_anti (le_max_right i k)))⟩
  have hx_mem : x_star ∈ Set.Icc a b := by simpa [lhs, rhs] using hx_mem_all 0
  have hlhs_tend : Tendsto lhs atTop (𝓝 x_star) := tendsto_atTop_ciSup hlhs_mono hbdd
  have hrhs_tend : Tendsto rhs atTop (𝓝 x_star) := by
    have hsum := hlhs_tend.add (tendsto_itpUnprojBracket_width_zero (f := f) hab hsign hκ₁ hκ₂)
    rw [add_zero] at hsum; exact hsum.congr fun k ↦ by simp only [lhs, rhs]; ring
  have hlhs_w : Tendsto lhs atTop (𝓝[Set.Icc a b] x_star) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within lhs hlhs_tend
      (Eventually.of_forall fun k ↦
        let h := itpUnprojBracket_invariants (f := f) κ₂ hab hsign hκ₁.le k
        ⟨h.1, h.2.1.trans h.2.2.1⟩)
  have hrhs_w : Tendsto rhs atTop (𝓝[Set.Icc a b] x_star) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within rhs hrhs_tend
      (Eventually.of_forall fun k ↦
        let h := itpUnprojBracket_invariants (f := f) κ₂ hab hsign hκ₁.le k
        ⟨h.1.trans h.2.1, h.2.2.1⟩)
  have hf_prod_nonpos : f x_star * f x_star ≤ 0 := le_of_tendsto
    (((hf x_star hx_mem).tendsto.comp hlhs_w).mul ((hf x_star hx_mem).tendsto.comp hrhs_w))
    (Eventually.of_forall fun k ↦
      (itpUnprojBracket_invariants (f := f) κ₂ hab hsign hκ₁.le k).2.2.2)
  exact ⟨x_star, hx_mem, by nlinarith, hx_mem_all, hlhs_tend, hrhs_tend⟩

end GlobalConvergence

section LocalRegulaFalsi

/-- Mean-Value-Theorem quadratic linear-approximation remainder bound: if $x^*, x \in I \coloneqq
[a, b] \cap [x^* - \rho, x^* + \rho]$ with $f(x^*) = 0$, $f$ has derivative $f'$ on $I$, and
$|f'(t) - f'(x^*)| \le L |t - x^*|$ on $I$, then $|f(x) - f'(x^*)(x - x^*)| \le L (x - x^*)^2$. -/
theorem abs_sub_deriv_mul_le_of_lipDeriv {f f' : ℝ → ℝ} {a b x_star ρ L x : ℝ}
    (hx_star : x_star ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ))
    (hx : x ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ)) (hfx : f x_star = 0)
    (hderiv : ∀ t ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ), HasDerivAt f (f' t) t)
    (hlip : ∀ t ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ),
      |f' t - f' x_star| ≤ L * |t - x_star|) :
    |f x - f' x_star * (x - x_star)| ≤ L * (x - x_star) ^ 2 := by
  rcases eq_or_ne x x_star with rfl | hx_ne
  · simp [hfx]
  have hL : 0 ≤ L := by
    have h1 := hlip x hx; have hpos := abs_pos.mpr (sub_ne_zero.mpr hx_ne)
    nlinarith [abs_nonneg (f' x - f' x_star)]
  let I : Set ℝ := Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ)
  let S : Set ℝ := Set.Icc (min x x_star) (max x x_star)
  have hmin : min x x_star ∈ I := by
    rcases le_total x x_star with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;> assumption
  have hmax : max x x_star ∈ I := by
    rcases le_total x x_star with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> assumption
  have hS_sub : S ⊆ I := ((convex_Icc a b).inter (convex_Icc _ _)).ordConnected.out hmin hmax
  let g : ℝ → ℝ := fun t ↦ f t - f' x_star * (t - x_star)
  have hg_deriv : ∀ t ∈ S, HasDerivWithinAt g (f' t - f' x_star) S t := fun t ht ↦
    ((hderiv t (hS_sub ht)).sub (by simpa using
      ((hasDerivAt_id t).sub_const x_star).const_mul (f' x_star))).hasDerivWithinAt
  have hg_bound : ∀ t ∈ S, ‖f' t - f' x_star‖ ≤ L * |x - x_star| := fun t ht ↦ by
    have ht_le : |t - x_star| ≤ |x - x_star| := by
      rw [abs_le]
      rcases le_total x x_star with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        exact ⟨by linarith [(min_eq_left h) ▸ ht.1], by linarith [(max_eq_right h) ▸ ht.2]⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        exact ⟨by linarith [(min_eq_right h) ▸ ht.1], by linarith [(max_eq_left h) ▸ ht.2]⟩
    simpa [Real.norm_eq_abs] using (hlip t (hS_sub ht)).trans (mul_le_mul_of_nonneg_left ht_le hL)
  have hconv : Convex ℝ S := convex_Icc (min x x_star) (max x x_star)
  have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bound
    ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
  have hgx_star : g x_star = 0 := by simp [g, hfx]
  have hrhs_eq : L * |x - x_star| * |x - x_star| = L * (x - x_star) ^ 2 := by
    rw [mul_assoc, ← sq, sq_abs]
  simpa [g, hgx_star, Real.norm_eq_abs, hrhs_eq] using hmvt

private lemma mvt_deriv_between_of_lipDeriv {f f' : ℝ → ℝ} {a b x_star ρ L u v : ℝ}
    (hL : 0 ≤ L)
    (hderiv : ∀ t ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ), HasDerivAt f (f' t) t)
    (hlip : ∀ t ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ),
      |f' t - f' x_star| ≤ L * |t - x_star|)
    (hLρ : L * ρ < (1 / 2) * |f' x_star|)
    (hu : u ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ))
    (hv : v ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ)) (huv : u < v) :
    ∃ c ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ),
      f v - f u = f' c * (v - u) ∧ |f' c - f' x_star| < (1 / 2) * |f' x_star| := by
  let I : Set ℝ := Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ)
  have huv_sub : Set.Icc u v ⊆ I := ((convex_Icc a b).inter (convex_Icc _ _)).ordConnected.out hu hv
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' huv
    (fun t ht ↦ (hderiv t (huv_sub ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (huv_sub (Set.Ioo_subset_Icc_self ht)))
  have hc_I : c ∈ I := huv_sub (Set.Ioo_subset_Icc_self hc_mem)
  have hc_dist : |c - x_star| ≤ ρ := abs_le.mpr ⟨by linarith [hc_I.2.1], by linarith [hc_I.2.2]⟩
  have hdiff_lt := (hlip c hc_I).trans_lt ((mul_le_mul_of_nonneg_left hc_dist hL).trans_lt hLρ)
  have hfv_fu : f v - f u = f' c * (v - u) := by
    have hne : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'; field_simp [hne] at hc_eq; linarith
  exact ⟨c, hc_I, hfv_fu, hdiff_lt⟩

private lemma strictMonoOn_mul_deriv_of_lipDeriv {f f' : ℝ → ℝ} {a b x_star ρ L : ℝ}
    (hL : 0 ≤ L) (hf'0 : f' x_star ≠ 0)
    (hderiv : ∀ t ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ), HasDerivAt f (f' t) t)
    (hlip : ∀ t ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ),
      |f' t - f' x_star| ≤ L * |t - x_star|)
    (hLρ : L * ρ < (1 / 2) * |f' x_star|) :
    StrictMonoOn (fun t ↦ f t * f' x_star) (Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ)) := by
  intro u hu v hv huv
  obtain ⟨c, _, hfv_fu, hdiff_lt⟩ := mvt_deriv_between_of_lipDeriv hL hderiv hlip hLρ hu hv huv
  have hprod_pos : 0 < f' c * f' x_star := by
    have h1 : -((1 / 2) * |f' x_star| * |f' x_star|) < (f' c - f' x_star) * f' x_star := by
      have hle := abs_lt.mp hdiff_lt
      rcases lt_or_gt_of_ne hf'0 with hneg | hpos
      · rw [abs_of_neg hneg] at hle ⊢; nlinarith [hle.2]
      · rw [abs_of_pos hpos] at hle ⊢; nlinarith [hle.1]
    have hsq : f' x_star * f' x_star = |f' x_star| * |f' x_star| := by rw [← sq, ← sq, sq_abs]
    have hpos_sq := mul_self_pos.mpr (abs_ne_zero.mpr hf'0)
    nlinarith [show f' c * f' x_star = f' x_star * f' x_star + (f' c - f' x_star) * f' x_star by
      ring]
  have hpos_mul : 0 < (f v - f u) * f' x_star := by
    rw [hfv_fu, show f' c * (v - u) * f' x_star = (f' c * f' x_star) * (v - u) by ring]
    exact mul_pos hprod_pos (sub_pos.mpr huv)
  linarith

/-- Lower bound on secant denominator $|f(u) - f(v)| \ge \frac{1}{2} |f'(x^*)| (v - u)$ for
$u < v$ in $I \coloneqq [a, b] \cap [x^* - \rho, x^* + \rho]$ under $L \rho < \frac{1}{2}
|f'(x^*)|$. -/
theorem abs_sub_ge_of_lipDeriv {f f' : ℝ → ℝ} {a b x_star ρ L u v : ℝ}
    (hL : 0 ≤ L) (hf'0 : f' x_star ≠ 0)
    (hderiv : ∀ t ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ), HasDerivAt f (f' t) t)
    (hlip : ∀ t ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ),
      |f' t - f' x_star| ≤ L * |t - x_star|)
    (hLρ : L * ρ < (1 / 2) * |f' x_star|)
    (hu : u ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ))
    (hv : v ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ)) (huv : u < v) :
    (1 / 2) * |f' x_star| * (v - u) ≤ |f u - f v| ∧ f v ≠ f u := by
  obtain ⟨c, _, hfv_fu, hdiff_lt⟩ := mvt_deriv_between_of_lipDeriv hL hderiv hlip hLρ hu hv huv
  have hfc_ge : (1 / 2) * |f' x_star| < |f' c| := by
    have htri := abs_sub_abs_le_abs_sub (f' x_star) (f' c); rw [abs_sub_comm] at htri; linarith
  have habs_eq : |f u - f v| = |f' c| * (v - u) := by
    rw [abs_sub_comm, hfv_fu, abs_mul, abs_of_pos (sub_pos.mpr huv)]
  have hle : (1 / 2) * |f' x_star| * (v - u) ≤ |f u - f v| :=
    habs_eq ▸ mul_le_mul_of_nonneg_right hfc_ge.le (sub_nonneg.mpr huv.le)
  have hpos_den : 0 < (1 / 2) * |f' x_star| * (v - u) :=
    mul_pos (mul_pos (by norm_num) (abs_pos.mpr hf'0)) (sub_pos.mpr huv)
  exact ⟨hle, fun heq ↦ by rw [heq, sub_self, abs_zero] at hle; linarith⟩

/-- Local quadratic Regula Falsi estimate: for $u \le x^* \le v$ with $u < v$ inside $I \coloneqq
[a, b] \cap [x^* - \rho, x^* + \rho]$ satisfying $f(x^*) = 0$, $f'(x^*) \ne 0$, local Lipschitz
derivative bound $L$, and $L \rho < \frac{1}{2}|f'(x^*)|$, the Regula Falsi estimate satisfies
$|x_f(f; u, v) - x^*| \le \frac{2 L}{|f'(x^*)|}(x^* - u)(v - x^*) \le \frac{L}{2 |f'(x^*)|}
(v - u)^2$. -/
theorem abs_itpRegulaFalsi_sub_le_of_lipDeriv {f f' : ℝ → ℝ} {a b x_star ρ L u v : ℝ}
    (hx_star : x_star ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ))
    (hfx : f x_star = 0) (hL : 0 ≤ L) (hf'0 : f' x_star ≠ 0)
    (hderiv : ∀ t ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ), HasDerivAt f (f' t) t)
    (hlip : ∀ t ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ),
      |f' t - f' x_star| ≤ L * |t - x_star|)
    (hLρ : L * ρ < (1 / 2) * |f' x_star|)
    (hu : u ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ))
    (hv : v ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ))
    (hux : u ≤ x_star) (hxv : x_star ≤ v) (huv : u < v) :
    |itpRegulaFalsi f u v - x_star| ≤
        (2 * L / |f' x_star|) * (x_star - u) * (v - x_star) ∧
      (2 * L / |f' x_star|) * (x_star - u) * (v - x_star) ≤
        (L / (2 * |f' x_star|)) * (v - u) ^ 2 := by
  obtain ⟨hden_ge, hne⟩ := abs_sub_ge_of_lipDeriv hL hf'0 hderiv hlip hLρ hu hv huv
  have hRu := abs_sub_deriv_mul_le_of_lipDeriv hx_star hu hfx hderiv hlip
  have hRv := abs_sub_deriv_mul_le_of_lipDeriv hx_star hv hfx hderiv hlip
  set α : ℝ := x_star - u; set β : ℝ := v - x_star
  have hα : 0 ≤ α := sub_nonneg.mpr hux; have hβ : 0 ≤ β := sub_nonneg.mpr hxv
  set Ru : ℝ := f u - f' x_star * (u - x_star); set Rv : ℝ := f v - f' x_star * (v - x_star)
  have hdiff_id : itpRegulaFalsi f u v - x_star = -(α * Rv + β * Ru) / (f v - f u) := by
    rw [itpRegulaFalsi_eq_weighted_avg hne]; field_simp [sub_ne_zero.mpr hne]
    simp only [α, β, Ru, Rv]; ring
  have hnum_le : |α * Rv + β * Ru| ≤ L * α * β * (v - u) := by
    have hRu' : |Ru| ≤ L * α ^ 2 := by
      simpa [Ru, α, show (x_star - u) ^ 2 = (u - x_star) ^ 2 by ring] using hRu
    calc |α * Rv + β * Ru| ≤ α * |Rv| + β * |Ru| := by
          simpa [abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ] using abs_add_le (α * Rv) (β * Ru)
      _ ≤ α * (L * β ^ 2) + β * (L * α ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hRv hα) (mul_le_mul_of_nonneg_left hRu' hβ)
      _ = L * α * β * (v - u) := by simp only [α, β]; ring
  have hne_vu : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
  have hne_f : |f' x_star| ≠ 0 := abs_ne_zero.mpr hf'0
  have hrf_bound : |itpRegulaFalsi f u v - x_star| ≤
      (2 * L / |f' x_star|) * (x_star - u) * (v - x_star) := by
    rw [hdiff_id, abs_div, abs_neg, abs_sub_comm (f v) (f u)]
    calc |α * Rv + β * Ru| / |f u - f v|
        ≤ (L * α * β * (v - u)) / ((1 / 2) * |f' x_star| * (v - u)) :=
          div_le_div₀ (mul_nonneg (mul_nonneg (mul_nonneg hL hα) hβ) (sub_nonneg.mpr huv.le))
            hnum_le (mul_pos (mul_pos (by norm_num) (abs_pos.mpr hf'0)) (sub_pos.mpr huv)) hden_ge
      _ = (2 * L / |f' x_star|) * (x_star - u) * (v - x_star) := by
          field_simp [hne_vu, hne_f]; ring
  have hprod_le : 4 * (x_star - u) * (v - x_star) ≤ (v - u) ^ 2 := by
    linarith [sq_nonneg ((x_star - u) - (v - x_star))]
  have hcoeff : 0 ≤ L / (2 * |f' x_star|) :=
    div_nonneg hL (mul_nonneg (by norm_num) (abs_nonneg _))
  have hquad_bound : (2 * L / |f' x_star|) * (x_star - u) * (v - x_star) ≤
      (L / (2 * |f' x_star|)) * (v - u) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hprod_le hcoeff
    have heq : (2 * L / |f' x_star|) * (x_star - u) * (v - x_star) =
        (L / (2 * |f' x_star|)) * (4 * (x_star - u) * (v - x_star)) := by
      field_simp [hne_f]; ring
    exact heq ▸ hmul
  exact ⟨hrf_bound, hquad_bound⟩

end LocalRegulaFalsi

section TwoStepContraction

private lemma root_eq_of_mem_all_itpUnprojBracket {f : ℝ → ℝ} {κ₁ κ₂ a b x_star : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hab : a ≤ b) (hsign : f a * f b ≤ 0)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hx_mem : ∀ k : ℕ, x_star ∈ Set.Icc (itpUnprojBracket f κ₁ κ₂ a b k).1
      (itpUnprojBracket f κ₁ κ₂ a b k).2) :
    f x_star = 0 := by
  obtain ⟨r, _, hr_root, hr_mem, _, _⟩ :=
    exists_root_tendsto_itpUnprojBracket hf hab hsign hκ₁ hκ₂
  have hdist : ∀ k : ℕ, |x_star - r| ≤
      (itpUnprojBracket f κ₁ κ₂ a b k).2 - (itpUnprojBracket f κ₁ κ₂ a b k).1 := fun k ↦
    abs_le.mpr ⟨by linarith [(hx_mem k).1, (hr_mem k).2], by linarith [(hx_mem k).2, (hr_mem k).1]⟩
  have hzero : |x_star - r| = 0 := le_antisymm
    (ge_of_tendsto (tendsto_itpUnprojBracket_width_zero (f := f) hab hsign hκ₁ hκ₂)
      (Eventually.of_forall hdist)) (abs_nonneg _)
  simpa [sub_eq_zero.mp (abs_eq_zero.mp hzero)] using hr_root

private lemma itpUnprojStep_lt_of_mono {f f' : ℝ → ℝ} {a b x_star ρ : ℝ} (κ₁ κ₂ : ℝ) {u v : ℝ}
    (hI_sub_u : u ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ))
    (hI_sub_v : v ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ))
    (hI_sub_x : x_star ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ))
    (hfx : f x_star = 0) (hux : u ≤ x_star) (huv : u < v) (hfuv : f u * f v ≤ 0) (hκ₁ : 0 < κ₁)
    (hmono : StrictMonoOn (fun t ↦ f t * f' x_star)
      (Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ))) (hf'0 : f' x_star ≠ 0) :
    let x := itpTruncate u v (itpRegulaFalsi f u v) κ₁ κ₂
    let ab' := itpUnprojStep f κ₁ κ₂ (u, v)
    (f x = 0 → ab' = (x, x)) ∧ (f x ≠ 0 → x < x_star → ab' = (x, v)) ∧
      (f x ≠ 0 → x_star < x → ab' = (u, x)) := by
  intro x ab'
  have hmin_pos : 0 < min (κ₁ * (v - u) ^ κ₂) ((v - u) / 2) :=
    lt_min (mul_pos hκ₁ (Real.rpow_pos_of_pos (sub_pos.mpr huv) κ₂)) (half_pos (sub_pos.mpr huv))
  have hdist := (itpTruncate_abs_sub_midpoint_le_sub_min (κ₁ := κ₁) (κ₂ := κ₂)
    (itpRegulaFalsi_mem_Icc huv.le hfuv)).trans_lt (by linarith :
      (v - u) / 2 - min (κ₁ * (v - u) ^ κ₂) ((v - u) / 2) < (v - u) / 2)
  have hx_mem : x ∈ Set.Ioo u v :=
    ⟨by linarith [(abs_lt.mp hdist).1], by linarith [(abs_lt.mp hdist).2]⟩
  have hx_I : x ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ) :=
    ((convex_Icc a b).inter (convex_Icc _ _)).ordConnected.out
      hI_sub_u hI_sub_v ⟨hx_mem.1.le, hx_mem.2.le⟩
  refine ⟨fun h0 ↦ itpUnprojStep_of_eq_zero κ₁ κ₂ (u, v) h0, fun _ hxx ↦ ?_, fun _ hxx ↦ ?_⟩
  · have hmul_pos : 0 < (f u * f x) * (f' x_star) ^ 2 := by
      rw [show (f u * f x) * (f' x_star) ^ 2 = (f u * f' x_star) * (f x * f' x_star) by ring]
      exact mul_pos_of_neg_of_neg
        (by simpa [hfx] using hmono hI_sub_u hI_sub_x (hx_mem.1.trans hxx))
        (by simpa [hfx] using hmono hx_I hI_sub_x hxx)
    exact itpUnprojStep_of_zero_lt κ₁ κ₂ (u, v) (pos_of_mul_pos_left hmul_pos (sq_nonneg _))
  · have hfu_nonpos : f u * f' x_star ≤ 0 := by
      rcases hux.eq_or_lt with rfl | hlt
      · simp [hfx]
      · exact (by simpa [hfx] using hmono hI_sub_u hI_sub_x hlt : f u * f' x_star < 0).le
    have hfx_pos : 0 < f x * f' x_star := by simpa [hfx] using hmono hI_sub_x hx_I hxx
    have hfv_pos : 0 < f v * f' x_star := by
      simpa [hfx] using hmono hI_sub_x hI_sub_v (hxx.trans hx_mem.2)
    have hleft_le : f u * f x ≤ 0 := nonpos_of_mul_nonpos_left (by
      rw [show (f u * f x) * (f' x_star) ^ 2 = (f u * f' x_star) * (f x * f' x_star) by ring]
      exact mul_nonpos_of_nonpos_of_nonneg hfu_nonpos hfx_pos.le) (sq_pos_of_ne_zero hf'0)
    have hright_pos : 0 < f x * f v := pos_of_mul_pos_left (by
      rw [show (f x * f v) * (f' x_star) ^ 2 = (f x * f' x_star) * (f v * f' x_star) by ring]
      exact mul_pos hfx_pos hfv_pos) (sq_nonneg _)
    exact itpUnprojStep_of_le_zero_lt κ₁ κ₂ (u, v) hleft_le hright_pos

private lemma two_step_delta_gt {κ₁ κ₂ C_2 M w w₁ : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂_gt : 1 < κ₂) (hκ₂_le : κ₂ ≤ 2) (hC2_nn : 0 ≤ C_2)
    (hw_pos : 0 < w) (hw_le_one : w ≤ 1) (hw1_pos : 0 < w₁)
    (hM_ge : (C_2 / κ₁) ^ (1 / (κ₂ - 1)) ≤ M) (hw1_large : M * w ^ κ₂ < w₁) :
    C_2 * w ^ κ₂ * w₁ < κ₁ * w₁ ^ κ₂ := by
  rcases hC2_nn.eq_or_lt with hC2_zero | _
  · rw [← hC2_zero, zero_mul, zero_mul]; exact mul_pos hκ₁ (Real.rpow_pos_of_pos hw1_pos κ₂)
  have hκ₂_sub_pos : 0 < κ₂ - 1 := by linarith
  have hlt_pow := (mul_le_mul_of_nonneg_right hM_ge (Real.rpow_nonneg hw_pos.le κ₂)).trans_lt
    hw1_large
  have hpow_lt := Real.rpow_lt_rpow
    (mul_nonneg (Real.rpow_nonneg (div_nonneg hC2_nn hκ₁.le) _) (Real.rpow_nonneg hw_pos.le _))
    hlt_pow hκ₂_sub_pos
  have hlhs_simp : ((C_2 / κ₁) ^ (1 / (κ₂ - 1)) * w ^ κ₂) ^ (κ₂ - 1) =
      (C_2 / κ₁) * w ^ (κ₂ * (κ₂ - 1)) := by
    rw [Real.mul_rpow (Real.rpow_nonneg (div_nonneg hC2_nn hκ₁.le) _)
        (Real.rpow_nonneg hw_pos.le _),
      ← Real.rpow_mul (div_nonneg hC2_nn hκ₁.le), ← Real.rpow_mul hw_pos.le,
      one_div_mul_cancel hκ₂_sub_pos.ne', Real.rpow_one]
  rw [hlhs_simp] at hpow_lt
  have hmul_cmp : (C_2 / κ₁) * w ^ κ₂ < w₁ ^ (κ₂ - 1) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hw_pos hw_le_one (by nlinarith))
      (div_nonneg hC2_nn hκ₁.le)).trans_lt hpow_lt
  have hmul_κ₁ : C_2 * w ^ κ₂ < κ₁ * w₁ ^ (κ₂ - 1) := by
    have h1 := mul_lt_mul_of_pos_left hmul_cmp hκ₁
    rwa [← mul_assoc, mul_div_cancel₀ _ hκ₁.ne'] at h1
  have hW1_rpow : w₁ ^ (κ₂ - 1) * w₁ = w₁ ^ κ₂ := by
    calc w₁ ^ (κ₂ - 1) * w₁ = w₁ ^ (κ₂ - 1) * w₁ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = w₁ ^ ((κ₂ - 1) + 1) := (Real.rpow_add hw1_pos _ _).symm
      _ = w₁ ^ κ₂ := by ring_nf
  simpa [mul_assoc, hW1_rpow] using mul_lt_mul_of_pos_right hmul_κ₁ hw1_pos

private lemma two_step_truncate_bound {u₁ v₁ xf₁ κ₁ κ₂ x_star : ℝ}
    (hxf1_quarter : |xf₁ - x_star| < (v₁ - u₁) / 4)
    (hδ₁_gt : |xf₁ - x_star| < κ₁ * (v₁ - u₁) ^ κ₂) :
    let xt₁ := itpTruncate u₁ v₁ xf₁ κ₁ κ₂
    let δ₁ := κ₁ * (v₁ - u₁) ^ κ₂
    (4 * (x_star - u₁) < v₁ - u₁ → x_star < xt₁ ∧ xt₁ - xf₁ ≤ δ₁) ∧
      (4 * (v₁ - x_star) < v₁ - u₁ → xt₁ < x_star ∧ xf₁ - xt₁ ≤ δ₁) := by
  intro xt₁ δ₁
  set x_mid₁ : ℝ := (u₁ + v₁) / 2
  have hq_pos : 0 < (v₁ - u₁) / 4 := by linarith [abs_nonneg (xf₁ - x_star)]
  refine ⟨fun h4α ↦ ?_, fun h4β ↦ ?_⟩
  · have hxf1_lt_mid : xf₁ < x_mid₁ := by
      have hmid_gt : x_star + (v₁ - u₁) / 4 < x_mid₁ := by simp only [x_mid₁]; linarith
      linarith [(abs_lt.mp hxf1_quarter).2]
    have hxf1_sub : x_star - xf₁ < δ₁ := by linarith [(abs_lt.mp hδ₁_gt).1]
    rw [show xt₁ = itpTruncate u₁ v₁ xf₁ κ₁ κ₂ from rfl, itpTruncate_def]; dsimp only
    split_ifs with h1 h2
    · rw [abs_of_pos (sub_pos.mpr hxf1_lt_mid)] at h1; exact ⟨by linarith, h1⟩
    · exact ⟨by linarith, by ring_nf; rfl⟩
    · exact absurd hxf1_lt_mid.le h2
  · have hmid_lt_xf1 : x_mid₁ < xf₁ := by
      have hmid_lt : x_mid₁ < x_star - (v₁ - u₁) / 4 := by simp only [x_mid₁]; linarith
      linarith [(abs_lt.mp hxf1_quarter).1]
    have hxf1_sub : xf₁ - x_star < δ₁ := by linarith [(abs_lt.mp hδ₁_gt).2]
    rw [show xt₁ = itpTruncate u₁ v₁ xf₁ κ₁ κ₂ from rfl, itpTruncate_def]; dsimp only
    split_ifs with h1 h2
    · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hmid_lt_xf1)] at h1; exact ⟨by linarith, h1⟩
    · exact absurd h2 (not_le_of_gt hmid_lt_xf1)
    · exact ⟨by linarith, by ring_nf; rfl⟩

/-- Two-step superlinear contraction for unprojected ITP with $\kappa_2 \in (1, 2]$: around a
limit simple root $x^* \in \bigcap_k [a_k^{\mathrm{unp}}, b_k^{\mathrm{unp}}]$ where $f'$ is
locally Lipschitz, there exist $\rho_1 \in (0, 1]$ and $C_* > 0$ such that
$W_k^{\mathrm{unp}} \le \rho_1$ implies
$W_{k+2}^{\mathrm{unp}} \le C_* (W_k^{\mathrm{unp}})^{\kappa_2}$. -/
theorem exists_two_step_contraction_itpUnprojBracket
    {f f' : ℝ → ℝ} {κ₁ κ₂ a b x_star ρ₀ L : ℝ}
    (hab : a < b) (hsign : f a * f b ≤ 0) (hκ₁ : 0 < κ₁)
    (hκ₂_gt : 1 < κ₂) (hκ₂_le : κ₂ ≤ 2) (hcont : ContinuousOn f (Set.Icc a b))
    (hx_mem : ∀ k : ℕ, x_star ∈ Set.Icc (itpUnprojBracket f κ₁ κ₂ a b k).1
      (itpUnprojBracket f κ₁ κ₂ a b k).2)
    (hρ₀ : 0 < ρ₀) (hL : 0 ≤ L) (hf'_ne : f' x_star ≠ 0)
    (hderiv : ∀ x ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ₀) (x_star + ρ₀), HasDerivAt f (f' x) x)
    (hlip : ∀ x ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ₀) (x_star + ρ₀),
      |f' x - f' x_star| ≤ L * |x - x_star|) :
    ∃ ρ₁ ∈ Set.Ioc (0 : ℝ) 1, ∃ C_star > 0, ∀ k : ℕ,
      (itpUnprojBracket f κ₁ κ₂ a b k).2 - (itpUnprojBracket f κ₁ κ₂ a b k).1 ≤ ρ₁ →
        (itpUnprojBracket f κ₁ κ₂ a b (k + 2)).2 - (itpUnprojBracket f κ₁ κ₂ a b (k + 2)).1 ≤
          C_star * ((itpUnprojBracket f κ₁ κ₂ a b k).2 -
            (itpUnprojBracket f κ₁ κ₂ a b k).1) ^ κ₂ := by
  have hκ₂_pos : 0 < κ₂ := by linarith
  have hfx_root := root_eq_of_mem_all_itpUnprojBracket hcont hab.le hsign hκ₁ hκ₂_pos hx_mem
  let m : ℝ := (1 / 2) * |f' x_star|
  have hm_pos : 0 < m := mul_pos (by norm_num) (abs_pos.mpr hf'_ne)
  let ρ : ℝ := min ρ₀ (min (m / (L + 1)) 1)
  have hρ_pos : 0 < ρ := lt_min hρ₀ (lt_min (div_pos hm_pos (by linarith)) zero_lt_one)
  have hLρ : L * ρ < (1 / 2) * |f' x_star| := by
    have hstrict : L * (m / (L + 1)) < m := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
    exact (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hL).trans_lt
      hstrict
  let Iρ : Set ℝ := Set.Icc a b ∩ Set.Icc (x_star - ρ) (x_star + ρ)
  have hIρ_sub : Iρ ⊆ Set.Icc a b ∩ Set.Icc (x_star - ρ₀) (x_star + ρ₀) := fun _ ht ↦
    ⟨ht.1, ⟨by linarith [ht.2.1, min_le_left ρ₀ (min (m / (L + 1)) 1)],
      by linarith [ht.2.2, min_le_left ρ₀ (min (m / (L + 1)) 1)]⟩⟩
  have hderiv_ρ : ∀ x ∈ Iρ, HasDerivAt f (f' x) x := fun x hx ↦ hderiv x (hIρ_sub hx)
  have hlip_ρ : ∀ x ∈ Iρ, |f' x - f' x_star| ≤ L * |x - x_star| := fun x hx ↦ hlip x (hIρ_sub hx)
  have hmono_ρ := strictMonoOn_mul_deriv_of_lipDeriv hL hf'_ne hderiv_ρ hlip_ρ hLρ
  have hx_star_Iρ : x_star ∈ Iρ := ⟨by simpa using hx_mem 0, ⟨by linarith, by linarith⟩⟩
  let C_f : ℝ := L / (2 * |f' x_star|)
  have hCf_nn : 0 ≤ C_f := div_nonneg hL (mul_nonneg (by norm_num) (abs_nonneg _))
  let C_1 : ℝ := κ₁ + C_f
  have hC1_pos : 0 < C_1 := by linarith
  let C_2 : ℝ := (2 * L / |f' x_star|) * C_1
  have hC2_nn : 0 ≤ C_2 :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hL) (abs_nonneg _)) hC1_pos.le
  let M : ℝ := max (4 * C_1) ((C_2 / κ₁) ^ (1 / (κ₂ - 1)))
  have hM_pos : 0 < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let ρ₁ : ℝ := min ρ ((1 / (4 * (C_2 + 1))) ^ (1 / κ₂))
  have hρ₁_pos : 0 < ρ₁ := lt_min hρ_pos (Real.rpow_pos_of_pos (div_pos one_pos (by linarith)) _)
  have hρ₁_le_ρ : ρ₁ ≤ ρ := min_le_left _ _
  have hρ₁_le_one : ρ₁ ≤ 1 := hρ₁_le_ρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  let C_star : ℝ := max M (κ₁ + C_2 * ρ₁ + C_1)
  have hCstar_pos : 0 < C_star := lt_of_lt_of_le hM_pos (le_max_left _ _)
  refine ⟨ρ₁, ⟨hρ₁_pos, hρ₁_le_one⟩, C_star, hCstar_pos, fun k hk_le ↦ ?_⟩
  let W : ℕ → ℝ := fun j ↦
    (itpUnprojBracket f κ₁ κ₂ a b j).2 - (itpUnprojBracket f κ₁ κ₂ a b j).1
  change W (k + 2) ≤ C_star * (W k) ^ κ₂
  have hW_anti : Antitone W := itpUnprojBracket_width_antitone κ₂ hab.le hsign hκ₁.le
  have hinv_k := itpUnprojBracket_invariants (f := f) κ₂ hab.le hsign hκ₁.le k
  have hx_k_mem := hx_mem k
  set u := (itpUnprojBracket f κ₁ κ₂ a b k).1; set v := (itpUnprojBracket f κ₁ κ₂ a b k).2
  rcases hinv_k.2.1.eq_or_lt with heq | huv
  · have hW2_nn : 0 ≤ W (k + 2) :=
      sub_nonneg.mpr (itpUnprojBracket_invariants (f := f) κ₂ hab.le hsign hκ₁.le (k + 2)).2.1
    have hW2_le : W (k + 2) ≤ W k := hW_anti (by omega)
    rw [show W k = 0 from sub_eq_zero.mpr heq.symm, Real.zero_rpow hκ₂_pos.ne', mul_zero]; linarith
  have hWk_pos : 0 < W k := sub_pos.mpr huv
  have hWk_le_one : W k ≤ 1 := hk_le.trans hρ₁_le_one
  have hsub : ∀ {u' v' : ℝ}, a ≤ u' → v' ≤ b → u' ≤ x_star → x_star ≤ v' → v' - u' ≤ ρ →
      Set.Icc u' v' ⊆ Iρ := fun ha' hb' hux' hxv' hw' _ ht ↦
    ⟨⟨ha'.trans ht.1, ht.2.trans hb'⟩, ⟨by linarith [ht.1, hxv'], by linarith [ht.2, hux']⟩⟩
  have hIk_sub := hsub hinv_k.1 hinv_k.2.2.1 hx_k_mem.1 hx_k_mem.2 (hk_le.trans hρ₁_le_ρ)
  set xf := itpRegulaFalsi f u v; set xt := itpTruncate u v xf κ₁ κ₂
  have hrf_bound : |xf - x_star| ≤ C_f * (W k) ^ 2 :=
    let hrf := abs_itpRegulaFalsi_sub_le_of_lipDeriv hx_star_Iρ hfx_root hL hf'_ne hderiv_ρ hlip_ρ
      hLρ (hIk_sub ⟨le_rfl, huv.le⟩) (hIk_sub ⟨huv.le, le_rfl⟩) hx_k_mem.1 hx_k_mem.2 huv
    hrf.1.trans hrf.2
  have hsq_le_rpow : (W k) ^ 2 ≤ (W k) ^ κ₂ := by
    rw [show (W k) ^ 2 = (W k) ^ (2 : ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_ge hWk_pos hWk_le_one hκ₂_le
  have hxt_dist : |xt - x_star| ≤ C_1 * (W k) ^ κ₂ := calc
    |xt - x_star| = |(xt - xf) + (xf - x_star)| := by ring_nf
    _ ≤ |xt - xf| + |xf - x_star| := abs_add_le _ _
    _ ≤ κ₁ * (W k) ^ κ₂ + C_f * (W k) ^ 2 :=
      add_le_add (itpTruncate_abs_sub_regulaFalsi_le huv.le xf hκ₁.le κ₂) hrf_bound
    _ ≤ κ₁ * (W k) ^ κ₂ + C_f * (W k) ^ κ₂ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq_le_rpow hCf_nn)
    _ = C_1 * (W k) ^ κ₂ := by simp only [C_1]; ring
  have hstep1 := itpUnprojStep_lt_of_mono κ₁ κ₂ (hIk_sub ⟨le_rfl, huv.le⟩)
    (hIk_sub ⟨huv.le, le_rfl⟩) hx_star_Iρ hfx_root hx_k_mem.1 huv hinv_k.2.2.2 hκ₁ hmono_ρ hf'_ne
  dsimp only at hstep1
  by_cases hfx_xt : f xt = 0
  · have hW1_zero : W (k + 1) = 0 := by
      dsimp only [W]; rw [itpUnprojBracket_succ, hstep1.1 hfx_xt, sub_self]
    have hW2_nn : 0 ≤ W (k + 2) :=
      sub_nonneg.mpr (itpUnprojBracket_invariants (f := f) κ₂ hab.le hsign hκ₁.le (k + 2)).2.1
    have hW2_le : W (k + 2) ≤ W (k + 1) := hW_anti (by omega)
    rw [show W (k + 2) = 0 from le_antisymm (by linarith) hW2_nn]
    exact mul_nonneg hCstar_pos.le (Real.rpow_nonneg hWk_pos.le κ₂)
  have hxt_ne : xt ≠ x_star := fun heq ↦ hfx_xt (heq ▸ hfx_root)
  have hinv_k1 := itpUnprojBracket_invariants (f := f) κ₂ hab.le hsign hκ₁.le (k + 1)
  have hx_k1_mem := hx_mem (k + 1)
  set u₁ := (itpUnprojBracket f κ₁ κ₂ a b (k + 1)).1
  set v₁ := (itpUnprojBracket f κ₁ κ₂ a b (k + 1)).2
  have hmin_side : x_star - u₁ ≤ C_1 * (W k) ^ κ₂ ∨ v₁ - x_star ≤ C_1 * (W k) ^ κ₂ := by
    rcases lt_or_gt_of_ne hxt_ne with hxt_lt | hxt_gt
    · have hk1_eq : itpUnprojBracket f κ₁ κ₂ a b (k + 1) = (xt, v) := by
        rw [itpUnprojBracket_succ]; exact hstep1.2.1 hfx_xt hxt_lt
      left; rw [show u₁ = xt by simp [u₁, hk1_eq]]
      rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hxt_lt)] at hxt_dist
    · have hk1_eq : itpUnprojBracket f κ₁ κ₂ a b (k + 1) = (u, xt) := by
        rw [itpUnprojBracket_succ]; exact hstep1.2.2 hfx_xt hxt_gt
      right; rw [show v₁ = xt by simp [v₁, hk1_eq]]
      rwa [abs_of_pos (sub_pos.mpr hxt_gt)] at hxt_dist
  by_cases hW1_small : W (k + 1) ≤ M * (W k) ^ κ₂
  · exact (hW_anti (by omega)).trans (hW1_small.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hWk_pos.le κ₂)))
  have hW1_large : M * (W k) ^ κ₂ < W (k + 1) := lt_of_not_ge hW1_small
  have hW1_pos : 0 < W (k + 1) :=
    (mul_pos hM_pos (Real.rpow_pos_of_pos hWk_pos κ₂)).trans hW1_large
  have huv1 : u₁ < v₁ := sub_pos.mp hW1_pos
  have hW1_le_Wk : W (k + 1) ≤ W k := hW_anti (by omega)
  have hW1_le_ρ₁ : W (k + 1) ≤ ρ₁ := hW1_le_Wk.trans hk_le
  have hIk1_sub := hsub hinv_k1.1 hinv_k1.2.2.1 hx_k1_mem.1 hx_k1_mem.2 (hW1_le_ρ₁.trans hρ₁_le_ρ)
  set xf₁ := itpRegulaFalsi f u₁ v₁; set xt₁ := itpTruncate u₁ v₁ xf₁ κ₁ κ₂
  have hrf1_C2 : |xf₁ - x_star| ≤ C_2 * (W k) ^ κ₂ * W (k + 1) := by
    have hrf1 := (abs_itpRegulaFalsi_sub_le_of_lipDeriv hx_star_Iρ hfx_root hL hf'_ne
      hderiv_ρ hlip_ρ hLρ (hIk1_sub ⟨le_rfl, huv1.le⟩) (hIk1_sub ⟨huv1.le, le_rfl⟩)
      hx_k1_mem.1 hx_k1_mem.2 huv1).1
    have hα₁_le : x_star - u₁ ≤ W (k + 1) := by
      change x_star - u₁ ≤ v₁ - u₁; linarith [hx_k1_mem.2]
    have hβ₁_le : v₁ - x_star ≤ W (k + 1) := by
      change v₁ - x_star ≤ v₁ - u₁; linarith [hx_k1_mem.1]
    have hprod_le : (x_star - u₁) * (v₁ - x_star) ≤ (C_1 * (W k) ^ κ₂) * W (k + 1) := by
      rcases hmin_side with hα_small | hβ_small
      · exact mul_le_mul hα_small hβ₁_le (sub_nonneg.mpr hx_k1_mem.2)
          (mul_nonneg hC1_pos.le (Real.rpow_nonneg hWk_pos.le _))
      · rw [mul_comm]; exact mul_le_mul hβ_small hα₁_le (sub_nonneg.mpr hx_k1_mem.1)
          (mul_nonneg hC1_pos.le (Real.rpow_nonneg hWk_pos.le _))
    calc |xf₁ - x_star| ≤ (2 * L / |f' x_star|) * ((x_star - u₁) * (v₁ - x_star)) := by
          linarith [hrf1]
      _ ≤ (2 * L / |f' x_star|) * ((C_1 * (W k) ^ κ₂) * W (k + 1)) :=
          mul_le_mul_of_nonneg_left hprod_le
            (div_nonneg (mul_nonneg (by norm_num) hL) (abs_nonneg _))
      _ = C_2 * (W k) ^ κ₂ * W (k + 1) := by simp only [C_2]; ring
  set δ₁ : ℝ := κ₁ * (W (k + 1)) ^ κ₂
  have hδ₁_gt : |xf₁ - x_star| < δ₁ := hrf1_C2.trans_lt (two_step_delta_gt hκ₁ hκ₂_gt hκ₂_le
    hC2_nn hWk_pos hWk_le_one hW1_pos (le_max_right _ _) hW1_large)
  have hC2_Wk_lt : C_2 * (W k) ^ κ₂ < 1 / 4 := by
    have hpow2 : ((1 / (4 * (C_2 + 1))) ^ (1 / κ₂)) ^ κ₂ = 1 / (4 * (C_2 + 1)) := by
      rw [← Real.rpow_mul (div_nonneg zero_le_one (by linarith)),
        one_div_mul_cancel hκ₂_pos.ne', Real.rpow_one]
    have hWk_rpow := (Real.rpow_le_rpow hWk_pos.le (hk_le.trans (min_le_right _ _))
      hκ₂_pos.le).trans_eq hpow2
    have hmul_lt : C_2 * (1 / (4 * (C_2 + 1))) < 1 / 4 := by
      rw [mul_one_div, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    exact (mul_le_mul_of_nonneg_left hWk_rpow hC2_nn).trans_lt hmul_lt
  have hxf1_quarter : |xf₁ - x_star| < (v₁ - u₁) / 4 :=
    hrf1_C2.trans_lt (by nlinarith [hC2_Wk_lt, hW1_pos])
  have hδ₁_le : δ₁ ≤ κ₁ * (W k) ^ κ₂ :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hW1_pos.le hW1_le_Wk hκ₂_pos.le) hκ₁.le
  have hstep2 := itpUnprojStep_lt_of_mono κ₁ κ₂ (hIk1_sub ⟨le_rfl, huv1.le⟩)
    (hIk1_sub ⟨huv1.le, le_rfl⟩) hx_star_Iρ hfx_root hx_k1_mem.1 huv1 hinv_k1.2.2.2
    hκ₁ hmono_ρ hf'_ne
  dsimp only at hstep2
  by_cases hfx_xt1 : f xt₁ = 0
  · have hW2_zero : W (k + 2) = 0 := by
      dsimp only [W]; rw [itpUnprojBracket_succ, hstep2.1 hfx_xt1, sub_self]
    rw [hW2_zero]; exact mul_nonneg hCstar_pos.le (Real.rpow_nonneg hWk_pos.le κ₂)
  have htrunc2 := two_step_truncate_bound hxf1_quarter hδ₁_gt; dsimp only at htrunc2
  have hxf1_abs_ρ₁ : |xf₁ - x_star| ≤ C_2 * ρ₁ * (W k) ^ κ₂ :=
    hrf1_C2.trans ((mul_le_mul_of_nonneg_left hW1_le_ρ₁
      (mul_nonneg hC2_nn (Real.rpow_nonneg hWk_pos.le κ₂))).trans_eq (by ring))
  have hM_ge : 4 * C_1 ≤ M := le_max_left _ _
  have hW2_le_sum : W (k + 2) ≤ (κ₁ + C_2 * ρ₁ + C_1) * (W k) ^ κ₂ := by
    rcases hmin_side with hα_small | hβ_small
    · have hgt := htrunc2.1 (((by linarith : 4 * (x_star - u₁) ≤ (4 * C_1) * (W k) ^ κ₂).trans
        (mul_le_mul_of_nonneg_right hM_ge (Real.rpow_nonneg hWk_pos.le κ₂))).trans_lt hW1_large)
      have hW2_eq : W (k + 2) = xt₁ - u₁ := by
        dsimp only [W]; rw [itpUnprojBracket_succ, hstep2.2.2 hfx_xt1 hgt.1]
      calc W (k + 2) = (xt₁ - xf₁) + (xf₁ - x_star) + (x_star - u₁) := by rw [hW2_eq]; ring
        _ ≤ δ₁ + C_2 * ρ₁ * (W k) ^ κ₂ + C_1 * (W k) ^ κ₂ :=
          add_le_add (add_le_add hgt.2 (le_trans (le_abs_self _) hxf1_abs_ρ₁)) hα_small
        _ ≤ (κ₁ + C_2 * ρ₁ + C_1) * (W k) ^ κ₂ := by linarith [hδ₁_le]
    · have hlt := htrunc2.2 (((by linarith : 4 * (v₁ - x_star) ≤ (4 * C_1) * (W k) ^ κ₂).trans
        (mul_le_mul_of_nonneg_right hM_ge (Real.rpow_nonneg hWk_pos.le κ₂))).trans_lt hW1_large)
      have hW2_eq : W (k + 2) = v₁ - xt₁ := by
        dsimp only [W]; rw [itpUnprojBracket_succ, hstep2.2.1 hfx_xt1 hlt.1]
      have hxf1_sub : x_star - xf₁ ≤ C_2 * ρ₁ * (W k) ^ κ₂ := by
        linarith [(abs_le.mp hxf1_abs_ρ₁).1]
      calc W (k + 2) = (v₁ - x_star) + (x_star - xf₁) + (xf₁ - xt₁) := by rw [hW2_eq]; ring
        _ ≤ C_1 * (W k) ^ κ₂ + C_2 * ρ₁ * (W k) ^ κ₂ + δ₁ :=
          add_le_add (add_le_add hβ_small hxf1_sub) hlt.2
        _ ≤ (κ₁ + C_2 * ρ₁ + C_1) * (W k) ^ κ₂ := by linarith [hδ₁_le]
  exact hW2_le_sum.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg hWk_pos.le κ₂))

private lemma contDiff_local_lipDeriv {f : ℝ → ℝ} {a b x_star : ℝ}
    (hf : ContDiff ℝ 2 f) (hx_mem0 : x_star ∈ Set.Icc a b) :
    ∃ L ≥ 0,
      (∀ x ∈ Set.Icc a b ∩ Set.Icc (x_star - 1) (x_star + 1), HasDerivAt f (deriv f x) x) ∧
      (∀ x ∈ Set.Icc a b ∩ Set.Icc (x_star - 1) (x_star + 1),
        |deriv f x - deriv f x_star| ≤ L * |x - x_star|) := by
  obtain ⟨K, hK⟩ := ((hf.deriv' : ContDiff ℝ 1 (deriv f)).contDiffOn
    (s := Set.Icc a b)).exists_lipschitzOnWith one_ne_zero (convex_Icc a b) isCompact_Icc
  refine ⟨(K : ℝ), K.2, fun x _ ↦ (hf.differentiable (by norm_num) x).hasDerivAt, fun x hx ↦ ?_⟩
  simpa [Real.dist_eq] using hK.dist_le_mul x hx.1 x_star hx_mem0

/-- Convenience $C^2$ corollary of
`PaperLib.NumericalAnalysis.exists_two_step_contraction_itpUnprojBracket` for `ContDiff ℝ 2 f` with
$\mathrm{deriv}\;f\;x^* \ne 0$. -/
theorem exists_two_step_contraction_itpUnprojBracket_of_contDiff
    {f : ℝ → ℝ} {κ₁ κ₂ a b x_star : ℝ}
    (hab : a < b) (hsign : f a * f b ≤ 0) (hκ₁ : 0 < κ₁)
    (hκ₂_gt : 1 < κ₂) (hκ₂_le : κ₂ ≤ 2) (hf : ContDiff ℝ 2 f)
    (hx_mem : ∀ k : ℕ, x_star ∈ Set.Icc (itpUnprojBracket f κ₁ κ₂ a b k).1
      (itpUnprojBracket f κ₁ κ₂ a b k).2)
    (hderiv0 : deriv f x_star ≠ 0) :
    ∃ ρ₁ ∈ Set.Ioc (0 : ℝ) 1, ∃ C_star > 0, ∀ k : ℕ,
      (itpUnprojBracket f κ₁ κ₂ a b k).2 - (itpUnprojBracket f κ₁ κ₂ a b k).1 ≤ ρ₁ →
        (itpUnprojBracket f κ₁ κ₂ a b (k + 2)).2 - (itpUnprojBracket f κ₁ κ₂ a b (k + 2)).1 ≤
          C_star * ((itpUnprojBracket f κ₁ κ₂ a b k).2 -
            (itpUnprojBracket f κ₁ κ₂ a b k).1) ^ κ₂ := by
  obtain ⟨L, hL, hderiv, hlip⟩ := contDiff_local_lipDeriv hf (by simpa using hx_mem 0)
  exact exists_two_step_contraction_itpUnprojBracket hab hsign hκ₁ hκ₂_gt hκ₂_le
    hf.continuous.continuousOn hx_mem zero_lt_one hL hderiv0 hderiv hlip

end TwoStepContraction

section NonClippingAndComplexity

private lemma width_four_pow_bound {W : ℕ → ℝ} {K₀ : ℕ} {ρ₁ C_star κ₂ : ℝ}
    (hW_nn : ∀ k, 0 ≤ W k) (hW_anti : Antitone W) (hWK0_ρ₁ : W K₀ ≤ ρ₁)
    (hCstar_pos : 0 < C_star) (hκ₂_gt : 1 < κ₂)
    (hWK0_Cstar : C_star * (W K₀) ^ (κ₂ - 1) ≤ 1 / 4)
    (hcontract : ∀ k : ℕ, W k ≤ ρ₁ → W (k + 2) ≤ C_star * (W k) ^ κ₂) (m : ℕ) :
    W (K₀ + 2 * m) ≤ (1 / 4 : ℝ) ^ m * W K₀ ∧
      W (K₀ + 2 * m + 1) ≤ (1 / 4 : ℝ) ^ m * W (K₀ + 1) := by
  have hκ₂_pos : 0 < κ₂ := by linarith
  have hκ₂_sub_pos : 0 < κ₂ - 1 := by linarith
  induction m with
  | zero => simp
  | succ m ihm =>
    have hpow_le : (1 / 4 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hmul_rpow_le : ∀ w : ℝ, 0 ≤ w → w ≤ W K₀ → C_star * w ^ κ₂ ≤ (1 / 4) * w := by
      intro w hw_nn hw_le
      rcases hw_nn.eq_or_lt with rfl | hw_pos
      · simp [Real.zero_rpow hκ₂_pos.ne']
      have hw_rpow : w ^ κ₂ = w ^ (κ₂ - 1) * w := by
        calc w ^ κ₂ = w ^ ((κ₂ - 1) + 1) := by ring_nf
          _ = w ^ (κ₂ - 1) * w ^ (1 : ℝ) := Real.rpow_add hw_pos _ _
          _ = w ^ (κ₂ - 1) * w := by rw [Real.rpow_one]
      rw [hw_rpow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hw_nn hw_le hκ₂_sub_pos.le) hCstar_pos.le).trans hWK0_Cstar) hw_nn
    have hstep_contr : ∀ k : ℕ, W k ≤ ρ₁ → W k ≤ W K₀ →
        W (k + 2) ≤ (1 / 4) * W k := fun k hk_ρ hk_K0 ↦
      (hcontract k hk_ρ).trans (hmul_rpow_le _ (hW_nn k) hk_K0)
    refine ⟨?_, ?_⟩
    · have hstep := hstep_contr (K₀ + 2 * m)
        (ihm.1.trans ((mul_le_of_le_one_left (hW_nn K₀) hpow_le).trans hWK0_ρ₁))
        (hW_anti (by omega))
      rw [show K₀ + 2 * m + 2 = K₀ + 2 * (m + 1) by omega] at hstep
      calc W (K₀ + 2 * (m + 1)) ≤ (1 / 4) * W (K₀ + 2 * m) := hstep
        _ ≤ (1 / 4) * ((1 / 4 : ℝ) ^ m * W K₀) := mul_le_mul_of_nonneg_left ihm.1 (by norm_num)
        _ = (1 / 4 : ℝ) ^ (m + 1) * W K₀ := by rw [pow_succ']; ring
    · have hstep := hstep_contr (K₀ + 2 * m + 1)
        (ihm.2.trans ((mul_le_of_le_one_left (hW_nn _) hpow_le).trans
          ((hW_anti (by omega)).trans hWK0_ρ₁))) (hW_anti (by omega))
      rw [show K₀ + 2 * m + 1 + 2 = K₀ + 2 * (m + 1) + 1 by omega] at hstep
      calc W (K₀ + 2 * (m + 1) + 1) ≤ (1 / 4) * W (K₀ + 2 * m + 1) := hstep
        _ ≤ (1 / 4) * ((1 / 4 : ℝ) ^ m * W (K₀ + 1)) :=
          mul_le_mul_of_nonneg_left ihm.2 (by norm_num)
        _ = (1 / 4 : ℝ) ^ (m + 1) * W (K₀ + 1) := by rw [pow_succ']; ring

private lemma width_envelope_two_pow {W : ℕ → ℝ} {K₀ : ℕ} {a b : ℝ} (hab : a < b)
    (hW0 : W 0 = b - a) (hW_anti : Antitone W)
    (hfour : ∀ m : ℕ, W (K₀ + 2 * m) ≤ (1 / 4 : ℝ) ^ m * W K₀ ∧
      W (K₀ + 2 * m + 1) ≤ (1 / 4 : ℝ) ^ m * W (K₀ + 1)) (k : ℕ) :
    W k ≤ (b - a) * (2 : ℝ) ^ (((K₀ + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) := by
  have hWk_le_W0 : W k ≤ b - a := hW0 ▸ hW_anti (Nat.zero_le k)
  by_cases hk : k < K₀
  · exact hWk_le_W0.trans (le_mul_of_one_le_right (sub_nonneg.mpr hab.le)
      (Real.one_le_rpow (by norm_num) (sub_nonneg.mpr (Nat.cast_le.mpr (by omega)))))
  · have hk_ge : K₀ ≤ k := Nat.le_of_not_lt hk
    set d : ℕ := k - K₀; set m : ℕ := d / 2
    have hquarter_eq : (1 / 4 : ℝ) ^ m = (2 : ℝ) ^ (-(2 * (m : ℝ))) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rcases Nat.even_or_odd d with ⟨m', hm'⟩ | ⟨m', hm'⟩
    · have hk_m : k = K₀ + 2 * m := by omega
      have h1 := (hfour m).1; have h2 : W K₀ ≤ b - a := hW0 ▸ hW_anti (Nat.zero_le K₀)
      have hdiv : W (K₀ + 2 * m) ≤ (b - a) * (2 : ℝ) ^ (-(2 * (m : ℝ))) :=
        hquarter_eq ▸ by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) m]
      have hcmp : -(2 * (m : ℝ)) ≤ ((K₀ + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) := by
        rw [hk_m]; push_cast; linarith
      exact (hk_m ▸ hdiv).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hcmp) (sub_nonneg.mpr hab.le))
    · have hk_m : k = K₀ + 2 * m + 1 := by omega
      have h1 := (hfour m).2; have h2 : W (K₀ + 1) ≤ b - a := hW0 ▸ hW_anti (Nat.zero_le _)
      have hdiv : W (K₀ + 2 * m + 1) ≤ (b - a) * (2 : ℝ) ^ (-(2 * (m : ℝ))) :=
        hquarter_eq ▸ by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) m]
      have hexp : -(2 * (m : ℝ)) = ((K₀ + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) := by
        rw [hk_m]; push_cast; ring
      rw [← hexp, hk_m]; exact hdiv

private lemma exists_nonClipping_contraction_data
    {f f' : ℝ → ℝ} {κ₁ κ₂ a b x_star ρ₀ L : ℝ}
    (hab : a < b) (hsign : f a * f b ≤ 0) (hκ₁ : 0 < κ₁)
    (hκ₂_gt : 1 < κ₂) (hκ₂_le : κ₂ ≤ 2) (hcont : ContinuousOn f (Set.Icc a b))
    (hx_mem : ∀ k : ℕ, x_star ∈ Set.Icc (itpUnprojBracket f κ₁ κ₂ a b k).1
      (itpUnprojBracket f κ₁ κ₂ a b k).2)
    (hρ₀ : 0 < ρ₀) (hL : 0 ≤ L) (hf'_ne : f' x_star ≠ 0)
    (hderiv : ∀ x ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ₀) (x_star + ρ₀), HasDerivAt f (f' x) x)
    (hlip : ∀ x ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ₀) (x_star + ρ₀),
      |f' x - f' x_star| ≤ L * |x - x_star|) :
    ∃ K₀ : ℕ, ∃ C_star > 0, ∃ ρ₁ ∈ Set.Ioc (0 : ℝ) 1,
      ((itpUnprojBracket f κ₁ κ₂ a b K₀).2 - (itpUnprojBracket f κ₁ κ₂ a b K₀).1 ≤ ρ₁) ∧
      (C_star * ((itpUnprojBracket f κ₁ κ₂ a b K₀).2 -
        (itpUnprojBracket f κ₁ κ₂ a b K₀).1) ^ (κ₂ - 1) ≤ 1 / 4) ∧
      (∀ k : ℕ, (itpUnprojBracket f κ₁ κ₂ a b k).2 - (itpUnprojBracket f κ₁ κ₂ a b k).1 ≤ ρ₁ →
        (itpUnprojBracket f κ₁ κ₂ a b (k + 2)).2 - (itpUnprojBracket f κ₁ κ₂ a b (k + 2)).1 ≤
          C_star * ((itpUnprojBracket f κ₁ κ₂ a b k).2 -
            (itpUnprojBracket f κ₁ κ₂ a b k).1) ^ κ₂) ∧
      (∀ μ > 0, ∀ n₀ : ℝ, ((K₀ + 2 : ℕ) : ℝ) ≤ n₀ → ∀ k : ℕ,
        itpBracket f κ₁ κ₂ μ (itpMinmaxSteps a b μ + n₀) a b k =
          itpUnprojBracket f κ₁ κ₂ a b k) := by
  obtain ⟨ρ₁, hρ₁, C_star, hCstar_pos, hcontract⟩ :=
    exists_two_step_contraction_itpUnprojBracket hab hsign hκ₁ hκ₂_gt hκ₂_le hcont hx_mem
      hρ₀ hL hf'_ne hderiv hlip
  let W : ℕ → ℝ := fun k ↦
    (itpUnprojBracket f κ₁ κ₂ a b k).2 - (itpUnprojBracket f κ₁ κ₂ a b k).1
  have hκ₂_pos : 0 < κ₂ := by linarith
  have hκ₂_sub_pos : 0 < κ₂ - 1 := by linarith
  let ε : ℝ := min ρ₁ ((1 / (4 * C_star)) ^ (1 / (κ₂ - 1)))
  have hε_pos : 0 < ε :=
    lt_min hρ₁.1 (Real.rpow_pos_of_pos (div_pos one_pos (mul_pos (by norm_num) hCstar_pos)) _)
  have htend := tendsto_itpUnprojBracket_width_zero (f := f) hab.le hsign hκ₁ hκ₂_pos
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K₀, hK₀⟩ := htend ε hε_pos
  have hW_nn : ∀ k : ℕ, 0 ≤ W k := fun k ↦
    sub_nonneg.mpr (itpUnprojBracket_invariants (f := f) κ₂ hab.le hsign hκ₁.le k).2.1
  have hWK0_lt : W K₀ < ε := by
    have hd := hK₀ K₀ le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hW_nn K₀)] at hd
  have hWK0_le_ρ₁ : W K₀ ≤ ρ₁ := hWK0_lt.le.trans (min_le_left _ _)
  have hWK0_Cstar : C_star * (W K₀) ^ (κ₂ - 1) ≤ 1 / 4 := by
    have hpow := Real.rpow_le_rpow (hW_nn K₀) (hWK0_lt.le.trans (min_le_right _ _)) hκ₂_sub_pos.le
    have hpow_eq : ((1 / (4 * C_star)) ^ (1 / (κ₂ - 1))) ^ (κ₂ - 1) = 1 / (4 * C_star) := by
      rw [← Real.rpow_mul (div_nonneg zero_le_one (by linarith)),
        one_div_mul_cancel hκ₂_sub_pos.ne', Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left (hpow.trans_eq hpow_eq) hCstar_pos.le).trans_eq
      (by field_simp [hCstar_pos.ne'])
  have hW_anti : Antitone W := itpUnprojBracket_width_antitone κ₂ hab.le hsign hκ₁.le
  have hW_env := width_envelope_two_pow hab (by simp [W]) hW_anti
    (width_four_pow_bound hW_nn hW_anti hWK0_le_ρ₁ hCstar_pos hκ₂_gt hWK0_Cstar hcontract)
  refine ⟨K₀, C_star, hCstar_pos, ρ₁, hρ₁, hWK0_le_ρ₁, hWK0_Cstar, hcontract, ?_⟩
  intro μ hμ n₀ hn₀ k
  induction k with
  | zero => simp [itpBracket_zero, itpUnprojBracket_zero]
  | succ k ih =>
    rw [itpBracket_succ, itpUnprojBracket_succ, ih]
    set ab_k := itpUnprojBracket f κ₁ κ₂ a b k
    have hinv_k := itpUnprojBracket_invariants (f := f) κ₂ hab.le hsign hκ₁.le k
    have hrf_k := itpRegulaFalsi_mem_Icc hinv_k.2.1 hinv_k.2.2.2
    have hmid_dist : |itpTruncate ab_k.1 ab_k.2 (itpRegulaFalsi f ab_k.1 ab_k.2) κ₁ κ₂ -
        (ab_k.1 + ab_k.2) / 2| ≤ W k / 2 :=
      (itpTruncate_abs_sub_midpoint_le hinv_k.2.1 _ hκ₁.le κ₂).trans
        (abs_le.mpr ⟨by linarith [hrf_k.1], by linarith [hrf_k.2]⟩)
    have hba_le := b_sub_a_le_of_itpMinmaxSteps_le hab hμ le_rfl
    have hWk_le_μ : W k ≤
        μ * (2 : ℝ) ^ (((itpMinmaxSteps a b μ : ℝ) + n₀) - ((k + 1 : ℕ) : ℝ)) := by
      have hpow_pos := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
        (((K₀ + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ))
      have h3 : (μ * (2 : ℝ) ^ (itpMinmaxSteps a b μ : ℝ)) *
            (2 : ℝ) ^ (((K₀ + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) =
          μ * (2 : ℝ) ^ (((itpMinmaxSteps a b μ : ℝ) + ((K₀ + 2 : ℕ) : ℝ)) -
            ((k + 1 : ℕ) : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num)]; congr 2; ring
      have h4 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith : ((itpMinmaxSteps a b μ : ℝ) + ((K₀ + 2 : ℕ) : ℝ)) - ((k + 1 : ℕ) : ℝ) ≤
          ((itpMinmaxSteps a b μ : ℝ) + n₀) - ((k + 1 : ℕ) : ℝ))
      exact (hW_env k).trans ((mul_le_mul_of_nonneg_right hba_le hpow_pos.le).trans
        (h3.trans_le (mul_le_mul_of_nonneg_left h4 hμ.le)))
    have hrad_ge : W k / 2 ≤ itpRadius μ (itpMinmaxSteps a b μ + n₀) k ab_k.1 ab_k.2 := by
      rw [itpRadius_def]
      have hhalf : (μ / 2) * (2 : ℝ) ^ (((itpMinmaxSteps a b μ : ℝ) + n₀) - (k : ℝ)) =
          μ * (2 : ℝ) ^ (((itpMinmaxSteps a b μ : ℝ) + n₀) - ((k + 1 : ℕ) : ℝ)) := by
        have hexp : ((itpMinmaxSteps a b μ : ℝ) + n₀) - ((k + 1 : ℕ) : ℝ) =
            (((itpMinmaxSteps a b μ : ℝ) + n₀) - (k : ℝ)) + (-1 : ℝ) := by push_cast; ring
        rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one]; ring
      change W k / 2 ≤ (μ / 2) * (2 : ℝ) ^ (((itpMinmaxSteps a b μ : ℝ) + n₀) - (k : ℝ)) - W k / 2
      rw [hhalf]; linarith
    exact itpStep_eq_itpUnprojStep_of_abs_le κ₁ κ₂ μ (itpMinmaxSteps a b μ + n₀) k ab_k
      (hmid_dist.trans hrad_ge)

/-- Tolerance-uniform non-clipping threshold: under the hypotheses of two-step contraction for
$\kappa_2 \in (1, 2]$, there exists $N_* \in \mathbb{N}$ independent of $\mu > 0$ such that for
every $\mu > 0$ and every slack $n_0 \ge N_*$, the projected ITP bracket sequence coincides
identically with the unprojected ITP bracket sequence at every step $k \in \mathbb{N}$. -/
theorem exists_nonClipping_threshold_itpBracket
    {f f' : ℝ → ℝ} {κ₁ κ₂ a b x_star ρ₀ L : ℝ}
    (hab : a < b) (hsign : f a * f b ≤ 0) (hκ₁ : 0 < κ₁)
    (hκ₂_gt : 1 < κ₂) (hκ₂_le : κ₂ ≤ 2) (hcont : ContinuousOn f (Set.Icc a b))
    (hx_mem : ∀ k : ℕ, x_star ∈ Set.Icc (itpUnprojBracket f κ₁ κ₂ a b k).1
      (itpUnprojBracket f κ₁ κ₂ a b k).2)
    (hρ₀ : 0 < ρ₀) (hL : 0 ≤ L) (hf'_ne : f' x_star ≠ 0)
    (hderiv : ∀ x ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ₀) (x_star + ρ₀), HasDerivAt f (f' x) x)
    (hlip : ∀ x ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ₀) (x_star + ρ₀),
      |f' x - f' x_star| ≤ L * |x - x_star|) :
    ∃ N_star : ℕ, ∀ μ > 0, ∀ n₀ : ℝ, (N_star : ℝ) ≤ n₀ → ∀ k : ℕ,
      itpBracket f κ₁ κ₂ μ (itpMinmaxSteps a b μ + n₀) a b k =
        itpUnprojBracket f κ₁ κ₂ a b k := by
  obtain ⟨K₀, _, _, _, _, _, _, _, hnoClip⟩ :=
    exists_nonClipping_contraction_data hab hsign hκ₁ hκ₂_gt hκ₂_le hcont hx_mem
      hρ₀ hL hf'_ne hderiv hlip
  exact ⟨K₀ + 2, hnoClip⟩

private lemma one_lt_log_inv_of_lt_exp_neg_exp {μ : ℝ} (hμ_pos : 0 < μ)
    (hμ_lt : μ < Real.exp (-Real.exp 1)) : 1 < Real.log (1 / μ) := by
  have hexp1_gt : 1 < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp_lt : Real.exp (Real.exp 1) < 1 / μ := by
    rw [lt_div_iff₀ hμ_pos]
    have hmul := mul_lt_mul_of_pos_right hμ_lt (Real.exp_pos (Real.exp 1))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul; linarith
  have hlog := Real.log_lt_log (Real.exp_pos _) hexp_lt
  rw [Real.log_exp] at hlog
  exact hexp1_gt.trans hlog

private lemma loglog_step_of_pos_width {W : ℕ → ℝ} {K₀ : ℕ} {ρ₁ C_star κ₂ : ℝ}
    (hW_nn : ∀ k, 0 ≤ W k) (hW_anti : Antitone W) (hWK0_pos : 0 < W K₀)
    (hWK0_ρ₁ : W K₀ ≤ ρ₁) (hCstar_pos : 0 < C_star) (hκ₂_gt : 1 < κ₂) (hκ₂_le : κ₂ ≤ 2)
    (hWK0_Cstar : C_star * (W K₀) ^ (κ₂ - 1) ≤ 1 / 4)
    (hcontract : ∀ k : ℕ, W k ≤ ρ₁ → W (k + 2) ≤ C_star * (W k) ^ κ₂) :
    ∃ μ₀ > 0, ∃ C_step : ℝ, ∀ μ ∈ Set.Ioo 0 μ₀, ∃ m : ℕ, W (K₀ + 2 * m) ≤ μ ∧
      (K₀ : ℝ) + 2 * (m : ℝ) ≤ (2 / Real.log κ₂) * Real.log (Real.log (1 / μ)) + C_step := by
  have hκ₂_pos : 0 < κ₂ := by linarith
  have hκ₂_sub_pos : 0 < κ₂ - 1 := by linarith
  have hlog_κ₂_pos : 0 < Real.log κ₂ := Real.log_pos hκ₂_gt
  set p : ℝ := 1 / (κ₂ - 1)
  have hp_ge_one : 1 ≤ p := (one_le_div hκ₂_sub_pos).mpr (by linarith)
  let u : ℕ → ℝ := fun m ↦ C_star ^ p * W (K₀ + 2 * m)
  have hu_nn : ∀ m : ℕ, 0 ≤ u m := fun m ↦ mul_nonneg (Real.rpow_nonneg hCstar_pos.le p) (hW_nn _)
  have hu_step : ∀ m : ℕ, u (m + 1) ≤ (u m) ^ κ₂ := fun m ↦ by
    have hcontr : W (K₀ + 2 * (m + 1)) ≤ C_star * (W (K₀ + 2 * m)) ^ κ₂ := by
      simpa [mul_add, add_assoc] using
        hcontract (K₀ + 2 * m) ((hW_anti (Nat.le_add_right K₀ (2 * m))).trans hWK0_ρ₁)
    have hexp_p : p + 1 = p * κ₂ := by simp only [p]; field_simp [hκ₂_sub_pos.ne']; ring
    have hC_eq : C_star ^ p * C_star = (C_star ^ p) ^ κ₂ := by
      calc C_star ^ p * C_star = C_star ^ p * C_star ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = C_star ^ (p + 1) := (Real.rpow_add hCstar_pos p 1).symm
        _ = (C_star ^ p) ^ κ₂ := by rw [hexp_p, Real.rpow_mul hCstar_pos.le]
    calc u (m + 1) ≤ C_star ^ p * (C_star * (W (K₀ + 2 * m)) ^ κ₂) :=
          mul_le_mul_of_nonneg_left hcontr (Real.rpow_nonneg hCstar_pos.le p)
      _ = (C_star ^ p) ^ κ₂ * (W (K₀ + 2 * m)) ^ κ₂ := by rw [← mul_assoc, hC_eq]
      _ = (u m) ^ κ₂ := (Real.mul_rpow (Real.rpow_nonneg hCstar_pos.le p) (hW_nn _)).symm
  have hu_bound : ∀ m : ℕ, u m ≤ (u 0) ^ (κ₂ ^ m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ihm =>
      exact (hu_step m).trans ((Real.rpow_le_rpow (hu_nn m) ihm hκ₂_pos.le).trans_eq
        (by rw [← Real.rpow_mul (hu_nn 0), pow_succ]))
  set θ : ℝ := u 0
  have hθ_pos : 0 < θ := mul_pos (Real.rpow_pos_of_pos hCstar_pos p) hWK0_pos
  have hθ_le_quarter : θ ≤ 1 / 4 := by
    have h1 : θ = (C_star * (W K₀) ^ (κ₂ - 1)) ^ p := by
      rw [Real.mul_rpow hCstar_pos.le (Real.rpow_nonneg (hW_nn K₀) _),
        ← Real.rpow_mul (hW_nn K₀), mul_one_div_cancel hκ₂_sub_pos.ne', Real.rpow_one]
      simp [θ, u]
    exact h1 ▸ (Real.rpow_le_rpow (mul_nonneg hCstar_pos.le (Real.rpow_nonneg (hW_nn K₀) _))
      hWK0_Cstar (by linarith : 0 ≤ p)).trans ((Real.rpow_le_rpow_of_exponent_ge (by norm_num)
        (by norm_num) hp_ge_one).trans_eq (Real.rpow_one _))
  have hlog_inv_θ_ge : 2 * Real.log 2 ≤ Real.log (1 / θ) := by
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    exact hlog4 ▸ Real.log_le_log (by norm_num) ((le_div_iff₀ hθ_pos).mpr (by linarith))
  set μ₀ : ℝ := min (Real.exp (-Real.exp 1)) (min (Real.exp (-1) * C_star ^ (-p)) (C_star ^ p))
  have hμ₀_pos : 0 < μ₀ := lt_min (Real.exp_pos _)
    (lt_min (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hCstar_pos _))
      (Real.rpow_pos_of_pos hCstar_pos _))
  set C_step : ℝ := (K₀ : ℝ) + 2 - 2 * Real.log (Real.log 2) / Real.log κ₂
  refine ⟨μ₀, hμ₀_pos, C_step, fun μ hμ ↦ ?_⟩
  have hlog1 := one_lt_log_inv_of_lt_exp_neg_exp hμ.1 (hμ.2.trans_le (min_le_left _ _))
  have hlog2_pos : 0 < Real.log (Real.log (1 / μ)) := Real.log_pos hlog1
  set Λ : ℝ := Real.log (C_star ^ (-p) / μ)
  have hΛ_gt_one : 1 < Λ := by
    have harg : Real.exp 1 < C_star ^ (-p) / μ := by
      rw [lt_div_iff₀ hμ.1]
      have hmul := mul_lt_mul_of_pos_right
        (hμ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))) (Real.exp_pos 1)
      have hsimp : Real.exp (-1) * C_star ^ (-p) * Real.exp 1 = C_star ^ (-p) := by
        rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      linarith
    exact (Real.log_exp 1).symm ▸ Real.log_lt_log (Real.exp_pos 1) harg
  have hΛ_le_two_log : Λ < 2 * Real.log (1 / μ) := by
    have hCp_lt : C_star ^ (-p) < 1 / μ := by
      rw [Real.rpow_neg hCstar_pos.le, one_div]
      exact inv_strictAnti₀ hμ.1 (hμ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hΛ_eq : Λ = Real.log (C_star ^ (-p)) + Real.log (1 / μ) := by
      dsimp only [Λ]
      rw [div_eq_mul_inv, Real.log_mul (Real.rpow_pos_of_pos hCstar_pos (-p)).ne'
        (inv_ne_zero hμ.1.ne'), one_div]
    linarith [Real.log_lt_log (Real.rpow_pos_of_pos hCstar_pos (-p)) hCp_lt]
  have hlog_inv_θ_pos : 0 < Real.log (1 / θ) :=
    lt_of_lt_of_le (mul_pos (by norm_num) (Real.log_pos (by norm_num))) hlog_inv_θ_ge
  set m : ℕ := Nat.ceil (Real.log (Λ / Real.log (1 / θ)) / Real.log κ₂)
  refine ⟨m, ?_, ?_⟩
  · have hratio_pos : 0 < Λ / Real.log (1 / θ) := div_pos (by linarith) hlog_inv_θ_pos
    have hΛ_le_mul : Λ ≤ κ₂ ^ m * Real.log (1 / θ) := (div_le_iff₀ hlog_inv_θ_pos).mp (by
      rw [← Real.log_le_log_iff hratio_pos (pow_pos hκ₂_pos m), Real.log_pow]
      exact (div_le_iff₀ hlog_κ₂_pos).mp (Nat.le_ceil _))
    have hθ_rpow_le : θ ^ (κ₂ ^ m) ≤ Real.exp (-Λ) := by
      rw [Real.rpow_def_of_pos hθ_pos]; refine Real.exp_le_exp.mpr ?_
      have hlog_inv : Real.log (1 / θ) = -Real.log θ := by rw [one_div, Real.log_inv]
      rw [hlog_inv, mul_neg, mul_comm] at hΛ_le_mul; linarith
    have hexp_neg_Λ : Real.exp (-Λ) = μ / C_star ^ (-p) := by
      dsimp only [Λ]
      rw [Real.exp_neg, Real.exp_log (div_pos (Real.rpow_pos_of_pos hCstar_pos (-p)) hμ.1), inv_div]
    have hinv_C : C_star ^ (-p) * u m = W (K₀ + 2 * m) := by
      dsimp only [u]
      rw [← mul_assoc, ← Real.rpow_add hCstar_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    calc W (K₀ + 2 * m) = C_star ^ (-p) * u m := hinv_C.symm
      _ ≤ C_star ^ (-p) * θ ^ (κ₂ ^ m) :=
        mul_le_mul_of_nonneg_left (hu_bound m) (Real.rpow_nonneg hCstar_pos.le (-p))
      _ ≤ C_star ^ (-p) * (μ / C_star ^ (-p)) :=
        mul_le_mul_of_nonneg_left (hθ_rpow_le.trans_eq hexp_neg_Λ)
          (Real.rpow_nonneg hCstar_pos.le (-p))
      _ = μ := mul_div_cancel₀ μ (Real.rpow_pos_of_pos hCstar_pos (-p)).ne'
  · have hlog2_lt_one : Real.log 2 < 1 := by
      have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      exact (Real.log_lt_log (by norm_num) h2_lt_e).trans_eq (Real.log_exp 1)
    have hlog_log2_neg := Real.log_neg (Real.log_pos (by norm_num)) hlog2_lt_one
    rcases eq_or_ne m 0 with hm0 | hm_ne
    · have hdiv_neg : 2 * Real.log (Real.log 2) / Real.log κ₂ < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hlog_log2_neg) hlog_κ₂_pos
      have hterm_nn : 0 ≤ (2 / Real.log κ₂) * Real.log (Real.log (1 / μ)) :=
        mul_nonneg (div_nonneg (by norm_num) hlog_κ₂_pos.le) hlog2_pos.le
      simp only [hm0, Nat.cast_zero, mul_zero, add_zero, C_step]; linarith
    · have hm_pos : 0 < Real.log (Λ / Real.log (1 / θ)) / Real.log κ₂ := by
        by_contra! hnonpos; exact hm_ne (Nat.ceil_eq_zero.mpr hnonpos)
      have hm_lt := Nat.ceil_lt_add_one hm_pos.le
      have hratio_le : Λ / Real.log (1 / θ) ≤ Real.log (1 / μ) / Real.log 2 :=
        (div_le_div₀ (by positivity) hΛ_le_two_log.le
          (mul_pos (by norm_num) (Real.log_pos (by norm_num))) hlog_inv_θ_ge).trans_eq
          (mul_div_mul_left _ _ two_ne_zero)
      have hlog_ratio : Real.log (Λ / Real.log (1 / θ)) ≤
          Real.log (Real.log (1 / μ)) - Real.log (Real.log 2) := by
        have hlog_le := Real.log_le_log (div_pos (by linarith) hlog_inv_θ_pos) hratio_le
        rwa [Real.log_div (zero_lt_one.trans hlog1).ne' (Real.log_pos (by norm_num)).ne'] at hlog_le
      have hm_bound : (m : ℝ) ≤
          (Real.log (Real.log (1 / μ)) - Real.log (Real.log 2)) / Real.log κ₂ + 1 := by
        linarith [div_le_div_of_nonneg_right hlog_ratio hlog_κ₂_pos.le]
      calc (K₀ : ℝ) + 2 * (m : ℝ)
          ≤ (K₀ : ℝ) + 2 * ((Real.log (Real.log (1 / μ)) - Real.log (Real.log 2)) /
              Real.log κ₂ + 1) := by linarith
        _ = (2 / Real.log κ₂) * Real.log (Real.log (1 / μ)) + C_step := by
          simp only [C_step]; ring

/-- Asymptotic $O(\log\log(1/\mu))$ worst-case-preserving complexity: for $\kappa_2 \in (1, 2]$
near a locally $C^{1,1}$ simple limit root $x^*$, there exists $N_* \in \mathbb{N}$ independent of
$\mu$ such that for any slack $n_0 \ge N_*$, `itpStopStep` preserves the minmax worst-case bound
$n_{1/2}(\mu) + \lceil n_0 \rceil$ for all $\mu > 0$ and satisfies
`itpStopStep ≤ (2 / Real.log κ₂) * Real.log (Real.log (1 / μ)) + C_step` for all sufficiently
small $\mu > 0$. -/
theorem exists_itpStopStep_loglog_bound
    {f f' : ℝ → ℝ} {κ₁ κ₂ a b x_star ρ₀ L : ℝ}
    (hab : a < b) (hsign : f a * f b ≤ 0) (hκ₁ : 0 < κ₁)
    (hκ₂_gt : 1 < κ₂) (hκ₂_le : κ₂ ≤ 2) (hcont : ContinuousOn f (Set.Icc a b))
    (hx_mem : ∀ k : ℕ, x_star ∈ Set.Icc (itpUnprojBracket f κ₁ κ₂ a b k).1
      (itpUnprojBracket f κ₁ κ₂ a b k).2)
    (hρ₀ : 0 < ρ₀) (hL : 0 ≤ L) (hf'_ne : f' x_star ≠ 0)
    (hderiv : ∀ x ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ₀) (x_star + ρ₀), HasDerivAt f (f' x) x)
    (hlip : ∀ x ∈ Set.Icc a b ∩ Set.Icc (x_star - ρ₀) (x_star + ρ₀),
      |f' x - f' x_star| ≤ L * |x - x_star|) :
    ∃ N_star : ℕ, ∀ n₀ : ℝ, (N_star : ℝ) ≤ n₀ →
      (∀ μ > 0, itpStopStep f κ₁ κ₂ μ (itpMinmaxSteps a b μ + n₀) a b ≤
        itpMinmaxSteps a b μ + Nat.ceil n₀) ∧
      ∃ μ₀ > 0, ∃ C_step : ℝ, ∀ μ ∈ Set.Ioo 0 μ₀,
        (itpStopStep f κ₁ κ₂ μ (itpMinmaxSteps a b μ + n₀) a b : ℝ) ≤
          (2 / Real.log κ₂) * Real.log (Real.log (1 / μ)) + C_step := by
  obtain ⟨K₀, C_star, hCstar_pos, ρ₁, _, hWK0_ρ₁, hWK0_Cstar, hcontract, hnoClip⟩ :=
    exists_nonClipping_contraction_data hab hsign hκ₁ hκ₂_gt hκ₂_le hcont hx_mem
      hρ₀ hL hf'_ne hderiv hlip
  let W : ℕ → ℝ := fun k ↦
    (itpUnprojBracket f κ₁ κ₂ a b k).2 - (itpUnprojBracket f κ₁ κ₂ a b k).1
  have hW_anti : Antitone W := itpUnprojBracket_width_antitone κ₂ hab.le hsign hκ₁.le
  have hW_nn : ∀ k : ℕ, 0 ≤ W k := fun k ↦
    sub_nonneg.mpr (itpUnprojBracket_invariants (f := f) κ₂ hab.le hsign hκ₁.le k).2.1
  refine ⟨K₀ + 2, fun n₀ hn₀ ↦ ?_⟩
  refine ⟨fun μ hμ ↦
    (itpBracket_minmax_bound f κ₁ κ₂ hab hμ (le_trans (Nat.cast_nonneg _) hn₀)).2, ?_⟩
  have hstop_le_of_W : ∀ μ > 0, ∀ k : ℕ, W k ≤ μ →
      itpStopStep f κ₁ κ₂ μ (itpMinmaxSteps a b μ + n₀) a b ≤ k := fun μ hμ k hk_le ↦ by
    rw [itpStopStep_def]; refine Nat.sInf_le ?_
    change (itpBracket f κ₁ κ₂ μ (itpMinmaxSteps a b μ + n₀) a b k).2 -
      (itpBracket f κ₁ κ₂ μ (itpMinmaxSteps a b μ + n₀) a b k).1 ≤ μ
    rwa [hnoClip μ hμ n₀ hn₀ k]
  rcases (hW_nn K₀).eq_or_lt with hWK0_zero | hWK0_pos
  · refine ⟨Real.exp (-Real.exp 1), Real.exp_pos _, (K₀ : ℝ), fun μ hμ ↦ ?_⟩
    have hstop := hstop_le_of_W μ hμ.1 K₀ (by linarith [hμ.1])
    have hterm_nn : 0 ≤ (2 / Real.log κ₂) * Real.log (Real.log (1 / μ)) :=
      mul_nonneg (div_nonneg (by norm_num) (Real.log_pos hκ₂_gt).le)
        (Real.log_pos (one_lt_log_inv_of_lt_exp_neg_exp hμ.1 hμ.2)).le
    exact (Nat.cast_le.mpr hstop).trans (by linarith)
  · obtain ⟨μ₀, hμ₀_pos, C_step, hlog_bound⟩ :=
      loglog_step_of_pos_width hW_nn hW_anti hWK0_pos hWK0_ρ₁ hCstar_pos hκ₂_gt hκ₂_le
        hWK0_Cstar hcontract
    refine ⟨μ₀, hμ₀_pos, C_step, fun μ hμ ↦ ?_⟩
    obtain ⟨m, hm_le, hm_bound⟩ := hlog_bound μ hμ
    exact (Nat.cast_le.mpr (hstop_le_of_W μ hμ.1 (K₀ + 2 * m) hm_le)).trans
      (by push_cast; exact hm_bound)

/-- Convenience $C^2$ corollary of `PaperLib.NumericalAnalysis.exists_itpStopStep_loglog_bound` for
`ContDiff ℝ 2 f` with $\mathrm{deriv}\;f\;x^* \ne 0$. -/
theorem exists_itpStopStep_loglog_bound_of_contDiff
    {f : ℝ → ℝ} {κ₁ κ₂ a b x_star : ℝ}
    (hab : a < b) (hsign : f a * f b ≤ 0) (hκ₁ : 0 < κ₁)
    (hκ₂_gt : 1 < κ₂) (hκ₂_le : κ₂ ≤ 2) (hf : ContDiff ℝ 2 f)
    (hx_mem : ∀ k : ℕ, x_star ∈ Set.Icc (itpUnprojBracket f κ₁ κ₂ a b k).1
      (itpUnprojBracket f κ₁ κ₂ a b k).2)
    (hderiv0 : deriv f x_star ≠ 0) :
    ∃ N_star : ℕ, ∀ n₀ : ℝ, (N_star : ℝ) ≤ n₀ →
      (∀ μ > 0, itpStopStep f κ₁ κ₂ μ (itpMinmaxSteps a b μ + n₀) a b ≤
        itpMinmaxSteps a b μ + Nat.ceil n₀) ∧
      ∃ μ₀ > 0, ∃ C_step : ℝ, ∀ μ ∈ Set.Ioo 0 μ₀,
        (itpStopStep f κ₁ κ₂ μ (itpMinmaxSteps a b μ + n₀) a b : ℝ) ≤
          (2 / Real.log κ₂) * Real.log (Real.log (1 / μ)) + C_step := by
  obtain ⟨L, hL, hderiv, hlip⟩ := contDiff_local_lipDeriv hf (by simpa using hx_mem 0)
  exact exists_itpStopStep_loglog_bound hab hsign hκ₁ hκ₂_gt hκ₂_le
    hf.continuous.continuousOn hx_mem zero_lt_one hL hderiv0 hderiv hlip

end NonClippingAndComplexity

section Witnesses

/-- Positive $C^2$ complexity witness on $f(x) = x^2 - 1/4$ over $[0, 1]$ with simple root
$x^* = 1/2$ ($\mathrm{deriv}\;f\;(1/2) = 1 \ne 0$), $\kappa_1 = 1/10$, and $\kappa_2 = 2$:
there exists a uniform slack threshold $N_*$ preserving the $n_{1/2}(\mu) + \lceil n_0 \rceil$
worst-case bound while achieving $O(\log\log(1/\mu))$ termination steps. -/
theorem itpStopStep_sq_sub_quarter_loglog :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 - 1 / 4
    ∃ N_star : ℕ, ∀ n₀ : ℝ, (N_star : ℝ) ≤ n₀ →
      (∀ μ > 0, itpStopStep f (1 / 10) 2 μ (itpMinmaxSteps 0 1 μ + n₀) 0 1 ≤
        itpMinmaxSteps 0 1 μ + Nat.ceil n₀) ∧
      ∃ μ₀ > 0, ∃ C_step : ℝ, ∀ μ ∈ Set.Ioo 0 μ₀,
        (itpStopStep f (1 / 10) 2 μ (itpMinmaxSteps 0 1 μ + n₀) 0 1 : ℝ) ≤
          (2 / Real.log 2) * Real.log (Real.log (1 / μ)) + C_step := by
  intro f
  have hf_c2 : ContDiff ℝ 2 f := (contDiff_id.pow 2).sub contDiff_const
  have hsign : f 0 * f 1 ≤ 0 := by norm_num [f]
  obtain ⟨r, hr_mem, hr_root, hr_all, _, _⟩ := exists_root_tendsto_itpUnprojBracket
    (f := f) hf_c2.continuous.continuousOn (by norm_num : (0 : ℝ) ≤ 1) hsign
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 2)
  have hr_eq : r = 1 / 2 := by
    have hr0 : r ^ 2 - 1 / 4 = 0 := hr_root
    rcases mul_eq_zero.mp (show (r - 1 / 2) * (r + 1 / 2) = 0 by linarith) with h1 | h2
    · linarith
    · linarith [hr_mem.1]
  have hx_mem : ∀ k : ℕ, (1 / 2 : ℝ) ∈ Set.Icc (itpUnprojBracket f (1 / 10) 2 0 1 k).1
      (itpUnprojBracket f (1 / 10) 2 0 1 k).2 := by simpa [hr_eq] using hr_all
  have hderiv_half : deriv f (1 / 2) ≠ 0 := by
    have hd : HasDerivAt f 1 (1 / 2) := by
      convert (hasDerivAt_pow 2 (1 / 2)).sub_const (1 / 4 : ℝ) using 1; norm_num
    rw [hd.deriv]; norm_num
  exact exists_itpStopStep_loglog_bound_of_contDiff (by norm_num : (0 : ℝ) < 1) hsign
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 2)
    hf_c2 hx_mem hderiv_half

private lemma itpMinmaxSteps_zero_one_two_neg_zpow' (k : ℕ) :
    itpMinmaxSteps 0 1 ((2 : ℝ) ^ (-(k : ℤ))) = k := by
  rw [itpMinmaxSteps_eq_logb, sub_zero, one_div, zpow_neg, inv_inv, zpow_natCast,
    ← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num), Nat.ceil_natCast]

private lemma poly_five_ne_zero_of_dyadic (p q : ℕ) :
    ((fun x : ℝ ↦ x ^ 5 - (3 / 5) ^ 5) ((p : ℝ) / (2 : ℝ) ^ q)) ≠ 0 := by
  intro h0
  have hpow_eq : ((p : ℝ) / (2 : ℝ) ^ q) ^ 5 = (3 / 5 : ℝ) ^ 5 := sub_eq_zero.mp h0
  have hpow_inj : (p : ℝ) / (2 : ℝ) ^ q = 3 / 5 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 5 ≠ 0)]
    · linarith [pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 5 ≠ 0)]
  have hmul : 5 * (p : ℝ) = 3 * (2 : ℝ) ^ q := by
    field_simp [pow_ne_zero q two_ne_zero] at hpow_inj; linarith
  have hnat : 5 * p = 3 * 2 ^ q := by exact_mod_cast hmul
  have h5_prime : Nat.Prime 5 := by decide
  rcases h5_prime.dvd_mul.mp ⟨p, hnat.symm⟩ with h53 | h5pow
  · omega
  · have h52 := h5_prime.dvd_of_dvd_pow h5pow; omega

/-- Sharpness witness for insufficient slack ($n_0 = 1 < N_*$): on $f(x) = x^5 - (3/5)^5$ over
$[0, 1]$ with $\kappa_1 = 1/10$, $\kappa_2 = 2$, $n_0 = 1$, and $\mu = 2^{-(m + 1)}$ ($m \ge 1$),
step $0$ yields $(1111/6250, 1)$, step $1$ clips to $(1/2, 1)$ with $r_2 = 0$, and every
subsequent iteration collapses to bisection so `itpStopStep` equals $m + 2$. -/
theorem itpBracket_insufficient_slack_poly {m : ℕ} (hm : 1 ≤ m) :
    let f : ℝ → ℝ := fun x ↦ x ^ 5 - (3 / 5) ^ 5
    let μ : ℝ := (2 : ℝ) ^ (-(m + 1 : ℤ))
    let nMax : ℝ := (itpMinmaxSteps 0 1 μ : ℝ) + 1
    let ab1 := itpBracket f (1 / 10) 2 μ nMax 0 1 1
    let ab2 := itpBracket f (1 / 10) 2 μ nMax 0 1 2
    ab1 = (1111 / 6250, 1) ∧
      ab2 = (1 / 2, 1) ∧
      itpRadius μ nMax 2 ab2.1 ab2.2 = 0 ∧
      itpStopStep f (1 / 10) 2 μ nMax 0 1 = m + 2 := by
  intro f μ nMax ab1 ab2
  have hμ_eq : μ = (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by simp only [μ]; push_cast; rfl
  have hn₁₂ : itpMinmaxSteps 0 1 μ = m + 1 := hμ_eq ▸ itpMinmaxSteps_zero_one_two_neg_zpow' (m + 1)
  have hnMax : nMax = (m : ℝ) + 2 := by simp only [nMax, hn₁₂, Nat.cast_add, Nat.cast_one]; ring
  have hμ_rpow : μ = (2 : ℝ) ^ (-((m : ℝ) + 1)) := by
    simp only [μ]; rw [← Real.rpow_intCast]; congr 1; push_cast; ring
  have hrad_formula : ∀ (k : ℕ) (u v : ℝ),
      itpRadius μ nMax k u v = (2 : ℝ) ^ (-(k : ℝ)) - (v - u) / 2 := fun k u v ↦ by
    rw [itpRadius_def, hnMax, hμ_rpow]
    have hpow : (2 : ℝ) ^ (-((m : ℝ) + 1)) * (2 : ℝ) ^ ((m : ℝ) + 2 - (k : ℝ)) =
        (2 : ℝ) ^ (1 - (k : ℝ)) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hdiv : (2 : ℝ) ^ (1 - (k : ℝ)) / 2 = (2 : ℝ) ^ (-(k : ℝ)) := by
      have hexp : -(k : ℝ) + 1 = 1 - (k : ℝ) := by ring
      rw [← hexp, Real.rpow_add (by norm_num), Real.rpow_one, mul_div_cancel_right₀ _ two_ne_zero]
    rw [div_mul_eq_mul_div, hpow, hdiv]
  have hab1_eq : ab1 = (1111 / 6250, 1) := by
    have hrf0 : itpRegulaFalsi f 0 1 = 243 / 3125 := by
      rw [itpRegulaFalsi_eq_weighted_avg (by norm_num [f])]; norm_num [f]
    have htrunc0 : itpTruncate 0 1 (itpRegulaFalsi f 0 1) (1 / 10) 2 = 1111 / 6250 := by
      rw [hrf0, itpTruncate_def]; dsimp only; norm_num
    have hq0 : itpQueryPoint f (1 / 10) 2 μ nMax 0 0 1 = 1111 / 6250 := by
      rw [itpQueryPoint_def, htrunc0, hrad_formula 0 0 1]; exact itpProject_of_abs_le (by norm_num)
    have hstep0 : 0 < f 0 * f (itpQueryPoint f (1 / 10) 2 μ nMax 0 0 1) := by
      rw [hq0]; norm_num [f]
    change itpBracket f (1 / 10) 2 μ nMax 0 1 1 = (1111 / 6250, 1)
    rw [itpBracket_succ, itpBracket_zero]
    exact (itpStep_of_zero_lt (1 / 10) 2 μ nMax 0 (0, 1) hstep0).trans (by rw [hq0])
  have hab2_eq : ab2 = (1 / 2, 1) := by
    set a₁ : ℝ := 1111 / 6250
    have hrad1 : itpRadius μ nMax 1 a₁ 1 = a₁ / 2 := by
      rw [hrad_formula 1 a₁ 1, Nat.cast_one, Real.rpow_neg_one]; norm_num [a₁]
    have ha1_pow : a₁ ^ 5 < 1 / 3125 := by
      have h1 : a₁ ^ 5 < (1 / 5 : ℝ) ^ 5 :=
        pow_lt_pow_left₀ (by norm_num [a₁]) (by norm_num [a₁]) (by norm_num)
      exact h1.trans_eq (by norm_num)
    have hfa1_neg : f a₁ < 0 := by
      have h5 : (1 / 3125 : ℝ) < (3 / 5 : ℝ) ^ 5 := by norm_num
      change a₁ ^ 5 - (3 / 5) ^ 5 < 0; linarith
    have hden1_pos : 0 < 1 - a₁ ^ 5 := sub_pos.mpr (ha1_pow.trans (by norm_num))
    have hf1_pos : (0 : ℝ) < f 1 := by norm_num [f]
    have hfne1 : f 1 ≠ f a₁ := by linarith
    have hrf1_eq : itpRegulaFalsi f a₁ 1 =
        a₁ + (1 - a₁) * ((3 / 5) ^ 5 - a₁ ^ 5) / (1 - a₁ ^ 5) := by
      rw [itpRegulaFalsi_eq_weighted_avg hfne1, show f 1 - f a₁ = 1 - a₁ ^ 5 by simp only [f]; ring]
      simp only [f]; field_simp [hden1_pos.ne']; ring
    have hrf1_ub : itpRegulaFalsi f a₁ 1 < a₁ + (1 - a₁) * (1 / 10) := by
      rw [hrf1_eq]
      have ha1_pow_pos : 0 < a₁ ^ 5 := pow_pos (by norm_num [a₁]) 5
      have hfrac_lt : (1 - a₁) * ((3 / 5) ^ 5 - a₁ ^ 5) / (1 - a₁ ^ 5) < (1 - a₁) * (1 / 10) := by
        rw [div_lt_iff₀ hden1_pos]
        have h1m : 0 < 1 - a₁ := by norm_num [a₁]
        nlinarith [ha1_pow]
      linarith
    have hxt1_lt : itpTruncate a₁ 1 (itpRegulaFalsi f a₁ 1) (1 / 10) 2 < 1 / 2 := by
      set xf₁ := itpRegulaFalsi f a₁ 1
      have hmid_gt : a₁ + (1 - a₁) * (1 / 10) < (a₁ + 1) / 2 := by norm_num [a₁]
      have hsum_lt : xf₁ + (1 / 10) * (1 - a₁) ^ (2 : ℝ) < 1 / 2 := by
        rw [show (1 - a₁) ^ (2 : ℝ) = (1 - a₁) ^ (2 : ℕ) by norm_cast]
        have hδ1 : (1 / 10 : ℝ) * (1 - a₁) ^ 2 ≤ (1 / 10) * (1 - a₁) := by norm_num [a₁]
        have ha1_b : a₁ + (1 - a₁) * (1 / 5) < 1 / 2 := by norm_num [a₁]
        linarith
      rw [itpTruncate_def]; dsimp only
      split_ifs with h1 h2
      · rw [abs_of_pos (by linarith)] at h1
        have h2' : (a₁ + 1) / 2 ≤ xf₁ + (1 / 10) * (1 - a₁) ^ (2 : ℝ) := by linarith
        linarith [show (1 / 2 : ℝ) < (a₁ + 1) / 2 by norm_num [a₁]]
      · exact hsum_lt
      · exact absurd (hrf1_ub.trans hmid_gt).le h2
    have hq1 : itpQueryPoint f (1 / 10) 2 μ nMax 1 a₁ 1 = 1 / 2 := by
      rw [itpQueryPoint_def, hrad1, itpProject_def]; dsimp only
      have hr_nn : 0 ≤ a₁ / 2 := by norm_num [a₁]
      rw [max_eq_left hr_nn, show (a₁ + 1) / 2 - a₁ / 2 = 1 / 2 by ring,
        min_eq_right (hxt1_lt.le.trans (by linarith)), max_eq_left hxt1_lt.le]
    have hstep1 : 0 < f a₁ * f (itpQueryPoint f (1 / 10) 2 μ nMax 1 a₁ 1) := by
      rw [hq1]; exact mul_pos_of_neg_of_neg hfa1_neg (by norm_num [f])
    change itpBracket f (1 / 10) 2 μ nMax 0 1 2 = (1 / 2, 1)
    rw [itpBracket_succ, show itpBracket f (1 / 10) 2 μ nMax 0 1 1 = (a₁, 1) from hab1_eq]
    exact (itpStep_of_zero_lt (1 / 10) 2 μ nMax 1 (a₁, 1) hstep1).trans (by rw [hq1])
  have hrad2_eq : itpRadius μ nMax 2 ab2.1 ab2.2 = 0 := by
    rw [hab2_eq, hrad_formula 2 (1 / 2) 1]
    simp only [Nat.cast_ofNat, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hdyadic : ∀ j : ℕ, ∃ n : ℕ,
      let ab := itpBracket f (1 / 10) 2 μ nMax 0 1 (j + 2)
      ab.1 = (n : ℝ) / (2 : ℝ) ^ (j + 1) ∧ ab.2 = ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1) ∧
      f ab.1 < 0 ∧ 0 < f ab.2 := fun j ↦ by
    induction j with
    | zero =>
      refine ⟨1, ?_, ?_, ?_, ?_⟩ <;>
        rw [show itpBracket f (1 / 10) 2 μ nMax 0 1 (0 + 2) = ab2 from rfl, hab2_eq] <;>
        norm_num [f]
    | succ j ih =>
      obtain ⟨n, ha_eq, hb_eq, hfa_neg, hfb_pos⟩ := ih
      set ab := itpBracket f (1 / 10) 2 μ nMax 0 1 (j + 2)
      have hlen : ab.2 - ab.1 = (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ)) := by
        rw [ha_eq, hb_eq, Nat.cast_add, Nat.cast_one, Real.rpow_neg (by norm_num),
          Real.rpow_natCast, pow_succ]
        field_simp [pow_ne_zero j two_ne_zero]; ring
      have hrad_j : itpRadius μ nMax (j + 2) ab.1 ab.2 = 0 := by
        rw [hrad_formula (j + 2) ab.1 ab.2, hlen]
        have hexp : (-((j + 2 : ℕ) : ℝ)) = (-((j + 1 : ℕ) : ℝ)) + (-1 : ℝ) := by push_cast; ring
        rw [hexp, Real.rpow_add (by norm_num), Real.rpow_neg_one]; ring
      have hq_j : itpQueryPoint f (1 / 10) 2 μ nMax (j + 2) ab.1 ab.2 = (ab.1 + ab.2) / 2 := by
        rw [itpQueryPoint_def, hrad_j, itpProject_zero_right]
      have hmid_eq : (ab.1 + ab.2) / 2 = ((2 * n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j + 2) := by
        rw [ha_eq, hb_eq, pow_succ]; push_cast; ring
      have hfm_ne : f (itpQueryPoint f (1 / 10) 2 μ nMax (j + 2) ab.1 ab.2) ≠ 0 := by
        rw [hq_j, hmid_eq]; exact poly_five_ne_zero_of_dyadic (2 * n + 1) (j + 2)
      rw [show j + 1 + 2 = (j + 2) + 1 by omega, itpBracket_succ]
      rcases lt_or_gt_of_ne hfm_ne with hfm_neg | hfm_pos
      · rw [itpStep_of_zero_lt (1 / 10) 2 μ nMax (j + 2) ab
          (mul_pos_of_neg_of_neg hfa_neg hfm_neg), hq_j]
        refine ⟨2 * n + 1, hmid_eq, ?_, ?_, hfb_pos⟩
        · rw [hb_eq, pow_succ]; push_cast; ring
        · dsimp only; rw [← hq_j]; exact hfm_neg
      · rw [itpStep_of_le_zero_lt (1 / 10) 2 μ nMax (j + 2) ab
          (mul_neg_of_neg_of_pos hfa_neg hfm_pos).le (mul_pos hfm_pos hfb_pos), hq_j]
        refine ⟨2 * n, ?_, hmid_eq, hfa_neg, ?_⟩
        · rw [ha_eq, pow_succ]; push_cast; ring
        · dsimp only; rw [← hq_j]; exact hfm_pos
  have hwidth_ge2 : ∀ j : ℕ,
      (itpBracket f (1 / 10) 2 μ nMax 0 1 (j + 2)).2 -
        (itpBracket f (1 / 10) 2 μ nMax 0 1 (j + 2)).1 =
          (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) := fun j ↦ by
    obtain ⟨n, ha_eq, hb_eq, _, _⟩ := hdyadic j
    rw [ha_eq, hb_eq, zpow_neg, zpow_natCast]
    push_cast; field_simp [pow_ne_zero (j + 1) two_ne_zero]; ring
  have hstop_eq : itpStopStep f (1 / 10) 2 μ nMax 0 1 = m + 2 := by
    have hmem : (itpBracket f (1 / 10) 2 μ nMax 0 1 (m + 2)).2 -
        (itpBracket f (1 / 10) 2 μ nMax 0 1 (m + 2)).1 ≤ μ := (hwidth_ge2 m).le
    rw [itpStopStep_def]
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨m + 2, hmem⟩ fun k hk ↦ ?_)
    by_contra! hkm
    change (itpBracket f (1 / 10) 2 μ nMax 0 1 k).2 -
      (itpBracket f (1 / 10) 2 μ nMax 0 1 k).1 ≤ μ at hk
    have hμ_le : μ ≤ (1 / 4 : ℝ) := by
      rw [hμ_eq, zpow_neg, zpow_natCast]
      have hpow := inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 2)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 ≤ m + 1))
      norm_num at hpow; exact hpow
    rcases k with _ | _ | j
    · simp only [itpBracket_zero] at hk; linarith
    · change ab1.2 - ab1.1 ≤ μ at hk; rw [hab1_eq] at hk; linarith
    · have hj_lt : j + 1 < m + 1 := by omega
      rw [hwidth_ge2 j] at hk
      have hlt_pow : μ < (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) := by
        rw [hμ_eq, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by norm_num) hj_lt)
      linarith
  exact ⟨hab1_eq, hab2_eq, hrad2_eq, hstop_eq⟩

end Witnesses

end PaperLib.NumericalAnalysis
