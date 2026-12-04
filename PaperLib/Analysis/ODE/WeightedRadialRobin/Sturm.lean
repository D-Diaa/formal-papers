module

public import PaperLib.Analysis.ODE.WeightedRadialRobin.Shooting

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sturm Comparison, Oscillation, and Boundary-Ratio Monotonicity for Weighted Radial Shooting

This module develops the Sturm–Liouville oscillation, comparison, interlacing, and Dirichlet–Robin
monotonicity theory on $(0, R]$ for the canonical regular shooting solution
$w_\lambda = \mathrm{ODE.weightedRadialShoot}(m, \ell, h, \lambda)$ of
$$w''(r) + \left(\frac{m - 1}{r} + h'(r)\right) w'(r)
  + \left(\lambda - \frac{\ell(\ell + m - 2)}{r^2}\right) w(r) = 0$$
with integer dimension $m \ge 1$, radius $R > 0$, spherical harmonic degree $\ell \in \mathbb{N}$,
and radial weight $h \in C^1([0, R])$.

## Main declarations

* `ODE.weightedRadialShoot_wronskian_integral`, `ODE.deriv_ne_zero_of_isWeightedRadialSol_eq_zero`,
  `ODE.deriv_ne_zero_of_weightedRadialShoot_eq_zero`: integrated weighted Wronskian identity for
  shooting solutions and simplicity of interior/boundary zeros.
* `ODE.weightedRadialShoot_pos_of_nonpos`, `ODE.weightedRadialShoot_pos_of_nonpos_zero`,
  `ODE.weightedRadialShoot_robin_pos_of_ll`: strict positivity on $(0, R]$ for $\lambda \le 0$ and
  Robin boundary sign $w_\lambda'(R) + \alpha w_\lambda(R) > 0$ for $\lambda \ll 0$ via a 1D
  Sobolev trace inequality.
* `ODE.exists_zero_isWeightedRadialSol_of_gg`, `ODE.exists_zero_weightedRadialShoot_of_gg`:
  oscillation on arbitrary compact subintervals $[a, b] \subseteq (0, R]$ for $\lambda \gg 0$ by
  Sturm–Picone comparison with scaled sine functions.
* `ODE.weightedRadialShoot_pos_of_le`, `ODE.exists_zero_weightedRadialShoot_between`,
  `ODE.weightedRadialShoot_ratio_strictAntiOn_of_pos`: Sturm comparison, zero interlacing, and
  strict antitone monotonicity of $w_\lambda'(b) / w_\lambda(b)$ on positivity intervals.
* `ODE.weightedRadialDirichletFirstEig`, `ODE.weightedRadialDirichletFirstEig_pos`,
  `ODE.weightedRadialShoot_pos_of_lt_dirichlet`, `ODE.weightedRadialShoot_dirichlet_eq_zero`,
  `ODE.weightedRadialShoot_ratio_strictAntiOn_Iio_dirichlet`,
  `ODE.continuousOn_weightedRadialShoot_ratio_Iio_dirichlet`,
  `ODE.tendsto_weightedRadialShoot_ratio_dirichlet_nhdsLT`: first Dirichlet eigenvalue
  $\lambda_D > 0$, characterization of the positivity interval $(-\infty, \lambda_D)$, and strict
  antitone monotonicity and $-\infty$ blow-up of the Robin ratio $w_\lambda'(R) / w_\lambda(R)$ on
  $(-\infty, \lambda_D)$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

namespace ODE

/-! ### Wronskian Identity, Zero Simplicity, and Near-Zero Positivity -/

section WronskianAndZeros

/-- **Integrated weighted Wronskian identity** on `[0, b] ⊆ [0, R]` for two canonical shooting
solutions `weightedRadialShoot m ℓ hm hR hh lam₁` and `weightedRadialShoot m ℓ hm hR hh lam₂`. -/
theorem weightedRadialShoot_wronskian_integral (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam₁ lam₂ : ℝ)
    {b : ℝ} (hb0 : 0 ≤ b) (hbR : b ≤ R) :
    b ^ (m - 1) * Real.exp (h b) *
      (deriv (weightedRadialShoot m ℓ hm hR hh lam₁) b *
          weightedRadialShoot m ℓ hm hR hh lam₂ b -
        weightedRadialShoot m ℓ hm hR hh lam₁ b *
          deriv (weightedRadialShoot m ℓ hm hR hh lam₂) b) =
      (lam₂ - lam₁) * ∫ r in (0 : ℝ)..b, r ^ (m - 1) * Real.exp (h r) *
        weightedRadialShoot m ℓ hm hR hh lam₁ r * weightedRadialShoot m ℓ hm hR hh lam₂ r := by
  have hw₁ := isWeightedRadialSol_weightedRadialShoot m ℓ hm hR hh lam₁
  have hw₂ := isWeightedRadialSol_weightedRadialShoot m ℓ hm hR hh lam₂
  have hwr := weightedRadial_wronskian_integral hm hh le_rfl hb0 hbR hw₁ hw₂
  have ha0 : (0 : ℝ) ^ (m - 1) * Real.exp (h 0) *
      (deriv (weightedRadialShoot m ℓ hm hR hh lam₁) 0 *
          weightedRadialShoot m ℓ hm hR hh lam₂ 0 -
        weightedRadialShoot m ℓ hm hR hh lam₁ 0 *
          deriv (weightedRadialShoot m ℓ hm hR hh lam₂) 0) = 0 := by
    rcases eq_or_ne ℓ 0 with rfl | hℓ
    · simp only [deriv_weightedRadialShoot_zero_of_zero, zero_mul, sub_self, mul_zero]
    · have hℓ1 : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ
      rw [weightedRadialShoot_zero_of_pos m hℓ1 hm hR hh lam₁,
        weightedRadialShoot_zero_of_pos m hℓ1 hm hR hh lam₂, mul_zero, zero_mul, sub_self, mul_zero]
  rw [ha0, sub_zero] at hwr
  rw [hwr, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun r _ ↦ by ring

/-- Near-zero strict positivity of `ODE.weightedRadialShootFactor` and `ODE.weightedRadialShoot`:
there exists `δ ∈ (0, R]` such that `0 < y_λ(r)` on `[0, δ]` and `0 < w_λ(r)` on `(0, δ]`. -/
theorem exists_pos_near_zero_weightedRadialShoot (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ) :
    ∃ δ ∈ Ioc 0 R,
      (∀ r ∈ Icc 0 δ, 0 < weightedRadialShootFactor m ℓ hm hR hh lam r) ∧
      (∀ r ∈ Ioc 0 δ, 0 < weightedRadialShoot m ℓ hm hR hh lam r) := by
  have hy_cont : Continuous (weightedRadialShootFactor m ℓ hm hR hh lam) :=
    (contDiff_one_weightedRadialShootFactor m ℓ hm hR hh lam).continuous
  have hy0 : 0 < weightedRadialShootFactor m ℓ hm hR hh lam 0 := by simp
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.1
    ((hy_cont.continuousAt (x := 0)).eventually (Ioi_mem_nhds hy0))
  refine ⟨min R (ε / 2), ⟨lt_min hR (half_pos hε_pos), min_le_left _ _⟩, fun r hr ↦ ?_,
    fun r hr ↦ ?_⟩
  · have hdist : dist r 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      exact hr.2.trans_lt ((min_le_right R (ε / 2)).trans_lt (half_lt_self hε_pos))
    exact hε hdist
  · rw [weightedRadialShoot_apply]
    have hdist : dist r 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
      exact hr.2.trans_lt ((min_le_right R (ε / 2)).trans_lt (half_lt_self hε_pos))
    exact mul_pos (pow_pos hr.1 ℓ) (hε hdist)

/-- Simplicity of zeros on `(0, R]` for any nontrivial `ODE.IsWeightedRadialSol`: if `u` is nonzero
at some `r₀ ∈ (0, R]` and `u z = 0` at `z ∈ (0, R]`, then `deriv u z ≠ 0`. -/
theorem deriv_ne_zero_of_isWeightedRadialSol_eq_zero {m ℓ : ℕ} {h u : ℝ → ℝ} {lam R z : ℝ}
    (hm : 1 ≤ m) (hh : ContDiffOn ℝ 1 h (Icc 0 R))
    (hu : IsWeightedRadialSol m ℓ h lam R u) (hne : ∃ r₀ ∈ Ioc 0 R, u r₀ ≠ 0)
    (hz : z ∈ Ioc 0 R) (huz : u z = 0) : deriv u z ≠ 0 := by
  obtain ⟨r₀, hr₀, hur₀⟩ := hne
  let a : ℝ := min z r₀
  have ha_pos : 0 < a := lt_min hz.1 hr₀.1
  have ha_le : a ≤ R := (min_le_left _ _).trans hz.2
  have hp_cont : ContinuousOn (fun r : ℝ ↦ r ^ (m - 1) * Real.exp (h r)) (Icc a R) :=
    (continuous_pow (m - 1)).continuousOn.mul (Real.continuous_exp.comp_continuousOn
      (hh.continuousOn.mono (Icc_subset_Icc ha_pos.le le_rfl)))
  have hq_cont : ContinuousOn (fun r : ℝ ↦
      (lam - (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2) * r ^ (m - 1) * Real.exp (h r))
      (Icc a R) :=
    ((continuousOn_const.sub (continuousOn_const.div (continuous_pow 2).continuousOn
      fun r (hr : r ∈ Icc a R) ↦ pow_ne_zero 2 (ha_pos.trans_le hr.1).ne')).mul
      (continuous_pow (m - 1)).continuousOn).mul (Real.continuous_exp.comp_continuousOn
      (hh.continuousOn.mono (Icc_subset_Icc ha_pos.le le_rfl)))
  have hq_ne := quasiDeriv_ne_zero_of_eq_zero hp_cont hq_cont
    (hu.isSturmLiouvilleSolOn_Icc hm hh ha_pos ha_le le_rfl)
    ⟨r₀, ⟨min_le_right _ _, hr₀.2⟩, hur₀⟩ ⟨min_le_left _ _, hz.2⟩ huz
  exact fun hdz ↦ hq_ne (by simp [hdz])

/-- Simplicity of zeros on `(0, R]` for `ODE.weightedRadialShoot`: at any zero `z ∈ (0, R]`,
`deriv (weightedRadialShoot m ℓ hm hR hh lam) z ≠ 0`. -/
theorem deriv_ne_zero_of_weightedRadialShoot_eq_zero (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ)
    {z : ℝ} (hz : z ∈ Ioc 0 R) (hwz : weightedRadialShoot m ℓ hm hR hh lam z = 0) :
    deriv (weightedRadialShoot m ℓ hm hR hh lam) z ≠ 0 := by
  obtain ⟨δ, hδ, _, hw_pos⟩ := exists_pos_near_zero_weightedRadialShoot m ℓ hm hR hh lam
  exact deriv_ne_zero_of_isWeightedRadialSol_eq_zero hm hh
    (isWeightedRadialSol_weightedRadialShoot m ℓ hm hR hh lam)
    ⟨δ, hδ, (hw_pos δ ⟨hδ.1, le_rfl⟩).ne'⟩ hz hwz

/-- Any canonical shooting solution `w_λ` that is nonnegative on `(0, b]` (`0 < b ≤ R`) is strictly
positive on `(0, b)`. -/
theorem weightedRadialShoot_pos_of_Ioc_nonneg (m ℓ : ℕ) {h : ℝ → ℝ} {R b : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ)
    (hb : b ≤ R) (hw_nn : ∀ r ∈ Ioc 0 b, 0 ≤ weightedRadialShoot m ℓ hm hR hh lam r) :
    ∀ r ∈ Ioo 0 b, 0 < weightedRadialShoot m ℓ hm hR hh lam r := by
  set w := weightedRadialShoot m ℓ hm hR hh lam
  have hw := isWeightedRadialSol_weightedRadialShoot m ℓ hm hR hh lam
  intro r hr
  refine lt_of_le_of_ne (hw_nn r (Ioo_subset_Ioc_self hr)) (fun hwr0 ↦ ?_)
  have hloc : IsLocalMin w r := by
    refine Filter.eventually_iff_exists_mem.2 ⟨Ioo 0 b, isOpen_Ioo.mem_nhds hr, fun s hs ↦ ?_⟩
    rw [← hwr0]; exact hw_nn s (Ioo_subset_Ioc_self hs)
  have hdz : deriv w r = 0 := hloc.deriv_eq_zero
  exact deriv_ne_zero_of_weightedRadialShoot_eq_zero m ℓ hm hR hh lam
    ⟨hr.1, hr.2.le.trans hb⟩ hwr0.symm hdz

/-- If `w_λ > 0` on `(0, b)` and `w_λ(b) = 0` for `b ∈ (0, R]`, then `deriv w_λ b < 0`. -/
theorem deriv_neg_of_pos_of_eq_zero (m ℓ : ℕ) {h : ℝ → ℝ} {R b : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ)
    (hb : b ∈ Ioc 0 R) (hw_pos : ∀ r ∈ Ioo 0 b, 0 < weightedRadialShoot m ℓ hm hR hh lam r)
    (hwb : weightedRadialShoot m ℓ hm hR hh lam b = 0) :
    deriv (weightedRadialShoot m ℓ hm hR hh lam) b < 0 := by
  set w := weightedRadialShoot m ℓ hm hR hh lam
  have hw := isWeightedRadialSol_weightedRadialShoot m ℓ hm hR hh lam
  have hne := deriv_ne_zero_of_weightedRadialShoot_eq_zero m ℓ hm hR hh lam hb hwb
  refine lt_of_le_of_ne ?_ hne
  have hnot : b ∉ Ioo 0 b := fun h0 ↦ lt_irrefl b h0.2
  have hsl : Tendsto (fun r ↦ slope w b r) (𝓝[Ioo 0 b] b) (𝓝 (deriv w b)) :=
    (hasDerivWithinAt_iff_tendsto_slope' hnot).1
      ((hw.hasDerivWithinAt_left hR (Ioc_subset_Icc_self hb)).mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hb.2)))
  have hneBot : (𝓝[Ioo 0 b] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
    rw [closure_Ioo hb.1.ne]; exact right_mem_Icc.2 hb.1.le
  refine le_of_tendsto hsl (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
  rw [slope_def_field, hwb, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hw_pos r hr).le (sub_nonpos.2 hr.2.le)

/-- First-zero extraction: if `w_λ` vanishes at some point of `(0, R]`, then there exists
`a ∈ (0, R]` such that `w_λ > 0` on `(0, a)` and `w_λ(a) = 0`. -/
theorem exists_first_zero_weightedRadialShoot (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ)
    (hex : ∃ r ∈ Ioc 0 R, weightedRadialShoot m ℓ hm hR hh lam r ≤ 0) :
    ∃ a ∈ Ioc 0 R,
      (∀ r ∈ Ioo 0 a, 0 < weightedRadialShoot m ℓ hm hR hh lam r) ∧
      weightedRadialShoot m ℓ hm hR hh lam a = 0 ∧
      deriv (weightedRadialShoot m ℓ hm hR hh lam) a < 0 := by
  set w := weightedRadialShoot m ℓ hm hR hh lam
  have hw := isWeightedRadialSol_weightedRadialShoot m ℓ hm hR hh lam
  obtain ⟨δ, hδ, _, hw_pos_δ⟩ := exists_pos_near_zero_weightedRadialShoot m ℓ hm hR hh lam
  let Z : Set ℝ := {r ∈ Ioc 0 R | w r ≤ 0}
  have hZ_ne : Z.Nonempty := hex
  have hZ_bdd : BddBelow Z := ⟨0, fun _ hr ↦ hr.1.1.le⟩
  let a : ℝ := sInf Z
  have ha_ge_δ : δ ≤ a := le_csInf hZ_ne fun r hr ↦ by
    by_contra hlt
    exact (hw_pos_δ r ⟨hr.1.1, (not_le.1 hlt).le⟩).not_ge hr.2
  have ha_mem : a ∈ Ioc 0 R := by
    obtain ⟨r₁, hr₁⟩ := hex
    exact ⟨hδ.1.trans_le ha_ge_δ, csInf_le hZ_bdd ⟨hr₁.1, hr₁.2⟩ |>.trans hr₁.1.2⟩
  have hw_pos_ioo : ∀ r ∈ Ioo 0 a, 0 < w r := fun r hr ↦ by
    by_contra hle
    exact (csInf_le hZ_bdd ⟨⟨hr.1, hr.2.le.trans ha_mem.2⟩, not_lt.1 hle⟩).not_gt hr.2
  have hwa : w a = 0 := by
    have hle : w a ≤ 0 := by
      have ha_cl : a ∈ closure Z := csInf_mem_closure hZ_ne hZ_bdd
      have hw_cont : ContinuousOn w (Icc 0 R) := hw.continuousOn
      have hZ_sub : Z ⊆ Icc 0 R := fun _ hr ↦ Ioc_subset_Icc_self hr.1
      rw [mem_closure_iff_nhdsWithin_neBot] at ha_cl
      exact le_of_tendsto ((hw_cont a (Ioc_subset_Icc_self ha_mem)).mono_left
        (nhdsWithin_mono a hZ_sub)) (eventually_nhdsWithin_of_forall fun _ hr ↦ hr.2)
    have hge : 0 ≤ w a := by
      have hneBot : (𝓝[Ioo 0 a] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
        rw [closure_Ioo ha_mem.1.ne]; exact right_mem_Icc.2 ha_mem.1.le
      exact ge_of_tendsto ((hw.continuousOn a (Ioc_subset_Icc_self ha_mem)).mono_left
        (nhdsWithin_mono a (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ha_mem.2))))
        (eventually_nhdsWithin_of_forall fun r hr ↦ (hw_pos_ioo r hr).le)
    exact le_antisymm hle hge
  exact ⟨a, ha_mem, hw_pos_ioo, hwa, deriv_neg_of_pos_of_eq_zero m ℓ hm hR hh lam ha_mem hw_pos_ioo
    hwa⟩

end WronskianAndZeros

/-! ### Non-Oscillation for `lam ≤ 0` and Robin Positivity for `lam ≪ 0` -/

section NonpositiveAndNegative

private lemma continuousOn_sq_mul_weight {m : ℕ} {h u : ℝ → ℝ} {R : ℝ}
    (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (hu : ContinuousOn u (Icc 0 R)) :
    ContinuousOn (fun r ↦ u r ^ 2 * r ^ (m - 1) * Real.exp (h r)) (Icc 0 R) :=
  ((hu.pow 2).mul (continuous_pow (m - 1)).continuousOn).mul
    (Real.continuous_exp.comp_continuousOn hh.continuousOn)

private lemma eq_zero_of_integral_nonneg_continuousOn {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_nn : ∀ r ∈ Icc a b, 0 ≤ g r)
    (hint : ∫ r in a..b, g r = 0) : ∀ r ∈ Icc a b, g r = 0 := by
  intro r hr
  refine le_antisymm ?_ (hg_nn r hr)
  by_contra hpos
  have hg_pos : 0 < g r := not_le.1 hpos
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 ((hg_cont r hr).eventually (Ioi_mem_nhds (half_lt_self hg_pos))))
  let c : ℝ := max a (r - ε / 2)
  let d : ℝ := min b (r + ε / 2)
  have hcd : c < d := by
    dsimp only [c, d]
    exact max_lt (lt_min hab (by linarith [hr.1])) (lt_min (by linarith [hr.2]) (by linarith))
  have hc_ge : a ≤ c := le_max_left _ _
  have hd_le : d ≤ b := min_le_left _ _
  have hsub_ge : ∀ s ∈ Icc c d, g r / 2 ≤ g s := fun s hs ↦ by
    have hdist : dist s r < ε := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1, le_max_right a (r - ε / 2)],
        by linarith [hs.2, min_le_right b (r + ε / 2)]⟩
    exact (hε hdist ⟨hc_ge.trans hs.1, hs.2.trans hd_le⟩).le
  have hi1 : IntervalIntegrable g volume a c :=
    (hg_cont.mono (Icc_subset_Icc_right (hcd.le.trans hd_le))).intervalIntegrable_of_Icc hc_ge
  have hi2 : IntervalIntegrable g volume c d :=
    (hg_cont.mono (Icc_subset_Icc hc_ge hd_le)).intervalIntegrable_of_Icc hcd.le
  have hi3 : IntervalIntegrable g volume d b :=
    (hg_cont.mono (Icc_subset_Icc_left (hc_ge.trans hcd.le))).intervalIntegrable_of_Icc hd_le
  have hpos_cd : 0 < ∫ s in c..d, g s := by
    have hle := intervalIntegral.integral_mono_on hcd.le
      (intervalIntegrable_const) hi2 hsub_ge
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact lt_of_lt_of_le (mul_pos (sub_pos.2 hcd) (half_pos hg_pos)) hle
  have hnn1 : 0 ≤ ∫ s in a..c, g s :=
    intervalIntegral.integral_nonneg hc_ge fun s hs ↦
      hg_nn s ⟨hs.1, hs.2.trans (hcd.le.trans hd_le)⟩
  have hnn3 : 0 ≤ ∫ s in d..b, g s :=
    intervalIntegral.integral_nonneg hd_le fun s hs ↦
      hg_nn s ⟨(hc_ge.trans hcd.le).trans hs.1, hs.2⟩
  have hsum : (∫ s in a..c, g s) + (∫ s in c..d, g s) + ∫ s in d..b, g s = ∫ s in a..b, g s := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  linarith

/-- **Positivity of `ODE.weightedRadialShoot` for `lam ≤ 0`.** For any `1 ≤ m`, `ℓ : ℕ`,
`0 < R`, `h ∈ C¹([0, R])`, and `lam ≤ 0`, `w_λ(r) > 0` for every `r ∈ (0, R]` and `y_λ(r) > 0`
for every `r ∈ [0, R]`. -/
theorem weightedRadialShoot_pos_of_nonpos (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) {lam : ℝ} (hlam : lam ≤ 0) :
    (∀ r ∈ Icc 0 R, 0 < weightedRadialShootFactor m ℓ hm hR hh lam r) ∧
    (∀ r ∈ Ioc 0 R, 0 < weightedRadialShoot m ℓ hm hR hh lam r) := by
  set w := weightedRadialShoot m ℓ hm hR hh lam
  set y := weightedRadialShootFactor m ℓ hm hR hh lam
  have hw := isWeightedRadialSol_weightedRadialShoot m ℓ hm hR hh lam
  have hy_cont := contDiffOn_one_weightedRadialShootFactor m ℓ hm hR hh lam
  have hw_pos : ∀ r ∈ Ioc 0 R, 0 < w r := by
    by_contra hnot
    push Not at hnot
    obtain ⟨z, hz, hw_ioo, hwz, _⟩ := exists_first_zero_weightedRadialShoot m ℓ hm hR hh lam hnot
    have hener := hw.energy_sub_boundary_eq hm hz.1 hz.2 hh
      (hy_cont.continuousOn.mono (Icc_subset_Icc_right hz.2))
      (fun r _ ↦ weightedRadialShoot_apply m ℓ hm hR hh lam r) (fun _ hℓ0 ↦ by
        subst hℓ0; exact deriv_weightedRadialShoot_zero_of_zero m hm hR hh lam)
    rw [hwz, mul_zero] at hener
    have hrhs_le : lam * ∫ r in (0 : ℝ)..z, w r ^ 2 * r ^ (m - 1) * Real.exp (h r) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hlam (intervalIntegral.integral_nonneg hz.1.le fun r hr ↦
        mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hr.1 _)) (Real.exp_pos _).le)
    let g : ℝ → ℝ := fun r ↦ deriv w r ^ 2 * r ^ (m - 1) * Real.exp (h r)
    have hg_cont : ContinuousOn g (Icc 0 z) :=
      continuousOn_sq_mul_weight (hh.mono (Icc_subset_Icc_right hz.2))
        (hw.continuousOn_deriv.mono (Icc_subset_Icc_right hz.2))
    have hF_cont : ContinuousOn (fun r ↦ g r +
        if ℓ = 0 then 0 else (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) *
          r ^ (m + 2 * ℓ - 3) * y r ^ 2 * Real.exp (h r)) (Icc 0 z) := by
      refine hg_cont.add ?_
      split_ifs
      · exact continuousOn_const
      · exact (((continuousOn_const.mul (continuous_pow (m + 2 * ℓ - 3)).continuousOn).mul
          ((hy_cont.continuousOn.mono (Icc_subset_Icc_right hz.2)).pow 2)).mul
          (Real.continuous_exp.comp_continuousOn
            (hh.continuousOn.mono (Icc_subset_Icc_right hz.2))))
    have hF_int : IntervalIntegrable (fun r ↦ ((deriv w r) ^ 2 +
        (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 * w r ^ 2) * r ^ (m - 1) * Real.exp (h r))
        volume 0 z := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz.1.le]
      refine (hF_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun (fun r hr ↦ ?_)
        measurableSet_Ioc
      rcases eq_or_ne ℓ 0 with rfl | hℓ
      · simp [g]
      · simp only [hℓ, ↓reduceIte, g]
        have hr0 : r ≠ 0 := hr.1.ne'
        have hpow : (r ^ ℓ) ^ 2 / r ^ 2 * r ^ (m - 1) = r ^ (m + 2 * ℓ - 3) := by
          have h2 : m + 2 * ℓ - 3 + 2 = 2 * ℓ + (m - 1) := by omega
          rw [← pow_mul, mul_comm ℓ 2, div_mul_eq_mul_div, ← pow_add,
            div_eq_iff (pow_ne_zero 2 hr0), ← pow_add, h2]
        rw [show w r = r ^ ℓ * y r from weightedRadialShoot_apply m ℓ hm hR hh lam r]
        calc deriv w r ^ 2 * r ^ (m - 1) * Real.exp (h r) +
              (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) * r ^ (m + 2 * ℓ - 3) * y r ^ 2 * Real.exp (h r)
            = deriv w r ^ 2 * r ^ (m - 1) * Real.exp (h r) +
              (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) * ((r ^ ℓ) ^ 2 / r ^ 2 * r ^ (m - 1)) *
              y r ^ 2 * Real.exp (h r) := by rw [hpow]
          _ = (deriv w r ^ 2 + (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 * (r ^ ℓ * y r) ^ 2) *
              r ^ (m - 1) * Real.exp (h r) := by ring
    have hg_le_F : ∫ r in (0 : ℝ)..z, g r ≤ ∫ r in (0 : ℝ)..z, ((deriv w r) ^ 2 +
        (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 * w r ^ 2) * r ^ (m - 1) * Real.exp (h r) := by
      refine intervalIntegral.integral_mono_on hz.1.le
        (hg_cont.intervalIntegrable_of_Icc hz.1.le) hF_int fun r hr ↦ ?_
      have hcoeff_nn : 0 ≤ (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) := by
        rcases eq_or_ne ℓ 0 with rfl | hℓ
        · simp
        · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
          have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast Nat.pos_of_ne_zero hℓ
          exact mul_nonneg (by positivity) (by linarith)
      have hcent_nn : 0 ≤ (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 * w r ^ 2 *
          r ^ (m - 1) * Real.exp (h r) :=
        mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hcoeff_nn (sq_nonneg _)) (sq_nonneg _))
          (pow_nonneg hr.1 _)) (Real.exp_pos _).le
      dsimp only [g]; linarith
    have hg_nn : ∀ r ∈ Icc 0 z, 0 ≤ g r := fun r hr ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hr.1 _)) (Real.exp_pos _).le
    have hg_int_zero : ∫ r in (0 : ℝ)..z, g r = 0 :=
      le_antisymm (by linarith) (intervalIntegral.integral_nonneg hz.1.le hg_nn)
    have hgz : ∀ r ∈ Icc 0 z, g r = 0 :=
      eq_zero_of_integral_nonneg_continuousOn hz.1 hg_cont hg_nn hg_int_zero
    have hdw_zero : ∀ r ∈ Ioo 0 z, HasDerivAt w 0 r := fun r hr ↦ by
      have h1 : deriv w r ^ 2 * r ^ (m - 1) * Real.exp (h r) = 0 := hgz r (Ioo_subset_Icc_self hr)
      have hdw : deriv w r = 0 := sq_eq_zero_iff.1 ((mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right
        (Real.exp_pos _).ne')).resolve_right (pow_pos hr.1 _).ne')
      exact (hw.hasDerivAt_left ⟨hr.1, hr.2.trans_le hz.2⟩).congr_deriv hdw
    have hconst : ∀ r ∈ Icc 0 z, w r = w z := fun r hr ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.2
        (hw.continuousOn.mono (Icc_subset_Icc hr.1 hz.2))
        (fun s hs ↦ hdw_zero s ⟨hr.1.trans_lt hs.1, hs.2⟩) IntervalIntegrable.zero
      rw [intervalIntegral.integral_zero] at hftc
      linarith
    obtain ⟨δ, hδ, _, hw_pos_δ⟩ := exists_pos_near_zero_weightedRadialShoot m ℓ hm hR hh lam
    have hm_pos : min (δ / 2) (z / 2) ∈ Ioo 0 z :=
      ⟨lt_min (half_pos hδ.1) (half_pos hz.1), (min_le_right _ _).trans_lt (half_lt_self hz.1)⟩
    have hm_δ : min (δ / 2) (z / 2) ∈ Ioc 0 δ :=
      ⟨hm_pos.1, (min_le_left _ _).trans (half_lt_self hδ.1).le⟩
    have hpos := hw_pos_δ (min (δ / 2) (z / 2)) hm_δ
    dsimp only [w] at hconst hwz
    rw [hconst _ (Ioo_subset_Icc_self hm_pos), hwz] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨fun r hr ↦ ?_, hw_pos⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · dsimp only [y]; simp
  · have hwr := hw_pos r ⟨hr0, hr.2⟩
    dsimp only [w, y] at hwr ⊢
    rw [weightedRadialShoot_apply] at hwr
    exact pos_of_mul_pos_right hwr (pow_pos hr0 ℓ).le

/-- Specialization of `ODE.weightedRadialShoot_pos_of_nonpos` to `ℓ = 0`: `w_λ > 0` on the whole
closed interval `[0, R]` for `lam ≤ 0`. -/
theorem weightedRadialShoot_pos_of_nonpos_zero (m : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) {lam : ℝ} (hlam : lam ≤ 0) :
    ∀ r ∈ Icc 0 R, 0 < weightedRadialShoot m 0 hm hR hh lam r := by
  intro r hr
  simpa [weightedRadialShoot_apply] using
    (weightedRadialShoot_pos_of_nonpos m 0 hm hR hh hlam).1 r hr

/-- **Positivity and positive Robin boundary sign for `lam ≪ 0`.** For any `1 ≤ m`, `ℓ : ℕ`,
`0 < R`, `h ∈ C¹([0, R])`, and `α : ℝ`, there exists `lam₀ ≤ 0` such that for all `lam ≤ lam₀`,
`w_λ > 0` on `(0, R]` and `deriv w_λ R + α * w_λ R > 0`. -/
theorem weightedRadialShoot_robin_pos_of_ll (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (α : ℝ) :
    ∃ lam₀ ≤ 0, ∀ lam ≤ lam₀,
      (∀ r ∈ Ioc 0 R, 0 < weightedRadialShoot m ℓ hm hR hh lam r) ∧
      0 < deriv (weightedRadialShoot m ℓ hm hR hh lam) R +
        α * weightedRadialShoot m ℓ hm hR hh lam R := by
  let wt : ℝ → ℝ := fun r ↦ r ^ (m - 1) * Real.exp (h r)
  have hwt_cont : ContinuousOn wt (Icc 0 R) :=
    (continuous_pow (m - 1)).continuousOn.mul
      (Real.continuous_exp.comp_continuousOn hh.continuousOn)
  have hR2 : R / 2 ≤ R := by linarith
  have hsub_r2 : Icc (R / 2) R ⊆ Icc 0 R := Icc_subset_Icc_left (by linarith)
  obtain ⟨s_min, hs_min, hs_min_le⟩ := isCompact_Icc.exists_isMinOn ⟨R, hR2, le_rfl⟩
    (hwt_cont.mono hsub_r2)
  set c_min : ℝ := wt s_min
  set C_max : ℝ := wt R
  have hc_min_pos : 0 < c_min :=
    mul_pos (pow_pos (by linarith [hs_min.1]) _) (Real.exp_pos _)
  have hC_max_pos : 0 < C_max := mul_pos (pow_pos hR _) (Real.exp_pos _)
  let ε : ℝ := c_min / (2 * (|α| * C_max + 1))
  have hε_pos : 0 < ε := by positivity
  let K : ℝ := |α| * C_max * (2 / R + ε⁻¹) / c_min
  have hK_nn : 0 ≤ K := by positivity
  refine ⟨-(K + 1), by linarith, fun lam hlam ↦ ?_⟩
  have hlam0 : lam ≤ 0 := hlam.trans (by linarith)
  have hw_pos := (weightedRadialShoot_pos_of_nonpos m ℓ hm hR hh hlam0).2
  refine ⟨hw_pos, ?_⟩
  set w := weightedRadialShoot m ℓ hm hR hh lam
  set y := weightedRadialShootFactor m ℓ hm hR hh lam
  have hw := isWeightedRadialSol_weightedRadialShoot m ℓ hm hR hh lam
  have hy_cont := contDiffOn_one_weightedRadialShootFactor m ℓ hm hR hh lam
  have hener := hw.energy_sub_boundary_eq hm hR le_rfl hh hy_cont.continuousOn
    (fun r _ ↦ weightedRadialShoot_apply m ℓ hm hR hh lam r) (fun _ hℓ0 ↦ by
      subst hℓ0; exact deriv_weightedRadialShoot_zero_of_zero m hm hR hh lam)
  have hi_dw2_wt : IntervalIntegrable (fun r ↦ deriv w r ^ 2 * wt r) volume 0 R :=
    ((hw.continuousOn_deriv.pow 2).mul hwt_cont).intervalIntegrable_of_Icc hR.le
  have hi_w2_wt : IntervalIntegrable (fun r ↦ w r ^ 2 * wt r) volume 0 R :=
    ((hw.continuousOn.pow 2).mul hwt_cont).intervalIntegrable_of_Icc hR.le
  have hi_w2 : IntervalIntegrable (fun r ↦ w r ^ 2) volume (R / 2) R :=
    ((hw.continuousOn.mono hsub_r2).pow 2).intervalIntegrable_of_Icc hR2
  have hi_dw2 : IntervalIntegrable (fun r ↦ deriv w r ^ 2) volume (R / 2) R :=
    ((hw.continuousOn_deriv.mono hsub_r2).pow 2).intervalIntegrable_of_Icc hR2
  have hi_tail : IntervalIntegrable (fun r ↦ ε * deriv w r ^ 2 + ε⁻¹ * w r ^ 2) volume (R / 2) R :=
    (hi_dw2.const_mul ε).add (hi_w2.const_mul ε⁻¹)
  have hIw2_pos : 0 < ∫ r in (0 : ℝ)..R, w r ^ 2 * wt r := by
    have hnn : ∀ r ∈ Icc 0 R, 0 ≤ w r ^ 2 * wt r := fun r hr ↦
      mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hr.1 _) (Real.exp_pos _).le)
    refine lt_of_le_of_ne (intervalIntegral.integral_nonneg hR.le hnn) fun h0 ↦ ?_
    have hz := eq_zero_of_integral_nonneg_continuousOn hR ((hw.continuousOn.pow 2).mul hwt_cont)
      hnn h0.symm R ⟨hR.le, le_rfl⟩
    dsimp only [Pi.mul_apply, Pi.pow_apply, w] at hz
    have hposR : 0 < w R ^ 2 * wt R := mul_pos (sq_pos_of_pos (hw_pos R ⟨hR, le_rfl⟩)) hC_max_pos
    dsimp only [w] at hposR
    linarith
  have hwR_sq_le_t : ∀ t ∈ Icc (R / 2) R,
      w R ^ 2 ≤ w t ^ 2 + ∫ r in (R / 2)..R, (ε * deriv w r ^ 2 + ε⁻¹ * w r ^ 2) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (half_pos hR) ht.1
    have hsub_tR : Icc t R ⊆ Icc 0 R := Icc_subset_Icc_left ht_pos.le
    have hi_prod : IntervalIntegrable (fun r ↦ (2 : ℝ) * (w r * deriv w r)) volume t R :=
      (continuousOn_const.mul ((hw.continuousOn.mono hsub_tR).mul
        (hw.continuousOn_deriv.mono hsub_tR))).intervalIntegrable_of_Icc ht.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2
      ((hw.continuousOn.mono hsub_tR).pow 2)
      (fun r hr ↦ ((hw.hasDerivAt_left ⟨lt_trans ht_pos hr.1, hr.2⟩).pow 2).congr_deriv
        (by norm_num; ring)) hi_prod
    dsimp only [Pi.pow_apply] at hftc
    have h1 : ∫ r in t..R, (2 : ℝ) * (w r * deriv w r) ≤
        ∫ r in t..R, (ε * deriv w r ^ 2 + ε⁻¹ * w r ^ 2) := by
      refine intervalIntegral.integral_mono_on ht.2 hi_prod
        (hi_tail.mono_set (by
          rw [uIcc_of_le ht.2, uIcc_of_le hR2]; exact Icc_subset_Icc ht.1 le_rfl))
        fun r _ ↦ ?_
      have hsq : 2 * ε * (w r * deriv w r) ≤ ε ^ 2 * deriv w r ^ 2 + w r ^ 2 := by
        nlinarith [sq_nonneg (ε * deriv w r - w r)]
      calc 2 * (w r * deriv w r) = (2 * ε * (w r * deriv w r)) / ε := by field_simp [hε_pos.ne']
        _ ≤ (ε ^ 2 * deriv w r ^ 2 + w r ^ 2) / ε := by gcongr
        _ = ε * deriv w r ^ 2 + ε⁻¹ * w r ^ 2 := by field_simp [hε_pos.ne']
    have h2 : ∫ r in t..R, (ε * deriv w r ^ 2 + ε⁻¹ * w r ^ 2) ≤
        ∫ r in (R / 2)..R, (ε * deriv w r ^ 2 + ε⁻¹ * w r ^ 2) := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hi_tail.mono_set (by
          rw [uIcc_of_le ht.1, uIcc_of_le hR2]; exact Icc_subset_Icc le_rfl ht.2))
        (hi_tail.mono_set (by
          rw [uIcc_of_le ht.2, uIcc_of_le hR2]; exact Icc_subset_Icc ht.1 le_rfl))
      have hnn : 0 ≤ ∫ r in (R / 2)..t, (ε * deriv w r ^ 2 + ε⁻¹ * w r ^ 2) :=
        intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ by positivity
      linarith
    linarith
  have hsobolev : w R ^ 2 ≤ (2 / R + ε⁻¹) * (∫ r in (R / 2)..R, w r ^ 2) +
      ε * (∫ r in (R / 2)..R, deriv w r ^ 2) := by
    let M_tail := ∫ r in (R / 2)..R, (ε * deriv w r ^ 2 + ε⁻¹ * w r ^ 2)
    have hmono := intervalIntegral.integral_mono_on hR2 intervalIntegrable_const
      (hi_w2.add intervalIntegrable_const) hwR_sq_le_t
    rw [intervalIntegral.integral_const,
      intervalIntegral.integral_add hi_w2 intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at hmono
    have hR_sub : R - R / 2 = R / 2 := by ring
    rw [hR_sub] at hmono
    have hM_eq : M_tail = ε * (∫ r in (R / 2)..R, deriv w r ^ 2) +
        ε⁻¹ * (∫ r in (R / 2)..R, w r ^ 2) := by
      dsimp only [M_tail]
      rw [intervalIntegral.integral_add (hi_dw2.const_mul ε) (hi_w2.const_mul ε⁻¹),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hdiv : w R ^ 2 ≤ (∫ t in (R / 2)..R, w t ^ 2) / (R / 2) + M_tail := by
      have hR2_pos : 0 < R / 2 := half_pos hR
      calc w R ^ 2 = ((R / 2) * w R ^ 2) / (R / 2) := by field_simp [hR2_pos.ne']
        _ ≤ ((∫ t in (R / 2)..R, w t ^ 2) + (R / 2) * M_tail) / (R / 2) := by gcongr
        _ = (∫ t in (R / 2)..R, w t ^ 2) / (R / 2) + M_tail := by field_simp [hR2_pos.ne']
    rw [hM_eq] at hdiv
    calc w R ^ 2 ≤ (∫ t in (R / 2)..R, w t ^ 2) / (R / 2) +
          (ε * (∫ r in (R / 2)..R, deriv w r ^ 2) + ε⁻¹ * (∫ r in (R / 2)..R, w r ^ 2)) := hdiv
      _ = (2 / R + ε⁻¹) * (∫ r in (R / 2)..R, w r ^ 2) +
          ε * (∫ r in (R / 2)..R, deriv w r ^ 2) := by ring
  have hcomp_w2 : ∫ r in (R / 2)..R, w r ^ 2 ≤ c_min⁻¹ * ∫ r in (0 : ℝ)..R, w r ^ 2 * wt r := by
    have h1 : ∫ r in (R / 2)..R, w r ^ 2 ≤ ∫ r in (R / 2)..R, c_min⁻¹ * (w r ^ 2 * wt r) := by
      refine intervalIntegral.integral_mono_on hR2 hi_w2
        ((hi_w2_wt.mono_set (by rw [uIcc_of_le hR2, uIcc_of_le hR.le]; exact hsub_r2)).const_mul
          c_min⁻¹) fun r hr ↦ ?_
      have hc_le : c_min ≤ wt r := hs_min_le hr
      calc w r ^ 2 = c_min⁻¹ * (w r ^ 2 * c_min) := by field_simp [hc_min_pos.ne']
        _ ≤ c_min⁻¹ * (w r ^ 2 * wt r) := by gcongr
    have h2 : ∫ r in (R / 2)..R, w r ^ 2 * wt r ≤ ∫ r in (0 : ℝ)..R, w r ^ 2 * wt r := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hi_w2_wt.mono_set (by
          rw [uIcc_of_le (half_pos hR).le, uIcc_of_le hR.le]; exact Icc_subset_Icc_right hR2))
        (hi_w2_wt.mono_set (by rw [uIcc_of_le hR2, uIcc_of_le hR.le]; exact hsub_r2))
      have hnn : 0 ≤ ∫ r in (0 : ℝ)..(R / 2), w r ^ 2 * wt r :=
        intervalIntegral.integral_nonneg (half_pos hR).le fun r hr ↦
          mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hr.1 _) (Real.exp_pos _).le)
      linarith
    rw [intervalIntegral.integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hc_min_pos.le))
  have hcomp_dw2 :
      ∫ r in (R / 2)..R, deriv w r ^ 2 ≤ c_min⁻¹ * ∫ r in (0 : ℝ)..R, deriv w r ^ 2 * wt r := by
    have h1 : ∫ r in (R / 2)..R, deriv w r ^ 2 ≤
        ∫ r in (R / 2)..R, c_min⁻¹ * (deriv w r ^ 2 * wt r) := by
      refine intervalIntegral.integral_mono_on hR2 hi_dw2
        ((hi_dw2_wt.mono_set (by rw [uIcc_of_le hR2, uIcc_of_le hR.le]; exact hsub_r2)).const_mul
          c_min⁻¹) fun r hr ↦ ?_
      have hc_le : c_min ≤ wt r := hs_min_le hr
      calc deriv w r ^ 2 = c_min⁻¹ * (deriv w r ^ 2 * c_min) := by field_simp [hc_min_pos.ne']
        _ ≤ c_min⁻¹ * (deriv w r ^ 2 * wt r) := by gcongr
    have h2 : ∫ r in (R / 2)..R, deriv w r ^ 2 * wt r ≤
        ∫ r in (0 : ℝ)..R, deriv w r ^ 2 * wt r := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hi_dw2_wt.mono_set (by
          rw [uIcc_of_le (half_pos hR).le, uIcc_of_le hR.le]; exact Icc_subset_Icc_right hR2))
        (hi_dw2_wt.mono_set (by rw [uIcc_of_le hR2, uIcc_of_le hR.le]; exact hsub_r2))
      have hnn : 0 ≤ ∫ r in (0 : ℝ)..(R / 2), deriv w r ^ 2 * wt r :=
        intervalIntegral.integral_nonneg (half_pos hR).le fun r hr ↦
          mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hr.1 _) (Real.exp_pos _).le)
      linarith
    rw [intervalIntegral.integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hc_min_pos.le))
  have henergy_ge : ∫ r in (0 : ℝ)..R, deriv w r ^ 2 * wt r ≤
      ∫ r in (0 : ℝ)..R, ((deriv w r) ^ 2 +
        (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 * (w r) ^ 2) * wt r := by
    have hF_cont : ContinuousOn (fun r ↦ deriv w r ^ 2 * wt r +
        if ℓ = 0 then 0 else (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) *
          r ^ (m + 2 * ℓ - 3) * y r ^ 2 * Real.exp (h r)) (Icc 0 R) := by
      refine ((hw.continuousOn_deriv.pow 2).mul hwt_cont).add ?_
      split_ifs
      · exact continuousOn_const
      · exact (((continuousOn_const.mul (continuous_pow (m + 2 * ℓ - 3)).continuousOn).mul
          (hy_cont.continuousOn.pow 2)).mul
          (Real.continuous_exp.comp_continuousOn hh.continuousOn))
    have hF_int : IntervalIntegrable (fun r ↦ ((deriv w r) ^ 2 +
        (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 * (w r) ^ 2) * wt r) volume 0 R := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
      refine (hF_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun (fun r hr ↦ ?_)
        measurableSet_Ioc
      rcases eq_or_ne ℓ 0 with rfl | hℓ
      · simp
      · simp only [hℓ, ↓reduceIte]
        have hpow : (r ^ ℓ) ^ 2 / r ^ 2 * r ^ (m - 1) = r ^ (m + 2 * ℓ - 3) := by
          have h2 : m + 2 * ℓ - 3 + 2 = 2 * ℓ + (m - 1) := by omega
          rw [← pow_mul, mul_comm ℓ 2, div_mul_eq_mul_div, ← pow_add,
            div_eq_iff (pow_ne_zero 2 hr.1.ne'), ← pow_add, h2]
        dsimp only [w, y]
        rw [weightedRadialShoot_apply]
        calc deriv (weightedRadialShoot m ℓ hm hR hh lam) r ^ 2 * wt r +
              (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) * r ^ (m + 2 * ℓ - 3) *
                weightedRadialShootFactor m ℓ hm hR hh lam r ^ 2 * Real.exp (h r)
            = deriv (weightedRadialShoot m ℓ hm hR hh lam) r ^ 2 * wt r +
              (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) * ((r ^ ℓ) ^ 2 / r ^ 2 * r ^ (m - 1)) *
                weightedRadialShootFactor m ℓ hm hR hh lam r ^ 2 * Real.exp (h r) := by
                rw [hpow]
          _ = (deriv (weightedRadialShoot m ℓ hm hR hh lam) r ^ 2 +
                (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 *
                  (r ^ ℓ * weightedRadialShootFactor m ℓ hm hR hh lam r) ^ 2) * wt r := by
                dsimp only [wt]; ring
    refine intervalIntegral.integral_mono_on hR.le hi_dw2_wt hF_int fun r hr ↦ ?_
    have hcoeff_nn : 0 ≤ (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) := by
      rcases eq_or_ne ℓ 0 with rfl | hℓ
      · simp
      · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast Nat.pos_of_ne_zero hℓ
        exact mul_nonneg (by positivity) (by linarith)
    have hcent_nn : 0 ≤ (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 * w r ^ 2 * wt r :=
      mul_nonneg (mul_nonneg (div_nonneg hcoeff_nn (sq_nonneg _)) (sq_nonneg _))
        (mul_nonneg (pow_nonneg hr.1 _) (Real.exp_pos _).le)
    linarith
  have hbd_abs : |α| * C_max * w R ^ 2 ≤
      (1 / 2 : ℝ) * (∫ r in (0 : ℝ)..R, deriv w r ^ 2 * wt r) +
        K * (∫ r in (0 : ℝ)..R, w r ^ 2 * wt r) := by
    have hε_le : |α| * C_max * (ε * c_min⁻¹) ≤ 1 / 2 := by
      have hpos : 0 < |α| * C_max + 1 := by positivity
      calc |α| * C_max * (ε * c_min⁻¹)
          = (|α| * C_max / (|α| * C_max + 1)) * (1 / 2) := by
            dsimp only [ε]; field_simp [hc_min_pos.ne', hpos.ne']
        _ ≤ 1 * (1 / 2) := by gcongr; rw [div_le_one hpos]; linarith
        _ = 1 / 2 := one_mul _
    have hK_eq : |α| * C_max * ((2 / R + ε⁻¹) * c_min⁻¹) = K := by
      dsimp only [K]; ring
    have h1 := mul_le_mul_of_nonneg_left hsobolev (by positivity : 0 ≤ |α| * C_max)
    have h2 : |α| * C_max * ((2 / R + ε⁻¹) * (∫ r in (R / 2)..R, w r ^ 2) +
        ε * (∫ r in (R / 2)..R, deriv w r ^ 2)) ≤
        |α| * C_max * ((2 / R + ε⁻¹) * (c_min⁻¹ * ∫ r in (0 : ℝ)..R, w r ^ 2 * wt r) +
          ε * (c_min⁻¹ * ∫ r in (0 : ℝ)..R, deriv w r ^ 2 * wt r)) := by
      have hR_pos : 0 ≤ 2 / R + ε⁻¹ := by positivity
      gcongr
    have hdw_nn : 0 ≤ ∫ r in (0 : ℝ)..R, deriv w r ^ 2 * wt r :=
      intervalIntegral.integral_nonneg hR.le fun r hr ↦
        mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hr.1 _) (Real.exp_pos _).le)
    calc |α| * C_max * w R ^ 2
        ≤ |α| * C_max * ((2 / R + ε⁻¹) * (c_min⁻¹ * ∫ r in (0 : ℝ)..R, w r ^ 2 * wt r) +
            ε * (c_min⁻¹ * ∫ r in (0 : ℝ)..R, deriv w r ^ 2 * wt r)) := h1.trans h2
      _ = (|α| * C_max * (ε * c_min⁻¹)) * (∫ r in (0 : ℝ)..R, deriv w r ^ 2 * wt r) +
          (|α| * C_max * ((2 / R + ε⁻¹) * c_min⁻¹)) * (∫ r in (0 : ℝ)..R, w r ^ 2 * wt r) := by
            ring
      _ ≤ (1 / 2 : ℝ) * (∫ r in (0 : ℝ)..R, deriv w r ^ 2 * wt r) +
          K * (∫ r in (0 : ℝ)..R, w r ^ 2 * wt r) := by rw [hK_eq]; gcongr
  have hneg_bd : -(α * C_max * w R ^ 2) ≤ |α| * C_max * w R ^ 2 := by
    calc -(α * C_max * w R ^ 2) ≤ |-(α * C_max * w R ^ 2)| := le_abs_self _
      _ = |α| * C_max * w R ^ 2 := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos hC_max_pos, abs_of_nonneg (sq_nonneg (w R))]
  have hdw_nn : 0 ≤ ∫ r in (0 : ℝ)..R, deriv w r ^ 2 * wt r :=
    intervalIntegral.integral_nonneg hR.le fun r hr ↦
      mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hr.1 _) (Real.exp_pos _).le)
  have hprod_pos : 0 < C_max * w R * (deriv w R + α * w R) := by
    have hident : C_max * w R * (deriv w R + α * w R) =
        R ^ (m - 1) * Real.exp (h R) * deriv w R * w R + α * C_max * w R ^ 2 := by
      dsimp only [C_max, wt]; ring
    have hener' : R ^ (m - 1) * Real.exp (h R) * deriv w R * w R =
        (∫ r in (0 : ℝ)..R, ((deriv w r) ^ 2 +
          (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 * (w r) ^ 2) * wt r) -
        lam * ∫ r in (0 : ℝ)..R, w r ^ 2 * wt r := by
      have h1 : ∀ r, ((deriv w r) ^ 2 +
          (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 * (w r) ^ 2) * wt r =
          ((deriv w r) ^ 2 +
            (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 * (w r) ^ 2) *
            r ^ (m - 1) * Real.exp (h r) := fun r ↦ by dsimp only [wt]; ring
      have h2 : ∀ r, w r ^ 2 * wt r = w r ^ 2 * r ^ (m - 1) * Real.exp (h r) := fun r ↦ by
        dsimp only [wt]; ring
      simp_rw [h1, h2]; linarith
    have hlam_ge : 1 ≤ -lam - K := by linarith
    calc (0 : ℝ) < 1 * ∫ r in (0 : ℝ)..R, w r ^ 2 * wt r := by simpa using hIw2_pos
      _ ≤ (1 / 2 : ℝ) * (∫ r in (0 : ℝ)..R, deriv w r ^ 2 * wt r) +
          (-lam - K) * ∫ r in (0 : ℝ)..R, w r ^ 2 * wt r := by
        have h1 : 1 * ∫ r in (0 : ℝ)..R, w r ^ 2 * wt r ≤
            (-lam - K) * ∫ r in (0 : ℝ)..R, w r ^ 2 * wt r := by gcongr
        linarith
      _ ≤ C_max * w R * (deriv w R + α * w R) := by rw [hident, hener']; linarith
  exact pos_of_mul_pos_right hprod_pos (mul_pos hC_max_pos (hw_pos R ⟨hR, le_rfl⟩)).le

end NonpositiveAndNegative

/-! ### High-Frequency Oscillation on Compact Subintervals -/

section Oscillation

/-- **High-frequency Sturm–Picone oscillation on `[a, b] ⊆ (0, R]`.** For any `1 ≤ m`, `ℓ : ℕ`,
`0 < R`, `h ∈ C¹([0, R])`, and `0 < a < b ≤ R`, there exists `lam₀ : ℝ` such that every solution
`v` of `ODE.IsWeightedRadialSol m ℓ h lam R v` with `lam ≥ lam₀` has a zero in `(a, b)`. -/
theorem exists_zero_isWeightedRadialSol_of_gg (m ℓ : ℕ) {h : ℝ → ℝ} {R a b : ℝ}
    (hm : 1 ≤ m) (hh : ContDiffOn ℝ 1 h (Icc 0 R))
    (ha : 0 < a) (hab : a < b) (hb : b ≤ R) :
    ∃ lam₀ : ℝ, ∀ lam ≥ lam₀, ∀ v : ℝ → ℝ,
      IsWeightedRadialSol m ℓ h lam R v → ∃ r ∈ Ioo a b, v r = 0 := by
  let wt : ℝ → ℝ := fun r ↦ r ^ (m - 1) * Real.exp (h r)
  have hsub : Icc a b ⊆ Icc 0 R := Icc_subset_Icc ha.le hb
  have hwt_cont : ContinuousOn wt (Icc a b) :=
    (continuous_pow (m - 1)).continuousOn.mul
      (Real.continuous_exp.comp_continuousOn (hh.continuousOn.mono hsub))
  have hmid : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  obtain ⟨r_min, hr_min, hr_min_le⟩ := isCompact_Icc.exists_isMinOn ⟨_, hmid⟩ hwt_cont
  obtain ⟨r_max, hr_max, hr_max_le⟩ := isCompact_Icc.exists_isMaxOn ⟨_, hmid⟩ hwt_cont
  set p_min : ℝ := wt r_min
  set p_max : ℝ := wt r_max
  have hp_min_pos : 0 < p_min := mul_pos (pow_pos (ha.trans_le hr_min.1) _) (Real.exp_pos _)
  have hp_max_pos : 0 < p_max := mul_pos (pow_pos (ha.trans_le hr_max.1) _) (Real.exp_pos _)
  let k : ℝ := Real.pi / (b - a)
  have hk_pos : 0 < k := div_pos Real.pi_pos (sub_pos.2 hab)
  let M_cent : ℝ := |(ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2)| / a ^ 2
  refine ⟨M_cent + (p_max / p_min) * k ^ 2 + 1, fun lam hlam v hv ↦ ?_⟩
  let u : ℝ → ℝ := fun r ↦ Real.sin (k * (r - a))
  let u₁ : ℝ → ℝ := fun r ↦ p_max * k * Real.cos (k * (r - a))
  have hu : IsSturmLiouvilleSolOn (fun _ ↦ p_max) (fun _ ↦ p_max * k ^ 2) u u₁ (Icc a b) := by
    rw [isSturmLiouvilleSolOn_iff]
    intro r _
    have hlin : HasDerivAt (fun s : ℝ ↦ k * (s - a)) k r := by
      simpa only [sub_zero, mul_one] using ((hasDerivAt_id' r).sub_const a).const_mul k
    refine ⟨hp_max_pos, ?_, ?_⟩
    · refine ((Real.hasDerivAt_sin (k * (r - a))).scomp r hlin).hasDerivWithinAt.congr_deriv ?_
      dsimp only [u₁]; rw [smul_eq_mul]; field_simp [hp_max_pos.ne']
    · refine (((Real.hasDerivAt_cos (k * (r - a))).scomp r hlin).const_mul
        (p_max * k)).hasDerivWithinAt.congr_deriv ?_
      dsimp only [u]; ring
  have hpot_cont : ContinuousOn (fun r : ℝ ↦
      (lam - (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2) * wt r) (Icc a b) :=
    ((continuousOn_const.sub (continuousOn_const.div (continuous_pow 2).continuousOn
      fun r (hr : r ∈ Icc a b) ↦ pow_ne_zero 2 (ha.trans_le hr.1).ne')).mul hwt_cont)
  have hq_le : ∀ r ∈ Icc a b, p_max * k ^ 2 <
      (lam - (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2) * wt r := fun r hr ↦ by
    have hcent_le : (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 ≤ M_cent := by
      have ha2 : a ^ 2 ≤ r ^ 2 := by nlinarith [hr.1]
      calc (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2
          ≤ |(ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2)| / r ^ 2 :=
            div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _)
        _ ≤ M_cent := div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos ha) ha2
    have hlam_sub : (p_max / p_min) * k ^ 2 + 1 ≤
        lam - (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 := by linarith
    have hp_le : p_min ≤ wt r := hr_min_le hr
    have hc_nn : 0 ≤ (p_max / p_min) * k ^ 2 + 1 := by positivity
    have hdiff_nn : 0 ≤ lam - (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2 := hc_nn.trans hlam_sub
    calc p_max * k ^ 2 < p_max * k ^ 2 + p_min := by linarith
      _ = ((p_max / p_min) * k ^ 2 + 1) * p_min := by field_simp [hp_min_pos.ne']
      _ ≤ (lam - (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2) * wt r := by gcongr
  have hua : u a = 0 := by simp [u]
  have hub : u b = 0 := by
    dsimp only [u, k]; rw [div_mul_cancel₀ _ (sub_pos.2 hab).ne', Real.sin_pi]
  have hu_mid : u ((a + b) / 2) ≠ 0 := by
    have heq : k * ((a + b) / 2 - a) = Real.pi / 2 := by
      dsimp only [k]; field_simp [(sub_pos.2 hab).ne']; ring
    dsimp only [u]; rw [heq, Real.sin_pi_div_two]; exact one_ne_zero
  have hv_sl : IsSturmLiouvilleSolOn wt
      (fun r ↦ (lam - (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) - 2) / r ^ 2) * wt r) v
      (fun r ↦ wt r * deriv v r) (Icc a b) := by
    have hv0 := hv.isSturmLiouvilleSolOn_Icc hm hh ha hab.le hb
    simpa only [wt, mul_assoc] using hv0
  exact exists_mem_Ioo_eq_zero_of_lt_q hab continuousOn_const continuousOn_const hwt_cont hpot_cont
    (fun r hr ↦ hr_max_le hr) (fun r hr ↦ (hq_le r hr).le) hu hv_sl hua hub
    ⟨(a + b) / 2, hmid, hq_le _ hmid, hu_mid⟩

/-- Specialization of `ODE.exists_zero_isWeightedRadialSol_of_gg` to `ODE.weightedRadialShoot`:
for `lam ≫ 0`, `w_λ` vanishes in any prescribed `(a, b) ⊆ (0, R]`. -/
theorem exists_zero_weightedRadialShoot_of_gg (m ℓ : ℕ) {h : ℝ → ℝ} {R a b : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R))
    (ha : 0 < a) (hab : a < b) (hb : b ≤ R) :
    ∃ lam₀ : ℝ, ∀ lam ≥ lam₀,
      ∃ r ∈ Ioo a b, weightedRadialShoot m ℓ hm hR hh lam r = 0 := by
  obtain ⟨lam₀, hlam₀⟩ := exists_zero_isWeightedRadialSol_of_gg m ℓ hm hh ha hab hb
  exact ⟨lam₀, fun lam hlam ↦
    hlam₀ lam hlam _ (isWeightedRadialSol_weightedRadialShoot m ℓ hm hR hh lam)⟩

end Oscillation

/-! ### Sturm Comparison, Interlacing, and Boundary-Ratio Monotonicity -/

section ComparisonAndMonotonicity

/-- **Sturm positivity comparison** for `ODE.weightedRadialShoot`: if `lam₁ ≤ lam₂` and
`w_{lam₂} > 0` on `(0, b]` (`b ≤ R`), then `w_{lam₁} > 0` on `(0, b]`. -/
theorem weightedRadialShoot_pos_of_le (m ℓ : ℕ) {h : ℝ → ℝ} {R b : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) {lam₁ lam₂ : ℝ}
    (hlam : lam₁ ≤ lam₂) (hb : b ≤ R)
    (hw₂ : ∀ r ∈ Ioc 0 b, 0 < weightedRadialShoot m ℓ hm hR hh lam₂ r) :
    ∀ r ∈ Ioc 0 b, 0 < weightedRadialShoot m ℓ hm hR hh lam₁ r := by
  by_contra hnot
  push Not at hnot
  obtain ⟨r₀, hr₀, hr₀_le⟩ := hnot
  have hb_pos : 0 < b := lt_of_lt_of_le hr₀.1 hr₀.2
  have hw₁_sol := isWeightedRadialSol_weightedRadialShoot m ℓ hm hR hh lam₁
  obtain ⟨z, hz, hz_ioo, hw₁z, hdw₁z⟩ := exists_first_zero_weightedRadialShoot m ℓ hm hR hh lam₁
    ⟨r₀, ⟨hr₀.1, hr₀.2.trans hb⟩, hr₀_le⟩
  have hz_le_b : z ≤ b := by
    by_contra hlt
    rcases lt_or_eq_of_le hr₀.2 with hr₀_lt | rfl
    · exact (hz_ioo r₀ ⟨hr₀.1, hr₀_lt.trans (not_le.1 hlt)⟩).not_ge hr₀_le
    · exact (hz_ioo r₀ ⟨hr₀.1, not_le.1 hlt⟩).not_ge hr₀_le
  have hwr := weightedRadialShoot_wronskian_integral m ℓ hm hR hh lam₁ lam₂ hz.1.le hz.2
  rw [hw₁z, zero_mul, sub_zero] at hwr
  have hlhs_neg : z ^ (m - 1) * Real.exp (h z) *
      (deriv (weightedRadialShoot m ℓ hm hR hh lam₁) z *
        weightedRadialShoot m ℓ hm hR hh lam₂ z) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (pow_pos hz.1 _) (Real.exp_pos _))
      (mul_neg_of_neg_of_pos hdw₁z (hw₂ z ⟨hz.1, hz_le_b⟩))
  have hrhs_nn : 0 ≤ (lam₂ - lam₁) * ∫ r in (0 : ℝ)..z, r ^ (m - 1) * Real.exp (h r) *
      weightedRadialShoot m ℓ hm hR hh lam₁ r * weightedRadialShoot m ℓ hm hR hh lam₂ r := by
    refine mul_nonneg (sub_nonneg.2 hlam) (intervalIntegral.integral_nonneg hz.1.le fun r hr ↦ ?_)
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · rcases eq_or_ne ℓ 0 with rfl | hℓ
      · have hw0_1 : 0 ≤ weightedRadialShoot m 0 hm hR hh lam₁ 0 := by simp
        have hw0_2 : 0 ≤ weightedRadialShoot m 0 hm hR hh lam₂ 0 := by simp
        exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg le_rfl _) (Real.exp_pos _).le) hw0_1)
          hw0_2
      · have hℓ1 : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ
        rw [weightedRadialShoot_zero_of_pos m hℓ1 hm hR hh lam₁, mul_zero, zero_mul]
    · have hw₁_nn : 0 ≤ weightedRadialShoot m ℓ hm hR hh lam₁ r := by
        rcases lt_or_eq_of_le hr.2 with hr_lt | rfl
        · exact (hz_ioo r ⟨hr0, hr_lt⟩).le
        · rw [hw₁z]
      exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr0.le _) (Real.exp_pos _).le) hw₁_nn)
        (hw₂ r ⟨hr0, hr.2.trans hz_le_b⟩).le
  linarith

/-- **Zero interlacing** for `ODE.weightedRadialShoot`: if `lam₁ < lam₂`, `w_{lam₁} > 0` on
`(0, b)`, and `w_{lam₁}(b) = 0` (`b ∈ (0, R]`), then `w_{lam₂}` has a zero in `(0, b)`. -/
theorem exists_zero_weightedRadialShoot_between (m ℓ : ℕ) {h : ℝ → ℝ} {R b : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) {lam₁ lam₂ : ℝ}
    (hlam : lam₁ < lam₂) (hb : b ∈ Ioc 0 R)
    (hw₁_pos : ∀ r ∈ Ioo 0 b, 0 < weightedRadialShoot m ℓ hm hR hh lam₁ r)
    (hw₁b : weightedRadialShoot m ℓ hm hR hh lam₁ b = 0) :
    ∃ z ∈ Ioo 0 b, weightedRadialShoot m ℓ hm hR hh lam₂ z = 0 := by
  by_contra hno
  push Not at hno
  set w₁ := weightedRadialShoot m ℓ hm hR hh lam₁
  set w₂ := weightedRadialShoot m ℓ hm hR hh lam₂
  have hw₂_sol := isWeightedRadialSol_weightedRadialShoot m ℓ hm hR hh lam₂
  obtain ⟨δ, hδ, _, hw₂_δ⟩ := exists_pos_near_zero_weightedRadialShoot m ℓ hm hR hh lam₂
  have hw₂_pos_ioo : ∀ r ∈ Ioo 0 b, 0 < w₂ r := by
    intro r hr
    by_contra hle
    have hlt : w₂ r < 0 := lt_of_le_of_ne (not_lt.1 hle) (hno r hr)
    let m₀ : ℝ := min (δ / 2) (r / 2)
    have hm₀_mem : m₀ ∈ Ioo 0 b :=
      ⟨lt_min (half_pos hδ.1) (half_pos hr.1),
        (min_le_right _ _).trans_lt ((half_lt_self hr.1).trans hr.2)⟩
    have hm₀_pos : 0 < w₂ m₀ :=
      hw₂_δ m₀ ⟨hm₀_mem.1, (min_le_left _ _).trans (half_lt_self hδ.1).le⟩
    have hm₀_r : m₀ ≤ r := (min_le_right _ _).trans (half_lt_self hr.1).le
    have hivt : (0 : ℝ) ∈ Set.Icc (w₂ r) (w₂ m₀) := ⟨hlt.le, hm₀_pos.le⟩
    obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc' hm₀_r
      (hw₂_sol.continuousOn.mono (Icc_subset_Icc hm₀_mem.1.le (hr.2.le.trans hb.2))) hivt
    exact hno z ⟨hm₀_mem.1.trans_le hz_mem.1, hz_mem.2.trans_lt hr.2⟩ hz_eq
  have hw₂b_nn : 0 ≤ w₂ b := by
    have hneBot : (𝓝[Ioo 0 b] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
      rw [closure_Ioo hb.1.ne]; exact right_mem_Icc.2 hb.1.le
    exact ge_of_tendsto ((hw₂_sol.continuousOn b (Ioc_subset_Icc_self hb)).mono_left
      (nhdsWithin_mono b (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hb.2))))
      (eventually_nhdsWithin_of_forall fun r hr ↦ (hw₂_pos_ioo r hr).le)
  have hdw₁b : deriv w₁ b < 0 := deriv_neg_of_pos_of_eq_zero m ℓ hm hR hh lam₁ hb hw₁_pos hw₁b
  have hwr := weightedRadialShoot_wronskian_integral m ℓ hm hR hh lam₁ lam₂ hb.1.le hb.2
  dsimp only [w₁] at hw₁b
  rw [hw₁b, zero_mul, sub_zero] at hwr
  have hlhs_le : b ^ (m - 1) * Real.exp (h b) * (deriv w₁ b * w₂ b) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pow_nonneg hb.1.le _) (Real.exp_pos _).le)
      (mul_nonpos_of_nonpos_of_nonneg hdw₁b.le hw₂b_nn)
  let g : ℝ → ℝ := fun r ↦ r ^ (m - 1) * Real.exp (h r) * w₁ r * w₂ r
  have hg_cont : ContinuousOn g (Icc 0 b) :=
    (((continuous_pow (m - 1)).continuousOn.mul (Real.continuous_exp.comp_continuousOn
      (hh.continuousOn.mono (Icc_subset_Icc_right hb.2)))).mul
      ((isWeightedRadialSol_weightedRadialShoot m ℓ hm hR hh lam₁).continuousOn.mono
        (Icc_subset_Icc_right hb.2))).mul (hw₂_sol.continuousOn.mono (Icc_subset_Icc_right hb.2))
  have hg_nn : ∀ r ∈ Icc 0 b, 0 ≤ g r := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · rcases eq_or_ne ℓ 0 with rfl | hℓ
      · simp only [g, w₁, w₂, weightedRadialShoot_zero_of_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg le_rfl _) (Real.exp_pos _).le)
          zero_le_one) zero_le_one
      · have hℓ1 : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ
        simp [g, w₁, weightedRadialShoot_zero_of_pos m hℓ1 hm hR hh lam₁]
    · have hw₁_nn : 0 ≤ w₁ r := by
        rcases lt_or_eq_of_le hr.2 with hrb | rfl
        · exact (hw₁_pos r ⟨hr0, hrb⟩).le
        · dsimp only [w₁]; rw [hw₁b]
      have hw₂_nn : 0 ≤ w₂ r := by
        rcases lt_or_eq_of_le hr.2 with hrb | rfl
        · exact (hw₂_pos_ioo r ⟨hr0, hrb⟩).le
        · exact hw₂b_nn
      exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr0.le _) (Real.exp_pos _).le) hw₁_nn)
        hw₂_nn
  have hint_pos : 0 < ∫ r in (0 : ℝ)..b, g r := by
    refine lt_of_le_of_ne (intervalIntegral.integral_nonneg hb.1.le hg_nn) fun h0 ↦ ?_
    have hz := eq_zero_of_integral_nonneg_continuousOn hb.1 hg_cont hg_nn h0.symm
      (b / 2) ⟨(half_pos hb.1).le, (half_lt_self hb.1).le⟩
    have hmid : b / 2 ∈ Ioo 0 b := ⟨half_pos hb.1, half_lt_self hb.1⟩
    have hpos : 0 < g (b / 2) :=
      mul_pos (mul_pos (mul_pos (pow_pos hmid.1 _) (Real.exp_pos _)) (hw₁_pos _ hmid))
        (hw₂_pos_ioo _ hmid)
    linarith
  have hrhs_pos : 0 < (lam₂ - lam₁) * ∫ r in (0 : ℝ)..b, g r :=
    mul_pos (sub_pos.2 hlam) hint_pos
  change _ = (lam₂ - lam₁) * ∫ r in (0 : ℝ)..b, g r at hwr
  linarith

/-- **Strict antitone monotonicity of the boundary ratio** `lam ↦ w_λ'(b) / w_λ(b)` whenever both
`w_{lam₁}` and `w_{lam₂}` (`lam₁ < lam₂`) are positive on `(0, b]` (`b ∈ (0, R]`). -/
theorem weightedRadialShoot_ratio_strictAntiOn_of_pos (m ℓ : ℕ) {h : ℝ → ℝ} {R b : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (hb : b ∈ Ioc 0 R)
    {lam₁ lam₂ : ℝ} (hlam : lam₁ < lam₂)
    (hw₁ : ∀ r ∈ Ioc 0 b, 0 < weightedRadialShoot m ℓ hm hR hh lam₁ r)
    (hw₂ : ∀ r ∈ Ioc 0 b, 0 < weightedRadialShoot m ℓ hm hR hh lam₂ r) :
    deriv (weightedRadialShoot m ℓ hm hR hh lam₂) b / weightedRadialShoot m ℓ hm hR hh lam₂ b <
      deriv (weightedRadialShoot m ℓ hm hR hh lam₁) b /
        weightedRadialShoot m ℓ hm hR hh lam₁ b := by
  set w₁ := weightedRadialShoot m ℓ hm hR hh lam₁
  set w₂ := weightedRadialShoot m ℓ hm hR hh lam₂
  have hwr := weightedRadialShoot_wronskian_integral m ℓ hm hR hh lam₁ lam₂ hb.1.le hb.2
  let g : ℝ → ℝ := fun r ↦ r ^ (m - 1) * Real.exp (h r) * w₁ r * w₂ r
  have hg_cont : ContinuousOn g (Icc 0 b) :=
    (((continuous_pow (m - 1)).continuousOn.mul (Real.continuous_exp.comp_continuousOn
      (hh.continuousOn.mono (Icc_subset_Icc_right hb.2)))).mul
      ((isWeightedRadialSol_weightedRadialShoot m ℓ hm hR hh lam₁).continuousOn.mono
        (Icc_subset_Icc_right hb.2))).mul
      ((isWeightedRadialSol_weightedRadialShoot m ℓ hm hR hh lam₂).continuousOn.mono
        (Icc_subset_Icc_right hb.2))
  have hg_nn : ∀ r ∈ Icc 0 b, 0 ≤ g r := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · rcases eq_or_ne ℓ 0 with rfl | hℓ
      · simp only [g, w₁, w₂, weightedRadialShoot_zero_of_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg le_rfl _) (Real.exp_pos _).le)
          zero_le_one) zero_le_one
      · simp [g, w₁, weightedRadialShoot_zero_of_pos m (Nat.pos_of_ne_zero hℓ) hm hR hh lam₁]
    · exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr0.le _) (Real.exp_pos _).le)
        (hw₁ r ⟨hr0, hr.2⟩).le) (hw₂ r ⟨hr0, hr.2⟩).le
  have hint_pos : 0 < ∫ r in (0 : ℝ)..b, g r := by
    refine lt_of_le_of_ne (intervalIntegral.integral_nonneg hb.1.le hg_nn) fun h0 ↦ ?_
    have hz := eq_zero_of_integral_nonneg_continuousOn hb.1 hg_cont hg_nn h0.symm b
      ⟨hb.1.le, le_rfl⟩
    have hpos : 0 < g b := mul_pos (mul_pos (mul_pos (pow_pos hb.1 _) (Real.exp_pos _))
      (hw₁ b ⟨hb.1, le_rfl⟩)) (hw₂ b ⟨hb.1, le_rfl⟩)
    linarith
  have hlhs_pos : 0 < b ^ (m - 1) * Real.exp (h b) * (deriv w₁ b * w₂ b - w₁ b * deriv w₂ b) := by
    change _ = (lam₂ - lam₁) * ∫ r in (0 : ℝ)..b, g r at hwr
    rw [hwr]; exact mul_pos (sub_pos.2 hlam) hint_pos
  have hdiff_pos : 0 < deriv w₁ b * w₂ b - w₁ b * deriv w₂ b :=
    pos_of_mul_pos_right hlhs_pos (mul_pos (pow_pos hb.1 _) (Real.exp_pos _)).le
  have hw₁b := hw₁ b ⟨hb.1, le_rfl⟩
  have hw₂b := hw₂ b ⟨hb.1, le_rfl⟩
  rw [sub_pos] at hdiff_pos
  rw [div_lt_div_iff₀ hw₂b hw₁b]
  linarith

end ComparisonAndMonotonicity

/-! ### First Dirichlet Eigenvalue and Positivity Interval `(-∞, λ_D)` -/

section FirstDirichletEigenvalue

private def weightedRadialPosSet (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) : Set ℝ :=
  {lam : ℝ | ∀ r ∈ Ioc 0 R, 0 < weightedRadialShoot m ℓ hm hR hh lam r}

private lemma weightedRadialPosSet_nonempty (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) :
    (weightedRadialPosSet m ℓ hm hR hh).Nonempty :=
  ⟨0, (weightedRadialShoot_pos_of_nonpos m ℓ hm hR hh le_rfl).2⟩

private lemma weightedRadialPosSet_bddAbove (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) :
    BddAbove (weightedRadialPosSet m ℓ hm hR hh) := by
  obtain ⟨lam₀, hlam₀⟩ := exists_zero_weightedRadialShoot_of_gg m ℓ hm hR hh
    (by positivity : 0 < R / 3) (by linarith) (by linarith : 2 * R / 3 ≤ R)
  refine ⟨lam₀, fun lam hlam ↦ ?_⟩
  by_contra hlt
  obtain ⟨r, hr, hzr⟩ := hlam₀ lam (not_le.1 hlt).le
  exact (hlam r ⟨(by linarith : 0 < R / 3).trans hr.1, hr.2.le.trans (by linarith)⟩).ne' hzr

private lemma isOpen_weightedRadialPosSet (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) :
    IsOpen (weightedRadialPosSet m ℓ hm hR hh) := by
  rw [Metric.isOpen_iff]
  intro lam₀ hlam₀
  set y := weightedRadialShootFactor m ℓ hm hR hh
  have hy_pos : ∀ r ∈ Icc 0 R, 0 < y lam₀ r := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · dsimp only [y]; simp
    · have hwr := hlam₀ r ⟨hr0, hr.2⟩
      dsimp only [y]
      rw [weightedRadialShoot_apply] at hwr
      exact pos_of_mul_pos_right hwr (pow_pos hr0 ℓ).le
  obtain ⟨r₀, hr₀, hr₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 hR.le⟩
    (contDiffOn_one_weightedRadialShootFactor m ℓ hm hR hh lam₀).continuousOn
  set η : ℝ := y lam₀ r₀
  have hη_pos : 0 < η := hy_pos r₀ hr₀
  let K : Set (ℝ × ℝ) := Icc (lam₀ - 1) (lam₀ + 1) ×ˢ Icc 0 R
  have huc : UniformContinuousOn (fun p : ℝ × ℝ ↦ y p.1 p.2) K :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (continuous_weightedRadialShootFactor_uncurry m ℓ hm hR hh).continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc (η / 2) (half_pos hη_pos)
  refine ⟨min 1 δ, lt_min zero_lt_one hδ_pos, fun lam hlam r hr ↦ ?_⟩
  have hlam_mem : lam ∈ Icc (lam₀ - 1) (lam₀ + 1) := by
    have hlt := lt_of_lt_of_le hlam (min_le_left 1 δ)
    rw [Real.dist_eq, abs_lt] at hlt
    exact ⟨by linarith, by linarith⟩
  have hr_icc : r ∈ Icc 0 R := Ioc_subset_Icc_self hr
  have hdist : dist (lam, r) (lam₀, r) < δ := by
    have hlt := lt_of_lt_of_le hlam (min_le_right 1 δ)
    simpa [Prod.dist_eq, Real.dist_eq] using hlt
  have hy_diff := hδ (lam, r) ⟨hlam_mem, hr_icc⟩ (lam₀, r) ⟨⟨by linarith, by linarith⟩, hr_icc⟩
    hdist
  rw [Real.dist_eq, abs_lt] at hy_diff
  dsimp only at hy_diff
  have hη_le : η ≤ y lam₀ r := hr₀_min hr_icc
  have hy_lam : 0 < y lam r := by linarith
  dsimp only [y] at hy_lam
  rw [weightedRadialShoot_apply]
  exact mul_pos (pow_pos hr.1 ℓ) hy_lam

private lemma weightedRadialPosSet_downward (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) {lam₁ lam₂ : ℝ}
    (hlam : lam₁ ≤ lam₂) (h₂ : lam₂ ∈ weightedRadialPosSet m ℓ hm hR hh) :
    lam₁ ∈ weightedRadialPosSet m ℓ hm hR hh :=
  weightedRadialShoot_pos_of_le m ℓ hm hR hh hlam le_rfl h₂

/-- **First Dirichlet eigenvalue** `λ_D(m, ℓ, h, R)` of the singular weighted radial operator on
`(0, R]`, defined as the supremum of spectral parameters for which the canonical regular shooting
solution `w_λ` remains strictly positive on `(0, R]`. -/
noncomputable def weightedRadialDirichletFirstEig (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) : ℝ :=
  sSup (weightedRadialPosSet m ℓ hm hR hh)

/-- Strict positivity `0 < λ_D` of the first Dirichlet eigenvalue. -/
theorem weightedRadialDirichletFirstEig_pos (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) :
    0 < weightedRadialDirichletFirstEig m ℓ hm hR hh := by
  have h0 : (0 : ℝ) ∈ weightedRadialPosSet m ℓ hm hR hh :=
    (weightedRadialShoot_pos_of_nonpos m ℓ hm hR hh le_rfl).2
  obtain ⟨ε, hε_pos, hε⟩ := Metric.isOpen_iff.1 (isOpen_weightedRadialPosSet m ℓ hm hR hh) 0 h0
  have hmem : ε / 2 ∈ weightedRadialPosSet m ℓ hm hR hh := hε (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε_pos)]
    exact half_lt_self hε_pos)
  exact (half_pos hε_pos).trans_le
    (le_csSup (weightedRadialPosSet_bddAbove m ℓ hm hR hh) hmem)

/-- Strict positivity of `y_λ` on `[0, R]` and `w_λ` on `(0, R]` for every `lam < λ_D`. -/
theorem weightedRadialShoot_pos_of_lt_dirichlet (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) {lam : ℝ}
    (hlam : lam < weightedRadialDirichletFirstEig m ℓ hm hR hh) :
    (∀ r ∈ Icc 0 R, 0 < weightedRadialShootFactor m ℓ hm hR hh lam r) ∧
    (∀ r ∈ Ioc 0 R, 0 < weightedRadialShoot m ℓ hm hR hh lam r) := by
  obtain ⟨lam', hlam', hlt⟩ := exists_lt_of_lt_csSup
    (weightedRadialPosSet_nonempty m ℓ hm hR hh) hlam
  have hw_pos := weightedRadialPosSet_downward m ℓ hm hR hh hlt.le hlam'
  refine ⟨fun r hr ↦ ?_, hw_pos⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · simp
  · have hwr := hw_pos r ⟨hr0, hr.2⟩
    rw [weightedRadialShoot_apply] at hwr
    exact pos_of_mul_pos_right hwr (pow_pos hr0 ℓ).le

/-- At the first Dirichlet eigenvalue `λ_D`, `w_{λ_D} > 0` on `(0, R)`, `w_{λ_D}(R) = 0`, and
`deriv w_{λ_D} R < 0`. -/
theorem weightedRadialShoot_dirichlet_eq_zero (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) :
    let lamD := weightedRadialDirichletFirstEig m ℓ hm hR hh
    (∀ r ∈ Ioo 0 R, 0 < weightedRadialShoot m ℓ hm hR hh lamD r) ∧
    weightedRadialShoot m ℓ hm hR hh lamD R = 0 ∧
    deriv (weightedRadialShoot m ℓ hm hR hh lamD) R < 0 := by
  set lamD := weightedRadialDirichletFirstEig m ℓ hm hR hh
  have hw_nn : ∀ r ∈ Ioc 0 R, 0 ≤ weightedRadialShoot m ℓ hm hR hh lamD r := by
    intro r hr
    have hcont : Continuous (fun lam ↦ weightedRadialShoot m ℓ hm hR hh lam r) :=
      (continuous_weightedRadialShoot_uncurry m ℓ hm hR hh).comp
        (continuous_id.prodMk continuous_const)
    have htend : Tendsto (fun lam ↦ weightedRadialShoot m ℓ hm hR hh lam r) (𝓝[<] lamD)
        (𝓝 (weightedRadialShoot m ℓ hm hR hh lamD r)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun lam hlam ↦
      ((weightedRadialShoot_pos_of_lt_dirichlet m ℓ hm hR hh hlam).2 r hr).le)
  have hw_ioo := weightedRadialShoot_pos_of_Ioc_nonneg m ℓ hm hR hh lamD le_rfl hw_nn
  have hwR_eq : weightedRadialShoot m ℓ hm hR hh lamD R = 0 := by
    refine le_antisymm ?_ (hw_nn R ⟨hR, le_rfl⟩)
    by_contra hpos
    have hmem : lamD ∈ weightedRadialPosSet m ℓ hm hR hh := fun r hr ↦ by
      rcases lt_or_eq_of_le hr.2 with hr_lt | rfl
      · exact hw_ioo r ⟨hr.1, hr_lt⟩
      · exact not_le.1 hpos
    obtain ⟨ε, hε_pos, hε⟩ :=
      Metric.isOpen_iff.1 (isOpen_weightedRadialPosSet m ℓ hm hR hh) lamD hmem
    have hmem2 : lamD + ε / 2 ∈ weightedRadialPosSet m ℓ hm hR hh := hε (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε_pos)]
      exact half_lt_self hε_pos)
    have hle : lamD + ε / 2 ≤ lamD :=
      le_csSup (weightedRadialPosSet_bddAbove m ℓ hm hR hh) hmem2
    linarith
  exact ⟨hw_ioo, hwR_eq,
    deriv_neg_of_pos_of_eq_zero m ℓ hm hR hh lamD ⟨hR, le_rfl⟩ hw_ioo hwR_eq⟩

/-- **Strict antitone monotonicity of the Robin boundary ratio** `lam ↦ w_λ'(R) / w_λ(R)` on
`Iio λ_D`. -/
theorem weightedRadialShoot_ratio_strictAntiOn_Iio_dirichlet (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) :
    StrictAntiOn (fun lam ↦ deriv (weightedRadialShoot m ℓ hm hR hh lam) R /
        weightedRadialShoot m ℓ hm hR hh lam R)
      (Iio (weightedRadialDirichletFirstEig m ℓ hm hR hh)) :=
  fun _ h₁ _ h₂ hlt ↦ weightedRadialShoot_ratio_strictAntiOn_of_pos m ℓ hm hR hh ⟨hR, le_rfl⟩ hlt
    (weightedRadialShoot_pos_of_lt_dirichlet m ℓ hm hR hh h₁).2
    (weightedRadialShoot_pos_of_lt_dirichlet m ℓ hm hR hh h₂).2

/-- Continuity of `lam ↦ w_λ'(R) / w_λ(R)` on `Iio λ_D`. -/
theorem continuousOn_weightedRadialShoot_ratio_Iio_dirichlet (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) :
    ContinuousOn (fun lam ↦ deriv (weightedRadialShoot m ℓ hm hR hh lam) R /
        weightedRadialShoot m ℓ hm hR hh lam R)
      (Iio (weightedRadialDirichletFirstEig m ℓ hm hR hh)) :=
  (continuous_deriv_weightedRadialShoot_right m ℓ hm hR hh).continuousOn.div
    (((continuous_weightedRadialShoot_uncurry m ℓ hm hR hh).comp
      (continuous_id.prodMk continuous_const)).continuousOn)
    fun _ hlam ↦ ((weightedRadialShoot_pos_of_lt_dirichlet m ℓ hm hR hh hlam).2 R
      ⟨hR, le_rfl⟩).ne'

/-- Left-hand blow-up `w_λ'(R) / w_λ(R) → -∞` as `lam → λ_D⁻`. -/
theorem tendsto_weightedRadialShoot_ratio_dirichlet_nhdsLT (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) :
    Tendsto (fun lam ↦ deriv (weightedRadialShoot m ℓ hm hR hh lam) R /
        weightedRadialShoot m ℓ hm hR hh lam R)
      (𝓝[<] (weightedRadialDirichletFirstEig m ℓ hm hR hh)) atBot := by
  set lamD := weightedRadialDirichletFirstEig m ℓ hm hR hh
  obtain ⟨_, hwD, hdwD⟩ := weightedRadialShoot_dirichlet_eq_zero m ℓ hm hR hh
  have hdw_lim : Tendsto (fun lam ↦ -deriv (weightedRadialShoot m ℓ hm hR hh lam) R) (𝓝[<] lamD)
      (𝓝 (-deriv (weightedRadialShoot m ℓ hm hR hh lamD) R)) :=
    ((continuous_deriv_weightedRadialShoot_right m ℓ hm hR hh).neg.continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  have hw_contR : Continuous (fun lam ↦ weightedRadialShoot m ℓ hm hR hh lam R) :=
    (continuous_weightedRadialShoot_uncurry m ℓ hm hR hh).comp
      (continuous_id.prodMk continuous_const)
  have hw_tend0 : Tendsto (fun lam ↦ weightedRadialShoot m ℓ hm hR hh lam R) (𝓝[<] lamD) (𝓝 0) := by
    have h1 : Tendsto (fun lam ↦ weightedRadialShoot m ℓ hm hR hh lam R) (𝓝[<] lamD)
        (𝓝 (weightedRadialShoot m ℓ hm hR hh lamD R)) :=
      (hw_contR.continuousAt (x := lamD)).tendsto.mono_left nhdsWithin_le_nhds
    rwa [hwD] at h1
  have hw_lim : Tendsto (fun lam ↦ weightedRadialShoot m ℓ hm hR hh lam R) (𝓝[<] lamD) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hw_tend0,
      eventually_nhdsWithin_of_forall fun lam hlam ↦
        (weightedRadialShoot_pos_of_lt_dirichlet m ℓ hm hR hh hlam).2 R ⟨hR, le_rfl⟩⟩
  have hinv_top : Tendsto (fun lam ↦ (weightedRadialShoot m ℓ hm hR hh lam R)⁻¹)
      (𝓝[<] lamD) atTop :=
    tendsto_inv_nhdsGT_zero.comp hw_lim
  have hprod_top : Tendsto (fun lam ↦ -deriv (weightedRadialShoot m ℓ hm hR hh lam) R *
      (weightedRadialShoot m ℓ hm hR hh lam R)⁻¹) (𝓝[<] lamD) atTop :=
    hdw_lim.pos_mul_atTop (by linarith) hinv_top
  refine tendsto_neg_atTop_iff.1 (hprod_top.congr fun lam ↦ ?_)
  rw [← div_eq_mul_inv, neg_div]

end FirstDirichletEigenvalue

end ODE

end
