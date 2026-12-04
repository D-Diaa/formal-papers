module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Mixed-Partial Symmetry, Continuous Partials, and 1D `C¹` ODE Flows

Real-analysis calculus tools on `ℝ × ℝ` used in the `C²` Hartman–Wintner proof of Hilbert's
non-immersion theorem:

- `TauCeti.hasDerivAt_partial_snd_of_partial_fst`: mixed-partial symmetry `∂₂(∂₁W) = ∂₁(∂₂W)`
  when `W` has continuous partials and `∂₁(∂₂W)` is continuous.
- `TauCeti.hasFDerivAt_of_continuous_partials` and `TauCeti.contDiffOn_one_of_continuous_partials`:
  existence and continuity of the Fréchet derivative from continuous coordinate partial derivatives.
- `TauCeti.exists_c1_ode_flow_one_dim`: local `C¹` dependence on initial conditions for 1D
  non-autonomous ODEs `du/dy = f (u, y)` with continuous `f` and `∂₁f`, together with the exact
  variational derivative `∂φ/∂u = exp (∫_{y₀}^y ∂₁f(φ(u, t), t) dt)`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff NNReal Topology

noncomputable section

namespace TauCeti

/-! ### 1. Mixed-partial symmetry and `C¹` from continuous partials -/

/-- If `W` has continuous partials `W₁, W₂` on an open rectangle `Ioo u₁ u₂ ×ˢ Ioo y₁ y₂` and
`u ↦ W₂ (u, y)` has continuous derivative `H (u, y)`, then `y ↦ W₁ (u, y)` has derivative
`H (u, y)` everywhere on the open rectangle. -/
theorem hasDerivAt_partial_snd_of_partial_fst {W W₁ W₂ H : ℝ × ℝ → ℝ}
    {u₁ u₂ y₁ y₂ : ℝ}
    (hW₂_cont : ContinuousOn W₂ (Ioo u₁ u₂ ×ˢ Ioo y₁ y₂))
    (hH_cont : ContinuousOn H (Ioo u₁ u₂ ×ˢ Ioo y₁ y₂))
    (hW₁ : ∀ p ∈ Ioo u₁ u₂ ×ˢ Ioo y₁ y₂, HasDerivAt (fun u ↦ W (u, p.2)) (W₁ p) p.1)
    (hW₂ : ∀ p ∈ Ioo u₁ u₂ ×ˢ Ioo y₁ y₂, HasDerivAt (fun y ↦ W (p.1, y)) (W₂ p) p.2)
    (hH : ∀ p ∈ Ioo u₁ u₂ ×ˢ Ioo y₁ y₂, HasDerivAt (fun u ↦ W₂ (u, p.2)) (H p) p.1)
    {u₀ y₀ : ℝ} (hu₀ : u₀ ∈ Ioo u₁ u₂) (hy₀ : y₀ ∈ Ioo y₁ y₂) :
    HasDerivAt (fun y ↦ W₁ (u₀, y)) (H (u₀, y₀)) y₀ := by
  have hftc : ∀ y ∈ Ioo y₁ y₂,
      W₁ (u₀, y) - W₁ (u₀, y₀) = ∫ t in y₀..y, H (u₀, t) := fun y hy ↦ by
    have hsub_y : uIcc y₀ y ⊆ Ioo y₁ y₂ := by
      intro t ht
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [hy₀.1, hy.1], by linarith [hy₀.2, hy.2]⟩
    have hdiff : ∀ u ∈ Ioo u₁ u₂,
        (W (u, y) - W (u, y₀)) - (W (u₀, y) - W (u₀, y₀)) =
          ∫ r in u₀..u, ∫ t in y₀..y, H (r, t) := fun u hu ↦ by
      have hsub_u : uIcc u₀ u ⊆ Ioo u₁ u₂ := by
        intro r hr
        rw [Set.mem_uIcc] at hr
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact ⟨by linarith [hu₀.1, hu.1], by linarith [hu₀.2, hu.2]⟩
      have h1 : W (u, y) - W (u, y₀) = ∫ t in y₀..y, W₂ (u, t) := by
        symm
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        · intro t ht; exact hW₂ (u, t) ⟨hu, hsub_y ht⟩
        · exact (hW₂_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun t ht ↦ ⟨hu, hsub_y ht⟩)).intervalIntegrable
      have h2 : W (u₀, y) - W (u₀, y₀) = ∫ t in y₀..y, W₂ (u₀, t) := by
        symm
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        · intro t ht; exact hW₂ (u₀, t) ⟨hu₀, hsub_y ht⟩
        · exact (hW₂_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun t ht ↦ ⟨hu₀, hsub_y ht⟩)).intervalIntegrable
      have hint_u : IntervalIntegrable (fun t ↦ W₂ (u, t)) volume y₀ y :=
        (hW₂_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t ht ↦ ⟨hu, hsub_y ht⟩)).intervalIntegrable
      have hint_u₀ : IntervalIntegrable (fun t ↦ W₂ (u₀, t)) volume y₀ y :=
        (hW₂_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t ht ↦ ⟨hu₀, hsub_y ht⟩)).intervalIntegrable
      rw [h1, h2, ← intervalIntegral.integral_sub hint_u hint_u₀]
      have hinner : ∀ t ∈ uIcc y₀ y,
          W₂ (u, t) - W₂ (u₀, t) = ∫ r in u₀..u, H (r, t) := fun t ht ↦ by
        symm
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        · intro r hr; exact hH (r, t) ⟨hsub_u hr, hsub_y ht⟩
        · exact (hH_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun r hr ↦ ⟨hsub_u hr, hsub_y ht⟩)).intervalIntegrable
      rw [intervalIntegral.integral_congr fun t ht ↦ hinner t ht]
      have hswap_le : ∀ {a₁ b₁ c₁ d₁ : ℝ}, a₁ ≤ b₁ → c₁ ≤ d₁ →
          Icc a₁ b₁ ⊆ Ioo u₁ u₂ → Icc c₁ d₁ ⊆ Ioo y₁ y₂ →
          (∫ t in c₁..d₁, ∫ r in a₁..b₁, H (r, t)) =
            ∫ r in a₁..b₁, ∫ t in c₁..d₁, H (r, t) :=
        fun {a₁ b₁ c₁ d₁} hab hcd hs1 hs2 ↦ by
          simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
          have hint : Integrable (fun p : ℝ × ℝ ↦ H (p.2, p.1))
              ((volume.restrict (Ioc c₁ d₁)).prod (volume.restrict (Ioc a₁ b₁))) := by
            rw [Measure.prod_restrict]
            have hH_swap : ContinuousOn (fun p : ℝ × ℝ ↦ H (p.2, p.1))
                (Icc c₁ d₁ ×ˢ Icc a₁ b₁) :=
              hH_cont.comp continuous_swap.continuousOn fun p hp ↦ ⟨hs1 hp.2, hs2 hp.1⟩
            exact (hH_swap.integrableOn_compact
              (isCompact_Icc.prod isCompact_Icc)).mono_set
              (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
          exact MeasureTheory.integral_integral_swap (f := fun t r ↦ H (r, t)) hint
      rcases le_total u₀ u with hau | hua <;> rcases le_total y₀ y with hcy | hyc
      · exact hswap_le hau hcy (by rwa [uIcc_of_le hau] at hsub_u)
          (by rwa [uIcc_of_le hcy] at hsub_y)
      · rw [intervalIntegral.integral_symm y y₀]
        simp_rw [intervalIntegral.integral_symm y y₀, intervalIntegral.integral_neg]
        exact congrArg Neg.neg (hswap_le hau hyc (by rwa [uIcc_of_le hau] at hsub_u)
          (by rwa [uIcc_of_ge hyc] at hsub_y))
      · rw [intervalIntegral.integral_symm u u₀]
        simp_rw [intervalIntegral.integral_symm u u₀, intervalIntegral.integral_neg]
        exact congrArg Neg.neg (hswap_le hua hcy (by rwa [uIcc_of_ge hua] at hsub_u)
          (by rwa [uIcc_of_le hcy] at hsub_y))
      · rw [intervalIntegral.integral_symm u u₀, intervalIntegral.integral_symm y y₀]
        simp_rw [intervalIntegral.integral_symm u u₀, intervalIntegral.integral_symm y y₀,
          intervalIntegral.integral_neg, neg_neg]
        exact hswap_le hua hyc (by rwa [uIcc_of_ge hua] at hsub_u)
          (by rwa [uIcc_of_ge hyc] at hsub_y)
    have hL : HasDerivAt (fun u ↦ (W (u, y) - W (u, y₀)) - (W (u₀, y) - W (u₀, y₀)))
        (W₁ (u₀, y) - W₁ (u₀, y₀)) u₀ :=
      ((hW₁ (u₀, y) ⟨hu₀, hy⟩).sub (hW₁ (u₀, y₀) ⟨hu₀, hy₀⟩)).sub_const _
    have hG_cont : ContinuousOn (fun r ↦ ∫ t in y₀..y, H (r, t)) (Ioo u₁ u₂) := by
      intro r hr
      refine ContinuousWithinAt.mono ?_ (subset_univ _)
      have hK : IsCompact (Icc ((u₁ + r) / 2) ((r + u₂) / 2) ×ˢ uIcc y₀ y) :=
        isCompact_Icc.prod isCompact_uIcc
      have huc := hK.uniformContinuousOn_of_continuous
        (hH_cont.mono fun p hp ↦ ⟨⟨by linarith [hr.1, hp.1.1], by linarith [hr.2, hp.1.2]⟩,
          hsub_y hp.2⟩)
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let D : ℝ := |y - y₀| + 1
      have hD : 0 < D := by positivity
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ, hδ, hdst⟩ := huc (ε / D) (div_pos hε hD)
      let δ' : ℝ := min δ (min ((r - u₁) / 2) ((u₂ - r) / 2))
      have hδ' : 0 < δ' := lt_min hδ (lt_min (by linarith [hr.1]) (by linarith [hr.2]))
      refine ⟨δ', hδ', fun r' _ hrr' ↦ ?_⟩
      rw [Real.dist_eq] at hrr' ⊢
      have hr'_mem : r' ∈ Icc ((u₁ + r) / 2) ((r + u₂) / 2) := by
        have h1 : |r' - r| < (r - u₁) / 2 :=
          hrr'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have h2 : |r' - r| < (u₂ - r) / 2 :=
          hrr'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        rw [abs_lt] at h1 h2
        exact ⟨by linarith, by linarith⟩
      have hr_mem : r ∈ Icc ((u₁ + r) / 2) ((r + u₂) / 2) :=
        ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hr'_in : r' ∈ Ioo u₁ u₂ :=
        ⟨by linarith [hr.1, hr'_mem.1], by linarith [hr.2, hr'_mem.2]⟩
      have hi1 : IntervalIntegrable (fun t ↦ H (r', t)) volume y₀ y :=
        (hH_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t ht ↦ ⟨hr'_in, hsub_y ht⟩)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun t ↦ H (r, t)) volume y₀ y :=
        (hH_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t ht ↦ ⟨hr, hsub_y ht⟩)).intervalIntegrable
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / D)
        (f := fun t ↦ H (r', t) - H (r, t)) (a := y₀) (b := y) fun t ht ↦ by
        have ht' := uIoc_subset_uIcc ht
        have hd : dist (r', t) (r, t) < δ := by
          rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
          exact hrr'.trans_le (min_le_left _ _)
        have h1 := hdst (r', t) ⟨hr'_mem, ht'⟩ (r, t) ⟨hr_mem, ht'⟩ hd
        rw [dist_eq_norm] at h1
        exact h1.le
      rw [Real.norm_eq_abs] at hbd
      calc |∫ t in y₀..y, (H (r', t) - H (r, t))|
          ≤ (ε / D) * |y - y₀| := hbd
        _ < (ε / D) * D := by
            apply mul_lt_mul_of_pos_left (by dsimp only [D]; linarith) (div_pos hε hD)
        _ = ε := div_mul_cancel₀ ε hD.ne'
    have hR : HasDerivAt (fun u ↦ ∫ r in u₀..u, ∫ t in y₀..y, H (r, t))
        (∫ t in y₀..y, H (u₀, t)) u₀ := by
      apply intervalIntegral.integral_hasDerivAt_right
      · exact (hG_cont.mono (by simp [hu₀])).intervalIntegrable
      · exact hG_cont.stronglyMeasurableAtFilter isOpen_Ioo u₀ hu₀
      · exact hG_cont.continuousAt (isOpen_Ioo.mem_nhds hu₀)
    have hev : (fun u ↦ (W (u, y) - W (u, y₀)) - (W (u₀, y) - W (u₀, y₀))) =ᶠ[𝓝 u₀]
        fun u ↦ ∫ r in u₀..u, ∫ t in y₀..y, H (r, t) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu₀) hdiff
    exact (hL.congr_of_eventuallyEq hev.symm).unique hR
  have hH_y : ContinuousOn (fun t ↦ H (u₀, t)) (Ioo y₁ y₂) :=
    hH_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hu₀, ht⟩
  have hderiv :
      HasDerivAt (fun y ↦ W₁ (u₀, y₀) + ∫ t in y₀..y, H (u₀, t)) (H (u₀, y₀)) y₀ := by
    simpa using (intervalIntegral.integral_hasDerivAt_right
      (by simp)
      (hH_y.stronglyMeasurableAtFilter isOpen_Ioo y₀ hy₀)
      (hH_y.continuousAt (isOpen_Ioo.mem_nhds hy₀))).const_add (W₁ (u₀, y₀))
  refine hderiv.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy₀) ?_)
  intro y hy
  linarith [hftc y hy]

/-- If `g : ℝ × ℝ → ℝ` has continuous partial derivatives `g₁, g₂` on an open set `U`, then `g`
has Fréchet derivative `g₁ p • fst + g₂ p • snd` at every `p ∈ U`. -/
theorem hasFDerivAt_of_continuous_partials {g g₁ g₂ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hg₁_cont : ContinuousOn g₁ U) (hg₂_cont : ContinuousOn g₂ U)
    (hg₁ : ∀ p ∈ U, HasDerivAt (fun x ↦ g (x, p.2)) (g₁ p) p.1)
    (hg₂ : ∀ p ∈ U, HasDerivAt (fun y ↦ g (p.1, y)) (g₂ p) p.2)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    HasFDerivAt g
      (g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hU p hp
  have hg₁_at : ContinuousAt g₁ p := hg₁_cont.continuousAt (hU.mem_nhds hp)
  have hg₂_at : ContinuousAt g₂ p := hg₂_cont.continuousAt (hU.mem_nhds hp)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hg₁_at (c / 2) (half_pos hc)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hg₂_at (c / 2) (half_pos hc)
  let δ : ℝ := min δ₀ (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh₁ : |h.1| < δ := (norm_fst_le h).trans_lt hh
  have hh₂ : |h.2| < δ := (norm_snd_le h).trans_lt hh
  have hmem_x : ∀ t ∈ uIcc p.1 (p.1 + h.1),
      (t, p.2 + h.2) ∈ U ∧ dist (t, p.2 + h.2) p < δ₁ := by
    intro t ht
    have hdt : |t - p.1| ≤ |h.1| := by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [abs_le] <;> constructor <;>
        linarith [neg_abs_le h.1, le_abs_self h.1]
    have hdp : dist (t, p.2 + h.2) p < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
      exact max_lt (hdt.trans_lt hh₁) hh₂
    exact ⟨hball (hdp.trans_le (min_le_left _ _)),
      hdp.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hmem_y : ∀ s ∈ uIcc p.2 (p.2 + h.2), (p.1, s) ∈ U ∧ dist (p.1, s) p < δ₂ := by
    intro s hs
    have hds : |s - p.2| ≤ |h.2| := by
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [abs_le] <;> constructor <;>
        linarith [neg_abs_le h.2, le_abs_self h.2]
    have hdp : dist (p.1, s) p < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
      exact hds.trans_lt hh₂
    exact ⟨hball (hdp.trans_le (min_le_left _ _)),
      hdp.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hest1 :
      |g (p.1 + h.1, p.2 + h.2) - g (p.1, p.2 + h.2) - g₁ p * h.1| ≤ (c / 2) * |h.1| := by
    have hconv : Convex ℝ (uIcc p.1 (p.1 + h.1)) := convex_uIcc _ _
    have hd : ∀ t ∈ uIcc p.1 (p.1 + h.1),
        HasDerivWithinAt (fun x ↦ g (x, p.2 + h.2) - g₁ p * x) (g₁ (t, p.2 + h.2) - g₁ p)
          (uIcc p.1 (p.1 + h.1)) t := fun t ht ↦
      ((hg₁ (t, p.2 + h.2) (hmem_x t ht).1).sub
        ((hasDerivAt_id t).const_mul (g₁ p) |>.congr_deriv (mul_one _))).hasDerivWithinAt
    have hbd : ∀ t ∈ uIcc p.1 (p.1 + h.1), ‖g₁ (t, p.2 + h.2) - g₁ p‖ ≤ c / 2 := fun t ht ↦ by
      rw [Real.norm_eq_abs, ← Real.dist_eq]; exact (h1 (hmem_x t ht).2).le
    have hm := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
      left_mem_uIcc right_mem_uIcc
    simp only [Real.norm_eq_abs, add_sub_cancel_left] at hm
    convert hm using 1
    congr 1; ring
  have hest2 : |g (p.1, p.2 + h.2) - g p - g₂ p * h.2| ≤ (c / 2) * |h.2| := by
    have hconv : Convex ℝ (uIcc p.2 (p.2 + h.2)) := convex_uIcc _ _
    have hd : ∀ s ∈ uIcc p.2 (p.2 + h.2),
        HasDerivWithinAt (fun y ↦ g (p.1, y) - g₂ p * y) (g₂ (p.1, s) - g₂ p)
          (uIcc p.2 (p.2 + h.2)) s := fun s hs ↦
      ((hg₂ (p.1, s) (hmem_y s hs).1).sub
        ((hasDerivAt_id s).const_mul (g₂ p) |>.congr_deriv (mul_one _))).hasDerivWithinAt
    have hbd : ∀ s ∈ uIcc p.2 (p.2 + h.2), ‖g₂ (p.1, s) - g₂ p‖ ≤ c / 2 := fun s hs ↦ by
      rw [Real.norm_eq_abs, ← Real.dist_eq]; exact (h2 (hmem_y s hs).2).le
    have hm := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
      left_mem_uIcc right_mem_uIcc
    simp only [Real.norm_eq_abs, add_sub_cancel_left] at hm
    convert hm using 1
    congr 1; ring
  have hcomb : g (p + h) - g p -
      ((g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) h) =
      (g (p.1 + h.1, p.2 + h.2) - g (p.1, p.2 + h.2) - g₁ p * h.1) +
        (g (p.1, p.2 + h.2) - g p - g₂ p * h.2) := by
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      add_apply, smul_apply, smul_eq_mul]
    change g (p.1 + h.1, p.2 + h.2) - g p - (g₁ p * h.1 + g₂ p * h.2) = _
    ring
  rw [Real.norm_eq_abs, hcomb]
  calc |((g (p.1 + h.1, p.2 + h.2) - g (p.1, p.2 + h.2) - g₁ p * h.1) +
          (g (p.1, p.2 + h.2) - g p - g₂ p * h.2))|
      ≤ |g (p.1 + h.1, p.2 + h.2) - g (p.1, p.2 + h.2) - g₁ p * h.1| +
          |g (p.1, p.2 + h.2) - g p - g₂ p * h.2| := abs_add_le _ _
    _ ≤ (c / 2) * |h.1| + (c / 2) * |h.2| := add_le_add hest1 hest2
    _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖h‖ := by
        gcongr
        · exact norm_fst_le h
        · exact norm_snd_le h
    _ = c * ‖h‖ := by ring

/-- If `g : ℝ × ℝ → ℝ` has continuous partial derivatives `g₁, g₂` on an open set `U`, then `g`
is `C¹` on `U`. -/
theorem contDiffOn_one_of_continuous_partials {g g₁ g₂ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hg₁_cont : ContinuousOn g₁ U) (hg₂_cont : ContinuousOn g₂ U)
    (hg₁ : ∀ p ∈ U, HasDerivAt (fun x ↦ g (x, p.2)) (g₁ p) p.1)
    (hg₂ : ∀ p ∈ U, HasDerivAt (fun y ↦ g (p.1, y)) (g₂ p) p.2) :
    ContDiffOn ℝ 1 g U := by
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl,
    contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
  refine ⟨fun p hp ↦ (hasFDerivAt_of_continuous_partials hU hg₁_cont hg₂_cont hg₁ hg₂ hp
    ).differentiableAt.differentiableWithinAt, fun h0 ↦ by simp at h0, ?_⟩
  rw [Nat.cast_zero, contDiffOn_zero]
  have hcont : ContinuousOn (fun p ↦ g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
      g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) U :=
    (hg₁_cont.smul continuousOn_const).add (hg₂_cont.smul continuousOn_const)
  refine hcont.congr fun p hp ↦ ?_
  rw [(hasFDerivAt_of_continuous_partials hU hg₁_cont hg₂_cont hg₁ hg₂ hp
    ).hasFDerivWithinAt.fderivWithin (hU.uniqueDiffWithinAt hp)]

/-! ### 2. Local `C¹` flow for 1D non-autonomous ODEs -/

/-- A continuous curve `γ : ℝ → ℝ` on `[0, T]` with `γ 0 = u` whose derivative is bounded by `L`
whenever `|γ t - u| ≤ B`, where `L * T < B`, stays inside `|γ t - u| ≤ B` on `[0, T]`. -/
private lemma stay_in_strip_of_deriv_bound {γ γ' : ℝ → ℝ} {u T B L : ℝ}
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hLT : L * T < B)
    (h0 : γ 0 = u) (hcont : ContinuousOn γ (Icc 0 T))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (γ' t) (Icc 0 T) t)
    (hbd : ∀ t ∈ Icc 0 T, |γ t - u| ≤ B → ‖γ' t‖ ≤ L) :
    ∀ t ∈ Icc 0 T, |γ t - u| ≤ B := by
  intro y hy
  by_contra hgt
  push Not at hgt
  have hB_pos : 0 < B := lt_of_le_of_lt (mul_nonneg hL hT) hLT
  let S : Set ℝ := {t ∈ Icc 0 y | B ≤ |γ t - u|}
  have hS_ne : S.Nonempty := ⟨y, ⟨hy.1, le_rfl⟩, hgt.le⟩
  have hS_cpct : IsCompact S := by
    have hc1 : ContinuousOn (fun t ↦ |γ t - u|) (Icc 0 y) :=
      ((hcont.mono (Icc_subset_Icc le_rfl hy.2)).sub continuousOn_const).abs
    exact isCompact_Icc.of_isClosed_subset
      (hc1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) fun _ h ↦ h.1
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := hS_cpct.exists_isMinOn hS_ne continuousOn_id
  have ht₀_in : Icc 0 t₀ ⊆ Icc 0 T := Icc_subset_Icc le_rfl (ht₀_mem.1.2.trans hy.2)
  have hbd_seg : ∀ t ∈ Icc 0 t₀, ‖γ' t‖ ≤ L := fun t ht ↦ by
    apply hbd t (ht₀_in ht)
    by_cases heq : t = t₀
    · by_contra hgt2
      push Not at hgt2
      have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 (fun h ↦ by
        subst h
        have ht₀_b : B ≤ |γ 0 - u| := ht₀_mem.2
        rw [h0, sub_self, abs_zero] at ht₀_b
        linarith)
      have hcont_at : ContinuousWithinAt (fun s ↦ |γ s - u|) (Icc 0 t₀) t₀ :=
        (((hcont.mono ht₀_in).sub continuousOn_const).abs) t₀ ⟨ht₀_mem.1.1, le_rfl⟩
      have hlt_ev : ∀ᶠ s in 𝓝[Icc 0 t₀] t₀, B < |γ s - u| :=
        hcont_at.eventually (Ioi_mem_nhds (heq ▸ hgt2))
      rw [eventually_nhdsWithin_iff] at hlt_ev
      obtain ⟨η, hη, hη_sub⟩ := Metric.eventually_nhds_iff.mp hlt_ev
      let s₀ : ℝ := max 0 (t₀ - η / 2)
      have hs₀_lt : s₀ < t₀ := max_lt ht₀_pos (by linarith)
      have hs₀_mem : s₀ ∈ Icc 0 t₀ := ⟨le_max_left _ _, hs₀_lt.le⟩
      have hs₀_dist : dist s₀ t₀ < η := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₀_lt)]
        linarith [le_max_right 0 (t₀ - η / 2)]
      have hs₀_S : s₀ ∈ S :=
        ⟨⟨hs₀_mem.1, hs₀_mem.2.trans ht₀_mem.1.2⟩, (hη_sub hs₀_dist hs₀_mem).le⟩
      exact not_le_of_gt hs₀_lt (ht₀_min hs₀_S)
    · by_contra hgt2
      push Not at hgt2
      have ht_S : t ∈ S := ⟨⟨ht.1, ht.2.trans ht₀_mem.1.2⟩, hgt2.le⟩
      exact heq (le_antisymm ht.2 (ht₀_min ht_S))
  have hmvt := (convex_Icc 0 t₀).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hderiv t (ht₀_in ht)).mono ht₀_in) hbd_seg
    ⟨ht₀_mem.1.1, le_rfl⟩ ⟨le_rfl, ht₀_mem.1.1⟩
  rw [h0, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm u, zero_sub, abs_neg,
    abs_of_nonneg ht₀_mem.1.1] at hmvt
  have hle_strict : |γ t₀ - u| ≤ L * T :=
    hmvt.trans (mul_le_mul_of_nonneg_left (ht₀_mem.1.2.trans hy.2) hL)
  linarith [ht₀_mem.2]

/-- Local `C¹` flow for a 1D non-autonomous ODE `du/dy = f (u, y)` whose right-hand side `f` is
continuous and has a continuous partial derivative `f₁` with respect to `u` on an open rectangle
around `(u₀, y₀)`. -/
theorem exists_c1_ode_flow_one_dim {f f₁ : ℝ × ℝ → ℝ} {u₀ y₀ δ : ℝ} (hδ : 0 < δ)
    (hf_cont : ContinuousOn f (Icc (u₀ - δ) (u₀ + δ) ×ˢ Icc (y₀ - δ) (y₀ + δ)))
    (hf₁_cont : ContinuousOn f₁ (Icc (u₀ - δ) (u₀ + δ) ×ˢ Icc (y₀ - δ) (y₀ + δ)))
    (hf₁ : ∀ u ∈ Ioo (u₀ - δ) (u₀ + δ), ∀ y ∈ Icc (y₀ - δ) (y₀ + δ),
      HasDerivAt (fun s ↦ f (s, y)) (f₁ (u, y)) u) :
    ∃ (r ε : ℝ), 0 < r ∧ 0 < ε ∧ r < δ / 2 ∧ ε < δ ∧
      ∃ φ : ℝ × ℝ → ℝ,
        ContDiffOn ℝ 1 φ (Ioo (u₀ - r) (u₀ + r) ×ˢ Ioo (y₀ - ε) (y₀ + ε)) ∧
        (∀ u ∈ Ioo (u₀ - r) (u₀ + r), φ (u, y₀) = u) ∧
        (∀ u ∈ Ioo (u₀ - r) (u₀ + r), ∀ y ∈ Ioo (y₀ - ε) (y₀ + ε),
          φ (u, y) ∈ Ioo (u₀ - δ) (u₀ + δ) ∧
          HasDerivAt (fun t ↦ φ (u, t)) (f (φ (u, y), y)) y ∧
          HasDerivAt (fun s ↦ φ (s, y))
            (Real.exp (∫ t in y₀..y, f₁ (φ (u, t), t))) u) := by
  let a : ℝ := δ / 2
  have ha_pos : 0 < a := half_pos hδ
  let Kbox : Set (ℝ × ℝ) := Icc (u₀ - a) (u₀ + a) ×ˢ Icc (y₀ - δ) (y₀ + δ)
  have hKbox_sub : Kbox ⊆ Icc (u₀ - δ) (u₀ + δ) ×ˢ Icc (y₀ - δ) (y₀ + δ) :=
    Set.prod_mono (Icc_subset_Icc (by dsimp only [a]; linarith) (by dsimp only [a]; linarith))
      Subset.rfl
  have hKbox_cpct : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
  have hKbox_ne : Kbox.Nonempty :=
    ⟨(u₀, y₀), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨pM, -, hpM⟩ := hKbox_cpct.exists_isMaxOn hKbox_ne (hf_cont.mono hKbox_sub).norm
  obtain ⟨pK, -, hpK⟩ := hKbox_cpct.exists_isMaxOn hKbox_ne (hf₁_cont.mono hKbox_sub).norm
  let L_real : ℝ := ‖f pM‖ + 1
  let K_real : ℝ := ‖f₁ pK‖ + 1
  have hL_pos : 0 < L_real := by positivity
  have hK_pos : 0 < K_real := by positivity
  let r : ℝ := a / 2
  have hr_pos : 0 < r := half_pos ha_pos
  let ε : ℝ := min (δ / 2) ((a - r) / (2 * L_real))
  have hε_pos : 0 < ε :=
    lt_min (half_pos hδ) (div_pos (by dsimp only [r]; linarith) (by positivity))
  have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hr_lt : r < δ / 2 := by dsimp only [r, a]; linarith
  have hcb_eq : closedBall u₀ a = Icc (u₀ - a) (u₀ + a) := Real.closedBall_eq_Icc
  have hcb_r_eq : closedBall u₀ r = Icc (u₀ - r) (u₀ + r) := Real.closedBall_eq_Icc
  let a_nn : ℝ≥0 := ⟨a, ha_pos.le⟩
  let r_nn : ℝ≥0 := ⟨r, hr_pos.le⟩
  let L_nn : ℝ≥0 := ⟨L_real, hL_pos.le⟩
  let K_nn : ℝ≥0 := ⟨K_real, hK_pos.le⟩
  have hPL : IsPicardLindelof (fun t u ↦ f (u, t))
      (tmin := y₀ - ε) (tmax := y₀ + ε) ⟨y₀, by constructor <;> linarith⟩
      u₀ a_nn r_nn L_nn K_nn := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      have ht' : t ∈ Icc (y₀ - δ) (y₀ + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      change LipschitzOnWith K_nn (fun u ↦ f (u, t)) (closedBall u₀ a)
      rw [hcb_eq]
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      rw [Real.dist_eq, Real.dist_eq]
      have hconv : Convex ℝ (Icc (u₀ - a) (u₀ + a)) := convex_Icc _ _
      have hderiv : ∀ s ∈ Icc (u₀ - a) (u₀ + a),
          HasDerivWithinAt (fun z ↦ f (z, t)) (f₁ (s, t)) (Icc (u₀ - a) (u₀ + a)) s :=
        fun s hs ↦ (hf₁ s ⟨by dsimp only [a] at hs; linarith [hs.1],
          by dsimp only [a] at hs; linarith [hs.2]⟩ t ht').hasDerivWithinAt
      have hbd : ∀ s ∈ Icc (u₀ - a) (u₀ + a), ‖f₁ (s, t)‖ ≤ (K_nn : ℝ) := fun s hs ↦ by
        change ‖f₁ (s, t)‖ ≤ K_real
        exact (hpK ⟨hs, ht'⟩).trans (le_add_of_nonneg_right zero_le_one)
      simpa only [Real.norm_eq_abs] using
        hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd hy hx
    · intro x hx
      change x ∈ closedBall u₀ a at hx
      rw [hcb_eq] at hx
      exact (hf_cont.mono hKbox_sub).comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨hx, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    · intro t ht x hx
      change x ∈ closedBall u₀ a at hx
      rw [hcb_eq] at hx
      change ‖f (x, t)‖ ≤ L_real
      exact (hpM ⟨hx, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩).trans
        (le_add_of_nonneg_right zero_le_one)
    · change L_real * max (y₀ + ε - y₀) (y₀ - (y₀ - ε)) ≤ a - r
      simp only [add_sub_cancel_left, sub_sub_cancel, max_self]
      have hle : ε ≤ (a - r) / (2 * L_real) := min_le_right _ _
      have h1 : L_real * ε ≤ L_real * ((a - r) / (2 * L_real)) :=
        mul_le_mul_of_nonneg_left hle hL_pos.le
      have h2 : L_real * ((a - r) / (2 * L_real)) = (a - r) / 2 := by
        field_simp [hL_pos.ne']
      have har : 0 ≤ a - r := by dsimp only [r]; linarith
      linarith
  obtain ⟨φ, hφ_ode_raw, hφ_cont_raw⟩ :=
    hPL.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hφ_ode : ∀ x ∈ closedBall u₀ r, φ (x, y₀) = x ∧
      ∀ t ∈ Icc (y₀ - ε) (y₀ + ε),
        HasDerivWithinAt (fun s ↦ φ (x, s)) (f (φ (x, t), t)) (Icc (y₀ - ε) (y₀ + ε)) t :=
    hφ_ode_raw
  have hφ_cont : ContinuousOn φ (closedBall u₀ r ×ˢ Icc (y₀ - ε) (y₀ + ε)) := hφ_cont_raw
  have hstrict : L_real * ε < a - r := by
    have hle : ε ≤ (a - r) / (2 * L_real) := min_le_right _ _
    have h1 : L_real * ε ≤ (a - r) / 2 := by
      calc L_real * ε ≤ L_real * ((a - r) / (2 * L_real)) :=
            mul_le_mul_of_nonneg_left hle hL_pos.le
        _ = (a - r) / 2 := by field_simp [hL_pos.ne']
    linarith [show 0 < a - r by dsimp only [r]; linarith]
  have hφ_mem : ∀ u ∈ closedBall u₀ r, ∀ y ∈ Icc (y₀ - ε) (y₀ + ε),
      φ (u, y) ∈ Icc (u₀ - a) (u₀ + a) := fun u hu y hy ↦ by
    have hu_abs : |u - u₀| ≤ r := by simpa [Real.dist_eq] using hu
    have h0 : φ (u, y₀) = u := (hφ_ode u hu).1
    have hd := (hφ_ode u hu).2
    have hcont_y : ContinuousOn (fun t ↦ φ (u, t)) (Icc (y₀ - ε) (y₀ + ε)) :=
      hφ_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hu, ht⟩
    have hstay : |φ (u, y) - u| ≤ a - r := by
      rcases le_total y₀ y with hle | hge
      · have hres := stay_in_strip_of_deriv_bound (γ := fun s ↦ φ (u, y₀ + s))
          (γ' := fun s ↦ f (φ (u, y₀ + s), y₀ + s)) (u := u) (T := ε) (B := a - r) (L := L_real)
          hε_pos.le hL_pos.le hstrict (by simpa using h0)
          (hcont_y.comp (continuous_const.add continuous_id).continuousOn
            fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          (fun s hs ↦ by
            have h1 := (hd (y₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).comp s
              ((hasDerivWithinAt_id s (Icc 0 ε)).const_add y₀)
              (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
            simpa [Function.comp_def] using h1)
          (fun s hs hst ↦ by
            rw [abs_le] at hu_abs hst
            exact (hpM ⟨⟨by linarith, by linarith⟩,
              ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩).trans
              (le_add_of_nonneg_right zero_le_one))
          (y - y₀) ⟨by linarith, by linarith [hy.2]⟩
        simpa [add_sub_cancel] using hres
      · have hres := stay_in_strip_of_deriv_bound (γ := fun s ↦ φ (u, y₀ - s))
          (γ' := fun s ↦ -f (φ (u, y₀ - s), y₀ - s)) (u := u) (T := ε) (B := a - r) (L := L_real)
          hε_pos.le hL_pos.le hstrict (by simpa using h0)
          (hcont_y.comp (continuous_const.sub continuous_id).continuousOn
            fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
          (fun s hs ↦ by
            have h1 := (hd (y₀ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s
              ((hasDerivWithinAt_const s (Icc 0 ε) y₀).sub (hasDerivWithinAt_id s (Icc 0 ε)))
              (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
            simpa [Function.comp_def, mul_neg, mul_one] using h1)
          (fun s hs hst ↦ by
            rw [norm_neg]
            rw [abs_le] at hu_abs hst
            exact (hpM ⟨⟨by linarith, by linarith⟩,
              ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩).trans
              (le_add_of_nonneg_right zero_le_one))
          (y₀ - y) ⟨by linarith, by linarith [hy.1]⟩
        simpa [sub_sub_cancel] using hres
    rw [abs_le] at hu_abs hstay
    exact ⟨by linarith, by linarith⟩
  have hderiv_u : ∀ u ∈ Ioo (u₀ - r) (u₀ + r), ∀ y ∈ Ioo (y₀ - ε) (y₀ + ε),
      HasDerivAt (fun s ↦ φ (s, y)) (Real.exp (∫ t in y₀..y, f₁ (φ (u, t), t))) u := by
    intro u hu y hy
    have hu_cb : u ∈ closedBall u₀ r := by
      rw [hcb_r_eq]; exact ⟨hu.1.le, hu.2.le⟩
    let J : ℝ → ℝ := fun t ↦ Real.exp (∫ s in y₀..t, f₁ (φ (u, s), s))
    have hJ_cont : ContinuousOn (fun s ↦ f₁ (φ (u, s), s)) (Icc (y₀ - ε) (y₀ + ε)) :=
      (hf₁_cont.mono hKbox_sub).comp
        ((hφ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs ↦ ⟨hu_cb, hs⟩).prodMk continuousOn_id)
        fun s hs ↦ ⟨hφ_mem u hu_cb s hs, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
    have hJ_deriv : ∀ t ∈ Ioo (y₀ - ε) (y₀ + ε),
        HasDerivAt J (f₁ (φ (u, t), t) * J t) t := fun t ht ↦ by
      have h1 : HasDerivAt (fun τ ↦ ∫ s in y₀..τ, f₁ (φ (u, s), s))
          (f₁ (φ (u, t), t)) t := by
        apply intervalIntegral.integral_hasDerivAt_right
        · exact (hJ_cont.mono (uIcc_subset_Icc ⟨by linarith, by linarith⟩
            ⟨ht.1.le, ht.2.le⟩)).intervalIntegrable
        · exact (hJ_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
        · exact hJ_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
      simpa [J, mul_comm] using h1.exp
    have hJ_bd : ∃ MJ > 0, ∀ t ∈ Icc (y₀ - ε) (y₀ + ε), |J t| ≤ MJ := by
      have hJc : ContinuousOn J (Icc (y₀ - ε) (y₀ + ε)) := by
        refine Real.continuous_exp.comp_continuousOn ?_
        intro t ht
        have hI : ∀ s ∈ Icc (y₀ - ε) (y₀ + ε),
            IntervalIntegrable (fun τ ↦ f₁ (φ (u, τ), τ)) volume y₀ s := fun s hs ↦
          (hJ_cont.mono (uIcc_subset_Icc ⟨by linarith, by linarith⟩ hs)).intervalIntegrable
        rw [Metric.continuousWithinAt_iff]
        intro η hη
        refine ⟨η / K_real, div_pos hη hK_pos, fun s hs hst ↦ ?_⟩
        rw [Real.dist_eq] at hst ⊢
        rw [intervalIntegral.integral_interval_sub_left (hI s hs) (hI t ht)]
        have hsub_uIcc : uIcc t s ⊆ Icc (y₀ - ε) (y₀ + ε) := uIcc_subset_Icc ht hs
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := K_real)
          (f := fun τ ↦ f₁ (φ (u, τ), τ)) (a := t) (b := s) fun τ hτ ↦ by
            have hτ' := hsub_uIcc (uIoc_subset_uIcc hτ)
            exact (hpK ⟨hφ_mem u hu_cb τ hτ',
              ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩⟩).trans
              (le_add_of_nonneg_right zero_le_one)
        rw [Real.norm_eq_abs] at hbd
        calc |∫ τ in t..s, f₁ (φ (u, τ), τ)| ≤ K_real * |s - t| := hbd
          _ < K_real * (η / K_real) := mul_lt_mul_of_pos_left hst hK_pos
          _ = η := mul_div_cancel₀ η hK_pos.ne'
      obtain ⟨tJ, -, htJ⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨y₀, by constructor <;> linarith⟩ hJc.abs
      exact ⟨|J tJ| + 1, by positivity,
        fun t ht ↦ (htJ ht).trans (le_add_of_nonneg_right zero_le_one)⟩
    obtain ⟨MJ, hMJ_pos, hMJ⟩ := hJ_bd
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
    intro η hη
    let Cg : ℝ := (Real.exp (K_real * ε) / K_real) + 1
    have hCg_pos : 0 < Cg := by positivity
    let η₁ : ℝ := η / (2 * MJ * Cg)
    have hη₁_pos : 0 < η₁ := div_pos hη (by positivity)
    have huc_f₁ := hKbox_cpct.uniformContinuousOn_of_continuous (hf₁_cont.mono hKbox_sub)
    rw [Metric.uniformContinuousOn_iff] at huc_f₁
    obtain ⟨δ₁, hδ₁, hdst₁⟩ := huc_f₁ η₁ hη₁_pos
    have huc_φ := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (by rwa [hcb_r_eq] at hφ_cont)
    rw [Metric.uniformContinuousOn_iff] at huc_φ
    obtain ⟨δ₂, hδ₂, hdst₂⟩ := huc_φ δ₁ hδ₁
    let δh : ℝ := min δ₂ (min (u - (u₀ - r)) ((u₀ + r) - u))
    have hδh : 0 < δh := lt_min hδ₂ (lt_min (by linarith [hu.1]) (by linarith [hu.2]))
    rw [Filter.eventually_iff_exists_mem]
    refine ⟨ball (0 : ℝ) δh \ {0}, sdiff_mem_nhdsWithin_compl (ball_mem_nhds 0 hδh) _, ?_⟩
    intro h ⟨hh_ball, hh_ne⟩
    have hh_nz : h ≠ 0 := hh_ne
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hh_ball
    have huh_mem : u + h ∈ closedBall u₀ r := by
      rw [hcb_r_eq]
      have h1 : |h| < u - (u₀ - r) :=
        hh_ball.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : |h| < (u₀ + r) - u :=
        hh_ball.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      rw [abs_lt] at h1 h2
      exact ⟨by linarith, by linarith⟩
    have hφ_close : ∀ t ∈ Icc (y₀ - ε) (y₀ + ε),
        |φ (u + h, t) - φ (u, t)| < δ₁ := fun t ht ↦ by
      have hd : dist (u + h, t) (u, t) < δ₂ := by
        rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _),
          add_sub_cancel_left]
        exact hh_ball.trans_le (min_le_left _ _)
      have h1 := hdst₂ (u + h, t) ⟨by rwa [← hcb_r_eq], ht⟩
        (u, t) ⟨by rwa [← hcb_r_eq], ht⟩ hd
      rwa [Real.dist_eq] at h1
    let ψ : ℝ → ℝ := fun t ↦ h⁻¹ • (φ (u + h, t) - φ (u, t)) - J t
    have hψ0 : ψ y₀ = 0 := by
      simp [ψ, (hφ_ode (u + h) huh_mem).1, (hφ_ode u hu_cb).1, J, inv_mul_cancel₀ hh_nz]
    have hψ_deriv : ∀ t ∈ Ioo (y₀ - ε) (y₀ + ε),
        ∃ d : ℝ, HasDerivAt ψ d t ∧ ‖d‖ ≤ K_real * ‖ψ t‖ + η₁ * MJ := fun t ht ↦ by
      have ht_icc : t ∈ Icc (y₀ - ε) (y₀ + ε) := ⟨ht.1.le, ht.2.le⟩
      have hd1 : HasDerivAt (fun s ↦ φ (u + h, s)) (f (φ (u + h, t), t)) t :=
        ((hφ_ode (u + h) huh_mem).2 t ht_icc).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hd2 : HasDerivAt (fun s ↦ φ (u, s)) (f (φ (u, t), t)) t :=
        ((hφ_ode u hu_cb).2 t ht_icc).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hψd : HasDerivAt ψ (h⁻¹ * (f (φ (u + h, t), t) - f (φ (u, t), t)) -
          f₁ (φ (u, t), t) * J t) t := by
        have hraw := ((hd1.sub hd2).const_mul h⁻¹).sub (hJ_deriv t ht)
        refine hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
        simp [ψ, smul_eq_mul]
      refine ⟨_, hψd, ?_⟩
      let M : ℝ := ∫ τ in (0 : ℝ)..1,
        f₁ (φ (u, t) + τ * (φ (u + h, t) - φ (u, t)), t)
      have hseg : ∀ τ ∈ Icc (0 : ℝ) 1,
          (φ (u, t) + τ * (φ (u + h, t) - φ (u, t)), t) ∈ Kbox := fun τ hτ ↦ by
        have hm1 := hφ_mem u hu_cb t ht_icc
        have hm2 := hφ_mem (u + h) huh_mem t ht_icc
        have hconv : φ (u, t) + τ * (φ (u + h, t) - φ (u, t)) =
            (1 - τ) * φ (u, t) + τ * φ (u + h, t) := by ring
        refine ⟨?_, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
        rw [hconv]
        exact ⟨by nlinarith [hm1.1, hm2.1, hτ.1, hτ.2],
          by nlinarith [hm1.2, hm2.2, hτ.1, hτ.2]⟩
      have hftc : f (φ (u + h, t), t) - f (φ (u, t), t) =
          (φ (u + h, t) - φ (u, t)) * M := by
        have h1 : (∫ τ in (0 : ℝ)..1,
            f₁ (φ (u, t) + τ * (φ (u + h, t) - φ (u, t)), t) * (φ (u + h, t) - φ (u, t))) =
            f (φ (u + h, t), t) - f (φ (u, t), t) := by
          have hcomp := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun τ ↦ f (φ (u, t) + τ * (φ (u + h, t) - φ (u, t)), t))
            (f' := fun τ ↦ f₁ (φ (u, t) + τ * (φ (u + h, t) - φ (u, t)), t) *
              (φ (u + h, t) - φ (u, t)))
            (a := 0) (b := 1)
            (fun τ hτ ↦ by
              rw [uIcc_of_le zero_le_one] at hτ
              have hm := (hseg τ hτ).1
              dsimp only [a] at hm
              have hder := hf₁ (φ (u, t) + τ * (φ (u + h, t) - φ (u, t)))
                ⟨by linarith [hm.1], by linarith [hm.2]⟩ t
                ⟨by linarith [ht.1], by linarith [ht.2]⟩
              have hlin : HasDerivAt (fun τ : ℝ ↦ φ (u, t) + τ * (φ (u + h, t) - φ (u, t)))
                  (φ (u + h, t) - φ (u, t)) τ := by
                simpa using
                  ((hasDerivAt_id τ).mul_const (φ (u + h, t) - φ (u, t))).const_add (φ (u, t))
              exact hder.comp τ hlin)
            (((hf₁_cont.mono hKbox_sub).comp
              (((continuous_const.add (continuous_id.mul continuous_const)).prodMk
                continuous_const).continuousOn)
              (fun τ hτ ↦ hseg τ (by rwa [uIcc_of_le zero_le_one] at hτ))).mul
              continuousOn_const).intervalIntegrable
          simpa using hcomp
        rw [← h1, intervalIntegral.integral_mul_const, mul_comm]
      have hM_le : |M| ≤ K_real := by
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := K_real)
          (f := fun τ : ℝ ↦ f₁ (φ (u, t) + τ * (φ (u + h, t) - φ (u, t)), t))
          (a := 0) (b := 1) fun τ hτ ↦ by
            rw [uIoc_of_le zero_le_one] at hτ
            exact (hpK (hseg τ ⟨hτ.1.le, hτ.2⟩)).trans (le_add_of_nonneg_right zero_le_one)
        simpa [M] using hbd
      have hM_diff : |M - f₁ (φ (u, t), t)| ≤ η₁ := by
        have hint1 : IntervalIntegrable
            (fun τ : ℝ ↦ f₁ (φ (u, t) + τ * (φ (u + h, t) - φ (u, t)), t)) volume 0 1 :=
          ((hf₁_cont.mono hKbox_sub).comp
            (((continuous_const.add (continuous_id.mul continuous_const)).prodMk
              continuous_const).continuousOn)
            (fun τ hτ ↦ hseg τ (by rwa [uIcc_of_le zero_le_one] at hτ))).intervalIntegrable
        have hsub : M - f₁ (φ (u, t), t) =
            ∫ τ in (0 : ℝ)..1,
              (f₁ (φ (u, t) + τ * (φ (u + h, t) - φ (u, t)), t) - f₁ (φ (u, t), t)) := by
          symm
          rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const]
          simp [M]
        rw [hsub]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := η₁)
          (f := fun τ : ℝ ↦
            f₁ (φ (u, t) + τ * (φ (u + h, t) - φ (u, t)), t) - f₁ (φ (u, t), t))
          (a := 0) (b := 1) fun τ hτ ↦ by
            rw [uIoc_of_le zero_le_one] at hτ
            have hd_pt : dist (φ (u, t) + τ * (φ (u + h, t) - φ (u, t)), t)
                (φ (u, t), t) < δ₁ := by
              rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _),
                add_sub_cancel_left, abs_mul, abs_of_pos hτ.1]
              calc τ * |φ (u + h, t) - φ (u, t)| ≤ 1 * |φ (u + h, t) - φ (u, t)| :=
                    mul_le_mul_of_nonneg_right hτ.2 (abs_nonneg _)
                _ = |φ (u + h, t) - φ (u, t)| := one_mul _
                _ < δ₁ := hφ_close t ht_icc
            have h1 := hdst₁ _ (hseg τ ⟨hτ.1.le, hτ.2⟩) _
              ⟨hφ_mem u hu_cb t ht_icc, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩ hd_pt
            rw [Real.dist_eq] at h1
            rw [Real.norm_eq_abs]
            exact h1.le
        simpa using hbd
      rw [hftc, show h⁻¹ * ((φ (u + h, t) - φ (u, t)) * M) - f₁ (φ (u, t), t) * J t =
          M * ψ t + (M - f₁ (φ (u, t), t)) * J t by
        dsimp only [ψ]; simp only [smul_eq_mul]; ring]
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      calc |M * ψ t + (M - f₁ (φ (u, t), t)) * J t|
          ≤ |M * ψ t| + |(M - f₁ (φ (u, t), t)) * J t| := abs_add_le _ _
        _ = |M| * |ψ t| + |M - f₁ (φ (u, t), t)| * |J t| := by rw [abs_mul, abs_mul]
        _ ≤ K_real * |ψ t| + η₁ * MJ := by
            gcongr
            exact hMJ t ht_icc
    have hψ_cont_on : ContinuousOn ψ (uIcc y₀ y) := by
      have hsub : uIcc y₀ y ⊆ Ioo (y₀ - ε) (y₀ + ε) := by
        intro t ht
        rw [Set.mem_uIcc] at ht
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      intro t ht
      obtain ⟨d, hd, _⟩ := hψ_deriv t (hsub ht)
      exact hd.continuousAt.continuousWithinAt
    have hgron : ‖ψ y‖ ≤ gronwallBound 0 K_real (η₁ * MJ) |y - y₀| := by
      rcases le_total y₀ y with hle | hge
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        refine norm_le_gronwallBound_of_norm_deriv_right_le
          (f := ψ) (f' := fun t ↦ deriv ψ t)
          (by rwa [uIcc_of_le hle] at hψ_cont_on)
          (fun t ht ↦ by
            have ht_ioo : t ∈ Ioo (y₀ - ε) (y₀ + ε) :=
              ⟨by linarith [ht.1], by linarith [ht.2, hy.2]⟩
            obtain ⟨d, hd, _⟩ := hψ_deriv t ht_ioo
            rw [hd.deriv]; exact hd.hasDerivWithinAt)
          (by rw [hψ0, norm_zero])
          (fun t ht ↦ by
            have ht_ioo : t ∈ Ioo (y₀ - ε) (y₀ + ε) :=
              ⟨by linarith [ht.1], by linarith [ht.2, hy.2]⟩
            obtain ⟨d, hd, hbd⟩ := hψ_deriv t ht_ioo
            rwa [hd.deriv])
          y ⟨hle, le_rfl⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr hge)]
        have hlen : 0 ≤ y₀ - y := by linarith
        let ψ_rev : ℝ → ℝ := fun s ↦ ψ (y₀ - s)
        have hψ_icc : ContinuousOn ψ (Icc y y₀) := by rwa [uIcc_of_ge hge] at hψ_cont_on
        have hcont_rev : ContinuousOn ψ_rev (Icc 0 (y₀ - y)) :=
          hψ_icc.comp (continuous_const.sub continuous_id).continuousOn
            fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hbd_rev := norm_le_gronwallBound_of_norm_deriv_right_le
          (f := ψ_rev) (f' := fun s ↦ -deriv ψ (y₀ - s)) hcont_rev
          (fun s hs ↦ by
            have hs_ioo : y₀ - s ∈ Ioo (y₀ - ε) (y₀ + ε) :=
              ⟨by linarith [hs.2, hy.1], by linarith [hs.1]⟩
            obtain ⟨d, hd, _⟩ := hψ_deriv (y₀ - s) hs_ioo
            rw [hd.deriv]
            have hcomp : HasDerivAt ψ_rev (-d) s := by
              have h1 := hd.comp s ((hasDerivAt_const s y₀).sub (hasDerivAt_id s))
              have h2 : d * (0 - 1) = -d := by ring
              rw [h2] at h1
              exact h1
            exact hcomp.hasDerivWithinAt)
          (by rw [show ψ_rev 0 = 0 by simp [ψ_rev, hψ0], norm_zero])
          (fun s hs ↦ by
            have hs_ioo : y₀ - s ∈ Ioo (y₀ - ε) (y₀ + ε) :=
              ⟨by linarith [hs.2, hy.1], by linarith [hs.1]⟩
            obtain ⟨d, hd, hbd⟩ := hψ_deriv (y₀ - s) hs_ioo
            rw [hd.deriv, norm_neg]; exact hbd)
          (y₀ - y) ⟨hlen, le_rfl⟩
        simpa [ψ_rev, sub_sub_cancel, neg_sub] using hbd_rev
    simp only [gronwallBound_of_K_ne_0 hK_pos.ne', zero_mul, zero_add] at hgron
    have hy_dist : |y - y₀| ≤ ε := by
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    have hexp_le : Real.exp (K_real * |y - y₀|) - 1 ≤ Real.exp (K_real * ε) := by
      have h1 : Real.exp (K_real * |y - y₀|) ≤ Real.exp (K_real * ε) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy_dist hK_pos.le)
      linarith
    have hlt_η : ‖ψ y‖ < η := by
      calc ‖ψ y‖ ≤ η₁ * MJ / K_real * (Real.exp (K_real * |y - y₀|) - 1) := hgron
        _ ≤ η₁ * MJ / K_real * Real.exp (K_real * ε) := by gcongr
        _ = η₁ * MJ * (Real.exp (K_real * ε) / K_real) := by ring
        _ ≤ η₁ * MJ * Cg := by gcongr; dsimp only [Cg]; linarith
        _ = η / 2 := by dsimp only [η₁]; field_simp [hMJ_pos.ne', hCg_pos.ne']
        _ < η := half_lt_self hη
    simpa [dist_eq_norm, ψ] using hlt_η
  let U : Set (ℝ × ℝ) := Ioo (u₀ - r) (u₀ + r) ×ˢ Ioo (y₀ - ε) (y₀ + ε)
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hφ_in_a : ∀ p ∈ U, φ p ∈ Icc (u₀ - a) (u₀ + a) := fun p hp ↦
    hφ_mem p.1 (by rw [hcb_r_eq]; exact ⟨hp.1.1.le, hp.1.2.le⟩) p.2 ⟨hp.2.1.le, hp.2.2.le⟩
  have hφ_in_δ : ∀ p ∈ U, φ p ∈ Ioo (u₀ - δ) (u₀ + δ) := fun p hp ↦ by
    have h1 : φ p ∈ Icc (u₀ - δ / 2) (u₀ + δ / 2) := hφ_in_a p hp
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hφ_cont_U : ContinuousOn φ U :=
    hφ_cont.mono (Set.prod_mono
      (by rw [hcb_r_eq]; exact Ioo_subset_Icc_self) Ioo_subset_Icc_self)
  have hg₂_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f (φ p, p.2)) U :=
    (hf_cont.mono hKbox_sub).comp (hφ_cont_U.prodMk continuousOn_snd) fun p hp ↦
      ⟨hφ_in_a p hp, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hg₁_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ Real.exp (∫ t in y₀..p.2, f₁ (φ (p.1, t), t))) U := by
    refine Real.continuous_exp.comp_continuousOn ?_
    intro p hp
    rw [Metric.continuousWithinAt_iff]
    intro η hη
    let D : ℝ := ε + 1
    have hD_pos : 0 < D := by positivity
    have huc_f₁ := hKbox_cpct.uniformContinuousOn_of_continuous (hf₁_cont.mono hKbox_sub)
    rw [Metric.uniformContinuousOn_iff] at huc_f₁
    obtain ⟨δ₁, hδ₁, hdst₁⟩ := huc_f₁ (η / (2 * D)) (div_pos hη (by positivity))
    have huc_φ := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (by rwa [hcb_r_eq] at hφ_cont)
    rw [Metric.uniformContinuousOn_iff] at huc_φ
    obtain ⟨δ₂, hδ₂, hdst₂⟩ := huc_φ δ₁ hδ₁
    let δq : ℝ := min δ₂ (η / (2 * K_real))
    have hδq : 0 < δq := lt_min hδ₂ (div_pos hη (by positivity))
    refine ⟨δq, hδq, fun q hq hqp ↦ ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hqp
    have hqp1 : |q.1 - p.1| < δ₂ := (le_max_left _ _).trans_lt (hqp.trans_le (min_le_left _ _))
    have hqp2 : |q.2 - p.2| < η / (2 * K_real) :=
      (le_max_right _ _).trans_lt (hqp.trans_le (min_le_right _ _))
    have hq1_cb : q.1 ∈ closedBall u₀ r := by rw [hcb_r_eq]; exact ⟨hq.1.1.le, hq.1.2.le⟩
    have hp1_cb : p.1 ∈ closedBall u₀ r := by rw [hcb_r_eq]; exact ⟨hp.1.1.le, hp.1.2.le⟩
    have hint_of (x : ℝ) (hx : x ∈ closedBall u₀ r) (b : ℝ) (hb : b ∈ Icc (y₀ - ε) (y₀ + ε)) :
        IntervalIntegrable (fun t ↦ f₁ (φ (x, t), t)) volume y₀ b := by
      have hcont_pair : ContinuousOn (fun t : ℝ ↦ (φ (x, t), t)) (Icc (y₀ - ε) (y₀ + ε)) :=
        (hφ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun t ht ↦ ⟨hx, ht⟩).prodMk continuousOn_id
      have hcont_f₁ : ContinuousOn (fun t : ℝ ↦ f₁ (φ (x, t), t)) (Icc (y₀ - ε) (y₀ + ε)) :=
        (hf₁_cont.mono hKbox_sub).comp hcont_pair
          fun t ht ↦ ⟨hφ_mem x hx t ht, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
      exact (hcont_f₁.mono (uIcc_subset_Icc ⟨by linarith, by linarith⟩ hb)).intervalIntegrable
    have hterm1 : |(∫ t in y₀..q.2, f₁ (φ (q.1, t), t)) -
        (∫ t in y₀..p.2, f₁ (φ (q.1, t), t))| < η / 2 := by
      rw [intervalIntegral.integral_interval_sub_left
        (hint_of q.1 hq1_cb q.2 ⟨hq.2.1.le, hq.2.2.le⟩)
        (hint_of q.1 hq1_cb p.2 ⟨hp.2.1.le, hp.2.2.le⟩)]
      have hsub : uIcc p.2 q.2 ⊆ Icc (y₀ - ε) (y₀ + ε) :=
        uIcc_subset_Icc ⟨hp.2.1.le, hp.2.2.le⟩ ⟨hq.2.1.le, hq.2.2.le⟩
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := K_real)
        (f := fun t ↦ f₁ (φ (q.1, t), t)) (a := p.2) (b := q.2) fun t ht ↦ by
          have ht' := hsub (uIoc_subset_uIcc ht)
          exact (hpK ⟨hφ_mem q.1 hq1_cb t ht',
            ⟨by linarith [ht'.1], by linarith [ht'.2]⟩⟩).trans
            (le_add_of_nonneg_right zero_le_one)
      rw [Real.norm_eq_abs] at hbd
      calc |∫ t in p.2..q.2, f₁ (φ (q.1, t), t)| ≤ K_real * |q.2 - p.2| := hbd
        _ < K_real * (η / (2 * K_real)) := mul_lt_mul_of_pos_left hqp2 hK_pos
        _ = η / 2 := by field_simp [hK_pos.ne']
    have hterm2 : |(∫ t in y₀..p.2, f₁ (φ (q.1, t), t)) -
        (∫ t in y₀..p.2, f₁ (φ (p.1, t), t))| < η / 2 := by
      rw [← intervalIntegral.integral_sub
        (hint_of q.1 hq1_cb p.2 ⟨hp.2.1.le, hp.2.2.le⟩)
        (hint_of p.1 hp1_cb p.2 ⟨hp.2.1.le, hp.2.2.le⟩)]
      have hsub : uIcc y₀ p.2 ⊆ Icc (y₀ - ε) (y₀ + ε) :=
        uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨hp.2.1.le, hp.2.2.le⟩
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := η / (2 * D))
        (f := fun t ↦ f₁ (φ (q.1, t), t) - f₁ (φ (p.1, t), t)) (a := y₀) (b := p.2) fun t ht ↦ by
          have ht' := hsub (uIoc_subset_uIcc ht)
          have hd_pt : dist (q.1, t) (p.1, t) < δ₂ := by
            rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]; exact hqp1
          have hφd : dist (φ (q.1, t), t) (φ (p.1, t), t) < δ₁ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
            exact hdst₂ (q.1, t) ⟨by rwa [← hcb_r_eq], ht'⟩
              (p.1, t) ⟨by rwa [← hcb_r_eq], ht'⟩ hd_pt
          have h1 := hdst₁ _ ⟨hφ_mem q.1 hq1_cb t ht',
              ⟨by linarith [ht'.1], by linarith [ht'.2]⟩⟩
            _ ⟨hφ_mem p.1 hp1_cb t ht', ⟨by linarith [ht'.1], by linarith [ht'.2]⟩⟩ hφd
          rw [Real.dist_eq] at h1
          rw [Real.norm_eq_abs]
          exact h1.le
      rw [Real.norm_eq_abs] at hbd
      have hp2_le : |p.2 - y₀| ≤ ε := by
        rw [abs_le]; constructor <;> linarith [hp.2.1, hp.2.2]
      calc |∫ t in y₀..p.2, (f₁ (φ (q.1, t), t) - f₁ (φ (p.1, t), t))|
          ≤ η / (2 * D) * |p.2 - y₀| := hbd
        _ < η / (2 * D) * D := mul_lt_mul_of_pos_left (by dsimp only [D]; linarith)
            (div_pos hη (by positivity))
        _ = η / 2 := by field_simp [hD_pos.ne']
    rw [Real.dist_eq]
    have htri := abs_add_le
      ((∫ t in y₀..q.2, f₁ (φ (q.1, t), t)) - (∫ t in y₀..p.2, f₁ (φ (q.1, t), t)))
      ((∫ t in y₀..p.2, f₁ (φ (q.1, t), t)) - (∫ t in y₀..p.2, f₁ (φ (p.1, t), t)))
    rw [sub_add_sub_cancel] at htri
    linarith
  have hφ_c1 : ContDiffOn ℝ 1 φ U :=
    contDiffOn_one_of_continuous_partials hU_open hg₁_cont hg₂_cont
      (fun p hp ↦ hderiv_u p.1 hp.1 p.2 hp.2)
      (fun p hp ↦ ((hφ_ode p.1 (by rw [hcb_r_eq]; exact ⟨hp.1.1.le, hp.1.2.le⟩)).2 p.2
        ⟨hp.2.1.le, hp.2.2.le⟩).hasDerivAt (Icc_mem_nhds hp.2.1 hp.2.2))
  refine ⟨r, ε, hr_pos, hε_pos, hr_lt, hε_lt_δ, φ, hφ_c1,
    fun u hu ↦ (hφ_ode u (by rw [hcb_r_eq]; exact ⟨hu.1.le, hu.2.le⟩)).1,
    fun u hu y hy ↦ ⟨hφ_in_δ (u, y) ⟨hu, hy⟩,
      ((hφ_ode u (by rw [hcb_r_eq]; exact ⟨hu.1.le, hu.2.le⟩)).2 y
        ⟨hy.1.le, hy.2.le⟩).hasDerivAt (Icc_mem_nhds hy.1 hy.2),
      hderiv_u u hu y hy⟩⟩

end TauCeti

end
