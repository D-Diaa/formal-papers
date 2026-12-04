module

public import PaperLib.Analysis.PDE.ScalarLaxOleinik.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Finite-Minimum Hopf–Lax Envelopes and Dividing Interfaces

Builds the analytical machinery for finite-minimum Hopf–Lax approximations
$$U_S(t, x) = \min_{i \in \{0, \dots, n\}}
  \left(c_i + t f^*\!\left(\frac{x - y_i}{t}\right)\right)$$
of a uniformly strictly convex superlinear $C^2$ flux $f$ ($f'' > 0$ everywhere):
smooth convex Lax shock entropy dissipation, a two-sided moving-boundary Leibniz differentiation
rule, measurability of `finiteMinSol`, and existence, ordering, and local Lipschitz regularity of
the dividing interface curves $x_0(t) \le \dots \le x_{n-1}(t)$.

## Main declarations

* `TauCeti.PDE.smooth_convex_shock_dissipation`: Lax entropy dissipation across downward shocks.
* `TauCeti.PDE.hasDerivAt_integral_moving`: two-sided moving-boundary Leibniz differentiation rule.
* `TauCeti.PDE.finiteMinBranch`, `TauCeti.PDE.finiteMinBranchVel`, `TauCeti.PDE.finiteMinValue`,
  `TauCeti.PDE.finiteMinArg`, `TauCeti.PDE.finiteMinSol`, `TauCeti.PDE.measurable_finiteMinSol`.
* `TauCeti.PDE.finiteMinLeftMin`, `TauCeti.PDE.finiteMinRightMin`,
  `TauCeti.PDE.finiteMinInterface`, `TauCeti.PDE.finiteMinInterface_lipschitzOn`,
  `TauCeti.PDE.finiteMinArg_eq_on_open_interval`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

/-! ### Section 1: Shock Dissipation and Moving-Boundary Leibniz Rule -/

section Helpers

/-- **Smooth convex shock entropy dissipation**: across a downward jump `uPlus < uMinus` with
Rankine–Hugoniot speed `σ * (uMinus - uPlus) = f uMinus - f uPlus`, every $C^2$ convex entropy
pair `(η, q)` (`η'' ≥ 0`, `q' = η' f'`) for a convex $C^1$ flux `f` satisfies
`σ * (η uMinus - η uPlus) ≤ q uMinus - q uPlus`. -/
theorem smooth_convex_shock_dissipation {f η q : ℝ → ℝ} {σ uMinus uPlus : ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : ConvexOn ℝ univ f)
    (hη : ContDiff ℝ 2 η) (hη'' : ∀ u, 0 ≤ deriv (deriv η) u)
    (hq : ContDiff ℝ 1 q) (hcompat : ∀ u, deriv q u = deriv η u * deriv f u)
    (hlt : uPlus < uMinus) (hrh : σ * (uMinus - uPlus) = f uMinus - f uPlus) :
    σ * (η uMinus - η uPlus) - (q uMinus - q uPlus) ≤ 0 := by
  let F : ℝ → ℝ := fun s ↦ (f s - f uPlus) - σ * (s - uPlus)
  have hF_uPlus : F uPlus = 0 := by simp [F]
  have hF_uMinus : F uMinus = 0 := by dsimp only [F]; linarith
  have hF_nonpos : ∀ s ∈ Icc uPlus uMinus, F s ≤ 0 := by
    intro s hs
    let lam : ℝ := (s - uPlus) / (uMinus - uPlus)
    have hden : 0 < uMinus - uPlus := sub_pos.mpr hlt
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hs.1) hden.le
    have h1lam0 : 0 ≤ 1 - lam := sub_nonneg.mpr ((div_le_one hden).mpr (by linarith [hs.2]))
    have hs_eq : (1 - lam) • uPlus + lam • uMinus = s := by
      dsimp only [lam]; rw [smul_eq_mul, smul_eq_mul]; field_simp; ring
    have hcv := hfc.2 (mem_univ uPlus) (mem_univ uMinus) h1lam0 hlam0 (by ring)
    rw [hs_eq, smul_eq_mul, smul_eq_mul] at hcv
    have hlin : σ * (s - uPlus) = lam * (f uMinus - f uPlus) := by
      dsimp only [lam]
      have hne : uMinus - uPlus ≠ 0 := hden.ne'
      rw [div_mul_eq_mul_div, eq_div_iff hne]
      calc σ * (s - uPlus) * (uMinus - uPlus) = (σ * (uMinus - uPlus)) * (s - uPlus) := by ring
        _ = (f uMinus - f uPlus) * (s - uPlus) := by rw [hrh]
        _ = (s - uPlus) * (f uMinus - f uPlus) := by ring
    dsimp only [F]
    linarith
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have hη'1 : ContDiff ℝ 1 (deriv η) := by
    have h := (contDiff_succ_iff_deriv (n := 1)).mp
      (by simpa [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num] using hη)
    simpa using h.2.2
  have hF_deriv : ∀ s, HasDerivAt F (deriv f s - σ) s := fun s ↦ by
    have h1 : HasDerivAt (fun x ↦ f x - f uPlus) (deriv f s) s :=
      (hf.differentiable one_ne_zero s).hasDerivAt.sub_const (f uPlus)
    have h2 : HasDerivAt (fun x ↦ σ * (x - uPlus)) (σ * 1) s :=
      ((hasDerivAt_id s).sub_const uPlus).const_mul σ
    convert h1.sub h2 using 1; ring
  have hprod_deriv : ∀ s, HasDerivAt (fun x ↦ deriv η x * F x)
      (deriv (deriv η) s * F s + deriv η s * (deriv f s - σ)) s := fun s ↦
    (hη'1.differentiable one_ne_zero s).hasDerivAt.mul (hF_deriv s)
  have hdiff_deriv : ∀ s, HasDerivAt (fun x ↦ q x - σ * η x)
      (deriv η s * (deriv f s - σ)) s := fun s ↦ by
    have h1 := (hq.differentiable one_ne_zero s).hasDerivAt.sub
      ((hη1.differentiable one_ne_zero s).hasDerivAt.const_mul σ)
    rw [hcompat s] at h1; convert h1 using 1; ring
  have hF_cont : Continuous F := (hf.continuous.sub continuous_const).sub (by fun_prop)
  have hi1 : IntervalIntegrable (fun s ↦ deriv (deriv η) s * F s) volume uPlus uMinus :=
    ((hη'1.continuous_deriv le_rfl).mul hF_cont).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun s ↦ deriv η s * (deriv f s - σ)) volume uPlus uMinus :=
    ((hη1.continuous_deriv le_rfl).mul
      ((hf.continuous_deriv le_rfl).sub continuous_const)).intervalIntegrable _ _
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hprod_deriv s) (hi1.add hi2)
  rw [hF_uMinus, hF_uPlus, mul_zero, mul_zero, sub_zero,
    intervalIntegral.integral_add hi1 hi2] at hftc1
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hdiff_deriv s) hi2
  have hnonpos : ∫ s in uPlus..uMinus, deriv (deriv η) s * F s ≤ 0 := by
    rw [intervalIntegral.integral_of_le hlt.le]
    refine setIntegral_nonpos measurableSet_Ioc fun s hs ↦
      mul_nonpos_of_nonneg_of_nonpos (hη'' s) (hF_nonpos s ⟨hs.1.le, hs.2⟩)
  linarith

/-- Partial spatial derivative expressed via `fderiv` for any $C^1$ function on `ℝ × ℝ`. -/
lemma deriv_snd_eq_fderiv {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    deriv (fun w ↦ φ (p.1, w)) p.2 = fderiv ℝ φ p (0, 1) :=
    ((hφ.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv

/-- Moving-upper-endpoint Leibniz differentiation rule on `(0, ∞) × ℝ`. -/
private lemma hasDerivAt_integral_upper_moving {G : ℝ × ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (Ioi (0 : ℝ) ×ˢ univ))
    {c t₀ b' : ℝ} (ht₀ : 0 < t₀) {b : ℝ → ℝ} (hb : HasDerivAt b b' t₀) :
    HasDerivAt (fun t ↦ ∫ x in c..b t, G (t, x))
      (G (t₀, b t₀) * b' + ∫ x in c..b t₀, deriv (fun s ↦ G (s, x)) t₀) t₀ := by
  let t₁ : ℝ := t₀ / 2
  have ht₁ : 0 < t₁ := half_pos ht₀
  let Kx : ℝ := max |c| |b t₀| + 2
  let K : Set (ℝ × ℝ) := Icc t₁ (2 * t₀) ×ˢ Icc (-Kx) Kx
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ Ioi (0 : ℝ) ×ˢ univ := fun p hp ↦ ⟨ht₁.trans_le hp.1.1, trivial⟩
  have hG_diff : ∀ p ∈ Ioi (0 : ℝ) ×ˢ univ, DifferentiableAt ℝ G p := fun p hp ↦
    (hG.differentiableOn one_ne_zero p hp).differentiableAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)
  have hdt_eq : ∀ p ∈ Ioi (0 : ℝ) ×ˢ univ,
      deriv (fun s ↦ G (s, p.2)) p.1 = fderiv ℝ G p (1, 0) := fun p hp ↦
    ((hG_diff p hp).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  have hdt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ G p (1, 0)) K :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      ((hG.continuousOn_fderiv_of_isOpen (isOpen_Ioi.prod isOpen_univ) le_rfl).mono hK_sub)
  obtain ⟨Mdt, hMdt⟩ := hK_comp.exists_bound_of_continuousOn hdt_cont
  have hKx_mem : ∀ x ∈ uIcc c (b t₀), x ∈ Icc (-Kx) Kx := fun x hx ↦ by
    rw [mem_uIcc] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by dsimp only [Kx]; linarith [neg_abs_le c, le_max_left |c| |b t₀|],
        by dsimp only [Kx]; linarith [le_abs_self (b t₀), le_max_right |c| |b t₀|]⟩
    · exact ⟨by dsimp only [Kx]; linarith [neg_abs_le (b t₀), le_max_right |c| |b t₀|],
        by dsimp only [Kx]; linarith [le_abs_self c, le_max_left |c| |b t₀|]⟩
  have hfixed : HasDerivAt (fun t ↦ ∫ x in c..b t₀, G (t, x))
      (∫ x in c..b t₀, deriv (fun s ↦ G (s, x)) t₀) t₀ := by
    let δ : ℝ := t₀ / 2
    have hδ : 0 < δ := half_pos ht₀
    have hball_pos : ∀ t ∈ Metric.ball t₀ δ, 0 < t := fun t ht ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at ht; dsimp only [δ] at ht; linarith [(abs_lt.mp ht).1]
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t x ↦ G (t, x)) (F' := fun t x ↦ deriv (fun s ↦ G (s, x)) t)
      (s := Metric.ball t₀ δ) (bound := fun _ ↦ max Mdt 0)
      (Metric.ball_mem_nhds t₀ hδ) ?_ ?_ ?_ ?_ ?_ ?_).2
    · refine Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hδ) fun t ht ↦
        (hG.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun x _ ↦ ⟨hball_pos t ht, trivial⟩).aestronglyMeasurable measurableSet_uIoc
    · exact (hG.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x _ ↦ ⟨ht₀, trivial⟩).intervalIntegrable
    · have hcont_x : ContinuousOn (fun x ↦ deriv (fun s ↦ G (s, x)) t₀) (uIcc c (b t₀)) :=
        (hdt_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun x hx ↦ ⟨⟨(half_lt_self ht₀).le, by linarith⟩, hKx_mem x hx⟩).congr
            fun x _ ↦ hdt_eq (t₀, x) ⟨ht₀, trivial⟩
      exact (hcont_x.aestronglyMeasurable measurableSet_uIcc).mono_set uIoc_subset_uIcc
    · refine Eventually.of_forall fun x hx t ht ↦ ?_
      have htx_mem : (t, x) ∈ K := by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        exact ⟨⟨by dsimp only [t₁, δ] at *; linarith [(abs_lt.mp ht).1],
          by dsimp only [δ] at *; linarith [(abs_lt.mp ht).2]⟩, hKx_mem x (uIoc_subset_uIcc hx)⟩
      rw [hdt_eq (t, x) (hK_sub htx_mem)]
      exact (hMdt (t, x) htx_mem).trans (le_max_left _ _)
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun x _ t ht ↦
        ((hG_diff (t, x) ⟨hball_pos t ht, trivial⟩).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).differentiableAt.hasDerivAt
  have htail : HasDerivAt (fun t ↦ ∫ x in b t₀..b t, G (t, x)) (G (t₀, b t₀) * b') t₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hG_at : ContinuousAt G (t₀, b t₀) :=
      hG.continuousOn.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht₀, trivial⟩)
    have hsplit : ∀ᶠ t in 𝓝[≠] t₀,
        slope (fun s ↦ ∫ x in b t₀..b s, G (s, x)) t₀ t =
          G (t₀, b t₀) * slope b t₀ t +
            (t - t₀)⁻¹ * ∫ x in b t₀..b t, (G (t, x) - G (t₀, b t₀)) := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₀)] with t (ht : 0 < t)
      have hint_G : IntervalIntegrable (fun x ↦ G (t, x)) volume (b t₀) (b t) :=
        (hG.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun x _ ↦ ⟨ht, trivial⟩).intervalIntegrable
      rw [slope_def_field, intervalIntegral.integral_same, sub_zero,
        intervalIntegral.integral_sub hint_G intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, slope_def_field]
      ring
    have hrem : Tendsto (fun t ↦ (t - t₀)⁻¹ * ∫ x in b t₀..b t, (G (t, x) - G (t₀, b t₀)))
        (𝓝[≠] t₀) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let B : ℝ := |b'| + 1
      have hB : 0 < B := by positivity
      obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.continuousAt_iff.mp hG_at) (ε / (2 * B)) (by positivity)
      have hslope_bd : ∀ᶠ t in 𝓝[≠] t₀, |slope b t₀ t| < B := by
        have h := hb.tendsto_slope.norm
        have hltB : ‖b'‖ < B := by rw [Real.norm_eq_abs]; dsimp only [B]; linarith
        simpa [Real.norm_eq_abs] using h.eventually (Iio_mem_nhds hltB)
      have hb_near : ∀ᶠ t in 𝓝[≠] t₀, |b t - b t₀| < δ :=
        ((hb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (Metric.ball_mem_nhds (b t₀) hδ_pos)).mono fun t ht ↦ by
            simpa [Metric.mem_ball, Real.dist_eq] using ht
      have ht_near : ∀ᶠ t in 𝓝[≠] t₀, |t - t₀| < δ :=
        Filter.eventually_of_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hδ_pos)) fun t ht ↦ by
          simpa [Metric.mem_ball, Real.dist_eq] using ht
      filter_upwards [hslope_bd, hb_near, ht_near, self_mem_nhdsWithin] with t hsl hbn htn hne
      rw [Real.dist_eq, sub_zero, abs_mul, abs_inv]
      have hbound : ∀ x ∈ uIoc (b t₀) (b t),
          ‖G (t, x) - G (t₀, b t₀)‖ ≤ ε / (2 * B) := fun x hx ↦ by
        have hx' := uIoc_subset_uIcc hx; rw [mem_uIcc] at hx'
        have hxd : |x - b t₀| < δ := by
          rcases hx' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (by linarith)]
            exact (by linarith : x - b t₀ ≤ b t - b t₀).trans_lt ((le_abs_self _).trans_lt hbn)
          · rw [abs_of_nonpos (by linarith)]
            exact (by linarith : -(x - b t₀) ≤ -(b t - b t₀)).trans_lt
              ((neg_le_abs _).trans_lt hbn)
        have hdist : dist (t, x) (t₀, b t₀) < δ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt htn hxd
        simpa [Real.norm_eq_abs, Real.dist_eq] using (hδ hdist).le
      have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      rw [Real.norm_eq_abs] at hint_bd
      have hsl' : |t - t₀|⁻¹ * |b t - b t₀| < B := by
        rwa [slope_def_field, abs_div, div_eq_mul_inv, mul_comm] at hsl
      calc |t - t₀|⁻¹ * |∫ x in b t₀..b t, (G (t, x) - G (t₀, b t₀))|
          ≤ |t - t₀|⁻¹ * (ε / (2 * B) * |b t - b t₀|) :=
            mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr (abs_nonneg _))
        _ = (ε / (2 * B)) * (|t - t₀|⁻¹ * |b t - b t₀|) := by ring
        _ < (ε / (2 * B)) * B := mul_lt_mul_of_pos_left hsl' (by positivity)
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
    have hlim := (hb.tendsto_slope.const_mul (G (t₀, b t₀))).add hrem
    rw [add_zero] at hlim
    exact hlim.congr' (hsplit.mono fun _ h ↦ h.symm)
  refine (htail.add hfixed).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht₀] with t (ht : 0 < t)
  have hint : ∀ p q, IntervalIntegrable (fun x ↦ G (t, x)) volume p q := fun p q ↦
    (hG.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x _ ↦ ⟨ht, trivial⟩).intervalIntegrable
  dsimp only [Pi.add_apply]
  rw [add_comm, intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]

/-- Two-sided moving-boundary Leibniz differentiation rule for $C^1$ integrands on `(0, ∞) × ℝ`. -/
theorem hasDerivAt_integral_moving {G : ℝ × ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (Ioi (0 : ℝ) ×ˢ univ))
    {t₀ a' b' : ℝ} (ht₀ : 0 < t₀) {a b : ℝ → ℝ}
    (ha : HasDerivAt a a' t₀) (hb : HasDerivAt b b' t₀) :
    HasDerivAt (fun t ↦ ∫ x in a t..b t, G (t, x))
      (G (t₀, b t₀) * b' - G (t₀, a t₀) * a' +
        ∫ x in a t₀..b t₀, deriv (fun s ↦ G (s, x)) t₀) t₀ := by
  have hb_d := hasDerivAt_integral_upper_moving hG (c := a t₀) ht₀ hb
  have ha_d := hasDerivAt_integral_upper_moving hG (c := a t₀) ht₀ ha
  rw [intervalIntegral.integral_same, add_zero] at ha_d
  have hsub := hb_d.sub ha_d
  have hval : G (t₀, b t₀) * b' + (∫ x in a t₀..b t₀, deriv (fun s ↦ G (s, x)) t₀) -
      G (t₀, a t₀) * a' =
      G (t₀, b t₀) * b' - G (t₀, a t₀) * a' +
        ∫ x in a t₀..b t₀, deriv (fun s ↦ G (s, x)) t₀ := by ring
  rw [hval] at hsub
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht₀] with t (ht : 0 < t)
  have h1 : IntervalIntegrable (fun x ↦ G (t, x)) volume (a t₀) (a t) :=
    (hG.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x _ ↦ ⟨ht, trivial⟩).intervalIntegrable
  have h2 : IntervalIntegrable (fun x ↦ G (t, x)) volume (a t) (b t) :=
    (hG.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x _ ↦ ⟨ht, trivial⟩).intervalIntegrable
  dsimp only [Pi.sub_apply]
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left]

end Helpers

/-! ### Section 2: Finite-Minimum Hopf–Lax Solution and Dividing Interfaces -/

section FiniteMin

/-- Branch `V_i(t, x) = c_i + t * L((x - y_i) / t)` of a finite-minimum Hopf–Lax envelope. -/
def finiteMinBranch {n : ℕ} (L : ℝ → ℝ) (y c : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (t x : ℝ) : ℝ :=
  c i + t * L ((x - y i) / t)

@[simp, grind =]
lemma finiteMinBranch_apply {n : ℕ} (L : ℝ → ℝ) (y c : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (t x : ℝ) :
    finiteMinBranch L y c i t x = c i + t * L ((x - y i) / t) := rfl

/-- Spatial derivative `v_i(t, x) = L'((x - y_i) / t)` of branch `i`. -/
def finiteMinBranchVel {n : ℕ} (L : ℝ → ℝ) (y : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (t x : ℝ) : ℝ :=
  deriv L ((x - y i) / t)

@[simp, grind =]
lemma finiteMinBranchVel_apply {n : ℕ} (L : ℝ → ℝ) (y : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (t x : ℝ) :
    finiteMinBranchVel L y i t x = deriv L ((x - y i) / t) := rfl

/-- Finite-minimum Hopf–Lax value function `U_S(t, x) = min_i (c_i + t L((x - y_i) / t))`. -/
def finiteMinValue {n : ℕ} (L : ℝ → ℝ) (y c : Fin (n + 1) → ℝ) (t x : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ finiteMinBranch L y c i t x

lemma finiteMinValue_def {n : ℕ} (L : ℝ → ℝ) (y c : Fin (n + 1) → ℝ) (t x : ℝ) :
    finiteMinValue L y c t x =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ finiteMinBranch L y c i t x := rfl

/-- Smallest minimizing index `i^*(t, x) ∈ Fin (n + 1)` of `finiteMinValue`. -/
def finiteMinArg {n : ℕ} (L : ℝ → ℝ) (y c : Fin (n + 1) → ℝ) (t x : ℝ) : Fin (n + 1) :=
  let S : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun i ↦ finiteMinBranch L y c i t x = finiteMinValue L y c t x
  if h : S.Nonempty then S.min' h else 0

/-- Finite-minimum Lax–Oleinik profile `u_S(t, x) = L'((x - y_{i^*(t, x)}) / t)`. -/
def finiteMinSol {n : ℕ} (L : ℝ → ℝ) (y c : Fin (n + 1) → ℝ) (t x : ℝ) : ℝ :=
  finiteMinBranchVel L y (finiteMinArg L y c t x) t x

@[simp, grind =]
lemma finiteMinSol_apply {n : ℕ} (L : ℝ → ℝ) (y c : Fin (n + 1) → ℝ) (t x : ℝ) :
    finiteMinSol L y c t x = finiteMinBranchVel L y (finiteMinArg L y c t x) t x := rfl

lemma finiteMinBranch_finiteMinArg {n : ℕ} (L : ℝ → ℝ) (y c : Fin (n + 1) → ℝ) (t x : ℝ) :
    finiteMinBranch L y c (finiteMinArg L y c t x) t x = finiteMinValue L y c t x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j : Fin (n + 1) ↦ finiteMinBranch L y c j t x)
  have hne : (Finset.univ.filter fun j : Fin (n + 1) ↦
      finiteMinBranch L y c j t x = finiteMinValue L y c t x).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm⟩⟩
  rw [finiteMinArg]
  simp only [hne, ↓reduceDIte]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

/-- Space-time measurability of `finiteMinSol` for any $C^1$ Lagrangian `L`. -/
lemma measurable_finiteMinSol {n : ℕ} {L : ℝ → ℝ} (hL1 : ContDiff ℝ 1 L)
    (y c : Fin (n + 1) → ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ finiteMinSol L y c p.1 p.2) := by
  have hbr_m : ∀ j : Fin (n + 1), Measurable (fun p : ℝ × ℝ ↦ finiteMinBranch L y c j p.1 p.2) :=
    fun j ↦ measurable_const.add (measurable_fst.mul
      (hL1.continuous.measurable.comp ((measurable_snd.sub measurable_const).div measurable_fst)))
  have hval_m : Measurable (fun p : ℝ × ℝ ↦ finiteMinValue L y c p.1 p.2) := by
    have : ∀ (s : Finset (Fin (n + 1))) (hs : s.Nonempty),
        Measurable (fun p : ℝ × ℝ ↦ s.inf' hs (fun j ↦ finiteMinBranch L y c j p.1 p.2)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
      | @insert a s' ha ih =>
        intro hs
        by_cases hs' : s'.Nonempty
        · simp_rw [Finset.inf'_insert hs']; exact (hbr_m a).min (ih hs')
        · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs'
          simpa using hbr_m a
    exact this Finset.univ Finset.univ_nonempty
  have harg_m : Measurable (fun p : ℝ × ℝ ↦ finiteMinArg L y c p.1 p.2) := by
    refine measurable_to_countable' fun i ↦ ?_
    have hpre : (fun p : ℝ × ℝ ↦ finiteMinArg L y c p.1 p.2) ⁻¹' {i} =
        {p | finiteMinBranch L y c i p.1 p.2 = finiteMinValue L y c p.1 p.2} ∩
          ⋂ (j : Fin (n + 1)) (_ : j < i),
            {p | finiteMinBranch L y c j p.1 p.2 ≠ finiteMinValue L y c p.1 p.2} := by
      ext p
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter]
      let S : Finset (Fin (n + 1)) := Finset.univ.filter fun j : Fin (n + 1) ↦
        finiteMinBranch L y c j p.1 p.2 = finiteMinValue L y c p.1 p.2
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun j : Fin (n + 1) ↦ finiteMinBranch L y c j p.1 p.2)
      have hne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀.symm⟩⟩
      constructor
      · rintro rfl
        refine ⟨finiteMinBranch_finiteMinArg L y c p.1 p.2, fun j hj heq ↦ ?_⟩
        have hle : finiteMinArg L y c p.1 p.2 ≤ j := by
          change (if h : S.Nonempty then S.min' h else 0) ≤ j; simp only [hne, ↓reduceDIte]
          exact Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        exact not_lt.mpr hle hj
      · rintro ⟨hi_eq, hj_ne⟩
        change (if h : S.Nonempty then S.min' h else 0) = i; simp only [hne, ↓reduceDIte]
        refine le_antisymm
          (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_eq⟩)) ?_
        by_contra hlt; push Not at hlt
        exact hj_ne _ hlt (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
    rw [hpre]
    exact (measurableSet_eq_fun (hbr_m i) hval_m).inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        (measurableSet_eq_fun (hbr_m j) hval_m).compl)
  have hv_m : ∀ j : Fin (n + 1), Measurable (fun p : ℝ × ℝ ↦ finiteMinBranchVel L y j p.1 p.2) :=
    fun j ↦ (hL1.continuous_deriv le_rfl).measurable.comp
      ((measurable_snd.sub measurable_const).div measurable_fst)
  have heq : (fun p : ℝ × ℝ ↦ finiteMinSol L y c p.1 p.2) =
      fun p ↦ Finset.univ.sum fun j : Fin (n + 1) ↦
        if finiteMinArg L y c p.1 p.2 = j then finiteMinBranchVel L y j p.1 p.2 else 0 := by
    ext p; simp [finiteMinSol_apply]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    Measurable.ite (measurableSet_eq_fun harg_m measurable_const) (hv_m j) measurable_const

lemma hasDerivAt_finiteMinBranch_x {n : ℕ} {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot)
    (y c : Fin (n + 1) → ℝ) (i : Fin (n + 1)) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun z ↦ finiteMinBranch (scalarLegendre f) y c i t z)
      (finiteMinBranchVel (scalarLegendre f) y i t x) x := by
  have hLd := hasDerivAt_scalarLegendre hf1 hfc hTop hBot ((x - y i) / t)
  have hin : HasDerivAt (fun z ↦ (z - y i) / t) (1 / t) x :=
    ((hasDerivAt_id x).sub_const (y i)).div_const t
  have hcomp := ((hLd.comp x hin).const_mul t).const_add (c i)
  have hval : t * (scalarFluxDerivInv f ((x - y i) / t) * (1 / t)) =
      finiteMinBranchVel (scalarLegendre f) y i t x := by
    rw [finiteMinBranchVel_apply, deriv_scalarLegendre hf1 hfc hTop hBot]
    have htne : t ≠ 0 := ht.ne'; field_simp
  exact hval ▸ hcomp

lemma hasDerivAt_finiteMinBranch_t {n : ℕ} {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot)
    (y c : Fin (n + 1) → ℝ) (i : Fin (n + 1)) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ finiteMinBranch (scalarLegendre f) y c i s x)
      (-f (finiteMinBranchVel (scalarLegendre f) y i t x)) t := by
  let L := scalarLegendre f
  have hLd := hasDerivAt_scalarLegendre hf1 hfc hTop hBot ((x - y i) / t)
  have hin : HasDerivAt (fun s ↦ (x - y i) / s) (-(x - y i) / t ^ 2) t := by
    have h := (hasDerivAt_inv ht.ne').const_mul (x - y i)
    convert h using 1
    · ext s; ring
    · ring
  have hmul := ((hasDerivAt_id t).mul (hLd.comp t hin)).const_add (c i)
  have hval : 1 * L ((x - y i) / t) +
      t * (scalarFluxDerivInv f ((x - y i) / t) * (-(x - y i) / t ^ 2)) =
      -f (finiteMinBranchVel L y i t x) := by
    have hconj := mul_deriv_sub_scalarLegendre hf1 hfc hTop hBot ((x - y i) / t)
    rw [deriv_scalarLegendre hf1 hfc hTop hBot] at hconj
    rw [finiteMinBranchVel_apply, deriv_scalarLegendre hf1 hfc hTop hBot]
    have htne : t ≠ 0 := ht.ne'
    have h1 : t * (scalarFluxDerivInv f ((x - y i) / t) * (-(x - y i) / t ^ 2)) =
        -((x - y i) / t * scalarFluxDerivInv f ((x - y i) / t)) := by field_simp
    linarith
  exact hval ▸ hmul

private lemma finiteMinBranch_diff_strictAnti {n : ℕ} {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot)
    {y : Fin (n + 1) → ℝ} (hy : StrictMono y) (c : Fin (n + 1) → ℝ)
    {i j : Fin (n + 1)} (hij : i < j) {t : ℝ} (ht : 0 < t) :
    StrictAnti (fun x ↦ finiteMinBranch (scalarLegendre f) y c j t x -
      finiteMinBranch (scalarLegendre f) y c i t x) := by
  refine strictAnti_of_deriv_neg fun x ↦ ?_
  have hd : HasDerivAt (fun z ↦ finiteMinBranch (scalarLegendre f) y c j t z -
      finiteMinBranch (scalarLegendre f) y c i t z)
      (finiteMinBranchVel (scalarLegendre f) y j t x -
        finiteMinBranchVel (scalarLegendre f) y i t x) x :=
    (hasDerivAt_finiteMinBranch_x hf1 hfc hTop hBot y c j ht x).sub
      (hasDerivAt_finiteMinBranch_x hf1 hfc hTop hBot y c i ht x)
  rw [hd.deriv, finiteMinBranchVel_apply, finiteMinBranchVel_apply,
    deriv_scalarLegendre hf1 hfc hTop hBot, deriv_scalarLegendre hf1 hfc hTop hBot]
  exact sub_neg.mpr (strictMono_scalarFluxDerivInv hf1 hfc hTop hBot
    (div_lt_div_of_pos_right (by linarith [hy hij]) ht))

/-- Left minimum `A_k(t, x) = min_{j ≤ k} V_j(t, x)` for `k : Fin n`. -/
def finiteMinLeftMin {n : ℕ} (L : ℝ → ℝ) (y c : Fin (n + 1) → ℝ) (k : Fin n) (t x : ℝ) : ℝ :=
  (Finset.univ.filter fun j : Fin (n + 1) ↦ j ≤ k.castSucc).inf'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.zero_le _⟩⟩
    (fun j ↦ finiteMinBranch L y c j t x)

/-- Right minimum `B_k(t, x) = min_{j > k} V_j(t, x)` for `k : Fin n`. -/
def finiteMinRightMin {n : ℕ} (L : ℝ → ℝ) (y c : Fin (n + 1) → ℝ) (k : Fin n) (t x : ℝ) : ℝ :=
  (Finset.univ.filter fun j : Fin (n + 1) ↦ k.castSucc < j).inf'
    ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show k.castSucc < Fin.last n by
      rw [Fin.lt_def]; simp [k.isLt]⟩⟩
    (fun j ↦ finiteMinBranch L y c j t x)

private lemma exists_eq_finiteMinLeftMin {n : ℕ} (L : ℝ → ℝ) (y c : Fin (n + 1) → ℝ)
    (k : Fin n) (t x : ℝ) :
    ∃ j : Fin (n + 1), j ≤ k.castSucc ∧
      finiteMinBranch L y c j t x = finiteMinLeftMin L y c k t x := by
  let S := Finset.univ.filter fun j : Fin (n + 1) ↦ j ≤ k.castSucc
  obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf'
    (s := S) ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.zero_le _⟩⟩
    (fun r ↦ finiteMinBranch L y c r t x)
  exact ⟨j, (Finset.mem_filter.mp hj).2, hjeq.symm⟩

private lemma exists_eq_finiteMinRightMin {n : ℕ} (L : ℝ → ℝ) (y c : Fin (n + 1) → ℝ)
    (k : Fin n) (t x : ℝ) :
    ∃ j : Fin (n + 1), k.castSucc < j ∧
      finiteMinBranch L y c j t x = finiteMinRightMin L y c k t x := by
  let S := Finset.univ.filter fun j : Fin (n + 1) ↦ k.castSucc < j
  obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf'
    (s := S) ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show k.castSucc < Fin.last n by
      rw [Fin.lt_def]; simp [k.isLt]⟩⟩
    (fun r ↦ finiteMinBranch L y c r t x)
  exact ⟨j, (Finset.mem_filter.mp hj).2, hjeq.symm⟩

lemma finiteMinLeftMin_le {n : ℕ} (L : ℝ → ℝ) (y c : Fin (n + 1) → ℝ)
    (k : Fin n) (t x : ℝ) {j : Fin (n + 1)} (hj : j ≤ k.castSucc) :
    finiteMinLeftMin L y c k t x ≤ finiteMinBranch L y c j t x :=
  Finset.inf'_le (s := Finset.univ.filter fun r : Fin (n + 1) ↦ r ≤ k.castSucc)
    (fun r ↦ finiteMinBranch L y c r t x) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

lemma finiteMinRightMin_le {n : ℕ} (L : ℝ → ℝ) (y c : Fin (n + 1) → ℝ)
    (k : Fin n) (t x : ℝ) {j : Fin (n + 1)} (hj : k.castSucc < j) :
    finiteMinRightMin L y c k t x ≤ finiteMinBranch L y c j t x :=
  Finset.inf'_le (s := Finset.univ.filter fun r : Fin (n + 1) ↦ k.castSucc < r)
    (fun r ↦ finiteMinBranch L y c r t x) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

private lemma finiteMinRightMin_sub_leftMin_strictAnti {n : ℕ} {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot)
    {y : Fin (n + 1) → ℝ} (hy : StrictMono y) (c : Fin (n + 1) → ℝ) (k : Fin n)
    {t : ℝ} (ht : 0 < t) :
    StrictAnti (fun x ↦ finiteMinRightMin (scalarLegendre f) y c k t x -
      finiteMinLeftMin (scalarLegendre f) y c k t x) := by
  let L := scalarLegendre f
  intro x₁ x₂ hx
  obtain ⟨j₁, hj₁, hj₁_eq⟩ := exists_eq_finiteMinLeftMin L y c k t x₂
  obtain ⟨j₂, hj₂, hj₂_eq⟩ := exists_eq_finiteMinRightMin L y c k t x₁
  have hB2 := finiteMinRightMin_le L y c k t x₂ hj₂
  have hA1 := finiteMinLeftMin_le L y c k t x₁ hj₁
  have hdiff :=
    finiteMinBranch_diff_strictAnti hf1 hfc hTop hBot hy c (lt_of_le_of_lt hj₁ hj₂) ht hx
  dsimp only at hdiff ⊢; linarith

private lemma exists_far_field_bounds_interface {n : ℕ} {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot)
    {y : Fin (n + 1) → ℝ} (hy : StrictMono y) (c : Fin (n + 1) → ℝ) (k : Fin n)
    {t₂ : ℝ} (ht₂ : 0 < t₂) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Ioc 0 t₂,
      0 < finiteMinRightMin (scalarLegendre f) y c k t (-R) -
          finiteMinLeftMin (scalarLegendre f) y c k t (-R) ∧
      finiteMinRightMin (scalarLegendre f) y c k t R -
          finiteMinLeftMin (scalarLegendre f) y c k t R < 0 := by
  let L := scalarLegendre f
  have hL1 : ContDiff ℝ 1 L := contDiff_scalarLegendre hf1 hfc hTop hBot
  have hk_lt : k.castSucc < k.succ := by rw [Fin.lt_def]; simp
  let Δ : ℝ := y k.succ - y k.castSucc
  have hΔ : 0 < Δ := sub_pos.mpr (hy hk_lt)
  let C₀ : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun j ↦ |c j|) + 1
  have hC₀ : 0 ≤ C₀ := by
    have := Finset.le_sup' (fun j ↦ |c j|) (Finset.mem_univ (0 : Fin (n + 1)))
    dsimp only [C₀]; linarith [abs_nonneg (c 0)]
  let B₀ : ℝ := 2 * C₀ / Δ + 1
  have hB₀ : 0 < B₀ := by dsimp only [B₀]; positivity
  let v_lo : ℝ := deriv f (-B₀)
  let v_hi : ℝ := deriv f B₀
  let R : ℝ := max |y 0| |y (Fin.last n)| + t₂ * (|v_lo| + |v_hi| + 1) + 1
  refine ⟨R, by positivity, fun t ⟨ht_pos, ht_le⟩ ↦ ?_⟩
  have hpair : ∀ (x : ℝ) (j₁ j₂ : Fin (n + 1)), j₁ ≤ k.castSucc → k.castSucc < j₂ →
      ∃ ξ' ∈ Ioo ((x - y j₂) / t) ((x - y j₁) / t),
        finiteMinBranch L y c j₂ t x - finiteMinBranch L y c j₁ t x =
          (c j₂ - c j₁) - (y j₂ - y j₁) * deriv L ξ' := fun x j₁ j₂ hj₁ hj₂ ↦ by
    have hv_lt : (x - y j₂) / t < (x - y j₁) / t :=
      div_lt_div_of_pos_right (by linarith [hy (lt_of_le_of_lt hj₁ hj₂)]) ht_pos
    obtain ⟨ξ', hξ'_mem, hξ'_eq⟩ := exists_deriv_eq_slope L hv_lt hL1.continuous.continuousOn
      (fun z _ ↦ (hL1.differentiable one_ne_zero z).differentiableWithinAt)
    refine ⟨ξ', hξ'_mem, ?_⟩
    have htne : t ≠ 0 := ht_pos.ne'
    have hsub : (x - y j₁) / t - (x - y j₂) / t = (y j₂ - y j₁) / t := by ring
    have hden : (x - y j₁) / t - (x - y j₂) / t ≠ 0 := sub_ne_zero.mpr hv_lt.ne'
    have h1 : L ((x - y j₁) / t) - L ((x - y j₂) / t) = deriv L ξ' * ((y j₂ - y j₁) / t) := by
      rw [hξ'_eq, div_mul_eq_mul_div, ← hsub, mul_div_cancel_right₀ _ hden]
    simp only [finiteMinBranch_apply]
    have h2 : t * (L ((x - y j₁) / t) - L ((x - y j₂) / t)) = (y j₂ - y j₁) * deriv L ξ' := by
      rw [h1]; field_simp
    linarith
  have hmono_g := (strictMono_scalarFluxDerivInv hf1 hfc hTop hBot).monotone
  have hc_bd : ∀ j₁ j₂ : Fin (n + 1), |c j₂ - c j₁| ≤ 2 * C₀ := fun j₁ j₂ ↦ by
    have h1 : |c j₁| ≤ C₀ :=
      (Finset.le_sup' (fun j ↦ |c j|) (Finset.mem_univ j₁)).trans (by linarith)
    have h2 : |c j₂| ≤ C₀ :=
      (Finset.le_sup' (fun j ↦ |c j|) (Finset.mem_univ j₂)).trans (by linarith)
    exact (abs_sub _ _).trans (by linarith)
  have hgap : ∀ {j₁ j₂ : Fin (n + 1)}, j₁ ≤ k.castSucc → k.castSucc < j₂ → Δ ≤ y j₂ - y j₁ := by
    intro j₁ j₂ hj₁ hj₂
    have h1 := hy.monotone hj₁
    have h2 := hy.monotone (show k.succ ≤ j₂ by
      rw [Fin.le_def]; rw [Fin.lt_def] at hj₂; simp only [Fin.val_castSucc] at hj₂
      simp only [Fin.val_succ]; omega)
    dsimp only [Δ]; linarith
  have hΔB : Δ * B₀ = 2 * C₀ + Δ := by dsimp only [B₀]; field_simp
  constructor
  · obtain ⟨j₁, hj₁, hj₁_eq⟩ := exists_eq_finiteMinLeftMin L y c k t (-R)
    obtain ⟨j₂, hj₂, hj₂_eq⟩ := exists_eq_finiteMinRightMin L y c k t (-R)
    obtain ⟨ξ', hξ'_mem, hξ'_eq⟩ := hpair (-R) j₁ j₂ hj₁ hj₂
    have hξ'_le : ξ' ≤ v_lo := hξ'_mem.2.le.trans <| (div_le_iff₀ ht_pos).mpr <| by
      have h2 : -|y 0| ≤ y j₁ := (neg_abs_le _).trans (hy.monotone (Fin.zero_le j₁))
      have h3 : |y 0| ≤ max |y 0| |y (Fin.last n)| := le_max_left _ _
      have h4 : -|v_lo| ≤ v_lo := neg_abs_le _
      have h5 : t * |v_lo| ≤ t₂ * (|v_lo| + |v_hi| + 1) := by
        nlinarith [abs_nonneg v_lo, abs_nonneg v_hi]
      dsimp only [R]; nlinarith
    have hL'_le : deriv L ξ' ≤ -B₀ := by
      rw [deriv_scalarLegendre hf1 hfc hTop hBot, ← scalarFluxDerivInv_deriv hf1 hfc (-B₀)]
      exact hmono_g hξ'_le
    have hy_gap := hgap hj₁ hj₂
    rw [← hj₁_eq, ← hj₂_eq, hξ'_eq]; nlinarith [(abs_le.mp (hc_bd j₁ j₂)).1]
  · obtain ⟨j₁, hj₁, hj₁_eq⟩ := exists_eq_finiteMinLeftMin L y c k t R
    obtain ⟨j₂, hj₂, hj₂_eq⟩ := exists_eq_finiteMinRightMin L y c k t R
    obtain ⟨ξ', hξ'_mem, hξ'_eq⟩ := hpair R j₁ j₂ hj₁ hj₂
    have hξ'_ge : v_hi ≤ ξ' := ((le_div_iff₀ ht_pos).mpr <| by
      have h2 : y j₂ ≤ |y (Fin.last n)| := (hy.monotone (Fin.le_last j₂)).trans (le_abs_self _)
      have h3 : |y (Fin.last n)| ≤ max |y 0| |y (Fin.last n)| := le_max_right _ _
      have h4 : v_hi ≤ |v_hi| := le_abs_self _
      have h5 : t * |v_hi| ≤ t₂ * (|v_lo| + |v_hi| + 1) := by
        nlinarith [abs_nonneg v_lo, abs_nonneg v_hi]
      dsimp only [R]; nlinarith).trans hξ'_mem.1.le
    have hL'_ge : B₀ ≤ deriv L ξ' := by
      rw [deriv_scalarLegendre hf1 hfc hTop hBot, ← scalarFluxDerivInv_deriv hf1 hfc B₀]
      exact hmono_g hξ'_ge
    have hy_gap := hgap hj₁ hj₂
    rw [← hj₁_eq, ← hj₂_eq, hξ'_eq]; nlinarith [(abs_le.mp (hc_bd j₁ j₂)).2]

lemma existsUnique_finiteMinInterface {n : ℕ} {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot)
    {y : Fin (n + 1) → ℝ} (hy : StrictMono y) (c : Fin (n + 1) → ℝ) (k : Fin n)
    {t : ℝ} (ht : 0 < t) :
    ∃! x : ℝ, finiteMinRightMin (scalarLegendre f) y c k t x =
      finiteMinLeftMin (scalarLegendre f) y c k t x := by
  let L := scalarLegendre f
  have hL1 : ContDiff ℝ 1 L := contDiff_scalarLegendre hf1 hfc hTop hBot
  let F : ℝ → ℝ := fun x ↦ finiteMinRightMin L y c k t x - finiteMinLeftMin L y c k t x
  have hF_anti : StrictAnti F :=
    finiteMinRightMin_sub_leftMin_strictAnti hf1 hfc hTop hBot hy c k ht
  have hF_cont : Continuous F := by
    have hbr : ∀ j : Fin (n + 1), Continuous (fun x ↦ finiteMinBranch L y c j t x) := fun j ↦
      continuous_const.add (continuous_const.mul (hL1.continuous.comp (by fun_prop)))
    have hinf : ∀ (s : Finset (Fin (n + 1))) (hs : s.Nonempty),
        Continuous (fun x ↦ s.inf' hs (fun j ↦ finiteMinBranch L y c j t x)) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
      | @insert a s' ha ih =>
        intro hs
        by_cases hs' : s'.Nonempty
        · simp_rw [Finset.inf'_insert hs']; exact (hbr a).min (ih hs')
        · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs'; simpa using hbr a
    exact (hinf _ _).sub (hinf _ _)
  obtain ⟨R, hR, hbd⟩ := exists_far_field_bounds_interface hf1 hfc hTop hBot hy c k ht
  obtain ⟨hpos, hneg⟩ := hbd t ⟨ht, le_rfl⟩
  obtain ⟨x₀, _, hx₀⟩ := intermediate_value_Icc' (by linarith : -R ≤ R)
    hF_cont.continuousOn ⟨hneg.le, hpos.le⟩
  exact ⟨x₀, sub_eq_zero.mp hx₀, fun x hx ↦ hF_anti.injective ((sub_eq_zero.mpr hx).trans hx₀.symm)⟩

/-- The `k`-th dividing interface `x_k(t)` where `min_{j > k} V_j(t, x) = min_{j ≤ k} V_j(t, x)`. -/
def finiteMinInterface {n : ℕ} {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot)
    {y : Fin (n + 1) → ℝ} (hy : StrictMono y) (c : Fin (n + 1) → ℝ) (k : Fin n) (t : ℝ) : ℝ :=
  if ht : 0 < t then
    Classical.choose (existsUnique_finiteMinInterface hf1 hfc hTop hBot hy c k ht)
  else 0

lemma finiteMinInterface_spec {n : ℕ} {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot)
    {y : Fin (n + 1) → ℝ} (hy : StrictMono y) (c : Fin (n + 1) → ℝ) (k : Fin n)
    {t : ℝ} (ht : 0 < t) :
    finiteMinRightMin (scalarLegendre f) y c k t
        (finiteMinInterface hf1 hfc hTop hBot hy c k t) =
      finiteMinLeftMin (scalarLegendre f) y c k t
        (finiteMinInterface hf1 hfc hTop hBot hy c k t) := by
  rw [finiteMinInterface]; simp only [ht, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_finiteMinInterface hf1 hfc hTop hBot hy c k ht)).1

lemma finiteMinInterface_mono {n : ℕ} {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot)
    {y : Fin (n + 1) → ℝ} (hy : StrictMono y) (c : Fin (n + 1) → ℝ) {t : ℝ} (ht : 0 < t)
    {k₁ k₂ : Fin n} (hk : k₁ ≤ k₂) :
    finiteMinInterface hf1 hfc hTop hBot hy c k₁ t ≤
      finiteMinInterface hf1 hfc hTop hBot hy c k₂ t := by
  let L := scalarLegendre f
  let x₁ := finiteMinInterface hf1 hfc hTop hBot hy c k₁ t
  have hk_cast : k₁.castSucc ≤ k₂.castSucc := by
    rw [Fin.le_def]; rw [Fin.le_def] at hk; exact hk
  have hA : finiteMinLeftMin L y c k₂ t x₁ ≤ finiteMinLeftMin L y c k₁ t x₁ :=
    Finset.le_inf' _ _ fun j hj ↦ finiteMinLeftMin_le L y c k₂ t x₁
      ((Finset.mem_filter.mp hj).2.trans hk_cast)
  have hB : finiteMinRightMin L y c k₁ t x₁ ≤ finiteMinRightMin L y c k₂ t x₁ :=
    Finset.le_inf' _ _ fun j hj ↦ finiteMinRightMin_le L y c k₁ t x₁
      (lt_of_le_of_lt hk_cast (Finset.mem_filter.mp hj).2)
  have heq1 := finiteMinInterface_spec hf1 hfc hTop hBot hy c k₁ ht
  have heq2 := finiteMinInterface_spec hf1 hfc hTop hBot hy c k₂ ht
  by_contra hlt
  push Not at hlt
  have hanti := finiteMinRightMin_sub_leftMin_strictAnti hf1 hfc hTop hBot hy c k₂ ht hlt
  dsimp only at hanti
  linarith

/-- Every dividing interface `x_k(t)` is Lipschitz continuous on any compact `[t₁, t₂] ⊂ (0, ∞)`. -/
theorem finiteMinInterface_lipschitzOn {n : ℕ} {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot)
    {y : Fin (n + 1) → ℝ} (hy : StrictMono y) (c : Fin (n + 1) → ℝ) (k : Fin n)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht12 : t₁ ≤ t₂) :
    ∃ K : NNReal, LipschitzOnWith K (finiteMinInterface hf1 hfc hTop hBot hy c k) (Icc t₁ t₂) := by
  let L := scalarLegendre f
  have hL1 : ContDiff ℝ 1 L := contDiff_scalarLegendre hf1 hfc hTop hBot
  let xk := finiteMinInterface hf1 hfc hTop hBot hy c k
  obtain ⟨R, hR, hbd⟩ :=
    exists_far_field_bounds_interface hf1 hfc hTop hBot hy c k (ht₁.trans_le ht12)
  have hR_bound : ∀ t ∈ Icc t₁ t₂, xk t ∈ Icc (-R) R := fun t ht ↦ by
    have ht_pos : 0 < t := ht₁.trans_le ht.1
    have hanti := finiteMinRightMin_sub_leftMin_strictAnti hf1 hfc hTop hBot hy c k ht_pos
    have hspec := finiteMinInterface_spec hf1 hfc hTop hBot hy c k ht_pos
    obtain ⟨hpos, hneg⟩ := hbd t ⟨ht_pos, ht.2⟩
    constructor
    · by_contra hlt; push Not at hlt; have := hanti hlt; dsimp only at this; linarith
    · by_contra hgt; push Not at hgt; have := hanti hgt; dsimp only at this; linarith
  let Kset : Set (ℝ × ℝ) := Icc t₁ t₂ ×ˢ Icc (-R) R
  have hK_comp : IsCompact Kset := isCompact_Icc.prod isCompact_Icc
  have hK_ne : Kset.Nonempty := ⟨(t₁, 0), ⟨le_rfl, ht12⟩, ⟨by linarith, hR.le⟩⟩
  have hgap_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      finiteMinBranchVel L y k.castSucc p.1 p.2 - finiteMinBranchVel L y k.succ p.1 p.2) Kset := by
    have hv : ∀ j : Fin (n + 1), ContinuousOn (fun p : ℝ × ℝ ↦
        finiteMinBranchVel L y j p.1 p.2) Kset := fun j ↦
      (hL1.continuous_deriv le_rfl).comp_continuousOn (ContinuousOn.div
        (continuousOn_snd.sub continuousOn_const) continuousOn_fst
        fun p hp ↦ (ht₁.trans_le hp.1.1).ne')
    exact (hv k.castSucc).sub (hv k.succ)
  obtain ⟨p₀, hp₀, hp₀_min⟩ := hK_comp.exists_isMinOn hK_ne hgap_cont
  let c₀ : ℝ := finiteMinBranchVel L y k.castSucc p₀.1 p₀.2 -
    finiteMinBranchVel L y k.succ p₀.1 p₀.2
  have hc₀ : 0 < c₀ := by
    dsimp only [c₀]
    rw [finiteMinBranchVel_apply, finiteMinBranchVel_apply,
      deriv_scalarLegendre hf1 hfc hTop hBot, deriv_scalarLegendre hf1 hfc hTop hBot]
    have hk_lt : k.castSucc < k.succ := by rw [Fin.lt_def]; simp
    have hlt : (p₀.2 - y k.succ) / p₀.1 < (p₀.2 - y k.castSucc) / p₀.1 :=
      div_lt_div_of_pos_right (by linarith [hy hk_lt]) (ht₁.trans_le hp₀.1.1)
    exact sub_pos.mpr (strictMono_scalarFluxDerivInv hf1 hfc hTop hBot hlt)
  have hex_bd : ∀ j : Fin (n + 1), ∃ Mj : ℝ, ∀ p ∈ Kset,
      |f (finiteMinBranchVel L y j p.1 p.2)| ≤ Mj := fun j ↦
    hK_comp.exists_bound_of_continuousOn
      (hf1.continuous.comp_continuousOn ((hL1.continuous_deriv le_rfl).comp_continuousOn
        (ContinuousOn.div (continuousOn_snd.sub continuousOn_const) continuousOn_fst
          fun p hp ↦ (ht₁.trans_le hp.1.1).ne')))
  choose Mj hMj using hex_bd
  let C₁ : ℝ := max (Finset.univ.sup' Finset.univ_nonempty Mj) 0
  have hC₁_nn : 0 ≤ C₁ := le_max_right _ _
  have hbranch_t_lip : ∀ (j : Fin (n + 1)) (x : ℝ), x ∈ Icc (-R) R →
      ∀ s ∈ Icc t₁ t₂, ∀ t ∈ Icc t₁ t₂,
        |finiteMinBranch L y c j s x - finiteMinBranch L y c j t x| ≤ C₁ * |s - t| := by
    intro j x hx s hs t ht
    have hdiff : ∀ u ∈ Icc t₁ t₂,
        HasDerivAt (fun τ ↦ finiteMinBranch L y c j τ x)
          (-f (finiteMinBranchVel L y j u x)) u := fun u hu ↦
      hasDerivAt_finiteMinBranch_t hf1 hfc hTop hBot y c j (ht₁.trans_le hu.1) x
    have hbd_d : ∀ u ∈ Icc t₁ t₂, ‖deriv (fun τ ↦ finiteMinBranch L y c j τ x) u‖ ≤ C₁ := by
      intro u hu
      rw [(hdiff u hu).deriv, Real.norm_eq_abs, abs_neg]
      exact (hMj j (u, x) ⟨hu, hx⟩).trans
        ((Finset.le_sup' Mj (Finset.mem_univ j)).trans (le_max_left _ _))
    simpa [Real.norm_eq_abs] using (convex_Icc t₁ t₂).norm_image_sub_le_of_norm_deriv_le
      (fun u hu ↦ (hdiff u hu).differentiableAt) hbd_d ht hs
  have hF_t_lip : ∀ x ∈ Icc (-R) R, ∀ s ∈ Icc t₁ t₂, ∀ t ∈ Icc t₁ t₂,
      |(finiteMinRightMin L y c k s x - finiteMinLeftMin L y c k s x) -
        (finiteMinRightMin L y c k t x - finiteMinLeftMin L y c k t x)| ≤ 2 * C₁ * |s - t| := by
    intro x hx s hs t ht
    have hinf_lip : ∀ (S : Finset (Fin (n + 1))) (hS : S.Nonempty),
        |S.inf' hS (fun j ↦ finiteMinBranch L y c j s x) -
          S.inf' hS (fun j ↦ finiteMinBranch L y c j t x)| ≤ C₁ * |s - t| := fun S hS ↦ by
      obtain ⟨j₁, hj₁, hj₁_eq⟩ := Finset.exists_mem_eq_inf' hS (fun j ↦ finiteMinBranch L y c j s x)
      obtain ⟨j₂, hj₂, hj₂_eq⟩ := Finset.exists_mem_eq_inf' hS (fun j ↦ finiteMinBranch L y c j t x)
      rw [abs_le]
      exact ⟨by linarith [Finset.inf'_le (fun j ↦ finiteMinBranch L y c j t x) hj₁,
          (abs_le.mp (hbranch_t_lip j₁ x hx s hs t ht)).1],
        by linarith [Finset.inf'_le (fun j ↦ finiteMinBranch L y c j s x) hj₂,
          (abs_le.mp (hbranch_t_lip j₂ x hx s hs t ht)).2]⟩
    have h1 := hinf_lip (Finset.univ.filter fun j : Fin (n + 1) ↦ k.castSucc < j)
      ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show k.castSucc < Fin.last n by
        rw [Fin.lt_def]; simp [k.isLt]⟩⟩
    have h2 := hinf_lip (Finset.univ.filter fun j : Fin (n + 1) ↦ j ≤ k.castSucc)
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.zero_le _⟩⟩
    rw [show (finiteMinRightMin L y c k s x - finiteMinLeftMin L y c k s x) -
        (finiteMinRightMin L y c k t x - finiteMinLeftMin L y c k t x) =
        (finiteMinRightMin L y c k s x - finiteMinRightMin L y c k t x) -
        (finiteMinLeftMin L y c k s x - finiteMinLeftMin L y c k t x) by ring]
    exact (abs_sub _ _).trans (by dsimp only [finiteMinRightMin, finiteMinLeftMin]; linarith)
  have hF_x_lb : ∀ t ∈ Icc t₁ t₂, ∀ x₁ x₂ : ℝ, x₁ ∈ Icc (-R) R → x₂ ∈ Icc (-R) R → x₁ ≤ x₂ →
      c₀ * (x₂ - x₁) ≤ (finiteMinRightMin L y c k t x₁ - finiteMinLeftMin L y c k t x₁) -
        (finiteMinRightMin L y c k t x₂ - finiteMinLeftMin L y c k t x₂) := by
    intro t ht x₁ x₂ hx₁ hx₂ hx12
    rcases eq_or_lt_of_le hx12 with rfl | hlt
    · simp
    · obtain ⟨j₁, hj₁, hj₁_eq⟩ := exists_eq_finiteMinLeftMin L y c k t x₂
      obtain ⟨j₂, hj₂, hj₂_eq⟩ := exists_eq_finiteMinRightMin L y c k t x₁
      have hB2 := finiteMinRightMin_le L y c k t x₂ hj₂
      have hA1 := finiteMinLeftMin_le L y c k t x₁ hj₁
      have ht_pos : 0 < t := ht₁.trans_le ht.1
      have hdiff_d : ∀ z : ℝ, HasDerivAt
          (fun w ↦ finiteMinBranch L y c j₁ t w - finiteMinBranch L y c j₂ t w)
          (finiteMinBranchVel L y j₁ t z - finiteMinBranchVel L y j₂ t z) z := fun z ↦
        (hasDerivAt_finiteMinBranch_x hf1 hfc hTop hBot y c j₁ ht_pos z).sub
          (hasDerivAt_finiteMinBranch_x hf1 hfc hTop hBot y c j₂ ht_pos z)
      have hcont_d : Continuous
          (fun w ↦ finiteMinBranch L y c j₁ t w - finiteMinBranch L y c j₂ t w) :=
        Differentiable.continuous fun z ↦ (hdiff_d z).differentiableAt
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope
        (fun w ↦ finiteMinBranch L y c j₁ t w - finiteMinBranch L y c j₂ t w) hlt
        hcont_d.continuousOn (fun z _ ↦ (hdiff_d z).differentiableAt.differentiableWithinAt)
      have hξ_I : ξ ∈ Icc (-R) R := ⟨hx₁.1.trans hξ_mem.1.le, hξ_mem.2.le.trans hx₂.2⟩
      have hmono_g := (strictMono_scalarFluxDerivInv hf1 hfc hTop hBot).monotone
      have hv1 : finiteMinBranchVel L y k.castSucc t ξ ≤ finiteMinBranchVel L y j₁ t ξ := by
        rw [finiteMinBranchVel_apply, finiteMinBranchVel_apply,
          deriv_scalarLegendre hf1 hfc hTop hBot, deriv_scalarLegendre hf1 hfc hTop hBot]
        exact hmono_g (div_le_div_of_nonneg_right (by linarith [hy.monotone hj₁]) ht_pos.le)
      have hv2 : finiteMinBranchVel L y j₂ t ξ ≤ finiteMinBranchVel L y k.succ t ξ := by
        rw [finiteMinBranchVel_apply, finiteMinBranchVel_apply,
          deriv_scalarLegendre hf1 hfc hTop hBot, deriv_scalarLegendre hf1 hfc hTop hBot]
        have hj₂' : k.succ ≤ j₂ := by
          rw [Fin.le_def]; rw [Fin.lt_def] at hj₂
          simp only [Fin.val_castSucc] at hj₂; simp only [Fin.val_succ]; omega
        exact hmono_g (div_le_div_of_nonneg_right (by linarith [hy.monotone hj₂']) ht_pos.le)
      have hc₀_le : c₀ ≤ finiteMinBranchVel L y j₁ t ξ - finiteMinBranchVel L y j₂ t ξ := by
        have hmin : c₀ ≤ finiteMinBranchVel L y k.castSucc t ξ -
            finiteMinBranchVel L y k.succ t ξ := hp₀_min (show (t, ξ) ∈ Kset from ⟨ht, hξ_I⟩)
        linarith
      rw [(hdiff_d ξ).deriv, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hξ_eq; nlinarith
  refine ⟨⟨2 * C₁ / c₀, div_nonneg (by linarith) hc₀.le⟩,
    LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq]; change |xk s - xk t| ≤ (2 * C₁ / c₀) * |s - t|
  have hxs := hR_bound s hs; have hxt := hR_bound t ht
  have hspec_s' : finiteMinRightMin L y c k s (xk s) - finiteMinLeftMin L y c k s (xk s) = 0 :=
    sub_eq_zero.mpr (finiteMinInterface_spec hf1 hfc hTop hBot hy c k (ht₁.trans_le hs.1))
  have hspec_t' : finiteMinRightMin L y c k t (xk t) - finiteMinLeftMin L y c k t (xk t) = 0 :=
    sub_eq_zero.mpr (finiteMinInterface_spec hf1 hfc hTop hBot hy c k (ht₁.trans_le ht.1))
  have hmain : c₀ * |xk s - xk t| ≤ 2 * C₁ * |s - t| := by
    have h2 := hF_t_lip (xk s) hxs s hs t ht
    rw [hspec_s', zero_sub, abs_neg] at h2
    rcases le_total (xk s) (xk t) with hst | hts
    · rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
      have h1 := hF_x_lb t ht (xk s) (xk t) hxs hxt hst
      rw [hspec_t', sub_zero] at h1; linarith [(abs_le.mp h2).2]
    · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
      have h1 := hF_x_lb t ht (xk t) (xk s) hxt hxs hts
      rw [hspec_t', zero_sub] at h1; linarith [(abs_le.mp h2).1]
  rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]; linarith

lemma finiteMinArg_eq_on_open_interval {n : ℕ} {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot)
    {y : Fin (n + 1) → ℝ} (hy : StrictMono y) (c : Fin (n + 1) → ℝ)
    {t x : ℝ} (ht : 0 < t) (i : Fin (n + 1))
    (hleft : ∀ (k : Fin n), k.succ = i → finiteMinInterface hf1 hfc hTop hBot hy c k t < x)
    (hright : ∀ (k : Fin n), k.castSucc = i → x < finiteMinInterface hf1 hfc hTop hBot hy c k t) :
    finiteMinArg (scalarLegendre f) y c t x = i := by
  let L := scalarLegendre f; set m := finiteMinArg L y c t x
  have hm_eq : finiteMinBranch L y c m t x = finiteMinValue L y c t x :=
    finiteMinBranch_finiteMinArg L y c t x
  rcases lt_trichotomy m i with hlt | heq | hgt
  · exfalso
    have hi_pos : 0 < i.val := by rw [Fin.lt_def] at hlt; omega
    let k : Fin n := ⟨i.val - 1, by omega⟩
    have hk_succ : k.succ = i := by ext; dsimp only [k]; simp only [Fin.val_succ]; omega
    have hanti := finiteMinRightMin_sub_leftMin_strictAnti hf1 hfc hTop hBot hy c k ht
      (hleft k hk_succ)
    have hspec := finiteMinInterface_spec hf1 hfc hTop hBot hy c k ht
    have h1 : finiteMinLeftMin L y c k t x ≤ finiteMinBranch L y c m t x :=
      finiteMinLeftMin_le L y c k t x (by
        rw [Fin.le_def]; rw [Fin.lt_def] at hlt
        simp only [Fin.val_castSucc]; dsimp only [k]; omega)
    obtain ⟨j₂, _, hj₂_eq⟩ := exists_eq_finiteMinRightMin L y c k t x
    have h2 : finiteMinValue L y c t x ≤ finiteMinRightMin L y c k t x := by
      rw [← hj₂_eq, finiteMinValue_def]; exact Finset.inf'_le _ (Finset.mem_univ j₂)
    dsimp only at hanti; linarith
  · exact heq
  · exfalso
    have hi_lt : i.val < n := by rw [Fin.lt_def] at hgt; omega
    let k : Fin n := ⟨i.val, hi_lt⟩
    have hk_cast : k.castSucc = i := by ext; rfl
    have hanti := finiteMinRightMin_sub_leftMin_strictAnti hf1 hfc hTop hBot hy c k ht
      (hright k hk_cast)
    have hspec := finiteMinInterface_spec hf1 hfc hTop hBot hy c k ht
    have h1 : finiteMinRightMin L y c k t x ≤ finiteMinBranch L y c m t x :=
      finiteMinRightMin_le L y c k t x (by rw [hk_cast]; exact hgt)
    obtain ⟨j₁, _, hj₁_eq⟩ := exists_eq_finiteMinLeftMin L y c k t x
    have h2 : finiteMinValue L y c t x ≤ finiteMinLeftMin L y c k t x := by
      rw [← hj₁_eq, finiteMinValue_def]; exact Finset.inf'_le _ (Finset.mem_univ j₁)
    dsimp only at hanti; linarith

lemma finiteMinLeftMin_eq_branch_of_prev_lt {n : ℕ} {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot)
    {y : Fin (n + 1) → ℝ} (hy : StrictMono y) (c : Fin (n + 1) → ℝ)
    {t : ℝ} (ht : 0 < t) (p : Fin n)
    (hprev : ∀ (p' : Fin n), p'.val + 1 = p.val →
      finiteMinInterface hf1 hfc hTop hBot hy c p' t <
        finiteMinInterface hf1 hfc hTop hBot hy c p t) :
    finiteMinLeftMin (scalarLegendre f) y c p t (finiteMinInterface hf1 hfc hTop hBot hy c p t) =
      finiteMinBranch (scalarLegendre f) y c p.castSucc t
        (finiteMinInterface hf1 hfc hTop hBot hy c p t) := by
  let L := scalarLegendre f; let xp := finiteMinInterface hf1 hfc hTop hBot hy c p t
  refine le_antisymm (finiteMinLeftMin_le L y c p t xp le_rfl) ?_
  obtain ⟨j, hj_le, hj_eq⟩ := exists_eq_finiteMinLeftMin L y c p t xp
  rcases eq_or_lt_of_le hj_le with rfl | hlt
  · exact hj_eq.le
  · exfalso
    have hp_pos : 0 < p.val := by rw [Fin.lt_def] at hlt; simp only [Fin.val_castSucc] at hlt; omega
    let p' : Fin n := ⟨p.val - 1, by omega⟩
    have hanti := finiteMinRightMin_sub_leftMin_strictAnti hf1 hfc hTop hBot hy c p' ht
      (hprev p' (by dsimp only [p']; omega))
    have hspec' := finiteMinInterface_spec hf1 hfc hTop hBot hy c p' ht
    have hspec := finiteMinInterface_spec hf1 hfc hTop hBot hy c p ht
    have hA' : finiteMinLeftMin L y c p' t xp ≤ finiteMinBranch L y c j t xp :=
      finiteMinLeftMin_le L y c p' t xp (by
        rw [Fin.le_def]; rw [Fin.lt_def] at hlt
        simp only [Fin.val_castSucc] at hlt ⊢; dsimp only [p']; omega)
    have hB' : finiteMinLeftMin L y c p t xp ≤ finiteMinRightMin L y c p' t xp := by
      refine Finset.le_inf' _ _ fun r hr ↦ ?_
      have hr_gt : p'.castSucc < r := (Finset.mem_filter.mp hr).2
      have hpr : p.castSucc ≤ r := by
        rw [Fin.le_def]; rw [Fin.lt_def] at hr_gt
        simp only [Fin.val_castSucc] at hr_gt ⊢; dsimp only [p'] at hr_gt; omega
      rcases eq_or_lt_of_le hpr with rfl | hrp
      · exact finiteMinLeftMin_le L y c p t xp le_rfl
      · rw [← hspec]; exact finiteMinRightMin_le L y c p t xp hrp
    dsimp only at hanti; linarith

lemma finiteMinRightMin_eq_branch_of_lt_next {n : ℕ} {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot)
    {y : Fin (n + 1) → ℝ} (hy : StrictMono y) (c : Fin (n + 1) → ℝ)
    {t : ℝ} (ht : 0 < t) (q : Fin n)
    (hnext : ∀ (q' : Fin n), q.val + 1 = q'.val →
      finiteMinInterface hf1 hfc hTop hBot hy c q t <
        finiteMinInterface hf1 hfc hTop hBot hy c q' t) :
    finiteMinRightMin (scalarLegendre f) y c q t (finiteMinInterface hf1 hfc hTop hBot hy c q t) =
      finiteMinBranch (scalarLegendre f) y c q.succ t
        (finiteMinInterface hf1 hfc hTop hBot hy c q t) := by
  let L := scalarLegendre f; let xq := finiteMinInterface hf1 hfc hTop hBot hy c q t
  have hq_lt : q.castSucc < q.succ := by rw [Fin.lt_def]; simp
  refine le_antisymm (finiteMinRightMin_le L y c q t xq hq_lt) ?_
  obtain ⟨j, hj_gt, hj_eq⟩ := exists_eq_finiteMinRightMin L y c q t xq
  have hj_ge : q.succ ≤ j := by
    rw [Fin.le_def]; rw [Fin.lt_def] at hj_gt
    simp only [Fin.val_castSucc] at hj_gt; simp only [Fin.val_succ]; omega
  rcases eq_or_lt_of_le hj_ge with rfl | hgt
  · exact hj_eq.le
  · exfalso
    have hq1_lt : q.val + 1 < n := by rw [Fin.lt_def] at hgt; simp only [Fin.val_succ] at hgt; omega
    let q' : Fin n := ⟨q.val + 1, hq1_lt⟩
    have hanti := finiteMinRightMin_sub_leftMin_strictAnti hf1 hfc hTop hBot hy c q' ht
      (hnext q' rfl)
    have hspec' := finiteMinInterface_spec hf1 hfc hTop hBot hy c q' ht
    have hspec := finiteMinInterface_spec hf1 hfc hTop hBot hy c q ht
    have hB' : finiteMinRightMin L y c q' t xq ≤ finiteMinBranch L y c j t xq :=
      finiteMinRightMin_le L y c q' t xq (by
        rw [Fin.lt_def]; rw [Fin.lt_def] at hgt
        simp only [Fin.val_succ] at hgt; simp only [Fin.val_castSucc]; dsimp only [q']; omega)
    have hA' : finiteMinRightMin L y c q t xq ≤ finiteMinLeftMin L y c q' t xq := by
      refine Finset.le_inf' _ _ fun r hr ↦ ?_
      have hr_le : r ≤ q'.castSucc := (Finset.mem_filter.mp hr).2
      have hrq : r ≤ q.succ := by
        rw [Fin.le_def]; rw [Fin.le_def] at hr_le
        simp only [Fin.val_castSucc] at hr_le; dsimp only [q'] at hr_le
        simp only [Fin.val_succ]; omega
      rcases eq_or_lt_of_le hrq with rfl | hrq'
      · exact finiteMinRightMin_le L y c q t xq hq_lt
      · rw [hspec]
        exact finiteMinLeftMin_le L y c q t xq (by
          rw [Fin.le_def]; rw [Fin.lt_def] at hrq'
          simp only [Fin.val_succ] at hrq'; simp only [Fin.val_castSucc]; omega)
    dsimp only at hanti; linarith

end FiniteMin

end TauCeti.PDE
