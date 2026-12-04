module

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.ODE.GlobalSolution

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dini Converse Lyapunov Theory for Globally Exponentially Stable Parameterized ODEs

This module develops extended-real upper-right Dini calculus for squared tracking errors, Dini
monotonicity, dissipation, and local asymptotic stability criteria, and a constructive
finite-horizon converse Lyapunov theorem for uniformly globally exponentially stable parameterized
ordinary differential equations $\dot{x} = p(x, u)$ on real Banach spaces:

1. **Upper-right Dini calculus and stability criteria**:
   `Real.upperRightDini_half_norm_sub_sq_le`, `ODE.antitoneOn_Ici_of_upperRightDini_nonpos`,
   `ODE.antitoneOn_Icc_of_upperRightDini_nonpos`, `ODE.eq_zero_of_upperRightDini_le_neg`, and
   `ODE.isAsympStableOn_of_upperRightDini_strict`.
2. **Constructive Dini converse Lyapunov theorem on real Banach spaces**:
   `ODE.converseHorizon`, `ODE.converseLowerConst`, `ODE.converseUpperConst`,
   `ODE.converseLipConst`, and `ODE.converseLyapunov`, with `ODE.converseLyapunov_sandwich`,
   `ODE.abs_converseLyapunov_sub_le`, `ODE.continuous_converseLyapunov`, and
   `ODE.upperRightDini_converseLyapunov_le`.
3. **Concrete active and sharpness witnesses**:
   `ODE.converseLyapunov_linear_damping_witness` and `ODE.not_converseLyapunov_zero_field_witness`.

## Main declarations

* `Real.upperRightDini_half_norm_sub_sq_le`
* `ODE.antitoneOn_Ici_of_upperRightDini_nonpos`, `ODE.antitoneOn_Icc_of_upperRightDini_nonpos`,
  `ODE.eq_zero_of_upperRightDini_le_neg`, `ODE.isAsympStableOn_of_upperRightDini_strict`
* `ODE.converseHorizon`, `ODE.converseLowerConst`, `ODE.converseUpperConst`,
  `ODE.converseLipConst`, `ODE.converseLyapunov`
* `ODE.converseLyapunov_sandwich`, `ODE.abs_converseLyapunov_sub_le`,
  `ODE.continuous_converseLyapunov`, `ODE.upperRightDini_converseLyapunov_le`
* `ODE.converseLyapunov_linear_damping_witness`, `ODE.not_converseLyapunov_zero_field_witness`
-/

@[expose] public section

open Filter Function Metric MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

/-! ## 1. Extended-Real Dini Calculus and Stability Criteria -/

namespace Real

private lemma upperRightDini_le_of_eventually_le_tendsto {f g : ℝ → ℝ} {t L B : ℝ}
    (hle : ∀ᶠ s in 𝓝[>] t, slope f t s ≤ g s) (hg : Tendsto g (𝓝[>] t) (𝓝 L)) (hLB : L ≤ B) :
    Real.upperRightDini f t ≤ (B : EReal) :=
  (Filter.limsup_le_limsup (hle.mono fun _ hs ↦ EReal.coe_le_coe_iff.mpr hs)
    (by isBoundedDefault) (by isBoundedDefault)).trans <|
    (EReal.tendsto_coe.mpr hg).limsup_eq.trans_le (EReal.coe_le_coe_iff.mpr hLB)

/-- **Upper-right Dini bound for half-squared tracking errors**: if `a : ℝ → F` and `c : ℝ → E`
have right-hand derivatives `a'` and `c'` at `t`, and `g : E → F` is `L`-Lipschitz (`0 ≤ L`), then
`upperRightDini (fun s ↦ (1 / 2) * ‖a s - g (c s)‖ ^ 2) t` is bounded above by
`⟪a t - g (c t), a'⟫_ℝ + L * ‖a t - g (c t)‖ * ‖c'‖`. -/
theorem upperRightDini_half_norm_sub_sq_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {a : ℝ → F} {c : ℝ → E} {g : E → F}
    {a' : F} {c' : E} {L t : ℝ} (hL : 0 ≤ L) (hg : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (ha : HasDerivWithinAt a a' (Ici t) t) (hc : HasDerivWithinAt c c' (Ici t) t) :
    upperRightDini (fun s ↦ (1 / 2 : ℝ) * ‖a s - g (c s)‖ ^ 2) t ≤
      ((⟪a t - g (c t), a'⟫_ℝ + L * ‖a t - g (c t)‖ * ‖c'‖ : ℝ) : EReal) := by
  let φ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖a s - g (c t)‖ ^ 2
  have hφ_d : HasDerivWithinAt φ ⟪a t - g (c t), a'⟫_ℝ (Ici t) t :=
    (((ODE.hasDerivWithinAt_norm_sq (ha.sub_const (g (c t)))).const_mul (1 / 2 : ℝ)).congr_deriv
      (by ring))
  have hsub : Ioi t ⊆ Ici t \ {t} := fun _ (hs : t < _) ↦ ⟨hs.le, ne_of_gt hs⟩
  have hφ_slope : Tendsto (slope φ t) (𝓝[>] t) (𝓝 ⟪a t - g (c t), a'⟫_ℝ) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hφ_d).mono_left (nhdsWithin_mono t hsub)
  have ha_cont : Tendsto a (𝓝[>] t) (𝓝 (a t)) :=
    ha.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono t fun _ (hs : t < _) ↦ hs.le)
  have hc_cont : Tendsto c (𝓝[>] t) (𝓝 (c t)) :=
    hc.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono t fun _ (hs : t < _) ↦ hs.le)
  have hL_lip : LipschitzWith L.toNNReal g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL]; exact hg x y
  have hg_cont : Tendsto (fun s ↦ g (c s)) (𝓝[>] t) (𝓝 (g (c t))) :=
    hL_lip.continuous.continuousAt.tendsto.comp hc_cont
  have hc_slope : Tendsto (fun s ↦ ‖slope c t s‖) (𝓝[>] t) (𝓝 ‖c'‖) :=
    ((hasDerivWithinAt_iff_tendsto_slope.mp hc).mono_left (nhdsWithin_mono t hsub)).norm
  let rhs : ℝ → ℝ := fun s ↦
    slope φ t s + (1 / 2 : ℝ) * L * (‖a s - g (c s)‖ + ‖a s - g (c t)‖) * ‖slope c t s‖
  have hrhs_lim : Tendsto rhs (𝓝[>] t)
      (𝓝 (⟪a t - g (c t), a'⟫_ℝ +
        (1 / 2 : ℝ) * L * (‖a t - g (c t)‖ + ‖a t - g (c t)‖) * ‖c'‖)) :=
    hφ_slope.add ((((ha_cont.sub hg_cont).norm.add
      (ha_cont.sub tendsto_const_nhds).norm).const_mul ((1 / 2 : ℝ) * L)).mul hc_slope)
  refine upperRightDini_le_of_eventually_le_tendsto ?_ hrhs_lim (by linarith)
  filter_upwards [self_mem_nhdsWithin] with s (hts : t < s)
  have hpos : 0 < s - t := sub_pos.mpr hts
  let u : F := a s - g (c s); let v : F := a s - g (c t)
  have huv_norm : ‖u - v‖ ≤ L * ‖c s - c t‖ := by
    rw [show u - v = -(g (c s) - g (c t)) by dsimp [u, v]; abel, norm_neg]; exact hg (c s) (c t)
  have hsq_diff : ‖u‖ ^ 2 - ‖v‖ ^ 2 ≤ (‖u‖ + ‖v‖) * (L * ‖c s - c t‖) :=
    (show ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ + ‖v‖) * (‖u‖ - ‖v‖) by ring).trans_le <|
      mul_le_mul_of_nonneg_left ((norm_sub_norm_le u v).trans huv_norm) (by positivity)
  have hnorm_slope : ‖slope c t s‖ = ‖c s - c t‖ / (s - t) := by
    rw [slope_def_module, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_eq_div]
  have hdiv := div_le_div_of_nonneg_right
    (show (1 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / 2 : ℝ) * ‖a t - g (c t)‖ ^ 2 ≤
      ((1 / 2 : ℝ) * ‖v‖ ^ 2 - (1 / 2 : ℝ) * ‖a t - g (c t)‖ ^ 2) +
        (1 / 2 : ℝ) * L * (‖u‖ + ‖v‖) * ‖c s - c t‖ by linarith) hpos.le
  dsimp [rhs, φ, u, v] at hdiv ⊢; rw [slope_def_field, slope_def_field, hnorm_slope]
  exact hdiv.trans_eq (by rw [add_div, mul_div_assoc])

end Real

namespace ODE

section DiniStability

/-- If `g : ℝ → ℝ` is continuous on `[a, ∞)` and satisfies `Real.upperRightDini g s ≤ 0` for all
`s ≥ a`, then `g` is antitone on `[a, ∞)`. -/
theorem antitoneOn_Ici_of_upperRightDini_nonpos {g : ℝ → ℝ} {a : ℝ}
    (hg : ContinuousOn g (Ici a)) (hd : ∀ s ∈ Ici a, Real.upperRightDini g s ≤ 0) :
    AntitoneOn g (Ici a) :=
  Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Ici a) hg countable_empty
    fun s hs ↦ (Real.lowerRightDini_le_upperRightDini g s).trans (hd s hs.1)

/-- If `g : ℝ → ℝ` is continuous on `[a, b]` and satisfies `Real.upperRightDini g s ≤ 0` for all
`s ∈ [a, b)`, then `g` is antitone on `[a, b]`. -/
theorem antitoneOn_Icc_of_upperRightDini_nonpos {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hd : ∀ s ∈ Ico a b, Real.upperRightDini g s ≤ 0) :
    AntitoneOn g (Icc a b) :=
  Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc a b) hg (countable_singleton b)
    fun s hs ↦ (Real.lowerRightDini_le_upperRightDini g s).trans
      (hd s ⟨hs.1.1, lt_of_le_of_ne hs.1.2 (by simpa using hs.2)⟩)

/-- **Zero-dissipation limit point via upper-right Dini derivatives**: if `e` stays in `K` and is
`M`-Lipschitz on `[0, ∞)`, `e (τ k) → y_bar ∈ K` along `τ k ≥ 0` with `τ k → +∞`, `V` is
continuous and bounded below on `[0, ∞)` with `Real.upperRightDini V t ≤ -H (e t)` on `[0, ∞)`,
and `H ≥ 0` is continuous on `K`, then `H y_bar = 0`. -/
theorem eq_zero_of_upperRightDini_le_neg {F : Type*} [NormedAddCommGroup F]
    {K : Set F} {e : ℝ → F} {τ : ℕ → ℝ} {y_bar : F} {M : ℝ} {V : ℝ → ℝ} {H : F → ℝ}
    (heK : ∀ t ≥ 0, e t ∈ K) (hy : y_bar ∈ K) (hτ0 : ∀ k, 0 ≤ τ k)
    (hτ : Tendsto τ atTop atTop) (hlim : Tendsto (fun k ↦ e (τ k)) atTop (𝓝 y_bar))
    (heLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖e t - e s‖ ≤ M * |t - s|)
    (hVcont : ContinuousOn V (Ici 0)) (hVbdd : BddBelow (V '' Ici 0))
    (hVd : ∀ t ≥ 0, Real.upperRightDini V t ≤ ((-H (e t) : ℝ) : EReal))
    (hHcont : ContinuousOn H K) (hHnonneg : ∀ y ∈ K, 0 ≤ H y) : H y_bar = 0 := by
  have hanti : AntitoneOn V (Ici 0) := antitoneOn_Ici_of_upperRightDini_nonpos hVcont fun s hs ↦
    (hVd s hs).trans (EReal.coe_nonpos.mpr (neg_nonpos.mpr (hHnonneg _ (heK s hs))))
  let L : ℝ := sInf (V '' Ici 0)
  have hV_tendsto : Tendsto V atTop (𝓝 L) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    have hne : (V '' Ici (0 : ℝ)).Nonempty := Set.Nonempty.image V ⟨0, mem_Ici.mpr le_rfl⟩
    obtain ⟨_, ⟨T, hT0, rfl⟩, hTL⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hε)
    refine ⟨max T 0, fun s hs ↦ ?_⟩
    have hs0 : 0 ≤ s := (le_max_right T 0).trans hs
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hVbdd ⟨s, hs0, rfl⟩))]
    linarith [hanti hT0 hs0 ((le_max_left T 0).trans hs)]
  by_contra hne
  have hpos : 0 < H y_bar := lt_of_le_of_ne (hHnonneg _ hy) (Ne.symm hne)
  set c : ℝ := H y_bar / 2
  obtain ⟨η, hη, hHη⟩ := Metric.continuousOn_iff.mp hHcont y_bar hy c (half_pos hpos)
  have hM'pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  set δ : ℝ := η / (2 * max M 1); have hδ : 0 < δ := div_pos hη (mul_pos zero_lt_two hM'pos)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (η / 2) (half_pos hη)
  have hev_drop : ∀ᶠ k in atTop, V (τ k + δ) - V (τ k) ≤ -c * δ :=
    eventually_atTop.mpr ⟨N, fun k hk ↦ by
      have ha0 : 0 ≤ τ k := hτ0 k
      have hsub : Icc (τ k) (τ k + δ) ⊆ Ici 0 := fun _ hs ↦ ha0.trans hs.1
      have hanti_g : AntitoneOn (fun s ↦ V s + (c * s + 0)) (Icc (τ k) (τ k + δ)) :=
        antitoneOn_Icc_of_upperRightDini_nonpos
          ((hVcont.mono hsub).add ((continuousOn_const.mul continuousOn_id).add continuousOn_const))
          (fun s hs ↦ by
            have hs0 : 0 ≤ s := ha0.trans hs.1
            have habs : |s - τ k| ≤ δ := by
              rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
            have hdist : ‖e s - y_bar‖ < η :=
              (norm_sub_le_norm_sub_add_norm_sub (e s) (e (τ k)) y_bar).trans_lt <|
                (add_lt_add_of_le_of_lt
                  (((heLip (τ k) ha0 s hs0).trans (mul_le_mul_of_nonneg_right
                    (le_max_left M 1) (abs_nonneg _))).trans
                    (mul_le_mul_of_nonneg_left habs hM'pos.le))
                  (by simpa [dist_eq_norm] using hN k hk)).trans_eq
                  (by dsimp [δ]; field_simp [hM'pos.ne']; ring)
            have hclose := hHη (e s) (heK s hs0) (by simpa [dist_eq_norm] using hdist)
            rw [Real.dist_eq] at hclose
            have hHe : -H (e s) ≤ -c := by
              linarith [(abs_lt.mp hclose).1, show H y_bar - c = c by dsimp [c]; ring]
            rw [Real.upperRightDini_add_linear]
            have hzero : ((-c : ℝ) : EReal) + (c : EReal) = 0 := by
              rw [← EReal.coe_add, neg_add_cancel, EReal.coe_zero]
            exact (add_le_add_left ((hVd s hs0).trans (EReal.coe_le_coe_iff.mpr hHe))
              (c : EReal)).trans_eq hzero)
      have hle := hanti_g (left_mem_Icc.mpr (le_add_of_nonneg_right hδ.le))
        (right_mem_Icc.mpr (le_add_of_nonneg_right hδ.le)) (le_add_of_nonneg_right hδ.le)
      dsimp at hle; linarith⟩
  have hdiff : Tendsto (fun k ↦ V (τ k + δ) - V (τ k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using
      (hV_tendsto.comp (tendsto_atTop_add_const_right atTop δ hτ)).sub (hV_tendsto.comp hτ)
  nlinarith [le_of_tendsto hdiff hev_drop, show 0 < c from half_pos hpos]

/-- **Dini strict Lyapunov theorem on closed subsets of proper spaces**: if `L` is continuous and
locally positive definite around `xStar ∈ X` on closed `X` and `Real.upperRightDini (L ∘ x) t ≤
-H (x t)` for a locally positive definite continuous dissipation rate `H` on `{z ∈ X | dist z
xStar < r₀}`, then `xStar` is asymptotically stable on `X`. -/
theorem isAsympStableOn_of_upperRightDini_strict {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {v : E → E} {X : Set E} {xStar : E} {L H : E → ℝ} {r₀ : ℝ}
    (hX : IsClosed X) (hxStar : xStar ∈ X) (hr₀ : 0 < r₀)
    (hv : ContinuousOn v X) (hL : ContinuousOn L X) (hL_zero : L xStar = 0)
    (hL_pos : ∀ z ∈ X, dist z xStar ≤ r₀ → z ≠ xStar → 0 < L z)
    (hH : ContinuousOn H X) (hH_nonneg : ∀ z ∈ X, dist z xStar ≤ r₀ → 0 ≤ H z)
    (hH_zero : ∀ z ∈ X, dist z xStar ≤ r₀ → H z = 0 → z = xStar)
    (hdini : ∀ x₀ ∈ X, ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x →
      ∀ t, 0 ≤ t → dist (x t) xStar < r₀ →
        Real.upperRightDini (L ∘ x) t ≤ ((-H (x t) : ℝ) : EReal)) :
    IsAsympStableOn v X xStar := by
  have hlyap : IsLyapunovStableOn v X xStar := fun ε hε ↦ by
    let r : ℝ := min ε r₀ / 2; have hr_pos : 0 < r := half_pos (lt_min hε hr₀)
    have hr_lt_ε : r < ε := (half_lt_self (lt_min hε hr₀)).trans_le (min_le_left _ _)
    have hr_lt_r₀ : r < r₀ := (half_lt_self (lt_min hε hr₀)).trans_le (min_le_right _ _)
    let S_sph : Set E := X ∩ Metric.sphere xStar r
    have hS_comp : IsCompact S_sph :=
      (isCompact_sphere xStar r).of_isClosed_subset (hX.inter isClosed_sphere) inter_subset_right
    obtain ⟨μ, hμ_pos, hsphere_gt⟩ : ∃ μ > (0 : ℝ), ∀ z ∈ S_sph, μ < L z := by
      by_cases hne : S_sph.Nonempty
      · obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hS_comp.exists_isMinOn hne (hL.mono inter_subset_left)
        have hz₀_ne : z₀ ≠ xStar := fun heq ↦ by
          have hd : dist z₀ xStar = r := hz₀_mem.2; rw [heq, dist_self] at hd; linarith
        have hLz₀ : 0 < L z₀ := hL_pos z₀ hz₀_mem.1 (hz₀_mem.2.le.trans hr_lt_r₀.le) hz₀_ne
        exact ⟨L z₀ / 2, half_pos hLz₀, fun z hz ↦ (half_lt_self hLz₀).trans_le (hz₀_min hz)⟩
      · exact ⟨1, zero_lt_one, fun z hz ↦ False.elim (hne ⟨z, hz⟩)⟩
    obtain ⟨δ₁, hδ₁, hL_δ₁⟩ := Metric.continuousWithinAt_iff.mp (hL xStar hxStar) μ hμ_pos
    refine ⟨min δ₁ r, lt_min hδ₁ hr_pos, fun x₀ hx₀ hdist x hx T hT ↦ ?_⟩
    suffices hlt : dist (x T) xStar < r from hlt.trans hr_lt_ε
    by_contra hnot
    have hLx₀ : L x₀ < μ := by
      have h1 := hL_δ₁ hx₀ (hdist.trans_le (min_le_left _ _))
      rw [Real.dist_eq, hL_zero, sub_zero] at h1; exact (le_abs_self _).trans_lt h1
    let A : Set ℝ := {s ∈ Icc 0 T | r ≤ dist (x s) xStar}
    have hdist_cont : ContinuousOn (fun s ↦ dist (x s) xStar) (Icc 0 T) :=
      (continuous_id.dist continuous_const).comp_continuousOn
        (hx.continuousOn.mono Icc_subset_Ici_self)
    let tstar : ℝ := sInf A; have hA_bdd : BddBelow A := ⟨0, fun _ hs ↦ hs.1.1⟩
    have hmem : tstar ∈ A :=
      (hdist_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
        ⟨T, ⟨hT, le_rfl⟩, not_lt.mp hnot⟩ hA_bdd
    have hpos : 0 < tstar := lt_of_le_of_ne hmem.1.1 fun h ↦ by
      have hx0 : dist (x 0) xStar < r := hx.apply_zero ▸ hdist.trans_le (min_le_right _ _)
      linarith [h ▸ hmem.2]
    have hbefore : ∀ s ∈ Ico 0 tstar, dist (x s) xStar < r := fun s hs ↦ by_contra fun hge ↦
      not_le_of_gt hs.2 (csInf_le hA_bdd ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hge⟩)
    have htstar_eq : dist (x tstar) xStar = r := le_antisymm
      (by
        have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT hpos]; infer_instance
        exact le_of_tendsto ((hdist_cont tstar hmem.1).mono fun _ (hs : _ ∈ Ico 0 tstar) ↦
          ⟨hs.1, hs.2.le.trans hmem.1.2⟩)
          (eventually_nhdsWithin_of_forall fun s hs ↦ (hbefore s hs).le)) hmem.2
    have hanti : AntitoneOn (L ∘ x) (Icc 0 tstar) :=
      antitoneOn_Icc_of_upperRightDini_nonpos
        (hL.comp (hx.continuousOn.mono Icc_subset_Ici_self) fun _ hs ↦ hx.mem_domain hs.1)
        fun s hs ↦ (hdini x₀ hx₀ x hx s hs.1 ((hbefore s hs).trans hr_lt_r₀)).trans
          (EReal.coe_nonpos.mpr (neg_nonpos.mpr
            (hH_nonneg (x s) (hx.mem_domain hs.1) ((hbefore s hs).le.trans hr_lt_r₀.le))))
    have hL_le : L (x tstar) ≤ L x₀ := by
      simpa only [Function.comp_def, hx.apply_zero] using
        hanti ⟨le_rfl, hpos.le⟩ ⟨hpos.le, le_rfl⟩ hpos.le
    linarith [hsphere_gt (x tstar) ⟨hx.mem_domain hpos.le, Metric.mem_sphere.mpr htstar_eq⟩]
  obtain ⟨δ₀, hδ₀, htrap⟩ := hlyap (r₀ / 2) (half_pos hr₀)
  refine ⟨hlyap, δ₀, hδ₀, fun x₀ hx₀ hdist x hx ↦ ?_⟩
  let K : Set E := X ∩ Metric.closedBall xStar (r₀ / 2)
  have hK_comp : IsCompact K := (isCompact_closedBall xStar (r₀ / 2)).of_isClosed_subset
    (hX.inter Metric.isClosed_closedBall) inter_subset_right
  have hxK : ∀ t ≥ 0, x t ∈ K := fun t ht ↦
    ⟨hx.mem_domain ht, Metric.mem_closedBall.mpr (htrap x₀ hx₀ hdist x hx t ht).le⟩
  obtain ⟨C, hvK⟩ :=
    (hK_comp.image_of_continuousOn (hv.mono inter_subset_left)).isBounded.exists_norm_le
  have hxLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖x t - x s‖ ≤ C * |t - s| := fun s hs t ht ↦ by
    simpa only [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr ↦ hx.hasDerivWithinAt hr) (fun r hr ↦ hvK (v (x r)) ⟨x r, hxK r hr, rfl⟩) hs ht
  have hLx_bdd : BddBelow ((L ∘ x) '' Ici 0) := ⟨0, by
    rintro _ ⟨t, ht, rfl⟩; change 0 ≤ L (x t)
    exact (eq_or_ne (x t) xStar).elim (fun h ↦ by rw [h, hL_zero]) fun h ↦
      (hL_pos (x t) (hx.mem_domain ht)
        ((htrap x₀ hx₀ hdist x hx t ht).le.trans (half_lt_self hr₀).le) h).le⟩
  rw [Metric.tendsto_atTop]; by_contra hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  choose s hs_ge hs_dist using fun k : ℕ ↦ hfreq (k : ℝ)
  have hs0 : ∀ k, 0 ≤ s k := fun k ↦ (Nat.cast_nonneg k).trans (hs_ge k)
  obtain ⟨y_bar, hyK, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq fun k ↦ hxK (s k) (hs0 k)
  have hH_zero_bar : H y_bar = 0 := eq_zero_of_upperRightDini_le_neg hxK hyK (fun k ↦ hs0 (φ k))
    ((tendsto_atTop_mono hs_ge tendsto_natCast_atTop_atTop).comp hφ_mono.tendsto_atTop) hφ_lim
    hxLip (hL.comp hx.continuousOn fun _ ht ↦ hx.mem_domain ht) hLx_bdd
    (fun t ht ↦ hdini x₀ hx₀ x hx t ht ((htrap x₀ hx₀ hdist x hx t ht).trans (half_lt_self hr₀)))
    (hH.mono inter_subset_left)
    (fun y hy ↦ hH_nonneg y hy.1 ((Metric.mem_closedBall.mp hy.2).trans (half_lt_self hr₀).le))
  rw [hH_zero y_bar hyK.1 ((Metric.mem_closedBall.mp hyK.2).trans (half_lt_self hr₀).le)
    hH_zero_bar] at hφ_lim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim ε hε
  exact not_lt_of_ge (hs_dist (φ N)) (hN N le_rfl)

end DiniStability

/-! ## 2. Dini Converse Lyapunov Theorem for Globally Exponentially Stable Parameterized Systems -/

section ConverseConstants

/-- Finite integration horizon `max (log (2 * M ^ 2) / (2 * lam)) (1 / (2 * lam))` ensuring
`T > 0` and `M ^ 2 * exp (-2 * lam * T) ≤ 1 / 2` for `0 < M, 0 < lam`. -/
noncomputable def converseHorizon (M lam : ℝ) : ℝ :=
  max (Real.log (2 * M ^ 2) / (2 * lam)) (1 / (2 * lam))

/-- Definitional expansion of `ODE.converseHorizon`. -/
theorem converseHorizon_def (M lam : ℝ) :
    converseHorizon M lam = max (Real.log (2 * M ^ 2) / (2 * lam)) (1 / (2 * lam)) := rfl

/-- Explicit positive quadratic lower-bound constant for `ODE.converseLyapunov`. -/
noncomputable def converseLowerConst (Kpx : ℝ≥0) (M lam : ℝ) : ℝ :=
  (1 - Real.exp (-2 * ((Kpx : ℝ) + 1) * converseHorizon M lam)) / (2 * ((Kpx : ℝ) + 1))

/-- Definitional expansion of `ODE.converseLowerConst`. -/
theorem converseLowerConst_def (Kpx : ℝ≥0) (M lam : ℝ) :
    converseLowerConst Kpx M lam =
      (1 - Real.exp (-2 * ((Kpx : ℝ) + 1) * converseHorizon M lam)) / (2 * ((Kpx : ℝ) + 1)) := rfl

/-- Explicit positive quadratic upper-bound constant `M ^ 2 / (2 * lam)`. -/
noncomputable def converseUpperConst (M lam : ℝ) : ℝ := M ^ 2 / (2 * lam)

/-- Definitional expansion of `ODE.converseUpperConst`. -/
theorem converseUpperConst_def (M lam : ℝ) : converseUpperConst M lam = M ^ 2 / (2 * lam) := rfl

/-- Explicit positive local Lipschitz constant for `ODE.converseLyapunov`. -/
noncomputable def converseLipConst (Kpx : ℝ≥0) (Lpu Lh M lam : ℝ) : ℝ :=
  M * converseHorizon M lam *
    max (Real.exp ((Kpx : ℝ) * converseHorizon M lam))
      (Lpu * converseHorizon M lam * Real.exp ((Kpx : ℝ) * converseHorizon M lam) + Lh)

/-- Definitional expansion of `ODE.converseLipConst`. -/
theorem converseLipConst_def (Kpx : ℝ≥0) (Lpu Lh M lam : ℝ) :
    converseLipConst Kpx Lpu Lh M lam = M * converseHorizon M lam *
      max (Real.exp ((Kpx : ℝ) * converseHorizon M lam))
        (Lpu * converseHorizon M lam * Real.exp ((Kpx : ℝ) * converseHorizon M lam) + Lh) := rfl

/-- Strict positivity of `ODE.converseHorizon M lam` when `0 < lam`. -/
theorem converseHorizon_pos (M : ℝ) {lam : ℝ} (hlam : 0 < lam) : 0 < converseHorizon M lam :=
  lt_of_lt_of_le (by positivity) (le_max_right _ _)

/-- Horizon decay inequality `M ^ 2 * exp (-2 * lam * converseHorizon M lam) ≤ 1 / 2`. -/
theorem sq_mul_exp_converseHorizon_le {M lam : ℝ} (hM : 0 < M) (hlam : 0 < lam) :
    M ^ 2 * Real.exp (-2 * lam * converseHorizon M lam) ≤ 1 / 2 := by
  have h2lam : 0 < 2 * lam := by positivity
  have hT_ge : Real.log (2 * M ^ 2) / (2 * lam) ≤ converseHorizon M lam := le_max_left _ _
  have hdiv := (div_le_iff₀ h2lam).mp hT_ge
  have hmul : -2 * lam * converseHorizon M lam ≤ -Real.log (2 * M ^ 2) := by linarith
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul) (sq_nonneg M)).trans_eq ?_
  rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hM.ne']

/-- Strict positivity of `ODE.converseLowerConst Kpx M lam` when `0 < lam`. -/
theorem converseLowerConst_pos (Kpx : ℝ≥0) (M : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    0 < converseLowerConst Kpx M lam := by
  rw [converseLowerConst_def]; have hK : 0 < (Kpx : ℝ) + 1 := by positivity
  have hT := converseHorizon_pos M hlam
  exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))) (by positivity)

/-- Strict positivity of `ODE.converseUpperConst M lam` when `0 < M` and `0 < lam`. -/
theorem converseUpperConst_pos {M lam : ℝ} (hM : 0 < M) (hlam : 0 < lam) :
    0 < converseUpperConst M lam := by rw [converseUpperConst_def]; positivity

/-- Strict positivity of `ODE.converseLipConst Kpx Lpu Lh M lam` when `0 < M` and `0 < lam`. -/
theorem converseLipConst_pos (Kpx : ℝ≥0) (Lpu Lh : ℝ) {M lam : ℝ} (hM : 0 < M) (hlam : 0 < lam) :
    0 < converseLipConst Kpx Lpu Lh M lam := by
  rw [converseLipConst_def]; have hT := converseHorizon_pos M hlam
  have hmax : 0 < max (Real.exp ((Kpx : ℝ) * converseHorizon M lam))
      (Lpu * converseHorizon M lam * Real.exp ((Kpx : ℝ) * converseHorizon M lam) + Lh) :=
    lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  positivity

private lemma integral_exp_neg_mul_eq {a T : ℝ} (ha : a ≠ 0) :
    ∫ τ in (0 : ℝ)..T, Real.exp (-a * τ) = (1 - Real.exp (-a * T)) / a := by
  have hcont : Continuous (fun τ : ℝ ↦ Real.exp (-a * τ)) := by fun_prop
  have hd : ∀ τ : ℝ, HasDerivAt (fun s : ℝ ↦ -Real.exp (-a * s) / a) (Real.exp (-a * τ)) τ :=
    fun τ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s)) (-a * Real.exp (-a * τ)) τ := by
        simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-a)).exp
      exact (h1.neg.div_const a).congr_deriv (by field_simp [ha])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
    (hcont.intervalIntegrable _ _)]; simp only [mul_zero, Real.exp_zero]; ring

end ConverseConstants

section ConverseLyapunovBasic

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Constructive finite-horizon converse Lyapunov functional**
`∫ τ in 0..converseHorizon M lam, ‖globalSolution (p · u) (hp_x u) x τ - h u‖ ^ 2`. -/
noncomputable def converseLyapunov (p : X → U → X) (h : U → X) (Kpx : ℝ≥0)
    (hp_x : ∀ u, LipschitzWith Kpx (fun y ↦ p y u)) (M lam : ℝ) (x : X) (u : U) : ℝ :=
  ∫ τ in (0 : ℝ)..converseHorizon M lam,
    ‖globalSolution (fun y ↦ p y u) (hp_x u) x τ - h u‖ ^ 2

/-- Definitional expansion of `ODE.converseLyapunov`. -/
theorem converseLyapunov_def (p : X → U → X) (h : U → X) (Kpx : ℝ≥0)
    (hp_x : ∀ u, LipschitzWith Kpx (fun y ↦ p y u)) (M lam : ℝ) (x : X) (u : U) :
    converseLyapunov p h Kpx hp_x M lam x u =
      ∫ τ in (0 : ℝ)..converseHorizon M lam,
        ‖globalSolution (fun y ↦ p y u) (hp_x u) x τ - h u‖ ^ 2 := rfl

private lemma continuous_integrand_converseLyapunov (p : X → U → X) (h : U → X) (Kpx : ℝ≥0)
    (hp_x : ∀ u, LipschitzWith Kpx (fun y ↦ p y u)) (x : X) (u : U) :
    Continuous (fun τ : ℝ ↦ ‖globalSolution (fun y ↦ p y u) (hp_x u) x τ - h u‖ ^ 2) :=
  (((continuous_globalSolution (fun y ↦ p y u) (hp_x u)).comp
    (continuous_id.prodMk continuous_const)).sub continuous_const).norm.pow 2

/-- For `0 < lam`, `ODE.converseLyapunov` is everywhere nonnegative. -/
theorem converseLyapunov_nonneg (p : X → U → X) (h : U → X) (Kpx : ℝ≥0)
    (hp_x : ∀ u, LipschitzWith Kpx (fun y ↦ p y u)) {M lam : ℝ} (hlam : 0 < lam) (x : X) (u : U) :
    0 ≤ converseLyapunov p h Kpx hp_x M lam x u :=
  intervalIntegral.integral_nonneg (converseHorizon_pos M hlam).le fun _ _ ↦ sq_nonneg _

private lemma globalSolution_equilibrium_eq (p : X → U → X) (h : U → X) (Kpx : ℝ≥0)
    (hp_x : ∀ u, LipschitzWith Kpx (fun y ↦ p y u)) {u : U} (heq : p (h u) u = 0) (τ : ℝ) :
    globalSolution (fun y ↦ p y u) (hp_x u) (h u) τ = h u :=
  (congrFun (eq_globalSolution (fun y ↦ p y u) (hp_x u)
    fun t ↦ heq ▸ hasDerivAt_const t (h u)) τ).symm

/-- Along `x = h u`, if `p (h u) u = 0`, `ODE.converseLyapunov` vanishes. -/
@[simp] theorem converseLyapunov_apply_eq_zero (p : X → U → X) (h : U → X) (Kpx : ℝ≥0)
    (hp_x : ∀ u, LipschitzWith Kpx (fun y ↦ p y u)) (M lam : ℝ) {u : U} (heq : p (h u) u = 0) :
    converseLyapunov p h Kpx hp_x M lam (h u) u = 0 := by
  rw [converseLyapunov_def]; simp [globalSolution_equilibrium_eq p h Kpx hp_x heq]

/-- If `converseHorizon M lam = 0`, `ODE.converseLyapunov` vanishes trivially. -/
@[simp] theorem converseLyapunov_of_horizon_eq_zero (p : X → U → X) (h : U → X) (Kpx : ℝ≥0)
    (hp_x : ∀ u, LipschitzWith Kpx (fun y ↦ p y u)) {M lam : ℝ}
    (h0 : converseHorizon M lam = 0) (x : X) (u : U) :
    converseLyapunov p h Kpx hp_x M lam x u = 0 := by simp [converseLyapunov_def, h0]

private lemma norm_globalSolution_sub_ge (p : X → U → X) (h : U → X) (Kpx : ℝ≥0)
    (hp_x : ∀ u, LipschitzWith Kpx (fun y ↦ p y u)) {u : U} (heq : p (h u) u = 0)
    (x : X) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖x - h u‖ * Real.exp (-((Kpx : ℝ) + 1) * τ) ≤
      ‖globalSolution (fun y ↦ p y u) (hp_x u) x τ - h u‖ := by
  let y := globalSolution (fun y ↦ p y u) (hp_x u) x τ
  have hback : globalSolution (fun y ↦ p y u) (hp_x u) y (-τ) = x := by
    simpa [y] using (globalSolution_add (fun z ↦ p z u) (hp_x u) x τ (-τ)).symm
  have hd := dist_globalSolution_le (fun z ↦ p z u) (hp_x u) y (h u) (-τ)
  rw [hback, globalSolution_equilibrium_eq p h Kpx hp_x heq (-τ), abs_neg,
    abs_of_nonneg hτ, dist_eq_norm, dist_eq_norm] at hd
  have h1 : ‖x - h u‖ ≤ ‖y - h u‖ * Real.exp (((Kpx : ℝ) + 1) * τ) :=
    hd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Kpx.coe_nonneg]))
      (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-((Kpx : ℝ) + 1) * τ)).le).trans_eq <| by
    rw [mul_assoc, ← Real.exp_add, show ((Kpx : ℝ) + 1) * τ + -((Kpx : ℝ) + 1) * τ = 0 by ring,
      Real.exp_zero, mul_one]

/-- **Quadratic sandwich for `ODE.converseLyapunov`**: under `∀ u, p (h u) u = 0` and uniform
global exponential stability of the frozen-`u` trajectories (`0 < M`, `0 < lam`), the functional
`converseLyapunov p h Kpx hp_x M lam` is globally sandwiched between positive multiples of
`‖x - h u‖ ^ 2`. -/
theorem converseLyapunov_sandwich (p : X → U → X) (h : U → X) (Kpx : ℝ≥0)
    (hp_x : ∀ u, LipschitzWith Kpx (fun y ↦ p y u)) {M lam : ℝ}
    (hM : 0 < M) (hlam : 0 < lam) (heq : ∀ u, p (h u) u = 0)
    (hges : ∀ (u : U) (x₀ : X) (γ : ℝ → X), γ 0 = x₀ →
      (∀ t ≥ 0, HasDerivWithinAt γ (p (γ t) u) (Ici 0) t) →
      ∀ t ≥ 0, ‖γ t - h u‖ ≤ M * ‖x₀ - h u‖ * Real.exp (-lam * t))
    (x : X) (u : U) :
    converseLowerConst Kpx M lam * ‖x - h u‖ ^ 2 ≤ converseLyapunov p h Kpx hp_x M lam x u ∧
      converseLyapunov p h Kpx hp_x M lam x u ≤ converseUpperConst M lam * ‖x - h u‖ ^ 2 := by
  let T : ℝ := converseHorizon M lam; have hT : 0 < T := converseHorizon_pos M hlam
  let φ : ℝ → X := globalSolution (fun y ↦ p y u) (hp_x u) x
  have hφ_int : IntervalIntegrable (fun τ ↦ ‖φ τ - h u‖ ^ 2) volume 0 T :=
    (continuous_integrand_converseLyapunov p h Kpx hp_x x u).intervalIntegrable 0 T
  constructor
  · have hK1 : (0 : ℝ) < 2 * ((Kpx : ℝ) + 1) := by positivity
    have hlow_fn : Continuous (fun τ : ℝ ↦ ‖x - h u‖ ^ 2 * Real.exp (-(2 * ((Kpx : ℝ) + 1)) * τ)) :=
      by fun_prop
    have hmono := intervalIntegral.integral_mono_on hT.le (hlow_fn.intervalIntegrable 0 T) hφ_int
      fun τ hτ ↦ (show ‖x - h u‖ ^ 2 * Real.exp (-(2 * ((Kpx : ℝ) + 1)) * τ) =
          (‖x - h u‖ * Real.exp (-((Kpx : ℝ) + 1) * τ)) ^ 2 by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring).trans_le <|
        pow_le_pow_left₀ (by positivity) (norm_globalSolution_sub_ge p h Kpx hp_x (heq u) x hτ.1) 2
    rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul_eq hK1.ne'] at hmono
    refine le_trans ?_ hmono
    rw [converseLowerConst_def, show -2 * ((Kpx : ℝ) + 1) * T = -(2 * ((Kpx : ℝ) + 1)) * T by ring]
    ring_nf; exact le_rfl
  · have h2lam : (0 : ℝ) < 2 * lam := by positivity
    have hup_fn : Continuous (fun τ : ℝ ↦ M ^ 2 * ‖x - h u‖ ^ 2 * Real.exp (-(2 * lam) * τ)) :=
      by fun_prop
    have hφ_ges := hges u x φ (globalSolution_zero _ _ _)
      (fun t _ ↦ (hasDerivAt_globalSolution _ _ x t).hasDerivWithinAt)
    have hmono := intervalIntegral.integral_mono_on hT.le hφ_int (hup_fn.intervalIntegrable 0 T)
      fun τ hτ ↦ (pow_le_pow_left₀ (norm_nonneg _) (hφ_ges τ hτ.1) 2).trans_eq
        (by rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring)
    rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul_eq h2lam.ne'] at hmono
    refine hmono.trans ?_; rw [converseUpperConst_def]
    have h1 : 1 - Real.exp (-(2 * lam) * T) ≤ 1 := by linarith [(Real.exp_pos (-(2 * lam) * T)).le]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 h2lam.le)
      (by positivity)).trans_eq (by ring)

end ConverseLyapunovBasic

section ConverseLyapunovMetric

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U]

private lemma dist_globalSolution_param_le (p : X → U → X) (Kpx : ℝ≥0)
    (hp_x : ∀ u, LipschitzWith Kpx (fun y ↦ p y u)) {Lpu : ℝ} (hLpu : 0 ≤ Lpu)
    (hp_u : ∀ x u₁ u₂, ‖p x u₁ - p x u₂‖ ≤ Lpu * ‖u₁ - u₂‖)
    (x x' : X) (u u' : U) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖globalSolution (fun y ↦ p y u) (hp_x u) x τ -
        globalSolution (fun y ↦ p y u') (hp_x u') x' τ‖ ≤
      (‖x - x'‖ + Lpu * τ * ‖u - u'‖) * Real.exp ((Kpx : ℝ) * τ) := by
  let φ := globalSolution (fun y ↦ p y u) (hp_x u) x
  let ψ := globalSolution (fun y ↦ p y u') (hp_x u') x'
  have happrox := dist_le_of_approx_trajectories_ODE (v := fun _ y ↦ p y u) (K := Kpx)
    (f := φ) (f' := fun s ↦ p (φ s) u) (g := ψ) (g' := fun s ↦ p (ψ s) u')
    (εf := 0) (εg := Lpu * ‖u - u'‖) (δ := dist x x') (a := 0) (b := τ) (fun _ ↦ hp_x u)
    (continuous_globalSolution_apply _ _ x).continuousOn
    (fun s _ ↦ (hasDerivAt_globalSolution _ _ x s).hasDerivWithinAt) (fun _ _ ↦ by simp)
    (continuous_globalSolution_apply _ _ x').continuousOn
    (fun s _ ↦ (hasDerivAt_globalSolution _ _ x' s).hasDerivWithinAt)
    (fun s _ ↦ by rw [dist_eq_norm, norm_sub_rev]; exact hp_u (ψ s) u u')
    (by simp [φ, ψ]) τ ⟨hτ, le_rfl⟩
  rw [zero_add, sub_zero, dist_eq_norm, dist_eq_norm] at happrox
  refine happrox.trans ?_
  by_cases hK : (Kpx : ℝ) = 0
  · simp only [gronwallBound_K0, hK, zero_mul, Real.exp_zero, mul_one]; linarith
  · have hK_pos : 0 < (Kpx : ℝ) := lt_of_le_of_ne Kpx.coe_nonneg (Ne.symm hK)
    rw [gronwallBound_of_K_ne_0 hK]
    have hmvt : Real.exp ((Kpx : ℝ) * τ) - 1 ≤ ((Kpx : ℝ) * τ) * Real.exp ((Kpx : ℝ) * τ) := by
      have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-((Kpx : ℝ) * τ)))
        (Real.exp_pos ((Kpx : ℝ) * τ)).le
      rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul; linarith
    have hterm : Lpu * ‖u - u'‖ / (Kpx : ℝ) * (Real.exp ((Kpx : ℝ) * τ) - 1) ≤
        Lpu * τ * ‖u - u'‖ * Real.exp ((Kpx : ℝ) * τ) :=
      (mul_le_mul_of_nonneg_left hmvt (by positivity)).trans_eq (by field_simp [hK_pos.ne'])
    linarith

/-- **Joint local Lipschitz bound for `ODE.converseLyapunov`**: under uniform global exponential
stability of frozen-`u` trajectories and Lipschitz dependence of `p` and `h` on `u`, differences of
`W` are controlled by `(‖x - h u‖ + ‖x' - h u'‖) * (‖x - x'‖ + ‖u - u'‖)`. -/
theorem abs_converseLyapunov_sub_le (p : X → U → X) (h : U → X) (Kpx : ℝ≥0)
    (hp_x : ∀ u, LipschitzWith Kpx (fun y ↦ p y u)) {Lpu Lh M lam : ℝ}
    (hLpu : 0 ≤ Lpu) (hLh : 0 ≤ Lh) (hM : 0 < M) (hlam : 0 < lam)
    (hp_u : ∀ x u₁ u₂, ‖p x u₁ - p x u₂‖ ≤ Lpu * ‖u₁ - u₂‖)
    (hh_lip : ∀ u₁ u₂, ‖h u₁ - h u₂‖ ≤ Lh * ‖u₁ - u₂‖)
    (hges : ∀ (u : U) (x₀ : X) (γ : ℝ → X), γ 0 = x₀ →
      (∀ t ≥ 0, HasDerivWithinAt γ (p (γ t) u) (Ici 0) t) →
      ∀ t ≥ 0, ‖γ t - h u‖ ≤ M * ‖x₀ - h u‖ * Real.exp (-lam * t))
    (x x' : X) (u u' : U) :
    |converseLyapunov p h Kpx hp_x M lam x u - converseLyapunov p h Kpx hp_x M lam x' u'| ≤
      converseLipConst Kpx Lpu Lh M lam *
        (‖x - h u‖ + ‖x' - h u'‖) * (‖x - x'‖ + ‖u - u'‖) := by
  let T : ℝ := converseHorizon M lam; have hT : 0 < T := converseHorizon_pos M hlam
  let φ : ℝ → X := globalSolution (fun y ↦ p y u) (hp_x u) x
  let ψ : ℝ → X := globalSolution (fun y ↦ p y u') (hp_x u') x'
  have hφ_int : IntervalIntegrable (fun τ ↦ ‖φ τ - h u‖ ^ 2) volume 0 T :=
    (continuous_integrand_converseLyapunov p h Kpx hp_x x u).intervalIntegrable 0 T
  have hψ_int : IntervalIntegrable (fun τ ↦ ‖ψ τ - h u'‖ ^ 2) volume 0 T :=
    (continuous_integrand_converseLyapunov p h Kpx hp_x x' u').intervalIntegrable 0 T
  let K_x : ℝ := Real.exp ((Kpx : ℝ) * T)
  let K_u : ℝ := Lpu * T * Real.exp ((Kpx : ℝ) * T) + Lh
  have hKu_nonneg : 0 ≤ K_u := by dsimp [K_u]; positivity
  let B : ℝ := M * (‖x - h u‖ + ‖x' - h u'‖) * (max K_x K_u * (‖x - x'‖ + ‖u - u'‖))
  have hφ_ges : ∀ τ ≥ 0, ‖φ τ - h u‖ ≤ M * ‖x - h u‖ := fun τ hτ ↦ by
    have h1 := hges u x φ (globalSolution_zero _ _ _)
      (fun t _ ↦ (hasDerivAt_globalSolution _ _ x t).hasDerivWithinAt) τ hτ
    have hexp1 : Real.exp (-lam * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact h1.trans (by simpa using mul_le_mul_of_nonneg_left hexp1 (by positivity))
  have hψ_ges : ∀ τ ≥ 0, ‖ψ τ - h u'‖ ≤ M * ‖x' - h u'‖ := fun τ hτ ↦ by
    have h1 := hges u' x' ψ (globalSolution_zero _ _ _)
      (fun t _ ↦ (hasDerivAt_globalSolution _ _ x' t).hasDerivWithinAt) τ hτ
    have hexp1 : Real.exp (-lam * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact h1.trans (by simpa using mul_le_mul_of_nonneg_left hexp1 (by positivity))
  rw [converseLyapunov_def, converseLyapunov_def, ← intervalIntegral.integral_sub hφ_int hψ_int,
    ← Real.norm_eq_abs]
  have hbound_pt : ∀ τ ∈ uIoc (0 : ℝ) T, ‖‖φ τ - h u‖ ^ 2 - ‖ψ τ - h u'‖ ^ 2‖ ≤ B := by
    intro τ hτ
    rw [uIoc_of_le hT.le] at hτ
    have hsum : ‖φ τ - h u‖ + ‖ψ τ - h u'‖ ≤ M * (‖x - h u‖ + ‖x' - h u'‖) := by
      linarith [hφ_ges τ hτ.1.le, hψ_ges τ hτ.1.le]
    have hdiff_vec : ‖(φ τ - h u) - (ψ τ - h u')‖ ≤ K_x * ‖x - x'‖ + K_u * ‖u - u'‖ := by
      have htri : ‖(φ τ - h u) - (ψ τ - h u')‖ ≤ ‖φ τ - ψ τ‖ + ‖h u - h u'‖ := by
        rw [show (φ τ - h u) - (ψ τ - h u') = (φ τ - ψ τ) - (h u - h u') by abel]
        exact norm_sub_le _ _
      have hd1 := dist_globalSolution_param_le p Kpx hp_x hLpu hp_u x x' u u' hτ.1.le
      have hexp_le : Real.exp ((Kpx : ℝ) * τ) ≤ K_x :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 Kpx.coe_nonneg)
      have hτ_le : Lpu * τ * ‖u - u'‖ ≤ Lpu * T * ‖u - u'‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ.2 hLpu) (norm_nonneg _)
      have hd2 : (‖x - x'‖ + Lpu * τ * ‖u - u'‖) * Real.exp ((Kpx : ℝ) * τ) ≤
          K_x * ‖x - x'‖ + Lpu * T * K_x * ‖u - u'‖ :=
        (mul_le_mul (add_le_add le_rfl hτ_le) hexp_le (Real.exp_pos _).le (by positivity)).trans_eq
          (by ring)
      have hh := hh_lip u u'
      have hKu_prod : 0 ≤ K_u * ‖u - u'‖ := mul_nonneg hKu_nonneg (norm_nonneg _)
      dsimp [K_u] at hKu_prod ⊢; linarith
    have hdiff_max : ‖(φ τ - h u) - (ψ τ - h u')‖ ≤ max K_x K_u * (‖x - x'‖ + ‖u - u'‖) :=
      hdiff_vec.trans <| (add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))).trans_eq (by ring)
    rw [Real.norm_eq_abs, show ‖φ τ - h u‖ ^ 2 - ‖ψ τ - h u'‖ ^ 2 =
      (‖φ τ - h u‖ + ‖ψ τ - h u'‖) * (‖φ τ - h u‖ - ‖ψ τ - h u'‖) by ring,
      abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul hsum ((abs_norm_sub_norm_le _ _).trans hdiff_max) (abs_nonneg _)
      (by positivity)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound_pt
  rw [sub_zero, abs_of_pos hT] at hint
  refine hint.trans_eq ?_; dsimp [B, K_x, K_u, T]; rw [converseLipConst_def]; ring

/-- **Joint continuity of `ODE.converseLyapunov`** on `X × U`. -/
theorem continuous_converseLyapunov (p : X → U → X) (h : U → X) (Kpx : ℝ≥0)
    (hp_x : ∀ u, LipschitzWith Kpx (fun y ↦ p y u)) {Lpu Lh M lam : ℝ}
    (hLpu : 0 ≤ Lpu) (hLh : 0 ≤ Lh) (hM : 0 < M) (hlam : 0 < lam)
    (hp_u : ∀ x u₁ u₂, ‖p x u₁ - p x u₂‖ ≤ Lpu * ‖u₁ - u₂‖)
    (hh_lip : ∀ u₁ u₂, ‖h u₁ - h u₂‖ ≤ Lh * ‖u₁ - u₂‖)
    (hges : ∀ (u : U) (x₀ : X) (γ : ℝ → X), γ 0 = x₀ →
      (∀ t ≥ 0, HasDerivWithinAt γ (p (γ t) u) (Ici 0) t) →
      ∀ t ≥ 0, ‖γ t - h u‖ ≤ M * ‖x₀ - h u‖ * Real.exp (-lam * t)) :
    Continuous (fun q : X × U ↦ converseLyapunov p h Kpx hp_x M lam q.1 q.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨x₀, u₀⟩
  have hh_cont : Continuous h := (LipschitzWith.of_dist_le_mul (K := Lh.toNNReal) fun u₁ u₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLh]; exact hh_lip u₁ u₂).continuous
  let C : ℝ := converseLipConst Kpx Lpu Lh M lam
  let g : X × U → ℝ := fun q ↦ C * (‖x₀ - h u₀‖ + ‖q.1 - h q.2‖) * (‖x₀ - q.1‖ + ‖u₀ - q.2‖)
  have hg_cont : Continuous g :=
    (continuous_const.mul (continuous_const.add
      (continuous_fst.sub (hh_cont.comp continuous_snd)).norm)).mul
      ((continuous_const.sub continuous_fst).norm.add (continuous_const.sub continuous_snd).norm)
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun q ↦ ?_)
    (by simpa [g] using (hg_cont.continuousAt (x := (x₀, u₀))).tendsto)
  rw [Real.dist_eq, abs_sub_comm]
  exact abs_converseLyapunov_sub_le p h Kpx hp_x hLpu hLh hM hlam hp_u hh_lip hges x₀ q.1 u₀ q.2

end ConverseLyapunovMetric

section ConverseLyapunovDini

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
private lemma hasDerivAt_converseLyapunov_flow (p : X → U → X) (h : U → X) (Kpx : ℝ≥0)
    (hp_x : ∀ u, LipschitzWith Kpx (fun y ↦ p y u)) (M lam : ℝ) (x₀ : X) (u₀ : U) :
    HasDerivAt (fun r : ℝ ↦
        converseLyapunov p h Kpx hp_x M lam (globalSolution (fun y ↦ p y u₀) (hp_x u₀) x₀ r) u₀)
      (‖globalSolution (fun y ↦ p y u₀) (hp_x u₀) x₀ (converseHorizon M lam) - h u₀‖ ^ 2 -
        ‖x₀ - h u₀‖ ^ 2) 0 := by
  let T : ℝ := converseHorizon M lam; let φ : ℝ → X := globalSolution (fun y ↦ p y u₀) (hp_x u₀) x₀
  let q : ℝ → ℝ := fun s ↦ ‖φ s - h u₀‖ ^ 2
  have hq_cont : Continuous q := continuous_integrand_converseLyapunov p h Kpx hp_x x₀ u₀
  have hshift : ∀ r : ℝ, converseLyapunov p h Kpx hp_x M lam (φ r) u₀ =
      (∫ s in (0 : ℝ)..(T + r), q s) - ∫ s in (0 : ℝ)..r, q s := fun r ↦ by
    rw [converseLyapunov_def]
    have hcongr : (fun τ : ℝ ↦ ‖globalSolution (fun y ↦ p y u₀) (hp_x u₀) (φ r) τ - h u₀‖ ^ 2) =
        fun τ : ℝ ↦ q (τ + r) := by
      ext τ; dsimp [q, φ]; rw [← globalSolution_add (fun y ↦ p y u₀) (hp_x u₀) x₀ r τ, add_comm]
    rw [hcongr, intervalIntegral.integral_comp_add_right, zero_add,
      ← intervalIntegral.integral_add_adjacent_intervals (hq_cont.intervalIntegrable 0 r)
        (hq_cont.intervalIntegrable r (T + r))]; ring
  have hd1 : HasDerivAt (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, q s) (q 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hq_cont.intervalIntegrable _ _)
      (hq_cont.stronglyMeasurableAtFilter _ _) hq_cont.continuousAt
  have hd2_base : HasDerivAt (fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, q s) (q T) (T + 0) :=
    (add_zero T).symm ▸ intervalIntegral.integral_hasDerivAt_right (hq_cont.intervalIntegrable _ _)
      (hq_cont.stronglyMeasurableAtFilter _ _) hq_cont.continuousAt
  have hd2 : HasDerivAt (fun r : ℝ ↦ ∫ s in (0 : ℝ)..(T + r), q s) (q T) 0 := by
    simpa only [Function.comp_def, mul_one] using hd2_base.comp 0 ((hasDerivAt_id 0).const_add T)
  simpa only [q, φ, T, globalSolution_zero] using
    (hd2.sub hd1).congr_of_eventuallyEq (Eventually.of_forall hshift)

/-- **Interconnected upper-right Dini dissipation inequality for `ODE.converseLyapunov`**: along
any curves `x : ℝ → X` and `u : ℝ → U` with right-hand derivatives `p (x t) (u t)` and `u'` at `t`,
`D^+ (W(x(·), u(·)))(t) ≤ -(1 / 2) * ‖x t - h (u t)‖ ^ 2 + 2 * C_lip * ‖x t - h (u t)‖ * ‖u'‖`. -/
theorem upperRightDini_converseLyapunov_le (p : X → U → X) (h : U → X) (Kpx : ℝ≥0)
    (hp_x : ∀ u, LipschitzWith Kpx (fun y ↦ p y u)) {Lpu Lh M lam : ℝ}
    (hLpu : 0 ≤ Lpu) (hLh : 0 ≤ Lh) (hM : 0 < M) (hlam : 0 < lam)
    (hp_u : ∀ x u₁ u₂, ‖p x u₁ - p x u₂‖ ≤ Lpu * ‖u₁ - u₂‖)
    (hh_lip : ∀ u₁ u₂, ‖h u₁ - h u₂‖ ≤ Lh * ‖u₁ - u₂‖)
    (hges : ∀ (u : U) (x₀ : X) (γ : ℝ → X), γ 0 = x₀ →
      (∀ t ≥ 0, HasDerivWithinAt γ (p (γ t) u) (Ici 0) t) →
      ∀ t ≥ 0, ‖γ t - h u‖ ≤ M * ‖x₀ - h u‖ * Real.exp (-lam * t))
    {x : ℝ → X} {u : ℝ → U} {u' : U} {t : ℝ}
    (hx : HasDerivWithinAt x (p (x t) (u t)) (Ici t) t)
    (hu : HasDerivWithinAt u u' (Ici t) t) :
    Real.upperRightDini (fun s ↦ converseLyapunov p h Kpx hp_x M lam (x s) (u s)) t ≤
      ((-(1 / 2 : ℝ) * ‖x t - h (u t)‖ ^ 2 +
        2 * converseLipConst Kpx Lpu Lh M lam * ‖x t - h (u t)‖ * ‖u'‖ : ℝ) : EReal) := by
  let W := converseLyapunov p h Kpx hp_x M lam
  let T : ℝ := converseHorizon M lam; have hT_pos : 0 < T := converseHorizon_pos M hlam
  let C : ℝ := converseLipConst Kpx Lpu Lh M lam
  let φ : ℝ → X := globalSolution (fun y ↦ p y (u t)) (hp_x (u t)) (x t)
  let g_flow : ℝ → ℝ := fun s ↦ W (φ (s - t)) (u t)
  let α : ℝ → ℝ := fun s ↦ s - t; have hα : HasDerivAt α 1 t := (hasDerivAt_id' t).sub_const t
  have hg_d : HasDerivAt g_flow (‖φ T - h (u t)‖ ^ 2 - ‖x t - h (u t)‖ ^ 2) t := by
    have h0 : HasDerivAt (fun r : ℝ ↦ W (φ r) (u t))
        (‖φ T - h (u t)‖ ^ 2 - ‖x t - h (u t)‖ ^ 2) (α t) := by
      dsimp [α]; rw [sub_self]
      exact hasDerivAt_converseLyapunov_flow p h Kpx hp_x M lam (x t) (u t)
    simpa only [g_flow, α, Function.comp_def, mul_one] using h0.comp t hα
  have hsub : Ioi t ⊆ Ici t \ {t} := fun _ (hs : t < _) ↦ ⟨hs.le, ne_of_gt hs⟩
  have hg_slope : Tendsto (slope g_flow t) (𝓝[>] t)
      (𝓝 (‖φ T - h (u t)‖ ^ 2 - ‖x t - h (u t)‖ ^ 2)) :=
    (hasDerivAt_iff_tendsto_slope.mp hg_d).mono_left
      (nhdsWithin_mono t fun _ (hs : t < _) ↦ ne_of_gt hs)
  have hφ_sub_x : HasDerivWithinAt (fun s ↦ x s - φ (s - t)) 0 (Ici t) t := by
    have h1 : HasDerivAt φ (p (x t) (u t)) (α t) := by
      dsimp [α]; rw [sub_self]
      simpa only [φ, globalSolution_zero] using
        hasDerivAt_globalSolution (fun y ↦ p y (u t)) (hp_x (u t)) (x t) 0
    have hφ_at : HasDerivAt (fun s ↦ φ (s - t)) (p (x t) (u t)) t := by
      simpa only [α, Function.comp_def, one_smul] using h1.scomp t hα
    exact (hx.sub hφ_at.hasDerivWithinAt).congr_deriv (sub_self _)
  have hx_err_slope : Tendsto (fun s ↦ ‖slope (fun r ↦ x r - φ (r - t)) t s‖) (𝓝[>] t) (𝓝 0) := by
    simpa only [norm_zero] using
      ((hasDerivWithinAt_iff_tendsto_slope.mp hφ_sub_x).mono_left (nhdsWithin_mono t hsub)).norm
  have hu_slope : Tendsto (fun s ↦ ‖slope u t s‖) (𝓝[>] t) (𝓝 ‖u'‖) :=
    ((hasDerivWithinAt_iff_tendsto_slope.mp hu).mono_left (nhdsWithin_mono t hsub)).norm
  have hx_cont : Tendsto x (𝓝[>] t) (𝓝 (x t)) :=
    hx.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono t fun _ (hs : t < _) ↦ hs.le)
  have hu_cont : Tendsto u (𝓝[>] t) (𝓝 (u t)) :=
    hu.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono t fun _ (hs : t < _) ↦ hs.le)
  have hh_cont : Continuous h := (LipschitzWith.of_dist_le_mul (K := Lh.toNNReal) fun u₁ u₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLh]; exact hh_lip u₁ u₂).continuous
  have hφ_cont : Tendsto (fun s ↦ φ (s - t)) (𝓝[>] t) (𝓝 (x t)) := by
    have hc : Continuous (fun s ↦ φ (s - t)) :=
      (continuous_globalSolution_apply _ _ (x t)).comp (continuous_id.sub continuous_const)
    exact (show φ (t - t) = x t by simp [φ]) ▸
      (hc.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds
  let A_fn : ℝ → ℝ := fun s ↦ ‖x s - h (u s)‖ + ‖φ (s - t) - h (u t)‖
  let rhs : ℝ → ℝ := fun s ↦ slope g_flow t s +
    C * A_fn s * (‖slope (fun r ↦ x r - φ (r - t)) t s‖ + ‖slope u t s‖)
  have hrhs_lim : Tendsto rhs (𝓝[>] t)
      (𝓝 ((‖φ T - h (u t)‖ ^ 2 - ‖x t - h (u t)‖ ^ 2) +
        C * (‖x t - h (u t)‖ + ‖x t - h (u t)‖) * (0 + ‖u'‖))) :=
    hg_slope.add (((((hx_cont.sub (hh_cont.continuousAt.tendsto.comp hu_cont)).norm.add
      (hφ_cont.sub tendsto_const_nhds).norm).const_mul C).mul (hx_err_slope.add hu_slope)))
  have hφT_le : ‖φ T - h (u t)‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x t - h (u t)‖ ^ 2 := by
    have h1 := hges (u t) (x t) φ (globalSolution_zero _ _ _)
      (fun r _ ↦ (hasDerivAt_globalSolution _ _ (x t) r).hasDerivWithinAt) T hT_pos.le
    calc ‖φ T - h (u t)‖ ^ 2 ≤ (M * ‖x t - h (u t)‖ * Real.exp (-lam * T)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (M ^ 2 * Real.exp (-2 * lam * T)) * ‖x t - h (u t)‖ ^ 2 := by
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; ring_nf
      _ ≤ (1 / 2 : ℝ) * ‖x t - h (u t)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (sq_mul_exp_converseHorizon_le hM hlam) (sq_nonneg _)
  have hlim_bound : (‖φ T - h (u t)‖ ^ 2 - ‖x t - h (u t)‖ ^ 2) +
      C * (‖x t - h (u t)‖ + ‖x t - h (u t)‖) * (0 + ‖u'‖) ≤
      -(1 / 2 : ℝ) * ‖x t - h (u t)‖ ^ 2 + 2 * C * ‖x t - h (u t)‖ * ‖u'‖ := by linarith
  have hev : ∀ᶠ s in 𝓝[>] t, slope (fun r ↦ W (x r) (u r)) t s ≤ rhs s := by
    filter_upwards [self_mem_nhdsWithin] with s (hts : t < s)
    have hpos : 0 < s - t := sub_pos.mpr hts
    have hg_at_t : g_flow t = W (x t) (u t) := by simp [g_flow, φ]
    have hW_sub : W (x s) (u s) - g_flow s ≤
        C * A_fn s * (‖(x s - φ (s - t)) - (x t - φ (t - t))‖ + ‖u s - u t‖) := by
      have hzero : x t - φ (t - t) = 0 := by simp [φ]
      rw [hzero, sub_zero]
      exact (le_abs_self _).trans (abs_converseLyapunov_sub_le p h Kpx hp_x hLpu hLh hM hlam
        hp_u hh_lip hges (x s) (φ (s - t)) (u s) (u t))
    have hsl1 : ‖slope (fun r ↦ x r - φ (r - t)) t s‖ =
        ‖(x s - φ (s - t)) - (x t - φ (t - t))‖ / (s - t) := by
      rw [slope_def_module, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_eq_div]
    have hsl2 : ‖slope u t s‖ = ‖u s - u t‖ / (s - t) := by
      rw [slope_def_module, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_eq_div]
    have hdiv := div_le_div_of_nonneg_right
      (show W (x s) (u s) - W (x t) (u t) ≤ (g_flow s - g_flow t) +
        C * A_fn s * (‖(x s - φ (s - t)) - (x t - φ (t - t))‖ + ‖u s - u t‖) by
          rw [hg_at_t]; linarith) hpos.le
    dsimp [rhs]; rw [slope_def_field, slope_def_field, hsl1, hsl2]
    exact hdiv.trans_eq (by rw [add_div, mul_div_assoc, add_div])
  exact (Filter.limsup_le_limsup (hev.mono fun _ hs ↦ EReal.coe_le_coe_iff.mpr hs)
    (by isBoundedDefault) (by isBoundedDefault)).trans <|
    (EReal.tendsto_coe.mpr hrhs_lim).limsup_eq.trans_le (EReal.coe_le_coe_iff.mpr hlim_bound)

end ConverseLyapunovDini

/-! ## 3. Concrete Active and Sharpness Witnesses -/

section Witnesses

/-- **Active parameterized linear damping witness**: for `p x u = -(x - u)` and `h u = u` on `ℝ`
(`Kpx = 1`, `Lpu = 1`, `Lh = 1`, `M = 1`, `lam = 1`), all hypotheses of
`converseLyapunov_sandwich`, `abs_converseLyapunov_sub_le`, and
`upperRightDini_converseLyapunov_le` hold jointly, producing a strictly positive converse Lyapunov
certificate off `{x = u}` with strict upper-right Dini decay along frozen-`u` trajectories. -/
theorem converseLyapunov_linear_damping_witness :
    let p : ℝ → ℝ → ℝ := fun x u ↦ -(x - u)
    let h : ℝ → ℝ := id
    ∃ (hp_x : ∀ u : ℝ, LipschitzWith 1 (fun x ↦ p x u)),
      let W := converseLyapunov p h 1 hp_x 1 1
      (0 < converseLowerConst 1 1 1 ∧ 0 < converseUpperConst 1 1 ∧
        0 < converseLipConst 1 1 1 1 1) ∧
      (∀ x u : ℝ,
        converseLowerConst 1 1 1 * ‖x - h u‖ ^ 2 ≤ W x u ∧
          W x u ≤ converseUpperConst 1 1 * ‖x - h u‖ ^ 2) ∧
      (0 < W 1 0) ∧
      (∀ x x' u u' : ℝ,
        |W x u - W x' u'| ≤
          converseLipConst 1 1 1 1 1 * (‖x - h u‖ + ‖x' - h u'‖) * (‖x - x'‖ + ‖u - u'‖)) ∧
      (∀ (x₀ u₀ : ℝ) (t : ℝ),
        let x : ℝ → ℝ := fun s ↦ u₀ + (x₀ - u₀) * Real.exp (-s)
        Real.upperRightDini (fun s ↦ W (x s) u₀) t ≤
          ((-(1 / 2 : ℝ) * ‖x t - h u₀‖ ^ 2 : ℝ) : EReal)) := by
  intro p h
  have hp_x : ∀ u : ℝ, LipschitzWith 1 (fun x : ℝ ↦ p x u) := fun u ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [p, NNReal.coe_one, one_mul, Real.dist_eq]
      rw [show -(x - u) - -(y - u) = -(x - y) by ring, abs_neg]
  refine ⟨hp_x, ?_⟩
  let W := converseLyapunov p h 1 hp_x 1 1
  have hp_u : ∀ x u₁ u₂ : ℝ, ‖p x u₁ - p x u₂‖ ≤ 1 * ‖u₁ - u₂‖ := fun x u₁ u₂ ↦ by
    simp only [p, one_mul, Real.norm_eq_abs, show -(x - u₁) - -(x - u₂) = u₁ - u₂ by ring, le_rfl]
  have hh_lip : ∀ u₁ u₂ : ℝ, ‖h u₁ - h u₂‖ ≤ 1 * ‖u₁ - u₂‖ := fun _ _ ↦ by simp [h]
  have heq : ∀ u : ℝ, p (h u) u = 0 := fun u ↦ by simp [p, h]
  have hges : ∀ (u x₀ : ℝ) (γ : ℝ → ℝ), γ 0 = x₀ →
      (∀ t ≥ 0, HasDerivWithinAt γ (p (γ t) u) (Ici 0) t) →
      ∀ t ≥ 0, ‖γ t - h u‖ ≤ 1 * ‖x₀ - h u‖ * Real.exp (-1 * t) := by
    intro u x₀ γ hγ0 hγd t ht
    let f : ℝ → ℝ := fun s ↦ γ s - u; let g : ℝ → ℝ := fun s ↦ (f s) ^ 2
    have hf_cont : ContinuousOn f (Icc 0 t) :=
      (ContinuousOn.sub (fun s hs ↦ (hγd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
        continuousOn_const)
    have hf_d : ∀ s ∈ Ico 0 t, HasDerivWithinAt f (-(f s)) (Ici s) s := fun s hs ↦ by
      simpa only [f, p] using ((hγd s hs.1).mono (Ici_subset_Ici.mpr hs.1)).sub_const u
    have hsq := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := g) (lam := 2) (hf_cont.pow 2)
      (fun s hs ↦ ((hf_d s hs).pow 2).congr_deriv (by dsimp [g]; ring))
      (fun _ _ ↦ le_rfl) ⟨ht, le_rfl⟩
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sub_zero] at hsq
    refine (show ‖γ t - h u‖ ^ 2 = g t by simp [g, f, h]).trans_le (hsq.trans_eq ?_)
    rw [one_mul, mul_pow, ← Real.exp_nat_mul]
    simp only [g, f, h, hγ0, id_eq, Real.norm_eq_abs, sq_abs]; congr 1; ring_nf
  have hsand := converseLyapunov_sandwich p h 1 hp_x zero_lt_one zero_lt_one heq hges
  have hW10_pos : 0 < W 1 0 := by
    have hlow : converseLowerConst 1 1 1 * ‖(1 : ℝ) - h 0‖ ^ 2 ≤ W 1 0 := (hsand 1 0).1
    have hn : ‖(1 : ℝ) - h 0‖ ^ 2 = 1 := by simp [h]
    nlinarith [converseLowerConst_pos 1 1 zero_lt_one]
  refine ⟨⟨converseLowerConst_pos 1 1 zero_lt_one, converseUpperConst_pos zero_lt_one zero_lt_one,
      converseLipConst_pos 1 1 1 zero_lt_one zero_lt_one⟩, hsand, hW10_pos,
    abs_converseLyapunov_sub_le p h 1 hp_x zero_le_one zero_le_one zero_lt_one zero_lt_one
      hp_u hh_lip hges, fun x₀ u₀ t ↦ ?_⟩
  let x : ℝ → ℝ := fun s ↦ u₀ + (x₀ - u₀) * Real.exp (-s)
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have hx_d : HasDerivAt x (p (x t) u₀) t :=
    ((h1.const_mul (x₀ - u₀)).const_add u₀).congr_deriv (by dsimp [p, x]; ring)
  simpa only [norm_zero, mul_zero, add_zero] using upperRightDini_converseLyapunov_le p h 1 hp_x
    zero_le_one zero_le_one zero_lt_one zero_lt_one hp_u hh_lip hges hx_d.hasDerivWithinAt
    (hasDerivAt_const t u₀).hasDerivWithinAt

/-- **Sharpness witness for uniform exponential stability**: for `p x u = 0` with `h u = u` on `ℝ`,
no `W : ℝ → ℝ → ℝ` and `c₁, c₃ > 0` can satisfy `c₁ * |x - u| ^ 2 ≤ W x u` and
`D^+ (W(x(·), u(·)))(t) ≤ -c₃ * |x(t) - u(t)| ^ 2` along `x(t) = 1`, `u(t) = 0`. -/
theorem not_converseLyapunov_zero_field_witness :
    let p : ℝ → ℝ → ℝ := fun _ _ ↦ 0; let h : ℝ → ℝ := id
    (∀ u : ℝ, p (h u) u = 0) ∧
    ¬ ∃ (W : ℝ → ℝ → ℝ) (c₁ c₃ : ℝ), 0 < c₁ ∧ 0 < c₃ ∧
      (∀ x u : ℝ, c₁ * |x - h u| ^ 2 ≤ W x u) ∧
      (let x : ℝ → ℝ := fun _ ↦ 1; let u : ℝ → ℝ := fun _ ↦ 0
       (∀ t : ℝ, HasDerivAt x (p (x t) (u t)) t) ∧
       (∀ t : ℝ, Real.upperRightDini (fun s ↦ W (x s) (u s)) t ≤
         ((-c₃ * |x t - h (u t)| ^ 2 : ℝ) : EReal))) := by
  refine ⟨fun _ ↦ rfl, ?_⟩
  rintro ⟨W, c₁, c₃, _, hc₃, _, -, hdini⟩
  have hd0 : (0 : EReal) ≤ ((-c₃ * |(1 : ℝ) - 0| ^ 2 : ℝ) : EReal) := by
    simpa only [Real.upperRightDini_const, id_eq] using hdini 0
  have hle : (0 : ℝ) ≤ -c₃ * |(1 : ℝ) - 0| ^ 2 := EReal.coe_nonneg.mp hd0
  norm_num at hle; linarith

end Witnesses
end ODE
