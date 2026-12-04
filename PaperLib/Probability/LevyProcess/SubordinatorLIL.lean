module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.LevyProcess.FirstHittingSubordinator

import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power

/-!
# Bertoin's Law of the Iterated Logarithm for Subordinators

Bertoin's law of the iterated logarithm at $+\infty$ for subordinators whose Bernstein Laplace
exponent $f$ is regularly varying of index $\gamma \in (0, 1)$ at $0^+$ (Bertoin, *Lévy Processes*,
1996, Ch. III, Theorem 14; Fristedt–Pruitt 1971) under standard Lean axioms. For any local inverse
$\varphi$ of $f$ near $0^+$ and $g(t) = \log(\log t) / \varphi(t^{-1} \log(\log t))$, almost surely
$\liminf_{t \to \infty} D_t / g(t) = \gamma (1 - \gamma)^{(1 - \gamma) / \gamma}$ in `EReal` and
`ℝ`, simplifying on $f(s) = s^\gamma$ to $g(t) = t^{1 / \gamma} (\log \log t)^{1 - 1 / \gamma}$.

## Main declarations

* `ProbabilityTheory.subordinatorLILScale`, `ProbabilityTheory.subordinatorLILScale_def`,
  `ProbabilityTheory.subordinatorLILScale_apply`
* `ProbabilityTheory.invFunOn_bernstein_eventually_nhdsGT_zero`
* `ProbabilityTheory.bertoin_liminf_subordinator_ereal`,
  `ProbabilityTheory.bertoin_liminf_subordinator`,
  `ProbabilityTheory.bertoin_liminf_subordinator_invFunOn`
* `ProbabilityTheory.rpow_bernstein_regularlyVarying_and_lilScale`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Scaling function and Bernstein local inverse -/

/-- Scaling function `g(t) = log (log t) / φ (t⁻¹ * log (log t))` in Bertoin's subordinator LIL. -/
def subordinatorLILScale (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.log (Real.log t) / φ (t⁻¹ * Real.log (Real.log t))

/-- Unapplied definitional unfolding of `subordinatorLILScale`. -/
theorem subordinatorLILScale_def (φ : ℝ → ℝ) :
    subordinatorLILScale φ = fun t ↦ Real.log (Real.log t) / φ (t⁻¹ * Real.log (Real.log t)) := by
  rfl

/-- Pointwise evaluation of `subordinatorLILScale φ t`. -/
@[simp, grind =] theorem subordinatorLILScale_apply (φ : ℝ → ℝ) (t : ℝ) :
    subordinatorLILScale φ t = Real.log (Real.log t) / φ (t⁻¹ * Real.log (Real.log t)) := by rfl

private theorem bernstein_pos_on_Ioi_of_exists_pos {f : ℝ → ℝ} (hf : TauCeti.IsBernsteinFunction f)
    (hex : ∃ s > 0, 0 < f s) {x : ℝ} (hx : 0 < x) : 0 < f x := by
  rcases hex with ⟨s, hs0, hfs⟩
  rcases le_total s x with hsx | hxs
  · exact hfs.trans_le (hf.monotoneOn hs0.le hx.le hsx)
  · have hle := hf.apply_le_div_mul_apply hx hxs
    by_contra hnp; rw [le_antisymm (not_lt.mp hnp) (hf.nonneg hx.le), mul_zero] at hle
    linarith [div_pos hs0 hx]

private theorem bernstein_deriv_pos_on_Ioi {f : ℝ → ℝ} (hf : TauCeti.IsBernsteinFunction f)
    (hf0 : f 0 = 0) (hex : ∃ s > 0, 0 < f s) {x : ℝ} (hx : 0 < x) : 0 < deriv f x := by
  obtain ⟨μ, hμ⟩ := TauCeti.exists_representsLaplaceOnIoi_of_isCompletelyMonotoneOnIoi
    hf.deriv_isCompletelyMonotoneOnIoi
  by_contra hnp; have hd0 : deriv f x = 0 := le_antisymm (not_lt.mp hnp) (hf.deriv_nonneg hx)
  have hlap0 : ∫ p : ℝ≥0, Real.exp (-(x * (p : ℝ))) ∂μ = 0 := by
    rw [← TauCeti.laplaceTransform_apply, ← hμ.eq_laplaceTransform hx, hd0]
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _) (hμ.integrable hx)).mp hlap0
  have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp (by
    have hnot : ∀ᵐ p ∂μ, False := hae0.mono fun p hp ↦ (Real.exp_pos _).ne' hp
    simpa [ae_iff] using hnot)
  rcases hex with ⟨s, hs0, hfs⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope f hs0
    (hf.continuousOn.mono Icc_subset_Ici_self) (hf.differentiableOn.mono fun _ hu ↦ hu.1)
  have hc0 : deriv f c = 0 := by
    rw [hμ.eq_laplaceTransform hc_mem.1, hμ0, TauCeti.laplaceTransform_zero_measure]
  rw [hc0, hf0, sub_zero, sub_zero] at hc_eq; linarith [div_pos hfs hs0]

private theorem bernstein_strictMonoOn_Ici {f : ℝ → ℝ} (hf : TauCeti.IsBernsteinFunction f)
    (hf0 : f 0 = 0) (hex : ∃ s > 0, 0 < f s) : StrictMonoOn f (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) hf.continuousOn fun x hx ↦
    bernstein_deriv_pos_on_Ioi hf hf0 hex (by rwa [interior_Ici] at hx)

/-- Canonical local inverse property of `Function.invFunOn f (Ici 0)` near `0+` for any nonzero
Bernstein function `f` with `f 0 = 0`. -/
theorem invFunOn_bernstein_eventually_nhdsGT_zero {f : ℝ → ℝ} (hf : TauCeti.IsBernsteinFunction f)
    (hf0 : f 0 = 0) (hex : ∃ s > 0, 0 < f s) :
    ∀ᶠ y in 𝓝[>] (0 : ℝ),
      0 < Function.invFunOn f (Ici 0) y ∧ f (Function.invFunOn f (Ici 0) y) = y := by
  filter_upwards [Ioo_mem_nhdsGT (bernstein_pos_on_Ioi_of_exists_pos hf hex zero_lt_one)]
    with y ⟨hy0, hy1⟩
  rcases intermediate_value_Icc zero_le_one (hf.continuousOn.mono Icc_subset_Ici_self)
    ⟨hf0.symm ▸ hy0.le, hy1.le⟩ with ⟨x, hx_mem, hfx⟩
  have hinv := Function.invFunOn_pos (f := f) (s := Ici (0 : ℝ)) ⟨x, hx_mem.1, hfx⟩
  exact ⟨(eq_or_lt_of_le hinv.1).resolve_left fun h0 ↦ hy0.ne' (by rw [← hinv.2, ← h0, hf0]),
    hinv.2⟩

/-! ### Section 2: Karamata monotone-density derivatives and local-inverse regular variation -/

private theorem tendsto_const_mul_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun y : ℝ ↦ c * y) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((continuous_const.mul continuous_id').tendsto 0).mono_left nhdsWithin_le_nhds
      |>.trans_eq (by simp))
    (by filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y); exact mul_pos hc hy)

private theorem tendsto_mul_div_of_signed_antitoneOn_Ioi {f g : ℝ → ℝ} {ρ σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hf_cont : ContinuousOn f (Ioi 0))
    (hf_deriv : ∀ x > 0, HasDerivAt f (σ * g x) x) (hg_anti : AntitoneOn g (Ioi 0))
    (hrv : Asymptotics.IsRegularlyVaryingAtZero f ρ) :
    Tendsto (fun x ↦ x * g x / f x) (𝓝[>] (0 : ℝ)) (𝓝 (σ * ρ)) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hd : HasDerivAt (fun t : ℝ ↦ σ * ((1 + t) ^ ρ - 1)) (σ * ρ) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add 1
      convert ((h1.rpow_const (p := ρ) (Or.inl (by norm_num))).sub_const 1).const_mul σ using 1
      rw [add_zero, Real.one_rpow]; ring
    have hlim : Tendsto (fun ε : ℝ ↦ σ * ((1 + ε) ^ ρ - 1) / ε) (𝓝[>] 0) (𝓝 (σ * ρ)) :=
      hd.tendsto_slope_zero_right.congr' (Filter.Eventually.of_forall fun ε ↦ by
        simp only [smul_eq_mul, zero_add, add_zero, Real.one_rpow, sub_self, mul_zero, sub_zero]
        ring)
    obtain ⟨ε, hε0, hε_gt⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
        ((tendsto_order.mp hlim).1 a ha))
    have hev_div := (tendsto_order.mp
      ((((hrv.tendsto_div (by linarith [hε0.1] : 0 < 1 + ε)).sub_const 1).const_mul σ).div_const
        ε)).1 a hε_gt
    filter_upwards [self_mem_nhdsWithin, hrv.eventually_pos, hev_div] with x (hx0 : 0 < x) hfx hdiv
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f (fun u ↦ σ * g u)
      (by nlinarith [hε0.1] : x < (1 + ε) * x) (hf_cont.mono fun u hu ↦ hx0.trans_le hu.1)
      (fun u hu ↦ hf_deriv u (hx0.trans hu.1))
    have hgc_le : g c ≤ g x := hg_anti hx0 (hx0.trans hc_mem.1) hc_mem.1.le
    have hgc_eq : g c = σ * (f ((1 + ε) * x) - f x) / (ε * x) := by
      rw [show (1 + ε) * x - x = ε * x by ring] at hc_eq
      calc g c = σ * (σ * g c) := by rw [← mul_assoc, hσ2, one_mul]
        _ = σ * (f ((1 + ε) * x) - f x) / (ε * x) := by rw [hc_eq, mul_div_assoc]
    refine hdiv.trans_le ((div_le_div_iff₀ hε0.1 hfx).mpr ?_)
    have hεx : 0 < ε * x := mul_pos hε0.1 hx0
    have h2 := mul_le_mul_of_nonneg_left (hgc_eq ▸ hgc_le) hεx.le
    rw [mul_div_cancel₀ _ hεx.ne'] at h2
    linarith [show x * g x * ε = ε * x * g x by ring,
      show σ * (f ((1 + ε) * x) / f x - 1) * f x = σ * (f ((1 + ε) * x) - f x) by
        rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hfx.ne', one_mul]]
  · have hd : HasDerivAt (fun t : ℝ ↦ σ * (1 - (1 - t) ^ ρ)) (σ * ρ) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 :=
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' 0)).congr_deriv (by ring)
      convert ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
        (h1.rpow_const (p := ρ) (Or.inl (by norm_num)))).const_mul σ using 1
      rw [sub_zero, Real.one_rpow]; ring
    have hlim : Tendsto (fun ε : ℝ ↦ σ * (1 - (1 - ε) ^ ρ) / ε) (𝓝[>] 0) (𝓝 (σ * ρ)) :=
      hd.tendsto_slope_zero_right.congr' (Filter.Eventually.of_forall fun ε ↦ by
        simp only [smul_eq_mul, zero_add, sub_zero, Real.one_rpow, sub_self, mul_zero]
        ring)
    obtain ⟨ε, hε0, hε_lt⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
        ((tendsto_order.mp hlim).2 b hb))
    have h1sub : 0 < 1 - ε := by linarith [hε0.2]
    have hev_div := (tendsto_order.mp
      (((tendsto_const_nhds (x := (1 : ℝ)).sub (hrv.tendsto_div h1sub)).const_mul σ).div_const
        ε)).2 b hε_lt
    filter_upwards [self_mem_nhdsWithin, hrv.eventually_pos, hev_div] with x (hx0 : 0 < x) hfx hdiv
    have hx1_pos : 0 < (1 - ε) * x := mul_pos h1sub hx0
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f (fun u ↦ σ * g u)
      (by nlinarith [hε0.1] : (1 - ε) * x < x) (hf_cont.mono fun u hu ↦ hx1_pos.trans_le hu.1)
      (fun u hu ↦ hf_deriv u (hx1_pos.trans hu.1))
    have hgx_le : g x ≤ g c := hg_anti (hx1_pos.trans hc_mem.1) hx0 hc_mem.2.le
    have hgc_eq : g c = σ * (f x - f ((1 - ε) * x)) / (ε * x) := by
      rw [show x - (1 - ε) * x = ε * x by ring] at hc_eq
      calc g c = σ * (σ * g c) := by rw [← mul_assoc, hσ2, one_mul]
        _ = σ * (f x - f ((1 - ε) * x)) / (ε * x) := by rw [hc_eq, mul_div_assoc]
    refine ((div_le_div_iff₀ hfx hε0.1).mpr ?_).trans_lt hdiv
    have hεx : 0 < ε * x := mul_pos hε0.1 hx0
    have h2 := mul_le_mul_of_nonneg_left (hgc_eq ▸ hgx_le) hεx.le
    rw [mul_div_cancel₀ _ hεx.ne'] at h2
    linarith [show x * g x * ε = ε * x * g x by ring,
      show σ * (1 - f ((1 - ε) * x) / f x) * f x = σ * (f x - f ((1 - ε) * x)) by
        rw [mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hfx.ne']]

private theorem bernstein_tendsto_mul_deriv_div {f : ℝ → ℝ} {γ : ℝ}
    (hf : TauCeti.IsBernsteinFunction f) (hrv : Asymptotics.IsRegularlyVaryingAtZero f γ) :
    Tendsto (fun x ↦ x * deriv f x / f x) (𝓝[>] (0 : ℝ)) (𝓝 γ) := by
  have hcm := hf.deriv_isCompletelyMonotoneOnIoi
  have hanti : AntitoneOn (deriv f) (Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcm.contDiffOn.continuousOn
      ((hcm.contDiffOn.differentiableOn (by simp)).mono interior_subset)
      fun x hx ↦ hcm.deriv_nonpos (by rwa [interior_Ioi] at hx)
  have hf_hd : ∀ x > 0, HasDerivAt f (1 * deriv f x) x := fun x hx ↦ by
    simpa using
      ((hf.contDiffOn.differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
  simpa using tendsto_mul_div_of_signed_antitoneOn_Ioi (Or.inl rfl)
    (hf.continuousOn.mono Ioi_subset_Ici_self) hf_hd hanti hrv

private theorem bernstein_tendsto_neg_sq_mul_iteratedDeriv_two_div {f : ℝ → ℝ} {γ : ℝ}
    (hf : TauCeti.IsBernsteinFunction f) (hγ0 : 0 < γ)
    (hrv : Asymptotics.IsRegularlyVaryingAtZero f γ) :
    Tendsto (fun x ↦ -(x ^ 2 * iteratedDeriv 2 f x) / f x) (𝓝[>] (0 : ℝ))
      (𝓝 (γ * (1 - γ))) := by
  have hcm := hf.deriv_isCompletelyMonotoneOnIoi
  have h1 := bernstein_tendsto_mul_deriv_div hf hrv
  have hrv_df : Asymptotics.IsRegularlyVaryingAtZero (deriv f) (γ - 1) := by
    rw [Asymptotics.isRegularlyVaryingAtZero_iff]
    have hev_pos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < deriv f u := by
      filter_upwards [self_mem_nhdsWithin, hrv.eventually_pos, (tendsto_order.mp h1).1 0 hγ0]
        with u (hu0 : 0 < u) hfu hquot
      exact (mul_pos_iff_of_pos_left hu0).mp ((div_pos_iff_of_pos_right hfu).mp hquot)
    refine ⟨hev_pos, fun c hc ↦ ?_⟩
    have hmap := tendsto_const_mul_nhdsGT_zero hc
    have hcomb : Tendsto (fun u ↦ c⁻¹ *
        (((c * u) * deriv f (c * u) / f (c * u)) / (u * deriv f u / f u) * (f (c * u) / f u)))
        (𝓝[>] 0) (𝓝 (c⁻¹ * (γ / γ * c ^ γ))) :=
      (((h1.comp hmap).div h1 hγ0.ne').mul (hrv.tendsto_div hc)).const_mul c⁻¹
    rw [show c⁻¹ * (γ / γ * c ^ γ) = c ^ (γ - 1) by
      rw [div_self hγ0.ne', one_mul, ← Real.rpow_neg_one, ← Real.rpow_add hc]; congr 1; ring]
      at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hrv.eventually_pos, hev_pos,
      hmap.eventually hrv.eventually_pos] with u (hu0 : 0 < u) hfu hdfu hdfcu
    have := hc.ne'; have := hu0.ne'; have := hfu.ne'; have := hdfu.ne'; have := hdfcu.ne'
    field_simp
  have hcd1 := hcm.contDiffOn
  have hcd2 : ContDiffOn ℝ 2 (deriv (deriv f)) (Ioi 0) :=
    hcd1.deriv_of_isOpen isOpen_Ioi (by simp)
  have hg2_anti : AntitoneOn (fun u ↦ -deriv (deriv f) u) (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcd2.continuousOn.neg
      ((hcd2.differentiableOn (by norm_num)).neg.mono interior_subset) fun x hx ↦ ?_
    have h2 := hcm.neg_one_pow_mul_iteratedDeriv_nonneg 2 (by rwa [interior_Ioi] at hx)
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
    linarith [show deriv (fun u ↦ -deriv (deriv f) u) x = -deriv (deriv (deriv f)) x by simp]
  have hdf_hd : ∀ x > 0, HasDerivAt (deriv f) ((-1) * (-deriv (deriv f) x)) x := fun x hx ↦ by
    simpa using ((hcd1.differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
  have h2_quot : Tendsto (fun x ↦ x * (-deriv (deriv f) x) / deriv f x)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 - γ)) := by
    convert tendsto_mul_div_of_signed_antitoneOn_Ioi (Or.inr rfl) hcd1.continuousOn
      hdf_hd hg2_anti hrv_df using 2; ring
  refine (h1.mul h2_quot).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hrv.eventually_pos, hrv_df.eventually_pos]
    with x (hx0 : 0 < x) hfx hdfx
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have := hx0.ne'; have := hfx.ne'; have := hdfx.ne'; field_simp

private theorem isRegularlyVaryingAtZero_local_inverse {f φ : ℝ → ℝ} {γ : ℝ}
    (hf : TauCeti.IsBernsteinFunction f) (hγ0 : 0 < γ)
    (hrv : Asymptotics.IsRegularlyVaryingAtZero f γ)
    (hφ : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < φ y ∧ f (φ y) = y) :
    Asymptotics.IsRegularlyVaryingAtZero φ (1 / γ) ∧ Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
  obtain ⟨s₀, hs₀, hfs₀⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem self_mem_nhdsWithin hrv.eventually_pos)
  have htend0 : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_order.mpr ⟨fun a ha ↦ hφ.mono fun _ hy ↦ ha.trans hy.1, fun b hb ↦ ?_⟩,
      hφ.mono fun _ hy ↦ hy.1⟩
    filter_upwards [hφ, Ioo_mem_nhdsGT (bernstein_pos_on_Ioi_of_exists_pos hf ⟨s₀, hs₀, hfs₀⟩ hb)]
      with y hy hy_lt
    by_contra hge; linarith [hf.monotoneOn hb.le hy.1.le (not_lt.mp hge), hy.2, hy_lt.2]
  refine ⟨Asymptotics.isRegularlyVaryingAtZero_iff.mpr ⟨hφ.mono fun _ hy ↦ hy.1, fun c hc ↦ ?_⟩,
    htend0⟩
  have hmap_c := tendsto_const_mul_nhdsGT_zero hc
  rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases le_or_gt a 0 with ha0 | ha0
    · filter_upwards [hφ, hmap_c.eventually hφ] with y hy hcy
      exact ha0.trans_lt (div_pos hcy.1 hy.1)
    · have haγ : a ^ γ < c := by
        have hlt := Real.rpow_lt_rpow ha0.le ha hγ0
        rwa [← Real.rpow_mul hc.le, one_div_mul_cancel hγ0.ne', Real.rpow_one] at hlt
      filter_upwards [self_mem_nhdsWithin, hφ, hmap_c.eventually hφ,
        htend0.eventually ((tendsto_order.mp (hrv.tendsto_div ha0)).2 c haγ)]
        with y (hy0 : 0 < y) hy hcy hfa
      by_contra hge
      have hle := hf.monotoneOn hcy.1.le (mul_pos ha0 hy.1).le
        ((div_le_iff₀ hy.1).mp (not_lt.mp hge))
      rw [hcy.2] at hle; rw [hy.2, div_lt_iff₀ hy0] at hfa; linarith
  · have hb0 : 0 < b := (Real.rpow_pos_of_pos hc _).trans hb
    have hbγ : c < b ^ γ := by
      have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg hc.le _) hb hγ0
      rwa [← Real.rpow_mul hc.le, one_div_mul_cancel hγ0.ne', Real.rpow_one] at hlt
    filter_upwards [self_mem_nhdsWithin, hφ, hmap_c.eventually hφ,
      htend0.eventually ((tendsto_order.mp (hrv.tendsto_div hb0)).1 c hbγ)]
      with y (hy0 : 0 < y) hy hcy hfb
    by_contra hle
    have hge := hf.monotoneOn (mul_pos hb0 hy.1).le hcy.1.le ((le_div_iff₀ hy.1).mp (not_lt.mp hle))
    rw [hcy.2] at hge; rw [hy.2, lt_div_iff₀ hy0] at hfb; linarith

/-! ### Section 3: Lower and upper Borel–Cantelli bounds -/

private theorem tendsto_inv_mul_log_log_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (Real.log t)) atTop (𝓝[>] (0 : ℝ)) := by
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hllog : Tendsto (fun t : ℝ ↦ Real.log (Real.log t)) atTop atTop := hlog.comp hlog
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hsq := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).mul
      (Asymptotics.isSlowlyVarying_log.tendsto_rpow_neg_mul_nhds_zero Real.measurable_log
        (by norm_num : (0 : ℝ) < 1 / 2))
    rw [mul_zero] at hsq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq ?_ ?_
    · filter_upwards [hllog.eventually_gt_atTop 0, eventually_gt_atTop 0] with t hll ht0
      exact mul_nonneg (inv_nonneg.mpr ht0.le) hll.le
    · filter_upwards [hlog.eventually_gt_atTop 1, eventually_gt_atTop 1] with t hlt1 ht1
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have hle_ll : Real.log (Real.log t) ≤ Real.log t :=
        (Real.log_le_sub_one_of_pos (zero_lt_one.trans hlt1)).trans (by linarith)
      have ht_inv : t⁻¹ = t ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add ht0, ← Real.rpow_neg_one]; norm_num
      calc t⁻¹ * Real.log (Real.log t) ≤ t⁻¹ * Real.log t :=
            mul_le_mul_of_nonneg_left hle_ll (inv_nonneg.mpr ht0.le)
        _ = t ^ (-(1 / 2 : ℝ)) * (t ^ (-(1 / 2 : ℝ)) * Real.log t) := by rw [ht_inv, mul_assoc]
  · filter_upwards [hllog.eventually_gt_atTop 0, eventually_gt_atTop 0] with t hll ht0
    exact mul_pos (inv_pos.mpr ht0) hll

private theorem subordinatorLILScale_eventually_eq_invFunOn {f φ : ℝ → ℝ}
    (hf : TauCeti.IsBernsteinFunction f) (hf0 : f 0 = 0) (hex : ∃ s > 0, 0 < f s)
    (hφ : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < φ y ∧ f (φ y) = y) :
    subordinatorLILScale φ =ᶠ[atTop] subordinatorLILScale (Function.invFunOn f (Ici 0)) := by
  have heq_y : φ =ᶠ[𝓝[>] (0 : ℝ)] Function.invFunOn f (Ici 0) := by
    filter_upwards [hφ, invFunOn_bernstein_eventually_nhdsGT_zero hf hf0 hex] with y hy hi
    exact (bernstein_strictMonoOn_Ici hf hf0 hex).injOn hy.1.le hi.1.le (hy.2.trans hi.2.symm)
  filter_upwards [tendsto_inv_mul_log_log_nhdsGT_zero.eventually heq_y] with t ht
  simp only [subordinatorLILScale_apply, ht]

private theorem subordinatorLILScale_eventually_pos {φ : ℝ → ℝ}
    (hφ : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < φ y) :
    ∀ᶠ t : ℝ in atTop, 0 < subordinatorLILScale φ t := by
  filter_upwards [(Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0,
    tendsto_inv_mul_log_log_nhdsGT_zero.eventually hφ] with t hll hφt
  exact div_pos hll hφt

private theorem subordinatorLILScale_geometric_bound {f : ℝ → ℝ} {γ q : ℝ}
    (hf : TauCeti.IsBernsteinFunction f) (hf0 : f 0 = 0) (hγ0 : 0 < γ)
    (hrv : Asymptotics.IsRegularlyVaryingAtZero f γ) (hq : 1 < q) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (q ^ n) (q ^ (n + 1)),
      subordinatorLILScale (Function.invFunOn f (Ici 0)) t ≤
        (q ^ (1 / γ) + ε) * subordinatorLILScale (Function.invFunOn f (Ici 0)) (q ^ n) := by
  intro ε hε; let ψ := Function.invFunOn f (Ici 0)
  obtain ⟨s₀, hs₀, hfs₀⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem self_mem_nhdsWithin hrv.eventually_pos)
  have hstrict := bernstein_strictMonoOn_Ici hf hf0 ⟨s₀, hs₀, hfs₀⟩
  have hinv := invFunOn_bernstein_eventually_nhdsGT_zero hf hf0 ⟨s₀, hs₀, hfs₀⟩
  have hrv_ψ := (isRegularlyVaryingAtZero_local_inverse hf hγ0 hrv hinv).1
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqn_atTop : Tendsto (fun n : ℕ ↦ q ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hq
  have hll_ratio : Tendsto (fun n : ℕ ↦
      Real.log (Real.log (q ^ (n + 1))) / Real.log (Real.log (q ^ n))) atTop (𝓝 1) := by
    have hlogq : 0 < Real.log q := Real.log_pos hq
    have hll_qn : Tendsto (fun n : ℕ ↦ Real.log (Real.log (q ^ n))) atTop atTop :=
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp hqn_atTop
    have hsub : Tendsto (fun n : ℕ ↦
        Real.log (Real.log (q ^ (n + 1))) - Real.log (Real.log (q ^ n))) atTop (𝓝 0) :=
      Real.tendsto_log_nat_add_one_sub_log.congr' (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (0 : ℝ) < n := by positivity
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one,
          Real.log_mul hn1.ne' hlogq.ne', Real.log_mul hn0.ne' hlogq.ne']; ring)
    have h1 := (hsub.div_atTop hll_qn).const_add 1; rw [add_zero] at h1
    exact h1.congr' (by
      filter_upwards [hll_qn.eventually_gt_atTop 0] with n hpos
      rw [sub_div, div_self hpos.ne']; ring)
  have hy_to_0 : Tendsto (fun n : ℕ ↦ (q ^ n)⁻¹ * Real.log (Real.log (q ^ n)))
      atTop (𝓝[>] (0 : ℝ)) := tendsto_inv_mul_log_log_nhdsGT_zero.comp hqn_atTop
  have hφ_ratio : Tendsto (fun n : ℕ ↦
      ψ ((q ^ n)⁻¹ * Real.log (Real.log (q ^ n))) /
        ψ (q⁻¹ * ((q ^ n)⁻¹ * Real.log (Real.log (q ^ n))))) atTop (𝓝 (q ^ (1 / γ))) := by
    have h2 := ((hrv_ψ.tendsto_div (inv_pos.mpr hq0)).comp hy_to_0).inv₀
      (Real.rpow_pos_of_pos (inv_pos.mpr hq0) _).ne'
    rw [Real.inv_rpow hq0.le, inv_inv] at h2
    exact h2.congr' (Filter.Eventually.of_forall fun _ ↦ by dsimp; rw [inv_div])
  have hprod := hll_ratio.mul hφ_ratio; rw [one_mul] at hprod
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (tendsto_inv_mul_log_log_nhdsGT_zero.eventually hinv)
  filter_upwards [hqn_atTop.eventually_gt_atTop (Real.exp (Real.exp 1)),
    hqn_atTop.eventually_gt_atTop (max T₀ 1), hy_to_0.eventually hinv,
    ((tendsto_const_mul_nhdsGT_zero (inv_pos.mpr hq0)).comp hy_to_0).eventually hinv,
    (tendsto_order.mp hprod).2 (q ^ (1 / γ) + ε) (by linarith)]
    with n hqn_ee hqn_T₀ hψ1 hψ2 hprod_lt t ht
  dsimp only [Function.comp_apply] at hψ2
  have hqn_pos : 0 < q ^ n := (Real.exp_pos _).trans hqn_ee
  have ht_pos : 0 < t := hqn_pos.trans_le ht.1
  have hlog_qn_gt_e : Real.exp 1 < Real.log (q ^ n) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hqn_ee
  have hll_qn_gt1 : 1 < Real.log (Real.log (q ^ n)) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlog_qn_gt_e
  have hlog_qn_gt1 : 1 < Real.log (q ^ n) :=
    (Real.one_lt_exp_iff.mpr zero_lt_one).trans hlog_qn_gt_e
  have hlog_t_ge : Real.log (q ^ n) ≤ Real.log t := Real.log_le_log hqn_pos ht.1
  have hll_t_ge : Real.log (Real.log (q ^ n)) ≤ Real.log (Real.log t) :=
    Real.log_le_log (zero_lt_one.trans hlog_qn_gt1) hlog_t_ge
  have hll_t_le : Real.log (Real.log t) ≤ Real.log (Real.log (q ^ (n + 1))) :=
    Real.log_le_log (zero_lt_one.trans (hlog_qn_gt1.trans_le hlog_t_ge))
      (Real.log_le_log ht_pos ht.2)
  have hy_ge : q⁻¹ * ((q ^ n)⁻¹ * Real.log (Real.log (q ^ n))) ≤ t⁻¹ * Real.log (Real.log t) := by
    rw [← mul_assoc, ← mul_inv, ← pow_succ']
    exact mul_le_mul (inv_anti₀ ht_pos ht.2) hll_t_ge (zero_lt_one.trans hll_qn_gt1).le
      (inv_nonneg.mpr ht_pos.le)
  have hψt := hT₀ t ((le_max_left T₀ 1).trans (hqn_T₀.le.trans ht.1))
  have hψ_ge : ψ (q⁻¹ * ((q ^ n)⁻¹ * Real.log (Real.log (q ^ n)))) ≤
      ψ (t⁻¹ * Real.log (Real.log t)) := by
    by_contra hgt
    have hstrict_lt := hstrict hψt.1.le hψ2.1.le (not_le.mp hgt)
    change f (ψ (t⁻¹ * Real.log (Real.log t))) <
      f (ψ (q⁻¹ * ((q ^ n)⁻¹ * Real.log (Real.log (q ^ n))))) at hstrict_lt
    linarith [hstrict_lt, hψt.2, hψ2.2, hy_ge]
  have hstep1 : subordinatorLILScale ψ t ≤
      Real.log (Real.log (q ^ (n + 1))) / ψ (q⁻¹ * ((q ^ n)⁻¹ * Real.log (Real.log (q ^ n)))) := by
    rw [subordinatorLILScale_apply]
    exact div_le_div₀ (zero_lt_one.trans (hll_qn_gt1.trans_le (hll_t_ge.trans hll_t_le))).le
      hll_t_le hψ2.1 hψ_ge
  have hstep2 : Real.log (Real.log (q ^ (n + 1))) /
        ψ (q⁻¹ * ((q ^ n)⁻¹ * Real.log (Real.log (q ^ n)))) =
      ((Real.log (Real.log (q ^ (n + 1))) / Real.log (Real.log (q ^ n))) *
        (ψ ((q ^ n)⁻¹ * Real.log (Real.log (q ^ n))) /
          ψ (q⁻¹ * ((q ^ n)⁻¹ * Real.log (Real.log (q ^ n)))))) *
        subordinatorLILScale ψ (q ^ n) := by
    rw [subordinatorLILScale_apply]
    set u₁ := ψ ((q ^ n)⁻¹ * Real.log (Real.log (q ^ n)))
    set u₂ := ψ (q⁻¹ * ((q ^ n)⁻¹ * Real.log (Real.log (q ^ n))))
    have : u₁ ≠ 0 := hψ1.1.ne'; have : u₂ ≠ 0 := hψ2.1.ne'
    have := (zero_lt_one.trans hll_qn_gt1).ne'; field_simp
  exact hstep1.trans (hstep2.trans_le (mul_le_mul_of_nonneg_right hprod_lt.le
    (by rw [subordinatorLILScale_apply]; exact (div_pos (zero_lt_one.trans hll_qn_gt1) hψ1.1).le)))

private theorem bertoin_liminf_ge_eventually {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℝ → Ω → ℝ} {f : ℝ → ℝ} {γ : ℝ} (h : HasSubordinatorLaplaceExponent P D f)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hrv : Asymptotics.IsRegularlyVaryingAtZero f γ) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ t : ℝ in atTop,
      γ * (1 - γ) ^ ((1 - γ) / γ) - 1 / ((k : ℝ) + 1) ≤
        D t ω / subordinatorLILScale (Function.invFunOn f (Ici 0)) t := by
  let ψ := Function.invFunOn f (Ici 0); let cγ := γ * (1 - γ) ^ ((1 - γ) / γ)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  obtain ⟨s₀, hs₀, hfs₀⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem self_mem_nhdsWithin hrv.eventually_pos)
  have hinv := invFunOn_bernstein_eventually_nhdsGT_zero h.isBernsteinFunction
    h.zero_apply ⟨s₀, hs₀, hfs₀⟩
  have hinv_loc := isRegularlyVaryingAtZero_local_inverse h.isBernsteinFunction hγ0 hrv hinv
  refine ae_all_iff.mpr fun k ↦ ?_
  let c := cγ - 1 / ((k : ℝ) + 1)
  rcases le_or_gt c 0 with hc0 | hc0
  · refine Filter.Eventually.of_forall fun ω ↦ ?_
    filter_upwards [eventually_ge_atTop 0,
      subordinatorLILScale_eventually_pos (hinv.mono fun _ hy ↦ hy.1)] with t ht0 hgt
    exact hc0.trans (div_nonneg (h.isSubordinator.nonneg ω ht0) hgt.le)
  · have hc_lt : c < cγ := sub_lt_self cγ (by positivity)
    let c' := (c + cγ) / 2
    have ⟨hc_c', hc'_cγ⟩ : c < c' ∧ c' < cγ := ⟨by dsimp [c']; linarith, by dsimp [c']; linarith⟩
    let r_mid := (1 + c' / c) / 2
    have ⟨hr_gt1, hr_lt⟩ : 1 < r_mid ∧ r_mid < c' / c :=
      ⟨by dsimp [r_mid]; linarith [(one_lt_div hc0).mpr hc_c'],
        by dsimp [r_mid]; linarith [(one_lt_div hc0).mpr hc_c']⟩
    let q := r_mid ^ γ; have hq_gt1 : 1 < q := Real.one_lt_rpow hr_gt1 hγ0
    have hq0 : 0 < q := zero_lt_one.trans hq_gt1; have hlogq : 0 < Real.log q := Real.log_pos hq_gt1
    have hq_pow : q ^ (1 / γ) = r_mid := by
      dsimp [q]; rw [← Real.rpow_mul (zero_lt_one.trans hr_gt1).le, mul_one_div_cancel hγ0.ne',
        Real.rpow_one]
    have hqn_atTop : Tendsto (fun n : ℕ ↦ q ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hq_gt1
    let a₀ := (1 - γ) ^ (-1 / γ); have ha₀_pos : 0 < a₀ := Real.rpow_pos_of_pos h1γ _
    have ha₀_pow : a₀ ^ γ = (1 - γ)⁻¹ := by
      dsimp [a₀]; rw [← Real.rpow_mul h1γ.le, div_mul_cancel₀ (-1 : ℝ) hγ0.ne', Real.rpow_neg_one]
    have hexp_const : a₀ * c' - a₀ ^ γ < -1 := by
      have ha₀_cγ : a₀ * cγ - a₀ ^ γ = -1 := by
        dsimp [a₀, cγ]; rw [ha₀_pow, show (1 - γ) ^ (-1 / γ) * (γ * (1 - γ) ^ ((1 - γ) / γ)) =
          γ * ((1 - γ) ^ (-1 / γ) * (1 - γ) ^ ((1 - γ) / γ)) by ring, ← Real.rpow_add h1γ,
          show -1 / γ + (1 - γ) / γ = (-1 : ℝ) by
            rw [← add_div, show -1 + (1 - γ) = -γ by ring, neg_div, div_self hγ0.ne'],
          Real.rpow_neg_one]
        have := h1γ.ne'; field_simp; ring
      nlinarith [hc'_cγ, ha₀_pos]
    let κ' := (1 - (a₀ * c' - a₀ ^ γ)) / 2; have hκ'_gt1 : 1 < κ' := by dsimp [κ']; linarith
    let y_seq : ℕ → ℝ := fun n ↦ (q ^ n)⁻¹ * Real.log (Real.log (q ^ n))
    let s_seq : ℕ → ℝ := fun n ↦ a₀ * ψ (y_seq n)
    have hy_to0 : Tendsto y_seq atTop (𝓝[>] 0) :=
      tendsto_inv_mul_log_log_nhdsGT_zero.comp hqn_atTop
    have hf_ratio : Tendsto (fun n ↦ f (s_seq n) / y_seq n) atTop (𝓝 (a₀ ^ γ)) :=
      ((hrv.tendsto_div ha₀_pos).comp (hinv_loc.2.comp hy_to0)).congr' (by
        filter_upwards [hy_to0.eventually hinv] with n hn
        dsimp only [Function.comp_apply, s_seq]; rw [hn.2])
    let A : ℕ → Set Ω := fun n ↦ {ω | D (q ^ n) ω ≤ c' * subordinatorLILScale ψ (q ^ n)}
    have hbound_ev : ∀ᶠ n : ℕ in atTop,
        P (A n) ≤ ENNReal.ofReal ((Real.log q) ^ (-κ') * (1 / (n : ℝ) ^ κ')) := by
      have hll_pos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (Real.log (q ^ n)) :=
        ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp hqn_atTop).eventually_gt_atTop 0
      filter_upwards [eventually_ge_atTop 1, hy_to0.eventually hinv,
        (tendsto_order.mp hf_ratio).1 (a₀ * c' + κ') (by dsimp [κ']; linarith), hll_pos]
        with n _ hn_inv hn_f hn_ll
      refine (h.measure_apply_le_le_exp (pow_pos hq0 n).le (mul_pos ha₀_pos hn_inv.1).le
        (c' * subordinatorLILScale ψ (q ^ n))).trans (ENNReal.ofReal_le_ofReal ?_)
      have hexp_arg : s_seq n * (c' * subordinatorLILScale ψ (q ^ n)) - q ^ n * f (s_seq n) =
          (a₀ * c' - f (s_seq n) / y_seq n) * Real.log (Real.log (q ^ n)) := by
        rw [subordinatorLILScale_apply]; dsimp only [s_seq, y_seq]
        set u₁ := ψ ((q ^ n)⁻¹ * Real.log (Real.log (q ^ n)))
        set f₁ := f (a₀ * u₁); have : u₁ ≠ 0 := hn_inv.1.ne'; have := (pow_pos hq0 n).ne'
        have := hn_ll.ne'; field_simp
      have hn_pos : (0 : ℝ) < n := by positivity
      have hexp_eq : Real.exp (-κ' * Real.log (Real.log (q ^ n))) =
          (Real.log q) ^ (-κ') * (1 / (n : ℝ) ^ κ') := by
        rw [Real.log_pow, mul_comm (-κ'), ← Real.rpow_def_of_pos (mul_pos hn_pos hlogq),
          Real.mul_rpow hn_pos.le hlogq.le, mul_comm, Real.rpow_neg hn_pos.le, one_div]
      exact (Real.exp_le_exp.mpr (hexp_arg ▸ mul_le_mul_of_nonneg_right (by linarith)
        hn_ll.le)).trans_eq hexp_eq
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hbound_ev
    have hsum_tail : Summable (fun m : ℕ ↦
        (Real.log q) ^ (-κ') * (1 / ((m + N₁ : ℕ) : ℝ) ^ κ')) :=
      ((Real.summable_one_div_nat_rpow.mpr hκ'_gt1).comp_injective
        (add_left_injective N₁)).mul_left _
    have htsum_tail : (∑' m : ℕ, P (A (m + N₁))) ≠ ∞ := ne_of_lt (lt_of_le_of_lt
      (tsum_le_tsum fun m ↦ hN₁ (m + N₁) (Nat.le_add_left N₁ m))
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_tail ▸ ENNReal.ofReal_lt_top))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (subordinatorLILScale_geometric_bound
      h.isBernsteinFunction h.zero_apply hγ0 hrv hq_gt1 (c' / c - r_mid) (sub_pos.mpr hr_lt))
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
      (subordinatorLILScale_eventually_pos (hinv.mono fun _ hy ↦ hy.1))
    filter_upwards [ae_eventually_notMem htsum_tail] with ω hω
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hω
    let N₀ := max (M₀ + N₁) (max N₂ 1)
    filter_upwards [eventually_ge_atTop (max (q ^ N₀) (max T₁ 1))] with t ht
    have ht_ge_1 : 1 ≤ t := ((le_max_right T₁ 1).trans (le_max_right _ _)).trans ht
    have ht_gt_0 : 0 < t := zero_lt_one.trans_le ht_ge_1
    let n : ℕ := ⌊Real.log t / Real.log q⌋₊
    have hn_ge_N₀ : N₀ ≤ n := Nat.le_floor ((le_div_iff₀ hlogq).mpr
      (Real.log_pow q N₀ ▸ Real.log_le_log (pow_pos hq0 N₀) ((le_max_left _ _).trans ht)))
    have ht_mem : t ∈ Icc (q ^ n) (q ^ (n + 1)) :=
      ⟨(Real.log_le_log_iff (pow_pos hq0 n) ht_gt_0).mp (Real.log_pow q n ▸
        (le_div_iff₀ hlogq).mp (Nat.floor_le (div_nonneg (Real.log_nonneg ht_ge_1) hlogq.le))),
      (Real.log_le_log_iff ht_gt_0 (pow_pos hq0 (n + 1))).mp (by
        rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
        exact ((div_lt_iff₀ hlogq).mp (Nat.lt_floor_add_one _)).le)⟩
    have hn_ge_MN1 : M₀ + N₁ ≤ n := (le_max_left _ _).trans hn_ge_N₀
    have hn_not_A : ω ∉ A n := by
      rw [← Nat.sub_add_cancel (by omega : N₁ ≤ n)]; exact hM₀ (n - N₁) (by omega)
    have hgt_ub : subordinatorLILScale ψ t ≤ (c' / c) * subordinatorLILScale ψ (q ^ n) := by
      have h1 := hN₂ n (((le_max_left N₂ 1).trans (le_max_right _ _)).trans hn_ge_N₀) t ht_mem
      rwa [hq_pow, show r_mid + (c' / c - r_mid) = c' / c by ring] at h1
    rw [le_div_iff₀ (hT₁ t (((le_max_left T₁ 1).trans (le_max_right _ _)).trans ht))]
    calc c * subordinatorLILScale ψ t ≤ c * ((c' / c) * subordinatorLILScale ψ (q ^ n)) :=
          mul_le_mul_of_nonneg_left hgt_ub hc0.le
      _ = c' * subordinatorLILScale ψ (q ^ n) := by rw [← mul_assoc, mul_div_cancel₀ _ hc0.ne']
      _ ≤ D (q ^ n) ω := (not_le.mp hn_not_A).le
      _ ≤ D t ω := h.isSubordinator.monotoneOn ω (pow_pos hq0 n).le ht_gt_0.le ht_mem.1

private theorem exp_nat_rpow_div_succ_eventually_le {β : ℝ} (hβ : 1 < β) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp ((n : ℝ) ^ β) / Real.exp (((n + 1 : ℕ) : ℝ) ^ β) ≤ (n : ℝ) ^ (-4 : ℝ) := by
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hdecay := (Asymptotics.isSlowlyVarying_log.tendsto_rpow_neg_mul_nhds_zero
    Real.measurable_log hβ1).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_order.mp hdecay).2 (β / 4) (by positivity)] with n hn1 hlt_log
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ β)
    (fun x : ℝ ↦ β * x ^ (β - 1)) (lt_add_of_pos_right (n : ℝ) zero_lt_one)
    (fun u hu ↦ (Real.continuousAt_rpow_const u β
      (Or.inl (hn0.trans_le hu.1).ne')).continuousWithinAt)
    (fun u hu ↦ Real.hasDerivAt_rpow_const (Or.inl (hn0.trans hu.1).ne'))
  have hdiff_ge : β * (n : ℝ) ^ (β - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ β - (n : ℝ) ^ β := by
    rw [Nat.cast_add, Nat.cast_one]; rw [show (n : ℝ) + 1 - (n : ℝ) = 1 by ring, div_one] at hc_eq
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0.le hc_mem.1.le hβ1.le)
      (zero_lt_one.trans hβ).le).trans_eq hc_eq
  have hlog_le : 4 * Real.log (n : ℝ) ≤ β * (n : ℝ) ^ (β - 1) := by
    dsimp only [Function.comp_apply] at hlt_log
    have hmul := mul_lt_mul_of_pos_left hlt_log (by positivity : 0 < 4 * (n : ℝ) ^ (β - 1))
    have hrp : (n : ℝ) ^ (β - 1) * (n : ℝ) ^ (-(β - 1)) = 1 := by
      rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
    linarith [show (4 * (n : ℝ) ^ (β - 1)) * ((n : ℝ) ^ (-(β - 1)) * Real.log (n : ℝ)) =
        4 * Real.log (n : ℝ) by
      calc _ = 4 * (((n : ℝ) ^ (β - 1) * (n : ℝ) ^ (-(β - 1))) * Real.log (n : ℝ)) := by ring
        _ = 4 * Real.log (n : ℝ) := by rw [hrp, one_mul],
      show (4 * (n : ℝ) ^ (β - 1)) * (β / 4) = β * (n : ℝ) ^ (β - 1) by ring]
  rw [← Real.exp_sub, show (n : ℝ) ^ (-4 : ℝ) = Real.exp (-4 * Real.log (n : ℝ)) by
    rw [mul_comm, ← Real.rpow_def_of_pos hn0]]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem iIndepSet_preimage_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : iIndepFun X P) {B : ℕ → Set ℝ} (hB : ∀ n, MeasurableSet (B n)) :
    iIndepSet (fun n ↦ X n ⁻¹' B n) P := by
  rw [iIndepSet_iff_iIndep]
  refine iIndep_of_iIndep_of_le hX.iIndep fun n ↦ MeasurableSpace.generateFrom_le ?_
  rintro s hs; rw [mem_singleton_iff.mp hs]; exact ⟨B n, hB n, rfl⟩

private theorem bertoin_liminf_le_infinitely_often {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℝ → Ω → ℝ} {f : ℝ → ℝ} {γ : ℝ} (h : HasSubordinatorLaplaceExponent P D f)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hrv : Asymptotics.IsRegularlyVaryingAtZero f γ) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ᶠ t : ℝ in atTop,
      D t ω / subordinatorLILScale (Function.invFunOn f (Ici 0)) t ≤
        γ * (1 - γ) ^ ((1 - γ) / γ) + 1 / ((k : ℝ) + 1) := by
  have hP := h.isSubordinator.isLevyProcess.isProbabilityMeasure
  let ψ := Function.invFunOn f (Ici 0)
  let cγ := γ * (1 - γ) ^ ((1 - γ) / γ)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hcγ_pos : 0 < cγ := mul_pos hγ0 (Real.rpow_pos_of_pos h1γ _)
  obtain ⟨s₀, hs₀, hfs₀⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem self_mem_nhdsWithin hrv.eventually_pos)
  have hinv := invFunOn_bernstein_eventually_nhdsGT_zero h.isBernsteinFunction
    h.zero_apply ⟨s₀, hs₀, hfs₀⟩
  have hinv_loc := isRegularlyVaryingAtZero_local_inverse h.isBernsteinFunction hγ0 hrv hinv
  refine ae_all_iff.mpr fun k ↦ ?_
  let ε := 1 / ((k : ℝ) + 1)
  let δ := ε / 2
  have hδ_pos : 0 < δ := by dsimp [δ, ε]; positivity
  let c₁ := cγ + δ
  have hc₁_pos : 0 < c₁ := add_pos hcγ_pos hδ_pos
  have hquot_pos : 0 < cγ / c₁ := div_pos hcγ_pos hc₁_pos
  let u₀ := (cγ / c₁) ^ (1 / (1 - γ))
  have hu₀_pos : 0 < u₀ := Real.rpow_pos_of_pos hquot_pos _
  have hu₀_lt1 : u₀ < 1 := Real.rpow_lt_one hquot_pos.le
    ((div_lt_one hc₁_pos).mpr (lt_add_of_pos_right cγ hδ_pos)) (one_div_pos.mpr h1γ)
  let u := (u₀ + 1) / 2
  have ⟨hu_pos, hu_lt1, hu_gt_u₀⟩ : 0 < u ∧ u < 1 ∧ u₀ < u :=
    ⟨by dsimp [u]; linarith, by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  let a₀ := (1 - γ) ^ (-1 / γ)
  have ha₀_pos : 0 < a₀ := Real.rpow_pos_of_pos h1γ _
  let a := u * a₀
  have ha_pos : 0 < a := mul_pos hu_pos ha₀_pos
  let m_a := γ * a ^ (γ - 1)
  have ha₀_pow : a₀ ^ γ = (1 - γ)⁻¹ := by
    dsimp [a₀]; rw [← Real.rpow_mul h1γ.le, div_mul_cancel₀ (-1 : ℝ) hγ0.ne', Real.rpow_neg_one]
  have ha_pow : (1 - γ) * a ^ γ = u ^ γ := by
    dsimp [a]; rw [Real.mul_rpow hu_pos.le ha₀_pos.le, ha₀_pow]; have := h1γ.ne'; field_simp
  have hm_a_lt_c₁ : m_a < c₁ := by
    have hm_a_eq : m_a = u ^ (γ - 1) * cγ := by
      dsimp [m_a, a, a₀, cγ]; rw [Real.mul_rpow hu_pos.le ha₀_pos.le, ← Real.rpow_mul h1γ.le,
        show -1 / γ * (γ - 1) = (1 - γ) / γ by have := hγ0.ne'; field_simp; ring]; ring
    have hu_pow_gt : cγ / c₁ < u ^ (1 - γ) := by
      have hlt := Real.rpow_lt_rpow hu₀_pos.le hu_gt_u₀ h1γ; dsimp [u₀] at hlt
      rwa [← Real.rpow_mul hquot_pos.le, one_div_mul_cancel h1γ.ne', Real.rpow_one] at hlt
    rw [hm_a_eq, show γ - 1 = -(1 - γ) by ring, Real.rpow_neg hu_pos.le,
      inv_mul_lt_iff₀ (Real.rpow_pos_of_pos hu_pos _)]
    exact (div_lt_iff₀ hc₁_pos).mp hu_pow_gt
  have huγ_lt1 : u ^ γ < 1 := Real.rpow_lt_one hu_pos.le hu_lt1 hγ0
  let η := min ((c₁ - m_a) / 3) ((1 - u ^ γ) / (4 * a))
  have hη_pos : 0 < η := lt_min (by linarith) (div_pos (by linarith) (by positivity))
  have hm_a_2η : m_a + 2 * η ≤ c₁ :=
    by linarith [min_le_left ((c₁ - m_a) / 3) ((1 - u ^ γ) / (4 * a))]
  let κ₀ := u ^ γ + 3 * a * η
  have hκ₀_pos : 0 < κ₀ := by have := Real.rpow_pos_of_pos hu_pos γ; positivity
  have hκ₀_lt1 : κ₀ < 1 := by
    have h2 := mul_le_mul_of_nonneg_left
      (min_le_right ((c₁ - m_a) / 3) ((1 - u ^ γ) / (4 * a))) (by positivity : (0 : ℝ) ≤ 3 * a)
    dsimp [κ₀]; linarith [show 3 * a * ((1 - u ^ γ) / (4 * a)) = 3 * (1 - u ^ γ) / 4 by
      have := ha_pos.ne'; field_simp]
  have hκ₀_eq : a * (m_a - 2 * η) - (a ^ γ + a * η) = -κ₀ := by
    have hama : a * m_a = γ * a ^ γ := by
      dsimp [m_a]; rw [show a * (γ * a ^ (γ - 1)) = γ * (a ^ (1 : ℝ) * a ^ (γ - 1)) by
        rw [Real.rpow_one]; ring, ← Real.rpow_add ha_pos, add_sub_cancel]
    dsimp [κ₀]; linarith [ha_pow, hama]
  let β := (1 + 1 / κ₀) / 2
  have hβ_gt1 : 1 < β := by dsimp [β]; linarith [one_lt_one_div hκ₀_pos hκ₀_lt1]
  have hβ_pos : 0 < β := zero_lt_one.trans hβ_gt1
  have hκβ_lt1 : κ₀ * β < 1 := by
    linarith [show κ₀ * β = (κ₀ + 1) / 2 by dsimp [β]; have := hκ₀_pos.ne'; field_simp]
  let t_seq : ℕ → ℝ := fun n ↦ Real.exp ((n : ℝ) ^ β)
  have ht_pos : ∀ n, 0 < t_seq n := fun _ ↦ Real.exp_pos _
  have ht_mono : Monotone t_seq := fun m n hmn ↦
    Real.exp_le_exp.mpr (Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn) hβ_pos.le)
  have ht1_atTop : Tendsto (fun n : ℕ ↦ t_seq (n + 1)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hβ_pos).comp
      tendsto_natCast_atTop_atTop)).comp (tendsto_add_atTop_nat 1)
  let L_seq : ℕ → ℝ := fun n ↦ Real.log (Real.log (t_seq (n + 1)))
  have hL_eq : ∀ n : ℕ, L_seq n = β * Real.log ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    dsimp [L_seq, t_seq]; rw [Real.log_exp, Real.log_rpow (by positivity)]
  have hL_atTop : Tendsto L_seq atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp ht1_atTop
  let y_seq : ℕ → ℝ := fun n ↦ (t_seq (n + 1))⁻¹ * L_seq n
  have hy_to0 : Tendsto y_seq atTop (𝓝[>] 0) :=
    tendsto_inv_mul_log_log_nhdsGT_zero.comp ht1_atTop
  have hpast_ev : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      D (t_seq n) ω ≤ δ * subordinatorLILScale ψ (t_seq (n + 1)) := by
    let PastBad : ℕ → Set Ω := fun n ↦
      {ω | δ * subordinatorLILScale ψ (t_seq (n + 1)) < D (t_seq n) ω}
    have hbound_past : ∀ᶠ n : ℕ in atTop,
        P (PastBad n) ≤ ENNReal.ofReal ((1 - Real.exp (-1))⁻¹ * β * (1 / (n : ℝ) ^ (3 : ℝ))) := by
      filter_upwards [eventually_ge_atTop 1, hy_to0.eventually hinv,
        hL_atTop.eventually_gt_atTop δ⁻¹, exp_nat_rpow_div_succ_eventually_le hβ_gt1]
        with n hn1 hn_inv hn_L hn_dec
      have hL_pos : 0 < L_seq n := (inv_pos.mpr hδ_pos).trans hn_L
      have hg_pos : 0 < subordinatorLILScale ψ (t_seq (n + 1)) := by
        rw [subordinatorLILScale_apply]; exact div_pos hL_pos hn_inv.1
      have hr_pos : 0 < δ * subordinatorLILScale ψ (t_seq (n + 1)) := mul_pos hδ_pos hg_pos
      refine (h.measure_apply_gt_le (ht_pos n).le hr_pos).trans (ENNReal.ofReal_le_ofReal ?_)
      have hrinv_le : (δ * subordinatorLILScale ψ (t_seq (n + 1)))⁻¹ ≤ ψ (y_seq n) := by
        have heq_inv : (δ * subordinatorLILScale ψ (t_seq (n + 1)))⁻¹ =
            (δ⁻¹ / L_seq n) * ψ (y_seq n) := by
          rw [subordinatorLILScale_apply]; dsimp only [y_seq, L_seq]
          set u₁ := ψ ((t_seq (n + 1))⁻¹ * Real.log (Real.log (t_seq (n + 1))))
          have hu₁ : u₁ ≠ 0 := hn_inv.1.ne'
          have := hδ_pos.ne'; have := hL_pos.ne'; field_simp
        rw [heq_inv]; exact (mul_le_mul_of_nonneg_right ((div_le_one hL_pos).mpr hn_L.le)
          hn_inv.1.le).trans_eq (one_mul _)
      have hf_le : f (δ * subordinatorLILScale ψ (t_seq (n + 1)))⁻¹ ≤ y_seq n :=
        (h.isBernsteinFunction.monotoneOn (inv_pos.mpr hr_pos).le hn_inv.1.le hrinv_le).trans_eq
          hn_inv.2
      have hL_le_n : L_seq n ≤ β * (n : ℝ) := by
        rw [hL_eq n, Nat.cast_add, Nat.cast_one]
        exact mul_le_mul_of_nonneg_left
          (by linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)])
          hβ_pos.le
      have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
      have hprod_le : t_seq n * f (δ * subordinatorLILScale ψ (t_seq (n + 1)))⁻¹ ≤
          β * (1 / (n : ℝ) ^ (3 : ℝ)) := by
        calc t_seq n * f (δ * subordinatorLILScale ψ (t_seq (n + 1)))⁻¹
            ≤ t_seq n * y_seq n := mul_le_mul_of_nonneg_left hf_le (ht_pos n).le
          _ = (t_seq n / t_seq (n + 1)) * L_seq n := by dsimp [y_seq]; ring
          _ ≤ (n : ℝ) ^ (-4 : ℝ) * (β * (n : ℝ)) :=
              mul_le_mul hn_dec hL_le_n hL_pos.le (by positivity)
          _ = β * ((n : ℝ) ^ (-4 : ℝ) * (n : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = β * (1 / (n : ℝ) ^ (3 : ℝ)) := by
              rw [← Real.rpow_add hn0, show (-4 : ℝ) + 1 = -3 by norm_num, Real.rpow_neg hn0.le,
                one_div]
      have h1e_nn : 0 ≤ (1 - Real.exp (-1))⁻¹ :=
        inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))
      linarith [mul_le_mul_of_nonneg_left hprod_le h1e_nn]
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hbound_past
    have hsum_p : Summable (fun m : ℕ ↦
        (1 - Real.exp (-1))⁻¹ * β * (1 / ((m + N₁ : ℕ) : ℝ) ^ (3 : ℝ))) :=
      ((Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3)).comp_injective
        (add_left_injective N₁)).mul_left _
    have hnn_p : ∀ m : ℕ,
        0 ≤ (1 - Real.exp (-1))⁻¹ * β * (1 / ((m + N₁ : ℕ) : ℝ) ^ (3 : ℝ)) := fun m ↦ by
      have : 0 ≤ (1 - Real.exp (-1))⁻¹ :=
        inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))
      positivity
    have htsum_p : (∑' m : ℕ, P (PastBad (m + N₁))) ≠ ∞ := ne_of_lt (lt_of_le_of_lt
      (tsum_le_tsum fun m ↦ hN₁ (m + N₁) (Nat.le_add_left N₁ m))
      (ENNReal.ofReal_tsum_of_nonneg hnn_p hsum_p ▸ ENNReal.ofReal_lt_top))
    filter_upwards [ae_eventually_notMem htsum_p] with ω hω
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hω
    filter_upwards [eventually_ge_atTop (M₁ + N₁)] with n hn
    exact not_lt.mp (by
      rw [← Nat.sub_add_cancel (by omega : N₁ ≤ n)]; exact hM₁ (n - N₁) (by omega))
  have hinc_io : ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop,
      D (t_seq (n + 1)) ω - D (t_seq n) ω ≤ c₁ * subordinatorLILScale ψ (t_seq (n + 1)) := by
    let τ_seq : ℕ → ℝ := fun n ↦ t_seq (n + 1) - t_seq n
    have hτ_nn : ∀ n, 0 ≤ τ_seq n := fun n ↦ sub_nonneg.mpr (ht_mono (Nat.le_succ n))
    have hτ_ratio : Tendsto (fun n : ℕ ↦ τ_seq n / t_seq (n + 1)) atTop (𝓝 1) := by
      have hdiv0 : Tendsto (fun n : ℕ ↦ t_seq n / t_seq (n + 1)) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4)).comp tendsto_natCast_atTop_atTop)
          (Filter.Eventually.of_forall fun n ↦ div_nonneg (ht_pos n).le (ht_pos (n + 1)).le)
          (exp_nat_rpow_div_succ_eventually_le hβ_gt1)
      have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hdiv0; rw [sub_zero] at hsub
      exact hsub.congr' (Filter.Eventually.of_forall fun n ↦ by
        dsimp [τ_seq]; rw [sub_div, div_self (ht_pos (n + 1)).ne'])
    let s_seq : ℕ → ℝ := fun n ↦ a * ψ (y_seq n)
    have hs_to0 : Tendsto s_seq atTop (𝓝[>] 0) :=
      (tendsto_const_mul_nhdsGT_zero ha_pos).comp (hinv_loc.2.comp hy_to0)
    have hf_ratio : Tendsto (fun n ↦ f (s_seq n) / y_seq n) atTop (𝓝 (a ^ γ)) :=
      ((hrv.tendsto_div ha_pos).comp (hinv_loc.2.comp hy_to0)).congr' (by
        filter_upwards [hy_to0.eventually hinv] with n hn
        dsimp only [Function.comp_apply, s_seq]; rw [hn.2])
    have hmean_lim : Tendsto (fun n ↦
        (τ_seq n * deriv f (s_seq n)) / subordinatorLILScale ψ (t_seq (n + 1)))
        atTop (𝓝 m_a) := by
      have h1 : Tendsto (fun n ↦
          (τ_seq n / t_seq (n + 1)) * (f (s_seq n) / y_seq n) *
            (s_seq n * deriv f (s_seq n) / f (s_seq n)) / a)
          atTop (𝓝 (1 * a ^ γ * γ / a)) :=
        ((hτ_ratio.mul hf_ratio).mul
          ((bernstein_tendsto_mul_deriv_div h.isBernsteinFunction hrv).comp hs_to0)).div_const a
      rw [show 1 * a ^ γ * γ / a = m_a by
        dsimp [m_a]; rw [one_mul, mul_comm (a ^ γ), mul_div_assoc,
          ← Real.rpow_sub_one ha_pos.ne']] at h1
      refine h1.congr' ?_
      filter_upwards [hy_to0.eventually hinv, hL_atTop.eventually_gt_atTop 0,
        hs_to0.eventually hrv.eventually_pos] with n hn_inv hn_L hn_fs
      rw [subordinatorLILScale_apply]; dsimp only [s_seq, y_seq, L_seq]
      set u₁ := ψ ((t_seq (n + 1))⁻¹ * Real.log (Real.log (t_seq (n + 1))))
      set f₁ := f (a * u₁); set d₁ := deriv f (a * u₁)
      have hu₁ : u₁ ≠ 0 := hn_inv.1.ne'; have hf₁ : f₁ ≠ 0 := hn_fs.ne'
      have := ha_pos.ne'; have := (ht_pos (n + 1)).ne'; have := hn_L.ne'; field_simp
    have hvar_lim : Tendsto (fun n : ℕ ↦
        (τ_seq n * (-iteratedDeriv 2 f (s_seq n))) /
          (subordinatorLILScale ψ (t_seq (n + 1))) ^ 2) atTop (𝓝 0) := by
      have hnum : Tendsto (fun n ↦
          (τ_seq n / t_seq (n + 1)) * (f (s_seq n) / y_seq n) *
            (-(s_seq n ^ 2 * iteratedDeriv 2 f (s_seq n)) / f (s_seq n)))
          atTop (𝓝 (1 * a ^ γ * (γ * (1 - γ)))) :=
        (hτ_ratio.mul hf_ratio).mul
          ((bernstein_tendsto_neg_sq_mul_iteratedDeriv_two_div h.isBernsteinFunction hγ0 hrv).comp
            hs_to0)
      refine (hnum.div_atTop (hL_atTop.const_mul_atTop (sq_pos_of_pos ha_pos))).congr' ?_
      filter_upwards [hy_to0.eventually hinv, hL_atTop.eventually_gt_atTop 0,
        hs_to0.eventually hrv.eventually_pos] with n hn_inv hn_L hn_fs
      rw [subordinatorLILScale_apply]; dsimp only [s_seq, y_seq, L_seq]
      set u₁ := ψ ((t_seq (n + 1))⁻¹ * Real.log (Real.log (t_seq (n + 1))))
      set f₁ := f (a * u₁); set d₂ := iteratedDeriv 2 f (a * u₁)
      have hu₁ : u₁ ≠ 0 := hn_inv.1.ne'; have hf₁ : f₁ ≠ 0 := hn_fs.ne'
      have := ha_pos.ne'; have := (ht_pos (n + 1)).ne'; have := hn_L.ne'; field_simp
    let B_seq : ℕ → Set Ω := fun n ↦
      (fun ω ↦ D (t_seq (n + 1)) ω - D (t_seq n) ω) ⁻¹'
        Iic (c₁ * subordinatorLILScale ψ (t_seq (n + 1)))
    have hB_meas : ∀ n, MeasurableSet (B_seq n) := fun n ↦
      measurableSet_Iic.preimage ((h.isSubordinator.isLevyProcess.measurable_eval
        (ht_pos (n + 1)).le).sub (h.isSubordinator.isLevyProcess.measurable_eval (ht_pos n).le))
    have hB_indep : iIndepSet B_seq P :=
      iIndepSet_preimage_of_iIndepFun
        (h.isSubordinator.isLevyProcess.hasIndepIncrements.nat
          (t := fun n ↦ ⟨t_seq n, (ht_pos n).le⟩) (fun m n hmn ↦ ht_mono hmn))
        fun _ ↦ measurableSet_Iic
    have hB_lb_ev : ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal ((1 / 2 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) ^ (κ₀ * β))) ≤ P (B_seq n) := by
      have hmean_ev : ∀ᶠ n : ℕ in atTop,
          |(τ_seq n * deriv f (s_seq n)) / subordinatorLILScale ψ (t_seq (n + 1)) - m_a| < η := by
        simpa only [Real.norm_eq_abs] using
          (tendsto_order.mp (tendsto_iff_norm_sub_tendsto_zero.mp hmean_lim)).2 η hη_pos
      filter_upwards [hy_to0.eventually hinv, hL_atTop.eventually_gt_atTop 0, hmean_ev,
        (tendsto_order.mp hvar_lim).2 (η ^ 2 / 2) (by positivity),
        (tendsto_order.mp hf_ratio).2 (a ^ γ + a * η)
          (lt_add_of_pos_right _ (mul_pos ha_pos hη_pos))]
        with n hn_inv hn_L hn_mean hn_var hn_fr
      have hg_pos : 0 < subordinatorLILScale ψ (t_seq (n + 1)) := by
        rw [subordinatorLILScale_apply]; exact div_pos hn_L hn_inv.1
      have hs_pos : 0 < s_seq n := mul_pos ha_pos hn_inv.1
      rw [(h.isSubordinator.isLevyProcess.identDistrib_sub (ht_pos n).le
        (ht_mono (Nat.le_succ n))).measure_mem_eq measurableSet_Iic]
      have hmean_mul : |τ_seq n * deriv f (s_seq n) -
          m_a * subordinatorLILScale ψ (t_seq (n + 1))| ≤
          η * subordinatorLILScale ψ (t_seq (n + 1)) := by
        rcases abs_le.mp hn_mean.le with ⟨hlo_m, hhi_m⟩
        have h1 := mul_le_mul_of_nonneg_right hlo_m hg_pos.le
        have h2 := mul_le_mul_of_nonneg_right hhi_m hg_pos.le
        rw [sub_mul, div_mul_cancel₀ _ hg_pos.ne'] at h1 h2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hvar_mul : τ_seq n * (-iteratedDeriv 2 f (s_seq n)) ≤
          η ^ 2 * (subordinatorLILScale ψ (t_seq (n + 1))) ^ 2 / 2 := by
        have hmul := mul_le_mul_of_nonneg_right hn_var.le (sq_pos_of_pos hg_pos).le
        rw [div_mul_cancel₀ _ (sq_pos_of_pos hg_pos).ne'] at hmul
        linarith [show η ^ 2 / 2 * (subordinatorLILScale ψ (t_seq (n + 1))) ^ 2 =
          η ^ 2 * (subordinatorLILScale ψ (t_seq (n + 1))) ^ 2 / 2 by ring]
      refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
        (h.measure_apply_le_ge_esscher (hτ_nn n) hs_pos hg_pos hη_pos hm_a_2η hmean_mul hvar_mul)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [one_div, ← Real.rpow_neg hn1_pos.le, Real.rpow_def_of_pos hn1_pos,
        show Real.log ((n + 1 : ℕ) : ℝ) * -(κ₀ * β) = -κ₀ * L_seq n by rw [hL_eq n]; ring]
      refine Real.exp_le_exp.mpr ?_
      have hτ_le : τ_seq n * f (s_seq n) ≤ (f (s_seq n) / y_seq n) * L_seq n := by
        have h2 := mul_le_mul_of_nonneg_right (by dsimp [τ_seq]; linarith [ht_pos n] :
          τ_seq n ≤ t_seq (n + 1)) (h.isBernsteinFunction.nonneg hs_pos.le)
        linarith [show t_seq (n + 1) * f (s_seq n) = (f (s_seq n) / y_seq n) * L_seq n by
          dsimp [y_seq]; have := (ht_pos (n + 1)).ne'; have := hn_L.ne'; field_simp]
      have hs_g_eq : s_seq n * (m_a - 2 * η) * subordinatorLILScale ψ (t_seq (n + 1)) =
          a * (m_a - 2 * η) * L_seq n := by
        rw [subordinatorLILScale_apply]; dsimp only [s_seq, y_seq, L_seq]
        set u₁ := ψ ((t_seq (n + 1))⁻¹ * Real.log (Real.log (t_seq (n + 1))))
        have hu₁ : u₁ ≠ 0 := hn_inv.1.ne'; field_simp
      have hmul_L := mul_le_mul_of_nonneg_right
        (by linarith [hκ₀_eq, hn_fr] : -κ₀ ≤ a * (m_a - 2 * η) - f (s_seq n) / y_seq n) hn_L.le
      linarith [hτ_le, hs_g_eq, show (a * (m_a - 2 * η) - f (s_seq n) / y_seq n) * L_seq n =
        a * (m_a - 2 * η) * L_seq n - (f (s_seq n) / y_seq n) * L_seq n by ring]
    have htsum_B : (∑' n : ℕ, P (B_seq n)) = ∞ := by
      by_contra hne_top
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hB_lb_ev
      let f_pow : ℕ → ℝ := fun k ↦ 1 / (k : ℝ) ^ (κ₀ * β)
      have hnsum : ¬ Summable (fun m : ℕ ↦ (1 / 2 : ℝ) * f_pow (m + (N₂ + 1))) := fun hs ↦ by
        have hb := (summable_nat_add_iff (f := f_pow) (N₂ + 1)).mp
          ((hs.mul_left 2).congr fun m ↦ by ring)
        linarith [Real.summable_one_div_nat_rpow.mp hb]
      have hg_nn : ∀ m : ℕ, 0 ≤ (1 / 2 : ℝ) * f_pow (m + (N₂ + 1)) := fun m ↦ by
        dsimp [f_pow]; positivity
      refine hnsum (summable_of_sum_le (c := (∑' n : ℕ, P (B_seq n)).toReal) hg_nn fun s ↦ ?_)
      have hle_enn : ENNReal.ofReal (∑ m ∈ s, (1 / 2 : ℝ) * f_pow (m + (N₂ + 1))) ≤
          ∑' n : ℕ, P (B_seq n) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hg_nn m]
        have hsum_le : ∑ m ∈ s, ENNReal.ofReal ((1 / 2 : ℝ) * f_pow (m + (N₂ + 1))) ≤
            ∑ m ∈ s, P (B_seq (m + N₂)) := Finset.sum_le_sum fun m _ ↦ by
          dsimp only [f_pow]; rw [← Nat.add_assoc]; exact hN₂ (m + N₂) (Nat.le_add_left N₂ m)
        let emb : ℕ ↪ ℕ := ⟨(· + N₂), add_left_injective N₂⟩
        exact hsum_le.trans ((Finset.sum_map s emb (fun k ↦ P (B_seq k))).symm.trans_le
          (sum_le_tsum (s.map emb)))
      rw [← ENNReal.toReal_ofReal (Finset.sum_nonneg fun m _ ↦ hg_nn m)]
      exact ENNReal.toReal_mono hne_top hle_enn
    have hlimsup_meas : MeasurableSet (Filter.limsup B_seq atTop) := by
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun N ↦ MeasurableSet.biUnion (to_countable _) fun n _ ↦ hB_meas n
    filter_upwards [ae_iff.mpr ((prob_compl_eq_zero_iff hlimsup_meas).mpr
      (measure_limsup_eq_one hB_meas hB_indep htsum_B))] with ω hω
    exact Filter.mem_limsup_iff_frequently_mem.mp hω
  have hg_pos_ev := ht1_atTop.eventually
    (subordinatorLILScale_eventually_pos (hinv.mono fun _ hy ↦ hy.1))
  filter_upwards [hpast_ev, hinc_io] with ω hω_past hω_io
  have hfreq_n : ∃ᶠ n : ℕ in atTop,
      D (t_seq (n + 1)) ω / subordinatorLILScale ψ (t_seq (n + 1)) ≤ cγ + ε := by
    refine (hω_io.and_eventually (hω_past.and hg_pos_ev)).mono fun n ⟨hn_inc, hn_past, hn_g⟩ ↦ ?_
    rw [div_le_iff₀ hn_g]
    calc D (t_seq (n + 1)) ω = (D (t_seq (n + 1)) ω - D (t_seq n) ω) + D (t_seq n) ω := by ring
      _ ≤ c₁ * subordinatorLILScale ψ (t_seq (n + 1)) +
            δ * subordinatorLILScale ψ (t_seq (n + 1)) := add_le_add hn_inc hn_past
      _ = (cγ + ε) * subordinatorLILScale ψ (t_seq (n + 1)) := by dsimp [c₁, δ]; ring
  exact fun hnot ↦ hfreq_n (ht1_atTop.eventually hnot)

/-! ### Section 4: Bertoin's Law of the Iterated Logarithm and power-Bernstein sanity check -/

private theorem liminf_ereal_and_real_of_bounds {u : ℝ → ℝ} {c : ℝ}
    (hlo : ∀ k : ℕ, ∀ᶠ t : ℝ in atTop, c - 1 / ((k : ℝ) + 1) ≤ u t)
    (hhi : ∀ k : ℕ, ∃ᶠ t : ℝ in atTop, u t ≤ c + 1 / ((k : ℝ) + 1)) :
    Filter.liminf (fun t : ℝ ↦ (u t : EReal)) atTop = (c : EReal) ∧
      IsCoboundedUnder (· ≥ ·) atTop u ∧ IsBoundedUnder (· ≥ ·) atTop u ∧
      Filter.liminf u atTop = c := by
  have hlo0 : ∀ᶠ t : ℝ in atTop, c - 1 ≤ u t :=
    (hlo 0).mono fun t ht ↦ by linarith [show (1 : ℝ) / ((0 : ℕ) + 1) = 1 by norm_num]
  have hhi0 : ∃ᶠ t : ℝ in atTop, u t ≤ c + 1 :=
    (hhi 0).mono fun t ht ↦ by linarith [show (1 : ℝ) / ((0 : ℕ) + 1) = 1 by norm_num]
  have hbdd : IsBoundedUnder (· ≥ ·) atTop u := ⟨c - 1, eventually_map.mpr hlo0⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop u := ⟨c + 1, fun a ha ↦ by
    obtain ⟨t, ht_hi, ht_a⟩ := (hhi0.and_eventually (eventually_map.mp ha)).exists
    exact ht_a.trans ht_hi⟩
  have hreal : Filter.liminf u atTop = c := le_antisymm
    (by by_contra hgt; obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr (not_le.mp hgt))
        linarith [liminf_le_of_frequently_le (hhi k) hbdd])
    (by by_contra hlt; obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr (not_le.mp hlt))
        linarith [le_liminf_of_le hcobdd (hlo k)])
  refine ⟨le_antisymm ?_ ?_, hcobdd, hbdd, hreal⟩
  · have h1 := tendsto_const_nhds (x := c).add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    exact ge_of_tendsto (EReal.tendsto_coe.mpr h1) (Filter.Eventually.of_forall fun k ↦
      Filter.liminf_le_of_frequently_le' ((hhi k).mono fun _ ht ↦ EReal.coe_le_coe_iff.mpr ht))
  · have h2 := tendsto_const_nhds (x := c).sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at h2
    exact le_of_tendsto (EReal.tendsto_coe.mpr h2) (Filter.Eventually.of_forall fun k ↦
      le_liminf_of_le (by isBoundedDefault) ((hlo k).mono fun _ ht ↦ EReal.coe_le_coe_iff.mpr ht))

private theorem bertoin_liminf_combined {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℝ → Ω → ℝ} {f φ : ℝ → ℝ} {γ : ℝ} (h : HasSubordinatorLaplaceExponent P D f)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hrv : Asymptotics.IsRegularlyVaryingAtZero f γ)
    (hφ : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < φ y ∧ f (φ y) = y) :
    ∀ᵐ ω ∂P,
      Filter.liminf (fun t : ℝ ↦ ((D t ω / subordinatorLILScale φ t : ℝ) : EReal)) atTop =
          ((γ * (1 - γ) ^ ((1 - γ) / γ) : ℝ) : EReal) ∧
        IsCoboundedUnder (· ≥ ·) atTop (fun t : ℝ ↦ D t ω / subordinatorLILScale φ t) ∧
        IsBoundedUnder (· ≥ ·) atTop (fun t : ℝ ↦ D t ω / subordinatorLILScale φ t) ∧
        Filter.liminf (fun t : ℝ ↦ D t ω / subordinatorLILScale φ t) atTop =
          γ * (1 - γ) ^ ((1 - γ) / γ) := by
  obtain ⟨s₀, hs₀, hfs₀⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem self_mem_nhdsWithin hrv.eventually_pos)
  have heq_scale := subordinatorLILScale_eventually_eq_invFunOn h.isBernsteinFunction
    h.zero_apply ⟨s₀, hs₀, hfs₀⟩ hφ
  filter_upwards [bertoin_liminf_ge_eventually h hγ0 hγ1 hrv,
    bertoin_liminf_le_infinitely_often h hγ0 hγ1 hrv] with ω hlo hhi
  exact liminf_ereal_and_real_of_bounds
    (fun k ↦ by filter_upwards [hlo k, heq_scale] with t ht hsc; rwa [hsc])
    (fun k ↦ ((hhi k).and_eventually heq_scale).mono fun t ⟨ht, hsc⟩ ↦ by rwa [hsc])

/-- **Bertoin's Law of the Iterated Logarithm (`EReal` form)**: if `D` has subordinator Laplace
exponent `f` under `P`, where `f` is regularly varying at `0+` of index `γ ∈ (0, 1)`, and `φ` is
any local right-inverse of `f` near `0+`, then almost surely
`liminf_{t → +∞} (D_t / subordinatorLILScale φ t : EReal) = γ * (1 - γ) ^ ((1 - γ) / γ)`. -/
theorem bertoin_liminf_subordinator_ereal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℝ → Ω → ℝ} {f φ : ℝ → ℝ} {γ : ℝ} (h : HasSubordinatorLaplaceExponent P D f)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hrv : Asymptotics.IsRegularlyVaryingAtZero f γ)
    (hφ : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < φ y ∧ f (φ y) = y) :
    ∀ᵐ ω ∂P,
      Filter.liminf (fun t : ℝ ↦ ((D t ω / subordinatorLILScale φ t : ℝ) : EReal)) atTop =
        ((γ * (1 - γ) ^ ((1 - γ) / γ) : ℝ) : EReal) :=
  (bertoin_liminf_combined h hγ0 hγ1 hrv hφ).mono fun _ hω ↦ hω.1

/-- **Bertoin's Law of the Iterated Logarithm (`ℝ` form)**: if `D` has subordinator Laplace
exponent `f` under `P`, where `f` is regularly varying at `0+` of index `γ ∈ (0, 1)`, and `φ` is
any local right-inverse of `f` near `0+`, then almost surely `t ↦ D t ω / subordinatorLILScale φ t`
is both cobounded and bounded below along `atTop` with
`liminf_{t → +∞} D_t / subordinatorLILScale φ t = γ * (1 - γ) ^ ((1 - γ) / γ)`. -/
theorem bertoin_liminf_subordinator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℝ → Ω → ℝ} {f φ : ℝ → ℝ} {γ : ℝ} (h : HasSubordinatorLaplaceExponent P D f)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hrv : Asymptotics.IsRegularlyVaryingAtZero f γ)
    (hφ : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < φ y ∧ f (φ y) = y) :
    ∀ᵐ ω ∂P,
      IsCoboundedUnder (· ≥ ·) atTop (fun t : ℝ ↦ D t ω / subordinatorLILScale φ t) ∧
        IsBoundedUnder (· ≥ ·) atTop (fun t : ℝ ↦ D t ω / subordinatorLILScale φ t) ∧
        Filter.liminf (fun t : ℝ ↦ D t ω / subordinatorLILScale φ t) atTop =
          γ * (1 - γ) ^ ((1 - γ) / γ) :=
  (bertoin_liminf_combined h hγ0 hγ1 hrv hφ).mono fun _ hω ↦ hω.2

/-- Specialization of `bertoin_liminf_subordinator` to the canonical right-inverse
`Function.invFunOn f (Ici 0)`, requiring no separate local-inverse hypothesis. -/
theorem bertoin_liminf_subordinator_invFunOn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℝ → Ω → ℝ} {f : ℝ → ℝ} {γ : ℝ} (h : HasSubordinatorLaplaceExponent P D f)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hrv : Asymptotics.IsRegularlyVaryingAtZero f γ) :
    ∀ᵐ ω ∂P,
      IsCoboundedUnder (· ≥ ·) atTop
          (fun t : ℝ ↦ D t ω / subordinatorLILScale (Function.invFunOn f (Ici 0)) t) ∧
        IsBoundedUnder (· ≥ ·) atTop
          (fun t : ℝ ↦ D t ω / subordinatorLILScale (Function.invFunOn f (Ici 0)) t) ∧
        Filter.liminf
            (fun t : ℝ ↦ D t ω / subordinatorLILScale (Function.invFunOn f (Ici 0)) t) atTop =
          γ * (1 - γ) ^ ((1 - γ) / γ) := by
  obtain ⟨s₀, hs₀, hfs₀⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem self_mem_nhdsWithin hrv.eventually_pos)
  exact bertoin_liminf_subordinator h hγ0 hγ1 hrv
    (invFunOn_bernstein_eventually_nhdsGT_zero h.isBernsteinFunction h.zero_apply ⟨s₀, hs₀, hfs₀⟩)

/-- Non-vacuity and explicit scaling evaluation for the fractional power Bernstein function
`s ↦ s ^ γ` (`0 < γ < 1`): it is a Bernstein function vanishing at `0`, is regularly varying of
index `γ` at `0+`, and its iterated-logarithm scaling `subordinatorLILScale` simplifies to
`t ^ (1 / γ) * (log (log t)) ^ (1 - 1 / γ)` for every `t > exp 1`. -/
theorem rpow_bernstein_regularlyVarying_and_lilScale {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    TauCeti.IsBernsteinFunction (fun s : ℝ ↦ s ^ γ) ∧
      (0 : ℝ) ^ γ = 0 ∧
      Asymptotics.IsRegularlyVaryingAtZero (fun s : ℝ ↦ s ^ γ) γ ∧
      ∀ ⦃t : ℝ⦄, Real.exp 1 < t →
        subordinatorLILScale (Function.invFunOn (fun s : ℝ ↦ s ^ γ) (Ici 0)) t =
          t ^ (1 / γ) * (Real.log (Real.log t)) ^ (1 - 1 / γ) := by
  let fpow : ℝ → ℝ := fun s ↦ s ^ γ
  have hbf : TauCeti.IsBernsteinFunction fpow := TauCeti.isBernsteinFunction_rpow hγ0.le hγ1.le
  have h0 : fpow 0 = 0 := Real.zero_rpow hγ0.ne'
  have hrv : Asymptotics.IsRegularlyVaryingAtZero fpow γ := by
    rw [Asymptotics.isRegularlyVaryingAtZero_iff]
    refine ⟨?_, fun c hc ↦ tendsto_const_nhds.congr' ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u); exact Real.rpow_pos_of_pos hu γ
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      dsimp [fpow]; rw [Real.mul_rpow hc.le hu.le,
        mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hu γ).ne']
  refine ⟨hbf, h0, hrv, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := (Real.exp_pos 1).trans ht
  have hll_pos : 0 < Real.log (Real.log t) :=
    Real.log_pos (by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) ht)
  let y := t⁻¹ * Real.log (Real.log t)
  have hy_pos : 0 < y := mul_pos (inv_pos.mpr ht_pos) hll_pos
  have hinv_eq : Function.invFunOn fpow (Ici 0) y = y ^ (1 / γ) := by
    have hx_mem : y ^ (1 / γ) ∈ Ici (0 : ℝ) := (Real.rpow_pos_of_pos hy_pos _).le
    have hx_eq : fpow (y ^ (1 / γ)) = y := by
      dsimp [fpow]; rw [← Real.rpow_mul hy_pos.le, one_div_mul_cancel hγ0.ne', Real.rpow_one]
    have hpos := Function.invFunOn_pos (f := fpow) (s := Ici 0) ⟨y ^ (1 / γ), hx_mem, hx_eq⟩
    exact (bernstein_strictMonoOn_Ici hbf h0 ⟨1, zero_lt_one, by simp [fpow]⟩).injOn
      hpos.1 hx_mem (hpos.2.trans hx_eq.symm)
  rw [subordinatorLILScale_apply, show t⁻¹ * Real.log (Real.log t) = y from rfl, hinv_eq]
  dsimp [y]
  rw [Real.mul_rpow (inv_nonneg.mpr ht_pos.le) hll_pos.le, Real.inv_rpow ht_pos.le,
    div_eq_mul_inv, mul_inv, inv_inv, show Real.log (Real.log t) *
      (t ^ (1 / γ) * ((Real.log (Real.log t)) ^ (1 / γ))⁻¹) =
      t ^ (1 / γ) * (Real.log (Real.log t) ^ (1 : ℝ) *
        (Real.log (Real.log t)) ^ (-(1 / γ))) by
        rw [Real.rpow_one, Real.rpow_neg hll_pos.le]; ring,
    ← Real.rpow_add hll_pos, sub_eq_add_neg]

end ProbabilityTheory
