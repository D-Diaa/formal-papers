module

public import PaperLib.Analysis.ODE.CaputoODE.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Fractional Mean Value Theorem, Anchor Sign Comparison, and Convex Caputo Inequalities

Proves the weighted Riemann–Liouville mean value theorem, the generalized fractional mean value
theorem for regularized Diethelm–Caputo derivatives together with the $1 / \Gamma(m)$ refutation
witness, anchor sign comparison and the polynomial counterexample to global monotonicity, and the
Aguila-Camacho convex Caputo inequality with Vargas-De-León's Volterra–Lyapunov specialization.

## Main declarations

- `PaperLib.MeasureTheory.exists_Ioc_riemannLiouvilleIntegral_eq`,
  `PaperLib.MeasureTheory.exists_Ioc_caputoRegularizedDeriv_mvt`,
  `PaperLib.MeasureTheory.exists_Ioc_caputoRegularizedDeriv_mvt_of_contDiffOn`,
  `PaperLib.MeasureTheory.not_exists_Icc_caputoRegularizedDeriv_mvt_gamma_m`:
  weighted Riemann–Liouville MVT, generalized fractional MVT, and refutation of $1 / \Gamma(m)$.
- `PaperLib.MeasureTheory.le_of_hasCaputoDerivAt_nonneg`,
  `PaperLib.MeasureTheory.ge_of_hasCaputoDerivAt_nonpos`,
  `PaperLib.MeasureTheory.exists_pos_caputoDeriv_not_monotoneOn`:
  anchor sign comparison and explicit polynomial counterexample to global monotonicity.
- `PaperLib.MeasureTheory.caputoRegularizedDeriv_comp_convex_le`,
  `PaperLib.MeasureTheory.caputoRegularizedDeriv_comp_convex_le_of_contDiffOn`,
  `PaperLib.MeasureTheory.caputoDerivExact_comp_convex_le`:
  Aguila-Camacho convex Caputo inequality in $L^1$-derivative and $C^1$ forms.
- `PaperLib.MeasureTheory.caputoRegularizedDeriv_volterraLyapunov_le`,
  `PaperLib.MeasureTheory.caputoRegularizedDeriv_volterraLyapunov_le_of_contDiffOn`,
  `PaperLib.MeasureTheory.caputoDerivExact_volterraLyapunov_le`:
  Vargas-De-León's Volterra–Lyapunov Caputo inequality.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Real Topology

namespace PaperLib.MeasureTheory

section KernelIntegrals

private lemma integrableOn_sub_rpow_Ioo_ineq {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    IntegrableOn (fun t : ℝ ↦ (x - t) ^ (α - 1)) (Ioo a x) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp (by
    simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow' (by linarith) :
      IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (x - a)).comp_sub_left x |>.symm)

private lemma integral_sub_rpow_Ioo_ineq {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    (∫ t in Ioo a x, (x - t) ^ (α - 1)) = (x - a) ^ α / α := by
  rcases hax.eq_or_lt with rfl | _
  · simp [Real.zero_rpow hα.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hax,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (α - 1)) x, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]

end KernelIntegrals

/-! ### Generalized Fractional Mean Value Theorem, Anchor Sign Comparison, and Counterexamples -/

section FractionalMVT

private lemma false_of_setIntegral_Ioo_zero_of_forall_pos {a t : ℝ} {p : ℝ → ℝ}
    (hat : a < t) (hp_int : IntegrableOn p (Ioo a t)) (hp_pos : ∀ s ∈ Ioo a t, 0 < p s)
    (hp_zero : (∫ s in Ioo a t, p s) = 0) : False := by
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using (hp_pos s hs).le)
    hp_int).mp hp_zero
  have hfalse : ∀ᵐ _ : ℝ ∂(volume.restrict (Ioo a t)), False := by
    filter_upwards [hae0, ae_restrict_mem measurableSet_Ioo] with s hs0 hs
    simp only [Pi.zero_apply] at hs0; linarith [hp_pos s hs]
  rw [ae_iff] at hfalse
  simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ,
    Real.volume_Ioo] at hfalse
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hat)).ne' hfalse

/-- **Weighted mean value theorem for Riemann–Liouville fractional integrals**: for $m > 0$,
$a < t$, and $g : \mathbb{R} \to \mathbb{R}$ continuous on $(a, t]$ and Riemann–Liouville
integrable of order $m$ at $(a, t)$, there exists $\xi \in (a, t]$ such that
$(I_{a^+}^m g)(t) = g(\xi) \frac{(t - a)^m}{\Gamma(m + 1)}$. -/
theorem exists_Ioc_riemannLiouvilleIntegral_eq {m a t : ℝ} {g : ℝ → ℝ}
    (hm : 0 < m) (hat : a < t) (hg_cont : ContinuousOn g (Ioc a t))
    (hg_int : RiemannLiouvilleIntegrable m a g t) :
    ∃ ξ ∈ Ioc a t,
      riemannLiouvilleIntegral m a g t = g ξ * (t - a) ^ m / Real.Gamma (m + 1) := by
  let W : ℝ := (t - a) ^ m / Real.Gamma (m + 1)
  have hta : 0 < t - a := sub_pos.mpr hat
  have hGm : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm
  have hGm1 : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hW_pos : 0 < W := by dsimp only [W]; positivity
  let c : ℝ := riemannLiouvilleIntegral m a g t / W
  suffices hmem : c ∈ g '' Ioc a t by
    rcases hmem with ⟨ξ, hξ, hgξ⟩
    exact ⟨ξ, hξ, by rw [hgξ]; dsimp only [c, W]; field_simp [hW_pos.ne', hGm1.ne']⟩
  have hord : OrdConnected (g '' Ioc a t) :=
    ((isConnected_Ioc hat).image g hg_cont).isPreconnected.ordConnected
  by_contra hc_not
  have hker_int : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (m - 1) / Real.Gamma m) (Ioo a t) :=
    (integrableOn_sub_rpow_Ioo_ineq hm hat.le).div_const _
  have hker_val : (∫ s in Ioo a t, (t - s) ^ (m - 1) / Real.Gamma m) = W := by
    dsimp only [W]
    rw [integral_div, integral_sub_rpow_Ioo_ineq hm hat.le, Real.Gamma_add_one hm.ne', div_div,
      mul_comm m (Real.Gamma m)]
  have hg_int' : IntegrableOn (fun s ↦ ((t - s) ^ (m - 1) / Real.Gamma m) * g s) (Ioo a t) := by
    simpa [smul_eq_mul] using riemannLiouvilleIntegrable_iff.mp hg_int
  have hdiff_int : IntegrableOn
      (fun s ↦ ((t - s) ^ (m - 1) / Real.Gamma m) * (g s - c)) (Ioo a t) :=
    (hg_int'.sub (hker_int.mul_const c)).congr_fun (fun _ _ ↦ (mul_sub _ _ _).symm)
      measurableSet_Ioo
  have hdiff_zero : (∫ s in Ioo a t, ((t - s) ^ (m - 1) / Real.Gamma m) * (g s - c)) = 0 := by
    simp_rw [mul_sub]
    rw [integral_sub hg_int' (hker_int.mul_const c), integral_mul_const, hker_val]
    have hrl : (∫ s in Ioo a t, ((t - s) ^ (m - 1) / Real.Gamma m) * g s) =
        riemannLiouvilleIntegral m a g t := by
      rw [riemannLiouvilleIntegral_def]; simp_rw [smul_eq_mul]
    rw [hrl]; dsimp only [c]; rw [mul_div_cancel₀ _ hW_pos.ne', sub_self]
  have hmid : (a + t) / 2 ∈ Ioo a t := ⟨by linarith, by linarith⟩
  have hg_mid_ne : g ((a + t) / 2) ≠ c := fun heq ↦
    hc_not ⟨(a + t) / 2, Ioo_subset_Ioc_self hmid, heq⟩
  rcases lt_or_gt_of_ne hg_mid_ne with hlt_c | hgt_c
  · have hall_lt : ∀ s ∈ Ioc a t, g s < c := fun s hs ↦ by
      by_contra hge
      exact hc_not (hord.out ⟨(a + t) / 2, Ioo_subset_Ioc_self hmid, rfl⟩ ⟨s, hs, rfl⟩
        ⟨hlt_c.le, le_of_not_gt hge⟩)
    exact false_of_setIntegral_Ioo_zero_of_forall_pos (p := fun s ↦
        -((t - s) ^ (m - 1) / Real.Gamma m * (g s - c))) hat hdiff_int.neg
      (fun s hs ↦ by
        have hts : 0 < t - s := sub_pos.mpr hs.2
        have hgc : 0 < c - g s := sub_pos.mpr (hall_lt s (Ioo_subset_Ioc_self hs))
        have : -((t - s) ^ (m - 1) / Real.Gamma m * (g s - c)) =
            (t - s) ^ (m - 1) / Real.Gamma m * (c - g s) := by ring
        rw [this]; positivity)
      (by rw [integral_neg, hdiff_zero, neg_zero])
  · have hall_gt : ∀ s ∈ Ioc a t, c < g s := fun s hs ↦ by
      by_contra hle
      exact hc_not (hord.out ⟨s, hs, rfl⟩ ⟨(a + t) / 2, Ioo_subset_Ioc_self hmid, rfl⟩
        ⟨le_of_not_gt hle, hgt_c.le⟩)
    exact false_of_setIntegral_Ioo_zero_of_forall_pos hat hdiff_int
      (fun s hs ↦ by
        have hts : 0 < t - s := sub_pos.mpr hs.2
        have hgc : 0 < g s - c := sub_pos.mpr (hall_gt s (Ioo_subset_Ioc_self hs))
        positivity)
      hdiff_zero

/-- **Generalized fractional mean value theorem**: for $0 < m \le 1$, $t \in (a, b]$,
$f, g \in C([a, b])$, and `HasCaputoDerivAt m a f (g s) s` for all $s \in (a, b)$, there exists
$\xi \in (a, t]$ such that $f(t) = f(a) + g(\xi) \frac{(t - a)^m}{\Gamma(m + 1)}$. -/
theorem exists_Ioc_caputoRegularizedDeriv_mvt {m a b t : ℝ} {f g : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht : t ∈ Ioc a b) (hf_cont : ContinuousOn f (Icc a b))
    (hg_cont : ContinuousOn g (Icc a b)) (hcap : ∀ s ∈ Ioo a b, HasCaputoDerivAt m a f (g s) s) :
    ∃ ξ ∈ Ioc a t, f t = f a + g ξ * (t - a) ^ m / Real.Gamma (m + 1) := by
  have hvolt := eq_add_riemannLiouvilleIntegral_of_hasCaputoDerivAt hm0 hm1 hf_cont hg_cont hcap
    t (Ioc_subset_Icc_self ht)
  obtain ⟨ξ, hξ, hmvt⟩ := exists_Ioc_riemannLiouvilleIntegral_eq hm0 ht.1
    (hg_cont.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
    (ContinuousOn.riemannLiouvilleIntegrable hm0 (hg_cont.mono (Icc_subset_Icc_right ht.2)))
  exact ⟨ξ, hξ, by rw [hvolt, hmvt]⟩

/-- **Generalized fractional mean value theorem for $C^1$ functions**: for $0 < m \le 1$,
$t \in (a, b)$, and $f \in C^1([a, b])$, there exists $\xi \in (a, t]$ such that
$f(t) = f(a) + ({}^C D_{a^+}^m f)(\xi) \frac{(t - a)^m}{\Gamma(m + 1)}$. -/
theorem exists_Ioc_caputoRegularizedDeriv_mvt_of_contDiffOn {m a b t : ℝ} {f : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht : t ∈ Ioo a b) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    ∃ ξ ∈ Ioc a t,
      f t = f a + caputoRegularizedDeriv m a f ξ * (t - a) ^ m / Real.Gamma (m + 1) := by
  have hab : a < b := ht.1.trans ht.2
  have hdf_cont : ContinuousOn (derivWithin f (Icc a b)) (Icc a b) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  let g : ℝ → ℝ := if m = 1 then derivWithin f (Icc a b)
    else riemannLiouvilleIntegral (1 - m) a (derivWithin f (Icc a b))
  have hg_cont : ContinuousOn g (Icc a b) := by
    dsimp only [g]; split_ifs with hm
    · exact hdf_cont
    · exact continuousOn_riemannLiouvilleIntegral (sub_pos.mpr (hm1.lt_of_ne hm)) hab.le hdf_cont
  have hg_eq : ∀ s ∈ Ioo a b, HasCaputoDerivAt m a f (g s) s := fun s hs ↦ by
    have h1 := hasCaputoDerivAt_caputoDerivExact_of_contDiffOn hm0 hm1 hf hs
    refine (show g s = caputoDerivExact m a f s from ?_) ▸ h1
    rcases hm1.eq_or_lt with rfl | hlt
    · simp only [g, ↓reduceIte]
      rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, caputoDerivExact_natCast 1, iteratedDeriv_one]
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
    · simp only [g, hlt.ne, ↓reduceIte]
      rw [caputoDerivExact_eq_caputoDerivOrder_of_mem_Ioo (m := 1) (by simpa using hm0)
        (by simpa using hlt), caputoDerivOrder_one, caputoDeriv_def]
      exact riemannLiouvilleIntegral_congr fun u hu ↦
        derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 (hu.2.trans hs.2))
  obtain ⟨ξ, hξ, hmvt⟩ := exists_Ioc_caputoRegularizedDeriv_mvt hm0 hm1 ⟨ht.1, ht.2.le⟩
    hf.continuousOn hg_cont hg_eq
  exact ⟨ξ, hξ, by rw [(hg_eq ξ ⟨hξ.1, hξ.2.trans_lt ht.2⟩).caputoRegularizedDeriv]; exact hmvt⟩

/-- **Refutation of the unnormalized $1 / \Gamma(m)$ fractional mean value formula**: for
$m = 1 / 2$, $a = 0$, $t = 1$, and $f = \mathrm{id}$, `ContDiffOn ℝ 1 id (Icc 0 1)` holds, yet no
$\xi \in [0, 1]$ satisfies $1 = 0 + ({}^C D_{0^+}^{1/2} \mathrm{id})(\xi) \cdot 1^{1/2} /
\Gamma(1 / 2)$ (because $\Gamma(3 / 2) \Gamma(1 / 2) = \pi / 2 > 1$). -/
theorem not_exists_Icc_caputoRegularizedDeriv_mvt_gamma_m :
    ContDiffOn ℝ 1 (id : ℝ → ℝ) (Icc 0 1) ∧
      ¬ ∃ ξ ∈ Icc (0 : ℝ) 1,
        (1 : ℝ) = (0 : ℝ) +
          caputoRegularizedDeriv (1 / 2) 0 (id : ℝ → ℝ) ξ *
            (1 - 0) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) := by
  refine ⟨contDiff_id.contDiffOn, ?_⟩; rintro ⟨ξ, hξ, heq⟩
  have hGh_pos : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hmul : Real.Gamma (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) = Real.pi := by
    have href := Real.Gamma_mul_Gamma_one_sub (1 / 2 : ℝ)
    rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
      show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, div_one] at href
  rcases hξ.1.eq_or_lt with rfl | hξ0
  · have h0 : caputoRegularizedDeriv (1 / 2) 0 (id : ℝ → ℝ) 0 = 0 := by
      rw [caputoRegularizedDeriv_of_ne_one (by norm_num), riemannLiouvilleDeriv_def]
      have hle : ∀ y ≤ (0 : ℝ), riemannLiouvilleIntegral (1 - 1 / 2) 0 (fun s : ℝ ↦ s - 0) y = 0 :=
        fun y hy ↦ riemannLiouvilleIntegral_of_le hy _
      have hd0 : HasDerivWithinAt
          (riemannLiouvilleIntegral (1 - 1 / 2) 0 (fun s : ℝ ↦ s - 0)) 0 (Iic 0) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr (fun y hy ↦ hle y hy)
          (hle 0 le_rfl)
      by_cases hd : DifferentiableAt ℝ
          (riemannLiouvilleIntegral (1 - 1 / 2) 0 (fun s : ℝ ↦ s - 0)) 0
      · exact (uniqueDiffWithinAt_Iic 0).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hd0
      · exact deriv_zero_of_not_differentiableAt hd
    rw [h0] at heq; norm_num at heq
  · have hval : caputoRegularizedDeriv (1 / 2) 0 (id : ℝ → ℝ) ξ =
        Real.Gamma 2 / Real.Gamma (3 / 2) * ξ ^ (1 / 2 : ℝ) := by
      have hp := caputoRegularizedDeriv_sub_rpow (m := 1 / 2) (β := 1) (a := 0) (t := ξ)
        (by norm_num) zero_lt_one hξ0
      rw [show (fun s : ℝ ↦ (s - 0) ^ (1 : ℝ)) = id by ext s; simp, sub_zero,
        show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) - 1 / 2 + 1 = 3 / 2 by norm_num,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hp
      exact hp
    have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    have hG32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2) * Real.Gamma (1 / 2) := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    rw [hval, hG2, hG32, sub_zero, Real.one_rpow, mul_one, zero_add] at heq
    have hξ_le : ξ ^ (1 / 2 : ℝ) ≤ 1 := by
      simpa using Real.rpow_le_rpow hξ0.le hξ.2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hpi_eq : Real.pi = 2 * ξ ^ (1 / 2 : ℝ) := by
      have h1 := congrArg (· * ((1 / 2 * Real.Gamma (1 / 2)) * Real.Gamma (1 / 2))) heq
      have h2 : (1 / (1 / 2 * Real.Gamma (1 / 2)) * ξ ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2)) *
          ((1 / 2 * Real.Gamma (1 / 2)) * Real.Gamma (1 / 2)) = ξ ^ (1 / 2 : ℝ) := by
        field_simp [hGh_pos.ne']
      rw [h2] at h1; linarith [hmul, h1]
    linarith [Real.pi_gt_three, hξ_le, hpi_eq]

/-- **Anchor sign comparison (lower bound)**: if $0 < m \le 1$, $f, g \in C([a, b])$,
`HasCaputoDerivAt m a f (g s) s` holds for all $s \in (a, b)$, and $g \ge 0$ on $(a, b)$, then
$f(a) \le f(t)$ for all $t \in [a, b]$. -/
theorem le_of_hasCaputoDerivAt_nonneg {m a b : ℝ} {f g : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hf_cont : ContinuousOn f (Icc a b))
    (hg_cont : ContinuousOn g (Icc a b)) (hcap : ∀ s ∈ Ioo a b, HasCaputoDerivAt m a f (g s) s)
    (hg_nn : ∀ s ∈ Ioo a b, 0 ≤ g s) :
    ∀ t ∈ Icc a b, f a ≤ f t := fun t ht ↦ by
  rw [eq_add_riemannLiouvilleIntegral_of_hasCaputoDerivAt hm0 hm1 hf_cont hg_cont hcap t ht]
  linarith [riemannLiouvilleIntegral_nonneg hm0 fun s hs ↦ hg_nn s ⟨hs.1, hs.2.trans_le ht.2⟩]

/-- **Anchor sign comparison (upper bound)**: if $0 < m \le 1$, $f, g \in C([a, b])$,
`HasCaputoDerivAt m a f (g s) s` holds for all $s \in (a, b)$, and $g \le 0$ on $(a, b)$, then
$f(t) \le f(a)$ for all $t \in [a, b]$. -/
theorem ge_of_hasCaputoDerivAt_nonpos {m a b : ℝ} {f g : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hf_cont : ContinuousOn f (Icc a b))
    (hg_cont : ContinuousOn g (Icc a b)) (hcap : ∀ s ∈ Ioo a b, HasCaputoDerivAt m a f (g s) s)
    (hg_np : ∀ s ∈ Ioo a b, g s ≤ 0) :
    ∀ t ∈ Icc a b, f t ≤ f a := fun t ht ↦ neg_le_neg_iff.mp <|
  le_of_hasCaputoDerivAt_nonneg hm0 hm1 hf_cont.neg hg_cont.neg
    (fun s hs ↦ (hcap s hs).neg) (fun s hs ↦ neg_nonneg.mpr (hg_np s hs)) t ht

/-- **Explicit polynomial counterexample to global monotonicity from positive Caputo derivative**:
for $f(t) = t - \frac{3}{4} t^2$ on $[0, 1]$ at fractional order $m = 1 / 2$, $f \in C^1([0, 1])$
and $({}^C D_{0^+}^{1/2} f)(t) > 0$ for every $t \in (0, 1)$, yet $f(1) < f(2 / 3)$ so $f$ is not
monotone on $[0, 1]$. -/
theorem exists_pos_caputoDeriv_not_monotoneOn :
    let f : ℝ → ℝ := fun t ↦ t - (3 / 4 : ℝ) * t ^ 2
    ContDiffOn ℝ 1 f (Icc 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 < caputoRegularizedDeriv (1 / 2) 0 f t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 < caputoDeriv (1 / 2) 0 f t) ∧
      f 1 < f (2 / 3) ∧
      ¬ MonotoneOn f (Icc 0 1) := by
  let f : ℝ → ℝ := fun t ↦ t - (3 / 4 : ℝ) * t ^ 2
  have hf_cd : ContDiffOn ℝ 1 f (Icc 0 1) :=
    (contDiff_id.sub (contDiff_const.mul (contDiff_id.pow 2))).contDiffOn
  have hpos_reg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < caputoRegularizedDeriv (1 / 2) 0 f t := fun t ht ↦ by
    have hd1 : HasCaputoDerivAt (1 / 2) 0 (fun s : ℝ ↦ s)
        (Real.Gamma 2 / Real.Gamma (3 / 2) * t ^ (1 / 2 : ℝ)) t := by
      have hp := hasCaputoDerivAt_sub_rpow (m := 1 / 2) (β := 1) (a := 0) (t := t)
        (by norm_num) zero_lt_one ht.1
      rwa [show (fun s : ℝ ↦ (s - 0) ^ (1 : ℝ)) = fun s ↦ s by ext s; simp, sub_zero,
        show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) - 1 / 2 + 1 = 3 / 2 by norm_num,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hp
    have hd2 : HasCaputoDerivAt (1 / 2) 0 (fun s : ℝ ↦ s ^ 2)
        (Real.Gamma 3 / Real.Gamma (5 / 2) * t ^ (3 / 2 : ℝ)) t := by
      have hp := hasCaputoDerivAt_sub_rpow (m := 1 / 2) (β := 2) (a := 0) (t := t)
        (by norm_num) zero_lt_two ht.1
      have hfn : (fun s : ℝ ↦ (s - 0) ^ (2 : ℝ)) = fun s ↦ s ^ 2 := by
        ext s; rw [sub_zero, Real.rpow_two]
      rwa [hfn, sub_zero, show (2 : ℝ) + 1 = 3 by norm_num,
        show (2 : ℝ) - 1 / 2 + 1 = 5 / 2 by norm_num,
        show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num] at hp
    have hdf : HasCaputoDerivAt (1 / 2) 0 f
        (Real.Gamma 2 / Real.Gamma (3 / 2) * t ^ (1 / 2 : ℝ) -
          (3 / 4 : ℝ) • (Real.Gamma 3 / Real.Gamma (5 / 2) * t ^ (3 / 2 : ℝ))) t :=
      (hd1.sub (by norm_num) continuousOn_id (continuousOn_const.smul (continuousOn_id.pow 2))
        ht (hd2.const_smul (3 / 4 : ℝ))).congr_of_eqOn_Icc ht fun _ _ ↦ rfl
    rw [hdf.caputoRegularizedDeriv, smul_eq_mul]
    have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    have hG3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero, hG2]; norm_num
    have hG52 : Real.Gamma (5 / 2 : ℝ) = (3 / 2) * Real.Gamma (3 / 2) := by
      rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hG32_pos : 0 < Real.Gamma (3 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    have ht32 : t ^ (3 / 2 : ℝ) = t ^ (1 / 2 : ℝ) * t := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add ht.1, Real.rpow_one]
    rw [hG2, hG3, hG52, ht32,
      show 1 / Real.Gamma (3 / 2) * t ^ (1 / 2 : ℝ) -
        3 / 4 * (2 / (3 / 2 * Real.Gamma (3 / 2)) * (t ^ (1 / 2 : ℝ) * t)) =
        (t ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2)) * (1 - t) by field_simp [hG32_pos.ne']; ring]
    have ht_pos : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht.1 _
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2; positivity
  have hpos_cap : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < caputoDeriv (1 / 2) 0 f t := fun t ht ↦ by
    rw [← caputoRegularizedDeriv_eq_caputoDeriv (by norm_num) (by norm_num) hf_cd ht]
    exact hpos_reg t ht
  exact ⟨hf_cd, hpos_reg, hpos_cap, by dsimp only [f]; norm_num, fun hmono ↦
    (show f 1 < f (2 / 3) by dsimp only [f]; norm_num).not_ge
      (hmono ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩ (by norm_num))⟩

end FractionalMVT

/-! ### Aguila-Camacho Convex Caputo Inequality and Volterra–Lyapunov Inequality -/

section ConvexInequality

private lemma bregman_quad_bound {U : Set ℝ} {Φ : ℝ → ℝ} {z₀ : ℝ}
    (hU_open : IsOpen U) (hΦ_cd : ContDiffOn ℝ 2 Φ U) (hΦ_conv : ConvexOn ℝ U Φ) (hz₀ : z₀ ∈ U) :
    let B : ℝ → ℝ := fun u ↦ Φ u - Φ z₀ - deriv Φ z₀ * (u - z₀)
    (∀ u ∈ U, 0 ≤ B u) ∧ ContinuousOn B U ∧
      (∀ u ∈ U, HasDerivAt B (deriv Φ u - deriv Φ z₀) u) ∧
      ∃ C > 0, ∃ η > 0, ∀ u : ℝ, |u - z₀| < η → B u ≤ C * (u - z₀) ^ 2 := by
  intro B
  have hΦ_diffAt : ∀ u ∈ U, DifferentiableAt ℝ Φ u := fun u hu ↦
    (hΦ_cd.contDiffAt (hU_open.mem_nhds hu)).differentiableAt (by norm_num)
  have hB_nn : ∀ u ∈ U, 0 ≤ B u := fun u hu ↦ by
    dsimp only [B]
    rcases lt_trichotomy u z₀ with huz | rfl | hzu
    · have hsl := hΦ_conv.slope_le_deriv hu hz₀ huz (hΦ_diffAt z₀ hz₀)
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr huz)] at hsl; linarith
    · ring_nf; exact le_rfl
    · have hsl := hΦ_conv.deriv_le_slope hz₀ hu hzu (hΦ_diffAt z₀ hz₀)
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hzu)] at hsl; linarith
  have hB_deriv : ∀ u ∈ U, HasDerivAt B (deriv Φ u - deriv Φ z₀) u := fun u hu ↦
    ((((hΦ_diffAt u hu).hasDerivAt.sub_const (Φ z₀)).sub
      (((hasDerivAt_id' u).sub_const z₀).const_mul (deriv Φ z₀))).congr_deriv (by ring))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hΦd_diffAt : DifferentiableAt ℝ (deriv Φ) z₀ :=
    ((hΦ_cd.deriv_of_isOpen hU_open (m := 1) (by norm_num)).contDiffAt
      (hU_open.mem_nhds hz₀)).differentiableAt one_ne_zero
  obtain ⟨C₁, hC₁_pos, hC₁_ev⟩ := Asymptotics.isBigO_iff'.mp hΦd_diffAt.isBigO_sub
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hC₁_ev
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀
  refine ⟨hB_nn, (hΦ_cd.continuousOn.sub continuousOn_const).sub
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)), hB_deriv,
    C₁, hC₁_pos, min r₁ r₂, lt_min hr₁ hr₂, fun u hu ↦ ?_⟩
  rcases eq_or_ne u z₀ with rfl | hne
  · simp [B]
  · have hseg : uIcc u z₀ ⊆ Metric.ball z₀ (min r₁ r₂) := fun z hz ↦ by
      rw [mem_uIcc] at hz; rw [Metric.mem_ball, Real.dist_eq]
      rcases hz with ⟨_, _⟩ | ⟨_, _⟩ <;> rw [abs_lt] <;>
        exact ⟨by linarith [(abs_lt.mp hu).1, lt_min hr₁ hr₂],
          by linarith [(abs_lt.mp hu).2, lt_min hr₁ hr₂]⟩
    have hB_seg : ∀ z ∈ uIcc u z₀, HasDerivAt B (deriv Φ z - deriv Φ z₀) z := fun z hz ↦
      hB_deriv z (hball₂ (Metric.ball_subset_ball (min_le_right _ _) (hseg hz)))
    obtain ⟨ξ, hξ, hmvt⟩ : ∃ ξ ∈ uIcc u z₀, B u - B z₀ = (deriv Φ ξ - deriv Φ z₀) * (u - z₀) := by
      rcases lt_or_gt_of_ne hne with hlt_u | hgt_u
      · obtain ⟨ξ, hξ, hm⟩ := exists_hasDerivAt_eq_slope B (fun z ↦ deriv Φ z - deriv Φ z₀) hlt_u
          (fun z hz ↦ (hB_seg z (uIcc_of_le hlt_u.le ▸ hz)).continuousAt.continuousWithinAt)
          (fun z hz ↦ hB_seg z (uIcc_of_le hlt_u.le ▸ Ioo_subset_Icc_self hz))
        exact ⟨ξ, uIcc_of_le hlt_u.le ▸ Ioo_subset_Icc_self hξ,
          by rw [eq_div_iff (sub_pos.mpr hlt_u).ne'] at hm; linarith⟩
      · obtain ⟨ξ, hξ, hm⟩ := exists_hasDerivAt_eq_slope B (fun z ↦ deriv Φ z - deriv Φ z₀) hgt_u
          (fun z hz ↦ (hB_seg z (uIcc_of_ge hgt_u.le ▸ hz)).continuousAt.continuousWithinAt)
          (fun z hz ↦ hB_seg z (uIcc_of_ge hgt_u.le ▸ Ioo_subset_Icc_self hz))
        exact ⟨ξ, uIcc_of_ge hgt_u.le ▸ Ioo_subset_Icc_self hξ,
          by rw [eq_div_iff (sub_pos.mpr hgt_u).ne'] at hm; linarith⟩
    have hξ_lip : |deriv Φ ξ - deriv Φ z₀| ≤ C₁ * |ξ - z₀| := by
      simpa [Real.norm_eq_abs] using hball₁ (Metric.ball_subset_ball (min_le_left _ _) (hseg hξ))
    have hξ_le : |ξ - z₀| ≤ |u - z₀| := by
      rw [mem_uIcc] at hξ
      rcases hξ with ⟨_, _⟩ | ⟨_, _⟩ <;> rw [abs_le] <;>
        exact ⟨by linarith [le_abs_self (u - z₀), neg_abs_le (u - z₀)],
          by linarith [le_abs_self (u - z₀), neg_abs_le (u - z₀)]⟩
    have hBz₀ : B z₀ = 0 := by dsimp only [B]; ring
    have hprod : (deriv Φ ξ - deriv Φ z₀) * (u - z₀) ≤ C₁ * (u - z₀) ^ 2 := by
      calc (deriv Φ ξ - deriv Φ z₀) * (u - z₀)
          ≤ |(deriv Φ ξ - deriv Φ z₀) * (u - z₀)| := le_abs_self _
        _ = |deriv Φ ξ - deriv Φ z₀| * |u - z₀| := abs_mul _ _
        _ ≤ (C₁ * |ξ - z₀|) * |u - z₀| := mul_le_mul_of_nonneg_right hξ_lip (abs_nonneg _)
        _ ≤ (C₁ * |u - z₀|) * |u - z₀| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_le hC₁_pos.le) (abs_nonneg _)
        _ = C₁ * (u - z₀) ^ 2 := by rw [mul_assoc, ← sq_abs (u - z₀)]; ring
    linarith [hmvt, hBz₀, hprod]

private lemma rlIntegral_nonpos_nonneg_at {m a b t : ℝ} {g w : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) (ht : t ∈ Ioo a b) (hg_cont : ContinuousOn g (Icc a b))
    (hg_le0 : ∀ s ∈ Icc a b, g s ≤ 0)
    (hcap_g : HasDerivAt (riemannLiouvilleIntegral (1 - m) a (fun s ↦ g s - g a))
      (riemannLiouvilleIntegral (1 - m) a w t) t)
    (hquad : ∃ C > 0, ∃ δ > 0, ∀ s ∈ Metric.ball t δ, -g s ≤ C * (s - t) ^ 2) :
    0 ≤ riemannLiouvilleIntegral (1 - m) a w t := by
  let F : ℝ → ℝ := riemannLiouvilleIntegral (1 - m) a (fun s ↦ g s - g a)
  have hGm : 0 < Real.Gamma (1 - m) := Real.Gamma_pos_of_pos (sub_pos.mpr hm1)
  have hG2m : 0 < Real.Gamma (2 - m) := Real.Gamma_pos_of_pos (by linarith)
  have hga_le0 : g a ≤ 0 := hg_le0 a ⟨le_rfl, (ht.1.trans ht.2).le⟩
  obtain ⟨C, hC_pos, δ_x, hδ_x, hball_x⟩ := hquad
  let y₁ : ℝ := min b (t + δ_x)
  have hty₁ : t < y₁ := lt_min ht.2 (by linarith)
  have hslope_lim : Tendsto (slope F t) (𝓝[>] t)
      (𝓝 (riemannLiouvilleIntegral (1 - m) a w t)) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hcap_g.hasDerivWithinAt
  have hlow_lim : Tendsto (fun y : ℝ ↦ -(C / Real.Gamma (2 - m) * (y - t) ^ (2 - m)))
      (𝓝[>] t) (𝓝 0) := by
    have h2m : 0 < 2 - m := by linarith
    have hrp : Tendsto (fun y : ℝ ↦ (y - t) ^ (2 - m)) (𝓝[>] t) (𝓝 0) := by
      simpa only [Real.zero_rpow h2m.ne', Function.comp_def] using
        (((Real.continuous_rpow_const h2m.le).tendsto 0).comp
          (by simpa [sub_self] using
            (tendsto_id (x := 𝓝 t)).sub (tendsto_const_nhds (x := t)))).mono_left
          (nhdsWithin_le_nhds (s := Ioi t))
    simpa using (hrp.const_mul (C / Real.Gamma (2 - m))).neg
  refine le_of_tendsto_of_tendsto hlow_lim hslope_lim ?_
  filter_upwards [Ioo_mem_nhdsGT hty₁] with y (hy : y ∈ Ioo t y₁)
  have hyb : y < b := hy.2.trans_le (min_le_left _ _)
  have hyδ : y < t + δ_x := hy.2.trans_le (min_le_right _ _)
  have hyt_pos : 0 < y - t := sub_pos.mpr hy.1
  have hsplit_z : ∀ z ∈ Icc t b, F z =
      riemannLiouvilleIntegral (1 - m) a g z -
        (z - a) ^ (1 - m) / Real.Gamma (2 - m) * g a := fun z hz ↦ by
    have hig : RiemannLiouvilleIntegrable (1 - m) a g z :=
      ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hm1)
        (hg_cont.mono (Icc_subset_Icc_right hz.2))
    have hic : RiemannLiouvilleIntegrable (1 - m) a (fun _ : ℝ ↦ g a) z :=
      ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hm1) continuousOn_const
    change riemannLiouvilleIntegral (1 - m) a (g - fun _ ↦ g a) z = _
    rw [riemannLiouvilleIntegral_sub hig hic,
      riemannLiouvilleIntegral_const (sub_pos.mpr hm1) (ht.1.le.trans hz.1) (g a),
      show 1 - m + 1 = 2 - m by ring, smul_eq_mul]
  have hig_y : IntegrableOn (fun s ↦ ((y - s) ^ ((1 - m) - 1) / Real.Gamma (1 - m)) * g s)
      (Ioo a y) := by
    simpa [smul_eq_mul] using riemannLiouvilleIntegrable_iff.mp
      (ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hm1)
        (hg_cont.mono (Icc_subset_Icc_right hyb.le)))
  have hig_t : IntegrableOn (fun s ↦ ((t - s) ^ ((1 - m) - 1) / Real.Gamma (1 - m)) * g s)
      (Ioo a t) := by
    simpa [smul_eq_mul] using riemannLiouvilleIntegrable_iff.mp
      (ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hm1)
        (hg_cont.mono (Icc_subset_Icc_right ht.2.le)))
  have hdisj : Disjoint (Ioo a t) (Ico t y) :=
    disjoint_left.mpr fun _ hs1 hs2 ↦ not_lt_of_ge hs2.1 hs1.2
  have hry_split : riemannLiouvilleIntegral (1 - m) a g y =
      (∫ s in Ioo a t, ((y - s) ^ ((1 - m) - 1) / Real.Gamma (1 - m)) * g s) +
        ∫ s in Ioo t y, ((y - s) ^ ((1 - m) - 1) / Real.Gamma (1 - m)) * g s := by
    rw [riemannLiouvilleIntegral_def]; simp_rw [smul_eq_mul]
    rw [← Ioo_union_Ico_eq_Ioo ht.1 hy.1.le, setIntegral_union hdisj measurableSet_Ico
      (hig_y.mono_set (Ioo_subset_Ioo_right hy.1.le))
      (hig_y.mono_set (fun s hs ↦ ⟨ht.1.trans_le hs.1, hs.2⟩)), integral_Ico_eq_integral_Ioo]
  have hrt_eq : riemannLiouvilleIntegral (1 - m) a g t =
      ∫ s in Ioo a t, ((t - s) ^ ((1 - m) - 1) / Real.Gamma (1 - m)) * g s := by
    rw [riemannLiouvilleIntegral_def]; simp_rw [smul_eq_mul]
  have hfar_nn : (∫ s in Ioo a t, ((t - s) ^ ((1 - m) - 1) / Real.Gamma (1 - m)) * g s) ≤
      ∫ s in Ioo a t, ((y - s) ^ ((1 - m) - 1) / Real.Gamma (1 - m)) * g s :=
    setIntegral_mono_on hig_t (hig_y.mono_set (Ioo_subset_Ioo_right hy.1.le))
      measurableSet_Ioo fun s hs ↦ mul_le_mul_of_nonpos_right
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.2)
          (by linarith [hy.1]) (by linarith : (1 - m) - 1 ≤ 0)) hGm.le)
        (hg_le0 s ⟨hs.1.le, hs.2.le.trans ht.2.le⟩)
  have hanc_nn : (y - a) ^ (1 - m) / Real.Gamma (2 - m) * g a ≤
      (t - a) ^ (1 - m) / Real.Gamma (2 - m) * g a :=
    mul_le_mul_of_nonpos_right (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (sub_nonneg.mpr ht.1.le) (by linarith [hy.1]) (by linarith)) hG2m.le)
      hga_le0
  have hnear_low : -(C / Real.Gamma (2 - m) * (y - t) ^ (2 - m)) * (y - t) ≤
      ∫ s in Ioo t y, ((y - s) ^ ((1 - m) - 1) / Real.Gamma (1 - m)) * g s := by
    have hker_ty : IntegrableOn (fun s : ℝ ↦
        ((y - s) ^ ((1 - m) - 1) / Real.Gamma (1 - m)) * (-(C * (y - t) ^ 2))) (Ioo t y) :=
      ((integrableOn_sub_rpow_Ioo_ineq (sub_pos.mpr hm1) hy.1.le).div_const _).mul_const _
    have hmono := setIntegral_mono_on hker_ty
      (hig_y.mono_set (Ioo_subset_Ioo_left ht.1.le)) measurableSet_Ioo fun s hs ↦ by
        have hys : 0 < y - s := sub_pos.mpr hs.2
        have hgs_le := hball_x s (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2, hyδ])
        have hst_sq : (s - t) ^ 2 ≤ (y - t) ^ 2 := by nlinarith [hs.1, hs.2]
        have hle : -(C * (y - t) ^ 2) ≤ g s := by nlinarith
        exact mul_le_mul_of_nonneg_left hle (by positivity)
    have heval : (∫ s in Ioo t y, ((y - s) ^ ((1 - m) - 1) / Real.Gamma (1 - m)) *
        (-(C * (y - t) ^ 2))) = -(C / Real.Gamma (2 - m) * (y - t) ^ (2 - m)) * (y - t) := by
      rw [integral_mul_const, integral_div, integral_sub_rpow_Ioo_ineq (sub_pos.mpr hm1) hy.1.le,
        show 2 - m = (1 - m) + 1 by ring, Real.Gamma_add_one (sub_pos.mpr hm1).ne',
        Real.rpow_add hyt_pos, Real.rpow_one]
      field_simp [(sub_pos.mpr hm1).ne', hGm.ne']
    linarith [hmono, heval]
  rw [slope_def_field, le_div_iff₀ hyt_pos, hsplit_z y ⟨hy.1.le, hyb.le⟩,
    hsplit_z t ⟨le_rfl, ht.2.le⟩, hry_split, hrt_eq]
  linarith [hfar_nn, hanc_nn, hnear_low]

/-- **Aguila-Camacho convex Caputo inequality (regularized $L^1$-derivative form)**: let
$0 < m \le 1$, $t \in (a, b)$, $\Phi \in C^2(U)$ be convex on an open set $U \subseteq \mathbb{R}$,
and $x : \mathbb{R} \to \mathbb{R}$ be continuous on $[a, b]$ with $x([a, b]) \subseteq U$,
$x \in C^1((a, b))$, and $x' \in L^1(a, b)$. Then both $x$ and $\Phi \circ x$ admit regularized
Caputo derivatives at $t$, and
$({}^C D_{a^+}^m (\Phi \circ x))(t) \le \Phi'(x(t)) \, ({}^C D_{a^+}^m x)(t)$. -/
theorem caputoRegularizedDeriv_comp_convex_le {m a b t : ℝ} {U : Set ℝ} {Φ x : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht : t ∈ Ioo a b) (hU_open : IsOpen U)
    (hΦ_cd : ContDiffOn ℝ 2 Φ U) (hΦ_conv : ConvexOn ℝ U Φ)
    (hx_cont : ContinuousOn x (Icc a b)) (hx_maps : MapsTo x (Icc a b) U)
    (hx_cd : ContDiffOn ℝ 1 x (Ioo a b)) (hxd_int : IntegrableOn (deriv x) (Ioo a b)) :
    (∃ x' φ' : ℝ, HasCaputoDerivAt m a x x' t ∧ HasCaputoDerivAt m a (Φ ∘ x) φ' t) ∧
      caputoRegularizedDeriv m a (Φ ∘ x) t ≤
        deriv Φ (x t) * caputoRegularizedDeriv m a x t := by
  have hΦ_diffAt : ∀ u ∈ U, DifferentiableAt ℝ Φ u := fun u hu ↦
    (hΦ_cd.contDiffAt (hU_open.mem_nhds hu)).differentiableAt (by norm_num)
  have hΦd_contOn : ContinuousOn (deriv Φ) U :=
    (hΦ_cd.continuousOn_derivWithin hU_open.uniqueDiffOn (by norm_num)).congr fun u hu ↦
      (derivWithin_of_isOpen hU_open hu).symm
  have hx_diffAt : ∀ s ∈ Ioo a b, HasDerivAt x (deriv x s) s := fun s hs ↦
    ((hx_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt one_ne_zero).hasDerivAt
  have hxd_contOn : ContinuousOn (deriv x) (Ioo a b) :=
    (hx_cd.continuousOn_derivWithin isOpen_Ioo.uniqueDiffOn le_rfl).congr fun s hs ↦
      (derivWithin_of_isOpen isOpen_Ioo hs).symm
  have hxd_contAt : ContinuousAt (deriv x) t := hxd_contOn.continuousAt (isOpen_Ioo.mem_nhds ht)
  let φ_d : ℝ → ℝ := fun s ↦ deriv Φ (x s) * deriv x s
  have hΦx_deriv : ∀ s ∈ Ioo a b, HasDerivAt (Φ ∘ x) (φ_d s) s := fun s hs ↦
    (hΦ_diffAt (x s) (hx_maps (Ioo_subset_Icc_self hs))).hasDerivAt.comp s (hx_diffAt s hs)
  have hΦdx_cont : ContinuousOn (fun s ↦ deriv Φ (x s)) (Icc a b) :=
    hΦd_contOn.comp hx_cont hx_maps
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦdx_cont
  have hφd_int : IntegrableOn φ_d (Ioo a b) :=
    (hxd_int.norm.const_mul K).mono'
      (((hΦdx_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
        hxd_int.aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        dsimp only [φ_d]; rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hK s (Ioo_subset_Icc_self hs)) (norm_nonneg _))
  have hφd_contAt : ContinuousAt φ_d t :=
    ((hΦd_contOn.continuousAt (hU_open.mem_nhds (hx_maps (Ioo_subset_Icc_self ht)))).comp
      (hx_diffAt t ht).continuousAt).mul hxd_contAt
  have hcap_x := hasCaputoDerivAt_of_continuousOn_integrableOn_deriv hm1 ht hx_cont hx_diffAt
    hxd_int hxd_contAt
  have hcap_Φx := hasCaputoDerivAt_of_continuousOn_integrableOn_deriv hm1 ht
    (hΦ_cd.continuousOn.comp hx_cont hx_maps) hΦx_deriv hφd_int hφd_contAt
  refine ⟨⟨_, _, hcap_x, hcap_Φx⟩, ?_⟩
  rw [hcap_x.caputoRegularizedDeriv, hcap_Φx.caputoRegularizedDeriv]
  rcases hm1.eq_or_lt with rfl | hlt
  · simp [φ_d]
  · simp only [hlt.ne, ↓reduceIte]
    let B : ℝ → ℝ := fun u ↦ Φ u - Φ (x t) - deriv Φ (x t) * (u - x t)
    obtain ⟨hB_nn, hB_cont, hB_deriv, C₁, hC₁_pos, η_u, hη_u, hB_quad⟩ :=
      bregman_quad_bound hU_open hΦ_cd hΦ_conv (hx_maps (Ioo_subset_Icc_self ht))
    let g : ℝ → ℝ := fun s ↦ -B (x s)
    let w : ℝ → ℝ := fun s ↦ (deriv Φ (x t) - deriv Φ (x s)) * deriv x s
    have hg_cont : ContinuousOn g (Icc a b) := (hB_cont.comp hx_cont hx_maps).neg
    have hg_deriv : ∀ s ∈ Ioo a b, HasDerivAt g (w s) s := fun s hs ↦
      (((hB_deriv (x s) (hx_maps (Ioo_subset_Icc_self hs))).comp s (hx_diffAt s hs)).neg)
        |>.congr_deriv (by dsimp only [w]; ring)
    have h1 := riemannLiouvilleIntegrable_of_integrableOn_continuousAt
      (sub_pos.mpr hlt) ht hxd_int hxd_contAt
    have h2 := riemannLiouvilleIntegrable_of_integrableOn_continuousAt
      (sub_pos.mpr hlt) ht hφd_int hφd_contAt
    have hw_eq : w = deriv Φ (x t) • deriv x - φ_d := by
      ext s; dsimp only [w, φ_d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hlin : deriv Φ (x t) * riemannLiouvilleIntegral (1 - m) a (deriv x) t -
        riemannLiouvilleIntegral (1 - m) a φ_d t = riemannLiouvilleIntegral (1 - m) a w t := by
      rw [hw_eq, riemannLiouvilleIntegral_sub (h1.smul _) h2,
        riemannLiouvilleIntegral_const_smul, smul_eq_mul]
    have hcap_g : HasDerivAt (riemannLiouvilleIntegral (1 - m) a (fun s ↦ g s - g a))
        (riemannLiouvilleIntegral (1 - m) a w t) t := by
      have hc := hasCaputoDerivAt_of_continuousOn_integrableOn_deriv hm1 ht hg_cont hg_deriv
        (hw_eq ▸ (hxd_int.smul (deriv Φ (x t))).sub hφd_int)
        (hw_eq ▸ (hxd_contAt.const_smul (deriv Φ (x t))).sub hφd_contAt)
      simpa [hlt.ne, hasCaputoDerivAt_of_ne_one_iff hlt.ne] using hc
    obtain ⟨C₂, hC₂_pos, hC₂_ev⟩ := Asymptotics.isBigO_iff'.mp
      (hx_diffAt t ht).differentiableAt.isBigO_sub
    obtain ⟨δ_x, hδ_x, hball_x⟩ := Metric.mem_nhds_iff.mp
      (((hx_diffAt t ht).continuousAt.eventually (Metric.ball_mem_nhds (x t) hη_u)).and hC₂_ev)
    have hnn := rlIntegral_nonpos_nonneg_at hm0 hlt ht hg_cont
      (fun s hs ↦ neg_nonpos.mpr (hB_nn (x s) (hx_maps hs))) hcap_g
      ⟨C₁ * C₂ ^ 2, by positivity, δ_x, hδ_x, fun s hs ↦ by
        obtain ⟨hs_η, hs_lip⟩ := hball_x hs
        have hxs_lip : |x s - x t| ≤ C₂ * |s - t| := by simpa [Real.norm_eq_abs] using hs_lip
        calc -g s = B (x s) := neg_neg _
          _ ≤ C₁ * (x s - x t) ^ 2 := hB_quad (x s) (by simpa [Real.dist_eq] using hs_η)
          _ ≤ C₁ * (C₂ * |s - t|) ^ 2 := mul_le_mul_of_nonneg_left
              (sq_abs (x s - x t) ▸ pow_le_pow_left₀ (abs_nonneg _) hxs_lip 2) hC₁_pos.le
          _ = C₁ * C₂ ^ 2 * (s - t) ^ 2 := by rw [mul_pow, sq_abs]; ring⟩
    linarith [hlin, hnn]

/-- **Aguila-Camacho convex Caputo inequality on $C^1([a, b])$ (regularized form)**: for
$0 < m \le 1$, $t \in (a, b)$, $\Phi \in C^2(U)$ convex on an open set $U \subseteq \mathbb{R}$,
and $x \in C^1([a, b])$ with $x([a, b]) \subseteq U$,
$({}^C D_{a^+}^m (\Phi \circ x))(t) \le \Phi'(x(t)) \, ({}^C D_{a^+}^m x)(t)$. -/
theorem caputoRegularizedDeriv_comp_convex_le_of_contDiffOn {m a b t : ℝ} {U : Set ℝ}
    {Φ x : ℝ → ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (ht : t ∈ Ioo a b) (hU_open : IsOpen U)
    (hΦ_cd : ContDiffOn ℝ 2 Φ U) (hΦ_conv : ConvexOn ℝ U Φ)
    (hx_cd : ContDiffOn ℝ 1 x (Icc a b)) (hx_maps : MapsTo x (Icc a b) U) :
    caputoRegularizedDeriv m a (Φ ∘ x) t ≤ deriv Φ (x t) * caputoRegularizedDeriv m a x t := by
  have hab : a < b := ht.1.trans ht.2
  have hxd_cont : ContinuousOn (derivWithin x (Icc a b)) (Icc a b) :=
    hx_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hxd_int : IntegrableOn (deriv x) (Ioo a b) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      (hxd_cont.intervalIntegrable_of_Icc hab.le)).congr_fun
      (fun s hs ↦ derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)) measurableSet_Ioo
  exact (caputoRegularizedDeriv_comp_convex_le hm0 hm1 ht hU_open hΦ_cd hΦ_conv
    hx_cd.continuousOn hx_maps (hx_cd.mono Ioo_subset_Icc_self) hxd_int).2

/-- **Aguila-Camacho convex Caputo inequality on $C^1([a, b])$ (`caputoDerivExact` form)**: for
$0 < m \le 1$, $t \in (a, b)$, $\Phi \in C^2(U)$ convex on an open set $U \subseteq \mathbb{R}$,
and $x \in C^1([a, b])$ with $x([a, b]) \subseteq U$,
`caputoDerivExact m a (Φ ∘ x) t ≤ deriv Φ (x t) * caputoDerivExact m a x t`. -/
theorem caputoDerivExact_comp_convex_le {m a b t : ℝ} {U : Set ℝ} {Φ x : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht : t ∈ Ioo a b) (hU_open : IsOpen U)
    (hΦ_cd : ContDiffOn ℝ 2 Φ U) (hΦ_conv : ConvexOn ℝ U Φ)
    (hx_cd : ContDiffOn ℝ 1 x (Icc a b)) (hx_maps : MapsTo x (Icc a b) U) :
    caputoDerivExact m a (Φ ∘ x) t ≤ deriv Φ (x t) * caputoDerivExact m a x t := by
  have hΦx_cd : ContDiffOn ℝ 1 (Φ ∘ x) (Icc a b) :=
    (hΦ_cd.of_le (by norm_num)).comp hx_cd hx_maps
  rw [← caputoRegularizedDeriv_eq_caputoDerivExact hm0 hm1 hΦx_cd ht,
    ← caputoRegularizedDeriv_eq_caputoDerivExact hm0 hm1 hx_cd ht]
  exact caputoRegularizedDeriv_comp_convex_le_of_contDiffOn hm0 hm1 ht hU_open hΦ_cd hΦ_conv
    hx_cd hx_maps

private lemma volterraLyapunov_contDiffOn_and_convexOn {xstar : ℝ} (hxstar : 0 < xstar) :
    let Φ : ℝ → ℝ := fun u ↦ u - xstar - xstar * Real.log (u / xstar)
    ContDiffOn ℝ 2 Φ (Ioi 0) ∧ ConvexOn ℝ (Ioi 0) Φ ∧ ∀ u > 0, deriv Φ u = 1 - xstar / u := by
  intro Φ
  have hcd : ContDiffOn ℝ 2 Φ (Ioi 0) :=
    (contDiffOn_id.sub contDiffOn_const).sub
      (contDiffOn_const.mul ((contDiffOn_id.div_const xstar).log fun u (hu : 0 < u) ↦
        div_ne_zero hu.ne' hxstar.ne'))
  have hder : ∀ u > 0, deriv Φ u = 1 - xstar / u := fun u hu ↦ by
    have hd_log : HasDerivAt (fun v : ℝ ↦ Real.log (v / xstar)) ((1 / xstar) / (u / xstar)) u :=
      ((hasDerivAt_id' u).div_const xstar).log (div_ne_zero hu.ne' hxstar.ne')
    have hd_Φ : HasDerivAt Φ (1 - xstar * ((1 / xstar) / (u / xstar))) u :=
      (((hasDerivAt_id' u).sub_const xstar).sub (hd_log.const_mul xstar)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    rw [hd_Φ.deriv]; field_simp [hu.ne', hxstar.ne']
  have hder2 : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ (deriv^[2] Φ) u := fun u (hu : 0 < u) ↦ by
    have hd1 : HasDerivAt (fun v : ℝ ↦ 1 - xstar / v) (xstar / u ^ 2) u :=
      (((hasDerivAt_const u 1).sub ((hasDerivAt_const u xstar).div (hasDerivAt_id' u) hu.ne'))
        |>.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hd2 : HasDerivAt (deriv Φ) (xstar / u ^ 2) u := hd1.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hu] with v (hv : 0 < v) using hder v hv)
    rw [Function.iterate_succ_apply', Function.iterate_one, hd2.deriv]; positivity
  exact ⟨hcd, convexOn_of_deriv2_nonneg' (convex_Ioi 0) (hcd.differentiableOn (by norm_num))
    ((hcd.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn one_ne_zero) hder2,
    hder⟩

/-- **Vargas-De-León's Volterra–Lyapunov Caputo inequality (regularized $L^1$-derivative form)**:
for $0 < m \le 1$, $t \in (a, b)$, $x^* > 0$, and $x : \mathbb{R} \to \mathbb{R}$ continuous and
strictly positive on $[a, b]$ with $x \in C^1((a, b))$ and $x' \in L^1(a, b)$, both $x$ and
$s \mapsto x(s) - x^* - x^* \log(x(s) / x^*)$ admit regularized Caputo derivatives at $t$, and
$({}^C D_{a^+}^m (s \mapsto x(s) - x^* - x^* \log(x(s) / x^*)))(t) \le
(1 - x^* / x(t)) \, ({}^C D_{a^+}^m x)(t)$. -/
theorem caputoRegularizedDeriv_volterraLyapunov_le {m a b t xstar : ℝ} {x : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht : t ∈ Ioo a b) (hxstar : 0 < xstar)
    (hx_cont : ContinuousOn x (Icc a b)) (hx_pos : ∀ s ∈ Icc a b, 0 < x s)
    (hx_cd : ContDiffOn ℝ 1 x (Ioo a b)) (hxd_int : IntegrableOn (deriv x) (Ioo a b)) :
    (∃ x' v' : ℝ, HasCaputoDerivAt m a x x' t ∧
        HasCaputoDerivAt m a (fun s ↦ x s - xstar - xstar * Real.log (x s / xstar)) v' t) ∧
      caputoRegularizedDeriv m a (fun s ↦ x s - xstar - xstar * Real.log (x s / xstar)) t ≤
        (1 - xstar / x t) * caputoRegularizedDeriv m a x t := by
  obtain ⟨hΦ_cd, hΦ_conv, hΦ_der⟩ := volterraLyapunov_contDiffOn_and_convexOn hxstar
  have hmain := caputoRegularizedDeriv_comp_convex_le hm0 hm1 ht isOpen_Ioi hΦ_cd hΦ_conv
    hx_cont hx_pos hx_cd hxd_int
  rwa [hΦ_der (x t) (hx_pos t (Ioo_subset_Icc_self ht))] at hmain

/-- **Vargas-De-León's Volterra–Lyapunov Caputo inequality on $C^1([a, b])$ (regularized form)**:
for $0 < m \le 1$, $t \in (a, b)$, $x^* > 0$, and $x \in C^1([a, b])$ strictly positive on
$[a, b]$,
`caputoRegularizedDeriv m a (fun s ↦ x s - xstar - xstar * Real.log (x s / xstar)) t ≤
(1 - xstar / x t) * caputoRegularizedDeriv m a x t`. -/
theorem caputoRegularizedDeriv_volterraLyapunov_le_of_contDiffOn {m a b t xstar : ℝ} {x : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht : t ∈ Ioo a b) (hxstar : 0 < xstar)
    (hx_cd : ContDiffOn ℝ 1 x (Icc a b)) (hx_pos : ∀ s ∈ Icc a b, 0 < x s) :
    caputoRegularizedDeriv m a (fun s ↦ x s - xstar - xstar * Real.log (x s / xstar)) t ≤
      (1 - xstar / x t) * caputoRegularizedDeriv m a x t := by
  obtain ⟨hΦ_cd, hΦ_conv, hΦ_der⟩ := volterraLyapunov_contDiffOn_and_convexOn hxstar
  have hmain := caputoRegularizedDeriv_comp_convex_le_of_contDiffOn hm0 hm1 ht isOpen_Ioi
    hΦ_cd hΦ_conv hx_cd hx_pos
  rwa [hΦ_der (x t) (hx_pos t (Ioo_subset_Icc_self ht))] at hmain

/-- **Vargas-De-León's Volterra–Lyapunov Caputo inequality on $C^1([a, b])$ (`caputoDerivExact`
form)**: for $0 < m \le 1$, $t \in (a, b)$, $x^* > 0$, and $x \in C^1([a, b])$ strictly positive on
$[a, b]$,
`caputoDerivExact m a (fun s ↦ x s - xstar - xstar * Real.log (x s / xstar)) t ≤
(1 - xstar / x t) * caputoDerivExact m a x t`. -/
theorem caputoDerivExact_volterraLyapunov_le {m a b t xstar : ℝ} {x : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht : t ∈ Ioo a b) (hxstar : 0 < xstar)
    (hx_cd : ContDiffOn ℝ 1 x (Icc a b)) (hx_pos : ∀ s ∈ Icc a b, 0 < x s) :
    caputoDerivExact m a (fun s ↦ x s - xstar - xstar * Real.log (x s / xstar)) t ≤
      (1 - xstar / x t) * caputoDerivExact m a x t := by
  obtain ⟨hΦ_cd, hΦ_conv, hΦ_der⟩ := volterraLyapunov_contDiffOn_and_convexOn hxstar
  have hmain := caputoDerivExact_comp_convex_le hm0 hm1 ht isOpen_Ioi hΦ_cd hΦ_conv hx_cd hx_pos
  rwa [hΦ_der (x t) (hx_pos t (Ioo_subset_Icc_self ht))] at hmain

end ConvexInequality

end PaperLib.MeasureTheory
