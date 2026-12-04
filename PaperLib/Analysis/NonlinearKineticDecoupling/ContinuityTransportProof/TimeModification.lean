module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.TimeModStrong

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Jointly Borel Measurable Time Modification, Renormalized Balance, and Cauchy Trace

Completes the DiPerna–Lions time-modification and global renormalized balance pipeline in
`MeasureTheory.ContinuityTransportProof`:

1. **Time Modification and Global Integrated Balance**
   (`exists_locContWeakSolution_and_renormBalance_of_weak`): combines the slicewise strongly
   time-continuous curve `exists_weakStar_curve_and_strong_locCont` from `TimeModStrong` with the
   dyadic piecewise-constant Borel measurable selector
   `exists_jointlyMeasurable_ae_eq_of_tendsto_eLpNorm_one` from `TimeModHelpers` and the global
   logarithmic-cutoff balance traces `exists_continuousOn_global_balance_of_bdd` from
   `TimeModTrace` to produce a jointly Borel measurable representative
   $u_{\mathrm{mod}} \in L^\infty([0, T]; L^{p'}(\mathbb{R}^d)) \cap
   \bigcap_{1 \le q \le p',\, q < \infty} C([0, T]; L^q_{\mathrm{loc}}(\mathbb{R}^d))$ agreeing
   with $u$ at a.e. $t \in (0, T)$, solving the weak continuity equation, and (when $p' < \infty$)
   satisfying the global integrated renormalized balance identity on every subinterval
   $[t_1, t_2] \subseteq [0, T]$.
2. **Cauchy Initial-Trace Preservation** (`locContWeakSolution_zero_ae_eq_of_cauchy_weak`): proves
   that whenever $u_{\mathrm{mod}}$ is a locally time-continuous weak solution agreeing slice-a.e.
   on $(0, T)$ with a weak Cauchy solution $(w, w_0)$ on $(-\infty, T) \times \mathbb{R}^d$,
   $u_{\mathrm{mod}}(0) = w_0$ a.e. on $\mathbb{R}^d$ by integrating by parts against
   $\eta(t) \psi(x)$ with $\eta \in C_c^\infty((-\infty, T))$ and $\eta(0) = 1$.
3. **Combined Cauchy Modification Corollary** (`exists_locContWeakSolution_of_cauchy_weak`):
   directly upgrades any bounded-in-time weak Cauchy solution $(w, w_0)$ to a locally
   time-continuous weak solution $w_{\mathrm{mod}}$ with $w_{\mathrm{mod}}(0) = w_0$ a.e.,
   matching the exact `h_mod` interface of `CauchyExistence.exists_cauchy_locCont_solution`.

## Main declarations

- `MeasureTheory.ContinuityTransportProof.exists_locContWeakSolution_and_renormBalance_of_weak`
- `MeasureTheory.ContinuityTransportProof.locContWeakSolution_zero_ae_eq_of_cauchy_weak`
- `MeasureTheory.ContinuityTransportProof.exists_locContWeakSolution_of_cauchy_weak`
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped ENNReal NNReal ContDiff Convolution Topology

namespace MeasureTheory.ContinuityTransportProof

/-! ### Section 1: Spacetime A.E. Coincidence and Continuous Trace Helpers -/

section SpacetimeHelpers

private lemma ae_eq_spacetime_of_slice_ae {d : ℕ} {T : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : Measurable (Function.uncurry u))
    (hv_meas : Measurable (Function.uncurry v))
    (hae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), u t =ᵐ[volume] v t) :
    Function.uncurry u =ᵐ[volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)] Function.uncurry v := by
  rw [Filter.EventuallyEq, volume_prod_restrict_Ioo_univ,
    Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hu_meas hv_meas)]
  exact hae

private lemma eq_on_Icc_of_ae_Ioo_of_continuousOn {T : ℝ} (hT : 0 < T)
    {f₁ f₂ : ℝ → ℝ} (hc1 : ContinuousOn f₁ (Set.Icc 0 T)) (hc2 : ContinuousOn f₂ (Set.Icc 0 T))
    (hae : f₁ =ᵐ[volume.restrict (Set.Ioo 0 T)] f₂) :
    ∀ t ∈ Set.Icc 0 T, f₁ t = f₂ t := fun t ht ↦ by
  by_contra hne
  have hpos : 0 < |f₁ t - f₂ t| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp (hc1.sub hc2) t ht _ hpos
  set a : ℝ := max 0 (t - δ / 2)
  set b : ℝ := min T (t + δ / 2)
  have hab : a < b := lt_min (max_lt hT (by linarith [ht.2]))
    (max_lt (by linarith [ht.1]) (by linarith))
  have hsub : Set.Ioo a b ⊆ Set.Ioo 0 T := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have hμ_ne : volume.restrict (Set.Ioo a b) ≠ 0 := fun h0 ↦ by
    have hv : volume (Set.Ioo a b) = 0 := by
      simpa [Measure.restrict_apply_univ] using congrArg (fun μ ↦ μ Set.univ) h0
    rw [Real.volume_Ioo] at hv
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hv
  have _ : (ae (volume.restrict (Set.Ioo a b))).NeBot := ae_neBot.mpr hμ_ne
  obtain ⟨s, hs_mem, hs_eq⟩ := ((ae_restrict_mem measurableSet_Ioo).and
    (ae_mono (Measure.restrict_mono hsub le_rfl) hae)).exists
  have hs_Icc : s ∈ Set.Icc 0 T := Ioo_subset_Icc_self (hsub hs_mem)
  have hs_dist : dist s t < δ := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right 0 (t - δ / 2), hs_mem.1],
      by linarith [min_le_right T (t + δ / 2), hs_mem.2]⟩
  have hclose := hδ s hs_Icc hs_dist
  dsimp only [Pi.sub_apply] at hclose
  rw [hs_eq, sub_self, Real.dist_eq, zero_sub, abs_neg] at hclose
  linarith

private lemma continuousOn_integral_lipschitz_mul_compact {d : ℕ} {T : ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_loc : ∀ t ∈ Set.Icc 0 T, LocallyIntegrable (v t) volume)
    (hv_cont1 : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ∈ Set.Icc 0 T,
      Tendsto (fun t ↦ eLpNorm (v t - v t₀) 1 (volume.restrict K))
        (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0))
    {γ : ℝ → ℝ} (hγ_c1 : ContDiff ℝ 1 γ) {B₁ : ℝ} (hB₁ : 0 ≤ B₁)
    (hγ_der : ∀ s : ℝ, |deriv γ s| ≤ B₁)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cs : HasCompactSupport ζ) :
    ContinuousOn (fun t ↦ ∫ x, γ (v t x) * ζ x) (Set.Icc 0 T) := by
  set K : Set (EuclideanSpace ℝ (Fin d)) := tsupport ζ
  have hK : IsCompact K := hζ_cs.isCompact
  obtain ⟨Cζ_raw, hCζ_raw⟩ := hζ_cs.exists_bound_of_continuous hζ_cd.continuous
  set Cζ : ℝ := max Cζ_raw 0
  have hCζ : ∀ x, ‖ζ x‖ ≤ Cζ := fun x ↦ (hCζ_raw x).trans (le_max_left _ _)
  have hγ_lip : ∀ a b : ℝ, |γ a - γ b| ≤ B₁ * |a - b| := fun a b ↦ by
    have hd : Differentiable ℝ γ := hγ_c1.differentiable one_ne_zero
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ hd x) (fun x _ ↦ by simpa [Real.norm_eq_abs] using hγ_der x)
      convex_univ (mem_univ b) (mem_univ a)
  have hint_slice : ∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ γ (v t x) * ζ x) volume :=
    fun t ht ↦ by
      have hind : (fun x ↦ γ (v t x) * ζ x) = K.indicator fun x ↦ γ (v t x) * ζ x :=
        funext fun x ↦ by
          by_cases hx : x ∈ K
          · exact (Set.indicator_of_mem hx (fun y ↦ γ (v t y) * ζ y)).symm
          · have h0 : ζ x = 0 := eq_zero_of_notMem_tsupport hx
            rw [Set.indicator_of_notMem hx, h0, mul_zero]
      rw [hind, integrable_indicator_iff hK.measurableSet]
      have hv_K : IntegrableOn (v t) K volume := (hv_loc t ht).integrableOn_isCompact hK
      have hconst_K : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ Cζ * |γ 0|) K volume :=
        integrableOn_const hK.measure_lt_top.ne
      refine (hconst_K.add (hv_K.norm.const_mul (Cζ * B₁))).mono'
        ((hγ_c1.continuous.comp_aestronglyMeasurable hv_K.aestronglyMeasurable).mul
          hζ_cd.continuous.aestronglyMeasurable.restrict)
        (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs (γ _)]
      have hval : |γ (v t x)| ≤ |γ 0| + B₁ * |v t x| := by
        have h := hγ_lip (v t x) 0
        rw [sub_zero] at h
        linarith [abs_sub_abs_le_abs_sub (γ (v t x)) (γ 0)]
      calc |γ (v t x)| * ‖ζ x‖
          ≤ (|γ 0| + B₁ * |v t x|) * Cζ :=
            mul_le_mul hval (hCζ x) (norm_nonneg _) (by positivity)
        _ = Cζ * |γ 0| + (Cζ * B₁) * ‖v t x‖ := by rw [Real.norm_eq_abs]; ring
  intro t₀ ht₀
  rw [ContinuousWithinAt, ← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  have htoR := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hv_cont1 K hK t₀ ht₀)
  rw [ENNReal.toReal_zero] at htoR
  have hscaled : Tendsto (fun t ↦ (B₁ * Cζ) *
      (eLpNorm (v t - v t₀) 1 (volume.restrict K)).toReal)
      (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using htoR.const_mul (B₁ * Cζ)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun t ht ↦ ?_) hscaled
  rw [← integral_sub (hint_slice t ht) (hint_slice t₀ ht₀)]
  have hK_eq : (∫ x, (γ (v t x) * ζ x - γ (v t₀ x) * ζ x)) =
      ∫ x in K, (γ (v t x) - γ (v t₀ x)) * ζ x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have h0 : ζ x = 0 := eq_zero_of_notMem_tsupport hx
      simp [h0]]
    exact setIntegral_congr_fun hK.measurableSet fun _ _ ↦ by ring
  rw [hK_eq]
  have hsub_K : IntegrableOn (fun x ↦ (γ (v t x) - γ (v t₀ x)) * ζ x) K volume :=
    ((hint_slice t ht).sub (hint_slice t₀ ht₀)).integrableOn.congr_fun
      (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring) hK.measurableSet
  have hv_diff_K : IntegrableOn (fun x ↦ ‖(v t - v t₀) x‖) K volume :=
    (((hv_loc t ht).sub (hv_loc t₀ ht₀)).integrableOn_isCompact hK).norm
  have hm_diff : AEStronglyMeasurable (v t - v t₀) (volume.restrict K) :=
    ((hv_loc t ht).sub (hv_loc t₀ ht₀)).aestronglyMeasurable.restrict
  calc ‖∫ x in K, (γ (v t x) - γ (v t₀ x)) * ζ x‖
      ≤ ∫ x in K, ‖(γ (v t x) - γ (v t₀ x)) * ζ x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in K, (B₁ * Cζ) * ‖(v t - v t₀) x‖ := by
        refine integral_mono hsub_K.norm (hv_diff_K.const_mul (B₁ * Cζ)) fun x ↦ ?_
        change ‖(γ (v t x) - γ (v t₀ x)) * ζ x‖ ≤ (B₁ * Cζ) * ‖v t x - v t₀ x‖
        rw [norm_mul, Real.norm_eq_abs (γ _ - γ _), Real.norm_eq_abs (v t x - v t₀ x)]
        calc |γ (v t x) - γ (v t₀ x)| * ‖ζ x‖
            ≤ (B₁ * |v t x - v t₀ x|) * Cζ :=
              mul_le_mul (hγ_lip _ _) (hCζ x) (norm_nonneg _) (by positivity)
          _ = (B₁ * Cζ) * |v t x - v t₀ x| := by ring
    _ = (B₁ * Cζ) * (eLpNorm (v t - v t₀) 1 (volume.restrict K)).toReal := by
        rw [integral_const_mul, integral_norm_eq_lintegral_eNorm hm_diff,
          ← eLpNorm_one_eq_lintegral_eNorm hm_diff]

private lemma isSmoothCompactTestOn_Iio_prod {d : ℕ} {T : ℝ}
    {η : ℝ → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Set.Iio T)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cs : HasCompactSupport ζ) :
    IsSmoothCompactTestOn (Set.Iio T ×ˢ Set.univ) (fun q ↦ η q.1 * ζ q.2) := by
  refine ⟨(hη_cd.comp contDiff_fst).mul (hζ_cd.comp contDiff_snd), ?_, ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (hη_cs.isCompact.prod hζ_cs.isCompact)
      fun q hq ↦ ?_
    rw [Function.mem_support] at hq
    exact ⟨subset_tsupport η fun h0 ↦ hq (by simp [h0]),
      subset_tsupport ζ fun h0 ↦ hq (by simp [h0])⟩
  · refine (closure_minimal ?_ ((isClosed_tsupport η).prod (isClosed_tsupport ζ))).trans
      (Set.prod_mono hη_sub (subset_univ _))
    intro q hq
    rw [Function.mem_support] at hq
    exact ⟨subset_tsupport η fun h0 ↦ hq (by simp [h0]),
      subset_tsupport ζ fun h0 ↦ hq (by simp [h0])⟩

end SpacetimeHelpers

/-! ### Section 2: Jointly Measurable Time Modification and Global Integrated Balance -/

section TimeModificationAndBalance

/-- **DiPerna–Lions Jointly Borel Measurable Time Modification and Global Renormalized Balance**:
for any bounded-in-time $L^{p'}$ weak solution $u$ of $\partial_t u + \mathrm{div}_x(b u) = 0$ on
$(0, T) \times \mathbb{R}^d$, constructs a jointly Borel measurable representative
$u_{\mathrm{mod}}$ agreeing with $u$ at a.e. $t \in (0, T)$, strongly continuous in
$\bigcap_{1 \le q \le p',\, q < \infty} C([0, T]; L^q_{\mathrm{loc}}(\mathbb{R}^d))$, solving the
weak continuity equation, and (when $p' < \infty$) satisfying the global integrated renormalized
balance identity on every $[t_1, t_2] \subseteq [0, T]$ for every $C^1$ renormalizer $\beta$ with
$\beta(0) = 0$ and $|\beta(s)|, |s \beta'(s)| \le C |s|^{p'}$. -/
theorem exists_locContWeakSolution_and_renormBalance_of_weak {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hb_loc : LocallyIntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hDb_loc : LocallyIntegrableOn (Function.uncurry Db) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    (hDb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (Db t) p (volume.restrict K) < ⊤)
    (hb_weak : ∀ (i j : Fin d) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          b q.1 q.2 i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1)) =
        -∫ q in Set.Ioo 0 T ×ˢ Set.univ, Db q.1 q.2 (EuclideanSpace.single j 1) i * φ q)
    (hdiv_lp : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤)
    (hgrowth : p' ≠ ⊤ → ∃ b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable (Function.uncurry b₁) ∧ Measurable (Function.uncurry b₂) ∧
      IntegrableOn (Function.uncurry b₁) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∫⁻ t in Set.Ioo 0 T, eLpNorm (b₂ t) ⊤ volume < ⊤) ∧
      ∀ᵐ q ∂volume.restrict (Set.Ioo 0 T ×ˢ Set.univ),
        ‖b q.1 q.2‖ / (1 + ‖q.2‖) = b₁ q.1 q.2 + b₂ q.1 q.2)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    (hu_loc : LocallyIntegrableOn (Function.uncurry u) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hub_loc : LocallyIntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u q.1 q.2 • b q.1 q.2)
      (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hu_weak : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))) = 0) :
    ∃ uMod : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable (Function.uncurry uMod) ∧
      LocallyIntegrableOn (Function.uncurry uMod) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      LocallyIntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ uMod q.1 q.2 • b q.1 q.2)
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
        IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            uMod q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (uMod q.1 q.2 • b q.1 q.2))
          (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
        (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
            (uMod q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (uMod q.1 q.2 • b q.1 q.2))) = 0) ∧
      (∀ t ∈ Set.Icc 0 T, MemLp (uMod t) p' volume) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, eLpNorm (uMod t) p' volume ≤ ENNReal.ofReal M) ∧
      (∀ q : ℝ≥0∞, 1 ≤ q → q ≤ p' → q ≠ ⊤ →
        ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ∈ Set.Icc 0 T,
          Tendsto (fun t ↦ eLpNorm (uMod t - uMod t₀) q (volume.restrict K))
            (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0)) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), uMod t =ᵐ[volume] u t) ∧
      (p' ≠ ⊤ → ∀ β : ℝ → ℝ, ContDiff ℝ 1 β → β 0 = 0 →
        (∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ,
          |β s| ≤ C * |s| ^ p'.toReal ∧ |s * deriv β s| ≤ C * |s| ^ p'.toReal) →
        ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
          Integrable (fun x ↦ β (uMod t₁ x)) volume ∧
          Integrable (fun x ↦ β (uMod t₂ x)) volume ∧
          IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
              (uMod q.1 q.2 * deriv β (uMod q.1 q.2) - β (uMod q.1 q.2)))
            (Set.Ioc t₁ t₂ ×ˢ Set.univ) volume ∧
          (∫ x, β (uMod t₂ x)) - (∫ x, β (uMod t₁ x)) =
            -∫ q in Set.Ioc t₁ t₂ ×ˢ Set.univ,
              (∑ i : Fin d, Db q.1 q.2 (EuclideanSpace.single i 1) i) *
                (uMod q.1 q.2 * deriv β (uMod q.1 q.2) - β (uMod q.1 q.2))) := by
  have hp'1 : 1 ≤ p' := hpp'.symm.one_le
  -- 1. Construct `uRaw` with strong `C([0, T]; L^q_loc)` continuity
  obtain ⟨uRaw, huRaw_mem, ⟨M, hM0, huRaw_bdd⟩, huRaw_ae_u, huRaw_cont⟩ :=
    exists_weakStar_curve_and_strong_locCont hT hpp' hb_meas hDb_meas hb_loc hDb_loc hb_lp hDb_lp
      hb_weak hdiv_lp hgrowth hu_meas hu_bdd hu_weak
  -- 2. Upgrade `uRaw` to jointly Borel measurable `uMod` agreeing a.e. at EVERY `t ∈ [0, T]`!
  obtain ⟨uMod, huMod_meas, huMod_ae_raw⟩ :=
    exists_jointlyMeasurable_ae_eq_of_tendsto_eLpNorm_one hT huRaw_mem
      (fun N t₀ ht₀ ↦ huRaw_cont 1 le_rfl hp'1 ENNReal.one_ne_top
        (closedBall 0 N) (isCompact_closedBall 0 N) t₀ ht₀)
  -- 3. Transfer slice bounds, `C([0, T]; L^q_loc)` continuity, and spacetime properties to `uMod`
  have huMod_mem : ∀ t ∈ Set.Icc 0 T, MemLp (uMod t) p' volume := fun t ht ↦
    (huRaw_mem t ht).ae_eq (huMod_ae_raw t ht).symm
  have huMod_bdd : ∀ t ∈ Set.Icc 0 T, eLpNorm (uMod t) p' volume ≤ ENNReal.ofReal M := fun t ht ↦
    (eLpNorm_congr_ae (huMod_ae_raw t ht)).trans_le (huRaw_bdd t ht)
  have huMod_cont : ∀ q : ℝ≥0∞, 1 ≤ q → q ≤ p' → q ≠ ⊤ →
      ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ∈ Set.Icc 0 T,
        Tendsto (fun t ↦ eLpNorm (uMod t - uMod t₀) q (volume.restrict K))
          (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0) :=
    fun q hq1 hqp' hq_top K hK t₀ ht₀ ↦
      (huRaw_cont q hq1 hqp' hq_top K hK t₀ ht₀).congr'
        (eventually_nhdsWithin_of_forall fun t ht ↦
          eLpNorm_congr_ae (Filter.EventuallyEq.symm
            (ae_restrict_of_ae ((huMod_ae_raw t ht).sub (huMod_ae_raw t₀ ht₀)))))
  have huMod_ae_u : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), uMod t =ᵐ[volume] u t :=
    ((ae_restrict_mem measurableSet_Ioo).and huRaw_ae_u).mono fun t ⟨ht_Ioo, hraw⟩ ↦
      hraw ▸ huMod_ae_raw t (Ioo_subset_Icc_self ht_Ioo)
  have huMod_ae_st :
      Function.uncurry uMod =ᵐ[volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)] Function.uncurry u :=
    ae_eq_spacetime_of_slice_ae huMod_meas hu_meas huMod_ae_u
  have huMod_loc : LocallyIntegrableOn (Function.uncurry uMod)
      (Set.Ioo 0 T ×ˢ Set.univ) volume :=
    (locallyIntegrableOn_congr huMod_ae_st).mpr hu_loc
  have huMod_b_loc : LocallyIntegrableOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ uMod q.1 q.2 • b q.1 q.2)
      (Set.Ioo 0 T ×ˢ Set.univ) volume :=
    (locallyIntegrableOn_congr (huMod_ae_st.mono fun q hq ↦ by
      dsimp only [Function.uncurry] at hq; simp [hq])).mpr hub_loc
  have huMod_weak : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          uMod q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (uMod q.1 q.2 • b q.1 q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (uMod q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (uMod q.1 q.2 • b q.1 q.2))) = 0 :=
    fun φ hφ ↦ by
      have hae_int : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))
          =ᵐ[volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)]
          (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            uMod q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (uMod q.1 q.2 • b q.1 q.2)) :=
        huMod_ae_st.symm.mono fun q hq ↦ by
          dsimp only [Function.uncurry] at hq; simp [hq]
      exact ⟨(hu_weak φ hφ).1.congr hae_int,
        (integral_congr_ae hae_int.symm).trans (hu_weak φ hφ).2⟩
  refine ⟨uMod, huMod_meas, huMod_loc, huMod_b_loc, huMod_weak, huMod_mem, ⟨M, hM0, huMod_bdd⟩,
    huMod_cont, huMod_ae_u, fun hp'_top β hβ_c1 hβ0 ⟨C, hC0, hβ_bounds⟩ t₁ t₂ ht₁ ht₁₂ ht₂ ↦ ?_⟩
  -- 4. Prove Global Integrated Renormalized Balance on `[t₁, t₂] ⊆ [0, T]` when `p' ≠ ⊤`!
  have hp'0 : p' ≠ 0 := (zero_lt_one.trans_le hp'1).ne'
  have hq_pos : 0 < p'.toReal := ENNReal.toReal_pos hp'0 hp'_top
  set divb : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i
  have hdiv_meas : Measurable (Function.uncurry divb) := measurable_spatialDiv hDb_meas
  have hrpow_slice : ∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ |uMod t x| ^ p'.toReal) volume :=
    fun t ht ↦ by simpa [Real.norm_eq_abs] using (huMod_mem t ht).integrable_norm_rpow hp'0 hp'_top
  have hint_β_slice : ∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ β (uMod t x)) volume := fun t ht ↦
    ((hrpow_slice t ht).const_mul C).mono'
      (hβ_c1.continuous.comp_aestronglyMeasurable (huMod_mem t ht).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact (hβ_bounds (uMod t x)).1)
  have ht₁_Icc : t₁ ∈ Set.Icc 0 T := ⟨ht₁, ht₁₂.trans ht₂⟩
  have ht₂_Icc : t₂ ∈ Set.Icc 0 T := ⟨ht₁.trans ht₁₂, ht₂⟩
  -- Global spacetime integrability of `‖divb‖ * |uMod|^{p'}` on `Ioo 0 T × univ`
  have hdiv_rpow_Ioo : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ‖divb q.1 q.2‖ * |uMod q.1 q.2| ^ p'.toReal)
      (Set.Ioo 0 T ×ˢ Set.univ) volume := by
    rw [IntegrableOn, volume_prod_restrict_Ioo_univ]
    have hm : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ‖divb q.1 q.2‖ * |uMod q.1 q.2| ^ p'.toReal) :=
      hdiv_meas.norm.mul
        ((continuous_abs.rpow_const fun _ ↦ Or.inr hq_pos.le).measurable.comp huMod_meas)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm.aemeasurable]
    have h_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ∫⁻ x, ‖‖divb t x‖ * |uMod t x| ^ p'.toReal‖ₑ ≤
          ENNReal.ofReal (M ^ p'.toReal) * eLpNorm (divb t) ⊤ volume := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht_Ioo
      have ht_Icc : t ∈ Set.Icc 0 T := Ioo_subset_Icc_self ht_Ioo
      have hdiv_le : ∀ᵐ x ∂volume, ‖divb t x‖ₑ ≤ eLpNorm (divb t) ⊤ volume := by
        filter_upwards [eNorm_ae_le_eLpNormEssSup (divb t) volume] with x hx
        exact hx.trans
          (eLpNorm_exponent_top (hdiv_meas.comp measurable_prodMk_left).aestronglyMeasurable).ge
      have hurpow_le : ∫⁻ x, ‖uMod t x‖ₑ ^ p'.toReal ≤ ENNReal.ofReal (M ^ p'.toReal) := by
        have hlp := huMod_bdd t ht_Icc
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 hp'_top
          (huMod_mem t ht_Icc).aestronglyMeasurable] at hlp
        calc ∫⁻ x, ‖uMod t x‖ₑ ^ p'.toReal
            = ((∫⁻ x, ‖uMod t x‖ₑ ^ p'.toReal) ^ (1 / p'.toReal)) ^ p'.toReal := by
              rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
          _ ≤ (ENNReal.ofReal M) ^ p'.toReal := ENNReal.rpow_le_rpow hlp hq_pos.le
          _ = ENNReal.ofReal (M ^ p'.toReal) := ENNReal.ofReal_rpow_of_nonneg hM0 hq_pos.le
      have hm_ut : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ ‖uMod t x‖ₑ ^ p'.toReal :=
        (huMod_meas.comp measurable_prodMk_left).eNorm.pow_const _
      calc ∫⁻ x, ‖‖divb t x‖ * |uMod t x| ^ p'.toReal‖ₑ
          ≤ ∫⁻ x, eLpNorm (divb t) ⊤ volume * ‖uMod t x‖ₑ ^ p'.toReal := by
            refine lintegral_mono_ae (hdiv_le.mono fun x hx ↦ ?_)
            rw [eNorm_mul, eNorm_norm]
            refine mul_le_mul' hx ?_
            rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
              ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le,
              Real.eNorm_eq_ofReal_abs]
        _ = (∫⁻ x, ‖uMod t x‖ₑ ^ p'.toReal) * eLpNorm (divb t) ⊤ volume := by
            rw [lintegral_const_mul _ hm_ut, mul_comm]
        _ ≤ ENNReal.ofReal (M ^ p'.toReal) * eLpNorm (divb t) ⊤ volume :=
            mul_le_mul_left hurpow_le _
    calc ∫⁻ t in Set.Ioo 0 T, ∫⁻ x, ‖‖divb t x‖ * |uMod t x| ^ p'.toReal‖ₑ
        ≤ ∫⁻ t in Set.Ioo 0 T,
            ENNReal.ofReal (M ^ p'.toReal) * eLpNorm (divb t) ⊤ volume :=
          lintegral_mono_ae h_ae
      _ = ENNReal.ofReal (M ^ p'.toReal) *
            ∫⁻ t in Set.Ioo 0 T, eLpNorm (divb t) ⊤ volume :=
          lintegral_const_mul _ (measurable_eLpNorm_of_measurable ⊤ hdiv_meas)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdiv_lp
  have hIoo_sub : Set.Ioo t₁ t₂ ⊆ Set.Ioo 0 T :=
    fun s hs ↦ ⟨lt_of_le_of_lt ht₁ hs.1, lt_of_lt_of_le hs.2 ht₂⟩
  have hIoo_Ioc_prod :
      (Set.Ioo t₁ t₂ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))))
        =ᵐ[volume] (Set.Ioc t₁ t₂ ×ˢ Set.univ) := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Ioc EventuallyEqSet.rfl
  have hdiv_rpow_Ioc : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ‖divb q.1 q.2‖ * |uMod q.1 q.2| ^ p'.toReal)
      (Set.Ioc t₁ t₂ ×ˢ Set.univ) volume :=
    (hdiv_rpow_Ioo.mono_set (Set.prod_mono hIoo_sub Subset.rfl)).congr_set_ae hIoo_Ioc_prod.symm
  have hdiv_def_Ioc : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      divb q.1 q.2 * (uMod q.1 q.2 * deriv β (uMod q.1 q.2) - β (uMod q.1 q.2)))
      (Set.Ioc t₁ t₂ ×ˢ Set.univ) volume := by
    have hdef_cont : Continuous (fun s ↦ s * deriv β s - β s) :=
      (continuous_id.mul (hβ_c1.continuous_deriv le_rfl)).sub hβ_c1.continuous
    refine (hdiv_rpow_Ioc.const_mul (2 * C)).mono'
      (hdiv_meas.mul (hdef_cont.measurable.comp huMod_meas)).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs (uMod q.1 q.2 * _ - _)]
    have hd : |uMod q.1 q.2 * deriv β (uMod q.1 q.2) - β (uMod q.1 q.2)| ≤
        2 * C * |uMod q.1 q.2| ^ p'.toReal :=
      (abs_sub _ _).trans ((add_le_add (hβ_bounds _).2 (hβ_bounds _).1).trans_eq (by ring))
    calc ‖divb q.1 q.2‖ * |uMod q.1 q.2 * deriv β (uMod q.1 q.2) - β (uMod q.1 q.2)|
        ≤ ‖divb q.1 q.2‖ * (2 * C * |uMod q.1 q.2| ^ p'.toReal) :=
          mul_le_mul_of_nonneg_left hd (norm_nonneg _)
      _ = 2 * C * (‖divb q.1 q.2‖ * |uMod q.1 q.2| ^ p'.toReal) := by ring
  refine ⟨hint_β_slice t₁ ht₁_Icc, hint_β_slice t₂ ht₂_Icc, hdiv_def_Ioc, ?_⟩
  -- Truncate `β` via `βk k s := β (arctanTrunc (k + 1) s)`:
  -- Step A: For each `k : ℕ`, prove the global balance on `[t₁, t₂]` for `βk k` by passing `R → ∞`
  -- in `ζR R := timeModLogCutoff (R + 1)`!
  have huMod_bdd_ae : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (uMod t) p' volume ≤ ENNReal.ofReal M₁ :=
    ⟨M, hM0, (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
      huMod_bdd t (Ioo_subset_Icc_self ht)⟩
  have huMod_loc_slice : ∀ t ∈ Set.Icc 0 T, LocallyIntegrable (uMod t) volume :=
    fun t ht ↦ (huMod_mem t ht).locallyIntegrable hp'1
  let βk : ℕ → ℝ → ℝ := fun k s ↦ β (arctanTrunc ((k : ℝ) + 1) s)
  let ζR : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun R ↦ timeModLogCutoff ((R : ℝ) + 1)
  obtain ⟨Ccut, hCcut0, hCcut⟩ := exists_timeModLogCutoff_fderiv_const (d := d)
  obtain ⟨b₁, b₂, hb₁_meas, hb₂_meas, hb₁_int, hb₂_lp, hb_decomp⟩ := hgrowth hp'_top
  have hk_balance : ∀ k : ℕ,
      (∫ x, βk k (uMod t₂ x)) - (∫ x, βk k (uMod t₁ x)) =
        -∫ q in Set.Ioc t₁ t₂ ×ˢ Set.univ,
          divb q.1 q.2 * (uMod q.1 q.2 * deriv (βk k) (uMod q.1 q.2) - βk k (uMod q.1 q.2)) :=
    fun k ↦ by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      obtain ⟨hcd_k, _, ⟨B₀, B₁, hB₀, hB₁, hb0_k, hb1_k⟩, hval_k, _, hdef_k⟩ :=
        properties_comp_arctanTrunc hβ_c1 hβ0 hC0 hq_pos
          (fun s ↦ (hβ_bounds s).1) (fun s ↦ (hβ_bounds s).2) hk_pos
      have hrenorm_k : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
          IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
          ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
            (βk k (uMod q.1 q.2) * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (βk k (uMod q.1 q.2) • b q.1 q.2) -
              divb q.1 q.2 * (uMod q.1 q.2 * deriv (βk k) (uMod q.1 q.2) - βk k (uMod q.1 q.2)) *
                φ q) = 0 :=
        fun φ hφ ↦ (satisfies_renorm_continuity_of_weak hT hpp' hb_meas hDb_meas hb_loc hDb_loc
          hb_lp hDb_lp hb_weak hdiv_lp huMod_meas huMod_bdd_ae huMod_weak hcd_k
          (fun _ ↦ ⟨B₁, hB₁, hb1_k⟩) φ hφ).2
      -- For every `R : ℕ`, `t ↦ ∫ βk k (uMod t x) * ζR R x` IS continuous on `[0, T]`, so it
      -- coincides EVERYWHERE on `[0, T]` with its continuous trace `F_R`!
      have hR_eq : ∀ R : ℕ,
          (∫ x, βk k (uMod t₂ x) * ζR R x) - (∫ x, βk k (uMod t₁ x) * ζR R x) =
            (∫ q in Set.Ioc t₁ t₂ ×ˢ Set.univ,
              fderiv ℝ (ζR R) q.2 (βk k (uMod q.1 q.2) • b q.1 q.2)) -
            ∫ q in Set.Ioc t₁ t₂ ×ˢ Set.univ,
              divb q.1 q.2 *
                (uMod q.1 q.2 * deriv (βk k) (uMod q.1 q.2) - βk k (uMod q.1 q.2)) *
                ζR R q.2 := fun R ↦ by
        have hR_pos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
        have hζR_cd : ContDiff ℝ ∞ (ζR R) := contDiff_timeModLogCutoff _
        have hζR_cs : HasCompactSupport (ζR R) := hasCompactSupport_timeModLogCutoff hR_pos
        have hsp := exists_continuousOn_spatial_pairing_of_renorm hT hpp' hb_meas hDb_meas
          hb_lp hdiv_lp huMod_meas huMod_bdd_ae hcd_k (fun _ ↦ ⟨B₁, hB₁, hb1_k⟩) hrenorm_k
          (ζR R) hζR_cd hζR_cs
        obtain ⟨_, _, F_R, hFR_cont, hFR_ae, hFR_diff⟩ := hsp
        have hactual_cont : ContinuousOn (fun t ↦ ∫ x, βk k (uMod t x) * ζR R x) (Set.Icc 0 T) :=
          continuousOn_integral_lipschitz_mul_compact huMod_loc_slice
            (huMod_cont 1 le_rfl hp'1 ENNReal.one_ne_top) hcd_k hB₁ hb1_k hζR_cd hζR_cs
        have heq_t : ∀ t ∈ Set.Icc 0 T, (∫ x, βk k (uMod t x) * ζR R x) = F_R t :=
          eq_on_Icc_of_ae_Ioo_of_continuousOn hT hactual_cont hFR_cont hFR_ae
        rw [heq_t t₂ ht₂_Icc, heq_t t₁ ht₁_Icc, hFR_diff t₁ t₂ ht₁ ht₁₂ ht₂]
        -- Rewrite the iterated integral on `Set.Ioc t₁ t₂` as difference of two spacetime integrals
        set KR : Set (EuclideanSpace ℝ (Fin d)) := tsupport (ζR R)
        have hKR : IsCompact KR := hζR_cs.isCompact
        obtain ⟨CDζ_raw, hCDζ_raw⟩ := (hζR_cs.fderiv ℝ).exists_bound_of_continuous
          (hζR_cd.continuous_fderiv (by simp))
        have h1_Ioo : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            fderiv ℝ (ζR R) q.2 (βk k (uMod q.1 q.2) • b q.1 q.2))
            (Set.Ioo 0 T ×ˢ Set.univ) volume := by
          have h1_KR : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
              fderiv ℝ (ζR R) q.2 (βk k (uMod q.1 q.2) • b q.1 q.2))
              (Set.Ioo 0 T ×ˢ KR) volume := by
            have hβb := integrableOn_comp_renorm_mul_b hpp' hb_meas hb_lp huMod_meas huMod_bdd_ae
              hcd_k (fun _ ↦ ⟨B₁, hB₁, hb1_k⟩) hKR
            have hm : AEStronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
                fderiv ℝ (ζR R) q.2 (βk k (uMod q.1 q.2) • b q.1 q.2))
                (volume.restrict (Set.Ioo 0 T ×ˢ KR)) :=
              ((continuous_fst : Continuous (fun p :
                  (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.1)).clm_apply
                (continuous_snd : Continuous (fun p :
                  (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.2))
                ).comp_aestronglyMeasurable
                (((hζR_cd.continuous_fderiv (by simp)).comp continuous_snd
                  ).aestronglyMeasurable.prodMk hβb.aestronglyMeasurable)
            exact (hβb.norm.const_mul (max CDζ_raw 0)).mono' hm (ae_of_all _ fun q ↦
              (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right ((hCDζ_raw q.2).trans (le_max_left _ _))
                  (norm_nonneg _)))
          exact integrableOn_univ_of_compact_support hKR (fun q hq hqK ↦ by
            have hn : q.2 ∉ tsupport (ζR R) := fun h ↦ hqK ⟨hq.1, h⟩
            have hev : ζR R =ᶠ[𝓝 q.2] 0 :=
              Filter.eventually_of_mem ((isClosed_tsupport (ζR R)).isOpen_compl.mem_nhds hn)
                fun y hy ↦ eq_zero_of_notMem_tsupport hy
            have hD0 : fderiv ℝ (ζR R) q.2 = 0 := by simpa using hev.fderiv_eq
            simp [hD0]) h1_KR
        have h1_Ioc : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            fderiv ℝ (ζR R) q.2 (βk k (uMod q.1 q.2) • b q.1 q.2))
            (Set.Ioc t₁ t₂ ×ˢ Set.univ) volume :=
          (h1_Ioo.mono_set (Set.prod_mono hIoo_sub Subset.rfl)).congr_set_ae hIoo_Ioc_prod.symm
        have h2_Ioc : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            divb q.1 q.2 * (uMod q.1 q.2 * deriv (βk k) (uMod q.1 q.2) - βk k (uMod q.1 q.2)) *
              ζR R q.2)
            (Set.Ioc t₁ t₂ ×ˢ Set.univ) volume := by
          have hdef_cont : Continuous (fun s ↦ s * deriv (βk k) s - βk k s) :=
            (continuous_id.mul (hcd_k.continuous_deriv le_rfl)).sub hcd_k.continuous
          refine (hdiv_rpow_Ioc.const_mul (2 * C)).mono'
            ((hdiv_meas.mul (hdef_cont.measurable.comp huMod_meas)).mul
              (hζR_cd.continuous.measurable.comp measurable_snd)).aestronglyMeasurable
            (ae_of_all _ fun q ↦ ?_)
          rw [norm_mul, norm_mul, Real.norm_eq_abs (uMod q.1 q.2 * _ - _),
            Real.norm_of_nonneg (timeModLogCutoff_nonneg _ _)]
          calc ‖divb q.1 q.2‖ *
                  |uMod q.1 q.2 * deriv (βk k) (uMod q.1 q.2) - βk k (uMod q.1 q.2)| * ζR R q.2
              ≤ ‖divb q.1 q.2‖ * (2 * C * |uMod q.1 q.2| ^ p'.toReal) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hdef_k _) (norm_nonneg _))
                  (timeModLogCutoff_le_one _ _) (timeModLogCutoff_nonneg _ _)
                  (mul_nonneg (norm_nonneg _) (by positivity))
            _ = 2 * C * (‖divb q.1 q.2‖ * |uMod q.1 q.2| ^ p'.toReal) := by ring
        have hvol_eq : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict
            (Set.Ioc t₁ t₂ ×ˢ Set.univ) = (volume.restrict (Set.Ioc t₁ t₂)).prod volume := by
          rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
        have h1_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            fderiv ℝ (ζR R) q.2 (βk k (uMod q.1 q.2) • b q.1 q.2))
            ((volume.restrict (Set.Ioc t₁ t₂)).prod volume) :=
          hvol_eq ▸ h1_Ioc
        have h2_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            divb q.1 q.2 * (uMod q.1 q.2 * deriv (βk k) (uMod q.1 q.2) - βk k (uMod q.1 q.2)) *
              ζR R q.2)
            ((volume.restrict (Set.Ioc t₁ t₂)).prod volume) :=
          hvol_eq ▸ h2_Ioc
        have hdiff_eq : (∫ q in Set.Ioc t₁ t₂ ×ˢ Set.univ,
              fderiv ℝ (ζR R) q.2 (βk k (uMod q.1 q.2) • b q.1 q.2)) -
            (∫ q in Set.Ioc t₁ t₂ ×ˢ Set.univ,
              divb q.1 q.2 *
                (uMod q.1 q.2 * deriv (βk k) (uMod q.1 q.2) - βk k (uMod q.1 q.2)) *
                ζR R q.2) =
            ∫ s in Set.Ioc t₁ t₂, ∫ x,
              (fderiv ℝ (ζR R) x (βk k (uMod s x) • b s x) -
                divb s x * (uMod s x * deriv (βk k) (uMod s x) - βk k (uMod s x)) * ζR R x) := by
          rw [← integral_sub h1_Ioc h2_Ioc, hvol_eq]
          exact integral_prod _ (h1_prod.sub h2_prod)
        exact hdiff_eq.symm
      -- Now send `R → ∞` in `hR_eq`!
      have hζR_pt_lim : ∀ x : EuclideanSpace ℝ (Fin d),
          Tendsto (fun R : ℕ ↦ ζR R x) atTop (𝓝 1) := fun x ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈Real.log (2 + ‖x‖ ^ 2)⌉₊] with R hR
        have hR_pos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
        refine (timeModLogCutoff_eq_one_of_le hR_pos ?_).symm
        rw [div_le_one hR_pos]
        exact (Nat.le_ceil _).trans ((Nat.cast_le.mpr hR).trans (by linarith))
      have hslice_R_lim : ∀ t ∈ Set.Icc 0 T,
          Tendsto (fun R : ℕ ↦ ∫ x, βk k (uMod t x) * ζR R x) atTop
            (𝓝 (∫ x, βk k (uMod t x))) := fun t ht ↦ by
        have hi_βk : Integrable (fun x ↦ βk k (uMod t x)) volume :=
          ((hrpow_slice t ht).const_mul C).mono'
            (hcd_k.continuous.comp_aestronglyMeasurable (huMod_mem t ht).aestronglyMeasurable)
            (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hval_k _)
        refine tendsto_integral_of_dominated_convergence
          (F := fun R x ↦ βk k (uMod t x) * ζR R x) (f := fun x ↦ βk k (uMod t x))
          (fun x ↦ ‖βk k (uMod t x)‖)
          (fun R ↦ hi_βk.aestronglyMeasurable.mul
            (contDiff_timeModLogCutoff _).continuous.aestronglyMeasurable)
          hi_βk.norm
          (fun R ↦ ae_of_all _ fun x ↦ by
            rw [norm_mul, Real.norm_of_nonneg (timeModLogCutoff_nonneg _ _)]
            exact mul_le_of_le_one_right (norm_nonneg _) (timeModLogCutoff_le_one _ _))
          (ae_of_all _ fun x ↦ by
            simpa only [mul_one] using (hζR_pt_lim x).const_mul (βk k (uMod t x)))
      -- Flux error `→ 0` as `R → ∞` via `hgrowth`!
      have hflux_R_lim : Tendsto (fun R : ℕ ↦
          ∫ q in Set.Ioc t₁ t₂ ×ˢ Set.univ,
            fderiv ℝ (ζR R) q.2 (βk k (uMod q.1 q.2) • b q.1 q.2)) atTop (𝓝 0) := by
        -- Build global majorant `W q := |βk k (uMod q.1 q.2)| * (‖b q.1 q.2‖ / (1 + ‖q.2‖))`
        set W : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
          fun q ↦ |βk k (uMod q.1 q.2)| * (‖b q.1 q.2‖ / (1 + ‖q.2‖))
        have hβk_b₂ : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            |βk k (uMod q.1 q.2)| * ‖b₂ q.1 q.2‖)
            (Set.Ioo 0 T ×ˢ Set.univ) volume := by
          rw [IntegrableOn, volume_prod_restrict_Ioo_univ]
          have hm : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
              |βk k (uMod q.1 q.2)| * ‖b₂ q.1 q.2‖) :=
            (continuous_abs.measurable.comp (hcd_k.continuous.measurable.comp huMod_meas)).mul
              hb₂_meas.norm
          refine ⟨hm.aestronglyMeasurable, ?_⟩
          rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm.aemeasurable]
          have h_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
              ∫⁻ x, ‖|βk k (uMod t x)| * ‖b₂ t x‖‖ₑ ≤
                ENNReal.ofReal (C * M ^ p'.toReal) * eLpNorm (b₂ t) ⊤ volume := by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht_Ioo
            have ht_Icc : t ∈ Set.Icc 0 T := Ioo_subset_Icc_self ht_Ioo
            have hb2_le : ∀ᵐ x ∂volume, ‖b₂ t x‖ₑ ≤ eLpNorm (b₂ t) ⊤ volume := by
              filter_upwards [eNorm_ae_le_eLpNormEssSup (b₂ t) volume] with x hx
              exact hx.trans (eLpNorm_exponent_top
                (hb₂_meas.comp measurable_prodMk_left).aestronglyMeasurable).ge
            have hurpow_le : ∫⁻ x, ‖uMod t x‖ₑ ^ p'.toReal ≤ ENNReal.ofReal (M ^ p'.toReal) := by
              have hlp := huMod_bdd t ht_Icc
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 hp'_top
                (huMod_mem t ht_Icc).aestronglyMeasurable] at hlp
              calc ∫⁻ x, ‖uMod t x‖ₑ ^ p'.toReal
                  = ((∫⁻ x, ‖uMod t x‖ₑ ^ p'.toReal) ^ (1 / p'.toReal)) ^ p'.toReal := by
                    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
                _ ≤ (ENNReal.ofReal M) ^ p'.toReal := ENNReal.rpow_le_rpow hlp hq_pos.le
                _ = ENNReal.ofReal (M ^ p'.toReal) := ENNReal.ofReal_rpow_of_nonneg hM0 hq_pos.le
            have hm_ut : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ ‖uMod t x‖ₑ ^ p'.toReal :=
              (huMod_meas.comp measurable_prodMk_left).eNorm.pow_const _
            calc ∫⁻ x, ‖|βk k (uMod t x)| * ‖b₂ t x‖‖ₑ
                ≤ ∫⁻ x, (ENNReal.ofReal C * ‖uMod t x‖ₑ ^ p'.toReal) *
                    eLpNorm (b₂ t) ⊤ volume := by
                  refine lintegral_mono_ae (hb2_le.mono fun x hx ↦ ?_)
                  rw [eNorm_mul, Real.eNorm_eq_ofReal (abs_nonneg _), eNorm_norm]
                  refine mul_le_mul' ?_ hx
                  rw [Real.eNorm_eq_ofReal_abs,
                    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le,
                    ← ENNReal.ofReal_mul hC0]
                  exact ENNReal.ofReal_le_ofReal (hval_k _)
              _ = (ENNReal.ofReal C * ∫⁻ x, ‖uMod t x‖ₑ ^ p'.toReal) *
                    eLpNorm (b₂ t) ⊤ volume := by
                  have hm_cut : Measurable fun x ↦ ENNReal.ofReal C * ‖uMod t x‖ₑ ^ p'.toReal :=
                    hm_ut.const_mul _
                  have hcomm : (fun x ↦
                      (ENNReal.ofReal C * ‖uMod t x‖ₑ ^ p'.toReal) * eLpNorm (b₂ t) ⊤ volume) =
                      fun x ↦ eLpNorm (b₂ t) ⊤ volume *
                        (ENNReal.ofReal C * ‖uMod t x‖ₑ ^ p'.toReal) :=
                    funext fun _ ↦ mul_comm _ _
                  rw [hcomm, lintegral_const_mul _ hm_cut,
                    lintegral_const_mul _ hm_ut, mul_comm]
              _ ≤ (ENNReal.ofReal C * ENNReal.ofReal (M ^ p'.toReal)) *
                    eLpNorm (b₂ t) ⊤ volume :=
                  mul_le_mul_left (mul_le_mul_right hurpow_le _) _
              _ = ENNReal.ofReal (C * M ^ p'.toReal) * eLpNorm (b₂ t) ⊤ volume := by
                  rw [← ENNReal.ofReal_mul hC0]
          calc ∫⁻ t in Set.Ioo 0 T, ∫⁻ x, ‖|βk k (uMod t x)| * ‖b₂ t x‖‖ₑ
              ≤ ∫⁻ t in Set.Ioo 0 T,
                  ENNReal.ofReal (C * M ^ p'.toReal) * eLpNorm (b₂ t) ⊤ volume :=
                lintegral_mono_ae h_ae
            _ = ENNReal.ofReal (C * M ^ p'.toReal) *
                  ∫⁻ t in Set.Ioo 0 T, eLpNorm (b₂ t) ⊤ volume :=
                lintegral_const_mul _ (measurable_eLpNorm_of_measurable ⊤ hb₂_meas)
            _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb₂_lp
        have hW_Ioo : IntegrableOn W (Set.Ioo 0 T ×ˢ Set.univ) volume := by
          have hmW : Measurable W :=
            (continuous_abs.measurable.comp (hcd_k.continuous.measurable.comp huMod_meas)).mul
              (hb_meas.norm.div (measurable_const.add continuous_snd.norm.measurable))
          refine ((hb₁_int.norm.const_mul B₀).add hβk_b₂).mono' hmW.aestronglyMeasurable
            (hb_decomp.mono fun q hq ↦ ?_)
          have hnn : 0 ≤ W q :=
            mul_nonneg (abs_nonneg _) (div_nonneg (norm_nonneg _) (by positivity))
          rw [Real.norm_of_nonneg hnn]
          dsimp only [W]
          rw [hq]
          calc |βk k (uMod q.1 q.2)| * (b₁ q.1 q.2 + b₂ q.1 q.2)
              ≤ |βk k (uMod q.1 q.2)| * (‖b₁ q.1 q.2‖ + ‖b₂ q.1 q.2‖) :=
                mul_le_mul_of_nonneg_left
                  (add_le_add (le_abs_self _) (le_abs_self _)) (abs_nonneg _)
            _ = |βk k (uMod q.1 q.2)| * ‖b₁ q.1 q.2‖ + |βk k (uMod q.1 q.2)| * ‖b₂ q.1 q.2‖ :=
                mul_add _ _ _
            _ ≤ B₀ * ‖b₁ q.1 q.2‖ + |βk k (uMod q.1 q.2)| * ‖b₂ q.1 q.2‖ :=
                add_le_add_left (mul_le_mul_of_nonneg_right (hb0_k _) (norm_nonneg _)) _
        have hW_Ioc : IntegrableOn W (Set.Ioc t₁ t₂ ×ˢ Set.univ) volume :=
          (hW_Ioo.mono_set (Set.prod_mono hIoo_sub Subset.rfl)).congr_set_ae hIoo_Ioc_prod.symm
        have hmaj_lim : Tendsto (fun R : ℕ ↦
            (Ccut * ∫ q in Set.Ioc t₁ t₂ ×ˢ Set.univ, W q) / ((R : ℝ) + 1))
            atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        refine squeeze_zero_norm (fun R ↦ ?_) hmaj_lim
        have hR_pos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
        have hpt : ∀ q : ℝ × EuclideanSpace ℝ (Fin d),
            ‖fderiv ℝ (ζR R) q.2 (βk k (uMod q.1 q.2) • b q.1 q.2)‖ ≤
              (Ccut / ((R : ℝ) + 1)) * W q := fun q ↦ by
          have h1 : ‖fderiv ℝ (ζR R) q.2 (βk k (uMod q.1 q.2) • b q.1 q.2)‖ ≤
              ‖fderiv ℝ (ζR R) q.2‖ * (|βk k (uMod q.1 q.2)| * ‖b q.1 q.2‖) := by
            refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
            rw [norm_smul, Real.norm_eq_abs]
          have h2 : ‖fderiv ℝ (ζR R) q.2‖ * (1 + ‖q.2‖) ≤ Ccut / ((R : ℝ) + 1) := by
            rw [mul_comm]; exact hCcut hR_pos q.2
          have hpos_x : 0 < 1 + ‖q.2‖ := by positivity
          have h3 : ‖fderiv ℝ (ζR R) q.2‖ * ‖b q.1 q.2‖ ≤
              (Ccut / ((R : ℝ) + 1)) * (‖b q.1 q.2‖ / (1 + ‖q.2‖)) := by
            calc ‖fderiv ℝ (ζR R) q.2‖ * ‖b q.1 q.2‖
                = (‖fderiv ℝ (ζR R) q.2‖ * (1 + ‖q.2‖)) * (‖b q.1 q.2‖ / (1 + ‖q.2‖)) := by
                  field_simp [hpos_x.ne']
              _ ≤ (Ccut / ((R : ℝ) + 1)) * (‖b q.1 q.2‖ / (1 + ‖q.2‖)) :=
                  mul_le_mul_of_nonneg_right h2 (div_nonneg (norm_nonneg _) hpos_x.le)
          calc ‖fderiv ℝ (ζR R) q.2 (βk k (uMod q.1 q.2) • b q.1 q.2)‖
              ≤ |βk k (uMod q.1 q.2)| * (‖fderiv ℝ (ζR R) q.2‖ * ‖b q.1 q.2‖) := by linarith [h1]
            _ ≤ |βk k (uMod q.1 q.2)| *
                  ((Ccut / ((R : ℝ) + 1)) * (‖b q.1 q.2‖ / (1 + ‖q.2‖))) :=
                mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
            _ = (Ccut / ((R : ℝ) + 1)) * W q := by dsimp only [W]; ring
        have hi_flux : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            fderiv ℝ (ζR R) q.2 (βk k (uMod q.1 q.2) • b q.1 q.2))
            (Set.Ioc t₁ t₂ ×ˢ Set.univ) volume := by
          have hm_flux : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
              fderiv ℝ (ζR R) q.2 (βk k (uMod q.1 q.2) • b q.1 q.2)) :=
            ((continuous_fst : Continuous (fun p :
                (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.1)).clm_apply
              (continuous_snd : Continuous (fun p :
                (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.2))
              ).measurable.comp
              ((((contDiff_timeModLogCutoff _).continuous_fderiv
                (by simp)).measurable.comp measurable_snd).prodMk
                ((hcd_k.continuous.measurable.comp huMod_meas).smul hb_meas))
          exact (hW_Ioc.const_mul (Ccut / ((R : ℝ) + 1))).mono' hm_flux.aestronglyMeasurable
            (ae_of_all _ hpt)
        calc ‖∫ q in Set.Ioc t₁ t₂ ×ˢ Set.univ,
                fderiv ℝ (ζR R) q.2 (βk k (uMod q.1 q.2) • b q.1 q.2)‖
            ≤ ∫ q in Set.Ioc t₁ t₂ ×ˢ Set.univ,
                ‖fderiv ℝ (ζR R) q.2 (βk k (uMod q.1 q.2) • b q.1 q.2)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ q in Set.Ioc t₁ t₂ ×ˢ Set.univ, (Ccut / ((R : ℝ) + 1)) * W q :=
              integral_mono hi_flux.norm (hW_Ioc.const_mul _) hpt
          _ = (Ccut * ∫ q in Set.Ioc t₁ t₂ ×ˢ Set.univ, W q) / ((R : ℝ) + 1) := by
              rw [integral_const_mul]; ring
      -- Divergence defect term `→ ∫_{Ioc t₁ t₂ × univ} divb * defect(βk k, uMod)` as `R → ∞`!
      have hdiv_R_lim : Tendsto (fun R : ℕ ↦
          ∫ q in Set.Ioc t₁ t₂ ×ˢ Set.univ,
            divb q.1 q.2 *
              (uMod q.1 q.2 * deriv (βk k) (uMod q.1 q.2) - βk k (uMod q.1 q.2)) * ζR R q.2)
          atTop (𝓝 (∫ q in Set.Ioc t₁ t₂ ×ˢ Set.univ,
            divb q.1 q.2 *
              (uMod q.1 q.2 * deriv (βk k) (uMod q.1 q.2) - βk k (uMod q.1 q.2)))) := by
        have hdef_cont : Continuous (fun s ↦ s * deriv (βk k) s - βk k s) :=
          (continuous_id.mul (hcd_k.continuous_deriv le_rfl)).sub hcd_k.continuous
        refine tendsto_integral_of_dominated_convergence _
          (fun R ↦ ((hdiv_meas.mul (hdef_cont.measurable.comp huMod_meas)).mul
            ((contDiff_timeModLogCutoff _).continuous.measurable.comp measurable_snd)
            ).aestronglyMeasurable)
          (hdiv_rpow_Ioc.const_mul (2 * C))
          (fun R ↦ ae_of_all _ fun q ↦ by
            rw [norm_mul, norm_mul, Real.norm_eq_abs (uMod q.1 q.2 * _ - _),
              Real.norm_of_nonneg (timeModLogCutoff_nonneg _ _)]
            calc ‖divb q.1 q.2‖ *
                    |uMod q.1 q.2 * deriv (βk k) (uMod q.1 q.2) - βk k (uMod q.1 q.2)| * ζR R q.2
                ≤ ‖divb q.1 q.2‖ * (2 * C * |uMod q.1 q.2| ^ p'.toReal) * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (hdef_k _) (norm_nonneg _))
                    (timeModLogCutoff_le_one _ _) (timeModLogCutoff_nonneg _ _)
                    (mul_nonneg (norm_nonneg _) (by positivity))
              _ = 2 * C * (‖divb q.1 q.2‖ * |uMod q.1 q.2| ^ p'.toReal) := by ring)
          (ae_of_all _ fun q ↦ by
            simpa only [mul_one] using (hζR_pt_lim q.2).const_mul _)
      have hlhs_R := (hslice_R_lim t₂ ht₂_Icc).sub (hslice_R_lim t₁ ht₁_Icc)
      have hrhs_R := hflux_R_lim.sub hdiv_R_lim
      rw [zero_sub] at hrhs_R
      exact tendsto_nhds_unique hlhs_R (hrhs_R.congr fun R ↦ (hR_eq R).symm)
  -- Step B: Pass `k → ∞` in `hk_balance k` by dominated convergence!
  have htau_lim : ∀ s : ℝ, Tendsto (fun k : ℕ ↦ arctanTrunc ((k : ℝ) + 1) s) atTop (𝓝 s) :=
    fun s ↦ (tendsto_arctanTrunc_atTop s).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hβk_lim : ∀ s : ℝ, Tendsto (fun k : ℕ ↦ βk k s) atTop (𝓝 (β s)) :=
    fun s ↦ (hβ_c1.continuous.tendsto s).comp (htau_lim s)
  have hdef_k_lim : ∀ s : ℝ,
      Tendsto (fun k : ℕ ↦ s * deriv (βk k) s - βk k s) atTop
        (𝓝 (s * deriv β s - β s)) := fun s ↦ by
    have hder_lim : Tendsto (fun k : ℕ ↦ deriv (βk k) s) atTop (𝓝 (deriv β s)) := by
      have h1 : Tendsto (fun k : ℕ ↦ deriv β (arctanTrunc ((k : ℝ) + 1) s) *
          deriv (arctanTrunc ((k : ℝ) + 1)) s) atTop (𝓝 (deriv β s * 1)) :=
        (((hβ_c1.continuous_deriv le_rfl).tendsto s).comp (htau_lim s)).mul
          ((tendsto_deriv_arctanTrunc_atTop s).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [mul_one] at h1
      refine h1.congr fun k ↦ ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hd1 := (hβ_c1.differentiable one_ne_zero (arctanTrunc ((k : ℝ) + 1) s)).hasDerivAt
      have hd2 := hasDerivAt_arctanTrunc hk_pos s
      exact (hd2.deriv ▸ (hd1.comp s hd2).deriv).symm
    exact (hder_lim.const_mul s).sub (hβk_lim s)
  have hslice_k_lim : ∀ t ∈ Set.Icc 0 T,
      Tendsto (fun k : ℕ ↦ ∫ x, βk k (uMod t x)) atTop (𝓝 (∫ x, β (uMod t x))) := fun t ht ↦ by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ C * |uMod t x| ^ p'.toReal)
      (fun k ↦ by
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hcd_k := (properties_comp_arctanTrunc hβ_c1 hβ0 hC0 hq_pos
          (fun s ↦ (hβ_bounds s).1) (fun s ↦ (hβ_bounds s).2) hk_pos).1
        exact hcd_k.continuous.comp_aestronglyMeasurable (huMod_mem t ht).aestronglyMeasurable)
      ((hrpow_slice t ht).const_mul C)
      (fun k ↦ ae_of_all _ fun x ↦ by
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hval_k := (properties_comp_arctanTrunc hβ_c1 hβ0 hC0 hq_pos
          (fun s ↦ (hβ_bounds s).1) (fun s ↦ (hβ_bounds s).2) hk_pos).2.2.2.1
        rw [Real.norm_eq_abs]; exact hval_k _)
      (ae_of_all _ fun x ↦ hβk_lim (uMod t x))
  have hrhs_k_lim : Tendsto (fun k : ℕ ↦
      -∫ q in Set.Ioc t₁ t₂ ×ˢ Set.univ,
        divb q.1 q.2 * (uMod q.1 q.2 * deriv (βk k) (uMod q.1 q.2) - βk k (uMod q.1 q.2)))
      atTop (𝓝 (-∫ q in Set.Ioc t₁ t₂ ×ˢ Set.univ,
        divb q.1 q.2 * (uMod q.1 q.2 * deriv β (uMod q.1 q.2) - β (uMod q.1 q.2)))) := by
    refine (tendsto_integral_of_dominated_convergence _
      (fun k ↦ by
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hcd_k := (properties_comp_arctanTrunc hβ_c1 hβ0 hC0 hq_pos
          (fun s ↦ (hβ_bounds s).1) (fun s ↦ (hβ_bounds s).2) hk_pos).1
        have hdef_cont : Continuous (fun s ↦ s * deriv (βk k) s - βk k s) :=
          (continuous_id.mul (hcd_k.continuous_deriv le_rfl)).sub hcd_k.continuous
        exact (hdiv_meas.mul (hdef_cont.measurable.comp huMod_meas)).aestronglyMeasurable)
      (hdiv_rpow_Ioc.const_mul (2 * C))
      (fun k ↦ ae_of_all _ fun q ↦ by
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hdef_k := (properties_comp_arctanTrunc hβ_c1 hβ0 hC0 hq_pos
          (fun s ↦ (hβ_bounds s).1) (fun s ↦ (hβ_bounds s).2) hk_pos).2.2.2.2.2
        rw [norm_mul, Real.norm_eq_abs (uMod q.1 q.2 * _ - _)]
        calc ‖divb q.1 q.2‖ *
                |uMod q.1 q.2 * deriv (βk k) (uMod q.1 q.2) - βk k (uMod q.1 q.2)|
            ≤ ‖divb q.1 q.2‖ * (2 * C * |uMod q.1 q.2| ^ p'.toReal) :=
              mul_le_mul_of_nonneg_left (hdef_k _) (norm_nonneg _)
          _ = 2 * C * (‖divb q.1 q.2‖ * |uMod q.1 q.2| ^ p'.toReal) := by ring)
      (ae_of_all _ fun q ↦ (hdef_k_lim (uMod q.1 q.2)).const_mul (divb q.1 q.2))).neg
  exact tendsto_nhds_unique
    (((hslice_k_lim t₂ ht₂_Icc).sub (hslice_k_lim t₁ ht₁_Icc)).congr hk_balance) hrhs_k_lim

end TimeModificationAndBalance

/-! ### Section 3: Cauchy Initial-Trace Preservation and Combined Cauchy Modification -/

section CauchyInitialTrace

/-- **Cauchy initial-trace preservation**: whenever $u_{\mathrm{mod}}$ is a locally time-continuous
weak solution on $[0, T]$ agreeing slice-a.e. on $(0, T)$ with a weak Cauchy solution $(w, w_0)$ on
$(-\infty, T) \times \mathbb{R}^d$, $u_{\mathrm{mod}}(0) = w_0$ a.e. on $\mathbb{R}^d$! -/
theorem locContWeakSolution_zero_ae_eq_of_cauchy_weak {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb_meas : Measurable (Function.uncurry b))
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    {w₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hw₀ : MemLp w₀ p' volume)
    {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hw_meas : Measurable (Function.uncurry w))
    (hw_cauchy : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Iio T ×ˢ Set.univ) φ →
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        w q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (w q.1 q.2 • b q.1 q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      Integrable (fun x ↦ w₀ x * φ (0, x)) volume ∧
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        (w q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (w q.1 q.2 • b q.1 q.2))) +
        ∫ x, w₀ x * φ (0, x) = 0)
    {uMod : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (huMod_meas : Measurable (Function.uncurry uMod))
    (huMod_mem : ∀ t ∈ Set.Icc 0 T, MemLp (uMod t) p' volume)
    (huMod_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, eLpNorm (uMod t) p' volume ≤ ENNReal.ofReal M)
    (huMod_weak : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          uMod q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (uMod q.1 q.2 • b q.1 q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (uMod q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (uMod q.1 q.2 • b q.1 q.2))) = 0)
    (huMod_cont1 : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ∈ Set.Icc 0 T,
      Tendsto (fun t ↦ eLpNorm (uMod t - uMod t₀) 1 (volume.restrict K))
        (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0))
    (hae_w : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), uMod t =ᵐ[volume] w t) :
    uMod 0 =ᵐ[volume] w₀ := by
  have hp'1 : 1 ≤ p' := hpp'.symm.one_le
  have _ : p'.HolderConjugate p := hpp'.symm
  obtain ⟨M, hM0, hM⟩ := huMod_bdd
  have huMod_bdd_ae : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (uMod t) p' volume ≤ ENNReal.ofReal M₁ :=
    ⟨M, hM0, (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hM t (Ioo_subset_Icc_self ht)⟩
  have huMod_loc_slice : ∀ t ∈ Set.Icc 0 T, LocallyIntegrable (uMod t) volume :=
    fun t ht ↦ (huMod_mem t ht).locallyIntegrable hp'1
  have hae_st :
      Function.uncurry uMod =ᵐ[volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)] Function.uncurry w :=
    ae_eq_spacetime_of_slice_ae huMod_meas hw_meas hae_w
  -- Smooth temporal bump `η` supported in `[-2T/3, 2T/3] ⊆ (-∞, T)` with `η 0 = 1` and `η T = 0`
  let η : ℝ → ℝ := (⟨T / 3, 2 * T / 3, by linarith, by linarith⟩ : ContDiffBump (0 : ℝ))
  have hη_cd : ContDiff ℝ ∞ η := ContDiffBump.contDiff _
  have hη_diff : Differentiable ℝ η := hη_cd.differentiable (by simp)
  have hη_0 : η 0 = 1 := ContDiffBump.one_of_mem_closedBall _
    (by simp [show 0 ≤ T / 3 by linarith])
  have hη_T : η T = 0 := ContDiffBump.zero_of_le_dist _ (by
    change 2 * T / 3 ≤ dist T 0
    rw [Real.dist_eq, sub_zero, abs_of_pos hT]; linarith)
  have hη_supp_ball : tsupport η ⊆ closedBall (0 : ℝ) (2 * T / 3) := by
    dsimp [η]; rw [ContDiffBump.tsupport_eq]
  have hη_cs : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * T / 3))
      ((subset_tsupport _).trans hη_supp_ball)
  have hη_sub_Iio : tsupport η ⊆ Set.Iio T := fun t ht ↦ by
    have hle : |t| ≤ 2 * T / 3 := by simpa [mem_closedBall, dist_zero_right] using hη_supp_ball ht
    rw [mem_Iio]; linarith [(abs_le.mp hle).2]
  obtain ⟨Cη_raw, hCη_raw⟩ := hη_cs.exists_bound_of_continuous hη_cd.continuous
  obtain ⟨CDη_raw, hCDη_raw⟩ := hη_cs.deriv.exists_bound_of_continuous
    (hη_cd.continuous_deriv (by simp))
  -- Prove `∫ (uMod 0 x - w₀ x) * ψ x = 0` for EVERY `ψ ∈ C_c^∞(ℝ^d)`!
  have hzero_pair : ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, ψ x • (uMod 0 x - w₀ x) = 0 := fun ψ hψ_cd hψ_cs ↦ by
    have hψ_diff : Differentiable ℝ ψ := hψ_cd.differentiable (by simp)
    -- 1. Test Cauchy equation of `(w, w₀)` with `φ(t, x) := η t * ψ x` and replace `w` by `uMod`
    set φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ η q.1 * ψ q.2
    have hφ_Iio : IsSmoothCompactTestOn (Set.Iio T ×ˢ Set.univ) φ :=
      isSmoothCompactTestOn_Iio_prod hη_cd hη_cs hη_sub_Iio hψ_cd hψ_cs
    obtain ⟨hw_int_φ, hw₀_int_φ, hcauchy_eq⟩ := hw_cauchy φ hφ_Iio
    have hae_φ : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          w q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (w q.1 q.2 • b q.1 q.2))
        =ᵐ[volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)]
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          uMod q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (uMod q.1 q.2 • b q.1 q.2)) :=
      hae_st.symm.mono fun q hq ↦ by dsimp only [Function.uncurry] at hq; simp [hq]
    have huMod_cauchy_eq :
        (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (uMod q.1 q.2 * (deriv η q.1 * ψ q.2) +
            η q.1 * fderiv ℝ ψ q.2 (uMod q.1 q.2 • b q.1 q.2))) +
          ∫ x, w₀ x * ψ x = 0 := by
      have h1 : (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
            (w q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (w q.1 q.2 • b q.1 q.2))) =
          ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
            (uMod q.1 q.2 * (deriv η q.1 * ψ q.2) +
              η q.1 * fderiv ℝ ψ q.2 (uMod q.1 q.2 • b q.1 q.2)) := by
        refine (integral_congr_ae hae_φ).trans
          (setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun q _ ↦ ?_)
        dsimp only [φ]
        rw [deriv_fst_prod η hη_diff ψ q, fderiv_snd_prod η hψ_diff q, smul_apply, smul_eq_mul]
      have h2 : (∫ x, w₀ x * φ (0, x)) = ∫ x, w₀ x * ψ x := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [φ]; rw [hη_0, one_mul]
      linarith [hcauchy_eq, h1, h2]
    -- 2. Obtain the 1D continuous trace & FTC on `[0, T]` for `fψ t := ∫ x, uMod t x * ψ x`!
    set fψ : ℝ → ℝ := fun t ↦ ∫ x, uMod t x * ψ x
    set Gψ : ℝ → ℝ := fun t ↦ ∫ x, fderiv ℝ ψ x (uMod t x • b t x)
    have hsp := exists_continuousOn_spatial_pairing_of_renorm hT hpp'
      hb_meas (Db := fun _ _ ↦ 0) measurable_const hb_lp
      (by simp [show (fun x : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) = 0 from rfl])
      huMod_meas huMod_bdd_ae (β := id) contDiff_id (fun _ ↦ ⟨1, zero_le_one, fun _ ↦ by simp⟩)
      (fun ξ hξ ↦ by simpa [deriv_id''] using (huMod_weak ξ hξ).2) ψ hψ_cd hψ_cs
    obtain ⟨hfψ_int, hGψ_int_raw, Fψ, hFψ_cont, hFψ_ae, hFψ_diff_raw⟩ := hsp
    have hGψ_eq : (fun t ↦ ∫ x,
        (fderiv ℝ ψ x (id (uMod t x) • b t x) -
          (∑ i : Fin d, (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
            (EuclideanSpace.single i 1) i) *
            (uMod t x * deriv id (uMod t x) - id (uMod t x)) * ψ x)) = Gψ :=
      funext fun t ↦ by simp [Gψ]
    have hGψ_int : IntegrableOn Gψ (Set.Ioo 0 T) volume := hGψ_eq ▸ hGψ_int_raw
    have hfψ_cont : ContinuousOn fψ (Set.Icc 0 T) :=
      continuousOn_integral_lipschitz_mul_compact huMod_loc_slice huMod_cont1
        contDiff_id zero_le_one (fun _ ↦ by simp) hψ_cd hψ_cs
    have hfψ_eq_F : ∀ t ∈ Set.Icc 0 T, fψ t = Fψ t :=
      eq_on_Icc_of_ae_Ioo_of_continuousOn hT hfψ_cont hFψ_cont hFψ_ae
    have hfψ_diff : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
        fψ t₂ - fψ t₁ = ∫ s in Set.Ioc t₁ t₂, Gψ s := fun t₁ t₂ ht₁ ht₁₂ ht₂ ↦ by
      rw [hfψ_eq_F t₂ ⟨ht₁.trans ht₁₂, ht₂⟩, hfψ_eq_F t₁ ⟨ht₁, ht₁₂.trans ht₂⟩,
        hFψ_diff_raw t₁ t₂ ht₁ ht₁₂ ht₂, hGψ_eq]
    -- 3. Integrate by parts `∫_0^T fψ t * deriv η t dt = -fψ 0 - ∫_0^T Gψ t * η t dt`!
    have hGψ_ii : IntervalIntegrable Gψ volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hGψ_int
    have hfψ_eq_prim : Set.EqOn (fun r ↦ fψ 0 + ∫ s in (0 : ℝ)..r, Gψ s) fψ (Set.uIcc 0 T) :=
      fun r hr ↦ by
        dsimp only
        rw [Set.uIcc_of_le hT.le] at hr
        rw [intervalIntegral.integral_of_le hr.1, ← hfψ_diff 0 r le_rfl hr.1 hr.2]; ring
    have hfψ_ac : AbsolutelyContinuousOnInterval fψ 0 T :=
      ((LipschitzWith.const (fψ 0)).lipschitzOnWith.absolutelyContinuousOnInterval.fun_add
        (hGψ_ii.absolutelyContinuousOnInterval_intervalIntegral (c := 0)
          Set.left_mem_uIcc)).congr hfψ_eq_prim
    have hη_ac : AbsolutelyContinuousOnInterval η 0 T :=
      ((hη_cd.of_le (by simp) : ContDiff ℝ 1 η)).contDiffOn.absolutelyContinuousOnInterval
    have hneT : ∀ᵐ r : ℝ, r ≠ T := by rw [ae_iff]; simp
    have hfψ_der : ∀ᵐ r, r ∈ Set.uIoc 0 T → HasDerivAt fψ (Gψ r) r := by
      filter_upwards [hGψ_ii.ae_hasDerivAt_integral, hneT] with r hr hne hmem
      have hd := (hr (uIoc_subset_uIcc hmem) 0 Set.left_mem_uIcc).const_add (fψ 0)
      rw [Set.uIoc_of_le hT.le] at hmem
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hmem.1 (lt_of_le_of_ne hmem.2 hne)] with s hs
      exact (hfψ_eq_prim (by rw [Set.uIcc_of_le hT.le]; exact ⟨hs.1.le, hs.2.le⟩)).symm
    have hη_der : ∀ᵐ r, r ∈ Set.uIoc 0 T → HasDerivAt η (deriv η r) r :=
      ae_of_all _ fun r _ ↦ (hη_diff r).hasDerivAt
    have hibp := hfψ_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hη_ac hfψ_der hη_der
    rw [hη_T, hη_0, mul_zero, mul_one, zero_sub, intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo] at hibp
    -- 4. Split the spacetime integral in `huMod_cauchy_eq` via Fubini into `∫ fψ * η' + ∫ Gψ * η`!
    set Kψ : Set (EuclideanSpace ℝ (Fin d)) := tsupport ψ
    have hKψ : IsCompact Kψ := hψ_cs.isCompact
    obtain ⟨Cψ_raw, hCψ_raw⟩ := hψ_cs.exists_bound_of_continuous hψ_cd.continuous
    obtain ⟨CDψ_raw, hCDψ_raw⟩ := (hψ_cs.fderiv ℝ).exists_bound_of_continuous
      (hψ_cd.continuous_fderiv (by simp))
    have hA_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        uMod q.1 q.2 * (deriv η q.1 * ψ q.2))
        ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
      rw [← volume_prod_restrict_Ioo_univ, ← IntegrableOn]
      have hA_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ uMod q.1 q.2 * ψ q.2)
          (Set.Ioo 0 T ×ˢ Kψ) volume :=
        integrableOn_mul_of_continuous_bound
          (integrableOn_comp_renorm hpp' huMod_meas huMod_bdd_ae contDiff_id
            (fun _ ↦ ⟨1, zero_le_one, fun _ ↦ by simp⟩) hKψ)
          (hψ_cd.continuous.comp continuous_snd) fun q ↦ hCψ_raw q.2
      have hA_u : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ uMod q.1 q.2 * ψ q.2)
          (Set.Ioo 0 T ×ˢ Set.univ) volume :=
        integrableOn_univ_of_compact_support hKψ (fun q hq hqK ↦ by
          have h0 : ψ q.2 = 0 := eq_zero_of_notMem_tsupport fun h ↦ hqK ⟨hq.1, h⟩
          simp [h0]) hA_K
      refine (hA_u.norm.const_mul (max CDη_raw 0)).mono'
        ((huMod_meas.aestronglyMeasurable).mul
          (((hη_cd.continuous_deriv (by simp)).comp continuous_fst).mul
            (hψ_cd.continuous.comp continuous_snd)).aestronglyMeasurable)
        (ae_of_all _ fun q ↦ ?_)
      rw [norm_mul, norm_mul, norm_mul]
      calc ‖uMod q.1 q.2‖ * (‖deriv η q.1‖ * ‖ψ q.2‖)
          = ‖deriv η q.1‖ * (‖uMod q.1 q.2‖ * ‖ψ q.2‖) := by ring
        _ ≤ max CDη_raw 0 * (‖uMod q.1 q.2‖ * ‖ψ q.2‖) :=
            mul_le_mul_of_nonneg_right ((hCDη_raw q.1).trans (le_max_left _ _)) (by positivity)
    have hB_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        η q.1 * fderiv ℝ ψ q.2 (uMod q.1 q.2 • b q.1 q.2))
        ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
      rw [← volume_prod_restrict_Ioo_univ, ← IntegrableOn]
      have hB_K : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ ψ q.2 (uMod q.1 q.2 • b q.1 q.2)) (Set.Ioo 0 T ×ˢ Kψ) volume := by
        have hub := integrableOn_comp_renorm_mul_b hpp' hb_meas hb_lp huMod_meas huMod_bdd_ae
          contDiff_id (fun _ ↦ ⟨1, zero_le_one, fun _ ↦ by simp⟩) hKψ
        have hm : AEStronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            fderiv ℝ ψ q.2 (uMod q.1 q.2 • b q.1 q.2))
            (volume.restrict (Set.Ioo 0 T ×ˢ Kψ)) :=
          ((continuous_fst : Continuous (fun p :
              (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.1)).clm_apply
            (continuous_snd : Continuous (fun p :
              (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.2))
            ).comp_aestronglyMeasurable
            (((hψ_cd.continuous_fderiv (by simp)).comp continuous_snd).aestronglyMeasurable.prodMk
              hub.aestronglyMeasurable)
        exact (hub.norm.const_mul (max CDψ_raw 0)).mono' hm (ae_of_all _ fun q ↦
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right ((hCDψ_raw q.2).trans (le_max_left _ _))
              (norm_nonneg _)))
      have hB_u : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ ψ q.2 (uMod q.1 q.2 • b q.1 q.2)) (Set.Ioo 0 T ×ˢ Set.univ) volume :=
        integrableOn_univ_of_compact_support hKψ (fun q hq hqK ↦ by
          have hn : q.2 ∉ tsupport ψ := fun h ↦ hqK ⟨hq.1, h⟩
          have hev : ψ =ᶠ[𝓝 q.2] 0 :=
            Filter.eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hn)
              fun y hy ↦ eq_zero_of_notMem_tsupport hy
          have hD0 : fderiv ℝ ψ q.2 = 0 := by simpa using hev.fderiv_eq
          simp [hD0]) hB_K
      refine (hB_u.norm.const_mul (max Cη_raw 0)).mono'
        (((hη_cd.continuous.comp continuous_fst).aestronglyMeasurable).mul
          hB_u.aestronglyMeasurable)
        (ae_of_all _ fun q ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hCη_raw q.1).trans (le_max_left _ _)) (norm_nonneg _)
    have hsplit_st : (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (uMod q.1 q.2 * (deriv η q.1 * ψ q.2) +
            η q.1 * fderiv ℝ ψ q.2 (uMod q.1 q.2 • b q.1 q.2))) =
        (∫ t in Set.Ioo 0 T, fψ t * deriv η t) + ∫ t in Set.Ioo 0 T, Gψ t * η t := by
      rw [volume_prod_restrict_Ioo_univ, integral_add hA_prod hB_prod,
        integral_prod _ hA_prod, integral_prod _ hB_prod]
      congr 1
      · refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        have hrew : (fun x ↦ uMod t x * (deriv η t * ψ x)) =
            fun x ↦ (uMod t x * ψ x) * deriv η t := funext fun _ ↦ by ring
        dsimp only
        rw [hrew, integral_mul_const]
      · refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        dsimp only
        rw [integral_const_mul, mul_comm]
    -- Combine `hsplit_st`, `hibp`, and `huMod_cauchy_eq`: `-fψ 0 + ∫ w₀ * ψ = 0`!
    have heq_int : ∫ x, uMod 0 x * ψ x = ∫ x, w₀ x * ψ x := by
      have hf0 : fψ 0 = ∫ x, uMod 0 x * ψ x := rfl
      linarith [huMod_cauchy_eq, hsplit_st, hibp, hf0]
    have hi_u0 : Integrable (fun x ↦ uMod 0 x * ψ x) volume :=
      (huMod_mem 0 ⟨le_rfl, hT.le⟩).integrable_mul
        (hψ_cd.continuous.memLp_of_hasCompactSupport (p := p) hψ_cs)
    have hi_w0 : Integrable (fun x ↦ w₀ x * ψ x) volume :=
      hw₀.integrable_mul (hψ_cd.continuous.memLp_of_hasCompactSupport (p := p) hψ_cs)
    have hsub0 : ∫ x, (uMod 0 x * ψ x - w₀ x * ψ x) = 0 := by
      rw [integral_sub hi_u0 hi_w0, heq_int, sub_self]
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans hsub0
    dsimp only [smul_eq_mul]; ring
  -- Conclude `uMod 0 =ᵐ[volume] w₀` via `isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero`!
  have hdiff_loc : LocallyIntegrableOn (fun x ↦ uMod 0 x - w₀ x) Set.univ volume :=
    (((huMod_mem 0 ⟨le_rfl, hT.le⟩).sub hw₀).locallyIntegrable hp'1).locallyIntegrableOn Set.univ
  have hae0 := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc
    fun ψ hψ_cd hψ_cs _ ↦ hzero_pair ψ hψ_cd hψ_cs
  exact hae0.mono fun x hx ↦ sub_eq_zero.mp (hx trivial)

/-- **Combined Cauchy Modification Theorem**: directly upgrades any bounded-in-time $L^{p'}$ weak
Cauchy solution $(w, w_0)$ on $(-\infty, T) \times \mathbb{R}^d$ to a jointly Borel measurable
locally time-continuous weak solution $w_{\mathrm{mod}}$ on $[0, T]$ with
$w_{\mathrm{mod}}(0) = w_0$ a.e. on $\mathbb{R}^d$ (discharging `h_mod` in `CauchyExistence`). -/
theorem exists_locContWeakSolution_of_cauchy_weak {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hb_loc : LocallyIntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hDb_loc : LocallyIntegrableOn (Function.uncurry Db) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    (hDb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (Db t) p (volume.restrict K) < ⊤)
    (hb_weak : ∀ (i j : Fin d) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          b q.1 q.2 i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1)) =
        -∫ q in Set.Ioo 0 T ×ˢ Set.univ, Db q.1 q.2 (EuclideanSpace.single j 1) i * φ q)
    (hdiv_lp : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (fun x ↦ ∑ i : Fin d, Db t x (EuclideanSpace.single i 1) i) ⊤ volume < ⊤)
    (hgrowth : p' ≠ ⊤ → ∃ b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable (Function.uncurry b₁) ∧ Measurable (Function.uncurry b₂) ∧
      IntegrableOn (Function.uncurry b₁) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∫⁻ t in Set.Ioo 0 T, eLpNorm (b₂ t) ⊤ volume < ⊤) ∧
      ∀ᵐ q ∂volume.restrict (Set.Ioo 0 T ×ˢ Set.univ),
        ‖b q.1 q.2‖ / (1 + ‖q.2‖) = b₁ q.1 q.2 + b₂ q.1 q.2)
    (w₀ : EuclideanSpace ℝ (Fin d) → ℝ) (w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hw₀ : MemLp w₀ p' volume) (hw_meas : Measurable (Function.uncurry w))
    (hw_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (w t) p' volume ≤ ENNReal.ofReal M)
    (hw_loc : LocallyIntegrableOn (Function.uncurry w) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hwb_loc : LocallyIntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ w q.1 q.2 • b q.1 q.2)
      (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hw_cauchy : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Iio T ×ˢ Set.univ) φ →
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        w q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (w q.1 q.2 • b q.1 q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      Integrable (fun x ↦ w₀ x * φ (0, x)) volume ∧
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        (w q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (w q.1 q.2 • b q.1 q.2))) +
        ∫ x, w₀ x * φ (0, x) = 0) :
    ∃ wMod : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable (Function.uncurry wMod) ∧
      LocallyIntegrableOn (Function.uncurry wMod) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      LocallyIntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ wMod q.1 q.2 • b q.1 q.2)
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      (∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
        IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          wMod q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (wMod q.1 q.2 • b q.1 q.2))
          (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
        ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (wMod q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (wMod q.1 q.2 • b q.1 q.2)) = 0) ∧
      (∀ t ∈ Set.Icc 0 T, MemLp (wMod t) p' volume) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, eLpNorm (wMod t) p' volume ≤ ENNReal.ofReal M) ∧
      (∀ q : ℝ≥0∞, 1 ≤ q → q ≤ p' → q ≠ ⊤ →
        ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ∈ Set.Icc 0 T,
          Tendsto (fun t ↦ eLpNorm (wMod t - wMod t₀) q (volume.restrict K))
            (nhdsWithin t₀ (Set.Icc 0 T)) (𝓝 0)) ∧
      wMod 0 =ᵐ[volume] w₀ := by
  -- Every test function on `Ioo 0 T × univ` is also a test function on `Iio T × univ` with `φ(0)=0`
  have hw_weak : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        w q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (w q.1 q.2 • b q.1 q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        (w q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (w q.1 q.2 • b q.1 q.2)) = 0 := fun φ hφ ↦ by
    have hφ_Iio : IsSmoothCompactTestOn (Set.Iio T ×ˢ Set.univ) φ :=
      ⟨hφ.1, hφ.2.1, hφ.2.2.trans (Set.prod_mono (fun _ ht ↦ ht.2) Subset.rfl)⟩
    obtain ⟨hint, _, heq⟩ := hw_cauchy φ hφ_Iio
    have h0 : ∫ x, w₀ x * φ (0, x) = 0 := by
      refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
      have hnot : (0, x) ∉ tsupport φ := fun hm ↦ (lt_irrefl (0 : ℝ)) (hφ.2.2 hm).1.1
      change w₀ x * φ (0, x) = 0
      rw [eq_zero_of_notMem_tsupport hnot, mul_zero]
    rw [h0, add_zero] at heq
    exact ⟨hint, heq⟩
  obtain ⟨wMod, hwMod_meas, hwMod_loc, hwMod_b_loc, hwMod_weak, hwMod_mem, hwMod_bdd, hwMod_cont,
      hwMod_ae_w, _⟩ :=
    exists_locContWeakSolution_and_renormBalance_of_weak hT hpp' hb_meas hDb_meas hb_loc hDb_loc
      hb_lp hDb_lp hb_weak hdiv_lp hgrowth hw_meas hw_bdd hw_loc hwb_loc hw_weak
  have hwMod_0 : wMod 0 =ᵐ[volume] w₀ :=
    locContWeakSolution_zero_ae_eq_of_cauchy_weak hT hpp' hb_meas hb_lp hw₀ hw_meas hw_cauchy
      hwMod_meas hwMod_mem hwMod_bdd hwMod_weak
      (hwMod_cont 1 le_rfl hpp'.symm.one_le ENNReal.one_ne_top) hwMod_ae_w
  exact ⟨wMod, hwMod_meas, hwMod_loc, hwMod_b_loc, hwMod_weak, hwMod_mem, hwMod_bdd, hwMod_cont,
    hwMod_0⟩

end CauchyInitialTrace

end MeasureTheory.ContinuityTransportProof
