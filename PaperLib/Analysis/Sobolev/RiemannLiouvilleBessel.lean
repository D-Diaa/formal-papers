module

public import PaperLib.Analysis.Sobolev.ZeroTraceBessel

import PaperLib.Analysis.Sobolev.CausalBesselMultiplier
import PaperLib.Analysis.Sobolev.DampedRiemannLiouville
import PaperLib.Analysis.Sobolev.FractionalExpWeight
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding

/-!
# Riemann–Liouville Characterization of Zero-Trace Vector-Valued Bessel Potential Spaces

Proves Zacher's characterization of the zero-trace vector-valued Bessel potential space
${}_0 H_p^\gamma((0, T); X)$ ($0 < \gamma < 1$, $1 < p < \infty$, $T > 0$) on a complex Hilbert
space $X$ as the range of the left-sided Riemann–Liouville fractional integral $I_{0^+}^\gamma$ on
$L^p((0, T); X)$ under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
preceded by smooth-support base cases and a whole-line Sobolev embedding obstruction excluding
nonzero constants from ${}_0 H_2^s((0, T); X)$ for $s > 1 / 2$ (in particular $s = 1$), and
followed by corollaries on fractional derivative $L^p$ regularity, integral reconstruction, and
continuous vanishing at $t = 0$ in the supercritical regime $p > 1 / \gamma$.

## Main declarations

- `PaperLib.MeasureTheory.memZeroTraceBesselPotential_schwartz_supported`,
  `PaperLib.MeasureTheory.memZeroTraceBesselPotential_and_riemannLiouville_of_schwartz_supported`,
  `PaperLib.MeasureTheory.exists_ne_zero_memZeroTraceBesselPotential_and_riemannLiouville`:
  smooth-support base cases and non-vacuity witness under standard Lean axioms.
- `PaperLib.MeasureTheory.not_memZeroTraceBesselPotential_two_const_of_half_lt`,
  `PaperLib.MeasureTheory.not_memZeroTraceBesselPotential_one_two_const`: zero-trace obstruction
  refuting membership of nonzero constant functions in ${}_0 H_2^s((0, T); X)$ for $s > 1 / 2$
  and at $s = 1$ under standard Lean axioms.
- `PaperLib.MeasureTheory.zacher_memZeroTraceBesselPotential_iff_riemannLiouville`: Zacher's
  Riemann–Liouville characterization ${}_0 H_p^\gamma((0, T); X) = I_{0^+}^\gamma(L^p((0, T); X))$
  for $0 < \gamma < 1$, $1 < p < \infty$, and $T > 0$ on a complex Hilbert space $X$, proved under
  standard Lean axioms.
- `PaperLib.MeasureTheory.memZeroTraceBesselPotential_riemannLiouvilleIntegral`,
  `PaperLib.MeasureTheory.memLp_riemannLiouvilleDeriv_of_memZeroTraceBesselPotential`,
  `PaperLib.MeasureTheory.ae_eq_riemannLiouvilleIntegral_deriv_of_memZeroTraceBesselPotential`,
  `PaperLib.MeasureTheory.exists_continuousOn_zero_at_zero_of_memZeroTraceBesselPotential`,
  `PaperLib.MeasureTheory.eqOn_riemannLiouvilleIntegral_deriv_of_memZeroTraceBesselPotential`,
  `PaperLib.MeasureTheory.apply_zero_eq_zero_of_memZeroTraceBesselPotential`: fractional integral
  membership, $D_{0^+}^\gamma w \in L^p((0, T); X)$ regularity, almost-everywhere fractional
  integral reconstruction, and supercritical $C([0, T]; X)$ zero-trace consequences.

## References

- R. Zacher, *Maximal regularity of type $L_p$ for abstract parabolic Volterra equations*,
  J. Evol. Equ. 5 (2005), no. 1, 79–103, Section 2 and Theorem 2.1.
- J. Prüss, *Evolutionary Integral Equations and Applications*, Monographs in Mathematics,
  vol. 87, Birkhäuser, Basel, 1993, Chapter I.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Convolution ENNReal SchwartzMap Topology ZeroAtInfty

namespace PaperLib.MeasureTheory

/-! ### 1. Unconditional Base Cases and Zero-Trace Obstructions (Standard Lean Axioms) -/

section StandardAxiomBaseAndSharpness

private lemma eqOn_Icc_of_continuousOn_ae_eq_Ioo
    {X : Type*} [NormedAddCommGroup X] {a b : ℝ} {f g : ℝ → X} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hae : f =ᵐ[volume.restrict (Ioo a b)] g) :
    EqOn f g (Icc a b) := by
  have heq_Ioo : EqOn f g (Ioo a b) := by
    intro t ht
    by_contra hne
    have hpos : 0 < ‖f t - g t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hcont : ContinuousAt (fun y ↦ ‖f y - g y‖) t :=
      ((hf.continuousAt (Icc_mem_nhds ht.1 ht.2)).sub
        (hg.continuousAt (Icc_mem_nhds ht.1 ht.2))).norm
    have hev : ∀ᶠ y in 𝓝 t, y ∈ Ioo a b ∧ 0 < ‖f y - g y‖ :=
      Filter.inter_mem (Ioo_mem_nhds ht.1 ht.2) (hcont.eventually (Ioi_mem_nhds hpos))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    have hnull : volume (Metric.ball t δ) = 0 := by
      have hae' : ∀ᵐ y ∂volume, y ∈ Ioo a b → f y = g y :=
        (ae_restrict_iff' measurableSet_Ioo).mp hae
      refine measure_mono_null (fun y hy ↦ ?_) hae'
      obtain ⟨hyI, hypos⟩ := hball y hy
      exact fun hall ↦ hypos.ne' (by simp [hall hyI])
    exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hδ)).ne' hnull
  exact heq_Ioo.of_subset_closure hf hg Ioo_subset_Icc_self (closure_Ioo hab.ne).ge

/-- **Smooth causal base case**: every Schwartz function $\varphi \in \mathcal{S}(\mathbb{R}; X)$
vanishing on $(-\infty, 0)$ belongs to `MemZeroTraceBesselPotential s p T` for all
$s \in \mathbb{R}$, $1 \le p \le \infty$, and $T \in \mathbb{R}$. -/
theorem memZeroTraceBesselPotential_schwartz_supported
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : ℝ) {φ : 𝓢(ℝ, X)} (hφ : ∀ t < 0, φ t = 0) :
    MemZeroTraceBesselPotential s p T φ := by
  rw [memZeroTraceBesselPotential_iff]
  refine ⟨φ.toLp p, ?_, ?_, ?_⟩
  · rw [Lp.toTemperedDistribution_toLp_eq]
    exact φ.memSobolev
  · filter_upwards [ae_restrict_of_ae (φ.coeFn_toLp p volume),
      ae_restrict_mem measurableSet_Iio] with t ht hneg
    rw [ht, hφ t hneg]
  · exact ae_restrict_of_ae (φ.coeFn_toLp p volume)

/-- **Unconditional Zacher special case on causal Schwartz functions**: for $0 < \gamma < 1$,
$1 \le p \le \infty$, $T > 0$, and $\varphi \in \mathcal{S}(\mathbb{R}; X)$ vanishing on
$(-\infty, 0]$, both sides of the Riemann–Liouville characterization hold unconditionally with
explicit fractional density $g = {}^C D_{0^+}^\gamma \varphi \in L^p((0, T); X)$. -/
theorem memZeroTraceBesselPotential_and_riemannLiouville_of_schwartz_supported
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {γ T : ℝ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hγ0 : 0 < γ) (hγ1 : γ < 1) (hT : 0 < T)
    {φ : 𝓢(ℝ, X)} (hφ : ∀ t ≤ 0, φ t = 0) :
    MemZeroTraceBesselPotential γ p T φ ∧
      MemLp (caputoDeriv γ 0 φ) p (volume.restrict (Ioo 0 T)) ∧
      ∀ t ∈ Icc 0 T, φ t = riemannLiouvilleIntegral γ 0 (caputoDeriv γ 0 φ) t := by
  have hcd1 : ContDiff ℝ 1 (φ : ℝ → X) := (φ.smooth ⊤).of_le (by simp)
  have hderiv_cont : Continuous (deriv (φ : ℝ → X)) := hcd1.continuous_deriv le_rfl
  have hcap_cont : ContinuousOn (caputoDeriv γ 0 (φ : ℝ → X)) (Icc 0 T) :=
    continuousOn_riemannLiouvilleIntegral (by linarith) hT.le hderiv_cont.continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcap_cont
  have : Fact (volume (Ioo 0 T) < ⊤) := ⟨by simp⟩
  have hmem_top : MemLp (caputoDeriv γ 0 (φ : ℝ → X)) ⊤ (volume.restrict (Ioo 0 T)) := by
    refine memLp_top_of_bound (hcap_cont.mono Ioo_subset_Icc_self |>.aestronglyMeasurable
      measurableSet_Ioo) M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hM t (Ioo_subset_Icc_self ht)
  refine ⟨memZeroTraceBesselPotential_schwartz_supported γ p T fun t ht ↦ hφ t ht.le,
    hmem_top.mono_exponent le_top, fun t ht ↦ ?_⟩
  rw [riemannLiouvilleIntegral_caputoDeriv hγ0 hγ1 hcd1.contDiffOn ht, hφ 0 le_rfl, sub_zero]

/-- **Non-vacuity witness**: on any nontrivial complex Banach space $X$, for $0 < \gamma < 1$,
$1 \le p \le \infty$, and $T > 0$, there exists a function $w : \mathbb{R} \to X$ not almost
everywhere zero on $(0, T)$ satisfying both `MemZeroTraceBesselPotential γ p T w` and
$w = I_{0^+}^\gamma g$ on $[0, T]$ with $g \in L^p((0, T); X)$. -/
theorem exists_ne_zero_memZeroTraceBesselPotential_and_riemannLiouville
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X]
    {γ T : ℝ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hγ0 : 0 < γ) (hγ1 : γ < 1) (hT : 0 < T) :
    ∃ w : ℝ → X, ¬ (w =ᵐ[volume.restrict (Ioo 0 T)] 0) ∧
      MemZeroTraceBesselPotential γ p T w ∧
      ∃ g : ℝ → X, MemLp g p (volume.restrict (Ioo 0 T)) ∧
        ∀ t ∈ Icc 0 T, w t = riemannLiouvilleIntegral γ 0 g t := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  let b : ContDiffBump (T / 2) := ⟨T / 8, T / 4, by positivity, by linarith⟩
  let ηfun : ℝ → X := fun t ↦ (b t : ℝ) • x₀
  have hsupp : Function.support ηfun ⊆ Ioo (T / 4) (3 * T / 4) := by
    intro t ht
    have hbt : t ∈ Function.support b := fun hb0 ↦ ht (by simp [ηfun, hb0])
    rw [b.support_eq, Metric.mem_ball, Real.dist_eq] at hbt
    change |t - T / 2| < T / 4 at hbt
    rw [abs_lt] at hbt
    exact ⟨by linarith, by linarith⟩
  have hcs : HasCompactSupport ηfun :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (hsupp.trans Ioo_subset_Icc_self)
  have hcd : ContDiff ℝ ∞ ηfun := b.contDiff.smul contDiff_const
  let φ : 𝓢(ℝ, X) := hcs.toSchwartzMap hcd
  have hφ_neg : ∀ t ≤ 0, φ t = 0 := by
    intro t ht
    change ηfun t = 0
    by_contra hne
    have hmem := hsupp hne
    linarith [hmem.1]
  obtain ⟨hmem_zt, hmem_lp, hrep⟩ :=
    memZeroTraceBesselPotential_and_riemannLiouville_of_schwartz_supported p hγ0 hγ1 hT hφ_neg
  refine ⟨φ, fun hae ↦ ?_, hmem_zt, caputoDeriv γ 0 φ, hmem_lp, hrep⟩
  have heq := eqOn_Icc_of_continuousOn_ae_eq_Ioo hT φ.continuous.continuousOn
    continuousOn_const hae
  have hmid : T / 2 ∈ Icc 0 T := ⟨by linarith, by linarith⟩
  have hb_mid : b (T / 2) = 1 := b.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_self]; change (0 : ℝ) ≤ T / 8; positivity)
  have hval : φ (T / 2) = x₀ := by change (b (T / 2) : ℝ) • x₀ = x₀; simp [hb_mid]
  exact hx₀ (hval.symm.trans (heq hmid))

/-- **Zero-trace obstruction for nonzero constants ($s > 1 / 2$)**: on a complex Hilbert space $X$,
for $s > 1 / 2$, $T > 0$, and $x_0 \ne 0$, the constant function $t \mapsto x_0$ does not belong to
`MemZeroTraceBesselPotential s 2 T`. -/
theorem not_memZeroTraceBesselPotential_two_const_of_half_lt
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {s T : ℝ} (hs : 1 / 2 < s) (hT : 0 < T) {x₀ : X} (hx₀ : x₀ ≠ 0) :
    ¬ MemZeroTraceBesselPotential s 2 T (fun _ ↦ x₀) := by
  intro hw
  rw [memZeroTraceBesselPotential_iff] at hw
  rcases hw with ⟨W, hS, h0, hI⟩
  obtain ⟨g, hg⟩ := hS.exists_zeroAtInftyContinuousMap_ae_eq
    (by simp [Module.finrank_self]; linarith)
  have hg_neg : (g : ℝ → X) =ᵐ[volume.restrict (Ioo (-1) 0)] 0 := by
    have hsub : Ioo (-1 : ℝ) 0 ⊆ Iio 0 := fun t ht ↦ ht.2
    filter_upwards [ae_restrict_of_ae hg,
      ae_mono (Measure.restrict_mono hsub le_rfl) h0] with t hgt hWt
    exact hgt.symm.trans hWt
  have hg_pos : (g : ℝ → X) =ᵐ[volume.restrict (Ioo 0 T)] fun _ ↦ x₀ := by
    filter_upwards [ae_restrict_of_ae hg, hI] with t hgt hWt
    exact hgt.symm.trans hWt
  have heq_left : EqOn (g : ℝ → X) 0 (Icc (-1) 0) :=
    eqOn_Icc_of_continuousOn_ae_eq_Ioo (by norm_num) g.continuous.continuousOn
      continuousOn_const hg_neg
  have heq_right : EqOn (g : ℝ → X) (fun _ ↦ x₀) (Icc 0 T) :=
    eqOn_Icc_of_continuousOn_ae_eq_Ioo hT g.continuous.continuousOn
      continuousOn_const hg_pos
  have hg0_zero : g 0 = 0 := heq_left ⟨by norm_num, le_rfl⟩
  have hg0_x : g 0 = x₀ := heq_right ⟨le_rfl, hT.le⟩
  exact hx₀ (hg0_x.symm.trans hg0_zero)

/-- **Zero-trace obstruction at $s = 1, p = 2$**: on a complex Hilbert space $X$, for $T > 0$ and
$x_0 \ne 0$, the constant function $t \mapsto x_0$ does not belong to
`MemZeroTraceBesselPotential 1 2 T`. -/
theorem not_memZeroTraceBesselPotential_one_two_const
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {T : ℝ} (hT : 0 < T) {x₀ : X} (hx₀ : x₀ ≠ 0) :
    ¬ MemZeroTraceBesselPotential 1 2 T (fun _ ↦ x₀) :=
  not_memZeroTraceBesselPotential_two_const_of_half_lt (by norm_num) hT hx₀

end StandardAxiomBaseAndSharpness

/-! ### 2. Zacher's Riemann–Liouville Characterization and Supercritical Corollaries -/

section ZacherCharacterization

open PaperLib.TemperedDistribution

/-- **Zacher's Riemann–Liouville characterization of zero-trace vector-valued Bessel potential
spaces** (R. Zacher, *Maximal regularity of type `L_p` for abstract parabolic Volterra
equations*, J. Evol. Equ. 5(1) (2005), 79–103, Section 2 and Theorem 2.1; J. Prüss,
*Evolutionary Integral Equations and Applications*, Monographs in Mathematics 87, Birkhäuser,
Basel, 1993, Chapter I): on a complex Hilbert space `X`, for `0 < γ < 1`, `1 < p < ∞`, and
`T > 0`, a function `w : ℝ → X` belongs to `{}_0 H_p^γ((0, T); X)` if and only if it agrees
almost everywhere on `(0, T)` with `I_{0^+}^γ g` for some `g ∈ L_p((0, T); X)`. -/
theorem zacher_memZeroTraceBesselPotential_iff_riemannLiouville
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {T : ℝ} (hT : 0 < T) {w : ℝ → X} :
    MemZeroTraceBesselPotential γ p T w ↔
      ∃ g : ℝ → X, MemLp g p (volume.restrict (Set.Ioo 0 T)) ∧
        w =ᵐ[volume.restrict (Set.Ioo 0 T)] riemannLiouvilleIntegral γ 0 g := by
  have : Fact (volume (Ioo 0 T) < ⊤) := ⟨by simp⟩
  constructor
  · intro hw
    rw [memZeroTraceBesselPotential_iff] at hw
    rcases hw with ⟨W, hS, h0, hI⟩
    obtain ⟨H, hH_eq⟩ :=
      exists_lp_eq_fourierMultiplierCLM_causalShiftSymbol_of_memSobolev hp1 hptop hS
    have hH0 : ∀ᵐ t ∂volume.restrict (Iio 0), H t = 0 :=
      ae_eq_zero_Iio_of_fourierMultiplierCLM_causalShiftSymbol h0 hH_eq.symm
    obtain ⟨u, hu_eq, hu_ae⟩ :=
      exists_lp_eq_fourierMultiplierCLM_causalShiftSymbol_neg hγ0 H
    have hWu : W = u := by
      apply Lp.toTemperedDistribution_injective
      dsimp only
      have hmul : causalShiftSymbol γ * causalShiftSymbol (-γ) = fun _ : ℝ ↦ (1 : ℂ) := by
        ext ξ
        rw [Pi.mul_apply, causalShiftSymbol_mul_neg]
      rw [← hu_eq, ← hH_eq,
        TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
          (hasTemperateGrowth_causalShiftSymbol γ)
          (hasTemperateGrowth_causalShiftSymbol (-γ)),
        hmul, TemperedDistribution.fourierMultiplierCLM_const, one_smul,
        ContinuousLinearMap.id_apply]
    let f : ℝ → X := fun τ ↦ Real.exp τ • (H : ℝ → X) τ
    have hH_lp : MemLp (H : ℝ → X) p (volume.restrict (Ioo 0 T)) :=
      (Lp.memLp H).restrict (Ioo 0 T)
    have hf_lp : MemLp f p (volume.restrict (Ioo 0 T)) := by
      have hmeas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) :=
        Real.continuous_exp.measurable.aestronglyMeasurable.smul hH_lp.aestronglyMeasurable
      refine (hH_lp.const_smul (Real.exp T)).mono hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      dsimp only [f]
      rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hτ.2.le) (norm_nonneg _)
    have hf_int : IntegrableOn f (Ioo 0 T) volume := hf_lp.integrable hp1.le
    let g : ℝ → X := riemannLiouvilleExpTransform (-1) γ f
    have hg_lp : MemLp g p (volume.restrict (Ioo 0 T)) :=
      memLp_riemannLiouvilleExpTransform hγ0 hγ1 Fact.out hT hf_lp
    have hcomm :
        (fun t ↦ Real.exp (-t) • riemannLiouvilleIntegral γ 0 f t) =ᵐ[volume.restrict (Ioo 0 T)]
          riemannLiouvilleIntegral γ 0 g := by
      simpa [neg_one_mul] using
        exp_smul_riemannLiouvilleIntegral_ae_eq (a := -1) hγ0 hγ1 hT hf_int
    have hconv := dampedRLKernel_convolution_eq_exp_neg_riemannLiouvilleIntegral hγ0 hT hH0
    refine ⟨g, hg_lp, ?_⟩
    subst hWu
    filter_upwards [hI, ae_restrict_of_ae hu_ae, hconv, hcomm] with t htW htu htconv htcomm
    rw [← htW, htu, htconv, htcomm]
  · rintro ⟨g, hg_lp, hwg⟩
    have hg_int : IntegrableOn g (Ioo 0 T) volume := hg_lp.integrable hp1.le
    let h₀ : ℝ → X := riemannLiouvilleExpTransform 1 γ g
    have hh₀_lp : MemLp h₀ p (volume.restrict (Ioo 0 T)) :=
      memLp_riemannLiouvilleExpTransform hγ0 hγ1 Fact.out hT hg_lp
    let H₀ : ℝ → X := (Ioo 0 T).indicator (fun τ ↦ Real.exp (-τ) • h₀ τ)
    have hexp_lp : MemLp (fun τ ↦ Real.exp (-τ) • h₀ τ) p (volume.restrict (Ioo 0 T)) := by
      have hmeas : AEStronglyMeasurable (fun τ ↦ Real.exp (-τ) • h₀ τ)
          (volume.restrict (Ioo 0 T)) :=
        (Real.continuous_exp.comp continuous_neg).measurable.aestronglyMeasurable.smul
          hh₀_lp.aestronglyMeasurable
      refine hh₀_lp.mono hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp1 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hτ.1])
      exact mul_le_of_le_one_left (norm_nonneg _) hexp1
    have hH₀_lp : MemLp H₀ p volume :=
      (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hexp_lp
    let H : Lp X p (volume : Measure ℝ) := hH₀_lp.toLp H₀
    have hH_coe : (H : ℝ → X) =ᵐ[volume] H₀ := hH₀_lp.coeFn_toLp
    have hH0 : ∀ᵐ t ∂volume.restrict (Iio 0), H t = 0 := by
      filter_upwards [ae_restrict_of_ae hH_coe,
        ae_restrict_mem measurableSet_Iio] with t ht ht_neg
      rw [ht]
      exact indicator_of_notMem
        (show t ∉ Ioo 0 T from fun h ↦ absurd (h.1.trans ht_neg) (lt_irrefl 0)) _
    obtain ⟨u, hu_eq, hu_ae⟩ :=
      exists_lp_eq_fourierMultiplierCLM_causalShiftSymbol_neg hγ0 H
    rw [memZeroTraceBesselPotential_iff]
    refine ⟨u, ?_, ?_, ?_⟩
    · exact memSobolev_of_fourierMultiplierCLM_causalShiftSymbol_neg hp1 hptop hu_eq.symm
    · filter_upwards [ae_restrict_of_ae hu_ae, ae_restrict_mem measurableSet_Iio] with t htu ht
      rw [htu, dampedRLKernel_convolution_eq_zero_of_neg hH0 ht]
    · have hH_Ioo : (fun τ ↦ Real.exp τ • (H : ℝ → X) τ) =ᵐ[volume.restrict (Ioo 0 T)] h₀ := by
        filter_upwards [ae_restrict_of_ae hH_coe,
          ae_restrict_mem measurableSet_Ioo] with τ hτ hmem
        rw [hτ]
        simp only [H₀, indicator_of_mem hmem, smul_smul, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, one_smul]
      have hconv := dampedRLKernel_convolution_eq_exp_neg_riemannLiouvilleIntegral hγ0 hT hH0
      have hcomm :
          (fun t ↦ Real.exp t • riemannLiouvilleIntegral γ 0 g t) =ᵐ[volume.restrict (Ioo 0 T)]
            riemannLiouvilleIntegral γ 0 h₀ := by
        simpa [one_mul] using
          exp_smul_riemannLiouvilleIntegral_ae_eq (a := 1) hγ0 hγ1 hT hg_int
      filter_upwards [ae_restrict_of_ae hu_ae, hconv, hcomm, hwg,
        ae_restrict_mem measurableSet_Ioo] with t htu htconv htcomm htw ht
      rw [htu, htconv, riemannLiouvilleIntegral_congr_ae_Ioo_of_le hH_Ioo ht.2.le, ← htcomm,
        smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, ← htw]

/-- For $0 < \gamma < 1$, $1 < p < \infty$, $T > 0$, and $g \in L^p((0, T); X)$ on a complex
Hilbert space $X$, the fractional integral $I_{0^+}^\gamma g$ belongs to
`MemZeroTraceBesselPotential γ p T`. -/
theorem memZeroTraceBesselPotential_riemannLiouvilleIntegral
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {T : ℝ} (hT : 0 < T) {g : ℝ → X}
    (hg : MemLp g p (volume.restrict (Ioo 0 T))) :
    MemZeroTraceBesselPotential γ p T (riemannLiouvilleIntegral γ 0 g) :=
  (zacher_memZeroTraceBesselPotential_iff_riemannLiouville hγ0 hγ1 hp1 hptop hT).mpr
    ⟨g, hg, EventuallyEq.rfl⟩

/-- For $0 < \gamma < 1$, $1 < p < \infty$, $T > 0$, and $w \in {}_0 H_p^\gamma((0, T); X)$ on a
complex Hilbert space $X$, the Riemann–Liouville fractional derivative $D_{0^+}^\gamma w$ belongs
to $L^p((0, T); X)$. -/
theorem memLp_riemannLiouvilleDeriv_of_memZeroTraceBesselPotential
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {T : ℝ} (hT : 0 < T) {w : ℝ → X}
    (hw : MemZeroTraceBesselPotential γ p T w) :
    MemLp (riemannLiouvilleDeriv γ 0 w) p (volume.restrict (Ioo 0 T)) := by
  obtain ⟨g, hg, hwg⟩ :=
    (zacher_memZeroTraceBesselPotential_iff_riemannLiouville hγ0 hγ1 hp1 hptop hT).mp hw
  have : Fact (volume (Ioo 0 T) < ⊤) := ⟨by simp⟩
  have hg_int : IntegrableOn g (Ioo 0 T) volume := hg.integrable hp1.le
  have hae : g =ᵐ[volume.restrict (Ioo 0 T)] riemannLiouvilleDeriv γ 0 w := by
    filter_upwards [riemannLiouvilleDeriv_riemannLiouvilleIntegral_ae hγ0 hγ1 hg_int,
      ae_restrict_mem measurableSet_Ioo] with t ht_inv ht
    rw [← ht_inv, riemannLiouvilleDeriv_congr_ae_Ioo hwg ht]
  exact hg.ae_eq hae

/-- **Fractional integral reconstruction on ${}_0 H_p^\gamma((0, T); X)$**: for $0 < \gamma < 1$,
$1 < p < \infty$, $T > 0$, and $w \in {}_0 H_p^\gamma((0, T); X)$ on a complex Hilbert space $X$,
$w = I_{0^+}^\gamma (D_{0^+}^\gamma w)$ almost everywhere on $(0, T)$. -/
theorem ae_eq_riemannLiouvilleIntegral_deriv_of_memZeroTraceBesselPotential
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {T : ℝ} (hT : 0 < T) {w : ℝ → X}
    (hw : MemZeroTraceBesselPotential γ p T w) :
    w =ᵐ[volume.restrict (Ioo 0 T)]
      riemannLiouvilleIntegral γ 0 (riemannLiouvilleDeriv γ 0 w) := by
  obtain ⟨g, hg, hwg⟩ :=
    (zacher_memZeroTraceBesselPotential_iff_riemannLiouville hγ0 hγ1 hp1 hptop hT).mp hw
  have : Fact (volume (Ioo 0 T) < ⊤) := ⟨by simp⟩
  have hg_int : IntegrableOn g (Ioo 0 T) volume := hg.integrable hp1.le
  have hae_g : g =ᵐ[volume.restrict (Ioo 0 T)] riemannLiouvilleDeriv γ 0 w := by
    filter_upwards [riemannLiouvilleDeriv_riemannLiouvilleIntegral_ae hγ0 hγ1 hg_int,
      ae_restrict_mem measurableSet_Ioo] with t ht_inv ht
    rw [← ht_inv, riemannLiouvilleDeriv_congr_ae_Ioo hwg ht]
  refine hwg.trans ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact riemannLiouvilleIntegral_congr_ae_Ioo_of_le hae_g ht.2.le

/-- **Supercritical continuous representative and vanishing initial trace**: for $0 < \gamma < 1$,
$p > 1 / \gamma$, $T > 0$, and $w \in {}_0 H_p^\gamma((0, T); X)$ on a complex Hilbert space $X$,
the canonical representative $I_{0^+}^\gamma (D_{0^+}^\gamma w)$ is continuous on $[0, T]$,
vanishes at $0$, and agrees with $w$ almost everywhere on $(0, T)$; moreover, if $w$ is continuous
on $[0, T]$, then $w = I_{0^+}^\gamma (D_{0^+}^\gamma w)$ everywhere on $[0, T]$ and $w(0) = 0$. -/
theorem exists_continuousOn_zero_at_zero_of_memZeroTraceBesselPotential
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {γ p T : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hp : 1 / γ < p) (hT : 0 < T)
    {w : ℝ → X}
    (hw : @MemZeroTraceBesselPotential X _ _ _ γ (ENNReal.ofReal p)
      ⟨ENNReal.ofReal_one.symm.trans_le
        (ENNReal.ofReal_le_ofReal ((one_lt_one_div hγ0 hγ1).trans hp).le)⟩ T w) :
    ContinuousOn (riemannLiouvilleIntegral γ 0 (riemannLiouvilleDeriv γ 0 w)) (Icc 0 T) ∧
      riemannLiouvilleIntegral γ 0 (riemannLiouvilleDeriv γ 0 w) 0 = 0 ∧
      w =ᵐ[volume.restrict (Ioo 0 T)]
        riemannLiouvilleIntegral γ 0 (riemannLiouvilleDeriv γ 0 w) ∧
      (ContinuousOn w (Icc 0 T) →
        EqOn w (riemannLiouvilleIntegral γ 0 (riemannLiouvilleDeriv γ 0 w)) (Icc 0 T) ∧
          w 0 = 0) := by
  have hp1_real : 1 < p := (one_lt_one_div hγ0 hγ1).trans hp
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_le_ofReal hp1_real.le)⟩
  have hp1 : 1 < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp1_real) |>.mpr hp1_real
  have hderiv_lp : MemLp (riemannLiouvilleDeriv γ 0 w) (ENNReal.ofReal p)
      (volume.restrict (Ioo 0 T)) :=
    memLp_riemannLiouvilleDeriv_of_memZeroTraceBesselPotential hγ0 hγ1 hp1 ENNReal.ofReal_ne_top
      hT hw
  obtain ⟨hz0, hcont⟩ := continuousOn_riemannLiouvilleIntegral_of_inv_lt_memLp hγ0 hγ1 hp hderiv_lp
  have hae := ae_eq_riemannLiouvilleIntegral_deriv_of_memZeroTraceBesselPotential
    hγ0 hγ1 hp1 ENNReal.ofReal_ne_top hT hw
  refine ⟨hcont, hz0, hae, fun hw_cont ↦ ?_⟩
  have heq := eqOn_Icc_of_continuousOn_ae_eq_Ioo hT hw_cont hcont hae
  exact ⟨heq, (heq ⟨le_rfl, hT.le⟩).trans hz0⟩

/-- In the supercritical regime $0 < \gamma < 1$, $p > 1 / \gamma$, $T > 0$, every continuous
function $w \in C([0, T]; X) \cap {}_0 H_p^\gamma((0, T); X)$ on a complex Hilbert space $X$
satisfies $w(t) = (I_{0^+}^\gamma (D_{0^+}^\gamma w))(t)$ at every point $t \in [0, T]$. -/
theorem eqOn_riemannLiouvilleIntegral_deriv_of_memZeroTraceBesselPotential
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {γ p T : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hp : 1 / γ < p) (hT : 0 < T)
    {w : ℝ → X}
    (hw : @MemZeroTraceBesselPotential X _ _ _ γ (ENNReal.ofReal p)
      ⟨ENNReal.ofReal_one.symm.trans_le
        (ENNReal.ofReal_le_ofReal ((one_lt_one_div hγ0 hγ1).trans hp).le)⟩ T w)
    (hw_cont : ContinuousOn w (Icc 0 T)) :
    EqOn w (riemannLiouvilleIntegral γ 0 (riemannLiouvilleDeriv γ 0 w)) (Icc 0 T) :=
  ((exists_continuousOn_zero_at_zero_of_memZeroTraceBesselPotential hγ0 hγ1 hp hT hw).2.2.2
    hw_cont).1

/-- In the supercritical regime $0 < \gamma < 1$, $p > 1 / \gamma$, $T > 0$, every continuous
function $w \in C([0, T]; X) \cap {}_0 H_p^\gamma((0, T); X)$ on a complex Hilbert space $X$
vanishes at $t = 0$. -/
theorem apply_zero_eq_zero_of_memZeroTraceBesselPotential
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {γ p T : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hp : 1 / γ < p) (hT : 0 < T)
    {w : ℝ → X}
    (hw : @MemZeroTraceBesselPotential X _ _ _ γ (ENNReal.ofReal p)
      ⟨ENNReal.ofReal_one.symm.trans_le
        (ENNReal.ofReal_le_ofReal ((one_lt_one_div hγ0 hγ1).trans hp).le)⟩ T w)
    (hw_cont : ContinuousOn w (Icc 0 T)) :
    w 0 = 0 :=
  ((exists_continuousOn_zero_at_zero_of_memZeroTraceBesselPotential hγ0 hγ1 hp hT hw).2.2.2
    hw_cont).2

end ZacherCharacterization

end PaperLib.MeasureTheory
