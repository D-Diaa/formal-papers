module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import PaperLib.Analysis.PDE.ChannelStokes.StripPoincareBase
public import PaperLib.Analysis.PDE.ChannelStokes.StripSobolev
public import PaperLib.Analysis.PDE.ChannelStokes.StripSpaces

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.Analysis.Sobolev.Wkp.Translation

/-!
# Smooth Interval Cutoffs, Slice Adjoint Integral Operators, and Zero-Trace Criteria

This module provides general smooth plateau cutoffs on real intervals, Fubini and one-dimensional
Cauchy–Schwarz / triangle-adjoint / zero-flux integration-by-parts identities on arbitrary
intervals, weak-derivative coordinate and integration-by-parts identities on open planar domains,
a zero-wall-trace criterion via global $W^{1,2}(\mathbb{R}^2)$ extension on arbitrary finite
channel slices $S_{a, b} = (a, b) \times (-1, 1)$, and the bounded vertical adjoint integral
operator on $L^2(S_{a, b})$.

## Main declarations

* `PaperLib.Analysis.PDE.ChannelStokes.intervalCutoff`: smooth plateau cutoff equal to $1$ on
  $[a, b]$ and supported in $[c, d]$ whenever $c < a$ and $b < d$, with uniform $C^N$ bounds
  `exists_intervalCutoff_iteratedDeriv_bound`.
* `PaperLib.Analysis.PDE.ChannelStokes.sq_intervalIntegral_abs_le`,
  `PaperLib.Analysis.PDE.ChannelStokes.intervalIntegral_mul_primitive_eq_adjoint`,
  `PaperLib.Analysis.PDE.ChannelStokes.intervalIntegral_deriv_mul_zeroFlux_primitive`:
  one-dimensional Cauchy–Schwarz, triangle Fubini, and zero-flux integration-by-parts identities
  on arbitrary intervals $a \le b$.
* `PaperLib.Analysis.PDE.ChannelStokes.integral_hasWeakLineDerivOn_mul_wkp0`,
  `PaperLib.Analysis.PDE.ChannelStokes.hasWeakFDerivOn_of_coords_open`,
  `PaperLib.Analysis.PDE.ChannelStokes.wkp_gradient_coords_ae_open`:
  weak directional integration by parts against $W_0^{1,2}(\Omega)$ and coordinate
  characterization of weak gradients on arbitrary open sets $\Omega \subseteq \mathbb{R}^2$.
* `PaperLib.Analysis.PDE.ChannelStokes.mem_wkp0_channelSlice_of_extend_top`: zero-wall-trace
  criterion via global $W^{1,2}(\mathbb{R}^2)$ extension vanishing outside $[c, d] \times (-1, 1)$
  for $[c, d] \subset (a, b)$.
* `PaperLib.Analysis.PDE.ChannelStokes.vertAdjointSliceL`: bounded vertical adjoint integral
  operator $(T^* h)(x, s) = \int_s^1 h(x, y)\,dy$ on $L^2(S_{a, b})$ with $\|T^* h\| \le 2 \|h\|$
  (`norm_vertAdjointSliceL_le`) and adjoint pairing identity `inner_vertAdjointSliceL_eq`.
-/

public section

noncomputable section

open _root_.MeasureTheory _root_.Topology _root_.TopologicalSpace _root_.Filter _root_.Set
  _root_.Function _root_.TauCeti _root_.TauCeti.PDE.ChannelStokes
open scoped _root_.ContDiff _root_.Distributions _root_.InnerProductSpace

namespace PaperLib.Analysis.PDE.ChannelStokes

/-! ### Section 1: Finite Measures, Smooth Interval Cutoff, and 1D/Slice Fubini Helpers -/

section CutoffAndFubini

/-- Restricted 1D Lebesgue measure on any open interval `(a, b)` is finite. -/
theorem isFiniteMeasure_restrict_Ioo (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

/-- Restricted 2D Lebesgue measure on any finite channel slice `S_{a,b} = (a, b) × (-1, 1)` is
finite. -/
theorem isFiniteMeasure_channelSlice (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact (isBounded_channelSlice a b).measure_lt_top

/-- Smooth plateau cutoff on `ℝ` equal to `1` on `[a, b]` and vanishing outside `(c, d)` whenever
`c < a` and `b < d`, constructed from `Real.smoothTransition`. -/
def intervalCutoff (c a b d x : ℝ) : ℝ :=
  Real.smoothTransition ((x - c) / (a - c)) * Real.smoothTransition ((d - x) / (d - b))

theorem intervalCutoff_def (c a b d x : ℝ) :
    intervalCutoff c a b d x =
      Real.smoothTransition ((x - c) / (a - c)) * Real.smoothTransition ((d - x) / (d - b)) := by
  rfl

@[fun_prop]
theorem contDiff_intervalCutoff (c a b d : ℝ) : ContDiff ℝ ∞ (intervalCutoff c a b d) := by
  unfold intervalCutoff; fun_prop

theorem intervalCutoff_nonneg (c a b d x : ℝ) : 0 ≤ intervalCutoff c a b d x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem intervalCutoff_le_one (c a b d x : ℝ) : intervalCutoff c a b d x ≤ 1 := by
  calc intervalCutoff c a b d x
      ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem intervalCutoff_eq_one {c a b d x : ℝ} (hca : c < a) (hbd : b < d)
    (hx1 : a ≤ x) (hx2 : x ≤ b) : intervalCutoff c a b d x = 1 := by
  rw [intervalCutoff_def,
    Real.smoothTransition.one_of_one_le (by rw [one_le_div (by linarith)]; linarith),
    Real.smoothTransition.one_of_one_le (by rw [one_le_div (by linarith)]; linarith), one_mul]

theorem intervalCutoff_eq_zero_of_le {c a b d x : ℝ} (hca : c < a) (hx : x ≤ c) :
    intervalCutoff c a b d x = 0 := by
  have hz : Real.smoothTransition ((x - c) / (a - c)) = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  rw [intervalCutoff_def, hz, zero_mul]

theorem intervalCutoff_eq_zero_of_ge {c a b d x : ℝ} (hbd : b < d) (hx : d ≤ x) :
    intervalCutoff c a b d x = 0 := by
  have hz : Real.smoothTransition ((d - x) / (d - b)) = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  rw [intervalCutoff_def, hz, mul_zero]

theorem support_intervalCutoff_subset {c a b d : ℝ} (hca : c < a) (hbd : b < d) :
    Function.support (intervalCutoff c a b d) ⊆ Ioo c d := by
  intro x hx
  refine ⟨?_, ?_⟩
  · by_contra h; exact hx (intervalCutoff_eq_zero_of_le hca (le_of_not_gt h))
  · by_contra h; exact hx (intervalCutoff_eq_zero_of_ge hbd (le_of_not_gt h))

theorem hasCompactSupport_intervalCutoff {c a b d : ℝ} (hca : c < a) (hbd : b < d) :
    HasCompactSupport (intervalCutoff c a b d) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((support_intervalCutoff_subset hca hbd).trans Ioo_subset_Icc_self)

theorem tsupport_intervalCutoff_subset {c a b d : ℝ} (hca : c < a) (hbd : b < d) :
    tsupport (intervalCutoff c a b d) ⊆ Icc c d :=
  closure_minimal ((support_intervalCutoff_subset hca hbd).trans Ioo_subset_Icc_self) isClosed_Icc

theorem contDiff_iteratedDeriv_intervalCutoff (c a b d : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n (intervalCutoff c a b d)) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using contDiff_intervalCutoff c a b d
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.1 ih).2

theorem hasCompactSupport_iteratedDeriv_intervalCutoff {c a b d : ℝ} (hca : c < a) (hbd : b < d)
    (n : ℕ) : HasCompactSupport (iteratedDeriv n (intervalCutoff c a b d)) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hasCompactSupport_intervalCutoff hca hbd
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

theorem tsupport_iteratedDeriv_intervalCutoff_subset {c a b d : ℝ} (hca : c < a) (hbd : b < d)
    (n : ℕ) : tsupport (iteratedDeriv n (intervalCutoff c a b d)) ⊆ Icc c d := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using tsupport_intervalCutoff_subset hca hbd
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact (tsupport_deriv_subset (f := iteratedDeriv n (intervalCutoff c a b d))).trans ih

theorem iteratedDeriv_intervalCutoff_eq_zero_on {c a b d x : ℝ} (hca : c < a) (hbd : b < d)
    (hx1 : a < x) (hx2 : x < b) {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n (intervalCutoff c a b d) x = 0 := by
  induction n generalizing x with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [iteratedDeriv_one]
      have hev : intervalCutoff c a b d =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hx1 hx2] with t ht
        exact intervalCutoff_eq_one hca hbd ht.1.le ht.2.le
      rw [hev.deriv_eq, deriv_const]
    | succ m =>
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv (m + 1) (intervalCutoff c a b d) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hx1 hx2] with t ht
        exact ih ht.1 ht.2 (Nat.succ_pos m)
      rw [hev.deriv_eq, deriv_const]

/-- Uniform `C^N` bound for `intervalCutoff c a b d` and all its derivatives up to order `N`
on `ℝ`. -/
theorem exists_intervalCutoff_iteratedDeriv_bound {c a b d : ℝ} (hca : c < a) (hbd : b < d)
    (N : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ n ≤ N, ∀ x : ℝ,
      |iteratedDeriv n (intervalCutoff c a b d) x| ≤ M := by
  induction N with
  | zero =>
    obtain ⟨M0, hM0⟩ := (hasCompactSupport_intervalCutoff hca hbd).exists_bound_of_continuous
      (contDiff_intervalCutoff c a b d).continuous
    refine ⟨max 1 M0, by positivity, fun n hn x ↦ ?_⟩
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst hn0
    rw [iteratedDeriv_zero]
    exact (by simpa only [Real.norm_eq_abs] using hM0 x :
      |intervalCutoff c a b d x| ≤ M0).trans (le_max_right _ _)
  | succ k ih =>
    obtain ⟨M, hM_pos, hM⟩ := ih
    obtain ⟨M', hM'⟩ :=
      (hasCompactSupport_iteratedDeriv_intervalCutoff hca hbd (k + 1)).exists_bound_of_continuous
        (contDiff_iteratedDeriv_intervalCutoff c a b d (k + 1)).continuous
    refine ⟨max M M', lt_of_lt_of_le hM_pos (le_max_left _ _), fun n hn x ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le hn with rfl | hlt
    · exact (by simpa only [Real.norm_eq_abs] using hM' x :
        |iteratedDeriv (k + 1) (intervalCutoff c a b d) x| ≤ M').trans (le_max_right _ _)
    · exact (hM n (Nat.lt_succ_iff.1 hlt) x).trans (le_max_left _ _)

/-- Measure-preserving identification `(Ioo a b) × (-1, 1) ≃ channelSlice a b`. -/
theorem mpProdSlice (a b : ℝ) :
    MeasurePreserving prodToStripEquiv
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo (-1 : ℝ) 1)))
      (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hbase : MeasurePreserving prodToStripEquiv (volume.prod volume) volume := by
    have h1 : MeasurePreserving
        ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ∘ MeasurableEquiv.finTwoArrow.symm)
        (volume.prod volume) volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
        (volume_preserving_finTwoArrow ℝ).symm
    have hfun : ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ∘ MeasurableEquiv.finTwoArrow.symm) =
        (prodToStripEquiv : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) := by
      ext ⟨x, y⟩ i
      rw [Function.comp_apply, prodToStripEquiv_apply]
      fin_cases i <;> simp [pt2D_def]
    exact hfun ▸ h1
  have hpre : prodToStripEquiv ⁻¹' (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))) =
      Ioo a b ×ˢ Ioo (-1 : ℝ) 1 := by
    ext ⟨x, y⟩; simp [prodToStripEquiv_apply, mem_channelSlice_iff, mem_prod, and_assoc]
  rw [Measure.prod_restrict]
  simpa only [hpre] using hbase.restrict_preimage (measurableSet_channelSlice a b)

private theorem prodToStripEquiv_symm_fst (p : EuclideanSpace ℝ (Fin 2)) :
    (prodToStripEquiv.symm p).1 = p 0 := by
  have hp := prodToStripEquiv_apply (prodToStripEquiv.symm p)
  rw [prodToStripEquiv.apply_symm_apply] at hp
  simpa [pt2D_zero] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hp.symm

private theorem prodToStripEquiv_symm_snd (p : EuclideanSpace ℝ (Fin 2)) :
    (prodToStripEquiv.symm p).2 = p 1 := by
  have hp := prodToStripEquiv_apply (prodToStripEquiv.symm p)
  rw [prodToStripEquiv.apply_symm_apply] at hp
  simpa [pt2D_one] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hp.symm

theorem integral_slice_eq_iterated {a b : ℝ} (hab : a ≤ b)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : Integrable h (volume.restrict (channelSlice a b : Set _))) :
    ∫ p in (channelSlice a b : Set _), h p =
      ∫ x in a..b, ∫ y in (-1 : ℝ)..1, h (pt2D x y) := by
  have hmp := mpProdSlice a b
  have hprod : Integrable (fun q : ℝ × ℝ ↦ h (pt2D q.1 q.2))
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
    simpa only [Function.comp_def, prodToStripEquiv_apply] using
      hmp.integrable_comp_of_integrable hh
  rw [← hmp.integral_comp']
  have hfun : (fun q : ℝ × ℝ ↦ h (prodToStripEquiv q)) = fun q ↦ h (pt2D q.1 q.2) :=
    funext fun q ↦ by rw [prodToStripEquiv_apply]
  change ∫ q, h (prodToStripEquiv q)
    ∂((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) = _
  rw [hfun, integral_prod _ hprod, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo]

/-- Vertical fibers of an `L²(S_{a,b})` function belong to `L²(-1, 1)` for a.e. `x ∈ (a, b)`. -/
theorem fiber_memLp_channelSlice (a b : ℝ) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : MemLp g 2 (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∀ᵐ x : ℝ ∂volume.restrict (Ioo a b),
      MemLp (fun y ↦ g (pt2D x y)) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  let μY : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
  have hmp := mpProdSlice a b
  have hcomp_sq : Integrable (fun q : ℝ × ℝ ↦ ‖g (pt2D q.1 q.2)‖ ^ 2)
      ((volume.restrict (Ioo a b)).prod μY) := by
    simpa only [Function.comp_def, prodToStripEquiv_apply] using
      hmp.integrable_comp_of_integrable (hg.integrable_norm_pow two_ne_zero)
  have hg_sm : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ g (pt2D q.1 q.2))
      ((volume.restrict (Ioo a b)).prod μY) := by
    simpa only [Function.comp_def, prodToStripEquiv_apply] using
      hg.aestronglyMeasurable.comp_measurePreserving hmp
  let g_mk : ℝ × ℝ → ℝ := hg_sm.mk _
  have hg_mk_meas : StronglyMeasurable g_mk := hg_sm.stronglyMeasurable_mk
  have hg_fib_ae : ∀ᵐ x : ℝ ∂volume.restrict (Ioo a b),
      (fun y ↦ g (pt2D x y)) =ᵐ[μY] fun y ↦ g_mk (x, y) :=
    Measure.ae_ae_of_ae_prod hg_sm.ae_eq_mk
  filter_upwards [hg_fib_ae, hcomp_sq.prod_right_ae] with x hfib hint_sq
  have hsm : AEStronglyMeasurable (fun y ↦ g (pt2D x y)) μY :=
    (hg_mk_meas.comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr hfib.symm
  exact memLp_two_iff_integrable_sq hsm |>.2 <| by
    simpa only [Real.norm_eq_abs, sq_abs] using hint_sq

/-- Cauchy–Schwarz bound `(∫_a^b |f(y)| dy)² ≤ (b - a) * ∫_a^b f(y)² dy` for `f ∈ L²(a, b)`
with `a ≤ b`. -/
theorem sq_intervalIntegral_abs_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) :
    (∫ y in a..b, |f y|) ^ 2 ≤ (b - a) * ∫ y in a..b, (f y) ^ 2 := by
  let μI : Measure ℝ := volume.restrict (Ioo a b)
  have : IsFiniteMeasure μI := isFiniteMeasure_restrict_Ioo a b
  let O : Lp ℝ 2 μI := (memLp_const (1 : ℝ)).toLp _
  let F : Lp ℝ 2 μI := hf.abs.toLp _
  have hinner : ‖⟪O, F⟫_ℝ‖ ≤ ‖O‖ * ‖F‖ := norm_inner_le_norm O F
  have hlhs : ⟪O, F⟫_ℝ = ∫ y in a..b, |f y| := by
    rw [L2.inner_def, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp, hf.abs.coeFn_toLp] with y h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2, mul_one]; rfl
  have hO_sq : ‖O‖ ^ 2 = b - a := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have heq : ∫ y, ⟪O y, O y⟫_ℝ ∂μI = ∫ _ in Ioo a b, (1 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with y hy
      rw [RCLike.inner_apply, conj_trivial, hy, mul_one]
    rw [heq, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]
  have hF_sq : ‖F‖ ^ 2 = ∫ y in a..b, (f y) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,
      intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hf.abs.coeFn_toLp] with y hy
    rw [RCLike.inner_apply, conj_trivial, hy, ← sq, Pi.abs_apply, sq_abs]
  have hI_nn : 0 ≤ ∫ y in a..b, |f y| :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ abs_nonneg _
  have hle : ∫ y in a..b, |f y| ≤ ‖O‖ * ‖F‖ :=
    (le_abs_self _).trans (by rw [← hlhs]; simpa only [Real.norm_eq_abs] using hinner)
  have hsq := pow_le_pow_left₀ hI_nn hle 2
  rw [mul_pow, hO_sq, hF_sq] at hsq
  exact hsq

/-- One-dimensional triangle Fubini identity on `(a, b)` for `a ≤ b`:
`∫_a^b h(y) (∫_a^y g(s) ds) dy = ∫_a^b (∫_s^b h(y) dy) g(s) ds`. -/
theorem intervalIntegral_mul_primitive_eq_adjoint {a b : ℝ} (hab : a ≤ b) {h g : ℝ → ℝ}
    (hh : IntegrableOn h (Ioo a b) volume)
    (hg : IntegrableOn g (Ioo a b) volume) :
    ∫ y in a..b, h y * (∫ s in a..y, g s) =
      ∫ s in a..b, (∫ y in s..b, h y) * g s := by
  let μI : Measure ℝ := volume.restrict (Ioo a b)
  let F : ℝ × ℝ → ℝ := fun q ↦ if q.2 < q.1 then h q.1 * g q.2 else 0
  have hF_int : Integrable F (μI.prod μI) := by
    have hprod : Integrable (fun q : ℝ × ℝ ↦ h q.1 * g q.2) (μI.prod μI) :=
      hh.mul_prod hg
    refine hprod.indicator (measurableSet_lt measurable_snd measurable_fst) |>.congr
      (.of_forall fun q ↦ ?_)
    by_cases hlt : q.2 < q.1 <;> simp [F, hlt]
  have hL : ∫ q, F q ∂(μI.prod μI) =
      ∫ y in a..b, h y * (∫ s in a..y, g s) := by
    rw [integral_prod _ hF_int, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hsub : Ioo a y ⊆ Ioo a b := Ioo_subset_Ioo_right hy.2.le
    rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul, ← Measure.restrict_restrict_of_subset hsub]
    have hRHS : ∫ s in Ioo a y, h y * g s ∂μI =
        ∫ s in Ioo a b, (Ioo a y).indicator (fun s ↦ h y * g s) s :=
      (MeasureTheory.integral_indicator (measurableSet_Ioo (a := a) (b := y))).symm
    rw [hRHS]
    refine setIntegral_congr_fun (measurableSet_Ioo (a := a) (b := b)) fun s hs ↦ ?_
    dsimp only [F]
    by_cases hlt : s < y
    · have hmem : s ∈ Ioo a y := ⟨hs.1, hlt⟩
      rw [indicator_of_mem hmem]; simp only [hlt, ↓reduceIte]
    · have hnmem : s ∉ Ioo a y := fun hm ↦ hlt hm.2
      rw [indicator_of_notMem hnmem]; simp only [hlt, ↓reduceIte]
  have hR : ∫ q, F q ∂(μI.prod μI) =
      ∫ s in a..b, (∫ y in s..b, h y) * g s := by
    rw [integral_prod_symm _ hF_int,
      intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hsub : Ioo s b ⊆ Ioo a b := Ioo_subset_Ioo_left hs.1.le
    rw [intervalIntegral.integral_of_le hs.2.le, integral_Ioc_eq_integral_Ioo,
      ← integral_mul_const, ← Measure.restrict_restrict_of_subset hsub]
    have hRHS : ∫ y in Ioo s b, h y * g s ∂μI =
        ∫ y in Ioo a b, (Ioo s b).indicator (fun y ↦ h y * g s) y :=
      (MeasureTheory.integral_indicator (measurableSet_Ioo (a := s) (b := b))).symm
    rw [hRHS]
    refine setIntegral_congr_fun (measurableSet_Ioo (a := a) (b := b)) fun y hy ↦ ?_
    dsimp only [F]
    by_cases hlt : s < y
    · have hmem : y ∈ Ioo s b := ⟨hlt, hy.2⟩
      rw [indicator_of_mem hmem]; simp only [hlt, ↓reduceIte]
    · have hnmem : y ∉ Ioo s b := fun hm ↦ hlt hm.1
      rw [indicator_of_notMem hnmem]; simp only [hlt, ↓reduceIte]
  rw [← hL, hR]

/-- Integration by parts on `(a, b)` against a zero-integral primitive: no boundary vanishing is
assumed on `f`, because `∫_a^b g = 0` makes the primitive vanish at both endpoints `a` and `b`. -/
theorem intervalIntegral_deriv_mul_zeroFlux_primitive {a b : ℝ} (hab : a ≤ b) {f f' g : ℝ → ℝ}
    (hf' : ContinuousOn f' (Icc a b))
    (hderiv : ∀ y ∈ Icc a b, HasDerivAt f (f' y) y)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hzero : ∫ s in a..b, g s = 0) :
    ∫ y in a..b, f' y * (∫ s in a..y, g s) =
      -∫ s in a..b, f s * g s := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict_Ioo a b
  have hf'_int : IntegrableOn f' (Ioo a b) volume :=
    (hf'.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [intervalIntegral_mul_primitive_eq_adjoint hab hf'_int hg]
  have hftc (s : ℝ) (hs : s ∈ Ioo a b) : ∫ y in s..b, f' y = f b - f s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ hderiv y (by
        rw [uIcc_of_le hs.2.le] at hy
        exact ⟨hs.1.le.trans hy.1, hy.2⟩))
      ((hf'.mono (Icc_subset_Icc_left hs.1.le)).intervalIntegrable_of_Icc hs.2.le)
  have h1 : ∫ s in a..b, (∫ y in s..b, f' y) * g s =
      ∫ s in a..b, (f b * g s - f s * g s) := by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [hftc s hs, sub_mul]
  have hf_cont : ContinuousOn f (Icc a b) := fun y hy ↦
    (hderiv y hy).continuousAt.continuousWithinAt
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  have hfg_int : IntervalIntegrable (fun s ↦ f s * g s) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    refine hg.bdd_mul (c := max Mf 0)
      (hf_cont.aestronglyMeasurable isClosed_Icc.measurableSet |>.mono_measure
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (hMf s (Ioo_subset_Icc_self hs)).trans (le_max_left _ _)
  have hfb_int : IntervalIntegrable (fun s ↦ f b * g s) volume a b :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hg).const_mul _
  rw [h1, intervalIntegral.integral_sub hfb_int hfg_int, intervalIntegral.integral_const_mul,
    hzero, mul_zero, zero_sub]

/-- Integration by parts on any planar open set `Ω` between an `L²`-valued weak-differentiable
function `H` and any `u ∈ wkp0Submodule volume Ω 2 1`. -/
theorem integral_hasWeakLineDerivOn_mul_wkp0 {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {ξ : EuclideanSpace ℝ (Fin 2)} {H Hξ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH_mem : MemLp H 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (hHξ_mem : MemLp Hξ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (hweak : HasWeakLineDerivOn volume Ω H Hξ ξ)
    {u : Wkp volume Ω 2 1} (hu : u ∈ wkp0Submodule volume Ω 2 1) :
    ∫ p in (Ω : Set (EuclideanSpace ℝ (Fin 2))), H p * (wkpLineDerivL ξ 0 u : _ → ℝ) p =
      -∫ p in (Ω : Set (EuclideanSpace ℝ (Fin 2))), Hξ p * (Wkp.value 1 u : _ → ℝ) p := by
  let μΩ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  let HLp : Lp ℝ 2 μΩ := hH_mem.toLp H
  let HξLp : Lp ℝ 2 μΩ := hHξ_mem.toLp Hξ
  have hcL : Continuous fun z : Wkp volume Ω 2 1 ↦ ⟪HLp, wkpLineDerivL ξ 0 z⟫_ℝ :=
    (innerSL ℝ HLp).continuous.comp (wkpLineDerivL ξ 0).continuous
  have hcR : Continuous fun z : Wkp volume Ω 2 1 ↦ -⟪HξLp, Wkp.valueL 1 z⟫_ℝ :=
    ((innerSL ℝ HξLp).continuous.comp (Wkp.valueL 1).continuous).neg
  have hinner : ⟪HLp, wkpLineDerivL ξ 0 u⟫_ℝ = -⟪HξLp, Wkp.valueL 1 u⟫_ℝ := by
    refine wkp0Submodule_subset_of_isClosed 1 (isClosed_eq hcL hcR) (fun ψ ↦ ?_) hu
    rw [mem_ofPred_eq, Wkp.valueL_apply]
    simp only [L2.inner_def, RCLike.inner_apply, conj_trivial]
    have hψ := hweak.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    let dψ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ ξ ψ
    have hd_ae :
        (wkpLineDerivL ξ 0 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ) : _ → ℝ)
          =ᵐ[μΩ] (dψ : _ → ℝ) := by
      rw [wkpLineDerivL_ofTestFunctionₗ]
      have h0 := Wkp.value_ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 0 dψ
      rw [Wkp.value_zero] at h0
      rw [h0]; exact testFunctionLp_apply_ae 2 dψ
    have hv_ae : (Wkp.value 1 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ) : _ → ℝ)
        =ᵐ[μΩ] (ψ : _ → ℝ) := by
      rw [Wkp.value_ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ]
      exact testFunctionLp_apply_ae 2 ψ
    have hL : ∫ p in (Ω : Set _),
        wkpLineDerivL ξ 0 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ) p * HLp p =
        ∫ p, lineDeriv ℝ (ψ : _ → ℝ) p ξ • H p := by
      have h1 : ∫ p in (Ω : Set _),
          wkpLineDerivL ξ 0 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ) p * HLp p =
          ∫ p in (Ω : Set _), lineDeriv ℝ (ψ : _ → ℝ) p ξ • H p := by
        refine integral_congr_ae ?_
        filter_upwards [hd_ae, hH_mem.coeFn_toLp] with p h1 h2
        rw [h1, h2, smul_eq_mul]
        simp only [dψ, TestFunction.coe_lineDerivCLM]
      rw [h1]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
        have hz : (dψ : _ → ℝ) p = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hp (dψ.tsupport_subset hm)
        have hld : lineDeriv ℝ (ψ : _ → ℝ) p ξ = 0 := by
          simpa only [dψ, TestFunction.coe_lineDerivCLM] using hz
        rw [hld, zero_smul]
    have hR : ∫ p in (Ω : Set _),
        Wkp.value 1 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ) p * HξLp p =
        ∫ p, (ψ : _ → ℝ) p • Hξ p := by
      have h1 : ∫ p in (Ω : Set _),
          Wkp.value 1 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ) p * HξLp p =
          ∫ p in (Ω : Set _), (ψ : _ → ℝ) p • Hξ p := by
        refine integral_congr_ae ?_
        filter_upwards [hv_ae, hHξ_mem.coeFn_toLp] with p h1 h2
        rw [h1, h2, smul_eq_mul]
      rw [h1]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
        have hz : (ψ : _ → ℝ) p = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hp (ψ.tsupport_subset hm)
        rw [hz, zero_smul]
    rw [hL, hR, hψ]
  rw [Wkp.valueL_apply, L2.inner_def, L2.inner_def] at hinner
  have hL_eq : ∫ p in (Ω : Set _), H p * (wkpLineDerivL ξ 0 u : _ → ℝ) p =
      ∫ p in (Ω : Set _), ⟪HLp p, (wkpLineDerivL ξ 0 u : _ → ℝ) p⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [hH_mem.coeFn_toLp] with p hp
    rw [RCLike.inner_apply, conj_trivial, hp, mul_comm]
  have hR_eq : ∫ p in (Ω : Set _), Hξ p * (Wkp.value 1 u : _ → ℝ) p =
      ∫ p in (Ω : Set _), ⟪HξLp p, (Wkp.value 1 u : _ → ℝ) p⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [hHξ_mem.coeFn_toLp] with p hp
    rw [RCLike.inner_apply, conj_trivial, hp, mul_comm]
  rw [hL_eq, hR_eq, hinner]

theorem hasWeakFDerivOn_of_coords_open {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {f gx gy : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hx : HasWeakLineDerivOn volume Ω f gx eX)
    (hy : HasWeakLineDerivOn volume Ω f gy eY) :
    HasWeakFDerivOn volume Ω f (fun p ↦ innerSL ℝ (pt2D (gx p) (gy p))) := by
  refine hasWeakFDerivOn_iff.2 fun ξ ↦ ?_
  have hξ : ξ = ξ 0 • eX + ξ 1 • eY := by
    ext i; fin_cases i <;> simp [eX_zero, eX_one, eY_zero, eY_one]
  have hcomb : HasWeakLineDerivOn volume Ω f
      (fun p ↦ ξ 0 • gx p + ξ 1 • gy p) (ξ 0 • eX + ξ 1 • eY) :=
    (hx.smul_direction (ξ 0)).add_direction (hy.smul_direction (ξ 1))
  rw [← hξ] at hcomb
  refine hcomb.congr_ae_deriv (.of_forall fun p ↦ ?_)
  dsimp only
  rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, pt2D_zero, pt2D_one, smul_eq_mul]

theorem wkp_gradient_coords_ae_open {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : Wkp volume Ω 2 1) :
    ((partXL 0 u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun p ↦ (W1p.gradient u p) 0) ∧
    ((partYL 0 u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun p ↦ (W1p.gradient u p) 1) := by
  have h0 : HasWeakLineDerivOn volume Ω (Wkp.value 1 u) (fun p ↦ (W1p.gradient u p) 0) eX := by
    rw [Wkp.value_one]
    refine ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn eX).congr_ae_deriv (.of_forall fun p ↦ ?_)
    dsimp only
    rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [RCLike.inner_apply, conj_trivial, eX_zero, eX_one]
  have h1 : HasWeakLineDerivOn volume Ω (Wkp.value 1 u) (fun p ↦ (W1p.gradient u p) 1) eY := by
    rw [Wkp.value_one]
    refine ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn eY).congr_ae_deriv (.of_forall fun p ↦ ?_)
    dsimp only
    rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [RCLike.inner_apply, conj_trivial, eY_zero, eY_one]
  refine ⟨?_, ?_⟩
  · have hx := hasWeakLineDerivOn_wkpLineDerivL eX 0 u
    rw [Wkp.value_zero, ← partXL_def] at hx
    exact hx.ae_eq h0
  · have hy := hasWeakLineDerivOn_wkpLineDerivL eY 0 u
    rw [Wkp.value_zero, ← partYL_def] at hy
    exact hy.ae_eq h1

end CutoffAndFubini

/-! ### Section 2: Zero-Wall-Trace Extension Criterion on `S_{a,b}` -/

section ZeroTraceExtension

/-- Zero-wall-trace criterion via zero extension to `ℝ²`: if `u ∈ W^{1,2}(S_{a,b})` admits a
global extension `uTop ∈ W^{1,2}(ℝ²)` vanishing a.e. outside `[c, d] × (-1, 1)` for a compact
subinterval `[c, d] ⊂ (a, b)`, then `u ∈ wkp0Submodule volume (channelSlice a b) 2 1`. -/
theorem mem_wkp0_channelSlice_of_extend_top {a b c d : ℝ} (hc : a < c) (hd : d < b)
    {u : Wkp volume (channelSlice a b) 2 1} {uTop : Wkp volume ⊤ 2 1}
    (hres : Wkp.restrictL (le_top : channelSlice a b ≤ ⊤) 1 uTop = u)
    (hsupp : ∀ᵐ p : EuclideanSpace ℝ (Fin 2) ∂volume,
      (p 0 < c ∨ d < p 0 ∨ p 1 ≤ -1 ∨ 1 ≤ p 1) → Wkp.value 1 uTop p = 0) :
    u ∈ wkp0Submodule volume (channelSlice a b) 2 1 := by
  let S : Opens (EuclideanSpace ℝ (Fin 2)) := channelSlice a b
  let μTop : Measure (EuclideanSpace ℝ (Fin 2)) :=
    volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))
  have hμTop_eq : μTop = volume := by
    simp only [μTop, Opens.coe_top, Measure.restrict_univ]
  let ηM : ℝ → ℝ := fun y ↦ Real.smoothTransition (1 - 2 * y)
  let ηP : ℝ → ℝ := fun y ↦ 1 - ηM y
  have hηM_cd : ContDiff ℝ ∞ ηM :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hηP_cd : ContDiff ℝ ∞ ηP := contDiff_const.sub hηM_cd
  have hmul_top (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hbd0 : ∃ M0 : ℝ, ∀ y : ℝ, |η y| ≤ M0)
      (hbd1 : ∃ M1 : ℝ, ∀ y : ℝ, |deriv η y| ≤ M1) :
      ∃ w : Wkp volume ⊤ 2 1,
        (Wkp.value 1 w : _ → ℝ) =ᵐ[volume] fun p ↦ η (p 1) * Wkp.value 1 uTop p := by
    obtain ⟨M0, hM0⟩ := hbd0
    obtain ⟨M1, hM1⟩ := hbd1
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ η (p 1)
    have hg_cd : ContDiff ℝ ∞ g :=
      hη.comp (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    have hval_mem : MemLp (fun p ↦ g p * Wkp.value 1 uTop p) 2 μTop := by
      have h1 : MemLp (Wkp.value 1 uTop) 2 μTop := Lp.memLp (Wkp.value 1 uTop)
      refine (h1.norm.const_mul (max M0 0)).mono
        (hg_cd.continuous.aestronglyMeasurable.mul h1.aestronglyMeasurable)
        (.of_forall fun p ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs,
        Real.norm_of_nonneg (mul_nonneg (le_max_right M0 0) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right ((hM0 (p 1)).trans (le_max_left _ _)) (norm_nonneg _)
    have hgrad_mem : MemLp (fun p ↦ g p • W1p.gradient uTop p +
          Wkp.value 1 uTop p • (deriv η (p 1) • eY)) 2 μTop := by
      have h1 : MemLp (fun p ↦ g p • W1p.gradient uTop p) 2 μTop := by
        have hgr : MemLp (W1p.gradient uTop) 2 μTop := Lp.memLp (W1p.gradient uTop)
        refine (hgr.norm.const_mul (max M0 0)).mono
          (hg_cd.continuous.aestronglyMeasurable.smul hgr.aestronglyMeasurable)
          (.of_forall fun p ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs,
          Real.norm_of_nonneg (mul_nonneg (le_max_right M0 0) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right ((hM0 (p 1)).trans (le_max_left _ _)) (norm_nonneg _)
      have h2 : MemLp (fun p ↦ Wkp.value 1 uTop p • (deriv η (p 1) • eY)) 2 μTop := by
        have heY : ‖eY‖ = 1 := by
          have hsq : ‖eY‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [eY_zero, eY_one]
          nlinarith [norm_nonneg eY]
        have hcd1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ deriv η (p 1) • eY) :=
          ((contDiff_infty_iff_deriv.1 hη).2.continuous.comp
            (EuclideanSpace.proj (1 : Fin 2) :
              EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).smul continuous_const
        have hu1 : MemLp (Wkp.value 1 uTop) 2 μTop := Lp.memLp (Wkp.value 1 uTop)
        refine (hu1.norm.const_mul (max M1 0)).mono
          (hu1.aestronglyMeasurable.smul hcd1.aestronglyMeasurable) (.of_forall fun p ↦ ?_)
        rw [norm_smul, norm_smul, heY, mul_one, mul_comm,
          Real.norm_of_nonneg (mul_nonneg (le_max_right M1 0) (norm_nonneg _)),
          Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hM1 (p 1)).trans (le_max_left _ _)) (abs_nonneg _)
      exact h1.add h2
    have hweak : HasWeakFDerivOn volume ⊤ (hval_mem.toLp _)
        (fun p ↦ innerSL ℝ (hgrad_mem.toLp _ p)) := by
      have hprod := (W1p.hasWeakFDerivOn uTop).contDiff_smul hg_cd
      have hval_ae : (fun x ↦ g x • W1p.value uTop x) =ᵐ[μTop] hval_mem.toLp _ := by
        rw [← Wkp.value_one]
        simpa only [smul_eq_mul] using hval_mem.coeFn_toLp.symm
      refine (hprod.congr_ae hval_ae).congr_ae_deriv ?_
      filter_upwards [hgrad_mem.coeFn_toLp] with p hp
      rw [hp]
      ext ξ
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        innerSL_apply_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        ContinuousLinearMap.smulRight_apply]
      have hfg : fderiv ℝ g p ξ = deriv η (p 1) * ξ 1 := by
        have hd : HasFDerivAt g (deriv η (p 1) •
            (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) p :=
          (hη.differentiable (by simp) (p 1)).hasDerivAt.comp_hasFDerivAt p
            (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
        rw [hd.fderiv]; simp
      have hin : ⟪eY, ξ⟫_ℝ = ξ 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, conj_trivial]
      rw [hfg, hin, ← Wkp.value_one, smul_eq_mul, smul_eq_mul]
      ring
    let w : Wkp volume ⊤ 2 1 := W1p.mk (hval_mem.toLp _) (hgrad_mem.toLp _) hweak
    refine ⟨w, ?_⟩
    have hv : (Wkp.value 1 w : _ → ℝ) =ᵐ[μTop] fun p ↦ g p * Wkp.value 1 uTop p := by
      rw [Wkp.value_one, W1p.value_mk]; exact hval_mem.coeFn_toLp
    rwa [hμTop_eq] at hv
  have hM_bd : (∃ M0, ∀ y, |ηM y| ≤ M0) ∧ (∃ M1, ∀ y, |deriv ηM y| ≤ M1) := by
    refine ⟨⟨1, fun y ↦ by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _⟩, ?_⟩
    have hcs : HasCompactSupport (deriv ηM) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := 1 / 2)) ?_
      intro y hy
      refine ⟨?_, ?_⟩
      · by_contra hlt
        apply hy
        have hev : ηM =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
          filter_upwards [Iio_mem_nhds (lt_of_not_ge hlt)] with t ht
          have ht' : t < 0 := ht
          exact Real.smoothTransition.one_of_one_le (by linarith)
        rw [hev.deriv_eq, deriv_const]
      · by_contra hgt
        apply hy
        have hev : ηM =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds (lt_of_not_ge hgt)] with t ht
          have ht' : (1 / 2 : ℝ) < t := ht
          exact Real.smoothTransition.zero_of_nonpos (by linarith)
        rw [hev.deriv_eq, deriv_const]
    obtain ⟨B, hB⟩ := hcs.exists_bound_of_continuous
      (contDiff_infty_iff_deriv.1 hηM_cd).2.continuous
    exact ⟨B, fun y ↦ by simpa only [Real.norm_eq_abs] using hB y⟩
  have hP_bd : (∃ M0, ∀ y, |ηP y| ≤ M0) ∧ (∃ M1, ∀ y, |deriv ηP y| ≤ M1) := by
    obtain ⟨⟨M0, hM0⟩, ⟨M1, hM1⟩⟩ := hM_bd
    refine ⟨⟨1 + M0, fun y ↦ by
      dsimp only [ηP]
      have h1 : |1 - ηM y| ≤ |1| + |ηM y| := abs_sub 1 (ηM y)
      rw [abs_one] at h1
      linarith [hM0 y]⟩,
      ⟨M1, fun y ↦ by
        have hd : deriv ηP y = -deriv ηM y := by simp [ηP]
        rw [hd, abs_neg]; exact hM1 y⟩⟩
  obtain ⟨uM, huM_ae⟩ := hmul_top ηM hηM_cd hM_bd.1 hM_bd.2
  obtain ⟨uP, huP_ae⟩ := hmul_top ηP hηP_cd hP_bd.1 hP_bd.2
  have hshift_mem (w : Wkp volume ⊤ 2 1) (dir : ℝ)
      (hzero_s : ∀ s : ℝ, 0 < s → s < 1 / 4 →
        ∃ a₁ b₁ : ℝ, -1 < a₁ ∧ b₁ < 1 ∧
          ∀ᵐ p : EuclideanSpace ℝ (Fin 2) ∂volume,
            (p 0 < c ∨ d < p 0 ∨ p 1 < a₁ ∨ b₁ < p 1) →
              Wkp.value 1 (Wkp.translate ((dir * s) • eY) 1 w) p = 0) :
      Wkp.restrictL (le_top : S ≤ ⊤) 1 w ∈ wkp0Submodule volume S 2 1 := by
    have htend : Tendsto (fun n : ℕ ↦ Wkp.restrictL (le_top : S ≤ ⊤) 1
          (Wkp.translate ((dir * (1 / (8 * ((n : ℝ) + 1)))) • eY) 1 w))
        atTop (𝓝 (Wkp.restrictL (le_top : S ≤ ⊤) 1 w)) := by
      have hcont : Continuous fun v : EuclideanSpace ℝ (Fin 2) ↦
          Wkp.restrictL (le_top : S ≤ ⊤) 1 (Wkp.translate v 1 w) :=
        (Wkp.restrictL (mu := volume) (p := 2) (le_top : S ≤ ⊤) 1).continuous.comp
          (Wkp.continuous_translate (by norm_num : (2 : ENNReal) ≠ ⊤) 1 w)
      have harg :
          Tendsto (fun n : ℕ ↦ (dir * (1 / (8 * ((n : ℝ) + 1)))) • eY) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (8 * ((n : ℝ) + 1))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
              (by norm_num : (0 : ℝ) < 8))
        simpa using (h1.const_mul dir).smul_const eY
      simpa only [Function.comp_def, Wkp.translate_zero] using hcont.continuousAt.tendsto.comp harg
    refine (wkp0Submodule volume S 2 1).isClosed.mem_of_tendsto htend
      (Eventually.of_forall fun n ↦ ?_)
    let s : ℝ := 1 / (8 * ((n : ℝ) + 1))
    have hs_pos : 0 < s := by positivity
    have hs_lt : s < 1 / 4 := by
      dsimp only [s]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨a₁, b₁, ha₁, hb₁, hzn⟩ := hzero_s s hs_pos hs_lt
    let δx : ℝ := min ((c - a) / 2) ((b - d) / 2)
    let δy : ℝ := min ((a₁ - (-1)) / 2) ((1 - b₁) / 2)
    have hδx_pos : 0 < δx := lt_min (by linarith) (by linarith)
    have hδy_pos : 0 < δy := lt_min (by linarith) (by linarith)
    let ρx : ℝ → ℝ := intervalCutoff (c - δx) c d (d + δx)
    let ρy : ℝ → ℝ := intervalCutoff (a₁ - δy) a₁ b₁ (b₁ + δy)
    let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ ρx (p 0) * ρy (p 1)
    have hρ_cd : ContDiff ℝ ∞ ρ :=
      ((contDiff_intervalCutoff _ _ _ _).comp (EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).mul
        ((contDiff_intervalCutoff _ _ _ _).comp (EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff)
    have hρ_supp : Function.support ρ ⊆
        {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc (c - δx) (d + δx) ∧
          p 1 ∈ Icc (a₁ - δy) (b₁ + δy)} := by
      intro p hp
      have hpx : p 0 ∈ Function.support ρx := left_ne_zero_of_mul hp
      have hpy : p 1 ∈ Function.support ρy := right_ne_zero_of_mul hp
      exact ⟨Ioo_subset_Icc_self (support_intervalCutoff_subset (by linarith) (by linarith) hpx),
        Ioo_subset_Icc_self (support_intervalCutoff_subset (by linarith) (by linarith) hpy)⟩
    have hbox_closed : IsClosed
        {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc (c - δx) (d + δx) ∧
          p 1 ∈ Icc (a₁ - δy) (b₁ + δy)} :=
      (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).inter
        (isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous)
    have hbox_compact : IsCompact
        {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc (c - δx) (d + δx) ∧
          p 1 ∈ Icc (a₁ - δy) (b₁ + δy)} := by
      refine Metric.isCompact_of_isClosed_isBounded hbox_closed ?_
      refine isBounded_iff_forall_norm_le.2
        ⟨|c - δx| + |d + δx| + |a₁ - δy| + |b₁ + δy| + 1, fun p hp ↦ ?_⟩
      have h0 : |p 0| ≤ |c - δx| + |d + δx| := abs_le.2
        ⟨by linarith [neg_abs_le (c - δx), abs_nonneg (d + δx), hp.1.1],
         by linarith [le_abs_self (d + δx), abs_nonneg (c - δx), hp.1.2]⟩
      have h1 : |p 1| ≤ |a₁ - δy| + |b₁ + δy| := abs_le.2
        ⟨by linarith [neg_abs_le (a₁ - δy), abs_nonneg (b₁ + δy), hp.2.1],
         by linarith [le_abs_self (b₁ + δy), abs_nonneg (a₁ - δy), hp.2.2]⟩
      have hsq : ‖p‖ ^ 2 ≤ (|p 0| + |p 1|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_abs (p 0), sq_abs (p 1), abs_nonneg (p 0), abs_nonneg (p 1)]
      have hle : ‖p‖ ≤ |p 0| + |p 1| := by
        nlinarith [norm_nonneg p, abs_nonneg (p 0), abs_nonneg (p 1)]
      linarith
    have hρ_cs : HasCompactSupport ρ :=
      HasCompactSupport.of_support_subset_isCompact hbox_compact hρ_supp
    have hρ_tsupp : tsupport ρ ⊆ (S : Set _) := by
      refine (closure_minimal hρ_supp hbox_closed).trans fun p hp ↦ ?_
      rw [SetLike.mem_coe, mem_channelSlice_iff]
      have hx1 : a < c - δx := by linarith [min_le_left ((c - a) / 2) ((b - d) / 2)]
      have hx2 : d + δx < b := by linarith [min_le_right ((c - a) / 2) ((b - d) / 2)]
      have hy1 : -1 < a₁ - δy := by linarith [min_le_left ((a₁ - (-1)) / 2) ((1 - b₁) / 2)]
      have hy2 : b₁ + δy < 1 := by linarith [min_le_right ((a₁ - (-1)) / 2) ((1 - b₁) / 2)]
      exact ⟨by linarith [hp.1.1], by linarith [hp.1.2],
        by linarith [hp.2.1], by linarith [hp.2.2]⟩
    set wn := Wkp.restrictL (le_top : S ≤ ⊤) 1 (Wkp.translate ((dir * s) • eY) 1 w)
    obtain ⟨v0, hv0_mem, hv0_ae⟩ := Wkp.exists_mem_wkp0Submodule_value_ae_eq_mul
      (by norm_num : (2 : ENNReal) ≠ ⊤) hρ_cd hρ_cs hρ_tsupp 1 wn
    have heq : wn = v0 := by
      apply Wkp.ext 1; apply Lp.ext
      filter_upwards [hv0_ae,
        Wkp.value_restrictL_ae (le_top : S ≤ ⊤) 1
          (Wkp.translate ((dir * s) • eY) 1 w),
        ae_restrict_of_ae hzn] with p hpv hpr hpz
      rw [hpv]
      by_cases hbad : p 0 < c ∨ d < p 0 ∨ p 1 < a₁ ∨ b₁ < p 1
      · have h0 : Wkp.value 1 wn p = 0 := hpr.trans (hpz hbad)
        rw [h0, mul_zero]
      · push Not at hbad
        have hρ1 : ρ p = 1 := by
          dsimp only [ρ, ρx, ρy]
          rw [intervalCutoff_eq_one (by linarith) (by linarith) hbad.1 hbad.2.1,
            intervalCutoff_eq_one (by linarith) (by linarith) hbad.2.2.1 hbad.2.2.2, one_mul]
        rw [hρ1, one_mul]
    change wn ∈ wkp0Submodule volume S 2 1
    rw [heq]; exact hv0_mem
  have htr_ae (w : Wkp volume ⊤ 2 1) (v : EuclideanSpace ℝ (Fin 2)) :
      (Wkp.value 1 (Wkp.translate v 1 w) : _ → ℝ) =ᵐ[volume]
        fun p ↦ Wkp.value 1 w (p + v) := by
    have h0 : (Wkp.value 1 (Wkp.translate v 1 w) : _ → ℝ) =ᵐ[μTop]
        fun p ↦ Wkp.value 1 w (p + v) := by
      rw [Wkp.value_translate]
      exact Measure.coeFn_translateLp v (Wkp.value 1 w)
    exact Filter.EventuallyEq.filter_mono h0 (by rw [hμTop_eq])
  have hM_mem :
      Wkp.restrictL (le_top : S ≤ ⊤) 1 uM ∈ wkp0Submodule volume S 2 1 := by
    refine hshift_mem uM (-1) fun s hs0 hslt ↦
      ⟨-1 + s, 1 / 2 + s, by linarith, by linarith, ?_⟩
    have hmp : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin 2) ↦ p + (-1 * s) • eY)
        volume volume := measurePreserving_add_right volume ((-1 * s) • eY)
    filter_upwards [htr_ae uM ((-1 * s) • eY), hmp.quasiMeasurePreserving.ae huM_ae,
      hmp.quasiMeasurePreserving.ae hsupp] with p h1 h2 h3 hbad
    rw [h1, h2]
    have hx0 : (p + (-1 * s) • eY) 0 = p 0 := by simp [eY_zero]
    have hy1 : (p + (-1 * s) • eY) 1 = p 1 - s := by simp [eY_one]; ring
    rcases hbad with hlt | hgt | hyl | hyu
    · rw [h3 (Or.inl (by linarith)), mul_zero]
    · rw [h3 (Or.inr (Or.inl (by linarith))), mul_zero]
    · rw [h3 (Or.inr (Or.inr (Or.inl (by linarith)))), mul_zero]
    · have hη0 : ηM (p 1 - s) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [hy1, hη0, zero_mul]
  have hP_mem :
      Wkp.restrictL (le_top : S ≤ ⊤) 1 uP ∈ wkp0Submodule volume S 2 1 := by
    refine hshift_mem uP 1 fun s hs0 hslt ↦ ⟨-s, 1 - s, by linarith, by linarith, ?_⟩
    have hmp : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin 2) ↦ p + (1 * s) • eY)
        volume volume := measurePreserving_add_right volume ((1 * s) • eY)
    filter_upwards [htr_ae uP ((1 * s) • eY), hmp.quasiMeasurePreserving.ae huP_ae,
      hmp.quasiMeasurePreserving.ae hsupp] with p h1 h2 h3 hbad
    rw [h1, h2]
    have hx0 : (p + (1 * s) • eY) 0 = p 0 := by simp [eY_zero]
    have hy1 : (p + (1 * s) • eY) 1 = p 1 + s := by simp [eY_one]
    rcases hbad with hlt | hgt | hyl | hyu
    · rw [h3 (Or.inl (by linarith)), mul_zero]
    · rw [h3 (Or.inr (Or.inl (by linarith))), mul_zero]
    · have hη0 : ηP (p 1 + s) = 0 := by
        dsimp only [ηP, ηM]
        rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
      rw [hy1, hη0, zero_mul]
    · rw [h3 (Or.inr (Or.inr (Or.inr (by linarith)))), mul_zero]
  have hsum : uM + uP = uTop := by
    apply Wkp.ext 1; apply Lp.ext
    have hadd : (Wkp.value 1 (uM + uP) : _ → ℝ) =ᵐ[volume]
        fun p ↦ Wkp.value 1 uM p + Wkp.value 1 uP p := by
      have h : (Wkp.valueL 1 (uM + uP) : _ → ℝ) =ᵐ[μTop]
          fun p ↦ (Wkp.valueL 1 uM : _ → ℝ) p + (Wkp.valueL 1 uP : _ → ℝ) p := by
        rw [map_add]
        exact (Lp.coeFn_add (Wkp.valueL 1 uM) (Wkp.valueL 1 uP)).mono fun p hp ↦ hp
      rw [Wkp.valueL_apply, Wkp.valueL_apply, Wkp.valueL_apply] at h
      exact Filter.EventuallyEq.filter_mono h (by rw [hμTop_eq])
    have hvol : (Wkp.value 1 (uM + uP) : _ → ℝ) =ᵐ[volume] Wkp.value 1 uTop := by
      filter_upwards [hadd, huM_ae, huP_ae] with p h1 h2 h3
      rw [h1, h2, h3, ← add_mul, show ηM (p 1) + ηP (p 1) = 1 from by simp [ηP], one_mul]
    simpa only [Opens.coe_top, Measure.restrict_univ] using hvol
  rw [← hres, ← hsum, map_add]
  exact add_mem hM_mem hP_mem

end ZeroTraceExtension

/-! ### Section 3: Bounded Vertical Adjoint Integral Operator on `L²(S_{a,b})` -/

section VerticalAdjointOperator

/-- Pointwise vertical adjoint integral `(T* h)(p) = ∫_{p 1}^1 h(p 0, y) dy` on
`channelSlice a b`. -/
def vertAdjointFun {a b : ℝ}
    (h : Lp ℝ 2 (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))))
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ y in p 1..1, (h : _ → ℝ) (pt2D (p 0) y)

theorem vertAdjointFun_def {a b : ℝ}
    (h : Lp ℝ 2 (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))))
    (p : EuclideanSpace ℝ (Fin 2)) :
    vertAdjointFun h p = ∫ y in p 1..1, (h : _ → ℝ) (pt2D (p 0) y) := by
  rfl

theorem vertAdjointFun_memLp {a b : ℝ}
    (h : Lp ℝ 2 (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))))) :
    MemLp (vertAdjointFun h) 2
        (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∫ p in (channelSlice a b : Set _), (vertAdjointFun h p) ^ 2 ≤
        4 * ∫ p in (channelSlice a b : Set _), (h p) ^ 2 := by
  by_cases hab : a ≤ b
  · let μS : Measure (EuclideanSpace ℝ (Fin 2)) :=
      volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))
    let μY : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
    have : IsFiniteMeasure μY := isFiniteMeasure_restrict_Ioo (-1) 1
    have : IsFiniteMeasure μS := isFiniteMeasure_channelSlice a b
    have hh_mem : MemLp (h : _ → ℝ) 2 μS := Lp.memLp h
    have hh_fib := fiber_memLp_channelSlice a b hh_mem
    have hh_prod_sm : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ (h : _ → ℝ) (pt2D q.1 q.2))
        ((volume.restrict (Ioo a b)).prod μY) := by
      simpa only [Function.comp_def, prodToStripEquiv_apply] using
        hh_mem.aestronglyMeasurable.comp_measurePreserving (mpProdSlice a b)
    let h_sm : ℝ × ℝ → ℝ := hh_prod_sm.mk _
    have hh_sm_meas : StronglyMeasurable h_sm := hh_prod_sm.stronglyMeasurable_mk
    have hh_sm_fib : ∀ᵐ x : ℝ ∂volume.restrict (Ioo a b),
        (fun y ↦ (h : _ → ℝ) (pt2D x y)) =ᵐ[μY] fun y ↦ h_sm (x, y) :=
      Measure.ae_ae_of_ae_prod hh_prod_sm.ae_eq_mk
    have hT_prod_sm : AEStronglyMeasurable
        (fun q : ℝ × ℝ ↦ ∫ y in q.2..1, (h : _ → ℝ) (pt2D q.1 y))
        ((volume.restrict (Ioo a b)).prod μY) := by
      let F : (ℝ × ℝ) × ℝ → ℝ := fun ⟨q, y⟩ ↦ if q.2 ≤ y then h_sm (q.1, y) else 0
      have hF_meas : StronglyMeasurable F := by
        have hs : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.1.2 ≤ p.2} :=
          measurableSet_le (measurable_snd.comp measurable_fst) measurable_snd
        exact StronglyMeasurable.ite hs
          (hh_sm_meas.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
          stronglyMeasurable_const
      refine (hF_meas.integral_prod_right' (ν := μY)).aestronglyMeasurable.congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh_sm_fib,
        Measure.quasiMeasurePreserving_snd.ae
          (ae_restrict_mem (μ := volume) measurableSet_Ioo)] with q hq hy
      rw [intervalIntegral.integral_of_le hy.2.le, integral_Ioc_eq_integral_Ioo]
      have hsub : Ioo q.2 1 ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo_left hy.1.le
      have heq_int : ∫ y, F (q, y) ∂μY = ∫ y in Ioo q.2 1, h_sm (q.1, y) := by
        rw [← Measure.restrict_restrict_of_subset hsub]
        have hRHS : ∫ y in Ioo q.2 1, h_sm (q.1, y) ∂μY =
            ∫ y, (Ioo q.2 1).indicator (fun y ↦ h_sm (q.1, y)) y ∂μY :=
          (MeasureTheory.integral_indicator (measurableSet_Ioo (a := q.2) (b := 1))).symm
        rw [hRHS]
        refine integral_congr_ae ?_
        have hne_ae : ∀ᵐ y : ℝ ∂volume, y ≠ q.2 := by
          rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,
          ae_restrict_of_ae hne_ae] with y hyy hne
        dsimp only [F]
        have hne' : q.2 ≠ y := Ne.symm hne
        by_cases hlt : q.2 < y
        · have hmem : y ∈ Ioo q.2 1 := ⟨hlt, hyy.2⟩
          rw [indicator_of_mem hmem]
          split_ifs with hle
          · rfl
          · exact absurd hlt.le hle
        · have hnmem : y ∉ Ioo q.2 1 := fun hm ↦ hlt hm.1
          rw [indicator_of_notMem hnmem]
          split_ifs with hle
          · exact absurd (lt_of_le_of_ne hle hne') hlt
          · rfl
      rw [heq_int]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hq.symm)
    have hT_sm : AEStronglyMeasurable (vertAdjointFun h) μS := by
      refine (hT_prod_sm.comp_measurePreserving (mpProdSlice a b).symm).congr
        (.of_forall fun p ↦ ?_)
      simp only [Function.comp_def, prodToStripEquiv_symm_fst, prodToStripEquiv_symm_snd,
        vertAdjointFun]
    have hh_prod_sq : Integrable (fun q : ℝ × ℝ ↦ ((h : _ → ℝ) (pt2D q.1 q.2)) ^ 2)
        ((volume.restrict (Ioo a b)).prod μY) := by
      simpa only [Function.comp_def, prodToStripEquiv_apply, Real.norm_eq_abs, sq_abs] using
        (mpProdSlice a b).integrable_comp_of_integrable (hh_mem.integrable_norm_pow two_ne_zero)
    have hdom_int : Integrable
        (fun q : ℝ × ℝ ↦ 2 * ∫ y in (-1 : ℝ)..1, ((h : _ → ℝ) (pt2D q.1 y)) ^ 2)
        ((volume.restrict (Ioo a b)).prod μY) := by
      have h1d :
          Integrable (fun x : ℝ ↦ 2 * ∫ y in (-1 : ℝ)..1, ((h : _ → ℝ) (pt2D x y)) ^ 2)
            (volume.restrict (Ioo a b)) := by
        refine (hh_prod_sq.integral_prod_left.const_mul (2 : ℝ)).congr (.of_forall fun x ↦ ?_)
        dsimp only
        rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          integral_Ioc_eq_integral_Ioo]
      simpa only [mul_one] using h1d.mul_prod (integrable_const (1 : ℝ) (μ := μY))
    have hle_prod : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioo a b)).prod μY),
        ‖(vertAdjointFun h (pt2D q.1 q.2)) ^ 2‖ ≤
          2 * ∫ y in (-1 : ℝ)..1, ((h : _ → ℝ) (pt2D q.1 y)) ^ 2 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh_fib,
        Measure.quasiMeasurePreserving_snd.ae
          (ae_restrict_mem (μ := volume) measurableSet_Ioo)] with q hq hy
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hsub : Ioo q.2 1 ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo_left hy.1.le
      have habs :
          |vertAdjointFun h (pt2D q.1 q.2)| ≤
            ∫ y in (-1 : ℝ)..1, |(h : _ → ℝ) (pt2D q.1 y)| := by
        dsimp only [vertAdjointFun]; rw [pt2D_zero, pt2D_one]
        calc |∫ y in q.2..1, (h : _ → ℝ) (pt2D q.1 y)|
            ≤ ∫ y in q.2..1, |(h : _ → ℝ) (pt2D q.1 y)| :=
              intervalIntegral.abs_integral_le_integral_abs hy.2.le
          _ ≤ ∫ y in (-1 : ℝ)..1, |(h : _ → ℝ) (pt2D q.1 y)| := by
              rw [intervalIntegral.integral_of_le hy.2.le, integral_Ioc_eq_integral_Ioo,
                intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
                integral_Ioc_eq_integral_Ioo]
              exact setIntegral_mono_set (hq.integrable one_le_two).abs
                (.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall hsub)
      calc (vertAdjointFun h (pt2D q.1 q.2)) ^ 2 = |vertAdjointFun h (pt2D q.1 q.2)| ^ 2 :=
            (sq_abs _).symm
        _ ≤ (∫ y in (-1 : ℝ)..1, |(h : _ → ℝ) (pt2D q.1 y)|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ ≤ 2 * ∫ y in (-1 : ℝ)..1, ((h : _ → ℝ) (pt2D q.1 y)) ^ 2 := by
            simpa only [sub_neg_eq_add, one_add_one_eq_two] using
              sq_intervalIntegral_abs_le (by norm_num : (-1 : ℝ) ≤ 1) hq
    have hT_prod_sq : Integrable (fun q : ℝ × ℝ ↦ (vertAdjointFun h (pt2D q.1 q.2)) ^ 2)
        ((volume.restrict (Ioo a b)).prod μY) :=
      hdom_int.mono' ((hT_prod_sm.pow 2).congr
        (.of_forall fun ⟨x, y⟩ ↦ by simp [vertAdjointFun, pt2D_zero, pt2D_one])) hle_prod
    have hT_sq : Integrable (fun p ↦ (vertAdjointFun h p) ^ 2) μS := by
      refine ((mpProdSlice a b).symm.integrable_comp_of_integrable hT_prod_sq).congr
        (.of_forall fun p ↦ ?_)
      simp only [Function.comp_def, prodToStripEquiv_symm_fst, prodToStripEquiv_symm_snd,
        pt2D_coords]
    refine ⟨memLp_two_iff_integrable_sq hT_sm |>.2 hT_sq, ?_⟩
    have hI_le : ∫ q, (vertAdjointFun h (pt2D q.1 q.2)) ^ 2
          ∂((volume.restrict (Ioo a b)).prod μY) ≤
        ∫ q, (2 * ∫ y in (-1 : ℝ)..1, ((h : _ → ℝ) (pt2D q.1 y)) ^ 2)
          ∂((volume.restrict (Ioo a b)).prod μY) :=
      integral_mono_ae hT_prod_sq hdom_int
        (hle_prod.mono fun q hq ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (vertAdjointFun h (pt2D q.1 q.2)))] at hq
          exact hq)
    have hL : ∫ p in (channelSlice a b : Set _), (vertAdjointFun h p) ^ 2 =
        ∫ q, (vertAdjointFun h (pt2D q.1 q.2)) ^ 2
          ∂((volume.restrict (Ioo a b)).prod μY) := by
      rw [← (mpProdSlice a b).integral_comp']
      exact integral_congr_ae (.of_forall fun q ↦ by
        dsimp only; rw [prodToStripEquiv_apply])
    have hR : ∫ q, (2 * ∫ y in (-1 : ℝ)..1, ((h : _ → ℝ) (pt2D q.1 y)) ^ 2)
          ∂((volume.restrict (Ioo a b)).prod μY) =
        4 * ∫ p in (channelSlice a b : Set _), (h p) ^ 2 := by
      rw [integral_prod _ hdom_int]
      have hconst (x : ℝ) :
          ∫ _ : ℝ, (2 * ∫ y in (-1 : ℝ)..1, ((h : _ → ℝ) (pt2D x y)) ^ 2) ∂μY =
            4 * ∫ y in (-1 : ℝ)..1, ((h : _ → ℝ) (pt2D x y)) ^ 2 := by
        rw [integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ,
          Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
        ring
      simp_rw [hconst, integral_const_mul]
      rw [integral_slice_eq_iterated hab (by
        simpa only [Real.norm_eq_abs, sq_abs] using hh_mem.integrable_norm_pow two_ne_zero),
        intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    rw [hL, ← hR]; exact hI_le
  · have hemp : (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))) = ∅ :=
      coe_channelSlice_eq_empty (le_of_not_ge hab)
    have hμ0 : volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
      rw [hemp, Measure.restrict_empty]
    refine ⟨?_, ?_⟩
    · have hz : MemLp (vertAdjointFun h) 2 (0 : Measure (EuclideanSpace ℝ (Fin 2))) := by
        simp [MemLp]
      exact hμ0 ▸ hz
    · simp only [hemp, setIntegral_empty, mul_zero, le_rfl]

/-- Linear map underlying `vertAdjointSliceL`. -/
def vertAdjointSliceLinear (a b : ℝ) :
    Wkp volume (channelSlice a b) 2 0 →ₗ[ℝ] Wkp volume (channelSlice a b) 2 0 where
  toFun h := (vertAdjointFun_memLp h).1.toLp (vertAdjointFun h)
  map_add' h₁ h₂ := by
    apply Lp.ext
    let μS : Measure (EuclideanSpace ℝ (Fin 2)) :=
      volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))
    let μY : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
    have : IsFiniteMeasure μY := isFiniteMeasure_restrict_Ioo (-1) 1
    have h1_fib := fiber_memLp_channelSlice a b (Lp.memLp h₁)
    have h2_fib := fiber_memLp_channelSlice a b (Lp.memLp h₂)
    have hadd_fib : ∀ᵐ x : ℝ ∂volume.restrict (Ioo a b),
        (fun y ↦ ((h₁ + h₂ : Lp ℝ 2 μS) : _ → ℝ) (pt2D x y)) =ᵐ[μY]
          fun y ↦ (h₁ : _ → ℝ) (pt2D x y) + (h₂ : _ → ℝ) (pt2D x y) := by
      have h := (mpProdSlice a b).quasiMeasurePreserving.ae (Lp.coeFn_add h₁ h₂)
      have h' : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioo a b)).prod μY),
          ((h₁ + h₂ : Lp ℝ 2 μS) : _ → ℝ) (pt2D q.1 q.2) =
            (h₁ : _ → ℝ) (pt2D q.1 q.2) + (h₂ : _ → ℝ) (pt2D q.1 q.2) :=
        h.mono fun q hq ↦ by simpa only [prodToStripEquiv_apply, Pi.add_apply] using hq
      exact Measure.ae_ae_of_ae_prod h'
    have hprod_ae : ∀ᵐ p ∂μS,
        vertAdjointFun (h₁ + h₂) p = vertAdjointFun h₁ p + vertAdjointFun h₂ p := by
      have h0 : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioo a b)).prod μY),
          vertAdjointFun (h₁ + h₂) (pt2D q.1 q.2) =
            vertAdjointFun h₁ (pt2D q.1 q.2) + vertAdjointFun h₂ (pt2D q.1 q.2) := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1_fib,
          Measure.quasiMeasurePreserving_fst.ae h2_fib,
          Measure.quasiMeasurePreserving_fst.ae hadd_fib,
          Measure.quasiMeasurePreserving_snd.ae
            (ae_restrict_mem (μ := volume) measurableSet_Ioo)] with q hq1 hq2 hqa hy
        dsimp only [vertAdjointFun]; rw [pt2D_zero, pt2D_one]
        have hsub : Ioo q.2 1 ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo_left hy.1.le
        have hi1 : IntegrableOn (fun y ↦ (h₁ : _ → ℝ) (pt2D q.1 y))
            (Ioo (-1 : ℝ) 1) volume := hq1.integrable one_le_two
        have hi2 : IntegrableOn (fun y ↦ (h₂ : _ → ℝ) (pt2D q.1 y))
            (Ioo (-1 : ℝ) 1) volume := hq2.integrable one_le_two
        rw [intervalIntegral.integral_of_le hy.2.le, integral_Ioc_eq_integral_Ioo,
          intervalIntegral.integral_of_le hy.2.le, integral_Ioc_eq_integral_Ioo,
          intervalIntegral.integral_of_le hy.2.le, integral_Ioc_eq_integral_Ioo,
          integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hqa),
          integral_add (hi1.mono_set hsub) (hi2.mono_set hsub)]
      have h1 := (mpProdSlice a b).symm.quasiMeasurePreserving.ae h0
      exact h1.mono fun p hp ↦ by
        simpa only [Function.comp_def, prodToStripEquiv_symm_fst,
          prodToStripEquiv_symm_snd, pt2D_coords] using hp
    filter_upwards [(vertAdjointFun_memLp (h₁ + h₂)).1.coeFn_toLp,
      Lp.coeFn_add ((vertAdjointFun_memLp h₁).1.toLp _)
        ((vertAdjointFun_memLp h₂).1.toLp _),
      (vertAdjointFun_memLp h₁).1.coeFn_toLp, (vertAdjointFun_memLp h₂).1.coeFn_toLp,
      hprod_ae] with p ha hb h1 h2 hp
    rw [ha, hb, Pi.add_apply, h1, h2, hp]
  map_smul' c h := by
    apply Lp.ext
    let μS : Measure (EuclideanSpace ℝ (Fin 2)) :=
      volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))
    let μY : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
    have hsm_fib : ∀ᵐ x : ℝ ∂volume.restrict (Ioo a b),
        (fun y ↦ ((c • h : Lp ℝ 2 μS) : _ → ℝ) (pt2D x y)) =ᵐ[μY]
          fun y ↦ c * (h : _ → ℝ) (pt2D x y) := by
      have h0 := (mpProdSlice a b).quasiMeasurePreserving.ae (Lp.coeFn_smul c h)
      have h0' : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioo a b)).prod μY),
          ((c • h : Lp ℝ 2 μS) : _ → ℝ) (pt2D q.1 q.2) =
            c * (h : _ → ℝ) (pt2D q.1 q.2) :=
        h0.mono fun q hq ↦ by
          simpa only [prodToStripEquiv_apply, Pi.smul_apply, smul_eq_mul] using hq
      exact Measure.ae_ae_of_ae_prod h0'
    have hprod_ae : ∀ᵐ p ∂μS,
        vertAdjointFun (c • h) p = c * vertAdjointFun h p := by
      have h0 : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioo a b)).prod μY),
          vertAdjointFun (c • h) (pt2D q.1 q.2) = c * vertAdjointFun h (pt2D q.1 q.2) := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsm_fib,
          Measure.quasiMeasurePreserving_snd.ae
            (ae_restrict_mem (μ := volume) measurableSet_Ioo)] with q hqs hy
        dsimp only [vertAdjointFun]; rw [pt2D_zero, pt2D_one]
        have hsub : Ioo q.2 1 ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo_left hy.1.le
        rw [intervalIntegral.integral_of_le hy.2.le, integral_Ioc_eq_integral_Ioo,
          intervalIntegral.integral_of_le hy.2.le, integral_Ioc_eq_integral_Ioo,
          integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hqs),
          integral_const_mul]
      have h1 := (mpProdSlice a b).symm.quasiMeasurePreserving.ae h0
      exact h1.mono fun p hp ↦ by
        simpa only [Function.comp_def, prodToStripEquiv_symm_fst,
          prodToStripEquiv_symm_snd, pt2D_coords] using hp
    filter_upwards [(vertAdjointFun_memLp (c • h)).1.coeFn_toLp,
      Lp.coeFn_smul c ((vertAdjointFun_memLp h).1.toLp _),
      (vertAdjointFun_memLp h).1.coeFn_toLp, hprod_ae] with p ha hb h1 hp
    simp only [RingHom.id_apply]
    rw [ha, hb, Pi.smul_apply, smul_eq_mul, h1, hp]

/-- Bounded vertical adjoint integral operator `(T* h)(x, s) = ∫_s^1 h(x, y) dy` on
`Wkp volume (channelSlice a b) 2 0`. -/
def vertAdjointSliceL (a b : ℝ) :
    Wkp volume (channelSlice a b) 2 0 →L[ℝ] Wkp volume (channelSlice a b) 2 0 :=
  LinearMap.mkContinuous (vertAdjointSliceLinear a b) 2 fun h ↦ by
    have hL : ‖vertAdjointSliceLinear a b h‖ ^ 2 =
        ∫ p in (channelSlice a b : Set _), (vertAdjointFun h p) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ((vertAdjointFun_memLp h).1.coeFn_toLp.mono fun p hp ↦ ?_)
      have hp' : (vertAdjointSliceLinear a b h : _ → ℝ) p = vertAdjointFun h p := hp
      simp only [RCLike.inner_apply, conj_trivial, hp', sq]
    have hR : ‖h‖ ^ 2 = ∫ p in (channelSlice a b : Set _), (h p) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial, sq]
    have hsq : ‖vertAdjointSliceLinear a b h‖ ^ 2 ≤ (2 * ‖h‖) ^ 2 := by
      rw [hL, mul_pow, hR]; norm_num; exact (vertAdjointFun_memLp h).2
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- Evaluation of `vertAdjointSliceL` coincides with `vertAdjointSliceLinear`. -/
theorem vertAdjointSliceL_apply (a b : ℝ) (h : Wkp volume (channelSlice a b) 2 0) :
    vertAdjointSliceL a b h = vertAdjointSliceLinear a b h := by
  rfl

/-- Operator norm bound `‖vertAdjointSliceL a b h‖ ≤ 2 * ‖h‖`. -/
theorem norm_vertAdjointSliceL_le {a b : ℝ} (h : Wkp volume (channelSlice a b) 2 0) :
    ‖vertAdjointSliceL a b h‖ ≤ 2 * ‖h‖ := by
  have hnorm : ‖vertAdjointSliceL a b‖ ≤ 2 :=
    LinearMap.mkContinuous_norm_le (vertAdjointSliceLinear a b) (by norm_num : (0 : ℝ) ≤ 2) _
  exact ((vertAdjointSliceL a b).le_opNorm h).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg h))

/-- Adjoint pairing identity on `L²(S_{a,b})`: if `ψ(p) = ∫_{-1}^{p 1} g₀(p 0, s) ds` a.e.,
then `⟪h, ψ⟫ = ⟪vertAdjointSliceL a b h, g₀⟫` for every `h ∈ L²(S_{a,b})`. -/
theorem inner_vertAdjointSliceL_eq {a b : ℝ} (h g₀ : Wkp volume (channelSlice a b) 2 0)
    {ψ : Wkp volume (channelSlice a b) 2 0}
    (hψ_ae : (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))]
      fun p ↦ ∫ s in (-1 : ℝ)..p 1, (g₀ : _ → ℝ) (pt2D (p 0) s)) :
    ⟪h, ψ⟫_ℝ = ⟪vertAdjointSliceL a b h, g₀⟫_ℝ := by
  by_cases hab : a ≤ b
  · let μS : Measure (EuclideanSpace ℝ (Fin 2)) :=
      volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))
    let μY : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
    have : IsFiniteMeasure μY := isFiniteMeasure_restrict_Ioo (-1) 1
    have : IsFiniteMeasure μS := isFiniteMeasure_channelSlice a b
    have hh_fib := fiber_memLp_channelSlice a b (Lp.memLp h)
    have hg_fib := fiber_memLp_channelSlice a b (Lp.memLp g₀)
    have hT_ae : (vertAdjointSliceL a b h : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μS]
        vertAdjointFun h := by
      change ((vertAdjointFun_memLp h).1.toLp (vertAdjointFun h) : _ → ℝ) =ᵐ[μS] _
      exact (vertAdjointFun_memLp h).1.coeFn_toLp
    have hL_int : Integrable (fun p ↦ (h : _ → ℝ) p * (ψ : _ → ℝ) p) μS :=
      (Lp.memLp h).integrable_mul (Lp.memLp ψ)
    have hR_int :
        Integrable (fun p ↦ (vertAdjointSliceL a b h : _ → ℝ) p * (g₀ : _ → ℝ) p) μS :=
      (Lp.memLp (vertAdjointSliceL a b h)).integrable_mul (Lp.memLp g₀)
    have hL_eq : ⟪h, ψ⟫_ℝ =
        ∫ x in a..b, ∫ y in (-1 : ℝ)..1,
          (h : _ → ℝ) (pt2D x y) * (∫ s in (-1 : ℝ)..y, (g₀ : _ → ℝ) (pt2D x s)) := by
      rw [L2.inner_def]
      have h1 : ∫ p in (channelSlice a b : Set _), ⟪h p, ψ p⟫_ℝ =
          ∫ p in (channelSlice a b : Set _),
            (h : _ → ℝ) p * (∫ s in (-1 : ℝ)..p 1, (g₀ : _ → ℝ) (pt2D (p 0) s)) := by
        refine integral_congr_ae (hψ_ae.mono fun p hp ↦ ?_)
        dsimp only
        rw [RCLike.inner_apply, conj_trivial, hp, mul_comm]
      rw [h1]
      have h2 : Integrable
          (fun p ↦ (h : _ → ℝ) p *
            (∫ s in (-1 : ℝ)..p 1, (g₀ : _ → ℝ) (pt2D (p 0) s)))
          μS := hL_int.congr (hψ_ae.mono fun p hp ↦ by dsimp only; rw [hp])
      simpa only [pt2D_zero, pt2D_one] using integral_slice_eq_iterated hab h2
    have hR_eq : ⟪vertAdjointSliceL a b h, g₀⟫_ℝ =
        ∫ x in a..b, ∫ s in (-1 : ℝ)..1,
          (∫ y in s..1, (h : _ → ℝ) (pt2D x y)) * (g₀ : _ → ℝ) (pt2D x s) := by
      rw [L2.inner_def]
      have h1 : ∫ p in (channelSlice a b : Set _), ⟪(vertAdjointSliceL a b h : _ → ℝ) p, g₀ p⟫_ℝ =
          ∫ p in (channelSlice a b : Set _), vertAdjointFun h p * (g₀ : _ → ℝ) p := by
        refine integral_congr_ae (hT_ae.mono fun p hp ↦ ?_)
        dsimp only
        rw [RCLike.inner_apply, conj_trivial, hp, mul_comm]
      rw [h1]
      have h2 : Integrable (fun p ↦ vertAdjointFun h p * (g₀ : _ → ℝ) p) μS :=
        hR_int.congr (hT_ae.mono fun p hp ↦ by dsimp only; rw [hp])
      simpa only [vertAdjointFun, pt2D_zero, pt2D_one] using integral_slice_eq_iterated hab h2
    rw [hL_eq, hR_eq]
    have hfib_Ioc : ∀ᵐ x : ℝ ∂volume, x ∈ uIoc a b →
        MemLp (fun y ↦ (h : _ → ℝ) (pt2D x y)) 2 μY ∧
          MemLp (fun s ↦ (g₀ : _ → ℝ) (pt2D x s)) 2 μY := by
      have h1 := (ae_restrict_iff' measurableSet_Ioo).1 (hh_fib.and hg_fib)
      have hneb : ∀ᵐ x : ℝ ∂volume, x ≠ b := by rw [ae_iff]; simp
      filter_upwards [h1, hneb] with x hx hne
      intro hxI; rw [uIoc_of_le hab] at hxI
      exact hx ⟨hxI.1, lt_of_le_of_ne hxI.2 hne⟩
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hfib_Ioc] with x hx_in hxI
    obtain ⟨hhx, hgx⟩ := hx_in hxI
    exact intervalIntegral_mul_primitive_eq_adjoint (by norm_num : (-1 : ℝ) ≤ 1)
      (hhx.integrable one_le_two) (hgx.integrable one_le_two)
  · have hemp : (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))) = ∅ :=
      coe_channelSlice_eq_empty (le_of_not_ge hab)
    rw [L2.inner_def, L2.inner_def]
    simp only [hemp, setIntegral_empty]

end VerticalAdjointOperator

end PaperLib.Analysis.PDE.ChannelStokes
