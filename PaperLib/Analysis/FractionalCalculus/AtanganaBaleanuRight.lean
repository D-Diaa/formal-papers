module

public import PaperLib.Analysis.FractionalCalculus.AtanganaBaleanu
public import PaperLib.Analysis.FractionalCalculus.PrabhakarOperator
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
public import Mathlib.Analysis.InnerProductSpace.Basic

import PaperLib.Analysis.FractionalCalculus.PrabhakarInversion
import PaperLib.Analysis.FractionalCalculus.ScaleCaputo
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Right-Sided Atangana–Baleanu Operators, Inversion, and Integration by Parts

Extends `PaperLib.Analysis.FractionalCalculus.AtanganaBaleanu` with Banach-space right-sided
Atangana–Baleanu (AB) fractional integrals and Atangana–Baleanu–Caputo (ABC) fractional
derivatives together with $(α, B)$-ordered adapters `MeasureTheory.abIntegral` and
`MeasureTheory.abcDeriv`: algebraic API, reflection symmetry via $s \mapsto a + b - s$, $L^\infty$
norm bounds, compact-interval continuity, $C^1$ Banach-space left- and right-sided Volterra
inversions, scalar positivity barrier, and Hilbert-space $L^2$ adjointness and fractional
integration by parts, all proved under standard Lean axioms.

## Main declarations
- `MeasureTheory.abIntegral`, `MeasureTheory.abIntegral_eq_atanganaBaleanuIntegral`,
  `MeasureTheory.abIntegralRight`, `MeasureTheory.norm_abIntegral_le`,
  `MeasureTheory.abIntegralRight_eq_left_comp_sub`, `MeasureTheory.norm_abIntegralRight_le`,
  `MeasureTheory.ContinuousOn.abIntegral`, `MeasureTheory.ContinuousOn.abIntegralRight`.
- `MeasureTheory.abcDeriv`, `MeasureTheory.abcDeriv_eq_atanganaBaleanuCaputoDeriv`,
  `MeasureTheory.abcDerivRight`, `MeasureTheory.ContinuousOn.abcDeriv`,
  `MeasureTheory.abcDerivRight_eq_left_comp_sub`, `MeasureTheory.ContinuousOn.abcDerivRight`.
- `MeasureTheory.abIntegral_abcDeriv`, `MeasureTheory.abcDeriv_abIntegral`,
  `MeasureTheory.abIntegralRight_abcDerivRight`, `MeasureTheory.abcDerivRight_abIntegralRight`,
  `MeasureTheory.abcDeriv_nonpos_of_nonneg_of_eq_zero`,
  `MeasureTheory.integral_inner_abIntegral_eq`, `MeasureTheory.integral_inner_abcDeriv_eq`.
-/

public section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

private lemma prabhakarKernel_one_one_eq (α ω x : ℝ) :
    Real.prabhakarKernel α 1 ω 1 x = Real.mittagLefflerOne α (ω * x ^ α) := by
  rw [Real.prabhakarKernel_def, sub_self, Real.rpow_zero, one_mul, Real.prabhakar_one_gamma,
    Real.mittagLefflerOne_def]

private lemma kernel_identity_ab {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {d : ℝ} (hd : 0 < d) :
    Real.prabhakarKernel α 1 (-α / (1 - α)) 1 d +
        (α / (1 - α)) * Real.prabhakarKernel α (α + 1) (-α / (1 - α)) 1 d = 1 := by
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have hml := Real.mul_mittagLeffler_add_left hα0 1 (-α / (1 - α) * d ^ α)
  rw [Real.Gamma_one, inv_one] at hml
  rw [Real.prabhakarKernel_def, Real.prabhakarKernel_def, sub_self, Real.rpow_zero, one_mul,
    add_sub_cancel_right, Real.prabhakar_one_gamma, Real.prabhakar_one_gamma]
  have hid : (α / (1 - α)) * (d ^ α * Real.mittagLeffler α (α + 1) (-α / (1 - α) * d ^ α)) =
      -((-α / (1 - α) * d ^ α) * Real.mittagLeffler α (α + 1) (-α / (1 - α) * d ^ α)) := by
    field_simp [h1α]
  rw [hid, hml]; ring

private lemma mapsTo_add_sub_Icc (a b : ℝ) : MapsTo (fun s : ℝ ↦ a + b - s) (Icc a b) (Icc a b) :=
  fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩

private lemma continuousOn_deriv_comp_add_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {f : ℝ → E} (hf_d : ContinuousOn (deriv f) (Icc a b)) :
    ContinuousOn (deriv fun s ↦ f (a + b - s)) (Icc a b) := by
  rw [show (deriv fun s ↦ f (a + b - s)) = fun s ↦ -deriv f (a + b - s) from funext fun s ↦ by
    simpa [iteratedDeriv_one] using congrFun (iteratedDeriv_comp_const_sub 1 f (a + b)) s]
  exact (hf_d.comp (continuousOn_const.sub continuousOn_id) (mapsTo_add_sub_Icc a b)).neg

private lemma hasDerivAt_rlIntegral_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b x : ℝ} {f : ℝ → E} (hx : x ∈ Ioo a b)
    (hf_cont : ContinuousOn f (Ioo a b)) (hf_int : IntervalIntegrable f volume a b) :
    HasDerivAt (MeasureTheory.riemannLiouvilleIntegral 1 a f) (f x) x := by
  have hf_ax := hf_int.mono_set (by
    rw [uIcc_of_le hx.1.le, uIcc_of_le (hx.1.trans hx.2).le]; exact Icc_subset_Icc_right hx.2.le)
  refine (intervalIntegral.integral_hasDerivAt_right hf_ax
    (hf_cont.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hf_cont.continuousAt (isOpen_Ioo.mem_nhds hx))).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [MeasureTheory.riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le hy.1.le,
    integral_Ioc_eq_integral_Ioo]

private lemma integrableOn_rpow_sub_Ioo_local {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    IntegrableOn (fun u : ℝ ↦ (u - a) ^ (α - 1)) (Ioo a x) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp (by
    simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x - a)
      (r := α - 1) (by linarith)).comp_sub_right a))

private lemma integral_Ioo_indicator_lt_right_local {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {c d t : ℝ} (ht : t ∈ Ioo c d) (G : ℝ × ℝ → F) :
    (∫ u in Ioo c d, ({p : ℝ × ℝ | p.2 < p.1}.indicator G) (t, u)) = ∫ u in Ioo c t, G (t, u) := by
  rw [← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le),
    ← integral_indicator (s := Ioo c t) measurableSet_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by by_cases h : u < t <;> simp [h, hu.1]

private lemma integral_Ioo_indicator_lt_left_local {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {c d u : ℝ} (hu : u ∈ Ioo c d) (G : ℝ × ℝ → F) :
    (∫ t in Ioo c d, ({p : ℝ × ℝ | p.2 < p.1}.indicator G) (t, u)) = ∫ t in Ioo u d, G (t, u) := by
  rw [← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le),
    ← integral_indicator (s := Ioo u d) measurableSet_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by by_cases h : u < t <;> simp [h, ht.2]

private lemma integral_Ioo_swap_rpow_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α c d : ℝ} (hα : 0 < α) {H : ℝ × ℝ → F} (hH : ContinuousOn H (Icc c d ×ˢ Icc c d)) :
    (∫ t in Ioo c d, ∫ u in Ioo c t, (t - u) ^ (α - 1) • H (t, u)) =
      ∫ u in Ioo c d, ∫ t in Ioo u d, (t - u) ^ (α - 1) • H (t, u) := by
  rcases le_or_gt d c with hdc | hcd
  · simp [Ioo_eq_empty_of_le hdc]
  let S : Set (ℝ × ℝ) := {q | q.2 < q.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let G : ℝ × ℝ → F := fun q ↦ (q.1 - q.2) ^ (α - 1) • H q
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hH
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM (c, c) ⟨⟨le_rfl, hcd.le⟩, ⟨le_rfl, hcd.le⟩⟩)
  have hpt : ∀ u ∈ Ioo c d, ∀ t ∈ Ioo u d, ‖G (t, u)‖ ≤ M * (t - u) ^ (α - 1) := fun u hu t ht ↦ by
    have hnn : 0 ≤ (t - u) ^ (α - 1) := Real.rpow_nonneg (sub_pos.mpr ht.1).le _
    dsimp only [G]; rw [norm_smul, Real.norm_of_nonneg hnn, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hM (t, u) ⟨⟨hu.1.le.trans ht.1.le, ht.2.le⟩, Ioo_subset_Icc_self hu⟩) hnn
  have hslice : ∀ u ∈ Ioo c d, IntegrableOn (fun t ↦ G (t, u)) (Ioo u d) := fun u hu ↦ by
    have hcont : ContinuousOn (fun t ↦ G (t, u)) (Ioo u d) :=
      ((ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const)
        fun _ (ht : _ ∈ Ioo u d) ↦ Or.inl (sub_pos.mpr ht.1).ne')).smul
        (hH.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ (ht : _ ∈ Ioo u d) ↦ ⟨⟨hu.1.le.trans ht.1.le, ht.2.le⟩, Ioo_subset_Icc_self hu⟩)
    refine ((integrableOn_rpow_sub_Ioo_local hα hu.2.le).const_mul M).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hpt u hu t ht
  have hG_meas : AEStronglyMeasurable (S.indicator G)
      ((volume.restrict (Ioo c d)).prod (volume.restrict (Ioo c d))) := by
    rw [Measure.prod_restrict, aestronglyMeasurable_indicator_iff hS, Measure.restrict_restrict hS]
    exact ((ContinuousOn.rpow_const (continuousOn_fst.sub continuousOn_snd)
      fun _ (hq : _ ∈ S ∩ _) ↦ Or.inl (sub_pos.mpr hq.1).ne').smul
      (hH.mono (inter_subset_right.trans
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)))).aestronglyMeasurable
      (hS.inter (measurableSet_Ioo.prod measurableSet_Ioo))
  have hG_int : IntegrableOn (S.indicator G) (Ioo c d ×ˢ Ioo c d) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict, integrable_prod_iff' hG_meas]
    refine ⟨?_, (integrableOn_const (C := M * ((d - c) ^ α / α)) measure_Ioo_lt_top.ne).mono'
      hG_meas.norm.prod_swap.integral_prod_right' ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      refine ((integrable_indicator_iff measurableSet_Ioo).mpr (by
        rw [IntegrableOn, Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le)]
        exact hslice u hu)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      by_cases h : u < t <;> simp [S, h, ht.2]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        show (∫ t in Ioo c d, ‖(S.indicator G) (t, u)‖) = ∫ t in Ioo u d, ‖G (t, u)‖ by
          simpa only [norm_indicator_eq_indicator_norm] using
            integral_Ioo_indicator_lt_left_local hu (fun q ↦ ‖G q‖)]
      refine (setIntegral_mono_on (hslice u hu).norm
        ((integrableOn_rpow_sub_Ioo_local hα hu.2.le).const_mul M)
        measurableSet_Ioo (hpt u hu)).trans ?_
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hu.2.le,
        intervalIntegral.integral_comp_sub_right (fun t ↦ t ^ (α - 1)) u, sub_self,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]
      have hdu := Real.rpow_le_rpow (sub_nonneg.mpr hu.2.le) (by linarith [hu.1] : d - u ≤ d - c)
        hα.le
      gcongr
  rw [show (∫ t in Ioo c d, ∫ u in Ioo c t, G (t, u)) =
        ∫ t in Ioo c d, ∫ u in Ioo c d, S.indicator G (t, u) from
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
        (integral_Ioo_indicator_lt_right_local ht G).symm,
    ← setIntegral_prod _ hG_int, ← setIntegral_prod_swap,
    setIntegral_prod (fun p : ℝ × ℝ ↦ S.indicator G p.swap) hG_int.swap]
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
    simpa only [Prod.swap_prod_mk] using integral_Ioo_indicator_lt_left_local hu G

private lemma integral_Ioo_swap_continuousOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c d : ℝ} {G : ℝ × ℝ → F} (hG : ContinuousOn G (Icc c d ×ˢ Icc c d)) :
    (∫ t in Ioo c d, ∫ u in Ioo c t, G (t, u)) = ∫ u in Ioo c d, ∫ t in Ioo u d, G (t, u) := by
  simpa only [sub_self, Real.rpow_zero, one_smul] using integral_Ioo_swap_rpow_smul zero_lt_one hG

private lemma inner_setIntegral_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {s : Set ℝ} {f : ℝ → H} (v : H) (hf : IntegrableOn f s) :
    ⟪v, ∫ u in s, f u⟫_ℝ = ∫ u in s, ⟪v, f u⟫_ℝ := by
  simpa only [innerSL_apply_apply] using ((innerSL ℝ v).integral_comp_comm hf).symm

private lemma inner_setIntegral_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {s : Set ℝ} {f : ℝ → H} (v : H) (hf : IntegrableOn f s) :
    ⟪∫ u in s, f u, v⟫_ℝ = ∫ u in s, ⟪f u, v⟫_ℝ := by
  rw [real_inner_comm, inner_setIntegral_right v hf]; congr 1; ext u; exact real_inner_comm (f u) v

private lemma swap_inner_kernel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {a b : ℝ} {K : ℝ → ℝ} {f g : ℝ → H}
    (hK : Continuous K) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ t in Ioo a b, ⟪f t, ∫ u in Ioo a t, K (t - u) • g u⟫_ℝ) =
      ∫ u in Ioo a b, ⟪∫ t in Ioo u b, K (t - u) • f t, g u⟫_ℝ := by
  have hG_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ⟪f q.1, K (q.1 - q.2) • g q.2⟫_ℝ)
      (Icc a b ×ˢ Icc a b) :=
    continuous_inner.comp_continuousOn (ContinuousOn.prodMk
      (hf.comp continuousOn_fst fun _ (hq : _ ∈ Icc a b ×ˢ Icc a b) ↦ hq.1)
      ((hK.comp_continuousOn (continuousOn_fst.sub continuousOn_snd)).smul
        (hg.comp continuousOn_snd fun _ (hq : _ ∈ Icc a b ×ˢ Icc a b) ↦ hq.2)))
  rw [show (∫ t in Ioo a b, ⟪f t, ∫ u in Ioo a t, K (t - u) • g u⟫_ℝ) =
      ∫ t in Ioo a b, ∫ u in Ioo a t, ⟪f t, K (t - u) • g u⟫_ℝ from
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ inner_setIntegral_right (f t)
      (((hK.comp_continuousOn (continuousOn_const.sub continuousOn_id)).smul
        (hg.mono (Icc_subset_Icc_right ht.2.le))).integrableOn_Icc.mono_set Ioo_subset_Icc_self),
    integral_Ioo_swap_continuousOn hG_cont]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  dsimp only
  have hint_u : IntegrableOn (fun t ↦ K (t - u) • f t) (Ioo u b) :=
    ((hK.comp_continuousOn (continuousOn_id.sub continuousOn_const)).smul
      (hf.mono (Icc_subset_Icc hu.1.le le_rfl))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [inner_setIntegral_left (g u) hint_u]
  exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
    rw [inner_smul_right, inner_smul_left]; simp only [RCLike.conj_to_real]

namespace MeasureTheory
section ABIntegral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided Atangana–Baleanu fractional integral anchored at $a$.
Adapter reordering $(\alpha, B)$ over `MeasureTheory.atanganaBaleanuIntegral`. -/
noncomputable def abIntegral (α B a : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  atanganaBaleanuIntegral B α a f t

/-- Bridge identifying `MeasureTheory.abIntegral` with `MeasureTheory.atanganaBaleanuIntegral`. -/
theorem abIntegral_eq_atanganaBaleanuIntegral (α B a : ℝ) (f : ℝ → E) (t : ℝ) :
    abIntegral α B a f t = atanganaBaleanuIntegral B α a f t := by rfl

/-- Definitional unfolding of `MeasureTheory.abIntegral`. -/
lemma abIntegral_def (α B a : ℝ) (f : ℝ → E) (t : ℝ) :
    abIntegral α B a f t = ((1 - α) / B) • f t + (α / B) • riemannLiouvilleIntegral α a f t := by
  rw [abIntegral_eq_atanganaBaleanuIntegral, atanganaBaleanuIntegral_def]

/-- Whenever $t \le a$, `abIntegral α B a f t = ((1 - α) / B) • f t`. -/
@[grind =] theorem abIntegral_of_le {α B a t : ℝ} (h : t ≤ a) (f : ℝ → E) :
    abIntegral α B a f t = ((1 - α) / B) • f t := by
  rw [abIntegral_eq_atanganaBaleanuIntegral]; exact atanganaBaleanuIntegral_of_le h f

/-- At the basepoint $t = a$, `abIntegral α B a f a = ((1 - α) / B) • f a`. -/
@[simp, grind =] theorem abIntegral_same (α B a : ℝ) (f : ℝ → E) :
    abIntegral α B a f a = ((1 - α) / B) • f a := abIntegral_of_le le_rfl f

/-- `abIntegral` maps the zero function to `0`. -/
@[simp, grind =] theorem abIntegral_zero (α B a t : ℝ) : abIntegral α B a (0 : ℝ → E) t = 0 := by
  rw [abIntegral_eq_atanganaBaleanuIntegral]; exact atanganaBaleanuIntegral_zero B α a t

/-- `abIntegral` commutes with negation. -/
@[simp, grind =] theorem abIntegral_neg (α B a : ℝ) (f : ℝ → E) (t : ℝ) :
    abIntegral α B a (-f) t = -abIntegral α B a f t := by
  rw [abIntegral_eq_atanganaBaleanuIntegral, abIntegral_eq_atanganaBaleanuIntegral]
  exact atanganaBaleanuIntegral_neg B α a f t

/-- `abIntegral` commutes with real scalar multiplication. -/
@[simp, grind =] theorem abIntegral_const_smul (α B a c : ℝ) (f : ℝ → E) (t : ℝ) :
    abIntegral α B a (c • f) t = c • abIntegral α B a f t := by
  rw [abIntegral_eq_atanganaBaleanuIntegral, abIntegral_eq_atanganaBaleanuIntegral]
  exact atanganaBaleanuIntegral_const_smul B α a c f t

/-- At order $\alpha = 1$, `abIntegral 1 B a f t = B⁻¹ • ∫ u in Ioo a t, f u`. -/
theorem abIntegral_one (B a : ℝ) (f : ℝ → E) (t : ℝ) :
    abIntegral 1 B a f t = B⁻¹ • ∫ u in Ioo a t, f u := by
  rw [abIntegral_def, sub_self, zero_div, zero_smul, zero_add, one_div,
    riemannLiouvilleIntegral_one]

/-- Additivity of `abIntegral` on Riemann–Liouville integrable functions. -/
theorem abIntegral_add {α B a t : ℝ} {f g : ℝ → E} (hf : RiemannLiouvilleIntegrable α a f t)
    (hg : RiemannLiouvilleIntegrable α a g t) :
    abIntegral α B a (f + g) t = abIntegral α B a f t + abIntegral α B a g t := by
  simpa only [abIntegral_eq_atanganaBaleanuIntegral] using atanganaBaleanuIntegral_add hf hg

/-- Subtractivity of `abIntegral` on Riemann–Liouville integrable functions. -/
theorem abIntegral_sub {α B a t : ℝ} {f g : ℝ → E} (hf : RiemannLiouvilleIntegrable α a f t)
    (hg : RiemannLiouvilleIntegrable α a g t) :
    abIntegral α B a (f - g) t = abIntegral α B a f t - abIntegral α B a g t := by
  simpa only [abIntegral_eq_atanganaBaleanuIntegral] using atanganaBaleanuIntegral_sub hf hg

/-- Local congruence of `abIntegral` from pointwise equality at $t$ and on $(a, t)$. -/
theorem abIntegral_congr {α B a t : ℝ} {f g : ℝ → E} (hf_eq : f t = g t) (h : EqOn f g (Ioo a t)) :
    abIntegral α B a f t = abIntegral α B a g t := by
  rw [abIntegral_def, abIntegral_def, hf_eq, riemannLiouvilleIntegral_congr h]

/-- Continuity of `abIntegral` on $[a, b]$. -/
theorem ContinuousOn.abIntegral {α B a b : ℝ} {f : ℝ → E} (hα : 0 < α) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : ContinuousOn (abIntegral α B a f) (Icc a b) := by
  simpa only [funext (abIntegral_eq_atanganaBaleanuIntegral α B a f)] using
    continuousOn_atanganaBaleanuIntegral hα hab hf

/-- Quantitative $L^\infty$ norm bound for `abIntegral` on $[a, t]$. -/
theorem norm_abIntegral_le {α B a t M : ℝ} {f : ℝ → E} (hα : 0 < α) (hα1 : α ≤ 1) (hB : 0 < B)
    (hat : a ≤ t) (hM : ∀ s ∈ Icc a t, ‖f s‖ ≤ M) :
    ‖abIntegral α B a f t‖ ≤ ((1 - α) / B + (t - a) ^ α / (B * Real.Gamma α)) * M := by
  have h1 : 0 ≤ (1 - α) / B := div_nonneg (sub_nonneg.mpr hα1) hB.le
  have h2 : 0 ≤ α / B := div_nonneg hα.le hB.le
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hrl := norm_riemannLiouvilleIntegral_le hα hat fun s hs ↦ hM s (Ioo_subset_Icc_self hs)
  have hterm1 : ‖((1 - α) / B) • f t‖ ≤ ((1 - α) / B) * M := by
    rw [norm_smul, Real.norm_of_nonneg h1]; exact mul_le_mul_of_nonneg_left (hM t ⟨hat, le_rfl⟩) h1
  have hterm2 : ‖(α / B) • riemannLiouvilleIntegral α a f t‖ ≤
      ((t - a) ^ α / (B * Real.Gamma α)) * M := by
    rw [norm_smul, Real.norm_of_nonneg h2]; refine (mul_le_mul_of_nonneg_left hrl h2).trans_eq ?_
    rw [Real.Gamma_add_one hα.ne']; field_simp [hα.ne', hB.ne', hG.ne']
  rw [abIntegral_def]; exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-- Right-sided Atangana–Baleanu fractional integral anchored at $b$. -/
noncomputable def abIntegralRight (α B b : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  ((1 - α) / B) • f t + (α / B) • riemannLiouvilleIntegralRight α b f t

/-- Definitional unfolding of `MeasureTheory.abIntegralRight`. -/
lemma abIntegralRight_def (α B b : ℝ) (f : ℝ → E) (t : ℝ) :
    abIntegralRight α B b f t =
      ((1 - α) / B) • f t + (α / B) • riemannLiouvilleIntegralRight α b f t := by rfl

/-- Whenever $b \le t$, `abIntegralRight α B b f t = ((1 - α) / B) • f t`. -/
@[grind =] theorem abIntegralRight_of_le {α B b t : ℝ} (h : b ≤ t) (f : ℝ → E) :
    abIntegralRight α B b f t = ((1 - α) / B) • f t := by
  rw [abIntegralRight_def, riemannLiouvilleIntegralRight_of_le h, smul_zero, add_zero]

/-- At the right basepoint $t = b$, `abIntegralRight α B b f b = ((1 - α) / B) • f b`. -/
@[simp, grind =] theorem abIntegralRight_same (α B b : ℝ) (f : ℝ → E) :
    abIntegralRight α B b f b = ((1 - α) / B) • f b := abIntegralRight_of_le le_rfl f

/-- `abIntegralRight` maps the zero function to `0`. -/
@[simp, grind =] theorem abIntegralRight_zero (α B b t : ℝ) :
    abIntegralRight α B b (0 : ℝ → E) t = 0 := by simp [abIntegralRight_def]

/-- `abIntegralRight` commutes with negation. -/
@[simp, grind =] theorem abIntegralRight_neg (α B b : ℝ) (f : ℝ → E) (t : ℝ) :
    abIntegralRight α B b (-f) t = -abIntegralRight α B b f t := by
  simp [abIntegralRight_def, smul_neg]; abel

/-- `abIntegralRight` commutes with real scalar multiplication. -/
@[simp, grind =] theorem abIntegralRight_const_smul (α B b c : ℝ) (f : ℝ → E) (t : ℝ) :
    abIntegralRight α B b (c • f) t = c • abIntegralRight α B b f t := by
  simp [abIntegralRight_def, smul_comm _ c, smul_add]

/-- Additivity of `abIntegralRight` on right Riemann–Liouville integrable functions. -/
theorem abIntegralRight_add {α B b t : ℝ} {f g : ℝ → E}
    (hf : RiemannLiouvilleIntegrableRight α b f t) (hg : RiemannLiouvilleIntegrableRight α b g t) :
    abIntegralRight α B b (f + g) t = abIntegralRight α B b f t + abIntegralRight α B b g t := by
  simp only [abIntegralRight_def, Pi.add_apply, riemannLiouvilleIntegralRight_add hf hg, smul_add]
  abel

/-- Subtractivity of `abIntegralRight` on right Riemann–Liouville integrable functions. -/
theorem abIntegralRight_sub {α B b t : ℝ} {f g : ℝ → E}
    (hf : RiemannLiouvilleIntegrableRight α b f t) (hg : RiemannLiouvilleIntegrableRight α b g t) :
    abIntegralRight α B b (f - g) t = abIntegralRight α B b f t - abIntegralRight α B b g t := by
  simp only [abIntegralRight_def, Pi.sub_apply, riemannLiouvilleIntegralRight_sub hf hg, smul_sub]
  abel

/-- Local congruence of `abIntegralRight` from pointwise equality at $t$ and on $(t, b)$. -/
theorem abIntegralRight_congr {α B b t : ℝ} {f g : ℝ → E} (hf_eq : f t = g t)
    (h : EqOn f g (Ioo t b)) : abIntegralRight α B b f t = abIntegralRight α B b g t := by
  rw [abIntegralRight_def, abIntegralRight_def, hf_eq, riemannLiouvilleIntegralRight_congr h]

/-- Reflection symmetry relating `abIntegralRight` and `abIntegral` via $s \mapsto a + b - s$. -/
theorem abIntegralRight_eq_left_comp_sub (α B a b : ℝ) (f : ℝ → E) (t : ℝ) :
    abIntegralRight α B b f t = abIntegral α B a (fun s ↦ f (a + b - s)) (a + b - t) := by
  rw [abIntegralRight_def, abIntegral_def,
    riemannLiouvilleIntegralRight_eq_left_comp_sub α a b f t, show a + b - (a + b - t) = t by ring]

/-- Continuity of `abIntegralRight` on $[a, b]$. -/
theorem ContinuousOn.abIntegralRight {α B a b : ℝ} {f : ℝ → E} (hα : 0 < α) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : ContinuousOn (abIntegralRight α B b f) (Icc a b) := by
  rw [show MeasureTheory.abIntegralRight α B b f =
      fun t ↦ MeasureTheory.abIntegral α B a (fun s ↦ f (a + b - s)) (a + b - t) from
    funext (abIntegralRight_eq_left_comp_sub α B a b f)]
  exact (ContinuousOn.abIntegral hα hab (hf.comp (continuousOn_const.sub continuousOn_id)
    (mapsTo_add_sub_Icc a b))).comp (continuousOn_const.sub continuousOn_id)
    (mapsTo_add_sub_Icc a b)

/-- Quantitative $L^\infty$ norm bound for `abIntegralRight` on $[t, b]$. -/
theorem norm_abIntegralRight_le {α B b t M : ℝ} {f : ℝ → E} (hα : 0 < α) (hα1 : α ≤ 1)
    (hB : 0 < B) (htb : t ≤ b) (hM : ∀ s ∈ Icc t b, ‖f s‖ ≤ M) :
    ‖abIntegralRight α B b f t‖ ≤ ((1 - α) / B + (b - t) ^ α / (B * Real.Gamma α)) * M := by
  rw [abIntegralRight_eq_left_comp_sub α B t b f t, show t + b - t = b by ring]
  exact norm_abIntegral_le hα hα1 hB htb fun s hs ↦ hM (t + b - s)
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
end ABIntegral

section ABCDeriv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided Atangana–Baleanu–Caputo (ABC) fractional derivative anchored at $a$.
Adapter reordering $(\alpha, B)$ over `MeasureTheory.atanganaBaleanuCaputoDeriv`. -/
noncomputable def abcDeriv (α B a : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  atanganaBaleanuCaputoDeriv B α a f t

/-- Bridge identifying `MeasureTheory.abcDeriv` with
`MeasureTheory.atanganaBaleanuCaputoDeriv`. -/
theorem abcDeriv_eq_atanganaBaleanuCaputoDeriv (α B a : ℝ) (f : ℝ → E) (t : ℝ) :
    abcDeriv α B a f t = atanganaBaleanuCaputoDeriv B α a f t := by rfl

/-- Definitional unfolding of `MeasureTheory.abcDeriv` as a Prabhakar fractional integral. -/
lemma abcDeriv_def (α B a : ℝ) (f : ℝ → E) (t : ℝ) :
    abcDeriv α B a f t =
      (B / (1 - α)) • prabhakarIntegral α 1 (-α / (1 - α)) 1 a (deriv f) t := by
  rw [abcDeriv_eq_atanganaBaleanuCaputoDeriv, atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral,
    neg_div]

/-- Right-sided Atangana–Baleanu–Caputo (ABC) fractional derivative anchored at $b$. -/
noncomputable def abcDerivRight (α B b : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  (-(B / (1 - α))) • ∫ θ in Ioo t b,
    Real.mittagLefflerOne α (-α / (1 - α) * (θ - t) ^ α) • deriv f θ

/-- Definitional unfolding of `MeasureTheory.abcDerivRight`. -/
lemma abcDerivRight_def (α B b : ℝ) (f : ℝ → E) (t : ℝ) :
    abcDerivRight α B b f t = (-(B / (1 - α))) • ∫ θ in Ioo t b,
      Real.mittagLefflerOne α (-α / (1 - α) * (θ - t) ^ α) • deriv f θ := by rfl

/-- Whenever $t \le a$, `abcDeriv α B a f t = 0`. -/
@[grind =] theorem abcDeriv_of_le {α B a t : ℝ} (h : t ≤ a) (f : ℝ → E) :
    abcDeriv α B a f t = 0 := by
  rw [abcDeriv_eq_atanganaBaleanuCaputoDeriv]; exact atanganaBaleanuCaputoDeriv_of_le h f

/-- At the basepoint $t = a$, `abcDeriv α B a f a = 0`. -/
@[simp, grind =] theorem abcDeriv_same (α B a : ℝ) (f : ℝ → E) : abcDeriv α B a f a = 0 :=
  abcDeriv_of_le le_rfl f

/-- `abcDeriv` annihilates constant functions. -/
@[simp] theorem abcDeriv_const (α B a : ℝ) (c : E) (t : ℝ) : abcDeriv α B a (fun _ ↦ c) t = 0 := by
  rw [abcDeriv_eq_atanganaBaleanuCaputoDeriv]; exact atanganaBaleanuCaputoDeriv_const B α a c t

/-- `abcDeriv` maps the zero function to `0`. -/
@[simp, grind =] theorem abcDeriv_zero (α B a t : ℝ) : abcDeriv α B a (0 : ℝ → E) t = 0 :=
  abcDeriv_const α B a 0 t

/-- `abcDeriv` commutes with negation. -/
@[simp, grind =] theorem abcDeriv_neg (α B a : ℝ) (f : ℝ → E) (t : ℝ) :
    abcDeriv α B a (-f) t = -abcDeriv α B a f t := by
  rw [abcDeriv_eq_atanganaBaleanuCaputoDeriv, abcDeriv_eq_atanganaBaleanuCaputoDeriv]
  exact atanganaBaleanuCaputoDeriv_neg B α a f t

/-- `abcDeriv` commutes with real scalar multiplication. -/
@[simp, grind =] theorem abcDeriv_const_smul (α B a c : ℝ) (f : ℝ → E) (t : ℝ) :
    abcDeriv α B a (c • f) t = c • abcDeriv α B a f t := by
  rw [abcDeriv_eq_atanganaBaleanuCaputoDeriv, abcDeriv_eq_atanganaBaleanuCaputoDeriv]
  exact atanganaBaleanuCaputoDeriv_const_smul B α a c f t

/-- Whenever $b \le t$, `abcDerivRight α B b f t = 0`. -/
@[grind =] theorem abcDerivRight_of_le {α B b t : ℝ} (h : b ≤ t) (f : ℝ → E) :
    abcDerivRight α B b f t = 0 := by
  rw [abcDerivRight_def, Ioo_eq_empty_of_le h, setIntegral_empty, smul_zero]

/-- Reflection symmetry relating `abcDerivRight` and `abcDeriv` via $s \mapsto a + b - s$. -/
theorem abcDerivRight_eq_left_comp_sub (α B a b : ℝ) (f : ℝ → E) (t : ℝ) :
    abcDerivRight α B b f t = abcDeriv α B a (fun s ↦ f (a + b - s)) (a + b - t) := by
  rcases le_or_gt b t with hbt | htb
  · rw [abcDerivRight_of_le hbt, abcDeriv_of_le (by linarith)]
  · rw [abcDerivRight_def, abcDeriv_def, prabhakarIntegral_eq_intervalIntegral (by linarith),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le htb.le]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ ↦ Real.mittagLefflerOne α (-α / (1 - α) * (θ - t) ^ α) • deriv f θ) (a + b)
      (a := a) (b := a + b - t)
    rw [show a + b - (a + b - t) = t by ring, show a + b - a = b by ring] at hcomp
    rw [← hcomp, neg_smul, ← smul_neg, ← intervalIntegral.integral_neg]
    congr 1; refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hderiv : deriv (fun s ↦ f (a + b - s)) u = -deriv f (a + b - u) := by
      simpa [iteratedDeriv_one] using congrFun (iteratedDeriv_comp_const_sub 1 f (a + b)) u
    rw [hderiv, smul_neg, prabhakarKernel_one_one_eq, show a + b - t - u = a + b - u - t by ring]

/-- At the right basepoint $t = b$, `abcDerivRight α B b f b = 0`. -/
@[simp, grind =] theorem abcDerivRight_same (α B b : ℝ) (f : ℝ → E) : abcDerivRight α B b f b = 0 :=
  abcDerivRight_of_le le_rfl f

/-- `abcDerivRight` annihilates constant functions. -/
@[simp] theorem abcDerivRight_const (α B b : ℝ) (c : E) (t : ℝ) :
    abcDerivRight α B b (fun _ ↦ c) t = 0 := by
  rw [abcDerivRight_eq_left_comp_sub α B 0 b (fun _ ↦ c) t, abcDeriv_const]

/-- `abcDerivRight` maps the zero function to `0`. -/
@[simp, grind =] theorem abcDerivRight_zero (α B b t : ℝ) :
    abcDerivRight α B b (0 : ℝ → E) t = 0 := abcDerivRight_const α B b 0 t

/-- `abcDerivRight` commutes with negation. -/
@[simp, grind =] theorem abcDerivRight_neg (α B b : ℝ) (f : ℝ → E) (t : ℝ) :
    abcDerivRight α B b (-f) t = -abcDerivRight α B b f t := by
  simpa only [Pi.neg_apply] using (abcDerivRight_eq_left_comp_sub α B 0 b (-f) t).trans
    ((abcDeriv_neg α B 0 (fun s ↦ f (0 + b - s)) (0 + b - t)).trans
      (congrArg Neg.neg (abcDerivRight_eq_left_comp_sub α B 0 b f t).symm))

/-- `abcDerivRight` commutes with real scalar multiplication. -/
@[simp, grind =] theorem abcDerivRight_const_smul (α B b c : ℝ) (f : ℝ → E) (t : ℝ) :
    abcDerivRight α B b (c • f) t = c • abcDerivRight α B b f t := by
  simpa only [Pi.smul_apply] using (abcDerivRight_eq_left_comp_sub α B 0 b (c • f) t).trans
    ((abcDeriv_const_smul α B 0 c (fun s ↦ f (0 + b - s)) (0 + b - t)).trans
      (congrArg (c • ·) (abcDerivRight_eq_left_comp_sub α B 0 b f t).symm))

/-- Additivity of `abcDeriv` on $(a, t)$. -/
theorem abcDeriv_add {α B a t : ℝ} {f g : ℝ → E}
    (hf_diff : DifferentiableOn ℝ f (Ioo a t)) (hg_diff : DifferentiableOn ℝ g (Ioo a t))
    (hf_int : IntegrableOn
      (fun u ↦ Real.prabhakarKernel α 1 (-α / (1 - α)) 1 (t - u) • deriv f u) (Ioo a t))
    (hg_int : IntegrableOn
      (fun u ↦ Real.prabhakarKernel α 1 (-α / (1 - α)) 1 (t - u) • deriv g u) (Ioo a t)) :
    abcDeriv α B a (f + g) t = abcDeriv α B a f t + abcDeriv α B a g t := by
  rw [abcDeriv_def, abcDeriv_def, abcDeriv_def, ← smul_add, ← prabhakarIntegral_add hf_int hg_int]
  congr 1; exact prabhakarIntegral_congr fun u hu ↦
    deriv_add (hf_diff.differentiableAt (Ioo_mem_nhds hu.1 hu.2))
      (hg_diff.differentiableAt (Ioo_mem_nhds hu.1 hu.2))

/-- Subtractivity of `abcDeriv` on $(a, t)$. -/
theorem abcDeriv_sub {α B a t : ℝ} {f g : ℝ → E}
    (hf_diff : DifferentiableOn ℝ f (Ioo a t)) (hg_diff : DifferentiableOn ℝ g (Ioo a t))
    (hf_int : IntegrableOn
      (fun u ↦ Real.prabhakarKernel α 1 (-α / (1 - α)) 1 (t - u) • deriv f u) (Ioo a t))
    (hg_int : IntegrableOn
      (fun u ↦ Real.prabhakarKernel α 1 (-α / (1 - α)) 1 (t - u) • deriv g u) (Ioo a t)) :
    abcDeriv α B a (f - g) t = abcDeriv α B a f t - abcDeriv α B a g t := by
  rw [abcDeriv_def, abcDeriv_def, abcDeriv_def, ← smul_sub, ← prabhakarIntegral_sub hf_int hg_int]
  congr 1; exact prabhakarIntegral_congr fun u hu ↦
    deriv_sub (hf_diff.differentiableAt (Ioo_mem_nhds hu.1 hu.2))
      (hg_diff.differentiableAt (Ioo_mem_nhds hu.1 hu.2))

/-- Local congruence of `abcDeriv` from equality on $(a, t)$. -/
theorem abcDeriv_congr {α B a t : ℝ} {f g : ℝ → E} (h : EqOn f g (Ioo a t)) :
    abcDeriv α B a f t = abcDeriv α B a g t := by
  rw [abcDeriv_def, abcDeriv_def]; congr 1; exact prabhakarIntegral_congr (h.deriv isOpen_Ioo)

/-- Additivity of `abcDerivRight` on $(t, b)$. -/
theorem abcDerivRight_add {α B b t : ℝ} {f g : ℝ → E}
    (hf_diff : DifferentiableOn ℝ f (Ioo t b)) (hg_diff : DifferentiableOn ℝ g (Ioo t b))
    (hf_int : IntegrableOn
      (fun θ ↦ Real.mittagLefflerOne α (-α / (1 - α) * (θ - t) ^ α) • deriv f θ) (Ioo t b))
    (hg_int : IntegrableOn
      (fun θ ↦ Real.mittagLefflerOne α (-α / (1 - α) * (θ - t) ^ α) • deriv g θ) (Ioo t b)) :
    abcDerivRight α B b (f + g) t = abcDerivRight α B b f t + abcDerivRight α B b g t := by
  rw [abcDerivRight_def, abcDerivRight_def, abcDerivRight_def, ← smul_add,
    ← integral_add hf_int hg_int]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  rw [deriv_add (hf_diff.differentiableAt (Ioo_mem_nhds hθ.1 hθ.2))
    (hg_diff.differentiableAt (Ioo_mem_nhds hθ.1 hθ.2)), smul_add]

/-- Subtractivity of `abcDerivRight` on $(t, b)$. -/
theorem abcDerivRight_sub {α B b t : ℝ} {f g : ℝ → E}
    (hf_diff : DifferentiableOn ℝ f (Ioo t b)) (hg_diff : DifferentiableOn ℝ g (Ioo t b))
    (hf_int : IntegrableOn
      (fun θ ↦ Real.mittagLefflerOne α (-α / (1 - α) * (θ - t) ^ α) • deriv f θ) (Ioo t b))
    (hg_int : IntegrableOn
      (fun θ ↦ Real.mittagLefflerOne α (-α / (1 - α) * (θ - t) ^ α) • deriv g θ) (Ioo t b)) :
    abcDerivRight α B b (f - g) t = abcDerivRight α B b f t - abcDerivRight α B b g t := by
  rw [abcDerivRight_def, abcDerivRight_def, abcDerivRight_def, ← smul_sub,
    ← integral_sub hf_int hg_int]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  rw [deriv_sub (hf_diff.differentiableAt (Ioo_mem_nhds hθ.1 hθ.2))
    (hg_diff.differentiableAt (Ioo_mem_nhds hθ.1 hθ.2)), smul_sub]

/-- Local congruence of `abcDerivRight` from equality on $(t, b)$. -/
theorem abcDerivRight_congr {α B b t : ℝ} {f g : ℝ → E} (h : EqOn f g (Ioo t b)) :
    abcDerivRight α B b f t = abcDerivRight α B b g t := by
  rw [abcDerivRight_def, abcDerivRight_def]; congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ by rw [h.deriv isOpen_Ioo hθ]

/-- Continuity of `abcDeriv` on $[a, b]$. -/
theorem ContinuousOn.abcDeriv {α B a b : ℝ} {f : ℝ → E} (hα0 : 0 < α) (hab : a ≤ b)
    (hf_d : ContinuousOn (deriv f) (Icc a b)) : ContinuousOn (abcDeriv α B a f) (Icc a b) := by
  simpa only [funext (abcDeriv_eq_atanganaBaleanuCaputoDeriv α B a f)] using
    continuousOn_atanganaBaleanuCaputoDeriv hα0 hab (hf_d.intervalIntegrable_of_Icc hab)

/-- Continuity of `abcDerivRight` on $[a, b]$. -/
theorem ContinuousOn.abcDerivRight {α B a b : ℝ} {f : ℝ → E} (hα0 : 0 < α) (hab : a ≤ b)
    (hf_d : ContinuousOn (deriv f) (Icc a b)) :
    ContinuousOn (abcDerivRight α B b f) (Icc a b) := by
  rw [show MeasureTheory.abcDerivRight α B b f =
      fun t ↦ MeasureTheory.abcDeriv α B a (fun s ↦ f (a + b - s)) (a + b - t) from
    funext (abcDerivRight_eq_left_comp_sub α B a b f)]
  exact (ContinuousOn.abcDeriv hα0 hab (continuousOn_deriv_comp_add_sub hf_d)).comp
    (continuousOn_const.sub continuousOn_id) (mapsTo_add_sub_Icc a b)
end ABCDeriv

section InversionBarrierIBP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Volterra right-inverse for ABC derivatives**: on a real Banach space $E$, for
$0 < \alpha < 1$, $B \ne 0$, $f \in C^1([a, b]; E)$, and $t \in [a, b]$,
$(\prescript{\mathrm{AB}}{a}I^\alpha (\prescript{\mathrm{ABC}}{a}D^\alpha f))(t) = f(t) - f(a)$. -/
theorem abIntegral_abcDeriv [CompleteSpace E] {α B a b t : ℝ} {f : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : B ≠ 0) (hf_cont : ContinuousOn f (Icc a b))
    (hf_diff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ f s)
    (hf_deriv : ContinuousOn (deriv f) (Icc a b)) (ht : t ∈ Icc a b) :
    abIntegral α B a (abcDeriv α B a f) t = f t - f a := by
  let ω : ℝ := -α / (1 - α)
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have hsc1 : ((1 - α) / B) * (B / (1 - α)) = 1 := by field_simp [hB, h1α]
  have hsc2 : (α / B) * (B / (1 - α)) = α / (1 - α) := by field_simp [hB, h1α]
  have hsemi : riemannLiouvilleIntegral α a (abcDeriv α B a f) t =
      (B / (1 - α)) • prabhakarIntegral α (α + 1) ω 1 a (deriv f) t := by
    rw [show riemannLiouvilleIntegral α a (abcDeriv α B a f) t =
        (B / (1 - α)) • riemannLiouvilleIntegral α a (prabhakarIntegral α 1 ω 1 a (deriv f)) t by
      rw [← riemannLiouvilleIntegral_const_smul]
      exact riemannLiouvilleIntegral_congr fun s _ ↦ abcDeriv_def α B a f s,
      ← prabhakarIntegral_zero_gamma α α ω a (prabhakarIntegral α 1 ω 1 a (deriv f)) t,
      prabhakarIntegral_prabhakarIntegral hα0 hα0 zero_lt_one hf_deriv ht, zero_add]
  have hf_at : ContinuousOn (deriv f) (Icc a t) := hf_deriv.mono (Icc_subset_Icc_right ht.2)
  have hint1 : IntegrableOn (fun u ↦ Real.prabhakarKernel α 1 ω 1 (t - u) • deriv f u) (Ioo a t) :=
    integrableOn_prabhakarKernel_smul_of_continuousOn hα0 one_pos hf_at
  have hint2 : IntegrableOn
      (fun u ↦ (α / (1 - α)) • (Real.prabhakarKernel α (α + 1) ω 1 (t - u) • deriv f u))
      (Ioo a t) :=
    (integrableOn_prabhakarKernel_smul_of_continuousOn hα0 (add_pos hα0 one_pos) hf_at).smul
      (α / (1 - α))
  rw [abIntegral_def, abcDeriv_def, hsemi, smul_smul, smul_smul, hsc1, hsc2, one_smul,
    prabhakarIntegral_def, prabhakarIntegral_def, ← integral_smul, ← integral_add hint1 hint2,
    show (∫ u in Ioo a t, (Real.prabhakarKernel α 1 ω 1 (t - u) • deriv f u +
        (α / (1 - α)) • (Real.prabhakarKernel α (α + 1) ω 1 (t - u) • deriv f u))) =
        ∫ u in Ioo a t, deriv f u from
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        rw [smul_smul, ← add_smul, kernel_identity_ab hα0 hα1 (sub_pos.mpr hu.2), one_smul],
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hf_cont.mono (Icc_subset_Icc_right ht.2))
    (fun s hs ↦ (hf_diff s ⟨hs.1, hs.2.trans_le ht.2⟩).hasDerivAt)
    (hf_at.intervalIntegrable_of_Icc ht.1)

/-- **Left-inverse / initial-value defect for ABC derivatives**: on a real Banach space $E$, for
$0 < \alpha < 1$, $B \ne 0$, $g \in C^1([a, b]; E)$, and $t \in [a, b]$,
$(\prescript{\mathrm{ABC}}{a}D^\alpha (\prescript{\mathrm{AB}}{a}I^\alpha g))(t) =
g(t) - E_\alpha\!\left(-\frac{\alpha}{1 - \alpha}(t - a)^\alpha\right) g(a)$. -/
theorem abcDeriv_abIntegral [CompleteSpace E] {α B a b t : ℝ} {g : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : B ≠ 0) (hg_cont : ContinuousOn g (Icc a b))
    (hg_diff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ g s)
    (hg_deriv : ContinuousOn (deriv g) (Icc a b)) (ht : t ∈ Icc a b) :
    abcDeriv α B a (abIntegral α B a g) t =
      g t - Real.mittagLefflerOne α (-α / (1 - α) * (t - a) ^ α) • g a := by
  let ω : ℝ := -α / (1 - α)
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · simp [Real.zero_rpow hα0.ne']
  have hab : a ≤ b := ht.1.trans ht.2
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have hsc1 : (B / (1 - α)) * ((1 - α) / B) = 1 := by field_simp [hB, h1α]
  have hsc2 : (B / (1 - α)) * (α / B) = α / (1 - α) := by field_simp [hB, h1α]
  have hrl_rep : ∀ y ∈ Icc a b, riemannLiouvilleIntegral α a g y =
      ((y - a) ^ α / Real.Gamma (α + 1)) • g a +
        riemannLiouvilleIntegral 1 a (riemannLiouvilleIntegral α a (deriv g)) y := fun y hy ↦ by
    have hg_eq : EqOn g ((fun _ ↦ g a) + riemannLiouvilleIntegral 1 a (deriv g)) (Ioo a y) :=
      fun s hs ↦ by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le
          (hg_cont.mono (Icc_subset_Icc_right (hs.2.le.trans hy.2)))
          (fun u hu ↦ (hg_diff u ⟨hu.1, hu.2.trans (hs.2.trans_le hy.2)⟩).hasDerivAt)
          ((hg_deriv.mono (Icc_subset_Icc_right (hs.2.le.trans hy.2))).intervalIntegrable_of_Icc
            hs.1.le)
        dsimp only [Pi.add_apply]
        rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hs.1.le, hftc]; abel
    have hcont_rl := continuousOn_riemannLiouvilleIntegral zero_lt_one hy.1
      (hg_deriv.mono (Icc_subset_Icc_right hy.2))
    rw [riemannLiouvilleIntegral_congr hg_eq,
      riemannLiouvilleIntegral_add (continuousOn_const.riemannLiouvilleIntegrable hα0)
        (hcont_rl.riemannLiouvilleIntegrable hα0),
      riemannLiouvilleIntegral_const hα0 hy.1 (g a),
      riemannLiouvilleIntegral_riemannLiouvilleIntegral hα0 zero_lt_one hg_deriv hy, add_comm α 1,
      ← riemannLiouvilleIntegral_riemannLiouvilleIntegral zero_lt_one hα0 hg_deriv hy]
  have hrl_d_cont : ContinuousOn (riemannLiouvilleIntegral α a (deriv g)) (Icc a b) :=
    continuousOn_riemannLiouvilleIntegral hα0 hab hg_deriv
  have hderiv_eq : ∀ s ∈ Ioo a t, deriv (abIntegral α B a g) s =
      ((1 - α) / B) • deriv g s + (α / B) •
        (((s - a) ^ (α - 1) / Real.Gamma α) • g a + riemannLiouvilleIntegral α a (deriv g) s) :=
    fun s hs ↦ by
      have hs_ab : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hd_pow : HasDerivAt (fun y : ℝ ↦ ((y - a) ^ α / Real.Gamma (α + 1)) • g a)
          (((s - a) ^ (α - 1) / Real.Gamma α) • g a) s :=
        ((((hasDerivAt_id s).sub_const a).rpow_const (p := α)
          (Or.inl (sub_pos.mpr hs.1).ne')).div_const (Real.Gamma (α + 1)) |>.congr_deriv (by
            rw [Real.Gamma_add_one hα0.ne', id_eq]; field_simp [hα0.ne'])).smul_const (g a)
      have hd2 := (hd_pow.add (hasDerivAt_rlIntegral_one hs_ab
        (hrl_d_cont.mono Ioo_subset_Icc_self)
        (hrl_d_cont.intervalIntegrable_of_Icc hab))).congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds hs_ab.1 hs_ab.2] with y hy
            using hrl_rep y (Ioo_subset_Icc_self hy))
      exact ((((hg_diff s hs_ab).hasDerivAt.const_smul ((1 - α) / B)).add
        (hd2.const_smul (α / B))).congr_of_eventuallyEq
        (Eventually.of_forall (abIntegral_def α B a g))).deriv
  let T₁ : ℝ → E := fun s ↦ ((1 - α) / B) • deriv g s
  let T₂ : ℝ → E := fun s ↦ (α / B) • (((s - a) ^ (α - 1) / Real.Gamma α) • g a)
  let T₃ : ℝ → E := fun s ↦ (α / B) • riemannLiouvilleIntegral α a (deriv g) s
  have hker_cont : ContinuousOn (fun s ↦ Real.prabhakarKernel α 1 ω 1 (t - s)) (Icc a t) :=
    (Real.continuousOn_prabhakarKernel_Ici hα0 le_rfl ω 1).comp
      (continuousOn_const.sub continuousOn_id) fun _ hs ↦ sub_nonneg.mpr hs.2
  have hT1_int : IntegrableOn (fun s ↦ Real.prabhakarKernel α 1 ω 1 (t - s) • T₁ s) (Ioo a t) :=
    integrableOn_prabhakarKernel_smul_of_continuousOn hα0 one_pos
      (continuousOn_const.smul (hg_deriv.mono (Icc_subset_Icc_right ht.2)))
  have hT3_int : IntegrableOn (fun s ↦ Real.prabhakarKernel α 1 ω 1 (t - s) • T₃ s) (Ioo a t) :=
    integrableOn_prabhakarKernel_smul_of_continuousOn hα0 one_pos
      (continuousOn_const.smul (hrl_d_cont.mono (Icc_subset_Icc_right ht.2)))
  have hT2_int : IntegrableOn (fun s ↦ Real.prabhakarKernel α 1 ω 1 (t - s) • T₂ s) (Ioo a t) := by
    have hpow : IntervalIntegrable (fun s : ℝ ↦ (s - a) ^ (α - 1)) volume a t := by
      simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - a)
        (r := α - 1) (by linarith)).comp_sub_right a
    refine ((((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mp
      (hpow.continuousOn_mul (uIcc_of_le hlt.le ▸ hker_cont))).const_mul
      (α / B / Real.Gamma α)).smul_const (g a)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
    dsimp only [T₂]; rw [smul_smul, smul_smul]; congr 1; ring
  have hsplit : prabhakarIntegral α 1 ω 1 a (deriv (abIntegral α B a g)) t =
      prabhakarIntegral α 1 ω 1 a T₁ t + prabhakarIntegral α 1 ω 1 a T₂ t +
        prabhakarIntegral α 1 ω 1 a T₃ t := by
    rw [prabhakarIntegral_congr (g := T₁ + T₂ + T₃) fun s hs ↦ by
        dsimp only [Pi.add_apply, T₁, T₂, T₃]; rw [hderiv_eq s hs, smul_add]; abel,
      prabhakarIntegral_add _ hT3_int, prabhakarIntegral_add hT1_int hT2_int]
    exact (hT1_int.add hT2_int).congr_fun (fun s _ ↦ by dsimp only [Pi.add_apply]; rw [smul_add])
      measurableSet_Ioo
  have hp13 : (B / (1 - α)) • prabhakarIntegral α 1 ω 1 a T₁ t +
      (B / (1 - α)) • prabhakarIntegral α 1 ω 1 a T₃ t = g t - g a := by
    have hp1 : (B / (1 - α)) • prabhakarIntegral α 1 ω 1 a T₁ t =
        prabhakarIntegral α 1 ω 1 a (deriv g) t := by
      change (B / (1 - α)) • prabhakarIntegral α 1 ω 1 a (((1 - α) / B) • deriv g) t = _
      rw [prabhakarIntegral_const_smul, smul_smul, hsc1, one_smul]
    have hp3 : (B / (1 - α)) • prabhakarIntegral α 1 ω 1 a T₃ t =
        (α / (1 - α)) • prabhakarIntegral α (α + 1) ω 1 a (deriv g) t := by
      change (B / (1 - α)) •
          prabhakarIntegral α 1 ω 1 a ((α / B) • riemannLiouvilleIntegral α a (deriv g)) t = _
      rw [prabhakarIntegral_const_smul, smul_smul, hsc2,
        show riemannLiouvilleIntegral α a (deriv g) = prabhakarIntegral α α ω 0 a (deriv g) from
          funext fun y ↦ (prabhakarIntegral_zero_gamma α α ω a (deriv g) y).symm,
        prabhakarIntegral_prabhakarIntegral hα0 one_pos hα0 hg_deriv ht, add_zero, add_comm 1 α]
    have hinv := abIntegral_abcDeriv (B := 1 - α) hα0 hα1 h1α hg_cont hg_diff hg_deriv ht
    rw [abIntegral_def, show abcDeriv α (1 - α) a g = prabhakarIntegral α 1 ω 1 a (deriv g) from
        funext fun y ↦ by rw [abcDeriv_def, div_self h1α, one_smul],
      div_self h1α, one_smul, ← prabhakarIntegral_zero_gamma α α ω a _ t,
      prabhakarIntegral_prabhakarIntegral hα0 hα0 one_pos hg_deriv ht, zero_add] at hinv
    rwa [hp1, hp3]
  have hp2 : (B / (1 - α)) • prabhakarIntegral α 1 ω 1 a T₂ t =
      g a - Real.mittagLefflerOne α (ω * (t - a) ^ α) • g a := by
    have hpull : prabhakarIntegral α 1 ω 1 a T₂ t =
        ((α / B) * prabhakarIntegral α 1 ω 1 a
          (fun s ↦ Real.prabhakarKernel α α ω 0 (s - a)) t) • g a := by
      rw [prabhakarIntegral_def, prabhakarIntegral_def, ← integral_const_mul, ← integral_smul_const]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      dsimp only [T₂]; rw [Real.prabhakarKernel_zero_gamma, smul_eq_mul, smul_smul, smul_smul]
      congr 1; ring
    rw [hpull, prabhakarIntegral_prabhakarKernel_sub hα0 one_pos hα0 hlt, add_zero, add_comm 1 α,
      smul_smul, ← mul_assoc, hsc2]
    have hk := kernel_identity_ab hα0 hα1 (sub_pos.mpr hlt); rw [prabhakarKernel_one_one_eq] at hk
    rw [show (α / (1 - α)) * Real.prabhakarKernel α (α + 1) ω 1 (t - a) =
        1 - Real.mittagLefflerOne α (ω * (t - a) ^ α) by linarith, sub_smul, one_smul]
  rw [abcDeriv_def, hsplit, smul_add, smul_add, add_right_comm, hp13, hp2]; abel

/-- **Right-sided Volterra right-inverse for ABC derivatives**: for $0 < \alpha < 1$, $B \ne 0$,
$f \in C^1([a, b]; E)$, and $t \in [a, b]$,
$(\prescript{\mathrm{AB}}{}I_{b^-}^\alpha (\prescript{\mathrm{ABC}}{}D_{b^-}^\alpha f))(t) =
f(t) - f(b)$. -/
theorem abIntegralRight_abcDerivRight [CompleteSpace E] {α B a b t : ℝ} {f : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : B ≠ 0) (hf_cont : ContinuousOn f (Icc a b))
    (hf_diff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ f s)
    (hf_deriv : ContinuousOn (deriv f) (Icc a b)) (ht : t ∈ Icc a b) :
    abIntegralRight α B b (abcDerivRight α B b f) t = f t - f b := by
  let g : ℝ → E := fun s ↦ f (a + b - s)
  rw [abIntegralRight_eq_left_comp_sub α B a b (abcDerivRight α B b f) t,
    show (fun s ↦ abcDerivRight α B b f (a + b - s)) = abcDeriv α B a g from funext fun s ↦ by
      rw [abcDerivRight_eq_left_comp_sub α B a b f (a + b - s),
        show a + b - (a + b - s) = s by ring],
    abIntegral_abcDeriv (f := g) (t := a + b - t) hα0 hα1 hB
      (hf_cont.comp (continuousOn_const.sub continuousOn_id) (mapsTo_add_sub_Icc a b))
      (fun s hs ↦ (hf_diff (a + b - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s
        (differentiableAt_id.const_sub (a + b)))
      (continuousOn_deriv_comp_add_sub hf_deriv) (mapsTo_add_sub_Icc a b ht)]
  dsimp only [g]; rw [show a + b - (a + b - t) = t by ring, show a + b - a = b by ring]

/-- **Right-sided left-inverse / terminal-value defect for ABC derivatives**: for $0 < \alpha < 1$,
$B \ne 0$, $g \in C^1([a, b]; E)$, and $t \in [a, b]$,
$(\prescript{\mathrm{ABC}}{}D_{b^-}^\alpha (\prescript{\mathrm{AB}}{}I_{b^-}^\alpha g))(t) =
g(t) - E_\alpha\!\left(-\frac{\alpha}{1 - \alpha}(b - t)^\alpha\right) g(b)$. -/
theorem abcDerivRight_abIntegralRight [CompleteSpace E] {α B a b t : ℝ} {g : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : B ≠ 0) (hg_cont : ContinuousOn g (Icc a b))
    (hg_diff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ g s)
    (hg_deriv : ContinuousOn (deriv g) (Icc a b)) (ht : t ∈ Icc a b) :
    abcDerivRight α B b (abIntegralRight α B b g) t =
      g t - Real.mittagLefflerOne α (-α / (1 - α) * (b - t) ^ α) • g b := by
  let h : ℝ → E := fun s ↦ g (a + b - s)
  rw [abcDerivRight_eq_left_comp_sub α B a b (abIntegralRight α B b g) t,
    show (fun s ↦ abIntegralRight α B b g (a + b - s)) = abIntegral α B a h from funext fun s ↦ by
      rw [abIntegralRight_eq_left_comp_sub α B a b g (a + b - s),
        show a + b - (a + b - s) = s by ring],
    abcDeriv_abIntegral (g := h) (t := a + b - t) hα0 hα1 hB
      (hg_cont.comp (continuousOn_const.sub continuousOn_id) (mapsTo_add_sub_Icc a b))
      (fun s hs ↦ (hg_diff (a + b - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s
        (differentiableAt_id.const_sub (a + b)))
      (continuousOn_deriv_comp_add_sub hg_deriv) (mapsTo_add_sub_Icc a b ht)]
  dsimp only [h]; rw [show a + b - (a + b - t) = t by ring,
    show a + b - t - a = b - t by ring, show a + b - a = b by ring]

/-- **Positivity barrier**: if $f \in C^1([a, t_0]; \mathbb{R})$ satisfies $f \ge 0$ on $(a, t_0)$
and $f(t_0) = 0$ at $t_0 > a$, then for $0 < \alpha < 1$ and $B \ge 0$,
$(\prescript{\mathrm{ABC}}{a}D^\alpha f)(t_0) \le
-\frac{B}{1 - \alpha} E_\alpha\!\left(-\frac{\alpha}{1 - \alpha}(t_0 - a)^\alpha\right) f(a)$. -/
theorem abcDeriv_nonpos_of_nonneg_of_eq_zero {α B a t₀ : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 ≤ B) (hat : a < t₀) (hf_cont : ContinuousOn f (Icc a t₀))
    (hf_diff : ∀ s ∈ Ioo a t₀, DifferentiableAt ℝ f s)
    (hf_deriv : ContinuousOn (deriv f) (Icc a t₀))
    (hf_nonneg : ∀ θ ∈ Ioo a t₀, 0 ≤ f θ) (hf_zero : f t₀ = 0) :
    abcDeriv α B a f t₀ ≤
      -(B / (1 - α)) * Real.mittagLefflerOne α (-α / (1 - α) * (t₀ - a) ^ α) * f a := by
  let c : ℝ := α / (1 - α)
  let K : ℝ → ℝ := fun θ ↦ Real.mittagLefflerOne α (-(c * (t₀ - θ) ^ α))
  let K' : ℝ → ℝ := fun θ ↦ c * (t₀ - θ) ^ (α - 1) * Real.mittagLeffler α α (-(c * (t₀ - θ) ^ α))
  have hc_nn : 0 ≤ c := div_nonneg hα0.le (sub_pos.mpr hα1).le
  have hK_cont : ContinuousOn K (Icc a t₀) :=
    ((Real.contDiff_mittagLefflerOne hα0).continuous.comp
      ((continuous_const.mul ((continuous_const.sub continuous_id).rpow_const fun _ ↦
        Or.inr hα0.le)).neg)).continuousOn
  have hK_deriv : ∀ θ ∈ Ioo a t₀, HasDerivAt K (K' θ) θ := fun θ hθ ↦
    (Real.hasDerivAt_mittagLefflerOne_neg_mul_rpow_comp hα0 c (sub_pos.mpr hθ.2)
      ((hasDerivAt_id θ).const_sub t₀)).congr_deriv (by dsimp only [K']; ring)
  have hK'_int : IntervalIntegrable K' volume a t₀ := by
    have hpow : IntervalIntegrable (fun θ : ℝ ↦ (t₀ - θ) ^ (α - 1)) volume a t₀ := by
      simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t₀ - a)
        (r := α - 1) (by linarith)).comp_sub_left t₀).symm
    have hml_cont : ContinuousOn
        (fun θ ↦ c * Real.mittagLeffler α α (-(c * (t₀ - θ) ^ α))) (Icc a t₀) :=
      continuousOn_const.mul ((Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
        ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦
          Or.inr hα0.le)).neg))
    exact (hpow.continuousOn_mul (uIcc_of_le hat.le ▸ hml_cont)).congr_uIoo fun θ _ ↦ by
      dsimp only [K']; ring
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (uIcc_of_le hat.le ▸ hK_cont) (uIcc_of_le hat.le ▸ hf_cont)
    (by simpa [min_eq_left hat.le, max_eq_right hat.le] using hK_deriv)
    (by simpa [min_eq_left hat.le, max_eq_right hat.le] using fun θ hθ ↦ (hf_diff θ hθ).hasDerivAt)
    hK'_int (hf_deriv.intervalIntegrable_of_Icc hat.le)
  have hrem_nn : 0 ≤ ∫ θ in a..t₀, K' θ * f θ := by
    rw [intervalIntegral.integral_of_le hat.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonneg measurableSet_Ioo fun θ hθ ↦ ?_
    have h1 : 0 ≤ (t₀ - θ) ^ (α - 1) := Real.rpow_nonneg (sub_pos.mpr hθ.2).le _
    have h2 : 0 ≤ Real.mittagLeffler α α (-(c * (t₀ - θ) ^ α)) :=
      (Real.mittagLeffler_neg_pos hα0 hα1.le le_rfl
        (mul_nonneg hc_nn (Real.rpow_nonneg (sub_pos.mpr hθ.2).le α))).le
    have h3 : 0 ≤ f θ := hf_nonneg θ hθ
    dsimp only [K']; positivity
  have hker_eq : (∫ θ in Ioo a t₀, Real.prabhakarKernel α 1 (-α / (1 - α)) 1 (t₀ - θ) • deriv f θ) =
      ∫ θ in a..t₀, K θ * deriv f θ := by
    rw [intervalIntegral.integral_of_le hat.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    rw [smul_eq_mul, prabhakarKernel_one_one_eq]; dsimp only [K, c]; ring_nf
  have hKa : K a = Real.mittagLefflerOne α (-α / (1 - α) * (t₀ - a) ^ α) := by
    dsimp only [K, c]; ring_nf
  rw [abcDeriv_def, prabhakarIntegral_def, smul_eq_mul, hker_eq, hibp, hf_zero, mul_zero,
    zero_sub, hKa]
  exact (mul_le_mul_of_nonneg_left (by linarith :
      -(Real.mittagLefflerOne α (-α / (1 - α) * (t₀ - a) ^ α) * f a) - ∫ θ in a..t₀, K' θ * f θ ≤
        -(Real.mittagLefflerOne α (-α / (1 - α) * (t₀ - a) ^ α) * f a))
    (div_nonneg hB (sub_pos.mpr hα1).le)).trans_eq (by ring)

private lemma integral_inner_rlIntegral_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {α a b : ℝ} {p g : ℝ → H} (hα0 : 0 < α) (hab : a ≤ b)
    (hp_cont : ContinuousOn p (Icc a b)) (hg_cont : ContinuousOn g (Icc a b)) :
    (∫ t in a..b, ⟪p t, riemannLiouvilleIntegral α a g t⟫_ℝ) =
      ∫ t in a..b, ⟪riemannLiouvilleIntegralRight α b p t, g t⟫_ℝ := by
  let F : ℝ × ℝ → ℝ := fun q ↦ (Real.Gamma α)⁻¹ * ⟪p q.1, g q.2⟫_ℝ
  have hF : ContinuousOn F (Icc a b ×ˢ Icc a b) :=
    continuousOn_const.mul (continuous_inner.comp_continuousOn (ContinuousOn.prodMk
      (hp_cont.comp continuousOn_fst fun _ (hq : _ ∈ Icc a b ×ˢ Icc a b) ↦ hq.1)
      (hg_cont.comp continuousOn_snd fun _ (hq : _ ∈ Icc a b ×ˢ Icc a b) ↦ hq.2)))
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    show (∫ t in Ioo a b, ⟪p t, riemannLiouvilleIntegral α a g t⟫_ℝ) =
        ∫ t in Ioo a b, ∫ u in Ioo a t, (t - u) ^ (α - 1) • F (t, u) from
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        rw [riemannLiouvilleIntegral_def, inner_setIntegral_right (p t)
          ((hg_cont.mono (Icc_subset_Icc_right ht.2.le)).riemannLiouvilleIntegrable hα0)]
        exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
          dsimp only [F]; rw [inner_smul_right, smul_eq_mul, div_eq_mul_inv]; ring,
    integral_Ioo_swap_rpow_smul hα0 hF]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hmaps : MapsTo (fun s : ℝ ↦ a + b - s) (Icc a (a + b - u)) (Icc a b) := fun _ hs ↦
    ⟨by linarith [hs.2, hu.1], by linarith [hs.1]⟩
  rw [riemannLiouvilleIntegralRight_def, inner_setIntegral_left (g u)
    (riemannLiouvilleIntegrableRight_iff.mp
      ((riemannLiouvilleIntegrableRight_iff_left_comp_sub α a b p u).mpr
        ((hp_cont.comp (continuousOn_const.sub continuousOn_id)
          hmaps).riemannLiouvilleIntegrable hα0)))]
  exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
    dsimp only [F]; rw [inner_smul_left, smul_eq_mul, div_eq_mul_inv]
    simp only [RCLike.conj_to_real]; ring

/-- **$L^2$ adjointness of left- and right-sided AB fractional integrals** on a real Hilbert space
$H$: for $\alpha > 0$, $a \le b$, and continuous $p, g$ on $[a, b]$,
$\int_a^b \langle p(t), (\prescript{\mathrm{AB}}{a}I^\alpha g)(t)\rangle\,\mathrm{d}t =
\int_a^b \langle (\prescript{\mathrm{AB}}{}I_{b^-}^\alpha p)(t), g(t)\rangle\,\mathrm{d}t$. -/
theorem integral_inner_abIntegral_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {α B a b : ℝ} {p g : ℝ → H} (hα0 : 0 < α) (hab : a ≤ b)
    (hp_cont : ContinuousOn p (Icc a b)) (hg_cont : ContinuousOn g (Icc a b)) :
    (∫ t in a..b, ⟪p t, abIntegral α B a g t⟫_ℝ) =
      ∫ t in a..b, ⟪abIntegralRight α B b p t, g t⟫_ℝ := by
  have hrl_g := continuousOn_riemannLiouvilleIntegral hα0 hab hg_cont
  have hrl_p : ContinuousOn (riemannLiouvilleIntegralRight α b p) (Icc a b) := by
    rw [show riemannLiouvilleIntegralRight α b p =
        fun t ↦ riemannLiouvilleIntegral α a (fun s ↦ p (a + b - s)) (a + b - t) from
      funext (riemannLiouvilleIntegralRight_eq_left_comp_sub α a b p)]
    exact (continuousOn_riemannLiouvilleIntegral hα0 hab
      (hp_cont.comp (continuousOn_const.sub continuousOn_id) (mapsTo_add_sub_Icc a b))).comp
      (continuousOn_const.sub continuousOn_id) (mapsTo_add_sub_Icc a b)
  have h1_int : IntervalIntegrable (fun t ↦ ((1 - α) / B) * ⟪p t, g t⟫_ℝ) volume a b :=
    ((continuous_inner.comp_continuousOn (hp_cont.prodMk hg_cont)).const_mul
      ((1 - α) / B)).intervalIntegrable_of_Icc hab
  have h2_lhs : IntervalIntegrable
      (fun t ↦ (α / B) * ⟪p t, riemannLiouvilleIntegral α a g t⟫_ℝ) volume a b :=
    ((continuous_inner.comp_continuousOn (hp_cont.prodMk hrl_g)).const_mul
      (α / B)).intervalIntegrable_of_Icc hab
  have h2_rhs : IntervalIntegrable
      (fun t ↦ (α / B) * ⟪riemannLiouvilleIntegralRight α b p t, g t⟫_ℝ) volume a b :=
    ((continuous_inner.comp_continuousOn (hrl_p.prodMk hg_cont)).const_mul
      (α / B)).intervalIntegrable_of_Icc hab
  rw [show (∫ t in a..b, ⟪p t, abIntegral α B a g t⟫_ℝ) =
      ∫ t in a..b, (((1 - α) / B) * ⟪p t, g t⟫_ℝ +
        (α / B) * ⟪p t, riemannLiouvilleIntegral α a g t⟫_ℝ) from
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [abIntegral_def, inner_add_right, inner_smul_right, inner_smul_right],
    intervalIntegral.integral_add h1_int h2_lhs,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    show (∫ t in a..b, ⟪abIntegralRight α B b p t, g t⟫_ℝ) =
      ∫ t in a..b, (((1 - α) / B) * ⟪p t, g t⟫_ℝ +
        (α / B) * ⟪riemannLiouvilleIntegralRight α b p t, g t⟫_ℝ) from
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [abIntegralRight_def, inner_add_left, inner_smul_left, inner_smul_left]; simp,
    intervalIntegral.integral_add h1_int h2_rhs,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_inner_rlIntegral_eq hα0 hab hp_cont hg_cont]

/-- **Fractional inner-product integration by parts** for ABC derivatives: if $x, p \in C^1([a, b])$
with $p(b) = 0$ and $\alpha > 0$, then $\int_a^b \langle p(t), (\prescript{\mathrm{ABC}}{a}D^\alpha
x)(t)\rangle\,\mathrm{d}t = \int_a^b \langle (\prescript{\mathrm{ABC}}{}D_{b^-}^\alpha p)(t),
x(t) - x(a)\rangle\,\mathrm{d}t$. -/
theorem integral_inner_abcDeriv_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {α B a b : ℝ} {x p : ℝ → H} (hα0 : 0 < α) (hab : a ≤ b)
    (hx_cont : ContinuousOn x (Icc a b)) (hx_diff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ x s)
    (hx_deriv : ContinuousOn (deriv x) (Icc a b)) (hp_cont : ContinuousOn p (Icc a b))
    (hp_diff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ p s)
    (hp_deriv : ContinuousOn (deriv p) (Icc a b)) (hpb : p b = 0) :
    (∫ t in a..b, ⟪p t, abcDeriv α B a x t⟫_ℝ) =
      ∫ t in a..b, ⟪abcDerivRight α B b p t, x t - x a⟫_ℝ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  by_cases hα1 : 1 - α = 0
  · simp [abcDeriv_def, abcDerivRight_def, hα1]
  let K : ℝ → ℝ := fun u ↦ Real.mittagLefflerOne α (-α / (1 - α) * u ^ α)
  have hK_cont : Continuous K := (Real.contDiff_mittagLefflerOne hα0).continuous.comp
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le))
  have hx_ftc : ∀ θ ∈ Icc a b, x θ - x a = ∫ u in Ioo a θ, deriv x u := fun θ hθ ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hθ.1]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1
      (hx_cont.mono (Icc_subset_Icc_right hθ.2))
      (fun s hs ↦ (hx_diff s ⟨hs.1, hs.2.trans_le hθ.2⟩).hasDerivAt)
      ((hx_deriv.mono (Icc_subset_Icc_right hθ.2)).intervalIntegrable_of_Icc hθ.1)).symm
  have hp_ftc : ∀ t ∈ Icc a b, p t = -∫ s in Ioo t b, deriv p s := fun t ht ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.2]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2
      (hp_cont.mono (Icc_subset_Icc ht.1 le_rfl))
      (fun s hs ↦ (hp_diff s ⟨ht.1.trans_lt hs.1, hs.2⟩).hasDerivAt)
      ((hp_deriv.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2)
    rw [hpb, zero_sub] at hftc; exact (neg_eq_iff_eq_neg.mpr hftc).symm
  have hlhs_eq : (∫ t in a..b, ⟪p t, abcDeriv α B a x t⟫_ℝ) =
      (B / (1 - α)) * ∫ u in Ioo a b, ⟪∫ t in Ioo u b, K (t - u) • p t, deriv x u⟫_ℝ := by
    rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo,
      show (∫ t in Ioo a b, ⟪p t, abcDeriv α B a x t⟫_ℝ) =
          ∫ t in Ioo a b, (B / (1 - α)) * ⟪p t, ∫ u in Ioo a t, K (t - u) • deriv x u⟫_ℝ from
        setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
          rw [abcDeriv_def, inner_smul_right, prabhakarIntegral_def]
          congr 2; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
            rw [prabhakarKernel_one_one_eq],
      integral_const_mul, swap_inner_kernel hK_cont hp_cont hx_deriv]
  let I : ℝ → H := fun θ ↦ ∫ s in Ioo θ b, K (s - θ) • deriv p s
  have hI_cont : ContinuousOn I (Icc a b) := by
    rw [show I = abcDerivRight α (-(1 - α)) b p from funext fun θ ↦ by
      dsimp only [I]; rw [abcDerivRight_def, neg_div, neg_neg, div_self hα1, one_smul]]
    exact ContinuousOn.abcDerivRight hα0 hlt.le hp_deriv
  have hrhs_eq : (∫ θ in a..b, ⟪abcDerivRight α B b p θ, x θ - x a⟫_ℝ) =
      (-(B / (1 - α))) * ∫ u in Ioo a b, ⟪∫ θ in Ioo u b, I θ, deriv x u⟫_ℝ := by
    rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo,
      show (∫ θ in Ioo a b, ⟪abcDerivRight α B b p θ, x θ - x a⟫_ℝ) =
          ∫ θ in Ioo a b, (-(B / (1 - α))) * ⟪I θ, ∫ u in Ioo a θ, (1 : ℝ) • deriv x u⟫_ℝ from
        setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ by
          simp only [abcDerivRight_def, inner_smul_left, hx_ftc θ (Ioo_subset_Icc_self hθ),
            RCLike.conj_to_real, one_smul, I, K],
      integral_const_mul, swap_inner_kernel continuous_const hI_cont hx_deriv]
    simp only [one_smul]
  have hinner_swap : ∀ u ∈ Ioo a b, (∫ t in Ioo u b, K (t - u) • p t) = -∫ θ in Ioo u b, I θ :=
    fun u hu ↦ by
      have hG_lhs : ContinuousOn (fun q : ℝ × ℝ ↦ K (q.2 - u) • deriv p q.1)
          (Icc u b ×ˢ Icc u b) :=
        (hK_cont.comp_continuousOn (continuousOn_snd.sub continuousOn_const)).smul
          (hp_deriv.comp continuousOn_fst fun _ hq ↦ ⟨hu.1.le.trans hq.1.1, hq.1.2⟩)
      have hG_rhs : ContinuousOn (fun q : ℝ × ℝ ↦ K (q.1 - q.2) • deriv p q.1)
          (Icc u b ×ˢ Icc u b) :=
        (hK_cont.comp_continuousOn (continuousOn_fst.sub continuousOn_snd)).smul
          (hp_deriv.comp continuousOn_fst fun _ hq ↦ ⟨hu.1.le.trans hq.1.1, hq.1.2⟩)
      rw [show (∫ t in Ioo u b, K (t - u) • p t) =
            -∫ t in Ioo u b, ∫ s in Ioo t b, K (t - u) • deriv p s by
          rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
            rw [hp_ftc t ⟨hu.1.le.trans ht.1.le, ht.2.le⟩, smul_neg, integral_smul],
        ← integral_Ioo_swap_continuousOn hG_lhs, ← integral_Ioo_swap_continuousOn hG_rhs]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      dsimp only; rw [integral_smul_const, integral_smul_const]; congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hs.1.le, ← intervalIntegral.integral_of_le hs.1.le]
      have hcomp := intervalIntegral.integral_comp_sub_left (fun t ↦ K (t - u)) (u + s)
        (a := u) (b := s)
      rw [show u + s - s = u by ring, show u + s - u = s by ring] at hcomp
      rw [← hcomp]; exact intervalIntegral.integral_congr fun θ _ ↦ by
        rw [show u + s - θ - u = s - θ by ring]
  rw [hlhs_eq, hrhs_eq, show (∫ u in Ioo a b, ⟪∫ t in Ioo u b, K (t - u) • p t, deriv x u⟫_ℝ) =
      -∫ u in Ioo a b, ⟪∫ θ in Ioo u b, I θ, deriv x u⟫_ℝ by
    rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      rw [hinner_swap u hu, inner_neg_left]]
  ring
end InversionBarrierIBP
end MeasureTheory
