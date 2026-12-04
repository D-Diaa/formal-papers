module

public import PaperLib.Analysis.IntegralEquation.HalfLineVolterra

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Half-Line Causal Volterra Deconvolution and Reciprocal Resolvent Duality

Signed half-line causal convolution algebra, exponential tilting, Young $L^1([0, \infty))$
norm inequality and multiplicativity, unconditional causal Volterra deconvolution on
$L^1_{\mathrm{loc}}([0, \infty))$, direct, primitive, and Stieltjes/measure integrated Volterra
inversion, reciprocal positivity and subcriticality duality, and concrete exponential and step
kernel witnesses.

## Main declarations

`halfLineConv_sub_left`, `halfLineConv_sub_right`, `halfLineConv_const_mul_left`,
`halfLineConv_const_mul_right`, `exp_mul_halfLineConv`, `integrableOn_halfLineConv_Ici_of_signed`,
`setIntegral_Ici_abs_halfLineConv_le`, `setIntegral_Ici_halfLineConv_of_signed`,
`ae_halfLineConv_assoc`, `halfLineConvIter`, `halfLineDeconv`, `measurable_halfLineDeconv`,
`ae_summable_halfLineDeconv`, `integrableOn_halfLineDeconv_Icc`, `ae_halfLineDeconv_add_conv_eq`,
`ae_eq_sub_halfLineConv_halfLineDeconv`, `primitive_halfLineDeconv_add_conv_eq`,
`primitive_halfLineDeconv_eq_sub_conv`, `setIntegral_Ioc_eq_of_integrated_volterra_measure`,
`halfLineDeconvPos`, `ae_halfLineDeconv_le_of_ae_nonneg`, `integrableOn_halfLineDeconvPos_Ici`,
`setIntegral_Ici_halfLineDeconvPos`, `setIntegral_Ici_halfLineDeconvPos_lt_one`,
`ae_eq_halfLineResolvent_halfLineDeconvPos`, `ae_halfLineDeconv_half_exp`,
`not_ae_nonneg_halfLineDeconv_indicator_Icc_one`.
-/

public section
noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### 1. Signed Half-Line Convolution Algebra, Exponential Tilting, and Young $L^1$ Theory -/

section SignedConv

private lemma iUnion_Icc_nat_eq_Ici : (⋃ N : ℕ, Set.Icc (0 : ℝ) N) = Set.Ici 0 :=
  Set.Subset.antisymm (Set.iUnion_subset fun _ ↦ Set.Icc_subset_Ici_self) fun x hx ↦
    Set.mem_iUnion.mpr ⟨⌈x⌉₊, hx, Nat.le_ceil x⟩

private lemma setIntegral_Icc_reflect {F : ℝ → ℝ → ℝ} (x : ℝ) :
    ∫ y in Set.Icc 0 x, F y (x - y) = ∫ y in Set.Icc 0 x, F (x - y) y := by
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
    ← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Set.Icc 0 x
  · have hxy : x - y ∈ Set.Icc 0 x := ⟨sub_nonneg.mpr hy.2, sub_le_self x hy.1⟩
    simp [Set.indicator_of_mem hy, Set.indicator_of_mem hxy]
  · have hxy : x - y ∉ Set.Icc 0 x := fun h ↦ hy ⟨by linarith [h.2], by linarith [h.1]⟩
    simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hxy]

/-- Left subtraction linearity of `halfLineConv` when both integrands are integrable on $[0, x]$. -/
theorem halfLineConv_sub_left {f₁ f₂ g : ℝ → ℝ} {x : ℝ}
    (h₁ : IntegrableOn (fun y ↦ f₁ y * g (x - y)) (Set.Icc 0 x))
    (h₂ : IntegrableOn (fun y ↦ f₂ y * g (x - y)) (Set.Icc 0 x)) :
    halfLineConv (f₁ - f₂) g x = halfLineConv f₁ g x - halfLineConv f₂ g x := by
  simp only [halfLineConv_apply, Pi.sub_apply, sub_mul]; exact integral_sub h₁ h₂

/-- Right subtraction linearity of `halfLineConv` when both integrands are integrable on
$[0, x]$. -/
theorem halfLineConv_sub_right {f g₁ g₂ : ℝ → ℝ} {x : ℝ}
    (h₁ : IntegrableOn (fun y ↦ f y * g₁ (x - y)) (Set.Icc 0 x))
    (h₂ : IntegrableOn (fun y ↦ f y * g₂ (x - y)) (Set.Icc 0 x)) :
    halfLineConv f (g₁ - g₂) x = halfLineConv f g₁ x - halfLineConv f g₂ x := by
  simp only [halfLineConv_apply, Pi.sub_apply, mul_sub]; exact integral_sub h₁ h₂

/-- Left scalar multiplication homogeneity of `halfLineConv` on function-space scalar multiples
(convenience alias for `halfLineConv_const_mul`). -/
theorem halfLineConv_const_mul_left (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    halfLineConv (c • f) g x = c * halfLineConv f g x :=
  halfLineConv_const_mul c f g x

/-- Right scalar multiplication homogeneity of `halfLineConv` on function-space scalar multiples
(convenience alias for `halfLineConv_mul_const`). -/
theorem halfLineConv_const_mul_right (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    halfLineConv f (c • g) x = c * halfLineConv f g x :=
  halfLineConv_mul_const c f g x

/-- Exponential tilting commutes with causal half-line convolution at every
$x, \alpha \in \mathbb{R}$. -/
theorem exp_mul_halfLineConv (f g : ℝ → ℝ) (α x : ℝ) :
    Real.exp (-α * x) * halfLineConv f g x =
      halfLineConv (fun y ↦ Real.exp (-α * y) * f y) (fun y ↦ Real.exp (-α * y) * g y) x := by
  rw [halfLineConv_apply, halfLineConv_apply, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
  have hexp : Real.exp (-α * x) = Real.exp (-α * y) * Real.exp (-α * (x - y)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- Pointwise triangle inequality for causal half-line convolution. -/
theorem abs_halfLineConv_le (f g : ℝ → ℝ) (x : ℝ) :
    |halfLineConv f g x| ≤ halfLineConv (fun y ↦ |f y|) (fun y ↦ |g y|) x := by
  rw [halfLineConv_apply, halfLineConv_apply]
  exact abs_integral_le_integral_abs.trans_eq
    (setIntegral_congr_fun measurableSet_Icc fun y _ ↦ abs_mul (f y) (g (x - y)))

/-- `halfLineConv` depends on $f, g$ on $[0, T]$ only through their restrictions to $[0, T]$. -/
theorem halfLineConv_indicator_Icc {f g : ℝ → ℝ} {T x : ℝ} (hx : x ≤ T) :
    halfLineConv ((Set.Icc 0 T).indicator f) ((Set.Icc 0 T).indicator g) x =
      halfLineConv f g x := by
  rw [halfLineConv_apply, halfLineConv_apply]
  exact setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
    rw [Set.indicator_of_mem (⟨hy.1, hy.2.trans hx⟩ : y ∈ Set.Icc 0 T),
      Set.indicator_of_mem (⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1).trans hx⟩ :
        x - y ∈ Set.Icc 0 T)]

/-- `halfLineConv` depends on $f$ on $[0, T]$ only through its restriction to $[0, T]$. -/
theorem halfLineConv_indicator_Icc_left {f g : ℝ → ℝ} {T x : ℝ} (hx : x ≤ T) :
    halfLineConv ((Set.Icc 0 T).indicator f) g x = halfLineConv f g x := by
  rw [halfLineConv_apply, halfLineConv_apply]
  exact setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
    rw [Set.indicator_of_mem (⟨hy.1, hy.2.trans hx⟩ : y ∈ Set.Icc 0 T)]

/-- `halfLineConv` depends on $g$ on $[0, T]$ only through its restriction to $[0, T]$. -/
theorem halfLineConv_indicator_Icc_right {f g : ℝ → ℝ} {T x : ℝ} (hx : x ≤ T) :
    halfLineConv f ((Set.Icc 0 T).indicator g) x = halfLineConv f g x := by
  rw [halfLineConv_apply, halfLineConv_apply]
  exact setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
    rw [Set.indicator_of_mem (⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1).trans hx⟩ :
      x - y ∈ Set.Icc 0 T)]

section SignedYoungL1

variable {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
  (hfi : IntegrableOn f (Set.Ici 0)) (hgi : IntegrableOn g (Set.Ici 0))
include hf hg hfi hgi

/-- For signed measurable $f, g \in L^1([0, \infty))$, the slice $y \mapsto f(y)\,g(x - y)$ is
integrable on $[0, x]$ for almost every $x \in [0, \infty)$. -/
theorem ae_integrableOn_Icc_mul_sub_of_signed :
    ∀ᵐ x ∂(volume.restrict (Set.Ici 0)), IntegrableOn (fun y ↦ f y * g (x - y)) (Set.Icc 0 x) := by
  filter_upwards [ae_integrableOn_Icc_mul_sub hf.norm hg.norm (fun _ _ ↦ abs_nonneg _)
    (fun _ _ ↦ abs_nonneg _) hfi.norm hgi.norm] with x hx
  exact ⟨(by fun_prop : Measurable fun y ↦ f y * g (x - y)).aestronglyMeasurable,
    by simpa [HasFiniteIntegral, abs_mul] using hx.2⟩

/-- Young $L^1([0, \infty))$ integrability of `halfLineConv` for signed measurable $L^1$
functions. -/
theorem integrableOn_halfLineConv_Ici_of_signed : IntegrableOn (halfLineConv f g) (Set.Ici 0) :=
  (integrableOn_halfLineConv_Ici hf.norm hg.norm (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)
    hfi.norm hgi.norm).mono' (measurable_halfLineConv hf hg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (abs_halfLineConv_le f g x))

/-- Young $L^1([0, \infty))$ norm inequality for signed measurable $L^1$ functions. -/
theorem setIntegral_Ici_abs_halfLineConv_le :
    ∫ x in Set.Ici 0, |halfLineConv f g x| ≤
      (∫ x in Set.Ici 0, |f x|) * (∫ x in Set.Ici 0, |g x|) :=
  (integral_mono_ae (integrableOn_halfLineConv_Ici_of_signed hf hg hfi hgi).norm
    (integrableOn_halfLineConv_Ici hf.norm hg.norm (fun _ _ ↦ abs_nonneg _)
      (fun _ _ ↦ abs_nonneg _) hfi.norm hgi.norm)
    (Filter.Eventually.of_forall (abs_halfLineConv_le f g))).trans_eq
    (setIntegral_Ici_halfLineConv hf.norm hg.norm (fun _ _ ↦ abs_nonneg _)
      (fun _ _ ↦ abs_nonneg _) hfi.norm hgi.norm)

/-- Exact $L^1([0, \infty))$ multiplicativity of `halfLineConv` for signed measurable $L^1$
functions. -/
theorem setIntegral_Ici_halfLineConv_of_signed :
    ∫ x in Set.Ici 0, halfLineConv f g x = (∫ x in Set.Ici 0, f x) * (∫ x in Set.Ici 0, g x) := by
  let fp : ℝ → ℝ := fun x ↦ max (f x) 0
  let fm : ℝ → ℝ := fun x ↦ max (-f x) 0
  let gp : ℝ → ℝ := fun x ↦ max (g x) 0
  let gm : ℝ → ℝ := fun x ↦ max (-g x) 0
  have hfp : Measurable fp := hf.max measurable_const
  have hfm : Measurable fm := hf.neg.max measurable_const
  have hgp : Measurable gp := hg.max measurable_const
  have hgm : Measurable gm := hg.neg.max measurable_const
  have hfp_i : IntegrableOn fp (Set.Ici 0) := hfi.pos_part
  have hfm_i : IntegrableOn fm (Set.Ici 0) := hfi.neg_part
  have hgp_i : IntegrableOn gp (Set.Ici 0) := hgi.pos_part
  have hgm_i : IntegrableOn gm (Set.Ici 0) := hgi.neg_part
  have hf_eq : f = fp - fm := funext fun x ↦ (max_zero_sub_max_neg_zero_eq_self (f x)).symm
  have hg_eq : g = gp - gm := funext fun x ↦ (max_zero_sub_max_neg_zero_eq_self (g x)).symm
  have hae : ∀ᵐ x ∂(volume.restrict (Set.Ici 0)), halfLineConv f g x =
      (halfLineConv fp gp x - halfLineConv fm gp x) -
        (halfLineConv fp gm x - halfLineConv fm gm x) := by
    filter_upwards [ae_integrableOn_Icc_mul_sub_of_signed hfp hgp hfp_i hgp_i,
      ae_integrableOn_Icc_mul_sub_of_signed hfm hgp hfm_i hgp_i,
      ae_integrableOn_Icc_mul_sub_of_signed hfp hgm hfp_i hgm_i,
      ae_integrableOn_Icc_mul_sub_of_signed hfm hgm hfm_i hgm_i,
      ae_integrableOn_Icc_mul_sub_of_signed hf hgp hfi hgp_i,
      ae_integrableOn_Icc_mul_sub_of_signed hf hgm hfi hgm_i] with x h1 h2 h3 h4 h5 h6
    rw [hg_eq, halfLineConv_sub_right h5 h6, hf_eq, halfLineConv_sub_left h1 h2,
      halfLineConv_sub_left h3 h4]
  rw [integral_congr_ae hae]
  have hpp := integrableOn_halfLineConv_Ici_of_signed hfp hgp hfp_i hgp_i
  have hmp := integrableOn_halfLineConv_Ici_of_signed hfm hgp hfm_i hgp_i
  have hpm := integrableOn_halfLineConv_Ici_of_signed hfp hgm hfp_i hgm_i
  have hmm := integrableOn_halfLineConv_Ici_of_signed hfm hgm hfm_i hgm_i
  change ∫ a in Set.Ici 0, (halfLineConv fp gp - halfLineConv fm gp) a -
    (halfLineConv fp gm - halfLineConv fm gm) a = _
  rw [integral_sub (hpp.sub hmp) (hpm.sub hmm)]
  simp only [Pi.sub_apply]
  rw [integral_sub hpp hmp, integral_sub hpm hmm,
    setIntegral_Ici_halfLineConv hfp hgp (fun _ _ ↦ le_max_right _ _)
      (fun _ _ ↦ le_max_right _ _) hfp_i hgp_i,
    setIntegral_Ici_halfLineConv hfm hgp (fun _ _ ↦ le_max_right _ _)
      (fun _ _ ↦ le_max_right _ _) hfm_i hgp_i,
    setIntegral_Ici_halfLineConv hfp hgm (fun _ _ ↦ le_max_right _ _)
      (fun _ _ ↦ le_max_right _ _) hfp_i hgm_i,
    setIntegral_Ici_halfLineConv hfm hgm (fun _ _ ↦ le_max_right _ _)
      (fun _ _ ↦ le_max_right _ _) hfm_i hgm_i,
    show ∫ x in Set.Ici 0, f x = (∫ x in Set.Ici 0, fp x) - ∫ x in Set.Ici 0, fm x by
      conv_lhs => rw [hf_eq]
      exact integral_sub hfp_i hfm_i,
    show ∫ x in Set.Ici 0, g x = (∫ x in Set.Ici 0, gp x) - ∫ x in Set.Ici 0, gm x by
      conv_lhs => rw [hg_eq]
      exact integral_sub hgp_i hgm_i]
  ring

end SignedYoungL1

private lemma ae_halfLineConv_assoc_of_integrableOn {f g h : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfi : IntegrableOn f (Set.Ici 0)) (hgi : IntegrableOn g (Set.Ici 0))
    (hhi : IntegrableOn h (Set.Ici 0)) :
    ∀ᵐ x ∂(volume.restrict (Set.Ici 0)),
      halfLineConv (halfLineConv f g) h x = halfLineConv f (halfLineConv g h) x := by
  let Sx : ℝ → Set (ℝ × ℝ) := fun x ↦ {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ x}
  have hSx_m : ∀ x : ℝ, MeasurableSet (Sx x) := fun _ ↦
    (measurableSet_le measurable_const measurable_snd).inter
      ((measurableSet_le measurable_snd measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const))
  let Kx : ℝ → ℝ → ℝ → ℝ := fun x y z ↦
    (Sx x).indicator (fun q ↦ f q.2 * g (q.1 - q.2) * h (x - q.1)) (y, z)
  have hKx_m : ∀ x : ℝ, Measurable (Function.uncurry (Kx x)) := fun x ↦
    (by fun_prop : Measurable fun q : ℝ × ℝ ↦ f q.2 * g (q.1 - q.2) * h (x - q.1)).indicator
      (hSx_m x)
  let Cfg : ℝ → ℝ≥0∞ := halfLineConvENN (fun z ↦ ‖f z‖ₑ) (fun z ↦ ‖g z‖ₑ)
  have hCfg_m : Measurable Cfg := measurable_halfLineConvENN hf.eNorm hg.eNorm
  have hlt : ∫⁻ x in Set.Ici 0, halfLineConvENN Cfg (fun w ↦ ‖h w‖ₑ) x ≠ ⊤ := by
    rw [lintegral_Ici_halfLineConvENN hCfg_m hh.eNorm,
      lintegral_Ici_halfLineConvENN hf.eNorm hg.eNorm]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hfi.2.ne hgi.2.ne) hhi.2.ne
  filter_upwards [ae_lt_top (measurable_halfLineConvENN hCfg_m hh.eNorm) hlt] with x hx
  have hKx_int : Integrable (Function.uncurry (Kx x)) (volume.prod volume) := by
    refine ⟨(hKx_m x).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ (hKx_m x).eNorm.aemeasurable]
    have hswap : (∫⁻ y, ∫⁻ z, ‖Kx x y z‖ₑ) = halfLineConvENN Cfg (fun w ↦ ‖h w‖ₑ) x := by
      rw [halfLineConvENN_apply, ← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ Set.Icc (0 : ℝ) x
      · rw [Set.indicator_of_mem hy]
        change (∫⁻ z, ‖Kx x y z‖ₑ) =
          halfLineConvENN (fun z ↦ ‖f z‖ₑ) (fun z ↦ ‖g z‖ₑ) y * ‖h (x - y)‖ₑ
        rw [halfLineConvENN_apply, ← lintegral_indicator measurableSet_Icc,
          ← lintegral_mul_const _ ((by fun_prop :
            Measurable fun z ↦ ‖f z‖ₑ * ‖g (y - z)‖ₑ).indicator measurableSet_Icc)]
        exact lintegral_congr fun z ↦ by
          by_cases hz : 0 ≤ z ∧ z ≤ y <;> simp [Kx, Sx, hy.2, hz, Set.indicator, eNorm_mul]
      · rw [Set.indicator_of_notMem hy]
        exact (lintegral_eq_zero_iff ((hKx_m x).eNorm.comp
          (measurable_const.prodMk measurable_id))).mpr (Filter.Eventually.of_forall fun z ↦ by
            simp [Kx, Set.indicator_of_notMem (show (y, z) ∉ Sx x from
              fun h ↦ hy ⟨h.1.trans h.2.1, h.2.2⟩)])
    simp only [Function.uncurry_apply_pair]; rwa [hswap]
  have hLHS : halfLineConv (halfLineConv f g) h x = ∫ y, ∫ z, Kx x y z := by
    rw [halfLineConv_apply, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Set.Icc (0 : ℝ) x
    · rw [Set.indicator_of_mem hy, halfLineConv_apply, ← integral_mul_const,
        ← integral_indicator measurableSet_Icc]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        by_cases hz : 0 ≤ z ∧ z ≤ y <;> simp [Kx, Sx, hy.2, hz, Set.indicator])
    · rw [Set.indicator_of_notMem hy]; symm
      exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z ↦ by
        simp [Kx, Set.indicator_of_notMem (show (y, z) ∉ Sx x from
          fun h ↦ hy ⟨h.1.trans h.2.1, h.2.2⟩)])
  have hRHS : ∫ z, ∫ y, Kx x y z = halfLineConv f (halfLineConv g h) x := by
    rw [halfLineConv_apply, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ Set.Icc (0 : ℝ) x
    · rw [Set.indicator_of_mem hz, halfLineConv_apply, ← integral_const_mul,
        ← integral_indicator measurableSet_Icc]
      dsimp only; rw [← integral_add_left_eq_self (fun y ↦ Kx x y z) z]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ Set.Icc (0 : ℝ) (x - z)
      · have hm : (z + u, z) ∈ Sx x := ⟨hz.1, le_add_of_nonneg_right hu.1, by linarith [hu.2]⟩
        simp [Kx, Set.indicator_of_mem hu, Set.indicator_of_mem hm, mul_assoc, sub_add_eq_sub_sub]
      · have hnot : (z + u, z) ∉ Sx x := fun h ↦ hu ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
        simp [Kx, Set.indicator_of_notMem hu, Set.indicator_of_notMem hnot]
    · rw [Set.indicator_of_notMem hz]
      exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ by
        simp [Kx, Set.indicator_of_notMem (show (y, z) ∉ Sx x from
          fun h ↦ hz ⟨h.1, h.2.1.trans h.2.2⟩)])
  rw [hLHS, integral_integral_swap hKx_int, hRHS]

/-- Associativity of causal half-line convolution almost everywhere on $[0, \infty)$ for arbitrary
locally integrable measurable functions $f, g, h \colon \mathbb{R} \to \mathbb{R}$. -/
theorem ae_halfLineConv_assoc {f g h : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfi : ∀ T ≥ 0, IntegrableOn f (Set.Icc 0 T))
    (hgi : ∀ T ≥ 0, IntegrableOn g (Set.Icc 0 T))
    (hhi : ∀ T ≥ 0, IntegrableOn h (Set.Icc 0 T)) :
    ∀ᵐ x ∂(volume.restrict (Set.Ici 0)),
      halfLineConv (halfLineConv f g) h x = halfLineConv f (halfLineConv g h) x := by
  rw [← iUnion_Icc_nat_eq_Ici, ae_restrict_iUnion_iff]
  intro N
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  let fN := (Set.Icc 0 (N : ℝ)).indicator f
  let gN := (Set.Icc 0 (N : ℝ)).indicator g
  let hN := (Set.Icc 0 (N : ℝ)).indicator h
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset Set.Icc_subset_Ici_self
      (ae_halfLineConv_assoc_of_integrableOn (hf.indicator measurableSet_Icc)
        (hg.indicator measurableSet_Icc) (hh.indicator measurableSet_Icc)
        (((integrable_indicator_iff measurableSet_Icc).mpr (hfi N hN0)).integrableOn)
        (((integrable_indicator_iff measurableSet_Icc).mpr (hgi N hN0)).integrableOn)
        (((integrable_indicator_iff measurableSet_Icc).mpr (hhi N hN0)).integrableOn))]
    with x hx hae
  have hL : halfLineConv (halfLineConv fN gN) hN x = halfLineConv (halfLineConv f g) h x := by
    rw [halfLineConv_indicator_Icc_right hx.2, halfLineConv_apply, halfLineConv_apply]
    exact setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
      rw [halfLineConv_indicator_Icc (hy.2.trans hx.2)]
  have hR : halfLineConv fN (halfLineConv gN hN) x = halfLineConv f (halfLineConv g h) x := by
    rw [halfLineConv_indicator_Icc_left hx.2, halfLineConv_apply, halfLineConv_apply]
    exact setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
      rw [halfLineConv_indicator_Icc ((sub_le_self x hy.1).trans hx.2)]
  rwa [hL, hR] at hae

end SignedConv

/-! ### 2. Global Causal Volterra Deconvolution on $L^1_{\mathrm{loc}}([0, \infty))$ -/

section HalfLineDeconv

/-- Iterated signed causal half-line convolution powers $f^{*(n + 1)}$ on $[0, \infty)$. -/
@[expose]
def halfLineConvIter (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => (Set.Ici (0 : ℝ)).indicator f x
  | n + 1, x => halfLineConv (halfLineConvIter f n) f x

/-- Definitional unfolding of `MeasureTheory.halfLineConvIter`. -/
theorem halfLineConvIter_def (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    halfLineConvIter f n x = match n with
      | 0 => (Set.Ici (0 : ℝ)).indicator f x
      | n + 1 => halfLineConv (halfLineConvIter f n) f x := by
  cases n <;> rfl

@[simp, grind =] theorem halfLineConvIter_zero (f : ℝ → ℝ) (x : ℝ) :
    halfLineConvIter f 0 x = (Set.Ici (0 : ℝ)).indicator f x := rfl

@[simp, grind =] theorem halfLineConvIter_succ (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    halfLineConvIter f (n + 1) x = halfLineConv (halfLineConvIter f n) f x := rfl

/-- Every iterated signed convolution power vanishes on $(-\infty, 0)$. -/
theorem halfLineConvIter_eq_zero_of_neg (f : ℝ → ℝ) :
    ∀ (n : ℕ) {x : ℝ}, x < 0 → halfLineConvIter f n x = 0
  | 0, _, hx => Set.indicator_of_notMem (not_le.mpr hx) f
  | _ + 1, _, hx => halfLineConv_eq_zero_of_nonpos hx.le

/-- Every iterated signed convolution power of a measurable function is measurable. -/
theorem measurable_halfLineConvIter {f : ℝ → ℝ} (hf : Measurable f) :
    ∀ n : ℕ, Measurable (halfLineConvIter f n)
  | 0 => hf.indicator measurableSet_Ici
  | n + 1 => measurable_halfLineConv (measurable_halfLineConvIter hf n) hf

/-- Exponential tilting commutes with iterated signed convolution at every $x \in \mathbb{R}$. -/
theorem exp_mul_halfLineConvIter (f : ℝ → ℝ) (α : ℝ) :
    ∀ (n : ℕ) (x : ℝ), Real.exp (-α * x) * halfLineConvIter f n x =
      halfLineConvIter (fun y ↦ Real.exp (-α * y) * f y) n x
  | 0, x => by by_cases hx : 0 ≤ x <;> simp [Set.indicator, hx]
  | n + 1, x => by
      rw [halfLineConvIter_succ, halfLineConvIter_succ, exp_mul_halfLineConv,
        halfLineConv_congr (fun y _ ↦ exp_mul_halfLineConvIter f α n y) (fun _ _ ↦ rfl)]

/-- `halfLineConvIter` on $[0, T]$ depends only on the restriction of $f$ to $[0, T]$. -/
theorem halfLineConvIter_indicator_Icc (f : ℝ → ℝ) {T : ℝ} :
    ∀ (n : ℕ) {x : ℝ}, x ≤ T →
      halfLineConvIter ((Set.Icc 0 T).indicator f) n x = halfLineConvIter f n x
  | 0, x, hx => by
      by_cases hx₀ : 0 ≤ x
      · have h1 : x ∈ Set.Icc 0 T := ⟨hx₀, hx⟩
        have h2 : x ∈ Set.Ici (0 : ℝ) := hx₀
        simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h2 : x ∉ Set.Ici (0 : ℝ) := hx₀
        simp [Set.indicator_of_notMem h2]
  | n + 1, x, hx => by
      rw [halfLineConvIter_succ, halfLineConvIter_succ, halfLineConv_indicator_Icc_right hx,
        halfLineConv_apply, halfLineConv_apply]
      exact setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
        rw [halfLineConvIter_indicator_Icc f n (hy.2.trans hx)]

/-- Alternating Neumann-series Volterra deconvolution kernel on $[0, \infty)$:
$\varphi_f(x) = \sum_{n = 0}^\infty (-1)^n f^{*(n + 1)}(x)$. -/
@[expose]
def halfLineDeconv (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ n * halfLineConvIter f n x

/-- Definitional unfolding of `MeasureTheory.halfLineDeconv`. -/
theorem halfLineDeconv_def (f : ℝ → ℝ) :
    halfLineDeconv f = fun x ↦ ∑' n : ℕ, (-1 : ℝ) ^ n * halfLineConvIter f n x := rfl

@[simp, grind =] theorem halfLineDeconv_apply (f : ℝ → ℝ) (x : ℝ) :
    halfLineDeconv f x = ∑' n : ℕ, (-1 : ℝ) ^ n * halfLineConvIter f n x := rfl

/-- `halfLineDeconv` vanishes identically on $(-\infty, 0)$. -/
theorem halfLineDeconv_eq_zero_of_neg (f : ℝ → ℝ) {x : ℝ} (hx : x < 0) :
    halfLineDeconv f x = 0 := by
  simp [halfLineDeconv_apply, halfLineConvIter_eq_zero_of_neg f _ hx]

/-- `halfLineDeconv` preserves measurability. -/
theorem measurable_halfLineDeconv {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (halfLineDeconv f) :=
  Measurable.tsum fun n ↦ measurable_const.mul (measurable_halfLineConvIter hf n)

/-- `halfLineDeconv` on $[0, T]$ depends only on the restriction of $f$ to $[0, T]$. -/
theorem halfLineDeconv_indicator_Icc (f : ℝ → ℝ) {T x : ℝ} (hx : x ≤ T) :
    halfLineDeconv ((Set.Icc 0 T).indicator f) x = halfLineDeconv f x :=
  tsum_congr fun n ↦ by rw [halfLineConvIter_indicator_Icc f n hx]

/-- Exponential tilting commutes with `halfLineDeconv` at every $x \in \mathbb{R}$. -/
theorem exp_mul_halfLineDeconv (f : ℝ → ℝ) (α x : ℝ) :
    Real.exp (-α * x) * halfLineDeconv f x =
      halfLineDeconv (fun y ↦ Real.exp (-α * y) * f y) x := by
  rw [halfLineDeconv_apply, halfLineDeconv_apply, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by
    rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, exp_mul_halfLineConvIter]

private lemma integrableOn_halfLineConvIter_Ici {g : ℝ → ℝ} (hg : Measurable g)
    (hgi : IntegrableOn g (Set.Ici 0)) :
    ∀ n : ℕ, IntegrableOn (halfLineConvIter g n) (Set.Ici 0)
  | 0 => hgi.congr_fun (fun _ hx ↦ (Set.indicator_of_mem hx g).symm) measurableSet_Ici
  | n + 1 => integrableOn_halfLineConv_Ici_of_signed (measurable_halfLineConvIter hg n) hg
      (integrableOn_halfLineConvIter_Ici hg hgi n) hgi

private lemma setIntegral_Ici_abs_halfLineConvIter_le {g : ℝ → ℝ} (hg : Measurable g)
    (hgi : IntegrableOn g (Set.Ici 0)) :
    ∀ n : ℕ, ∫ x in Set.Ici 0, |halfLineConvIter g n x| ≤ (∫ x in Set.Ici 0, |g x|) ^ (n + 1)
  | 0 => by
      rw [zero_add, pow_one]
      exact (setIntegral_congr_fun measurableSet_Ici fun x hx ↦ by
        rw [halfLineConvIter_zero, Set.indicator_of_mem hx]).le
  | n + 1 => by
      simp_rw [halfLineConvIter_succ]
      exact (setIntegral_Ici_abs_halfLineConv_le (measurable_halfLineConvIter hg n) hg
        (integrableOn_halfLineConvIter_Ici hg hgi n) hgi).trans <| by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right (setIntegral_Ici_abs_halfLineConvIter_le hg hgi n)
            (setIntegral_nonneg measurableSet_Ici fun _ _ ↦ abs_nonneg _)

private lemma ae_summable_and_integrableOn_halfLineDeconv_of_lt_one {g : ℝ → ℝ}
    (hg : Measurable g) (hgi : IntegrableOn g (Set.Ici 0))
    (hglt : ∫ x in Set.Ici 0, |g x| < 1) :
    (∀ᵐ x ∂(volume.restrict (Set.Ici 0)),
      Summable fun n : ℕ ↦ (-1 : ℝ) ^ n * halfLineConvIter g n x) ∧
    IntegrableOn (halfLineDeconv g) (Set.Ici 0) ∧
    (∀ᵐ x ∂(volume.restrict (Set.Ici 0)),
      halfLineDeconv g x + halfLineConv (halfLineDeconv g) g x = g x) := by
  let term : ℕ → ℝ → ℝ := fun n x ↦ (-1 : ℝ) ^ n * halfLineConvIter g n x
  have hterm_m : ∀ n, Measurable (term n) := fun n ↦
    measurable_const.mul (measurable_halfLineConvIter hg n)
  have hterm_i : ∀ n, IntegrableOn (term n) (Set.Ici 0) := fun n ↦
    (integrableOn_halfLineConvIter_Ici hg hgi n).const_mul _
  set r : ℝ := ∫ x in Set.Ici 0, |g x|
  have hr₀ : 0 ≤ r := setIntegral_nonneg measurableSet_Ici fun _ _ ↦ abs_nonneg _
  have hsum_norm : Summable fun n : ℕ ↦ ∫ x in Set.Ici 0, ‖term n x‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ setIntegral_nonneg measurableSet_Ici fun _ _ ↦ norm_nonneg _)
      (fun n ↦ by
        simp_rw [Real.norm_eq_abs, show ∀ x, |term n x| = |halfLineConvIter g n x| from
          fun _ ↦ by simp [term, abs_mul]]
        exact setIntegral_Ici_abs_halfLineConvIter_le hg hgi n)
      ((summable_geometric_of_lt_one hr₀ hglt).mul_right r)
  have htsum_enorm : (∫⁻ x in Set.Ici 0, ∑' n : ℕ, ‖term n x‖ₑ) ≠ ⊤ := by
    rw [lintegral_tsum fun n ↦ (hterm_m n).eNorm.aemeasurable]
    have heq : ∀ n : ℕ, ∫⁻ x in Set.Ici 0, ‖term n x‖ₑ =
        ENNReal.ofReal (∫ x in Set.Ici 0, ‖term n x‖) := fun n ↦ by
      rw [ofReal_integral_eq_lintegral_ofReal (hterm_i n).norm
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)]
      exact lintegral_congr fun x ↦ (ofReal_norm (term n x)).symm
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ setIntegral_nonneg measurableSet_Ici fun _ _ ↦ norm_nonneg _) hsum_norm]
    exact ENNReal.ofReal_ne_top
  have hsummable_ae : ∀ᵐ x ∂(volume.restrict (Set.Ici 0)), Summable (term · x) := by
    filter_upwards [ae_lt_top (Measurable.tsum fun n ↦ (hterm_m n).eNorm) htsum_enorm] with x hx
    exact Summable.of_norm <| ENNReal.tsum_coe_ne_top_iff_summable_coe.mp <| by
      simpa [eNorm_eq_nnNorm] using hx.ne
  have hdeconv_i : IntegrableOn (halfLineDeconv g) (Set.Ici 0) := by
    refine ⟨(measurable_halfLineDeconv hg).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) (lt_top_iff_ne_top.mpr htsum_enorm)
    by_cases hs : Summable fun n ↦ ‖term n x‖
    · rw [halfLineDeconv_apply, ← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hs)).trans_eq <| by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs]
        exact tsum_congr fun n ↦ ofReal_norm (term n x)
    · rw [halfLineDeconv_apply]; change ‖∑' n, term n x‖ₑ ≤ _
      rw [tsum_eq_zero_of_not_summable (mt Summable.norm hs)]; simp
  refine ⟨hsummable_ae, hdeconv_i, ?_⟩
  let absSum : ℝ → ℝ := fun y ↦ ∑' n : ℕ, ‖term n y‖
  have habsSum_m : Measurable absSum := Measurable.tsum fun n ↦ (hterm_m n).norm
  have habsSum_i : IntegrableOn absSum (Set.Ici 0) := by
    refine ⟨habsSum_m.aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lt_top_iff_ne_top.mpr htsum_enorm)
    filter_upwards [hsummable_ae] with y hy
    rw [Real.eNorm_eq_ofReal (tsum_nonneg fun _ ↦ norm_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hy.norm]
    exact le_of_eq (tsum_congr fun n ↦ ofReal_norm (term n y))
  filter_upwards [ae_restrict_mem measurableSet_Ici, hsummable_ae,
    ae_integrableOn_Icc_mul_sub habsSum_m hg.norm
      (fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun _ _ ↦ abs_nonneg _)
      habsSum_i hgi.norm] with x hx hsum_x hslice_i
  have hsum_sub : ∀ᵐ y ∂(volume.restrict (Set.Icc 0 x)), Summable fun n ↦ ‖term n y‖ :=
    ae_restrict_of_ae_restrict_of_subset Set.Icc_subset_Ici_self
      (hsummable_ae.mono fun _ h ↦ h.norm)
  have hhasSum_conv : HasSum (fun n : ℕ ↦ halfLineConv (term n) g x)
      (halfLineConv (halfLineDeconv g) g x) := by
    simp only [halfLineConv_apply]
    refine hasSum_integral_of_dominated_convergence (fun n y ↦ ‖term n y‖ * |g (x - y)|)
      (fun n ↦ ((hterm_m n).mul
        (hg.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
      (fun n ↦ Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs])
      (by filter_upwards [hsum_sub] with y hy; exact hy.mul_right |g (x - y)|)
      (hslice_i.congr_fun
        (fun y _ ↦ by dsimp only [absSum]; rw [Real.norm_eq_abs, ← tsum_mul_right])
        measurableSet_Icc)
      (by filter_upwards [hsum_sub] with y hy; rw [halfLineDeconv_apply]
          exact (Summable.of_norm hy).hasSum.mul_right (g (x - y)))
  have htail : ∑' n : ℕ, term (n + 1) x = -halfLineConv (halfLineDeconv g) g x := by
    have h1 := hhasSum_conv.neg
    have h2 : (fun n : ℕ ↦ -halfLineConv (term n) g x) = fun n : ℕ ↦ term (n + 1) x :=
      funext fun n ↦ by
        simp only [term, pow_succ, mul_neg, mul_one, neg_mul, halfLineConvIter_succ,
          halfLineConv_const_mul]
    rw [h2] at h1; exact h1.tsum_eq
  rw [halfLineDeconv_apply, hsum_x.tsum_eq_zero_add, htail]
  simp [term, Set.indicator_of_mem hx]

private lemma exists_pos_exp_tilt_lt_half {g : ℝ → ℝ}
    (hg : Measurable g) (hgi : IntegrableOn g (Set.Ici 0)) :
    ∃ α : ℝ, 0 < α ∧ ∫ x in Set.Ici 0, Real.exp (-α * x) * |g x| < 1 / 2 := by
  let μ : Measure ℝ := volume.restrict (Set.Ici 0)
  let F : ℕ → ℝ → ℝ := fun n x ↦ Real.exp (-((n : ℝ) + 1) * x) * |g x|
  have hlim : Tendsto (fun n : ℕ ↦ ∫ x, F n x ∂μ) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |g x|)
      (fun n ↦ (((measurable_const.mul measurable_id).exp).mul
        (continuous_abs.measurable.comp hg)).aestronglyMeasurable) hgi.norm
      (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ici fun x (hx : 0 ≤ x) ↦ by
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs]
        have hn : -((n : ℝ) + 1) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hn hx)))
      (by
        have hzero : ({0} : Set ℝ)ᶜ ∈ ae μ := mem_ae_iff.mpr (by
          rw [compl_compl, Measure.restrict_apply (measurableSet_singleton 0)]
          exact measure_mono_null Set.inter_subset_left Real.volume_singleton)
        filter_upwards [ae_restrict_mem measurableSet_Ici, hzero] with x (hx : 0 ≤ x) hx0
        have hatBot : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1) * x) atTop atBot :=
          (tendsto_neg_atTop_atBot.comp (Tendsto.atTop_mul_const (lt_of_le_of_ne hx (Ne.symm hx0))
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
              (tendsto_const_nhds (x := (1 : ℝ)))))).congr
            fun n ↦ by dsimp only [Function.comp_apply]; ring
        simpa only [F, Function.comp_apply, zero_mul] using
          (Real.tendsto_exp_atBot.comp hatBot).mul_const |g x|)
  simp only [integral_zero] at hlim
  rcases (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists with ⟨n, hn⟩
  exact ⟨(n : ℝ) + 1, by positivity, hn⟩

section LocIntegrableDeconv

variable {f : ℝ → ℝ} (hf : Measurable f) (hfi : ∀ T ≥ 0, IntegrableOn f (Set.Icc 0 T))
include hf hfi

private lemma local_deconv_props {T : ℝ} (hT : 0 ≤ T) :
    (∀ᵐ x ∂(volume.restrict (Set.Icc 0 T)),
      Summable fun n : ℕ ↦ (-1 : ℝ) ^ n * halfLineConvIter f n x) ∧
    IntegrableOn (halfLineDeconv f) (Set.Icc 0 T) ∧
    (∀ᵐ x ∂(volume.restrict (Set.Icc 0 T)),
      halfLineDeconv f x + halfLineConv (halfLineDeconv f) f x = f x) := by
  let fT : ℝ → ℝ := (Set.Icc 0 T).indicator f
  have hfT_m : Measurable fT := hf.indicator measurableSet_Icc
  have hfT_i : IntegrableOn fT (Set.Ici 0) :=
    ((integrable_indicator_iff measurableSet_Icc).mpr (hfi T hT)).integrableOn
  rcases exists_pos_exp_tilt_lt_half hfT_m hfT_i with ⟨α, hα, hlt⟩
  let g : ℝ → ℝ := fun y ↦ Real.exp (-α * y) * fT y
  have hg_m : Measurable g := by fun_prop
  have hg_i : IntegrableOn g (Set.Ici 0) := by
    refine hfT_i.norm.mono' hg_m.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hy))
  have hg_lt : ∫ x in Set.Ici 0, |g x| < 1 := by
    have heq : ∫ x in Set.Ici 0, |g x| = ∫ x in Set.Ici 0, Real.exp (-α * x) * |fT x| :=
      setIntegral_congr_fun measurableSet_Ici fun x _ ↦ by
        simp [g, abs_mul, abs_of_pos (Real.exp_pos _)]
    linarith
  rcases ae_summable_and_integrableOn_halfLineDeconv_of_lt_one hg_m hg_i hg_lt with
    ⟨hsum_g, hint_g, heq_g⟩
  have hsum_T : ∀ᵐ x ∂(volume.restrict (Set.Icc 0 T)),
      Summable fun n : ℕ ↦ (-1 : ℝ) ^ n * halfLineConvIter f n x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset Set.Icc_subset_Ici_self hsum_g] with x hx hs
    refine (hs.mul_left (Real.exp (α * x))).congr fun n ↦ ?_
    rw [← exp_mul_halfLineConvIter fT α n x, halfLineConvIter_indicator_Icc f n hx.2]
    have hexp : Real.exp (α * x) * Real.exp (-α * x) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (-1 : ℝ) ^ n * halfLineConvIter f n x * hexp
  have hint_T : IntegrableOn (halfLineDeconv f) (Set.Icc 0 T) := by
    have hprod : IntegrableOn (fun x ↦ Real.exp (α * x) * halfLineDeconv g x) (Set.Icc 0 T) :=
      (hint_g.mono_set Set.Icc_subset_Ici_self).bdd_mul
        (by fun_prop : Continuous fun x ↦ Real.exp (α * x)).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hα.le))
    refine hprod.congr_fun (fun x hx ↦ ?_) measurableSet_Icc
    change Real.exp (α * x) * halfLineDeconv (fun y ↦ Real.exp (-α * y) * fT y) x =
      halfLineDeconv f x
    rw [← exp_mul_halfLineDeconv fT α x, halfLineDeconv_indicator_Icc f hx.2, ← mul_assoc,
      ← Real.exp_add]; simp
  refine ⟨hsum_T, hint_T, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset Set.Icc_subset_Ici_self heq_g] with x hx heq
  have h1 : halfLineDeconv g x = Real.exp (-α * x) * halfLineDeconv f x := by
    rw [← exp_mul_halfLineDeconv fT α x, halfLineDeconv_indicator_Icc f hx.2]
  have h2 : halfLineConv (halfLineDeconv g) g x =
      Real.exp (-α * x) * halfLineConv (halfLineDeconv f) f x := by
    rw [halfLineConv_congr (fun y _ ↦ (exp_mul_halfLineDeconv fT α y).symm) (fun _ _ ↦ rfl) x,
      ← exp_mul_halfLineConv, halfLineConv_indicator_Icc_right hx.2,
      halfLineConv_apply, halfLineConv_apply]
    exact congrArg (Real.exp (-α * x) * ·)
      (setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
        rw [halfLineDeconv_indicator_Icc f (hy.2.trans hx.2)])
  have h3 : g x = Real.exp (-α * x) * f x := by simp [g, fT, Set.indicator_of_mem hx]
  rw [h1, h2, h3, ← mul_add] at heq
  exact mul_left_cancel₀ (Real.exp_pos _).ne' heq

/-- For any measurable locally integrable $f \colon \mathbb{R} \to \mathbb{R}$, the defining
alternating Neumann series of `halfLineDeconv f` is summable almost everywhere on $[0, \infty)$. -/
theorem ae_summable_halfLineDeconv :
    ∀ᵐ x ∂(volume.restrict (Set.Ici 0)),
      Summable fun n : ℕ ↦ (-1 : ℝ) ^ n * halfLineConvIter f n x := by
  rw [← iUnion_Icc_nat_eq_Ici, ae_restrict_iUnion_iff]
  exact fun N ↦ (local_deconv_props hf hfi (Nat.cast_nonneg N)).1

/-- For any measurable locally integrable $f \colon \mathbb{R} \to \mathbb{R}$, `halfLineDeconv f`
is locally integrable on $[0, \infty)$. -/
theorem integrableOn_halfLineDeconv_Icc {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (halfLineDeconv f) (Set.Icc 0 T) :=
  (local_deconv_props hf hfi hT).2.1

/-- For any measurable locally integrable $f \colon \mathbb{R} \to \mathbb{R}$, `halfLineDeconv f`
satisfies the causal deconvolution equation $\varphi_f + \varphi_f * f = f$ almost everywhere on
$[0, \infty)$. -/
theorem ae_halfLineDeconv_add_conv_eq :
    ∀ᵐ x ∂(volume.restrict (Set.Ici 0)),
      halfLineDeconv f x + halfLineConv (halfLineDeconv f) f x = f x := by
  rw [← iUnion_Icc_nat_eq_Ici, ae_restrict_iUnion_iff]
  exact fun N ↦ (local_deconv_props hf hfi (Nat.cast_nonneg N)).2.2

/-- Commuted form of the causal deconvolution identity almost everywhere on $[0, \infty)$. -/
theorem ae_halfLineDeconv_add_conv_comm_eq :
    ∀ᵐ x ∂(volume.restrict (Set.Ici 0)),
      halfLineDeconv f x + halfLineConv f (halfLineDeconv f) x = f x := by
  filter_upwards [ae_halfLineDeconv_add_conv_eq hf hfi] with x hx
  rwa [halfLineConv_comm f (halfLineDeconv f) x]

end LocIntegrableDeconv

private lemma ae_integrableOn_Icc_mul_sub_of_locIntegrable {u v : ℝ → ℝ}
    (hu : Measurable u) (hv : Measurable v)
    (hui : ∀ T ≥ 0, IntegrableOn u (Set.Icc 0 T))
    (hvi : ∀ T ≥ 0, IntegrableOn v (Set.Icc 0 T)) :
    ∀ᵐ x ∂(volume.restrict (Set.Ici 0)), IntegrableOn (fun y ↦ u y * v (x - y)) (Set.Icc 0 x) := by
  rw [← iUnion_Icc_nat_eq_Ici, ae_restrict_iUnion_iff]
  intro N
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset Set.Icc_subset_Ici_self
      (ae_integrableOn_Icc_mul_sub_of_signed (hu.indicator measurableSet_Icc)
        (hv.indicator measurableSet_Icc)
        (((integrable_indicator_iff measurableSet_Icc).mpr (hui N hN)).integrableOn)
        (((integrable_indicator_iff measurableSet_Icc).mpr (hvi N hN)).integrableOn))]
    with x hx hint
  refine hint.congr_fun (fun y hy ↦ ?_) measurableSet_Icc
  have hyN : y ∈ Set.Icc 0 (N : ℝ) := ⟨hy.1, hy.2.trans hx.2⟩
  have hxyN : x - y ∈ Set.Icc 0 (N : ℝ) := ⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1).trans hx.2⟩
  simp [Set.indicator_of_mem hyN, Set.indicator_of_mem hxyN]

private lemma integrableOn_halfLineConv_Icc_of_locIntegrable {u v : ℝ → ℝ}
    (hu : Measurable u) (hv : Measurable v)
    (hui : ∀ T ≥ 0, IntegrableOn u (Set.Icc 0 T))
    (hvi : ∀ T ≥ 0, IntegrableOn v (Set.Icc 0 T)) {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (halfLineConv u v) (Set.Icc 0 T) :=
  ((integrableOn_halfLineConv_Ici_of_signed (hu.indicator measurableSet_Icc)
    (hv.indicator measurableSet_Icc)
    (((integrable_indicator_iff measurableSet_Icc).mpr (hui T hT)).integrableOn)
    (((integrable_indicator_iff measurableSet_Icc).mpr (hvi T hT)).integrableOn)).mono_set
    Set.Icc_subset_Ici_self).congr_fun (fun _ hx ↦ halfLineConv_indicator_Icc hx.2)
    measurableSet_Icc

private lemma ae_halfLineConv_congr_left {u₁ u₂ v : ℝ → ℝ}
    (h : u₁ =ᵐ[volume.restrict (Set.Ici 0)] u₂) (x : ℝ) :
    halfLineConv u₁ v x = halfLineConv u₂ v x := by
  rw [halfLineConv_apply, halfLineConv_apply]
  exact integral_congr_ae <|
    (ae_restrict_of_ae_restrict_of_subset Set.Icc_subset_Ici_self h).mono fun y hy ↦ by
      dsimp only; rw [hy]

private lemma ae_halfLineConv_congr_right {u v₁ v₂ : ℝ → ℝ}
    (h : v₁ =ᵐ[volume.restrict (Set.Ici 0)] v₂) (x : ℝ) :
    halfLineConv u v₁ x = halfLineConv u v₂ x := by
  rw [halfLineConv_comm u v₁ x, halfLineConv_comm u v₂ x]
  exact ae_halfLineConv_congr_left h x

private lemma setIntegral_Ioc_halfLineConv_eq {u v : ℝ → ℝ}
    (hu : Measurable u) (hv : Measurable v)
    (hui : ∀ T ≥ 0, IntegrableOn u (Set.Icc 0 T))
    (hvi : ∀ T ≥ 0, IntegrableOn v (Set.Icc 0 T)) {x : ℝ} (hx : 0 ≤ x) :
    ∫ s in Set.Ioc 0 x, halfLineConv u v s =
      ∫ y in Set.Icc 0 x, u (x - y) * ∫ z in Set.Ioc 0 y, v z := by
  let uX := (Set.Icc 0 x).indicator u
  let vX := (Set.Icc 0 x).indicator v
  let G : ℝ → ℝ → ℝ := fun s y ↦
    {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ x}.indicator (fun p ↦ v (p.1 - p.2) * u p.2) (s, y)
  have hG_m : Measurable (Function.uncurry G) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ v (p.1 - p.2) * u p.2).indicator <|
      (measurableSet_le measurable_const measurable_snd).inter
        ((measurableSet_le measurable_snd measurable_fst).inter
          (measurableSet_le measurable_fst measurable_const))
  have hG_int : Integrable (Function.uncurry G) (volume.prod volume) := by
    refine ⟨hG_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hG_m.eNorm.aemeasurable]
    have huX_i : Integrable uX := (integrable_indicator_iff measurableSet_Icc).mpr (hui x hx)
    have hvX_i : Integrable vX := (integrable_indicator_iff measurableSet_Icc).mpr (hvi x hx)
    refine lt_of_le_of_lt
      ((lintegral_mono (g := fun y ↦ (∫⁻ w, ‖vX w‖ₑ) * ‖uX y‖ₑ) fun y ↦ ?_).trans_eq
        (lintegral_const_mul _ (hu.indicator measurableSet_Icc).eNorm))
      (ENNReal.mul_lt_top hvX_i.2 huX_i.2)
    simp only [Function.uncurry_apply_pair]
    by_cases hy : y ∈ Set.Icc 0 x
    · rw [← lintegral_add_left_eq_self (fun s ↦ ‖G s y‖ₑ) y,
        ← lintegral_mul_const _ (hv.indicator measurableSet_Icc).eNorm]
      refine lintegral_mono fun w ↦ ?_
      by_cases hw : w ∈ Set.Icc 0 (x - y)
      · have hwX : w ∈ Set.Icc 0 x := ⟨hw.1, hw.2.trans (sub_le_self x hy.1)⟩
        have hm : (y + w, y) ∈ {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ x} :=
          ⟨hy.1, le_add_of_nonneg_right hw.1, by linarith [hw.2]⟩
        dsimp only [G, uX]
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hwX, Set.indicator_of_mem hy,
          add_sub_cancel_left, eNorm_mul]
      · have hnot : (y + w, y) ∉ {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ x} :=
          fun h ↦ hw ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
        dsimp only [G]
        rw [Set.indicator_of_notMem hnot]
        simp
    · have hzero : (∫⁻ s, ‖G s y‖ₑ) = 0 :=
        (lintegral_eq_zero_iff (hG_m.eNorm.comp (measurable_id.prodMk measurable_const))).mpr
          (Filter.Eventually.of_forall fun s ↦ by
            have hnot : ¬ (0 ≤ y ∧ y ≤ s ∧ s ≤ x) := fun h ↦ hy ⟨h.1, h.2.1.trans h.2.2⟩
            simp [G, Set.indicator, hnot])
      simp [hzero]
  have hLHS : ∫ s in Set.Ioc 0 x, halfLineConv u v s = ∫ s, ∫ y, G s y := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ Set.Icc 0 x
    · rw [Set.indicator_of_mem hs, halfLineConv_apply, ← integral_indicator measurableSet_Icc]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        by_cases hy : 0 ≤ y ∧ y ≤ s <;> simp [G, hs.2, hy, Set.indicator, mul_comm])
    · rw [Set.indicator_of_notMem hs]; symm
      exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ by
        have hnot : ¬ (0 ≤ y ∧ y ≤ s ∧ s ≤ x) := fun h ↦ hs ⟨h.1.trans h.2.1, h.2.2⟩
        simp [G, Set.indicator, hnot])
  have hRHS : ∫ y, ∫ s, G s y = ∫ y in Set.Icc 0 x, u y * ∫ z in Set.Ioc 0 (x - y), v z := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Set.Icc 0 x
    · rw [Set.indicator_of_mem hy, Measure.restrict_congr_set Ioc_ae_eq_Icc, mul_comm (u y),
        ← integral_mul_const, ← integral_indicator measurableSet_Icc]
      dsimp only; rw [← integral_add_left_eq_self (fun s ↦ G s y) y]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ Set.Icc 0 (x - y)
      · have hm : (y + z, y) ∈ {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ x} :=
          ⟨hy.1, le_add_of_nonneg_right hz.1, by linarith [hz.2]⟩
        dsimp only [G]
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hz, add_sub_cancel_left]
      · have hnot : (y + z, y) ∉ {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ x} :=
          fun h ↦ hz ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
        dsimp only [G]
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hz]
    · rw [Set.indicator_of_notMem hy]
      exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s ↦ by
        have hnot : ¬ (0 ≤ y ∧ y ≤ s ∧ s ≤ x) := fun h ↦ hy ⟨h.1, h.2.1.trans h.2.2⟩
        simp [G, Set.indicator, hnot])
  rw [hLHS, integral_integral_swap hG_int, hRHS]
  exact setIntegral_Icc_reflect (F := fun y w ↦ u y * ∫ z in Set.Ioc 0 w, v z) x

private lemma measurable_indicator_Icc_of_continuousOn {F : ℝ → ℝ} {S : ℝ}
    (hF : ContinuousOn F (Set.Icc 0 S)) : Measurable ((Set.Icc 0 S).indicator F) :=
  measurable_of_isOpen fun U hU ↦ by
    classical
    have hpre : (Set.Icc 0 S).indicator F ⁻¹' U = (F ⁻¹' U ∩ Set.Icc 0 S) ∪
        (if (0 : ℝ) ∈ U then (Set.Icc 0 S)ᶜ else ∅) := by
      ext x; by_cases hx : x ∈ Set.Icc 0 S <;> simp [hx]
    rw [hpre]
    rcases (continuousOn_iff_isClosed.mp hF) Uᶜ hU.isClosed_compl with ⟨C, hC, hCeq⟩
    have hcompl : F ⁻¹' U ∩ Set.Icc 0 S = Set.Icc 0 S \ C := Set.ext fun x ↦
      ⟨fun ⟨hxU, hx⟩ ↦ ⟨hx, fun hxC ↦ (hCeq.symm ▸ ⟨hxC, hx⟩ : x ∈ F ⁻¹' Uᶜ ∩ Set.Icc 0 S).1 hxU⟩,
        fun ⟨hx, hxC⟩ ↦ ⟨by by_contra h; exact hxC (hCeq ▸ ⟨h, hx⟩ : x ∈ C ∩ Set.Icc 0 S).1, hx⟩⟩
    rw [hcompl]
    refine (measurableSet_Icc.diff hC.measurableSet).union ?_
    split_ifs
    · exact measurableSet_Icc.compl
    · exact MeasurableSet.empty

section VolterraInversion

variable {f : ℝ → ℝ} (hf : Measurable f) (hfi : ∀ T ≥ 0, IntegrableOn f (Set.Icc 0 T))
include hf hfi

/-- Direct causal Volterra inversion on $L^1_{\mathrm{loc}}([0, \infty))$: if
$g + f * g = h$ almost everywhere on $[0, \infty)$, then $g = h - \varphi_f * h$ almost everywhere
on $[0, \infty)$. -/
theorem ae_eq_sub_halfLineConv_halfLineDeconv {g h : ℝ → ℝ}
    (hg : Measurable g) (hgi : ∀ T ≥ 0, IntegrableOn g (Set.Icc 0 T))
    (heq : ∀ᵐ x ∂(volume.restrict (Set.Ici 0)), g x + halfLineConv f g x = h x) :
    ∀ᵐ x ∂(volume.restrict (Set.Ici 0)),
      g x = h x - halfLineConv (halfLineDeconv f) h x := by
  let φ := halfLineDeconv f
  have hφ_m : Measurable φ := measurable_halfLineDeconv hf
  have hφ_i : ∀ T ≥ 0, IntegrableOn φ (Set.Icc 0 T) :=
    fun T hT ↦ integrableOn_halfLineDeconv_Icc hf hfi hT
  have hfg_m : Measurable (halfLineConv f g) := measurable_halfLineConv hf hg
  have hfg_i : ∀ T ≥ 0, IntegrableOn (halfLineConv f g) (Set.Icc 0 T) :=
    fun T hT ↦ integrableOn_halfLineConv_Icc_of_locIntegrable hf hg hfi hgi hT
  filter_upwards [heq, ae_halfLineConv_assoc hφ_m hf hg hφ_i hfi hgi,
    ae_integrableOn_Icc_mul_sub_of_locIntegrable hφ_m hg hφ_i hgi,
    ae_integrableOn_Icc_mul_sub_of_locIntegrable hφ_m hfg_m hφ_i hfg_i,
    ae_integrableOn_Icc_mul_sub_of_locIntegrable (measurable_halfLineConv hφ_m hf) hg
      (fun T hT ↦ integrableOn_halfLineConv_Icc_of_locIntegrable hφ_m hf hφ_i hfi hT) hgi]
    with x hx hassoc_x hi_φg hi_φfg hi_φfg'
  have hlin : halfLineConv φ h x = halfLineConv φ g x + halfLineConv φ (halfLineConv f g) x := by
    rw [ae_halfLineConv_congr_right (heq.mono fun _ h ↦ h.symm) x]
    exact halfLineConv_add_right hi_φg hi_φfg
  have hsum : halfLineConv φ g x + halfLineConv (halfLineConv φ f) g x = halfLineConv f g x := by
    rw [← halfLineConv_add_left hi_φg hi_φfg']
    exact ae_halfLineConv_congr_left (ae_halfLineDeconv_add_conv_eq hf hfi) x
  linarith [hx, hlin, hassoc_x, hsum]

/-- Everywhere primitive deconvolution identity on $[0, \infty)$: setting
$F(x) = \int_{(0, x]} f$ and $\Phi(x) = \int_{(0, x]} \varphi_f$, one has
$\Phi(x) + \int_{[0, x]} f(x - y)\,\Phi(y)\,dy = F(x)$ for every $x \ge 0$. -/
theorem primitive_halfLineDeconv_add_conv_eq {x : ℝ} (hx : 0 ≤ x) :
    (∫ y in Set.Ioc 0 x, halfLineDeconv f y) +
      ∫ y in Set.Icc 0 x, f (x - y) * ∫ z in Set.Ioc 0 y, halfLineDeconv f z =
    ∫ y in Set.Ioc 0 x, f y := by
  have hφ_m : Measurable (halfLineDeconv f) := measurable_halfLineDeconv hf
  have hφ_i : ∀ T ≥ 0, IntegrableOn (halfLineDeconv f) (Set.Icc 0 T) :=
    fun T hT ↦ integrableOn_halfLineDeconv_Icc hf hfi hT
  rw [← setIntegral_Ioc_halfLineConv_eq hf hφ_m hfi hφ_i hx,
    ← integral_add ((hφ_i x hx).mono_set Set.Ioc_subset_Icc_self)
      ((integrableOn_halfLineConv_Icc_of_locIntegrable hf hφ_m hfi hφ_i hx).mono_set
        Set.Ioc_subset_Icc_self)]
  exact integral_congr_ae <| ae_restrict_of_ae_restrict_of_subset
    (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self)
    (ae_halfLineDeconv_add_conv_comm_eq hf hfi)

/-- Everywhere inverse primitive identity on $[0, \infty)$: setting
$F(x) = \int_{(0, x]} f$ and $\Phi(x) = \int_{(0, x]} \varphi_f$, one has
$\Phi(x) = F(x) - \int_{[0, x]} \varphi_f(x - y)\,F(y)\,dy$ for every $x \ge 0$. -/
theorem primitive_halfLineDeconv_eq_sub_conv {x : ℝ} (hx : 0 ≤ x) :
    (∫ y in Set.Ioc 0 x, halfLineDeconv f y) =
      (∫ y in Set.Ioc 0 x, f y) -
        ∫ y in Set.Icc 0 x, halfLineDeconv f (x - y) * ∫ z in Set.Ioc 0 y, f z := by
  have hφ_m : Measurable (halfLineDeconv f) := measurable_halfLineDeconv hf
  have hφ_i : ∀ T ≥ 0, IntegrableOn (halfLineDeconv f) (Set.Icc 0 T) :=
    fun T hT ↦ integrableOn_halfLineDeconv_Icc hf hfi hT
  have hadd : (∫ y in Set.Ioc 0 x, halfLineDeconv f y) +
      ∫ y in Set.Ioc 0 x, halfLineConv (halfLineDeconv f) f y = ∫ y in Set.Ioc 0 x, f y := by
    rw [← integral_add ((hφ_i x hx).mono_set Set.Ioc_subset_Icc_self)
      ((integrableOn_halfLineConv_Icc_of_locIntegrable hφ_m hf hφ_i hfi hx).mono_set
         Set.Ioc_subset_Icc_self)]
    exact integral_congr_ae <| ae_restrict_of_ae_restrict_of_subset
      (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self)
      (ae_halfLineDeconv_add_conv_eq hf hfi)
  rw [setIntegral_Ioc_halfLineConv_eq hφ_m hf hφ_i hfi hx] at hadd; linarith

/-- Measure/Stieltjes integrated Volterra inversion: if a locally finite measure $M$ on
$(0, \infty)$ and locally integrable functions $g, m_0$ satisfy the integrated Volterra equation
$\int_{(0, S]} g + \int_{(0, S]} F(S - u)\,g(u)\,du
  = \int_{(0, S]} m_0 + \int_{(0, S)} F(S - u)\,dM(u)$
for all $S \ge 0$, where $F(x) = \int_{(0, x]} f$, then for all $S \ge 0$,
$\int_{(0, S]} g = \int_{(0, S]} (m_0 - \varphi_f * m_0) + \int_{(0, S)} \Phi(S - u)\,dM(u)$
where $\Phi(x) = \int_{(0, x]} \varphi_f$. -/
theorem setIntegral_Ioc_eq_of_integrated_volterra_measure {M : Measure ℝ}
    (hM_fin : ∀ T ≥ 0, M (Set.Ioc 0 T) < ∞)
    {g m₀ : ℝ → ℝ} (hg : Measurable g) (hm₀ : Measurable m₀)
    (hgi : ∀ T ≥ 0, IntegrableOn g (Set.Icc 0 T))
    (hm₀i : ∀ T ≥ 0, IntegrableOn m₀ (Set.Icc 0 T))
    (heq : ∀ S ≥ 0,
      (∫ s in Set.Ioc 0 S, g s) +
        ∫ u in Set.Ioc 0 S, (∫ y in Set.Ioc 0 (S - u), f y) * g u =
      (∫ s in Set.Ioc 0 S, m₀ s) +
        ∫ u in Set.Ioo 0 S, (∫ y in Set.Ioc 0 (S - u), f y) ∂M) :
    ∀ S ≥ 0,
      ∫ s in Set.Ioc 0 S, g s =
        (∫ s in Set.Ioc 0 S, (m₀ s - halfLineConv (halfLineDeconv f) m₀ s)) +
          ∫ u in Set.Ioo 0 S, (∫ y in Set.Ioc 0 (S - u), halfLineDeconv f y) ∂M := by
  let φ := halfLineDeconv f
  let F : ℝ → ℝ := fun x ↦ ∫ y in Set.Ioc 0 x, f y
  let Φ : ℝ → ℝ := fun x ↦ ∫ y in Set.Ioc 0 x, φ y
  have hφ_m : Measurable φ := measurable_halfLineDeconv hf
  have hφ_i : ∀ T ≥ 0, IntegrableOn φ (Set.Icc 0 T) :=
    fun T hT ↦ integrableOn_halfLineDeconv_Icc hf hfi hT
  have hF_cont : ∀ T ≥ 0, ContinuousOn F (Set.Icc 0 T) :=
    fun T hT ↦ intervalIntegral.continuousOn_primitive (hfi T hT)
  have hG_eq : ∀ S ≥ 0, (∫ s in Set.Ioc 0 S, g s) + ∫ s in Set.Ioc 0 S, halfLineConv f g s =
      (∫ s in Set.Ioc 0 S, m₀ s) + ∫ u in Set.Ioo 0 S, F (S - u) ∂M := fun S hS ↦ by
    have hconv : ∫ s in Set.Ioc 0 S, halfLineConv f g s =
        ∫ u in Set.Ioc 0 S, F (S - u) * g u := by
      rw [setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ halfLineConv_comm f g s,
        setIntegral_Ioc_halfLineConv_eq hg hf hgi hfi hS,
        setIntegral_Icc_reflect (F := fun y u ↦ g u * ∫ z in Set.Ioc 0 y, f z) S,
        ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ mul_comm _ _
    rw [hconv]; exact heq S hS
  intro S hS
  have : IsFiniteMeasure (M.restrict (Set.Ioo 0 S)) := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top (hM_fin S hS).ne (measure_mono Set.Ioo_subset_Ioc_self))
  let G : ℝ → ℝ := fun v ↦ ∫ s in Set.Ioc 0 v, g s
  let H : ℝ → ℝ := fun v ↦ ∫ s in Set.Ioc 0 v, halfLineConv f g s
  let M0 : ℝ → ℝ := fun v ↦ ∫ s in Set.Ioc 0 v, m₀ s
  let J : ℝ → ℝ := fun v ↦ ∫ u in Set.Ioo 0 v, F (v - u) ∂M
  have hφS_i : IntegrableOn (fun v ↦ φ (S - v)) (Set.Icc 0 S) := by
    rw [← integrable_indicator_iff measurableSet_Icc]
    refine (((integrable_indicator_iff measurableSet_Icc).mpr (hφ_i S hS)).comp_sub_left S).congr
      (Filter.Eventually.of_forall fun v ↦ ?_)
    by_cases hv : v ∈ Set.Icc 0 S
    · have hsv : S - v ∈ Set.Icc 0 S := ⟨sub_nonneg.mpr hv.2, sub_le_self S hv.1⟩
      simp [Set.indicator_of_mem hv, Set.indicator_of_mem hsv]
    · have hsv : S - v ∉ Set.Icc 0 S := fun h ↦ hv ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [Set.indicator_of_notMem hv, Set.indicator_of_notMem hsv]
  have hmul_cont_i : ∀ {w : ℝ → ℝ}, ContinuousOn w (Set.Icc 0 S) →
      IntegrableOn (fun v ↦ φ (S - v) * w v) (Set.Icc 0 S) := fun {w} hw ↦ by
    rcases isCompact_Icc.exists_bound_of_continuousOn hw with ⟨C, hC⟩
    exact hφS_i.mul_bdd (hw.aestronglyMeasurable measurableSet_Icc)
      (ae_restrict_of_forall_mem measurableSet_Icc hC)
  let K : ℝ → ℝ → ℝ := fun v u ↦ if u < v then φ (S - v) * F (v - u) else 0
  have hprod_mem : ∀ᵐ p ∂((volume.restrict (Set.Icc 0 S)).prod (M.restrict (Set.Ioo 0 S))),
      p ∈ Set.Icc 0 S ×ˢ Set.Ioo 0 S :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Ioo)).mpr
      (ae_restrict_of_forall_mem measurableSet_Icc fun _ hv ↦
        ae_restrict_of_forall_mem measurableSet_Ioo fun _ hu ↦ ⟨hv, hu⟩)
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (Set.Icc 0 S)).prod (M.restrict (Set.Ioo 0 S))) := by
    rcases isCompact_Icc.exists_bound_of_continuousOn (hF_cont S hS) with ⟨CF, hCF⟩
    let F_S : ℝ → ℝ := (Set.Icc 0 S).indicator F
    have hK_S_m : Measurable
        (fun p : ℝ × ℝ ↦ if p.2 < p.1 then φ (S - p.1) * F_S (p.1 - p.2) else 0) :=
      ((hφ_m.comp (measurable_const.sub measurable_fst)).mul
        ((measurable_indicator_Icc_of_continuousOn (hF_cont S hS)).comp
          (measurable_fst.sub measurable_snd))).ite
        (measurableSet_lt measurable_snd measurable_fst) measurable_const
    have hK_meas : AEStronglyMeasurable (Function.uncurry K)
        ((volume.restrict (Set.Icc 0 S)).prod (M.restrict (Set.Ioo 0 S))) := by
      refine hK_S_m.aestronglyMeasurable.congr ?_
      filter_upwards [hprod_mem] with ⟨v, u⟩ hp
      by_cases hlt : u < v
      · have hvu : v - u ∈ Set.Icc 0 S := ⟨sub_nonneg.mpr hlt.le, by linarith [hp.1.2, hp.2.1]⟩
        simp [K, F_S, hlt, Set.indicator_of_mem hvu]
      · simp [K, hlt]
    refine ((hφS_i.norm.mul_const CF).comp_fst (M.restrict (Set.Ioo 0 S))).mono' hK_meas ?_
    filter_upwards [hprod_mem] with ⟨v, u⟩ hp
    by_cases hlt : u < v
    · have hvu : v - u ∈ Set.Icc 0 S := ⟨sub_nonneg.mpr hlt.le, by linarith [hp.1.2, hp.2.1]⟩
      simp only [Function.uncurry_apply_pair, K, hlt, ↓reduceIte, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using hCF (v - u) hvu) (abs_nonneg _)
    · simp only [Function.uncurry_apply_pair, K, hlt, ↓reduceIte, Real.norm_eq_abs, abs_zero]
      exact mul_nonneg (abs_nonneg _) (le_trans (norm_nonneg _) (hCF 0 ⟨le_rfl, hS⟩))
  have hJ_eq : ∀ v ∈ Set.Icc 0 S, φ (S - v) * J v = ∫ u in Set.Ioo 0 S, K v u ∂M := fun v hv ↦ by
    dsimp only [J]
    rw [← integral_const_mul, ← Measure.restrict_restrict_of_subset (Set.Ioo_subset_Ioo_right hv.2),
      ← integral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    by_cases hlt : u < v
    · have huv : u ∈ Set.Ioo 0 v := ⟨hu.1, hlt⟩
      rw [Set.indicator_of_mem huv]; simp [K, hlt]
    · have huv : u ∉ Set.Ioo 0 v := fun h ↦ hlt h.2
      rw [Set.indicator_of_notMem huv]; simp [K, hlt]
  have hJ_i : IntegrableOn (fun v ↦ φ (S - v) * J v) (Set.Icc 0 S) :=
    IntegrableOn.congr_fun hK_int.integral_prod_left (fun v hv ↦ (hJ_eq v hv).symm)
      measurableSet_Icc
  have hconv_id : (∫ v in Set.Icc 0 S, φ (S - v) * G v) + ∫ v in Set.Icc 0 S, φ (S - v) * H v =
      (∫ v in Set.Icc 0 S, φ (S - v) * M0 v) + ∫ v in Set.Icc 0 S, φ (S - v) * J v := by
    rw [← integral_add (hmul_cont_i (intervalIntegral.continuousOn_primitive (hgi S hS)))
        (hmul_cont_i (intervalIntegral.continuousOn_primitive
          (integrableOn_halfLineConv_Icc_of_locIntegrable hf hg hfi hgi hS))),
      ← integral_add (hmul_cont_i (intervalIntegral.continuousOn_primitive (hm₀i S hS))) hJ_i]
    exact setIntegral_congr_fun measurableSet_Icc fun v hv ↦ by
      rw [← mul_add, ← mul_add, hG_eq v hv.1]
  have hterm_GH : (∫ v in Set.Icc 0 S, φ (S - v) * G v) +
      ∫ v in Set.Icc 0 S, φ (S - v) * H v = H S := by
    rw [← setIntegral_Ioc_halfLineConv_eq hφ_m hg hφ_i hgi hS,
      ← setIntegral_Ioc_halfLineConv_eq hφ_m (measurable_halfLineConv hf hg) hφ_i
        (fun T hT ↦ integrableOn_halfLineConv_Icc_of_locIntegrable hf hg hfi hgi hT) hS,
      ← integral_add
        ((integrableOn_halfLineConv_Icc_of_locIntegrable hφ_m hg hφ_i hgi hS).mono_set
          Set.Ioc_subset_Icc_self)
        ((integrableOn_halfLineConv_Icc_of_locIntegrable hφ_m (measurable_halfLineConv hf hg)
          hφ_i (fun T hT ↦ integrableOn_halfLineConv_Icc_of_locIntegrable hf hg hfi hgi hT)
          hS).mono_set Set.Ioc_subset_Icc_self)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self)
        (ae_halfLineConv_assoc hφ_m hf hg hφ_i hfi hgi),
      ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self)
        (ae_integrableOn_Icc_mul_sub_of_locIntegrable hφ_m hg hφ_i hgi),
      ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self)
        (ae_integrableOn_Icc_mul_sub_of_locIntegrable (measurable_halfLineConv hφ_m hf) hg
          (fun T hT ↦ integrableOn_halfLineConv_Icc_of_locIntegrable hφ_m hf hφ_i hfi hT) hgi)]
      with s hs_assoc hi1 hi2
    rw [← hs_assoc, ← halfLineConv_add_left hi1 hi2]
    exact ae_halfLineConv_congr_left (ae_halfLineDeconv_add_conv_eq hf hfi) s
  have hterm_J : ∫ v in Set.Icc 0 S, φ (S - v) * J v =
      ∫ u in Set.Ioo 0 S, (F (S - u) - Φ (S - u)) ∂M := by
    rw [setIntegral_congr_fun measurableSet_Icc hJ_eq, integral_integral_swap hK_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hsub : ∫ v in Set.Icc 0 S, K v u = ∫ y in Set.Icc 0 (S - u), φ (S - u - y) * F y := by
      rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
        ← integral_add_left_eq_self (fun v ↦ (Set.Icc 0 S).indicator (fun v ↦ K v u) v) u]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ Set.Icc 0 (S - u)
      · have huv : u + y ∈ Set.Icc 0 S := ⟨by linarith [hu.1, hy.1], by linarith [hy.2]⟩
        by_cases hy0 : 0 < y
        · have hlt : u < u + y := by linarith
          simp [K, Set.indicator_of_mem huv, Set.indicator_of_mem hy, hlt, sub_add_eq_sub_sub]
        · have hyz : y = 0 := le_antisymm (not_lt.mp hy0) hy.1
          subst hyz
          simp [K, F, Set.indicator_of_mem hy]
      · by_cases huv : u + y ∈ Set.Icc 0 S
        · have hnot : ¬ (u < u + y) := fun h ↦ hy ⟨by linarith, by linarith [huv.2]⟩
          simp [K, Set.indicator_of_mem huv, Set.indicator_of_notMem hy, hnot]
        · simp [Set.indicator_of_notMem huv, Set.indicator_of_notMem hy]
    rw [hsub]
    have hprim := primitive_halfLineDeconv_eq_sub_conv hf hfi (sub_nonneg.mpr hu.2.le)
    dsimp only [Φ, F, φ] at hprim ⊢; linarith
  have hcont_int_M : ∀ {w : ℝ → ℝ}, ContinuousOn w (Set.Icc 0 S) →
      IntegrableOn (fun u ↦ w (S - u)) (Set.Ioo 0 S) M := fun {w} hw ↦ by
    have hcont : ContinuousOn (fun u ↦ w (S - u)) (Set.Icc 0 S) :=
      hw.comp (continuousOn_const.sub continuousOn_id)
        fun u hu ↦ ⟨sub_nonneg.mpr hu.2, sub_le_self S hu.1⟩
    rcases isCompact_Icc.exists_bound_of_continuousOn hcont with ⟨C, hC⟩
    exact Integrable.of_bound
      ((hcont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ hC u (Set.Ioo_subset_Icc_self hu))
  have hM_sub : ∫ u in Set.Ioo 0 S, (F (S - u) - Φ (S - u)) ∂M =
      (∫ u in Set.Ioo 0 S, F (S - u) ∂M) - ∫ u in Set.Ioo 0 S, Φ (S - u) ∂M :=
    integral_sub (hcont_int_M (hF_cont S hS))
      (hcont_int_M (intervalIntegral.continuousOn_primitive (hφ_i S hS)))
  have hm₀_sub : ∫ s in Set.Ioc 0 S, (m₀ s - halfLineConv φ m₀ s) =
      M0 S - ∫ s in Set.Ioc 0 S, halfLineConv φ m₀ s :=
    integral_sub ((hm₀i S hS).mono_set Set.Ioc_subset_Icc_self)
      ((integrableOn_halfLineConv_Icc_of_locIntegrable hφ_m hm₀ hφ_i hm₀i hS).mono_set
        Set.Ioc_subset_Icc_self)
  have hGS := hG_eq S hS
  rw [hterm_GH, (setIntegral_Ioc_halfLineConv_eq hφ_m hm₀ hφ_i hm₀i hS).symm,
    hterm_J, hM_sub] at hconv_id
  rw [hm₀_sub]
  dsimp only [G, H, M0, Φ] at hGS hconv_id ⊢; linarith

end VolterraInversion

end HalfLineDeconv

/-! ### 3. Reciprocal Positivity and Subcriticality Duality -/

/-- Canonical nonnegative causal projection of `halfLineDeconv f`:
`halfLineDeconvPos f x = if 0 ≤ x then max (halfLineDeconv f x) 0 else 0`. -/
def halfLineDeconvPos (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then max (halfLineDeconv f x) 0 else 0

/-- Definitional unfolding of `MeasureTheory.halfLineDeconvPos`. -/
theorem halfLineDeconvPos_def (f : ℝ → ℝ) :
    halfLineDeconvPos f = fun x ↦ if 0 ≤ x then max (halfLineDeconv f x) 0 else 0 := by rfl

@[simp, grind =] theorem halfLineDeconvPos_apply (f : ℝ → ℝ) (x : ℝ) :
    halfLineDeconvPos f x = if 0 ≤ x then max (halfLineDeconv f x) 0 else 0 := by rfl

/-- `halfLineDeconvPos` is pointwise nonnegative on $\mathbb{R}$. -/
theorem halfLineDeconvPos_nonneg (f : ℝ → ℝ) (x : ℝ) : 0 ≤ halfLineDeconvPos f x := by
  rw [halfLineDeconvPos_apply]; split_ifs <;> positivity

/-- `halfLineDeconvPos` preserves measurability. -/
theorem measurable_halfLineDeconvPos {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (halfLineDeconvPos f) :=
  ((measurable_halfLineDeconv hf).max measurable_const).ite
    (measurableSet_Ici : MeasurableSet {x : ℝ | 0 ≤ x}) measurable_const

section ReciprocalDuality

variable {f : ℝ → ℝ} (hf : Measurable f) (hf₀ : ∀ x ≥ 0, 0 ≤ f x)
  (hfi : IntegrableOn f (Set.Ici 0))
  (hdeconv₀ : ∀ᵐ x ∂(volume.restrict (Set.Ici 0)), 0 ≤ halfLineDeconv f x)
include hf hf₀ hfi hdeconv₀

omit hf hf₀ hfi in
/-- When `halfLineDeconv f` is a.e. nonnegative on $[0, \infty)$, `halfLineDeconvPos f` agrees
almost everywhere with `halfLineDeconv f` on $[0, \infty)$. -/
theorem ae_halfLineDeconvPos_eq :
    halfLineDeconvPos f =ᵐ[volume.restrict (Set.Ici 0)] halfLineDeconv f := by
  filter_upwards [ae_restrict_mem measurableSet_Ici, hdeconv₀] with x (hx : 0 ≤ x) hφx
  simp only [halfLineDeconvPos_apply, hx, ↓reduceIte, max_eq_left hφx]

/-- If $f \ge 0$ is measurable and integrable on $[0, \infty)$ and its causal Volterra
deconvolution $\varphi_f$ is almost everywhere nonnegative on $[0, \infty)$, then
$\varphi_f \le f$ almost everywhere on $[0, \infty)$. -/
theorem ae_halfLineDeconv_le_of_ae_nonneg :
    ∀ᵐ x ∂(volume.restrict (Set.Ici 0)), halfLineDeconv f x ≤ f x := by
  have hloc : ∀ T ≥ 0, IntegrableOn f (Set.Icc 0 T) :=
    fun _ _ ↦ hfi.mono_set Set.Icc_subset_Ici_self
  have hae : halfLineDeconvPos f =ᵐ[volume.restrict (Set.Ici 0)] halfLineDeconv f :=
    ae_halfLineDeconvPos_eq hdeconv₀
  filter_upwards [ae_halfLineDeconv_add_conv_eq hf hloc] with x hx
  have hnn : 0 ≤ halfLineConv (halfLineDeconv f) f x := by
    rw [← ae_halfLineConv_congr_left hae x]
    exact halfLineConv_nonneg (fun y _ ↦ halfLineDeconvPos_nonneg f y) hf₀ x
  linarith

/-- Under nonnegative $f \in L^1([0, \infty))$ with a.e. nonnegative deconvolution,
`halfLineDeconvPos f` satisfies $0 \le f - \varphi_+$ a.e. on $[0, \infty)$ and lies in
$L^1([0, \infty))$. -/
theorem integrableOn_halfLineDeconvPos_Ici :
    (∀ᵐ x ∂(volume.restrict (Set.Ici 0)), 0 ≤ f x - halfLineDeconvPos f x) ∧
      IntegrableOn (halfLineDeconvPos f) (Set.Ici 0) := by
  have hae := ae_halfLineDeconvPos_eq hdeconv₀
  have hle : ∀ᵐ x ∂(volume.restrict (Set.Ici 0)), 0 ≤ f x - halfLineDeconvPos f x := by
    filter_upwards [hae, ae_halfLineDeconv_le_of_ae_nonneg hf hf₀ hfi hdeconv₀] with x h1 h2
    rw [h1]; linarith
  refine ⟨hle, hfi.mono' (measurable_halfLineDeconvPos hf).aestronglyMeasurable ?_⟩
  filter_upwards [hle] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (halfLineDeconvPos_nonneg f x)]; linarith

/-- Exact $L^1([0, \infty))$ mass formula for a nonnegative causal deconvolution:
$\int_0^\infty \varphi_+(x)\,dx = \frac{\int_0^\infty f(x)\,dx}{1 + \int_0^\infty f(x)\,dx}$. -/
theorem setIntegral_Ici_halfLineDeconvPos :
    ∫ x in Set.Ici 0, halfLineDeconvPos f x =
      (∫ x in Set.Ici 0, f x) / (1 + ∫ x in Set.Ici 0, f x) := by
  have hloc : ∀ T ≥ 0, IntegrableOn f (Set.Icc 0 T) :=
    fun _ _ ↦ hfi.mono_set Set.Icc_subset_Ici_self
  have hm := measurable_halfLineDeconvPos hf
  have hae := ae_halfLineDeconvPos_eq hdeconv₀
  have hint := (integrableOn_halfLineDeconvPos_Ici hf hf₀ hfi hdeconv₀).2
  have hres_ae : ∀ᵐ x ∂(volume.restrict (Set.Ici 0)),
      halfLineDeconvPos f x + halfLineConv (halfLineDeconvPos f) f x = f x := by
    filter_upwards [hae, ae_halfLineDeconv_add_conv_eq hf hloc] with x hx1 hx2
    rw [hx1, ae_halfLineConv_congr_left hae x, hx2]
  have hint_eq : (∫ x in Set.Ici 0, halfLineDeconvPos f x) +
      (∫ x in Set.Ici 0, halfLineDeconvPos f x) * (∫ x in Set.Ici 0, f x) =
      ∫ x in Set.Ici 0, f x := by
    rw [← setIntegral_Ici_halfLineConv hm hf (fun y _ ↦ halfLineDeconvPos_nonneg f y) hf₀ hint hfi,
      ← integral_add hint
        (integrableOn_halfLineConv_Ici hm hf (fun y _ ↦ halfLineDeconvPos_nonneg f y) hf₀ hint hfi)]
    exact integral_congr_ae hres_ae
  have hI : 0 ≤ ∫ x in Set.Ici 0, f x := setIntegral_nonneg measurableSet_Ici hf₀
  have hden : 0 < 1 + ∫ x in Set.Ici 0, f x := by linarith
  exact eq_div_of_mul_eq hden.ne' (by linarith)

/-- Strict subcriticality of any nonnegative causal deconvolution of a nonnegative
$L^1([0, \infty))$ kernel: $\int_0^\infty \varphi_+(x)\,dx < 1$. -/
theorem setIntegral_Ici_halfLineDeconvPos_lt_one :
    ∫ x in Set.Ici 0, halfLineDeconvPos f x < 1 := by
  rw [setIntegral_Ici_halfLineDeconvPos hf hf₀ hfi hdeconv₀]
  have hI : 0 ≤ ∫ x in Set.Ici 0, f x := setIntegral_nonneg measurableSet_Ici hf₀
  exact (div_lt_one (by linarith)).mpr (by linarith)

/-- Reciprocal resolvent duality: if $f \ge 0$ lies in $L^1([0, \infty))$ and its causal Volterra
deconvolution $\varphi_f$ is a.e. nonnegative, then $f$ agrees a.e. on $[0, \infty)$ with the
subcritical Neumann-series resolvent `halfLineResolvent (halfLineDeconvPos f)`. -/
theorem ae_eq_halfLineResolvent_halfLineDeconvPos :
    f =ᵐ[volume.restrict (Set.Ici 0)] halfLineResolvent (halfLineDeconvPos f) := by
  have hloc : ∀ T ≥ 0, IntegrableOn f (Set.Icc 0 T) :=
    fun _ _ ↦ hfi.mono_set Set.Icc_subset_Ici_self
  have hm := measurable_halfLineDeconvPos hf
  have hae := ae_halfLineDeconvPos_eq hdeconv₀
  have hint := (integrableOn_halfLineDeconvPos_Ici hf hf₀ hfi hdeconv₀).2
  have hlt := setIntegral_Ici_halfLineDeconvPos_lt_one hf hf₀ hfi hdeconv₀
  have hres_f : ∀ᵐ x ∂(volume.restrict (Set.Ici 0)),
      f x = halfLineDeconvPos f x + halfLineConv f (halfLineDeconvPos f) x := by
    filter_upwards [hae, ae_halfLineDeconv_add_conv_eq hf hloc] with x hx1 hx2
    rw [hx1, halfLineConv_comm f (halfLineDeconvPos f) x, ae_halfLineConv_congr_left hae x, hx2]
  exact ae_eq_of_resolvent_ae hm (fun y _ ↦ halfLineDeconvPos_nonneg f y) hint hlt hf hf₀ hfi
    (measurable_halfLineResolvent hm) (fun _ _ ↦ halfLineResolvent_nonneg _ _)
    (integrableOn_halfLineResolvent_Ici hm (fun y _ ↦ halfLineDeconvPos_nonneg f y) hint hlt)
    hres_f (ae_halfLineResolvent_eq hm (fun y _ ↦ halfLineDeconvPos_nonneg f y) hint hlt)

end ReciprocalDuality

/-! ### 4. Concrete Positive and Negative Deconvolution Witnesses -/

section DeconvWitnesses

/-- Positive witness: for $f(x) = \frac{1}{2} e^{-x / 2}$, the causal deconvolution satisfies
$\varphi_f(x) = \frac{1}{2} e^{-x} \ge 0$ almost everywhere on $[0, \infty)$. -/
theorem ae_halfLineDeconv_half_exp :
    halfLineDeconv (fun x ↦ (1 / 2 : ℝ) * Real.exp (-(1 / 2) * x)) =ᵐ[volume.restrict (Set.Ici 0)]
      fun x ↦ (1 / 2 : ℝ) * Real.exp (-x) := by
  let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.exp (-(1 / 2) * x)
  let φ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.exp (-x)
  have hf_m : Measurable f := by fun_prop
  have hφ_m : Measurable φ := by fun_prop
  have hfi : ∀ T ≥ 0, IntegrableOn f (Set.Icc 0 T) := fun _ _ ↦
    (by fun_prop : Continuous f).integrableOn_Icc
  have hφi : ∀ T ≥ 0, IntegrableOn φ (Set.Icc 0 T) := fun _ _ ↦
    (by fun_prop : Continuous φ).integrableOn_Icc
  have hres : ∀ᵐ x ∂(volume.restrict (Set.Ici 0)), φ x + halfLineConv f φ x = f x :=
    ae_restrict_of_forall_mem measurableSet_Ici fun x hx ↦
      (isHalfLineVolterraResolvent_iff.mp isHalfLineVolterraResolvent_half_exp x hx).symm
  filter_upwards [ae_eq_sub_halfLineConv_halfLineDeconv hf_m hfi hφ_m hφi hres,
    ae_halfLineDeconv_add_conv_eq hf_m hfi] with x hx1 hx2
  change halfLineDeconv f x = φ x; linarith

/-- Negative witness: for the indicator kernel $f = \mathbf{1}_{[0, 1]}$, its causal Volterra
deconvolution is not almost everywhere nonnegative on $[0, \infty)$ (its integral over $[1, 2]$
must be strictly negative). -/
theorem not_ae_nonneg_halfLineDeconv_indicator_Icc_one :
    ¬ ∀ᵐ x ∂(volume.restrict (Set.Ici 0)),
      0 ≤ halfLineDeconv ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) x := by
  intro hnn
  let f : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  let φ := halfLineDeconv f
  have hf_m : Measurable f := measurable_const.indicator measurableSet_Icc
  have hfi : ∀ T ≥ 0, IntegrableOn f (Set.Icc 0 T) := fun _ _ ↦
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Icc
  have hφ_i : ∀ T ≥ 0, IntegrableOn φ (Set.Icc 0 T) :=
    fun T hT ↦ integrableOn_halfLineDeconv_Icc hf_m hfi hT
  have hprim1 := primitive_halfLineDeconv_add_conv_eq hf_m hfi (show (0 : ℝ) ≤ 1 by norm_num)
  have hprim2 := primitive_halfLineDeconv_add_conv_eq hf_m hfi (show (0 : ℝ) ≤ 2 by norm_num)
  have hF1 : ∫ y in Set.Ioc (0 : ℝ) 1, f y = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (1 : ℝ)) fun y hy ↦ by
          have hy' : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
          exact Set.indicator_of_mem hy' _,
      setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]
    norm_num
  have hF2 : ∫ y in Set.Ioc (0 : ℝ) 2, f y = 1 := by
    have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioc (1 : ℝ) 2 = Set.Ioc 0 2 :=
      Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)
    rw [← hunion,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((hfi 2 (by norm_num)).mono_set ((Set.Ioc_subset_Ioc_right (by norm_num)).trans
          Set.Ioc_subset_Icc_self))
        ((hfi 2 (by norm_num)).mono_set ((Set.Ioc_subset_Ioc_left (by norm_num)).trans
          Set.Ioc_subset_Icc_self)),
      hF1, setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        have hy' : y ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ not_lt_of_ge h.2 hy.1
        exact Set.indicator_of_notMem hy' _,
      add_zero]
  let Φ : ℝ → ℝ := fun x ↦ ∫ y in Set.Ioc 0 x, φ y
  have hΦ_nn : ∀ x ≥ 0, 0 ≤ Φ x := fun x _ ↦ integral_nonneg_of_ae <|
    ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self) hnn
  have hΦ_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → Φ a ≤ Φ b := fun {a b} ha hab ↦ by
    have hdiff : 0 ≤ ∫ y in Set.Ioc a b, φ y := integral_nonneg_of_ae <|
      ae_restrict_of_ae_restrict_of_subset (fun _ hy ↦ ha.trans hy.1.le) hnn
    dsimp only [Φ]
    rw [(Set.Ioc_union_Ioc_eq_Ioc ha hab).symm,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((hφ_i b (ha.trans hab)).mono_set
          ((Set.Ioc_subset_Ioc_right hab).trans Set.Ioc_subset_Icc_self))
        ((hφ_i b (ha.trans hab)).mono_set
          ((Set.Ioc_subset_Ioc_left ha).trans Set.Ioc_subset_Icc_self))]
    linarith
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 2) :=
    intervalIntegral.continuousOn_primitive (hφ_i 2 (by norm_num))
  have hΦ1_pos : 0 < Φ 1 := by
    by_contra hle
    have hΦ1_zero : Φ 1 = 0 := le_antisymm (not_lt.mp hle) (hΦ_nn 1 (by norm_num))
    have hconv0 : ∫ y in Set.Icc (0 : ℝ) 1, f (1 - y) * Φ y = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        simp [le_antisymm ((hΦ_mono hy.1 hy.2).trans_eq hΦ1_zero) (hΦ_nn y hy.1)]
    change Φ 1 + ∫ y in Set.Icc (0 : ℝ) 1, f (1 - y) * Φ y = _ at hprim1
    rw [hΦ1_zero, hconv0, hF1] at hprim1; norm_num at hprim1
  have hconv2_eq : ∫ y in Set.Icc (0 : ℝ) 2, f (2 - y) * Φ y = ∫ y in Set.Icc (1 : ℝ) 2, Φ y := by
    rw [setIntegral_congr_fun measurableSet_Icc (g := (Set.Icc (1 : ℝ) 2).indicator Φ) fun y hy ↦ by
        by_cases h1 : 1 ≤ y
        · have hm1 : 2 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith⟩
          have hm2 : y ∈ Set.Icc (1 : ℝ) 2 := ⟨h1, hy.2⟩
          simp [f, Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
        · have hm1 : 2 - y ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ h1 (by linarith [h.2])
          have hm2 : y ∉ Set.Icc (1 : ℝ) 2 := fun h ↦ h1 h.1
          simp [f, Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2],
      integral_indicator measurableSet_Icc,
      Measure.restrict_restrict_of_subset (Set.Icc_subset_Icc_left (by norm_num))]
  have hconv2_ge : Φ 1 ≤ ∫ y in Set.Icc (1 : ℝ) 2, Φ y := by
    have hconst : ∫ _ in Set.Icc (1 : ℝ) 2, Φ 1 = Φ 1 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]; norm_num
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      ((hΦ_cont.mono (Set.Icc_subset_Icc_left (by norm_num))).integrableOn_Icc) measurableSet_Icc
      fun y hy ↦ hΦ_mono (by norm_num) hy.1
  have hconv1_eq : ∫ y in Set.Icc (0 : ℝ) 1, f (1 - y) * Φ y = ∫ y in Set.Icc (0 : ℝ) 1, Φ y :=
    setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
      have hm1 : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hy.2, sub_le_self 1 hy.1⟩
      simp [f, Set.indicator_of_mem hm1]
  have hconv1_lt : ∫ y in Set.Icc (0 : ℝ) 1, Φ y < Φ 1 := by
    have hΦ0 : Φ 0 = 0 := by simp [Φ]
    rcases Metric.mem_nhdsWithin_iff.mp
      (hΦ_cont 0 ⟨le_rfl, by norm_num⟩ (Iio_mem_nhds (by linarith : Φ 0 < Φ 1 / 2))) with
      ⟨ε, hε, hball⟩
    set δ : ℝ := min (ε / 2) 1
    have hδ : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := min_le_right _ _
    have hΦ_i01 : IntegrableOn Φ (Set.Icc 0 1) :=
      (hΦ_cont.mono (Set.Icc_subset_Icc_right (by norm_num))).integrableOn_Icc
    have hdisj : Disjoint (Set.Icc (0 : ℝ) δ) (Set.Ioc δ 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    rw [(Set.Icc_union_Ioc_eq_Icc hδ.le hδ1).symm,
      setIntegral_union hdisj measurableSet_Ioc
        (hΦ_i01.mono_set (Set.Icc_subset_Icc_right hδ1))
        (hΦ_i01.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hδ.le)))]
    have h1 : ∫ y in Set.Icc 0 δ, Φ y ≤ δ * (Φ 1 / 2) := by
      refine (setIntegral_mono_on (hΦ_i01.mono_set (Set.Icc_subset_Icc_right hδ1))
        (integrableOn_const (C := Φ 1 / 2) (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
        fun y hy ↦ ?_).trans_eq ?_
      · refine (hball ⟨?_, hy.1, hy.2.trans (by linarith)⟩).le
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
        exact lt_of_le_of_lt (hy.2.trans (min_le_left _ _)) (half_lt_self hε)
      · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal hδ.le]
    have h2 : ∫ y in Set.Ioc δ 1, Φ y ≤ (1 - δ) * Φ 1 :=
      (setIntegral_mono_on
        (hΦ_i01.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hδ.le)))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
        fun y hy ↦ hΦ_mono (hδ.le.trans hy.1.le) hy.2).trans_eq <| by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hδ1)]
    nlinarith
  have hΦ2_ge : Φ 1 ≤ Φ 2 := hΦ_mono (by norm_num) (by norm_num)
  change Φ 1 + ∫ y in Set.Icc (0 : ℝ) 1, f (1 - y) * Φ y = _ at hprim1
  change Φ 2 + ∫ y in Set.Icc (0 : ℝ) 2, f (2 - y) * Φ y = _ at hprim2
  rw [hconv1_eq, hF1] at hprim1; rw [hconv2_eq, hF2] at hprim2; linarith

end DeconvWitnesses

end MeasureTheory
