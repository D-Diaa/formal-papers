module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Affine Half-Line Function Spaces and Whole-Line Calculus

This module develops the affine half-line $L^p$ end-state matching space
`CompressibleNavierStokes.MatchesHalfLineLp` for profiles $f : \mathbb{R} \to \mathbb{R}$
approaching asymptotic states $a_-$ as $x \to -\infty$ in $L^p((-\infty, 0])$ and $a_+$ as
$x \to +\infty$ in $L^p([0, \infty))$. In one-dimensional compressible fluid dynamics in Lagrangian
mass coordinates, smooth shock waves, rarefaction profiles, and Cauchy-problem trajectories connect
distinct far-field equilibria $(v_-, u_-)$ and $(v_+, u_+)$, so differences against constant end
states are integrable only on half-lines whereas differences between two matching profiles belong to
whole-line $L^p(\mathbb{R})$.

We establish uniqueness of asymptotic end states for $1 \le p < \infty$, whole-line
$L^p(\mathbb{R})$ gluing and quantitative $L^2(\mathbb{R})$ norm bounds, half-line $L^2$
membership from one-sided exponential tail decay, explicit smooth-interface exponential step
witnesses (`CompressibleNavierStokes.expStepProfile`), positive spatial dilation invariance,
uniform half-line $L^2$ bounds under bounded spatial translations $x \mapsto x - s$ ($|s| \le R$),
composite-wave superposition and compactly supported perturbation closure, compact-support
preservation under iterated derivatives, and whole-line integration by parts with vanishing
boundary terms at $\pm\infty$.

## Main declarations

- `CompressibleNavierStokes.MatchesHalfLineLp`,
  `CompressibleNavierStokes.matchesHalfLineLp_def`,
  `CompressibleNavierStokes.matchesHalfLineLp_iff`,
  `CompressibleNavierStokes.MatchesHalfLineLp.memLp_left`,
  `CompressibleNavierStokes.MatchesHalfLineLp.memLp_right`,
  `CompressibleNavierStokes.matchesHalfLineLp_const`,
  `CompressibleNavierStokes.MatchesHalfLineLp.eq_of_matchesHalfLineLp`
- `CompressibleNavierStokes.memLp_volume_of_memLp_Iic_Ici`,
  `CompressibleNavierStokes.memLp_sub_of_matchesHalfLineLp`,
  `CompressibleNavierStokes.eLpNorm_two_sub_le_of_halfLine_bounds`,
  `CompressibleNavierStokes.integral_sq_le_of_eLpNorm_two_le`,
  `CompressibleNavierStokes.matchesHalfLineLp_two_of_exp_decay`
- `CompressibleNavierStokes.expStepProfile`,
  `CompressibleNavierStokes.expStepProfile_def`,
  `CompressibleNavierStokes.expStepProfile_apply`,
  `CompressibleNavierStokes.continuous_expStepProfile`,
  `CompressibleNavierStokes.matchesHalfLineLp_two_expStepProfile`,
  `CompressibleNavierStokes.expStepProfile_zero_ne_one_of_ne`,
  `CompressibleNavierStokes.not_matchesHalfLineLp_const_of_ne`
- `CompressibleNavierStokes.eLpNorm_comp_mul_left_restrict_eq`,
  `CompressibleNavierStokes.memLp_comp_mul_left_restrict`,
  `CompressibleNavierStokes.matchesHalfLineLp_comp_mul`,
  `CompressibleNavierStokes.exists_eLpNorm_two_comp_sub_halfLine_le`
- `CompressibleNavierStokes.hasCompactSupport_iteratedDeriv`,
  `CompressibleNavierStokes.matchesHalfLineLp_superposition`,
  `CompressibleNavierStokes.matchesHalfLineLp_of_hasCompactSupport_sub`,
  `CompressibleNavierStokes.integral_mul_deriv_eq_neg_integral_deriv_mul`
-/

@[expose] public section

namespace CompressibleNavierStokes

open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal

section HalfLineGluingAndWitnesses

/-- Affine half-line $L^p$ end-state matching predicate: $f : \mathbb{R} \to \mathbb{R}$ matches
the left asymptotic state $a_-$ in $L^p((-\infty, 0])$ and the right asymptotic state $a_+$ in
$L^p([0, \infty))$. -/
def MatchesHalfLineLp (p : ℝ≥0∞) (a_minus a_plus : ℝ) (f : ℝ → ℝ) : Prop :=
  MemLp (fun x ↦ f x - a_minus) p (volume.restrict (Set.Iic 0)) ∧
    MemLp (fun x ↦ f x - a_plus) p (volume.restrict (Set.Ici 0))

/-- Explicit equation unfolding `MatchesHalfLineLp`. -/
theorem matchesHalfLineLp_def (p : ℝ≥0∞) (a_minus a_plus : ℝ) (f : ℝ → ℝ) :
    MatchesHalfLineLp p a_minus a_plus f =
      (MemLp (fun x ↦ f x - a_minus) p (volume.restrict (Set.Iic 0)) ∧
        MemLp (fun x ↦ f x - a_plus) p (volume.restrict (Set.Ici 0))) :=
  rfl

/-- Logical equivalence unfolding `MatchesHalfLineLp` into left and right half-line `MemLp`
conditions. -/
@[simp, grind =]
theorem matchesHalfLineLp_iff (p : ℝ≥0∞) (a_minus a_plus : ℝ) (f : ℝ → ℝ) :
    MatchesHalfLineLp p a_minus a_plus f ↔
      MemLp (fun x ↦ f x - a_minus) p (volume.restrict (Set.Iic 0)) ∧
        MemLp (fun x ↦ f x - a_plus) p (volume.restrict (Set.Ici 0)) :=
  Iff.rfl

/-- Left half-line $L^p((-\infty, 0])$ integrability projection of `MatchesHalfLineLp`. -/
theorem MatchesHalfLineLp.memLp_left {p : ℝ≥0∞} {a_minus a_plus : ℝ} {f : ℝ → ℝ}
    (hf : MatchesHalfLineLp p a_minus a_plus f) :
    MemLp (fun x ↦ f x - a_minus) p (volume.restrict (Set.Iic 0)) :=
  hf.1

/-- Right half-line $L^p([0, \infty))$ integrability projection of `MatchesHalfLineLp`. -/
theorem MatchesHalfLineLp.memLp_right {p : ℝ≥0∞} {a_minus a_plus : ℝ} {f : ℝ → ℝ}
    (hf : MatchesHalfLineLp p a_minus a_plus f) :
    MemLp (fun x ↦ f x - a_plus) p (volume.restrict (Set.Ici 0)) :=
  hf.2

/-- Every constant function $x \mapsto a$ matches $(a, a)$ in half-line $L^p$ for every exponent
$p \in [0, \infty]$. -/
theorem matchesHalfLineLp_const (p : ℝ≥0∞) (a : ℝ) :
    MatchesHalfLineLp p a a (fun _ ↦ a) := by
  simp [MatchesHalfLineLp]

/-- Uniqueness of asymptotic end states in `MatchesHalfLineLp` for $1 \le p < \infty$: because
$(-\infty, 0]$ and $[0, \infty)$ have infinite Lebesgue measure, any profile $f$ can match at most
one pair $(a_-, a_+)$ in half-line $L^p$. -/
theorem MatchesHalfLineLp.eq_of_matchesHalfLineLp {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {a_minus a_plus b_minus b_plus : ℝ} {f : ℝ → ℝ}
    (ha : MatchesHalfLineLp p a_minus a_plus f) (hb : MatchesHalfLineLp p b_minus b_plus f) :
    a_minus = b_minus ∧ a_plus = b_plus := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hdiff (a b : ℝ) :
      (fun _ : ℝ ↦ b - a) = (fun x ↦ f x - a) - (fun x ↦ f x - b) := by
    ext x; simp only [Pi.sub_apply]; ring
  constructor
  · have hmem : MemLp (fun _ : ℝ ↦ b_minus - a_minus) p (volume.restrict (Set.Iic 0)) := by
      rw [hdiff a_minus b_minus]
      exact ha.memLp_left.sub hb.memLp_left
    rw [memLp_const_iff hp0 hptop, Measure.restrict_apply_univ, Real.volume_Iic] at hmem
    rcases hmem with hzero | hfin
    · linarith
    · exact (lt_irrefl _ hfin).elim
  · have hmem : MemLp (fun _ : ℝ ↦ b_plus - a_plus) p (volume.restrict (Set.Ici 0)) := by
      rw [hdiff a_plus b_plus]
      exact ha.memLp_right.sub hb.memLp_right
    rw [memLp_const_iff hp0 hptop, Measure.restrict_apply_univ, Real.volume_Ici] at hmem
    rcases hmem with hzero | hfin
    · linarith
    · exact (lt_irrefl _ hfin).elim

/-- Whole-line $L^p(\mathbb{R})$ membership from $L^p$ membership on both $(-\infty, 0]$ and
$[0, \infty)$. -/
theorem memLp_volume_of_memLp_Iic_Ici {g : ℝ → ℝ} {p : ℝ≥0∞}
    (hl : MemLp g p (volume.restrict (Set.Iic 0)))
    (hr : MemLp g p (volume.restrict (Set.Ici 0))) :
    MemLp g p volume := by
  rw [← Set.indicator_self_add_compl (Set.Iic (0 : ℝ)) g, Set.compl_Iic]
  exact ((memLp_indicator_iff_restrict measurableSet_Iic.nullMeasurableSet).mpr hl).add
    ((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr
      (hr.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)))

/-- If $f$ and $g$ both match the same asymptotic end states $(a_-, a_+)$ in half-line $L^p$, then
their difference $f - g$ belongs to whole-line $L^p(\mathbb{R})$. -/
theorem memLp_sub_of_matchesHalfLineLp {f g : ℝ → ℝ} {a_minus a_plus : ℝ} {p : ℝ≥0∞}
    (hf : MatchesHalfLineLp p a_minus a_plus f) (hg : MatchesHalfLineLp p a_minus a_plus g) :
    MemLp (fun x ↦ f x - g x) p volume := by
  have heq (a : ℝ) : (fun x ↦ f x - g x) = (fun x ↦ f x - a) - (fun x ↦ g x - a) := by
    ext x; simp only [Pi.sub_apply]; ring
  exact memLp_volume_of_memLp_Iic_Ici
    (by rw [heq a_minus]; exact hf.memLp_left.sub hg.memLp_left)
    (by rw [heq a_plus]; exact hf.memLp_right.sub hg.memLp_right)

/-- Quantitative whole-line $L^2(\mathbb{R})$ norm bound on $f - g$ from half-line $L^2$ bounds
against shared asymptotic end states $a_l$ on $(-\infty, 0]$ and $a_r$ on $[0, \infty)$. -/
theorem eLpNorm_two_sub_le_of_halfLine_bounds {f g : ℝ → ℝ} {a_l a_r B₁ B₂ : ℝ}
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hf_sum : eLpNorm (fun x ↦ f x - a_l) 2 (volume.restrict (Set.Iic 0)) +
      eLpNorm (fun x ↦ f x - a_r) 2 (volume.restrict (Set.Ici 0)) ≤ ENNReal.ofReal B₁)
    (hgln : eLpNorm (fun x ↦ g x - a_l) 2 (volume.restrict (Set.Iic 0)) ≤ ENNReal.ofReal B₂)
    (hgrn : eLpNorm (fun x ↦ g x - a_r) 2 (volume.restrict (Set.Ici 0)) ≤ ENNReal.ofReal B₂) :
    eLpNorm (fun x ↦ f x - g x) 2 volume ≤ ENNReal.ofReal (B₁ + 2 * B₂) := by
  let d : ℝ → ℝ := fun x ↦ f x - g x
  have hglue : eLpNorm d 2 volume ≤
      eLpNorm d 2 (volume.restrict (Set.Iic 0)) + eLpNorm d 2 (volume.restrict (Set.Ici 0)) := by
    calc eLpNorm d 2 volume
      _ = eLpNorm ((Set.Iic (0 : ℝ)).indicator d + (Set.Ioi (0 : ℝ)).indicator d) 2 volume := by
          rw [← Set.compl_Iic, Set.indicator_self_add_compl]
      _ ≤ eLpNorm ((Set.Iic (0 : ℝ)).indicator d) 2 volume +
            eLpNorm ((Set.Ioi (0 : ℝ)).indicator d) 2 volume := eLpNorm_add_le one_le_two
      _ = eLpNorm d 2 (volume.restrict (Set.Iic 0)) +
            eLpNorm d 2 (volume.restrict (Set.Ioi 0)) :=
          congr_arg₂ (· + ·)
            (eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Iic.nullMeasurableSet)
            (eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioi.nullMeasurableSet)
      _ ≤ eLpNorm d 2 (volume.restrict (Set.Iic 0)) +
            eLpNorm d 2 (volume.restrict (Set.Ici 0)) :=
          add_le_add le_rfl
            (eLpNorm_mono_measure d (Measure.restrict_mono Ioi_subset_Ici_self le_rfl))
  have hsub (a : ℝ) (s : Set ℝ) : eLpNorm d 2 (volume.restrict s) ≤
      eLpNorm (fun x ↦ f x - a) 2 (volume.restrict s) +
      eLpNorm (fun x ↦ g x - a) 2 (volume.restrict s) := by
    have heq : d = (fun x ↦ f x - a) - (fun x ↦ g x - a) := by
      ext x; simp only [d, Pi.sub_apply]; ring
    rw [heq]; exact eLpNorm_sub_le one_le_two
  refine le_trans hglue (le_trans (add_le_add (hsub a_l (Set.Iic 0)) (hsub a_r (Set.Ici 0))) ?_)
  rw [add_add_add_comm, two_mul, ENNReal.ofReal_add hB₁ (add_nonneg hB₂ hB₂),
    ENNReal.ofReal_add hB₂ hB₂]
  exact add_le_add hf_sum (add_le_add hgln hgrn)

/-- Quantitative bound $\int_{\mathbb{R}} g(x)^2 \, dx \le B^2$ from $g \in L^2(\mathbb{R})$ and
$\|g\|_{L^2(\mathbb{R})} \le B$ ($B \ge 0$). -/
theorem integral_sq_le_of_eLpNorm_two_le {g : ℝ → ℝ} {B : ℝ} (hg : MemLp g 2 volume)
    (hB : 0 ≤ B) (hgn : eLpNorm g 2 volume ≤ ENNReal.ofReal B) :
    (∫ x : ℝ, g x ^ 2) ≤ B ^ 2 := by
  have htoReal : (eLpNorm g 2 volume).toReal ≤ B := ENNReal.toReal_le_of_le_ofReal hB hgn
  have hn := hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat] at hn
  have hnn : 0 ≤ ∫ a : ℝ, ‖g a‖ ^ (2 : ℝ) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [hn, ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _)] at htoReal
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) htoReal 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn] at hpow
  norm_num at hpow
  exact hpow

/-- Half-line $L^2$ end-state matching from one-sided exponential tail bounds: if $f$ is
a.e.-strongly measurable with $|f(x) - a_-| \le C_- e^{\kappa_- x}$ for $x \le 0$ and
$|f(x) - a_+| \le C_+ e^{-\kappa_+ x}$ for $x \ge 0$ ($\kappa_-, \kappa_+ > 0$), then
$f \in \mathrm{MatchesHalfLineLp}\;2\;a_-\;a_+$. -/
theorem matchesHalfLineLp_two_of_exp_decay {a_minus a_plus C_minus C_plus κ_minus κ_plus : ℝ}
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) (hκ_minus : 0 < κ_minus)
    (hκ_plus : 0 < κ_plus)
    (hleft : ∀ x ≤ 0, |f x - a_minus| ≤ C_minus * Real.exp (κ_minus * x))
    (hright : ∀ x ≥ 0, |f x - a_plus| ≤ C_plus * Real.exp (-κ_plus * x)) :
    MatchesHalfLineLp 2 a_minus a_plus f := by
  have hexp_l : MemLp (fun x : ℝ ↦ C_minus * Real.exp (κ_minus * x)) 2
      (volume.restrict (Set.Iic 0)) := by
    have hc : Continuous (fun x : ℝ ↦ Real.exp (κ_minus * x)) := by fun_prop
    refine ((memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr ?_).const_mul C_minus
    have hsq : (fun x : ℝ ↦ Real.exp (κ_minus * x) ^ 2) =
        fun x : ℝ ↦ Real.exp ((2 * κ_minus) * x) := by
      ext x; rw [sq, ← Real.exp_add]; ring_nf
    rw [hsq]; exact integrableOn_exp_mul_Iic (by positivity) 0
  have hexp_r : MemLp (fun x : ℝ ↦ C_plus * Real.exp (-κ_plus * x)) 2
      (volume.restrict (Set.Ici 0)) := by
    have hc : Continuous (fun x : ℝ ↦ Real.exp (-κ_plus * x)) := by fun_prop
    refine ((memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr ?_).const_mul C_plus
    have hsq : (fun x : ℝ ↦ Real.exp (-κ_plus * x) ^ 2) =
        fun x : ℝ ↦ Real.exp ((-2 * κ_plus) * x) := by
      ext x; rw [sq, ← Real.exp_add]; ring_nf
    rw [hsq]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_exp_mul_Ioi (by linarith : -2 * κ_plus < 0) 0)
  constructor
  · refine hexp_l.of_le (hf.sub aestronglyMeasurable_const).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (hleft x hx).trans (le_abs_self _)
  · refine hexp_r.of_le (hf.sub aestronglyMeasurable_const).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (hright x hx).trans (le_abs_self _)

/-- Explicit continuous exponential step profile connecting $a_-$ as $x \to -\infty$ to $a_+$ as
$x \to +\infty$ with exponential decay rate $e^{-|x|}$ on each half-line. -/
noncomputable def expStepProfile (a_minus a_plus : ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then a_minus + ((a_plus - a_minus) / 2) * Real.exp x
  else a_plus - ((a_plus - a_minus) / 2) * Real.exp (-x)

/-- Explicit function-level definition of `expStepProfile`. -/
theorem expStepProfile_def (a_minus a_plus : ℝ) :
    expStepProfile a_minus a_plus = fun x ↦
      if x ≤ 0 then a_minus + ((a_plus - a_minus) / 2) * Real.exp x
      else a_plus - ((a_plus - a_minus) / 2) * Real.exp (-x) :=
  rfl

/-- Pointwise evaluation of `expStepProfile`. -/
@[simp, grind =]
theorem expStepProfile_apply (a_minus a_plus x : ℝ) :
    expStepProfile a_minus a_plus x =
      if x ≤ 0 then a_minus + ((a_plus - a_minus) / 2) * Real.exp x
      else a_plus - ((a_plus - a_minus) / 2) * Real.exp (-x) :=
  rfl

/-- Continuity of `expStepProfile a_minus a_plus` across the interface $x = 0$. -/
theorem continuous_expStepProfile (a_minus a_plus : ℝ) :
    Continuous (expStepProfile a_minus a_plus) := by
  rw [expStepProfile_def]
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun x hx ↦ ?_
  rw [hx, neg_zero, Real.exp_zero]
  ring

/-- For every pair of real end states $(a_-, a_+)$, `expStepProfile a_minus a_plus` belongs to
`MatchesHalfLineLp 2 a_minus a_plus`. -/
theorem matchesHalfLineLp_two_expStepProfile (a_minus a_plus : ℝ) :
    MatchesHalfLineLp 2 a_minus a_plus (expStepProfile a_minus a_plus) := by
  refine matchesHalfLineLp_two_of_exp_decay
    (continuous_expStepProfile a_minus a_plus).aestronglyMeasurable zero_lt_one zero_lt_one
    (C_minus := |(a_plus - a_minus) / 2|) (C_plus := |(a_plus - a_minus) / 2|)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · simp only [expStepProfile_apply, hx, ite_true, add_sub_cancel_left, one_mul, abs_mul,
      abs_of_pos (Real.exp_pos x), le_rfl]
  · by_cases hx0 : x ≤ 0
    · obtain rfl : x = 0 := le_antisymm hx0 hx
      simp only [expStepProfile_apply, le_refl, ite_true, neg_one_mul, neg_zero, Real.exp_zero,
        mul_one]
      rw [show a_minus + (a_plus - a_minus) / 2 - a_plus = -((a_plus - a_minus) / 2) by ring,
        abs_neg]
    · simp only [expStepProfile_apply, hx0, ite_false, neg_one_mul]
      rw [show a_plus - (a_plus - a_minus) / 2 * Real.exp (-x) - a_plus =
        -((a_plus - a_minus) / 2 * Real.exp (-x)) by ring, abs_neg, abs_mul,
        abs_of_pos (Real.exp_pos (-x))]

/-- Non-constancy witness for `expStepProfile`: whenever $a_- \ne a_+$, the step profile takes
distinct values at $x = 0$ and $x = 1$. -/
theorem expStepProfile_zero_ne_one_of_ne {a_minus a_plus : ℝ} (hne : a_minus ≠ a_plus) :
    expStepProfile a_minus a_plus 0 ≠ expStepProfile a_minus a_plus 1 := by
  intro heq
  have h0 : expStepProfile a_minus a_plus 0 = (a_minus + a_plus) / 2 := by
    simp only [expStepProfile_apply, le_refl, ite_true, Real.exp_zero]; ring
  have h1 : expStepProfile a_minus a_plus 1 =
      a_plus - ((a_plus - a_minus) / 2) * Real.exp (-1) := by
    simp only [expStepProfile_apply, show ¬((1 : ℝ) ≤ 0) by norm_num, ite_false]
  rw [h0, h1] at heq
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hprod : (a_plus - a_minus) * (1 - Real.exp (-1)) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hsub | hexp_eq
  · exact hne (by linarith)
  · linarith

/-- Non-tautology witness for `MatchesHalfLineLp`: for $1 \le p < \infty$ and $a_- \ne a_+$, the
constant function $x \mapsto a_-$ does not belong to `MatchesHalfLineLp p a_minus a_plus`. -/
theorem not_matchesHalfLineLp_const_of_ne {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {a_minus a_plus : ℝ} (hne : a_minus ≠ a_plus) :
    ¬ MatchesHalfLineLp p a_minus a_plus (fun _ ↦ a_minus) := fun h ↦
  hne ((matchesHalfLineLp_const p a_minus).eq_of_matchesHalfLineLp hp1 hptop h).2

end HalfLineGluingAndWitnesses

section DilationTranslationAndCalculus

/-- Jacobian identity for the $L^p$ seminorm on a dilation-invariant measurable subset
$s \subseteq \mathbb{R}$ under spatial rescaling $y \mapsto \mu y$ ($\mu > 0$). -/
theorem eLpNorm_comp_mul_left_restrict_eq {μ : ℝ} (hμ : 0 < μ) {s : Set ℝ} (hs : MeasurableSet s)
    (hpre : ∀ y : ℝ, μ * y ∈ s ↔ y ∈ s) (g : ℝ → ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun y ↦ g (μ * y)) p (volume.restrict s) =
      ENNReal.ofReal μ⁻¹ ^ (1 / p).toReal * eLpNorm g p (volume.restrict s) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
    ← eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]
  have hind : s.indicator (fun y ↦ g (μ * y)) =
      (s.indicator g) ∘ (Homeomorph.mulLeft₀ μ hμ.ne') := by
    ext y; simp only [Function.comp_apply, Homeomorph.coe_mulLeft₀]
    by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((hpre y).mpr hy)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt (hpre y).mp hy)]
  rw [hind, ← (Homeomorph.mulLeft₀ μ hμ.ne').measurableEmbedding.eLpNorm_map_measure,
    Homeomorph.coe_mulLeft₀, Real.map_volume_mul_left hμ.ne', abs_of_pos (inv_pos.mpr hμ),
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (inv_pos.mpr hμ)).ne', smul_eq_mul]

/-- Spatial rescaling $y \mapsto \mu y$ ($\mu > 0$) preserves $L^p(s)$ integrability on any
dilation-invariant measurable subset $s \subseteq \mathbb{R}$. -/
theorem memLp_comp_mul_left_restrict {μ : ℝ} (hμ : 0 < μ) {s : Set ℝ} (hs : MeasurableSet s)
    (hpre : ∀ y : ℝ, μ * y ∈ s ↔ y ∈ s) {g : ℝ → ℝ} {p : ℝ≥0∞}
    (hg : MemLp g p (volume.restrict s)) :
    MemLp (fun y ↦ g (μ * y)) p (volume.restrict s) := by
  rw [memLp_iff, eLpNorm_comp_mul_left_restrict_eq hμ hs hpre g p]
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top) hg

/-- Positive spatial dilation $y \mapsto \mu y$ ($\mu > 0$) preserves `MatchesHalfLineLp`. -/
theorem matchesHalfLineLp_comp_mul {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} {a_minus a_plus : ℝ}
    {f : ℝ → ℝ} (hf : MatchesHalfLineLp p a_minus a_plus f) :
    MatchesHalfLineLp p a_minus a_plus (fun y ↦ f (μ * y)) :=
  ⟨memLp_comp_mul_left_restrict hμ measurableSet_Iic
      (fun y ↦ by simpa only [mem_Iic, mul_zero] using mul_le_mul_iff_right₀ hμ (b := y) (c := 0))
      hf.memLp_left,
    memLp_comp_mul_left_restrict hμ measurableSet_Ici
      (fun _ ↦ mul_nonneg_iff_of_pos_left hμ) hf.memLp_right⟩

private lemma eLpNorm_comp_sub_restrict_eq {g : ℝ → ℝ} (hg : Continuous g) (s : ℝ)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hpre : ∀ x : ℝ, x ∈ A ↔ x - s ∈ B) :
    eLpNorm (fun x ↦ g (x - s)) 2 (volume.restrict A) = eLpNorm g 2 (volume.restrict B) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hA.nullMeasurableSet,
    ← eLpNorm_indicator_eq_eLpNorm_restrict hB.nullMeasurableSet]
  have hind : A.indicator (fun x ↦ g (x - s)) = (B.indicator g) ∘ (· - s) := by
    ext x; simp only [Function.comp_apply]
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hpre x).mp hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hpre x).mpr hx)]
  rw [hind, eLpNorm_comp_measurePreserving (hg.aestronglyMeasurable.indicator hB)
    (measurePreserving_sub_right volume s)]

private lemma eLpNorm_indicator_sub_Icc_le {g : ℝ → ℝ} (hg : Continuous g) {K a b : ℝ}
    (hK : 0 ≤ K) (hab : a ≤ b) (hbdd : ∀ y : ℝ, |g y| ≤ K) {A : Set ℝ}
    (hA : MeasurableSet A) (hsub : A ⊆ Set.Icc a b) :
    eLpNorm (A.indicator g) 2 volume ≤ ENNReal.ofReal (K * (b - a) ^ (1 / 2 : ℝ)) := by
  have hpt : ∀ y : ℝ, ‖A.indicator g y‖ ≤ ‖(Set.Icc a b).indicator (fun _ ↦ K) y‖ := fun y ↦ by
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hsub hy), Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hK]
      exact hbdd y
    · rw [Set.indicator_of_notMem hy, norm_zero]
      exact norm_nonneg _
  refine (eLpNorm_mono (hg.aestronglyMeasurable.indicator hA) hpt).trans ?_
  refine (eLpNorm_indicator_const_le K 2 measurableSet_Icc.nullMeasurableSet).trans (le_of_eq ?_)
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hK, Real.volume_Icc, ENNReal.toReal_ofNat,
    ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hab) (by positivity),
    ← ENNReal.ofReal_mul hK]

/-- Uniform half-line $L^2$ end-state invariance and norm bound under bounded spatial shifts
$x \mapsto x - s$ ($|s| \le R$, $R \ge 0$) for any continuous bounded profile
$f \in \mathrm{MatchesHalfLineLp}\;2\;a_-\;a_+$. -/
theorem exists_eLpNorm_two_comp_sub_halfLine_le {a_minus a_plus B R : ℝ} {f : ℝ → ℝ}
    (hf : MatchesHalfLineLp 2 a_minus a_plus f) (hcont : Continuous f)
    (hbdd : ∀ x : ℝ, |f x| ≤ B) (hR : 0 ≤ R) :
    ∃ M > 0, ∀ s : ℝ, |s| ≤ R →
      MatchesHalfLineLp 2 a_minus a_plus (fun x ↦ f (x - s)) ∧
      eLpNorm (fun x ↦ f (x - s) - a_minus) 2 (volume.restrict (Set.Iic 0)) ≤
        ENNReal.ofReal M ∧
      eLpNorm (fun x ↦ f (x - s) - a_plus) 2 (volume.restrict (Set.Ici 0)) ≤
        ENNReal.ofReal M := by
  have hB : 0 ≤ B := le_trans (abs_nonneg (f 0)) (hbdd 0)
  let gl : ℝ → ℝ := fun y ↦ f y - a_minus
  let gr : ℝ → ℝ := fun y ↦ f y - a_plus
  have hgl_cont : Continuous gl := hcont.sub continuous_const
  have hgr_cont : Continuous gr := hcont.sub continuous_const
  let Ml := (eLpNorm gl 2 (volume.restrict (Set.Iic 0))).toReal
  let Mr := (eLpNorm gr 2 (volume.restrict (Set.Ici 0))).toReal
  have hMl0 : 0 ≤ Ml := ENNReal.toReal_nonneg
  have hMr0 : 0 ≤ Mr := ENNReal.toReal_nonneg
  let Kl := B + |a_minus|
  let Kr := B + |a_plus|
  have hKl : 0 ≤ Kl := add_nonneg hB (abs_nonneg _)
  have hKr : 0 ≤ Kr := add_nonneg hB (abs_nonneg _)
  have hRrpow : 0 ≤ R ^ (1 / 2 : ℝ) := Real.rpow_nonneg hR _
  let M := Ml + Mr + (Kl + Kr) * R ^ (1 / 2 : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos, fun s hs ↦ ?_⟩
  have hs_le : -s ≤ R := le_trans (neg_le_abs s) hs
  have hs_ge : -R ≤ -s := neg_le_neg (le_trans (le_abs_self s) hs)
  have hl_bound : eLpNorm (fun x ↦ f (x - s) - a_minus) 2 (volume.restrict (Set.Iic 0)) ≤
      ENNReal.ofReal M := by
    rw [eLpNorm_comp_sub_restrict_eq hgl_cont s measurableSet_Iic (B := Set.Iic (-s))
      measurableSet_Iic (fun x ↦ ⟨fun h ↦ by simp only [mem_Iic] at h ⊢; linarith,
        fun h ↦ by simp only [mem_Iic] at h ⊢; linarith⟩)]
    have hMl_eq : eLpNorm gl 2 (volume.restrict (Set.Iic 0)) = ENNReal.ofReal Ml :=
      (ENNReal.ofReal_toReal hf.memLp_left.eLpNorm_ne_top).symm
    rcases le_or_gt (-s) 0 with hns | hns
    · refine (eLpNorm_mono_measure gl
        (Measure.restrict_mono (Iic_subset_Iic.mpr hns) le_rfl)).trans ?_
      rw [hMl_eq]
      exact ENNReal.ofReal_le_ofReal
        (by dsimp [M]; linarith [mul_nonneg (add_nonneg hKl hKr) hRrpow])
    · rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Iic.nullMeasurableSet]
      have hsplit : (Set.Iic (-s)).indicator gl =
          (Set.Iic (0 : ℝ)).indicator gl + (Set.Ioc 0 (-s)).indicator gl := by
        ext y
        rw [← Set.Iic_union_Ioc_eq_Iic hns.le,
          Set.indicator_union_of_disjoint (Set.Iic_disjoint_Ioc le_rfl)]; rfl
      rw [hsplit]
      refine (eLpNorm_add_le one_le_two).trans ?_
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Iic.nullMeasurableSet, hMl_eq]
      have hrem := eLpNorm_indicator_sub_Icc_le hgl_cont hKl hR
        (fun y ↦ le_trans (abs_sub _ _) (add_le_add (hbdd y) le_rfl)) measurableSet_Ioc
        (fun y hy ↦ ⟨hy.1.le, le_trans hy.2 hs_le⟩)
      rw [sub_zero] at hrem
      refine (add_le_add le_rfl hrem).trans ?_
      rw [← ENNReal.ofReal_add hMl0 (mul_nonneg hKl hRrpow)]
      exact ENNReal.ofReal_le_ofReal (by dsimp [M]; linarith [mul_nonneg hKr hRrpow])
  have hr_bound : eLpNorm (fun x ↦ f (x - s) - a_plus) 2 (volume.restrict (Set.Ici 0)) ≤
      ENNReal.ofReal M := by
    rw [eLpNorm_comp_sub_restrict_eq hgr_cont s measurableSet_Ici (B := Set.Ici (-s))
      measurableSet_Ici (fun x ↦ ⟨fun h ↦ by simp only [mem_Ici] at h ⊢; linarith,
        fun h ↦ by simp only [mem_Ici] at h ⊢; linarith⟩)]
    have hMr_eq : eLpNorm gr 2 (volume.restrict (Set.Ici 0)) = ENNReal.ofReal Mr :=
      (ENNReal.ofReal_toReal hf.memLp_right.eLpNorm_ne_top).symm
    rcases le_or_gt 0 (-s) with hns | hns
    · refine (eLpNorm_mono_measure gr
        (Measure.restrict_mono (Ici_subset_Ici.mpr hns) le_rfl)).trans ?_
      rw [hMr_eq]
      exact ENNReal.ofReal_le_ofReal
        (by dsimp [M]; linarith [mul_nonneg (add_nonneg hKl hKr) hRrpow])
    · rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ici.nullMeasurableSet]
      have hsplit : (Set.Ici (-s)).indicator gr =
          (Set.Ico (-s) 0).indicator gr + (Set.Ici (0 : ℝ)).indicator gr := by
        ext y
        rw [← Set.Ico_union_Ici_eq_Ici hns.le,
          Set.indicator_union_of_disjoint (Set.disjoint_left.mpr
            fun _ (h1 : _ ∈ Set.Ico (-s) 0) (h2 : _ ∈ Set.Ici 0) ↦ not_le_of_gt h1.2 h2)]; rfl
      rw [hsplit]
      refine (eLpNorm_add_le one_le_two).trans ?_
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ici.nullMeasurableSet, hMr_eq]
      have hrem := eLpNorm_indicator_sub_Icc_le hgr_cont hKr (neg_nonpos.mpr hR)
        (fun y ↦ le_trans (abs_sub _ _) (add_le_add (hbdd y) le_rfl)) measurableSet_Ico
        (fun y hy ↦ ⟨le_trans hs_ge hy.1, hy.2.le⟩)
      rw [zero_sub, neg_neg] at hrem
      refine (add_le_add hrem le_rfl).trans ?_
      rw [← ENNReal.ofReal_add (mul_nonneg hKr hRrpow) hMr0]
      exact ENNReal.ofReal_le_ofReal (by dsimp [M]; linarith [mul_nonneg hKl hRrpow])
  exact ⟨⟨lt_of_le_of_lt hl_bound ENNReal.ofReal_lt_top,
      lt_of_le_of_lt hr_bound ENNReal.ofReal_lt_top⟩,
    hl_bound, hr_bound⟩

/-- Iterated derivatives of any order $k \in \mathbb{N}$ preserve compact support on
$\mathbb{R}$. -/
theorem hasCompactSupport_iteratedDeriv {g : ℝ → ℝ} (hcs : HasCompactSupport g) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k g) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hcs
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- Composite-wave superposition in `MatchesHalfLineLp`: if $f_1$ connects $a_-$ to $a_m$ and $f_2$
connects $a_m$ to $a_+$, then $f_1 + f_2 - a_m$ connects $a_-$ to $a_+$. -/
theorem matchesHalfLineLp_superposition {p : ℝ≥0∞} {a_minus a_m a_plus : ℝ} {f₁ f₂ : ℝ → ℝ}
    (h₁ : MatchesHalfLineLp p a_minus a_m f₁) (h₂ : MatchesHalfLineLp p a_m a_plus f₂) :
    MatchesHalfLineLp p a_minus a_plus (fun x ↦ f₁ x + f₂ x - a_m) := by
  have hl : (fun x ↦ f₁ x + f₂ x - a_m - a_minus) =
      (fun x ↦ f₁ x - a_minus) + (fun x ↦ f₂ x - a_m) := by
    ext x; simp only [Pi.add_apply]; ring
  have hr : (fun x ↦ f₁ x + f₂ x - a_m - a_plus) =
      (fun x ↦ f₁ x - a_m) + (fun x ↦ f₂ x - a_plus) := by
    ext x; simp only [Pi.add_apply]; ring
  exact ⟨by rw [hl]; exact h₁.memLp_left.add h₂.memLp_left,
    by rw [hr]; exact h₁.memLp_right.add h₂.memLp_right⟩

/-- Compactly supported continuous perturbation closure for `MatchesHalfLineLp`: if
$f_{\mathrm{ref}}$ matches $(a_-, a_+)$ in half-line $L^p$ and $f - f_{\mathrm{ref}}$ is continuous
and compactly supported, then $f$ also matches $(a_-, a_+)$ in half-line $L^p$ for every
$p \in [0, \infty]$. -/
theorem matchesHalfLineLp_of_hasCompactSupport_sub {p : ℝ≥0∞} {a_minus a_plus : ℝ}
    {f f_ref : ℝ → ℝ} (href : MatchesHalfLineLp p a_minus a_plus f_ref)
    (hcont : Continuous (fun x ↦ f x - f_ref x))
    (hcs : HasCompactSupport (fun x ↦ f x - f_ref x)) :
    MatchesHalfLineLp p a_minus a_plus f := by
  have hd_lp : MemLp (fun x ↦ f x - f_ref x) p volume :=
    hcont.memLp_of_hasCompactSupport hcs
  have hsplit (a : ℝ) :
      (fun x ↦ f x - a) = (fun x ↦ f x - f_ref x) + (fun x ↦ f_ref x - a) := by
    ext x; simp only [Pi.add_apply]; ring
  exact ⟨by rw [hsplit a_minus]; exact (hd_lp.restrict (Set.Iic 0)).add href.memLp_left,
    by rw [hsplit a_plus]; exact (hd_lp.restrict (Set.Ici 0)).add href.memLp_right⟩

/-- Whole-line integration by parts without boundary terms: for differentiable functions
$w, F : \mathbb{R} \to \mathbb{R}$ with $w F$, $w' F$, and $w F'$ integrable on $\mathbb{R}$, the
boundary contributions at $\pm\infty$ vanish and
$\int_{\mathbb{R}} w(x) F'(x)\,dx = -\int_{\mathbb{R}} w'(x) F(x)\,dx$. -/
theorem integral_mul_deriv_eq_neg_integral_deriv_mul {w F : ℝ → ℝ}
    (hw : Differentiable ℝ w) (hF : Differentiable ℝ F)
    (hwF : Integrable (fun x ↦ w x * F x) volume)
    (hdwF : Integrable (fun x ↦ deriv w x * F x) volume)
    (hwdF : Integrable (fun x ↦ w x * deriv F x) volume) :
    (∫ x : ℝ, w x * deriv F x) = -∫ x : ℝ, deriv w x * F x := by
  have hprod : ∀ x : ℝ, HasDerivAt (fun y ↦ w y * F y) (deriv w x * F x + w x * deriv F x) x :=
    fun x ↦ (hw x).hasDerivAt.mul (hF x).hasDerivAt
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hprod (hdwF.add hwdF) hwF
  rw [integral_add hdwF hwdF] at hzero
  linarith

end DilationTranslationAndCalculus

end CompressibleNavierStokes
