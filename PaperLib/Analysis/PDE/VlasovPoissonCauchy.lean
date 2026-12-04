/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.VlasovPoisson
public import PaperLib.Analysis.ParabolicCauchyRegularity.JapaneseBracketHolder

import PaperLib.Analysis.KineticTransport.DispersiveMoment
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Density-Gradient Continuation, Vacuum Base Case, and Focusing Sharpness for Vlasov–Poisson

Standard Lean axioms continuation criteria, vacuum global well-posedness, and focusing-weight
sharpness for classical $C^1$ solutions to the repulsive electrostatic Vlasov–Poisson system on
$\mathbb{R}_t \times \mathbb{R}_x^d \times \mathbb{R}_v^d$:

1. **Density-gradient continuation reduction**: logarithmic Calderón–Zygmund reduction showing that
   for $d \ge 2$, any classical solution on `lifespanInterval T_max` whose blowup is obstructed by
   uniform bounds on $(\rho, E, D_x E)$ is global (`T_max = ⊤`) whenever $\|\rho(t)\|_\infty$ and
   $\|\nabla_x \rho(t)\|_\infty$ remain uniformly bounded on `lifespanInterval T_max`.
2. **Vacuum maximal Cauchy base case**: unconditional verification under standard Lean axioms of
   global forward well-posedness, lifespan continuation, and uniqueness for $f_0 \equiv 0$ in any
   dimension $d$.
3. **Non-focusing sign sharpness**: explicit smooth positive integrable `focusingProfile d`
   ($d \ge 1$, $p > d$) satisfying every regularity, positivity, $L^1$, and weighted $W^{1,\infty}$
   clause of `HasWeightedW1InftyDecay d 1 (-1) p`, yet failing `IsNonFocusingVlasovData d 1 (-1) p`
   and whose free-streaming slice at $(t, x) = (1, 0)$ is not integrable on $\mathbb{R}^d$.

## Main definitions

* `PaperLib.KineticTransport.focusingProfile`

## Main results

* `PaperLib.KineticTransport.lifespan_eq_top_of_density_grad_bounds`
* `PaperLib.KineticTransport.vlasovPoisson_cauchy_vacuum_baseCase`
* `PaperLib.KineticTransport.focusingProfile_pos`
* `PaperLib.KineticTransport.contDiff_focusingProfile`
* `PaperLib.KineticTransport.integrable_focusingProfile`
* `PaperLib.KineticTransport.exists_focusingProfile_weightedW1Infty_bounds`
* `PaperLib.KineticTransport.not_integrable_focusingProfile_freeStream`
* `PaperLib.KineticTransport.vlasovPoisson_nonFocusing_b_pos_sharp`

## References

* R. T. Glassey, *The Cauchy Problem in Kinetic Theory*, SIAM, 1996, Ch. 4.
* E. Horst, *On the classical solutions of the initial value problem for the unmodified non-linear
  Vlasov equation I: general theory*, Math. Methods Appl. Sci. **3** (1981), 229–248.
* C. Cercignani, R. Illner, and M. Pulvirenti, *The Mathematical Theory of Dilute Gases*,
  Springer, 1994.
-/

public section

open Filter Function KineticTransport PaperLib.Analysis.KineticTransport
  MeasureTheory Metric Module Set TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace PaperLib.KineticTransport

local notation "Ed(" d ")" => EuclideanSpace ℝ (Fin d)

/-- **Reduction (under standard Lean axioms) of global continuation to density and density-gradient
bounds** (`\label{thm:kt_vpc_density_grad_continuation}`): if $f$ is a classical Vlasov–Poisson
solution on `lifespanInterval T_max` ($d \ge 2$) satisfying the continuation criterion `hcont`,
and if $|\rho(t, x)|$ and $\|\nabla_x \rho(t, x)\|$ are uniformly bounded on
`lifespanInterval T_max`, then $T_{\max} = \infty$ and `IsGlobalClassicalVlasovPoisson d f` holds.
-/
theorem lifespan_eq_top_of_density_grad_bounds {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → Ed(d) → Ed(d) → ℝ} {T_max : ℝ≥0∞}
    (hsol : IsClassicalVlasovPoissonOn d f (lifespanInterval T_max))
    (hcont : T_max ≠ ⊤ → ¬ ∃ B : ℝ, ∀ t ∈ lifespanInterval T_max,
      (∀ x, |vlasovMacroscopicDensity d f t x| ≤ B) ∧
      (∀ x, ‖vlasovSelfField d f t x‖ ≤ B) ∧
      (∀ x, ‖fderiv ℝ (vlasovSelfField d f t) x‖ ≤ B))
    {B_ρ : ℝ}
    (hρ : ∀ t ∈ lifespanInterval T_max, ∀ x, |vlasovMacroscopicDensity d f t x| ≤ B_ρ)
    (hgradρ : ∀ t ∈ lifespanInterval T_max, ∀ x,
      ‖fderiv ℝ (vlasovMacroscopicDensity d f t) x‖ ≤ B_ρ) :
    T_max = ⊤ ∧ IsGlobalClassicalVlasovPoisson d f := by
  have htop : T_max = ⊤ := by
    by_contra hne
    obtain ⟨B_E, _, hBE⟩ :=
      hsol.exists_field_and_fderiv_bound_of_density_bound hd Subset.rfl hρ hgradρ
    refine hcont hne ⟨max B_ρ B_E, fun t ht ↦ ⟨fun x ↦ (hρ t ht x).trans (le_max_left _ _),
      fun x ↦ ((hBE t ht).1 x).trans (le_max_right _ _),
      fun x ↦ ((hBE t ht).2 x).trans (le_max_right _ _)⟩⟩
  refine ⟨htop, ?_⟩
  rw [htop, lifespanInterval_top] at hsol
  exact hsol

/-- **Vacuum global maximal-lifespan Cauchy well-posedness (under standard Lean axioms)**
(`\label{prop:kt_vpc_vacuum_cauchy}`): for $f_0 \equiv 0$ in any dimension $d$, the non-focusing
data predicate holds and there exist $f \equiv 0$ and $T_{\max} = \infty$ satisfying global
existence, the continuation criterion, and uniqueness across all forward classical solutions sharing
initial datum $0$. -/
theorem vlasovPoisson_cauchy_vacuum_baseCase (d : ℕ) :
    IsNonFocusingVlasovData d 0 1 ((d : ℝ) + 1) 0 ∧
    ∃ (f : ℝ → Ed(d) → Ed(d) → ℝ) (T_max : ℝ≥0∞),
      0 < T_max ∧ (∀ x v, f 0 x v = 0) ∧
      IsClassicalVlasovPoissonOn d f (lifespanInterval T_max) ∧
      (T_max ≠ ⊤ → ¬ ∃ B : ℝ, ∀ t ∈ lifespanInterval T_max,
        (∀ x, |vlasovMacroscopicDensity d f t x| ≤ B) ∧
        (∀ x, ‖vlasovSelfField d f t x‖ ≤ B) ∧
        (∀ x, ‖fderiv ℝ (vlasovSelfField d f t) x‖ ≤ B)) ∧
      (∀ (g : ℝ → Ed(d) → Ed(d) → ℝ) (I : Set ℝ),
        I ⊆ Ici 0 → IsClassicalVlasovPoissonOn d g I → (∀ x v, g 0 x v = 0) →
        I ⊆ lifespanInterval T_max ∧ ∀ t ∈ I, ∀ x v, g t x v = f t x v) := by
  obtain ⟨hdata, f, hf0, hf_glob, huniq⟩ := exists_unique_global_vlasovPoisson_zero d
  refine ⟨hdata, f, ⊤, ENNReal.coe_lt_top (r := 0), hf0, ?_, fun hne ↦ (hne rfl).elim,
    fun g I hI hg hg0 ↦ ⟨by simpa only [lifespanInterval_top] using hI, huniq g I hg hg0⟩⟩
  simpa only [lifespanInterval_top, isGlobalClassicalVlasovPoisson_iff] using hf_glob

/-- Smooth positive focusing profile $f_0(x, v) = \langle v\rangle^{-d}
\exp(-\langle v\rangle \|x + v\|^2)$ witnessing blowup of free-streaming density at
$(t, x) = (1, 0)$ when the non-focusing condition $b > 0$ is violated ($a = 1$, $b = -1 < 0$;
`\label{def:kt_vpc_focusing_profile}`). -/
@[expose] noncomputable def focusingProfile (d : ℕ) (x v : Ed(d)) : ℝ :=
  japaneseBracket v ^ (-(d : ℝ)) * Real.exp (-japaneseBracket v * ‖x + v‖ ^ 2)

lemma focusingProfile_def (d : ℕ) :
    focusingProfile d = fun x v ↦
      japaneseBracket v ^ (-(d : ℝ)) * Real.exp (-japaneseBracket v * ‖x + v‖ ^ 2) := rfl

@[grind =] lemma focusingProfile_apply (d : ℕ) (x v : Ed(d)) :
    focusingProfile d x v =
      japaneseBracket v ^ (-(d : ℝ)) * Real.exp (-japaneseBracket v * ‖x + v‖ ^ 2) := rfl

/-- Strict positivity of `focusingProfile d` everywhere on $\mathbb{R}^{2d}$. -/
theorem focusingProfile_pos (d : ℕ) (x v : Ed(d)) : 0 < focusingProfile d x v :=
  mul_pos (Real.rpow_pos_of_pos (japaneseBracket_pos v) _) (Real.exp_pos _)

/-- Joint $C^\infty$ smoothness of `focusingProfile d`. -/
theorem contDiff_focusingProfile (d : ℕ) : ContDiff ℝ ∞ (uncurry (focusingProfile d)) := by
  have hjb : ContDiff ℝ ∞ (fun p : Ed(d) × Ed(d) ↦ japaneseBracket p.2) :=
    contDiff_japaneseBracket.comp contDiff_snd
  have hrpow : ContDiff ℝ ∞ (fun p : Ed(d) × Ed(d) ↦ japaneseBracket p.2 ^ (-(d : ℝ))) :=
    ContDiff.rpow_const_of_ne hjb fun p ↦ (japaneseBracket_pos p.2).ne'
  have hnsq : ContDiff ℝ ∞ (fun p : Ed(d) × Ed(d) ↦ ‖p.1 + p.2‖ ^ 2) :=
    contDiff_norm_sq ℝ |>.comp (contDiff_fst.add contDiff_snd)
  exact hrpow.mul (Real.contDiff_exp.comp (hjb.neg.mul hnsq))

/-- Phase-space $L^1(\mathbb{R}^{2d})$ integrability of `focusingProfile d` for $d \ge 1$. -/
theorem integrable_focusingProfile {d : ℕ} (hd : 1 ≤ d) :
    Integrable (uncurry (focusingProfile d)) volume := by
  let gauss : Ed(d) → ℝ := fun w ↦ Real.exp (-‖w‖ ^ 2)
  have hgauss_int : Integrable gauss volume := by
    refine ((integrable_japaneseBracket_rpow_mul_exp_neg (d := d) 0 1 one_pos 0).const_mul
      (Real.exp 1)).mono' (by fun_prop : Measurable gauss).aestronglyMeasurable
      (ae_of_all _ fun w ↦ ?_)
    dsimp only [gauss]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_zero, one_mul,
      sub_zero, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      have h1 : japaneseBracket w ≤ 1 + ‖w‖ ^ 2 := by
        rw [japaneseBracket_apply, Real.sqrt_le_left (by positivity)]
        nlinarith [sq_nonneg ‖w‖]
      linarith)
  set I_g : ℝ := ∫ w : Ed(d), gauss w
  have hv_int : Integrable (fun v : Ed(d) ↦ japaneseBracket v ^ (-((3 : ℝ) * d / 2))) volume := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hgt : (finrank ℝ Ed(d) : ℝ) < (3 : ℝ) * d / 2 := by
      rw [finrank_euclideanSpace_fin]; linarith
    simpa only [japaneseBracket_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity :
      (0 : ℝ) ≤ 1 + ‖_‖ ^ 2), show (1 / 2 : ℝ) * -((3 : ℝ) * d / 2) = -((3 : ℝ) * d / 2) / 2 by
      ring] using integrable_rpow_neg_one_add_norm_sq (E := Ed(d)) (μ := volume) hgt
  let G : Ed(d) × Ed(d) → ℝ := fun q ↦
    japaneseBracket q.2 ^ (-(d : ℝ)) * Real.exp (-japaneseBracket q.2 * ‖q.1‖ ^ 2)
  have hG_meas : Measurable G := by
    have hjb : Measurable (fun q : Ed(d) × Ed(d) ↦ japaneseBracket q.2) :=
      contDiff_japaneseBracket.continuous.measurable.comp measurable_snd
    exact (hjb.pow_const _).mul
      ((hjb.neg.mul ((continuous_norm.measurable.comp measurable_fst).pow_const 2)).exp)
  have hG_prod : Integrable G (volume.prod volume) := by
    refine integrable_prod_iff' hG_meas.aestronglyMeasurable |>.mpr ⟨ae_of_all _ fun v ↦ ?_, ?_⟩
    · set c := Real.sqrt (japaneseBracket v)
      have hc : 0 < c := Real.sqrt_pos.mpr (japaneseBracket_pos v)
      have heq : (fun u : Ed(d) ↦ G (u, v)) =
          fun u ↦ japaneseBracket v ^ (-(d : ℝ)) * gauss (c • u) := by
        ext u; simp only [G, gauss, c, norm_smul, Real.norm_of_nonneg hc.le, mul_pow,
          Real.sq_sqrt (japaneseBracket_nonneg v), neg_mul]
      rw [heq]; exact (hgauss_int.comp_smul hc.ne').const_mul _
    · refine (hv_int.mul_const I_g).congr (ae_of_all _ fun v ↦ ?_)
      set c := Real.sqrt (japaneseBracket v)
      have hc : 0 < c := Real.sqrt_pos.mpr (japaneseBracket_pos v)
      have hslice_nn : ∀ u : Ed(d), 0 ≤ G (u, v) := fun u ↦ by dsimp [G]; positivity
      have hnorm : (∫ u : Ed(d), ‖G (u, v)‖) = ∫ u : Ed(d), G (u, v) :=
        integral_congr_ae (ae_of_all _ fun u ↦ Real.norm_of_nonneg (hslice_nn u))
      have heq : (fun u : Ed(d) ↦ G (u, v)) =
          fun u ↦ japaneseBracket v ^ (-(d : ℝ)) * gauss (c • u) := by
        ext u; simp only [G, gauss, c, norm_smul, Real.norm_of_nonneg hc.le, mul_pow,
          Real.sq_sqrt (japaneseBracket_nonneg v), neg_mul]
      dsimp only
      rw [hnorm, heq, integral_const_mul, Measure.integral_comp_smul volume gauss c,
        finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_of_pos hc, smul_eq_mul, ← mul_assoc]
      congr 1
      rw [show (c ^ d)⁻¹ = japaneseBracket v ^ (-((d : ℝ) / 2)) by
        rw [← Real.rpow_natCast c d, ← Real.rpow_neg hc.le]
        dsimp only [c]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (japaneseBracket_nonneg v)]
        congr 1; ring,
        ← Real.rpow_add (japaneseBracket_pos v)]
      congr 1; ring
  rw [← Measure.volume_eq_prod] at hG_prod
  have hcomp : G ∘ freeTransportEquiv d 1 = uncurry (focusingProfile d) := by
    ext ⟨x, v⟩; simp [G, freeTransportEquiv_apply, focusingProfile_apply]
  rw [← hcomp]
  exact (measurePreserving_freeTransportEquiv d 1).integrable_comp_of_integrable hG_prod

private lemma exists_rpow_mul_exp_neg_sq_bound (q r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → (1 + t ^ 2) ^ (q / 2) * t ^ r * Real.exp (-t ^ 2) ≤ C := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (1 + t ^ 2) ^ (q / 2) * t ^ r * Real.exp (-t ^ 2)) (Ici 0) :=
    (((continuousOn_const.add (continuousOn_id.pow 2)).rpow_const
      fun x _ ↦ Or.inl (by positivity : (1 : ℝ) + x ^ 2 ≠ 0)).mul
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr)).mul
      (Real.continuous_exp.comp (continuous_id.pow 2).neg).continuousOn
  have htend : Tendsto (fun t : ℝ ↦ (1 + t ^ 2) ^ (q / 2) * t ^ r * Real.exp (-t ^ 2))
      atTop (𝓝 0) := by
    set m : ℕ := Nat.ceil (max q 0 + r) + 1
    have hdom : ∀ᶠ t : ℝ in atTop,
        ‖(1 + t ^ 2) ^ (q / 2) * t ^ r * Real.exp (-t ^ 2)‖ ≤
          (2 : ℝ) ^ (max q 0 / 2) * (t ^ (m : ℝ) * Real.exp (-t)) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : (1 + t ^ 2) ^ (q / 2) ≤ (2 : ℝ) ^ (max q 0 / 2) * t ^ max q 0 := by
        calc (1 + t ^ 2) ^ (q / 2)
            ≤ (1 + t ^ 2) ^ (max q 0 / 2) :=
              Real.rpow_le_rpow_of_exponent_le (by nlinarith)
                (div_le_div_of_nonneg_right (le_max_left q 0) zero_le_two)
          _ ≤ (2 * t ^ 2) ^ (max q 0 / 2) :=
              Real.rpow_le_rpow (by positivity) (by nlinarith)
                (div_nonneg (le_max_right q 0) zero_le_two)
          _ = (2 : ℝ) ^ (max q 0 / 2) * t ^ max q 0 := by
              rw [Real.mul_rpow zero_le_two (sq_nonneg t), ← Real.rpow_natCast t 2,
                ← Real.rpow_mul ht0.le]
              congr 2; push_cast; ring
      have h2 : t ^ max q 0 * t ^ r ≤ t ^ (m : ℝ) := by
        rw [← Real.rpow_add ht0]
        exact Real.rpow_le_rpow_of_exponent_le ht1 (by
          have : max q 0 + r ≤ Nat.ceil (max q 0 + r) := Nat.le_ceil _
          dsimp [m]; push_cast; linarith)
      have h3 : Real.exp (-t ^ 2) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by nlinarith)
      calc (1 + t ^ 2) ^ (q / 2) * t ^ r * Real.exp (-t ^ 2)
          ≤ ((2 : ℝ) ^ (max q 0 / 2) * t ^ max q 0) * t ^ r * Real.exp (-t) := by gcongr
        _ = (2 : ℝ) ^ (max q 0 / 2) * ((t ^ max q 0 * t ^ r) * Real.exp (-t)) := by ring
        _ ≤ (2 : ℝ) ^ (max q 0 / 2) * (t ^ (m : ℝ) * Real.exp (-t)) := by gcongr
    refine squeeze_zero_norm' hdom ?_
    simpa only [mul_zero] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).const_mul ((2 : ℝ) ^ (max q 0 / 2))
        |>.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _; rw [Real.rpow_natCast])
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  set R' := max R 1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.mono (Icc_subset_Ici_self : Icc 0 R' ⊆ Ici 0))
  refine ⟨max (max M 1) 0, le_max_right _ _, fun t ht ↦ ?_⟩
  by_cases htR : t ≤ R'
  · exact ((le_abs_self _).trans (by simpa using hM t ⟨ht, htR⟩)).trans
      ((le_max_left M 1).trans (le_max_left _ _))
  · have htR' : R' < t := not_le.mp htR
    have hlt := hR t ((le_max_left R 1).trans htR'.le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact hlt.le.trans ((le_max_right M 1).trans (le_max_left _ _))

/-- Focusing weighted $W^{1,\infty}$ bounds ($a = 1$, $b = -1 < 0$) satisfied by
`focusingProfile d` for every $d \ge 1$ and $p \ge 0$
(`\label{lem:kt_vpc_focusing_profile_bounds}`). -/
theorem exists_focusingProfile_weightedW1Infty_bounds {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 ≤ p) :
    ∃ C₀ C_x C_v : ℝ,
      (∀ x v, (1 + ‖(1 : ℝ) • x - (-1 : ℝ) • v‖ ^ 2) ^ (p / 2) *
        |focusingProfile d x v| ≤ C₀) ∧
      (∀ x v, (1 + ‖(1 : ℝ) • x - (-1 : ℝ) • v‖ ^ 2) ^ (p / 2) *
        ‖fderiv ℝ (fun y ↦ focusingProfile d y v) x‖ ≤ C_x) ∧
      (∀ x v, (1 + ‖(1 : ℝ) • x - (-1 : ℝ) • v‖ ^ 2) ^ (p / 2) *
        ‖fderiv ℝ (fun u ↦ focusingProfile d x u) v‖ ≤ C_v) := by
  obtain ⟨B₀, _, hB₀⟩ := exists_rpow_mul_exp_neg_sq_bound p 0 le_rfl
  obtain ⟨B₁, _, hB₁⟩ := exists_rpow_mul_exp_neg_sq_bound p 1 zero_le_one
  obtain ⟨B₂, _, hB₂⟩ := exists_rpow_mul_exp_neg_sq_bound p 2 zero_le_two
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hjb_ge : ∀ v : Ed(d), 1 ≤ japaneseBracket v := one_le_japaneseBracket
  have hjb_pow_nn : ∀ w : Ed(d), 0 ≤ japaneseBracket w ^ p :=
    fun w ↦ Real.rpow_nonneg (japaneseBracket_nonneg w) p
  have hjb_pow_eq : ∀ w : Ed(d), (1 + ‖w‖ ^ 2) ^ (p / 2) = japaneseBracket w ^ p := fun w ↦ by
    rw [japaneseBracket_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    ring_nf
  have hsim : ∀ x v : Ed(d), (1 : ℝ) • x - (-1 : ℝ) • v = x + v :=
    fun x v ↦ by simp [sub_neg_eq_add]
  have hterm_s1 : ∀ u v : Ed(d), japaneseBracket u ^ p *
      (japaneseBracket v ^ (-(d : ℝ)) * Real.exp (-japaneseBracket v * ‖u‖ ^ 2) *
        (2 * japaneseBracket v) * ‖u‖) ≤ 2 * B₁ := fun u v ↦ by
    set jb := japaneseBracket v
    have hjb_pos : 0 < jb := japaneseBracket_pos v
    set s := Real.sqrt jb * ‖u‖
    have hs_nn : 0 ≤ s := by positivity
    have hs_sq : s ^ 2 = jb * ‖u‖ ^ 2 := by dsimp [s]; rw [mul_pow, Real.sq_sqrt hjb_pos.le]
    have hjb_u_le : japaneseBracket u ^ p ≤ (1 + s ^ 2) ^ (p / 2) := by
      rw [japaneseBracket_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        show 1 / 2 * p = p / 2 by ring]
      exact Real.rpow_le_rpow (by positivity) (by rw [hs_sq]; nlinarith [hjb_ge v, sq_nonneg ‖u‖])
        (div_nonneg hp zero_le_two)
    have hpref : jb ^ (-(d : ℝ)) * (2 * jb) * ‖u‖ = 2 * jb ^ ((1 : ℝ) / 2 - d) * s := by
      dsimp [s]; rw [show Real.sqrt jb = jb ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow jb]
      calc jb ^ (-(d : ℝ)) * (2 * jb) * ‖u‖
          = 2 * (jb ^ (-(d : ℝ)) * jb ^ (1 : ℝ)) * ‖u‖ := by rw [Real.rpow_one]; ring
        _ = 2 * (jb ^ ((1 : ℝ) / 2 - d) * jb ^ ((1 : ℝ) / 2)) * ‖u‖ := by
            rw [← Real.rpow_add hjb_pos, ← Real.rpow_add hjb_pos]; ring_nf
        _ = 2 * jb ^ ((1 : ℝ) / 2 - d) * (jb ^ ((1 : ℝ) / 2) * ‖u‖) := by ring
    have hjb_neg : jb ^ ((1 : ℝ) / 2 - d) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hjb_ge v) (by linarith)
    have hprod_le : japaneseBracket u ^ p * s * Real.exp (-s ^ 2) ≤
        (1 + s ^ 2) ^ (p / 2) * s ^ (1 : ℝ) * Real.exp (-s ^ 2) := by
      rw [Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjb_u_le hs_nn)
        (Real.exp_pos _).le
    calc japaneseBracket u ^ p * (jb ^ (-(d : ℝ)) * Real.exp (-jb * ‖u‖ ^ 2) * (2 * jb) * ‖u‖)
        = 2 * jb ^ ((1 : ℝ) / 2 - d) * (japaneseBracket u ^ p * s * Real.exp (-s ^ 2)) := by
          rw [show -jb * ‖u‖ ^ 2 = -s ^ 2 by rw [hs_sq]; ring]
          linear_combination (Real.exp (-s ^ 2) * japaneseBracket u ^ p) * hpref
      _ ≤ 2 * 1 * ((1 + s ^ 2) ^ (p / 2) * s ^ (1 : ℝ) * Real.exp (-s ^ 2)) :=
          mul_le_mul (by linarith) hprod_le
            (mul_nonneg (mul_nonneg (hjb_pow_nn u) hs_nn) (Real.exp_pos _).le) (by positivity)
      _ ≤ 2 * B₁ := by linarith [hB₁ s hs_nn]
  refine ⟨B₀, 2 * B₁, (d : ℝ) * B₀ + B₂ + 2 * B₁, fun x v ↦ ?_, fun x v ↦ ?_, fun x v ↦ ?_⟩
  · rw [hsim, hjb_pow_eq (x + v), abs_of_pos (focusingProfile_pos d x v), focusingProfile_apply]
    have hjb_le : japaneseBracket v ^ (-(d : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hjb_ge v) (by linarith)
    have hexp_le : Real.exp (-japaneseBracket v * ‖x + v‖ ^ 2) ≤ Real.exp (-‖x + v‖ ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [hjb_ge v, sq_nonneg ‖x + v‖])
    calc japaneseBracket (x + v) ^ p *
          (japaneseBracket v ^ (-(d : ℝ)) * Real.exp (-japaneseBracket v * ‖x + v‖ ^ 2))
        ≤ (1 + ‖x + v‖ ^ 2) ^ (p / 2) * (1 * Real.exp (-‖x + v‖ ^ 2)) := by
          rw [hjb_pow_eq (x + v)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hjb_le hexp_le (Real.exp_pos _).le zero_le_one) (hjb_pow_nn _)
      _ = (1 + ‖x + v‖ ^ 2) ^ (p / 2) * ‖x + v‖ ^ (0 : ℝ) * Real.exp (-‖x + v‖ ^ 2) := by simp
      _ ≤ B₀ := hB₀ ‖x + v‖ (norm_nonneg _)
  · rw [hsim, hjb_pow_eq (x + v)]
    set u := x + v; set jb := japaneseBracket v
    have hjb_pos : 0 < jb := japaneseBracket_pos v
    have hfdx : HasFDerivAt (fun y : Ed(d) ↦ focusingProfile d y v)
        ((jb ^ (-(d : ℝ)) * Real.exp (-jb * ‖u‖ ^ 2) * (-2 * jb)) • innerSL ℝ u) x := by
      have h1' := HasFDerivAt.comp (f := fun y : Ed(d) ↦ y + v) x
        (hasStrictFDerivAt_norm_sq u).hasFDerivAt ((hasFDerivAt_id x).add_const v)
      change HasFDerivAt (fun y : Ed(d) ↦ ‖y + v‖ ^ 2) _ x at h1'
      have h1 : HasFDerivAt (fun y : Ed(d) ↦ ‖y + v‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) x :=
        h1'.congr_fderiv (by
          ext w; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq,
            FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]; ring)
      have h2 := ((h1.const_mul (-jb)).exp).const_mul (jb ^ (-(d : ℝ)))
      change HasFDerivAt (fun y : Ed(d) ↦ focusingProfile d y v) _ x at h2
      refine h2.congr_fderiv ?_; ext w
      simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
    rw [hfdx.fderiv, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hjb_pos _), abs_of_pos (Real.exp_pos _),
      show |-2 * jb| = 2 * jb by rw [abs_mul, abs_neg, abs_two, abs_of_pos hjb_pos]]
    exact hterm_s1 u v
  · rw [hsim, hjb_pow_eq (x + v)]
    set u := x + v; set jb := japaneseBracket v
    have hjb_pos : 0 < jb := japaneseBracket_pos v
    have hfd_jb : HasFDerivAt (japaneseBracket (E := Ed(d))) (fderiv ℝ japaneseBracket v) v :=
      (contDiff_japaneseBracket.differentiable (by simp) v).hasFDerivAt
    have hjb_opnorm : ‖fderiv ℝ (japaneseBracket (E := Ed(d))) v‖ ≤ 1 :=
      norm_fderiv_japaneseBracket_le v
    have hfd1 : HasFDerivAt (fun w : Ed(d) ↦ japaneseBracket w ^ (-(d : ℝ)))
        ((-(d : ℝ) * jb ^ (-(d : ℝ) - 1)) • fderiv ℝ japaneseBracket v) v := by
      have hc := HasFDerivAt.comp (f := japaneseBracket (E := Ed(d))) v
        (Real.hasDerivAt_rpow_const (x := jb) (p := -(d : ℝ)) (Or.inl hjb_pos.ne')).hasFDerivAt
        hfd_jb
      change HasFDerivAt (fun w : Ed(d) ↦ japaneseBracket w ^ (-(d : ℝ))) _ v at hc
      refine hc.congr_fderiv ?_; ext w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
    have hfd_nsq' := HasFDerivAt.comp (f := fun w : Ed(d) ↦ x + w) v
      (hasStrictFDerivAt_norm_sq u).hasFDerivAt ((hasFDerivAt_id v).const_add x)
    change HasFDerivAt (fun w : Ed(d) ↦ ‖x + w‖ ^ 2) _ v at hfd_nsq'
    have hfd_nsq : HasFDerivAt (fun w : Ed(d) ↦ ‖x + w‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) v :=
      hfd_nsq'.congr_fderiv (by
        ext w; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq,
          FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]; ring)
    have hfd_arg : HasFDerivAt (fun w : Ed(d) ↦ -japaneseBracket w * ‖x + w‖ ^ 2)
        ((-‖u‖ ^ 2) • fderiv ℝ japaneseBracket v + (-2 * jb) • innerSL ℝ u) v := by
      have hm := hfd_jb.neg.mul hfd_nsq
      change HasFDerivAt (fun w : Ed(d) ↦ -japaneseBracket w * ‖x + w‖ ^ 2) _ v at hm
      refine hm.congr_fderiv ?_; ext w
      change (-jb) * (2 * ⟪u, w⟫) + ‖u‖ ^ 2 * -((fderiv ℝ japaneseBracket v) w) =
        -‖u‖ ^ 2 * (fderiv ℝ japaneseBracket v) w + (-2 * jb) * ⟪u, w⟫
      ring
    have hfdv : HasFDerivAt (fun w : Ed(d) ↦ focusingProfile d x w)
        (((-(d : ℝ) * jb ^ (-(d : ℝ) - 1) - jb ^ (-(d : ℝ)) * ‖u‖ ^ 2) *
            Real.exp (-jb * ‖u‖ ^ 2)) • fderiv ℝ japaneseBracket v +
          (jb ^ (-(d : ℝ)) * Real.exp (-jb * ‖u‖ ^ 2) * (-2 * jb)) • innerSL ℝ u) v := by
      have hm := hfd1.mul hfd_arg.exp
      change HasFDerivAt (fun w : Ed(d) ↦ focusingProfile d x w) _ v at hm
      refine hm.congr_fderiv ?_; ext w
      change jb ^ (-(d : ℝ)) *
          (Real.exp (-jb * ‖u‖ ^ 2) * (-‖u‖ ^ 2 * (fderiv ℝ japaneseBracket v) w +
            (-2 * jb) * ⟪u, w⟫)) +
          Real.exp (-jb * ‖u‖ ^ 2) * (-(d : ℝ) * jb ^ (-(d : ℝ) - 1) *
            (fderiv ℝ japaneseBracket v) w) =
        (-(d : ℝ) * jb ^ (-(d : ℝ) - 1) - jb ^ (-(d : ℝ)) * ‖u‖ ^ 2) *
          Real.exp (-jb * ‖u‖ ^ 2) * (fderiv ℝ japaneseBracket v) w +
          jb ^ (-(d : ℝ)) * Real.exp (-jb * ‖u‖ ^ 2) * (-2 * jb) * ⟪u, w⟫
      ring
    rw [hfdv.fderiv]
    set s := Real.sqrt jb * ‖u‖
    have hs_nn : 0 ≤ s := by positivity
    have hs_sq : s ^ 2 = jb * ‖u‖ ^ 2 := by dsimp [s]; rw [mul_pow, Real.sq_sqrt hjb_pos.le]
    have hjb_u_le : japaneseBracket u ^ p ≤ (1 + s ^ 2) ^ (p / 2) := by
      rw [japaneseBracket_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        show 1 / 2 * p = p / 2 by ring]
      exact Real.rpow_le_rpow (by positivity) (by rw [hs_sq]; nlinarith [hjb_ge v, sq_nonneg ‖u‖])
        (div_nonneg hp zero_le_two)
    have hnorm_sum : ‖(((-(d : ℝ) * jb ^ (-(d : ℝ) - 1) - jb ^ (-(d : ℝ)) * ‖u‖ ^ 2) *
          Real.exp (-jb * ‖u‖ ^ 2)) • fderiv ℝ japaneseBracket v +
        (jb ^ (-(d : ℝ)) * Real.exp (-jb * ‖u‖ ^ 2) * (-2 * jb)) • innerSL ℝ u)‖ ≤
        ((d : ℝ) * jb ^ (-(d : ℝ) - 1) + jb ^ (-(d : ℝ) - 1) * s ^ 2) * Real.exp (-s ^ 2) +
          jb ^ (-(d : ℝ)) * Real.exp (-jb * ‖u‖ ^ 2) * (2 * jb) * ‖u‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          show -jb * ‖u‖ ^ 2 = -s ^ 2 by rw [hs_sq]; ring]
        have hcoef : |-(d : ℝ) * jb ^ (-(d : ℝ) - 1) - jb ^ (-(d : ℝ)) * ‖u‖ ^ 2| =
            (d : ℝ) * jb ^ (-(d : ℝ) - 1) + jb ^ (-(d : ℝ) - 1) * s ^ 2 := by
          have hid : jb ^ (-(d : ℝ)) * ‖u‖ ^ 2 = jb ^ (-(d : ℝ) - 1) * s ^ 2 := by
            rw [hs_sq, ← mul_assoc, ← Real.rpow_add_one hjb_pos.ne',
              show -(d : ℝ) - 1 + 1 = -(d : ℝ) by ring]
          rw [hid, show -(d : ℝ) * jb ^ (-(d : ℝ) - 1) - jb ^ (-(d : ℝ) - 1) * s ^ 2 =
            -((d : ℝ) * jb ^ (-(d : ℝ) - 1) + jb ^ (-(d : ℝ) - 1) * s ^ 2) by ring, abs_neg,
            abs_of_nonneg (by positivity)]
        rw [hcoef]
        exact mul_le_of_le_one_right (by positivity) hjb_opnorm
      · rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hjb_pos _), abs_of_pos (Real.exp_pos _),
          show |-2 * jb| = 2 * jb by rw [abs_mul, abs_neg, abs_two, abs_of_pos hjb_pos]]
    have hjb_neg1 : jb ^ (-(d : ℝ) - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hjb_ge v) (by linarith)
    have hfirst : japaneseBracket u ^ p *
        (((d : ℝ) * jb ^ (-(d : ℝ) - 1) + jb ^ (-(d : ℝ) - 1) * s ^ 2) * Real.exp (-s ^ 2)) ≤
        (d : ℝ) * B₀ + B₂ := by
      have ht0 : japaneseBracket u ^ p * ((d : ℝ) * jb ^ (-(d : ℝ) - 1) * Real.exp (-s ^ 2)) ≤
          (d : ℝ) * B₀ := by
        have hp0 : japaneseBracket u ^ p * Real.exp (-s ^ 2) ≤
            (1 + s ^ 2) ^ (p / 2) * s ^ (0 : ℝ) * Real.exp (-s ^ 2) := by
          rw [Real.rpow_zero, mul_one]
          exact mul_le_mul_of_nonneg_right hjb_u_le (Real.exp_pos _).le
        calc japaneseBracket u ^ p * ((d : ℝ) * jb ^ (-(d : ℝ) - 1) * Real.exp (-s ^ 2))
            = (d : ℝ) * jb ^ (-(d : ℝ) - 1) * (japaneseBracket u ^ p * Real.exp (-s ^ 2)) := by
              ring
          _ ≤ (d : ℝ) * 1 * ((1 + s ^ 2) ^ (p / 2) * s ^ (0 : ℝ) * Real.exp (-s ^ 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hjb_neg1 (Nat.cast_nonneg d)) hp0
                (mul_nonneg (hjb_pow_nn u) (Real.exp_pos _).le)
                (mul_nonneg (Nat.cast_nonneg d) zero_le_one)
          _ ≤ (d : ℝ) * B₀ := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left (hB₀ s hs_nn) (Nat.cast_nonneg d)
      have ht2 : japaneseBracket u ^ p * (jb ^ (-(d : ℝ) - 1) * s ^ 2 * Real.exp (-s ^ 2)) ≤
          B₂ := by
        have hp2 : japaneseBracket u ^ p * s ^ 2 * Real.exp (-s ^ 2) ≤
            (1 + s ^ 2) ^ (p / 2) * s ^ (2 : ℝ) * Real.exp (-s ^ 2) := by
          rw [Real.rpow_two]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjb_u_le (sq_nonneg s))
            (Real.exp_pos _).le
        calc japaneseBracket u ^ p * (jb ^ (-(d : ℝ) - 1) * s ^ 2 * Real.exp (-s ^ 2))
            = jb ^ (-(d : ℝ) - 1) * (japaneseBracket u ^ p * s ^ 2 * Real.exp (-s ^ 2)) := by ring
          _ ≤ 1 * ((1 + s ^ 2) ^ (p / 2) * s ^ (2 : ℝ) * Real.exp (-s ^ 2)) :=
              mul_le_mul hjb_neg1 hp2
                (mul_nonneg (mul_nonneg (hjb_pow_nn u) (sq_nonneg s)) (Real.exp_pos _).le)
                zero_le_one
          _ ≤ B₂ := by rw [one_mul]; exact hB₂ s hs_nn
      linarith
    calc japaneseBracket u ^ p * ‖(((-(d : ℝ) * jb ^ (-(d : ℝ) - 1) - jb ^ (-(d : ℝ)) * ‖u‖ ^ 2) *
            Real.exp (-jb * ‖u‖ ^ 2)) • fderiv ℝ japaneseBracket v +
          (jb ^ (-(d : ℝ)) * Real.exp (-jb * ‖u‖ ^ 2) * (-2 * jb)) • innerSL ℝ u)‖
        ≤ japaneseBracket u ^ p *
            (((d : ℝ) * jb ^ (-(d : ℝ) - 1) + jb ^ (-(d : ℝ) - 1) * s ^ 2) * Real.exp (-s ^ 2) +
              jb ^ (-(d : ℝ)) * Real.exp (-jb * ‖u‖ ^ 2) * (2 * jb) * ‖u‖) :=
          mul_le_mul_of_nonneg_left hnorm_sum (hjb_pow_nn u)
      _ = japaneseBracket u ^ p *
            (((d : ℝ) * jb ^ (-(d : ℝ) - 1) + jb ^ (-(d : ℝ) - 1) * s ^ 2) * Real.exp (-s ^ 2)) +
          japaneseBracket u ^ p *
            (jb ^ (-(d : ℝ)) * Real.exp (-jb * ‖u‖ ^ 2) * (2 * jb) * ‖u‖) := by ring
      _ ≤ ((d : ℝ) * B₀ + B₂) + 2 * B₁ := add_le_add hfirst (hterm_s1 u v)

/-- **Free-streaming density blowup under a focusing weight**
(`\label{lem:kt_vpc_focusing_profile_bounds}`): for every $d \ge 1$, the slice
$v \mapsto \mathrm{focusingProfile}\,d\,(-v)\,v$ at $(t, x) = (1, 0)$ fails to be integrable on
$\mathbb{R}^d$. -/
theorem not_integrable_focusingProfile_freeStream {d : ℕ} (hd : 1 ≤ d) :
    ¬ Integrable (fun v : Ed(d) ↦ focusingProfile d (-v) v) volume := by
  have : Nontrivial Ed(d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  intro hint
  have hon : IntegrableOn (fun v : Ed(d) ↦ japaneseBracket v ^ (-(d : ℝ)))
      (closedBall (0 : Ed(d)) 1)ᶜ volume := by
    refine hint.integrableOn.congr_fun (fun v _ ↦ ?_) measurableSet_closedBall.compl
    simp [focusingProfile_apply]
  have hrpow : IntegrableOn (fun v : Ed(d) ↦ ‖v‖ ^ (-(d : ℝ)))
      (closedBall (0 : Ed(d)) 1)ᶜ volume := by
    set c : ℝ := (Real.sqrt 2) ^ (d : ℝ)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr two_pos) _
    refine (hon.const_mul c).mono'
      ((continuous_norm.measurable.pow_const _).aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem measurableSet_closedBall.compl fun v hv ↦ ?_)
    have hv1 : 1 < ‖v‖ := by simpa [mem_closedBall, dist_zero_right] using hv
    have hv_pos : 0 < ‖v‖ := lt_trans zero_lt_one hv1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hv_pos.le _)]
    have hjb_le : japaneseBracket v ≤ Real.sqrt 2 * ‖v‖ := by
      rw [japaneseBracket_apply, Real.sqrt_le_left (by positivity), mul_pow,
        Real.sq_sqrt zero_le_two]
      nlinarith
    have hpow_le : (japaneseBracket v) ^ (d : ℝ) ≤ c * ‖v‖ ^ (d : ℝ) := by
      calc (japaneseBracket v) ^ (d : ℝ)
          ≤ (Real.sqrt 2 * ‖v‖) ^ (d : ℝ) :=
            Real.rpow_le_rpow (japaneseBracket_nonneg v) hjb_le (Nat.cast_nonneg d)
        _ = c * ‖v‖ ^ (d : ℝ) := Real.mul_rpow (Real.sqrt_nonneg 2) hv_pos.le
    rw [Real.rpow_neg hv_pos.le, Real.rpow_neg (japaneseBracket_nonneg v)]
    calc (‖v‖ ^ (d : ℝ))⁻¹ = c * (c * ‖v‖ ^ (d : ℝ))⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
      _ ≤ c * (japaneseBracket v ^ (d : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left
            (inv_anti₀ (Real.rpow_pos_of_pos (japaneseBracket_pos v) _) hpow_le) hc_pos.le
  have hiff := (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := Ed(d)) (mu := volume)
    zero_lt_one (s := -(d : ℝ))).mp hrpow
  rw [finrank_euclideanSpace_fin] at hiff
  linarith

/-- **Sharpness (under standard Lean axioms) of the non-focusing hypothesis $b > 0$**
(`\label{prop:kt_vpc_focusing_sharpness}`): for $a = 1$ and focusing sign $b = -1 < 0$,
`focusingProfile d` ($d \ge 1$, $p > d$) satisfies `HasWeightedW1InftyDecay d 1 (-1) p` yet fails
`IsNonFocusingVlasovData d 1 (-1) p`, is everywhere strictly positive, and its free-streaming slice
$v \mapsto f_0(0 - 1 \cdot v, v)$ at $(t, x) = (1, 0)$ is not integrable on $\mathbb{R}^d$. -/
theorem vlasovPoisson_nonFocusing_b_pos_sharp {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : (d : ℝ) < p) :
    HasWeightedW1InftyDecay d 1 (-1) p (focusingProfile d) ∧
    ¬ IsNonFocusingVlasovData d 1 (-1) p (focusingProfile d) ∧
    (∀ x v, 0 < focusingProfile d x v) ∧
    ¬ Integrable (fun v : Ed(d) ↦ focusingProfile d ((0 : Ed(d)) - (1 : ℝ) • v) v) volume := by
  have hp_nn : 0 ≤ p := le_trans (Nat.cast_nonneg d) hp.le
  refine ⟨⟨(contDiff_focusingProfile d).of_le (by simp),
    fun x v ↦ (focusingProfile_pos d x v).le,
    integrable_focusingProfile hd,
    exists_focusingProfile_weightedW1Infty_bounds hd hp_nn⟩,
    fun h ↦ by linarith [h.1],
    focusingProfile_pos d, ?_⟩
  simpa only [zero_sub, one_smul] using not_integrable_focusingProfile_freeStream hd

/- Non-degenerate strictly positive smooth $L^1$ witness for `IsNonFocusingVlasovData 3 0 1 4`. -/
example :
    let f₀ : Ed(3) → Ed(3) → ℝ := fun x v ↦
      Real.exp (-TauCeti.PDE.japaneseBracket x - TauCeti.PDE.japaneseBracket v)
    (∀ x v, 0 < f₀ x v) ∧ IsNonFocusingVlasovData 3 0 1 4 f₀ := by
  intro f₀
  have hpos : ∀ x v, 0 < f₀ x v := fun _ _ ↦ Real.exp_pos _
  have hjb_cd : ContDiff ℝ ∞ (TauCeti.PDE.japaneseBracket (E := Ed(3))) :=
    TauCeti.PDE.contDiff_japaneseBracket
  have hf_cd : ContDiff ℝ 1 (uncurry f₀) :=
    (Real.contDiff_exp.comp
      ((hjb_cd.comp contDiff_fst).neg.sub (hjb_cd.comp contDiff_snd))).of_le (by simp)
  have h1d : Integrable (fun x : Ed(3) ↦ Real.exp (-TauCeti.PDE.japaneseBracket x)) volume := by
    simpa [one_mul, neg_mul, sub_zero] using
      TauCeti.PDE.integrable_japaneseBracket_rpow_mul_exp_neg (d := 3) 0 1 one_pos 0
  have hf_int : Integrable (uncurry f₀) volume := by
    rw [Measure.volume_eq_prod, integrable_prod_iff' (by fun_prop)]
    refine ⟨ae_of_all _ fun _ ↦ ?_, ?_⟩
    · simpa only [uncurry, f₀, sub_eq_add_neg, Real.exp_add] using h1d.mul_const _
    · simp only [uncurry, f₀, sub_eq_add_neg, Real.exp_add, norm_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le, integral_mul_const]
      exact h1d.const_mul _
  have hw_eq (x v : Ed(3)) :
      (1 + ‖(0 : ℝ) • x - (1 : ℝ) • v‖ ^ 2) ^ ((4 : ℝ) / 2) =
        TauCeti.PDE.japaneseBracket v ^ (4 : ℝ) := by
    rw [zero_smul, one_smul, zero_sub, norm_neg, TauCeti.PDE.japaneseBracket_apply,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    norm_num
  have hpow_exp (v : Ed(3)) :
      TauCeti.PDE.japaneseBracket v ^ (4 : ℝ) *
        Real.exp (-TauCeti.PDE.japaneseBracket v) ≤ 24 := by
    have hnn := TauCeti.PDE.japaneseBracket_nonneg v
    have hle := Real.pow_div_factorial_le_exp (TauCeti.PDE.japaneseBracket v) hnn 4
    have hfact : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num
    rw [hfact] at hle
    rw [Real.exp_neg, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc TauCeti.PDE.japaneseBracket v ^ 4 * (Real.exp (TauCeti.PDE.japaneseBracket v))⁻¹
        ≤ (24 * Real.exp (TauCeti.PDE.japaneseBracket v)) *
            (Real.exp (TauCeti.PDE.japaneseBracket v))⁻¹ := by
          gcongr; linarith
      _ = 24 := by rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  have hbound_f₀ (x v : Ed(3)) :
      TauCeti.PDE.japaneseBracket v ^ (4 : ℝ) * f₀ x v ≤ 24 := by
    rw [show f₀ x v = Real.exp (-TauCeti.PDE.japaneseBracket x) *
        Real.exp (-TauCeti.PDE.japaneseBracket v) by simp [f₀, sub_eq_add_neg, Real.exp_add]]
    have hx1 : Real.exp (-TauCeti.PDE.japaneseBracket x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (TauCeti.PDE.japaneseBracket_nonneg x))
    calc TauCeti.PDE.japaneseBracket v ^ (4 : ℝ) *
          (Real.exp (-TauCeti.PDE.japaneseBracket x) * Real.exp (-TauCeti.PDE.japaneseBracket v))
        ≤ TauCeti.PDE.japaneseBracket v ^ (4 : ℝ) *
            (1 * Real.exp (-TauCeti.PDE.japaneseBracket v)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx1 (Real.exp_pos _).le)
            (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg v) _)
      _ ≤ 24 := by simpa using hpow_exp v
  refine ⟨hpos, ⟨one_pos, by norm_num,
    ⟨hf_cd, fun x v ↦ (hpos x v).le, hf_int, 24, 24, 24, ?_, ?_, ?_⟩⟩⟩
  · intro x v; rw [hw_eq, abs_of_pos (hpos x v)]; exact hbound_f₀ x v
  · intro x v
    have hdx : HasFDerivAt (fun y : Ed(3) ↦ f₀ y v)
        ((-f₀ x v) • fderiv ℝ (TauCeti.PDE.japaneseBracket (E := Ed(3))) x) x := by
      have hjb := (hjb_cd.differentiable (by simp) x).hasFDerivAt
      have he := (hjb.neg.sub_const (TauCeti.PDE.japaneseBracket v)).exp
      change HasFDerivAt (fun y : Ed(3) ↦ f₀ y v) _ x at he
      refine he.congr_fderiv ?_; ext w; simp [f₀, smul_eq_mul]
    rw [hw_eq, hdx.fderiv, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (hpos x v)]
    have hn : f₀ x v * ‖fderiv ℝ (TauCeti.PDE.japaneseBracket (E := Ed(3))) x‖ ≤ f₀ x v :=
      mul_le_of_le_one_right (hpos x v).le (TauCeti.PDE.norm_fderiv_japaneseBracket_le x)
    exact (mul_le_mul_of_nonneg_left hn
      (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg _) _)).trans (hbound_f₀ x v)
  · intro x v
    have hdv : HasFDerivAt (fun u : Ed(3) ↦ f₀ x u)
        ((-f₀ x v) • fderiv ℝ (TauCeti.PDE.japaneseBracket (E := Ed(3))) v) v := by
      have hjb := (hjb_cd.differentiable (by simp) v).hasFDerivAt
      have he := ((hasFDerivAt_const (-TauCeti.PDE.japaneseBracket x) v).sub hjb).exp
      change HasFDerivAt (fun u : Ed(3) ↦ f₀ x u) _ v at he
      refine he.congr_fderiv ?_; ext w; simp [f₀, smul_eq_mul]
    rw [hw_eq, hdv.fderiv, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (hpos x v)]
    have hn : f₀ x v * ‖fderiv ℝ (TauCeti.PDE.japaneseBracket (E := Ed(3))) v‖ ≤ f₀ x v :=
      mul_le_of_le_one_right (hpos x v).le (TauCeti.PDE.norm_fderiv_japaneseBracket_le v)
    exact (mul_le_mul_of_nonneg_left hn
      (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg _) _)).trans (hbound_f₀ x v)

/- Non-vacuity check instantiating `lifespan_eq_top_of_density_grad_bounds` on vacuum data. -/
example : (⊤ : ℝ≥0∞) = ⊤ ∧ IsGlobalClassicalVlasovPoisson 3 0 :=
  lifespan_eq_top_of_density_grad_bounds (by decide)
    (by simpa only [lifespanInterval_top] using
      isGlobalClassicalVlasovPoisson_iff.mp (isGlobalClassicalVlasovPoisson_zero 3))
    (fun hne ↦ (hne rfl).elim)
    (B_ρ := 0) (fun t _ x ↦ by simp)
    (fun t _ x ↦ by
      have h0 : vlasovMacroscopicDensity 3 (0 : ℝ → Ed(3) → Ed(3) → ℝ) t = 0 :=
        funext (vlasovMacroscopicDensity_zero 3 t)
      simp [h0])

end PaperLib.KineticTransport
