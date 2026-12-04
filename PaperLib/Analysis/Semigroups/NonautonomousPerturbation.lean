module

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Semigroups.GrowthBound
public import TauCeti.Analysis.Semigroups.Identity

import PaperLib.Analysis.Semigroups.Duhamel
import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# Non-Autonomous Bounded Perturbations of $C_0$-Semigroups

Classical and mild solution theory on finite intervals $[0, T]$ for non-autonomous bounded linear
perturbations $u'(t) = A u(t) + B(t) u(t) + h(t)$, $u(0) = u_0$ of the infinitesimal generator
$A$ of a strongly continuous semigroup $S$ on a real Banach space $X$, together with Grönwall
continuous-dependence bounds, classical $C^1$-regularity (Pazy, Chapters 5–6), and weighted
bilinear dissipation estimates.

## Main declarations

- `IsNonautonomousClassicalSolution`: classical solutions of $u'(t) = A u(t) + B(t) u(t) + h(t)$
  on $[0, T]$ with `_def`, `_iff`, and accessors.
- `isMildSolution_of_isNonautonomousClassicalSolution`: every classical solution with continuous
  $(B, h)$ is a Duhamel mild solution.
- `norm_sub_isMildSolution_le`: quantitative Grönwall stability estimate comparing two mild
  solutions with perturbed data $(B_i, h_i, u_{0,i})$.
- `existsUnique_isMildSolution_nonautonomous`: existence and uniqueness of mild solutions on
  $[0, T]$ via iterated Volterra contraction.
- `tendsto_isMildSolution_of_tendsto`: uniform continuous dependence of mild solutions on $[0, T]$
  under uniform convergence of $(B_k, h_k)$ and convergence of initial data.
- `isNonautonomousClassicalSolution_of_hasDerivWithinAt`: classical regularity theorem upgrading a
  mild solution to a classical solution when $u_0 \in D(A)$ and $(B, h)$ are $C^1$ on $[0, T]$.
- `bilinear_generator_le_neg_mul_of_exp_decay`, `bilinear_generator_nonpos_of_contraction`:
  infinitesimal dissipation bounds for symmetric continuous bilinear forms under exponential decay
  or contraction of $S$.
- `IsNonautonomousClassicalSolution.hasDerivWithinAt_half_bilinear`,
  `IsNonautonomousClassicalSolution.half_bilinear_sub_le_integral_of_exp_decay`: energy
  differentiation and integrated dissipation inequality for classical solutions.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

/-! ### Private analytic helpers -/

private lemma hasDerivWithinAt_half_bilinear_aux {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (Q : X →L[ℝ] X →L[ℝ] ℝ) (hQ : ∀ x y, Q x y = Q y x) {u : ℝ → X} {u' : X}
    {s : Set ℝ} {t : ℝ} (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun r ↦ (1 / 2 : ℝ) * Q (u r) (u r)) (Q u' (u t)) s t := by
  have hQ_u : HasDerivWithinAt (fun r ↦ Q (u r)) (Q u') s t :=
    Q.hasFDerivAt.comp_hasDerivWithinAt t hu
  convert (hQ_u.clm_apply hu).const_mul (1 / 2 : ℝ) using 1
  rw [hQ (u t) u']; ring

private lemma integral_gronwall_of_continuousOn {T C L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 T))
    (hle : ∀ t ∈ Icc 0 T, φ t ≤ C + L * ∫ s in (0 : ℝ)..t, φ s) :
    ∀ t ∈ Icc 0 T, φ t ≤ C * Real.exp (L * t) := by
  set g : ℝ → ℝ := fun r ↦ C + L * ∫ s in (0 : ℝ)..r, φ s
  set h : ℝ → ℝ := fun r ↦ Real.exp (-L * r) * g r
  have hprim_cont : ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..x, φ s) (Icc 0 T) :=
    uIcc_of_le hT ▸ intervalIntegral.continuousOn_primitive_interval
      (uIcc_of_le hT ▸ hφ.integrableOn_compact isCompact_Icc)
  have hh_cont : ContinuousOn h (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_const.add (continuousOn_const.mul hprim_cont))
  have hh_deriv : ∀ r ∈ interior (Icc 0 T),
      HasDerivWithinAt h (Real.exp (-L * r) * (L * (φ r - g r))) (interior (Icc 0 T)) r := by
    intro r hr; rw [interior_Icc] at hr
    have hr_mem : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.le⟩
    have hprim : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, φ s) (φ r) r :=
      intervalIntegral.integral_hasDerivAt_right
        (uIcc_of_le hr_mem.1 ▸ hφ.mono (Icc_subset_Icc_right hr_mem.2)).intervalIntegrable
        ((hφ.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
        ((hφ r hr_mem).continuousAt (Icc_mem_nhds hr.1 hr.2))
    have hexp_d : HasDerivAt (fun x ↦ Real.exp (-L * x)) (Real.exp (-L * r) * (-L)) r := by
      simpa only [mul_one] using ((hasDerivAt_id' r).const_mul (-L)).exp
    convert (hexp_d.mul ((hprim.const_mul L).const_add C)).hasDerivWithinAt
      (s := interior (Icc 0 T)) using 1; ring
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hh_cont hh_deriv
    (fun r hr ↦ by
      rw [interior_Icc] at hr
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
        (mul_nonpos_of_nonneg_of_nonpos hL (sub_nonpos.mpr (hle r ⟨hr.1.le, hr.2.le⟩))))
  intro t ht
  have hht : h t ≤ C := by
    simpa only [h, g, mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same, add_zero]
      using hanti (left_mem_Icc.mpr hT) ht ht.1
  have hgt : g t ≤ C * Real.exp (L * t) := by
    calc g t = Real.exp (L * t) * h t := by
          simp only [h, ← mul_assoc, ← Real.exp_add, show L * t + -L * t = 0 by ring,
            Real.exp_zero, one_mul]
      _ ≤ Real.exp (L * t) * C := mul_le_mul_of_nonneg_left hht (Real.exp_pos _).le
      _ = C * Real.exp (L * t) := mul_comm _ _
  exact (hle t ht).trans hgt

private lemma integral_pow_div_factorial_bound (a : ℝ) (k : ℕ) :
    ∫ s in (0 : ℝ)..a, s ^ k / (k.factorial : ℝ) = a ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp

private def clampIcc {T : ℝ} (hT : 0 ≤ T) (r : ℝ) : Icc (0 : ℝ) T :=
  ⟨max 0 (min r T), le_max_left _ _, max_le hT (min_le_right _ _)⟩

private lemma continuous_clampIcc {T : ℝ} (hT : 0 ≤ T) : Continuous (clampIcc hT) :=
  Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _

private lemma clampIcc_of_mem {T : ℝ} (hT : 0 ≤ T) {r : ℝ} (hr : r ∈ Icc 0 T) :
    (clampIcc hT r : ℝ) = r := by
  simp only [clampIcc, min_eq_left hr.2, max_eq_right hr.1]

private lemma continuousOn_duhamel_Icc {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (S : StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 ≤ T) {f : ℝ → X}
    (hf : ContinuousOn f (Icc 0 T)) (u₀ : X) :
    ContinuousOn
      (fun t ↦ S.realOperator t u₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (f s))
      (Icc 0 T) := by
  let fext : ℝ → X := fun s ↦ f (min s T)
  have hfext : ContinuousOn fext (Ici 0) :=
    hf.comp (continuous_id.min continuous_const).continuousOn
      fun s hs ↦ ⟨le_min hs hT, min_le_right s T⟩
  refine ((S.continuousOn_duhamel hfext u₀).mono Icc_subset_Ici_self).congr fun t ht ↦ ?_
  rw [S.duhamel_eq_add_intervalIntegral fext u₀ ht.1]; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs; simp only [fext, min_eq_left (hs.2.trans ht.2)]

private lemma exists_duhamel_volterra_fixedPoint {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : StronglyContinuousSemigroup X)
    {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (z₀ : X) (F : (ℝ → X) → ℝ → X)
    (hF_cont : ∀ u : ℝ → X, Continuous u → ContinuousOn (F u) (Icc 0 T))
    (hF_step : ∀ (u v : ℝ → X) (K : ℝ) (k : ℕ), Continuous u → Continuous v → 0 ≤ K →
      (∀ s ∈ Icc 0 T, ‖u s - v s‖ ≤ K * s ^ k / (k.factorial : ℝ)) →
      ∀ s ∈ Icc 0 T, ‖F u s - F v s‖ ≤ L * K * s ^ k / (k.factorial : ℝ)) :
    ∃ u : ℝ → X, Continuous u ∧ ∀ t ∈ Icc 0 T,
      u t = S.realOperator t z₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F u s) := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  set M_S : ℝ := M * Real.exp (max ω 0 * T)
  have hM_nn : 0 ≤ M := zero_le_one.trans hb.one_le
  have hMS_nn : 0 ≤ M_S := by positivity
  let ext : C(Icc (0 : ℝ) T, X) → ℝ → X := fun f r ↦ f (clampIcc hT r)
  have hext_cont : ∀ f : C(Icc (0 : ℝ) T, X), Continuous (ext f) := fun f ↦
    f.continuous.comp (continuous_clampIcc hT)
  let Φ : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X) := fun f ↦
    ⟨fun t ↦ S.realOperator t.1 z₀ + ∫ s in (0 : ℝ)..t.1, S.realOperator (t.1 - s) (F (ext f) s),
      (S.continuousOn_duhamel_Icc hT (hF_cont _ (hext_cont f)) z₀).domRestrict⟩
  set C : ℝ := M_S * L
  have hC : 0 ≤ C := by positivity
  have hiter : ∀ (n : ℕ) (f₁ f₂ : C(Icc (0 : ℝ) T, X)) (t : Icc (0 : ℝ) T),
      ‖Φ^[n] f₁ t - Φ^[n] f₂ t‖ ≤ C ^ n * dist f₁ f₂ * t.1 ^ n / (n.factorial : ℝ) := by
    intro n; induction n with
    | zero =>
      intro f₁ f₂ t
      simpa only [Function.iterate_zero_apply, pow_zero, one_mul, mul_one, Nat.factorial_zero,
        Nat.cast_one, div_one, ← dist_eq_norm] using ContinuousMap.dist_apply_le_dist t
    | succ n ih =>
      intro f₁ f₂ t
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      set g₁ := Φ^[n] f₁; set g₂ := Φ^[n] f₂
      have hi : ∀ g : C(Icc (0 : ℝ) T, X),
          IntervalIntegrable (fun s ↦ S.realOperator (t.1 - s) (F (ext g) s)) volume 0 t.1 :=
        fun g ↦ (uIcc_of_le t.2.1 ▸ S.continuousOn_realOperator_apply
          (continuousOn_const.sub continuousOn_id)
          ((hF_cont _ (hext_cont g)).mono (Icc_subset_Icc_right t.2.2))).intervalIntegrable
      have hdiff : Φ g₁ t - Φ g₂ t =
          ∫ s in (0 : ℝ)..t.1, S.realOperator (t.1 - s) (F (ext g₁) s - F (ext g₂) s) := by
        change (S.realOperator t.1 z₀ + _) - (S.realOperator t.1 z₀ + _) = _
        rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hi g₁) (hi g₂)]
        exact intervalIntegral.integral_congr fun s _ ↦ by rw [← _root_.map_sub]
      have hbd : ∀ s ∈ Icc 0 T,
          ‖ext g₁ s - ext g₂ s‖ ≤ C ^ n * dist f₁ f₂ * s ^ n / (n.factorial : ℝ) := fun s hs ↦ by
        simpa only [ext, clampIcc_of_mem hT hs] using ih f₁ f₂ (clampIcc hT s)
      have hFbd := hF_step (ext g₁) (ext g₂) (C ^ n * dist f₁ f₂) n (hext_cont g₁) (hext_cont g₂)
        (by positivity) hbd
      have hrhs_int : IntervalIntegrable
          (fun s ↦ C ^ (n + 1) * dist f₁ f₂ * (s ^ n / (n.factorial : ℝ))) volume 0 t.1 :=
        Continuous.intervalIntegrable (by fun_prop) 0 t.1
      rw [hdiff]
      refine (intervalIntegral.norm_integral_le_of_norm_le t.2.1
        (Eventually.of_forall fun s hs ↦ ?_) hrhs_int).trans ?_
      · have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans t.2.2⟩
        have hS_le : ‖S.realOperator (t.1 - s)‖ ≤ M_S :=
          hb.norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.mpr hs.2) (by linarith [hs.1, t.2.2])
        exact ((S.realOperator _).le_opNorm _).trans
          ((mul_le_mul hS_le (hFbd s hsT) (norm_nonneg _) hMS_nn).trans_eq
            (by simp only [C, pow_succ']; ring))
      · rw [intervalIntegral.integral_const_mul, integral_pow_div_factorial_bound t.1 n]
        exact le_of_eq (by ring)
  have hdist : ∀ (n : ℕ) (f₁ f₂ : C(Icc (0 : ℝ) T, X)),
      dist (Φ^[n] f₁) (Φ^[n] f₂) ≤ (C * T) ^ n / (n.factorial : ℝ) * dist f₁ f₂ := by
    intro n f₁ f₂; rw [ContinuousMap.dist_le (by positivity)]; intro t; rw [dist_eq_norm]
    refine (hiter n f₁ f₂ t).trans ?_
    have ht_pow : t.1 ^ n ≤ T ^ n := pow_le_pow_left₀ t.2.1 t.2.2 n
    have hmul : C ^ n * dist f₁ f₂ * t.1 ^ n / (n.factorial : ℝ) ≤
        C ^ n * dist f₁ f₂ * T ^ n / (n.factorial : ℝ) := by gcongr
    exact hmul.trans_eq (by rw [mul_pow]; ring)
  obtain ⟨n, hn⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop (C * T)).eventually
    (gt_mem_nhds zero_lt_one)).exists
  let K : ℝ≥0 := ⟨(C * T) ^ n / (n.factorial : ℝ), by positivity⟩
  have hcontr : ContractingWith K Φ^[n] :=
    ⟨hn, LipschitzWith.of_dist_le_mul fun u v ↦ hdist n u v⟩
  have : Nonempty C(Icc (0 : ℝ) T, X) := ⟨ContinuousMap.const _ 0⟩
  have : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let u_c : C(Icc (0 : ℝ) T, X) := hcontr.fixedPoint Φ^[n]
  have hfix : Φ u_c = u_c := hcontr.isFixedPt_fixedPoint_iterate
  refine ⟨ext u_c, hext_cont u_c, fun t ht ↦ ?_⟩
  have hpt : u_c ⟨t, ht⟩ = S.realOperator t z₀ +
      ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F (ext u_c) s) :=
    congrArg (fun f : C(Icc (0 : ℝ) T, X) ↦ f ⟨t, ht⟩) hfix.symm
  have hcl : clampIcc hT t = ⟨t, ht⟩ := Subtype.ext (clampIcc_of_mem hT ht)
  simpa only [ext, hcl] using hpt

/-! ### Non-autonomous classical solutions -/

section NormedSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A classical solution on $[0, T]$ ($T \ge 0$) of the non-autonomous bounded perturbation
equation $u'(t) = A u(t) + B(t) u(t) + h(t)$, $u(0) = u_0$, where $A$ is the infinitesimal
generator of a strongly continuous semigroup $S$: $u(0) = u_0$ and $u$ admits a continuous
derivative $u'$ within $[0, T]$ such that for every $t \in [0, T]$, $u(t) \in D(A)$ and
$u'(t) = A u(t) + B(t) u(t) + h(t)$. -/
def IsNonautonomousClassicalSolution (S : StronglyContinuousSemigroup X)
    (B : ℝ → X →L[ℝ] X) (h : ℝ → X) (u₀ : X) (T : ℝ) (u : ℝ → X) : Prop :=
  0 ≤ T ∧ u 0 = u₀ ∧ ∃ u' : ℝ → X, ContinuousOn u' (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T, ∃ ht : u t ∈ S.domain,
      HasDerivWithinAt u (u' t) (Set.Icc 0 T) t ∧
      u' t = S.generator ⟨u t, by rw [S.generator_domain]; exact ht⟩ + B t (u t) + h t

/-- Definitional equality unfolding `IsNonautonomousClassicalSolution`. -/
theorem isNonautonomousClassicalSolution_def (S : StronglyContinuousSemigroup X)
    (B : ℝ → X →L[ℝ] X) (h : ℝ → X) (u₀ : X) (T : ℝ) (u : ℝ → X) :
    S.IsNonautonomousClassicalSolution B h u₀ T u =
      (0 ≤ T ∧ u 0 = u₀ ∧ ∃ u' : ℝ → X, ContinuousOn u' (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T, ∃ ht : u t ∈ S.domain,
          HasDerivWithinAt u (u' t) (Set.Icc 0 T) t ∧
          u' t = S.generator ⟨u t, by rw [S.generator_domain]; exact ht⟩ + B t (u t) + h t) := by
  rw [IsNonautonomousClassicalSolution]

/-- Logical characterization of `IsNonautonomousClassicalSolution`. -/
@[simp, grind =]
theorem isNonautonomousClassicalSolution_iff {S : StronglyContinuousSemigroup X}
    {B : ℝ → X →L[ℝ] X} {h : ℝ → X} {u₀ : X} {T : ℝ} {u : ℝ → X} :
    S.IsNonautonomousClassicalSolution B h u₀ T u ↔
      0 ≤ T ∧ u 0 = u₀ ∧ ∃ u' : ℝ → X, ContinuousOn u' (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T, ∃ ht : u t ∈ S.domain,
          HasDerivWithinAt u (u' t) (Set.Icc 0 T) t ∧
          u' t = S.generator ⟨u t, by rw [S.generator_domain]; exact ht⟩ + B t (u t) + h t :=
  Iff.rfl

/-- Any non-autonomous classical solution on $[0, T]$ has non-negative time horizon $0 \le T$. -/
theorem IsNonautonomousClassicalSolution.nonneg_time {S : StronglyContinuousSemigroup X}
    {B : ℝ → X →L[ℝ] X} {h : ℝ → X} {u₀ : X} {T : ℝ} {u : ℝ → X}
    (hu : S.IsNonautonomousClassicalSolution B h u₀ T u) : 0 ≤ T := hu.1

/-- Any non-autonomous classical solution with initial datum $u_0$ satisfies $u(0) = u_0$. -/
theorem IsNonautonomousClassicalSolution.apply_zero {S : StronglyContinuousSemigroup X}
    {B : ℝ → X →L[ℝ] X} {h : ℝ → X} {u₀ : X} {T : ℝ} {u : ℝ → X}
    (hu : S.IsNonautonomousClassicalSolution B h u₀ T u) : u 0 = u₀ := hu.2.1

/-- Every value $u(t)$ ($t \in [0, T]$) of a non-autonomous classical solution lies in
`S.domain`. -/
theorem IsNonautonomousClassicalSolution.mem_domain {S : StronglyContinuousSemigroup X}
    {B : ℝ → X →L[ℝ] X} {h : ℝ → X} {u₀ : X} {T : ℝ} {u : ℝ → X}
    (hu : S.IsNonautonomousClassicalSolution B h u₀ T u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u t ∈ S.domain := (hu.2.2.choose_spec.2 t ht).choose

/-- At every $t \in [0, T]$, a non-autonomous classical solution has derivative within $[0, T]$
equal to $A u(t) + B(t) u(t) + h(t)$. -/
theorem IsNonautonomousClassicalSolution.hasDerivWithinAt {S : StronglyContinuousSemigroup X}
    {B : ℝ → X →L[ℝ] X} {h : ℝ → X} {u₀ : X} {T : ℝ} {u : ℝ → X}
    (hu : S.IsNonautonomousClassicalSolution B h u₀ T u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt u
      (S.generator ⟨u t, by rw [S.generator_domain]; exact hu.mem_domain ht⟩ + B t (u t) + h t)
      (Set.Icc 0 T) t := by
  obtain ⟨_, hd, heq⟩ := hu.2.2.choose_spec.2 t ht; rwa [heq] at hd

/-- Every non-autonomous classical solution on $[0, T]$ is continuous on $[0, T]$. -/
theorem IsNonautonomousClassicalSolution.continuousOn {S : StronglyContinuousSemigroup X}
    {B : ℝ → X →L[ℝ] X} {h : ℝ → X} {u₀ : X} {T : ℝ} {u : ℝ → X}
    (hu : S.IsNonautonomousClassicalSolution B h u₀ T u) : ContinuousOn u (Set.Icc 0 T) :=
  fun _ ht ↦ (hu.hasDerivWithinAt ht).continuousWithinAt

/-- When $B$ and $h$ are continuous on $[0, T]$, the generator image $t \mapsto A u(t)$ of a
non-autonomous classical solution is continuous on $[0, T]$. -/
theorem IsNonautonomousClassicalSolution.continuousOn_generator_apply
    {S : StronglyContinuousSemigroup X} {B : ℝ → X →L[ℝ] X} {h : ℝ → X} {u₀ : X} {T : ℝ}
    {u : ℝ → X} (hu : S.IsNonautonomousClassicalSolution B h u₀ T u)
    (hB : ContinuousOn B (Set.Icc 0 T)) (hh : ContinuousOn h (Set.Icc 0 T)) :
    Continuous fun t : Set.Icc 0 T ↦
      S.generator ⟨u t.1, by rw [S.generator_domain]; exact hu.mem_domain t.2⟩ := by
  have hu_cont := hu.continuousOn
  obtain ⟨_, _, u', hu'_cont, hderiv⟩ := hu
  refine ((hu'_cont.sub (hB.clm_apply hu_cont)).sub hh).domRestrict.congr fun t ↦ ?_
  obtain ⟨_, _, heq⟩ := hderiv t.1 t.2
  simp only [Set.domRestrict_apply, Pi.sub_apply, heq]; abel

/-- Congruence of `IsNonautonomousClassicalSolution` under agreement of $B$, $h$, and $u$ on
$[0, T]$. -/
theorem IsNonautonomousClassicalSolution.congr {S : StronglyContinuousSemigroup X}
    {B₁ B₂ : ℝ → X →L[ℝ] X} {h₁ h₂ : ℝ → X} {u₀ : X} {T : ℝ} {u₁ u₂ : ℝ → X}
    (hu : S.IsNonautonomousClassicalSolution B₁ h₁ u₀ T u₁)
    (hB : Set.EqOn B₁ B₂ (Set.Icc 0 T)) (hh : Set.EqOn h₁ h₂ (Set.Icc 0 T))
    (hu_eq : Set.EqOn u₁ u₂ (Set.Icc 0 T)) :
    S.IsNonautonomousClassicalSolution B₂ h₂ u₀ T u₂ := by
  obtain ⟨hT, h0, u', hu'_cont, hderiv⟩ := hu
  refine ⟨hT, (hu_eq (left_mem_Icc.mpr hT)).symm.trans h0, u', hu'_cont, fun t ht ↦ ?_⟩
  obtain ⟨hut, hd, heq⟩ := hderiv t ht
  refine ⟨hu_eq ht ▸ hut, hd.congr (fun s hs ↦ (hu_eq hs).symm) (hu_eq ht).symm, ?_⟩
  have hgen : S.generator ⟨u₁ t, by rw [S.generator_domain]; exact hut⟩ =
      S.generator ⟨u₂ t, by rw [S.generator_domain]; exact hu_eq ht ▸ hut⟩ :=
    congrArg S.generator (Subtype.ext (hu_eq ht))
  rw [heq, hgen, hB ht, hh ht, congrArg (B₂ t) (hu_eq ht)]

/-! ### Weighted bilinear dissipation, classical energy, and Grönwall stability -/

/-- Infinitesimal exponential dissipation for a symmetric continuous bilinear form $Q$: if
$Q(S(t) x, S(t) x) \le e^{-2 \alpha t} Q(x, x)$ for all $t \ge 0$ and $x \in X$, then
$Q(A x, x) \le -\alpha Q(x, x)$ for every $x \in D(A)$. -/
theorem bilinear_generator_le_neg_mul_of_exp_decay (S : StronglyContinuousSemigroup X)
    (Q : X →L[ℝ] X →L[ℝ] ℝ) (hQ : ∀ x y, Q x y = Q y x) (α : ℝ)
    (hdecay : ∀ t : ℝ, 0 ≤ t → ∀ x : X,
      Q (S.realOperator t x) (S.realOperator t x) ≤ Real.exp (-2 * α * t) * Q x x)
    {x : X} (hx : x ∈ S.domain) :
    Q (S.generator ⟨x, by rw [S.generator_domain]; exact hx⟩) x ≤ -α * Q x x := by
  have hhalf := hasDerivWithinAt_half_bilinear_aux Q hQ
    (S.realOperator_hasDerivWithinAt_zero ⟨x, hx⟩)
  rw [S.realOperator_zero_apply, hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hhalf
  unfold slope at hhalf
  have hφ_slope : Tendsto (fun t ↦ (1 / t) * ((1 / 2 : ℝ) *
        Q (S.realOperator t x) (S.realOperator t x) - (1 / 2 : ℝ) * Q x x))
      (𝓝[>] 0) (𝓝 (Q (S.generator ⟨x, by rw [S.generator_domain]; exact hx⟩) x)) := by
    simpa [one_div, S.realOperator_zero_apply] using hhalf
  have hexp_d : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * (Real.exp (-2 * α * t) * Q x x))
      (-α * Q x x) 0 := by
    have h1 : HasDerivAt (fun t ↦ Real.exp (-2 * α * t)) (-2 * α) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-2 * α)).exp
    convert ((h1.mul_const (Q x x)).const_mul (1 / 2 : ℝ)) using 1; ring
  have hrhs_slope : Tendsto (fun t ↦ (1 / t) * ((1 / 2 : ℝ) *
        (Real.exp (-2 * α * t) * Q x x) - (1 / 2 : ℝ) * Q x x))
      (𝓝[>] 0) (𝓝 (-α * Q x x)) := by
    have h := hexp_d.hasDerivWithinAt (s := Ici 0)
    rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at h
    unfold slope at h; simpa [one_div] using h
  refine le_of_tendsto_of_tendsto hφ_slope hrhs_slope ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact mul_le_mul_of_nonneg_left (by linarith [hdecay t ht.le x]) (by positivity)

/-- Infinitesimal dissipativity for a symmetric continuous bilinear form $Q$: if $S$ is
$Q$-contractive ($Q(S(t) x, S(t) x) \le Q(x, x)$ for all $t \ge 0$), then $Q(A x, x) \le 0$ for
every $x \in D(A)$. -/
theorem bilinear_generator_nonpos_of_contraction (S : StronglyContinuousSemigroup X)
    (Q : X →L[ℝ] X →L[ℝ] ℝ) (hQ : ∀ x y, Q x y = Q y x)
    (hcontr : ∀ t : ℝ, 0 ≤ t → ∀ x : X,
      Q (S.realOperator t x) (S.realOperator t x) ≤ Q x x)
    {x : X} (hx : x ∈ S.domain) :
    Q (S.generator ⟨x, by rw [S.generator_domain]; exact hx⟩) x ≤ 0 := by
  simpa only [neg_zero, zero_mul] using
    S.bilinear_generator_le_neg_mul_of_exp_decay Q hQ 0 (by simpa using hcontr) hx

/-- Energy differentiation along a non-autonomous classical solution for a symmetric continuous
bilinear form $Q$: $\frac{d}{dt}\bigl(\tfrac{1}{2} Q(u(t), u(t))\bigr) =
Q(A u(t) + B(t) u(t) + h(t), u(t))$ within $[0, T]$. -/
theorem IsNonautonomousClassicalSolution.hasDerivWithinAt_half_bilinear
    {S : StronglyContinuousSemigroup X} {B : ℝ → X →L[ℝ] X} {h : ℝ → X} {u₀ : X} {T : ℝ}
    {u : ℝ → X} (hu : S.IsNonautonomousClassicalSolution B h u₀ T u)
    (Q : X →L[ℝ] X →L[ℝ] ℝ) (hQ : ∀ x y, Q x y = Q y x) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun r ↦ (1 / 2 : ℝ) * Q (u r) (u r))
      (Q (S.generator ⟨u t, by rw [S.generator_domain]; exact hu.mem_domain ht⟩ +
        B t (u t) + h t) (u t)) (Set.Icc 0 T) t :=
  hasDerivWithinAt_half_bilinear_aux Q hQ (hu.hasDerivWithinAt ht)

/-- Integrated energy-dissipation inequality for a non-autonomous classical solution under
$Q$-exponential decay of $S$:
$\tfrac{1}{2} Q(u(t), u(t)) - \tfrac{1}{2} Q(u_0, u_0) \le
\int_0^t \bigl(-\alpha Q(u(s), u(s)) + Q(B(s) u(s) + h(s), u(s))\bigr)\,ds$. -/
theorem IsNonautonomousClassicalSolution.half_bilinear_sub_le_integral_of_exp_decay
    {S : StronglyContinuousSemigroup X} {B : ℝ → X →L[ℝ] X} {h : ℝ → X} {u₀ : X} {T : ℝ}
    {u : ℝ → X} (hu : S.IsNonautonomousClassicalSolution B h u₀ T u)
    (hB : ContinuousOn B (Set.Icc 0 T)) (hh : ContinuousOn h (Set.Icc 0 T))
    (Q : X →L[ℝ] X →L[ℝ] ℝ) (hQ : ∀ x y, Q x y = Q y x) (α : ℝ)
    (hdecay : ∀ r : ℝ, 0 ≤ r → ∀ x : X,
      Q (S.realOperator r x) (S.realOperator r x) ≤ Real.exp (-2 * α * r) * Q x x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (1 / 2 : ℝ) * Q (u t) (u t) - (1 / 2 : ℝ) * Q u₀ u₀ ≤
      ∫ s in (0 : ℝ)..t, (-α * Q (u s) (u s) + Q (B s (u s) + h s) (u s)) := by
  have hu_cont := hu.continuousOn
  obtain ⟨_, h0, u', hu'_cont, hderiv⟩ := hu
  let E : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * Q (u r) (u r)
  let E' : ℝ → ℝ := fun r ↦ Q (u' r) (u r)
  have hE_cont : ContinuousOn E (Icc 0 t) :=
    (continuousOn_const.mul ((Q.continuous.comp_continuousOn hu_cont).clm_apply hu_cont)).mono
      (Icc_subset_Icc_right ht.2)
  have hE'_cont : ContinuousOn E' (Icc 0 t) :=
    ((Q.continuous.comp_continuousOn hu'_cont).clm_apply hu_cont).mono (Icc_subset_Icc_right ht.2)
  have hE_deriv : ∀ r ∈ Ioo 0 t, HasDerivWithinAt E (E' r) (Ioi r) r := fun r hr ↦ by
    obtain ⟨_, hd, _⟩ := hderiv r ⟨hr.1.le, hr.2.le.trans ht.2⟩
    have hnhds : Icc 0 T ∈ 𝓝[>] r := mem_nhdsWithin.mpr ⟨Iio t, isOpen_Iio, hr.2,
      fun s hs ↦ ⟨hr.1.le.trans hs.2.le, hs.1.le.trans ht.2⟩⟩
    exact hasDerivWithinAt_half_bilinear_aux Q hQ (hd.mono_of_mem_nhdsWithin hnhds)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hE_cont hE_deriv
    (uIcc_of_le ht.1 ▸ hE'_cont).intervalIntegrable
  have hrhs_cont : ContinuousOn (fun s ↦ -α * Q (u s) (u s) + Q (B s (u s) + h s) (u s))
      (Icc 0 t) :=
    ((continuousOn_const.mul ((Q.continuous.comp_continuousOn hu_cont).clm_apply hu_cont)).add
      ((Q.continuous.comp_continuousOn ((hB.clm_apply hu_cont).add hh)).clm_apply hu_cont)).mono
      (Icc_subset_Icc_right ht.2)
  rw [show (1 / 2 : ℝ) * Q (u t) (u t) - (1 / 2 : ℝ) * Q u₀ u₀ = E t - E 0 by simp [E, h0], ← hftc]
  refine intervalIntegral.integral_mono_on ht.1 (uIcc_of_le ht.1 ▸ hE'_cont).intervalIntegrable
    (uIcc_of_le ht.1 ▸ hrhs_cont).intervalIntegrable fun s hs ↦ ?_
  obtain ⟨hdom, _, heq⟩ := hderiv s ⟨hs.1, hs.2.trans ht.2⟩
  have hgen := S.bilinear_generator_le_neg_mul_of_exp_decay Q hQ α hdecay hdom
  have hsplit : E' s = Q (S.generator ⟨u s, by rw [S.generator_domain]; exact hdom⟩) (u s) +
      Q (B s (u s) + h s) (u s) := by
    simp only [E', heq, add_assoc, _root_.map_add, add_apply]
  linarith

/-- Quantitative Grönwall continuous-dependence estimate for non-autonomous mild solutions: given a
growth bound `S.HasGrowthBound ω M`, two mild solutions `u₁`, `u₂` on $[0, T]$, a uniform bound
$\|B_1(t)\| \le K_B$, and a residual bound $\|(B_1(t) - B_2(t)) u_2(t) + (h_1(t) - h_2(t))\| \le
\delta$ on $[0, T]$, every $t \in [0, T]$ satisfies
$\|u_1(t) - u_2(t)\| \le M_T (\|u_{0,1} - u_{0,2}\| + T \delta) e^{M_T K_B t}$
where $M_T = M e^{\max(\omega, 0) T}$. -/
theorem norm_sub_isMildSolution_le (S : StronglyContinuousSemigroup X)
    {ω M K_B δ T : ℝ} {B₁ B₂ : ℝ → X →L[ℝ] X} {h₁ h₂ : ℝ → X} {u₀₁ u₀₂ : X} {u₁ u₂ : ℝ → X}
    (hb : S.HasGrowthBound ω M)
    (hu₁ : S.IsMildSolution (fun t y ↦ B₁ t y + h₁ t) u₀₁ T u₁)
    (hu₂ : S.IsMildSolution (fun t y ↦ B₂ t y + h₂ t) u₀₂ T u₂)
    (hB₁ : ∀ t ∈ Set.Icc 0 T, ‖B₁ t‖ ≤ K_B)
    (hδ : ∀ t ∈ Set.Icc 0 T, ‖(B₁ t - B₂ t) (u₂ t) + (h₁ t - h₂ t)‖ ≤ δ) :
    ∀ t ∈ Set.Icc 0 T, ‖u₁ t - u₂ t‖ ≤
      M * Real.exp (max ω 0 * T) * (‖u₀₁ - u₀₂‖ + T * δ) *
        Real.exp (M * Real.exp (max ω 0 * T) * K_B * t) := by
  have hT : 0 ≤ T := hu₁.nonneg_time
  have hK_B : 0 ≤ K_B := (norm_nonneg _).trans (hB₁ 0 (left_mem_Icc.mpr hT))
  have hδ_nn : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 (left_mem_Icc.mpr hT))
  have hM_nn : 0 ≤ M := zero_le_one.trans hb.one_le
  set M_T : ℝ := M * Real.exp (max ω 0 * T)
  have hMT_nn : 0 ≤ M_T := by positivity
  refine integral_gronwall_of_continuousOn hT (by positivity)
    (hu₁.continuousOn.sub hu₂.continuousOn).norm fun t ht ↦ ?_
  have hdiff : u₁ t - u₂ t = S.realOperator t (u₀₁ - u₀₂) +
      ∫ s in (0 : ℝ)..t, S.realOperator (t - s)
        (B₁ s (u₁ s - u₂ s) + ((B₁ s - B₂ s) (u₂ s) + (h₁ s - h₂ s))) := by
    rw [hu₁.duhamel_eq ht, hu₂.duhamel_eq ht, _root_.map_sub]
    have hsub := intervalIntegral.integral_sub (hu₁.intervalIntegrable ht)
      (hu₂.intervalIntegrable ht)
    have hcongr : ∫ s in (0 : ℝ)..t,
        (S.realOperator (t - s) (B₁ s (u₁ s) + h₁ s) -
          S.realOperator (t - s) (B₂ s (u₂ s) + h₂ s)) =
        ∫ s in (0 : ℝ)..t, S.realOperator (t - s)
          (B₁ s (u₁ s - u₂ s) + ((B₁ s - B₂ s) (u₂ s) + (h₁ s - h₂ s))) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [← _root_.map_sub]; congr 1; simp only [_root_.map_sub, sub_apply]; abel
    rw [← hcongr, hsub]; abel
  have hterm1 : ‖S.realOperator t (u₀₁ - u₀₂)‖ ≤ M_T * ‖u₀₁ - u₀₂‖ :=
    ((S.realOperator t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hb.norm_le_mul_exp_max_zero_mul_of_le ht.1 ht.2) (norm_nonneg _))
  have hnorm_int : IntervalIntegrable (fun s ↦ ‖u₁ s - u₂ s‖) volume 0 t :=
    (uIcc_of_le ht.1 ▸ ((hu₁.continuousOn.sub hu₂.continuousOn).norm.mono
      (Icc_subset_Icc_right ht.2))).intervalIntegrable
  have hrhs_int : IntervalIntegrable (fun s ↦ M_T * (K_B * ‖u₁ s - u₂ s‖ + δ)) volume 0 t :=
    ((hnorm_int.const_mul K_B).add intervalIntegrable_const).const_mul M_T
  have hterm2 : ‖∫ s in (0 : ℝ)..t, S.realOperator (t - s)
      (B₁ s (u₁ s - u₂ s) + ((B₁ s - B₂ s) (u₂ s) + (h₁ s - h₂ s)))‖ ≤
      ∫ s in (0 : ℝ)..t, M_T * (K_B * ‖u₁ s - u₂ s‖ + δ) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1
      (Eventually.of_forall fun s hs ↦ ?_) hrhs_int
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hS_le : ‖S.realOperator (t - s)‖ ≤ M_T :=
      hb.norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.mpr hs.2) (by linarith [hs.1, ht.2])
    have harg : ‖B₁ s (u₁ s - u₂ s) + ((B₁ s - B₂ s) (u₂ s) + (h₁ s - h₂ s))‖ ≤
        K_B * ‖u₁ s - u₂ s‖ + δ :=
      (norm_add_le _ _).trans (add_le_add
        (((B₁ s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB₁ s hsT) (norm_nonneg _)))
        (hδ s hsT))
    exact ((S.realOperator (t - s)).le_opNorm _).trans
      (mul_le_mul hS_le harg (norm_nonneg _) hMT_nn)
  have hsplit : ∫ s in (0 : ℝ)..t, M_T * (K_B * ‖u₁ s - u₂ s‖ + δ) =
      M_T * K_B * (∫ s in (0 : ℝ)..t, ‖u₁ s - u₂ s‖) + M_T * δ * t := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hnorm_int.const_mul K_B) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  have htT : M_T * δ * t ≤ M_T * δ * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
  rw [hdiff]
  calc ‖S.realOperator t (u₀₁ - u₀₂) + _‖
      ≤ ‖S.realOperator t (u₀₁ - u₀₂)‖ + ‖_‖ := norm_add_le _ _
    _ ≤ M_T * ‖u₀₁ - u₀₂‖ + (M_T * K_B * (∫ s in (0 : ℝ)..t, ‖u₁ s - u₂ s‖) + M_T * δ * t) :=
        add_le_add hterm1 (hterm2.trans_eq hsplit)
    _ ≤ M_T * (‖u₀₁ - u₀₂‖ + T * δ) + M_T * K_B * ∫ s in (0 : ℝ)..t, ‖u₁ s - u₂ s‖ := by linarith

end NormedSpace

/-! ### Classical-to-mild, mild well-posedness, continuous dependence, and classical regularity -/

section CompleteSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Every non-autonomous classical solution on $[0, T]$ with continuous $B$ and $h$ is a Duhamel
mild solution on $[0, T]$. -/
theorem isMildSolution_of_isNonautonomousClassicalSolution (S : StronglyContinuousSemigroup X)
    {B : ℝ → X →L[ℝ] X} {h : ℝ → X} {u₀ : X} {T : ℝ} {u : ℝ → X}
    (hu : S.IsNonautonomousClassicalSolution B h u₀ T u)
    (hB : ContinuousOn B (Set.Icc 0 T)) (hh : ContinuousOn h (Set.Icc 0 T)) :
    S.IsMildSolution (fun t y ↦ B t y + h t) u₀ T u := by
  have hf_cont : ContinuousOn (fun s ↦ B s (u s) + h s) (Icc 0 T) :=
    (hB.clm_apply hu.continuousOn).add hh
  refine S.isMildSolution_of_continuousOn hu.nonneg_time hu.continuousOn hf_cont fun t ht ↦ ?_
  let φ : ℝ → X := fun r ↦ S.realOperator (t - r) (u r)
  let φ' : ℝ → X := fun r ↦ S.realOperator (t - r) (B r (u r) + h r)
  have hφ_cont : ContinuousOn φ (Icc 0 t) :=
    S.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
      (hu.continuousOn.mono (Icc_subset_Icc_right ht.2))
  have hφ'_cont : ContinuousOn φ' (Icc 0 t) :=
    S.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
      (hf_cont.mono (Icc_subset_Icc_right ht.2))
  have hφ_deriv : ∀ s ∈ Ioo 0 t, HasDerivWithinAt φ (φ' s) (Ioi s) s := fun s hs ↦ by
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hdom : u s ∈ S.domain := hu.mem_domain hsT
    set a : X := S.generator ⟨u s, by rw [S.generator_domain]; exact hdom⟩
    have hfull := S.realOperator_hasDerivWithinAt_Ici ⟨u s, hdom⟩ (sub_pos.mpr hs.2).le
    rw [S.realOperator_generator_map ⟨u s, hdom⟩] at hfull
    have hback : HasDerivWithinAt (fun r ↦ S.realOperator (t - r) (u s))
        (-S.realOperator (t - s) a) (Ioi s) s :=
      ((hfull.hasDerivAt (Ici_mem_nhds (sub_pos.mpr hs.2))).comp_const_sub t s).hasDerivWithinAt
    have hnhds : Icc 0 T ∈ 𝓝[>] s := mem_nhdsWithin.mpr ⟨Iio t, isOpen_Iio, hs.2,
      fun r hr ↦ ⟨hs.1.le.trans hr.2.le, hr.1.le.trans ht.2⟩⟩
    have hu_d : HasDerivWithinAt u (a + B s (u s) + h s) (Ioi s) s :=
      (hu.hasDerivWithinAt hsT).mono_of_mem_nhdsWithin hnhds
    rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_eq_left.mpr (by simp)] at hu_d hback ⊢
    have htime : Tendsto (fun r : ℝ ↦ t - r) (𝓝[>] s) (𝓝 (t - s)) :=
      ((continuous_sub_left t).tendsto s).mono_left nhdsWithin_le_nhds
    have hsum := (S.tendsto_realOperator_apply htime hu_d).add hback
    have hval : S.realOperator (t - s) (a + B s (u s) + h s) + -S.realOperator (t - s) a =
        φ' s := by simp only [φ', add_assoc, _root_.map_add]; abel
    rw [hval] at hsum
    refine hsum.congr fun r ↦ ?_
    simp only [φ, slope_def_module, _root_.map_smul, _root_.map_sub, smul_sub]; abel
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hφ_cont hφ_deriv
    (uIcc_of_le ht.1 ▸ hφ'_cont).intervalIntegrable
  simp only [φ, sub_self, sub_zero, S.realOperator_zero_apply, hu.apply_zero] at hftc
  exact eq_add_of_sub_eq' hftc.symm

/-- Existence and uniqueness of mild solutions on $[0, T]$ for non-autonomous bounded perturbations
$u'(t) = A u(t) + B(t) u(t) + h(t)$ with continuous $B$ and $h$, proved via iterated Volterra
contraction on $C([0, T], X)$. -/
theorem existsUnique_isMildSolution_nonautonomous (S : StronglyContinuousSemigroup X)
    {B : ℝ → X →L[ℝ] X} {h : ℝ → X} {T : ℝ} (hT : 0 ≤ T)
    (hB : ContinuousOn B (Set.Icc 0 T)) (hh : ContinuousOn h (Set.Icc 0 T)) (u₀ : X) :
    ∃ u : ℝ → X, S.IsMildSolution (fun t y ↦ B t y + h t) u₀ T u ∧
      ∀ v : ℝ → X, S.IsMildSolution (fun t y ↦ B t y + h t) u₀ T v →
        Set.EqOn v u (Set.Icc 0 T) := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  obtain ⟨M_B0, hMB0⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  set M_B : ℝ := max M_B0 0
  have hMB : ∀ s ∈ Icc 0 T, ‖B s‖ ≤ M_B := fun s hs ↦ (hMB0 s hs).trans (le_max_left _ _)
  obtain ⟨u, hu_cont, hu_eq⟩ := S.exists_duhamel_volterra_fixedPoint hT (le_max_right M_B0 0) u₀
    (fun f s ↦ B s (f s) + h s)
    (fun f hf ↦ (hB.clm_apply hf.continuousOn).add hh)
    (fun f₁ f₂ K k _ _ _ hle s hs ↦ by
      rw [add_sub_add_right_eq_sub, ← _root_.map_sub]
      exact ((B s).le_opNorm _).trans ((mul_le_mul (hMB s hs) (hle s hs) (norm_nonneg _)
        (le_max_right M_B0 0)).trans_eq (by ring)))
  have hu_mild : S.IsMildSolution (fun t y ↦ B t y + h t) u₀ T u :=
    S.isMildSolution_of_continuousOn hT hu_cont.continuousOn
      ((hB.clm_apply hu_cont.continuousOn).add hh) hu_eq
  refine ⟨u, hu_mild, fun v hv t ht ↦ ?_⟩
  have hle := S.norm_sub_isMildSolution_le (δ := 0) hb hv hu_mild hMB
    (fun s _ ↦ by simp only [sub_self, zero_apply, add_zero, norm_zero, le_rfl]) t ht
  simp only [sub_self, norm_zero, mul_zero, add_zero, zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Uniform continuous dependence of mild solutions on $[0, T]$: if initial data $u_{0,i} \to u_0$
and coefficients $(B_i, h_i) \to (B, h)$ uniformly on $[0, T]$, then mild solutions $u_i$
converge uniformly on $[0, T]$ to the mild solution $u$. -/
theorem tendsto_isMildSolution_of_tendsto (S : StronglyContinuousSemigroup X)
    {ι : Type*} {l : Filter ι}
    {B : ℝ → X →L[ℝ] X} {h : ℝ → X} {u₀ : X} {T : ℝ} {u : ℝ → X}
    {B_seq : ι → ℝ → X →L[ℝ] X} {h_seq : ι → ℝ → X} {u₀_seq : ι → X} {u_seq : ι → ℝ → X}
    (hB : ContinuousOn B (Set.Icc 0 T))
    (hu : S.IsMildSolution (fun t y ↦ B t y + h t) u₀ T u)
    (hu_seq : ∀ᶠ i in l,
      S.IsMildSolution (fun t y ↦ B_seq i t y + h_seq i t) (u₀_seq i) T (u_seq i))
    (hu₀_tend : Filter.Tendsto u₀_seq l (𝓝 u₀))
    (hB_tend : TendstoUniformlyOn B_seq B l (Set.Icc 0 T))
    (hh_tend : TendstoUniformlyOn h_seq h l (Set.Icc 0 T)) :
    TendstoUniformlyOn u_seq u l (Set.Icc 0 T) := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  have hT : 0 ≤ T := hu.nonneg_time
  obtain ⟨K_B0, hKB0⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  obtain ⟨R_u0, hRu0⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.continuousOn
  set K_B : ℝ := max K_B0 0 + 1
  set R_u : ℝ := max R_u0 0
  set M_T : ℝ := M * Real.exp (max ω 0 * T)
  set E_T : ℝ := Real.exp (M_T * K_B * T)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hb.one_le
  have hMT_pos : 0 < M_T := by positivity
  have hET_pos : 0 < E_T := Real.exp_pos _
  have hRu_nn : 0 ≤ R_u := le_max_right _ _
  have hKB_nn : 0 ≤ K_B := by positivity
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  set denom : ℝ := M_T * (1 + T * (R_u + 1)) * E_T
  have hdenom_pos : 0 < denom := by positivity
  set η : ℝ := min 1 (ε / (2 * denom))
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  filter_upwards [hu_seq, (Metric.tendsto_nhds.mp hu₀_tend) η hη_pos,
    (Metric.tendstoUniformlyOn_iff.mp hB_tend) η hη_pos,
    (Metric.tendstoUniformlyOn_iff.mp hh_tend) η hη_pos] with i hui hu₀i hBi hhi t ht
  have hBi_bdd : ∀ s ∈ Icc 0 T, ‖B_seq i s‖ ≤ K_B := fun s hs ↦ by
    have hdiff : ‖B_seq i s - B s‖ < η := by rw [← dist_eq_norm, dist_comm]; exact hBi s hs
    have h1 := norm_le_insert' (B_seq i s) (B s)
    have h2 : ‖B s‖ ≤ max K_B0 0 := (hKB0 s hs).trans (le_max_left _ _)
    linarith
  have hδ_bdd : ∀ s ∈ Icc 0 T,
      ‖(B_seq i s - B s) (u s) + (h_seq i s - h s)‖ ≤ η * (R_u + 1) := fun s hs ↦ by
    have h1 : ‖B_seq i s - B s‖ ≤ η := le_of_lt (by rw [← dist_eq_norm, dist_comm]; exact hBi s hs)
    have h2 : ‖h_seq i s - h s‖ ≤ η := le_of_lt (by rw [← dist_eq_norm, dist_comm]; exact hhi s hs)
    have h3 : ‖u s‖ ≤ R_u := (hRu0 s hs).trans (le_max_left _ _)
    have h4 : ‖(B_seq i s - B s) (u s)‖ ≤ η * R_u :=
      ((B_seq i s - B s).le_opNorm _).trans (mul_le_mul h1 h3 (norm_nonneg _) hη_pos.le)
    exact (norm_add_le _ _).trans (by linarith)
  have hgron := S.norm_sub_isMildSolution_le hb hui hu hBi_bdd hδ_bdd t ht
  have hexp_le : Real.exp (M_T * K_B * t) ≤ E_T :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have hu₀_le : ‖u₀_seq i - u₀‖ ≤ η := le_of_lt (by rwa [← dist_eq_norm])
  have hmid : ‖u₀_seq i - u₀‖ + T * (η * (R_u + 1)) ≤ η + T * (η * (R_u + 1)) := by linarith
  have hbound : M_T * (‖u₀_seq i - u₀‖ + T * (η * (R_u + 1))) * Real.exp (M_T * K_B * t) ≤
      η * denom :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hmid hMT_pos.le) hexp_le (Real.exp_nonneg _)
      (by positivity)).trans_eq (by simp only [denom]; ring)
  have hη_denom : η * denom ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hdenom_pos.le).trans_eq (by field_simp)
  rw [dist_comm, dist_eq_norm]; linarith

private lemma integral_duhamel_deriv_eq (S : StronglyContinuousSemigroup X)
    {T : ℝ} (hT : 0 ≤ T) {f f' : ℝ → X} (hf'_cont : ContinuousOn f' (Icc 0 T))
    (hf_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt f (f' s) (Icc 0 T) s)
    {u₀ : X} (hu₀ : u₀ ∈ S.domain) {t : ℝ} (ht : t ∈ Icc 0 T) :
    u₀ + ∫ r in (0 : ℝ)..t,
        (S.realOperator r (S.generator ⟨u₀, by rw [S.generator_domain]; exact hu₀⟩ + f 0) +
          ∫ s in (0 : ℝ)..r, S.realOperator (r - s) (f' s)) =
      S.realOperator t u₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (f s) := by
  set Au₀ : X := S.generator ⟨u₀, by rw [S.generator_domain]; exact hu₀⟩
  have hf_cont : ContinuousOn f (Icc 0 T) := fun s hs ↦ (hf_deriv s hs).continuousWithinAt
  have hftc_orb : ∫ r in (0 : ℝ)..t, S.realOperator r Au₀ = S.realOperator t u₀ - u₀ := by
    simpa only [S.realOperator_zero_apply] using
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
        ht.1 (S.continuous_realOperator_apply u₀).continuousOn
        (fun r hr ↦ (S.realOperator_hasDerivWithinAt_map_generator ⟨u₀, hu₀⟩ hr.1.le).mono
          Ioi_subset_Ici_self)
        ((S.continuous_realOperator_apply Au₀).intervalIntegrable 0 t)
  have hconv_cont : ContinuousOn
      (fun r ↦ ∫ s in (0 : ℝ)..r, S.realOperator (r - s) (f' s)) (Icc 0 T) := by
    simpa only [_root_.map_zero, zero_add] using S.continuousOn_duhamel_Icc hT hf'_cont (0 : X)
  have hsplit_int : ∫ r in (0 : ℝ)..t,
        (S.realOperator r (Au₀ + f 0) + ∫ s in (0 : ℝ)..r, S.realOperator (r - s) (f' s)) =
      (∫ r in (0 : ℝ)..t, S.realOperator r Au₀) + (∫ r in (0 : ℝ)..t, S.realOperator r (f 0)) +
        ∫ r in (0 : ℝ)..t, ∫ s in (0 : ℝ)..r, S.realOperator (r - s) (f' s) := by
    have hi1 : IntervalIntegrable (fun r ↦ S.realOperator r Au₀) volume 0 t :=
      (S.continuous_realOperator_apply Au₀).intervalIntegrable 0 t
    have hi2 : IntervalIntegrable (fun r ↦ S.realOperator r (f 0)) volume 0 t :=
      (S.continuous_realOperator_apply (f 0)).intervalIntegrable 0 t
    have hi3 : IntervalIntegrable (fun r ↦ ∫ s in (0 : ℝ)..r, S.realOperator (r - s) (f' s))
        volume 0 t :=
      (uIcc_of_le ht.1 ▸ hconv_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable
    have heq : (fun r ↦ S.realOperator r (Au₀ + f 0) +
        ∫ s in (0 : ℝ)..r, S.realOperator (r - s) (f' s)) =
        fun r ↦ (S.realOperator r Au₀ + S.realOperator r (f 0)) +
          ∫ s in (0 : ℝ)..r, S.realOperator (r - s) (f' s) := by ext r; rw [_root_.map_add]
    rw [heq, intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
  have hfubini : (∫ r in (0 : ℝ)..t, ∫ s in (0 : ℝ)..r, S.realOperator (r - s) (f' s)) =
      (∫ s in (0 : ℝ)..t, S.realOperator (t - s) (f s)) -
        ∫ r in (0 : ℝ)..t, S.realOperator r (f 0) := by
    rcases ht.1.eq_or_lt with rfl | ht_pos; · simp
    let g : ℝ → X := fun τ ↦ f' (clampIcc hT τ)
    have hg_cont : Continuous g :=
      hf'_cont.comp_continuous (continuous_subtype_val.comp (continuous_clampIcc hT))
        fun τ ↦ (clampIcc hT τ).2
    let K : ℝ → ℝ → X := fun r u ↦ if u < r then S.realOperator u (g (r - u)) else 0
    have hbase_int : IntegrableOn (fun p : ℝ × ℝ ↦ S.realOperator p.2 (g (p.1 - p.2)))
        (Ioc 0 t ×ˢ Ioc 0 t) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact ((S.continuousOn_realOperator_apply continuousOn_snd
        (hg_cont.comp (continuous_fst.sub continuous_snd)).continuousOn).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hK_int : Integrable (Function.uncurry K)
        ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
      rw [Measure.prod_restrict, ← IntegrableOn,
        show Function.uncurry K = {p : ℝ × ℝ | p.2 < p.1}.indicator
          (fun p ↦ S.realOperator p.2 (g (p.1 - p.2))) by ext ⟨r, u⟩; simp [K, indicator_apply],
        IntegrableOn,
        integrable_indicator_iff (isOpen_lt continuous_snd continuous_fst).measurableSet]
      exact hbase_int.integrable.mono_measure Measure.restrict_le_self
    have houter : (∫ r in (0 : ℝ)..t, ∫ s in (0 : ℝ)..r, S.realOperator (r - s) (f' s)) =
        ∫ r in Ioc 0 t, ∫ u in Ioc 0 t, K r u := by
      rw [intervalIntegral.integral_of_le ht.1]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hsub1 : ∫ s in (0 : ℝ)..r, S.realOperator (r - s) (f' s) =
          ∫ u in (0 : ℝ)..r, S.realOperator u (g (r - u)) := by
        have hcomp := intervalIntegral.integral_comp_sub_left
          (fun s ↦ S.realOperator (r - s) (g s)) r (a := 0) (b := r)
        rw [sub_self, sub_zero] at hcomp
        have h1 : ∫ s in (0 : ℝ)..r, S.realOperator (r - s) (f' s) =
            ∫ s in (0 : ℝ)..r, S.realOperator (r - s) (g s) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le hr.1.le] at hs
            simp only [g, clampIcc_of_mem hT ⟨hs.1, hs.2.trans (hr.2.trans ht.2)⟩]
        rw [h1, ← hcomp]
        exact intervalIntegral.integral_congr fun u _ ↦ by rw [sub_sub_cancel]
      rw [hsub1, intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo,
        show (fun u ↦ K r u) = (Iio r).indicator (fun u ↦ S.realOperator u (g (r - u))) from
          funext fun u ↦ by simp [K, indicator_apply],
        integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        show Iio r ∩ Ioc 0 t = Ioo 0 r from Set.ext fun u ↦
          ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.le.trans hr.2⟩⟩]
    have hinner : ∀ u ∈ Ioc 0 t,
        (∫ r in Ioc 0 t, K r u) = S.realOperator u (f (t - u) - f 0) := fun u hu ↦ by
      rw [show (fun r ↦ K r u) = (Ioi u).indicator (fun r ↦ S.realOperator u (g (r - u))) from
          funext fun r ↦ by simp [K, indicator_apply],
        integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        show Ioi u ∩ Ioc 0 t = Ioc u t from Set.ext fun r ↦
          ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hu.1.trans h.1, h.2⟩⟩,
        ← intervalIntegral.integral_of_le hu.2,
        (S.realOperator u).intervalIntegral_comp_comm (f := fun r ↦ g (r - u))
          ((hg_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable u t)]
      congr 1
      have hshift := intervalIntegral.integral_comp_sub_right g u (a := u) (b := t)
      rw [sub_self] at hshift; rw [hshift]
      have htu : t - u ≤ T := by linarith [hu.1, ht.2]
      have h2 : ∫ τ in (0 : ℝ)..(t - u), g τ = ∫ τ in (0 : ℝ)..(t - u), f' τ :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [uIcc_of_le (sub_nonneg.mpr hu.2)] at hτ
          simp only [g, clampIcc_of_mem hT ⟨hτ.1, hτ.2.trans htu⟩]
      rw [h2]
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (sub_nonneg.mpr hu.2)
        (hf_cont.mono (Icc_subset_Icc_right htu)) (fun τ hτ ↦ ?_)
        (uIcc_of_le (sub_nonneg.mpr hu.2) ▸
          hf'_cont.mono (Icc_subset_Icc_right htu)).intervalIntegrable
      have hnhds : Icc 0 T ∈ 𝓝[>] τ := mem_nhdsWithin.mpr ⟨Iio (t - u), isOpen_Iio, hτ.2,
        fun x hx ↦ ⟨hτ.1.le.trans hx.2.le, hx.1.le.trans htu⟩⟩
      exact (hf_deriv τ ⟨hτ.1.le, hτ.2.le.trans htu⟩).mono_of_mem_nhdsWithin hnhds
    have hsw := houter.trans
      ((integral_integral_swap hK_int).trans (setIntegral_congr_fun measurableSet_Ioc hinner))
    rw [hsw, ← intervalIntegral.integral_of_le ht.1]
    have h1 : IntervalIntegrable (fun u ↦ S.realOperator u (f (t - u))) volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ht.1]
      exact S.continuousOn_realOperator_apply continuousOn_id
        (hf_cont.comp (continuousOn_const.sub continuousOn_id)
          fun u hu ↦ ⟨sub_nonneg.mpr hu.2, by linarith [hu.1, ht.2]⟩)
    have h2 : IntervalIntegrable (fun u ↦ S.realOperator u (f 0)) volume 0 t :=
      (S.continuous_realOperator_apply (f 0)).intervalIntegrable 0 t
    rw [show (fun u ↦ S.realOperator u (f (t - u) - f 0)) =
        fun u ↦ S.realOperator u (f (t - u)) - S.realOperator u (f 0) by ext u; rw [_root_.map_sub],
      intervalIntegral.integral_sub h1 h2]
    congr 1
    have hrev := intervalIntegral.integral_comp_sub_left
      (fun s ↦ S.realOperator (t - s) (f s)) t (a := 0) (b := t)
    rw [sub_self, sub_zero] at hrev; rw [← hrev]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [sub_sub_cancel]
  rw [hsplit_int, hftc_orb, hfubini]; abel

private lemma mem_domain_of_isMildSolution_hasDerivWithinAt_lt (S : StronglyContinuousSemigroup X)
    {B : ℝ → X →L[ℝ] X} {h : ℝ → X} {u₀ : X} {T : ℝ} {u v : ℝ → X}
    (hT : 0 ≤ T) (hB_cont : ContinuousOn B (Icc 0 T)) (hh_cont : ContinuousOn h (Icc 0 T))
    (hu : S.IsMildSolution (fun t y ↦ B t y + h t) u₀ T u)
    (hu_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (v t) (Icc 0 T) t) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∃ hdom : u t ∈ S.domain,
      v t = S.generator ⟨u t, by rw [S.generator_domain]; exact hdom⟩ + B t (u t) + h t := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  set M_S : ℝ := M * Real.exp (max ω 0 * T)
  have hM_nn : 0 ≤ M := zero_le_one.trans hb.one_le
  have hMS_nn : 0 ≤ M_S := by positivity
  have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
  have hf_u_cont : ContinuousOn (fun s ↦ B s (u s) + h s) (Icc 0 T) :=
    (hB_cont.clm_apply hu.continuousOn).add hh_cont
  have hslope_u : Tendsto (fun δ : ℝ ↦ (1 / δ) • (u (t + δ) - u t)) (𝓝[>] 0) (𝓝 (v t)) := by
    have hnhds : Icc 0 T ∈ 𝓝[>] t := mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, ht.2,
      fun s hs ↦ ⟨ht.1.trans hs.2.le, hs.1.le⟩⟩
    have hd := (hu_deriv t htT).mono_of_mem_nhdsWithin hnhds
    rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_eq_left.mpr (by simp)] at hd
    have hshift : Tendsto (fun δ : ℝ ↦ t + δ) (𝓝[>] 0) (𝓝[>] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun δ ↦ t + δ)
        (by
          simpa only [add_zero] using
            ((show Continuous fun δ : ℝ ↦ t + δ by fun_prop).tendsto 0).mono_left
              nhdsWithin_le_nhds)
        (by
          filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
          exact lt_add_of_pos_right t hδ)
    simpa [Function.comp_def, slope_def_module, one_div] using hd.comp hshift
  let fext : ℝ → X := fun s ↦ B (clampIcc hT s) (u (clampIcc hT s)) + h (clampIcc hT s)
  have hfext_cont : Continuous fext :=
    hf_u_cont.comp_continuous (continuous_subtype_val.comp (continuous_clampIcc hT))
      fun s ↦ (clampIcc hT s).2
  obtain ⟨M_f0, hMf0⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_u_cont
  set M_f : ℝ := max M_f0 0
  have hMf_bound : ∀ s : ℝ, ‖fext s‖ ≤ M_f := fun s ↦
    (hMf0 _ (clampIcc hT s).2).trans (le_max_left _ _)
  have havg : Tendsto
      (fun δ : ℝ ↦ ∫ θ in (0 : ℝ)..1,
        S.realOperator ((1 - θ) * δ) (B (t + θ * δ) (u (t + θ * δ)) + h (t + θ * δ)))
      (𝓝[>] 0) (𝓝 (B t (u t) + h t)) := by
    have havg_ext : Tendsto
        (fun δ : ℝ ↦ ∫ θ in Ioc (0 : ℝ) 1, S.realOperator ((1 - θ) * δ) (fext (t + θ * δ)))
        (𝓝[>] 0) (𝓝 (∫ _ in Ioc (0 : ℝ) 1, (B t (u t) + h t))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M_S * M_f)
        (Eventually.of_forall fun δ ↦ ?_) ?_ (integrableOn_const (by simp)) ?_
      · exact (S.continuousOn_realOperator_apply
          ((continuous_const.sub continuous_id).mul continuous_const).continuousOn
          (hfext_cont.comp (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
          |>.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with δ hδ
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        have hS_le : ‖S.realOperator ((1 - θ) * δ)‖ ≤ M_S :=
          hb.norm_le_mul_exp_max_zero_mul_of_le (by nlinarith [hθ.2, hδ.1])
            (by nlinarith [hθ.1, hθ.2, hδ.1, hδ.2, ht.1])
        exact ((S.realOperator _).le_opNorm _).trans
          (mul_le_mul hS_le (hMf_bound _) (norm_nonneg _) hMS_nn)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _
        have h1 : Tendsto (fun δ : ℝ ↦ (1 - θ) * δ) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((continuous_const_mul (1 - θ)).tendsto 0).mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun δ : ℝ ↦ fext (t + θ * δ)) (𝓝[>] 0) (𝓝 (B t (u t) + h t)) := by
          rw [show B t (u t) + h t = fext t by simp only [fext, clampIcc_of_mem hT htT]]
          exact (hfext_cont.tendsto t).comp (by
            simpa using (((continuous_const_mul θ).const_add t).tendsto 0).mono_left
              nhdsWithin_le_nhds)
        simpa using S.tendsto_realOperator_apply h1 h2
    rw [show ∫ _ in Ioc (0 : ℝ) 1, (B t (u t) + h t) = B t (u t) + h t by
      simp [Real.volume_real_Ioc_of_le zero_le_one]] at havg_ext
    refine havg_ext.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with δ hδ
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
    have hmem : t + θ * δ ∈ Icc 0 T :=
      ⟨by nlinarith [ht.1, hθ.1, hδ.1], by nlinarith [hθ.2, hδ.2, hδ.1]⟩
    simp only [fext, clampIcc_of_mem hT hmem]
  have hgen_lim : Tendsto (fun δ : ℝ ↦ (1 / δ) • (S.realOperator δ (u t) - u t))
      (𝓝[>] 0) (𝓝 (v t - (B t (u t) + h t))) := by
    refine (hslope_u.sub havg).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with δ hδ
    rw [hu.apply_add_eq hf_u_cont ht.1 hδ.1 (by linarith [hδ.2]), add_sub_right_comm, smul_add,
      one_div, inv_smul_smul₀ hδ.1.ne', add_sub_cancel_right]
  have hdom : u t ∈ S.domain := (S.mem_domain_iff_tendsto (u t)).mpr ⟨_, hgen_lim⟩
  have hgeq := S.generator_eq_of_tendsto hdom hgen_lim
  exact ⟨hdom, by rw [hgeq]; abel⟩

private lemma mem_domain_at_endpoint_of_lt (S : StronglyContinuousSemigroup X)
    {B : ℝ → X →L[ℝ] X} {h : ℝ → X} {T : ℝ} {u v : ℝ → X} (hT_pos : 0 < T)
    (hB_cont : ContinuousOn B (Icc 0 T)) (hh_cont : ContinuousOn h (Icc 0 T))
    (hu_cont : ContinuousOn u (Icc 0 T)) (hv_cont : ContinuousOn v (Icc 0 T))
    (hdom_lt : ∀ t ∈ Ico 0 T, ∃ hdom : u t ∈ S.domain,
      v t = S.generator ⟨u t, by rw [S.generator_domain]; exact hdom⟩ + B t (u t) + h t) :
    ∃ hdom : u T ∈ S.domain,
      v T = S.generator ⟨u T, by rw [S.generator_domain]; exact hdom⟩ + B T (u T) + h T := by
  have hT_mem : T ∈ Icc 0 T := right_mem_Icc.mpr hT_pos.le
  let seq : ℕ → ℝ := fun n ↦ T * (1 - 1 / ((n : ℝ) + 1 + 1))
  have hseq_lt : ∀ n : ℕ, seq n ∈ Ico 0 T := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
    have h1 : 1 / ((n : ℝ) + 1 + 1) < 1 :=
      (div_lt_one hn).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by nlinarith, by nlinarith [div_pos zero_lt_one hn]⟩
  have hseq_tend : Tendsto seq atTop (𝓝[Icc 0 T] T) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        simpa [seq] using (tendsto_const_nhds (x := T)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))))
      (Eventually.of_forall fun n ↦ ⟨(hseq_lt n).1, (hseq_lt n).2.le⟩)
  have hpair_tend : Tendsto (fun n ↦ (u (seq n), v (seq n) - B (seq n) (u (seq n)) - h (seq n)))
      atTop (𝓝 (u T, v T - B T (u T) - h T)) :=
    ((hu_cont T hT_mem).tendsto.comp hseq_tend).prodMk_nhds
      ((((hv_cont.sub (hB_cont.clm_apply hu_cont)).sub hh_cont) T hT_mem).tendsto.comp hseq_tend)
  have hpair_mem : ∀ n : ℕ,
      (u (seq n), v (seq n) - B (seq n) (u (seq n)) - h (seq n)) ∈ S.generator.graph := fun n ↦ by
    obtain ⟨hdom_n, heq_n⟩ := hdom_lt (seq n) (hseq_lt n)
    exact (LinearPMap.mem_graph_iff S.generator).mpr
      ⟨⟨u (seq n), by rw [S.generator_domain]; exact hdom_n⟩, rfl,
        by dsimp only; rw [heq_n]; abel⟩
  obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff S.generator).mp
    (S.isClosed_generator.mem_of_tendsto hpair_tend (Eventually.of_forall hpair_mem))
  dsimp only at hz1 hz2
  have hdom_T : u T ∈ S.domain := by rw [← S.generator_domain]; exact hz1 ▸ z.property
  have hgen_T : S.generator ⟨u T, by rw [S.generator_domain]; exact hdom_T⟩ =
      v T - B T (u T) - h T := (congrArg S.generator (Subtype.ext hz1.symm)).trans hz2
  exact ⟨hdom_T, by rw [hgen_T]; abel⟩

/-- Classical regularity theorem (Pazy, Chapters 5–6): if $u_0 \in D(A)$ and $(B, h)$ are
continuously differentiable on $[0, T]$, then any mild solution $u$ of
$u'(t) = A u(t) + B(t) u(t) + h(t)$ on $[0, T]$ is a non-autonomous classical solution on
$[0, T]$. -/
theorem isNonautonomousClassicalSolution_of_hasDerivWithinAt (S : StronglyContinuousSemigroup X)
    {B B' : ℝ → X →L[ℝ] X} {h h' : ℝ → X} {u₀ : X} {T : ℝ} {u : ℝ → X}
    (hT : 0 ≤ T) (hB'_cont : ContinuousOn B' (Set.Icc 0 T))
    (hB_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt B (B' t) (Set.Icc 0 T) t)
    (hh'_cont : ContinuousOn h' (Set.Icc 0 T))
    (hh_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt h (h' t) (Set.Icc 0 T) t)
    (hu₀ : u₀ ∈ S.domain)
    (hu : S.IsMildSolution (fun t y ↦ B t y + h t) u₀ T u) :
    S.IsNonautonomousClassicalSolution B h u₀ T u := by
  have hB_cont : ContinuousOn B (Icc 0 T) := fun t ht ↦ (hB_deriv t ht).continuousWithinAt
  have hh_cont : ContinuousOn h (Icc 0 T) := fun t ht ↦ (hh_deriv t ht).continuousWithinAt
  set Au₀ : X := S.generator ⟨u₀, by rw [S.generator_domain]; exact hu₀⟩
  set z₀ : X := Au₀ + B 0 u₀ + h 0
  rcases hT.eq_or_lt with rfl | hT_pos
  · refine ⟨le_rfl, hu.apply_zero, fun _ ↦ z₀, continuousOn_const, fun t ht ↦ ?_⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0
    have hsing : HasDerivWithinAt u z₀ (Icc 0 0) 0 := by
      rw [Icc_self, hasDerivWithinAt_iff_tendsto_slope, sdiff_self, nhdsWithin_empty]
      exact tendsto_bot
    exact ⟨hu.apply_zero.symm ▸ hu₀, hsing, by simp only [z₀, Au₀, hu.apply_zero]⟩
  obtain ⟨M_B0, hMB0⟩ := isCompact_Icc.exists_bound_of_continuousOn hB_cont
  obtain ⟨M_B'0, hMB'0⟩ := isCompact_Icc.exists_bound_of_continuousOn hB'_cont
  set M_B : ℝ := max M_B0 0
  set M_B' : ℝ := max M_B'0 0
  have hMB : ∀ s ∈ Icc 0 T, ‖B s‖ ≤ M_B := fun s hs ↦ (hMB0 s hs).trans (le_max_left _ _)
  have hMB' : ∀ s ∈ Icc 0 T, ‖B' s‖ ≤ M_B' := fun s hs ↦ (hMB'0 s hs).trans (le_max_left _ _)
  have hMB_nn : 0 ≤ M_B := le_max_right _ _
  have hMB'_nn : 0 ≤ M_B' := le_max_right _ _
  obtain ⟨v, hv_cont, hv_eq⟩ := S.exists_duhamel_volterra_fixedPoint (L := M_B' * T + M_B)
    hT (by positivity) z₀
    (fun f s ↦ B' s (u₀ + ∫ r in (0 : ℝ)..s, f r) + B s (f s) + h' s)
    (fun f hf ↦ ((hB'_cont.clm_apply (continuous_const.add
      (intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable a b) 0)).continuousOn)
      |>.add (hB_cont.clm_apply hf.continuousOn)).add hh'_cont)
    (fun f₁ f₂ K k hf₁ hf₂ hK hle s hs ↦ by
      have hW : ‖(u₀ + ∫ r in (0 : ℝ)..s, f₁ r) - (u₀ + ∫ r in (0 : ℝ)..s, f₂ r)‖ ≤
          T * (K * s ^ k / (k.factorial : ℝ)) := by
        rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hf₁.intervalIntegrable 0 s)
          (hf₂.intervalIntegrable 0 s)]
        have hrhs : IntervalIntegrable (fun r ↦ K * r ^ k / (k.factorial : ℝ)) volume 0 s :=
          Continuous.intervalIntegrable (by fun_prop) 0 s
        refine (intervalIntegral.norm_integral_le_of_norm_le hs.1
          (Eventually.of_forall fun r hr ↦ hle r ⟨hr.1.le, hr.2.trans hs.2⟩) hrhs).trans ?_
        have heval : ∫ r in (0 : ℝ)..s, K * r ^ k / (k.factorial : ℝ) =
            K * (s ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
          simp_rw [mul_div_assoc]
          rw [intervalIntegral.integral_const_mul, integral_pow_div_factorial_bound s k]
        rw [heval, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have h2 : s / ((k : ℝ) + 1) ≤ T :=
          (div_le_self hs.1 (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans hs.2
        have h3 : 0 ≤ s ^ k / (k.factorial : ℝ) :=
          div_nonneg (pow_nonneg hs.1 k) (Nat.cast_nonneg _)
        calc K * (s ^ k * s / (((k : ℝ) + 1) * (k.factorial : ℝ)))
            = K * ((s / ((k : ℝ) + 1)) * (s ^ k / (k.factorial : ℝ))) := by
              rw [mul_comm (s ^ k) s, mul_div_mul_comm]
          _ ≤ K * (T * (s ^ k / (k.factorial : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h3) hK
          _ = T * (K * s ^ k / (k.factorial : ℝ)) := by ring
      have hsub : (B' s (u₀ + ∫ r in (0 : ℝ)..s, f₁ r) + B s (f₁ s) + h' s) -
          (B' s (u₀ + ∫ r in (0 : ℝ)..s, f₂ r) + B s (f₂ s) + h' s) =
          B' s ((u₀ + ∫ r in (0 : ℝ)..s, f₁ r) - (u₀ + ∫ r in (0 : ℝ)..s, f₂ r)) +
            B s (f₁ s - f₂ s) := by simp only [_root_.map_sub]; abel
      rw [hsub]
      refine (norm_add_le _ _).trans ?_
      have h1 := ((B' s).le_opNorm _).trans (mul_le_mul (hMB' s hs) hW (norm_nonneg _) hMB'_nn)
      have h2 := ((B s).le_opNorm _).trans (mul_le_mul (hMB s hs) (hle s hs) (norm_nonneg _) hMB_nn)
      linarith [show (M_B' * T + M_B) * K * s ^ k / (k.factorial : ℝ) =
        M_B' * (T * (K * s ^ k / (k.factorial : ℝ))) +
          M_B * (K * s ^ k / (k.factorial : ℝ)) by ring])
  let w : ℝ → X := fun s ↦ u₀ + ∫ r in (0 : ℝ)..s, v r
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (v t) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hv_cont.intervalIntegrable 0 t)
      (hv_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hv_cont.continuousAt).const_add u₀
  have hw_cont : ContinuousOn w (Icc 0 T) :=
    (continuous_const.add (intervalIntegral.continuous_primitive
      (fun a b ↦ hv_cont.intervalIntegrable a b) 0)).continuousOn
  have hw0 : w 0 = u₀ := by simp [w]
  let f : ℝ → X := fun s ↦ B s (w s) + h s
  let f' : ℝ → X := fun s ↦ B' s (w s) + B s (v s) + h' s
  have hf'_cont : ContinuousOn f' (Icc 0 T) :=
    ((hB'_cont.clm_apply hw_cont).add (hB_cont.clm_apply hv_cont.continuousOn)).add hh'_cont
  have hf_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt f (f' s) (Icc 0 T) s := fun s hs ↦
    ((hB_deriv s hs).clm_apply (hw_deriv s).hasDerivWithinAt).add (hh_deriv s hs)
  have hw_mild : S.IsMildSolution (fun t y ↦ B t y + h t) u₀ T w := by
    refine S.isMildSolution_of_continuousOn hT hw_cont ((hB_cont.clm_apply hw_cont).add hh_cont)
      fun t ht ↦ ?_
    have hz : z₀ = Au₀ + f 0 := by simp [z₀, f, hw0, add_assoc]
    have hcongr : w t = u₀ + ∫ r in (0 : ℝ)..t,
        (S.realOperator r (Au₀ + f 0) + ∫ s in (0 : ℝ)..r, S.realOperator (r - s) (f' s)) := by
      refine congrArg (u₀ + ·) (intervalIntegral.integral_congr fun r hr ↦ ?_)
      rw [uIcc_of_le ht.1] at hr
      simpa only [hz, w, f'] using hv_eq r ⟨hr.1, hr.2.trans ht.2⟩
    exact hcongr.trans (S.integral_duhamel_deriv_eq hT hf'_cont hf_deriv hu₀ ht)
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  have huw : EqOn u w (Icc 0 T) := fun t ht ↦ by
    have hle := S.norm_sub_isMildSolution_le (δ := 0) hb hu hw_mild hMB
      (fun s _ ↦ by simp only [sub_self, zero_apply, add_zero, norm_zero, le_rfl]) t ht
    simp only [sub_self, norm_zero, mul_zero, add_zero, zero_mul] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  have hu_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (v t) (Icc 0 T) t := fun t ht ↦
    ((hw_deriv t).hasDerivWithinAt).congr (fun s hs ↦ huw hs) (huw ht)
  have hdom_lt : ∀ t ∈ Ico 0 T, ∃ hdom : u t ∈ S.domain,
      v t = S.generator ⟨u t, by rw [S.generator_domain]; exact hdom⟩ + B t (u t) + h t :=
    fun t ht ↦ S.mem_domain_of_isMildSolution_hasDerivWithinAt_lt hT hB_cont hh_cont hu hu_deriv ht
  refine ⟨hT, hu.apply_zero, v, hv_cont.continuousOn, fun t ht ↦ ?_⟩
  rcases ht.2.eq_or_lt with ht_eq | ht_lt
  · rw [ht_eq] at ht ⊢
    obtain ⟨hdom_T, heq_T⟩ := S.mem_domain_at_endpoint_of_lt hT_pos hB_cont hh_cont hu.continuousOn
      hv_cont.continuousOn hdom_lt
    exact ⟨hdom_T, hu_deriv T ht, heq_T⟩
  · obtain ⟨hdom, heq⟩ := hdom_lt t ⟨ht.1, ht_lt⟩
    exact ⟨hdom, hu_deriv t ht, heq⟩

end CompleteSpace

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete non-autonomous classical solution on $\mathbb{R}$ for the identity semigroup
($A = 0$) with genuinely time-dependent bounded perturbation $B(t) = 2 t \cdot \mathrm{id}$ and
$h \equiv 0$: the Gaussian growth curve $u(t) = e^{t^2}$ solves $u'(t) = 2 t \, u(t)$,
$u(0) = 1$ classically on $[0, T]$ for every $T \ge 0$. -/
theorem id_isNonautonomousClassicalSolution_exp_sq {T : ℝ} (hT : 0 ≤ T) :
    (StronglyContinuousSemigroup.id ℝ).IsNonautonomousClassicalSolution
      (fun t ↦ (2 * t) • ContinuousLinearMap.id ℝ ℝ) 0 1 T (fun t ↦ Real.exp (t ^ 2)) := by
  have hgen0 : ∀ (x : ℝ) (hx : x ∈ (StronglyContinuousSemigroup.id ℝ).domain),
      (StronglyContinuousSemigroup.id ℝ).generator
        ⟨x, by rw [StronglyContinuousSemigroup.generator_domain]; exact hx⟩ = 0 := fun x hx ↦
    (StronglyContinuousSemigroup.id ℝ).generator_eq_of_tendsto hx (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r _
      simp [StronglyContinuousSemigroup.realOperator_def])
  refine ⟨hT, by simp, fun t ↦ 2 * t * Real.exp (t ^ 2), by fun_prop, fun t _ ↦ ?_⟩
  refine ⟨StronglyContinuousSemigroup.mem_id_domain _, ?_, ?_⟩
  · have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (r ^ 2)) (Real.exp (t ^ 2) * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).exp
    simpa [mul_comm] using hd.hasDerivWithinAt (s := Icc 0 T)
  · simp [hgen0]

/-- Non-vacuous positive and negative separation witness for `IsNonautonomousClassicalSolution` and
`IsMildSolution` on $\mathbb{R}$: for the identity semigroup with time-dependent perturbation
$B(t) = 2 t \cdot \mathrm{id}$ on $[0, 1]$, $u(t) = e^{t^2}$ is a non-constant classical and mild
solution with $u(1) \ne u(0)$, while the constant curve $t \mapsto 1$ is neither classical nor
mild. -/
theorem exists_isNonautonomousClassicalSolution_and_not :
    (StronglyContinuousSemigroup.id ℝ).IsNonautonomousClassicalSolution
        (fun t ↦ (2 * t) • ContinuousLinearMap.id ℝ ℝ) 0 1 1 (fun t ↦ Real.exp (t ^ 2)) ∧
      (StronglyContinuousSemigroup.id ℝ).IsMildSolution
        (fun t y ↦ ((2 * t) • ContinuousLinearMap.id ℝ ℝ) y + 0) 1 1
        (fun t ↦ Real.exp (t ^ 2)) ∧
      Real.exp (1 ^ 2) ≠ Real.exp (0 ^ 2) ∧
      ¬ (StronglyContinuousSemigroup.id ℝ).IsNonautonomousClassicalSolution
        (fun t ↦ (2 * t) • ContinuousLinearMap.id ℝ ℝ) 0 1 1 (fun _ ↦ 1) ∧
      ¬ (StronglyContinuousSemigroup.id ℝ).IsMildSolution
        (fun t y ↦ ((2 * t) • ContinuousLinearMap.id ℝ ℝ) y + 0) 1 1 (fun _ ↦ 1) := by
  let S := StronglyContinuousSemigroup.id ℝ
  let B : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ (2 * t) • ContinuousLinearMap.id ℝ ℝ
  have hcl : S.IsNonautonomousClassicalSolution B 0 1 1 (fun t ↦ Real.exp (t ^ 2)) :=
    id_isNonautonomousClassicalSolution_exp_sq zero_le_one
  have hB_cont : ContinuousOn B (Icc 0 1) :=
    ((continuous_const.mul continuous_id).smul continuous_const).continuousOn
  have hmild : S.IsMildSolution (fun t y ↦ B t y + 0) 1 1 (fun t ↦ Real.exp (t ^ 2)) :=
    S.isMildSolution_of_isNonautonomousClassicalSolution hcl hB_cont continuousOn_const
  have hne : Real.exp (1 ^ 2) ≠ Real.exp (0 ^ 2) := by simp
  have hnot_mild : ¬ S.IsMildSolution (fun t y ↦ B t y + 0) 1 1 (fun _ ↦ 1) := fun hbad ↦ by
    obtain ⟨u, _, huniq⟩ := S.existsUnique_isMildSolution_nonautonomous zero_le_one hB_cont
      continuousOn_const 1
    have h1 := huniq _ hmild (right_mem_Icc.mpr zero_le_one)
    have h2 := huniq _ hbad (right_mem_Icc.mpr zero_le_one)
    exact hne (by rw [h1, ← h2]; simp)
  exact ⟨hcl, hmild, hne,
    fun hbad ↦ hnot_mild (S.isMildSolution_of_isNonautonomousClassicalSolution hbad hB_cont
      continuousOn_const), hnot_mild⟩

end Witnesses

end TauCeti.Semigroups.StronglyContinuousSemigroup

end
