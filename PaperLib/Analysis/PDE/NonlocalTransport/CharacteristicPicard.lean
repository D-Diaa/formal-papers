/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Characteristic Picard Contraction and Smooth Velocity Cutoffs for Nonlocal Transport

Bielecki-weighted Banach contraction mapping for characteristic trajectories of nonlocal
parameter-preserving one-dimensional conservation laws on finite time horizons $[0, T]$, together
with smooth compactly supported spatial velocity cutoffs.

## Main results

* `PaperLib.KineticTransport.exists_unique_characteristic_fixedPoint`: existence, uniqueness, and
  uniform trajectory bounds for the characteristic Picard fixed-point operator on
  $[0, T] \times (K_P \times [-R_0, R_0])$.
* `PaperLib.KineticTransport.exists_smooth_cutoff_vel`: smooth compactly supported spatial cutoff
  of a $C^1$ velocity field $V$, agreeing with $V$ on
  $[0, T] \times K_P \times [-(R_T + 1), R_T + 1]$ and globally Lipschitz in $r$.

## References

* R. L. Dobrushin, *Vlasov equations*, Funct. Anal. Appl. **13** (1979), 115–123.
  DOI: `10.1007/bf01077243`.
* R. M. Colombo, M. Herty, and M. Mercier, *Control of the continuity equation with a non local
  flow*, ESAIM Control Optim. Calc. Var. **17** (2010), 353–379. DOI: `10.1051/cocv/2010007`.
* G. Crippa and M. Lécureux-Mercier, *Existence and uniqueness of measure solutions for a system
  of continuity equations with non-local flow*, NoDEA Nonlinear Differential Equations Appl. **20**
  (2012), 523–537. DOI: `10.1007/s00030-012-0164-3`.
* P. Hartman, *Ordinary Differential Equations*, SIAM, 2002. DOI: `10.1137/1.9780898719222`.
* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS, 2012.
  DOI: `10.1090/gsm/140`.
-/

public section

namespace PaperLib.KineticTransport

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped ContDiff NNReal

section CharacteristicPicard

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [MeasureSpace P] [BorelSpace P] [IsFiniteMeasureOnCompacts (volume : Measure P)]

omit [MeasureSpace P] [BorelSpace P] [IsFiniteMeasureOnCompacts (volume : Measure P)] in
/-- On a compact box `B`, a `C¹` kernel `K` satisfies a global Lipschitz bound in the two
scalar arguments `(r, r')` uniformly for parameters `η, η'` in `S_P`. -/
private lemma exists_lip_kernel_on_box {K : (P × ℝ) → (P × ℝ) → ℝ}
    (hK1 : ContDiff ℝ 1 (Function.uncurry K)) {S_P : Set P} (hS_P : IsCompact S_P) (M : ℝ) :
    ∃ L_K : ℝ, 0 ≤ L_K ∧ ∀ η ∈ S_P, ∀ η' ∈ S_P, ∀ r₁ r₂ r₁' r₂' : ℝ,
      |r₁| ≤ M → |r₂| ≤ M → |r₁'| ≤ M → |r₂'| ≤ M →
        |K (η, r₁) (η', r₁') - K (η, r₂) (η', r₂')| ≤
          L_K * max |r₁ - r₂| |r₁' - r₂'| := by
  let M' : ℝ := max M 0
  let B : Set ((P × ℝ) × (P × ℝ)) := (S_P ×ˢ Icc (-M') M') ×ˢ (S_P ×ˢ Icc (-M') M')
  have hB_comp : IsCompact B :=
    (hS_P.prod isCompact_Icc).prod (hS_P.prod isCompact_Icc)
  have hfd_cont : Continuous (fun q : (P × ℝ) × (P × ℝ) ↦ ‖fderiv ℝ (Function.uncurry K) q‖) :=
    (hK1.continuous_fderiv one_ne_zero).norm
  have hB_bdd :
      BddAbove (image (fun q : (P × ℝ) × (P × ℝ) ↦ ‖fderiv ℝ (Function.uncurry K) q‖) B) :=
    (hB_comp.image hfd_cont).bddAbove
  set C₀ : ℝ := sSup (image (fun q : (P × ℝ) × (P × ℝ) ↦ ‖fderiv ℝ (Function.uncurry K) q‖) B)
  refine ⟨max C₀ 0, le_max_right C₀ 0, fun η hη η' hη' r₁ r₂ r₁' r₂' hr₁ hr₂ hr₁' hr₂' ↦ ?_⟩
  have hM₁ : r₁ ∈ Icc (-M') M' := ⟨by linarith [abs_le.mp hr₁, le_max_left M 0],
    by linarith [abs_le.mp hr₁, le_max_left M 0]⟩
  have hM₂ : r₂ ∈ Icc (-M') M' := ⟨by linarith [abs_le.mp hr₂, le_max_left M 0],
    by linarith [abs_le.mp hr₂, le_max_left M 0]⟩
  have hM₁' : r₁' ∈ Icc (-M') M' := ⟨by linarith [abs_le.mp hr₁', le_max_left M 0],
    by linarith [abs_le.mp hr₁', le_max_left M 0]⟩
  have hM₂' : r₂' ∈ Icc (-M') M' := ⟨by linarith [abs_le.mp hr₂', le_max_left M 0],
    by linarith [abs_le.mp hr₂', le_max_left M 0]⟩
  let g : ℝ × ℝ → ℝ := fun y ↦ Function.uncurry K ((η, y.1), (η', y.2))
  let S2 : Set (ℝ × ℝ) := Icc (-M') M' ×ˢ Icc (-M') M'
  have hS2_conv : Convex ℝ S2 := (convex_Icc (-M') M').prod (convex_Icc (-M') M')
  have hbound : ∀ y ∈ S2, ‖fderiv ℝ g y‖ ≤ max C₀ 0 := fun y hy ↦ by
    have hq_mem : ((η, y.1), (η', y.2)) ∈ B := ⟨⟨hη, hy.1⟩, ⟨hη', hy.2⟩⟩
    let L : (ℝ × ℝ) →L[ℝ] ((P × ℝ) × (P × ℝ)) :=
      ((0 : (ℝ × ℝ) →L[ℝ] P).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        ((0 : (ℝ × ℝ) →L[ℝ] P).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
    have hL : HasFDerivAt (fun z : ℝ × ℝ ↦ ((η, z.1), (η', z.2))) L y :=
      ((hasFDerivAt_const η y).prodMk (hasFDerivAt_fst (𝕜 := ℝ) (p := y))).prodMk
        ((hasFDerivAt_const η' y).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := y)))
    have hK_fd := (hK1.differentiable one_ne_zero ((η, y.1), (η', y.2))).hasFDerivAt
    have hg_fd :
        HasFDerivAt g ((fderiv ℝ (Function.uncurry K) ((η, y.1), (η', y.2))).comp L) y := by
      exact hK_fd.comp y hL
    have hnormL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simp only [L, ContinuousLinearMap.prod_apply, zero_apply, Prod.norm_def,
        norm_zero, max_eq_right (norm_nonneg _), one_mul]
      exact le_rfl
    calc ‖fderiv ℝ g y‖
        = ‖(fderiv ℝ (Function.uncurry K) ((η, y.1), (η', y.2))).comp L‖ := by rw [hg_fd.fderiv]
      _ ≤ ‖fderiv ℝ (Function.uncurry K) ((η, y.1), (η', y.2))‖ * ‖L‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (Function.uncurry K) ((η, y.1), (η', y.2))‖ * 1 :=
          mul_le_mul_of_nonneg_left hnormL (norm_nonneg _)
      _ = ‖fderiv ℝ (Function.uncurry K) ((η, y.1), (η', y.2))‖ := mul_one _
      _ ≤ C₀ := le_csSup hB_bdd (mem_image_of_mem _ hq_mem)
      _ ≤ max C₀ 0 := le_max_left _ _
  have hg_diff : ∀ y ∈ S2, DifferentiableAt ℝ g y := fun y _ ↦
    (hK1.differentiable one_ne_zero _).comp y
      (((differentiableAt_const η).prodMk differentiableAt_fst).prodMk
        ((differentiableAt_const η').prodMk differentiableAt_snd))
  have hmvt := hS2_conv.norm_image_sub_le_of_norm_fderiv_le hg_diff hbound
    (⟨hM₂, hM₂'⟩ : (r₂, r₂') ∈ S2) (⟨hM₁, hM₁'⟩ : (r₁, r₁') ∈ S2)
  simpa only [g, Function.uncurry_apply_pair, Real.norm_eq_abs, Prod.norm_def,
    Prod.fst_sub, Prod.snd_sub] using hmvt

/-- Integral bound for the Bielecki exponential weight `exp (lam * s)` on `[0, t]`. -/
private lemma abs_integral_le_bielecki {g : ℝ → ℝ} {lam M t : ℝ} (hlam : 0 < lam)
    (ht : 0 ≤ t) (hg_bound : ∀ s ∈ Icc 0 t, |g s| ≤ M * Real.exp (lam * s)) :
    |∫ s in (0 : ℝ)..t, g s| ≤ M / lam * Real.exp (lam * t) := by
  have hM : 0 ≤ M := by
    have h0 := hg_bound 0 ⟨le_rfl, ht⟩
    rw [mul_zero, Real.exp_zero, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hexp_int : IntervalIntegrable (fun s : ℝ ↦ M * Real.exp (lam * s)) volume 0 t :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hle : |∫ s in (0 : ℝ)..t, g s| ≤ ∫ s in (0 : ℝ)..t, M * Real.exp (lam * s) := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le ht
      (Eventually.of_forall fun s hs ↦ by
        rw [Real.norm_eq_abs]; exact hg_bound s ⟨hs.1.le, hs.2⟩) hexp_int
  have heval : ∫ s in (0 : ℝ)..t, M * Real.exp (lam * s) =
      M / lam * Real.exp (lam * t) - M / lam := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ M / lam * Real.exp (lam * s)) (f' := fun s ↦ M * Real.exp (lam * s))
      (fun s _ ↦ by
        have h1 : HasDerivAt (fun r ↦ lam * r) lam s := by
          simpa using (hasDerivAt_id s).const_mul lam
        convert (h1.exp).const_mul (M / lam) using 1
        field_simp)
      hexp_int (a := 0) (b := t)
    simpa [mul_zero, Real.exp_zero, mul_one] using hftc
  have hnn : 0 ≤ M / lam := div_nonneg hM hlam.le
  linarith

/-- On a compact box `K_P × [-R₀, R₀]`, the characteristic Picard map admits a unique fixed point
on `[0, T]` with trajectories bounded in `[-R_T, R_T]`, constructed via Banach's fixed point theorem
under a Bielecki-weighted supremum metric. -/
theorem exists_unique_characteristic_fixedPoint {K : (P × ℝ) → (P × ℝ) → ℝ}
    (hK1 : ContDiff ℝ 1 (Function.uncurry K))
    (hK3 : ∀ S₁ S₂ : Set P, IsCompact S₁ → IsCompact S₂ →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ η ∈ S₁, ∀ η' ∈ S₂, ∀ r r' : ℝ, |K (η, r) (η', r')| ≤ B)
    {f₀ : P → ℝ → ℝ} (hf₀_cont : Continuous (Function.uncurry f₀))
    {K_P : Set P} (hK_P : IsCompact K_P) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hf₀_zero : ∀ η r, ¬(η ∈ K_P ∧ |r| ≤ R₀) → f₀ η r = 0)
    {T : ℝ} (hT : 0 < T) :
    ∃ B₀ R_T : ℝ, 0 ≤ B₀ ∧ R₀ ≤ R_T ∧
      (∀ η ∈ K_P, ∀ η' ∈ K_P, ∀ r r' : ℝ, |K (η, r) (η', r')| ≤ B₀) ∧
      (R_T = R₀ + B₀ * (∫ p : P × ℝ, |f₀ p.1 p.2|) * T) ∧
      ∃ Φ : ℝ → P → ℝ → ℝ,
        ContinuousOn (fun q : ℝ × P × ℝ ↦ Φ q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ (K_P ×ˢ Icc (-R₀) R₀)) ∧
        (∀ t ∈ Icc 0 T, ∀ η ∈ K_P, ∀ r₀ ∈ Icc (-R₀) R₀, |Φ t η r₀| ≤ R_T) ∧
        (∀ t ∈ Icc 0 T, ∀ η ∈ K_P, ∀ r₀ ∈ Icc (-R₀) R₀,
          Φ t η r₀ = r₀ + ∫ s in (0 : ℝ)..t, ∫ p : P × ℝ,
            K (η, Φ s η r₀) (p.1, Φ s p.1 p.2) * f₀ p.1 p.2) ∧
        ∀ Ψ : ℝ → P → ℝ → ℝ,
          ContinuousOn (fun q : ℝ × P × ℝ ↦ Ψ q.1 q.2.1 q.2.2)
            (Icc 0 T ×ˢ (K_P ×ˢ Icc (-R₀) R₀)) →
          (∀ t ∈ Icc 0 T, ∀ η ∈ K_P, ∀ r₀ ∈ Icc (-R₀) R₀, |Ψ t η r₀| ≤ R_T) →
          (∀ t ∈ Icc 0 T, ∀ η ∈ K_P, ∀ r₀ ∈ Icc (-R₀) R₀,
            Ψ t η r₀ = r₀ + ∫ s in (0 : ℝ)..t, ∫ p : P × ℝ,
              K (η, Ψ s η r₀) (p.1, Ψ s p.1 p.2) * f₀ p.1 p.2) →
          EqOn (fun q : ℝ × P × ℝ ↦ Ψ q.1 q.2.1 q.2.2)
            (fun q : ℝ × P × ℝ ↦ Φ q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ (K_P ×ˢ Icc (-R₀) R₀)) := by
  classical
  obtain ⟨B₀, hB₀_nn, hB₀⟩ := hK3 K_P K_P hK_P hK_P
  let S₀ : Set (P × ℝ) := K_P ×ˢ Icc (-R₀) R₀
  have hS₀_comp : IsCompact S₀ := hK_P.prod isCompact_Icc
  have hS₀_meas : MeasurableSet S₀ := hS₀_comp.measurableSet
  have hf₀_supp' : HasCompactSupport (Function.uncurry f₀) :=
    HasCompactSupport.of_support_subset_isCompact hS₀_comp fun p hp ↦ by
      by_contra hnot
      exact hp (hf₀_zero p.1 p.2 fun ⟨h1, h2⟩ ↦ hnot ⟨h1, abs_le.mp h2⟩)
  have hf₀_int : Integrable (fun p : P × ℝ ↦ f₀ p.1 p.2) :=
    hf₀_cont.integrable_of_hasCompactSupport hf₀_supp'
  let M₁ : ℝ := ∫ p : P × ℝ, |f₀ p.1 p.2|
  have hM₁_nn : 0 ≤ M₁ := integral_nonneg fun _ ↦ abs_nonneg _
  let R_T : ℝ := R₀ + B₀ * M₁ * T
  have hRT_ge : R₀ ≤ R_T := le_add_of_nonneg_right (by positivity)
  obtain ⟨L_K, hLK_nn, hLK⟩ := exists_lip_kernel_on_box hK1 hK_P R_T
  let lam : ℝ := 4 * L_K * M₁ + 1
  have hlam : 0 < lam := by positivity
  let D := ↥(Icc (0 : ℝ) T ×ˢ S₀)
  have : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_Icc.prod hS₀_comp)
  let InvSet : Set C(D, ℝ) :=
    {u : C(D, ℝ) | ∀ x : D, |Real.exp (lam * x.1.1) * u x| ≤ R_T}
  have hInv_closed : IsClosed InvSet := by
    have hset : InvSet = ⋂ x : D, {u : C(D, ℝ) | |Real.exp (lam * x.1.1) * u x| ≤ R_T} := by
      ext u; simp [InvSet]
    rw [hset]
    exact isClosed_iInter fun x ↦
      isClosed_le ((continuous_const.mul (continuous_eval_const x)).abs) continuous_const
  have hInv_complete : IsComplete InvSet := hInv_closed.isComplete
  let decode : C(D, ℝ) → ℝ → P → ℝ → ℝ := fun u t η r₀ ↦
    if hmem : (t, (η, r₀)) ∈ Icc (0 : ℝ) T ×ˢ S₀ then
      Real.exp (lam * t) * u ⟨(t, (η, r₀)), hmem⟩
    else r₀
  have hdecode_mem (u : C(D, ℝ)) {t : ℝ} {η : P} {r₀ : ℝ}
      (ht : t ∈ Icc 0 T) (hp : (η, r₀) ∈ S₀) :
      decode u t η r₀ = Real.exp (lam * t) * u ⟨(t, (η, r₀)), ⟨ht, hp⟩⟩ :=
    dite_eq_left ⟨ht, hp⟩
  have hdecode_cont (u : C(D, ℝ)) :
      ContinuousOn (fun q : ℝ × P × ℝ ↦ decode u q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ S₀) := by
    have hc : Continuous (fun x : D ↦ Real.exp (lam * x.1.1) * u x) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_fst.comp continuous_subtype_val))).mul u.continuous
    refine continuousOn_iff_continuous_domRestrict.mpr (hc.congr fun x ↦ ?_)
    change Real.exp (lam * x.1.1) * u x = decode u x.1.1 x.1.2.1 x.1.2.2
    rw [hdecode_mem u x.2.1 x.2.2]
  let μ₀ : Measure (P × ℝ) := (volume : Measure (P × ℝ)).restrict S₀
  have hM₁_set : M₁ = ∫ p : P × ℝ, |f₀ p.1 p.2| ∂μ₀ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
      rw [hf₀_zero p.1 p.2 fun ⟨h1, h2⟩ ↦ hp ⟨h1, abs_le.mp h2⟩, abs_zero]).symm
  let stepFn (u : C(D, ℝ)) (s : ℝ) (η : P) (r₀ : ℝ) : ℝ :=
    ∫ p : P × ℝ, K (η, decode u s η r₀) (p.1, decode u s p.1 p.2) * f₀ p.1 p.2 ∂μ₀
  have hstep_eq_univ (u : C(D, ℝ)) (s : ℝ) (η : P) (r₀ : ℝ) :
      stepFn u s η r₀ =
        ∫ p : P × ℝ, K (η, decode u s η r₀) (p.1, decode u s p.1 p.2) * f₀ p.1 p.2 := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_
    rw [hf₀_zero p.1 p.2 fun ⟨h1, h2⟩ ↦ hp ⟨h1, abs_le.mp h2⟩, mul_zero]
  have hstep_int (u : C(D, ℝ)) {s : ℝ} (hs : s ∈ Icc 0 T) {η : P} (hη : η ∈ K_P)
      {r₀ : ℝ} (hr₀ : r₀ ∈ Icc (-R₀) R₀) :
      Integrable (fun p : P × ℝ ↦
        K (η, decode u s η r₀) (p.1, decode u s p.1 p.2) * f₀ p.1 p.2) μ₀ := by
    obtain ⟨M_dec, hM_dec⟩ := (isCompact_Icc.prod hS₀_comp).exists_bound_of_continuousOn
      (hdecode_cont u)
    let B_K : Set ((P × ℝ) × (P × ℝ)) :=
      (K_P ×ˢ Icc (-max M_dec 0) (max M_dec 0)) ×ˢ (K_P ×ˢ Icc (-max M_dec 0) (max M_dec 0))
    have hK_box : IsCompact B_K := (hK_P.prod isCompact_Icc).prod (hK_P.prod isCompact_Icc)
    obtain ⟨C_K, hCK⟩ := hK_box.exists_bound_of_continuousOn hK1.continuous.continuousOn
    refine (hf₀_int.abs.const_mul (max C_K 0)).restrict.mono' ?_ ?_
    · have hdec : ContinuousOn (fun p : P × ℝ ↦ decode u s p.1 p.2) S₀ :=
        (hdecode_cont u).comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦ ⟨hs, hp⟩
      exact ((hK1.continuous.comp_continuousOn (continuousOn_const.prodMk
        (continuousOn_fst.prodMk hdec))).mul hf₀_cont.continuousOn).aestronglyMeasurable
        hS₀_meas
    · filter_upwards [ae_restrict_mem hS₀_meas] with p hp
      have h1 : |decode u s η r₀| ≤ max M_dec 0 :=
        (hM_dec (s, (η, r₀)) ⟨hs, ⟨hη, hr₀⟩⟩).trans (le_max_left _ _)
      have h2 : |decode u s p.1 p.2| ≤ max M_dec 0 :=
        (hM_dec (s, p) ⟨hs, hp⟩).trans (le_max_left _ _)
      have hmem_BK : ((η, decode u s η r₀), (p.1, decode u s p.1 p.2)) ∈ B_K :=
        ⟨⟨hη, abs_le.mp h1⟩, ⟨hp.1, abs_le.mp h2⟩⟩
      have hKb : |K (η, decode u s η r₀) (p.1, decode u s p.1 p.2)| ≤ max C_K 0 := by
        simpa only [Function.uncurry_apply_pair, Real.norm_eq_abs] using
          (hCK _ hmem_BK).trans (le_max_left _ _)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hKb (abs_nonneg _)
  have hstep_cont (u : C(D, ℝ)) :
      Continuous (fun q : D ↦ stepFn u q.1.1 q.1.2.1 q.1.2.2) := by
    have hu_cont := hdecode_cont u
    obtain ⟨M_dec, hM_dec⟩ := (isCompact_Icc.prod hS₀_comp).exists_bound_of_continuousOn hu_cont
    let B_K : Set ((P × ℝ) × (P × ℝ)) :=
      (K_P ×ˢ Icc (-max M_dec 0) (max M_dec 0)) ×ˢ (K_P ×ˢ Icc (-max M_dec 0) (max M_dec 0))
    have hK_box : IsCompact B_K := (hK_P.prod isCompact_Icc).prod (hK_P.prod isCompact_Icc)
    obtain ⟨C_K, hCK⟩ := hK_box.exists_bound_of_continuousOn hK1.continuous.continuousOn
    refine continuous_iff_continuousAt.mpr fun q₀ ↦ ?_
    have hcontOn : ContinuousOn (fun q : D ↦
        ∫ p : P × ℝ, K (q.1.2.1, decode u q.1.1 q.1.2.1 q.1.2.2) (p.1, decode u q.1.1 p.1 p.2) *
          f₀ p.1 p.2 ∂μ₀) univ := by
      refine continuousOn_of_dominated ?_ ?_ (hf₀_int.abs.const_mul (max C_K 0)).restrict ?_
      · intro q _
        have hc : ContinuousOn (fun p : P × ℝ ↦
            K (q.1.2.1, decode u q.1.1 q.1.2.1 q.1.2.2) (p.1, decode u q.1.1 p.1 p.2) *
              f₀ p.1 p.2) S₀ := by
          have hdec : ContinuousOn (fun p : P × ℝ ↦ decode u q.1.1 p.1 p.2) S₀ :=
            hu_cont.comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦ ⟨q.2.1, hp⟩
          exact (hK1.continuous.comp_continuousOn (continuousOn_const.prodMk
            (continuousOn_fst.prodMk hdec))).mul hf₀_cont.continuousOn
        exact hc.aestronglyMeasurable hS₀_meas
      · intro q _
        filter_upwards [ae_restrict_mem hS₀_meas] with p hp
        have h1 : |decode u q.1.1 q.1.2.1 q.1.2.2| ≤ max M_dec 0 :=
          (hM_dec q.1 q.2).trans (le_max_left _ _)
        have h2 : |decode u q.1.1 p.1 p.2| ≤ max M_dec 0 :=
          (hM_dec (q.1.1, p) ⟨q.2.1, hp⟩).trans (le_max_left _ _)
        have hmem_BK :
            ((q.1.2.1, decode u q.1.1 q.1.2.1 q.1.2.2), (p.1, decode u q.1.1 p.1 p.2)) ∈ B_K :=
          ⟨⟨q.2.2.1, abs_le.mp h1⟩, ⟨hp.1, abs_le.mp h2⟩⟩
        have hKb : |K (q.1.2.1, decode u q.1.1 q.1.2.1 q.1.2.2)
            (p.1, decode u q.1.1 p.1 p.2)| ≤ max C_K 0 := by
          simpa only [Function.uncurry_apply_pair, Real.norm_eq_abs] using
            (hCK _ hmem_BK).trans (le_max_left _ _)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right hKb (abs_nonneg _)
      · filter_upwards [ae_restrict_mem hS₀_meas] with p hp
        have hc1 : Continuous (fun q : D ↦ (q.1.2.1, decode u q.1.1 q.1.2.1 q.1.2.2)) :=
          (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
            (continuousOn_iff_continuous_domRestrict.mp hu_cont)
        have hc2 : Continuous (fun q : D ↦ (p.1, decode u q.1.1 p.1 p.2)) := by
          refine continuous_const.prodMk ?_
          have hmap : Continuous (fun q : D ↦ (⟨(q.1.1, p), ⟨q.2.1, hp⟩⟩ : D)) :=
            Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
              continuous_const) _
          exact ((continuousOn_iff_continuous_domRestrict.mp hu_cont).comp hmap).congr fun q ↦
            by simp [hdecode_mem u q.2.1 hp]
        exact ((hK1.continuous.comp (hc1.prodMk hc2)).mul_const _).continuousOn
    exact hcontOn.continuousAt univ_mem
  let stepProj (u : C(D, ℝ)) (s : ℝ) (η : P) (r₀ : ℝ) : ℝ :=
    if _ : (η, r₀) ∈ S₀ then
      stepFn u (projIcc 0 T hT.le s) η r₀
    else 0
  have hstepProj_cont (u : C(D, ℝ)) :
      Continuous (fun q : ℝ × ↥S₀ ↦ stepProj u q.1 q.2.1.1 q.2.1.2) := by
    have hmap : Continuous (fun q : ℝ × ↥S₀ ↦
        (⟨((projIcc 0 T hT.le q.1 : ℝ), q.2.1),
          ⟨(projIcc 0 T hT.le q.1).2, q.2.2⟩⟩ : D)) :=
      Continuous.subtype_mk
        ((continuous_subtype_val.comp
          ((continuous_projIcc (h := hT.le)).comp continuous_fst)).prodMk
          (continuous_subtype_val.comp continuous_snd)) _
    refine ((hstep_cont u).comp hmap).congr fun q ↦ ?_
    change stepFn u (projIcc 0 T hT.le q.1) q.2.1.1 q.2.1.2 = stepProj u q.1 q.2.1.1 q.2.1.2
    simp only [stepProj, dite_eq_left q.2.2]
  let picard (u : C(D, ℝ)) : C(D, ℝ) :=
    ⟨fun q ↦ Real.exp (-(lam * q.1.1)) *
        (q.1.2.2 + ∫ s in (0 : ℝ)..q.1.1, stepProj u s q.1.2.1 q.1.2.2), by
      have hint_cont : Continuous (fun q : ℝ × ↥S₀ ↦
          ∫ s in (0 : ℝ)..q.1, stepProj u s q.2.1.1 q.2.1.2) := by
        let G : ↥S₀ × ℝ → ℝ := fun p ↦ stepProj u p.2 p.1.1.1 p.1.1.2
        have hG_cont : Continuous G := (hstepProj_cont u).comp continuous_swap
        have : CompactSpace ↥S₀ := isCompact_iff_compactSpace.mp hS₀_comp
        rw [continuous_iff_continuousAt]
        intro q₀
        rw [Metric.continuousAt_iff]
        intro ε hε
        let Mbox : Set ℝ := Icc (min q₀.1 0 - 1) (max q₀.1 0 + 1)
        have hMbox_comp : IsCompact ((univ : Set ↥S₀) ×ˢ Mbox) := isCompact_univ.prod isCompact_Icc
        obtain ⟨C_G, hC_G⟩ := hMbox_comp.exists_bound_of_continuousOn hG_cont.continuousOn
        let M_G : ℝ := max C_G 0 + 1
        have hMG_pos : 0 < M_G := by positivity
        have hG_bound : ∀ p : ↥S₀, ∀ s ∈ Mbox, |stepProj u s p.1.1 p.1.2| ≤ M_G := fun p s hs ↦
          (hC_G (p, s) ⟨mem_univ p, hs⟩).trans ((le_max_left _ _).trans (by linarith))
        let T₀ : ℝ := |q₀.1| + 1
        have hT₀_pos : 0 < T₀ := by positivity
        let δ₁ : ℝ := min 1 (ε / (2 * M_G))
        have hδ₁_pos : 0 < δ₁ := lt_min one_pos (div_pos hε (by positivity))
        have hG_unif : UniformContinuousOn G ((univ : Set ↥S₀) ×ˢ Mbox) :=
          hMbox_comp.uniformContinuousOn_of_continuous hG_cont.continuousOn
        obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp hG_unif
          (ε / (2 * T₀)) (div_pos hε (by positivity))
        refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun q hq ↦ ?_⟩
        rw [Prod.dist_eq, Real.dist_eq] at hq
        have hq_time : |q.1 - q₀.1| < δ₁ :=
          (le_max_left _ _).trans_lt (hq.trans_le (min_le_left _ _))
        have hq_pt : dist q.2 q₀.2 < δ₂ :=
          (le_max_right _ _).trans_lt (hq.trans_le (min_le_right _ _))
        have hsub_seg : uIcc q₀.1 q.1 ⊆ Mbox := fun s hs ↦ by
          rw [mem_uIcc] at hs
          have hq_1 : |q.1 - q₀.1| ≤ 1 := hq_time.le.trans (min_le_left _ _)
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            exact ⟨by linarith [abs_le.mp hq_1, min_le_left q₀.1 0],
              by linarith [abs_le.mp hq_1, le_max_left q₀.1 0]⟩
        have hsub_0 : uIcc 0 q₀.1 ⊆ Mbox := fun s hs ↦ by
          rw [mem_uIcc] at hs
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            exact ⟨by linarith [min_le_left q₀.1 0, min_le_right q₀.1 0],
              by linarith [le_max_left q₀.1 0, le_max_right q₀.1 0]⟩
        have hcont_q (p : ↥S₀) : Continuous fun s ↦ stepProj u s p.1.1 p.1.2 :=
          (hstepProj_cont u).comp (continuous_id.prodMk continuous_const)
        have hsplit :
            (∫ s in (0 : ℝ)..q.1, stepProj u s q.2.1.1 q.2.1.2) -
              ∫ s in (0 : ℝ)..q₀.1, stepProj u s q₀.2.1.1 q₀.2.1.2 =
            (∫ s in q₀.1..q.1, stepProj u s q.2.1.1 q.2.1.2) +
              ∫ s in (0 : ℝ)..q₀.1,
                (stepProj u s q.2.1.1 q.2.1.2 - stepProj u s q₀.2.1.1 q₀.2.1.2) := by
          have ha1 : IntervalIntegrable (fun s ↦ stepProj u s q.2.1.1 q.2.1.2) volume 0 q₀.1 :=
            (hcont_q q.2).intervalIntegrable 0 q₀.1
          have ha2 : IntervalIntegrable (fun s ↦ stepProj u s q.2.1.1 q.2.1.2) volume q₀.1 q.1 :=
            (hcont_q q.2).intervalIntegrable q₀.1 q.1
          have hb1 : IntervalIntegrable (fun s ↦ stepProj u s q₀.2.1.1 q₀.2.1.2) volume 0 q₀.1 :=
            (hcont_q q₀.2).intervalIntegrable 0 q₀.1
          rw [← intervalIntegral.integral_add_adjacent_intervals ha1 ha2, add_sub_right_comm,
            ← intervalIntegral.integral_sub ha1 hb1, add_comm]
        have hterm1 : |∫ s in q₀.1..q.1, stepProj u s q.2.1.1 q.2.1.2| ≤ M_G * |q.1 - q₀.1| := by
          rw [← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_of_norm_le_const (C := M_G)
            (a := q₀.1) (b := q.1) fun s hs ↦ by
              rw [Real.norm_eq_abs]
              exact hG_bound q.2 s (hsub_seg (uIoc_subset_uIcc hs))
        have hterm1_lt : |∫ s in q₀.1..q.1, stepProj u s q.2.1.1 q.2.1.2| < ε / 2 := by
          refine hterm1.trans_lt ?_
          have hlt : |q.1 - q₀.1| < ε / (2 * M_G) := hq_time.trans_le (min_le_right _ _)
          calc M_G * |q.1 - q₀.1| < M_G * (ε / (2 * M_G)) := by gcongr
            _ = ε / 2 := by field_simp
        have hterm2 : |∫ s in (0 : ℝ)..q₀.1,
            (stepProj u s q.2.1.1 q.2.1.2 - stepProj u s q₀.2.1.1 q₀.2.1.2)| ≤
            (ε / (2 * T₀)) * |q₀.1 - 0| := by
          rw [← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * T₀))
            (a := (0 : ℝ)) (b := q₀.1) fun s hs ↦ by
              have hs_mem := hsub_0 (uIoc_subset_uIcc hs)
              have hpair : dist (q.2, s) (q₀.2, s) < δ₂ := by
                rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hq_pt
              have hd := (hδ₂ (q.2, s) ⟨mem_univ _, hs_mem⟩ (q₀.2, s) ⟨mem_univ _, hs_mem⟩ hpair).le
              rw [Real.dist_eq] at hd
              dsimp only [G] at hd
              rw [Real.norm_eq_abs]
              exact hd
        have hterm2_lt : |∫ s in (0 : ℝ)..q₀.1,
            (stepProj u s q.2.1.1 q.2.1.2 - stepProj u s q₀.2.1.1 q₀.2.1.2)| < ε / 2 := by
          refine hterm2.trans_lt ?_
          rw [sub_zero]
          calc (ε / (2 * T₀)) * |q₀.1| < (ε / (2 * T₀)) * T₀ := by
                gcongr; linarith
            _ = ε / 2 := by field_simp
        rw [Real.dist_eq, hsplit]
        exact (abs_add_le _ _).trans_lt (by linarith)
      have hmapD : Continuous (fun q : D ↦ (q.1.1, (⟨q.1.2, q.2.2⟩ : ↥S₀))) :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) fun q ↦ q.2.2)
      exact (Real.continuous_exp.comp (continuous_const.mul
        (continuous_fst.comp continuous_subtype_val)).neg).mul
        ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).add
          (hint_cont.comp hmapD))⟩
  have hpicard_apply (u : C(D, ℝ)) (q : D) :
      picard u q = Real.exp (-(lam * q.1.1)) *
        (q.1.2.2 + ∫ s in (0 : ℝ)..q.1.1, stepFn u s q.1.2.1 q.1.2.2) := by
    change Real.exp (-(lam * q.1.1)) *
        (q.1.2.2 + ∫ s in (0 : ℝ)..q.1.1, stepProj u s q.1.2.1 q.1.2.2) = _
    congr 2
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs' : s ∈ Icc 0 T := uIcc_subset_Icc (left_mem_Icc.mpr hT.le) q.2.1 hs
    simp only [stepProj, dite_eq_left q.2.2, projIcc_of_mem hT.le hs']
  have hInv_maps : MapsTo picard InvSet InvSet := by
    intro u _ x
    rw [hpicard_apply u x, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hint_le : |∫ s in (0 : ℝ)..x.1.1, stepFn u s x.1.2.1 x.1.2.2| ≤
        (B₀ * M₁) * |x.1.1 - 0| := by
      rw [← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le_const (C := B₀ * M₁)
        (a := (0 : ℝ)) (b := x.1.1) fun s hs ↦ by
          have hs' : s ∈ Icc 0 T :=
            uIcc_subset_Icc (left_mem_Icc.mpr hT.le) x.2.1 (uIoc_subset_uIcc hs)
          rw [Real.norm_eq_abs]
          have hint_s := hstep_int u hs' x.2.2.1 x.2.2.2
          calc |stepFn u s x.1.2.1 x.1.2.2|
            _ ≤ ∫ p : P × ℝ, |K (x.1.2.1, decode u s x.1.2.1 x.1.2.2)
                  (p.1, decode u s p.1 p.2) * f₀ p.1 p.2| ∂μ₀ := by
                rw [← Real.norm_eq_abs]
                exact (MeasureTheory.norm_integral_le_integral_norm _).trans_eq
                  (by simp only [Real.norm_eq_abs])
            _ ≤ ∫ p : P × ℝ, B₀ * |f₀ p.1 p.2| ∂μ₀ := by
                refine integral_mono_ae hint_s.abs (hf₀_int.abs.restrict.const_mul B₀) ?_
                filter_upwards [ae_restrict_mem hS₀_meas] with p hp
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right (hB₀ _ x.2.2.1 _ hp.1 _ _) (abs_nonneg _)
            _ = B₀ * M₁ := by rw [MeasureTheory.integral_const_mul, ← hM₁_set]
    have hx0 : |x.1.2.2| ≤ R₀ := abs_le.mpr x.2.2.2
    have hxt : |x.1.1 - 0| ≤ T := by
      rw [sub_zero, abs_of_nonneg x.2.1.1]; exact x.2.1.2
    calc |x.1.2.2 + ∫ s in (0 : ℝ)..x.1.1, stepFn u s x.1.2.1 x.1.2.2|
      _ ≤ |x.1.2.2| + |∫ s in (0 : ℝ)..x.1.1, stepFn u s x.1.2.1 x.1.2.2| := abs_add_le _ _
      _ ≤ R₀ + B₀ * M₁ * T := by
          gcongr; exact hint_le.trans (mul_le_mul_of_nonneg_left hxt (by positivity))
  have hInv_contr : ContractingWith (1 / 2 : ℝ≥0) (hInv_maps.restrict picard InvSet InvSet) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
    rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num, Subtype.dist_eq,
      ContinuousMap.dist_le (by positivity)]
    intro x
    have hstep_cont_x (u : C(D, ℝ)) : Continuous (fun s : ℝ ↦ stepProj u s x.1.2.1 x.1.2.2) :=
      (hstepProj_cont u).comp
        (continuous_id.prodMk (continuous_const (y := (⟨x.1.2, x.2.2⟩ : ↥S₀))))
    have hstep_int_sub (u : C(D, ℝ)) : IntervalIntegrable
        (fun s ↦ stepProj u s x.1.2.1 x.1.2.2) volume 0 x.1.1 :=
      (hstep_cont_x u).intervalIntegrable 0 x.1.1
    change |Real.exp (-(lam * x.1.1)) *
        (x.1.2.2 + ∫ s in (0 : ℝ)..x.1.1, stepProj u₁.1 s x.1.2.1 x.1.2.2) -
      Real.exp (-(lam * x.1.1)) *
        (x.1.2.2 + ∫ s in (0 : ℝ)..x.1.1, stepProj u₂.1 s x.1.2.1 x.1.2.2)| ≤
      1 / 2 * dist u₁.1 u₂.1
    rw [← mul_sub, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hstep_int_sub u₁.1) (hstep_int_sub u₂.1),
      abs_mul, abs_of_pos (Real.exp_pos _)]
    have hg_bound : ∀ s ∈ Icc 0 x.1.1,
        |stepProj u₁.1 s x.1.2.1 x.1.2.2 - stepProj u₂.1 s x.1.2.1 x.1.2.2| ≤
          (L_K * M₁ * dist u₁.1 u₂.1) * Real.exp (lam * s) := fun s hs ↦ by
      have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans x.2.1.2⟩
      simp only [stepProj, dite_eq_left x.2.2, projIcc_of_mem hT.le hs']
      have hsub_int := (hstep_int u₁.1 hs' x.2.2.1 x.2.2.2).sub
        (hstep_int u₂.1 hs' x.2.2.1 x.2.2.2)
      rw [← integral_sub (hstep_int u₁.1 hs' x.2.2.1 x.2.2.2)
        (hstep_int u₂.1 hs' x.2.2.1 x.2.2.2)]
      have hexp_nn : 0 ≤ Real.exp (lam * s) := (Real.exp_pos _).le
      have h_le_int :
          |∫ p : P × ℝ,
            (K (x.1.2.1, decode u₁.1 s x.1.2.1 x.1.2.2) (p.1, decode u₁.1 s p.1 p.2) * f₀ p.1 p.2 -
             K (x.1.2.1, decode u₂.1 s x.1.2.1 x.1.2.2) (p.1, decode u₂.1 s p.1 p.2) * f₀ p.1 p.2)
            ∂μ₀| ≤
          ∫ p : P × ℝ, (L_K * Real.exp (lam * s) * dist u₁.1 u₂.1) * |f₀ p.1 p.2| ∂μ₀ := by
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans
          (integral_mono_ae hsub_int.norm (hf₀_int.abs.restrict.const_mul _) ?_)
        filter_upwards [ae_restrict_mem hS₀_meas] with p hp
        rw [Pi.sub_apply, Real.norm_eq_abs, ← sub_mul, abs_mul]
        have h1_u1 : |decode u₁.1 s x.1.2.1 x.1.2.2| ≤ R_T := by
          rw [hdecode_mem u₁.1 hs' x.2.2]; exact u₁.2 ⟨(s, x.1.2), ⟨hs', x.2.2⟩⟩
        have h1_u2 : |decode u₂.1 s x.1.2.1 x.1.2.2| ≤ R_T := by
          rw [hdecode_mem u₂.1 hs' x.2.2]; exact u₂.2 ⟨(s, x.1.2), ⟨hs', x.2.2⟩⟩
        have h2_u1 : |decode u₁.1 s p.1 p.2| ≤ R_T := by
          rw [hdecode_mem u₁.1 hs' hp]; exact u₁.2 ⟨(s, p), ⟨hs', hp⟩⟩
        have h2_u2 : |decode u₂.1 s p.1 p.2| ≤ R_T := by
          rw [hdecode_mem u₂.1 hs' hp]; exact u₂.2 ⟨(s, p), ⟨hs', hp⟩⟩
        have hdiff_x :
            |decode u₁.1 s x.1.2.1 x.1.2.2 - decode u₂.1 s x.1.2.1 x.1.2.2| ≤
              Real.exp (lam * s) * dist u₁.1 u₂.1 := by
          rw [hdecode_mem u₁.1 hs' x.2.2, hdecode_mem u₂.1 hs' x.2.2, ← mul_sub, abs_mul,
            abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left
            (by simpa only [Real.dist_eq] using
              (ContinuousMap.dist_apply_le_dist ⟨(s, x.1.2), ⟨hs', x.2.2⟩⟩ :
                dist (u₁.1 _) (u₂.1 _) ≤ dist u₁.1 u₂.1)) hexp_nn
        have hdiff_p :
            |decode u₁.1 s p.1 p.2 - decode u₂.1 s p.1 p.2| ≤
              Real.exp (lam * s) * dist u₁.1 u₂.1 := by
          rw [hdecode_mem u₁.1 hs' hp, hdecode_mem u₂.1 hs' hp, ← mul_sub, abs_mul,
            abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left
            (by simpa only [Real.dist_eq] using
              (ContinuousMap.dist_apply_le_dist ⟨(s, p), ⟨hs', hp⟩⟩ :
                dist (u₁.1 _) (u₂.1 _) ≤ dist u₁.1 u₂.1)) hexp_nn
        have hK_lip := (hLK x.1.2.1 x.2.2.1 p.1 hp.1 _ _ _ _ h1_u1 h1_u2 h2_u1 h2_u2).trans
          (mul_le_mul_of_nonneg_left (max_le hdiff_x hdiff_p) hLK_nn)
        calc |K (x.1.2.1, decode u₁.1 s x.1.2.1 x.1.2.2) (p.1, decode u₁.1 s p.1 p.2) -
                K (x.1.2.1, decode u₂.1 s x.1.2.1 x.1.2.2) (p.1, decode u₂.1 s p.1 p.2)| *
              |f₀ p.1 p.2|
          _ ≤ (L_K * (Real.exp (lam * s) * dist u₁.1 u₂.1)) * |f₀ p.1 p.2| :=
              mul_le_mul_of_nonneg_right hK_lip (abs_nonneg _)
          _ = (L_K * Real.exp (lam * s) * dist u₁.1 u₂.1) * |f₀ p.1 p.2| := by ring
      refine h_le_int.trans_eq ?_
      rw [MeasureTheory.integral_const_mul, ← hM₁_set]; ring
    have hint_b := abs_integral_le_bielecki hlam x.2.1.1 hg_bound
    calc Real.exp (-(lam * x.1.1)) *
          |∫ s in (0 : ℝ)..x.1.1,
            (stepProj u₁.1 s x.1.2.1 x.1.2.2 - stepProj u₂.1 s x.1.2.1 x.1.2.2)|
      _ ≤ Real.exp (-(lam * x.1.1)) *
            ((L_K * M₁ * dist u₁.1 u₂.1) / lam * Real.exp (lam * x.1.1)) :=
          mul_le_mul_of_nonneg_left hint_b (Real.exp_pos _).le
      _ = (L_K * M₁ / lam) * dist u₁.1 u₂.1 := by
          rw [mul_comm (Real.exp (-(lam * x.1.1))), mul_assoc, ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, mul_one]; ring
      _ ≤ (1 / 2 : ℝ) * dist u₁.1 u₂.1 := by
          refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
          rw [div_le_iff₀ hlam]
          have hlam_ge : 2 * (L_K * M₁) ≤ lam := by
            dsimp [lam]; nlinarith [mul_nonneg hLK_nn hM₁_nn]
          linarith [hlam_ge]
  have hzero_Inv : (0 : C(D, ℝ)) ∈ InvSet := fun x ↦ by
    simp only [ContinuousMap.zero_apply, mul_zero, abs_zero]
    exact hR₀.trans hRT_ge
  obtain ⟨u_fix, hu_mem, hu_fix, _, _⟩ := hInv_contr.exists_fixedPoint' hInv_complete
    hInv_maps hzero_Inv (edist_ne_top _ _)
  have hu_eq : picard u_fix = u_fix := hu_fix
  refine ⟨B₀, R_T, hB₀_nn, hRT_ge, hB₀, rfl, decode u_fix, hdecode_cont u_fix,
    fun t ht η hη r₀ hr₀ ↦ ?_, fun t ht η hη r₀ hr₀ ↦ ?_, fun Ψ hΨ_cont hΨ_bd hΨ_int ↦ ?_⟩
  · rw [hdecode_mem u_fix ht ⟨hη, hr₀⟩]
    exact hu_mem ⟨(t, (η, r₀)), ⟨ht, ⟨hη, hr₀⟩⟩⟩
  · have hpt := congrArg (fun w : C(D, ℝ) ↦ w ⟨(t, (η, r₀)), ⟨ht, ⟨hη, hr₀⟩⟩⟩) hu_eq
    rw [hpicard_apply u_fix ⟨(t, (η, r₀)), ⟨ht, ⟨hη, hr₀⟩⟩⟩] at hpt
    rw [hdecode_mem u_fix ht ⟨hη, hr₀⟩, ← hpt, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ hstep_eq_univ u_fix s η r₀
  · let v_Ψ : C(D, ℝ) :=
      ⟨fun q ↦ Real.exp (-(lam * q.1.1)) * Ψ q.1.1 q.1.2.1 q.1.2.2,
        (Real.continuous_exp.comp (continuous_const.mul
          (continuous_fst.comp continuous_subtype_val)).neg).mul
          (continuousOn_iff_continuous_domRestrict.mp hΨ_cont)⟩
    have hv_mem : v_Ψ ∈ InvSet := fun q ↦ by
      change |Real.exp (lam * q.1.1) * (Real.exp (-(lam * q.1.1)) * Ψ q.1.1 q.1.2.1 q.1.2.2)| ≤ R_T
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      exact hΨ_bd q.1.1 q.2.1 q.1.2.1 q.2.2.1 q.1.2.2 q.2.2.2
    have hv_dec {s : ℝ} {η' : P} {r₀' : ℝ} (hs : s ∈ Icc 0 T) (hp : (η', r₀') ∈ S₀) :
        decode v_Ψ s η' r₀' = Ψ s η' r₀' := by
      rw [hdecode_mem v_Ψ hs hp]
      change Real.exp (lam * s) * (Real.exp (-(lam * s)) * Ψ s η' r₀') = Ψ s η' r₀'
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hv_fix : IsFixedPt (hInv_maps.restrict picard InvSet InvSet) ⟨v_Ψ, hv_mem⟩ := by
      refine Subtype.ext (ContinuousMap.ext fun q ↦ ?_)
      change picard v_Ψ q = v_Ψ q
      rw [hpicard_apply v_Ψ q]
      have hint_eq : ∫ s in (0 : ℝ)..q.1.1, stepFn v_Ψ s q.1.2.1 q.1.2.2 =
          ∫ s in (0 : ℝ)..q.1.1, ∫ p : P × ℝ,
            K (q.1.2.1, Ψ s q.1.2.1 q.1.2.2) (p.1, Ψ s p.1 p.2) * f₀ p.1 p.2 := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hs' : s ∈ Icc 0 T := uIcc_subset_Icc (left_mem_Icc.mpr hT.le) q.2.1 hs
        rw [hstep_eq_univ]
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        dsimp only
        by_cases hp : p ∈ S₀
        · rw [hv_dec hs' q.2.2, hv_dec hs' hp]
        · have hf0 := hf₀_zero p.1 p.2 fun ⟨h1, h2⟩ ↦ hp ⟨h1, abs_le.mp h2⟩
          simp [hf0]
      rw [hint_eq, ← hΨ_int q.1.1 q.2.1 q.1.2.1 q.2.2.1 q.1.2.2 q.2.2.2]; rfl
    have hu_fix' : IsFixedPt (hInv_maps.restrict picard InvSet InvSet) ⟨u_fix, hu_mem⟩ :=
      Subtype.ext hu_fix
    have heq_sub : (⟨v_Ψ, hv_mem⟩ : InvSet) = ⟨u_fix, hu_mem⟩ :=
      (hInv_contr.eq_or_edist_eq_top_of_fixedPoints hv_fix hu_fix').resolve_right
        (edist_ne_top _ _)
    have heq_v : v_Ψ = u_fix := congrArg Subtype.val heq_sub
    intro q hq
    dsimp only
    rw [← hv_dec hq.1 hq.2, heq_v]

end CharacteristicPicard

section VelocityCutoff

/-- Smooth compactly supported spatial cutoff of a `C¹` velocity field `V`, agreeing with `V` on
`[0, T] × K_P × [-(R_T + 1), R_T + 1]` and globally Lipschitz in `r` on `[0, T] × P × ℝ`. -/
theorem exists_smooth_cutoff_vel {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {K_P : Set P} (hK_P : IsCompact K_P)
    {R_T : ℝ} (hRT : 0 ≤ R_T) {T : ℝ}
    {V : ℝ → P → ℝ → ℝ}
    (hV_cd : ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ V q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ))
    (hV_deriv_cd : ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ deriv (fun y : ℝ ↦ V q.1 q.2.1 y) q.2.2)
      (Icc 0 T ×ˢ univ)) :
    ∃ V_cut : ℝ → P → ℝ → ℝ, ∃ L_cut : ℝ, 0 ≤ L_cut ∧
      ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ V_cut q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ) ∧
      ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ deriv (fun y : ℝ ↦ V_cut q.1 q.2.1 y) q.2.2)
        (Icc 0 T ×ˢ univ) ∧
      (∀ t ∈ Icc 0 T, ∀ η : P, ∀ r₁ r₂ : ℝ, |V_cut t η r₁ - V_cut t η r₂| ≤ L_cut * |r₁ - r₂|) ∧
      (∀ t ∈ Icc 0 T, ∀ η ∈ K_P, ∀ r : ℝ, |r| ≤ R_T + 1 → V_cut t η r = V t η r) ∧
      (∃ S_V : Set (P × ℝ), IsCompact S_V ∧
        ∀ t ∈ Icc 0 T, ∀ η r, (η, r) ∉ S_V → V_cut t η r = 0) := by
  obtain ⟨R_P₀, hRP₀⟩ := hK_P.isBounded.subset_closedBall (0 : P)
  let R_P : ℝ := max R_P₀ 1
  have hRP_pos : 0 < R_P := by positivity
  let b_P : ContDiffBump (0 : P) := ⟨R_P, R_P + 1, hRP_pos, by linarith⟩
  let b_r : ContDiffBump (0 : ℝ) := ⟨R_T + 1, R_T + 2, by positivity, by linarith⟩
  let V_cut : ℝ → P → ℝ → ℝ := fun t η r ↦ b_P η * b_r r * V t η r
  have hbP_cd : ContDiff ℝ 1 b_P := b_P.contDiff
  have hbr_cd : ContDiff ℝ 1 b_r := b_r.contDiff
  have hdbr_cd : ContDiff ℝ 1 (deriv b_r) :=
    ContDiff.deriv' (n := 1) b_r.contDiff
  have hVcut_cd : ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ V_cut q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ) :=
    ((hbP_cd.comp (contDiff_fst.comp contDiff_snd)).contDiffOn.mul
      (hbr_cd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn).mul hV_cd
  have hderiv_eq : ∀ t ∈ Icc 0 T, ∀ η : P, ∀ r : ℝ,
      deriv (fun y : ℝ ↦ V_cut t η y) r =
        b_P η * (deriv b_r r * V t η r + b_r r * deriv (fun y : ℝ ↦ V t η y) r) := by
    intro t ht η r
    have hV_slice : ContDiff ℝ 1 (V t η) :=
      contDiffOn_univ.mp (hV_cd.comp
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
        fun _ _ ↦ ⟨ht, mem_univ _⟩)
    have hd1 : HasDerivAt b_r (deriv b_r r) r := (hbr_cd.differentiable one_ne_zero r).hasDerivAt
    have hd2 : HasDerivAt (V t η) (deriv (V t η) r) r :=
      (hV_slice.differentiable one_ne_zero r).hasDerivAt
    have hprod := (hd1.mul hd2).const_mul (b_P η)
    have hfun : (fun y : ℝ ↦ b_P η * (b_r * V t η) y) = fun y : ℝ ↦ V_cut t η y := by
      ext y; simp [V_cut, mul_assoc]
    rw [← hfun]
    exact hprod.deriv
  have hVcut_deriv_cd :
      ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ deriv (fun y : ℝ ↦ V_cut q.1 q.2.1 y) q.2.2)
        (Icc 0 T ×ˢ univ) := by
    have hform : ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦
        b_P q.2.1 * (deriv b_r q.2.2 * V q.1 q.2.1 q.2.2 +
          b_r q.2.2 * deriv (fun y : ℝ ↦ V q.1 q.2.1 y) q.2.2)) (Icc 0 T ×ˢ univ) :=
      (hbP_cd.comp (contDiff_fst.comp contDiff_snd)).contDiffOn.mul
        (((hdbr_cd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.mul hV_cd).add
          ((hbr_cd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.mul hV_deriv_cd))
    exact hform.congr fun q hq ↦ hderiv_eq q.1 hq.1 q.2.1 q.2.2
  have hdbr_zero : ∀ r : ℝ, R_T + 2 ≤ |r| → deriv b_r r = 0 := by
    intro r hr
    have h_gt : ∀ y : ℝ, R_T + 2 < |y| → deriv b_r y = 0 := by
      intro y hy
      have hev : b_r =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with z hz
        exact b_r.zero_of_le_dist (by simpa [Real.dist_eq] using hz.le)
      simpa using hev.deriv_eq
    rcases lt_or_eq_of_le hr with hlt | heq
    · exact h_gt r hlt
    · let seq : ℕ → ℝ := fun n ↦
        r + (if 0 ≤ r then (1 : ℝ) / (n + 1) else -((1 : ℝ) / (n + 1)))
      have hlim : Tendsto seq atTop (𝓝 r) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        by_cases hr0 : 0 ≤ r
        · simpa [seq, hr0] using tendsto_const_nhds.add h0
        · simpa [seq, hr0, sub_eq_add_neg] using tendsto_const_nhds.sub h0
      have hev0 : ∀ n : ℕ, deriv b_r (seq n) = 0 := fun n ↦ by
        apply h_gt
        have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
        by_cases hr0 : 0 ≤ r
        · rw [abs_of_nonneg hr0] at heq
          have hseq : seq n = r + 1 / (n + 1) := by simp [seq, hr0]
          rw [hseq, abs_of_nonneg (by linarith)]; linarith
        · have hr_neg : r < 0 := lt_of_not_ge hr0
          rw [abs_of_neg hr_neg] at heq
          have hseq : seq n = r - 1 / (n + 1) := by simp [seq, hr0, sub_eq_add_neg]
          rw [hseq, abs_of_neg (by linarith)]; linarith
      have htend0 : Tendsto (fun n : ℕ ↦ deriv b_r (seq n)) atTop (𝓝 0) := by
        simp only [hev0]; exact tendsto_const_nhds
      exact tendsto_nhds_unique (hdbr_cd.continuous.continuousAt.tendsto.comp hlim) htend0
  let S_V : Set (P × ℝ) := closedBall (0 : P) (R_P + 1) ×ˢ Icc (-(R_T + 2)) (R_T + 2)
  have hSV_comp : IsCompact S_V := (isCompact_closedBall (0 : P) (R_P + 1)).prod isCompact_Icc
  let K_box : Set (ℝ × P × ℝ) := Icc 0 T ×ˢ S_V
  have hKbox_comp : IsCompact K_box := isCompact_Icc.prod hSV_comp
  obtain ⟨C, hC⟩ := hKbox_comp.exists_bound_of_continuousOn
    (hVcut_deriv_cd.continuousOn.mono (prod_mono le_rfl (subset_univ _)))
  have hVcut_out : ∀ t : ℝ, ∀ η : P, ∀ r : ℝ, (η, r) ∉ S_V → V_cut t η r = 0 := by
    intro t η r hout
    dsimp only [V_cut]
    by_cases hη_b : ‖η‖ ≤ R_P + 1
    · have hr_out : ¬(r ∈ Icc (-(R_T + 2)) (R_T + 2)) := fun hr_in ↦
        hout ⟨Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hη_b), hr_in⟩
      have hr_ge : R_T + 2 ≤ |r| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hr_out
        rcases hr_out with h1 | h2
        · exact le_abs.mpr (Or.inr (by linarith))
        · exact le_abs.mpr (Or.inl h2.le)
      simp [b_r.zero_of_le_dist (by simpa [Real.dist_eq] using hr_ge)]
    · have hη_gt : R_P + 1 < ‖η‖ := lt_of_not_ge hη_b
      simp [b_P.zero_of_le_dist (by simpa [dist_zero_right] using hη_gt.le)]
  refine ⟨V_cut, max C 0, le_max_right _ _, hVcut_cd, hVcut_deriv_cd, fun t ht η r₁ r₂ ↦ ?_,
    fun _ _ η hη r hr ↦ ?_, ⟨S_V, hSV_comp, fun t _ η r hout ↦ hVcut_out t η r hout⟩⟩
  · have hbound : ∀ r : ℝ, ‖deriv (V_cut t η) r‖ ≤ max C 0 := fun r ↦ by
      rw [Real.norm_eq_abs]
      by_cases hmem : (t, η, r) ∈ K_box
      · exact (hC (t, η, r) hmem).trans (le_max_left _ _)
      · have hzero : deriv (V_cut t η) r = 0 := by
          change deriv (fun y : ℝ ↦ V_cut t η y) r = 0
          rw [hderiv_eq t ht η r]
          by_cases hη_b : ‖η‖ ≤ R_P + 1
          · have hr_out : ¬(r ∈ Icc (-(R_T + 2)) (R_T + 2)) := fun hr_in ↦
              hmem ⟨ht, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hη_b), hr_in⟩
            have hr_ge : R_T + 2 ≤ |r| := by
              rw [mem_Icc, not_and_or, not_le, not_le] at hr_out
              rcases hr_out with h1 | h2
              · exact le_abs.mpr (Or.inr (by linarith))
              · exact le_abs.mpr (Or.inl h2.le)
            simp [b_r.zero_of_le_dist (by simpa [Real.dist_eq] using hr_ge), hdbr_zero r hr_ge]
          · have hη_gt : R_P + 1 < ‖η‖ := lt_of_not_ge hη_b
            simp [b_P.zero_of_le_dist (by simpa [dist_zero_right] using hη_gt.le)]
        rw [hzero, abs_zero]; exact le_max_right _ _
    have hV_slice : ContDiff ℝ 1 (V t η) :=
      contDiffOn_univ.mp (hV_cd.comp
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
        fun _ _ ↦ ⟨ht, mem_univ _⟩)
    have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y : ℝ ↦ b_P η * b_r y * V t η y)
      (f' := fun y : ℝ ↦ deriv (V_cut t η) y)
      (fun r _ ↦ by
        have hd := ((hbr_cd.differentiable one_ne_zero r).hasDerivAt.const_mul (b_P η)).mul
          (hV_slice.differentiable one_ne_zero r).hasDerivAt
        have hfun : ((fun y : ℝ ↦ b_P η * b_r y) * V t η) = V_cut t η := rfl
        rw [hfun] at hd
        exact hd.deriv ▸ hd.hasDerivWithinAt)
      (fun r _ ↦ hbound r)
      (mem_univ r₂) (mem_univ r₁)
    simpa only [Real.norm_eq_abs] using hmvt
  · have hη_ball : η ∈ Metric.closedBall (0 : P) R_P :=
      Metric.closedBall_subset_closedBall (le_max_left R_P₀ 1) (hRP₀ hη)
    have hr_ball : r ∈ Metric.closedBall (0 : ℝ) (R_T + 1) := by
      simpa [Real.dist_eq] using hr
    simp [V_cut, b_P.one_of_mem_closedBall hη_ball, b_r.one_of_mem_closedBall hr_ball]

end VelocityCutoff

end PaperLib.KineticTransport
