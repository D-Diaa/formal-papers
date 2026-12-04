module

public import PaperLib.Analysis.PDE.PseudomonotoneEvolution.Basic

import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.Algebra.Module.WeakSpace
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Finite-Dimensional Nonlinear Galerkin Approximations and Uniform Bounds

Finite-dimensional `C¹` existence (via Schauder's fixed-point theorem, Arzelà–Ascoli, and
radial-retraction exit-time trapping), uniform-in-dimension `L^∞(H)`, `W^{1,∞,∞}(H)`,
`W^{1,∞,2}(V)`, `L^∞(V)`, and `L^∞(V*)` a priori estimates, and weak subsequence extraction for
nonlinear Galerkin approximations of autonomous semi-coercive evolution equations on a Gelfand
triple.

## Main declarations

* `TauCeti.PDE.exists_hasDerivWithinAt_Icc_of_continuous_bounded`: global `C¹` Peano existence on
  `[0, T]` for globally bounded continuous vector fields on a finite-dimensional real normed space.
* `TauCeti.PDE.exists_nonlinearGalerkin_c1_solution`: global `C¹([0, T], V_n)` Galerkin existence
  on any finite-dimensional subspace `V_n` containing `u₀`.
* `TauCeti.PDE.continuousOn_rep_shift_norm_sq_le`: transfer of the `W^{1,∞,2}` temporal shift bound
  to any continuous representative on `[0, T]`.
* `TauCeti.PDE.nonlinearGalerkin_uniform_bounds`: uniform-in-`n` a priori estimates via difference
  quotients and initial compatibility.
* `TauCeti.PDE.tendsto_integral_apply_of_tendsto_toWeakSpace`,
  `TauCeti.PDE.ae_norm_le_of_tendsto_toWeakSpace_Lp`,
  `TauCeti.PDE.memLp_demicontinuous_comp`, `TauCeti.PDE.nonlinearGalerkin_weak_extract`:
  weak convergence and `L^∞` inheritance tools for Galerkin subsequences.
-/

@[expose] public section
noncomputable section

namespace TauCeti.PDE

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### Part 1: Interval FTC and finite-dimensional Peano ODE existence -/

section PeanoGalerkin

private lemma intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} {f f' : ℝ → E}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t) (hf' : ContinuousOn f' (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ∫ r in s..t, f' r = f t - f s :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right
    ((HasDerivWithinAt.continuousOn hf).mono (uIcc_subset_Icc hs ht))
    (fun r hr ↦ let hrIcc := Ioo_subset_Ioo (le_min hs.1 ht.1) (max_le hs.2 ht.2) hr
      ((hf r (Ioo_subset_Icc_self hrIcc)).hasDerivAt
        (Icc_mem_nhds hrIcc.1 hrIcc.2)).hasDerivWithinAt)
    ((hf'.mono (uIcc_subset_Icc hs ht)).intervalIntegrable)

/-- General `C¹` Grönwall energy estimate on `[0, τ]` for `‖ι (q t)‖² + α ∫₀ᵗ ‖q‖²`. -/
private lemma gronwall_energy_c1 {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H} {τ α β : ℝ} (hτ : 0 ≤ τ)
    (hα : 0 < α) (hβ : 0 ≤ β) {q q' : ℝ → V} {ψ : ℝ → ℝ}
    (hq_cont : ContinuousOn q (Icc 0 τ)) (hq'_cont : ContinuousOn q' (Icc 0 τ))
    (hψ_cont : ContinuousOn ψ (Icc 0 τ))
    (hq_deriv : ∀ s ∈ Icc 0 τ, HasDerivWithinAt q (q' s) (Icc 0 τ) s)
    (hψ_nn : ∀ s ∈ Icc 0 τ, 0 ≤ ψ s)
    (hpt : ∀ s ∈ Icc 0 τ,
      2 * ⟪ι (q s), ι (q' s)⟫_ℝ ≤ -α * ‖q s‖ ^ 2 + 2 * β * ‖ι (q s)‖ ^ 2 + ψ s) :
    ∀ t ∈ Icc 0 τ, ‖ι (q t)‖ ^ 2 + α * ∫ r in 0..t, ‖q r‖ ^ 2 ≤
      Real.exp (2 * β * τ) * (‖ι (q 0)‖ ^ 2 + ∫ r in 0..t, ψ r) := by
  have hnorm_deriv : ∀ s ∈ Icc 0 τ,
      HasDerivWithinAt (fun r ↦ ‖ι (q r)‖ ^ 2) (2 * ⟪ι (q s), ι (q' s)⟫_ℝ) (Icc 0 τ) s :=
    fun s hs ↦ (ι.hasFDerivAt.comp_hasDerivWithinAt s (hq_deriv s hs)).norm_sq
  have hnorm_cont' : ContinuousOn (fun s ↦ 2 * ⟪ι (q s), ι (q' s)⟫_ℝ) (Icc 0 τ) :=
    continuousOn_const.mul ((ι.continuous.comp_continuousOn hq_cont).inner
      (ι.continuous.comp_continuousOn hq'_cont))
  let χ : ℝ → ℝ := fun s ↦ ‖ι (q s)‖ ^ 2 + α * ∫ r in 0..s, ‖q r‖ ^ 2
  have hχ_cont : ContinuousOn χ (Icc 0 τ) :=
    ((ι.continuous.comp_continuousOn hq_cont).norm.pow 2).add (continuousOn_const.mul
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        ((hq_cont.norm.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self) (left_mem_Icc.2 hτ)))
  intro t ht
  have hsub_t : Icc 0 t ⊆ Icc 0 τ := Icc_subset_Icc_right ht.2
  have hbound : ∀ s ∈ Icc 0 t,
      χ s ≤ (‖ι (q 0)‖ ^ 2 + ∫ r in 0..t, ψ r) + 2 * β * ∫ r in 0..s, χ r := fun s hs ↦ by
    have hst : s ∈ Icc 0 τ := hsub_t hs
    have hsub_s : uIcc 0 s ⊆ Icc 0 τ := uIcc_subset_Icc (left_mem_Icc.2 hτ) hst
    have hid := intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc hnorm_deriv hnorm_cont'
      (left_mem_Icc.2 hτ) hst
    have hq_sub : ContinuousOn (fun r ↦ ‖q r‖ ^ 2) (uIcc 0 s) := (hq_cont.norm.pow 2).mono hsub_s
    have hι_sub : ContinuousOn (fun r ↦ ‖ι (q r)‖ ^ 2) (uIcc 0 s) :=
      ((ι.continuous.comp_continuousOn hq_cont).norm.pow 2).mono hsub_s
    have hψ_sub : ContinuousOn ψ (uIcc 0 s) := hψ_cont.mono hsub_s
    have hint_pt : ∫ r in 0..s, 2 * ⟪ι (q r), ι (q' r)⟫_ℝ ≤
        ∫ r in 0..s, (-α * ‖q r‖ ^ 2 + 2 * β * ‖ι (q r)‖ ^ 2 + ψ r) :=
      intervalIntegral.integral_mono_on hs.1 (hnorm_cont'.mono hsub_s).intervalIntegrable
        (((hq_sub.const_mul (-α)).add (hι_sub.const_mul (2 * β))).add hψ_sub).intervalIntegrable
        fun r hr ↦ hpt r ⟨hr.1, hr.2.trans hst.2⟩
    rw [intervalIntegral.integral_add ((hq_sub.intervalIntegrable.const_mul (-α)).add
        (hι_sub.intervalIntegrable.const_mul (2 * β))) hψ_sub.intervalIntegrable,
      intervalIntegral.integral_add (hq_sub.intervalIntegrable.const_mul (-α))
        (hι_sub.intervalIntegrable.const_mul (2 * β)),
      intervalIntegral.integral_const_mul (-α),
      intervalIntegral.integral_const_mul (2 * β)] at hint_pt
    have hψ_mono : ∫ r in 0..s, ψ r ≤ ∫ r in 0..t, ψ r :=
      intervalIntegral.integral_mono_interval (μ := volume) le_rfl hs.1 hs.2
        ((ae_restrict_iff' measurableSet_Ioc).2
          (Eventually.of_forall fun r hr ↦ hψ_nn r ⟨hr.1.le, hr.2.trans ht.2⟩))
        (hψ_cont.mono (uIcc_subset_Icc (left_mem_Icc.2 hτ) ht)).intervalIntegrable
    have hχ_mono : ∫ r in 0..s, ‖ι (q r)‖ ^ 2 ≤ ∫ r in 0..s, χ r :=
      intervalIntegral.integral_mono_on hs.1 hι_sub.intervalIntegrable
        (hχ_cont.mono hsub_s).intervalIntegrable
        fun r hr ↦ le_add_of_nonneg_right
          (mul_nonneg hα.le (intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ sq_nonneg _))
    have hβ_le := mul_le_mul_of_nonneg_left hχ_mono (by positivity : 0 ≤ 2 * β)
    dsimp [χ]; linarith
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral (hχ_cont.mono hsub_t) (by positivity)
    hbound t (right_mem_Icc.2 ht.1)
  have hψ_int_nn : 0 ≤ ∫ r in 0..t, ψ r :=
    intervalIntegral.integral_nonneg ht.1 fun r hr ↦ hψ_nn r ⟨hr.1, hr.2.trans ht.2⟩
  have hexp : Real.exp (2 * β * (t - 0)) ≤ Real.exp (2 * β * τ) :=
    Real.exp_le_exp.2 (by nlinarith [ht.1, ht.2])
  calc χ t ≤ (‖ι (q 0)‖ ^ 2 + ∫ r in 0..t, ψ r) * Real.exp (2 * β * (t - 0)) := hgron
    _ ≤ (‖ι (q 0)‖ ^ 2 + ∫ r in 0..t, ψ r) * Real.exp (2 * β * τ) := by gcongr
    _ = Real.exp (2 * β * τ) * (‖ι (q 0)‖ ^ 2 + ∫ r in 0..t, ψ r) := mul_comm _ _

/-- **Global Peano ODE existence for bounded continuous fields.** On a finite-dimensional real
normed space `E`, every jointly continuous globally bounded vector field `F : ℝ → E → E` admits a
continuous curve `y` on `ℝ` with `y 0 = x₀` solving `HasDerivWithinAt y (F t (y t)) (Icc 0 T) t`
for all `t ∈ Icc 0 T`. -/
theorem exists_hasDerivWithinAt_Icc_of_continuous_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    {F : ℝ → E → E} (hF_cont : Continuous (Function.uncurry F))
    (hF_bdd : ∀ t x, ‖F t x‖ ≤ L) (x₀ : E) :
    ∃ y : ℝ → E, Continuous y ∧ y 0 = x₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt y (F t (y t)) (Icc 0 T) t := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  let Lnn : ℝ≥0 := ⟨L, hL⟩
  let t₀' : Icc 0 T := ⟨0, left_mem_Icc.2 hT.le⟩
  let ext (γ : C(Icc 0 T, E)) (t : ℝ) : E := γ (projIcc 0 T hT.le t)
  have hext_cont (γ : C(Icc 0 T, E)) : Continuous (ext γ) := γ.continuous.comp continuous_projIcc
  have hint (γ : C(Icc 0 T, E)) (t : Icc 0 T) :
      IntervalIntegrable (fun τ ↦ F τ (ext γ τ)) volume 0 t.1 :=
    (hF_cont.comp (continuous_id.prodMk (hext_cont γ))).continuousOn.intervalIntegrable
  have hlip (γ : C(Icc 0 T, E)) :
      LipschitzWith Lnn (fun t : Icc 0 T ↦ x₀ + ∫ τ in 0..t.1, F τ (ext γ τ)) := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
    rw [dist_eq_norm, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hint γ t₁) (hint γ t₂),
      Subtype.dist_eq, Real.dist_eq]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ hF_bdd τ _
  let P (γ : C(Icc 0 T, E)) : C(Icc 0 T, E) :=
    ⟨fun t ↦ x₀ + ∫ τ in 0..t.1, F τ (ext γ τ), (hlip γ).continuous⟩
  have hPball (γ : C(Icc 0 T, E)) (t : Icc 0 T) : P γ t ∈ Metric.closedBall x₀ (L * T) := by
    rw [Metric.mem_closedBall]
    conv_lhs => rw [← show P γ t₀' = x₀ by simp [P, t₀']]
    calc dist (P γ t) (P γ t₀') ≤ Lnn * dist t t₀' := (hlip γ).dist_le_mul t t₀'
      _ = L * |t.1 - 0| := by
        change L * dist t t₀' = L * |t.1 - 0|; rw [Subtype.dist_eq, Real.dist_eq]
      _ ≤ L * T := by gcongr; rw [sub_zero, abs_of_nonneg t.2.1]; exact t.2.2
  have hP_cont : Continuous P := by
    refine continuous_iff_seqContinuous.mpr fun γ γ₀ hγ ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    let μ_I := volume.restrict (Ioc 0 T)
    let D : ℕ → ℝ → ℝ := fun n τ ↦ ‖F τ (ext (γ n) τ) - F τ (ext γ₀ τ)‖
    have hD_meas : ∀ n, AEStronglyMeasurable (D n) μ_I := fun n ↦
      ((hF_cont.comp (continuous_id.prodMk (hext_cont (γ n)))).sub
        (hF_cont.comp (continuous_id.prodMk (hext_cont γ₀)))).norm.aestronglyMeasurable
    have hD_bd : ∀ n, ∀ᵐ τ ∂μ_I, ‖D n τ‖ ≤ 2 * L := fun n ↦ ae_of_all _ fun τ ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (by linarith [hF_bdd τ (ext (γ n) τ), hF_bdd τ (ext γ₀ τ)])
    have hD_lim : ∀ᵐ τ ∂μ_I, Tendsto (fun n ↦ D n τ) atTop (𝓝 0) := ae_of_all _ fun τ ↦ by
      have hev : Tendsto (fun n ↦ ext (γ n) τ) atTop (𝓝 (ext γ₀ τ)) :=
        ((continuous_eval_const (projIcc 0 T hT.le τ)).tendsto γ₀).comp hγ
      have hf : Tendsto (fun n ↦ F τ (ext (γ n) τ)) atTop (𝓝 (F τ (ext γ₀ τ))) :=
        (hF_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp hev
      simpa [D] using tendsto_iff_norm_sub_tendsto_zero.1 hf
    have hdct := tendsto_integral_of_dominated_convergence (μ := μ_I) (fun _ ↦ 2 * L)
      hD_meas (integrable_const _) hD_bd hD_lim
    simp only [integral_zero] at hdct
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hdct ε hε
    refine ⟨N, fun n hn ↦ (ContinuousMap.dist_lt_iff hε).2 fun t ↦ ?_⟩
    change dist (P (γ n) t) (P γ₀ t) < ε
    rw [dist_eq_norm]
    have hsub : P (γ n) t - P γ₀ t = ∫ τ in 0..t.1, (F τ (ext (γ n) τ) - F τ (ext γ₀ τ)) := by
      simp only [P, ContinuousMap.coe_mk, add_sub_add_left_eq_sub]
      exact (intervalIntegral.integral_sub (hint (γ n) t) (hint γ₀ t)).symm
    have h1 : ‖P (γ n) t - P γ₀ t‖ ≤ ∫ τ in 0..t.1, D n τ :=
      hsub ▸ intervalIntegral.norm_integral_le_integral_norm t.2.1
    have h2 : ∫ τ in 0..t.1, D n τ ≤ ∫ τ in 0..T, D n τ :=
      intervalIntegral.integral_mono_interval (μ := volume) le_rfl t.2.1 t.2.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((hF_cont.comp (continuous_id.prodMk (hext_cont (γ n)))).sub
          (hF_cont.comp (continuous_id.prodMk (hext_cont γ₀)))).norm.continuousOn.intervalIntegrable
    have h3 : ∫ τ in 0..T, D n τ = ∫ τ, D n τ ∂μ_I := intervalIntegral.integral_of_le hT.le
    have h4 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h4
    linarith
  have hP_compact : IsCompact (closure (P '' Set.univ)) := by
    have hequi : Equicontinuous (fun γ : C(Icc 0 T, E) ↦ ⇑(P γ)) :=
      Metric.equicontinuous_of_continuity_modulus (fun r ↦ L * r)
        (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul L) (fun γ ↦ ⇑(P γ))
        fun x y γ ↦ by
          change dist (x₀ + ∫ τ in 0..x.1, F τ (ext γ τ))
            (x₀ + ∫ τ in 0..y.1, F τ (ext γ τ)) ≤ L * dist x y
          exact (hlip γ).dist_le_mul x y
    simpa only [image_univ] using ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi
      fun t ↦ ⟨Metric.closedBall x₀ (L * T), isCompact_closedBall x₀ (L * T), fun γ ↦ hPball γ t⟩
  obtain ⟨γ, -, hfix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    isClosed_univ convex_univ ⟨ContinuousMap.const _ x₀, mem_univ _⟩
    hP_cont.continuousOn (mapsTo_univ P Set.univ) hP_compact
  let y : ℝ → E := ext γ
  have hy_cont : Continuous y := hext_cont γ
  have hy_pic : ∀ t ∈ Icc 0 T, y t = ODE.picard F 0 x₀ y t := fun t ht ↦ by
    have ht_eq : P γ ⟨t, ht⟩ = γ ⟨t, ht⟩ := congrArg (· ⟨t, ht⟩) hfix.eq
    simpa only [P, ContinuousMap.coe_mk, ODE.picard_apply, y, ext,
      projIcc_of_mem hT.le ht] using ht_eq.symm
  refine ⟨y, hy_cont, by simpa [ODE.picard_apply] using hy_pic 0 (left_mem_Icc.2 hT.le),
    fun t ht ↦ ?_⟩
  exact (ODE.hasDerivWithinAt_picard_Icc (left_mem_Icc.2 hT.le) hF_cont.continuousOn
    hy_cont.continuousOn (fun _ _ ↦ mem_univ _) x₀ ht).congr hy_pic (hy_pic t ht)

private lemma galerkin_subspace_field_continuous {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {A : V → StrongDual ℝ V} (hA_demi : IsDemicontinuous A)
    (V_n : Submodule ℝ V) [FiniteDimensional ℝ V_n] :
    Continuous fun x : V_n ↦
      ((ContinuousLinearMap.compL ℝ V_n V ℝ).flip V_n.subtypeL) (A x.1) := by
  let R_dual : StrongDual ℝ V →L[ℝ] StrongDual ℝ V_n :=
    (ContinuousLinearMap.compL ℝ V_n V ℝ).flip V_n.subtypeL
  let b := Module.finBasis ℝ V_n
  have heq : (fun x : V_n ↦ R_dual (A x.1)) =
      fun x ↦ ∑ i, (A x.1 (b i).1) • (b.coord i).toContinuousLinearMap := by
    ext x v
    have hrep := congrArg Subtype.val (b.sum_repr v).symm
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hrep
    calc R_dual (A x.1) v = A x.1 v.1 := rfl
      _ = A x.1 (∑ i, b.repr v i • (b i).1) := by congr 1
      _ = ∑ i, b.repr v i * A x.1 (b i).1 := by simp only [map_sum, map_smul, smul_eq_mul]
      _ = (∑ i, (A x.1 (b i).1) • (b.coord i).toContinuousLinearMap) v := by
          simp [mul_comm]
  rw [heq]
  exact Finset.univ.induction_on continuous_const fun a s ha hs ↦ by
    have hterm : Continuous fun x : V_n ↦
        (A x.1 (b a).1) • (b.coord a).toContinuousLinearMap :=
      ((hA_demi (b a).1).comp continuous_subtype_val).smul continuous_const
    exact (hterm.add hs).congr fun x ↦ by simp [Finset.sum_insert ha]

private lemma galerkin_exit_time_trapping {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H} {T μ ω κ M_g C_n R_n : ℝ}
    {u₀ : V} {A : V → StrongDual ℝ V} {g₀ : ℝ → StrongDual ℝ V} {V_n : Submodule ℝ V}
    (hT : 0 < T) (hμ : 0 < μ) (hω : 0 ≤ ω) (hκ : 0 ≤ κ) (hC_n_pos : 0 < C_n)
    (hcoe : ∀ v : V, μ * ‖v‖ ^ 2 - ω * ‖ι v‖ ^ 2 - κ ≤ A v v)
    (hMg : ∀ t ∈ Icc 0 T, ‖g₀ t‖ ≤ M_g)
    (hnorm_n : ∀ x : V_n, ‖x‖ ≤ C_n * ‖ι x.1‖)
    {B_H : ℝ} (hB_H : B_H = Real.exp (2 * ω * T) * (‖ι u₀‖ ^ 2 + (2 * κ + μ⁻¹ * M_g ^ 2) * T))
    (hR_n : R_n = C_n * √B_H + 1)
    {F : ℝ → V_n → V_n} (hF_cont : Continuous (Function.uncurry F))
    {hu₀_mem : u₀ ∈ V_n} {u : ℝ → V_n} (hu_cont : Continuous u) (hu0 : u 0 = ⟨u₀, hu₀_mem⟩)
    (hu_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (F t (u t)) (Icc 0 T) t)
    (hF_gal : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ R_n → ∀ v ∈ V_n,
      ⟪ι (F t (u t)).1, ι v⟫_ℝ + A (u t).1 v = g₀ t v) :
    ∀ t ∈ Icc 0 T, ‖u t‖ < R_n := by
  have hMg_nn : 0 ≤ M_g := (norm_nonneg (g₀ 0)).trans (hMg 0 (left_mem_Icc.2 hT.le))
  have hB_H_nn : 0 ≤ B_H := by rw [hB_H]; positivity
  have hu0_bound : ‖u 0‖ < R_n := by
    have hι0_sq : ‖ι u₀‖ ^ 2 ≤ B_H := by
      rw [hB_H]
      have hexp : (1 : ℝ) ≤ Real.exp (2 * ω * T) := Real.one_le_exp (by positivity)
      nlinarith [show (0 : ℝ) ≤ (2 * κ + μ⁻¹ * M_g ^ 2) * T by positivity]
    calc ‖u 0‖ ≤ C_n * ‖ι (u 0).1‖ := hnorm_n (u 0)
      _ = C_n * ‖ι u₀‖ := by rw [hu0]
      _ ≤ C_n * √B_H := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hι0_sq) hC_n_pos.le
      _ < R_n := by linarith
  by_contra! h_exit
  let S : Set ℝ := {t ∈ Icc 0 T | R_n ≤ ‖u t‖}
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
  set τ : ℝ := sInf S
  have hτ_mem : τ ∈ S :=
    (isClosed_Icc.inter (isClosed_le continuous_const hu_cont.norm)).csInf_mem h_exit hS_bdd
  have hτ_pos : 0 < τ := by
    rcases hτ_mem.1.1.eq_or_lt with h0 | hpos
    · exfalso; rw [← h0] at hτ_mem; exact hu0_bound.not_ge hτ_mem.2
    · exact hpos
  have h_pre_le : ∀ t ∈ Icc 0 τ, ‖u t‖ ≤ R_n := fun t ht ↦ by
    rcases ht.2.eq_or_lt with rfl | hlt
    · have hIco_sub : Ico 0 τ ⊆ {s | ‖u s‖ ≤ R_n} := fun s hs ↦
        (not_le.1 fun hge ↦
          (notMem_of_lt_csInf hs.2 hS_bdd) ⟨⟨hs.1, hs.2.le.trans hτ_mem.1.2⟩, hge⟩).le
      exact (isClosed_le hu_cont.norm continuous_const).closure_subset_iff.2 hIco_sub
        (by rw [closure_Ico hτ_pos.ne]; exact ⟨ht.1, le_rfl⟩)
    · exact (not_le.1 fun hge ↦ (notMem_of_lt_csInf hlt hS_bdd)
        ⟨⟨ht.1, hlt.le.trans hτ_mem.1.2⟩, hge⟩).le
  have hpt : ∀ s ∈ Icc 0 τ, 2 * ⟪ι (u s).1, ι (F s (u s)).1⟫_ℝ ≤
      -μ * ‖(u s).1‖ ^ 2 + 2 * ω * ‖ι (u s).1‖ ^ 2 + (2 * κ + μ⁻¹ * M_g ^ 2) := fun s hs ↦ by
    have heq := hF_gal s ⟨hs.1, hs.2.trans hτ_mem.1.2⟩ (h_pre_le s hs) (u s).1 (u s).2
    have hA := hcoe (u s).1
    have hgs : g₀ s (u s).1 ≤ M_g * ‖(u s).1‖ :=
      (le_abs_self _).trans ((g₀ s).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right (hMg s ⟨hs.1, hs.2.trans hτ_mem.1.2⟩) (norm_nonneg _)))
    have hyoung : 0 ≤ μ⁻¹ * (M_g - μ * ‖(u s).1‖) ^ 2 := by positivity
    have hμμ : μ⁻¹ * μ = 1 := inv_mul_cancel₀ hμ.ne'
    have hcomm : ⟪ι (u s).1, ι (F s (u s)).1⟫_ℝ = ⟪ι (F s (u s)).1, ι (u s).1⟫_ℝ :=
      real_inner_comm _ _
    nlinarith
  have henergy := gronwall_energy_c1 hτ_pos.le hμ hω
    (continuous_subtype_val.comp hu_cont).continuousOn
    (continuous_subtype_val.comp (hF_cont.comp (continuous_id.prodMk hu_cont))).continuousOn
    continuousOn_const (fun t ht ↦ V_n.subtypeL.hasFDerivAt.comp_hasDerivWithinAt t
      ((hu_deriv t ⟨ht.1, ht.2.trans hτ_mem.1.2⟩).mono (Icc_subset_Icc_right hτ_mem.1.2)))
    (fun _ _ ↦ by positivity) hpt τ (right_mem_Icc.2 hτ_pos.le)
  dsimp only [Function.comp_def] at henergy
  have hιτ_sq : ‖ι (u τ).1‖ ^ 2 ≤ B_H := by
    have h1 : 0 ≤ μ * ∫ r in 0..τ, ‖(u r).1‖ ^ 2 :=
      mul_nonneg hμ.le (intervalIntegral.integral_nonneg hτ_pos.le fun _ _ ↦ sq_nonneg _)
    have h2 : Real.exp (2 * ω * τ) ≤ Real.exp (2 * ω * T) :=
      Real.exp_le_exp.2 (by nlinarith [hτ_pos.le, hτ_mem.1.2])
    have h3 : ‖ι (u 0).1‖ ^ 2 + ∫ _ in 0..τ, (2 * κ + μ⁻¹ * M_g ^ 2) ≤
        ‖ι u₀‖ ^ 2 + (2 * κ + μ⁻¹ * M_g ^ 2) * T := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hu0, mul_comm τ]
      gcongr; exact hτ_mem.1.2
    have h4 : Real.exp (2 * ω * τ) *
          (‖ι (u 0).1‖ ^ 2 + ∫ _ in 0..τ, (2 * κ + μ⁻¹ * M_g ^ 2)) ≤ B_H := by
      rw [hB_H]
      have h_int_nn : 0 ≤ ∫ _ in 0..τ, (2 * κ + μ⁻¹ * M_g ^ 2) :=
        intervalIntegral.integral_nonneg hτ_pos.le fun _ _ ↦ by positivity
      exact mul_le_mul h2 h3 (add_nonneg (sq_nonneg _) h_int_nn) (Real.exp_pos _).le
    linarith
  have hτ_lt : ‖u τ‖ < R_n := by
    calc ‖u τ‖ ≤ C_n * ‖ι (u τ).1‖ := hnorm_n (u τ)
      _ ≤ C_n * √B_H := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hιτ_sq) hC_n_pos.le
      _ < R_n := by linarith
  exact hτ_lt.not_ge hτ_mem.2

/-- **Global `C¹` Galerkin existence.** On any finite-dimensional subspace `V_n ⊆ V` containing
`u₀`, for a demicontinuous bounded operator `A` satisfying a quadratic lower bound and continuous
forcing `g₀`, the finite-dimensional Galerkin ODE admits a global `C¹([0, T], V_n)` solution with
`y 0 = u₀`. -/
theorem exists_nonlinearGalerkin_c1_solution {V H : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H}
    (hι : Function.Injective ι) {T : ℝ} (hT : 0 < T) {A : V → StrongDual ℝ V}
    (hA_demi : IsDemicontinuous A) (hA_bdd : IsBoundedOperator A) {μ ω κ : ℝ} (hμ : 0 < μ)
    (hω : 0 ≤ ω) (hκ : 0 ≤ κ) (hcoe : ∀ v : V, μ * ‖v‖ ^ 2 - ω * ‖ι v‖ ^ 2 - κ ≤ A v v)
    {g₀ : ℝ → StrongDual ℝ V} (hg₀ : ContinuousOn g₀ (Icc 0 T)) {u₀ : V}
    (V_n : Submodule ℝ V) [FiniteDimensional ℝ V_n] (hu₀ : u₀ ∈ V_n) :
    ∃ y y' : ℝ → V, Continuous y ∧ Continuous y' ∧ (∀ t, y t ∈ V_n) ∧ (∀ t, y' t ∈ V_n) ∧
      y 0 = u₀ ∧ (∀ t ∈ Icc 0 T, HasDerivWithinAt y (y' t) (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T, ∀ v ∈ V_n, ⟪ι (y' t), ι v⟫_ℝ + A (y t) v = g₀ t v := by
  let _ : CompleteSpace V_n := FiniteDimensional.completeSpace ℝ V_n
  let ι_n : V_n →L[ℝ] H := ι.comp V_n.subtypeL
  obtain ⟨G_n, hG_n⟩ := ContinuousLinearMap.isInvertible_of_injective
    (ι_n.gelfandDual_comp_injective_iff.2 (hι.comp Subtype.coe_injective))
  have hG_n_apply : ∀ x y : V_n, G_n x y = ⟪ι x.1, ι y.1⟫_ℝ := fun x y ↦ by
    simpa [ι_n] using congr($hG_n x y)
  obtain ⟨G_inv, hG_inv⟩ : ∃ G_inv : StrongDual ℝ V_n →L[ℝ] V_n, G_inv = G_n.symm := ⟨_, rfl⟩
  have hC_n_pos : 0 < ‖G_inv‖ * ‖ι‖ + 1 := by positivity
  have hnorm_n : ∀ x : V_n, ‖x‖ ≤ (‖G_inv‖ * ‖ι‖ + 1) * ‖ι x.1‖ := fun x ↦ by
    have hGx : ‖G_n x‖ ≤ ‖ι‖ * ‖ι x.1‖ := ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      fun y ↦ by
        rw [hG_n_apply, Real.norm_eq_abs]
        calc |⟪ι x.1, ι y.1⟫_ℝ| ≤ ‖ι x.1‖ * ‖ι y.1‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖ι x.1‖ * (‖ι‖ * ‖y‖) := by gcongr; exact ι.le_opNorm y.1
          _ = ‖ι‖ * ‖ι x.1‖ * ‖y‖ := by ring
    calc ‖x‖ = ‖G_inv (G_n x)‖ := by simp [hG_inv]
      _ ≤ ‖G_inv‖ * ‖G_n x‖ := G_inv.le_opNorm _
      _ ≤ ‖G_inv‖ * (‖ι‖ * ‖ι x.1‖) := by gcongr
      _ ≤ (‖G_inv‖ * ‖ι‖ + 1) * ‖ι x.1‖ := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  obtain ⟨M_g', hMg'⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₀
  have hMg_nn : 0 ≤ max M_g' 0 := le_max_right _ _
  have hMg : ∀ t ∈ Icc 0 T, ‖g₀ t‖ ≤ max M_g' 0 := fun t ht ↦ (hMg' t ht).trans (le_max_left _ _)
  obtain ⟨B_H, hB_H⟩ : ∃ B_H : ℝ,
      B_H = Real.exp (2 * ω * T) * (‖ι u₀‖ ^ 2 + (2 * κ + μ⁻¹ * (max M_g' 0) ^ 2) * T) :=
    ⟨_, rfl⟩
  have hB_H_nn : 0 ≤ B_H := by rw [hB_H]; positivity
  obtain ⟨R_n, hR_n⟩ : ∃ R_n : ℝ, R_n = (‖G_inv‖ * ‖ι‖ + 1) * √B_H + 1 := ⟨_, rfl⟩
  have hR_n_pos : 0 < R_n := by rw [hR_n]; positivity
  let R_dual : StrongDual ℝ V →L[ℝ] StrongDual ℝ V_n :=
    (ContinuousLinearMap.compL ℝ V_n V ℝ).flip V_n.subtypeL
  let g₀_ext : ℝ → StrongDual ℝ V := fun t ↦ g₀ (projIcc 0 T hT.le t)
  have hg₀_ext_cont : Continuous g₀_ext :=
    hg₀.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t ↦ (projIcc 0 T hT.le t).2
  have hA_n_cont : Continuous (fun x : V_n ↦ R_dual (A x.1)) :=
    galerkin_subspace_field_continuous hA_demi V_n
  obtain ⟨F, hF⟩ : ∃ F : ℝ → V_n → V_n,
      ∀ t x, F t x = G_inv (R_dual (g₀_ext t) - R_dual (A (TauCeti.radialRetraction R_n x).1)) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hF_cont : Continuous (Function.uncurry F) := by
    have heq : Function.uncurry F = fun p : ℝ × V_n ↦
        G_inv (R_dual (g₀_ext p.1) - R_dual (A (TauCeti.radialRetraction R_n p.2).1)) := by
      funext ⟨t, x⟩; exact hF t x
    rw [heq]
    exact G_inv.continuous.comp ((R_dual.continuous.comp (hg₀_ext_cont.comp continuous_fst)).sub
      (hA_n_cont.comp ((TauCeti.lipschitzWith_radialRetraction hR_n_pos.le).continuous.comp
        continuous_snd)))
  obtain ⟨M_A', hMA'⟩ := hA_bdd.exists_norm_le R_n
  have hF_bdd : ∀ t x, ‖F t x‖ ≤ ‖G_inv‖ * (max M_g' 0 + max M_A' 0) := fun t x ↦ by
    rw [hF t x]
    have hret_norm : ‖(TauCeti.radialRetraction R_n x).1‖ ≤ R_n := by
      change ‖TauCeti.radialRetraction R_n x‖ ≤ R_n
      rw [TauCeti.norm_radialRetraction hR_n_pos.le]; exact min_le_right _ _
    have hg_le : ‖R_dual (g₀_ext t)‖ ≤ max M_g' 0 := by
      have hR_le : ‖R_dual‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ℓ ↦
        ContinuousLinearMap.opNorm_le_bound (R_dual ℓ) (by positivity) fun v ↦ by
          simpa [R_dual, one_mul] using ℓ.le_opNorm v.1
      calc ‖R_dual (g₀_ext t)‖ ≤ ‖R_dual‖ * ‖g₀_ext t‖ := R_dual.le_opNorm _
        _ ≤ 1 * max M_g' 0 := mul_le_mul hR_le (hMg _ (projIcc 0 T hT.le t).2)
            (norm_nonneg _) zero_le_one
        _ = max M_g' 0 := one_mul _
    have hA_le : ‖R_dual (A (TauCeti.radialRetraction R_n x).1)‖ ≤ max M_A' 0 :=
      ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun v ↦
        ((A _).le_opNorm v.1).trans (mul_le_mul ((hMA' _ hret_norm).trans (le_max_left _ _))
          le_rfl (norm_nonneg _) (le_max_right _ _))
    calc ‖G_inv (R_dual (g₀_ext t) - R_dual (A (TauCeti.radialRetraction R_n x).1))‖
        ≤ ‖G_inv‖ * ‖R_dual (g₀_ext t) - R_dual (A (TauCeti.radialRetraction R_n x).1)‖ :=
          G_inv.le_opNorm _
      _ ≤ ‖G_inv‖ * (‖R_dual (g₀_ext t)‖ + ‖R_dual (A (TauCeti.radialRetraction R_n x).1)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ ‖G_inv‖ * (max M_g' 0 + max M_A' 0) := by gcongr
  obtain ⟨u, hu_cont, hu0, hu_deriv⟩ := exists_hasDerivWithinAt_Icc_of_continuous_bounded hT
    (by positivity) hF_cont hF_bdd ⟨u₀, hu₀⟩
  have hF_gal : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ R_n → ∀ v ∈ V_n,
      ⟪ι (F t (u t)).1, ι v⟫_ℝ + A (u t).1 v = g₀ t v := fun t ht hbd v hv ↦ by
    have hF_eq : G_n (F t (u t)) = R_dual (g₀_ext t) - R_dual (A (u t).1) := by
      rw [hF t (u t), hG_inv, TauCeti.radialRetraction_of_norm_le hbd]
      exact G_n.apply_symm_apply _
    have happly := congrArg (fun ℓ : StrongDual ℝ V_n ↦ ℓ ⟨v, hv⟩) hF_eq
    rw [hG_n_apply] at happly
    have hg_eq : g₀_ext t = g₀ t := by simp [g₀_ext, projIcc_of_mem hT.le ht]
    simp only [sub_apply, R_dual, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, hg_eq] at happly
    linarith
  have hu_stay := galerkin_exit_time_trapping hT hμ hω hκ hC_n_pos hcoe hMg hnorm_n hB_H hR_n
    hF_cont hu_cont hu0 hu_deriv hF_gal
  exact ⟨fun t ↦ (u t).1, fun t ↦ (F t (u t)).1, continuous_subtype_val.comp hu_cont,
    continuous_subtype_val.comp (hF_cont.comp (continuous_id.prodMk hu_cont)),
    fun t ↦ (u t).2, fun t ↦ (F t (u t)).2, by simp [hu0],
    fun t ht ↦ V_n.subtypeL.hasFDerivAt.comp_hasDerivWithinAt t (hu_deriv t ht),
    fun t ht ↦ hF_gal t ht (hu_stay t ht).le⟩

end PeanoGalerkin

/-! ### Part 2: Uniform temporal regularity and `L^∞` a priori bounds -/

section UniformBounds

/-- Transfer the `W^{1,∞,2}` shift inequality from `isW1pqOn_continuousOn_and_shift_eLpNorm_le`
to any continuous representative `g₀` of `g` on `[0, T]`. -/
theorem continuousOn_rep_shift_norm_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {g g' g₀ : ℝ → E}
    (hg : IsW1pqOn (ContinuousLinearMap.id ℝ E) 0 T ⊤ 2 g g')
    (hg₀_cont : ContinuousOn g₀ (Icc 0 T)) (hg₀_ae : g =ᵐ[volume.restrict (Ioo 0 T)] g₀) :
    ∀ h : ℝ, 0 < h → h ≤ T →
      ∫ t in Ioo 0 (T - h), ‖g₀ (t + h) - g₀ t‖ ^ 2 ≤ h ^ 2 * ∫ t in Ioo 0 T, ‖g' t‖ ^ 2 := by
  intro h hh hhT
  obtain ⟨g₁, hg₁_cont, hg₁_ae, -, hshift⟩ :=
    isW1pqOn_continuousOn_and_shift_eLpNorm_le hT hh (by linarith) hg
  have hEqOn : EqOn g₀ g₁ (Icc 0 T) :=
    (Measure.eqOn_open_of_ae_eq (hg₀_ae.symm.trans hg₁_ae) isOpen_Ioo
      (hg₀_cont.mono Ioo_subset_Icc_self) (hg₁_cont.mono Ioo_subset_Icc_self)).of_subset_closure
      hg₀_cont hg₁_cont Ioo_subset_Icc_self (closure_Ioo hT.ne).ge
  have heq_int : ∫ t in Ioo 0 (T - h), ‖g₀ (t + h) - g₀ t‖ ^ 2 =
      ∫ t in Ioo 0 (T - h), ‖g₁ (t + h) - g₁ t‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [hEqOn ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      hEqOn ⟨ht.1.le, ht.2.le.trans (by linarith)⟩]
  rwa [heq_int]

/-- **Uniform-in-dimension Galerkin a priori bounds.** Every `C¹([0, T], V_n)` Galerkin solution
satisfies uniform bounds (independent of `V_n`) in `L^∞(0, T; H)`, `W^{1,∞,∞}(0, T; H, H)`,
`W^{1,∞,2}(0, T; V, V)`, `L^∞(0, T; V)`, and `L^∞(0, T; V*)`. -/
theorem nonlinearGalerkin_uniform_bounds {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H}
    {A : V → StrongDual ℝ V} (hA_bdd : IsBoundedOperator A) {T : ℝ} (hT : 0 < T)
    {μ ω κ μ_V ω_H M_g G_2 : ℝ} (hμ : 0 < μ) (hω : 0 ≤ ω) (hκ : 0 ≤ κ)
    (hμ_V : 0 < μ_V) (hω_H : 0 < ω_H)
    (hcoe : ∀ v : V, μ * ‖v‖ ^ 2 - ω * ‖ι v‖ ^ 2 - κ ≤ A v v)
    (hmon : ∀ u v : V, μ_V * ‖u - v‖ ^ 2 - ω_H * ‖ι (u - v)‖ ^ 2 ≤ (A u - A v) (u - v))
    {g₀ : ℝ → StrongDual ℝ V} (hg₀_cont : ContinuousOn g₀ (Icc 0 T))
    (hMg : ∀ t ∈ Icc 0 T, ‖g₀ t‖ ≤ M_g)
    (hshift : ∀ h : ℝ, 0 < h → h ≤ T →
      ∫ s in Ioo 0 (T - h), ‖g₀ (s + h) - g₀ s‖ ^ 2 ≤ h ^ 2 * G_2)
    {u₀ : V} {w₀ : H} (hw₀ : ι.gelfandDual w₀ = g₀ 0 - A u₀) :
    ∃ B_H B_1 B_2 C_V M_A : ℝ, 0 ≤ B_H ∧ 0 ≤ B_1 ∧ 0 ≤ B_2 ∧ 0 ≤ C_V ∧ 0 ≤ M_A ∧
      ∀ (V_n : Submodule ℝ V) (y y' : ℝ → V),
        (∀ t, y t ∈ V_n) → (∀ t, y' t ∈ V_n) → Continuous y → Continuous y' → y 0 = u₀ →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt y (y' t) (Icc 0 T) t) →
        (∀ t ∈ Icc 0 T, ∀ v ∈ V_n, ⟪ι (y' t), ι v⟫_ℝ + A (y t) v = g₀ t v) →
        (∀ t ∈ Icc 0 T, ‖ι (y t)‖ ^ 2 ≤ B_H) ∧
        (∀ t ∈ Icc 0 T, ‖ι (y' t)‖ ^ 2 ≤ B_1) ∧
        (∫ s in Ioo 0 T, ‖y' s‖ ^ 2 ≤ B_2) ∧
        (∀ t ∈ Icc 0 T, ‖y t‖ ≤ C_V) ∧
        (∀ t ∈ Icc 0 T, ‖A (y t)‖ ≤ M_A) := by
  have hG_2_nn : 0 ≤ G_2 := by
    have h := hshift (T / 2) (half_pos hT) (by linarith)
    have hnn : 0 ≤ ∫ s in Ioo 0 (T - T / 2), ‖g₀ (s + T / 2) - g₀ s‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
    nlinarith [sq_pos_of_pos (half_pos hT)]
  let B_H : ℝ := Real.exp (2 * ω * T) * (‖ι u₀‖ ^ 2 + (2 * κ + μ⁻¹ * M_g ^ 2) * T)
  let B_1 : ℝ := Real.exp (2 * ω_H * T) * (‖w₀‖ ^ 2 + μ_V⁻¹ * G_2)
  let B_2 : ℝ := μ_V⁻¹ * B_1
  let C_Vsq : ℝ := ω * B_H + κ + (2 * μ)⁻¹ * M_g ^ 2 + √B_1 * √B_H
  let C_V : ℝ := √(2 * C_Vsq / μ)
  obtain ⟨M_A', hMA'⟩ := hA_bdd.exists_norm_le C_V
  let M_A : ℝ := max M_A' 0
  have hMg_nn : 0 ≤ M_g := (norm_nonneg (g₀ 0)).trans (hMg 0 (left_mem_Icc.2 hT.le))
  refine ⟨B_H, B_1, B_2, C_V, M_A, by positivity, by positivity, by positivity,
    Real.sqrt_nonneg _, le_max_right _ _, fun V_n y y' hy_mem hy'_mem hy_cont hy'_cont hy0
      hy_deriv hgal ↦ ?_⟩
  have hy_H : ∀ t ∈ Icc 0 T, ‖ι (y t)‖ ^ 2 ≤ B_H := fun t ht ↦ by
    have hpt : ∀ s ∈ Icc 0 T, 2 * ⟪ι (y s), ι (y' s)⟫_ℝ ≤
        -μ * ‖y s‖ ^ 2 + 2 * ω * ‖ι (y s)‖ ^ 2 + (2 * κ + μ⁻¹ * M_g ^ 2) := fun s hs ↦ by
      have heq := hgal s hs (y s) (hy_mem s)
      have hA := hcoe (y s)
      have hgs : g₀ s (y s) ≤ M_g * ‖y s‖ :=
        (le_abs_self _).trans ((g₀ s).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right (hMg s hs) (norm_nonneg _)))
      have hyoung : 0 ≤ μ⁻¹ * (M_g - μ * ‖y s‖) ^ 2 := by positivity
      have hμμ : μ⁻¹ * μ = 1 := inv_mul_cancel₀ hμ.ne'
      have hcomm : ⟪ι (y s), ι (y' s)⟫_ℝ = ⟪ι (y' s), ι (y s)⟫_ℝ := real_inner_comm _ _
      nlinarith
    have he := gronwall_energy_c1 hT.le hμ hω hy_cont.continuousOn hy'_cont.continuousOn
      continuousOn_const hy_deriv (fun _ _ ↦ by positivity) hpt t ht
    have hnn : 0 ≤ μ * ∫ r in 0..t, ‖y r‖ ^ 2 :=
      mul_nonneg hμ.le (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _)
    have hconst : ‖ι (y 0)‖ ^ 2 + ∫ _ in 0..t, (2 * κ + μ⁻¹ * M_g ^ 2) ≤
        ‖ι u₀‖ ^ 2 + (2 * κ + μ⁻¹ * M_g ^ 2) * T := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hy0, mul_comm t]
      gcongr; exact ht.2
    calc ‖ι (y t)‖ ^ 2 ≤ Real.exp (2 * ω * T) *
            (‖ι (y 0)‖ ^ 2 + ∫ _ in 0..t, (2 * κ + μ⁻¹ * M_g ^ 2)) := by linarith
      _ ≤ B_H := mul_le_mul_of_nonneg_left hconst (Real.exp_pos _).le
  have hy'0 : ‖ι (y' 0)‖ ^ 2 ≤ ‖w₀‖ ^ 2 := by
    have heq0 := hgal 0 (left_mem_Icc.2 hT.le) (y' 0) (hy'_mem 0)
    rw [hy0, real_inner_self_eq_norm_sq] at heq0
    have hcomp : ‖ι (y' 0)‖ ^ 2 = ⟪w₀, ι (y' 0)⟫_ℝ := by
      have hw_app := congrArg (fun ℓ : StrongDual ℝ V ↦ ℓ (y' 0)) hw₀
      simp only [ContinuousLinearMap.gelfandDual_apply, sub_apply] at hw_app
      linarith
    have hcs : ⟪w₀, ι (y' 0)⟫_ℝ ≤ ‖w₀‖ * ‖ι (y' 0)‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    nlinarith [sq_nonneg (‖w₀‖ - ‖ι (y' 0)‖)]
  let hseq : ℕ → ℝ := fun k ↦ (T / 2) / ((k : ℝ) + 1)
  have hh_pos : ∀ k : ℕ, 0 < hseq k := fun k ↦ by positivity
  have hh_lt : ∀ k : ℕ, hseq k < T := fun k ↦
    calc hseq k ≤ T / 2 / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one
          (by linarith [Nat.cast_nonneg (α := ℝ) k])
      _ = T / 2 := div_one _
      _ < T := half_lt_self hT
  have hh_tend : Tendsto hseq atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hshift_bound : ∀ {h : ℝ} (hh : 0 < h) (hhT : h < T) {t : ℝ} (ht : t ∈ Icc 0 (T - h)),
      ‖ι (h⁻¹ • (y (t + h) - y t))‖ ^ 2 + μ_V * ∫ s in 0..t, ‖h⁻¹ • (y (s + h) - y s)‖ ^ 2 ≤
        Real.exp (2 * ω_H * T) * (‖ι (h⁻¹ • (y h - y 0))‖ ^ 2 + μ_V⁻¹ * G_2) := by
    intro h hh hhT t ht
    let q : ℝ → V := fun s ↦ h⁻¹ • (y (s + h) - y s)
    let q' : ℝ → V := fun s ↦ h⁻¹ • (y' (s + h) - y' s)
    have hq_cont : Continuous q :=
      continuous_const.smul ((hy_cont.comp (continuous_id.add continuous_const)).sub hy_cont)
    have hq'_cont : Continuous q' :=
      continuous_const.smul ((hy'_cont.comp (continuous_id.add continuous_const)).sub hy'_cont)
    have hq_deriv : ∀ s ∈ Icc 0 (T - h), HasDerivWithinAt q (q' s) (Icc 0 (T - h)) s :=
      fun s hs ↦ by
        have h1 : HasDerivWithinAt (fun r ↦ y (r + h)) (y' (s + h)) (Icc 0 (T - h)) s := by
          have h_add : HasDerivWithinAt (fun r ↦ r + h) 1 (Icc 0 (T - h)) s :=
            (hasDerivWithinAt_id s (Icc 0 (T - h))).add_const h
          have hcomp := (hy_deriv (s + h) ⟨by linarith [hs.1], by linarith [hs.2]⟩).scomp s
            h_add (show MapsTo (fun r ↦ r + h) (Icc 0 (T - h)) (Icc 0 T) from
              fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩)
          simpa only [Function.comp_def, one_smul] using hcomp
        exact (h1.sub ((hy_deriv s ⟨hs.1, hs.2.trans (by linarith)⟩).mono
          (Icc_subset_Icc_right (by linarith)))).const_smul h⁻¹
    have hdg_cont :
        ContinuousOn (fun s ↦ μ_V⁻¹ * ‖h⁻¹ • (g₀ (s + h) - g₀ s)‖ ^ 2) (Icc 0 (T - h)) :=
      continuousOn_const.mul ((((hg₀_cont.comp (continuousOn_id.add continuousOn_const)
        fun s hs ↦ ⟨by dsimp; linarith [hs.1], by dsimp; linarith [hs.2]⟩).sub
        (hg₀_cont.mono (Icc_subset_Icc_right (by linarith)))).const_smul h⁻¹).norm.pow 2)
    have hpt : ∀ s ∈ Icc 0 (T - h), 2 * ⟪ι (q s), ι (q' s)⟫_ℝ ≤
        -μ_V * ‖q s‖ ^ 2 + 2 * ω_H * ‖ι (q s)‖ ^ 2 + μ_V⁻¹ * ‖h⁻¹ • (g₀ (s + h) - g₀ s)‖ ^ 2 :=
      fun s hs ↦ by
        have hqs : q s ∈ V_n := V_n.smul_mem h⁻¹ (V_n.sub_mem (hy_mem (s + h)) (hy_mem s))
        have heq1 := hgal (s + h) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (q s) hqs
        have heq0 := hgal s ⟨hs.1, hs.2.trans (by linarith)⟩ (q s) hqs
        have hdiff_eq : ⟪ι (q' s), ι (q s)⟫_ℝ + h⁻¹ * (A (y (s + h)) - A (y s)) (q s) =
            (h⁻¹ • (g₀ (s + h) - g₀ s)) (q s) := by
          have hl : ⟪ι (q' s), ι (q s)⟫_ℝ =
              h⁻¹ * (⟪ι (y' (s + h)), ι (q s)⟫_ℝ - ⟪ι (y' s), ι (q s)⟫_ℝ) := by
            simp only [q', map_smul, map_sub, inner_smul_left, inner_sub_left, RCLike.conj_to_real]
          rw [hl, sub_apply, smul_apply, sub_apply, smul_eq_mul, ← mul_add]
          congr 1; linarith
        have hA_diff : μ_V * ‖q s‖ ^ 2 - ω_H * ‖ι (q s)‖ ^ 2 ≤
            h⁻¹ * (A (y (s + h)) - A (y s)) (q s) := by
          have hm := hmon (y (s + h)) (y s)
          have hscal : h⁻¹ * (A (y (s + h)) - A (y s)) (q s) =
              (h⁻¹) ^ 2 * (A (y (s + h)) - A (y s)) (y (s + h) - y s) := by
            simp only [q, map_smul, smul_eq_mul]; ring
          have hn1 : ‖q s‖ ^ 2 = (h⁻¹) ^ 2 * ‖y (s + h) - y s‖ ^ 2 := by
            simp only [q, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le), mul_pow]
          have hn2 : ‖ι (q s)‖ ^ 2 = (h⁻¹) ^ 2 * ‖ι (y (s + h) - y s)‖ ^ 2 := by
            simp only [q, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le), mul_pow]
          rw [hscal, hn1, hn2]
          have hh2 : (0 : ℝ) ≤ (h⁻¹) ^ 2 := by positivity
          nlinarith
        have hgs : (h⁻¹ • (g₀ (s + h) - g₀ s)) (q s) ≤ ‖h⁻¹ • (g₀ (s + h) - g₀ s)‖ * ‖q s‖ :=
          (le_abs_self _).trans ((h⁻¹ • (g₀ (s + h) - g₀ s)).le_opNorm (q s))
        have hyoung : 0 ≤ μ_V⁻¹ * (‖h⁻¹ • (g₀ (s + h) - g₀ s)‖ - μ_V * ‖q s‖) ^ 2 := by positivity
        have hμμ : μ_V⁻¹ * μ_V = 1 := inv_mul_cancel₀ hμ_V.ne'
        have hcomm : ⟪ι (q s), ι (q' s)⟫_ℝ = ⟪ι (q' s), ι (q s)⟫_ℝ := real_inner_comm _ _
        nlinarith
    have he := gronwall_energy_c1 (sub_nonneg.2 hhT.le) hμ_V hω_H.le hq_cont.continuousOn
      hq'_cont.continuousOn hdg_cont hq_deriv (fun _ _ ↦ by positivity) hpt t ht
    have hdg_le : ∫ s in 0..t, μ_V⁻¹ * ‖h⁻¹ • (g₀ (s + h) - g₀ s)‖ ^ 2 ≤ μ_V⁻¹ * G_2 := by
      rw [intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hμ_V.le)
      have hrew : ∫ s in 0..t, ‖h⁻¹ • (g₀ (s + h) - g₀ s)‖ ^ 2 =
          (h⁻¹) ^ 2 * ∫ s in 0..t, ‖g₀ (s + h) - g₀ s‖ ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le), mul_pow]
      rw [hrew, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      have hg_int : IntegrableOn (fun s ↦ ‖g₀ (s + h) - g₀ s‖ ^ 2) (Ioo 0 (T - h)) :=
        (((hg₀_cont.comp (continuousOn_id.add continuousOn_const)
          fun s hs ↦ ⟨by dsimp; linarith [hs.1], by dsimp; linarith [hs.2]⟩).sub
          (hg₀_cont.mono (Icc_subset_Icc_right (by linarith)))).norm.pow 2).integrableOn_Icc
          |>.mono_set Ioo_subset_Icc_self
      calc (h⁻¹) ^ 2 * ∫ s in Ioo 0 t, ‖g₀ (s + h) - g₀ s‖ ^ 2
          ≤ (h⁻¹) ^ 2 * ∫ s in Ioo 0 (T - h), ‖g₀ (s + h) - g₀ s‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_set hg_int
              (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (Eventually.of_forall (Ioo_subset_Ioo_right ht.2))) (by positivity)
        _ ≤ (h⁻¹) ^ 2 * (h ^ 2 * G_2) := by gcongr; exact hshift h hh hhT.le
        _ = G_2 := by field_simp [hh.ne']
    have hexp : Real.exp (2 * ω_H * (T - h)) ≤ Real.exp (2 * ω_H * T) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h_nn : 0 ≤ ‖ι (q 0)‖ ^ 2 + ∫ s in 0..t, μ_V⁻¹ * ‖h⁻¹ • (g₀ (s + h) - g₀ s)‖ ^ 2 :=
      add_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ by positivity)
    calc ‖ι (q t)‖ ^ 2 + μ_V * ∫ s in 0..t, ‖q s‖ ^ 2
        ≤ Real.exp (2 * ω_H * (T - h)) *
            (‖ι (q 0)‖ ^ 2 + ∫ s in 0..t, μ_V⁻¹ * ‖h⁻¹ • (g₀ (s + h) - g₀ s)‖ ^ 2) := he
      _ ≤ Real.exp (2 * ω_H * T) * (‖ι (q 0)‖ ^ 2 + μ_V⁻¹ * G_2) :=
          mul_le_mul hexp (add_le_add le_rfl hdg_le) h_nn (Real.exp_pos _).le
      _ = Real.exp (2 * ω_H * T) * (‖ι (h⁻¹ • (y h - y 0))‖ ^ 2 + μ_V⁻¹ * G_2) := by
          simp only [q, zero_add]
  have hq_tend : ∀ t ∈ Ico 0 T,
      Tendsto (fun k ↦ (hseq k)⁻¹ • (y (t + hseq k) - y t)) atTop (𝓝 (y' t)) := fun t ht ↦ by
    have ht_add : Tendsto (fun k ↦ t + hseq k) atTop (𝓝[Icc 0 T \ {t}] t) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa using tendsto_const_nhds.add hh_tend, ?_⟩
      filter_upwards [hh_tend.eventually_lt_const (sub_pos.2 ht.2)] with k hk
      exact ⟨⟨by linarith [ht.1, hh_pos k], by linarith⟩, by simp [(hh_pos k).ne']⟩
    refine ((hasDerivWithinAt_iff_tendsto_slope.1 (hy_deriv t ⟨ht.1, ht.2.le⟩)).comp ht_add).congr'
      (Eventually.of_forall fun k ↦ by simp [slope, vsub_eq_sub, add_sub_cancel_left])
  have hq0_norm : Tendsto (fun k ↦ ‖ι ((hseq k)⁻¹ • (y (hseq k) - y 0))‖ ^ 2)
      atTop (𝓝 (‖ι (y' 0)‖ ^ 2)) := by
    have hq0 : Tendsto (fun k ↦ (hseq k)⁻¹ • (y (hseq k) - y 0)) atTop (𝓝 (y' 0)) := by
      simpa only [zero_add] using hq_tend 0 ⟨le_rfl, hT⟩
    exact (ι.continuous.continuousAt.tendsto.comp hq0).norm.pow 2
  have hrhs_tend : Tendsto (fun k ↦
      Real.exp (2 * ω_H * T) * (‖ι ((hseq k)⁻¹ • (y (hseq k) - y 0))‖ ^ 2 + μ_V⁻¹ * G_2))
      atTop (𝓝 (Real.exp (2 * ω_H * T) * (‖ι (y' 0)‖ ^ 2 + μ_V⁻¹ * G_2))) :=
    tendsto_const_nhds.mul (hq0_norm.add tendsto_const_nhds)
  have hy'_H : ∀ t ∈ Icc 0 T, ‖ι (y' t)‖ ^ 2 ≤ B_1 := fun t ht ↦ by
    have hIco : ∀ s ∈ Ico 0 T, ‖ι (y' s)‖ ^ 2 ≤ B_1 := fun s hs ↦ by
      have ht_norm := (ι.continuous.continuousAt.tendsto.comp (hq_tend s hs)).norm.pow 2
      have hle_ev : ∀ᶠ k in atTop,
          ‖ι ((hseq k)⁻¹ • (y (s + hseq k) - y s))‖ ^ 2 ≤
            Real.exp (2 * ω_H * T) * (‖ι ((hseq k)⁻¹ • (y (hseq k) - y 0))‖ ^ 2 + μ_V⁻¹ * G_2) := by
        filter_upwards [hh_tend.eventually_lt_const (sub_pos.2 hs.2)] with k hk
        have hsq := hshift_bound (hh_pos k) (hh_lt k) ⟨hs.1, by linarith⟩
        have hnn : 0 ≤ μ_V * ∫ r in 0..s, ‖(hseq k)⁻¹ • (y (r + hseq k) - y r)‖ ^ 2 :=
          mul_nonneg hμ_V.le (intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ sq_nonneg _)
        linarith
      exact (le_of_tendsto_of_tendsto ht_norm hrhs_tend hle_ev).trans
        (mul_le_mul_of_nonneg_left (add_le_add hy'0 le_rfl) (Real.exp_pos _).le)
    exact (isClosed_le ((ι.continuous.comp hy'_cont).norm.pow 2)
      continuous_const).closure_subset_iff.2 hIco (by rw [closure_Ico hT.ne]; exact ht)
  obtain ⟨My', hMy'⟩ := isCompact_Icc.exists_bound_of_continuousOn hy'_cont.continuousOn
  let My : ℝ := max My' 0
  have hMy : ∀ r ∈ Icc 0 T, ‖y' r‖ ≤ My := fun r hr ↦ (hMy' r hr).trans (le_max_left _ _)
  have hy'_L2_sub : ∀ t ∈ Ioo 0 T, ∫ s in 0..t, ‖y' s‖ ^ 2 ≤ B_2 := fun t ht ↦ by
    let μ_t : Measure ℝ := volume.restrict (Ioc 0 t)
    let F : ℕ → ℝ → ℝ := fun k s ↦ ‖(hseq k)⁻¹ • (y (s + hseq k) - y s)‖ ^ 2
    have hF_meas : ∀ k, AEStronglyMeasurable (F k) μ_t := fun k ↦
      (((hy_cont.comp (continuous_id.add continuous_const)).sub hy_cont).const_smul
        (hseq k)⁻¹).norm.pow 2 |>.aestronglyMeasurable
    have hF_bound : ∀ᶠ k in atTop, ∀ᵐ s ∂μ_t, ‖F k s‖ ≤ My ^ 2 := by
      filter_upwards [hh_tend.eventually_lt_const (sub_pos.2 ht.2)] with k hk
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsub_s : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2.le⟩
      have hsub_sh : s + hseq k ∈ Icc 0 T := ⟨by linarith [hs.1, hh_pos k], by linarith [hs.2]⟩
      have hint_bd : ‖y (s + hseq k) - y s‖ ≤ My * hseq k := by
        rw [← intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc hy_deriv hy'_cont.continuousOn
          hsub_s hsub_sh]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s + hseq k)
          (f := y') (C := My) fun r hr ↦ hMy r (uIcc_subset_Icc hsub_s hsub_sh
            (uIoc_subset_uIcc hr))
        rwa [add_sub_cancel_left, abs_of_pos (hh_pos k)] at hbd
      have hq_norm : ‖(hseq k)⁻¹ • (y (s + hseq k) - y s)‖ ≤ My := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hh_pos k).le)]
        calc (hseq k)⁻¹ * ‖y (s + hseq k) - y s‖ ≤ (hseq k)⁻¹ * (My * hseq k) :=
              mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.2 (hh_pos k).le)
          _ = My := by field_simp [(hh_pos k).ne']
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hq_norm 2
    have hF_lim : ∀ᵐ s ∂μ_t, Tendsto (fun k ↦ F k s) atTop (𝓝 (‖y' s‖ ^ 2)) :=
      (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs ↦
        (hq_tend s ⟨hs.1.le, hs.2.trans_lt ht.2⟩).norm.pow 2)
    have hdct := tendsto_integral_filter_of_dominated_convergence (μ := μ_t) (fun _ ↦ My ^ 2)
      (Eventually.of_forall hF_meas) hF_bound (integrable_const _) hF_lim
    have hbound_ev : ∀ᶠ k in atTop, μ_V * ∫ s, F k s ∂μ_t ≤
        Real.exp (2 * ω_H * T) * (‖ι ((hseq k)⁻¹ • (y (hseq k) - y 0))‖ ^ 2 + μ_V⁻¹ * G_2) := by
      filter_upwards [hh_tend.eventually_lt_const (sub_pos.2 ht.2)] with k hk
      have hsq := hshift_bound (hh_pos k) (hh_lt k) ⟨ht.1.le, by linarith⟩
      have hnn : 0 ≤ ‖ι ((hseq k)⁻¹ • (y (t + hseq k) - y t))‖ ^ 2 := sq_nonneg _
      rw [← intervalIntegral.integral_of_le ht.1.le]; linarith
    have hlim_le := le_of_tendsto_of_tendsto (hdct.const_mul μ_V) hrhs_tend hbound_ev
    rw [← intervalIntegral.integral_of_le ht.1.le] at hlim_le
    have hμB : μ_V * ∫ s in 0..t, ‖y' s‖ ^ 2 ≤ B_1 :=
      hlim_le.trans (mul_le_mul_of_nonneg_left (add_le_add hy'0 le_rfl) (Real.exp_pos _).le)
    calc ∫ s in 0..t, ‖y' s‖ ^ 2 = μ_V⁻¹ * (μ_V * ∫ s in 0..t, ‖y' s‖ ^ 2) := by
          field_simp [hμ_V.ne']
      _ ≤ μ_V⁻¹ * B_1 := mul_le_mul_of_nonneg_left hμB (inv_nonneg.2 hμ_V.le)
  have hy'_L2 : ∫ s in Ioo 0 T, ‖y' s‖ ^ 2 ≤ B_2 := by
    let ψ : ℝ → ℝ := fun t ↦ ∫ s in 0..t, ‖y' s‖ ^ 2
    have hψ_cont : ContinuousOn ψ (Icc 0 T) :=
      TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        ((hy'_cont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (left_mem_Icc.2 hT.le)
    let tseq : ℕ → ℝ := fun k ↦ T - hseq k
    have htseq_mem : ∀ k : ℕ, tseq k ∈ Ioo 0 T := fun k ↦
      ⟨sub_pos.2 (hh_lt k), sub_lt_self T (hh_pos k)⟩
    have htseq_tend : Tendsto tseq atTop (𝓝[Icc 0 T] T) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨by simpa using tendsto_const_nhds.sub hh_tend,
        Eventually.of_forall fun k ↦ Ioo_subset_Icc_self (htseq_mem k)⟩
    have hψ_T : ψ T ≤ B_2 := le_of_tendsto
      ((hψ_cont T (right_mem_Icc.2 hT.le)).tendsto.comp htseq_tend)
      (Eventually.of_forall fun k ↦ hy'_L2_sub (tseq k) (htseq_mem k))
    rwa [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
  have hy_V : ∀ t ∈ Icc 0 T, ‖y t‖ ≤ C_V := fun t ht ↦ by
    have heq := hgal t ht (y t) (hy_mem t)
    have hA := hcoe (y t)
    have hgs : g₀ t (y t) ≤ M_g * ‖y t‖ :=
      (le_abs_self _).trans ((g₀ t).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right (hMg t ht) (norm_nonneg _)))
    have hinner : -⟪ι (y' t), ι (y t)⟫_ℝ ≤ √B_1 * √B_H := by
      calc -⟪ι (y' t), ι (y t)⟫_ℝ ≤ |⟪ι (y' t), ι (y t)⟫_ℝ| := neg_le_abs _
        _ ≤ ‖ι (y' t)‖ * ‖ι (y t)‖ := abs_real_inner_le_norm _ _
        _ ≤ √B_1 * √B_H := mul_le_mul (Real.le_sqrt_of_sq_le (hy'_H t ht))
            (Real.le_sqrt_of_sq_le (hy_H t ht)) (norm_nonneg _) (Real.sqrt_nonneg _)
    have hyoung : 0 ≤ (2 * μ)⁻¹ * (M_g - μ * ‖y t‖) ^ 2 := by positivity
    have hquad : M_g * ‖y t‖ ≤ (2 * μ)⁻¹ * M_g ^ 2 + (μ / 2) * ‖y t‖ ^ 2 := by
      have hid : (2 * μ)⁻¹ * (M_g - μ * ‖y t‖) ^ 2 =
          (2 * μ)⁻¹ * M_g ^ 2 - M_g * ‖y t‖ + (μ / 2) * ‖y t‖ ^ 2 := by
        field_simp [hμ.ne']; ring
      linarith
    have hω_bd : ω * ‖ι (y t)‖ ^ 2 ≤ ω * B_H := mul_le_mul_of_nonneg_left (hy_H t ht) hω
    have hV_sq : ‖y t‖ ^ 2 ≤ 2 * C_Vsq / μ := by
      rw [le_div_iff₀ hμ]; dsimp [C_Vsq]; linarith
    exact Real.le_sqrt_of_sq_le hV_sq
  exact ⟨hy_H, hy'_H, hy'_L2, hy_V, fun t ht ↦ (hMA' (y t) (hy_V t ht)).trans (le_max_left _ _)⟩

end UniformBounds

/-! ### Part 3: Weak compactness and Galerkin subsequence extraction -/

section WeakExtraction

/-- Weak convergence `U k ⇀ U₀` in `L²(0, T; V)` passes to the limit in integrals against any
`Φ ∈ L²(0, T; V*)`. -/
theorem tendsto_integral_apply_of_tendsto_toWeakSpace {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {T : ℝ}
    {U : ℕ → Lp V 2 (volume.restrict (Ioo 0 T))} {U₀ : Lp V 2 (volume.restrict (Ioo 0 T))}
    (hU : Tendsto (fun k ↦ toWeakSpace ℝ _ (U k)) atTop (𝓝 (toWeakSpace ℝ _ U₀)))
    {Φ : ℝ → StrongDual ℝ V} (hΦ : MemLp Φ 2 (volume.restrict (Ioo 0 T))) :
    Tendsto (fun k ↦ ∫ t in Ioo 0 T, Φ t (U k t)) atTop (𝓝 (∫ t in Ioo 0 T, Φ t (U₀ t))) := by
  let μ := volume.restrict (Ioo 0 T)
  let R : StrongDual ℝ V →L[ℝ] V :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hψ : MemLp (fun t ↦ R (Φ t)) 2 μ := R.comp_memLp' hΦ
  let ℓ : StrongDual ℝ (Lp V 2 μ) := innerSL ℝ (hψ.toLp (fun t ↦ R (Φ t)))
  have hℓ : ∀ f : Lp V 2 μ, ℓ f = ∫ t in Ioo 0 T, Φ t (f t) := fun f ↦ by
    rw [innerSL_apply_apply, L2.inner_def]
    exact integral_congr_ae (hψ.coeFn_toLp.mono fun t ht ↦ by
      dsimp only; rw [ht]; exact InnerProductSpace.toDual_symm_apply)
  simpa only [hℓ] using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hU ℓ

/-- Weak limits of `L²(0, T; E)` sequences uniformly bounded a.e. by `C` inherit the `L^∞`
bound `‖f₀ t‖ ≤ C` a.e. -/
theorem ae_norm_le_of_tendsto_toWeakSpace_Lp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T C : ℝ} {f : ℕ → Lp E 2 (volume.restrict (Ioo 0 T))}
    {f₀ : Lp E 2 (volume.restrict (Ioo 0 T))}
    (hf : Tendsto (fun k ↦ toWeakSpace ℝ _ (f k)) atTop (𝓝 (toWeakSpace ℝ _ f₀)))
    (hbd : ∀ k, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f k t‖ ≤ C) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f₀ t‖ ≤ C := by
  let μ := volume.restrict (Ioo 0 T)
  let K : Set (Lp E 2 μ) := {g | ∀ᵐ t ∂μ, ‖g t‖ ≤ C}
  have hK_conv : Convex ℝ K := by
    intro g₁ hg₁ g₂ hg₂ a b ha hb hab
    change ∀ᵐ t ∂μ, ‖(a • g₁ + b • g₂) t‖ ≤ C
    dsimp only [K, Set.mem_ofPred_eq] at hg₁ hg₂
    filter_upwards [Lp.coeFn_add (a • g₁) (b • g₂), Lp.coeFn_smul a g₁, Lp.coeFn_smul b g₂,
      hg₁, hg₂] with t hadd hsa hsb h1 h2
    rw [hadd, Pi.add_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply]
    calc ‖a • g₁ t + b • g₂ t‖ ≤ ‖a • g₁ t‖ + ‖b • g₂ t‖ := norm_add_le _ _
      _ = a * ‖g₁ t‖ + b * ‖g₂ t‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * C + b * C := by gcongr
      _ = C := by rw [← add_mul, hab, one_mul]
  have hK_closed : IsClosed K := isSeqClosed_iff_isClosed.mp fun g g₀ hg hlim ↦ by
    obtain ⟨s, -, hs⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    filter_upwards [hs, ae_all_iff.2 fun k ↦ hg (s k)] with t hts htk
    exact le_of_tendsto hts.norm (Eventually.of_forall htk)
  have hcls : toWeakSpace ℝ (Lp E 2 μ) f₀ ∈ closure (toWeakSpace ℝ (Lp E 2 μ) '' K) :=
    mem_closure_of_tendsto hf (Eventually.of_forall fun k ↦ mem_image_of_mem _ (hbd k))
  rw [← hK_conv.toWeakSpace_closure ℝ, hK_closed.closure_eq] at hcls
  obtain ⟨g, hg, hgf⟩ := hcls
  rwa [← (toWeakSpace ℝ (Lp E 2 μ)).injective hgf]

/-- Postcomposing a bounded measurable path in a separable Hilbert space with a demicontinuous
bounded operator yields an `L^∞` (and `L²`) `StrongDual`-valued path. -/
theorem memLp_demicontinuous_comp {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    {A : V → StrongDual ℝ V} (hA_demi : IsDemicontinuous A)
    (hA_bdd : IsBoundedOperator A) {μ : Measure ℝ} [IsFiniteMeasure μ]
    {v : ℝ → V} (hv_meas : AEStronglyMeasurable v μ) {R : ℝ}
    (hv_bd : ∀ᵐ t ∂μ, ‖v t‖ ≤ R) :
    MemLp (fun t ↦ A (v t)) ⊤ μ ∧ MemLp (fun t ↦ A (v t)) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun t ↦ A (v t)) μ :=
    TauCeti.aestronglyMeasurable_strongDual_iff_forall_apply.2 fun w ↦
      (hA_demi w).comp_aestronglyMeasurable hv_meas
  obtain ⟨M', hM'⟩ := hA_bdd.exists_norm_le R
  have htop : MemLp (fun t ↦ A (v t)) ⊤ μ :=
    memLp_top_of_bound hmeas (max M' 0)
      (hv_bd.mono fun t ht ↦ (hM' _ ht).trans (le_max_left _ _))
  exact ⟨htop, htop.mono_exponent le_top⟩

/-- **Galerkin weak subsequence extraction.** Constructs `C¹` Galerkin solutions on the subspaces
spanned by `u₀` and initial segments of `TopologicalSpace.denseSeq V`, and extracts a common
weakly convergent subsequence in `L²(0, T; V)` (for `y`, `y'`, `A ∘ y`) and in `H` at `t = T`. -/
theorem nonlinearGalerkin_weak_extract {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : V →L[ℝ] H} (hι : Function.Injective ι) {T : ℝ} (hT : 0 < T)
    {A : V → StrongDual ℝ V} (hA_demi : IsDemicontinuous A) (hA_bdd : IsBoundedOperator A)
    {μ ω κ μ_V ω_H M_g G_2 : ℝ} (hμ : 0 < μ) (hω : 0 ≤ ω) (hκ : 0 ≤ κ)
    (hμ_V : 0 < μ_V) (hω_H : 0 < ω_H)
    (hcoe : ∀ v : V, μ * ‖v‖ ^ 2 - ω * ‖ι v‖ ^ 2 - κ ≤ A v v)
    (hmon : ∀ u v : V, μ_V * ‖u - v‖ ^ 2 - ω_H * ‖ι (u - v)‖ ^ 2 ≤ (A u - A v) (u - v))
    {g₀ : ℝ → StrongDual ℝ V} (hg₀_cont : ContinuousOn g₀ (Icc 0 T))
    (hMg : ∀ t ∈ Icc 0 T, ‖g₀ t‖ ≤ M_g)
    (hshift : ∀ h : ℝ, 0 < h → h ≤ T →
      ∫ s in Ioo 0 (T - h), ‖g₀ (s + h) - g₀ s‖ ^ 2 ≤ h ^ 2 * G_2)
    {u₀ : V} {w₀ : H} (hw₀ : ι.gelfandDual w₀ = g₀ 0 - A u₀) :
    let d := TopologicalSpace.denseSeq V
    let V_n := fun n : ℕ ↦ Submodule.span ℝ (insert u₀ (d '' ↑(Finset.range n)))
    ∃ (y y' : ℕ → ℝ → V) (U_seq U'_seq G_seq : ℕ → Lp V 2 (volume.restrict (Ioo 0 T)))
      (U U' G : Lp V 2 (volume.restrict (Ioo 0 T))) (w_T : H) (C_V B_1 : ℝ) (φ : ℕ → ℕ),
      0 ≤ C_V ∧ 0 ≤ B_1 ∧ StrictMono φ ∧
      (∀ n, Continuous (y n) ∧ Continuous (y' n) ∧ (∀ t, y n t ∈ V_n n) ∧
        (∀ t, y' n t ∈ V_n n) ∧ y n 0 = u₀ ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt (y n) (y' n t) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T, ∀ v ∈ V_n n, ⟪ι (y' n t), ι v⟫_ℝ + A (y n t) v = g₀ t v) ∧
        (∀ t ∈ Icc 0 T, ‖y n t‖ ≤ C_V) ∧ (∀ t ∈ Icc 0 T, ‖ι (y' n t)‖ ^ 2 ≤ B_1)) ∧
      (∀ k, (U_seq k : ℝ → V) =ᵐ[volume.restrict (Ioo 0 T)] y (φ k) ∧
        (U'_seq k : ℝ → V) =ᵐ[volume.restrict (Ioo 0 T)] y' (φ k) ∧
        (G_seq k : ℝ → V) =ᵐ[volume.restrict (Ioo 0 T)]
          fun t ↦ (InnerProductSpace.toDual ℝ V).symm (A (y (φ k) t))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ _ (U_seq k)) atTop (𝓝 (toWeakSpace ℝ _ U)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ _ (U'_seq k)) atTop (𝓝 (toWeakSpace ℝ _ U')) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ _ (G_seq k)) atTop (𝓝 (toWeakSpace ℝ _ G)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (ι (y (φ k) T))) atTop (𝓝 (toWeakSpace ℝ H w_T)) := by
  intro d V_n
  let μ_I := volume.restrict (Ioo 0 T)
  let _ : IsFiniteMeasure μ_I := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hgal_ex : ∀ n : ℕ, ∃ y y' : ℝ → V, Continuous y ∧ Continuous y' ∧
      (∀ t, y t ∈ V_n n) ∧ (∀ t, y' t ∈ V_n n) ∧ y 0 = u₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt y (y' t) (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T, ∀ v ∈ V_n n, ⟪ι (y' t), ι v⟫_ℝ + A (y t) v = g₀ t v := fun n ↦
    let _ : FiniteDimensional ℝ (V_n n) :=
      FiniteDimensional.span_of_finite ℝ (((Finset.range n).finite_toSet.image d).insert u₀)
    exists_nonlinearGalerkin_c1_solution hι hT hA_demi hA_bdd hμ hω hκ hcoe hg₀_cont (V_n n)
      (Submodule.subset_span (mem_insert _ _))
  choose y y' hy_cont hy'_cont hy_mem hy'_mem hy0 hy_deriv hgal using hgal_ex
  obtain ⟨B_H, B_1, B_2, C_V, M_A, -, hB_1_nn, -, hC_V_nn, -, hbd⟩ :=
    nonlinearGalerkin_uniform_bounds hA_bdd hT hμ hω hκ hμ_V hω_H hcoe hmon hg₀_cont hMg hshift hw₀
  have hbd_n : ∀ n, (∀ t ∈ Icc 0 T, ‖ι (y n t)‖ ^ 2 ≤ B_H) ∧
      (∀ t ∈ Icc 0 T, ‖ι (y' n t)‖ ^ 2 ≤ B_1) ∧ (∫ s in Ioo 0 T, ‖y' n s‖ ^ 2 ≤ B_2) ∧
      (∀ t ∈ Icc 0 T, ‖y n t‖ ≤ C_V) ∧ (∀ t ∈ Icc 0 T, ‖A (y n t)‖ ≤ M_A) := fun n ↦
    hbd (V_n n) (y n) (y' n) (hy_mem n) (hy'_mem n) (hy_cont n) (hy'_cont n) (hy0 n)
      (hy_deriv n) (hgal n)
  have hy_memLp : ∀ n, MemLp (y n) 2 μ_I := fun n ↦
    (ContinuousOn.memLp_top_restrict_of_subset_isCompact (hy_cont n).continuousOn isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self).mono_exponent le_top
  have hy'_memLp : ∀ n, MemLp (y' n) 2 μ_I := fun n ↦
    (ContinuousOn.memLp_top_restrict_of_subset_isCompact (hy'_cont n).continuousOn isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self).mono_exponent le_top
  let R_dual : StrongDual ℝ V →L[ℝ] V :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hG_memLp : ∀ n, MemLp (fun t ↦ R_dual (A (y n t))) 2 μ_I := fun n ↦
    R_dual.comp_memLp' (memLp_demicontinuous_comp hA_demi hA_bdd (hy_cont n).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦
        (hbd_n n).2.2.2.1 t (Ioo_subset_Icc_self ht)))).2
  let U0 : ℕ → Lp V 2 μ_I := fun n ↦ (hy_memLp n).toLp (y n)
  let U'0 : ℕ → Lp V 2 μ_I := fun n ↦ (hy'_memLp n).toLp (y' n)
  let G0 : ℕ → Lp V 2 μ_I := fun n ↦ (hG_memLp n).toLp (fun t ↦ R_dual (A (y n t)))
  have hU0_norm : ∀ n, ‖U0 n‖ ≤ √(T * C_V ^ 2) := fun n ↦ Real.le_sqrt_of_sq_le <| by
    rw [MemLp.norm_toLp_sq]
    have hint_sq : IntegrableOn (fun t ↦ ‖y n t‖ ^ 2) (Ioo 0 T) :=
      (memLp_two_iff_integrable_sq_norm (hy_memLp n).aestronglyMeasurable).1 (hy_memLp n)
    calc ∫ t in Ioo 0 T, ‖y n t‖ ^ 2 ≤ ∫ _ in Ioo 0 T, C_V ^ 2 := setIntegral_mono_on
          hint_sq (integrableOn_const measure_Ioo_lt_top.ne)
          measurableSet_Ioo fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _)
            ((hbd_n n).2.2.2.1 t (Ioo_subset_Icc_self ht)) 2
      _ = T * C_V ^ 2 := by simp [Measure.real, Real.volume_Ioo, hT.le]
  have hU'0_norm : ∀ n, ‖U'0 n‖ ≤ √B_2 := fun n ↦ Real.le_sqrt_of_sq_le <| by
    rw [MemLp.norm_toLp_sq]; exact (hbd_n n).2.2.1
  have hG0_norm : ∀ n, ‖G0 n‖ ≤ √(T * M_A ^ 2) := fun n ↦ Real.le_sqrt_of_sq_le <| by
    rw [MemLp.norm_toLp_sq]
    have hint_sq : IntegrableOn (fun t ↦ ‖R_dual (A (y n t))‖ ^ 2) (Ioo 0 T) :=
      (memLp_two_iff_integrable_sq_norm (hG_memLp n).aestronglyMeasurable).1 (hG_memLp n)
    calc ∫ t in Ioo 0 T, ‖R_dual (A (y n t))‖ ^ 2 ≤ ∫ _ in Ioo 0 T, M_A ^ 2 := by
          refine setIntegral_mono_on hint_sq
            (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo fun t ht ↦ ?_
          change ‖(InnerProductSpace.toDual ℝ V).symm (A (y n t))‖ ^ 2 ≤ M_A ^ 2
          rw [(InnerProductSpace.toDual ℝ V).symm.norm_map _]
          exact pow_le_pow_left₀ (norm_nonneg _) ((hbd_n n).2.2.2.2 t (Ioo_subset_Icc_self ht)) 2
      _ = T * M_A ^ 2 := by simp [Measure.real, Real.volume_Ioo, hT.le]
  have hRefl_Lp : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp V 2 μ_I)) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual (by norm_num) ENNReal.ofNat_ne_top
  have hRefl_H : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  obtain ⟨U, φ₁, hφ₁, hlim₁⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hRefl_Lp Metric.isBounded_closedBall)
    (u := U0) (fun n ↦ mem_closedBall_zero_iff.mpr (hU0_norm n))
  obtain ⟨U', φ₂, hφ₂, hlim₂⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hRefl_Lp Metric.isBounded_closedBall)
    (u := U'0 ∘ φ₁) (fun k ↦ mem_closedBall_zero_iff.mpr (hU'0_norm (φ₁ k)))
  obtain ⟨G, φ₃, hφ₃, hlim₃⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hRefl_Lp Metric.isBounded_closedBall)
    (u := G0 ∘ φ₁ ∘ φ₂)
    (fun k ↦ mem_closedBall_zero_iff.mpr (hG0_norm (φ₁ (φ₂ k))))
  obtain ⟨w_T, φ₄, hφ₄, hlim₄⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hRefl_H Metric.isBounded_closedBall)
    (u := fun k ↦ ι (y (φ₁ (φ₂ (φ₃ k))) T))
    (fun k ↦ mem_closedBall_zero_iff.mpr
      (Real.le_sqrt_of_sq_le ((hbd_n _).1 T (right_mem_Icc.2 hT.le))))
  let φ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ (φ₃ (φ₄ k)))
  refine ⟨y, y', fun k ↦ U0 (φ k), fun k ↦ U'0 (φ k), fun k ↦ G0 (φ k), U, U', G, w_T,
    C_V, B_1, φ, hC_V_nn, hB_1_nn, hφ₁.comp (hφ₂.comp (hφ₃.comp hφ₄)),
    fun n ↦ ⟨hy_cont n, hy'_cont n, hy_mem n, hy'_mem n, hy0 n, hy_deriv n, hgal n,
      (hbd_n n).2.2.2.1, (hbd_n n).2.1⟩,
    fun k ↦ ⟨(hy_memLp (φ k)).coeFn_toLp, (hy'_memLp (φ k)).coeFn_toLp,
      (hG_memLp (φ k)).coeFn_toLp⟩,
    hlim₁.comp (hφ₂.comp (hφ₃.comp hφ₄)).tendsto_atTop,
    hlim₂.comp (hφ₃.comp hφ₄).tendsto_atTop, hlim₃.comp hφ₄.tendsto_atTop, hlim₄⟩

end WeakExtraction

end TauCeti.PDE
