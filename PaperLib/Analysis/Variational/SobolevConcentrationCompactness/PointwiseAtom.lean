module

public import PaperLib.Analysis.Variational.SobolevConcentrationCompactness.DefectMeasure

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Pointwise Reverse Hölder Coupling and Dirac Concentration Limits

This module isolates the pointwise reverse Hölder estimate at concentration points and the
Dirac vague-convergence lemma used by `SobolevConcentrationCompactness.Atoms`,
under standard Lean axioms:

* `Variational.d1p0_reverseHolder_at_point`: pointwise reverse Hölder inequality
  `ν({x₀})^{p/p⋆} ≤ C^p μ({x₀})` obtained by testing against shrinking smooth cutoffs.
* `Variational.tendsto_vague_dirac_zero_of_support_ball`: vague convergence of shrinking-support
  nonnegative densities to `c δ₀`.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped CompactlySupported ContDiff ENNReal Gradient NNReal Topology

public section

noncomputable section

namespace Variational

private lemma memLp_of_restrict_top {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [NormedAddCommGroup F] {ρ : Measure E} {q : ℝ≥0∞} {f : E → F}
    (h : MemLp f q (ρ.restrict (⊤ : Opens E))) : MemLp f q ρ := by
  have htop : ρ.restrict (⊤ : Opens E) = ρ := by rw [Opens.coe_top, Measure.restrict_univ]
  exact (congrArg (fun ν ↦ MemLp f q ν) htop).mp h

private lemma eLpNorm_restrict_top_eq {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [NormedAddCommGroup F] {ρ : Measure E} {q : ℝ≥0∞} {f : E → F} :
    eLpNorm f q (ρ.restrict (⊤ : Opens E)) = eLpNorm f q ρ := by
  have htop : ρ.restrict (⊤ : Opens E) = ρ := by rw [Opens.coe_top, Measure.restrict_univ]
  exact congrArg (fun ν ↦ eLpNorm f q ν) htop

section PointwiseAtom

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma eLpNorm_grad_shrinking_bump {ρ : Measure E} [ρ.IsAddHaarMeasure]
    (n_dim : ℕ) (hn : 2 ≤ n_dim) (hdim : finrank ℝ E = n_dim)
    (χ₀ : ContDiffBump (0 : E)) (x₀ : E) (m : ℕ) :
    eLpNorm (∇ (fun x ↦ χ₀ (((m : ℝ) + 1) • (x - x₀)))) (n_dim : ℝ≥0∞) ρ =
      eLpNorm (∇ (χ₀ : E → ℝ)) (n_dim : ℝ≥0∞) ρ := by
  let s : ℝ := (m : ℝ) + 1
  have hs_pos : 0 < s := by positivity
  let r : ℝ := s⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hs_pos
  have hgrad (x : E) :
      ∇ (fun y ↦ χ₀ (s • (y - x₀))) x = s • ∇ (χ₀ : E → ℝ) (s • (x - x₀)) := by
    have hdiff1 : HasFDerivAt (fun y : E ↦ s • (y - x₀))
        (s • ContinuousLinearMap.id ℝ E) x := by
      convert ((hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const x₀ x)).const_smul s
      · rfl
      · rw [sub_zero]
    have hdiff2 : HasFDerivAt (χ₀ : E → ℝ) (fderiv ℝ (χ₀ : E → ℝ) (s • (x - x₀)))
        (s • (x - x₀)) :=
      ((χ₀.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt.hasFDerivAt
    have hcomp := hdiff2.comp x hdiff1
    have hcomp_eq : (fun y ↦ χ₀ (s • (y - x₀))) = (χ₀ : E → ℝ) ∘ fun y ↦ s • (y - x₀) := rfl
    have hfderiv : fderiv ℝ (fun y ↦ χ₀ (s • (y - x₀))) x =
        s • fderiv ℝ (χ₀ : E → ℝ) (s • (x - x₀)) := by
      rw [hcomp_eq, hcomp.fderiv]
      ext w
      simp
    rw [_root_.gradient, _root_.gradient, hfderiv, map_smul]
  have hn0 : (n_dim : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n_dim ≠ 0)
  have hntop : (n_dim : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n_dim
  have heq_fun : (∇ (fun y ↦ χ₀ (s • (y - x₀)))) =
      s • fun x ↦ ∇ (χ₀ : E → ℝ) (r⁻¹ • (x - x₀)) := by
    funext x
    exact (hgrad x).trans (by simp [r])
  rw [heq_fun, eLpNorm_const_smul, Real.eNorm_eq_ofReal hs_pos.le]
  have hshift : eLpNorm (fun x ↦ ∇ (χ₀ : E → ℝ) (r⁻¹ • (x - x₀))) (n_dim : ℝ≥0∞) ρ =
      eLpNorm (fun y ↦ ∇ (χ₀ : E → ℝ) (r⁻¹ • y)) (n_dim : ℝ≥0∞) ρ := by
    have ha1 : AEStronglyMeasurable (fun x ↦ ∇ (χ₀ : E → ℝ) (r⁻¹ • (x - x₀))) ρ :=
      (((χ₀.contDiff (n := (1 : ℕ∞))).continuous_gradient one_ne_zero).comp
        (continuous_const.smul (continuous_id.sub continuous_const))).aestronglyMeasurable
    have ha2 : AEStronglyMeasurable (fun y ↦ ∇ (χ₀ : E → ℝ) (r⁻¹ • y)) ρ :=
      (((χ₀.contDiff (n := (1 : ℕ∞))).continuous_gradient one_ne_zero).comp
        (continuous_const.smul continuous_id)).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hn0 hntop ha1,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hn0 hntop ha2]
    congr 1
    exact MeasureTheory.lintegral_sub_right_eq_self
      (fun y ↦ ‖∇ (χ₀ : E → ℝ) (r⁻¹ • y)‖ₑ ^ (n_dim : ℝ≥0∞).toReal) x₀
  rw [hshift, MeasureTheory.Measure.eLpNorm_comp_inv_smul ρ (∇ (χ₀ : E → ℝ)) hr_pos.ne'
      (n_dim : ℝ≥0∞),
    ENNReal.toReal_natCast, hdim, div_self (by exact_mod_cast (by omega : n_dim ≠ 0)),
    Real.rpow_one, abs_of_pos hr_pos, ← mul_assoc,
    ← ENNReal.ofReal_mul hs_pos.le, mul_inv_cancel₀ hs_pos.ne', ENNReal.ofReal_one, one_mul]

/-- **Pointwise reverse Hölder coupling at a concentration point**: if `u_k ⇀ u₀` weakly in
`D^{1,p}_0(E)`, `|∇u_k|^p dx ⇀ μ`, and `|u_k|^{p⋆} dx ⇀ ν`, then
`ν({x₀})^{p/p⋆} ≤ C^p μ({x₀})` for every `x₀ ∈ E`. -/
theorem d1p0_reverseHolder_at_point {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {C : ℝ} (hC : 0 ≤ C)
    (hSob : ∀ u' : TauCeti.D1p0 ρ ⊤ p, ‖TauCeti.D1p0.sobolevEmbeddingL hexp u'‖ ≤ C * ‖u'‖)
    {u : ℕ → TauCeti.D1p0 ρ ⊤ p} {u₀ : TauCeti.D1p0 ρ ⊤ p}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 ρ ⊤ p) (u k))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.D1p0 ρ ⊤ p) u₀)))
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ f : C_c(E, ℝ), Tendsto (fun k ↦ ∫ x, f x *
      ‖(u k : Lp E p (ρ.restrict (⊤ : Opens E))) x‖ ^ p.toReal ∂ρ) atTop (𝓝 (∫ x, f x ∂μ)))
    (hν : ∀ f : C_c(E, ℝ), Tendsto (fun k ↦ ∫ x, f x *
      |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^ pstar.toReal ∂ρ)
      atTop (𝓝 (∫ x, f x ∂ν)))
    (x₀ : E) :
    ν.real {x₀} ^ (p.toReal / pstar.toReal) ≤ C ^ p.toReal * μ.real {x₀} := by
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  obtain ⟨_, _, _, hp_lt_pstar, hn_two, hp_real, hp_lt_pstar_real, _⟩ :=
    sobolev_exp_props (E := E) hpstar hexp
  have hp₀_pos : 0 < p.toReal := zero_lt_one.trans_le hp_real
  have hq₀_pos : 0 < pstar.toReal := hp₀_pos.trans hp_lt_pstar_real
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (hn_two.trans_lt' (by norm_num))
  have : NullSingletonClass ρ :=
    ⟨fun x ↦ by rw [← Metric.sphere_zero]; exact Measure.addHaar_sphere ρ x 0⟩
  let χ₀ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ψ : ℕ → E → ℝ := fun m x ↦ χ₀ (((m : ℝ) + 1) • (x - x₀))
  have hψ_smooth (m : ℕ) : ContDiff ℝ ∞ (ψ m) :=
    χ₀.contDiff.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))
  have hψ_supp (m : ℕ) : Function.support (ψ m) ⊆ Metric.closedBall x₀ (1 / ((m : ℝ) + 1)) := by
    intro x hx
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra hlt
    push Not at hlt
    have hs_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hge : χ₀.rOut ≤ dist (((m : ℝ) + 1) • (x - x₀)) 0 := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le]
      change (1 : ℝ) ≤ ((m : ℝ) + 1) * ‖x - x₀‖
      nlinarith [mul_lt_mul_of_pos_left hlt hs_pos, mul_one_div_cancel hs_pos.ne']
    have h0 : ((m : ℝ) + 1) • (x - x₀) ∉ Function.support (χ₀ : E → ℝ) := by
      rw [χ₀.support_eq, Metric.mem_ball, not_lt]
      exact hge
    exact hx (Function.notMem_support.mp h0)
  have hψ_cpt (m : ℕ) : HasCompactSupport (ψ m) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ _) (hψ_supp m)
  have hψ_pt (x : E) :
      Tendsto (fun m ↦ ψ m x) atTop (𝓝 (({x₀} : Set E).indicator 1 x)) := by
    by_cases hx : x = x₀
    · subst hx
      simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply]
      refine tendsto_const_nhds.congr fun m ↦ ?_
      dsimp only [ψ]; simp only [sub_self, smul_zero]
      exact (χ₀.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))).symm
    · simp only [Set.mem_singleton_iff, hx, not_false_eq_true, Set.indicator_of_notMem]
      have hpos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ‖x - x₀‖)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
      have hge : χ₀.rOut ≤ dist (((m : ℝ) + 1) • (x - x₀)) 0 := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        change (1 : ℝ) ≤ ((m : ℝ) + 1) * ‖x - x₀‖
        have hm' : 1 / ‖x - x₀‖ < (m : ℝ) + 1 :=
          hN.trans_le (by exact_mod_cast hm.trans (Nat.le_succ m))
        nlinarith [mul_lt_mul_of_pos_right hm' hpos, one_div_mul_cancel hpos.ne']
      have h0 : ((m : ℝ) + 1) • (x - x₀) ∉ Function.support (χ₀ : E → ℝ) := by
        rw [χ₀.support_eq, Metric.mem_ball, not_lt]
        exact hge
      exact (Function.notMem_support.mp h0).symm
  have hm_ineq (m : ℕ) :
      (∫ x, |ψ m x| ^ pstar.toReal ∂ν) ^ (1 / pstar.toReal) ≤
        C * ((∫ x, |ψ m x| ^ p.toReal ∂μ) ^ (1 / p.toReal) +
          (eLpNorm (fun x ↦
            (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x • ∇ (ψ m) x) p ρ).toReal) := by
    let g_pstar : C_c(E, ℝ) :=
      ⟨⟨fun x ↦ |ψ m x| ^ pstar.toReal,
        (Real.continuous_rpow_const hq₀_pos.le).comp (hψ_smooth m).continuous.abs⟩,
        HasCompactSupport.comp_left (f := ψ m) (g := fun t : ℝ ↦ |t| ^ pstar.toReal) (hψ_cpt m)
          (by simp [Real.zero_rpow hq₀_pos.ne'])⟩
    let g_p : C_c(E, ℝ) :=
      ⟨⟨fun x ↦ |ψ m x| ^ p.toReal,
        (Real.continuous_rpow_const hp₀_pos.le).comp (hψ_smooth m).continuous.abs⟩,
        HasCompactSupport.comp_left (f := ψ m) (g := fun t : ℝ ↦ |t| ^ p.toReal) (hψ_cpt m)
          (by simp [Real.zero_rpow hp₀_pos.ne'])⟩
    have hLHS : Tendsto (fun k ↦ (∫ x, |ψ m x| ^ pstar.toReal *
        |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^ pstar.toReal ∂ρ) ^
        (1 / pstar.toReal))
        atTop (𝓝 ((∫ x, |ψ m x| ^ pstar.toReal ∂ν) ^ (1 / pstar.toReal))) :=
      ((Real.continuous_rpow_const (by positivity)).continuousAt.tendsto).comp (hν g_pstar)
    have hRHS1 : Tendsto (fun k ↦ (∫ x, |ψ m x| ^ p.toReal *
        ‖(u k : Lp E p (ρ.restrict (⊤ : Opens E))) x‖ ^ p.toReal ∂ρ) ^ (1 / p.toReal))
        atTop (𝓝 ((∫ x, |ψ m x| ^ p.toReal ∂μ) ^ (1 / p.toReal))) :=
      ((Real.continuous_rpow_const (by positivity)).continuousAt.tendsto).comp (hμ g_p)
    have hcomm_diff : Tendsto (fun k ↦ (eLpNorm (fun x ↦
        ((TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x -
          (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x) • ∇ (ψ m) x) p ρ).toReal)
        atTop (𝓝 0) := by
      have hweak_diff : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 ρ ⊤ p) (u k - u₀))
          atTop (𝓝 0) := by
        simpa only [map_sub, sub_self] using
          hweak.sub (tendsto_const_nhds (x := toWeakSpace ℝ (TauCeti.D1p0 ρ ⊤ p) u₀))
      have h := d1p0_commutator_eLpNorm_toReal_tendsto_zero hpstar hexp hweak_diff
        (hψ_smooth m) (hψ_cpt m)
      refine h.congr fun k ↦ ?_
      rw [eLpNorm_restrict_top_eq]
      congr 1
      refine eLpNorm_congr_ae ?_
      have hc : (TauCeti.D1p0.sobolevEmbeddingL hexp (u k - u₀) : E → ℝ) =ᵐ[ρ]
          fun x ↦ (TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x -
            (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x := by
        rw [map_sub]
        exact (Lp.coeFn_sub (TauCeti.D1p0.sobolevEmbeddingL hexp (u k))
          (TauCeti.D1p0.sobolevEmbeddingL hexp u₀)).filter_mono
          (ae_mono (le_of_eq (by rw [Opens.coe_top, Measure.restrict_univ])))
      exact hc.mono fun x hx ↦ by dsimp only; rw [hx]
    have hRHS2 : Tendsto (fun k ↦ (eLpNorm (fun x ↦
        (TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x • ∇ (ψ m) x) p ρ).toReal)
        atTop (𝓝 ((eLpNorm (fun x ↦
          (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x • ∇ (ψ m) x) p ρ).toReal)) := by
      have hm_mem (w : TauCeti.D1p0 ρ ⊤ p) : MemLp (fun x ↦
          (TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ) x • ∇ (ψ m) x) p ρ :=
        memLp_smul_gradient_of_hasCompactSupport hp_lt_pstar.le
          (memLp_of_restrict_top (Lp.memLp (TauCeti.D1p0.sobolevEmbeddingL hexp w)))
          (hψ_smooth m) (hψ_cpt m)
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      simp only [Real.norm_eq_abs]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcomm_diff
        (fun _ ↦ abs_nonneg _) fun k ↦ ?_
      have htri := abs_norm_sub_norm_le ((hm_mem (u k)).toLp _) ((hm_mem u₀).toLp _)
      have hn1 : ‖(hm_mem (u k)).toLp _‖ = (eLpNorm (fun x ↦
          (TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x • ∇ (ψ m) x) p ρ).toReal :=
        Lp.norm_toLp _ _
      have hn2 : ‖(hm_mem u₀).toLp _‖ = (eLpNorm (fun x ↦
          (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x • ∇ (ψ m) x) p ρ).toReal :=
        Lp.norm_toLp _ _
      have hn12 : ‖(hm_mem (u k)).toLp _ - (hm_mem u₀).toLp _‖ = (eLpNorm (fun x ↦
          ((TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x -
            (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x) • ∇ (ψ m) x) p ρ).toReal := by
        rw [Lp.norm_def]
        congr 1
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hm_mem (u k)).toLp _) ((hm_mem u₀).toLp _),
          (hm_mem (u k)).coeFn_toLp, (hm_mem u₀).coeFn_toLp] with x hsub h1 h2
        simp only [Pi.sub_apply] at hsub ⊢
        rw [hsub, h1, h2, sub_smul]
      rwa [hn1, hn2, hn12] at htri
    have hRHS := (tendsto_const_nhds (x := C)).mul (hRHS1.add hRHS2)
    exact le_of_tendsto_of_tendsto' hLHS hRHS fun k ↦
      d1p0_cutoff_sobolev_integral_le hpstar hexp hC hSob (hψ_smooth m) (hψ_cpt m) (u k)
  have h_atom_lim {γ : Measure E} [IsFiniteMeasure γ] {r : ℝ} (hr : 0 < r) :
      Tendsto (fun m ↦ ∫ x, |ψ m x| ^ r ∂γ) atTop (𝓝 (γ.real {x₀})) := by
    have h1 : Tendsto (fun m ↦ ∫ x, |ψ m x| ^ r ∂γ) atTop
        (𝓝 (∫ x, ({x₀} : Set E).indicator 1 x ∂γ)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun m ↦ ((Real.continuous_rpow_const hr.le).comp
          (hψ_smooth m).continuous.abs).aestronglyMeasurable)
        (integrable_const 1)
        (fun m ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          dsimp only [ψ]
          exact Real.rpow_le_one (abs_nonneg _)
            (by rw [abs_of_nonneg χ₀.nonneg]; exact χ₀.le_one) hr.le)
        (Eventually.of_forall fun x ↦ by
          have hl := ((Real.continuous_rpow_const hr.le).continuousAt.tendsto).comp
            ((hψ_pt x).abs)
          refine hl.trans_eq ?_
          congr 1
          by_cases hx : x = x₀
          · subst hx; simp [Real.one_rpow]
          · simp [hx, Real.zero_rpow hr.ne'])
    rwa [integral_indicator_one (MeasurableSingletonClass.measurableSet_singleton x₀)] at h1
  have hcomm_zero : Tendsto (fun m ↦ (eLpNorm (fun x ↦
      (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x • ∇ (ψ m) x) p ρ).toReal)
      atTop (𝓝 0) := by
    have ht : ENNReal.HolderTriple pstar (finrank ℝ E : ℝ≥0∞) p := ENNReal.HolderTriple.mk hexp
    have hf₀_mem : MemLp (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) pstar ρ :=
      memLp_of_restrict_top (Lp.memLp (TauCeti.D1p0.sobolevEmbeddingL hexp u₀))
    have hgrad_const (m : ℕ) :
        eLpNorm (∇ (ψ m)) (finrank ℝ E : ℝ≥0∞) ρ =
          eLpNorm (∇ (χ₀ : E → ℝ)) (finrank ℝ E : ℝ≥0∞) ρ :=
      eLpNorm_grad_shrinking_bump (finrank ℝ E) hn_two rfl χ₀ x₀ m
    have hgrad_ne_top : eLpNorm (∇ (χ₀ : E → ℝ)) (finrank ℝ E : ℝ≥0∞) ρ ≠ ⊤ :=
      (((χ₀.contDiff (n := (1 : ℕ∞))).continuous_gradient one_ne_zero).memLp_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact χ₀.hasCompactSupport fun x hx ↦ by
          by_contra hnot
          apply hx
          rw [_root_.gradient, fderiv_of_notMem_tsupport ℝ hnot, map_zero])).eLpNorm_ne_top
    have hball_tend : Tendsto (fun m : ℕ ↦
        eLpNorm (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) pstar
          (ρ.restrict (Metric.closedBall x₀ (1 / ((m : ℝ) + 1))))) atTop (𝓝 0) :=
      (TauCeti.tendsto_eLpNorm_restrict_closedBall hpstar hf₀_mem x₀).comp
        tendsto_one_div_add_atTop_nhds_zero_nat
    have heLp_tend : Tendsto (fun m : ℕ ↦ eLpNorm (fun x ↦
        (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x • ∇ (ψ m) x) p ρ) atTop (𝓝 0) := by
      have hmul : Tendsto (fun m : ℕ ↦
          eLpNorm (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) pstar
            (ρ.restrict (Metric.closedBall x₀ (1 / ((m : ℝ) + 1)))) *
          eLpNorm (∇ (χ₀ : E → ℝ)) (finrank ℝ E : ℝ≥0∞) ρ) atTop (𝓝 0) := by
        simpa only [one_div,
          zero_mul] using ENNReal.Tendsto.mul_const hball_tend (Or.inr hgrad_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ zero_le)
        fun m ↦ ?_
      have hsupp_eq : (fun x ↦ (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x • ∇ (ψ m) x) =
          fun x ↦ (Metric.closedBall x₀ (1 / ((m : ℝ) + 1))).indicator
            (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x • ∇ (ψ m) x := by
        funext x
        by_cases hx : x ∈ Metric.closedBall x₀ (1 / ((m : ℝ) + 1))
        · rw [Set.indicator_of_mem hx]
        · have hnot : x ∉ tsupport (ψ m) := fun h ↦ hx (closure_minimal (hψ_supp m)
            Metric.isClosed_closedBall h)
          have hg0 : ∇ (ψ m) x = 0 := by
            rw [_root_.gradient, fderiv_of_notMem_tsupport ℝ hnot, map_zero]
          rw [Set.indicator_of_notMem hx, hg0, smul_zero, zero_smul]
      rw [hsupp_eq]
      calc eLpNorm (fun x ↦ (Metric.closedBall x₀ (1 / ((m : ℝ) + 1))).indicator
            (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x • ∇ (ψ m) x) p ρ
          ≤ eLpNorm ((Metric.closedBall x₀ (1 / ((m : ℝ) + 1))).indicator
              (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ)) pstar ρ *
            eLpNorm (∇ (ψ m)) (finrank ℝ E : ℝ≥0∞) ρ :=
            eLpNorm_smul_le_mul_eLpNorm
              (hf₀_mem.aestronglyMeasurable.indicator Metric.isClosed_closedBall.measurableSet)
              ((hψ_smooth m).continuous_gradient (by simp)).aestronglyMeasurable
        _ = eLpNorm (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) pstar
              (ρ.restrict (Metric.closedBall x₀ (1 / ((m : ℝ) + 1)))) *
            eLpNorm (∇ (χ₀ : E → ℝ)) (finrank ℝ E : ℝ≥0∞) ρ := by
            rw [eLpNorm_indicator_eq_eLpNorm_restrict
              Metric.isClosed_closedBall.measurableSet.nullMeasurableSet, hgrad_const m]
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp heLp_tend
  have hLHS_lim : Tendsto (fun m ↦ (∫ x, |ψ m x| ^ pstar.toReal ∂ν) ^ (1 / pstar.toReal))
      atTop (𝓝 (ν.real {x₀} ^ (1 / pstar.toReal))) :=
    ((Real.continuous_rpow_const (by positivity)).continuousAt.tendsto).comp
      (h_atom_lim hq₀_pos)
  have hRHS_lim : Tendsto (fun m ↦ C * ((∫ x, |ψ m x| ^ p.toReal ∂μ) ^ (1 / p.toReal) +
      (eLpNorm (fun x ↦ (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x •
        ∇ (ψ m) x) p ρ).toReal))
      atTop (𝓝 (C * (μ.real {x₀} ^ (1 / p.toReal)))) := by
    simpa only [Function.comp_def, add_zero] using tendsto_const_nhds.mul
      ((((Real.continuous_rpow_const (by positivity)).continuousAt.tendsto).comp
        (h_atom_lim hp₀_pos)).add hcomm_zero)
  have h_final := le_of_tendsto_of_tendsto' hLHS_lim hRHS_lim hm_ineq
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg measureReal_nonneg _) h_final hp₀_pos.le
  rwa [← Real.rpow_mul measureReal_nonneg, one_div_mul_eq_div,
    Real.mul_rpow hC (Real.rpow_nonneg measureReal_nonneg _),
    ← Real.rpow_mul measureReal_nonneg, one_div_mul_cancel hp₀_pos.ne', Real.rpow_one] at hpow

end PointwiseAtom

/-- **Vague convergence to a Dirac mass at the origin**: nonnegative integrable densities with
constant integral `c ≥ 0` supported inside shrinking balls `closedBall 0 (r k)` (`r k → 0`)
converge vaguely to `c δ₀`. -/
theorem tendsto_vague_dirac_zero_of_support_ball {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [BorelSpace E] {ρ : Measure E}
    {g : ℕ → E → ℝ} {c : ℝ} (hc : 0 ≤ c) (hg_nn : ∀ k x, 0 ≤ g k x)
    (hg_int : ∀ k, Integrable (g k) ρ) (hg_tot : ∀ k, ∫ x, g k x ∂ρ = c)
    {r : ℕ → ℝ} (hr0 : Tendsto r atTop (𝓝 0))
    (hg_supp : ∀ k, ∀ᵐ x ∂ρ, x ∉ Metric.closedBall (0 : E) (r k) → g k x = 0)
    (f : C_c(E, ℝ)) :
    Tendsto (fun k ↦ ∫ x, f x * g k x ∂ρ) atTop
      (𝓝 (∫ x, f x ∂(ENNReal.ofReal c • Measure.dirac 0))) := by
  have hdirac : ∫ x, f x ∂(ENNReal.ofReal c • Measure.dirac 0) = c * f 0 := by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hc, smul_eq_mul]
  rw [hdirac, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt
    (ε / (c + 1)) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hr0 δ hδ
  refine ⟨N, fun k hk ↦ ?_⟩
  have hrk : r k < δ := by
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero] at h1
    exact (le_abs_self _).trans_lt h1
  have hcf : c * f 0 = ∫ x, f 0 * g k x ∂ρ := by
    rw [integral_const_mul, hg_tot k, mul_comm]
  have hf_int : Integrable (fun x ↦ f x * g k x) ρ :=
    (hg_int k).bdd_mul f.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      have hle_b := BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction x
      simpa [CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply,
        Real.norm_eq_abs] using hle_b)
  have hdiff_eq : ∫ x, f x * g k x ∂ρ - c * f 0 = ∫ x, (f x - f 0) * g k x ∂ρ := by
    rw [hcf, ← integral_sub hf_int ((hg_int k).const_mul (f 0))]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); ring
  have hbound_ae : ∀ᵐ x ∂ρ, ‖(f x - f 0) * g k x‖ ≤ (ε / (c + 1)) * g k x := by
    filter_upwards [hg_supp k] with x hx_out
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn k x)]
    by_cases hx : x ∈ Metric.closedBall (0 : E) (r k)
    · have hdx : dist x 0 < δ := (Metric.mem_closedBall.mp hx).trans_lt hrk
      exact mul_le_mul_of_nonneg_right (le_of_lt (by simpa [Real.dist_eq] using hfδ hdx))
        (hg_nn k x)
    · simp [hx_out hx]
  have hnorm_le : |∫ x, f x * g k x ∂ρ - c * f 0| ≤ (ε / (c + 1)) * c := by
    rw [hdiff_eq]
    calc |∫ x, (f x - f 0) * g k x ∂ρ|
        = ‖∫ x, (f x - f 0) * g k x ∂ρ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖(f x - f 0) * g k x‖ ∂ρ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (ε / (c + 1)) * g k x ∂ρ :=
          integral_mono_ae (hf_int.sub ((hg_int k).const_mul (f 0)) |>.congr
            (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply]; ring)).norm
            ((hg_int k).const_mul _) hbound_ae
      _ = (ε / (c + 1)) * c := by rw [integral_const_mul, hg_tot k]
  rw [Real.dist_eq]
  calc |∫ x, f x * g k x ∂ρ - c * f 0| ≤ (ε / (c + 1)) * c := hnorm_le
    _ < (ε / (c + 1)) * (c + 1) := by gcongr; linarith
    _ = ε := by field_simp

end Variational
