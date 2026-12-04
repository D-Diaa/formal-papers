module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev.Compatibility
public import PaperLib.Analysis.PDE.NeumannEvolution.Parabolic

import PaperLib.Analysis.Sobolev.Stampacchia.Clamp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Green's Identity on $W^{1,2}(\Omega)$ and $L^2(\Omega)$ Weak Homogeneous Neumann Parabolic Solver

This module bridges the spectral Neumann parabolic solver in `NeumannEvolution.Parabolic` with
`L²(Ω)`-initial-datum weak homogeneous Neumann parabolic trajectories on smooth bounded Euclidean
domains:

1. **Green's identity on all of `W^{1,2}(Ω)`** (`neumannCompatibleW2p_inner_gradient_eq`, under
   standard Lean axioms): extends `IsNeumannCompatibleW2p Ω 2 ρ₀` from `C¹_c(ℝ^N)` test functions
   to arbitrary
   `v ∈ W^{1,2}(Ω)` via Stampacchia clamping and bounded `C¹` approximation on smooth bounded
   domains.
2. **`L²(Ω)`-initial-datum weak homogeneous Neumann parabolic solver and integrated
   identification** (`exists_l2_weakNeumannParabolic`,
   `ae_eq_of_isLinearNeumannParabolicSolution_of_l2_weak`, under standard Lean axioms): constructs
   a weak trajectory
   `w ∈ C⁰([0, T]; L²(Ω)) ∩ L²(0, T; W^{1,2}(Ω))` for `u₀ ∈ L²(Ω)` and `H ∈ L²(0, T; L²(Ω))`,
   proves both the integrated `W^{1,2}` formulation and the space-time variational identity
   against `C¹` test functions vanishing at `t = T`, and identifies `w` with `ρ'` when `ρ` solves
   `IsLinearNeumannParabolicSolution` with Neumann-compatible `ρ₀ ∈ W^{2,2}(Ω)`.

## Main declarations

* `TauCeti.PDE.neumannCompatibleW2p_inner_gradient_eq`
* `TauCeti.PDE.exists_l2_weakNeumannParabolic`
* `TauCeti.PDE.ae_eq_of_isLinearNeumannParabolicSolution_of_l2_weak`
-/

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

public section
noncomputable section
namespace TauCeti.PDE

open PaperLib.PDE

/-! ### Part 1: Green's identity extension to all `v ∈ W^{1,2}(Ω)` -/

section GreenIdentityW1p

private lemma neumannCompatibleW2p_inner_gradient_eq_of_bounded {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {ρ₀ : TauCeti.Wkp volume Ω 2 2} (hcompat : IsNeumannCompatibleW2p Ω 2 ρ₀)
    (v : TauCeti.W1p volume Ω 2) {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      |TauCeti.W1p.value v x| ≤ M) :
    ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ₀), TauCeti.W1p.gradient v⟫_ℝ =
      -⟪wkpWeakLaplacian ρ₀, TauCeti.W1p.value v⟫_ℝ := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ.isBounded
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  obtain ⟨ψ, hψ_cd, hψ_bd, hψ_ae, hψ_grad⟩ :=
    exists_seq_contDiff_bounded_tendsto_W1p hN hΩ v hM hv
  set g₀ := TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ₀)
  set Δ₀ := wkpWeakLaplacian ρ₀
  have hgreen : ∀ j,
      (∫ x in ↑Ω, inner ℝ (g₀ x) (gradient (ψ j) x)) = -∫ x in ↑Ω, (Δ₀ : _ → ℝ) x * ψ j x :=
    fun j ↦ isNeumannCompatibleW2p_pairing_of_isBounded hΩ.isBounded hcompat (hψ_cd j)
  have hgrad_lim : Tendsto (fun j ↦ ∫ x in ↑Ω, inner ℝ (g₀ x) (gradient (ψ j) x))
      atTop (𝓝 ⟪g₀, TauCeti.W1p.gradient v⟫_ℝ) := by
    rw [L2.inner_def, Metric.tendsto_nhds]; intro ε hε
    have hmul : Tendsto (fun j ↦ ‖g₀‖ *
        Real.sqrt (∫ x in ↑Ω, ‖gradient (ψ j) x - TauCeti.W1p.gradient v x‖ ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp hψ_grad).const_mul ‖g₀‖
    filter_upwards [Metric.tendsto_nhds.mp hmul ε hε] with j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hj; rw [Real.dist_eq]
    have hgm : MemLp (gradient (ψ j)) 2 μ :=
      ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        ((hψ_cd j).continuous_fderiv one_ne_zero)).continuousOn.memLp_restrict_of_subset_isCompact
        hΩ.isBounded.isCompact_closure Ω.isOpen.measurableSet subset_closure 2
    have hdm : MemLp (fun x ↦ gradient (ψ j) x - TauCeti.W1p.gradient v x) 2 μ :=
      hgm.sub (Lp.memLp (TauCeti.W1p.gradient v))
    let dLp := hdm.toLp _
    have hsub : (∫ x in ↑Ω, inner ℝ (g₀ x) (gradient (ψ j) x)) -
        (∫ x in ↑Ω, inner ℝ (g₀ x) (TauCeti.W1p.gradient v x)) = ⟪g₀, dLp⟫_ℝ := by
      rw [← integral_sub ((Lp.memLp g₀).integrable_inner hgm)
        ((Lp.memLp g₀).integrable_inner (Lp.memLp _)), L2.inner_def]
      exact integral_congr_ae (hdm.coeFn_toLp.mono fun x hx ↦ by
        change _ = inner ℝ (g₀ x) (dLp x); rw [hx, inner_sub_right])
    have hdn : ‖dLp‖ =
        Real.sqrt (∫ x in ↑Ω, ‖gradient (ψ j) x - TauCeti.W1p.gradient v x‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg dLp), ← Lp.integral_norm_sq_eq_norm_sq dLp]
      exact congrArg Real.sqrt (integral_congr_ae (hdm.coeFn_toLp.mono fun x hx ↦ by
        change ‖dLp x‖ ^ 2 = _; rw [hx]))
    rw [hsub]; exact ((abs_real_inner_le_norm g₀ dLp).trans_eq (by rw [hdn])).trans_lt hj
  have hval_lim : Tendsto (fun j ↦ -∫ x in ↑Ω, (Δ₀ : _ → ℝ) x * ψ j x)
      atTop (𝓝 (-⟪Δ₀, TauCeti.W1p.value v⟫_ℝ)) := by
    refine Tendsto.neg ?_
    have hi : ⟪Δ₀, TauCeti.W1p.value v⟫_ℝ = ∫ x in ↑Ω, (Δ₀ : _ → ℝ) x * TauCeti.W1p.value v x := by
      rw [L2.inner_def]
      exact integral_congr_ae (.of_forall fun x ↦ by
        simp only [RCLike.inner_apply, conj_trivial, mul_comm])
    rw [hi]
    exact tendsto_integral_of_dominated_convergence (fun x ↦ |(Δ₀ : _ → ℝ) x| * M)
      (fun j ↦ (Lp.aestronglyMeasurable Δ₀).mul (hψ_cd j).continuous.aestronglyMeasurable)
      (((Lp.memLp Δ₀).integrable one_le_two).norm.mul_const M)
      (fun j ↦ .of_forall fun x ↦ by
        change ‖(Δ₀ : _ → ℝ) x * ψ j x‖ ≤ |(Δ₀ : _ → ℝ) x| * M
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hψ_bd j x) (abs_nonneg _))
      (hψ_ae.mono fun x hx ↦ hx.const_mul ((Δ₀ : _ → ℝ) x))
  exact tendsto_nhds_unique (hgrad_lim.congr hgreen) hval_lim

/-- **Green's identity on all of `W^{1,2}(Ω)`**: on any
smooth bounded domain `Ω ⊂ ℝ^N` (`N ≥ 1`), every homogeneous Neumann-compatible `ρ₀ ∈ W^{2,2}(Ω)`
satisfies `⟪∇ρ₀, ∇v⟫_{L²(Ω)} = -⟪Δ_w ρ₀, v⟫_{L²(Ω)}` for all `v ∈ W^{1,2}(Ω)`. -/
theorem neumannCompatibleW2p_inner_gradient_eq {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {ρ₀ : TauCeti.Wkp volume Ω 2 2} (hcompat : IsNeumannCompatibleW2p Ω 2 ρ₀)
    (v : TauCeti.W1p volume Ω 2) :
    ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ₀), TauCeti.W1p.gradient v⟫_ℝ =
      -⟪wkpWeakLaplacian ρ₀, TauCeti.W1p.value v⟫_ℝ := by
  have hp2 : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  let v_k : ℕ → TauCeti.W1p volume Ω 2 := fun k ↦
    TauCeti.W1p.clamp hp2 (neg_nonpos.mpr (Nat.cast_nonneg k)) (Nat.cast_nonneg k) v
  have hcl : Tendsto v_k atTop (𝓝 v) := TauCeti.W1p.tendsto_clamp_nat_atTop hp2 v
  have heq_k : ∀ k : ℕ,
      ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ₀), TauCeti.W1p.gradient (v_k k)⟫_ℝ =
        -⟪wkpWeakLaplacian ρ₀, TauCeti.W1p.value (v_k k)⟫_ℝ := fun k ↦
    neumannCompatibleW2p_inner_gradient_eq_of_bounded hN hΩ hcompat (v_k k) (Nat.cast_nonneg k)
      ((TauCeti.W1p.value_clamp_ae hp2 (neg_nonpos.mpr (Nat.cast_nonneg k))
        (Nat.cast_nonneg k) v).mono fun x hx ↦ by
        rw [hx, abs_le]
        exact ⟨le_min (le_max_right _ _) (by linarith [Nat.cast_nonneg (α := ℝ) k]),
          min_le_right _ _⟩)
  have hlhs : Tendsto (fun k ↦
      ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ₀), TauCeti.W1p.gradient (v_k k)⟫_ℝ)
      atTop (𝓝 ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ₀), TauCeti.W1p.gradient v⟫_ℝ) :=
    ((innerSL ℝ (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ₀))).continuous.tendsto _).comp
      (by simpa only [Function.comp_def, TauCeti.W1p.gradientL_apply] using
        (TauCeti.W1p.gradientL.continuous.tendsto v).comp hcl)
  have hrhs : Tendsto (fun k ↦ -⟪wkpWeakLaplacian ρ₀, TauCeti.W1p.value (v_k k)⟫_ℝ)
      atTop (𝓝 (-⟪wkpWeakLaplacian ρ₀, TauCeti.W1p.value v⟫_ℝ)) :=
    (((innerSL ℝ (wkpWeakLaplacian ρ₀)).continuous.tendsto _).comp
      (by simpa only [Function.comp_def, TauCeti.W1p.valueL_apply] using
        (TauCeti.W1p.valueL.continuous.tendsto v).comp hcl)).neg
  exact tendsto_nhds_unique (hlhs.congr heq_k) hrhs

end GreenIdentityW1p

/-! ### Part 2: `L²(Ω)`-initial-datum weak homogeneous Neumann parabolic solver -/

section L2WeakSolver

private lemma isFiniteMeasure_Ioo_local (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma l2_inner_ae_eq_integral_mul {E : Type*} [MeasureSpace E] {Ω : Set E}
    (u v : Lp ℝ 2 (volume.restrict Ω)) {f : E → ℝ} (hf : (v : E → ℝ) =ᵐ[volume.restrict Ω] f) :
    ⟪u, v⟫_ℝ = ∫ x in Ω, (u : E → ℝ) x * f x := by
  rw [L2.inner_def]
  exact integral_congr_ae (hf.mono fun x hx ↦ by
    simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm])

private def modeTraj (κ μ c₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(μ / κ) * t) * c₀ +
    κ⁻¹ * Real.exp (-(μ / κ) * t) * ∫ s in (0 : ℝ)..t, Real.exp ((μ / κ) * s) * g s

private def modeDeriv (κ μ c₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  κ⁻¹ * (g t - μ * modeTraj κ μ c₀ g t)

private lemma modeTraj_zero (κ μ c₀ : ℝ) (g : ℝ → ℝ) : modeTraj κ μ c₀ g 0 = c₀ := by
  simp [modeTraj]

private lemma mode_ode_pointwise {κ : ℝ} (hκ : 0 < κ) (μ c₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    κ * modeDeriv κ μ c₀ g t + μ * modeTraj κ μ c₀ g t = g t := by
  dsimp only [modeDeriv]; rw [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]; ring

private lemma exp_mul_integrableOn_local {T : ℝ} (α : ℝ) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo 0 T) volume) :
    IntegrableOn (fun s ↦ Real.exp (α * s) * g s) (Ioo 0 T) volume := by
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (α * s)) := by fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine (hg.norm.const_mul M).mono' (hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM s (Ioo_subset_Icc_self hs)) (norm_nonneg (g s))

private lemma continuousOn_modeTraj {T : ℝ} (hT : 0 ≤ T) (κ μ c₀ : ℝ)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T) volume) :
    ContinuousOn (modeTraj κ μ c₀ g) (Icc 0 T) :=
  ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(μ / κ) * t) * c₀).continuousOn).add <|
    ((by fun_prop : Continuous fun t : ℝ ↦ κ⁻¹ * Real.exp (-(μ / κ) * t)).continuousOn).mul
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        (exp_mul_integrableOn_local (μ / κ) hg) ⟨le_rfl, hT⟩)

private lemma acOnInterval_modeTraj {T : ℝ} (hT : 0 ≤ T) (κ μ c₀ : ℝ)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T) volume) :
    AbsolutelyContinuousOnInterval (modeTraj κ μ c₀ g) 0 T := by
  have hint : IntervalIntegrable (fun s ↦ Real.exp ((μ / κ) * s) * g s) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr (exp_mul_integrableOn_local (μ / κ) hg)
  have hc1 : ContDiff ℝ 1 (fun t : ℝ ↦ Real.exp (-(μ / κ) * t) * c₀) := by fun_prop
  have hc2 : ContDiff ℝ 1 (fun t : ℝ ↦ κ⁻¹ * Real.exp (-(μ / κ) * t)) := by fun_prop
  exact hc1.contDiffOn.absolutelyContinuousOnInterval.add
    (hc2.contDiffOn.absolutelyContinuousOnInterval.fun_mul
      (hint.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc))

private lemma ae_hasDerivAt_modeTraj {T : ℝ} (hT : 0 ≤ T) {κ : ℝ} (hκ : 0 < κ)
    (μ c₀ : ℝ) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T) volume) :
    ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt (modeTraj κ μ c₀ g) (modeDeriv κ μ c₀ g t) t := by
  have hint : IntervalIntegrable (fun s ↦ Real.exp ((μ / κ) * s) * g s) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr (exp_mul_integrableOn_local (μ / κ) hg)
  filter_upwards [hint.ae_hasDerivAt_integral] with t ht ht_mem
  have hd_e1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-(μ / κ) * r))
      (Real.exp (-(μ / κ) * t) * -(μ / κ)) t :=
    (((hasDerivAt_id' t).const_mul (-(μ / κ))).congr_deriv (mul_one _)).exp
  refine ((hd_e1.mul_const c₀).add
    ((hd_e1.const_mul κ⁻¹).mul (ht ht_mem 0 left_mem_uIcc))).congr_deriv ?_
  have hexp_cancel : Real.exp (-(μ / κ) * t) * Real.exp ((μ / κ) * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  dsimp only [modeDeriv, modeTraj]
  have hrew : κ⁻¹ * (Real.exp (-(μ / κ) * t) * -(μ / κ)) *
        (∫ s in (0 : ℝ)..t, Real.exp ((μ / κ) * s) * g s) +
      κ⁻¹ * Real.exp (-(μ / κ) * t) * (Real.exp ((μ / κ) * t) * g t) =
      κ⁻¹ * (Real.exp (-(μ / κ) * t) * Real.exp ((μ / κ) * t)) * g t -
        κ⁻¹ * μ * (κ⁻¹ * Real.exp (-(μ / κ) * t) *
          ∫ s in (0 : ℝ)..t, Real.exp ((μ / κ) * s) * g s) := by
    field_simp [hκ.ne']; ring
  rw [hrew, hexp_cancel, mul_one]; field_simp [hκ.ne']; ring

private lemma mode_l2_energy_bound {T κ μ : ℝ} (hT : 0 < T) (hκ : 0 < κ) (hμ : 0 ≤ μ)
    (c₀ : ℝ) {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    (∀ t ∈ Icc 0 T,
      κ * (modeTraj κ μ c₀ g t - c₀) + μ * ∫ s in (0 : ℝ)..t, modeTraj κ μ c₀ g s =
        ∫ s in (0 : ℝ)..t, g s) ∧
    (∀ t ∈ Icc 0 T,
      modeTraj κ μ c₀ g t ^ 2 ≤ 2 * c₀ ^ 2 + 2 * T * (κ⁻¹) ^ 2 * ∫ s in Ioo 0 T, g s ^ 2) ∧
    μ * (∫ s in Ioo 0 T, modeTraj κ μ c₀ g s ^ 2) ≤
      (κ / 2 + T) * c₀ ^ 2 + (T ^ 2 * (κ⁻¹) ^ 2 + 1 / 2) * ∫ s in Ioo 0 T, g s ^ 2 := by
  have := isFiniteMeasure_Ioo_local 0 T
  set c := modeTraj κ μ c₀ g; set c' := modeDeriv κ μ c₀ g
  have hg_int : IntegrableOn g (Ioo 0 T) volume := hg.integrable one_le_two
  have hc_cont : ContinuousOn c (Icc 0 T) := continuousOn_modeTraj hT.le κ μ c₀ hg_int
  have hc_mem : MemLp c 2 (volume.restrict (Ioo 0 T)) :=
    hc_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hc'_mem : MemLp c' 2 (volume.restrict (Ioo 0 T)) :=
    (hg.sub (hc_mem.const_mul μ)).const_mul κ⁻¹
  have hint_ode : ∀ t ∈ Icc 0 T,
      κ * (c t - c₀) + μ * ∫ s in (0 : ℝ)..t, c s = ∫ s in (0 : ℝ)..t, g s := fun t ht ↦ by
    have hac := (acOnInterval_modeTraj hT.le κ μ c₀ hg_int).mono
      (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2)
    have hftc : c t - c₀ = ∫ s in (0 : ℝ)..t, c' s := by
      have h1 := hac.integral_deriv_eq_sub; rw [modeTraj_zero] at h1; rw [← h1]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_hasDerivAt_modeTraj hT.le hκ μ c₀ hg_int] with s hs hs_mem
      rw [uIoc_of_le ht.1] at hs_mem
      exact (hs (by rw [uIcc_of_le hT.le]; exact ⟨hs_mem.1.le, hs_mem.2.trans ht.2⟩)).deriv
    rw [hftc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add
        (((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
          ((hc'_mem.integrable one_le_two).mono_measure
            (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))).const_mul κ)
        (((hc_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1).const_mul μ)]
    exact intervalIntegral.integral_congr_ae (.of_forall fun s _ ↦ mode_ode_pointwise hκ μ c₀ g s)
  have hcs_g : ∀ t ∈ Icc 0 T, (∫ s in Ioo 0 t, |g s|) ^ 2 ≤ T * ∫ s in Ioo 0 T, g s ^ 2 := by
    intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | _
    · simp only [Ioo_self, Measure.restrict_empty, integral_zero_measure, zero_pow two_ne_zero]
      exact mul_nonneg hT.le (integral_nonneg fun _ ↦ sq_nonneg _)
    · have := isFiniteMeasure_Ioo_local 0 t
      have hg_t := hg.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
      have h1_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo 0 t)) := memLp_const 1
      set u₁ := h1_mem.toLp _; set ug := hg_t.abs.toLp |g|
      have hcs := real_inner_le_norm u₁ ug
      have hinner : ⟪u₁, ug⟫_ℝ = ∫ s in Ioo 0 t, |g s| := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [h1_mem.coeFn_toLp, hg_t.abs.coeFn_toLp] with s h1 h2
        change ⟪u₁ s, ug s⟫_ℝ = |g s|
        rw [h1, h2, Pi.abs_apply, RCLike.inner_apply, conj_trivial, mul_one]
      have hnorm1 : ‖u₁‖ ^ 2 = t := by
        rw [← Lp.integral_norm_sq_eq_norm_sq u₁, integral_congr_ae
          (h1_mem.coeFn_toLp.mono fun s hs ↦ by rw [hs, norm_one, one_pow]),
          setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal ht.1, smul_eq_mul, mul_one]
      have hnormg : ‖ug‖ ^ 2 ≤ ∫ s in Ioo 0 T, g s ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq ug, integral_congr_ae
          (hg_t.abs.coeFn_toLp.mono fun s hs ↦ by
            rw [hs, Pi.abs_apply, Real.norm_eq_abs, abs_abs, sq_abs])]
        exact setIntegral_mono_set hg.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
          (Ioo_subset_Ioo_right ht.2).eventuallySubset
      rw [hinner] at hcs
      calc (∫ s in Ioo 0 t, |g s|) ^ 2 ≤ (‖u₁‖ * ‖ug‖) ^ 2 :=
            pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) hcs 2
        _ = t * ‖ug‖ ^ 2 := by rw [mul_pow, hnorm1]
        _ ≤ T * ∫ s in Ioo 0 T, g s ^ 2 := mul_le_mul ht.2 hnormg (sq_nonneg _) hT.le
  have hc_sup : ∀ t ∈ Icc 0 T,
      c t ^ 2 ≤ 2 * c₀ ^ 2 + 2 * T * (κ⁻¹) ^ 2 * ∫ s in Ioo 0 T, g s ^ 2 := fun t ht ↦ by
    have habs1 : |Real.exp (-(μ / κ) * t) * c₀| ≤ |c₀| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (abs_nonneg _) <| Real.exp_le_one_iff.mpr <| by
        have := mul_nonneg (div_nonneg hμ hκ.le) ht.1; linarith
    have hexp_g_int := (exp_mul_integrableOn_local (μ / κ) hg_int).mono_set
      (Ioo_subset_Ioo_right ht.2)
    have habs2 : |κ⁻¹ * Real.exp (-(μ / κ) * t) *
          ∫ s in (0 : ℝ)..t, Real.exp ((μ / κ) * s) * g s| ≤ κ⁻¹ * ∫ s in Ioo 0 t, |g s| := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
        abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hκ), abs_of_pos (Real.exp_pos _), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hκ.le)
      calc Real.exp (-(μ / κ) * t) * |∫ s in Ioo 0 t, Real.exp ((μ / κ) * s) * g s|
          ≤ Real.exp (-(μ / κ) * t) * ∫ s in Ioo 0 t, |Real.exp ((μ / κ) * s) * g s| :=
            mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (Real.exp_pos _).le
        _ = ∫ s in Ioo 0 t, Real.exp (-(μ / κ) * t) * |Real.exp ((μ / κ) * s) * g s| :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ s in Ioo 0 t, |g s| :=
            setIntegral_mono_on (hexp_g_int.abs.const_mul _)
              ((hg_int.mono_set (Ioo_subset_Ioo_right ht.2)).abs) measurableSet_Ioo fun s hs ↦ by
                rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add]
                exact mul_le_of_le_one_left (abs_nonneg _) <| Real.exp_le_one_iff.mpr <| by
                  have := mul_nonneg (div_nonneg hμ hκ.le) (sub_nonneg.mpr hs.2.le); linarith
    have hsq_le : c t ^ 2 ≤ (|c₀| + κ⁻¹ * ∫ s in Ioo 0 t, |g s|) ^ 2 := by
      rw [← sq_abs (c t)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans (add_le_add habs1 habs2)) 2
    nlinarith [sq_abs c₀, sq_nonneg (|c₀| - κ⁻¹ * ∫ s in Ioo 0 t, |g s|),
      mul_le_mul_of_nonneg_left (hcs_g t ht) (show 0 ≤ 2 * (κ⁻¹) ^ 2 by positivity)]
  refine ⟨hint_ode, hc_sup, ?_⟩
  have hac := acOnInterval_modeTraj hT.le κ μ c₀ hg_int
  have hftc_sq := (hac.fun_mul hac).integral_deriv_eq_sub
  rw [modeTraj_zero] at hftc_sq
  have hd_sq : ∫ s in (0 : ℝ)..T, deriv (fun r ↦ c r * c r) s =
      ∫ s in (0 : ℝ)..T, 2 * c s * c' s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_hasDerivAt_modeTraj hT.le hκ μ c₀ hg_int] with s hs hs_mem
    rw [((hs (uIoc_subset_uIcc hs_mem)).fun_mul (hs (uIoc_subset_uIcc hs_mem))).deriv]; ring
  rw [hd_sq] at hftc_sq
  have hi_cc' : IntervalIntegrable (fun s ↦ κ * c' s * c s) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
      (((hc'_mem.integrable_mul hc_mem).const_mul κ).congr
        (.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring))
  have hi_c2 : IntervalIntegrable (fun s ↦ μ * c s ^ 2) volume 0 T :=
    ((hc_cont.pow 2).intervalIntegrable_of_Icc hT.le).const_mul μ
  have hadd : (∫ s in (0 : ℝ)..T, κ * c' s * c s) + (∫ s in (0 : ℝ)..T, μ * c s ^ 2) =
      ∫ s in (0 : ℝ)..T, g s * c s := by
    rw [← intervalIntegral.integral_add hi_cc' hi_c2]
    exact intervalIntegral.integral_congr_ae (.of_forall fun s _ ↦ by
      calc κ * c' s * c s + μ * c s ^ 2 = (κ * c' s + μ * c s) * c s := by ring
        _ = g s * c s := by rw [mode_ode_pointwise hκ μ c₀ g s])
  have hterm1 : ∫ s in (0 : ℝ)..T, κ * c' s * c s = (κ / 2) * (c T ^ 2 - c₀ ^ 2) := by
    have h1 : ∫ s in (0 : ℝ)..T, κ * c' s * c s =
        (κ / 2) * ∫ s in (0 : ℝ)..T, 2 * c s * c' s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr_ae (.of_forall fun _ _ ↦ by ring)
    rw [h1, hftc_sq]; change (κ / 2) * (c T * c T - c₀ * c₀) = _; ring
  rw [hterm1, intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo] at hadd
  have hg2_i : Integrable (fun s ↦ (1 / 2) * g s ^ 2) (volume.restrict (Ioo 0 T)) :=
    hg.integrable_sq.const_mul (1 / 2)
  have hc2_i : Integrable (fun s ↦ (1 / 2) * c s ^ 2) (volume.restrict (Ioo 0 T)) :=
    hc_mem.integrable_sq.const_mul (1 / 2)
  have hgc_le : ∫ s in Ioo 0 T, g s * c s ≤
      (1 / 2) * (∫ s in Ioo 0 T, g s ^ 2) + (1 / 2) * ∫ s in Ioo 0 T, c s ^ 2 := by
    calc ∫ s in Ioo 0 T, g s * c s
        ≤ ∫ s in Ioo 0 T, ((1 / 2) * g s ^ 2 + (1 / 2) * c s ^ 2) :=
          integral_mono_ae (hg.integrable_mul hc_mem)
            ((hg2_i.add hc2_i).congr (.of_forall fun _ ↦ rfl))
            (.of_forall fun s ↦ by dsimp only; nlinarith [sq_nonneg (g s - c s)])
      _ = (1 / 2) * (∫ s in Ioo 0 T, g s ^ 2) + (1 / 2) * ∫ s in Ioo 0 T, c s ^ 2 := by
          rw [integral_add hg2_i hc2_i, integral_const_mul, integral_const_mul]
  have hc_l2_le : ∫ s in Ioo 0 T, c s ^ 2 ≤
      T * (2 * c₀ ^ 2 + 2 * T * (κ⁻¹) ^ 2 * ∫ s in Ioo 0 T, g s ^ 2) := by
    have h1 := setIntegral_mono_on hc_mem.integrable_sq
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      measurableSet_Ioo fun s hs ↦ hc_sup s (Ioo_subset_Icc_self hs)
    rwa [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hT.le, smul_eq_mul] at h1
  nlinarith [sq_nonneg (c T)]

private lemma exists_continuousOn_of_hilbertBasis_modes_local {ι V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (fV : HilbertBasis ι ℝ V) {T : ℝ} (hT : 0 ≤ T) (u₀ : V) {q : ι → ℝ → ℝ} {M : ι → ℝ}
    (hM_sum : Summable M) (hq_cont : ∀ i, ContinuousOn (q i) (Icc 0 T))
    (hq_bd : ∀ i, ∀ t ∈ Icc 0 T, q i t ^ 2 ≤ M i) (hq0 : ∀ i, q i 0 = fV.repr u₀ i) :
    ∃ u : ℝ → V,
      ContinuousOn u (Icc 0 T) ∧ u 0 = u₀ ∧ ∀ t ∈ Icc 0 T, ∀ i, fV.repr (u t) i = q i t := by
  classical
  have hmem : ∀ t ∈ Icc 0 T, Memℓp (fun i ↦ q i t) 2 := fun t ht ↦ by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) hM_sum
    · rw [ENNReal.toReal_ofNat, Real.rpow_two]; exact sq_nonneg _
    · rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]; exact hq_bd i t ht
  let u : ℝ → V := fun t ↦
    if ht : t ∈ Icc 0 T then fV.repr.symm ⟨fun i ↦ q i t, hmem t ht⟩ else u₀
  have hu_repr : ∀ t ∈ Icc 0 T, ∀ i, fV.repr (u t) i = q i t := fun t ht i ↦ by
    rw [show u t = fV.repr.symm ⟨fun j ↦ q j t, hmem t ht⟩ from dite_eq_left ht,
      LinearIsometryEquiv.apply_symm_apply]
  refine ⟨u, ?_,
    fV.repr.injective (lp.ext (funext fun i ↦ (hu_repr 0 ⟨le_rfl, hT⟩ i).trans (hq0 i))), hu_repr⟩
  rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp hM_sum.hasSum (ε ^ 2 / 8) (by positivity))
  have hfin_cont : ContinuousOn (fun t ↦ ∑ i ∈ S, (q i t - q i t₀) ^ 2) (Icc 0 T) :=
    continuousOn_finsetSum S fun i _ ↦ ((hq_cont i).sub continuousOn_const).pow 2
  obtain ⟨δ, hδ, hfin_lt⟩ := Metric.continuousOn_iff.mp hfin_cont t₀ ht₀ (ε ^ 2 / 2) (by positivity)
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  have hnorm_sq : ‖u t - u t₀‖ ^ 2 = ∑' i, (q i t - q i t₀) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    refine ((fV.hasSum_inner_mul_inner (u t - u t₀) (u t - u t₀)).congr_fun fun i ↦ ?_).tsum_eq.symm
    rw [real_inner_comm (fV i) _, ← fV.repr_apply_apply, map_sub, lp.coeFn_sub, Pi.sub_apply,
      hu_repr t ht i, hu_repr t₀ ht₀ i, sq]
  have hterm_le : ∀ i, (q i t - q i t₀) ^ 2 ≤ 4 * M i := fun i ↦ by
    nlinarith [hq_bd i t ht, hq_bd i t₀ ht₀, sq_nonneg (q i t + q i t₀)]
  have hsum_diff : Summable (fun i ↦ (q i t - q i t₀) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm_le (hM_sum.mul_left 4)
  let Sc : Set ι := (S : Set ι)ᶜ
  have hsplit := (hsum_diff.sum_add_tsum_compl (s := S)).symm
  have htail_M : ∑' i : Sc, M i < ε ^ 2 / 8 := by
    have h1 : ∑' i : Sc, M i = ∑' i, M i - ∑ i ∈ S, M i :=
      eq_sub_iff_add_eq'.mpr (hM_sum.sum_add_tsum_compl (s := S))
    have h2 := hS S le_rfl
    rw [Real.dist_eq, abs_of_nonpos] at h2
    · linarith
    · linarith [hM_sum.sum_le_tsum S (fun i _ ↦ (sq_nonneg (q i t₀)).trans (hq_bd i t₀ ht₀))]
  have htail_le : ∑' i : Sc, (q i t - q i t₀) ^ 2 ≤ 4 * ∑' i : Sc, M i := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun i ↦ hterm_le i) (hsum_diff.subtype (· ∈ Sc))
      ((hM_sum.mul_left 4).subtype (· ∈ Sc))
  have hfin_val : ∑ i ∈ S, (q i t - q i t₀) ^ 2 < ε ^ 2 / 2 := by
    have hf := hfin_lt t ht hdist
    simp only [sub_self, zero_pow two_ne_zero, Finset.sum_const_zero, Real.dist_eq, sub_zero] at hf
    exact (le_abs_self _).trans_lt hf
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (u t - u t₀), show ‖u t - u t₀‖ ^ 2 < ε ^ 2 by linarith]

private lemma hasSum_setIntegral_inner_sq_local {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {T : ℝ} {h : ℝ → H}
    (hh : MemLp h 2 (volume.restrict (Ioo 0 T))) :
    HasSum (fun i ↦ ∫ s in Ioo 0 T, ⟪h s, b i⟫_ℝ ^ 2) (∫ s in Ioo 0 T, ‖h s‖ ^ 2) := by
  let ν := volume.restrict (Ioo 0 T)
  have hh_sq : Integrable (fun s ↦ ‖h s‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
  have hpt : ∀ s, HasSum (fun i ↦ ⟪h s, b i⟫_ℝ ^ 2) (‖h s‖ ^ 2) := fun s ↦ by
    rw [← real_inner_self_eq_norm_sq]
    exact (b.hasSum_inner_mul_inner (h s) (h s)).congr_fun fun i ↦ by
      rw [real_inner_comm (b i) (h s), sq]
  have hmeas : ∀ i, AEStronglyMeasurable (fun s ↦ ⟪h s, b i⟫_ℝ ^ 2) ν := fun i ↦
    (hh.aestronglyMeasurable.inner aestronglyMeasurable_const).pow 2
  have hl := lintegral_tsum (μ := ν) fun i ↦ (hmeas i).aemeasurable.ennreal_ofReal
  have hl_lhs : ∫⁻ s, ∑' i, ENNReal.ofReal (⟪h s, b i⟫_ℝ ^ 2) ∂ν =
      ENNReal.ofReal (∫ s, ‖h s‖ ^ 2 ∂ν) :=
    (lintegral_congr fun s ↦ by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hpt s).summable,
        (hpt s).tsum_eq]).trans
      (ofReal_integral_eq_lintegral_ofReal hh_sq (.of_forall fun _ ↦ sq_nonneg _)).symm
  have hi_int : ∀ i, Integrable (fun s ↦ ⟪h s, b i⟫_ℝ ^ 2) ν := fun i ↦ by
    refine hh_sq.mono' (hmeas i) (.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := real_inner_le_norm (h s) (b i); have h2 := real_inner_le_norm (-(h s)) (b i)
    rw [b.orthonormal.1 i, mul_one] at h1 h2; rw [inner_neg_left, norm_neg] at h2
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, h1⟩) 2
  have hl_rhs : ∀ i, ∫⁻ s, ENNReal.ofReal (⟪h s, b i⟫_ℝ ^ 2) ∂ν =
      ENNReal.ofReal (∫ s, ⟪h s, b i⟫_ℝ ^ 2 ∂ν) := fun i ↦
    (ofReal_integral_eq_lintegral_ofReal (hi_int i) (.of_forall fun _ ↦ sq_nonneg _)).symm
  simp_rw [hl_rhs] at hl; rw [hl_lhs] at hl
  have hsummable : Summable (fun i ↦ ∫ s, ⟪h s, b i⟫_ℝ ^ 2 ∂ν) :=
    (ENNReal.summable_toReal (hl ▸ ENNReal.ofReal_ne_top)).congr fun _ ↦
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)
  have h1 := ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsummable
  rw [← hl] at h1
  rw [← (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)).mp h1]
  exact hsummable.hasSum

private lemma exists_memLp_of_hilbertBasis_sq_summable_local {ι V : Type*} [Countable ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (fV : HilbertBasis ι ℝ V) {T : ℝ} {q : ι → ℝ → ℝ}
    (hq_mem : ∀ i, MemLp (q i) 2 (volume.restrict (Ioo 0 T)))
    (hsum_int : Summable (fun i ↦ ∫ s in Ioo 0 T, q i s ^ 2)) :
    ∃ U : ℝ → V, MemLp U 2 (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ i, fV.repr (U s) i = q i s := by
  classical
  have : SeparableSpace V := separableSpace_of_hilbertBasis fV
  let ν := volume.restrict (Ioo 0 T)
  have hmeas_sq : ∀ i, AEMeasurable (fun s ↦ ENNReal.ofReal (q i s ^ 2)) ν := fun i ↦
    ((hq_mem i).aestronglyMeasurable.pow 2).aemeasurable.ennreal_ofReal
  have hl_tsum : ∫⁻ s, ∑' i, ENNReal.ofReal (q i s ^ 2) ∂ν =
      ENNReal.ofReal (∑' i, ∫ s, q i s ^ 2 ∂ν) := by
    rw [lintegral_tsum hmeas_sq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum_int]
    exact tsum_congr fun i ↦ (ofReal_integral_eq_lintegral_ofReal (hq_mem i).integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)).symm
  have hae_fin : ∀ᵐ s ∂ν, ∑' i, ENNReal.ofReal (q i s ^ 2) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum hmeas_sq) (hl_tsum.symm ▸ ENNReal.ofReal_ne_top)
  let S_good : Set ℝ := {s | ∑' i, ENNReal.ofReal (q i s ^ 2) < ⊤}
  have hgood_sum : ∀ s ∈ S_good, Memℓp (fun i ↦ q i s) 2 := fun s hs ↦ by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact (ENNReal.summable_toReal hs.ne).congr fun i ↦ by
      rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofNat, Real.norm_eq_abs,
        Real.rpow_two, sq_abs]
  let U : ℝ → V := fun s ↦
    if hs : s ∈ S_good then fV.repr.symm ⟨fun i ↦ q i s, hgood_sum s hs⟩ else 0
  have hU_coord : ∀ᵐ s ∂ν, ∀ i, fV.repr (U s) i = q i s := by
    filter_upwards [hae_fin] with s hs i
    rw [show U s = fV.repr.symm ⟨fun j ↦ q j s, hgood_sum s hs⟩ from dite_eq_left hs,
      LinearIsometryEquiv.apply_symm_apply]
  have hU_norm_sq : (fun s ↦ ‖U s‖ ^ 2) =ᵐ[ν] fun s ↦ ∑' i, q i s ^ 2 := by
    filter_upwards [hU_coord] with s hs; rw [← real_inner_self_eq_norm_sq]
    refine ((fV.hasSum_inner_mul_inner (U s) (U s)).congr_fun fun i ↦ ?_).tsum_eq.symm
    rw [real_inner_comm (fV i) (U s), ← fV.repr_apply_apply, hs i, sq]
  have hU_aemeas : AEStronglyMeasurable U ν := by
    rw [TauCeti.aestronglyMeasurable_iff_forall_inner (𝕜 := ℝ)]; intro v
    have hv_sum : ∀ᵐ s ∂ν, HasSum (fun i ↦ ⟪v, fV i⟫_ℝ * q i s) ⟪v, U s⟫_ℝ := by
      filter_upwards [hU_coord] with s hs
      exact (fV.hasSum_inner_mul_inner v (U s)).congr_fun fun i ↦ by
        rw [← fV.repr_apply_apply, hs i]
    exact aestronglyMeasurable_of_tendsto_ae _ (fun S ↦ Finset.aestronglyMeasurable_fun_sum S
      fun i _ ↦ (hq_mem i).aestronglyMeasurable.const_mul _) (hv_sum.mono fun _ hs ↦ hs)
  have hU_int_sq : Integrable (fun s ↦ ‖U s‖ ^ 2) ν := by
    refine ⟨hU_aemeas.norm.pow 2, (hasFiniteIntegral_congr hU_norm_sq).mpr ?_⟩
    refine (lintegral_congr_ae ?_).trans_lt (hl_tsum.trans_lt ENNReal.ofReal_lt_top)
    filter_upwards [hae_fin] with s hs
    rw [Real.eNorm_eq_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
        ((ENNReal.summable_toReal hs.ne).congr fun _ ↦ ENNReal.toReal_ofReal (sq_nonneg _))]
  exact ⟨U, (memLp_two_iff_integrable_sq_norm hU_aemeas).mpr hU_int_sq, hU_coord⟩

private lemma hasSum_setIntegral_inner_local {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {T : ℝ} {f g : ℝ → H}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    HasSum (fun i ↦ ∫ s in Ioo 0 T, ⟪f s, b i⟫_ℝ * ⟪g s, b i⟫_ℝ)
      (∫ s in Ioo 0 T, ⟪f s, g s⟫_ℝ) := by
  let ν := volume.restrict (Ioo 0 T)
  have hp_mem : MemLp (fun s ↦ f s + g s) 2 ν := hf.add hg
  have hm_mem : MemLp (fun s ↦ f s - g s) 2 ν := hf.sub hg
  have hpol := ((hasSum_setIntegral_inner_sq_local b hp_mem).sub
    (hasSum_setIntegral_inner_sq_local b hm_mem)).mul_left (1 / 4 : ℝ)
  have hrhs : (1 / 4 : ℝ) * ((∫ s in Ioo 0 T, ‖f s + g s‖ ^ 2) -
      ∫ s in Ioo 0 T, ‖f s - g s‖ ^ 2) = ∫ s in Ioo 0 T, ⟪f s, g s⟫_ℝ := by
    rw [← integral_sub ((memLp_two_iff_integrable_sq_norm hp_mem.aestronglyMeasurable).mp hp_mem)
      ((memLp_two_iff_integrable_sq_norm hm_mem.aestronglyMeasurable).mp hm_mem),
      ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun s ↦ by
      dsimp only; rw [norm_add_sq_real, norm_sub_sq_real]; ring)
  rw [hrhs] at hpol
  refine hpol.congr_fun fun i ↦ ?_
  have hip : Integrable (fun s ↦ ⟪f s + g s, b i⟫_ℝ ^ 2) ν :=
    (((innerSL ℝ (b i)).comp_memLp' hp_mem).integrable_sq).congr (.of_forall fun s ↦ by
      change ⟪b i, f s + g s⟫_ℝ ^ 2 = ⟪f s + g s, b i⟫_ℝ ^ 2; rw [real_inner_comm])
  have him : Integrable (fun s ↦ ⟪f s - g s, b i⟫_ℝ ^ 2) ν :=
    (((innerSL ℝ (b i)).comp_memLp' hm_mem).integrable_sq).congr (.of_forall fun s ↦ by
      change ⟪b i, f s - g s⟫_ℝ ^ 2 = ⟪f s - g s, b i⟫_ℝ ^ 2; rw [real_inner_comm])
  rw [← integral_sub hip him, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun s ↦ by
    dsimp only; rw [inner_add_left, inner_sub_left]; ring)

private lemma hasSum_gradient_inner_of_modes {E ι : Type*} [Countable ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (e : ι → TauCeti.W1p volume Ω 2) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (he_val : ∀ i, TauCeti.W1p.value (e i) = b i)
    (he_eig : ∀ i (v : TauCeti.W1p volume Ω 2),
      ⟪TauCeti.W1p.gradient (e i), TauCeti.W1p.gradient v⟫_ℝ =
        μ i * ⟪TauCeti.W1p.value (e i), TauCeti.W1p.value v⟫_ℝ)
    {T t : ℝ} (ht : t ∈ Icc 0 T) {c : ι → ℝ → ℝ}
    {wH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hwH1_coord : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), ∀ i,
      (hilbertBasisW1pOfNeumannEigenbasis Ω b e μ hμ he_val he_eig).repr (wH1 s) i =
        Real.sqrt (1 + μ i) * c i s)
    (hwH1_val : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), ∀ i,
      ⟪TauCeti.W1p.value (wH1 s), b i⟫_ℝ = c i s)
    {V : ℝ → TauCeti.W1p volume Ω 2} (hV : MemLp V 2 (volume.restrict (Ioo (0 : ℝ) t))) :
    HasSum (fun i ↦ μ i * ∫ s in Ioo 0 t, c i s * ⟪TauCeti.W1p.value (V s), b i⟫_ℝ)
      (∫ s in Ioo 0 t, ⟪TauCeti.W1p.gradient (wH1 s), TauCeti.W1p.gradient (V s)⟫_ℝ) := by
  let fV := hilbertBasisW1pOfNeumannEigenbasis Ω b e μ hμ he_val he_eig
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  have hwH1_t : MemLp (fun s ↦ wH1 s) 2 (volume.restrict (Ioo 0 t)) :=
    (Lp.memLp wH1).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hval_t : MemLp (fun s ↦ TauCeti.W1p.value (wH1 s)) 2 (volume.restrict (Ioo 0 t)) :=
    ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).comp_memLp' hwH1_t).ae_eq
      (.of_forall fun s ↦ TauCeti.W1p.valueL_apply (wH1 s))
  have hVv_t : MemLp (fun s ↦ TauCeti.W1p.value (V s)) 2 (volume.restrict (Ioo 0 t)) :=
    ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).comp_memLp' hV).ae_eq
      (.of_forall fun s ↦ TauCeti.W1p.valueL_apply (V s))
  have hdiff := (hasSum_setIntegral_inner_local fV hwH1_t hV).sub
    (hasSum_setIntegral_inner_local b hval_t hVv_t)
  have hrhs_eq : (∫ s in Ioo 0 t, ⟪wH1 s, V s⟫_ℝ) -
      (∫ s in Ioo 0 t, ⟪TauCeti.W1p.value (wH1 s), TauCeti.W1p.value (V s)⟫_ℝ) =
      ∫ s in Ioo 0 t, ⟪TauCeti.W1p.gradient (wH1 s), TauCeti.W1p.gradient (V s)⟫_ℝ := by
    rw [← integral_sub (hwH1_t.integrable_inner hV) (hval_t.integrable_inner hVv_t)]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only; rw [inner_w1p_eq_neumannForm_one, neumannForm_apply, one_mul]; ring
  rw [hrhs_eq] at hdiff
  refine hdiff.congr_fun fun i ↦ ?_
  have hi1 : Integrable (fun s ↦ ⟪wH1 s, fV i⟫_ℝ * ⟪V s, fV i⟫_ℝ) (volume.restrict (Ioo 0 t)) :=
    (((innerSL ℝ (fV i)).comp_memLp' hwH1_t).integrable_mul
      ((innerSL ℝ (fV i)).comp_memLp' hV)).congr (.of_forall fun s ↦ by
        change ⟪fV i, wH1 s⟫_ℝ * ⟪fV i, V s⟫_ℝ = ⟪wH1 s, fV i⟫_ℝ * ⟪V s, fV i⟫_ℝ
        rw [real_inner_comm (fV i), real_inner_comm (fV i)])
  have hi2 : Integrable (fun s ↦ ⟪TauCeti.W1p.value (wH1 s), b i⟫_ℝ *
        ⟪TauCeti.W1p.value (V s), b i⟫_ℝ) (volume.restrict (Ioo 0 t)) :=
    (((innerSL ℝ (b i)).comp_memLp' hval_t).integrable_mul
      ((innerSL ℝ (b i)).comp_memLp' hVv_t)).congr (.of_forall fun s ↦ by
        change ⟪b i, TauCeti.W1p.value (wH1 s)⟫_ℝ * ⟪b i, TauCeti.W1p.value (V s)⟫_ℝ =
          ⟪TauCeti.W1p.value (wH1 s), b i⟫_ℝ * ⟪TauCeti.W1p.value (V s), b i⟫_ℝ
        rw [real_inner_comm (b i), real_inner_comm (b i)])
  rw [← integral_sub hi1 hi2, ← integral_const_mul]
  refine (integral_congr_ae ?_).symm
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hwH1_coord,
    ae_restrict_of_ae_restrict_of_subset hsub hwH1_val] with s hs_q hs_v
  have hf1 : ⟪wH1 s, fV i⟫_ℝ = Real.sqrt (1 + μ i) * c i s := by
    rw [real_inner_comm, ← fV.repr_apply_apply, hs_q i]
  have hf2 : ⟪V s, fV i⟫_ℝ = Real.sqrt (1 + μ i) * ⟪TauCeti.W1p.value (V s), b i⟫_ℝ := by
    rw [real_inner_comm, ← fV.repr_apply_apply, hilbertBasisW1pOfNeumannEigenbasis_repr_apply]
  have hsq : Real.sqrt (1 + μ i) * Real.sqrt (1 + μ i) = 1 + μ i :=
    Real.mul_self_sqrt (by linarith [hμ i])
  change ⟪wH1 s, fV i⟫_ℝ * ⟪V s, fV i⟫_ℝ -
    ⟪TauCeti.W1p.value (wH1 s), b i⟫_ℝ * ⟪TauCeti.W1p.value (V s), b i⟫_ℝ =
      μ i * (c i s * ⟪TauCeti.W1p.value (V s), b i⟫_ℝ)
  rw [hf1, hf2, hs_v i]
  calc Real.sqrt (1 + μ i) * c i s * (Real.sqrt (1 + μ i) * ⟪TauCeti.W1p.value (V s), b i⟫_ℝ) -
        c i s * ⟪TauCeti.W1p.value (V s), b i⟫_ℝ
      = (Real.sqrt (1 + μ i) * Real.sqrt (1 + μ i)) * c i s * ⟪TauCeti.W1p.value (V s), b i⟫_ℝ -
        c i s * ⟪TauCeti.W1p.value (V s), b i⟫_ℝ := by ring
    _ = (1 + μ i) * c i s * ⟪TauCeti.W1p.value (V s), b i⟫_ℝ -
        c i s * ⟪TauCeti.W1p.value (V s), b i⟫_ℝ := by rw [hsq]
    _ = μ i * (c i s * ⟪TauCeti.W1p.value (V s), b i⟫_ℝ) := by ring

private lemma mode_spaceTime_ibp {T κ μ c₀ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    {p_mode p_deriv : ℝ → ℝ} (hp_cd : ContDiff ℝ 1 p_mode)
    (hp_deriv : ∀ t, HasDerivAt p_mode (p_deriv t) t)
    (hp_mem : MemLp p_mode 2 (volume.restrict (Ioo 0 T)))
    (hp'_mem : MemLp p_deriv 2 (volume.restrict (Ioo 0 T)))
    (hp_T : p_mode T = 0) :
    -κ * (∫ t in Ioo 0 T, modeTraj κ μ c₀ g t * p_deriv t) - κ * (c₀ * p_mode 0) +
      μ * (∫ t in Ioo 0 T, modeTraj κ μ c₀ g t * p_mode t) =
      ∫ t in Ioo 0 T, g t * p_mode t := by
  have := isFiniteMeasure_Ioo_local 0 T
  have hg_int : IntegrableOn g (Ioo 0 T) volume := hg.integrable one_le_two
  have hc_cont := continuousOn_modeTraj hT.le κ μ c₀ hg_int
  have hac_c := acOnInterval_modeTraj hT.le κ μ c₀ hg_int
  have hftc_prod :=
    (hac_c.fun_mul hp_cd.contDiffOn.absolutelyContinuousOnInterval).integral_deriv_eq_sub
  rw [modeTraj_zero, hp_T, mul_zero, zero_sub] at hftc_prod
  have hp_c : MemLp (modeTraj κ μ c₀ g) 2 (volume.restrict (Ioo 0 T)) :=
    hc_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hc'_mem : MemLp (modeDeriv κ μ c₀ g) 2 (volume.restrict (Ioo 0 T)) :=
    (hg.sub (hp_c.const_mul μ)).const_mul κ⁻¹
  have hi1 : IntervalIntegrable (fun t ↦ modeDeriv κ μ c₀ g t * p_mode t) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr (hc'_mem.integrable_mul hp_mem)
  have hi2 : IntervalIntegrable (fun t ↦ modeTraj κ μ c₀ g t * p_deriv t) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr (hp_c.integrable_mul hp'_mem)
  have hd_prod : ∫ t in (0 : ℝ)..T, deriv (fun s ↦ modeTraj κ μ c₀ g s * p_mode s) t =
      (∫ t in (0 : ℝ)..T, modeDeriv κ μ c₀ g t * p_mode t) +
      ∫ t in (0 : ℝ)..T, modeTraj κ μ c₀ g t * p_deriv t := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_hasDerivAt_modeTraj hT.le hκ μ c₀ hg_int] with t ht ht_mem
    exact ((ht (uIoc_subset_uIcc ht_mem)).mul (hp_deriv t)).deriv
  rw [hd_prod, intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hftc_prod
  have hi3 : IntegrableOn (fun t ↦ κ * (modeDeriv κ μ c₀ g t * p_mode t)) (Ioo 0 T) volume :=
    (hc'_mem.integrable_mul hp_mem).const_mul κ
  have hi4 : IntegrableOn (fun t ↦ μ * (modeTraj κ μ c₀ g t * p_mode t)) (Ioo 0 T) volume :=
    (hp_c.integrable_mul hp_mem).const_mul μ
  have hode_int : κ * (∫ t in Ioo 0 T, modeDeriv κ μ c₀ g t * p_mode t) +
      μ * (∫ t in Ioo 0 T, modeTraj κ μ c₀ g t * p_mode t) =
      ∫ t in Ioo 0 T, g t * p_mode t := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi3 hi4]
    exact integral_congr_ae (.of_forall fun t ↦ by
      calc κ * (modeDeriv κ μ c₀ g t * p_mode t) + μ * (modeTraj κ μ c₀ g t * p_mode t)
          = (κ * modeDeriv κ μ c₀ g t + μ * modeTraj κ μ c₀ g t) * p_mode t := by ring
        _ = g t * p_mode t := by rw [mode_ode_pointwise hκ μ c₀ g t])
  linarith [congrArg (κ * ·) hftc_prod]

private lemma contDiff_spatialInner {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hdt_cont : Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (fun s ↦ ψ (z.1, s)) z.2))
    (b : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p_mode p_deriv : ℝ → ℝ}
    (hp_eq : ∀ t, p_mode t = ∫ x in ↑Ω, ψ (x, t) * (b : _ → ℝ) x)
    (hp'_eq : ∀ t, p_deriv t = ∫ x in ↑Ω, deriv (fun s ↦ ψ (x, s)) t * (b : _ → ℝ) x) :
    ContDiff ℝ 1 p_mode ∧ ∀ t, HasDerivAt p_mode (p_deriv t) t := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  have hp_deriv : ∀ t₀, HasDerivAt p_mode (p_deriv t₀) t₀ := fun t₀ ↦ by
    obtain ⟨M, hM⟩ := (hΩ_bdd.isCompact_closure.prod
      (isCompact_Icc (a := t₀ - 1) (b := t₀ + 1))).exists_bound_of_continuousOn
        hdt_cont.continuousOn
    have hderiv_eq : ∀ x t, HasDerivAt (fun s ↦ ψ (x, s)) (deriv (fun s ↦ ψ (x, s)) t) t :=
      fun x t ↦ (((hψ.differentiable one_ne_zero) (x, t)).hasFDerivAt.comp_hasDerivAt t
        (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id' t))).differentiableAt.hasDerivAt
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))
      (F := fun t x ↦ ψ (x, t) * (b : _ → ℝ) x)
      (F' := fun t x ↦ deriv (fun s ↦ ψ (x, s)) t * (b : _ → ℝ) x)
      (s := Ioo (t₀ - 1) (t₀ + 1)) (bound := fun x ↦ max M 0 * |(b : _ → ℝ) x|)
      (Ioo_mem_nhds (by linarith) (by linarith))
      (.of_forall fun t ↦
        (hψ.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable b))
      (by
        obtain ⟨B, hB⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn
          (hψ.continuous.comp (continuous_id.prodMk (continuous_const (y := t₀)))).continuousOn
        refine (((Lp.memLp b).integrable one_le_two).norm.const_mul (max B 0)).mono'
          ((hψ.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable b))
          ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by
            rw [norm_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right
              ((hB x (subset_closure hx)).trans (le_max_left B 0)) (abs_nonneg _)))
      ((hdt_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable b))
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx t ht ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          ((hM (x, t) ⟨subset_closure hx, Ioo_subset_Icc_self ht⟩).trans (le_max_left M 0))
          (abs_nonneg _))
      (((Lp.memLp b).integrable one_le_two).norm.const_mul (max M 0))
      (.of_forall fun x t _ ↦ (hderiv_eq x t).mul_const ((b : _ → ℝ) x))
    exact (hmain.2.congr_deriv (hp'_eq t₀).symm).congr_of_eventuallyEq (.of_forall hp_eq)
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hp_deriv t).differentiableAt, ?_⟩, hp_deriv⟩
  rw [show deriv p_mode = p_deriv from funext fun t ↦ (hp_deriv t).deriv]
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  obtain ⟨M₀, hM₀⟩ := (hΩ_bdd.isCompact_closure.prod
    (isCompact_Icc (a := t₀ - 1) (b := t₀ + 1))).exists_bound_of_continuousOn
      hdt_cont.continuousOn
  exact (continuousAt_of_dominated (bound := fun x ↦ max M₀ 0 * |(b : _ → ℝ) x|)
    (.of_forall fun t ↦
      (hdt_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable b))
    (Filter.eventually_of_mem (Ioo_mem_nhds (a := t₀ - 1) (b := t₀ + 1) (by linarith) (by linarith))
      fun t ht ↦
      (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by
        change ‖deriv (fun s ↦ ψ (x, s)) t * (b : _ → ℝ) x‖ ≤ max M₀ 0 * |(b : _ → ℝ) x|
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          ((hM₀ (x, t) ⟨subset_closure hx, Ioo_subset_Icc_self ht⟩).trans (le_max_left M₀ 0))
          (abs_nonneg _))
    (((Lp.memLp b).integrable one_le_two).norm.const_mul (max M₀ 0))
    (.of_forall fun x ↦
      ((hdt_cont.comp (continuous_const.prodMk continuous_id)).continuousAt).mul
        continuousAt_const)).congr (.of_forall fun t ↦ (hp'_eq t).symm)

private lemma setIntegral_sub_norm_sq_lt_of_continuous {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] {Ω : Opens E}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set E)) {T : ℝ}
    {Φ : E × ℝ → F} (hΦ : Continuous Φ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc 0 T, dist t t₀ < δ →
      ∫ x in ↑Ω, ‖Φ (x, t) - Φ (x, t₀)‖ ^ 2 < ε ^ 2 := by
  let K : Set (E × ℝ) := closure (Ω : Set E) ×ˢ Icc (0 : ℝ) T
  have hK : IsCompact K := hΩ_bdd.isCompact_closure.prod isCompact_Icc
  set VΩ : ℝ := (volume (Ω : Set E)).toReal
  set η : ℝ := ε / (2 * Real.sqrt (VΩ + 1))
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hΦ.continuousOn) η (by positivity)
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  have hdiff_cont : Continuous (fun x : E ↦ ‖Φ (x, t) - Φ (x, t₀)‖ ^ 2) :=
    (((hΦ.comp (continuous_id.prodMk continuous_const)).sub
      (hΦ.comp (continuous_id.prodMk continuous_const))).norm).pow 2
  have hint : IntegrableOn (fun x ↦ ‖Φ (x, t) - Φ (x, t₀)‖ ^ 2) ↑Ω volume :=
    (hdiff_cont.continuousOn.integrableOn_compact hΩ_bdd.isCompact_closure).mono_set subset_closure
  have hc_int : IntegrableOn (fun _ : E ↦ η ^ 2) ↑Ω volume :=
    integrableOn_const (hs := hΩ_bdd.measure_lt_top.ne) (hC := ENNReal.coe_ne_top)
  have hle : ∫ x in ↑Ω, ‖Φ (x, t) - Φ (x, t₀)‖ ^ 2 ≤ ∫ _ : E in ↑Ω, η ^ 2 :=
    setIntegral_mono_on hint hc_int Ω.isOpen.measurableSet fun x hx ↦ by
      have hlt := huc (x, t) ⟨subset_closure hx, ht⟩ (x, t₀) ⟨subset_closure hx, ht₀⟩
        (by simpa [Prod.dist_eq] using hdist)
      rw [dist_eq_norm] at hlt
      exact pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
  rw [setIntegral_const, Measure.real, smul_eq_mul] at hle
  have hV_nn : 0 ≤ VΩ := ENNReal.toReal_nonneg
  have h1η : VΩ * η ^ 2 ≤ (1 / 4) * ε ^ 2 := by
    dsimp only [η]; rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 2 * (VΩ + 1))]
    nlinarith [sq_nonneg ε]
  nlinarith [sq_pos_of_pos hε]

private lemma exists_spaceTime_test_curves {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) {T : ℝ}
    {ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∃ (Ψ : ℝ → TauCeti.W1p volume Ω 2)
      (Ψ' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))),
      ContinuousOn Ψ (Icc 0 T) ∧ ContinuousOn Ψ' (Icc 0 T) ∧
      (∀ t, (TauCeti.W1p.value (Ψ t) : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ ψ (x, t)) ∧
      (∀ t, (TauCeti.W1p.gradient (Ψ t) : _ → _) =ᵐ[volume.restrict ↑Ω]
        fun x ↦ gradient (fun y ↦ ψ (y, t)) x) ∧
      (∀ t, (Ψ' t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ deriv (fun s ↦ ψ (x, s)) t) ∧
      Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (fun s ↦ ψ (z.1, s)) z.2) := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hdt_cont : Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      deriv (fun s ↦ ψ (z.1, s)) z.2) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (fun s ↦ ψ (z.1, s)) z.2) =
        fun z ↦ fderiv ℝ ψ z (0, (1 : ℝ)) := funext fun z ↦
      ((hψ.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt z.2
        (HasDerivAt.prodMk (hasDerivAt_const z.2 z.1) (hasDerivAt_id' z.2))).deriv
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ ℝ
      ((0 : EuclideanSpace ℝ (Fin N)), (1 : ℝ))).continuous).comp
      (hψ.continuous_fderiv one_ne_zero)
  have hgrad_cont : Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      gradient (fun y ↦ ψ (y, z.2)) z.1) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ gradient (fun y ↦ ψ (y, z.2)) z.1) =
        fun z ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm
          ((fderiv ℝ ψ z).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ)) :=
      funext fun z ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).injective <| by
        ext v
        have hin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ (y, z.2))
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ) z.1 :=
          (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
        have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ψ (y, z.2))
            ((fderiv ℝ ψ z).comp
              (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ)) z.1 :=
          (hψ.differentiable one_ne_zero z).hasFDerivAt.comp z.1 hin
        rw [toDual_gradient, LinearIsometryEquiv.apply_symm_apply, h1.fderiv]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
      (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin N))
          (EuclideanSpace ℝ (Fin N) × ℝ) ℝ).flip
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ)).continuous.comp
          (hψ.continuous_fderiv one_ne_zero))
  have hex_slice : ∀ t : ℝ, ∃ v : TauCeti.W1p volume Ω 2,
      ((TauCeti.W1p.value v : _ → ℝ) =ᵐ[μΩ] fun x ↦ ψ (x, t)) ∧
      ((TauCeti.W1p.gradient v : _ → _) =ᵐ[μΩ] fun x ↦ gradient (fun y ↦ ψ (y, t)) x) := fun t ↦
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω)
      (p := 2) isOpen_univ
      (hψ.comp (contDiff_id.prodMk (contDiff_const (c := t)))).contDiffOn
      hΩ_bdd.isCompact_closure subset_closure (subset_univ _)
  choose Ψ hΨ_val hΨ_grad using hex_slice
  have hΨ'_mem_t : ∀ t : ℝ, MemLp (fun x ↦ deriv (fun s ↦ ψ (x, s)) t) 2 μΩ := fun t ↦
    (hdt_cont.comp
      (continuous_id.prodMk continuous_const)).continuousOn.memLp_restrict_of_subset_isCompact
      hΩ_bdd.isCompact_closure Ω.isOpen.measurableSet subset_closure 2
  let Ψ' : ℝ → Lp ℝ 2 μΩ := fun t ↦ (hΨ'_mem_t t).toLp _
  have hΨ'_ae : ∀ t, (Ψ' t : _ → ℝ) =ᵐ[μΩ] fun x ↦ deriv (fun s ↦ ψ (x, s)) t := fun t ↦
    (hΨ'_mem_t t).coeFn_toLp
  refine ⟨Ψ, Ψ', ?_, ?_, hΨ_val, hΨ_grad, hΨ'_ae, hdt_cont⟩
  · rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
    obtain ⟨δ₁, hδ₁, h1⟩ :=
      setIntegral_sub_norm_sq_lt_of_continuous hΩ_bdd hψ.continuous ht₀ (half_pos hε)
    obtain ⟨δ₂, hδ₂, h2⟩ :=
      setIntegral_sub_norm_sq_lt_of_continuous hΩ_bdd hgrad_cont ht₀ (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist ↦ ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖Ψ t - Ψ t₀‖ ^ 2 =
        (∫ x in ↑Ω, ‖ψ (x, t) - ψ (x, t₀)‖ ^ 2) +
        (∫ x in ↑Ω, ‖gradient (fun y ↦ ψ (y, t)) x - gradient (fun y ↦ ψ (y, t₀)) x‖ ^ 2) := by
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
        show TauCeti.W1p.value (Ψ t - Ψ t₀) =
          TauCeti.W1p.value (Ψ t) - TauCeti.W1p.value (Ψ t₀) by
          rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
            TauCeti.W1p.valueL_apply],
        show TauCeti.W1p.gradient (Ψ t - Ψ t₀) =
          TauCeti.W1p.gradient (Ψ t) - TauCeti.W1p.gradient (Ψ t₀) by
          rw [← TauCeti.W1p.gradientL_apply, map_sub, TauCeti.W1p.gradientL_apply,
            TauCeti.W1p.gradientL_apply],
        ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
      congr 1
      · refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value (Ψ t)) (TauCeti.W1p.value (Ψ t₀)),
          hΨ_val t, hΨ_val t₀] with x hsub hvt hvt0
        exact congrArg (‖·‖ ^ 2) (hsub.trans (by rw [Pi.sub_apply, hvt, hvt0]))
      · refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (Ψ t)) (TauCeti.W1p.gradient (Ψ t₀)),
          hΨ_grad t, hΨ_grad t₀] with x hsub hgt hgt0
        exact congrArg (‖·‖ ^ 2) (hsub.trans (by rw [Pi.sub_apply, hgt, hgt0]))
    nlinarith [norm_nonneg (Ψ t - Ψ t₀), sq_pos_of_pos hε,
      h1 t ht (hdist.trans_le (min_le_left _ _)), h2 t ht (hdist.trans_le (min_le_right _ _))]
  · rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
    obtain ⟨δ, hδ, h1⟩ := setIntegral_sub_norm_sq_lt_of_continuous hΩ_bdd hdt_cont ht₀ hε
    refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖Ψ' t - Ψ' t₀‖ ^ 2 =
        ∫ x in ↑Ω, ‖deriv (fun s ↦ ψ (x, s)) t - deriv (fun s ↦ ψ (x, s)) t₀‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (Ψ' t) (Ψ' t₀), hΨ'_ae t, hΨ'_ae t₀] with x hsub h1' h2'
      exact congrArg (‖·‖ ^ 2) (hsub.trans (by rw [Pi.sub_apply, h1', h2']))
    nlinarith [norm_nonneg (Ψ' t - Ψ' t₀), h1 t ht hdist]

private lemma exists_l2_weak_w_of_eigenbasis {N : ℕ} {ι : Type} [Countable ι]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {H : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hH : MemLp H 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    let g : ι → ℝ → ℝ := fun i s ↦ ⟪H s, b i⟫_ℝ
    let c : ι → ℝ → ℝ := fun i t ↦ modeTraj κ (μ i) ⟪u₀, b i⟫_ℝ (g i) t
    let q : ι → ℝ → ℝ := fun i t ↦ Real.sqrt (1 + μ i) * c i t
    ∃ w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))),
      ContinuousOn w (Icc 0 T) ∧ w 0 = u₀ ∧
      (∀ t ∈ Icc 0 T, ∀ i, ⟪w t, b i⟫_ℝ = c i t) ∧
      (∀ t ∈ Icc 0 T, ∀ i, b.repr (w t) i = c i t) ∧
      (∀ i, MemLp (q i) 2 (volume.restrict (Ioo 0 T))) ∧
      Summable (fun i ↦ ∫ s in Ioo 0 T, q i s ^ 2) := by
  have := isFiniteMeasure_Ioo_local 0 T
  let g : ι → ℝ → ℝ := fun i s ↦ ⟪H s, b i⟫_ℝ
  let c : ι → ℝ → ℝ := fun i t ↦ modeTraj κ (μ i) ⟪u₀, b i⟫_ℝ (g i) t
  have hg_mem : ∀ i, MemLp (g i) 2 (volume.restrict (Ioo 0 T)) := fun i ↦
    ((innerSL ℝ (b i)).comp_memLp' hH).ae_eq (.of_forall fun s ↦ real_inner_comm (H s) (b i))
  have hc₀_sum : Summable (fun i ↦ ⟪u₀, b i⟫_ℝ ^ 2) :=
    ((b.hasSum_inner_mul_inner u₀ u₀).congr_fun fun i ↦ by
      rw [real_inner_comm (b i) u₀, sq]).summable
  have hg_sum := (hasSum_setIntegral_inner_sq_local b hH).summable
  have hmode := fun i ↦ mode_l2_energy_bound hT hκ (hμ i) ⟪u₀, b i⟫_ℝ (hg_mem i)
  have hM_L2_sum : Summable (fun i ↦ 2 * ⟪u₀, b i⟫_ℝ ^ 2 +
      2 * T * (κ⁻¹) ^ 2 * ∫ s in Ioo 0 T, g i s ^ 2) :=
    (hc₀_sum.mul_left 2).add (hg_sum.mul_left (2 * T * (κ⁻¹) ^ 2))
  have hc_cont : ∀ i, ContinuousOn (c i) (Icc 0 T) := fun i ↦
    continuousOn_modeTraj hT.le κ (μ i) ⟪u₀, b i⟫_ℝ ((hg_mem i).integrable one_le_two)
  obtain ⟨w, hw_cont, hw0, hw_repr⟩ := exists_continuousOn_of_hilbertBasis_modes_local b hT.le u₀
    hM_L2_sum hc_cont (fun i t ht ↦ (hmode i).2.1 t ht) (fun i ↦ by
      dsimp only [c]; rw [b.repr_apply_apply, real_inner_comm (b i) u₀, modeTraj_zero])
  have hw_coord : ∀ t ∈ Icc 0 T, ∀ i, ⟪w t, b i⟫_ℝ = c i t := fun t ht i ↦ by
    rw [real_inner_comm, ← b.repr_apply_apply, hw_repr t ht i]
  let q : ι → ℝ → ℝ := fun i t ↦ Real.sqrt (1 + μ i) * c i t
  have hq_mem : ∀ i, MemLp (q i) 2 (volume.restrict (Ioo 0 T)) := fun i ↦
    ((hc_cont i).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2).const_mul _
  have hq_sum : Summable (fun i ↦ ∫ s in Ioo 0 T, q i s ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
      ((hM_L2_sum.mul_left T).add ((hc₀_sum.mul_left (κ / 2 + T)).add
        (hg_sum.mul_left (T ^ 2 * (κ⁻¹) ^ 2 + 1 / 2))))
    have hq_sq : ∫ s in Ioo 0 T, q i s ^ 2 = (1 + μ i) * ∫ s in Ioo 0 T, c i s ^ 2 := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun s ↦ by
        dsimp only [q]; rw [mul_pow, Real.sq_sqrt (by linarith [hμ i])])
    have hc_l2 : ∫ s in Ioo 0 T, c i s ^ 2 ≤
        T * (2 * ⟪u₀, b i⟫_ℝ ^ 2 + 2 * T * (κ⁻¹) ^ 2 * ∫ s in Ioo 0 T, g i s ^ 2) := by
      have h1 := setIntegral_mono_on (((hc_cont i).memLp_restrict_of_subset_isCompact isCompact_Icc
        measurableSet_Ioo Ioo_subset_Icc_self 2).integrable_sq)
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        measurableSet_Ioo fun s hs ↦ (hmode i).2.1 s (Ioo_subset_Icc_self hs)
      rwa [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hT.le, smul_eq_mul] at h1
    rw [hq_sq, add_mul, one_mul]; exact add_le_add hc_l2 (hmode i).2.2
  exact Exists.intro w ⟨hw_cont, hw0, hw_coord, hw_repr, hq_mem, hq_sum⟩

private lemma exists_l2_weak_wH1_of_eigenbasis {N : ℕ} {ι : Type} [Countable ι]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
    (e : ι → TauCeti.W1p volume Ω 2) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (he_val : ∀ i, TauCeti.W1p.value (e i) = b i)
    (he_eig : ∀ i (v : TauCeti.W1p volume Ω 2),
      ⟪TauCeti.W1p.gradient (e i), TauCeti.W1p.gradient v⟫_ℝ =
        μ i * ⟪TauCeti.W1p.value (e i), TauCeti.W1p.value v⟫_ℝ)
    {T κ : ℝ} (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {H : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hw_coord : ∀ t ∈ Icc 0 T, ∀ i,
      ⟪w t, b i⟫_ℝ = modeTraj κ (μ i) ⟪u₀, b i⟫_ℝ (fun s ↦ ⟪H s, b i⟫_ℝ) t)
    (hw_repr : ∀ t ∈ Icc 0 T, ∀ i,
      b.repr (w t) i = modeTraj κ (μ i) ⟪u₀, b i⟫_ℝ (fun s ↦ ⟪H s, b i⟫_ℝ) t)
    (hq_mem : ∀ i, MemLp (fun t ↦ Real.sqrt (1 + μ i) *
      modeTraj κ (μ i) ⟪u₀, b i⟫_ℝ (fun s ↦ ⟪H s, b i⟫_ℝ) t) 2 (volume.restrict (Ioo 0 T)))
    (hq_sum : Summable (fun i ↦ ∫ s in Ioo 0 T, (Real.sqrt (1 + μ i) *
      modeTraj κ (μ i) ⟪u₀, b i⟫_ℝ (fun r ↦ ⟪H r, b i⟫_ℝ) s) ^ 2)) :
    ∃ wH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T)),
      (∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), ∀ i,
        (hilbertBasisW1pOfNeumannEigenbasis Ω b e μ hμ he_val he_eig).repr (wH1 s) i =
          Real.sqrt (1 + μ i) * modeTraj κ (μ i) ⟪u₀, b i⟫_ℝ (fun r ↦ ⟪H r, b i⟫_ℝ) s) ∧
      (∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), TauCeti.W1p.value (wH1 s) = w s) ∧
      (∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), ∀ i,
        ⟪TauCeti.W1p.value (wH1 s), b i⟫_ℝ =
          modeTraj κ (μ i) ⟪u₀, b i⟫_ℝ (fun r ↦ ⟪H r, b i⟫_ℝ) s) := by
  have := isFiniteMeasure_Ioo_local 0 T
  let fV := hilbertBasisW1pOfNeumannEigenbasis Ω b e μ hμ he_val he_eig
  let c : ι → ℝ → ℝ := fun i t ↦ modeTraj κ (μ i) ⟪u₀, b i⟫_ℝ (fun s ↦ ⟪H s, b i⟫_ℝ) t
  let q : ι → ℝ → ℝ := fun i t ↦ Real.sqrt (1 + μ i) * c i t
  have hexU := exists_memLp_of_hilbertBasis_sq_summable_local fV hq_mem hq_sum
  let U := hexU.choose
  have hU_mem : MemLp U 2 (volume.restrict (Ioo (0 : ℝ) T)) := hexU.choose_spec.1
  have hU_coord := hexU.choose_spec.2
  let wH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T)) := hU_mem.toLp U
  have hwH1_coord : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), ∀ i, fV.repr (wH1 s) i = q i s := by
    filter_upwards [hU_mem.coeFn_toLp, hU_coord] with s h1 h2 i; rw [h1, h2 i]
  have hwH1_val : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), TauCeti.W1p.value (wH1 s) = w s := by
    filter_upwards [hwH1_coord, ae_restrict_mem measurableSet_Ioo] with s hs hs_mem
    apply b.repr.injective; refine lp.ext (funext fun i ↦ ?_)
    have h1 := hs i; rw [hilbertBasisW1pOfNeumannEigenbasis_repr_apply] at h1
    have h2 : ⟪TauCeti.W1p.value (wH1 s), b i⟫_ℝ = c i s :=
      mul_left_cancel₀ (Real.sqrt_pos.mpr (by linarith [hμ i])).ne' h1
    rw [b.repr_apply_apply, hw_repr s (Ioo_subset_Icc_self hs_mem) i]
    exact (real_inner_comm (TauCeti.W1p.value (wH1 s)) (b i)).trans h2
  have hwH1_val_coord : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), ∀ i,
      ⟪TauCeti.W1p.value (wH1 s), b i⟫_ℝ = c i s := by
    filter_upwards [hwH1_val, ae_restrict_mem measurableSet_Ioo] with s hs hs_mem i
    rw [hs, hw_coord s (Ioo_subset_Icc_self hs_mem) i]
  exact Exists.intro wH1 ⟨hwH1_coord, hwH1_val, hwH1_val_coord⟩

private lemma l2_weak_of_eigenbasis_integrated {N : ℕ} {ι : Type} [Countable ι]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
    (e : ι → TauCeti.W1p volume Ω 2) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (he_val : ∀ i, TauCeti.W1p.value (e i) = b i)
    (he_eig : ∀ i (v : TauCeti.W1p volume Ω 2),
      ⟪TauCeti.W1p.gradient (e i), TauCeti.W1p.gradient v⟫_ℝ =
        μ i * ⟪TauCeti.W1p.value (e i), TauCeti.W1p.value v⟫_ℝ)
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {H : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hH : MemLp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {wH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hw_coord : ∀ t ∈ Icc 0 T, ∀ i,
      ⟪w t, b i⟫_ℝ = modeTraj κ (μ i) ⟪u₀, b i⟫_ℝ (fun s ↦ ⟪H s, b i⟫_ℝ) t)
    (hwH1_coord : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), ∀ i,
      (hilbertBasisW1pOfNeumannEigenbasis Ω b e μ hμ he_val he_eig).repr (wH1 s) i =
        Real.sqrt (1 + μ i) * modeTraj κ (μ i) ⟪u₀, b i⟫_ℝ (fun r ↦ ⟪H r, b i⟫_ℝ) s)
    (hwH1_val_coord : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), ∀ i,
      ⟪TauCeti.W1p.value (wH1 s), b i⟫_ℝ =
        modeTraj κ (μ i) ⟪u₀, b i⟫_ℝ (fun r ↦ ⟪H r, b i⟫_ℝ) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) (v : TauCeti.W1p volume Ω 2) :
    κ * ⟪w t - u₀, TauCeti.W1p.value v⟫_ℝ +
      (∫ s in (0 : ℝ)..t, ⟪TauCeti.W1p.gradient (wH1 s), TauCeti.W1p.gradient v⟫_ℝ) =
      ∫ s in (0 : ℝ)..t, ⟪H s, TauCeti.W1p.value v⟫_ℝ := by
  let g : ι → ℝ → ℝ := fun i s ↦ ⟪H s, b i⟫_ℝ
  let c : ι → ℝ → ℝ := fun i s ↦ modeTraj κ (μ i) ⟪u₀, b i⟫_ℝ (g i) s
  have hg_mem : ∀ i, MemLp (g i) 2 (volume.restrict (Ioo 0 T)) := fun i ↦
    ((innerSL ℝ (b i)).comp_memLp' hH).ae_eq (.of_forall fun s ↦ real_inner_comm (H s) (b i))
  have hs1 : HasSum (fun i ↦ κ * ((c i t - ⟪u₀, b i⟫_ℝ) * ⟪TauCeti.W1p.value v, b i⟫_ℝ))
      (κ * ⟪w t - u₀, TauCeti.W1p.value v⟫_ℝ) :=
    ((b.hasSum_inner_mul_inner (w t - u₀) (TauCeti.W1p.value v)).mul_left κ).congr_fun fun i ↦ by
      have h1 : ⟪w t - u₀, b i⟫_ℝ = c i t - ⟪u₀, b i⟫_ℝ := by
        rw [inner_sub_left, hw_coord t ht i]
      have h2 : ⟪b i, TauCeti.W1p.value v⟫_ℝ = ⟪TauCeti.W1p.value v, b i⟫_ℝ :=
        real_inner_comm (TauCeti.W1p.value v) (b i)
      exact congrArg (κ * ·) (congrArg₂ (· * ·) h1.symm h2.symm)
  have hs2 : HasSum (fun i ↦ μ i * ⟪TauCeti.W1p.value v, b i⟫_ℝ * ∫ s in (0 : ℝ)..t, c i s)
      (∫ s in (0 : ℝ)..t, ⟪TauCeti.W1p.gradient (wH1 s), TauCeti.W1p.gradient v⟫_ℝ) := by
    have hv_mem : MemLp (fun _ : ℝ ↦ v) 2 (volume.restrict (Ioo 0 t)) := by
      have := isFiniteMeasure_Ioo_local 0 t; exact memLp_const v
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    refine (hasSum_gradient_inner_of_modes b e μ hμ he_val he_eig ht hwH1_coord
      hwH1_val_coord hv_mem).congr_fun fun i ↦ ?_
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo, integral_mul_const]
    dsimp only [c, g]; ring
  have hs3 : HasSum (fun i ↦ (∫ s in (0 : ℝ)..t, g i s) * ⟪TauCeti.W1p.value v, b i⟫_ℝ)
      (∫ s in (0 : ℝ)..t, ⟪H s, TauCeti.W1p.value v⟫_ℝ) := by
    have hv_mem : MemLp (fun _ : ℝ ↦ TauCeti.W1p.value v) 2 (volume.restrict (Ioo 0 t)) := by
      have := isFiniteMeasure_Ioo_local 0 t; exact memLp_const _
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    refine (hasSum_setIntegral_inner_local b
      (hH.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
      hv_mem).congr_fun fun i ↦ ?_
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo, ← integral_mul_const]
  refine (hs1.add hs2).unique (hs3.congr_fun fun i ↦ ?_)
  have hode := (mode_l2_energy_bound hT hκ (hμ i) ⟪u₀, b i⟫_ℝ (hg_mem i)).1 t ht
  calc κ * ((c i t - ⟪u₀, b i⟫_ℝ) * ⟪TauCeti.W1p.value v, b i⟫_ℝ) +
        μ i * ⟪TauCeti.W1p.value v, b i⟫_ℝ * ∫ s in (0 : ℝ)..t, c i s
      = (κ * (c i t - ⟪u₀, b i⟫_ℝ) + μ i * ∫ s in (0 : ℝ)..t, c i s) *
          ⟪TauCeti.W1p.value v, b i⟫_ℝ := by ring
    _ = (∫ s in (0 : ℝ)..t, g i s) * ⟪TauCeti.W1p.value v, b i⟫_ℝ := by rw [hode]

private lemma l2_weak_of_eigenbasis_spaceTime_sum {N : ℕ} {ι : Type} [Countable ι]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
    (e : ι → TauCeti.W1p volume Ω 2) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (he_val : ∀ i, TauCeti.W1p.value (e i) = b i)
    (he_eig : ∀ i (v : TauCeti.W1p volume Ω 2),
      ⟪TauCeti.W1p.gradient (e i), TauCeti.W1p.gradient v⟫_ℝ =
        μ i * ⟪TauCeti.W1p.value (e i), TauCeti.W1p.value v⟫_ℝ)
    {T κ : ℝ} (hT : 0 < T)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {H : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hH : MemLp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {wH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hw_mem : MemLp w 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hw_coord : ∀ t ∈ Icc 0 T, ∀ i,
      ⟪w t, b i⟫_ℝ = modeTraj κ (μ i) ⟪u₀, b i⟫_ℝ (fun s ↦ ⟪H s, b i⟫_ℝ) t)
    (hwH1_coord : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), ∀ i,
      (hilbertBasisW1pOfNeumannEigenbasis Ω b e μ hμ he_val he_eig).repr (wH1 s) i =
        Real.sqrt (1 + μ i) * modeTraj κ (μ i) ⟪u₀, b i⟫_ℝ (fun r ↦ ⟪H r, b i⟫_ℝ) s)
    (hwH1_val_coord : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), ∀ i,
      ⟪TauCeti.W1p.value (wH1 s), b i⟫_ℝ =
        modeTraj κ (μ i) ⟪u₀, b i⟫_ℝ (fun r ↦ ⟪H r, b i⟫_ℝ) s)
    {Ψ : ℝ → TauCeti.W1p volume Ω 2}
    {Ψ' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hΨ_mem : MemLp Ψ 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hΨval_mem : MemLp (fun s ↦ TauCeti.W1p.value (Ψ s)) 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hΨ'_mem : MemLp Ψ' 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hmode_ibp : ∀ i,
      -κ * (∫ t in Ioo 0 T,
          modeTraj κ (μ i) ⟪u₀, b i⟫_ℝ (fun s ↦ ⟪H s, b i⟫_ℝ) t * ⟪Ψ' t, b i⟫_ℝ) -
        κ * (⟪u₀, b i⟫_ℝ * ⟪TauCeti.W1p.value (Ψ 0), b i⟫_ℝ) +
        μ i * (∫ t in Ioo 0 T,
          modeTraj κ (μ i) ⟪u₀, b i⟫_ℝ (fun s ↦ ⟪H s, b i⟫_ℝ) t *
            ⟪TauCeti.W1p.value (Ψ t), b i⟫_ℝ) =
        ∫ t in Ioo 0 T, ⟪H t, b i⟫_ℝ * ⟪TauCeti.W1p.value (Ψ t), b i⟫_ℝ) :
    -κ * (∫ t in Ioo 0 T, ⟪w t, Ψ' t⟫_ℝ) -
      κ * ⟪u₀, TauCeti.W1p.value (Ψ 0)⟫_ℝ +
      (∫ t in Ioo 0 T, ⟪TauCeti.W1p.gradient (wH1 t), TauCeti.W1p.gradient (Ψ t)⟫_ℝ) =
      ∫ t in Ioo 0 T, ⟪H t, TauCeti.W1p.value (Ψ t)⟫_ℝ := by
  have hs1 : HasSum (fun i ↦ -κ * ∫ t in Ioo 0 T,
        modeTraj κ (μ i) ⟪u₀, b i⟫_ℝ (fun s ↦ ⟪H s, b i⟫_ℝ) t * ⟪Ψ' t, b i⟫_ℝ)
      (-κ * ∫ t in Ioo 0 T, ⟪w t, Ψ' t⟫_ℝ) :=
    ((hasSum_setIntegral_inner_local b hw_mem hΨ'_mem).mul_left (-κ)).congr_fun fun i ↦
      congrArg (-κ * ·) (integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
        dsimp only; rw [hw_coord t (Ioo_subset_Icc_self ht) i]))
  have hs2 : HasSum (fun i ↦ κ * (⟪u₀, b i⟫_ℝ * ⟪TauCeti.W1p.value (Ψ 0), b i⟫_ℝ))
      (κ * ⟪u₀, TauCeti.W1p.value (Ψ 0)⟫_ℝ) :=
    ((b.hasSum_inner_mul_inner u₀ (TauCeti.W1p.value (Ψ 0))).mul_left κ).congr_fun fun i ↦ by
      rw [real_inner_comm (b i) u₀, real_inner_comm (b i) (TauCeti.W1p.value (Ψ 0))]
  have hs3 : HasSum (fun i ↦ μ i * ∫ t in Ioo 0 T,
        modeTraj κ (μ i) ⟪u₀, b i⟫_ℝ (fun s ↦ ⟪H s, b i⟫_ℝ) t *
          ⟪TauCeti.W1p.value (Ψ t), b i⟫_ℝ)
      (∫ t in Ioo 0 T, ⟪TauCeti.W1p.gradient (wH1 t), TauCeti.W1p.gradient (Ψ t)⟫_ℝ) :=
    hasSum_gradient_inner_of_modes b e μ hμ he_val he_eig ⟨hT.le, le_rfl⟩ hwH1_coord
      hwH1_val_coord hΨ_mem
  have hs4 : HasSum (fun i ↦ ∫ t in Ioo 0 T, ⟪H t, b i⟫_ℝ * ⟪TauCeti.W1p.value (Ψ t), b i⟫_ℝ)
      (∫ t in Ioo 0 T, ⟪H t, TauCeti.W1p.value (Ψ t)⟫_ℝ) :=
    hasSum_setIntegral_inner_local b hH hΨval_mem
  exact ((hs1.sub hs2).add hs3).unique (hs4.congr_fun hmode_ibp)

private lemma l2_weak_of_eigenbasis_spaceTime_eval {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {T κ : ℝ} (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {H : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {wH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    {Ψ : ℝ → TauCeti.W1p volume Ω 2}
    {Ψ' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hΨ_val : ∀ t, (TauCeti.W1p.value (Ψ t) : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ ψ (x, t))
    (hΨ_grad : ∀ t, (TauCeti.W1p.gradient (Ψ t) : _ → _) =ᵐ[volume.restrict ↑Ω]
      fun x ↦ gradient (fun y ↦ ψ (y, t)) x)
    (hΨ'_ae : ∀ t, (Ψ' t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ deriv (fun s ↦ ψ (x, s)) t)
    (hsum_eq : -κ * (∫ t in Ioo 0 T, ⟪w t, Ψ' t⟫_ℝ) -
        κ * ⟪u₀, TauCeti.W1p.value (Ψ 0)⟫_ℝ +
        (∫ t in Ioo 0 T, ⟪TauCeti.W1p.gradient (wH1 t), TauCeti.W1p.gradient (Ψ t)⟫_ℝ) =
        ∫ t in Ioo 0 T, ⟪H t, TauCeti.W1p.value (Ψ t)⟫_ℝ) :
    -κ * (∫ t in Ioo 0 T, ∫ x in ↑Ω, (w t : _ → ℝ) x * deriv (fun s ↦ ψ (x, s)) t) -
      κ * (∫ x in ↑Ω, (u₀ : _ → ℝ) x * ψ (x, 0)) +
      (∫ t in Ioo 0 T, ∫ x in ↑Ω,
        inner ℝ (TauCeti.W1p.gradient (wH1 t) x) (gradient (fun y ↦ ψ (y, t)) x)) =
      ∫ t in Ioo 0 T, ∫ x in ↑Ω, (H t : _ → ℝ) x * ψ (x, t) := by
  have he1 : (∫ t in Ioo 0 T, ⟪w t, Ψ' t⟫_ℝ) =
      ∫ t in Ioo 0 T, ∫ x in ↑Ω, (w t : _ → ℝ) x * deriv (fun s ↦ ψ (x, s)) t :=
    integral_congr_ae (.of_forall fun t ↦ l2_inner_ae_eq_integral_mul (w t) (Ψ' t) (hΨ'_ae t))
  have he2 : ⟪u₀, TauCeti.W1p.value (Ψ 0)⟫_ℝ = ∫ x in ↑Ω, (u₀ : _ → ℝ) x * ψ (x, 0) :=
    l2_inner_ae_eq_integral_mul u₀ _ (hΨ_val 0)
  have he3 : (∫ t in Ioo 0 T, ⟪TauCeti.W1p.gradient (wH1 t), TauCeti.W1p.gradient (Ψ t)⟫_ℝ) =
      ∫ t in Ioo 0 T, ∫ x in ↑Ω,
        inner ℝ (TauCeti.W1p.gradient (wH1 t) x) (gradient (fun y ↦ ψ (y, t)) x) :=
    integral_congr_ae (.of_forall fun t ↦ (L2.inner_def _ _).trans
      (integral_congr_ae ((hΨ_grad t).mono fun x hx ↦ by dsimp only; rw [hx])))
  have he4 : (∫ t in Ioo 0 T, ⟪H t, TauCeti.W1p.value (Ψ t)⟫_ℝ) =
      ∫ t in Ioo 0 T, ∫ x in ↑Ω, (H t : _ → ℝ) x * ψ (x, t) :=
    integral_congr_ae (.of_forall fun t ↦ l2_inner_ae_eq_integral_mul (H t) _ (hΨ_val t))
  exact (congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg (-κ * ·) he1)
    (congrArg (κ * ·) he2)) he3).symm.trans (hsum_eq.trans he4)

private lemma l2_weak_of_eigenbasis_spaceTime {N : ℕ} {ι : Type} [Countable ι]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
    (e : ι → TauCeti.W1p volume Ω 2) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (he_val : ∀ i, TauCeti.W1p.value (e i) = b i)
    (he_eig : ∀ i (v : TauCeti.W1p volume Ω 2),
      ⟪TauCeti.W1p.gradient (e i), TauCeti.W1p.gradient v⟫_ℝ =
        μ i * ⟪TauCeti.W1p.value (e i), TauCeti.W1p.value v⟫_ℝ)
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {H : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hH : MemLp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {wH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hw_cont : ContinuousOn w (Icc 0 T))
    (hw_coord : ∀ t ∈ Icc 0 T, ∀ i,
      ⟪w t, b i⟫_ℝ = modeTraj κ (μ i) ⟪u₀, b i⟫_ℝ (fun s ↦ ⟪H s, b i⟫_ℝ) t)
    (hwH1_coord : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), ∀ i,
      (hilbertBasisW1pOfNeumannEigenbasis Ω b e μ hμ he_val he_eig).repr (wH1 s) i =
        Real.sqrt (1 + μ i) * modeTraj κ (μ i) ⟪u₀, b i⟫_ℝ (fun r ↦ ⟪H r, b i⟫_ℝ) s)
    (hwH1_val_coord : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T), ∀ i,
      ⟪TauCeti.W1p.value (wH1 s), b i⟫_ℝ =
        modeTraj κ (μ i) ⟪u₀, b i⟫_ℝ (fun r ↦ ⟪H r, b i⟫_ℝ) s)
    {ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψT : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), ψ (x, T) = 0) :
    -κ * (∫ t in Ioo 0 T, ∫ x in ↑Ω, (w t : _ → ℝ) x * deriv (fun s ↦ ψ (x, s)) t) -
      κ * (∫ x in ↑Ω, (u₀ : _ → ℝ) x * ψ (x, 0)) +
      (∫ t in Ioo 0 T, ∫ x in ↑Ω,
        inner ℝ (TauCeti.W1p.gradient (wH1 t) x) (gradient (fun y ↦ ψ (y, t)) x)) =
      ∫ t in Ioo 0 T, ∫ x in ↑Ω, (H t : _ → ℝ) x * ψ (x, t) := by
  have hg_mem : ∀ i, MemLp (fun s ↦ ⟪H s, b i⟫_ℝ) 2 (volume.restrict (Ioo 0 T)) := fun i ↦
    ((innerSL ℝ (b i)).comp_memLp' hH).ae_eq (.of_forall fun s ↦ real_inner_comm (H s) (b i))
  have hcurves := exists_spaceTime_test_curves hΩ_bdd (T := T) hψ
  let Ψ := hcurves.choose
  let Ψ' := hcurves.choose_spec.choose
  have hcs := hcurves.choose_spec.choose_spec
  have hΨ_mem : MemLp Ψ 2 (volume.restrict (Ioo 0 T)) :=
    hcs.1.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hΨval_mem : MemLp (fun s ↦ TauCeti.W1p.value (Ψ s)) 2 (volume.restrict (Ioo 0 T)) :=
    ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).comp_memLp' hΨ_mem).ae_eq
      (.of_forall fun s ↦ TauCeti.W1p.valueL_apply (Ψ s))
  have hΨ'_mem : MemLp Ψ' 2 (volume.restrict (Ioo 0 T)) :=
    hcs.2.1.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hw_mem : MemLp w 2 (volume.restrict (Ioo 0 T)) :=
    hw_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  let p_mode : ι → ℝ → ℝ := fun i t ↦ ⟪TauCeti.W1p.value (Ψ t), b i⟫_ℝ
  have hp_eq : ∀ i t, p_mode i t = ∫ x in ↑Ω, ψ (x, t) * (b i : _ → ℝ) x := fun i t ↦ by
    dsimp only [p_mode]; rw [real_inner_comm]
    exact (l2_inner_ae_eq_integral_mul (b i) _ (hcs.2.2.1 t)).trans
      (integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _))
  have hp'_eq : ∀ i t, ⟪Ψ' t, b i⟫_ℝ =
      ∫ x in ↑Ω, deriv (fun s ↦ ψ (x, s)) t * (b i : _ → ℝ) x := fun i t ↦ by
    rw [real_inner_comm]
    exact (l2_inner_ae_eq_integral_mul (b i) _ (hcs.2.2.2.2.1 t)).trans
      (integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _))
  have hp_T : ∀ i, p_mode i T = 0 := fun i ↦
    (hp_eq i T).trans (integral_eq_zero_of_ae
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by
        change ψ (x, T) * (b i : _ → ℝ) x = 0; rw [hψT x hx, zero_mul]))
  have hmode_ibp : ∀ i,
      -κ * (∫ t in Ioo 0 T,
          modeTraj κ (μ i) ⟪u₀, b i⟫_ℝ (fun s ↦ ⟪H s, b i⟫_ℝ) t * ⟪Ψ' t, b i⟫_ℝ) -
        κ * (⟪u₀, b i⟫_ℝ * p_mode i 0) +
        μ i * (∫ t in Ioo 0 T,
          modeTraj κ (μ i) ⟪u₀, b i⟫_ℝ (fun s ↦ ⟪H s, b i⟫_ℝ) t * p_mode i t) =
        ∫ t in Ioo 0 T, ⟪H t, b i⟫_ℝ * p_mode i t := fun i ↦ by
    obtain ⟨hp_cd, hp_der⟩ :=
      contDiff_spatialInner hΩ_bdd hψ hcs.2.2.2.2.2 (b i) (hp_eq i) (hp'_eq i)
    exact mode_spaceTime_ibp hT hκ (hg_mem i) hp_cd hp_der
      (((innerSL ℝ (b i)).comp_memLp' hΨval_mem).ae_eq (.of_forall fun _ ↦ real_inner_comm _ _))
      (((innerSL ℝ (b i)).comp_memLp' hΨ'_mem).ae_eq (.of_forall fun _ ↦ real_inner_comm _ _))
      (hp_T i)
  have hsum_eq := l2_weak_of_eigenbasis_spaceTime_sum b e μ hμ he_val he_eig hT u₀ hH
    hw_mem hw_coord hwH1_coord hwH1_val_coord hΨ_mem hΨval_mem hΨ'_mem hmode_ibp
  exact l2_weak_of_eigenbasis_spaceTime_eval u₀ hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2.1 hsum_eq

/-- **`L²(Ω)`-initial-datum weak homogeneous Neumann parabolic solver**:
on any smooth bounded domain `Ω ⊂ ℝ^N` (`N ≥ 1`),
for `T > 0`, `κ > 0`, `u₀ ∈ L²(Ω)`, and `H ∈ L²(0, T; L²(Ω))`, there exist
`w ∈ C⁰([0, T]; L²(Ω))` and `wH1 ∈ L²(0, T; W^{1,2}(Ω))` with `w(0) = u₀`,
`W1p.value (wH1 t) = w t` for a.e. `t ∈ (0, T)`, the integrated weak Neumann identity for all
`t ∈ [0, T]` and `v ∈ W^{1,2}(Ω)`, and the space-time variational identity against all
`ψ ∈ C¹(ℝ^N × ℝ)` vanishing at `t = T`. -/
theorem exists_l2_weakNeumannParabolic {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {H : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hH : MemLp H 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    ∃ (w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
      (wH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))),
      ContinuousOn w (Icc 0 T) ∧ w 0 = u₀ ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), TauCeti.W1p.value (wH1 t) = w t) ∧
      (∀ t ∈ Icc 0 T, ∀ v : TauCeti.W1p volume Ω 2,
        κ * ⟪w t - u₀, TauCeti.W1p.value v⟫_ℝ +
          (∫ s in (0 : ℝ)..t, ⟪TauCeti.W1p.gradient (wH1 s), TauCeti.W1p.gradient v⟫_ℝ) =
          ∫ s in (0 : ℝ)..t, ⟪H s, TauCeti.W1p.value v⟫_ℝ) ∧
      ∀ (ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ), ContDiff ℝ 1 ψ →
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), ψ (x, T) = 0) →
        -κ * (∫ t in Ioo 0 T, ∫ x in ↑Ω, (w t : _ → ℝ) x * deriv (fun s ↦ ψ (x, s)) t) -
          κ * (∫ x in ↑Ω, (u₀ : _ → ℝ) x * ψ (x, 0)) +
          (∫ t in Ioo 0 T, ∫ x in ↑Ω,
            inner ℝ (TauCeti.W1p.gradient (wH1 t) x) (gradient (fun y ↦ ψ (y, t)) x)) =
          ∫ t in Ioo 0 T, ∫ x in ↑Ω, (H t : _ → ℝ) x * ψ (x, t) := by
  have hex := exists_neumannEigenbasis_of_isSmoothBoundedDomain hN hΩ
  have hcount : Countable hex.choose := hex.choose_spec.choose
  let rest1 := hex.choose_spec.choose_spec
  let b := rest1.choose
  let e := rest1.choose_spec.choose
  let μ := rest1.choose_spec.choose_spec.choose
  have hspec := rest1.choose_spec.choose_spec.choose_spec
  have hw_ex := exists_l2_weak_w_of_eigenbasis b μ hspec.1 hT hκ u₀ hH
  have hwH1_ex := exists_l2_weak_wH1_of_eigenbasis b e μ hspec.1 hspec.2.1 hspec.2.2.1 u₀
    hw_ex.choose_spec.2.2.1 hw_ex.choose_spec.2.2.2.1 hw_ex.choose_spec.2.2.2.2.1
    hw_ex.choose_spec.2.2.2.2.2
  refine Exists.intro hw_ex.choose (Exists.intro hwH1_ex.choose
    ⟨hw_ex.choose_spec.1, hw_ex.choose_spec.2.1, hwH1_ex.choose_spec.2.1, fun t ht v ↦ ?_,
      fun ψ hψ hψT ↦ ?_⟩)
  · exact l2_weak_of_eigenbasis_integrated b e μ hspec.1 hspec.2.1 hspec.2.2.1 hT hκ u₀ hH
      hw_ex.choose_spec.2.2.1 hwH1_ex.choose_spec.1 hwH1_ex.choose_spec.2.2 ht v
  · exact l2_weak_of_eigenbasis_spaceTime hΩ.isBounded b e μ hspec.1 hspec.2.1 hspec.2.2.1 hT hκ u₀
      hH hw_ex.choose_spec.1 hw_ex.choose_spec.2.2.1 hwH1_ex.choose_spec.1 hwH1_ex.choose_spec.2.2
      hψ hψT

private lemma clm_intervalIntegral_valueL {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {T : ℝ} (wH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    TauCeti.W1p.value (∫ s in (0 : ℝ)..t, wH1 s) =
      ∫ s in (0 : ℝ)..t, TauCeti.W1p.value (wH1 s) := by
  have := isFiniteMeasure_Ioo_local 0 T
  have hint_t : IntervalIntegrable (fun s ↦ wH1 s) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      (((Lp.memLp wH1).integrable one_le_two).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
  have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm
    (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) hint_t
  exact (TauCeti.W1p.valueL_apply _).symm.trans (hcomm.symm.trans
    (intervalIntegral.integral_congr_ae (.of_forall fun s _ ↦ TauCeti.W1p.valueL_apply (wH1 s))))

private lemma primitive_value_eq_of_ae {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {T : ℝ} (u₀ : TauCeti.W1p volume Ω 2)
    {w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {wH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hwH1_val : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), TauCeti.W1p.value (wH1 t) = w t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    TauCeti.W1p.value (u₀ + ∫ s in (0 : ℝ)..t, wH1 s) =
      TauCeti.W1p.value u₀ + ∫ s in (0 : ℝ)..t, w s := by
  have hval_add : TauCeti.W1p.value (u₀ + ∫ s in (0 : ℝ)..t, wH1 s) =
      TauCeti.W1p.value u₀ + TauCeti.W1p.value (∫ s in (0 : ℝ)..t, wH1 s) :=
    ((TauCeti.W1p.valueL_apply _).symm.trans
      ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).map_add u₀
        (∫ s in (0 : ℝ)..t, wH1 s))).trans
      (congrArg₂ (· + ·) (TauCeti.W1p.valueL_apply _) (TauCeti.W1p.valueL_apply _))
  have hint_eq : (∫ s in (0 : ℝ)..t, TauCeti.W1p.value (wH1 s)) = ∫ s in (0 : ℝ)..t, w s := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hwH1_val)
  exact hval_add.trans (congrArg (TauCeti.W1p.value u₀ + ·)
    ((clm_intervalIntegral_valueL wH1 ht).trans hint_eq))

private lemma clm_intervalIntegral_gradientL_inner {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {T : ℝ} (wH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {t : ℝ} (ht : t ∈ Icc 0 T) (v : TauCeti.W1p volume Ω 2) :
    ⟪TauCeti.W1p.gradient (∫ s in (0 : ℝ)..t, wH1 s), TauCeti.W1p.gradient v⟫_ℝ =
      ∫ s in (0 : ℝ)..t, ⟪TauCeti.W1p.gradient (wH1 s), TauCeti.W1p.gradient v⟫_ℝ := by
  have := isFiniteMeasure_Ioo_local 0 T
  have hint_wH1 : IntervalIntegrable (fun s ↦ wH1 s) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      (((Lp.memLp wH1).integrable one_le_two).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
  let L : TauCeti.W1p volume Ω 2 →L[ℝ] ℝ :=
    (innerSL ℝ (TauCeti.W1p.gradient v)).comp
      (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
  have hcomm := L.intervalIntegral_comp_comm hint_wH1
  have h1 : ⟪TauCeti.W1p.gradient (∫ s in (0 : ℝ)..t, wH1 s), TauCeti.W1p.gradient v⟫_ℝ =
      L (∫ s in (0 : ℝ)..t, wH1 s) := by
    rw [real_inner_comm]
    exact congrArg (inner ℝ (TauCeti.W1p.gradient v)) (TauCeti.W1p.gradientL_apply _).symm
  refine h1.trans (hcomm.symm.trans (intervalIntegral.integral_congr_ae (.of_forall fun s _ ↦ ?_)))
  exact (congrArg (inner ℝ (TauCeti.W1p.gradient v)) (TauCeti.W1p.gradientL_apply _)).trans
    (real_inner_comm _ _)

private lemma clm_intervalIntegral_inner_L2 {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {T : ℝ} {H : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hH : MemLp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {t : ℝ} (ht : t ∈ Icc 0 T) (v : TauCeti.W1p volume Ω 2) :
    ⟪∫ s in (0 : ℝ)..t, H s, TauCeti.W1p.value v⟫_ℝ =
      ∫ s in (0 : ℝ)..t, ⟪H s, TauCeti.W1p.value v⟫_ℝ := by
  have := isFiniteMeasure_Ioo_local 0 T
  have hint_H : IntervalIntegrable H volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
      ((hH.integrable one_le_two).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
  have hcomm := (innerSL ℝ (TauCeti.W1p.value v)).intervalIntegral_comp_comm hint_H
  refine ((real_inner_comm _ _).trans (innerSL_apply_apply ℝ _ _).symm).trans (hcomm.symm.trans ?_)
  exact intervalIntegral.integral_congr_ae (.of_forall fun s _ ↦
    (innerSL_apply_apply ℝ _ _).trans (real_inner_comm _ _))

private lemma primitive_pde_scalar_step {a d g₁ i₁ i₂ w_diff : ℝ}
    (h1 : w_diff + i₁ = i₂) (h2 : w_diff = a - d - g₁) : a + (-d + i₁) = g₁ + i₂ := by linarith

private lemma primitive_pde_of_ae {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {T κ : ℝ} (hκ : 0 < κ) {u₀ : TauCeti.W1p volume Ω 2}
    {Δ₀ g₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hgreen : ∀ v : TauCeti.W1p volume Ω 2,
      ⟪TauCeti.W1p.gradient u₀, TauCeti.W1p.gradient v⟫_ℝ = -⟪Δ₀, TauCeti.W1p.value v⟫_ℝ)
    {H : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hH : MemLp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {g : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hg : ∀ t ∈ Icc 0 T, g t = g₀ + ∫ s in (0 : ℝ)..t, H s)
    {w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {wH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hw_int : ∀ t ∈ Icc 0 T, ∀ v : TauCeti.W1p volume Ω 2,
      κ * ⟪w t - κ⁻¹ • (Δ₀ + g₀), TauCeti.W1p.value v⟫_ℝ +
        (∫ s in (0 : ℝ)..t, ⟪TauCeti.W1p.gradient (wH1 s), TauCeti.W1p.gradient v⟫_ℝ) =
        ∫ s in (0 : ℝ)..t, ⟪H s, TauCeti.W1p.value v⟫_ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) (v : TauCeti.W1p volume Ω 2) :
    κ * ⟪w t, TauCeti.W1p.value v⟫_ℝ +
      ⟪TauCeti.W1p.gradient (u₀ + ∫ s in (0 : ℝ)..t, wH1 s), TauCeti.W1p.gradient v⟫_ℝ =
      ⟪g t, TauCeti.W1p.value v⟫_ℝ := by
  have hu₀_expand : κ * ⟪w t - κ⁻¹ • (Δ₀ + g₀), TauCeti.W1p.value v⟫_ℝ =
      κ * ⟪w t, TauCeti.W1p.value v⟫_ℝ - ⟪Δ₀, TauCeti.W1p.value v⟫_ℝ -
        ⟪g₀, TauCeti.W1p.value v⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left, inner_add_left]
    have hcancel : κ * (κ⁻¹ * (⟪Δ₀, TauCeti.W1p.value v⟫_ℝ + ⟪g₀, TauCeti.W1p.value v⟫_ℝ)) =
        ⟪Δ₀, TauCeti.W1p.value v⟫_ℝ + ⟪g₀, TauCeti.W1p.value v⟫_ℝ := by field_simp [hκ.ne']
    linarith
  have hLHS := congrArg (κ * ⟪w t, TauCeti.W1p.value v⟫_ℝ + ·)
    (((congrArg (inner ℝ · (TauCeti.W1p.gradient v))
      (TauCeti.W1p.gradient_add u₀ (∫ s in (0 : ℝ)..t, wH1 s))).trans
      (inner_add_left _ _ _)).trans (congrArg₂ (· + ·) (hgreen v)
      (clm_intervalIntegral_gradientL_inner wH1 ht v)))
  have hRHS := ((congrArg (inner ℝ · (TauCeti.W1p.value v)) (hg t ht)).trans
    (inner_add_left _ _ _)).trans
    (congrArg (⟪g₀, TauCeti.W1p.value v⟫_ℝ + ·) (clm_intervalIntegral_inner_L2 hH ht v))
  exact hLHS.trans ((primitive_pde_scalar_step (hw_int t ht v) hu₀_expand).trans hRHS.symm)

private lemma isLinearNeumannParabolicSolution_primitive {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    {u₀ : TauCeti.W1p volume Ω 2}
    {Δ₀ g₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hgreen : ∀ v : TauCeti.W1p volume Ω 2,
      ⟪TauCeti.W1p.gradient u₀, TauCeti.W1p.gradient v⟫_ℝ = -⟪Δ₀, TauCeti.W1p.value v⟫_ℝ)
    {H : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hH : MemLp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {g : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hg : ∀ t ∈ Icc 0 T, g t = g₀ + ∫ s in (0 : ℝ)..t, H s)
    {w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {wH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hw_cont : ContinuousOn w (Icc 0 T))
    (hwH1_val : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), TauCeti.W1p.value (wH1 t) = w t)
    (hw_int : ∀ t ∈ Icc 0 T, ∀ v : TauCeti.W1p volume Ω 2,
      κ * ⟪w t - κ⁻¹ • (Δ₀ + g₀), TauCeti.W1p.value v⟫_ℝ +
        (∫ s in (0 : ℝ)..t, ⟪TauCeti.W1p.gradient (wH1 s), TauCeti.W1p.gradient v⟫_ℝ) =
        ∫ s in (0 : ℝ)..t, ⟪H s, TauCeti.W1p.value v⟫_ℝ) :
    IsLinearNeumannParabolicSolution Ω T κ u₀ g (fun t ↦ u₀ + ∫ s in (0 : ℝ)..t, wH1 s) w := by
  have := isFiniteMeasure_Ioo_local 0 T
  refine isLinearNeumannParabolicSolution_iff.mpr ⟨continuousOn_const.add
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        ((Lp.memLp wH1).integrable one_le_two) ⟨le_rfl, hT.le⟩),
    by rw [intervalIntegral.integral_same, add_zero],
    hw_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2, fun t ht ↦ primitive_value_eq_of_ae u₀ hwH1_val ht,
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht_mem v ↦
      primitive_pde_of_ae hκ hgreen hH hg hw_int (Ioo_subset_Icc_self ht_mem) v⟩

/-- **Time-integrated identification theorem**:
if `ρ₀ ∈ W^{2,2}(Ω)` is homogeneous Neumann compatible, `u₀ = κ⁻¹ • (Δ_w ρ₀ + g₀)`,
`g(t) = g₀ + ∫₀ᵗ H(s) ds` on `[0, T]`, and `(w, wH1)` is an `L²`-initial-datum weak homogeneous
Neumann solution with initial datum `u₀` and forcing `H`, then for any
`IsLinearNeumannParabolicSolution Ω T κ (Wkp.firstOrder 1 ρ₀) g ρ ρ'`, we have
`ρ(t) = Wkp.firstOrder 1 ρ₀ + ∫₀ᵗ wH1(s) ds` on `[0, T]` and `ρ' =ᵐ[volume.restrict (Ioo 0 T)] w`.
-/
theorem ae_eq_of_isLinearNeumannParabolicSolution_of_l2_weak {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    {ρ₀ : TauCeti.Wkp volume Ω 2 2} (hcompat : IsNeumannCompatibleW2p Ω 2 ρ₀)
    {g₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {H : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hH : MemLp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {g : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hg : ∀ t ∈ Icc 0 T, g t = g₀ + ∫ s in (0 : ℝ)..t, H s)
    {ρ : ℝ → TauCeti.W1p volume Ω 2}
    {ρ' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hsol : IsLinearNeumannParabolicSolution Ω T κ (TauCeti.Wkp.firstOrder 1 ρ₀) g ρ ρ')
    {w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {wH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hw_cont : ContinuousOn w (Icc 0 T))
    (hwH1_val : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), TauCeti.W1p.value (wH1 t) = w t)
    (hw_int : ∀ t ∈ Icc 0 T, ∀ v : TauCeti.W1p volume Ω 2,
      κ * ⟪w t - κ⁻¹ • (wkpWeakLaplacian ρ₀ + g₀), TauCeti.W1p.value v⟫_ℝ +
        (∫ s in (0 : ℝ)..t, ⟪TauCeti.W1p.gradient (wH1 s), TauCeti.W1p.gradient v⟫_ℝ) =
        ∫ s in (0 : ℝ)..t, ⟪H s, TauCeti.W1p.value v⟫_ℝ) :
    (∀ t ∈ Icc 0 T, ρ t = TauCeti.Wkp.firstOrder 1 ρ₀ + ∫ s in (0 : ℝ)..t, wH1 s) ∧
      ρ' =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] w := by
  have huniq := eqOn_and_ae_eq_of_isLinearNeumannParabolicSolution hT.le hκ hsol
    (isLinearNeumannParabolicSolution_primitive hT hκ
      (neumannCompatibleW2p_inner_gradient_eq hN hΩ hcompat) hH hg hw_cont hwH1_val hw_int)
  exact ⟨fun t ht ↦ huniq.1 ht, huniq.2⟩

end L2WeakSolver
end TauCeti.PDE
