module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HodgeIntertwining
public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannKernelOp
public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannGradOp

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Classical Neumann Heat Initial Traces (`C(closure Ω)` and `C¹(closure Ω)`)

This module establishes the classical `C(closure Ω)` and Neumann-compatible `C¹(closure Ω)`
initial-trace compatibility theorems (Winkler–Cao Clauses 8 and 9) for the homogeneous Neumann
heat semigroup on smooth bounded connected Euclidean domains `Ω ⊆ ℝⁿ` (`n ≥ 2`):

* `exists_classical_neumannHeat_of_continuousOn`: for every `u₀ ∈ C(closure Ω)`, the semigroup
  produces a classical solution `u ∈ C(closure Ω × [0, ∞)) ∩ C^∞(closure Ω × (0, ∞))` of the
  homogeneous Neumann heat IBVP agreeing a.e. with `neumannHeatOp` and `neumannGradHeatOp`.
* `exists_classical_neumannHeat_gradContinuousOn`: for every Neumann-compatible
  `u₀ ∈ C¹(closure Ω)`, the Hestenes-extended semigroup solution additionally has jointly
  continuous spatial gradient `(x, t) ↦ ∇_x u(x, t)` on `closure Ω × [0, ∞)`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace Topology Real
open PaperLib.PDE PaperLib.Analysis.NonlinearParabolicRegularity
open scoped ENNReal ContDiff InnerProductSpace BigOperators

namespace TauCeti.PDE

section ClassicalInitialTrace

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- **Winkler–Cao Clause 8 (`C(closure Ω)` classical compatibility)**: for every `u₀` continuous on
`closure Ω`, there exists a classical smooth homogeneous Neumann heat solution `u` on
`closure Ω × [0, ∞)` with `u(·, 0) = u₀` on `closure Ω` that agrees a.e. with `neumannHeatOp`
and `neumannGradHeatOp` for all `1 ≤ q ≤ p ≤ ∞` and `t > 0`. -/
theorem exists_classical_neumannHeat_of_continuousOn (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_fr : ∀ x ∈ frontier (Ω : Set _),
      ‖gradient ρ x‖ = 1 ∧ ∀ ν, HasInwardUnitNormalAt (Ω : Set _) ν x ↔ ν = gradient ρ x)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀ : ContinuousOn u₀ (closure (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      ContinuousOn (Function.uncurry u)
        (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Ici (0 : ℝ)) ∧
      (∀ z ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Ioi (0 : ℝ),
        ContDiffAt ℝ ∞ (Function.uncurry u) z) ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, 0 < t →
        deriv (u x) t = Laplacian.laplacian (fun y ↦ u y t) x) ∧
      (∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, 0 < t →
        ∀ ν : EuclideanSpace ℝ (Fin n), HasInwardUnitNormalAt (Ω : Set _) ν x →
          ⟪gradient (fun y ↦ u y t) x, ν⟫_ℝ = 0) ∧
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))), u x 0 = u₀ x) ∧
      (∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], q ≤ p → ∀ {t : ℝ}, 0 < t →
        ∀ u₀_Lq : Lp ℝ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
          ((u₀_Lq : EuclideanSpace ℝ (Fin n) → ℝ)
            =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] u₀) →
          ((neumannHeatOp S q p t u₀_Lq : EuclideanSpace ℝ (Fin n) → ℝ)
            =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] fun x ↦ u x t) ∧
          ((neumannGradHeatOp S q p t u₀_Lq :
              EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
            =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
              fun x ↦ gradient (fun y ↦ u y t) x)) := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict SΩ
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  have hu₀_mem2 : MemLp u₀ 2 μ := by
    obtain ⟨B, hB⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hu₀
    exact MemLp.of_bound ((hu₀.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet) B
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hB x (subset_closure hx))
  let u₀_L2 : Lp ℝ 2 μ := hu₀_mem2.toLp u₀
  let u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x t ↦ if 0 < t then neumannHeatSemigroup S u₀_L2 t x else u₀ x
  refine ⟨u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_neumannHeatSemigroup_closure S hρ_cd hρ_pos hρ_zero hρ_neg
      (fun x hx ↦ (hρ_fr x hx).1) hu₀ hu₀_mem2.coeFn_toLp
  · intro z hz
    have hcd := contDiffAt_neumannHeatSemigroup_uncurry S u₀_L2 hz.2 z.1
    refine hcd.congr_of_eventuallyEq ?_
    have hmem : Set.univ ×ˢ Ioi (0 : ℝ) ∈ 𝓝 z :=
      (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hz.2⟩
    filter_upwards [hmem] with w hw
    simp [Function.uncurry, u, mem_Ioi.mp hw.2]
  · intro x hx t ht
    have hev : u x =ᶠ[𝓝 t] fun s ↦ neumannHeatSemigroup S u₀_L2 s x := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      simp [u, mem_Ioi.mp hs]
    have hfun : (fun y ↦ u y t) = neumannHeatSemigroup S u₀_L2 t := by
      ext y; simp [u, ht]
    rw [hev.deriv_eq, hfun, deriv_neumannHeatSemigroup_eq_laplacian S u₀_L2 ht (subset_closure hx)]
  · intro x hx t ht ν hν
    have hfun : (fun y ↦ u y t) = neumannHeatSemigroup S u₀_L2 t := by
      ext y; simp [u, ht]
    rw [hfun, (hρ_fr x hx).2 ν |>.mp hν]
    exact neumann_neumannHeatSemigroup S u₀_L2 ht hx
  · intro x _
    simp [u]
  · intro q p _ _ _ t ht u₀_Lq hu₀_Lq
    have hfun : (fun y ↦ u y t) = neumannHeatSemigroup S u₀_L2 t := by
      ext y; simp [u, ht]
    have hae_eq : (u₀_Lq : _ → ℝ) =ᵐ[μ] (u₀_L2 : _ → ℝ) :=
      hu₀_Lq.trans hu₀_mem2.coeFn_toLp.symm
    refine ⟨?_, ?_⟩
    · simpa only [hfun] using neumannHeatOp_ae_eq_semigroup S q p ht hae_eq
    · simpa only [hfun] using neumannGradHeatOp_ae_eq_gradient_semigroup S q p ht hae_eq

/-! ### Step A: Smooth Neumann-Compatible `C¹`-Approximation via Boundary Corrector -/

/-- Auxiliary 1D bump vanishing together with its derivative outside `(-1, 1)`. -/
private lemma exists_unitBump_deriv_bound :
    ∃ (β : ContDiffBump (0 : ℝ)) (M_β' : ℝ),
      β.rIn = 1 / 2 ∧ β.rOut = 1 ∧ 0 ≤ M_β' ∧
      β 0 = 1 ∧ deriv β 0 = 0 ∧
      (∀ s : ℝ, 0 ≤ β s ∧ β s ≤ 1) ∧
      (∀ s : ℝ, |deriv β s| ≤ M_β') ∧
      (∀ s : ℝ, 1 ≤ |s| → β s = 0 ∧ deriv β s = 0) := by
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hβ_cd : ContDiff ℝ ∞ β := β.contDiff
  have hβ_0 : β 0 = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  have hβ_deriv_0 : deriv β 0 = 0 := by
    have hev : β =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
      β.eventuallyEq_one_of_mem_ball (Metric.mem_ball_self (by norm_num))
    rw [hev.deriv_eq, deriv_const]
  have hβ_zero : ∀ s : ℝ, 1 ≤ |s| → β s = 0 := fun s hs ↦
    β.zero_of_le_dist (by simpa [Real.dist_eq] using hs)
  have hβ_deriv_gt : ∀ s : ℝ, 1 < |s| → deriv β s = 0 := fun s hs ↦ by
    have hδ : 0 < (|s| - 1) / 2 := by linarith
    have hev : β =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds s hδ] with y hy
      have hdist : |y - s| < (|s| - 1) / 2 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hy
      have hy_ge : 1 ≤ |y| := by
        have htri : |s| - |y| ≤ |s - y| := abs_sub_abs_le_abs_sub s y
        rw [abs_sub_comm] at htri
        linarith
      exact hβ_zero y hy_ge
    rw [hev.deriv_eq, deriv_const]
  have hβ_deriv_ge : ∀ s : ℝ, 1 ≤ |s| → deriv β s = 0 := fun s hs ↦ by
    rcases lt_or_eq_of_le hs with hgt | heq
    · exact hβ_deriv_gt s hgt
    · let dir : ℝ := if 0 ≤ s then 1 else -1
      let seq : ℕ → ℝ := fun k ↦ s + dir * (1 / ((k : ℝ) + 1))
      have hseq_gt : ∀ k : ℕ, 1 < |seq k| := fun k ↦ by
        have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        by_cases hs0 : 0 ≤ s
        · have hs1 : s = 1 := by rw [abs_of_nonneg hs0] at heq; exact heq.symm
          have hval : seq k = 1 + 1 / ((k : ℝ) + 1) := by simp [seq, dir, hs1]
          rw [hval, abs_of_pos (by linarith)]; linarith
        · push Not at hs0
          have hs1 : s = -1 := by rw [abs_of_neg hs0] at heq; linarith
          have hdir : dir = -1 := ite_eq_right (not_le.mpr hs0)
          have hval : seq k = -(1 + 1 / ((k : ℝ) + 1)) := by
            dsimp only [seq]; rw [hs1, hdir]; ring
          rw [hval, abs_neg, abs_of_pos (by linarith)]; linarith
      have hseq_tend : Tendsto seq atTop (𝓝 s) := by
        have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hprod : Tendsto (fun k : ℕ ↦ s + dir * (1 / ((k : ℝ) + 1))) atTop
            (𝓝 (s + dir * 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
        simpa only [seq, mul_zero, add_zero] using hprod
      have hcont : Continuous (deriv β) := hβ_cd.continuous_deriv (by simp)
      have hlim : Tendsto (fun k ↦ deriv β (seq k)) atTop (𝓝 (deriv β s)) :=
        hcont.continuousAt.tendsto.comp hseq_tend
      have hconst0 : (fun k ↦ deriv β (seq k)) = fun _ ↦ (0 : ℝ) :=
        funext fun k ↦ hβ_deriv_gt (seq k) (hseq_gt k)
      rw [hconst0] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℝ) 1).exists_bound_of_continuousOn
    (hβ_cd.continuous_deriv (by simp)).continuousOn
  refine ⟨β, max 0 M₀, rfl, rfl, le_max_left 0 M₀, hβ_0, hβ_deriv_0,
    fun s ↦ ⟨β.nonneg, β.le_one⟩, fun s ↦ ?_, fun s hs ↦ ⟨hβ_zero s hs, hβ_deriv_ge s hs⟩⟩
  by_cases hs : |s| ≤ 1
  · have hmem : s ∈ Metric.closedBall (0 : ℝ) 1 := by simpa [Metric.mem_closedBall, Real.dist_eq]
    exact (by simpa [Real.norm_eq_abs] using hM₀ s hmem : |deriv β s| ≤ M₀).trans
      (le_max_right 0 M₀)
  · push Not at hs
    rw [hβ_deriv_gt s hs, abs_zero]
    exact le_max_left 0 M₀

/-- **Smooth Neumann-compatible `C¹` approximation**: every Neumann-compatible `u₀ ∈ C¹(closure Ω)`
is approximated arbitrarily closely in `C¹(closure Ω)` gradient norm by a globally smooth function
`w ∈ C^∞(ℝⁿ)` satisfying the exact homogeneous Neumann boundary condition `⟪∇w, ∇ρ⟫ = 0` on
`frontier Ω`. -/
private theorem exists_smooth_neumann_approx_grad (hn : 2 ≤ n)
    (hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_cont : ContinuousOn u₀ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hu₀_diff : DifferentiableOn ℝ u₀ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hu₀_grad : ContinuousOn (gradient u₀) (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hu₀_bc : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪gradient u₀ x, gradient ρ x⟫_ℝ = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ w ∧
      (∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪gradient w x, gradient ρ x⟫_ℝ = 0) ∧
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖gradient w x - gradient u₀ x‖ ≤ η) := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  obtain ⟨A⟩ := exists_smoothBoundaryAtlas hn hΩ.isSmoothBoundedDomain
  let v₀ : EuclideanSpace ℝ (Fin n) → ℝ := hestenesExtend hn A u₀
  have hv₀_cd : ContDiff ℝ 1 v₀ := contDiff_hestenesExtend hn A hu₀_cont hu₀_diff hu₀_grad
  have hv₀_cs : HasCompactSupport v₀ := hasCompactSupport_hestenesExtend hn A u₀
  have hv₀_grad : ∀ x ∈ closure SΩ, gradient v₀ x = gradient u₀ x := fun x hx ↦
    gradient_hestenesExtend_eq_on_closure hn A hu₀_cont hu₀_diff hu₀_grad hx
  obtain ⟨β, M_β', -, -, hMβ'_nn, hβ_0, -, hβ_range, hβ'_bd, hβ_vanish⟩ :=
    exists_unitBump_deriv_bound
  have hgradρ_cd : ContDiff ℝ ∞ (gradient ρ) :=
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp (hρ_cd.fderiv_right (m := ∞) (by simp))
  obtain ⟨M_ρ0, hMρ0⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn
    hgradρ_cd.continuous.continuousOn
  let M_ρ : ℝ := max 1 M_ρ0
  have hMρ_ge1 : 1 ≤ M_ρ := le_max_left 1 M_ρ0
  have hMρ_bd : ∀ x ∈ closure SΩ, ‖gradient ρ x‖ ≤ M_ρ := fun x hx ↦
    (hMρ0 x hx).trans (le_max_right 1 M_ρ0)
  let K_fac : ℝ := 1 + M_ρ * (1 + M_β')
  have hKfac_pos : 0 < K_fac := by positivity
  let η₁ : ℝ := η / (4 * K_fac)
  have hη₁ : 0 < η₁ := div_pos hη (by positivity)
  obtain ⟨φ, -, hφ_approx⟩ := hv₀_cd.exists_testFunction_dist_le_and_dist_fderiv_le
    (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) hv₀_cs subset_rfl zero_lt_one (subset_univ _) hη₁
  have hφ_cd : ContDiff ℝ ∞ (φ : EuclideanSpace ℝ (Fin n) → ℝ) := φ.contDiff
  have hgradφ_cd : ContDiff ℝ ∞ (gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ)) :=
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp (hφ_cd.fderiv_right (m := ∞) (by simp))
  have hgradφ_close : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x - gradient v₀ x‖ ≤ η₁ := fun x ↦ by
    have hfd : ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x - fderiv ℝ v₀ x‖ ≤ η₁ := by
      simpa [dist_eq_norm] using (hφ_approx x).2
    have hmap : gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x - gradient v₀ x =
        (InnerProductSpace.toDual ℝ _).symm
          (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x - fderiv ℝ v₀ x) := by
      rw [map_sub]; rfl
    rw [hmap, LinearIsometryEquiv.norm_map]
    exact hfd
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ ⟪gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x, gradient ρ x⟫_ℝ
  have hg_cd : ContDiff ℝ ∞ g := hgradφ_cd.inner ℝ hgradρ_cd
  have hg_fr : ∀ x ∈ frontier SΩ, |g x| ≤ η₁ := fun x hx ↦ by
    have h0 : ⟪gradient v₀ x, gradient ρ x⟫_ℝ = 0 := by
      rw [hv₀_grad x (frontier_subset_closure hx)]; exact hu₀_bc x hx
    have hsub : g x = ⟪gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x - gradient v₀ x,
        gradient ρ x⟫_ℝ := by
      dsimp only [g]; rw [inner_sub_left, h0, sub_zero]
    rw [hsub]
    calc |⟪gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x - gradient v₀ x, gradient ρ x⟫_ℝ|
        ≤ ‖gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x - gradient v₀ x‖ * ‖gradient ρ x‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ η₁ * 1 := by
          rw [hρ_norm x hx]; exact mul_le_mul_of_nonneg_right (hgradφ_close x) zero_le_one
      _ = η₁ := mul_one η₁
  -- Find `r₀ > 0` such that `ρ x ≥ r₀` whenever `x ∈ closure Ω` and `|g x| ≥ 2 η₁`.
  let K_bad : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ closure SΩ | 2 * η₁ ≤ |g x|}
  have hKbad_cpt : IsCompact K_bad :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset
      (isClosed_closure.inter (isClosed_le continuous_const hg_cd.continuous.abs))
      (fun _ hx ↦ hx.1)
  have hKbad_sub_Ω : K_bad ⊆ SΩ := fun x hx ↦ by
    by_contra hxΩ
    have hxfr : x ∈ frontier SΩ := ⟨hx.1, by rwa [Ω.isOpen.interior_eq]⟩
    linarith [hg_fr x hxfr, hx.2]
  have hr₀_ex : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ K_bad, r₀ ≤ ρ x := by
    by_cases hne : K_bad.Nonempty
    · obtain ⟨x_min, hx_min, hmin⟩ := hKbad_cpt.exists_isMinOn hne hρ_cd.continuous.continuousOn
      exact ⟨ρ x_min, hρ_pos x_min (hKbad_sub_Ω hx_min), fun x hx ↦ hmin hx⟩
    · exact ⟨1, zero_lt_one, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
  obtain ⟨r₀, hr₀_pos, hr₀_le⟩ := hr₀_ex
  have hgradg_cont : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hg_cd.continuous_fderiv (by simp))
  obtain ⟨M_Dg0, hMDg0⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn
    hgradg_cont.continuousOn
  let M_Dg : ℝ := max 0 M_Dg0
  have hMDg_nn : 0 ≤ M_Dg := le_max_left 0 M_Dg0
  have hMDg_bd : ∀ x ∈ closure SΩ, ‖gradient g x‖ ≤ M_Dg := fun x hx ↦
    (hMDg0 x hx).trans (le_max_right 0 M_Dg0)
  let r : ℝ := min (r₀ / 2) (η₁ / (M_Dg + 1))
  have hr_pos : 0 < r := lt_min (half_pos hr₀_pos) (div_pos hη₁ (by linarith))
  have hr_lt_r₀ : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀_pos)
  have hr_MDg : r * M_Dg ≤ η₁ := by
    have hr_le : r ≤ η₁ / (M_Dg + 1) := min_le_right _ _
    calc r * M_Dg ≤ (η₁ / (M_Dg + 1)) * M_Dg := mul_le_mul_of_nonneg_right hr_le hMDg_nn
      _ ≤ (η₁ / (M_Dg + 1)) * (M_Dg + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hη₁.le (by linarith))
      _ = η₁ := div_mul_cancel₀ η₁ (by linarith)
  let ψ : ℝ → ℝ := fun s ↦ s * β (s / r)
  let ψ' : ℝ → ℝ := fun s ↦ β (s / r) + (s / r) * deriv β (s / r)
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s := fun s ↦ by
    have hdiv : HasDerivAt (fun u : ℝ ↦ u / r) (1 / r) s := (hasDerivAt_id s).div_const r
    have hβ_diff : HasDerivAt (fun u : ℝ ↦ (β : ℝ → ℝ) u) (deriv (β : ℝ → ℝ) (s / r)) (s / r) :=
      ((β.contDiff : ContDiff ℝ ∞ (β : ℝ → ℝ)).differentiable (by simp) (s / r)).hasDerivAt
    have hβc :
        HasDerivAt (fun u : ℝ ↦ (β : ℝ → ℝ) (u / r)) (deriv (β : ℝ → ℝ) (s / r) * (1 / r)) s := by
      simpa only [Function.comp_def] using hβ_diff.comp s hdiv
    have hmul := (hasDerivAt_id s).mul hβc
    refine hmul.congr_deriv ?_
    dsimp only [ψ', id_eq]
    ring
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    contDiff_id.mul (β.contDiff.comp (contDiff_id.div_const r))
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ φ x - ψ (ρ x) * g x
  have hw_cd : ContDiff ℝ ∞ w := hφ_cd.sub ((hψ_cd.comp hρ_cd).mul hg_cd)
  have hgradw_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      gradient w x = gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x -
        (ψ' (ρ x) * g x) • gradient ρ x - ψ (ρ x) • gradient g x := fun x ↦ by
    have hfd_φ : HasFDerivAt (φ : EuclideanSpace ℝ (Fin n) → ℝ)
        (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) x :=
      (hφ_cd.differentiable (by simp) x).hasFDerivAt
    have hfd_ρ : HasFDerivAt ρ (fderiv ℝ ρ x) x := (hρ_cd.differentiable (by simp) x).hasFDerivAt
    have hfd_g : HasFDerivAt g (fderiv ℝ g x) x := (hg_cd.differentiable (by simp) x).hasFDerivAt
    have hfd_ψρ : HasFDerivAt (fun y ↦ ψ (ρ y)) (ψ' (ρ x) • fderiv ℝ ρ x) x :=
      (hψ_deriv (ρ x)).comp_hasFDerivAt x hfd_ρ
    have hfd_prod : HasFDerivAt (fun y ↦ ψ (ρ y) * g y)
        (ψ (ρ x) • fderiv ℝ g x + g x • (ψ' (ρ x) • fderiv ℝ ρ x)) x :=
      hfd_ψρ.mul hfd_g
    have hfd_w : HasFDerivAt w (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x -
        (ψ (ρ x) • fderiv ℝ g x + g x • (ψ' (ρ x) • fderiv ℝ ρ x))) x := hfd_φ.sub hfd_prod
    have hmap : gradient w x = (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ w x) := rfl
    rw [hmap, hfd_w.fderiv, map_sub, map_add, map_smul, map_smul, map_smul, smul_smul,
      mul_comm (g x)]
    change gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x -
        (ψ (ρ x) • gradient g x + (ψ' (ρ x) * g x) • gradient ρ x) = _
    abel
  refine ⟨w, hw_cd, ?_, ?_⟩
  · intro x hx
    rw [hgradw_eq x, hρ_zero x hx]
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hψ'0 : ψ' 0 = 1 := by simp [ψ', zero_div, hβ_0]
    rw [hψ0, hψ'0, one_mul, zero_smul, sub_zero, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hρ_norm x hx]
    dsimp only [g]
    ring
  · intro x hx
    rw [← hv₀_grad x hx, hgradw_eq x]
    have hρ_nn : 0 ≤ ρ x := by
      by_cases hxΩ : x ∈ SΩ
      · exact (hρ_pos x hxΩ).le
      · exact (hρ_zero x ⟨hx, by rwa [Ω.isOpen.interior_eq]⟩).ge
    rcases le_or_gt r (ρ x) with hge | hlt
    · have hge1 : 1 ≤ |ρ x / r| := by
        rw [abs_of_nonneg (div_nonneg hρ_nn hr_pos.le), one_le_div hr_pos]
        exact hge
      obtain ⟨hb0, hbd0⟩ := hβ_vanish (ρ x / r) hge1
      have hψx : ψ (ρ x) = 0 := by simp [ψ, hb0]
      have hψ'x : ψ' (ρ x) = 0 := by simp [ψ', hb0, hbd0]
      rw [hψx, hψ'x, zero_mul, zero_smul, zero_smul, sub_zero, sub_zero]
      have hη1_le : η₁ ≤ η := by
        have hMρ_nn : 0 ≤ M_ρ := by linarith
        have h1Mb_nn : 0 ≤ 1 + M_β' := by linarith
        have hK1 : 1 ≤ K_fac := by dsimp only [K_fac]; linarith [mul_nonneg hMρ_nn h1Mb_nn]
        exact div_le_self hη.le (by linarith : (1 : ℝ) ≤ 4 * K_fac)
      exact (hgradφ_close x).trans hη1_le
    · have hg_lt : |g x| < 2 * η₁ := by
        by_contra hnot
        push Not at hnot
        linarith [hr₀_le x ⟨hx, hnot⟩]
      have hratio_nn : 0 ≤ ρ x / r := div_nonneg hρ_nn hr_pos.le
      have hratio_le1 : ρ x / r ≤ 1 := (div_le_one hr_pos).mpr hlt.le
      have hψ_abs : |ψ (ρ x)| ≤ r := by
        dsimp only [ψ]
        rw [abs_mul, abs_of_nonneg hρ_nn, abs_of_nonneg (hβ_range _).1]
        exact (mul_le_mul_of_nonneg_left (hβ_range _).2 hρ_nn).trans (by linarith)
      have hψ'_abs : |ψ' (ρ x)| ≤ 1 + M_β' := by
        dsimp only [ψ']
        calc |β (ρ x / r) + (ρ x / r) * deriv β (ρ x / r)|
            ≤ |β (ρ x / r)| + |(ρ x / r) * deriv β (ρ x / r)| := abs_add_le _ _
          _ = β (ρ x / r) + (ρ x / r) * |deriv β (ρ x / r)| := by
              rw [abs_of_nonneg (hβ_range _).1, abs_mul, abs_of_nonneg hratio_nn]
          _ ≤ 1 + 1 * M_β' :=
              add_le_add (hβ_range _).2
                (mul_le_mul hratio_le1 (hβ'_bd _) (abs_nonneg _) zero_le_one)
          _ = 1 + M_β' := by ring
      have hterm1 : ‖gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x - gradient v₀ x‖ ≤ η₁ :=
        hgradφ_close x
      have hterm2 : ‖(ψ' (ρ x) * g x) • gradient ρ x‖ ≤ 2 * (M_ρ * (1 + M_β')) * η₁ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        calc |ψ' (ρ x)| * |g x| * ‖gradient ρ x‖
            ≤ (1 + M_β') * (2 * η₁) * M_ρ := by
              have h12 : |ψ' (ρ x)| * |g x| ≤ (1 + M_β') * (2 * η₁) :=
                mul_le_mul hψ'_abs hg_lt.le (abs_nonneg _) (by positivity)
              exact mul_le_mul h12 (hMρ_bd x hx) (norm_nonneg _) (by positivity)
          _ = 2 * (M_ρ * (1 + M_β')) * η₁ := by ring
      have hterm3 : ‖ψ (ρ x) • gradient g x‖ ≤ η₁ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul hψ_abs (hMDg_bd x hx) (norm_nonneg _) hr_pos.le).trans hr_MDg
      have hrearr :
          gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x - (ψ' (ρ x) * g x) • gradient ρ x -
              ψ (ρ x) • gradient g x - gradient v₀ x =
            (gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x - gradient v₀ x) -
              (ψ' (ρ x) * g x) • gradient ρ x - ψ (ρ x) • gradient g x := by abel
      rw [hrearr]
      calc ‖(gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x - gradient v₀ x) -
              (ψ' (ρ x) * g x) • gradient ρ x - ψ (ρ x) • gradient g x‖
          ≤ ‖(gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x - gradient v₀ x) -
              (ψ' (ρ x) * g x) • gradient ρ x‖ + ‖ψ (ρ x) • gradient g x‖ := norm_sub_le _ _
        _ ≤ ‖gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x - gradient v₀ x‖ +
              ‖(ψ' (ρ x) * g x) • gradient ρ x‖ + ‖ψ (ρ x) • gradient g x‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ η₁ + 2 * (M_ρ * (1 + M_β')) * η₁ + η₁ := by linarith
        _ = 2 * K_fac * η₁ := by dsimp only [K_fac]; ring
        _ = η / 2 := by dsimp only [η₁]; field_simp [hKfac_pos.ne']; ring
        _ ≤ η := by linarith

/-! ### Step B: Uniform `O(√t)` Gradient Convergence on Smooth Neumann Data -/

private lemma hasDerivAt_gradient_neumannHeatSemigroup_smooth
    (S : NeumannEigenbasis hn Ω hΩ ρ)
    {w_L2 Lw_L2 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hrepr_Lw : ∀ i : S.idx, S.basis.repr Lw_L2 i = -(S.eigval i) * S.basis.repr w_L2 i)
    (x : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r ↦ gradient (neumannHeatSemigroup S w_L2 r) x)
      (gradient (neumannHeatSemigroup S Lw_L2 s) x) s := by
  let u_bd : S.idx → ℝ := fun i ↦
    (‖w_L2‖ * S.polyBoundC 1) *
      ((1 + S.eigval i) ^ (1 + S.polyBoundDeg 1) * Real.exp (-(S.eigval i) * (s / 2)))
  have hu_sum : Summable u_bd :=
    (S.summable_poly_exp (1 + S.polyBoundDeg 1) (half_pos hs)).mul_left _
  have hs_mem : s ∈ Ioi (s / 2) := mem_Ioi.mpr (by linarith)
  have hrepr_bd : ∀ i : S.idx, |S.basis.repr w_L2 i| ≤ ‖w_L2‖ := fun i ↦ by
    rw [S.basis.repr_apply_apply]
    calc |⟪S.basis i, w_L2⟫_ℝ| ≤ ‖S.basis i‖ * ‖w_L2‖ := abs_real_inner_le_norm _ _
      _ = ‖w_L2‖ := by rw [S.basis.orthonormal.1 i, one_mul]
  have hgrad_bd : ∀ i : S.idx, ‖gradient (S.eigfun i) x‖ ≤
      S.polyBoundC 1 * (1 + S.eigval i) ^ S.polyBoundDeg 1 := fun i ↦ by
    have hfd : ‖gradient (S.eigfun i) x‖ = ‖fderiv ℝ (S.eigfun i) x‖ := by
      unfold gradient; exact (InnerProductSpace.toDual ℝ _).symm.norm_map _
    rw [hfd, ← norm_iteratedFDeriv_one]
    exact S.eigfun_iteratedFDeriv_le 1 i x
  have hsum_s : Summable (fun i : S.idx ↦
      (Real.exp (-(S.eigval i) * s) * S.basis.repr w_L2 i) • gradient (S.eigfun i) x) := by
    refine Summable.of_norm_bounded
      ((S.summable_poly_exp (S.polyBoundDeg 1) hs).mul_left (‖w_L2‖ * S.polyBoundC 1)) fun i ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have ha : Real.exp (-(S.eigval i) * s) * |S.basis.repr w_L2 i| ≤
        Real.exp (-(S.eigval i) * s) * ‖w_L2‖ :=
      mul_le_mul_of_nonneg_left (hrepr_bd i) (Real.exp_pos _).le
    calc Real.exp (-(S.eigval i) * s) * |S.basis.repr w_L2 i| * ‖gradient (S.eigfun i) x‖
        ≤ Real.exp (-(S.eigval i) * s) * ‖w_L2‖ *
            (S.polyBoundC 1 * (1 + S.eigval i) ^ S.polyBoundDeg 1) :=
          mul_le_mul ha (hgrad_bd i) (norm_nonneg _)
            (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      _ = ‖w_L2‖ * S.polyBoundC 1 *
            ((1 + S.eigval i) ^ S.polyBoundDeg 1 * Real.exp (-(S.eigval i) * s)) := by ring
  have htsum_deriv : HasDerivAt
      (fun r ↦ ∑' i : S.idx,
        (Real.exp (-(S.eigval i) * r) * S.basis.repr w_L2 i) • gradient (S.eigfun i) x)
      (∑' i : S.idx,
        (-(S.eigval i) * Real.exp (-(S.eigval i) * s) * S.basis.repr w_L2 i) •
          gradient (S.eigfun i) x) s := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun i r ↦
        (Real.exp (-(S.eigval i) * r) * S.basis.repr w_L2 i) • gradient (S.eigfun i) x)
      (g' := fun i r ↦
        (-(S.eigval i) * Real.exp (-(S.eigval i) * r) * S.basis.repr w_L2 i) •
          gradient (S.eigfun i) x)
      hu_sum isOpen_Ioi (convex_Ioi (s / 2)).isPreconnected
      (fun i r _ ↦ ?_) (fun i r hr ↦ ?_) hs_mem hsum_s hs_mem
    · have hd1 : HasDerivAt (fun u ↦ Real.exp (-(S.eigval i) * u))
          (-(S.eigval i) * Real.exp (-(S.eigval i) * r)) r := by
        have hd := (Real.hasDerivAt_exp (-(S.eigval i) * r)).comp r
          ((hasDerivAt_id r).const_mul (-(S.eigval i)))
        refine hd.congr_deriv ?_; simp [mul_comm]
      exact (hd1.mul_const (S.basis.repr w_L2 i)).smul_const (gradient (S.eigfun i) x)
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg (S.eigval_nonneg i), abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-(S.eigval i) * r) ≤ Real.exp (-(S.eigval i) * (s / 2)) :=
        Real.exp_le_exp.mpr (by nlinarith [S.eigval_nonneg i, mem_Ioi.mp hr])
      have hlam_nn : 0 ≤ S.eigval i := S.eigval_nonneg i
      have ha : S.eigval i * Real.exp (-(S.eigval i) * r) ≤
          (1 + S.eigval i) * Real.exp (-(S.eigval i) * (s / 2)) :=
        mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by linarith)
      have hb : S.eigval i * Real.exp (-(S.eigval i) * r) * |S.basis.repr w_L2 i| ≤
          (1 + S.eigval i) * Real.exp (-(S.eigval i) * (s / 2)) * ‖w_L2‖ :=
        mul_le_mul ha (hrepr_bd i) (abs_nonneg _)
          (mul_nonneg (by linarith) (Real.exp_pos _).le)
      calc S.eigval i * Real.exp (-(S.eigval i) * r) * |S.basis.repr w_L2 i| *
            ‖gradient (S.eigfun i) x‖
          ≤ (1 + S.eigval i) * Real.exp (-(S.eigval i) * (s / 2)) * ‖w_L2‖ *
              (S.polyBoundC 1 * (1 + S.eigval i) ^ S.polyBoundDeg 1) :=
            mul_le_mul hb (hgrad_bd i) (norm_nonneg _)
              (mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) (norm_nonneg _))
        _ = u_bd i := by dsimp only [u_bd]; rw [pow_add, pow_one]; ring
  have hev_fn : (fun r ↦ gradient (neumannHeatSemigroup S w_L2 r) x) =ᶠ[𝓝 s]
      fun r ↦ ∑' i : S.idx,
        (Real.exp (-(S.eigval i) * r) * S.basis.repr w_L2 i) • gradient (S.eigfun i) x := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr
    exact gradient_neumannHeatSemigroup_eq_tsum S w_L2 hr x
  have hval_eq :
      (∑' i : S.idx, (-(S.eigval i) * Real.exp (-(S.eigval i) * s) * S.basis.repr w_L2 i) •
          gradient (S.eigfun i) x) =
        gradient (neumannHeatSemigroup S Lw_L2 s) x := by
    rw [gradient_neumannHeatSemigroup_eq_tsum S Lw_L2 hs x]
    refine tsum_congr fun i ↦ ?_
    have hc : -(S.eigval i) * Real.exp (-(S.eigval i) * s) * S.basis.repr w_L2 i =
        Real.exp (-(S.eigval i) * s) * S.basis.repr Lw_L2 i := by
      rw [hrepr_Lw i]; ring
    exact congrArg (· • gradient (S.eigfun i) x) hc
  exact (htsum_deriv.congr_of_eventuallyEq hev_fn).congr_deriv hval_eq

/-- For any smooth Neumann datum `w ∈ C^∞(ℝⁿ)` with `⟪∇w, ∇ρ⟫ = 0` on `frontier Ω`, the
spatial gradient `∇(e^{tΔ_N} w)` converges uniformly on `closure Ω` to `∇w` at rate `O(√t)`. -/
private theorem exists_gradient_semigroup_sqrt_rate_of_smooth_neumann
    (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_cd : ContDiff ℝ ∞ w)
    (hw_bc : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪gradient w x, gradient ρ x⟫_ℝ = 0)
    {w_L2 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hw_ae : (w_L2 : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] w) :
    ∃ C_w : ℝ, 0 ≤ C_w ∧
      ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖gradient (neumannHeatSemigroup S w_L2 t) x - gradient w x‖ ≤ C_w * Real.sqrt t := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict SΩ
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  have hLw_cont : Continuous (Laplacian.laplacian w) :=
    (hw_cd.of_le (by simp) : ContDiff ℝ 2 w).continuous_laplacian
  obtain ⟨M_Lw0, hMLw0⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn
    hLw_cont.continuousOn
  let M_Lw : ℝ := max 0 M_Lw0
  have hMLw_nn : 0 ≤ M_Lw := le_max_left 0 M_Lw0
  have hLw_bd : ∀ x ∈ closure SΩ, |Laplacian.laplacian w x| ≤ M_Lw := fun x hx ↦
    (by simpa [Real.norm_eq_abs] using hMLw0 x hx : |Laplacian.laplacian w x| ≤ M_Lw0).trans
      (le_max_right 0 M_Lw0)
  have hLw_mem2 : MemLp (Laplacian.laplacian w) 2 μ :=
    MemLp.of_bound
      ((hLw_cont.continuousOn.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet)
      M_Lw ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact hLw_bd x (subset_closure hx))
  let Lw_L2 : Lp ℝ 2 μ := hLw_mem2.toLp (Laplacian.laplacian w)
  have hrepr_Lw : ∀ i : S.idx, S.basis.repr Lw_L2 i = -(S.eigval i) * S.basis.repr w_L2 i := by
    intro i
    rw [S.basis.repr_apply_apply, S.basis.repr_apply_apply, L2.inner_def, L2.inner_def]
    have hL : ∫ x, ⟪(S.basis i : _ → ℝ) x, (Lw_L2 : _ → ℝ) x⟫_ℝ ∂μ =
        ∫ x in SΩ, Laplacian.laplacian w x * S.eigfun i x := by
      refine integral_congr_ae ?_
      filter_upwards [S.eigfun_ae i, hLw_mem2.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial]
    have hR : ∫ x, ⟪(S.basis i : _ → ℝ) x, (w_L2 : _ → ℝ) x⟫_ℝ ∂μ =
        ∫ x in SΩ, w x * S.eigfun i x := by
      refine integral_congr_ae ?_
      filter_upwards [S.eigfun_ae i, hw_ae] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial]
    rw [hL, hR]
    have hg1 := greenFirstIdentity_zeroNeumann hn hΩ.isSmoothBoundedDomain hρ_cd hρ_pos hρ_zero
      hρ_norm (hw_cd.of_le (by simp)) ((S.eigfun_contDiff i).of_le (by simp)) hw_bc
    have hg2 := greenFirstIdentity_zeroNeumann hn hΩ.isSmoothBoundedDomain hρ_cd hρ_pos hρ_zero
      hρ_norm ((S.eigfun_contDiff i).of_le (by simp)) (hw_cd.of_le (by simp)) (S.eigfun_neumann i)
    have hsym : ∫ x in SΩ, ⟪gradient w x, gradient (S.eigfun i) x⟫_ℝ =
        ∫ x in SΩ, ⟪gradient (S.eigfun i) x, gradient w x⟫_ℝ :=
      setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ real_inner_comm _ _
    have heig : ∫ x in SΩ, Laplacian.laplacian (S.eigfun i) x * w x =
        -(S.eigval i) * ∫ x in SΩ, w x * S.eigfun i x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
      rw [S.eigfun_laplacian i x (subset_closure hx)]; ring
    linarith
  have hderiv_grad : ∀ (x : EuclideanSpace ℝ (Fin n)) {s : ℝ}, 0 < s →
      HasDerivAt (fun r ↦ gradient (neumannHeatSemigroup S w_L2 r) x)
        (gradient (neumannHeatSemigroup S Lw_L2 s) x) s := fun x {_} hs ↦
    hasDerivAt_gradient_neumannHeatSemigroup_smooth S hrepr_Lw x hs
  -- Integrate Bernstein `C_B s^{-1/2} M_Lw` over `[a, t]` (`0 < a ≤ t ≤ 1`).
  obtain ⟨C_B, hCB_pos, hbern⟩ :=
    exists_norm_gradient_semigroup_Linf_bound S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
  have hLw_ae_bd : ∀ᵐ y ∂μ, |(Lw_L2 : _ → ℝ) y| ≤ M_Lw := by
    filter_upwards [hLw_mem2.coeFn_toLp, ae_restrict_mem Ω.isOpen.measurableSet] with y hy1 hy2
    rw [hy1]; exact hLw_bd y (subset_closure hy2)
  let C_w : ℝ := 2 * C_B * M_Lw
  have hCw_nn : 0 ≤ C_w := by positivity
  have hdiff_le : ∀ {a t : ℝ}, 0 < a → a ≤ t → t ≤ 1 → ∀ x ∈ closure SΩ,
      ‖gradient (neumannHeatSemigroup S w_L2 t) x -
        gradient (neumannHeatSemigroup S w_L2 a) x‖ ≤
        C_w * (Real.sqrt t - Real.sqrt a) := by
    intro a t ha hat ht1 x hx
    let G : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ gradient (neumannHeatSemigroup S w_L2 r) x
    let G' : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ gradient (neumannHeatSemigroup S Lw_L2 r) x
    have hG'_cont : ContinuousOn G' (uIcc a t) := fun s hs ↦ by
      rw [uIcc_of_le hat] at hs
      have hs_pos : 0 < s := lt_of_lt_of_le ha hs.1
      have hc := (contDiffAt_gradient_neumannHeatSemigroup_uncurry S Lw_L2 hs_pos x).continuousAt
      exact (hc.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    have hftc : ∫ s in a..t, G' s = G t - G a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ by
          rw [uIcc_of_le hat] at hs
          exact hderiv_grad x (lt_of_lt_of_le ha hs.1))
        hG'_cont.intervalIntegrable
    have hbd_cont : ContinuousOn (fun s : ℝ ↦ C_B * s ^ (-(1 : ℝ) / 2) * M_Lw) (uIcc a t) := by
      intro s hs
      rw [uIcc_of_le hat] at hs
      have hs_pos : 0 < s := lt_of_lt_of_le ha hs.1
      exact ((continuousAt_const.mul
        (Real.continuousAt_rpow_const s _ (Or.inl hs_pos.ne'))).mul
        continuousAt_const).continuousWithinAt
    have hbd_eval : ∫ s in a..t, C_B * s ^ (-(1 : ℝ) / 2) * M_Lw =
        C_w * Real.sqrt t - C_w * Real.sqrt a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ C_w * Real.sqrt s)
        (fun s hs ↦ ?_) hbd_cont.intervalIntegrable
      rw [uIcc_of_le hat] at hs
      have hs_pos : 0 < s := lt_of_lt_of_le ha hs.1
      have hsq : HasDerivAt (fun r : ℝ ↦ r ^ ((1 : ℝ) / 2))
          ((1 / 2 : ℝ) * s ^ ((1 : ℝ) / 2 - 1)) s :=
        Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')
      have hsq' : HasDerivAt (fun r : ℝ ↦ C_w * Real.sqrt r)
          (C_w * ((1 / 2 : ℝ) * s ^ ((1 : ℝ) / 2 - 1))) s := by
        simpa only [Real.sqrt_eq_rpow] using hsq.const_mul C_w
      refine hsq'.congr_deriv ?_
      have hexp : (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 := by ring
      rw [hexp]; dsimp only [C_w]; ring
    calc ‖G t - G a‖ = ‖∫ s in a..t, G' s‖ := by rw [hftc]
      _ ≤ ∫ s in a..t, ‖G' s‖ := intervalIntegral.norm_integral_le_integral_norm hat
      _ ≤ ∫ s in a..t, C_B * s ^ (-(1 : ℝ) / 2) * M_Lw :=
          intervalIntegral.integral_mono_on hat hG'_cont.norm.intervalIntegrable
            hbd_cont.intervalIntegrable fun s hs ↦
              hbern hMLw_nn hLw_ae_bd (lt_of_lt_of_le ha hs.1) (hs.2.trans ht1) x hx
      _ = C_w * (Real.sqrt t - Real.sqrt a) := by rw [hbd_eval]; ring
  -- Extract the uniform limit `G₀` on `closure Ω` as `t → 0⁺`.
  have hlim_ex : ∀ x ∈ closure SΩ, ∃ v : EuclideanSpace ℝ (Fin n),
      Tendsto (fun k : ℕ ↦ gradient (neumannHeatSemigroup S w_L2 (1 / ((k : ℝ) + 1))) x)
        atTop (𝓝 v) := by
    intro x hx
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    have hsqrt_tend : Tendsto (fun k : ℕ ↦ Real.sqrt (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h1
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsqrt_tend) (ε / (C_w + 1))
      (div_pos hε (by positivity))
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hm_le1 : 1 / ((m : ℝ) + 1) ≤ (1 : ℝ) := div_le_one_of_le₀ (by linarith) (by positivity)
    have hk_le1 : 1 / ((k : ℝ) + 1) ≤ (1 : ℝ) := div_le_one_of_le₀ (by linarith) (by positivity)
    have hdist_le : ∀ {a b : ℝ}, 0 < a → a ≤ b → b ≤ 1 →
        Real.sqrt b < ε / (C_w + 1) →
        dist (gradient (neumannHeatSemigroup S w_L2 b) x)
          (gradient (neumannHeatSemigroup S w_L2 a) x) < ε := by
      intro a b ha hab hb1 hb_lt
      rw [dist_eq_norm]
      calc ‖gradient (neumannHeatSemigroup S w_L2 b) x -
              gradient (neumannHeatSemigroup S w_L2 a) x‖
          ≤ C_w * (Real.sqrt b - Real.sqrt a) := hdiff_le ha hab hb1 x hx
        _ ≤ C_w * Real.sqrt b :=
            mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _)) hCw_nn
        _ ≤ (C_w + 1) * Real.sqrt b :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        _ < (C_w + 1) * (ε / (C_w + 1)) := mul_lt_mul_of_pos_left hb_lt (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    have hsm : Real.sqrt (1 / ((m : ℝ) + 1)) < ε / (C_w + 1) := by
      have := hN m hm; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at this
    have hsk : Real.sqrt (1 / ((k : ℝ) + 1)) < ε / (C_w + 1) := by
      have := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at this
    rcases le_total (1 / ((m : ℝ) + 1)) (1 / ((k : ℝ) + 1)) with hmk | hkm
    · rw [dist_comm]; exact hdist_le hm_pos hmk hk_le1 hsk
    · exact hdist_le hk_pos hkm hm_le1 hsm
  classical
  let G₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ if hx : x ∈ closure SΩ then (hlim_ex x hx).choose else 0
  have hG₀_tend : ∀ x ∈ closure SΩ,
      Tendsto (fun k : ℕ ↦ gradient (neumannHeatSemigroup S w_L2 (1 / ((k : ℝ) + 1))) x)
        atTop (𝓝 (G₀ x)) := fun x hx ↦ by
    simp only [G₀, dite_eq_left hx]; exact (hlim_ex x hx).choose_spec
  have hG₀_rate : ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ x ∈ closure SΩ,
      ‖gradient (neumannHeatSemigroup S w_L2 t) x - G₀ x‖ ≤ C_w * Real.sqrt t := by
    intro t ht ht1 x hx
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hev_le : ∀ᶠ k : ℕ in atTop,
        ‖gradient (neumannHeatSemigroup S w_L2 t) x -
          gradient (neumannHeatSemigroup S w_L2 (1 / ((k : ℝ) + 1))) x‖ ≤
          C_w * Real.sqrt t := by
      filter_upwards [(tendsto_order.mp hinv).2 t ht] with k hk
      exact (hdiff_le (by positivity) hk.le ht1 x hx).trans
        (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _)) hCw_nn)
    have hnorm_tend : Tendsto (fun k : ℕ ↦
        ‖gradient (neumannHeatSemigroup S w_L2 t) x -
          gradient (neumannHeatSemigroup S w_L2 (1 / ((k : ℝ) + 1))) x‖)
        atTop (𝓝 ‖gradient (neumannHeatSemigroup S w_L2 t) x - G₀ x‖) :=
      (tendsto_const_nhds.sub (hG₀_tend x hx)).norm
    exact le_of_tendsto hnorm_tend hev_le
  have hG₀_cont : ContinuousOn G₀ (closure SΩ) := by
    rw [Metric.continuousOn_iff]
    intro x₀ hx₀ ε hε
    let t : ℝ := min 1 ((ε / (3 * (C_w + 1))) ^ 2)
    have ht_pos : 0 < t := lt_min zero_lt_one (sq_pos_of_pos (div_pos hε (by positivity)))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have hCw_t : C_w * Real.sqrt t < ε / 3 := by
      have hsq : Real.sqrt t ≤ ε / (3 * (C_w + 1)) := by
        calc Real.sqrt t ≤ Real.sqrt ((ε / (3 * (C_w + 1))) ^ 2) :=
              Real.sqrt_le_sqrt (min_le_right _ _)
          _ = ε / (3 * (C_w + 1)) := Real.sqrt_sq (div_nonneg hε.le (by positivity))
      calc C_w * Real.sqrt t ≤ C_w * (ε / (3 * (C_w + 1))) :=
            mul_le_mul_of_nonneg_left hsq hCw_nn
        _ < (C_w + 1) * (ε / (3 * (C_w + 1))) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))
        _ = ε / 3 := by field_simp [show C_w + 1 ≠ 0 by positivity]
    have hGt_cont : Continuous (gradient (neumannHeatSemigroup S w_L2 t)) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp
        ((contDiff_neumannHeatSemigroup_space S w_L2 ht_pos).continuous_fderiv (by simp))
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuous_iff.mp hGt_cont x₀ (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun x hx hdx ↦ ?_⟩
    have h1 := hG₀_rate ht_pos ht_le1 x hx
    have h2 := hG₀_rate ht_pos ht_le1 x₀ hx₀
    have h3 : ‖gradient (neumannHeatSemigroup S w_L2 t) x -
        gradient (neumannHeatSemigroup S w_L2 t) x₀‖ < ε / 3 := by
      simpa [dist_eq_norm] using hδ_lt x hdx
    rw [dist_eq_norm]
    have htri : ‖G₀ x - G₀ x₀‖ ≤
        ‖G₀ x - gradient (neumannHeatSemigroup S w_L2 t) x‖ +
        ‖gradient (neumannHeatSemigroup S w_L2 t) x - gradient (neumannHeatSemigroup S w_L2 t) x₀‖ +
        ‖gradient (neumannHeatSemigroup S w_L2 t) x₀ - G₀ x₀‖ := by
      have ha := norm_add_le (G₀ x - gradient (neumannHeatSemigroup S w_L2 t) x)
        (gradient (neumannHeatSemigroup S w_L2 t) x - G₀ x₀)
      rw [sub_add_sub_cancel] at ha
      have hb := norm_add_le (gradient (neumannHeatSemigroup S w_L2 t) x -
          gradient (neumannHeatSemigroup S w_L2 t) x₀)
        (gradient (neumannHeatSemigroup S w_L2 t) x₀ - G₀ x₀)
      rw [sub_add_sub_cancel] at hb
      linarith
    rw [norm_sub_rev (G₀ x) (gradient (neumannHeatSemigroup S w_L2 t) x)] at htri
    linarith
  -- Identify `G₀ = ∇w` on `Ω` (hence on `closure Ω`) by testing against `ContDiffBump`.
  have hG₀_eq_Ω : EqOn G₀ (gradient w) SΩ := by
    intro x₀ hx₀
    by_contra hne
    have hcoord : ∃ k : Fin n, (G₀ x₀ - gradient w x₀) k ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext k
      exact sub_eq_zero.mp (hall k)
    obtain ⟨k, hk⟩ := hcoord
    let c : ℝ := (G₀ x₀ - gradient w x₀) k
    have hc_pos : 0 < |c| := abs_pos.mpr hk
    let diffk : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (G₀ x - gradient w x) k
    have hdiffk_cont : ContinuousOn diffk (closure SΩ) :=
      ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp_continuousOn
        (hG₀_cont.sub ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
          (hw_cd.continuous_fderiv (by simp))).continuousOn))
    obtain ⟨δ₁, hδ₁, hball_Ω⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
    obtain ⟨δ₂, hδ₂, hclose⟩ := Metric.continuousOn_iff.mp hdiffk_cont x₀ (subset_closure hx₀)
      (|c| / 2) (half_pos hc_pos)
    let r : ℝ := min (δ₁ / 2) (δ₂ / 2)
    have hr_pos : 0 < r := lt_min (half_pos hδ₁) (half_pos hδ₂)
    have hcb_sub_Ω : Metric.closedBall x₀ r ⊆ SΩ := fun y hy ↦
      hball_Ω (lt_of_le_of_lt (Metric.mem_closedBall.mp hy)
        ((min_le_left _ _).trans_lt (half_lt_self hδ₁)))
    let ψ : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
    have hψ_tsupp : tsupport ψ ⊆ SΩ := by rw [ψ.tsupport_eq]; exact hcb_sub_Ω
    -- Step 1: `|∫_Ω diffk · ψ| > 0`.
    have hint_diffk_pos : 0 < |∫ x in SΩ, diffk x * ψ x| := by
      have hψ_int : IntegrableOn (fun x ↦ ψ x) SΩ :=
        (ψ.continuous.continuousOn.integrableOn_compact
          hΩ.isBounded.isCompact_closure).mono_set subset_closure
      have hprod_int : IntegrableOn (fun x ↦ diffk x * ψ x) SΩ :=
        ((hdiffk_cont.mul ψ.continuous.continuousOn).integrableOn_compact
          hΩ.isBounded.isCompact_closure).mono_set subset_closure
      have hball_half_sub : Metric.closedBall x₀ (r / 2) ⊆ SΩ :=
        (Metric.closedBall_subset_closedBall (half_le_self hr_pos.le)).trans hcb_sub_Ω
      have hψ_pos_int : 0 < ∫ x in SΩ, ψ x := by
        have h1 : 0 < volume.real (Metric.ball x₀ (r / 2)) := by
          have hm1 : 0 < volume (Metric.ball x₀ (r / 2)) :=
            Metric.measure_ball_pos volume x₀ (half_pos hr_pos)
          exact ENNReal.toReal_pos hm1.ne' measure_ball_lt_top.ne
        have h2 : volume.real (Metric.ball x₀ (r / 2)) ≤ ∫ x in Metric.ball x₀ (r / 2), ψ x := by
          have hcon : ∫ x in Metric.ball x₀ (r / 2), ψ x =
              ∫ _ in Metric.ball x₀ (r / 2), (1 : ℝ) :=
            setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx ↦
              ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
          rw [hcon, setIntegral_const, smul_eq_mul, mul_one]
        have h3 : ∫ x in Metric.ball x₀ (r / 2), ψ x ≤ ∫ x in SΩ, ψ x :=
          setIntegral_mono_set hψ_int (Eventually.of_forall fun _ ↦ ψ.nonneg)
            (Eventually.of_forall fun x hx ↦ hball_half_sub (Metric.ball_subset_closedBall hx))
        linarith
      have hsame_sign : ∀ x ∈ SΩ,
          (|c| / 2) * ψ x ≤ (if 0 < c then 1 else -1) * (diffk x * ψ x) := by
        intro x hx
        by_cases hxr : x ∈ Metric.closedBall x₀ r
        · have hd2 : dist x x₀ < δ₂ :=
            lt_of_le_of_lt (Metric.mem_closedBall.mp hxr)
              ((min_le_right _ _).trans_lt (half_lt_self hδ₂))
          have hcl : |diffk x - c| < |c| / 2 := by
            rw [← Real.dist_eq]; exact hclose x (subset_closure hx) hd2
          by_cases hc0 : 0 < c
          · simp only [hc0, ↓reduceIte, one_mul]
            rw [abs_of_pos hc0] at hcl ⊢
            have hge : c / 2 ≤ diffk x := by linarith [(abs_lt.mp hcl).1]
            exact mul_le_mul_of_nonneg_right hge ψ.nonneg
          · simp only [hc0, ↓reduceIte]
            have hc_neg : c < 0 := lt_of_le_of_ne (not_lt.mp hc0) hk
            rw [abs_of_neg hc_neg] at hcl ⊢
            have hle : diffk x ≤ c / 2 := by linarith [(abs_lt.mp hcl).2]
            have hge : (-c) / 2 ≤ -diffk x := by linarith
            simpa [neg_mul] using mul_le_mul_of_nonneg_right hge ψ.nonneg
        · have hψ0 : ψ x = 0 :=
            ψ.zero_of_le_dist (by simpa [ψ, Metric.mem_closedBall] using not_le.mp hxr |>.le)
          simp [hψ0]
      have hmono := setIntegral_mono_on (hψ_int.const_mul (|c| / 2))
        (hprod_int.const_mul (if 0 < c then 1 else -1)) Ω.isOpen.measurableSet hsame_sign
      rw [integral_const_mul, integral_const_mul] at hmono
      have habs_ge : (|c| / 2) * ∫ x in SΩ, ψ x ≤ |∫ x in SΩ, diffk x * ψ x| := by
        by_cases hc0 : 0 < c
        · simp only [hc0, ↓reduceIte, one_mul] at hmono
          exact hmono.trans (le_abs_self _)
        · simp only [hc0, ↓reduceIte] at hmono
          have hneg : (|c| / 2) * ∫ x in SΩ, ψ x ≤ -(∫ x in SΩ, diffk x * ψ x) := by linarith
          exact hneg.trans (neg_le_abs _)
      exact lt_of_lt_of_le (mul_pos (half_pos hc_pos) hψ_pos_int) habs_ge
    -- Step 2: `|∫_Ω diffk · ψ| ≤ ε` for every `ε > 0` by Gauss–Green + `L²` continuity.
    have hint_diffk_zero : ∫ x in SΩ, diffk x * ψ x = 0 := by
      refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
      rw [zero_add]
      let ek : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ k
      have hψ_cd : ContDiff ℝ 1 (ψ : EuclideanSpace ℝ (Fin n) → ℝ) :=
        (ψ.contDiff : ContDiff ℝ ∞ _).of_le (by simp)
      have hgradψ_cont : Continuous (fun x ↦ (gradient (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x) k) :=
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp
          ((InnerProductSpace.toDual ℝ _).symm.continuous.comp (hψ_cd.continuous_fderiv (by simp)))
      have hgψ_mem2 : MemLp (fun x ↦ (gradient (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x) k) 2 μ := by
        obtain ⟨B, hB⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn
          hgradψ_cont.continuousOn
        exact MemLp.of_bound
          ((hgradψ_cont.continuousOn.mono subset_closure).aestronglyMeasurable
            Ω.isOpen.measurableSet) B
          ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hB x (subset_closure hx))
      let dψ_L2 : Lp ℝ 2 μ := hgψ_mem2.toLp _
      have htend_L2 := (tendsto_neumannHeatOpL2_zero S w_L2).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      have hL2_small : ∀ᶠ t : ℝ in 𝓝[>] 0,
          ‖neumannHeatOpL2 S t w_L2 - w_L2‖ * ‖dψ_L2‖ < ε / 2 := by
        have hlim : Tendsto (fun t ↦ ‖neumannHeatOpL2 S t w_L2 - w_L2‖ * ‖dψ_L2‖)
            (𝓝[>] 0) (𝓝 0) := by
          have h0 : Tendsto (fun t ↦ ‖neumannHeatOpL2 S t w_L2 - w_L2‖) (𝓝[>] 0) (𝓝 0) := by
            simpa [sub_self] using (htend_L2.sub (tendsto_const_nhds (x := w_L2))).norm
          simpa [zero_mul] using h0.mul (tendsto_const_nhds (x := ‖dψ_L2‖))
        exact (tendsto_order.mp hlim).2 (ε / 2) (half_pos hε)
      let Mvol : ℝ := C_w * volume.real SΩ + 1
      have hMvol_pos : 0 < Mvol := by positivity
      have hsqrt_small : ∀ᶠ t : ℝ in 𝓝[>] 0,
          t ≤ 1 ∧ C_w * Real.sqrt t * volume.real SΩ < ε / 2 := by
        have h1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
          (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds zero_lt_one)
        have h2 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), C_w * Real.sqrt t * volume.real SΩ < ε / 2 := by
          have hlim : Tendsto (fun t ↦ C_w * Real.sqrt t * volume.real SΩ) (𝓝[>] 0) (𝓝 0) := by
            have hc : ContinuousAt (fun t : ℝ ↦ C_w * Real.sqrt t * volume.real SΩ) 0 :=
              ((continuous_const.mul Real.continuous_sqrt).mul continuous_const).continuousAt
            simpa [Real.sqrt_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
          exact (tendsto_order.mp hlim).2 (ε / 2) (half_pos hε)
        filter_upwards [h1, h2] with t ht1 ht2
        exact ⟨ht1.le, ht2⟩
      have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      obtain ⟨t, ht_pos, ht_L2, ht1, ht_sqrt⟩ :=
        (hpos_ev.and (hL2_small.and hsqrt_small)).exists
      -- Gauss–Green identity for `F_t y = ((u_t y - w y) * ψ y) • ek`.
      let ut : EuclideanSpace ℝ (Fin n) → ℝ := neumannHeatSemigroup S w_L2 t
      have hut_cd : ContDiff ℝ 1 ut := (contDiff_neumannHeatSemigroup_space S w_L2 ht_pos).of_le
        (by simp)
      let ft : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (ut y - w y) * ψ y
      have hft_cd : ContDiff ℝ 1 ft := (hut_cd.sub (hw_cd.of_le (by simp))).mul hψ_cd
      have hFt_cd : ContDiff ℝ 1 (fun y ↦ ft y • ek) := hft_cd.smul contDiff_const
      have hgg := gaussGreen_smoothDomain hn hΩ.isSmoothBoundedDomain hρ_cd hρ_pos hρ_zero hρ_norm
        hFt_cd
      have hsurf0 : ∫ y, ⟪ft y • ek, gradient ρ y⟫_ℝ ∂(surfaceMeasure SΩ) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_surfaceMeasure_frontier SΩ] with y hy
        have hnot : y ∉ tsupport (ψ : EuclideanSpace ℝ (Fin n) → ℝ) := fun h ↦
          hy.2 (Ω.isOpen.interior_eq.symm ▸ hψ_tsupp h)
        have hψ0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hnot
        simp [ft, hψ0]
      rw [hsurf0, neg_zero] at hgg
      have hdiv_eq : ∀ y, divVec (fun z ↦ ft z • ek) y =
          (gradient ut y - gradient w y) k * ψ y +
            (ut y - w y) * (gradient (ψ : EuclideanSpace ℝ (Fin n) → ℝ) y) k := fun y ↦ by
        have h1 := divVec_smul_fun (hft_cd.differentiable (by simp) y)
          (differentiable_const ek y)
        have hdiv_ek : divVec (fun _ : EuclideanSpace ℝ (Fin n) ↦ ek) y = 0 := by
          rw [divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)]
          simp
        rw [hdiv_ek, mul_zero, add_zero] at h1
        rw [h1]
        have hfd_ft : HasFDerivAt ft
            ((ut y - w y) • fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) y +
              ψ y • (fderiv ℝ ut y - fderiv ℝ w y)) y :=
          ((hut_cd.differentiable (by simp) y).hasFDerivAt.sub
            ((hw_cd.differentiable (by simp) y).hasFDerivAt)).mul
            (hψ_cd.differentiable (by simp) y).hasFDerivAt
        have hgrad_ft : gradient ft y =
            (ut y - w y) • gradient (ψ : EuclideanSpace ℝ (Fin n) → ℝ) y +
              ψ y • (gradient ut y - gradient w y) := by
          have hm : gradient ft y = (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ ft y) := rfl
          rw [hm, hfd_ft.fderiv, map_add, map_smul, map_smul, map_sub]
          rfl
        have hinner_ek : ∀ v : EuclideanSpace ℝ (Fin n), ⟪v, ek⟫_ℝ = v k := fun v ↦ by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          simp [ek, EuclideanSpace.basisFun_apply]
        rw [hgrad_ft, inner_add_left, real_inner_smul_left, real_inner_smul_left, hinner_ek,
          hinner_ek]
        ring
      simp_rw [hdiv_eq] at hgg
      have hgrad_ut_cont : Continuous (gradient ut) :=
        (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hut_cd.continuous_fderiv (by simp))
      have hgrad_w_cont : Continuous (gradient w) :=
        (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hw_cd.continuous_fderiv (by simp))
      have hI1_int : IntegrableOn (fun y ↦ (gradient ut y - gradient w y) k * ψ y) SΩ :=
        ((((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp
          (hgrad_ut_cont.sub hgrad_w_cont)).mul ψ.continuous).continuousOn.integrableOn_compact
            hΩ.isBounded.isCompact_closure).mono_set subset_closure
      have hI2_int : IntegrableOn
          (fun y ↦ (ut y - w y) * (gradient (ψ : EuclideanSpace ℝ (Fin n) → ℝ) y) k) SΩ :=
        (((hut_cd.continuous.sub hw_cd.continuous).mul
            hgradψ_cont).continuousOn.integrableOn_compact
          hΩ.isBounded.isCompact_closure).mono_set subset_closure
      rw [integral_add hI1_int hI2_int] at hgg
      have hibp : ∫ y in SΩ, (gradient ut y - gradient w y) k * ψ y =
          -∫ y in SΩ, (ut y - w y) * (gradient (ψ : EuclideanSpace ℝ (Fin n) → ℝ) y) k := by
        linarith
      -- Bound `|∫_Ω (diffk - (∇ut - ∇w)_k) ψ|` and `|∫_Ω (ut - w) (∇ψ)_k|`.
      have hsplit : ∫ y in SΩ, diffk y * ψ y =
          (∫ y in SΩ, (G₀ y - gradient ut y) k * ψ y) +
            ∫ y in SΩ, (gradient ut y - gradient w y) k * ψ y := by
        have hI0_int : IntegrableOn (fun y ↦ (G₀ y - gradient ut y) k * ψ y) SΩ :=
          ((((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp_continuousOn
            (hG₀_cont.sub hgrad_ut_cont.continuousOn)).mul
              ψ.continuous.continuousOn).integrableOn_compact
                hΩ.isBounded.isCompact_closure).mono_set subset_closure
        rw [← integral_add hI0_int hI1_int]
        refine setIntegral_congr_fun Ω.isOpen.measurableSet fun y _ ↦ ?_
        dsimp only [diffk]
        simp only [PiLp.sub_apply]
        ring
      have hpart1 : |∫ y in SΩ, (G₀ y - gradient ut y) k * ψ y| ≤
          C_w * Real.sqrt t * volume.real SΩ := by
        have hpt : ∀ y ∈ SΩ, ‖(G₀ y - gradient ut y) k * ψ y‖ ≤ C_w * Real.sqrt t := fun y hy ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ψ.nonneg]
          have hcoord_le : |(G₀ y - gradient ut y) k| ≤ ‖G₀ y - gradient ut y‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (G₀ y - gradient ut y) k
          have hrate : ‖G₀ y - gradient ut y‖ ≤ C_w * Real.sqrt t := by
            rw [norm_sub_rev]; exact hG₀_rate ht_pos ht1 y (subset_closure hy)
          exact (mul_le_mul_of_nonneg_right (hcoord_le.trans hrate) ψ.nonneg).trans
            (mul_le_of_le_one_right (mul_nonneg hCw_nn (Real.sqrt_nonneg _)) ψ.le_one)
        have hbd := norm_setIntegral_le_of_norm_le_const (μ := volume)
          (s := SΩ) (C := C_w * Real.sqrt t) hΩ.isBounded.measure_lt_top hpt
        simpa [Real.norm_eq_abs, Measure.real, mul_comm] using hbd
      have hpart2 : |∫ y in SΩ, (ut y - w y) *
          (gradient (ψ : EuclideanSpace ℝ (Fin n) → ℝ) y) k| ≤
          ‖neumannHeatOpL2 S t w_L2 - w_L2‖ * ‖dψ_L2‖ := by
        have heq_in : ∫ y in SΩ, (ut y - w y) *
            (gradient (ψ : EuclideanSpace ℝ (Fin n) → ℝ) y) k =
            ⟪dψ_L2, neumannHeatOpL2 S t w_L2 - w_L2⟫_ℝ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hgψ_mem2.coeFn_toLp,
            Lp.coeFn_sub (neumannHeatOpL2 S t w_L2) w_L2,
            neumannHeatOpL2_ae_eq_semigroup S w_L2 ht_pos, hw_ae] with y h1 h2 h3 h4
          rw [h1, h2, Pi.sub_apply, h3, h4, RCLike.inner_apply, conj_trivial]
        rw [heq_in, real_inner_comm]
        exact abs_real_inner_le_norm _ _
      rw [hsplit, hibp]
      calc |(∫ y in SΩ, (G₀ y - gradient ut y) k * ψ y) +
              -∫ y in SΩ, (ut y - w y) * (gradient (ψ : EuclideanSpace ℝ (Fin n) → ℝ) y) k|
          ≤ |∫ y in SΩ, (G₀ y - gradient ut y) k * ψ y| +
              |∫ y in SΩ, (ut y - w y) * (gradient (ψ : EuclideanSpace ℝ (Fin n) → ℝ) y) k| := by
            simpa [abs_neg] using abs_add_le (∫ y in SΩ, (G₀ y - gradient ut y) k * ψ y)
              (-∫ y in SΩ, (ut y - w y) * (gradient (ψ : EuclideanSpace ℝ (Fin n) → ℝ) y) k)
        _ ≤ C_w * Real.sqrt t * volume.real SΩ + ‖neumannHeatOpL2 S t w_L2 - w_L2‖ * ‖dψ_L2‖ :=
            add_le_add hpart1 hpart2
        _ ≤ ε := by linarith
    rw [hint_diffk_zero, abs_zero] at hint_diffk_pos
    exact lt_irrefl 0 hint_diffk_pos
  have hG₀_eq_cl : EqOn G₀ (gradient w) (closure SΩ) :=
    hG₀_eq_Ω.of_subset_closure hG₀_cont
      ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        (hw_cd.continuous_fderiv (by simp))).continuousOn subset_closure Subset.rfl
  exact ⟨C_w, hCw_nn, fun ht ht1 x hx ↦ by rw [← hG₀_eq_cl hx]; exact hG₀_rate ht ht1 x hx⟩

/-! ### Step C: Winkler–Cao Clause 9 (`C¹(closure Ω)` Neumann-Compatible Classical Trace) -/

/-- **Winkler–Cao Clause 9 (`C¹(closure Ω)` Neumann-compatible classical compatibility)**: for
every `u₀ ∈ C¹(closure Ω)` satisfying the homogeneous Neumann boundary condition on `frontier Ω`,
there exists a classical smooth homogeneous Neumann heat solution `u` on `closure Ω × [0, ∞)`
whose spatial gradient `(x, t) ↦ ∇_x u(x, t)` is jointly continuous on `closure Ω × [0, ∞)` and
which agrees a.e. with `neumannHeatOp` and `neumannGradHeatOp`. -/
theorem exists_classical_neumannHeat_gradContinuousOn
    (S : NeumannEigenbasis hn Ω hΩ ρ) (H : HodgeEigenbasis hn Ω hΩ.isSmoothBoundedDomain ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_fr : ∀ x ∈ frontier (Ω : Set _),
      ‖gradient ρ x‖ = 1 ∧ ∀ ν, HasInwardUnitNormalAt (Ω : Set _) ν x ↔ ν = gradient ρ x)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_cont : ContinuousOn u₀ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hu₀_diff : DifferentiableOn ℝ u₀ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hu₀_grad : ContinuousOn (gradient u₀) (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hu₀_nc : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∀ ν : EuclideanSpace ℝ (Fin n), HasInwardUnitNormalAt (Ω : Set _) ν x →
        ⟪gradient u₀ x, ν⟫_ℝ = 0) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      ContinuousOn (Function.uncurry u)
        (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Ici (0 : ℝ)) ∧
      (∀ z ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Ioi (0 : ℝ),
        ContDiffAt ℝ ∞ (Function.uncurry u) z) ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, 0 < t →
        deriv (u x) t = Laplacian.laplacian (fun y ↦ u y t) x) ∧
      (∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, 0 < t →
        ∀ ν : EuclideanSpace ℝ (Fin n), HasInwardUnitNormalAt (Ω : Set _) ν x →
          ⟪gradient (fun y ↦ u y t) x, ν⟫_ℝ = 0) ∧
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))), u x 0 = u₀ x) ∧
      ContinuousOn
        (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ u y z.2) z.1)
        (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Ici (0 : ℝ)) ∧
      (∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], q ≤ p → ∀ {t : ℝ}, 0 < t →
        ∀ u₀_Lq : Lp ℝ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
          ((u₀_Lq : EuclideanSpace ℝ (Fin n) → ℝ)
            =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] u₀) →
          ((neumannHeatOp S q p t u₀_Lq : EuclideanSpace ℝ (Fin n) → ℝ)
            =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] fun x ↦ u x t) ∧
          ((neumannGradHeatOp S q p t u₀_Lq :
              EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
            =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
              fun x ↦ gradient (fun y ↦ u y t) x)) := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict SΩ
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  have hρ_norm : ∀ x ∈ frontier SΩ, ‖gradient ρ x‖ = 1 := fun x hx ↦ (hρ_fr x hx).1
  have hu₀_bc : ∀ x ∈ frontier SΩ, ⟪gradient u₀ x, gradient ρ x⟫_ℝ = 0 := fun x hx ↦
    hu₀_nc x hx (gradient ρ x) ((hρ_fr x hx).2 _ |>.mpr rfl)
  have hu₀_mem2 : MemLp u₀ 2 μ := by
    obtain ⟨B, hB⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hu₀_cont
    exact MemLp.of_bound ((hu₀_cont.mono subset_closure).aestronglyMeasurable
      Ω.isOpen.measurableSet) B
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hB x (subset_closure hx))
  let u₀_L2 : Lp ℝ 2 μ := hu₀_mem2.toLp u₀
  obtain ⟨A⟩ := exists_smoothBoundaryAtlas hn hΩ.isSmoothBoundedDomain
  let v₀ : EuclideanSpace ℝ (Fin n) → ℝ := hestenesExtend hn A u₀
  let u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x t ↦ if 0 < t then neumannHeatSemigroup S u₀_L2 t x else v₀ x
  refine ⟨u, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hbase := continuousOn_neumannHeatSemigroup_closure S hρ_cd hρ_pos hρ_zero hρ_neg
      hρ_norm hu₀_cont hu₀_mem2.coeFn_toLp
    refine hbase.congr fun z hz ↦ ?_
    simp only [Function.uncurry, u]
    by_cases ht : 0 < z.2
    · simp only [ht, ↓reduceIte]; rfl
    · simp only [ht, ↓reduceIte, v₀]
      exact hestenesExtend_eq_on_closure hn A u₀ hz.1
  · intro z hz
    have hcd := contDiffAt_neumannHeatSemigroup_uncurry S u₀_L2 hz.2 z.1
    refine hcd.congr_of_eventuallyEq ?_
    have hmem : Set.univ ×ˢ Ioi (0 : ℝ) ∈ 𝓝 z :=
      (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hz.2⟩
    filter_upwards [hmem] with w hw
    simp [Function.uncurry, u, mem_Ioi.mp hw.2]
  · intro x hx t ht
    have hev : u x =ᶠ[𝓝 t] fun s ↦ neumannHeatSemigroup S u₀_L2 s x := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      simp [u, mem_Ioi.mp hs]
    have hfun : (fun y ↦ u y t) = neumannHeatSemigroup S u₀_L2 t := by
      ext y; simp [u, ht]
    rw [hev.deriv_eq, hfun, deriv_neumannHeatSemigroup_eq_laplacian S u₀_L2 ht (subset_closure hx)]
  · intro x hx t ht ν hν
    have hfun : (fun y ↦ u y t) = neumannHeatSemigroup S u₀_L2 t := by
      ext y; simp [u, ht]
    rw [hfun, (hρ_fr x hx).2 ν |>.mp hν]
    exact neumann_neumannHeatSemigroup S u₀_L2 ht hx
  · intro x hx
    simp only [u, lt_irrefl, ↓reduceIte, v₀]
    exact hestenesExtend_eq_on_closure hn A u₀ hx
  · -- Joint continuity of `(x, t) ↦ gradient (fun y ↦ u y t) x` on `closure Ω × [0, ∞)`.
    obtain ⟨C_0, hC0_pos, hstab⟩ :=
      exists_gradient_semigroup_Linf_stability S H hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
    intro z₀ hz₀
    rcases eq_or_lt_of_le (mem_Ici.mp hz₀.2) with ht₀_zero | ht₀_pos
    · -- Continuity at `(x₀, 0)` by the 3-term triangle inequality (Steps A + B + Stability).
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let η : ℝ := ε / (4 * (C_0 + 1))
      have hη : 0 < η := div_pos hε (by positivity)
      obtain ⟨w, hw_cd, hw_bc, hw_close⟩ := exists_smooth_neumann_approx_grad hn hΩ hρ_cd hρ_pos
        hρ_zero hρ_norm hu₀_cont hu₀_diff hu₀_grad hu₀_bc hη
      have hw_mem2 : MemLp w 2 μ := by
        obtain ⟨B, hB⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn
          hw_cd.continuous.continuousOn
        exact MemLp.of_bound
          ((hw_cd.continuous.continuousOn.mono subset_closure).aestronglyMeasurable
            Ω.isOpen.measurableSet) B
          ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hB x (subset_closure hx))
      let w_L2 : Lp ℝ 2 μ := hw_mem2.toLp w
      obtain ⟨C_w, hCw_nn, hw_rate⟩ := exists_gradient_semigroup_sqrt_rate_of_smooth_neumann S
        hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm hw_cd hw_bc hw_mem2.coeFn_toLp
      obtain ⟨δ_x, hδx_pos, hδx⟩ := Metric.continuousWithinAt_iff.mp (hu₀_grad z₀.1 hz₀.1)
        (ε / 4) (by positivity)
      let δ_t : ℝ := min 1 ((ε / (4 * (C_w + 1))) ^ 2)
      have hδt_pos : 0 < δ_t := lt_min zero_lt_one (sq_pos_of_pos (div_pos hε (by positivity)))
      let δ : ℝ := min δ_x δ_t
      have hδ_pos : 0 < δ := lt_min hδx_pos hδt_pos
      refine ⟨δ, hδ_pos, fun z hz hdz ↦ ?_⟩
      have hdx : dist z.1 z₀.1 < δ_x :=
        (le_max_left (dist z.1 z₀.1) (dist z.2 z₀.2)).trans_lt (hdz.trans_le (min_le_left _ _))
      have hdt : dist z.2 z₀.2 < δ_t :=
        (le_max_right (dist z.1 z₀.1) (dist z.2 z₀.2)).trans_lt (hdz.trans_le (min_le_right _ _))
      have hgrad_z0 : gradient (fun y ↦ u y z₀.2) z₀.1 = gradient u₀ z₀.1 := by
        have hfn : (fun y ↦ u y z₀.2) = v₀ := by ext y; simp [u, ← ht₀_zero]
        rw [hfn]
        exact gradient_hestenesExtend_eq_on_closure hn A hu₀_cont hu₀_diff hu₀_grad hz₀.1
      rw [hgrad_z0]
      rcases eq_or_lt_of_le (mem_Ici.mp hz.2) with htz_zero | htz_pos
      · have hfn : (fun y ↦ u y z.2) = v₀ := by ext y; simp [u, ← htz_zero]
        rw [hfn, gradient_hestenesExtend_eq_on_closure hn A hu₀_cont hu₀_diff hu₀_grad hz.1]
        exact (hδx hz.1 hdx).trans (by linarith)
      · have hfn : (fun y ↦ u y z.2) = neumannHeatSemigroup S u₀_L2 z.2 := by
          ext y; simp [u, htz_pos]
        rw [hfn, dist_eq_norm]
        have htz_le1 : z.2 ≤ 1 := by
          have hz_lt : z.2 < δ_t := by
            have := hdt; rw [← ht₀_zero, Real.dist_eq, sub_zero, abs_of_pos htz_pos] at this
            exact this
          exact hz_lt.le.trans (min_le_left _ _)
        have hsqrt_bd : C_w * Real.sqrt z.2 < ε / 4 := by
          have hz_lt : z.2 < (ε / (4 * (C_w + 1))) ^ 2 := by
            have := hdt; rw [← ht₀_zero, Real.dist_eq, sub_zero, abs_of_pos htz_pos] at this
            exact this.trans_le (min_le_right _ _)
          have hsq : Real.sqrt z.2 ≤ ε / (4 * (C_w + 1)) := by
            calc Real.sqrt z.2 ≤ Real.sqrt ((ε / (4 * (C_w + 1))) ^ 2) := Real.sqrt_le_sqrt hz_lt.le
              _ = ε / (4 * (C_w + 1)) := Real.sqrt_sq (div_nonneg hε.le (by positivity))
          calc C_w * Real.sqrt z.2 ≤ C_w * (ε / (4 * (C_w + 1))) :=
                mul_le_mul_of_nonneg_left hsq hCw_nn
            _ < (C_w + 1) * (ε / (4 * (C_w + 1))) :=
                mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))
            _ = ε / 4 := by field_simp [show C_w + 1 ≠ 0 by positivity]
        -- Linearity of the semigroup on `u₀_L2 = (u₀_L2 - w_L2) + w_L2`.
        have hgrad_split : gradient (neumannHeatSemigroup S u₀_L2 z.2) z.1 =
            gradient (neumannHeatSemigroup S (u₀_L2 - w_L2) z.2) z.1 +
              gradient (neumannHeatSemigroup S w_L2 z.2) z.1 := by
          have hsem_eq : neumannHeatSemigroup S u₀_L2 z.2 =
              neumannHeatSemigroup S (u₀_L2 - w_L2) z.2 + neumannHeatSemigroup S w_L2 z.2 := by
            ext y
            rw [Pi.add_apply, ← neumannHeatSemigroup_add S (u₀_L2 - w_L2) w_L2 htz_pos y,
              sub_add_cancel]
          have hd1 := ((contDiff_neumannHeatSemigroup_space S (u₀_L2 - w_L2)
            htz_pos).differentiable (by simp) z.1).hasFDerivAt
          have hd2 := ((contDiff_neumannHeatSemigroup_space S w_L2
            htz_pos).differentiable (by simp) z.1).hasFDerivAt
          have hm : gradient (neumannHeatSemigroup S u₀_L2 z.2) z.1 =
              (InnerProductSpace.toDual ℝ _).symm
                (fderiv ℝ (neumannHeatSemigroup S u₀_L2 z.2) z.1) := rfl
          rw [hm, hsem_eq, (hd1.add hd2).fderiv, map_add]
          rfl
        -- Apply uniform `L^∞` gradient stability to the globally `C¹` difference `v₀ - w`.
        have hv₀_cd : ContDiff ℝ 1 v₀ := contDiff_hestenesExtend hn A hu₀_cont hu₀_diff hu₀_grad
        have hdiff_cd : ContDiff ℝ 1 (v₀ - w) := hv₀_cd.sub (hw_cd.of_le (by simp))
        have hdiff_grad_eq : ∀ y : EuclideanSpace ℝ (Fin n),
            gradient (v₀ - w) y = gradient v₀ y - gradient w y := fun y ↦ by
          have hm : gradient (v₀ - w) y =
              (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (v₀ - w) y) := rfl
          have hd1 := (hv₀_cd.differentiable (by simp) y).hasFDerivAt
          have hd2 := (hw_cd.differentiable (by simp) y).hasFDerivAt
          rw [hm, (hd1.sub hd2).fderiv, map_sub]; rfl
        have hdiff_grad_bd : ∀ y ∈ closure SΩ, ‖gradient (v₀ - w) y‖ ≤ η := fun y hy ↦ by
          rw [hdiff_grad_eq y,
            gradient_hestenesExtend_eq_on_closure hn A hu₀_cont hu₀_diff hu₀_grad hy, norm_sub_rev]
          exact hw_close y hy
        have hdiff_ae : ((u₀_L2 - w_L2 : Lp ℝ 2 μ) : _ → ℝ) =ᵐ[μ] (v₀ - w) := by
          filter_upwards [Lp.coeFn_sub u₀_L2 w_L2, hu₀_mem2.coeFn_toLp, hw_mem2.coeFn_toLp,
            ae_restrict_mem Ω.isOpen.measurableSet] with y hsub h1 h2 hyΩ
          rw [hsub, Pi.sub_apply, h1, h2, Pi.sub_apply]
          dsimp only [v₀]
          rw [hestenesExtend_eq_on_closure hn A u₀ (subset_closure hyΩ)]
        have hstab_bd : ‖gradient (neumannHeatSemigroup S (u₀_L2 - w_L2) z.2) z.1‖ ≤ C_0 * η :=
          hstab hη.le hdiff_cd.continuous.continuousOn
            (hdiff_cd.differentiable (by simp)).differentiableOn
            ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
              (hdiff_cd.continuous_fderiv (by simp))).continuousOn
            hdiff_grad_bd hdiff_ae htz_pos htz_le1 z.1 hz.1
        have hrate_bd : ‖gradient (neumannHeatSemigroup S w_L2 z.2) z.1 - gradient w z.1‖ ≤
            C_w * Real.sqrt z.2 := hw_rate htz_pos htz_le1 z.1 hz.1
        have hclose_bd : ‖gradient w z.1 - gradient u₀ z.1‖ ≤ η := hw_close z.1 hz.1
        have hcont_bd : ‖gradient u₀ z.1 - gradient u₀ z₀.1‖ < ε / 4 := by
          simpa [dist_eq_norm] using hδx hz.1 hdx
        have hsum_eq :
            gradient (neumannHeatSemigroup S u₀_L2 z.2) z.1 - gradient u₀ z₀.1 =
              gradient (neumannHeatSemigroup S (u₀_L2 - w_L2) z.2) z.1 +
                (gradient (neumannHeatSemigroup S w_L2 z.2) z.1 - gradient w z.1) +
                (gradient w z.1 - gradient u₀ z.1) +
                (gradient u₀ z.1 - gradient u₀ z₀.1) := by
          rw [hgrad_split]; abel
        have htri : ‖gradient (neumannHeatSemigroup S u₀_L2 z.2) z.1 - gradient u₀ z₀.1‖ ≤
            ‖gradient (neumannHeatSemigroup S (u₀_L2 - w_L2) z.2) z.1‖ +
            ‖gradient (neumannHeatSemigroup S w_L2 z.2) z.1 - gradient w z.1‖ +
            ‖gradient w z.1 - gradient u₀ z.1‖ +
            ‖gradient u₀ z.1 - gradient u₀ z₀.1‖ := by
          rw [hsum_eq]
          have h1 := norm_add_le
            (gradient (neumannHeatSemigroup S (u₀_L2 - w_L2) z.2) z.1 +
              (gradient (neumannHeatSemigroup S w_L2 z.2) z.1 - gradient w z.1) +
              (gradient w z.1 - gradient u₀ z.1))
            (gradient u₀ z.1 - gradient u₀ z₀.1)
          have h2 := norm_add_le
            (gradient (neumannHeatSemigroup S (u₀_L2 - w_L2) z.2) z.1 +
              (gradient (neumannHeatSemigroup S w_L2 z.2) z.1 - gradient w z.1))
            (gradient w z.1 - gradient u₀ z.1)
          have h3 := norm_add_le
            (gradient (neumannHeatSemigroup S (u₀_L2 - w_L2) z.2) z.1)
            (gradient (neumannHeatSemigroup S w_L2 z.2) z.1 - gradient w z.1)
          linarith
        have hC0η : C_0 * η + η = ε / 4 := by
          dsimp only [η]; field_simp [show C_0 + 1 ≠ 0 by positivity]
        linarith
    · -- Continuity at `(x₀, t₀)` with `t₀ > 0`.
      have hcd := contDiffAt_gradient_neumannHeatSemigroup_uncurry S u₀_L2 ht₀_pos z₀.1
      have hcont : ContinuousAt
          (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ u y z.2) z.1) z₀ := by
        refine hcd.continuousAt.congr ?_
        have hmem : Set.univ ×ˢ Ioi (0 : ℝ) ∈ 𝓝 z₀ :=
          (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, ht₀_pos⟩
        filter_upwards [hmem] with z hz
        have hfn : (fun y ↦ u y z.2) = neumannHeatSemigroup S u₀_L2 z.2 := by
          ext y; simp [u, mem_Ioi.mp hz.2]
        rw [hfn]
      exact hcont.continuousWithinAt
  · intro q p _ _ _ t ht u₀_Lq hu₀_Lq
    have hfun : (fun y ↦ u y t) = neumannHeatSemigroup S u₀_L2 t := by
      ext y; simp [u, ht]
    have hae_eq : (u₀_Lq : _ → ℝ) =ᵐ[μ] (u₀_L2 : _ → ℝ) :=
      hu₀_Lq.trans hu₀_mem2.coeFn_toLp.symm
    refine ⟨?_, ?_⟩
    · simpa only [hfun] using neumannHeatOp_ae_eq_semigroup S q p ht hae_eq
    · simpa only [hfun] using neumannGradHeatOp_ae_eq_gradient_semigroup S q p ht hae_eq

end ClassicalInitialTrace

end TauCeti.PDE

end
