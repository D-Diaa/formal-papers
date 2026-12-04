/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CompressibleNavierStokes.BreschDesjardins

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PaperLib.Analysis.PDE.CompressibleNavierStokes.CauchyProblem
import PaperLib.Analysis.PDE.CompressibleNavierStokes.GlobalRegularity

/-!
# Symmetries, Base-Case Solutions, and Hypothesis Sharpness for Compressible Navier–Stokes

This module establishes (under standard Lean axioms) invariance symmetries, non-constant
Kang–Vasseur-regime base-case solutions, and unconditional sharpness counterexamples for the
one-dimensional barotropic compressible Navier–Stokes Cauchy problem in Lagrangian mass
coordinates.

We prove spatial reflection invariance $(v, u) \mapsto ((t, x) \mapsto v(t, -x), (t, x) \mapsto
-u(t, -x))$ and Galilean velocity-shift invariance $(v, u) \mapsto (v, u + c)$ for the physical
PDE, admissible initial data, and global smooth positive Cauchy solutions; derive rightward
viscous $2$-shock solutions and concrete Kang–Vasseur-regime base cases at $(\gamma, \alpha, \nu) =
(2, 1, 1)$ and $(2, 2, 1)$ certifying the Bresch–Desjardins PDE and strictly positive finite
relative mechanical entropy; and establish unconditional sharpness counterexamples for $1 < \gamma$
(pressureless cavitation at $\gamma = 0$ for all $\alpha, \nu$), $0 < \nu$ (Lax 1964 inviscid shock
formation at $\nu = 0$ for all $\gamma > 1, \alpha$), vacuum avoidance, and end-state compatibility.

## Main results

* `PaperLib.CompressibleNavierStokes.satisfiesLagrangianNavierStokes_reflect`,
  `PaperLib.CompressibleNavierStokes.isAdmissibleLagrangianNSInitialData_reflect`,
  `PaperLib.CompressibleNavierStokes.isGlobalSmoothLagrangianNSSolution_reflect`,
  `PaperLib.CompressibleNavierStokes.hasGlobalSmoothLagrangianNSSolutionAt_reflect`:
  spatial reflection symmetry of the PDE, admissible data, and global smooth Cauchy solutions.
* `PaperLib.CompressibleNavierStokes.satisfiesLagrangianNavierStokes_add_const_velocity`,
  `PaperLib.CompressibleNavierStokes.isAdmissibleLagrangianNSInitialData_add_const_velocity`,
  `PaperLib.CompressibleNavierStokes.isGlobalSmoothLagrangianNSSolution_add_const_velocity`,
  `PaperLib.CompressibleNavierStokes.hasGlobalSmoothLagrangianNSSolutionAt_add_const_velocity`:
  Galilean velocity-shift symmetry of the PDE, admissible data, and global smooth Cauchy solutions.
* `PaperLib.CompressibleNavierStokes.exists_nonconst_viscousShock2_hasGlobalSmoothSolutionAt`,
  `PaperLib.CompressibleNavierStokes.exists_nonconst_shallowWater_baseCase`,
  `PaperLib.CompressibleNavierStokes.exists_nonconst_upperBoundary_baseCase`:
  rightward viscous $2$-shock solutions and concrete Kang–Vasseur-regime base-case solutions at
  $(2, 1, 1)$ and $(2, 2, 1)$.
* `PaperLib.CompressibleNavierStokes.not_lagrangianNSGlobalRegularityAt_gamma_zero`,
  `PaperLib.CompressibleNavierStokes.not_lagrangianNSGlobalRegularityAt_zero_one_one`:
  pressureless cavitation obstruction at $\gamma = 0$ for arbitrary $\alpha, \nu \in \mathbb{R}$.
* `PaperLib.CompressibleNavierStokes.not_lagrangianNSGlobalRegularityAt_inviscid`,
  `PaperLib.CompressibleNavierStokes.not_lagrangianNSGlobalRegularityAt_two_one_zero`:
  Lax finite-time inviscid shock-formation obstruction at $\nu = 0$ for all $\gamma > 1$.
* `PaperLib.CompressibleNavierStokes.not_hasGlobalSmoothLagrangianNSSolutionAt_of_nonpos`,
  `PaperLib.CompressibleNavierStokes.not_isAdmissibleLagrangianNSInitialData_const_of_ne`:
  sharpness of initial non-vacuum positivity and asymptotic end-state compatibility.

## References

* P. D. Lax, *Development of singularities of solutions of nonlinear hyperbolic partial
  differential equations*, J. Math. Phys. **5** (1964), 611–613, `doi:10.1063/1.1704154`.
* A. V. Kazhikhov and V. V. Shelukhin, *Unique global solution with respect to time of
  initial-boundary value problems for one-dimensional equations of a viscous gas*, J. Appl. Math.
  Mech. **41** (1977), 273–282, `doi:10.1016/0021-8928(77)90011-9`.
* J. Smoller, *Shock Waves and Reaction–Diffusion Equations*, Springer-Verlag, New York, 1983,
  `doi:10.1007/978-1-4684-0152-3`.
* P.-L. Lions, *Mathematical Topics in Fluid Mechanics, Vol. 2: Compressible Models*, Oxford
  University Press, Oxford, 1998.
* D. Hoff and J. Smoller, *Non-formation of vacuum states for compressible Navier–Stokes
  equations*, Comm. Math. Phys. **216** (2001), 255–276, `doi:10.1007/s002200000322`.
* C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, Springer-Verlag, Berlin,
  2009, `doi:10.1007/978-3-642-04048-1`.
-/

public section

open CompressibleNavierStokes

namespace PaperLib.CompressibleNavierStokes

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff ENNReal NNReal

section SymmetriesAndBaseCases

private lemma eLpNorm_comp_neg_restrict_eq {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hpre : ∀ x : ℝ, x ∈ A ↔ -x ∈ B) (g : ℝ → ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ g (-x)) p (volume.restrict A) = eLpNorm g p (volume.restrict B) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hA.nullMeasurableSet,
    ← eLpNorm_indicator_eq_eLpNorm_restrict hB.nullMeasurableSet]
  have hneg1 : (-1 : ℝ) ≠ 0 := by norm_num
  have hind : A.indicator (fun x ↦ g (-x)) =
      (B.indicator g) ∘ (Homeomorph.mulLeft₀ (-1 : ℝ) hneg1) := by
    ext x
    simp only [Function.comp_apply, Homeomorph.coe_mulLeft₀, neg_one_mul]
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hpre x).mp hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hpre x).mpr hx)]
  rw [hind, ← (Homeomorph.mulLeft₀ (-1 : ℝ) hneg1).measurableEmbedding.eLpNorm_map_measure,
    Homeomorph.coe_mulLeft₀, Real.map_volume_mul_left hneg1]
  simp

private lemma memLp_comp_neg_restrict {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hpre : ∀ x : ℝ, x ∈ A ↔ -x ∈ B) {g : ℝ → ℝ} {p : ℝ≥0∞}
    (hg : MemLp g p (volume.restrict B)) :
    MemLp (fun x ↦ g (-x)) p (volume.restrict A) := by
  rw [memLp_iff, eLpNorm_comp_neg_restrict_eq hA hB hpre g p]
  exact hg

private lemma mem_Iic_iff_neg_mem_Ici (x : ℝ) : x ∈ Iic (0 : ℝ) ↔ -x ∈ Ici (0 : ℝ) := by
  simp only [mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith

private lemma mem_Ici_iff_neg_mem_Iic (x : ℝ) : x ∈ Ici (0 : ℝ) ↔ -x ∈ Iic (0 : ℝ) := by
  simp only [mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith

private lemma matchesHalfLineLp_reflect {p : ℝ≥0∞} {a_minus a_plus : ℝ} {f : ℝ → ℝ}
    (hf : MatchesHalfLineLp p a_minus a_plus f) :
    MatchesHalfLineLp p a_plus a_minus (fun x ↦ f (-x)) := by
  rw [matchesHalfLineLp_iff] at hf ⊢
  exact ⟨memLp_comp_neg_restrict measurableSet_Iic measurableSet_Ici mem_Iic_iff_neg_mem_Ici hf.2,
    memLp_comp_neg_restrict measurableSet_Ici measurableSet_Iic mem_Ici_iff_neg_mem_Iic hf.1⟩

private lemma matchesHalfLineLp_neg_reflect {p : ℝ≥0∞} {a_minus a_plus : ℝ} {f : ℝ → ℝ}
    (hf : MatchesHalfLineLp p a_minus a_plus f) :
    MatchesHalfLineLp p (-a_plus) (-a_minus) (fun x ↦ -f (-x)) := by
  have href := matchesHalfLineLp_reflect hf
  rw [matchesHalfLineLp_iff] at href ⊢
  have heq (a : ℝ) : (fun x ↦ -f (-x) - -a) = -(fun x ↦ f (-x) - a) := by
    ext x; simp only [Pi.neg_apply]; ring
  rw [heq a_plus, heq a_minus]
  exact ⟨href.1.neg, href.2.neg⟩

private lemma iteratedDeriv_comp_neg {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    iteratedDeriv k (fun x ↦ f (-x)) = fun x ↦ (-1 : ℝ) ^ k * iteratedDeriv k f (-x) := by
  have heq : (fun x ↦ f (-x)) = fun x ↦ f ((-1 : ℝ) * x) := by ext x; simp
  rw [heq, iteratedDeriv_comp_const_mul (hf.of_le (by simp)) (-1 : ℝ)]
  ext x; simp

private lemma iteratedDeriv_neg_comp_neg {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    iteratedDeriv k (fun x ↦ -f (-x)) = fun x ↦ -((-1 : ℝ) ^ k * iteratedDeriv k f (-x)) := by
  have heq : (fun x ↦ -f (-x)) = -(fun y ↦ f (-y)) := rfl
  ext x
  rw [heq, iteratedDeriv_neg, iteratedDeriv_comp_neg hf k]

/-- Spatial reflection symmetry of the physical Lagrangian Navier–Stokes system: if $(v, u)$ solves
the system at $(\gamma, \alpha, \nu)$, then $((t, x) \mapsto v(t, -x), (t, x) \mapsto -u(t, -x))$
also solves it at $(\gamma, \alpha, \nu)$. -/
theorem satisfiesLagrangianNavierStokes_reflect {γ α ν : ℝ} {v u : ℝ × ℝ → ℝ}
    (hpde : SatisfiesLagrangianNavierStokes γ α ν v u) :
    SatisfiesLagrangianNavierStokes γ α ν
      (fun p ↦ v (p.1, -p.2)) (fun p ↦ -u (p.1, -p.2)) := by
  rw [satisfiesLagrangianNavierStokes_iff] at hpde ⊢
  rcases hpde with ⟨hv, hu, hv_pos, hmass, hmom⟩
  let refl : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, -p.2)
  have hrefl_cd : ContDiff ℝ ∞ refl := contDiff_fst.prodMk contDiff_snd.neg
  have hmaps : MapsTo refl upperHalfPlane upperHalfPlane := fun _ hp ↦ hp
  have hdu_eq (t x : ℝ) : deriv (fun z ↦ -u (t, -z)) x = deriv (fun z ↦ u (t, z)) (-x) := by
    rw [show deriv (fun z ↦ -u (t, -z)) x = -deriv (fun z ↦ u (t, -z)) x from deriv.neg,
      deriv_comp_neg (fun z ↦ u (t, z)) x, neg_neg]
  refine ⟨hv.comp hrefl_cd.contDiffOn hmaps, (hu.comp hrefl_cd.contDiffOn hmaps).neg,
    fun p hp ↦ hv_pos (refl p) (hmaps hp),
    fun p hp ↦ by rw [hdu_eq p.1 p.2]; exact hmass (refl p) (hmaps hp), fun p hp ↦ ?_⟩
  have hdt : deriv (fun t ↦ -u (t, -p.2)) p.1 = -deriv (fun t ↦ u (t, -p.2)) p.1 := deriv.neg
  have hdp : deriv (fun x ↦ polytropicPressure γ (v (p.1, -x))) p.2 =
      -deriv (fun y ↦ polytropicPressure γ (v (p.1, y))) (-p.2) :=
    deriv_comp_neg (fun y ↦ polytropicPressure γ (v (p.1, y))) p.2
  have hdv : deriv (fun x ↦ (polytropicViscosity γ α (v (p.1, -x)) / v (p.1, -x)) *
        deriv (fun z ↦ -u (p.1, -z)) x) p.2 =
      -deriv (fun y ↦ (polytropicViscosity γ α (v (p.1, y)) / v (p.1, y)) *
        deriv (fun z ↦ u (p.1, z)) y) (-p.2) := by
    simp_rw [hdu_eq p.1]
    exact deriv_comp_neg (fun y ↦ (polytropicViscosity γ α (v (p.1, y)) / v (p.1, y)) *
      deriv (fun z ↦ u (p.1, z)) y) p.2
  rw [hdt, hdp, hdv]
  linear_combination -hmom (refl p) (hmaps hp)

/-- Spatial reflection symmetry of admissible smooth non-vacuum initial data, mapping asymptotic
end states $((v_-, u_-), (v_+, u_+))$ to $((v_+, -u_+), (v_-, -u_-))$. -/
theorem isAdmissibleLagrangianNSInitialData_reflect {v_minus u_minus v_plus u_plus : ℝ}
    {v₀ u₀ : ℝ → ℝ}
    (hadm : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) :
    IsAdmissibleLagrangianNSInitialData v_plus (-u_plus) v_minus (-u_minus)
      (fun x ↦ v₀ (-x)) (fun x ↦ -u₀ (-x)) := by
  rw [isAdmissibleLagrangianNSInitialData_iff] at hadm ⊢
  rcases hadm with ⟨hv_m, hv_p, hv₀_cd, hu₀_cd, ⟨c₀, hc₀, C₀, hC₀, hbd⟩, hv_hl, hu_hl, hderiv⟩
  refine ⟨hv_p, hv_m, hv₀_cd.comp contDiff_neg, (hu₀_cd.comp contDiff_neg).neg,
    ⟨c₀, hc₀, C₀, hC₀, fun x ↦ hbd (-x)⟩,
    matchesHalfLineLp_reflect hv_hl, matchesHalfLineLp_neg_reflect hu_hl, fun k hk ↦ ?_⟩
  obtain ⟨hv2, hvtop, hu2, hutop⟩ := hderiv k hk
  have hflip : ∀ {g : ℝ → ℝ} {p : ℝ≥0∞}, MemLp g p volume →
      MemLp (fun x ↦ (-1 : ℝ) ^ k * g (-x)) p volume := by
    intro g p hg
    have hg_neg : MemLp (fun x ↦ g (-x)) p volume := by
      simpa using memLp_comp_neg_restrict MeasurableSet.univ MeasurableSet.univ
        (fun _ ↦ Iff.rfl) (hg.restrict univ)
    exact hg_neg.const_mul _
  rw [iteratedDeriv_comp_neg hv₀_cd k, iteratedDeriv_neg_comp_neg hu₀_cd k]
  exact ⟨hflip hv2, hflip hvtop, (hflip hu2).neg, (hflip hutop).neg⟩

/-- Spatial reflection symmetry of global smooth positive Cauchy solutions on
$\overline{\mathbb{R}_+^2}$. -/
theorem isGlobalSmoothLagrangianNSSolution_reflect
    {γ α ν v_minus u_minus v_plus u_plus : ℝ} {v₀ u₀ : ℝ → ℝ} {v u : ℝ × ℝ → ℝ}
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u) :
    IsGlobalSmoothLagrangianNSSolution γ α ν v_plus (-u_plus) v_minus (-u_minus)
      (fun x ↦ v₀ (-x)) (fun x ↦ -u₀ (-x))
      (fun p ↦ v (p.1, -p.2)) (fun p ↦ -u (p.1, -p.2)) := by
  rw [isGlobalSmoothLagrangianNSSolution_iff] at hsol ⊢
  rcases hsol with ⟨hv_sm, hu_sm, hpde, hv0, hu0, hslab, hl2, hderiv⟩
  let refl : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, -p.2)
  have hrefl_cd : ContDiff ℝ ∞ refl := contDiff_fst.prodMk contDiff_snd.neg
  have hmaps_cl : MapsTo refl closedUpperHalfPlane closedUpperHalfPlane := fun _ hp ↦ hp
  refine ⟨hv_sm.comp hrefl_cd.contDiffOn hmaps_cl, (hu_sm.comp hrefl_cd.contDiffOn hmaps_cl).neg,
    satisfiesLagrangianNavierStokes_reflect hpde,
    fun x ↦ hv0 (-x), fun x ↦ by rw [hu0 (-x)],
    fun T hT ↦ ?_, fun T hT ↦ ?_, fun T hT k hk ↦ ?_⟩
  · obtain ⟨c_T, hc_T, C_T, hC_T, hbd⟩ := hslab T hT
    exact ⟨c_T, hc_T, C_T, hC_T, fun t ht x ↦ by
      obtain ⟨h1, h2, h3⟩ := hbd t ht (-x); exact ⟨h1, h2, by rwa [abs_neg]⟩⟩
  · obtain ⟨M_T, hM_T, hbd⟩ := hl2 T hT
    refine ⟨M_T, hM_T, fun t ht ↦ ?_⟩
    obtain ⟨hvm, hvln, hvrn, hum, huln, hurn⟩ := hbd t ht
    have hneg_eq (a : ℝ) : (fun x ↦ -u (t, -x) - -a) = -(fun x ↦ u (t, -x) - a) := by
      ext x; simp only [Pi.neg_apply]; ring
    refine ⟨matchesHalfLineLp_reflect hvm, ?_, ?_, matchesHalfLineLp_neg_reflect hum, ?_, ?_⟩
    · rwa [eLpNorm_comp_neg_restrict_eq measurableSet_Iic measurableSet_Ici
        mem_Iic_iff_neg_mem_Ici (fun y ↦ v (t, y) - v_plus) 2]
    · rwa [eLpNorm_comp_neg_restrict_eq measurableSet_Ici measurableSet_Iic
        mem_Ici_iff_neg_mem_Iic (fun y ↦ v (t, y) - v_minus) 2]
    · rw [hneg_eq u_plus, eLpNorm_neg, eLpNorm_comp_neg_restrict_eq measurableSet_Iic
        measurableSet_Ici mem_Iic_iff_neg_mem_Ici (fun y ↦ u (t, y) - u_plus) 2]; exact hurn
    · rw [hneg_eq u_minus, eLpNorm_neg, eLpNorm_comp_neg_restrict_eq measurableSet_Ici
        measurableSet_Iic mem_Ici_iff_neg_mem_Iic (fun y ↦ u (t, y) - u_minus) 2]; exact huln
  · obtain ⟨M_Tk, hM_Tk, hdk⟩ := hderiv T hT k hk
    refine ⟨M_Tk, hM_Tk, fun t ht ↦ ?_⟩
    obtain ⟨_, hv2n, hvsup, _, hu2n, husup⟩ := hdk t ht
    rw [iteratedDeriv_comp_neg (contDiff_snd_slice_closedUpperHalfPlane hv_sm ht.1) k,
      iteratedDeriv_neg_comp_neg (contDiff_snd_slice_closedUpperHalfPlane hu_sm ht.1) k]
    have hnorm_flip {g : ℝ → ℝ} :
        eLpNorm (fun x ↦ (-1 : ℝ) ^ k * g (-x)) 2 volume = eLpNorm g 2 volume := by
      have hsmul : (fun x ↦ (-1 : ℝ) ^ k * g (-x)) = ((-1 : ℝ) ^ k) • (fun x ↦ g (-x)) := rfl
      rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_pow, abs_neg, abs_one,
        one_pow, ENNReal.ofReal_one, one_mul]
      simpa using eLpNorm_comp_neg_restrict_eq MeasurableSet.univ MeasurableSet.univ
        (fun _ ↦ Iff.rfl) g 2
    have hsup_flip {g : ℝ → ℝ} (hsup : ∀ x : ℝ, |g x| ≤ M_Tk) (x : ℝ) :
        |(-1 : ℝ) ^ k * g (-x)| ≤ M_Tk := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hsup (-x)
    have hv_n : eLpNorm (fun x ↦ (-1 : ℝ) ^ k * iteratedDeriv k (fun y ↦ v (t, y)) (-x))
        2 volume ≤ ENNReal.ofReal M_Tk := hnorm_flip.trans_le hv2n
    have hu_n : eLpNorm (fun x ↦ -((-1 : ℝ) ^ k * iteratedDeriv k (fun y ↦ u (t, y)) (-x)))
        2 volume ≤ ENNReal.ofReal M_Tk := by
      rw [show (fun x ↦ -((-1 : ℝ) ^ k * iteratedDeriv k (fun y ↦ u (t, y)) (-x))) =
          -(fun x ↦ (-1 : ℝ) ^ k * iteratedDeriv k (fun y ↦ u (t, y)) (-x)) from rfl, eLpNorm_neg]
      exact hnorm_flip.trans_le hu2n
    exact ⟨lt_of_le_of_lt hv_n ENNReal.ofReal_lt_top, hv_n, hsup_flip hvsup,
      lt_of_le_of_lt hu_n ENNReal.ofReal_lt_top, hu_n,
      fun x ↦ by rw [abs_neg]; exact hsup_flip husup x⟩

/-- Spatial reflection symmetry of Cauchy solvability `HasGlobalSmoothLagrangianNSSolutionAt`. -/
theorem hasGlobalSmoothLagrangianNSSolutionAt_reflect
    {γ α ν v_minus u_minus v_plus u_plus : ℝ} {v₀ u₀ : ℝ → ℝ}
    (hsol : HasGlobalSmoothLagrangianNSSolutionAt γ α ν v_minus u_minus v_plus u_plus v₀ u₀) :
    HasGlobalSmoothLagrangianNSSolutionAt γ α ν v_plus (-u_plus) v_minus (-u_minus)
      (fun x ↦ v₀ (-x)) (fun x ↦ -u₀ (-x)) := by
  obtain ⟨v, u, hvu⟩ := (hasGlobalSmoothLagrangianNSSolutionAt_iff _ _ _ _ _ _ _ _ _).mp hsol
  exact (hasGlobalSmoothLagrangianNSSolutionAt_iff _ _ _ _ _ _ _ _ _).mpr
    ⟨_, _, isGlobalSmoothLagrangianNSSolution_reflect hvu⟩

private lemma iteratedDeriv_add_const {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {k : ℕ} (hk : 1 ≤ k)
    (c : ℝ) :
    iteratedDeriv k (fun x ↦ f x + c) = iteratedDeriv k f := by
  ext x
  rw [iteratedDeriv_fun_add (hf.of_le (by simp)).contDiffAt contDiffAt_const,
    iteratedDeriv_const]
  simp only [Nat.ne_zero_of_lt hk, ite_false, add_zero]

/-- Galilean velocity-shift symmetry of the physical Lagrangian Navier–Stokes system: adding a
constant velocity $c \in \mathbb{R}$ preserves `SatisfiesLagrangianNavierStokes γ α ν`. -/
theorem satisfiesLagrangianNavierStokes_add_const_velocity {γ α ν : ℝ} {v u : ℝ × ℝ → ℝ}
    (hpde : SatisfiesLagrangianNavierStokes γ α ν v u) (c : ℝ) :
    SatisfiesLagrangianNavierStokes γ α ν v (fun p ↦ u p + c) := by
  rw [satisfiesLagrangianNavierStokes_iff] at hpde ⊢
  rcases hpde with ⟨hv, hu, hv_pos, hmass, hmom⟩
  refine ⟨hv, hu.add contDiffOn_const, hv_pos, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · simpa only [deriv_add_const] using hmass p hp
  · simpa only [deriv_add_const] using hmom p hp

/-- Galilean velocity-shift symmetry of admissible smooth non-vacuum initial data: shifting $u_0$
by $c \in \mathbb{R}$ shifts $(u_-, u_+)$ to $(u_- + c, u_+ + c)$. -/
theorem isAdmissibleLagrangianNSInitialData_add_const_velocity
    {v_minus u_minus v_plus u_plus : ℝ} {v₀ u₀ : ℝ → ℝ}
    (hadm : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) (c : ℝ) :
    IsAdmissibleLagrangianNSInitialData v_minus (u_minus + c) v_plus (u_plus + c)
      v₀ (fun x ↦ u₀ x + c) := by
  rw [isAdmissibleLagrangianNSInitialData_iff] at hadm ⊢
  rcases hadm with ⟨hv_m, hv_p, hv₀_cd, hu₀_cd, hbd, hv_hl, hu_hl, hderiv⟩
  have hu_hl' : MatchesHalfLineLp 2 (u_minus + c) (u_plus + c) (fun x ↦ u₀ x + c) := by
    rw [matchesHalfLineLp_iff] at hu_hl ⊢
    simpa only [add_sub_add_right_eq_sub] using hu_hl
  refine ⟨hv_m, hv_p, hv₀_cd, hu₀_cd.add contDiff_const, hbd, hv_hl, hu_hl', fun k hk ↦ ?_⟩
  rw [iteratedDeriv_add_const hu₀_cd hk c]
  exact hderiv k hk

/-- Galilean velocity-shift symmetry of global smooth positive Cauchy solutions on
$\overline{\mathbb{R}_+^2}$. -/
theorem isGlobalSmoothLagrangianNSSolution_add_const_velocity
    {γ α ν v_minus u_minus v_plus u_plus : ℝ} {v₀ u₀ : ℝ → ℝ} {v u : ℝ × ℝ → ℝ}
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u)
    (c : ℝ) :
    IsGlobalSmoothLagrangianNSSolution γ α ν v_minus (u_minus + c) v_plus (u_plus + c)
      v₀ (fun x ↦ u₀ x + c) v (fun p ↦ u p + c) := by
  rw [isGlobalSmoothLagrangianNSSolution_iff] at hsol ⊢
  rcases hsol with ⟨hv_sm, hu_sm, hpde, hv0, hu0, hslab, hl2, hderiv⟩
  refine ⟨hv_sm, hu_sm.add contDiffOn_const,
    satisfiesLagrangianNavierStokes_add_const_velocity hpde c, hv0, fun x ↦ by rw [hu0 x],
    fun T hT ↦ ?_, fun T hT ↦ ?_, fun T hT k hk ↦ ?_⟩
  · obtain ⟨c_T, hc_T, C_T, hC_T, hbd⟩ := hslab T hT
    refine ⟨c_T, hc_T, C_T + |c|, by linarith [abs_nonneg c], fun t ht x ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hbd t ht x
    exact ⟨h1, by linarith [abs_nonneg c], (abs_add_le _ _).trans (by linarith)⟩
  · obtain ⟨M_T, hM_T, hbd⟩ := hl2 T hT
    refine ⟨M_T, hM_T, fun t ht ↦ ?_⟩
    obtain ⟨hvm, hvln, hvrn, hum, huln, hurn⟩ := hbd t ht
    have hum' : MatchesHalfLineLp 2 (u_minus + c) (u_plus + c) (fun x ↦ u (t, x) + c) := by
      rw [matchesHalfLineLp_iff] at hum ⊢
      simpa only [add_sub_add_right_eq_sub] using hum
    exact ⟨hvm, hvln, hvrn, hum', by simpa only [add_sub_add_right_eq_sub] using huln,
      by simpa only [add_sub_add_right_eq_sub] using hurn⟩
  · obtain ⟨M_Tk, hM_Tk, hdk⟩ := hderiv T hT k hk
    refine ⟨M_Tk, hM_Tk, fun t ht ↦ ?_⟩
    rw [iteratedDeriv_add_const (contDiff_snd_slice_closedUpperHalfPlane hu_sm ht.1) hk c]
    exact hdk t ht

/-- Galilean velocity-shift symmetry of Cauchy solvability
`HasGlobalSmoothLagrangianNSSolutionAt`. -/
theorem hasGlobalSmoothLagrangianNSSolutionAt_add_const_velocity
    {γ α ν v_minus u_minus v_plus u_plus : ℝ} {v₀ u₀ : ℝ → ℝ}
    (hsol : HasGlobalSmoothLagrangianNSSolutionAt γ α ν v_minus u_minus v_plus u_plus v₀ u₀)
    (c : ℝ) :
    HasGlobalSmoothLagrangianNSSolutionAt γ α ν v_minus (u_minus + c) v_plus (u_plus + c)
      v₀ (fun x ↦ u₀ x + c) := by
  rw [hasGlobalSmoothLagrangianNSSolutionAt_iff] at hsol ⊢
  obtain ⟨v, u, hvu⟩ := hsol
  exact ⟨_, _, isGlobalSmoothLagrangianNSSolution_add_const_velocity hvu c⟩

/-- Non-constant viscous $2$-shock Cauchy witness across all $\gamma > 1, \alpha > 0$, and
$\nu > 0$: reflecting a compressive viscous $1$-shock yields smooth admissible data connecting
$0 < v_- < v_+$ together with a rightward-propagating global smooth positive travelling-wave
solution moving at speed $\sigma_2 = -\sigma_1 > 0$. -/
theorem exists_nonconst_viscousShock2_hasGlobalSmoothSolutionAt {γ α ν : ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hν : 0 < ν) :
    ∃ (v_minus u_minus v_plus u_plus σ₂ : ℝ) (v₀ u₀ : ℝ → ℝ) (v u : ℝ × ℝ → ℝ),
      0 < v_minus ∧ v_minus < v_plus ∧ 0 < σ₂ ∧ v₀ 0 ≠ v₀ ν ∧
      IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀ ∧
      IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u ∧
      (∀ t x : ℝ, v (t, x) = v₀ (x - σ₂ * t) ∧ u (t, x) = u₀ (x - σ₂ * t)) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hshock : IsOnLagrangianShockCurve1 γ 2 0 1 (lagrangianShockVelocity1 γ 2 0 1) :=
    (isOnLagrangianShockCurve1_iff γ 2 0 1 _).mpr ⟨hγ, zero_lt_one, one_lt_two, rfl⟩
  have hadm1 := isAdmissibleLagrangianNSInitialData_viscousShockWave hshock hα hν
  have hsol1 := isGlobalSmoothLagrangianNSSolution_viscousShockWave hshock hα hν
  refine ⟨1, -lagrangianShockVelocity1 γ 2 0 1, 2, -0, -lagrangianShockSpeed1 γ 2 1,
    fun x ↦ viscousShockWaveVolume γ α ν 2 1 (0, -x),
    fun x ↦ -viscousShockWaveVelocity γ α ν 2 0 1 (0, -x),
    fun p ↦ viscousShockWaveVolume γ α ν 2 1 (p.1, -p.2),
    fun p ↦ -viscousShockWaveVelocity γ α ν 2 0 1 (p.1, -p.2),
    zero_lt_one, one_lt_two, neg_pos.mpr (lagrangianShockSpeed1_neg hγ0 zero_lt_one one_lt_two),
    ?_, isAdmissibleLagrangianNSInitialData_reflect hadm1,
    isGlobalSmoothLagrangianNSSolution_reflect hsol1, fun t x ↦ ?_⟩
  · simp only [viscousShockWaveVolume_apply, mul_zero, sub_zero, neg_zero, zero_div,
      neg_div, div_self hν.ne']
    exact (strictAnti_viscousShockVolume hγ0 hα zero_lt_one one_lt_two
      (by norm_num : (-1 : ℝ) < 0)).ne
  · simp only [viscousShockWaveVolume_apply, viscousShockWaveVelocity_apply, mul_zero, sub_zero]
    have harg : (-x - lagrangianShockSpeed1 γ 2 1 * t) / ν =
        -(x - -lagrangianShockSpeed1 γ 2 1 * t) / ν := by ring
    rw [harg]
    exact ⟨rfl, rfl⟩

private lemma exists_nonconst_unitVisc_baseCase {α : ℝ} (hα : 0 < α) :
    ∃ (v₀ u₀ : ℝ → ℝ) (v u : ℝ × ℝ → ℝ),
      v₀ 0 ≠ v₀ 1 ∧
      IsAdmissibleLagrangianNSInitialData 2 0 1 (-Real.sqrt 3 / 2) v₀ u₀ ∧
      IsGlobalSmoothLagrangianNSSolution 2 α 1 2 0 1 (-Real.sqrt 3 / 2) v₀ u₀ v u ∧
      SatisfiesBDNavierStokes 2 α 1 v (bdEffectiveVelocity 2 α 1 v u) ∧
      ∀ t : ℝ, 0 ≤ t →
        Integrable (fun x ↦ relativeMechanicalEntropy 2 (v (t, x))
          (bdEffectiveVelocity 2 α 1 v u (t, x)) (v (t, x + 1))
          (bdEffectiveVelocity 2 α 1 v u (t, x + 1))) volume ∧
        0 < ∫ x : ℝ, relativeMechanicalEntropy 2 (v (t, x))
          (bdEffectiveVelocity 2 α 1 v u (t, x)) (v (t, x + 1))
          (bdEffectiveVelocity 2 α 1 v u (t, x + 1)) := by
  have hshock : IsOnLagrangianShockCurve1 2 2 0 1 (-Real.sqrt 3 / 2) :=
    isOnLagrangianShockCurve1_two_two_zero_one
  let v : ℝ × ℝ → ℝ := viscousShockWaveVolume 2 α 1 2 1
  let u : ℝ × ℝ → ℝ := viscousShockWaveVelocity 2 α 1 2 0 1
  let v₀ : ℝ → ℝ := fun x ↦ v (0, x)
  let u₀ : ℝ → ℝ := fun x ↦ u (0, x)
  have hadm := isAdmissibleLagrangianNSInitialData_viscousShockWave hshock hα zero_lt_one
  have hsol := isGlobalSmoothLagrangianNSSolution_viscousShockWave hshock hα zero_lt_one
  have hbd := satisfiesBDNavierStokes_of_isGlobalSmoothLagrangianNSSolution hsol two_ne_zero hα.ne'
  have hcd_h := contDiffOn_bdEffectiveVelocity_of_isGlobalSmoothLagrangianNSSolution
    hsol two_ne_zero hα.ne'
  have hs := (isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol
  refine ⟨v₀, u₀, v, u, ?_, hadm, hsol, hbd, fun t ht ↦ ?_⟩
  · simp only [v₀, v, viscousShockWaveVolume_apply, mul_zero, sub_zero, div_one]
    exact (strictAnti_viscousShockVolume zero_lt_two hα zero_lt_one one_lt_two zero_lt_one).ne'
  · have hv_mem : ∀ x : ℝ, v (t, x) ∈ Ioo (1 : ℝ) 2 := fun x ↦ by
      simpa only [v, viscousShockWaveVolume_apply] using
        viscousShockVolume_mem_Ioo zero_lt_two hα zero_lt_one one_lt_two _
    have hv_low : ∀ x : ℝ, (1 : ℝ) ≤ v (t, x + 1) := fun x ↦ (hv_mem (x + 1)).1.le
    have hv_bdd : ∀ x : ℝ, |v (t, x)| ≤ 2 := fun x ↦
      abs_le.mpr ⟨by linarith [(hv_mem x).1], (hv_mem x).2.le⟩
    have hv_cont : Continuous (fun x ↦ v (t, x)) :=
      (contDiff_snd_slice_closedUpperHalfPlane hs.1 ht).continuous
    have hh_cont : Continuous (fun x ↦ bdEffectiveVelocity 2 α 1 v u (t, x)) :=
      (contDiff_snd_slice_closedUpperHalfPlane hcd_h ht).continuous
    obtain ⟨_, _, hl2⟩ := hs.2.2.2.2.2.2.1 t ht
    have hv_hl : MatchesHalfLineLp 2 2 1 (fun x ↦ v (t, x)) := (hl2 t ⟨ht, le_rfl⟩).1
    have hh_hl : MatchesHalfLineLp 2 0 (-Real.sqrt 3 / 2)
        (fun x ↦ bdEffectiveVelocity 2 α 1 v u (t, x)) :=
      matchesHalfLineLp_two_bdEffectiveVelocity_of_isGlobalSmoothSolution hsol two_ne_zero hα.ne' ht
    obtain ⟨B_t, _, hB_t⟩ :=
      exists_abs_bdEffectiveVelocity_le_of_isGlobalSmoothSolution hsol two_ne_zero hα.ne' ht
    obtain ⟨_, _, hv_sh⟩ :=
      exists_eLpNorm_two_comp_sub_halfLine_le hv_hl hv_cont hv_bdd zero_le_one
    obtain ⟨_, _, hh_sh⟩ := exists_eLpNorm_two_comp_sub_halfLine_le hh_hl hh_cont
      (hB_t t ⟨ht, le_rfl⟩) zero_le_one
    have hv_shift : MatchesHalfLineLp 2 2 1 (fun x ↦ v (t, x + 1)) := by
      simpa only [sub_neg_eq_add] using (hv_sh (-1) (by norm_num)).1
    have hh_shift : MatchesHalfLineLp 2 0 (-Real.sqrt 3 / 2)
        (fun x ↦ bdEffectiveVelocity 2 α 1 v u (t, x + 1)) := by
      simpa only [sub_neg_eq_add] using (hh_sh (-1) (by norm_num)).1
    have hint := integrable_relativeMechanicalEntropy_of_isGlobalSmoothSolution hsol one_lt_two
      hα.ne' ht zero_lt_one hv_low hv_shift hh_shift
    let η : ℝ → ℝ := fun x ↦ relativeMechanicalEntropy 2 (v (t, x))
      (bdEffectiveVelocity 2 α 1 v u (t, x)) (v (t, x + 1))
      (bdEffectiveVelocity 2 α 1 v u (t, x + 1))
    have hη_pos : ∀ x : ℝ, 0 < η x := fun x ↦ by
      have hv_ne : v (t, x) ≠ v (t, x + 1) := by
        simp only [v, viscousShockWaveVolume_apply, div_one]
        exact (strictAnti_viscousShockVolume zero_lt_two hα zero_lt_one one_lt_two
          (by linarith : x - lagrangianShockSpeed1 2 2 1 * t <
            x + 1 - lagrangianShockSpeed1 2 2 1 * t)).ne'
      have hQ := relativePotential_pos_of_ne one_lt_two (zero_lt_one.trans (hv_mem x).1)
        (zero_lt_one.trans (hv_mem (x + 1)).1) hv_ne
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (sq_nonneg _)) hQ
    refine ⟨hint, ?_⟩
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ (hη_pos x).le) hint]
    have hsupp : Function.support η = univ := by
      ext x; simp [(hη_pos x).ne']
    rw [hsupp, Real.volume_univ]
    exact ENNReal.zero_lt_top

/-- Concrete Kang–Vasseur-regime shallow-water base case at $(\gamma, \alpha, \nu) = (2, 1, 1)$
certifying all five exponent/viscosity inequalities, a non-constant global smooth Cauchy solution
connecting $(2, 0)$ to $(1, -\sqrt{3}/2)$, its Bresch–Desjardins PDE, and strictly positive finite
relative mechanical entropy against its unit spatial translate for every $t \ge 0$. -/
theorem exists_nonconst_shallowWater_baseCase :
    (1 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 1 + 1 ∧ (0 : ℝ) < 1 ∧
      ∃ (v₀ u₀ : ℝ → ℝ) (v u : ℝ × ℝ → ℝ),
        v₀ 0 ≠ v₀ 1 ∧
        IsAdmissibleLagrangianNSInitialData 2 0 1 (-Real.sqrt 3 / 2) v₀ u₀ ∧
        IsGlobalSmoothLagrangianNSSolution 2 1 1 2 0 1 (-Real.sqrt 3 / 2) v₀ u₀ v u ∧
        SatisfiesBDNavierStokes 2 1 1 v (bdEffectiveVelocity 2 1 1 v u) ∧
        ∀ t : ℝ, 0 ≤ t →
          Integrable (fun x ↦ relativeMechanicalEntropy 2 (v (t, x))
            (bdEffectiveVelocity 2 1 1 v u (t, x)) (v (t, x + 1))
            (bdEffectiveVelocity 2 1 1 v u (t, x + 1))) volume ∧
          0 < ∫ x : ℝ, relativeMechanicalEntropy 2 (v (t, x))
            (bdEffectiveVelocity 2 1 1 v u (t, x)) (v (t, x + 1))
            (bdEffectiveVelocity 2 1 1 v u (t, x + 1)) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    exists_nonconst_unitVisc_baseCase zero_lt_one⟩

/-- Concrete Kang–Vasseur-regime upper-boundary base case at $(\gamma, \alpha, \nu) = (2, 2, 1)$
certifying all five exponent/viscosity inequalities, a non-constant global smooth Cauchy solution
connecting $(2, 0)$ to $(1, -\sqrt{3}/2)$, its Bresch–Desjardins PDE, and strictly positive finite
relative mechanical entropy against its unit spatial translate for every $t \ge 0$. -/
theorem exists_nonconst_upperBoundary_baseCase :
    (1 : ℝ) < 2 ∧ (0 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 2 + 1 ∧ (0 : ℝ) < 1 ∧
      ∃ (v₀ u₀ : ℝ → ℝ) (v u : ℝ × ℝ → ℝ),
        v₀ 0 ≠ v₀ 1 ∧
        IsAdmissibleLagrangianNSInitialData 2 0 1 (-Real.sqrt 3 / 2) v₀ u₀ ∧
        IsGlobalSmoothLagrangianNSSolution 2 2 1 2 0 1 (-Real.sqrt 3 / 2) v₀ u₀ v u ∧
        SatisfiesBDNavierStokes 2 2 1 v (bdEffectiveVelocity 2 2 1 v u) ∧
        ∀ t : ℝ, 0 ≤ t →
          Integrable (fun x ↦ relativeMechanicalEntropy 2 (v (t, x))
            (bdEffectiveVelocity 2 2 1 v u (t, x)) (v (t, x + 1))
            (bdEffectiveVelocity 2 2 1 v u (t, x + 1))) volume ∧
          0 < ∫ x : ℝ, relativeMechanicalEntropy 2 (v (t, x))
            (bdEffectiveVelocity 2 2 1 v u (t, x)) (v (t, x + 1))
            (bdEffectiveVelocity 2 2 1 v u (t, x + 1)) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    exists_nonconst_unitVisc_baseCase zero_lt_two⟩

end SymmetriesAndBaseCases

section GammaZeroCavitation

/-- Sharpness of $1 < \gamma$: at $\gamma = 0$, both the pressure gradient and the degenerate
viscosity $b_{0,\alpha}(v) = 0 \cdot v^{-\alpha} = 0$ vanish identically, so smooth compactly
supported velocity perturbations of $v_0 \equiv 1$ cavitate in finite time for *all*
$\alpha, \nu \in \mathbb{R}$. -/
theorem not_lagrangianNSGlobalRegularityAt_gamma_zero (α ν : ℝ) :
    ¬ LagrangianNSGlobalRegularityAt 0 α ν := by
  intro hReg
  -- Step 1: Build admissible compactly supported bump velocity data around `(1, 0)`.
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 2, by positivity, by norm_num⟩
  have hb_cd : ContDiff ℝ ∞ b := b.contDiff
  have hadm : IsAdmissibleLagrangianNSInitialData 1 0 1 0 (fun _ ↦ 1) b :=
    isAdmissibleLagrangianNSInitialData_of_hasCompactSupport_sub
      (isAdmissibleLagrangianNSInitialData_const zero_lt_one 0)
      contDiff_const hb_cd ⟨1, zero_lt_one, fun _ ↦ le_rfl⟩
      (by simp only [sub_self, ← Pi.zero_def]; exact HasCompactSupport.zero)
      (by simpa only [sub_zero] using b.hasCompactSupport)
  obtain ⟨v, u, hsol⟩ := hReg.exists_solution hadm
  rw [isGlobalSmoothLagrangianNSSolution_iff] at hsol
  rcases hsol with ⟨hv_sm, hu_sm, hpde, hv0, hu0, _⟩
  rw [satisfiesLagrangianNavierStokes_iff] at hpde
  rcases hpde with ⟨_, _, hv_pos, hmass, hmom⟩
  have hslice_cont {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ ∞ w closedUpperHalfPlane) (x t : ℝ) :
      ContinuousOn (fun s ↦ w (s, x)) (Icc 0 t) :=
    hw.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hs ↦ mem_closedUpperHalfPlane_iff.mpr hs.1
  have hslice_diff {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ ∞ w closedUpperHalfPlane)
      (x : ℝ) {t s : ℝ} (hs : s ∈ Ioo 0 t) : DifferentiableAt ℝ (fun τ ↦ w (τ, x)) s :=
    ((hw.contDiffAt (Filter.mem_of_superset
      (isOpen_upperHalfPlane.mem_nhds (mem_upperHalfPlane_iff.mpr hs.1))
      fun _ hq ↦ mem_closedUpperHalfPlane_iff.mpr (mem_upperHalfPlane_iff.mp hq).le))
      |>.differentiableAt (by simp)).comp s (differentiableAt_id.prodMk (differentiableAt_const x))
  -- Step 2: At `γ = 0`, momentum reduces to `∂_t u = 0`, so `u(t, x) = b x` for all `t > 0`.
  have hu_eq : ∀ t > 0, ∀ x : ℝ, u (t, x) = b x := fun t ht x ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun s ↦ u (s, x)) ht (hslice_cont hu_sm x t)
      fun s hs ↦ (hslice_diff hu_sm x hs).differentiableWithinAt
    have hm := hmom (c, x) (mem_upperHalfPlane_iff.mpr hc.1)
    simp only [polytropicPressure_apply, polytropicViscosity_apply, neg_zero, Real.rpow_zero,
      zero_mul, zero_div, deriv_const, add_zero, mul_zero] at hm
    rw [hm, hu0 x, sub_zero, eq_div_iff ht.ne', zero_mul, eq_comm, sub_eq_zero] at hslope
    exact hslope
  -- Step 3: Pick `x₁ ∈ (0, 2)` with `b'(x₁) = -1/2` and integrate `∂_t v = b'(x₁)` to `t = 4`.
  obtain ⟨x₁, _, hbslope⟩ := exists_deriv_eq_slope b (zero_lt_two : (0 : ℝ) < 2)
    hb_cd.continuous.continuousOn
    fun x _ ↦ (hb_cd.differentiable (by simp) x).differentiableWithinAt
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have hb2 : b 2 = 0 := b.zero_of_le_dist (by rw [Real.dist_eq]; norm_num)
  have hdb : deriv b x₁ = -(1 / 2 : ℝ) := by rw [hbslope, hb0, hb2]; norm_num
  obtain ⟨c, hc, hvslope⟩ := exists_deriv_eq_slope (fun s ↦ v (s, x₁)) (by norm_num : (0 : ℝ) < 4)
    (hslice_cont hv_sm x₁ 4) fun s hs ↦ (hslice_diff hv_sm x₁ hs).differentiableWithinAt
  have hm := hmass (c, x₁) (mem_upperHalfPlane_iff.mpr hc.1)
  rw [funext (hu_eq c hc.1), hdb, sub_eq_zero] at hm
  rw [hm, hv0 x₁] at hvslope
  linarith [hv_pos (4, x₁) (mem_upperHalfPlane_iff.mpr (by norm_num : (0 : ℝ) < 4))]

/-- Concrete pressureless cavitation counterexample at $(\gamma, \alpha, \nu) = (0, 1, 1)$, where
$0 < \alpha$, $\gamma \le \alpha + 1$, and $0 < \nu$ hold while $1 < \gamma$ (and $\alpha \le
\gamma$) fails. -/
theorem not_lagrangianNSGlobalRegularityAt_zero_one_one :
    ¬ LagrangianNSGlobalRegularityAt 0 1 1 :=
  not_lagrangianNSGlobalRegularityAt_gamma_zero 1 1

end GammaZeroCavitation

section InviscidShockFormation

private lemma contDiffOn_deriv_snd_closedUpperHalfPlane {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ ∞ w closedUpperHalfPlane) :
    ContDiffOn ℝ ∞ (fun p ↦ deriv (fun y ↦ w (p.1, y)) p.2) closedUpperHalfPlane := by
  have hfd : ContDiffOn ℝ ∞ (fun p ↦ fderivWithin ℝ w closedUpperHalfPlane p (0, 1))
      closedUpperHalfPlane :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp_contDiffOn
      (hw.fderivWithin uniqueDiffOn_closedUpperHalfPlane (by simp))
  refine hfd.congr fun p hp ↦ ?_
  have hd := (hw.differentiableOn (by simp) p hp).hasFDerivWithinAt
  have hslice : HasDerivAt (fun y ↦ (p.1, y)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hmem : ∀ᶠ y in 𝓝 p.2, (p.1, y) ∈ closedUpperHalfPlane := Eventually.of_forall fun _ ↦
    mem_closedUpperHalfPlane_iff.mpr (mem_closedUpperHalfPlane_iff.mp hp)
  exact (HasFDerivWithinAt.comp_hasDerivAt p.2 hd hslice hmem).deriv

private lemma deriv_fst_eq_fderiv_uhp {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ ∞ w upperHalfPlane) {t x : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ w (s, x)) t = fderiv ℝ w (t, x) (1, 0) := by
  have hq : (t, x) ∈ upperHalfPlane := mem_upperHalfPlane_iff.mpr ht
  have hd := ((hw.contDiffAt (isOpen_upperHalfPlane.mem_nhds hq)).differentiableAt
    (by simp)).hasFDerivAt
  have hsl : HasDerivAt (fun s ↦ (s, x)) (1, 0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (hd.comp_hasDerivAt t hsl).deriv

private lemma deriv_snd_eq_fderiv_uhp {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ ∞ w upperHalfPlane) {t x : ℝ} (ht : 0 < t) :
    deriv (fun y ↦ w (t, y)) x = fderiv ℝ w (t, x) (0, 1) := by
  have hq : (t, x) ∈ upperHalfPlane := mem_upperHalfPlane_iff.mpr ht
  have hd := ((hw.contDiffAt (isOpen_upperHalfPlane.mem_nhds hq)).differentiableAt
    (by simp)).hasFDerivAt
  have hsl : HasDerivAt (fun y ↦ (t, y)) (0, 1) x := (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  exact (hd.comp_hasDerivAt x hsl).deriv

private lemma deriv_fst_deriv_snd_uhp {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ ∞ w upperHalfPlane) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlane) :
    deriv (fun t ↦ deriv (fun y ↦ w (t, y)) p.2) p.1 =
      deriv (fun y ↦ deriv (fun t ↦ w (t, y)) p.1) p.2 := by
  rcases p with ⟨t₀, x₀⟩
  have ht_pos : 0 < t₀ := mem_upperHalfPlane_iff.mp hp
  have hcd : ContDiffAt ℝ ∞ w (t₀, x₀) := hw.contDiffAt (isOpen_upperHalfPlane.mem_nhds hp)
  have hfd : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) (t₀, x₀)) (t₀, x₀) :=
    ((hcd.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have ht_ev : (fun t ↦ deriv (fun y ↦ w (t, y)) x₀) =ᶠ[𝓝 t₀]
      fun t ↦ fderiv ℝ w (t, x₀) (0, 1) := by
    filter_upwards [Ioi_mem_nhds ht_pos] with t ht
    exact deriv_snd_eq_fderiv_uhp hw ht
  have hy_eq : (fun y ↦ deriv (fun t ↦ w (t, y)) t₀) = fun y ↦ fderiv ℝ w (t₀, y) (1, 0) :=
    funext fun _ ↦ deriv_fst_eq_fderiv_uhp hw ht_pos
  have hsl_t : HasDerivAt (fun t ↦ (t, x₀)) (1, 0) t₀ :=
    (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀)
  have hsl_y : HasDerivAt (fun y ↦ (t₀, y)) (0, 1) x₀ :=
    (hasDerivAt_const x₀ t₀).prodMk (hasDerivAt_id x₀)
  have hdt := (((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp
    (t₀, x₀) hfd).comp_hasDerivAt t₀ hsl_t).congr_of_eventuallyEq ht_ev
  have hdy := ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp
    (t₀, x₀) hfd).comp_hasDerivAt x₀ hsl_y
  have hy_d : deriv (fun y ↦ fderiv ℝ w (t₀, y) (1, 0)) x₀ =
      fderiv ℝ (fderiv ℝ w) (t₀, x₀) (0, 1) (1, 0) := hdy.deriv
  rw [hdt.deriv, hy_eq, hy_d]
  exact (hcd.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

private lemma hasDerivAt_comp_curve_uhp {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ ∞ w upperHalfPlane) {γ : ℝ → ℝ} {t d : ℝ} (ht : 0 < t)
    (hγ : HasDerivAt γ d t) :
    HasDerivAt (fun τ ↦ w (τ, γ τ))
      (deriv (fun τ ↦ w (τ, γ t)) t + d * deriv (fun y ↦ w (t, y)) (γ t)) t := by
  have hq : (t, γ t) ∈ upperHalfPlane := mem_upperHalfPlane_iff.mpr ht
  have hfd : HasFDerivAt w (fderiv ℝ w (t, γ t)) (t, γ t) :=
    ((hw.contDiffAt (isOpen_upperHalfPlane.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hsl : HasDerivAt (fun τ ↦ (τ, γ τ)) (1, d) t := (hasDerivAt_id t).prodMk hγ
  have hcomp := hfd.comp_hasDerivAt t hsl
  have hvec : ((1, d) : ℝ × ℝ) = (1, 0) + d • (0, 1) := by ext <;> simp
  have hval : fderiv ℝ w (t, γ t) (1, d) =
      deriv (fun τ ↦ w (τ, γ t)) t + d * deriv (fun y ↦ w (t, y)) (γ t) := by
    rw [hvec, map_add, map_smul, smul_eq_mul,
      deriv_fst_eq_fderiv_uhp hw ht, deriv_snd_eq_fderiv_uhp hw ht]
  rwa [hval] at hcomp

private lemma exists_characteristic_on_slab {F : ℝ × ℝ → ℝ} {T B K₀ : ℝ}
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hK₀ : 0 ≤ K₀)
    (hF_cd : ContDiffOn ℝ ∞ F closedUpperHalfPlane)
    (hF_bdd : ∀ t ∈ Icc 0 T, ∀ y : ℝ, |F (t, y)| ≤ B)
    (hF_lip : ∀ t ∈ Icc 0 T, ∀ y : ℝ, |deriv (fun ξ ↦ F (t, ξ)) y| ≤ K₀)
    (t₀ : Icc 0 T) (x₀ : ℝ) :
    ∃ γ : ℝ → ℝ, γ t₀ = x₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (F (t, γ t)) (Icc 0 T) t := by
  let L : ℝ≥0 := ⟨B, hB⟩
  let K : ℝ≥0 := ⟨K₀, hK₀⟩
  let a : ℝ≥0 := ⟨B * T, mul_nonneg hB hT⟩
  have hpl : IsPicardLindelof (fun t y ↦ F (t, y)) t₀ x₀ a 0 L K := by
    refine ⟨fun t ht ↦ ?_, fun x _ ↦ ?_, fun t ht x _ ↦ ?_, ?_⟩
    · refine (lipschitzWith_of_nnNorm_deriv_le (C := K)
        ((contDiff_snd_slice_closedUpperHalfPlane hF_cd ht.1).differentiable (by simp))
        fun y ↦ ?_).lipschitzOnWith
      change ‖deriv (fun ξ ↦ F (t, ξ)) y‖ ≤ K₀
      rw [Real.norm_eq_abs]
      exact hF_lip t ht y
    · exact hF_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun t ht ↦ mem_closedUpperHalfPlane_iff.mpr ht.1
    · rw [Real.norm_eq_abs]
      exact hF_bdd t ht x
    · have hmax : max (T - (t₀ : ℝ)) (t₀ : ℝ) ≤ T := max_le (by linarith [t₀.2.1]) t₀.2.2
      change B * max (T - (t₀ : ℝ)) ((t₀ : ℝ) - 0) ≤ B * T - 0
      rw [sub_zero, sub_zero]
      exact mul_le_mul_of_nonneg_left hmax hB
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private lemma soundSpeed_slab_bounds {γ α v_minus u_minus v_plus u_plus : ℝ}
    {v₀ u₀ : ℝ → ℝ} {v u : ℝ × ℝ → ℝ} (hγ : 1 < γ)
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α 0 v_minus u_minus v_plus u_plus v₀ u₀ v u)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ B ≥ 0, ∃ K₀ ≥ 0,
      (∀ t ∈ Icc 0 T, ∀ y : ℝ, |Real.sqrt γ * v (t, y) ^ (-(γ + 1) / 2)| ≤ B) ∧
      (∀ t ∈ Icc 0 T, ∀ y : ℝ,
        |deriv (fun ξ ↦ Real.sqrt γ * v (t, ξ) ^ (-(γ + 1) / 2)) y| ≤ K₀) := by
  have hs := (isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol
  obtain ⟨c_T, hc_T, _, _, hbd⟩ := hs.2.2.2.2.2.1 T hT
  obtain ⟨M_T1, hM_T1, hd1⟩ := hs.2.2.2.2.2.2.2 T hT 1 le_rfl
  let B := Real.sqrt γ * c_T ^ (-(γ + 1) / 2)
  let K₀ := Real.sqrt γ * ((γ + 1) / 2) * c_T ^ (-(γ + 1) / 2 - 1) * M_T1
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hc_T _).le
  have hc1 : 0 ≤ Real.sqrt γ * ((γ + 1) / 2) := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hK₀ : 0 ≤ K₀ := mul_nonneg (mul_nonneg hc1 (Real.rpow_pos_of_pos hc_T _).le) hM_T1.le
  refine ⟨B, hB, K₀, hK₀, fun t ht y ↦ ?_, fun t ht y ↦ ?_⟩
  · have hv_ge : c_T ≤ v (t, y) := (hbd t ht y).1
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (Real.rpow_pos_of_pos (lt_of_lt_of_le hc_T hv_ge) _).le)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hc_T hv_ge (by linarith)) (Real.sqrt_nonneg _)
  · have hv_ge : c_T ≤ v (t, y) := (hbd t ht y).1
    have hv_pos : 0 < v (t, y) := lt_of_lt_of_le hc_T hv_ge
    have hv_diff : DifferentiableAt ℝ (fun ξ ↦ v (t, ξ)) y :=
      (contDiff_snd_slice_closedUpperHalfPlane hs.1 ht.1).differentiable (by simp) y
    have hpow_pt := Real.hasDerivAt_rpow_const (x := v (t, y)) (p := -(γ + 1) / 2)
      (Or.inl hv_pos.ne')
    have hpow_c := (hpow_pt.comp y hv_diff.hasDerivAt).const_mul (Real.sqrt γ)
    have hdz : deriv (fun ξ ↦ Real.sqrt γ * v (t, ξ) ^ (-(γ + 1) / 2)) y =
        Real.sqrt γ * (-(γ + 1) / 2 * v (t, y) ^ (-(γ + 1) / 2 - 1) *
          deriv (fun ξ ↦ v (t, ξ)) y) := hpow_c.deriv
    rw [hdz, ← iteratedDeriv_one (f := fun ξ ↦ v (t, ξ)), abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _),
      show |-(γ + 1) / 2| = (γ + 1) / 2 by rw [neg_div, abs_neg, abs_of_pos (by linarith)],
      abs_of_pos (Real.rpow_pos_of_pos hv_pos _), ← mul_assoc, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hc_T hv_ge (by linarith)) hc1)
      ((hd1 t ht).2.2.1 y) (abs_nonneg _) (mul_nonneg hc1 (Real.rpow_pos_of_pos hc_T _).le)

private lemma differentiableAt_fst_slice_upperHalfPlane {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ ∞ w upperHalfPlane) {q : ℝ × ℝ} (hq : q ∈ upperHalfPlane) :
    DifferentiableAt ℝ (fun t ↦ w (t, q.2)) q.1 :=
  ((hw.contDiffAt (isOpen_upperHalfPlane.mem_nhds hq)).differentiableAt (by simp)).comp
    q.1 (differentiableAt_id.prodMk (differentiableAt_const q.2))

private lemma contDiffOn_soundSpeed_closedUpperHalfPlane
    {γ α ν v_minus u_minus v_plus u_plus : ℝ} {v₀ u₀ : ℝ → ℝ} {v u : ℝ × ℝ → ℝ}
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u) :
    ContDiffOn ℝ ∞ (fun q ↦ Real.sqrt γ * v q ^ (-(γ + 1) / 2)) closedUpperHalfPlane :=
  contDiffOn_const.mul (contDiffOn_rpow_of_pos
    ((isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol).1
    (fun _ hq ↦ volume_pos_of_isGlobalSmoothLagrangianNSSolution hsol hq) _)

private lemma inviscid_riemann_invariant_zero {γ α : ℝ} {v₀ u₀ : ℝ → ℝ} {v u : ℝ × ℝ → ℝ}
    (hγ : 1 < γ)
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α 0 1 0 1 0 v₀ u₀ v u)
    (hu₀_eq : ∀ x : ℝ, u₀ x = (2 * Real.sqrt γ / (γ - 1)) * (v₀ x ^ ((1 - γ) / 2) - 1))
    {p : ℝ × ℝ} (hp : p ∈ upperHalfPlane) :
    u p = (2 * Real.sqrt γ / (γ - 1)) * (v p ^ ((1 - γ) / 2) - 1) := by
  have hs := (isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol
  rcases hs with ⟨hv_sm, hu_sm, hpde, hv0, hu0, _⟩
  rw [satisfiesLagrangianNavierStokes_iff] at hpde
  rcases hpde with ⟨hv_uhp, hu_uhp, hv_pos_uhp, hmass, hmom⟩
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  let c₀ := 2 * Real.sqrt γ / (γ - 1)
  let z : ℝ × ℝ → ℝ := fun q ↦ Real.sqrt γ * v q ^ (-(γ + 1) / 2)
  let s : ℝ × ℝ → ℝ := fun q ↦ u q - c₀ * (v q ^ ((1 - γ) / 2) - 1)
  have hv_pos_cl : ∀ q ∈ closedUpperHalfPlane, 0 < v q := fun _ hq ↦
    volume_pos_of_isGlobalSmoothLagrangianNSSolution hsol hq
  have hz_cd : ContDiffOn ℝ ∞ z closedUpperHalfPlane :=
    contDiffOn_soundSpeed_closedUpperHalfPlane hsol
  have hs_cd : ContDiffOn ℝ ∞ s closedUpperHalfPlane :=
    hu_sm.sub (contDiffOn_const.mul ((contDiffOn_rpow_of_pos hv_sm hv_pos_cl _).sub
      contDiffOn_const))
  have hs_uhp : ContDiffOn ℝ ∞ s upperHalfPlane :=
    hs_cd.mono upperHalfPlane_subset_closedUpperHalfPlane
  -- Step 1: Verify the linear transport equation `∂_t s - z ∂_x s = 0` on `upperHalfPlane`.
  have hphi_comp {f : ℝ → ℝ} {x d : ℝ} (hfx : 0 < f x) (hf : HasDerivAt f d x) :
      HasDerivAt (fun w ↦ c₀ * (f w ^ ((1 - γ) / 2) - 1))
        (-Real.sqrt γ * f x ^ (-(γ + 1) / 2) * d) x := by
    have h1 : HasDerivAt (fun w ↦ f w ^ ((1 - γ) / 2))
        ((1 - γ) / 2 * f x ^ ((1 - γ) / 2 - 1) * d) x :=
      (Real.hasDerivAt_rpow_const (p := (1 - γ) / 2) (Or.inl hfx.ne')).comp x hf
    refine ((h1.sub_const 1).const_mul c₀).congr_deriv ?_
    rw [show (1 - γ) / 2 - 1 = -(γ + 1) / 2 by ring]
    dsimp only [c₀]; field_simp [hγ1]; ring
  have hs_pde : ∀ q ∈ upperHalfPlane,
      deriv (fun t ↦ s (t, q.2)) q.1 - z q * deriv (fun y ↦ s (q.1, y)) q.2 = 0 := fun q hq ↦ by
    have hqv : 0 < v q := hv_pos_uhp q hq
    have hq1 : 0 < q.1 := mem_upperHalfPlane_iff.mp hq
    have hvx_diff : DifferentiableAt ℝ (fun y ↦ v (q.1, y)) q.2 :=
      (contDiff_snd_slice_upperHalfPlane hv_uhp hq1).differentiable (by simp) q.2
    have hux_diff : DifferentiableAt ℝ (fun y ↦ u (q.1, y)) q.2 :=
      (contDiff_snd_slice_upperHalfPlane hu_uhp hq1).differentiable (by simp) q.2
    have hdt_hd := (differentiableAt_fst_slice_upperHalfPlane hu_uhp hq).hasDerivAt.sub
      (hphi_comp hqv (differentiableAt_fst_slice_upperHalfPlane hv_uhp hq).hasDerivAt)
    have hdx_hd := hux_diff.hasDerivAt.sub (hphi_comp hqv hvx_diff.hasDerivAt)
    have hp_pt := hasDerivAt_polytropicPressure γ (by simpa only [Prod.mk.eta] using hqv)
    have hp_c := hp_pt.comp q.2 hvx_diff.hasDerivAt
    have hdp_eq : deriv (fun y ↦ polytropicPressure γ (v (q.1, y))) q.2 =
        -γ * v (q.1, q.2) ^ (-γ - 1) * deriv (fun y ↦ v (q.1, y)) q.2 := hp_c.deriv
    have hz_sq : z q * z q = γ * v q ^ (-γ - 1) := by
      dsimp only [z]
      calc (Real.sqrt γ * v q ^ (-(γ + 1) / 2)) * (Real.sqrt γ * v q ^ (-(γ + 1) / 2))
        _ = (Real.sqrt γ * Real.sqrt γ) * (v q ^ (-(γ + 1) / 2) * v q ^ (-(γ + 1) / 2)) := by ring
        _ = γ * v q ^ (-(γ + 1) / 2 + -(γ + 1) / 2) := by
            rw [Real.mul_self_sqrt hγ_pos.le, ← Real.rpow_add hqv]
        _ = γ * v q ^ (-γ - 1) := by rw [show -(γ + 1) / 2 + -(γ + 1) / 2 = -γ - 1 by ring]
    have hm2 := hmom q hq
    rw [zero_mul, hdp_eq, Prod.mk.eta] at hm2
    rw [show deriv (fun t ↦ s (t, q.2)) q.1 =
          deriv (fun t ↦ u (t, q.2)) q.1 -
            -Real.sqrt γ * v q ^ (-(γ + 1) / 2) * deriv (fun t ↦ v (t, q.2)) q.1 from hdt_hd.deriv,
      show deriv (fun y ↦ s (q.1, y)) q.2 =
          deriv (fun y ↦ u (q.1, y)) q.2 -
            -Real.sqrt γ * v q ^ (-(γ + 1) / 2) * deriv (fun y ↦ v (q.1, y)) q.2 from hdx_hd.deriv]
    dsimp only [z] at hz_sq ⊢
    linear_combination hm2 + (Real.sqrt γ * v q ^ (-(γ + 1) / 2)) * hmass q hq -
      deriv (fun y ↦ v (q.1, y)) q.2 * hz_sq
  -- Step 2: Trace the backward characteristic `Y' = -z(t, Y)` from `(t_star, x_star)` to `t = 0`.
  rcases p with ⟨t_star, x_star⟩
  have ht_star : 0 < t_star := mem_upperHalfPlane_iff.mp hp
  obtain ⟨B, hB, K₀, hK₀, hzb, hzl⟩ := soundSpeed_slab_bounds hγ hsol ht_star.le
  obtain ⟨Y, hY_end, hY_ode⟩ := exists_characteristic_on_slab ht_star.le hB hK₀ hz_cd.neg
    (fun t ht y ↦ by rw [abs_neg]; exact hzb t ht y)
    (fun t ht y ↦ by
      rw [show deriv (fun ξ ↦ -z (t, ξ)) y = -deriv (fun ξ ↦ z (t, ξ)) y from deriv.neg, abs_neg]
      exact hzl t ht y)
    ⟨t_star, ⟨ht_star.le, le_rfl⟩⟩ x_star
  have hf_cont : ContinuousOn (fun τ ↦ s (τ, Y τ)) (Icc 0 t_star) :=
    hs_cd.continuousOn.comp (continuousOn_id.prodMk (HasDerivWithinAt.continuousOn hY_ode))
      fun τ hτ ↦ mem_closedUpperHalfPlane_iff.mpr hτ.1
  have hf_deriv : ∀ τ ∈ Ioo 0 t_star, HasDerivAt (fun t ↦ s (t, Y t)) 0 τ := fun τ hτ ↦ by
    have hY_at := (hY_ode τ (Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
    refine (hasDerivAt_comp_curve_uhp hs_uhp hτ.1 hY_at).congr_deriv ?_
    linarith [hs_pde (τ, Y τ) (mem_upperHalfPlane_iff.mpr hτ.1)]
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun τ ↦ s (τ, Y τ)) ht_star hf_cont
    fun τ hτ ↦ (hf_deriv τ hτ).differentiableAt.differentiableWithinAt
  rw [(hf_deriv c hc).deriv, sub_zero, eq_div_iff ht_star.ne', zero_mul] at hslope
  have hs0 : s (0, Y 0) = 0 := by
    dsimp only [s, c₀]; rw [hu0 (Y 0), hv0 (Y 0), hu₀_eq (Y 0), sub_self]
  have hs_end : s (t_star, x_star) = 0 := by rw [← hY_end]; linarith
  exact sub_eq_zero.mp hs_end

private lemma burgers_riccati_pde {γ α : ℝ} {v₀ u₀ : ℝ → ℝ} {v u : ℝ × ℝ → ℝ} (hγ : 1 < γ)
    (hsol : IsGlobalSmoothLagrangianNSSolution γ α 0 1 0 1 0 v₀ u₀ v u)
    (hu₀_eq : ∀ x : ℝ, u₀ x = (2 * Real.sqrt γ / (γ - 1)) * (v₀ x ^ ((1 - γ) / 2) - 1)) :
    let z : ℝ × ℝ → ℝ := fun q ↦ Real.sqrt γ * v q ^ (-(γ + 1) / 2)
    let q_field : ℝ × ℝ → ℝ := fun q ↦ deriv (fun y ↦ z (q.1, y)) q.2
    ContDiffOn ℝ ∞ q_field closedUpperHalfPlane ∧
      ∀ p ∈ upperHalfPlane,
        deriv (fun t ↦ q_field (t, p.2)) p.1 +
          z p * deriv (fun y ↦ q_field (p.1, y)) p.2 = -(q_field p) ^ 2 := by
  rcases (isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol with
    ⟨_, _, hpde, _⟩
  rw [satisfiesLagrangianNavierStokes_iff] at hpde
  rcases hpde with ⟨hv_uhp, _, hv_pos_uhp, hmass, _⟩
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  let z : ℝ × ℝ → ℝ := fun q ↦ Real.sqrt γ * v q ^ (-(γ + 1) / 2)
  let q_field : ℝ × ℝ → ℝ := fun q ↦ deriv (fun y ↦ z (q.1, y)) q.2
  have hz_cd : ContDiffOn ℝ ∞ z closedUpperHalfPlane :=
    contDiffOn_soundSpeed_closedUpperHalfPlane hsol
  have hz_uhp : ContDiffOn ℝ ∞ z upperHalfPlane :=
    hz_cd.mono upperHalfPlane_subset_closedUpperHalfPlane
  have hq_cd : ContDiffOn ℝ ∞ q_field closedUpperHalfPlane :=
    contDiffOn_deriv_snd_closedUpperHalfPlane hz_cd
  -- Step 1: Derive inviscid Burgers' equation `∂_t z + z ∂_x z = 0` from `s ≡ 0` and mass balance.
  have hburgers : ∀ q ∈ upperHalfPlane,
      deriv (fun t ↦ z (t, q.2)) q.1 + z q * q_field q = 0 := fun q hq ↦ by
    have hq1 : 0 < q.1 := mem_upperHalfPlane_iff.mp hq
    have hqv : 0 < v (q.1, q.2) := by simpa only [Prod.mk.eta] using hv_pos_uhp q hq
    have hvt_diff : DifferentiableAt ℝ (fun t ↦ v (t, q.2)) q.1 :=
      differentiableAt_fst_slice_upperHalfPlane hv_uhp hq
    have hvx_diff : DifferentiableAt ℝ (fun y ↦ v (q.1, y)) q.2 :=
      (contDiff_snd_slice_upperHalfPlane hv_uhp hq1).differentiable (by simp) q.2
    have hu_slice : (fun y ↦ u (q.1, y)) =
        fun y ↦ (2 * Real.sqrt γ / (γ - 1)) * (v (q.1, y) ^ ((1 - γ) / 2) - 1) :=
      funext fun y ↦ inviscid_riemann_invariant_zero hγ hsol hu₀_eq
        (mem_upperHalfPlane_iff.mpr hq1)
    have hdu : deriv (fun y ↦ u (q.1, y)) q.2 = -z q * deriv (fun y ↦ v (q.1, y)) q.2 := by
      rw [hu_slice]
      have h1_c := (((Real.hasDerivAt_rpow_const (x := v (q.1, q.2)) (p := (1 - γ) / 2)
        (Or.inl hqv.ne')).comp q.2 hvx_diff.hasDerivAt).sub_const 1).const_mul
        (2 * Real.sqrt γ / (γ - 1))
      have h1_d : deriv (fun y ↦ (2 * Real.sqrt γ / (γ - 1)) * (v (q.1, y) ^ ((1 - γ) / 2) - 1))
          q.2 = 2 * Real.sqrt γ / (γ - 1) *
            ((1 - γ) / 2 * v (q.1, q.2) ^ ((1 - γ) / 2 - 1) * deriv (fun y ↦ v (q.1, y)) q.2) :=
        h1_c.deriv
      rw [h1_d, show (1 - γ) / 2 - 1 = -(γ + 1) / 2 by ring, Prod.mk.eta]
      dsimp only [z]; field_simp [hγ1]; ring
    have hv_trans : deriv (fun t ↦ v (t, q.2)) q.1 + z q * deriv (fun y ↦ v (q.1, y)) q.2 = 0 := by
      linarith [hmass q hq, hdu]
    have hz_pt := Real.hasDerivAt_rpow_const (x := v (q.1, q.2)) (p := -(γ + 1) / 2)
      (Or.inl hqv.ne')
    have hdt_c := (hz_pt.comp q.1 hvt_diff.hasDerivAt).const_mul (Real.sqrt γ)
    have hdx_c := (hz_pt.comp q.2 hvx_diff.hasDerivAt).const_mul (Real.sqrt γ)
    have hdt_eq : deriv (fun t ↦ z (t, q.2)) q.1 =
        Real.sqrt γ * (-(γ + 1) / 2 * v (q.1, q.2) ^ (-(γ + 1) / 2 - 1) *
          deriv (fun t ↦ v (t, q.2)) q.1) := hdt_c.deriv
    have hdx_eq : q_field q =
        Real.sqrt γ * (-(γ + 1) / 2 * v (q.1, q.2) ^ (-(γ + 1) / 2 - 1) *
          deriv (fun y ↦ v (q.1, y)) q.2) := hdx_c.deriv
    rw [hdt_eq, hdx_eq]
    linear_combination (Real.sqrt γ * (-(γ + 1) / 2 * v (q.1, q.2) ^ (-(γ + 1) / 2 - 1))) * hv_trans
  -- Step 2: Differentiate Burgers' equation in `x` and apply Schwarz mixed-partial symmetry.
  refine ⟨hq_cd, fun p hp ↦ ?_⟩
  have hp1 : 0 < p.1 := mem_upperHalfPlane_iff.mp hp
  have hzero_slice : (fun y ↦ deriv (fun t ↦ z (t, y)) p.1 + z (p.1, y) * q_field (p.1, y)) =
      fun _ ↦ 0 := funext fun y ↦ hburgers (p.1, y) (mem_upperHalfPlane_iff.mpr hp1)
  have hdt_slice_diff : DifferentiableAt ℝ (fun y ↦ deriv (fun t ↦ z (t, y)) p.1) p.2 := by
    rw [show (fun y ↦ deriv (fun t ↦ z (t, y)) p.1) = fun y ↦ fderiv ℝ z (p.1, y) (1, 0) from
      funext fun y ↦ deriv_fst_eq_fderiv_uhp hz_uhp hp1]
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ z) p :=
      ((hz_uhp.contDiffAt (isOpen_upperHalfPlane.mem_nhds hp)).fderiv_right (m := 1)
        (by simp)).differentiableAt one_ne_zero
    have hslice : DifferentiableAt ℝ (fun y : ℝ ↦ (p.1, y)) p.2 :=
      (differentiableAt_const p.1).prodMk differentiableAt_id
    exact ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).differentiableAt.comp p hfd_diff).comp
      p.2 hslice
  have hz_diff : DifferentiableAt ℝ (fun y ↦ z (p.1, y)) p.2 :=
    (contDiff_snd_slice_closedUpperHalfPlane hz_cd hp1.le).differentiable (by simp) p.2
  have hq_diff : DifferentiableAt ℝ (fun y ↦ q_field (p.1, y)) p.2 :=
    (contDiff_snd_slice_closedUpperHalfPlane hq_cd hp1.le).differentiable (by simp) p.2
  have h0 :
      deriv (fun y ↦ deriv (fun t ↦ z (t, y)) p.1 + z (p.1, y) * q_field (p.1, y)) p.2 = 0 := by
    rw [hzero_slice, deriv_const]
  rw [deriv_fun_add hdt_slice_diff (hz_diff.fun_mul hq_diff),
    deriv_fun_mul hz_diff hq_diff, ← deriv_fst_deriv_snd_uhp hz_uhp hp] at h0
  change deriv (fun t ↦ q_field (t, p.2)) p.1 +
    (q_field p * q_field p + z p * deriv (fun y ↦ q_field (p.1, y)) p.2) = 0 at h0
  linarith [sq (q_field p)]

/-- Sharpness of $0 < \nu$ (Lax 1964 inviscid shock formation): for every $\gamma > 1$ and every
$\alpha \in \mathbb{R}$, parameterized global smooth Lagrangian regularity fails at $\nu = 0$.
Simple-wave initial data supported in $[-2, 2]$ satisfies $s \equiv 0$ globally on $\mathbb{R}_+^2$
by characteristic invariance, reducing the inviscid Euler system to inviscid Burgers' equation
$\partial_t z + z \partial_x z = 0$ whose spatial gradient blows up in finite time along a
forward characteristic. -/
theorem not_lagrangianNSGlobalRegularityAt_inviscid {γ : ℝ} (hγ : 1 < γ) (α : ℝ) :
    ¬ LagrangianNSGlobalRegularityAt γ α 0 := by
  intro hReg
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  -- Step 1: Construct admissible simple-wave initial data `(v₀, u₀)` supported in `[-2, 2]`.
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 2, by positivity, by norm_num⟩
  let c₀ := 2 * Real.sqrt γ / (γ - 1)
  let v₀ : ℝ → ℝ := fun x ↦ 1 + b x
  let u₀ : ℝ → ℝ := fun x ↦ c₀ * (v₀ x ^ ((1 - γ) / 2) - 1)
  have hv₀_ge : ∀ x : ℝ, (1 : ℝ) ≤ v₀ x := fun x ↦ by dsimp only [v₀]; linarith [b.nonneg' x]
  have hv₀_cd : ContDiff ℝ ∞ v₀ := contDiff_const.add b.contDiff
  have hu₀_cd : ContDiff ℝ ∞ u₀ :=
    contDiff_const.mul ((hv₀_cd.rpow_const_of_ne fun x ↦ (zero_lt_one.trans_le (hv₀_ge x)).ne').sub
      contDiff_const)
  have hv₀_cs : HasCompactSupport (fun x ↦ v₀ x - 1) := by
    simpa only [v₀, add_sub_cancel_left] using b.hasCompactSupport
  have hu₀_cs : HasCompactSupport (fun x ↦ u₀ x - 0) := by
    have hcomp : (fun x ↦ u₀ x - 0) = (fun y ↦ c₀ * ((1 + y) ^ ((1 - γ) / 2) - 1)) ∘ b := by
      ext x; simp [u₀, v₀]
    rw [hcomp]; exact b.hasCompactSupport.comp_left (by simp)
  have hadm : IsAdmissibleLagrangianNSInitialData 1 0 1 0 v₀ u₀ :=
    isAdmissibleLagrangianNSInitialData_of_hasCompactSupport_sub
      (isAdmissibleLagrangianNSInitialData_const zero_lt_one 0)
      hv₀_cd hu₀_cd ⟨1, zero_lt_one, hv₀_ge⟩ hv₀_cs hu₀_cs
  obtain ⟨v, u, hsol⟩ := hReg.exists_solution hadm
  rcases (isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol with
    ⟨_, _, _, hv0, _, _⟩
  -- Step 2: Locate an initial compressive point `x₁ ∈ (-2, 0)` where `q₀ = ∂_x z(0, x₁) < 0`.
  let z : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt γ * v p ^ (-(γ + 1) / 2)
  let q_field : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ z (p.1, y)) p.2
  have hz_cd : ContDiffOn ℝ ∞ z closedUpperHalfPlane :=
    contDiffOn_soundSpeed_closedUpperHalfPlane hsol
  obtain ⟨hq_cd, hriccati⟩ := burgers_riccati_pde hγ hsol (fun _ ↦ rfl)
  have hz0_cd : ContDiff ℝ ∞ (fun y ↦ z (0, y)) :=
    contDiff_snd_slice_closedUpperHalfPlane hz_cd le_rfl
  obtain ⟨x₁, _, hslope0⟩ := exists_deriv_eq_slope (fun y ↦ z (0, y)) (by norm_num : (-2 : ℝ) < 0)
    hz0_cd.continuous.continuousOn
    fun y _ ↦ (hz0_cd.differentiable (by simp) y).differentiableWithinAt
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have hbm2 : b (-2) = 0 := b.zero_of_le_dist (by rw [Real.dist_eq]; norm_num)
  have hz0_0 : z (0, 0) = Real.sqrt γ * (2 : ℝ) ^ (-(γ + 1) / 2) := by
    dsimp only [z]; rw [hv0 0]; dsimp only [v₀]; rw [hb0]; norm_num
  have hz0_m2 : z (0, -2) = Real.sqrt γ := by
    dsimp only [z]; rw [hv0 (-2)]; dsimp only [v₀]; rw [hbm2]; norm_num
  have hq₀_neg : q_field (0, x₁) < 0 := by
    change deriv (fun y ↦ z (0, y)) x₁ < 0
    rw [hslope0, hz0_0, hz0_m2]
    have hpow_lt : (2 : ℝ) ^ (-(γ + 1) / 2) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    linarith [mul_lt_mul_of_pos_left hpow_lt (Real.sqrt_pos.mpr hγ_pos)]
  -- Step 3: Integrate the Riccati ODE `q' = -q²` along the forward characteristic to `T = -2 / q₀`.
  let q₀ := q_field (0, x₁)
  let T := -2 / q₀
  have hT_pos : 0 < T := div_pos_of_neg_of_neg (by norm_num) hq₀_neg
  obtain ⟨B, hB, K₀, hK₀, hzb, hzl⟩ := soundSpeed_slab_bounds hγ hsol hT_pos.le
  obtain ⟨X, hX0, hX_ode⟩ := exists_characteristic_on_slab hT_pos.le hB hK₀ hz_cd hzb hzl
    ⟨0, ⟨le_rfl, hT_pos.le⟩⟩ x₁
  let q : ℝ → ℝ := fun t ↦ q_field (t, X t)
  have hq_cont : ContinuousOn q (Icc 0 T) :=
    hq_cd.continuousOn.comp (continuousOn_id.prodMk (HasDerivWithinAt.continuousOn hX_ode))
      fun t ht ↦ mem_closedUpperHalfPlane_iff.mpr ht.1
  have hq_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt q (-(q t) ^ 2) t := fun t ht ↦ by
    have hX_at := (hX_ode t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hcomp := hasDerivAt_comp_curve_uhp
      (hq_cd.mono upperHalfPlane_subset_closedUpperHalfPlane) ht.1 hX_at
    rwa [hriccati (t, X t) (mem_upperHalfPlane_iff.mpr ht.1)] at hcomp
  have hq_le : ∀ t ∈ Icc 0 T, q t ≤ q₀ := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact le_of_eq (by dsimp only [q, q₀]; rw [hX0])
    · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope q ht_pos
        (hq_cont.mono (Icc_subset_Icc_right ht.2))
        fun s hs ↦ (hq_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩).differentiableAt.differentiableWithinAt
      rw [(hq_deriv c ⟨hc.1, hc.2.trans_le ht.2⟩).deriv, sub_zero, eq_div_iff ht_pos.ne'] at hslope
      have hq_zero : q 0 = q₀ := by dsimp only [q, q₀]; rw [hX0]
      nlinarith [sq_nonneg (q c)]
  have hq_neg : ∀ t ∈ Icc 0 T, q t < 0 := fun t ht ↦ lt_of_le_of_lt (hq_le t ht) hq₀_neg
  let r : ℝ → ℝ := fun t ↦ (q t)⁻¹
  have hr_cont : ContinuousOn r (Icc 0 T) := hq_cont.inv₀ fun t ht ↦ (hq_neg t ht).ne
  have hr_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt r 1 t := fun t ht ↦ by
    have hne : q t ≠ 0 := (hq_neg t (Ioo_subset_Icc_self ht)).ne
    exact ((hq_deriv t ht).inv hne).congr_deriv (by field_simp [hne])
  obtain ⟨c, hc, hr_slope⟩ := exists_deriv_eq_slope r hT_pos hr_cont
    fun t ht ↦ (hr_deriv t ht).differentiableAt.differentiableWithinAt
  rw [(hr_deriv c hc).deriv, sub_zero, eq_div_iff hT_pos.ne', one_mul] at hr_slope
  have hr0 : r 0 = q₀⁻¹ := by dsimp only [r, q, q₀]; rw [hX0]
  have hT_eq : T = -2 * q₀⁻¹ := div_eq_mul_inv (-2) q₀
  have hrT_pos : 0 < r T := by
    have hrT_eq : r T = -q₀⁻¹ := by linarith
    rw [hrT_eq]
    exact neg_pos.mpr (inv_lt_zero.mpr hq₀_neg)
  have hrT_neg : r T < 0 := inv_lt_zero.mpr (hq_neg T ⟨hT_pos.le, le_rfl⟩)
  linarith

/-- Concrete inviscid shock-formation counterexample at $(\gamma, \alpha, \nu) = (2, 1, 0)$, where
$1 < \gamma$ and $0 < \alpha \le \gamma \le \alpha + 1$ all hold and only $0 < \nu$ is dropped. -/
theorem not_lagrangianNSGlobalRegularityAt_two_one_zero :
    ¬ LagrangianNSGlobalRegularityAt 2 1 0 :=
  not_lagrangianNSGlobalRegularityAt_inviscid one_lt_two 1

end InviscidShockFormation

section InitialDataSharpness

/-- Sharpness of uniform non-vacuum initial data: if $v_0(x_0) \le 0$ at some point
$x_0 \in \mathbb{R}$, then no global smooth positive Cauchy solution exists at any
$(\gamma, \alpha, \nu) \in \mathbb{R}^3$ and any end states $(v_-, u_-, v_+, u_+)$. -/
theorem not_hasGlobalSmoothLagrangianNSSolutionAt_of_nonpos
    {γ α ν v_minus u_minus v_plus u_plus : ℝ} {v₀ u₀ : ℝ → ℝ}
    (hvac : ∃ x₀ : ℝ, v₀ x₀ ≤ 0) :
    ¬ HasGlobalSmoothLagrangianNSSolutionAt γ α ν v_minus u_minus v_plus u_plus v₀ u₀ := by
  intro hsol
  obtain ⟨x₀, hx₀⟩ := hvac
  obtain ⟨v, u, hvu⟩ := (hasGlobalSmoothLagrangianNSSolutionAt_iff _ _ _ _ _ _ _ _ _).mp hsol
  have hv_pos := volume_pos_of_isGlobalSmoothLagrangianNSSolution hvu
    (p := (0, x₀)) (mem_closedUpperHalfPlane_iff.mpr le_rfl)
  have hv_init := ((isGlobalSmoothLagrangianNSSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hvu).2.2.2.1 x₀
  linarith

/-- Sharpness of asymptotic end-state compatibility: constant initial data $(v_*, u_*)$ fails to be
admissible for $(v_-, u_-, v_+, u_+)$ whenever any of the four asymptotic end states differs from
the corresponding constant value. -/
theorem not_isAdmissibleLagrangianNSInitialData_const_of_ne
    {v_minus u_minus v_plus u_plus v_star u_star : ℝ}
    (hne : v_minus ≠ v_star ∨ v_plus ≠ v_star ∨ u_minus ≠ u_star ∨ u_plus ≠ u_star) :
    ¬ IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus
      (fun _ ↦ v_star) (fun _ ↦ u_star) := by
  intro hadm
  rw [isAdmissibleLagrangianNSInitialData_iff] at hadm
  rcases hadm with ⟨_, _, _, _, _, hv_hl, hu_hl, _⟩
  have hv_eq := hv_hl.eq_of_matchesHalfLineLp one_le_two ENNReal.ofNat_ne_top
    (matchesHalfLineLp_const 2 v_star)
  have hu_eq := hu_hl.eq_of_matchesHalfLineLp one_le_two ENNReal.ofNat_ne_top
    (matchesHalfLineLp_const 2 u_star)
  rcases hne with h | h | h | h
  · exact h hv_eq.1
  · exact h hv_eq.2
  · exact h hu_eq.1
  · exact h hu_eq.2

end InitialDataSharpness

end PaperLib.CompressibleNavierStokes
