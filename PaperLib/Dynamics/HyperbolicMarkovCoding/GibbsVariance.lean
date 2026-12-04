module

public import PaperLib.Dynamics.Hyperbolic.Livsic
public import PaperLib.Dynamics.HyperbolicMarkovCoding.GibbsCorrelation
public import PaperLib.Dynamics.HyperbolicMarkovCoding.HolderAlgebra
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Spectral-Gap Poisson Equation, Green–Kubo Asymptotic Variance, and Coboundary Rigidity

For a Ruelle–Gibbs equilibrium `(lam, h, m, ν, νHat)` of a one-sided $\rho$-Hölder potential `ψ` on
a finite-alphabet topological Markov shift `OneSidedMarkovSpace T`, this module constructs the
spectral-gap Poisson resolvent `poissonOneSided` and Gordin's martingale-difference defect
`gordinDefect`, proves the convergence of `(1 / n) * Var_ν(S_n f)` and the Green–Kubo asymptotic
variance formula, establishes the full TFAE rigidity characterization of $\sigma^2_\nu(f) = 0$
(Hölder coboundary, continuous coboundary, $L^2(\nu)$ coboundary, and periodic-orbit vanishing),
and deduces Bowen's Gibbs potential uniqueness theorem together with explicit Bernoulli variance
and coboundary witnesses.

## Main declarations
- Spectral-gap Poisson resolvent & Gordin defect:
  `Dynamics.poissonOneSided`, `Dynamics.poissonOneSided_def`, `Dynamics.poissonOneSided_zero`,
  `Dynamics.gordinDefect`, `Dynamics.gordinDefect_def`, `Dynamics.gordinDefect_zero`,
  `Dynamics.IsRuelleGibbsEquilibrium.isOneSidedHolder_inv_eigenfunc`,
  `Dynamics.IsRuelleGibbsEquilibrium.normalizedTransferOp_gordinDefect`,
  `Dynamics.IsRuelleGibbsEquilibrium.exists_oneSidedHolderNorm_normalizedTransferOp_le`,
  `Dynamics.IsRuelleGibbsEquilibrium.isOneSidedHolder_poissonOneSided`,
  `Dynamics.IsRuelleGibbsEquilibrium.poissonOneSided_sub_normalizedTransferOp`,
  `Dynamics.IsRuelleGibbsEquilibrium.isOneSidedHolder_gordinDefect`,
  `Dynamics.IsRuelleGibbsEquilibrium.integral_gordinDefect_mul_eq_zero`,
  `Dynamics.IsRuelleGibbsEquilibrium.integral_gordinDefect_sq_eq_greenKubo`.
- Green–Kubo asymptotic variance:
  `Dynamics.asymptoticVariance`, `Dynamics.asymptoticVariance_def`,
  `Dynamics.asymptoticVariance_eq_of_tendsto`, `Dynamics.asymptoticVariance_zero`,
  `Dynamics.IsRuelleGibbsEquilibrium.tendsto_variance_birkhoffSum_div`,
  `Dynamics.IsRuelleGibbsEquilibrium.asymptoticVariance_eq_gordin_l2_sq`,
  `Dynamics.IsRuelleGibbsEquilibrium.asymptoticVariance_nonneg`,
  `Dynamics.IsRuelleGibbsEquilibrium.asymptoticVariance_eq_greenKubo`.
- Variance-zero coboundary rigidity & Gibbs potential uniqueness:
  `Dynamics.IsRuelleGibbsEquilibrium.exists_isOneSidedHolder_coboundary_of_forall_isPeriodicPt`,
  `Dynamics.IsRuelleGibbsEquilibrium.asymptoticVariance_eq_zero_tfae`,
  `Dynamics.IsRuelleGibbsEquilibrium.gibbs_measure_eq_iff_cohomologous`,
  `Dynamics.asymptoticVariance_bernoulli_fin_two_cylinder_eq`,
  `Dynamics.asymptoticVariance_bernoulli_fin_two_cylinder_pos`,
  `Dynamics.asymptoticVariance_bernoulli_fin_two_coboundary_eq_zero`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Set Topology
open scoped ENNReal

namespace Dynamics

/-! ### 1. Spectral-Gap Poisson Equation and Green–Kubo Asymptotic Variance -/

section PoissonAndGreenKubo

/-- Asymptotic variance $\sigma^2_\mu(f) = \limsup_{n \to \infty} \frac{1}{n} \mathrm{Var}_\mu(S_n)$
of Birkhoff sums of an observable `f : X → ℝ` with respect to `T : X → X` and `μ`. -/
noncomputable def asymptoticVariance {X : Type*} [MeasurableSpace X] (T : X → X) (f : X → ℝ)
    (μ : Measure X) : ℝ :=
  sInf ((fun N : ℕ ↦
    sSup ((fun n : ℕ ↦
      (∫ x, (birkhoffSum T f n x - (n : ℝ) * ∫ y, f y ∂μ) ^ 2 ∂μ) / (n : ℝ)) '' Set.Ici N)) ''
    Set.Ici 1)

/-- Definitional unfolding of `Dynamics.asymptoticVariance`. -/
lemma asymptoticVariance_def {X : Type*} [MeasurableSpace X] (T : X → X) (f : X → ℝ)
    (μ : Measure X) :
    asymptoticVariance T f μ =
      sInf ((fun N : ℕ ↦
        sSup ((fun n : ℕ ↦
          (∫ x, (birkhoffSum T f n x - (n : ℝ) * ∫ y, f y ∂μ) ^ 2 ∂μ) / (n : ℝ)) '' Set.Ici N)) ''
        Set.Ici 1) := rfl

/-- If `(1 / n) * ∫ (S_n f - n ∫ f dμ)^2 dμ → L`, then `asymptoticVariance T f μ = L`. -/
theorem asymptoticVariance_eq_of_tendsto {X : Type*} [MeasurableSpace X] {T : X → X} {f : X → ℝ}
    {μ : Measure X} {L : ℝ}
    (ht : Tendsto (fun n : ℕ ↦
      (∫ x, (birkhoffSum T f n x - (n : ℝ) * ∫ y, f y ∂μ) ^ 2 ∂μ) / (n : ℝ)) atTop (𝓝 L)) :
    asymptoticVariance T f μ = L := by
  let a (n : ℕ) := (∫ x, (birkhoffSum T f n x - (n : ℝ) * ∫ y, f y ∂μ) ^ 2 ∂μ) / (n : ℝ)
  let S (N : ℕ) := sSup (a '' Set.Ici N)
  have hBdd (N : ℕ) : BddAbove (a '' Set.Ici N) := by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one
    refine ⟨max (L + 1) ((Finset.range (N₀ + 1)).sup' ⟨0, by simp⟩ a), ?_⟩
    rintro _ ⟨n, _, rfl⟩
    by_cases hn : N₀ ≤ n
    · exact (by linarith [(abs_lt.mp (Real.dist_eq (a n) L ▸ hN₀ n hn)).2] : a n ≤ L + 1).trans
        (le_max_left _ _)
    · exact (Finset.le_sup' a (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  have hge (ε : ℝ) (hε : 0 < ε) (N : ℕ) : L - ε ≤ S N := by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht ε hε
    have h1 := (abs_lt.mp (Real.dist_eq (a (max N N₀)) L ▸ hN₀ (max N N₀) (le_max_right _ _))).1
    exact (by linarith : L - ε ≤ a (max N N₀)).trans
      (le_csSup (hBdd N) ⟨max N N₀, Set.mem_Ici.mpr (le_max_left _ _), rfl⟩)
  have hbi : BddBelow (S '' Set.Ici 1) :=
    ⟨L - 1, by rintro _ ⟨k, _, rfl⟩; exact hge 1 zero_lt_one k⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht ε hε
    let N := max N₀ 1
    have hSN : S N ≤ L + ε := csSup_le ⟨a N, ⟨N, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ fun _ ⟨n, hn, hr⟩ ↦
      hr ▸ by linarith
        [(abs_lt.mp (Real.dist_eq (a n) L ▸ hN₀ n (le_trans (le_max_left _ _) hn))).2]
    exact (csInf_le hbi ⟨N, Set.mem_Ici.mpr (le_max_right N₀ 1), rfl⟩).trans hSN
  · have hle : L - ε ≤ asymptoticVariance T f μ :=
      le_csInf ⟨S 1, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ fun _ ⟨N, _, hr⟩ ↦ hr ▸ hge ε hε N
    linarith

/-- The asymptotic variance of the zero observable vanishes identically. -/
@[simp, grind =]
theorem asymptoticVariance_zero {X : Type*} [MeasurableSpace X] (T : X → X) (μ : Measure X) :
    asymptoticVariance T 0 μ = 0 := by
  refine asymptoticVariance_eq_of_tendsto ?_
  have h0 : (fun n : ℕ ↦
      (∫ x, (birkhoffSum T (0 : X → ℝ) n x - (n : ℝ) * ∫ y, (0 : X → ℝ) y ∂μ) ^ 2 ∂μ) /
        (n : ℝ)) = 0 := by
    ext n; simp [birkhoffSum]
  rw [h0]
  exact tendsto_const_nhds

private lemma integrable_of_abs_le_var {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Integrable f μ :=
  .of_bound hf.aestronglyMeasurable B (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hB x))

/-- The spectral-gap Poisson resolvent `u(x) = ∑' n : ℕ, (L̃^[n] f(x) - ∫ f dν)` solving
`(I - L̃) u = f - ∫ f dν` in `OneSidedHolder ρ T`. -/
noncomputable def poissonOneSided {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (T : ι → ι → Prop) (ψ : OneSidedMarkovSpace T → ℝ) (lam : ℝ)
    (h : OneSidedMarkovSpace T → ℝ) (ν : Measure (OneSidedMarkovSpace T))
    (f : OneSidedMarkovSpace T → ℝ) (x : OneSidedMarkovSpace T) : ℝ :=
  ∑' n : ℕ, ((normalizedTransferOp T ψ lam h)^[n] f x - ∫ y, f y ∂ν)

/-- Definitional unfolding of `Dynamics.poissonOneSided`. -/
lemma poissonOneSided_def {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (T : ι → ι → Prop) (ψ : OneSidedMarkovSpace T → ℝ) (lam : ℝ)
    (h : OneSidedMarkovSpace T → ℝ) (ν : Measure (OneSidedMarkovSpace T))
    (f : OneSidedMarkovSpace T → ℝ) (x : OneSidedMarkovSpace T) :
    poissonOneSided T ψ lam h ν f x =
      ∑' n : ℕ, ((normalizedTransferOp T ψ lam h)^[n] f x - ∫ y, f y ∂ν) := rfl

/-- Gordin's martingale-difference defect
`gordinDefect = poissonOneSided f - L̃ (poissonOneSided f) ∘ σ_T^+`,
satisfying `f - ∫ f dν = gordinDefect + (v ∘ σ_T^+ - v)` with `v = L̃ (poissonOneSided f)` and
`L̃ gordinDefect = 0`. -/
noncomputable def gordinDefect {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (T : ι → ι → Prop) (ψ : OneSidedMarkovSpace T → ℝ) (lam : ℝ)
    (h : OneSidedMarkovSpace T → ℝ) (ν : Measure (OneSidedMarkovSpace T))
    (f : OneSidedMarkovSpace T → ℝ) (x : OneSidedMarkovSpace T) : ℝ :=
  poissonOneSided T ψ lam h ν f x -
    normalizedTransferOp T ψ lam h (poissonOneSided T ψ lam h ν f) (oneSidedMarkovShift T x)

/-- Definitional unfolding of `Dynamics.gordinDefect`. -/
lemma gordinDefect_def {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (T : ι → ι → Prop) (ψ : OneSidedMarkovSpace T → ℝ) (lam : ℝ)
    (h : OneSidedMarkovSpace T → ℝ) (ν : Measure (OneSidedMarkovSpace T))
    (f : OneSidedMarkovSpace T → ℝ) (x : OneSidedMarkovSpace T) :
    gordinDefect T ψ lam h ν f x =
      poissonOneSided T ψ lam h ν f x -
        normalizedTransferOp T ψ lam h (poissonOneSided T ψ lam h ν f)
          (oneSidedMarkovShift T x) := rfl

private lemma normalizedTransferOp_zero_eq {ι : Type*} [Fintype ι]
    (T : ι → ι → Prop) (ψ : OneSidedMarkovSpace T → ℝ) (lam : ℝ)
    (h : OneSidedMarkovSpace T → ℝ) :
    normalizedTransferOp T ψ lam h 0 = 0 := by
  ext x
  rw [normalizedTransferOp_def, show (fun y ↦ h y * (0 : OneSidedMarkovSpace T → ℝ) y) = 0 from
    funext fun _ ↦ mul_zero _, sftTransferOp_apply, sftBranchTransferOp_def]
  simp

/-- The spectral-gap Poisson resolvent of the zero observable vanishes identically. -/
@[simp, grind =]
theorem poissonOneSided_zero {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (T : ι → ι → Prop) (ψ : OneSidedMarkovSpace T → ℝ) (lam : ℝ)
    (h : OneSidedMarkovSpace T → ℝ) (ν : Measure (OneSidedMarkovSpace T))
    (x : OneSidedMarkovSpace T) :
    poissonOneSided T ψ lam h ν 0 x = 0 := by
  have hiter : ∀ n : ℕ, (normalizedTransferOp T ψ lam h)^[n] 0 = 0 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, normalizedTransferOp_zero_eq]
  rw [poissonOneSided_def]
  simp [hiter]

/-- Gordin's martingale-difference defect of the zero observable vanishes identically. -/
@[simp, grind =]
theorem gordinDefect_zero {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (T : ι → ι → Prop) (ψ : OneSidedMarkovSpace T → ℝ) (lam : ℝ)
    (h : OneSidedMarkovSpace T → ℝ) (ν : Measure (OneSidedMarkovSpace T))
    (x : OneSidedMarkovSpace T) :
    gordinDefect T ψ lam h ν 0 x = 0 := by
  rw [gordinDefect_def, poissonOneSided_zero,
    show poissonOneSided T ψ lam h ν 0 = 0 from funext (poissonOneSided_zero T ψ lam h ν),
    normalizedTransferOp_zero_eq]
  simp

namespace IsRuelleGibbsEquilibrium

section NoSingleton

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
  {T : ι → ι → Prop} {ρ lam : ℝ} {ψ h : OneSidedMarkovSpace T → ℝ}
  {m ν : Measure (OneSidedMarkovSpace T)} {νHat : Measure (TwoSidedMarkovSpace T)}
  (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
include H

/-- `IsOneSidedHolder ρ` regularity of `1 / h`. -/
theorem isOneSidedHolder_inv_eigenfunc : IsOneSidedHolder ρ (fun x ↦ (h x)⁻¹) := by
  obtain ⟨c₀, hc₀, hlo⟩ := exists_pos_le_of_isOneSidedHolder H.isOneSidedHolder_eigenfunc
    H.rho_lt_one H.eigenfunc_pos
  have hS : ∀ x, |(h x)⁻¹| ≤ c₀⁻¹ := fun x ↦ by
    rw [abs_of_pos (inv_pos.mpr (H.eigenfunc_pos x))]; exact inv_anti₀ hc₀ (hlo x)
  have hH : ∀ (n : ℕ) (x y : OneSidedMarkovSpace T), OneSidedAgreesUpTo n x y →
      |(h x)⁻¹ - (h y)⁻¹| ≤ (c₀⁻¹ ^ 2 * oneSidedHolderSeminorm ρ h) * ρ ^ n := fun n x y hxy ↦ by
    have hx := H.eigenfunc_pos x; have hy := H.eigenfunc_pos y
    rw [inv_sub_inv hx.ne' hy.ne', abs_div, abs_mul, abs_of_pos hx, abs_of_pos hy, abs_sub_comm]
    calc |h x - h y| / (h x * h y)
        ≤ |h x - h y| / (c₀ * c₀) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hc₀ hc₀)
            (mul_le_mul (hlo x) (hlo y) hc₀.le hx.le)
      _ ≤ (oneSidedHolderSeminorm ρ h * ρ ^ n) / (c₀ * c₀) :=
          div_le_div_of_nonneg_right
            (abs_sub_le_oneSidedHolderSeminorm_mul_pow H.isOneSidedHolder_eigenfunc hxy)
            (mul_pos hc₀ hc₀).le
      _ = (c₀⁻¹ ^ 2 * oneSidedHolderSeminorm ρ h) * ρ ^ n := by ring
  exact (isOneSidedHolder_of_bounds H.rho_pos (inv_pos.mpr hc₀).le
    (mul_nonneg (sq_nonneg _) (oneSidedHolderSeminorm_nonneg H.rho_pos h)) hS hH).1

private lemma sum_branchWeight_ruelle_eq_one (x : OneSidedMarkovSpace T) :
    ∑ a : ι, branchWeight T (ruelleNormalizedWeight T ψ lam h) a x = 1 := by
  have h1 := sftBranchTransferOp_ruelleNormalizedWeight_eq (T := T) (ψ := ψ) (lam := lam)
    (fun y ↦ (H.eigenfunc_pos y).ne') (fun _ ↦ 1) x
  rw [normalizedTransferOp_one H.eigval_pos.ne' (fun y ↦ (H.eigenfunc_pos y).ne')
    H.sftTransferOp_eigenfunc x, sftBranchTransferOp_def] at h1
  rwa [show (∑ a : ι, branchWeight T (ruelleNormalizedWeight T ψ lam h) a x * 1) =
    ∑ a : ι, branchWeight T (ruelleNormalizedWeight T ψ lam h) a x from
    Finset.sum_congr rfl fun _ _ ↦ mul_one _] at h1

/-- Pointwise annihilation `L̃ (gordinDefect f) = 0`. -/
theorem normalizedTransferOp_gordinDefect (f : OneSidedMarkovSpace T → ℝ)
    (x : OneSidedMarkovSpace T) :
    normalizedTransferOp T ψ lam h (gordinDefect T ψ lam h ν f) x = 0 := by
  let g := ruelleNormalizedWeight T ψ lam h
  let u := poissonOneSided T ψ lam h ν f; let v := normalizedTransferOp T ψ lam h u
  rw [← sftBranchTransferOp_ruelleNormalizedWeight_eq (fun y ↦ (H.eigenfunc_pos y).ne'),
    sftBranchTransferOp_def]
  have hterm : ∀ a : ι,
      branchWeight T g a x * gordinDefect T ψ lam h ν f (oneSidedInverseBranch T a x) =
        branchWeight T g a x * u (oneSidedInverseBranch T a x) -
          branchWeight T g a x * v x := fun a ↦ by
    by_cases hx : x ∈ oneSidedBranchDomain T a
    · dsimp [gordinDefect, u, v]; rw [oneSidedMarkovShift_oneSidedInverseBranch hx]; ring
    · rw [branchWeight_of_notMem hx, zero_mul, zero_mul, zero_mul, sub_self]
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_branchWeight_ruelle_eq_one H x, one_mul, ← sftBranchTransferOp_def,
    sftBranchTransferOp_ruelleNormalizedWeight_eq (fun y ↦ (H.eigenfunc_pos y).ne')]
  exact sub_self (v x)

end NoSingleton

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
  [MeasurableSingletonClass ι]
  {T : ι → ι → Prop} {ρ lam : ℝ} {ψ h : OneSidedMarkovSpace T → ℝ}
  {m ν : Measure (OneSidedMarkovSpace T)} {νHat : Measure (TwoSidedMarkovSpace T)}
  (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
include H

private lemma integrable_sq_of_holder {g : OneSidedMarkovSpace T → ℝ} (hg : IsOneSidedHolder ρ g)
    (μ : Measure (OneSidedMarkovSpace T)) [IsFiniteMeasure μ] :
    Integrable (fun x ↦ g x ^ 2) μ := by
  rw [show (fun x ↦ g x ^ 2) = g * g from funext fun _ ↦ sq _]
  exact (hg.mul hg).integrable H.rho_lt_one μ

/-- Exponential decay of `L̃^[n] f - ∫ f dν` in `oneSidedHolderNorm ρ`. -/
theorem exists_oneSidedHolderNorm_normalizedTransferOp_le :
    ∃ K : ℝ, 0 < K ∧ ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (f : OneSidedMarkovSpace T → ℝ), IsOneSidedHolder ρ f →
        ∀ n : ℕ,
          IsOneSidedHolder ρ (fun x ↦
              (normalizedTransferOp T ψ lam h)^[n] f x - ∫ y, f y ∂ν) ∧
            oneSidedHolderNorm ρ (fun x ↦
              (normalizedTransferOp T ψ lam h)^[n] f x - ∫ y, f y ∂ν) ≤
              K * θ ^ n * oneSidedHolderNorm ρ f := by
  have := H.isProbabilityMeasure_m; have := H.isProbabilityMeasure_nu
  have hh_inv : IsOneSidedHolder ρ (fun x ↦ (h x)⁻¹) := isOneSidedHolder_inv_eigenfunc H
  obtain ⟨C, _, θ, ⟨hθ0, hθ1⟩, hgap⟩ := H.spectral_gap
  let K : ℝ := max (oneSidedHolderNorm ρ (fun x ↦ (h x)⁻¹)) 1 * (C + 1) *
    max (oneSidedHolderNorm ρ h) 1
  refine ⟨K, by positivity, θ, ⟨hθ0, hθ1⟩, fun f hf n ↦ ?_⟩
  let D (z : OneSidedMarkovSpace T) : ℝ :=
    lam⁻¹ ^ n * (sftTransferOp T ψ)^[n] (h * f) z - (∫ y, (h * f) y ∂m) * h z
  have hiter_hol : ∀ k : ℕ, IsOneSidedHolder ρ ((sftTransferOp T ψ)^[k] (h * f)) := fun k ↦ by
    induction k with
    | zero => exact H.isOneSidedHolder_eigenfunc.mul hf
    | succ r ihr =>
      rw [Function.iterate_succ_apply',
        show sftTransferOp T ψ ((sftTransferOp T ψ)^[r] (h * f)) =
          sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)) ((sftTransferOp T ψ)^[r] (h * f)) from
          funext fun x ↦ sftTransferOp_apply T ψ _ x]
      exact (isOneSidedHolder_sftBranchTransferOp H.rho_pos H.rho_lt_one
        H.isOneSidedHolder_potential ihr).1
  have hD_hol : IsOneSidedHolder ρ D :=
    ((hiter_hol n).smul (lam⁻¹ ^ n)).sub (H.isOneSidedHolder_eigenfunc.smul (∫ y, (h * f) y ∂m))
  have hid : (fun x ↦ (normalizedTransferOp T ψ lam h)^[n] f x - ∫ y, f y ∂ν) =
      (fun x ↦ (h x)⁻¹) * D := funext fun x ↦ by
    dsimp only [Pi.mul_apply, D]
    rw [normalizedTransferOp_iterate_eq (fun y ↦ (H.eigenfunc_pos y).ne'), H.integral_nu_eq]
    have hx := (H.eigenfunc_pos x).ne'
    change lam⁻¹ ^ n * (h x)⁻¹ * (sftTransferOp T ψ)^[n] (h * f) x - ∫ y, h y * f y ∂m =
      (h x)⁻¹ * (lam⁻¹ ^ n * (sftTransferOp T ψ)^[n] (h * f) x - (∫ y, h y * f y ∂m) * h x)
    field_simp [hx]
  rw [hid]
  refine ⟨hh_inv.mul hD_hol, ?_⟩
  have hD_norm : oneSidedHolderNorm ρ D ≤ (C + 1) * θ ^ n * oneSidedHolderNorm ρ (h * f) :=
    (hgap (h * f) (H.isOneSidedHolder_eigenfunc.mul hf) n).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hθ0.le n))
        (oneSidedHolderNorm_nonneg H.rho_pos _))
  calc oneSidedHolderNorm ρ ((fun x ↦ (h x)⁻¹) * D)
      ≤ oneSidedHolderNorm ρ (fun x ↦ (h x)⁻¹) * oneSidedHolderNorm ρ D :=
        oneSidedHolderNorm_mul_le hh_inv hD_hol
    _ ≤ max (oneSidedHolderNorm ρ (fun x ↦ (h x)⁻¹)) 1 *
          ((C + 1) * θ ^ n * (max (oneSidedHolderNorm ρ h) 1 * oneSidedHolderNorm ρ f)) := by
        refine mul_le_mul (le_max_left _ 1) ?_ (oneSidedHolderNorm_nonneg H.rho_pos D)
          (by positivity)
        exact hD_norm.trans (mul_le_mul_of_nonneg_left
          ((oneSidedHolderNorm_mul_le H.isOneSidedHolder_eigenfunc hf).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ 1) (oneSidedHolderNorm_nonneg H.rho_pos f)))
          (by positivity))
    _ = K * θ ^ n * oneSidedHolderNorm ρ f := by dsimp [K]; ring

/-- **Hölder regularity of the Poisson solution `poissonOneSided`**: for every `ρ`-Hölder
observable `f`, `poissonOneSided T ψ lam h ν f` is `ρ`-Hölder. -/
theorem isOneSidedHolder_poissonOneSided {f : OneSidedMarkovSpace T → ℝ}
    (hf : IsOneSidedHolder ρ f) : IsOneSidedHolder ρ (poissonOneSided T ψ lam h ν f) := by
  obtain ⟨K, hK0, θ, ⟨hθ0, hθ1⟩, hgap⟩ := exists_oneSidedHolderNorm_normalizedTransferOp_le H
  let t (n : ℕ) (x : OneSidedMarkovSpace T) : ℝ :=
    (normalizedTransferOp T ψ lam h)^[n] f x - ∫ y, f y ∂ν
  have ht_hol : ∀ n : ℕ, IsOneSidedHolder ρ (t n) := fun n ↦ (hgap f hf n).1
  have ht_norm : ∀ n : ℕ, oneSidedHolderNorm ρ (t n) ≤ (K * oneSidedHolderNorm ρ f) * θ ^ n :=
    fun n ↦ (hgap f hf n).2.trans_eq (by ring)
  have hgeom : Summable (fun n : ℕ ↦ (K * oneSidedHolderNorm ρ f) * θ ^ n) :=
    (summable_geometric_of_lt_one hθ0.le hθ1).mul_left _
  let B : ℝ := ∑' n : ℕ, (K * oneSidedHolderNorm ρ f) * θ ^ n
  have hB_nn : 0 ≤ B := tsum_nonneg fun n ↦
    mul_nonneg (mul_nonneg hK0.le (oneSidedHolderNorm_nonneg H.rho_pos f)) (pow_nonneg hθ0.le n)
  have habs_le : ∀ (z : OneSidedMarkovSpace T) (n : ℕ),
      ‖t n z‖ ≤ (K * oneSidedHolderNorm ρ f) * θ ^ n := fun z n ↦ by
    rw [Real.norm_eq_abs]
    exact ((abs_apply_le_oneSidedSupNorm (ht_hol n) z).trans
      (le_add_of_nonneg_right (oneSidedHolderSeminorm_nonneg H.rho_pos _))).trans (ht_norm n)
  have hsup_le : ∀ x : OneSidedMarkovSpace T, |poissonOneSided T ψ lam h ν f x| ≤ B := fun x ↦ by
    have hs : Summable (fun n : ℕ ↦ ‖t n x‖) :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (habs_le x) hgeom
    rw [poissonOneSided_def, ← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (habs_le x) hgeom)
  have hvar_le : ∀ (m : ℕ) (x y : OneSidedMarkovSpace T), OneSidedAgreesUpTo m x y →
      |poissonOneSided T ψ lam h ν f x - poissonOneSided T ψ lam h ν f y| ≤ B * ρ ^ m := by
    intro m x y hxy
    have hpt : ∀ z, Summable (fun n : ℕ ↦ t n z) := fun z ↦ .of_norm_bounded hgeom (habs_le z)
    have hdiff_le : ∀ n : ℕ, ‖t n x - t n y‖ ≤ ((K * oneSidedHolderNorm ρ f) * θ ^ n) * ρ ^ m :=
      fun n ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_sub_le_oneSidedHolderSeminorm_mul_pow (ht_hol n) hxy).trans
          (mul_le_mul_of_nonneg_right
            ((le_add_of_nonneg_left (oneSidedSupNorm_nonneg _)).trans (ht_norm n))
            (pow_nonneg H.rho_pos.le m))
    have hs : Summable (fun n : ℕ ↦ ‖t n x - t n y‖) :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdiff_le (hgeom.mul_right (ρ ^ m))
    rw [poissonOneSided_def, poissonOneSided_def, ← (hpt x).tsum_sub (hpt y), ← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hs).trans
      ((hs.tsum_le_tsum hdiff_le (hgeom.mul_right (ρ ^ m))).trans_eq tsum_mul_right)
  exact (isOneSidedHolder_of_bounds H.rho_pos hB_nn hB_nn hsup_le hvar_le).1

/-- **Transfer-operator Poisson equation**: `(I - L̃)(poissonOneSided f) = f - ∫ f dν`. -/
theorem poissonOneSided_sub_normalizedTransferOp {f : OneSidedMarkovSpace T → ℝ}
    (hf : IsOneSidedHolder ρ f) (x : OneSidedMarkovSpace T) :
    poissonOneSided T ψ lam h ν f x -
        normalizedTransferOp T ψ lam h (poissonOneSided T ψ lam h ν f) x =
      f x - ∫ y, f y ∂ν := by
  have := H.isProbabilityMeasure_nu
  obtain ⟨K, _, θ, ⟨hθ0, hθ1⟩, hgap⟩ := exists_oneSidedHolderNorm_normalizedTransferOp_le H
  let g := ruelleNormalizedWeight T ψ lam h; let Lnorm := normalizedTransferOp T ψ lam h
  have hsum_pt : ∀ z : OneSidedMarkovSpace T,
      Summable (fun n : ℕ ↦ Lnorm^[n] f z - ∫ y, f y ∂ν) := fun z ↦
    .of_norm_bounded
      ((summable_geometric_of_lt_one hθ0.le hθ1).mul_left (K * oneSidedHolderNorm ρ f))
      fun n ↦ by
        rw [Real.norm_eq_abs]
        exact ((abs_apply_le_oneSidedSupNorm (hgap f hf n).1 z).trans
          (le_add_of_nonneg_right (oneSidedHolderSeminorm_nonneg H.rho_pos _))).trans
          ((hgap f hf n).2.trans_eq (by ring))
  rw [← sftBranchTransferOp_ruelleNormalizedWeight_eq (fun y ↦ (H.eigenfunc_pos y).ne'),
    sftBranchTransferOp_def]
  have hL_tsum :
      (∑ a : ι, branchWeight T g a x *
        poissonOneSided T ψ lam h ν f (oneSidedInverseBranch T a x))
      = ∑' n : ℕ, (Lnorm^[n + 1] f x - ∫ y, f y ∂ν) := by
    simp_rw [poissonOneSided_def, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun a _ ↦ (hsum_pt (oneSidedInverseBranch T a x)).mul_left _]
    refine tsum_congr fun n ↦ ?_
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [sum_branchWeight_ruelle_eq_one H x, one_mul, ← sftBranchTransferOp_def,
      sftBranchTransferOp_ruelleNormalizedWeight_eq (fun y ↦ (H.eigenfunc_pos y).ne')]
    exact congrArg (· - ∫ y, f y ∂ν) (congrFun (Function.iterate_succ_apply' Lnorm n f) x).symm
  rw [hL_tsum, poissonOneSided_def, (hsum_pt x).tsum_eq_zero_add, Function.iterate_zero_apply]
  ring

/-- `gordinDefect T ψ lam h ν f` is `ρ`-Hölder whenever `f` is `ρ`-Hölder. -/
theorem isOneSidedHolder_gordinDefect {f : OneSidedMarkovSpace T → ℝ}
    (hf : IsOneSidedHolder ρ f) : IsOneSidedHolder ρ (gordinDefect T ψ lam h ν f) := by
  have hu := isOneSidedHolder_poissonOneSided H hf
  have hLu : IsOneSidedHolder ρ
      (normalizedTransferOp T ψ lam h (poissonOneSided T ψ lam h ν f)) := by
    rw [show normalizedTransferOp T ψ lam h (poissonOneSided T ψ lam h ν f) =
      fun x ↦ poissonOneSided T ψ lam h ν f x - (f x - ∫ y, f y ∂ν) from
      funext fun x ↦ by linarith [poissonOneSided_sub_normalizedTransferOp H hf x]]
    exact hu.sub (hf.sub (isOneSidedHolder_const H.rho_pos _))
  exact hu.sub hLu.comp_oneSidedMarkovShift

/-- Orthogonality of shifted Gordin defects: for `j < k`,
`∫ x, gordinDefect f ((σ_T^+)^[j] x) * gordinDefect f ((σ_T^+)^[k] x) ∂ν = 0`. -/
theorem integral_gordinDefect_mul_eq_zero {f : OneSidedMarkovSpace T → ℝ}
    (hf : IsOneSidedHolder ρ f) {j k : ℕ} (hjk : j < k) :
    ∫ x, gordinDefect T ψ lam h ν f ((oneSidedMarkovShift T)^[j] x) *
      gordinDefect T ψ lam h ν f ((oneSidedMarkovShift T)^[k] x) ∂ν = 0 := by
  have := H.isProbabilityMeasure_nu; have hν_mp := H.measurePreserving_oneSidedMarkovShift_nu
  let φ := gordinDefect T ψ lam h ν f
  have hφ_hol := isOneSidedHolder_gordinDefect H hf
  have hφ_m := hφ_hol.measurable H.rho_lt_one
  have hφ_bd : ∃ B : ℝ, ∀ x, |φ x| ≤ B := ⟨oneSidedSupNorm φ, abs_apply_le_oneSidedSupNorm hφ_hol⟩
  let d := k - j
  have hd_pos : 1 ≤ d := by omega
  have hk_eq : k = d + j := by omega
  let F (y : OneSidedMarkovSpace T) : ℝ := φ y * φ ((oneSidedMarkovShift T)^[d] y)
  have hF_m : Measurable F := hφ_m.mul (hφ_m.comp ((measurable_oneSidedMarkovShift T).iterate d))
  have hcomp : ∫ x, φ ((oneSidedMarkovShift T)^[j] x) * φ ((oneSidedMarkovShift T)^[k] x) ∂ν =
      ∫ y, F y ∂ν := by
    have hfn : (fun x ↦ φ ((oneSidedMarkovShift T)^[j] x) * φ ((oneSidedMarkovShift T)^[k] x)) =
        fun x ↦ F ((oneSidedMarkovShift T)^[j] x) := funext fun x ↦ by
      dsimp [F]; rw [hk_eq, Function.iterate_add_apply]
    rw [hfn, ← integral_map ((measurable_oneSidedMarkovShift T).iterate j).aemeasurable
      hF_m.aestronglyMeasurable, (hν_mp.iterate j).map_eq]
  rw [hcomp]; dsimp [F]
  rw [← H.integral_normalizedTransferOp_iterate_mul hφ_m hφ_bd hφ_m hφ_bd d]
  have hzero : (normalizedTransferOp T ψ lam h)^[d] φ = 0 := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hd_pos
    rw [hr, add_comm 1 r, Function.iterate_succ_apply,
      show normalizedTransferOp T ψ lam h φ = 0 from funext (normalizedTransferOp_gordinDefect H f)]
    clear hd_pos hk_eq hr d F hF_m hcomp
    induction r with
    | zero => rfl
    | succ s ihs =>
      rw [Function.iterate_succ_apply', ihs]; ext x
      rw [← sftBranchTransferOp_ruelleNormalizedWeight_eq (fun y ↦ (H.eigenfunc_pos y).ne'),
        sftBranchTransferOp_def]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  rw [hzero]; simp

/-- **Convergence of `(1 / n) * Var_ν(S_n f)`**: for every `ρ`-Hölder observable `f`,
`(∫ x, (birkhoffSum (oneSidedMarkovShift T) f n x - n * ∫ y, f y ∂ν)^2 ∂ν) / n` converges as
`n → ∞` to `∫ x, (gordinDefect T ψ lam h ν f x)^2 ∂ν`. -/
theorem tendsto_variance_birkhoffSum_div {f : OneSidedMarkovSpace T → ℝ}
    (hf : IsOneSidedHolder ρ f) :
    Tendsto (fun n : ℕ ↦
        (∫ x, (birkhoffSum (oneSidedMarkovShift T) f n x - (n : ℝ) * ∫ y, f y ∂ν) ^ 2 ∂ν) /
          (n : ℝ))
      atTop (𝓝 (∫ x, gordinDefect T ψ lam h ν f x ^ 2 ∂ν)) := by
  have := H.isProbabilityMeasure_nu; have hν_mp := H.measurePreserving_oneSidedMarkovShift_nu
  let σ₁ := oneSidedMarkovShift T
  let f₀ : OneSidedMarkovSpace T → ℝ := fun x ↦ f x - ∫ y, f y ∂ν
  let u := poissonOneSided T ψ lam h ν f; let v := normalizedTransferOp T ψ lam h u
  let φ := gordinDefect T ψ lam h ν f
  have hu_hol : IsOneSidedHolder ρ u := isOneSidedHolder_poissonOneSided H hf
  have hf₀_hol : IsOneSidedHolder ρ f₀ := hf.sub (isOneSidedHolder_const H.rho_pos _)
  have hpois : ∀ x, u x - v x = f₀ x := poissonOneSided_sub_normalizedTransferOp H hf
  have hv_hol : IsOneSidedHolder ρ v :=
    (show v = u - f₀ from funext fun x ↦ by dsimp [Pi.sub_apply]; linarith [hpois x]) ▸
      hu_hol.sub hf₀_hol
  have hφ_hol : IsOneSidedHolder ρ φ := isOneSidedHolder_gordinDefect H hf
  have hφ_m : Measurable φ := hφ_hol.measurable H.rho_lt_one
  have hv_m : Measurable v := hv_hol.measurable H.rho_lt_one
  have hbirk_eq : ∀ (n : ℕ) (x : OneSidedMarkovSpace T),
      birkhoffSum σ₁ f n x - (n : ℝ) * ∫ y, f y ∂ν =
        birkhoffSum σ₁ φ n x + (v (σ₁^[n] x) - v x) := fun n x ↦ by
    have h1 : birkhoffSum σ₁ f n x - (n : ℝ) * ∫ y, f y ∂ν = birkhoffSum σ₁ f₀ n x := by
      dsimp [f₀, birkhoffSum]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : f₀ = φ + (fun y ↦ v (σ₁ y) - v y) := funext fun y ↦ by
      dsimp [φ, gordinDefect, u, v, Pi.add_apply]; linarith [hpois y]
    rw [h1, h2, birkhoffSum_add_apply, IsDiscreteCoboundaryWith.birkhoffSum_eq (fun _ ↦ rfl) n x]
  have hSn_m : ∀ k : ℕ, Measurable (birkhoffSum σ₁ φ k) := fun k ↦
    Finset.measurable_sum _ fun j _ ↦ hφ_m.comp ((measurable_oneSidedMarkovShift T).iterate j)
  have hSn_bd : ∀ (k : ℕ) (x : OneSidedMarkovSpace T),
      |birkhoffSum σ₁ φ k x| ≤ (k : ℝ) * oneSidedSupNorm φ := fun k x ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.range k, |φ (σ₁^[j] x)|
        ≤ ∑ _j ∈ Finset.range k, oneSidedSupNorm φ :=
          Finset.sum_le_sum fun j _ ↦ abs_apply_le_oneSidedSupNorm hφ_hol _
      _ = (k : ℝ) * oneSidedSupNorm φ := by simp
  have hSn2_int : ∀ k : ℕ, Integrable (fun x ↦ birkhoffSum σ₁ φ k x ^ 2) ν := fun k ↦
    integrable_of_abs_le_var ((hSn_m k).pow_const 2)
      (B := ((k : ℝ) * oneSidedSupNorm φ) ^ 2) fun x ↦ by
        rw [abs_pow, sq_le_sq, abs_abs,
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (oneSidedSupNorm_nonneg φ))]
        exact hSn_bd k x
  have hmart_sq : ∀ n : ℕ,
      ∫ x, birkhoffSum σ₁ φ n x ^ 2 ∂ν = (n : ℝ) * ∫ x, φ x ^ 2 ∂ν := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      have hφk_m : Measurable (fun x ↦ φ (σ₁^[k] x)) :=
        hφ_m.comp ((measurable_oneSidedMarkovShift T).iterate k)
      have hφk_bd : ∀ x, |φ (σ₁^[k] x)| ≤ oneSidedSupNorm φ :=
        fun _ ↦ abs_apply_le_oneSidedSupNorm hφ_hol _
      have hterm_int : ∀ j : ℕ, Integrable (fun x ↦ φ (σ₁^[j] x) * φ (σ₁^[k] x)) ν := fun j ↦
        integrable_of_abs_le_var
          ((hφ_m.comp ((measurable_oneSidedMarkovShift T).iterate j)).mul hφk_m)
          (B := oneSidedSupNorm φ * oneSidedSupNorm φ) fun x ↦ by
            rw [abs_mul]
            exact mul_le_mul (abs_apply_le_oneSidedSupNorm hφ_hol _) (hφk_bd x)
              (abs_nonneg _) (oneSidedSupNorm_nonneg φ)
      have horth : ∫ x, birkhoffSum σ₁ φ k x * φ (σ₁^[k] x) ∂ν = 0 := by
        have hrec : ∀ m ≤ k, (∫ x, (∑ j ∈ Finset.range m, φ (σ₁^[j] x) * φ (σ₁^[k] x)) ∂ν) = 0 ∧
            Integrable (fun x ↦ ∑ j ∈ Finset.range m, φ (σ₁^[j] x) * φ (σ₁^[k] x)) ν := by
          intro m hm; induction m with
          | zero => simp
          | succ r ihr =>
            obtain ⟨h0, hint⟩ := ihr (Nat.le_of_succ_le hm)
            simp_rw [Finset.sum_range_succ]
            exact ⟨by rw [integral_add hint (hterm_int r), h0, zero_add]; exact
              integral_gordinDefect_mul_eq_zero H hf (Nat.lt_of_succ_le hm),
              hint.add (hterm_int r)⟩
        simpa only [birkhoffSum, Finset.sum_mul] using (hrec k le_rfl).1
      have hsq_k : ∫ x, φ (σ₁^[k] x) ^ 2 ∂ν = ∫ x, φ x ^ 2 ∂ν := by
        rw [← integral_map ((measurable_oneSidedMarkovShift T).iterate k).aemeasurable
          (hφ_m.pow_const 2).aestronglyMeasurable, (hν_mp.iterate k).map_eq]
      have hcr_int : Integrable (fun x ↦ birkhoffSum σ₁ φ k x * φ (σ₁^[k] x)) ν :=
        integrable_of_abs_le_var ((hSn_m k).mul hφk_m)
          (B := ((k : ℝ) * oneSidedSupNorm φ) * oneSidedSupNorm φ) fun x ↦ by
            rw [abs_mul]
            exact mul_le_mul (hSn_bd k x) (hφk_bd x) (abs_nonneg _)
              (mul_nonneg (Nat.cast_nonneg k) (oneSidedSupNorm_nonneg φ))
      have hφk2_int : Integrable (fun x ↦ φ (σ₁^[k] x) ^ 2) ν :=
        integrable_of_abs_le_var (hφk_m.pow_const 2) (B := oneSidedSupNorm φ ^ 2) fun x ↦ by
          rw [abs_pow, sq_le_sq, abs_abs, abs_of_nonneg (oneSidedSupNorm_nonneg φ)]
          exact hφk_bd x
      have hexp : (fun x ↦ birkhoffSum σ₁ φ (k + 1) x ^ 2) =
          fun x ↦ (birkhoffSum σ₁ φ k x ^ 2 + 2 * (birkhoffSum σ₁ φ k x * φ (σ₁^[k] x))) +
            φ (σ₁^[k] x) ^ 2 := funext fun x ↦ by rw [birkhoffSum_succ_apply]; ring
      rw [hexp,
        integral_add (f := fun x ↦ birkhoffSum σ₁ φ k x ^ 2 +
            2 * (birkhoffSum σ₁ φ k x * φ (σ₁^[k] x)))
          (g := fun x ↦ φ (σ₁^[k] x) ^ 2) ((hSn2_int k).add (hcr_int.const_mul 2)) hφk2_int,
        integral_add (f := fun x ↦ birkhoffSum σ₁ φ k x ^ 2)
          (g := fun x ↦ 2 * (birkhoffSum σ₁ φ k x * φ (σ₁^[k] x))) (hSn2_int k)
          (hcr_int.const_mul 2),
        integral_const_mul, horth, ih, hsq_k]
      push_cast; ring
  let Mv := 2 * oneSidedSupNorm v
  have hMv_nn : 0 ≤ Mv := mul_nonneg zero_le_two (oneSidedSupNorm_nonneg v)
  have hR_bd : ∀ (n : ℕ) (x : OneSidedMarkovSpace T), |v (σ₁^[n] x) - v x| ≤ Mv := fun _ _ ↦
    ((abs_sub _ _).trans (add_le_add (abs_apply_le_oneSidedSupNorm hv_hol _)
      (abs_apply_le_oneSidedSupNorm hv_hol _))).trans_eq (two_mul _).symm
  let Mφ := ∫ x, φ x ^ 2 ∂ν
  have herr_bound : ∀ n : ℕ, 1 ≤ n →
      |(∫ x, (birkhoffSum σ₁ f n x - (n : ℝ) * ∫ y, f y ∂ν) ^ 2 ∂ν) / (n : ℝ) - Mφ| ≤
        (2 * Mv * Real.sqrt Mφ) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) + Mv ^ 2 * (n : ℝ)⁻¹ := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let A (x : OneSidedMarkovSpace T) := birkhoffSum σ₁ φ n x
    let R (x : OneSidedMarkovSpace T) := v (σ₁^[n] x) - v x
    have hR_m : Measurable R := (hv_m.comp ((measurable_oneSidedMarkovShift T).iterate n)).sub hv_m
    have hA2_int : Integrable (fun x ↦ A x ^ 2) ν := hSn2_int n
    have hAR_int : Integrable (fun x ↦ A x * R x) ν :=
      integrable_of_abs_le_var ((hSn_m n).mul hR_m) (B := ((n : ℝ) * oneSidedSupNorm φ) * Mv)
        fun x ↦ by
          rw [abs_mul]
          exact mul_le_mul (hSn_bd n x) (hR_bd n x) (abs_nonneg _)
            (mul_nonneg hn_pos.le (oneSidedSupNorm_nonneg φ))
    have hR2_int : Integrable (fun x ↦ R x ^ 2) ν :=
      integrable_of_abs_le_var (hR_m.pow_const 2) (B := Mv ^ 2) fun x ↦ by
        rw [abs_pow, sq_le_sq, abs_abs, abs_of_nonneg hMv_nn]; exact hR_bd n x
    have hA_abs_int : Integrable (fun x ↦ |A x|) ν :=
      integrable_of_abs_le_var (continuous_abs.measurable.comp (hSn_m n))
        (B := (n : ℝ) * oneSidedSupNorm φ) fun x ↦ by rw [abs_abs]; exact hSn_bd n x
    let μA := ∫ x, |A x| ∂ν
    have hμA_nn : 0 ≤ μA := integral_nonneg fun _ ↦ abs_nonneg _
    have hcs : μA ≤ Real.sqrt n * Real.sqrt Mφ := by
      have hquad : 0 ≤ ∫ x, (|A x| - μA) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
      have hexp_q : (fun x ↦ (|A x| - μA) ^ 2) =
          fun x ↦ (A x ^ 2 - (2 * μA) * |A x|) + μA ^ 2 :=
        funext fun x ↦ by have : |A x| ^ 2 = A x ^ 2 := sq_abs (A x); linarith
      rw [hexp_q,
        integral_add (f := fun x ↦ A x ^ 2 - (2 * μA) * |A x|) (g := fun _ ↦ μA ^ 2)
          (hA2_int.sub (hA_abs_int.const_mul (2 * μA))) (integrable_const _),
        integral_sub (f := fun x ↦ A x ^ 2) (g := fun x ↦ (2 * μA) * |A x|)
          hA2_int (hA_abs_int.const_mul (2 * μA)),
        integral_const_mul, integral_const, probReal_univ, one_smul] at hquad
      change 0 ≤ ∫ x, A x ^ 2 ∂ν - 2 * μA * μA + μA ^ 2 at hquad
      calc μA = Real.sqrt (μA ^ 2) := (Real.sqrt_sq hμA_nn).symm
        _ ≤ Real.sqrt ((n : ℝ) * Mφ) := Real.sqrt_le_sqrt (by linarith [hmart_sq n])
        _ = Real.sqrt n * Real.sqrt Mφ := Real.sqrt_mul hn_pos.le Mφ
    have hAR_le : |∫ x, A x * R x ∂ν| ≤ Mv * (Real.sqrt n * Real.sqrt Mφ) := by
      calc |∫ x, A x * R x ∂ν|
          ≤ ∫ x, |A x * R x| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ x, Mv * |A x| ∂ν :=
            integral_mono hAR_int.abs (hA_abs_int.const_mul Mv) fun x ↦ by
              dsimp only; rw [abs_mul, mul_comm Mv]
              exact mul_le_mul_of_nonneg_left (hR_bd n x) (abs_nonneg _)
        _ = Mv * μA := integral_const_mul Mv _
        _ ≤ Mv * (Real.sqrt n * Real.sqrt Mφ) := mul_le_mul_of_nonneg_left hcs hMv_nn
    have hR2_le : |∫ x, R x ^ 2 ∂ν| ≤ Mv ^ 2 := by
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      calc ∫ x, R x ^ 2 ∂ν ≤ ∫ _ : OneSidedMarkovSpace T, Mv ^ 2 ∂ν :=
            integral_mono hR2_int (integrable_const _) fun x ↦ by
              nlinarith [abs_le.mp (hR_bd n x)]
        _ = Mv ^ 2 := by simp
    have hid_int : ∫ x, (birkhoffSum σ₁ f n x - (n : ℝ) * ∫ y, f y ∂ν) ^ 2 ∂ν =
        (n : ℝ) * Mφ + (2 * ∫ x, A x * R x ∂ν + ∫ x, R x ^ 2 ∂ν) := by
      have hfn : (fun x ↦ (birkhoffSum σ₁ f n x - (n : ℝ) * ∫ y, f y ∂ν) ^ 2) =
          fun x ↦ (A x ^ 2 + 2 * (A x * R x)) + R x ^ 2 :=
        funext fun x ↦ by rw [hbirk_eq n x]; dsimp [A, R]; ring
      rw [hfn,
        integral_add (f := fun x ↦ A x ^ 2 + 2 * (A x * R x)) (g := fun x ↦ R x ^ 2)
          (hA2_int.add (hAR_int.const_mul 2)) hR2_int,
        integral_add (f := fun x ↦ A x ^ 2) (g := fun x ↦ 2 * (A x * R x))
          hA2_int (hAR_int.const_mul 2),
        integral_const_mul, hmart_sq n]
      dsimp [Mφ]; ring
    rw [show (∫ x, (birkhoffSum σ₁ f n x - (n : ℝ) * ∫ y, f y ∂ν) ^ 2 ∂ν) / (n : ℝ) - Mφ =
          (2 * ∫ x, A x * R x ∂ν + ∫ x, R x ^ 2 ∂ν) / (n : ℝ) by
        rw [hid_int, add_div, mul_div_cancel_left₀ Mφ hn_pos.ne', add_sub_cancel_left],
      abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    have hsqrt_pow : ((n : ℝ) ^ (-(1 / 2 : ℝ))) * (n : ℝ) = Real.sqrt n := by
      rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, inv_mul_eq_div, Real.div_sqrt]
    calc |2 * ∫ x, A x * R x ∂ν + ∫ x, R x ^ 2 ∂ν|
        ≤ 2 * |∫ x, A x * R x ∂ν| + |∫ x, R x ^ 2 ∂ν| :=
          (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_pos zero_lt_two]) le_rfl)
      _ ≤ 2 * (Mv * (Real.sqrt n * Real.sqrt Mφ)) + Mv ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hAR_le zero_le_two) hR2_le
      _ = ((2 * Mv * Real.sqrt Mφ) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) +
            Mv ^ 2 * (n : ℝ)⁻¹) * (n : ℝ) := by
          rw [add_mul, mul_assoc (2 * Mv * Real.sqrt Mφ), hsqrt_pow,
            mul_assoc (Mv ^ 2), inv_mul_cancel₀ hn_pos.ne', mul_one]
          ring
  have hzero : Tendsto
      (fun n : ℕ ↦ (2 * Mv * Real.sqrt Mφ) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) + Mv ^ 2 * (n : ℝ)⁻¹)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using (h1.const_mul (2 * Mv * Real.sqrt Mφ)).add (h2.const_mul (Mv ^ 2))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero' (eventually_atTop.mpr ⟨1, fun _ _ ↦ norm_nonneg _⟩)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ by rw [Real.norm_eq_abs]; exact herr_bound n hn⟩)
      hzero

/-- **Gordin $L^2(\nu)$ martingale-square formula for `asymptoticVariance`**:
for every `ρ`-Hölder observable `f`,
`asymptoticVariance (oneSidedMarkovShift T) f ν = ∫ x, (gordinDefect T ψ lam h ν f x)^2 ∂ν`. -/
theorem asymptoticVariance_eq_gordin_l2_sq {f : OneSidedMarkovSpace T → ℝ}
    (hf : IsOneSidedHolder ρ f) :
    asymptoticVariance (oneSidedMarkovShift T) f ν =
      ∫ x, gordinDefect T ψ lam h ν f x ^ 2 ∂ν :=
  asymptoticVariance_eq_of_tendsto (tendsto_variance_birkhoffSum_div H hf)

/-- Nonnegativity of `asymptoticVariance` for `ρ`-Hölder observables under
`IsRuelleGibbsEquilibrium`. -/
theorem asymptoticVariance_nonneg {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f) :
    0 ≤ asymptoticVariance (oneSidedMarkovShift T) f ν := by
  rw [asymptoticVariance_eq_gordin_l2_sq H hf]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- **Pythagorean identity for `gordinDefect` and Green–Kubo series**:
`∫ (gordinDefect f)^2 dν` equals the absolutely convergent Green–Kubo sum. -/
theorem integral_gordinDefect_sq_eq_greenKubo {f : OneSidedMarkovSpace T → ℝ}
    (hf : IsOneSidedHolder ρ f) :
    let f₀ : OneSidedMarkovSpace T → ℝ := fun x ↦ f x - ∫ y, f y ∂ν
    Summable (fun k : ℕ ↦ ∫ x, f₀ x * f₀ ((oneSidedMarkovShift T)^[k + 1] x) ∂ν) ∧
      ∫ x, gordinDefect T ψ lam h ν f x ^ 2 ∂ν =
        ∫ x, f₀ x ^ 2 ∂ν +
          2 * ∑' k : ℕ, ∫ x, f₀ x * f₀ ((oneSidedMarkovShift T)^[k + 1] x) ∂ν := by
  have := H.isProbabilityMeasure_nu; have hν_mp := H.measurePreserving_oneSidedMarkovShift_nu
  intro f₀
  have hf₀_hol : IsOneSidedHolder ρ f₀ := hf.sub (isOneSidedHolder_const H.rho_pos _)
  have hf₀_m : Measurable f₀ := hf₀_hol.measurable H.rho_lt_one
  have hf₀_bd : ∀ x, |f₀ x| ≤ oneSidedSupNorm f₀ := abs_apply_le_oneSidedSupNorm hf₀_hol
  have hf₀_zero : ∫ x, f₀ x ∂ν = 0 := by
    dsimp [f₀]
    rw [integral_sub (hf.integrable H.rho_lt_one ν) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  obtain ⟨K, _, θ, ⟨hθ0, hθ1⟩, hcov⟩ := H.abs_cov_oneSidedHolder_le
  have hsum_corr : Summable (fun k : ℕ ↦ ∫ x, f₀ x * f₀ ((oneSidedMarkovShift T)^[k + 1] x) ∂ν) :=
    .of_norm_bounded
      (((summable_geometric_of_lt_one hθ0.le hθ1).comp_injective
        (add_left_injective 1)).mul_left (K * oneSidedHolderNorm ρ f₀ * oneSidedSupNorm f₀))
      fun k ↦ by
        rw [Real.norm_eq_abs]
        have h1 := hcov f₀ hf₀_hol f₀ (oneSidedSupNorm f₀) hf₀_m (oneSidedSupNorm_nonneg f₀)
          hf₀_bd (k + 1)
        rw [hf₀_zero, zero_mul, sub_zero] at h1
        exact h1.trans_eq (by dsimp; ring)
  refine ⟨hsum_corr, ?_⟩
  let u := poissonOneSided T ψ lam h ν f; let v := normalizedTransferOp T ψ lam h u
  have hu_hol : IsOneSidedHolder ρ u := isOneSidedHolder_poissonOneSided H hf
  have hpois : ∀ x, u x - v x = f₀ x := poissonOneSided_sub_normalizedTransferOp H hf
  have hv_hol : IsOneSidedHolder ρ v :=
    (show v = u - f₀ from funext fun x ↦ by dsimp [Pi.sub_apply]; linarith [hpois x]) ▸
      hu_hol.sub hf₀_hol
  have hu_m := hu_hol.measurable H.rho_lt_one; have hv_m := hv_hol.measurable H.rho_lt_one
  have hu_bd : ∃ B : ℝ, ∀ x, |u x| ≤ B := ⟨oneSidedSupNorm u, abs_apply_le_oneSidedSupNorm hu_hol⟩
  have hv_bd : ∃ B : ℝ, ∀ x, |v x| ≤ B := ⟨oneSidedSupNorm v, abs_apply_le_oneSidedSupNorm hv_hol⟩
  have hcross : ∫ x, u x * v (oneSidedMarkovShift T x) ∂ν = ∫ x, v x ^ 2 ∂ν := by
    simpa only [Function.iterate_one, sq] using
      (H.integral_normalizedTransferOp_iterate_mul hu_m hu_bd hv_m hv_bd 1).symm
  have hv_shift_sq : ∫ x, v (oneSidedMarkovShift T x) ^ 2 ∂ν = ∫ x, v x ^ 2 ∂ν := by
    rw [← integral_map (measurable_oneSidedMarkovShift T).aemeasurable
      (hv_m.pow_const 2).aestronglyMeasurable, hν_mp.map_eq]
  have hu_sq_int := integrable_sq_of_holder H hu_hol ν
  have hv_sq_int := integrable_sq_of_holder H hv_hol ν
  have hv_s_int := integrable_sq_of_holder H hv_hol.comp_oneSidedMarkovShift ν
  have hcr_int : Integrable (fun x ↦ u x * v (oneSidedMarkovShift T x)) ν :=
    (hu_hol.mul hv_hol.comp_oneSidedMarkovShift).integrable H.rho_lt_one ν
  have hpyth : ∫ x, gordinDefect T ψ lam h ν f x ^ 2 ∂ν = ∫ x, u x ^ 2 ∂ν - ∫ x, v x ^ 2 ∂ν := by
    have hexp : (fun x ↦ gordinDefect T ψ lam h ν f x ^ 2) =
        fun x ↦ (u x ^ 2 - 2 * (u x * v (oneSidedMarkovShift T x))) +
          v (oneSidedMarkovShift T x) ^ 2 :=
      funext fun x ↦ by dsimp [gordinDefect, u, v]; ring
    rw [hexp, integral_add (f := fun x ↦ u x ^ 2 - 2 * (u x * v (oneSidedMarkovShift T x)))
        (g := fun x ↦ v (oneSidedMarkovShift T x) ^ 2) (hu_sq_int.sub (hcr_int.const_mul 2))
        hv_s_int,
      integral_sub (f := fun x ↦ u x ^ 2) (g := fun x ↦ 2 * (u x * v (oneSidedMarkovShift T x)))
        hu_sq_int (hcr_int.const_mul 2),
      integral_const_mul, hcross, hv_shift_sq]
    ring
  have huv_diff : ∫ x, u x ^ 2 ∂ν - ∫ x, v x ^ 2 ∂ν =
      ∫ x, f₀ x ^ 2 ∂ν + 2 * ∫ x, f₀ x * v x ∂ν := by
    have hf₀_sq_int := integrable_sq_of_holder H hf₀_hol ν
    have hf₀v_int : Integrable (fun x ↦ f₀ x * v x) ν :=
      (hf₀_hol.mul hv_hol).integrable H.rho_lt_one ν
    have halg : ∀ x, u x ^ 2 - v x ^ 2 = f₀ x ^ 2 + 2 * (f₀ x * v x) := fun x ↦ by
      have hu_eq : u x = v x + f₀ x := by linarith [hpois x]
      rw [hu_eq]; ring
    rw [← integral_sub hu_sq_int hv_sq_int, integral_congr_ae (.of_forall halg),
      integral_add hf₀_sq_int (hf₀v_int.const_mul 2), integral_const_mul]
  obtain ⟨Kg, _, θg, ⟨hθg0, hθg1⟩, hgap⟩ := exists_oneSidedHolderNorm_normalizedTransferOp_le H
  let term (k : ℕ) (x : OneSidedMarkovSpace T) : ℝ :=
    (normalizedTransferOp T ψ lam h)^[k + 1] f x - ∫ y, f y ∂ν
  have hv_tsum : ∀ x, v x = ∑' k : ℕ, term k x := fun x ↦ by
    have hp := hpois x
    have hu_split : u x = f₀ x + ∑' k : ℕ, term k x := by
      have hs : Summable (fun n : ℕ ↦ (normalizedTransferOp T ψ lam h)^[n] f x - ∫ y, f y ∂ν) :=
        .of_norm_bounded
          ((summable_geometric_of_lt_one hθg0.le hθg1).mul_left (Kg * oneSidedHolderNorm ρ f))
          fun n ↦ by
            rw [Real.norm_eq_abs]
            exact ((abs_apply_le_oneSidedSupNorm (hgap f hf n).1 x).trans
              (le_add_of_nonneg_right (oneSidedHolderSeminorm_nonneg H.rho_pos _))).trans
              ((hgap f hf n).2.trans_eq (by ring))
      change (∑' n : ℕ, ((normalizedTransferOp T ψ lam h)^[n] f x - ∫ y, f y ∂ν)) =
        f₀ x + ∑' k : ℕ, term k x
      rw [hs.tsum_eq_zero_add, Function.iterate_zero_apply]
    linarith
  have hterm_int : ∀ k : ℕ, Integrable (fun x ↦ f₀ x * term k x) ν := fun k ↦
    (hf₀_hol.mul (hgap f hf (k + 1)).1).integrable H.rho_lt_one ν
  have hsum_norm : Summable (fun k : ℕ ↦ ∫ x, ‖f₀ x * term k x‖ ∂ν) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (((summable_geometric_of_lt_one hθg0.le hθg1).comp_injective
        (add_left_injective 1)).mul_left (oneSidedSupNorm f₀ * Kg * oneSidedHolderNorm ρ f))
    calc ∫ x, ‖f₀ x * term k x‖ ∂ν
        ≤ ∫ _ : OneSidedMarkovSpace T,
            (oneSidedSupNorm f₀ * Kg * oneSidedHolderNorm ρ f * θg ^ (k + 1)) ∂ν := by
          refine integral_mono (hterm_int k).norm (integrable_const _) fun x ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          have ht_le : |term k x| ≤ Kg * θg ^ (k + 1) * oneSidedHolderNorm ρ f :=
            ((abs_apply_le_oneSidedSupNorm (hgap f hf (k + 1)).1 x).trans
              (le_add_of_nonneg_right (oneSidedHolderSeminorm_nonneg H.rho_pos _))).trans
              (hgap f hf (k + 1)).2
          exact (mul_le_mul (hf₀_bd x) ht_le (abs_nonneg _) (oneSidedSupNorm_nonneg f₀)).trans_eq
            (by ring)
      _ = (oneSidedSupNorm f₀ * Kg * oneSidedHolderNorm ρ f) * θg ^ (k + 1) := by simp
  have hint_v : ∫ x, f₀ x * v x ∂ν =
      ∑' k : ℕ, ∫ x, f₀ x * f₀ ((oneSidedMarkovShift T)^[k + 1] x) ∂ν := by
    have h1 : (fun x ↦ f₀ x * v x) = fun x ↦ ∑' k : ℕ, f₀ x * term k x :=
      funext fun x ↦ by rw [hv_tsum x, ← tsum_mul_left]
    rw [h1, ← integral_tsum_of_summable_integral_norm hterm_int hsum_norm]
    refine tsum_congr fun k ↦ ?_
    have hL_f₀ : ∀ x, (normalizedTransferOp T ψ lam h)^[k + 1] f₀ x = term k x := by
      have hlin : ∀ (m : ℕ) (c : ℝ) (x : OneSidedMarkovSpace T),
          (normalizedTransferOp T ψ lam h)^[m] (fun y ↦ f y - c) x =
            (normalizedTransferOp T ψ lam h)^[m] f x - c := fun m c ↦ by
        induction m with
        | zero => intro _; rfl
        | succ s ihs =>
          intro x
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            show (normalizedTransferOp T ψ lam h)^[s] (fun y ↦ f y - c) =
              fun y ↦ (normalizedTransferOp T ψ lam h)^[s] f y - c from funext ihs,
            ← sftBranchTransferOp_ruelleNormalizedWeight_eq (fun y ↦ (H.eigenfunc_pos y).ne'),
            ← sftBranchTransferOp_ruelleNormalizedWeight_eq (fun y ↦ (H.eigenfunc_pos y).ne'),
            sftBranchTransferOp_def, sftBranchTransferOp_def]
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          rw [sum_branchWeight_ruelle_eq_one H x, one_mul]
      exact fun x ↦ hlin (k + 1) (∫ y, f y ∂ν) x
    rw [show (fun x ↦ f₀ x * term k x) =
        fun x ↦ (normalizedTransferOp T ψ lam h)^[k + 1] f₀ x * f₀ x from
        funext fun x ↦ by rw [hL_f₀ x, mul_comm]]
    exact H.integral_normalizedTransferOp_iterate_mul hf₀_m ⟨_, hf₀_bd⟩ hf₀_m ⟨_, hf₀_bd⟩ (k + 1)
  rw [hpyth, huv_diff, hint_v]

/-- **Green–Kubo formula**: for every `ρ`-Hölder observable `f` with centered part
`f₀ x = f x - ∫ y, f y ∂ν`, the auto-correlation series is summable and
`asymptoticVariance (oneSidedMarkovShift T) f ν =
  ∫ x, f₀ x ^ 2 ∂ν + 2 * ∑' k : ℕ, ∫ x, f₀ x * f₀ ((oneSidedMarkovShift T)^[k + 1] x) ∂ν`. -/
theorem asymptoticVariance_eq_greenKubo {f : OneSidedMarkovSpace T → ℝ}
    (hf : IsOneSidedHolder ρ f) :
    let f₀ : OneSidedMarkovSpace T → ℝ := fun x ↦ f x - ∫ y, f y ∂ν
    Summable (fun k : ℕ ↦ ∫ x, f₀ x * f₀ ((oneSidedMarkovShift T)^[k + 1] x) ∂ν) ∧
      asymptoticVariance (oneSidedMarkovShift T) f ν =
        ∫ x, f₀ x ^ 2 ∂ν +
          2 * ∑' k : ℕ, ∫ x, f₀ x * f₀ ((oneSidedMarkovShift T)^[k + 1] x) ∂ν := by
  intro f₀
  obtain ⟨hsum, hgk⟩ := integral_gordinDefect_sq_eq_greenKubo H hf
  exact ⟨hsum, (asymptoticVariance_eq_gordin_l2_sq H hf).trans hgk⟩

end IsRuelleGibbsEquilibrium

end PoissonAndGreenKubo

/-! ### 2. Variance-Zero Coboundary Rigidity (TFAE) and Gibbs Potential Uniqueness -/

section CoboundaryRigidityAndPotentialUniqueness

namespace IsRuelleGibbsEquilibrium

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [TopologicalSpace ι] [DiscreteTopology ι]
  {T : ι → ι → Prop} {ρ lam : ℝ} {ψ h : OneSidedMarkovSpace T → ℝ}
  {m ν : Measure (OneSidedMarkovSpace T)} {νHat : Measure (TwoSidedMarkovSpace T)}
  (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
include H

/-- **One-sided symbolic Livšic theorem**: on a primitive finite-alphabet Markov shift
`OneSidedMarkovSpace T` carrying a Ruelle–Gibbs equilibrium, any `ρ`-Hölder observable `g` whose
Birkhoff sums vanish on every periodic orbit of `oneSidedMarkovShift T` is a one-sided `ρ`-Hölder
coboundary `g = v ∘ σ_T^+ - v`. -/
theorem exists_isOneSidedHolder_coboundary_of_forall_isPeriodicPt
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {g : OneSidedMarkovSpace T → ℝ} (hg : IsOneSidedHolder ρ g)
    (hper : ∀ (p : OneSidedMarkovSpace T) (n : ℕ),
      1 ≤ n → IsPeriodicPt (oneSidedMarkovShift T) n p →
        birkhoffSum (oneSidedMarkovShift T) g n p = 0) :
    ∃ v : OneSidedMarkovSpace T → ℝ,
      IsOneSidedHolder ρ v ∧ IsDiscreteCoboundaryWith (oneSidedMarkovShift T) g v := by
  classical
  have := H.isProbabilityMeasure_nu
  let σ₁ := oneSidedMarkovShift T
  have hex_dense : ∃ x₀ : OneSidedMarkovSpace T, Dense (Set.range fun m : ℕ ↦ σ₁^[m] x₀) := by
    let Idx := Σ n : ℕ, {w : Fin n → ι // (oneSidedCylinder T w).Nonempty}
    have : Countable Idx := inferInstance
    let W (i : Idx) : Set (OneSidedMarkovSpace T) :=
      ⋃ m : ℕ, σ₁^[m] ⁻¹' oneSidedCylinder T i.2.1
    have hW_m (i : Idx) : MeasurableSet (W i) := MeasurableSet.iUnion fun m ↦
      ((measurable_oneSidedMarkovShift T).iterate m) (measurableSet_oneSidedCylinder T i.2.1)
    have hW_full (i : Idx) : ν (W i)ᶜ = 0 := by
      have hW_pos : 0 < ν (W i) := ((H.measure_oneSidedCylinder_pos_iff hprim).mpr
        (isAdmissibleWord_of_nonempty_oneSidedCylinder i.2.2)).trans_le
        (measure_mono fun x hx ↦ Set.mem_iUnion.mpr ⟨0, hx⟩)
      have hpre_sub : σ₁ ⁻¹' W i ⊆ W i := fun x hx ↦ by
        rcases Set.mem_iUnion.mp hx with ⟨m, hm⟩
        exact Set.mem_iUnion.mpr ⟨m + 1, by simpa [Function.iterate_succ_apply] using hm⟩
      rcases H.ergodic_nu.ae_empty_or_univ_of_preimage_ae_le (hW_m i).nullMeasurableSet
        (.of_forall hpre_sub) with hemp | huniv
      · exact absurd ((measure_congr hemp).trans measure_empty) hW_pos.ne'
      · rw [prob_compl_eq_one_sub (hW_m i), measure_congr huniv, measure_univ, tsub_self]
    have hiInter_full : ν (⋂ i : Idx, W i)ᶜ = 0 := by
      rw [Set.compl_iInter]; exact measure_iUnion_null_iff.mpr hW_full
    have hne : (⋂ i : Idx, W i).Nonempty := nonempty_iff_ne_empty.mpr fun hemp ↦
      zero_ne_one (hiInter_full.symm.trans (by rw [hemp, Set.compl_empty, measure_univ]))
    obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨x₀, dense_iff_inter_open.mpr fun U hU ⟨y, hyU⟩ ↦ ?_⟩
    obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU
    have hV_nhds := hV_open.mem_nhds hyU
    rw [nhds_pi, Filter.mem_pi'] at hV_nhds; obtain ⟨F, t, ht, hFt⟩ := hV_nhds
    let L : ℕ := F.sup id + 1
    have hsub : oneSidedCylinder T (oneSidedPrefixWord L y) ⊆ Subtype.val ⁻¹' V :=
      fun z hz ↦ hFt fun k hk ↦
        hz ⟨k, Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)⟩ ▸ mem_of_mem_nhds (ht k)
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx₀
      ⟨L, ⟨oneSidedPrefixWord L y, ⟨y, mem_oneSidedCylinder_oneSidedPrefixWord L y⟩⟩⟩)
    exact ⟨σ₁^[m] x₀, hsub hm, m, rfl⟩
  obtain ⟨x₀, hdense⟩ := hex_dense
  let C₀ : ℝ := oneSidedHolderSeminorm ρ g / (1 - ρ)
  have hC₀_nn : 0 ≤ C₀ :=
    div_nonneg (oneSidedHolderSeminorm_nonneg H.rho_pos g) (sub_pos.mpr H.rho_lt_one).le
  have hρ_nn : 0 ≤ ρ := H.rho_pos.le
  have hclose_birk : ∀ (z : OneSidedMarkovSpace T) (m r : ℕ),
      1 ≤ r → OneSidedAgreesUpTo r (σ₁^[m] z) z → |birkhoffSum σ₁ g m z| ≤ C₀ * ρ ^ r := by
    intro z m r hr hagr
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [birkhoffSum_zero_apply, abs_zero]; exact mul_nonneg hC₀_nn (pow_nonneg hρ_nn r)
    · have hzm0 : z.1 m = z.1 0 := by
        simpa [σ₁, oneSidedMarkovShift_iterate_val_apply] using hagr 0 hr
      have hp_mem : (fun t : ℕ ↦ z.1 (t % m)) ∈ oneSidedMarkovSet T := fun t ↦ by
        dsimp only
        by_cases hq : t % m + 1 < m
        · rw [show (t + 1) % m = t % m + 1 by
            conv_lhs => rw [← Nat.div_add_mod t m]
            rw [show m * (t / m) + t % m + 1 = (t % m + 1) + m * (t / m) by ring,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]]
          exact z.2 (t % m)
        · have hqm : t % m + 1 = m := by have := Nat.mod_lt t hm; omega
          rw [show (t + 1) % m = 0 by
            conv_lhs => rw [← Nat.div_add_mod t m]
            rw [show m * (t / m) + t % m + 1 = m * (t / m) + (t % m + 1) by ring,
              hqm, ← Nat.mul_succ, Nat.mul_mod_right], ← hzm0]
          have hstep := z.2 (t % m)
          rwa [hqm] at hstep
      let p : OneSidedMarkovSpace T := ⟨fun t ↦ z.1 (t % m), hp_mem⟩
      have hp_val : ∀ t : ℕ, p.1 t = z.1 (t % m) := fun _ ↦ rfl
      have hp_per : IsPeriodicPt σ₁ m p := Subtype.ext <| funext fun t ↦ by
        rw [oneSidedMarkovShift_iterate_val_apply, hp_val, hp_val, Nat.add_mod_right]
      have hp_eq : ∀ t : ℕ, t < m + r → p.1 t = z.1 t := by
        intro t ht
        induction t using Nat.strongRecOn with
        | ind t iht =>
          by_cases htm : t < m
          · rw [hp_val, Nat.mod_eq_of_lt htm]
          · have h1 : z.1 t = z.1 (t - m) := by
              have ha := hagr (t - m) (by omega)
              rwa [oneSidedMarkovShift_iterate_val_apply, Nat.sub_add_cancel (by omega)] at ha
            have h2 : p.1 t = p.1 (t - m) := by
              rw [hp_val, hp_val, ← Nat.sub_add_cancel (Nat.le_of_not_lt htm), Nat.add_mod_right,
                Nat.sub_add_cancel (Nat.le_of_not_lt htm)]
            rw [h2, h1, iht (t - m) (by omega) (by omega)]
      rw [← sub_zero (birkhoffSum σ₁ g m z), ← hper p m hm hp_per,
        birkhoffSum, birkhoffSum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ k ∈ Finset.range m,
          |g (σ₁^[k] z) - g (σ₁^[k] p)| ≤
            oneSidedHolderSeminorm ρ g * ρ ^ (m - 1 - k + r) := fun k hk ↦ by
        have hkm : k < m := Finset.mem_range.mp hk
        have hagr_k : OneSidedAgreesUpTo (m - k + r) (σ₁^[k] z) (σ₁^[k] p) := fun j hj ↦ by
          rw [oneSidedMarkovShift_iterate_val_apply, oneSidedMarkovShift_iterate_val_apply]
          exact (hp_eq (j + k) (by omega)).symm
        exact (abs_sub_le_oneSidedHolderSeminorm_mul_pow hg hagr_k).trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hρ_nn H.rho_lt_one.le (by omega))
            (oneSidedHolderSeminorm_nonneg H.rho_pos g))
      have hgeom : ∑ j ∈ Finset.range m, ρ ^ j ≤ (1 - ρ)⁻¹ := by
        have h1ρ : 0 < 1 - ρ := sub_pos.mpr H.rho_lt_one
        rw [geom_sum_eq H.rho_lt_one.ne, show (ρ ^ m - 1) / (ρ - 1) = (1 - ρ ^ m) / (1 - ρ) by
          have : ρ - 1 ≠ 0 := sub_ne_zero.mpr H.rho_lt_one.ne
          field_simp [this, h1ρ.ne']; ring, div_le_iff₀ h1ρ, inv_mul_cancel₀ h1ρ.ne']
        exact sub_le_self 1 (pow_nonneg hρ_nn m)
      calc ∑ k ∈ Finset.range m, |g (σ₁^[k] z) - g (σ₁^[k] p)|
          ≤ ∑ k ∈ Finset.range m, oneSidedHolderSeminorm ρ g * ρ ^ (m - 1 - k + r) :=
            Finset.sum_le_sum hterm
        _ = (oneSidedHolderSeminorm ρ g * ρ ^ r) * ∑ k ∈ Finset.range m, ρ ^ (m - 1 - k) := by
            simp_rw [pow_add, ← mul_assoc, mul_comm _ (ρ ^ r), mul_assoc, ← Finset.mul_sum]
        _ = (oneSidedHolderSeminorm ρ g * ρ ^ r) * ∑ j ∈ Finset.range m, ρ ^ j := by
            rw [Finset.sum_range_reflect (fun j ↦ ρ ^ j) m]
        _ ≤ (oneSidedHolderSeminorm ρ g * ρ ^ r) * (1 - ρ)⁻¹ :=
            mul_le_mul_of_nonneg_left hgeom
              (mul_nonneg (oneSidedHolderSeminorm_nonneg H.rho_pos g) (pow_nonneg hρ_nn r))
        _ = C₀ * ρ ^ r := by dsimp [C₀]; ring
  have horbit_lip : ∀ (m₁ m₂ r : ℕ), 1 ≤ r →
      OneSidedAgreesUpTo r (σ₁^[m₁] x₀) (σ₁^[m₂] x₀) →
        |birkhoffSum σ₁ g m₁ x₀ - birkhoffSum σ₁ g m₂ x₀| ≤ C₀ * ρ ^ r := by
    intro m₁ m₂ r hr hagr
    wlog hle : m₂ ≤ m₁ generalizing m₁ m₂
    · rw [abs_sub_comm]; exact this m₂ m₁ (fun j hj ↦ (hagr j hj).symm) (by omega)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [birkhoffSum_add_right_apply, add_sub_cancel_left]
    refine hclose_birk (σ₁^[m₂] x₀) d r hr ?_
    rwa [← Function.iterate_add_apply, add_comm d m₂]
  have hex_approx : ∀ (x : OneSidedMarkovSpace T) (r : ℕ),
      ∃ m : ℕ, OneSidedAgreesUpTo r (σ₁^[m] x₀) x := fun x r ↦ by
    have hopen_cyl : IsOpen (oneSidedCylinder T (oneSidedPrefixWord r x)) := by
      rw [show oneSidedCylinder T (oneSidedPrefixWord r x) =
          ⋂ j : Fin r, (fun z : OneSidedMarkovSpace T ↦ z.1 j.1) ⁻¹' {x.1 j.1} by
        ext z; simp [mem_oneSidedCylinder_iff]]
      exact isOpen_iInter_of_finite fun j ↦
        (isOpen_discrete _).preimage ((continuous_apply j.1).comp continuous_subtype_val)
    obtain ⟨_, ⟨hx_cyl, ⟨m, rfl⟩⟩⟩ :=
      hdense.inter_open_nonempty _ hopen_cyl ⟨x, mem_oneSidedCylinder_oneSidedPrefixWord r x⟩
    exact ⟨m, fun k hk ↦ hx_cyl ⟨k, hk⟩⟩
  choose seq hseq using fun (x : OneSidedMarkovSpace T) (k : ℕ) ↦ hex_approx x (k + 1)
  have hpow_zero : Tendsto (fun k : ℕ ↦ C₀ * ρ ^ (k + 1)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn H.rho_lt_one).comp
      (tendsto_add_atTop_nat 1)).const_mul C₀
  have hseq_cauchy : ∀ x : OneSidedMarkovSpace T,
      CauchySeq (fun k : ℕ ↦ birkhoffSum σ₁ g (seq x k) x₀) := fun x ↦ by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hpow_zero).2 ε hε)
    refine ⟨N, fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
    let r := min k₁ k₂ + 1
    have hagr : OneSidedAgreesUpTo r (σ₁^[seq x k₁] x₀) (σ₁^[seq x k₂] x₀) := fun j hj ↦
      (hseq x k₁ j (lt_of_lt_of_le hj (Nat.succ_le_succ (min_le_left _ _)))).trans
        (hseq x k₂ j (lt_of_lt_of_le hj (Nat.succ_le_succ (min_le_right _ _)))).symm
    exact (Real.dist_eq _ _).trans_lt
      ((horbit_lip (seq x k₁) (seq x k₂) r (Nat.succ_pos _) hagr).trans_lt
        (hN (min k₁ k₂) (le_min hk₁ hk₂)))
  choose v hv_tendsto using fun x ↦ cauchySeq_tendsto_of_complete (hseq_cauchy x)
  have hv_approx : ∀ (x : OneSidedMarkovSpace T) (m r : ℕ), 1 ≤ r →
      OneSidedAgreesUpTo r (σ₁^[m] x₀) x → |v x - birkhoffSum σ₁ g m x₀| ≤ C₀ * ρ ^ r :=
    fun x m r hr hagr ↦ le_of_tendsto ((hv_tendsto x).sub tendsto_const_nhds).abs
      (eventually_atTop.mpr ⟨r, fun k hk ↦ horbit_lip (seq x k) m r hr fun j hj ↦
        (hseq x k j (by omega)).trans (hagr j hj).symm⟩)
  have hv_cob : IsDiscreteCoboundaryWith σ₁ g v := fun x ↦ by
    have ht1 : Tendsto (fun k : ℕ ↦ v (σ₁ x) - birkhoffSum σ₁ g (seq x (k + 1) + 1) x₀)
        atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ by
            rw [sub_zero, Real.norm_eq_abs]
            exact hv_approx (σ₁ x) (seq x (k + 1) + 1) (k + 1) (Nat.succ_pos k) fun j hj ↦ by
              rw [Function.iterate_succ_apply']; exact hseq x (k + 1) (j + 1) (Nat.succ_lt_succ hj))
          hpow_zero
    have ht2 : Tendsto (fun k : ℕ ↦ v x - birkhoffSum σ₁ g (seq x (k + 1)) x₀) atTop (𝓝 0) := by
      have hsub := (tendsto_const_nhds (x := v x)).sub
        ((hv_tendsto x).comp (tendsto_add_atTop_nat 1))
      rwa [sub_self] at hsub
    have ht3 : Tendsto (fun k : ℕ ↦ g (σ₁^[seq x (k + 1)] x₀) - g x) atTop (𝓝 0) := by
      have hrhs : Tendsto (fun k : ℕ ↦ oneSidedHolderSeminorm ρ g * ρ ^ (k + 2)) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn H.rho_lt_one).comp
          (tendsto_add_atTop_nat 2)).const_mul _
      exact tendsto_iff_norm_sub_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ by
            rw [sub_zero, Real.norm_eq_abs]
            exact abs_sub_le_oneSidedHolderSeminorm_mul_pow hg (hseq x (k + 1)))
          hrhs
    have hdiff_lim : Tendsto (fun k : ℕ ↦
        (v (σ₁ x) - birkhoffSum σ₁ g (seq x (k + 1) + 1) x₀) -
        (v x - birkhoffSum σ₁ g (seq x (k + 1)) x₀) +
        (g (σ₁^[seq x (k + 1)] x₀) - g x)) atTop (𝓝 0) := by
      simpa using (ht1.sub ht2).add ht3
    have hconst_fn : (fun k : ℕ ↦
        (v (σ₁ x) - birkhoffSum σ₁ g (seq x (k + 1) + 1) x₀) -
        (v x - birkhoffSum σ₁ g (seq x (k + 1)) x₀) +
        (g (σ₁^[seq x (k + 1)] x₀) - g x)) =
      fun _ ↦ v (σ₁ x) - v x - g x := funext fun k ↦ by
      linarith [birkhoffSum_succ_apply σ₁ g (seq x (k + 1)) x₀]
    rw [hconst_fn] at hdiff_lim
    linarith [tendsto_nhds_unique tendsto_const_nhds hdiff_lim]
  have hv_local_lip : ∀ (r : ℕ) (x y : OneSidedMarkovSpace T), 1 ≤ r →
      OneSidedAgreesUpTo r x y → |v x - v y| ≤ (2 * C₀) * ρ ^ r := by
    intro r x y hr hxy
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [add_comm 1 k] at hxy ⊢
    let m := seq x k
    have h1 := hv_approx x m (k + 1) (Nat.succ_pos k) (hseq x k)
    have h2 := hv_approx y m (k + 1) (Nat.succ_pos k)
      (fun j hj ↦ (hseq x k j hj).trans (hxy j hj))
    have htri : |v x - v y| ≤
        |v x - birkhoffSum σ₁ g m x₀| + |v y - birkhoffSum σ₁ g m x₀| := by
      rw [abs_sub_comm (v y)]
      simpa [sub_add_sub_cancel] using
        abs_add_le (v x - birkhoffSum σ₁ g m x₀) (birkhoffSum σ₁ g m x₀ - v y)
    linarith
  have hv_bdd : ∃ Bv : ℝ, 0 ≤ Bv ∧ ∀ x, |v x| ≤ Bv := by
    let repVal (a : ι) : ℝ :=
      if hne : (oneSidedAtomSet T a).Nonempty then |v hne.choose| else 0
    let M_rep : ℝ := Finset.univ.sup' Finset.univ_nonempty repVal
    have hrep_nn : ∀ a : ι, 0 ≤ repVal a := fun a ↦ by
      dsimp only [repVal]; split_ifs
      · exact abs_nonneg _
      · exact le_rfl
    have hM_nn : 0 ≤ M_rep := (hrep_nn (Classical.arbitrary ι)).trans
      (Finset.le_sup' repVal (Finset.mem_univ _))
    refine ⟨M_rep + (2 * C₀) * ρ,
      add_nonneg hM_nn (mul_nonneg (mul_nonneg zero_le_two hC₀_nn) hρ_nn), fun x ↦ ?_⟩
    have hne : (oneSidedAtomSet T (x.1 0)).Nonempty := ⟨x, rfl⟩
    let y_a := hne.choose
    have hy_a : y_a.1 0 = x.1 0 := hne.choose_spec
    have hlip := hv_local_lip 1 x y_a le_rfl fun j hj ↦ by
      obtain rfl : j = 0 := by omega
      exact hy_a.symm
    rw [pow_one] at hlip
    have hrep_le : |v y_a| ≤ M_rep :=
      (dite_eq_left hne : repVal (x.1 0) = |v y_a|) ▸ Finset.le_sup' repVal (Finset.mem_univ _)
    have htri := abs_add_le (v x - v y_a) (v y_a)
    rw [sub_add_cancel] at htri; linarith
  obtain ⟨Bv, hBv_nn, hBv⟩ := hv_bdd
  exact ⟨v, (isOneSidedHolder_of_bounds H.rho_pos hBv_nn
    (le_max_of_le_left (mul_nonneg zero_le_two hBv_nn)) hBv fun r x y hxy ↦ by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · rw [pow_zero, mul_one]
        exact ((abs_sub _ _).trans (add_le_add (hBv x) (hBv y))).trans
          ((by ring_nf; exact le_rfl : _ ≤ 2 * Bv).trans (le_max_left _ (2 * C₀)))
      · exact (hv_local_lip r x y hr hxy).trans
          (mul_le_mul_of_nonneg_right (le_max_right (2 * Bv) (2 * C₀))
            (pow_nonneg hρ_nn r))).1, hv_cob⟩

/-- **Variance-zero coboundary rigidity (TFAE)** for a primitive topological Markov shift and a
`ρ`-Hölder observable `f : OneSidedMarkovSpace T → ℝ` with centered part
`f₀ x = f x - ∫ y, f y ∂ν`:
1. `asymptoticVariance (oneSidedMarkovShift T) f ν = 0`;
2. `f₀` is a one-sided `ρ`-Hölder coboundary (`∃ v, IsOneSidedHolder ρ v ∧
     IsDiscreteCoboundaryWith (oneSidedMarkovShift T) f₀ v`);
3. `IsContCoboundary (oneSidedMarkovShift T) f₀`;
4. `f₀` is an $L^2(\nu)$ coboundary (`∃ v, MemLp v 2 ν ∧
     f₀ =ᵐ[ν] fun x ↦ v (oneSidedMarkovShift T x) - v x`);
5. for every `n ≥ 1` and every `n`-periodic point `p` of `oneSidedMarkovShift T`,
   `birkhoffSum (oneSidedMarkovShift T) f₀ n p = 0`. -/
theorem asymptoticVariance_eq_zero_tfae
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsOneSidedHolder ρ f) :
    let f₀ : OneSidedMarkovSpace T → ℝ := fun x ↦ f x - ∫ y, f y ∂ν
    List.TFAE
      [ asymptoticVariance (oneSidedMarkovShift T) f ν = 0,
        ∃ v : OneSidedMarkovSpace T → ℝ,
          IsOneSidedHolder ρ v ∧ IsDiscreteCoboundaryWith (oneSidedMarkovShift T) f₀ v,
        IsContCoboundary (oneSidedMarkovShift T) f₀,
        ∃ v : OneSidedMarkovSpace T → ℝ,
          MemLp v 2 ν ∧ (f₀ =ᵐ[ν] fun x ↦ v (oneSidedMarkovShift T x) - v x),
        ∀ (p : OneSidedMarkovSpace T) (n : ℕ),
          1 ≤ n → IsPeriodicPt (oneSidedMarkovShift T) n p →
            birkhoffSum (oneSidedMarkovShift T) f₀ n p = 0 ] := by
  have := H.isProbabilityMeasure_nu
  have _ : Measure.IsOpenPosMeasure ν := H.isOpenPosMeasure_nu hprim
  have hν_mp := H.measurePreserving_oneSidedMarkovShift_nu
  intro f₀
  let σ₁ := oneSidedMarkovShift T
  have hf₀_hol : IsOneSidedHolder ρ f₀ := hf.sub (isOneSidedHolder_const H.rho_pos _)
  tfae_have 1 → 2 := fun hvar0 ↦ by
    rw [asymptoticVariance_eq_gordin_l2_sq H hf] at hvar0
    let φ := gordinDefect T ψ lam h ν f
    have hφ_hol : IsOneSidedHolder ρ φ := isOneSidedHolder_gordinDefect H hf
    have hφ_cont : Continuous φ := hφ_hol.continuous H.rho_lt_one
    have hφ2_int := integrable_sq_of_holder H hφ_hol ν
    have hae : (fun x ↦ φ x ^ 2) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hφ2_int).mp hvar0
    have hcont_eq : (fun x ↦ φ x ^ 2) = 0 :=
      (Continuous.ae_eq_iff_eq ν (hφ_cont.pow 2) continuous_const).mp hae
    have hφ0 : ∀ x, φ x = 0 := fun x ↦ sq_eq_zero_iff.mp (congrFun hcont_eq x)
    let u := poissonOneSided T ψ lam h ν f; let v := normalizedTransferOp T ψ lam h u
    have hu_hol : IsOneSidedHolder ρ u := isOneSidedHolder_poissonOneSided H hf
    have hpois : ∀ x, u x - v x = f₀ x := poissonOneSided_sub_normalizedTransferOp H hf
    have hv_hol : IsOneSidedHolder ρ v :=
      (show v = u - f₀ from funext fun x ↦ by dsimp [Pi.sub_apply]; linarith [hpois x]) ▸
        hu_hol.sub hf₀_hol
    refine ⟨v, hv_hol, fun x ↦ ?_⟩
    have h0 : u x - v (σ₁ x) = 0 := hφ0 x
    change f₀ x = v (σ₁ x) - v x; linarith [hpois x]
  tfae_have 2 → 3 := fun ⟨v, hv_hol, hv_cob⟩ ↦ ⟨v, hv_hol.continuous H.rho_lt_one, hv_cob⟩
  tfae_have 3 → 4 := fun ⟨v, hv_cont, hv_cob⟩ ↦ by
    have : CompactSpace (OneSidedMarkovSpace T) :=
      isCompact_iff_compactSpace.mp (isClosed_oneSidedMarkovSet T).isCompact
    obtain ⟨Bv, hBv⟩ := isCompact_univ.exists_bound_of_continuousOn hv_cont.continuousOn
    exact ⟨v, MemLp.of_bound hv_cont.measurable.aestronglyMeasurable (max Bv 0)
      (.of_forall fun x ↦ (hBv x (Set.mem_univ x)).trans (le_max_left Bv 0)), .of_forall hv_cob⟩
  tfae_have 4 → 1 := fun ⟨v, hv_l2, hv_ae⟩ ↦ by
    have hbirk_f₀ : ∀ n : ℕ,
        birkhoffSum σ₁ f₀ n =ᵐ[ν] fun x ↦ v (σ₁^[n] x) - v x := fun n ↦ by
      induction n with
      | zero => exact .of_forall fun _ ↦ by simp
      | succ k ih =>
        have hstep : (fun x ↦ f₀ (σ₁^[k] x)) =ᵐ[ν]
            fun x ↦ v (σ₁ (σ₁^[k] x)) - v (σ₁^[k] x) :=
          (hν_mp.iterate k).quasiMeasurePreserving.ae_eq_comp hv_ae
        filter_upwards [ih, hstep] with x h1 h2
        rw [birkhoffSum_succ_apply, h1]
        change (v (σ₁^[k] x) - v x) + f₀ (σ₁^[k] x) = v (σ₁^[k + 1] x) - v x
        rw [h2, Function.iterate_succ_apply' σ₁ k x]; ring
    have hbirk_ae : ∀ n : ℕ,
        (fun x ↦ birkhoffSum σ₁ f n x - (n : ℝ) * ∫ y, f y ∂ν) =ᵐ[ν]
          fun x ↦ v (σ₁^[n] x) - v x := fun n ↦ by
      rw [show (fun x ↦ birkhoffSum σ₁ f n x - (n : ℝ) * ∫ y, f y ∂ν) = birkhoffSum σ₁ f₀ n from
        funext fun x ↦ by
          dsimp [f₀, birkhoffSum]
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
      exact hbirk_f₀ n
    have hv_sq_int : Integrable (fun x ↦ v x ^ 2) ν := hv_l2.integrable_sq
    let Mv2 := ∫ x, v x ^ 2 ∂ν
    have hvar_le : ∀ n : ℕ, 1 ≤ n →
        |(∫ x, (birkhoffSum σ₁ f n x - (n : ℝ) * ∫ y, f y ∂ν) ^ 2 ∂ν) / (n : ℝ)| ≤
          (4 * Mv2) * (n : ℝ)⁻¹ := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hvn_l2 : MemLp (fun x ↦ v (σ₁^[n] x)) 2 ν :=
        hv_l2.comp_measurePreserving (hν_mp.iterate n)
      have hvn_sq_int : Integrable (fun x ↦ v (σ₁^[n] x) ^ 2) ν := hvn_l2.integrable_sq
      have hvn_sq_eq : ∫ x, v (σ₁^[n] x) ^ 2 ∂ν = Mv2 := by
        have hmap := (hν_mp.iterate n).map_eq
        calc ∫ x, (fun y ↦ v y ^ 2) (σ₁^[n] x) ∂ν
            = ∫ y, v y ^ 2 ∂(ν.map (σ₁^[n])) :=
              (integral_map ((measurable_oneSidedMarkovShift T).iterate n).aemeasurable
                (hmap.symm ▸ hv_sq_int.aestronglyMeasurable)).symm
          _ = Mv2 := by rw [hmap]
      have hdiff_sq_le : ∀ x, (v (σ₁^[n] x) - v x) ^ 2 ≤ 2 * v (σ₁^[n] x) ^ 2 + 2 * v x ^ 2 :=
        fun x ↦ by nlinarith [sq_nonneg (v (σ₁^[n] x) + v x)]
      have hint_eq : ∫ x, (birkhoffSum σ₁ f n x - (n : ℝ) * ∫ y, f y ∂ν) ^ 2 ∂ν =
          ∫ x, (v (σ₁^[n] x) - v x) ^ 2 ∂ν :=
        integral_congr_ae ((hbirk_ae n).mono fun x hx ↦ congrArg (· ^ 2) hx)
      rw [hint_eq, abs_div, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
        abs_of_pos hn_pos, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (inv_pos.mpr hn_pos).le
      calc ∫ x, (v (σ₁^[n] x) - v x) ^ 2 ∂ν
          ≤ ∫ x, (2 * v (σ₁^[n] x) ^ 2 + 2 * v x ^ 2) ∂ν :=
            integral_mono (hvn_l2.sub hv_l2).integrable_sq
              ((hvn_sq_int.const_mul 2).add (hv_sq_int.const_mul 2)) hdiff_sq_le
        _ = 4 * Mv2 := by
            rw [integral_add (hvn_sq_int.const_mul 2) (hv_sq_int.const_mul 2),
              integral_const_mul, integral_const_mul, hvn_sq_eq]; ring
    have ht0 : Tendsto (fun n : ℕ ↦
        (∫ x, (birkhoffSum σ₁ f n x - (n : ℝ) * ∫ y, f y ∂ν) ^ 2 ∂ν) / (n : ℝ)) atTop (𝓝 0) := by
      have hrhs : Tendsto (fun n : ℕ ↦ (4 * Mv2) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (4 * Mv2)
      exact tendsto_iff_norm_sub_tendsto_zero.mpr <|
        squeeze_zero' (eventually_atTop.mpr ⟨1, fun _ _ ↦ norm_nonneg _⟩)
          (eventually_atTop.mpr ⟨1, fun n hn ↦ by
            rw [sub_zero, Real.norm_eq_abs]; exact hvar_le n hn⟩)
          hrhs
    exact (asymptoticVariance_eq_gordin_l2_sq H hf).trans
      (tendsto_nhds_unique (tendsto_variance_birkhoffSum_div H hf) ht0)
  tfae_have 3 → 5 := fun hcob p n _ hp ↦ hcob.birkhoffSum_eq_zero_of_isPeriodicPt hp
  tfae_have 5 → 2 := exists_isOneSidedHolder_coboundary_of_forall_isPeriodicPt H hprim hf₀_hol
  tfae_finish

/-- **Bowen's Gibbs Potential Uniqueness Theorem**: for two Ruelle–Gibbs equilibria on a primitive
topological Markov shift with the same `ρ`-Hölder rate `ρ ∈ (0, 1)`, their one-sided equilibrium
measures `ν` and `ν₂` coincide if and only if `ψ - ψ₂` is cohomologous to the constant
`sftTopologicalPressure T ψ - sftTopologicalPressure T ψ₂` via a one-sided `ρ`-Hölder transfer
function. -/
theorem gibbs_measure_eq_iff_cohomologous
    {lam₂ : ℝ} {ψ₂ h₂ : OneSidedMarkovSpace T → ℝ}
    {m₂ ν₂ : Measure (OneSidedMarkovSpace T)} {νHat₂ : Measure (TwoSidedMarkovSpace T)}
    (H₂ : IsRuelleGibbsEquilibrium T ρ ψ₂ lam₂ h₂ m₂ ν₂ νHat₂)
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) :
    ν = ν₂ ↔
      ∃ u : OneSidedMarkovSpace T → ℝ, IsOneSidedHolder ρ u ∧
        ∀ x, ψ x - ψ₂ x =
          (sftTopologicalPressure T ψ - sftTopologicalPressure T ψ₂) +
            (u (oneSidedMarkovShift T x) - u x) := by
  let σ₁ := oneSidedMarkovShift T
  let P₁ := sftTopologicalPressure T ψ; let P₂ := sftTopologicalPressure T ψ₂
  constructor
  · intro hν_eq; subst hν_eq
    have := H.isProbabilityMeasure_nu
    have hP₁ : P₁ = Real.log lam := H.sftTopologicalPressure_eq_log_eigval
    have hP₂ : P₂ = Real.log lam₂ := H₂.sftTopologicalPressure_eq_log_eigval
    obtain ⟨C₁, D₁, hC₁_pos, _, hbds₁⟩ := H.gibbs_cylinder_bounds hprim
    obtain ⟨C₂, D₂, hC₂_pos, _, hbds₂⟩ := H₂.gibbs_cylinder_bounds hprim
    let diff : OneSidedMarkovSpace T → ℝ := fun x ↦ (ψ x - ψ₂ x) - (P₁ - P₂)
    have hdiff_hol : IsOneSidedHolder ρ diff :=
      (H.isOneSidedHolder_potential.sub H₂.isOneSidedHolder_potential).sub
        (isOneSidedHolder_const H.rho_pos _)
    have hper_diff : ∀ (p : OneSidedMarkovSpace T) (n : ℕ),
        1 ≤ n → IsPeriodicPt σ₁ n p → birkhoffSum σ₁ diff n p = 0 := by
      intro p n _ hp
      have hbirk_mul : ∀ (g : OneSidedMarkovSpace T → ℝ) (k : ℕ),
          birkhoffSum σ₁ g (k * n) p = (k : ℝ) * birkhoffSum σ₁ g n p := fun g k ↦ by
        induction k with
        | zero => simp
        | succ r ihr =>
          rw [Nat.succ_mul, birkhoffSum_add_right_apply, ihr,
            show σ₁^[r * n] p = p by rw [mul_comm r n]; exact hp.mul_const r]
          push_cast; ring
      have hexp_lam₁ : ∀ q : ℕ, lam⁻¹ ^ q = Real.exp (-(q : ℝ) * P₁) := fun q ↦ by
        rw [hP₁, show -(q : ℝ) * Real.log lam = (q : ℝ) * (-Real.log lam) by ring,
          Real.exp_nat_mul, Real.exp_neg, Real.exp_log H.eigval_pos]
      have hexp_lam₂ : ∀ q : ℕ, lam₂⁻¹ ^ q = Real.exp (-(q : ℝ) * P₂) := fun q ↦ by
        rw [hP₂, show -(q : ℝ) * Real.log lam₂ = (q : ℝ) * (-Real.log lam₂) by ring,
          Real.exp_nat_mul, Real.exp_neg, Real.exp_log H₂.eigval_pos]
      have hbirk_diff : birkhoffSum σ₁ diff n p =
          (birkhoffSum σ₁ ψ n p - (n : ℝ) * P₁) - (birkhoffSum σ₁ ψ₂ n p - (n : ℝ) * P₂) := by
        dsimp [diff, birkhoffSum]
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      let Δ := birkhoffSum σ₁ diff n p
      let B := max |Real.log (D₂ / C₁)| |Real.log (D₁ / C₂)|
      have hk_bd : ∀ k : ℕ, |(k : ℝ) * Δ| ≤ B := fun k ↦ by
        let w := oneSidedPrefixWord (k * n) p
        have hp_w : p ∈ oneSidedCylinder T w := mem_oneSidedCylinder_oneSidedPrefixWord (k * n) p
        have h1 := hbds₁ (k * n) w p hp_w; have h2 := hbds₂ (k * n) w p hp_w
        rw [hexp_lam₁ (k * n), ← Real.exp_add, hbirk_mul ψ k] at h1
        rw [hexp_lam₂ (k * n), ← Real.exp_add, hbirk_mul ψ₂ k] at h2
        let S₁ := -((k * n : ℕ) : ℝ) * P₁ + (k : ℝ) * birkhoffSum σ₁ ψ n p
        let S₂ := -((k * n : ℕ) : ℝ) * P₂ + (k : ℝ) * birkhoffSum σ₁ ψ₂ n p
        have hS_diff : S₁ - S₂ = (k : ℝ) * Δ := by
          dsimp [S₁, S₂, Δ]; rw [hbirk_diff]; push_cast; ring
        have hle1 : Real.exp ((k : ℝ) * Δ) ≤ D₂ / C₁ := by
          rw [← hS_diff, Real.exp_sub, div_le_div_iff₀ (Real.exp_pos S₂) hC₁_pos, mul_comm]
          exact h1.1.trans h2.2
        have hle2 : Real.exp (-((k : ℝ) * Δ)) ≤ D₁ / C₂ := by
          rw [← hS_diff, neg_sub, Real.exp_sub, div_le_div_iff₀ (Real.exp_pos S₁) hC₂_pos, mul_comm]
          exact h2.1.trans h1.2
        have hhi : (k : ℝ) * Δ ≤ Real.log (D₂ / C₁) :=
          (Real.log_exp ((k : ℝ) * Δ)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hle1)
        have hlo : -Real.log (D₁ / C₂) ≤ (k : ℝ) * Δ := by
          linarith [(Real.log_exp (-((k : ℝ) * Δ))).symm.trans_le
            (Real.log_le_log (Real.exp_pos _) hle2)]
        have hB1 : Real.log (D₂ / C₁) ≤ B := (le_abs_self _).trans (le_max_left _ _)
        have hB2 : Real.log (D₁ / C₂) ≤ B := (le_abs_self _).trans (le_max_right _ _)
        exact abs_le.mpr ⟨by linarith, hhi.trans hB1⟩
      by_contra hne
      have hΔ_pos : 0 < |Δ| := abs_pos.mpr hne
      obtain ⟨k, hk⟩ := exists_nat_gt (B / |Δ|)
      have hgt : B < (k : ℝ) * |Δ| := (div_lt_iff₀ hΔ_pos).mp hk
      have hle := hk_bd k
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)] at hle; linarith
    obtain ⟨u, hu_hol, hu_cob⟩ :=
      exists_isOneSidedHolder_coboundary_of_forall_isPeriodicPt H hprim hdiff_hol hper_diff
    exact ⟨u, hu_hol, fun x ↦ by dsimp [diff, P₁, P₂] at hu_cob; linarith [hu_cob x]⟩
  · rintro ⟨u, hu_hol, hu_eq⟩
    have := H₂.isProbabilityMeasure_nu; have hν₂_mp := H₂.measurePreserving_oneSidedMarkovShift_nu
    have hu_int : Integrable u ν₂ := hu_hol.integrable H.rho_lt_one ν₂
    have hu_shift_int : Integrable (fun x ↦ u (σ₁ x)) ν₂ :=
      hu_hol.comp_oneSidedMarkovShift.integrable H.rho_lt_one ν₂
    have hint_cob : ∫ x, (u (σ₁ x) - u x) ∂ν₂ = 0 := by
      rw [integral_sub hu_shift_int hu_int,
        ← integral_map (measurable_oneSidedMarkovShift T).aemeasurable
          (hu_hol.measurable H.rho_lt_one).aestronglyMeasurable,
        hν₂_mp.map_eq, sub_self]
    have hsub_eq : ∫ x, (ψ x - ψ₂ x) ∂ν₂ = P₁ - P₂ := by
      rw [integral_congr_ae (.of_forall hu_eq),
        integral_add (f := fun _ ↦ P₁ - P₂) (g := fun x ↦ u (σ₁ x) - u x)
          (integrable_const _) (hu_shift_int.sub hu_int),
        integral_const, probReal_univ, one_smul, hint_cob, add_zero]
    rw [integral_sub (H.isOneSidedHolder_potential.integrable H.rho_lt_one ν₂)
      (H₂.isOneSidedHolder_potential.integrable H₂.rho_lt_one ν₂)] at hsub_eq
    have hint_ψ : ∫ x, ψ x ∂ν₂ = ∫ x, ψ₂ x ∂ν₂ + (P₁ - P₂) := by linarith
    have hfe : measureFreeEnergy σ₁ ψ ν₂ = P₁ := by
      rw [measureFreeEnergy_def, hint_ψ, ← add_assoc, ← measureFreeEnergy_def,
        H₂.measureFreeEnergy_eq_sftTopologicalPressure]
      dsimp [P₁, P₂]; ring
    exact (H.eq_of_measureFreeEnergy_eq_sftTopologicalPressure hν₂_mp hfe).symm

end IsRuelleGibbsEquilibrium

/-! ### 3. Concrete `[Nontrivial]` Witnesses for Asymptotic Variance -/

/-- Exact evaluation of `asymptoticVariance` for the coordinate-`0` cylinder indicator `1_{[0]}` on
the fair `(1/2, 1/2)` Bernoulli shift `OneSidedMarkovSpace (FullRel (Fin 2))`:
`asymptoticVariance = 1 / 4`. -/
theorem asymptoticVariance_bernoulli_fin_two_cylinder_eq :
    asymptoticVariance (oneSidedMarkovShift (FullRel (Fin 2)))
      ((oneSidedAtomSet (FullRel (Fin 2)) (0 : Fin 2)).indicator (fun _ ↦ (1 : ℝ)))
      bernoulliOneSidedFinTwo = 1 / 4 := by
  let H := isRuelleGibbsEquilibrium_bernoulli_fin_two (ρ := 1 / 2) (by norm_num) (by norm_num)
  have := H.isProbabilityMeasure_nu
  let A := oneSidedAtomSet (FullRel (Fin 2)) (0 : Fin 2)
  let f : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ := A.indicator (fun _ ↦ 1)
  have hA_eq : A = oneSidedCylinder (FullRel (Fin 2)) (fun _ : Fin 1 ↦ (0 : Fin 2)) := by
    ext x; simp [A, mem_oneSidedCylinder_iff]
  have hf_hol : IsOneSidedHolder (1 / 2) f := by
    dsimp [f]; rw [hA_eq]; exact isOneSidedHolder_indicator_cylinder (by norm_num) _
  have hL_f : ∀ x, sftTransferOp (FullRel (Fin 2)) 0 f x = 1 := fun x ↦ by
    rw [sftTransferOp_def, Fin.sum_univ_two]
    have h0 : FullRel (Fin 2) 0 (x.1 0) := trivial; have h1 : FullRel (Fin 2) 1 (x.1 0) := trivial
    rw [dite_eq_left h0, dite_eq_left h1]
    have hm0 : oneSidedMarkovCons 0 x h0 ∈ A := by simp [A]
    have hm1 : oneSidedMarkovCons 1 x h1 ∉ A := by simp [A]
    simp [f, hm0, hm1]
  have hint_f : ∫ x, f x ∂bernoulliOneSidedFinTwo = 1 / 2 := by
    have h1 := H.integral_sftTransferOp_m f
      (measurable_const.indicator (measurableSet_oneSidedAtomSet _ 0))
      ⟨1, fun x ↦ by by_cases hx : x ∈ A <;> simp [f, hx]⟩
    simp_rw [hL_f] at h1; rw [integral_const, probReal_univ, one_smul] at h1; linarith
  have hLnorm_f : ∀ x,
      normalizedTransferOp (FullRel (Fin 2)) 0 2 (fun _ ↦ 1) f x = 1 / 2 := fun x ↦ by
    rw [normalizedTransferOp_def, show (fun y ↦ 1 * f y) = f from funext fun y ↦ one_mul (f y),
      hL_f x]; norm_num
  have hterm_succ : ∀ (k : ℕ) (x : OneSidedMarkovSpace (FullRel (Fin 2))),
      (normalizedTransferOp (FullRel (Fin 2)) 0 2 (fun _ ↦ 1))^[k + 1] f x -
        ∫ y, f y ∂bernoulliOneSidedFinTwo = 0 := by
    intro k; induction k with
    | zero => intro x; rw [Function.iterate_one, hLnorm_f x, hint_f, sub_self]
    | succ r ihr =>
      intro x
      have hprev : (normalizedTransferOp (FullRel (Fin 2)) 0 2 (fun _ ↦ 1))^[r + 1] f =
          fun _ ↦ (1 / 2 : ℝ) := funext fun y ↦ by linarith [ihr y, hint_f]
      rw [Function.iterate_succ_apply', hprev,
        normalizedTransferOp_def, sftTransferOp_def, Fin.sum_univ_two]
      have h0 : FullRel (Fin 2) 0 (x.1 0) := trivial; have h1 : FullRel (Fin 2) 1 (x.1 0) := trivial
      rw [dite_eq_left h0, dite_eq_left h1, hint_f]; norm_num
  have hpois_eq : poissonOneSided (FullRel (Fin 2)) 0 2 (fun _ ↦ 1) bernoulliOneSidedFinTwo f =
      fun x ↦ f x - 1 / 2 := funext fun x ↦ by
    rw [poissonOneSided_def, tsum_eq_single 0 (fun n hn ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; exact hterm_succ k x)]
    rw [Function.iterate_zero_apply, hint_f]
  have hgordin_eq : gordinDefect (FullRel (Fin 2)) 0 2 (fun _ ↦ 1) bernoulliOneSidedFinTwo f =
      fun x ↦ f x - 1 / 2 := funext fun x ↦ by
    let y := oneSidedMarkovShift (FullRel (Fin 2)) x
    have hp := IsRuelleGibbsEquilibrium.poissonOneSided_sub_normalizedTransferOp H hf_hol y
    rw [hpois_eq, hint_f] at hp
    have hLu0 : normalizedTransferOp (FullRel (Fin 2)) 0 2 (fun _ ↦ 1)
        (fun z ↦ f z - 1 / 2) y = 0 := by linarith
    rw [gordinDefect_def, hpois_eq, hLu0, sub_zero]
  rw [IsRuelleGibbsEquilibrium.asymptoticVariance_eq_gordin_l2_sq H hf_hol, hgordin_eq,
    show (fun x : OneSidedMarkovSpace (FullRel (Fin 2)) ↦ (f x - 1 / 2) ^ 2) =
      fun _ ↦ (1 / 4 : ℝ) from funext fun x ↦ by
      by_cases hx : x ∈ A <;> simp [f, hx] <;> norm_num,
    integral_const, probReal_univ, one_smul]

/-- Strictly positive `[Nontrivial]` witness for `Dynamics.asymptoticVariance`: the cylinder
indicator on the fair `(1/2, 1/2)` Bernoulli shift has strictly positive asymptotic variance. -/
theorem asymptoticVariance_bernoulli_fin_two_cylinder_pos :
    0 < asymptoticVariance (oneSidedMarkovShift (FullRel (Fin 2)))
      ((oneSidedAtomSet (FullRel (Fin 2)) (0 : Fin 2)).indicator (fun _ ↦ (1 : ℝ)))
      bernoulliOneSidedFinTwo := by
  rw [asymptoticVariance_bernoulli_fin_two_cylinder_eq]; norm_num

/-- Zero-variance coboundary witness on `OneSidedMarkovSpace (FullRel (Fin 2))`: a nontrivial
nonzero coboundary `1_{[0]} ∘ σ - 1_{[0]}` has `asymptoticVariance = 0`. -/
theorem asymptoticVariance_bernoulli_fin_two_coboundary_eq_zero :
    let u : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ :=
      (oneSidedAtomSet (FullRel (Fin 2)) (0 : Fin 2)).indicator (fun _ ↦ 1)
    let g : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ :=
      fun x ↦ u (oneSidedMarkovShift (FullRel (Fin 2)) x) - u x
    g ≠ 0 ∧ asymptoticVariance (oneSidedMarkovShift (FullRel (Fin 2))) g
      bernoulliOneSidedFinTwo = 0 := by
  let H := isRuelleGibbsEquilibrium_bernoulli_fin_two (ρ := 1 / 2) (by norm_num) (by norm_num)
  have := H.isProbabilityMeasure_nu
  have hν_mp := H.measurePreserving_oneSidedMarkovShift_nu
  intro u g
  have hA_eq : oneSidedAtomSet (FullRel (Fin 2)) (0 : Fin 2) =
      oneSidedCylinder (FullRel (Fin 2)) (fun _ : Fin 1 ↦ (0 : Fin 2)) := by
    ext x; simp [mem_oneSidedCylinder_iff]
  have hu_hol : IsOneSidedHolder (1 / 2) u := by
    dsimp [u]; rw [hA_eq]; exact isOneSidedHolder_indicator_cylinder (by norm_num) _
  have hu_shift_hol : IsOneSidedHolder (1 / 2)
      (fun x ↦ u (oneSidedMarkovShift (FullRel (Fin 2)) x)) :=
    hu_hol.comp_oneSidedMarkovShift
  have hg_hol : IsOneSidedHolder (1 / 2) g := hu_shift_hol.sub hu_hol
  refine ⟨?_, ?_⟩
  · intro hg0
    let x₀₁ : OneSidedMarkovSpace (FullRel (Fin 2)) :=
      ⟨fun n ↦ if n = 0 then 0 else 1, fun _ ↦ trivial⟩
    have hval := congrFun hg0 x₀₁
    have hx0 : x₀₁ ∈ oneSidedAtomSet (FullRel (Fin 2)) 0 := by simp [x₀₁]
    have hx1 : oneSidedMarkovShift (FullRel (Fin 2)) x₀₁ ∉
        oneSidedAtomSet (FullRel (Fin 2)) 0 := by simp [x₀₁]
    dsimp [g, u] at hval
    rw [Set.indicator_of_notMem hx1, Set.indicator_of_mem hx0] at hval; norm_num at hval
  · have hint_g : ∫ y, g y ∂bernoulliOneSidedFinTwo = 0 := by
      dsimp [g]
      rw [integral_sub (hu_shift_hol.integrable (by norm_num) _)
          (hu_hol.integrable (by norm_num) _),
        ← integral_map (measurable_oneSidedMarkovShift _).aemeasurable
          (hu_hol.measurable (by norm_num)).aestronglyMeasurable,
        hν_mp.map_eq, sub_self]
    have htfae := IsRuelleGibbsEquilibrium.asymptoticVariance_eq_zero_tfae H
      isPrimitive_transitionMatrix_fullRel hg_hol
    have hiff := htfae (asymptoticVariance (oneSidedMarkovShift (FullRel (Fin 2))) g
        bernoulliOneSidedFinTwo = 0)
      (List.Mem.head _)
      (∃ v : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ, IsOneSidedHolder (1 / 2) v ∧
        IsDiscreteCoboundaryWith (oneSidedMarkovShift (FullRel (Fin 2)))
          (fun x ↦ g x - ∫ y, g y ∂bernoulliOneSidedFinTwo) v)
      (List.Mem.tail _ (List.Mem.head _))
    exact hiff.mpr ⟨u, hu_hol, fun x ↦ by simp [g, hint_g]⟩

end CoboundaryRigidityAndPotentialUniqueness

end Dynamics
