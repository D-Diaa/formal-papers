module

public import PaperLib.Probability.ParabolicSPDE.BranchingStep
public import PaperLib.Probability.ParabolicSPDE.LatticeWalk
public import Mathlib.Probability.ProductMeasure

/-!
# Lattice Branching-Environment Markov Chain

This module builds the one-step branching + Rademacher random-environment + clamped lazy
random-walk transition kernel `chainStep` on the finite lattice `Lat d n`, proves its exact
one-step conditional mean, exact quadratic variation, uniform fourth-central-moment bound, and
`L⁴` total-mass Grönwall step bound, and constructs the canonical infinite-horizon product space
`ChainΩ d n` with Fubini conditioning `integral_chainP_step`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### 1. Environment Noise and One-Step Markov Kernel -/

section OneStepKernel

/-- Environment noise increment `√δ_n * ∑_{j < n+1} σ_j h_j(x)`. -/
noncomputable def envNoise (d n : ℕ) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (σ : Fin (n + 1) → Bool) : ℝ :=
  Real.sqrt (timeStep d n C_g) * ∑ j : Fin (n + 1), radSign (σ j) * h j.1 x

/-- Multiplicative environment factor `1 + envNoise`. -/
noncomputable def envFactor (d n : ℕ) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (σ : Fin (n + 1) → Bool) : ℝ :=
  1 + envNoise d n C_g h x σ

/-- Truncated covariance kernel `g_n(x, y) = ∑_{j < n+1} h_j(x) h_j(y)`. -/
noncomputable def truncCov {d : ℕ} (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin (n + 1), h j.1 x * h j.1 y

lemma abs_envNoise_le {d n : ℕ} {C_g : ℝ}
    {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (x : EuclideanSpace ℝ (Fin d)) (σ : Fin (n + 1) → Bool) :
    |envNoise d n C_g h x σ| ≤ 1 / 2 := by
  unfold envNoise
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : (Real.sqrt (timeStep d n C_g) *
      |∑ j : Fin (n + 1), radSign (σ j) * h j.1 x|) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (timeStep_pos d n C_g).le, sq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n + 1)))
      (fun j ↦ radSign (σ j)) (fun j ↦ h j.1 x)
    simp only [radSign_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hcs
    have hrange : ∑ j : Fin (n + 1), (h j.1 x) ^ 2 =
        ∑ k ∈ Finset.range (n + 1), (h k x) ^ 2 :=
      Fin.sum_univ_eq_sum_range (fun k ↦ (h k x) ^ 2) (n + 1)
    rw [hrange] at hcs
    have hle : (∑ j : Fin (n + 1), radSign (σ j) * h j.1 x) ^ 2 ≤ ((n : ℝ) + 1) * C_g := by
      have hle' := hcs.trans (mul_le_mul_of_nonneg_left (hsum (n + 1) x) (Nat.cast_nonneg _))
      simpa [Nat.cast_add, Nat.cast_one] using hle'
    calc timeStep d n C_g * (∑ j : Fin (n + 1), radSign (σ j) * h j.1 x) ^ 2
        ≤ timeStep d n C_g * (((n : ℝ) + 1) * C_g) :=
          mul_le_mul_of_nonneg_left hle (timeStep_pos d n C_g).le
      _ = timeStep d n C_g * ((n : ℝ) + 1) * C_g := by ring
      _ ≤ 1 / 4 := timeStep_mul_Cg_mul_le d n C_g
      _ = (1 / 2 : ℝ) ^ 2 := by norm_num
  exact (sq_le_sq₀ (by positivity) (by norm_num)).mp hsq

lemma envFactor_mem_Icc {d n : ℕ} {C_g : ℝ}
    {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (x : EuclideanSpace ℝ (Fin d)) (σ : Fin (n + 1) → Bool) :
    envFactor d n C_g h x σ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
  have habs := abs_le.mp (abs_envNoise_le hsum x σ)
  unfold envFactor
  constructor <;> linarith

lemma abs_truncCov_le {d n : ℕ} {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |truncCov h n x y| ≤ C_g := by
  unfold truncCov
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ h j x * h j y) (n + 1)]
  exact htrunc (n + 1) x y

/-- One-step randomness space: independent uniforms on lattice sites and Rademacher modes. -/
abbrev StepSpace (d n : ℕ) := (Lat d n → ℝ) × (Fin (n + 1) → Bool)

/-- Product uniform measure on `Lat d n → ℝ`. -/
noncomputable def branchPi (d n : ℕ) : Measure (Lat d n → ℝ) :=
  Measure.pi fun _ : Lat d n ↦ unif01

instance instIsProbabilityMeasureBranchPi (d n : ℕ) : IsProbabilityMeasure (branchPi d n) := by
  unfold branchPi; infer_instance

/-- One-step probability law on `StepSpace d n`. -/
noncomputable def stepLaw (d n : ℕ) : Measure (StepSpace d n) :=
  (branchPi d n).prod (radPi n)

instance instIsProbabilityMeasureStepLaw (d n : ℕ) : IsProbabilityMeasure (stepLaw d n) := by
  unfold stepLaw; infer_instance

private lemma integrable_branchStep_sub_sum_pow {d n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {y : Lat d n → ℝ} (hy : ∀ z, 0 ≤ y z) (W : Lat d n → ℝ) (k : ℕ) :
    Integrable (fun u : Lat d n → ℝ ↦
      (∑ z : Lat d n, (branchStep δ (y z) (u z) - y z) * W z) ^ k) (branchPi d n) :=
  integrable_pi_sum_pow (ν := unif01)
    (fun z r ↦ (branchStep δ (y z) r - y z) * W z)
    (fun z ↦ (((measurable_branchStep _).comp (measurable_const.prodMk measurable_id)).sub
      measurable_const).mul_const _)
    (fun z ↦ ⟨(3 * y z + δ) * |W z|, fun r ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_branchStep_sub_le hδ (hy z) r) (abs_nonneg _)⟩)
    Finset.univ k

/-- One Markov transition step: 2-point branching, Rademacher environment, then clamped RW. -/
noncomputable def chainStep (d n : ℕ) (C_g : ℝ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Lat d n → ℝ) (ξ : StepSpace d n) : Lat d n → ℝ :=
  rwStep d n C_g fun z ↦
    branchStep (timeStep d n C_g) (y z) (ξ.1 z) * envFactor d n C_g h (gridPt d n z) ξ.2

lemma measurable_chainStep (d n : ℕ) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable (fun p : (Lat d n → ℝ) × StepSpace d n ↦ chainStep d n C_g h p.1 p.2) := by
  have hm_env : ∀ z : Lat d n, Measurable (fun p : (Lat d n → ℝ) × StepSpace d n ↦
      branchStep (timeStep d n C_g) (p.1 z) (p.2.1 z) *
        envFactor d n C_g h (gridPt d n z) p.2.2) := fun z ↦ by
    have hpair : Measurable (fun p : (Lat d n → ℝ) × StepSpace d n ↦ (p.1 z, p.2.1 z)) :=
      ((measurable_pi_apply z).comp measurable_fst).prodMk
        ((measurable_pi_apply z).comp (measurable_fst.comp measurable_snd))
    have h1 : Measurable (fun p : (Lat d n → ℝ) × StepSpace d n ↦
        branchStep (timeStep d n C_g) (p.1 z) (p.2.1 z)) :=
      (measurable_branchStep (timeStep d n C_g)).comp hpair
    have h2 : Measurable (fun p : (Lat d n → ℝ) × StepSpace d n ↦
        envFactor d n C_g h (gridPt d n z) p.2.2) :=
      (measurable_of_countable (envFactor d n C_g h (gridPt d n z))).comp
        (measurable_snd.comp measurable_snd)
    exact h1.mul h2
  refine Measurable.of_eval fun z ↦ ?_
  unfold chainStep
  simp_rw [rwStep_def]
  have hm_plus : ∀ (i : Fin d) (w : Lat d n), Measurable (fun p : (Lat d n → ℝ) × StepSpace d n ↦
      if nbrPlus w i = z then
        branchStep (timeStep d n C_g) (p.1 w) (p.2.1 w) *
          envFactor d n C_g h (gridPt d n w) p.2.2
      else 0) := fun i w ↦ by
    by_cases hw : nbrPlus w i = z
    · simp only [hw, ↓reduceIte]; exact hm_env w
    · simp only [hw, ↓reduceIte]; exact measurable_const
  have hm_minus : ∀ (i : Fin d) (w : Lat d n), Measurable (fun p : (Lat d n → ℝ) × StepSpace d n ↦
      if nbrMinus w i = z then
        branchStep (timeStep d n C_g) (p.1 w) (p.2.1 w) *
          envFactor d n C_g h (gridPt d n w) p.2.2
      else 0) := fun i w ↦ by
    by_cases hw : nbrMinus w i = z
    · simp only [hw, ↓reduceIte]; exact hm_env w
    · simp only [hw, ↓reduceIte]; exact measurable_const
  refine ((hm_env z).const_mul _).add
    ((Finset.measurable_sum Finset.univ fun i _ ↦
      (Finset.measurable_sum Finset.univ fun w _ ↦ hm_plus i w).add
      (Finset.measurable_sum Finset.univ fun w _ ↦ hm_minus i w)).const_mul _)

lemma chainStep_nonneg {d n : ℕ} {C_g : ℝ}
    {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (y : Lat d n → ℝ) (ξ : StepSpace d n) (z : Lat d n) :
    0 ≤ chainStep d n C_g h y ξ z := by
  unfold chainStep
  refine rwStep_nonneg (fun w ↦ ?_) z
  refine mul_nonneg (branchStep_nonneg (timeStep_pos d n C_g) _) ?_
  linarith [(envFactor_mem_Icc hsum (gridPt d n w) ξ.2).1]

lemma sum_chainStep_le {d n : ℕ} {C_g : ℝ}
    {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    {y : Lat d n → ℝ} (hy : ∀ z, 0 ≤ y z) (ξ : StepSpace d n) :
    ∑ z : Lat d n, chainStep d n C_g h y ξ z ≤
      3 * (∑ z : Lat d n, y z) + (3 / 2) * (Fintype.card (Lat d n) : ℝ) * timeStep d n C_g := by
  unfold chainStep
  rw [sum_rwStep]
  calc ∑ z : Lat d n, branchStep (timeStep d n C_g) (y z) (ξ.1 z) *
          envFactor d n C_g h (gridPt d n z) ξ.2
      ≤ ∑ z : Lat d n, (2 * y z + timeStep d n C_g) * (3 / 2) := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        exact mul_le_mul (branchStep_le (timeStep_pos d n C_g) (hy z) (ξ.1 z))
          (envFactor_mem_Icc hsum (gridPt d n z) ξ.2).2
          (by linarith [(envFactor_mem_Icc hsum (gridPt d n z) ξ.2).1])
          (by positivity [hy z, timeStep_pos d n C_g])
    _ = 3 * (∑ z : Lat d n, y z) +
          (3 / 2) * (Fintype.card (Lat d n) : ℝ) * timeStep d n C_g := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        ring

/-- Decomposition of the one-step martingale increment into branching + environment pieces. -/
private lemma chainStep_pairing_sub_eq {d n : ℕ} (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (y : Lat d n → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : StepSpace d n) :
    (∑ z : Lat d n, chainStep d n C_g h y ξ z * f (gridPt d n z)) -
      (∑ z : Lat d n, y z * rwOp d n C_g f z) =
      (∑ z : Lat d n, (branchStep (timeStep d n C_g) (y z) (ξ.1 z) - y z) *
        rwOp d n C_g f z) +
      Real.sqrt (timeStep d n C_g) * ∑ j : Fin (n + 1), radSign (ξ.2 j) *
        (∑ z : Lat d n, branchStep (timeStep d n C_g) (y z) (ξ.1 z) *
          rwOp d n C_g f z * h j.1 (gridPt d n z)) := by
  unfold chainStep
  rw [sum_rwStep_mul]
  simp only [envFactor, envNoise, mul_add, mul_one, add_mul, Finset.sum_add_distrib]
  have hsub : (∑ z : Lat d n, branchStep (timeStep d n C_g) (y z) (ξ.1 z) * rwOp d n C_g f z) -
      (∑ z : Lat d n, y z * rwOp d n C_g f z) =
      ∑ z : Lat d n, (branchStep (timeStep d n C_g) (y z) (ξ.1 z) - y z) * rwOp d n C_g f z := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ by ring
  have henv : ∑ z : Lat d n,
      branchStep (timeStep d n C_g) (y z) (ξ.1 z) *
        (Real.sqrt (timeStep d n C_g) *
          ∑ j : Fin (n + 1), radSign (ξ.2 j) * h j.1 (gridPt d n z)) *
        rwOp d n C_g f z =
      Real.sqrt (timeStep d n C_g) * ∑ j : Fin (n + 1), radSign (ξ.2 j) *
        (∑ z : Lat d n, branchStep (timeStep d n C_g) (y z) (ξ.1 z) *
          rwOp d n C_g f z * h j.1 (gridPt d n z)) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
  linarith

private lemma integrable_chainStep_poly {d n : ℕ} {C_g : ℝ}
    {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    {y : Lat d n → ℝ} (hy : ∀ z, 0 ≤ y z)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) :
    Integrable (fun ξ : StepSpace d n ↦
      ((∑ z : Lat d n, chainStep d n C_g h y ξ z * f (gridPt d n z)) -
        (∑ z : Lat d n, y z * rwOp d n C_g f z)) ^ k) (stepLaw d n) := by
  let Mf : ℝ := ∑ z : Lat d n, |f (gridPt d n z)|
  let My : ℝ := 3 * (∑ z : Lat d n, y z) +
    (3 / 2) * (Fintype.card (Lat d n) : ℝ) * timeStep d n C_g
  let B : ℝ := My * Mf + |∑ z : Lat d n, y z * rwOp d n C_g f z|
  have hmeas : Measurable (fun ξ : StepSpace d n ↦
      ((∑ z : Lat d n, chainStep d n C_g h y ξ z * f (gridPt d n z)) -
        (∑ z : Lat d n, y z * rwOp d n C_g f z)) ^ k) := by
    have h1 : Measurable (fun ξ : StepSpace d n ↦ chainStep d n C_g h y ξ) :=
      (measurable_chainStep d n C_g h).comp (measurable_const (a := y) |>.prodMk measurable_id)
    exact ((Finset.measurable_sum Finset.univ
      (f := fun z (ξ : StepSpace d n) ↦ chainStep d n C_g h y ξ z * f (gridPt d n z))
      fun z _ ↦ ((measurable_pi_apply z).comp h1).mul_const _).sub measurable_const).pow_const k
  refine Integrable.of_bound hmeas.aestronglyMeasurable (B ^ k) (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
  have h1 : |∑ z : Lat d n, chainStep d n C_g h y ξ z * f (gridPt d n z)| ≤ My * Mf := by
    calc |∑ z : Lat d n, _|
        ≤ ∑ z : Lat d n, chainStep d n C_g h y ξ z * |f (gridPt d n z)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (chainStep_nonneg hsum y ξ z)]
      _ ≤ ∑ z : Lat d n, chainStep d n C_g h y ξ z * Mf := by
          refine Finset.sum_le_sum fun z _ ↦
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun w ↦ |f (gridPt d n w)|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ z))
              (chainStep_nonneg hsum y ξ z)
      _ = (∑ z : Lat d n, chainStep d n C_g h y ξ z) * Mf := (Finset.sum_mul _ _ _).symm
      _ ≤ My * Mf := mul_le_mul_of_nonneg_right (sum_chainStep_le hsum hy ξ)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  linarith [abs_sub (∑ z : Lat d n, chainStep d n C_g h y ξ z * f (gridPt d n z))
    (∑ z : Lat d n, y z * rwOp d n C_g f z)]

/-- Exact one-step conditional expectation of `∑ z, Y_{k+1}(z) f(z)` equals
`∑ z, Y_k(z) (rwOp f)(z)`. -/
theorem integral_chainStep_pairing {d n : ℕ} {C_g : ℝ}
    {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    {y : Lat d n → ℝ} (hy : ∀ z, 0 ≤ y z) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ ξ, (∑ z : Lat d n, chainStep d n C_g h y ξ z * f (gridPt d n z)) ∂stepLaw d n =
      ∑ z : Lat d n, y z * rwOp d n C_g f z := by
  have hsub_int := integrable_chainStep_poly hsum hy f 1
  simp only [pow_one] at hsub_int
  suffices h0 : ∫ ξ, ((∑ z : Lat d n, chainStep d n C_g h y ξ z * f (gridPt d n z)) -
      (∑ z : Lat d n, y z * rwOp d n C_g f z)) ∂stepLaw d n = 0 by
    have hi : Integrable (fun ξ : StepSpace d n ↦
        ∑ z : Lat d n, chainStep d n C_g h y ξ z * f (gridPt d n z)) (stepLaw d n) := by
      have hadd := hsub_int.add (integrable_const (∑ z : Lat d n, y z * rwOp d n C_g f z))
      have heq : (fun ξ : StepSpace d n ↦
          ∑ z : Lat d n, chainStep d n C_g h y ξ z * f (gridPt d n z)) =
          (fun ξ : StepSpace d n ↦
            ((∑ z : Lat d n, chainStep d n C_g h y ξ z * f (gridPt d n z)) -
              (∑ z : Lat d n, y z * rwOp d n C_g f z)) +
            (∑ z : Lat d n, y z * rwOp d n C_g f z)) := by ext ξ; ring
      rw [heq]; exact hadd
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul] at h0
    linarith
  rw [stepLaw, integral_prod _ hsub_int]
  simp_rw [chainStep_pairing_sub_eq]
  have hinner : ∀ u : Lat d n → ℝ,
      ∫ σ, ((∑ z : Lat d n, (branchStep (timeStep d n C_g) (y z) (u z) - y z) *
          rwOp d n C_g f z) +
        Real.sqrt (timeStep d n C_g) * ∑ j : Fin (n + 1), radSign (σ j) *
          (∑ z : Lat d n, branchStep (timeStep d n C_g) (y z) (u z) *
            rwOp d n C_g f z * h j.1 (gridPt d n z))) ∂radPi n =
        ∑ z : Lat d n, (branchStep (timeStep d n C_g) (y z) (u z) - y z) *
          rwOp d n C_g f z := fun u ↦ by
    rw [integral_add (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul, integral_radPi_sum_zero, mul_zero, add_zero]
  simp_rw [hinner]
  rw [integral_finsetSum Finset.univ fun z _ ↦ by
    simpa [branchPi] using integrable_pi_sum_pow (ν := unif01)
      (fun w r ↦ (branchStep (timeStep d n C_g) (y w) r - y w) * rwOp d n C_g f w)
      (fun w ↦ (((measurable_branchStep _).comp (measurable_const.prodMk measurable_id)).sub
        measurable_const).mul_const _)
      (fun w ↦ ⟨(3 * y w + timeStep d n C_g) * |rwOp d n C_g f w|, fun r ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right
          (abs_branchStep_sub_le (timeStep_pos d n C_g) (hy w) r) (abs_nonneg _)⟩)
      {z} 1]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  rw [branchPi,
    integral_pi_coord z (fun r ↦ (branchStep (timeStep d n C_g) (y z) r - y z) * rwOp d n C_g f z),
    integral_mul_const,
    integral_sub (integrable_branchStep_unif (timeStep_pos d n C_g) (hy z)) (integrable_const _),
    integral_branchStep (timeStep_pos d n C_g) (hy z), integral_const, probReal_univ,
    smul_eq_mul, one_mul, sub_self, zero_mul]

/-- Exact one-step second central moment (discrete quadratic variation) formula. -/
theorem integral_chainStep_pairing_sub_sq {d n : ℕ} {C_g : ℝ}
    {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    {y : Lat d n → ℝ} (hy : ∀ z, 0 ≤ y z) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ ξ, ((∑ z : Lat d n, chainStep d n C_g h y ξ z * f (gridPt d n z)) -
        (∑ z : Lat d n, y z * rwOp d n C_g f z)) ^ 2 ∂stepLaw d n =
      timeStep d n C_g * (∑ z : Lat d n, y z * (rwOp d n C_g f z) ^ 2) +
      timeStep d n C_g * (∑ z : Lat d n, ∑ w : Lat d n,
        y z * y w * rwOp d n C_g f z * rwOp d n C_g f w *
          truncCov h n (gridPt d n z) (gridPt d n w)) +
      (timeStep d n C_g) ^ 2 * (∑ z : Lat d n,
        y z * (rwOp d n C_g f z) ^ 2 * truncCov h n (gridPt d n z) (gridPt d n z)) := by
  set δ := timeStep d n C_g
  set F : Lat d n → ℝ := rwOp d n C_g f
  have hδ : 0 < δ := timeStep_pos d n C_g
  have hsub2 := integrable_chainStep_poly hsum hy f 2
  rw [stepLaw, integral_prod _ hsub2]
  have hdec : ∀ (u : Lat d n → ℝ) (σ : Fin (n + 1) → Bool),
      ((∑ z : Lat d n, chainStep d n C_g h y (u, σ) z * f (gridPt d n z)) -
          (∑ z : Lat d n, y z * rwOp d n C_g f z)) ^ 2 =
        ((∑ z : Lat d n, (branchStep δ (y z) (u z) - y z) * F z) +
          Real.sqrt δ * ∑ j : Fin (n + 1), radSign (σ j) *
            (∑ z : Lat d n, branchStep δ (y z) (u z) * F z * h j.1 (gridPt d n z))) ^ 2 :=
    fun u σ ↦ congrArg (· ^ 2) (chainStep_pairing_sub_eq C_g h y f (u, σ))
  simp_rw [hdec]
  have hinner : ∀ u : Lat d n → ℝ,
      ∫ σ, ((∑ z : Lat d n, (branchStep δ (y z) (u z) - y z) * F z) +
        Real.sqrt δ * ∑ j : Fin (n + 1), radSign (σ j) *
          (∑ z : Lat d n, branchStep δ (y z) (u z) * F z * h j.1 (gridPt d n z))) ^ 2
        ∂radPi n =
        (∑ z : Lat d n, (branchStep δ (y z) (u z) - y z) * F z) ^ 2 +
        δ * ∑ z : Lat d n, ∑ w : Lat d n,
          branchStep δ (y z) (u z) * branchStep δ (y w) (u w) *
            (F z * F w * truncCov h n (gridPt d n z) (gridPt d n w)) := fun u ↦ by
    let A : ℝ := ∑ z : Lat d n, (branchStep δ (y z) (u z) - y z) * F z
    let a : Fin (n + 1) → ℝ := fun j ↦
      ∑ z : Lat d n, branchStep δ (y z) (u z) * F z * h j.1 (gridPt d n z)
    have hexp : ∀ σ : Fin (n + 1) → Bool,
        (A + Real.sqrt δ * ∑ j : Fin (n + 1), radSign (σ j) * a j) ^ 2 =
          A ^ 2 + (2 * A * Real.sqrt δ) * (∑ j : Fin (n + 1), radSign (σ j) * a j) +
            δ * (∑ j : Fin (n + 1), radSign (σ j) * a j) ^ 2 := fun σ ↦ by
      have hsq : (Real.sqrt δ) ^ 2 = δ := Real.sq_sqrt hδ.le
      nlinarith [hsq]
    rw [integral_congr_ae (ae_of_all _ hexp)]
    rw [integral_add (Integrable.of_finite (μ := radPi n)) (Integrable.of_finite (μ := radPi n)),
      integral_add (Integrable.of_finite (μ := radPi n)) (Integrable.of_finite (μ := radPi n)),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_radPi_sum_zero, mul_zero, add_zero,
      integral_const_mul, integral_radPi_sum_sq]
    congr 2
    simp only [a, sq, Finset.sum_mul, Finset.mul_sum, truncCov]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hinner]
  have hbr_bdd : ∀ z : Lat d n, ∃ C, ∀ r : ℝ, |branchStep δ (y z) r| ≤ C := fun z ↦
    ⟨2 * y z + δ, fun r ↦ by
      rw [abs_of_nonneg (branchStep_nonneg hδ r)]
      exact branchStep_le hδ (hy z) r⟩
  have hpair_int : ∀ z w : Lat d n,
      Integrable (fun u : Lat d n → ℝ ↦
        branchStep δ (y z) (u z) * branchStep δ (y w) (u w) *
          (F z * F w * truncCov h n (gridPt d n z) (gridPt d n w))) (branchPi d n) := fun z w ↦ by
    obtain ⟨Cz, hCz⟩ := hbr_bdd z
    obtain ⟨Cw, hCw⟩ := hbr_bdd w
    have hCz0 : 0 ≤ Cz := (abs_nonneg _).trans (hCz 0)
    refine Integrable.of_bound
      ((((measurable_branchStep _).comp (measurable_const.prodMk (measurable_pi_apply z))).mul
        ((measurable_branchStep _).comp (measurable_const.prodMk (measurable_pi_apply w))))
        |>.mul_const _ |>.aestronglyMeasurable)
      (Cz * Cw * |F z * F w * truncCov h n (gridPt d n z) (gridPt d n w)|)
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hCz _) (hCw _) (abs_nonneg _) hCz0) (abs_nonneg _)
  have hterm1_int := integrable_branchStep_sub_sum_pow (d := d) (n := n) hδ hy F 2
  have hterm2_int : Integrable (fun u : Lat d n → ℝ ↦
      δ * ∑ z : Lat d n, ∑ w : Lat d n,
        branchStep δ (y z) (u z) * branchStep δ (y w) (u w) *
          (F z * F w * truncCov h n (gridPt d n z) (gridPt d n w))) (branchPi d n) :=
    (integrable_finsetSum _ fun z _ ↦
      integrable_finsetSum _ fun w _ ↦ hpair_int z w).const_mul δ
  rw [integral_add hterm1_int hterm2_int]
  have ht1 : ∫ u, (∑ z : Lat d n, (branchStep δ (y z) (u z) - y z) * F z) ^ 2 ∂branchPi d n =
      δ * ∑ z : Lat d n, y z * (F z) ^ 2 := by
    have hsq := integral_pi_sum_sq (ι := Lat d n) (ν := unif01)
      (fun z r ↦ (branchStep δ (y z) r - y z) * F z)
      (fun z ↦ (((measurable_branchStep _).comp (measurable_const.prodMk measurable_id)).sub
        measurable_const).mul_const _)
      (fun z ↦ ⟨(3 * y z + δ) * |F z|, fun r ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_branchStep_sub_le hδ (hy z) r) (abs_nonneg _)⟩)
      (fun z ↦ by
        rw [integral_mul_const, integral_sub (integrable_branchStep_unif hδ (hy z))
          (integrable_const _), integral_branchStep hδ (hy z), integral_const, probReal_univ,
          smul_eq_mul, one_mul, sub_self, zero_mul]) Finset.univ
    rw [branchPi, hsq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp_rw [mul_pow, integral_mul_const, integral_branchStep_sub_sq hδ (hy z)]
    ring
  have hbr_sq_int : ∀ z : Lat d n,
      ∫ u, (branchStep δ (y z) (u z)) ^ 2 ∂branchPi d n = (y z) ^ 2 + δ * y z := fun z ↦ by
    have hsq_int : Integrable (fun r ↦ (branchStep δ (y z) r) ^ 2) unif01 := by
      obtain ⟨C, hC⟩ := hbr_bdd z
      exact Integrable.of_bound
        (((measurable_branchStep _).comp (measurable_const.prodMk measurable_id)).pow_const 2
          |>.aestronglyMeasurable)
        (C ^ 2) (ae_of_all _ fun r ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hC r) 2)
    rw [branchPi, integral_pi_coord z (fun r ↦ (branchStep δ (y z) r) ^ 2)]
    have hexp : ∀ r, (branchStep δ (y z) r) ^ 2 =
        (branchStep δ (y z) r - y z) ^ 2 + 2 * y z * branchStep δ (y z) r - (y z) ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hexp]
    have hsub_sq_int : Integrable (fun r ↦ (branchStep δ (y z) r - y z) ^ 2) unif01 := by
      have : (fun r ↦ (branchStep δ (y z) r - y z) ^ 2) =
          fun r ↦ (branchStep δ (y z) r) ^ 2 - 2 * y z * branchStep δ (y z) r + (y z) ^ 2 := by
        ext r; ring
      rw [this]
      exact (hsq_int.sub ((integrable_branchStep_unif hδ (hy z)).const_mul _)).add
        (integrable_const _)
    have hadd_int : Integrable
        (fun r ↦ (branchStep δ (y z) r - y z) ^ 2 + 2 * y z * branchStep δ (y z) r) unif01 :=
      hsub_sq_int.add ((integrable_branchStep_unif hδ (hy z)).const_mul _)
    rw [integral_sub hadd_int (integrable_const _),
      integral_add hsub_sq_int ((integrable_branchStep_unif hδ (hy z)).const_mul _),
      integral_const_mul, integral_branchStep_sub_sq hδ (hy z),
      integral_branchStep hδ (hy z), integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  have ht2 : ∫ u, δ * ∑ z : Lat d n, ∑ w : Lat d n,
        branchStep δ (y z) (u z) * branchStep δ (y w) (u w) *
          (F z * F w * truncCov h n (gridPt d n z) (gridPt d n w)) ∂branchPi d n =
      δ * (∑ z : Lat d n, ∑ w : Lat d n,
        y z * y w * F z * F w * truncCov h n (gridPt d n z) (gridPt d n w)) +
      δ ^ 2 * (∑ z : Lat d n,
        y z * (F z) ^ 2 * truncCov h n (gridPt d n z) (gridPt d n z)) := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun z _ ↦
      integrable_finsetSum _ fun w _ ↦ hpair_int z w]
    have hzw : ∀ z : Lat d n,
        ∫ u, (∑ w : Lat d n, branchStep δ (y z) (u z) * branchStep δ (y w) (u w) *
            (F z * F w * truncCov h n (gridPt d n z) (gridPt d n w))) ∂branchPi d n =
          (∑ w : Lat d n, y z * y w * F z * F w * truncCov h n (gridPt d n z) (gridPt d n w)) +
          δ * (y z * (F z) ^ 2 * truncCov h n (gridPt d n z) (gridPt d n z)) := fun z ↦ by
      rw [integral_finsetSum Finset.univ fun w _ ↦ hpair_int z w]
      have hterm : ∀ w : Lat d n,
          ∫ u, branchStep δ (y z) (u z) * branchStep δ (y w) (u w) *
              (F z * F w * truncCov h n (gridPt d n z) (gridPt d n w)) ∂branchPi d n =
            y z * y w * F z * F w * truncCov h n (gridPt d n z) (gridPt d n w) +
            if w = z then δ * (y z * (F z) ^ 2 * truncCov h n (gridPt d n z) (gridPt d n z))
            else 0 := fun w ↦ by
        rw [integral_mul_const]
        by_cases hwz : w = z
        · subst hwz
          simp only [↓reduceIte, ← sq]
          rw [hbr_sq_int w]; ring
        · simp only [hwz, ↓reduceIte, add_zero]
          rw [branchPi, integral_pi_mul_two_coords (Ne.symm hwz) _ _,
            integral_branchStep hδ (hy z), integral_branchStep hδ (hy w)]
          ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hzw, Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
    ring
  rw [ht1, ht2]
  ring

/-- Uniform fourth-central-moment bound for one Markov step:
`E[D^4] ≤ 1600 * δ_n^2 * M_f^4 * (1 + C_g^2) * (1 + M^4)`. -/
theorem integral_chainStep_pairing_sub_four_le {d n : ℕ} {C_g M_f : ℝ}
    (hMf : 0 ≤ M_f)
    {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {y : Lat d n → ℝ} (hy : ∀ z, 0 ≤ y z)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ x, |f x| ≤ M_f) :
    ∫ ξ, ((∑ z : Lat d n, chainStep d n C_g h y ξ z * f (gridPt d n z)) -
        (∑ z : Lat d n, y z * rwOp d n C_g f z)) ^ 4 ∂stepLaw d n ≤
      1600 * (timeStep d n C_g) ^ 2 * M_f ^ 4 * (1 + C_g ^ 2) *
        (1 + (∑ z : Lat d n, y z) ^ 4) := by
  set δ := timeStep d n C_g
  set F : Lat d n → ℝ := rwOp d n C_g f
  set M : ℝ := ∑ z : Lat d n, y z
  have hδ : 0 < δ := timeStep_pos d n C_g
  have hδ1 : δ ≤ 1 := timeStep_le_one d n C_g
  have hM : 0 ≤ M := Finset.sum_nonneg fun z _ ↦ hy z
  have hF : ∀ z, |F z| ≤ M_f := fun z ↦ abs_rwOp_le hf z
  have htrunc_le : ∀ x₁ x₂, |truncCov h n x₁ x₂| ≤ C_g := fun x₁ x₂ ↦ by
    unfold truncCov
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ h k x₁ * h k x₂) (n + 1)]
    exact htrunc (n + 1) x₁ x₂
  have hsub4 := integrable_chainStep_poly hsum hy f 4
  rw [stepLaw, integral_prod _ hsub4]
  have hdec : ∀ (u : Lat d n → ℝ) (σ : Fin (n + 1) → Bool),
      ((∑ z : Lat d n, chainStep d n C_g h y (u, σ) z * f (gridPt d n z)) -
          (∑ z : Lat d n, y z * rwOp d n C_g f z)) ^ 4 =
        ((∑ z : Lat d n, (branchStep δ (y z) (u z) - y z) * F z) +
          Real.sqrt δ * ∑ j : Fin (n + 1), radSign (σ j) *
            (∑ z : Lat d n, branchStep δ (y z) (u z) * F z * h j.1 (gridPt d n z))) ^ 4 :=
    fun u σ ↦ congrArg (· ^ 4) (chainStep_pairing_sub_eq C_g h y f (u, σ))
  simp_rw [hdec]
  have hinner_le : ∀ u : Lat d n → ℝ,
      ∫ σ, ((∑ z : Lat d n, (branchStep δ (y z) (u z) - y z) * F z) +
        Real.sqrt δ * ∑ j : Fin (n + 1), radSign (σ j) *
          (∑ z : Lat d n, branchStep δ (y z) (u z) * F z * h j.1 (gridPt d n z))) ^ 4
        ∂radPi n ≤
        8 * (∑ z : Lat d n, (branchStep δ (y z) (u z) - y z) * F z) ^ 4 +
        32 * δ ^ 2 * C_g ^ 2 * M_f ^ 4 *
          (∑ z : Lat d n, branchStep δ (y z) (u z)) ^ 4 := fun u ↦ by
    let A : ℝ := ∑ z : Lat d n, (branchStep δ (y z) (u z) - y z) * F z
    let a : Fin (n + 1) → ℝ := fun j ↦
      ∑ z : Lat d n, branchStep δ (y z) (u z) * F z * h j.1 (gridPt d n z)
    have hpt : ∀ σ : Fin (n + 1) → Bool,
        (A + Real.sqrt δ * ∑ j : Fin (n + 1), radSign (σ j) * a j) ^ 4 ≤
          8 * A ^ 4 + 8 * δ ^ 2 * (∑ j : Fin (n + 1), radSign (σ j) * a j) ^ 4 := fun σ ↦ by
      set B := Real.sqrt δ * ∑ j : Fin (n + 1), radSign (σ j) * a j
      have hB4 : B ^ 4 = δ ^ 2 * (∑ j : Fin (n + 1), radSign (σ j) * a j) ^ 4 := by
        dsimp only [B]
        rw [mul_pow, show (Real.sqrt δ) ^ 4 = ((Real.sqrt δ) ^ 2) ^ 2 by ring,
          Real.sq_sqrt hδ.le]
      have h8 : (A + B) ^ 4 ≤ 8 * (A ^ 4 + B ^ 4) := by
        nlinarith [sq_nonneg (A - B), sq_nonneg (A ^ 2 - B ^ 2), sq_nonneg (A + B)]
      linarith
    have h1 := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
      (Integrable.of_finite (μ := radPi n)) (ae_of_all _ hpt)
    rw [integral_add (integrable_const _) (Integrable.of_finite (μ := radPi n)),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at h1
    have hkh := integral_radPi_sum_four_le a
    have ha2 : ∑ j : Fin (n + 1), (a j) ^ 2 ≤
        C_g * M_f ^ 2 * (∑ z : Lat d n, branchStep δ (y z) (u z)) ^ 2 := by
      have heq : ∑ j : Fin (n + 1), (a j) ^ 2 =
          ∑ z : Lat d n, ∑ w : Lat d n,
            branchStep δ (y z) (u z) * branchStep δ (y w) (u w) *
              F z * F w * truncCov h n (gridPt d n z) (gridPt d n w) := by
        simp only [a, sq, Finset.sum_mul, Finset.mul_sum, truncCov]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq]
      calc ∑ z : Lat d n, ∑ w : Lat d n, _
          ≤ ∑ z : Lat d n, ∑ w : Lat d n,
              branchStep δ (y z) (u z) * branchStep δ (y w) (u w) * (M_f ^ 2 * C_g) := by
            refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun w _ ↦ ?_
            have hnn : 0 ≤ branchStep δ (y z) (u z) * branchStep δ (y w) (u w) :=
              mul_nonneg (branchStep_nonneg hδ _) (branchStep_nonneg hδ _)
            have habs :
                F z * F w * truncCov h n (gridPt d n z) (gridPt d n w) ≤ M_f ^ 2 * C_g := by
              refine (le_abs_self _).trans ?_
              rw [abs_mul, abs_mul, sq]
              exact mul_le_mul (mul_le_mul (hF z) (hF w) (abs_nonneg _) hMf)
                (htrunc_le _ _) (abs_nonneg _) (by positivity)
            nlinarith
        _ = C_g * M_f ^ 2 * (∑ z : Lat d n, branchStep δ (y z) (u z)) ^ 2 := by
            simp only [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
    have ha4 : (∑ j : Fin (n + 1), (a j) ^ 2) ^ 2 ≤
        C_g ^ 2 * M_f ^ 4 * (∑ z : Lat d n, branchStep δ (y z) (u z)) ^ 4 := by
      have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ha2 2
      refine hsq.trans_eq ?_
      ring
    calc ∫ σ, _ ∂radPi n
        ≤ 8 * A ^ 4 + 8 * δ ^ 2 * (4 * (∑ j : Fin (n + 1), (a j) ^ 2) ^ 2) :=
          h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hkh (by positivity)))
      _ ≤ 8 * A ^ 4 + 32 * δ ^ 2 *
            (C_g ^ 2 * M_f ^ 4 * (∑ z : Lat d n, branchStep δ (y z) (u z)) ^ 4) := by
          nlinarith [sq_nonneg δ]
      _ = _ := by ring
  have hbr_four_gen : ∀ (W : Lat d n → ℝ) (MW : ℝ), 0 ≤ MW → (∀ z, |W z| ≤ MW) →
      ∫ u, (∑ z : Lat d n, (branchStep δ (y z) (u z) - y z) * W z) ^ 4 ∂branchPi d n ≤
        MW ^ 4 * (4 * δ ^ 2 * M ^ 2 + δ ^ 3 * M) := by
    intro W MW hMW hW
    have hpi := integral_pi_sum_four_le (ι := Lat d n) (ν := unif01)
      (fun z r ↦ (branchStep δ (y z) r - y z) * W z)
      (fun z ↦ (((measurable_branchStep _).comp (measurable_const.prodMk measurable_id)).sub
        measurable_const).mul_const _)
      (fun z ↦ ⟨(3 * y z + δ) * MW, fun r ↦ by
        rw [abs_mul]
        exact mul_le_mul (abs_branchStep_sub_le hδ (hy z) r) (hW z)
          (abs_nonneg _) (by linarith [hy z])⟩)
      (fun z ↦ by
        rw [integral_mul_const, integral_sub (integrable_branchStep_unif hδ (hy z))
          (integrable_const _), integral_branchStep hδ (hy z), integral_const, probReal_univ,
          smul_eq_mul, one_mul, sub_self, zero_mul]) Finset.univ
    rw [branchPi]
    refine hpi.trans ?_
    have ht1 : ∑ z : Lat d n, ∫ r, ((branchStep δ (y z) r - y z) * W z) ^ 4 ∂unif01 ≤
        MW ^ 4 * (δ ^ 2 * M ^ 2 + δ ^ 3 * M) := by
      calc ∑ z : Lat d n, ∫ r, ((branchStep δ (y z) r - y z) * W z) ^ 4 ∂unif01
          = ∑ z : Lat d n, (∫ r, (branchStep δ (y z) r - y z) ^ 4 ∂unif01) * (W z) ^ 4 := by
            refine Finset.sum_congr rfl fun z _ ↦ by simp_rw [mul_pow, integral_mul_const]
        _ ≤ ∑ z : Lat d n, (δ ^ 2 * (y z) ^ 2 + δ ^ 3 * y z) * MW ^ 4 := by
            refine Finset.sum_le_sum fun z _ ↦ mul_le_mul
              (integral_branchStep_sub_four_le hδ (hy z))
              (by
                have h4 : (W z) ^ 4 = |W z| ^ 4 := by
                  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
                rw [h4]
                exact pow_le_pow_left₀ (abs_nonneg _) (hW z) 4)
              (by positivity)
              (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
                (mul_nonneg (pow_nonneg hδ.le 3) (hy z)))
        _ = MW ^ 4 * (δ ^ 2 * (∑ z : Lat d n, (y z) ^ 2) + δ ^ 3 * M) := by
            simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, M]
            ring
        _ ≤ MW ^ 4 * (δ ^ 2 * M ^ 2 + δ ^ 3 * M) := by
            have hsq : ∑ z : Lat d n, (y z) ^ 2 ≤ M ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (fun z _ ↦ hy z)
            have hM4 : 0 ≤ MW ^ 4 := by positivity
            exact mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hsq (sq_nonneg δ)) le_rfl) hM4
    have ht2 : ∑ z : Lat d n, ∫ r, ((branchStep δ (y z) r - y z) * W z) ^ 2 ∂unif01 ≤
        MW ^ 2 * (δ * M) := by
      calc ∑ z : Lat d n, ∫ r, ((branchStep δ (y z) r - y z) * W z) ^ 2 ∂unif01
          = ∑ z : Lat d n, (∫ r, (branchStep δ (y z) r - y z) ^ 2 ∂unif01) * (W z) ^ 2 := by
            refine Finset.sum_congr rfl fun z _ ↦ by simp_rw [mul_pow, integral_mul_const]
        _ = ∑ z : Lat d n, (δ * y z) * (W z) ^ 2 := by
            refine Finset.sum_congr rfl fun z _ ↦ by rw [integral_branchStep_sub_sq hδ (hy z)]
        _ ≤ ∑ z : Lat d n, (δ * y z) * MW ^ 2 := by
            refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
              (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hW z) 2)
              (mul_nonneg hδ.le (hy z))
        _ = MW ^ 2 * (δ * M) := by simp only [← Finset.mul_sum, ← Finset.sum_mul, M]; ring
    have ht2_sq :
        (∑ z : Lat d n, ∫ r, ((branchStep δ (y z) r - y z) * W z) ^ 2 ∂unif01) ^ 2 ≤
        MW ^ 4 * (δ ^ 2 * M ^ 2) := by
      have hsq := pow_le_pow_left₀
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ht2 2
      calc _ ≤ (MW ^ 2 * (δ * M)) ^ 2 := hsq
        _ = MW ^ 4 * (δ ^ 2 * M ^ 2) := by ring
    linarith
  have hA4_int := integrable_branchStep_sub_sum_pow (d := d) (n := n) hδ hy F 4
  have hS4_int : Integrable (fun u : Lat d n → ℝ ↦
      (∑ z : Lat d n, branchStep δ (y z) (u z)) ^ 4) (branchPi d n) :=
    integrable_pi_sum_pow (ν := unif01)
      (fun z r ↦ branchStep δ (y z) r)
      (fun z ↦ (measurable_branchStep _).comp (measurable_const.prodMk measurable_id))
      (fun z ↦ ⟨2 * y z + δ, fun r ↦ by
        rw [abs_of_nonneg (branchStep_nonneg hδ r)]; exact branchStep_le hδ (hy z) r⟩)
      Finset.univ 4
  have hbound_int : Integrable (fun u : Lat d n → ℝ ↦
      8 * (∑ z : Lat d n, (branchStep δ (y z) (u z) - y z) * F z) ^ 4 +
      32 * δ ^ 2 * C_g ^ 2 * M_f ^ 4 *
        (∑ z : Lat d n, branchStep δ (y z) (u z)) ^ 4) (branchPi d n) :=
    (hA4_int.const_mul 8).add (hS4_int.const_mul _)
  have houter := integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ by positivity)
    hbound_int (ae_of_all _ hinner_le)
  rw [integral_add (hA4_int.const_mul 8) (hS4_int.const_mul _),
    integral_const_mul, integral_const_mul] at houter
  have hbr_F := hbr_four_gen F M_f hMf hF
  have hbr_S : ∫ u, (∑ z : Lat d n, branchStep δ (y z) (u z)) ^ 4 ∂branchPi d n ≤
      48 * (1 + M ^ 4) := by
    have hptS : ∀ u : Lat d n → ℝ,
        (∑ z : Lat d n, branchStep δ (y z) (u z)) ^ 4 ≤
          8 * M ^ 4 +
            8 * (∑ z : Lat d n, (branchStep δ (y z) (u z) - y z) * 1) ^ 4 := fun u ↦ by
      set D := ∑ z : Lat d n, (branchStep δ (y z) (u z) - y z) * 1
      have hsum_eq : ∑ z : Lat d n, branchStep δ (y z) (u z) = M + D := by
        simp only [D, mul_one, Finset.sum_sub_distrib, M]; ring
      rw [hsum_eq]
      nlinarith [sq_nonneg (M - D), sq_nonneg (M ^ 2 - D ^ 2), sq_nonneg (M + D)]
    have hD_int := integrable_branchStep_sub_sum_pow (d := d) (n := n) hδ hy (fun _ ↦ 1) 4
    have hS_bd_int : Integrable (fun u : Lat d n → ℝ ↦
        8 * M ^ 4 + 8 * (∑ z : Lat d n, (branchStep δ (y z) (u z) - y z) * 1) ^ 4)
        (branchPi d n) :=
      (integrable_const _).add (hD_int.const_mul 8)
    have hiS := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
      hS_bd_int (ae_of_all _ hptS)
    rw [integral_add (integrable_const _) (hD_int.const_mul 8), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul] at hiS
    have h1 := hbr_four_gen (fun _ ↦ 1) 1 zero_le_one (fun _ ↦ by norm_num)
    simp only [one_pow, one_mul] at h1
    have hM2 : M ^ 2 ≤ 1 + M ^ 4 := by nlinarith [sq_nonneg (M ^ 2 - 1)]
    have hM1 : M ≤ 1 + M ^ 4 := by nlinarith [sq_nonneg (M - 1), sq_nonneg (M ^ 2 - 1)]
    have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
    have hδ3 : δ ^ 3 ≤ 1 := by nlinarith
    have hbr1 : 4 * δ ^ 2 * M ^ 2 + δ ^ 3 * M ≤ 5 * (1 + M ^ 4) := by nlinarith
    linarith [hiS.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h1.trans hbr1) (by norm_num)))]
  have hM2 : M ^ 2 ≤ 1 + M ^ 4 := by nlinarith [sq_nonneg (M ^ 2 - 1)]
  have hM1 : M ≤ 1 + M ^ 4 := by nlinarith [sq_nonneg (M - 1), sq_nonneg (M ^ 2 - 1)]
  have hδ3 : δ ^ 3 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
  have hF_bd : 8 * (M_f ^ 4 * (4 * δ ^ 2 * M ^ 2 + δ ^ 3 * M)) ≤
      40 * δ ^ 2 * M_f ^ 4 * (1 + M ^ 4) := by
    have hinner1 : 4 * δ ^ 2 * M ^ 2 + δ ^ 3 * M ≤ 5 * δ ^ 2 * (1 + M ^ 4) := by
      nlinarith [sq_nonneg δ]
    have hMf4 : 0 ≤ M_f ^ 4 := by positivity
    nlinarith
  have hE_bd : 32 * δ ^ 2 * C_g ^ 2 * M_f ^ 4 * (48 * (1 + M ^ 4)) =
      1536 * δ ^ 2 * C_g ^ 2 * M_f ^ 4 * (1 + M ^ 4) := by ring
  refine houter.trans ?_
  have hcomb := add_le_add
    (mul_le_mul_of_nonneg_left hbr_F (by norm_num : (0 : ℝ) ≤ 8))
    (mul_le_mul_of_nonneg_left hbr_S (by positivity : 0 ≤ 32 * δ ^ 2 * C_g ^ 2 * M_f ^ 4))
  refine hcomb.trans ?_
  have hpos : 0 ≤ δ ^ 2 * M_f ^ 4 * (1 + M ^ 4) := by positivity
  have hposC : 0 ≤ δ ^ 2 * C_g ^ 2 * M_f ^ 4 * (1 + M ^ 4) := by positivity
  nlinarith

/-- One-step `L⁴` Grönwall bound for the total mass `M_{k+1} = ∑ z, chainStep y ξ z`. -/
theorem integral_totalMass_step_four_le {d n : ℕ} {C_g : ℝ} (hCg : 0 ≤ C_g)
    {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {y : Lat d n → ℝ} (hy : ∀ z, 0 ≤ y z) :
    ∫ ξ, (1 + (∑ z : Lat d n, chainStep d n C_g h y ξ z) ^ 4) ∂stepLaw d n ≤
      (1 + 5000 * (1 + C_g ^ 2) * timeStep d n C_g) *
        (1 + (∑ z : Lat d n, y z) ^ 4) := by
  set δ := timeStep d n C_g
  set M : ℝ := ∑ z : Lat d n, y z
  let D : StepSpace d n → ℝ := fun ξ ↦ (∑ z : Lat d n, chainStep d n C_g h y ξ z) - M
  have hδ : 0 < δ := timeStep_pos d n C_g
  have hδ1 : δ ≤ 1 := timeStep_le_one d n C_g
  have hM : 0 ≤ M := Finset.sum_nonneg fun z _ ↦ hy z
  have hDeq : ∀ ξ, D ξ =
      (∑ z : Lat d n, chainStep d n C_g h y ξ z * (1 : ℝ)) -
        (∑ z : Lat d n, y z * rwOp d n C_g (fun _ ↦ 1) z) := fun ξ ↦ by
    simp [D, M]
  have hD1 : Integrable D (stepLaw d n) := by
    simpa only [pow_one, ← hDeq] using integrable_chainStep_poly hsum hy (fun _ ↦ 1) 1
  have hD2 : Integrable (fun ξ ↦ (D ξ) ^ 2) (stepLaw d n) := by
    simpa only [← hDeq] using integrable_chainStep_poly hsum hy (fun _ ↦ 1) 2
  have hD4 : Integrable (fun ξ ↦ (D ξ) ^ 4) (stepLaw d n) := by
    simpa only [← hDeq] using integrable_chainStep_poly hsum hy (fun _ ↦ 1) 4
  have hmean : ∫ ξ, D ξ ∂stepLaw d n = 0 := by
    have hm := integral_chainStep_pairing hsum hy (fun _ ↦ 1)
    simp only [mul_one, rwOp_const] at hm
    have hi : Integrable (fun ξ ↦ ∑ z : Lat d n, chainStep d n C_g h y ξ z)
        (stepLaw d n) := by
      have heq : (fun ξ : StepSpace d n ↦ ∑ z : Lat d n, chainStep d n C_g h y ξ z) =
          fun ξ ↦ D ξ + M := by ext ξ; dsimp only [D]; ring
      rw [heq]; exact hD1.add (integrable_const M)
    rw [show D = fun ξ ↦ (∑ z : Lat d n, chainStep d n C_g h y ξ z) - M from rfl,
      integral_sub hi (integrable_const M), hm, integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self]
  have hvar : ∫ ξ, (D ξ) ^ 2 ∂stepLaw d n ≤ δ * (1 + 2 * C_g) * (M + M ^ 2) := by
    have hv := integral_chainStep_pairing_sub_sq hsum hy (fun _ ↦ 1)
    simp only [mul_one, rwOp_const, one_pow] at hv
    rw [show (fun ξ ↦ (D ξ) ^ 2) =
      fun ξ ↦ ((∑ z : Lat d n, chainStep d n C_g h y ξ z) - (∑ z : Lat d n, y z)) ^ 2 by
        ext ξ; rfl, hv]
    have htrunc_le : ∀ x₁ x₂, |truncCov h n x₁ x₂| ≤ C_g := fun x₁ x₂ ↦ by
      unfold truncCov
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ h k x₁ * h k x₂) (n + 1)]
      exact htrunc (n + 1) x₁ x₂
    have ht2 : ∑ z : Lat d n, ∑ w : Lat d n,
        y z * y w * truncCov h n (gridPt d n z) (gridPt d n w) ≤ C_g * M ^ 2 := by
      calc ∑ z : Lat d n, ∑ w : Lat d n, _
          ≤ ∑ z : Lat d n, ∑ w : Lat d n, y z * y w * C_g := by
            refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun w _ ↦
              mul_le_mul_of_nonneg_left ((le_abs_self _).trans (htrunc_le _ _))
                (mul_nonneg (hy z) (hy w))
        _ = C_g * M ^ 2 := by
            simp only [M, sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
    have ht3 : ∑ z : Lat d n, y z * truncCov h n (gridPt d n z) (gridPt d n z) ≤ C_g * M := by
      calc ∑ z : Lat d n, _
          ≤ ∑ z : Lat d n, y z * C_g :=
            Finset.sum_le_sum fun z _ ↦
              mul_le_mul_of_nonneg_left ((le_abs_self _).trans (htrunc_le _ _)) (hy z)
        _ = C_g * M := by rw [← Finset.sum_mul]; ring
    have hδ2 : δ ^ 2 ≤ δ := by nlinarith
    have hterm3 : δ ^ 2 * (∑ z : Lat d n, y z * truncCov h n (gridPt d n z) (gridPt d n z)) ≤
        δ * (C_g * M) := by
      have h1 : δ ^ 2 * (∑ z : Lat d n, y z * truncCov h n (gridPt d n z) (gridPt d n z)) ≤
          δ ^ 2 * (C_g * M) := mul_le_mul_of_nonneg_left ht3 (sq_nonneg δ)
      exact h1.trans (mul_le_mul_of_nonneg_right hδ2 (mul_nonneg hCg hM))
    have hterm2 : δ * (∑ z : Lat d n, ∑ w : Lat d n,
          y z * y w * truncCov h n (gridPt d n z) (gridPt d n w)) ≤ δ * (C_g * M ^ 2) :=
      mul_le_mul_of_nonneg_left ht2 hδ.le
    change δ * M + δ * (∑ z : Lat d n, ∑ w : Lat d n,
        y z * y w * truncCov h n (gridPt d n z) (gridPt d n w)) +
      δ ^ 2 * (∑ z : Lat d n, y z * truncCov h n (gridPt d n z) (gridPt d n z)) ≤ _
    nlinarith [mul_nonneg hδ.le (sq_nonneg M), mul_nonneg hδ.le (mul_nonneg hCg hM),
      mul_nonneg hδ.le (mul_nonneg hCg (sq_nonneg M))]
  have hfour : ∫ ξ, (D ξ) ^ 4 ∂stepLaw d n ≤
      1600 * δ ^ 2 * (1 + C_g ^ 2) * (1 + M ^ 4) := by
    have h4 := integral_chainStep_pairing_sub_four_le zero_le_one hsum htrunc hy
      (f := fun _ ↦ 1) (fun _ ↦ by norm_num)
    simp only [mul_one, rwOp_const, one_pow] at h4
    simpa only [D, M] using h4
  have hpt : ∀ ξ : StepSpace d n,
      1 + (∑ z : Lat d n, chainStep d n C_g h y ξ z) ^ 4 ≤
        (1 + M ^ 4) + 4 * M ^ 3 * D ξ + (6 + 2 * δ) * M ^ 2 * (D ξ) ^ 2 +
          (1 + 2 / δ) * (D ξ) ^ 4 := fun ξ ↦ by
    have hsum_eq : ∑ z : Lat d n, chainStep d n C_g h y ξ z = M + D ξ := by simp [D]
    rw [hsum_eq]
    have hamgm : 4 * M * (D ξ) ^ 3 ≤ 2 * δ * M ^ 2 * (D ξ) ^ 2 + (2 / δ) * (D ξ) ^ 4 := by
      have hdiv : 0 ≤ (2 / δ) * (δ * M * D ξ - (D ξ) ^ 2) ^ 2 := by positivity
      have hexp : (2 / δ) * (δ * M * D ξ - (D ξ) ^ 2) ^ 2 =
          2 * δ * M ^ 2 * (D ξ) ^ 2 + (2 / δ) * (D ξ) ^ 4 - 4 * M * (D ξ) ^ 3 := by
        field_simp [hδ.ne']; ring
      linarith
    nlinarith
  have hi1 : Integrable (fun ξ ↦ (1 + M ^ 4) + 4 * M ^ 3 * D ξ) (stepLaw d n) :=
    (integrable_const _).add (hD1.const_mul _)
  have hi2 : Integrable (fun ξ ↦ (1 + M ^ 4) + 4 * M ^ 3 * D ξ +
      (6 + 2 * δ) * M ^ 2 * (D ξ) ^ 2) (stepLaw d n) :=
    hi1.add (hD2.const_mul _)
  have hi3 : Integrable (fun ξ ↦ (1 + M ^ 4) + 4 * M ^ 3 * D ξ +
      (6 + 2 * δ) * M ^ 2 * (D ξ) ^ 2 + (1 + 2 / δ) * (D ξ) ^ 4) (stepLaw d n) :=
    hi2.add (hD4.const_mul _)
  have hi := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) hi3 (ae_of_all _ hpt)
  rw [integral_add hi2 (hD4.const_mul _), integral_add hi1 (hD2.const_mul _),
      integral_add (integrable_const _) (hD1.const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, hmean, mul_zero, add_zero,
      integral_const_mul, integral_const_mul] at hi
  refine hi.trans ?_
  have hM3 : M ^ 3 ≤ 1 + M ^ 4 := by nlinarith [sq_nonneg (M ^ 2 - M), sq_nonneg (M - 1)]
  have hM2_mul : M ^ 2 * (M + M ^ 2) ≤ 2 * (1 + M ^ 4) := by nlinarith
  have hC1 : 1 + 2 * C_g ≤ 2 * (1 + C_g ^ 2) := by nlinarith [sq_nonneg (C_g - 1)]
  have hterm2 : (6 + 2 * δ) * M ^ 2 * (∫ ξ, (D ξ) ^ 2 ∂stepLaw d n) ≤
      32 * (1 + C_g ^ 2) * δ * (1 + M ^ 4) := by
    calc (6 + 2 * δ) * M ^ 2 * (∫ ξ, (D ξ) ^ 2 ∂stepLaw d n)
        ≤ 8 * M ^ 2 * (δ * (1 + 2 * C_g) * (M + M ^ 2)) := by
          refine mul_le_mul (by nlinarith [sq_nonneg M]) hvar
            (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      _ = 8 * δ * (1 + 2 * C_g) * (M ^ 2 * (M + M ^ 2)) := by ring
      _ ≤ 8 * δ * (2 * (1 + C_g ^ 2)) * (2 * (1 + M ^ 4)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hC1 (by positivity)) hM2_mul
            (by positivity) (by positivity)
      _ = 32 * (1 + C_g ^ 2) * δ * (1 + M ^ 4) := by ring
  have hterm4 : (1 + 2 / δ) * (∫ ξ, (D ξ) ^ 4 ∂stepLaw d n) ≤
      4800 * (1 + C_g ^ 2) * δ * (1 + M ^ 4) := by
    have hcoeff : (1 + 2 / δ) * δ ^ 2 ≤ 3 * δ := by
      have heq : (1 + 2 / δ) * δ ^ 2 = δ ^ 2 + 2 * δ := by field_simp [hδ.ne']
      rw [heq]; nlinarith
    calc (1 + 2 / δ) * (∫ ξ, (D ξ) ^ 4 ∂stepLaw d n)
        ≤ (1 + 2 / δ) * (1600 * δ ^ 2 * (1 + C_g ^ 2) * (1 + M ^ 4)) :=
          mul_le_mul_of_nonneg_left hfour (by positivity)
      _ = 1600 * ((1 + 2 / δ) * δ ^ 2) * (1 + C_g ^ 2) * (1 + M ^ 4) := by ring
      _ ≤ 1600 * (3 * δ) * (1 + C_g ^ 2) * (1 + M ^ 4) := by
          have hnn : 0 ≤ (1 + C_g ^ 2) * (1 + M ^ 4) := by positivity
          nlinarith
      _ = 4800 * (1 + C_g ^ 2) * δ * (1 + M ^ 4) := by ring
  have hnn_all : 0 ≤ (1 + C_g ^ 2) * (δ * (1 + M ^ 4)) := by positivity
  nlinarith

end OneStepKernel

/-! ### 2. Infinite-Horizon Chain Space and Fubini Conditioning -/

section ChainSpace

/-- Canonical trajectory probability space `ℕ → StepSpace d n` of independent steps. -/
abbrev ChainΩ (d n : ℕ) := ℕ → StepSpace d n

/-- Product probability law `Measure.infinitePi (fun _ ↦ stepLaw d n)` on `ChainΩ d n`. -/
noncomputable def chainP (d n : ℕ) : Measure (ChainΩ d n) :=
  Measure.infinitePi fun _ : ℕ ↦ stepLaw d n

instance instIsProbabilityMeasureChainP (d n : ℕ) : IsProbabilityMeasure (chainP d n) := by
  unfold chainP; infer_instance

/-- Default element of `StepSpace d n`. -/
def stepDefault (d n : ℕ) : StepSpace d n := (fun _ ↦ 0, fun _ ↦ false)

/-- Recursive lattice mass configuration at discrete time `k`. -/
noncomputable def chainState (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (C_g : ℝ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) :
    ℕ → ChainΩ d n → Lat d n → ℝ
  | 0, _ => initWeights d n μ
  | k + 1, ω => chainStep d n C_g h (chainState d n μ C_g h k ω) (ω k)

@[simp]
lemma chainState_zero (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (C_g : ℝ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (ω : ChainΩ d n) :
    chainState d n μ C_g h 0 ω = initWeights d n μ := rfl

@[simp]
lemma chainState_succ (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (C_g : ℝ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) (ω : ChainΩ d n) :
    chainState d n μ C_g h (k + 1) ω =
      chainStep d n C_g h (chainState d n μ C_g h k ω) (ω k) := rfl

lemma chainState_nonneg {d n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (k : ℕ) (ω : ChainΩ d n) (z : Lat d n) :
    0 ≤ chainState d n μ C_g h k ω z := by
  cases k with
  | zero => exact initWeights_nonneg d n μ z
  | succ k => exact chainStep_nonneg hsum _ _ z

lemma measurable_chainState (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (C_g : ℝ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) :
    Measurable (chainState d n μ C_g h k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact (measurable_chainStep d n C_g h).comp (ih.prodMk (measurable_pi_apply k))

lemma chainState_depends_on_past (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (C_g : ℝ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ)
    {ω₁ ω₂ : ChainΩ d n} (heq : ∀ i < k, ω₁ i = ω₂ i) :
    chainState d n μ C_g h k ω₁ = chainState d n μ C_g h k ω₂ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [chainState_succ]
    rw [ih fun i hi ↦ heq i (Nat.lt_succ_of_lt hi), heq k (Nat.lt_succ_self k)]

/-- Deterministic upper bound on total mass at fixed `(n, k)`, giving automatic integrability of
all polynomial expressions in `chainState`. -/
lemma exists_sum_chainState_le {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g) (k : ℕ) :
    ∃ B ≥ 0, ∀ ω : ChainΩ d n, ∑ z : Lat d n, chainState d n μ C_g h k ω z ≤ B := by
  induction k with
  | zero =>
    refine ⟨(μ Set.univ).toReal, ENNReal.toReal_nonneg, fun _ ↦ ?_⟩
    rw [chainState_zero, sum_initWeights]
  | succ k ih =>
    obtain ⟨B, hB, hbd⟩ := ih
    refine ⟨3 * B + (3 / 2) * (Fintype.card (Lat d n) : ℝ) * timeStep d n C_g,
      by positivity [timeStep_pos d n C_g], fun ω ↦ ?_⟩
    rw [chainState_succ]
    refine (sum_chainStep_le hsum (chainState_nonneg hsum k ω) (ω k)).trans ?_
    linarith [hbd ω]

/-- Fubini conditioning identity on `chainP d n`: if `G ω ξ` depends on `ω` only through
coordinates `i < k`, then `E[G ω (ω k)] = E[∫ ξ, G ω ξ ∂stepLaw d n]`. -/
theorem integral_chainP_step {d n : ℕ} (k : ℕ)
    (G : ChainΩ d n → StepSpace d n → ℝ)
    (hG_meas : Measurable (Function.uncurry G))
    (hG_bdd : ∃ C, ∀ ω ξ, |G ω ξ| ≤ C)
    (hG_past : ∀ ω₁ ω₂ : ChainΩ d n,
      (∀ i < k, ω₁ i = ω₂ i) → ∀ ξ, G ω₁ ξ = G ω₂ ξ) :
    ∫ ω, G ω (ω k) ∂chainP d n =
      ∫ ω, (∫ ξ, G ω ξ ∂stepLaw d n) ∂chainP d n := by
  classical
  obtain ⟨C, hC⟩ := hG_bdd
  let s : Finset ℕ := Finset.range (k + 1)
  have hk_mem : k ∈ s := Finset.mem_range.mpr (Nat.lt_succ_self k)
  let extS : ((i : s) → StepSpace d n) → ChainΩ d n :=
    fun p i ↦ if hi : i ∈ s then p ⟨i, hi⟩ else stepDefault d n
  have hextS_meas : Measurable extS := by
    refine Measurable.of_eval fun i ↦ ?_
    by_cases hi : i ∈ s
    · simpa [extS, hi] using measurable_pi_apply (⟨i, hi⟩ : s)
    · simp [extS, hi]
  let F₁ : ((i : s) → StepSpace d n) → ℝ := fun p ↦ G (extS p) (p ⟨k, hk_mem⟩)
  let F₂ : ((i : s) → StepSpace d n) → ℝ := fun p ↦ ∫ ξ, G (extS p) ξ ∂stepLaw d n
  have hF₁_meas : Measurable F₁ := by
    have hcomp := hG_meas.comp (hextS_meas.prodMk (measurable_pi_apply ⟨k, hk_mem⟩))
    exact hcomp
  have hF₂_meas : Measurable F₂ :=
    ((hG_meas.comp
      (hextS_meas.prodMap measurable_id)).stronglyMeasurable.integral_prod_right').measurable
  have hF₁_eq : ∀ ω : ChainΩ d n, F₁ (s.restrict ω) = G ω (ω k) := fun ω ↦ by
    dsimp only [F₁]
    have hrest : s.restrict ω ⟨k, hk_mem⟩ = ω k := rfl
    rw [hrest]
    refine hG_past (extS (s.restrict ω)) ω (fun i hi ↦ ?_) (ω k)
    have his : i ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_lt hi)
    simp [extS, his]
  have hF₂_eq : ∀ ω : ChainΩ d n,
      F₂ (s.restrict ω) = ∫ ξ, G ω ξ ∂stepLaw d n := fun ω ↦ by
    dsimp only [F₂]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    refine hG_past (extS (s.restrict ω)) ω (fun i hi ↦ ?_) ξ
    have his : i ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_lt hi)
    simp [extS, his]
  have hR₁ := @integral_restrict_infinitePi ℕ (fun _ ↦ StepSpace d n) _
    (fun _ ↦ stepLaw d n) _ ℝ _ _ s F₁ hF₁_meas.aestronglyMeasurable
  have hR₂ := @integral_restrict_infinitePi ℕ (fun _ ↦ StepSpace d n) _
    (fun _ ↦ stepLaw d n) _ ℝ _ _ s F₂ hF₂_meas.aestronglyMeasurable
  rw [← integral_congr_ae (ae_of_all _ hF₁_eq), ← integral_congr_ae (ae_of_all _ hF₂_eq),
    chainP, hR₁, hR₂]
  let p : s → Prop := fun i ↦ i.1 = k
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : s ↦ StepSpace d n) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : s ↦ stepLaw d n) p
  let huniq : Unique (Subtype p) :=
    { default := ⟨⟨k, hk_mem⟩, rfl⟩,
      uniq := fun ⟨⟨_, _⟩, hik⟩ ↦ Subtype.ext (Subtype.ext hik) }
  have hmp₁ : MeasurePreserving
      (@MeasurableEquiv.funUnique (Subtype p) (StepSpace d n) huniq _)
      (Measure.pi fun _ : Subtype p ↦ stepLaw d n) (stepLaw d n) := by
    convert @measurePreserving_funUnique (StepSpace d n) _ (stepLaw d n) (Subtype p) huniq
  have hpast_symm : ∀ (a₁ a₂ : Subtype p → StepSpace d n)
      (b : {i : s // ¬ p i} → StepSpace d n) (ξ : StepSpace d n),
      G (extS (e.symm (a₁, b))) ξ = G (extS (e.symm (a₂, b))) ξ := fun a₁ a₂ b ξ ↦ by
    refine hG_past _ _ (fun i hi ↦ ?_) ξ
    have his : i ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_lt hi)
    have hne : ¬ p ⟨i, his⟩ := Nat.ne_of_lt hi
    simp [extS, his, e, hne]
  rw [← hmp.symm.integral_comp' F₁, ← hmp.symm.integral_comp' F₂]
  let μprod := (Measure.pi fun _ : Subtype p ↦ stepLaw d n).prod
    (Measure.pi fun _ : {i : s // ¬ p i} ↦ stepLaw d n)
  have hF₁_int : Integrable (fun pq ↦ F₁ (e.symm pq)) μprod :=
    Integrable.of_bound (hF₁_meas.comp e.symm.measurable).aestronglyMeasurable C
      (ae_of_all _ fun pq ↦ by simpa only [Real.norm_eq_abs] using hC _ _)
  have hF₂_int : Integrable (fun pq ↦ F₂ (e.symm pq)) μprod :=
    Integrable.of_bound (hF₂_meas.comp e.symm.measurable).aestronglyMeasurable C
      (ae_of_all _ fun pq ↦ by
        rw [Real.norm_eq_abs]
        calc |∫ ξ, G (extS (e.symm pq)) ξ ∂stepLaw d n|
            ≤ ∫ ξ, |G (extS (e.symm pq)) ξ| ∂stepLaw d n := abs_integral_le_integral_abs
          _ ≤ ∫ _ξ, C ∂stepLaw d n :=
              integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const C)
                (ae_of_all _ fun ξ ↦ hC _ ξ)
          _ = C := by simp [probReal_univ])
  rw [integral_prod_symm _ hF₁_int, integral_prod_symm _ hF₂_int]
  refine integral_congr_ae (ae_of_all _ fun b ↦ ?_)
  have hL : ∫ a, F₁ (e.symm (a, b)) ∂(Measure.pi fun _ : Subtype p ↦ stepLaw d n) =
      ∫ ξ, G (extS (e.symm (fun _ ↦ stepDefault d n, b))) ξ ∂stepLaw d n := by
    have heq : (fun a ↦ F₁ (e.symm (a, b))) =
        (fun ξ ↦ G (extS (e.symm (fun _ ↦ stepDefault d n, b))) ξ) ∘
          (@MeasurableEquiv.funUnique (Subtype p) (StepSpace d n) huniq _) := by
      ext a
      dsimp only [F₁, Function.comp_def]
      have ha : (e.symm (a, b)) ⟨k, hk_mem⟩ = a ⟨⟨k, hk_mem⟩, rfl⟩ := by simp [e, p]
      rw [ha]
      exact hpast_symm a (fun _ ↦ stepDefault d n) b _
    rw [heq]
    exact hmp₁.integral_comp' _
  have hR : ∫ a, F₂ (e.symm (a, b)) ∂(Measure.pi fun _ : Subtype p ↦ stepLaw d n) =
      ∫ ξ, G (extS (e.symm (fun _ ↦ stepDefault d n, b))) ξ ∂stepLaw d n := by
    have hconst : ∀ a, F₂ (e.symm (a, b)) =
        ∫ ξ, G (extS (e.symm (fun _ ↦ stepDefault d n, b))) ξ ∂stepLaw d n := fun a ↦
      integral_congr_ae (ae_of_all _ fun ξ ↦ hpast_symm a (fun _ ↦ stepDefault d n) b ξ)
    simp_rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]
  convert hL.trans hR.symm

end ChainSpace

end ProbabilityTheory
