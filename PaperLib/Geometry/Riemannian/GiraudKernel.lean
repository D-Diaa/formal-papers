/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BallAnnulusBounds
public import PaperLib.Geometry.Riemannian.ExponentialKernelAlgebra
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

/-!
# Giraud Singular-Exponential Kernel Predicates and Ball Integrals

Formalization (under standard Lean axioms) of metric-space singular-exponential kernel bound
predicates, cutoff exponential decay weights, metric ball-splitting and convolution-support
estimates, and singular Riesz potential ball and annulus integral bounds on metric measure spaces
with polynomial ball growth, compact closed Riemannian manifolds, and Euclidean spaces.

## Main definitions

- `PaperLib.GiraudKernel.IsExpSingularBound`,
  `PaperLib.GiraudKernel.IsScaledExpSingularBound`: unit-scale and scaled singular-exponential
  kernel bound predicates.
- `PaperLib.GiraudKernel.psiWeight`, `PaperLib.GiraudKernel.HasPsiDecayBound`:
  continuous cutoff exponential weight and three-regime cutoff decay predicate.

## Main results

- **Singular-exponential predicates**: `PaperLib.GiraudKernel.isExpSingularBound_iff`,
  `PaperLib.GiraudKernel.isScaledExpSingularBound_iff`,
  `PaperLib.GiraudKernel.isScaledExpSingularBound_one_iff`,
  `PaperLib.GiraudKernel.IsScaledExpSingularBound.abs_le_rpow_of_mul_dist_le`.
- **Cutoff exponential weight**: `PaperLib.GiraudKernel.psiWeight_apply`,
  `PaperLib.GiraudKernel.psiWeight_pos`, `PaperLib.GiraudKernel.psiWeight_le_one`,
  `PaperLib.GiraudKernel.psiWeight_antitone`, `PaperLib.GiraudKernel.continuous_psiWeight`,
  `PaperLib.GiraudKernel.psiWeight_of_le_one`, `PaperLib.GiraudKernel.psiWeight_of_between`,
  `PaperLib.GiraudKernel.psiWeight_of_ge`, `PaperLib.GiraudKernel.hasPsiDecayBound_iff`,
  `PaperLib.GiraudKernel.HasPsiDecayBound.abs_le_exp_mul_psiWeight`.
- **Ball splitting and support**: `PaperLib.GiraudKernel.dist_ge_half_of_mem_ball_half`,
  `PaperLib.GiraudKernel.dist_le_five_halves_of_mem_ball_three_halves`,
  `PaperLib.GiraudKernel.dist_comparable_of_notMem_ball_three_halves`,
  `PaperLib.GiraudKernel.dist_comparable_of_mem_ball_half_dist`,
  `PaperLib.GiraudKernel.kernelComp_eq_zero_of_dist_ge`.
- **Riesz potential ball and annulus integrals**:
  `PaperLib.GiraudKernel.measure_closedBall_zero_eq_zero_of_ball_le`,
  `PaperLib.GiraudKernel.measure_singleton_eq_zero_of_ball_le`,
  `PaperLib.GiraudKernel.setLIntegral_dist_rpow_ball_le`,
  `PaperLib.GiraudKernel.integrableOn_dist_rpow_ball`,
  `PaperLib.GiraudKernel.setIntegral_dist_rpow_ball_le`,
  `PaperLib.GiraudKernel.integrableOn_dist_rpow_annulus`,
  `PaperLib.GiraudKernel.setIntegral_dist_rpow_annulus_le_of_neg`,
  `PaperLib.GiraudKernel.setIntegral_dist_rpow_annulus_le_of_zero`,
  `PaperLib.GiraudKernel.setIntegral_dist_rpow_annulus_le_of_pos`,
  `PaperLib.GiraudKernel.setIntegral_dist_rpow_annulus_le`,
  `PaperLib.GiraudKernel.riemannianVolume_singleton_eq_zero`,
  `PaperLib.GiraudKernel.exists_setIntegral_dist_rpow_ball_le_riemannianVolume`,
  `PaperLib.GiraudKernel.exists_setIntegral_dist_rpow_annulus_le_riemannianVolume`,
  `PaperLib.GiraudKernel.integrableOn_dist_rpow_ball_euclideanSpace`,
  `PaperLib.GiraudKernel.setIntegral_dist_rpow_ball_le_euclideanSpace`,
  `PaperLib.GiraudKernel.setIntegral_dist_rpow_annulus_le_euclideanSpace`.
- **Positive kernel witnesses**: `PaperLib.GiraudKernel.isExpSingularBound_zero`,
  `PaperLib.GiraudKernel.isScaledExpSingularBound_zero`,
  `PaperLib.GiraudKernel.hasPsiDecayBound_zero`,
  `PaperLib.GiraudKernel.isExpSingularBound_exp_neg_dist`,
  `PaperLib.GiraudKernel.isScaledExpSingularBound_exp_neg_mul_dist`,
  `PaperLib.GiraudKernel.hasPsiDecayBound_exp_neg_mul_dist`.

## References

- T. Aubin, *Problèmes isopérimétriques et espaces de Sobolev*,
  J. Differential Geom. 11 (1976), 573–598, DOI `10.4310/jdg/1214433725`.
- T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*,
  Springer-Verlag, Berlin, 1998, DOI `10.1007/978-3-662-13006-3`.
- J. Cheeger, M. Gromov, and M. Taylor, *Finite propagation speed, kernel estimates for
  functions of the Laplace operator, and the geometry of complete Riemannian manifolds*,
  J. Differential Geom. 17 (1982), 15–53, DOI `10.4310/jdg/1214436699`.
- E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*,
  Courant Lecture Notes in Mathematics 5, AMS, 2000, DOI `10.1090/cln/005`.
-/

public noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace PaperLib.GiraudKernel

/-! ### 1. Singular-exponential kernel bound predicates -/

section SingularExponentialBounds

variable {M : Type*} [PseudoMetricSpace M]

/-- Unit-scale singular-exponential kernel bound of dimension `n`, multiplicative constant `C`,
short-range exponent `β`, and long-range polynomial exponent `ρ`. -/
def IsExpSingularBound (n : ℕ) (C β ρ : ℝ) (X : M → M → ℝ) : Prop :=
  (∀ x y : M, 0 < dist x y → dist x y ≤ 1 → |X x y| ≤ C * (dist x y) ^ (β - (n : ℝ))) ∧
  (∀ x y : M, 1 ≤ dist x y → |X x y| ≤ C * (dist x y) ^ ρ * Real.exp (-(dist x y)))

/-- Applied characterization of `IsExpSingularBound`. -/
theorem isExpSingularBound_iff (n : ℕ) (C β ρ : ℝ) (X : M → M → ℝ) :
    IsExpSingularBound n C β ρ X ↔
      (∀ x y : M, 0 < dist x y → dist x y ≤ 1 → |X x y| ≤ C * (dist x y) ^ (β - (n : ℝ))) ∧
      (∀ x y : M, 1 ≤ dist x y → |X x y| ≤ C * (dist x y) ^ ρ * Real.exp (-(dist x y))) := by
  rfl

/-- Scaled singular-exponential kernel bound with constant `C`, inverse length scale `lam`,
short-range exponent `β`, scale power `p`, and long-range polynomial exponent `ρ`. -/
def IsScaledExpSingularBound (n : ℕ) (C lam β p ρ : ℝ) (X : M → M → ℝ) : Prop :=
  (∀ x y : M, 0 < dist x y → lam * dist x y ≤ 1 →
    |X x y| ≤ C * (dist x y) ^ (β - (n : ℝ))) ∧
  (∀ x y : M, 1 ≤ lam * dist x y →
    |X x y| ≤ C * lam ^ p * (dist x y) ^ ρ * Real.exp (-(lam * dist x y)))

/-- Applied characterization of `IsScaledExpSingularBound`. -/
theorem isScaledExpSingularBound_iff (n : ℕ) (C lam β p ρ : ℝ) (X : M → M → ℝ) :
    IsScaledExpSingularBound n C lam β p ρ X ↔
      (∀ x y : M, 0 < dist x y → lam * dist x y ≤ 1 →
        |X x y| ≤ C * (dist x y) ^ (β - (n : ℝ))) ∧
      (∀ x y : M, 1 ≤ lam * dist x y →
        |X x y| ≤ C * lam ^ p * (dist x y) ^ ρ * Real.exp (-(lam * dist x y))) := by
  rfl

/-- At unit scale `lam = 1`, `IsScaledExpSingularBound` coincides with `IsExpSingularBound`. -/
theorem isScaledExpSingularBound_one_iff (n : ℕ) (C β p ρ : ℝ) (X : M → M → ℝ) :
    IsScaledExpSingularBound n C 1 β p ρ X ↔ IsExpSingularBound n C β ρ X := by
  simp [isScaledExpSingularBound_iff, isExpSingularBound_iff, Real.one_rpow]

/-- Regime compatibility at transition scales `lam * dist x y ≤ τ`: under `0 ≤ C`, `1 ≤ lam`,
and `p - ρ ≤ n - β`, a scaled singular-exponential kernel satisfies the short-range power bound
up to the `lam`-independent constant `C * max 1 (τ ^ (ρ + n - β))`. -/
theorem IsScaledExpSingularBound.abs_le_rpow_of_mul_dist_le
    {n : ℕ} {C lam β p ρ τ : ℝ} {X : M → M → ℝ}
    (hX : IsScaledExpSingularBound n C lam β p ρ X)
    (hC : 0 ≤ C) (hlam : 1 ≤ lam) (hexp : p - ρ ≤ (n : ℝ) - β)
    {x y : M} (hxy : 0 < dist x y) (hd : lam * dist x y ≤ τ) :
    |X x y| ≤ C * max 1 (τ ^ (ρ + (n : ℝ) - β)) * (dist x y) ^ (β - (n : ℝ)) := by
  rw [isScaledExpSingularBound_iff] at hX
  set K : ℝ := max 1 (τ ^ (ρ + (n : ℝ) - β))
  have h1K : (1 : ℝ) ≤ K := le_max_left _ _
  by_cases hle : lam * dist x y ≤ 1
  · have hbound := (hX.1 x y hxy hle).trans
      (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hC h1K) (Real.rpow_nonneg dist_nonneg _))
    simpa [mul_assoc] using hbound
  · push Not at hle
    have hge : 1 ≤ lam * dist x y := hle.le
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
    have hstep1 : |X x y| ≤ C * lam ^ p * (dist x y) ^ ρ := by
      refine (hX.2 x y hge).trans ?_
      have hexp_le : Real.exp (-(lam * dist x y)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      simpa using mul_le_mul_of_nonneg_left hexp_le
        (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hlam_pos.le _)) (Real.rpow_nonneg hxy.le _))
    set E : ℝ := ρ + (n : ℝ) - β
    set D : ℝ := p - E
    have hdecomp : C * lam ^ p * (dist x y) ^ ρ =
        C * (lam ^ D * (lam * dist x y) ^ E) * (dist x y) ^ (β - (n : ℝ)) := by
      rw [Real.mul_rpow hlam_pos.le hxy.le]
      have h1 : lam ^ D * lam ^ E = lam ^ p := by
        rw [← Real.rpow_add hlam_pos]; congr 1; dsimp [D]; ring
      have h2 : (dist x y) ^ E * (dist x y) ^ (β - (n : ℝ)) = (dist x y) ^ ρ := by
        rw [← Real.rpow_add hxy]; congr 1; dsimp [E]; ring
      calc
        C * lam ^ p * (dist x y) ^ ρ = C * (lam ^ D * lam ^ E) *
            ((dist x y) ^ E * (dist x y) ^ (β - (n : ℝ))) := by rw [h1, h2]
        _ = C * (lam ^ D * (lam ^ E * (dist x y) ^ E)) * (dist x y) ^ (β - (n : ℝ)) := by ring
    have hlamD_le : lam ^ D ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hlam (by dsimp [D, E]; linarith)
    have hlrE_le : (lam * dist x y) ^ E ≤ K := by
      by_cases hE : 0 ≤ E
      · exact (Real.rpow_le_rpow (by linarith) hd hE).trans (le_max_right _ _)
      · push Not at hE
        exact (Real.rpow_le_one_of_one_le_of_nonpos hge hE.le).trans h1K
    calc
      |X x y| ≤ C * (lam ^ D * (lam * dist x y) ^ E) * (dist x y) ^ (β - (n : ℝ)) :=
        hdecomp ▸ hstep1
      _ ≤ C * (1 * K) * (dist x y) ^ (β - (n : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul hlamD_le hlrE_le (Real.rpow_nonneg (by linarith) _) zero_le_one) hC)
          (Real.rpow_nonneg hxy.le _)
      _ = C * K * (dist x y) ^ (β - (n : ℝ)) := by rw [one_mul]

end SingularExponentialBounds

/-! ### 2. Cutoff exponential weight `psiWeight` and decay predicate -/

section PsiWeight

/-- Continuous cutoff exponential weight `Ψ_{λ, R, c}(r)` with inverse length scale `lam`,
cutoff radius `R`, and exponential decay rate `c`, transitioning at `lam * r = 1` and
`r = R`. -/
def psiWeight (lam R c r : ℝ) : ℝ :=
  Real.exp (-c * max 1 (min (lam * r) (lam * R)))

/-- Applied unfolding equality for `psiWeight`. -/
theorem psiWeight_apply (lam R c r : ℝ) :
    psiWeight lam R c r = Real.exp (-c * max 1 (min (lam * r) (lam * R))) := by
  rfl

/-- Strict positivity of `psiWeight`. -/
theorem psiWeight_pos (lam R c r : ℝ) : 0 < psiWeight lam R c r :=
  Real.exp_pos _

/-- Upper bound `psiWeight lam R c r ≤ 1` whenever `0 ≤ c`. -/
theorem psiWeight_le_one {lam R c r : ℝ} (hc : 0 ≤ c) : psiWeight lam R c r ≤ 1 := by
  rw [psiWeight_apply, Real.exp_le_one_iff]
  have h1 : (1 : ℝ) ≤ max 1 (min (lam * r) (lam * R)) := le_max_left _ _
  nlinarith

/-- Antitonicity of `psiWeight lam R c` in the radial argument whenever `0 ≤ lam` and `0 ≤ c`. -/
theorem psiWeight_antitone {lam R c : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c) :
    Antitone (psiWeight lam R c) := by
  intro r₁ r₂ hr
  rw [psiWeight_apply, psiWeight_apply, Real.exp_le_exp]
  have hmax : max 1 (min (lam * r₁) (lam * R)) ≤ max 1 (min (lam * r₂) (lam * R)) :=
    max_le_max_left 1 (min_le_min_right _ (mul_le_mul_of_nonneg_left hr hlam))
  nlinarith

/-- Continuity of `psiWeight lam R c` on `ℝ`. -/
@[fun_prop]
theorem continuous_psiWeight (lam R c : ℝ) : Continuous (psiWeight lam R c) := by
  unfold psiWeight
  exact Real.continuous_exp.comp
    (continuous_const.mul
      (continuous_const.max ((continuous_const.mul continuous_id).min continuous_const)))

/-- Short-range branch of `psiWeight` when `lam * r ≤ 1`. -/
theorem psiWeight_of_le_one {lam R c r : ℝ} (h : lam * r ≤ 1) :
    psiWeight lam R c r = Real.exp (-c) := by
  rw [psiWeight_apply, max_eq_left ((min_le_left _ _).trans h), mul_one]

/-- Intermediate-range branch of `psiWeight` when `0 ≤ lam`, `1 ≤ lam * r`, and `r ≤ R`. -/
theorem psiWeight_of_between {lam R c r : ℝ}
    (hlam : 0 ≤ lam) (h1 : 1 ≤ lam * r) (h2 : r ≤ R) :
    psiWeight lam R c r = Real.exp (-c * lam * r) := by
  rw [psiWeight_apply, min_eq_left (mul_le_mul_of_nonneg_left h2 hlam), max_eq_right h1]
  congr 1; ring

/-- Cutoff branch of `psiWeight` when `0 ≤ lam`, `1 ≤ lam * R`, and `R ≤ r`. -/
theorem psiWeight_of_ge {lam R c r : ℝ}
    (hlam : 0 ≤ lam) (hlamR : 1 ≤ lam * R) (hr : R ≤ r) :
    psiWeight lam R c r = Real.exp (-c * lam * R) := by
  rw [psiWeight_apply, min_eq_right (mul_le_mul_of_nonneg_left hr hlam), max_eq_right hlamR]
  congr 1; ring

variable {M : Type*} [PseudoMetricSpace M]

/-- Three-regime cutoff exponential decay predicate with multiplicative constant `C`, inverse
length scale `lam`, cutoff radius `R`, and exponential decay rate `c`. -/
def HasPsiDecayBound (C lam R c : ℝ) (Y : M → M → ℝ) : Prop :=
  (∀ x y : M, lam * dist x y ≤ 1 → |Y x y| ≤ C) ∧
  (∀ x y : M, 1 ≤ lam * dist x y → dist x y < R →
    |Y x y| ≤ C * Real.exp (-c * lam * dist x y)) ∧
  (∀ x y : M, R ≤ dist x y →
    |Y x y| ≤ C * Real.exp (-c * lam * R))

/-- Applied characterization of `HasPsiDecayBound`. -/
theorem hasPsiDecayBound_iff (C lam R c : ℝ) (Y : M → M → ℝ) :
    HasPsiDecayBound C lam R c Y ↔
      (∀ x y : M, lam * dist x y ≤ 1 → |Y x y| ≤ C) ∧
      (∀ x y : M, 1 ≤ lam * dist x y → dist x y < R →
        |Y x y| ≤ C * Real.exp (-c * lam * dist x y)) ∧
      (∀ x y : M, R ≤ dist x y →
        |Y x y| ≤ C * Real.exp (-c * lam * R)) := by
  rfl

/-- Uniform domination of a `HasPsiDecayBound` kernel by `C * Real.exp c * psiWeight`. -/
theorem HasPsiDecayBound.abs_le_exp_mul_psiWeight
    {C lam R c : ℝ} {Y : M → M → ℝ}
    (hY : HasPsiDecayBound C lam R c Y) (hlam : 0 ≤ lam) (hc : 0 ≤ c)
    (hlamR : 1 ≤ lam * R) (x y : M) :
    |Y x y| ≤ C * Real.exp c * psiWeight lam R c (dist x y) := by
  rw [hasPsiDecayBound_iff] at hY
  have hC : 0 ≤ C := (abs_nonneg (Y x x)).trans (hY.1 x x (by simp [dist_self]))
  have hexp1 : (1 : ℝ) ≤ Real.exp c := Real.one_le_exp hc
  by_cases h1 : lam * dist x y ≤ 1
  · rw [psiWeight_of_le_one h1, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    exact hY.1 x y h1
  · push Not at h1
    by_cases h2 : dist x y < R
    · rw [psiWeight_of_between hlam h1.le h2.le]
      have hle : C * Real.exp (-c * lam * dist x y) ≤
          C * (Real.exp c * Real.exp (-c * lam * dist x y)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le hexp1) hC
      rw [mul_assoc]
      exact (hY.2.1 x y h1.le h2).trans hle
    · push Not at h2
      rw [psiWeight_of_ge hlam hlamR h2]
      have hle : C * Real.exp (-c * lam * R) ≤
          C * (Real.exp c * Real.exp (-c * lam * R)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le hexp1) hC
      rw [mul_assoc]
      exact (hY.2.2 x y h2).trans hle

end PsiWeight

/-! ### 3. Metric ball-splitting inequalities and convolution support -/

section BallSplitting

variable {M : Type*} [PseudoMetricSpace M]

/-- Points inside `B(x, d(x, y) / 2)` stay at distance at least `d(x, y) / 2` from `y`. -/
theorem dist_ge_half_of_mem_ball_half {x y z : M}
    (hz : z ∈ Metric.ball x (dist x y / 2)) :
    dist x y / 2 ≤ dist z y := by
  have h1 : dist z x < dist x y / 2 := Metric.mem_ball.mp hz
  have h2 : dist x y ≤ dist z x + dist z y := by rw [dist_comm z x]; exact dist_triangle x z y
  linarith

/-- Points inside `B(x, 3 * d(x, y) / 2)` stay within distance `5 * d(x, y) / 2` of `y`. -/
theorem dist_le_five_halves_of_mem_ball_three_halves {x y z : M}
    (hz : z ∈ Metric.ball x (3 * dist x y / 2)) :
    dist z y ≤ 5 * dist x y / 2 := by
  linarith [Metric.mem_ball.mp hz, dist_triangle z x y]

/-- Outside `B(x, 3 * d(x, y) / 2)`, distances to `x` and `y` are two-sided comparable. -/
theorem dist_comparable_of_notMem_ball_three_halves {x y z : M}
    (hz : z ∉ Metric.ball x (3 * dist x y / 2)) :
    dist x z / 3 ≤ dist z y ∧ dist z y ≤ 5 * dist x z / 3 := by
  have h1 : 3 * dist x y / 2 ≤ dist x z := by
    rw [dist_comm x z]; exact not_lt.mp (by simpa [Metric.mem_ball] using hz)
  have h2 : dist x z ≤ dist x y + dist z y := by rw [dist_comm z y]; exact dist_triangle x y z
  have h3 : dist z y ≤ dist x z + dist x y := by rw [dist_comm x z]; exact dist_triangle z x y
  exact ⟨by linarith, by linarith⟩

/-- Inside a ball `B(x, δ)` with `2 * δ ≤ d(x, y)`, the distance `d(z, y)` is comparable to
`d(x, y)` and bounded below by `d(x, y) - δ`. -/
theorem dist_comparable_of_mem_ball_half_dist {x y z : M} {δ : ℝ}
    (hδ : 2 * δ ≤ dist x y) (hz : z ∈ Metric.ball x δ) :
    dist x y / 2 ≤ dist z y ∧ dist z y ≤ 3 * dist x y / 2 ∧ dist x y - δ ≤ dist z y := by
  have h1 : dist z x < δ := Metric.mem_ball.mp hz
  have h2 : dist x y ≤ dist z x + dist z y := by rw [dist_comm z x]; exact dist_triangle x z y
  have h3 : dist z y ≤ dist z x + dist x y := dist_triangle z x y
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Support propagation under binary Bochner kernel composition: if `X` vanishes at distance
`≥ τ` and `Y` vanishes at distance `≥ σ`, then `kernelComp μ X Y` vanishes at distance
`≥ τ + σ`. -/
theorem kernelComp_eq_zero_of_dist_ge {A : Type*} [MeasurableSpace M]
    [NormedRing A] [NormedSpace ℝ A] {μ : Measure M} {X Y : M → M → A} {τ σ : ℝ}
    (hX : ∀ x z : M, τ ≤ dist x z → X x z = 0)
    (hY : ∀ z y : M, σ ≤ dist z y → Y z y = 0)
    {x y : M} (hxy : τ + σ ≤ dist x y) :
    MeasureTheory.kernelComp μ X Y x y = 0 := by
  rw [MeasureTheory.kernelComp_apply]
  have hzero : (fun z : M ↦ X x z * Y z y) = 0 := by
    funext z; simp only [Pi.zero_apply]
    have htri : τ + σ ≤ dist x z + dist z y := hxy.trans (dist_triangle x z y)
    by_cases hxz : τ ≤ dist x z
    · rw [hX x z hxz, zero_mul]
    · push Not at hxz; rw [hY z y (by linarith), mul_zero]
  simp [hzero]

end BallSplitting

/-! ### 4. Singular Riesz potential ball and annulus integrals -/

section MetricMeasureRiesz

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]

private theorem measure_ball_le_ofReal {μ : Measure M} {x : M} {n : ℕ} {C_vol : ℝ}
    (hfin : ∀ r > 0, μ (Metric.ball x r) < ⊤)
    (hvol : ∀ r > 0, (μ (Metric.ball x r)).toReal ≤ C_vol * r ^ n)
    {r : ℝ} (hr : 0 < r) :
    μ (Metric.ball x r) ≤ ENNReal.ofReal (C_vol * r ^ n) := by
  rw [← ENNReal.ofReal_toReal (hfin r hr).ne]
  exact ENNReal.ofReal_le_ofReal (hvol r hr)

/-- Under polynomial ball growth of dimension `n ≥ 1`, the zero-radius closed ball at `x` has
measure zero. -/
theorem measure_closedBall_zero_eq_zero_of_ball_le {μ : Measure M} {x : M} {n : ℕ}
    (hn : 1 ≤ n) {C_vol : ℝ} (hfin : ∀ r > 0, μ (Metric.ball x r) < ⊤)
    (hvol : ∀ r > 0, (μ (Metric.ball x r)).toReal ≤ C_vol * r ^ n) :
    μ (Metric.closedBall x 0) = 0 := by
  have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (C_vol * ((1 / ((k : ℝ) + 1)) ^ n)))
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 1)) ^ n) atTop (𝓝 ((0 : ℝ) ^ n)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.pow n
    rw [zero_pow (by omega)] at h2
    simpa [Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h2.const_mul C_vol)
  refine le_antisymm (ge_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)) zero_le
  exact (measure_mono (Metric.closedBall_subset_ball (by positivity))).trans
    (measure_ball_le_ofReal hfin hvol (by positivity))

/-- Under polynomial ball growth of dimension `n ≥ 1`, every singleton has measure zero. -/
theorem measure_singleton_eq_zero_of_ball_le {μ : Measure M} {x : M} {n : ℕ}
    (hn : 1 ≤ n) {C_vol : ℝ} (hfin : ∀ r > 0, μ (Metric.ball x r) < ⊤)
    (hvol : ∀ r > 0, (μ (Metric.ball x r)).toReal ≤ C_vol * r ^ n) :
    μ {x} = 0 :=
  measure_mono_null (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self le_rfl))
    (measure_closedBall_zero_eq_zero_of_ball_le hn hfin hvol)

variable [OpensMeasurableSpace M]

private theorem measurable_dist_rpow (x : M) (s : ℝ) :
    Measurable (fun z : M ↦ (dist x z) ^ s) :=
  (continuous_const.dist continuous_id).measurable.pow_const s

private theorem dist_rpow_le_dyadic_shell {n : ℕ} {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    {d : ℝ} (hd1 : r / 2 ≤ d) (hd2 : d ≤ r) :
    d ^ (β - (n : ℝ)) ≤ (2 : ℝ) ^ n * r ^ (β - (n : ℝ)) := by
  by_cases h : β - (n : ℝ) ≤ 0
  · have hdiv : (r / 2) ^ (β - (n : ℝ)) = (2 : ℝ) ^ ((n : ℝ) - β) * r ^ (β - (n : ℝ)) := by
      rw [Real.div_rpow hr.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two, mul_comm]
      congr 2; ring
    have hpow : (2 : ℝ) ^ ((n : ℝ) - β) ≤ (2 : ℝ) ^ n := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact (Real.rpow_le_rpow_of_nonpos (by positivity) hd1 h).trans
      (hdiv ▸ mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hr.le _))
  · push Not at h
    exact (Real.rpow_le_rpow (by linarith) hd2 h.le).trans (by
      simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
        (Real.rpow_nonneg hr.le _))

private theorem two_rpow_lt_one_of_neg {s : ℝ} (hs : s < 0) : (2 : ℝ) ^ s < 1 := by
  rw [← Real.rpow_zero (2 : ℝ)]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hs

/-- Dyadic shell Lebesgue-integral bound for the singular Riesz potential `(dist x z) ^ (β - n)`
on `Metric.ball x R`. -/
theorem setLIntegral_dist_rpow_ball_le {μ : Measure M} {x : M} {n : ℕ} {C_vol β R : ℝ}
    (hCv : 0 < C_vol) (hβ : 0 < β) (hR : 0 < R)
    (hfin : ∀ r > 0, μ (Metric.ball x r) < ⊤)
    (hvol : ∀ r > 0, (μ (Metric.ball x r)).toReal ≤ C_vol * r ^ n) :
    ∫⁻ z in Metric.ball x R, ENNReal.ofReal ((dist x z) ^ (β - (n : ℝ))) ∂μ ≤
      ENNReal.ofReal (C_vol * ((2 : ℝ) ^ n / (1 - (2 : ℝ) ^ (-β))) * R ^ β) := by
  let A : ℕ → Set M := fun j ↦
    Metric.ball x (R / (2 : ℝ) ^ j) \ Metric.ball x (R / (2 : ℝ) ^ (j + 1))
  have hcov : Metric.ball x R ⊆ Metric.closedBall x 0 ∪ ⋃ j : ℕ, A j := by
    intro z hz
    rw [Metric.mem_ball, dist_comm] at hz
    by_cases h0 : dist x z = 0
    · left; rw [Metric.mem_closedBall, dist_comm, h0]
    · right
      have hd_pos : 0 < dist x z := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
      have hex : ∃ j : ℕ, R / (2 : ℝ) ^ (j + 1) ≤ dist x z := by
        have ht : Tendsto (fun j : ℕ ↦ R / (2 : ℝ) ^ (j + 1)) atTop (𝓝 0) := by
          have hpow : Tendsto (fun j : ℕ ↦ ((2 : ℝ) ^ (j + 1))⁻¹) atTop (𝓝 0) := by
            simpa [Function.comp_def, inv_pow] using
              (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
                (by norm_num : (1 : ℝ) / 2 < 1)).comp (tendsto_add_atTop_nat 1)
          simpa [div_eq_mul_inv] using hpow.const_mul R
        exact ((ht.eventually (gt_mem_nhds hd_pos)).exists).imp fun j hj ↦ hj.le
      classical
      let j := Nat.find hex
      have hj_lt : dist x z < R / (2 : ℝ) ^ j := by
        by_cases hj0 : j = 0
        · rw [hj0]; simpa using hz
        · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
          have hm : dist x z < R / (2 : ℝ) ^ (j - 1 + 1) :=
            lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hj_pos zero_lt_one))
          rwa [Nat.sub_add_cancel hj_pos] at hm
      refine mem_iUnion.mpr ⟨j, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_comm]; exact hj_lt
      · rw [Metric.mem_ball, dist_comm]; exact not_lt.mpr (Nat.find_spec hex)
  have hzero_int :
      ∫⁻ z in Metric.closedBall x 0, ENNReal.ofReal ((dist x z) ^ (β - (n : ℝ))) ∂μ = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine setLIntegral_eq_zero measurableSet_closedBall fun z hz ↦ ?_
      have hd0 : dist x z = 0 := le_antisymm (by simpa [Metric.mem_closedBall, dist_comm] using hz)
        dist_nonneg
      simp [hd0, Real.zero_rpow hβ.ne']
    · rw [Measure.restrict_eq_zero.mpr (measure_closedBall_zero_eq_zero_of_ball_le hn hfin hvol),
        lintegral_zero_measure]
  have hstep :
      ∫⁻ z in Metric.ball x R, ENNReal.ofReal ((dist x z) ^ (β - (n : ℝ))) ∂μ ≤
        ∑' j : ℕ, ∫⁻ z in A j, ENNReal.ofReal ((dist x z) ^ (β - (n : ℝ))) ∂μ := by
    calc
      ∫⁻ z in Metric.ball x R, ENNReal.ofReal ((dist x z) ^ (β - (n : ℝ))) ∂μ
          ≤ ∫⁻ z in Metric.closedBall x 0 ∪ ⋃ j : ℕ, A j,
              ENNReal.ofReal ((dist x z) ^ (β - (n : ℝ))) ∂μ := lintegral_mono_set hcov
      _ ≤ (∫⁻ z in Metric.closedBall x 0, ENNReal.ofReal ((dist x z) ^ (β - (n : ℝ))) ∂μ) +
          (∫⁻ z in ⋃ j : ℕ, A j, ENNReal.ofReal ((dist x z) ^ (β - (n : ℝ))) ∂μ) :=
        lintegral_union_le _ _ _
      _ = ∫⁻ z in ⋃ j : ℕ, A j, ENNReal.ofReal ((dist x z) ^ (β - (n : ℝ))) ∂μ := by
        rw [hzero_int, zero_add]
      _ ≤ ∑' j : ℕ, ∫⁻ z in A j, ENNReal.ofReal ((dist x z) ^ (β - (n : ℝ))) ∂μ :=
        lintegral_iUnion_le _ _
  have hterm : ∀ j : ℕ,
      ∫⁻ z in A j, ENNReal.ofReal ((dist x z) ^ (β - (n : ℝ))) ∂μ ≤
        ENNReal.ofReal (C_vol * (2 : ℝ) ^ n * R ^ β * ((2 : ℝ) ^ (-β)) ^ j) := by
    intro j
    have hrj : 0 < R / (2 : ℝ) ^ j := by positivity
    have hpt : ∀ z ∈ A j,
        ENNReal.ofReal ((dist x z) ^ (β - (n : ℝ))) ≤
          ENNReal.ofReal ((2 : ℝ) ^ n * (R / (2 : ℝ) ^ j) ^ (β - (n : ℝ))) := by
      intro z hz
      refine ENNReal.ofReal_le_ofReal (dist_rpow_le_dyadic_shell hβ hrj ?_ ?_)
      · have := not_lt.mp (by simpa [Metric.mem_ball, dist_comm] using hz.2)
        have heq : R / (2 : ℝ) ^ (j + 1) = R / (2 : ℝ) ^ j / 2 := by rw [pow_succ, div_div]
        linarith
      · exact (by simpa [Metric.mem_ball, dist_comm] using hz.1 : dist x z < R / (2 : ℝ) ^ j).le
    calc
      ∫⁻ z in A j, ENNReal.ofReal ((dist x z) ^ (β - (n : ℝ))) ∂μ
          ≤ ENNReal.ofReal ((2 : ℝ) ^ n * (R / (2 : ℝ) ^ j) ^ (β - (n : ℝ))) * μ (A j) := by
        rw [← setLIntegral_const]; exact setLIntegral_mono' (measurableSet_ball.diff
          measurableSet_ball) hpt
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n * (R / (2 : ℝ) ^ j) ^ (β - (n : ℝ))) *
            ENNReal.ofReal (C_vol * (R / (2 : ℝ) ^ j) ^ n) :=
        mul_le_mul_of_nonneg_left
          ((measure_mono sdiff_subset).trans (measure_ball_le_ofReal hfin hvol hrj)) zero_le
      _ = ENNReal.ofReal (C_vol * (2 : ℝ) ^ n * R ^ β * ((2 : ℝ) ^ (-β)) ^ j) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
        have hcomb : (R / (2 : ℝ) ^ j) ^ (β - (n : ℝ)) * (R / (2 : ℝ) ^ j) ^ n =
            (R / (2 : ℝ) ^ j) ^ β := by
          rw [← Real.rpow_natCast (R / (2 : ℝ) ^ j) n, ← Real.rpow_add hrj, sub_add_cancel]
        have hsplit : (R / (2 : ℝ) ^ j) ^ β = R ^ β * ((2 : ℝ) ^ (-β)) ^ j := by
          rw [Real.div_rpow hR.le (by positivity), div_eq_mul_inv,
            ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_neg zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-β)) j,
            ← Real.rpow_mul zero_le_two]
          congr 2; ring
        calc
          (2 : ℝ) ^ n * (R / (2 : ℝ) ^ j) ^ (β - (n : ℝ)) * (C_vol * (R / (2 : ℝ) ^ j) ^ n)
              = C_vol * (2 : ℝ) ^ n *
                ((R / (2 : ℝ) ^ j) ^ (β - (n : ℝ)) * (R / (2 : ℝ) ^ j) ^ n) := by ring
          _ = C_vol * (2 : ℝ) ^ n * R ^ β * ((2 : ℝ) ^ (-β)) ^ j := by rw [hcomb, hsplit]; ring
  have hlt1 : (2 : ℝ) ^ (-β) < 1 := two_rpow_lt_one_of_neg (by linarith)
  have hgeom : Summable (fun j : ℕ ↦ C_vol * (2 : ℝ) ^ n * R ^ β * ((2 : ℝ) ^ (-β)) ^ j) :=
    (summable_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _) hlt1).mul_left _
  have htsum :
      ∑' j : ℕ, ENNReal.ofReal (C_vol * (2 : ℝ) ^ n * R ^ β * ((2 : ℝ) ^ (-β)) ^ j) =
        ENNReal.ofReal (C_vol * ((2 : ℝ) ^ n / (1 - (2 : ℝ) ^ (-β))) * R ^ β) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hgeom, tsum_mul_left,
      tsum_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _) hlt1]
    congr 1; ring
  exact hstep.trans ((tsum_le_tsum hterm).trans htsum.le)

/-- Integrability of the singular Riesz potential `(dist x z) ^ (β - n)` on `Metric.ball x R`
under polynomial ball growth (`β > 0`). -/
theorem integrableOn_dist_rpow_ball {μ : Measure M} {x : M} {n : ℕ} {C_vol β R : ℝ}
    (hCv : 0 < C_vol) (hβ : 0 < β) (hR : 0 < R)
    (hfin : ∀ r > 0, μ (Metric.ball x r) < ⊤)
    (hvol : ∀ r > 0, (μ (Metric.ball x r)).toReal ≤ C_vol * r ^ n) :
    IntegrableOn (fun z : M ↦ (dist x z) ^ (β - (n : ℝ))) (Metric.ball x R) μ := by
  refine ⟨(measurable_dist_rpow x (β - (n : ℝ))).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm :
      (∫⁻ z in Metric.ball x R, ‖(dist x z) ^ (β - (n : ℝ))‖ₑ ∂μ) =
        ∫⁻ z in Metric.ball x R, ENNReal.ofReal ((dist x z) ^ (β - (n : ℝ))) ∂μ :=
    setLIntegral_congr_fun measurableSet_ball fun z _ ↦
      Real.eNorm_eq_ofReal (Real.rpow_nonneg dist_nonneg _)
  rw [hnorm]
  exact lt_of_le_of_lt (setLIntegral_dist_rpow_ball_le hCv hβ hR hfin hvol) ENNReal.ofReal_lt_top

/-- Bochner set-integral bound for the singular Riesz potential `(dist x z) ^ (β - n)` on
`Metric.ball x R` under polynomial ball growth (`β > 0`). -/
theorem setIntegral_dist_rpow_ball_le {μ : Measure M} {x : M} {n : ℕ} {C_vol β R : ℝ}
    (hCv : 0 < C_vol) (hβ : 0 < β) (hR : 0 < R)
    (hfin : ∀ r > 0, μ (Metric.ball x r) < ⊤)
    (hvol : ∀ r > 0, (μ (Metric.ball x r)).toReal ≤ C_vol * r ^ n) :
    ∫ z in Metric.ball x R, (dist x z) ^ (β - (n : ℝ)) ∂μ ≤
      C_vol * ((2 : ℝ) ^ n / (1 - (2 : ℝ) ^ (-β))) * R ^ β := by
  have hlt1 : (2 : ℝ) ^ (-β) < 1 := two_rpow_lt_one_of_neg (by linarith)
  have hnonneg : 0 ≤ C_vol * ((2 : ℝ) ^ n / (1 - (2 : ℝ) ^ (-β))) * R ^ β := by
    have : 0 < 1 - (2 : ℝ) ^ (-β) := by linarith
    positivity
  have heq := ofReal_integral_eq_lintegral_ofReal (integrableOn_dist_rpow_ball hCv hβ hR hfin hvol)
    (ae_of_all _ fun z ↦ Real.rpow_nonneg dist_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp
    (heq ▸ setLIntegral_dist_rpow_ball_le hCv hβ hR hfin hvol)

/-- Integrability of `(dist x z) ^ (γ - n)` on any annulus `Metric.ball x R \ Metric.ball x r`
(`0 < r`) for arbitrary real `γ`. -/
theorem integrableOn_dist_rpow_annulus {μ : Measure M} {x : M} {n : ℕ} {γ r R : ℝ}
    (hr : 0 < r) (hfin : μ (Metric.ball x R) < ⊤) :
    IntegrableOn (fun z : M ↦ (dist x z) ^ (γ - (n : ℝ)))
      (Metric.ball x R \ Metric.ball x r) μ := by
  refine IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono sdiff_subset) hfin)
    (measurable_dist_rpow x (γ - (n : ℝ))).aestronglyMeasurable
    (max (r ^ (γ - (n : ℝ))) (R ^ (γ - (n : ℝ))))
    (ae_restrict_of_forall_mem (measurableSet_ball.diff measurableSet_ball) fun z hz ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
  have hz1 : r ≤ dist x z := not_lt.mp (by simpa [Metric.mem_ball, dist_comm] using hz.2)
  have hz2 : dist x z ≤ R := (by simpa [Metric.mem_ball, dist_comm] using hz.1 : dist x z < R).le
  by_cases hγ : 0 ≤ γ - (n : ℝ)
  · exact (Real.rpow_le_rpow dist_nonneg hz2 hγ).trans (le_max_right _ _)
  · push Not at hγ
    exact (Real.rpow_le_rpow_of_nonpos hr hz1 hγ.le).trans (le_max_left _ _)

private theorem setLIntegral_upward_dyadic_shell {μ : Measure M} {x : M} {n : ℕ}
    {C_vol γ r : ℝ} (hγ : γ ≤ 0) (hr : 0 < r)
    (hfin : ∀ s > 0, μ (Metric.ball x s) < ⊤)
    (hvol : ∀ s > 0, (μ (Metric.ball x s)).toReal ≤ C_vol * s ^ n) (j : ℕ) :
    ∫⁻ z in Metric.ball x ((2 : ℝ) ^ (j + 1) * r) \ Metric.ball x ((2 : ℝ) ^ j * r),
        ENNReal.ofReal ((dist x z) ^ (γ - (n : ℝ))) ∂μ ≤
      ENNReal.ofReal (C_vol * (2 : ℝ) ^ n * r ^ γ * ((2 : ℝ) ^ γ) ^ j) := by
  have hrj : 0 < (2 : ℝ) ^ j * r := by positivity
  have hpt : ∀ z ∈ Metric.ball x ((2 : ℝ) ^ (j + 1) * r) \ Metric.ball x ((2 : ℝ) ^ j * r),
      ENNReal.ofReal ((dist x z) ^ (γ - (n : ℝ))) ≤
        ENNReal.ofReal (((2 : ℝ) ^ j * r) ^ (γ - (n : ℝ))) := fun z hz ↦
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hrj
      (not_lt.mp (by simpa [Metric.mem_ball, dist_comm] using hz.2))
      (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  calc
    ∫⁻ z in Metric.ball x ((2 : ℝ) ^ (j + 1) * r) \ Metric.ball x ((2 : ℝ) ^ j * r),
        ENNReal.ofReal ((dist x z) ^ (γ - (n : ℝ))) ∂μ
        ≤ ENNReal.ofReal (((2 : ℝ) ^ j * r) ^ (γ - (n : ℝ))) *
          μ (Metric.ball x ((2 : ℝ) ^ (j + 1) * r) \ Metric.ball x ((2 : ℝ) ^ j * r)) := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ j * r) ^ (γ - (n : ℝ))) *
          ENNReal.ofReal (C_vol * ((2 : ℝ) ^ (j + 1) * r) ^ n) :=
      mul_le_mul_of_nonneg_left
        ((measure_mono sdiff_subset).trans (measure_ball_le_ofReal hfin hvol (by positivity)))
        zero_le
    _ = ENNReal.ofReal (C_vol * (2 : ℝ) ^ n * r ^ γ * ((2 : ℝ) ^ γ) ^ j) := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
      have hpow_succ : ((2 : ℝ) ^ (j + 1) * r) ^ n = (2 : ℝ) ^ n * ((2 : ℝ) ^ j * r) ^ n := by
        rw [pow_succ, mul_assoc, mul_comm (2 : ℝ) r, ← mul_assoc, mul_pow, mul_comm ((2 : ℝ) ^ n)]
      have hcomb : ((2 : ℝ) ^ j * r) ^ (γ - (n : ℝ)) * ((2 : ℝ) ^ j * r) ^ n =
          ((2 : ℝ) ^ j * r) ^ γ := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ j * r) n, ← Real.rpow_add hrj, sub_add_cancel]
      have hsplit : ((2 : ℝ) ^ j * r) ^ γ = r ^ γ * ((2 : ℝ) ^ γ) ^ j := by
        rw [Real.mul_rpow (by positivity) hr.le, mul_comm, ← Real.rpow_natCast (2 : ℝ) j,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ γ) j,
          ← Real.rpow_mul zero_le_two]
        congr 2; ring
      calc
        ((2 : ℝ) ^ j * r) ^ (γ - (n : ℝ)) * (C_vol * ((2 : ℝ) ^ (j + 1) * r) ^ n)
            = C_vol * (2 : ℝ) ^ n *
              (((2 : ℝ) ^ j * r) ^ (γ - (n : ℝ)) * ((2 : ℝ) ^ j * r) ^ n) := by
          rw [hpow_succ]; ring
        _ = C_vol * (2 : ℝ) ^ n * r ^ γ * ((2 : ℝ) ^ γ) ^ j := by rw [hcomb, hsplit]; ring

/-- Annulus singular integral bound in the supercritical regime `γ < 0`. -/
theorem setIntegral_dist_rpow_annulus_le_of_neg {μ : Measure M} {x : M} {n : ℕ}
    {C_vol γ r R : ℝ} (hCv : 0 < C_vol) (hγ : γ < 0) (hr : 0 < r) (hR : 0 < R)
    (hfin : ∀ s > 0, μ (Metric.ball x s) < ⊤)
    (hvol : ∀ s > 0, (μ (Metric.ball x s)).toReal ≤ C_vol * s ^ n) :
    ∫ z in Metric.ball x R \ Metric.ball x r, (dist x z) ^ (γ - (n : ℝ)) ∂μ ≤
      C_vol * ((2 : ℝ) ^ n / (1 - (2 : ℝ) ^ γ)) * r ^ γ := by
  let B : ℕ → Set M := fun j ↦
    Metric.ball x ((2 : ℝ) ^ (j + 1) * r) \ Metric.ball x ((2 : ℝ) ^ j * r)
  have hcov : Metric.ball x R \ Metric.ball x r ⊆ ⋃ j : ℕ, B j := by
    intro z hz
    have hge : r ≤ dist x z := not_lt.mp (by simpa [Metric.mem_ball, dist_comm] using hz.2)
    have hex : ∃ k : ℕ, dist x z < (2 : ℝ) ^ k * r := by
      have ht : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * r) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hr
      exact (ht.eventually (eventually_gt_atTop (dist x z))).exists
    classical
    let k := Nat.find hex
    have hk_pos : 0 < k := by
      by_contra hk0
      have hspec : dist x z < (2 : ℝ) ^ k * r := Nat.find_spec hex
      rw [Nat.eq_zero_of_not_pos hk0, pow_zero, one_mul] at hspec; linarith
    refine mem_iUnion.mpr ⟨k - 1, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_comm, Nat.sub_add_cancel hk_pos]; exact Nat.find_spec hex
    · rw [Metric.mem_ball, dist_comm]
      exact not_lt.mpr (not_lt.mp (Nat.find_min hex (Nat.sub_lt hk_pos zero_lt_one)))
  have hlt1 : (2 : ℝ) ^ γ < 1 := two_rpow_lt_one_of_neg hγ
  have hgeom : Summable (fun j : ℕ ↦ C_vol * (2 : ℝ) ^ n * r ^ γ * ((2 : ℝ) ^ γ) ^ j) :=
    (summable_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _) hlt1).mul_left _
  have hlint :
      ∫⁻ z in Metric.ball x R \ Metric.ball x r,
          ENNReal.ofReal ((dist x z) ^ (γ - (n : ℝ))) ∂μ ≤
        ENNReal.ofReal (C_vol * ((2 : ℝ) ^ n / (1 - (2 : ℝ) ^ γ)) * r ^ γ) := by
    calc
      ∫⁻ z in Metric.ball x R \ Metric.ball x r, ENNReal.ofReal ((dist x z) ^ (γ - (n : ℝ))) ∂μ
          ≤ ∑' j : ℕ, ∫⁻ z in B j, ENNReal.ofReal ((dist x z) ^ (γ - (n : ℝ))) ∂μ :=
        (lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (C_vol * (2 : ℝ) ^ n * r ^ γ * ((2 : ℝ) ^ γ) ^ j) :=
        tsum_le_tsum fun j ↦ setLIntegral_upward_dyadic_shell hγ.le hr hfin hvol j
      _ = ENNReal.ofReal (C_vol * ((2 : ℝ) ^ n / (1 - (2 : ℝ) ^ γ)) * r ^ γ) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hgeom, tsum_mul_left,
          tsum_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _) hlt1]
        congr 1; ring
  have hnonneg : 0 ≤ C_vol * ((2 : ℝ) ^ n / (1 - (2 : ℝ) ^ γ)) * r ^ γ := by
    have : 0 < 1 - (2 : ℝ) ^ γ := by linarith
    positivity
  have heq := ofReal_integral_eq_lintegral_ofReal
    (integrableOn_dist_rpow_annulus (n := n) (γ := γ) hr (hfin R hR))
    (ae_of_all _ fun z ↦ Real.rpow_nonneg dist_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp (heq ▸ hlint)

/-- Annulus singular integral bound in the critical logarithmic regime `γ = 0`. -/
theorem setIntegral_dist_rpow_annulus_le_of_zero {μ : Measure M} {x : M} {n : ℕ}
    {C_vol r R : ℝ} (hCv : 0 < C_vol) (hr : 0 < r) (hrR : r ≤ R)
    (hfin : ∀ s > 0, μ (Metric.ball x s) < ⊤)
    (hvol : ∀ s > 0, (μ (Metric.ball x s)).toReal ≤ C_vol * s ^ n) :
    ∫ z in Metric.ball x R \ Metric.ball x r, (dist x z) ^ (-(n : ℝ)) ∂μ ≤
      C_vol * ((2 : ℝ) ^ n / Real.log 2) * (1 + Real.log (R / r)) := by
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
  have hlogRr_nn : 0 ≤ Real.log (R / r) := Real.log_nonneg ((one_le_div hr).mpr hrR)
  let N : ℕ := Nat.floor (Real.log (R / r) / Real.log 2) + 1
  have hRN : R < (2 : ℝ) ^ N * r := by
    have hlt : Real.log (R / r) / Real.log 2 < (N : ℝ) := by
      dsimp [N]; exact_mod_cast Nat.lt_floor_add_one (Real.log (R / r) / Real.log 2)
    have hdiv : R / r < (2 : ℝ) ^ N :=
      (Real.log_lt_log_iff (div_pos hR hr) (by positivity)).mp
        (by rw [Real.log_pow]; exact (div_lt_iff₀ hlog2_pos).mp hlt)
    exact (div_lt_iff₀ hr).mp hdiv
  let B : ℕ → Set M := fun j ↦
    Metric.ball x ((2 : ℝ) ^ (j + 1) * r) \ Metric.ball x ((2 : ℝ) ^ j * r)
  have hcov : Metric.ball x R \ Metric.ball x r ⊆ ⋃ j : Fin N, B j.1 := by
    intro z hz
    have hge : r ≤ dist x z := not_lt.mp (by simpa [Metric.mem_ball, dist_comm] using hz.2)
    have hltN : dist x z < (2 : ℝ) ^ N * r :=
      (by simpa [Metric.mem_ball, dist_comm] using hz.1 : dist x z < R).trans hRN
    have hex : ∃ k : ℕ, dist x z < (2 : ℝ) ^ k * r := ⟨N, hltN⟩
    classical
    let k := Nat.find hex
    have hk_le : k ≤ N := Nat.find_min' hex hltN
    have hk_pos : 0 < k := by
      by_contra hk0
      have hspec : dist x z < (2 : ℝ) ^ k * r := Nat.find_spec hex
      rw [Nat.eq_zero_of_not_pos hk0, pow_zero, one_mul] at hspec; linarith
    refine mem_iUnion.mpr ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_comm, Nat.sub_add_cancel hk_pos]; exact Nat.find_spec hex
    · rw [Metric.mem_ball, dist_comm]
      exact not_lt.mpr (not_lt.mp (Nat.find_min hex (Nat.sub_lt hk_pos zero_lt_one)))
  have hN_le : (N : ℝ) ≤ (1 + Real.log (R / r)) / Real.log 2 := by
    have hfl := (le_div_iff₀ hlog2_pos).mp (Nat.floor_le (div_nonneg hlogRr_nn hlog2_pos.le))
    have hN_eq : (N : ℝ) = (Nat.floor (Real.log (R / r) / Real.log 2) : ℝ) + 1 := by
      dsimp [N]; push_cast; rfl
    rw [hN_eq, le_div_iff₀ hlog2_pos]
    nlinarith
  have hlint :
      ∫⁻ z in Metric.ball x R \ Metric.ball x r, ENNReal.ofReal ((dist x z) ^ (-(n : ℝ))) ∂μ ≤
        ENNReal.ofReal (C_vol * ((2 : ℝ) ^ n / Real.log 2) * (1 + Real.log (R / r))) := by
    calc
      ∫⁻ z in Metric.ball x R \ Metric.ball x r, ENNReal.ofReal ((dist x z) ^ (-(n : ℝ))) ∂μ
          ≤ ∑' j : Fin N, ∫⁻ z in B j.1, ENNReal.ofReal ((dist x z) ^ (-(n : ℝ))) ∂μ :=
        (lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)
      _ = ∑ j : Fin N, ∫⁻ z in B j.1, ENNReal.ofReal ((dist x z) ^ (-(n : ℝ))) ∂μ :=
        tsum_fintype _
      _ ≤ ∑ _ : Fin N, ENNReal.ofReal (C_vol * (2 : ℝ) ^ n) := Finset.sum_le_sum fun j _ ↦ by
        simpa using setLIntegral_upward_dyadic_shell le_rfl hr hfin hvol j.1
      _ = ENNReal.ofReal ((N : ℝ) * (C_vol * (2 : ℝ) ^ n)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
      _ ≤ ENNReal.ofReal (C_vol * ((2 : ℝ) ^ n / Real.log 2) * (1 + Real.log (R / r))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hmul := mul_le_mul_of_nonneg_right hN_le (show 0 ≤ C_vol * (2 : ℝ) ^ n by positivity)
        have heq : (1 + Real.log (R / r)) / Real.log 2 * (C_vol * (2 : ℝ) ^ n) =
            C_vol * ((2 : ℝ) ^ n / Real.log 2) * (1 + Real.log (R / r)) := by ring
        linarith
  have hint' : IntegrableOn (fun z : M ↦ (dist x z) ^ (-(n : ℝ)))
      (Metric.ball x R \ Metric.ball x r) μ := by
    simpa using integrableOn_dist_rpow_annulus (n := n) (γ := 0) hr (hfin R hR)
  have heq := ofReal_integral_eq_lintegral_ofReal hint'
    (ae_of_all _ fun z ↦ Real.rpow_nonneg dist_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (heq ▸ hlint)

/-- Annulus singular integral bound in the subcritical regime `γ > 0`. -/
theorem setIntegral_dist_rpow_annulus_le_of_pos {μ : Measure M} {x : M} {n : ℕ}
    {C_vol γ r R : ℝ} (hCv : 0 < C_vol) (hγ : 0 < γ) (hR : 0 < R)
    (hfin : ∀ s > 0, μ (Metric.ball x s) < ⊤)
    (hvol : ∀ s > 0, (μ (Metric.ball x s)).toReal ≤ C_vol * s ^ n) :
    ∫ z in Metric.ball x R \ Metric.ball x r, (dist x z) ^ (γ - (n : ℝ)) ∂μ ≤
      C_vol * ((2 : ℝ) ^ n / (1 - (2 : ℝ) ^ (-γ))) * R ^ γ :=
  (setIntegral_mono_set (integrableOn_dist_rpow_ball hCv hγ hR hfin hvol)
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg dist_nonneg _) (Eventually.of_forall sdiff_subset)).trans
    (setIntegral_dist_rpow_ball_le hCv hγ hR hfin hvol)

/-- Uniform three-regime Giraud annulus singular integral bound on any metric measure space with
uniform polynomial ball upper bound (`0 < r ≤ R`). -/
theorem setIntegral_dist_rpow_annulus_le {μ : Measure M} {n : ℕ} {C_vol : ℝ}
    (hCv : 0 < C_vol) (γ : ℝ)
    (hfin : ∀ (x : M) (s : ℝ), 0 < s → μ (Metric.ball x s) < ⊤)
    (hvol : ∀ (x : M) (s : ℝ), 0 < s → (μ (Metric.ball x s)).toReal ≤ C_vol * s ^ n) :
    ∃ C > 0, ∀ (x : M) {r R : ℝ}, 0 < r → r ≤ R →
      (γ < 0 → ∫ z in Metric.ball x R \ Metric.ball x r, (dist x z) ^ (γ - (n : ℝ)) ∂μ ≤
        C * r ^ γ) ∧
      (γ = 0 → ∫ z in Metric.ball x R \ Metric.ball x r, (dist x z) ^ (γ - (n : ℝ)) ∂μ ≤
        C * (1 + Real.log (R / r))) ∧
      (0 < γ → ∫ z in Metric.ball x R \ Metric.ball x r, (dist x z) ^ (γ - (n : ℝ)) ∂μ ≤
        C * R ^ γ) := by
  rcases lt_trichotomy γ 0 with hneg | rfl | hpos
  · have hdenom : 0 < 1 - (2 : ℝ) ^ γ := by linarith [two_rpow_lt_one_of_neg hneg]
    refine ⟨C_vol * ((2 : ℝ) ^ n / (1 - (2 : ℝ) ^ γ)), by positivity, fun x {r R} hr hrR ↦ ?_⟩
    exact ⟨fun _ ↦ setIntegral_dist_rpow_annulus_le_of_neg hCv hneg hr (lt_of_lt_of_le hr hrR)
        (hfin x) (hvol x), fun h ↦ absurd h hneg.ne, fun h ↦ absurd h (not_lt_of_gt hneg)⟩
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨C_vol * ((2 : ℝ) ^ n / Real.log 2), by positivity, fun x {r R} hr hrR ↦ ?_⟩
    refine ⟨fun h ↦ absurd h (lt_irrefl _), fun _ ↦ ?_, fun h ↦ absurd h (lt_irrefl _)⟩
    simpa using setIntegral_dist_rpow_annulus_le_of_zero hCv hr hrR (hfin x) (hvol x)
  · have hdenom : 0 < 1 - (2 : ℝ) ^ (-γ) := by
      linarith [two_rpow_lt_one_of_neg (by linarith : -γ < 0)]
    refine ⟨C_vol * ((2 : ℝ) ^ n / (1 - (2 : ℝ) ^ (-γ))), by positivity, fun x {r R} hr hrR ↦ ?_⟩
    exact ⟨fun h ↦ absurd h (not_lt_of_gt hpos), fun h ↦ absurd h hpos.ne',
      fun _ ↦ setIntegral_dist_rpow_annulus_le_of_pos hCv hpos (lt_of_lt_of_le hr hrR)
        (hfin x) (hvol x)⟩

end MetricMeasureRiesz

/-! ### 5. Specializations to compact Riemannian manifolds and Euclidean spaces -/

section RiemannianSpecialization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem riemannianVolume_ball_lt_top (x : M) (r : ℝ) :
    TauCeti.riemannianVolume I M (Metric.ball x r) < ⊤ := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  calc
    TauCeti.riemannianVolume I M (Metric.ball x r)
        ≤ TauCeti.riemannianVolume I M Set.univ := measure_mono (Set.subset_univ _)
    _ = ENNReal.ofReal (TauCeti.riemannianTotalVolume I M) :=
      (TauCeti.ofReal_riemannianTotalVolume (I := I) (M := M)).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

variable [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- On a compact boundaryless smooth Riemannian manifold of dimension `≥ 1`, every singleton has
zero Riemannian volume. -/
theorem riemannianVolume_singleton_eq_zero (hdim : 1 ≤ Module.finrank ℝ E) (x : M) :
    TauCeti.riemannianVolume I M {x} = 0 := by
  obtain ⟨C, _, hC⟩ := TauCeti.Manifold.riemannianVolume_ball_le_mul_pow (I := I) (M := M) hdim
  exact measure_singleton_eq_zero_of_ball_le hdim
    (fun r _ ↦ riemannianVolume_ball_lt_top (I := I) x r) (hC x)

/-- Uniform singular Riesz potential ball integral bound on a compact boundaryless smooth
Riemannian manifold of dimension `≥ 1`. -/
theorem exists_setIntegral_dist_rpow_ball_le_riemannianVolume
    (hdim : 1 ≤ Module.finrank ℝ E) {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ (x : M) (R : ℝ), 0 < R →
      IntegrableOn (fun z : M ↦ (dist x z) ^ (β - (Module.finrank ℝ E : ℝ)))
        (Metric.ball x R) (TauCeti.riemannianVolume I M) ∧
      ∫ z in Metric.ball x R,
          (dist x z) ^ (β - (Module.finrank ℝ E : ℝ)) ∂(TauCeti.riemannianVolume I M) ≤
        C * R ^ β := by
  obtain ⟨C_vol, hCv, hvol⟩ :=
    TauCeti.Manifold.riemannianVolume_ball_le_mul_pow (I := I) (M := M) hdim
  have hdenom : 0 < 1 - (2 : ℝ) ^ (-β) := by
    linarith [two_rpow_lt_one_of_neg (by linarith : -β < 0)]
  refine ⟨C_vol * ((2 : ℝ) ^ (Module.finrank ℝ E) / (1 - (2 : ℝ) ^ (-β))), by positivity,
    fun x R hR ↦ ?_⟩
  exact ⟨integrableOn_dist_rpow_ball hCv hβ hR
      (fun r _ ↦ riemannianVolume_ball_lt_top (I := I) x r) (hvol x),
    setIntegral_dist_rpow_ball_le hCv hβ hR
      (fun r _ ↦ riemannianVolume_ball_lt_top (I := I) x r) (hvol x)⟩

/-- Uniform three-regime Giraud annulus singular integral bound on a compact boundaryless smooth
Riemannian manifold of dimension `≥ 1`. -/
theorem exists_setIntegral_dist_rpow_annulus_le_riemannianVolume
    (hdim : 1 ≤ Module.finrank ℝ E) (γ : ℝ) :
    ∃ C > 0, ∀ (x : M) {r R : ℝ}, 0 < r → r ≤ R →
      (γ < 0 →
        ∫ z in Metric.ball x R \ Metric.ball x r,
            (dist x z) ^ (γ - (Module.finrank ℝ E : ℝ)) ∂(TauCeti.riemannianVolume I M) ≤
          C * r ^ γ) ∧
      (γ = 0 →
        ∫ z in Metric.ball x R \ Metric.ball x r,
            (dist x z) ^ (γ - (Module.finrank ℝ E : ℝ)) ∂(TauCeti.riemannianVolume I M) ≤
          C * (1 + Real.log (R / r))) ∧
      (0 < γ →
        ∫ z in Metric.ball x R \ Metric.ball x r,
            (dist x z) ^ (γ - (Module.finrank ℝ E : ℝ)) ∂(TauCeti.riemannianVolume I M) ≤
          C * R ^ γ) := by
  obtain ⟨C_vol, hCv, hvol⟩ :=
    TauCeti.Manifold.riemannianVolume_ball_le_mul_pow (I := I) (M := M) hdim
  exact setIntegral_dist_rpow_annulus_le hCv γ
    (fun x s _ ↦ riemannianVolume_ball_lt_top (I := I) x s) hvol

end RiemannianSpecialization

section EuclideanSpecialization

private theorem euclidean_unitBall_toReal_pos (n : ℕ) :
    0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne

private theorem euclidean_ball_toReal_eq (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r) :
    (volume (Metric.ball x r)).toReal =
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal * r ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : Metric.ball x r = Set.univ := Set.eq_univ_of_forall fun y ↦ by
      rw [Metric.mem_ball, Subsingleton.elim y x, dist_self]; exact hr
    have h2 : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ by
        rw [Metric.mem_ball, Subsingleton.elim y 0, dist_self]; exact zero_lt_one
    rw [h1, h2, pow_zero, mul_one]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [Measure.addHaar_ball volume x hr.le, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm]

/-- Integrability of the singular Riesz potential `(dist x z) ^ (β - n)` on any ball in
`EuclideanSpace ℝ (Fin n)` (`β > 0`). -/
theorem integrableOn_dist_rpow_ball_euclideanSpace (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦ (dist x z) ^ (β - (n : ℝ)))
      (Metric.ball x R) volume :=
  integrableOn_dist_rpow_ball (euclidean_unitBall_toReal_pos n) hβ hR
    (fun _ _ ↦ measure_ball_lt_top) (fun _ hr ↦ (euclidean_ball_toReal_eq n x hr).le)

/-- Explicit singular Riesz potential ball integral bound on `EuclideanSpace ℝ (Fin n)`. -/
theorem setIntegral_dist_rpow_ball_le_euclideanSpace (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) :
    ∫ z in Metric.ball x R, (dist x z) ^ (β - (n : ℝ)) ∂volume ≤
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
        ((2 : ℝ) ^ n / (1 - (2 : ℝ) ^ (-β))) * R ^ β :=
  setIntegral_dist_rpow_ball_le (euclidean_unitBall_toReal_pos n) hβ hR
    (fun _ _ ↦ measure_ball_lt_top) (fun _ hr ↦ (euclidean_ball_toReal_eq n x hr).le)

/-- Three-regime Giraud annulus singular integral bound on `EuclideanSpace ℝ (Fin n)`. -/
theorem setIntegral_dist_rpow_annulus_le_euclideanSpace (n : ℕ) (γ : ℝ) :
    ∃ C > 0, ∀ (x : EuclideanSpace ℝ (Fin n)) {r R : ℝ}, 0 < r → r ≤ R →
      (γ < 0 →
        ∫ z in Metric.ball x R \ Metric.ball x r, (dist x z) ^ (γ - (n : ℝ)) ∂volume ≤
          C * r ^ γ) ∧
      (γ = 0 →
        ∫ z in Metric.ball x R \ Metric.ball x r, (dist x z) ^ (γ - (n : ℝ)) ∂volume ≤
          C * (1 + Real.log (R / r))) ∧
      (0 < γ →
        ∫ z in Metric.ball x R \ Metric.ball x r, (dist x z) ^ (γ - (n : ℝ)) ∂volume ≤
          C * R ^ γ) :=
  setIntegral_dist_rpow_annulus_le (euclidean_unitBall_toReal_pos n) γ
    (fun _ _ _ ↦ measure_ball_lt_top) (fun x _ hs ↦ (euclidean_ball_toReal_eq n x hs).le)

end EuclideanSpecialization

/-! ### 6. Positive kernel witnesses -/

section Witnesses

/-- Every zero kernel satisfies `IsExpSingularBound` for any `C ≥ 0`. -/
theorem isExpSingularBound_zero {M : Type*} [PseudoMetricSpace M] (n : ℕ)
    {C : ℝ} (hC : 0 ≤ C) (β ρ : ℝ) :
    IsExpSingularBound n C β ρ (0 : M → M → ℝ) := by
  refine ⟨fun x y _ _ ↦ ?_, fun x y _ ↦ ?_⟩
  · simpa using mul_nonneg hC (Real.rpow_nonneg dist_nonneg (β - (n : ℝ)))
  · simpa using mul_nonneg (mul_nonneg hC (Real.rpow_nonneg dist_nonneg ρ))
      (Real.exp_pos _).le

/-- Every zero kernel satisfies `IsScaledExpSingularBound` for any `C ≥ 0` and `lam ≥ 0`. -/
theorem isScaledExpSingularBound_zero {M : Type*} [PseudoMetricSpace M]
    (n : ℕ) {C lam : ℝ} (hC : 0 ≤ C) (hlam : 0 ≤ lam) (β p ρ : ℝ) :
    IsScaledExpSingularBound n C lam β p ρ (0 : M → M → ℝ) := by
  refine ⟨fun x y _ _ ↦ ?_, fun x y _ ↦ ?_⟩
  · simpa using mul_nonneg hC (Real.rpow_nonneg dist_nonneg (β - (n : ℝ)))
  · simpa using mul_nonneg
      (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hlam p)) (Real.rpow_nonneg dist_nonneg ρ))
      (Real.exp_pos _).le

/-- Every zero kernel satisfies `HasPsiDecayBound` for any `C ≥ 0`. -/
theorem hasPsiDecayBound_zero {M : Type*} [PseudoMetricSpace M]
    {C : ℝ} (hC : 0 ≤ C) (lam R c : ℝ) :
    HasPsiDecayBound C lam R c (0 : M → M → ℝ) :=
  ⟨fun _ _ _ ↦ by simpa using hC,
    fun _ _ _ _ ↦ by simpa using mul_nonneg hC (Real.exp_pos _).le,
    fun _ _ _ ↦ by simpa using mul_nonneg hC (Real.exp_pos _).le⟩

/-- For `1 ≤ C`, the radial exponential kernel `(x, y) ↦ exp (-dist x y)` is a positive witness
for `IsExpSingularBound` with `β = n` and `ρ = 0`. -/
theorem isExpSingularBound_exp_neg_dist {M : Type*} [PseudoMetricSpace M] (n : ℕ)
    {C : ℝ} (hC : 1 ≤ C) :
    IsExpSingularBound n C n 0 (fun x y : M ↦ Real.exp (-dist x y)) := by
  refine ⟨fun x y _ _ ↦ ?_, fun x y _ ↦ ?_⟩
  · rw [sub_self, Real.rpow_zero, mul_one, abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr dist_nonneg)).trans hC
  · rw [Real.rpow_zero, mul_one, abs_of_pos (Real.exp_pos _)]
    exact le_mul_of_one_le_left (Real.exp_pos _).le hC

/-- For `1 ≤ C`, `1 ≤ lam`, and `0 ≤ p`, the scaled radial exponential kernel
`(x, y) ↦ exp (-lam * dist x y)` satisfies `IsScaledExpSingularBound n C lam n p 0`. -/
theorem isScaledExpSingularBound_exp_neg_mul_dist {M : Type*} [PseudoMetricSpace M]
    (n : ℕ) {C lam p : ℝ} (hC : 1 ≤ C) (hlam : 1 ≤ lam) (hp : 0 ≤ p) :
    IsScaledExpSingularBound n C lam n p 0 (fun x y : M ↦ Real.exp (-lam * dist x y)) := by
  refine ⟨fun x y _ _ ↦ ?_, fun x y _ ↦ ?_⟩
  · rw [sub_self, Real.rpow_zero, mul_one, abs_of_pos (Real.exp_pos _)]
    have hlam_nn : 0 ≤ lam := zero_le_one.trans hlam
    exact (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam_nn) dist_nonneg)).trans hC
  · rw [Real.rpow_zero, mul_one, abs_of_pos (Real.exp_pos _), neg_mul]
    have h1 : 1 ≤ C * lam ^ p := by nlinarith [Real.one_le_rpow hlam hp]
    exact le_mul_of_one_le_left (Real.exp_pos _).le h1

/-- For `1 ≤ C`, `0 ≤ lam`, and `0 ≤ c`, the radial exponential kernel
`(x, y) ↦ exp (-c * lam * dist x y)` satisfies `HasPsiDecayBound C lam R c`. -/
theorem hasPsiDecayBound_exp_neg_mul_dist {M : Type*} [PseudoMetricSpace M]
    {C lam R c : ℝ} (hC : 1 ≤ C) (hlam : 0 ≤ lam) (hc : 0 ≤ c) :
    HasPsiDecayBound C lam R c (fun x y : M ↦ Real.exp (-c * lam * dist x y)) := by
  refine ⟨fun x y _ ↦ ?_, fun x y _ _ ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [abs_of_pos (Real.exp_pos _)]
    have h1 : 0 ≤ c * lam * dist x y := mul_nonneg (mul_nonneg hc hlam) dist_nonneg
    exact (Real.exp_le_one_iff.mpr (by linarith)).trans hC
  · rw [abs_of_pos (Real.exp_pos _)]
    exact le_mul_of_one_le_left (Real.exp_pos _).le hC
  · rw [abs_of_pos (Real.exp_pos _)]
    have hle : Real.exp (-c * lam * dist x y) ≤ Real.exp (-c * lam * R) := by
      rw [Real.exp_le_exp]
      have h1 : c * lam * R ≤ c * lam * dist x y :=
        mul_le_mul_of_nonneg_left hxy (mul_nonneg hc hlam)
      linarith
    exact hle.trans (le_mul_of_one_le_left (Real.exp_pos _).le hC)

end Witnesses

end PaperLib.GiraudKernel
