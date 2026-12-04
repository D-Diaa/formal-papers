module

public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import PaperLib.Optimization.QuasiFejer.QuasiFejer

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Superiorization, Agmon–Motzkin–Schönberg Relaxation, and Bounded Perturbation Resilience

Bounded-perturbation-resilient projected cyclic Agmon–Motzkin–Schönberg (AMS) half-space
relaxation with overshoot in real Hilbert spaces and extended-real Euclidean boxes:

1. **Single AMS half-space relaxation with overshoot**: `Optimization.amsHalfSpaceStep`,
   including active/inactive branch lemmas, zero-normal and self-evaluation identities,
   idempotence, squared-distance descent with `‖T x - x‖ ^ 2` dissipation relative to
   `r`-interior points, strict step lower bounds `r < ‖T x - x‖` for `r > 0`, and positive-part
   residual bounds `max (⟪a, x⟫_ℝ - b) 0 ≤ ‖a‖ * ‖T x - x‖`.
2. **Cyclic AMS sweep across finitely many half-spaces**: prefix iteration
   `Optimization.amsSweepPrefix`, full cyclic sweep `Optimization.amsCyclicSweep`, and sweep
   dissipation energy `Optimization.amsSweepEnergy`, establishing `r`-interior squared-distance
   contraction, triangle-inequality displacement bounds, fixed-point invariance on feasible
   points, strict energy lower bounds `r ^ 2 < amsSweepEnergy a b r x` upon constraint violation,
   and full-sweep residual bounds.
3. **Restarted exponential step-size schedule**: `Optimization.restartedExpStepSize` and the
   three-register generator state `Optimization.RestartedExpState` with `RestartedExpState.step`,
   proving exact Euclidean division-remainder correspondence `restartedExpState_iterate_eq`,
   summability, explicit geometric upper bound `η₀ * τReset / (1 - α)`, and vanishing limit.
4. **Bounded-perturbation-resilient projected cyclic sweep and box superiorization**:
   `Optimization.superiorizedProjectedSweep` on nonempty complete convex subsets `Ω` of a real
   inner product space and `Optimization.superiorizedBoxSweep` on extended-real coordinate boxes
   `BoxProjection.extendedBox l u`, establishing iterate feasibility, uniform boundedness,
   quasi-Fejér monotonicity and summable sweep energy via `quasi_fejer_additive`, vanishing
   constraint violation and consecutive-step residuals for all `r ≥ 0`, finite-time termination
   of half-space corrections (`amsCyclicSweep a b r (x k + η k • d k) = x k + η k • d k`) and
   strong Hilbert-space convergence to a feasible point in `Ω` when `0 < r`, and concrete
   `EuclideanSpace ℝ (Fin 2)` positive and negative witnesses.

## Main declarations

- `Optimization.amsHalfSpaceStep`, `Optimization.amsHalfSpaceStep_def`,
  `Optimization.amsHalfSpaceStep_of_gt`, `Optimization.amsHalfSpaceStep_of_le`,
  `Optimization.amsHalfSpaceStep_zero_left`, `Optimization.amsHalfSpaceStep_self`,
  `Optimization.amsHalfSpaceStep_idem`, `Optimization.amsHalfSpaceStep_sq_dist_le`,
  `Optimization.norm_amsHalfSpaceStep_sub_le`,
  `Optimization.norm_amsHalfSpaceStep_sub_self_gt`,
  `Optimization.posPart_inner_sub_le_norm_mul`.
- `Optimization.amsSweepPrefix`, `Optimization.amsSweepPrefix_def`,
  `Optimization.amsSweepPrefix_zero`, `Optimization.amsSweepPrefix_succ`,
  `Optimization.amsCyclicSweep`, `Optimization.amsCyclicSweep_def`,
  `Optimization.amsCyclicSweep_zero`, `Optimization.amsSweepEnergy`,
  `Optimization.amsSweepEnergy_def`, `Optimization.amsCyclicSweep_sq_dist_le`,
  `Optimization.norm_amsCyclicSweep_sub_le`, `Optimization.norm_amsCyclicSweep_sub_self_le`,
  `Optimization.amsCyclicSweep_eq_self_of_forall_le`,
  `Optimization.amsSweepEnergy_gt_sq_of_exists_gt`,
  `Optimization.posPart_inner_sub_le_sum_sweep`.
- `Optimization.restartedExpStepSize`, `Optimization.restartedExpStepSize_def`,
  `Optimization.restartedExpStepSize_zero`, `Optimization.restartedExpStepSize_nonneg`,
  `Optimization.RestartedExpState`, `Optimization.RestartedExpState.step`,
  `Optimization.restartedExpState_iterate_eq`, `Optimization.summable_restartedExpStepSize`,
  `Optimization.tsum_restartedExpStepSize_le`,
  `Optimization.tendsto_restartedExpStepSize_zero`.
- `Optimization.superiorizedProjectedSweep`, `Optimization.superiorizedProjectedSweep_def`,
  `Optimization.superiorizedProjectedSweep_zero`,
  `Optimization.superiorizedProjectedSweep_succ`, `Optimization.superiorizedBoxSweep`,
  `Optimization.superiorizedBoxSweep_def`, `Optimization.superiorizedBoxSweep_zero`,
  `Optimization.superiorizedBoxSweep_succ`,
  `Optimization.superiorizedBoxSweep_eq_superiorizedProjectedSweep`,
  `Optimization.superiorizedProjectedSweep_mem`,
  `Optimization.norm_superiorizedProjectedSweep_sub_le`,
  `Optimization.isQuasiFejerMonotone_superiorizedProjectedSweep`,
  `Optimization.tendsto_posPart_inner_sub_superiorizedProjectedSweep`,
  `Optimization.tendsto_norm_sub_superiorizedProjectedSweep`,
  `Optimization.eventually_amsCyclicSweep_eq_self`,
  `Optimization.exists_tendsto_superiorizedProjectedSweep`,
  `Optimization.eventually_feasible_and_norm_sub_lt`.
- Concrete `EuclideanSpace ℝ (Fin 2)` witnesses:
  `Optimization.exists_superiorizedBoxSweep_convergent_fin2`,
  `Optimization.exists_amsCyclicSweep_not_nonexpansive_without_interior_fin2`.
-/

@[expose] public section

open Filter Finset Set
open scoped InnerProductSpace Topology

namespace Optimization

/-! ### Single AMS Half-Space Relaxation with Overshoot -/

section SingleAMSStep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Single Agmon–Motzkin–Schönberg (AMS) half-space relaxation step with overshoot parameter `r`:
if `⟪a, x⟫_ℝ > b`, reflects/projects `x` across `{z | ⟪a, z⟫_ℝ = b}` with normal overshoot `r`;
otherwise returns `x` unchanged. -/
noncomputable def amsHalfSpaceStep (a : H) (b r : ℝ) (x : H) : H :=
  if ⟪a, x⟫_ℝ > b then x - ((⟪a, x⟫_ℝ - b + r * ‖a‖) / ‖a‖ ^ 2) • a else x

/-- Definitional unfolding of `Optimization.amsHalfSpaceStep`. -/
theorem amsHalfSpaceStep_def (a : H) (b r : ℝ) (x : H) :
    amsHalfSpaceStep a b r x =
      if ⟪a, x⟫_ℝ > b then x - ((⟪a, x⟫_ℝ - b + r * ‖a‖) / ‖a‖ ^ 2) • a else x :=
  rfl

/-- Active-branch evaluation of `Optimization.amsHalfSpaceStep` when `⟪a, x⟫_ℝ > b`. -/
theorem amsHalfSpaceStep_of_gt {a : H} {b r : ℝ} {x : H} (h : ⟪a, x⟫_ℝ > b) :
    amsHalfSpaceStep a b r x = x - ((⟪a, x⟫_ℝ - b + r * ‖a‖) / ‖a‖ ^ 2) • a :=
  ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim

/-- Inactive-branch evaluation of `Optimization.amsHalfSpaceStep` when `⟪a, x⟫_ℝ ≤ b`. -/
theorem amsHalfSpaceStep_of_le {a : H} {b r : ℝ} {x : H} (h : ⟪a, x⟫_ℝ ≤ b) :
    amsHalfSpaceStep a b r x = x :=
  ite_eq_right_iff.mpr fun hgt ↦ (not_le_of_gt hgt h).elim

/-- Degenerate zero-normal reduction of `Optimization.amsHalfSpaceStep`. -/
@[simp, grind =]
theorem amsHalfSpaceStep_zero_left (b r : ℝ) (x : H) :
    amsHalfSpaceStep (0 : H) b r x = x := by
  simp [amsHalfSpaceStep_def]

/-- Self-evaluation `amsHalfSpaceStep a b r a` along the normal vector `a`. -/
theorem amsHalfSpaceStep_self (a : H) (b r : ℝ) :
    amsHalfSpaceStep a b r a =
      if ‖a‖ ^ 2 > b then ((b - r * ‖a‖) / ‖a‖ ^ 2) • a else a := by
  rw [amsHalfSpaceStep_def, real_inner_self_eq_norm_sq]
  split_ifs with h
  · rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have ha2 : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
      calc a - ((‖a‖ ^ 2 - b + r * ‖a‖) / ‖a‖ ^ 2) • a
          = (1 : ℝ) • a - ((‖a‖ ^ 2 - b + r * ‖a‖) / ‖a‖ ^ 2) • a := by rw [one_smul]
        _ = (1 - (‖a‖ ^ 2 - b + r * ‖a‖) / ‖a‖ ^ 2) • a := (sub_smul _ _ a).symm
        _ = ((b - r * ‖a‖) / ‖a‖ ^ 2) • a := by congr 1; field_simp [ha2]; ring
  · rfl

/-- Unconditional idempotence of `Optimization.amsHalfSpaceStep`. -/
theorem amsHalfSpaceStep_idem (a : H) (b r : ℝ) (x : H) :
    amsHalfSpaceStep a b r (amsHalfSpaceStep a b r x) = amsHalfSpaceStep a b r x := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · by_cases hgt : ⟪a, x⟫_ℝ > b
    · rw [amsHalfSpaceStep_of_gt hgt]
      set x' := x - ((⟪a, x⟫_ℝ - b + r * ‖a‖) / ‖a‖ ^ 2) • a
      have ha2 : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
      have hinner : ⟪a, x'⟫_ℝ = b - r * ‖a‖ := by
        simp only [x', inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [ha2]; ring
      by_cases hgt' : ⟪a, x'⟫_ℝ > b
      · rw [amsHalfSpaceStep_of_gt hgt', hinner]; simp
      · exact amsHalfSpaceStep_of_le (not_lt.mp hgt')
    · rw [amsHalfSpaceStep_of_le (not_lt.mp hgt), amsHalfSpaceStep_of_le (not_lt.mp hgt)]

/-- Squared-distance Fejér-type descent for `Optimization.amsHalfSpaceStep` relative to any
`r`-interior point `y` satisfying `⟪a, y⟫_ℝ + r * ‖a‖ ≤ b` when `0 ≤ r`. -/
theorem amsHalfSpaceStep_sq_dist_le {a y : H} {b r : ℝ} (hr : 0 ≤ r)
    (hy : ⟪a, y⟫_ℝ + r * ‖a‖ ≤ b) (x : H) :
    ‖amsHalfSpaceStep a b r x - y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - ‖amsHalfSpaceStep a b r x - x‖ ^ 2 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · by_cases hgt : ⟪a, x⟫_ℝ > b
    · rw [amsHalfSpaceStep_of_gt hgt]
      set t : ℝ := (⟪a, x⟫_ℝ - b + r * ‖a‖) / ‖a‖ ^ 2
      have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have ha2_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos ha_pos
      have ht_nonneg : 0 ≤ t := by dsimp [t]; positivity
      have hsub_eq : (x - t • a) - y = (x - y) - t • a := by abel
      have hstep_eq : (x - t • a) - x = -(t • a) := by abel
      rw [hsub_eq, hstep_eq, norm_neg, norm_sub_sq_real (x - y) (t • a)]
      have hnorm_smul : ‖t • a‖ ^ 2 = t ^ 2 * ‖a‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg ht_nonneg, mul_pow]
      have hinner_bound : t ^ 2 * ‖a‖ ^ 2 ≤ ⟪x - y, t • a⟫_ℝ := by
        have hta2 : t * ‖a‖ ^ 2 = ⟪a, x⟫_ℝ - b + r * ‖a‖ := by
          dsimp [t]; field_simp [ha2_pos.ne']
        have hle : t * ‖a‖ ^ 2 ≤ ⟪a, x - y⟫_ℝ := by rw [inner_sub_right]; linarith
        calc t ^ 2 * ‖a‖ ^ 2 = t * (t * ‖a‖ ^ 2) := by ring
          _ ≤ t * ⟪a, x - y⟫_ℝ := mul_le_mul_of_nonneg_left hle ht_nonneg
          _ = ⟪x - y, t • a⟫_ℝ := by rw [real_inner_smul_right, real_inner_comm]
      linarith
    · rw [amsHalfSpaceStep_of_le (not_lt.mp hgt)]; simp

/-- Norm non-expansiveness of `Optimization.amsHalfSpaceStep` relative to any `r`-interior point
`y` satisfying `⟪a, y⟫_ℝ + r * ‖a‖ ≤ b` when `0 ≤ r`. -/
theorem norm_amsHalfSpaceStep_sub_le {a y : H} {b r : ℝ} (hr : 0 ≤ r)
    (hy : ⟪a, y⟫_ℝ + r * ‖a‖ ≤ b) (x : H) :
    ‖amsHalfSpaceStep a b r x - y‖ ≤ ‖x - y‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  linarith [amsHalfSpaceStep_sq_dist_le hr hy x, sq_nonneg ‖amsHalfSpaceStep a b r x - x‖]

/-- Strict displacement lower bound `r < ‖amsHalfSpaceStep a b r x - x‖` whenever `0 < r`,
`⟪a, x⟫_ℝ > b`, and there exists an `r`-interior point `y` (`⟪a, y⟫_ℝ + r * ‖a‖ ≤ b`). -/
theorem norm_amsHalfSpaceStep_sub_self_gt {a y x : H} {b r : ℝ} (hr : 0 < r)
    (hx : ⟪a, x⟫_ℝ > b) (hy : ⟪a, y⟫_ℝ + r * ‖a‖ ≤ b) :
    r < ‖amsHalfSpaceStep a b r x - x‖ := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp only [inner_zero_left, norm_zero, mul_zero, add_zero] at hx hy
    linarith
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  rw [amsHalfSpaceStep_of_gt hx]
  have hstep_eq : x - ((⟪a, x⟫_ℝ - b + r * ‖a‖) / ‖a‖ ^ 2) • a - x =
      -(((⟪a, x⟫_ℝ - b + r * ‖a‖) / ‖a‖ ^ 2) • a) := by abel
  rw [hstep_eq, norm_neg, norm_smul]
  have hdiv_nonneg : 0 ≤ (⟪a, x⟫_ℝ - b + r * ‖a‖) / ‖a‖ ^ 2 := by positivity
  rw [Real.norm_of_nonneg hdiv_nonneg]
  have hsimp : (⟪a, x⟫_ℝ - b + r * ‖a‖) / ‖a‖ ^ 2 * ‖a‖ =
      (⟪a, x⟫_ℝ - b) / ‖a‖ + r := by field_simp [ha_pos.ne']
  rw [hsimp]
  linarith [div_pos (sub_pos.mpr hx) ha_pos]

/-- Positive-part constraint residual bound `max (⟪a, x⟫_ℝ - b) 0 ≤ ‖a‖ * ‖T x - x‖` for
`a ≠ 0` and `0 ≤ r`. -/
theorem posPart_inner_sub_le_norm_mul {a : H} {b r : ℝ} (ha : a ≠ 0) (hr : 0 ≤ r) (x : H) :
    max (⟪a, x⟫_ℝ - b) 0 ≤ ‖a‖ * ‖amsHalfSpaceStep a b r x - x‖ := by
  by_cases hgt : ⟪a, x⟫_ℝ > b
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    rw [max_eq_left (sub_nonneg.mpr hgt.le), amsHalfSpaceStep_of_gt hgt]
    have hstep_eq : x - ((⟪a, x⟫_ℝ - b + r * ‖a‖) / ‖a‖ ^ 2) • a - x =
        -(((⟪a, x⟫_ℝ - b + r * ‖a‖) / ‖a‖ ^ 2) • a) := by abel
    rw [hstep_eq, norm_neg, norm_smul]
    have hdiv_nonneg : 0 ≤ (⟪a, x⟫_ℝ - b + r * ‖a‖) / ‖a‖ ^ 2 := by positivity
    rw [Real.norm_of_nonneg hdiv_nonneg]
    have hprod : ‖a‖ * ((⟪a, x⟫_ℝ - b + r * ‖a‖) / ‖a‖ ^ 2 * ‖a‖) =
        ⟪a, x⟫_ℝ - b + r * ‖a‖ := by field_simp [ha_pos.ne']
    rw [hprod]
    linarith [mul_nonneg hr ha_pos.le]
  · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp hgt))]
    exact mul_nonneg (norm_nonneg a) (norm_nonneg _)

/-- Positive-part constraint residual bound `max (⟪a, x⟫_ℝ - b) 0 ≤ ‖a‖ * ‖T x - x‖` whenever
`0 ≤ r` and the half-space `{y | ⟪a, y⟫_ℝ ≤ b}` is nonempty (including `a = 0`). -/
theorem posPart_inner_sub_le_norm_mul_of_le {a y : H} {b r : ℝ} (hr : 0 ≤ r)
    (hy : ⟪a, y⟫_ℝ ≤ b) (x : H) :
    max (⟪a, x⟫_ℝ - b) 0 ≤ ‖a‖ * ‖amsHalfSpaceStep a b r x - x‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [inner_zero_left, zero_sub, norm_zero, zero_mul, max_le_iff, neg_nonpos, le_refl,
      and_true]
    simpa using hy
  · exact posPart_inner_sub_le_norm_mul ha hr x

end SingleAMSStep

/-! ### Cyclic AMS Sweep Across Finitely Many Half-Spaces -/

section CyclicAMSSweep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Recursive prefix sweep applying the first `k` half-space steps `(a 0, b 0), ..., (a (k-1),
b (k-1))` with overshoot `r`, freezing at `m` for `k ≥ m`. -/
noncomputable def amsSweepPrefix {m : ℕ} (a : Fin m → H) (b : Fin m → ℝ) (r : ℝ) :
    ℕ → H → H
  | 0 => id
  | k + 1 => fun x ↦
    if h : k < m then
      amsHalfSpaceStep (a ⟨k, h⟩) (b ⟨k, h⟩) r (amsSweepPrefix a b r k x)
    else
      amsSweepPrefix a b r k x

/-- Definitional characterization of `Optimization.amsSweepPrefix`. -/
theorem amsSweepPrefix_def {m : ℕ} (a : Fin m → H) (b : Fin m → ℝ) (r : ℝ) :
    amsSweepPrefix a b r = fun k x ↦ match k with
      | 0 => x
      | k + 1 =>
        if h : k < m then
          amsHalfSpaceStep (a ⟨k, h⟩) (b ⟨k, h⟩) r (amsSweepPrefix a b r k x)
        else
          amsSweepPrefix a b r k x := by
  funext k x; cases k <;> rfl

/-- Zero-step prefix sweep equals the identity. -/
@[simp, grind =]
theorem amsSweepPrefix_zero {m : ℕ} (a : Fin m → H) (b : Fin m → ℝ) (r : ℝ) (x : H) :
    amsSweepPrefix a b r 0 x = x := rfl

/-- Successor unfolding of `Optimization.amsSweepPrefix`. -/
@[simp, grind =]
theorem amsSweepPrefix_succ {m : ℕ} (a : Fin m → H) (b : Fin m → ℝ) (r : ℝ) (k : ℕ) (x : H) :
    amsSweepPrefix a b r (k + 1) x =
      if h : k < m then
        amsHalfSpaceStep (a ⟨k, h⟩) (b ⟨k, h⟩) r (amsSweepPrefix a b r k x)
      else
        amsSweepPrefix a b r k x := rfl

/-- Active-index successor unfolding of `Optimization.amsSweepPrefix` for `k < m`. -/
theorem amsSweepPrefix_succ_of_lt {m : ℕ} (a : Fin m → H) (b : Fin m → ℝ) (r : ℝ)
    {k : ℕ} (h : k < m) (x : H) :
    amsSweepPrefix a b r (k + 1) x =
      amsHalfSpaceStep (a ⟨k, h⟩) (b ⟨k, h⟩) r (amsSweepPrefix a b r k x) := by
  simp [h]

/-- Full cyclic AMS sweep across all `m` half-spaces `(a i, b i)` with overshoot `r`. -/
noncomputable def amsCyclicSweep {m : ℕ} (a : Fin m → H) (b : Fin m → ℝ) (r : ℝ) (x : H) : H :=
  amsSweepPrefix a b r m x

/-- Definitional unfolding of `Optimization.amsCyclicSweep`. -/
theorem amsCyclicSweep_def {m : ℕ} (a : Fin m → H) (b : Fin m → ℝ) (r : ℝ) (x : H) :
    amsCyclicSweep a b r x = amsSweepPrefix a b r m x := rfl

/-- Empty-system cyclic sweep (`m = 0`) equals the identity. -/
@[simp, grind =]
theorem amsCyclicSweep_zero {a : Fin 0 → H} {b : Fin 0 → ℝ} (r : ℝ) (x : H) :
    amsCyclicSweep a b r x = x := rfl

/-- Sum of squared single-step displacements along one full cyclic AMS sweep. -/
noncomputable def amsSweepEnergy {m : ℕ} (a : Fin m → H) (b : Fin m → ℝ) (r : ℝ) (x : H) : ℝ :=
  ∑ j ∈ Finset.range m, ‖amsSweepPrefix a b r (j + 1) x - amsSweepPrefix a b r j x‖ ^ 2

/-- Definitional unfolding of `Optimization.amsSweepEnergy`. -/
theorem amsSweepEnergy_def {m : ℕ} (a : Fin m → H) (b : Fin m → ℝ) (r : ℝ) (x : H) :
    amsSweepEnergy a b r x =
      ∑ j ∈ Finset.range m, ‖amsSweepPrefix a b r (j + 1) x - amsSweepPrefix a b r j x‖ ^ 2 :=
  rfl

/-- Nonnegativity of `Optimization.amsSweepEnergy`. -/
theorem amsSweepEnergy_nonneg {m : ℕ} (a : Fin m → H) (b : Fin m → ℝ) (r : ℝ) (x : H) :
    0 ≤ amsSweepEnergy a b r x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma amsSweepPrefix_sq_dist_le {m : ℕ} (a : Fin m → H) (b : Fin m → ℝ) {r : ℝ}
    (hr : 0 ≤ r) {y : H} (hy : ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i) (x : H) :
    ∀ k ≤ m, ‖amsSweepPrefix a b r k x - y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 -
        ∑ j ∈ Finset.range k, ‖amsSweepPrefix a b r (j + 1) x - amsSweepPrefix a b r j x‖ ^ 2 := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hkm : k < m := hk
    have ihk := ih (Nat.le_of_succ_le hk)
    have hstep := amsHalfSpaceStep_sq_dist_le hr (hy ⟨k, hkm⟩) (amsSweepPrefix a b r k x)
    rw [← amsSweepPrefix_succ_of_lt a b r hkm] at hstep
    rw [Finset.sum_range_succ]
    linarith

/-- Squared-distance contraction with `amsSweepEnergy` dissipation for `Optimization.amsCyclicSweep`
relative to any `r`-interior point `y` satisfying `∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i`. -/
theorem amsCyclicSweep_sq_dist_le {m : ℕ} {a : Fin m → H} {b : Fin m → ℝ} {r : ℝ} {y : H}
    (hr : 0 ≤ r) (hy : ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i) (x : H) :
    ‖amsCyclicSweep a b r x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - amsSweepEnergy a b r x :=
  amsSweepPrefix_sq_dist_le a b hr hy x m le_rfl

/-- Norm non-expansiveness of `Optimization.amsCyclicSweep` relative to any `r`-interior point `y`
satisfying `∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i`. -/
theorem norm_amsCyclicSweep_sub_le {m : ℕ} {a : Fin m → H} {b : Fin m → ℝ} {r : ℝ} {y : H}
    (hr : 0 ≤ r) (hy : ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i) (x : H) :
    ‖amsCyclicSweep a b r x - y‖ ≤ ‖x - y‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  linarith [amsCyclicSweep_sq_dist_le hr hy x, amsSweepEnergy_nonneg a b r x]

/-- Triangle-inequality bound on the full cyclic sweep displacement by the sum of single-step
norms. -/
theorem norm_amsCyclicSweep_sub_self_le {m : ℕ} (a : Fin m → H) (b : Fin m → ℝ) (r : ℝ) (x : H) :
    ‖amsCyclicSweep a b r x - x‖ ≤
      ∑ j ∈ Finset.range m, ‖amsSweepPrefix a b r (j + 1) x - amsSweepPrefix a b r j x‖ := by
  have htel : amsCyclicSweep a b r x - x =
      ∑ j ∈ Finset.range m, (amsSweepPrefix a b r (j + 1) x - amsSweepPrefix a b r j x) :=
    (Finset.sum_range_sub (fun j ↦ amsSweepPrefix a b r j x) m).symm
  rw [htel]
  exact norm_sum_le _ _

/-- Fixed-point and zero-energy invariance of `Optimization.amsCyclicSweep` on feasible points
satisfying `∀ i, ⟪a i, x⟫_ℝ ≤ b i`. -/
theorem amsCyclicSweep_eq_self_of_forall_le {m : ℕ} {a : Fin m → H} {b : Fin m → ℝ} (r : ℝ)
    {x : H} (hx : ∀ i, ⟪a i, x⟫_ℝ ≤ b i) :
    amsCyclicSweep a b r x = x ∧ amsSweepEnergy a b r x = 0 := by
  have hpref : ∀ k : ℕ, amsSweepPrefix a b r k x = x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [amsSweepPrefix_succ, ih]
      split_ifs with h
      · exact amsHalfSpaceStep_of_le (hx ⟨k, h⟩)
      · rfl
  refine ⟨hpref m, ?_⟩
  rw [amsSweepEnergy_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [hpref (j + 1), hpref j, sub_self, norm_zero, sq_eq_zero_iff]

/-- Strict quadratic energy lower bound `r ^ 2 < amsSweepEnergy a b r x` when `0 < r`, `y` is
`r`-interior, and at least one half-space constraint `⟪a i, x⟫_ℝ > b i` is violated. -/
theorem amsSweepEnergy_gt_sq_of_exists_gt {m : ℕ} {a : Fin m → H} {b : Fin m → ℝ} {r : ℝ}
    {y x : H} (hr : 0 < r) (hy : ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i)
    (hex : ∃ i, ⟪a i, x⟫_ℝ > b i) :
    r ^ 2 < amsSweepEnergy a b r x := by
  classical
  have hne : (Finset.univ.filter fun i : Fin m ↦ ⟪a i, x⟫_ℝ > b i).Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  set S : Finset ℕ := (Finset.univ.filter fun i : Fin m ↦ ⟪a i, x⟫_ℝ > b i).image Fin.val
  have hSne : S.Nonempty := hne.image Fin.val
  set j₀ : ℕ := S.min' hSne
  obtain ⟨i₀, hi₀_filt, hi₀_val⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
  have hi₀_gt : ⟪a i₀, x⟫_ℝ > b i₀ := (Finset.mem_filter.mp hi₀_filt).2
  have hj₀_lt : j₀ < m := by dsimp only [j₀]; rw [← hi₀_val]; exact i₀.isLt
  have hpref : ∀ k ≤ j₀, amsSweepPrefix a b r k x = x := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hkj₀ : k < j₀ := hk
      have hkm : k < m := hkj₀.trans hj₀_lt
      rw [amsSweepPrefix_succ_of_lt a b r hkm, ih (Nat.le_of_succ_le hk)]
      refine amsHalfSpaceStep_of_le (not_lt.mp fun hgt ↦ ?_)
      have hkS : k ∈ S := Finset.mem_image.mpr
        ⟨⟨k, hkm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, rfl⟩
      exact (not_le_of_gt hkj₀) (Finset.min'_le S k hkS)
  have hstep_gt : r < ‖amsSweepPrefix a b r (j₀ + 1) x - amsSweepPrefix a b r j₀ x‖ := by
    rw [amsSweepPrefix_succ_of_lt a b r hj₀_lt, hpref j₀ le_rfl]
    have hi₀_eq : (⟨j₀, hj₀_lt⟩ : Fin m) = i₀ := Fin.ext hi₀_val.symm
    rw [hi₀_eq]
    exact norm_amsHalfSpaceStep_sub_self_gt hr hi₀_gt (hy i₀)
  have hsq_lt : r ^ 2 < ‖amsSweepPrefix a b r (j₀ + 1) x - amsSweepPrefix a b r j₀ x‖ ^ 2 :=
    sq_lt_sq' (by linarith) hstep_gt
  have hterm_le : ‖amsSweepPrefix a b r (j₀ + 1) x - amsSweepPrefix a b r j₀ x‖ ^ 2 ≤
      amsSweepEnergy a b r x := by
    rw [amsSweepEnergy_def]
    exact Finset.single_le_sum (f := fun j ↦
      ‖amsSweepPrefix a b r (j + 1) x - amsSweepPrefix a b r j x‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr hj₀_lt)
  linarith

private lemma posPart_inner_sub_le_sum_sweep_aux {m : ℕ} {a : Fin m → H} {b : Fin m → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (x : H) (i : Fin m) (hyi : ∃ y : H, ⟪a i, y⟫_ℝ ≤ b i) :
    max (⟪a i, x⟫_ℝ - b i) 0 ≤
      ‖a i‖ * ∑ j ∈ Finset.range m,
        ‖amsSweepPrefix a b r (j + 1) x - amsSweepPrefix a b r j x‖ := by
  by_cases hgt : ⟪a i, x⟫_ℝ > b i
  · obtain ⟨y, hy⟩ := hyi
    rw [max_eq_left (sub_nonneg.mpr hgt.le)]
    set z : H := amsSweepPrefix a b r i.1 x
    let stepNorm : ℕ → ℝ := fun j ↦ ‖amsSweepPrefix a b r (j + 1) x - amsSweepPrefix a b r j x‖
    have hsplit : ⟪a i, x⟫_ℝ - b i = (⟪a i, z⟫_ℝ - b i) + ⟪a i, x - z⟫_ℝ := by
      rw [inner_sub_right]; ring
    have hstep1 : ⟪a i, z⟫_ℝ - b i ≤ ‖a i‖ * stepNorm i.1 := by
      dsimp only [stepNorm]
      refine (le_max_left _ 0).trans ?_
      rw [amsSweepPrefix_succ_of_lt a b r i.isLt]
      exact posPart_inner_sub_le_norm_mul_of_le hr hy z
    have hnorm_xz : ‖x - z‖ ≤ ∑ j ∈ Finset.range i.1, stepNorm j := by
      dsimp only [stepNorm, z]
      have htel : amsSweepPrefix a b r i.1 x - x =
          ∑ j ∈ Finset.range i.1, (amsSweepPrefix a b r (j + 1) x - amsSweepPrefix a b r j x) :=
        (Finset.sum_range_sub (fun j ↦ amsSweepPrefix a b r j x) i.1).symm
      rw [norm_sub_rev, htel]
      exact norm_sum_le _ _
    have hstep2 : ⟪a i, x - z⟫_ℝ ≤ ‖a i‖ * ∑ j ∈ Finset.range i.1, stepNorm j :=
      (real_inner_le_norm (a i) (x - z)).trans
        (mul_le_mul_of_nonneg_left hnorm_xz (norm_nonneg (a i)))
    have hsum_prefix : (∑ j ∈ Finset.range i.1, stepNorm j) + stepNorm i.1 ≤
        ∑ j ∈ Finset.range m, stepNorm j := by
      rw [← Finset.sum_range_succ stepNorm i.1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono i.isLt)
        fun _ _ _ ↦ norm_nonneg _
    calc ⟪a i, x⟫_ℝ - b i = (⟪a i, z⟫_ℝ - b i) + ⟪a i, x - z⟫_ℝ := hsplit
      _ ≤ ‖a i‖ * stepNorm i.1 + ‖a i‖ * ∑ j ∈ Finset.range i.1, stepNorm j :=
        add_le_add hstep1 hstep2
      _ = ‖a i‖ * ((∑ j ∈ Finset.range i.1, stepNorm j) + stepNorm i.1) := by ring
      _ ≤ ‖a i‖ * ∑ j ∈ Finset.range m, stepNorm j :=
        mul_le_mul_of_nonneg_left hsum_prefix (norm_nonneg (a i))
  · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp hgt))]
    exact mul_nonneg (norm_nonneg (a i)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Full-sweep constraint violation bound for nonzero normal vectors `a i ≠ 0` when `0 ≤ r`. -/
theorem posPart_inner_sub_le_sum_sweep {m : ℕ} {a : Fin m → H} {b : Fin m → ℝ} {r : ℝ}
    (ha : ∀ i, a i ≠ 0) (hr : 0 ≤ r) (x : H) (i : Fin m) :
    max (⟪a i, x⟫_ℝ - b i) 0 ≤
      ‖a i‖ * ∑ j ∈ Finset.range m,
        ‖amsSweepPrefix a b r (j + 1) x - amsSweepPrefix a b r j x‖ := by
  refine posPart_inner_sub_le_sum_sweep_aux hr x i ⟨(b i / ‖a i‖ ^ 2) • a i, ?_⟩
  have ha2 : ‖a i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (ha i))
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ ha2]

/-- Full-sweep constraint violation bound when the half-space system admits a feasible point `y`
(`∀ i, ⟪a i, y⟫_ℝ ≤ b i`), including degenerate zero normals `a i = 0`. -/
theorem posPart_inner_sub_le_sum_sweep_of_le {m : ℕ} {a : Fin m → H} {b : Fin m → ℝ} {r : ℝ}
    {y : H} (hr : 0 ≤ r) (hy : ∀ i, ⟪a i, y⟫_ℝ ≤ b i) (x : H) (i : Fin m) :
    max (⟪a i, x⟫_ℝ - b i) 0 ≤
      ‖a i‖ * ∑ j ∈ Finset.range m,
        ‖amsSweepPrefix a b r (j + 1) x - amsSweepPrefix a b r j x‖ :=
  posPart_inner_sub_le_sum_sweep_aux hr x i ⟨y, hy i⟩

end CyclicAMSSweep

/-! ### Restarted Exponential Step-Size Schedule -/

section RestartedSchedule

/-- Restarted exponential step-size schedule `η₀ * α ^ (k / τReset + k % τReset)` with initial
amplitude `η₀`, decay factor `α`, and cycle length `τReset`. -/
def restartedExpStepSize (η₀ α : ℝ) (τReset k : ℕ) : ℝ :=
  η₀ * α ^ (k / τReset + k % τReset)

/-- Definitional unfolding of `Optimization.restartedExpStepSize`. -/
theorem restartedExpStepSize_def (η₀ α : ℝ) (τReset k : ℕ) :
    restartedExpStepSize η₀ α τReset k = η₀ * α ^ (k / τReset + k % τReset) := rfl

/-- Initial value `restartedExpStepSize η₀ α τReset 0 = η₀`. -/
@[simp, grind =]
theorem restartedExpStepSize_zero (η₀ α : ℝ) (τReset : ℕ) :
    restartedExpStepSize η₀ α τReset 0 = η₀ := by
  simp [restartedExpStepSize_def]

/-- Nonnegativity of `Optimization.restartedExpStepSize` for `0 ≤ η₀` and `0 ≤ α`. -/
theorem restartedExpStepSize_nonneg {η₀ α : ℝ} (hη₀ : 0 ≤ η₀) (hα : 0 ≤ α) (τReset k : ℕ) :
    0 ≤ restartedExpStepSize η₀ α τReset k :=
  mul_nonneg hη₀ (pow_nonneg hα _)

/-- Positivity of `Optimization.restartedExpStepSize` for `0 < η₀` and `0 < α`. -/
theorem restartedExpStepSize_pos {η₀ α : ℝ} (hη₀ : 0 < η₀) (hα : 0 < α) (τReset k : ℕ) :
    0 < restartedExpStepSize η₀ α τReset k :=
  mul_pos hη₀ (pow_pos hα _)

/-- Generator state for the restarted exponential step-size schedule: within-cycle counter `τ`,
restart-cycle counter `ρ`, and active step size `η`. -/
@[ext]
structure RestartedExpState where
  /-- Within-cycle counter `τ`. -/
  τ : ℕ
  /-- Completed restart-cycle counter `ρ`. -/
  ρ : ℕ
  /-- Current step size `η`. -/
  η : ℝ

/-- Single transition of `Optimization.RestartedExpState`: increments `τ` and multiplies `η` by
`α` while `st.τ + 1 < τReset`, and otherwise resets `τ` to `0`, increments `ρ`, and sets
`η := η₀ * α ^ (st.ρ + 1)`. -/
def RestartedExpState.step (η₀ α : ℝ) (τReset : ℕ) (st : RestartedExpState) :
    RestartedExpState :=
  if st.τ + 1 < τReset then ⟨st.τ + 1, st.ρ, st.η * α⟩
  else ⟨0, st.ρ + 1, η₀ * α ^ (st.ρ + 1)⟩

/-- Definitional unfolding of `Optimization.RestartedExpState.step`. -/
theorem RestartedExpState.step_def (η₀ α : ℝ) (τReset : ℕ) (st : RestartedExpState) :
    RestartedExpState.step η₀ α τReset st =
      if st.τ + 1 < τReset then ⟨st.τ + 1, st.ρ, st.η * α⟩
      else ⟨0, st.ρ + 1, η₀ * α ^ (st.ρ + 1)⟩ := rfl

/-- Exact correspondence between `k` iterations of `RestartedExpState.step` from `⟨0, 0, η₀⟩` and
`(k % τReset, k / τReset, restartedExpStepSize η₀ α τReset k)` for `0 < τReset`. -/
theorem restartedExpState_iterate_eq (η₀ α : ℝ) {τReset : ℕ} (hτ : 0 < τReset) (k : ℕ) :
    (RestartedExpState.step η₀ α τReset)^[k] ⟨0, 0, η₀⟩ =
      ⟨k % τReset, k / τReset, restartedExpStepSize η₀ α τReset k⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, RestartedExpState.step_def]
    have hmod_lt : k % τReset < τReset := Nat.mod_lt k hτ
    have hdecomp : k = τReset * (k / τReset) + k % τReset := (Nat.div_add_mod k τReset).symm
    split_ifs with h
    · have hk1 : k + 1 = τReset * (k / τReset) + (k % τReset + 1) := by linarith
      have hdiv : (k + 1) / τReset = k / τReset := by
        rw [hk1, Nat.mul_add_div hτ, Nat.div_eq_of_lt h, add_zero]
      have hmod : (k + 1) % τReset = k % τReset + 1 := by
        rw [hk1, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
      ext
      · exact hmod.symm
      · exact hdiv.symm
      · simp only [restartedExpStepSize_def, hdiv, hmod]; ring
    · have hrem_eq : k % τReset + 1 = τReset := by
        dsimp only at h
        generalize k % τReset = rem at hmod_lt h
        omega
      have hk1 : k + 1 = τReset * (k / τReset + 1) := by
        calc k + 1 = τReset * (k / τReset) + (k % τReset + 1) := by linarith
          _ = τReset * (k / τReset) + τReset := by rw [hrem_eq]
          _ = τReset * (k / τReset + 1) := by ring
      have hdiv : (k + 1) / τReset = k / τReset + 1 := by rw [hk1, Nat.mul_div_right _ hτ]
      have hmod : (k + 1) % τReset = 0 := by rw [hk1, Nat.mul_mod_right]
      ext
      · exact hmod.symm
      · exact hdiv.symm
      · simp only [restartedExpStepSize_def, hdiv, hmod, add_zero]

private def divModEquiv (τReset : ℕ) (hτ : 0 < τReset) : ℕ × Fin τReset ≃ ℕ where
  toFun p := p.1 * τReset + p.2.1
  invFun k := (k / τReset, ⟨k % τReset, Nat.mod_lt k hτ⟩)
  left_inv p := by
    ext <;> dsimp only
    · rw [Nat.mul_comm p.1 τReset, Nat.mul_add_div hτ, Nat.div_eq_of_lt p.2.2, add_zero]
    · rw [Nat.mul_comm p.1 τReset, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv k := Nat.div_add_mod' k τReset

private lemma restartedExpStepSize_comp_divModEquiv (η₀ α : ℝ) {τReset : ℕ} (hτ : 0 < τReset) :
    (restartedExpStepSize η₀ α τReset ∘ divModEquiv τReset hτ) =
      fun p : ℕ × Fin τReset ↦ (η₀ * α ^ p.2.1) * α ^ p.1 := by
  ext ⟨q, r⟩
  have hdiv : (q * τReset + r.1) / τReset = q := by
    rw [Nat.mul_comm q τReset, Nat.mul_add_div hτ, Nat.div_eq_of_lt r.2, add_zero]
  have hmod : (q * τReset + r.1) % τReset = r.1 := by
    rw [Nat.mul_comm q τReset, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
  change η₀ * α ^ ((q * τReset + r.1) / τReset + (q * τReset + r.1) % τReset) =
    (η₀ * α ^ r.1) * α ^ q
  rw [hdiv, hmod]
  ring

/-- Summability of `Optimization.restartedExpStepSize` for `0 ≤ η₀`, `0 ≤ α < 1`, and
`0 < τReset`. -/
theorem summable_restartedExpStepSize {η₀ α : ℝ} (hη₀ : 0 ≤ η₀) (hα : 0 ≤ α) (hα1 : α < 1)
    {τReset : ℕ} (hτ : 0 < τReset) :
    Summable (restartedExpStepSize η₀ α τReset) := by
  rw [← (divModEquiv τReset hτ).summable_iff, restartedExpStepSize_comp_divModEquiv η₀ α hτ]
  refine (summable_prod_of_nonneg fun p ↦
    mul_nonneg (mul_nonneg hη₀ (pow_nonneg hα _)) (pow_nonneg hα _)).mpr
    ⟨fun _ ↦ Summable.of_finite, ?_⟩
  simp only [tsum_fintype, ← Finset.sum_mul]
  exact (summable_geometric_of_lt_one hα hα1).mul_left _

/-- Geometric series upper bound `∑' k, restartedExpStepSize η₀ α τReset k ≤ η₀ * τReset / (1 - α)`
for `0 ≤ η₀`, `0 ≤ α < 1`, and `0 < τReset`. -/
theorem tsum_restartedExpStepSize_le {η₀ α : ℝ} (hη₀ : 0 ≤ η₀) (hα : 0 ≤ α) (hα1 : α < 1)
    {τReset : ℕ} (hτ : 0 < τReset) :
    ∑' k, restartedExpStepSize η₀ α τReset k ≤ η₀ * τReset / (1 - α) := by
  let e := divModEquiv τReset hτ
  have hsum : Summable (fun p : ℕ × Fin τReset ↦ (η₀ * α ^ p.2.1) * α ^ p.1) := by
    rw [← restartedExpStepSize_comp_divModEquiv η₀ α hτ]
    exact e.summable_iff.mpr (summable_restartedExpStepSize hη₀ hα hα1 hτ)
  rw [← e.tsum_eq]
  change ∑' p : ℕ × Fin τReset, (restartedExpStepSize η₀ α τReset ∘ e) p ≤ η₀ * τReset / (1 - α)
  rw [restartedExpStepSize_comp_divModEquiv η₀ α hτ, Summable.tsum_prod hsum]
  simp_rw [tsum_fintype, ← Finset.sum_mul]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hα hα1]
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hsum_le : ∑ r : Fin τReset, η₀ * α ^ r.1 ≤ (τReset : ℝ) * η₀ := by
    calc ∑ r : Fin τReset, η₀ * α ^ r.1
        ≤ ∑ _r : Fin τReset, η₀ := Finset.sum_le_sum fun r _ ↦
          mul_le_of_le_one_right hη₀ (pow_le_one₀ hα hα1.le)
      _ = (τReset : ℝ) * η₀ := by simp
  calc (∑ r : Fin τReset, η₀ * α ^ r.1) * (1 - α)⁻¹
      ≤ ((τReset : ℝ) * η₀) * (1 - α)⁻¹ := by gcongr
    _ = η₀ * τReset / (1 - α) := by ring

/-- Asymptotic vanishing of `Optimization.restartedExpStepSize` for `0 ≤ η₀`, `0 ≤ α < 1`, and
`0 < τReset`. -/
theorem tendsto_restartedExpStepSize_zero {η₀ α : ℝ} (hη₀ : 0 ≤ η₀) (hα : 0 ≤ α) (hα1 : α < 1)
    {τReset : ℕ} (hτ : 0 < τReset) :
    Tendsto (restartedExpStepSize η₀ α τReset) atTop (𝓝 0) :=
  (summable_restartedExpStepSize hη₀ hα hα1 hτ).tendsto_atTop_zero

end RestartedSchedule

/-! ### Bounded-Perturbation-Resilient Projected Cyclic Sweep and Box Superiorization -/

section SuperiorizedProjectedSweep

/-- Bounded-perturbation-resilient projected cyclic AMS sweep on a nonempty complete convex subset
`Ω` of a real inner product space `H`:
`x 0 = x₀`, `x (k + 1) = P_Ω (amsCyclicSweep a b r (x k + η k • d k))`. -/
noncomputable def superiorizedProjectedSweep {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Ω : Set H) (hΩ_ne : Ω.Nonempty) (hΩ_comp : IsComplete Ω)
    (hΩ_conv : Convex ℝ Ω) {m : ℕ} (a : Fin m → H) (b : Fin m → ℝ) (r : ℝ)
    (η : ℕ → ℝ) (d : ℕ → H) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 =>
    GameTheory.hilbertProjection Ω hΩ_ne hΩ_comp hΩ_conv
      (amsCyclicSweep a b r
        (superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ k + η k • d k))

/-- Definitional characterization of `Optimization.superiorizedProjectedSweep`. -/
theorem superiorizedProjectedSweep_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Ω : Set H) (hΩ_ne : Ω.Nonempty) (hΩ_comp : IsComplete Ω)
    (hΩ_conv : Convex ℝ Ω) {m : ℕ} (a : Fin m → H) (b : Fin m → ℝ) (r : ℝ)
    (η : ℕ → ℝ) (d : ℕ → H) (x₀ : H) :
    superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ =
      fun k ↦ match k with
        | 0 => x₀
        | k + 1 =>
          GameTheory.hilbertProjection Ω hΩ_ne hΩ_comp hΩ_conv
            (amsCyclicSweep a b r
              (superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ k + η k • d k)) := by
  funext k; cases k <;> rfl

/-- Initial iterate `superiorizedProjectedSweep ... 0 = x₀`. -/
@[simp, grind =]
theorem superiorizedProjectedSweep_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Ω : Set H) (hΩ_ne : Ω.Nonempty) (hΩ_comp : IsComplete Ω)
    (hΩ_conv : Convex ℝ Ω) {m : ℕ} (a : Fin m → H) (b : Fin m → ℝ) (r : ℝ)
    (η : ℕ → ℝ) (d : ℕ → H) (x₀ : H) :
    superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ 0 = x₀ := rfl

/-- Successor recurrence `superiorizedProjectedSweep ... (k + 1)`. -/
@[simp, grind =]
theorem superiorizedProjectedSweep_succ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Ω : Set H) (hΩ_ne : Ω.Nonempty) (hΩ_comp : IsComplete Ω)
    (hΩ_conv : Convex ℝ Ω) {m : ℕ} (a : Fin m → H) (b : Fin m → ℝ) (r : ℝ)
    (η : ℕ → ℝ) (d : ℕ → H) (x₀ : H) (k : ℕ) :
    superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ (k + 1) =
      GameTheory.hilbertProjection Ω hΩ_ne hΩ_comp hΩ_conv
        (amsCyclicSweep a b r
          (superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ k + η k • d k)) := rfl

/-- Bounded-perturbation-resilient box-projected cyclic AMS sweep on `EuclideanSpace ℝ (Fin n)`
using `BoxProjection.extendedEuclideanBoxProj l u`. -/
noncomputable def superiorizedBoxSweep {n : ℕ} (l u : Fin n → EReal) {m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) (r : ℝ)
    (η : ℕ → ℝ) (d : ℕ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 =>
    BoxProjection.extendedEuclideanBoxProj l u
      (amsCyclicSweep a b r
        (superiorizedBoxSweep l u a b r η d x₀ k + η k • d k))

/-- Definitional characterization of `Optimization.superiorizedBoxSweep`. -/
theorem superiorizedBoxSweep_def {n : ℕ} (l u : Fin n → EReal) {m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) (r : ℝ)
    (η : ℕ → ℝ) (d : ℕ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    superiorizedBoxSweep l u a b r η d x₀ =
      fun k ↦ match k with
        | 0 => x₀
        | k + 1 =>
          BoxProjection.extendedEuclideanBoxProj l u
            (amsCyclicSweep a b r
              (superiorizedBoxSweep l u a b r η d x₀ k + η k • d k)) := by
  funext k; cases k <;> rfl

/-- Initial iterate `superiorizedBoxSweep ... 0 = x₀`. -/
@[simp, grind =]
theorem superiorizedBoxSweep_zero {n : ℕ} (l u : Fin n → EReal) {m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) (r : ℝ)
    (η : ℕ → ℝ) (d : ℕ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    superiorizedBoxSweep l u a b r η d x₀ 0 = x₀ := rfl

/-- Successor recurrence `superiorizedBoxSweep ... (k + 1)`. -/
@[simp, grind =]
theorem superiorizedBoxSweep_succ {n : ℕ} (l u : Fin n → EReal) {m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) (r : ℝ)
    (η : ℕ → ℝ) (d : ℕ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    superiorizedBoxSweep l u a b r η d x₀ (k + 1) =
      BoxProjection.extendedEuclideanBoxProj l u
        (amsCyclicSweep a b r
          (superiorizedBoxSweep l u a b r η d x₀ k + η k • d k)) := rfl

/-- Under `BoxProjection.IsExtendedBox l u`, `superiorizedBoxSweep` coincides identically with
`superiorizedProjectedSweep` onto `BoxProjection.extendedBox l u`. -/
theorem superiorizedBoxSweep_eq_superiorizedProjectedSweep {n : ℕ} {l u : Fin n → EReal}
    (h : BoxProjection.IsExtendedBox l u) {m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) (r : ℝ)
    (η : ℕ → ℝ) (d : ℕ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    superiorizedBoxSweep l u a b r η d x₀ =
      superiorizedProjectedSweep (BoxProjection.extendedBox l u)
        (BoxProjection.nonempty_extendedBox_iff.mpr h)
        (BoxProjection.isComplete_extendedBox l u)
        (BoxProjection.convex_extendedBox l u) a b r η d x₀ := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [superiorizedBoxSweep_succ, superiorizedProjectedSweep_succ, ih]
    exact BoxProjection.extendedEuclideanBoxProj_eq_hilbertProjection h _

section ConvergenceAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {Ω : Set H} (hΩ_ne : Ω.Nonempty) (hΩ_comp : IsComplete Ω) (hΩ_conv : Convex ℝ Ω)
variable {m : ℕ} {a : Fin m → H} {b : Fin m → ℝ} {r : ℝ} {η : ℕ → ℝ} {d : ℕ → H} {x₀ : H}

/-- Every iterate `k ≥ 1` of `Optimization.superiorizedProjectedSweep` belongs to `Ω`. -/
theorem superiorizedProjectedSweep_mem (k : ℕ) (hk : 1 ≤ k) :
    superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ k ∈ Ω := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [superiorizedProjectedSweep_succ]
  exact GameTheory.hilbertProjection_mem Ω hΩ_ne hΩ_comp hΩ_conv _

/-- If `x₀ ∈ Ω`, then every iterate `k : ℕ` of `Optimization.superiorizedProjectedSweep` belongs
to `Ω`. -/
theorem superiorizedProjectedSweep_mem_of_mem (hx₀ : x₀ ∈ Ω) (k : ℕ) :
    superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ k ∈ Ω := by
  cases k with
  | zero => exact hx₀
  | succ k => exact superiorizedProjectedSweep_mem hΩ_ne hΩ_comp hΩ_conv (k + 1) (Nat.succ_pos k)

private lemma norm_hilbertProjection_sub_sq_add_proj_residual_le {z y : H} (hy : y ∈ Ω) :
    ‖GameTheory.hilbertProjection Ω hΩ_ne hΩ_comp hΩ_conv z - y‖ ^ 2 +
      ‖z - GameTheory.hilbertProjection Ω hΩ_ne hΩ_comp hΩ_conv z‖ ^ 2 ≤ ‖z - y‖ ^ 2 := by
  set p := GameTheory.hilbertProjection Ω hΩ_ne hΩ_comp hΩ_conv z
  have hsplit : z - y = (z - p) + (p - y) := by abel
  have hinner : 0 ≤ ⟪z - p, p - y⟫_ℝ := by
    have hle := GameTheory.inner_hilbertProjection_le_zero hΩ_ne hΩ_comp hΩ_conv z hy
    rw [show p - y = -(y - p) by abel, inner_neg_right, neg_nonneg]
    exact hle
  rw [hsplit, norm_add_sq_real (z - p) (p - y)]
  linarith

private lemma norm_superiorizedProjectedSweep_step_le (hr : 0 ≤ r)
    (hη_nn : ∀ j, 0 ≤ η j) (hd : ∀ j, ‖d j‖ ≤ 1)
    {y : H} (hy_mem : y ∈ Ω) (hy : ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i) (k : ℕ) :
    ‖superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ (k + 1) - y‖ ≤
      ‖superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ k - y‖ + η k := by
  rw [superiorizedProjectedSweep_succ]
  set xk := superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ k
  have hproj : ‖GameTheory.hilbertProjection Ω hΩ_ne hΩ_comp hΩ_conv
      (amsCyclicSweep a b r (xk + η k • d k)) - y‖ ≤
      ‖amsCyclicSweep a b r (xk + η k • d k) - y‖ := by
    have hlip :=
      (GameTheory.lipschitzWith_one_hilbertProjection Ω hΩ_ne hΩ_comp hΩ_conv).dist_le_mul
        (amsCyclicSweep a b r (xk + η k • d k)) y
    simpa [dist_eq_norm, GameTheory.hilbertProjection_eq_self hΩ_ne hΩ_comp hΩ_conv hy_mem]
      using hlip
  have hsweep : ‖amsCyclicSweep a b r (xk + η k • d k) - y‖ ≤ ‖(xk + η k • d k) - y‖ :=
    norm_amsCyclicSweep_sub_le hr hy (xk + η k • d k)
  have hpert : ‖(xk + η k • d k) - y‖ ≤ ‖xk - y‖ + η k := by
    rw [show (xk + η k • d k) - y = (xk - y) + η k • d k by abel]
    refine (norm_add_le (xk - y) (η k • d k)).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (hη_nn k)]
    linarith [mul_le_mul_of_nonneg_left (hd k) (hη_nn k)]
  exact hproj.trans (hsweep.trans hpert)

/-- Uniform boundedness of distances `‖x k - y‖ ≤ ‖x₀ - y‖ + ∑' j, η j` for any `r`-interior
anchor `y ∈ Ω` satisfying `∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i`. -/
theorem norm_superiorizedProjectedSweep_sub_le (hr : 0 ≤ r)
    (hη_nn : ∀ j, 0 ≤ η j) (hη_sum : Summable η) (hd : ∀ j, ‖d j‖ ≤ 1)
    {y : H} (hy_mem : y ∈ Ω) (hy : ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i) (k : ℕ) :
    ‖superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ k - y‖ ≤
      ‖x₀ - y‖ + ∑' j, η j := by
  have hprefix : ∀ n,
      ‖superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ n - y‖ ≤
        ‖x₀ - y‖ + ∑ j ∈ Finset.range n, η j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hstep := norm_superiorizedProjectedSweep_step_le
        hΩ_ne hΩ_comp hΩ_conv (x₀ := x₀) hr hη_nn hd hy_mem hy n
      linarith
  linarith [hprefix k, hη_sum.sum_le_tsum (Finset.range k) fun j _ ↦ hη_nn j]

private lemma summable_sq_of_summable_nonneg (hη_nn : ∀ j, 0 ≤ η j) (hη_sum : Summable η) :
    Summable (fun j ↦ η j ^ 2) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_order.mp hη_sum.tendsto_atTop_zero).2 1 zero_lt_one)
  refine (summable_nat_add_iff N).mp <|
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      ((summable_nat_add_iff N).mpr hη_sum)
  have hle1 : η (k + N) ≤ 1 := (hN (k + N) (Nat.le_add_left N k)).le
  nlinarith [hη_nn (k + N)]

private lemma superiorizedProjectedSweep_sq_recurrence (hr : 0 ≤ r)
    (hη_nn : ∀ j, 0 ≤ η j) (hη_sum : Summable η) (hd : ∀ j, ‖d j‖ ≤ 1)
    {y : H} (hy_mem : y ∈ Ω) (hy : ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i) :
    let x := superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀
    let M : ℝ := ‖x₀ - y‖ + ∑' j, η j
    ∀ k : ℕ, ‖x (k + 1) - y‖ ^ 2 ≤
      ‖x k - y‖ ^ 2 -
        (amsSweepEnergy a b r (x k + η k • d k) +
          ‖amsCyclicSweep a b r (x k + η k • d k) - x (k + 1)‖ ^ 2) +
        (2 * M * η k + η k ^ 2) := by
  intro x M k
  set w := x k + η k • d k
  have hproj := norm_hilbertProjection_sub_sq_add_proj_residual_le
    hΩ_ne hΩ_comp hΩ_conv (z := amsCyclicSweep a b r w) hy_mem
  have hsweep := amsCyclicSweep_sq_dist_le hr hy w
  have hpert_norm : ‖w - y‖ ≤ ‖x k - y‖ + η k := by
    rw [show w - y = (x k - y) + η k • d k by dsimp [w]; abel]
    refine (norm_add_le (x k - y) (η k • d k)).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (hη_nn k)]
    linarith [mul_le_mul_of_nonneg_left (hd k) (hη_nn k)]
  have hpert_sq : ‖w - y‖ ^ 2 ≤ ‖x k - y‖ ^ 2 + 2 * M * η k + η k ^ 2 := by
    have h1 : ‖w - y‖ ^ 2 ≤ (‖x k - y‖ + η k) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hpert_norm 2
    have hM : ‖x k - y‖ ≤ M :=
      norm_superiorizedProjectedSweep_sub_le hΩ_ne hΩ_comp hΩ_conv hr hη_nn hη_sum hd hy_mem hy k
    have hcross : 2 * ‖x k - y‖ * η k ≤ 2 * M * η k := by nlinarith [hη_nn k]
    linarith
  have hxsucc : GameTheory.hilbertProjection Ω hΩ_ne hΩ_comp hΩ_conv (amsCyclicSweep a b r w) =
      x (k + 1) := rfl
  rw [hxsucc] at hproj
  linarith

/-- Quasi-Fejér monotonicity of `Optimization.superiorizedProjectedSweep` with respect to the
`r`-interior target set `{y ∈ Ω | ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i}`, together with
summability of the cyclic sweep energy `amsSweepEnergy a b r (x k + η k • d k)`. -/
theorem isQuasiFejerMonotone_superiorizedProjectedSweep (hr : 0 ≤ r)
    (hη_nn : ∀ j, 0 ≤ η j) (hη_sum : Summable η) (hd : ∀ j, ‖d j‖ ≤ 1)
    (hfeas : ∃ y ∈ Ω, ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i) :
    IsQuasiFejerMonotone {y ∈ Ω | ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i}
      (superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀) ∧
    Summable (fun k ↦
      amsSweepEnergy a b r
        (superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ k + η k • d k)) := by
  set x := superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀
  have hη2_sum : Summable (fun k ↦ η k ^ 2) := summable_sq_of_summable_nonneg hη_nn hη_sum
  refine ⟨?_, ?_⟩
  · rintro y ⟨hy_mem, hy⟩
    set M : ℝ := ‖x₀ - y‖ + ∑' j, η j
    have hM_nn : 0 ≤ M := add_nonneg (norm_nonneg _) (tsum_nonneg hη_nn)
    refine ⟨fun k ↦ 2 * M * η k + η k ^ 2,
      fun k ↦ add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM_nn) (hη_nn k)) (sq_nonneg _),
      (hη_sum.mul_left (2 * M)).add hη2_sum, fun k ↦ ?_⟩
    have hrec := superiorizedProjectedSweep_sq_recurrence
      hΩ_ne hΩ_comp hΩ_conv (x₀ := x₀) hr hη_nn hη_sum hd hy_mem hy k
    have hdiss_nn : 0 ≤ amsSweepEnergy a b r (x k + η k • d k) +
        ‖amsCyclicSweep a b r (x k + η k • d k) - x (k + 1)‖ ^ 2 :=
      add_nonneg (amsSweepEnergy_nonneg _ _ _ _) (sq_nonneg _)
    linarith
  · obtain ⟨y₀, hy₀_mem, hy₀⟩ := hfeas
    set M₀ : ℝ := ‖x₀ - y₀‖ + ∑' j, η j
    have hM₀_nn : 0 ≤ M₀ := add_nonneg (norm_nonneg _) (tsum_nonneg hη_nn)
    set bseq : ℕ → ℝ := fun k ↦ amsSweepEnergy a b r (x k + η k • d k) +
      ‖amsCyclicSweep a b r (x k + η k • d k) - x (k + 1)‖ ^ 2
    have hbseq_sum : Summable bseq :=
      (quasi_fejer_additive (u := fun k ↦ ‖x k - y₀‖ ^ 2) (b := bseq)
        (ε := fun k ↦ 2 * M₀ * η k + η k ^ 2) (fun _ ↦ sq_nonneg _)
        (fun k ↦ add_nonneg (amsSweepEnergy_nonneg _ _ _ _) (sq_nonneg _))
        (fun k ↦ add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM₀_nn) (hη_nn k)) (sq_nonneg _))
        (superiorizedProjectedSweep_sq_recurrence
          hΩ_ne hΩ_comp hΩ_conv (x₀ := x₀) hr hη_nn hη_sum hd hy₀_mem hy₀)
        ((hη_sum.mul_left (2 * M₀)).add hη2_sum)).1
    exact Summable.of_nonneg_of_le (fun _ ↦ amsSweepEnergy_nonneg _ _ _ _)
      (fun k ↦ le_add_of_nonneg_right (sq_nonneg _)) hbseq_sum

private lemma tendsto_proj_residual_sq_zero (hr : 0 ≤ r)
    (hη_nn : ∀ j, 0 ≤ η j) (hη_sum : Summable η) (hd : ∀ j, ‖d j‖ ≤ 1)
    (hfeas : ∃ y ∈ Ω, ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i) :
    let x := superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀
    Tendsto (fun k ↦ ‖amsCyclicSweep a b r (x k + η k • d k) - x (k + 1)‖) atTop (𝓝 0) := by
  intro x
  obtain ⟨y₀, hy₀_mem, hy₀⟩ := hfeas
  set M₀ : ℝ := ‖x₀ - y₀‖ + ∑' j, η j
  have hM₀_nn : 0 ≤ M₀ := add_nonneg (norm_nonneg _) (tsum_nonneg hη_nn)
  have hη2_sum : Summable (fun k ↦ η k ^ 2) := summable_sq_of_summable_nonneg hη_nn hη_sum
  set bseq : ℕ → ℝ := fun k ↦ amsSweepEnergy a b r (x k + η k • d k) +
    ‖amsCyclicSweep a b r (x k + η k • d k) - x (k + 1)‖ ^ 2
  have hbseq_lim : Tendsto bseq atTop (𝓝 0) :=
    (quasi_fejer_additive (u := fun k ↦ ‖x k - y₀‖ ^ 2) (b := bseq)
      (ε := fun k ↦ 2 * M₀ * η k + η k ^ 2) (fun _ ↦ sq_nonneg _)
      (fun k ↦ add_nonneg (amsSweepEnergy_nonneg _ _ _ _) (sq_nonneg _))
      (fun k ↦ add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM₀_nn) (hη_nn k)) (sq_nonneg _))
      (superiorizedProjectedSweep_sq_recurrence
        hΩ_ne hΩ_comp hΩ_conv (x₀ := x₀) hr hη_nn hη_sum hd hy₀_mem hy₀)
      ((hη_sum.mul_left (2 * M₀)).add hη2_sum)).2.1
  have hsq_lim : Tendsto (fun k ↦ ‖amsCyclicSweep a b r (x k + η k • d k) - x (k + 1)‖ ^ 2)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbseq_lim
      (fun _ ↦ sq_nonneg _) (fun k ↦ le_add_of_nonneg_left (amsSweepEnergy_nonneg _ _ _ _))
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq_lim

private lemma tendsto_sweep_step_sum_zero (hr : 0 ≤ r)
    (hη_nn : ∀ j, 0 ≤ η j) (hη_sum : Summable η) (hd : ∀ j, ‖d j‖ ≤ 1)
    (hfeas : ∃ y ∈ Ω, ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i) :
    let x := superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀
    Tendsto (fun k ↦ ∑ j ∈ Finset.range m,
      ‖amsSweepPrefix a b r (j + 1) (x k + η k • d k) -
        amsSweepPrefix a b r j (x k + η k • d k)‖) atTop (𝓝 0) := by
  intro x
  have henergy_lim : Tendsto (fun k ↦ amsSweepEnergy a b r (x k + η k • d k)) atTop (𝓝 0) :=
    (isQuasiFejerMonotone_superiorizedProjectedSweep
      hΩ_ne hΩ_comp hΩ_conv (x₀ := x₀) hr hη_nn hη_sum hd hfeas).2.tendsto_atTop_zero
  have hterm_lim : ∀ j ∈ Finset.range m,
      Tendsto (fun k ↦ ‖amsSweepPrefix a b r (j + 1) (x k + η k • d k) -
        amsSweepPrefix a b r j (x k + η k • d k)‖) atTop (𝓝 0) := by
    intro j hj
    have hsq_lim : Tendsto (fun k ↦ ‖amsSweepPrefix a b r (j + 1) (x k + η k • d k) -
        amsSweepPrefix a b r j (x k + η k • d k)‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds henergy_lim
        (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      rw [amsSweepEnergy_def]
      exact Finset.single_le_sum (f := fun j ↦
        ‖amsSweepPrefix a b r (j + 1) (x k + η k • d k) -
          amsSweepPrefix a b r j (x k + η k • d k)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) hj
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  have hgen : ∀ s : Finset ℕ, (∀ j ∈ s, Tendsto (fun k ↦
      ‖amsSweepPrefix a b r (j + 1) (x k + η k • d k) -
        amsSweepPrefix a b r j (x k + η k • d k)‖) atTop (𝓝 0)) →
      Tendsto (fun k ↦ ∑ j ∈ s, ‖amsSweepPrefix a b r (j + 1) (x k + η k • d k) -
        amsSweepPrefix a b r j (x k + η k • d k)‖) atTop (𝓝 0) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      simpa using (hs a (Finset.mem_insert_self a s)).add
        (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
  exact hgen (Finset.range m) hterm_lim

/-- Asymptotic feasibility of `Optimization.superiorizedProjectedSweep` for all `r ≥ 0`:
`max (⟪a i, x k⟫_ℝ - b i) 0 → 0` for every `i : Fin m`. -/
theorem tendsto_posPart_inner_sub_superiorizedProjectedSweep (hr : 0 ≤ r)
    (hη_nn : ∀ j, 0 ≤ η j) (hη_sum : Summable η) (hd : ∀ j, ‖d j‖ ≤ 1)
    (hfeas : ∃ y ∈ Ω, ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i) (i : Fin m) :
    Tendsto (fun k ↦
      max (⟪a i, superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ k⟫_ℝ - b i) 0)
      atTop (𝓝 0) := by
  set x := superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀
  obtain ⟨y₀, hy₀_mem, hy₀⟩ := hfeas
  have hy₀_le : ∀ j, ⟪a j, y₀⟫_ℝ ≤ b j := fun j ↦ by
    linarith [hy₀ j, mul_nonneg hr (norm_nonneg (a j))]
  have hbound : ∀ k, max (⟪a i, x k⟫_ℝ - b i) 0 ≤
      ‖a i‖ * (∑ j ∈ Finset.range m,
        ‖amsSweepPrefix a b r (j + 1) (x k + η k • d k) -
          amsSweepPrefix a b r j (x k + η k • d k)‖) +
        ‖a i‖ * η k := by
    intro k
    set w := x k + η k • d k
    have hsplit : ⟪a i, x k⟫_ℝ - b i = (⟪a i, w⟫_ℝ - b i) - ⟪a i, η k • d k⟫_ℝ := by
      dsimp [w]; rw [inner_add_right]; ring
    have hpert : -⟪a i, η k • d k⟫_ℝ ≤ ‖a i‖ * η k := by
      rw [← inner_neg_right]
      refine (real_inner_le_norm (a i) (-(η k • d k))).trans ?_
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (hη_nn k)]
      linarith [mul_le_mul_of_nonneg_left (hd k) (mul_nonneg (norm_nonneg (a i)) (hη_nn k))]
    have hsweep := posPart_inner_sub_le_sum_sweep_of_le hr hy₀_le w i
    have hmax_le : max (⟪a i, x k⟫_ℝ - b i) 0 ≤ max (⟪a i, w⟫_ℝ - b i) 0 + ‖a i‖ * η k := by
      rw [hsplit]
      refine max_le ?_ (add_nonneg (le_max_right _ 0) (mul_nonneg (norm_nonneg (a i)) (hη_nn k)))
      linarith [le_max_left (⟪a i, w⟫_ℝ - b i) 0, hpert]
    linarith
  have hsum_lim := tendsto_sweep_step_sum_zero
    hΩ_ne hΩ_comp hΩ_conv (x₀ := x₀) hr hη_nn hη_sum hd ⟨y₀, hy₀_mem, hy₀⟩
  have hrhs_lim : Tendsto (fun k ↦
      ‖a i‖ * (∑ j ∈ Finset.range m,
        ‖amsSweepPrefix a b r (j + 1) (x k + η k • d k) -
          amsSweepPrefix a b r j (x k + η k • d k)‖) +
        ‖a i‖ * η k) atTop (𝓝 0) := by
    simpa using (hsum_lim.const_mul ‖a i‖).add (hη_sum.tendsto_atTop_zero.const_mul ‖a i‖)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_lim
    (fun _ ↦ le_max_right _ 0) hbound

/-- Asymptotic regularity `‖x (k + 1) - x k‖ → 0` of `Optimization.superiorizedProjectedSweep`
for all `r ≥ 0`. -/
theorem tendsto_norm_sub_superiorizedProjectedSweep (hr : 0 ≤ r)
    (hη_nn : ∀ j, 0 ≤ η j) (hη_sum : Summable η) (hd : ∀ j, ‖d j‖ ≤ 1)
    (hfeas : ∃ y ∈ Ω, ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i) :
    Tendsto (fun k ↦
      ‖superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ (k + 1) -
        superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ k‖) atTop (𝓝 0) := by
  set x := superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀
  have hbound : ∀ k, ‖x (k + 1) - x k‖ ≤
      ‖amsCyclicSweep a b r (x k + η k • d k) - x (k + 1)‖ +
        (∑ j ∈ Finset.range m,
          ‖amsSweepPrefix a b r (j + 1) (x k + η k • d k) -
            amsSweepPrefix a b r j (x k + η k • d k)‖) +
        η k := by
    intro k
    set w := x k + η k • d k
    have hsplit : x (k + 1) - x k =
        (x (k + 1) - amsCyclicSweep a b r w) + (amsCyclicSweep a b r w - w) + η k • d k := by
      dsimp [w]; abel
    have h1 : ‖x (k + 1) - amsCyclicSweep a b r w‖ = ‖amsCyclicSweep a b r w - x (k + 1)‖ :=
      norm_sub_rev _ _
    have h2 : ‖amsCyclicSweep a b r w - w‖ ≤
        ∑ j ∈ Finset.range m,
          ‖amsSweepPrefix a b r (j + 1) w - amsSweepPrefix a b r j w‖ :=
      norm_amsCyclicSweep_sub_self_le a b r w
    have h3 : ‖η k • d k‖ ≤ η k := by
      rw [norm_smul, Real.norm_of_nonneg (hη_nn k)]
      simpa using mul_le_mul_of_nonneg_left (hd k) (hη_nn k)
    calc ‖x (k + 1) - x k‖
        = ‖(x (k + 1) - amsCyclicSweep a b r w) + (amsCyclicSweep a b r w - w) + η k • d k‖ := by
          rw [hsplit]
      _ ≤ ‖(x (k + 1) - amsCyclicSweep a b r w) + (amsCyclicSweep a b r w - w)‖ +
          ‖η k • d k‖ := norm_add_le _ _
      _ ≤ (‖x (k + 1) - amsCyclicSweep a b r w‖ + ‖amsCyclicSweep a b r w - w‖) +
          ‖η k • d k‖ := add_le_add_left (norm_add_le _ _) _
      _ ≤ ‖amsCyclicSweep a b r w - x (k + 1)‖ +
          (∑ j ∈ Finset.range m,
            ‖amsSweepPrefix a b r (j + 1) w - amsSweepPrefix a b r j w‖) +
          η k := by linarith
  have hproj_lim := tendsto_proj_residual_sq_zero
    hΩ_ne hΩ_comp hΩ_conv (x₀ := x₀) hr hη_nn hη_sum hd hfeas
  have hsum_lim := tendsto_sweep_step_sum_zero
    hΩ_ne hΩ_comp hΩ_conv (x₀ := x₀) hr hη_nn hη_sum hd hfeas
  have hrhs_lim : Tendsto (fun k ↦
      ‖amsCyclicSweep a b r (x k + η k • d k) - x (k + 1)‖ +
        (∑ j ∈ Finset.range m,
          ‖amsSweepPrefix a b r (j + 1) (x k + η k • d k) -
            amsSweepPrefix a b r j (x k + η k • d k)‖) +
        η k) atTop (𝓝 0) := by
    simpa [x] using (hproj_lim.add hsum_lim).add hη_sum.tendsto_atTop_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_lim
    (fun _ ↦ norm_nonneg _) hbound

/-- Finite-time termination of half-space corrections when `0 < r`: there exists `K₀` such that
for all `k ≥ K₀`, `amsCyclicSweep a b r (x k + η k • d k) = x k + η k • d k`. -/
theorem eventually_amsCyclicSweep_eq_self (hr : 0 < r)
    (hη_nn : ∀ j, 0 ≤ η j) (hη_sum : Summable η) (hd : ∀ j, ‖d j‖ ≤ 1)
    (hfeas : ∃ y ∈ Ω, ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀,
      amsCyclicSweep a b r
        (superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ k + η k • d k) =
        superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ k + η k • d k := by
  set x := superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀
  obtain ⟨y₀, hy₀_mem, hy₀⟩ := hfeas
  have henergy_lim : Tendsto (fun k ↦ amsSweepEnergy a b r (x k + η k • d k)) atTop (𝓝 0) :=
    (isQuasiFejerMonotone_superiorizedProjectedSweep hΩ_ne hΩ_comp hΩ_conv (x₀ := x₀)
      hr.le hη_nn hη_sum hd ⟨y₀, hy₀_mem, hy₀⟩).2.tendsto_atTop_zero
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp henergy_lim).2 (r ^ 2) (sq_pos_of_pos hr))
  refine ⟨K₀, fun k hk ↦ ?_⟩
  have hle : ∀ i, ⟪a i, x k + η k • d k⟫_ℝ ≤ b i := by
    intro i
    by_contra! hgt
    have hlt := amsSweepEnergy_gt_sq_of_exists_gt hr hy₀ ⟨i, hgt⟩
    linarith [hK₀ k hk]
  exact (amsCyclicSweep_eq_self_of_forall_le r hle).1

/-- Strong Hilbert-space convergence of `Optimization.superiorizedProjectedSweep` when `0 < r` and
an `r`-interior point exists in `Ω`: `x k` converges strongly in `H` to a feasible limit
`xStar ∈ Ω` satisfying `∀ i, ⟪a i, xStar⟫_ℝ ≤ b i`. -/
theorem exists_tendsto_superiorizedProjectedSweep [CompleteSpace H] (hr : 0 < r)
    (hη_nn : ∀ j, 0 ≤ η j) (hη_sum : Summable η) (hd : ∀ j, ‖d j‖ ≤ 1)
    (hfeas : ∃ y ∈ Ω, ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i) :
    ∃ xStar : H, xStar ∈ Ω ∧ (∀ i, ⟪a i, xStar⟫_ℝ ≤ b i) ∧
      Tendsto (superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀)
        atTop (𝓝 xStar) := by
  set x := superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀
  obtain ⟨K₀, hK₀⟩ := eventually_amsCyclicSweep_eq_self
    hΩ_ne hΩ_comp hΩ_conv (x₀ := x₀) hr hη_nn hη_sum hd hfeas
  set K₁ : ℕ := max K₀ 1
  have hstep_tail : ∀ k : ℕ, dist (x (k + K₁)) (x (k + K₁ + 1)) ≤ η (k + K₁) := by
    intro k
    have hkK₀ : K₀ ≤ k + K₁ := (le_max_left K₀ 1).trans (Nat.le_add_left K₁ k)
    have hk1 : 1 ≤ k + K₁ := (le_max_right K₀ 1).trans (Nat.le_add_left K₁ k)
    have hx_mem : x (k + K₁) ∈ Ω :=
      superiorizedProjectedSweep_mem hΩ_ne hΩ_comp hΩ_conv (k + K₁) hk1
    dsimp only [x]
    rw [dist_comm, dist_eq_norm, show k + K₁ + 1 = (k + K₁) + 1 by ring,
      superiorizedProjectedSweep_succ, hK₀ (k + K₁) hkK₀]
    set xk := superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ (k + K₁)
    have hx_mem' : xk ∈ Ω := hx_mem
    have hproj : ‖GameTheory.hilbertProjection Ω hΩ_ne hΩ_comp hΩ_conv
        (xk + η (k + K₁) • d (k + K₁)) - xk‖ ≤
        ‖(xk + η (k + K₁) • d (k + K₁)) - xk‖ := by
      have hlip :=
        (GameTheory.lipschitzWith_one_hilbertProjection Ω hΩ_ne hΩ_comp hΩ_conv).dist_le_mul
          (xk + η (k + K₁) • d (k + K₁)) xk
      simpa [dist_eq_norm, GameTheory.hilbertProjection_eq_self hΩ_ne hΩ_comp hΩ_conv hx_mem']
        using hlip
    refine hproj.trans ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hη_nn (k + K₁))]
    simpa using mul_le_mul_of_nonneg_left (hd (k + K₁)) (hη_nn (k + K₁))
  have hcauchy : CauchySeq (fun k ↦ x (k + K₁)) := by
    refine cauchySeq_of_dist_le_of_summable (fun k ↦ η (k + K₁)) (fun k ↦ ?_)
      ((summable_nat_add_iff K₁).mpr hη_sum)
    rw [Nat.succ_eq_add_one, show k + 1 + K₁ = k + K₁ + 1 by ring]
    exact hstep_tail k
  obtain ⟨xStar, hxStar_tail⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxStar_lim : Tendsto x atTop (𝓝 xStar) :=
    (tendsto_add_atTop_iff_nat K₁).mp hxStar_tail
  have hxStar_mem : xStar ∈ Ω := by
    refine hΩ_comp.isClosed.mem_of_tendsto hxStar_tail (Eventually.of_forall fun k ↦ ?_)
    exact superiorizedProjectedSweep_mem hΩ_ne hΩ_comp hΩ_conv (k + K₁)
      ((le_max_right K₀ 1).trans (Nat.le_add_left K₁ k))
  have hxStar_feas : ∀ i, ⟪a i, xStar⟫_ℝ ≤ b i := by
    intro i
    have hcont : Continuous (fun z : H ↦ max (⟪a i, z⟫_ℝ - b i) 0) :=
      ((innerSL ℝ (a i)).continuous.sub continuous_const).max continuous_const
    have hlim1 : Tendsto (fun k ↦ max (⟪a i, x k⟫_ℝ - b i) 0) atTop
        (𝓝 (max (⟪a i, xStar⟫_ℝ - b i) 0)) :=
      (hcont.tendsto xStar).comp hxStar_lim
    have hlim2 := tendsto_posPart_inner_sub_superiorizedProjectedSweep
      hΩ_ne hΩ_comp hΩ_conv (x₀ := x₀) hr.le hη_nn hη_sum hd hfeas i
    have heq0 : max (⟪a i, xStar⟫_ℝ - b i) 0 = 0 := tendsto_nhds_unique hlim1 hlim2
    linarith [le_max_left (⟪a i, xStar⟫_ℝ - b i) 0]
  exact ⟨xStar, hxStar_mem, hxStar_feas, hxStar_lim⟩

/-- Eventual `ε`-feasibility and `ε`-step regularity of `Optimization.superiorizedProjectedSweep`
for all `r ≥ 0`. -/
theorem eventually_feasible_and_norm_sub_lt (hr : 0 ≤ r)
    (hη_nn : ∀ j, 0 ≤ η j) (hη_sum : Summable η) (hd : ∀ j, ‖d j‖ ≤ 1)
    (hfeas : ∃ y ∈ Ω, ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K,
      (∀ i, ⟪a i, superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ k⟫_ℝ - b i < ε) ∧
      ‖superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ (k + 1) -
        superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ k‖ < ε := by
  set x := superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀
  have hev_feas : ∀ᶠ k in atTop, ∀ i : Fin m, ⟪a i, x k⟫_ℝ - b i < ε := by
    rw [eventually_all]
    intro i
    have hlim := tendsto_posPart_inner_sub_superiorizedProjectedSweep
      hΩ_ne hΩ_comp hΩ_conv (x₀ := x₀) hr hη_nn hη_sum hd hfeas i
    filter_upwards [(tendsto_order.mp hlim).2 ε hε] with k hk
    exact (le_max_left _ 0).trans_lt hk
  have hev_step : ∀ᶠ k in atTop, ‖x (k + 1) - x k‖ < ε :=
    (tendsto_order.mp (tendsto_norm_sub_superiorizedProjectedSweep
      hΩ_ne hΩ_comp hΩ_conv (x₀ := x₀) hr hη_nn hη_sum hd hfeas)).2 ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hev_feas.and hev_step)
  exact ⟨K, hK⟩

/-- Shifted `k ≥ 1` eventual `ε`-feasibility and `ε`-step regularity `‖x k - x (k - 1)‖ < ε`
for all `r ≥ 0`. -/
theorem eventually_feasible_and_norm_sub_prev_lt (hr : 0 ≤ r)
    (hη_nn : ∀ j, 0 ≤ η j) (hη_sum : Summable η) (hd : ∀ j, ‖d j‖ ≤ 1)
    (hfeas : ∃ y ∈ Ω, ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K,
      (∀ i, ⟪a i, superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ k⟫_ℝ - b i < ε) ∧
      ‖superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ k -
        superiorizedProjectedSweep Ω hΩ_ne hΩ_comp hΩ_conv a b r η d x₀ (k - 1)‖ < ε := by
  obtain ⟨K, hK⟩ := eventually_feasible_and_norm_sub_lt
    hΩ_ne hΩ_comp hΩ_conv (x₀ := x₀) hr hη_nn hη_sum hd hfeas hε
  refine ⟨K + 1, Nat.le_add_left 1 K, fun k hk ↦ ?_⟩
  refine ⟨(hK k (by omega)).1, ?_⟩
  rcases Nat.exists_eq_add_of_le' hk with ⟨j, rfl⟩
  rw [show j + (K + 1) - 1 = j + K by omega, show j + (K + 1) = (j + K) + 1 by omega]
  exact (hK (j + K) (Nat.le_add_left K j)).2

end ConvergenceAnalysis

section BoxCorollaries

variable {n m : ℕ} {l u : Fin n → EReal}
variable {a : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ} {r : ℝ}
variable {η : ℕ → ℝ} {d : ℕ → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}

/-- Every iterate `k ≥ 1` of `Optimization.superiorizedBoxSweep` belongs to
`BoxProjection.extendedBox l u` under `BoxProjection.IsExtendedBox l u`. -/
theorem superiorizedBoxSweep_mem (h : BoxProjection.IsExtendedBox l u) (k : ℕ) (hk : 1 ≤ k) :
    superiorizedBoxSweep l u a b r η d x₀ k ∈ BoxProjection.extendedBox l u :=
  superiorizedBoxSweep_eq_superiorizedProjectedSweep h a b r η d x₀ ▸
    superiorizedProjectedSweep_mem _ _ _ k hk

/-- If `x₀ ∈ BoxProjection.extendedBox l u`, then every iterate `k : ℕ` of
`Optimization.superiorizedBoxSweep` belongs to `BoxProjection.extendedBox l u`. -/
theorem superiorizedBoxSweep_mem_of_mem (h : BoxProjection.IsExtendedBox l u)
    (hx₀ : x₀ ∈ BoxProjection.extendedBox l u) (k : ℕ) :
    superiorizedBoxSweep l u a b r η d x₀ k ∈ BoxProjection.extendedBox l u :=
  superiorizedBoxSweep_eq_superiorizedProjectedSweep h a b r η d x₀ ▸
    superiorizedProjectedSweep_mem_of_mem _ _ _ hx₀ k

/-- Uniform boundedness of `Optimization.superiorizedBoxSweep` relative to any `r`-interior point
`y ∈ BoxProjection.extendedBox l u`. -/
theorem norm_superiorizedBoxSweep_sub_le (h : BoxProjection.IsExtendedBox l u) (hr : 0 ≤ r)
    (hη_nn : ∀ j, 0 ≤ η j) (hη_sum : Summable η) (hd : ∀ j, ‖d j‖ ≤ 1)
    {y : EuclideanSpace ℝ (Fin n)} (hy_mem : y ∈ BoxProjection.extendedBox l u)
    (hy : ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i) (k : ℕ) :
    ‖superiorizedBoxSweep l u a b r η d x₀ k - y‖ ≤ ‖x₀ - y‖ + ∑' j, η j :=
  superiorizedBoxSweep_eq_superiorizedProjectedSweep h a b r η d x₀ ▸
    norm_superiorizedProjectedSweep_sub_le _ _ _ hr hη_nn hη_sum hd hy_mem hy k

/-- Quasi-Fejér monotonicity and sweep-energy summability for `Optimization.superiorizedBoxSweep`.
-/
theorem isQuasiFejerMonotone_superiorizedBoxSweep (h : BoxProjection.IsExtendedBox l u)
    (hr : 0 ≤ r) (hη_nn : ∀ j, 0 ≤ η j) (hη_sum : Summable η) (hd : ∀ j, ‖d j‖ ≤ 1)
    (hfeas : ∃ y ∈ BoxProjection.extendedBox l u, ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i) :
    IsQuasiFejerMonotone
      {y ∈ BoxProjection.extendedBox l u | ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i}
      (superiorizedBoxSweep l u a b r η d x₀) ∧
    Summable (fun k ↦
      amsSweepEnergy a b r (superiorizedBoxSweep l u a b r η d x₀ k + η k • d k)) :=
  superiorizedBoxSweep_eq_superiorizedProjectedSweep h a b r η d x₀ ▸
    isQuasiFejerMonotone_superiorizedProjectedSweep _ _ _ hr hη_nn hη_sum hd hfeas

/-- Asymptotic feasibility of `Optimization.superiorizedBoxSweep` for all `r ≥ 0`. -/
theorem tendsto_posPart_inner_sub_superiorizedBoxSweep (h : BoxProjection.IsExtendedBox l u)
    (hr : 0 ≤ r) (hη_nn : ∀ j, 0 ≤ η j) (hη_sum : Summable η) (hd : ∀ j, ‖d j‖ ≤ 1)
    (hfeas : ∃ y ∈ BoxProjection.extendedBox l u, ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i) (i : Fin m) :
    Tendsto (fun k ↦
      max (⟪a i, superiorizedBoxSweep l u a b r η d x₀ k⟫_ℝ - b i) 0) atTop (𝓝 0) :=
  superiorizedBoxSweep_eq_superiorizedProjectedSweep h a b r η d x₀ ▸
    tendsto_posPart_inner_sub_superiorizedProjectedSweep _ _ _ hr hη_nn hη_sum hd hfeas i

/-- Asymptotic regularity `‖x (k + 1) - x k‖ → 0` of `Optimization.superiorizedBoxSweep`
for all `r ≥ 0`. -/
theorem tendsto_norm_sub_superiorizedBoxSweep (h : BoxProjection.IsExtendedBox l u)
    (hr : 0 ≤ r) (hη_nn : ∀ j, 0 ≤ η j) (hη_sum : Summable η) (hd : ∀ j, ‖d j‖ ≤ 1)
    (hfeas : ∃ y ∈ BoxProjection.extendedBox l u, ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i) :
    Tendsto (fun k ↦
      ‖superiorizedBoxSweep l u a b r η d x₀ (k + 1) -
        superiorizedBoxSweep l u a b r η d x₀ k‖) atTop (𝓝 0) :=
  superiorizedBoxSweep_eq_superiorizedProjectedSweep h a b r η d x₀ ▸
    tendsto_norm_sub_superiorizedProjectedSweep _ _ _ hr hη_nn hη_sum hd hfeas

/-- Finite-time termination of half-space corrections for `Optimization.superiorizedBoxSweep`
when `0 < r`. -/
theorem eventually_amsCyclicSweep_eq_self_box (h : BoxProjection.IsExtendedBox l u)
    (hr : 0 < r) (hη_nn : ∀ j, 0 ≤ η j) (hη_sum : Summable η) (hd : ∀ j, ‖d j‖ ≤ 1)
    (hfeas : ∃ y ∈ BoxProjection.extendedBox l u, ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀,
      amsCyclicSweep a b r (superiorizedBoxSweep l u a b r η d x₀ k + η k • d k) =
        superiorizedBoxSweep l u a b r η d x₀ k + η k • d k :=
  superiorizedBoxSweep_eq_superiorizedProjectedSweep h a b r η d x₀ ▸
    eventually_amsCyclicSweep_eq_self _ _ _ hr hη_nn hη_sum hd hfeas

/-- Strong convergence of `Optimization.superiorizedBoxSweep` when `0 < r` and an `r`-interior
point exists in `BoxProjection.extendedBox l u`. -/
theorem exists_tendsto_superiorizedBoxSweep (h : BoxProjection.IsExtendedBox l u)
    (hr : 0 < r) (hη_nn : ∀ j, 0 ≤ η j) (hη_sum : Summable η) (hd : ∀ j, ‖d j‖ ≤ 1)
    (hfeas : ∃ y ∈ BoxProjection.extendedBox l u, ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      xStar ∈ BoxProjection.extendedBox l u ∧ (∀ i, ⟪a i, xStar⟫_ℝ ≤ b i) ∧
      Tendsto (superiorizedBoxSweep l u a b r η d x₀) atTop (𝓝 xStar) :=
  superiorizedBoxSweep_eq_superiorizedProjectedSweep h a b r η d x₀ ▸
    exists_tendsto_superiorizedProjectedSweep _ _ _ hr hη_nn hη_sum hd hfeas

/-- Eventual `ε`-feasibility and `ε`-step regularity of `Optimization.superiorizedBoxSweep`
for all `r ≥ 0`. -/
theorem eventually_feasible_and_norm_sub_lt_box (h : BoxProjection.IsExtendedBox l u)
    (hr : 0 ≤ r) (hη_nn : ∀ j, 0 ≤ η j) (hη_sum : Summable η) (hd : ∀ j, ‖d j‖ ≤ 1)
    (hfeas : ∃ y ∈ BoxProjection.extendedBox l u, ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K,
      (∀ i, ⟪a i, superiorizedBoxSweep l u a b r η d x₀ k⟫_ℝ - b i < ε) ∧
      ‖superiorizedBoxSweep l u a b r η d x₀ (k + 1) -
        superiorizedBoxSweep l u a b r η d x₀ k‖ < ε :=
  superiorizedBoxSweep_eq_superiorizedProjectedSweep h a b r η d x₀ ▸
    eventually_feasible_and_norm_sub_lt _ _ _ hr hη_nn hη_sum hd hfeas hε

end BoxCorollaries

end SuperiorizedProjectedSweep

/-! ### Concrete Two-Dimensional Euclidean Witnesses -/

section Witnesses

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma norm_fin2_eq_sqrt (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ = Real.sqrt (u 0 ^ 2 + u 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]

private lemma norm_fin2_eq_of_sq {u : EuclideanSpace ℝ (Fin 2)} {c : ℝ} (hc : 0 ≤ c)
    (h : u 0 ^ 2 + u 1 ^ 2 = c ^ 2) : ‖u‖ = c := by
  rw [norm_fin2_eq_sqrt, h, Real.sqrt_sq hc]

/-- Positive `EuclideanSpace ℝ (Fin 2)` witness for `Optimization.superiorizedBoxSweep`: on the
mixed extended box `[0, 4] × [0, ∞)` with two non-axis-aligned half-spaces `x₀ + x₁ ≤ 3` and
`x₀ - x₁ ≤ 1`, overshoot `r = 1 / 4`, restarted exponential step sizes `restartedExpStepSize`,
unit perturbations, and an initially infeasible starting point `(3, 2)`, the trajectory
converges strongly to a feasible point in the box. -/
theorem exists_superiorizedBoxSweep_convergent_fin2 :
    ∃ (l u : Fin 2 → EReal) (a : Fin 2 → EuclideanSpace ℝ (Fin 2)) (b : Fin 2 → ℝ) (r : ℝ)
      (η : ℕ → ℝ) (d : ℕ → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2)),
      BoxProjection.IsExtendedBox l u ∧
      0 < r ∧
      (∃ i, ⟪a i, x₀⟫_ℝ > b i) ∧
      (∀ k, 0 < η k) ∧ Summable η ∧ (∀ k, ‖d k‖ ≤ 1) ∧
      ∃ xStar : EuclideanSpace ℝ (Fin 2),
        xStar ∈ BoxProjection.extendedBox l u ∧ (∀ i, ⟪a i, xStar⟫_ℝ ≤ b i) ∧
        Tendsto (superiorizedBoxSweep l u a b r η d x₀) atTop (𝓝 xStar) := by
  let l : Fin 2 → EReal := ![(0 : EReal), (0 : EReal)]
  let u : Fin 2 → EReal := ![(4 : EReal), ⊤]
  let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 1], !₂[1, -1]]
  let b : Fin 2 → ℝ := ![3, 1]
  let r : ℝ := 1 / 4
  let η : ℕ → ℝ := restartedExpStepSize (1 / 2) (1 / 2) 3
  let d : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[0, 1]
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[3, 2]
  have hbox : BoxProjection.IsExtendedBox l u := by
    intro i
    fin_cases i
    · refine ⟨?_, EReal.coe_ne_top 0, EReal.coe_ne_bot 4⟩
      change ((0 : ℝ) : EReal) ≤ ((4 : ℝ) : EReal)
      rw [EReal.coe_le_coe_iff]; norm_num
    · exact ⟨le_top, EReal.coe_ne_top 0, top_ne_bot⟩
  have hr : 0 < r := by norm_num [r]
  have hx₀_viol : ∃ i, ⟪a i, x₀⟫_ℝ > b i := ⟨0, by rw [inner_fin2]; norm_num [a, b, x₀]⟩
  have hη_pos : ∀ k, 0 < η k := fun k ↦
    restartedExpStepSize_pos (by norm_num) (by norm_num) 3 k
  have hη_nn : ∀ k, 0 ≤ η k := fun k ↦ (hη_pos k).le
  have hη_sum : Summable η :=
    summable_restartedExpStepSize (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd : ∀ k, ‖d k‖ ≤ 1 := fun k ↦
    (norm_fin2_eq_of_sq (c := 1) (by norm_num) (by norm_num [d])).le
  have hfeas : ∃ y ∈ BoxProjection.extendedBox l u, ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i := by
    refine ⟨!₂[1, 1], ?_, ?_⟩
    · intro i; fin_cases i
      · change ((0 : ℝ) : EReal) ≤ ((1 : ℝ) : EReal) ∧ ((1 : ℝ) : EReal) ≤ ((4 : ℝ) : EReal)
        rw [EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]; norm_num
      · change ((0 : ℝ) : EReal) ≤ ((1 : ℝ) : EReal) ∧ ((1 : ℝ) : EReal) ≤ ⊤
        exact ⟨EReal.coe_le_coe_iff.mpr (by norm_num), le_top⟩
    · have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      intro i; fin_cases i
      · change ⟪a 0, (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))⟫_ℝ + r * ‖a 0‖ ≤ b 0
        have ha0 : ‖a 0‖ = Real.sqrt 2 := by rw [norm_fin2_eq_sqrt]; norm_num [a]
        have hin0 : ⟪a 0, (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 2 := by
          rw [inner_fin2]; norm_num [a]
        rw [hin0, ha0]; change 2 + (1 / 4 : ℝ) * Real.sqrt 2 ≤ 3; linarith
      · change ⟪a 1, (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))⟫_ℝ + r * ‖a 1‖ ≤ b 1
        have ha1 : ‖a 1‖ = Real.sqrt 2 := by rw [norm_fin2_eq_sqrt]; norm_num [a]
        have hin1 : ⟪a 1, (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0 := by
          rw [inner_fin2]; norm_num [a]
        rw [hin1, ha1]; change 0 + (1 / 4 : ℝ) * Real.sqrt 2 ≤ 1; linarith
  exact ⟨l, u, a, b, r, η, d, x₀, hbox, hr, hx₀_viol, hη_pos, hη_sum, hd,
    exists_tendsto_superiorizedBoxSweep hbox hr hη_nn hη_sum hd hfeas⟩

/-- Negative `EuclideanSpace ℝ (Fin 2)` witness showing that when `0 < r` and the half-space
system is feasible (`∃ y, ∀ i, ⟪a i, y⟫_ℝ ≤ b i`) yet has empty `r`-interior
(`¬ ∃ y, ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i`), `Optimization.amsCyclicSweep a b r` is neither
globally `1`-Lipschitz non-expansive nor quasi-nonexpansive with respect to feasible points. -/
theorem exists_amsCyclicSweep_not_nonexpansive_without_interior_fin2 :
    ∃ (a : Fin 2 → EuclideanSpace ℝ (Fin 2)) (b : Fin 2 → ℝ) (r : ℝ),
      0 < r ∧
      (∀ i, a i ≠ 0) ∧
      (∃ y, ∀ i, ⟪a i, y⟫_ℝ ≤ b i) ∧
      ¬ (∃ y, ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i) ∧
      ¬ LipschitzWith 1 (amsCyclicSweep a b r) ∧
      ∃ x y, (∀ i, ⟪a i, y⟫_ℝ ≤ b i) ∧
        ‖x - y‖ < ‖amsCyclicSweep a b r x - y‖ := by
  let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[-1, 0]]
  let b : Fin 2 → ℝ := ![1 / 4, 1 / 4]
  let r : ℝ := 1
  have hr : 0 < r := zero_lt_one
  have ha_ne : ∀ i, a i ≠ 0 := by
    intro i h
    fin_cases i
    · have h0 : a 0 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun v ↦ v 0) h
      norm_num [a] at h0
    · have h0 : a 1 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun v ↦ v 0) h
      norm_num [a] at h0
  have hy_feas : ∀ i, ⟪a i, (!₂[0, 0] : EuclideanSpace ℝ (Fin 2))⟫_ℝ ≤ b i := fun i ↦ by
    fin_cases i <;> · rw [inner_fin2]; norm_num [a, b]
  have hno_int : ¬ (∃ y, ∀ i, ⟪a i, y⟫_ℝ + r * ‖a i‖ ≤ b i) := by
    rintro ⟨y, hy⟩
    have h0 := hy 0; have h1 := hy 1
    rw [inner_fin2, norm_fin2_eq_sqrt] at h0 h1
    norm_num [a, b, r] at h0 h1
    linarith
  have ha0_norm : ‖a 0‖ = 1 := norm_fin2_eq_of_sq (by norm_num) (by norm_num [a])
  have ha1_norm : ‖a 1‖ = 1 := norm_fin2_eq_of_sq (by norm_num) (by norm_num [a])
  have hsweep_y : amsCyclicSweep a b r !₂[0, 0] = !₂[0, 0] :=
    (amsCyclicSweep_eq_self_of_forall_le r hy_feas).1
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 0]
  have hstep1 : amsSweepPrefix a b r 1 x = !₂[-3 / 4, 0] := by
    rw [amsSweepPrefix_succ_of_lt a b r (by omega), amsSweepPrefix_zero]
    change amsHalfSpaceStep (a 0) (b 0) r x = !₂[-3 / 4, 0]
    have hgt : ⟪a 0, x⟫_ℝ > b 0 := by rw [inner_fin2]; norm_num [a, b, x]
    have hin : ⟪a 0, x⟫_ℝ = 1 / 2 := by rw [inner_fin2]; norm_num [a, x]
    rw [amsHalfSpaceStep_of_gt hgt, hin, ha0_norm]
    ext i; fin_cases i <;> norm_num [a, b, r, x]
  have hsweep_x : amsCyclicSweep a b r x = !₂[3 / 4, 0] := by
    rw [amsCyclicSweep_def, amsSweepPrefix_succ_of_lt a b r (by omega), hstep1]
    change amsHalfSpaceStep (a 1) (b 1) r !₂[-3 / 4, 0] = !₂[3 / 4, 0]
    have hgt : ⟪a 1, (!₂[-3 / 4, 0] : EuclideanSpace ℝ (Fin 2))⟫_ℝ > b 1 := by
      rw [inner_fin2]; norm_num [a, b]
    have hin : ⟪a 1, (!₂[-3 / 4, 0] : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 3 / 4 := by
      rw [inner_fin2]; norm_num [a]
    rw [amsHalfSpaceStep_of_gt hgt, hin, ha1_norm]
    ext i; fin_cases i <;> norm_num [a, b, r]
  have hdist_xy : ‖x - !₂[0, 0]‖ = 1 / 2 :=
    norm_fin2_eq_of_sq (by norm_num) (by norm_num [x])
  have hdist_sy : ‖amsCyclicSweep a b r x - !₂[0, 0]‖ = 3 / 4 := by
    rw [hsweep_x]
    exact norm_fin2_eq_of_sq (by norm_num) (by norm_num)
  have hnot_lip : ¬ LipschitzWith 1 (amsCyclicSweep a b r) := by
    intro hlip
    have hle := hlip.dist_le_mul x !₂[0, 0]
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, hsweep_y, hdist_xy, hdist_sy] at hle
    norm_num at hle
  refine ⟨a, b, r, hr, ha_ne, ⟨!₂[0, 0], hy_feas⟩, hno_int, hnot_lip,
    x, !₂[0, 0], hy_feas, by linarith⟩

end Witnesses

end Optimization

end
