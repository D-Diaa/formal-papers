/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Probability.Martingale.Transform.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PaperLib.Probability.Martingale.Transform.Isometry

/-!
# Quadratic Variation Vanishing and Rigidity for $\eta$-Hölder Martingales ($\eta > 1/2$)

This module proves, under standard Lean axioms, that any bounded Hilbert-space martingale whose
sample paths are almost surely $\eta$-Hölder continuous for some $\eta > 1/2$ is almost surely
constant in time, and establishes canonical grid discretization, predictable quadratic-variation
truncation, and sharpness witnesses:

1. **Uniform grid discretization & Hölder quadratic variation**:
   `PaperLib.MeasureTheory.uniformGridTime`, `PaperLib.MeasureTheory.uniformGridFiltration`, and
   `PaperLib.MeasureTheory.quadraticVariation_uniformGrid_le`, bounding the $(n + 1)$-step uniform
   quadratic variation of an $\eta$-Hölder path on $[0, T]$ by
   $C^2 T^{2\eta} (n + 1)^{1 - 2\eta} \to 0$ ($\eta > 1/2$).
2. **Predictable quadratic-variation truncation & $L^2$ rigidity**:
   `PaperLib.MeasureTheory.quadVarTruncMultiplier` ($H_{k+1} = \mathbf{1}_{\{[X]_k \le R\}}$)
   yields a uniform constant a.e. bound $R + 4 B^2$ on $[H \bullet X]_n$ without integrability
   assumptions on the random Hölder constant $C(\omega)$, proving
   `PaperLib.MeasureTheory.Martingale.ae_eq_initial_of_holderOn_uniformGrid`,
   `PaperLib.MeasureTheory.Martingale.ae_eq_initial_of_holderWith`,
   `PaperLib.MeasureTheory.Martingale.ae_eq_initial_of_holderWith_at`,
   `PaperLib.MeasureTheory.Martingale.ae_forall_eq_initial_of_holderWith`, and the global
   non-negative-time corollary
   `PaperLib.MeasureTheory.Martingale.ae_forall_nonneg_eq_initial_of_holderWith`.
3. **Non-vacuity and sharpness witnesses**:
   a non-constant fair-coin martingale, a Lipschitz non-martingale, a discontinuous jump
   martingale, and exact tightness of the discretization threshold $\eta = 1/2$
   (`PaperLib.MeasureTheory.quadraticVariation_halfHolder_sharp`).

## Main definitions

* `PaperLib.MeasureTheory.uniformGridTime`: uniform $(n + 1)$-step time discretization on $[0, T]$
  clamped at $T$.
* `PaperLib.MeasureTheory.uniformGridFiltration`: discrete-time filtration sampled at
  `uniformGridTime`.
* `PaperLib.MeasureTheory.quadVarTruncMultiplier`: predictable truncation multiplier
  $H_{k+1} = \mathbf{1}_{\{[X]_k \le R\}}$.

## Main results

* `PaperLib.MeasureTheory.quadraticVariation_uniformGrid_le`,
  `PaperLib.MeasureTheory.quadraticVariation_uniformGrid_le_of_holderWith`: deterministic Hölder
  bounds on discrete uniform-grid quadratic variation.
* `PaperLib.MeasureTheory.Martingale.ae_eq_initial_of_holderOn_uniformGrid`,
  `PaperLib.MeasureTheory.Martingale.ae_eq_initial_of_holderWith`,
  `PaperLib.MeasureTheory.Martingale.ae_eq_initial_of_holderWith_at`,
  `PaperLib.MeasureTheory.Martingale.ae_forall_eq_initial_of_holderWith`,
  `PaperLib.MeasureTheory.Martingale.ae_forall_nonneg_eq_initial_of_holderWith`: vanishing and
  constancy of bounded $\eta$-Hölder martingales for $\eta > 1/2$.
* `PaperLib.MeasureTheory.exists_nontrivial_holder_martingale`,
  `PaperLib.MeasureTheory.exists_lipschitz_not_martingale_ne_initial`,
  `PaperLib.MeasureTheory.exists_bounded_martingale_not_holder_ne_initial`,
  `PaperLib.MeasureTheory.quadraticVariation_halfHolder_sharp`: non-vacuity and sharpness
  witnesses.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der
  mathematischen Wissenschaften 293, Springer, Berlin, 1999, doi:10.1007/978-3-662-06400-9.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts
  in Mathematics 113, Springer, New York, 1998, doi:10.1007/978-1-4612-0949-2.
* P. E. Protter, *Stochastic Integration and Differential Equations*, 2nd ed., Stochastic Modelling
  and Applied Probability 21, Springer, Berlin, 2005, doi:10.1007/978-3-662-10061-5.
* O. Kallenberg, *Foundations of Modern Probability*, 2nd ed., Springer, New York, 2002,
  doi:10.1007/978-1-4757-4015-8.

## Tags

martingale, quadratic variation, Hölder continuity, martingale transform, stochastic calculus
-/

public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal ProbabilityTheory

namespace PaperLib.MeasureTheory

/-! ### Uniform grid discretization and Hölder quadratic variation -/

section UniformGrid

/-- Uniform $(n + 1)$-step grid point in $[0, T]$ clamped at $T$, given by
$t_{T, n}(k) = \frac{\min(k, n + 1)}{n + 1} T$. -/
@[expose] noncomputable def uniformGridTime (T : ℝ) (hT : 0 ≤ T) (n k : ℕ) : Set.Icc (0 : ℝ) T :=
  ⟨((min k (n + 1) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * T,
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hT,
    mul_le_of_le_one_left hT
      ((div_le_one (by positivity : (0 : ℝ) < (n + 1 : ℕ))).mpr
        (by exact_mod_cast min_le_right k _))⟩

/-- Definitional expansion for `PaperLib.MeasureTheory.uniformGridTime`. -/
theorem uniformGridTime_def (T : ℝ) (hT : 0 ≤ T) (n k : ℕ) :
    (uniformGridTime T hT n k : ℝ) = ((min k (n + 1) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * T :=
  rfl

/-- At step `0`, `PaperLib.MeasureTheory.uniformGridTime` equals `0`. -/
@[simp, grind =]
theorem uniformGridTime_zero (T : ℝ) (hT : 0 ≤ T) (n : ℕ) :
    uniformGridTime T hT n 0 = ⟨0, left_mem_Icc.mpr hT⟩ := by
  ext
  simp [uniformGridTime_def]

/-- For `n + 1 ≤ k`, `PaperLib.MeasureTheory.uniformGridTime` equals `T`. -/
@[simp, grind =]
theorem uniformGridTime_of_ge (T : ℝ) (hT : 0 ≤ T) {n k : ℕ} (hk : n + 1 ≤ k) :
    uniformGridTime T hT n k = ⟨T, right_mem_Icc.mpr hT⟩ := by
  ext
  have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [uniformGridTime_def, min_eq_right hk, div_self hpos, one_mul]

/-- Monotonicity of `PaperLib.MeasureTheory.uniformGridTime` in the step index `k`. -/
theorem monotone_uniformGridTime (T : ℝ) (hT : 0 ≤ T) (n : ℕ) :
    Monotone (uniformGridTime T hT n) := by
  intro i j hij
  change (uniformGridTime T hT n i : ℝ) ≤ (uniformGridTime T hT n j : ℝ)
  simp only [uniformGridTime_def]
  gcongr

/-- Exact step size `T / (n + 1)` on active grid intervals `k ≤ n`. -/
theorem uniformGridTime_succ_sub (T : ℝ) (hT : 0 ≤ T) {n k : ℕ} (hk : k ≤ n) :
    (uniformGridTime T hT n (k + 1) : ℝ) - (uniformGridTime T hT n k : ℝ) =
      T / ((n + 1 : ℕ) : ℝ) := by
  have hk1 : k + 1 ≤ n + 1 := Nat.succ_le_succ hk
  have hk0 : k ≤ n + 1 := Nat.le_succ_of_le hk
  rw [uniformGridTime_def, uniformGridTime_def, min_eq_left hk1, min_eq_left hk0,
    Nat.cast_add, Nat.cast_one]
  ring

/-- Upper bound `T / (n + 1)` on the metric distance between consecutive grid times. -/
theorem dist_uniformGridTime_succ_le (T : ℝ) (hT : 0 ≤ T) (n k : ℕ) :
    dist (uniformGridTime T hT n (k + 1)) (uniformGridTime T hT n k) ≤
      T / ((n + 1 : ℕ) : ℝ) := by
  have hle : (uniformGridTime T hT n k : ℝ) ≤ (uniformGridTime T hT n (k + 1) : ℝ) :=
    monotone_uniformGridTime T hT n (Nat.le_succ k)
  rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
  by_cases hk : k ≤ n
  · rw [uniformGridTime_succ_sub T hT hk]
  · have hge : n + 1 ≤ k := Nat.lt_of_not_ge hk
    rw [uniformGridTime_of_ge T hT (Nat.le_succ_of_le hge), uniformGridTime_of_ge T hT hge,
      sub_self]
    positivity

/-- Uniform $(n + 1)$-step sampled discrete filtration obtained by evaluating a continuous-time
filtration `ℱ` on `Set.Icc (0 : ℝ) T` at `PaperLib.MeasureTheory.uniformGridTime`. -/
@[expose] noncomputable def uniformGridFiltration {Ω : Type*} {m0 : MeasurableSpace Ω}
    {T : ℝ} (hT : 0 ≤ T) (ℱ : Filtration (Set.Icc (0 : ℝ) T) m0) (n : ℕ) :
    Filtration ℕ m0 where
  seq k := ℱ (uniformGridTime T hT n k)
  mono' _ _ hij := ℱ.mono (monotone_uniformGridTime T hT n hij)
  le' k := ℱ.le (uniformGridTime T hT n k)

/-- Definitional expansion for `PaperLib.MeasureTheory.uniformGridFiltration`. -/
theorem uniformGridFiltration_def {Ω : Type*} {m0 : MeasurableSpace Ω}
    {T : ℝ} (hT : 0 ≤ T) (ℱ : Filtration (Set.Icc (0 : ℝ) T) m0) (n : ℕ) :
    (uniformGridFiltration hT ℱ n).seq = fun k ↦ ℱ (uniformGridTime T hT n k) :=
  rfl

/-- Evaluation of `PaperLib.MeasureTheory.uniformGridFiltration` at step `k`. -/
@[simp, grind =]
theorem uniformGridFiltration_apply {Ω : Type*} {m0 : MeasurableSpace Ω}
    {T : ℝ} (hT : 0 ≤ T) (ℱ : Filtration (Set.Icc (0 : ℝ) T) m0) (n k : ℕ) :
    uniformGridFiltration hT ℱ n k = ℱ (uniformGridTime T hT n k) :=
  rfl

/-- Sampling a continuous-time martingale along `PaperLib.MeasureTheory.uniformGridTime` yields
a discrete-time martingale with respect to `PaperLib.MeasureTheory.uniformGridFiltration`. -/
theorem martingale_uniformGridSample {Ω E : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} (hT : 0 ≤ T)
    {ℱ : Filtration (Set.Icc (0 : ℝ) T) m0} {M : Set.Icc (0 : ℝ) T → Ω → E}
    (hM : Martingale M ℱ P) (n : ℕ) :
    Martingale (fun k ω ↦ M (uniformGridTime T hT n k) ω)
      (uniformGridFiltration hT ℱ n) P :=
  ⟨fun k ↦ hM.stronglyMeasurable (uniformGridTime T hT n k),
    fun _ _ hij ↦ hM.condExp_ae_eq (monotone_uniformGridTime T hT n hij)⟩

/-- Deterministic bound on the optional quadratic variation of a path discretized along
`PaperLib.MeasureTheory.uniformGridTime` whenever step norms satisfy an $\eta$-Hölder bound:
$[u_{\mathrm{grid}}]_{n+1} \le C^2 T^{2\eta} (n + 1)^{1 - 2\eta}$. -/
theorem quadraticVariation_uniformGrid_le {E : Type*} [SeminormedAddCommGroup E]
    {T : ℝ} (hT : 0 ≤ T) (C η : ℝ≥0) (n : ℕ) (u : Set.Icc (0 : ℝ) T → E)
    (hstep : ∀ k ≤ n, ‖u (uniformGridTime T hT n (k + 1)) - u (uniformGridTime T hT n k)‖ ≤
      (C : ℝ) * (T / ((n + 1 : ℕ) : ℝ)) ^ (η : ℝ)) :
    ∑ k ∈ Finset.range (n + 1),
        ‖u (uniformGridTime T hT n (k + 1)) - u (uniformGridTime T hT n k)‖ ^ 2 ≤
      (C : ℝ) ^ 2 * T ^ (2 * (η : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (1 - 2 * (η : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ‖u (uniformGridTime T hT n (k + 1)) - u (uniformGridTime T hT n k)‖ ^ 2 ≤
        ((C : ℝ) * (T / ((n + 1 : ℕ) : ℝ)) ^ (η : ℝ)) ^ 2 := fun k hk ↦ by
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact pow_le_pow_left₀ (norm_nonneg _) (hstep k hk_le) 2
  calc ∑ k ∈ Finset.range (n + 1),
          ‖u (uniformGridTime T hT n (k + 1)) - u (uniformGridTime T hT n k)‖ ^ 2
      ≤ ∑ _k ∈ Finset.range (n + 1),
          ((C : ℝ) * (T / ((n + 1 : ℕ) : ℝ)) ^ (η : ℝ)) ^ 2 :=
        Finset.sum_le_sum hterm
    _ = ((n + 1 : ℕ) : ℝ) * ((C : ℝ) * (T / ((n + 1 : ℕ) : ℝ)) ^ (η : ℝ)) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (C : ℝ) ^ 2 * T ^ (2 * (η : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (1 - 2 * (η : ℝ)) := by
        rw [mul_pow, Real.div_rpow hT hn_pos.le, div_pow,
          ← Real.rpow_natCast (T ^ (η : ℝ)) 2, ← Real.rpow_mul hT,
          ← Real.rpow_natCast (((n + 1 : ℕ) : ℝ) ^ (η : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
          Nat.cast_ofNat, mul_comm (η : ℝ) 2]
        have hrhs : ((n + 1 : ℕ) : ℝ) ^ (1 - 2 * (η : ℝ)) =
            ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (2 * (η : ℝ)) := by
          rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one, Real.rpow_neg hn_pos.le,
            div_eq_mul_inv]
        rw [hrhs]
        ring

/-- Deterministic uniform-grid quadratic variation bound for any global $\eta$-Hölder path
`u : Set.Icc (0 : ℝ) T → E`. -/
theorem quadraticVariation_uniformGrid_le_of_holderWith {E : Type*} [SeminormedAddCommGroup E]
    {T : ℝ} (hT : 0 ≤ T) {C η : ℝ≥0} {u : Set.Icc (0 : ℝ) T → E}
    (hu : HolderWith C η u) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        ‖u (uniformGridTime T hT n (k + 1)) - u (uniformGridTime T hT n k)‖ ^ 2 ≤
      (C : ℝ) ^ 2 * T ^ (2 * (η : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (1 - 2 * (η : ℝ)) := by
  refine quadraticVariation_uniformGrid_le hT C η n u fun k _ ↦ ?_
  calc ‖u (uniformGridTime T hT n (k + 1)) - u (uniformGridTime T hT n k)‖
      = dist (u (uniformGridTime T hT n (k + 1))) (u (uniformGridTime T hT n k)) :=
        (dist_eq_norm _ _).symm
    _ ≤ (C : ℝ) * dist (uniformGridTime T hT n (k + 1)) (uniformGridTime T hT n k) ^ (η : ℝ) :=
        hu.dist_le _ _
    _ ≤ (C : ℝ) * (T / ((n + 1 : ℕ) : ℝ)) ^ (η : ℝ) := by
        gcongr
        exact dist_uniformGridTime_succ_le T hT n k

private lemma tendsto_holder_qv_bound_zero (T : ℝ) (C : ℝ) {η : ℝ} (hη : (1 / 2 : ℝ) < η) :
    Tendsto (fun n : ℕ ↦ C ^ 2 * T ^ (2 * η) * ((n + 1 : ℕ) : ℝ) ^ (1 - 2 * η))
      atTop (𝓝 0) := by
  have hneg : 0 < 2 * η - 1 := by linarith
  have hrpow : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(2 * η - 1))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hneg).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hrpow' : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (1 - 2 * η)) atTop (𝓝 0) := by
    simpa only [neg_sub] using hrpow
  simpa only [mul_zero] using hrpow'.const_mul (C ^ 2 * T ^ (2 * η))

end UniformGrid

/-! ### Predictable quadratic-variation truncation and $L^2$ rigidity -/

section TruncationAndRigidity

private lemma holderWith_of_dist_le {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {C r : ℝ≥0} {f : X → Y}
    (h : ∀ x y : X, dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (r : ℝ)) :
    HolderWith C r f := fun x y ↦ by
  rw [edist_dist, edist_dist]
  calc ENNReal.ofReal (dist (f x) (f y))
      ≤ ENNReal.ofReal ((C : ℝ) * dist x y ^ (r : ℝ)) := ENNReal.ofReal_le_ofReal (h x y)
    _ = ENNReal.ofReal (C : ℝ) * ENNReal.ofReal (dist x y ^ (r : ℝ)) :=
        ENNReal.ofReal_mul C.coe_nonneg
    _ = (C : ℝ≥0∞) * ENNReal.ofReal (dist x y) ^ (r : ℝ) := by
        rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg]

/-- Predictable truncation multiplier $H_{k+1}(\omega) = \mathbf{1}_{\{[X]_k(\omega) \le R\}}$
associated with a discrete-time process $X$ and threshold $R \in \mathbb{R}$. -/
@[expose] noncomputable def quadVarTruncMultiplier {Ω E : Type*} [SeminormedAddCommGroup E]
    (X : ℕ → Ω → E) (R : ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | k + 1, ω => if quadraticVariation X k ω ≤ R then 1 else 0

/-- Definitional expansion of `PaperLib.MeasureTheory.quadVarTruncMultiplier`. -/
theorem quadVarTruncMultiplier_def {Ω E : Type*} [SeminormedAddCommGroup E]
    (X : ℕ → Ω → E) (R : ℝ) (n : ℕ) (ω : Ω) :
    quadVarTruncMultiplier X R n ω =
      match n with
      | 0 => 0
      | k + 1 => if quadraticVariation X k ω ≤ R then 1 else 0 := by
  cases n <;> rfl

/-- At index `0`, `PaperLib.MeasureTheory.quadVarTruncMultiplier` vanishes identically. -/
@[simp, grind =]
theorem quadVarTruncMultiplier_zero {Ω E : Type*} [SeminormedAddCommGroup E]
    (X : ℕ → Ω → E) (R : ℝ) (ω : Ω) :
    quadVarTruncMultiplier X R 0 ω = 0 :=
  rfl

/-- At successor index `k + 1`, `PaperLib.MeasureTheory.quadVarTruncMultiplier` equals `1` if
`[X]_k(ω) ≤ R` and `0` otherwise. -/
@[simp, grind =]
theorem quadVarTruncMultiplier_succ {Ω E : Type*} [SeminormedAddCommGroup E]
    (X : ℕ → Ω → E) (R : ℝ) (k : ℕ) (ω : Ω) :
    quadVarTruncMultiplier X R (k + 1) ω = if quadraticVariation X k ω ≤ R then 1 else 0 :=
  rfl

/-- Pointwise bound `|H_n(ω)| ≤ 1` for `PaperLib.MeasureTheory.quadVarTruncMultiplier`. -/
theorem quadVarTruncMultiplier_abs_le_one {Ω E : Type*} [SeminormedAddCommGroup E]
    (X : ℕ → Ω → E) (R : ℝ) (n : ℕ) (ω : Ω) :
    |quadVarTruncMultiplier X R n ω| ≤ 1 := by
  cases n with
  | zero => simp
  | succ k => rw [quadVarTruncMultiplier_succ]; split_ifs <;> norm_num

/-- Predictability of `PaperLib.MeasureTheory.quadVarTruncMultiplier`: for a strongly adapted
process `X`, the multiplier at step `k + 1` is `ℱ k`-strongly measurable. -/
theorem stronglyMeasurable_quadVarTruncMultiplier_succ {Ω E : Type*}
    {m0 : MeasurableSpace Ω} [SeminormedAddCommGroup E] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → E} (hX : StronglyAdapted ℱ X) (R : ℝ) (k : ℕ) :
    StronglyMeasurable[ℱ k] (quadVarTruncMultiplier X R (k + 1)) := by
  have hqv : Measurable[ℱ k] (quadraticVariation X k) :=
    (hX.quadraticVariation k).measurable
  have hset : MeasurableSet[ℱ k] {ω | quadraticVariation X k ω ≤ R} :=
    measurableSet_le hqv measurable_const
  have heq : quadVarTruncMultiplier X R (k + 1) =
      fun ω ↦ if quadraticVariation X k ω ≤ R then 1 else 0 :=
    funext fun ω ↦ quadVarTruncMultiplier_succ X R k ω
  rw [heq]
  exact StronglyMeasurable.ite hset stronglyMeasurable_const stronglyMeasurable_const

/-- Pathwise bounds for the martingale transform by
`PaperLib.MeasureTheory.quadVarTruncMultiplier`: on paths bounded by `B`, the truncated transform
agrees with `X m - X 0` whenever `[X]_m ≤ R`, has quadratic variation bounded by
`min (R + 4 * B ^ 2) [X]_m`, and equals `X k - X 0` for some stopping index `k ≤ m`. -/
theorem martingaleTransform_quadVarTrunc_bounds {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : ℕ → Ω → E) {R B : ℝ} (hR : 0 ≤ R) (ω : Ω) :
    ∀ m : ℕ, (∀ k ≤ m, ‖X k ω‖ ≤ B) →
      (quadraticVariation X m ω ≤ R →
        martingaleTransform (quadVarTruncMultiplier X R) X m ω = X m ω - X 0 ω ∧
        quadraticVariation (martingaleTransform (quadVarTruncMultiplier X R) X) m ω =
          quadraticVariation X m ω) ∧
      quadraticVariation (martingaleTransform (quadVarTruncMultiplier X R) X) m ω ≤
        min (R + 4 * B ^ 2) (quadraticVariation X m ω) ∧
      ∃ k ≤ m, martingaleTransform (quadVarTruncMultiplier X R) X m ω = X k ω - X 0 ω := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun _ ↦ ⟨by simp, by simp⟩, ?_, 0, le_rfl, by simp⟩
    simp only [quadraticVariation_zero]
    exact le_min (add_nonneg hR (mul_nonneg (by norm_num) (sq_nonneg _))) le_rfl
  | succ m ih =>
    intro hB
    obtain ⟨h_eq, h_qv, k0, hk0, h_rep⟩ := ih fun k hk ↦ hB k (Nat.le_succ_of_le hk)
    have hinc_le : ‖X (m + 1) ω - X m ω‖ ^ 2 ≤ 4 * B ^ 2 := by
      have h1 : ‖X (m + 1) ω - X m ω‖ ≤ 2 * B :=
        (norm_sub_le _ _).trans (by linarith [hB (m + 1) le_rfl, hB m (Nat.le_succ m)])
      calc ‖X (m + 1) ω - X m ω‖ ^ 2 ≤ (2 * B) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = 4 * B ^ 2 := by ring
    by_cases hqm : quadraticVariation X m ω ≤ R
    · obtain ⟨h_tf, h_qtf⟩ := h_eq hqm
      have hmult : quadVarTruncMultiplier X R (m + 1) ω = 1 := by simp [hqm]
      have htf_succ : martingaleTransform (quadVarTruncMultiplier X R) X (m + 1) ω =
          X (m + 1) ω - X 0 ω := by
        rw [martingaleTransform_succ, h_tf, hmult, one_smul]
        abel
      have hqv_succ :
          quadraticVariation (martingaleTransform (quadVarTruncMultiplier X R) X) (m + 1) ω =
            quadraticVariation X (m + 1) ω := by
        rw [quadraticVariation_succ, martingaleTransform_sub_prev, hmult, one_smul, h_qtf,
          quadraticVariation_succ]
      refine ⟨fun _ ↦ ⟨htf_succ, hqv_succ⟩, le_min ?_ hqv_succ.le, m + 1, le_rfl, htf_succ⟩
      rw [hqv_succ, quadraticVariation_succ]
      exact add_le_add hqm hinc_le
    · have hgt : R < quadraticVariation X m ω := lt_of_not_ge hqm
      have hgt1 : ¬ quadraticVariation X (m + 1) ω ≤ R := by
        rw [quadraticVariation_succ]
        exact not_le.mpr (lt_of_lt_of_le hgt (le_add_of_nonneg_right (sq_nonneg _)))
      have hmult : quadVarTruncMultiplier X R (m + 1) ω = 0 := by simp [hqm]
      have htf_succ : martingaleTransform (quadVarTruncMultiplier X R) X (m + 1) ω =
          martingaleTransform (quadVarTruncMultiplier X R) X m ω := by
        rw [martingaleTransform_succ, hmult, zero_smul, add_zero]
      have hqv_succ :
          quadraticVariation (martingaleTransform (quadVarTruncMultiplier X R) X) (m + 1) ω =
            quadraticVariation (martingaleTransform (quadVarTruncMultiplier X R) X) m ω := by
        rw [quadraticVariation_succ, martingaleTransform_sub_prev, hmult, zero_smul, norm_zero,
          zero_pow two_ne_zero, add_zero]
      refine ⟨fun hle ↦ absurd hle hgt1, ?_, k0, Nat.le_succ_of_le hk0, htf_succ.trans h_rep⟩
      rw [hqv_succ]
      exact le_min (h_qv.trans (min_le_left _ _))
        ((h_qv.trans (min_le_right _ _)).trans
          (monotone_quadraticVariation X ω (Nat.le_succ m)))

private lemma memLp_two_quadVarTrunc_step {Ω E : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} (hT : 0 ≤ T)
    {ℱ : Filtration (Set.Icc (0 : ℝ) T) m0} {M : Set.Icc (0 : ℝ) T → Ω → E}
    (hM : Martingale M ℱ P) {B : ℝ}
    (hB : ∀ t : Set.Icc (0 : ℝ) T, ∀ᵐ ω ∂P, ‖M t ω‖ ≤ B) (n k : ℕ) :
    MemLp (fun ω ↦
      quadVarTruncMultiplier (fun j ω' ↦ M (uniformGridTime T hT n j) ω') 1 (k + 1) ω •
        (M (uniformGridTime T hT n (k + 1)) ω - M (uniformGridTime T hT n k) ω)) 2 P := by
  let X : ℕ → Ω → E := fun j ω ↦ M (uniformGridTime T hT n j) ω
  have hX_mg := martingale_uniformGridSample hT hM n
  have hH_meas := stronglyMeasurable_quadVarTruncMultiplier_succ hX_mg.stronglyAdapted 1 k
  have hsm : StronglyMeasurable
      (fun ω ↦ quadVarTruncMultiplier X 1 (k + 1) ω • (X (k + 1) ω - X k ω)) :=
    (hH_meas.mono ((uniformGridFiltration hT ℱ n).le k)).smul
      (((hX_mg.stronglyMeasurable (k + 1)).mono ((uniformGridFiltration hT ℱ n).le (k + 1))).sub
        ((hX_mg.stronglyMeasurable k).mono ((uniformGridFiltration hT ℱ n).le k)))
  refine MemLp.of_bound hsm.aestronglyMeasurable (2 * max B 0) ?_
  filter_upwards [hB (uniformGridTime T hT n (k + 1)), hB (uniformGridTime T hT n k)]
    with ω h1 h2
  calc ‖quadVarTruncMultiplier X 1 (k + 1) ω • (X (k + 1) ω - X k ω)‖
      = |quadVarTruncMultiplier X 1 (k + 1) ω| * ‖X (k + 1) ω - X k ω‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * (‖X (k + 1) ω‖ + ‖X k ω‖) :=
        mul_le_mul (quadVarTruncMultiplier_abs_le_one _ _ _ _) (norm_sub_le _ _)
          (norm_nonneg _) zero_le_one
    _ ≤ 2 * max B 0 := by linarith [le_max_left B 0]

private lemma integral_norm_quadVarTrunc_sq_eq_qv {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T) {ℱ : Filtration (Set.Icc (0 : ℝ) T) m0}
    {M : Set.Icc (0 : ℝ) T → Ω → E} (hM : Martingale M ℱ P) {B : ℝ}
    (hB : ∀ t : Set.Icc (0 : ℝ) T, ∀ᵐ ω ∂P, ‖M t ω‖ ≤ B) (n : ℕ) :
    ∫ ω, ‖martingaleTransform
        (quadVarTruncMultiplier (fun j ω' ↦ M (uniformGridTime T hT n j) ω') 1)
        (fun j ω' ↦ M (uniformGridTime T hT n j) ω') (n + 1) ω‖ ^ 2 ∂P =
      ∫ ω, quadraticVariation
        (martingaleTransform
          (quadVarTruncMultiplier (fun j ω' ↦ M (uniformGridTime T hT n j) ω') 1)
          (fun j ω' ↦ M (uniformGridTime T hT n j) ω')) (n + 1) ω ∂P := by
  let X : ℕ → Ω → E := fun j ω ↦ M (uniformGridTime T hT n j) ω
  let H : ℕ → Ω → ℝ := quadVarTruncMultiplier X 1
  have hX_mg := martingale_uniformGridSample hT hM n
  have hH_meas : ∀ k, StronglyMeasurable[uniformGridFiltration hT ℱ n k] (H (k + 1)) :=
    fun k ↦ stronglyMeasurable_quadVarTruncMultiplier_succ hX_mg.stronglyAdapted 1 k
  have hHL2 : ∀ k, MemLp (fun ω ↦ H (k + 1) ω • (X (k + 1) ω - X k ω)) 2 P :=
    memLp_two_quadVarTrunc_step hT hM hB n
  have h1 := (hX_mg.integral_norm_martingaleTransform_sq_eq hH_meas hHL2 (n + 1)).1
  have hsum : (fun ω ↦ quadraticVariation (martingaleTransform H X) (n + 1) ω) =
      fun ω ↦ ∑ k ∈ Finset.range (n + 1), H (k + 1) ω ^ 2 * ‖X (k + 1) ω - X k ω‖ ^ 2 := by
    ext ω
    exact quadraticVariation_martingaleTransform H X (n + 1) ω
  have hint : ∀ k ∈ Finset.range (n + 1),
      Integrable (fun ω ↦ H (k + 1) ω ^ 2 * ‖X (k + 1) ω - X k ω‖ ^ 2) P := fun k _ ↦ by
    have hpt : (fun ω ↦ H (k + 1) ω ^ 2 * ‖X (k + 1) ω - X k ω‖ ^ 2) =
        fun ω ↦ ‖H (k + 1) ω • (X (k + 1) ω - X k ω)‖ ^ 2 := by
      ext ω
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hpt]
    exact (hHL2 k).integrable_norm_pow (by norm_num)
  rw [h1, hsum, integral_finsetSum _ hint]

private lemma tendsto_integral_qv_quadVarTrunc_zero {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} (hT : 0 ≤ T)
    {ℱ : Filtration (Set.Icc (0 : ℝ) T) m0} {M : Set.Icc (0 : ℝ) T → Ω → E}
    (hM : Martingale M ℱ P) {η : ℝ≥0} (hη : (1 / 2 : ℝ) < (η : ℝ)) {B : ℝ}
    (hB_ae : ∀ n, ∀ᵐ ω ∂P, ∀ k ≤ n + 1, ‖M (uniformGridTime T hT n k) ω‖ ≤ B)
    (hB_all : ∀ᵐ ω ∂P, ∀ n k, k ≤ n + 1 → ‖M (uniformGridTime T hT n k) ω‖ ≤ B)
    (hgrid : ∀ᵐ ω ∂P, ∃ C : ℝ≥0, ∀ n k : ℕ, k ≤ n →
      ‖M (uniformGridTime T hT n (k + 1)) ω - M (uniformGridTime T hT n k) ω‖ ≤
        (C : ℝ) * (T / ((n + 1 : ℕ) : ℝ)) ^ (η : ℝ)) :
    Tendsto (fun n ↦ ∫ ω, quadraticVariation
      (martingaleTransform
        (quadVarTruncMultiplier (fun j ω' ↦ M (uniformGridTime T hT n j) ω') 1)
        (fun j ω' ↦ M (uniformGridTime T hT n j) ω')) (n + 1) ω ∂P) atTop (𝓝 0) := by
  let X : ℕ → ℕ → Ω → E := fun n k ω ↦ M (uniformGridTime T hT n k) ω
  let H : ℕ → ℕ → Ω → ℝ := fun n ↦ quadVarTruncMultiplier (X n) 1
  rw [show (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂P from (integral_zero _ _).symm]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1 + 4 * B ^ 2) ?_
    (integrable_const _) ?_ ?_
  · intro n
    have hX_mg := martingale_uniformGridSample hT hM n
    have hH_meas : ∀ k, StronglyMeasurable[uniformGridFiltration hT ℱ n k] (H n (k + 1)) :=
      fun k ↦ stronglyMeasurable_quadVarTruncMultiplier_succ hX_mg.stronglyAdapted 1 k
    have hadp := (hX_mg.stronglyAdapted.martingaleTransform hH_meas).quadraticVariation
    exact ((hadp (n + 1)).mono ((uniformGridFiltration hT ℱ n).le (n + 1))).aestronglyMeasurable
  · intro n
    filter_upwards [hB_ae n] with ω hω
    obtain ⟨_, hqv_le, _⟩ := martingaleTransform_quadVarTrunc_bounds (X n) zero_le_one ω (n + 1) hω
    rw [Real.norm_eq_abs, abs_of_nonneg (quadraticVariation_nonneg _ _ _)]
    exact hqv_le.trans (min_le_left _ _)
  · filter_upwards [hB_all, hgrid] with ω hBω ⟨C, hC⟩
    have hdecay := tendsto_holder_qv_bound_zero T C hη
    refine squeeze_zero (fun n ↦ quadraticVariation_nonneg _ _ _) (fun n ↦ ?_) hdecay
    obtain ⟨_, hqv_le, _⟩ :=
      martingaleTransform_quadVarTrunc_bounds (X n) zero_le_one ω (n + 1) (hBω n)
    refine (hqv_le.trans (min_le_right _ _)).trans ?_
    simpa only [quadraticVariation_def, X] using
      quadraticVariation_uniformGrid_le hT C η n (fun t ↦ M t ω) (hC n)

private lemma tendsto_integral_norm_quadVarTrunc_sq {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} (hT : 0 ≤ T)
    {ℱ : Filtration (Set.Icc (0 : ℝ) T) m0} {M : Set.Icc (0 : ℝ) T → Ω → E}
    (hM : Martingale M ℱ P) {η : ℝ≥0} (hη : (1 / 2 : ℝ) < (η : ℝ)) {B : ℝ}
    (hB : ∀ t : Set.Icc (0 : ℝ) T, ∀ᵐ ω ∂P, ‖M t ω‖ ≤ B)
    (hB_ae : ∀ n, ∀ᵐ ω ∂P, ∀ k ≤ n + 1, ‖M (uniformGridTime T hT n k) ω‖ ≤ B)
    (hB_all : ∀ᵐ ω ∂P, ∀ n k, k ≤ n + 1 → ‖M (uniformGridTime T hT n k) ω‖ ≤ B)
    (hgrid : ∀ᵐ ω ∂P, ∃ C : ℝ≥0, ∀ n k : ℕ, k ≤ n →
      ‖M (uniformGridTime T hT n (k + 1)) ω - M (uniformGridTime T hT n k) ω‖ ≤
        (C : ℝ) * (T / ((n + 1 : ℕ) : ℝ)) ^ (η : ℝ)) :
    Tendsto (fun n ↦ ∫ ω, ‖martingaleTransform
      (quadVarTruncMultiplier (fun j ω' ↦ M (uniformGridTime T hT n j) ω') 1)
      (fun j ω' ↦ M (uniformGridTime T hT n j) ω') (n + 1) ω‖ ^ 2 ∂P)
      atTop (𝓝 (∫ ω, ‖M ⟨T, right_mem_Icc.mpr hT⟩ ω - M ⟨0, left_mem_Icc.mpr hT⟩ ω‖ ^ 2 ∂P)) := by
  let X : ℕ → ℕ → Ω → E := fun n k ω ↦ M (uniformGridTime T hT n k) ω
  let H : ℕ → ℕ → Ω → ℝ := fun n ↦ quadVarTruncMultiplier (X n) 1
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 4 * (max B 0) ^ 2) ?_
    (integrable_const _) ?_ ?_
  · intro n
    have hL2 : MemLp (martingaleTransform (H n) (X n) (n + 1)) 2 P :=
      Martingale.memLp_two_martingaleTransform (memLp_two_quadVarTrunc_step hT hM hB n) (n + 1)
    exact (hL2.integrable_norm_pow (by norm_num)).aestronglyMeasurable
  · intro n
    filter_upwards [hB_ae n] with ω hω
    obtain ⟨_, _, k, hk, hrep⟩ :=
      martingaleTransform_quadVarTrunc_bounds (X n) zero_le_one ω (n + 1) hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hrep]
    have h1 : ‖X n k ω - X n 0 ω‖ ≤ 2 * max B 0 := by
      calc ‖X n k ω - X n 0 ω‖ ≤ ‖X n k ω‖ + ‖X n 0 ω‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hω k hk) (hω 0 (Nat.zero_le _))
        _ ≤ 2 * max B 0 := by linarith [le_max_left B 0]
    calc ‖X n k ω - X n 0 ω‖ ^ 2 ≤ (2 * max B 0) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = 4 * (max B 0) ^ 2 := by ring
  · filter_upwards [hB_all, hgrid] with ω hBω ⟨C, hC⟩
    have hdecay := tendsto_holder_qv_bound_zero T C hη
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hdecay).2 1 zero_lt_one)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hqv_le : quadraticVariation (X n) (n + 1) ω ≤ 1 := by
      refine le_trans ?_ (hN n hn).le
      simpa only [quadraticVariation_def, X] using
        quadraticVariation_uniformGrid_le hT C η n (fun t ↦ M t ω) (hC n)
    obtain ⟨h_eq, _⟩ :=
      (martingaleTransform_quadVarTrunc_bounds (X n) zero_le_one ω (n + 1) (hBω n)).1 hqv_le
    dsimp only [H]
    rw [h_eq]
    simp only [X, uniformGridTime_of_ge T hT le_rfl, uniformGridTime_zero]

/-- **Rigidity of bounded continuous-time martingales with $\eta$-Hölder uniform-grid increments
($\eta > 1/2$)**: if $M : [0, T] \to \Omega \to E$ is a Hilbert-space martingale bounded
a.e. uniformly in time and satisfying a pathwise a.e. $\eta$-Hölder increment bound on the
uniform grids `PaperLib.MeasureTheory.uniformGridTime` for some $\eta > 1/2$, then $M_T = M_0$
almost surely. -/
theorem Martingale.ae_eq_initial_of_holderOn_uniformGrid {Ω E : Type*}
    {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T) {ℱ : Filtration (Set.Icc (0 : ℝ) T) m0}
    {M : Set.Icc (0 : ℝ) T → Ω → E} (hM : Martingale M ℱ P)
    {η : ℝ≥0} (hη : (1 / 2 : ℝ) < (η : ℝ))
    (hB : ∃ B : ℝ, ∀ t : Set.Icc (0 : ℝ) T, ∀ᵐ ω ∂P, ‖M t ω‖ ≤ B)
    (hgrid : ∀ᵐ ω ∂P, ∃ C : ℝ≥0, ∀ n k : ℕ, k ≤ n →
      ‖M (uniformGridTime T hT n (k + 1)) ω - M (uniformGridTime T hT n k) ω‖ ≤
        (C : ℝ) * (T / ((n + 1 : ℕ) : ℝ)) ^ (η : ℝ)) :
    M ⟨T, right_mem_Icc.mpr hT⟩ =ᵐ[P] M ⟨0, left_mem_Icc.mpr hT⟩ := by
  obtain ⟨B, hB⟩ := hB
  -- Step 1: upgrade pointwise a.e. uniform bounds to countable grid-simultaneous a.e. bounds.
  have hB_ae : ∀ n, ∀ᵐ ω ∂P, ∀ k ≤ n + 1, ‖M (uniformGridTime T hT n k) ω‖ ≤ B := fun n ↦ by
    have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range (n + 2), ‖M (uniformGridTime T hT n k) ω‖ ≤ B :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ hB (uniformGridTime T hT n k)
    filter_upwards [hall] with ω hω k hk
    exact hω k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hB_all : ∀ᵐ ω ∂P, ∀ n k, k ≤ n + 1 → ‖M (uniformGridTime T hT n k) ω‖ ≤ B :=
    ae_all_iff.mpr hB_ae
  -- Step 2: equate the L² norm of the truncated transform to its expected quadratic variation.
  have hiso : ∀ n, ∫ ω, ‖martingaleTransform
        (quadVarTruncMultiplier (fun j ω' ↦ M (uniformGridTime T hT n j) ω') 1)
        (fun j ω' ↦ M (uniformGridTime T hT n j) ω') (n + 1) ω‖ ^ 2 ∂P =
      ∫ ω, quadraticVariation
        (martingaleTransform
          (quadVarTruncMultiplier (fun j ω' ↦ M (uniformGridTime T hT n j) ω') 1)
          (fun j ω' ↦ M (uniformGridTime T hT n j) ω')) (n + 1) ω ∂P :=
    integral_norm_quadVarTrunc_sq_eq_qv hT hM hB
  -- Step 3: send both sides to 0 and to E[‖M_T - M_0‖²] via bounded convergence.
  have hnorm_tendsto :
      Tendsto (fun n ↦ ∫ ω, ‖martingaleTransform
        (quadVarTruncMultiplier (fun j ω' ↦ M (uniformGridTime T hT n j) ω') 1)
        (fun j ω' ↦ M (uniformGridTime T hT n j) ω') (n + 1) ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
    simpa only [hiso] using
      tendsto_integral_qv_quadVarTrunc_zero hT hM hη hB_ae hB_all hgrid
  have hlim_diff := tendsto_integral_norm_quadVarTrunc_sq hT hM hη hB hB_ae hB_all hgrid
  have hint_zero :
      ∫ ω, ‖M ⟨T, right_mem_Icc.mpr hT⟩ ω - M ⟨0, left_mem_Icc.mpr hT⟩ ω‖ ^ 2 ∂P = 0 :=
    tendsto_nhds_unique hlim_diff hnorm_tendsto
  -- Step 4: conclude M_T = M_0 almost surely from vanishing L² norm.
  have hdiff_int :
      Integrable (fun ω ↦
        ‖M ⟨T, right_mem_Icc.mpr hT⟩ ω - M ⟨0, left_mem_Icc.mpr hT⟩ ω‖ ^ 2) P :=
    have hT_sm := (hM.stronglyMeasurable ⟨T, right_mem_Icc.mpr hT⟩).mono (ℱ.le _)
    have h0_sm := (hM.stronglyMeasurable ⟨0, left_mem_Icc.mpr hT⟩).mono (ℱ.le _)
    have hT_L2 : MemLp (M ⟨T, right_mem_Icc.mpr hT⟩) 2 P :=
      MemLp.of_bound hT_sm.aestronglyMeasurable B (hB ⟨T, right_mem_Icc.mpr hT⟩)
    have h0_L2 : MemLp (M ⟨0, left_mem_Icc.mpr hT⟩) 2 P :=
      MemLp.of_bound h0_sm.aestronglyMeasurable B (hB ⟨0, left_mem_Icc.mpr hT⟩)
    (hT_L2.sub h0_L2).integrable_norm_pow (by norm_num)
  have hae_sq :
      (fun ω ↦ ‖M ⟨T, right_mem_Icc.mpr hT⟩ ω - M ⟨0, left_mem_Icc.mpr hT⟩ ω‖ ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hdiff_int).mp hint_zero
  filter_upwards [hae_sq] with ω hω
  rw [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hω
  exact hω

/-- **Rigidity of bounded $\eta$-Hölder continuous martingales ($\eta > 1/2$) at the horizon $T$**:
if $M : [0, T] \to \Omega \to E$ is a Hilbert-space martingale bounded a.e. uniformly in time and
almost surely $\eta$-Hölder on $[0, T]$ with $\eta > 1/2$, then $M_T = M_0$ almost surely. -/
theorem Martingale.ae_eq_initial_of_holderWith {Ω E : Type*}
    {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T) {ℱ : Filtration (Set.Icc (0 : ℝ) T) m0}
    {M : Set.Icc (0 : ℝ) T → Ω → E} (hM : Martingale M ℱ P)
    {η : ℝ≥0} (hη : (1 / 2 : ℝ) < (η : ℝ))
    (hB : ∃ B : ℝ, ∀ t : Set.Icc (0 : ℝ) T, ∀ᵐ ω ∂P, ‖M t ω‖ ≤ B)
    (hhol : ∀ᵐ ω ∂P, ∃ C : ℝ≥0, HolderWith C η (fun t ↦ M t ω)) :
    M ⟨T, right_mem_Icc.mpr hT⟩ =ᵐ[P] M ⟨0, left_mem_Icc.mpr hT⟩ := by
  refine Martingale.ae_eq_initial_of_holderOn_uniformGrid hT hM hη hB ?_
  filter_upwards [hhol] with ω ⟨C, hC⟩
  refine ⟨C, fun n k _ ↦ ?_⟩
  calc ‖M (uniformGridTime T hT n (k + 1)) ω - M (uniformGridTime T hT n k) ω‖
      = dist (M (uniformGridTime T hT n (k + 1)) ω) (M (uniformGridTime T hT n k) ω) :=
        (dist_eq_norm _ _).symm
    _ ≤ (C : ℝ) * dist (uniformGridTime T hT n (k + 1)) (uniformGridTime T hT n k) ^ (η : ℝ) :=
        hC.dist_le _ _
    _ ≤ (C : ℝ) * (T / ((n + 1 : ℕ) : ℝ)) ^ (η : ℝ) := by
        gcongr
        exact dist_uniformGridTime_succ_le T hT n k

/-- **Pointwise-in-time rigidity**: for every $t \in [0, T]$, a bounded $\eta$-Hölder
martingale ($\eta > 1/2$) satisfies $M_t = M_0$ almost surely. -/
theorem Martingale.ae_eq_initial_of_holderWith_at {Ω E : Type*}
    {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T) {ℱ : Filtration (Set.Icc (0 : ℝ) T) m0}
    {M : Set.Icc (0 : ℝ) T → Ω → E} (hM : Martingale M ℱ P)
    {η : ℝ≥0} (hη : (1 / 2 : ℝ) < (η : ℝ))
    (hB : ∃ B : ℝ, ∀ t : Set.Icc (0 : ℝ) T, ∀ᵐ ω ∂P, ‖M t ω‖ ≤ B)
    (hhol : ∀ᵐ ω ∂P, ∃ C : ℝ≥0, HolderWith C η (fun t ↦ M t ω))
    (t : Set.Icc (0 : ℝ) T) :
    M t =ᵐ[P] M ⟨0, left_mem_Icc.mpr hT⟩ := by
  have ht0 : 0 ≤ t.1 := t.2.1
  let incl : Set.Icc (0 : ℝ) t.1 → Set.Icc (0 : ℝ) T := fun s ↦
    ⟨s.1, s.2.1, s.2.2.trans t.2.2⟩
  have hincl_mono : Monotone incl := fun _ _ h ↦ h
  have hincl_dist : ∀ s₁ s₂ : Set.Icc (0 : ℝ) t.1, dist (incl s₁) (incl s₂) = dist s₁ s₂ :=
    fun _ _ ↦ rfl
  let ℱt : Filtration (Set.Icc (0 : ℝ) t.1) m0 :=
    { seq := fun s ↦ ℱ (incl s)
      mono' := fun _ _ h ↦ ℱ.mono (hincl_mono h)
      le' := fun s ↦ ℱ.le (incl s) }
  let Mt : Set.Icc (0 : ℝ) t.1 → Ω → E := fun s ↦ M (incl s)
  have hMt : Martingale Mt ℱt P :=
    ⟨fun s ↦ hM.stronglyMeasurable (incl s), fun _ _ hij ↦ hM.condExp_ae_eq (hincl_mono hij)⟩
  obtain ⟨B, hB⟩ := hB
  have hBt : ∃ B' : ℝ, ∀ s : Set.Icc (0 : ℝ) t.1, ∀ᵐ ω ∂P, ‖Mt s ω‖ ≤ B' :=
    ⟨B, fun s ↦ hB (incl s)⟩
  have hholt : ∀ᵐ ω ∂P, ∃ C : ℝ≥0, HolderWith C η (fun s ↦ Mt s ω) := by
    filter_upwards [hhol] with ω ⟨C, hC⟩
    refine ⟨C, fun s₁ s₂ ↦ ?_⟩
    simpa only [Mt, edist_dist, hincl_dist] using hC (incl s₁) (incl s₂)
  exact Martingale.ae_eq_initial_of_holderWith ht0 hMt hη hBt hholt

/-- **Simultaneous pathwise rigidity on $[0, T]$**: almost surely, a bounded $\eta$-Hölder
martingale ($\eta > 1/2$) is constant across all $t \in [0, T]$ simultaneously. -/
theorem Martingale.ae_forall_eq_initial_of_holderWith {Ω E : Type*}
    {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T) {ℱ : Filtration (Set.Icc (0 : ℝ) T) m0}
    {M : Set.Icc (0 : ℝ) T → Ω → E} (hM : Martingale M ℱ P)
    {η : ℝ≥0} (hη : (1 / 2 : ℝ) < (η : ℝ))
    (hB : ∃ B : ℝ, ∀ t : Set.Icc (0 : ℝ) T, ∀ᵐ ω ∂P, ‖M t ω‖ ≤ B)
    (hhol : ∀ᵐ ω ∂P, ∃ C : ℝ≥0, HolderWith C η (fun t ↦ M t ω)) :
    ∀ᵐ ω ∂P, ∀ t : Set.Icc (0 : ℝ) T, M t ω = M ⟨0, left_mem_Icc.mpr hT⟩ ω := by
  have hη_pos : (0 : ℝ) < η := lt_trans (by norm_num) hη
  have hT_eq := Martingale.ae_eq_initial_of_holderWith hT hM hη hB hhol
  let qPt : ℚ → Set.Icc (0 : ℝ) T := fun q ↦
    if hq : (q : ℝ) ∈ Set.Icc (0 : ℝ) T then ⟨q, hq⟩ else ⟨0, left_mem_Icc.mpr hT⟩
  have hq_ae : ∀ᵐ ω ∂P, ∀ q : ℚ, M (qPt q) ω = M ⟨0, left_mem_Icc.mpr hT⟩ ω :=
    ae_all_iff.mpr fun q ↦ Martingale.ae_eq_initial_of_holderWith_at hT hM hη hB hhol (qPt q)
  filter_upwards [hhol, hT_eq, hq_ae] with ω ⟨C, hC⟩ hTω hqω t
  have hcont : Continuous (fun s : Set.Icc (0 : ℝ) T ↦ M s ω) :=
    hC.continuous (NNReal.coe_pos.mp hη_pos)
  rcases eq_or_lt_of_le t.2.2 with ht_eq | ht_lt
  · have hte : t = ⟨T, right_mem_Icc.mpr hT⟩ := Subtype.ext ht_eq
    rwa [hte]
  · have hdense : t ∈ closure {s : Set.Icc (0 : ℝ) T | ∃ q : ℚ, s = qPt q} := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hmin : 0 < min (t.1 + ε) T - max 0 t.1 := by
        rw [lt_sub_iff_add_lt, zero_add, max_eq_right t.2.1, lt_min_iff]
        exact ⟨by linarith, ht_lt⟩
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_pos.mp hmin)
      have hq_mem : (q : ℝ) ∈ Set.Icc (0 : ℝ) T :=
        ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_right _ _)⟩
      refine ⟨qPt q, ⟨q, rfl⟩, ?_⟩
      simp only [qPt, hq_mem, ↓reduceDIte, Subtype.dist_eq, Real.dist_eq]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((le_max_right _ _).trans hq1.le))]
      linarith [hq2.trans_le (min_le_left _ _)]
    have hclosed : IsClosed {s : Set.Icc (0 : ℝ) T | M s ω = M ⟨0, left_mem_Icc.mpr hT⟩ ω} :=
      isClosed_eq hcont continuous_const
    have hsub : {s : Set.Icc (0 : ℝ) T | ∃ q : ℚ, s = qPt q} ⊆
        {s : Set.Icc (0 : ℝ) T | M s ω = M ⟨0, left_mem_Icc.mpr hT⟩ ω} := by
      rintro _ ⟨q, rfl⟩
      exact hqω q
    exact closure_minimal hsub hclosed hdense

/-- **Global non-negative-time rigidity**: if $M : \mathbb{R} \to \Omega \to E$ is a Hilbert-space
martingale on $[0, \infty)$ that is uniformly bounded a.e. and almost surely locally
$\eta$-Hölder on each compact horizon $[0, T]$ with $\eta > 1/2$, then almost surely
$M_t(\omega) = M_0(\omega)$ for all $t \ge 0$ simultaneously. -/
theorem Martingale.ae_forall_nonneg_eq_initial_of_holderWith {Ω E : Type*}
    {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℝ m0} {M : ℝ → Ω → E} (hM : Martingale M ℱ P)
    {η : ℝ≥0} (hη : (1 / 2 : ℝ) < (η : ℝ))
    (hB : ∀ T : ℝ, 0 ≤ T → ∃ B : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ᵐ ω ∂P, ‖M t ω‖ ≤ B)
    (hhol : ∀ T : ℝ, 0 ≤ T →
      ∀ᵐ ω ∂P, ∃ C : ℝ≥0, HolderOnWith C η (fun t ↦ M t ω) (Set.Icc 0 T)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → M t ω = M 0 ω := by
  have hnat : ∀ N : ℕ, ∀ᵐ ω ∂P, ∀ t : Set.Icc (0 : ℝ) N, M t.1 ω = M 0 ω := fun N ↦ by
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    let ℱN : Filtration (Set.Icc (0 : ℝ) N) m0 :=
      { seq := fun t ↦ ℱ t.1
        mono' := fun _ _ h ↦ ℱ.mono h
        le' := fun t ↦ ℱ.le t.1 }
    let MN : Set.Icc (0 : ℝ) N → Ω → E := fun t ↦ M t.1
    have hMN : Martingale MN ℱN P :=
      ⟨fun t ↦ hM.stronglyMeasurable t.1, fun _ _ hij ↦ hM.condExp_ae_eq hij⟩
    obtain ⟨B, hBN⟩ := hB N hN
    have hBN' : ∃ B : ℝ, ∀ t : Set.Icc (0 : ℝ) N, ∀ᵐ ω ∂P, ‖MN t ω‖ ≤ B :=
      ⟨B, fun t ↦ hBN t.1 t.2⟩
    have hholN : ∀ᵐ ω ∂P, ∃ C : ℝ≥0, HolderWith C η (fun t ↦ MN t ω) := by
      filter_upwards [hhol N hN] with ω ⟨C, hC⟩
      exact ⟨C, fun s t ↦ hC s.1 s.2 t.1 t.2⟩
    exact Martingale.ae_forall_eq_initial_of_holderWith hN hMN hη hBN' hholN
  filter_upwards [ae_all_iff.mpr hnat] with ω hω t ht
  obtain ⟨N, hN⟩ := exists_nat_ge t
  exact hω N ⟨t, ht, hN⟩

end TruncationAndRigidity

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def fairBoolMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private local instance instIsProbabilityMeasureFairBoolMeasure :
    IsProbabilityMeasure fairBoolMeasure := by
  dsimp [fairBoolMeasure]
  infer_instance

private lemma not_ae_eq_zero_of_sq_eq_one {f : Bool → ℝ} (hf : ∀ b : Bool, f b ^ 2 = 1) :
    ¬ f =ᵐ[fairBoolMeasure] 0 := by
  intro hzero
  have hae : (fun b ↦ f b ^ 2) =ᵐ[fairBoolMeasure] fun _ ↦ 0 := by
    filter_upwards [hzero] with b hb
    simp only [Pi.zero_apply] at hb
    rw [hb, zero_pow two_ne_zero]
  have hint : ∫ b, f b ^ 2 ∂fairBoolMeasure = 0 := by
    rw [integral_congr_ae hae, integral_zero]
  simp_rw [hf] at hint
  rw [fairBoolMeasure, ProbabilityTheory.integral_bernoulliMeasure] at hint
  norm_num at hint

/-- Positive non-vacuity witness: on the fair-coin probability space over `Bool`,
the non-constant random variable `b ↦ if b then 1 else -1` (constant in time) satisfies all
hypotheses of `PaperLib.MeasureTheory.Martingale.ae_forall_eq_initial_of_holderWith` on
`[0, 1]`. -/
theorem exists_nontrivial_holder_martingale :
    ∃ (P : Measure Bool) (ℱ : Filtration (Set.Icc (0 : ℝ) 1) inferInstance)
      (M : Set.Icc (0 : ℝ) 1 → Bool → ℝ) (η : ℝ≥0),
      IsProbabilityMeasure P ∧
      (1 / 2 : ℝ) < (η : ℝ) ∧
      Martingale M ℱ P ∧
      (∃ B : ℝ, ∀ t, ∀ᵐ b ∂P, ‖M t b‖ ≤ B) ∧
      (∀ᵐ b ∂P, ∃ C : ℝ≥0, HolderWith C η (fun t ↦ M t b)) ∧
      (¬ M ⟨0, left_mem_Icc.mpr zero_le_one⟩ =ᵐ[P] 0) ∧
      (∀ᵐ b ∂P, ∀ t, M t b = M ⟨0, left_mem_Icc.mpr zero_le_one⟩ b) := by
  let ℱ : Filtration (Set.Icc (0 : ℝ) 1) (inferInstance : MeasurableSpace Bool) :=
    { seq := fun _ ↦ ⊤
      mono' := fun _ _ _ ↦ le_rfl
      le' := fun _ _ _ ↦ MeasurableSpace.measurableSet_top }
  let M : Set.Icc (0 : ℝ) 1 → Bool → ℝ := fun _ b ↦ if b then 1 else -1
  let η : ℝ≥0 := 3 / 4
  have hη : (1 / 2 : ℝ) < (η : ℝ) := by dsimp only [η]; norm_num
  have hsm : StronglyMeasurable[⊤] (fun b : Bool ↦ if b then (1 : ℝ) else -1) :=
    Measurable.stronglyMeasurable (mα := ⊤) fun _ _ ↦ MeasurableSpace.measurableSet_top
  have hM : Martingale M ℱ fairBoolMeasure := by
    refine ⟨fun _ ↦ hsm, fun s _ _ ↦ ?_⟩
    exact (condExp_of_stronglyMeasurable (ℱ.le s) hsm Integrable.of_finite).eventuallyEq
  refine ⟨fairBoolMeasure, ℱ, M, η, inferInstance, hη, hM,
    ⟨1, fun _ ↦ ae_of_all _ fun b ↦ by cases b <;> norm_num [M]⟩,
    ae_of_all _ fun _ ↦ ⟨0, HolderWith.const⟩, ?_, ae_of_all _ fun _ _ ↦ rfl⟩
  exact not_ae_eq_zero_of_sq_eq_one fun b ↦ by cases b <;> norm_num [M]

/-- Sharpness witness for the martingale hypothesis: on the fair-coin probability space over
`Bool`, the deterministic drift $M_t(b) = t$ is bounded, Lipschitz ($\eta = 3/4 > 1/2$), and
adapted, yet fails $M_1 = M_0$ a.e. -/
theorem exists_lipschitz_not_martingale_ne_initial :
    ∃ (P : Measure Bool) (ℱ : Filtration (Set.Icc (0 : ℝ) 1) inferInstance)
      (M : Set.Icc (0 : ℝ) 1 → Bool → ℝ) (η : ℝ≥0),
      IsProbabilityMeasure P ∧
      (1 / 2 : ℝ) < (η : ℝ) ∧
      StronglyAdapted ℱ M ∧
      (∃ B : ℝ, ∀ t, ∀ᵐ b ∂P, ‖M t b‖ ≤ B) ∧
      (∀ᵐ b ∂P, ∃ C : ℝ≥0, HolderWith C η (fun t ↦ M t b)) ∧
      ¬ Martingale M ℱ P ∧
      ¬ M ⟨1, right_mem_Icc.mpr zero_le_one⟩ =ᵐ[P] M ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
  let ℱ : Filtration (Set.Icc (0 : ℝ) 1) (inferInstance : MeasurableSpace Bool) :=
    { seq := fun _ ↦ ⊤
      mono' := fun _ _ _ ↦ le_rfl
      le' := fun _ _ _ ↦ MeasurableSpace.measurableSet_top }
  let M : Set.Icc (0 : ℝ) 1 → Bool → ℝ := fun t _ ↦ t.1
  let η : ℝ≥0 := 3 / 4
  have hη_gt : (1 / 2 : ℝ) < (η : ℝ) := by dsimp only [η]; norm_num
  have hη_le : (η : ℝ) ≤ 1 := by dsimp only [η]; norm_num
  have hhol : ∀ᵐ b ∂fairBoolMeasure,
      ∃ C : ℝ≥0, HolderWith C η (fun t : Set.Icc (0 : ℝ) 1 ↦ M t b) := by
    refine ae_of_all _ fun _ ↦ ⟨1, holderWith_of_dist_le fun s t ↦ ?_⟩
    have hd_le : dist s t ≤ 1 := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      exact ⟨by linarith [s.2.1, t.2.2], by linarith [s.2.2, t.2.1]⟩
    have hsub : dist s t ≤ dist s t ^ (η : ℝ) := by
      rcases eq_or_lt_of_le (dist_nonneg (x := s) (y := t)) with h0 | hpos
      · rw [← h0]
        exact Real.rpow_nonneg le_rfl _
      · exact Real.self_le_rpow_of_le_one hpos.le hd_le hη_le
    simpa only [M, Subtype.dist_eq, NNReal.coe_one, one_mul] using hsub
  have hne :
      ¬ M ⟨1, right_mem_Icc.mpr zero_le_one⟩ =ᵐ[fairBoolMeasure]
        M ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
    intro heq
    have hint : ∫ b, (M ⟨1, right_mem_Icc.mpr zero_le_one⟩ b -
        M ⟨0, left_mem_Icc.mpr zero_le_one⟩ b) ∂fairBoolMeasure = 0 := by
      rw [integral_congr_ae (heq.mono fun _ hb ↦ sub_eq_zero.mpr hb), integral_zero]
    simp_rw [M] at hint
    rw [fairBoolMeasure, ProbabilityTheory.integral_bernoulliMeasure] at hint
    norm_num at hint
  refine ⟨fairBoolMeasure, ℱ, M, η, inferInstance, hη_gt, fun _ ↦ stronglyMeasurable_const,
    ⟨1, fun t ↦ ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg t.2.1]
      exact t.2.2⟩,
    hhol, ?_, hne⟩
  intro hmg
  have heq := hmg.condExp_ae_eq (i := ⟨0, left_mem_Icc.mpr zero_le_one⟩)
    (j := ⟨1, right_mem_Icc.mpr zero_le_one⟩) zero_le_one
  have hce : fairBoolMeasure[M ⟨1, right_mem_Icc.mpr zero_le_one⟩ |
      ℱ ⟨0, left_mem_Icc.mpr zero_le_one⟩] = M ⟨1, right_mem_Icc.mpr zero_le_one⟩ :=
    condExp_of_stronglyMeasurable (ℱ.le _) stronglyMeasurable_const Integrable.of_finite
  exact hne (hce ▸ heq)

/-- Sharpness witness for the Hölder regularity hypothesis: on the fair-coin probability space over
`Bool`, a piecewise-constant jump martingale on $[0, 1]$ can vanish at time $0$ and remain bounded,
yet be non-zero at time $1$ when its sample paths jump at $t = 1/2$. -/
theorem exists_bounded_martingale_not_holder_ne_initial :
    ∃ (P : Measure Bool) (ℱ : Filtration (Set.Icc (0 : ℝ) 1) inferInstance)
      (M : Set.Icc (0 : ℝ) 1 → Bool → ℝ),
      IsProbabilityMeasure P ∧
      Martingale M ℱ P ∧
      (∃ B : ℝ, ∀ t, ∀ᵐ b ∂P, ‖M t b‖ ≤ B) ∧
      M ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 ∧
      ¬ M ⟨1, right_mem_Icc.mpr zero_le_one⟩ =ᵐ[P] M ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
  let ℱ : Filtration (Set.Icc (0 : ℝ) 1) (inferInstance : MeasurableSpace Bool) :=
    { seq := fun t ↦ if t.1 < 1 / 2 then ⊥ else ⊤
      mono' := fun s t hst ↦ by
        by_cases hs : s.1 < 1 / 2 <;> by_cases ht : t.1 < 1 / 2 <;>
          simp only [hs, ht, ↓reduceIte]
        · exact le_rfl
        · exact bot_le
        · exact absurd (lt_of_le_of_lt (show s.1 ≤ t.1 from hst) ht) hs
        · exact le_rfl
      le' := fun t ↦ by split_ifs <;> [exact bot_le; exact le_rfl] }
  let M : Set.Icc (0 : ℝ) 1 → Bool → ℝ :=
    fun t b ↦ if t.1 < 1 / 2 then 0 else if b then 1 else -1
  have hsm_top : StronglyMeasurable[⊤] (fun b : Bool ↦ if b then (1 : ℝ) else -1) :=
    Measurable.stronglyMeasurable (mα := ⊤) fun _ _ ↦ MeasurableSpace.measurableSet_top
  have hadp : StronglyAdapted ℱ M := fun t ↦ by
    by_cases ht : t.1 < 1 / 2
    · have hMt : M t = 0 := by ext b; dsimp only [M]; rw [ite_eq_left ht]; rfl
      rw [hMt]
      exact stronglyMeasurable_zero
    · have hFt : ℱ t = ⊤ := by dsimp only [ℱ]; rw [ite_eq_right ht]
      have hMt : M t = fun b ↦ if b then 1 else -1 := by
        ext b; dsimp only [M]; rw [ite_eq_right ht]
      rw [hFt, hMt]
      exact hsm_top
  have hM : Martingale M ℱ fairBoolMeasure := by
    refine ⟨hadp, fun s t hst ↦ ?_⟩
    by_cases hs : s.1 < 1 / 2
    · by_cases ht : t.1 < 1 / 2
      · have hMeq : M t = 0 := by ext b; dsimp only [M]; rw [ite_eq_left ht]; rfl
        have hSeq : M s = 0 := by ext b; dsimp only [M]; rw [ite_eq_left hs]; rfl
        rw [hMeq, hSeq, condExp_zero]
      · have hs_eq : ℱ s = ⊥ := by dsimp only [ℱ]; rw [ite_eq_left hs]
        have h0_eq : M s = 0 := by ext b; dsimp only [M]; rw [ite_eq_left hs]; rfl
        rw [hs_eq, h0_eq]
        refine (ae_eq_condExp_of_forall_setIntegral_eq bot_le Integrable.of_finite
          (fun _ _ _ ↦ integrableOn_zero) (fun u hu _ ↦ ?_) aestronglyMeasurable_zero).symm
        rcases MeasurableSpace.measurableSet_bot_iff.mp hu with rfl | rfl
        · simp
        · simp only [setIntegral_univ, integral_zero]
          have hM_eq : (∫ b, M t b ∂fairBoolMeasure) =
              ∫ b, (if b then (1 : ℝ) else -1) ∂fairBoolMeasure := by
            refine integral_congr_ae (Eventually.of_forall fun b ↦ ?_)
            dsimp only [M]
            rw [ite_eq_right ht]
          rw [hM_eq, fairBoolMeasure, ProbabilityTheory.integral_bernoulliMeasure]
          norm_num
    · have hte : ¬ t.1 < 1 / 2 := fun ht ↦ hs (lt_of_le_of_lt hst ht)
      have hst_eq : M t = M s := by ext b; dsimp only [M]; rw [ite_eq_right hs, ite_eq_right hte]
      rw [hst_eq]
      exact (condExp_of_stronglyMeasurable (ℱ.le s) (hadp s) Integrable.of_finite).eventuallyEq
  refine ⟨fairBoolMeasure, ℱ, M, inferInstance, hM,
    ⟨1, fun t ↦ ae_of_all _ fun b ↦ by dsimp only [M]; split_ifs <;> norm_num⟩,
    by ext b; simp [M], ?_⟩
  have hM0 : M ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 := by ext b; simp [M]
  rw [hM0]
  exact not_ae_eq_zero_of_sq_eq_one fun b ↦ by cases b <;> norm_num [M]

private lemma holderWith_sqrt_Icc (T : ℝ) :
    HolderWith 1 (1 / 2 : ℝ≥0) (fun t : Set.Icc (0 : ℝ) T ↦ Real.sqrt t.1) := by
  refine holderWith_of_dist_le fun s t ↦ ?_
  wlog hst : s.1 ≤ t.1 generalizing s t
  · rw [dist_comm, dist_comm s t]
    exact this t s (le_of_not_ge hst)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hst)), Subtype.dist_eq, Real.dist_eq,
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  have hsq : (Real.sqrt t.1 - Real.sqrt s.1) ^ 2 ≤ t.1 - s.1 := by
    have hprod : 0 ≤ 2 * Real.sqrt s.1 * (Real.sqrt t.1 - Real.sqrt s.1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (Real.sqrt_le_sqrt hst))
    have hs0 := Real.sq_sqrt s.2.1
    have ht0 := Real.sq_sqrt t.2.1
    nlinarith
  rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le hsq

private lemma exists_oscillating_halfHolder_qv_eq {T : ℝ} (hT : 0 < T) :
    ∃ u : ℕ → Set.Icc (0 : ℝ) T → ℝ,
      (∀ n : ℕ, HolderWith 2 (1 / 2 : ℝ≥0) (u n)) ∧
      ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1),
        ‖u n (uniformGridTime T hT.le n (k + 1)) - u n (uniformGridTime T hT.le n k)‖ ^ 2 = T := by
  let h : ℕ → ℝ := fun n ↦ T / ((n + 1 : ℕ) : ℝ)
  let u : ℕ → Set.Icc (0 : ℝ) T → ℝ := fun n t ↦
    (Real.sqrt (h n) / 2) * Real.cos (Real.pi * t.1 / h n)
  refine ⟨u, fun n ↦ holderWith_of_dist_le fun s t ↦ ?_, fun n ↦ ?_⟩
  · have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hh_pos : 0 < h n := div_pos hT hn_pos
    have hsqrt_pos : 0 < Real.sqrt (h n) := Real.sqrt_pos.mpr hh_pos
    rw [NNReal.coe_ofNat, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
      show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    rcases le_total |s.1 - t.1| (h n) with hle | hge
    · have hcos : |Real.cos (Real.pi * s.1 / h n) - Real.cos (Real.pi * t.1 / h n)| ≤
          Real.pi * |s.1 - t.1| / h n := by
        have heq : |Real.pi * s.1 / h n - Real.pi * t.1 / h n| =
            Real.pi * |s.1 - t.1| / h n := by
          rw [show Real.pi * s.1 / h n - Real.pi * t.1 / h n =
              (Real.pi / h n) * (s.1 - t.1) by ring,
            abs_mul, abs_of_nonneg (div_nonneg Real.pi_pos.le hh_pos.le)]
          ring
        exact (Real.abs_cos_sub_cos_le _ _).trans_eq heq
      have hsq : Real.sqrt (h n) * Real.sqrt (h n) = h n := Real.mul_self_sqrt hh_pos.le
      have hstep1 : (Real.sqrt (h n) / 2) * (Real.pi * |s.1 - t.1| / h n) =
          (Real.pi / 2) * (|s.1 - t.1| / Real.sqrt (h n)) := by
        calc (Real.sqrt (h n) / 2) * (Real.pi * |s.1 - t.1| / h n)
            = (Real.pi / 2) * (|s.1 - t.1| * (Real.sqrt (h n) / h n)) := by ring
          _ = (Real.pi / 2) * (|s.1 - t.1| * (1 / Real.sqrt (h n))) := by
            congr 2
            rw [div_eq_div_iff hh_pos.ne' hsqrt_pos.ne', one_mul, hsq]
          _ = (Real.pi / 2) * (|s.1 - t.1| / Real.sqrt (h n)) := by ring
      calc |u n s - u n t|
          = (Real.sqrt (h n) / 2) *
              |Real.cos (Real.pi * s.1 / h n) - Real.cos (Real.pi * t.1 / h n)| := by
            simp only [u]
            rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ (Real.sqrt (h n) / 2) * (Real.pi * |s.1 - t.1| / h n) := by gcongr
        _ = (Real.pi / 2) * (|s.1 - t.1| / Real.sqrt (h n)) := hstep1
        _ ≤ 2 * (|s.1 - t.1| / Real.sqrt (h n)) := by
            gcongr
            linarith [Real.pi_lt_four]
        _ = 2 * (Real.sqrt |s.1 - t.1| * (Real.sqrt |s.1 - t.1| / Real.sqrt (h n))) := by
            symm
            rw [← mul_div_assoc, Real.mul_self_sqrt (abs_nonneg _)]
        _ ≤ 2 * (Real.sqrt |s.1 - t.1| * 1) := by
            gcongr
            exact (div_le_one hsqrt_pos).mpr (Real.sqrt_le_sqrt hle)
        _ = 2 * Real.sqrt |s.1 - t.1| := by ring
    · have hcos2 : |Real.cos (Real.pi * s.1 / h n) - Real.cos (Real.pi * t.1 / h n)| ≤ 2 := by
        have h1 := Real.abs_cos_le_one (Real.pi * s.1 / h n)
        have h2 := Real.abs_cos_le_one (Real.pi * t.1 / h n)
        exact (abs_sub _ _).trans (by linarith)
      calc |u n s - u n t|
          = (Real.sqrt (h n) / 2) *
              |Real.cos (Real.pi * s.1 / h n) - Real.cos (Real.pi * t.1 / h n)| := by
            simp only [u]
            rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ (Real.sqrt (h n) / 2) * 2 := by gcongr
        _ = Real.sqrt (h n) := by ring
        _ ≤ Real.sqrt |s.1 - t.1| := Real.sqrt_le_sqrt hge
        _ ≤ 2 * Real.sqrt |s.1 - t.1| := by
            linarith [Real.sqrt_nonneg |s.1 - t.1|]
  · have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hh_pos : 0 < h n := div_pos hT hn_pos
    have hval : ∀ k ≤ n + 1,
        u n (uniformGridTime T hT.le n k) = (Real.sqrt (h n) / 2) * (-1 : ℝ) ^ k := fun k hk ↦ by
      have harg : Real.pi * (uniformGridTime T hT.le n k).1 / h n = (k : ℝ) * Real.pi := by
        rw [uniformGridTime_def, min_eq_left hk]
        simp only [h]
        field_simp [hT.ne', hn_pos.ne']
      simp only [u, harg, Real.cos_nat_mul_pi]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ‖u n (uniformGridTime T hT.le n (k + 1)) - u n (uniformGridTime T hT.le n k)‖ ^ 2 =
          h n := fun k hk ↦ by
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [hval (k + 1) (Nat.succ_le_succ hk_le), hval k (Nat.le_succ_of_le hk_le),
        Real.norm_eq_abs, sq_abs]
      have hpow : (-1 : ℝ) ^ (k + 1) - (-1 : ℝ) ^ k = -2 * (-1 : ℝ) ^ k := by
        rw [pow_succ]; ring
      calc ((Real.sqrt (h n) / 2) * (-1 : ℝ) ^ (k + 1) -
              (Real.sqrt (h n) / 2) * (-1 : ℝ) ^ k) ^ 2
          = ((Real.sqrt (h n) / 2) * ((-1 : ℝ) ^ (k + 1) - (-1 : ℝ) ^ k)) ^ 2 := by ring
        _ = (Real.sqrt (h n)) ^ 2 * ((-1 : ℝ) ^ k) ^ 2 := by rw [hpow]; ring
        _ = h n * 1 := by
            rw [Real.sq_sqrt hh_pos.le, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow]
        _ = h n := mul_one _
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [h]
    exact mul_div_cancel₀ T hn_pos.ne'

/-- Exactness of the threshold $\eta > 1/2$ in
`PaperLib.MeasureTheory.quadraticVariation_uniformGrid_le_of_holderWith`:
1. The square-root path $t \mapsto \sqrt{t}$ on $[0, T]$ is globally $(1/2)$-Hölder with constant
   $1$ and attains quadratic variation $T$ at $n = 0$.
2. For every grid refinement $n \in \mathbb{N}$, the oscillating path
   $u_n(t) = \frac{\sqrt{h}}{2} \cos(\pi t / h)$ ($h = T / (n + 1)$) is globally $(1/2)$-Hölder
   with uniform constant $2$, yet its $(n + 1)$-step uniform-grid quadratic variation equals $T$
   identically. -/
theorem quadraticVariation_halfHolder_sharp {T : ℝ} (hT : 0 ≤ T) :
    HolderWith 1 (1 / 2 : ℝ≥0) (fun t : Set.Icc (0 : ℝ) T ↦ Real.sqrt t.1) ∧
      ∃ u : ℕ → Set.Icc (0 : ℝ) T → ℝ,
        (∀ n : ℕ, HolderWith 2 (1 / 2 : ℝ≥0) (u n)) ∧
        ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1),
          ‖u n (uniformGridTime T hT n (k + 1)) - u n (uniformGridTime T hT n k)‖ ^ 2 = T := by
  refine ⟨holderWith_sqrt_Icc T, ?_⟩
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · exact ⟨fun _ _ ↦ 0, fun _ ↦ HolderWith.const, fun n ↦ by simp⟩
  · exact exists_oscillating_halfHolder_qv_eq hTpos

end Witnesses

end PaperLib.MeasureTheory
