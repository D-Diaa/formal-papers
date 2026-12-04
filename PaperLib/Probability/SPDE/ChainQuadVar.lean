/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.ParabolicSPDE.PathFunctionals
import PaperLib.Probability.ParabolicSPDE.LimitMartingale

/-!
# Lattice Branching-Chain Quadratic-Variation Discretization

This module establishes the discrete quadratic-variation approximation and mode-sum stability bounds
for the lattice branching-walk Markov chains
(`PaperLib.Probability.ParabolicSPDE.LatticeMartingale`) along any weak-limit probability measure
`P` on `PathSpace d`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `abs_sum_modes_mul_le`: Cauchy–Schwarz partial-sum bound `|∑ m < N, h m x * h m y| ≤ C_g` under
  the diagonal Bessel bound `∑ m < N, (h m x)^2 ≤ C_g`.
* `abs_mode_le_sqrt`: single-mode pointwise bound `|h m x| ≤ √C_g`.
* `abs_sum_sq_sub_sum_sq_le`: uniform finite-sum square stability bound for mode-weighted pairings.
* `exists_chain_approxMart_sq_sub_qv_bound`: bounds
  `|∫ Φ * (((pathApproxMart c_f c_Δ t)^2 - pathApproxQV c_sq c_m t) -
    ((pathApproxMart c_f c_Δ s)^2 - pathApproxQV c_sq c_m s)) ∂P|`
  linearly in the uniform approximation tolerance `ε ∈ (0, 1]`, with a constant independent of
  `Φ`, `c_Δ`, `c_sq`, `N`, `c_m`, and `ε`.

## References

* L. Mytnik, *Superprocesses in random environments*, Ann. Probab. **24** (1996), no. 4,
  1953–1978, DOI `10.1214/aop/1041903212`.
* L. Mytnik and J. Xiong, *Local extinction for superprocesses in random environments*,
  Electron. J. Probab. **12** (2007), 1349–1378, DOI `10.1214/ejp.v12-457`.
* E. Perkins, *Dawson–Watanabe superprocesses and measure-valued diffusions*, Lectures on
  Probability Theory and Statistics (Saint-Flour, 1999), Lecture Notes in Math. **1781**,
  Springer, 2002, Zbl `1020.60075`.
-/

public section

open MeasureTheory Filter Topology Laplacian ProbabilityTheory
open scoped NNReal ENNReal

namespace PaperLib.ProbabilityTheory

private lemma sq_le_one_add_pow_four (x : ℝ) : x ^ 2 ≤ 1 + x ^ 4 := by
  nlinarith [sq_nonneg (x ^ 2 - 1 / 2)]

/-! ### 1. Mode Partial-Sum and Finite-Sum Square Bounds -/

section ModeSquareBounds

/-- Uniform partial-sum bound for covariance mode expansions under a diagonal Bessel bound. -/
lemma abs_sum_modes_mul_le {α : Type*} {C_g : ℝ} {h : ℕ → α → ℝ}
    (hsum : ∀ N x, ∑ m ∈ Finset.range N, (h m x) ^ 2 ≤ C_g)
    (hCg_nn : 0 ≤ C_g) (N : ℕ) (x y : α) :
    |∑ m ∈ Finset.range N, h m x * h m y| ≤ C_g := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun m ↦ h m x) (fun m ↦ h m y)
  have hsq : (∑ m ∈ Finset.range N, h m x * h m y) ^ 2 ≤ C_g ^ 2 := by
    calc (∑ m ∈ Finset.range N, h m x * h m y) ^ 2
        ≤ (∑ m ∈ Finset.range N, (h m x) ^ 2) * ∑ m ∈ Finset.range N, (h m y) ^ 2 := hcs
      _ ≤ C_g * C_g :=
          mul_le_mul (hsum N x) (hsum N y) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hCg_nn
      _ = C_g ^ 2 := (sq C_g).symm
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hCg_nn)

/-- Pointwise single-mode bound `|h m x| ≤ √C_g` from the diagonal Bessel bound. -/
lemma abs_mode_le_sqrt {d : ℕ} {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : |h m x| ≤ Real.sqrt C_g := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt <| (Finset.single_le_sum (f := fun k ↦ (h k x) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans (hsum (m + 1) x)

/-- Quantitative stability bound for finite sums of squares under uniform coordinatewise
approximations of tolerance `ε / (N + 1) * M`. -/
lemma abs_sum_sq_sub_sum_sq_le {N : ℕ} {a b : Fin N → ℝ} {B M ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (ha : ∀ m, |a m| ≤ B * M) (hab : ∀ m, |a m - b m| ≤ ε / ((N : ℝ) + 1) * M) :
    |∑ m : Fin N, (a m) ^ 2 - ∑ m : Fin N, (b m) ^ 2| ≤ ε * (2 * B + 1) * M ^ 2 := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hdiv1 : ε / ((N : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hterm : ∀ m : Fin N, |(a m) ^ 2 - (b m) ^ 2| ≤
      (ε / ((N : ℝ) + 1)) * (2 * B + 1) * M ^ 2 := fun m ↦ by
    rw [show (a m) ^ 2 - (b m) ^ 2 = (a m - b m) * (2 * a m - (a m - b m)) by ring, abs_mul]
    have h2 : |2 * a m - (a m - b m)| ≤ (2 * B + 1) * M := by
      have hsub := abs_sub (2 * a m) (a m - b m)
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at hsub
      have h3 : (ε / ((N : ℝ) + 1)) * M ≤ 1 * M := mul_le_mul_of_nonneg_right hdiv1 hM
      linarith [ha m, hab m]
    exact (mul_le_mul (hab m) h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  calc ∑ m : Fin N, |(a m) ^ 2 - (b m) ^ 2|
      ≤ ∑ _m : Fin N, (ε / ((N : ℝ) + 1)) * (2 * B + 1) * M ^ 2 :=
        Finset.sum_le_sum fun m _ ↦ hterm m
    _ = ((N : ℝ) / ((N : ℝ) + 1)) * (ε * (2 * B + 1) * M ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ 1 * (ε * (2 * B + 1) * M ^ 2) :=
        mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
    _ = ε * (2 * B + 1) * M ^ 2 := one_mul _

end ModeSquareBounds

/-! ### 2. Lattice-Chain Quadratic-Variation Discretization -/

section QuadVarLimit

private lemma integrable_chainMart_sq {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ (chainMart d n μ C_g h f k ω) ^ 2) (chainP d n) := by
  obtain ⟨Bm, _, hbm⟩ := exists_abs_chainMart_le (d := d) (n := n) μ hsum f k
  exact Integrable.of_bound
    ((measurable_chainMart d n μ C_g h f k).pow_const 2).aestronglyMeasurable
    (Bm ^ 2) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbm ω) 2)

private lemma integrable_chainQV {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g M_f : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ x, |f x| ≤ M_f) (k : ℕ) :
    Integrable (fun ω ↦ chainQV d n μ C_g h f k ω) (chainP d n) := by
  obtain ⟨Bq, _, hbq⟩ := exists_abs_chainQV_le (d := d) (n := n) μ hsum htrunc hf k
  exact Integrable.of_bound
    (measurable_chainQV d n μ C_g h f k).aestronglyMeasurable
    Bq (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hbq ω)

private lemma integral_chainMart_sq_le {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g M_f : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (c_f : TestFnCode d) (hMf : ∀ x, |testFnEval c_f x| ≤ M_f) (t : ℝ≥0) :
    let k := Nat.ceil ((t : ℝ) / timeStep d n C_g)
    Integrable (fun ω ↦ (chainMart d n μ C_g h (testFnEval c_f) k ω) ^ 2) (chainP d n) ∧
      ∫ ω, (chainMart d n μ C_g h (testFnEval c_f) k ω) ^ 2 ∂chainP d n ≤
        2 * ((t : ℝ) + 1) * M_f ^ 2 * (1 + 2 * C_g) *
          massMomentBound μ C_g (Nat.floor (t : ℝ) + 1) := by
  intro k
  set δ := timeStep d n C_g; set B₄ := massMomentBound μ C_g (Nat.floor (t : ℝ) + 1)
  have hCg : 0 ≤ C_g := by simpa using hsum 0 0
  have htrunc := abs_sum_modes_mul_le hsum hCg
  have hδ : 0 < δ := timeStep_pos d n C_g
  have hδ1 : δ ≤ 1 := timeStep_le_one d n C_g
  obtain ⟨_, hk_le_td, _, _⟩ := ceil_timeStep_bounds (d := d) (n := n) C_g t
  have hk_le_t1 : (k : ℝ) * δ ≤ (t : ℝ) + 1 := by linarith
  have hm2_int := integrable_chainMart_sq (d := d) (n := n) μ hsum (testFnEval c_f) k
  have hq_int := integrable_chainQV (d := d) (n := n) μ hsum htrunc hMf k
  have hmart0 := integral_past_mul_chainMart_sq_sub_chainQV (n := n) μ hsum htrunc hMf
    (Nat.zero_le k) (fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩ (fun _ _ _ ↦ rfl)
  simp only [one_mul, chainMart_zero, chainQV_zero, sq, zero_mul, sub_zero] at hmart0
  have heq : ∫ ω, (chainMart d n μ C_g h (testFnEval c_f) k ω) ^ 2 ∂chainP d n =
      ∫ ω, chainQV d n μ C_g h (testFnEval c_f) k ω ∂chainP d n := by
    have hsub0 : ∫ ω, ((chainMart d n μ C_g h (testFnEval c_f) k ω) ^ 2 -
        chainQV d n μ C_g h (testFnEval c_f) k ω) ∂chainP d n = 0 := by
      simpa only [sq] using hmart0
    rw [integral_sub hm2_int hq_int] at hsub0; linarith
  refine ⟨hm2_int, heq ▸ ?_⟩
  have hpw : ∀ ω : ChainΩ d n, chainQV d n μ C_g h (testFnEval c_f) k ω ≤
      ∑ j ∈ Finset.range k,
        (δ * (2 * M_f ^ 2 * (1 + 2 * C_g))) * (1 + (chainMass d n μ C_g h j ω) ^ 4) := fun ω ↦
    Finset.sum_le_sum fun j _ ↦ by
      have hle := chainQVInc_le (μ := μ) hsum htrunc hMf j ω
      have hsum4 : chainMass d n μ C_g h j ω + (chainMass d n μ C_g h j ω) ^ 2 ≤
          2 * (1 + (chainMass d n μ C_g h j ω) ^ 4) := by
        linarith [chainMass_le_one_add_pow_four (chainMass_nonneg (μ := μ) hsum j ω),
          sq_le_one_add_pow_four (chainMass d n μ C_g h j ω)]
      linarith [mul_le_mul_of_nonneg_left hsum4 (by positivity : 0 ≤ δ * M_f ^ 2 * (1 + 2 * C_g))]
  have hterm_int : ∀ j ∈ Finset.range k, Integrable (fun ω ↦
      (δ * (2 * M_f ^ 2 * (1 + 2 * C_g))) * (1 + (chainMass d n μ C_g h j ω) ^ 4))
      (chainP d n) := fun j _ ↦ (integrable_one_add_chainMass_pow_four μ hsum j).const_mul _
  calc ∫ ω, chainQV d n μ C_g h (testFnEval c_f) k ω ∂chainP d n
      ≤ ∑ j ∈ Finset.range k, (δ * (2 * M_f ^ 2 * (1 + 2 * C_g))) *
          ∫ ω, (1 + (chainMass d n μ C_g h j ω) ^ 4) ∂chainP d n := by
        refine (integral_mono hq_int (integrable_finsetSum _ hterm_int) hpw).trans_eq ?_
        rw [integral_finsetSum _ hterm_int]
        exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
    _ ≤ ∑ _j ∈ Finset.range k, (δ * (2 * M_f ^ 2 * (1 + 2 * C_g))) * B₄ :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
          (integral_one_add_chainMass_pow_four_le_bound μ hsum htrunc
            (by have := mul_le_mul_of_nonneg_right
                  (Nat.cast_le.mpr (Finset.mem_range.mp hj).le) hδ.le; linarith)) (by positivity)
    _ = 2 * ((k : ℝ) * δ) * M_f ^ 2 * (1 + 2 * C_g) * B₄ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ 2 * ((t : ℝ) + 1) * M_f ^ 2 * (1 + 2 * C_g) * B₄ := by
        have := (massMomentBound_pos μ C_g (Nat.floor (t : ℝ) + 1)).le
        nlinarith [show 0 ≤ M_f ^ 2 * (1 + 2 * C_g) * B₄ by positivity]

private lemma abs_sum_chainState_mul_le {d n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g) (j : ℕ) (ω : ChainΩ d n)
    {F : Lat d n → ℝ} {B : ℝ} (hF : ∀ z, |F z| ≤ B) :
    |∑ z : Lat d n, chainState d n μ C_g h j ω z * F z| ≤ B * chainMass d n μ C_g h j ω := by
  have hY := chainState_nonneg (μ := μ) hsum j ω
  calc |∑ z : Lat d n, chainState d n μ C_g h j ω z * F z|
      ≤ ∑ z : Lat d n, chainState d n μ C_g h j ω z * B :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ by
          rw [abs_mul, abs_of_nonneg (hY z)]; exact mul_le_mul_of_nonneg_left (hF z) (hY z))
    _ = B * chainMass d n μ C_g h j ω := by rw [← Finset.sum_mul, mul_comm]; rfl

private lemma abs_sum_chainState_double_mul_le {d n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g) (j : ℕ) (ω : ChainΩ d n)
    {F : Lat d n → Lat d n → ℝ} {B : ℝ} (hF : ∀ z w, |F z w| ≤ B) :
    |∑ z : Lat d n, ∑ w : Lat d n, chainState d n μ C_g h j ω z *
      chainState d n μ C_g h j ω w * F z w| ≤ B * (chainMass d n μ C_g h j ω) ^ 2 := by
  have hrew : (∑ z : Lat d n, ∑ w : Lat d n,
        chainState d n μ C_g h j ω z * chainState d n μ C_g h j ω w * F z w) =
      ∑ z : Lat d n, chainState d n μ C_g h j ω z *
        ∑ w : Lat d n, chainState d n μ C_g h j ω w * F z w :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew]
  exact (abs_sum_chainState_mul_le hsum j ω fun z ↦
    abs_sum_chainState_mul_le hsum j ω (hF z)).trans_eq (by ring)

private lemma chainQVInc_step_sub_le {d n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {C_g M_f C_D : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (c_f c_sq : TestFnCode d) (hMf : ∀ x, |testFnEval c_f x| ≤ M_f)
    (hCD : ∀ z : Lat d n, |rwOp d n C_g (testFnEval c_f) z - testFnEval c_f (gridPt d n z)| ≤
      C_D * timeStep d n C_g)
    {N : ℕ} (hnN : N ≤ n) (c_m : Fin N → TestFnCode d) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hsq : ∀ x, |(testFnEval c_f x) ^ 2 - testFnEval c_sq x| ≤ ε)
    (hm : ∀ m : Fin N, ∀ x,
      |h m.1 x * testFnEval c_f x - testFnEval (c_m m) x| ≤ ε / ((N : ℝ) + 1))
    (htail : ∀ r ≥ N, ∀ x y,
      |testFnEval c_f x * testFnEval c_f y * ∑ m ∈ Finset.Ico N r, h m x * h m y| ≤ ε)
    (hδ_small : (2 * M_f * C_D + 2 * M_f * C_D * C_g + M_f ^ 2 * C_g) * timeStep d n C_g ≤ ε)
    (j : ℕ) (ω : ChainΩ d n) :
    |chainQVInc d n μ C_g h (testFnEval c_f) j ω -
      (timeStep d n C_g * chainPair d n μ C_g h (testFnEval c_sq) j ω +
        timeStep d n C_g * ∑ m : Fin N, (chainPair d n μ C_g h (testFnEval (c_m m)) j ω) ^ 2)| ≤
      timeStep d n C_g * ε * (5 + 2 * Real.sqrt C_g * M_f) *
        (1 + (chainMass d n μ C_g h j ω) ^ 4) := by
  set δ := timeStep d n C_g; set M := chainMass d n μ C_g h j ω; set f := testFnEval c_f
  have hCg : 0 ≤ C_g := by simpa using hsum 0 0
  have htrunc := abs_sum_modes_mul_le hsum hCg
  have hMf_nn : 0 ≤ M_f := (abs_nonneg _).trans (hMf 0)
  have hδ : 0 < δ := timeStep_pos d n C_g
  have hCD_nn : 0 ≤ C_D := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hCD (fun _ ↦ 0))) hδ
  have hM : 0 ≤ M := chainMass_nonneg hsum j ω
  set Y := chainState d n μ C_g h j ω; set R := rwOp d n C_g f
  set K := truncCov h n; set pt := gridPt d n
  have hrw_le : ∀ z : Lat d n, |R z| ≤ M_f := fun z ↦ abs_rwOp_le hMf z
  have htc_le : ∀ a b, |K a b| ≤ C_g := abs_truncCov_le htrunc
  set S₁ := ∑ z : Lat d n, Y z * (R z) ^ 2
  set S₂ := ∑ z : Lat d n, ∑ w : Lat d n, Y z * Y w * R z * R w * K (pt z) (pt w)
  set S₂f := ∑ z : Lat d n, ∑ w : Lat d n, Y z * Y w * f (pt z) * f (pt w) * K (pt z) (pt w)
  set S₂hf := ∑ m : Fin N, (chainPair d n μ C_g h (fun x ↦ h m.1 x * f x) j ω) ^ 2
  set S₂m := ∑ m : Fin N, (chainPair d n μ C_g h (testFnEval (c_m m)) j ω) ^ 2
  set S₃ := ∑ z : Lat d n, Y z * (R z) ^ 2 * K (pt z) (pt z)
  have hT1 : |δ * S₁ - δ * chainPair d n μ C_g h (testFnEval c_sq) j ω| ≤
      δ * (2 * M_f * C_D * δ + ε) * M := by
    have hdiff : δ * S₁ - δ * chainPair d n μ C_g h (testFnEval c_sq) j ω =
        δ * ∑ z : Lat d n, Y z * ((R z) ^ 2 - testFnEval c_sq (pt z)) := by
      change δ * S₁ - δ * (∑ z : Lat d n, Y z * testFnEval c_sq (pt z)) = _
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsq_d : ∀ z : Lat d n, |(R z) ^ 2 - testFnEval c_sq (pt z)| ≤
        2 * M_f * C_D * δ + ε := fun z ↦ by
      have h1 : |(R z) ^ 2 - (f (pt z)) ^ 2| ≤ 2 * M_f * C_D * δ := by
        rw [show (R z) ^ 2 - (f (pt z)) ^ 2 = (R z - f (pt z)) * (R z + f (pt z)) by ring, abs_mul]
        have hadd : |R z + f (pt z)| ≤ 2 * M_f := by
          linarith [abs_add_le (R z) (f (pt z)), hrw_le z, hMf (pt z)]
        exact (mul_le_mul (hCD z) hadd (abs_nonneg _) (by positivity)).trans_eq (by ring)
      linarith [abs_sub_le ((R z) ^ 2) ((f (pt z)) ^ 2) (testFnEval c_sq (pt z)), hsq (pt z)]
    rw [hdiff, abs_mul, abs_of_pos hδ]
    exact (mul_le_mul_of_nonneg_left (abs_sum_chainState_mul_le hsum j ω hsq_d) hδ.le).trans_eq
      (by ring)
  have hS_rw_sub_f : |S₂ - S₂f| ≤ 2 * M_f * C_D * C_g * δ * M ^ 2 := by
    have hdiff : S₂ - S₂f = ∑ z : Lat d n, ∑ w : Lat d n,
        Y z * Y w * ((R z * R w - f (pt z) * f (pt w)) * K (pt z) (pt w)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hterm : ∀ z w : Lat d n, |(R z * R w - f (pt z) * f (pt w)) * K (pt z) (pt w)| ≤
        2 * M_f * C_D * C_g * δ := fun z w ↦ by
      have hprod : |R z * R w - f (pt z) * f (pt w)| ≤ 2 * M_f * C_D * δ := by
        rw [show R z * R w - f (pt z) * f (pt w) =
          (R z - f (pt z)) * R w + f (pt z) * (R w - f (pt w)) by ring]
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
        linarith [mul_le_mul (hCD z) (hrw_le w) (abs_nonneg _) (by positivity),
          mul_le_mul (hMf (pt z)) (hCD w) (abs_nonneg _) hMf_nn]
      rw [abs_mul]
      exact (mul_le_mul hprod (htc_le (pt z) (pt w)) (abs_nonneg _) (by positivity)).trans_eq
        (by ring)
    rw [hdiff]; exact abs_sum_chainState_double_mul_le hsum j ω hterm
  have hS_tail : |S₂f - S₂hf| ≤ ε * M ^ 2 := by
    have hmain : S₂hf = ∑ z : Lat d n, ∑ w : Lat d n,
        Y z * Y w * f (pt z) * f (pt w) * ∑ m ∈ Finset.range N, h m (pt z) * h m (pt w) := by
      rw [show S₂hf = ∑ m ∈ Finset.range N,
          (chainPair d n μ C_g h (fun x ↦ h m x * f x) j ω) ^ 2 from
        Fin.sum_univ_eq_sum_range
          (fun m ↦ (chainPair d n μ C_g h (fun x ↦ h m x * f x) j ω) ^ 2) N]
      have hstep : ∀ m, (chainPair d n μ C_g h (fun x ↦ h m x * f x) j ω) ^ 2 =
          ∑ z : Lat d n, ∑ w : Lat d n,
            Y z * Y w * f (pt z) * f (pt w) * (h m (pt z) * h m (pt w)) := fun m ↦ by
        rw [sq]; change (∑ z : Lat d n, Y z * (h m (pt z) * f (pt z))) *
          (∑ w : Lat d n, Y w * (h m (pt w) * f (pt w))) = _
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hstep]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum]
    have hsplit : S₂f - S₂hf = ∑ z : Lat d n, ∑ w : Lat d n, Y z * Y w *
        (f (pt z) * f (pt w) * ∑ m ∈ Finset.Ico N (n + 1), h m (pt z) * h m (pt w)) := by
      rw [hmain, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      have htc : K (pt z) (pt w) = (∑ m ∈ Finset.range N, h m (pt z) * h m (pt w)) +
          ∑ m ∈ Finset.Ico N (n + 1), h m (pt z) * h m (pt w) := by
        rw [show K (pt z) (pt w) = ∑ m ∈ Finset.range (n + 1), h m (pt z) * h m (pt w) from
          Fin.sum_univ_eq_sum_range (fun m ↦ h m (pt z) * h m (pt w)) (n + 1),
          Finset.sum_range_add_sum_Ico _ (by omega)]
      rw [htc]; ring
    rw [hsplit]
    exact abs_sum_chainState_double_mul_le hsum j ω fun z w ↦ htail (n + 1) (by omega) (pt z) (pt w)
  have hS_mode : |S₂hf - S₂m| ≤ ε * (2 * (Real.sqrt C_g * M_f) + 1) * M ^ 2 := by
    refine abs_sum_sq_sub_sum_sq_le hε.le hε1 hM (by positivity)
      (fun m ↦ abs_chainPair_le (μ := μ) hsum (fun x ↦ by
        rw [abs_mul]; exact mul_le_mul (abs_mode_le_sqrt hsum m.1 x) (hMf x)
          (abs_nonneg _) (Real.sqrt_nonneg _)) j ω)
      (fun m ↦ by
        have heq : chainPair d n μ C_g h (fun x ↦ h m.1 x * f x) j ω -
            chainPair d n μ C_g h (testFnEval (c_m m)) j ω =
            chainPair d n μ C_g h (fun x ↦ h m.1 x * f x - testFnEval (c_m m) x) j ω := by
          change (∑ z : Lat d n, Y z * (h m.1 (pt z) * f (pt z))) -
            (∑ z : Lat d n, Y z * testFnEval (c_m m) (pt z)) = _
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [heq]; exact abs_chainPair_le (μ := μ) hsum (hm m) j ω)
  have hT2 : |δ * S₂ - δ * S₂m| ≤
      δ * (2 * M_f * C_D * C_g * δ + ε * (2 + 2 * Real.sqrt C_g * M_f)) * M ^ 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos hδ]
    have hle : |S₂ - S₂m| ≤
        (2 * M_f * C_D * C_g * δ + ε * (2 + 2 * Real.sqrt C_g * M_f)) * M ^ 2 := by
      linarith [abs_sub_le S₂ S₂f S₂m, abs_sub_le S₂f S₂hf S₂m]
    exact (mul_le_mul_of_nonneg_left hle hδ.le).trans_eq (by ring)
  have hT3 : |δ ^ 2 * S₃| ≤ δ * (M_f ^ 2 * C_g * δ) * M := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hδ)]
    have hterm : ∀ z : Lat d n, |(R z) ^ 2 * K (pt z) (pt z)| ≤ M_f ^ 2 * C_g := fun z ↦ by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hrw_le z) 2) (htc_le _ _)
        (abs_nonneg _) (sq_nonneg M_f)
    have heq : S₃ = ∑ z : Lat d n, Y z * ((R z) ^ 2 * K (pt z) (pt z)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]
    exact (mul_le_mul_of_nonneg_left (abs_sum_chainState_mul_le hsum j ω hterm)
      (sq_nonneg δ)).trans_eq (by ring)
  have hqdef : chainQVInc d n μ C_g h f j ω -
      (δ * chainPair d n μ C_g h (testFnEval c_sq) j ω + δ * S₂m) =
      (δ * S₁ - δ * chainPair d n μ C_g h (testFnEval c_sq) j ω) + (δ * S₂ - δ * S₂m) +
      (δ ^ 2 * S₃) := by
    change (δ * S₁ + δ * S₂ + δ ^ 2 * S₃) - _ = _; ring
  have hcomb : |chainQVInc d n μ C_g h f j ω -
      (δ * chainPair d n μ C_g h (testFnEval c_sq) j ω + δ * S₂m)| ≤
      δ * ((2 * M_f * C_D + M_f ^ 2 * C_g) * δ + ε) * M +
      δ * (2 * M_f * C_D * C_g * δ + ε * (2 + 2 * Real.sqrt C_g * M_f)) * M ^ 2 := by
    rw [hqdef]
    linarith [abs_add_le ((δ * S₁ - δ * chainPair d n μ C_g h (testFnEval c_sq) j ω) +
      (δ * S₂ - δ * S₂m)) (δ ^ 2 * S₃),
      abs_add_le (δ * S₁ - δ * chainPair d n μ C_g h (testFnEval c_sq) j ω) (δ * S₂ - δ * S₂m)]
  have hC1 : (2 * M_f * C_D + M_f ^ 2 * C_g) * δ ≤ ε := by
    have : 0 ≤ 2 * M_f * C_D * C_g * δ := by positivity
    linarith
  have hC2 : 2 * M_f * C_D * C_g * δ ≤ ε := by
    have : 0 ≤ (2 * M_f * C_D + M_f ^ 2 * C_g) * δ := by positivity
    linarith
  have h1 : δ * ((2 * M_f * C_D + M_f ^ 2 * C_g) * δ + ε) * M ≤ δ * (2 * ε) * (1 + M ^ 4) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hδ.le) hM).trans
      (mul_le_mul_of_nonneg_left (chainMass_le_one_add_pow_four hM) (by positivity))
  have h2 : δ * (2 * M_f * C_D * C_g * δ + ε * (2 + 2 * Real.sqrt C_g * M_f)) * M ^ 2 ≤
      δ * (ε * (3 + 2 * Real.sqrt C_g * M_f)) * (1 + M ^ 4) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hδ.le)
      (sq_nonneg M)).trans (mul_le_mul_of_nonneg_left (sq_le_one_add_pow_four M) (by positivity))
  linarith

private lemma eventually_le_of_tendsto_zero_nonneg {f : ℕ → ℝ} (ht : Tendsto f atTop (𝓝 0))
    (hf : ∀ n, 0 ≤ f n) {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop, f n ≤ η := by
  filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp ht η hη)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf n)] at hn; exact hn.le

private lemma measurable_intervalIntegral_chainInterp {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (c : TestFnCode d) (t : ℝ≥0) :
    Measurable (fun ω : ChainΩ d n ↦
      ∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c) u ω) := by
  have heq : (fun ω : ChainΩ d n ↦
      ∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c) u ω) = fun ω ↦
      sliceIntegral (Nat.floor (t : ℝ)) 0 (t : ℝ)
        (chainPathSlice d n μ C_g h (testFnEval c) (Nat.floor (t : ℝ)) ω) :=
    funext fun ω ↦ (sliceIntegral_chainPathSlice le_rfl (NNReal.coe_nonneg t)
      (Nat.lt_floor_add_one (t : ℝ)).le ω).symm
  rw [heq]; exact (continuous_sliceIntegral _ 0 (t : ℝ)).measurable.comp
    (measurable_chainPathSlice d n μ C_g h (testFnEval c) _)

private lemma measurable_intervalIntegral_chainInterp_sq {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (c : TestFnCode d) (t : ℝ≥0) :
    Measurable (fun ω : ChainΩ d n ↦
      ∫ u in (0 : ℝ)..(t : ℝ), (chainInterp d n μ C_g h (testFnEval c) u ω) ^ 2) := by
  have heq : (fun ω : ChainΩ d n ↦
      ∫ u in (0 : ℝ)..(t : ℝ), (chainInterp d n μ C_g h (testFnEval c) u ω) ^ 2) = fun ω ↦
      sliceSqIntegral (Nat.floor (t : ℝ)) 0 (t : ℝ)
        (chainPathSlice d n μ C_g h (testFnEval c) (Nat.floor (t : ℝ)) ω) :=
    funext fun ω ↦ (sliceSqIntegral_chainPathSlice le_rfl (NNReal.coe_nonneg t)
      (Nat.lt_floor_add_one (t : ℝ)).le ω).symm
  rw [heq]; exact (continuous_sliceSqIntegral _ 0 (t : ℝ)).measurable.comp
    (measurable_chainPathSlice d n μ C_g h (testFnEval c) _)

private lemma integrable_finsetSum_chainPair_sq {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) :
    Integrable (fun ω ↦
      ∑ j ∈ Finset.range k, timeStep d n C_g * (chainPair d n μ C_g h f j ω) ^ 2)
      (chainP d n) := by
  set δ := timeStep d n C_g; have hδ : 0 < δ := timeStep_pos d n C_g
  obtain ⟨Br, _, hbr⟩ := exists_abs_chainPair_range_le (d := d) (n := n) μ hsum f k
  refine Integrable.of_bound (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul
    ((measurable_chainPair d n μ C_g h f j).pow_const 2)).aestronglyMeasurable
    ((k : ℝ) * δ * Br ^ 2) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      calc ∑ j ∈ Finset.range k, δ * (chainPair d n μ C_g h f j ω) ^ 2
          ≤ ∑ _j ∈ Finset.range k, δ * Br ^ 2 := Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hbr j (Finset.mem_range.mp hj) ω) 2) hδ.le
        _ = (k : ℝ) * δ * Br ^ 2 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)

private lemma integrable_finsetSum_chainPair_sum_sq {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) :
    Integrable (fun ω ↦
      (∑ j ∈ Finset.range k, timeStep d n C_g * chainPair d n μ C_g h f j ω) ^ 2)
      (chainP d n) := by
  set δ := timeStep d n C_g; have hδ : 0 < δ := timeStep_pos d n C_g
  obtain ⟨Br, _, hbr⟩ := exists_abs_chainPair_range_le (d := d) (n := n) μ hsum f k
  refine Integrable.of_bound ((Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (measurable_chainPair d n μ C_g h f j)).pow_const 2).aestronglyMeasurable
    (((k : ℝ) * δ * Br) ^ 2) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans ?_) 2
      calc ∑ j ∈ Finset.range k, |δ * chainPair d n μ C_g h f j ω|
          ≤ ∑ _j ∈ Finset.range k, δ * Br := Finset.sum_le_sum fun j hj ↦ by
            rw [abs_mul, abs_of_pos hδ]
            exact mul_le_mul_of_nonneg_left (hbr j (Finset.mem_range.mp hj) ω) hδ.le
        _ = (k : ℝ) * δ * Br := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)

private lemma integral_chainQV_sub_approxQV_abs_lim {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g M_f : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (c_f c_sq : TestFnCode d) (hMf : ∀ x, |testFnEval c_f x| ≤ M_f)
    {N : ℕ} (c_m : Fin N → TestFnCode d) (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hsq : ∀ x, |(testFnEval c_f x) ^ 2 - testFnEval c_sq x| ≤ ε)
    (hm : ∀ m : Fin N, ∀ x,
      |h m.1 x * testFnEval c_f x - testFnEval (c_m m) x| ≤ ε / ((N : ℝ) + 1))
    (htail : ∀ r ≥ N, ∀ x y,
      |testFnEval c_f x * testFnEval c_f y * ∑ m ∈ Finset.Ico N r, h m x * h m y| ≤ ε) :
    ∀ᶠ n in atTop,
      Integrable (fun ω ↦ |chainQV d n μ C_g h (testFnEval c_f)
          (Nat.ceil ((t : ℝ) / timeStep d n C_g)) ω -
        pathApproxQV c_sq c_m t (chainToPath d n μ C_g h ω)|) (chainP d n) ∧
      ∫ ω, |chainQV d n μ C_g h (testFnEval c_f) (Nat.ceil ((t : ℝ) / timeStep d n C_g)) ω -
        pathApproxQV c_sq c_m t (chainToPath d n μ C_g h ω)| ∂chainP d n ≤
        (6 + 2 * Real.sqrt C_g * M_f) * ((t : ℝ) + 1) *
          massMomentBound μ C_g (Nat.floor (t : ℝ) + 1) * ε := by
  set B₄ := massMomentBound μ C_g (Nat.floor (t : ℝ) + 1)
  have hB₄ : 0 < B₄ := massMomentBound_pos μ C_g (Nat.floor (t : ℝ) + 1)
  have hCg : 0 ≤ C_g := by simpa using hsum 0 0
  have htrunc := abs_sum_modes_mul_le hsum hCg
  have hMf_nn : 0 ≤ M_f := (abs_nonneg _).trans (hMf 0)
  obtain ⟨C_D, hCD_nn, hCD⟩ := exists_abs_rwOp_sub_self_le_timeStep C_g c_f
  set E_coeff : ℝ := 2 * M_f * C_D + 2 * M_f * C_D * C_g + M_f ^ 2 * C_g
  have hev_δ := eventually_le_of_tendsto_zero_nonneg
    (by simpa only [mul_zero] using (tendsto_timeStep_zero d C_g).const_mul E_coeff)
    (fun n ↦ mul_nonneg (by positivity) (timeStep_pos d n C_g).le) hε
  set η : ℝ := ((t : ℝ) + 1) * B₄ * ε / 2; have hη : 0 < η := by positivity
  have hsq_r_tend := (integral_intervalIntegral_chainInterp_sub_riemann_sq_tendsto_zero μ hsum
    htrunc c_sq t).sqrt
  rw [Real.sqrt_zero] at hsq_r_tend
  have hev_sq := eventually_le_of_tendsto_zero_nonneg hsq_r_tend (fun _ ↦ Real.sqrt_nonneg _) hη
  have hm_sum_tend := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun m _ ↦
    integral_intervalIntegral_chainInterp_sq_sub_riemann_abs_tendsto_zero μ hsum htrunc (c_m m) t
  rw [Finset.sum_const_zero] at hm_sum_tend
  have hev_m := eventually_le_of_tendsto_zero_nonneg hm_sum_tend
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hη
  obtain ⟨_, _, hBq_unif⟩ := exists_uniform_pathApproxQV_sq_bound μ hsum htrunc c_sq c_m t
  filter_upwards [Filter.eventually_ge_atTop N, hev_δ, hev_sq, hev_m] with n hnN hδ_sm hsq_e hm_e
  set π := chainToPath d n μ C_g h; set δ := timeStep d n C_g; set k := Nat.ceil ((t : ℝ) / δ)
  have hδ : 0 < δ := timeStep_pos d n C_g
  have hδ1 : δ ≤ 1 := timeStep_le_one d n C_g
  obtain ⟨_, hk_le_td, _, _⟩ := ceil_timeStep_bounds (d := d) (n := n) C_g t
  have hk_le_t1 : (k : ℝ) * δ ≤ (t : ℝ) + 1 := by linarith
  have hap_m : Measurable (fun ω : ChainΩ d n ↦ pathApproxQV c_sq c_m t (π ω)) :=
    (continuous_pathApproxQV c_sq c_m t).measurable.comp (measurable_chainToPath d n μ C_g h)
  have hap_int : Integrable (fun ω ↦ pathApproxQV c_sq c_m t (π ω)) (chainP d n) :=
    ((memLp_two_iff_integrable_sq hap_m.aestronglyMeasurable).mpr (hBq_unif n).1).integrable
      one_le_two
  have hlhs_int : Integrable (fun ω ↦
      |chainQV d n μ C_g h (testFnEval c_f) k ω - pathApproxQV c_sq c_m t (π ω)|) (chainP d n) :=
    ((integrable_chainQV (d := d) (n := n) μ hsum htrunc hMf k).sub hap_int).abs
  refine ⟨hlhs_int, ?_⟩
  let I_sq : ChainΩ d n → ℝ := fun ω ↦
    ∫ u in (0 : ℝ)..(t : ℝ), chainInterp d n μ C_g h (testFnEval c_sq) u ω
  let S_sq : ChainΩ d n → ℝ := fun ω ↦
    ∑ j ∈ Finset.range k, δ * chainPair d n μ C_g h (testFnEval c_sq) j ω
  let Rsq : ChainΩ d n → ℝ := fun ω ↦ I_sq ω - S_sq ω
  let Rm : Fin N → ChainΩ d n → ℝ := fun m ω ↦
    (∫ u in (0 : ℝ)..(t : ℝ), (chainInterp d n μ C_g h (testFnEval (c_m m)) u ω) ^ 2) -
      ∑ j ∈ Finset.range k, δ * (chainPair d n μ C_g h (testFnEval (c_m m)) j ω) ^ 2
  have hI_m := measurable_intervalIntegral_chainInterp (d := d) (n := n) μ (C_g := C_g) (h := h)
    c_sq t
  have hRsq_m : Measurable Rsq := hI_m.sub (Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (measurable_chainPair d n μ C_g h (testFnEval c_sq) j))
  have hRsq_int2 : Integrable (fun ω ↦ (Rsq ω) ^ 2) (chainP d n) := by
    obtain ⟨_, _, hB₁⟩ := exists_uniform_intervalIntegral_pow_four_bound μ hsum htrunc c_sq t
    have hI2 : Integrable (fun ω ↦ (I_sq ω) ^ 2) (chainP d n) :=
      ((integrable_const (1 : ℝ)).add (hB₁ n).1).mono' (hI_m.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact sq_le_one_add_pow_four _)
    have hS2 := integrable_finsetSum_chainPair_sum_sq (d := d) (n := n) μ hsum (testFnEval c_sq) k
    exact ((hI2.const_mul 2).add (hS2.const_mul 2)).mono' (hRsq_m.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Rsq, Pi.add_apply]
        nlinarith [sq_nonneg (I_sq ω + S_sq ω)])
  have hRsq_int1 : Integrable (fun ω ↦ |Rsq ω|) (chainP d n) :=
    ((memLp_two_iff_integrable_sq hRsq_m.aestronglyMeasurable).mpr hRsq_int2).integrable one_le_two
      |>.abs
  have hRm_int1 : ∀ m : Fin N, Integrable (fun ω ↦ |Rm m ω|) (chainP d n) := fun m ↦ by
    obtain ⟨_, _, hBm⟩ := exists_uniform_intervalIntegral_sq_sq_bound μ hsum htrunc (c_m m) t
    have hmI := measurable_intervalIntegral_chainInterp_sq (d := d) (n := n) μ (C_g := C_g)
      (h := h) (c_m m) t
    have hI1 : Integrable (fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ),
        (chainInterp d n μ C_g h (testFnEval (c_m m)) u ω) ^ 2) (chainP d n) :=
      ((memLp_two_iff_integrable_sq hmI.aestronglyMeasurable).mpr (hBm n).1).integrable one_le_two
    exact (hI1.sub (integrable_finsetSum_chainPair_sq μ hsum (testFnEval (c_m m)) k)).abs
  have hpw : ∀ ω : ChainΩ d n,
      |chainQV d n μ C_g h (testFnEval c_f) k ω - pathApproxQV c_sq c_m t (π ω)| ≤
      (∑ j ∈ Finset.range k,
        (δ * ε * (5 + 2 * Real.sqrt C_g * M_f)) * (1 + (chainMass d n μ C_g h j ω) ^ 4)) +
      (|Rsq ω| + ∑ m : Fin N, |Rm m ω|) := fun ω ↦ by
    have hrew : chainQV d n μ C_g h (testFnEval c_f) k ω - pathApproxQV c_sq c_m t (π ω) =
        (∑ j ∈ Finset.range k, (chainQVInc d n μ C_g h (testFnEval c_f) j ω -
          (δ * chainPair d n μ C_g h (testFnEval c_sq) j ω +
            δ * ∑ m : Fin N, (chainPair d n μ C_g h (testFnEval (c_m m)) j ω) ^ 2))) -
        (Rsq ω + ∑ m : Fin N, Rm m ω) := by
      rw [pathApproxQV_chainToPath]
      change (∑ j ∈ Finset.range k, chainQVInc d n μ C_g h (testFnEval c_f) j ω) - _ = _
      dsimp only [Rsq, I_sq, S_sq, Rm]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hcomm : ∑ j ∈ Finset.range k, δ * ∑ m : Fin N,
            (chainPair d n μ C_g h (testFnEval (c_m m)) j ω) ^ 2 =
          ∑ m : Fin N, ∑ j ∈ Finset.range k,
            δ * (chainPair d n μ C_g h (testFnEval (c_m m)) j ω) ^ 2 := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      rw [hcomm]; ring
    rw [hrew]
    have h1 : |∑ j ∈ Finset.range k, (chainQVInc d n μ C_g h (testFnEval c_f) j ω -
        (δ * chainPair d n μ C_g h (testFnEval c_sq) j ω +
          δ * ∑ m : Fin N, (chainPair d n μ C_g h (testFnEval (c_m m)) j ω) ^ 2))| ≤
        ∑ j ∈ Finset.range k,
          δ * ε * (5 + 2 * Real.sqrt C_g * M_f) * (1 + (chainMass d n μ C_g h j ω) ^ 4) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
        chainQVInc_step_sub_le hsum c_f c_sq hMf (hCD n) hnN c_m hε hε1 hsq hm htail hδ_sm j ω)
    exact (abs_sub _ _).trans (add_le_add h1 ((abs_add_le (Rsq ω) (∑ m : Fin N, Rm m ω)).trans
      (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))))
  have hsum_mass_int : ∀ j ∈ Finset.range k, Integrable (fun ω ↦
      (δ * ε * (5 + 2 * Real.sqrt C_g * M_f)) * (1 + (chainMass d n μ C_g h j ω) ^ 4))
      (chainP d n) := fun j _ ↦ (integrable_one_add_chainMass_pow_four μ hsum j).const_mul _
  have hsum_mass_all : Integrable (fun ω ↦ ∑ j ∈ Finset.range k,
      (δ * ε * (5 + 2 * Real.sqrt C_g * M_f)) * (1 + (chainMass d n μ C_g h j ω) ^ 4))
      (chainP d n) := integrable_finsetSum _ hsum_mass_int
  have hRm_sum_int : Integrable (fun ω ↦ ∑ m : Fin N, |Rm m ω|) (chainP d n) :=
    integrable_finsetSum _ fun m _ ↦ hRm_int1 m
  have hrem_int : Integrable (fun ω ↦ |Rsq ω| + ∑ m : Fin N, |Rm m ω|) (chainP d n) :=
    hRsq_int1.add hRm_sum_int
  have hrhs_int : Integrable (fun ω ↦ (∑ j ∈ Finset.range k,
      (δ * ε * (5 + 2 * Real.sqrt C_g * M_f)) * (1 + (chainMass d n μ C_g h j ω) ^ 4)) +
      (|Rsq ω| + ∑ m : Fin N, |Rm m ω|)) (chainP d n) := hsum_mass_all.add hrem_int
  have hRsq_le : ∫ ω, |Rsq ω| ∂chainP d n ≤ η :=
    (integral_abs_le_sqrt_sq hRsq_m.aestronglyMeasurable hRsq_int2).trans hsq_e
  calc ∫ ω, |chainQV d n μ C_g h (testFnEval c_f) k ω - pathApproxQV c_sq c_m t (π ω)| ∂chainP d n
      ≤ (∑ j ∈ Finset.range k, (δ * ε * (5 + 2 * Real.sqrt C_g * M_f)) *
          ∫ ω, (1 + (chainMass d n μ C_g h j ω) ^ 4) ∂chainP d n) +
        ((∫ ω, |Rsq ω| ∂chainP d n) + ∑ m : Fin N, ∫ ω, |Rm m ω| ∂chainP d n) := by
        refine (integral_mono hlhs_int hrhs_int hpw).trans_eq ?_
        rw [integral_add hsum_mass_all hrem_int, integral_finsetSum _ hsum_mass_int,
          integral_add hRsq_int1 hRm_sum_int, integral_finsetSum _ fun m _ ↦ hRm_int1 m]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
    _ ≤ (∑ _j ∈ Finset.range k, (δ * ε * (5 + 2 * Real.sqrt C_g * M_f)) * B₄) + (η + η) :=
        add_le_add (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
          (integral_one_add_chainMass_pow_four_le_bound μ hsum htrunc
            (by have := mul_le_mul_of_nonneg_right
                  (Nat.cast_le.mpr (Finset.mem_range.mp hj).le) hδ.le; linarith))
          (by positivity)) (add_le_add hRsq_le hm_e)
    _ = ((k : ℝ) * δ) * (5 + 2 * Real.sqrt C_g * M_f) * B₄ * ε + ((t : ℝ) + 1) * B₄ * ε := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [η]; ring
    _ ≤ ((t : ℝ) + 1) * (5 + 2 * Real.sqrt C_g * M_f) * B₄ * ε + ((t : ℝ) + 1) * B₄ * ε :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hk_le_t1 (by positivity)) hB₄.le) hε.le) le_rfl
    _ = (6 + 2 * Real.sqrt C_g * M_f) * ((t : ℝ) + 1) * B₄ * ε := by ring

/-- Weak-limit quadratic-variation martingale discrepancy bound on `PathSpace d`: for fixed
`c_f` and `s ≤ t`, the past-cylinder expectation of
`((pathApproxMart c_f c_Δ t)^2 - pathApproxQV c_sq c_m t) - ((pathApproxMart c_f c_Δ s)^2 -
pathApproxQV c_sq c_m s)` is bounded linearly in the uniform approximation tolerance `ε ∈ (0, 1]`
with a constant independent of `Φ`, `c_Δ`, `c_sq`, `N`, `c_m`, and `ε`. -/
theorem exists_chain_approxMart_sq_sub_qv_bound {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    {P : Measure (PathSpace d)} {φ : ℕ → ℕ}
    (hlim : IsChainWeakLimit μ C_g h P φ)
    (c_f : TestFnCode d) {s t : ℝ≥0} (hst : s ≤ t) :
    ∃ C ≥ 0, ∀ (Φ : PastCylinder d s) (c_Δ c_sq : TestFnCode d) (N : ℕ)
      (c_m : Fin N → TestFnCode d) {ε : ℝ}, 0 < ε → ε ≤ 1 →
      (∀ x, |Δ (testFnEval c_f) x - testFnEval c_Δ x| ≤ ε) →
      (∀ x, |(testFnEval c_f x) ^ 2 - testFnEval c_sq x| ≤ ε) →
      (∀ m : Fin N, ∀ x,
        |h m.1 x * testFnEval c_f x - testFnEval (c_m m) x| ≤ ε / ((N : ℝ) + 1)) →
      (∀ r ≥ N, ∀ x y,
        |testFnEval c_f x * testFnEval c_f y * ∑ m ∈ Finset.Ico N r, h m x * h m y| ≤ ε) →
      |∫ ω, Φ.eval ω *
        (((pathApproxMart c_f c_Δ t ω) ^ 2 - pathApproxQV c_sq c_m t ω) -
          ((pathApproxMart c_f c_Δ s ω) ^ 2 - pathApproxQV c_sq c_m s ω)) ∂P| ≤
        C * ‖Φ.ψ‖ * ε := by
  obtain ⟨M_f, hMf⟩ := (isBoundedC2_testFnEval c_f).2.1
  have hCg : 0 ≤ C_g := by simpa using hsum 0 0
  have htrunc := abs_sum_modes_mul_le hsum hCg
  have hMf_nn : 0 ≤ M_f := (abs_nonneg _).trans (hMf 0)
  let C_time : ℝ≥0 → ℝ := fun u ↦
    let B₄ := massMomentBound μ C_g (Nat.floor (u : ℝ) + 1)
    let CD := 14 * ((u : ℝ) + 1) ^ 2 * B₄
    let CM := 2 * ((u : ℝ) + 1) * M_f ^ 2 * (1 + 2 * C_g) * B₄
    CD + 2 * Real.sqrt CD * Real.sqrt CM + (6 + 2 * Real.sqrt C_g * M_f) * ((u : ℝ) + 1) * B₄
  have hC_nn : ∀ u : ℝ≥0, 0 ≤ C_time u := fun u ↦ by
    dsimp only [C_time]; have := (massMomentBound_pos μ C_g (Nat.floor (u : ℝ) + 1)).le; positivity
  refine ⟨C_time t + C_time s, add_nonneg (hC_nn t) (hC_nn s),
    fun Φ c_Δ c_sq N c_m {ε} hε hε1 hΔ hsq hm htail ↦ ?_⟩
  set At := pathApproxMart c_f c_Δ t; set As := pathApproxMart c_f c_Δ s
  set Vt := pathApproxQV c_sq c_m t; set Vs := pathApproxQV c_sq c_m s
  let F : PathSpace d → ℝ := fun ω ↦ Φ.eval ω * (((At ω) ^ 2 - Vt ω) - ((As ω) ^ 2 - Vs ω))
  have hF_cont : Continuous F :=
    Φ.continuous.mul ((((continuous_pathApproxMart c_f c_Δ t).pow 2).sub
      (continuous_pathApproxQV c_sq c_m t)).sub
      (((continuous_pathApproxMart c_f c_Δ s).pow 2).sub (continuous_pathApproxQV c_sq c_m s)))
  obtain ⟨BMt, _, hMt4⟩ := exists_uniform_pathApproxMart_pow_four_bound μ hsum htrunc c_f c_Δ t
  obtain ⟨BMs, _, hMs4⟩ := exists_uniform_pathApproxMart_pow_four_bound μ hsum htrunc c_f c_Δ s
  obtain ⟨BQt, _, hQt2⟩ := exists_uniform_pathApproxQV_sq_bound μ hsum htrunc c_sq c_m t
  obtain ⟨BQs, _, hQs2⟩ := exists_uniform_pathApproxQV_sq_bound μ hsum htrunc c_sq c_m s
  have hsq_bd : ∀ r, Integrable (fun ω ↦ (F (chainToPath d (φ r) μ C_g h ω)) ^ 2) (chainP d (φ r)) ∧
      ∫ ω, (F (chainToPath d (φ r) μ C_g h ω)) ^ 2 ∂chainP d (φ r) ≤
        4 * ‖Φ.ψ‖ ^ 2 * (BMt + BQt + BMs + BQs) := fun r ↦ by
    set n := φ r; set π := chainToPath d n μ C_g h
    obtain ⟨h1i, h1l⟩ := hMt4 n; obtain ⟨h2i, h2l⟩ := hQt2 n
    obtain ⟨h3i, h3l⟩ := hMs4 n; obtain ⟨h4i, h4l⟩ := hQs2 n
    have hpw : ∀ ω : ChainΩ d n, (F (π ω)) ^ 2 ≤ 4 * ‖Φ.ψ‖ ^ 2 *
        ((At (π ω)) ^ 4 + (Vt (π ω)) ^ 2 + (As (π ω)) ^ 4 + (Vs (π ω)) ^ 2) := fun ω ↦ by
      dsimp only [F]; rw [mul_pow]
      have hΦ2 : (Φ.eval (π ω)) ^ 2 ≤ ‖Φ.ψ‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Φ.abs_le _) 2
      have h4 : (((At (π ω)) ^ 2 - Vt (π ω)) - ((As (π ω)) ^ 2 - Vs (π ω))) ^ 2 ≤
          4 * ((At (π ω)) ^ 4 + (Vt (π ω)) ^ 2 + (As (π ω)) ^ 4 + (Vs (π ω)) ^ 2) := by
        nlinarith [sq_nonneg (((At (π ω)) ^ 2 - Vt (π ω)) + ((As (π ω)) ^ 2 - Vs (π ω))),
          sq_nonneg ((At (π ω)) ^ 2 + Vt (π ω)), sq_nonneg ((As (π ω)) ^ 2 + Vs (π ω))]
      exact (mul_le_mul hΦ2 h4 (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
    have h12i : Integrable (fun ω ↦ (At (π ω)) ^ 4 + (Vt (π ω)) ^ 2) (chainP d n) := h1i.add h2i
    have h123i : Integrable (fun ω ↦
        (At (π ω)) ^ 4 + (Vt (π ω)) ^ 2 + (As (π ω)) ^ 4) (chainP d n) := h12i.add h3i
    have hrhs : Integrable (fun ω ↦ 4 * ‖Φ.ψ‖ ^ 2 *
        ((At (π ω)) ^ 4 + (Vt (π ω)) ^ 2 + (As (π ω)) ^ 4 + (Vs (π ω)) ^ 2)) (chainP d n) :=
      (h123i.add h4i).const_mul (4 * ‖Φ.ψ‖ ^ 2)
    have hlhs : Integrable (fun ω ↦ (F (π ω)) ^ 2) (chainP d n) := hrhs.mono'
      ((hF_cont.measurable.comp (measurable_chainToPath d n μ C_g h)).pow_const
        2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpw ω)
    refine ⟨hlhs, (integral_mono hlhs hrhs hpw).trans ?_⟩
    rw [integral_const_mul, integral_add h123i h4i, integral_add h12i h3i, integral_add h1i h2i]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have htend := (tendsto_integral_of_weak_tendsto_of_sq_bound hlim hF_cont
    (fun r ↦ (hsq_bd r).1) (fun r ↦ (hsq_bd r).2)).2.2.2
  have hev_Mt := hlim.2.1.tendsto_atTop.eventually
    (integral_approxMart_sub_chainMart_sq_lim μ hsum htrunc c_f c_Δ t hε hΔ)
  have hev_Ms := hlim.2.1.tendsto_atTop.eventually
    (integral_approxMart_sub_chainMart_sq_lim μ hsum htrunc c_f c_Δ s hε hΔ)
  have hev_Qt := hlim.2.1.tendsto_atTop.eventually
    (integral_chainQV_sub_approxQV_abs_lim μ hsum c_f c_sq hMf c_m t hε hε1 hsq hm htail)
  have hev_Qs := hlim.2.1.tendsto_atTop.eventually
    (integral_chainQV_sub_approxQV_abs_lim μ hsum c_f c_sq hMf c_m s hε hε1 hsq hm htail)
  refine le_of_tendsto htend.abs ?_
  filter_upwards [hev_Mt, hev_Ms, hev_Qt, hev_Qs] with r
    ⟨hDt_int, hDt_le⟩ ⟨hDs_int, hDs_le⟩ ⟨hQt_int, hQt_le⟩ ⟨hQs_int, hQs_le⟩
  set n := φ r; set π := chainToPath d n μ C_g h; set δ := timeStep d n C_g
  set k₁ := Nat.ceil ((s : ℝ) / δ); set k₂ := Nat.ceil ((t : ℝ) / δ)
  have hδ : 0 < δ := timeStep_pos d n C_g
  have hk12 : k₁ ≤ k₂ :=
    Nat.ceil_mono (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr hst) hδ.le)
  have hk1_ge : (s : ℝ) ≤ (k₁ : ℝ) * δ := (ceil_timeStep_bounds (d := d) (n := n) C_g s).1
  have hΦ_meas : Measurable (fun ω : ChainΩ d n ↦ Φ.eval (π ω)) :=
    Φ.continuous.measurable.comp (measurable_chainToPath d n μ C_g h)
  let Mku : ℝ≥0 → ChainΩ d n → ℝ := fun u ω ↦
    chainMart d n μ C_g h (testFnEval c_f) (Nat.ceil ((u : ℝ) / δ)) ω
  let Qku : ℝ≥0 → ChainΩ d n → ℝ := fun u ω ↦
    chainQV d n μ C_g h (testFnEval c_f) (Nat.ceil ((u : ℝ) / δ)) ω
  have hmart0 : ∫ ω, Φ.eval (π ω) *
      (((Mku t ω) ^ 2 - Qku t ω) - ((Mku s ω) ^ 2 - Qku s ω)) ∂chainP d n = 0 :=
    integral_past_mul_chainMart_sq_sub_chainQV μ hsum htrunc hMf hk12
      (fun ω ↦ Φ.eval (π ω)) hΦ_meas ⟨‖Φ.ψ‖, fun ω ↦ Φ.abs_le _⟩
      (fun ω₁ ω₂ heq ↦ Φ.depends_on_past μ C_g h hk1_ge heq)
  have htime_err : ∀ (u : ℝ≥0) (Au Vu : PathSpace d → ℝ), Continuous Au → Continuous Vu →
      Integrable (fun ω ↦ (Au (π ω) - Mku u ω) ^ 2) (chainP d n) →
      (∫ ω, (Au (π ω) - Mku u ω) ^ 2 ∂chainP d n ≤
          14 * ((u : ℝ) + 1) ^ 2 * massMomentBound μ C_g (Nat.floor (u : ℝ) + 1) * ε ^ 2) →
      Integrable (fun ω ↦ |Qku u ω - Vu (π ω)|) (chainP d n) →
      (∫ ω, |Qku u ω - Vu (π ω)| ∂chainP d n ≤ (6 + 2 * Real.sqrt C_g * M_f) * ((u : ℝ) + 1) *
          massMomentBound μ C_g (Nat.floor (u : ℝ) + 1) * ε) →
      Integrable (fun ω ↦ Φ.eval (π ω) *
        (((Au (π ω)) ^ 2 - Vu (π ω)) - ((Mku u ω) ^ 2 - Qku u ω))) (chainP d n) ∧
      |∫ ω, Φ.eval (π ω) *
        (((Au (π ω)) ^ 2 - Vu (π ω)) - ((Mku u ω) ^ 2 - Qku u ω)) ∂chainP d n| ≤
        C_time u * ‖Φ.ψ‖ * ε := by
    intro u Au Vu hAu_c hVu_c hDu_int hDu_le hQu_int hQu_le
    set B₄u := massMomentBound μ C_g (Nat.floor (u : ℝ) + 1)
    have hB₄u := (massMomentBound_pos μ C_g (Nat.floor (u : ℝ) + 1)).le
    obtain ⟨hMu_int, hMu_le⟩ := integral_chainMart_sq_le (n := n) μ hsum c_f hMf u
    let Du : ChainΩ d n → ℝ := fun ω ↦ Au (π ω) - Mku u ω
    have hMu_m := measurable_chainMart d n μ C_g h (testFnEval c_f) (Nat.ceil ((u : ℝ) / δ))
    have hDu_m : Measurable Du :=
      (hAu_c.measurable.comp (measurable_chainToPath d n μ C_g h)).sub hMu_m
    have hDM := abs_integral_mul_le_sqrt
      (continuous_abs.measurable.comp hDu_m).aestronglyMeasurable
      (continuous_abs.measurable.comp hMu_m).aestronglyMeasurable
      (by simpa only [Function.comp_apply, sq_abs] using hDu_int)
      (by simpa only [Function.comp_apply, sq_abs] using hMu_int)
    have hDM_le : ∫ ω, |Du ω| * |Mku u ω| ∂chainP d n ≤
        Real.sqrt (14 * ((u : ℝ) + 1) ^ 2 * B₄u) *
          Real.sqrt (2 * ((u : ℝ) + 1) * M_f ^ 2 * (1 + 2 * C_g) * B₄u) * ε := by
      have hcs := hDM.2; simp only [Function.comp_apply, sq_abs] at hcs
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))] at hcs
      refine hcs.trans ((mul_le_mul (Real.sqrt_le_sqrt hDu_le) (Real.sqrt_le_sqrt hMu_le)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le]; ring
    have hdom_int : Integrable (fun ω ↦ ‖Φ.ψ‖ * ((Du ω) ^ 2 + 2 * (|Du ω| * |Mku u ω|) +
        |Qku u ω - Vu (π ω)|)) (chainP d n) :=
      ((hDu_int.add (hDM.1.const_mul 2)).add hQu_int).const_mul ‖Φ.ψ‖
    have hpw_u : ∀ ω : ChainΩ d n,
        |Φ.eval (π ω) * (((Au (π ω)) ^ 2 - Vu (π ω)) - ((Mku u ω) ^ 2 - Qku u ω))| ≤
        ‖Φ.ψ‖ * ((Du ω) ^ 2 + 2 * (|Du ω| * |Mku u ω|) + |Qku u ω - Vu (π ω)|) := fun ω ↦ by
      rw [abs_mul]; refine mul_le_mul (Φ.abs_le _) ?_ (abs_nonneg _) (norm_nonneg _)
      rw [show ((Au (π ω)) ^ 2 - Vu (π ω)) - ((Mku u ω) ^ 2 - Qku u ω) =
        ((Du ω) ^ 2 + 2 * (Du ω * Mku u ω)) + (Qku u ω - Vu (π ω)) by dsimp only [Du]; ring]
      have h2 := abs_add_le ((Du ω) ^ 2) (2 * (Du ω * Mku u ω))
      rw [abs_of_nonneg (sq_nonneg (Du ω)), abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_mul] at h2
      linarith [abs_add_le ((Du ω) ^ 2 + 2 * (Du ω * Mku u ω)) (Qku u ω - Vu (π ω))]
    have hmeas_u : Measurable (fun ω : ChainΩ d n ↦ Φ.eval (π ω) *
        (((Au (π ω)) ^ 2 - Vu (π ω)) - ((Mku u ω) ^ 2 - Qku u ω))) :=
      hΦ_meas.mul ((((hAu_c.measurable.comp (measurable_chainToPath d n μ C_g h)).pow_const 2
        ).sub (hVu_c.measurable.comp (measurable_chainToPath d n μ C_g h))).sub
        ((hMu_m.pow_const 2).sub
          (measurable_chainQV d n μ C_g h (testFnEval c_f) (Nat.ceil ((u : ℝ) / δ)))))
    have hint_u := hdom_int.mono' hmeas_u.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hpw_u ω)
    have hDu_le' : ∫ ω, (Du ω) ^ 2 ∂chainP d n ≤ 14 * ((u : ℝ) + 1) ^ 2 * B₄u * ε :=
      hDu_le.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    refine ⟨hint_u, (abs_integral_le_integral_abs).trans ?_⟩
    calc ∫ ω, |Φ.eval (π ω) * (((Au (π ω)) ^ 2 - Vu (π ω)) -
          ((Mku u ω) ^ 2 - Qku u ω))| ∂chainP d n
        ≤ ‖Φ.ψ‖ * ((∫ ω, (Du ω) ^ 2 ∂chainP d n) + 2 * (∫ ω, |Du ω| * |Mku u ω| ∂chainP d n) +
            ∫ ω, |Qku u ω - Vu (π ω)| ∂chainP d n) := by
          refine (integral_mono hint_u.abs hdom_int hpw_u).trans_eq ?_
          have hDM2 : Integrable (fun ω ↦ 2 * (|Du ω| * |Mku u ω|)) (chainP d n) :=
            hDM.1.const_mul 2
          have hDuM : Integrable (fun ω ↦ (Du ω) ^ 2 + 2 * (|Du ω| * |Mku u ω|)) (chainP d n) :=
            hDu_int.add hDM2
          rw [integral_const_mul, integral_add hDuM hQu_int, integral_add hDu_int hDM2,
            integral_const_mul]
      _ ≤ ‖Φ.ψ‖ * (C_time u * ε) :=
          mul_le_mul_of_nonneg_left (by dsimp only [C_time]; linarith) (norm_nonneg _)
      _ = C_time u * ‖Φ.ψ‖ * ε := by ring
  obtain ⟨ht_int, ht_le⟩ := htime_err t At Vt (continuous_pathApproxMart c_f c_Δ t)
    (continuous_pathApproxQV c_sq c_m t) hDt_int hDt_le hQt_int hQt_le
  obtain ⟨hs_int, hs_le⟩ := htime_err s As Vs (continuous_pathApproxMart c_f c_Δ s)
    (continuous_pathApproxQV c_sq c_m s) hDs_int hDs_le hQs_int hQs_le
  have hΦM_int : Integrable (fun ω ↦ Φ.eval (π ω) *
      (((Mku t ω) ^ 2 - Qku t ω) - ((Mku s ω) ^ 2 - Qku s ω))) (chainP d n) :=
    (((integrable_chainMart_sq μ hsum (testFnEval c_f) k₂).sub
        (integrable_chainQV μ hsum htrunc hMf k₂)).sub
      ((integrable_chainMart_sq μ hsum (testFnEval c_f) k₁).sub
        (integrable_chainQV μ hsum htrunc hMf k₁))).bdd_mul
      hΦ_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact Φ.abs_le _)
  let gt : ChainΩ d n → ℝ := fun ω ↦
    Φ.eval (π ω) * (((At (π ω)) ^ 2 - Vt (π ω)) - ((Mku t ω) ^ 2 - Qku t ω))
  let gs : ChainΩ d n → ℝ := fun ω ↦
    Φ.eval (π ω) * (((As (π ω)) ^ 2 - Vs (π ω)) - ((Mku s ω) ^ 2 - Qku s ω))
  have hrewrite : (fun ω ↦ F (π ω)) = fun ω ↦ Φ.eval (π ω) *
      (((Mku t ω) ^ 2 - Qku t ω) - ((Mku s ω) ^ 2 - Qku s ω)) + (gt ω - gs ω) := by
    ext ω; dsimp only [F, gt, gs]; ring
  have hsub_int : Integrable (fun ω ↦ gt ω - gs ω) (chainP d n) := ht_int.sub hs_int
  rw [hrewrite, integral_add hΦM_int hsub_int, hmart0, zero_add, integral_sub ht_int hs_int]
  exact (abs_sub _ _).trans ((add_le_add ht_le hs_le).trans_eq (by ring))

end QuadVarLimit

end PaperLib.ProbabilityTheory
