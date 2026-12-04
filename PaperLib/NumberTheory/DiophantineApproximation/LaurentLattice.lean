module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Lifted-Triangle Combinatorics, Lattice Diamonds, and Sylvester Potential Bounds

This module establishes the combinatorial, lattice-point, and Sylvester resultant degree
machinery for the Laurent–Mignotte–Nesterenko two-logarithm interpolation determinant:

* `LaurentZero.liftedTriDeg`, `LaurentZero.liftedTriSet`: lifted-triangle degree profile
  $d_l = q \min(l, 2 M - l) + c_0$ and index set $\mathcal{I}(M, q, c_0)$ with exact
  cardinality $N = q M^2 + (2 M + 1)(c_0 + 1)$ and exact degree-moment identities.
* `LaurentZero.latticeDiamond`, `LaurentZero.card_latticeDiamond_ge`: weighted lattice diamond
  $\Omega_T(a_1, a_2)$ and the unified cardinality lower bound
  $\lvert \Omega_T(a_1, a_2) \rvert \ge 2 L + 1$ for
  $T \ge (\sqrt{L + 1} + \tfrac{1}{2}) \sqrt{a_1 a_2}$.
* `LaurentZero.sumMinCap`, `LaurentZero.sylvester_natDegree_le`: exact LP-dual potential bound
  on the $X$-degree of the $Y$-resultant of two lifted-triangle bivariate polynomials.
-/

public section

open Polynomial Finset

namespace LaurentZero

/-! ### Lifted-Triangle Index Set and Exact Combinatorial Identities -/

/-- Lifted-triangle $X$-degree bound $d_l = q \min(l, 2 M - l) + c_0$ at $Y$-slice $l$. -/
def liftedTriDeg (M q c₀ l : ℕ) : ℕ :=
  q * min l (2 * M - l) + c₀

/-- Defining formula for `liftedTriDeg M q c₀ l`. -/
@[simp]
theorem liftedTriDeg_def (M q c₀ l : ℕ) :
    liftedTriDeg M q c₀ l = q * min l (2 * M - l) + c₀ := by
  rw [liftedTriDeg]

/-- Pure lifted-triangle bivariate index set
$\mathcal{I}(M, q, c_0) = \{(k, l) \in \mathbb{N}^2 : l \le 2 M,\; k \le d_l\}$. -/
def liftedTriSet (M q c₀ : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (2 * M + 1)).biUnion fun l ↦
    (Finset.range (liftedTriDeg M q c₀ l + 1)).image (fun k ↦ (k, l))

/-- Membership characterization for the lifted-triangle index set `liftedTriSet M q c₀`. -/
@[simp]
theorem mem_liftedTriSet {M q c₀ : ℕ} {p : ℕ × ℕ} :
    p ∈ liftedTriSet M q c₀ ↔ p.2 ≤ 2 * M ∧ p.1 ≤ liftedTriDeg M q c₀ p.2 := by
  simp only [liftedTriSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨l, hl, k, hk, rfl⟩
    exact ⟨by omega, by dsimp only; omega⟩
  · rintro ⟨h2, h1⟩
    exact ⟨p.2, by omega, p.1, by omega, rfl⟩

/-- Exact sum $\sum_{l=0}^{2M} \min(l, 2 M - l) = M^2$. -/
theorem sum_min_sym (M : ℕ) :
    ∑ l ∈ Finset.range (2 * M + 1), min l (2 * M - l) = M ^ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hsplit : ∑ l ∈ Finset.range (2 * (M + 1) + 1), min l (2 * (M + 1) - l) =
        ∑ l ∈ Finset.range (2 * M + 1), min l (2 * (M + 1) - l) +
          min (2 * M + 1) 1 + min (2 * M + 2) 0 := by
      rw [show 2 * (M + 1) + 1 = (2 * M + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      simp [show 2 * (M + 1) - (2 * M + 1) = 1 by omega,
        show 2 * (M + 1) - (2 * M + 2) = 0 by omega]
    rw [hsplit]
    have hlow : ∑ l ∈ Finset.range (2 * M + 1), min l (2 * (M + 1) - l) =
        ∑ l ∈ Finset.range (M + 1), l +
          ∑ l ∈ Finset.Ico (M + 1) (2 * M + 1), (2 * M + 2 - l) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : M + 1 ≤ 2 * M + 1)]
      congr 1
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [Finset.mem_range] at hl; omega
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [Finset.mem_Ico] at hl; omega
    have hprev : ∑ l ∈ Finset.range (2 * M + 1), min l (2 * M - l) =
        ∑ l ∈ Finset.range (M + 1), l +
          ∑ l ∈ Finset.Ico (M + 1) (2 * M + 1), (2 * M - l) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : M + 1 ≤ 2 * M + 1)]
      congr 1
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [Finset.mem_range] at hl; omega
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [Finset.mem_Ico] at hl; omega
    have hdiff : ∑ l ∈ Finset.Ico (M + 1) (2 * M + 1), (2 * M + 2 - l) =
        ∑ l ∈ Finset.Ico (M + 1) (2 * M + 1), (2 * M - l) + 2 * M := by
      have hterm : ∀ l ∈ Finset.Ico (M + 1) (2 * M + 1),
          2 * M + 2 - l = (2 * M - l) + 2 := fun l hl ↦ by
        rw [Finset.mem_Ico] at hl; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
        smul_eq_mul]
      have hcard : 2 * M + 1 - (M + 1) = M := by omega
      rw [hcard]; ring
    have hmin1 : min (2 * M + 1) 1 = 1 := by omega
    have hmin0 : min (2 * M + 2) 0 = 0 := by omega
    rw [hlow, hdiff, hmin1, hmin0]
    rw [hprev] at ih
    nlinarith

/-- Exact quadratic sum $3 \sum_{l=0}^{2M} \min(l, 2 M - l)^2 = 2 M^3 + M$. -/
theorem three_mul_sum_min_sym_sq (M : ℕ) :
    3 * ∑ l ∈ Finset.range (2 * M + 1), min l (2 * M - l) ^ 2 = 2 * M ^ 3 + M := by
  have hsq : 6 * ∑ j ∈ Finset.range M, j ^ 2 + 3 * M ^ 2 = 2 * M ^ 3 + M := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      nlinarith
  have hsym : ∑ l ∈ Finset.range (2 * M + 1), min l (2 * M - l) ^ 2 =
      2 * (∑ j ∈ Finset.range M, j ^ 2) + M ^ 2 := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : M ≤ 2 * M + 1)]
    have h1 : ∑ l ∈ Finset.range M, min l (2 * M - l) ^ 2 = ∑ j ∈ Finset.range M, j ^ 2 :=
      Finset.sum_congr rfl fun l hl ↦ by rw [Finset.mem_range] at hl; congr 1; omega
    have h2 : ∑ l ∈ Finset.Ico M (2 * M + 1), min l (2 * M - l) ^ 2 =
        M ^ 2 + ∑ j ∈ Finset.range M, j ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)]
      have hM : min M (2 * M - M) ^ 2 = M ^ 2 := by congr 1; omega
      rw [hM]
      congr 1
      refine Finset.sum_nbij' (fun l ↦ 2 * M - l) (fun j ↦ 2 * M - j) ?_ ?_ ?_ ?_ ?_
      · intro l hl
        simp only [Finset.mem_erase, Finset.mem_Ico] at hl
        rw [Finset.mem_range]; omega
      · intro j hj
        rw [Finset.mem_range] at hj
        simp only [Finset.mem_erase, Finset.mem_Ico]
        omega
      · intro l hl
        simp only [Finset.mem_erase, Finset.mem_Ico] at hl
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        omega
      · intro l hl
        simp only [Finset.mem_erase, Finset.mem_Ico] at hl
        congr 1; omega
    rw [h1, h2]; ring
  rw [hsym]
  omega

/-- Exact cardinality $\lvert \mathcal{I}(M, q, c_0) \rvert = q M^2 + (2 M + 1)(c_0 + 1)$. -/
theorem card_liftedTriSet (M q c₀ : ℕ) :
    (liftedTriSet M q c₀).card = q * M ^ 2 + (2 * M + 1) * (c₀ + 1) := by
  rw [liftedTriSet, Finset.card_biUnion]
  · have hterm : ∀ l ∈ Finset.range (2 * M + 1),
        ((Finset.range (liftedTriDeg M q c₀ l + 1)).image (fun k ↦ (k, l))).card =
          liftedTriDeg M q c₀ l + 1 := fun l _ ↦ by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1), Finset.card_range]
    rw [Finset.sum_congr rfl hterm]
    simp only [liftedTriDeg, add_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, sum_min_sym,
      Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  · intro l₁ _ l₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).2.symm

/-- Exact sum of degree bounds $\sum_{l=0}^{2M} d_l = q M^2 + (2 M + 1) c_0$. -/
theorem sum_liftedTriDeg (M q c₀ : ℕ) :
    ∑ l ∈ Finset.range (2 * M + 1), liftedTriDeg M q c₀ l = q * M ^ 2 + (2 * M + 1) * c₀ := by
  simp only [liftedTriDeg, Finset.sum_add_distrib, ← Finset.mul_sum, sum_min_sym,
    Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Exact sum of squared degree bounds. -/
theorem three_mul_sum_liftedTriDeg_sq (M q c₀ : ℕ) :
    3 * ∑ l ∈ Finset.range (2 * M + 1), liftedTriDeg M q c₀ l ^ 2 =
      q ^ 2 * (2 * M ^ 3 + M) + 6 * q * c₀ * M ^ 2 + 3 * (2 * M + 1) * c₀ ^ 2 := by
  have hexp : ∀ l, liftedTriDeg M q c₀ l ^ 2 =
      q ^ 2 * min l (2 * M - l) ^ 2 + 2 * q * c₀ * min l (2 * M - l) + c₀ ^ 2 := fun l ↦ by
    simp only [liftedTriDeg]; ring
  simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_min_sym, Finset.sum_const,
    Finset.card_range, smul_eq_mul]
  have h2 := three_mul_sum_min_sym_sq M
  nlinarith

/-- Exact $k$-degree sum $2 \sum_{(k, l) \in \mathcal{I}} k = \sum_{l=0}^{2M} (d_l^2 + d_l)$. -/
theorem two_mul_sum_fst_liftedTriSet (M q c₀ : ℕ) :
    2 * ∑ p ∈ liftedTriSet M q c₀, p.1 =
      ∑ l ∈ Finset.range (2 * M + 1), (liftedTriDeg M q c₀ l ^ 2 + liftedTriDeg M q c₀ l) := by
  rw [liftedTriSet, Finset.sum_biUnion]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).1)]
    have hsum : ∀ d : ℕ, 2 * ∑ k ∈ Finset.range (d + 1), k = d ^ 2 + d := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih => rw [Finset.sum_range_succ]; nlinarith
    exact hsum (liftedTriDeg M q c₀ l)
  · intro l₁ _ l₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).2.symm

/-- Exact algebraic relation between $\sum d_l^2$ and $(\sum d_l)^2$ over $\mathbb{R}$. -/
theorem three_mul_M_sum_sq_real (M q c₀ : ℕ) :
    3 * (M : ℝ) * (∑ l ∈ Finset.range (2 * M + 1), (liftedTriDeg M q c₀ l : ℝ) ^ 2) =
      2 * (∑ l ∈ Finset.range (2 * M + 1), (liftedTriDeg M q c₀ l : ℝ)) ^ 2 +
        (q : ℝ) ^ 2 * (M : ℝ) ^ 2 -
        (q : ℝ) * (c₀ : ℝ) * (2 * (M : ℝ) ^ 3 + 4 * (M : ℝ) ^ 2) -
        (c₀ : ℝ) ^ 2 * (2 * (M : ℝ) ^ 2 + 5 * (M : ℝ) + 2) := by
  have h1 : (∑ l ∈ Finset.range (2 * M + 1), (liftedTriDeg M q c₀ l : ℝ)) =
      (q : ℝ) * (M : ℝ) ^ 2 + (2 * (M : ℝ) + 1) * (c₀ : ℝ) := by
    exact_mod_cast sum_liftedTriDeg M q c₀
  have h2 : 3 * (∑ l ∈ Finset.range (2 * M + 1), (liftedTriDeg M q c₀ l : ℝ) ^ 2) =
      (q : ℝ) ^ 2 * (2 * (M : ℝ) ^ 3 + (M : ℝ)) + 6 * (q : ℝ) * (c₀ : ℝ) * (M : ℝ) ^ 2 +
        3 * (2 * (M : ℝ) + 1) * (c₀ : ℝ) ^ 2 := by
    exact_mod_cast three_mul_sum_liftedTriDeg_sq M q c₀
  rw [h1]
  linear_combination (M : ℝ) * h2

/-! ### Weighted Lattice Diamond $\Omega_T(a_1, a_2)$ -/

/-- The weighted lattice diamond
$\Omega_T(a_1, a_2) = \{(r, s) \in \mathbb{Z}^2 : a_1 |r| + a_2 |s| \le T\}$. -/
noncomputable def latticeDiamond (a₁ a₂ T : ℝ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-⌊T / a₁⌋) ⌊T / a₁⌋) ×ˢ (Finset.Icc (-⌊T / a₂⌋) ⌊T / a₂⌋)).filter
    fun p ↦ a₁ * |(p.1 : ℝ)| + a₂ * |(p.2 : ℝ)| ≤ T

/-- Membership characterization for the weighted lattice diamond `latticeDiamond a₁ a₂ T` when
`a₁ > 0` and `a₂ > 0`. -/
theorem mem_latticeDiamond {a₁ a₂ T : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) {p : ℤ × ℤ} :
    p ∈ latticeDiamond a₁ a₂ T ↔ a₁ * |(p.1 : ℝ)| + a₂ * |(p.2 : ℝ)| ≤ T := by
  simp only [latticeDiamond, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · have h1 : |(p.1 : ℝ)| ≤ T / a₁ := by
      rw [le_div_iff₀ ha₁, mul_comm]
      have h2 : 0 ≤ a₂ * |(p.2 : ℝ)| := by positivity
      linarith
    have hlo : -⌊T / a₁⌋ ≤ p.1 := by
      have : (-p.1 : ℝ) ≤ T / a₁ := by linarith [neg_le_abs (p.1 : ℝ)]
      have hfl : -p.1 ≤ ⌊T / a₁⌋ := Int.le_floor.mpr (by exact_mod_cast this)
      omega
    have hhi : p.1 ≤ ⌊T / a₁⌋ := by
      have : (p.1 : ℝ) ≤ T / a₁ := by linarith [le_abs_self (p.1 : ℝ)]
      exact Int.le_floor.mpr (by exact_mod_cast this)
    exact ⟨hlo, hhi⟩
  · have h1 : |(p.2 : ℝ)| ≤ T / a₂ := by
      rw [le_div_iff₀ ha₂, mul_comm]
      have h2 : 0 ≤ a₁ * |(p.1 : ℝ)| := by positivity
      linarith
    have hlo : -⌊T / a₂⌋ ≤ p.2 := by
      have : (-p.2 : ℝ) ≤ T / a₂ := by linarith [neg_le_abs (p.2 : ℝ)]
      have hfl : -p.2 ≤ ⌊T / a₂⌋ := Int.le_floor.mpr (by exact_mod_cast this)
      omega
    have hhi : p.2 ≤ ⌊T / a₂⌋ := by
      have : (p.2 : ℝ) ≤ T / a₂ := by linarith [le_abs_self (p.2 : ℝ)]
      exact Int.le_floor.mpr (by exact_mod_cast this)
    exact ⟨hlo, hhi⟩

/-- Sumset inclusion for weighted lattice diamonds: adding elements of `latticeDiamond a₁ a₂ T₁`
and `latticeDiamond a₁ a₂ T₂` yields an element of `latticeDiamond a₁ a₂ (T₁ + T₂)`. -/
theorem add_mem_latticeDiamond {a₁ a₂ T₁ T₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {p q : ℤ × ℤ} (hp : p ∈ latticeDiamond a₁ a₂ T₁) (hq : q ∈ latticeDiamond a₁ a₂ T₂) :
    (p.1 + q.1, p.2 + q.2) ∈ latticeDiamond a₁ a₂ (T₁ + T₂) := by
  rw [mem_latticeDiamond ha₁ ha₂] at hp hq ⊢
  have h1 : |((p.1 + q.1 : ℤ) : ℝ)| ≤ |(p.1 : ℝ)| + |(q.1 : ℝ)| := by
    push_cast; exact abs_add_le _ _
  have h2 : |((p.2 + q.2 : ℤ) : ℝ)| ≤ |(p.2 : ℝ)| + |(q.2 : ℝ)| := by
    push_cast; exact abs_add_le _ _
  nlinarith

private lemma card_latticeDiamond_swap {a₁ a₂ T : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    (latticeDiamond a₁ a₂ T).card = (latticeDiamond a₂ a₁ T).card := by
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    rw [mem_latticeDiamond ha₁ ha₂] at hp
    rw [mem_latticeDiamond ha₂ ha₁]
    linarith
  · intro p₁ _ p₂ _ h
    exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro q hq
    rw [mem_latticeDiamond ha₂ ha₁] at hq
    exact ⟨(q.2, q.1), (mem_latticeDiamond ha₁ ha₂).mpr (by linarith), rfl⟩

private lemma card_latticeDiamond_ge_of_ge {a₁ a₂ T : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hle : a₂ ≤ a₁) {L : ℕ}
    (hT : (Real.sqrt ((L : ℝ) + 1) + 1 / 2) * Real.sqrt (a₁ * a₂) ≤ T) :
    2 * L + 1 ≤ (latticeDiamond a₁ a₂ T).card := by
  have hT_pos : 0 < T := by
    have h1 : 0 < Real.sqrt ((L : ℝ) + 1) + 1 / 2 := by positivity
    have h2 : 0 < Real.sqrt (a₁ * a₂) := Real.sqrt_pos.mpr (mul_pos ha₁ ha₂)
    exact lt_of_lt_of_le (mul_pos h1 h2) hT
  set tX : ℝ := T / a₁
  have htX_nonneg : 0 ≤ tX := div_nonneg hT_pos.le ha₁.le
  set R : ℕ := ⌊tX⌋₊
  have hR_le : (R : ℝ) ≤ tX := Nat.floor_le htX_nonneg
  have htX_lt : tX < (R : ℝ) + 1 := Nat.lt_floor_add_one tX
  set θ : ℝ := tX - (R : ℝ)
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : θ < 1 := by linarith
  set fiber : ℤ → Finset (ℤ × ℤ) := fun r ↦
    (Finset.Icc (-⌊(T - a₁ * |(r : ℝ)|) / a₂⌋) ⌊(T - a₁ * |(r : ℝ)|) / a₂⌋).image (fun s ↦ (r, s))
  have hsub : (Finset.Icc (-(R : ℤ)) (R : ℤ)).biUnion fiber ⊆ latticeDiamond a₁ a₂ T := by
    intro p hp
    simp only [Finset.mem_biUnion, Finset.mem_Icc, fiber, Finset.mem_image] at hp
    rcases hp with ⟨r, ⟨hr1, hr2⟩, s, ⟨hs1, hs2⟩, rfl⟩
    rw [mem_latticeDiamond ha₁ ha₂]
    have habs_s : |(s : ℝ)| ≤ (T - a₁ * |(r : ℝ)|) / a₂ := by
      have hhi : (s : ℝ) ≤ (T - a₁ * |(r : ℝ)|) / a₂ :=
        (Int.cast_le.mpr hs2).trans (Int.floor_le _)
      have hlo : -(s : ℝ) ≤ (T - a₁ * |(r : ℝ)|) / a₂ := by
        have : -s ≤ ⌊(T - a₁ * |(r : ℝ)|) / a₂⌋ := by omega
        have hcast : ((-(s) : ℤ) : ℝ) ≤ (T - a₁ * |(r : ℝ)|) / a₂ :=
          (Int.cast_le.mpr this).trans (Int.floor_le _)
        simpa only [Int.cast_neg] using hcast
      exact abs_le.mpr ⟨by linarith, hhi⟩
    rw [le_div_iff₀ ha₂] at habs_s
    linarith
  have hcard_ge : ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), (fiber r).card ≤
      (latticeDiamond a₁ a₂ T).card := by
    calc ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), (fiber r).card
        = ((Finset.Icc (-(R : ℤ)) (R : ℤ)).biUnion fiber).card := by
            rw [Finset.card_biUnion]
            intro r₁ _ r₂ _ hne
            simp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro p hp₁ hp₂
            simp only [fiber, Finset.mem_image] at hp₁ hp₂
            rcases hp₁ with ⟨_, _, rfl⟩
            rcases hp₂ with ⟨_, _, h⟩
            exact hne (Prod.mk.inj h).1.symm
      _ ≤ (latticeDiamond a₁ a₂ T).card := Finset.card_le_card hsub
  have hfiber_lb : ∀ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      2 * ((T - a₁ * |(r : ℝ)|) / a₂) - 1 < ((fiber r).card : ℝ) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hr_abs : |(r : ℝ)| ≤ (R : ℝ) := by
      rw [abs_le]; exact ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩
    have hnonneg : 0 ≤ (T - a₁ * |(r : ℝ)|) / a₂ := by
      apply div_nonneg _ ha₂.le
      have : a₁ * (R : ℝ) ≤ T := by
        have := (le_div_iff₀ ha₁).mp hR_le; linarith
      nlinarith
    set m : ℤ := ⌊(T - a₁ * |(r : ℝ)|) / a₂⌋
    have hm0 : 0 ≤ m := Int.floor_nonneg.mpr hnonneg
    have hcard_f : (fiber r).card = (2 * m + 1).toNat := by
      simp only [fiber]
      rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).2), Int.card_Icc]
      congr 1; omega
    have hcard_cast : ((fiber r).card : ℝ) = 2 * (m : ℝ) + 1 := by
      rw [hcard_f]
      have : ((2 * m + 1).toNat : ℤ) = 2 * m + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [hcard_cast]
    have hfl := Int.lt_floor_add_one ((T - a₁ * |(r : ℝ)|) / a₂)
    linarith
  have hsum_strict :
      ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), (2 * ((T - a₁ * |(r : ℝ)|) / a₂) - 1) <
        ((latticeDiamond a₁ a₂ T).card : ℝ) := by
    have hne : (Finset.Icc (-(R : ℤ)) (R : ℤ)).Nonempty :=
      ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have h1 := Finset.sum_lt_sum_of_nonempty hne hfiber_lb
    have h2 : (∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ((fiber r).card : ℝ)) ≤
        ((latticeDiamond a₁ a₂ T).card : ℝ) := by exact_mod_cast hcard_ge
    linarith
  have hsum_abs : ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), |(r : ℝ)| = (R : ℝ) * ((R : ℝ) + 1) := by
    induction R with
    | zero => simp
    | succ R ih =>
      have h1 : Finset.Icc (-((R + 1 : ℕ) : ℤ)) ((R + 1 : ℕ) : ℤ) =
          insert (-((R + 1 : ℕ) : ℤ))
            (insert ((R + 1 : ℕ) : ℤ) (Finset.Icc (-(R : ℤ)) (R : ℤ))) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert, Finset.sum_insert, ih]
      · have hpos : (0 : ℝ) ≤ (R : ℝ) + 1 := by positivity
        push_cast
        rw [abs_neg, abs_of_nonneg hpos]
        ring
      · simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hcard_Icc : ((Finset.Icc (-(R : ℤ)) (R : ℤ)).card : ℝ) = 2 * (R : ℝ) + 1 := by
    rw [Int.card_Icc]
    have : (((R : ℤ) + 1 - -(R : ℤ)).toNat : ℤ) = 2 * (R : ℤ) + 1 := by omega
    exact_mod_cast this
  have hsum_eval :
      ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), (2 * ((T - a₁ * |(r : ℝ)|) / a₂) - 1) =
        2 * (a₁ / a₂) * (tX ^ 2 + θ * (1 - θ)) - (2 * (R : ℝ) + 1) := by
    have hsplit : ∀ r : ℤ, 2 * ((T - a₁ * |(r : ℝ)|) / a₂) - 1 =
        (2 * (T / a₂) - 1) - (2 * (a₁ / a₂)) * |(r : ℝ)| := fun r ↦ by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      hcard_Icc, hsum_abs]
    have hTa2 : T / a₂ = (a₁ / a₂) * tX := by
      simp only [tX]; field_simp
    rw [hTa2]
    have htXeq : tX = (R : ℝ) + θ := by simp [θ]
    rw [htXeq]
    ring
  rw [hsum_eval] at hsum_strict
  have hT2 : (Real.sqrt ((L : ℝ) + 1) + 1 / 2) ^ 2 * (a₁ * a₂) ≤ T ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hT 2
    rwa [mul_pow, Real.sq_sqrt (mul_pos ha₁ ha₂).le] at hsq
  have htX2_lb : (Real.sqrt ((L : ℝ) + 1) + 1 / 2) ^ 2 ≤ (a₁ / a₂) * tX ^ 2 := by
    have heq : (a₁ / a₂) * tX ^ 2 = T ^ 2 / (a₁ * a₂) := by simp only [tX]; field_simp
    rw [heq, le_div_iff₀ (mul_pos ha₁ ha₂)]
    exact hT2
  have hratio_ge : 1 ≤ a₁ / a₂ := (one_le_div ha₂).mpr hle
  have hquad : 2 * (L : ℝ) + 1 / 2 ≤ 2 * (a₁ / a₂) * tX ^ 2 - (2 * tX + 1) := by
    have hsqrtL_ge : 1 ≤ Real.sqrt ((L : ℝ) + 1) :=
      Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) L])
    have hs_nonneg : 0 ≤ Real.sqrt ((L : ℝ) + 1) + 1 / 2 := by linarith
    have hsq_u : (Real.sqrt (a₁ / a₂) * tX) ^ 2 = (a₁ / a₂) * tX ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg ha₁.le ha₂.le)]
    have hu_nonneg : 0 ≤ Real.sqrt (a₁ / a₂) * tX := mul_nonneg (Real.sqrt_nonneg _) htX_nonneg
    have hu_ge_s : Real.sqrt ((L : ℝ) + 1) + 1 / 2 ≤ Real.sqrt (a₁ / a₂) * tX := by
      have hdiff : 0 ≤ (Real.sqrt (a₁ / a₂) * tX - (Real.sqrt ((L : ℝ) + 1) + 1 / 2)) *
          (Real.sqrt (a₁ / a₂) * tX + (Real.sqrt ((L : ℝ) + 1) + 1 / 2)) := by
        linarith [htX2_lb, hsq_u]
      have hpos : 0 < Real.sqrt (a₁ / a₂) * tX + (Real.sqrt ((L : ℝ) + 1) + 1 / 2) := by linarith
      have := nonneg_of_mul_nonneg_left hdiff hpos
      linarith
    have htX_le_u : tX ≤ Real.sqrt (a₁ / a₂) * tX := by
      have h1 : 1 ≤ Real.sqrt (a₁ / a₂) := Real.one_le_sqrt.mpr hratio_ge
      have := mul_le_mul_of_nonneg_right h1 htX_nonneg
      linarith
    have hpoly :
        2 * (Real.sqrt ((L : ℝ) + 1) + 1 / 2) ^ 2 - 2 * (Real.sqrt ((L : ℝ) + 1) + 1 / 2) - 1 ≤
          2 * (Real.sqrt (a₁ / a₂) * tX) ^ 2 - 2 * (Real.sqrt (a₁ / a₂) * tX) - 1 := by
      have hf1 : 0 ≤ Real.sqrt (a₁ / a₂) * tX - (Real.sqrt ((L : ℝ) + 1) + 1 / 2) := by linarith
      have hf2 : 0 ≤ Real.sqrt (a₁ / a₂) * tX + (Real.sqrt ((L : ℝ) + 1) + 1 / 2) - 1 := by linarith
      have hprod := mul_nonneg hf1 hf2
      linarith
    have hr : Real.sqrt ((L : ℝ) + 1) ^ 2 = (L : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hs_eval : 2 * (Real.sqrt ((L : ℝ) + 1) + 1 / 2) ^ 2 -
        2 * (Real.sqrt ((L : ℝ) + 1) + 1 / 2) - 1 = 2 * (L : ℝ) + 1 / 2 := by
      linear_combination 2 * hr
    linarith
  have hθ_term : 0 ≤ 2 * (a₁ / a₂) * (θ * (1 - θ)) := by
    have hθ_prod : 0 ≤ θ * (1 - θ) := mul_nonneg hθ0 (by linarith)
    have hpos : 0 < a₁ / a₂ := div_pos ha₁ ha₂
    positivity
  have hcard_gt : (2 * L : ℝ) + 1 / 2 < ((latticeDiamond a₁ a₂ T).card : ℝ) := by
    have : 2 * (a₁ / a₂) * tX ^ 2 - (2 * tX + 1) ≤
        2 * (a₁ / a₂) * (tX ^ 2 + θ * (1 - θ)) - (2 * (R : ℝ) + 1) := by
      linarith [hR_le, hθ_term]
    linarith
  have hlt_nat : 2 * L < (latticeDiamond a₁ a₂ T).card := by
    exact_mod_cast (by linarith : (2 * L : ℝ) < ((latticeDiamond a₁ a₂ T).card : ℝ))
  omega

/-- **Unified Lattice-Diamond Cardinality Lower Bound**: for ANY positive weights $a_1, a_2 > 0$
and any $L \in \mathbb{N}$, if $T \ge (\sqrt{L + 1} + \tfrac{1}{2}) \sqrt{a_1 a_2}$, then
$\lvert \Omega_T(a_1, a_2) \rvert \ge 2 L + 1$. -/
theorem card_latticeDiamond_ge {a₁ a₂ T : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) {L : ℕ}
    (hT : (Real.sqrt ((L : ℝ) + 1) + 1 / 2) * Real.sqrt (a₁ * a₂) ≤ T) :
    2 * L + 1 ≤ (latticeDiamond a₁ a₂ T).card := by
  rcases le_total a₂ a₁ with hle | hle
  · exact card_latticeDiamond_ge_of_ge ha₁ ha₂ hle hT
  · rw [card_latticeDiamond_swap ha₁ ha₂]
    exact card_latticeDiamond_ge_of_ge ha₂ ha₁ hle (by rwa [mul_comm a₂ a₁])

/-- Injectivity of the linear combination $(r, s) \mapsto r b_2 + s b_1$ on $\Omega_T(a_1, a_2)$
whenever $\gcd(b_1, b_2) = 1$ and $2 T < b_1 a_1 + b_2 a_2$. -/
theorem injOn_linComb_latticeDiamond {a₁ a₂ T : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {b₁ b₂ : ℤ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hcop : Int.gcd b₁ b₂ = 1)
    (h2T : 2 * T < (b₁ : ℝ) * a₁ + (b₂ : ℝ) * a₂) :
    Set.InjOn (fun p : ℤ × ℤ ↦ p.1 * b₂ + p.2 * b₁) (latticeDiamond a₁ a₂ T : Set (ℤ × ℤ)) := by
  intro p₁ hp₁ p₂ hp₂ heq
  rw [Finset.mem_coe, mem_latticeDiamond ha₁ ha₂] at hp₁ hp₂
  set dr : ℤ := p₁.1 - p₂.1
  set ds : ℤ := p₁.2 - p₂.2
  have hrel : dr * b₂ = (-ds) * b₁ := by simp only [dr, ds]; linarith
  have hcop' : IsCoprime b₁ b₂ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hdvd : b₁ ∣ dr := hcop'.dvd_of_dvd_mul_right ⟨-ds, by linarith⟩
  obtain ⟨k, hk⟩ := hdvd
  have hds : ds = -b₂ * k := by
    have : b₁ * (ds + b₂ * k) = 0 := by rw [hk] at hrel; linarith
    have := (mul_eq_zero.mp this).resolve_left (by omega)
    linarith
  by_cases hk0 : k = 0
  · subst hk0
    have hdr0 : dr = 0 := by omega
    have hds0 : ds = 0 := by omega
    exact Prod.ext (by omega) (by omega)
  · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have hdr_abs : |(dr : ℝ)| = |(k : ℝ)| * (b₁ : ℝ) := by
      have : (dr : ℝ) = (b₁ : ℝ) * (k : ℝ) := by exact_mod_cast hk
      rw [this, abs_mul, abs_of_pos (by exact_mod_cast hb₁), mul_comm]
    have hds_abs : |(ds : ℝ)| = |(k : ℝ)| * (b₂ : ℝ) := by
      have : (ds : ℝ) = -(b₂ : ℝ) * (k : ℝ) := by exact_mod_cast hds
      rw [this, abs_mul, abs_neg, abs_of_pos (by exact_mod_cast hb₂), mul_comm]
    have htri1 : |(dr : ℝ)| ≤ |(p₁.1 : ℝ)| + |(p₂.1 : ℝ)| := by
      have : (dr : ℝ) = (p₁.1 : ℝ) - (p₂.1 : ℝ) := by exact_mod_cast rfl
      rw [this]; exact abs_sub _ _
    have htri2 : |(ds : ℝ)| ≤ |(p₁.2 : ℝ)| + |(p₂.2 : ℝ)| := by
      have : (ds : ℝ) = (p₁.2 : ℝ) - (p₂.2 : ℝ) := by exact_mod_cast rfl
      rw [this]; exact abs_sub _ _
    have hcomb : |(k : ℝ)| * ((b₁ : ℝ) * a₁ + (b₂ : ℝ) * a₂) ≤ 2 * T := by
      nlinarith
    have hb_pos : 0 < (b₁ : ℝ) * a₁ + (b₂ : ℝ) * a₂ := by
      have : (0 : ℝ) < (b₁ : ℝ) := by exact_mod_cast hb₁
      have : (0 : ℝ) < (b₂ : ℝ) := by exact_mod_cast hb₂
      positivity
    nlinarith

/-! ### Exact Sylvester LP-Dual Potential Bound -/

/-- Exact capped triangle sum $\sum_{k=0}^{n-1} \min(K, k, n - 1 - k)$. -/
def sumMinCap (n K : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, min K (min k (n - 1 - k))

/-- Exact closed form of `sumMinCap n K` when $n \le 2 K$:
$\sum_{k=0}^{n-1} \min(K, k, n - 1 - k) = \lfloor n / 2 \rfloor \lfloor (n - 1) / 2 \rfloor$. -/
theorem sumMinCap_of_le_two_mul {n K : ℕ} (hn : n ≤ 2 * K) :
    sumMinCap n K = (n / 2) * ((n - 1) / 2) := by
  have hdrop : sumMinCap n K = ∑ k ∈ Finset.range n, min k (n - 1 - k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; omega
  rw [hdrop]
  -- Prove `∑ k ∈ range n, min k (n - 1 - k) = (n / 2) * ((n - 1) / 2)` by strong induction on `n`.
  clear hdrop hn K
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have h0 : min 0 (n + 2 - 1 - 0) = 0 := by omega
      have hlast : min (n + 1) (n + 2 - 1 - (n + 1)) = 0 := by omega
      rw [h0, hlast, add_zero, add_zero]
      have hshift : ∑ k ∈ Finset.range n, min (k + 1) (n + 2 - 1 - (k + 1)) =
          ∑ k ∈ Finset.range n, (min k (n - 1 - k) + 1) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk; omega
      rw [hshift, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one, ih n (by omega)]
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rcases m with _ | m
        · simp
        · have a1 : (m + 1 + (m + 1)) / 2 = m + 1 := by omega
          have a2 : (m + 1 + (m + 1) - 1) / 2 = m := by omega
          have a3 : (m + 1 + (m + 1) + 2) / 2 = m + 2 := by omega
          have a4 : (m + 1 + (m + 1) + 2 - 1) / 2 = m + 1 := by omega
          rw [a1, a2, a3, a4]; ring
      · have a1 : (2 * m + 1) / 2 = m := by omega
        have a2 : (2 * m + 1 - 1) / 2 = m := by omega
        have a3 : (2 * m + 1 + 2) / 2 = m + 1 := by omega
        have a4 : (2 * m + 1 + 2 - 1) / 2 = m + 1 := by omega
        rw [a1, a2, a3, a4]; ring


/-- Sharp parity identity for `4 * (n / 2) * ((n - 1) / 2)`. -/
private lemma four_mul_half_mul_pred_half (n : ℕ) (hn : 1 ≤ n) :
    4 * ((n / 2) * ((n - 1) / 2)) + 2 * n = n ^ 2 + n % 2 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases k with _ | k
    · omega
    · have a1 : (k + 1 + (k + 1)) / 2 = k + 1 := by omega
      have a2 : (k + 1 + (k + 1) - 1) / 2 = k := by omega
      have a3 : (k + 1 + (k + 1)) % 2 = 0 := by omega
      rw [a1, a2, a3]; ring
  · have a1 : (2 * k + 1) / 2 = k := by omega
    have a2 : (2 * k + 1 - 1) / 2 = k := by omega
    have a3 : (2 * k + 1) % 2 = 1 := by omega
    rw [a1, a2, a3]; ring


/-- Core combinatorial inequality for the lifted-triangle Sylvester bound:
for $1 \le e$ and $e + e_B' \le 2 M$,
$\mathrm{sumMinCap}(2 M - e_B' + e, 2 M) + M e_B' \le 2\,\mathrm{sumMinCap}(e, M) + 2 M^2$. -/
theorem sumMinCap_sylvester_le {M e eB' : ℕ} (he : 1 ≤ e) (hle : e + eB' ≤ 2 * M) :
    sumMinCap (2 * M - eB' + e) (2 * M) + M * eB' ≤ 2 * sumMinCap e M + 2 * M ^ 2 := by
  have h1 : 2 * M - eB' + e ≤ 2 * (2 * M) := by omega
  have h2 : e ≤ 2 * M := by omega
  rw [sumMinCap_of_le_two_mul h1, sumMinCap_of_le_two_mul h2]
  set W : ℕ := 2 * M - eB'
  have hp1 := four_mul_half_mul_pred_half (W + e) (by omega)
  have hp2 := four_mul_half_mul_pred_half e he
  suffices h4 : 4 * (((W + e) / 2) * ((W + e - 1) / 2) + M * eB') ≤
      4 * (2 * ((e / 2) * ((e - 1) / 2)) + 2 * M ^ 2) by omega
  zify [show eB' ≤ 2 * M by omega] at hp1 hp2 ⊢
  have hW_z : (W : ℤ) = 2 * (M : ℤ) - (eB' : ℤ) := by omega
  have hmod : (((W : ℤ) + (e : ℤ)) % 2) ≤
      2 * ((e : ℤ) % 2) + (2 * (M : ℤ) - (eB' : ℤ) - (e : ℤ)) := by
    by_cases hWe : (W : ℤ) = (e : ℤ)
    · have : ((W : ℤ) + (e : ℤ)) % 2 = 0 := by omega
      omega
    · have : 1 ≤ 2 * (M : ℤ) - (eB' : ℤ) - (e : ℤ) := by omega
      have : ((W : ℤ) + (e : ℤ)) % 2 ≤ 1 := by omega
      omega
  have hdiff : (2 * (e : ℤ) ^ 2 - 4 * (e : ℤ) + 8 * (M : ℤ) ^ 2) -
      ((W + e : ℤ) ^ 2 - 2 * (W + e : ℤ) + 4 * (M : ℤ) * (eB' : ℤ)) =
      (2 * (M : ℤ) - (eB' : ℤ) - (e : ℤ)) * (2 * (M : ℤ) + (eB' : ℤ) - (e : ℤ) + 2) +
        2 * (e : ℤ) * (eB' : ℤ) := by
    rw [hW_z]; ring
  have hf1 : (0 : ℤ) ≤ 2 * (M : ℤ) - (eB' : ℤ) - (e : ℤ) := by omega
  have hf2 : (1 : ℤ) ≤ 2 * (M : ℤ) + (eB' : ℤ) - (e : ℤ) + 2 := by omega
  have hprod : (2 * (M : ℤ) - (eB' : ℤ) - (e : ℤ)) ≤
      (2 * (M : ℤ) - (eB' : ℤ) - (e : ℤ)) * (2 * (M : ℤ) + (eB' : ℤ) - (e : ℤ) + 2) := by
    nlinarith
  have heB_nonneg : (0 : ℤ) ≤ 2 * (e : ℤ) * (eB' : ℤ) := by positivity
  linarith

/-- Determinant degree bound from row/column LP-dual potentials: if every nonzero entry of an
$n \times n$ polynomial matrix satisfies $\deg A_{i, j} \le r_i - c_j$, then either $\det A = 0$
or $\deg(\det A) \le \sum_i r_i - \sum_j c_j$. -/
theorem det_natDegree_le_of_potentials {E : Type*} [Field E] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) E[X]) (r c : Fin n → ℤ)
    (hA : ∀ i j, A i j = 0 ∨ ((A i j).natDegree : ℤ) ≤ r i - c j) :
    A.det = 0 ∨ ((A.det).natDegree : ℤ) ≤ (∑ i, r i) - (∑ j, c j) := by
  by_cases hdet : A.det = 0
  · exact Or.inl hdet
  · right
    rw [Matrix.det_apply] at hdet ⊢
    have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        Equiv.Perm.sign σ • (∏ i : Fin n, A (σ i) i) = 0 ∨
          ((Equiv.Perm.sign σ • (∏ i : Fin n, A (σ i) i)).natDegree : ℤ) ≤
            (∑ i, r i) - (∑ j, c j) := by
      intro σ _
      by_cases hprod : ∏ i : Fin n, A (σ i) i = 0
      · left; simp [hprod]
      · right
        have hnz : ∀ i : Fin n, A (σ i) i ≠ 0 := fun i hi ↦
          hprod (Finset.prod_eq_zero (Finset.mem_univ i) hi)
        have hdeg_smul : (Equiv.Perm.sign σ • (∏ i : Fin n, A (σ i) i)).natDegree ≤
            (∏ i : Fin n, A (σ i) i).natDegree := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
        have hdeg_prod : (∏ i : Fin n, A (σ i) i).natDegree ≤
            ∑ i : Fin n, (A (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
        have hsum_le : (∑ i : Fin n, ((A (σ i) i).natDegree : ℤ)) ≤
            ∑ i : Fin n, (r (σ i) - c i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact (hA (σ i) i).resolve_left (hnz i)
        have hperm : ∑ i : Fin n, (r (σ i) - c i) = (∑ i, r i) - (∑ j, c j) := by
          rw [Finset.sum_sub_distrib, Equiv.sum_comp σ r]
        have hcast : ((∑ i : Fin n, (A (σ i) i).natDegree : ℕ) : ℤ) =
            ∑ i : Fin n, ((A (σ i) i).natDegree : ℤ) := by push_cast; rfl
        have hle1 : ((Equiv.Perm.sign σ • (∏ i : Fin n, A (σ i) i)).natDegree : ℤ) ≤
            ((∑ i : Fin n, (A (σ i) i).natDegree : ℕ) : ℤ) := by
          exact_mod_cast hdeg_smul.trans hdeg_prod
        linarith
    set D : ℤ := (∑ i, r i) - (∑ j, c j)
    have hD_nonneg : 0 ≤ D := by
      obtain ⟨σ, hσ, hnz⟩ : ∃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          Equiv.Perm.sign σ • (∏ i : Fin n, A (σ i) i) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hdet (Finset.sum_eq_zero hall)
      have := (hterm σ hσ).resolve_left hnz
      omega
    have hnat : (∑ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ • (∏ i : Fin n, A (σ i) i)).natDegree ≤ D.toNat := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      refine Finset.sup_le fun σ hσ ↦ ?_
      dsimp only [Function.comp_apply]
      rcases hterm σ hσ with hz | hle
      · rw [hz, Polynomial.natDegree_zero]; exact Nat.zero_le _
      · omega
    omega

/-- **Exact Lifted-Triangle Sylvester Degree Bound**: for $f, g \in (E[X])[Y]$ of $Y$-degree
at most $e \ge 1$ ($e + l_0 + e_B' \le 2 M$, $q \ge 3$, $M \ge 1$) satisfying the lifted-triangle
$X$-degree profile $\deg_X(f_k), \deg_X(g_k) \le q \min(l_0 + k, 2 M - l_0 - e_B' - k) + c_0 - d_A$,
if $\mathrm{Res}_Y(f, g; e, e) \ne 0$, then
$\deg_X \mathrm{Res}_Y(f, g; e, e) + (e + 1)(d_A + e_B') \le 2 (q M^2 + 2 M c_0)$. -/
theorem sylvester_natDegree_le {E : Type*} [Field E]
    {M q c₀ l₀ eB' dA e : ℕ} (hM : 1 ≤ M) (hq : 3 ≤ q) (he : 1 ≤ e)
    (hsum_le : l₀ + eB' + e ≤ 2 * M)
    {f g : (E[X])[X]}
    (hf : ∀ k ≤ e, f.coeff k = 0 ∨
      ((f.coeff k).natDegree : ℤ) + (dA : ℤ) ≤
        (q : ℤ) * (min (l₀ + k) (2 * M - l₀ - eB' - k) : ℕ) + (c₀ : ℤ))
    (hg : ∀ k ≤ e, g.coeff k = 0 ∨
      ((g.coeff k).natDegree : ℤ) + (dA : ℤ) ≤
        (q : ℤ) * (min (l₀ + k) (2 * M - l₀ - eB' - k) : ℕ) + (c₀ : ℤ))
    (hres : Polynomial.resultant f g e e ≠ 0) :
    (Polynomial.resultant f g e e).natDegree + (e + 1) * (dA + eB') ≤
      2 * (q * M ^ 2 + 2 * M * c₀) := by
  set r : Fin (e + e) → ℤ := fun i ↦
    (q : ℤ) * (min (2 * M) (min (l₀ + (i : ℕ)) (2 * M + e - 1 - l₀ - eB' - (i : ℕ))) : ℕ) +
      (c₀ : ℤ) - (dA : ℤ)
  set c : Fin (e + e) → ℤ := fun j ↦
    j.addCases
      (fun j₁ ↦ (q : ℤ) * (min M (min (j₁ : ℕ) (e - 1 - (j₁ : ℕ))) : ℕ))
      (fun j₁ ↦ (q : ℤ) * (min M (min (j₁ : ℕ) (e - 1 - (j₁ : ℕ))) : ℕ))
  have hpot : ∀ i j : Fin (e + e),
      Polynomial.sylvester f g e e i j = 0 ∨
        ((Polynomial.sylvester f g e e i j).natDegree : ℤ) ≤ r i - c j := by
    intro i j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
      split_ifs with hij
      · have hk : (i : ℕ) - (j₁ : ℕ) ≤ e := by omega
        rcases hg ((i : ℕ) - (j₁ : ℕ)) hk with hz | hdeg
        · exact Or.inl hz
        · right
          simp only [r, c, Fin.addCases_left]
          have hmin_ineq :
              min (l₀ + ((i : ℕ) - (j₁ : ℕ))) (2 * M - l₀ - eB' - ((i : ℕ) - (j₁ : ℕ))) +
                min M (min (j₁ : ℕ) (e - 1 - (j₁ : ℕ))) ≤
              min (2 * M) (min (l₀ + (i : ℕ)) (2 * M + e - 1 - l₀ - eB' - (i : ℕ))) := by
            have hj1 := j₁.isLt
            omega
          have hq_nonneg : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
          have hmin_z :
              ((min (l₀ + ((i : ℕ) - (j₁ : ℕ)))
                (2 * M - l₀ - eB' - ((i : ℕ) - (j₁ : ℕ))) : ℕ) : ℤ) +
              ((min M (min (j₁ : ℕ) (e - 1 - (j₁ : ℕ))) : ℕ) : ℤ) ≤
              ((min (2 * M)
                (min (l₀ + (i : ℕ)) (2 * M + e - 1 - l₀ - eB' - (i : ℕ))) : ℕ) : ℤ) := by
            exact_mod_cast hmin_ineq
          nlinarith
      · exact Or.inl rfl
    | right j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
      split_ifs with hij
      · have hk : (i : ℕ) - (j₁ : ℕ) ≤ e := by omega
        rcases hf ((i : ℕ) - (j₁ : ℕ)) hk with hz | hdeg
        · exact Or.inl hz
        · right
          simp only [r, c, Fin.addCases_right]
          have hmin_ineq :
              min (l₀ + ((i : ℕ) - (j₁ : ℕ))) (2 * M - l₀ - eB' - ((i : ℕ) - (j₁ : ℕ))) +
                min M (min (j₁ : ℕ) (e - 1 - (j₁ : ℕ))) ≤
              min (2 * M) (min (l₀ + (i : ℕ)) (2 * M + e - 1 - l₀ - eB' - (i : ℕ))) := by
            have hj1 := j₁.isLt
            omega
          have hq_nonneg : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
          have hmin_z :
              ((min (l₀ + ((i : ℕ) - (j₁ : ℕ)))
                (2 * M - l₀ - eB' - ((i : ℕ) - (j₁ : ℕ))) : ℕ) : ℤ) +
              ((min M (min (j₁ : ℕ) (e - 1 - (j₁ : ℕ))) : ℕ) : ℤ) ≤
              ((min (2 * M)
                (min (l₀ + (i : ℕ)) (2 * M + e - 1 - l₀ - eB' - (i : ℕ))) : ℕ) : ℤ) := by
            exact_mod_cast hmin_ineq
          nlinarith
      · exact Or.inl rfl
  have hdet_deg :=
    (det_natDegree_le_of_potentials (Polynomial.sylvester f g e e) r c hpot).resolve_left hres
  -- Evaluate `∑ j, c j` and upper-bound `∑ i, r i`.
  have hsum_c : ∑ j : Fin (e + e), c j = 2 * (q : ℤ) * (sumMinCap e M : ℤ) := by
    rw [Fin.sum_univ_add]
    have hblock :
        (∑ j₁ : Fin e, (q : ℤ) * (min M (min (j₁ : ℕ) (e - 1 - (j₁ : ℕ))) : ℕ)) =
          (q : ℤ) * (sumMinCap e M : ℤ) := by
      rw [← Finset.mul_sum, sumMinCap,
        Fin.sum_univ_eq_sum_range (fun k ↦ ((min M (min k (e - 1 - k)) : ℕ) : ℤ))]
      push_cast; rfl
    simp only [c, Fin.addCases_left, Fin.addCases_right]
    rw [hblock]
    ring
  have hsum_r_nat : ∑ i : Fin (e + e),
      min (2 * M) (min (l₀ + (i : ℕ)) (2 * M + e - 1 - l₀ - eB' - (i : ℕ))) ≤
      sumMinCap (2 * M - eB' + e) (2 * M) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ min (2 * M) (min (l₀ + k) (2 * M + e - 1 - l₀ - eB' - k))), sumMinCap]
    have hshift : ∑ i ∈ Finset.range (e + e),
        min (2 * M) (min (l₀ + i) (2 * M + e - 1 - l₀ - eB' - i)) =
        ∑ t ∈ Finset.Ico l₀ (l₀ + (e + e)),
          min (2 * M) (min t ((2 * M - eB' + e) - 1 - t)) := by
      refine Finset.sum_nbij' (fun i ↦ l₀ + i) (fun t ↦ t - l₀) ?_ ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
      · intro t ht; rw [Finset.mem_Ico] at ht; rw [Finset.mem_range]; omega
      · intro i _; omega
      · intro t ht; rw [Finset.mem_Ico] at ht; omega
      · intro i hi; rw [Finset.mem_range] at hi; congr 2; omega
    rw [hshift]
    refine Finset.sum_le_sum_of_subset ?_
    intro t ht
    rw [Finset.mem_Ico] at ht
    rw [Finset.mem_range]
    omega
  have hsum_r : ∑ i : Fin (e + e), r i ≤
      (q : ℤ) * (sumMinCap (2 * M - eB' + e) (2 * M) : ℤ) +
        (2 * (e : ℤ)) * ((c₀ : ℤ) - (dA : ℤ)) := by
    simp only [r, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnat_z : (∑ i : Fin (e + e),
        ((min (2 * M) (min (l₀ + (i : ℕ)) (2 * M + e - 1 - l₀ - eB' - (i : ℕ))) : ℕ) : ℤ)) ≤
        (sumMinCap (2 * M - eB' + e) (2 * M) : ℤ) := by
      exact_mod_cast hsum_r_nat
    have hq_nonneg : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
    have h2e : ((e + e : ℕ) : ℤ) = 2 * (e : ℤ) := by push_cast; ring
    rw [h2e]
    nlinarith
  have hsyl := sumMinCap_sylvester_le he (by omega : e + eB' ≤ 2 * M)
  have hsyl_z : (sumMinCap (2 * M - eB' + e) (2 * M) : ℤ) + (M : ℤ) * (eB' : ℤ) ≤
      2 * (sumMinCap e M : ℤ) + 2 * (M : ℤ) ^ 2 := by exact_mod_cast hsyl
  have hres_deg : ((Polynomial.resultant f g e e).natDegree : ℤ) ≤
      (q : ℤ) * (2 * (M : ℤ) ^ 2 - (M : ℤ) * (eB' : ℤ)) +
        2 * (e : ℤ) * ((c₀ : ℤ) - (dA : ℤ)) := by
    have hq_nonneg : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
    change ((Polynomial.sylvester f g e e).det.natDegree : ℤ) ≤ _
    nlinarith
  have he_le_2M : (e : ℤ) ≤ 2 * (M : ℤ) := by omega
  have hqM_ge : (e : ℤ) + 1 ≤ (q : ℤ) * (M : ℤ) := by
    have : (3 : ℤ) ≤ (q : ℤ) := by omega
    have : (1 : ℤ) ≤ (M : ℤ) := by omega
    nlinarith
  have hdA_elim : ((e : ℤ) + 1) * (dA : ℤ) ≤ 2 * (e : ℤ) * (dA : ℤ) := by
    have : (1 : ℤ) ≤ (e : ℤ) := by omega
    have : (0 : ℤ) ≤ (dA : ℤ) := Nat.cast_nonneg dA
    nlinarith
  have heB_elim : ((e : ℤ) + 1) * (eB' : ℤ) ≤ (q : ℤ) * (M : ℤ) * (eB' : ℤ) := by
    have : (0 : ℤ) ≤ (eB' : ℤ) := Nat.cast_nonneg eB'
    nlinarith
  have hc0_le : 2 * (e : ℤ) * (c₀ : ℤ) ≤ 4 * (M : ℤ) * (c₀ : ℤ) := by
    have : (0 : ℤ) ≤ (c₀ : ℤ) := Nat.cast_nonneg c₀
    nlinarith
  have hfinal_z : ((Polynomial.resultant f g e e).natDegree : ℤ) +
      ((e : ℤ) + 1) * ((dA : ℤ) + (eB' : ℤ)) ≤
      2 * ((q : ℤ) * (M : ℤ) ^ 2 + 2 * (M : ℤ) * (c₀ : ℤ)) := by
    nlinarith
  exact_mod_cast hfinal_z


end LaurentZero
