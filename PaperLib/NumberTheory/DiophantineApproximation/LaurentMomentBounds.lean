module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import PaperLib.NumberTheory.DiophantineApproximation.LaurentLattice

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lattice-Diamond Moment Bounds and Factorial Estimates

This module proves the analytic and combinatorial estimates required for the
product-formula contradiction in the Laurent–Mignotte–Nesterenko two-logarithm lower bound:

* `LaurentMoment.six_mul_sum_fst_liftedTriSet_zero` and
  `LaurentMoment.sum_fst_liftedTriSet_zero_real`: exact $k$-degree sum on $\mathcal{I}(M, q, 0)$.
* `LaurentMoment.sum_fourth_r_latticeDiamond_le`, `LaurentMoment.sum_sq_mul_sq_latticeDiamond_le`,
  and `LaurentMoment.sum_fourth_linComb_latticeDiamond_le`: unconditional fourth-moment bounds on
  the weighted lattice diamond $\Omega_T(a_1, a_2)$ via positive-coefficient telescoping potentials.
* `LaurentMoment.log_factorial_le_mul_log` and `LaurentMoment.sum_log_factorial_liftedTriSet_ge`:
  elementary Stirling and superfactorial bounds on $\sum_{(k, l) \in \mathcal{I}(M, q, 0)} \log k!$.
* `LaurentMoment.sum_rpow_four_thirds_liftedTriSet_le` and
  `LaurentMoment.sum_abs_mul_le_holder_four_thirds`: $L^{4/3}$ bound on $\lvert l - M \rvert$ and
  Hölder $(4/3, 4)$ permutation inequality.
-/

public section

open Finset

namespace LaurentMoment

/-! ### Exact $k$-Degree Sum on $\mathcal{I}(M, q, 0)$ -/

/-- Exact $k$-degree sum identity
$6 \sum_{(k, l) \in \mathcal{I}(M, q, 0)} k = q^2 (2 M^3 + M) + 3 q M^2$. -/
theorem six_mul_sum_fst_liftedTriSet_zero (M q : ℕ) :
    6 * ∑ p ∈ LaurentZero.liftedTriSet M q 0, p.1 =
      q ^ 2 * (2 * M ^ 3 + M) + 3 * q * M ^ 2 := by
  have h1 := LaurentZero.two_mul_sum_fst_liftedTriSet M q 0
  have h2 := LaurentZero.three_mul_sum_liftedTriDeg_sq M q 0
  have h3 := LaurentZero.sum_liftedTriDeg M q 0
  rw [Finset.sum_add_distrib] at h1
  simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] at h2 h3
  zify at h1 h2 h3 ⊢
  linarith

/-- Real form of $\sum_{(k, l) \in \mathcal{I}(M, q, 0)} k$. -/
theorem sum_fst_liftedTriSet_zero_real (M q : ℕ) :
    ∑ p ∈ LaurentZero.liftedTriSet M q 0, (p.1 : ℝ) =
      (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 3 + (q : ℝ) ^ 2 * (M : ℝ) / 6 +
        (q : ℝ) * (M : ℝ) ^ 2 / 2 := by
  have h : 6 * ∑ p ∈ LaurentZero.liftedTriSet M q 0, (p.1 : ℝ) =
      (q : ℝ) ^ 2 * (2 * (M : ℝ) ^ 3 + (M : ℝ)) + 3 * (q : ℝ) * (M : ℝ) ^ 2 := by
    exact_mod_cast six_mul_sum_fst_liftedTriSet_zero M q
  linarith

/-! ### Unconditional Telescoping Fourth-Moment Bounds on `latticeDiamond` -/

private noncomputable def potF4 (R x : ℝ) : ℝ :=
  (6 * R * x ^ 5 - 5 * x ^ 6) / 30

private theorem potF4_step {R u h : ℝ} (hh : 0 ≤ h) (hu : h ≤ u) (hw : 0 ≤ R - h - u) :
    2 * h * u ^ 4 * (R - h - u) ≤ potF4 R (u + h) - potF4 R (u - h) := by
  set t : ℝ := u - h
  set w : ℝ := R - h - u
  have ht : 0 ≤ t := by simp only [t]; linarith
  have hu_eq : u = h + t := by simp only [t]; ring
  have hR_eq : R = h + t + h + w := by simp only [t, w]; ring
  have hdiff : 30 * (potF4 R (u + h) - potF4 R (u - h) - 2 * h * u ^ 4 * w) =
      132 * h ^ 5 * w + 64 * h ^ 6 + 240 * t * h ^ 4 * w + 192 * t * h ^ 5 +
        120 * t ^ 2 * h ^ 3 * w + 240 * t ^ 2 * h ^ 4 + 160 * t ^ 3 * h ^ 3 +
        60 * t ^ 4 * h ^ 2 := by
    simp only [potF4, hu_eq, hR_eq]; ring
  have hnn : 0 ≤ 30 * (potF4 R (u + h) - potF4 R (u - h) - 2 * h * u ^ 4 * w) := by
    rw [hdiff]; positivity
  linarith

private theorem potF4_nonneg {R x : ℝ} (hx : 0 ≤ x) (hxR : x ≤ R) : 0 ≤ potF4 R x := by
  set y : ℝ := R - x
  have hy : 0 ≤ y := by simp only [y]; linarith
  have hR : R = x + y := by simp only [y]; ring
  have heq : 30 * potF4 R x = 6 * x ^ 5 * y + x ^ 6 := by simp only [potF4, hR]; ring
  have hnn : 0 ≤ 30 * potF4 R x := by rw [heq]; positivity
  linarith

private theorem potF4_le_top {R x : ℝ} (hx : 0 ≤ x) (hxR : x ≤ R) :
    potF4 R x ≤ R ^ 6 / 30 := by
  set y : ℝ := R - x
  have hy : 0 ≤ y := by simp only [y]; linarith
  have hR : R = x + y := by simp only [y]; ring
  have heq : 30 * (R ^ 6 / 30 - potF4 R x) =
      y ^ 6 + 6 * x * y ^ 5 + 15 * x ^ 2 * y ^ 4 + 20 * x ^ 3 * y ^ 3 +
        15 * x ^ 4 * y ^ 2 := by
    simp only [potF4, hR]; ring
  have hnn : 0 ≤ 30 * (R ^ 6 / 30 - potF4 R x) := by rw [heq]; positivity
  linarith

private noncomputable def potF22 (R x : ℝ) : ℝ :=
  (20 * R ^ 3 * x ^ 3 - 45 * R ^ 2 * x ^ 4 + 36 * R * x ^ 5 - 10 * x ^ 6) / 60

private theorem potF22_step {R u h : ℝ} (hh : 0 ≤ h) (hu : h ≤ u) (hw : 0 ≤ R - h - u) :
    2 * h * u ^ 2 * (R - h - u) ^ 3 ≤ potF22 R (u + h) - potF22 R (u - h) := by
  set t : ℝ := u - h
  set w : ℝ := R - h - u
  have ht : 0 ≤ t := by simp only [t]; linarith
  have hu_eq : u = h + t := by simp only [t]; ring
  have hR_eq : R = h + t + h + w := by simp only [t, w]; ring
  have hdiff : 60 * (potF22 R (u + h) - potF22 R (u - h) - 2 * h * u ^ 2 * w ^ 3) =
      40 * h ^ 3 * w ^ 3 + 240 * h ^ 4 * w ^ 2 + 192 * h ^ 5 * w + 64 * h ^ 6 +
        480 * t * h ^ 3 * w ^ 2 + 480 * t * h ^ 4 * w + 192 * t * h ^ 5 +
        360 * t ^ 2 * h ^ 2 * w ^ 2 + 480 * t ^ 2 * h ^ 3 * w + 240 * t ^ 2 * h ^ 4 := by
    simp only [potF22, hu_eq, hR_eq]; ring
  have hnn : 0 ≤ 60 * (potF22 R (u + h) - potF22 R (u - h) - 2 * h * u ^ 2 * w ^ 3) := by
    rw [hdiff]; positivity
  linarith

private theorem potF22_nonneg {R x : ℝ} (hx : 0 ≤ x) (hxR : x ≤ R) : 0 ≤ potF22 R x := by
  set y : ℝ := R - x
  have hy : 0 ≤ y := by simp only [y]; linarith
  have hR : R = x + y := by simp only [y]; ring
  have heq : 60 * potF22 R x =
      20 * x ^ 3 * y ^ 3 + 15 * x ^ 4 * y ^ 2 + 6 * x ^ 5 * y + x ^ 6 := by
    simp only [potF22, hR]; ring
  have hnn : 0 ≤ 60 * potF22 R x := by rw [heq]; positivity
  linarith

private theorem potF22_le_top {R x : ℝ} (hx : 0 ≤ x) (hxR : x ≤ R) :
    potF22 R x ≤ R ^ 6 / 60 := by
  set y : ℝ := R - x
  have hy : 0 ≤ y := by simp only [y]; linarith
  have hR : R = x + y := by simp only [y]; ring
  have heq : 60 * (R ^ 6 / 60 - potF22 R x) =
      y ^ 6 + 6 * x * y ^ 5 + 15 * x ^ 2 * y ^ 4 := by
    simp only [potF22, hR]; ring
  have hnn : 0 ≤ 60 * (R ^ 6 / 60 - potF22 R x) := by rw [heq]; positivity
  linarith

private theorem sum_Icc_telescope (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (f k - f (k - 1)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    simp only [Nat.add_sub_cancel]
    ring

private theorem sum_sq_Icc_le_cube (S : ℕ) :
    ∑ s ∈ Finset.Icc 1 S, (s : ℝ) ^ 2 ≤ ((S : ℝ) + 1 / 2) ^ 3 / 3 := by
  have hstep : ∀ s ∈ Finset.Icc 1 S,
      (s : ℝ) ^ 2 ≤ (((s : ℝ) + 1 / 2) ^ 3 - (((s - 1 : ℕ) : ℝ) + 1 / 2) ^ 3) / 3 := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    have hs1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
      rw [Nat.cast_sub hs.1, Nat.cast_one]
    rw [hs1]
    nlinarith
  calc ∑ s ∈ Finset.Icc 1 S, (s : ℝ) ^ 2
      ≤ ∑ s ∈ Finset.Icc 1 S,
          ((((s : ℝ) + 1 / 2) ^ 3 / 3) - ((((s - 1 : ℕ) : ℝ) + 1 / 2) ^ 3 / 3)) :=
        Finset.sum_le_sum fun s hs ↦ by linarith [hstep s hs]
    _ = ((S : ℝ) + 1 / 2) ^ 3 / 3 - ((0 : ℝ) + 1 / 2) ^ 3 / 3 := by
        have h := sum_Icc_telescope (fun k ↦ ((k : ℝ) + 1 / 2) ^ 3 / 3) S
        simpa only [Nat.cast_zero] using h
    _ ≤ ((S : ℝ) + 1 / 2) ^ 3 / 3 := by norm_num

private theorem natAbs_cast_eq_abs (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rcases le_total 0 z with hz | hz
  · have h1 : ((z.natAbs : ℤ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.natAbs_of_nonneg hz
    have h2 : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    rw [abs_of_nonneg h2, ← h1, Int.cast_natCast]
  · have h1 : ((z.natAbs : ℤ) : ℝ) = -(z : ℝ) := by
      have : (z.natAbs : ℤ) = -z := by omega
      exact_mod_cast this
    have h2 : (z : ℝ) ≤ 0 := by exact_mod_cast hz
    rw [abs_of_nonpos h2, ← h1, Int.cast_natCast]

private theorem latticeDiamond_eq_biUnion {a₁ a₂ T : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hT : 0 ≤ T) :
    LaurentZero.latticeDiamond a₁ a₂ T =
      (Finset.Icc (-((⌊T / a₁⌋₊ : ℕ) : ℤ)) (⌊T / a₁⌋₊ : ℕ)).biUnion fun r ↦
        (Finset.Icc (-((⌊(T - a₁ * |(r : ℝ)|) / a₂⌋₊ : ℕ) : ℤ))
          (⌊(T - a₁ * |(r : ℝ)|) / a₂⌋₊ : ℕ)).image fun s ↦ (r, s) := by
  ext ⟨r, s⟩
  rw [LaurentZero.mem_latticeDiamond ha₁ ha₂]
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Prod.mk.injEq]
  constructor
  · intro h
    have hr_abs : |(r : ℝ)| ≤ T / a₁ := by
      rw [le_div_iff₀ ha₁, mul_comm]
      have : 0 ≤ a₂ * |(s : ℝ)| := by positivity
      linarith
    have hr_nat : r.natAbs ≤ ⌊T / a₁⌋₊ := by
      rw [Nat.le_floor_iff (div_nonneg hT ha₁.le), natAbs_cast_eq_abs]
      exact hr_abs
    have hr_bd : -((⌊T / a₁⌋₊ : ℕ) : ℤ) ≤ r ∧ r ≤ (⌊T / a₁⌋₊ : ℕ) := by omega
    have hrem_nn : 0 ≤ (T - a₁ * |(r : ℝ)|) / a₂ := by
      apply div_nonneg _ ha₂.le
      have : 0 ≤ a₂ * |(s : ℝ)| := by positivity
      linarith
    have hs_abs : |(s : ℝ)| ≤ (T - a₁ * |(r : ℝ)|) / a₂ := by
      rw [le_div_iff₀ ha₂, mul_comm]; linarith
    have hs_nat : s.natAbs ≤ ⌊(T - a₁ * |(r : ℝ)|) / a₂⌋₊ := by
      rw [Nat.le_floor_iff hrem_nn, natAbs_cast_eq_abs]
      exact hs_abs
    exact ⟨r, hr_bd, s, ⟨by omega, by omega⟩, rfl, rfl⟩
  · rintro ⟨r', hr', s', hs', h1, h2⟩
    subst h1; subst h2
    have hr_nat : r'.natAbs ≤ ⌊T / a₁⌋₊ := by omega
    have hr_le : |(r' : ℝ)| ≤ T / a₁ := by
      have h1 : (r'.natAbs : ℝ) ≤ (⌊T / a₁⌋₊ : ℝ) := by exact_mod_cast hr_nat
      have h2 : (⌊T / a₁⌋₊ : ℝ) ≤ T / a₁ := Nat.floor_le (div_nonneg hT ha₁.le)
      rw [← natAbs_cast_eq_abs]; linarith
    have hrem_nn : 0 ≤ (T - a₁ * |(r' : ℝ)|) / a₂ := by
      apply div_nonneg _ ha₂.le
      have := (le_div_iff₀ ha₁).mp hr_le
      linarith
    have hs_nat : s'.natAbs ≤ ⌊(T - a₁ * |(r' : ℝ)|) / a₂⌋₊ := by omega
    have hs_le : |(s' : ℝ)| ≤ (T - a₁ * |(r' : ℝ)|) / a₂ := by
      have h1 : (s'.natAbs : ℝ) ≤ (⌊(T - a₁ * |(r' : ℝ)|) / a₂⌋₊ : ℝ) := by exact_mod_cast hs_nat
      have h2 : (⌊(T - a₁ * |(r' : ℝ)|) / a₂⌋₊ : ℝ) ≤ (T - a₁ * |(r' : ℝ)|) / a₂ :=
        Nat.floor_le hrem_nn
      rw [← natAbs_cast_eq_abs]; linarith
    have := (le_div_iff₀ ha₂).mp hs_le
    linarith

private theorem sum_Icc_neg_nat_even (f : ℕ → ℝ) (n : ℕ) (hf0 : f 0 = 0) :
    ∑ z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), f z.natAbs =
      2 * ∑ k ∈ Finset.Icc 1 n, f k := by
  induction n with
  | zero => simp [hf0]
  | succ m ih =>
    have h1 : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert (-((m + 1 : ℕ) : ℤ))
          (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
      h2, Finset.sum_insert (by simp)]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    ring

private lemma pairwiseDisjoint_image_pair_left {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → Finset β) :
    (s : Set α).PairwiseDisjoint (fun a ↦ (f a).image fun b ↦ (a, b)) := by
  intro a₁ _ a₂ _ hne
  simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
  rintro p ⟨_, _, rfl⟩ ⟨_, _, h⟩
  exact hne (Prod.mk.inj h).1.symm

private lemma pairwiseDisjoint_image_pair_right {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset β) (f : β → Finset α) :
    (s : Set β).PairwiseDisjoint (fun b ↦ (f b).image fun a ↦ (a, b)) := by
  intro b₁ _ b₂ _ hne
  simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
  rintro p ⟨_, _, rfl⟩ ⟨_, _, h⟩
  exact hne (Prod.mk.inj h).2.symm

/-- Unconditional fourth-moment bound on $a_1 r$ over the weighted lattice diamond
$\Omega_T(a_1, a_2)$. -/
theorem sum_fourth_r_latticeDiamond_le {a₁ a₂ T : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hT : 0 ≤ T) :
    ∑ p ∈ LaurentZero.latticeDiamond a₁ a₂ T, (a₁ * (p.1 : ℝ)) ^ 4 ≤
      2 / (15 * a₁ * a₂) * (T + (a₁ + a₂) / 2) ^ 6 := by
  rw [latticeDiamond_eq_biUnion ha₁ ha₂ hT, Finset.sum_biUnion]
  · set Rr : ℕ := ⌊T / a₁⌋₊
    set R : ℝ := T + (a₁ + a₂) / 2
    have hterm : ∀ r ∈ Finset.Icc (-(Rr : ℤ)) (Rr : ℤ),
        ∑ p ∈ (Finset.Icc (-((⌊(T - a₁ * |(r : ℝ)|) / a₂⌋₊ : ℕ) : ℤ))
            (⌊(T - a₁ * |(r : ℝ)|) / a₂⌋₊ : ℕ)).image (fun s ↦ (r, s)),
          (a₁ * (p.1 : ℝ)) ^ 4 =
        (a₁ * (r.natAbs : ℝ)) ^ 4 * (2 * (⌊(T - a₁ * (r.natAbs : ℝ)) / a₂⌋₊ : ℝ) + 1) := by
      intro r _
      rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
      simp only [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
      set S : ℕ := ⌊(T - a₁ * |(r : ℝ)|) / a₂⌋₊
      have hcard : (((S : ℤ) + 1 - -(S : ℤ)).toNat : ℝ) = 2 * (S : ℝ) + 1 := by
        have : ((S : ℤ) + 1 - -(S : ℤ)).toNat = 2 * S + 1 := by omega
        rw [this]; push_cast; ring
      have habs : |(r : ℝ)| = (r.natAbs : ℝ) := (natAbs_cast_eq_abs r).symm
      have hpow : (a₁ * (r : ℝ)) ^ 4 = (a₁ * (r.natAbs : ℝ)) ^ 4 := by
        have hsq : ((r : ℝ)) ^ 2 = ((r.natAbs : ℝ)) ^ 2 := by
          rw [← sq_abs (r : ℝ), habs]
        calc (a₁ * (r : ℝ)) ^ 4 = a₁ ^ 4 * ((r : ℝ) ^ 2) ^ 2 := by ring
          _ = a₁ ^ 4 * ((r.natAbs : ℝ) ^ 2) ^ 2 := by rw [hsq]
          _ = (a₁ * (r.natAbs : ℝ)) ^ 4 := by ring
      rw [hcard, hpow, mul_comm]
      simp only [S, habs]
    rw [Finset.sum_congr rfl hterm]
    rw [sum_Icc_neg_nat_even
      (fun k ↦ (a₁ * (k : ℝ)) ^ 4 * (2 * (⌊(T - a₁ * (k : ℝ)) / a₂⌋₊ : ℝ) + 1)) Rr (by simp)]
    have hstep : ∀ k ∈ Finset.Icc 1 Rr,
        2 * ((a₁ * (k : ℝ)) ^ 4 * (2 * (⌊(T - a₁ * (k : ℝ)) / a₂⌋₊ : ℝ) + 1)) ≤
          (4 / (a₁ * a₂)) *
            (potF4 R (a₁ * (k : ℝ) + a₁ / 2) - potF4 R (a₁ * ((k - 1 : ℕ) : ℝ) + a₁ / 2)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_le : (k : ℝ) ≤ T / a₁ :=
        (Nat.cast_le.mpr hk.2).trans (Nat.floor_le (div_nonneg hT ha₁.le))
      have ha1k_le : a₁ * (k : ℝ) ≤ T := by
        have := (le_div_iff₀ ha₁).mp hk_le; linarith
      have hrem_nn : 0 ≤ (T - a₁ * (k : ℝ)) / a₂ := div_nonneg (by linarith) ha₂.le
      have hfl : (⌊(T - a₁ * (k : ℝ)) / a₂⌋₊ : ℝ) ≤ (T - a₁ * (k : ℝ)) / a₂ :=
        Nat.floor_le hrem_nn
      set u : ℝ := a₁ * (k : ℝ)
      set h : ℝ := a₁ / 2
      have hw_eq : R - h - u = T - a₁ * (k : ℝ) + a₂ / 2 := by simp only [R, h, u]; ring
      have hw_nn : 0 ≤ R - h - u := by rw [hw_eq]; linarith
      have hu_ge : h ≤ u := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
        simp only [h, u]; nlinarith
      have h2S : 2 * (⌊(T - a₁ * (k : ℝ)) / a₂⌋₊ : ℝ) + 1 ≤ (2 / a₂) * (R - h - u) := by
        rw [hw_eq]
        have : 2 * ((T - a₁ * (k : ℝ)) / a₂) + 1 = (2 / a₂) * (T - a₁ * (k : ℝ) + a₂ / 2) := by
          field_simp
        linarith
      have hpot := potF4_step (R := R) (u := u) (h := h) (by positivity) hu_ge hw_nn
      have hkm1 : a₁ * ((k - 1 : ℕ) : ℝ) + a₁ / 2 = u - h := by
        rw [Nat.cast_sub hk.1, Nat.cast_one]
        simp only [u, h]; ring
      rw [hkm1]
      have hscale : 2 * (u ^ 4 * ((2 / a₂) * (R - h - u))) =
          (4 / (a₁ * a₂)) * (2 * h * u ^ 4 * (R - h - u)) := by
        simp only [h]; field_simp; ring
      have hu4 : 0 ≤ u ^ 4 := by positivity
      calc 2 * (u ^ 4 * (2 * (⌊(T - a₁ * (k : ℝ)) / a₂⌋₊ : ℝ) + 1))
          ≤ 2 * (u ^ 4 * ((2 / a₂) * (R - h - u))) := by nlinarith
        _ = (4 / (a₁ * a₂)) * (2 * h * u ^ 4 * (R - h - u)) := hscale
        _ ≤ (4 / (a₁ * a₂)) * (potF4 R (u + h) - potF4 R (u - h)) := by
            exact mul_le_mul_of_nonneg_left hpot (by positivity)
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.Icc 1 Rr,
            2 * ((a₁ * (k : ℝ)) ^ 4 * (2 * (⌊(T - a₁ * (k : ℝ)) / a₂⌋₊ : ℝ) + 1))
        ≤ ∑ k ∈ Finset.Icc 1 Rr,
            (4 / (a₁ * a₂)) *
              (potF4 R (a₁ * (k : ℝ) + a₁ / 2) - potF4 R (a₁ * ((k - 1 : ℕ) : ℝ) + a₁ / 2)) :=
          Finset.sum_le_sum hstep
      _ = (4 / (a₁ * a₂)) * (potF4 R (a₁ * (Rr : ℝ) + a₁ / 2) - potF4 R (a₁ / 2)) := by
          rw [← Finset.mul_sum,
            sum_Icc_telescope (fun k ↦ potF4 R (a₁ * (k : ℝ) + a₁ / 2)) Rr]
          simp
      _ ≤ (4 / (a₁ * a₂)) * (R ^ 6 / 30) := by
          have htop_le : a₁ * (Rr : ℝ) + a₁ / 2 ≤ R := by
            have hfl : (Rr : ℝ) ≤ T / a₁ := Nat.floor_le (div_nonneg hT ha₁.le)
            have : a₁ * (Rr : ℝ) ≤ T := by have := (le_div_iff₀ ha₁).mp hfl; linarith
            simp only [R]; linarith
          have hbot_le : a₁ / 2 ≤ R := by simp only [R]; linarith
          have h1 := potF4_le_top (by positivity : 0 ≤ a₁ * (Rr : ℝ) + a₁ / 2) htop_le
          have h2 := potF4_nonneg (by positivity : 0 ≤ a₁ / 2) hbot_le
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 / (15 * a₁ * a₂) * R ^ 6 := by field_simp; ring
  · exact pairwiseDisjoint_image_pair_left _ _

/-- Unconditional fourth-moment bound on $a_2 s$ over $\Omega_T(a_1, a_2)$, by coordinate swap. -/
theorem sum_fourth_s_latticeDiamond_le {a₁ a₂ T : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hT : 0 ≤ T) :
    ∑ p ∈ LaurentZero.latticeDiamond a₁ a₂ T, (a₂ * (p.2 : ℝ)) ^ 4 ≤
      2 / (15 * a₁ * a₂) * (T + (a₁ + a₂) / 2) ^ 6 := by
  have hswap : ∑ p ∈ LaurentZero.latticeDiamond a₁ a₂ T, (a₂ * (p.2 : ℝ)) ^ 4 =
      ∑ p ∈ LaurentZero.latticeDiamond a₂ a₁ T, (a₂ * (p.1 : ℝ)) ^ 4 := by
    refine Finset.sum_nbij (fun p ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [LaurentZero.mem_latticeDiamond ha₁ ha₂] at hp
      rw [LaurentZero.mem_latticeDiamond ha₂ ha₁]; linarith
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro q hq
      simp only [Finset.mem_coe] at hq ⊢
      rw [LaurentZero.mem_latticeDiamond ha₂ ha₁] at hq
      exact ⟨(q.2, q.1), (LaurentZero.mem_latticeDiamond ha₁ ha₂).mpr (by linarith), rfl⟩
    · intro _ _; rfl
  rw [hswap]
  have h := sum_fourth_r_latticeDiamond_le ha₂ ha₁ hT
  have heq : 2 / (15 * a₂ * a₁) * (T + (a₂ + a₁) / 2) ^ 6 =
      2 / (15 * a₁ * a₂) * (T + (a₁ + a₂) / 2) ^ 6 := by ring
  linarith

/-- Unconditional mixed fourth-moment bound on $(a_1 r)^2 (a_2 s)^2$ over $\Omega_T(a_1, a_2)$. -/
theorem sum_sq_mul_sq_latticeDiamond_le {a₁ a₂ T : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hT : 0 ≤ T) :
    ∑ p ∈ LaurentZero.latticeDiamond a₁ a₂ T,
        (a₁ * (p.1 : ℝ)) ^ 2 * (a₂ * (p.2 : ℝ)) ^ 2 ≤
      1 / (45 * a₁ * a₂) * (T + (a₁ + a₂) / 2) ^ 6 := by
  rw [latticeDiamond_eq_biUnion ha₁ ha₂ hT, Finset.sum_biUnion]
  · set Rr : ℕ := ⌊T / a₁⌋₊
    set R : ℝ := T + (a₁ + a₂) / 2
    have hterm : ∀ r ∈ Finset.Icc (-(Rr : ℤ)) (Rr : ℤ),
        ∑ p ∈ (Finset.Icc (-((⌊(T - a₁ * |(r : ℝ)|) / a₂⌋₊ : ℕ) : ℤ))
            (⌊(T - a₁ * |(r : ℝ)|) / a₂⌋₊ : ℕ)).image (fun s ↦ (r, s)),
          (a₁ * (p.1 : ℝ)) ^ 2 * (a₂ * (p.2 : ℝ)) ^ 2 =
        (a₁ * (r.natAbs : ℝ)) ^ 2 * a₂ ^ 2 *
          (2 * ∑ s ∈ Finset.Icc 1 ⌊(T - a₁ * (r.natAbs : ℝ)) / a₂⌋₊, (s : ℝ) ^ 2) := by
      intro r _
      rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
      have habs : |(r : ℝ)| = (r.natAbs : ℝ) := (natAbs_cast_eq_abs r).symm
      have hsq_r : (a₁ * (r : ℝ)) ^ 2 = (a₁ * (r.natAbs : ℝ)) ^ 2 := by
        have : (r : ℝ) ^ 2 = (r.natAbs : ℝ) ^ 2 := by rw [← sq_abs (r : ℝ), habs]
        calc (a₁ * (r : ℝ)) ^ 2 = a₁ ^ 2 * (r : ℝ) ^ 2 := by ring
          _ = a₁ ^ 2 * (r.natAbs : ℝ) ^ 2 := by rw [this]
          _ = (a₁ * (r.natAbs : ℝ)) ^ 2 := by ring
      have hinner : ∀ s : ℤ, (a₁ * (r : ℝ)) ^ 2 * (a₂ * (s : ℝ)) ^ 2 =
          ((a₁ * (r.natAbs : ℝ)) ^ 2 * a₂ ^ 2) * (s.natAbs : ℝ) ^ 2 := by
        intro s
        have hs : (s : ℝ) ^ 2 = (s.natAbs : ℝ) ^ 2 := by
          rw [← sq_abs (s : ℝ), ← natAbs_cast_eq_abs]
        rw [hsq_r]; linear_combination (a₁ * (r.natAbs : ℝ)) ^ 2 * a₂ ^ 2 * hs
      simp_rw [hinner, ← Finset.mul_sum, habs]
      congr 1
      exact sum_Icc_neg_nat_even (fun k ↦ (k : ℝ) ^ 2) _ (by simp)
    rw [Finset.sum_congr rfl hterm]
    rw [sum_Icc_neg_nat_even
      (fun k ↦ (a₁ * (k : ℝ)) ^ 2 * a₂ ^ 2 *
        (2 * ∑ s ∈ Finset.Icc 1 ⌊(T - a₁ * (k : ℝ)) / a₂⌋₊, (s : ℝ) ^ 2)) Rr (by simp)]
    have hstep : ∀ k ∈ Finset.Icc 1 Rr,
        2 * ((a₁ * (k : ℝ)) ^ 2 * a₂ ^ 2 *
            (2 * ∑ s ∈ Finset.Icc 1 ⌊(T - a₁ * (k : ℝ)) / a₂⌋₊, (s : ℝ) ^ 2)) ≤
          (4 / (3 * a₁ * a₂)) *
            (potF22 R (a₁ * (k : ℝ) + a₁ / 2) -
              potF22 R (a₁ * ((k - 1 : ℕ) : ℝ) + a₁ / 2)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_le : (k : ℝ) ≤ T / a₁ :=
        (Nat.cast_le.mpr hk.2).trans (Nat.floor_le (div_nonneg hT ha₁.le))
      have ha1k_le : a₁ * (k : ℝ) ≤ T := by
        have := (le_div_iff₀ ha₁).mp hk_le; linarith
      have hrem_nn : 0 ≤ (T - a₁ * (k : ℝ)) / a₂ := div_nonneg (by linarith) ha₂.le
      set S : ℕ := ⌊(T - a₁ * (k : ℝ)) / a₂⌋₊
      have hfl : (S : ℝ) ≤ (T - a₁ * (k : ℝ)) / a₂ := Nat.floor_le hrem_nn
      set u : ℝ := a₁ * (k : ℝ)
      set h : ℝ := a₁ / 2
      have hw_eq : R - h - u = T - a₁ * (k : ℝ) + a₂ / 2 := by simp only [R, h, u]; ring
      have hw_nn : 0 ≤ R - h - u := by rw [hw_eq]; linarith
      have hu_ge : h ≤ u := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
        simp only [h, u]; nlinarith
      have hS_le : a₂ * ((S : ℝ) + 1 / 2) ≤ R - h - u := by
        rw [hw_eq]
        have : a₂ * ((T - a₁ * (k : ℝ)) / a₂) = T - a₁ * (k : ℝ) := mul_div_cancel₀ _ ha₂.ne'
        nlinarith
      have hS_cube : a₂ ^ 2 * ((S : ℝ) + 1 / 2) ^ 3 / 3 ≤ (R - h - u) ^ 3 / (3 * a₂) := by
        have h3 : (a₂ * ((S : ℝ) + 1 / 2)) ^ 3 ≤ (R - h - u) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hS_le 3
        have hlhs : a₂ ^ 2 * ((S : ℝ) + 1 / 2) ^ 3 / 3 =
            (a₂ * ((S : ℝ) + 1 / 2)) ^ 3 / (3 * a₂) := by field_simp
        rw [hlhs]
        exact div_le_div_of_nonneg_right h3 (by positivity)
      have hsum_sq : a₂ ^ 2 * ∑ s ∈ Finset.Icc 1 S, (s : ℝ) ^ 2 ≤
          (R - h - u) ^ 3 / (3 * a₂) :=
        le_trans (by
          have := mul_le_mul_of_nonneg_left (sum_sq_Icc_le_cube S) (by positivity : 0 ≤ a₂ ^ 2)
          linarith) hS_cube
      have hpot := potF22_step (R := R) (u := u) (h := h) (by positivity) hu_ge hw_nn
      have hkm1 : a₁ * ((k - 1 : ℕ) : ℝ) + a₁ / 2 = u - h := by
        rw [Nat.cast_sub hk.1, Nat.cast_one]
        simp only [u, h]; ring
      rw [hkm1]
      have hscale : 4 * u ^ 2 * ((R - h - u) ^ 3 / (3 * a₂)) =
          (4 / (3 * a₁ * a₂)) * (2 * h * u ^ 2 * (R - h - u) ^ 3) := by
        simp only [h]; field_simp
      have hu2 : 0 ≤ 4 * u ^ 2 := by positivity
      calc 2 * (u ^ 2 * a₂ ^ 2 * (2 * ∑ s ∈ Finset.Icc 1 S, (s : ℝ) ^ 2))
          = 4 * u ^ 2 * (a₂ ^ 2 * ∑ s ∈ Finset.Icc 1 S, (s : ℝ) ^ 2) := by ring
        _ ≤ 4 * u ^ 2 * ((R - h - u) ^ 3 / (3 * a₂)) :=
            mul_le_mul_of_nonneg_left hsum_sq hu2
        _ = (4 / (3 * a₁ * a₂)) * (2 * h * u ^ 2 * (R - h - u) ^ 3) := hscale
        _ ≤ (4 / (3 * a₁ * a₂)) * (potF22 R (u + h) - potF22 R (u - h)) :=
            mul_le_mul_of_nonneg_left hpot (by positivity)
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.Icc 1 Rr,
            2 * ((a₁ * (k : ℝ)) ^ 2 * a₂ ^ 2 *
              (2 * ∑ s ∈ Finset.Icc 1 ⌊(T - a₁ * (k : ℝ)) / a₂⌋₊, (s : ℝ) ^ 2))
        ≤ ∑ k ∈ Finset.Icc 1 Rr,
            (4 / (3 * a₁ * a₂)) *
              (potF22 R (a₁ * (k : ℝ) + a₁ / 2) -
                potF22 R (a₁ * ((k - 1 : ℕ) : ℝ) + a₁ / 2)) :=
          Finset.sum_le_sum hstep
      _ = (4 / (3 * a₁ * a₂)) * (potF22 R (a₁ * (Rr : ℝ) + a₁ / 2) - potF22 R (a₁ / 2)) := by
          rw [← Finset.mul_sum,
            sum_Icc_telescope (fun k ↦ potF22 R (a₁ * (k : ℝ) + a₁ / 2)) Rr]
          simp
      _ ≤ (4 / (3 * a₁ * a₂)) * (R ^ 6 / 60) := by
          have htop_le : a₁ * (Rr : ℝ) + a₁ / 2 ≤ R := by
            have hfl : (Rr : ℝ) ≤ T / a₁ := Nat.floor_le (div_nonneg hT ha₁.le)
            have : a₁ * (Rr : ℝ) ≤ T := by have := (le_div_iff₀ ha₁).mp hfl; linarith
            simp only [R]; linarith
          have hbot_le : a₁ / 2 ≤ R := by simp only [R]; linarith
          have h1 := potF22_le_top (by positivity : 0 ≤ a₁ * (Rr : ℝ) + a₁ / 2) htop_le
          have h2 := potF22_nonneg (by positivity : 0 ≤ a₁ / 2) hbot_le
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / (45 * a₁ * a₂) * R ^ 6 := by field_simp; ring
  · exact pairwiseDisjoint_image_pair_left _ _

private theorem sum_odd_latticeDiamond_eq_zero {a₁ a₂ T : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (f : ℤ × ℤ → ℝ) (hodd : ∀ p : ℤ × ℤ, f (p.1, -p.2) = -f p) :
    ∑ p ∈ LaurentZero.latticeDiamond a₁ a₂ T, f p = 0 := by
  have hneg : ∑ p ∈ LaurentZero.latticeDiamond a₁ a₂ T, f p =
      ∑ p ∈ LaurentZero.latticeDiamond a₁ a₂ T, -f p := by
    refine Finset.sum_nbij (fun p ↦ (p.1, -p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [LaurentZero.mem_latticeDiamond ha₁ ha₂] at hp ⊢
      simpa [abs_neg] using hp
    · intro p₁ _ p₂ _ h
      have h1 := (Prod.mk.inj h).1
      have h2 := (Prod.mk.inj h).2
      exact Prod.ext h1 (by omega)
    · intro q hq
      simp only [Finset.mem_coe] at hq ⊢
      rw [LaurentZero.mem_latticeDiamond ha₁ ha₂] at hq
      refine ⟨(q.1, -q.2), (LaurentZero.mem_latticeDiamond ha₁ ha₂).mpr ?_, by simp⟩
      simpa [abs_neg] using hq
    · intro p _
      linarith [hodd p]
  rw [Finset.sum_neg_distrib] at hneg
  linarith

/-- Unconditional fourth-moment bound for any real linear combination
$x_1 (a_1 r) + x_2 (a_2 s)$ over the weighted lattice diamond $\Omega_T(a_1, a_2)$. -/
theorem sum_fourth_linComb_latticeDiamond_le {a₁ a₂ T : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hT : 0 ≤ T) (x₁ x₂ : ℝ) :
    ∑ p ∈ LaurentZero.latticeDiamond a₁ a₂ T,
        (x₁ * (a₁ * (p.1 : ℝ)) + x₂ * (a₂ * (p.2 : ℝ))) ^ 4 ≤
      2 / (15 * a₁ * a₂) * (x₁ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 4) *
        (T + (a₁ + a₂) / 2) ^ 6 := by
  set Ω := LaurentZero.latticeDiamond a₁ a₂ T
  have hexp : ∀ p : ℤ × ℤ,
      (x₁ * (a₁ * (p.1 : ℝ)) + x₂ * (a₂ * (p.2 : ℝ))) ^ 4 =
        x₁ ^ 4 * (a₁ * (p.1 : ℝ)) ^ 4 +
        4 * x₁ ^ 3 * x₂ * ((a₁ * (p.1 : ℝ)) ^ 3 * (a₂ * (p.2 : ℝ))) +
        6 * x₁ ^ 2 * x₂ ^ 2 * ((a₁ * (p.1 : ℝ)) ^ 2 * (a₂ * (p.2 : ℝ)) ^ 2) +
        4 * x₁ * x₂ ^ 3 * ((a₁ * (p.1 : ℝ)) * (a₂ * (p.2 : ℝ)) ^ 3) +
        x₂ ^ 4 * (a₂ * (p.2 : ℝ)) ^ 4 := fun p ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hodd1 : ∑ p ∈ Ω, (a₁ * (p.1 : ℝ)) ^ 3 * (a₂ * (p.2 : ℝ)) = 0 :=
    sum_odd_latticeDiamond_eq_zero ha₁ ha₂ _ fun p ↦ by simp
  have hodd3 : ∑ p ∈ Ω, (a₁ * (p.1 : ℝ)) * (a₂ * (p.2 : ℝ)) ^ 3 = 0 :=
    sum_odd_latticeDiamond_eq_zero ha₁ ha₂ _ fun p ↦ by simp; ring
  rw [hodd1, hodd3]
  have h4r : ∑ p ∈ Ω, (a₁ * (p.1 : ℝ)) ^ 4 ≤
      2 / (15 * a₁ * a₂) * (T + (a₁ + a₂) / 2) ^ 6 := sum_fourth_r_latticeDiamond_le ha₁ ha₂ hT
  have h4s : ∑ p ∈ Ω, (a₂ * (p.2 : ℝ)) ^ 4 ≤
      2 / (15 * a₁ * a₂) * (T + (a₁ + a₂) / 2) ^ 6 := sum_fourth_s_latticeDiamond_le ha₁ ha₂ hT
  have h22 : ∑ p ∈ Ω, (a₁ * (p.1 : ℝ)) ^ 2 * (a₂ * (p.2 : ℝ)) ^ 2 ≤
      1 / (45 * a₁ * a₂) * (T + (a₁ + a₂) / 2) ^ 6 := sum_sq_mul_sq_latticeDiamond_le ha₁ ha₂ hT
  have hx1 : 0 ≤ x₁ ^ 4 := by positivity
  have hx2 : 0 ≤ x₂ ^ 4 := by positivity
  have hx12 : 0 ≤ 6 * x₁ ^ 2 * x₂ ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left h4r hx1
  have h2 := mul_le_mul_of_nonneg_left h4s hx2
  have h12 := mul_le_mul_of_nonneg_left h22 hx12
  have hcoeff : x₁ ^ 4 * (2 / (15 * a₁ * a₂) * (T + (a₁ + a₂) / 2) ^ 6) +
      6 * x₁ ^ 2 * x₂ ^ 2 * (1 / (45 * a₁ * a₂) * (T + (a₁ + a₂) / 2) ^ 6) +
      x₂ ^ 4 * (2 / (15 * a₁ * a₂) * (T + (a₁ + a₂) / 2) ^ 6) =
      2 / (15 * a₁ * a₂) * (x₁ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 4) *
        (T + (a₁ + a₂) / 2) ^ 6 := by ring
  linarith

/-! ### Elementary Stirling, Superfactorial, and Log-Factorial Bounds -/

/-- Upper bound $\log(n!) \le n \log n$ for all $n \ge 1$. -/
theorem log_factorial_le_mul_log {n : ℕ} (_hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have hfac : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast Nat.factorial_le_pow n
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  calc Real.log (n.factorial : ℝ)
      ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hpos hfac
    _ = (n : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) n

private theorem log_one_add_le_frac {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u * (2 + u) / (2 * (1 + u)) := by
  let g : ℝ → ℝ := fun t ↦ t * (2 + t) / (2 * (1 + t)) - Real.log (1 + t)
  have hg_deriv : ∀ x : ℝ, 0 < x → HasDerivAt g (x ^ 2 / (2 * (1 + x) ^ 2)) x := by
    intro x hx0
    have hd1 : HasDerivAt (fun t : ℝ ↦ t * (2 + t)) (1 * (2 + x) + x * (0 + 1)) x :=
      (hasDerivAt_id x).mul ((hasDerivAt_const x (2 : ℝ)).add (hasDerivAt_id x))
    have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * (1 + t)) (2 * (0 + 1)) x :=
      ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).const_mul (2 : ℝ)
    have h1 := hd1.div hd2 (by linarith)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((0 + 1) / (1 + x)) x :=
      ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log (by dsimp; linarith)
    convert h1.sub h2 using 1
    field_simp
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ ?_
      · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_
        have hx0 : 0 ≤ x := hx; linarith
      · exact ContinuousOn.log (by fun_prop) fun x hx ↦ by
          have hx0 : 0 ≤ x := hx; linarith
    · intro x hx
      have hx0 : 0 < x := by simpa [interior_Ici] using hx
      exact (hg_deriv x hx0).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 < x := by simpa [interior_Ici] using hx
      rw [(hg_deriv x hx0).deriv]
      positivity
  have hge := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hu hu
  simp only [g, zero_mul, zero_div, add_zero, Real.log_one, sub_zero] at hge
  linarith

private theorem stirling_log_factorial_ge {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * (Real.log (k : ℝ) - 1) ≤ Real.log (k.factorial : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hlog_step : Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
      rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
      have h := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
      have heq : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by field_simp; ring
      linarith
    have hfac : Real.log ((m + 1).factorial : ℝ) =
        Real.log ((m : ℝ) + 1) + Real.log (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.log_mul hm1_pos.ne' (by exact_mod_cast (Nat.factorial_pos m).ne')]
    have hmul : (m : ℝ) * (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hlog_step hm_pos.le
      rwa [mul_one_div_cancel hm_pos.ne'] at this
    rw [hfac, Nat.cast_add, Nat.cast_one]
    linarith

private theorem sum_log_factorial_range_ge {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) * ((d : ℝ) + 1) / 2 * (Real.log (d : ℝ) - 3 / 2) ≤
      ∑ k ∈ Finset.Icc 1 d, Real.log (k.factorial : ℝ) := by
  induction d, hd using Nat.le_induction with
  | base => simp; norm_num
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hlog_step : Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
      rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
      have h := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
      have heq : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by field_simp; ring
      linarith
    have hst := stirling_log_factorial_ge (k := m + 1) (by omega)
    rw [Nat.cast_add, Nat.cast_one] at hst ⊢
    have hmul : ((m : ℝ) * ((m : ℝ) + 1) / 2) *
        (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) ≤ ((m : ℝ) + 1) / 2 := by
      have h := mul_le_mul_of_nonneg_left hlog_step
        (by positivity : 0 ≤ (m : ℝ) * ((m : ℝ) + 1) / 2)
      have heq : (m : ℝ) * ((m : ℝ) + 1) / 2 * (1 / (m : ℝ)) = ((m : ℝ) + 1) / 2 := by
        field_simp
      linarith
    linarith

private theorem sum_sq_Icc_eq (k : ℕ) :
    ∑ m ∈ Finset.Icc 1 k, (m : ℝ) ^ 2 = (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 := by
  induction k with
  | zero => simp
  | succ n ihn =>
    have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp), ihn]
    push_cast; ring

private theorem sum_id_Icc_eq (k : ℕ) :
    ∑ m ∈ Finset.Icc 1 k, (m : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  induction k with
  | zero => simp
  | succ n ihn =>
    have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp), ihn]
    push_cast; ring

private theorem sum_sq_mul_log_div_ge (M : ℕ) (hM : 1 ≤ M) :
    -((M : ℝ) ^ 3 / 9) ≤ ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ 2 * Real.log ((m : ℝ) / (M : ℝ)) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have htop : ((k + 1 : ℕ) : ℝ) ^ 2 *
        Real.log (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) = 0 := by
      rw [div_self (by exact_mod_cast (by omega : k + 1 ≠ 0)), Real.log_one, mul_zero]
    rw [htop, zero_add]
    have hsplit : ∀ m ∈ Finset.Icc 1 k,
        (m : ℝ) ^ 2 * Real.log ((m : ℝ) / ((k + 1 : ℕ) : ℝ)) =
          (m : ℝ) ^ 2 * Real.log ((m : ℝ) / (k : ℝ)) -
            (m : ℝ) ^ 2 * Real.log (1 + 1 / (k : ℝ)) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm.1
      rw [Nat.cast_add, Nat.cast_one,
        Real.log_div hm_pos.ne' hk1_pos.ne', Real.log_div hm_pos.ne' hk_pos.ne']
      have h1 : 1 + 1 / (k : ℝ) = ((k : ℝ) + 1) / (k : ℝ) := by field_simp
      rw [h1, Real.log_div hk1_pos.ne' hk_pos.ne']
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hlog := log_one_add_le_frac (u := 1 / (k : ℝ)) (by positivity)
    have hfrac : 1 / (k : ℝ) * (2 + 1 / (k : ℝ)) / (2 * (1 + 1 / (k : ℝ))) =
        (2 * (k : ℝ) + 1) / (2 * (k : ℝ) * ((k : ℝ) + 1)) := by
      field_simp
    rw [hfrac] at hlog
    have hprod : (∑ m ∈ Finset.Icc 1 k, (m : ℝ) ^ 2) * Real.log (1 + 1 / (k : ℝ)) ≤
        (2 * (k : ℝ) + 1) ^ 2 / 12 := by
      rw [sum_sq_Icc_eq]
      have h := mul_le_mul_of_nonneg_left hlog
        (by positivity : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6)
      have heq : (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 *
          ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) * ((k : ℝ) + 1))) =
          (2 * (k : ℝ) + 1) ^ 2 / 12 := by
        field_simp; ring
      linarith
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith

private theorem sum_mul_log_div_ge (M : ℕ) (hM : 1 ≤ M) :
    -((M : ℝ) ^ 2 / 4) ≤ ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * Real.log ((m : ℝ) / (M : ℝ)) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have htop : ((k + 1 : ℕ) : ℝ) *
        Real.log (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) = 0 := by
      rw [div_self (by exact_mod_cast (by omega : k + 1 ≠ 0)), Real.log_one, mul_zero]
    rw [htop, zero_add]
    have hsplit : ∀ m ∈ Finset.Icc 1 k,
        (m : ℝ) * Real.log ((m : ℝ) / ((k + 1 : ℕ) : ℝ)) =
          (m : ℝ) * Real.log ((m : ℝ) / (k : ℝ)) -
            (m : ℝ) * Real.log (1 + 1 / (k : ℝ)) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm.1
      rw [Nat.cast_add, Nat.cast_one,
        Real.log_div hm_pos.ne' hk1_pos.ne', Real.log_div hm_pos.ne' hk_pos.ne']
      have h1 : 1 + 1 / (k : ℝ) = ((k : ℝ) + 1) / (k : ℝ) := by field_simp
      rw [h1, Real.log_div hk1_pos.ne' hk_pos.ne']
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hlog := log_one_add_le_frac (u := 1 / (k : ℝ)) (by positivity)
    have hfrac : 1 / (k : ℝ) * (2 + 1 / (k : ℝ)) / (2 * (1 + 1 / (k : ℝ))) =
        (2 * (k : ℝ) + 1) / (2 * (k : ℝ) * ((k : ℝ) + 1)) := by
      field_simp
    rw [hfrac] at hlog
    have hprod : (∑ m ∈ Finset.Icc 1 k, (m : ℝ)) * Real.log (1 + 1 / (k : ℝ)) ≤
        (2 * (k : ℝ) + 1) / 4 := by
      rw [sum_id_Icc_eq]
      have h := mul_le_mul_of_nonneg_left hlog
        (by positivity : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) / 2)
      have heq : (k : ℝ) * ((k : ℝ) + 1) / 2 *
          ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) * ((k : ℝ) + 1))) =
          (2 * (k : ℝ) + 1) / 4 := by
        field_simp; ring
      linarith
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith

private theorem liftedTriSet_eq_biUnion (M q c₀ : ℕ) :
    LaurentZero.liftedTriSet M q c₀ =
      (Finset.range (2 * M + 1)).biUnion fun l ↦
        (Finset.range (LaurentZero.liftedTriDeg M q c₀ l + 1)).image fun k ↦ (k, l) := by
  ext ⟨k, l⟩
  rw [LaurentZero.mem_liftedTriSet]
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨hl, hk⟩
    exact ⟨l, by omega, k, by omega, rfl, rfl⟩
  · rintro ⟨l', hl', k', hk', h1, h2⟩
    subst h1; subst h2
    exact ⟨by omega, by omega⟩

/-- Lower bound on $\sum_{(k, l) \in \mathcal{I}(M, q, 0)} \log(k!)$. -/
theorem sum_log_factorial_liftedTriSet_ge {M q : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ q) :
    (∑ p ∈ LaurentZero.liftedTriSet M q 0, (p.1 : ℝ)) *
        (Real.log ((q : ℝ) * (M : ℝ)) - 3 / 2) -
      (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 9 - (q : ℝ) * (M : ℝ) ^ 2 / 4 ≤
    ∑ p ∈ LaurentZero.liftedTriSet M q 0, Real.log ((p.1).factorial : ℝ) := by
  have hbi : ∑ p ∈ LaurentZero.liftedTriSet M q 0, Real.log ((p.1).factorial : ℝ) =
      ∑ l ∈ Finset.range (2 * M + 1),
        ∑ k ∈ Finset.range (LaurentZero.liftedTriDeg M q 0 l + 1),
          Real.log (k.factorial : ℝ) := by
    rw [liftedTriSet_eq_biUnion, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
    · exact pairwiseDisjoint_image_pair_right _ _
  rw [hbi]
  set g : ℕ → ℝ := fun m ↦
    if m = 0 then 0
    else ((q : ℝ) * (m : ℝ)) * ((q : ℝ) * (m : ℝ) + 1) / 2 *
      Real.log ((m : ℝ) / (M : ℝ))
  have hslice_lb : ∀ l ∈ Finset.range (2 * M + 1),
      (LaurentZero.liftedTriDeg M q 0 l : ℝ) * ((LaurentZero.liftedTriDeg M q 0 l : ℝ) + 1) / 2 *
          (Real.log ((q : ℝ) * (M : ℝ)) - 3 / 2) +
        g (min l (2 * M - l)) ≤
      ∑ k ∈ Finset.range (LaurentZero.liftedTriDeg M q 0 l + 1),
        Real.log (k.factorial : ℝ) := by
    intro l _
    set m : ℕ := min l (2 * M - l)
    have hd_eq : LaurentZero.liftedTriDeg M q 0 l = q * m := by
      simp [LaurentZero.liftedTriDeg_def, m]
    rw [hd_eq]
    by_cases hm0 : m = 0
    · simp [hm0, g]
    · have hm_pos : 1 ≤ m := by omega
      have hqm_pos : 1 ≤ q * m := Nat.mul_pos hq hm_pos
      have hrange : ∑ k ∈ Finset.range (q * m + 1), Real.log (k.factorial : ℝ) =
          ∑ k ∈ Finset.Icc 1 (q * m), Real.log (k.factorial : ℝ) := by
        have hsplit : Finset.range (q * m + 1) = insert 0 (Finset.Icc 1 (q * m)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        simp
      rw [hrange]
      simp only [g, hm0, ↓reduceIte]
      have hsup := sum_log_factorial_range_ge hqm_pos
      have hlog_eq : Real.log ((q * m : ℕ) : ℝ) =
          Real.log ((q : ℝ) * (M : ℝ)) + Real.log ((m : ℝ) / (M : ℝ)) := by
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
        have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
        rw [Nat.cast_mul, Real.log_mul hq_pos.ne' hm_r.ne',
          Real.log_mul hq_pos.ne' hM_pos.ne', Real.log_div hm_r.ne' hM_pos.ne']
        ring
      rw [hlog_eq] at hsup
      rw [Nat.cast_mul] at hsup ⊢
      linarith
  have hsum_lb := Finset.sum_le_sum hslice_lb
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum_lb
  have hfirst : ∑ l ∈ Finset.range (2 * M + 1),
      (LaurentZero.liftedTriDeg M q 0 l : ℝ) *
        ((LaurentZero.liftedTriDeg M q 0 l : ℝ) + 1) / 2 =
      ∑ p ∈ LaurentZero.liftedTriSet M q 0, (p.1 : ℝ) := by
    have h2 : 2 * ∑ p ∈ LaurentZero.liftedTriSet M q 0, (p.1 : ℝ) =
        ∑ l ∈ Finset.range (2 * M + 1),
          ((LaurentZero.liftedTriDeg M q 0 l : ℝ) ^ 2 +
            (LaurentZero.liftedTriDeg M q 0 l : ℝ)) := by
      exact_mod_cast LaurentZero.two_mul_sum_fst_liftedTriSet M q 0
    have hrew : ∀ l, (LaurentZero.liftedTriDeg M q 0 l : ℝ) *
        ((LaurentZero.liftedTriDeg M q 0 l : ℝ) + 1) / 2 =
        ((LaurentZero.liftedTriDeg M q 0 l : ℝ) ^ 2 +
          (LaurentZero.liftedTriDeg M q 0 l : ℝ)) / 2 := fun l ↦ by ring
    simp_rw [hrew, ← Finset.sum_div]
    linarith
  rw [hfirst] at hsum_lb
  have hsym : ∑ l ∈ Finset.range (2 * M + 1), g (min l (2 * M - l)) =
      2 * ∑ m ∈ Finset.Icc 1 M, g m := by
    have hsplit : Finset.range (2 * M + 1) =
        insert 0 (insert (2 * M) (insert M
          (Finset.Icc 1 (M - 1) ∪ Finset.Icc (M + 1) (2 * M - 1)))) := by
      ext l
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
      omega
    have hg0 : g 0 = 0 := by simp [g]
    have hgM : g M = 0 := by
      simp only [g, Nat.ne_of_gt hM, ↓reduceIte,
        div_self (by exact_mod_cast (by omega : M ≠ 0) : (M : ℝ) ≠ 0), Real.log_one, mul_zero]
    rw [hsplit]
    rw [Finset.sum_insert (by simp only [mem_insert, mem_union, mem_Icc]; omega),
      Finset.sum_insert (by simp only [mem_insert, mem_union, mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_union, Finset.mem_Icc]; omega),
      Finset.sum_union (Finset.disjoint_left.mpr fun l h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega)]
    have hmin0 : min 0 (2 * M - 0) = 0 := by omega
    have hmin2M : min (2 * M) (2 * M - 2 * M) = 0 := by omega
    have hminM : min M (2 * M - M) = M := by omega
    rw [hmin0, hmin2M, hminM, hg0, hgM, zero_add, zero_add, zero_add]
    have hleft : ∑ l ∈ Finset.Icc 1 (M - 1), g (min l (2 * M - l)) =
        ∑ m ∈ Finset.Icc 1 (M - 1), g m :=
      Finset.sum_congr rfl fun l hl ↦ by
        rw [Finset.mem_Icc] at hl; congr 1; omega
    have hright : ∑ l ∈ Finset.Icc (M + 1) (2 * M - 1), g (min l (2 * M - l)) =
        ∑ m ∈ Finset.Icc 1 (M - 1), g m := by
      refine Finset.sum_nbij (fun l ↦ 2 * M - l) ?_ ?_ ?_ ?_
      · intro l hl; rw [Finset.mem_Icc] at hl ⊢; omega
      · intro l₁ hl₁ l₂ hl₂ h
        dsimp only at h
        simp only [Finset.mem_coe, Finset.mem_Icc] at hl₁ hl₂; omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm
        exact ⟨2 * M - m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
      · intro l hl; rw [Finset.mem_Icc] at hl; congr 1; omega
    have hIccM : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hleft, hright, hIccM, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hgM,
      zero_add]
    ring
  have hsecond : -((q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 9 + (q : ℝ) * (M : ℝ) ^ 2 / 4) ≤
      ∑ l ∈ Finset.range (2 * M + 1), g (min l (2 * M - l)) := by
    rw [hsym]
    have hexp : ∀ m ∈ Finset.Icc 1 M,
        g m = (q : ℝ) ^ 2 / 2 * ((m : ℝ) ^ 2 * Real.log ((m : ℝ) / (M : ℝ))) +
          (q : ℝ) / 2 * ((m : ℝ) * Real.log ((m : ℝ) / (M : ℝ))) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hm0 : m ≠ 0 := by omega
      simp only [g, hm0, ↓reduceIte]
      ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h2 := sum_sq_mul_log_div_ge M hM
    have h1 := sum_mul_log_div_ge M hM
    have hq2 : 0 ≤ (q : ℝ) ^ 2 := by positivity
    have hq1 : 0 ≤ (q : ℝ) := by positivity
    nlinarith
  linarith

/-! ### $L^{4/3}$ Bound on $\lvert l - M \rvert$ and Hölder Inequality -/

private theorem rpow_midpoint_le {p x : ℝ} (hp : 2 ≤ p) (hx : 1 / 2 ≤ x) :
    p * x ^ (p - 1) ≤ (x + 1 / 2) ^ p - (x - 1 / 2) ^ p := by
  let g : ℝ → ℝ := fun t ↦ (x + t) ^ p - (x - t) ^ p - 2 * p * t * x ^ (p - 1)
  have hg_deriv : ∀ t : ℝ, 0 < t → t < 1 / 2 →
      HasDerivAt g (p * (x + t) ^ (p - 1) + p * (x - t) ^ (p - 1) - 2 * p * x ^ (p - 1)) t := by
    intro t ht0 ht1
    have ha : HasDerivAt (fun y : ℝ ↦ x + y) 1 t := by
      simpa using (hasDerivAt_const t x).fun_add (hasDerivAt_id' t)
    have hb : HasDerivAt (fun y : ℝ ↦ x - y) (-1) t := by
      simpa using (hasDerivAt_const t x).fun_sub (hasDerivAt_id' t)
    have h1 : HasDerivAt (fun y : ℝ ↦ (x + y) ^ p) (p * (x + t) ^ (p - 1)) t := by
      simpa using ha.rpow_const (p := p) (Or.inl (by linarith))
    have h2 : HasDerivAt (fun y : ℝ ↦ (x - y) ^ p) (-(p * (x - t) ^ (p - 1))) t := by
      simpa [neg_mul] using hb.rpow_const (p := p) (Or.inl (by linarith))
    have h3 : HasDerivAt (fun y : ℝ ↦ 2 * p * y * x ^ (p - 1)) (2 * p * x ^ (p - 1)) t := by
      simpa using ((hasDerivAt_id' t).const_mul (2 * p)).mul_const (x ^ (p - 1))
    have h12 : HasDerivAt (fun y : ℝ ↦ (x + y) ^ p - (x - y) ^ p)
        (p * (x + t) ^ (p - 1) + p * (x - t) ^ (p - 1)) t := by
      simpa [sub_neg_eq_add] using h1.fun_sub h2
    exact h12.fun_sub h3
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
    · refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) (by fun_prop)
      · exact (ContinuousOn.rpow_const (by fun_prop) fun t _ ↦ Or.inr (by linarith))
      · exact (ContinuousOn.rpow_const (by fun_prop) fun t _ ↦ Or.inr (by linarith))
    · intro t ht
      rw [interior_Icc] at ht
      exact (hg_deriv t ht.1 ht.2).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hg_deriv t ht.1 ht.2).deriv]
      have hconv := convexOn_rpow (p := p - 1) (by linarith)
      have hmid := hconv.2 (show 0 ≤ x + t by linarith [ht.1])
        (show 0 ≤ x - t by linarith [ht.2]) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hmid
      have hmid_eq : 1 / 2 * (x + t) + 1 / 2 * (x - t) = x := by ring
      rw [hmid_eq] at hmid
      have h2le : 2 * x ^ (p - 1) ≤ (x + t) ^ (p - 1) + (x - t) ^ (p - 1) := by linarith
      nlinarith
  have hge := hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  simp only [g, add_zero, sub_zero, mul_zero, zero_mul, sub_self] at hge
  linarith

private theorem sum_rpow_four_thirds_Icc_le (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, (j : ℝ) ^ ((4 : ℝ) / 3) ≤
      3 / 7 * ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3) := by
  have hstep : ∀ j ∈ Finset.Icc 1 M,
      (j : ℝ) ^ ((4 : ℝ) / 3) ≤
        3 / 7 * (((j : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3) -
          (((j - 1 : ℕ) : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
    have hmid := rpow_midpoint_le (p := (7 : ℝ) / 3) (x := (j : ℝ)) (by norm_num) (by linarith)
    have hsub : ((j - 1 : ℕ) : ℝ) + 1 / 2 = (j : ℝ) - 1 / 2 := by
      rw [Nat.cast_sub hj.1, Nat.cast_one]; ring
    rw [hsub]
    have hexp : (7 : ℝ) / 3 - 1 = 4 / 3 := by norm_num
    rw [hexp] at hmid
    linarith
  calc ∑ j ∈ Finset.Icc 1 M, (j : ℝ) ^ ((4 : ℝ) / 3)
      ≤ ∑ j ∈ Finset.Icc 1 M,
          (3 / 7 * ((j : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3) -
            3 / 7 * (((j - 1 : ℕ) : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3)) :=
        Finset.sum_le_sum fun j hj ↦ by linarith [hstep j hj]
    _ = 3 / 7 * ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3) -
        3 / 7 * ((0 : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3) := by
        simpa using sum_Icc_telescope (fun k ↦ 3 / 7 * ((k : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3)) M
    _ ≤ 3 / 7 * ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3) := by
        have : 0 ≤ (3 : ℝ) / 7 * ((0 : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3) := by positivity
        linarith

private theorem sum_weighted_rpow_four_thirds_le (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, ((M - j : ℕ) : ℝ) * (j : ℝ) ^ ((4 : ℝ) / 3) ≤
      9 / 70 * (M : ℝ) ^ ((10 : ℝ) / 3) := by
  induction M with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add]
    have hsplit : ∀ j ∈ Finset.Icc 1 k,
        (((k + 1 - j : ℕ) : ℝ)) * (j : ℝ) ^ ((4 : ℝ) / 3) =
          ((k - j : ℕ) : ℝ) * (j : ℝ) ^ ((4 : ℝ) / 3) + (j : ℝ) ^ ((4 : ℝ) / 3) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have : k + 1 - j = (k - j) + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hmid := rpow_midpoint_le (p := (10 : ℝ) / 3) (x := (k : ℝ) + 1 / 2)
      (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hexp : (10 : ℝ) / 3 - 1 = 7 / 3 := by norm_num
    have hhi : (k : ℝ) + 1 / 2 + 1 / 2 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    have hlo : (k : ℝ) + 1 / 2 - 1 / 2 = (k : ℝ) := by ring
    rw [hexp, hhi, hlo] at hmid
    have hsum := sum_rpow_four_thirds_Icc_le k
    linarith

/-- $L^{4/3}$ bound on $\lvert l - M \rvert$ over the lifted triangle $\mathcal{I}(M, q, 0)$. -/
theorem sum_rpow_four_thirds_liftedTriSet_le {M q : ℕ} (hM : 1 ≤ M) :
    ∑ p ∈ LaurentZero.liftedTriSet M q 0,
        |((p.2 : ℤ) - (M : ℤ) : ℝ)| ^ ((4 : ℝ) / 3) ≤
      9 / 35 * (q : ℝ) * (M : ℝ) ^ ((10 : ℝ) / 3) +
        6 / 7 * ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3) := by
  have hbi : ∑ p ∈ LaurentZero.liftedTriSet M q 0,
        |((p.2 : ℤ) - (M : ℤ) : ℝ)| ^ ((4 : ℝ) / 3) =
      ∑ l ∈ Finset.range (2 * M + 1),
        ((q : ℝ) * ((min l (2 * M - l) : ℕ) : ℝ) + 1) *
          |((l : ℤ) - (M : ℤ) : ℝ)| ^ ((4 : ℝ) / 3) := by
    rw [liftedTriSet_eq_biUnion, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
      dsimp only
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [LaurentZero.liftedTriDeg_def, Nat.add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    · exact pairwiseDisjoint_image_pair_right _ _
  rw [hbi]
  have hsplit : Finset.range (2 * M + 1) =
      insert M (Finset.Icc 0 (M - 1) ∪ Finset.Icc (M + 1) (2 * M)) := by
    ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_union, Finset.mem_Icc]; omega),
    Finset.sum_union (Finset.disjoint_left.mpr fun l h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2; omega)]
  have hM0 : ((q : ℝ) * ((min M (2 * M - M) : ℕ) : ℝ) + 1) *
      |((M : ℤ) - (M : ℤ) : ℝ)| ^ ((4 : ℝ) / 3) = 0 := by
    simp [Real.zero_rpow (by norm_num : (4 : ℝ) / 3 ≠ 0)]
  rw [hM0, zero_add]
  have hleft : ∑ l ∈ Finset.Icc 0 (M - 1),
      ((q : ℝ) * ((min l (2 * M - l) : ℕ) : ℝ) + 1) *
        |((l : ℤ) - (M : ℤ) : ℝ)| ^ ((4 : ℝ) / 3) =
      ∑ j ∈ Finset.Icc 1 M,
        ((q : ℝ) * ((M - j : ℕ) : ℝ) + 1) * (j : ℝ) ^ ((4 : ℝ) / 3) := by
    refine Finset.sum_nbij (fun l ↦ M - l) ?_ ?_ ?_ ?_
    · intro l hl; rw [Finset.mem_Icc] at hl ⊢; omega
    · intro l₁ hl₁ l₂ hl₂ h
      dsimp only at h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hl₁ hl₂; omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      exact ⟨M - j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
    · intro l hl
      rw [Finset.mem_Icc] at hl
      have hmin : min l (2 * M - l) = M - (M - l) := by omega
      have habs : |((l : ℤ) - (M : ℤ) : ℝ)| = ((M - l : ℕ) : ℝ) := by
        rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_sub (by omega : l ≤ M),
          abs_of_nonpos (by linarith [Nat.cast_le (α := ℝ).mpr (by omega : l ≤ M)])]
        ring
      rw [hmin, habs]
  have hright : ∑ l ∈ Finset.Icc (M + 1) (2 * M),
      ((q : ℝ) * ((min l (2 * M - l) : ℕ) : ℝ) + 1) *
        |((l : ℤ) - (M : ℤ) : ℝ)| ^ ((4 : ℝ) / 3) =
      ∑ j ∈ Finset.Icc 1 M,
        ((q : ℝ) * ((M - j : ℕ) : ℝ) + 1) * (j : ℝ) ^ ((4 : ℝ) / 3) := by
    refine Finset.sum_nbij (fun l ↦ l - M) ?_ ?_ ?_ ?_
    · intro l hl; rw [Finset.mem_Icc] at hl ⊢; omega
    · intro l₁ hl₁ l₂ hl₂ h
      dsimp only at h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hl₁ hl₂; omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      exact ⟨M + j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
    · intro l hl
      rw [Finset.mem_Icc] at hl
      have hmin : min l (2 * M - l) = M - (l - M) := by omega
      have habs : |((l : ℤ) - (M : ℤ) : ℝ)| = ((l - M : ℕ) : ℝ) := by
        rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_sub (by omega : M ≤ l),
          abs_of_nonneg (by linarith [Nat.cast_le (α := ℝ).mpr (by omega : M ≤ l)])]
      rw [hmin, habs]
  rw [hleft, hright]
  have hexp : ∀ j : ℕ, ((q : ℝ) * ((M - j : ℕ) : ℝ) + 1) * (j : ℝ) ^ ((4 : ℝ) / 3) =
      (q : ℝ) * (((M - j : ℕ) : ℝ) * (j : ℝ) ^ ((4 : ℝ) / 3)) + (j : ℝ) ^ ((4 : ℝ) / 3) :=
    fun j ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := sum_weighted_rpow_four_thirds_le M
  have h2 := sum_rpow_four_thirds_Icc_le M
  have hq0 : 0 ≤ (q : ℝ) := by positivity
  nlinarith

/-- Hölder $(4/3, 4)$ inequality on permutations of `Fin N`. -/
theorem sum_abs_mul_le_holder_four_thirds {N : ℕ} (u v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    ∑ i : Fin N, |u i| * |v (σ i)| ≤
      (∑ i : Fin N, |u i| ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) *
        (∑ j : Fin N, |v j| ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
  have hpq : Real.HolderConjugate ((4 : ℝ) / 3) 4 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := fun i ↦ |u i|) (g := fun i ↦ |v (σ i)|) hpq
    (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)
  have hinv : (1 : ℝ) / ((4 : ℝ) / 3) = 3 / 4 := by norm_num
  have hperm : ∑ i : Fin N, |v (σ i)| ^ (4 : ℝ) = ∑ j : Fin N, |v j| ^ (4 : ℕ) := by
    have hnat : ∀ j : Fin N, |v j| ^ (4 : ℝ) = |v j| ^ (4 : ℕ) := fun j ↦ by
      exact_mod_cast Real.rpow_natCast |v j| 4
    rw [Equiv.sum_comp σ (fun j ↦ |v j| ^ (4 : ℝ))]
    exact Finset.sum_congr rfl fun j _ ↦ hnat j
  rwa [hinv, hperm] at h

end LaurentMoment
