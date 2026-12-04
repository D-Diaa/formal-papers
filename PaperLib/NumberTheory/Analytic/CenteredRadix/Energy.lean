/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Additive.Energy
public import PaperLib.NumberTheory.Analytic.CenteredRadix.Int

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.ZMod.Basic

/-!
# Digital Hamming-Ball Additive Quadruple and Additive Energy Bounds

This module proves (under standard Lean axioms) the weighted and unweighted digital Hamming-ball
additive quadruple bounds with carry $e$ (`|e| < b`) and deduces the digital Hamming-ball additive
energy estimate `E(A, A) ≤ (2b)^{4r} |A|^2` for finite subsets of $\mathbb{Z}$ whose elements have
centered base-$b$ digit weight at most $r$ ($b \ge 3$). In the $e = 0$ inductive step modulo $b$,
retaining the exact factors $(2b)^{-k}$ for $k \in \{2, 3, 4\}$ alongside the sharp $\frac{1}{4}$
linear term in
$\sqrt{\prod_{j=0}^{3} (1 - \varepsilon_j)} \le 1 - \frac{1}{4} \sum_{j=0}^{3} \varepsilon_j$
gives the combined error coefficient $(32b + 1) / (64 b^3) \le 1/4$ for all $b \ge 3$.

## Main results

- `PaperLib.Int.sum_sqrt_quadruple_le_of_centeredDigitWeight_le`: weighted digital Hamming-ball
  additive quadruple bound with carry $e$ (`|e| < b`).
- `PaperLib.Int.card_quadruples_le_of_centeredDigitWeight_le`: unweighted digital Hamming-ball
  additive quadruple bound with carry $e$ (`|e| < b`).
- `PaperLib.Int.addEnergy_le_of_centeredDigitWeight_le`: digital Hamming-ball additive energy
  bound `E(A, A) ≤ (2b)^{4r} |A|^2`.

## References

- Melvyn B. Nathanson, *Additive Number Theory*, Springer (1996),
  `doi:10.1007/978-1-4757-3845-2`.
- James Maynard, *Primes with restricted digits*, Inventiones Mathematicae 217 (2019), 127--218,
  `doi:10.1007/s00222-019-00865-6`.
-/

public section

namespace PaperLib.Int

/-! ### Elementary Cauchy--Schwarz and AM--GM inequalities -/

private theorem sqrt_mul_four_le {a₀ a₁ a₂ a₃ : ℝ}
    (ha₀ : 0 ≤ a₀) (hb₀ : a₀ ≤ 1) (ha₁ : 0 ≤ a₁) (hb₁ : a₁ ≤ 1)
    (ha₂ : 0 ≤ a₂) (hb₂ : a₂ ≤ 1) (ha₃ : 0 ≤ a₃) (hb₃ : a₃ ≤ 1) :
    Real.sqrt (a₀ * a₁ * a₂ * a₃) ≤ (a₀ + a₁ + a₂ + a₃) / 4 := by
  refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
  set s := (a₀ + a₁ + a₂ + a₃) / 4
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by simp only [s]; linarith
  have h01 : a₀ * a₁ ≤ ((a₀ + a₁) / 2) ^ 2 := by nlinarith [sq_nonneg (a₀ - a₁)]
  have h23 : a₂ * a₃ ≤ ((a₂ + a₃) / 2) ^ 2 := by nlinarith [sq_nonneg (a₂ - a₃)]
  have h12 : ((a₀ + a₁) / 2) * ((a₂ + a₃) / 2) ≤ s ^ 2 := by
    simp only [s]
    nlinarith [sq_nonneg (a₀ + a₁ - (a₂ + a₃))]
  calc a₀ * a₁ * a₂ * a₃ = (a₀ * a₁) * (a₂ * a₃) := by ring
    _ ≤ (((a₀ + a₁) / 2) * ((a₂ + a₃) / 2)) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul h01 h23 (by positivity) (by positivity)
    _ ≤ (s ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h12 2
    _ ≤ s ^ 2 := by
        nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr (by nlinarith : s ^ 2 ≤ 1))]

private theorem sum_sqrt_mul_sum_sqrt_le {ι : Type*} (S : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ S, 0 ≤ f i) (hg : ∀ i ∈ S, 0 ≤ g i) :
    (∑ i ∈ S, Real.sqrt (f i)) * (∑ i ∈ S, Real.sqrt (g i)) ≤
      (S.card : ℝ) / 2 * (∑ i ∈ S, f i + ∑ i ∈ S, g i) := by
  have hsq : ∀ h : ι → ℝ, (∀ i ∈ S, 0 ≤ h i) →
      (∑ i ∈ S, Real.sqrt (h i)) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, h i := fun h hh ↦
    sq_sum_le_card_mul_sum_sq.trans_eq
      (congr_arg _ (Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hh i hi)))
  refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0)
    (mul_nonneg (by positivity) (add_nonneg (Finset.sum_nonneg hf) (Finset.sum_nonneg hg))) ?_
  rw [mul_pow]
  calc (∑ i ∈ S, Real.sqrt (f i)) ^ 2 * (∑ i ∈ S, Real.sqrt (g i)) ^ 2
      ≤ ((S.card : ℝ) * ∑ i ∈ S, f i) * ((S.card : ℝ) * ∑ i ∈ S, g i) :=
          mul_le_mul (hsq f hf) (hsq g hg) (sq_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg hf))
    _ ≤ (S.card : ℝ) ^ 2 * (((∑ i ∈ S, f i + ∑ i ∈ S, g i) / 2) ^ 2) := by
          rw [show ((S.card : ℝ) * ∑ i ∈ S, f i) * ((S.card : ℝ) * ∑ i ∈ S, g i) =
            (S.card : ℝ) ^ 2 * ((∑ i ∈ S, f i) * (∑ i ∈ S, g i)) by ring]
          exact mul_le_mul_of_nonneg_left
            (by nlinarith [sq_nonneg (∑ i ∈ S, f i - ∑ i ∈ S, g i)]) (sq_nonneg _)
    _ = ((S.card : ℝ) / 2 * (∑ i ∈ S, f i + ∑ i ∈ S, g i)) ^ 2 := by ring

private theorem sum_sqrt_2_le {b : ℕ} (T : Finset (ZMod b)) {f g : ZMod b → ℝ}
    (hf : ∀ z ∈ T, 0 ≤ f z) (hg : ∀ z ∈ T, 0 ≤ g z) :
    ∑ z₂ ∈ T, ∑ z₃ ∈ T, Real.sqrt (f z₂ * g z₃) ≤
      (T.card : ℝ) / 2 * (∑ z ∈ T, f z + ∑ z ∈ T, g z) := by
  rw [show (∑ z₂ ∈ T, ∑ z₃ ∈ T, Real.sqrt (f z₂ * g z₃)) =
      (∑ z₂ ∈ T, Real.sqrt (f z₂)) * (∑ z₃ ∈ T, Real.sqrt (g z₃)) by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun z₂ hz₂ ↦
      Finset.sum_congr rfl fun z₃ _ ↦ Real.sqrt_mul (hf z₂ hz₂) _]
  exact sum_sqrt_mul_sum_sqrt_le T hf hg

private theorem sum_sqrt_pair_le {b : ℕ} [NeZero b] (T : Finset (ZMod b))
    {f g : ZMod b → ℝ} (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z) (φ : ZMod b ≃ ZMod b) :
    ∑ z ∈ T, (if φ z ∈ T then Real.sqrt (f z * g (φ z)) else 0) ≤
      (∑ z ∈ T, f z + ∑ z ∈ T, g z) / 2 := by
  have h1 : ∑ z ∈ T, (if φ z ∈ T then Real.sqrt (f z * g (φ z)) else 0) ≤
      ∑ z ∈ T, (f z / 2 + (if φ z ∈ T then g (φ z) else 0) / 2) := by
    refine Finset.sum_le_sum fun z _ ↦ ?_
    split_ifs with hmem
    · rw [Real.sqrt_mul (hf z)]
      nlinarith [sq_nonneg (Real.sqrt (f z) - Real.sqrt (g (φ z))),
        Real.sq_sqrt (hf z), Real.sq_sqrt (hg (φ z)), hf z]
    · linarith [hf z]
  have h2 : ∑ z ∈ T, (if φ z ∈ T then g (φ z) else 0) ≤ ∑ z ∈ T, g z :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ by split_ifs <;> [exact hg _; exact le_rfl]).trans_eq
      ((Equiv.sum_comp φ (fun y ↦ if y ∈ T then g y else 0)).trans (by simp [Finset.sum_ite_mem]))
  have h1' : ∑ z ∈ T, (if φ z ∈ T then Real.sqrt (f z * g (φ z)) else 0) ≤
      (∑ z ∈ T, f z) / 2 + (∑ z ∈ T, (if φ z ∈ T then g (φ z) else 0)) / 2 := by
    simpa [Finset.sum_add_distrib, Finset.sum_div] using h1
  linarith

private theorem sum_sqrt_quad_comm {b : ℕ} (T : Finset (ZMod b)) (a : Fin 4 → ZMod b → ℝ)
    (ha0 : ∀ j z, 0 ≤ a j z) (c : ZMod b) :
    ∑ z₀ ∈ T, ∑ z₁ ∈ T, ∑ z₂ ∈ T, ∑ z₃ ∈ T,
        (if z₀ + z₁ = z₂ + z₃ + c then Real.sqrt (a 0 z₀ * a 1 z₁ * a 2 z₂ * a 3 z₃) else 0) =
      ∑ z₂ ∈ T, ∑ z₃ ∈ T, (∑ z₀ ∈ T, ∑ z₁ ∈ T,
        (if z₀ + z₁ = z₂ + z₃ + c then Real.sqrt (a 0 z₀ * a 1 z₁) else 0)) *
        Real.sqrt (a 2 z₂ * a 3 z₃) := by
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z₃ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z₀ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
  rw [mul_assoc (a 0 z₀ * a 1 z₁), Real.sqrt_mul (mul_nonneg (ha0 0 z₀) (ha0 1 z₁))]
  split_ifs <;> ring

private theorem sum_sqrt_add_eq_le {b : ℕ} [NeZero b] (T : Finset (ZMod b))
    {f g : ZMod b → ℝ} (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z) (c : ZMod b) :
    ∑ x ∈ T, ∑ y ∈ T, (if x + y = c then Real.sqrt (f x * g y) else 0) ≤
      (∑ x ∈ T, f x + ∑ x ∈ T, g x) / 2 := by
  rw [show (∑ x ∈ T, ∑ y ∈ T, if x + y = c then Real.sqrt (f x * g y) else 0) =
      ∑ x ∈ T, if c - x ∈ T then Real.sqrt (f x * g (c - x)) else 0 by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [show ∀ y, (x + y = c ↔ y = c - x) from fun y ↦
      ⟨fun h ↦ eq_sub_of_add_eq' h, fun h ↦ by rw [h]; ring⟩]
    by_cases hm : c - x ∈ T <;> simp [hm]]
  exact sum_sqrt_pair_le T hf hg (Equiv.subLeft c)

/-! ### Discrete `ZMod b` quadruple inequality -/

private theorem zmod_quad_sum_split {b : ℕ} [NeZero b]
    (f : ZMod b → ZMod b → ZMod b → ZMod b → ℝ) :
    let S : Finset (ZMod b) := Finset.univ.erase 0
    ∑ z₀ : ZMod b, ∑ z₁ : ZMod b, ∑ z₂ : ZMod b, ∑ z₃ : ZMod b, f z₀ z₁ z₂ z₃ =
      f 0 0 0 0 +
      (∑ z₃ ∈ S, f 0 0 0 z₃ + ∑ z₂ ∈ S, f 0 0 z₂ 0 +
        ∑ z₁ ∈ S, f 0 z₁ 0 0 + ∑ z₀ ∈ S, f z₀ 0 0 0) +
      (∑ z₀ ∈ S, ∑ z₁ ∈ S, f z₀ z₁ 0 0 + ∑ z₂ ∈ S, ∑ z₃ ∈ S, f 0 0 z₂ z₃ +
        ∑ z₀ ∈ S, ∑ z₂ ∈ S, f z₀ 0 z₂ 0 + ∑ z₀ ∈ S, ∑ z₃ ∈ S, f z₀ 0 0 z₃ +
        ∑ z₁ ∈ S, ∑ z₂ ∈ S, f 0 z₁ z₂ 0 + ∑ z₁ ∈ S, ∑ z₃ ∈ S, f 0 z₁ 0 z₃) +
      (∑ z₁ ∈ S, ∑ z₂ ∈ S, ∑ z₃ ∈ S, f 0 z₁ z₂ z₃ +
        ∑ z₀ ∈ S, ∑ z₂ ∈ S, ∑ z₃ ∈ S, f z₀ 0 z₂ z₃ +
        ∑ z₀ ∈ S, ∑ z₁ ∈ S, ∑ z₃ ∈ S, f z₀ z₁ 0 z₃ +
        ∑ z₀ ∈ S, ∑ z₁ ∈ S, ∑ z₂ ∈ S, f z₀ z₁ z₂ 0) +
      ∑ z₀ ∈ S, ∑ z₁ ∈ S, ∑ z₂ ∈ S, ∑ z₃ ∈ S, f z₀ z₁ z₂ z₃ := by
  dsimp only
  simp_rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod b)),
    Finset.sum_add_distrib]
  ring

private noncomputable def zmodQuadTerm {b : ℕ} (a : Fin 4 → ZMod b → ℝ) (e : ZMod b)
    (z₀ z₁ z₂ z₃ : ZMod b) : ℝ :=
  if z₀ + z₁ = z₂ + z₃ + e then
    ((2 * (b : ℝ))⁻¹ ^ ((if z₀ = 0 then 0 else 1) + (if z₁ = 0 then 0 else 1) +
      (if z₂ = 0 then 0 else 1) + (if z₃ = 0 then 0 else 1))) *
      Real.sqrt (a 0 z₀ * a 1 z₁ * a 2 z₂ * a 3 z₃)
  else 0

private theorem zmod_quad_k2_le {b : ℕ} [NeZero b] (a : Fin 4 → ZMod b → ℝ)
    (ha0 : ∀ j z, 0 ≤ a j z) (ha1 : ∀ j z, a j z ≤ 1) :
    let S : Finset (ZMod b) := Finset.univ.erase 0
    let eps : Fin 4 → ℝ := fun j ↦ ∑ z ∈ S, a j z
    (∑ z₀ ∈ S, ∑ z₁ ∈ S, zmodQuadTerm a 0 z₀ z₁ 0 0) +
      (∑ z₂ ∈ S, ∑ z₃ ∈ S, zmodQuadTerm a 0 0 0 z₂ z₃) +
      (∑ z₀ ∈ S, ∑ z₂ ∈ S, zmodQuadTerm a 0 z₀ 0 z₂ 0) +
      (∑ z₀ ∈ S, ∑ z₃ ∈ S, zmodQuadTerm a 0 z₀ 0 0 z₃) +
      (∑ z₁ ∈ S, ∑ z₂ ∈ S, zmodQuadTerm a 0 0 z₁ z₂ 0) +
      (∑ z₁ ∈ S, ∑ z₃ ∈ S, zmodQuadTerm a 0 0 z₁ 0 z₃) ≤
      (2 * (b : ℝ))⁻¹ ^ 2 * ((3 / 2 : ℝ) * (eps 0 + eps 1 + eps 2 + eps 3)) := by
  dsimp only
  set S : Finset (ZMod b) := Finset.univ.erase 0
  set eps : Fin 4 → ℝ := fun j ↦ ∑ z ∈ S, a j z
  set inv2b : ℝ := (2 * (b : ℝ))⁻¹
  have hne_simp : ∀ z ∈ S, (if z = (0 : ZMod b) then (0 : ℕ) else 1) = 1 :=
    fun z hz ↦ by simp [Finset.ne_of_mem_erase hz]
  have h2_bound : ∀ (j₁ j₂ : Fin 4) (φ : ZMod b ≃ ZMod b),
      ∑ z₁ ∈ S, ∑ z₂ ∈ S, (if z₁ = φ z₂ then Real.sqrt (a j₁ z₁ * a j₂ z₂) else 0) ≤
        (eps j₁ + eps j₂) / 2 := fun j₁ j₂ φ ↦ by
    rw [show (∑ z₁ ∈ S, ∑ z₂ ∈ S, if z₁ = φ z₂ then Real.sqrt (a j₁ z₁ * a j₂ z₂) else 0) =
        ∑ z₂ ∈ S, if φ z₂ ∈ S then Real.sqrt (a j₂ z₂ * a j₁ (φ z₂)) else 0 by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z₂ _ ↦ by
        by_cases hm : φ z₂ ∈ S <;> simp [hm, mul_comm]]
    exact (sum_sqrt_pair_le S (ha0 j₂) (ha0 j₁) φ).trans_eq (by ring)
  have hk2_pair : ∀ (j₁ j₂ j₃ j₄ : Fin 4) (φ : ZMod b ≃ ZMod b),
      ∑ x ∈ S, ∑ y ∈ S, (if x = φ y then
        inv2b ^ 2 * Real.sqrt (a j₁ x * a j₂ y * (a j₃ 0 * a j₄ 0)) else 0) ≤
        inv2b ^ 2 * ((eps j₁ + eps j₂) / 2) := fun j₁ j₂ j₃ j₄ φ ↦ by
    rw [show (∑ x ∈ S, ∑ y ∈ S, if x = φ y then
        inv2b ^ 2 * Real.sqrt (a j₁ x * a j₂ y * (a j₃ 0 * a j₄ 0)) else 0) =
        inv2b ^ 2 * ∑ x ∈ S, ∑ y ∈ S, (if x = φ y then
          Real.sqrt (a j₁ x * a j₂ y * (a j₃ 0 * a j₄ 0)) else 0) by
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
      by split_ifs
         · exact Real.sqrt_le_sqrt (mul_le_of_le_one_right (mul_nonneg (ha0 j₁ x) (ha0 j₂ y))
             ((mul_le_of_le_one_left (ha0 j₄ 0) (ha1 j₃ 0)).trans (ha1 j₄ 0)))
         · exact le_rfl).trans (h2_bound j₁ j₂ φ)) (by positivity)
  have p01 := (Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ by
    simp [zmodQuadTerm, inv2b, hne_simp x hx, hne_simp y hy, add_eq_zero_iff_eq_neg]; ring_nf :
    ∑ z₀ ∈ S, ∑ z₁ ∈ S, zmodQuadTerm a 0 z₀ z₁ 0 0 = _).trans_le (hk2_pair 0 1 2 3 (Equiv.neg _))
  have p23 := (Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ by
    simp [zmodQuadTerm, inv2b, hne_simp x hx, hne_simp y hy, eq_comm, add_eq_zero_iff_eq_neg]
    ring_nf :
    ∑ z₂ ∈ S, ∑ z₃ ∈ S, zmodQuadTerm a 0 0 0 z₂ z₃ = _).trans_le (hk2_pair 2 3 0 1 (Equiv.neg _))
  have p02 := (Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ by
    simp [zmodQuadTerm, inv2b, hne_simp x hx, hne_simp y hy]; ring_nf :
    ∑ z₀ ∈ S, ∑ z₂ ∈ S, zmodQuadTerm a 0 z₀ 0 z₂ 0 = _).trans_le (hk2_pair 0 2 1 3 (Equiv.refl _))
  have p03 := (Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ by
    simp [zmodQuadTerm, inv2b, hne_simp x hx, hne_simp y hy]; ring_nf :
    ∑ z₀ ∈ S, ∑ z₃ ∈ S, zmodQuadTerm a 0 z₀ 0 0 z₃ = _).trans_le (hk2_pair 0 3 1 2 (Equiv.refl _))
  have p12 := (Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ by
    simp [zmodQuadTerm, inv2b, hne_simp x hx, hne_simp y hy]; ring_nf :
    ∑ z₁ ∈ S, ∑ z₂ ∈ S, zmodQuadTerm a 0 0 z₁ z₂ 0 = _).trans_le (hk2_pair 1 2 0 3 (Equiv.refl _))
  have p13 := (Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ by
    simp [zmodQuadTerm, inv2b, hne_simp x hx, hne_simp y hy]; ring_nf :
    ∑ z₁ ∈ S, ∑ z₃ ∈ S, zmodQuadTerm a 0 0 z₁ 0 z₃ = _).trans_le (hk2_pair 1 3 0 2 (Equiv.refl _))
  linarith only [p01, p23, p02, p03, p12, p13]

private theorem zmod_quad_k3_le {b : ℕ} [NeZero b] (a : Fin 4 → ZMod b → ℝ)
    (ha0 : ∀ j z, 0 ≤ a j z) (ha1 : ∀ j z, a j z ≤ 1) :
    let S : Finset (ZMod b) := Finset.univ.erase 0
    let eps : Fin 4 → ℝ := fun j ↦ ∑ z ∈ S, a j z
    (∑ z₁ ∈ S, ∑ z₂ ∈ S, ∑ z₃ ∈ S, zmodQuadTerm a 0 0 z₁ z₂ z₃) +
      (∑ z₀ ∈ S, ∑ z₂ ∈ S, ∑ z₃ ∈ S, zmodQuadTerm a 0 z₀ 0 z₂ z₃) +
      (∑ z₀ ∈ S, ∑ z₁ ∈ S, ∑ z₃ ∈ S, zmodQuadTerm a 0 z₀ z₁ 0 z₃) +
      (∑ z₀ ∈ S, ∑ z₁ ∈ S, ∑ z₂ ∈ S, zmodQuadTerm a 0 z₀ z₁ z₂ 0) ≤
      (2 * (b : ℝ))⁻¹ ^ 3 * ((b : ℝ) * (eps 0 + eps 1 + eps 2 + eps 3)) := by
  dsimp only
  set S : Finset (ZMod b) := Finset.univ.erase 0
  set eps : Fin 4 → ℝ := fun j ↦ ∑ z ∈ S, a j z
  set inv2b : ℝ := (2 * (b : ℝ))⁻¹
  have heps0 : ∀ j, 0 ≤ eps j := fun j ↦ Finset.sum_nonneg fun z _ ↦ ha0 j z
  have hScard : (S.card : ℝ) ≤ b := by
    exact_mod_cast (Finset.card_erase_le.trans (by simp [ZMod.card]))
  have hne_simp : ∀ z ∈ S, (if z = (0 : ZMod b) then (0 : ℕ) else 1) = 1 :=
    fun z hz ↦ by simp [Finset.ne_of_mem_erase hz]
  have h3_bound : ∀ (j₁ j₂ j₃ : Fin 4),
      ∑ z₁ ∈ S, ∑ z₂ ∈ S, ∑ z₃ ∈ S,
        (if z₁ = z₂ + z₃ then Real.sqrt (a j₁ z₁ * a j₂ z₂ * a j₃ z₃) else 0) ≤
        (b : ℝ) / 2 * (eps j₂ + eps j₃) := fun j₁ j₂ j₃ ↦ by
    calc _ = ∑ z₂ ∈ S, ∑ z₃ ∈ S, ∑ z₁ ∈ S,
            (if z₁ = z₂ + z₃ then Real.sqrt (a j₁ z₁ * a j₂ z₂ * a j₃ z₃) else 0) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ ≤ ∑ z₂ ∈ S, ∑ z₃ ∈ S, Real.sqrt (a j₂ z₂ * a j₃ z₃) :=
            Finset.sum_le_sum fun z₂ _ ↦ Finset.sum_le_sum fun z₃ _ ↦ by
              have hle1 : ∀ z₁, Real.sqrt (a j₁ z₁ * a j₂ z₂ * a j₃ z₃) ≤
                  Real.sqrt (a j₂ z₂ * a j₃ z₃) := fun z₁ ↦ Real.sqrt_le_sqrt (by
                rw [mul_assoc]
                exact mul_le_of_le_one_left
                  (mul_nonneg (ha0 j₂ z₂) (ha0 j₃ z₃)) (ha1 j₁ z₁))
              refine (Finset.sum_le_sum fun z₁ _ ↦
                show (if z₁ = z₂ + z₃ then Real.sqrt (a j₁ z₁ * a j₂ z₂ * a j₃ z₃) else 0) ≤
                  (if z₁ = z₂ + z₃ then Real.sqrt (a j₂ z₂ * a j₃ z₃) else 0) from
                  by split_ifs <;> [exact hle1 z₁; exact le_rfl]).trans ?_
              rw [Finset.sum_ite_eq']
              split_ifs <;> [exact le_rfl; exact Real.sqrt_nonneg _]
      _ ≤ (S.card : ℝ) / 2 * (eps j₂ + eps j₃) :=
            sum_sqrt_2_le S (fun z _ ↦ ha0 j₂ z) (fun z _ ↦ ha0 j₃ z)
      _ ≤ (b : ℝ) / 2 * (eps j₂ + eps j₃) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hScard (by norm_num))
              (add_nonneg (heps0 j₂) (heps0 j₃))
  have hk3_triple : ∀ (j₁ j₂ j₃ j₀ : Fin 4),
      ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, (if x = y + z then
        inv2b ^ 3 * Real.sqrt (a j₁ x * a j₂ y * a j₃ z * a j₀ 0) else 0) ≤
        inv2b ^ 3 * ((b : ℝ) / 2 * (eps j₂ + eps j₃)) := fun j₁ j₂ j₃ j₀ ↦ by
    rw [show (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, if x = y + z then
        inv2b ^ 3 * Real.sqrt (a j₁ x * a j₂ y * a j₃ z * a j₀ 0) else 0) =
        inv2b ^ 3 * ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, (if x = y + z then
          Real.sqrt (a j₁ x * a j₂ y * a j₃ z * a j₀ 0) else 0) by
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
      Finset.sum_le_sum fun z _ ↦ by
        split_ifs
        · exact Real.sqrt_le_sqrt (mul_le_of_le_one_right
            (mul_nonneg (mul_nonneg (ha0 _ _) (ha0 _ _)) (ha0 _ _)) (ha1 j₀ 0))
        · exact le_rfl).trans (h3_bound j₁ j₂ j₃)) (by positivity)
  have hswap3 : ∀ f : ZMod b → ZMod b → ZMod b → ℝ,
      ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, f x y z = ∑ z ∈ S, ∑ x ∈ S, ∑ y ∈ S, f x y z := fun f ↦ by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  have q0 := (Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦
    Finset.sum_congr rfl fun z hz ↦ by
      simp [zmodQuadTerm, inv2b, hne_simp x hx, hne_simp y hy, hne_simp z hz]; ring_nf :
    ∑ z₁ ∈ S, ∑ z₂ ∈ S, ∑ z₃ ∈ S, zmodQuadTerm a 0 0 z₁ z₂ z₃ = _).trans_le
      (hk3_triple 1 2 3 0)
  have q1 := (Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦
    Finset.sum_congr rfl fun z hz ↦ by
      simp [zmodQuadTerm, inv2b, hne_simp x hx, hne_simp y hy, hne_simp z hz]; ring_nf :
    ∑ z₀ ∈ S, ∑ z₂ ∈ S, ∑ z₃ ∈ S, zmodQuadTerm a 0 z₀ 0 z₂ z₃ = _).trans_le
      (hk3_triple 0 2 3 1)
  have q2 : ∑ z₀ ∈ S, ∑ z₁ ∈ S, ∑ z₃ ∈ S, zmodQuadTerm a 0 z₀ z₁ 0 z₃ ≤
      inv2b ^ 3 * ((b : ℝ) / 2 * (eps 0 + eps 1)) := by
    rw [hswap3]
    exact (Finset.sum_congr rfl fun z hz ↦ Finset.sum_congr rfl fun x hx ↦
      Finset.sum_congr rfl fun y hy ↦ by
        simp [zmodQuadTerm, inv2b, hne_simp x hx, hne_simp y hy, hne_simp z hz, eq_comm]
        ring_nf :
      ∑ z ∈ S, ∑ x ∈ S, ∑ y ∈ S, zmodQuadTerm a 0 x y 0 z = _).trans_le (hk3_triple 3 0 1 2)
  have q3 : ∑ z₀ ∈ S, ∑ z₁ ∈ S, ∑ z₂ ∈ S, zmodQuadTerm a 0 z₀ z₁ z₂ 0 ≤
      inv2b ^ 3 * ((b : ℝ) / 2 * (eps 0 + eps 1)) := by
    rw [hswap3]
    exact (Finset.sum_congr rfl fun z hz ↦ Finset.sum_congr rfl fun x hx ↦
      Finset.sum_congr rfl fun y hy ↦ by
        simp [zmodQuadTerm, inv2b, hne_simp x hx, hne_simp y hy, hne_simp z hz, eq_comm]
        ring_nf :
      ∑ z ∈ S, ∑ x ∈ S, ∑ y ∈ S, zmodQuadTerm a 0 x y z 0 = _).trans_le (hk3_triple 2 0 1 3)
  linarith only [q0, q1, q2, q3]

private theorem zmod_quad_k4_le {b : ℕ} [NeZero b] (a : Fin 4 → ZMod b → ℝ)
    (ha0 : ∀ j z, 0 ≤ a j z) (hasum : ∀ j, ∑ z : ZMod b, a j z = 1) :
    let S : Finset (ZMod b) := Finset.univ.erase 0
    let eps : Fin 4 → ℝ := fun j ↦ ∑ z ∈ S, a j z
    ∑ z₀ ∈ S, ∑ z₁ ∈ S, ∑ z₂ ∈ S, ∑ z₃ ∈ S, zmodQuadTerm a 0 z₀ z₁ z₂ z₃ ≤
      (2 * (b : ℝ))⁻¹ ^ 4 * ((b : ℝ) / 4 * (eps 0 + eps 1 + eps 2 + eps 3)) := by
  dsimp only
  set S : Finset (ZMod b) := Finset.univ.erase 0
  set eps : Fin 4 → ℝ := fun j ↦ ∑ z ∈ S, a j z
  have heps_eq : ∀ j, a j 0 + eps j = 1 := fun j ↦ by
    rw [← (Finset.add_sum_erase Finset.univ (a j) (Finset.mem_univ 0)).symm, hasum j]
  have heps0 : ∀ j, 0 ≤ eps j := fun j ↦ Finset.sum_nonneg fun z _ ↦ ha0 j z
  have heps1 : ∀ j, eps j ≤ 1 := fun j ↦ by linarith [ha0 j 0, heps_eq j]
  have hScard : (S.card : ℝ) ≤ b := by
    exact_mod_cast (Finset.card_erase_le.trans (by simp [ZMod.card]))
  have hne_simp : ∀ z ∈ S, (if z = (0 : ZMod b) then (0 : ℕ) else 1) = 1 :=
    fun z hz ↦ by simp [Finset.ne_of_mem_erase hz]
  have hk4 : ∑ z₀ ∈ S, ∑ z₁ ∈ S, ∑ z₂ ∈ S, ∑ z₃ ∈ S, (if z₀ + z₁ = z₂ + z₃ then
      Real.sqrt (a 0 z₀ * a 1 z₁ * a 2 z₂ * a 3 z₃) else 0) ≤
      (b : ℝ) / 4 * (eps 0 + eps 1 + eps 2 + eps 3) := by
    have h23 : ∑ z₂ ∈ S, ∑ z₃ ∈ S, Real.sqrt (a 2 z₂ * a 3 z₃) ≤
        (b : ℝ) / 2 * (eps 2 + eps 3) :=
      (sum_sqrt_2_le S (fun z _ ↦ ha0 2 z) (fun z _ ↦ ha0 3 z)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hScard (by norm_num))
          (add_nonneg (heps0 2) (heps0 3)))
    have hp : (eps 0 + eps 1) / 2 * ((eps 2 + eps 3) / 2) ≤
        ((eps 0 + eps 1) / 2 + (eps 2 + eps 3) / 2) / 2 := by
      have hp0 : 0 ≤ (eps 0 + eps 1) / 2 := by linarith [heps0 0, heps0 1]
      have hp1 : (eps 0 + eps 1) / 2 ≤ 1 := by linarith [heps1 0, heps1 1]
      have hq0 : 0 ≤ (eps 2 + eps 3) / 2 := by linarith [heps0 2, heps0 3]
      have hq1 : (eps 2 + eps 3) / 2 ≤ 1 := by linarith [heps1 2, heps1 3]
      nlinarith [mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hq1), mul_nonneg hp0 hq0]
    calc _ = ∑ z₂ ∈ S, ∑ z₃ ∈ S, (∑ z₀ ∈ S, ∑ z₁ ∈ S,
            (if z₀ + z₁ = z₂ + z₃ then Real.sqrt (a 0 z₀ * a 1 z₁) else 0)) *
            Real.sqrt (a 2 z₂ * a 3 z₃) := by simpa using sum_sqrt_quad_comm S a ha0 0
      _ ≤ ∑ z₂ ∈ S, ∑ z₃ ∈ S, ((eps 0 + eps 1) / 2) * Real.sqrt (a 2 z₂ * a 3 z₃) :=
            Finset.sum_le_sum fun z₂ _ ↦ Finset.sum_le_sum fun z₃ _ ↦
              mul_le_mul_of_nonneg_right (sum_sqrt_add_eq_le S (ha0 0) (ha0 1) _)
                (Real.sqrt_nonneg _)
      _ = ((eps 0 + eps 1) / 2) * ∑ z₂ ∈ S, ∑ z₃ ∈ S, Real.sqrt (a 2 z₂ * a 3 z₃) := by
            simp_rw [← Finset.mul_sum]
      _ ≤ ((eps 0 + eps 1) / 2) * ((b : ℝ) / 2 * (eps 2 + eps 3)) :=
            mul_le_mul_of_nonneg_left h23 (by linarith [heps0 0, heps0 1])
      _ ≤ (b : ℝ) / 4 * (eps 0 + eps 1 + eps 2 + eps 3) := by
            have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
            nlinarith only [hp, hb0]
  rw [show (∑ z₀ ∈ S, ∑ z₁ ∈ S, ∑ z₂ ∈ S, ∑ z₃ ∈ S, zmodQuadTerm a 0 z₀ z₁ z₂ z₃) =
      (2 * (b : ℝ))⁻¹ ^ 4 * ∑ z₀ ∈ S, ∑ z₁ ∈ S, ∑ z₂ ∈ S, ∑ z₃ ∈ S,
        if z₀ + z₁ = z₂ + z₃ then Real.sqrt (a 0 z₀ * a 1 z₁ * a 2 z₂ * a 3 z₃) else 0 by
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    exact Finset.sum_congr rfl fun z₀ hz₀ ↦ Finset.sum_congr rfl fun z₁ hz₁ ↦
      Finset.sum_congr rfl fun z₂ hz₂ ↦ Finset.sum_congr rfl fun z₃ hz₃ ↦ by
        simp [zmodQuadTerm, hne_simp z₀ hz₀, hne_simp z₁ hz₁, hne_simp z₂ hz₂, hne_simp z₃ hz₃]]
  exact mul_le_mul_of_nonneg_left hk4 (by positivity)

private theorem zmod_quad_ineq_zero {b : ℕ} [NeZero b] (hb : 3 ≤ b)
    (a : Fin 4 → ZMod b → ℝ) (ha0 : ∀ j z, 0 ≤ a j z) (hasum : ∀ j, ∑ z : ZMod b, a j z = 1) :
    ∑ z₀ : ZMod b, ∑ z₁ : ZMod b, ∑ z₂ : ZMod b, ∑ z₃ : ZMod b,
      zmodQuadTerm a 0 z₀ z₁ z₂ z₃ ≤ 1 := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have ha1 : ∀ j z, a j z ≤ 1 := fun j z ↦
    (Finset.single_le_sum (fun y _ ↦ ha0 j y) (Finset.mem_univ z)).trans_eq (hasum j)
  set S : Finset (ZMod b) := Finset.univ.erase 0
  set eps : Fin 4 → ℝ := fun j ↦ ∑ z ∈ S, a j z
  have heps_eq : ∀ j, a j 0 + eps j = 1 := fun j ↦ by
    rw [← (Finset.add_sum_erase Finset.univ (a j) (Finset.mem_univ 0)).symm, hasum j]
  have heps0 : ∀ j, 0 ≤ eps j := fun j ↦ Finset.sum_nonneg fun z _ ↦ ha0 j z
  set inv2b : ℝ := (2 * (b : ℝ))⁻¹
  set E : ℝ := eps 0 + eps 1 + eps 2 + eps 3
  rw [zmod_quad_sum_split (zmodQuadTerm a 0)]
  -- Step 1: Bound the `k = 0, 1, 2, 3, 4` strata in terms of `E`.
  have h0000 : zmodQuadTerm a 0 0 0 0 0 ≤ 1 - E / 4 := by
    have hk0 : Real.sqrt (a 0 0 * a 1 0 * a 2 0 * a 3 0) ≤ 1 - E / 4 := by
      have hsq := sqrt_mul_four_le (ha0 0 0) (ha1 0 0) (ha0 1 0) (ha1 1 0)
        (ha0 2 0) (ha1 2 0) (ha0 3 0) (ha1 3 0)
      linarith only [hsq, heps_eq 0, heps_eq 1, heps_eq 2, heps_eq 3]
    simpa [zmodQuadTerm] using hk0
  have hz : ∀ g : ZMod b → ℝ, ∑ z ∈ S, (if z = 0 then g z else 0) = 0 :=
    fun g ↦ Finset.sum_eq_zero fun z hz ↦ by simp [Finset.ne_of_mem_erase hz]
  have hz' : ∀ g : ZMod b → ℝ, ∑ z ∈ S, (if (0 : ZMod b) = z then g z else 0) = 0 :=
    fun g ↦ Finset.sum_eq_zero fun z hz ↦ by simp [(Finset.ne_of_mem_erase hz).symm]
  have hk1_z : (∑ z₃ ∈ S, zmodQuadTerm a 0 0 0 0 z₃) + (∑ z₂ ∈ S, zmodQuadTerm a 0 0 0 z₂ 0) +
      (∑ z₁ ∈ S, zmodQuadTerm a 0 0 z₁ 0 0) + (∑ z₀ ∈ S, zmodQuadTerm a 0 z₀ 0 0 0) = 0 := by
    simp only [zmodQuadTerm, zero_add, add_zero, hz, hz']
  have hk2 : _ ≤ inv2b ^ 2 * ((3 / 2 : ℝ) * E) := zmod_quad_k2_le a ha0 ha1
  have hk3 : _ ≤ inv2b ^ 3 * ((b : ℝ) * E) := zmod_quad_k3_le a ha0 ha1
  have hk4 : _ ≤ inv2b ^ 4 * ((b : ℝ) / 4 * E) := zmod_quad_k4_le a ha0 hasum
  -- Step 2: Combine strata using `(32b + 1) / (64 b^3) ≤ 1/4` for `b ≥ 3`.
  have hE0 : 0 ≤ E := by linarith only [heps0 0, heps0 1, heps0 2, heps0 3]
  have hcoeff : inv2b ^ 2 * (3 / 2 : ℝ) + inv2b ^ 3 * (b : ℝ) + inv2b ^ 4 * ((b : ℝ) / 4) ≤
      1 / 4 := by
    have hb0 : (b : ℝ) ≠ 0 := by linarith only [hb3]
    rw [show inv2b ^ 2 * (3 / 2 : ℝ) + inv2b ^ 3 * (b : ℝ) + inv2b ^ 4 * ((b : ℝ) / 4) =
        (32 * (b : ℝ) + 1) / (64 * (b : ℝ) ^ 3) by simp only [inv2b]; field_simp; ring,
      div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((b : ℝ) - 3)]
  calc _ ≤ 1 - E / 4 + (inv2b ^ 2 * ((3 / 2 : ℝ) * E) + inv2b ^ 3 * ((b : ℝ) * E) +
          inv2b ^ 4 * ((b : ℝ) / 4 * E)) := by linarith only [h0000, hk1_z, hk2, hk3, hk4]
    _ = 1 + (inv2b ^ 2 * (3 / 2 : ℝ) + inv2b ^ 3 * (b : ℝ) +
          inv2b ^ 4 * ((b : ℝ) / 4) - 1 / 4) * E := by ring
    _ ≤ 1 + 0 * E := by nlinarith only [hcoeff, hE0]
    _ = 1 := by ring

private theorem zmod_quad_ineq_ne_zero {b : ℕ} [NeZero b] (hb : 3 ≤ b) {e : ZMod b} (he : e ≠ 0)
    (a : Fin 4 → ZMod b → ℝ) (ha0 : ∀ j z, 0 ≤ a j z) (hasum : ∀ j, ∑ z : ZMod b, a j z = 1) :
    ∑ z₀ : ZMod b, ∑ z₁ : ZMod b, ∑ z₂ : ZMod b, ∑ z₃ : ZMod b,
      zmodQuadTerm a e z₀ z₁ z₂ z₃ ≤ 1 := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hpos : ∀ z₀ z₁ z₂ z₃ : ZMod b, z₀ + z₁ = z₂ + z₃ + e →
      1 ≤ (if z₀ = 0 then 0 else 1) + (if z₁ = 0 then 0 else 1) +
        (if z₂ = 0 then 0 else 1) + (if z₃ = 0 then 0 else 1) := fun z₀ z₁ z₂ z₃ h ↦ by
    by_contra hlt
    have hz0 : z₀ = 0 := by by_contra hz; simp [hz] at hlt
    have hz1 : z₁ = 0 := by by_contra hz; simp [hz] at hlt
    have hz2 : z₂ = 0 := by by_contra hz; simp [hz] at hlt
    have hz3 : z₃ = 0 := by by_contra hz; simp [hz] at hlt
    rw [hz0, hz1, hz2, hz3] at h
    simp at h
    exact he h.symm
  have hinv_le : ∀ z₀ z₁ z₂ z₃ : ZMod b, z₀ + z₁ = z₂ + z₃ + e →
      ((2 * (b : ℝ))⁻¹ ^ ((if z₀ = 0 then 0 else 1) + (if z₁ = 0 then 0 else 1) +
        (if z₂ = 0 then 0 else 1) + (if z₃ = 0 then 0 else 1))) ≤ (2 * (b : ℝ))⁻¹ :=
    fun z₀ z₁ z₂ z₃ h ↦ (pow_le_pow_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ (by linarith)) (hpos z₀ z₁ z₂ z₃ h)).trans_eq (pow_one _)
  have h01 : ∀ z₂ z₃ : ZMod b, ∑ z₀ : ZMod b, ∑ z₁ : ZMod b,
      (if z₀ + z₁ = z₂ + z₃ + e then Real.sqrt (a 0 z₀ * a 1 z₁) else 0) ≤ 1 := fun z₂ z₃ ↦ by
    simpa [hasum 0, hasum 1] using
      sum_sqrt_add_eq_le Finset.univ (ha0 0) (ha0 1) (z₂ + z₃ + e)
  have h23 : ∑ z₂ : ZMod b, ∑ z₃ : ZMod b, Real.sqrt (a 2 z₂ * a 3 z₃) ≤ (b : ℝ) :=
    (sum_sqrt_2_le Finset.univ (fun z _ ↦ ha0 2 z) (fun z _ ↦ ha0 3 z)).trans_eq
      (by simp [hasum 2, hasum 3, ZMod.card]; ring)
  calc _ ≤ (2 * (b : ℝ))⁻¹ * ∑ z₀ : ZMod b, ∑ z₁ : ZMod b, ∑ z₂ : ZMod b, ∑ z₃ : ZMod b,
          (if z₀ + z₁ = z₂ + z₃ + e then
            Real.sqrt (a 0 z₀ * a 1 z₁ * a 2 z₂ * a 3 z₃) else 0) := by
          simp_rw [Finset.mul_sum, mul_ite, mul_zero]
          refine Finset.sum_le_sum fun z₀ _ ↦ Finset.sum_le_sum fun z₁ _ ↦
            Finset.sum_le_sum fun z₂ _ ↦ Finset.sum_le_sum fun z₃ _ ↦ ?_
          by_cases h : z₀ + z₁ = z₂ + z₃ + e
          · simp only [zmodQuadTerm, h, ↓reduceIte]
            exact mul_le_mul_of_nonneg_right (hinv_le z₀ z₁ z₂ z₃ h) (Real.sqrt_nonneg _)
          · simp only [zmodQuadTerm, h, ↓reduceIte, le_rfl]
    _ = (2 * (b : ℝ))⁻¹ * ∑ z₂ : ZMod b, ∑ z₃ : ZMod b, (∑ z₀ : ZMod b, ∑ z₁ : ZMod b,
          (if z₀ + z₁ = z₂ + z₃ + e then Real.sqrt (a 0 z₀ * a 1 z₁) else 0)) *
          Real.sqrt (a 2 z₂ * a 3 z₃) := by rw [sum_sqrt_quad_comm Finset.univ a ha0 e]
    _ ≤ (2 * (b : ℝ))⁻¹ * ∑ z₂ : ZMod b, ∑ z₃ : ZMod b, 1 * Real.sqrt (a 2 z₂ * a 3 z₃) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z₂ _ ↦ Finset.sum_le_sum fun z₃ _ ↦
            mul_le_mul_of_nonneg_right (h01 z₂ z₃) (Real.sqrt_nonneg _)) (by positivity)
    _ ≤ (2 * (b : ℝ))⁻¹ * (b : ℝ) := by
          simp only [one_mul]
          exact mul_le_mul_of_nonneg_left h23 (by positivity)
    _ ≤ 1 := by rw [show (2 * (b : ℝ))⁻¹ * (b : ℝ) = 1 / 2 by field_simp]; norm_num

private theorem zmod_quad_ineq {b : ℕ} [NeZero b] (hb : 3 ≤ b) (e : ZMod b)
    (a : Fin 4 → ZMod b → ℝ) (ha0 : ∀ j z, 0 ≤ a j z) (hasum : ∀ j, ∑ z : ZMod b, a j z = 1) :
    ∑ z₀ : ZMod b, ∑ z₁ : ZMod b, ∑ z₂ : ZMod b, ∑ z₃ : ZMod b,
      zmodQuadTerm a e z₀ z₁ z₂ z₃ ≤ 1 := by
  by_cases he : e = 0
  · subst he
    exact zmod_quad_ineq_zero hb a ha0 hasum
  · exact zmod_quad_ineq_ne_zero hb he a ha0 hasum

/-! ### Fiber decomposition and induction-step helpers -/

private def quadMeasure (A : Fin 4 → Finset ℤ) : ℕ :=
  (∑ j : Fin 4, (A j).card) + ∑ j : Fin 4, ∑ a ∈ A j, a.natAbs

private theorem sum_quad_zmod_fiber {b : ℕ} [NeZero b] (A : Fin 4 → Finset ℤ)
    (f : ℤ → ℤ → ℤ → ℤ → ℝ) :
    ∑ a₀ ∈ A 0, ∑ a₁ ∈ A 1, ∑ a₂ ∈ A 2, ∑ a₃ ∈ A 3, f a₀ a₁ a₂ a₃ =
      ∑ z₀ : ZMod b, ∑ z₁ : ZMod b, ∑ z₂ : ZMod b, ∑ z₃ : ZMod b,
        ∑ a₀ ∈ (A 0).filter (fun a : ℤ ↦ (a : ZMod b) = z₀),
        ∑ a₁ ∈ (A 1).filter (fun a : ℤ ↦ (a : ZMod b) = z₁),
        ∑ a₂ ∈ (A 2).filter (fun a : ℤ ↦ (a : ZMod b) = z₂),
        ∑ a₃ ∈ (A 3).filter (fun a : ℤ ↦ (a : ZMod b) = z₃), f a₀ a₁ a₂ a₃ := by
  have hfib : ∀ (s : Finset ℤ) (g : ℤ → ℝ),
      ∑ a ∈ s, g a = ∑ z : ZMod b, ∑ a ∈ s.filter (fun a : ℤ ↦ (a : ZMod b) = z), g a :=
    fun s g ↦ (Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun a : ℤ ↦ (a : ZMod b)) (fun _ _ ↦ Finset.mem_univ _) g).symm
  rw [hfib (A 0)]
  refine Finset.sum_congr rfl fun z₀ _ ↦ ?_
  simp_rw [hfib (A 1) _]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
  have h23 : ∀ a₀ a₁, ∑ a₂ ∈ A 2, ∑ a₃ ∈ A 3, f a₀ a₁ a₂ a₃ =
      ∑ z₂ : ZMod b, ∑ z₃ : ZMod b,
        ∑ a₂ ∈ (A 2).filter (fun a : ℤ ↦ (a : ZMod b) = z₂),
        ∑ a₃ ∈ (A 3).filter (fun a : ℤ ↦ (a : ZMod b) = z₃), f a₀ a₁ a₂ a₃ := fun a₀ a₁ ↦ by
    rw [hfib (A 2)]
    refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
    simp_rw [hfib (A 3) _]
    rw [Finset.sum_comm]
  simp_rw [h23]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]

private theorem sum_sqrt_quadruple_eq_zero_of_sum_eq_zero (A : Fin 4 → Finset ℤ)
    (w : Fin 4 → ℤ → ℝ) (hw : ∀ j a, 0 ≤ w j a) (e : ℤ)
    {j₀ : Fin 4} (hj₀ : ∑ a ∈ A j₀, w j₀ a = 0) :
    ∑ a₀ ∈ A 0, ∑ a₁ ∈ A 1, ∑ a₂ ∈ A 2, ∑ a₃ ∈ A 3,
      (if a₀ + a₁ = a₂ + a₃ + e then
        Real.sqrt (w 0 a₀ * w 1 a₁ * w 2 a₂ * w 3 a₃) else 0) = 0 := by
  have hw0 : ∀ a ∈ A j₀, w j₀ a = 0 :=
    fun a ha ↦ (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hw j₀ a).mp hj₀ a ha
  have hj : j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 ∨ j₀ = 3 := by fin_cases j₀ <;> simp
  rcases hj with rfl | rfl | rfl | rfl
  · exact Finset.sum_eq_zero fun a₀ ha₀ ↦ by simp [hw0 a₀ ha₀]
  · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun a₁ ha₁ ↦ by simp [hw0 a₁ ha₁]
  · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun a₂ ha₂ ↦ by simp [hw0 a₂ ha₂]
  · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun a₃ ha₃ ↦ by simp [hw0 a₃ ha₃]

private theorem sum_sqrt_quadruple_eq_zero_of_dvd_of_ne_zero {b : ℕ} (A : Fin 4 → Finset ℤ)
    (w : Fin 4 → ℤ → ℝ) {e : ℤ} (he : |e| < (b : ℤ)) (he0 : e ≠ 0)
    (hdiv : ∀ j, ∀ a ∈ A j, (b : ℤ) ∣ a) :
    ∑ a₀ ∈ A 0, ∑ a₁ ∈ A 1, ∑ a₂ ∈ A 2, ∑ a₃ ∈ A 3,
      (if a₀ + a₁ = a₂ + a₃ + e then
        Real.sqrt (w 0 a₀ * w 1 a₁ * w 2 a₂ * w 3 a₃) else 0) = 0 :=
  Finset.sum_eq_zero fun a₀ ha₀ ↦ Finset.sum_eq_zero fun a₁ ha₁ ↦
    Finset.sum_eq_zero fun a₂ ha₂ ↦ Finset.sum_eq_zero fun a₃ ha₃ ↦ by
      split_ifs with heq
      · exfalso
        have hdvd : (b : ℤ) ∣ e := by
          rw [show e = a₀ + a₁ - a₂ - a₃ by omega]
          exact dvd_sub (dvd_sub (dvd_add (hdiv 0 a₀ ha₀) (hdiv 1 a₁ ha₁))
            (hdiv 2 a₂ ha₂)) (hdiv 3 a₃ ha₃)
        have hdvd_abs : (b : ℤ) ∣ |e| := by
          rcases abs_choice e with h | h <;> rw [h]
          · exact hdvd
          · exact dvd_neg.mpr hdvd
        have := abs_lt.mp he
        have hle := Int.le_of_dvd (abs_pos.mpr he0) hdvd_abs
        omega
      · rfl

private theorem abs_carry_lt_of_centeredMod_le {b : ℕ} (hb : 3 ≤ b)
    {d : Fin 4 → ℤ} (hd : ∀ j, |d j| ≤ (b : ℤ) / 2) {e : ℤ} (he : |e| < (b : ℤ))
    (hdvd : (b : ℤ) ∣ -(d 0 + d 1 - d 2 - d 3 - e)) :
    |-(d 0 + d 1 - d 2 - d 3 - e) / (b : ℤ)| < (b : ℤ) := by
  have he'_mul : (b : ℤ) * (-(d 0 + d 1 - d 2 - d 3 - e) / (b : ℤ)) =
      -(d 0 + d 1 - d 2 - d 3 - e) := Int.mul_ediv_cancel' hdvd
  have h1 : |-(d 0 + d 1 - d 2 - d 3 - e)| ≤ |d 0| + |d 1| + |d 2| + |d 3| + |e| := by
    rw [abs_neg]
    have := abs_sub (d 0 + d 1 - d 2 - d 3) e
    have := abs_sub (d 0 + d 1 - d 2) (d 3)
    have := abs_sub (d 0 + d 1) (d 2)
    have := abs_add_le (d 0) (d 1)
    omega
  have hle : |d 0| + |d 1| + |d 2| + |d 3| + |e| ≤ 4 * ((b : ℤ) / 2) + (b : ℤ) - 1 := by
    have h0 := hd 0
    have h2 := hd 1
    have h3 := hd 2
    have h4 := hd 3
    omega
  have hsum_abs : |-(d 0 + d 1 - d 2 - d 3 - e)| < (b : ℤ) * (b : ℤ) := by
    nlinarith [show 2 * ((b : ℤ) / 2) ≤ b by omega]
  rw [← he'_mul, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ b)] at hsum_abs
  nlinarith

private theorem natAbs_centeredDiv_le {b : ℕ} (hb : 3 ≤ b) (a : ℤ) :
    (Int.centeredDiv b a).natAbs ≤ a.natAbs := by
  rcases eq_or_ne a 0 with rfl | hne
  · simp
  · exact (Int.natAbs_centeredDiv_lt hb hne).le

private theorem sum_sqrt_quadruple_fiber_bound {b : ℕ} [NeZero b] (hb : 3 ≤ b)
    (r : Fin 4 → ℕ) (A : Fin 4 → Finset ℤ)
    (hA : ∀ j, ∀ a ∈ A j, Int.centeredDigitWeight b a ≤ r j)
    (w : Fin 4 → ℤ → ℝ) (hw : ∀ j a, 0 ≤ w j a) (e : ℤ) (he : |e| < (b : ℤ))
    {j_nd : Fin 4} {a_nd : ℤ} (ha_nd : a_nd ∈ A j_nd) (ha_nd_dvd : ¬ (b : ℤ) ∣ a_nd)
    (ih : ∀ (r' : Fin 4 → ℕ) (B : Fin 4 → Finset ℤ), quadMeasure B < quadMeasure A →
      (∀ j, ∀ x ∈ B j, Int.centeredDigitWeight b x ≤ r' j) →
      ∀ (w' : Fin 4 → ℤ → ℝ), (∀ j x, 0 ≤ w' j x) → ∀ (e' : ℤ), |e'| < (b : ℤ) →
      ∑ x₀ ∈ B 0, ∑ x₁ ∈ B 1, ∑ x₂ ∈ B 2, ∑ x₃ ∈ B 3,
        (if x₀ + x₁ = x₂ + x₃ + e' then
          Real.sqrt (w' 0 x₀ * w' 1 x₁ * w' 2 x₂ * w' 3 x₃) else 0) ≤
        ((2 * (b : ℝ)) ^ (r' 0 + r' 1 + r' 2 + r' 3)) * Real.sqrt ((∑ x ∈ B 0, w' 0 x) *
          (∑ x ∈ B 1, w' 1 x) * (∑ x ∈ B 2, w' 2 x) * (∑ x ∈ B 3, w' 3 x)))
    (z₀ z₁ z₂ z₃ : ZMod b) :
    let F : Fin 4 → ZMod b → Finset ℤ := fun j z ↦ (A j).filter fun a ↦ (a : ZMod b) = z
    let Wz : Fin 4 → ZMod b → ℝ := fun j z ↦ ∑ a ∈ F j z, w j a
    ∑ a₀ ∈ F 0 z₀, ∑ a₁ ∈ F 1 z₁, ∑ a₂ ∈ F 2 z₂, ∑ a₃ ∈ F 3 z₃,
      (if a₀ + a₁ = a₂ + a₃ + e then
        Real.sqrt (w 0 a₀ * w 1 a₁ * w 2 a₂ * w 3 a₃) else 0) ≤
    if z₀ + z₁ = z₂ + z₃ + (e : ZMod b) then
      ((2 * (b : ℝ)) ^ (r 0 + r 1 + r 2 + r 3)) *
        ((2 * (b : ℝ))⁻¹ ^ ((if z₀ = 0 then 0 else 1) + (if z₁ = 0 then 0 else 1) +
          (if z₂ = 0 then 0 else 1) + (if z₃ = 0 then 0 else 1))) *
          Real.sqrt (Wz 0 z₀ * Wz 1 z₁ * Wz 2 z₂ * Wz 3 z₃) else 0 := by
  dsimp only
  let F : Fin 4 → ZMod b → Finset ℤ := fun j z ↦ (A j).filter fun a ↦ (a : ZMod b) = z
  let Wz : Fin 4 → ZMod b → ℝ := fun j z ↦ ∑ a ∈ F j z, w j a
  have hcm_eq : ∀ {j z a}, a ∈ F j z → Int.centeredMod b a = Int.centeredMod b (z.val : ℤ) :=
    fun ha ↦ Int.centeredMod_eq_of_modeq (((ZMod.intCast_eq_intCast_iff _ _ _).mp
      (by simpa using (Finset.mem_filter.mp ha).2)).trans (Int.centeredMod_mod b _).symm)
      (Int.two_mul_centeredMod_gt_neg (by omega) _) (Int.two_mul_centeredMod_le (by omega) _)
  have hdecomp : ∀ {j z a}, a ∈ F j z →
      Int.centeredMod b (z.val : ℤ) + (b : ℤ) * Int.centeredDiv b a = a := fun ha ↦ by
    rw [← hcm_eq ha]
    exact Int.centeredMod_add_mul_centeredDiv b _
  have hinj_F : ∀ j z, Set.InjOn (Int.centeredDiv b) ↑(F j z) := fun j z a₁ ha₁ a₂ ha₂ h ↦ by
    rw [← hdecomp ha₁, ← hdecomp ha₂, h]
  by_cases hzeq : z₀ + z₁ = z₂ + z₃ + (e : ZMod b)
  · simp only [hzeq, ↓reduceIte]
    by_cases hne : (F 0 z₀).Nonempty ∧ (F 1 z₁).Nonempty ∧
        (F 2 z₂).Nonempty ∧ (F 3 z₃).Nonempty
    · rcases hne with ⟨hne₀, hne₁, hne₂, hne₃⟩
      let z : Fin 4 → ZMod b := ![z₀, z₁, z₂, z₃]
      have hFne : ∀ j, (F j (z j)).Nonempty := fun j ↦ by fin_cases j <;> assumption
      let d : Fin 4 → ℤ := fun j ↦ Int.centeredMod b ((z j).val : ℤ)
      let B : Fin 4 → Finset ℤ := fun j ↦ (F j (z j)).image (Int.centeredDiv b)
      let w' : Fin 4 → ℤ → ℝ := fun j x ↦ w j (d j + (b : ℤ) * x)
      let r' : Fin 4 → ℕ := fun j ↦ if z j = 0 then r j else r j - 1
      have hcm_zero : ∀ j, ∀ a ∈ F j (z j), (Int.centeredMod b a = 0 ↔ z j = 0) :=
        fun j a ha ↦ by
          rw [Int.centeredMod_eq_zero_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
            (Finset.mem_filter.mp ha).2]
      have hr_ge : ∀ j, z j ≠ 0 → 1 ≤ r j := fun j hzj ↦ by
        obtain ⟨a, ha⟩ := hFne j
        have hwt := hA j a (Finset.mem_filter.mp ha).1
        rw [Int.centeredDigitWeight_eq_add_centeredDiv hb a] at hwt
        simp only [mt (hcm_zero j a ha).mp hzj, ↓reduceIte] at hwt
        omega
      have hr' : ∀ j, ∀ x ∈ B j, Int.centeredDigitWeight b x ≤ r' j := fun j x hx ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        have hwt := hA j a (Finset.mem_filter.mp ha).1
        rw [Int.centeredDigitWeight_eq_add_centeredDiv hb a] at hwt
        dsimp only [r']
        split_ifs with hzj
        · simp only [(hcm_zero j a ha).mpr hzj, ↓reduceIte, zero_add] at hwt
          exact hwt
        · simp only [mt (hcm_zero j a ha).mp hzj, ↓reduceIte] at hwt
          omega
      have hd_mod : ∀ j, (d j : ZMod b) = z j := fun j ↦ by
        obtain ⟨a, ha⟩ := hFne j
        dsimp only [d]
        rw [← hcm_eq ha, ← (Finset.mem_filter.mp ha).2, ZMod.intCast_eq_intCast_iff]
        exact Int.centeredMod_mod b a
      have hdvd_diff : (b : ℤ) ∣ -(d 0 + d 1 - d 2 - d 3 - e) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hd_mod 0, hd_mod 1, hd_mod 2, hd_mod 3,
          show (z 0 : ZMod b) = z₀ from rfl, show (z 1 : ZMod b) = z₁ from rfl,
          show (z 2 : ZMod b) = z₂ from rfl, show (z 3 : ZMod b) = z₃ from rfl, hzeq]
        ring
      let e' : ℤ := -(d 0 + d 1 - d 2 - d 3 - e) / (b : ℤ)
      have he'_mul : (b : ℤ) * e' = -(d 0 + d 1 - d 2 - d 3 - e) :=
        Int.mul_ediv_cancel' hdvd_diff
      have hda : ∀ j, |d j| ≤ (b : ℤ) / 2 := fun j ↦ Int.abs_centeredMod_le (by omega) _
      have he' : |e'| < (b : ℤ) := abs_carry_lt_of_centeredMod_le hb hda he hdvd_diff
      have hcard_le : ∀ j, (B j).card ≤ (A j).card := fun j ↦
        Finset.card_image_le.trans (Finset.card_filter_le _ _)
      have hnat_le : ∀ j, ∑ x ∈ B j, x.natAbs ≤ ∑ a ∈ A j, a.natAbs := fun j ↦ by
        rw [Finset.sum_image (fun a₁ ha₁ a₂ ha₂ h ↦ hinj_F j (z j) ha₁ ha₂ h)]
        exact (Finset.sum_le_sum fun a _ ↦ natAbs_centeredDiv_le hb a).trans
          (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      have hmeas_lt : quadMeasure B < quadMeasure A := by
        by_cases hmem : a_nd ∈ F j_nd (z j_nd)
        · have hnat_lt : ∑ x ∈ B j_nd, x.natAbs < ∑ a ∈ A j_nd, a.natAbs := by
            rw [Finset.sum_image (fun a₁ ha₁ a₂ ha₂ h ↦ hinj_F j_nd (z j_nd) ha₁ ha₂ h)]
            exact (Finset.sum_lt_sum (fun a _ ↦ natAbs_centeredDiv_le hb a) ⟨a_nd, hmem,
              Int.natAbs_centeredDiv_lt hb (fun h0 ↦ ha_nd_dvd (h0 ▸ dvd_zero _))⟩).trans_le
              (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
          have hc := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hcard_le j
          have hn := Finset.sum_lt_sum (fun j _ ↦ hnat_le j)
            ⟨j_nd, Finset.mem_univ _, hnat_lt⟩
          dsimp only [quadMeasure]
          omega
        · have hcard_lt : (B j_nd).card < (A j_nd).card :=
            Finset.card_image_le.trans_lt (Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
                fun heq ↦ hmem (heq ▸ ha_nd)⟩))
          have hc := Finset.sum_lt_sum (fun j _ ↦ hcard_le j)
            ⟨j_nd, Finset.mem_univ _, hcard_lt⟩
          have hn := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hnat_le j
          dsimp only [quadMeasure]
          omega
      have hW'_eq : ∀ j, ∑ x ∈ B j, w' j x = Wz j (z j) := fun j ↦ by
        rw [Finset.sum_image (fun a₁ ha₁ a₂ ha₂ h ↦ hinj_F j (z j) ha₁ ha₂ h)]
        exact Finset.sum_congr rfl fun a ha ↦ by simp only [w', d, hdecomp ha]
      have hlhs_eq : (∑ a₀ ∈ F 0 z₀, ∑ a₁ ∈ F 1 z₁, ∑ a₂ ∈ F 2 z₂, ∑ a₃ ∈ F 3 z₃,
          if a₀ + a₁ = a₂ + a₃ + e then
            Real.sqrt (w 0 a₀ * w 1 a₁ * w 2 a₂ * w 3 a₃) else 0) =
          ∑ x₀ ∈ B 0, ∑ x₁ ∈ B 1, ∑ x₂ ∈ B 2, ∑ x₃ ∈ B 3,
            if x₀ + x₁ = x₂ + x₃ + e' then
              Real.sqrt (w' 0 x₀ * w' 1 x₁ * w' 2 x₂ * w' 3 x₃) else 0 := by
        change (∑ a₀ ∈ F 0 (z 0), ∑ a₁ ∈ F 1 (z 1),
          ∑ a₂ ∈ F 2 (z 2), ∑ a₃ ∈ F 3 (z 3), if a₀ + a₁ = a₂ + a₃ + e then
            Real.sqrt (w 0 a₀ * w 1 a₁ * w 2 a₂ * w 3 a₃) else 0) = _
        dsimp only [B]
        simp_rw [Finset.sum_image (fun _ ha₁ _ ha₂ h ↦ hinj_F _ _ ha₁ ha₂ h)]
        refine Finset.sum_congr rfl fun a₀ ha₀ ↦ Finset.sum_congr rfl fun a₁ ha₁ ↦
          Finset.sum_congr rfl fun a₂ ha₂ ↦ Finset.sum_congr rfl fun a₃ ha₃ ↦ ?_
        have h0 : d 0 + (b : ℤ) * Int.centeredDiv b a₀ = a₀ := hdecomp ha₀
        have h1 : d 1 + (b : ℤ) * Int.centeredDiv b a₁ = a₁ := hdecomp ha₁
        have h2 : d 2 + (b : ℤ) * Int.centeredDiv b a₂ = a₂ := hdecomp ha₂
        have h3 : d 3 + (b : ℤ) * Int.centeredDiv b a₃ = a₃ := hdecomp ha₃
        have hb0 : (b : ℤ) ≠ 0 := by omega
        have heq : (a₀ + a₁ = a₂ + a₃ + e ↔
            Int.centeredDiv b a₀ + Int.centeredDiv b a₁ =
              Int.centeredDiv b a₂ + Int.centeredDiv b a₃ + e') :=
          ⟨fun h ↦ Int.eq_of_mul_eq_mul_left hb0
            (by rw [mul_add, mul_add, he'_mul]; linarith),
           fun h ↦ by
            have := congr_arg ((b : ℤ) * ·) h
            rw [mul_add, mul_add, he'_mul] at this
            linarith⟩
        simp only [heq, w', h0, h1, h2, h3]
      have hIH := ih r' B hmeas_lt hr' w' (fun j x ↦ hw j _) e' he'
      rw [← hlhs_eq, hW'_eq 0, hW'_eq 1, hW'_eq 2, hW'_eq 3] at hIH
      have hpow : (2 * (b : ℝ)) ^ (r' 0 + r' 1 + r' 2 + r' 3) =
          (2 * (b : ℝ)) ^ (r 0 + r 1 + r 2 + r 3) *
            ((2 * (b : ℝ))⁻¹ ^ ((if z₀ = 0 then 0 else 1) + (if z₁ = 0 then 0 else 1) +
              (if z₂ = 0 then 0 else 1) + (if z₃ = 0 then 0 else 1))) := by
        have hrj : ∀ j, r j = r' j + (if z j = 0 then 0 else 1) := fun j ↦ by
          dsimp only [r']
          split_ifs with hzj
          · omega
          · have := hr_ge j hzj; omega
        have hsum_r : r 0 + r 1 + r 2 + r 3 = (r' 0 + r' 1 + r' 2 + r' 3) +
            ((if z₀ = 0 then 0 else 1) + (if z₁ = 0 then 0 else 1) +
              (if z₂ = 0 then 0 else 1) + (if z₃ = 0 then 0 else 1)) := by
          have h0 := hrj 0
          have h1 := hrj 1
          have h2 := hrj 2
          have h3 := hrj 3
          change r 0 = r' 0 + if z₀ = 0 then 0 else 1 at h0
          change r 1 = r' 1 + if z₁ = 0 then 0 else 1 at h1
          change r 2 = r' 2 + if z₂ = 0 then 0 else 1 at h2
          change r 3 = r' 3 + if z₃ = 0 then 0 else 1 at h3
          omega
        conv_rhs => rw [hsum_r, pow_add, inv_pow, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _
            (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega)))),
          mul_one]
      simpa only [show z 0 = z₀ from rfl, show z 1 = z₁ from rfl,
        show z 2 = z₂ from rfl, show z 3 = z₃ from rfl, hpow] using hIH
    · have hlhs0 : ∑ a₀ ∈ F 0 z₀, ∑ a₁ ∈ F 1 z₁, ∑ a₂ ∈ F 2 z₂, ∑ a₃ ∈ F 3 z₃,
          (if a₀ + a₁ = a₂ + a₃ + e then
            Real.sqrt (w 0 a₀ * w 1 a₁ * w 2 a₂ * w 3 a₃) else 0) = 0 := by
        by_cases h0 : (F 0 z₀).Nonempty
        · by_cases h1 : (F 1 z₁).Nonempty
          · by_cases h2 : (F 2 z₂).Nonempty
            · simp [Finset.not_nonempty_iff_eq_empty.mp fun h3 ↦ hne ⟨h0, h1, h2, h3⟩]
            · simp [Finset.not_nonempty_iff_eq_empty.mp h2]
          · simp [Finset.not_nonempty_iff_eq_empty.mp h1]
        · simp [Finset.not_nonempty_iff_eq_empty.mp h0]
      rw [hlhs0]
      positivity
  · simp only [hzeq, ↓reduceIte]
    exact (Finset.sum_eq_zero fun a₀ ha₀ ↦ Finset.sum_eq_zero fun a₁ ha₁ ↦
      Finset.sum_eq_zero fun a₂ ha₂ ↦ Finset.sum_eq_zero fun a₃ ha₃ ↦ by
        by_cases haeq : a₀ + a₁ = a₂ + a₃ + e
        · exfalso
          apply hzeq
          have := congr_arg (fun t : ℤ ↦ (t : ZMod b)) haeq
          push_cast at this
          rwa [(Finset.mem_filter.mp ha₀).2, (Finset.mem_filter.mp ha₁).2,
            (Finset.mem_filter.mp ha₂).2, (Finset.mem_filter.mp ha₃).2] at this
        · simp [haeq]).le

/-! ### Digital Hamming-ball additive quadruple and energy bounds -/

/-- Weighted digital Hamming-ball additive quadruple bound with carry `e` (`|e| < b`) for
nonnegative weights `w` on four subsets of bounded centered base-`b` digit weight. -/
theorem sum_sqrt_quadruple_le_of_centeredDigitWeight_le {b : ℕ} (hb : 3 ≤ b)
    (r : Fin 4 → ℕ) (A : Fin 4 → Finset ℤ)
    (hA : ∀ j, ∀ a ∈ A j, Int.centeredDigitWeight b a ≤ r j)
    (w : Fin 4 → ℤ → ℝ) (hw : ∀ j a, 0 ≤ w j a) (e : ℤ) (he : |e| < (b : ℤ)) :
    ∑ a₀ ∈ A 0, ∑ a₁ ∈ A 1, ∑ a₂ ∈ A 2, ∑ a₃ ∈ A 3,
      (if a₀ + a₁ = a₂ + a₃ + e then Real.sqrt (w 0 a₀ * w 1 a₁ * w 2 a₂ * w 3 a₃) else 0) ≤
      ((2 * (b : ℝ)) ^ (r 0 + r 1 + r 2 + r 3)) * Real.sqrt ((∑ a ∈ A 0, w 0 a) *
        (∑ a ∈ A 1, w 1 a) * (∑ a ∈ A 2, w 2 a) * (∑ a ∈ A 3, w 3 a)) := by
  have : NeZero b := ⟨by omega⟩
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  suffices h : ∀ M : ℕ, ∀ (r : Fin 4 → ℕ) (A : Fin 4 → Finset ℤ),
      quadMeasure A ≤ M → (∀ j, ∀ a ∈ A j, Int.centeredDigitWeight b a ≤ r j) →
      ∀ (w : Fin 4 → ℤ → ℝ), (∀ j a, 0 ≤ w j a) → ∀ (e : ℤ), |e| < (b : ℤ) →
      ∑ a₀ ∈ A 0, ∑ a₁ ∈ A 1, ∑ a₂ ∈ A 2, ∑ a₃ ∈ A 3,
        (if a₀ + a₁ = a₂ + a₃ + e then Real.sqrt (w 0 a₀ * w 1 a₁ * w 2 a₂ * w 3 a₃) else 0) ≤
        ((2 * (b : ℝ)) ^ (r 0 + r 1 + r 2 + r 3)) * Real.sqrt ((∑ a ∈ A 0, w 0 a) *
          (∑ a ∈ A 1, w 1 a) * (∑ a ∈ A 2, w 2 a) * (∑ a ∈ A 3, w 3 a)) from
    h (quadMeasure A) r A le_rfl hA w hw e he
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro r A hM hA w hw e he
    let W : Fin 4 → ℝ := fun j ↦ ∑ a ∈ A j, w j a
    have hW0 : ∀ j, 0 ≤ W j := fun j ↦ Finset.sum_nonneg fun a _ ↦ hw j a
    -- Step 1: Handle vanishing total weight.
    by_cases hzero : ∃ j₀ : Fin 4, W j₀ = 0
    · obtain ⟨j₀, hj₀⟩ := hzero
      rw [sum_sqrt_quadruple_eq_zero_of_sum_eq_zero A w hw e hj₀]
      positivity
    have hWpos : ∀ j, 0 < W j := fun j ↦ lt_of_le_of_ne (hW0 j) (fun h ↦ hzero ⟨j, h.symm⟩)
    have hAne : ∀ j, (A j).Nonempty := fun j ↦ by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact absurd (by simp [W, hne] : W j = 0) (hWpos j).ne'
    -- Step 2: Case 1 — all elements of every `A j` are divisible by `b`.
    by_cases hdiv : ∀ j, ∀ a ∈ A j, (b : ℤ) ∣ a
    · by_cases he0 : e = 0
      · subst he0
        by_cases hall0 : ∀ j, ∀ a ∈ A j, a = 0
        · have hA0 : ∀ j, A j = {0} := fun j ↦
            Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hAne j, fun a ha ↦ hall0 j a ha⟩
          simp only [hA0, Finset.sum_singleton, add_zero, ↓reduceIte]
          exact le_mul_of_one_le_left (Real.sqrt_nonneg _)
            (one_le_pow₀ (by linarith : (1 : ℝ) ≤ 2 * (b : ℝ)))
        · push Not at hall0
          obtain ⟨j₀, a₀, ha₀, ha₀_ne⟩ := hall0
          let A' : Fin 4 → Finset ℤ := fun j ↦ (A j).image (Int.centeredDiv b)
          let w' : Fin 4 → ℤ → ℝ := fun j x ↦ w j ((b : ℤ) * x)
          have hAx_eq : ∀ j, ∀ a ∈ A j, (b : ℤ) * Int.centeredDiv b a = a := fun j a ha ↦ by
            have hd := Int.centeredMod_add_mul_centeredDiv b a
            rw [Int.centeredMod_eq_zero_iff.mpr (hdiv j a ha), zero_add] at hd
            exact hd
          have hinj : ∀ j, Set.InjOn (Int.centeredDiv b) ↑(A j) := fun j a₁ ha₁ a₂ ha₂ h ↦ by
            rw [← hAx_eq j a₁ ha₁, ← hAx_eq j a₂ ha₂, h]
          have hr' : ∀ j, ∀ x ∈ A' j, Int.centeredDigitWeight b x ≤ r j := fun j x hx ↦ by
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
            have hwt := hA j a ha
            rwa [← hAx_eq j a ha, Int.centeredDigitWeight_mul_base] at hwt
          have hW'_eq : ∀ j, ∑ x ∈ A' j, w' j x = W j := fun j ↦ by
            rw [Finset.sum_image (fun a₁ ha₁ a₂ ha₂ h ↦ hinj j ha₁ ha₂ h)]
            exact Finset.sum_congr rfl fun a ha ↦ by simp only [w', hAx_eq j a ha]
          have hlhs_eq : (∑ a₀ ∈ A 0, ∑ a₁ ∈ A 1, ∑ a₂ ∈ A 2, ∑ a₃ ∈ A 3,
              if a₀ + a₁ = a₂ + a₃ + 0 then
                Real.sqrt (w 0 a₀ * w 1 a₁ * w 2 a₂ * w 3 a₃) else 0) =
              ∑ x₀ ∈ A' 0, ∑ x₁ ∈ A' 1, ∑ x₂ ∈ A' 2, ∑ x₃ ∈ A' 3,
                if x₀ + x₁ = x₂ + x₃ + 0 then
                  Real.sqrt (w' 0 x₀ * w' 1 x₁ * w' 2 x₂ * w' 3 x₃) else 0 := by
            dsimp only [A']
            simp_rw [Finset.sum_image (fun _ ha₁ _ ha₂ h ↦ hinj _ ha₁ ha₂ h)]
            refine Finset.sum_congr rfl fun a₀ ha₀ ↦ Finset.sum_congr rfl fun a₁ ha₁ ↦
              Finset.sum_congr rfl fun a₂ ha₂ ↦ Finset.sum_congr rfl fun a₃ ha₃ ↦ ?_
            have h0 := hAx_eq 0 a₀ ha₀
            have h1 := hAx_eq 1 a₁ ha₁
            have h2 := hAx_eq 2 a₂ ha₂
            have h3 := hAx_eq 3 a₃ ha₃
            have hb0 : (b : ℤ) ≠ 0 := by omega
            have heq : (a₀ + a₁ = a₂ + a₃ + 0 ↔
                Int.centeredDiv b a₀ + Int.centeredDiv b a₁ =
                  Int.centeredDiv b a₂ + Int.centeredDiv b a₃ + 0) :=
              ⟨fun h ↦ Int.eq_of_mul_eq_mul_left hb0 (by linarith), fun h ↦ by nlinarith⟩
            simp only [heq, w', h0, h1, h2, h3]
          have hnat_le : ∀ j, ∑ x ∈ A' j, x.natAbs ≤ ∑ a ∈ A j, a.natAbs := fun j ↦ by
            rw [Finset.sum_image (fun a₁ ha₁ a₂ ha₂ h ↦ hinj j ha₁ ha₂ h)]
            exact Finset.sum_le_sum fun a _ ↦ natAbs_centeredDiv_le hb a
          have hnat_lt : ∑ x ∈ A' j₀, x.natAbs < ∑ a ∈ A j₀, a.natAbs := by
            rw [Finset.sum_image (fun a₁ ha₁ a₂ ha₂ h ↦ hinj j₀ ha₁ ha₂ h)]
            exact Finset.sum_lt_sum (fun a _ ↦ natAbs_centeredDiv_le hb a)
              ⟨a₀, ha₀, Int.natAbs_centeredDiv_lt hb ha₀_ne⟩
          have hmeas_lt : quadMeasure A' < M := by
            have hcard : ∑ j : Fin 4, (A' j).card ≤ ∑ j : Fin 4, (A j).card :=
              Finset.sum_le_sum fun j _ ↦ Finset.card_image_le
            have hsum_abs := Finset.sum_lt_sum (fun j _ ↦ hnat_le j)
              ⟨j₀, Finset.mem_univ _, hnat_lt⟩
            dsimp only [quadMeasure] at hM ⊢
            omega
          simpa only [← hlhs_eq, hW'_eq] using ih (quadMeasure A') hmeas_lt r A' le_rfl hr' w'
            (fun j x ↦ hw j _) 0 (by simpa using (by omega : (0 : ℤ) < b))
      · rw [sum_sqrt_quadruple_eq_zero_of_dvd_of_ne_zero A w he he0 hdiv]
        positivity
    -- Step 3: Case 2 — partition into `ZMod b` residue fibers and apply `zmod_quad_ineq`.
    · push Not at hdiv
      obtain ⟨j_nd, a_nd, ha_nd, ha_nd_dvd⟩ := hdiv
      let F : Fin 4 → ZMod b → Finset ℤ := fun j z ↦ (A j).filter fun a ↦ (a : ZMod b) = z
      let Wz : Fin 4 → ZMod b → ℝ := fun j z ↦ ∑ a ∈ F j z, w j a
      have hWz0 : ∀ j z, 0 ≤ Wz j z := fun j z ↦ Finset.sum_nonneg fun a _ ↦ hw j a
      have hWz_sum : ∀ j, ∑ z : ZMod b, Wz j z = W j := fun j ↦
        Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := fun a : ℤ ↦ (a : ZMod b))
          (fun _ _ ↦ Finset.mem_univ _) (w j)
      have hfib_sum := sum_sqrt_quadruple_fiber_bound hb r A hA w hw e he ha_nd ha_nd_dvd
        (fun r' B hlt hr' w' hw' e' he' ↦
          ih (quadMeasure B) (lt_of_lt_of_le hlt hM) r' B le_rfl hr' w' hw' e' he')
      let a : Fin 4 → ZMod b → ℝ := fun j z ↦ Wz j z / W j
      have ha0 : ∀ j z, 0 ≤ a j z := fun j z ↦ div_nonneg (hWz0 j z) (hWpos j).le
      have hasum : ∀ j, ∑ z : ZMod b, a j z = 1 := fun j ↦ by
        simp only [a, ← Finset.sum_div, hWz_sum j, div_self (hWpos j).ne']
      have hsqrt_eq : ∀ z₀ z₁ z₂ z₃ : ZMod b,
          Real.sqrt (Wz 0 z₀ * Wz 1 z₁ * Wz 2 z₂ * Wz 3 z₃) =
            Real.sqrt (a 0 z₀ * a 1 z₁ * a 2 z₂ * a 3 z₃) * Real.sqrt (W 0 * W 1 * W 2 * W 3) :=
        fun z₀ z₁ z₂ z₃ ↦ by
          have hWzeq : ∀ j z, Wz j z = a j z * W j :=
            fun j z ↦ (div_mul_cancel₀ _ (hWpos j).ne').symm
          rw [hWzeq 0 z₀, hWzeq 1 z₁, hWzeq 2 z₂, hWzeq 3 z₃,
            show a 0 z₀ * W 0 * (a 1 z₁ * W 1) * (a 2 z₂ * W 2) * (a 3 z₃ * W 3) =
              (a 0 z₀ * a 1 z₁ * a 2 z₂ * a 3 z₃) * (W 0 * W 1 * W 2 * W 3) by ring,
            Real.sqrt_mul (mul_nonneg (mul_nonneg (mul_nonneg (ha0 0 z₀) (ha0 1 z₁))
              (ha0 2 z₂)) (ha0 3 z₃))]
      calc _ = ∑ z₀ : ZMod b, ∑ z₁ : ZMod b, ∑ z₂ : ZMod b, ∑ z₃ : ZMod b,
              ∑ a₀ ∈ F 0 z₀, ∑ a₁ ∈ F 1 z₁, ∑ a₂ ∈ F 2 z₂, ∑ a₃ ∈ F 3 z₃,
                (if a₀ + a₁ = a₂ + a₃ + e then
                  Real.sqrt (w 0 a₀ * w 1 a₁ * w 2 a₂ * w 3 a₃) else 0) :=
              sum_quad_zmod_fiber A _
        _ ≤ ∑ z₀ : ZMod b, ∑ z₁ : ZMod b, ∑ z₂ : ZMod b, ∑ z₃ : ZMod b,
              (if z₀ + z₁ = z₂ + z₃ + (e : ZMod b) then
                ((2 * (b : ℝ)) ^ (r 0 + r 1 + r 2 + r 3)) *
                  ((2 * (b : ℝ))⁻¹ ^ ((if z₀ = 0 then 0 else 1) + (if z₁ = 0 then 0 else 1) +
                    (if z₂ = 0 then 0 else 1) + (if z₃ = 0 then 0 else 1))) *
                    Real.sqrt (Wz 0 z₀ * Wz 1 z₁ * Wz 2 z₂ * Wz 3 z₃) else 0) :=
              Finset.sum_le_sum fun z₀ _ ↦ Finset.sum_le_sum fun z₁ _ ↦
                Finset.sum_le_sum fun z₂ _ ↦ Finset.sum_le_sum fun z₃ _ ↦ hfib_sum z₀ z₁ z₂ z₃
        _ = ((2 * (b : ℝ)) ^ (r 0 + r 1 + r 2 + r 3)) * Real.sqrt (W 0 * W 1 * W 2 * W 3) *
              ∑ z₀ : ZMod b, ∑ z₁ : ZMod b, ∑ z₂ : ZMod b, ∑ z₃ : ZMod b,
                zmodQuadTerm a (e : ZMod b) z₀ z₁ z₂ z₃ := by
              simp_rw [Finset.mul_sum, zmodQuadTerm, mul_ite, mul_zero]
              refine Finset.sum_congr rfl fun z₀ _ ↦ Finset.sum_congr rfl fun z₁ _ ↦
                Finset.sum_congr rfl fun z₂ _ ↦ Finset.sum_congr rfl fun z₃ _ ↦ ?_
              by_cases h : z₀ + z₁ = z₂ + z₃ + (e : ZMod b)
              · simp only [h, ↓reduceIte, hsqrt_eq]
                ring
              · simp only [h, ↓reduceIte]
        _ ≤ ((2 * (b : ℝ)) ^ (r 0 + r 1 + r 2 + r 3)) * Real.sqrt (W 0 * W 1 * W 2 * W 3) * 1 :=
              mul_le_mul_of_nonneg_left (zmod_quad_ineq hb (e : ZMod b) a ha0 hasum) (by positivity)
        _ = _ := by rw [mul_one]

/-- Unweighted digital Hamming-ball additive quadruple bound with carry `e` (`|e| < b`) for four
subsets of bounded centered base-`b` digit weight. -/
theorem card_quadruples_le_of_centeredDigitWeight_le {b : ℕ} (hb : 3 ≤ b)
    (r : Fin 4 → ℕ) (A : Fin 4 → Finset ℤ)
    (hA : ∀ j, ∀ a ∈ A j, Int.centeredDigitWeight b a ≤ r j)
    (e : ℤ) (he : |e| < (b : ℤ)) :
    ((((A 0 ×ˢ A 1) ×ˢ (A 2 ×ˢ A 3)).filter fun q ↦
        q.1.1 + q.1.2 = q.2.1 + q.2.2 + e).card : ℝ) ≤
      ((2 * (b : ℝ)) ^ (r 0 + r 1 + r 2 + r 3)) *
        Real.sqrt (((A 0).card : ℝ) * ((A 1).card : ℝ) * ((A 2).card : ℝ) * ((A 3).card : ℝ)) := by
  have hcard : ((((A 0 ×ˢ A 1) ×ˢ (A 2 ×ˢ A 3)).filter fun q ↦
      q.1.1 + q.1.2 = q.2.1 + q.2.2 + e).card : ℝ) =
      ∑ a₀ ∈ A 0, ∑ a₁ ∈ A 1, ∑ a₂ ∈ A 2, ∑ a₃ ∈ A 3,
        (if a₀ + a₁ = a₂ + a₃ + e then Real.sqrt (1 * 1 * 1 * 1) else 0) := by
    simp only [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [hcard]
  simpa using sum_sqrt_quadruple_le_of_centeredDigitWeight_le hb r A hA
    (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one) e he

/-- Digital Hamming-ball additive energy bound: if every element of `A : Finset ℤ` has centered
base-`b` digit weight at most `r` (`3 ≤ b`), then `E(A, A) ≤ (2b)^{4r} |A|^2`. -/
theorem addEnergy_le_of_centeredDigitWeight_le {b r : ℕ} (hb : 3 ≤ b) (A : Finset ℤ)
    (hA : ∀ a ∈ A, Int.centeredDigitWeight b a ≤ r) :
    (Finset.addEnergy A A : ℝ) ≤ (2 * (b : ℝ)) ^ (4 * r) * (A.card : ℝ) ^ 2 := by
  have hbij : Finset.addEnergy A A =
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q ↦ q.1.1 + q.1.2 = q.2.1 + q.2.2 + 0).card := by
    rw [Finset.addEnergy]
    refine Finset.card_bij (fun q _ ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, ⟨hq.1.1.2, hq.1.2.2⟩⟩, by omega⟩
    · intro q₁ _ q₂ _ h
      rcases q₁ with ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩
      rcases q₂ with ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      rfl
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      refine ⟨((q.1.1, q.2.1), (q.1.2, q.2.2)), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, ⟨hq.1.1.2, hq.1.2.2⟩⟩, by omega⟩
  rw [hbij]
  have hq := card_quadruples_le_of_centeredDigitWeight_le hb (fun _ ↦ r) (fun _ ↦ A)
    (fun _ a ha ↦ hA a ha) 0 (by simpa using (by omega : (0 : ℤ) < b))
  have hsqrt : Real.sqrt ((A.card : ℝ) * (A.card : ℝ) * (A.card : ℝ) * (A.card : ℝ)) =
      (A.card : ℝ) ^ 2 := by
    rw [show (A.card : ℝ) * (A.card : ℝ) * (A.card : ℝ) * (A.card : ℝ) = ((A.card : ℝ) ^ 2) ^ 2
      by ring, Real.sqrt_sq (sq_nonneg _)]
  simpa only [show r + r + r + r = 4 * r by omega, hsqrt] using hq

/-! ### Non-vacuity witness -/

example :
    let A : Finset ℤ := {0, 1}
    A.card = 2 ∧
      (∀ a ∈ A, Int.centeredDigitWeight 3 a ≤ 1) ∧
      (Finset.addEnergy A A : ℝ) ≤ (2 * (3 : ℝ)) ^ (4 * 1) * (A.card : ℝ) ^ 2 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · simp
    · simp [Int.centeredDigitWeight_three_one]
  · exact addEnergy_le_of_centeredDigitWeight_le (b := 3) (r := 1) (by omega) {0, 1} (by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · simp
      · simp [Int.centeredDigitWeight_three_one])

end PaperLib.Int
