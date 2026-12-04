/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Tsallis

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Two-Parameter Abe Entropy and Symmetric $q$-Oscillator Entropy

This module formalizes the two-parameter Abe entropy
$$S_{a,b}^A(\nu) = -\sum_{x \in X} \frac{\nu(x)^a - \nu(x)^b}{a - b}$$
($a \ne b$, and $H(\nu)$ on the diagonal $a = b$) together with its $q \leftrightarrow q^{-1}$
symmetric $q$-oscillator specialization $S_q^A(\nu) = S_{q, q^{-1}}^A(\nu)$. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.InformationTheory.abeEntropy`: two-parameter Abe entropy $S_{a,b}^A(\nu)$ on finite
  types, with diagonal specialization `abeEntropy_eq_self` and off-diagonal formula
  `abeEntropy_of_ne`.
- `PaperLib.InformationTheory.symmetricQEntropy`: symmetric $q$-oscillator Abe entropy
  $S_q^A(\nu) = S_{q, q^{-1}}^A(\nu)$.

## Main results

- `PaperLib.InformationTheory.abeEntropy_comm`,
  `PaperLib.InformationTheory.abeEntropy_one_right`,
  `PaperLib.InformationTheory.abeEntropy_one_left`,
  `PaperLib.InformationTheory.abeEntropy_nonneg`,
  `PaperLib.InformationTheory.abeEntropy_comp_equiv`,
  `PaperLib.InformationTheory.abeEntropy_uniform`: parameter symmetry, recovery of Tsallis entropy
  at $b = 1$ and $a = 1$, nonnegativity for $a, b > 0$, permutation invariance, and uniform value.
- `PaperLib.InformationTheory.strictConcaveOn_abeEntropy`,
  `PaperLib.InformationTheory.abeEntropy_le_uniform`,
  `PaperLib.InformationTheory.abeEntropy_eq_uniform_iff`: strict concavity on the nonnegative
  orthant and sharp uniform maximality in the mixed regime
  $(0 < a \le 1 \le b) \lor (0 < b \le 1 \le a)$.
- `PaperLib.InformationTheory.tendsto_abeEntropy_one_right`,
  `PaperLib.InformationTheory.continuousAt_abeEntropy_one_right`: continuity at the Shannon limit
  $a \to 1$.
- `PaperLib.InformationTheory.symmetricQEntropy_inv`,
  `PaperLib.InformationTheory.symmetricQEntropy_eq_convex_comb_tsallisEntropy`,
  `PaperLib.InformationTheory.symmetricQEntropy_le_uniform`,
  `PaperLib.InformationTheory.symmetricQEntropy_eq_uniform_iff`,
  `PaperLib.InformationTheory.tendsto_symmetricQEntropy_one`,
  `PaperLib.InformationTheory.continuousAt_symmetricQEntropy_one`: exact $q \leftrightarrow q^{-1}$
  invariance, convex-combination decomposition into $H_q$ and $H_{q^{-1}}$, uniform maximality and
  rigidity for all $q > 0$, and continuity at $q = 1$.
- `PaperLib.InformationTheory.abeEntropy_half_two_nonuniform_fin_two_lt`,
  `PaperLib.InformationTheory.abeEntropy_two_three_nonuniform_fin_four_gt`,
  `PaperLib.InformationTheory.symmetricQEntropy_two_nonuniform_fin_two_lt`,
  `PaperLib.InformationTheory.symmetricQEntropy_neg_two_nonuniform_fin_two_gt`: concrete
  strictness and outside-regime counterexamples on `Fin 2` and `Fin 4`.

## References

- S. Abe, *A note on the $q$-deformation-theoretic aspect of the generalized entropies in
  nonextensive physics*, Phys. Lett. A (1997), `doi:10.1016/s0375-9601(96)00832-8`.
- C. Tsallis, *Possible generalization of Boltzmann-Gibbs statistics*, J. Statist. Phys. (1988),
  `doi:10.1007/bf01016429`.

## Tags

abe entropy, symmetric q-entropy, tsallis entropy, shannon entropy, concavity
-/

public section

noncomputable section

open scoped BigOperators Topology
open Filter Finset ProbabilityTheory Set
open InformationTheory

namespace PaperLib.InformationTheory

variable {X Y : Type*}

/-- Two-parameter Abe entropy $S_{a,b}^A(\nu) = -\sum_{x \in X} \frac{\nu(x)^a - \nu(x)^b}{a - b}$
for $a \ne b$, and Shannon entropy $H(\nu)$ on the diagonal $a = b$. -/
@[expose] def abeEntropy [Fintype X] (a b : ℝ) (ν : X → ℝ) : ℝ :=
  if a = b then finiteShannonEntropy ν
  else ∑ x : X, -((ν x) ^ a - (ν x) ^ b) / (a - b)

/-- Definitional unfolding of `PaperLib.InformationTheory.abeEntropy`. -/
lemma abeEntropy_def [Fintype X] (a b : ℝ) (ν : X → ℝ) :
    abeEntropy a b ν =
      if a = b then finiteShannonEntropy ν
      else ∑ x : X, -((ν x) ^ a - (ν x) ^ b) / (a - b) := rfl

/-- Symmetric $q$-oscillator Abe entropy $S_q^A(\nu) = S_{q, q^{-1}}^A(\nu)$. -/
@[expose] def symmetricQEntropy [Fintype X] (q : ℝ) (ν : X → ℝ) : ℝ :=
  abeEntropy q q⁻¹ ν

/-- Definitional unfolding of `PaperLib.InformationTheory.symmetricQEntropy`. -/
lemma symmetricQEntropy_def [Fintype X] (q : ℝ) (ν : X → ℝ) :
    symmetricQEntropy q ν = abeEntropy q q⁻¹ ν := rfl

/-- Diagonal specialization `abeEntropy a a ν = finiteShannonEntropy ν`. -/
@[simp, grind =] lemma abeEntropy_eq_self [Fintype X] (a : ℝ) (ν : X → ℝ) :
    abeEntropy a a ν = finiteShannonEntropy ν := by simp [abeEntropy_def]

/-- Off-diagonal formula for `abeEntropy`. -/
lemma abeEntropy_of_ne [Fintype X] {a b : ℝ} (hab : a ≠ b) (ν : X → ℝ) :
    abeEntropy a b ν = ∑ x : X, -((ν x) ^ a - (ν x) ^ b) / (a - b) := by
  simp [abeEntropy_def, hab]

/-- Parameter symmetry $S_{a,b}^A(\nu) = S_{b,a}^A(\nu)$. -/
theorem abeEntropy_comm [Fintype X] (a b : ℝ) (ν : X → ℝ) :
    abeEntropy a b ν = abeEntropy b a ν := by
  by_cases hab : a = b
  · subst hab; rfl
  · rw [abeEntropy_of_ne hab, abeEntropy_of_ne (Ne.symm hab)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← neg_sub b a, div_neg, neg_div, neg_neg, ← neg_sub (ν x ^ b) (ν x ^ a)]

/-- At $b = 1$, $S_{q,1}^A(\nu) = H_q(\nu)$ for every probability distribution $\nu$. -/
theorem abeEntropy_one_right [Fintype X] (q : ℝ) {ν : X → ℝ} (hν : IsProbDist ν) :
    abeEntropy q 1 ν = tsallisEntropy q ν := by
  by_cases hq : q = 1
  · subst hq; simp
  · rw [abeEntropy_of_ne hq, tsallisEntropy_of_ne_one hq]
    simp_rw [Real.rpow_one]
    rw [← Finset.sum_div]
    simp_rw [neg_sub]
    rw [Finset.sum_sub_distrib, hν.sum_eq_one]

/-- At $a = 1$, $S_{1,q}^A(\nu) = H_q(\nu)$ for every probability distribution $\nu$. -/
theorem abeEntropy_one_left [Fintype X] (q : ℝ) {ν : X → ℝ} (hν : IsProbDist ν) :
    abeEntropy 1 q ν = tsallisEntropy q ν := by
  rw [abeEntropy_comm, abeEntropy_one_right q hν]

/-- Zero weight yields zero `abeEntropy` whenever $a \ne 0$ and $b \ne 0$. -/
lemma abeEntropy_zero_of_ne_zero [Fintype X] {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    abeEntropy a b (0 : X → ℝ) = 0 := by
  by_cases hab : a = b
  · subst hab; simp
  · simp [abeEntropy_of_ne hab, Real.zero_rpow ha, Real.zero_rpow hb]

/-- Zero weight yields zero `abeEntropy` for positive parameters $a, b > 0$. -/
@[simp, grind =] lemma abeEntropy_zero [Fintype X] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    abeEntropy a b (0 : X → ℝ) = 0 := abeEntropy_zero_of_ne_zero ha.ne' hb.ne'

/-- Dirac distribution has zero `abeEntropy` for positive parameters $a, b > 0$. -/
@[simp, grind =] lemma abeEntropy_pi_single [Fintype X] [DecidableEq X] {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (x₀ : X) :
    abeEntropy a b (Pi.single x₀ (1 : ℝ)) = 0 := by
  by_cases hab : a = b
  · subst hab; simp
  · rw [abeEntropy_of_ne hab]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x = x₀
    · subst hx; simp
    · simp [Pi.single_eq_of_ne hx, Real.zero_rpow ha.ne', Real.zero_rpow hb.ne']

/-- Nonnegativity of `abeEntropy` for positive parameters $a, b > 0$ on probability distributions.
-/
theorem abeEntropy_nonneg [Fintype X] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ν : X → ℝ} (hν : IsProbDist ν) : 0 ≤ abeEntropy a b ν := by
  by_cases hab : a = b
  · subst hab; simpa using finiteShannonEntropy_nonneg hν
  · rw [abeEntropy_of_ne hab]
    refine Finset.sum_nonneg fun x _ ↦ ?_
    rcases eq_or_lt_of_le (hν.nonneg x) with hx0 | hxpos
    · simp [← hx0, Real.zero_rpow ha.ne', Real.zero_rpow hb.ne']
    · rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hrpow : (ν x) ^ b ≤ (ν x) ^ a :=
          Real.rpow_le_rpow_of_exponent_ge hxpos (hν.le_one x) hlt.le
        exact div_nonneg_of_nonpos (by linarith) (sub_neg.mpr hlt).le
      · have hrpow : (ν x) ^ a ≤ (ν x) ^ b :=
          Real.rpow_le_rpow_of_exponent_ge hxpos (hν.le_one x) hgt.le
        exact div_nonneg (by linarith) (sub_pos.mpr hgt).le

/-- Equivalence invariance of `abeEntropy`. -/
theorem abeEntropy_comp_equiv [Fintype X] [Fintype Y] (a b : ℝ) (e : X ≃ Y) (ν : Y → ℝ) :
    abeEntropy a b (ν ∘ e) = abeEntropy a b ν := by
  by_cases hab : a = b
  · subst hab; simpa only [abeEntropy_eq_self] using finiteShannonEntropy_comp_equiv e ν
  · rw [abeEntropy_of_ne hab, abeEntropy_of_ne hab]
    exact Equiv.sum_comp e (fun y ↦ -((ν y) ^ a - (ν y) ^ b) / (a - b))

/-- Uniform value of `abeEntropy` on a nonempty finite set for $a \ne b$. -/
theorem abeEntropy_uniform [Fintype X] [Nonempty X] {a b : ℝ} (hab : a ≠ b) :
    abeEntropy a b (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) =
      -((Fintype.card X : ℝ) ^ (1 - a) - (Fintype.card X : ℝ) ^ (1 - b)) / (a - b) := by
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hpow : ∀ c : ℝ, (Fintype.card X : ℝ) * ((Fintype.card X : ℝ)⁻¹) ^ c =
      (Fintype.card X : ℝ) ^ (1 - c) := fun c ↦ by
    rw [Real.inv_rpow hcard.le, ← Real.rpow_neg hcard.le, show (1 : ℝ) - c = 1 + (-c) by ring,
      Real.rpow_add hcard, Real.rpow_one]
  rw [abeEntropy_of_ne hab, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc',
    mul_neg, mul_sub, hpow a, hpow b]

private lemma strictConcaveOn_sum_comp [Fintype X] {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ s f) :
    StrictConcaveOn ℝ {ν : X → ℝ | ∀ x, ν x ∈ s} (fun ν ↦ ∑ x : X, f (ν x)) := by
  refine ⟨fun u hu v hv c d hc hd hcd x ↦ hf.1 (hu x) (hv x) hc hd hcd,
    fun u hu v hv huv c d hc hd hcd ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, u x₀ ≠ v x₀ := by by_contra! hcon; exact huv (funext hcon)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
  · simpa [smul_eq_mul] using hf.concaveOn.2 (hu x) (hv x) hc.le hd.le hcd
  · simpa [smul_eq_mul] using hf.2 (hu x₀) (hv x₀) hx₀ hc hd hcd

private lemma strictConcaveOn_abeTerm_of_lt {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hb1 : 1 ≤ b) (hab : a < b) :
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun p : ℝ ↦ -(p ^ a - p ^ b) / (a - b)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hform : (fun p : ℝ ↦ -(p ^ a - p ^ b) / (a - b)) =
      fun p : ℝ ↦ (b - a)⁻¹ * (p ^ a + (-(p ^ b))) := by
    ext p; have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab.ne
    have h2 : b - a ≠ 0 := hba.ne'
    field_simp; ring
  rw [hform]
  have hneg_b : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun p : ℝ ↦ -(p ^ b)) := by
    by_cases hb : b = 1
    · subst hb
      simp_rw [Real.rpow_one]
      exact (convexOn_id (𝕜 := ℝ) (convex_Ici (0 : ℝ))).neg
    · exact (strictConvexOn_rpow (lt_of_le_of_ne hb1 (Ne.symm hb))).convexOn.neg
  have hsum : StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun p : ℝ ↦ p ^ a + (-(p ^ b))) := by
    by_cases ha : a = 1
    · subst ha
      have ha_conc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun p : ℝ ↦ p ^ (1 : ℝ)) := by
        simp_rw [Real.rpow_one]
        exact concaveOn_id (𝕜 := ℝ) (convex_Ici (0 : ℝ))
      exact ha_conc.add_strictConcaveOn (strictConvexOn_rpow hab).neg
    · have halt : a < 1 := lt_of_le_of_ne ha1 ha
      exact (Real.strictConcaveOn_rpow ha0 halt).add_concaveOn hneg_b
  refine ⟨hsum.1, fun x hx y hy hxy c d hc hd hcd ↦ ?_⟩
  have hlt := hsum.2 hx hy hxy hc hd hcd
  simp only [smul_eq_mul] at hlt ⊢
  nlinarith [inv_pos.mpr hba]

private lemma strictConcaveOn_abeEntropy_of_le [Fintype X] {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hb1 : 1 ≤ b) :
    StrictConcaveOn ℝ {ν : X → ℝ | ∀ x, 0 ≤ ν x} (abeEntropy a b) := by
  by_cases hab : a = b
  · subst hab
    rw [show (abeEntropy a a : (X → ℝ) → ℝ) = finiteShannonEntropy from
      funext (abeEntropy_eq_self a)]
    exact strictConcaveOn_finiteShannonEntropy
  · have hlt : a < b := lt_of_le_of_ne (ha1.trans hb1) hab
    rw [show (abeEntropy a b : (X → ℝ) → ℝ) =
        fun ν ↦ ∑ x : X, -((ν x) ^ a - (ν x) ^ b) / (a - b) from
      funext (abeEntropy_of_ne hab)]
    exact strictConcaveOn_sum_comp (strictConcaveOn_abeTerm_of_lt ha0 ha1 hb1 hlt)

/-- Strict concavity of `abeEntropy a b` on the nonnegative orthant in the natural mixed regime
$0 < a \le 1 \le b$ or $0 < b \le 1 \le a$. -/
theorem strictConcaveOn_abeEntropy [Fintype X] {a b : ℝ}
    (h : (0 < a ∧ a ≤ 1 ∧ 1 ≤ b) ∨ (0 < b ∧ b ≤ 1 ∧ 1 ≤ a)) :
    StrictConcaveOn ℝ {ν : X → ℝ | ∀ x, 0 ≤ ν x} (abeEntropy a b) := by
  rcases h with ⟨ha0, ha1, hb1⟩ | ⟨hb0, hb1, ha1⟩
  · exact strictConcaveOn_abeEntropy_of_le ha0 ha1 hb1
  · rw [show (abeEntropy a b : (X → ℝ) → ℝ) = abeEntropy b a from funext (abeEntropy_comm a b)]
    exact strictConcaveOn_abeEntropy_of_le hb0 hb1 ha1

private lemma finiteShannonEntropy_uniform_eq [Fintype X] [Nonempty X] :
    finiteShannonEntropy (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) = Real.log (Fintype.card X) := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [finiteShannonEntropy_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.log_inv]
  field_simp [hcard]

private lemma abeEntropy_le_uniform_of_lt [Fintype X] {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hb1 : 1 ≤ b) (hab : a < b) {ν : X → ℝ} (hν : IsProbDist ν) :
    abeEntropy a b ν ≤ abeEntropy a b (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) := by
  have := hν.nonempty
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hsc := strictConcaveOn_abeTerm_of_lt ha0 ha1 hb1 hab
  have hsum_unif : ∑ _ : X, (Fintype.card X : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hcard.ne']
  have hj := hsc.concaveOn.le_map_sum (t := Finset.univ)
    (w := fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) (p := ν)
    (fun _ _ ↦ inv_nonneg.mpr hcard.le) hsum_unif (fun x _ ↦ hν.nonneg x)
  have havg : ∑ x : X, (Fintype.card X : ℝ)⁻¹ • ν x = (Fintype.card X : ℝ)⁻¹ := by
    simp [smul_eq_mul, ← Finset.mul_sum, hν.sum_eq_one]
  rw [havg] at hj
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hcard.le
  rw [mul_inv_cancel_left₀ hcard.ne'] at hmul
  rw [abeEntropy_of_ne hab.ne, abeEntropy_of_ne hab.ne]
  simpa [Finset.sum_const, nsmul_eq_mul] using hmul

private lemma abeEntropy_le_uniform_of_le [Fintype X] {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hb1 : 1 ≤ b) {ν : X → ℝ} (hν : IsProbDist ν) :
    abeEntropy a b ν ≤ abeEntropy a b (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) := by
  have := hν.nonempty
  by_cases hab : a = b
  · subst hab
    simpa only [abeEntropy_eq_self, finiteShannonEntropy_uniform_eq] using
      finiteShannonEntropy_le_log_card hν
  · exact abeEntropy_le_uniform_of_lt ha0 ha1 hb1 (lt_of_le_of_ne (ha1.trans hb1) hab) hν

private lemma abeEntropy_eq_uniform_of_lt_iff [Fintype X] {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hb1 : 1 ≤ b) (hab : a < b) {ν : X → ℝ} (hν : IsProbDist ν) :
    abeEntropy a b ν = abeEntropy a b (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) ↔
      ∀ x : X, ν x = (Fintype.card X : ℝ)⁻¹ := by
  have := hν.nonempty
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hsc := strictConcaveOn_abeTerm_of_lt ha0 ha1 hb1 hab
  have hsum_unif : ∑ _ : X, (Fintype.card X : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hcard.ne']
  have heq := hsc.map_sum_eq_iff (t := Finset.univ)
    (w := fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) (p := ν)
    (fun _ _ ↦ inv_pos.mpr hcard) hsum_unif (fun x _ ↦ hν.nonneg x)
  have havg : ∑ x : X, (Fintype.card X : ℝ)⁻¹ • ν x = (Fintype.card X : ℝ)⁻¹ := by
    simp [smul_eq_mul, ← Finset.mul_sum, hν.sum_eq_one]
  rw [havg] at heq
  simp only [smul_eq_mul, ← Finset.mul_sum, Finset.mem_univ, forall_const] at heq
  rw [abeEntropy_of_ne hab.ne, abeEntropy_of_ne hab.ne]
  refine Iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩ heq
  · have hs : ∑ x : X, -((ν x) ^ a - (ν x) ^ b) / (a - b) =
        (Fintype.card X : ℝ) * (-(((Fintype.card X : ℝ)⁻¹) ^ a -
          ((Fintype.card X : ℝ)⁻¹) ^ b) / (a - b)) := by
      simpa [Finset.sum_const, nsmul_eq_mul] using h
    rw [hs, inv_mul_cancel_left₀ hcard.ne']
  · have hm := congrArg (fun r : ℝ ↦ (Fintype.card X : ℝ) * r) h
    rw [mul_inv_cancel_left₀ hcard.ne'] at hm
    simpa [Finset.sum_const, nsmul_eq_mul] using hm.symm

private lemma abeEntropy_eq_uniform_of_le_iff [Fintype X] {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hb1 : 1 ≤ b) {ν : X → ℝ} (hν : IsProbDist ν) :
    abeEntropy a b ν = abeEntropy a b (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) ↔
      ∀ x : X, ν x = (Fintype.card X : ℝ)⁻¹ := by
  have := hν.nonempty
  by_cases hab : a = b
  · subst hab
    simpa only [abeEntropy_eq_self, finiteShannonEntropy_uniform_eq] using
      finiteShannonEntropy_eq_log_card_iff hν
  · exact abeEntropy_eq_uniform_of_lt_iff ha0 ha1 hb1 (lt_of_le_of_ne (ha1.trans hb1) hab) hν

/-- Uniform maximality of two-parameter Abe entropy in the concavity regime
$(0 < a \le 1 \le b) \lor (0 < b \le 1 \le a)$. -/
theorem abeEntropy_le_uniform [Fintype X] {a b : ℝ}
    (h : (0 < a ∧ a ≤ 1 ∧ 1 ≤ b) ∨ (0 < b ∧ b ≤ 1 ∧ 1 ≤ a)) {ν : X → ℝ} (hν : IsProbDist ν) :
    abeEntropy a b ν ≤ abeEntropy a b (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) := by
  rcases h with ⟨ha0, ha1, hb1⟩ | ⟨hb0, hb1, ha1⟩
  · exact abeEntropy_le_uniform_of_le ha0 ha1 hb1 hν
  · rw [abeEntropy_comm a b ν, abeEntropy_comm a b _]
    exact abeEntropy_le_uniform_of_le hb0 hb1 ha1 hν

/-- Uniform rigidity of two-parameter Abe entropy in the concavity regime
$(0 < a \le 1 \le b) \lor (0 < b \le 1 \le a)$. -/
theorem abeEntropy_eq_uniform_iff [Fintype X] {a b : ℝ}
    (h : (0 < a ∧ a ≤ 1 ∧ 1 ≤ b) ∨ (0 < b ∧ b ≤ 1 ∧ 1 ≤ a)) {ν : X → ℝ} (hν : IsProbDist ν) :
    abeEntropy a b ν = abeEntropy a b (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) ↔
      ∀ x : X, ν x = (Fintype.card X : ℝ)⁻¹ := by
  rcases h with ⟨ha0, ha1, hb1⟩ | ⟨hb0, hb1, ha1⟩
  · exact abeEntropy_eq_uniform_of_le_iff ha0 ha1 hb1 hν
  · rw [abeEntropy_comm a b ν, abeEntropy_comm a b _]
    exact abeEntropy_eq_uniform_of_le_iff hb0 hb1 ha1 hν

private lemma tendsto_abeTerm_one_right {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun a : ℝ ↦ -(p ^ a - p ^ (1 : ℝ)) / (a - 1)) (𝓝[≠] 1) (𝓝 (-(p * Real.log p))) := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp only [zero_mul, neg_zero]
    have hzero : (fun a : ℝ ↦ -((0 : ℝ) ^ a - (0 : ℝ) ^ (1 : ℝ)) / (a - 1)) =ᶠ[𝓝[≠] 1]
        fun _ ↦ (0 : ℝ) := by
      have hpos_nhds : Ioi (0 : ℝ) ∈ 𝓝[≠] (1 : ℝ) :=
        nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
      filter_upwards [hpos_nhds] with a ha
      simp [Real.zero_rpow (ha : 0 < a).ne']
    exact tendsto_const_nhds.congr' hzero.symm
  · have hderiv : HasDerivAt (fun a : ℝ ↦ p ^ a) (p * Real.log p) 1 := by
      simpa [Real.rpow_one] using (Real.hasStrictDerivAt_const_rpow hp_pos 1).hasDerivAt
    have heq_slope : (fun a : ℝ ↦ -(p ^ a - p ^ (1 : ℝ)) / (a - 1)) =
        fun a : ℝ ↦ -((p ^ a - p ^ (1 : ℝ)) / (a - 1)) := by
      ext a; ring
    rw [heq_slope]
    simpa only [slope_def_field, Real.rpow_one] using hderiv.tendsto_slope.neg

/-- Shannon limit $S_{a,1}^A(\nu) \to H(\nu)$ as $a \to 1$ for every probability distribution
$\nu$. -/
theorem tendsto_abeEntropy_one_right [Fintype X] {ν : X → ℝ} (hν : IsProbDist ν) :
    Tendsto (fun a : ℝ ↦ abeEntropy a 1 ν) (𝓝 1) (𝓝 (finiteShannonEntropy ν)) := by
  -- Step 1: Pass to the punctured neighborhood `𝓝[≠] 1` where the off-diagonal sum formula holds.
  have hwithin : ContinuousWithinAt (fun a : ℝ ↦ abeEntropy a 1 ν) {1}ᶜ 1 := by
    rw [ContinuousWithinAt, abeEntropy_eq_self]
    have heq : (fun a : ℝ ↦ abeEntropy a 1 ν) =ᶠ[𝓝[≠] 1]
        fun a : ℝ ↦ ∑ x : X, -((ν x) ^ a - (ν x) ^ (1 : ℝ)) / (a - 1) := by
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact abeEntropy_of_ne ha ν
    refine Filter.Tendsto.congr' heq.symm ?_
    -- Step 2: Take the limit termwise over `Finset.univ`.
    rw [finiteShannonEntropy_def, ← Finset.sum_neg_distrib]
    exact tendsto_finsetSum Finset.univ fun x _ ↦ tendsto_abeTerm_one_right (hν.nonneg x)
  simpa [ContinuousAt, abeEntropy_eq_self] using continuousWithinAt_compl_self.mp hwithin

/-- `abeEntropy · 1 ν` is continuous at $1$ for every probability distribution $\nu$. -/
theorem continuousAt_abeEntropy_one_right [Fintype X] {ν : X → ℝ} (hν : IsProbDist ν) :
    ContinuousAt (fun a : ℝ ↦ abeEntropy a 1 ν) 1 := by
  rw [ContinuousAt, abeEntropy_eq_self]
  exact tendsto_abeEntropy_one_right hν

/-- At $q = 1$, $S_1^A(\nu) = H(\nu)$. -/
@[simp, grind =] lemma symmetricQEntropy_one [Fintype X] (ν : X → ℝ) :
    symmetricQEntropy 1 ν = finiteShannonEntropy ν := by
  simp [symmetricQEntropy_def]

/-- Exact $q \leftrightarrow q^{-1}$ symmetry $S_{q^{-1}}^A(\nu) = S_q^A(\nu)$ for all
$q \in \mathbb{R}$. -/
@[grind =] theorem symmetricQEntropy_inv [Fintype X] (q : ℝ) (ν : X → ℝ) :
    symmetricQEntropy q⁻¹ ν = symmetricQEntropy q ν := by
  rw [symmetricQEntropy_def, symmetricQEntropy_def, inv_inv, abeEntropy_comm]

/-- Zero weight yields zero symmetric Abe entropy for $q \ne 0$. -/
@[simp, grind =] lemma symmetricQEntropy_zero [Fintype X] {q : ℝ} (hq : q ≠ 0) :
    symmetricQEntropy q (0 : X → ℝ) = 0 :=
  abeEntropy_zero_of_ne_zero hq (inv_ne_zero hq)

/-- Dirac distribution has zero symmetric Abe entropy for every $q > 0$. -/
@[simp, grind =] lemma symmetricQEntropy_pi_single [Fintype X] [DecidableEq X] {q : ℝ}
    (hq : 0 < q) (x₀ : X) : symmetricQEntropy q (Pi.single x₀ (1 : ℝ)) = 0 :=
  abeEntropy_pi_single hq (inv_pos.mpr hq) x₀

/-- Nonnegativity of `symmetricQEntropy` for $q > 0$ on probability distributions. -/
theorem symmetricQEntropy_nonneg [Fintype X] {q : ℝ} (hq : 0 < q) {ν : X → ℝ}
    (hν : IsProbDist ν) : 0 ≤ symmetricQEntropy q ν :=
  abeEntropy_nonneg hq (inv_pos.mpr hq) hν

/-- Equivalence invariance of `symmetricQEntropy`. -/
theorem symmetricQEntropy_comp_equiv [Fintype X] [Fintype Y] (q : ℝ) (e : X ≃ Y) (ν : Y → ℝ) :
    symmetricQEntropy q (ν ∘ e) = symmetricQEntropy q ν :=
  abeEntropy_comp_equiv q q⁻¹ e ν

private lemma ne_inv_of_ne {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1) :
    q ≠ q⁻¹ := fun h ↦ by
  have hsq : q ^ 2 = 1 := by
    calc q ^ 2 = q * q := sq q
      _ = q * q⁻¹ := by rw [← h]
      _ = 1 := mul_inv_cancel₀ hq0
  rcases sq_eq_one_iff.mp hsq with rfl | rfl <;> contradiction

/-- Uniform value of `symmetricQEntropy` for $q \notin \{-1, 0, 1\}$. -/
theorem symmetricQEntropy_uniform [Fintype X] [Nonempty X] {q : ℝ} (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) (hqm1 : q ≠ -1) :
    symmetricQEntropy q (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) =
      -((Fintype.card X : ℝ) ^ (1 - q) - (Fintype.card X : ℝ) ^ (1 - q⁻¹)) / (q - q⁻¹) :=
  abeEntropy_uniform (ne_inv_of_ne hq0 hq1 hqm1)

/-- Decomposition $S_q^A(\nu) = \frac{q}{q + 1} H_q(\nu) + \frac{1}{q + 1} H_{q^{-1}}(\nu)$
for $q \notin \{-1, 0, 1\}$ and every probability distribution $\nu$. -/
theorem symmetricQEntropy_eq_convex_comb_tsallisEntropy [Fintype X] {q : ℝ}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1) {ν : X → ℝ} (hν : IsProbDist ν) :
    symmetricQEntropy q ν =
      (q / (q + 1)) * tsallisEntropy q ν + (1 / (q + 1)) * tsallisEntropy q⁻¹ ν := by
  have hne : q ≠ q⁻¹ := ne_inv_of_ne hq0 hq1 hqm1
  have hinv1 : q⁻¹ ≠ 1 := fun h ↦ hq1 (inv_eq_one.mp h)
  rw [symmetricQEntropy_def, abeEntropy_of_ne hne, tsallisEntropy_of_ne_one hq1,
    tsallisEntropy_of_ne_one hinv1]
  have hp1 : 1 - ∑ x : X, (ν x) ^ q = ∑ x : X, (ν x - (ν x) ^ q) := by
    rw [Finset.sum_sub_distrib, hν.sum_eq_one]
  have hp2 : 1 - ∑ x : X, (ν x) ^ q⁻¹ = ∑ x : X, (ν x - (ν x) ^ q⁻¹) := by
    rw [Finset.sum_sub_distrib, hν.sum_eq_one]
  rw [hp1, hp2, mul_div_assoc', mul_div_assoc', Finset.mul_sum, Finset.mul_sum,
    Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hqp1 : q + 1 ≠ 0 := fun h ↦ hqm1 (by linarith)
  have hqm1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hinv_sub : q⁻¹ - 1 = (1 - q) / q := by field_simp [hq0]
  have hqq' : q - q⁻¹ = (q - 1) * (q + 1) / q := by field_simp [hq0]; ring
  rw [hinv_sub, hqq']
  field_simp [hq0, hqp1, hqm1']
  ring

private lemma symmetricQEntropy_regime_of_pos {q : ℝ} (hq : 0 < q) :
    (0 < q ∧ q ≤ 1 ∧ 1 ≤ q⁻¹) ∨ (0 < q⁻¹ ∧ q⁻¹ ≤ 1 ∧ 1 ≤ q) := by
  rcases le_total q 1 with hle | hge
  · exact Or.inl ⟨hq, hle, one_le_inv₀ hq |>.mpr hle⟩
  · exact Or.inr ⟨inv_pos.mpr hq, inv_le_one_of_one_le₀ hge, hge⟩

/-- Uniform maximality of symmetric Abe entropy for every $q > 0$. -/
theorem symmetricQEntropy_le_uniform [Fintype X] {q : ℝ} (hq : 0 < q)
    {ν : X → ℝ} (hν : IsProbDist ν) :
    symmetricQEntropy q ν ≤ symmetricQEntropy q (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) :=
  abeEntropy_le_uniform (symmetricQEntropy_regime_of_pos hq) hν

/-- Uniform rigidity of symmetric Abe entropy for every $q > 0$: equality holds if and only if
$\nu$ is uniform. -/
theorem symmetricQEntropy_eq_uniform_iff [Fintype X] {q : ℝ} (hq : 0 < q)
    {ν : X → ℝ} (hν : IsProbDist ν) :
    symmetricQEntropy q ν = symmetricQEntropy q (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) ↔
      ∀ x : X, ν x = (Fintype.card X : ℝ)⁻¹ :=
  abeEntropy_eq_uniform_iff (symmetricQEntropy_regime_of_pos hq) hν

/-- Shannon limit $S_q^A(\nu) \to H(\nu)$ as $q \to 1$ for every probability distribution $\nu$. -/
theorem tendsto_symmetricQEntropy_one [Fintype X] {ν : X → ℝ} (hν : IsProbDist ν) :
    Tendsto (fun q : ℝ ↦ symmetricQEntropy q ν) (𝓝 1) (𝓝 (finiteShannonEntropy ν)) := by
  -- Step 1: Express `symmetricQEntropy q ν` via `abeEntropy · 1 ν` on `𝓝[≠] 1`.
  have hwithin : ContinuousWithinAt (fun q : ℝ ↦ symmetricQEntropy q ν) {1}ᶜ 1 := by
    rw [ContinuousWithinAt, symmetricQEntropy_one]
    have heq : (fun q : ℝ ↦ symmetricQEntropy q ν) =ᶠ[𝓝[≠] 1]
        fun q : ℝ ↦ (q / (q + 1)) * abeEntropy q 1 ν + (1 / (q + 1)) * abeEntropy q⁻¹ 1 ν := by
      have hpos : Ioo (0 : ℝ) 2 ∈ 𝓝[≠] (1 : ℝ) :=
        nhdsWithin_le_nhds (Ioo_mem_nhds zero_lt_one one_lt_two)
      filter_upwards [hpos, self_mem_nhdsWithin] with q hq hq1
      have hq0 : q ≠ 0 := hq.1.ne'
      have hqm1 : q ≠ -1 := by linarith [hq.1]
      rw [symmetricQEntropy_eq_convex_comb_tsallisEntropy hq0 hq1 hqm1 hν,
        abeEntropy_one_right q hν, abeEntropy_one_right q⁻¹ hν]
    refine Filter.Tendsto.congr' heq.symm ?_
    -- Step 2: Combine the limits of the convex weights and both `abeEntropy · 1 ν` factors.
    have hcoef1 : Tendsto (fun q : ℝ ↦ q / (q + 1)) (𝓝[≠] 1) (𝓝 (1 / 2 : ℝ)) := by
      have hcont : ContinuousAt (fun q : ℝ ↦ q / (q + 1)) 1 :=
        continuousAt_id.div (continuousAt_id.add continuousAt_const) (by norm_num : (1 : ℝ) + 1 ≠ 0)
      simpa [one_add_one_eq_two] using (hcont.continuousWithinAt (s := ({1} : Set ℝ)ᶜ)).tendsto
    have hcoef2 : Tendsto (fun q : ℝ ↦ 1 / (q + 1)) (𝓝[≠] 1) (𝓝 (1 / 2 : ℝ)) := by
      have hcont : ContinuousAt (fun q : ℝ ↦ 1 / (q + 1)) 1 :=
        continuousAt_const.div (continuousAt_id.add continuousAt_const)
          (by norm_num : (1 : ℝ) + 1 ≠ 0)
      simpa [one_add_one_eq_two] using (hcont.continuousWithinAt (s := ({1} : Set ℝ)ᶜ)).tendsto
    have hlim1 : Tendsto (fun q : ℝ ↦ abeEntropy q 1 ν) (𝓝[≠] 1) (𝓝 (finiteShannonEntropy ν)) :=
      (tendsto_abeEntropy_one_right hν).mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun q : ℝ ↦ abeEntropy q⁻¹ 1 ν) (𝓝[≠] 1)
        (𝓝 (finiteShannonEntropy ν)) := by
      have hinv : Tendsto (fun q : ℝ ↦ q⁻¹) (𝓝[≠] (1 : ℝ)) (𝓝 1) := by
        simpa using ((continuousAt_inv₀ one_ne_zero).continuousWithinAt
          (s := ({1} : Set ℝ)ᶜ)).tendsto
      exact (tendsto_abeEntropy_one_right hν).comp hinv
    have hlim := (hcoef1.mul hlim1).add (hcoef2.mul hlim2)
    rw [show (1 / 2 : ℝ) * finiteShannonEntropy ν + (1 / 2 : ℝ) * finiteShannonEntropy ν =
      finiteShannonEntropy ν by ring] at hlim
    exact hlim
  simpa [ContinuousAt, symmetricQEntropy_one] using continuousWithinAt_compl_self.mp hwithin

/-- `symmetricQEntropy · ν` is continuous at $q = 1$ for every probability distribution $\nu$. -/
theorem continuousAt_symmetricQEntropy_one [Fintype X] {ν : X → ℝ} (hν : IsProbDist ν) :
    ContinuousAt (fun q : ℝ ↦ symmetricQEntropy q ν) 1 := by
  rw [ContinuousAt, symmetricQEntropy_one]
  exact tendsto_symmetricQEntropy_one hν

/-! ### Concrete Abe and symmetric $q$-entropy witnesses -/

/-- In the mixed regime $(a, b) = (1/2, 2)$, `![1 / 4, 3 / 4]` has strictly smaller Abe entropy
than uniform. -/
theorem abeEntropy_half_two_nonuniform_fin_two_lt :
    abeEntropy (1 / 2) 2 ![(1 / 4 : ℝ), 3 / 4] <
      abeEntropy (1 / 2) 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  have hν : IsProbDist ![(1 / 4 : ℝ), 3 / 4] :=
    isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
  have hunif : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ := by
    ext _; norm_num
  rw [hunif]
  refine lt_of_le_of_ne
    (abeEntropy_le_uniform (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) hν) ?_
  intro heq
  have h := (abeEntropy_eq_uniform_iff (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) hν).mp
    heq 0
  norm_num at h

/-- Sharpness witness outside the mixed regime: for $(a, b) = (2, 3)$ on `Fin 4`, the
nonuniform distribution `![1 / 2, 1 / 2, 0, 0]` has Abe entropy $1 / 4 > 3 / 16$, strictly
exceeding the uniform value. -/
theorem abeEntropy_two_three_nonuniform_fin_four_gt :
    abeEntropy 2 3 (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) <
      abeEntropy 2 3 ![(1 / 2 : ℝ), 1 / 2, 0, 0] := by
  have hunif : (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) = fun _ : Fin 4 ↦ (Fintype.card (Fin 4) : ℝ)⁻¹ := by
    ext _; norm_num
  rw [hunif, abeEntropy_uniform (by norm_num), abeEntropy_of_ne (by norm_num), Fintype.card_fin,
    Fin.sum_univ_four]
  norm_num [show (4 : ℝ) ^ (-1 : ℝ) = 1 / 4 by norm_num,
    show (4 : ℝ) ^ (-2 : ℝ) = 1 / 16 by norm_num]

/-- For $q = 2 > 0$, `![1 / 4, 3 / 4]` has strictly smaller symmetric Abe entropy than uniform. -/
theorem symmetricQEntropy_two_nonuniform_fin_two_lt :
    symmetricQEntropy 2 ![(1 / 4 : ℝ), 3 / 4] <
      symmetricQEntropy 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  have hν : IsProbDist ![(1 / 4 : ℝ), 3 / 4] :=
    isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
  have hunif : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ := by
    ext _; norm_num
  rw [hunif]
  refine lt_of_le_of_ne (symmetricQEntropy_le_uniform (by norm_num) hν) ?_
  intro heq
  have h := (symmetricQEntropy_eq_uniform_iff (by norm_num) hν).mp heq 0
  norm_num at h

/-- Sharpness witness for $q > 0$ in `symmetricQEntropy_le_uniform`: at $q = -2$,
`![1 / 4, 3 / 4]` has strictly larger symmetric Abe entropy than uniform. -/
theorem symmetricQEntropy_neg_two_nonuniform_fin_two_gt :
    symmetricQEntropy (-2) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) <
      symmetricQEntropy (-2) ![(1 / 4 : ℝ), 3 / 4] := by
  have hunif : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ := by
    ext _; norm_num
  rw [hunif, symmetricQEntropy_uniform (by norm_num) (by norm_num) (by norm_num),
    symmetricQEntropy_def, abeEntropy_of_ne (by norm_num : (-2 : ℝ) ≠ (-2 : ℝ)⁻¹),
    Fintype.card_fin, Nat.cast_two, Fin.sum_univ_two]
  norm_num
  have hsqrt : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hpow12 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * (2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  have hterm2_nonneg : 0 ≤ -(((3 / 4 : ℝ)) ^ (-2 : ℝ) - ((3 / 4 : ℝ)) ^ (-(1 / 2 : ℝ))) /
      (-2 + 1 / 2) := by
    have hle : ((3 / 4 : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ ((3 / 4 : ℝ)) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    exact div_nonneg_of_nonpos (by linarith) (by norm_num)
  norm_num at hterm2_nonneg
  rw [hpow12]
  linarith [hsqrt, hterm2_nonneg]

end PaperLib.InformationTheory

end
