module

public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Probabilistic and Concentration Helpers for Radhakrishnan–Ta-Shma Lower Bounds

Self-contained discrete probability, product-distribution, Rademacher moment, Khintchine,
Paley–Zygmund, KL change-of-measure, and symmetrized Bernoulli square-root inequalities used in
`PaperLib.InformationTheory.Extractor.RTBounds`.

## Main results

* `sum_pi_mul_prod`, `sum_pi_mul_sq_sum`, `sum_pi_cylinder`: exact expectations, variances, and
  cylinder probabilities under finite product `PMF`s on `ι → Bool`.
* `rademacher_moments_finset`, `rademacher_khintchine`: Rademacher 2nd/4th moments (`≤ 3 V²`) and
  the `1 / √3` Khintchine inequality.
* `paley_zygmund_half`: Paley–Zygmund lower tail at threshold `1 / 2`.
* `kl_change_of_measure_lower`, `kl_pi_coin_uniform`: KL change-of-measure lower bound and
  product KL upper bound for `S`-tilted coins.
* `symmetrize_bernoulli_khintchine`, `heavy_light_sqrt_lower`: symmetrization and heavy/light
  square-root lower bound for integer-weighted Bernoulli sums.
* `one_sub_sum_le_dist_of_zero_outside`, `abs_sum_sub_le_dist`, `choose_div_choose_le_exp`,
  `extDist_apply_toReal`: statistical-distance, binomial-ratio, and extractor-degree helpers.
-/

@[expose] public section

namespace PaperLib.InformationTheory.Extractor.RTBounds

open Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

/-- Rademacher sign `{false, true} → {-1, +1}`. -/
def rad (b : Bool) : ℝ := if b then 1 else -1

/-- Bernoulli indicator `{false, true} → {0, 1}`. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

lemma rad_sq (b : Bool) : rad b ^ 2 = 1 := by cases b <;> norm_num [rad]

lemma rad_not (b : Bool) : rad (!b) = -rad b := by cases b <;> norm_num [rad]

lemma ind_nonneg (b : Bool) : 0 ≤ ind b := by cases b <;> norm_num [ind]

lemma ind_sq (b : Bool) : ind b ^ 2 = ind b := by cases b <;> norm_num [ind]

/-- Real-valued probability of a product PMF is the product of coordinate probabilities. -/
lemma pi_toReal {ι : Type*} [Fintype ι] (p : ι → PMF Bool) (x : ι → Bool) :
    ((PMF.pi p) x).toReal = ∏ i, (p i (x i)).toReal := by
  rw [PMF.pi_apply, ENNReal.toReal_prod]

/-- Expectation of a product of coordinate functions under `PMF.pi p`. -/
lemma sum_pi_mul_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → PMF Bool)
    (g : ι → Bool → ℝ) :
    ∑ x : ι → Bool, ((PMF.pi p) x).toReal * ∏ i, g i (x i) =
      ∏ i, ∑ b : Bool, (p i b).toReal * g i b := by
  simp_rw [pi_toReal, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i b => (p i b).toReal * g i b).symm

/-- Expectation of a product of two distinct coordinates under `PMF.pi p`. -/
lemma sum_pi_mul_mul_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → PMF Bool)
    (g₁ g₂ : Bool → ℝ) {i j : ι} (hij : i ≠ j) :
    ∑ x : ι → Bool, ((PMF.pi p) x).toReal * (g₁ (x i) * g₂ (x j)) =
      (∑ b : Bool, (p i b).toReal * g₁ b) * (∑ b : Bool, (p j b).toReal * g₂ b) := by
  let g : ι → Bool → ℝ := fun k b => if k = i then g₁ b else if k = j then g₂ b else 1
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hprod : ∀ x : ι → Bool, ∏ k, g k (x k) = g₁ (x i) * g₂ (x j) := by
    intro x
    rw [← Finset.mul_prod_erase Finset.univ (fun k => g k (x k)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => g k (x k)) hj_mem]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, g k (x k) = 1 :=
      Finset.prod_eq_one fun k hk => by
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [g, hki, hkj]
    rw [hrest, mul_one]; simp [g, hij.symm]
  have hsum_prod : ∏ k, (∑ b : Bool, (p k b).toReal * g k b) =
      (∑ b : Bool, (p i b).toReal * g₁ b) * (∑ b : Bool, (p j b).toReal * g₂ b) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, (∑ b : Bool, (p k b).toReal * g k b) = 1 :=
      Finset.prod_eq_one fun k hk => by
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hg : ∀ b, g k b = 1 := fun b => by simp [g, hki, hkj]
        simp_rw [hg, mul_one]; exact sum_toReal (p k)
    rw [hrest, mul_one]; simp [g, hij.symm]
  simpa only [hprod, hsum_prod] using sum_pi_mul_prod p g

/-- Variance identity for a sum of independent zero-mean coordinate functions under `PMF.pi p`. -/
lemma sum_pi_mul_sq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → PMF Bool)
    (f : ι → Bool → ℝ) (hmean : ∀ i, ∑ b : Bool, (p i b).toReal * f i b = 0) :
    ∑ x : ι → Bool, ((PMF.pi p) x).toReal * (∑ i, f i (x i)) ^ 2 =
      ∑ i, ∑ b : Bool, (p i b).toReal * (f i b) ^ 2 := by
  have hexp : ∀ x : ι → Bool, ((PMF.pi p) x).toReal * (∑ i, f i (x i)) ^ 2 =
      ∑ i, ∑ j, ((PMF.pi p) x).toReal * (f i (x i) * f j (x j)) := fun x => by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · simp_rw [← sq]
    exact sum_pi_mul_eval p i (fun b => (f i b) ^ 2)
  · intro j _ hji
    rw [sum_pi_mul_mul_of_ne p (f i) (f j) hji.symm, hmean i, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Mean of a weighted sum of i.i.d. `coin q` indicators. -/
lemma sum_pi_coin_ind_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (w : ι → ℝ) :
    ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        (∑ i, w i * ind (x i)) = (q : ℝ) * ∑ i, w i := by
  rw [sum_pi_mul_sum (fun _ : ι => PMF.coin q) (fun i b => w i * ind b), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp [PMF.coin_apply_toReal, ind, mul_comm]

/-- Variance of a weighted sum of i.i.d. `coin q` indicators. -/
lemma sum_pi_coin_ind_var {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (w : ι → ℝ) :
    ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        (∑ i, w i * (ind (x i) - (q : ℝ))) ^ 2 =
      (q : ℝ) * (1 - (q : ℝ)) * ∑ i, (w i) ^ 2 := by
  have hmean : ∀ i : ι,
      ∑ b : Bool, (PMF.coin q b).toReal * (w i * (ind b - (q : ℝ))) = 0 := fun i => by
    rw [Fintype.sum_bool]; simp [PMF.coin_apply_toReal, ind]; ring
  rw [sum_pi_mul_sq_sum _ _ hmean, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]; simp [PMF.coin_apply_toReal, ind]; ring

/-- Exact cylinder probability under i.i.d. `coin q` for disjoint sets `A` (all `true`) and
`C` (all `false`). -/
lemma sum_pi_cylinder {ι : Type*} [Fintype ι] [DecidableEq ι] (q : unitInterval)
    (A C : Finset ι) (hdisj : Disjoint A C) :
    ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        (if (∀ i ∈ A, x i = true) ∧ (∀ i ∈ C, x i = false) then (1 : ℝ) else 0) =
      (q : ℝ) ^ A.card * (1 - q : ℝ) ^ C.card := by
  let g : ι → Bool → ℝ := fun i b =>
    if i ∈ A then (if b then 1 else 0) else if i ∈ C then (if b then 0 else 1) else 1
  have hprod : ∀ x : ι → Bool, ∏ i, g i (x i) =
      if (∀ i ∈ A, x i = true) ∧ (∀ i ∈ C, x i = false) then (1 : ℝ) else 0 := fun x => by
    by_cases h : (∀ i ∈ A, x i = true) ∧ (∀ i ∈ C, x i = false)
    · rw [ite_eq_left h]
      refine Finset.prod_eq_one fun i _ => ?_
      by_cases hiA : i ∈ A
      · simp [g, hiA, h.1 i hiA]
      · by_cases hiC : i ∈ C <;> simp [g, hiA, hiC, h.2]
    · rw [ite_eq_right h]
      rcases not_and_or.mp h with hA | hC
      · push Not at hA; obtain ⟨i, hiA, hxi⟩ := hA
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hiA, hxi])
      · push Not at hC; obtain ⟨i, hiC, hxi⟩ := hC
        have hiA : i ∉ A := Finset.disjoint_right.mp hdisj hiC
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hiA, hiC, hxi])
  have hfactor : ∀ i : ι, ∑ b : Bool, (PMF.coin q b).toReal * g i b =
      if i ∈ A then (q : ℝ) else if i ∈ C then 1 - (q : ℝ) else 1 := fun i => by
    rw [Fintype.sum_bool]
    by_cases hiA : i ∈ A
    · simp [g, hiA, PMF.coin_apply_toReal]
    · by_cases hiC : i ∈ C <;> simp [g, hiA, hiC, PMF.coin_apply_toReal]
  calc ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
          (if (∀ i ∈ A, x i = true) ∧ (∀ i ∈ C, x i = false) then (1 : ℝ) else 0)
      = ∏ i, (if i ∈ A then (q : ℝ) else if i ∈ C then 1 - (q : ℝ) else 1) := by
        simp_rw [← hprod, sum_pi_mul_prod, hfactor]
    _ = (q : ℝ) ^ A.card * (1 - q : ℝ) ^ C.card := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ A)]
        have h1 : ∏ x ∈ Finset.univ.filter (· ∈ A),
            (if x ∈ A then (q : ℝ) else if x ∈ C then 1 - (q : ℝ) else 1) = (q : ℝ) ^ A.card := by
          have hfilt : Finset.univ.filter (· ∈ A) = A := by ext; simp
          rw [hfilt, Finset.prod_congr (g := fun _ => (q : ℝ)) rfl fun i hi => by simp [hi],
            Finset.prod_const]
        have h2 : ∏ x ∈ Finset.univ.filter (fun i => ¬i ∈ A),
            (if x ∈ A then (q : ℝ) else if x ∈ C then 1 - (q : ℝ) else 1) =
              (1 - (q : ℝ)) ^ C.card := by
          have hcongr : ∀ x ∈ Finset.univ.filter (fun i => ¬i ∈ A),
              (if x ∈ A then (q : ℝ) else if x ∈ C then 1 - (q : ℝ) else 1) =
                if x ∈ C then 1 - (q : ℝ) else 1 := fun x hx => by
            simp [(Finset.mem_filter.mp hx).2]
          rw [Finset.prod_congr rfl hcongr, Finset.prod_ite, Finset.prod_const_one, mul_one,
            Finset.prod_const]
          congr 2; ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
          exact fun hxC => Finset.disjoint_right.mp hdisj hxC
        rw [h1, h2]

/-- Two applications of Cauchy–Schwarz yield `E[f^2]^3 ≤ E[f]^2 * E[f^4]` for `f ≥ 0`. -/
lemma sum_sq_cube_le_sum_sq_mul_fourth {α : Type*} [Fintype α] (p : PMF α)
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (∑ a, (p a).toReal * f a ^ 2) ^ 3 ≤
      (∑ a, (p a).toReal * f a) ^ 2 * (∑ a, (p a).toReal * f a ^ 4) := by
  have hcs1 : (∑ a, (p a).toReal * f a ^ 2) ^ 2 ≤
      (∑ a, (p a).toReal * f a) * (∑ a, (p a).toReal * f a ^ 3) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun a => Real.sqrt ((p a).toReal * f a)) (fun a => Real.sqrt ((p a).toReal * f a ^ 3))
    have hl : ∀ a, Real.sqrt ((p a).toReal * f a) * Real.sqrt ((p a).toReal * f a ^ 3) =
        (p a).toReal * f a ^ 2 := fun a => by
      have hp := ENNReal.toReal_nonneg (a := p a); have ha := hf a
      rw [← Real.sqrt_mul (by positivity),
        show (p a).toReal * f a * ((p a).toReal * f a ^ 3) = ((p a).toReal * f a ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    simp_rw [hl, Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (hf _)),
      Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (hf _) 3))] at h
    exact h
  have hcs2 : (∑ a, (p a).toReal * f a ^ 3) ^ 2 ≤
      (∑ a, (p a).toReal * f a ^ 2) * (∑ a, (p a).toReal * f a ^ 4) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun a => Real.sqrt ((p a).toReal * f a ^ 2)) (fun a => Real.sqrt ((p a).toReal * f a ^ 4))
    have hl : ∀ a, Real.sqrt ((p a).toReal * f a ^ 2) * Real.sqrt ((p a).toReal * f a ^ 4) =
        (p a).toReal * f a ^ 3 := fun a => by
      have hp := ENNReal.toReal_nonneg (a := p a); have ha := hf a
      rw [← Real.sqrt_mul (by positivity),
        show (p a).toReal * f a ^ 2 * ((p a).toReal * f a ^ 4) =
          ((p a).toReal * f a ^ 3) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    simp_rw [hl, Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (hf _) 2)),
      Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (hf _) 4))] at h
    exact h
  set m1 := ∑ a, (p a).toReal * f a
  set m2 := ∑ a, (p a).toReal * f a ^ 2
  set m3 := ∑ a, (p a).toReal * f a ^ 3
  set m4 := ∑ a, (p a).toReal * f a ^ 4
  have hm2 : 0 ≤ m2 := Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hm4 : 0 ≤ m4 :=
    Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (hf a) 4)
  rcases hm2.eq_or_lt with h0 | hpos
  · rw [← h0, zero_pow (by norm_num)]; positivity
  · have h4 : m2 ^ 4 ≤ m1 ^ 2 * m2 * m4 := by
      calc m2 ^ 4 = (m2 ^ 2) ^ 2 := by ring
        _ ≤ (m1 * m3) ^ 2 := pow_le_pow_left₀ (by positivity) hcs1 2
        _ = m1 ^ 2 * m3 ^ 2 := by ring
        _ ≤ m1 ^ 2 * (m2 * m4) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg m1)
        _ = m1 ^ 2 * m2 * m4 := by ring
    nlinarith

/-- Paley–Zygmund at `θ = 1 / 2`: if `E[W] > 0` and `E[W^2] ≤ 3 * E[W]^2`, then
`Pr[W > E[W] / 2] ≥ 1 / 12`. -/
lemma paley_zygmund_half {α : Type*} [Fintype α] (p : PMF α) (W : α → ℝ)
    (hpos : 0 < ∑ a, (p a).toReal * W a)
    (h4 : ∑ a, (p a).toReal * W a ^ 2 ≤ 3 * (∑ a, (p a).toReal * W a) ^ 2) :
    (1 / 12 : ℝ) ≤
      ∑ a ∈ Finset.univ.filter (fun a => (∑ b, (p b).toReal * W b) / 2 < W a), (p a).toReal := by
  classical
  set E := ∑ a, (p a).toReal * W a
  set G := Finset.univ.filter (fun a => E / 2 < W a)
  have hsplit : E = (∑ a ∈ G, (p a).toReal * W a) + ∑ a ∈ Gᶜ, (p a).toReal * W a := by
    simpa only [E] using (Finset.sum_add_sum_compl G (fun a => (p a).toReal * W a)).symm
  have hGc : ∑ a ∈ Gᶜ, (p a).toReal * W a ≤ E / 2 := by
    calc ∑ a ∈ Gᶜ, (p a).toReal * W a
        ≤ ∑ a ∈ Gᶜ, (p a).toReal * (E / 2) := by
          refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hmem : ¬(E / 2 < W a) := by simpa [G] using Finset.mem_compl.mp ha
          linarith
      _ = (∑ a ∈ Gᶜ, (p a).toReal) * (E / 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (E / 2) := by
          have hle1 : ∑ a ∈ Gᶜ, (p a).toReal ≤ 1 := by
            rw [← sum_toReal p]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ => ENNReal.toReal_nonneg
          exact mul_le_mul_of_nonneg_right hle1 (by linarith)
      _ = E / 2 := one_mul _
  have hG_ge : E / 2 ≤ ∑ a ∈ G, (p a).toReal * W a := by linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq G
    (fun a => Real.sqrt (p a).toReal) (fun a => Real.sqrt (p a).toReal * W a)
  have hl : ∀ a ∈ G, Real.sqrt (p a).toReal * (Real.sqrt (p a).toReal * W a) =
      (p a).toReal * W a := fun a _ => by
    rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have hr : ∀ a ∈ G, (Real.sqrt (p a).toReal * W a) ^ 2 = (p a).toReal * W a ^ 2 := fun a _ => by
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [Finset.sum_congr rfl hl, Finset.sum_congr rfl hr] at hcs
  simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg] at hcs
  have hsub : ∑ a ∈ G, (p a).toReal * W a ^ 2 ≤ 3 * E ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
      fun a _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)).trans h4
  have hsq : (E / 2) ^ 2 ≤ (∑ a ∈ G, (p a).toReal) * (3 * E ^ 2) := by
    calc (E / 2) ^ 2 ≤ (∑ a ∈ G, (p a).toReal * W a) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hG_ge 2
      _ ≤ (∑ a ∈ G, (p a).toReal) * (∑ a ∈ G, (p a).toReal * W a ^ 2) := hcs
      _ ≤ (∑ a ∈ G, (p a).toReal) * (3 * E ^ 2) :=
          mul_le_mul_of_nonneg_left hsub (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have hE2 : 0 < E ^ 2 := sq_pos_of_pos hpos
  nlinarith

/-- Odd Rademacher terms vanish under the uniform distribution via a single bit-flip involution. -/
private lemma sum_uniform_mul_rad_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι) (F : (ι → Bool) → ℝ)
    (hF : ∀ r, F (Function.update r a (!(r a))) = F r) :
    ∑ r : ι → Bool, F r * rad (r a) = 0 := by
  let flip : (ι → Bool) → (ι → Bool) := fun r => Function.update r a (!(r a))
  have hinv : Function.Involutive flip := fun r => by
    ext i
    by_cases hi : i = a
    · subst hi; simp [flip]
    · simp [flip, hi]
  have hsum := Equiv.sum_comp hinv.toPerm (fun r => F r * rad (r a))
  have hneg : ∑ r : ι → Bool, F (flip r) * rad ((flip r) a) =
      -(∑ r : ι → Bool, F r * rad (r a)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [flip, hF r, Function.update_self, rad_not, mul_neg]
  change ∑ r : ι → Bool, F (flip r) * rad ((flip r) a) = _ at hsum
  linarith

/-- Second and fourth moments of a Rademacher sum over a finset `s`, by induction on `s`. -/
lemma rademacher_moments_finset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (s : Finset ι) :
    (∑ r : ι → Bool, ((PMF.uniformOfFintype (ι → Bool)) r).toReal *
        (∑ i ∈ s, w i * rad (r i)) ^ 2 = ∑ i ∈ s, (w i) ^ 2) ∧
    (∑ r : ι → Bool, ((PMF.uniformOfFintype (ι → Bool)) r).toReal *
        (∑ i ∈ s, w i * rad (r i)) ^ 4 ≤ 3 * (∑ i ∈ s, (w i) ^ 2) ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    set c : ℝ := (Fintype.card (ι → Bool) : ℝ)⁻¹
    have hu : ∀ r : ι → Bool, ((PMF.uniformOfFintype (ι → Bool)) r).toReal = c := fun r => by
      simp [c, PMF.uniformOfFintype_apply]
    have hS_inv : ∀ r : ι → Bool,
        ∑ i ∈ s, w i * rad (Function.update r a (!(r a)) i) = ∑ i ∈ s, w i * rad (r i) := fun r =>
      Finset.sum_congr rfl fun i hi => by
        simp [Function.update_of_ne (show i ≠ a from fun h => ha (h ▸ hi))]
    have hodd2 : ∑ r : ι → Bool, (2 * c * w a * (∑ i ∈ s, w i * rad (r i))) * rad (r a) = 0 :=
      sum_uniform_mul_rad_eq_zero a _ fun r => by rw [hS_inv r]
    have hodd4 : ∑ r : ι → Bool,
        (c * (4 * w a * (∑ i ∈ s, w i * rad (r i)) ^ 3 +
          4 * w a ^ 3 * (∑ i ∈ s, w i * rad (r i)))) * rad (r a) = 0 :=
      sum_uniform_mul_rad_eq_zero a _ fun r => by rw [hS_inv r]
    have h2 : ∑ r : ι → Bool, ((PMF.uniformOfFintype (ι → Bool)) r).toReal *
        (∑ i ∈ insert a s, w i * rad (r i)) ^ 2 = ∑ i ∈ insert a s, (w i) ^ 2 := by
      have hexp : ∀ r : ι → Bool, ((PMF.uniformOfFintype (ι → Bool)) r).toReal *
          (∑ i ∈ insert a s, w i * rad (r i)) ^ 2 =
          ((PMF.uniformOfFintype (ι → Bool)) r).toReal * (∑ i ∈ s, w i * rad (r i)) ^ 2 +
          ((PMF.uniformOfFintype (ι → Bool)) r).toReal * (w a) ^ 2 +
          (2 * c * w a * (∑ i ∈ s, w i * rad (r i))) * rad (r a) := fun r => by
        rw [Finset.sum_insert ha, hu r]
        linear_combination c * (w a) ^ 2 * rad_sq (r a)
      simp_rw [hexp, Finset.sum_add_distrib, hodd2, add_zero, ← Finset.sum_mul, sum_toReal,
        one_mul, ih.1, Finset.sum_insert ha, add_comm]
    refine ⟨h2, ?_⟩
    have hexp4 : ∀ r : ι → Bool, ((PMF.uniformOfFintype (ι → Bool)) r).toReal *
        (∑ i ∈ insert a s, w i * rad (r i)) ^ 4 =
        ((PMF.uniformOfFintype (ι → Bool)) r).toReal * (∑ i ∈ s, w i * rad (r i)) ^ 4 +
        6 * (w a) ^ 2 * (((PMF.uniformOfFintype (ι → Bool)) r).toReal *
          (∑ i ∈ s, w i * rad (r i)) ^ 2) +
        ((PMF.uniformOfFintype (ι → Bool)) r).toReal * (w a) ^ 4 +
        (c * (4 * w a * (∑ i ∈ s, w i * rad (r i)) ^ 3 +
          4 * w a ^ 3 * (∑ i ∈ s, w i * rad (r i)))) * rad (r a) := fun r => by
      rw [Finset.sum_insert ha, hu r]
      linear_combination (6 * c * w a ^ 2 * (∑ i ∈ s, w i * rad (r i)) ^ 2 +
        4 * c * w a ^ 3 * (∑ i ∈ s, w i * rad (r i)) * rad (r a) +
        c * w a ^ 4 * (rad (r a) ^ 2 + 1)) * rad_sq (r a)
    simp_rw [hexp4, Finset.sum_add_distrib, hodd4, add_zero, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_toReal, one_mul, ih.1, Finset.sum_insert ha]
    have hnn : 0 ≤ (w a) ^ 4 := by positivity
    nlinarith [ih.2]

/-- **Khintchine inequality** with constant `1 / √3` for Rademacher sums. -/
lemma rademacher_khintchine {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) :
    Real.sqrt (∑ i, (w i) ^ 2) / Real.sqrt 3 ≤
      ∑ r : ι → Bool, ((PMF.uniformOfFintype (ι → Bool)) r).toReal * |∑ i, w i * rad (r i)| := by
  obtain ⟨h2, h4⟩ := rademacher_moments_finset w Finset.univ
  have hcs := sum_sq_cube_le_sum_sq_mul_fourth (PMF.uniformOfFintype (ι → Bool))
    (fun r => |∑ i, w i * rad (r i)|) (fun _ => abs_nonneg _)
  have habs4 : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x => by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  simp_rw [sq_abs, habs4] at hcs
  rw [h2] at hcs
  set V := ∑ i, (w i) ^ 2
  set L := ∑ r : ι → Bool, ((PMF.uniformOfFintype (ι → Bool)) r).toReal * |∑ i, w i * rad (r i)|
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
  have hVle : V ≤ 3 * L ^ 2 := by
    rcases hV.eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · have hcomb : V ^ 3 ≤ L ^ 2 * (3 * V ^ 2) :=
        hcs.trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg L))
      have hV2 : 0 < V ^ 2 := sq_pos_of_pos hpos
      nlinarith
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
  calc Real.sqrt V ≤ Real.sqrt (3 * L ^ 2) := Real.sqrt_le_sqrt hVle
    _ = Real.sqrt 3 * L := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hL]
    _ = L * Real.sqrt 3 := mul_comm _ _

/-- Pointwise Gibbs bound: `q - p ≤ q * log (q / p)` for `q, p > 0`. -/
private lemma gibbs_pointwise {q p : ℝ} (hq : 0 < q) (hp : 0 < p) :
    q - p ≤ q * Real.log (q / p) := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hp hq)
  have h2 : Real.log (q / p) = -Real.log (p / q) := by rw [← Real.log_inv, inv_div]
  rw [h2]
  have h3 := mul_le_mul_of_nonneg_left h1 hq.le
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hq.ne'] at h3
  linarith

/-- Log-sum lower bound on a nonempty event `E`. -/
private lemma kl_event_part {α : Type*} (Q P : PMF α)
    (hQ : ∀ a, 0 < (Q a).toReal) (hP : ∀ a, 0 < (P a).toReal)
    (E : Finset α) (hE : E.Nonempty) :
    (∑ a ∈ E, (Q a).toReal) * Real.log ((∑ a ∈ E, (Q a).toReal) / ∑ a ∈ E, (P a).toReal) ≤
      ∑ a ∈ E, (Q a).toReal * Real.log ((Q a).toReal / (P a).toReal) := by
  set qE := ∑ a ∈ E, (Q a).toReal
  set pE := ∑ a ∈ E, (P a).toReal
  have hqE_pos : 0 < qE := Finset.sum_pos (fun a _ => hQ a) hE
  have hpE_pos : 0 < pE := Finset.sum_pos (fun a _ => hP a) hE
  have hpt : ∀ a ∈ E, (Q a).toReal * Real.log (qE / pE) +
      ((Q a).toReal - (qE / pE) * (P a).toReal) ≤
      (Q a).toReal * Real.log ((Q a).toReal / (P a).toReal) := by
    intro a _
    have haP := hP a; have haQ := hQ a
    have h1 := Real.log_le_sub_one_of_pos (show 0 < ((P a).toReal * qE) / ((Q a).toReal * pE) by
      positivity)
    have hlog : Real.log (((P a).toReal * qE) / ((Q a).toReal * pE)) =
        Real.log (qE / pE) - Real.log ((Q a).toReal / (P a).toReal) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul haP.ne' hqE_pos.ne',
        Real.log_mul haQ.ne' hpE_pos.ne', Real.log_div hqE_pos.ne' hpE_pos.ne',
        Real.log_div haQ.ne' haP.ne']
      ring
    rw [hlog] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 haQ.le
    have hsimp : (Q a).toReal * (((P a).toReal * qE) / ((Q a).toReal * pE) - 1) =
        (qE / pE) * (P a).toReal - (Q a).toReal := by
      field_simp [haQ.ne', hpE_pos.ne']
    linarith
  calc qE * Real.log (qE / pE)
      = ∑ a ∈ E, ((Q a).toReal * Real.log (qE / pE) +
          ((Q a).toReal - (qE / pE) * (P a).toReal)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum]
        change qE * Real.log (qE / pE) = qE * Real.log (qE / pE) + (qE - qE / pE * pE)
        rw [div_mul_cancel₀ _ hpE_pos.ne', sub_self, add_zero]
    _ ≤ ∑ a ∈ E, (Q a).toReal * Real.log ((Q a).toReal / (P a).toReal) := Finset.sum_le_sum hpt

/-- Complement lower bound `-1 ≤ ∑_{a ∈ Eᶜ} q_a * log (q_a / p_a)`. -/
private lemma kl_compl_part {α : Type*} [Fintype α] [DecidableEq α] (Q P : PMF α)
    (hQ : ∀ a, 0 < (Q a).toReal) (hP : ∀ a, 0 < (P a).toReal) (E : Finset α) :
    -1 ≤ ∑ a ∈ Eᶜ, (Q a).toReal * Real.log ((Q a).toReal / (P a).toReal) := by
  have hle1 : ∑ a ∈ Eᶜ, (P a).toReal ≤ 1 := by
    rw [← sum_toReal P]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => ENNReal.toReal_nonneg
  have hnn : 0 ≤ ∑ a ∈ Eᶜ, (Q a).toReal := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  calc (-1 : ℝ) ≤ ∑ a ∈ Eᶜ, (Q a).toReal - ∑ a ∈ Eᶜ, (P a).toReal := by linarith
    _ = ∑ a ∈ Eᶜ, ((Q a).toReal - (P a).toReal) := (Finset.sum_sub_distrib _ _).symm
    _ ≤ ∑ a ∈ Eᶜ, (Q a).toReal * Real.log ((Q a).toReal / (P a).toReal) :=
        Finset.sum_le_sum fun a _ => gibbs_pointwise (hQ a) (hP a)

/-- Change-of-measure lower bound from KL divergence: if `Q(E) ≥ 1 / 2`, then
`P(E) ≥ (1 / 24) * exp (-2 * KL(Q ‖ P))`. -/
lemma kl_change_of_measure_lower {α : Type*} [Fintype α] (Q P : PMF α)
    (hQ : ∀ a, 0 < (Q a).toReal) (hP : ∀ a, 0 < (P a).toReal)
    (E : Finset α) (hQE : (1 / 2 : ℝ) ≤ ∑ a ∈ E, (Q a).toReal) :
    (1 / 24 : ℝ) * Real.exp (-2 * ∑ a, (Q a).toReal * Real.log ((Q a).toReal / (P a).toReal)) ≤
      ∑ a ∈ E, (P a).toReal := by
  classical
  set KL := ∑ a, (Q a).toReal * Real.log ((Q a).toReal / (P a).toReal)
  set qE := ∑ a ∈ E, (Q a).toReal
  set pE := ∑ a ∈ E, (P a).toReal
  have hKL_nn : 0 ≤ KL := by
    calc (0 : ℝ) = ∑ a, ((Q a).toReal - (P a).toReal) := by
          rw [Finset.sum_sub_distrib, sum_toReal, sum_toReal, sub_self]
      _ ≤ KL := Finset.sum_le_sum fun a _ => gibbs_pointwise (hQ a) (hP a)
  by_cases hpE_half : (1 / 2 : ℝ) ≤ pE
  · have hexp : Real.exp (-2 * KL) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · push Not at hpE_half
    have hEne : E.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [qE, hempty] at hQE; linarith
    have hpE_pos : 0 < pE := Finset.sum_pos (fun a _ => hP a) hEne
    have hE_part := kl_event_part Q P hQ hP E hEne
    have hEc_part := kl_compl_part Q P hQ hP E
    have hKL_ge : qE * Real.log (qE / pE) - 1 ≤ KL := by
      have hsplit : KL = (∑ a ∈ E, (Q a).toReal * Real.log ((Q a).toReal / (P a).toReal)) +
          ∑ a ∈ Eᶜ, (Q a).toReal * Real.log ((Q a).toReal / (P a).toReal) :=
        (Finset.sum_add_sum_compl E _).symm
      linarith
    have hlog_ge : Real.log ((1 / 2 : ℝ) / pE) ≤ 2 * KL + 2 := by
      have h1 : (1 : ℝ) < (1 / 2 : ℝ) / pE := (one_lt_div hpE_pos).mpr hpE_half
      have h2 : Real.log ((1 / 2 : ℝ) / pE) ≤ Real.log (qE / pE) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hQE hpE_pos.le)
      have hlog_nn : 0 ≤ Real.log (qE / pE) :=
        Real.log_nonneg (h1.le.trans (div_le_div_of_nonneg_right hQE hpE_pos.le))
      have h3 := mul_le_mul_of_nonneg_right hQE hlog_nn
      linarith
    have hexp_le : (1 / 2 : ℝ) / pE ≤ Real.exp (2 * KL + 2) := by
      rw [← Real.exp_log (div_pos (by norm_num) hpE_pos)]; exact Real.exp_le_exp.mpr hlog_ge
    have hexp2 : Real.exp 2 < 12 := by
      have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        _ < 3 * 3 := mul_lt_mul he he.le (Real.exp_pos 1) (by norm_num)
        _ < 12 := by norm_num
    have hmul : (1 / 2 : ℝ) ≤ pE * (Real.exp 2 * Real.exp (2 * KL)) := by
      rw [div_le_iff₀ hpE_pos, Real.exp_add, mul_comm (Real.exp (2 * KL))] at hexp_le; linarith
    have hle24 : (1 / 2 : ℝ) ≤ pE * (12 * Real.exp (2 * KL)) := hmul.trans (by gcongr)
    have hinv : Real.exp (-2 * KL) = (Real.exp (2 * KL))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hinv, mul_inv_le_iff₀ (Real.exp_pos (2 * KL))]; linarith

/-- KL divergence of a product of `S`-tilted `Bern(1/2 + δ)` coins against uniform is at most
`4 * |S| * δ ^ 2`. -/
lemma kl_pi_coin_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    let q : ι → unitInterval := fun i =>
      ⟨if i ∈ S then 1 / 2 + δ else 1 / 2, by split_ifs <;> constructor <;> linarith⟩
    ∑ r : ι → Bool, ((PMF.pi fun i => PMF.coin (q i)) r).toReal *
        Real.log (((PMF.pi fun i => PMF.coin (q i)) r).toReal /
          ((PMF.uniformOfFintype (ι → Bool)) r).toReal) ≤
      4 * S.card * δ ^ 2 := by
  intro q
  set P := PMF.uniformOfFintype (ι → Bool)
  have hP_eq : P = PMF.pi fun _ : ι => PMF.uniformOfFintype Bool := pi_uniformOfFintype.symm
  have hq_pos : ∀ i b, 0 < (PMF.coin (q i) b).toReal := fun i b => by
    cases b <;> simp only [PMF.coin_apply_toReal, Bool.false_eq_true, ↓reduceIte, q] <;>
      split_ifs <;> linarith
  have hlog_split : ∀ r : ι → Bool,
      Real.log (((PMF.pi fun i => PMF.coin (q i)) r).toReal / (P r).toReal) =
        ∑ i, Real.log ((PMF.coin (q i) (r i)).toReal / (1 / 2 : ℝ)) := fun r => by
    rw [hP_eq, pi_toReal, pi_toReal, ← Finset.prod_div_distrib, Real.log_prod]
    · exact Finset.sum_congr rfl fun i _ => by simp [PMF.uniformOfFintype_apply, one_div]
    · intro i _
      have h1 := hq_pos i (r i)
      have h2 : (0 : ℝ) < ((PMF.uniformOfFintype Bool) (r i)).toReal := by
        simp [PMF.uniformOfFintype_apply]
      exact div_ne_zero h1.ne' h2.ne'
  simp_rw [hlog_split]
  rw [sum_pi_mul_sum (fun i => PMF.coin (q i))
    (fun i b => Real.log ((PMF.coin (q i) b).toReal / (1 / 2 : ℝ)))]
  have hcoord : ∀ i : ι,
      ∑ b : Bool, (PMF.coin (q i) b).toReal *
          Real.log ((PMF.coin (q i) b).toReal / (1 / 2 : ℝ)) ≤
        if i ∈ S then 4 * δ ^ 2 else 0 := fun i => by
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, PMF.coin_apply_toReal, Bool.false_eq_true, q]
      have h1 : (1 / 2 + δ) / (1 / 2 : ℝ) = 1 + 2 * δ := by ring
      have h2 : (1 - (1 / 2 + δ)) / (1 / 2 : ℝ) = 1 - 2 * δ := by ring
      rw [h1, h2]
      have hl1 : Real.log (1 + 2 * δ) ≤ 2 * δ := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 2 * δ by linarith)]
      have hl2 : Real.log (1 - 2 * δ) ≤ -(2 * δ) := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - 2 * δ by linarith)]
      have hm1 := mul_le_mul_of_nonneg_left hl1 (show (0 : ℝ) ≤ 1 / 2 + δ by linarith)
      have hm2 := mul_le_mul_of_nonneg_left hl2 (show (0 : ℝ) ≤ 1 - (1 / 2 + δ) by linarith)
      linarith
    · simp [hi, PMF.coin_apply_toReal, q]; norm_num
  calc ∑ i, ∑ b : Bool, (PMF.coin (q i) b).toReal *
          Real.log ((PMF.coin (q i) b).toReal / (1 / 2 : ℝ))
      ≤ ∑ i, (if i ∈ S then 4 * δ ^ 2 else 0) := Finset.sum_le_sum fun i _ => hcoord i
    _ = 4 * S.card * δ ^ 2 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hfilt : Finset.univ.filter (· ∈ S) = S := by ext; simp
        rw [hfilt]; ring

/-- XOR of two independent `coin q` draws is `coin (2 * q * (1 - q))`. -/
private lemma xor_coin_distrib (q : unitInterval) :
    let q2 : unitInterval := ⟨2 * (q : ℝ) * (1 - (q : ℝ)), by
      have h0 := q.2.1; have h1 := q.2.2; constructor <;> nlinarith⟩
    ∀ c : Bool,
      (∑ a : Bool, ∑ b : Bool,
        if xor a b = c then (PMF.coin q a).toReal * (PMF.coin q b).toReal else 0) =
        (PMF.coin q2 c).toReal := by
  intro q2 c
  cases c <;> simp [PMF.coin_apply_toReal, q2] <;> ring

/-- Fiber probability of coordinatewise `xor` of two independent i.i.d. `coin q` vectors. -/
private lemma pi_xor_fiber_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (z : ι → Bool) :
    let q2 : unitInterval := ⟨2 * (q : ℝ) * (1 - (q : ℝ)), by
      have h0 := q.2.1; have h1 := q.2.2; constructor <;> nlinarith⟩
    (∑ x : ι → Bool, ∑ y : ι → Bool,
      if (fun i => xor (x i) (y i)) = z then
        ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
          ((PMF.pi fun _ : ι => PMF.coin q) y).toReal else 0) =
      ((PMF.pi fun _ : ι => PMF.coin q2) z).toReal := by
  intro q2
  let e : (ι → Bool × Bool) ≃ (ι → Bool) × (ι → Bool) :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [pi_toReal]
  have hprod_eq : ∀ x y : ι → Bool,
      (if (fun i => xor (x i) (y i)) = z then
        ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
          ((PMF.pi fun _ : ι => PMF.coin q) y).toReal else 0) =
      ∏ i, (if xor (x i) (y i) = z i then
        (PMF.coin q (x i)).toReal * (PMF.coin q (y i)).toReal else 0) := fun x y => by
    by_cases h : (fun i => xor (x i) (y i)) = z
    · rw [ite_eq_left h, pi_toReal, pi_toReal, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => (ite_eq_left (congrFun h i)).symm
    · rw [ite_eq_right h]
      have hex : ∃ i, xor (x i) (y i) ≠ z i := by
        by_contra hall; push Not at hall; exact h (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
  simp_rw [hprod_eq]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
  change (∑ f : ι → Bool × Bool, ∏ i, if xor (f i).1 (f i).2 = z i then
    (PMF.coin q (f i).1).toReal * (PMF.coin q (f i).2).toReal else 0) = _
  rw [(Fintype.prod_sum fun i (ab : Bool × Bool) =>
    if xor ab.1 ab.2 = z i then (PMF.coin q ab.1).toReal * (PMF.coin q ab.2).toReal else 0).symm]
  exact Finset.prod_congr rfl fun i _ => by
    rw [Fintype.sum_prod_type]
    exact xor_coin_distrib q (z i)

/-- Pushforward of two independent i.i.d. `coin q` vectors under coordinatewise `xor` is
i.i.d. `coin (2 * q * (1 - q))`. -/
private lemma sum_pi_xor_pushforward {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (F : (ι → Bool) → ℝ) :
    let q2 : unitInterval := ⟨2 * (q : ℝ) * (1 - (q : ℝ)), by
      have h0 := q.2.1; have h1 := q.2.2; constructor <;> nlinarith⟩
    ∑ x : ι → Bool, ∑ y : ι → Bool,
        ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
          ((PMF.pi fun _ : ι => PMF.coin q) y).toReal * F (fun i => xor (x i) (y i)) =
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q2) z).toReal * F z := by
  intro q2
  calc ∑ x : ι → Bool, ∑ y : ι → Bool,
          ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
            ((PMF.pi fun _ : ι => PMF.coin q) y).toReal * F (fun i => xor (x i) (y i))
      = ∑ x : ι → Bool, ∑ y : ι → Bool, ∑ z : ι → Bool,
          (if (fun i => xor (x i) (y i)) = z then
            ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
              ((PMF.pi fun _ : ι => PMF.coin q) y).toReal else 0) * F z :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp
    _ = ∑ x : ι → Bool, ∑ z : ι → Bool, ∑ y : ι → Bool,
          (if (fun i => xor (x i) (y i)) = z then
            ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
              ((PMF.pi fun _ : ι => PMF.coin q) y).toReal else 0) * F z :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ z : ι → Bool, (∑ x : ι → Bool, ∑ y : ι → Bool,
          if (fun i => xor (x i) (y i)) = z then
            ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
              ((PMF.pi fun _ : ι => PMF.coin q) y).toReal else 0) * F z := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => by simp_rw [Finset.sum_mul]
    _ = ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q2) z).toReal * F z :=
        Finset.sum_congr rfl fun z _ => by rw [pi_xor_fiber_mass q z]

/-- Rademacher sign-flip invariance of the paired Bernoulli difference sum. -/
private lemma paired_bernoulli_sign_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (c : ι → ℝ) (r : ι → Bool) :
    let π := PMF.pi fun _ : ι => PMF.coin q
    ∑ x : ι → Bool, ∑ y : ι → Bool,
        (π x).toReal * (π y).toReal * |∑ i, c i * (ind (x i) - ind (y i))| =
      ∑ x : ι → Bool, ∑ y : ι → Bool,
        (π x).toReal * (π y).toReal * |∑ i, (c i * (ind (x i) - ind (y i))) * rad (r i)| := by
  intro π
  let sw : (ι → Bool) × (ι → Bool) → (ι → Bool) × (ι → Bool) := fun p =>
    (fun i => if r i then p.1 i else p.2 i, fun i => if r i then p.2 i else p.1 i)
  have hinv : Function.Involutive sw := fun ⟨x, y⟩ => by
    ext i <;> by_cases hr : r i <;> simp [sw, hr]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Equiv.sum_comp hinv.toPerm]
  refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
  have hprob : (π (sw (x, y)).1).toReal * (π (sw (x, y)).2).toReal =
      (π x).toReal * (π y).toReal := by
    simp only [π, pi_toReal, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hr : r i <;> simp [sw, hr, mul_comm]
  have hsum_eq : ∑ i, c i * (ind ((sw (x, y)).1 i) - ind ((sw (x, y)).2 i)) =
      ∑ i, (c i * (ind (x i) - ind (y i))) * rad (r i) :=
    Finset.sum_congr rfl fun i _ => by
      cases hr : r i
      · simp [sw, hr, rad]; ring
      · simp [sw, hr, rad]
  change (π (sw (x, y)).1).toReal * (π (sw (x, y)).2).toReal *
      |∑ i, c i * (ind ((sw (x, y)).1 i) - ind ((sw (x, y)).2 i))| = _
  rw [hprob, hsum_eq]

/-- Triangle inequality for symmetrizing a paired Bernoulli difference sum. -/
private lemma paired_bernoulli_triangle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (c : ι → ℝ) :
    let π := PMF.pi fun _ : ι => PMF.coin q
    ∑ x : ι → Bool, ∑ y : ι → Bool,
        (π x).toReal * (π y).toReal * |∑ i, c i * (ind (x i) - ind (y i))| ≤
      2 * ∑ x : ι → Bool, (π x).toReal * |∑ i, c i * ind (x i)| := by
  intro π
  have hpt : ∀ x y : ι → Bool, |∑ i, c i * (ind (x i) - ind (y i))| ≤
      |∑ i, c i * ind (x i)| + |∑ i, c i * ind (y i)| := fun x y => by
    have hsub : ∑ i, c i * (ind (x i) - ind (y i)) =
        (∑ i, c i * ind (x i)) - ∑ i, c i * ind (y i) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsub]; exact abs_sub _ _
  calc ∑ x, ∑ y, (π x).toReal * (π y).toReal * |∑ i, c i * (ind (x i) - ind (y i))|
      ≤ ∑ x, ∑ y, (π x).toReal * (π y).toReal *
          (|∑ i, c i * ind (x i)| + |∑ i, c i * ind (y i)|) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hpt x y)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ = 2 * ∑ x, (π x).toReal * |∑ i, c i * ind (x i)| := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        have h1 : ∑ x, ∑ y, (π x).toReal * (π y).toReal * |∑ i, c i * ind (x i)| =
            ∑ x, (π x).toReal * |∑ i, c i * ind (x i)| := Finset.sum_congr rfl fun x _ => by
          have hrw : ∀ y, (π x).toReal * (π y).toReal * |∑ i, c i * ind (x i)| =
              (π y).toReal * ((π x).toReal * |∑ i, c i * ind (x i)|) := fun y => by ring
          simp_rw [hrw, ← Finset.sum_mul, sum_toReal, one_mul]
        have h2 : ∑ x, ∑ y, (π x).toReal * (π y).toReal * |∑ i, c i * ind (y i)| =
            ∑ y, (π y).toReal * |∑ i, c i * ind (y i)| := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_toReal, one_mul]
        rw [h1, h2]; ring

/-- Khintchine lower bound on the paired Bernoulli difference sum. -/
private lemma paired_bernoulli_khintchine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (c : ι → ℝ) :
    let π := PMF.pi fun _ : ι => PMF.coin q
    (1 / Real.sqrt 3) *
        ∑ x : ι → Bool, ∑ y : ι → Bool, (π x).toReal * (π y).toReal *
          Real.sqrt (∑ i, (c i) ^ 2 * ind (xor (x i) (y i))) ≤
      ∑ x : ι → Bool, ∑ y : ι → Bool,
        (π x).toReal * (π y).toReal * |∑ i, c i * (ind (x i) - ind (y i))| := by
  intro π
  have havg : ∑ x, ∑ y, (π x).toReal * (π y).toReal * |∑ i, c i * (ind (x i) - ind (y i))| =
      ∑ x, ∑ y, (π x).toReal * (π y).toReal *
        (∑ r : ι → Bool, ((PMF.uniformOfFintype (ι → Bool)) r).toReal *
          |∑ i, (c i * (ind (x i) - ind (y i))) * rad (r i)|) := by
    calc ∑ x, ∑ y, (π x).toReal * (π y).toReal * |∑ i, c i * (ind (x i) - ind (y i))|
        = ∑ r : ι → Bool, ((PMF.uniformOfFintype (ι → Bool)) r).toReal *
            (∑ x, ∑ y, (π x).toReal * (π y).toReal *
              |∑ i, (c i * (ind (x i) - ind (y i))) * rad (r i)|) := by
          have hcongr : ∑ r : ι → Bool, ((PMF.uniformOfFintype (ι → Bool)) r).toReal *
              (∑ x, ∑ y, (π x).toReal * (π y).toReal *
                |∑ i, (c i * (ind (x i) - ind (y i))) * rad (r i)|) =
              ∑ r : ι → Bool, ((PMF.uniformOfFintype (ι → Bool)) r).toReal *
                (∑ x, ∑ y, (π x).toReal * (π y).toReal *
                  |∑ i, c i * (ind (x i) - ind (y i))|) :=
            Finset.sum_congr rfl fun r _ => by rw [← paired_bernoulli_sign_inv q c r]
          rw [hcongr, ← Finset.sum_mul, sum_toReal, one_mul]
      _ = _ := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun r _ => by ring
  rw [havg, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hsq_eq : ∑ i, (c i * (ind (x i) - ind (y i))) ^ 2 =
      ∑ i, (c i) ^ 2 * ind (xor (x i) (y i)) :=
    Finset.sum_congr rfl fun i _ => by cases x i <;> cases y i <;> simp [ind]
  have hk := rademacher_khintchine (fun i => c i * (ind (x i) - ind (y i)))
  rw [hsq_eq, div_eq_mul_inv, mul_comm, ← one_div] at hk
  have hnn : 0 ≤ (π x).toReal * (π y).toReal :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hmul := mul_le_mul_of_nonneg_left hk hnn
  have hrearr : (1 / Real.sqrt 3) * ((π x).toReal * (π y).toReal *
      Real.sqrt (∑ i, (c i) ^ 2 * ind (xor (x i) (y i)))) =
      (π x).toReal * (π y).toReal *
        ((1 / Real.sqrt 3) * Real.sqrt (∑ i, (c i) ^ 2 * ind (xor (x i) (y i)))) := by ring
  linarith

/-- **Symmetrization + Khintchine** for i.i.d. Bernoulli sums:
`E[|∑ c_i I_i|] ≥ (1 / (2 √3)) E_{B ~ Bern(2q(1-q))}[√(∑ c_i^2 B_i)]`. -/
lemma symmetrize_bernoulli_khintchine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (c : ι → ℝ) :
    let q2 : unitInterval := ⟨2 * (q : ℝ) * (1 - (q : ℝ)), by
      have h0 := q.2.1; have h1 := q.2.2; constructor <;> nlinarith⟩
    (1 / (2 * Real.sqrt 3)) *
        ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q2) z).toReal *
          Real.sqrt (∑ i, (c i) ^ 2 * ind (z i)) ≤
      ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal * |∑ i, c i * ind (x i)| := by
  intro q2
  have htri := paired_bernoulli_triangle q c
  have hkh := paired_bernoulli_khintchine q c
  have hpush := sum_pi_xor_pushforward q (fun z => Real.sqrt (∑ i, (c i) ^ 2 * ind (z i)))
  dsimp only [q2] at hpush ⊢
  rw [← hpush]
  have h12 : (1 / (2 * Real.sqrt 3)) *
      ∑ x, ∑ y, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        ((PMF.pi fun _ : ι => PMF.coin q) y).toReal *
        Real.sqrt (∑ i, (c i) ^ 2 * ind (xor (x i) (y i))) =
      ((1 / Real.sqrt 3) *
        ∑ x, ∑ y, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
          ((PMF.pi fun _ : ι => PMF.coin q) y).toReal *
          Real.sqrt (∑ i, (c i) ^ 2 * ind (xor (x i) (y i)))) / 2 := by ring
  linarith

/-- Bernoulli's inequality `1 - n * q ≤ (1 - q) ^ n` for `q ≤ 1`. -/
private lemma one_sub_mul_le_one_sub_pow {q : ℝ} (hq1 : q ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * q ≤ (1 - q) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : (1 - (k : ℝ) * q) * (1 - q) ≤ (1 - q) ^ k * (1 - q) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg q)]

/-- Hitting probability of a set `H` with `q * |H| ≥ 1 / 2` is at least `1 / 3`. -/
private lemma pi_coin_hit_prob_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (H : Finset ι) (hqH : (1 / 2 : ℝ) ≤ (q : ℝ) * H.card) :
    (1 / 3 : ℝ) ≤ ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
      (if ∃ i ∈ H, z i = true then (1 : ℝ) else 0) := by
  have hcompl : ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
      (if ∀ i ∈ H, z i = false then (1 : ℝ) else 0) = (1 - (q : ℝ)) ^ H.card := by
    simpa only [Finset.notMem_empty, false_imp_iff, implies_true, true_and, Finset.card_empty,
      pow_zero, one_mul] using sum_pi_cylinder q ∅ H (Finset.disjoint_empty_left H)
  have hpow : (1 - (q : ℝ)) ^ H.card ≤ 2 / 3 := by
    have h1 : (1 - (q : ℝ)) ^ H.card ≤ Real.exp (-(1 / 2 : ℝ)) := by
      calc (1 - (q : ℝ)) ^ H.card
          ≤ (Real.exp (-(q : ℝ))) ^ H.card :=
            pow_le_pow_left₀ (sub_nonneg.mpr q.2.2) (by linarith [Real.add_one_le_exp (-(q : ℝ))]) _
        _ = Real.exp (-((q : ℝ) * H.card)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-(1 / 2 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    exact h1.trans h2
  have hpart : ∀ z : ι → Bool,
      (if ∃ i ∈ H, z i = true then (1 : ℝ) else 0) +
        (if ∀ i ∈ H, z i = false then (1 : ℝ) else 0) = 1 := fun z => by
    by_cases h : ∃ i ∈ H, z i = true
    · obtain ⟨i, hi, hzi⟩ := h
      have hna : ¬∀ j ∈ H, z j = false := fun hall => by simpa [hzi] using hall i hi
      rw [ite_eq_left ⟨i, hi, hzi⟩, ite_eq_right hna]; ring
    · have hall : ∀ i ∈ H, z i = false := fun i hi => by
        cases hzi : z i
        · rfl
        · exact absurd ⟨i, hi, hzi⟩ h
      rw [ite_eq_right h, ite_eq_left hall]; ring
  have htot : ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        (if ∃ i ∈ H, z i = true then (1 : ℝ) else 0) +
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        (if ∀ i ∈ H, z i = false then (1 : ℝ) else 0) = 1 := by
    rw [← Finset.sum_add_distrib]; simp_rw [← mul_add, hpart, mul_one, sum_toReal]
  linarith

/-- Heavy-regime dense subcase (`q * |H| ≥ 1 / 2`). -/
private lemma heavy_sqrt_lower_dense {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (d : ι → ℕ)
    (hqH : (1 / 2 : ℝ) ≤ (q : ℝ) *
      (Finset.univ.filter (fun i => Real.sqrt (∑ j, (q : ℝ) * (d j : ℝ)) < (d i : ℝ))).card) :
    (1 / 4 : ℝ) * min (∑ i, (q : ℝ) * (d i : ℝ)) (Real.sqrt (∑ i, (q : ℝ) * (d i : ℝ))) ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        Real.sqrt (∑ i, (d i : ℝ) ^ 2 * ind (z i)) := by
  set s := ∑ i, (q : ℝ) * (d i : ℝ)
  set H := Finset.univ.filter (fun i => Real.sqrt s < (d i : ℝ))
  have hprob_hit := pi_coin_hit_prob_ge q H hqH
  have hpt : ∀ z : ι → Bool,
      Real.sqrt s * (if ∃ i ∈ H, z i = true then (1 : ℝ) else 0) ≤
        Real.sqrt (∑ i, (d i : ℝ) ^ 2 * ind (z i)) := fun z => by
    by_cases h : ∃ i ∈ H, z i = true
    · rw [ite_eq_left h, mul_one]; obtain ⟨i, hiH, hzi⟩ := h
      have hdi : Real.sqrt s < (d i : ℝ) := (Finset.mem_filter.mp hiH).2
      have hle : (d i : ℝ) ^ 2 ≤ ∑ j, (d j : ℝ) ^ 2 * ind (z j) := by
        simpa [ind, hzi] using Finset.single_le_sum (f := fun j => (d j : ℝ) ^ 2 * ind (z j))
          (fun j _ => mul_nonneg (sq_nonneg _) (ind_nonneg _)) (Finset.mem_univ i)
      calc Real.sqrt s ≤ (d i : ℝ) := hdi.le
        _ = Real.sqrt ((d i : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
        _ ≤ Real.sqrt (∑ j, (d j : ℝ) ^ 2 * ind (z j)) := Real.sqrt_le_sqrt hle
    · rw [ite_eq_right h, mul_zero]; exact Real.sqrt_nonneg _
  have hlb : (1 / 3 : ℝ) * Real.sqrt s ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        Real.sqrt (∑ i, (d i : ℝ) ^ 2 * ind (z i)) := by
    calc (1 / 3 : ℝ) * Real.sqrt s
        ≤ (∑ z, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
            (if ∃ i ∈ H, z i = true then (1 : ℝ) else 0)) * Real.sqrt s :=
          mul_le_mul_of_nonneg_right hprob_hit (Real.sqrt_nonneg s)
      _ = ∑ z, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
            (Real.sqrt s * (if ∃ i ∈ H, z i = true then (1 : ℝ) else 0)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) ENNReal.toReal_nonneg
  have hmin : min s (Real.sqrt s) ≤ Real.sqrt s := min_le_right _ _
  linarith [Real.sqrt_nonneg s]

/-- Disjoint single-hit pointwise lower bound for `√(∑ d_j^2 B_j)`. -/
private lemma heavy_sparse_pointwise {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (H : Finset ι) (z : ι → Bool) :
    ∑ i ∈ H, (d i : ℝ) * (if z i = true ∧ ∀ j ∈ H.erase i, z j = false then (1 : ℝ) else 0) ≤
      Real.sqrt (∑ j, (d j : ℝ) ^ 2 * ind (z j)) := by
  by_cases hex : ∃ i ∈ H, z i = true ∧ ∀ j ∈ H.erase i, z j = false
  · obtain ⟨i₀, hi₀H, hzi₀, hrest⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · rw [ite_eq_left ⟨hzi₀, hrest⟩, mul_one]
      have hle : (d i₀ : ℝ) ^ 2 ≤ ∑ j, (d j : ℝ) ^ 2 * ind (z j) := by
        simpa [ind, hzi₀] using Finset.single_le_sum (f := fun j => (d j : ℝ) ^ 2 * ind (z j))
          (fun j _ => mul_nonneg (sq_nonneg _) (ind_nonneg _)) (Finset.mem_univ i₀)
      calc (d i₀ : ℝ) = Real.sqrt ((d i₀ : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
        _ ≤ Real.sqrt (∑ j, (d j : ℝ) ^ 2 * ind (z j)) := Real.sqrt_le_sqrt hle
    · intro j hjH hji₀
      have hzj : z j = false := hrest j (Finset.mem_erase.mpr ⟨hji₀, hjH⟩)
      simp [hzj]
    · intro hni; exact absurd hi₀H hni
  · push Not at hex
    have hzero : ∑ i ∈ H, (d i : ℝ) *
        (if z i = true ∧ ∀ j ∈ H.erase i, z j = false then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun i hiH => by
        have hneg : ¬(z i = true ∧ ∀ j ∈ H.erase i, z j = false) := fun ⟨h1, h2⟩ =>
          hex i hiH h1 |> fun ⟨j, hj, hzj⟩ => hzj (h2 j hj)
        rw [ite_eq_right hneg, mul_zero]
    rw [hzero]; exact Real.sqrt_nonneg _

/-- Heavy-regime sparse subcase (`q * |H| < 1 / 2`). -/
private lemma heavy_sqrt_lower_sparse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (d : ι → ℕ)
    (hH_half : (∑ i, (q : ℝ) * (d i : ℝ)) / 2 ≤
      ∑ i ∈ Finset.univ.filter (fun i => Real.sqrt (∑ j, (q : ℝ) * (d j : ℝ)) < (d i : ℝ)),
        (q : ℝ) * (d i : ℝ))
    (hqH : (q : ℝ) *
      (Finset.univ.filter (fun i => Real.sqrt (∑ j, (q : ℝ) * (d j : ℝ)) < (d i : ℝ))).card <
      1 / 2) :
    (1 / 4 : ℝ) * min (∑ i, (q : ℝ) * (d i : ℝ)) (Real.sqrt (∑ i, (q : ℝ) * (d i : ℝ))) ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        Real.sqrt (∑ i, (d i : ℝ) ^ 2 * ind (z i)) := by
  set s := ∑ i, (q : ℝ) * (d i : ℝ)
  set H := Finset.univ.filter (fun i => Real.sqrt s < (d i : ℝ))
  have hber : (1 / 2 : ℝ) ≤ (1 - (q : ℝ)) ^ (H.card - 1) := by
    have h1 := one_sub_mul_le_one_sub_pow q.2.2 (H.card - 1)
    have h2 : ((H.card - 1 : ℕ) : ℝ) ≤ H.card := by exact_mod_cast Nat.sub_le H.card 1
    nlinarith [q.2.1]
  have hcyl : ∀ i ∈ H,
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
          (if z i = true ∧ ∀ j ∈ H.erase i, z j = false then (1 : ℝ) else 0) =
        (q : ℝ) * (1 - (q : ℝ)) ^ (H.card - 1) := fun i hiH => by
    have hdisj : Disjoint ({i} : Finset ι) (H.erase i) := by simp
    simpa only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one,
      Finset.card_erase_of_mem hiH] using sum_pi_cylinder q {i} (H.erase i) hdisj
  have hlb : (1 / 4 : ℝ) * s ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        Real.sqrt (∑ j, (d j : ℝ) ^ 2 * ind (z j)) := by
    calc (1 / 4 : ℝ) * s
        ≤ (1 / 2 : ℝ) * ∑ i ∈ H, (q : ℝ) * (d i : ℝ) := by linarith
      _ ≤ (1 - (q : ℝ)) ^ (H.card - 1) * ∑ i ∈ H, (q : ℝ) * (d i : ℝ) :=
          mul_le_mul_of_nonneg_right hber
            (Finset.sum_nonneg fun _ _ => mul_nonneg q.2.1 (Nat.cast_nonneg _))
      _ = ∑ i ∈ H, (d i : ℝ) * ((q : ℝ) * (1 - (q : ℝ)) ^ (H.card - 1)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i ∈ H, (d i : ℝ) * ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
            (if z i = true ∧ ∀ j ∈ H.erase i, z j = false then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun i hi => by rw [hcyl i hi]
      _ = ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
            ∑ i ∈ H, (d i : ℝ) *
              (if z i = true ∧ ∀ j ∈ H.erase i, z j = false then (1 : ℝ) else 0) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (heavy_sparse_pointwise d H z) ENNReal.toReal_nonneg
  have hmin : min s (Real.sqrt s) ≤ s := min_le_left _ _
  linarith

/-- Lower bound on the mean of the light-coordinate squared-weight sum. -/
private lemma light_mean_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (d : ι → ℕ) (L : Finset ι) :
    ∑ i ∈ L, (q : ℝ) * (d i : ℝ) ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        (∑ i, (if i ∈ L then (d i : ℝ) ^ 2 else 0) * ind (z i)) := by
  let w : ι → ℝ := fun i => if i ∈ L then (d i : ℝ) ^ 2 else 0
  rw [sum_pi_coin_ind_mean q w, Finset.mul_sum]
  have h1 : ∑ i ∈ L, (q : ℝ) * (d i : ℝ) ≤ ∑ i ∈ L, (q : ℝ) * (d i : ℝ) ^ 2 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by simpa [sq] using (Nat.cast_le (α := ℝ)).mpr (Nat.le_mul_self (d i))) q.2.1
  have h2 : ∑ i ∈ L, (q : ℝ) * (d i : ℝ) ^ 2 = ∑ i, (q : ℝ) * w i := by
    have : ∀ i, (q : ℝ) * w i = if i ∈ L then (q : ℝ) * (d i : ℝ) ^ 2 else 0 := fun i => by
      dsimp [w]; split_ifs <;> ring
    simp_rw [this, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1; ext i; simp
  linarith

/-- Second-moment upper bound `E[W_L^2] ≤ 3 * E[W_L]^2` for the light-coordinate sum. -/
private lemma light_second_moment_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (d : ι → ℕ)
    (hs_pos : 0 < ∑ i, (q : ℝ) * (d i : ℝ))
    (hL_half : (∑ i, (q : ℝ) * (d i : ℝ)) / 2 ≤
      ∑ i ∈ Finset.univ.filter (fun i => (d i : ℝ) ≤ Real.sqrt (∑ j, (q : ℝ) * (d j : ℝ))),
        (q : ℝ) * (d i : ℝ)) :
    let s := ∑ i, (q : ℝ) * (d i : ℝ)
    let L := Finset.univ.filter (fun i => (d i : ℝ) ≤ Real.sqrt s)
    let W : (ι → Bool) → ℝ := fun z => ∑ i, (if i ∈ L then (d i : ℝ) ^ 2 else 0) * ind (z i)
    let μ := PMF.pi fun _ : ι => PMF.coin q
    s / 2 ≤ (∑ z, (μ z).toReal * W z) ∧
      ∑ z, (μ z).toReal * (W z) ^ 2 ≤ 3 * (∑ z, (μ z).toReal * W z) ^ 2 := by
  intro s L W μ
  let w : ι → ℝ := fun i => if i ∈ L then (d i : ℝ) ^ 2 else 0
  have hE_eq : ∑ z, (μ z).toReal * W z = (q : ℝ) * ∑ i, w i := sum_pi_coin_ind_mean q w
  have hE_ge : s / 2 ≤ ∑ z, (μ z).toReal * W z := hL_half.trans (light_mean_ge q d L)
  refine ⟨hE_ge, ?_⟩
  set E := ∑ z, (μ z).toReal * W z
  have hE_pos : 0 < E := by linarith
  have hVar : ∑ z, (μ z).toReal * (W z - E) ^ 2 = (q : ℝ) * (1 - (q : ℝ)) * ∑ i, (w i) ^ 2 := by
    have hdiff : ∀ z, W z - E = ∑ i, w i * (ind (z i) - (q : ℝ)) := fun z => by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hE_eq]; dsimp [E, W]; ring
    simp_rw [hdiff]; exact sum_pi_coin_ind_var q w
  have hVar_le : ∑ z, (μ z).toReal * (W z - E) ^ 2 ≤ 2 * E ^ 2 := by
    rw [hVar]
    have hw2 : ∀ i, (w i) ^ 2 ≤ s * w i := fun i => by
      dsimp [w]
      by_cases hi : i ∈ L
      · simp only [hi, ↓reduceIte]
        have hdi2 : (d i : ℝ) ^ 2 ≤ s :=
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (Finset.mem_filter.mp hi).2 2).trans_eq
            (Real.sq_sqrt hs_pos.le)
        nlinarith [sq_nonneg (d i : ℝ)]
      · simp [hi]
    have hsum_w2 : (q : ℝ) * ∑ i, (w i) ^ 2 ≤ s * E := by
      rw [hE_eq]
      calc (q : ℝ) * ∑ i, (w i) ^ 2 ≤ (q : ℝ) * ∑ i, s * w i :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hw2 i) q.2.1
        _ = s * ((q : ℝ) * ∑ i, w i) := by rw [← Finset.mul_sum]; ring
    have hnn : 0 ≤ (q : ℝ) * ∑ i, (w i) ^ 2 :=
      mul_nonneg q.2.1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc (q : ℝ) * (1 - (q : ℝ)) * ∑ i, (w i) ^ 2
        = (1 - (q : ℝ)) * ((q : ℝ) * ∑ i, (w i) ^ 2) := by ring
      _ ≤ 1 * ((q : ℝ) * ∑ i, (w i) ^ 2) := mul_le_mul_of_nonneg_right (by linarith [q.2.1]) hnn
      _ ≤ s * E := by linarith
      _ ≤ (2 * E) * E := mul_le_mul_of_nonneg_right (by linarith) hE_pos.le
      _ = 2 * E ^ 2 := by ring
  have hexp : ∑ z, (μ z).toReal * (W z - E) ^ 2 = (∑ z, (μ z).toReal * (W z) ^ 2) - E ^ 2 := by
    have hpt : ∀ z, (μ z).toReal * (W z - E) ^ 2 =
        (μ z).toReal * (W z) ^ 2 - 2 * E * ((μ z).toReal * W z) + (μ z).toReal * E ^ 2 :=
      fun z => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, sum_toReal, one_mul]
    change _ - 2 * E * E + E ^ 2 = _; ring
  linarith

/-- Light-regime lower bound: if `L = {i | d i ≤ √s}` carries at least `s / 2`, then
`E[√(∑ d_i^2 B_i)] ≥ (1 / 4) * min s (√s)`. -/
private lemma light_sqrt_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (d : ι → ℕ)
    (hs_pos : 0 < ∑ i, (q : ℝ) * (d i : ℝ))
    (hL_half : (∑ i, (q : ℝ) * (d i : ℝ)) / 2 ≤
      ∑ i ∈ Finset.univ.filter (fun i => (d i : ℝ) ≤ Real.sqrt (∑ j, (q : ℝ) * (d j : ℝ))),
        (q : ℝ) * (d i : ℝ)) :
    (1 / 4 : ℝ) * min (∑ i, (q : ℝ) * (d i : ℝ)) (Real.sqrt (∑ i, (q : ℝ) * (d i : ℝ))) ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        Real.sqrt (∑ i, (d i : ℝ) ^ 2 * ind (z i)) := by
  set s := ∑ i, (q : ℝ) * (d i : ℝ)
  set L := Finset.univ.filter (fun i => (d i : ℝ) ≤ Real.sqrt s)
  set μ := PMF.pi fun _ : ι => PMF.coin q
  let W : (ι → Bool) → ℝ := fun z => ∑ i, (if i ∈ L then (d i : ℝ) ^ 2 else 0) * ind (z i)
  have hW_nn : ∀ z, 0 ≤ W z := fun z =>
    Finset.sum_nonneg fun i _ => mul_nonneg (by split_ifs <;> positivity) (ind_nonneg _)
  obtain ⟨hE_ge, hE2_le⟩ := light_second_moment_le q d hs_pos hL_half
  set E := ∑ z, (μ z).toReal * W z
  have hE_pos : 0 < E := by linarith
  have hcs := sum_sq_cube_le_sum_sq_mul_fourth μ (fun z => Real.sqrt (W z))
    (fun z => Real.sqrt_nonneg _)
  have h4eq : ∀ z, Real.sqrt (W z) ^ 4 = (W z) ^ 2 := fun z => by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (hW_nn z)]
  simp_rw [Real.sq_sqrt (hW_nn _), h4eq] at hcs
  set A := ∑ z, (μ z).toReal * Real.sqrt (W z)
  have hA_nn : 0 ≤ A :=
    Finset.sum_nonneg fun z _ => mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
  have hA2 : E ≤ 3 * A ^ 2 := by
    have hcomb : E ^ 3 ≤ A ^ 2 * (3 * E ^ 2) :=
      hcs.trans (mul_le_mul_of_nonneg_left hE2_le (sq_nonneg A))
    have hE2_pos : 0 < E ^ 2 := sq_pos_of_pos hE_pos
    nlinarith
  have hA_ge : (1 / 4 : ℝ) * Real.sqrt s ≤ A := by
    have hsq : ((1 / 4 : ℝ) * Real.sqrt s) ^ 2 ≤ A ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hs_pos.le]; linarith
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hA_nn] at h1
  have hmono : A ≤ ∑ z, (μ z).toReal * Real.sqrt (∑ i, (d i : ℝ) ^ 2 * ind (z i)) := by
    refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    split_ifs
    · exact le_rfl
    · simp only [zero_mul]; exact mul_nonneg (sq_nonneg _) (ind_nonneg _)
  have hmin : min s (Real.sqrt s) ≤ Real.sqrt s := min_le_right _ _
  linarith [Real.sqrt_nonneg s]

/-- **Heavy/light square-root lower bound** for integer-weighted i.i.d. Bernoulli sums:
`E[√(∑ d_i^2 B_i)] ≥ (1 / 4) * min s (√s)` where `s = ∑ q * d_i`. -/
lemma heavy_light_sqrt_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (d : ι → ℕ) :
    (1 / 4 : ℝ) * min (∑ i, (q : ℝ) * (d i : ℝ)) (Real.sqrt (∑ i, (q : ℝ) * (d i : ℝ))) ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        Real.sqrt (∑ i, (d i : ℝ) ^ 2 * ind (z i)) := by
  set s := ∑ i, (q : ℝ) * (d i : ℝ)
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun i _ => mul_nonneg q.2.1 (Nat.cast_nonneg _)
  rcases hs_nn.eq_or_lt with h0 | hs_pos
  · rw [← h0, Real.sqrt_zero, min_self, mul_zero]
    exact Finset.sum_nonneg fun z _ => mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
  · have hsplit :
        (∑ i ∈ Finset.univ.filter (fun i => Real.sqrt s < (d i : ℝ)), (q : ℝ) * (d i : ℝ)) +
        (∑ i ∈ Finset.univ.filter (fun i => (d i : ℝ) ≤ Real.sqrt s), (q : ℝ) * (d i : ℝ)) = s := by
      have hnot : Finset.univ.filter (fun i => (d i : ℝ) ≤ Real.sqrt s) =
          Finset.univ.filter (fun i => ¬(Real.sqrt s < (d i : ℝ))) := by
        ext i; simp [not_lt]
      rw [hnot, Finset.sum_filter_add_sum_filter_not]
    by_cases hH : s / 2 ≤
        ∑ i ∈ Finset.univ.filter (fun i => Real.sqrt s < (d i : ℝ)), (q : ℝ) * (d i : ℝ)
    · by_cases hqH : (1 / 2 : ℝ) ≤ (q : ℝ) *
          (Finset.univ.filter (fun i => Real.sqrt s < (d i : ℝ))).card
      · exact heavy_sqrt_lower_dense q d hqH
      · push Not at hqH; exact heavy_sqrt_lower_sparse q d hH hqH
    · exact light_sqrt_lower q d hs_pos (by linarith)

section DistanceAndCombinatorics

variable {Input Seed Output : Type*}

/-- If `p` puts zero mass outside `S`, then `1 - q(S) ≤ dist p q`. -/
lemma one_sub_sum_le_dist_of_zero_outside [Fintype Output]
    (p q : PMF Output) (S : Finset Output) (hzero : ∀ y ∉ S, (p y).toReal = 0) :
    1 - ∑ y ∈ S, (q y).toReal ≤ dist p q := by
  classical
  have hpS : ∑ y ∈ S, (p y).toReal = 1 := by
    rw [← sum_toReal p]
    exact Finset.sum_subset (Finset.subset_univ S) fun y _ hy => hzero y hy
  have hS : 1 - ∑ y ∈ S, (q y).toReal ≤ ∑ y ∈ S, |(p y).toReal - (q y).toReal| := by
    calc 1 - ∑ y ∈ S, (q y).toReal
        = ∑ y ∈ S, ((p y).toReal - (q y).toReal) := by rw [Finset.sum_sub_distrib, hpS]
      _ ≤ ∑ y ∈ S, |(p y).toReal - (q y).toReal| := Finset.sum_le_sum fun _ _ => le_abs_self _
  have hSc : 1 - ∑ y ∈ S, (q y).toReal = ∑ y ∈ Sᶜ, |(p y).toReal - (q y).toReal| := by
    have hq_split : ∑ y ∈ S, (q y).toReal + ∑ y ∈ Sᶜ, (q y).toReal = 1 := by
      rw [Finset.sum_add_sum_compl, sum_toReal]
    have hcongr : ∑ y ∈ Sᶜ, |(p y).toReal - (q y).toReal| = ∑ y ∈ Sᶜ, (q y).toReal := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [hzero y (Finset.mem_compl.mp hy), zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
    linarith
  have hdist : 2 * dist p q =
      ∑ y ∈ S, |(p y).toReal - (q y).toReal| + ∑ y ∈ Sᶜ, |(p y).toReal - (q y).toReal| := by
    rw [dist_eq, Finset.sum_add_sum_compl]; ring
  linarith

/-- For any event `T`, the probability gap `|p(T) - q(T)|` is at most `dist p q`. -/
lemma abs_sum_sub_le_dist [Fintype Output] (p q : PMF Output) (T : Finset Output) :
    |∑ y ∈ T, ((p y).toReal - (q y).toReal)| ≤ dist p q := by
  classical
  have hzero : ∑ y ∈ T, ((p y).toReal - (q y).toReal) +
      ∑ y ∈ Tᶜ, ((p y).toReal - (q y).toReal) = 0 := by
    rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib, sum_toReal, sum_toReal, sub_self]
  have h1 : |∑ y ∈ T, ((p y).toReal - (q y).toReal)| ≤
      ∑ y ∈ T, |(p y).toReal - (q y).toReal| := Finset.abs_sum_le_sum_abs _ _
  have h2 : |∑ y ∈ T, ((p y).toReal - (q y).toReal)| ≤
      ∑ y ∈ Tᶜ, |(p y).toReal - (q y).toReal| := by
    have hneg : ∑ y ∈ Tᶜ, ((p y).toReal - (q y).toReal) =
        -(∑ y ∈ T, ((p y).toReal - (q y).toReal)) := by linarith
    have habs := Finset.abs_sum_le_sum_abs (fun y => (p y).toReal - (q y).toReal) Tᶜ
    rw [hneg, abs_neg] at habs
    exact habs
  have hdist : 2 * dist p q =
      ∑ y ∈ T, |(p y).toReal - (q y).toReal| + ∑ y ∈ Tᶜ, |(p y).toReal - (q y).toReal| := by
    rw [dist_eq, Finset.sum_add_sum_compl]; ring
  linarith

/-- Small-regime (`4 * (D + t) ≤ 3 * M`) exponential bound for `C(M, t) / C(M - D, t)`. -/
private theorem choose_div_choose_le_exp_small {M D t : ℕ} (ht : 1 ≤ t)
    (hsmall : 4 * (D + t) ≤ 3 * M) :
    (Nat.choose M t : ℝ) / (Nat.choose (M - D) t : ℝ) ≤
      Real.exp (4 * (D : ℝ) * t / M) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have htfac_pos : (0 : ℝ) < Nat.factorial t := by exact_mod_cast Nat.factorial_pos t
  have h1 : (Nat.factorial t : ℝ) * Nat.choose M t = ∏ i ∈ Finset.range t, (M - i : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i hi => Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)
  have h2 : (Nat.factorial t : ℝ) * Nat.choose (M - D) t =
      ∏ i ∈ Finset.range t, (M - D - i : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [Nat.cast_sub (by omega : i ≤ M - D), Nat.cast_sub (by omega : D ≤ M)]
  have hratio : (Nat.choose M t : ℝ) / (Nat.choose (M - D) t : ℝ) =
      ∏ i ∈ Finset.range t, ((M - i : ℝ) / (M - D - i : ℝ)) := by
    rw [Finset.prod_div_distrib, ← h1, ← h2]
    exact (mul_div_mul_left _ _ htfac_pos.ne').symm
  rw [hratio]
  have hterm : ∀ i ∈ Finset.range t,
      (M - i : ℝ) / (M - D - i : ℝ) ≤ Real.exp (4 * (D : ℝ) / M) := by
    intro i hi
    have hi' : i < t := Finset.mem_range.mp hi
    have hden_ge : (M : ℝ) / 4 ≤ (M : ℝ) - D - i := by
      have hcast : (4 * (D + i) : ℝ) ≤ 3 * M := by exact_mod_cast (by omega : 4 * (D + i) ≤ 3 * M)
      linarith
    have hden_pos : 0 < (M : ℝ) - D - i := by linarith
    have hsplit : (M - i : ℝ) / (M - D - i : ℝ) = 1 + (D : ℝ) / (M - D - i : ℝ) := by
      field_simp [hden_pos.ne']; ring
    rw [hsplit]
    have hfrac : (D : ℝ) / (M - D - i : ℝ) ≤ 4 * (D : ℝ) / M := by
      calc (D : ℝ) / (M - D - i : ℝ)
          ≤ (D : ℝ) / (M / 4) := by gcongr
        _ = 4 * (D : ℝ) / M := by ring
    linarith [Real.add_one_le_exp (4 * (D : ℝ) / M)]
  calc ∏ i ∈ Finset.range t, ((M - i : ℝ) / (M - D - i : ℝ))
      ≤ ∏ _i ∈ Finset.range t, Real.exp (4 * (D : ℝ) / M) := by
        refine Finset.prod_le_prod₀ (fun i hi => ?_) hterm
        have hi' : i < t := Finset.mem_range.mp hi
        have hnum : (0 : ℝ) ≤ (M : ℝ) - i := by
          have : (i : ℝ) ≤ M := by exact_mod_cast (by omega : i ≤ M)
          linarith
        have hden : (0 : ℝ) ≤ (M : ℝ) - D - i := by
          have : (D + i : ℝ) ≤ M := by exact_mod_cast (by omega : D + i ≤ M)
          linarith
        exact div_nonneg hnum hden
    _ = Real.exp (4 * (D : ℝ) * t / M) := by
        rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]; congr 1; ring

/-- Ratio of binomial coefficients bounded exponentially under `2 * D ≤ M` and `2 * t ≤ M`. -/
lemma choose_div_choose_le_exp {M D t : ℕ} (ht : 1 ≤ t) (hDM : 2 * D ≤ M) (htM : 2 * t ≤ M) :
    (Nat.choose M t : ℝ) / (Nat.choose (M - D) t : ℝ) ≤
      Real.exp (16 * (D : ℝ) * t / M) := by
  have hMposR : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  by_cases hsmall : 4 * (D + t) ≤ 3 * M
  · refine (choose_div_choose_le_exp_small ht hsmall).trans (Real.exp_le_exp.mpr ?_)
    have hnn : (0 : ℝ) ≤ (D : ℝ) * t / M := by positivity
    have h4 : 4 * (D : ℝ) * t / M = 4 * ((D : ℝ) * t / M) := by ring
    have h16 : 16 * (D : ℝ) * t / M = 16 * ((D : ℝ) * t / M) := by ring
    linarith
  · have hM2_lt : (M : ℝ) ≤ 16 * (D : ℝ) * t / M := by
      have h1 : (M : ℝ) ≤ 4 * t := by exact_mod_cast (by omega : M ≤ 4 * t)
      have h2 : (M : ℝ) ≤ 4 * D := by exact_mod_cast (by omega : M ≤ 4 * D)
      rw [le_div_iff₀ hMposR]; nlinarith
    have hden_ge1 : (1 : ℝ) ≤ Nat.choose (M - D) t := by
      exact_mod_cast Nat.choose_pos (by omega : t ≤ M - D)
    have hch_le : (Nat.choose M t : ℝ) ≤ (2 : ℝ) ^ M := by
      exact_mod_cast Nat.choose_le_two_pow M t
    have h2_le_exp : (2 : ℝ) ^ M ≤ Real.exp M := by
      calc (2 : ℝ) ^ M ≤ (Real.exp 1) ^ M :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) M
        _ = Real.exp M := by rw [← Real.exp_nat_mul, mul_one]
    calc (Nat.choose M t : ℝ) / (Nat.choose (M - D) t : ℝ)
        ≤ (Nat.choose M t : ℝ) / 1 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge1
      _ = Nat.choose M t := div_one _
      _ ≤ (2 : ℝ) ^ M := hch_le
      _ ≤ Real.exp M := h2_le_exp
      _ ≤ Real.exp (16 * (D : ℝ) * t / M) := Real.exp_le_exp.mpr hM2_lt

/-- Seed multiplicity `d_{x,y} = |{s | ext x s = y}|`. -/
def extDeg [Fintype Seed] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) (y : Output) : ℕ :=
  (Finset.univ.filter fun s => ext x s = y).card

/-- Output probability `p_x(y) = d_{x,y} / |Seed|` from fixed input `x` and uniform seed. -/
noncomputable def extProb [Fintype Seed] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) (y : Output) : ℝ :=
  (extDeg ext x y : ℝ) / Fintype.card Seed

/-- Centered output bias `v_x(y) = p_x(y) - 1 / |Output|`. -/
noncomputable def extBias [Fintype Seed] [Fintype Output] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) (y : Output) : ℝ :=
  extProb ext x y - (Fintype.card Output : ℝ)⁻¹

/-- Rademacher test score `Z_x(r) = ∑_y (p_x(y) - 1/M) * rad (r y)`. -/
noncomputable def radTest [Fintype Seed] [Fintype Output] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) (r : Output → Bool) : ℝ :=
  ∑ y, extBias ext x y * rad (r y)

private lemma extProb_eq_map_toReal [Fintype Seed] [Nonempty Seed] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) (y : Output) :
    (((PMF.uniformOfFintype Seed).map fun s => ext x s) y).toReal = extProb ext x y := by
  rw [map_apply_toReal]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, extProb, extDeg, div_eq_mul_inv]
  congr 3; ext s; simp [eq_comm]

/-- Sum of seed multiplicities over all outputs equals `|Seed|`. -/
lemma sum_extDeg [Fintype Seed] [Fintype Output] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) :
    ∑ y : Output, extDeg ext x y = Fintype.card Seed := by
  have h := Finset.card_eq_sum_card_fiberwise (f := ext x) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  simpa [extDeg] using h.symm

/-- Output probabilities from a fixed input sum to `1`. -/
lemma sum_extProb [Fintype Seed] [Nonempty Seed] [Fintype Output] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) :
    ∑ y : Output, extProb ext x y = 1 := by
  simp only [extProb, ← Finset.sum_div, ← Nat.cast_sum, sum_extDeg]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Output probabilities from a fixed input `x` sum to `1` over its image. -/
lemma sum_extProb_image [Fintype Seed] [Nonempty Seed] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) :
    ∑ y ∈ Finset.univ.image (ext x), extProb ext x y = 1 := by
  have hdeg : ∑ y ∈ Finset.univ.image (ext x), extDeg ext x y = Fintype.card Seed := by
    have h := Finset.card_eq_sum_card_fiberwise (f := ext x) (s := Finset.univ)
      (t := Finset.univ.image (ext x)) (fun s _ => Finset.mem_image_of_mem _ (Finset.mem_univ s))
    simpa [extDeg] using h.symm
  simp only [extProb, ← Finset.sum_div, ← Nat.cast_sum, hdeg]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Real-valued output probability under the uniform distribution on a nonempty finset `A`. -/
lemma extDist_apply_toReal [Fintype Seed] [Nonempty Seed]
    [DecidableEq Output] (ext : Input → Seed → Output) (A : Finset Input) (hA : A.Nonempty)
    (y : Output) :
    (((PMF.uniformOfFinset A hA).bind fun x =>
      (PMF.uniformOfFintype Seed).map fun s => ext x s) y).toReal =
      (A.card : ℝ)⁻¹ * ∑ x ∈ A, extProb ext x y := by
  classical
  rw [bind_apply_toReal_tsum, tsum_eq_sum (s := A)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [PMF.uniformOfFinset_apply, ite_eq_left hx, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      extProb_eq_map_toReal]
  · intro x hx
    rw [PMF.uniformOfFinset_apply, ite_eq_right hx, ENNReal.toReal_zero, zero_mul]

/-- Real-valued output probability under the uniform input distribution. -/
lemma uniform_output_toReal_eq [Fintype Input] [Nonempty Input]
    [Fintype Seed] [Nonempty Seed] [DecidableEq Output]
    (ext : Input → Seed → Output) (y : Output) :
    (((PMF.uniformOfFintype Input).bind fun x =>
      (PMF.uniformOfFintype Seed).map fun s => ext x s) y).toReal =
      ((Fintype.card Input : ℝ) * Fintype.card Seed)⁻¹ * ∑ x : Input, (extDeg ext x y : ℝ) := by
  have h1 := extDist_apply_toReal ext (Finset.univ : Finset Input) Finset.univ_nonempty y
  have h2 : PMF.uniformOfFinset (Finset.univ : Finset Input) Finset.univ_nonempty =
      PMF.uniformOfFintype Input := rfl
  rw [h2] at h1
  rw [h1, Finset.card_univ]
  simp only [extProb, div_eq_mul_inv, mul_inv, ← Finset.sum_mul]
  ring

/-- Centered output count `Z'_y(I) = ∑_x (d_{x,y} - D / M) * I_x` for a subset indicator `I`. -/
noncomputable def subsetDev [Fintype Input] [Fintype Seed] [Fintype Output]
    [DecidableEq Output] (ext : Input → Seed → Output) (y : Output) (I : Input → Bool) : ℝ :=
  ∑ x : Input, ((extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output) * ind (I x)

/-- Rewrite `subsetDev` as a sum over the selected subset `A = {x | I x = true}`. -/
lemma subsetDev_eq_sum_filter [Fintype Input] [Fintype Seed] [Fintype Output]
    [DecidableEq Output] (ext : Input → Seed → Output) (y : Output) (I : Input → Bool) :
    subsetDev ext y I = ∑ x ∈ Finset.univ.filter (fun x : Input => I x = true),
      ((extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output) := by
  rw [subsetDev]
  have hpt : ∀ x : Input,
      ((extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output) * ind (I x) =
      if I x = true then
        (extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output else 0 := fun x => by
    cases I x <;> simp [ind]
  simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- Triangle-inequality upper bound `∑_y |Z'_y(I)| ≤ 2 * D * |A|` for any subset indicator `I`. -/
lemma sum_abs_subsetDev_le_trivial [Fintype Input] [Fintype Seed] [Fintype Output]
    [Nonempty Output] [DecidableEq Output] (ext : Input → Seed → Output) (I : Input → Bool) :
    ∑ y : Output, |subsetDev ext y I| ≤
      2 * (Fintype.card Seed : ℝ) * (Finset.univ.filter fun x : Input => I x = true).card := by
  set A := Finset.univ.filter fun x : Input => I x = true
  have h1 : ∀ y : Output, |subsetDev ext y I| ≤
      ∑ x ∈ A, ((extDeg ext x y : ℝ) + (Fintype.card Seed : ℝ) / Fintype.card Output) := by
    intro y; rw [subsetDev_eq_sum_filter]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    have hnn1 : (0 : ℝ) ≤ extDeg ext x y := Nat.cast_nonneg _
    have hnn2 : (0 : ℝ) ≤ (Fintype.card Seed : ℝ) / Fintype.card Output := by positivity
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2])
  calc ∑ y : Output, |subsetDev ext y I|
      ≤ ∑ y : Output, ∑ x ∈ A,
          ((extDeg ext x y : ℝ) + (Fintype.card Seed : ℝ) / Fintype.card Output) :=
        Finset.sum_le_sum fun y _ => h1 y
    _ = ∑ x ∈ A, ((∑ y : Output, (extDeg ext x y : ℝ)) +
          ∑ _y : Output, (Fintype.card Seed : ℝ) / Fintype.card Output) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => Finset.sum_add_distrib
    _ = 2 * (Fintype.card Seed : ℝ) * A.card := by
        have hM0 : (Fintype.card Output : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have hrow : ∀ x ∈ A, (∑ y : Output, (extDeg ext x y : ℝ)) +
            ∑ _y : Output, (Fintype.card Seed : ℝ) / Fintype.card Output =
              2 * (Fintype.card Seed : ℝ) := fun x _ => by
          rw [← Nat.cast_sum, sum_extDeg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_div_cancel₀ _ hM0]; ring
        rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]; ring

/-- Plain Chebyshev tail `K * Pr_π[|A| < K] ≤ 2` for `Bern(2 K / N)` subset sampling. -/
lemma bernoulli_card_lt_half_mean_prob [Fintype Input] [DecidableEq Input]
    {K : ℕ} (hK : 1 ≤ K) (hKN : 4 * K ≤ Fintype.card Input) :
    let p : unitInterval := ⟨(2 * (K : ℝ)) / Fintype.card Input, by
      have hN : (4 * K : ℝ) ≤ Fintype.card Input := by exact_mod_cast hKN
      have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
      exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩⟩
    (K : ℝ) * ∑ I : Input → Bool, ((PMF.pi fun _ : Input => PMF.coin p) I).toReal *
        (if (Finset.univ.filter fun x => I x = true).card < K then (1 : ℝ) else 0) ≤ 2 := by
  intro p
  set π := PMF.pi fun _ : Input => PMF.coin p
  have hNpos : (0 : ℝ) < Fintype.card Input := by exact_mod_cast (by omega : 0 < Fintype.card Input)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hpN : (p : ℝ) * Fintype.card Input = 2 * K := by dsimp [p]; field_simp [hNpos.ne']
  have hvar := sum_pi_coin_ind_var p (fun _ : Input => (1 : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hvar
  have hvar_le : (p : ℝ) * (1 - (p : ℝ)) * Fintype.card Input ≤ 2 * K := by
    have : (p : ℝ) * (1 - (p : ℝ)) * Fintype.card Input = (1 - (p : ℝ)) * (2 * K) := by
      rw [← hpN]; ring
    rw [this]; nlinarith [p.2.1]
  have hpt : ∀ I : Input → Bool,
      (K : ℝ) ^ 2 * (if (Finset.univ.filter fun x => I x = true).card < K then (1 : ℝ) else 0) ≤
        (∑ x : Input, (ind (I x) - (p : ℝ))) ^ 2 := fun I => by
    have hcard : ∑ x : Input, (ind (I x) - (p : ℝ)) =
        ((Finset.univ.filter fun x => I x = true).card : ℝ) - 2 * K := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, hpN,
        Finset.card_filter, Nat.cast_sum]
      congr 1; exact Finset.sum_congr rfl fun x _ => by cases I x <;> simp [ind]
    by_cases hlt : (Finset.univ.filter fun x => I x = true).card < K
    · rw [ite_eq_left hlt, mul_one, hcard]
      have hltR : ((Finset.univ.filter fun x => I x = true).card : ℝ) ≤ K := by
        exact_mod_cast hlt.le
      nlinarith
    · rw [ite_eq_right hlt, mul_zero]; exact sq_nonneg _
  have hcheb : (K : ℝ) ^ 2 * ∑ I : Input → Bool, (π I).toReal *
      (if (Finset.univ.filter fun x => I x = true).card < K then (1 : ℝ) else 0) ≤ 2 * K := by
    calc (K : ℝ) ^ 2 * ∑ I, (π I).toReal *
            (if (Finset.univ.filter fun x => I x = true).card < K then (1 : ℝ) else 0)
        = ∑ I, (π I).toReal * ((K : ℝ) ^ 2 *
            (if (Finset.univ.filter fun x => I x = true).card < K then (1 : ℝ) else 0)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun I _ => by ring
      _ ≤ ∑ I, (π I).toReal * (∑ x : Input, (ind (I x) - (p : ℝ))) ^ 2 :=
          Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (hpt I) ENNReal.toReal_nonneg
      _ ≤ 2 * K := hvar.le.trans hvar_le
  nlinarith

/-- Comparing centered and uncentered degree `L²` norms under `2 * D ≤ M`. -/
lemma sqrt_extDeg_le_two_mul_centered [Fintype Input] [Fintype Seed] [Fintype Output]
    [DecidableEq Output] (ext : Input → Seed → Output)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) (y : Output) (z : Input → Bool) :
    (1 / 2 : ℝ) * Real.sqrt (∑ x : Input, (extDeg ext x y : ℝ) ^ 2 * ind (z x)) ≤
      Real.sqrt (∑ x : Input,
        ((extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output) ^ 2 *
          ind (z x)) := by
  have hDM_div : (Fintype.card Seed : ℝ) / Fintype.card Output ≤ 1 / 2 := by
    by_cases hM0 : Fintype.card Output = 0
    · simp [hM0]
    · rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)) (by norm_num)]
      have hDM' : (2 : ℝ) * Fintype.card Seed ≤ Fintype.card Output := by exact_mod_cast hDM
      linarith
  have hcd : ∀ x : Input, (extDeg ext x y : ℝ) ^ 2 ≤
      4 * ((extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output) ^ 2 := fun x => by
    rcases Nat.eq_zero_or_pos (extDeg ext x y) with h0 | hpos
    · rw [h0, Nat.cast_zero, zero_pow (by norm_num)]; positivity
    · have h1 : (1 : ℝ) ≤ extDeg ext x y := by exact_mod_cast hpos
      nlinarith
  have hsum : ∑ x : Input, (extDeg ext x y : ℝ) ^ 2 * ind (z x) ≤
      4 * ∑ x : Input,
        ((extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output) ^ 2 * ind (z x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by
      have := mul_le_mul_of_nonneg_right (hcd x) (ind_nonneg (z x)); linarith
  calc (1 / 2 : ℝ) * Real.sqrt (∑ x, (extDeg ext x y : ℝ) ^ 2 * ind (z x))
      ≤ (1 / 2 : ℝ) * Real.sqrt (4 * ∑ x,
          ((extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output) ^ 2 * ind (z x)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) (by norm_num)
    _ = _ := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring

/-- Elementary inequality `√u / √2 ≤ min u (√u)` whenever `1 / 2 ≤ u`. -/
lemma min_ge_sqrt_div_sqrt_two {u : ℝ} (hu : 1 / 2 ≤ u) :
    Real.sqrt u / Real.sqrt 2 ≤ min u (Real.sqrt u) := by
  refine le_min ?_ ?_
  · rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    have hsq : u ≤ (u * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith
    calc Real.sqrt u ≤ Real.sqrt ((u * Real.sqrt 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = u * Real.sqrt 2 := Real.sqrt_sq (by positivity)
  · refine div_le_self (Real.sqrt_nonneg u) ?_
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

end DistanceAndCombinatorics

end PaperLib.InformationTheory.Extractor.RTBounds
