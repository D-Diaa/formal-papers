/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Finite Hoeffding Concentration Bound

Proves convexity-based exponential moment bounds for centered finite random variables, and
deterministic existence of finite sign/partition choices via Hoeffding's union bound.
-/

@[expose] public section

open scoped BigOperators

namespace NormedSpace

namespace JohnsonSzankowski

/-- Elementary hyperbolic cosine bound: `(exp t + exp (-t)) / 2 ≤ exp (t^2 / 2)`. -/
theorem cosh_le_exp_half_sq (t : ℝ) :
    (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  rw [← Real.cosh_eq]
  exact Real.cosh_le_exp_half_sq t

/-- Convexity-based exponential bound for any zero-sum finite family bounded by `C`. -/
theorem avg_exp_le_of_sum_zero {ι : Type*} (s : Finset ι) (hs : 0 < s.card)
    (h : ι → ℝ) (hzero : ∑ i ∈ s, h i = 0) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ i ∈ s, |h i| ≤ C) (t : ℝ) :
    (s.card : ℝ)⁻¹ * ∑ i ∈ s, Real.exp (t * h i) ≤ Real.exp (t ^ 2 * C ^ 2 / 2) := by
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · have hz : ∀ i ∈ s, h i = 0 := fun i hi ↦ abs_nonpos_iff.mp (hbound i hi)
    have hsum : ∑ i ∈ s, Real.exp (t * h i) = s.card := by
      calc ∑ i ∈ s, Real.exp (t * h i)
          = ∑ _i ∈ s, (1 : ℝ) := Finset.sum_congr rfl fun i hi ↦ by simp [hz i hi]
        _ = s.card := by simp
    rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hs.ne')]
    simp
  · have hpt : ∀ i ∈ s, Real.exp (t * h i) ≤
        ((C + h i) / (2 * C)) * Real.exp (t * C) +
          ((C - h i) / (2 * C)) * Real.exp (-(t * C)) := fun i hi ↦ by
      have hab : |h i| ≤ C := hbound i hi
      have h1 : -C ≤ h i := (abs_le.mp hab).1
      have h2 : h i ≤ C := (abs_le.mp hab).2
      have ha : 0 ≤ (C + h i) / (2 * C) := div_nonneg (by linarith) (by linarith)
      have hb : 0 ≤ (C - h i) / (2 * C) := div_nonneg (by linarith) (by linarith)
      have hab1 : (C + h i) / (2 * C) + (C - h i) / (2 * C) = 1 := by
        field_simp [hC_pos.ne']
        ring
      have hid : ((C + h i) / (2 * C)) • (t * C) + ((C - h i) / (2 * C)) • (-(t * C)) =
          t * h i := by
        simp only [smul_eq_mul]
        field_simp [hC_pos.ne']
        ring
      have hconv := convexOn_exp.2 (Set.mem_univ (t * C)) (Set.mem_univ (-(t * C))) ha hb hab1
      rw [hid] at hconv
      simpa only [smul_eq_mul] using hconv
    have hsum_div : ∀ f : ι → ℝ, ∑ i ∈ s, f i / (2 * C) = (∑ i ∈ s, f i) / (2 * C) := by
      intro f
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
    have hsum_le : ∑ i ∈ s, Real.exp (t * h i) ≤
        (s.card : ℝ) * ((Real.exp (t * C) + Real.exp (-(t * C))) / 2) := by
      calc ∑ i ∈ s, Real.exp (t * h i)
          ≤ ∑ i ∈ s, (((C + h i) / (2 * C)) * Real.exp (t * C) +
              ((C - h i) / (2 * C)) * Real.exp (-(t * C))) := Finset.sum_le_sum hpt
        _ = ((∑ i ∈ s, (C + h i) / (2 * C)) * Real.exp (t * C)) +
              ((∑ i ∈ s, (C - h i) / (2 * C)) * Real.exp (-(t * C))) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        _ = ((∑ i ∈ s, (C + h i)) / (2 * C)) * Real.exp (t * C) +
              ((∑ i ∈ s, (C - h i)) / (2 * C)) * Real.exp (-(t * C)) := by
            rw [hsum_div, hsum_div]
        _ = ((s.card : ℝ) * C / (2 * C)) * Real.exp (t * C) +
              ((s.card : ℝ) * C / (2 * C)) * Real.exp (-(t * C)) := by
            rw [Finset.sum_add_distrib, hzero, add_zero, Finset.sum_sub_distrib, hzero, sub_zero,
              Finset.sum_const, nsmul_eq_mul]
        _ = (s.card : ℝ) * ((Real.exp (t * C) + Real.exp (-(t * C))) / 2) := by
            field_simp [hC_pos.ne']
    have hcpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs
    calc (s.card : ℝ)⁻¹ * ∑ i ∈ s, Real.exp (t * h i)
        ≤ (s.card : ℝ)⁻¹ * ((s.card : ℝ) * ((Real.exp (t * C) + Real.exp (-(t * C))) / 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcpos.le)
      _ = (Real.exp (t * C) + Real.exp (-(t * C))) / 2 := by
          field_simp [hcpos.ne']
      _ ≤ Real.exp ((t * C) ^ 2 / 2) := cosh_le_exp_half_sq (t * C)
      _ = Real.exp (t ^ 2 * C ^ 2 / 2) := by ring_nf

/-- Product-measure Hoeffding exponential moment bound over `Fin K → ι`. -/
theorem hoeffding_prod_exp {ι : Type*} [Fintype ι] (hι : 0 < Fintype.card ι) (K : ℕ)
    (h : Fin K → ι → ℝ) (C : Fin K → ℝ) (hC : ∀ k, 0 ≤ C k)
    (hzero : ∀ k, ∑ i : ι, h k i = 0) (hbound : ∀ k i, |h k i| ≤ C k) (t : ℝ) :
    ((Fintype.card ι : ℝ) ^ K)⁻¹ *
        ∑ ω : Fin K → ι, Real.exp (t * ∑ k : Fin K, h k (ω k)) ≤
      Real.exp (t ^ 2 * (∑ k : Fin K, C k ^ 2) / 2) := by
  have hexp_prod : ∀ ω : Fin K → ι,
      Real.exp (t * ∑ k : Fin K, h k (ω k)) = ∏ k : Fin K, Real.exp (t * h k (ω k)) := fun ω ↦ by
    rw [Finset.mul_sum, Real.exp_sum]
  rw [Finset.sum_congr rfl fun ω _ ↦ hexp_prod ω]
  rw [← Fintype.prod_sum (fun k i ↦ Real.exp (t * h k i))]
  have hinv_prod : ((Fintype.card ι : ℝ) ^ K)⁻¹ = ∏ _k : Fin K, (Fintype.card ι : ℝ)⁻¹ := by
    simp [Finset.prod_const]
  rw [hinv_prod, ← Finset.prod_mul_distrib]
  have hfactor : ∀ k : Fin K,
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Real.exp (t * h k i) ≤
        Real.exp (t ^ 2 * C k ^ 2 / 2) := fun k ↦
    avg_exp_le_of_sum_zero Finset.univ hι (h k) (hzero k) (hC k) (fun i _ ↦ hbound k i) t
  have hprod_le :
      ∏ k : Fin K, ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Real.exp (t * h k i)) ≤
        ∏ k : Fin K, Real.exp (t ^ 2 * C k ^ 2 / 2) := by
    have hnn : ∀ k : Fin K, 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Real.exp (t * h k i) :=
      fun k ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le)
    have hind : ∀ s : Finset (Fin K),
        ∏ k ∈ s, ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Real.exp (t * h k i)) ≤
          ∏ k ∈ s, Real.exp (t ^ 2 * C k ^ 2 / 2) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hfactor a) ih
            (Finset.prod_nonneg fun k _ ↦ hnn k) (Real.exp_pos _).le
    exact hind Finset.univ
  refine le_trans hprod_le ?_
  rw [← Real.exp_sum]
  refine le_of_eq (congrArg Real.exp ?_)
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Deterministic finite Hoeffding existence theorem: there exists `ω : Fin K → ι` keeping all
`R` centered sums within `√(2 * (∑ k, C k^2) * log (2 * R + 1))`. -/
theorem hoeffding_exists {ι : Type*} [Fintype ι] (hι : 0 < Fintype.card ι) (K R : ℕ)
    (h : Fin R → Fin K → ι → ℝ) (C : Fin K → ℝ) (hC : ∀ k, 0 ≤ C k)
    (hzero : ∀ r k, ∑ i : ι, h r k i = 0) (hbound : ∀ r k i, |h r k i| ≤ C k) :
    ∃ ω : Fin K → ι, ∀ r : Fin R,
      |∑ k : Fin K, h r k (ω k)| ≤
        Real.sqrt (2 * (∑ k : Fin K, C k ^ 2) * Real.log (2 * (R : ℝ) + 1)) := by
  let V : ℝ := ∑ k : Fin K, C k ^ 2
  let B : ℝ := Real.sqrt (2 * V * Real.log (2 * (R : ℝ) + 1))
  have hV_nonneg : 0 ≤ V := Finset.sum_nonneg fun k _ ↦ sq_nonneg (C k)
  rcases eq_or_lt_of_le hV_nonneg with hV0 | hV_pos
  · have hC0 : ∀ k, C k = 0 := fun k ↦ by
      have hsq : C k ^ 2 ≤ V := Finset.single_le_sum (fun j _ ↦ sq_nonneg (C j)) (Finset.mem_univ k)
      have : C k ^ 2 = 0 := le_antisymm (hsq.trans hV0.symm.le) (sq_nonneg _)
      exact sq_eq_zero_iff.mp this
    obtain ⟨i0⟩ := Fintype.card_pos_iff.mp hι
    refine ⟨fun _ ↦ i0, fun r ↦ ?_⟩
    have hsum0 : ∑ k : Fin K, h r k i0 = 0 := Finset.sum_eq_zero fun k _ ↦ by
      have hb := hbound r k i0
      rw [hC0 k] at hb
      exact abs_nonpos_iff.mp hb
    rw [hsum0, abs_zero]
    exact Real.sqrt_nonneg _
  · by_contra hcontra
    push Not at hcontra
    have hR : 0 < R := by
      by_contra hR0
      have hR_eq : R = 0 := Nat.eq_zero_of_not_pos hR0
      subst hR_eq
      obtain ⟨i0⟩ := Fintype.card_pos_iff.mp hι
      obtain ⟨r, _⟩ := hcontra (fun _ ↦ i0)
      exact Fin.elim0 r
    have hlog_pos : 0 < Real.log (2 * (R : ℝ) + 1) := by
      refine Real.log_pos ?_
      have : (1 : ℝ) ≤ R := by exact_mod_cast hR
      linarith
    have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
    let t : ℝ := B / V
    have ht_nonneg : 0 ≤ t := div_nonneg hB_pos.le hV_pos.le
    have hind : ∀ (r : Fin R) (ω : Fin K → ι),
        B < |∑ k : Fin K, h r k (ω k)| →
          (1 : ℝ) ≤ Real.exp (-t * B) *
            (Real.exp (t * ∑ k : Fin K, h r k (ω k)) +
              Real.exp ((-t) * ∑ k : Fin K, h r k (ω k))) := fun r ω hlt ↦ by
      let S : ℝ := ∑ k : Fin K, h r k (ω k)
      have h_or : Real.exp (t * B) ≤ Real.exp (t * S) + Real.exp ((-t) * S) := by
        rcases le_total 0 S with hS | hS
        · rw [abs_of_nonneg hS] at hlt
          have hle : Real.exp (t * B) ≤ Real.exp (t * S) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlt.le ht_nonneg)
          linarith [(Real.exp_pos ((-t) * S)).le]
        · rw [abs_of_nonpos hS] at hlt
          have hle : Real.exp (t * B) ≤ Real.exp ((-t) * S) :=
            Real.exp_le_exp.mpr (by nlinarith)
          linarith [(Real.exp_pos (t * S)).le]
      calc (1 : ℝ) = Real.exp (-t * B) * Real.exp (t * B) := by
            rw [← Real.exp_add]
            simp
        _ ≤ Real.exp (-t * B) * (Real.exp (t * S) + Real.exp ((-t) * S)) :=
            mul_le_mul_of_nonneg_left h_or (Real.exp_pos _).le
    have hω_le : ∀ ω : Fin K → ι,
        (1 : ℝ) ≤ ∑ r : Fin R, Real.exp (-t * B) *
          (Real.exp (t * ∑ k : Fin K, h r k (ω k)) +
            Real.exp ((-t) * ∑ k : Fin K, h r k (ω k))) := fun ω ↦ by
      obtain ⟨r₀, hr₀⟩ := hcontra ω
      let g : Fin R → ℝ := fun r ↦ Real.exp (-t * B) *
        (Real.exp (t * ∑ k : Fin K, h r k (ω k)) +
          Real.exp ((-t) * ∑ k : Fin K, h r k (ω k)))
      have hg0 : ∀ r ∈ (Finset.univ : Finset (Fin R)), 0 ≤ g r := fun r _ ↦ by dsimp [g]; positivity
      exact le_trans (hind r₀ ω hr₀) (Finset.single_le_sum hg0 (Finset.mem_univ r₀))
    let W : ℝ := (Fintype.card ι : ℝ) ^ K
    have hW_pos : 0 < W := pow_pos (Nat.cast_pos.mpr hι) K
    have havg : (1 : ℝ) ≤ ∑ r : Fin R, Real.exp (-t * B) *
        (2 * Real.exp (t ^ 2 * V / 2)) := by
      calc (1 : ℝ)
          = W⁻¹ * ∑ _ω : Fin K → ι, (1 : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, mul_one, Nat.cast_pow, W]
            field_simp [hW_pos.ne']
        _ ≤ W⁻¹ * ∑ ω : Fin K → ι, ∑ r : Fin R, Real.exp (-t * B) *
              (Real.exp (t * ∑ k : Fin K, h r k (ω k)) +
                Real.exp ((-t) * ∑ k : Fin K, h r k (ω k))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ hω_le ω)
              (inv_nonneg.mpr hW_pos.le)
        _ = ∑ r : Fin R, Real.exp (-t * B) *
              (W⁻¹ * ∑ ω : Fin K → ι, Real.exp (t * ∑ k : Fin K, h r k (ω k)) +
                W⁻¹ * ∑ ω : Fin K → ι, Real.exp ((-t) * ∑ k : Fin K, h r k (ω k))) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
            ring
        _ ≤ ∑ r : Fin R, Real.exp (-t * B) * (2 * Real.exp (t ^ 2 * V / 2)) := by
            refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            have h1 := hoeffding_prod_exp hι K (h r) C hC (hzero r) (hbound r) t
            have h2 := hoeffding_prod_exp hι K (h r) C hC (hzero r) (hbound r) (-t)
            have hneg_sq : (-t) ^ 2 * V / 2 = t ^ 2 * V / 2 := by ring
            rw [hneg_sq] at h2
            linarith
    have hB_sq : B ^ 2 = 2 * V * Real.log (2 * (R : ℝ) + 1) :=
      Real.sq_sqrt (by positivity)
    have hexp_eval : Real.exp (-t * B) * (2 * Real.exp (t ^ 2 * V / 2)) =
        2 * (2 * (R : ℝ) + 1)⁻¹ := by
      have harg : -t * B + t ^ 2 * V / 2 = -Real.log (2 * (R : ℝ) + 1) := by
        have htB : t * B = B ^ 2 / V := by simp only [t]; ring
        have htV : t ^ 2 * V / 2 = B ^ 2 / (2 * V) := by
          simp only [t, div_pow]
          field_simp [hV_pos.ne']
        rw [show -t * B + t ^ 2 * V / 2 = -(t * B) + t ^ 2 * V / 2 by ring, htB, htV, hB_sq]
        field_simp [hV_pos.ne']
        ring
      calc Real.exp (-t * B) * (2 * Real.exp (t ^ 2 * V / 2))
          = 2 * (Real.exp (-t * B) * Real.exp (t ^ 2 * V / 2)) := by ring
        _ = 2 * Real.exp (-t * B + t ^ 2 * V / 2) := by rw [Real.exp_add]
        _ = 2 * Real.exp (-Real.log (2 * (R : ℝ) + 1)) := by rw [harg]
        _ = 2 * (2 * (R : ℝ) + 1)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (by positivity)]
    have hfin : (1 : ℝ) ≤ 2 * (R : ℝ) * (2 * (R : ℝ) + 1)⁻¹ := by
      calc (1 : ℝ)
          ≤ ∑ _r : Fin R, Real.exp (-t * B) * (2 * Real.exp (t ^ 2 * V / 2)) := havg
        _ = (R : ℝ) * (2 * (2 * (R : ℝ) + 1)⁻¹) := by
            simp only [hexp_eval, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
        _ = 2 * (R : ℝ) * (2 * (R : ℝ) + 1)⁻¹ := by ring
    have hlt1 : 2 * (R : ℝ) * (2 * (R : ℝ) + 1)⁻¹ < 1 := by
      rw [mul_inv_lt_iff₀ (by positivity)]
      linarith
    linarith

end JohnsonSzankowski

end NormedSpace
