module

public import PaperLib.Analysis.HarmonicIdempotentConcentration.GapPeakingAmplify

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Triadic Peaking Amplification for Gap Taylor Idempotents

This module implements the deterministic triadic-product amplification engine on `UnitAddCircle`
($\mathbb{T} = \mathbb{R}/\mathbb{Z}$), building on the telescoping Fejér realization in
`PaperLib.Analysis.HarmonicIdempotentConcentration.GapPeakingAmplify`.

Given any continuous $1$-periodic profile $\psi_0 : \mathbb{R} \to [0, 1]$ with $2\alpha \in
\mathbb{Z}$, strict off-center contraction $\psi_0(\alpha + t) \le \theta < 1$ for
$1/6 \le |t| \le 1/2$, a Hölder lower bound $1 - C |t|^\beta \le \psi_0(\alpha + t)$ near $t = 0$,
and uniform approximation by normalized powers of `AddCircle.avgRpow3`, the weighted triadic
products
$$\Psi_{R, L}(x) = \prod_{j=0}^{L-1} \psi_0(3^j x)^{R (L - j)}$$
concentrate arbitrarily close to $100\%$ of their $L^1([0, 1])$ mass inside arbitrary
high-density measurable subsets of $[\alpha - \delta, \alpha + \delta]$. Realizing these finite
dilated products via `AddCircle.exists_taylorIdempotent_approx_prod_avgRpow3` produces large-gap
Taylor idempotents proving `AddCircle.gapPeaking_of_uniform_approx_profile`.

## Main declarations

- `AddCircle.gapPeaking_of_uniform_approx_profile`: deterministic triadic amplification criterion
  for gap-idempotent $L^p$ peaking at half-integer centers $2\alpha \in \mathbb{Z}$.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace AddCircle

section TriadicPeakingAmplification

private lemma exists_two_mul_eq_three_pow_sub_one (j : ℕ) :
    ∃ m : ℕ, 3 ^ j = 1 + 2 * m := by
  induction j with
  | zero => exact ⟨0, by norm_num⟩
  | succ k ih =>
    rcases ih with ⟨m, hm⟩
    exact ⟨3 * m + 1, by rw [pow_succ, hm]; ring⟩

private lemma periodic_three_pow_mul_add {ψ : ℝ → ℝ} (hper : Function.Periodic ψ 1)
    {α : ℝ} (hα : ∃ z : ℤ, 2 * α = (z : ℝ)) (j : ℕ) (t : ℝ) :
    ψ ((3 : ℝ) ^ j * (α + t)) = ψ (α + (3 : ℝ) ^ j * t) := by
  rcases hα with ⟨z, hz⟩
  rcases exists_two_mul_eq_three_pow_sub_one j with ⟨m, hm⟩
  have h3 : ((3 : ℝ) ^ j) = 1 + 2 * (m : ℝ) := by exact_mod_cast hm
  have hshift : (3 : ℝ) ^ j * (α + t) =
      (α + (3 : ℝ) ^ j * t) + (((m : ℤ) * z : ℤ) : ℝ) * 1 := by
    push_cast
    rw [← hz]
    calc (3 : ℝ) ^ j * (α + t) = (3 : ℝ) ^ j * α + (3 : ℝ) ^ j * t := by ring
      _ = (1 + 2 * (m : ℝ)) * α + (3 : ℝ) ^ j * t := by rw [h3]
      _ = α + (3 : ℝ) ^ j * t + (m : ℝ) * (2 * α) * 1 := by ring
  rw [hshift]
  exact hper.int_mul ((m : ℤ) * z) (α + (3 : ℝ) ^ j * t)

private def triadicProd (φ : ℝ → ℝ) (R L : ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ Finset.range L, φ ((3 : ℝ) ^ j * x) ^ (R * (L - j))

private def triadicShift (ψ : ℝ → ℝ) (α : ℝ) (R k : ℕ) (u : ℝ) : ℝ :=
  ∏ j ∈ Finset.range k, ψ (α + (3 : ℝ) ^ j * u) ^ (R * (k - j))

private lemma triadicShift_zero (ψ : ℝ → ℝ) (α : ℝ) (R : ℕ) (u : ℝ) :
    triadicShift ψ α R 0 u = 1 := by
  simp [triadicShift]

private lemma triadicShift_succ (ψ : ℝ → ℝ) (α : ℝ) (R k : ℕ) (u : ℝ) :
    triadicShift ψ α R (k + 1) u =
      ψ (α + u) ^ (R * (k + 1)) * triadicShift ψ α R k (3 * u) := by
  unfold triadicShift
  rw [Finset.prod_range_succ', mul_comm]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Nat.succ_sub_succ_eq_sub, pow_succ, mul_assoc]

private lemma triadicShift_nonneg {ψ : ℝ → ℝ} (h0 : ∀ x, 0 ≤ ψ x)
    (α : ℝ) (R k : ℕ) (u : ℝ) : 0 ≤ triadicShift ψ α R k u :=
  Finset.prod_nonneg fun _ _ ↦ pow_nonneg (h0 _) _

private lemma triadicShift_continuous {ψ : ℝ → ℝ} (hc : Continuous ψ)
    (α : ℝ) (R k : ℕ) : Continuous (triadicShift ψ α R k) :=
  continuous_finsetProd _ fun _ _ ↦
    ((hc.comp (continuous_const.add (continuous_const.mul continuous_id))).pow _)

private lemma triadicShift_periodic {ψ : ℝ → ℝ} (hper : Function.Periodic ψ 1)
    (α : ℝ) (R k : ℕ) : Function.Periodic (triadicShift ψ α R k) 1 := fun u ↦ by
  unfold triadicShift
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hsh : α + (3 : ℝ) ^ j * (u + 1) = (α + (3 : ℝ) ^ j * u) + ((3 ^ j : ℕ) : ℝ) * 1 := by
    push_cast; ring
  rw [hsh, hper.nat_mul (3 ^ j) (α + (3 : ℝ) ^ j * u)]

private lemma triadicProd_eq_triadicShift {ψ : ℝ → ℝ} (hper : Function.Periodic ψ 1)
    {α : ℝ} (hα : ∃ z : ℤ, 2 * α = (z : ℝ)) (R L : ℕ) (u : ℝ) :
    triadicProd ψ R L (α + u) = triadicShift ψ α R L u := by
  unfold triadicProd triadicShift
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [periodic_three_pow_mul_add hper hα j u]

private lemma triadicProd_periodic {ψ : ℝ → ℝ} (hper : Function.Periodic ψ 1) (R L : ℕ) :
    Function.Periodic (triadicProd ψ R L) 1 := fun x ↦ by
  unfold triadicProd
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hsh : (3 : ℝ) ^ j * (x + 1) = (3 : ℝ) ^ j * x + ((3 ^ j : ℕ) : ℝ) * 1 := by
    push_cast; ring
  rw [hsh, hper.nat_mul (3 ^ j) ((3 : ℝ) ^ j * x)]

private lemma triadicProd_continuous {φ : ℝ → ℝ} (hc : Continuous φ) (R L : ℕ) :
    Continuous (triadicProd φ R L) :=
  continuous_finsetProd _ fun _ _ ↦ (hc.comp (continuous_const.mul continuous_id)).pow _

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    have hi0 : 0 ≤ a i := ha0 i (Finset.mem_cons_self i s)
    have hi1 : a i ≤ 1 := ha1 i (Finset.mem_cons_self i s)
    have hsum0 : 0 ≤ ∑ j ∈ s, a j :=
      Finset.sum_nonneg fun j hj ↦ ha0 j (Finset.mem_cons_of_mem hj)
    have hih := ih (fun j hj ↦ ha0 j (Finset.mem_cons_of_mem hj))
      (fun j hj ↦ ha1 j (Finset.mem_cons_of_mem hj))
    have hmul : (1 - a i) * (1 - ∑ j ∈ s, a j) ≤ (1 - a i) * ∏ j ∈ s, (1 - a j) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith

private lemma sum_pow_succ_le_div {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    ∑ i ∈ Finset.range k, q ^ (i + 1) ≤ q / (1 - q) := by
  have hgeom : (1 - q) * ∑ i ∈ Finset.range k, q ^ (i + 1) = q - q ^ (k + 1) := by
    have hg := geom_sum_mul q k
    have hpull : ∑ i ∈ Finset.range k, q ^ (i + 1) = q * ∑ i ∈ Finset.range k, q ^ i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [pow_succ']
    rw [hpull]
    nlinarith [pow_succ' q k]
  rw [le_div_iff₀ (by linarith), mul_comm, hgeom]
  linarith [pow_nonneg hq0 (k + 1)]

private lemma sum_mul_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (L : ℕ) :
    ∑ j ∈ Finset.range L, ((L - j : ℕ) : ℝ) * r ^ (L - j) ≤ r / (1 - r) ^ 2 := by
  have hid : ∀ n : ℕ, (1 - r) ^ 2 * ∑ q ∈ Finset.range (n + 1), (q : ℝ) * r ^ q =
      r - ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) + (n : ℝ) * r ^ (n + 2) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hsum_eq : ∑ j ∈ Finset.range L, ((L - j : ℕ) : ℝ) * r ^ (L - j) =
      ∑ q ∈ Finset.range (L + 1), (q : ℝ) * r ^ q := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [← Finset.sum_range_reflect (fun q ↦ ((q + 1 : ℕ) : ℝ) * r ^ (q + 1)) L]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjL : j < L := Finset.mem_range.mp hj
    have hsub : L - 1 - j + 1 = L - j := by omega
    rw [hsub]
  rw [hsum_eq, le_div_iff₀ (sq_pos_of_pos (by linarith)), mul_comm, hid L]
  have htail : 0 ≤ ((L + 1 : ℕ) : ℝ) * r ^ (L + 1) - (L : ℝ) * r ^ (L + 2) := by
    have hfac : ((L + 1 : ℕ) : ℝ) * r ^ (L + 1) - (L : ℝ) * r ^ (L + 2) =
        r ^ (L + 1) * (1 + (L : ℝ) * (1 - r)) := by
      push_cast; ring
    rw [hfac]
    exact mul_nonneg (pow_nonneg hr0 _) (by positivity)
  linarith

private lemma core_integral_triadicShift_ge {ψ₀ : ℝ → ℝ} (hψ_cont : Continuous ψ₀)
    (hψ0 : ∀ x, 0 ≤ ψ₀ x) {α C β : ℝ} (hC : 0 < C) (hβ : 0 < β)
    (hψ_near : ∀ t : ℝ, |t| ≤ 1 / 2 → 1 - C * |t| ^ β ≤ ψ₀ (α + t))
    {R : ℕ} (hR : 1 ≤ R) (L : ℕ) :
    let r : ℝ := (3 : ℝ) ^ (-β)
    let Sβ : ℝ := r / (1 - r) ^ 2
    let γ : ℝ := min (1 / 2) ((2 * C * (R : ℝ) * Sβ) ^ (-β⁻¹))
    γ / (3 : ℝ) ^ L ≤
      ∫ u in (-1 / (2 * (3 : ℝ) ^ L))..(1 / (2 * (3 : ℝ) ^ L)), triadicShift ψ₀ α R L u := by
  intro r Sβ γ
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hSβ : 0 < Sβ := div_pos hr0 (sq_pos_of_pos (by linarith))
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hR)
  have hbase_pos : 0 < 2 * C * (R : ℝ) * Sβ := by positivity
  have hγ_pos : 0 < γ := lt_min (by norm_num) (Real.rpow_pos_of_pos hbase_pos _)
  have hγ_half : γ ≤ 1 / 2 := min_le_left _ _
  have hγ_pow : γ ^ β ≤ (2 * C * (R : ℝ) * Sβ)⁻¹ := by
    have hle : γ ≤ (2 * C * (R : ℝ) * Sβ) ^ (-β⁻¹) := min_le_right _ _
    calc γ ^ β ≤ ((2 * C * (R : ℝ) * Sβ) ^ (-β⁻¹)) ^ β :=
          Real.rpow_le_rpow hγ_pos.le hle hβ.le
      _ = (2 * C * (R : ℝ) * Sβ) ^ (-β⁻¹ * β) := (Real.rpow_mul hbase_pos.le _ _).symm
      _ = (2 * C * (R : ℝ) * Sβ)⁻¹ := by
          rw [neg_mul, inv_mul_cancel₀ hβ.ne', Real.rpow_neg_one]
  have h3L_pos : (0 : ℝ) < (3 : ℝ) ^ L := by positivity
  have hpt : ∀ u : ℝ, |u| ≤ γ / (3 : ℝ) ^ L → (1 / 2 : ℝ) ≤ triadicShift ψ₀ α R L u := by
    intro u hu
    let a : ℕ → ℝ := fun j ↦ C * ((R * (L - j) : ℕ) : ℝ) * |(3 : ℝ) ^ j * u| ^ β
    have hsum_r := sum_mul_geom_le hr0.le hr1 L
    have ha_le : ∀ j ∈ Finset.range L,
        a j ≤ C * (R : ℝ) * γ ^ β * (((L - j : ℕ) : ℝ) * r ^ (L - j)) := by
      intro j hj
      have hjL : j < L := Finset.mem_range.mp hj
      have h3j : (0 : ℝ) < (3 : ℝ) ^ j := by positivity
      have habs : |(3 : ℝ) ^ j * u| ≤ γ / (3 : ℝ) ^ (L - j) := by
        rw [abs_mul, abs_of_pos h3j]
        have h3eq : (3 : ℝ) ^ L = (3 : ℝ) ^ j * (3 : ℝ) ^ (L - j) := by
          rw [← pow_add, Nat.add_sub_of_le hjL.le]
        calc (3 : ℝ) ^ j * |u| ≤ (3 : ℝ) ^ j * (γ / (3 : ℝ) ^ L) :=
              mul_le_mul_of_nonneg_left hu h3j.le
          _ = γ / (3 : ℝ) ^ (L - j) := by rw [h3eq]; field_simp [h3j.ne']
      have hrpow_le : |(3 : ℝ) ^ j * u| ^ β ≤ γ ^ β * r ^ (L - j) := by
        have hpow_eq : ((3 : ℝ) ^ (L - j)) ^ β = (r ^ (L - j))⁻¹ := by
          rw [← Real.rpow_natCast (3 : ℝ) (L - j), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
            ← Real.rpow_natCast r (L - j)]
          dsimp only [r]
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_neg (by norm_num)]
          congr 1; ring
        calc |(3 : ℝ) ^ j * u| ^ β ≤ (γ / (3 : ℝ) ^ (L - j)) ^ β :=
              Real.rpow_le_rpow (abs_nonneg _) habs hβ.le
          _ = γ ^ β / ((3 : ℝ) ^ (L - j)) ^ β := Real.div_rpow hγ_pos.le (by positivity) β
          _ = γ ^ β * r ^ (L - j) := by rw [hpow_eq, div_inv_eq_mul]
      dsimp only [a]
      push_cast
      nlinarith [mul_nonneg (mul_nonneg hC.le hR_pos.le) (Nat.cast_nonneg (L - j))]
    have hsum_a : ∑ j ∈ Finset.range L, a j ≤ 1 / 2 := by
      calc ∑ j ∈ Finset.range L, a j
        _ ≤ ∑ j ∈ Finset.range L, C * (R : ℝ) * γ ^ β * (((L - j : ℕ) : ℝ) * r ^ (L - j)) :=
            Finset.sum_le_sum ha_le
        _ = C * (R : ℝ) * γ ^ β * ∑ j ∈ Finset.range L, ((L - j : ℕ) : ℝ) * r ^ (L - j) := by
            rw [← Finset.mul_sum]
        _ ≤ C * (R : ℝ) * γ ^ β * Sβ :=
            mul_le_mul_of_nonneg_left hsum_r (by positivity)
        _ = (C * (R : ℝ) * Sβ) * γ ^ β := by ring
        _ ≤ (C * (R : ℝ) * Sβ) * (2 * C * (R : ℝ) * Sβ)⁻¹ :=
            mul_le_mul_of_nonneg_left hγ_pow (by positivity)
        _ = 1 / 2 := by field_simp [hC.ne', hR_pos.ne', hSβ.ne']
    have ha0 : ∀ j ∈ Finset.range L, 0 ≤ a j := fun j _ ↦ by dsimp only [a]; positivity
    have ha1 : ∀ j ∈ Finset.range L, a j ≤ 1 := fun j hj ↦
      le_trans (Finset.single_le_sum ha0 hj) (by linarith)
    calc (1 / 2 : ℝ) ≤ 1 - ∑ j ∈ Finset.range L, a j := by linarith
      _ ≤ ∏ j ∈ Finset.range L, (1 - a j) := one_sub_sum_le_prod_one_sub _ ha0 ha1
      _ ≤ triadicShift ψ₀ α R L u := by
        unfold triadicShift
        refine Finset.prod_le_prod₀ (fun j hj ↦ by linarith [ha1 j hj]) fun j hj ↦ ?_
        have hjL : j < L := Finset.mem_range.mp hj
        have h3j : (0 : ℝ) < (3 : ℝ) ^ j := by positivity
        have h1le3 : (1 : ℝ) ≤ (3 : ℝ) ^ (L - j) := by
          exact_mod_cast Nat.one_le_pow _ 3 (by decide)
        have hsmall : |(3 : ℝ) ^ j * u| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_pos h3j]
          have h3eq : (3 : ℝ) ^ L = (3 : ℝ) ^ j * (3 : ℝ) ^ (L - j) := by
            rw [← pow_add, Nat.add_sub_of_le hjL.le]
          calc (3 : ℝ) ^ j * |u| ≤ (3 : ℝ) ^ j * (γ / (3 : ℝ) ^ L) :=
                mul_le_mul_of_nonneg_left hu h3j.le
            _ = γ / (3 : ℝ) ^ (L - j) := by rw [h3eq]; field_simp [h3j.ne']
            _ ≤ γ / 1 := div_le_div_of_nonneg_left hγ_pos.le zero_lt_one h1le3
            _ ≤ 1 / 2 := by linarith
        have hy_le : C * |(3 : ℝ) ^ j * u| ^ β ≤ 1 := by
          have hn1 : (1 : ℝ) ≤ ((R * (L - j) : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_pos (Nat.succ_le_iff.mp hR) (Nat.sub_pos_of_lt hjL)
          have hya : C * |(3 : ℝ) ^ j * u| ^ β ≤ a j := by
            dsimp only [a]
            have h0 : 0 ≤ C * |(3 : ℝ) ^ j * u| ^ β := by positivity
            nlinarith
          exact le_trans hya (ha1 j hj)
        have hbern : 1 - a j ≤ (1 - C * |(3 : ℝ) ^ j * u| ^ β) ^ (R * (L - j)) := by
          have hb := one_add_mul_le_pow (a := -(C * |(3 : ℝ) ^ j * u| ^ β)) (by linarith)
            (R * (L - j))
          have h1 : 1 - a j =
              1 + ((R * (L - j) : ℕ) : ℝ) * -(C * |(3 : ℝ) ^ j * u| ^ β) := by
            dsimp only [a]; ring
          have h2 : 1 - C * |(3 : ℝ) ^ j * u| ^ β = 1 + -(C * |(3 : ℝ) ^ j * u| ^ β) := by ring
          rw [h1, h2]
          exact hb
        exact le_trans hbern
          (pow_le_pow_left₀ (by linarith) (hψ_near _ hsmall) (R * (L - j)))
  have hcont : Continuous (triadicShift ψ₀ α R L) := triadicShift_continuous hψ_cont α R L
  have hle1 : -1 / (2 * (3 : ℝ) ^ L) ≤ -(γ / (3 : ℝ) ^ L) := by
    rw [neg_div, neg_le_neg_iff]
    calc γ / (3 : ℝ) ^ L ≤ (1 / 2) / (3 : ℝ) ^ L :=
          div_le_div_of_nonneg_right hγ_half h3L_pos.le
      _ = 1 / (2 * (3 : ℝ) ^ L) := by ring
  have hle2 : -(γ / (3 : ℝ) ^ L) ≤ γ / (3 : ℝ) ^ L := by linarith [div_pos hγ_pos h3L_pos]
  have hle3 : γ / (3 : ℝ) ^ L ≤ 1 / (2 * (3 : ℝ) ^ L) := by
    calc γ / (3 : ℝ) ^ L ≤ (1 / 2) / (3 : ℝ) ^ L :=
          div_le_div_of_nonneg_right hγ_half h3L_pos.le
      _ = 1 / (2 * (3 : ℝ) ^ L) := by ring
  have hcore : γ / (3 : ℝ) ^ L ≤
      ∫ u in (-(γ / (3 : ℝ) ^ L))..(γ / (3 : ℝ) ^ L), triadicShift ψ₀ α R L u := by
    have hconst : γ / (3 : ℝ) ^ L =
        ∫ _u in (-(γ / (3 : ℝ) ^ L))..(γ / (3 : ℝ) ^ L), (1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    conv_lhs => rw [hconst]
    refine intervalIntegral.integral_mono_on hle2 intervalIntegrable_const
      (hcont.intervalIntegrable _ _) fun u hu ↦ hpt u (abs_le.mpr hu)
  have hnn_l : 0 ≤ ∫ u in (-1 / (2 * (3 : ℝ) ^ L))..(-(γ / (3 : ℝ) ^ L)),
      triadicShift ψ₀ α R L u :=
    intervalIntegral.integral_nonneg hle1 fun u _ ↦ triadicShift_nonneg hψ0 α R L u
  have hnn_r : 0 ≤ ∫ u in (γ / (3 : ℝ) ^ L)..(1 / (2 * (3 : ℝ) ^ L)),
      triadicShift ψ₀ α R L u :=
    intervalIntegral.integral_nonneg hle3 fun u _ ↦ triadicShift_nonneg hψ0 α R L u
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-1 / (2 * (3 : ℝ) ^ L)) (-(γ / (3 : ℝ) ^ L)))
    (hcont.intervalIntegrable (μ := volume) (-(γ / (3 : ℝ) ^ L)) (γ / (3 : ℝ) ^ L))
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-1 / (2 * (3 : ℝ) ^ L)) (γ / (3 : ℝ) ^ L))
    (hcont.intervalIntegrable (μ := volume) (γ / (3 : ℝ) ^ L) (1 / (2 * (3 : ℝ) ^ L)))
  linarith

private lemma integral_comp_three_thirds {g : ℝ → ℝ} (hg_per : Function.Periodic g 1) :
    (∫ u in (-1 / 2 : ℝ)..(-1 / 6), g (3 * u)) = (1 / 3) * ∫ v in (-1 / 2 : ℝ)..(1 / 2), g v ∧
    (∫ u in (-1 / 6 : ℝ)..(1 / 6), g (3 * u)) = (1 / 3) * ∫ v in (-1 / 2 : ℝ)..(1 / 2), g v ∧
    (∫ u in (1 / 6 : ℝ)..(1 / 2), g (3 * u)) = (1 / 3) * ∫ v in (-1 / 2 : ℝ)..(1 / 2), g v := by
  have hper_eq : ∀ s : ℝ, ∫ v in s..(s + 1), g v = ∫ v in (-1 / 2 : ℝ)..(1 / 2), g v := fun s ↦ by
    have h := hg_per.intervalIntegral_add_eq s (-1 / 2)
    have h1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rwa [h1] at h
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_comp_mul_left (f := g) (c := 3) (by norm_num), smul_eq_mul]
    have h1 : (3 : ℝ) * (-1 / 2) = -3 / 2 := by norm_num
    have h2 : (3 : ℝ) * (-1 / 6) = -3 / 2 + 1 := by norm_num
    rw [h1, h2, hper_eq (-3 / 2), ← one_div (3 : ℝ)]
  · rw [intervalIntegral.integral_comp_mul_left (f := g) (c := 3) (by norm_num), smul_eq_mul]
    have h1 : (3 : ℝ) * (-1 / 6) = -1 / 2 := by norm_num
    have h2 : (3 : ℝ) * (1 / 6) = 1 / 2 := by norm_num
    rw [h1, h2, ← one_div (3 : ℝ)]
  · rw [intervalIntegral.integral_comp_mul_left (f := g) (c := 3) (by norm_num), smul_eq_mul]
    have h1 : (3 : ℝ) * (1 / 6) = 1 / 2 := by norm_num
    have h2 : (3 : ℝ) * (1 / 2) = 1 / 2 + 1 := by norm_num
    rw [h1, h2, hper_eq (1 / 2), ← one_div (3 : ℝ)]

private lemma triadicShift_outer_thirds_le {ψ₀ : ℝ → ℝ} (hψ_cont : Continuous ψ₀)
    (hψ_per : Function.Periodic ψ₀ 1) (hψ0 : ∀ x, 0 ≤ ψ₀ x)
    {α θ : ℝ} (hψ_off : ∀ t : ℝ, 1 / 6 ≤ |t| → |t| ≤ 1 / 2 → ψ₀ (α + t) ≤ θ)
    (R n : ℕ) :
    (∫ u in (-1 / 2 : ℝ)..(-1 / 6), triadicShift ψ₀ α R (n + 1) u ≤
      (θ ^ R) ^ (n + 1) * ((1 / 3) * ∫ v in (-1 / 2 : ℝ)..(1 / 2), triadicShift ψ₀ α R n v)) ∧
    (∫ u in (1 / 6 : ℝ)..(1 / 2), triadicShift ψ₀ α R (n + 1) u ≤
      (θ ^ R) ^ (n + 1) * ((1 / 3) * ∫ v in (-1 / 2 : ℝ)..(1 / 2), triadicShift ψ₀ α R n v)) := by
  have hc_next : Continuous (triadicShift ψ₀ α R (n + 1)) :=
    triadicShift_continuous hψ_cont α R (n + 1)
  have hc_3 : Continuous fun u : ℝ ↦ triadicShift ψ₀ α R n (3 * u) :=
    (triadicShift_continuous hψ_cont α R n).comp (continuous_const.mul continuous_id)
  have hthirds := integral_comp_three_thirds (triadicShift_periodic hψ_per α R n)
  have hstep : ∀ u : ℝ, 1 / 6 ≤ |u| → |u| ≤ 1 / 2 →
      triadicShift ψ₀ α R (n + 1) u ≤ (θ ^ R) ^ (n + 1) * triadicShift ψ₀ α R n (3 * u) := by
    intro u h1 h2
    rw [triadicShift_succ, ← pow_mul]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hψ0 _) (hψ_off u h1 h2) _) (triadicShift_nonneg hψ0 α R n (3 * u))
  refine ⟨?_, ?_⟩
  · rw [← hthirds.1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num) (hc_next.intervalIntegrable _ _)
      ((continuous_const.mul hc_3).intervalIntegrable _ _) fun u hu ↦
      hstep u (by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2])
        (by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.1])
  · rw [← hthirds.2.2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num) (hc_next.intervalIntegrable _ _)
      ((continuous_const.mul hc_3).intervalIntegrable _ _) fun u hu ↦
      hstep u (by rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.1])
        (by rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2])

private lemma integral_triadicShift_le {ψ₀ : ℝ → ℝ} (hψ_cont : Continuous ψ₀)
    (hψ_per : Function.Periodic ψ₀ 1) (hψ0 : ∀ x, 0 ≤ ψ₀ x) (hψ1 : ∀ x, ψ₀ x ≤ 1)
    {α θ : ℝ} (hθ0 : 0 < θ) (hψ_off : ∀ t : ℝ, 1 / 6 ≤ |t| → |t| ≤ 1 / 2 → ψ₀ (α + t) ≤ θ)
    {R : ℕ} (hq : θ ^ R ≤ 1 / 10) (k : ℕ) :
    ∫ u in (-1 / 2 : ℝ)..(1 / 2), triadicShift ψ₀ α R k u ≤ 2 / (3 : ℝ) ^ k := by
  let q : ℝ := θ ^ R
  have hq0 : 0 ≤ q := pow_nonneg hθ0.le R
  have hrec : ∀ n : ℕ,
      ∫ u in (-1 / 2 : ℝ)..(1 / 2), triadicShift ψ₀ α R (n + 1) u ≤
        ((1 + 2 * q ^ (n + 1)) / 3) * ∫ u in (-1 / 2 : ℝ)..(1 / 2), triadicShift ψ₀ α R n u := by
    intro n
    have hc_next : Continuous (triadicShift ψ₀ α R (n + 1)) :=
      triadicShift_continuous hψ_cont α R (n + 1)
    have hc_3 : Continuous fun u : ℝ ↦ triadicShift ψ₀ α R n (3 * u) :=
      (triadicShift_continuous hψ_cont α R n).comp (continuous_const.mul continuous_id)
    have hthirds := integral_comp_three_thirds (triadicShift_periodic hψ_per α R n)
    have houter := triadicShift_outer_thirds_le hψ_cont hψ_per hψ0 hψ_off R n
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals
      (hc_next.intervalIntegrable (μ := volume) (-1 / 2) (-1 / 6))
      (hc_next.intervalIntegrable (μ := volume) (-1 / 6) (1 / 6))
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals
      (hc_next.intervalIntegrable (μ := volume) (-1 / 2) (1 / 6))
      (hc_next.intervalIntegrable (μ := volume) (1 / 6) (1 / 2))
    have hmid : ∫ u in (-1 / 6 : ℝ)..(1 / 6), triadicShift ψ₀ α R (n + 1) u ≤
        (1 / 3) * ∫ v in (-1 / 2 : ℝ)..(1 / 2), triadicShift ψ₀ α R n v := by
      rw [← hthirds.2.1]
      refine intervalIntegral.integral_mono_on (by norm_num) (hc_next.intervalIntegrable _ _)
        (hc_3.intervalIntegrable _ _) fun u _ ↦ ?_
      rw [triadicShift_succ]
      exact mul_le_of_le_one_left (triadicShift_nonneg hψ0 α R n (3 * u))
        (pow_le_one₀ (hψ0 _) (hψ1 _))
    linarith [houter.1, houter.2]
  have hind : ∀ n : ℕ, ∫ u in (-1 / 2 : ℝ)..(1 / 2), triadicShift ψ₀ α R n u ≤
      Real.exp (2 * ∑ i ∈ Finset.range n, q ^ (i + 1)) / (3 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      simp only [triadicShift_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one,
        Finset.range_zero, Finset.sum_empty, mul_zero, Real.exp_zero, pow_zero, div_one]
      norm_num
    | succ m ih =>
      have hexp : 1 + 2 * q ^ (m + 1) ≤ Real.exp (2 * q ^ (m + 1)) := by
        linarith [Real.add_one_le_exp (2 * q ^ (m + 1))]
      have hKnn : 0 ≤ ∫ u in (-1 / 2 : ℝ)..(1 / 2), triadicShift ψ₀ α R m u :=
        intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦ triadicShift_nonneg hψ0 α R m u
      calc ∫ u in (-1 / 2 : ℝ)..(1 / 2), triadicShift ψ₀ α R (m + 1) u
        _ ≤ ((1 + 2 * q ^ (m + 1)) / 3) * ∫ u in (-1 / 2 : ℝ)..(1 / 2), triadicShift ψ₀ α R m u :=
            hrec m
        _ ≤ (Real.exp (2 * q ^ (m + 1)) / 3) *
              (Real.exp (2 * ∑ i ∈ Finset.range m, q ^ (i + 1)) / (3 : ℝ) ^ m) :=
            mul_le_mul (div_le_div_of_nonneg_right hexp (by norm_num)) ih hKnn (by positivity)
        _ = Real.exp (2 * ∑ i ∈ Finset.range (m + 1), q ^ (i + 1)) / (3 : ℝ) ^ (m + 1) := by
            rw [Finset.sum_range_succ, mul_add, Real.exp_add, pow_succ]; ring
  have hsum_q : 2 * ∑ i ∈ Finset.range k, q ^ (i + 1) ≤ 1 / 2 := by
    have hsum_le := sum_pow_succ_le_div hq0 (by linarith) k
    have hq_rat : q / (1 - q) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
    rw [Real.exp_neg] at h
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
      calc (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)
        _ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ * Real.exp (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) hpos.le
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    linarith
  calc ∫ u in (-1 / 2 : ℝ)..(1 / 2), triadicShift ψ₀ α R k u
    _ ≤ Real.exp (2 * ∑ i ∈ Finset.range k, q ^ (i + 1)) / (3 : ℝ) ^ k := hind k
    _ ≤ Real.exp (1 / 2 : ℝ) / (3 : ℝ) ^ k :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hsum_q) (by positivity)
    _ ≤ 2 / (3 : ℝ) ^ k := div_le_div_of_nonneg_right hexp_half (by positivity)

private lemma outside_integral_triadicShift_le {ψ₀ : ℝ → ℝ} (hψ_cont : Continuous ψ₀)
    (hψ_per : Function.Periodic ψ₀ 1) (hψ0 : ∀ x, 0 ≤ ψ₀ x) (hψ1 : ∀ x, ψ₀ x ≤ 1)
    {α θ : ℝ} (hθ0 : 0 < θ) (hψ_off : ∀ t : ℝ, 1 / 6 ≤ |t| → |t| ≤ 1 / 2 → ψ₀ (α + t) ≤ θ)
    {R : ℕ} (hq : θ ^ R ≤ 1 / 10) (k : ℕ) :
    (∫ u in (-1 / 2 : ℝ)..(-1 / (2 * (3 : ℝ) ^ k)), triadicShift ψ₀ α R k u) +
      (∫ u in (1 / (2 * (3 : ℝ) ^ k))..(1 / 2 : ℝ), triadicShift ψ₀ α R k u) ≤
      8 * θ ^ R / (3 : ℝ) ^ k := by
  let q : ℝ := θ ^ R
  have hq0 : 0 ≤ q := pow_nonneg hθ0.le R
  let O : ℕ → ℝ := fun n ↦
    (∫ u in (-1 / 2 : ℝ)..(-1 / (2 * (3 : ℝ) ^ n)), triadicShift ψ₀ α R n u) +
      (∫ u in (1 / (2 * (3 : ℝ) ^ n))..(1 / 2 : ℝ), triadicShift ψ₀ α R n u)
  have hrec : ∀ n : ℕ, O (n + 1) ≤ (4 / (3 : ℝ) ^ (n + 1)) * q ^ (n + 1) + (1 / 3) * O n := by
    intro n
    have hc_next : Continuous (triadicShift ψ₀ α R (n + 1)) :=
      triadicShift_continuous hψ_cont α R (n + 1)
    have hc_3 : Continuous fun u : ℝ ↦ triadicShift ψ₀ α R n (3 * u) :=
      (triadicShift_continuous hψ_cont α R n).comp (continuous_const.mul continuous_id)
    have hKn := integral_triadicShift_le hψ_cont hψ_per hψ0 hψ1 hθ0 hψ_off hq n
    have houter := triadicShift_outer_thirds_le hψ_cont hψ_per hψ0 hψ_off R n
    have h1le3n : (1 : ℝ) ≤ (3 : ℝ) ^ n := by exact_mod_cast Nat.one_le_pow n 3 (by decide)
    have h3n_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
    have hstep_le : 1 / (2 * (3 : ℝ) ^ (n + 1)) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num), pow_succ]; linarith
    have hsp_l := intervalIntegral.integral_add_adjacent_intervals
      (hc_next.intervalIntegrable (μ := volume) (-1 / 2) (-1 / 6))
      (hc_next.intervalIntegrable (μ := volume) (-1 / 6) (-1 / (2 * (3 : ℝ) ^ (n + 1))))
    have hsp_r := intervalIntegral.integral_add_adjacent_intervals
      (hc_next.intervalIntegrable (μ := volume) (1 / (2 * (3 : ℝ) ^ (n + 1))) (1 / 6))
      (hc_next.intervalIntegrable (μ := volume) (1 / 6) (1 / 2))
    have houter_bd : q ^ (n + 1) * ((1 / 3) * ∫ v in (-1 / 2 : ℝ)..(1 / 2),
        triadicShift ψ₀ α R n v) ≤ (2 / (3 : ℝ) ^ (n + 1)) * q ^ (n + 1) := by
      calc q ^ (n + 1) * ((1 / 3) * ∫ v in (-1 / 2 : ℝ)..(1 / 2), triadicShift ψ₀ α R n v)
        _ ≤ q ^ (n + 1) * ((1 / 3) * (2 / (3 : ℝ) ^ n)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hKn (by norm_num)) (pow_nonneg hq0 _)
        _ = (2 / (3 : ℝ) ^ (n + 1)) * q ^ (n + 1) := by rw [pow_succ]; ring
    have hinner_l : ∫ u in (-1 / 6 : ℝ)..(-1 / (2 * (3 : ℝ) ^ (n + 1))),
        triadicShift ψ₀ α R (n + 1) u ≤
        (1 / 3) * ∫ v in (-1 / 2 : ℝ)..(-1 / (2 * (3 : ℝ) ^ n)), triadicShift ψ₀ α R n v := by
      have hsub : ∫ u in (-1 / 6 : ℝ)..(-1 / (2 * (3 : ℝ) ^ (n + 1))),
          triadicShift ψ₀ α R n (3 * u) =
          (1 / 3) * ∫ v in (-1 / 2 : ℝ)..(-1 / (2 * (3 : ℝ) ^ n)), triadicShift ψ₀ α R n v := by
        rw [intervalIntegral.integral_comp_mul_left (f := triadicShift ψ₀ α R n) (c := 3)
          (by norm_num), smul_eq_mul, ← one_div (3 : ℝ)]
        have h1 : (3 : ℝ) * (-1 / 6) = -1 / 2 := by norm_num
        have h2 : (3 : ℝ) * (-1 / (2 * (3 : ℝ) ^ (n + 1))) = -1 / (2 * (3 : ℝ) ^ n) := by
          rw [pow_succ]; field_simp [h3n_pos.ne']
        rw [h1, h2]
      rw [← hsub]
      refine intervalIntegral.integral_mono_on
        (by rw [neg_div, neg_div, neg_le_neg_iff]; exact hstep_le)
        (hc_next.intervalIntegrable _ _) (hc_3.intervalIntegrable _ _) fun u _ ↦ ?_
      rw [triadicShift_succ]
      exact mul_le_of_le_one_left (triadicShift_nonneg hψ0 α R n (3 * u))
        (pow_le_one₀ (hψ0 _) (hψ1 _))
    have hinner_r : ∫ u in (1 / (2 * (3 : ℝ) ^ (n + 1)))..(1 / 6 : ℝ),
        triadicShift ψ₀ α R (n + 1) u ≤
        (1 / 3) * ∫ v in (1 / (2 * (3 : ℝ) ^ n))..(1 / 2 : ℝ), triadicShift ψ₀ α R n v := by
      have hsub : ∫ u in (1 / (2 * (3 : ℝ) ^ (n + 1)))..(1 / 6 : ℝ),
          triadicShift ψ₀ α R n (3 * u) =
          (1 / 3) * ∫ v in (1 / (2 * (3 : ℝ) ^ n))..(1 / 2 : ℝ), triadicShift ψ₀ α R n v := by
        rw [intervalIntegral.integral_comp_mul_left (f := triadicShift ψ₀ α R n) (c := 3)
          (by norm_num), smul_eq_mul, ← one_div (3 : ℝ)]
        have h1 : (3 : ℝ) * (1 / (2 * (3 : ℝ) ^ (n + 1))) = 1 / (2 * (3 : ℝ) ^ n) := by
          rw [pow_succ]; field_simp [h3n_pos.ne']
        have h2 : (3 : ℝ) * (1 / 6) = 1 / 2 := by norm_num
        rw [h1, h2]
      rw [← hsub]
      refine intervalIntegral.integral_mono_on hstep_le (hc_next.intervalIntegrable _ _)
        (hc_3.intervalIntegrable _ _) fun u _ ↦ ?_
      rw [triadicShift_succ]
      exact mul_le_of_le_one_left (triadicShift_nonneg hψ0 α R n (3 * u))
        (pow_le_one₀ (hψ0 _) (hψ1 _))
    dsimp only [O, q] at houter_bd ⊢
    have h42 : (4 / (3 : ℝ) ^ (n + 1)) * (θ ^ R) ^ (n + 1) =
        2 * ((2 / (3 : ℝ) ^ (n + 1)) * (θ ^ R) ^ (n + 1)) := by ring
    linarith [houter.1, houter.2, h42]
  have hind : ∀ n : ℕ, O n ≤ (4 / (3 : ℝ) ^ n) * ∑ i ∈ Finset.range n, q ^ (i + 1) := by
    intro n
    induction n with
    | zero => dsimp only [O]; simp [pow_zero]
    | succ m ih =>
      calc O (m + 1)
        _ ≤ (4 / (3 : ℝ) ^ (m + 1)) * q ^ (m + 1) + (1 / 3) * O m := hrec m
        _ ≤ (4 / (3 : ℝ) ^ (m + 1)) * q ^ (m + 1) +
              (1 / 3) * ((4 / (3 : ℝ) ^ m) * ∑ i ∈ Finset.range m, q ^ (i + 1)) := by linarith
        _ = (4 / (3 : ℝ) ^ (m + 1)) * ∑ i ∈ Finset.range (m + 1), q ^ (i + 1) := by
            rw [Finset.sum_range_succ, pow_succ]; ring
  have hsum_q : ∑ i ∈ Finset.range k, q ^ (i + 1) ≤ 2 * q := by
    have hsum_le := sum_pow_succ_le_div hq0 (by linarith) k
    have h2 : q / (1 - q) ≤ 2 * q := by rw [div_le_iff₀ (by linarith)]; nlinarith
    exact le_trans hsum_le h2
  calc O k ≤ (4 / (3 : ℝ) ^ k) * ∑ i ∈ Finset.range k, q ^ (i + 1) := hind k
    _ ≤ (4 / (3 : ℝ) ^ k) * (2 * q) := mul_le_mul_of_nonneg_left hsum_q (by positivity)
    _ = 8 * θ ^ R / (3 : ℝ) ^ k := by dsimp only [q]; ring

private lemma abs_fin_prod_sub_le {m : ℕ} {a b : Fin m → ℝ} {M κ : ℝ}
    (hM : 1 ≤ M) (hκ : 0 ≤ κ) (ha : ∀ i, |a i| ≤ M) (hb : ∀ i, |b i| ≤ M)
    (hd : ∀ i, |a i - b i| ≤ κ) :
    |(∏ i : Fin m, a i) - ∏ i : Fin m, b i| ≤ (m : ℝ) * M ^ m * κ := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hP_sub : |(∏ i : Fin k, a i.castSucc) - ∏ i : Fin k, b i.castSucc| ≤
        (k : ℝ) * M ^ k * κ :=
      ih (fun i ↦ ha i.castSucc) (fun i ↦ hb i.castSucc) (fun i ↦ hd i.castSucc)
    have hPb : |∏ i : Fin k, b i.castSucc| ≤ M ^ k := by
      rw [Finset.abs_prod]
      calc ∏ i : Fin k, |b i.castSucc| ≤ ∏ _i : Fin k, M :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hb i.castSucc
        _ = M ^ k := by simp
    have hident : (∏ i : Fin k, a i.castSucc) * a (Fin.last k) -
        (∏ i : Fin k, b i.castSucc) * b (Fin.last k) =
        ((∏ i : Fin k, a i.castSucc) - ∏ i : Fin k, b i.castSucc) * a (Fin.last k) +
          (∏ i : Fin k, b i.castSucc) * (a (Fin.last k) - b (Fin.last k)) := by ring
    rw [hident]
    have hMk : M ^ k ≤ M ^ (k + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by linarith) k) hM
    calc |((∏ i : Fin k, a i.castSucc) - ∏ i : Fin k, b i.castSucc) * a (Fin.last k) +
            (∏ i : Fin k, b i.castSucc) * (a (Fin.last k) - b (Fin.last k))|
      _ ≤ |((∏ i : Fin k, a i.castSucc) - ∏ i : Fin k, b i.castSucc) * a (Fin.last k)| +
            |(∏ i : Fin k, b i.castSucc) * (a (Fin.last k) - b (Fin.last k))| := abs_add_le _ _
      _ = |(∏ i : Fin k, a i.castSucc) - ∏ i : Fin k, b i.castSucc| * |a (Fin.last k)| +
            |∏ i : Fin k, b i.castSucc| * |a (Fin.last k) - b (Fin.last k)| := by
          rw [abs_mul, abs_mul]
      _ ≤ ((k : ℝ) * M ^ k * κ) * M + M ^ k * κ :=
          add_le_add (mul_le_mul hP_sub (ha _) (abs_nonneg _) (by positivity))
            (mul_le_mul hPb (hd _) (abs_nonneg _) (pow_nonneg (by linarith) k))
      _ ≤ (k : ℝ) * M ^ (k + 1) * κ + M ^ (k + 1) * κ := by
          have h1 : ((k : ℝ) * M ^ k * κ) * M = (k : ℝ) * M ^ (k + 1) * κ := by
            rw [pow_succ]; ring
          have h2 : M ^ k * κ ≤ M ^ (k + 1) * κ := mul_le_mul_of_nonneg_right hMk hκ
          linarith
      _ = ((k + 1 : ℕ) : ℝ) * M ^ (k + 1) * κ := by push_cast; ring

private lemma fin_prod_list_get {α : Type*} (l : List α) (f : α → ℝ) :
    (∏ i : Fin l.length, f (l.get i)) = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons]
    change (∏ i : Fin (xs.length + 1), f ((x :: xs).get i)) = _
    rw [Fin.prod_univ_succ]
    simpa only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ] using congrArg (f x * ·) ih

private def triadicScales (L R K : ℕ) : List ℕ :=
  ((List.range L).map fun j ↦ List.replicate (K * R * (L - j)) (3 ^ j)).flatten

private lemma prod_triadicScales (L R K : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    (∏ i : Fin (triadicScales L R K).length, g (((triadicScales L R K).get i : ℝ) * x)) =
      triadicProd (fun y ↦ g y ^ K) R L x := by
  rw [fin_prod_list_get (triadicScales L R K) (fun m : ℕ ↦ g ((m : ℝ) * x))]
  unfold triadicScales triadicProd
  rw [List.map_flatten, List.prod_flatten, List.map_map, List.map_map]
  have hfn : ∀ j : ℕ, ((List.replicate (K * R * (L - j)) (3 ^ j)).map
      (fun m : ℕ ↦ g ((m : ℝ) * x))).prod = (g ((3 : ℝ) ^ j * x) ^ K) ^ (R * (L - j)) := by
    intro j
    rw [List.map_replicate, List.prod_replicate, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_assoc]
  have hmap : ((List.range L).map ((List.prod ∘ List.map fun m : ℕ ↦ g ((m : ℝ) * x)) ∘
      fun j ↦ List.replicate (K * R * (L - j)) (3 ^ j))) =
      (List.range L).map (fun j ↦ (g ((3 : ℝ) ^ j * x) ^ K) ^ (R * (L - j))) :=
    List.map_congr_left fun j _ ↦ hfn j
  rw [hmap]
  have hprod_range : ∀ n : ℕ, ∀ F : ℕ → ℝ,
      ((List.range n).map F).prod = ∏ j ∈ Finset.range n, F j := by
    intro n F
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, ih, Finset.prod_range_succ]
  exact hprod_range L _

private lemma taylorIdempotent_of_triadicProd_gap {p α ε ε' δ : ℝ} {ψ₀ : ℝ → ℝ}
    (hp : 0 < p) (hψ_cont : Continuous ψ₀) (hψ0 : ∀ x, 0 ≤ ψ₀ x) (hψ1 : ∀ x, ψ₀ x ≤ 1)
    (happrox : ∀ κ > 0, ∃ S : Finset (ℕ × ℕ × ℕ), S.Nonempty ∧
      Set.InjOn Prod.snd (S : Set (ℕ × ℕ × ℕ)) ∧
      ∃ K : ℕ, 1 ≤ K ∧ ∃ A : ℝ, 0 < A ∧
        ∀ x : ℝ, |(A⁻¹ * avgRpow3 S p x) ^ K - ψ₀ x| < κ)
    (hε'_pos : 0 < ε') (hε'_le : ε' ≤ ε) (hε'_half : ε' ≤ 1 / 2)
    (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2) {E : Set ℝ} (hE : MeasurableSet E)
    (N R L : ℕ)
    (hgap : 0 < (∫ x in E ∩ Set.Icc (α - δ) (α + δ), triadicProd ψ₀ R L x) -
      (1 - ε') * ∫ x in (0 : ℝ)..1, triadicProd ψ₀ R L x) :
    ∃ H : Finset ℕ, H.Nonempty ∧ HasFreqGapsGt N H ∧
      (1 - ε) * (∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p) <
        ∫ x in E ∩ Set.Icc (α - δ) (α + δ),
          ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p := by
  let Ψ : ℝ → ℝ := triadicProd ψ₀ R L
  let Iδ : Set ℝ := Set.Icc (α - δ) (α + δ)
  let I : ℝ := ∫ x in (0 : ℝ)..1, Ψ x
  let J : ℝ := ∫ x in E ∩ Iδ, Ψ x
  let gap : ℝ := J - (1 - ε') * I
  have hΨ_cont : Continuous Ψ := triadicProd_continuous hψ_cont R L
  let l₁ : List ℕ := triadicScales L R 1
  let Mexp : ℕ := l₁.length
  let κ : ℝ := min 1 (gap / (6 * ((Mexp : ℝ) * (2 : ℝ) ^ Mexp + 1)))
  have hκ_pos : 0 < κ := lt_min zero_lt_one (by positivity)
  obtain ⟨S, hS, hS_inj, K, _, A, hA_pos, hφ_close⟩ := happrox κ hκ_pos
  let φ : ℝ → ℝ := fun x ↦ (A⁻¹ * avgRpow3 S p x) ^ K
  have hφ_cont : Continuous φ :=
    (continuous_const.mul (continuous_avgRpow3 S hp.le)).pow K
  have hprod_close : ∀ x : ℝ, |triadicProd φ R L x - Ψ x| ≤ gap / 6 := by
    intro x
    have h1 := prod_triadicScales L R 1 φ x
    have h2 := prod_triadicScales L R 1 ψ₀ x
    simp only [pow_one] at h1 h2
    dsimp only [Ψ]
    rw [← h1, ← h2]
    have hκ1 : κ ≤ 1 := min_le_left _ _
    have hbd := abs_fin_prod_sub_le (M := 2) (κ := κ) (by norm_num) hκ_pos.le
      (fun i ↦ by
        have hcl := hφ_close (((l₁.get i : ℝ) * x))
        have h0 := hψ0 (((l₁.get i : ℝ) * x))
        have h1' := hψ1 (((l₁.get i : ℝ) * x))
        rw [abs_le]; constructor <;> linarith [(abs_lt.mp hcl).1, (abs_lt.mp hcl).2])
      (fun i ↦ by
        rw [abs_of_nonneg (hψ0 _)]; linarith [hψ1 (((l₁.get i : ℝ) * x))])
      (fun i ↦ (hφ_close (((l₁.get i : ℝ) * x))).le)
    have hκ_le : κ ≤ gap / (6 * ((Mexp : ℝ) * (2 : ℝ) ^ Mexp + 1)) := min_le_right _ _
    have hden : 0 < (Mexp : ℝ) * (2 : ℝ) ^ Mexp + 1 := by positivity
    calc |(∏ i : Fin Mexp, φ ((l₁.get i : ℝ) * x)) - ∏ i : Fin Mexp, ψ₀ ((l₁.get i : ℝ) * x)|
      _ ≤ (Mexp : ℝ) * (2 : ℝ) ^ Mexp * κ := hbd
      _ ≤ ((Mexp : ℝ) * (2 : ℝ) ^ Mexp + 1) *
            (gap / (6 * ((Mexp : ℝ) * (2 : ℝ) ^ Mexp + 1))) :=
          mul_le_mul (by linarith) hκ_le hκ_pos.le (by positivity)
      _ = gap / 6 := by field_simp [hden.ne']
  let lK : List ℕ := triadicScales L R K
  let n : ℕ := lK.length
  let s : Fin n → ℕ := fun t ↦ lK.get t
  let Φ : ℝ → ℝ := fun x ↦ ∏ t : Fin n, avgRpow3 S p ((s t : ℝ) * x)
  have hΦ_eq : ∀ x : ℝ, triadicProd φ R L x = (A ^ n)⁻¹ * Φ x := fun x ↦ by
    have h := prod_triadicScales L R K (fun y ↦ A⁻¹ * avgRpow3 S p y) x
    rw [← h]
    dsimp only [Φ, s, n, lK]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  have hcont_tφ : Continuous (triadicProd φ R L) := triadicProd_continuous hφ_cont R L
  have hI_app : |(∫ x in (0 : ℝ)..1, triadicProd φ R L x) - I| ≤ gap / 6 := by
    dsimp only [I]
    rw [← intervalIntegral.integral_sub (hcont_tφ.intervalIntegrable 0 1)
      (hΨ_cont.intervalIntegrable 0 1)]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := gap / 6) (f := fun x ↦ triadicProd φ R L x - Ψ x) fun x _ ↦ by
        rw [Real.norm_eq_abs]; exact hprod_close x
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hb
  have hJ_app : |(∫ x in E ∩ Iδ, triadicProd φ R L x) - J| ≤ gap / 6 := by
    dsimp only [J]
    have hint1 : IntegrableOn (triadicProd φ R L) (E ∩ Iδ) :=
      hcont_tφ.integrableOn_Icc.mono_set Set.inter_subset_right
    have hint2 : IntegrableOn Ψ (E ∩ Iδ) :=
      hΨ_cont.integrableOn_Icc.mono_set Set.inter_subset_right
    rw [← integral_sub hint1 hint2]
    have hvol_le : (volume (E ∩ Iδ)).toReal ≤ 1 := by
      have hfin : volume Iδ ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
      have hmono := ENNReal.toReal_mono hfin (measure_mono (Set.inter_subset_right (s := E)))
      have hIδ_vol : (volume Iδ).toReal = 2 * δ := by
        dsimp only [Iδ]; rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
      linarith
    have hfinE : volume (E ∩ Iδ) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.inter_subset_right)
    have hnorm : |∫ x in E ∩ Iδ, (triadicProd φ R L x - Ψ x)| ≤
        ∫ x in E ∩ Iδ, |triadicProd φ R L x - Ψ x| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (f := fun x ↦ triadicProd φ R L x - Ψ x)
    have hmono := setIntegral_mono_on (hint1.sub hint2).abs
      (integrableOn_const (hs := hfinE)) (hE.inter measurableSet_Icc) fun x _ ↦ hprod_close x
    simp only [setIntegral_const, smul_eq_mul, Measure.real_def] at hmono
    calc |∫ x in E ∩ Iδ, (triadicProd φ R L x - Ψ x)|
      _ ≤ (volume (E ∩ Iδ)).toReal * (gap / 6) := le_trans hnorm hmono
      _ ≤ 1 * (gap / 6) := mul_le_mul_of_nonneg_right hvol_le (by positivity)
      _ = gap / 6 := one_mul _
  have hIΦ_eq : (∫ x in (0 : ℝ)..1, triadicProd φ R L x) = (A ^ n)⁻¹ * ∫ x in (0 : ℝ)..1, Φ x := by
    simp_rw [hΦ_eq, intervalIntegral.integral_const_mul]
  have hJΦ_eq : (∫ x in E ∩ Iδ, triadicProd φ R L x) = (A ^ n)⁻¹ * ∫ x in E ∩ Iδ, Φ x := by
    simp_rw [hΦ_eq, integral_const_mul]
  have hAn_pos : 0 < A ^ n := pow_pos hA_pos n
  have hΦ_gap : A ^ n * (gap / 2) <
      (∫ x in E ∩ Iδ, Φ x) - (1 - ε') * ∫ x in (0 : ℝ)..1, Φ x := by
    have hscaled : gap / 2 < (A ^ n)⁻¹ * ((∫ x in E ∩ Iδ, Φ x) -
        (1 - ε') * ∫ x in (0 : ℝ)..1, Φ x) := by
      rw [mul_sub, ← hJΦ_eq, ← mul_left_comm, ← hIΦ_eq]
      have hIa := abs_le.mp hI_app
      have hJa := abs_le.mp hJ_app
      have h1m_I : (1 - ε') * (∫ x in (0 : ℝ)..1, triadicProd φ R L x) ≤
          (1 - ε') * I + gap / 6 := by
        have hstep1 : (1 - ε') * (∫ x in (0 : ℝ)..1, triadicProd φ R L x) ≤
            (1 - ε') * (I + gap / 6) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have hstep2 : (1 - ε') * (gap / 6) ≤ gap / 6 :=
          mul_le_of_le_one_left (by positivity) (by linarith)
        linarith
      dsimp only [gap] at h1m_I ⊢
      linarith
    have hmul := mul_lt_mul_of_pos_left hscaled hAn_pos
    rwa [← mul_assoc, mul_inv_cancel₀ hAn_pos.ne', one_mul] at hmul
  let τ : ℝ := A ^ n * (gap / 4)
  have hτ_pos : 0 < τ := by positivity
  obtain ⟨H, hH_ne, hH_gap, hE_app, h01_app⟩ :=
    exists_taylorIdempotent_approx_prod_avgRpow3 hS hS_inj hp s N hδ0 hE hτ_pos
  refine ⟨H, hH_ne, hH_gap, ?_⟩
  have hIH_nn : 0 ≤ ∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have h1 : (1 - ε) * (∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p) ≤
      (1 - ε') * (∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p) :=
    mul_le_mul_of_nonneg_right (by linarith) hIH_nn
  have hEa := abs_lt.mp hE_app
  have h01a := abs_lt.mp h01_app
  have h1m_H : (1 - ε') * (∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p) ≤
      (1 - ε') * (∫ x in (0 : ℝ)..1, Φ x) + τ := by
    have hstep1 : (1 - ε') * (∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p) ≤
        (1 - ε') * ((∫ x in (0 : ℝ)..1, Φ x) + τ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hstep2 : (1 - ε') * τ ≤ τ := mul_le_of_le_one_left hτ_pos.le (by linarith)
    linarith
  dsimp only [Iδ, Φ, τ] at hΦ_gap hEa h1m_H ⊢
  linarith

/-- **Triadic peaking amplification criterion**: if $\psi_0 : \mathbb{R} \to [0, 1]$ is continuous
and $1$-periodic with $2\alpha \in \mathbb{Z}$, strict off-center contraction
$\psi_0(\alpha + t) \le \theta < 1$ on $1/6 \le |t| \le 1/2$, a Hölder lower bound
$1 - C |t|^\beta \le \psi_0(\alpha + t)$ on $|t| \le 1/2$, and uniform approximation by
normalized powers of `AddCircle.avgRpow3`, then full gap-idempotent $L^p$ peaking holds at
$(p, \alpha)$. -/
theorem gapPeaking_of_uniform_approx_profile {p α : ℝ} (hp : 0 < p)
    (hα_half : ∃ z : ℤ, 2 * α = (z : ℝ))
    {ψ₀ : ℝ → ℝ} (hψ_cont : Continuous ψ₀) (hψ_per : Function.Periodic ψ₀ 1)
    (hψ0 : ∀ x, 0 ≤ ψ₀ x) (hψ1 : ∀ x, ψ₀ x ≤ 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hψ_off : ∀ t : ℝ, 1 / 6 ≤ |t| → |t| ≤ 1 / 2 → ψ₀ (α + t) ≤ θ)
    {C β : ℝ} (hC : 0 < C) (hβ : 0 < β)
    (hψ_near : ∀ t : ℝ, |t| ≤ 1 / 2 → 1 - C * |t| ^ β ≤ ψ₀ (α + t))
    (happrox : ∀ κ > 0, ∃ S : Finset (ℕ × ℕ × ℕ), S.Nonempty ∧
      Set.InjOn Prod.snd (S : Set (ℕ × ℕ × ℕ)) ∧
      ∃ K : ℕ, 1 ≤ K ∧ ∃ A : ℝ, 0 < A ∧
        ∀ x : ℝ, |(A⁻¹ * avgRpow3 S p x) ^ K - ψ₀ x| < κ) :
    0 < p ∧
      ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ δ₀ > 0, ∃ η > 0,
          ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ₀ →
            ∀ (N : ℕ) ⦃E : Set ℝ⦄, MeasurableSet E →
              ENNReal.ofReal (2 * (1 - η) * δ) <
                volume (E ∩ Set.Icc (α - δ) (α + δ)) →
              ∃ H : Finset ℕ, H.Nonempty ∧ HasFreqGapsGt N H ∧
                (1 - ε) * (∫ x in (0 : ℝ)..1, ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p) <
                  ∫ x in E ∩ Set.Icc (α - δ) (α + δ),
                    ‖taylorIdempotent H (x : UnitAddCircle)‖ ^ p := by
  refine ⟨hp, fun ε hε ↦ ?_⟩
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_half : ε' ≤ 1 / 2 := min_le_right _ _
  let r : ℝ := (3 : ℝ) ^ (-β)
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let Sβ : ℝ := r / (1 - r) ^ 2
  have hSβ : 0 < Sβ := div_pos hr0 (sq_pos_of_pos (by linarith))
  have ha_pos : 0 < -Real.log θ := neg_pos.mpr (Real.log_neg hθ0 hθ1)
  have hbase0 : 0 < 2 * C * Sβ := by positivity
  have htend_poly : Tendsto (fun R : ℕ ↦ ((R : ℝ) ^ β⁻¹) * θ ^ R) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero β⁻¹ (-Real.log θ) ha_pos).comp
      tendsto_natCast_atTop_atTop
    refine h0.congr fun R ↦ ?_
    simp only [Function.comp_apply, neg_neg, ← Real.rpow_natCast θ R,
      Real.rpow_def_of_pos hθ0, mul_comm (Real.log θ)]
  have htend_pow : Tendsto (fun R : ℕ ↦ θ ^ R) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1
  have hev1 : ∀ᶠ R : ℕ in atTop, θ ^ R < min (1 / 10) (ε' / 64) :=
    htend_pow.eventually (gt_mem_nhds (lt_min (by norm_num) (by linarith)))
  have hthresh : 0 < ε' / (32 * (2 * C * Sβ) ^ β⁻¹) := by positivity
  have hev2 : ∀ᶠ R : ℕ in atTop, ((R : ℝ) ^ β⁻¹) * θ ^ R < ε' / (32 * (2 * C * Sβ) ^ β⁻¹) :=
    htend_poly.eventually (gt_mem_nhds hthresh)
  have hev3 : ∀ᶠ R : ℕ in atTop, 1 ≤ R := eventually_ge_atTop 1
  obtain ⟨R, hR1, hR_pow, hR_poly⟩ := (hev3.and (hev1.and hev2)).exists
  have hq_le : θ ^ R ≤ 1 / 10 := (lt_of_lt_of_le hR_pow (min_le_left _ _)).le
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hR1)
  let γ : ℝ := min (1 / 2) ((2 * C * (R : ℝ) * Sβ) ^ (-β⁻¹))
  have hγ_pos : 0 < γ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have h8q_lt : 8 * θ ^ R < (ε' / 4) * γ := by
    have h1 : 8 * θ ^ R < (ε' / 4) * (1 / 2) := by
      linarith [lt_of_lt_of_le hR_pow (min_le_right _ _)]
    have h2 : 8 * θ ^ R < (ε' / 4) * (2 * C * (R : ℝ) * Sβ) ^ (-β⁻¹) := by
      have hfac : (2 * C * (R : ℝ) * Sβ) ^ (-β⁻¹) =
          ((2 * C * Sβ) ^ β⁻¹ * (R : ℝ) ^ β⁻¹)⁻¹ := by
        rw [show 2 * C * (R : ℝ) * Sβ = (2 * C * Sβ) * (R : ℝ) by ring,
          Real.rpow_neg (by positivity), Real.mul_rpow hbase0.le hR_pos.le]
      rw [hfac, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
      have hmul := mul_lt_mul_of_pos_left hR_poly (show (0 : ℝ) < 8 * (2 * C * Sβ) ^ β⁻¹ by
        positivity)
      have hsimp : 8 * (2 * C * Sβ) ^ β⁻¹ * (ε' / (32 * (2 * C * Sβ) ^ β⁻¹)) = ε' / 4 := by
        field_simp [(Real.rpow_pos_of_pos hbase0 _).ne']
        ring
      linarith
    dsimp only [γ]
    rw [mul_min_of_nonneg _ _ (by positivity)]
    exact lt_min h1 h2
  let η : ℝ := min (1 / 2) (ε' * γ / 12)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  refine ⟨1 / 2, by norm_num, η, hη_pos, fun δ hδ0 hδ_half N E hE hvol ↦ ?_⟩
  have hex_L : ∃ n : ℕ, 1 ≤ n ∧ 1 / (2 * (3 : ℝ) ^ n) ≤ δ := by
    have ht : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num)
          (by norm_num)).const_mul (1 / 2 : ℝ)
    obtain ⟨n, hn1, hlt⟩ := ((eventually_ge_atTop 1).and (ht.eventually (gt_mem_nhds hδ0))).exists
    refine ⟨n, hn1, ?_⟩
    have heq : 1 / (2 * (3 : ℝ) ^ n) = (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ n := by
      rw [one_div_pow]; ring
    linarith
  let L : ℕ := Nat.find hex_L
  have hL_spec : 1 ≤ L ∧ 1 / (2 * (3 : ℝ) ^ L) ≤ δ := Nat.find_spec hex_L
  have hL1 : 1 ≤ L := hL_spec.1
  have hδ_ge : 1 / (2 * (3 : ℝ) ^ L) ≤ δ := hL_spec.2
  have hδ_lt : δ < 3 / (2 * (3 : ℝ) ^ L) := by
    by_cases hL_eq : L = 1
    · rw [hL_eq]; norm_num; linarith
    · have hLm1_ge : 1 ≤ L - 1 := by omega
      have hnot := Nat.find_min hex_L (show L - 1 < L by omega)
      push Not at hnot
      have hgt := hnot hLm1_ge
      have heq : 1 / (2 * (3 : ℝ) ^ (L - 1)) = 3 / (2 * (3 : ℝ) ^ L) := by
        have h3L : (3 : ℝ) ^ L = (3 : ℝ) ^ (L - 1) * 3 := by
          rw [← pow_succ, Nat.sub_add_cancel hL1]
        rw [h3L]; field_simp [(by positivity : (0 : ℝ) < (3 : ℝ) ^ (L - 1)).ne']
      linarith
  let Ψ : ℝ → ℝ := triadicProd ψ₀ R L
  have hΨ_cont : Continuous Ψ := triadicProd_continuous hψ_cont R L
  have hΨ_per : Function.Periodic Ψ 1 := triadicProd_periodic hψ_per R L
  have hΨ0 : ∀ x, 0 ≤ Ψ x := fun x ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg (hψ0 _) _
  have hΨ1 : ∀ x, Ψ x ≤ 1 := fun x ↦
    Finset.prod_le_one₀ (fun _ _ ↦ pow_nonneg (hψ0 _) _) fun _ _ ↦ pow_le_one₀ (hψ0 _) (hψ1 _)
  let I : ℝ := ∫ x in (0 : ℝ)..1, Ψ x
  let Iδ : Set ℝ := Set.Icc (α - δ) (α + δ)
  let J : ℝ := ∫ x in E ∩ Iδ, Ψ x
  have hI_shift : I = ∫ u in (-1 / 2 : ℝ)..(1 / 2), triadicShift ψ₀ α R L u := by
    have hper_eq : I = ∫ x in (α - 1 / 2)..(α + 1 / 2), Ψ x := by
      have h := hΨ_per.intervalIntegral_add_eq 0 (α - 1 / 2)
      have h1 : (0 : ℝ) + 1 = 1 := by norm_num
      have h2 : α - 1 / 2 + 1 = α + 1 / 2 := by ring
      rwa [h1, h2] at h
    rw [hper_eq]
    have hcomp := intervalIntegral.integral_comp_add_left (f := Ψ) α (a := -1 / 2) (b := 1 / 2)
    have ha1 : α + (-1 / 2 : ℝ) = α - 1 / 2 := by ring
    rw [ha1] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦
      triadicProd_eq_triadicShift hψ_per hα_half R L u
  have hcore_ge : γ / (3 : ℝ) ^ L ≤
      ∫ u in (-1 / (2 * (3 : ℝ) ^ L))..(1 / (2 * (3 : ℝ) ^ L)), triadicShift ψ₀ α R L u :=
    core_integral_triadicShift_ge hψ_cont hψ0 hC hβ hψ_near hR1 L
  have hout_le :
      (∫ u in (-1 / 2 : ℝ)..(-1 / (2 * (3 : ℝ) ^ L)), triadicShift ψ₀ α R L u) +
        (∫ u in (1 / (2 * (3 : ℝ) ^ L))..(1 / 2 : ℝ), triadicShift ψ₀ α R L u) ≤
        8 * θ ^ R / (3 : ℝ) ^ L :=
    outside_integral_triadicShift_le hψ_cont hψ_per hψ0 hψ1 hθ0 hψ_off hq_le L
  have hc_sh : Continuous (triadicShift ψ₀ α R L) := triadicShift_continuous hψ_cont α R L
  have hI_split : I =
      (∫ u in (-1 / 2 : ℝ)..(-1 / (2 * (3 : ℝ) ^ L)), triadicShift ψ₀ α R L u) +
      (∫ u in (-1 / (2 * (3 : ℝ) ^ L))..(1 / (2 * (3 : ℝ) ^ L)), triadicShift ψ₀ α R L u) +
      (∫ u in (1 / (2 * (3 : ℝ) ^ L))..(1 / 2 : ℝ), triadicShift ψ₀ α R L u) := by
    rw [hI_shift]
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals
      (hc_sh.intervalIntegrable (μ := volume) (-1 / 2) (-1 / (2 * (3 : ℝ) ^ L)))
      (hc_sh.intervalIntegrable (μ := volume) (-1 / (2 * (3 : ℝ) ^ L)) (1 / (2 * (3 : ℝ) ^ L)))
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals
      (hc_sh.intervalIntegrable (μ := volume) (-1 / 2) (1 / (2 * (3 : ℝ) ^ L)))
      (hc_sh.intervalIntegrable (μ := volume) (1 / (2 * (3 : ℝ) ^ L)) (1 / 2))
    linarith
  have h3L_pos : (0 : ℝ) < (3 : ℝ) ^ L := by positivity
  have h1le3L : (1 : ℝ) ≤ (3 : ℝ) ^ L := by exact_mod_cast Nat.one_le_pow L 3 (by decide)
  have hI_ge_core : γ / (3 : ℝ) ^ L ≤ I := by
    have hnn1 : 0 ≤ ∫ u in (-1 / 2 : ℝ)..(-1 / (2 * (3 : ℝ) ^ L)), triadicShift ψ₀ α R L u :=
      intervalIntegral.integral_nonneg (by
        rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith)
        fun u _ ↦ triadicShift_nonneg hψ0 α R L u
    have hnn2 : 0 ≤ ∫ u in (1 / (2 * (3 : ℝ) ^ L))..(1 / 2 : ℝ), triadicShift ψ₀ α R L u :=
      intervalIntegral.integral_nonneg (by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
        fun u _ ↦ triadicShift_nonneg hψ0 α R L u
    linarith
  have hI_pos : 0 < I := lt_of_lt_of_le (div_pos hγ_pos h3L_pos) hI_ge_core
  have hIδ_ge : I - 8 * θ ^ R / (3 : ℝ) ^ L ≤ ∫ x in Iδ, Ψ x := by
    have hsub_core : Set.Icc (α - 1 / (2 * (3 : ℝ) ^ L)) (α + 1 / (2 * (3 : ℝ) ^ L)) ⊆ Iδ :=
      Set.Icc_subset_Icc (by linarith) (by linarith)
    have hcore_eq : ∫ x in Set.Icc (α - 1 / (2 * (3 : ℝ) ^ L)) (α + 1 / (2 * (3 : ℝ) ^ L)), Ψ x =
        ∫ u in (-1 / (2 * (3 : ℝ) ^ L))..(1 / (2 * (3 : ℝ) ^ L)), triadicShift ψ₀ α R L u := by
      have hpos_step : (0 : ℝ) < 1 / (2 * (3 : ℝ) ^ L) := by positivity
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith)]
      have hcomp := intervalIntegral.integral_comp_add_left (f := Ψ) α
        (a := -1 / (2 * (3 : ℝ) ^ L)) (b := 1 / (2 * (3 : ℝ) ^ L))
      have ha1 : α + (-1 / (2 * (3 : ℝ) ^ L)) = α - 1 / (2 * (3 : ℝ) ^ L) := by ring
      rw [ha1] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun u _ ↦
        triadicProd_eq_triadicShift hψ_per hα_half R L u
    have hmono : ∫ x in Set.Icc (α - 1 / (2 * (3 : ℝ) ^ L)) (α + 1 / (2 * (3 : ℝ) ^ L)), Ψ x ≤
        ∫ x in Iδ, Ψ x :=
      setIntegral_mono_set (hΨ_cont.integrableOn_Icc)
        (Eventually.of_forall hΨ0) (Eventually.of_forall hsub_core)
    linarith
  have hvol_diff : (volume (Iδ \ E)).toReal < 2 * η * δ := by
    have hvol_Iδ : volume Iδ = ENNReal.ofReal (2 * δ) := by
      dsimp only [Iδ]; rw [Real.volume_Icc]; congr 1; ring
    have hdisj : Disjoint (E ∩ Iδ) (Iδ \ E) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
    have hunion : (E ∩ Iδ) ∪ (Iδ \ E) = Iδ := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    have hadd : volume (E ∩ Iδ) + volume (Iδ \ E) = ENNReal.ofReal (2 * δ) := by
      rw [← hvol_Iδ]
      conv_rhs => rw [← hunion]
      exact (measure_union hdisj (measurableSet_Icc.diff hE)).symm
    have hfinIδ : volume Iδ ≠ ⊤ := by rw [hvol_Iδ]; exact ENNReal.ofReal_ne_top
    have hfin1 : volume (E ∩ Iδ) ≠ ⊤ :=
      ne_top_of_le_ne_top hfinIδ (measure_mono Set.inter_subset_right)
    have hfin2 : volume (Iδ \ E) ≠ ⊤ :=
      ne_top_of_le_ne_top hfinIδ (measure_mono Set.sdiff_subset)
    have hreal_add : (volume (E ∩ Iδ)).toReal + (volume (Iδ \ E)).toReal = 2 * δ := by
      rw [← ENNReal.toReal_add hfin1 hfin2, hadd, ENNReal.toReal_ofReal (by linarith)]
    have hgt : 2 * (1 - η) * δ < (volume (E ∩ Iδ)).toReal := by
      have hlt := ENNReal.toReal_strict_mono hfin1 hvol
      rwa [ENNReal.toReal_ofReal (by nlinarith [min_le_left (1 / 2 : ℝ) (ε' * γ / 12)])] at hlt
    linarith
  have hdiff_int : (∫ x in Iδ, Ψ x) - J ≤ (volume (Iδ \ E)).toReal := by
    have hdisj : Disjoint (E ∩ Iδ) (Iδ \ E) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
    have hunion : (E ∩ Iδ) ∪ (Iδ \ E) = Iδ := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    have hint_Iδ : IntegrableOn Ψ Iδ := hΨ_cont.integrableOn_Icc
    have hadd_int : ∫ x in Iδ, Ψ x = J + ∫ x in Iδ \ E, Ψ x := by
      dsimp only [J]
      conv_lhs => rw [← hunion]
      exact setIntegral_union hdisj (measurableSet_Icc.diff hE)
        (hint_Iδ.mono_set Set.inter_subset_right) (hint_Iδ.mono_set Set.sdiff_subset)
    have hbound : ∫ x in Iδ \ E, Ψ x ≤ (volume (Iδ \ E)).toReal := by
      have hfin : volume (Iδ \ E) ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
          (measure_mono Set.sdiff_subset)
      have hmono := setIntegral_mono_on (hint_Iδ.mono_set Set.sdiff_subset)
        (integrableOn_const (hs := hfin)) (measurableSet_Icc.diff hE) fun x _ ↦ hΨ1 x
      simpa only [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] using hmono
    linarith
  have hgap_pos : (ε' / 2) * I < J - (1 - ε') * I := by
    have hout_small : 8 * θ ^ R / (3 : ℝ) ^ L < (ε' / 4) * I := by
      calc 8 * θ ^ R / (3 : ℝ) ^ L < ((ε' / 4) * γ) / (3 : ℝ) ^ L :=
            div_lt_div_of_pos_right h8q_lt h3L_pos
        _ = (ε' / 4) * (γ / (3 : ℝ) ^ L) := by ring
        _ ≤ (ε' / 4) * I := mul_le_mul_of_nonneg_left hI_ge_core (by positivity)
    have hvol_small : 2 * η * δ < (ε' / 4) * I := by
      have hη_le : η ≤ ε' * γ / 12 := min_le_right _ _
      calc 2 * η * δ < 2 * η * (3 / (2 * (3 : ℝ) ^ L)) :=
            mul_lt_mul_of_pos_left hδ_lt (by positivity)
        _ ≤ 2 * (ε' * γ / 12) * (3 / (2 * (3 : ℝ) ^ L)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le (by norm_num))
              (by positivity)
        _ = (ε' / 4) * (γ / (3 : ℝ) ^ L) := by ring
        _ ≤ (ε' / 4) * I := mul_le_mul_of_nonneg_left hI_ge_core (by positivity)
    linarith
  exact taylorIdempotent_of_triadicProd_gap hp hψ_cont hψ0 hψ1 happrox hε'_pos hε'_le hε'_half
    hδ0 hδ_half hE N R L (lt_trans (by positivity) hgap_pos)

end TriadicPeakingAmplification

end AddCircle
