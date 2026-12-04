/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.ProperBallMap.Basic

import PaperLib.Analysis.SeveralComplexVariables.AdmissibleUnitarySubgroups
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global Cyclicity and Admissibility of Fixed-Point-Free Unitary Subgroups

This module proves that any finite fixed-point-free unitary subgroup
`G₀ ≤ Matrix.unitaryGroup (Fin n) ℂ` whose cyclic subgroups `⟨U⟩` (`U ∈ G₀`) are admissible
rational unitary subgroups is itself cyclic and hence an admissible rational unitary subgroup
(`isAdmissibleRationalUnitaryGroup_of_forall_zpowers`).

Assuming `G₀` is non-cyclic, a minimal non-abelian subgroup `H ≤ G₀` admits a normal maximal
proper subgroup `M = ⟨x₀⟩` of prime index `q = [H : M]` by
`exists_normal_maximal_of_minimal_nonabelian` and
`isCyclic_of_abelian_fixedPointFree_unitarySubgroup`. Even-order scalar centrality
(`scalar_of_even_order_admissible`) forces `q ≥ 3` and extracts a prime-power generator `x₁ ∈ M` of
odd prime-power order `p ^ s` not centralized by a `q`-Sylow coset representative `y ∈ H \ M`,
producing three distinct eigenvalues on an element of prime-power order `p ^ (j + 1)` or `3 ^ k₁`
and contradicting `orderOf_eq_seven_of_three_eigenvalues_admissible`.

## Main results

* `PaperLib.SeveralComplexVariables.isAdmissibleRationalUnitaryGroup_of_forall_zpowers`:
  global cyclicity and admissibility of finite fixed-point-free unitary subgroups from their cyclic
  subgroups.

## References

* D. Lichtblau, *Invariant proper holomorphic maps between balls*, Indiana Univ. Math. J. **41**
  (1992), no. 1, 213–231.
* J. P. D'Angelo, *Several Complex Variables and the Geometry of Real Hypersurfaces*, CRC Press,
  Boca Raton, FL, 1992.
* J. A. Wolf, *Spaces of Constant Curvature*, 6th ed., AMS Chelsea Publishing, Providence, RI, 2011.
-/

public section

open Function Metric Set
open scoped ComplexConjugate InnerProductSpace Matrix Polynomial

namespace PaperLib.SeveralComplexVariables

open PaperLib.ProperBallMap

section GlobalAdmissibility

private lemma exists_prime_pow_factor :
    ∀ (m : ℕ), 1 ≤ m → ∀ p : ℕ, p.Prime →
      ∃ (k u : ℕ), m = p ^ k * u ∧ ¬ p ∣ u := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm p hp
    by_cases hdvd : p ∣ m
    · obtain ⟨m', rfl⟩ := hdvd
      have hp2 : 2 ≤ p := hp.two_le
      have hm'_pos : 1 ≤ m' := by
        rcases Nat.eq_zero_or_pos m' with rfl | hpos
        · simp at hm
        · exact hpos
      have hm'_lt : m' < p * m' := by nlinarith
      obtain ⟨k, u, hmu, hndvd⟩ := ih m' hm'_lt hm'_pos p hp
      exact ⟨k + 1, u, by rw [hmu, pow_succ']; ring, hndvd⟩
    · exact ⟨0, m, by simp, hdvd⟩

private lemma conj_pow_eq {G : Type*} [Group G] (g a : G) (r : ℕ) :
    g * a ^ r * g⁻¹ = (g * a * g⁻¹) ^ r :=
  map_pow (MulAut.conj g) a r

private lemma vandermonde_three_ne_zero {n : ℕ}
    {T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)}
    {v₀ v₁ v₂ : EuclideanSpace ℂ (Fin n)} (hv₀ : v₀ ≠ 0)
    {μ₀ μ₁ μ₂ : ℂ} (h01 : μ₀ ≠ μ₁) (h02 : μ₀ ≠ μ₂)
    (he₀ : T v₀ = μ₀ • v₀) (he₁ : T v₁ = μ₁ • v₁) (he₂ : T v₂ = μ₂ • v₂) :
    v₀ + v₁ + v₂ ≠ 0 := by
  intro hsum
  let L₁ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) := T - μ₁ • LinearMap.id
  let L₂ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) := T - μ₂ • LinearMap.id
  have h2_v₂ : L₂ v₂ = 0 := by simp [L₂, he₂]
  have h2_v₁ : L₂ v₁ = (μ₁ - μ₂) • v₁ := by simp [L₂, he₁, sub_smul]
  have h2_v₀ : L₂ v₀ = (μ₀ - μ₂) • v₀ := by simp [L₂, he₀, sub_smul]
  have h12_v₁ : L₁ (L₂ v₁) = 0 := by rw [h2_v₁, map_smul]; simp [L₁, he₁]
  have h12_v₀ : L₁ (L₂ v₀) = ((μ₀ - μ₁) * (μ₀ - μ₂)) • v₀ := by
    rw [h2_v₀, map_smul]
    simp only [L₁, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, he₀,
      ← sub_smul, smul_smul, mul_comm (μ₀ - μ₂)]
  have happ := congrArg (fun x ↦ L₁ (L₂ x)) hsum
  rw [map_add, map_add, map_add, map_add, h2_v₂, map_zero, add_zero, h12_v₁, add_zero,
    h12_v₀, map_zero, map_zero] at happ
  have hprod_ne : (μ₀ - μ₁) * (μ₀ - μ₂) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h01) (sub_ne_zero.mpr h02)
  exact hv₀ ((smul_eq_zero.mp happ).resolve_left hprod_ne)

private lemma exists_prime_pow_noncomm {G : Type*} [Group G] {x₀ y : G}
    (hpos : 1 ≤ orderOf x₀) (hne : y * x₀ ≠ x₀ * y) :
    ∃ (p s u_p : ℕ), p.Prime ∧ orderOf x₀ = p ^ s * u_p ∧ ¬ p ∣ u_p ∧
      y * (x₀ ^ u_p) ≠ (x₀ ^ u_p) * y := by
  by_contra hall
  push Not at hall
  suffices ∀ (d : ℕ), 1 ≤ d → d ∣ orderOf x₀ →
      y * (x₀ ^ (orderOf x₀ / d)) = (x₀ ^ (orderOf x₀ / d)) * y by
    have hc := this (orderOf x₀) hpos dvd_rfl
    rw [Nat.div_self hpos, pow_one] at hc
    exact hne hc
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd1 hd_dvd
    by_cases hd_eq1 : d = 1
    · subst hd_eq1
      rw [Nat.div_one, pow_orderOf_eq_one, mul_one, one_mul]
    · let p := d.minFac
      have hp : p.Prime := Nat.minFac_prime hd_eq1
      obtain ⟨s_d, u_d, hd_eq, hp_ndvd_ud⟩ := exists_prime_pow_factor d hd1 p hp
      have hs_d_pos : 1 ≤ s_d := by
        rcases Nat.eq_zero_or_pos s_d with rfl | hp'
        · rw [pow_zero, one_mul] at hd_eq
          exact False.elim (hp_ndvd_ud (hd_eq ▸ Nat.minFac_dvd d))
        · exact hp'
      obtain ⟨s_m, u_m, hm_eq, hp_ndvd_um⟩ :=
        exists_prime_pow_factor (orderOf x₀) hpos p hp
      have hs_le : s_d ≤ s_m := by
        by_contra hgt
        obtain ⟨q_div, hq_div⟩ := hd_dvd
        have h1 : p ^ s_d * (u_d * q_div) = p ^ s_m * u_m := by
          calc p ^ s_d * (u_d * q_div) = d * q_div := by rw [hd_eq]; ring
            _ = orderOf x₀ := hq_div.symm
            _ = p ^ s_m * u_m := hm_eq
        have hsplit : s_d = s_m + (s_d - s_m) := by omega
        rw [hsplit, pow_add, mul_assoc] at h1
        have hcancel := mul_left_cancel₀ (pow_ne_zero s_m hp.ne_zero) h1
        have hp_dvd_um : p ∣ u_m := by
          rw [← hcancel]
          exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
        exact hp_ndvd_um hp_dvd_um
      have hcomm_p : y * (x₀ ^ (orderOf x₀ / p ^ s_d)) =
          (x₀ ^ (orderOf x₀ / p ^ s_d)) * y := by
        have hdiv_eq : orderOf x₀ / p ^ s_d = u_m * p ^ (s_m - s_d) := by
          have hpow : p ^ s_m = p ^ s_d * p ^ (s_m - s_d) := by
            rw [← pow_add, Nat.add_sub_of_le hs_le]
          have hm2 : orderOf x₀ = p ^ s_d * (u_m * p ^ (s_m - s_d)) := by
            rw [hm_eq, hpow]; ring
          rw [hm2, Nat.mul_div_cancel_left _ (pow_pos hp.pos s_d)]
        rw [hdiv_eq, pow_mul]
        exact Commute.pow_right (hall p s_m u_m hp hm_eq hp_ndvd_um) _
      by_cases hud1 : u_d = 1
      · rw [hd_eq, hud1, mul_one]; exact hcomm_p
      · have hud_pos : 1 ≤ u_d := by
          rcases Nat.eq_zero_or_pos u_d with rfl | hp'
          · simp at hd_eq; omega
          · exact hp'
        have hud_lt : u_d < d := by
          rw [hd_eq]
          have : 2 ≤ p ^ s_d :=
            calc 2 ≤ p ^ 1 := by simpa using hp.two_le
              _ ≤ p ^ s_d := Nat.pow_le_pow_right hp.pos hs_d_pos
          nlinarith
        have hcomm_u : y * (x₀ ^ (orderOf x₀ / u_d)) = (x₀ ^ (orderOf x₀ / u_d)) * y :=
          ih u_d hud_lt hud_pos ((dvd_mul_left u_d (p ^ s_d)).trans (hd_eq ▸ hd_dvd))
        have hcop : Nat.Coprime (p ^ s_d) u_d :=
          (hp.coprime_iff_not_dvd.mpr hp_ndvd_ud).pow_left s_d
        have hbez := Nat.gcd_eq_gcd_ab (p ^ s_d) u_d
        rw [hcop] at hbez
        let a_z : ℤ := Nat.gcdA (p ^ s_d) u_d
        let b_z : ℤ := Nat.gcdB (p ^ s_d) u_d
        let k_base : ℕ := orderOf x₀ / d
        have hp_div : orderOf x₀ / u_d = k_base * p ^ s_d := by
          obtain ⟨c_m, hc_m⟩ := hd_dvd
          have hk : k_base = c_m := by
            dsimp [k_base]; rw [hc_m, Nat.mul_div_cancel_left _ (by omega)]
          rw [hk, hc_m, hd_eq, show p ^ s_d * u_d * c_m = u_d * (c_m * p ^ s_d) by ring,
            Nat.mul_div_cancel_left _ (by omega)]
        have hu_div : orderOf x₀ / p ^ s_d = k_base * u_d := by
          obtain ⟨c_m, hc_m⟩ := hd_dvd
          have hk : k_base = c_m := by
            dsimp [k_base]; rw [hc_m, Nat.mul_div_cancel_left _ (by omega)]
          rw [hk, hc_m, hd_eq, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hp.pos s_d),
            mul_comm]
        have hx_eq : x₀ ^ k_base =
            (x₀ ^ (orderOf x₀ / u_d)) ^ a_z * (x₀ ^ (orderOf x₀ / p ^ s_d)) ^ b_z := by
          rw [hp_div, hu_div, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
            ← zpow_mul, ← zpow_add]
          congr 1
          dsimp only [a_z, b_z]
          push_cast at hbez ⊢
          linear_combination (k_base : ℤ) * hbez
        change y * x₀ ^ k_base = x₀ ^ k_base * y
        rw [hx_eq]
        exact Commute.mul_right (Commute.zpow_right hcomm_u a_z)
          (Commute.zpow_right hcomm_p b_z)

private lemma not_comm_prime_pow_semidirect_comm_socle {n : ℕ} (hn_pos : 0 < n)
    {G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    (hfpf : IsFixedPointFreeUnitarySubgroup G₀)
    (hcyc : ∀ U ∈ G₀, IsAdmissibleRationalUnitaryGroup (Subgroup.zpowers U))
    {H : Type*} [Group H]
    (ιH : H →* Matrix.unitaryGroup (Fin n) ℂ) (hιH_inj : Function.Injective ιH)
    (hιH_mem : ∀ h : H, ιH h ∈ G₀) (hιH_ord : ∀ h : H, orderOf (ιH h) = orderOf h)
    {q k_q p s t : ℕ} (hq_prime : q.Prime) (hk_q_pos : 1 ≤ k_q)
    (hp_prime : p.Prime) (hs_pos : 1 ≤ s) (hp_ge3 : 3 ≤ p) (ht_lt : t < p ^ s)
    {y x₁ z₀ : H} (hy_ord : orderOf y = q ^ k_q) (hx₁_ord : orderOf x₁ = p ^ s)
    (hy_x₁_ne : y * x₁ ≠ x₁ * y) (hyx₁ : y * x₁ * y⁻¹ = x₁ ^ t)
    (hy_pow_x₁ : ∀ m : ℕ, y ^ m * x₁ * (y ^ m)⁻¹ = x₁ ^ (t ^ m))
    (hz₀_def : z₀ = x₁ ^ (p ^ (s - 1))) (hz₀_ord : orderOf z₀ = p)
    (hy_pow_z₀ : ∀ m : ℕ, y ^ m * z₀ * (y ^ m)⁻¹ = z₀ ^ (t ^ m))
    (hz₀_comm : y * z₀ * y⁻¹ = z₀) :
    False := by
  have ht_ne1 : t ≠ 1 := by
    rintro rfl
    rw [pow_one] at hyx₁
    exact hy_x₁_ne (mul_inv_eq_iff_eq_mul.mp hyx₁)
  have ht_mod_p : t % p = 1 := by
    have h1 : z₀ ^ t = z₀ := by
      have h := hy_pow_z₀ 1
      rwa [pow_one, pow_one, hz₀_comm, eq_comm] at h
    have ht_pos : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with rfl | hp
      · rw [pow_zero] at h1
        exact False.elim ((by rw [hz₀_ord]; exact hp_prime.ne_one : orderOf z₀ ≠ 1)
          (orderOf_eq_one_iff.mpr h1.symm))
      · exact hp
    have hdvd_t1 : p ∣ t - 1 := by
      have hz_t1 : z₀ ^ (t - 1) = 1 := by
        have hmul : z₀ ^ (t - 1) * z₀ = 1 * z₀ := by
          rw [one_mul, ← pow_succ, Nat.sub_add_cancel ht_pos, h1]
        exact mul_right_cancel hmul
      exact hz₀_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr hz_t1
    obtain ⟨k_t, hk_t⟩ := hdvd_t1
    have ht_eq : t = p * k_t + 1 := by omega
    rw [ht_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hp_prime.one_lt]
  have ht_gt1 : 1 < t := by
    rcases t with _ | _ | _
    · simp at ht_mod_p
    · exact False.elim (ht_ne1 rfl)
    · omega
  obtain ⟨j, c, hjc_eq, hp_ndvd_c⟩ :=
    exists_prime_pow_factor (t - 1) (by omega) p hp_prime
  have hj_ge1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with rfl | hp
    · rw [pow_zero, one_mul] at hjc_eq
      have hdiv : p ∣ t - 1 := by
        have hd := Nat.div_add_mod t p
        rw [ht_mod_p] at hd
        exact ⟨t / p, by omega⟩
      exact False.elim (hp_ndvd_c (hjc_eq ▸ hdiv))
    · exact hp
  have hj_lt_s : j < s := by
    by_contra hge
    have hc_pos : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with rfl | hp
      · simp at hjc_eq; omega
      · exact hp
    have hps_le : p ^ s ≤ t - 1 := by
      rw [hjc_eq]
      calc p ^ s ≤ p ^ j := Nat.pow_le_pow_right hp_prime.pos (not_lt.mp hge)
        _ = p ^ j * 1 := (mul_one _).symm
        _ ≤ p ^ j * c := Nat.mul_le_mul_left _ hc_pos
    omega
  have _hp_eq_q : p = q := by
    have hy_qk : y ^ (q ^ k_q) = 1 := hy_ord ▸ pow_orderOf_eq_one y
    have hx₁_tqk : x₁ ^ (t ^ (q ^ k_q)) = x₁ := by
      have h := hy_pow_x₁ (q ^ k_q)
      rwa [hy_qk, one_mul, inv_one, mul_one, eq_comm] at h
    have hps_dvd : p ^ s ∣ t ^ (q ^ k_q) - 1 := by
      have htqk_pos : 1 ≤ t ^ (q ^ k_q) := Nat.one_le_pow _ t (by omega)
      have hpow1 : x₁ ^ (t ^ (q ^ k_q) - 1) = 1 := by
        apply mul_right_cancel (b := x₁)
        rw [one_mul, ← pow_succ, Nat.sub_add_cancel htqk_pos, hx₁_tqk]
      exact hx₁_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr hpow1
    have hpj1_dvd : p ^ (j + 1) ∣ t ^ (q ^ k_q) - 1 :=
      (Nat.pow_dvd_pow p (by omega : j + 1 ≤ s)).trans hps_dvd
    let N_exp : ℕ := q ^ k_q
    have _hN_ge2 : 2 ≤ N_exp := by
      dsimp [N_exp]
      calc 2 ≤ q ^ 1 := by rw [pow_one]; exact hq_prime.two_le
        _ ≤ q ^ k_q := Nat.pow_le_pow_right hq_prime.pos hk_q_pos
    have ht_rep : t = p ^ j * c + 1 := by omega
    have hbinom : (p ^ j * c + 1) ^ N_exp =
        1 + p ^ j * (c * N_exp) +
          ∑ m ∈ Finset.Ico 2 (N_exp + 1), (p ^ j * c) ^ m * N_exp.choose m := by
      rw [add_pow]
      have hsplit : Finset.range (N_exp + 1) =
          insert 0 (insert 1 (Finset.Ico 2 (N_exp + 1))) := by
        ext m
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [pow_zero, one_pow, Nat.choose_zero_right, mul_one, pow_one,
        Nat.choose_one_right, Nat.cast_id, Nat.cast_one]
      ring
    have hdvd_tail : p ^ (j + 1) ∣
        ∑ m ∈ Finset.Ico 2 (N_exp + 1), (p ^ j * c) ^ m * N_exp.choose m := by
      refine Finset.dvd_sum fun m hm ↦ ?_
      have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
      rw [mul_pow, mul_assoc]
      refine dvd_mul_of_dvd_left ?_ _
      rw [← pow_mul]
      exact Nat.pow_dvd_pow p (by nlinarith)
    have hsub_t : t ^ N_exp - 1 =
        p ^ j * (c * N_exp) +
          ∑ m ∈ Finset.Ico 2 (N_exp + 1), (p ^ j * c) ^ m * N_exp.choose m := by
      rw [ht_rep, hbinom]
      omega
    rw [hsub_t] at hpj1_dvd
    have hdvd_lin : p ^ (j + 1) ∣ p ^ j * (c * N_exp) :=
      (Nat.dvd_add_iff_left hdvd_tail).mpr hpj1_dvd
    rw [pow_succ] at hdvd_lin
    have hp_dvd_prod : p ∣ c * N_exp :=
      (mul_dvd_mul_iff_left (pow_ne_zero j hp_prime.ne_zero)).mp hdvd_lin
    have hp_dvd_N : p ∣ q ^ k_q :=
      (hp_prime.dvd_mul.mp hp_dvd_prod).resolve_left hp_ndvd_c
    exact ((hq_prime.dvd_iff_eq hp_prime.ne_one).mp (hp_prime.dvd_of_dvd_pow hp_dvd_N)).symm
  let u : H := x₁ ^ (p ^ (s - 1 - j))
  let z : H := x₁ ^ (c * p ^ (s - 1))
  have hu_ord : orderOf u = p ^ (j + 1) := by
    dsimp [u]
    rw [orderOf_pow' x₁ (pow_ne_zero _ hp_prime.ne_zero), hx₁_ord,
      Nat.gcd_eq_right (Nat.pow_dvd_pow p (by omega))]
    have hsp : p ^ s = p ^ (s - 1 - j) * p ^ (j + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hsp, Nat.mul_div_cancel_left _ (pow_pos hp_prime.pos _)]
  have hy_u : y * u * y⁻¹ = z * u := by
    dsimp [u, z]
    rw [conj_pow_eq, hyx₁, ← pow_mul, ← pow_add]
    congr 1
    have ht_rep : t = 1 + p ^ j * c := by omega
    have hexp : j + (s - 1 - j) = s - 1 := by omega
    calc
      t * p ^ (s - 1 - j) = p ^ (s - 1 - j) + c * (p ^ j * p ^ (s - 1 - j)) := by
        rw [ht_rep]; ring
      _ = c * p ^ (s - 1) + p ^ (s - 1 - j) := by rw [← pow_add, hexp, add_comm]
  have hz_eq_z₀c : z = z₀ ^ c := by
    dsimp [z]
    rw [hz₀_def, ← pow_mul, mul_comm]
  have hyinv_z : y⁻¹ * z = z * y⁻¹ := by
    have hyz : y * z = z * y := by
      rw [hz_eq_z₀c]
      exact Commute.pow_right (mul_inv_eq_iff_eq_mul.mp hz₀_comm) c
    apply mul_left_cancel (a := y)
    rw [mul_inv_cancel_left, ← mul_assoc, hyz, mul_inv_cancel_right]
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) := by
    let i₀ : Fin n := ⟨0, hn_pos⟩
    refine ⟨EuclideanSpace.single i₀ 1, 0, fun h0 ↦ ?_⟩
    have h1 : (EuclideanSpace.single i₀ (1 : ℂ)).ofLp i₀ = 1 := by simp
    rw [h0] at h1
    simp at h1
  obtain ⟨μ₁, hμ₁⟩ := Module.End.exists_eigenvalue
    (unitaryLinearIsometryEquiv (ιH x₁)).toLinearEquiv.toLinearMap
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp hμ₁)
  have hv₀_eig : unitaryLinearIsometryEquiv (ιH x₁) v₀ = μ₁ • v₀ :=
    Module.End.mem_eigenspace_iff.mp hv₀_mem
  have hpow_v₀ : ∀ r : ℕ,
      unitaryLinearIsometryEquiv (ιH (x₁ ^ r)) v₀ = (μ₁ ^ r) • v₀ := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', map_mul, unitaryLinearIsometryEquiv_mul_apply, ih, map_smul,
        hv₀_eig, smul_smul, pow_succ]
  have hμ₁_prim : IsPrimitiveRoot μ₁ (p ^ s) := by
    have h1 : μ₁ ^ (p ^ s) = 1 := by
      have hm := hpow_v₀ (orderOf x₁)
      rw [pow_orderOf_eq_one, map_one, unitaryLinearIsometryEquiv_one] at hm
      change v₀ = _ at hm
      rw [hx₁_ord] at hm
      have hsub : (μ₁ ^ (p ^ s) - 1) • v₀ = 0 := by
        rw [sub_smul, one_smul, ← hm, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀_ne)
    refine (IsPrimitiveRoot.iff_def μ₁ (p ^ s)).mpr ⟨h1, fun l hl ↦ ?_⟩
    by_contra hndvd
    let rem := l % (p ^ s)
    have hrem_lt : rem < p ^ s := Nat.mod_lt l (pow_pos hp_prime.pos s)
    have hrem_pos : 0 < rem := Nat.pos_of_ne_zero (fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0))
    have hμ_rem : μ₁ ^ rem = 1 := by
      have hdiv := Nat.div_add_mod l (p ^ s)
      have h2 : μ₁ ^ l = (μ₁ ^ (p ^ s)) ^ (l / p ^ s) * μ₁ ^ rem := by
        conv_lhs => rw [← hdiv, pow_add, pow_mul]
      rwa [hl, h1, one_pow, one_mul, eq_comm] at h2
    have hx₁_rem_ne : ιH (x₁ ^ rem) ≠ 1 := by
      intro h_one
      exact pow_ne_one_of_lt_orderOf hrem_pos.ne' (hx₁_ord ▸ hrem_lt)
        (hιH_inj (h_one.trans (map_one ιH).symm))
    refine hfpf (ιH (x₁ ^ rem)) (hιH_mem _) hx₁_rem_ne v₀ hv₀_ne ?_
    rw [hpow_v₀ rem, hμ_rem, one_smul]
  let α_u : ℂ := μ₁ ^ (p ^ (s - 1 - j))
  let ζ_z : ℂ := (μ₁ ^ (p ^ (s - 1))) ^ c
  have hu_v₀ : unitaryLinearIsometryEquiv (ιH u) v₀ = α_u • v₀ := hpow_v₀ _
  have hz_v₀ : unitaryLinearIsometryEquiv (ιH z) v₀ = ζ_z • v₀ := by
    dsimp [z, ζ_z]; rw [← pow_mul, mul_comm]; exact hpow_v₀ _
  have hζ_prim : IsPrimitiveRoot ζ_z p := by
    have hbase : IsPrimitiveRoot (μ₁ ^ (p ^ (s - 1))) p := by
      have hsp : p ^ s = p ^ (s - 1) * p := by
        conv_lhs => rw [← Nat.sub_add_cancel hs_pos, pow_succ]
      refine (IsPrimitiveRoot.iff_def (μ₁ ^ (p ^ (s - 1))) p).mpr ⟨?_, fun l hl ↦ ?_⟩
      · rw [← pow_mul, ← hsp, hμ₁_prim.pow_eq_one]
      · rw [← pow_mul] at hl
        have hd := (hμ₁_prim.pow_eq_one_iff_dvd _).mp hl
        rw [hsp] at hd
        exact (mul_dvd_mul_iff_left (pow_ne_zero _ hp_prime.ne_zero)).mp hd
    exact hbase.pow_of_coprime c (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_c).symm
  have hyinv_z_vec : ∀ m : ℕ,
      unitaryLinearIsometryEquiv (ιH z)
        (unitaryLinearIsometryEquiv (ιH (y⁻¹ ^ m)) v₀) =
        ζ_z • unitaryLinearIsometryEquiv (ιH (y⁻¹ ^ m)) v₀ := fun m ↦ by
    have hcomm_m : z * y⁻¹ ^ m = y⁻¹ ^ m * z := Commute.pow_right hyinv_z.symm m
    rw [← unitaryLinearIsometryEquiv_mul_apply, ← map_mul, hcomm_m, map_mul,
      unitaryLinearIsometryEquiv_mul_apply, hz_v₀, map_smul]
  have hu_shift : ∀ m : ℕ,
      unitaryLinearIsometryEquiv (ιH u)
        (unitaryLinearIsometryEquiv (ιH (y⁻¹ ^ m)) v₀) =
        (ζ_z ^ m * α_u) • unitaryLinearIsometryEquiv (ιH (y⁻¹ ^ m)) v₀ := by
    intro m
    induction m with
    | zero => simp [hu_v₀]
    | succ m ih =>
      have huy : u * y⁻¹ ^ (m + 1) = y⁻¹ * (z * (u * y⁻¹ ^ m)) := by
        rw [pow_succ']
        have h1 : u * y⁻¹ = y⁻¹ * (z * u) := by
          calc u * y⁻¹ = y⁻¹ * (y * u * y⁻¹) := by group
            _ = y⁻¹ * (z * u) := by rw [hy_u]
        calc
          u * (y⁻¹ * y⁻¹ ^ m) = (u * y⁻¹) * y⁻¹ ^ m := by group
          _ = (y⁻¹ * (z * u)) * y⁻¹ ^ m := by rw [h1]
          _ = y⁻¹ * (z * (u * y⁻¹ ^ m)) := by group
      calc
        unitaryLinearIsometryEquiv (ιH u)
            (unitaryLinearIsometryEquiv (ιH (y⁻¹ ^ (m + 1))) v₀)
          = unitaryLinearIsometryEquiv (ιH (u * y⁻¹ ^ (m + 1))) v₀ := by
              rw [← unitaryLinearIsometryEquiv_mul_apply, ← map_mul]
        _ = unitaryLinearIsometryEquiv (ιH y⁻¹)
              (unitaryLinearIsometryEquiv (ιH z)
                (unitaryLinearIsometryEquiv (ιH u)
                  (unitaryLinearIsometryEquiv (ιH (y⁻¹ ^ m)) v₀))) := by
              rw [huy, map_mul, map_mul, map_mul,
                unitaryLinearIsometryEquiv_mul_apply,
                unitaryLinearIsometryEquiv_mul_apply,
                unitaryLinearIsometryEquiv_mul_apply]
        _ = (ζ_z ^ m * α_u) • unitaryLinearIsometryEquiv (ιH y⁻¹)
              (unitaryLinearIsometryEquiv (ιH z)
                (unitaryLinearIsometryEquiv (ιH (y⁻¹ ^ m)) v₀)) := by
              rw [ih, map_smul, map_smul]
        _ = (ζ_z ^ (m + 1) * α_u) •
              unitaryLinearIsometryEquiv (ιH (y⁻¹ ^ (m + 1))) v₀ := by
              rw [hyinv_z_vec m, map_smul, smul_smul,
                ← unitaryLinearIsometryEquiv_mul_apply, ← map_mul, ← pow_succ']
              congr 1
              ring
  have hα_ne0 : α_u ≠ 0 := pow_ne_zero _ (hμ₁_prim.ne_zero (pow_ne_zero s hp_prime.ne_zero))
  have h7 := orderOf_eq_seven_of_three_eigenvalues_admissible hn_pos
    (hcyc (ιH u) (hιH_mem u))
    (μ := fun r : Fin 3 ↦ ζ_z ^ r.1 * α_u)
    (v := fun r : Fin 3 ↦ unitaryLinearIsometryEquiv (ιH (y⁻¹ ^ r.1)) v₀)
    (fun r h0 ↦ hv₀_ne ((map_eq_zero_iff _
      (unitaryLinearIsometryEquiv _).injective).mp h0))
    (fun r ↦ hu_shift r.1)
    (fun r₁ r₂ hne heq ↦ hne (Fin.ext (hζ_prim.pow_inj (r₁.2.trans_le hp_ge3)
      (r₂.2.trans_le hp_ge3) (mul_right_cancel₀ hα_ne0 heq))))
  rw [hιH_ord, hu_ord] at h7
  have hge9 : 9 ≤ p ^ (j + 1) := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ p ^ (j + 1) := Nat.pow_le_pow_left hp_ge3 (j + 1)
  omega

private lemma exists_step_noncomm_socle {H : Type*} [Group H]
    {q k_q p t : ℕ} (hq_prime : q.Prime) (hp_prime : p.Prime)
    {y z₀ : H} (hy_ord : orderOf y = q ^ k_q) (hz₀_ord : orderOf z₀ = p)
    (hy_pow_z₀ : ∀ m : ℕ, y ^ m * z₀ * (y ^ m)⁻¹ = z₀ ^ (t ^ m))
    (hz₀_comm : y * z₀ * y⁻¹ ≠ z₀) :
    ∃ (y₁ : H) (k₁ r₁ : ℕ),
      orderOf y₁ = q ^ k₁ ∧
      y₁ ^ q * z₀ * (y₁ ^ q)⁻¹ = z₀ ∧
      (∀ m : ℕ, y₁ ^ m * z₀ * (y₁ ^ m)⁻¹ = z₀ ^ (r₁ ^ m)) ∧
      r₁ < p ∧ r₁ ≠ 1 ∧ (r₁ ^ q) % p = 1 ∧
      (∀ {m₁ m₂ : ℕ}, m₁ < q → m₂ < q → m₁ ≠ m₂ → (r₁ ^ m₁) % p ≠ (r₁ ^ m₂) % p) := by
  classical
  have hex_jq : ∃ j_q : ℕ, j_q ≤ k_q ∧ y ^ (q ^ j_q) * z₀ * (y ^ (q ^ j_q))⁻¹ = z₀ :=
    ⟨k_q, le_rfl, by rw [← hy_ord, pow_orderOf_eq_one, one_mul, inv_one, mul_one]⟩
  let j_q : ℕ := Nat.find hex_jq
  obtain ⟨hjq_le, hjq_comm⟩ := Nat.find_spec hex_jq
  have hjq_pos : 1 ≤ j_q := by
    rcases Nat.eq_zero_or_pos j_q with h0 | hp
    · change y ^ (q ^ j_q) * z₀ * (y ^ (q ^ j_q))⁻¹ = z₀ at hjq_comm
      rw [h0, pow_zero, pow_one] at hjq_comm
      exact False.elim (hz₀_comm hjq_comm)
    · exact hp
  let y₁ : H := y ^ (q ^ (j_q - 1))
  have hy₁_ord : orderOf y₁ = q ^ (k_q - (j_q - 1)) := by
    dsimp [y₁]
    rw [orderOf_pow' y (pow_ne_zero _ hq_prime.ne_zero), hy_ord,
      Nat.gcd_eq_right (Nat.pow_dvd_pow q (by omega))]
    have hsp : q ^ k_q = q ^ (j_q - 1) * q ^ (k_q - (j_q - 1)) := by
      rw [← pow_add]; congr 1; omega
    rw [hsp, Nat.mul_div_cancel_left _ (pow_pos hq_prime.pos _)]
  have hy₁_not_comm : y₁ * z₀ * y₁⁻¹ ≠ z₀ :=
    Nat.find_min hex_jq (by omega : j_q - 1 < j_q) |> fun h hcomm ↦ h ⟨by omega, hcomm⟩
  have hy₁_q_comm : y₁ ^ q * z₀ * (y₁ ^ q)⁻¹ = z₀ := by
    have hpow : y₁ ^ q = y ^ (q ^ j_q) := by
      dsimp [y₁]; rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hjq_pos]
    rw [hpow]; exact hjq_comm
  let r₁ : ℕ := (t ^ (q ^ (j_q - 1))) % p
  have hy₁_z₀ : y₁ * z₀ * y₁⁻¹ = z₀ ^ r₁ := by
    dsimp [y₁]
    rw [hy_pow_z₀]
    have hz₀_p : z₀ ^ p = 1 := hz₀_ord ▸ pow_orderOf_eq_one z₀
    have hdiv := Nat.div_add_mod (t ^ (q ^ (j_q - 1))) p
    conv_lhs => rw [← hdiv, pow_add, pow_mul, hz₀_p, one_pow, one_mul]
  have hy₁_pow_z₀ : ∀ m : ℕ, y₁ ^ m * z₀ * (y₁ ^ m)⁻¹ = z₀ ^ (r₁ ^ m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hmul : y₁ ^ (m + 1) * z₀ * (y₁ ^ (m + 1))⁻¹ =
          y₁ * (y₁ ^ m * z₀ * (y₁ ^ m)⁻¹) * y₁⁻¹ := by rw [pow_succ']; group
      rw [hmul, ih, conj_pow_eq, hy₁_z₀, ← pow_mul, ← pow_succ']
  have hr₁_lt : r₁ < p := Nat.mod_lt _ hp_prime.pos
  have hr₁_ne0 : r₁ ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hy₁_z₀
    have hz₀_eq1 : z₀ = 1 := (MulAut.conj y₁).injective (hy₁_z₀.trans (map_one _).symm)
    exact hp_prime.ne_one (hz₀_ord ▸ orderOf_eq_one_iff.mpr hz₀_eq1)
  have hr₁_ne1 : r₁ ≠ 1 := fun h1 ↦ hy₁_not_comm (by rw [hy₁_z₀, h1, pow_one])
  have hr₁_q_mod1 : (r₁ ^ q) % p = 1 := by
    have hz1 : z₀ ^ (r₁ ^ q) = z₀ := (hy₁_pow_z₀ q).symm.trans hy₁_q_comm
    have hrq_pos : 1 ≤ r₁ ^ q := Nat.one_le_pow q r₁ (by omega)
    have hpow1 : z₀ ^ (r₁ ^ q - 1) = 1 := by
      apply mul_right_cancel (b := z₀)
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel hrq_pos, hz1]
    obtain ⟨c_r, hc_r⟩ := hz₀_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr hpow1
    have heq : r₁ ^ q = p * c_r + 1 := by omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hp_prime.one_lt]
  have hr₁_distinct : ∀ {m₁ m₂ : ℕ}, m₁ < q → m₂ < q → m₁ ≠ m₂ →
      (r₁ ^ m₁) % p ≠ (r₁ ^ m₂) % p := by
    intro m₁ m₂ hm₁ hm₂ hne hmod
    wlog hlt : m₁ < m₂ generalizing m₁ m₂
    · exact this hm₂ hm₁ hne.symm hmod.symm (by omega)
    let d_m := m₂ - m₁
    have hdm_pos : 0 < d_m := by omega
    have hdm_lt : d_m < q := by omega
    have hp_dvd_diff : p ∣ r₁ ^ m₁ * (r₁ ^ d_m - 1) := by
      have hm2_eq : m₂ = m₁ + d_m := by omega
      have hr_le : r₁ ^ m₁ ≤ r₁ ^ m₂ := Nat.pow_le_pow_right (by omega) hlt.le
      have hd := (Nat.modEq_iff_dvd' hr_le).mp hmod
      rw [Nat.mul_sub_left_distrib, mul_one]
      rwa [hm2_eq, pow_add] at hd
    have hcop_r : Nat.Coprime p (r₁ ^ m₁) :=
      (hp_prime.coprime_iff_not_dvd.mpr fun hd ↦
        (Nat.not_dvd_of_pos_of_lt (by omega) hr₁_lt hd)).pow_right m₁
    have hp_dvd_dm : p ∣ r₁ ^ d_m - 1 := hcop_r.dvd_of_dvd_mul_left hp_dvd_diff
    have hdm_mod1 : (r₁ ^ d_m) % p = 1 := by
      obtain ⟨k_d, hk_d⟩ := hp_dvd_dm
      have hrd_pos : 1 ≤ r₁ ^ d_m := Nat.one_le_pow _ _ (by omega)
      have heq : r₁ ^ d_m = p * k_d + 1 := by omega
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hp_prime.one_lt]
    have hcop_dq : Nat.Coprime d_m q :=
      (hq_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hdm_pos hdm_lt)).symm
    have hex_inv : ∃ inv_d : ℕ, (d_m * inv_d) % q = 1 := by
      let f_q : Fin q → Fin q := fun x ↦ ⟨(d_m * x.1) % q, Nat.mod_lt _ hq_prime.pos⟩
      have hinj : Function.Injective f_q := by
        intro x y hxy
        have hm : (d_m * x.1) % q = (d_m * y.1) % q := congrArg Fin.val hxy
        wlog hle : x.1 ≤ y.1 generalizing x y
        · exact (this hxy.symm hm.symm (by omega)).symm
        have hdv := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left d_m hle)).mp hm
        rw [← Nat.mul_sub_left_distrib] at hdv
        have h0 := Nat.eq_zero_of_dvd_of_lt (hcop_dq.symm.dvd_of_dvd_mul_left hdv) (by omega)
        exact Fin.ext (by omega)
      obtain ⟨c_i, hc_i⟩ := Finite.surjective_of_injective hinj ⟨1, hq_prime.one_lt⟩
      exact ⟨c_i.1, congrArg Fin.val hc_i⟩
    obtain ⟨inv_d, hinv_mod⟩ := hex_inv
    have hr_pow_mod : ∀ a k : ℕ, a % p = 1 → (a ^ k) % p = 1 := by
      intro a k ha
      induction k with
      | zero => exact Nat.mod_eq_of_lt hp_prime.one_lt
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih, ha, one_mul,
        Nat.mod_eq_of_lt hp_prime.one_lt]
    have h1 : (r₁ ^ (d_m * inv_d)) % p = 1 := by
      rw [pow_mul]; exact hr_pow_mod _ _ hdm_mod1
    have hdiv_q := Nat.div_add_mod (d_m * inv_d) q
    rw [← hdiv_q, pow_add, pow_mul, hinv_mod, pow_one, Nat.mul_mod,
      hr_pow_mod _ _ hr₁_q_mod1, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hr₁_lt] at h1
    exact hr₁_ne1 h1
  exact ⟨y₁, k_q - (j_q - 1), r₁, hy₁_ord, hy₁_q_comm, hy₁_pow_z₀, hr₁_lt, hr₁_ne1,
    hr₁_q_mod1, hr₁_distinct⟩

private lemma not_comm_prime_pow_semidirect_noncomm_socle {n : ℕ} (hn_pos : 0 < n)
    {G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    (hfpf : IsFixedPointFreeUnitarySubgroup G₀)
    (hcyc : ∀ U ∈ G₀, IsAdmissibleRationalUnitaryGroup (Subgroup.zpowers U))
    {H : Type*} [Group H]
    (ιH : H →* Matrix.unitaryGroup (Fin n) ℂ) (hιH_inj : Function.Injective ιH)
    (hιH_mem : ∀ h : H, ιH h ∈ G₀) (hιH_ord : ∀ h : H, orderOf (ιH h) = orderOf h)
    {q k₁ p r₁ : ℕ} (hq_prime : q.Prime) (hq_ge3 : 3 ≤ q) (hp_prime : p.Prime)
    {y₁ z₀ : H} (hy₁_ord : orderOf y₁ = q ^ k₁) (hz₀_ord : orderOf z₀ = p)
    (hy₁_q_comm : y₁ ^ q * z₀ * (y₁ ^ q)⁻¹ = z₀)
    (hy₁_pow_z₀ : ∀ m : ℕ, y₁ ^ m * z₀ * (y₁ ^ m)⁻¹ = z₀ ^ (r₁ ^ m))
    (hr₁_lt : r₁ < p) (hr₁_ne1 : r₁ ≠ 1) (hr₁_q_mod1 : (r₁ ^ q) % p = 1)
    (hr₁_distinct : ∀ {m₁ m₂ : ℕ}, m₁ < q → m₂ < q → m₁ ≠ m₂ →
      (r₁ ^ m₁) % p ≠ (r₁ ^ m₂) % p) :
    False := by
  classical
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) := by
    let i₀ : Fin n := ⟨0, hn_pos⟩
    refine ⟨EuclideanSpace.single i₀ 1, 0, fun h0 ↦ ?_⟩
    have h1 : (EuclideanSpace.single i₀ (1 : ℂ)).ofLp i₀ = 1 := by simp
    rw [h0] at h1
    simp at h1
  obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue
    (unitaryLinearIsometryEquiv (ιH z₀)).toLinearEquiv.toLinearMap
  let E_μ : Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
    Module.End.genEigenspace
      (unitaryLinearIsometryEquiv (ιH z₀)).toLinearEquiv.toLinearMap μ₀ 1
  have hE_ne_bot : E_μ ≠ ⊥ := Module.End.hasEigenvalue_iff.mp hμ₀
  have hy₁q_inv_E : ∀ w ∈ E_μ, unitaryLinearIsometryEquiv (ιH (y₁ ^ q)) w ∈ E_μ := by
    intro w hw
    rw [Module.End.mem_genEigenspace_one] at hw ⊢
    change unitaryLinearIsometryEquiv (ιH z₀)
        (unitaryLinearIsometryEquiv (ιH (y₁ ^ q)) w) = _
    have hcomm : z₀ * y₁ ^ q = y₁ ^ q * z₀ := (mul_inv_eq_iff_eq_mul.mp hy₁_q_comm).symm
    rw [← unitaryLinearIsometryEquiv_mul_apply, ← map_mul, hcomm, map_mul,
      unitaryLinearIsometryEquiv_mul_apply]
    change unitaryLinearIsometryEquiv (ιH (y₁ ^ q))
      (((unitaryLinearIsometryEquiv (ιH z₀)).toLinearEquiv.toLinearMap) w) = _
    rw [hw, map_smul]
  have : Nontrivial E_μ := by
    obtain ⟨u, huE, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE_ne_bot
    exact ⟨⟨u, huE⟩, 0, fun h ↦ hu_ne (congrArg Subtype.val h)⟩
  let T_yq : Module.End ℂ E_μ :=
    ((unitaryLinearIsometryEquiv (ιH (y₁ ^ q))).toLinearEquiv.toLinearMap).restrict
      hy₁q_inv_E
  obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue T_yq
  obtain ⟨v_sub, hv_sub_mem, hv_sub_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp hν)
  let v₀ : EuclideanSpace ℂ (Fin n) := v_sub.1
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hv_sub_ne (Subtype.ext h0)
  have hz₀_v₀ : unitaryLinearIsometryEquiv (ιH z₀) v₀ = μ₀ • v₀ :=
    Module.End.mem_genEigenspace_one.mp v_sub.2
  have hy₁q_v₀ : unitaryLinearIsometryEquiv (ιH (y₁ ^ q)) v₀ = ν • v₀ :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv_sub_mem)
  have hμ₀_prim : IsPrimitiveRoot μ₀ p := by
    have hpow_z₀ : ∀ r : ℕ,
        unitaryLinearIsometryEquiv (ιH (z₀ ^ r)) v₀ = (μ₀ ^ r) • v₀ := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', map_mul, unitaryLinearIsometryEquiv_mul_apply, ih, map_smul,
          hz₀_v₀, smul_smul, pow_succ]
    have h1 : μ₀ ^ p = 1 := by
      have hm := hpow_z₀ (orderOf z₀)
      rw [pow_orderOf_eq_one, map_one, unitaryLinearIsometryEquiv_one] at hm
      change v₀ = _ at hm
      rw [hz₀_ord] at hm
      have hsub : (μ₀ ^ p - 1) • v₀ = 0 := by
        rw [sub_smul, one_smul, ← hm, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀_ne)
    refine (IsPrimitiveRoot.iff_def μ₀ p).mpr ⟨h1, fun l hl ↦ ?_⟩
    by_contra hndvd
    let rem := l % p
    have hrem_lt : rem < p := Nat.mod_lt l hp_prime.pos
    have hrem_pos : 0 < rem := Nat.pos_of_ne_zero (fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0))
    have hμ_rem : μ₀ ^ rem = 1 := by
      have hdiv := Nat.div_add_mod l p
      have h2 : μ₀ ^ l = (μ₀ ^ p) ^ (l / p) * μ₀ ^ rem := by
        conv_lhs => rw [← hdiv, pow_add, pow_mul]
      rwa [hl, h1, one_pow, one_mul, eq_comm] at h2
    have hz_rem_ne : ιH (z₀ ^ rem) ≠ 1 := fun h_one ↦
      pow_ne_one_of_lt_orderOf hrem_pos.ne' (hz₀_ord ▸ hrem_lt)
        (hιH_inj (h_one.trans (map_one ιH).symm))
    refine hfpf (ιH (z₀ ^ rem)) (hιH_mem _) hz_rem_ne v₀ hv₀_ne ?_
    rw [hpow_z₀ rem, hμ_rem, one_smul]
  have hz₀_shift : ∀ m : ℕ,
      unitaryLinearIsometryEquiv (ιH z₀)
        (unitaryLinearIsometryEquiv (ιH (y₁⁻¹ ^ m)) v₀) =
        (μ₀ ^ (r₁ ^ m)) • unitaryLinearIsometryEquiv (ιH (y₁⁻¹ ^ m)) v₀ := by
    intro m
    have hconj_m : z₀ * y₁⁻¹ ^ m = y₁⁻¹ ^ m * z₀ ^ (r₁ ^ m) := by
      calc z₀ * y₁⁻¹ ^ m = (y₁ ^ m)⁻¹ * (y₁ ^ m * z₀ * (y₁ ^ m)⁻¹) := by group
        _ = y₁⁻¹ ^ m * z₀ ^ (r₁ ^ m) := by rw [hy₁_pow_z₀ m, inv_pow]
    have hpow_z₀ : ∀ r : ℕ,
        unitaryLinearIsometryEquiv (ιH (z₀ ^ r)) v₀ = (μ₀ ^ r) • v₀ := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', map_mul, unitaryLinearIsometryEquiv_mul_apply, ih, map_smul,
          hz₀_v₀, smul_smul, pow_succ]
    rw [← unitaryLinearIsometryEquiv_mul_apply, ← map_mul, hconj_m, map_mul,
      unitaryLinearIsometryEquiv_mul_apply, hpow_z₀, map_smul]
  have hp_eq7 : p = 7 := by
    have h7 := orderOf_eq_seven_of_three_eigenvalues_admissible hn_pos
      (hcyc (ιH z₀) (hιH_mem z₀))
      (μ := fun s_i : Fin 3 ↦ μ₀ ^ (r₁ ^ s_i.1))
      (v := fun s_i : Fin 3 ↦ unitaryLinearIsometryEquiv (ιH (y₁⁻¹ ^ s_i.1)) v₀)
      (fun s_i h0 ↦ hv₀_ne ((map_eq_zero_iff _
        (unitaryLinearIsometryEquiv _).injective).mp h0))
      (fun s_i ↦ hz₀_shift s_i.1)
      (fun s₁ s₂ hne heq ↦ by
        have hmod : (r₁ ^ s₁.1) % p = (r₁ ^ s₂.1) % p := by
          have h1 : μ₀ ^ ((r₁ ^ s₁.1) % p) = μ₀ ^ ((r₁ ^ s₂.1) % p) := by
            have hd1 := Nat.div_add_mod (r₁ ^ s₁.1) p
            have hd2 := Nat.div_add_mod (r₁ ^ s₂.1) p
            have hp1 : μ₀ ^ (r₁ ^ s₁.1) = μ₀ ^ ((r₁ ^ s₁.1) % p) := by
              conv_lhs => rw [← hd1, pow_add, pow_mul, hμ₀_prim.pow_eq_one, one_pow, one_mul]
            have hp2 : μ₀ ^ (r₁ ^ s₂.1) = μ₀ ^ ((r₁ ^ s₂.1) % p) := by
              conv_lhs => rw [← hd2, pow_add, pow_mul, hμ₀_prim.pow_eq_one, one_pow, one_mul]
            rwa [hp1, hp2] at heq
          exact hμ₀_prim.pow_inj (Nat.mod_lt _ hp_prime.pos) (Nat.mod_lt _ hp_prime.pos) h1
        exact hr₁_distinct (s₁.2.trans_le hq_ge3) (s₂.2.trans_le hq_ge3)
          (Fin.val_ne_of_ne hne) hmod)
    rwa [hιH_ord, hz₀_ord] at h7
  have hq_eq3 : q = 3 := by
    rw [hp_eq7] at hr₁_lt hr₁_q_mod1
    have hr6 : (r₁ ^ 6) % 7 = 1 := by
      have : r₁ = 0 ∨ r₁ = 2 ∨ r₁ = 3 ∨ r₁ = 4 ∨ r₁ = 5 ∨ r₁ = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [zero_pow hq_prime.ne_zero] at hr₁_q_mod1; simp at hr₁_q_mod1
      · decide
      · decide
      · decide
      · decide
      · decide
    by_contra hq_ne3
    have hcop_q6 : Nat.Coprime q 6 := by
      change Nat.Coprime q (2 * 3)
      refine Nat.Coprime.mul_right (hq_prime.coprime_iff_not_dvd.mpr fun hd ↦ ?_)
        (hq_prime.coprime_iff_not_dvd.mpr fun hd ↦ ?_)
      · have := (Nat.dvd_prime Nat.prime_two).mp hd; omega
      · have := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd; omega
    have hinj : Function.Injective (fun x : Fin 6 ↦ (⟨(q * x.1) % 6, Nat.mod_lt _ (by decide)⟩ :
        Fin 6)) := by
      intro x y hxy
      have hm : (q * x.1) % 6 = (q * y.1) % 6 := congrArg Fin.val hxy
      wlog hle : x.1 ≤ y.1 generalizing x y
      · exact (this hxy.symm hm.symm (by omega)).symm
      have hdv := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left q hle)).mp hm
      rw [← Nat.mul_sub_left_distrib] at hdv
      have h0 := Nat.eq_zero_of_dvd_of_lt (hcop_q6.symm.dvd_of_dvd_mul_left hdv) (by omega)
      exact Fin.ext (by omega)
    obtain ⟨c_6, hc_6⟩ := Finite.surjective_of_injective hinj ⟨1, by decide⟩
    have hqc_mod : (q * c_6.1) % 6 = 1 := congrArg Fin.val hc_6
    have hr_pow7 : ∀ a k : ℕ, a % 7 = 1 → (a ^ k) % 7 = 1 := by
      intro a k ha
      induction k with
      | zero => rw [pow_zero]; decide
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih, ha]
    have h1 : (r₁ ^ (q * c_6.1)) % 7 = 1 := by
      rw [pow_mul]; exact hr_pow7 _ _ hr₁_q_mod1
    have hdiv6 := Nat.div_add_mod (q * c_6.1) 6
    rw [← hdiv6, pow_add, pow_mul, hqc_mod, pow_one, Nat.mul_mod, hr_pow7 _ _ hr6,
      one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hr₁_lt] at h1
    exact hr₁_ne1 h1
  have hν_ne0 : ν ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hy₁q_v₀
    exact hv₀_ne ((map_eq_zero_iff _ (unitaryLinearIsometryEquiv _).injective).mp
      hy₁q_v₀)
  let P_cube : ℂ[X] := Polynomial.X ^ 3 - Polynomial.C ν
  have hP_deg : P_cube.degree ≠ 0 := by
    dsimp [P_cube]
    rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < 3) ν]
    decide
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root P_cube hP_deg
  have hα_pow3 : α ^ 3 = ν := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hα_root
    exact sub_eq_zero.mp hα_root
  have hα_ne0 : α ≠ 0 := fun h0 ↦ hν_ne0 (by rw [← hα_pow3, h0, zero_pow (by decide)])
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω_prim : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  let v₁ : EuclideanSpace ℂ (Fin n) := unitaryLinearIsometryEquiv (ιH y₁⁻¹) v₀
  let v₂ : EuclideanSpace ℂ (Fin n) := unitaryLinearIsometryEquiv (ιH (y₁⁻¹ ^ 2)) v₀
  let w_vec : Fin 3 → EuclideanSpace ℂ (Fin n) :=
    fun r ↦ v₀ + (α * ω ^ r.1) • v₁ + (α * ω ^ r.1) ^ 2 • v₂
  have hw_ne : ∀ r : Fin 3, w_vec r ≠ 0 := by
    intro r
    have h01 : μ₀ ^ (r₁ ^ 0) ≠ μ₀ ^ (r₁ ^ 1) := by
      intro heq
      have heq' : μ₀ ^ 1 = μ₀ ^ r₁ := by rwa [pow_zero, pow_one r₁] at heq
      exact hr₁_ne1 (hμ₀_prim.pow_inj hp_prime.one_lt hr₁_lt heq').symm
    have h02 : μ₀ ^ (r₁ ^ 0) ≠ μ₀ ^ (r₁ ^ 2) := by
      intro heq
      have hd2 := Nat.div_add_mod (r₁ ^ 2) p
      have hp2 : μ₀ ^ (r₁ ^ 2) = μ₀ ^ ((r₁ ^ 2) % p) := by
        conv_lhs => rw [← hd2, pow_add, pow_mul, hμ₀_prim.pow_eq_one, one_pow, one_mul]
      have heq' : μ₀ ^ 1 = μ₀ ^ ((r₁ ^ 2) % p) := by rwa [pow_zero, hp2] at heq
      have hmod0 : (r₁ ^ 2) % p = 1 :=
        (hμ₀_prim.pow_inj hp_prime.one_lt (Nat.mod_lt _ hp_prime.pos) heq').symm
      exact hr₁_distinct (m₁ := 0) (m₂ := 2) (by omega) (by omega) (by decide)
        (by rw [pow_zero, Nat.mod_eq_of_lt hp_prime.one_lt, hmod0])
    let T_z₀ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
      (unitaryLinearIsometryEquiv (ιH z₀)).toLinearEquiv.toLinearMap
    have he₀ : T_z₀ v₀ = (μ₀ ^ (r₁ ^ 0)) • v₀ := by
      change unitaryLinearIsometryEquiv (ιH z₀) v₀ = _
      rw [pow_zero, pow_one, hz₀_v₀]
    have he₁ : T_z₀ ((α * ω ^ r.1) • v₁) = (μ₀ ^ (r₁ ^ 1)) • ((α * ω ^ r.1) • v₁) := by
      rw [map_smul]
      change (α * ω ^ r.1) • unitaryLinearIsometryEquiv (ιH z₀)
        (unitaryLinearIsometryEquiv (ιH y₁⁻¹) v₀) = _
      have hs1 := hz₀_shift 1
      rw [pow_one y₁⁻¹] at hs1
      rw [hs1, smul_comm]
    have he₂ : T_z₀ ((α * ω ^ r.1) ^ 2 • v₂) =
        (μ₀ ^ (r₁ ^ 2)) • ((α * ω ^ r.1) ^ 2 • v₂) := by
      rw [map_smul]
      change (α * ω ^ r.1) ^ 2 • unitaryLinearIsometryEquiv (ιH z₀)
        (unitaryLinearIsometryEquiv (ιH (y₁⁻¹ ^ 2)) v₀) = _
      rw [hz₀_shift 2, smul_comm]
    exact vandermonde_three_ne_zero hv₀_ne h01 h02 he₀ he₁ he₂
  have hw_eig : ∀ r : Fin 3,
      unitaryLinearIsometryEquiv (ιH y₁) (w_vec r) = (α * ω ^ r.1) • w_vec r := by
    intro r
    let c := α * ω ^ r.1
    have hc3 : c ^ 3 = ν := by
      dsimp [c]
      rw [mul_pow, hα_pow3, ← pow_mul, mul_comm r.1 3, pow_mul, hω_prim.pow_eq_one,
        one_pow, mul_one]
    have hy₁_v₁ : unitaryLinearIsometryEquiv (ιH y₁) v₁ = v₀ := by
      dsimp [v₁]
      rw [← unitaryLinearIsometryEquiv_mul_apply, ← map_mul, mul_inv_cancel, map_one,
        unitaryLinearIsometryEquiv_one]; rfl
    have hy₁_v₂ : unitaryLinearIsometryEquiv (ιH y₁) v₂ = v₁ := by
      dsimp [v₂, v₁]
      rw [← unitaryLinearIsometryEquiv_mul_apply, ← map_mul, sq, ← mul_assoc,
        mul_inv_cancel, one_mul]
    have hy₁_v₀ : unitaryLinearIsometryEquiv (ιH y₁) v₀ = c ^ 3 • v₂ := by
      rw [hc3]
      dsimp [v₂]
      have h3 : y₁ = y₁⁻¹ ^ 2 * y₁ ^ 3 := by group
      have hq3 : y₁ ^ 3 = y₁ ^ q := by rw [hq_eq3]
      conv_lhs => rw [h3, hq3]
      rw [map_mul, unitaryLinearIsometryEquiv_mul_apply, hy₁q_v₀, map_smul]
    change unitaryLinearIsometryEquiv (ιH y₁) (v₀ + c • v₁ + c ^ 2 • v₂) =
      c • (v₀ + c • v₁ + c ^ 2 • v₂)
    rw [map_add, map_add, map_smul, map_smul, hy₁_v₀, hy₁_v₁, hy₁_v₂, smul_add, smul_add,
      smul_smul, smul_smul, ← sq, ← pow_succ']
    abel
  have hy₁_7 := orderOf_eq_seven_of_three_eigenvalues_admissible hn_pos
    (hcyc (ιH y₁) (hιH_mem y₁))
    (μ := fun r : Fin 3 ↦ α * ω ^ r.1)
    (v := w_vec) hw_ne hw_eig
    (fun r₁ r₂ hne heq ↦ hne (Fin.ext (hω_prim.pow_inj r₁.2 r₂.2
      (mul_left_cancel₀ hα_ne0 heq))))
  rw [hιH_ord, hy₁_ord, hq_eq3] at hy₁_7
  have h7_ndvd : ¬ (7 ∣ 3 ^ k₁) := by
    intro hd
    have := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
      ((by decide : Nat.Prime 7).dvd_of_dvd_pow hd))
    omega
  exact h7_ndvd (hy₁_7 ▸ dvd_rfl)

/-- **Admissibility of finite fixed-point-free groups from cyclic subgroups**: if `G₀ ≤ U(n)` is
finite and fixed-point-free and every cyclic subgroup `⟨U⟩` (`U ∈ G₀`) is an admissible rational
unitary subgroup, then `G₀` is cyclic and is an admissible rational unitary subgroup. -/
theorem isAdmissibleRationalUnitaryGroup_of_forall_zpowers {n : ℕ}
    {G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    (hfin : (G₀ : Set (Matrix.unitaryGroup (Fin n) ℂ)).Finite)
    (hfpf : IsFixedPointFreeUnitarySubgroup G₀)
    (hcyc : ∀ U ∈ G₀, IsAdmissibleRationalUnitaryGroup (Subgroup.zpowers U)) :
    IsAdmissibleRationalUnitaryGroup G₀ := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨1, Or.inl ⟨1, 1, norm_one, le_rfl, IsPrimitiveRoot.one, ?_⟩⟩
    ext V
    have hV1 : V = 1 := by ext i; exact Fin.elim0 i
    subst hV1
    simp
  · suffices hG₀_cyc : IsCyclic G₀ by
      obtain ⟨g₀, hg₀⟩ := hG₀_cyc.exists_generator
      have hEq : G₀ = Subgroup.zpowers g₀.1 := by
        ext U
        constructor
        · intro hU
          obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hg₀ ⟨U, hU⟩)
          exact ⟨z, congrArg Subtype.val hz⟩
        · rintro ⟨z, rfl⟩
          exact G₀.zpow_mem g₀.2 z
      rw [hEq]
      exact hcyc g₀.1 g₀.2
    by_contra hnot_cyc
    have hnonab_G₀ : ¬ ∀ x ∈ G₀, ∀ y ∈ G₀, x * y = y * x := fun hab ↦
      hnot_cyc (isCyclic_of_abelian_fixedPointFree_unitarySubgroup hn_pos hfin hab hfpf)
    have : Finite G₀ := hfin.to_subtype
    cases nonempty_fintype G₀
    let nonAbSubs : Finset (Subgroup G₀) :=
      Finset.univ.filter (fun H : Subgroup G₀ ↦ ¬ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x)
    have htop_nonab : (⊤ : Subgroup G₀) ∈ nonAbSubs := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hall ↦ hnonab_G₀ fun x hx y hy ↦ ?_⟩
      exact congrArg Subtype.val (hall ⟨x, hx⟩ trivial ⟨y, hy⟩ trivial)
    obtain ⟨H, hH_mem, hH_min⟩ :=
      Finset.exists_min_image nonAbSubs (fun K : Subgroup G₀ ↦ Nat.card K) ⟨⊤, htop_nonab⟩
    have hH_nonab : ¬ ∀ x y : H, x * y = y * x := by
      have hn := (Finset.mem_filter.mp hH_mem).2
      intro hall; apply hn
      intro x hx y hy
      exact congrArg Subtype.val (hall ⟨x, hx⟩ ⟨y, hy⟩)
    have hH_proper_ab : ∀ K : Subgroup H, K ≠ ⊤ → ∀ x ∈ K, ∀ y ∈ K, x * y = y * x := by
      intro K hK_ne x hx y hy
      let K_G : Subgroup G₀ := K.map H.subtype
      have hKG_card : Nat.card K_G < Nat.card H := by
        have hc1 : Nat.card K_G = Nat.card K :=
          Nat.card_congr (K.equivMapOfInjective H.subtype H.subtype_injective).toEquiv.symm
        obtain ⟨z, _, hzK⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hK_ne)
        have hc2 : Fintype.card K < Fintype.card H :=
          Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
            (b := z) (fun ⟨u, hu⟩ ↦ hzK (hu ▸ u.2))
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc1 ⊢
        omega
      have hKG_not : K_G ∉ nonAbSubs := fun hmem ↦ by
        have := hH_min K_G hmem; omega
      have hKG_ab : ∀ a ∈ K_G, ∀ b ∈ K_G, a * b = b * a := by
        by_contra hnab
        exact hKG_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnab⟩)
      apply H.subtype_injective
      rw [map_mul, map_mul]
      exact hKG_ab (H.subtype x) (Subgroup.mem_map_of_mem _ hx)
        (H.subtype y) (Subgroup.mem_map_of_mem _ hy)
    obtain ⟨M, hM_norm, hM_ne_top, hM_max⟩ :=
      exists_normal_maximal_of_minimal_nonabelian hH_nonab hH_proper_ab
    let ιH : H →* Matrix.unitaryGroup (Fin n) ℂ := G₀.subtype.comp H.subtype
    have hιH_inj : Function.Injective ιH := G₀.subtype_injective.comp H.subtype_injective
    have hιH_mem : ∀ h : H, ιH h ∈ G₀ := fun h ↦ h.1.2
    have hιH_ord : ∀ h : H, orderOf (ιH h) = orderOf h := fun h ↦ orderOf_injective ιH hιH_inj h
    have hM_cyc : IsCyclic M := by
      let M_U : Subgroup (Matrix.unitaryGroup (Fin n) ℂ) := M.map ιH
      have hMU_sub :
          (M_U : Set (Matrix.unitaryGroup (Fin n) ℂ)) ⊆
            (G₀ : Set (Matrix.unitaryGroup (Fin n) ℂ)) := by
        rintro _ ⟨h, _, rfl⟩; exact hιH_mem h
      have hMU_ab : ∀ a ∈ M_U, ∀ b ∈ M_U, a * b = b * a := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        rw [← map_mul, ← map_mul, hH_proper_ab M hM_ne_top x hx y hy]
      have hMU_fpf : IsFixedPointFreeUnitarySubgroup M_U :=
        fun U hU ↦ hfpf U (hMU_sub hU)
      have hMU_cyc : IsCyclic M_U :=
        isCyclic_of_abelian_fixedPointFree_unitarySubgroup hn_pos (hfin.subset hMU_sub)
          hMU_ab hMU_fpf
      let eM : M ≃* M_U := M.equivMapOfInjective ιH hιH_inj
      exact isCyclic_of_surjective eM.symm eM.symm.surjective
    obtain ⟨x₀_M, hx₀_M⟩ := hM_cyc.exists_generator
    let x₀ : H := x₀_M.1
    have hM_eq_zpow : M = Subgroup.zpowers x₀ := by
      ext h
      constructor
      · intro hh
        obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hx₀_M ⟨h, hh⟩)
        exact ⟨z, congrArg Subtype.val hz⟩
      · rintro ⟨z, rfl⟩
        exact M.zpow_mem x₀_M.2 z
    let q : ℕ := Nat.card (H ⧸ M)
    have hcard_top_Q : Nat.card (⊤ : Subgroup (H ⧸ M)) = q :=
      Nat.card_congr Subgroup.topEquiv.toEquiv
    have hq_prime : q.Prime := by
      obtain ⟨y_w, _, hy_notM⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hM_ne_top)
      let g_q : H ⧸ M := QuotientGroup.mk' M y_w
      have hgq_ne1 : g_q ≠ 1 := fun h1 ↦ hy_notM ((QuotientGroup.eq_one_iff y_w).mp h1)
      have hsub_simple : ∀ K : Subgroup (H ⧸ M), K = ⊥ ∨ K = ⊤ := by
        intro K
        let K' : Subgroup H := K.comap (QuotientGroup.mk' M)
        have hMK' : M ≤ K' := fun m hm ↦ by
          change (m : H ⧸ M) ∈ K
          rw [(QuotientGroup.eq_one_iff m).mpr hm]
          exact K.one_mem
        by_cases hEq : M = K'
        · left
          ext z
          refine Quotient.inductionOn z fun h ↦ ?_
          simp only [Subgroup.mem_bot]
          change (h : H ⧸ M) ∈ K ↔ (h : H ⧸ M) = 1
          rw [QuotientGroup.eq_one_iff]
          change h ∈ K' ↔ h ∈ M
          rw [hEq]
        · right
          have htop := hM_max K' (lt_of_le_of_ne hMK' hEq)
          ext z
          refine Quotient.inductionOn z fun h ↦ ?_
          simp only [Subgroup.mem_top, iff_true]
          exact (htop ▸ Subgroup.mem_top h : h ∈ K')
      have hzpow_top : Subgroup.zpowers g_q = ⊤ :=
        (hsub_simple (Subgroup.zpowers g_q)).resolve_left
          (fun hbot ↦ hgq_ne1 (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers g_q)))
      have hord_eq_q : orderOf g_q = q := by
        rw [← hcard_top_Q, ← hzpow_top, Nat.card_zpowers]
      have hq_ge2 : 2 ≤ q := by
        rw [← hord_eq_q]
        have hpos : 0 < orderOf g_q := orderOf_pos g_q
        by_contra hlt; have h1 : orderOf g_q = 1 := by omega
        exact hgq_ne1 (orderOf_eq_one_iff.mp h1)
      let p_f := q.minFac
      have hpf_prime : p_f.Prime := Nat.minFac_prime (by omega)
      obtain ⟨r_f, hq_rf⟩ := Nat.minFac_dvd q
      by_cases hrf1 : r_f = 1
      · rw [hq_rf, hrf1, mul_one]; exact hpf_prime
      · exfalso
        have hrf_pos : 1 < r_f := by
          rcases r_f with _ | _ | _
          · simp at hq_rf; omega
          · exact False.elim (hrf1 rfl)
          · omega
        let g' : H ⧸ M := g_q ^ r_f
        have hg'_ne1 : g' ≠ 1 :=
          pow_ne_one_of_lt_orderOf (by omega)
            (by rw [hord_eq_q, hq_rf]; nlinarith [hpf_prime.two_le])
        have hg'_top : Subgroup.zpowers g' = ⊤ :=
          (hsub_simple (Subgroup.zpowers g')).resolve_left
            (fun hbot ↦ hg'_ne1 (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers g')))
        have hg'_pow : g' ^ p_f = 1 := by
          dsimp [g']; rw [← pow_mul, mul_comm, ← hq_rf, ← hord_eq_q, pow_orderOf_eq_one]
        have hcard_g' : Nat.card (Subgroup.zpowers g') ≤ p_f := by
          rw [Nat.card_zpowers]
          exact Nat.le_of_dvd hpf_prime.pos (orderOf_dvd_iff_pow_eq_one.mpr hg'_pow)
        rw [hg'_top, hcard_top_Q] at hcard_g'
        nlinarith [hpf_prime.two_le]
    obtain ⟨y₀, _, hy₀_notM⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hM_ne_top)
    obtain ⟨k_q, u_q, hy₀_ord, hq_ndvd_u⟩ :=
      exists_prime_pow_factor (orderOf y₀) (orderOf_pos y₀) q hq_prime
    let y : H := y₀ ^ u_q
    have hy_notM : y ∉ M := by
      intro hyM
      have hmk1 : (QuotientGroup.mk' M y₀) ^ u_q = 1 := by
        rw [← map_pow]; exact (QuotientGroup.eq_one_iff y).mpr hyM
      have hmk_ne1 : QuotientGroup.mk' M y₀ ≠ 1 :=
        fun h1 ↦ hy₀_notM ((QuotientGroup.eq_one_iff y₀).mp h1)
      have hord_mk_dvd_q : orderOf (QuotientGroup.mk' M y₀) ∣ q := orderOf_dvd_natCard _
      have hord_mk_eq_q : orderOf (QuotientGroup.mk' M y₀) = q :=
        ((hq_prime.dvd_iff_eq (fun h1 ↦ hmk_ne1 (orderOf_eq_one_iff.mp h1))).mp
          hord_mk_dvd_q).symm
      exact hq_ndvd_u (hord_mk_eq_q ▸ orderOf_dvd_iff_pow_eq_one.mpr hmk1)
    have hk_q_pos : 1 ≤ k_q := by
      rcases Nat.eq_zero_or_pos k_q with rfl | hp
      · rw [pow_zero, one_mul] at hy₀_ord
        refine False.elim (hy_notM ?_)
        dsimp [y]
        rw [← hy₀_ord, pow_orderOf_eq_one]
        exact M.one_mem
      · exact hp
    have hy_ord : orderOf y = q ^ k_q := by
      dsimp [y]
      have hu_pos : 0 < u_q := Nat.pos_of_ne_zero fun h0 ↦ hq_ndvd_u (h0 ▸ dvd_zero q)
      rw [orderOf_pow' y₀ hu_pos.ne']
      have hcop : Nat.Coprime (q ^ k_q) u_q :=
        (hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_u).pow_left k_q
      have hgcd : (orderOf y₀).gcd u_q = u_q := by
        rw [hy₀_ord]
        exact Nat.gcd_mul_of_coprime_of_dvd hcop dvd_rfl
      rw [hgcd, hy₀_ord, Nat.mul_div_cancel _ hu_pos]
    have hy_not_comm_x₀ : y * x₀ ≠ x₀ * y := by
      intro hcomm
      have hcomm_M : ∀ m_el ∈ M, y * m_el = m_el * y := by
        intro m_el hm_el
        rw [hM_eq_zpow] at hm_el
        obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hm_el
        exact Commute.zpow_right hcomm z
      have hmk_y_ne1 : QuotientGroup.mk' M y ≠ 1 :=
        fun h1 ↦ hy_notM ((QuotientGroup.eq_one_iff y).mp h1)
      have hmk_y_ord : orderOf (QuotientGroup.mk' M y) = q :=
        ((hq_prime.dvd_iff_eq (fun h1 ↦ hmk_y_ne1 (orderOf_eq_one_iff.mp h1))).mp
          (orderOf_dvd_natCard _)).symm
      have hmk_surj : ∀ w : H ⧸ M, w ∈ Subgroup.zpowers (QuotientGroup.mk' M y) := by
        have hcard_eq : Fintype.card (Subgroup.zpowers (QuotientGroup.mk' M y)) =
            Fintype.card (H ⧸ M) := by
          rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_zpowers, hmk_y_ord]
        have htop : Subgroup.zpowers (QuotientGroup.mk' M y) = ⊤ := by
          ext w
          simp only [Subgroup.mem_top, iff_true]
          by_contra hw
          have hlt := Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
            (b := w) (fun ⟨u, hu⟩ ↦ hw (hu ▸ u.2))
          rw [hcard_eq] at hlt
          exact lt_irrefl _ hlt
        intro w; exact htop ▸ Subgroup.mem_top w
      have hdecomp : ∀ h : H, ∃ m_el ∈ M, ∃ z : ℤ, h = m_el * y ^ z := by
        intro h
        obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hmk_surj (QuotientGroup.mk' M h))
        have hmem : h * (y ^ z)⁻¹ ∈ M := by
          apply (QuotientGroup.eq_one_iff _).mp
          change QuotientGroup.mk' M (h * (y ^ z)⁻¹) = 1
          rw [map_mul, map_inv, map_zpow, hz, mul_inv_cancel]
        exact ⟨h * (y ^ z)⁻¹, hmem, z, by group⟩
      apply hH_nonab
      intro h₁ h₂
      obtain ⟨m₁, hm₁, z₁, rfl⟩ := hdecomp h₁
      obtain ⟨m₂, hm₂, z₂, rfl⟩ := hdecomp h₂
      have hm12 := hH_proper_ab M hM_ne_top m₁ hm₁ m₂ hm₂
      have hyz1_m2 : y ^ z₁ * m₂ = m₂ * y ^ z₁ := Commute.zpow_left (hcomm_M m₂ hm₂) z₁
      have hyz2_m1 : y ^ z₂ * m₁ = m₁ * y ^ z₂ := Commute.zpow_left (hcomm_M m₁ hm₁) z₂
      have hyz12 : y ^ z₁ * y ^ z₂ = y ^ z₂ * y ^ z₁ := by
        rw [← zpow_add, ← zpow_add, add_comm]
      calc
        (m₁ * y ^ z₁) * (m₂ * y ^ z₂) = m₁ * (y ^ z₁ * m₂) * y ^ z₂ := by group
        _ = (m₁ * m₂) * (y ^ z₁ * y ^ z₂) := by rw [hyz1_m2]; group
        _ = (m₂ * m₁) * (y ^ z₂ * y ^ z₁) := by rw [hm12, hyz12]
        _ = m₂ * (m₁ * y ^ z₂) * y ^ z₁ := by group
        _ = m₂ * (y ^ z₂ * m₁) * y ^ z₁ := by rw [← hyz2_m1]
        _ = (m₂ * y ^ z₂) * (m₁ * y ^ z₁) := by group
    have hq_ge3 : 3 ≤ q := by
      have hq2 := hq_prime.two_le
      by_contra hlt
      have hq_eq2 : q = 2 := by omega
      have heven_y : Even (orderOf (ιH y)) := by
        rw [hιH_ord, hy_ord, hq_eq2]
        refine ⟨2 ^ (k_q - 1), ?_⟩
        have h1 : 2 ^ k_q = 2 * 2 ^ (k_q - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hk_q_pos]
        rw [h1, two_mul]
      obtain ⟨c, hc⟩ := scalar_of_even_order_admissible hn_pos heven_y (hcyc (ιH y) (hιH_mem y))
      apply hy_not_comm_x₀
      apply hιH_inj
      apply Subtype.ext
      change (ιH y).1 * (ιH x₀).1 = (ιH x₀).1 * (ιH y).1
      rw [hc]
      simp
    obtain ⟨p, s, u_p, hp_prime, hm_up, hp_ndvd_up, hy_x₁_ne'⟩ :=
      exists_prime_pow_noncomm (orderOf_pos x₀) hy_not_comm_x₀
    let x₁ : H := x₀ ^ u_p
    have hy_x₁_ne : y * x₁ ≠ x₁ * y := hy_x₁_ne'
    have hs_pos : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with rfl | hp
      · exfalso; apply hy_x₁_ne
        dsimp [x₁]
        have hm1 : u_p = orderOf x₀ := by rw [hm_up, pow_zero, one_mul]
        rw [hm1, pow_orderOf_eq_one, mul_one, one_mul]
      · exact hp
    have hx₁_ord : orderOf x₁ = p ^ s := by
      dsimp [x₁]
      have hup_pos : 0 < u_p := Nat.pos_of_ne_zero fun h0 ↦ hp_ndvd_up (h0 ▸ dvd_zero p)
      rw [orderOf_pow' x₀ hup_pos.ne']
      have hcop : Nat.Coprime (p ^ s) u_p :=
        (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_up).pow_left s
      have hgcd : (orderOf x₀).gcd u_p = u_p := by
        rw [hm_up]
        exact Nat.gcd_mul_of_coprime_of_dvd hcop dvd_rfl
      rw [hgcd, hm_up, Nat.mul_div_cancel _ hup_pos]
    have hp_ge3 : 3 ≤ p := by
      have hp2 := hp_prime.two_le
      by_contra hlt
      have hp_eq2 : p = 2 := by omega
      have heven_x₁ : Even (orderOf (ιH x₁)) := by
        rw [hιH_ord, hx₁_ord, hp_eq2]
        refine ⟨2 ^ (s - 1), ?_⟩
        have h1 : 2 ^ s = 2 * 2 ^ (s - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hs_pos]
        rw [h1, two_mul]
      obtain ⟨c, hc⟩ := scalar_of_even_order_admissible hn_pos heven_x₁ (hcyc (ιH x₁) (hιH_mem x₁))
      apply hy_x₁_ne
      apply hιH_inj
      apply Subtype.ext
      change (ιH y).1 * (ιH x₁).1 = (ιH x₁).1 * (ιH y).1
      rw [hc]
      simp
    have hconj_x₁_mem : y * x₁ * y⁻¹ ∈ Subgroup.zpowers x₁ := by
      have hmem_M : y * x₁ * y⁻¹ ∈ M := by
        have hx₁_M : x₁ ∈ M := by rw [hM_eq_zpow]; exact ⟨u_p, zpow_natCast x₀ u_p⟩
        exact hM_norm.conj_mem x₁ hx₁_M y
      rw [hM_eq_zpow] at hmem_M
      obtain ⟨z_exp, hz_exp⟩ := Subgroup.mem_zpowers_iff.mp hmem_M
      have hpow1 : (x₀ ^ z_exp) ^ (p ^ s) = 1 := by
        rw [hz_exp, ← conj_pow_eq, ← hx₁_ord, pow_orderOf_eq_one, mul_one, mul_inv_cancel]
      rw [← zpow_natCast, ← zpow_mul] at hpow1
      have hdvd_z : ((orderOf x₀ : ℕ) : ℤ) ∣ z_exp * ((p ^ s : ℕ) : ℤ) :=
        orderOf_dvd_iff_zpow_eq_one.mpr hpow1
      rw [hm_up, Nat.cast_mul, mul_comm z_exp] at hdvd_z
      have hup_dvd : (u_p : ℤ) ∣ z_exp :=
        (mul_dvd_mul_iff_left (by exact_mod_cast (pow_pos hp_prime.pos s).ne')).mp hdvd_z
      obtain ⟨k_z, rfl⟩ := hup_dvd
      refine ⟨k_z, ?_⟩
      change x₁ ^ k_z = y * x₁ * y⁻¹
      have hx1_z : x₁ ^ k_z = (x₀ ^ (u_p : ℤ)) ^ k_z := by
        dsimp [x₁]
        rw [zpow_natCast]
      rw [hx1_z, ← zpow_mul, hz_exp]
    obtain ⟨t_int, ht_int⟩ := Subgroup.mem_zpowers_iff.mp hconj_x₁_mem
    let ps : ℕ := p ^ s
    have hps_pos : (0 : ℤ) < (ps : ℤ) := by exact_mod_cast pow_pos hp_prime.pos s
    let t : ℕ := (t_int % (ps : ℤ)).toNat
    have ht_lt : t < p ^ s :=
      (Int.toNat_lt (Int.emod_nonneg t_int hps_pos.ne')).2 (Int.emod_lt_of_pos t_int hps_pos)
    have hyx₁ : y * x₁ * y⁻¹ = x₁ ^ t := by
      rw [← ht_int]
      have hx₁_ps : x₁ ^ (ps : ℤ) = 1 := by
        rw [zpow_natCast]; dsimp [ps]; rw [← hx₁_ord, pow_orderOf_eq_one]
      conv_lhs => rw [← Int.emod_add_mul_ediv t_int (ps : ℤ)]
      rw [zpow_add, zpow_mul, hx₁_ps, one_zpow, mul_one, ← zpow_natCast,
        Int.toNat_of_nonneg (Int.emod_nonneg t_int hps_pos.ne')]
    have hy_pow_x₁ : ∀ m : ℕ, y ^ m * x₁ * (y ^ m)⁻¹ = x₁ ^ (t ^ m) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hmul : y ^ (m + 1) * x₁ * (y ^ (m + 1))⁻¹ =
            y * (y ^ m * x₁ * (y ^ m)⁻¹) * y⁻¹ := by rw [pow_succ']; group
        rw [hmul, ih, conj_pow_eq, hyx₁, ← pow_mul, ← pow_succ']
    let z₀ : H := x₁ ^ (p ^ (s - 1))
    have hz₀_ord : orderOf z₀ = p := by
      dsimp [z₀]
      rw [orderOf_pow' x₁ (pow_ne_zero _ hp_prime.ne_zero), hx₁_ord,
        Nat.gcd_eq_right (Nat.pow_dvd_pow p (by omega))]
      have hsp : p ^ s = p ^ (s - 1) * p := by
        conv_lhs => rw [← Nat.sub_add_cancel hs_pos, pow_succ]
      rw [hsp, Nat.mul_div_cancel_left _ (pow_pos hp_prime.pos _)]
    have hy_pow_z₀ : ∀ m : ℕ, y ^ m * z₀ * (y ^ m)⁻¹ = z₀ ^ (t ^ m) := fun m ↦ by
      dsimp [z₀]
      rw [conj_pow_eq, hy_pow_x₁ m, ← pow_mul, mul_comm, pow_mul]
    by_cases hz₀_comm : y * z₀ * y⁻¹ = z₀
    · exact not_comm_prime_pow_semidirect_comm_socle hn_pos hfpf hcyc ιH hιH_inj hιH_mem
        hιH_ord hq_prime hk_q_pos hp_prime hs_pos hp_ge3 ht_lt hy_ord hx₁_ord hy_x₁_ne hyx₁
        hy_pow_x₁ rfl hz₀_ord hy_pow_z₀ hz₀_comm
    · obtain ⟨y₁, k₁, r₁, hy₁_ord, hy₁_q_comm, hy₁_pow_z₀, hr₁_lt, hr₁_ne1, hr₁_q_mod1,
          hr₁_distinct⟩ :=
        exists_step_noncomm_socle hq_prime hp_prime hy_ord hz₀_ord hy_pow_z₀ hz₀_comm
      exact not_comm_prime_pow_semidirect_noncomm_socle hn_pos hfpf hcyc ιH hιH_inj hιH_mem
        hιH_ord hq_prime hq_ge3 hp_prime hy₁_ord hz₀_ord hy₁_q_comm hy₁_pow_z₀ hr₁_lt hr₁_ne1
        hr₁_q_mod1 hr₁_distinct

end GlobalAdmissibility

end PaperLib.SeveralComplexVariables
