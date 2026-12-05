module

public import Mathlib.NumberTheory.GaussSum

import TauCeti.Data.Nat.Digits
import TauCeti.NumberTheory.GaussSum.Stickelberger

/-!
# Ax–Katz Combinatorial Weight Bounds and Teichmüller–Fourier Expansion

Combinatorial foundations for the Moreno–Moreno proof of the Ax–Katz theorem over finite fields
of cardinality `q = p ^ f`: the Ax–Katz exponent `μ_AK(n, S, D)`, the positive modulo-`m`
representative `posModRep`, cyclic Frobenius digit-sum shifts, the combinatorial weight bound, and
the Fourier–Teichmüller additive character expansion with Stickelberger ideal-power bounds.

## Main declarations

- `Nat.axKatzExponent`, `Nat.posModRep`, `Nat.pow_sub_one_mul_sum_digits_eq`,
  `Nat.axKatz_combinatorial_weight_bound`
- `MulChar.teichmullerFourierCoeff`, `MulChar.teichmullerFourierCoeff_def`,
  `MulChar.teichmullerFourierCoeff_zero`, `MulChar.teichmullerFourierCoeff_of_pos_of_lt`,
  `MulChar.teichmullerFourierCoeff_of_le`,
  `MulChar.card_sub_one_mul_addChar_eq_sum_teichmullerFourierCoeff`,
  `MulChar.teichmullerFourierCoeff_mem_pow`
-/

public section

namespace Nat
/-- The Ax–Katz `q`-adic divisibility exponent `μ_AK(n, S, D)`. -/
def axKatzExponent (n S D : ℕ) : ℕ := if D = 0 then n - S else (n - S + D - 1) / D

/-- Definitional unfolding of `Nat.axKatzExponent`. -/
theorem axKatzExponent_def (n S D : ℕ) :
    axKatzExponent n S D = if D = 0 then n - S else (n - S + D - 1) / D := (rfl)

/-- When `D = 0`, `axKatzExponent n S 0` reduces to `n - S`. -/
@[simp, grind =] theorem axKatzExponent_zero_right (n S : ℕ) : axKatzExponent n S 0 = n - S := (rfl)

/-- When `0 < D`, `axKatzExponent n S D = (n - S + D - 1) / D`. -/
theorem axKatzExponent_of_pos {n S D : ℕ} (hD : 0 < D) :
    axKatzExponent n S D = (n - S + D - 1) / D := ite_eq_right hD.ne'

/-- When `n ≤ S`, the Ax–Katz exponent `axKatzExponent n S D` vanishes. -/
@[simp, grind =] theorem axKatzExponent_of_le {n S D : ℕ} (h : n ≤ S) :
    axKatzExponent n S D = 0 := by
  rw [axKatzExponent_def, Nat.sub_eq_zero_of_le h, zero_add]
  split_ifs with hD; · rfl
  exact Nat.div_eq_of_lt (by omega)

/-- For `0 < D`, `axKatzExponent n S D ≤ μ` holds iff `n ≤ S + μ * D`. -/
theorem axKatzExponent_le_iff {n S D μ : ℕ} (hD : 0 < D) :
    axKatzExponent n S D ≤ μ ↔ n ≤ S + μ * D := by
  rw [axKatzExponent_of_pos hD]; rcases le_or_gt n S with hle | _
  · rw [Nat.sub_eq_zero_of_le hle, zero_add, Nat.div_eq_of_lt (by omega)]
    exact ⟨fun _ ↦ hle.trans (Nat.le_add_right _ _), fun _ ↦ Nat.zero_le _⟩
  · refine ⟨fun h ↦ ?_, fun h ↦ Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_)⟩
    · have := Nat.mod_lt (n - S + D - 1) hD; have h1 := Nat.div_add_mod (n - S + D - 1) D
      have := Nat.mul_le_mul_right D h; rw [mul_comm] at h1; omega
    · calc n - S + D - 1 < (μ * D + D - 1) + 1 := by omega
        _ = D * (μ + 1) := by
          have h1 : 1 ≤ μ * D + D := by omega
          zify [h1]; ring

/-- Positive modulo-`m` representative: `0` at `0`, `m` if `m ∣ u` (`u ≥ 1`), else `u % m`. -/
def posModRep (m u : ℕ) : ℕ := if u = 0 then 0 else if m ∣ u then m else u % m

/-- Definitional unfolding of `Nat.posModRep`. -/
theorem posModRep_def (m u : ℕ) :
    posModRep m u = if u = 0 then 0 else if m ∣ u then m else u % m := (rfl)

/-- At `u = 0`, `posModRep m 0 = 0`. -/
@[simp, grind =] theorem posModRep_zero (m : ℕ) : posModRep m 0 = 0 := (rfl)

/-- If `0 < u` and `m ∣ u`, then `posModRep m u = m`. -/
theorem posModRep_of_dvd {m u : ℕ} (hu : 0 < u) (h : m ∣ u) : posModRep m u = m := by
  rw [posModRep_def, ite_eq_right hu.ne', ite_eq_left h]

/-- If `¬ m ∣ u`, then `posModRep m u` equals the standard remainder `u % m`. -/
theorem posModRep_of_not_dvd {m u : ℕ} (h : ¬ m ∣ u) : posModRep m u = u % m := by
  rcases eq_or_ne u 0 with rfl | hu; · exact absurd (dvd_zero m) h
  rw [posModRep_def, ite_eq_right hu, ite_eq_right h]

/-- For `0 < m`, `posModRep m u = 0` holds iff `u = 0`. -/
@[simp, grind =] theorem posModRep_eq_zero_iff {m u : ℕ} (hm : 0 < m) :
    posModRep m u = 0 ↔ u = 0 := by
  rcases eq_or_ne u 0 with rfl | hu; · simp
  rw [posModRep_def, ite_eq_right hu]; split_ifs with hdvd
  · exact ⟨fun h ↦ absurd h hm.ne', fun h ↦ absurd h hu⟩
  · exact ⟨fun h ↦ absurd h (mt Nat.dvd_of_mod_eq_zero hdvd), fun h ↦ absurd h hu⟩

/-- For `0 < m` and `0 < u`, `1 ≤ posModRep m u`. -/
theorem one_le_posModRep {m u : ℕ} (hm : 0 < m) (hu : 0 < u) : 1 ≤ posModRep m u := by
  have := (posModRep_eq_zero_iff hm).not.mpr hu.ne'; omega

/-- For `0 < m`, `posModRep m u ≤ m`. -/
theorem posModRep_le {m u : ℕ} (hm : 0 < m) : posModRep m u ≤ m := by
  rw [posModRep_def]; split_ifs; · exact Nat.zero_le _
  · exact le_rfl
  · exact (Nat.mod_lt u hm).le

/-- `posModRep m u` is congruent to `u` modulo `m`. -/
theorem posModRep_modEq (m u : ℕ) : posModRep m u ≡ u [MOD m] := by
  rw [posModRep_def]; split_ifs with hu hdvd; · subst hu; rfl
  · rw [Nat.ModEq, Nat.mod_self, Nat.mod_eq_zero_of_dvd hdvd]
  · exact Nat.mod_modEq u m

/-- Subadditivity of `posModRep m` for `0 < m`. -/
theorem posModRep_add_le {m : ℕ} (hm : 0 < m) (u v : ℕ) :
    posModRep m (u + v) ≤ posModRep m u + posModRep m v := by
  rcases eq_or_ne u 0 with rfl | hu; · simp
  rcases eq_or_ne v 0 with rfl | hv; · simp
  have := one_le_posModRep hm (Nat.pos_of_ne_zero hu)
  have := one_le_posModRep hm (Nat.pos_of_ne_zero hv)
  have hcong := ((posModRep_modEq m u).add (posModRep_modEq m v)).symm
  by_cases hdvd : m ∣ posModRep m u + posModRep m v
  · exact (posModRep_le hm).trans (Nat.le_of_dvd (by omega) hdvd)
  · rw [posModRep_of_not_dvd (fun huv ↦ hdvd ((hcong.dvd_iff dvd_rfl).mp huv)),
      (hcong : (u + v) % m = (posModRep m u + posModRep m v) % m)]; exact Nat.mod_le _ _

/-- Finite-sum subadditivity of `posModRep m` for `0 < m`. -/
theorem posModRep_sum_le {ι : Type*} {m : ℕ} (hm : 0 < m) (s : Finset ι) (g : ι → ℕ) :
    posModRep m (∑ i ∈ s, g i) ≤ ∑ i ∈ s, posModRep m (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (posModRep_add_le hm _ _).trans (Nat.add_le_add_left ih _)

/-- Scalar submultiplicativity of `posModRep m` for `0 < m`. -/
theorem posModRep_mul_le {m : ℕ} (hm : 0 < m) (k u : ℕ) :
    posModRep m (k * u) ≤ k * posModRep m u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (posModRep_add_le hm _ _).trans (Nat.add_le_add_right ih _)

private lemma sum_digits_pow_sub_one {p f : ℕ} (hp : 2 ≤ p) :
    (digits p (p ^ f - 1)).sum = f * (p - 1) := by
  induction f with
  | zero => simp
  | succ f ih =>
    have hpf : 1 ≤ p ^ f := one_le_pow f p (by omega)
    have hsucc : p ^ (f + 1) - 1 = (p - 1) + p * (p ^ f - 1) := by
      calc p ^ (f + 1) - 1 = p * (p ^ f - 1 + 1) - 1 := by
            rw [pow_succ', Nat.sub_add_cancel hpf]
        _ = (p - 1) + p * (p ^ f - 1) := by rw [mul_add, mul_one]; omega
    rw [hsucc, sum_digits_add_mul (by omega), ih]; ring

/-- Cyclic Frobenius shift identity for base-`p` digit sums (`2 ≤ p`, `1 ≤ f`, `c ≤ p ^ f - 1`). -/
theorem pow_sub_one_mul_sum_digits_eq {p f c : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f) (hc : c ≤ p ^ f - 1) :
    (p ^ f - 1) * (digits p c).sum =
      (p - 1) * ∑ l ∈ Finset.range f, posModRep (p ^ f - 1) (p ^ l * c) := by
  rcases eq_or_ne c 0 with rfl | hc0; · simp
  rcases eq_or_lt_of_le hc with rfl | hclt
  · rw [sum_digits_pow_sub_one hp]; have : 1 < p ^ f := Nat.one_lt_pow (by omega) (by omega)
    rw [Finset.sum_congr rfl fun l _ ↦ posModRep_of_dvd
      (Nat.mul_pos (pow_pos (by omega) l) (by omega)) (dvd_mul_left _ _),
      Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]; ring
  · rw [← sub_one_mul_sum_pow_mul_mod_eq_mul_sum_digits hclt]; congr 1
    refine Finset.sum_congr rfl fun l _ ↦ (posModRep_of_not_dvd fun hdvd ↦ ?_).symm
    have hc1 := ((Nat.coprime_self_sub_left (one_le_pow f p (by omega))).mpr
      (Nat.Coprime.pow_right f (coprime_one_left p))).coprime_dvd_right (dvd_pow_self p (by omega))
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hc0)
      ((hc1.pow_right l).dvd_of_dvd_mul_left hdvd)) hclt.not_ge

/-- Combinatorial Ax–Katz weight bound on base-`p` digit sums modulo `p ^ f - 1`. -/
theorem axKatz_combinatorial_weight_bound {p f : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f)
    {ι σ : Type*} [Fintype ι] [Fintype σ] {M : ι → Type*} [∀ j, Fintype (M j)]
    (m : (j : ι) → M j → σ → ℕ) (d : ι → ℕ) (hd : ∀ j ν, ∑ i : σ, m j ν i ≤ d j)
    (c : (j : ι) → M j → ℕ) (hc : ∀ j ν, c j ν ≤ p ^ f - 1)
    (hC : ∀ j, p ^ f - 1 ∣ ∑ ν : M j, c j ν)
    (hU : ∀ i, p ^ f - 1 ∣ ∑ j : ι, ∑ ν : M j, c j ν * m j ν i) :
    (Fintype.card ι + axKatzExponent (Fintype.card σ) (∑ j : ι, d j) (Finset.univ.sup d)) *
        (f * (p - 1)) ≤
      ((Finset.univ.filter fun j : ι ↦ ∑ ν : M j, c j ν = 0).card + Fintype.card σ -
          (Finset.univ.filter fun i : σ ↦ 0 < ∑ j : ι, ∑ ν : M j, c j ν * m j ν i).card) *
        (f * (p - 1)) + ∑ j : ι, ∑ ν : M j, (digits p (c j ν)).sum := by
  classical
  set q1 := p ^ f - 1; set S := ∑ j : ι, d j; set D := Finset.univ.sup d
  have hq1_pos : 0 < q1 := by have : 1 < p ^ f := Nat.one_lt_pow (by omega) (by omega); omega
  set C : ι → ℕ := fun j ↦ ∑ ν : M j, c j ν
  set U : σ → ℕ := fun i ↦ ∑ j : ι, ∑ ν : M j, c j ν * m j ν i
  set z₀ := (Finset.univ.filter fun j : ι ↦ C j = 0).card
  set s := (Finset.univ.filter fun i : σ ↦ 0 < U i).card
  have hs_le : s ≤ Fintype.card σ := Finset.card_le_univ _
  have hz_le : z₀ ≤ Fintype.card ι := Finset.card_le_univ _
  have hcompl : (Finset.univ.filter fun j : ι ↦ 0 < C j).card = Fintype.card ι - z₀ := by
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun j ↦ C j = 0)
    rw [Finset.card_univ] at hpart
    rw [show (Finset.univ.filter fun j : ι ↦ 0 < C j) =
      Finset.univ.filter fun j : ι ↦ ¬ C j = 0 by ext j; simp [Nat.pos_iff_ne_zero]]; omega
  have hR_dvd : ∀ l j, q1 ∣ ∑ ν : M j, posModRep q1 (p ^ l * c j ν) := fun l j ↦ by
    have hmod : (∑ ν : M j, posModRep q1 (p ^ l * c j ν)) ≡ ∑ ν : M j, p ^ l * c j ν [MOD q1] := by
      induction (Finset.univ : Finset (M j)) using Finset.induction_on with
      | empty => rfl
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (posModRep_modEq q1 _).add ih
    rw [← Finset.mul_sum] at hmod; exact (hmod.dvd_iff dvd_rfl).mpr (dvd_mul_of_dvd_right (hC j) _)
  have hR_pos : ∀ l j, 0 < C j → q1 ≤ ∑ ν : M j, posModRep q1 (p ^ l * c j ν) := fun l j hCj ↦ by
    calc q1 = posModRep q1 (p ^ l * C j) :=
          (posModRep_of_dvd (Nat.mul_pos (pow_pos (by omega) l) hCj)
            (dvd_mul_of_dvd_right (hC j) _)).symm
      _ = posModRep q1 (∑ ν : M j, p ^ l * c j ν) := by rw [Finset.mul_sum]
      _ ≤ ∑ ν : M j, posModRep q1 (p ^ l * c j ν) := posModRep_sum_le hq1_pos _ _
  have hdigits_lb_of : ∀ B : ℕ,
      (∀ l ∈ Finset.range f, q1 * B ≤ ∑ j : ι, ∑ ν : M j, posModRep q1 (p ^ l * c j ν)) →
      B * (f * (p - 1)) ≤ ∑ j : ι, ∑ ν : M j, (digits p (c j ν)).sum := fun B hB ↦ by
    refine Nat.le_of_mul_le_mul_left ?_ hq1_pos
    rw [show q1 * ∑ j : ι, ∑ ν : M j, (digits p (c j ν)).sum =
        (p - 1) * ∑ l ∈ Finset.range f, ∑ j : ι, ∑ ν : M j, posModRep q1 (p ^ l * c j ν) by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ν _ ↦
        pow_sub_one_mul_sum_digits_eq hp hf (hc j ν)]
      simp_rw [← Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm,
      show q1 * (B * (f * (p - 1))) = (p - 1) * ∑ _l ∈ Finset.range f, q1 * B by
        rw [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]; ring]
    exact Nat.mul_le_mul_left _ (Finset.sum_le_sum hB)
  rcases eq_or_ne D 0 with hD0 | hDpos
  · have hdj : ∀ j, d j = 0 := fun j ↦
      Nat.eq_zero_of_le_zero ((Finset.le_sup (Finset.mem_univ j)).trans hD0.le)
    have hm0 : ∀ j ν i, m j ν i = 0 := fun j ν i ↦ by
      have := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (f := m j ν)
      have := (hd j ν).trans (hdj j).le; omega
    have hs0 : s = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ↦ by
      simp [U, hm0])
    have hlb := hdigits_lb_of (Fintype.card ι - z₀) fun l _ ↦ by
      rw [show q1 * (Fintype.card ι - z₀) = ∑ _j ∈ Finset.univ.filter (fun j ↦ 0 < C j), q1 by
        rw [Finset.sum_const, hcompl, Nat.nsmul_eq_mul, mul_comm]]
      exact (Finset.sum_le_sum fun j hj ↦ hR_pos l j (Finset.mem_filter.mp hj).2).trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
    rw [hD0, show S = 0 from Finset.sum_eq_zero fun j _ ↦ hdj j, hs0, axKatzExponent_zero_right,
      Nat.sub_zero, Nat.sub_zero,
      show Fintype.card ι + Fintype.card σ = (z₀ + Fintype.card σ) + (Fintype.card ι - z₀) by omega,
      right_distrib]; exact Nat.add_le_add_left hlb _
  · replace hDpos : 0 < D := Nat.pos_of_ne_zero hDpos; set δ := axKatzExponent s S D
    have hlb := hdigits_lb_of (Fintype.card ι - z₀ + δ) fun l _ ↦ by
      let k : ι → ℕ := fun j ↦ (∑ ν : M j, posModRep q1 (p ^ l * c j ν)) / q1
      have hk_eq : ∀ j, ∑ ν : M j, posModRep q1 (p ^ l * c j ν) = q1 * k j := fun j ↦
        (Nat.mul_div_cancel' (hR_dvd l j)).symm
      let e : ι → ℕ := fun j ↦ if 0 < C j then k j - 1 else k j
      have hk_sp : ∀ j, k j = (if 0 < C j then 1 else 0) + e j := fun j ↦ by
        simp only [e]; split_ifs with hCj
        · have h1 : q1 * 1 ≤ q1 * k j := by rw [mul_one, ← hk_eq j]; exact hR_pos l j hCj
          have := Nat.le_of_mul_le_mul_left h1 hq1_pos; omega
        · omega
      have hs_q1 : q1 * s ≤ q1 * ∑ j : ι, d j * k j := by
        calc q1 * s = ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < U i), posModRep q1 (p ^ l * U i) := by
              rw [show q1 * s = ∑ _i ∈ Finset.univ.filter (fun i ↦ 0 < U i), q1 by
                rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_comm]]
              exact Finset.sum_congr rfl fun i hi ↦ (posModRep_of_dvd
                (Nat.mul_pos (pow_pos (by omega) l) (Finset.mem_filter.mp hi).2)
                (dvd_mul_of_dvd_right (hU i) _)).symm
          _ ≤ ∑ i : σ, ∑ j : ι, ∑ ν : M j, m j ν i * posModRep q1 (p ^ l * c j ν) :=
              (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans <|
                Finset.sum_le_sum fun i _ ↦ by
                  rw [show p ^ l * U i = ∑ j : ι, ∑ ν : M j, m j ν i * (p ^ l * c j ν) by
                    simp only [U, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
                  exact (posModRep_sum_le hq1_pos _ _).trans (Finset.sum_le_sum fun _ _ ↦
                    (posModRep_sum_le hq1_pos _ _).trans (Finset.sum_le_sum fun _ _ ↦
                      posModRep_mul_le hq1_pos _ _))
          _ = ∑ j : ι, ∑ ν : M j, (∑ i : σ, m j ν i) * posModRep q1 (p ^ l * c j ν) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
          _ ≤ q1 * ∑ j : ι, d j * k j := by
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [show q1 * (d j * k j) = d j * (q1 * k j) by ring, ← hk_eq j, Finset.mul_sum]
              exact Finset.sum_le_sum fun ν _ ↦ Nat.mul_le_mul_right _ (hd j ν)
      have hdk_le : ∑ j : ι, d j * k j ≤ S + (∑ j : ι, e j) * D := by
        rw [Finset.sum_congr rfl fun j _ ↦ by rw [hk_sp j, left_distrib], Finset.sum_add_distrib,
          show S + (∑ j : ι, e j) * D = (∑ j : ι, d j) + ∑ j : ι, D * e j by
            rw [← Finset.mul_sum, mul_comm]]
        exact Nat.add_le_add (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp)
          (Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (Finset.le_sup (Finset.mem_univ j)))
      have hδ_le : δ ≤ ∑ j : ι, e j :=
        (axKatzExponent_le_iff hDpos).mpr ((Nat.le_of_mul_le_mul_left hs_q1 hq1_pos).trans hdk_le)
      simp_rw [hk_eq, ← Finset.mul_sum, hk_sp]
      rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, hcompl]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left hδ_le _)
    have hμ_le : axKatzExponent (Fintype.card σ) S D ≤ (Fintype.card σ - s) + δ := by
      rw [axKatzExponent_le_iff hDpos, show S + ((Fintype.card σ - s) + δ) * D =
          (S + δ * D) + (Fintype.card σ - s) * D by ring]
      conv_lhs => rw [show Fintype.card σ = s + (Fintype.card σ - s) by omega]
      exact Nat.add_le_add ((axKatzExponent_le_iff hDpos).mp le_rfl)
        (Nat.le_mul_of_pos_right _ hDpos)
    exact (Nat.mul_le_mul_right _ (by omega : Fintype.card ι + axKatzExponent (Fintype.card σ) S D ≤
      (z₀ + Fintype.card σ - s) + (Fintype.card ι - z₀ + δ))).trans
      (by rw [right_distrib]; exact Nat.add_le_add_left hlb _)
end Nat

namespace MulChar
section TeichmullerFourier
variable {F R : Type*} [CommRing F] [Fintype F] [CommRing R]
/-- The Fourier–Teichmüller coefficient `A_c(ω, ψ)` of `ψ : AddChar F R` along `ω : MulChar F R`. -/
noncomputable def teichmullerFourierCoeff (ω : MulChar F R) (ψ : AddChar F R) (c : ℕ) : R :=
  if c = 0 then ((Fintype.card F - 1 : ℕ) : R)
  else if c < Fintype.card F - 1 then gaussSum (ω⁻¹ ^ c) ψ else -(Fintype.card F : R)

/-- Definitional unfolding of `MulChar.teichmullerFourierCoeff`. -/
theorem teichmullerFourierCoeff_def (ω : MulChar F R) (ψ : AddChar F R) (c : ℕ) :
    ω.teichmullerFourierCoeff ψ c = if c = 0 then ((Fintype.card F - 1 : ℕ) : R)
      else if c < Fintype.card F - 1 then gaussSum (ω⁻¹ ^ c) ψ else -(Fintype.card F : R) := (rfl)

/-- At `c = 0`, the Fourier–Teichmüller coefficient equals `|F| - 1`. -/
@[simp, grind =] theorem teichmullerFourierCoeff_zero (ω : MulChar F R) (ψ : AddChar F R) :
    ω.teichmullerFourierCoeff ψ 0 = ((Fintype.card F - 1 : ℕ) : R) := (rfl)

/-- For `0 < c < |F| - 1`, `teichmullerFourierCoeff` equals `gaussSum (ω⁻¹ ^ c) ψ`. -/
theorem teichmullerFourierCoeff_of_pos_of_lt (ω : MulChar F R) (ψ : AddChar F R) {c : ℕ}
    (hc0 : 0 < c) (hc : c < Fintype.card F - 1) :
    ω.teichmullerFourierCoeff ψ c = gaussSum (ω⁻¹ ^ c) ψ := by
  rw [teichmullerFourierCoeff_def, ite_eq_right hc0.ne', ite_eq_left hc]

/-- For `c ≠ 0` and `|F| - 1 ≤ c`, `teichmullerFourierCoeff` equals `-|F|`. -/
@[simp, grind =] theorem teichmullerFourierCoeff_of_le (ω : MulChar F R) (ψ : AddChar F R) {c : ℕ}
    (hc0 : c ≠ 0) (hc : Fintype.card F - 1 ≤ c) :
    ω.teichmullerFourierCoeff ψ c = -(Fintype.card F : R) := by
  rw [teichmullerFourierCoeff_def, ite_eq_right hc0, ite_eq_right (not_lt.mpr hc)]
end TeichmullerFourier

section TeichmullerExpansion
variable {p : ℕ} [hp : Fact p.Prime] {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
  {R : Type*} [CommRing R] [IsDomain R] {P : Ideal R} [P.IsMaximal]
  {φ : F →+* R ⧸ P} {ω : MulChar F R} {ζ : R} {ψ : AddChar F R}

/-- Fourier–Teichmüller additive character expansion over `F`. -/
theorem card_sub_one_mul_addChar_eq_sum_teichmullerFourierCoeff
    (hω : ∀ x, Ideal.Quotient.mk P (ω x) = φ x) (hζ1 : ζ ≠ 1)
    (hψ : ∀ x, ψ x = ζ ^ (Algebra.trace (ZMod p) F x).val) (y : F) :
    ((Fintype.card F - 1 : ℕ) : R) * ψ y =
      ∑ c ∈ Finset.range (Fintype.card F), ω.teichmullerFourierCoeff ψ c * ω y ^ c := by
  classical
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  rcases eq_or_ne y 0 with rfl | hy
  · rw [AddChar.map_zero_eq_one, mul_one, Finset.sum_eq_single 0]; · simp
    · intro c _ hc0; rw [MulChar.map_zero, zero_pow hc0, mul_zero]
    · simp
  · have hw_pow : ∀ {u : F}, u ≠ 0 → ω u ^ (Fintype.card F - 1) = 1 := fun hu ↦ by
      rw [← Units.val_mk0 hu, ← MulChar.pow_apply_coe, ← Fintype.card_units,
        MulChar.pow_card_eq_one, MulChar.one_apply_coe]
    have hψ_ne : ψ ≠ 1 := fun h1 ↦ by
      have : CharP F p := charP_of_injective_algebraMap' (ZMod p) p
      obtain ⟨x₀, hx₀⟩ := Algebra.trace_surjective (ZMod p) F 1
      have := hψ x₀; rw [h1, _root_.one_apply, hx₀, ZMod.val_one, pow_one] at this
      exact hζ1 this.symm
    have hsum_ψ_ne : ∑ z ∈ Finset.univ.erase (0 : F), ψ z = -1 := by
      have := Finset.add_sum_erase Finset.univ (fun z : F ↦ ψ z) (Finset.mem_univ 0)
      rw [AddChar.map_zero_eq_one, AddChar.sum_eq_zero_of_ne_one hψ_ne] at this
      linear_combination this
    have horth : ∀ z : F, z ≠ 0 → ∑ c ∈ Finset.range (Fintype.card F - 1), (ω⁻¹ ^ c) z * ω y ^ c =
        if z = y then ((Fintype.card F - 1 : ℕ) : R) else 0 := fun z hz ↦ by
      rw [Finset.sum_congr rfl fun c _ ↦ show (ω⁻¹ ^ c) z * ω y ^ c = ω (z⁻¹ * y) ^ c by
        rcases eq_or_ne c 0 with rfl | hc0; · simp [MulChar.one_apply hz.isUnit]
        rw [MulChar.pow_apply' _ hc0, MulChar.inv_apply', ← mul_pow, ← map_mul]]
      split_ifs with hzy; · subst hzy; simp [inv_mul_cancel₀ hy]
      have hne1 : ω (z⁻¹ * y) ≠ 1 := fun h1 ↦ hzy <| (inv_mul_eq_one₀ hz).mp <|
        φ.injective <| by rw [← hω, h1, map_one, map_one]
      have hgeom := geom_sum_mul (ω (z⁻¹ * y)) (Fintype.card F - 1)
      rw [hw_pow (mul_ne_zero (inv_ne_zero hz) hy), sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne1)
    have hdouble : ∑ z ∈ Finset.univ.erase (0 : F),
        ψ z * ∑ c ∈ Finset.range (Fintype.card F - 1), (ω⁻¹ ^ c) z * ω y ^ c =
        ((Fintype.card F - 1 : ℕ) : R) * ψ y := by
      rw [Finset.sum_congr rfl fun z hz ↦ show
          ψ z * ∑ c ∈ Finset.range (Fintype.card F - 1), (ω⁻¹ ^ c) z * ω y ^ c =
            if z = y then ((Fintype.card F - 1 : ℕ) : R) * ψ y else 0 by
        rw [horth z (Finset.ne_of_mem_erase hz)]; split_ifs with hzy <;> [subst hzy; skip] <;> ring,
        Finset.sum_ite_eq' (Finset.univ.erase 0) y,
        ite_eq_left (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩)]
    have hswap : ∑ z ∈ Finset.univ.erase (0 : F),
        ψ z * ∑ c ∈ Finset.range (Fintype.card F - 1), (ω⁻¹ ^ c) z * ω y ^ c =
        (∑ z ∈ Finset.univ.erase (0 : F), ψ z) +
          ∑ c ∈ (Finset.range (Fintype.card F - 1)).erase 0, gaussSum (ω⁻¹ ^ c) ψ * ω y ^ c := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm,
        ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < Fintype.card F - 1))]
      congr 1
      · exact Finset.sum_congr rfl fun z hz ↦ by
          rw [pow_zero, pow_zero, MulChar.one_apply (Finset.ne_of_mem_erase hz).isUnit,
            mul_one, mul_one]
      · refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hc0 := Finset.ne_of_mem_erase hc
        rw [gaussSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)),
          MulChar.pow_apply' _ hc0, MulChar.map_zero, zero_pow hc0, zero_mul, zero_add,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrhs : ∑ c ∈ Finset.range (Fintype.card F), ω.teichmullerFourierCoeff ψ c * ω y ^ c =
        ((Fintype.card F - 1 : ℕ) : R) +
          (∑ c ∈ (Finset.range (Fintype.card F - 1)).erase 0, gaussSum (ω⁻¹ ^ c) ψ * ω y ^ c) -
          (Fintype.card F : R) := by
      rw [show Finset.range (Fintype.card F) =
          insert (Fintype.card F - 1) (Finset.range (Fintype.card F - 1)) by
          rw [← Finset.range_add_one, Nat.sub_add_cancel (by omega)],
        Finset.sum_insert Finset.notMem_range_self,
        teichmullerFourierCoeff_of_le ω ψ (by omega) le_rfl, hw_pow hy, mul_one,
        ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < Fintype.card F - 1)),
        teichmullerFourierCoeff_zero, pow_zero, mul_one,
        Finset.sum_congr rfl fun c hc ↦ by
          rw [teichmullerFourierCoeff_of_pos_of_lt ω ψ
            (Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hc))
            (Finset.mem_range.mp (Finset.mem_of_mem_erase hc))]]
      ring
    rw [← hdouble, hswap, hsum_ψ_ne, hrhs]
    have hq1_cast : ((Fintype.card F - 1 : ℕ) : R) - (Fintype.card F : R) = -1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    linear_combination -hq1_cast

/-- Stickelberger ideal-power bound for `teichmullerFourierCoeff` when `(p : R) ∈ P ^ (p - 1)`. -/
theorem teichmullerFourierCoeff_mem_pow (hω : ∀ x, Ideal.Quotient.mk P (ω x) = φ x)
    (hψ : ∀ x, ψ x = ζ ^ (Algebra.trace (ZMod p) F x).val) (hpP : (p : R) ∈ P ^ (p - 1))
    {c : ℕ} (hc : c < Fintype.card F) :
    ω.teichmullerFourierCoeff ψ c ∈ P ^ (Nat.digits p c).sum := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  rcases eq_or_ne c 0 with rfl | hc0; · simp
  rcases lt_or_ge c (Fintype.card F - 1) with hclt | hcge
  · rw [teichmullerFourierCoeff_of_pos_of_lt ω ψ (Nat.pos_of_ne_zero hc0) hclt]
    exact TauCeti.gaussSum_inv_pow_mem_pow (f := φ) hω hψ hclt
  · obtain rfl : c = Fintype.card F - 1 := by omega
    rw [teichmullerFourierCoeff_of_le ω ψ hc0 le_rfl, Ideal.neg_mem_iff]
    have hpf : ∀ k : ℕ, (p : R) ^ k ∈ P ^ (k * (p - 1)) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Nat.succ_mul, pow_add]; exact Ideal.mul_mem_mul ih hpP
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card,
      Nat.sum_digits_pow_sub_one hp.out.two_le, Nat.cast_pow]; exact hpf _
end TeichmullerExpansion
end MulChar
