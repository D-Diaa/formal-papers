module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Cast.Defs

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.LinearAlgebra.Lagrange

/-!
# Shifted Hook Numbers

This module defines Schur's shifted hook-length rational expression
`Nat.shiftedHookNumber L` for a finite set `L` of positive integers, proves the
Lagrange-interpolation partial-fraction identity and the shifted hook-length branching
recurrence, and deduces integrality (`∃ N ≥ 1, (N : ℚ) = Nat.shiftedHookNumber L`) together
with the prime-divisor bound `p ∣ N → p ≤ ∑ x ∈ L, x`.

## Main declarations

- `Nat.shiftedHookNumber`: Schur's shifted hook-length rational number
  `(r! / ∏_{x ∈ L} x!) * ∏_{y < x ∈ L} (x - y) / (x + y)` with `r = ∑ x ∈ L, x`.
- `Nat.shiftedHookNumber_def`, `Nat.shiftedHookNumber_empty`, `Nat.shiftedHookNumber_pos`:
  defining formula, empty-set normalization, and positivity.
- `Nat.shiftedHookNumber_recurrence`: branching identity expressing `shiftedHookNumber L` in
  terms of `L.erase 1` and `insert (u - 1) (L.erase u)`.
- `Nat.exists_nat_eq_shiftedHookNumber`: integrality of `shiftedHookNumber L` as a positive
  natural number `N ≥ 1`.
- `Nat.prime_le_sum_of_nat_cast_eq_shiftedHookNumber`: every prime divisor of `N` is at most
  `∑ x ∈ L, x`.
-/

@[expose] public section

namespace Nat

open Finset

/-- Schur's shifted hook-length rational number attached to a finite set `L` of positive integers:
`(r! / ∏_{x ∈ L} x!) * ∏_{x, y ∈ L, y < x} (x - y) / (x + y)`, where `r = ∑ x ∈ L, x`. -/
noncomputable def shiftedHookNumber (L : Finset ℕ) : ℚ :=
  ((∑ x ∈ L, x).factorial : ℚ) / (∏ x ∈ L, (x.factorial : ℚ)) *
    ∏ p ∈ (L ×ˢ L).filter (fun p ↦ p.2 < p.1), (((p.1 : ℚ) - p.2) / (p.1 + p.2))

lemma shiftedHookNumber_def (L : Finset ℕ) :
    shiftedHookNumber L =
      ((∑ x ∈ L, x).factorial : ℚ) / (∏ x ∈ L, (x.factorial : ℚ)) *
        ∏ p ∈ (L ×ˢ L).filter (fun p ↦ p.2 < p.1), (((p.1 : ℚ) - p.2) / (p.1 + p.2)) :=
  rfl

@[simp]
lemma shiftedHookNumber_empty : shiftedHookNumber ∅ = 1 := by
  simp [shiftedHookNumber_def]

lemma shiftedHookNumber_pos (L : Finset ℕ) : 0 < shiftedHookNumber L := by
  rw [shiftedHookNumber_def]
  have ha1 : (0 : ℚ) < ((∑ x ∈ L, x).factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hb1 : (0 : ℚ) < ∏ x ∈ L, (x.factorial : ℚ) :=
    Finset.prod_pos fun x _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos x)
  have h1 : (0 : ℚ) < ((∑ x ∈ L, x).factorial : ℚ) / (∏ x ∈ L, (x.factorial : ℚ)) :=
    _root_.div_pos ha1 hb1
  have h2 : (0 : ℚ) < ∏ p ∈ (L ×ˢ L).filter (fun p ↦ p.2 < p.1),
      (((p.1 : ℚ) - p.2) / (p.1 + p.2)) := by
    refine Finset.prod_pos fun p hp ↦ ?_
    have hlt := (Finset.mem_filter.mp hp).2
    have ha : (0 : ℚ) < (p.1 : ℚ) - p.2 := sub_pos.mpr (Nat.cast_lt.mpr hlt)
    have hb : (0 : ℚ) < (p.1 : ℚ) + p.2 := by
      exact_mod_cast (show 0 < p.1 + p.2 by omega)
    exact _root_.div_pos ha hb
  exact mul_pos h1 h2

private lemma sum_lagrange_shiftedHook_eq {L : Finset ℕ} (hL : L.Nonempty)
    (hL_pos : ∀ x ∈ L, 1 ≤ x) :
    ∑ u ∈ L, (u : ℚ) *
        ∏ v ∈ L.erase u, (((u : ℚ) - 1 - v) * (u + v)) / (((u : ℚ) - v) * (u - 1 + v)) =
      ∑ u ∈ L, (u : ℚ) := by
  let a : ℕ → ℚ := fun x ↦ (x : ℚ) * ((x : ℚ) - 1)
  let b : ℕ → ℚ := fun x ↦ (x : ℚ) * ((x : ℚ) + 1)
  have ha_inj : Set.InjOn a L := fun x hx y hy hxy ↦ by
    have hx1 : (1 : ℚ) ≤ x := Nat.one_le_cast.mpr (hL_pos x hx)
    have hy1 : (1 : ℚ) ≤ y := Nat.one_le_cast.mpr (hL_pos y hy)
    have hfac : ((x : ℚ) - y) * ((x : ℚ) + y - 1) = 0 := by dsimp [a] at hxy; linarith
    rcases Rat.mul_eq_zero.mp hfac with h0 | h0
    · exact Nat.cast_injective (sub_eq_zero.mp h0)
    · linarith
  let Pa : Polynomial ℚ := ∏ v ∈ L, (Polynomial.X - Polynomial.C (a v))
  let Pb : Polynomial ℚ := ∏ v ∈ L, (Polynomial.X - Polynomial.C (b v))
  let Q : Polynomial ℚ := Pa - Pb
  have hPa_m : Pa.Monic := Polynomial.monic_prod_X_sub_C a L
  have hPb_m : Pb.Monic := Polynomial.monic_prod_X_sub_C b L
  have hPa_d : Pa.natDegree = #L := Polynomial.natDegree_finsetProd_X_sub_C_eq_card L a
  have hPb_d : Pb.natDegree = #L := Polynomial.natDegree_finsetProd_X_sub_C_eq_card L b
  have hQ_deg : Q.degree < #L := by
    have hdeg : Pa.degree = Pb.degree := by
      rw [Polynomial.degree_eq_natDegree hPa_m.ne_zero,
        Polynomial.degree_eq_natDegree hPb_m.ne_zero, hPa_d, hPb_d]
    have hlead : Pa.leadingCoeff = Pb.leadingCoeff := by
      rw [hPa_m.leadingCoeff, hPb_m.leadingCoeff]
    have hlt := Polynomial.degree_sub_lt_left hdeg hPa_m.ne_zero hlead
    change Q.degree < #L
    rwa [Polynomial.degree_eq_natDegree hPa_m.ne_zero, hPa_d] at hlt
  have hLHS : Q.coeff (#L - 1) = 2 * ∑ v ∈ L, (v : ℚ) := by
    rw [Polynomial.coeff_sub, Polynomial.prod_X_sub_C_coeff_card_pred L a hL.card_pos,
      Polynomial.prod_X_sub_C_coeff_card_pred L b hL.card_pos, neg_sub_neg,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by dsimp [a, b]; ring
  have hRHS : (Lagrange.interpolate L a (fun u ↦ Q.eval (a u))).coeff (#L - 1) =
      2 * ∑ u ∈ L, (u : ℚ) *
        ∏ v ∈ L.erase u, (((u : ℚ) - 1 - v) * (u + v)) / (((u : ℚ) - v) * (u - 1 + v)) := by
    rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Polynomial.coeff_C_mul]
    have hPa_ev : Pa.eval (a u) = 0 := by
      rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hu (by simp)
    have hQ_ev : Q.eval (a u) = 2 * (u : ℚ) * ∏ v ∈ L.erase u, (a u - b v) := by
      rw [Polynomial.eval_sub, hPa_ev, zero_sub, Polynomial.eval_prod]
      simp_rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [← Finset.mul_prod_erase L _ hu, neg_mul_eq_neg_mul]
      congr 1; dsimp [a, b]; ring
    have hbc : (Lagrange.basis L a u).coeff (#L - 1) = (∏ v ∈ L.erase u, (a u - a v))⁻¹ := by
      rw [← Lagrange.natDegree_basis ha_inj hu, ← Polynomial.leadingCoeff,
        Lagrange.leadingCoeff_basis ha_inj hu]
    rw [hQ_ev, hbc, mul_assoc (2 * (u : ℚ)), ← div_eq_mul_inv, Finset.prod_div_distrib, mul_assoc]
    congr 1; congr 1; rw [← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    dsimp [a, b]; ring
  have heq :=
    congrArg (fun p : Polynomial ℚ ↦ p.coeff (#L - 1)) (Lagrange.eq_interpolate ha_inj hQ_deg)
  rw [hLHS, hRHS] at heq
  exact (mul_left_cancel₀ two_ne_zero heq).symm

private lemma prod_filter_lt_erase {A : Type*} [CommMonoid A] (L : Finset ℕ) {u : ℕ}
    (hu : u ∈ L) (f : ℕ → ℕ → A) :
    (∏ p ∈ (L ×ˢ L).filter (fun p ↦ p.2 < p.1), f p.1 p.2) =
      (∏ p ∈ ((L.erase u) ×ˢ (L.erase u)).filter (fun p ↦ p.2 < p.1), f p.1 p.2) *
        ((∏ v ∈ (L.erase u).filter (· < u), f u v) *
          (∏ v ∈ (L.erase u).filter (u < ·), f v u)) := by
  have hsub : ((L.erase u) ×ˢ (L.erase u)).filter (fun p : ℕ × ℕ ↦ p.2 < p.1) ⊆
      (L ×ˢ L).filter (fun p ↦ p.2 < p.1) := fun p hp ↦ by
    rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨Finset.erase_subset _ _ hp.1.1, Finset.erase_subset _ _ hp.1.2⟩, hp.2⟩
  rw [← Finset.prod_sdiff hsub, mul_comm (∏ p ∈ ((L.erase u) ×ˢ (L.erase u)).filter _, _)]
  congr 1
  let e1 : ℕ ↪ ℕ × ℕ := ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
  let e2 : ℕ ↪ ℕ × ℕ := ⟨fun v ↦ (v, u), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
  have hs_disj : Disjoint (((L.erase u).filter (· < u)).map e1)
      (((L.erase u).filter (u < ·)).map e2) := by
    rw [Finset.disjoint_left]; rintro _ hp1 hp2
    obtain ⟨v1, _, rfl⟩ := Finset.mem_map.mp hp1
    obtain ⟨v2, hv2, heq⟩ := Finset.mem_map.mp hp2
    have : v2 = u := (Prod.ext_iff.mp heq).1
    have := (Finset.mem_filter.mp hv2).2; omega
  have hs_eq : ((L ×ˢ L).filter (fun p ↦ p.2 < p.1)) \
      ((L.erase u ×ˢ L.erase u).filter (fun p ↦ p.2 < p.1)) =
      (((L.erase u).filter (· < u)).map e1) ∪ (((L.erase u).filter (u < ·)).map e2) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
      Finset.mem_union, Finset.mem_map, e1, e2]
    constructor
    · rintro ⟨⟨⟨haL, hbL⟩, hba⟩, hnot⟩
      by_cases hau : a = u
      · subst hau; left; exact ⟨b, ⟨⟨by omega, hbL⟩, hba⟩, rfl⟩
      · by_cases hbu : b = u
        · subst hbu; right; exact ⟨a, ⟨⟨hau, haL⟩, hba⟩, rfl⟩
        · exact absurd ⟨⟨⟨hau, haL⟩, ⟨hbu, hbL⟩⟩, hba⟩ hnot
    · rintro (⟨v, ⟨⟨_, hvL⟩, hvlt⟩, heq⟩ | ⟨v, ⟨⟨_, hvL⟩, hvlt⟩, heq⟩)
      · cases heq; exact ⟨⟨⟨hu, hvL⟩, hvlt⟩, fun ⟨⟨⟨h, _⟩, _⟩, _⟩ ↦ h rfl⟩
      · cases heq; exact ⟨⟨⟨hvL, hu⟩, hvlt⟩, fun ⟨⟨_, ⟨h, _⟩⟩, _⟩ ↦ h rfl⟩
  rw [hs_eq, Finset.prod_union hs_disj, Finset.prod_map, Finset.prod_map]; rfl

private lemma shiftedHookNumber_term_one {L : Finset ℕ} (hL_pos : ∀ x ∈ L, 1 ≤ x) (h1 : 1 ∈ L) :
    ((1 : ℕ) : ℚ) * (∏ v ∈ L.erase 1,
        ((((1 : ℕ) : ℚ) - 1 - v) * ((1 : ℕ) + v)) / ((((1 : ℕ) : ℚ) - v) * ((1 : ℕ) - 1 + v))) *
      shiftedHookNumber L = (∑ x ∈ L, x : ℕ) * shiftedHookNumber (L.erase 1) := by
  set r := ∑ x ∈ L, x
  have hr_pos : 1 ≤ r := le_trans (le_refl 1)
    (Finset.single_le_sum (f := fun x : ℕ ↦ x) (fun _ _ ↦ Nat.zero_le _) h1)
  have hsum1 : ∑ x ∈ L.erase 1, x = r - 1 := by
    have := Finset.add_sum_erase L (fun x ↦ x) h1; dsimp [r] at *; omega
  have hpfact : ∏ x ∈ L, (x.factorial : ℚ) = ∏ x ∈ L.erase 1, (x.factorial : ℚ) := by
    rw [← Finset.mul_prod_erase L (fun x ↦ (x.factorial : ℚ)) h1]; simp
  have hlt_e : (L.erase 1).filter (· < 1) = ∅ := by
    ext v; simp only [Finset.mem_filter, Finset.mem_erase, Finset.notMem_empty, iff_false]
    rintro ⟨⟨_, hvL⟩, hlt⟩; have := hL_pos v hvL; omega
  have hgt_a : (L.erase 1).filter (1 < ·) = L.erase 1 := by
    ext v; simp only [Finset.mem_filter, Finset.mem_erase, and_iff_left_iff_imp]
    rintro ⟨hv1, hvL⟩; have := hL_pos v hvL; omega
  have hcross := prod_filter_lt_erase L h1 (fun a b ↦ (((a : ℚ) - b) / (a + b)))
  rw [hlt_e, hgt_a, Finset.prod_empty, one_mul, Nat.cast_one] at hcross
  have hratio :
      (∏ v ∈ L.erase 1, ((((1 : ℕ) : ℚ) - 1 - v) * ((1 : ℕ) + v)) /
          ((((1 : ℕ) : ℚ) - v) * ((1 : ℕ) - 1 + v))) *
        (∏ v ∈ L.erase 1, (((v : ℚ) - 1) / (v + 1))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun v hv ↦ ?_
    rw [Finset.mem_erase] at hv
    have hv_ge : 2 ≤ v := by have := hL_pos v hv.2; omega
    have hv0 : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hv1 : (v : ℚ) - 1 ≠ 0 := by exact_mod_cast (by omega : (v : ℤ) - 1 ≠ 0)
    have hv1' : (1 : ℚ) - v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hv.1.symm)
    have hvp : (v : ℚ) + 1 ≠ 0 := by positivity
    simp only [Nat.cast_one]; field_simp; ring
  have hfact_r : (r.factorial : ℚ) = (r : ℚ) * ((r - 1).factorial : ℚ) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    congr 1; exact_mod_cast (show r - 1 + 1 = r by omega)
  rw [shiftedHookNumber_def, shiftedHookNumber_def, hsum1, hpfact, hcross, Nat.cast_one, one_mul]
  change (∏ v ∈ L.erase 1, _) * ((r.factorial : ℚ) / _ * _) = _
  rw [hfact_r]
  calc (∏ v ∈ L.erase 1, ((((1 : ℕ) : ℚ) - 1 - v) * ((1 : ℕ) + v)) /
          ((((1 : ℕ) : ℚ) - v) * ((1 : ℕ) - 1 + v))) *
        ((r : ℚ) * (r - 1).factorial / (∏ x ∈ L.erase 1, (x.factorial : ℚ)) *
          ((∏ p ∈ (L.erase 1 ×ˢ L.erase 1).filter (fun p ↦ p.2 < p.1),
              ((p.1 : ℚ) - p.2) / (p.1 + p.2)) *
            ∏ v ∈ L.erase 1, ((v : ℚ) - 1) / (v + 1)))
      = (r : ℚ) * ((r - 1).factorial / (∏ x ∈ L.erase 1, (x.factorial : ℚ)) *
          ∏ p ∈ (L.erase 1 ×ˢ L.erase 1).filter (fun p ↦ p.2 < p.1),
            ((p.1 : ℚ) - p.2) / (p.1 + p.2)) *
          ((∏ v ∈ L.erase 1, ((((1 : ℕ) : ℚ) - 1 - v) * ((1 : ℕ) + v)) /
              ((((1 : ℕ) : ℚ) - v) * ((1 : ℕ) - 1 + v))) *
            ∏ v ∈ L.erase 1, ((v : ℚ) - 1) / (v + 1)) := by ring
    _ = _ := by rw [hratio, mul_one]

private lemma shiftedHookNumber_term_ge {L : Finset ℕ} (hL_pos : ∀ x ∈ L, 1 ≤ x) {u : ℕ}
    (hu : u ∈ L) (hu2 : 2 ≤ u) :
    (u : ℚ) * (∏ v ∈ L.erase u, (((u : ℚ) - 1 - v) * (u + v)) / (((u : ℚ) - v) * (u - 1 + v))) *
        shiftedHookNumber L =
      if u - 1 ∈ L then 0
      else (∑ x ∈ L, x : ℕ) * shiftedHookNumber (insert (u - 1) (L.erase u)) := by
  by_cases hmem : u - 1 ∈ L
  · rw [ite_eq_left hmem]
    have hz : (∏ v ∈ L.erase u, (((u : ℚ) - 1 - v) * (u + v)) / (((u : ℚ) - v) * (u - 1 + v))) =
        0 := Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨by omega, hmem⟩)
      (by rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]; simp)
    rw [hz, mul_zero, zero_mul]
  rw [ite_eq_right hmem]
  set r := ∑ x ∈ L, x
  let L' := insert (u - 1) (L.erase u)
  have hu1_not : u - 1 ∉ L.erase u := fun h ↦ hmem (Finset.erase_subset _ _ h)
  have hsum' : ∑ x ∈ L', x = r - 1 := by
    rw [Finset.sum_insert hu1_not]
    have := Finset.add_sum_erase L (fun x ↦ x) hu; dsimp [r] at *; omega
  have hpfact : (u : ℚ) * ∏ x ∈ L', (x.factorial : ℚ) = ∏ x ∈ L, (x.factorial : ℚ) := by
    rw [Finset.prod_insert hu1_not, ← Finset.mul_prod_erase L (fun x ↦ (x.factorial : ℚ)) hu,
      ← mul_assoc]
    congr 1; conv_rhs => rw [show u = (u - 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    congr 1; exact_mod_cast (show u = (u - 1) + 1 by omega)
  have hflt : (L.erase u).filter (· < u - 1) = (L.erase u).filter (· < u) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨⟨hvu, hvL⟩, hvlt⟩ ↦
      ⟨⟨hvu, hvL⟩, by have : v ≠ u - 1 := fun heq ↦ hmem (heq ▸ hvL); omega⟩⟩
  have hfgt : (L.erase u).filter (u - 1 < ·) = (L.erase u).filter (u < ·) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨hvu, hvL⟩, hvlt⟩ ↦ ⟨⟨hvu, hvL⟩,
      by have : v ≠ u - 1 := fun heq ↦ hmem (heq ▸ hvL); omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
  have hcross_L := prod_filter_lt_erase L hu (fun a b ↦ (((a : ℚ) - b) / (a + b)))
  have hcross_L' := prod_filter_lt_erase L' (Finset.mem_insert_self _ _)
    (fun a b ↦ (((a : ℚ) - b) / (a + b)))
  rw [Finset.erase_insert hu1_not, hflt, hfgt] at hcross_L'
  have hpart :
      (∏ v ∈ L.erase u, (((u : ℚ) - 1 - v) * (u + v)) / (((u : ℚ) - v) * (u - 1 + v))) =
        (∏ v ∈ (L.erase u).filter (· < u),
            (((u : ℚ) - 1 - v) * (u + v)) / (((u : ℚ) - v) * (u - 1 + v))) *
          (∏ v ∈ (L.erase u).filter (u < ·),
            (((u : ℚ) - 1 - v) * (u + v)) / (((u : ℚ) - v) * (u - 1 + v))) := by
    have hgt_eq : (L.erase u).filter (u < ·) = (L.erase u).filter (fun v ↦ ¬ v < u) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨h, hlt⟩ ↦ ⟨h, by omega⟩, fun ⟨⟨hne, hvL⟩, hge⟩ ↦ ⟨⟨hne, hvL⟩, by omega⟩⟩
    rw [hgt_eq]; exact (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have hprod_mul :
      (∏ v ∈ L.erase u, (((u : ℚ) - 1 - v) * (u + v)) / (((u : ℚ) - v) * (u - 1 + v))) *
          ((∏ v ∈ (L.erase u).filter (· < u), ((u : ℚ) - v) / (u + v)) *
            (∏ v ∈ (L.erase u).filter (u < ·), ((v : ℚ) - u) / (v + u))) =
        (∏ v ∈ (L.erase u).filter (· < u), (((u - 1 : ℕ) : ℚ) - v) / ((u - 1 : ℕ) + v)) *
          (∏ v ∈ (L.erase u).filter (u < ·), ((v : ℚ) - (u - 1 : ℕ)) / (v + (u - 1 : ℕ))) := by
    rw [hpart, mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    congr 1 <;> refine Finset.prod_congr rfl fun v hv ↦ ?_
    · rw [Finset.mem_filter, Finset.mem_erase] at hv
      have h1 : (u : ℚ) - v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hv.1.1.symm)
      have h2 : (u : ℚ) + v ≠ 0 := by positivity
      have hv1 : (1 : ℚ) ≤ v := Nat.one_le_cast.mpr (hL_pos v hv.1.2)
      have hu1 : (2 : ℚ) ≤ u := by exact_mod_cast hu2
      have h3 : (u : ℚ) - 1 + v ≠ 0 := by linarith
      rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]; field_simp
    · rw [Finset.mem_filter, Finset.mem_erase] at hv
      have h1 : (u : ℚ) - v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hv.1.1.symm)
      have h1' : (v : ℚ) - u ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hv.1.1)
      have h2 : (v : ℚ) + u ≠ 0 := by positivity
      have hv1 : (1 : ℚ) ≤ v := Nat.one_le_cast.mpr (hL_pos v hv.1.2)
      have hu1 : (2 : ℚ) ≤ u := by exact_mod_cast hu2
      have h3 : (u : ℚ) - 1 + v ≠ 0 := by linarith
      have h3' : (v : ℚ) + ((u : ℚ) - 1) ≠ 0 := by linarith
      rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]; field_simp; ring
  have hr_pos : 1 ≤ r :=
    le_trans (by omega) (Finset.single_le_sum (f := fun x : ℕ ↦ x) (fun _ _ ↦ Nat.zero_le _) hu)
  have hfact_r : (r.factorial : ℚ) = (r : ℚ) * ((r - 1).factorial : ℚ) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    congr 1; exact_mod_cast (show (r - 1) + 1 = r by omega)
  have hu_nz : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [shiftedHookNumber_def, shiftedHookNumber_def, hsum', hcross_L, hcross_L']
  change (u : ℚ) * _ * ((r.factorial : ℚ) / _ * _) = _
  rw [hfact_r, ← hpfact]
  calc (u : ℚ) * (∏ v ∈ L.erase u,
        (((u : ℚ) - 1 - v) * (u + v)) / (((u : ℚ) - v) * (u - 1 + v))) *
        ((r : ℚ) * (r - 1).factorial / ((u : ℚ) * ∏ x ∈ L', (x.factorial : ℚ)) *
          ((∏ p ∈ (L.erase u ×ˢ L.erase u).filter (fun p ↦ p.2 < p.1),
              ((p.1 : ℚ) - p.2) / (p.1 + p.2)) *
            ((∏ v ∈ (L.erase u).filter (· < u), ((u : ℚ) - v) / (u + v)) *
              (∏ v ∈ (L.erase u).filter (u < ·), ((v : ℚ) - u) / (v + u)))))
      = ((u : ℚ) * ((r : ℚ) * (r - 1).factorial) / ((u : ℚ) * ∏ x ∈ L', (x.factorial : ℚ))) *
          ((∏ p ∈ (L.erase u ×ˢ L.erase u).filter (fun p ↦ p.2 < p.1),
              ((p.1 : ℚ) - p.2) / (p.1 + p.2)) *
            ((∏ v ∈ L.erase u,
                (((u : ℚ) - 1 - v) * (u + v)) / (((u : ℚ) - v) * (u - 1 + v))) *
              ((∏ v ∈ (L.erase u).filter (· < u), ((u : ℚ) - v) / (u + v)) *
                (∏ v ∈ (L.erase u).filter (u < ·), ((v : ℚ) - u) / (v + u))))) := by ring
    _ = _ := by rw [mul_div_mul_left _ _ hu_nz, hprod_mul]; ring

/-- Branching recurrence for Schur's shifted hook-length expression:
`shiftedHookNumber L = (if 1 ∈ L then shiftedHookNumber (L.erase 1) else 0) +
  ∑_{u ∈ L, 2 ≤ u, u - 1 ∉ L} shiftedHookNumber (insert (u - 1) (L.erase u))`. -/
lemma shiftedHookNumber_recurrence {L : Finset ℕ} (hL : L.Nonempty)
    (hL_pos : ∀ x ∈ L, 1 ≤ x) :
    shiftedHookNumber L =
      (if 1 ∈ L then shiftedHookNumber (L.erase 1) else 0) +
        ∑ u ∈ L.filter (fun u ↦ 2 ≤ u ∧ u - 1 ∉ L),
          shiftedHookNumber (insert (u - 1) (L.erase u)) := by
  set r := ∑ x ∈ L, x
  have hr_pos : 0 < r := by
    obtain ⟨x₀, hx₀⟩ := hL
    exact lt_of_lt_of_le (by have := hL_pos x₀ hx₀; omega)
      (Finset.single_le_sum (f := fun x : ℕ ↦ x) (fun _ _ ↦ Nat.zero_le _) hx₀)
  have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
  have hmul : (r : ℚ) * shiftedHookNumber L =
      ∑ u ∈ L, (u : ℚ) * (∏ v ∈ L.erase u,
        (((u : ℚ) - 1 - v) * (u + v)) / (((u : ℚ) - v) * (u - 1 + v))) * shiftedHookNumber L := by
    dsimp [r]; rw [Nat.cast_sum, ← sum_lagrange_shiftedHook_eq hL hL_pos, Finset.sum_mul]
  rw [← Finset.sum_filter_add_sum_filter_not L (· = 1)] at hmul
  have hp1 :
      (∑ u ∈ L.filter (· = 1), (u : ℚ) * (∏ v ∈ L.erase u,
          (((u : ℚ) - 1 - v) * (u + v)) / (((u : ℚ) - v) * (u - 1 + v))) *
        shiftedHookNumber L) =
      (r : ℚ) * if 1 ∈ L then shiftedHookNumber (L.erase 1) else 0 := by
    by_cases h1 : 1 ∈ L
    · have hs : L.filter (· = 1) = {1} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ h1, h⟩⟩
      rw [hs, Finset.sum_singleton, ite_eq_left h1]; exact shiftedHookNumber_term_one hL_pos h1
    · have hs : L.filter (· = 1) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hx, rfl⟩; exact h1 hx
      rw [hs, Finset.sum_empty, ite_eq_right h1, mul_zero]
  have hp2 :
      (∑ u ∈ L.filter (fun u ↦ ¬ u = 1), (u : ℚ) * (∏ v ∈ L.erase u,
          (((u : ℚ) - 1 - v) * (u + v)) / (((u : ℚ) - v) * (u - 1 + v))) *
        shiftedHookNumber L) =
      (r : ℚ) * ∑ u ∈ L.filter (fun u ↦ 2 ≤ u ∧ u - 1 ∉ L),
        shiftedHookNumber (insert (u - 1) (L.erase u)) := by
    have hstep : ∀ u ∈ L.filter (fun u ↦ ¬ u = 1),
        (u : ℚ) * (∏ v ∈ L.erase u,
            (((u : ℚ) - 1 - v) * (u + v)) / (((u : ℚ) - v) * (u - 1 + v))) *
          shiftedHookNumber L =
        if u - 1 ∉ L then (r : ℚ) * shiftedHookNumber (insert (u - 1) (L.erase u)) else 0 := by
      intro u hu
      rw [Finset.mem_filter] at hu
      rw [shiftedHookNumber_term_ge hL_pos hu.1 (by have := hL_pos u hu.1; omega)]
      by_cases hm : u - 1 ∈ L
      · rw [ite_eq_left hm, ite_eq_right (not_not.mpr hm)]
      · rw [ite_eq_right hm, ite_eq_left hm]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter, Finset.mul_sum]
    congr 1; ext u; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨huL, hu1⟩, hnot⟩ ↦ ⟨huL, by have := hL_pos u huL; omega, hnot⟩,
      fun ⟨huL, hu2, hnot⟩ ↦ ⟨⟨huL, by omega⟩, hnot⟩⟩
  rw [hp1, hp2, ← mul_add] at hmul
  exact mul_left_cancel₀ hr_ne hmul

/-- For any finite set `L` of positive integers summing to `r`, `shiftedHookNumber L` is a
positive natural number `N ≥ 1`. -/
lemma exists_nat_eq_shiftedHookNumber :
    ∀ r : ℕ, ∀ L : Finset ℕ, (∀ x ∈ L, 1 ≤ x) → ∑ x ∈ L, x = r →
      ∃ N : ℕ, 1 ≤ N ∧ (N : ℚ) = shiftedHookNumber L := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro L hL_pos hr
    rcases L.eq_empty_or_nonempty with rfl | hL_ne
    · exact ⟨1, le_refl 1, by simp⟩
    have hr_pos : 1 ≤ r := by
      obtain ⟨x₀, hx₀⟩ := hL_ne
      rw [← hr]; exact le_trans (hL_pos x₀ hx₀)
        (Finset.single_le_sum (f := fun x : ℕ ↦ x) (fun _ _ ↦ Nat.zero_le _) hx₀)
    have h1 : ∃ N₁ : ℕ, (N₁ : ℚ) = if 1 ∈ L then shiftedHookNumber (L.erase 1) else 0 := by
      by_cases hmem : 1 ∈ L
      · have hsum1 : ∑ x ∈ L.erase 1, x = r - 1 := by
          have := Finset.add_sum_erase L (fun x ↦ x) hmem; omega
        obtain ⟨N₁, _, hN₁⟩ := ih (r - 1) (by omega) (L.erase 1)
          (fun x hx ↦ hL_pos x (Finset.erase_subset _ _ hx)) hsum1
        exact ⟨N₁, by rw [ite_eq_left hmem, hN₁]⟩
      · exact ⟨0, by rw [ite_eq_right hmem]; simp⟩
    let S := L.filter (fun u ↦ 2 ≤ u ∧ u - 1 ∉ L)
    have hS : ∀ u ∈ S, ∃ N_u : ℕ, (N_u : ℚ) = shiftedHookNumber (insert (u - 1) (L.erase u)) := by
      intro u hu
      rw [Finset.mem_filter] at hu
      have hu1_not : u - 1 ∉ L.erase u := fun h ↦ hu.2.2 (Finset.erase_subset _ _ h)
      have hsum_u : ∑ x ∈ insert (u - 1) (L.erase u), x = r - 1 := by
        rw [Finset.sum_insert hu1_not]; have := Finset.add_sum_erase L (fun x ↦ x) hu.1; omega
      obtain ⟨N_u, _, hNu⟩ := ih (r - 1) (by omega) (insert (u - 1) (L.erase u))
        (fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · omega
          · exact hL_pos x (Finset.erase_subset _ _ hx')) hsum_u
      exact ⟨N_u, hNu⟩
    choose N_u hNu using hS
    obtain ⟨N₁, hN₁⟩ := h1
    let N := N₁ + ∑ u ∈ S.attach, N_u u.1 u.2
    have hN_eq : (N : ℚ) = shiftedHookNumber L := by
      rw [shiftedHookNumber_recurrence hL_ne hL_pos]
      dsimp only [N]
      rw [Nat.cast_add, Nat.cast_sum, hN₁, ← Finset.sum_attach S]
      congr 1; exact Finset.sum_congr rfl fun u _ ↦ hNu u.1 u.2
    have hN_pos : 1 ≤ N := by
      have hq : (0 : ℚ) < (N : ℚ) := hN_eq ▸ shiftedHookNumber_pos L
      exact_mod_cast hq
    exact ⟨N, hN_pos, hN_eq⟩

private lemma prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : p.Prime) {s : Finset ι}
    {f : ι → ℕ} (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one] at hdvd
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self _ _, hpa⟩
    · obtain ⟨i, hi, hpi⟩ := ih hps; exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

/-- Every prime divisor of the natural number `N = shiftedHookNumber L` satisfies
`p ≤ ∑ x ∈ L, x`. -/
lemma prime_le_sum_of_nat_cast_eq_shiftedHookNumber {L : Finset ℕ} {N : ℕ}
    (hN : (N : ℚ) = shiftedHookNumber L) :
    ∀ p : ℕ, p.Prime → p ∣ N → p ≤ ∑ x ∈ L, x := by
  intro p hp hpN
  let r := ∑ x ∈ L, x
  let P := (L ×ˢ L).filter (fun q : ℕ × ℕ ↦ q.2 < q.1)
  have hclear :
      N * (∏ x ∈ L, x.factorial) * (∏ q ∈ P, (q.1 + q.2)) =
        r.factorial * (∏ q ∈ P, (q.1 - q.2)) := by
    have hq_eq : ((N * (∏ x ∈ L, x.factorial) * (∏ q ∈ P, (q.1 + q.2)) : ℕ) : ℚ) =
        ((r.factorial * (∏ q ∈ P, (q.1 - q.2)) : ℕ) : ℚ) := by
      have hpsub : ((∏ q ∈ P, (q.1 - q.2) : ℕ) : ℚ) = ∏ q ∈ P, ((q.1 : ℚ) - q.2) := by
        rw [Nat.cast_prod]
        exact Finset.prod_congr rfl fun q hq ↦ Nat.cast_sub (Finset.mem_filter.mp hq).2.le
      have hpadd : ((∏ q ∈ P, (q.1 + q.2) : ℕ) : ℚ) = ∏ q ∈ P, ((q.1 : ℚ) + q.2) := by
        rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun q _ ↦ Nat.cast_add q.1 q.2
      have hden1 : (∏ x ∈ L, (x.factorial : ℚ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun x _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero x)
      have hden2 : (∏ q ∈ P, ((q.1 : ℚ) + q.2)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q hq ↦ by
          have := (Finset.mem_filter.mp hq).2; exact_mod_cast (by omega : q.1 + q.2 ≠ 0)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hN, shiftedHookNumber_def, Nat.cast_prod,
        hpsub, hpadd, Finset.prod_div_distrib]
      change ((r.factorial : ℚ) / ∏ x ∈ L, (x.factorial : ℚ)) *
          ((∏ q ∈ P, ((q.1 : ℚ) - q.2)) / ∏ q ∈ P, ((q.1 : ℚ) + q.2)) *
          (∏ x ∈ L, (x.factorial : ℚ)) * (∏ q ∈ P, ((q.1 : ℚ) + q.2)) = _
      field_simp
    exact Nat.cast_injective hq_eq
  have hdvd : p ∣ r.factorial * ∏ q ∈ P, (q.1 - q.2) :=
    hpN.trans ⟨(∏ x ∈ L, x.factorial) * (∏ q ∈ P, (q.1 + q.2)), by rw [← mul_assoc, hclear]⟩
  rcases hp.dvd_mul.mp hdvd with hpf | hpp
  · exact hp.dvd_factorial.mp hpf
  · obtain ⟨q, hqP, hpdvd⟩ := prime_dvd_finset_prod hp hpp
    rw [Finset.mem_filter, Finset.mem_product] at hqP
    have hle_diff : p ≤ q.1 - q.2 := Nat.le_of_dvd (by omega) hpdvd
    have hq1_le : q.1 ≤ r :=
      Finset.single_le_sum (f := fun x : ℕ ↦ x) (fun _ _ ↦ Nat.zero_le _) hqP.1.1
    omega

end Nat
