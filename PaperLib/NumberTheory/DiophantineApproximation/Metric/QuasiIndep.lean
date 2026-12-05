module

public import PaperLib.NumberTheory.DiophantineApproximation.Metric.LinearFormOverlap
public import Mathlib.Data.Nat.Totient

import PaperLib.NumberTheory.ArithmeticFunction.DivisorTotientBound
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ZetaValues
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Quasi-Independence on Average and Small-Dimension Limsup Laws for Linear Forms

Allen--Ramírez quasi-independence on average for unconstrained inhomogeneous systems of linear forms
on $[0, 1]^{nm}$ whenever $nm > 2$, antitone quasi-independence on average in dimension
$(n, m) = (1, 2)$, and the full-measure primitive inhomogeneous $\limsup$ theorem in dimension
$(n, m) = (2, 1)$, together with unconditional Khintchine-scale instantiations.

## Main declarations

- **General quasi-independence on average ($nm > 2$)**:
  `MeasureTheory.exists_quasiIndep_linFormBallSet`
- **Small-dimension $(1, 2)$ antitone quasi-independence on average**:
  `MeasureTheory.exists_quasiIndep_linFormBallSet_two_one`
- **Small-dimension $(2, 1)$ full-measure primitive $\limsup$ theorem**:
  `MeasureTheory.volume_limsup_primitive_one_two_eq_one`
- **Concrete Khintchine-scale instantiations**:
  `MeasureTheory.exists_quasiIndep_linFormBallSet_two_two_harmonic`,
  `MeasureTheory.exists_quasiIndep_linFormBallSet_two_one_inv_cube`,
  `MeasureTheory.volume_limsup_primitive_one_two_harmonic_eq_one`
-/

@[expose] public section

open Filter Finset Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Allen--Ramírez Quasi-Independence on Average ($nm > 2$) -/

section QuasiIndepAverage
private abbrev linFormDep {n : ℕ} (q₁ q₂ : Fin n → ℤ) : Prop :=
  ∀ i₁ i₂ : Fin n, q₁ i₁ * q₂ i₂ = q₁ i₂ * q₂ i₁

private lemma sum_const_mul_mul_eq {α : Type*} (S : Finset α) (C : ℝ) (f : α → ℝ) :
    ∑ x ∈ S, ∑ y ∈ S, C * f x * f y = C * (∑ x ∈ S, f x) ^ 2 := by
  rw [sq, sum_mul, mul_sum]; refine sum_congr rfl fun _ _ ↦ ?_
  rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring

private lemma card_primShellEq_two_le {d : ℕ} (hd : 1 ≤ d) :
    (((linFormShellEq 2 d).filter fun v ↦ linFormGcd v = 1).card : ℝ) ≤ 16 * (d.totient : ℝ) := by
  classical
  let S := (linFormShellEq 2 d).filter fun v ↦ linFormGcd v = 1
  let copD := (Finset.Icc 0 d).filter fun a ↦ Nat.Coprime a d
  have hcopD_le : copD.card ≤ 2 * d.totient := by
    have h1 := (Finset.card_le_card (s := copD)
      (t := (Finset.range d).filter (fun a ↦ d.Coprime a) ∪ {d}) fun a ha ↦ by
        obtain ⟨ha_icc, ha_cop⟩ := mem_filter.mp ha
        rcases lt_or_eq_of_le (Finset.mem_Icc.mp ha_icc).2 with hlt | ha_eq
        · exact Finset.mem_union_left _ (mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ha_cop.symm⟩)
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr ha_eq)).trans (card_union_le _ _)
    rw [← Nat.totient, Finset.card_singleton] at h1
    have htot1 : 1 ≤ d.totient := Nat.totient_pos.mpr hd; omega
  let signs : Finset (ℤ × ℤ) := ({1, -1} : Finset ℤ) ×ˢ ({1, -1} : Finset ℤ)
  let mk0 : (ℤ × ℤ) × ℕ → (Fin 2 → ℤ) := fun p i ↦
    if i = 0 then p.1.1 * (d : ℤ) else p.1.2 * (p.2 : ℤ)
  let mk1 : (ℤ × ℤ) × ℕ → (Fin 2 → ℤ) := fun p i ↦
    if i = 0 then p.1.1 * (p.2 : ℤ) else p.1.2 * (d : ℤ)
  have hsub : S ⊆ (signs ×ˢ copD).image mk0 ∪ (signs ×ˢ copD).image mk1 := fun v hv ↦ by
    obtain ⟨hv_sh, hv_prim⟩ := mem_filter.mp hv; rw [mem_linFormShellEq] at hv_sh
    have hgcd : Nat.gcd (v 0).natAbs (v 1).natAbs = 1 := by rwa [← linFormGcd_fin_two v]
    have hsign : ∀ z : ℤ, ∃ ε ∈ ({1, -1} : Finset ℤ), ε * (z.natAbs : ℤ) = z := fun z ↦ by
      rcases Int.natAbs_eq z with h | h
      · exact ⟨1, by simp, by linarith⟩
      · exact ⟨-1, by simp, by linarith⟩
    obtain ⟨ε₀, hε₀, hv0⟩ := hsign (v 0); obtain ⟨ε₁, hε₁, hv1⟩ := hsign (v 1)
    obtain ⟨i₀, hi₀⟩ := exists_natAbs_eq_linFormSupNorm (by omega) v
    rw [hv_sh] at hi₀; fin_cases i₀
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨((ε₀, ε₁), (v 1).natAbs),
        mem_product.mpr ⟨mem_product.mpr ⟨hε₀, hε₁⟩, mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, (natAbs_le_linFormSupNorm v 1).trans_eq hv_sh⟩,
            by rw [Nat.Coprime, Nat.gcd_comm, ← hi₀]; exact hgcd⟩⟩, ?_⟩)
      ext i; fin_cases i
      · change ε₀ * (d : ℤ) = v 0; rw [← hi₀]; exact hv0
      · change ε₁ * ((v 1).natAbs : ℤ) = v 1; exact hv1
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨((ε₀, ε₁), (v 0).natAbs),
        mem_product.mpr ⟨mem_product.mpr ⟨hε₀, hε₁⟩, mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, (natAbs_le_linFormSupNorm v 0).trans_eq hv_sh⟩,
            by rw [Nat.Coprime, ← hi₀]; exact hgcd⟩⟩, ?_⟩)
      ext i; fin_cases i
      · change ε₀ * ((v 0).natAbs : ℤ) = v 0; exact hv0
      · change ε₁ * (d : ℤ) = v 1; rw [← hi₀]; exact hv1
  have hcard_nat : S.card ≤ 16 * d.totient := by
    have h1 := ((Finset.card_le_card hsub).trans (card_union_le _ _)).trans
      (Nat.add_le_add card_image_le card_image_le)
    rw [card_product, show signs.card = 4 by decide] at h1; omega
  exact_mod_cast hcard_nat

private lemma sum_Icc_gcd_div_le_card_divisors {s : ℕ} (hs : 1 ≤ s) :
    ∑ t ∈ Finset.Icc 1 s, (Nat.gcd t s : ℝ) / (s : ℝ) ≤ (s.divisors.card : ℝ) := by
  rw [← Finset.sum_div, div_le_iff₀ (Nat.cast_pos.mpr hs),
    show ∑ t ∈ Finset.Icc 1 s, (Nat.gcd t s : ℝ) =
      ∑ d ∈ s.divisors, (d : ℝ) ^ 1 * ((s / d).totient : ℝ) by
        simpa only [pow_one] using Nat.sum_Icc_gcd_pow_eq_sum_divisors_real s 1 hs]
  exact (sum_le_sum fun d hd ↦ by
    calc (d : ℝ) ^ 1 * ((s / d).totient : ℝ) ≤ (d : ℝ) * ((s / d : ℕ) : ℝ) := by
          rw [pow_one]; exact mul_le_mul_of_nonneg_left
            (by exact_mod_cast Nat.totient_le _) (Nat.cast_nonneg _)
      _ = (s : ℝ) := by exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).trans_eq
    (by rw [sum_const, nsmul_eq_mul])

private lemma sum_Icc_inv_sq_le_two (N : ℕ) : ∑ e ∈ Finset.Icc 1 N, (1 : ℝ) / (e : ℝ) ^ 2 ≤ 2 :=
  (hasSum_zeta_two.summable.sum_le_tsum (Finset.Icc 1 N) fun _ _ ↦ by positivity).trans
    (by rw [hasSum_zeta_two.tsum_eq]; nlinarith [Real.pi_lt_d2, Real.pi_pos])

private lemma sum_divisors_totient_mul_gcd_sq_div_le {k : ℕ} (hk : 1 ≤ k) :
    ∑ s ∈ k.divisors, ((k / s).totient : ℝ) *
        (∑ t ∈ Finset.Icc 1 s, ((Nat.gcd t s : ℝ) / (s : ℝ)) ^ 2) ≤ 2 * (k : ℝ) := by
  have hk0 : k ≠ 0 := by omega
  have hinner : ∀ s ∈ k.divisors, ∑ t ∈ Finset.Icc 1 s, ((Nat.gcd t s : ℝ) / (s : ℝ)) ^ 2 =
      ∑ e ∈ s.divisors, (e.totient : ℝ) / (e : ℝ) ^ 2 := fun s hs ↦ by
    have hs_pos : 1 ≤ s := Nat.pos_of_mem_divisors hs
    have hs_posR : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos; simp_rw [div_pow, ← Finset.sum_div]
    rw [Nat.sum_Icc_gcd_pow_eq_sum_divisors_real s 2 hs_pos, Finset.sum_div,
      ← Nat.sum_div_divisors s (fun e ↦ (e.totient : ℝ) / (e : ℝ) ^ 2)]
    refine sum_congr rfl fun d hd ↦ ?_
    have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)).ne'
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0]; field_simp [hs_posR.ne', hd0]
  have hdvd_eq : ∀ d ∈ k.divisors, (k / d).divisors = k.divisors.filter fun e ↦ d * e ∣ k := by
    intro d hd; ext e; simp only [Nat.mem_divisors, mem_filter]
    have hpos : k / d ≠ 0 := (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
    rw [Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_divisors hd)]
    exact ⟨fun ⟨h, _⟩ ↦ ⟨⟨dvd_of_mul_left_dvd h, hk0⟩, h⟩, fun ⟨_, h⟩ ↦ ⟨h, hpos⟩⟩
  have hswap : ∑ s ∈ k.divisors, ((k / s).totient : ℝ) *
        (∑ t ∈ Finset.Icc 1 s, ((Nat.gcd t s : ℝ) / (s : ℝ)) ^ 2) =
      ∑ e ∈ k.divisors, ((e.totient : ℝ) / (e : ℝ) ^ 2) * ((k / e : ℕ) : ℝ) := by
    rw [sum_congr rfl fun s hs ↦ by rw [hinner s hs], ← Nat.sum_div_divisors k fun d ↦
        ((k / d).totient : ℝ) * ∑ e ∈ d.divisors, (e.totient : ℝ) / e ^ 2,
      sum_congr rfl fun s hs ↦ by rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hs) hk0],
      sum_congr rfl fun d hd ↦ by rw [hdvd_eq d hd, mul_sum, sum_filter], sum_comm]
    refine sum_congr rfl fun e he ↦ ?_
    rw [← sum_filter, show (k.divisors.filter fun d ↦ d * e ∣ k) = (k / e).divisors by
      rw [hdvd_eq e he]; ext d; simp only [mem_filter, mul_comm],
      show ∑ d ∈ (k / e).divisors, (d.totient : ℝ) * ((e.totient : ℝ) / e ^ 2) =
        ((e.totient : ℝ) / e ^ 2) * ∑ d ∈ (k / e).divisors, (d.totient : ℝ) by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _]
    congr 1; exact_mod_cast Nat.sum_totient (k / e)
  rw [hswap]
  calc ∑ e ∈ k.divisors, ((e.totient : ℝ) / (e : ℝ) ^ 2) * ((k / e : ℕ) : ℝ)
      ≤ (k : ℝ) * ∑ e ∈ k.divisors, (1 : ℝ) / (e : ℝ) ^ 2 := by
        rw [mul_sum]; refine sum_le_sum fun e he ↦ ?_
        have he_posR : (0 : ℝ) < e := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors he)
        have htot : (e.totient : ℝ) ≤ (e : ℝ) := by exact_mod_cast Nat.totient_le e
        rw [Nat.cast_div (Nat.dvd_of_mem_divisors he) he_posR.ne']
        calc (e.totient : ℝ) / (e : ℝ) ^ 2 * ((k : ℝ) / (e : ℝ))
            ≤ (e : ℝ) / (e : ℝ) ^ 2 * ((k : ℝ) / (e : ℝ)) := by gcongr
          _ = (k : ℝ) * (1 / (e : ℝ) ^ 2) := by field_simp [he_posR.ne']
    _ ≤ 2 * (k : ℝ) := by
        rw [mul_comm 2 (k : ℝ)]
        exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
          (fun e he ↦ Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors he, Nat.divisor_le he⟩)
          fun _ _ _ ↦ by positivity).trans (sum_Icc_inv_sq_le_two k)) (Nat.cast_nonneg k)

private lemma sum_dep_overlap_symm_le {n m : ℕ} (r : ℕ → ℝ) (hr : ∀ k, 0 ≤ r k) (Q : ℕ) :
    ∑ q₁ ∈ linFormShellLe n Q, ∑ q₂ ∈ linFormShellLe n Q,
      (if linFormDep q₁ q₂ then (Nat.gcd (linFormGcd q₁) (linFormGcd q₂) : ℝ) ^ m *
        min ((2 * r (linFormSupNorm q₁)) ^ m / (linFormGcd q₁ : ℝ) ^ m)
            ((2 * r (linFormSupNorm q₂)) ^ m / (linFormGcd q₂ : ℝ) ^ m) else 0) ≤
    4 * ∑ q₁ ∈ linFormShellLe n Q, (2 * r (linFormSupNorm q₁)) ^ m *
      ∑ t ∈ Finset.Icc 1 (linFormGcd q₁),
        ((Nat.gcd t (linFormGcd q₁) : ℝ) / (linFormGcd q₁ : ℝ)) ^ m := by
  classical
  let S := linFormShellLe n Q
  let F1 : (Fin n → ℤ) → (Fin n → ℤ) → ℝ := fun q₁ q₂ ↦
    if linFormDep q₁ q₂ ∧ linFormGcd q₂ ≤ linFormGcd q₁ then
      (Nat.gcd (linFormGcd q₁) (linFormGcd q₂) : ℝ) ^ m *
        ((2 * r (linFormSupNorm q₁)) ^ m / (linFormGcd q₁ : ℝ) ^ m) else 0
  have hsplit : ∑ q₁ ∈ S, ∑ q₂ ∈ S,
      (if linFormDep q₁ q₂ then (Nat.gcd (linFormGcd q₁) (linFormGcd q₂) : ℝ) ^ m *
        min ((2 * r (linFormSupNorm q₁)) ^ m / (linFormGcd q₁ : ℝ) ^ m)
            ((2 * r (linFormSupNorm q₂)) ^ m / (linFormGcd q₂ : ℝ) ^ m) else 0) ≤
      2 * ∑ q₁ ∈ S, ∑ q₂ ∈ S, F1 q₁ q₂ := by
    have hpt : ∀ q₁ q₂, (if linFormDep q₁ q₂ then
        (Nat.gcd (linFormGcd q₁) (linFormGcd q₂) : ℝ) ^ m *
          min ((2 * r (linFormSupNorm q₁)) ^ m / (linFormGcd q₁ : ℝ) ^ m)
              ((2 * r (linFormSupNorm q₂)) ^ m / (linFormGcd q₂ : ℝ) ^ m) else 0) ≤
        F1 q₁ q₂ + F1 q₂ q₁ := fun q₁ q₂ ↦ by
      have hds : linFormDep q₁ q₂ ↔ linFormDep q₂ q₁ :=
        ⟨fun h i₁ i₂ ↦ by linarith [h i₂ i₁], fun h i₁ i₂ ↦ by linarith [h i₂ i₁]⟩
      by_cases hd : linFormDep q₁ q₂
      · let c := (Nat.gcd (linFormGcd q₁) (linFormGcd q₂) : ℝ) ^ m
        let a₁ := (2 * r (linFormSupNorm q₁)) ^ m / (linFormGcd q₁ : ℝ) ^ m
        let a₂ := (2 * r (linFormSupNorm q₂)) ^ m / (linFormGcd q₂ : ℝ) ^ m
        have hnn : ∀ a b, 0 ≤ F1 a b := fun a b ↦ by
          dsimp only [F1]; split_ifs
          · have := hr (linFormSupNorm a); positivity
          · exact le_rfl
        rw [ite_eq_left hd]
        rcases le_total (linFormGcd q₂) (linFormGcd q₁) with hle | hle
        · have hm1 : c * min a₁ a₂ ≤ c * a₁ :=
            mul_le_mul_of_nonneg_left (min_le_left a₁ a₂) (by positivity)
          have hF : F1 q₁ q₂ = c * a₁ := ite_eq_left ⟨hd, hle⟩; linarith [hnn q₂ q₁]
        · have hm2 : c * min a₁ a₂ ≤ c * a₂ :=
            mul_le_mul_of_nonneg_left (min_le_right a₁ a₂) (by positivity)
          have hF : F1 q₂ q₁ = c * a₂ := by
            rw [show F1 q₂ q₁ = (Nat.gcd (linFormGcd q₂) (linFormGcd q₁) : ℝ) ^ m * a₂ from
              ite_eq_left ⟨hds.mp hd, hle⟩, Nat.gcd_comm]
          linarith [hnn q₁ q₂]
      · rw [ite_eq_right hd, show F1 q₁ q₂ = 0 from ite_eq_right fun h ↦ hd h.1,
          show F1 q₂ q₁ = 0 from ite_eq_right fun h ↦ hd (hds.mpr h.1), add_zero]
    exact (sum_le_sum fun q₁ _ ↦ sum_le_sum fun q₂ _ ↦ hpt q₁ q₂).trans_eq
      (by simp_rw [sum_add_distrib]; rw [sum_comm (f := fun q₁ q₂ ↦ F1 q₂ q₁)]; ring)
  have hinner : ∀ q₁ ∈ S, ∑ q₂ ∈ S, F1 q₁ q₂ ≤ 2 * ((2 * r (linFormSupNorm q₁)) ^ m *
        ∑ t ∈ Finset.Icc 1 (linFormGcd q₁),
          ((Nat.gcd t (linFormGcd q₁) : ℝ) / (linFormGcd q₁ : ℝ)) ^ m) := fun q₁ hq₁ ↦ by
    have hq₁_ne : q₁ ≠ 0 := one_le_linFormSupNorm_iff.mp (mem_linFormShellLe.mp hq₁).1
    let g₁ := linFormGcd q₁; let p₁ : Fin n → ℤ := fun i ↦ q₁ i / (g₁ : ℤ)
    let T := S.filter fun q₂ ↦ linFormDep q₁ q₂ ∧ linFormGcd q₂ ≤ g₁
    rw [show ∑ q₂ ∈ S, F1 q₁ q₂ = ∑ q₂ ∈ T, (Nat.gcd g₁ (linFormGcd q₂) : ℝ) ^ m *
        ((2 * r (linFormSupNorm q₁)) ^ m / (g₁ : ℝ) ^ m) by dsimp only [T, F1]; rw [sum_filter],
      ← sum_fiberwise_of_maps_to (g := linFormGcd) (t := Finset.Icc 1 g₁) fun q₂ hq₂ ↦
        Finset.mem_Icc.mpr ⟨one_le_linFormGcd (one_le_linFormSupNorm_iff.mp
          (mem_linFormShellLe.mp (mem_filter.mp hq₂).1).1), (mem_filter.mp hq₂).2.2⟩,
      mul_sum, mul_sum]
    refine sum_le_sum fun t _ ↦ ?_
    have hcard : (T.filter fun q₂ ↦ linFormGcd q₂ = t).card ≤ 2 := by
      have hsub : T.filter (fun q₂ ↦ linFormGcd q₂ = t) ⊆
          ({fun i ↦ (t : ℤ) * p₁ i, fun i ↦ -(t : ℤ) * p₁ i} : Finset (Fin n → ℤ)) :=
        fun q₂ hq₂ ↦ by
          obtain ⟨hq₂_T, hgt⟩ := mem_filter.mp hq₂
          obtain ⟨hq₂_S, hdep12, _⟩ := mem_filter.mp hq₂_T
          obtain ⟨v, ε₁, ε₂, _, _, hε₁, hε₂, hq₁_eq, hq₂_eq⟩ :=
            exists_primitive_proportional_of_dep hq₁_ne
              (one_le_linFormSupNorm_iff.mp (mem_linFormShellLe.mp hq₂_S).1) hdep12
          have hp_eq : ∀ i, p₁ i = ε₁ * v i := fun i ↦ by
            have hg₁_ne : (linFormGcd q₁ : ℤ) ≠ 0 :=
              Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (one_le_linFormGcd hq₁_ne))
            dsimp only [p₁, g₁]; rw [hq₁_eq i, show ε₁ * (linFormGcd q₁ : ℤ) * v i =
              (ε₁ * v i) * (linFormGcd q₁ : ℤ) by ring, Int.mul_ediv_cancel _ hg₁_ne]
          rw [Finset.mem_insert, Finset.mem_singleton]
          rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
          · exact Or.inl (funext fun i ↦ by rw [hq₂_eq i, hp_eq i, hgt]; ring)
          · exact Or.inr (funext fun i ↦ by rw [hq₂_eq i, hp_eq i, hgt]; ring)
          · exact Or.inr (funext fun i ↦ by rw [hq₂_eq i, hp_eq i, hgt]; ring)
          · exact Or.inl (funext fun i ↦ by rw [hq₂_eq i, hp_eq i, hgt]; ring)
      exact (Finset.card_le_card hsub).trans (card_insert_le _ _)
    rw [show ∑ q₂ ∈ T.filter (fun q₂ ↦ linFormGcd q₂ = t), (Nat.gcd g₁ (linFormGcd q₂) : ℝ) ^ m *
          ((2 * r (linFormSupNorm q₁)) ^ m / (g₁ : ℝ) ^ m) =
        ((T.filter fun q₂ ↦ linFormGcd q₂ = t).card : ℝ) * ((2 * r (linFormSupNorm q₁)) ^ m *
            ((Nat.gcd t g₁ : ℝ) / (g₁ : ℝ)) ^ m) by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_congr rfl fun q₂ hq₂ ↦ by
        rw [(mem_filter.mp hq₂).2, Nat.gcd_comm g₁ t, div_pow]; ring]
    have := hr (linFormSupNorm q₁)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  calc ∑ q₁ ∈ S, ∑ q₂ ∈ S, _ ≤ 2 * ∑ q₁ ∈ S, 2 * ((2 * r (linFormSupNorm q₁)) ^ m *
          ∑ t ∈ Finset.Icc 1 (linFormGcd q₁),
            ((Nat.gcd t (linFormGcd q₁) : ℝ) / (linFormGcd q₁ : ℝ)) ^ m) :=
        hsplit.trans (mul_le_mul_of_nonneg_left (sum_le_sum hinner) zero_le_two)
    _ = 4 * ∑ q₁ ∈ S, (2 * r (linFormSupNorm q₁)) ^ m * ∑ t ∈ Finset.Icc 1 (linFormGcd q₁),
            ((Nat.gcd t (linFormGcd q₁) : ℝ) / (linFormGcd q₁ : ℝ)) ^ m := by
        rw [← mul_sum]; ring

private lemma sum_dep_overlap_error_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : 2 < n * m)
    (r : ℕ → ℝ) (hr : ∀ k, 0 ≤ r k) :
    ∃ K > 0, ∀ Q : ℕ, ∑ q₁ ∈ linFormShellLe n Q, ∑ q₂ ∈ linFormShellLe n Q,
        (if linFormDep q₁ q₂ then (Nat.gcd (linFormGcd q₁) (linFormGcd q₂) : ℝ) ^ m *
          min ((2 * r (linFormSupNorm q₁)) ^ m / (linFormGcd q₁ : ℝ) ^ m)
              ((2 * r (linFormSupNorm q₂)) ^ m / (linFormGcd q₂ : ℝ) ^ m) else 0) ≤
        K * ∑ k ∈ Finset.Icc 1 Q, (k : ℝ) ^ (n - 1) * (2 * r k) ^ m := by
  classical
  have hgroup : ∀ (Q : ℕ) (M : ℝ), (∀ k ∈ Finset.Icc 1 Q, ∑ s ∈ k.divisors,
          ((((linFormShellEq n (k / s)).filter fun v ↦ linFormGcd v = 1).card : ℕ) : ℝ) *
            ∑ t ∈ Finset.Icc 1 s, ((Nat.gcd t s : ℝ) / (s : ℝ)) ^ m ≤ M * (k : ℝ) ^ (n - 1)) →
      ∑ q₁ ∈ linFormShellLe n Q, (2 * r (linFormSupNorm q₁)) ^ m *
        ∑ t ∈ Finset.Icc 1 (linFormGcd q₁),
          ((Nat.gcd t (linFormGcd q₁) : ℝ) / (linFormGcd q₁ : ℝ)) ^ m ≤
      M * ∑ k ∈ Finset.Icc 1 Q, (k : ℝ) ^ (n - 1) * (2 * r k) ^ m := fun Q M hM ↦ by
    rw [← sum_fiberwise_of_maps_to (g := linFormSupNorm)
      fun q hq ↦ Finset.mem_Icc.mpr (mem_linFormShellLe.mp hq), mul_sum]
    refine sum_le_sum fun k hk ↦ ?_
    have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [filter_linFormShellLe_eq hk, ← sum_fiberwise_of_maps_to (g := linFormGcd) fun q hq ↦ by
        have hdv := linFormGcd_dvd_linFormSupNorm hn q
        rw [mem_linFormShellEq.mp hq] at hdv
        exact Nat.mem_divisors.mpr ⟨hdv, by omega⟩]
    have hfib_s : ∀ s ∈ k.divisors,
        ((linFormShellEq n k).filter fun q ↦ linFormGcd q = s).card ≤
          ((linFormShellEq n (k / s)).filter fun v ↦ linFormGcd v = 1).card := fun s hs ↦ by
      have hs_pos : 1 ≤ s := Nat.pos_of_mem_divisors hs
      refine card_le_card_of_injOn (fun q i ↦ q i / (s : ℤ)) (fun q hq ↦ ?_)
        (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
      · obtain ⟨hq_k, hq_s⟩ := mem_filter.mp hq
        have hmul : ∀ i, (s : ℤ) * (q i / (s : ℤ)) = q i := fun i ↦
          Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (hq_s ▸ linFormGcd_dvd_natAbs q i))
        refine mem_filter.mpr ⟨mem_linFormShellEq.mpr ?_, linFormGcd_div_eq_one hs_pos hq_s⟩
        have hsup := linFormSupNorm_smul_nat s (fun i ↦ q i / (s : ℤ))
        rw [show (fun i ↦ (s : ℤ) * (q i / (s : ℤ))) = q from funext hmul,
          mem_linFormShellEq.mp hq_k] at hsup
        exact Nat.eq_of_mul_eq_mul_left hs_pos
          (by rw [← hsup, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hs)])
      · have h1 : ∀ i, (s : ℤ) * (q₁ i / (s : ℤ)) = q₁ i := fun i ↦
          Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr
            ((mem_filter.mp hq₁).2 ▸ linFormGcd_dvd_natAbs q₁ i))
        have h2 : ∀ i, (s : ℤ) * (q₂ i / (s : ℤ)) = q₂ i := fun i ↦
          Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr
            ((mem_filter.mp hq₂).2 ▸ linFormGcd_dvd_natAbs q₂ i))
        ext i; rw [← h1 i, ← h2 i]; exact congrArg ((s : ℤ) * ·) (congrFun heq i)
    calc ∑ s ∈ k.divisors, _ ≤ (2 * r k) ^ m * ∑ s ∈ k.divisors,
            ((((linFormShellEq n (k / s)).filter fun v ↦ linFormGcd v = 1).card : ℕ) : ℝ) *
              ∑ t ∈ Finset.Icc 1 s, ((Nat.gcd t s : ℝ) / (s : ℝ)) ^ m := by
          rw [mul_sum]; refine sum_le_sum fun s hs ↦ ?_
          rw [show ∑ q ∈ (linFormShellEq n k).filter (fun q ↦ linFormGcd q = s),
              (2 * r (linFormSupNorm q)) ^ m * ∑ t ∈ Finset.Icc 1 (linFormGcd q),
                  ((Nat.gcd t (linFormGcd q) : ℝ) / (linFormGcd q : ℝ)) ^ m =
            (((linFormShellEq n k).filter fun q ↦ linFormGcd q = s).card : ℝ) *
              ((2 * r k) ^ m * ∑ t ∈ Finset.Icc 1 s, ((Nat.gcd t s : ℝ) / (s : ℝ)) ^ m) by
            rw [← nsmul_eq_mul, ← sum_const]
            exact sum_congr rfl fun q hq ↦ by
              obtain ⟨hqk, hqs⟩ := mem_filter.mp hq; rw [mem_linFormShellEq.mp hqk, hqs]]
          have hrk := hr k
          have hnn : 0 ≤ ∑ t ∈ Finset.Icc 1 s, ((Nat.gcd t s : ℝ) / (s : ℝ)) ^ m :=
            sum_nonneg fun _ _ ↦ by positivity
          calc (((linFormShellEq n k).filter fun q ↦ linFormGcd q = s).card : ℝ) * _
              ≤ ((((linFormShellEq n (k / s)).filter
                  fun v ↦ linFormGcd v = 1).card : ℕ) : ℝ) * _ :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_s s hs) (by positivity)
            _ = (2 * r k) ^ m * _ := by ring
      _ ≤ M * ((k : ℝ) ^ (n - 1) * (2 * r k) ^ m) :=
          (mul_le_mul_of_nonneg_left (hM k hk) (by have := hr k; positivity)).trans_eq (by ring)
  have hcases : 3 ≤ m ∨ 3 ≤ n ∨ (n = 2 ∧ m = 2) := by
    by_cases hm3 : 3 ≤ m
    · exact Or.inl hm3
    · by_cases hn3 : 3 ≤ n
      · exact Or.inr (Or.inl hn3)
      · right; right; rcases eq_or_lt_of_le hn with rfl | _
        · omega
        rcases eq_or_lt_of_le hm with rfl | _
        · omega
        omega
  rcases hcases with hm3 | hn3 | ⟨rfl, rfl⟩
  · let Cn : ℝ := 2 * (n : ℝ) * (3 : ℝ) ^ (n - 1)
    have hCn : 0 < Cn := by have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity
    refine ⟨8 * Cn, by positivity, fun Q ↦ (sum_dep_overlap_symm_le r hr Q).trans ?_⟩
    have hbd : ∑ q₁ ∈ linFormShellLe n Q, (2 * r (linFormSupNorm q₁)) ^ m *
        ∑ t ∈ Finset.Icc 1 (linFormGcd q₁),
          ((Nat.gcd t (linFormGcd q₁) : ℝ) / (linFormGcd q₁ : ℝ)) ^ m ≤
        (2 * Cn) * ∑ k ∈ Finset.Icc 1 Q, (k : ℝ) ^ (n - 1) * (2 * r k) ^ m := by
      rw [← sum_fiberwise_of_maps_to (g := linFormSupNorm)
        fun q hq ↦ Finset.mem_Icc.mpr (mem_linFormShellLe.mp hq), mul_sum]
      refine sum_le_sum fun k hk ↦ ?_
      have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp hk).1; rw [filter_linFormShellLe_eq hk]
      have hle_q : ∀ q ∈ linFormShellEq n k, (2 * r (linFormSupNorm q)) ^ m *
          ∑ t ∈ Finset.Icc 1 (linFormGcd q),
            ((Nat.gcd t (linFormGcd q) : ℝ) / (linFormGcd q : ℝ)) ^ m ≤ 2 * (2 * r k) ^ m :=
        fun q hq ↦ by
          rw [mem_linFormShellEq.mp hq]
          have hs_pos : 1 ≤ linFormGcd q := one_le_linFormGcd
            (one_le_linFormSupNorm_iff.mp (mem_linFormShellEq.mp hq ▸ hk_pos))
          have hgcd_le : ∑ t ∈ Finset.Icc 1 (linFormGcd q),
              ((Nat.gcd t (linFormGcd q) : ℝ) / (linFormGcd q : ℝ)) ^ m ≤ 2 := by
            simp_rw [div_pow, ← Finset.sum_div]
            rw [div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hs_pos) m)]
            exact Nat.sum_Icc_gcd_pow_le_two_mul hs_pos hm3
          have hrk := hr k; calc (2 * r k) ^ m * _ ≤ (2 * r k) ^ m * 2 := by gcongr
            _ = 2 * (2 * r k) ^ m := by ring
      calc ∑ q ∈ linFormShellEq n k, _ ≤ ((linFormShellEq n k).card : ℝ) * (2 * (2 * r k) ^ m) :=
            (sum_le_sum hle_q).trans_eq (by rw [sum_const, nsmul_eq_mul])
        _ ≤ 2 * Cn * ((k : ℝ) ^ (n - 1) * (2 * r k) ^ m) :=
            (mul_le_mul_of_nonneg_right (card_linFormShellEq_le hk_pos)
              (by have := hr k; positivity)).trans_eq (by ring)
    linarith
  · let Cn : ℝ := 2 * (n : ℝ) * (3 : ℝ) ^ (n - 1)
    have hCn : 0 < Cn := by have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity
    obtain ⟨Cd, hCd_pos, hCd⟩ :=
      TauCeti.exists_pos_card_divisors_le_rpow (ε := 1 / 2) (by norm_num)
    have hsum_rpow : Summable (fun s : ℕ ↦ (s : ℝ) ^ (-(3 / 2 : ℝ))) := by
      rw [Real.summable_nat_rpow]; norm_num
    set S_p : ℝ := ∑' s : ℕ, (s : ℝ) ^ (-(3 / 2 : ℝ))
    have hSp_pos : 0 < S_p := (by norm_num : (0 : ℝ) < ((1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))).trans_le
      (hsum_rpow.le_tsum 1 fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    refine ⟨4 * (Cd * Cn * S_p), by positivity, fun Q ↦ (sum_dep_overlap_symm_le r hr Q).trans ?_⟩
    have hgb := hgroup Q (Cd * Cn * S_p) fun k _ ↦ by
      have hterm : ∀ s ∈ k.divisors,
          ((((linFormShellEq n (k / s)).filter fun v ↦ linFormGcd v = 1).card : ℕ) : ℝ) *
            ∑ t ∈ Finset.Icc 1 s, ((Nat.gcd t s : ℝ) / (s : ℝ)) ^ m ≤
          Cd * Cn * (k : ℝ) ^ (n - 1) * (s : ℝ) ^ (-(3 / 2 : ℝ)) := fun s hs ↦ by
        have hs_pos : 1 ≤ s := Nat.pos_of_mem_divisors hs
        have hs_posR : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
        have hcard :
            ((((linFormShellEq n (k / s)).filter fun v ↦ linFormGcd v = 1).card : ℕ) : ℝ) ≤
              Cn * ((k / s : ℕ) : ℝ) ^ (n - 1) :=
          (Nat.cast_le.mpr (Finset.card_le_card (filter_subset _ _))).trans
            (card_linFormShellEq_le (Nat.div_pos (Nat.divisor_le hs) hs_pos))
        have hinner : ∑ t ∈ Finset.Icc 1 s, ((Nat.gcd t s : ℝ) / (s : ℝ)) ^ m ≤
            Cd * (s : ℝ) ^ (1 / 2 : ℝ) :=
          (sum_le_sum fun t _ ↦ pow_le_of_le_one (by positivity)
            ((div_le_one hs_posR).mpr (by exact_mod_cast Nat.gcd_le_right t hs_pos))
            (by omega)).trans ((sum_Icc_gcd_div_le_card_divisors hs_pos).trans (hCd s))
        calc _ ≤ Cd * Cn * (k : ℝ) ^ (n - 1) * ((s : ℝ) ^ (1 / 2 : ℝ) / (s : ℝ) ^ (n - 1)) :=
              (mul_le_mul hcard hinner (sum_nonneg fun _ _ ↦ by positivity)
                (by positivity)).trans_eq (by
                  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hs) hs_posR.ne', div_pow]; ring)
          _ ≤ Cd * Cn * (k : ℝ) ^ (n - 1) * (s : ℝ) ^ (-(3 / 2 : ℝ)) :=
              (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
                (Real.rpow_nonneg hs_posR.le _) (by positivity)
                (pow_le_pow_right₀ (by exact_mod_cast hs_pos) (by omega : 2 ≤ n - 1)))
                (by positivity)).trans_eq
                (by rw [← Real.rpow_natCast (s : ℝ) 2, ← Real.rpow_sub hs_posR]; norm_num)
      calc ∑ s ∈ k.divisors, _
          ≤ Cd * Cn * (k : ℝ) ^ (n - 1) * ∑ s ∈ k.divisors, (s : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [mul_sum]; exact sum_le_sum hterm
        _ ≤ (Cd * Cn * S_p) * (k : ℝ) ^ (n - 1) := (mul_le_mul_of_nonneg_left
            (hsum_rpow.sum_le_tsum k.divisors fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (by positivity)).trans_eq (by ring)
    linarith
  · refine ⟨128, by norm_num, fun Q ↦ (sum_dep_overlap_symm_le r hr Q).trans ?_⟩
    have hgb := hgroup Q 32 fun k hk ↦ by
      calc ∑ s ∈ k.divisors,
            ((((linFormShellEq 2 (k / s)).filter fun v ↦ linFormGcd v = 1).card : ℕ) : ℝ) *
              ∑ t ∈ Finset.Icc 1 s, ((Nat.gcd t s : ℝ) / (s : ℝ)) ^ 2
          ≤ 16 * ∑ s ∈ k.divisors, ((k / s).totient : ℝ) *
              ∑ t ∈ Finset.Icc 1 s, ((Nat.gcd t s : ℝ) / (s : ℝ)) ^ 2 := by
            rw [mul_sum]; refine sum_le_sum fun s hs ↦ ?_; rw [← mul_assoc]
            have hks : 1 ≤ k / s := Nat.div_pos (Nat.divisor_le hs) (Nat.pos_of_mem_divisors hs)
            exact mul_le_mul_of_nonneg_right (card_primShellEq_two_le hks)
              (sum_nonneg fun _ _ ↦ by positivity)
        _ ≤ 32 * (k : ℝ) ^ (2 - 1) := (mul_le_mul_of_nonneg_left
            (sum_divisors_totient_mul_gcd_sq_div_le (Finset.mem_Icc.mp hk).1)
            (by norm_num)).trans_eq (by simp only [Nat.reduceSub, pow_one]; ring)
    linarith

private lemma tendsto_sum_Icc_atTop_of_not_summable {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hdiv : ¬ Summable f) : Tendsto (fun Q : ℕ ↦ ∑ k ∈ Finset.Icc 1 Q, f k) atTop atTop := by
  have h1 := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ hf (k + 1)).mp
    fun h ↦ hdiv ((summable_nat_add_iff 1).mp h)
  have heq : ∀ Q : ℕ, ∑ k ∈ Finset.range Q, f (k + 1) = ∑ k ∈ Finset.Icc 1 Q, f k := fun Q ↦
    sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩) (fun _ _ ↦ rfl)
  simpa only [heq] using h1

/-- **Allen--Ramírez quasi-independence on average** for unconstrained inhomogeneous systems of
linear forms on $[0, 1]^{nm}$ whenever $n, m \ge 1$ and $nm > 2$. -/
theorem exists_quasiIndep_linFormBallSet {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : 2 < n * m)
    (c : ℕ → Fin m → ℝ) (r : ℕ → ℝ) (hr : ∀ k, 0 ≤ r k) (hr_le : ∀ k, 2 * r k ≤ 1)
    (hdiv : ¬ Summable (fun k : ℕ ↦ (k : ℝ) ^ (n - 1) * (2 * r k) ^ m)) :
    ∃ C > 0, ∃ Q₀ : ℕ, ∀ Q ≥ Q₀, ∑ q₁ ∈ linFormShellLe n Q, ∑ q₂ ∈ linFormShellLe n Q,
        volume.real (linFormBallSet n m q₁ (c (linFormSupNorm q₁)) (r (linFormSupNorm q₁)) ∩
            linFormBallSet n m q₂ (c (linFormSupNorm q₂)) (r (linFormSupNorm q₂))) ≤
        C * (∑ q ∈ linFormShellLe n Q, volume.real (linFormBallSet n m q (c (linFormSupNorm q))
            (r (linFormSupNorm q)))) ^ 2 := by
  classical
  let A : (Fin n → ℤ) → Set (Fin n × Fin m → ℝ) := fun q ↦
    linFormBallSet n m q (c (linFormSupNorm q)) (r (linFormSupNorm q))
  have hvolA : ∀ q : Fin n → ℤ, q ≠ 0 →
      volume.real (A q) = (2 * r (linFormSupNorm q)) ^ m := fun q hq ↦ by
    rw [volume_real_linFormBallSet_eq hq _ (hr _), min_eq_left (hr_le _)]
  have hsum_lb : ∀ Q : ℕ, ∑ k ∈ Finset.Icc 1 Q, (k : ℝ) ^ (n - 1) * (2 * r k) ^ m ≤
        ∑ q ∈ linFormShellLe n Q, volume.real (A q) := fun Q ↦ by
    rw [← sum_fiberwise_of_maps_to (g := linFormSupNorm)
      fun q hq ↦ Finset.mem_Icc.mpr (mem_linFormShellLe.mp hq)]
    refine sum_le_sum fun k hk ↦ ?_
    rw [filter_linFormShellLe_eq hk, show ∑ q ∈ linFormShellEq n k, volume.real (A q) =
        ((linFormShellEq n k).card : ℝ) * (2 * r k) ^ m by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_congr rfl fun q hq ↦ by
        have hqk := mem_linFormShellEq.mp hq
        rw [hvolA q (one_le_linFormSupNorm_iff.mp (hqk.symm ▸ (Finset.mem_Icc.mp hk).1)), hqk]]
    exact mul_le_mul_of_nonneg_right (card_linFormShellEq_ge hn) (by have := hr k; positivity)
  obtain ⟨K, hK_pos, hK⟩ := sum_dep_overlap_error_le hn hm hnm r hr
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_sum_Icc_atTop_of_not_summable (fun k ↦ by have := hr k; positivity)
      hdiv).eventually_ge_atTop (1 : ℝ))
  refine ⟨(16 : ℝ) ^ m + (2 : ℝ) ^ m * K, by positivity, Q₀, fun Q hQ ↦ ?_⟩
  let S := linFormShellLe n Q; let M_Q : ℝ := ∑ q ∈ S, volume.real (A q)
  have hMQ_ge1 : 1 ≤ M_Q := (hQ₀ Q hQ).trans (hsum_lb Q)
  let E : (Fin n → ℤ) → (Fin n → ℤ) → ℝ := fun q₁ q₂ ↦
    if linFormDep q₁ q₂ then (Nat.gcd (linFormGcd q₁) (linFormGcd q₂) : ℝ) ^ m *
      min ((2 * r (linFormSupNorm q₁)) ^ m / (linFormGcd q₁ : ℝ) ^ m)
          ((2 * r (linFormSupNorm q₂)) ^ m / (linFormGcd q₂ : ℝ) ^ m) else 0
  have hpair_le : ∀ q₁ ∈ S, ∀ q₂ ∈ S, volume.real (A q₁ ∩ A q₂) ≤
      (16 : ℝ) ^ m * volume.real (A q₁) * volume.real (A q₂) + (2 : ℝ) ^ m * E q₁ q₂ :=
    fun q₁ hq₁ q₂ hq₂ ↦ by
      have hq₁_ne : q₁ ≠ 0 := one_le_linFormSupNorm_iff.mp (mem_linFormShellLe.mp hq₁).1
      have hq₂_ne : q₂ ≠ 0 := one_le_linFormSupNorm_iff.mp (mem_linFormShellLe.mp hq₂).1
      by_cases hdep : linFormDep q₁ q₂
      · calc volume.real (A q₁ ∩ A q₂)
            ≤ (16 : ℝ) ^ m * (2 * r (linFormSupNorm q₁)) ^ m * (2 * r (linFormSupNorm q₂)) ^ m +
                (2 : ℝ) ^ m * (Nat.gcd (linFormGcd q₁) (linFormGcd q₂) : ℝ) ^ m *
                  min ((2 * r (linFormSupNorm q₁)) ^ m / (linFormGcd q₁ : ℝ) ^ m)
                    ((2 * r (linFormSupNorm q₂)) ^ m / (linFormGcd q₂ : ℝ) ^ m) :=
              volume_real_linFormBallSet_inter_le_of_dep hq₁_ne hq₂_ne hdep _ _ (hr _) (hr _)
          _ = (16 : ℝ) ^ m * volume.real (A q₁) * volume.real (A q₂) + (2 : ℝ) ^ m * E q₁ q₂ := by
              dsimp only [E]; rw [ite_eq_left hdep, hvolA q₁ hq₁_ne, hvolA q₂ hq₂_ne]; ring
      · rw [show E q₁ q₂ = 0 from ite_eq_right hdep, mul_zero, add_zero]
        have hdet : ∃ i₁ i₂ : Fin n, q₁ i₁ * q₂ i₂ - q₁ i₂ * q₂ i₁ ≠ 0 := by
          dsimp only [linFormDep] at hdep; push Not at hdep
          obtain ⟨i₁, i₂, hne⟩ := hdep; exact ⟨i₁, i₂, sub_ne_zero.mpr hne⟩
        rw [volume_real_linFormBallSet_inter_of_det_ne_zero hdet _ _ (hr _) (hr _)]
        have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        have hnn : 0 ≤ volume.real (A q₁) * volume.real (A q₂) :=
          mul_nonneg measureReal_nonneg measureReal_nonneg
        nlinarith
  have herr : ∑ q₁ ∈ S, ∑ q₂ ∈ S, (2 : ℝ) ^ m * E q₁ q₂ ≤ (2 : ℝ) ^ m * (K * M_Q ^ 2) := by
    rw [show ∑ q₁ ∈ S, ∑ q₂ ∈ S, (2 : ℝ) ^ m * E q₁ q₂ =
        (2 : ℝ) ^ m * ∑ q₁ ∈ S, ∑ q₂ ∈ S, E q₁ q₂ by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm]
    exact mul_le_mul_of_nonneg_left (((hK Q).trans (mul_le_mul_of_nonneg_left (hsum_lb Q)
      hK_pos.le)).trans (mul_le_mul_of_nonneg_left (by nlinarith : M_Q ≤ M_Q ^ 2) hK_pos.le))
      (by positivity)
  calc ∑ q₁ ∈ S, ∑ q₂ ∈ S, volume.real (A q₁ ∩ A q₂)
      ≤ (∑ q₁ ∈ S, ∑ q₂ ∈ S, (16 : ℝ) ^ m * volume.real (A q₁) * volume.real (A q₂)) +
          (∑ q₁ ∈ S, ∑ q₂ ∈ S, (2 : ℝ) ^ m * E q₁ q₂) := by
        simp_rw [← sum_add_distrib]
        exact sum_le_sum fun q₁ hq₁ ↦ sum_le_sum fun q₂ hq₂ ↦ hpair_le q₁ hq₁ q₂ hq₂
    _ ≤ ((16 : ℝ) ^ m + (2 : ℝ) ^ m * K) * M_Q ^ 2 := by
        rw [sum_const_mul_mul_eq S ((16 : ℝ) ^ m) (fun q ↦ volume.real (A q))]; linarith

end QuasiIndepAverage

/-! ### Small-Dimension Cases $(n, m) = (1, 2)$ and $(n, m) = (2, 1)$ -/

section SmallDimensions

private lemma sum_antitone_mul_gcd_sq_le {b : ℕ → ℝ} (hb_nn : ∀ k, 0 ≤ b k)
    (hb_anti : AntitoneOn b (Set.Ici 1)) (Q : ℕ) :
    ∑ k ∈ Finset.Icc 1 Q, b k * ∑ t ∈ Finset.Icc 1 k, (Nat.gcd t k : ℝ) ^ 2 ≤
      8 * ∑ j ∈ Finset.Icc 1 Q, (j : ℝ) ^ 2 * b j := by
  have hdiv_rw : ∀ k ∈ Finset.Icc 1 Q, b k * ∑ t ∈ Finset.Icc 1 k, (Nat.gcd t k : ℝ) ^ 2 =
        ∑ m ∈ Finset.Icc 1 Q,
          if m ∣ k then ((k / m : ℕ) : ℝ) ^ 2 * b k * (m.totient : ℝ) else 0 := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [Nat.sum_Icc_gcd_pow_eq_sum_divisors_real k 2 hk1,
      ← Nat.sum_div_divisors k (fun d ↦ (d : ℝ) ^ 2 * ((k / d).totient : ℝ)), mul_sum,
      ← sum_filter, show (Finset.Icc 1 Q).filter (fun m ↦ m ∣ k) = k.divisors by
        ext m; simp only [Nat.mem_divisors, mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨_, hm⟩ ↦ ⟨hm, by omega⟩, fun ⟨hm, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hm hk1,
          (Nat.le_of_dvd hk1 hm).trans (Finset.mem_Icc.mp hk).2⟩, hm⟩⟩]
    exact sum_congr rfl fun m hm ↦ by
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hm) (by omega)]; ring
  have hblock : ∀ m ∈ Finset.Icc 1 Q, ∑ d ∈ Finset.Icc 1 (Q / m), (d : ℝ) ^ 2 * b (d * m) ≤
        (4 / (m : ℝ) ^ 3) * ∑ j ∈ Finset.Icc 1 Q, (j : ℝ) ^ 2 * b j := fun m hm ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1; have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hterm_blk : ∀ d ∈ Finset.Icc 1 (Q / m), (d : ℝ) ^ 2 * b (d * m) ≤ (4 / (m : ℝ) ^ 3) *
          ∑ j ∈ Finset.Icc ((d - 1) * m + 1) (d * m), (j : ℝ) ^ 2 * b j := fun d hd ↦ by
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1; have hdm1 : 1 ≤ d * m := Nat.mul_pos hd1 hm1
      have hsum_j2 : (m : ℝ) ^ 3 * (d : ℝ) ^ 2 / 4 ≤
          ∑ j ∈ Finset.Icc ((d - 1) * m + 1) (d * m), (j : ℝ) ^ 2 := by
        rcases eq_or_lt_of_le hd1 with rfl | hd2
        · have h6 : ∀ N : ℕ, 2 * (N : ℝ) ^ 3 ≤ 6 * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 2 := by
            intro N; induction N with
            | zero => simp
            | succ a ih =>
              rw [show Finset.Icc 1 (a + 1) = insert (a + 1) (Finset.Icc 1 a) by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                sum_insert (by simp)]
              push_cast; have ha_nn : (0 : ℝ) ≤ a := Nat.cast_nonneg a; nlinarith
          simp only [Nat.sub_self, zero_mul, zero_add, one_mul, Nat.cast_one, one_pow, mul_one]
          have hm3_nn : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
          linarith [h6 m]
        · have hcard : (Finset.Icc ((d - 1) * m + 1) (d * m)).card = m := by
            rw [Nat.card_Icc]
            have hdm : d * m = (d - 1) * m + m := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hd1]
            omega
          calc (m : ℝ) ^ 3 * (d : ℝ) ^ 2 / 4
              = ∑ _j ∈ Finset.Icc ((d - 1) * m + 1) (d * m), ((m : ℝ) * (d : ℝ) / 2) ^ 2 := by
                rw [sum_const, hcard, nsmul_eq_mul]; ring
            _ ≤ ∑ j ∈ Finset.Icc ((d - 1) * m + 1) (d * m), (j : ℝ) ^ 2 :=
                sum_le_sum fun j hj ↦ by
                  have hj_ge : (d - 1) * m + 1 ≤ j := (Finset.mem_Icc.mp hj).1
                  have h2j : d * m ≤ 2 * j := by
                    calc d * m ≤ 2 * (d - 1) * m := Nat.mul_le_mul_right m (by omega)
                      _ = 2 * ((d - 1) * m) := by ring
                      _ ≤ 2 * j := Nat.mul_le_mul_left 2 (by omega)
                  have hR : (m : ℝ) * (d : ℝ) / 2 ≤ (j : ℝ) := by
                    have : (d : ℝ) * (m : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast h2j
                    linarith
                  nlinarith [show (0 : ℝ) ≤ (m : ℝ) * (d : ℝ) / 2 by positivity]
      have h4 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hsum_j2 (hb_nn _)).trans
        ((sum_mul _ _ _).trans_le (sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
          (hb_anti (Set.mem_Ici.mpr (le_trans (Nat.le_add_left 1 _) (Finset.mem_Icc.mp hj).1))
            (Set.mem_Ici.mpr hdm1) (Finset.mem_Icc.mp hj).2) (sq_nonneg _))))
        (show (0 : ℝ) ≤ 4 / (m : ℝ) ^ 3 by positivity)
      rwa [show 4 / (m : ℝ) ^ 3 * ((m : ℝ) ^ 3 * (d : ℝ) ^ 2 / 4 * b (d * m)) =
        (d : ℝ) ^ 2 * b (d * m) by field_simp [hmR.ne']] at h4
    have hdisj_blk : ((Finset.Icc 1 (Q / m) : Set ℕ)).PairwiseDisjoint
        fun d ↦ Finset.Icc ((d - 1) * m + 1) (d * m) := fun d₁ _ d₂ _ hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro j hj₁ hj₂
      have h1 := Finset.mem_Icc.mp hj₁; have h2 := Finset.mem_Icc.mp hj₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Nat.mul_le_mul_right m (by omega : d₁ ≤ d₂ - 1); omega
      · have := Nat.mul_le_mul_right m (by omega : d₂ ≤ d₁ - 1); omega
    have hsub_Q : (Finset.Icc 1 (Q / m)).biUnion
        (fun d ↦ Finset.Icc ((d - 1) * m + 1) (d * m)) ⊆ Finset.Icc 1 Q := fun j hj ↦ by
      obtain ⟨d, hd, hjd⟩ := mem_biUnion.mp hj
      exact Finset.mem_Icc.mpr ⟨le_trans (Nat.le_add_left 1 _) (Finset.mem_Icc.mp hjd).1,
        (Finset.mem_Icc.mp hjd).2.trans
          ((Nat.mul_le_mul_right m (Finset.mem_Icc.mp hd).2).trans (Nat.div_mul_le_self Q m))⟩
    calc ∑ d ∈ Finset.Icc 1 (Q / m), (d : ℝ) ^ 2 * b (d * m)
        ≤ (4 / (m : ℝ) ^ 3) * ∑ j ∈ (Finset.Icc 1 (Q / m)).biUnion
            (fun d ↦ Finset.Icc ((d - 1) * m + 1) (d * m)), (j : ℝ) ^ 2 * b j := by
          rw [sum_biUnion hdisj_blk, mul_sum]; exact sum_le_sum hterm_blk
      _ ≤ (4 / (m : ℝ) ^ 3) * ∑ j ∈ Finset.Icc 1 Q, (j : ℝ) ^ 2 * b j :=
          mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub_Q fun j _ _ ↦
            mul_nonneg (sq_nonneg _) (hb_nn j)) (by positivity)
  set J : ℝ := ∑ j ∈ Finset.Icc 1 Q, (j : ℝ) ^ 2 * b j
  have hJ_nn : 0 ≤ J := sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (hb_nn _)
  calc ∑ k ∈ Finset.Icc 1 Q, b k * ∑ t ∈ Finset.Icc 1 k, (Nat.gcd t k : ℝ) ^ 2
      = ∑ m ∈ Finset.Icc 1 Q, (m.totient : ℝ) *
          ∑ d ∈ Finset.Icc 1 (Q / m), (d : ℝ) ^ 2 * b (d * m) := by
        rw [sum_congr rfl hdiv_rw, sum_comm]
        refine sum_congr rfl fun m hm ↦ ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        rw [← sum_filter, show (Finset.Icc 1 Q).filter (fun k ↦ m ∣ k) =
            (Finset.Icc 1 (Q / m)).image (· * m) by
          ext k; simp only [mem_filter, Finset.mem_image, Finset.mem_Icc]
          refine ⟨fun ⟨⟨hk1, hkQ⟩, hm_k⟩ ↦ ⟨k / m, ⟨Nat.div_pos (Nat.le_of_dvd hk1 hm_k) hm1,
            Nat.div_le_div_right hkQ⟩, Nat.div_mul_cancel hm_k⟩, fun ⟨d, ⟨hd1, hdQ⟩, hdk⟩ ↦
            ⟨⟨hdk ▸ Nat.mul_pos hd1 hm1, hdk ▸ (Nat.mul_le_mul_right m hdQ).trans
              (Nat.div_mul_le_self Q m)⟩, hdk ▸ dvd_mul_left m d⟩⟩,
          sum_image fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_right hm1 h, mul_sum]
        exact sum_congr rfl fun d _ ↦ by rw [Nat.mul_div_cancel d hm1]; ring
    _ ≤ ∑ m ∈ Finset.Icc 1 Q, ((m : ℝ) * (4 / (m : ℝ) ^ 3)) * J := sum_le_sum fun m hm ↦ by
          rw [mul_assoc]; exact mul_le_mul (by exact_mod_cast Nat.totient_le m) (hblock m hm)
            (sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (hb_nn _)) (Nat.cast_nonneg m)
    _ = (4 * ∑ m ∈ Finset.Icc 1 Q, (1 : ℝ) / (m : ℝ) ^ 2) * J := by
        rw [← sum_mul]; refine congrArg (· * J) ?_; rw [mul_sum]
        exact sum_congr rfl fun m hm ↦ by
          have hmR : (m : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
          field_simp [hmR]
    _ ≤ 8 * J := by
        linarith [mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le_two Q) (by norm_num : (0 : ℝ) ≤ 4)) hJ_nn]

/-- Quasi-independence on average in dimension $(n, m) = (1, 2)$ under antitonicity and decay
$b_k \le 1 / (4 k^3)$, with radii $r_k = k \sqrt{b_k}$. -/
theorem exists_quasiIndep_linFormBallSet_two_one (c : ℕ → Fin 2 → ℝ) (b : ℕ → ℝ)
    (hb_nn : ∀ k, 0 ≤ b k) (hb_anti : AntitoneOn b (Set.Ici 1))
    (hb_le : ∀ k ≥ 1, b k ≤ 1 / (4 * (k : ℝ) ^ 3))
    (hdiv : ¬ Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * b k)) :
    let r : ℕ → ℝ := fun k ↦ (k : ℝ) * Real.sqrt (b k)
    ∃ C > 0, ∃ Q₀ : ℕ, ∀ Q ≥ Q₀, ∑ q₁ ∈ linFormShellLe 1 Q, ∑ q₂ ∈ linFormShellLe 1 Q,
        volume.real (linFormBallSet 1 2 q₁ (c (linFormSupNorm q₁)) (r (linFormSupNorm q₁)) ∩
            linFormBallSet 1 2 q₂ (c (linFormSupNorm q₂)) (r (linFormSupNorm q₂))) ≤
        C * (∑ q ∈ linFormShellLe 1 Q, volume.real (linFormBallSet 1 2 q (c (linFormSupNorm q))
            (r (linFormSupNorm q)))) ^ 2 := by
  intro r
  have hr_nn : ∀ k, 0 ≤ r k := fun k ↦ mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _)
  have hr_le : ∀ k ≥ 1, 2 * r k ≤ 1 := fun k hk ↦ by
    have hsq : (2 * r k) ^ 2 ≤ 1 ^ 2 := by
      calc (2 * r k) ^ 2 = 4 * (k : ℝ) ^ 2 * b k := by
            dsimp only [r]; rw [mul_pow, mul_pow, Real.sq_sqrt (hb_nn k)]; ring
        _ ≤ 4 * (k : ℝ) ^ 2 * (1 / (4 * (k : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_left (hb_le k hk) (by positivity)
        _ = 1 / (k : ℝ) := by field_simp [show (k : ℝ) ≠ 0 by positivity]
        _ ≤ 1 ^ 2 := by rw [one_pow, div_le_one (by positivity)]; exact_mod_cast hk
    nlinarith [hr_nn k]
  let A : (Fin 1 → ℤ) → Set (Fin 1 × Fin 2 → ℝ) := fun q ↦
    linFormBallSet 1 2 q (c (linFormSupNorm q)) (r (linFormSupNorm q))
  have hvolA : ∀ q : Fin 1 → ℤ, q ≠ 0 →
      volume.real (A q) = 4 * ((q 0).natAbs : ℝ) ^ 2 * b (q 0).natAbs := fun q hq ↦ by
    rw [volume_real_linFormBallSet_eq hq _ (hr_nn _), linFormSupNorm_fin_one q,
      min_eq_left (hr_le _ (linFormSupNorm_fin_one q ▸ one_le_linFormSupNorm_iff.mpr hq))]
    dsimp only [r]; rw [mul_pow, mul_pow, Real.sq_sqrt (hb_nn _)]; ring
  have hMQ_eq : ∀ Q : ℕ, ∑ q ∈ linFormShellLe 1 Q, volume.real (A q) =
      8 * ∑ k ∈ Finset.Icc 1 Q, (k : ℝ) ^ 2 * b k := fun Q ↦ by
    rw [sum_congr rfl fun q hq ↦ hvolA q
        (one_le_linFormSupNorm_iff.mp (mem_linFormShellLe.mp hq).1),
      sum_linFormShellLe_one fun k ↦ 4 * (k : ℝ) ^ 2 * b k, mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_sum_Icc_atTop_of_not_summable (fun k ↦ mul_nonneg (sq_nonneg _) (hb_nn k))
      hdiv).eventually_ge_atTop (1 : ℝ))
  refine ⟨256 + 128, by norm_num, Q₀, fun Q hQ ↦ ?_⟩
  let S := linFormShellLe 1 Q; let M_Q : ℝ := ∑ q ∈ S, volume.real (A q)
  have hMQ_ge1 : 1 ≤ M_Q := by
    change 1 ≤ ∑ q ∈ linFormShellLe 1 Q, volume.real (A q); rw [hMQ_eq Q]; linarith [hQ₀ Q hQ]
  let E : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℝ := fun q₁ q₂ ↦
    if linFormDep q₁ q₂ then (Nat.gcd (linFormGcd q₁) (linFormGcd q₂) : ℝ) ^ 2 *
      min ((2 * r (linFormSupNorm q₁)) ^ 2 / (linFormGcd q₁ : ℝ) ^ 2)
          ((2 * r (linFormSupNorm q₂)) ^ 2 / (linFormGcd q₂ : ℝ) ^ 2) else 0
  have hpair : ∀ q₁ ∈ S, ∀ q₂ ∈ S, volume.real (A q₁ ∩ A q₂) ≤
      256 * volume.real (A q₁) * volume.real (A q₂) + 4 * E q₁ q₂ := fun q₁ hq₁ q₂ hq₂ ↦ by
    have hq₁_ne : q₁ ≠ 0 := one_le_linFormSupNorm_iff.mp (mem_linFormShellLe.mp hq₁).1
    have hq₂_ne : q₂ ≠ 0 := one_le_linFormSupNorm_iff.mp (mem_linFormShellLe.mp hq₂).1
    have hdep : linFormDep q₁ q₂ := fun i₁ i₂ ↦ by rw [Fin.eq_zero i₁, Fin.eq_zero i₂]
    have hvol_sq : ∀ q : Fin 1 → ℤ, q ≠ 0 →
        (2 * r (linFormSupNorm q)) ^ 2 = volume.real (A q) := fun q hq ↦ by
      rw [hvolA q hq, linFormSupNorm_fin_one q]
      dsimp only [r]; rw [mul_pow, mul_pow, Real.sq_sqrt (hb_nn _)]; ring
    calc volume.real (A q₁ ∩ A q₂)
        ≤ (16 : ℝ) ^ 2 * (2 * r (linFormSupNorm q₁)) ^ 2 * (2 * r (linFormSupNorm q₂)) ^ 2 +
            (2 : ℝ) ^ 2 * (Nat.gcd (linFormGcd q₁) (linFormGcd q₂) : ℝ) ^ 2 *
              min ((2 * r (linFormSupNorm q₁)) ^ 2 / (linFormGcd q₁ : ℝ) ^ 2)
                ((2 * r (linFormSupNorm q₂)) ^ 2 / (linFormGcd q₂ : ℝ) ^ 2) :=
          volume_real_linFormBallSet_inter_le_of_dep hq₁_ne hq₂_ne hdep _ _ (hr_nn _) (hr_nn _)
      _ = 256 * volume.real (A q₁) * volume.real (A q₂) + 4 * E q₁ q₂ := by
          dsimp only [E]; rw [ite_eq_left hdep, ← hvol_sq q₁ hq₁_ne, ← hvol_sq q₂ hq₂_ne]; ring
  have hE_le : ∑ q₁ ∈ S, ∑ q₂ ∈ S, E q₁ q₂ ≤ 32 * M_Q := by
    have h1 := sum_dep_overlap_symm_le (n := 1) (m := 2) r hr_nn Q
    have hrw : ∑ q₁ ∈ S, (2 * r (linFormSupNorm q₁)) ^ 2 * ∑ t ∈ Finset.Icc 1 (linFormGcd q₁),
            ((Nat.gcd t (linFormGcd q₁) : ℝ) / (linFormGcd q₁ : ℝ)) ^ 2 =
        8 * ∑ k ∈ Finset.Icc 1 Q, b k * ∑ t ∈ Finset.Icc 1 k, (Nat.gcd t k : ℝ) ^ 2 := by
      have hcongr : ∑ q₁ ∈ S, (2 * r (linFormSupNorm q₁)) ^ 2 *
              ∑ t ∈ Finset.Icc 1 (linFormGcd q₁),
                ((Nat.gcd t (linFormGcd q₁) : ℝ) / (linFormGcd q₁ : ℝ)) ^ 2 =
          ∑ q₁ ∈ S, 4 * (b (q₁ 0).natAbs *
            ∑ t ∈ Finset.Icc 1 (q₁ 0).natAbs, (Nat.gcd t (q₁ 0).natAbs : ℝ) ^ 2) :=
        sum_congr rfl fun q₁ hq₁ ↦ by
          have hk1 : 1 ≤ (q₁ 0).natAbs :=
            linFormSupNorm_fin_one q₁ ▸ (mem_linFormShellLe.mp hq₁).1
          have hkR : ((q₁ 0).natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [linFormSupNorm_fin_one q₁, linFormGcd_fin_one q₁]; dsimp only [r]
          simp_rw [div_pow, ← Finset.sum_div, mul_pow, Real.sq_sqrt (hb_nn _)]
          field_simp [hkR]; ring
      rw [hcongr, sum_linFormShellLe_one fun k ↦
        4 * (b k * ∑ t ∈ Finset.Icc 1 k, (Nat.gcd t k : ℝ) ^ 2), ← mul_sum]; ring
    have hM_eq' : M_Q = 8 * ∑ j ∈ Finset.Icc 1 Q, (j : ℝ) ^ 2 * b j := hMQ_eq Q
    linarith [h1, hrw, sum_antitone_mul_gcd_sq_le hb_nn hb_anti Q, hM_eq']
  have herr_M : ∑ q₁ ∈ S, ∑ q₂ ∈ S, 4 * E q₁ q₂ ≤ 128 * M_Q ^ 2 := by
    rw [show ∑ q₁ ∈ S, ∑ q₂ ∈ S, 4 * E q₁ q₂ = 4 * ∑ q₁ ∈ S, ∑ q₂ ∈ S, E q₁ q₂ by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm]
    nlinarith [hE_le, hMQ_ge1]
  calc ∑ q₁ ∈ S, ∑ q₂ ∈ S, volume.real (A q₁ ∩ A q₂)
      ≤ (∑ q₁ ∈ S, ∑ q₂ ∈ S, 256 * volume.real (A q₁) * volume.real (A q₂)) +
          (∑ q₁ ∈ S, ∑ q₂ ∈ S, 4 * E q₁ q₂) := by
        simp_rw [← sum_add_distrib]
        exact sum_le_sum fun q₁ hq₁ ↦ sum_le_sum fun q₂ hq₂ ↦ hpair q₁ hq₁ q₂ hq₂
    _ ≤ (256 + 128) * M_Q ^ 2 := by
        rw [sum_const_mul_mul_eq S 256 (fun q ↦ volume.real (A q))]; linarith [herr_M]

/-- Full-measure primitive $\limsup$ theorem in dimension $(n, m) = (2, 1)$ via pairwise
independence on upper-half-plane primitive vectors and the pairwise independent second
Borel--Cantelli theorem. -/
theorem volume_limsup_primitive_one_two_eq_one (c : ℕ → Fin 1 → ℝ) (r : ℕ → ℝ)
    (hr : ∀ k, 0 ≤ r k) (hdiv : ¬ Summable (fun k : ℕ ↦ (k.totient : ℝ) * min (2 * r k) 1)) :
    volume (⋂ Q : ℕ, ⋃ (q : Fin 2 → ℤ)
      (_ : Q ≤ linFormSupNorm q ∧ Nat.gcd (q 0).natAbs (q 1).natAbs = 1),
      linFormBallSet 2 1 q (c (linFormSupNorm q)) (r (linFormSupNorm q))) = 1 := by
  classical
  let U : Set (Fin 2 → ℤ) := {q | Nat.gcd (q 0).natAbs (q 1).natAbs = 1 ∧
    (0 < q 1 ∨ (q 1 = 0 ∧ q 0 = 1))}
  have hU_ne : ∀ q ∈ U, q ≠ 0 := fun q hq h0 ↦ by have := hq.1; rw [h0] at this; simp at this
  have hU_det : ∀ q₁ ∈ U, ∀ q₂ ∈ U, q₁ ≠ q₂ →
      ∃ i₁ i₂ : Fin 2, q₁ i₁ * q₂ i₂ - q₁ i₂ * q₂ i₁ ≠ 0 := fun q₁ hq₁ q₂ hq₂ hne ↦ by
    by_contra! hdep
    obtain ⟨v, ε₁, ε₂, _, _, hε₁, hε₂, hq₁_eq, hq₂_eq⟩ := exists_primitive_proportional_of_dep
      (hU_ne q₁ hq₁) (hU_ne q₂ hq₂) fun i₁ i₂ ↦ sub_eq_zero.mp (hdep i₁ i₂)
    have hs1 : ∀ i, q₁ i = ε₁ * v i := fun i ↦ by
      have h := hq₁_eq i; rw [linFormGcd_fin_two, hq₁.1] at h; simpa using h
    have hs2 : ∀ i, q₂ i = ε₂ * v i := fun i ↦ by
      have h := hq₂_eq i; rw [linFormGcd_fin_two, hq₂.1] at h; simpa using h
    have hpm : q₁ = q₂ ∨ q₁ = -q₂ := by
      rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
      · exact Or.inl (funext fun i ↦ by rw [hs1 i, hs2 i])
      · exact Or.inr (funext fun i ↦ by simp [hs1 i, hs2 i])
      · exact Or.inr (funext fun i ↦ by simp [hs1 i, hs2 i])
      · exact Or.inl (funext fun i ↦ by rw [hs1 i, hs2 i])
    rcases hpm with rfl | hneg
    · exact hne rfl
    · have h0 : q₁ 0 = -q₂ 0 := congrFun hneg 0
      have h1 : q₁ 1 = -q₂ 1 := congrFun hneg 1
      rcases hq₁.2 with h1p | ⟨_, _⟩ <;> rcases hq₂.2 with h2p | ⟨_, _⟩ <;> omega
  have : Infinite U := Infinite.of_injective (fun n : ℕ ↦
      ⟨fun i ↦ if i = 0 then (n : ℤ) else 1, ⟨by simp, Or.inl (by norm_num)⟩⟩) fun a b hab ↦ by
    have hv := congrFun (congrArg Subtype.val hab) 0; simp only [Fin.isValue, ↓reduceIte] at hv
    exact_mod_cast hv
  obtain ⟨e⟩ : Nonempty (ℕ ≃ U) := nonempty_equiv_of_countable
  let I : Set (Fin 2 × Fin 1 → ℝ) := Set.Icc (0 : Fin 2 × Fin 1 → ℝ) 1
  let μ : Measure (Fin 2 × Fin 1 → ℝ) := volume.restrict I
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_iff.mpr (by simp [μ, I, volume_Icc_zero_one])
  let A : (Fin 2 → ℤ) → Set (Fin 2 × Fin 1 → ℝ) := fun q ↦
    linFormBallSet 2 1 q (c (linFormSupNorm q)) (r (linFormSupNorm q))
  have hμA : ∀ q, μ (A q) = volume (A q) := fun q ↦ by
    rw [Measure.restrict_apply (measurableSet_linFormBallSet 2 1 _ _ _),
      Set.inter_eq_left.mpr (linFormBallSet_subset_Icc 2 1 _ _ _)]
  let E : ℕ → Set (Fin 2 × Fin 1 → ℝ) := fun k ↦ A (e k).1
  have hE_meas : ∀ k, MeasurableSet (E k) := fun _ ↦ measurableSet_linFormBallSet 2 1 _ _ _
  have hE_indep : Pairwise (fun i j ↦ ProbabilityTheory.IndepSet (E i) (E j) μ) := fun i j hij ↦ by
    change ProbabilityTheory.IndepSet (E i) (E j) μ
    rw [ProbabilityTheory.indepSet_iff_measure_inter_eq_mul (hE_meas i) (hE_meas j) μ,
      Measure.restrict_apply ((hE_meas i).inter (hE_meas j)),
      Set.inter_eq_left.mpr (Set.inter_subset_left.trans (linFormBallSet_subset_Icc 2 1 _ _ _)),
      hμA, hμA]
    exact volume_linFormBallSet_inter_of_det_ne_zero
      (hU_det _ (e i).2 _ (e j).2 fun h ↦ hij (e.injective (Subtype.ext h))) _ _ (hr _) (hr _)
  have hE_div : ¬ Summable (fun k : ℕ ↦ μ.real (E k)) := fun hsum ↦ by
    have hsumU : Summable (fun u : U ↦ μ.real (A u.1)) := e.summable_iff.mp hsum
    have hmkU : ∀ {d a : ℕ}, a < d → d.Coprime a →
        (fun i : Fin 2 ↦ if i = 0 then (a : ℤ) else (d : ℤ)) ∈ U := fun {d a} _ hcop ↦
      ⟨by simp [Nat.gcd_comm, hcop.gcd_eq_one], Or.inl (by change (0 : ℤ) < (d : ℤ); omega)⟩
    let B : ℕ → Finset U := fun d ↦
      ((Finset.range d).filter fun a ↦ d.Coprime a).attach.image fun a ↦
        ⟨fun i ↦ if i = 0 then (a.1 : ℤ) else (d : ℤ),
          hmkU (Finset.mem_range.mp (mem_filter.mp a.2).1) (mem_filter.mp a.2).2⟩
    have hB_sum : ∀ d : ℕ, (d.totient : ℝ) * min (2 * r d) 1 ≤ ∑ u ∈ B d, μ.real (A u.1) :=
      fun d ↦ by
        rcases eq_or_ne d 0 with rfl | _
        · rw [Nat.totient_zero, Nat.cast_zero, zero_mul]
          exact sum_nonneg fun _ _ ↦ measureReal_nonneg
        let f : {a // a ∈ (Finset.range d).filter fun a ↦ d.Coprime a} → U := fun a ↦
          ⟨fun i ↦ if i = 0 then (a.1 : ℤ) else (d : ℤ),
            hmkU (Finset.mem_range.mp (mem_filter.mp a.2).1) (mem_filter.mp a.2).2⟩
        rw [show ∑ u ∈ B d, μ.real (A u.1) =
            ∑ a ∈ ((Finset.range d).filter fun a ↦ d.Coprime a).attach, μ.real (A (f a).1) from
          sum_image fun a _ b _ hab ↦ Subtype.ext (by
            have hv := congrFun (congrArg Subtype.val hab) 0
            simp only [Fin.isValue, ↓reduceIte] at hv; exact_mod_cast hv)]
        have hterm : ∀ a : {a // a ∈ (Finset.range d).filter fun a ↦ d.Coprime a},
            μ.real (A (f a).1) = min (2 * r d) 1 := fun a ↦ by
          have ha_lt : a.1 < d := Finset.mem_range.mp (mem_filter.mp a.2).1
          have hsup : linFormSupNorm (f a).1 = d := by
            rw [linFormSupNorm_fin_two]
            simp [f, max_eq_right ha_lt.le]
          rw [Measure.real_def, hμA, volume_linFormBallSet_eq (hU_ne _ (f a).2) _ (hr _),
            hsup, pow_one, ENNReal.toReal_ofReal (le_min (by have := hr d; positivity) zero_le_one)]
        simp_rw [hterm]; rw [sum_const, card_attach, nsmul_eq_mul]; exact le_rfl
    have hB_disj : ∀ (F : Finset ℕ), (F : Set ℕ).PairwiseDisjoint B := fun F d₁ _ d₂ _ hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro u hu₁ hu₂
      obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨a₂, _, hEq⟩ := Finset.mem_image.mp hu₂
      have h1 := congrFun (congrArg Subtype.val hEq) 1; simp at h1; exact hne h1.symm
    exact hdiv (Summable.of_nonneg_of_le (fun d ↦ by
      have := hr d; exact mul_nonneg (Nat.cast_nonneg _) (le_min (by positivity) zero_le_one))
      hB_sum (summable_of_sum_le (fun _ ↦ sum_nonneg fun _ _ ↦ measureReal_nonneg) fun F ↦
        by rw [← sum_biUnion (hB_disj F)]
           exact hsumU.sum_le_tsum (F.biUnion B) fun _ _ ↦ measureReal_nonneg))
  have hlim_one : μ (limsup E atTop) = 1 :=
    ProbabilityTheory.measure_limsup_eq_one_of_pairwise_indepSet_of_not_summable
      hE_meas hE_indep hE_div
  let Target : Set (Fin 2 × Fin 1 → ℝ) := ⋂ Q : ℕ, ⋃ (q : Fin 2 → ℤ)
    (_ : Q ≤ linFormSupNorm q ∧ Nat.gcd (q 0).natAbs (q 1).natAbs = 1), A q
  have hsub : limsup E atTop ⊆ Target := fun x hx ↦ by
    rw [mem_limsup_iff_frequently_mem, Filter.frequently_atTop] at hx
    rw [Set.mem_iInter]; intro Q
    have hfin : {k : ℕ | linFormSupNorm (e k).1 < Q}.Finite := by
      have hbox : {q : Fin 2 → ℤ | linFormSupNorm q < Q}.Finite :=
        (linFormShellLe 2 Q ∪ {0}).finite_toSet.subset fun q (hq : _ < Q) ↦ by
          simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union, Finset.mem_coe,
            mem_linFormShellLe, Set.mem_singleton_iff]
          by_cases h0 : q = 0
          · exact Or.inr h0
          · exact Or.inl ⟨one_le_linFormSupNorm_iff.mpr h0, hq.le⟩
      exact hbox.preimage (Subtype.val_injective.comp e.injective).injOn
    obtain ⟨k, hk_ge, hxk⟩ := hx (hfin.toFinset.sup id + 1)
    have hk_not : ¬ linFormSupNorm (e k).1 < Q := fun hlt ↦ by
      have hle : k ≤ hfin.toFinset.sup id := le_sup (f := id) (hfin.mem_toFinset.mpr hlt); omega
    exact Set.mem_iUnion₂.mpr ⟨(e k).1, ⟨not_lt.mp hk_not, (e k).2.1⟩, hxk⟩
  have hTarget_sub : Target ⊆ I :=
    (Set.iInter_subset _ 0).trans (Set.iUnion₂_subset fun _ _ ↦ linFormBallSet_subset_Icc 2 1 _ _ _)
  have hμTarget_eq : μ Target = volume Target := by
    have hmeas : MeasurableSet Target := MeasurableSet.iInter fun _ ↦
      MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_linFormBallSet 2 1 _ _ _
    rw [Measure.restrict_apply hmeas, Set.inter_eq_left.mpr hTarget_sub]
  exact le_antisymm ((measure_mono hTarget_sub).trans_eq volume_Icc_zero_one)
    (by rw [← hμTarget_eq, ← hlim_one]; exact measure_mono hsub)

end SmallDimensions

/-! ### Concrete Khintchine-Scale Instantiations -/

section ConcreteApplications
/-- Unconditional Khintchine-scale instantiation of `exists_quasiIndep_linFormBallSet` in dimension
$(n, m) = (2, 2)$ ($nm = 4 > 2$) for the harmonic radii $r_k = 1 / (2 (k + 1))$. -/
theorem exists_quasiIndep_linFormBallSet_two_two_harmonic (c : ℕ → Fin 2 → ℝ) :
    let r : ℕ → ℝ := fun k ↦ 1 / (2 * ((k : ℝ) + 1))
    ∃ C > 0, ∃ Q₀ : ℕ, ∀ Q ≥ Q₀, ∑ q₁ ∈ linFormShellLe 2 Q, ∑ q₂ ∈ linFormShellLe 2 Q,
        volume.real (linFormBallSet 2 2 q₁ (c (linFormSupNorm q₁)) (r (linFormSupNorm q₁)) ∩
            linFormBallSet 2 2 q₂ (c (linFormSupNorm q₂)) (r (linFormSupNorm q₂))) ≤
        C * (∑ q ∈ linFormShellLe 2 Q, volume.real (linFormBallSet 2 2 q (c (linFormSupNorm q))
            (r (linFormSupNorm q)))) ^ 2 := by
  intro r
  refine exists_quasiIndep_linFormBallSet (by omega) (by omega) (by omega) c r
    (fun k ↦ by dsimp only [r]; positivity)
    (fun k ↦ by
      dsimp only [r]; have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [show 2 * (1 / (2 * ((k : ℝ) + 1))) = 1 / ((k : ℝ) + 1) by field_simp]
      exact div_le_one_of_le₀ hk1 (by positivity)) fun hsum ↦ ?_
  have hle : ∀ k : ℕ, (1 / 4 : ℝ) * (k : ℝ)⁻¹ ≤ (k : ℝ) ^ (2 - 1) * (2 * r k) ^ 2 := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have hk_pos : (0 : ℝ) < k := by positivity
      dsimp only [r]
      rw [pow_one, show 2 * (1 / (2 * ((k : ℝ) + 1))) = 1 / ((k : ℝ) + 1) by field_simp,
        div_pow, one_pow, mul_one_div,
        show (1 / 4 : ℝ) * (k : ℝ)⁻¹ = (k : ℝ) / (4 * (k : ℝ) ^ 2) by field_simp [hk_pos.ne']]
      exact div_le_div_of_nonneg_left hk_pos.le (by positivity) (by nlinarith)
  have hinv : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) * (k : ℝ)⁻¹) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hsum
  exact Real.not_summable_natCast_inv (by simpa using hinv.const_smul (4 : ℝ))

/-- Unconditional critical-scale instantiation of `exists_quasiIndep_linFormBallSet_two_one` in
dimension $(n, m) = (1, 2)$ for $b_k = 1 / (4 \max(k, 1)^3)$. -/
theorem exists_quasiIndep_linFormBallSet_two_one_inv_cube (c : ℕ → Fin 2 → ℝ) :
    let b : ℕ → ℝ := fun k ↦ 1 / (4 * ((max k 1 : ℕ) : ℝ) ^ 3)
    let r : ℕ → ℝ := fun k ↦ (k : ℝ) * Real.sqrt (b k)
    ∃ C > 0, ∃ Q₀ : ℕ, ∀ Q ≥ Q₀, ∑ q₁ ∈ linFormShellLe 1 Q, ∑ q₂ ∈ linFormShellLe 1 Q,
        volume.real (linFormBallSet 1 2 q₁ (c (linFormSupNorm q₁)) (r (linFormSupNorm q₁)) ∩
            linFormBallSet 1 2 q₂ (c (linFormSupNorm q₂)) (r (linFormSupNorm q₂))) ≤
        C * (∑ q ∈ linFormShellLe 1 Q, volume.real (linFormBallSet 1 2 q (c (linFormSupNorm q))
            (r (linFormSupNorm q)))) ^ 2 := by
  intro b
  refine exists_quasiIndep_linFormBallSet_two_one c b (fun k ↦ by dsimp only [b]; positivity)
    (fun i hi j hj hij ↦ by
      dsimp only [b]; rw [max_eq_left (Set.mem_Ici.mp hi), max_eq_left (Set.mem_Ici.mp hj)]
      have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast Set.mem_Ici.mp hi
      have hijR : (i : ℝ) ≤ j := by exact_mod_cast hij
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hijR 3) (by positivity)))
    (fun k hk ↦ by dsimp only [b]; rw [max_eq_left hk]) fun hsum ↦ ?_
  have hle : ∀ k : ℕ, (1 / 4 : ℝ) * (k : ℝ)⁻¹ ≤ (k : ℝ) ^ 2 * b k := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0; have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
      dsimp only [b]; rw [max_eq_left hk1]; exact le_of_eq (by field_simp [hkR])
  have hinv : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) * (k : ℝ)⁻¹) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hsum
  exact Real.not_summable_natCast_inv (by simpa using hinv.const_smul (4 : ℝ))

/-- Unconditional inhomogeneous primitive Khintchine theorem in dimension $(n, m) = (2, 1)$ at the
critical harmonic radius $r_k = 1 / (2 \max(k, 1))$. -/
theorem volume_limsup_primitive_one_two_harmonic_eq_one (c : ℕ → Fin 1 → ℝ) :
    let r : ℕ → ℝ := fun k ↦ 1 / (2 * ((max k 1 : ℕ) : ℝ))
    volume (⋂ Q : ℕ, ⋃ (q : Fin 2 → ℤ)
      (_ : Q ≤ linFormSupNorm q ∧ Nat.gcd (q 0).natAbs (q 1).natAbs = 1),
      linFormBallSet 2 1 q (c (linFormSupNorm q)) (r (linFormSupNorm q))) = 1 := by
  intro r
  refine volume_limsup_primitive_one_two_eq_one c r (fun k ↦ by dsimp only [r]; positivity)
    fun hsum ↦ ?_
  have hinj : Function.Injective (fun m : ℕ ↦ 2 ^ (m + 1)) := fun a b h ↦
    Nat.add_right_cancel (Nat.pow_right_injective (by omega : 2 ≤ 2) h)
  have hsub := hsum.comp_injective hinj
  change Summable (fun m : ℕ ↦ ((2 ^ (m + 1)).totient : ℝ) * min (2 * r (2 ^ (m + 1))) 1) at hsub
  have heq : (fun m : ℕ ↦ ((2 ^ (m + 1)).totient : ℝ) * min (2 * r (2 ^ (m + 1))) 1) =
      fun _ : ℕ ↦ (1 / 2 : ℝ) := funext fun m ↦ by
    have hpow1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
    have hpowR : (1 : ℝ) ≤ (2 ^ (m + 1) : ℕ) := by exact_mod_cast hpow1
    rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos m)]; dsimp only [r]
    rw [max_eq_left hpow1,
      show 2 * (1 / (2 * ((2 ^ (m + 1) : ℕ) : ℝ))) = 1 / ((2 ^ (m + 1) : ℕ) : ℝ) by field_simp,
      min_eq_left (div_le_one_of_le₀ hpowR (by positivity))]
    push_cast; field_simp; ring
  rw [heq] at hsub
  have h0 := tendsto_nhds_unique hsub.tendsto_atTop_zero tendsto_const_nhds; norm_num at h0
end ConcreteApplications

end MeasureTheory
