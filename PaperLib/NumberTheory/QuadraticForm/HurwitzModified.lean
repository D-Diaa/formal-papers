module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TauCeti.NumberTheory.HurwitzClassNumber
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.Discriminant
import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.OverorderPicard
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber
import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
import TauCeti.NumberTheory.NumberField.QuadraticAlgebra
import TauCeti.NumberTheory.QuadraticOrder.Embedding
import TauCeti.NumberTheory.QuadraticOrder.NormOne

/-!
# Modified Hurwitz Class Numbers and Prime-Square Scaling

Defines the modified Hurwitz class number $H^{(N_1, N_2)}(D)$ for coprime squarefree $N_1, N_2$,
proves the Hurwitz--Zagier prime-square scaling law for `TauCeti.hurwitzClassNumber` via imaginary
quadratic overorder Picard numbers, establishes the M\"obius expansion and prime-square shift
formula for $H^{(N_1, N_2)}(D)$, and provides conductor-evaluation helpers.

## Main declarations

- `QuaternionEichler.modifiedConductor`, `QuaternionEichler.modifiedHurwitzClassNumber`:
  admissible conductor $f_{N_1, N_2}(D)$ and modified Hurwitz class number $H^{(N_1, N_2)}(D)$.
- `QuaternionEichler.hurwitzClassNumber_prime_pow_mul`,
  `QuaternionEichler.hurwitzClassNumber_prime_pow_succ_sub`: Hurwitz--Zagier prime-power scaling
  for $H(p^{2k} D_0)$.
- `QuaternionEichler.modifiedHurwitzClassNumber_mobius_expansion`,
  `QuaternionEichler.modifiedHurwitzClassNumber_prime_sq`,
  `QuaternionEichler.modifiedHurwitzClassNumber_insert_right`: M\"obius expansion, shift law, and
  prime-insertion recurrence.
- `QuaternionEichler.modifiedConductor_eq_one_of`,
  `QuaternionEichler.modifiedConductor_pow2_mul_eq_one`,
  `QuaternionEichler.modifiedConductor_four_mul_eq_two`,
  `QuaternionEichler.modifiedConductor_prime_eq_one`,
  `QuaternionEichler.modifiedHurwitzClassNumber_of_conductor_one`: conductor-one/two API lemmas.
-/

@[expose] public section

open Finset
open TauCeti (hurwitzClassNumber kroneckerSym primitiveReducedForms)
open scoped _root_.NumberField

namespace QuaternionEichler

/-! ### Modified conductor and modified Hurwitz class number -/

private abbrev condFilter (N₁ N₂ D : ℕ) : Finset ℕ :=
  D.divisors.filter fun d ↦ d ^ 2 ∣ D ∧
    (∀ p ∈ d.primeFactors, p ∈ (N₁ * N₂).primeFactors) ∧
    ((D / d ^ 2) % 4 = 0 ∨ (D / d ^ 2) % 4 = 3)

/-- Largest positive `f` supported on `(N₁ * N₂).primeFactors` with `f ^ 2 ∣ D` and
`(D / f ^ 2) % 4 = 0 ∨ (D / f ^ 2) % 4 = 3` (or `1` if `D = 0` or `D % 4 = 1 ∨ D % 4 = 2`). -/
def modifiedConductor (N₁ N₂ D : ℕ) : ℕ :=
  if D = 0 ∨ D % 4 = 1 ∨ D % 4 = 2 then 1
  else (D.divisors.filter fun d ↦
    d ^ 2 ∣ D ∧ (∀ p ∈ d.primeFactors, p ∈ (N₁ * N₂).primeFactors) ∧
    ((D / d ^ 2) % 4 = 0 ∨ (D / d ^ 2) % 4 = 3)).sup id

/-- Definitional unfolding of `modifiedConductor`. -/
theorem modifiedConductor_def (N₁ N₂ D : ℕ) :
    modifiedConductor N₁ N₂ D =
      if D = 0 ∨ D % 4 = 1 ∨ D % 4 = 2 then 1
      else (D.divisors.filter fun d ↦
        d ^ 2 ∣ D ∧ (∀ p ∈ d.primeFactors, p ∈ (N₁ * N₂).primeFactors) ∧
        ((D / d ^ 2) % 4 = 0 ∨ (D / d ^ 2) % 4 = 3)).sup id := rfl

private lemma modifiedConductor_eq_sup {N₁ N₂ D : ℕ} (hD₀ : D ≠ 0) (hD4 : D % 4 = 0 ∨ D % 4 = 3) :
    modifiedConductor N₁ N₂ D = (condFilter N₁ N₂ D).sup id := by
  rw [modifiedConductor, ite_eq_right]; omega

private lemma modifiedConductor_mem_filter {N₁ N₂ D : ℕ} (hD₀ : D ≠ 0)
    (hD4 : D % 4 = 0 ∨ D % 4 = 3) : modifiedConductor N₁ N₂ D ∈ condFilter N₁ N₂ D := by
  rw [modifiedConductor_eq_sup hD₀ hD4]
  have h1 : 1 ∈ condFilter N₁ N₂ D := by simp [condFilter, Nat.one_mem_divisors.mpr hD₀, hD4]
  obtain ⟨m, hm, hmax⟩ := exists_mem_eq_sup _ ⟨1, h1⟩ id
  change _ = m at hmax; rwa [hmax]

/-- `modifiedConductor N₁ N₂ D` is strictly positive. -/
theorem modifiedConductor_pos (N₁ N₂ D : ℕ) : 0 < modifiedConductor N₁ N₂ D := by
  by_cases h : D = 0 ∨ D % 4 = 1 ∨ D % 4 = 2
  · rw [modifiedConductor, ite_eq_left h]; exact zero_lt_one
  · exact Nat.pos_of_mem_divisors (mem_filter.mp
      (modifiedConductor_mem_filter (N₁ := N₁) (N₂ := N₂) (by omega) (by omega))).1

/-- For `D ≠ 0` with `D ≡ 0, 3 (mod 4)`, `(modifiedConductor N₁ N₂ D) ^ 2 ∣ D`. -/
theorem modifiedConductor_sq_dvd {N₁ N₂ D : ℕ} (hD₀ : D ≠ 0) (hD4 : D % 4 = 0 ∨ D % 4 = 3) :
    (modifiedConductor N₁ N₂ D) ^ 2 ∣ D :=
  (mem_filter.mp (modifiedConductor_mem_filter hD₀ hD4)).2.1

/-- Every prime factor of `modifiedConductor N₁ N₂ D` divides `N₁ * N₂`. -/
theorem primeFactors_modifiedConductor_subset (N₁ N₂ D : ℕ) :
    (modifiedConductor N₁ N₂ D).primeFactors ⊆ (N₁ * N₂).primeFactors := by
  by_cases h : D = 0 ∨ D % 4 = 1 ∨ D % 4 = 2
  · rw [modifiedConductor, ite_eq_left h, Nat.primeFactors_one]; exact empty_subset _
  · exact (mem_filter.mp
      (modifiedConductor_mem_filter (N₁ := N₁) (N₂ := N₂) (by omega) (by omega))).2.2.1

/-- For `D ≠ 0` with `D ≡ 0, 3 (mod 4)`, `D / (modifiedConductor N₁ N₂ D) ^ 2 ≡ 0, 3 (mod 4)`. -/
theorem div_modifiedConductor_sq_mod_four {N₁ N₂ D : ℕ} (hD₀ : D ≠ 0)
    (hD4 : D % 4 = 0 ∨ D % 4 = 3) :
    (D / (modifiedConductor N₁ N₂ D) ^ 2) % 4 = 0 ∨
      (D / (modifiedConductor N₁ N₂ D) ^ 2) % 4 = 3 :=
  (mem_filter.mp (modifiedConductor_mem_filter hD₀ hD4)).2.2.2

private lemma odd_sq_mod_four {k : ℕ} (hk : Odd k) : k ^ 2 % 4 = 1 := by
  obtain ⟨t, rfl⟩ := hk; rw [show (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 by ring]; omega

private lemma mod_four_of_odd_sq_mul {b m r : ℕ} (hb : Odd b) (h : m = b ^ 2 * r)
    (hm : m % 4 = 0 ∨ m % 4 = 3) : r % 4 = 0 ∨ r % 4 = 3 := by
  have heq : m % 4 = r % 4 := by
    (conv_lhs => rw [h]); rw [Nat.mul_mod, odd_sq_mod_four hb, one_mul, Nat.mod_mod]
  rwa [← heq]

private lemma lcm_mem_condFilter {N₁ N₂ D d₁ d₂ : ℕ}
    (hd₁ : d₁ ∈ condFilter N₁ N₂ D) (hd₂ : d₂ ∈ condFilter N₁ N₂ D) :
    Nat.lcm d₁ d₂ ∈ condFilter N₁ N₂ D := by
  obtain ⟨hd₁D, hsq₁, hpf₁, hmod₁⟩ := mem_filter.mp hd₁
  obtain ⟨hd₂D, hsq₂, hpf₂, hmod₂⟩ := mem_filter.mp hd₂
  have hD₀ := (Nat.mem_divisors.mp hd₁D).2; set L := Nat.lcm d₁ d₂
  have hd₁₀ := (Nat.pos_of_mem_divisors hd₁D).ne'; have hd₂₀ := (Nat.pos_of_mem_divisors hd₂D).ne'
  have hlcm₀ := Nat.lcm_ne_zero hd₁₀ hd₂₀
  have hsq_lcm : L ^ 2 ∣ D := by
    have hlsq : Nat.lcm (d₁ ^ 2) (d₂ ^ 2) = L ^ 2 := by
      refine Nat.dvd_antisymm (Nat.lcm_dvd (pow_dvd_pow_of_dvd (Nat.dvd_lcm_left d₁ d₂) 2)
        (pow_dvd_pow_of_dvd (Nat.dvd_lcm_right d₁ d₂) 2)) ?_
      rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hlcm₀)
        (Nat.lcm_ne_zero (pow_ne_zero 2 hd₁₀) (pow_ne_zero 2 hd₂₀))]
      intro p; simp only [Nat.factorization_pow, Nat.factorization_lcm (pow_ne_zero 2 hd₁₀)
        (pow_ne_zero 2 hd₂₀), Nat.factorization_lcm hd₁₀ hd₂₀, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, Finsupp.sup_apply]; omega
    exact hlsq ▸ Nat.lcm_dvd hsq₁ hsq₂
  have hpf_lcm : ∀ p ∈ L.primeFactors, p ∈ (N₁ * N₂).primeFactors := fun p hp ↦ by
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact (hpp.dvd_mul.mp ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.lcm_dvd_mul d₁ d₂))).elim
      (fun h ↦ hpf₁ p (Nat.mem_primeFactors.mpr ⟨hpp, h, hd₁₀⟩))
      (fun h ↦ hpf₂ p (Nat.mem_primeFactors.mpr ⟨hpp, h, hd₂₀⟩))
  have hstep (a : ℕ) (ha₀ : a ≠ 0) (hab : a ∣ L) (hva : a.factorization 2 = L.factorization 2)
      (hm : (D / a ^ 2) % 4 = 0 ∨ (D / a ^ 2) % 4 = 3) :
      (D / L ^ 2) % 4 = 0 ∨ (D / L ^ 2) % 4 = 3 := by
    have h_odd : Odd (L / a) := (Nat.even_or_odd (L / a)).elim (fun ⟨t, ht⟩ ↦ by
      have hp := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hlcm₀) hab) (Nat.pos_of_ne_zero ha₀)
      have h2f := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hp.ne' ⟨t, by rw [ht, two_mul]⟩
      have hfm := congrArg (fun f : ℕ →₀ ℕ ↦ f 2) (Nat.factorization_mul ha₀ hp.ne')
      rw [Nat.mul_div_cancel' hab] at hfm; change L.factorization 2 = _ at hfm
      simp only [Finsupp.add_apply] at hfm; omega) id
    have hL_sq : L ^ 2 = a ^ 2 * (L / a) ^ 2 := by
      (conv_lhs => rw [← Nat.mul_div_cancel' hab]); rw [mul_pow]
    refine mod_four_of_odd_sq_mul h_odd ?_ hm
    rw [show D / a ^ 2 = (a ^ 2 * ((L / a) ^ 2 * (D / L ^ 2))) / a ^ 2 by
      rw [← mul_assoc, ← hL_sq, Nat.mul_div_cancel' hsq_lcm],
      Nat.mul_div_cancel_left _ (pow_pos (Nat.pos_of_ne_zero ha₀) 2)]
  have hL2 : L.factorization 2 = max (d₁.factorization 2) (d₂.factorization 2) := by
    simp [L, Nat.factorization_lcm hd₁₀ hd₂₀]
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨dvd_trans (dvd_pow_self _ (by decide)) hsq_lcm, hD₀⟩, hsq_lcm, hpf_lcm, ?_⟩
  rcases le_total (d₁.factorization 2) (d₂.factorization 2) with hle | hle
  · exact hstep d₂ hd₂₀ (Nat.dvd_lcm_right d₁ d₂) (by rw [hL2, max_eq_right hle]) hmod₂
  · exact hstep d₁ hd₁₀ (Nat.dvd_lcm_left d₁ d₂) (by rw [hL2, max_eq_left hle]) hmod₁

/-- Any admissible divisor `d` divides `modifiedConductor N₁ N₂ D`. -/
theorem dvd_modifiedConductor_of {N₁ N₂ D d : ℕ} (hD₀ : D ≠ 0) (hD4 : D % 4 = 0 ∨ D % 4 = 3)
    (hd_sq : d ^ 2 ∣ D) (hd_pf : d.primeFactors ⊆ (N₁ * N₂).primeFactors)
    (hd_mod : (D / d ^ 2) % 4 = 0 ∨ (D / d ^ 2) % 4 = 3) : d ∣ modifiedConductor N₁ N₂ D := by
  have hd_mem : d ∈ condFilter N₁ N₂ D := mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨dvd_trans (dvd_pow_self _ (by decide)) hd_sq, hD₀⟩, hd_sq, fun p hp ↦ hd_pf hp, hd_mod⟩
  have hlcm_le : Nat.lcm d (modifiedConductor N₁ N₂ D) ≤ modifiedConductor N₁ N₂ D := by
    have hm := lcm_mem_condFilter hd_mem (modifiedConductor_mem_filter hD₀ hD4)
    rw [modifiedConductor_eq_sup hD₀ hD4] at hm ⊢; exact le_sup (f := id) hm
  exact (Nat.le_antisymm hlcm_le (Nat.le_of_dvd (Nat.lcm_pos (Nat.pos_of_mem_divisors
    (mem_filter.mp hd_mem).1) (modifiedConductor_pos N₁ N₂ D))
    (Nat.dvd_lcm_right d _))) ▸ Nat.dvd_lcm_left d _

/-- No prime dividing `N₁ * N₂` divides an admissible conductor of `D / f ^ 2`. -/
theorem not_dvd_of_sq_dvd_div_modifiedConductor_sq {N₁ N₂ D p d : ℕ} (hD₀ : D ≠ 0)
    (hD4 : D % 4 = 0 ∨ D % 4 = 3) (hp : p ∈ (N₁ * N₂).primeFactors)
    (hd_sq : d ^ 2 ∣ D / (modifiedConductor N₁ N₂ D) ^ 2)
    (hd_mod : ((D / (modifiedConductor N₁ N₂ D) ^ 2) / d ^ 2) % 4 = 0 ∨
      ((D / (modifiedConductor N₁ N₂ D) ^ 2) / d ^ 2) % 4 = 3) : ¬ p ∣ d := by
  intro hpd; set f := modifiedConductor N₁ N₂ D; set D₀ := D / f ^ 2
  have hf_pos := modifiedConductor_pos N₁ N₂ D; have hp_p := Nat.prime_of_mem_primeFactors hp
  have hD_eq : D = f ^ 2 * D₀ := (Nat.mul_div_cancel' (modifiedConductor_sq_dvd hD₀ hD4)).symm
  have hp_sq : p ^ 2 ∣ D₀ := (pow_dvd_pow_of_dvd hpd 2).trans hd_sq
  have hfp_pf : (f * p).primeFactors ⊆ (N₁ * N₂).primeFactors := fun q hq ↦ by
    rw [Nat.primeFactors_mul hf_pos.ne' hp_p.ne_zero, mem_union] at hq
    exact hq.elim (primeFactors_modifiedConductor_subset N₁ N₂ D ·)
      (fun h ↦ by rw [hp_p.primeFactors, mem_singleton] at h; rwa [h])
  have hfp_mod : (D / (f * p) ^ 2) % 4 = 0 ∨ (D / (f * p) ^ 2) % 4 = 3 := by
    rw [show D / (f * p) ^ 2 = D₀ / p ^ 2 by
      rw [hD_eq, mul_pow, Nat.mul_div_mul_left _ _ (pow_pos hf_pos 2)]]
    rcases eq_or_ne p 2 with rfl | hp2
    · obtain ⟨c, hc⟩ := hpd
      have h1 : 2 ^ 2 * (c ^ 2 * (D₀ / d ^ 2)) = D₀ := by
        rw [← mul_assoc, ← show d ^ 2 = 2 ^ 2 * c ^ 2 by rw [hc]; ring, Nat.mul_div_cancel' hd_sq]
      rw [show D₀ / 2 ^ 2 = c ^ 2 * (D₀ / d ^ 2) by
        (conv_lhs => rw [← h1]); exact Nat.mul_div_cancel_left _ (by decide)]
      rcases Nat.even_or_odd c with ⟨t, rfl⟩ | hc2
      · left; rw [show (t + t) ^ 2 * (D₀ / d ^ 2) = 4 * (t ^ 2 * (D₀ / d ^ 2)) by ring]; omega
      · rw [Nat.mul_mod, odd_sq_mod_four hc2, one_mul, Nat.mod_mod]; exact hd_mod
    · exact mod_four_of_odd_sq_mul (hp_p.odd_of_ne_two hp2)
        (Nat.mul_div_cancel' hp_sq).symm (div_modifiedConductor_sq_mod_four hD₀ hD4)
  have := Nat.le_of_dvd hf_pos (dvd_modifiedConductor_of hD₀ hD4
    (by rw [mul_pow, hD_eq]; exact mul_dvd_mul_left _ hp_sq) hfp_pf hfp_mod)
  have := hp_p.two_le; nlinarith

/-- For `N₁ = N₂ = 1`, `modifiedConductor 1 1 D = 1`. -/
@[simp]
theorem modifiedConductor_one_one (D : ℕ) : modifiedConductor 1 1 D = 1 := by
  by_cases h : D = 0 ∨ D % 4 = 1 ∨ D % 4 = 2
  · rw [modifiedConductor, ite_eq_left h]
  · have hpf := primeFactors_modifiedConductor_subset 1 1 D
    rw [mul_one, Nat.primeFactors_one, subset_empty, Nat.primeFactors_eq_empty] at hpf
    exact hpf.resolve_left (modifiedConductor_pos 1 1 D).ne'

/-- **The modified Hurwitz class number** $H^{(N_1, N_2)}(D)$ for coprime squarefree $N_1, N_2$. -/
def modifiedHurwitzClassNumber (N₁ N₂ D : ℕ) : ℚ :=
  if D = 0 then
    (-1 / 12 : ℚ) * (∏ p ∈ N₁.primeFactors, (1 - (p : ℚ))) *
      (∏ p ∈ N₂.primeFactors, (1 + (p : ℚ)))
  else if D % 4 = 1 ∨ D % 4 = 2 then 0
  else
    let f := modifiedConductor N₁ N₂ D; let D₀ := D / f ^ 2
    TauCeti.hurwitzClassNumber D₀ *
      (∏ p ∈ N₁.primeFactors, (1 - (TauCeti.kroneckerSym (-(D₀ : ℤ)) p : ℚ))) *
      (∏ p ∈ N₂.primeFactors,
        let fp := (p ^ (f.factorization p) : ℚ)
        (2 * (p : ℚ) * fp - p - 1 -
          (TauCeti.kroneckerSym (-(D₀ : ℤ)) p : ℚ) * (2 * fp - p - 1)) / (p - 1))

/-- Definitional unfolding of `modifiedHurwitzClassNumber`. -/
theorem modifiedHurwitzClassNumber_def (N₁ N₂ D : ℕ) :
    modifiedHurwitzClassNumber N₁ N₂ D =
      if D = 0 then
        (-1 / 12 : ℚ) * (∏ p ∈ N₁.primeFactors, (1 - (p : ℚ))) *
          (∏ p ∈ N₂.primeFactors, (1 + (p : ℚ)))
      else if D % 4 = 1 ∨ D % 4 = 2 then 0
      else
        let f := modifiedConductor N₁ N₂ D; let D₀ := D / f ^ 2
        TauCeti.hurwitzClassNumber D₀ *
          (∏ p ∈ N₁.primeFactors, (1 - (TauCeti.kroneckerSym (-(D₀ : ℤ)) p : ℚ))) *
          (∏ p ∈ N₂.primeFactors,
            let fp := (p ^ (f.factorization p) : ℚ)
            (2 * (p : ℚ) * fp - p - 1 -
              (TauCeti.kroneckerSym (-(D₀ : ℤ)) p : ℚ) * (2 * fp - p - 1)) / (p - 1)) := rfl

/-- Evaluation of $H^{(N_1, N_2)}(0)$. -/
@[simp, grind =]
theorem modifiedHurwitzClassNumber_zero (N₁ N₂ : ℕ) :
    modifiedHurwitzClassNumber N₁ N₂ 0 =
      (-1 / 12 : ℚ) * (∏ p ∈ N₁.primeFactors, (1 - (p : ℚ))) *
        (∏ p ∈ N₂.primeFactors, (1 + (p : ℚ))) := by
  rw [modifiedHurwitzClassNumber, ite_eq_left rfl]

/-- For $D \equiv 1, 2 \pmod 4$, $H^{(N_1, N_2)}(D) = 0$. -/
@[simp]
theorem modifiedHurwitzClassNumber_eq_zero_of_mod_four {N₁ N₂ D : ℕ}
    (hD : D % 4 = 1 ∨ D % 4 = 2) : modifiedHurwitzClassNumber N₁ N₂ D = 0 := by
  rw [modifiedHurwitzClassNumber, ite_eq_right (by omega), ite_eq_left hD]

/-- Evaluation formula for $H^{(N_1, N_2)}(D)$ when $D \neq 0$ and $D \equiv 0, 3 \pmod 4$. -/
theorem modifiedHurwitzClassNumber_of_pos (N₁ N₂ : ℕ) {D : ℕ} (hD₀ : D ≠ 0)
    (hD4 : D % 4 = 0 ∨ D % 4 = 3) :
    modifiedHurwitzClassNumber N₁ N₂ D =
      let f := modifiedConductor N₁ N₂ D; let D₀ := D / f ^ 2
      TauCeti.hurwitzClassNumber D₀ *
        (∏ p ∈ N₁.primeFactors, (1 - (TauCeti.kroneckerSym (-(D₀ : ℤ)) p : ℚ))) *
        (∏ p ∈ N₂.primeFactors,
          let fp := (p ^ (f.factorization p) : ℚ)
          (2 * (p : ℚ) * fp - p - 1 -
            (TauCeti.kroneckerSym (-(D₀ : ℤ)) p : ℚ) * (2 * fp - p - 1)) / (p - 1)) := by
  rw [modifiedHurwitzClassNumber, ite_eq_right hD₀, ite_eq_right (by omega)]

/-- For $N_1 = N_2 = 1$, $H^{(1,1)}(D) = H(D)$ for all $D \in \mathbb{N}$. -/
@[simp]
theorem modifiedHurwitzClassNumber_one_one (D : ℕ) :
    modifiedHurwitzClassNumber 1 1 D = TauCeti.hurwitzClassNumber D := by
  rcases eq_or_ne D 0 with rfl | hD₀
  · simp [TauCeti.hurwitzClassNumber_zero]
  · by_cases hmod : D % 4 = 1 ∨ D % 4 = 2
    · rw [modifiedHurwitzClassNumber_eq_zero_of_mod_four hmod,
        TauCeti.hurwitzClassNumber_eq_zero_of_mod_four_eq_one_or_two hmod]
    · rw [modifiedHurwitzClassNumber_of_pos 1 1 hD₀ (by omega)]; simp

/-- Simplification of the $N_2$-local factor when $f_p = 1$:
$(2 p \cdot 1 - p - 1 - \chi (2 \cdot 1 - p - 1)) / (p - 1) = 1 + \chi$. -/
theorem modifiedHurwitzClassNumber_factor_one {p : ℕ} (hp : p ≠ 1) (χ : ℚ) :
    (2 * (p : ℚ) * 1 - p - 1 - χ * (2 * 1 - p - 1)) / (p - 1) = 1 + χ := by
  have hp1 : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp)
  field_simp; ring

/-! ### Hurwitz--Zagier prime-square scaling law -/

section HurwitzScaling

open TauCeti (hurwitzClassNumber_eq_sum_card_primitiveReducedForms
  primitiveReducedForms_subset_reducedForms reducedForms_eq_empty_of_mod_four_eq_one_or_two
  kroneckerSym_mul_sq)
open TauCeti.BinaryQuadraticForm (card_pic_intAddMulOrder_eq_card_primitiveReducedForms)
open TauCeti.GlobalNumberFields TauCeti.QuadraticOrder TauCeti.Multiquadratic

private noncomputable def unitCount (n : ℕ) : ℚ := if n = 3 then 6 else if n = 4 then 4 else 2

private lemma unitCount_ne_zero (n : ℕ) : unitCount n ≠ 0 := by
  unfold unitCount; split_ifs <;> norm_num

private noncomputable def localClassFactor (D₀ : ℤ) (d : ℕ) : ℚ :=
  ∏ p ∈ d.primeFactors, (p : ℚ) ^ (d.factorization p - 1) * ((p : ℚ) - (kroneckerSym D₀ p : ℚ))

private lemma localClassFactor_mul {D₀ : ℤ} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    localClassFactor D₀ (a * b) = localClassFactor D₀ a * localClassFactor D₀ b := by
  unfold localClassFactor; have hdisj := hcop.disjoint_primeFactors
  rw [Nat.primeFactors_mul ha hb, prod_union hdisj]
  congr 1 <;> refine prod_congr rfl fun p hp ↦ ?_
  · rw [Nat.factorization_mul ha hb, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd fun h ↦
      disjoint_left.mp hdisj hp
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h, hb⟩), add_zero]
  · rw [Nat.factorization_mul ha hb, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd fun h ↦
      disjoint_right.mp hdisj hp
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h, ha⟩), zero_add]

private lemma localClassFactor_prime_pow (D₀ : ℤ) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≠ 0) :
    localClassFactor D₀ (p ^ k) = (p : ℚ) ^ (k - 1) * ((p : ℚ) - (kroneckerSym D₀ p : ℚ)) := by
  unfold localClassFactor
  rw [Nat.primeFactors_pow p hk, hp.primeFactors, prod_singleton, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]

private lemma quadraticAlgebra_setup {D₀ : ℤ} (hfund : D₀.IsFundamentalDiscr) (hneg : D₀ < 0)
    [Fact (∀ r : ℚ, r ^ 2 ≠ (D₀ : ℚ) + 0 * r)] :
    Module.finrank ℚ (QuadraticAlgebra ℚ (D₀ : ℚ) 0) = 2 ∧
    NumberField.discr (QuadraticAlgebra ℚ (D₀ : ℚ) 0) = D₀ := by
  have : Fact (¬ IsSquare D₀) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith⟩
  exact ⟨QuadraticAlgebra.finrank_eq_two (D₀ : ℚ) 0,
    by rw [discr_quadraticAlgebra_eq_fundamentalDiscrPart D₀ hfund.emod_four_eq_zero_or_one,
      hfund.fundamentalDiscrPart_eq]⟩

private lemma int_gcd_eq_one_of_nat {a b : ℕ} (h : Nat.Coprime a b) : Int.gcd (a : ℤ) b = 1 := by
  rwa [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, Int.natAbs_natCast,
    ← Nat.coprime_iff_gcd_eq_one]

private lemma card_units_intAddMulOrder_eq {D₀ : ℤ} (hfund : D₀.IsFundamentalDiscr)
    (hneg : D₀ < 0) (d : ℕ) [NeZero d] [Fact (∀ r : ℚ, r ^ 2 ≠ (D₀ : ℚ) + 0 * r)] :
    (Nat.card (intAddMulOrder (QuadraticAlgebra ℚ (D₀ : ℚ) 0) d).toRingOfIntegersˣ : ℚ) =
      unitCount (d ^ 2 * D₀.natAbs) := by
  let K := QuadraticAlgebra ℚ (D₀ : ℚ) 0; obtain ⟨hK, hdiscr⟩ := quadraticAlgebra_setup hfund hneg
  let n : ℕ := d ^ 2 * D₀.natAbs
  have hn_eq : (d : ℤ) ^ 2 * NumberField.discr K = -(n : ℤ) := by
    rw [hdiscr, show D₀ = -(D₀.natAbs : ℤ) by omega]
    rw [Nat.cast_mul, Nat.cast_pow]; ring
  have hn_nz : n ≠ 0 := mul_ne_zero (pow_ne_zero 2 (NeZero.ne d)) (Int.natAbs_ne_zero.mpr hneg.ne)
  have : Fact (¬ IsSquare (-(n : ℤ))) := ⟨fun ⟨r, hr⟩ ↦ by
    have : 0 < (n : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn_nz); nlinarith⟩
  have hn4 : (-(n : ℤ)) % 4 = 0 ∨ (-(n : ℤ)) % 4 = 1 := by
    rw [← hn_eq, hdiscr]; rcases Int.emod_two_eq_zero_or_one (d : ℤ) with hd2 | hd2
    · left; obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hd2
      rw [ht, show (2 * t) ^ 2 * D₀ = 4 * (t ^ 2 * D₀) by ring]; omega
    · have hsq : ((d : ℤ) ^ 2) % 4 = 1 := by
        rw [show (d : ℤ) = 2 * ((d : ℤ) / 2) + 1 by omega]; ring_nf; omega
      rcases hfund.emod_four_eq_zero_or_one with h0 | h1
      · left; rw [Int.mul_emod, hsq, h0]; rfl
      · right; rw [Int.mul_emod, hsq, h1]; rfl
  obtain ⟨δ, hδ⟩ := exists_sq_eq_discr hK
  have hfδ : ((d : K) * δ) ^ 2 = ((-(n : ℤ) : ℤ) : K) := by
    rw [mul_pow, hδ, ← hn_eq]; push_cast; ring
  have hord := numberFieldOrderOfSqrt_eq_intAddMulOrder hK hn4 hn_eq.symm ((d : K) * δ) hfδ
  let e₁ := (intAddMulOrder K d).toRingOfIntegersEquiv.trans
    (Subalgebra.equivOfEq _ _ (congrArg NumberFieldOrder.toSubalgebra hord.symm)).toRingEquiv
  let e₂ := (equivNumberFieldOrderOfSqrt (-(n : ℤ)) hn4 ((d : K) * δ) hfδ hK).toRingEquiv
  rw [Nat.card_congr (Units.mapEquiv (e₁.trans e₂.symm).toMulEquiv).toEquiv,
    card_units_of_neg (-(n : ℤ)) hn4 (by omega)]
  unfold unitCount; simp only [neg_inj]; norm_cast

private lemma weighted_primitive_eq_mul_localClassFactor {D₀ : ℤ} (hfund : D₀.IsFundamentalDiscr)
    (hneg : D₀ < 0) (d : ℕ) [NeZero d] :
    2 * (#(primitiveReducedForms (d ^ 2 * D₀.natAbs)) : ℚ) / unitCount (d ^ 2 * D₀.natAbs) =
      (2 * (#(primitiveReducedForms D₀.natAbs) : ℚ) / unitCount D₀.natAbs) *
        localClassFactor D₀ d := by
  have : Fact (∀ r : ℚ, r ^ 2 ≠ (D₀ : ℚ) + 0 * r) :=
    ⟨fun r _ ↦ by have : (D₀ : ℚ) < 0 := Int.cast_lt_zero.mpr hneg; nlinarith [sq_nonneg r]⟩
  let K := QuadraticAlgebra ℚ (D₀ : ℚ) 0; obtain ⟨hK, hdiscr⟩ := quadraticAlgebra_setup hfund hneg
  have hD₀_eq : D₀ = -(D₀.natAbs : ℤ) := by omega
  have hpic_d := card_pic_intAddMulOrder_eq_card_primitiveReducedForms hK (f := d)
    (n := d ^ 2 * D₀.natAbs)
    (by (conv_lhs => rw [hdiscr, hD₀_eq]); rw [Nat.cast_mul, Nat.cast_pow]; ring)
  have hpic_1 := card_pic_intAddMulOrder_eq_card_primitiveReducedForms hK (f := 1)
    (n := D₀.natAbs) (by conv_lhs => rw [hdiscr, Nat.cast_one, one_pow, one_mul, hD₀_eq])
  have hcard (m : ℕ) [NeZero m] :
      Nat.card (intAddMulOrder K m).orderUnitRange =
        Nat.card (intAddMulOrder K m).toRingOfIntegersˣ := by
    rw [NumberFieldOrder.orderUnitRange_def]
    exact (Nat.card_congr (MonoidHom.ofInjective (Units.map_injective (f :=
      ((intAddMulOrder K m).toRingOfIntegers.val : (intAddMulOrder K m).toRingOfIntegers →* 𝓞 K))
      Subtype.val_injective)).toEquiv).symm
  have hrel : (intAddMulOrder K d).orderUnitRange.index *
      Nat.card (intAddMulOrder K d).toRingOfIntegersˣ =
      Nat.card (intAddMulOrder K 1).toRingOfIntegersˣ := by
    have h2 := Subgroup.index_mul_card (intAddMulOrder K d).orderUnitRange
    have h1 := Subgroup.index_mul_card (intAddMulOrder K 1).orderUnitRange
    rw [hcard d] at h2; rw [hcard 1, NumberFieldOrder.orderUnitRange_def,
      NumberFieldOrder.index_range_unitsMap_intAddMulOrder_one, one_mul] at h1; rw [h2, h1]
  have hmul_q := congrArg (Int.cast : ℤ → ℚ)
    (NumberFieldOrder.card_pic_intAddMulOrder_mul_index_eq hK d)
  rw [← NumberFieldOrder.orderUnitRange_def, ← NumberFieldOrder.card_pic_intAddMulOrder_one]
    at hmul_q
  push_cast at hmul_q
  have hprod : (∏ x ∈ d.primeFactors, (x : ℚ) ^ (d.factorization x - 1) *
      ((x : ℚ) - (fundamentalDiscriminantChar (NumberField.discr K)
        (isFundamentalDiscr_discr hK) (x : ℕ) : ℚ))) =
      localClassFactor D₀ d := prod_congr rfl fun p _ ↦ by
    rw [← Int.cast_natCast (R := ZMod _) p, fundamentalDiscriminantChar_intCast, hdiscr]
  rw [hprod, hpic_d, hpic_1] at hmul_q
  have hu_1 := card_units_intAddMulOrder_eq hfund hneg 1; simp only [one_pow, one_mul] at hu_1
  have hrel_q := congrArg (Nat.cast : ℕ → ℚ) hrel; push_cast at hrel_q
  rw [card_units_intAddMulOrder_eq hfund hneg d, hu_1] at hrel_q
  dsimp only [K] at hrel_q
  rw [div_mul_eq_mul_div, div_eq_div_iff (unitCount_ne_zero _) (unitCount_ne_zero _), ← hrel_q]
  calc 2 * (#(primitiveReducedForms (d ^ 2 * D₀.natAbs)) : ℚ) *
        (↑(intAddMulOrder (QuadraticAlgebra ℚ (D₀ : ℚ) 0) d).orderUnitRange.index *
          unitCount (d ^ 2 * D₀.natAbs))
      = 2 * (↑(#(primitiveReducedForms (d ^ 2 * D₀.natAbs))) *
          ↑(intAddMulOrder (QuadraticAlgebra ℚ (D₀ : ℚ) 0) d).orderUnitRange.index) *
          unitCount (d ^ 2 * D₀.natAbs) := by ring
    _ = 2 * (#(primitiveReducedForms D₀.natAbs) : ℚ) * localClassFactor D₀ d *
          unitCount (d ^ 2 * D₀.natAbs) := by rw [hmul_q]; ring

private lemma hurwitzClassNumber_sq_mul_fundamental {D₀ : ℤ} (hfund : D₀.IsFundamentalDiscr)
    (hneg : D₀ < 0) {F : ℕ} (hF : F ≠ 0) :
    hurwitzClassNumber (F ^ 2 * D₀.natAbs) =
      (2 * (#(primitiveReducedForms D₀.natAbs) : ℚ) / unitCount D₀.natAbs) *
        ∑ d ∈ F.divisors, localClassFactor D₀ d := by
  have hn_nz : F ^ 2 * D₀.natAbs ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hF) (Int.natAbs_pos.mpr hneg.ne).ne'
  rw [hurwitzClassNumber_eq_sum_card_primitiveReducedForms hn_nz]
  have hpart : ∀ g ∈ (F ^ 2 * D₀.natAbs).divisors.filter fun g ↦ g ^ 2 ∣ F ^ 2 * D₀.natAbs,
      2 * (#(primitiveReducedForms ((F ^ 2 * D₀.natAbs) / g ^ 2)) : ℚ) /
        (if (F ^ 2 * D₀.natAbs) / g ^ 2 = 3 then 6 else
          if (F ^ 2 * D₀.natAbs) / g ^ 2 = 4 then 4 else 2 : ℚ) =
      if ((F ^ 2 * D₀.natAbs) / g ^ 2) % 4 = 0 ∨ ((F ^ 2 * D₀.natAbs) / g ^ 2) % 4 = 3 then
        2 * (#(primitiveReducedForms ((F ^ 2 * D₀.natAbs) / g ^ 2)) : ℚ) /
          unitCount ((F ^ 2 * D₀.natAbs) / g ^ 2) else 0 := fun g _ ↦ by
    by_cases h4 : ((F ^ 2 * D₀.natAbs) / g ^ 2) % 4 = 0 ∨ ((F ^ 2 * D₀.natAbs) / g ^ 2) % 4 = 3
    · rw [ite_eq_left h4]; rfl
    · have hem : primitiveReducedForms ((F ^ 2 * D₀.natAbs) / g ^ 2) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro f hf
        have hf' := primitiveReducedForms_subset_reducedForms _ hf
        rw [reducedForms_eq_empty_of_mod_four_eq_one_or_two (by omega)] at hf'; simp at hf'
      rw [ite_eq_right h4]; simp [hem]
  rw [sum_congr rfl hpart, ← sum_filter]
  let S := ((F ^ 2 * D₀.natAbs).divisors.filter fun g ↦ g ^ 2 ∣ F ^ 2 * D₀.natAbs).filter
    fun g ↦ ((F ^ 2 * D₀.natAbs) / g ^ 2) % 4 = 0 ∨ ((F ^ 2 * D₀.natAbs) / g ^ 2) % 4 = 3
  have hdvd_F : ∀ g ∈ S, g ∣ F := fun g hg ↦ by
    have hg1 := mem_filter.mp hg; have hg2 := mem_filter.mp hg1.1
    have hgsq := hg2.2; have hg_nz := (Nat.pos_of_mem_divisors hg2.1).ne'
    let m := (F ^ 2 * D₀.natAbs) / g ^ 2
    have hm_nz := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn_nz) hgsq)
      (pow_pos (Nat.pos_of_ne_zero hg_nz) 2)).ne'
    have hm_q : (-(m : ℤ)).IsQuadraticDiscr := by rw [Int.isQuadraticDiscr_iff]; omega
    have hfull : -((F ^ 2 * D₀.natAbs : ℕ) : ℤ) =
        ((g * (-(m : ℤ)).conductorPart : ℕ) : ℤ) ^ 2 * (-(m : ℤ)).fundamentalDiscrPart := by
      have hnat : -((F ^ 2 * D₀.natAbs : ℕ) : ℤ) = (g : ℤ) ^ 2 * -(m : ℤ) := by
        have hmul : F ^ 2 * D₀.natAbs = g ^ 2 * m := (Nat.mul_div_cancel' hgsq).symm
        rw [hmul, Nat.cast_mul, Nat.cast_pow]; ring
      (conv_lhs => rw [hnat, Int.eq_conductorPart_sq_mul_fundamentalDiscrPart hm_q (by omega)])
      simp only [Nat.cast_mul]; ring
    have hF_eq : -((F ^ 2 * D₀.natAbs : ℕ) : ℤ) = (F : ℤ) ^ 2 * D₀ := by
      rw [Nat.cast_mul, Nat.cast_pow]
      conv_rhs => rw [show D₀ = -(D₀.natAbs : ℤ) by omega]
      ring
    have h1 := (Int.eq_fundamentalDiscrPart_and_conductorPart_of_eq
      hfund (Nat.pos_of_ne_zero hF) hF_eq).2
    have h2 := (Int.eq_fundamentalDiscrPart_and_conductorPart_of_eq
      (Int.isFundamentalDiscr_fundamentalDiscrPart (D := -(m : ℤ)) (by omega))
      (Nat.mul_pos (Nat.pos_of_ne_zero hg_nz) (Int.conductorPart_pos hm_q (by omega))) hfull).2
    exact ⟨(-(m : ℤ)).conductorPart, (h2.trans h1.symm).symm⟩
  have hbij : ∑ g ∈ S, 2 * (#(primitiveReducedForms ((F ^ 2 * D₀.natAbs) / g ^ 2)) : ℚ) /
        unitCount ((F ^ 2 * D₀.natAbs) / g ^ 2) =
      ∑ d ∈ F.divisors, 2 * (#(primitiveReducedForms (d ^ 2 * D₀.natAbs)) : ℚ) /
        unitCount (d ^ 2 * D₀.natAbs) := by
    refine sum_bij (fun g _ ↦ F / g)
      (fun g hg ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hdvd_F g hg), hF⟩)
      (fun g₁ hg₁ g₂ hg₂ heq ↦ by
        have h1 := Nat.mul_div_cancel' (hdvd_F g₁ hg₁)
        have h2 := Nat.mul_div_cancel' (hdvd_F g₂ hg₂)
        have hp := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hF) (hdvd_F g₂ hg₂))
          (Nat.pos_of_mem_divisors (mem_filter.mp (mem_filter.mp hg₂).1).1)
        rw [heq] at h1; exact mul_right_cancel₀ hp.ne' (h1.trans h2.symm))
      (fun d hd ↦ by
        have hd_dvd := (Nat.mem_divisors.mp hd).1
        have hg_nz := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hF) hd_dvd)
          (Nat.pos_of_mem_divisors hd)).ne'
        have hmul : (F / d) ^ 2 * (d ^ 2 * D₀.natAbs) = F ^ 2 * D₀.natAbs := by
          rw [← mul_assoc, ← mul_pow, Nat.div_mul_cancel hd_dvd]
        have hgsq : (F / d) ^ 2 ∣ F ^ 2 * D₀.natAbs := ⟨d ^ 2 * D₀.natAbs, hmul.symm⟩
        refine ⟨F / d, mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨dvd_trans (dvd_pow_self _ (by decide)) hgsq, hn_nz⟩, hgsq⟩, ?_⟩,
          Nat.div_div_self hd_dvd hF⟩
        rw [show (F ^ 2 * D₀.natAbs) / (F / d) ^ 2 = d ^ 2 * D₀.natAbs by
          rw [← hmul, Nat.mul_div_cancel_left _ (pow_pos (Nat.pos_of_ne_zero hg_nz) 2)]]
        have hD₀_mod : D₀.natAbs % 4 = 0 ∨ D₀.natAbs % 4 = 3 := by
          have := hfund.emod_four_eq_zero_or_one; omega
        rcases Nat.mod_two_eq_zero_or_one d with h2 | h2
        · left; obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero h2
          rw [show (2 * t) ^ 2 * D₀.natAbs = 4 * (t ^ 2 * D₀.natAbs) by ring]; omega
        · have hsq : (d ^ 2) % 4 = 1 := by rw [show d = 2 * (d / 2) + 1 by omega]; ring_nf; omega
          rcases hD₀_mod with h0 | h3 <;> [left; right] <;> rw [Nat.mul_mod, hsq] <;> omega)
      (fun g hg ↦ by
        have hmul : g ^ 2 * ((F / g) ^ 2 * D₀.natAbs) = F ^ 2 * D₀.natAbs := by
          rw [← mul_assoc, ← mul_pow, Nat.mul_div_cancel' (hdvd_F g hg)]
        have hg_nz := (Nat.pos_of_mem_divisors (mem_filter.mp (mem_filter.mp hg).1).1).ne'
        rw [← hmul, Nat.mul_div_cancel_left _ (pow_pos (Nat.pos_of_ne_zero hg_nz) 2)])
  rw [hbij, mul_sum]; exact sum_congr rfl fun d hd ↦ by
    have : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
    exact weighted_primitive_eq_mul_localClassFactor hfund hneg d

private lemma sum_divisors_mul_of_coprime {R : Type*} [AddCommMonoid R] {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) (f : ℕ → R) :
    ∑ d ∈ (a * b).divisors, f d = ∑ x ∈ a.divisors, ∑ y ∈ b.divisors, f (x * y) := by
  rw [← sum_product', eq_comm]
  refine sum_bij' (fun x _ ↦ x.1 * x.2) (fun d _ ↦ (Nat.gcd d a, Nat.gcd d b))
    (fun x hx ↦ let ⟨h1, h2⟩ := mem_product.mp hx; Nat.mem_divisors.mpr
      ⟨mul_dvd_mul (Nat.mem_divisors.mp h1).1 (Nat.mem_divisors.mp h2).1, mul_ne_zero ha hb⟩)
    (fun d _ ↦ mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb⟩⟩)
    (fun x hx ↦ by
      obtain ⟨h1, h2⟩ := mem_product.mp hx
      have hu := (Nat.mem_divisors.mp h1).1; have hv := (Nat.mem_divisors.mp h2).1; ext <;> dsimp
      · rw [mul_comm x.1 x.2, (hcop.coprime_dvd_right hv).symm.gcd_mul_left_cancel,
          Nat.gcd_eq_left hu]
      · rw [(hcop.coprime_dvd_left hu).gcd_mul_left_cancel, Nat.gcd_eq_left hv])
    (fun d hd ↦ by
      obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hd).1; dsimp
      rw [show Nat.gcd (u * v) a = u by rw [mul_comm u v,
          (hcop.coprime_dvd_right hv).symm.gcd_mul_left_cancel, Nat.gcd_eq_left hu],
        show Nat.gcd (u * v) b = v by rw [(hcop.coprime_dvd_left hu).gcd_mul_left_cancel,
          Nat.gcd_eq_left hv]]) fun _ _ ↦ rfl

private lemma sum_localClassFactor_prime_pow (D₀ : ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((p : ℚ) - 1) * ∑ i ∈ range (k + 1), localClassFactor D₀ (p ^ i) =
      ((p : ℚ) - 1) + ((p : ℚ) - (kroneckerSym D₀ p : ℚ)) * ((p : ℚ) ^ k - 1) := by
  induction k with
  | zero => simp [localClassFactor]
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih, localClassFactor_prime_pow D₀ hp (Nat.succ_ne_zero k)]
    simp only [Nat.add_one_sub_one]; ring

/-- **Hurwitz--Zagier prime-power scaling law**: for `D₀ ≠ 0` with `D₀ ≡ 0, 3 (mod 4)` and a
prime `p` not dividing the conductor of `-D₀`,
`(p - 1) * H(p ^ (2 * k) * D₀) = H(D₀) * ((p - 1) + (p - (-D₀ / p)) * (p ^ k - 1))`. -/
theorem hurwitzClassNumber_prime_pow_mul {D₀ p : ℕ} (hD₀ : D₀ ≠ 0)
    (hD4 : D₀ % 4 = 0 ∨ D₀ % 4 = 3) (hp : p.Prime)
    (hmax : ∀ d : ℕ, d ^ 2 ∣ D₀ → (D₀ / d ^ 2) % 4 = 0 ∨ (D₀ / d ^ 2) % 4 = 3 → ¬ p ∣ d)
    (k : ℕ) :
    ((p : ℚ) - 1) * hurwitzClassNumber (p ^ (2 * k) * D₀) =
      hurwitzClassNumber D₀ * (((p : ℚ) - 1) +
        ((p : ℚ) - (kroneckerSym (-(D₀ : ℤ)) p : ℚ)) * ((p : ℚ) ^ k - 1)) := by
  have hq : (-(D₀ : ℤ)).IsQuadraticDiscr := by rw [Int.isQuadraticDiscr_iff]; omega
  let f₀ := (-(D₀ : ℤ)).conductorPart; let E₀ := (-(D₀ : ℤ)).fundamentalDiscrPart
  have hf₀_pos := Int.conductorPart_pos hq (by omega)
  have hE₀_fund : E₀.IsFundamentalDiscr := Int.isFundamentalDiscr_fundamentalDiscrPart (by omega)
  have hD₀_eq := Int.eq_conductorPart_sq_mul_fundamentalDiscrPart hq (by omega)
  have hE₀_neg : E₀ < 0 := by
    by_contra hge; push Not at hge
    have : (0 : ℤ) ≤ (f₀ : ℤ) ^ 2 * E₀ := mul_nonneg (sq_nonneg _) hge
    rw [← hD₀_eq] at this; omega
  have hD₀_nat : D₀ = f₀ ^ 2 * E₀.natAbs := by
    have hE₀_eq : E₀ = -(E₀.natAbs : ℤ) := by omega
    have : -(D₀ : ℤ) = -((f₀ ^ 2 * E₀.natAbs : ℕ) : ℤ) := by
      calc -(D₀ : ℤ) = (f₀ : ℤ) ^ 2 * E₀ := hD₀_eq
        _ = (f₀ : ℤ) ^ 2 * -(E₀.natAbs : ℤ) := congrArg ((f₀ : ℤ) ^ 2 * ·) hE₀_eq
        _ = -((f₀ ^ 2 * E₀.natAbs : ℕ) : ℤ) := by rw [Nat.cast_mul, Nat.cast_pow]; ring
    omega
  have hpf₀ : ¬ p ∣ f₀ := hmax f₀ ⟨E₀.natAbs, hD₀_nat⟩ (by
    rw [hD₀_nat, Nat.mul_div_cancel_left _ (pow_pos hf₀_pos 2)]
    have := hE₀_fund.emod_four_eq_zero_or_one; omega)
  have hcop := Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr hpf₀)
  have hpk_nz := pow_ne_zero k hp.ne_zero
  have h1 : hurwitzClassNumber D₀ =
      (2 * (#(primitiveReducedForms E₀.natAbs) : ℚ) / unitCount E₀.natAbs) *
        ∑ b ∈ f₀.divisors, localClassFactor E₀ b := by
    (conv_lhs => rw [hD₀_nat])
    exact hurwitzClassNumber_sq_mul_fundamental hE₀_fund hE₀_neg hf₀_pos.ne'
  have h2 : hurwitzClassNumber (p ^ (2 * k) * D₀) =
      (2 * (#(primitiveReducedForms E₀.natAbs) : ℚ) / unitCount E₀.natAbs) *
        ∑ d ∈ (p ^ k * f₀).divisors, localClassFactor E₀ d := by
    rw [show p ^ (2 * k) * D₀ = (p ^ k * f₀) ^ 2 * E₀.natAbs by rw [hD₀_nat]; ring]
    exact hurwitzClassNumber_sq_mul_fundamental hE₀_fund hE₀_neg (mul_ne_zero hpk_nz hf₀_pos.ne')
  have hdiv_prod : ∑ d ∈ (p ^ k * f₀).divisors, localClassFactor E₀ d =
      (∑ i ∈ range (k + 1), localClassFactor E₀ (p ^ i)) *
        ∑ b ∈ f₀.divisors, localClassFactor E₀ b := by
    rw [sum_divisors_mul_of_coprime hpk_nz hf₀_pos.ne' hcop]
    have hinner : ∀ a ∈ (p ^ k).divisors, ∑ b ∈ f₀.divisors, localClassFactor E₀ (a * b) =
        localClassFactor E₀ a * ∑ b ∈ f₀.divisors, localClassFactor E₀ b := fun a ha ↦ by
      rw [mul_sum]; refine sum_congr rfl fun b hb ↦ localClassFactor_mul
        (Nat.pos_of_mem_divisors ha).ne' (Nat.pos_of_mem_divisors hb).ne'
        ((hcop.coprime_dvd_left (Nat.mem_divisors.mp ha).1).coprime_dvd_right
          (Nat.mem_divisors.mp hb).1)
    rw [sum_congr rfl hinner, ← sum_mul, Nat.divisors_prime_pow hp k, sum_map]; rfl
  have hkron : kroneckerSym (-(D₀ : ℤ)) p = kroneckerSym E₀ p := by
    rw [hD₀_eq, mul_comm]; exact kroneckerSym_mul_sq (Int.natCast_ne_zero.mpr hf₀_pos.ne')
      (int_gcd_eq_one_of_nat (hp.coprime_iff_not_dvd.mpr hpf₀).symm)
  rw [h2, hdiv_prod, h1, hkron]
  linear_combination (2 * (#(primitiveReducedForms E₀.natAbs) : ℚ) / unitCount E₀.natAbs *
    ∑ b ∈ f₀.divisors, localClassFactor E₀ b) * sum_localClassFactor_prime_pow E₀ hp k

/-- Difference step of the Hurwitz--Zagier prime-power scaling law:
`H(p ^ (2 * (k + 1)) * D₀) - p * H(p ^ (2 * k) * D₀) = (1 - (-D₀ / p)) * H(D₀)`. -/
theorem hurwitzClassNumber_prime_pow_succ_sub {D₀ p : ℕ} (hD₀ : D₀ ≠ 0)
    (hD4 : D₀ % 4 = 0 ∨ D₀ % 4 = 3) (hp : p.Prime)
    (hmax : ∀ d : ℕ, d ^ 2 ∣ D₀ → (D₀ / d ^ 2) % 4 = 0 ∨ (D₀ / d ^ 2) % 4 = 3 → ¬ p ∣ d) (k : ℕ) :
    hurwitzClassNumber (p ^ (2 * (k + 1)) * D₀) - (p : ℚ) * hurwitzClassNumber (p ^ (2 * k) * D₀) =
      (1 - (kroneckerSym (-(D₀ : ℤ)) p : ℚ)) * hurwitzClassNumber D₀ := by
  apply mul_left_cancel₀ (a := (p : ℚ) - 1) (sub_ne_zero.mpr (by exact_mod_cast hp.ne_one))
  have h1 := hurwitzClassNumber_prime_pow_mul hD₀ hD4 hp hmax (k + 1)
  have h0 := hurwitzClassNumber_prime_pow_mul hD₀ hD4 hp hmax k
  rw [pow_succ'] at h1
  linear_combination h1 - (p : ℚ) * h0

end HurwitzScaling

/-! ### Prime-square shift and M\"obius expansion for $H^{(N_1, N_2)}(D)$ -/

private lemma modifiedConductor_congr_primeFactors {N₁ N₂ M₁ M₂ D : ℕ}
    (h : (N₁ * N₂).primeFactors = (M₁ * M₂).primeFactors) :
    modifiedConductor N₁ N₂ D = modifiedConductor M₁ M₂ D := by
  rw [modifiedConductor_def, modifiedConductor_def, h]

private lemma primeFactors_mul_prime {p M : ℕ} (hp : p.Prime) (hM : M ≠ 0) :
    (p * M).primeFactors = insert p M.primeFactors := by
  rw [Nat.primeFactors_mul hp.ne_zero hM, hp.primeFactors, Finset.singleton_union]

private lemma not_mem_primeFactors_of_not_dvd {p M : ℕ} (hpM : ¬ p ∣ M) :
    p ∉ M.primeFactors := fun h ↦ hpM (Nat.dvd_of_mem_primeFactors h)

private lemma prime_sq_mul_mod_four {p D : ℕ} (hp : p.Prime) (hD4 : D % 4 = 0 ∨ D % 4 = 3) :
    (p ^ 2 * D) % 4 = 0 ∨ (p ^ 2 * D) % 4 = 3 := by
  rcases eq_or_ne p 2 with rfl | hp2
  · left; omega
  · rw [Nat.mul_mod, odd_sq_mod_four (hp.odd_of_ne_two hp2), one_mul, Nat.mod_mod]; exact hD4

private lemma mod_four_of_prime_sq_mul {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : (p ^ 2 * m) % 4 = 0 ∨ (p ^ 2 * m) % 4 = 3) : m % 4 = 0 ∨ m % 4 = 3 := by
  rwa [Nat.mul_mod, odd_sq_mod_four (hp.odd_of_ne_two hp2), one_mul, Nat.mod_mod] at h

private lemma eq_prime_pow_of_primeFactors_subset {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (hsub : m.primeFactors ⊆ {p}) : m = p ^ (m.factorization p) := by
  rw [← Nat.factorization_inj hm (pow_ne_zero _ hp.ne_zero)]; ext q
  rcases eq_or_ne q p with rfl | hqp
  · simp [hp.factorization_self]
  · by_cases hq : q.Prime
    · have hqm : q ∉ m.primeFactors := fun h ↦ hqp (Finset.mem_singleton.mp (hsub h))
      rw [Nat.factorization_eq_zero_of_not_dvd fun h ↦ hqm (Nat.mem_primeFactors.mpr ⟨hq, h, hm⟩),
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization,
        Finsupp.single_apply, ite_eq_right hqp.symm, mul_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime m hq, Nat.factorization_eq_zero_of_not_prime _ hq]

private lemma eq_prime_of_primeFactors_subset_not_sq {f p : ℕ} (hf₀ : f ≠ 0) (hp : p.Prime)
    (hpf : f.primeFactors ⊆ {p}) (hpd : p ∣ f) (hp2 : ¬ p ^ 2 ∣ f) : f = p := by
  have hf_pow := eq_prime_pow_of_primeFactors_subset hf₀ hp hpf
  have hge := Nat.Prime.factorization_pos_of_dvd hp hf₀ hpd
  have hlt : f.factorization p < 2 := by
    by_contra h2; push Not at h2; exact hp2 (hf_pow ▸ Nat.pow_dvd_pow p h2)
  rw [hf_pow, show f.factorization p = 1 by omega, pow_one]

private lemma kroneckerSym_neg_prime_pow_mul {p k D₁ q : ℕ} (hp : p.Prime)
    (hqp : Nat.Coprime (p ^ k) q) :
    TauCeti.kroneckerSym (-((p ^ (2 * k) * D₁ : ℕ) : ℤ)) q =
      TauCeti.kroneckerSym (-(D₁ : ℤ)) q := by
  rw [show -((p ^ (2 * k) * D₁ : ℕ) : ℤ) = -(D₁ : ℤ) * ((p ^ k : ℕ) : ℤ) ^ 2 by push_cast; ring]
  exact TauCeti.kroneckerSym_mul_sq (Int.natCast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero))
    (int_gcd_eq_one_of_nat hqp)

private lemma modifiedConductor_prime_mul_sq_eq {M p D : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M)
    (hD₀ : D ≠ 0) (hD4 : D % 4 = 0 ∨ D % 4 = 3) :
    modifiedConductor M 1 (p ^ 2 * D) = modifiedConductor M 1 D := by
  have hp2D₀ := mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hD₀
  have hp2D4 := prime_sq_mul_mod_four hp hD4
  refine Nat.dvd_antisymm ?_ ?_
  · have hpf₂ := primeFactors_modifiedConductor_subset M 1 (p ^ 2 * D); rw [mul_one] at hpf₂
    have hnpf₂ : ¬ p ∣ modifiedConductor M 1 (p ^ 2 * D) := fun h ↦ hpM (Nat.dvd_of_mem_primeFactors
      (hpf₂ (Nat.mem_primeFactors.mpr ⟨hp, h, (modifiedConductor_pos M 1 _).ne'⟩)))
    have hf₂_dvd : (modifiedConductor M 1 (p ^ 2 * D)) ^ 2 ∣ D :=
      ((hp.coprime_iff_not_dvd.mpr hnpf₂).symm.pow 2 2).dvd_of_dvd_mul_left
        (modifiedConductor_sq_dvd hp2D₀ hp2D4)
    refine dvd_modifiedConductor_of hD₀ hD4 hf₂_dvd (by simpa [mul_one] using hpf₂) ?_
    rcases eq_or_ne p 2 with rfl | hp2
    · exact mod_four_of_odd_sq_mul (Nat.odd_iff.mpr (by
        by_contra h; exact hnpf₂ (Nat.dvd_of_mod_eq_zero (by omega))))
        (Nat.mul_div_cancel' hf₂_dvd).symm hD4
    · have hmod := div_modifiedConductor_sq_mod_four (N₁ := M) (N₂ := 1) hp2D₀ hp2D4
      rw [Nat.mul_div_assoc _ hf₂_dvd] at hmod; exact mod_four_of_prime_sq_mul hp hp2 hmod
  · have hf₁_sq := modifiedConductor_sq_dvd (N₁ := M) (N₂ := 1) hD₀ hD4
    refine dvd_modifiedConductor_of hp2D₀ hp2D4 (dvd_mul_of_dvd_right hf₁_sq _)
      (primeFactors_modifiedConductor_subset M 1 D) ?_
    rw [Nat.mul_div_assoc _ hf₁_sq]
    exact prime_sq_mul_mod_four hp (div_modifiedConductor_sq_mod_four hD₀ hD4)

private lemma modifiedConductor_insert_eq {N₁ N₂ p D : ℕ} (hN₁ : N₁ ≠ 0) (hN₂ : N₂ ≠ 0)
    (hp : p.Prime) (hp₁ : ¬ p ∣ N₁) (hp₂ : ¬ p ∣ N₂) (hD₀ : D ≠ 0) (hD4 : D % 4 = 0 ∨ D % 4 = 3) :
    modifiedConductor N₁ (p * N₂) D =
      p ^ ((modifiedConductor N₁ (p * N₂) D).factorization p) * modifiedConductor N₁ N₂ D := by
  set f := modifiedConductor N₁ (p * N₂) D; set f' := modifiedConductor N₁ N₂ D
  have hf_pos := modifiedConductor_pos N₁ (p * N₂) D; have hf'_pos := modifiedConductor_pos N₁ N₂ D
  have hf'_dvd_f : f' ∣ f := dvd_modifiedConductor_of hD₀ hD4 (modifiedConductor_sq_dvd hD₀ hD4)
    ((primeFactors_modifiedConductor_subset N₁ N₂ D).trans fun q hq ↦ by
      rw [Nat.primeFactors_mul hN₁ hN₂] at hq
      rw [Nat.primeFactors_mul hN₁ (mul_ne_zero hp.ne_zero hN₂), primeFactors_mul_prime hp hN₂]
      exact (Finset.mem_union.mp hq).elim (Finset.mem_union_left _)
        (fun h ↦ Finset.mem_union_right _ (Finset.mem_insert_of_mem h)))
    (div_modifiedConductor_sq_mod_four hD₀ hD4)
  set m := f / f'; have hf_eq : f = m * f' := (Nat.div_mul_cancel hf'_dvd_f).symm
  have hm_nz : m ≠ 0 := fun h0 ↦ by
    have : f = 0 := by rw [hf_eq, h0, zero_mul]
    exact hf_pos.ne' this
  have hm_pf : m.primeFactors ⊆ {p} := fun q hq ↦ by
    have hq_in := primeFactors_modifiedConductor_subset N₁ (p * N₂) D (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hq,
        (Nat.dvd_of_mem_primeFactors hq).trans (Nat.div_dvd_of_dvd hf'_dvd_f), hf_pos.ne'⟩)
    rw [Nat.primeFactors_mul hN₁ (mul_ne_zero hp.ne_zero hN₂), primeFactors_mul_prime hp hN₂,
      Finset.mem_union, Finset.mem_insert] at hq_in
    rcases eq_or_ne q p with rfl | hqp
    · exact Finset.mem_singleton_self _
    · have hq_in' : q ∈ (N₁ * N₂).primeFactors := by
        rw [Nat.primeFactors_mul hN₁ hN₂]
        rcases hq_in with h1 | hpeq | h2 <;> [exact Finset.mem_union_left _ h1;
          exact absurd hpeq hqp; exact Finset.mem_union_right _ h2]
      have hD_eq : D / f' ^ 2 = m ^ 2 * (D / f ^ 2) := by
        have h2 := (Nat.mul_div_cancel'
          (modifiedConductor_sq_dvd (N₁ := N₁) (N₂ := p * N₂) hD₀ hD4)).symm
        (conv_lhs => rw [show D = f' ^ 2 * (m ^ 2 * (D / f ^ 2)) by
          rw [← mul_assoc, ← mul_pow, mul_comm f' m, ← hf_eq, ← h2]])
        exact Nat.mul_div_cancel_left _ (pow_pos hf'_pos 2)
      exact absurd (Nat.dvd_of_mem_primeFactors hq) (not_dvd_of_sq_dvd_div_modifiedConductor_sq
        hD₀ hD4 hq_in' ⟨D / f ^ 2, hD_eq⟩ (by
          rw [hD_eq, Nat.mul_div_cancel_left _ (pow_pos (Nat.pos_of_ne_zero hm_nz) 2)]
          exact div_modifiedConductor_sq_mod_four (N₁ := N₁) (N₂ := p * N₂) hD₀ hD4))
  have hnpf' : ¬ p ∣ f' := fun h ↦ by
    have hp_in := primeFactors_modifiedConductor_subset N₁ N₂ D
      (Nat.mem_primeFactors.mpr ⟨hp, h, hf'_pos.ne'⟩)
    rw [Nat.primeFactors_mul hN₁ hN₂, Finset.mem_union] at hp_in
    exact hp_in.elim (fun h1 ↦ hp₁ (Nat.dvd_of_mem_primeFactors h1))
      (fun h2 ↦ hp₂ (Nat.dvd_of_mem_primeFactors h2))
  have hfm : f.factorization p = m.factorization p := by
    rw [hf_eq, Nat.factorization_mul hm_nz hf'_pos.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnpf', add_zero]
  (conv_lhs => rw [hf_eq, eq_prime_pow_of_primeFactors_subset hm_nz hp hm_pf]); rw [hfm]

private lemma modifiedConductor_insert_props {N₁ N₂ p D : ℕ} (hN₁ : N₁ ≠ 0) (hN₂ : N₂ ≠ 0)
    (hp : p.Prime) (hp₁ : ¬ p ∣ N₁) (hp₂ : ¬ p ∣ N₂) (hD₀ : D ≠ 0) (hD4 : D % 4 = 0 ∨ D % 4 = 3) :
    let f := modifiedConductor N₁ (p * N₂) D; let f' := modifiedConductor N₁ N₂ D
    let k := f.factorization p; let D₀ := D / f ^ 2
    D / f' ^ 2 = p ^ (2 * k) * D₀ ∧ D₀ ≠ 0 ∧ (D₀ % 4 = 0 ∨ D₀ % 4 = 3) ∧
      (∀ d : ℕ, d ^ 2 ∣ D₀ → (D₀ / d ^ 2) % 4 = 0 ∨ (D₀ / d ^ 2) % 4 = 3 → ¬ p ∣ d) := by
  have hins := modifiedConductor_insert_eq hN₁ hN₂ hp hp₁ hp₂ hD₀ hD4
  set f := modifiedConductor N₁ (p * N₂) D; set f' := modifiedConductor N₁ N₂ D
  set k := f.factorization p; set D₀ := D / f ^ 2
  have hD := (Nat.mul_div_cancel' (modifiedConductor_sq_dvd (N₁ := N₁) (N₂ := p * N₂) hD₀ hD4)).symm
  have hD' := (Nat.mul_div_cancel' (modifiedConductor_sq_dvd (N₁ := N₁) (N₂ := N₂) hD₀ hD4)).symm
  refine ⟨mul_left_cancel₀ (pow_ne_zero 2 (modifiedConductor_pos N₁ N₂ D).ne') ?_, ?_,
    div_modifiedConductor_sq_mod_four (N₁ := N₁) (N₂ := p * N₂) hD₀ hD4, fun d hdsq hdmod ↦ ?_⟩
  · calc f' ^ 2 * (D / f' ^ 2) = D := hD'.symm
      _ = f ^ 2 * D₀ := hD
      _ = f' ^ 2 * (p ^ (2 * k) * D₀) := by rw [hins]; ring
  · intro h0; change D₀ = 0 at h0; change D = f ^ 2 * D₀ at hD
    rw [h0, mul_zero] at hD; exact hD₀ hD
  · exact not_dvd_of_sq_dvd_div_modifiedConductor_sq (N₁ := N₁) (N₂ := p * N₂) hD₀ hD4
      (by rw [Nat.primeFactors_mul hN₁ (mul_ne_zero hp.ne_zero hN₂), primeFactors_mul_prime hp hN₂]
          exact Finset.mem_union_right _ (Finset.mem_insert_self p _)) hdsq hdmod

/-- **Prime-square shift identity**: for squarefree `M`, prime `p`
with `¬ p ∣ M`, and `D : ℕ` with `D = 0 ∨ D % 4 = 0 ∨ D % 4 = 3`,
`H^{(M, 1)}(p ^ 2 * D) - p * H^{(M, 1)}(D) = H^{(p * M, 1)}(D)`. -/
theorem modifiedHurwitzClassNumber_prime_sq {M p D : ℕ} (hM : Squarefree M) (hp : p.Prime)
    (hpM : ¬ p ∣ M) (hD : D = 0 ∨ D % 4 = 0 ∨ D % 4 = 3) :
    modifiedHurwitzClassNumber M 1 (p ^ 2 * D) - (p : ℚ) * modifiedHurwitzClassNumber M 1 D =
      modifiedHurwitzClassNumber (p * M) 1 D := by
  have hM₀ := hM.ne_zero
  rcases eq_or_ne D 0 with rfl | hD₀
  · simp only [mul_zero, modifiedHurwitzClassNumber_zero, Nat.primeFactors_one, Finset.prod_empty,
      mul_one, primeFactors_mul_prime hp hM₀,
      Finset.prod_insert (not_mem_primeFactors_of_not_dvd hpM)]
    ring
  · have hD4 : D % 4 = 0 ∨ D % 4 = 3 := hD.resolve_left hD₀
    rw [modifiedHurwitzClassNumber_of_pos M 1 (mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hD₀)
        (prime_sq_mul_mod_four hp hD4), modifiedHurwitzClassNumber_of_pos M 1 hD₀ hD4,
      modifiedHurwitzClassNumber_of_pos (p * M) 1 hD₀ hD4]
    simp only [Nat.primeFactors_one, Finset.prod_empty, mul_one]
    have hcond_eq := modifiedConductor_prime_mul_sq_eq hp hpM hD₀ hD4
    have hcond_ins : modifiedConductor (p * M) 1 D = modifiedConductor M (p * 1) D :=
      modifiedConductor_congr_primeFactors (by rw [mul_one, mul_one, mul_comm])
    obtain ⟨hD₀_eq, hD₁_nz, hD₁4, hmax⟩ :=
      modifiedConductor_insert_props hM₀ one_ne_zero hp hpM hp.not_dvd_one hD₀ hD4
    rw [← hcond_ins] at hD₀_eq hD₁_nz hD₁4 hmax
    set f' := modifiedConductor M 1 D; set f := modifiedConductor (p * M) 1 D
    set k := f.factorization p; set D₀ := D / f' ^ 2; set D₁ := D / f ^ 2
    have hD_f' := (Nat.mul_div_cancel' (modifiedConductor_sq_dvd (N₁ := M) (N₂ := 1) hD₀ hD4)).symm
    change D = f' ^ 2 * D₀ at hD_f'
    have hp2D_div : (p ^ 2 * D) / f' ^ 2 = p ^ (2 * (k + 1)) * D₁ := by
      rw [show p ^ 2 * D = f' ^ 2 * (p ^ (2 * (k + 1)) * D₁) by rw [hD_f', hD₀_eq]; ring,
        Nat.mul_div_cancel_left _ (pow_pos (modifiedConductor_pos M 1 D) 2)]
    have hP (m : ℕ) : (∏ q ∈ M.primeFactors,
        (1 - (kroneckerSym (-((p ^ (2 * m) * D₁ : ℕ) : ℤ)) q : ℚ))) =
        ∏ q ∈ M.primeFactors, (1 - (kroneckerSym (-(D₁ : ℤ)) q : ℚ)) :=
      Finset.prod_congr rfl fun q hq ↦ by
        rw [kroneckerSym_neg_prime_pow_mul hp ((hp.coprime_iff_not_dvd.mpr
          fun h ↦ hpM (h.trans (Nat.dvd_of_mem_primeFactors hq))).pow_left m)]
    rw [hcond_eq]; change _ = _; rw [hp2D_div]
    rw [hD₀_eq, hP (k + 1), hP k,
      primeFactors_mul_prime hp hM₀, Finset.prod_insert (not_mem_primeFactors_of_not_dvd hpM)]
    set P := ∏ q ∈ M.primeFactors, (1 - (kroneckerSym (-(D₁ : ℤ)) q : ℚ))
    linear_combination P * hurwitzClassNumber_prime_pow_succ_sub hD₁_nz hD₁4 hp hmax k

/-- Recurrence inserting a prime `p` into the second argument `N₂`:
`H^{(N₁, p * N₂)}(D) = 2 * H^{(N₁, N₂)}(D) - H^{(N₁ * p, N₂)}(D)`. -/
theorem modifiedHurwitzClassNumber_insert_right {N₁ N₂ p : ℕ} (hN₁ : N₁ ≠ 0) (hN₂ : N₂ ≠ 0)
    (hp : p.Prime) (hp₁ : ¬ p ∣ N₁) (hp₂ : ¬ p ∣ N₂) (D : ℕ) :
    modifiedHurwitzClassNumber N₁ (p * N₂) D =
      2 * modifiedHurwitzClassNumber N₁ N₂ D - modifiedHurwitzClassNumber (N₁ * p) N₂ D := by
  rcases eq_or_ne D 0 with rfl | hD₀
  · simp only [modifiedHurwitzClassNumber_zero, primeFactors_mul_prime hp hN₂,
      Finset.prod_insert (not_mem_primeFactors_of_not_dvd hp₂), mul_comm N₁ p,
      primeFactors_mul_prime hp hN₁, Finset.prod_insert (not_mem_primeFactors_of_not_dvd hp₁)]; ring
  · by_cases hmod : D % 4 = 1 ∨ D % 4 = 2
    · simp only [modifiedHurwitzClassNumber_eq_zero_of_mod_four hmod]; ring
    · have hD4 : D % 4 = 0 ∨ D % 4 = 3 := by omega
      rw [modifiedHurwitzClassNumber_of_pos N₁ (p * N₂) hD₀ hD4,
        modifiedHurwitzClassNumber_of_pos N₁ N₂ hD₀ hD4,
        modifiedHurwitzClassNumber_of_pos (N₁ * p) N₂ hD₀ hD4]
      have hcond_same : modifiedConductor (N₁ * p) N₂ D = modifiedConductor N₁ (p * N₂) D :=
        modifiedConductor_congr_primeFactors (by rw [mul_assoc])
      have hins := modifiedConductor_insert_eq hN₁ hN₂ hp hp₁ hp₂ hD₀ hD4
      obtain ⟨hD₀'_eq, hD₀_nz, hD₀4, hmax⟩ :=
        modifiedConductor_insert_props hN₁ hN₂ hp hp₁ hp₂ hD₀ hD4
      set f := modifiedConductor N₁ (p * N₂) D; set f' := modifiedConductor N₁ N₂ D
      set k := f.factorization p; set D₀ := D / f ^ 2; set D₀' := D / f' ^ 2
      have hP₁ : (∏ q ∈ N₁.primeFactors, (1 - (kroneckerSym (-(D₀' : ℤ)) q : ℚ))) =
          ∏ q ∈ N₁.primeFactors, (1 - (kroneckerSym (-(D₀ : ℤ)) q : ℚ)) :=
        Finset.prod_congr rfl fun q hq ↦ by
          rw [hD₀'_eq, kroneckerSym_neg_prime_pow_mul hp
            ((hp.coprime_iff_not_dvd.mpr
              fun h ↦ hp₁ (h.trans (Nat.dvd_of_mem_primeFactors hq))).pow_left k)]
      have hP₂ : (∏ q ∈ N₂.primeFactors, (2 * (q : ℚ) * (q ^ (f'.factorization q) : ℚ) - q - 1 -
            (kroneckerSym (-(D₀' : ℤ)) q : ℚ) * (2 * (q ^ (f'.factorization q) : ℚ) - q - 1)) /
            (q - 1)) =
          ∏ q ∈ N₂.primeFactors, (2 * (q : ℚ) * (q ^ (f.factorization q) : ℚ) - q - 1 -
            (kroneckerSym (-(D₀ : ℤ)) q : ℚ) * (2 * (q ^ (f.factorization q) : ℚ) - q - 1)) /
            (q - 1) := Finset.prod_congr rfl fun q hq ↦ by
        have hqp_ne : p ≠ q := fun h ↦ hp₂ (h ▸ Nat.dvd_of_mem_primeFactors hq)
        have hqp := (hp.coprime_iff_not_dvd.mpr fun h ↦
          hp₂ (h.trans (Nat.dvd_of_mem_primeFactors hq))).pow_left k
        have hfac : f'.factorization q = f.factorization q := by
          (conv_rhs => rw [hins]); rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero)
            (modifiedConductor_pos N₁ N₂ D).ne', Finsupp.add_apply, Nat.factorization_pow,
            Finsupp.smul_apply, smul_eq_mul, hp.factorization, Finsupp.single_apply,
            ite_eq_right hqp_ne, mul_zero, zero_add]
        rw [hfac, hD₀'_eq, kroneckerSym_neg_prime_pow_mul hp hqp]
      have hp1 : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
      rw [hcond_same]; dsimp only
      change (hurwitzClassNumber D₀ * _) * _ = 2 * (hurwitzClassNumber D₀' * _ * _) - _
      rw [primeFactors_mul_prime hp hN₂, Finset.prod_insert (not_mem_primeFactors_of_not_dvd hp₂),
        mul_comm N₁ p, primeFactors_mul_prime hp hN₁,
        Finset.prod_insert (not_mem_primeFactors_of_not_dvd hp₁), hP₁, hP₂, hD₀'_eq]
      set A := ∏ q ∈ N₁.primeFactors, (1 - (kroneckerSym (-(D₀ : ℤ)) q : ℚ))
      set B := ∏ q ∈ N₂.primeFactors, (2 * (q : ℚ) * (q ^ (f.factorization q) : ℚ) - q - 1 -
        (kroneckerSym (-(D₀ : ℤ)) q : ℚ) * (2 * (q ^ (f.factorization q) : ℚ) - q - 1)) / (q - 1)
      apply mul_left_cancel₀ hp1
      have h_lhs : ((p : ℚ) - 1) * (hurwitzClassNumber D₀ * A *
            ((2 * (p : ℚ) * (p ^ k : ℚ) - p - 1 -
              (kroneckerSym (-(D₀ : ℤ)) p : ℚ) * (2 * (p ^ k : ℚ) - p - 1)) / (p - 1) * B)) =
          hurwitzClassNumber D₀ * (2 * (p : ℚ) * (p ^ k : ℚ) - p - 1 -
            (kroneckerSym (-(D₀ : ℤ)) p : ℚ) * (2 * (p ^ k : ℚ) - p - 1)) * (A * B) := by
        push_cast [k]; field_simp [hp1]
      rw [h_lhs]
      linear_combination -2 * (A * B) * hurwitzClassNumber_prime_pow_mul hD₀_nz hD₀4 hp hmax k

/-- **M\"obius expansion**: for coprime squarefree `N₁, N₂`,
`H^{(N₁, N₂)}(D) = ∑_{n ∣ N₂} μ(n) * 2^{e(N₂ / n)} * H^{(N₁ * n, 1)}(D)`. -/
theorem modifiedHurwitzClassNumber_mobius_expansion {N₁ N₂ : ℕ} (hN₁ : Squarefree N₁)
    (hN₂ : Squarefree N₂) (hcop : Nat.Coprime N₁ N₂) (D : ℕ) :
    modifiedHurwitzClassNumber N₁ N₂ D =
      ∑ n ∈ N₂.divisors, (ArithmeticFunction.moebius n : ℚ) *
        (2 : ℚ) ^ (N₂ / n).primeFactors.card * modifiedHurwitzClassNumber (N₁ * n) 1 D := by
  induction N₂ using Nat.strong_induction_on generalizing N₁ with
  | ind N₂ ih =>
    rcases eq_or_ne N₂ 1 with rfl | hN₂_ne
    · simp
    · obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hN₂_ne
      set M := N₂ / p; have hN₂_eq : N₂ = p * M := (Nat.mul_div_cancel' hp_dvd).symm
      have hM_sf := hN₂.squarefree_of_dvd (Nat.div_dvd_of_dvd hp_dvd)
      have hpM : ¬ p ∣ M := fun h ↦
        hp.ne_one (Nat.isUnit_iff.mp (hN₂ p (hN₂_eq ▸ mul_dvd_mul_left p h)))
      have hp_cop_M := hp.coprime_iff_not_dvd.mpr hpM
      have hN₁_cop_p := hcop.coprime_dvd_right hp_dvd
      have hN₁_cop_M := hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hp_dvd)
      have hp₁ : ¬ p ∣ N₁ := fun h ↦ hp.ne_one (Nat.dvd_one.mp (by
        have := Nat.dvd_gcd h (dvd_refl p); rwa [hN₁_cop_p] at this))
      have hM_lt := Nat.div_lt_self (Nat.pos_of_ne_zero hN₂.ne_zero) hp.one_lt
      rw [hN₂_eq, modifiedHurwitzClassNumber_insert_right hN₁.ne_zero hM_sf.ne_zero hp hp₁ hpM,
        ih M hM_lt hN₁ hM_sf hN₁_cop_M, ih M hM_lt ((Nat.squarefree_mul hN₁_cop_p).mpr
          ⟨hN₁, hp.squarefree⟩) hM_sf (hN₁_cop_M.mul_left hp_cop_M),
        sum_divisors_mul_of_coprime hp.ne_zero hM_sf.ne_zero hp_cop_M, Nat.Prime.divisors hp,
        Finset.sum_pair hp.ne_one.symm, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun y hy ↦ ?_
      · have hy_dvd := (Nat.mem_divisors.mp hy).1
        have hMy₀ := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM_sf.ne_zero) hy_dvd)
          (Nat.pos_of_mem_divisors hy)).ne'
        rw [one_mul, Nat.mul_div_assoc p hy_dvd, primeFactors_mul_prime hp hMy₀,
          Finset.card_insert_of_notMem (not_mem_primeFactors_of_not_dvd
            fun h ↦ hpM (h.trans (Nat.div_dvd_of_dvd hy_dvd))), pow_succ]; ring
      · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
            (hp_cop_M.coprime_dvd_right (Nat.mem_divisors.mp hy).1),
          ArithmeticFunction.moebius_apply_prime hp, Nat.mul_div_mul_left _ _ hp.pos,
          mul_assoc N₁ p y]; push_cast; ring

/-! ### Conductor and local-factor evaluation helpers -/

/-- Criterion forcing `modifiedConductor N₁ N₂ D = 1`. -/
theorem modifiedConductor_eq_one_of {N₁ N₂ D : ℕ} (hD₀ : D ≠ 0) (hD4 : D % 4 = 0 ∨ D % 4 = 3)
    (hpf : ∀ p ∈ (N₁ * N₂).primeFactors,
      ¬ p ^ 2 ∣ D ∨ (p = 2 ∧ ¬ 16 ∣ D ∧ ((D / 4) % 4 = 1 ∨ (D / 4) % 4 = 2))) :
    modifiedConductor N₁ N₂ D = 1 := by
  set f := modifiedConductor N₁ N₂ D; have hf_pos := modifiedConductor_pos N₁ N₂ D
  by_contra hf1; obtain ⟨p, hp, hpf_dvd⟩ := Nat.exists_prime_and_dvd hf1
  have hpsq : p ^ 2 ∣ D := (pow_dvd_pow_of_dvd hpf_dvd 2).trans (modifiedConductor_sq_dvd hD₀ hD4)
  rcases hpf p (primeFactors_modifiedConductor_subset N₁ N₂ D
      (Nat.mem_primeFactors.mpr ⟨hp, hpf_dvd, hf_pos.ne'⟩)) with hno | ⟨rfl, h16, _⟩
  · exact hno hpsq
  · have hpf2 : f.primeFactors ⊆ {2} := fun q hq ↦ by
      rcases hpf q (primeFactors_modifiedConductor_subset N₁ N₂ D hq) with hno | ⟨rfl, _⟩
      · exact absurd ((pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hq) 2).trans
          (modifiedConductor_sq_dvd hD₀ hD4)) hno
      · exact Finset.mem_singleton_self _
    have hf2 := eq_prime_of_primeFactors_subset_not_sq hf_pos.ne' Nat.prime_two hpf2 hpf_dvd
      (fun h4 ↦ h16 ((by decide : 16 ∣ 4 ^ 2).trans
        ((pow_dvd_pow_of_dvd h4 2).trans (modifiedConductor_sq_dvd hD₀ hD4))))
    have hdiv := div_modifiedConductor_sq_mod_four (N₁ := N₁) (N₂ := N₂) hD₀ hD4
    rw [hf2] at hdiv; omega

private lemma not_odd_prime_sq_dvd_mul_pow2 {p d c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : Squarefree d) (hc : c = 4 ∨ c = 8) : ¬ p ^ 2 ∣ c * d := fun h ↦ by
  have hcop : Nat.Coprime (p ^ 2) c := by
    refine (hp.coprime_iff_not_dvd.mpr fun hpc ↦ hp2 ?_).pow_left 2
    rcases hc with rfl | rfl
    · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hpc))
    · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hpc))
  exact hp.ne_one (Nat.isUnit_iff.mp (hd p (by rw [← sq]; exact hcop.dvd_of_dvd_mul_left h)))

/-- For squarefree `d` and `c ∈ {4, 8}`, if `16 ∤ c * d` and `(c * d) / 4 ≡ 1, 2 (mod 4)`, then
`modifiedConductor N₁ N₂ (c * d) = 1`. -/
theorem modifiedConductor_pow2_mul_eq_one {N₁ N₂ d c : ℕ} (hd : Squarefree d)
    (hc : c = 4 ∨ c = 8) (h16 : ¬ 16 ∣ c * d)
    (hmod : ((c * d) / 4) % 4 = 1 ∨ ((c * d) / 4) % 4 = 2) :
    modifiedConductor N₁ N₂ (c * d) = 1 :=
  modifiedConductor_eq_one_of (mul_ne_zero (by rcases hc with rfl | rfl <;> decide) hd.ne_zero)
    (Or.inl (by rcases hc with rfl | rfl <;> omega)) fun p hp ↦ by
      rcases eq_or_ne p 2 with rfl | hp2
      · exact Or.inr ⟨rfl, h16, hmod⟩
      · exact Or.inl (not_odd_prime_sq_dvd_mul_pow2 (Nat.prime_of_mem_primeFactors hp) hp2 hd hc)

/-- For odd squarefree `d ≡ 3 (mod 4)` and `2 ∣ N₁ * N₂ ≠ 0`,
`modifiedConductor N₁ N₂ (4 * d) = 2`. -/
theorem modifiedConductor_four_mul_eq_two {N₁ N₂ d : ℕ} (hd : Squarefree d) (hdodd : Odd d)
    (hd4 : d % 4 = 3) (h2 : 2 ∣ N₁ * N₂) (hM₀ : N₁ * N₂ ≠ 0) :
    modifiedConductor N₁ N₂ (4 * d) = 2 := by
  have hD₀ : 4 * d ≠ 0 := mul_ne_zero (by decide) hd.ne_zero
  have hD4 : (4 * d) % 4 = 0 ∨ (4 * d) % 4 = 3 := Or.inl (by omega)
  have h2_dvd := dvd_modifiedConductor_of hD₀ hD4 (dvd_mul_right 4 d)
    (by rw [Nat.prime_two.primeFactors, Finset.singleton_subset_iff]
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hM₀⟩)
    (by rw [show (4 * d) / 2 ^ 2 = d from by omega]; exact Or.inr hd4)
  have hpf2 : (modifiedConductor N₁ N₂ (4 * d)).primeFactors ⊆ {2} := fun q hq ↦ by
    by_contra hq2
    have hqsq : q ^ 2 ∣ 4 * d :=
      (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hq) 2).trans
        (modifiedConductor_sq_dvd hD₀ hD4)
    exact not_odd_prime_sq_dvd_mul_pow2 (Nat.prime_of_mem_primeFactors hq)
      (Finset.mem_singleton.not.mp hq2) hd (Or.inl rfl) hqsq
  have h16 : ¬ 16 ∣ 4 * d := fun ⟨k, hk⟩ ↦ by obtain ⟨t, ht⟩ := hdodd; omega
  exact eq_prime_of_primeFactors_subset_not_sq (modifiedConductor_pos N₁ N₂ (4 * d)).ne'
    Nat.prime_two hpf2 h2_dvd (fun h4 ↦ h16 ((by decide : 16 ∣ 4 ^ 2).trans
      ((pow_dvd_pow_of_dvd h4 2).trans (modifiedConductor_sq_dvd hD₀ hD4))))

/-- For a prime `p` with `¬ p ^ 2 ∣ D`, `modifiedConductor p 1 D = 1`. -/
theorem modifiedConductor_prime_eq_one {p D : ℕ} (hp : p.Prime) (hD₀ : D ≠ 0)
    (hD4 : D % 4 = 0 ∨ D % 4 = 3) (hnsq : ¬ p ^ 2 ∣ D) : modifiedConductor p 1 D = 1 :=
  modifiedConductor_eq_one_of hD₀ hD4 fun q hq ↦ by
    rw [mul_one, hp.primeFactors, Finset.mem_singleton] at hq; exact Or.inl (hq ▸ hnsq)

/-- Simplified product formula for $H^{(N_1, N_2)}(D)$ when `modifiedConductor N₁ N₂ D = 1`. -/
theorem modifiedHurwitzClassNumber_of_conductor_one {N₁ N₂ D : ℕ} (hD₀ : D ≠ 0)
    (hD4 : D % 4 = 0 ∨ D % 4 = 3) (hf : modifiedConductor N₁ N₂ D = 1) :
    modifiedHurwitzClassNumber N₁ N₂ D = TauCeti.hurwitzClassNumber D *
      (∏ p ∈ N₁.primeFactors, (1 - (TauCeti.kroneckerSym (-(D : ℤ)) p : ℚ))) *
      (∏ p ∈ N₂.primeFactors, (1 + (TauCeti.kroneckerSym (-(D : ℤ)) p : ℚ))) := by
  rw [modifiedHurwitzClassNumber_of_pos N₁ N₂ hD₀ hD4]
  simp only [hf, one_pow, Nat.div_one, Nat.factorization_one, Finsupp.coe_zero,
    Pi.zero_apply, pow_zero]
  congr 1; exact Finset.prod_congr rfl fun p hp ↦
    modifiedHurwitzClassNumber_factor_one (Nat.prime_of_mem_primeFactors hp).ne_one _

end QuaternionEichler
