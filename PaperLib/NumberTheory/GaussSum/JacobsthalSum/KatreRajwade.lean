module

public import PaperLib.NumberTheory.GaussSum.JacobsthalSum.Basic
public import Mathlib.NumberTheory.JacobiSum.Basic

import PaperLib.NumberTheory.GaussSum.JacobiSum
import PaperLib.NumberTheory.MulChar.DavenportHasse
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Quartic Jacobi Sums and Katre–Rajwade Evaluations of Jacobsthal Sums

This module connects the Jacobsthal sum $\phi_F(1)$ over a finite field $F$ with
$|F| \equiv 1 \pmod{4}$ to the real part of a quartic Jacobi sum $J(\chi, \chi) \in \mathbb{Z}[i]$,
establishes the congruences $\mathrm{Re}(-J(\chi, \chi)) \equiv 1 \pmod{4}$ and
$2 \mid \mathrm{Im}(-J(\chi, \chi))$ via the involution $y \mapsto 1 - y$ on
$F \setminus \{0, 1\}$, and applies the Davenport–Hasse norm-lift relation (for split primes
$p \equiv 1 \pmod{4}$) and Gaussian primality (for inert primes $p \equiv 3 \pmod{4}$ with
$2 \mid d$) to prove the Katre–Rajwade evaluation of $\phi_F(a)$ at every nonzero square $a \in F$,
including explicit specializations at $a = 1$ and $a = -1$.

## Main declarations

* `PaperLib.FiniteField.jacobsthalSum_one_eq_two_mul_re_jacobiSum`,
  `PaperLib.FiniteField.neg_jacobiSum_gaussianInt_spec`: quartic Jacobi-sum bridge
  $\phi_F(1) = 2\,\mathrm{Re}(J(\chi, \chi))$ and Gaussian-integer norm/congruence specification
  for $-J(\chi, \chi)$.
* `PaperLib.FiniteField.jacobsthalSum_eq_jacobsthalSum_one_of_isFourthPower`,
  `PaperLib.FiniteField.jacobsthalSum_eq_neg_jacobsthalSum_one_of_isSquare_not_isFourthPower`:
  reduction of $\phi_F(a)$ at nonzero squares to $\pm \phi_F(1)$.
* `PaperLib.FiniteField.jacobsthalSum_one_of_card_eq_prime_pow_mod_four_eq_one`,
  `PaperLib.FiniteField.jacobsthalSum_of_isFourthPower_of_mod_four_eq_one`,
  `PaperLib.FiniteField.jacobsthalSum_of_isSquare_not_isFourthPower_of_mod_four_eq_one`:
  Katre–Rajwade evaluations at $1$ and nonzero squares for split prime powers $p^d$
  ($p \equiv 1 \pmod{4}$).
* `PaperLib.FiniteField.jacobsthalSum_one_of_card_eq_prime_pow_mod_four_eq_three`,
  `PaperLib.FiniteField.jacobsthalSum_of_isFourthPower_of_mod_four_eq_three`,
  `PaperLib.FiniteField.jacobsthalSum_of_isSquare_not_isFourthPower_of_mod_four_eq_three`:
  Katre–Rajwade evaluations at $1$ and nonzero squares for inert even prime powers $p^d$
  ($p \equiv 3 \pmod{4}$, $2 \mid d$).
* `PaperLib.FiniteField.jacobsthalSum_neg_one_eq_jacobsthalSum_one`,
  `PaperLib.FiniteField.jacobsthalSum_neg_one_eq_neg_jacobsthalSum_one`,
  `PaperLib.FiniteField.jacobsthalSum_neg_one_of_card_mod_eight_eq_one`,
  `PaperLib.FiniteField.jacobsthalSum_neg_one_of_prime_mod_four_eq_three`,
  `PaperLib.FiniteField.jacobsthalSum_neg_one_of_card_mod_eight_eq_five`: specializations at
  $a = -1$ according to $|F| \bmod 8$.
-/

public section

namespace PaperLib

namespace FiniteField

/-! ### 1. Quartic Character, Involution Pairing, and Gaussian-Integer Helpers -/

section QuarticJacobiHelpers

private lemma ringChar_ne_two_of_card_mod_four_eq_one {F : Type*} [Field F] [Fintype F]
    (hF4 : Fintype.card F % 4 = 1) : ringChar F ≠ 2 := by
  intro h2
  have hev := FiniteField.even_card_of_char_two h2
  omega

private lemma isPrimitiveRoot_gaussianInt_i : IsPrimitiveRoot (⟨0, 1⟩ : GaussianInt) 4 := by
  refine ⟨by decide, fun l hl ↦ ?_⟩
  have hC : Complex.I ^ l = 1 := by
    have h := congrArg GaussianInt.toComplex hl
    rw [map_pow, map_one] at h
    simpa [GaussianInt.toComplex_def] using h
  exact Complex.isPrimitiveRoot_I.dvd_of_pow_eq_one l hC

private lemma orderOf_ringHomComp_of_injective {F R S : Type*} [Field F] [CommRing R]
    [CommRing S] {f : R →+* S} (hf : Function.Injective f) (χ : MulChar F R) :
    orderOf (χ.ringHomComp f) = orderOf χ := by
  let φ : MulChar F R →* MulChar F S :=
    { toFun := fun ψ ↦ ψ.ringHomComp f
      map_one' := by ext x; simp
      map_mul' := fun ψ₁ ψ₂ ↦ by ext x; simp }
  have hφ_inj : Function.Injective φ := fun ψ₁ ψ₂ h ↦ by
    ext x
    exact hf (DFunLike.congr_fun h (x : F))
  exact orderOf_injective φ hφ_inj χ

private lemma mulChar_sq_eq_quadraticChar_complex {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {χ : MulChar F ℂ} (hχ : orderOf χ = 4) :
    χ ^ 2 = (quadraticChar F).ringHomComp (Int.castRingHom ℂ) := by
  let qχ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  rw [MulChar.eq_iff hg]
  have hχ2_ne : χ ^ 2 ≠ 1 := pow_ne_one_of_lt_orderOf (by decide) (by omega)
  have hχ2_sq : ((χ ^ 2) (g : F)) ^ 2 = 1 := by
    have h4 : χ ^ 4 = 1 := hχ ▸ pow_orderOf_eq_one χ
    calc ((χ ^ 2) (g : F)) ^ 2 = ((χ ^ 2) ^ 2) (g : F) :=
          (MulChar.pow_apply' (χ ^ 2) (by decide : 2 ≠ 0) (g : F)).symm
      _ = (χ ^ 4) (g : F) := by rw [← pow_mul]
      _ = 1 := by rw [h4]; exact MulChar.one_apply g.isUnit
  have hχ2_val : (χ ^ 2) (g : F) = -1 := by
    rcases sq_eq_one_iff.mp hχ2_sq with h1 | hm1
    · exfalso
      apply hχ2_ne
      rw [MulChar.eq_iff hg, MulChar.one_apply g.isUnit]
      exact h1
    · exact hm1
  have hq_sq : (qχ (g : F)) ^ 2 = 1 := by
    change ((quadraticChar F (g : F) : ℂ)) ^ 2 = 1
    exact_mod_cast quadraticChar_sq_one g.ne_zero
  have hq_val : qχ (g : F) = -1 := by
    rcases sq_eq_one_iff.mp hq_sq with h1 | hm1
    · exfalso
      apply quadraticChar_ne_one hF
      rw [MulChar.eq_iff hg, MulChar.one_apply g.isUnit]
      exact Int.cast_injective (α := ℂ) (by simpa [qχ] using h1)
    · exact hm1
  rw [hχ2_val, hq_val]

private lemma sum_even_of_fixed_point_free_invol {α : Type*} (τ : α → α) (g : α → ℤ) :
    ∀ (n : ℕ) (s : Finset α), s.card = n →
      (∀ x ∈ s, τ x ∈ s) → (∀ x ∈ s, τ (τ x) = x) → (∀ x ∈ s, τ x ≠ x) →
      (∀ x ∈ s, g (τ x) = g x) → 2 ∣ ∑ x ∈ s, g x := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hcard hmem hinv hne hg
    rcases Finset.eq_empty_or_nonempty s with rfl | ⟨a, ha⟩
    · simp
    · have hτa_mem : τ a ∈ s := hmem a ha
      have hτa_ne : τ a ≠ a := hne a ha
      set s₁ := s.erase a
      set s₂ := s₁.erase (τ a)
      have hτa_mem₁ : τ a ∈ s₁ := Finset.mem_erase.mpr ⟨hτa_ne, hτa_mem⟩
      have hcard_lt : s₂.card < n := by
        have h1 : s₁.card = n - 1 := by rw [Finset.card_erase_of_mem ha, hcard]
        have h2 : s₂.card = s₁.card - 1 := Finset.card_erase_of_mem hτa_mem₁
        have hpos : 1 ≤ s₁.card := Finset.card_pos.mpr ⟨τ a, hτa_mem₁⟩
        omega
      have hs₂_sub : s₂ ⊆ s := fun x hx ↦
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
      have hs₂_mem : ∀ x ∈ s₂, τ x ∈ s₂ := by
        intro x hx
        have hx₁ := Finset.mem_erase.mp hx
        have hx₀ := Finset.mem_erase.mp hx₁.2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem x hx₀.2⟩⟩
        · intro heq
          have : x = a := by rw [← hinv x hx₀.2, heq, hinv a ha]
          exact hx₀.1 this
        · intro heq
          have : x = τ a := by rw [← hinv x hx₀.2, heq]
          exact hx₁.1 this
      have hdvd_s₂ : 2 ∣ ∑ x ∈ s₂, g x :=
        ih s₂.card hcard_lt s₂ rfl hs₂_mem
          (fun x hx ↦ hinv x (hs₂_sub hx))
          (fun x hx ↦ hne x (hs₂_sub hx))
          (fun x hx ↦ hg x (hs₂_sub hx))
      have hsum : ∑ x ∈ s, g x = 2 * g a + ∑ x ∈ s₂, g x := by
        rw [← Finset.add_sum_erase s g ha, ← Finset.add_sum_erase s₁ g hτa_mem₁, hg a ha]
        ring
      rw [hsum]
      exact dvd_add (dvd_mul_right 2 _) hdvd_s₂

private lemma gaussianInt_pow_four_eq_one_cases {u : GaussianInt} (hu : u ^ 4 = 1) :
    u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  have hn : u.norm ^ 4 = 1 := by
    change Zsqrtd.normMonoidHom u ^ 4 = 1
    rw [← map_pow, hu, map_one]
  have hnonneg : 0 ≤ u.norm := GaussianInt.norm_nonneg u
  have h1 : u.norm = 1 := by nlinarith [sq_nonneg u.norm, sq_nonneg (u.norm ^ 2 - 1)]
  exact GaussianInt.eq_unit_of_norm_eq_one h1

private lemma gaussianInt_sub_one_sq_mod {u : GaussianInt} (hu : u ^ 4 = 1) :
    4 ∣ ((u - 1) ^ 2).re ∧ 2 ∣ ((u - 1) ^ 2).im := by
  rcases gaussianInt_pow_four_eq_one_cases hu with rfl | rfl | rfl | rfl <;> decide

private lemma gaussianInt_sub_one_mul_sub_one_even {u v : GaussianInt}
    (hu : u ^ 4 = 1) (hv : v ^ 4 = 1) :
    2 ∣ ((u - 1) * (v - 1)).re ∧ 2 ∣ ((u - 1) * (v - 1)).im := by
  rcases gaussianInt_pow_four_eq_one_cases hu with rfl | rfl | rfl | rfl <;>
    rcases gaussianInt_pow_four_eq_one_cases hv with rfl | rfl | rfl | rfl <;> decide

private lemma ringChar_and_pos_of_card_eq_prime_pow {F : Type*} [Field F] [Fintype F]
    {p d : ℕ} (hp : p.Prime) (hcard : Fintype.card F = p ^ d) :
    ringChar F = p ∧ 1 ≤ d := by
  obtain ⟨n, hq, hcard'⟩ := FiniteField.card F (ringChar F)
  have heq : p ^ d = ringChar F ^ (n : ℕ) := hcard.symm.trans hcard'
  have hdvd : ringChar F ∣ p ^ d := by
    rw [heq]
    exact dvd_pow_self _ n.ne_zero
  have hchar : ringChar F = p :=
    (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd)
  have heq' : p ^ d = p ^ (n : ℕ) := by rwa [hchar] at heq
  have hd : d = n := Nat.pow_right_injective hp.two_le heq'
  exact ⟨hchar, hd ▸ n.pos⟩

private lemma gaussianInt_inert_pow_factor {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    ∀ (k : ℕ) (z : GaussianInt), z.norm = (p : ℤ) ^ (2 * k) →
      ∃ u : GaussianInt, u.norm = 1 ∧ z = u * (p : GaussianInt) ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_prime : Prime (p : GaussianInt) :=
    GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp4
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  intro k
  induction k with
  | zero =>
    intro z hz
    exact ⟨z, by simpa using hz, by simp⟩
  | succ k ih =>
    intro z hz
    have hmul : z * star z = (p : GaussianInt) ^ (2 * (k + 1)) := by
      have h := Zsqrtd.norm_eq_mul_conj z
      rw [hz] at h
      exact_mod_cast h.symm
    have hp_dvd_mul : (p : GaussianInt) ∣ z * star z := by
      rw [hmul]
      exact dvd_pow_self _ (by omega)
    have hp_dvd : (p : GaussianInt) ∣ z := by
      rcases hp_prime.dvd_or_dvd hp_dvd_mul with h | ⟨w, hw⟩
      · exact h
      · refine ⟨star w, ?_⟩
        have hstar := congrArg star hw
        simpa [star_mul, mul_comm] using hstar
    obtain ⟨w, rfl⟩ := hp_dvd
    have hw_norm : w.norm = (p : ℤ) ^ (2 * k) := by
      have h1 : ((p : ℤ) * (p : ℤ)) * w.norm = ((p : ℤ) * (p : ℤ)) * (p : ℤ) ^ (2 * k) := by
        calc ((p : ℤ) * (p : ℤ)) * w.norm = (p : GaussianInt).norm * w.norm := by
              rw [Zsqrtd.norm_natCast]
          _ = ((p : GaussianInt) * w).norm := (Zsqrtd.norm_mul _ _).symm
          _ = (p : ℤ) ^ (2 * (k + 1)) := hz
          _ = ((p : ℤ) * (p : ℤ)) * (p : ℤ) ^ (2 * k) := by
              rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, sq]; ring
      exact mul_left_cancel₀ (mul_ne_zero hp0 hp0) h1
    obtain ⟨u, hu, rfl⟩ := ih w hw_norm
    exact ⟨u, hu, by rw [pow_succ']; ring⟩

private def gaussianIntReHom : GaussianInt →+ ℤ :=
  ⟨⟨Zsqrtd.re, Zsqrtd.re_zero⟩, Zsqrtd.re_add⟩

private def gaussianIntImHom : GaussianInt →+ ℤ :=
  ⟨⟨Zsqrtd.im, Zsqrtd.im_zero⟩, Zsqrtd.im_add⟩

private lemma re_natCast_pow_gaussianInt (p k : ℕ) :
    ((p : GaussianInt) ^ k).re = (p : ℤ) ^ k := by
  rw [← Nat.cast_pow, Zsqrtd.re_natCast, Nat.cast_pow]

private lemma im_natCast_pow_gaussianInt (p k : ℕ) :
    ((p : GaussianInt) ^ k).im = 0 := by
  rw [← Nat.cast_pow, Zsqrtd.im_natCast]

private lemma neg_jacobiSum_gaussianInt_mod {F : Type*} [Field F] [Fintype F]
    (hF4 : Fintype.card F % 4 = 1) {χ : MulChar F GaussianInt} (hχ : orderOf χ = 4) :
    (-jacobiSum χ χ).re % 4 = 1 ∧ 2 ∣ (-jacobiSum χ χ).im := by
  classical
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one hF4
  set S : Finset F := Finset.univ \ {0, 1}
  set f : F → GaussianInt := fun y ↦ (χ y - 1) * (χ (1 - y) - 1)
  have hmemS : ∀ {y : F}, y ∈ S ↔ y ≠ 0 ∧ y ≠ 1 := fun {y} ↦ by
    simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, not_or, true_and]
  have hsubS : ∀ {y : F}, y ∈ S → 1 - y ∈ S := fun hy ↦ by
    have ⟨hy0, hy1⟩ := hmemS.mp hy
    exact hmemS.mpr ⟨sub_ne_zero.mpr (Ne.symm hy1), fun h ↦ hy0 (by linear_combination -h)⟩
  have hχ_ne : χ ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at hχ; omega
  have hχ_pow4 : χ ^ 4 = 1 := hχ ▸ pow_orderOf_eq_one χ
  have hχ_unit_pow4 : ∀ y : F, y ≠ 0 → χ y ^ 4 = 1 := fun y hy ↦ by
    rw [← MulChar.pow_apply' χ (by decide : 4 ≠ 0), hχ_pow4, MulChar.one_apply hy.isUnit]
  have hS_sum_χ : ∑ y ∈ S, χ y = -1 := by
    have h01 : ({0, 1} : Finset F) ⊆ Finset.univ := Finset.subset_univ _
    have htot := Finset.sum_sdiff h01 (f := fun y : F ↦ χ y)
    rw [MulChar.sum_eq_zero_of_ne_one hχ_ne, Finset.sum_pair zero_ne_one, χ.map_zero,
      χ.map_one, zero_add] at htot
    linear_combination htot
  have hS_sum_sub : ∑ y ∈ S, χ (1 - y) = -1 := by
    have hbij : ∑ y ∈ S, χ (1 - y) = ∑ y ∈ S, χ y :=
      Finset.sum_bij (fun y _ ↦ 1 - y) (fun _ hy ↦ hsubS hy)
        (fun _ _ _ _ h ↦ by linear_combination -h)
        (fun y hy ↦ ⟨1 - y, hsubS hy, sub_sub_cancel 1 y⟩) (fun _ _ ↦ rfl)
    rw [hbij, hS_sum_χ]
  have hS_card : S.card = Fintype.card F - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair zero_ne_one]
  have hS_jac : ∑ y ∈ S, χ y * χ (1 - y) = jacobiSum χ χ := (jacobiSum_eq_sum_sdiff χ χ).symm
  have hT_eq : ∑ y ∈ S, f y = jacobiSum χ χ + (Fintype.card F : GaussianInt) := by
    have hexp : ∀ y : F, f y = χ y * χ (1 - y) - χ y - χ (1 - y) + 1 := fun y ↦ by
      dsimp [f]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, hS_jac,
      hS_sum_χ, hS_sum_sub, Finset.sum_const, hS_card, nsmul_eq_mul, mul_one]
    have hcard_ge : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hcast : ((Fintype.card F - 2 : ℕ) : GaussianInt) = (Fintype.card F : GaussianInt) - 2 := by
      rw [Nat.cast_sub hcard_ge]
      norm_cast
    rw [hcast]
    ring
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hhalf_mem : (2⁻¹ : F) ∈ S := by
    refine hmemS.mpr ⟨inv_ne_zero h2, fun h1 ↦ ?_⟩
    have h21 : (2 : F) = 1 := by
      calc (2 : F) = 2 * 2⁻¹ := by rw [h1, mul_one]
        _ = 1 := mul_inv_cancel₀ h2
    exact one_ne_zero (by linear_combination h21 : (1 : F) = 0)
  set S' : Finset F := S.erase (2⁻¹ : F)
  have hhalf_fix : 1 - (2⁻¹ : F) = 2⁻¹ := by field_simp [h2]; ring
  have hhalf_mod : 4 ∣ (f 2⁻¹).re ∧ 2 ∣ (f 2⁻¹).im := by
    have hsq : f 2⁻¹ = (χ 2⁻¹ - 1) ^ 2 := by dsimp [f]; rw [hhalf_fix, sq]
    rw [hsq]
    exact gaussianInt_sub_one_sq_mod (hχ_unit_pow4 2⁻¹ (inv_ne_zero h2))
  have hS'_mem : ∀ y ∈ S', 1 - y ∈ S' := fun y hy ↦ by
    have ⟨hne, hyS⟩ := Finset.mem_erase.mp hy
    exact Finset.mem_erase.mpr ⟨fun h ↦ hne (by linear_combination -h + hhalf_fix), hsubS hyS⟩
  have hS'_ne : ∀ y ∈ S', 1 - y ≠ y := fun y hy h ↦ by
    apply (Finset.mem_erase.mp hy).1
    apply mul_left_cancel₀ h2
    rw [mul_inv_cancel₀ h2]
    linear_combination -h
  have hS'_even : ∀ y ∈ S', 2 ∣ (f y).re ∧ 2 ∣ (f y).im := fun y hy ↦ by
    have ⟨hy0, hy1⟩ := hmemS.mp (Finset.mem_erase.mp hy).2
    exact gaussianInt_sub_one_mul_sub_one_even
      (hχ_unit_pow4 y hy0) (hχ_unit_pow4 (1 - y) (sub_ne_zero.mpr (Ne.symm hy1)))
  have hS'_f_symm : ∀ y : F, f (1 - y) = f y := fun y ↦ by
    dsimp [f]; rw [sub_sub_cancel, mul_comm]
  have hS'_re_dvd4 : 4 ∣ ∑ y ∈ S', (f y).re := by
    have h2dvd := sum_even_of_fixed_point_free_invol (fun y : F ↦ 1 - y)
      (fun y ↦ (f y).re / 2) S'.card S' rfl hS'_mem
      (fun y _ ↦ sub_sub_cancel 1 y) hS'_ne (fun y _ ↦ by rw [hS'_f_symm])
    have heq : ∑ y ∈ S', (f y).re = 2 * ∑ y ∈ S', (f y).re / 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y hy ↦ (Int.mul_ediv_cancel' (hS'_even y hy).1).symm
    rw [heq]
    obtain ⟨k, hk⟩ := h2dvd
    exact ⟨k, by linarith⟩
  have hS'_im_dvd2 : 2 ∣ ∑ y ∈ S', (f y).im := Finset.dvd_sum fun y hy ↦ (hS'_even y hy).2
  have hT_re_dvd4 : 4 ∣ (∑ y ∈ S, f y).re := by
    rw [← Finset.add_sum_erase S f hhalf_mem, Zsqrtd.re_add,
      show (∑ y ∈ S', f y).re = ∑ y ∈ S', (f y).re from map_sum gaussianIntReHom f S']
    exact dvd_add hhalf_mod.1 hS'_re_dvd4
  have hT_im_dvd2 : 2 ∣ (∑ y ∈ S, f y).im := by
    rw [← Finset.add_sum_erase S f hhalf_mem, Zsqrtd.im_add,
      show (∑ y ∈ S', f y).im = ∑ y ∈ S', (f y).im from map_sum gaussianIntImHom f S']
    exact dvd_add hhalf_mod.2 hS'_im_dvd2
  have hneg_re : (-jacobiSum χ χ).re = (Fintype.card F : ℤ) - (∑ y ∈ S, f y).re := by
    have h := congrArg Zsqrtd.re hT_eq
    simp only [Zsqrtd.re_add, Zsqrtd.re_natCast] at h
    rw [Zsqrtd.re_neg]
    linarith
  have hneg_im : (-jacobiSum χ χ).im = -(∑ y ∈ S, f y).im := by
    have h := congrArg Zsqrtd.im hT_eq
    simp only [Zsqrtd.im_add, Zsqrtd.im_natCast, add_zero] at h
    rw [Zsqrtd.im_neg, h]
  refine ⟨?_, ?_⟩
  · obtain ⟨k, hk⟩ := hT_re_dvd4
    rw [hneg_re, hk]
    omega
  · rw [hneg_im]
    exact dvd_neg.mpr hT_im_dvd2

end QuarticJacobiHelpers

/-! ### 2. Quartic Jacobi-Sum Bridge & Gaussian-Integer Congruence -/

section QuarticJacobiBridge

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Over a finite field `F` with `|F| ≡ 1 (mod 4)`, for any complex quartic character
`χ : MulChar F ℂ` of order `4`, the Jacobsthal sum at `1` equals `2 * Re (jacobiSum χ χ)`. -/
theorem jacobsthalSum_one_eq_two_mul_re_jacobiSum (hF4 : Fintype.card F % 4 = 1)
    {χ : MulChar F ℂ} (hχ : orderOf χ = 4) :
    (jacobsthalSum (1 : F) : ℝ) = 2 * (jacobiSum χ χ).re := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one hF4
  let qχ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hχ2 : χ ^ 2 = qχ := mulChar_sq_eq_quadraticChar_complex hF hχ
  have hχ4 : χ ^ 4 = 1 := hχ ▸ pow_orderOf_eq_one χ
  have hχ_neg_one_sq : χ (-1 : F) * χ (-1 : F) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  have hq_neg_one : quadraticChar F (-1 : F) = 1 := by
    rw [quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero),
      _root_.FiniteField.isSquare_neg_one_iff]
    omega
  have hC : ((jacobsthalSum (1 : F) : ℤ) : ℂ) = jacobiSum χ χ + star (jacobiSum χ χ) := by
    rw [jacobsthalSum_def, Int.cast_sum]
    have hstep1 :
        (∑ x : F, (quadraticChar F (x * (x ^ 2 + 1)) : ℂ)) =
          ∑ x : F, χ (-((-1 : F) * x ^ 2)) * (quadraticChar F (1 - (-1 : F) * x ^ 2) : ℂ) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have h1 : -((-1 : F) * x ^ 2) = x ^ 2 := by ring
      have h2 : 1 - (-1 : F) * x ^ 2 = x ^ 2 + 1 := by ring
      rw [h1, h2, map_mul, Int.cast_mul]
      congr 1
      have hsq : χ (x ^ 2) = (χ ^ 2) x := by
        rw [sq, map_mul, MulChar.pow_apply' χ (by decide : 2 ≠ 0), sq]
      rw [hsq, hχ2]
      rfl
    rw [hstep1,
      TauCeti.sum_comp_mul_sq hF (neg_ne_zero.mpr one_ne_zero)
        (fun y : F ↦ χ (-y) * (quadraticChar F (1 - y) : ℂ))]
    have hstep2 :
        (∑ y : F, (1 + quadraticChar F ((-1 : F) * y)) •
            (χ (-y) * (quadraticChar F (1 - y) : ℂ))) =
          χ (-1 : F) * (jacobiSum χ qχ + jacobiSum χ⁻¹ qχ) := by
      rw [jacobiSum, jacobiSum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [zsmul_eq_mul, Int.cast_add, Int.cast_one, map_mul, hq_neg_one, one_mul,
        show -y = (-1 : F) * y by ring, map_mul]
      have hq_val : (quadraticChar F y : ℂ) = qχ y := rfl
      have hq1_val : (quadraticChar F (1 - y) : ℂ) = qχ (1 - y) := rfl
      have hχ3 : (qχ y) * χ y = χ⁻¹ y := by
        rw [← hχ2, ← MulChar.mul_apply]
        have hmul : χ ^ 2 * χ = χ⁻¹ := by
          apply mul_right_cancel (b := χ)
          rw [inv_mul_cancel, mul_assoc, ← sq, ← pow_add, show 2 + 2 = 4 by decide, hχ4]
        rw [hmul]
      rw [hq_val, hq1_val]
      linear_combination χ (-1) * qχ (1 - y) * hχ3
    rw [hstep2]
    have hinv1 : (χ * qχ)⁻¹ = χ := by
      rw [← hχ2, inv_eq_iff_mul_eq_one]
      calc χ * χ ^ 2 * χ = χ ^ (1 + 2 + 1) := by rw [pow_add, pow_add, pow_one]
        _ = 1 := hχ4
    have hinv2 : (χ⁻¹ * qχ)⁻¹ = χ⁻¹ := by
      rw [← hχ2, inv_eq_iff_mul_eq_one, sq, mul_assoc, mul_assoc, mul_inv_cancel, mul_one,
        inv_mul_cancel]
    rw [MulChar.jacobiSum_eq_mul_inv_right χ qχ, hinv1,
      MulChar.jacobiSum_eq_mul_inv_right χ⁻¹ qχ, hinv2, MulChar.star_jacobiSum]
    have hχ_neg_inv : χ (-1 : F) * χ⁻¹ (-1 : F) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel,
        MulChar.one_apply (neg_ne_zero.mpr one_ne_zero).isUnit]
    calc χ (-1) * (χ (-1) * jacobiSum χ χ + χ⁻¹ (-1) * jacobiSum χ⁻¹ χ⁻¹)
        = (χ (-1) * χ (-1)) * jacobiSum χ χ + (χ (-1) * χ⁻¹ (-1)) * jacobiSum χ⁻¹ χ⁻¹ := by ring
      _ = jacobiSum χ χ + jacobiSum χ⁻¹ χ⁻¹ := by rw [hχ_neg_one_sq, hχ_neg_inv, one_mul, one_mul]
  have hre := congrArg Complex.re hC
  rw [Complex.intCast_re, Complex.add_re, RCLike.star_def, Complex.conj_re, ← two_mul] at hre
  exact hre

/-- Over a finite field `F` with `|F| ≡ 1 (mod 4)`, for any Gaussian-integer quartic character
`χ : MulChar F GaussianInt` of order `4`, the negated Jacobi sum `z = -jacobiSum χ χ` satisfies
`z.norm = |F|`, `z.re % 4 = 1`, `2 ∣ z.im`, and `jacobsthalSum (1 : F) = -2 * z.re`. -/
theorem neg_jacobiSum_gaussianInt_spec (hF4 : Fintype.card F % 4 = 1)
    {χ : MulChar F GaussianInt} (hχ : orderOf χ = 4) :
    (-jacobiSum χ χ).norm = Fintype.card F ∧
      (-jacobiSum χ χ).re % 4 = 1 ∧
      2 ∣ (-jacobiSum χ χ).im ∧
      jacobsthalSum (1 : F) = -2 * (-jacobiSum χ χ).re := by
  let χC : MulChar F ℂ := χ.ringHomComp GaussianInt.toComplex
  have hχC_ord : orderOf χC = 4 :=
    (orderOf_ringHomComp_of_injective GaussianInt.toComplex_injective χ).trans hχ
  have hχC_ne : χC ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at hχC_ord; omega
  have hχC_sq_ne : χC * χC ≠ 1 := by
    rw [← sq]; exact pow_ne_one_of_lt_orderOf (by decide) (by omega)
  have hJ_map : GaussianInt.toComplex (jacobiSum χ χ) = jacobiSum χC χC :=
    (jacobiSum_ringHomComp χ χ GaussianInt.toComplex).symm
  have hnorm : (-jacobiSum χ χ).norm = Fintype.card F := by
    rw [Zsqrtd.norm_neg]
    apply Int.cast_injective (α := ℝ)
    rw [GaussianInt.intCast_real_norm, Int.cast_natCast]
    change Complex.normSq (GaussianInt.toComplex (jacobiSum χ χ)) = Fintype.card F
    rw [hJ_map]
    exact MulChar.normSq_jacobiSum hχC_ne hχC_ne hχC_sq_ne
  have hjac : jacobsthalSum (1 : F) = -2 * (-jacobiSum χ χ).re := by
    apply Int.cast_injective (α := ℝ)
    rw [jacobsthalSum_one_eq_two_mul_re_jacobiSum hF4 hχC_ord, ← hJ_map,
      ← GaussianInt.intCast_re, Zsqrtd.re_neg]
    push_cast
    ring
  obtain ⟨hre_mod, him_dvd⟩ := neg_jacobiSum_gaussianInt_mod hF4 hχ
  exact ⟨hnorm, hre_mod, him_dvd, hjac⟩

end QuarticJacobiBridge

/-! ### 3. Katre–Rajwade Evaluations at Nonzero Squares, `1`, and `-1` -/

section KatreRajwade

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- If `a : F` is a nonzero fourth power, then `jacobsthalSum a = jacobsthalSum (1 : F)`. -/
theorem jacobsthalSum_eq_jacobsthalSum_one_of_isFourthPower
    {a : F} (ha : a ≠ 0) (ha4 : ∃ u : F, u ^ 4 = a) :
    jacobsthalSum a = jacobsthalSum (1 : F) := by
  obtain ⟨u, rfl⟩ := ha4
  have hu : u ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 4 ≠ 0)] at ha
    exact ha rfl
  rw [← mul_one (u ^ 4), jacobsthalSum_mul_pow_four hu]

/-- If `a : F` is a nonzero square that is not a fourth power in `F`, then
`jacobsthalSum a = -jacobsthalSum (1 : F)`. -/
theorem jacobsthalSum_eq_neg_jacobsthalSum_one_of_isSquare_not_isFourthPower
    {a : F} (ha : a ≠ 0) (hasq : IsSquare a) (ha4 : ¬∃ u : F, u ^ 4 = a) :
    jacobsthalSum a = -jacobsthalSum (1 : F) := by
  obtain ⟨c, rfl⟩ := hasq
  have hc : c ≠ 0 := fun h0 ↦ ha (by simp [h0])
  have hc_nsq : ¬IsSquare c := by
    rintro ⟨u, rfl⟩
    exact ha4 ⟨u, by ring⟩
  have hχc : quadraticChar F c = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hc_nsq
  rw [← sq, ← mul_one (c ^ 2), jacobsthalSum_mul_sq_of_ne_zero hc, hχc, neg_one_mul]

/-- **Katre–Rajwade evaluation at `1` (`p ≡ 1 (mod 4)`)**: over a finite field `F` of cardinality
`p ^ d` with `p` prime and `p ≡ 1 (mod 4)`, if `s : ℤ` is the canonical sum-of-two-squares
parameter satisfying `p ^ d = s ^ 2 + t ^ 2`, `¬ (p : ℤ) ∣ s`, and `s % 4 = 1`, then
`jacobsthalSum (1 : F) = -2 * s`. -/
theorem jacobsthalSum_one_of_card_eq_prime_pow_mod_four_eq_one
    {p d : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hcard : Fintype.card F = p ^ d)
    {s : ℤ} (hsq : ∃ t : ℤ, (p ^ d : ℤ) = s ^ 2 + t ^ 2) (hndvd : ¬((p : ℤ) ∣ s))
    (hs4 : s % 4 = 1) :
    jacobsthalSum (1 : F) = -2 * s := by
  have ⟨hchar, _⟩ := ringChar_and_pos_of_card_eq_prime_pow hp hcard
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := hchar ▸ ringChar.charP F
  let : Algebra (ZMod p) F := ZMod.algebra F p
  have : FiniteDimensional (ZMod p) F := Module.Finite.of_finite
  have hfinrank : Module.finrank (ZMod p) F = d := by
    apply Nat.pow_right_injective hp.two_le
    have hnat := Module.natCard_eq_pow_finrank (K := ZMod p) (V := F)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card, hcard] at hnat
    exact hnat.symm
  have hF4 : Fintype.card F % 4 = 1 := by
    rw [hcard, Nat.pow_mod, hp4, one_pow]
    rfl
  have h4p : 4 ∣ Fintype.card (ZMod p) - 1 := by rw [ZMod.card]; omega
  obtain ⟨χ₀, hχ₀_ord⟩ :=
    MulChar.exists_mulChar_orderOf (ZMod p) h4p isPrimitiveRoot_gaussianInt_i
  have hp_card4 : Fintype.card (ZMod p) % 4 = 1 := by rw [ZMod.card]; exact hp4
  have hχ₀_spec := neg_jacobiSum_gaussianInt_spec hp_card4 hχ₀_ord
  have hπ_norm : (-jacobiSum χ₀ χ₀).norm = p := by
    simpa [ZMod.card] using hχ₀_spec.1
  let χ : MulChar F GaussianInt := χ₀.normLift F
  have hχ_ord : orderOf χ = 4 := (MulChar.orderOf_normLift χ₀).trans hχ₀_ord
  have hχ_spec := neg_jacobiSum_gaussianInt_spec hF4 hχ_ord
  have hχ₀_sq_ne : χ₀ * χ₀ ≠ 1 := by
    rw [← sq]; exact pow_ne_one_of_lt_orderOf (by decide) (by omega)
  have hring_ne : ringChar GaussianInt ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact hp.ne_zero.symm
  have hDH : -jacobiSum χ χ = (-jacobiSum χ₀ χ₀) ^ d := by
    rw [← hfinrank]
    exact MulChar.neg_jacobiSum_normLift hring_ne hχ₀_sq_ne
  have hndvd_z : ¬((p : ℤ) ∣ (-jacobiSum χ χ).re) := by
    rw [hDH]
    exact GaussianInt.not_dvd_re_pow_of_norm_eq_prime hp hp4 hπ_norm d
  have hsq_z : ∃ t : ℤ, (p ^ d : ℤ) = (-jacobiSum χ χ).re ^ 2 + t ^ 2 := by
    refine ⟨(-jacobiSum χ χ).im, ?_⟩
    have hnorm_eq : (-jacobiSum χ χ).norm = (-jacobiSum χ χ).re ^ 2 + (-jacobiSum χ χ).im ^ 2 := by
      rw [Zsqrtd.norm_def]; ring
    rw [← hnorm_eq, hχ_spec.1, hcard]
    norm_cast
  obtain ⟨s₀, _, huniq⟩ := Int.existsUnique_sq_add_sq_prime_pow hp hp4 d
  have hs_eq : (-jacobiSum χ χ).re = s :=
    (huniq _ ⟨hsq_z, hndvd_z, hχ_spec.2.1⟩).trans (huniq s ⟨hsq, hndvd, hs4⟩).symm
  rw [hχ_spec.2.2.2, hs_eq]

/-- **Katre–Rajwade evaluation at nonzero fourth powers (`p ≡ 1 (mod 4)`)**:
`jacobsthalSum a = -2 * s`. -/
theorem jacobsthalSum_of_isFourthPower_of_mod_four_eq_one
    {p d : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hcard : Fintype.card F = p ^ d)
    {s : ℤ} (hsq : ∃ t : ℤ, (p ^ d : ℤ) = s ^ 2 + t ^ 2) (hndvd : ¬((p : ℤ) ∣ s))
    (hs4 : s % 4 = 1) {a : F} (ha : a ≠ 0) (ha4 : ∃ u : F, u ^ 4 = a) :
    jacobsthalSum a = -2 * s := by
  rw [jacobsthalSum_eq_jacobsthalSum_one_of_isFourthPower ha ha4,
    jacobsthalSum_one_of_card_eq_prime_pow_mod_four_eq_one hp hp4 hcard hsq hndvd hs4]

/-- **Katre–Rajwade evaluation at nonzero non-fourth-power squares (`p ≡ 1 (mod 4)`)**:
`jacobsthalSum a = 2 * s`. -/
theorem jacobsthalSum_of_isSquare_not_isFourthPower_of_mod_four_eq_one
    {p d : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hcard : Fintype.card F = p ^ d)
    {s : ℤ} (hsq : ∃ t : ℤ, (p ^ d : ℤ) = s ^ 2 + t ^ 2) (hndvd : ¬((p : ℤ) ∣ s))
    (hs4 : s % 4 = 1) {a : F} (ha : a ≠ 0) (hasq : IsSquare a) (ha4 : ¬∃ u : F, u ^ 4 = a) :
    jacobsthalSum a = 2 * s := by
  rw [jacobsthalSum_eq_neg_jacobsthalSum_one_of_isSquare_not_isFourthPower ha hasq ha4,
    jacobsthalSum_one_of_card_eq_prime_pow_mod_four_eq_one hp hp4 hcard hsq hndvd hs4]
  ring

/-- **Katre–Rajwade evaluation at `1` (`p ≡ 3 (mod 4)`, `2 ∣ d`)**:
`jacobsthalSum (1 : F) = -2 * ((-1) ^ (d / 2) * p ^ (d / 2))`. -/
theorem jacobsthalSum_one_of_card_eq_prime_pow_mod_four_eq_three
    {p d : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) (hd : 2 ∣ d) (hcard : Fintype.card F = p ^ d) :
    jacobsthalSum (1 : F) = -2 * ((-1 : ℤ) ^ (d / 2) * (p ^ (d / 2) : ℤ)) := by
  have hF4 : Fintype.card F % 4 = 1 := by
    rw [hcard, ← Nat.mul_div_cancel' hd, pow_mul, Nat.pow_mod]
    have hp2 : p ^ 2 % 4 = 1 := by rw [Nat.pow_mod, hp4]
    rw [hp2, one_pow]
    rfl
  have h4F : 4 ∣ Fintype.card F - 1 := by omega
  obtain ⟨χ, hχ_ord⟩ := MulChar.exists_mulChar_orderOf F h4F isPrimitiveRoot_gaussianInt_i
  have hχ_spec := neg_jacobiSum_gaussianInt_spec hF4 hχ_ord
  have hnorm : (-jacobiSum χ χ).norm = (p : ℤ) ^ (2 * (d / 2)) := by
    rw [hχ_spec.1, hcard, Nat.mul_div_cancel' hd]
    norm_cast
  obtain ⟨u, hu_norm, hz_eq⟩ := gaussianInt_inert_pow_factor hp hp4 (d / 2) (-jacobiSum χ χ) hnorm
  have hre_sq : (-jacobiSum χ χ).re ^ 2 = (p ^ d : ℤ) := by
    rcases GaussianInt.eq_unit_of_norm_eq_one hu_norm with rfl | rfl | rfl | rfl
    · have hre : (-jacobiSum χ χ).re = (p : ℤ) ^ (d / 2) := by
        simpa [re_natCast_pow_gaussianInt] using congrArg Zsqrtd.re hz_eq
      rw [hre, ← pow_mul, mul_comm (d / 2) 2, Nat.mul_div_cancel' hd]
    · have hre : (-jacobiSum χ χ).re = -((p : ℤ) ^ (d / 2)) := by
        simpa [re_natCast_pow_gaussianInt] using congrArg Zsqrtd.re hz_eq
      rw [hre, neg_sq, ← pow_mul, mul_comm (d / 2) 2, Nat.mul_div_cancel' hd]
    · exfalso
      have hre : (-jacobiSum χ χ).re = 0 := by
        simpa [Zsqrtd.re_mul, im_natCast_pow_gaussianInt] using congrArg Zsqrtd.re hz_eq
      have hmod := hχ_spec.2.1
      rw [hre] at hmod
      omega
    · exfalso
      have hre : (-jacobiSum χ χ).re = 0 := by
        simpa [Zsqrtd.re_mul, im_natCast_pow_gaussianInt] using congrArg Zsqrtd.re hz_eq
      have hmod := hχ_spec.2.1
      rw [hre] at hmod
      omega
  obtain ⟨s₀, _, huniq⟩ := Int.existsUnique_sq_eq_prime_pow_of_mod_four_eq_three hp4 hd
  have hs_eq : (-jacobiSum χ χ).re = (-1 : ℤ) ^ (d / 2) * (p ^ (d / 2) : ℤ) :=
    (huniq _ ⟨hre_sq, hχ_spec.2.1⟩).trans
      (huniq _ ⟨Int.sq_neg_one_pow_mul_prime_pow_half hd,
        Int.emod_four_neg_one_pow_mul_prime_pow_half hp4 d⟩).symm
  rw [hχ_spec.2.2.2, hs_eq]

/-- **Katre–Rajwade evaluation at nonzero fourth powers (`p ≡ 3 (mod 4)`, `2 ∣ d`)**:
`jacobsthalSum a = -2 * ((-1) ^ (d / 2) * p ^ (d / 2))`. -/
theorem jacobsthalSum_of_isFourthPower_of_mod_four_eq_three
    {p d : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) (hd : 2 ∣ d) (hcard : Fintype.card F = p ^ d)
    {a : F} (ha : a ≠ 0) (ha4 : ∃ u : F, u ^ 4 = a) :
    jacobsthalSum a = -2 * ((-1 : ℤ) ^ (d / 2) * (p ^ (d / 2) : ℤ)) := by
  rw [jacobsthalSum_eq_jacobsthalSum_one_of_isFourthPower ha ha4,
    jacobsthalSum_one_of_card_eq_prime_pow_mod_four_eq_three hp hp4 hd hcard]

/-- **Katre–Rajwade evaluation at nonzero non-fourth-power squares (`p ≡ 3 (mod 4)`, `2 ∣ d`)**:
`jacobsthalSum a = 2 * ((-1) ^ (d / 2) * p ^ (d / 2))`. -/
theorem jacobsthalSum_of_isSquare_not_isFourthPower_of_mod_four_eq_three
    {p d : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) (hd : 2 ∣ d) (hcard : Fintype.card F = p ^ d)
    {a : F} (ha : a ≠ 0) (hasq : IsSquare a) (ha4 : ¬∃ u : F, u ^ 4 = a) :
    jacobsthalSum a = 2 * ((-1 : ℤ) ^ (d / 2) * (p ^ (d / 2) : ℤ)) := by
  rw [jacobsthalSum_eq_neg_jacobsthalSum_one_of_isSquare_not_isFourthPower ha hasq ha4,
    jacobsthalSum_one_of_card_eq_prime_pow_mod_four_eq_three hp hp4 hd hcard]
  ring

/-- Over a finite field `F` with `|F| ≡ 1 (mod 8)`, `jacobsthalSum (-1 : F) = jacobsthalSum 1`. -/
theorem jacobsthalSum_neg_one_eq_jacobsthalSum_one (hF8 : Fintype.card F % 8 = 1) :
    jacobsthalSum (-1 : F) = jacobsthalSum (1 : F) := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one (by omega)
  exact jacobsthalSum_eq_jacobsthalSum_one_of_isFourthPower (neg_ne_zero.mpr one_ne_zero)
    ((isFourthPower_neg_one_iff hF).mpr hF8)

/-- Over a finite field `F` with `|F| ≡ 5 (mod 8)`, `jacobsthalSum (-1 : F) = -jacobsthalSum 1`. -/
theorem jacobsthalSum_neg_one_eq_neg_jacobsthalSum_one (hF8 : Fintype.card F % 8 = 5) :
    jacobsthalSum (-1 : F) = -jacobsthalSum (1 : F) := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one (by omega)
  have hsq : IsSquare (-1 : F) := _root_.FiniteField.isSquare_neg_one_iff.mpr (by omega)
  have hnot4 : ¬∃ u : F, u ^ 4 = -1 := by
    rw [isFourthPower_neg_one_iff hF]
    omega
  exact jacobsthalSum_eq_neg_jacobsthalSum_one_of_isSquare_not_isFourthPower
    (neg_ne_zero.mpr one_ne_zero) hsq hnot4

/-- Evaluation of `jacobsthalSum (-1 : F)` when `|F| = p ^ d ≡ 1 (mod 8)` and `p ≡ 1 (mod 4)`:
`jacobsthalSum (-1 : F) = -2 * s`. -/
theorem jacobsthalSum_neg_one_of_card_mod_eight_eq_one
    {p d : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hcard : Fintype.card F = p ^ d)
    (hF8 : Fintype.card F % 8 = 1)
    {s : ℤ} (hsq : ∃ t : ℤ, (p ^ d : ℤ) = s ^ 2 + t ^ 2) (hndvd : ¬((p : ℤ) ∣ s))
    (hs4 : s % 4 = 1) :
    jacobsthalSum (-1 : F) = -2 * s := by
  rw [jacobsthalSum_neg_one_eq_jacobsthalSum_one hF8,
    jacobsthalSum_one_of_card_eq_prime_pow_mod_four_eq_one hp hp4 hcard hsq hndvd hs4]

/-- Evaluation of `jacobsthalSum (-1 : F)` when `|F| = p ^ d` with `p ≡ 3 (mod 4)` and `2 ∣ d`
(which automatically implies `|F| ≡ 1 (mod 8)`):
`jacobsthalSum (-1 : F) = -2 * ((-1) ^ (d / 2) * p ^ (d / 2))`. -/
theorem jacobsthalSum_neg_one_of_prime_mod_four_eq_three
    {p d : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) (hd : 2 ∣ d) (hcard : Fintype.card F = p ^ d) :
    jacobsthalSum (-1 : F) = -2 * ((-1 : ℤ) ^ (d / 2) * (p ^ (d / 2) : ℤ)) := by
  have hF8 : Fintype.card F % 8 = 1 := by
    rw [hcard, ← Nat.mul_div_cancel' hd, pow_mul, Nat.pow_mod]
    have hp2 : p ^ 2 % 8 = 1 := by
      have hp8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
      rcases hp8 with h | h <;> rw [Nat.pow_mod, h]
    rw [hp2, one_pow]
    rfl
  rw [jacobsthalSum_neg_one_eq_jacobsthalSum_one hF8,
    jacobsthalSum_one_of_card_eq_prime_pow_mod_four_eq_three hp hp4 hd hcard]

/-- Evaluation of `jacobsthalSum (-1 : F)` when `|F| = p ^ d ≡ 5 (mod 8)` (which automatically
forces `p ≡ 1 (mod 4)`): `jacobsthalSum (-1 : F) = 2 * s`. -/
theorem jacobsthalSum_neg_one_of_card_mod_eight_eq_five
    {p d : ℕ} (hp : p.Prime) (hcard : Fintype.card F = p ^ d)
    (hF8 : Fintype.card F % 8 = 5)
    {s : ℤ} (hsq : ∃ t : ℤ, (p ^ d : ℤ) = s ^ 2 + t ^ 2) (hndvd : ¬((p : ℤ) ∣ s))
    (hs4 : s % 4 = 1) :
    jacobsthalSum (-1 : F) = 2 * s := by
  have ⟨_, hd1⟩ := ringChar_and_pos_of_card_eq_prime_pow hp hcard
  have hp4 : p % 4 = 1 := by
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · exfalso
        have heven : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
        rw [← hcard] at heven
        omega
      · exact hodd
    have hp_ne3 : p % 4 ≠ 3 := by
      intro hp3
      rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h8 : Fintype.card F % 8 = 1 := by
          rw [hcard, ← two_mul, pow_mul, Nat.pow_mod]
          have hp2 : p ^ 2 % 8 = 1 := by
            have : p % 8 = 3 ∨ p % 8 = 7 := by omega
            rcases this with h | h <;> rw [Nat.pow_mod, h]
          rw [hp2, one_pow]
          rfl
        omega
      · have h4 : Fintype.card F % 4 = 3 := by
          rw [hcard, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
          have hp2 : p ^ 2 % 4 = 1 := by rw [Nat.pow_mod, hp3]
          rw [hp2, one_pow, hp3]
          rfl
        omega
    omega
  rw [jacobsthalSum_neg_one_eq_neg_jacobsthalSum_one hF8,
    jacobsthalSum_one_of_card_eq_prime_pow_mod_four_eq_one hp hp4 hcard hsq hndvd hs4]
  ring

end KatreRajwade

/-! ### 4. Concrete Non-Vacuity & Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on `ZMod 5` (`5 ≡ 5 (mod 8)`, canonical parameter `s = 1`):
`jacobsthalSum 1 = -2`, `jacobsthalSum (-1) = 2`, and `jacobsthalSum 0 = 0`. -/
private theorem jacobsthalSum_zmod_five_witness :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    jacobsthalSum (1 : ZMod 5) = -2 ∧
      jacobsthalSum (-1 : ZMod 5) = 2 ∧
      jacobsthalSum (0 : ZMod 5) = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hcard : Fintype.card (ZMod 5) = 5 ^ 1 := by rw [ZMod.card, pow_one]
  refine ⟨?_, ?_, jacobsthalSum_zero hchar⟩
  · simpa using jacobsthalSum_one_of_card_eq_prime_pow_mod_four_eq_one
      (F := ZMod 5) (p := 5) (d := 1) (s := 1)
      (by decide) (by decide) hcard ⟨2, by norm_num⟩ (by decide) (by decide)
  · simpa using jacobsthalSum_neg_one_of_card_mod_eight_eq_five
      (F := ZMod 5) (p := 5) (d := 1) (s := 1)
      (by decide) hcard (by rw [ZMod.card]) ⟨2, by norm_num⟩ (by decide) (by decide)

/-- Non-vacuity witness on `ZMod 17` (`17 ≡ 1 (mod 8)`, canonical parameter `s = 1`):
`jacobsthalSum (-1) = -2`. -/
private theorem jacobsthalSum_zmod_seventeen_witness :
    let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    jacobsthalSum (-1 : ZMod 17) = -2 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  simpa using jacobsthalSum_neg_one_of_card_mod_eight_eq_one
    (F := ZMod 17) (p := 17) (d := 1) (s := 1)
    (by decide) (by decide) (by rw [ZMod.card, pow_one]) (by rw [ZMod.card])
    ⟨4, by norm_num⟩ (by decide) (by decide)

/-- Non-vacuity witness on the non-prime inert extension `GaloisField 3 2` (`|F| = 9`, `s = -3`):
`jacobsthalSum 1 = 6` and `jacobsthalSum (-1) = 6`. -/
private theorem jacobsthalSum_galoisField_three_two_witness :
    let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
    let _ : DecidableEq (GaloisField 3 2) := Classical.decEq _
    jacobsthalSum (1 : GaloisField 3 2) = 6 ∧ jacobsthalSum (-1 : GaloisField 3 2) = 6 := by
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
  let _ : DecidableEq (GaloisField 3 2) := Classical.decEq _
  have hcard : Fintype.card (GaloisField 3 2) = 3 ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 2 two_ne_zero]
  refine ⟨?_, ?_⟩
  · simpa using jacobsthalSum_one_of_card_eq_prime_pow_mod_four_eq_three
      (F := GaloisField 3 2) (p := 3) (d := 2) (by decide) (by decide) (by decide) hcard
  · simpa using jacobsthalSum_neg_one_of_prime_mod_four_eq_three
      (F := GaloisField 3 2) (p := 3) (d := 2) (by decide) (by decide) (by decide) hcard

/-- Sharpness of `a ≠ 0` in the Katre–Rajwade fourth-power evaluation: over `ZMod 5`, `a = 0` is a
fourth power (`0 ^ 4 = 0`), yet `jacobsthalSum 0 = 0 ≠ -2`. -/
private theorem jacobsthalSum_zero_sharpness_witness :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    (∃ u : ZMod 5, u ^ 4 = 0) ∧ jacobsthalSum (0 : ZMod 5) ≠ -2 * 1 := by
  have hpow : (0 : ZMod 5) ^ 4 = 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  exact ⟨⟨0, hpow⟩, by rw [jacobsthalSum_zero hchar]; norm_num⟩

end Witnesses

end FiniteField

end PaperLib
