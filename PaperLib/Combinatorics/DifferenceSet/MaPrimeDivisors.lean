module

public import PaperLib.Combinatorics.DifferenceSet.Defs
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.ZMod.Defs

import PaperLib.Combinatorics.DifferenceSet.Multiplier
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality

/-!
# Ma's Prime-Divisor Lemma for Regular Partial Difference Sets

This module proves Ma's (1984) Prime-Divisor Lemma for regular partial difference sets (PDSs) in
finite abelian groups, together with its divisibility and positivity companions, additive
counterparts, and `ZMod 6` sharpness witnesses showing necessity of all three non-degeneracy
hypotheses `0 < m`, `m < k`, and `k < v - 1`.

For a regular `(v, k, l, m)`-PDS `D` in a finite abelian group `G` with `m < k < v - 1`, its
discriminant `Δ = pdsDiscriminant k l m = (l - m)^2 + 4(k - m)` is strictly positive and divides
`v^2` in `ℤ`: when `Δ` is not a square in `ℤ`, Ma's discriminant dichotomy forces `Δ = v`, and
when `Δ = d^2` (`0 < d`), Fourier inversion combined with integrality over `ℤ` yields `d ∣ v`.

When in addition `0 < m`, every prime `p` satisfies
`p ∣ v ↔ (p : ℤ) ∣ Δ ↔ (p : ℤ) ∣ (v : ℤ)^2 / Δ`. In the Type II case `Δ = d^2`, writing
`v = p^a * v₀` (`p ∤ v₀`) for a prime divisor `p ∣ v` and working with the `p`-part and `p'`-part
subgroups and character subgroups shows `p ∣ d` via `p`-adic congruence of character sums and
orthogonality on `D ∩ Q`; applying the same result to the dual Type II regular PDS
`D̂ = {φ ≠ 1 : mulCharSum D φ = x₁}` in the character group (whose discriminant is `(v / d)^2` and
whose parameters satisfy `0 < m̂ < k̂ < v - 1`) gives `p ∣ (v / d)`.

## Main declarations

- `Finset.pdsDiscriminant_pos`: strict positivity `0 < pdsDiscriminant k l m` whenever `m < k`.
- `Finset.IsTypeIIMulPDS.sqrt_discriminant_dvd_card`,
  `Finset.IsTypeIIPDS.sqrt_discriminant_dvd_card`,
  `Finset.IsRegularMulPDS.pdsDiscriminant_dvd_sq_card`,
  `Finset.IsRegularPDS.pdsDiscriminant_dvd_sq_card`: integer divisibility `d ∣ v` and
  `(pdsDiscriminant k l m : ℤ) ∣ (v : ℤ) ^ 2` for `m < k < v - 1`.
- `Finset.IsRegularMulPDS.prime_dvd_tfae`,
  `Finset.IsRegularMulPDS.prime_dvd_pdsDiscriminant_iff`,
  `Finset.IsRegularMulPDS.prime_dvd_sq_card_div_pdsDiscriminant_iff`,
  `Finset.IsRegularPDS.prime_dvd_tfae`,
  `Finset.IsRegularPDS.prime_dvd_pdsDiscriminant_iff`,
  `Finset.IsRegularPDS.prime_dvd_sq_card_div_pdsDiscriminant_iff`: Ma's Prime-Divisor Lemma in
  multiplicative and additive finite abelian groups.
- `Finset.isRegularPDS_two_four_zmod_six`, `Finset.isRegularPDS_one_three_five_zmod_six`,
  `Finset.isRegularPDS_erase_zero_zmod_six`,
  `Finset.not_forall_prime_dvd_pdsDiscriminant_of_m_eq_zero`,
  `Finset.not_forall_prime_dvd_pdsDiscriminant_of_m_eq_k`,
  `Finset.not_forall_prime_dvd_pdsDiscriminant_of_k_eq_sub_one`: `ZMod 6` sharpness witnesses.
-/

public section

namespace Finset

open PaperLib.Finset (mulCharSum mulCharSum_def mulCharSum_one mulCharSum_inv_eq_of_isInvClosed)

section Positivity

/-- For any parameters `k, l, m : ℕ` with `m < k`, the partial difference set discriminant
`Finset.pdsDiscriminant k l m` is strictly positive. -/
theorem pdsDiscriminant_pos {k : ℕ} (l : ℕ) {m : ℕ} (hmk : m < k) :
    0 < pdsDiscriminant k l m := by
  rw [pdsDiscriminant_def]
  have hkm : (0 : ℤ) < (k : ℤ) - m := by omega
  positivity

end Positivity

section IntegralityHelpers

private lemma neZero_of_card_eq {H : Type*} [Group H] [Fintype H] {n : ℕ}
    (hn : Fintype.card H = n) : NeZero n :=
  ⟨hn ▸ Fintype.card_ne_zero⟩

private lemma hasEnoughRootsOfUnity_cyclotomicField_of_card_eq {H : Type*} [CommGroup H]
    [Fintype H] {n : ℕ} (hn : Fintype.card H = n) :
    HasEnoughRootsOfUnity (CyclotomicField n ℚ) (Monoid.exponent H) := by
  have : NeZero n := neZero_of_card_eq hn
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  have : HasEnoughRootsOfUnity (CyclotomicField n ℚ) n :=
    ⟨IsCyclotomicExtension.exists_isPrimitiveRoot ℚ (CyclotomicField n ℚ)
      (Set.mem_singleton n) (NeZero.ne n), rootsOfUnity.isCyclic _ n⟩
  have hdvd : Monoid.exponent H ∣ n :=
    Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ hn ▸ pow_card_eq_one (x := x)
  exact HasEnoughRootsOfUnity.of_dvd (CyclotomicField n ℚ) hdvd

private lemma card_dual_eq_card (G : Type*) [CommGroup G] [Fintype G] :
    Fintype.card (G →* (CyclotomicField (Fintype.card G) ℚ)ˣ) = Fintype.card G := by
  have := hasEnoughRootsOfUnity_cyclotomicField_of_card_eq (H := G) rfl
  rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity,
    Nat.card_eq_fintype_card]

private lemma isIntegral_intCast_local {K : Type*} [CommRing K] (z : ℤ) :
    IsIntegral ℤ (z : K) :=
  ⟨Polynomial.X - Polynomial.C z, Polynomial.monic_X_sub_C z, by simp⟩

private lemma isIntegral_natCast_local {K : Type*} [CommRing K] (n : ℕ) :
    IsIntegral ℤ (n : K) :=
  ⟨Polynomial.X - Polynomial.C (n : ℤ), Polynomial.monic_X_sub_C _, by simp⟩

private lemma isIntegral_int_pow_eq_one {K : Type*} [CommRing K] {x : K} {n : ℕ} (hn : 0 < n)
    (hx : x ^ n = 1) : IsIntegral ℤ x :=
  IsIntegral.of_pow hn (hx ▸ isIntegral_one (R := ℤ) (B := K))

private lemma isIntegral_char_apply {H : Type*} [CommGroup H] [Finite H] {n : ℕ}
    (φ : H →* (CyclotomicField n ℚ)ˣ) (h : H) :
    IsIntegral ℤ (φ h : CyclotomicField n ℚ) := by
  cases nonempty_fintype H
  refine isIntegral_int_pow_eq_one (Fintype.card_pos (α := H)) ?_
  rw [← Units.val_pow_eq_pow_val, ← map_pow,
    show h ^ Fintype.card H = 1 from pow_card_eq_one, map_one, Units.val_one]

private lemma int_dvd_of_mul_eq_int_of_isIntegral {K : Type*} [Field K] [CharZero K]
    {d a : ℤ} (hd : d ≠ 0) {w : K} (hw : IsIntegral ℤ w) (heq : (a : K) = (d : K) * w) :
    d ∣ a := by
  have hdK : (d : K) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hq : w = (((a : ℚ) / (d : ℚ) : ℚ) : K) := by
    push_cast
    rw [eq_div_iff hdK, mul_comm]
    exact heq.symm
  obtain ⟨z, hz⟩ := hw.mem_range_ratCast_iff.mp ⟨(a : ℚ) / (d : ℚ), hq.symm⟩
  refine ⟨z, Int.cast_injective (α := K) ?_⟩
  rw [Int.cast_mul, hz, heq]

end IntegralityHelpers

section RootsAndDivisibility

private lemma exists_pos_sqrt_discriminant {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {v k l m : ℕ} {D : Finset G} (hD : D.IsTypeIIMulPDS v k l m) (hmk : m < k) :
    ∃ d : ℤ, 0 < d ∧ pdsDiscriminant k l m = d ^ 2 := by
  rcases hD.2 with ⟨s, hs⟩
  have hpos := pdsDiscriminant_pos l hmk
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hs
    omega
  refine ⟨|s|, abs_pos.mpr hs0, ?_⟩
  rw [hs, ← sq, sq_abs]

private lemma exists_roots_of_sq_discriminant {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {v k l m : ℕ} {D : Finset G} (hD : D.IsRegularMulPDS v k l m) (hmk : m < k)
    {d : ℤ} (hd : 0 < d) (hsq : pdsDiscriminant k l m = d ^ 2) :
    ∃ x₁ x₂ : ℤ,
      x₁ - x₂ = d ∧
      x₁ + x₂ = (l : ℤ) - m ∧
      x₁ * x₂ = -((k : ℤ) - m) ∧
      0 < x₁ ∧
      x₂ < 0 ∧
      ((k : ℤ) - x₁) * ((k : ℤ) - x₂) = (m : ℤ) * v ∧
      ∀ {K : Type*} [CommRing K] [IsDomain K] [CharZero K] (φ : G →* Kˣ),
        φ ≠ 1 → mulCharSum D φ = (x₁ : K) ∨ mulCharSum D φ = (x₂ : K) := by
  have hmod : d * d = ((l : ℤ) - m) ^ 2 + 4 * ((k : ℤ) - m) := by
    rw [← sq, ← hsq, pdsDiscriminant_def]
  have h2 : (2 : ℤ) ∣ (d - ((l : ℤ) - m)) * (d + ((l : ℤ) - m)) :=
    ⟨2 * ((k : ℤ) - m), by linarith⟩
  have hpar : ∃ x₁ x₂ : ℤ, 2 * x₁ = (l : ℤ) - m + d ∧ 2 * x₂ = (l : ℤ) - m - d := by
    rcases Int.prime_two.dvd_or_dvd h2 with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact ⟨(l : ℤ) - m + c, -c, by linarith, by linarith⟩
    · exact ⟨c, (l : ℤ) - m - c, by linarith, by linarith⟩
  rcases hpar with ⟨x₁, x₂, hx₁, hx₂⟩
  have hmul : x₁ * x₂ = -((k : ℤ) - m) := by
    have h4 : 4 * (x₁ * x₂) = 4 * (-((k : ℤ) - m)) := by
      have : (2 * x₁) * (2 * x₂) = ((l : ℤ) - m) ^ 2 - d * d := by rw [hx₁, hx₂]; ring
      linarith
    linarith
  have hsum : x₁ + x₂ = (l : ℤ) - m := by linarith
  have hprod_neg : x₁ * x₂ < 0 := by omega
  have hlt : x₂ < x₁ := by linarith
  refine ⟨x₁, x₂, by linarith, hsum, hmul, by nlinarith, by nlinarith, ?_, ?_⟩
  · have hk1 : 1 ≤ k := by omega
    have hv1 : 1 ≤ v := hD.1.card_group ▸ Fintype.card_pos
    have hcnt : (k : ℤ) * ((k : ℤ) - 1) + (k : ℤ) * m = (k : ℤ) * l + ((v : ℤ) - 1) * m := by
      have hnat := congrArg (Nat.cast (R := ℤ)) hD.counting_add_eq
      push_cast [Nat.cast_sub hk1, Nat.cast_sub hv1] at hnat
      exact hnat
    linear_combination hcnt - (k : ℤ) * hsum + hmul
  · intro K _ _ _ φ hφ
    have heq := PaperLib.Finset.IsRegularMulPDS.two_mul_charSum_sub_sq_eq hD (K := K) hφ
    rw [hsq] at heq
    have hx₁K : (2 * x₁ : K) = (l : K) - (m : K) + (d : K) := by
      have := congrArg (Int.cast (R := K)) hx₁
      push_cast at this
      exact this
    have hx₂K : (2 * x₂ : K) = (l : K) - (m : K) - (d : K) := by
      have := congrArg (Int.cast (R := K)) hx₂
      push_cast at this
      exact this
    have hfact : (2 * (mulCharSum D φ - (x₁ : K))) * (2 * (mulCharSum D φ - (x₂ : K))) = 0 := by
      have h1 : 2 * (mulCharSum D φ - (x₁ : K)) =
          (2 * mulCharSum D φ - ((l : K) - (m : K))) - (d : K) := by linear_combination -hx₁K
      have h2 : 2 * (mulCharSum D φ - (x₂ : K)) =
          (2 * mulCharSum D φ - ((l : K) - (m : K))) + (d : K) := by linear_combination -hx₂K
      rw [h1, h2]
      push_cast at heq
      linear_combination heq
    have h2K : (2 : K) ≠ 0 := two_ne_zero
    rcases mul_eq_zero.mp hfact with hpos | hneg
    · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp hpos).resolve_left h2K))
    · exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp hneg).resolve_left h2K))

private lemma sum_char_apply_mul_charSum {H : Type*} [CommGroup H] [Fintype H] [DecidableEq H]
    {n : ℕ} (hn : Fintype.card H = n) {S : Finset H} (hinv : S.IsInvClosed) (h : H) :
    ∑ φ : H →* (CyclotomicField n ℚ)ˣ,
      (φ h : CyclotomicField n ℚ) * mulCharSum S φ =
      if h ∈ S then (n : CyclotomicField n ℚ) else 0 := by
  have := hasEnoughRootsOfUnity_cyclotomicField_of_card_eq hn
  simp_rw [mulCharSum_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ d ∈ S,
      ∑ φ : H →* (CyclotomicField n ℚ)ˣ,
        (φ h : CyclotomicField n ℚ) * (φ d : CyclotomicField n ℚ) =
        if d = h⁻¹ then (n : CyclotomicField n ℚ) else 0 := by
    intro d _
    simp_rw [show ∀ φ : H →* (CyclotomicField n ℚ)ˣ,
        (φ h : CyclotomicField n ℚ) * (φ d : CyclotomicField n ℚ) =
        (((φ h⁻¹)⁻¹ : (CyclotomicField n ℚ)ˣ) : CyclotomicField n ℚ) *
          (φ d : CyclotomicField n ℚ)
      from fun φ ↦ by rw [map_inv, inv_inv]]
    rw [CommGroup.sum_inv_mul_monoidHom_apply_eq_ite h⁻¹ d, Nat.card_eq_fintype_card, hn]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hmem : h⁻¹ ∈ S ↔ h ∈ S := ⟨fun h' ↦ inv_inv h ▸ hinv h', fun h' ↦ hinv h'⟩
  by_cases hhS : h ∈ S
  · simp [hhS, hmem.mpr hhS]
  · simp [hhS, mt hmem.mp hhS]

private lemma sum_erase_one_char_apply {H : Type*} [CommGroup H] [Fintype H]
    {n : ℕ} (hn : Fintype.card H = n) [DecidableEq (H →* (CyclotomicField n ℚ)ˣ)]
    {h : H} (hh : h ≠ 1) :
    ∑ φ ∈ (Finset.univ : Finset (H →* (CyclotomicField n ℚ)ˣ)).erase 1,
      (φ h : CyclotomicField n ℚ) = -1 := by
  classical
  have := hasEnoughRootsOfUnity_cyclotomicField_of_card_eq hn
  have hsum := Finset.add_sum_erase
    (Finset.univ : Finset (H →* (CyclotomicField n ℚ)ˣ))
    (fun φ ↦ (φ h : CyclotomicField n ℚ)) (Finset.mem_univ 1)
  rw [MonoidHom.one_apply, Units.val_one, CommGroup.sum_monoidHom_apply_eq_ite h,
    ite_eq_right_iff.mpr fun h1 ↦ (hh h1).elim] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

private lemma sum_char_apply_mul_charSum_of_indicator {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {v : ℕ} {D : Finset G} (hinv : D.IsInvClosed) (hv : Fintype.card G = v)
    (x₂ d : ℤ) [DecidableEq (G →* (CyclotomicField (Fintype.card G) ℚ)ˣ)]
    (T : Finset (G →* (CyclotomicField (Fintype.card G) ℚ)ˣ))
    (hT_sub : T ⊆ (Finset.univ : Finset (G →* (CyclotomicField (Fintype.card G) ℚ)ˣ)).erase 1)
    (hsplit : ∀ φ : G →* (CyclotomicField (Fintype.card G) ℚ)ˣ, φ ≠ 1 →
      mulCharSum D φ = (x₂ : CyclotomicField (Fintype.card G) ℚ) +
        (if φ ∈ T then (d : CyclotomicField (Fintype.card G) ℚ) else 0))
    (g : G) (hg : g ≠ 1) :
    (if g ∈ D then (v : CyclotomicField (Fintype.card G) ℚ) else 0) =
      (#D : CyclotomicField (Fintype.card G) ℚ) - (x₂ : CyclotomicField (Fintype.card G) ℚ) +
        (d : CyclotomicField (Fintype.card G) ℚ) *
          ∑ φ ∈ T, (φ g : CyclotomicField (Fintype.card G) ℚ) := by
  let K := CyclotomicField (Fintype.card G) ℚ
  have hlhs := sum_char_apply_mul_charSum (H := G) rfl hinv g
  have hcardK : (Fintype.card G : K) = (v : K) := congrArg Nat.cast hv
  rw [hcardK] at hlhs
  have hsplit_univ : ∑ φ : G →* Kˣ, (φ g : K) * mulCharSum D φ =
      (#D : K) + ∑ φ ∈ (Finset.univ : Finset (G →* Kˣ)).erase 1, (φ g : K) * mulCharSum D φ := by
    rw [← Finset.add_sum_erase (Finset.univ : Finset (G →* Kˣ)) _ (Finset.mem_univ 1),
      MonoidHom.one_apply, Units.val_one, one_mul, mulCharSum_one]
  have hsum_er : ∑ φ ∈ (Finset.univ : Finset (G →* Kˣ)).erase 1, (φ g : K) * mulCharSum D φ =
      (x₂ : K) * ∑ φ ∈ (Finset.univ : Finset (G →* Kˣ)).erase 1, (φ g : K) +
        (d : K) * ∑ φ ∈ T, (φ g : K) := by
    have hrew : ∑ φ ∈ (Finset.univ : Finset (G →* Kˣ)).erase 1, (φ g : K) * mulCharSum D φ =
        ∑ φ ∈ (Finset.univ : Finset (G →* Kˣ)).erase 1,
          ((x₂ : K) * (φ g : K) + (if φ ∈ T then (d : K) * (φ g : K) else 0)) := by
      refine Finset.sum_congr rfl fun φ hφ ↦ ?_
      rw [hsplit φ (Finset.mem_erase.mp hφ).1]
      split_ifs <;> ring
    rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
    congr 2
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hT_sub, Finset.mul_sum]
  have he1 := sum_erase_one_char_apply (H := G) rfl hg
  rw [← hlhs, hsplit_univ, hsum_er]
  linear_combination (x₂ : K) * he1

private lemma sqrt_discriminant_dvd_card_and_sub_root {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {v k l m : ℕ} {D : Finset G} (hD : D.IsRegularMulPDS v k l m)
    (hmk : m < k) (hkv : k < v - 1) {d : ℤ} (hd : 0 < d)
    {x₁ x₂ : ℤ} (hdiff : x₁ - x₂ = d)
    (hroots : ∀ φ : G →* (CyclotomicField (Fintype.card G) ℚ)ˣ,
      φ ≠ 1 → mulCharSum D φ = (x₁ : CyclotomicField (Fintype.card G) ℚ) ∨
        mulCharSum D φ = (x₂ : CyclotomicField (Fintype.card G) ℚ)) :
    d ∣ (v : ℤ) ∧ d ∣ (k : ℤ) - x₂ := by
  let K := CyclotomicField (Fintype.card G) ℚ
  have hk_pos : 0 < k := by omega
  obtain ⟨g₀, hg₀D⟩ := Finset.card_pos.mp (hD.1.card.symm ▸ hk_pos)
  have hg₀1 : g₀ ≠ 1 := fun h ↦ hD.one_notMem (h ▸ hg₀D)
  have hsub : D ⊆ (Finset.univ : Finset G).erase 1 :=
    fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hD.one_notMem (h ▸ hx), Finset.mem_univ x⟩
  have hcompl_pos : 0 < #((Finset.univ : Finset G).erase 1 \ D) := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ (1 : G)),
      Finset.card_univ, hD.1.card_group, hD.1.card]
    omega
  obtain ⟨g₁, hg₁⟩ := Finset.card_pos.mp hcompl_pos
  rw [Finset.mem_sdiff, Finset.mem_erase] at hg₁
  have hg₁1 : g₁ ≠ 1 := hg₁.1.1
  have hg₁D : g₁ ∉ D := hg₁.2
  classical
  let T : Finset (G →* Kˣ) :=
    ((Finset.univ : Finset (G →* Kˣ)).erase 1).filter fun φ ↦ mulCharSum D φ = (x₁ : K)
  have hsplit : ∀ φ : G →* Kˣ, φ ≠ 1 →
      mulCharSum D φ = (x₂ : K) + (if φ ∈ T then (d : K) else 0) := by
    intro φ hφ
    rcases hroots φ hφ with h1 | h2
    · have hmem : φ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hφ, Finset.mem_univ _⟩, h1⟩
      rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim, h1]
      have hx := congrArg (Int.cast (R := K)) hdiff
      push_cast at hx
      linear_combination hx
    · have hnmem : φ ∉ T := fun hmem ↦ by
        have h1 := (Finset.mem_filter.mp hmem).2
        have hx : x₁ = x₂ := Int.cast_injective (h1.symm.trans h2)
        omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hnmem h).elim, add_zero, h2]
  have hsum_eq := fun g hg ↦ sum_char_apply_mul_charSum_of_indicator hD.isInvClosed hD.1.card_group
    x₂ d T (Finset.filter_subset _ _) hsplit g hg
  have hg₁_eq := hsum_eq g₁ hg₁1
  rw [ite_eq_right_iff.mpr (fun h ↦ (hg₁D h).elim), hD.1.card] at hg₁_eq
  have hkx₂_eq : (((k : ℤ) - x₂ : ℤ) : K) = (d : K) * (-∑ φ ∈ T, (φ g₁ : K)) := by
    push_cast; linear_combination -hg₁_eq
  have hint₁ : IsIntegral ℤ (-∑ φ ∈ T, (φ g₁ : K)) :=
    (IsIntegral.sum _ fun φ _ ↦ isIntegral_char_apply φ g₁).neg
  have hd_sub : d ∣ (k : ℤ) - x₂ := int_dvd_of_mul_eq_int_of_isIntegral hd.ne' hint₁ hkx₂_eq
  have hg₀_eq := hsum_eq g₀ hg₀1
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hg₀D).elim), hD.1.card] at hg₀_eq
  have hv_eq : ((v : ℤ) : K) = (d : K) * ∑ φ ∈ T, ((φ g₀ : K) - (φ g₁ : K)) := by
    have hsub_eq : (v : K) = (d : K) * (∑ φ ∈ T, (φ g₀ : K) - ∑ φ ∈ T, (φ g₁ : K)) := by
      linear_combination hg₀_eq - hg₁_eq
    rw [← Finset.sum_sub_distrib] at hsub_eq
    simpa using hsub_eq
  have hint₂ : IsIntegral ℤ (∑ φ ∈ T, ((φ g₀ : K) - (φ g₁ : K))) :=
    IsIntegral.sum _ fun φ _ ↦
      (isIntegral_char_apply φ g₀).sub (isIntegral_char_apply φ g₁)
  exact ⟨int_dvd_of_mul_eq_int_of_isIntegral hd.ne' hint₂ hv_eq, hd_sub⟩

/-- If `D` is a Type II regular `(v, k, l, m)`-partial difference set in a finite abelian group `G`
with `m < k < v - 1` and `pdsDiscriminant k l m = d ^ 2`, then `d ∣ (v : ℤ)`. -/
theorem IsTypeIIMulPDS.sqrt_discriminant_dvd_card {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {v k l m : ℕ} {D : Finset G} (hD : D.IsTypeIIMulPDS v k l m)
    (hmk : m < k) (hkv : k < v - 1) {d : ℤ} (hsq : pdsDiscriminant k l m = d ^ 2) :
    d ∣ (v : ℤ) := by
  have hpos := pdsDiscriminant_pos l hmk
  have hd0 : d ≠ 0 := by intro h0; rw [h0, zero_pow two_ne_zero] at hsq; omega
  have hsq_abs : pdsDiscriminant k l m = |d| ^ 2 := by rw [hsq, sq_abs]
  obtain ⟨x₁, x₂, hdiff, _, _, _, _, _, hroots⟩ :=
    exists_roots_of_sq_discriminant hD.1 hmk (abs_pos.mpr hd0) hsq_abs
  have hdvd := (sqrt_discriminant_dvd_card_and_sub_root hD.1 hmk hkv (abs_pos.mpr hd0)
    hdiff fun φ hφ ↦ hroots φ hφ).1
  rcases abs_choice d with h | h
  · rwa [← h]
  · rw [h] at hdvd; exact neg_dvd.mp hdvd

/-- Additive version of `Finset.IsTypeIIMulPDS.sqrt_discriminant_dvd_card`: if `D` is an additive
Type II regular `(v, k, l, m)`-PDS in a finite abelian group with `m < k < v - 1` and
`pdsDiscriminant k l m = d ^ 2`, then `d ∣ (v : ℤ)`. -/
theorem IsTypeIIPDS.sqrt_discriminant_dvd_card {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {v k l m : ℕ} {D : Finset G} (hD : D.IsTypeIIPDS v k l m)
    (hmk : m < k) (hkv : k < v - 1) {d : ℤ} (hsq : pdsDiscriminant k l m = d ^ 2) :
    d ∣ (v : ℤ) :=
  (isTypeIIMulPDS_map_ofAdd_iff.mpr hD).sqrt_discriminant_dvd_card hmk hkv hsq

/-- **Discriminant divisibility**: for every regular `(v, k, l, m)`-partial difference set `D`
in a finite abelian group with `m < k < v - 1`, `pdsDiscriminant k l m` divides `v ^ 2` in `ℤ`. -/
theorem IsRegularMulPDS.pdsDiscriminant_dvd_sq_card {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {v k l m : ℕ} {D : Finset G} (hD : D.IsRegularMulPDS v k l m)
    (hmk : m < k) (hkv : k < v - 1) :
    pdsDiscriminant k l m ∣ (v : ℤ) ^ 2 := by
  by_cases hsq : IsSquare (pdsDiscriminant k l m)
  · obtain ⟨d, _, hd2⟩ := exists_pos_sqrt_discriminant ⟨hD, hsq⟩ hmk
    rw [hd2]
    exact pow_dvd_pow_of_dvd (IsTypeIIMulPDS.sqrt_discriminant_dvd_card ⟨hD, hsq⟩ hmk hkv hd2) 2
  · have hv2 : 2 ≤ v := by omega
    have hdisc : pdsDiscriminant k l m = (v : ℤ) := by
      by_contra hne
      exact hsq
        (PaperLib.Finset.IsRegularMulPDS.isTypeIIMulPDS_of_pdsDiscriminant_ne hD hv2 hne).2
    rw [hdisc]
    exact dvd_pow_self (v : ℤ) two_ne_zero

/-- Additive version of `Finset.IsRegularMulPDS.pdsDiscriminant_dvd_sq_card`: for every additive
regular `(v, k, l, m)`-PDS in a finite abelian group with `m < k < v - 1`,
`pdsDiscriminant k l m ∣ (v : ℤ) ^ 2`. -/
theorem IsRegularPDS.pdsDiscriminant_dvd_sq_card {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {v k l m : ℕ} {D : Finset G} (hD : D.IsRegularPDS v k l m)
    (hmk : m < k) (hkv : k < v - 1) :
    pdsDiscriminant k l m ∣ (v : ℤ) ^ 2 :=
  (isRegularMulPDS_map_ofAdd_iff.mpr hD).pdsDiscriminant_dvd_sq_card hmk hkv

end RootsAndDivisibility

section CoprimeDecomposition

private def powEqOneSubgroup (H : Type*) [CommGroup H] (n : ℕ) : Subgroup H where
  carrier := {x : H | x ^ n = 1}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢; rw [mul_pow, hx, hy, mul_one]
  one_mem' := by simp
  inv_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢; rw [inv_pow, hx, inv_one]

private lemma mem_powEqOneSubgroup_iff {H : Type*} [CommGroup H] {n : ℕ} {x : H} :
    x ∈ powEqOneSubgroup H n ↔ x ^ n = 1 :=
  Iff.rfl

private lemma coprime_subgroup_cards {H : Type*} [CommGroup H] [Fintype H]
    {a b : ℕ} (hcard : Fintype.card H = a * b) (hcop : Nat.Coprime a b) :
    Nat.card (powEqOneSubgroup H a) = a ∧
      Nat.card (powEqOneSubgroup H b) = b ∧
      powEqOneSubgroup H a ⊓ powEqOneSubgroup H b = ⊥ := by
  classical
  let A := powEqOneSubgroup H a
  let B := powEqOneSubgroup H b
  have hdisj : A ⊓ B = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_inf] at hx
    have ha : orderOf x ∣ a := orderOf_dvd_of_pow_eq_one hx.1
    have hb : orderOf x ∣ b := orderOf_dvd_of_pow_eq_one hx.2
    exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd ha hb)))
  have hmul_bij : Function.Bijective (fun p : A × B ↦ (p.1 : H) * (p.2 : H)) := by
    constructor
    · rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ heq
      dsimp only at heq
      have hcomm : (u₂ : H)⁻¹ * (u₁ : H) = (w₂ : H) * (w₁ : H)⁻¹ := by
        calc (u₂ : H)⁻¹ * (u₁ : H) = (u₂ : H)⁻¹ * ((u₁ : H) * (w₁ : H)) * (w₁ : H)⁻¹ := by group
          _ = (u₂ : H)⁻¹ * ((u₂ : H) * (w₂ : H)) * (w₁ : H)⁻¹ := by rw [heq]
          _ = (w₂ : H) * (w₁ : H)⁻¹ := by group
      have hmem : (u₂ : H)⁻¹ * (u₁ : H) ∈ A ⊓ B := by
        refine Subgroup.mem_inf.mpr ⟨A.mul_mem (A.inv_mem u₂.2) u₁.2, ?_⟩
        rw [hcomm]; exact B.mul_mem w₂.2 (B.inv_mem w₁.2)
      rw [hdisj, Subgroup.mem_bot] at hmem
      have hu : u₁ = u₂ := Subtype.ext (inv_mul_eq_one.mp hmem).symm
      rw [hmem] at hcomm
      exact Prod.ext hu (Subtype.ext (mul_inv_eq_one.mp hcomm.symm).symm)
    · intro x
      have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by
        have := Nat.gcd_eq_gcd_ab a b; rwa [hcop, Nat.cast_one] at this
      let u : H := x ^ ((b : ℤ) * Nat.gcdB a b)
      let w : H := x ^ ((a : ℤ) * Nat.gcdA a b)
      have huA : u ∈ A := by
        rw [mem_powEqOneSubgroup_iff]
        change (x ^ ((b : ℤ) * Nat.gcdB a b)) ^ a = 1
        rw [← zpow_natCast, ← zpow_mul,
          show (b : ℤ) * Nat.gcdB a b * (a : ℤ) = ((a * b : ℕ) : ℤ) * Nat.gcdB a b by
            push_cast; ring,
          zpow_mul, zpow_natCast, ← hcard, pow_card_eq_one, one_zpow]
      have hwB : w ∈ B := by
        rw [mem_powEqOneSubgroup_iff]
        change (x ^ ((a : ℤ) * Nat.gcdA a b)) ^ b = 1
        rw [← zpow_natCast, ← zpow_mul,
          show (a : ℤ) * Nat.gcdA a b * (b : ℤ) = ((a * b : ℕ) : ℤ) * Nat.gcdA a b by
            push_cast; ring,
          zpow_mul, zpow_natCast, ← hcard, pow_card_eq_one, one_zpow]
      refine ⟨(⟨u, huA⟩, ⟨w, hwB⟩), ?_⟩
      change x ^ ((b : ℤ) * Nat.gcdB a b) * x ^ ((a : ℤ) * Nat.gcdA a b) = x
      rw [← zpow_add, add_comm, ← hbez, zpow_one]
  have hprod : Nat.card A * Nat.card B = a * b := by
    rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective _ hmul_bij), Nat.card_eq_fintype_card,
      hcard]
  have hcop_sub : ∀ {S : Subgroup H} {m n : ℕ},
      (∀ x ∈ S, x ^ m = 1) → Nat.Coprime m n → Nat.Coprime (Nat.card S) n := by
    intro S m n hpow hmn
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let q := (Nat.gcd (Nat.card S) n).minFac
    have hq_prime : q.Prime := Nat.minFac_prime hne
    have : Fact q.Prime := ⟨hq_prime⟩
    have hqdvd : q ∣ Nat.gcd (Nat.card S) n := Nat.minFac_dvd _
    have hqS : q ∣ Fintype.card S := Nat.card_eq_fintype_card (α := S) ▸
      (hqdvd.trans (Nat.gcd_dvd_left _ _))
    have hqn : q ∣ n := hqdvd.trans (Nat.gcd_dvd_right _ _)
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := S) q hqS
    have hord_dvd : orderOf (x : H) ∣ m := orderOf_dvd_of_pow_eq_one (hpow x x.2)
    rw [Subgroup.orderOf_coe, hx] at hord_dvd
    exact hq_prime.not_dvd_one (hmn ▸ Nat.dvd_gcd hord_dvd hqn)
  have hcopA : Nat.Coprime (Nat.card A) b := hcop_sub (fun _ hx ↦ hx) hcop
  have hcopB : Nat.Coprime (Nat.card B) a := hcop_sub (fun _ hx ↦ hx) hcop.symm
  exact ⟨Nat.dvd_antisymm (hcopA.dvd_of_dvd_mul_right ⟨Nat.card B, hprod.symm⟩)
      (hcopB.symm.dvd_of_dvd_mul_right ⟨b, hprod⟩),
    Nat.dvd_antisymm (hcopB.dvd_of_dvd_mul_right ⟨Nat.card A, by linarith⟩)
      (hcopA.symm.dvd_of_dvd_mul_right ⟨a, by linarith⟩), hdisj⟩

private lemma mem_powEqOneSubgroup_dual_iff {G : Type*} [CommGroup G] [Fintype G]
    {a b : ℕ} (hcard : Fintype.card G = a * b) (hcop : Nat.Coprime a b)
    (φ : G →* (CyclotomicField (Fintype.card G) ℚ)ˣ) :
    φ ∈ powEqOneSubgroup (G →* (CyclotomicField (Fintype.card G) ℚ)ˣ) a ↔
      ∀ y ∈ powEqOneSubgroup G b, φ y = 1 := by
  constructor
  · intro hφ y hy
    rw [mem_powEqOneSubgroup_iff] at hφ hy
    have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by
      have := Nat.gcd_eq_gcd_ab a b; rwa [hcop, Nat.cast_one] at this
    have hφa : φ y ^ a = 1 := by change (φ ^ a) y = 1; rw [hφ, MonoidHom.one_apply]
    have hφb : φ y ^ b = 1 := by rw [← map_pow, hy, map_one]
    calc φ y = (φ y) ^ (1 : ℤ) := (zpow_one _).symm
      _ = (φ y) ^ ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) := by rw [← hbez]
      _ = ((φ y ^ a) ^ Nat.gcdA a b) * ((φ y ^ b) ^ Nat.gcdB a b) := by
        rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
      _ = 1 := by rw [hφa, hφb, one_zpow, one_zpow, mul_one]
  · intro hy
    rw [mem_powEqOneSubgroup_iff]
    ext g
    simp only [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow]
    refine Units.val_eq_one.mpr (hy (g ^ a) ?_)
    rw [mem_powEqOneSubgroup_iff, ← pow_mul, ← hcard, pow_card_eq_one]

private lemma sum_powEqOneSubgroup_dual_eq_ite {G : Type*} [CommGroup G] [Fintype G]
    {a b : ℕ} (hcard : Fintype.card G = a * b) (hcop : Nat.Coprime a b) (g : G)
    [Fintype (powEqOneSubgroup (G →* (CyclotomicField (Fintype.card G) ℚ)ˣ) a)]
    [Decidable (g ∈ powEqOneSubgroup G b)] :
    ∑ φ : powEqOneSubgroup (G →* (CyclotomicField (Fintype.card G) ℚ)ˣ) a,
      (φ.1 g : CyclotomicField (Fintype.card G) ℚ) =
      if g ∈ powEqOneSubgroup G b then (a : CyclotomicField (Fintype.card G) ℚ) else 0 := by
  have := hasEnoughRootsOfUnity_cyclotomicField_of_card_eq (H := G) rfl
  have hdual_card : Fintype.card (G →* (CyclotomicField (Fintype.card G) ℚ)ˣ) = a * b := by
    rw [card_dual_eq_card, hcard]
  have hcard_sub : Nat.card (powEqOneSubgroup (G →* (CyclotomicField (Fintype.card G) ℚ)ˣ) a) =
      a := (coprime_subgroup_cards hdual_card hcop).1
  by_cases hg : g ∈ powEqOneSubgroup G b
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hg).elim]
    have h1 : ∀ φ : powEqOneSubgroup (G →* (CyclotomicField (Fintype.card G) ℚ)ˣ) a,
        (φ.1 g : CyclotomicField (Fintype.card G) ℚ) = 1 := fun φ ↦ by
      rw [(mem_powEqOneSubgroup_dual_iff hcard hcop φ.1).mp φ.2 g hg, Units.val_one]
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card (α := powEqOneSubgroup (G →* _) a), hcard_sub]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hg h).elim]
    have hex : ∃ φ₀ : G →* (CyclotomicField (Fintype.card G) ℚ)ˣ,
        (∀ y ∈ powEqOneSubgroup G b, φ₀ y = 1) ∧ φ₀ g ≠ 1 := by
      have hiff := CommGroup.forall_monoidHom_apply_eq_one_iff
        (M := CyclotomicField (Fintype.card G) ℚ) (powEqOneSubgroup G b) g
      by_contra hno
      push Not at hno
      exact hg (hiff.mp hno)
    rcases hex with ⟨φ₀, hφ₀_ker, hφ₀g⟩
    let ψ₀ : powEqOneSubgroup (G →* (CyclotomicField (Fintype.card G) ℚ)ˣ) a :=
      ⟨φ₀, (mem_powEqOneSubgroup_dual_iff hcard hcop φ₀).mpr hφ₀_ker⟩
    have hmul : (φ₀ g : CyclotomicField (Fintype.card G) ℚ) *
        ∑ φ : powEqOneSubgroup (G →* (CyclotomicField (Fintype.card G) ℚ)ˣ) a,
          (φ.1 g : CyclotomicField (Fintype.card G) ℚ) =
        ∑ φ : powEqOneSubgroup (G →* (CyclotomicField (Fintype.card G) ℚ)ˣ) a,
          (φ.1 g : CyclotomicField (Fintype.card G) ℚ) := by
      rw [Finset.mul_sum]
      exact Fintype.sum_bijective (ψ₀ * ·) (Group.mulLeft_bijective ψ₀) _ _ fun φ ↦ by
        change (φ₀ g : CyclotomicField (Fintype.card G) ℚ) * (φ.1 g : _) =
          (((ψ₀ * φ).1 g : _) : CyclotomicField (Fintype.card G) ℚ)
        simp [ψ₀, Units.val_mul]
    have hsub : ((φ₀ g : CyclotomicField (Fintype.card G) ℚ) - 1) *
        ∑ φ : powEqOneSubgroup (G →* (CyclotomicField (Fintype.card G) ℚ)ˣ) a,
          (φ.1 g : CyclotomicField (Fintype.card G) ℚ) = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left fun h0 ↦ hφ₀g (Units.ext (sub_eq_zero.mp h0))

end CoprimeDecomposition

section FreshmanDream

private lemma exists_isIntegral_add_pow_prime {K : Type*} [CommRing K] {p : ℕ} (hp : p.Prime)
    {a b : K} (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b) :
    ∃ w : K, IsIntegral ℤ w ∧ (a + b) ^ p = a ^ p + b ^ p + (p : K) * w := by
  let w : K := ∑ m ∈ (Finset.range p).erase 0, a ^ m * b ^ (p - m) * ((p.choose m / p : ℕ) : K)
  refine ⟨w, IsIntegral.sum _ fun m _ ↦
    ((ha.pow m).mul (hb.pow (p - m))).mul (isIntegral_natCast_local _), ?_⟩
  rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
    Nat.cast_one, mul_one, ← Finset.add_sum_erase (Finset.range p) _ (Finset.mem_range.mpr hp.pos),
    pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hrest : ∑ m ∈ (Finset.range p).erase 0, a ^ m * b ^ (p - m) * (p.choose m : K) =
      (p : K) * w := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_erase, Finset.mem_range] at hm
    rw [show (p.choose m : K) = (p : K) * ((p.choose m / p : ℕ) : K) by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.Prime.dvd_choose_self hp hm.1 hm.2)]]; ring
  rw [hrest]; ring

private lemma exists_isIntegral_add_mul_pow {K : Type*} [CommRing K] {p : ℕ}
    {a b w₁ : K} (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b) (hw₁ : IsIntegral ℤ w₁)
    (n : ℕ) (hpow : a ^ n = (p : K) * w₁) :
    ∃ w : K, IsIntegral ℤ w ∧ (a + (p : K) * b) ^ n = (p : K) * w := by
  let w : K := w₁ + ∑ m ∈ Finset.range n,
    a ^ m * (b * ((p : K) * b) ^ (n - m - 1)) * (n.choose m : K)
  refine ⟨w, hw₁.add (IsIntegral.sum _ fun m _ ↦
    ((ha.pow m).mul (hb.mul (((isIntegral_natCast_local p).mul hb).pow _))).mul
      (isIntegral_natCast_local _)), ?_⟩
  rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
    Nat.cast_one, mul_one, hpow]
  have hrest : ∑ m ∈ Finset.range n, a ^ m * ((p : K) * b) ^ (n - m) * (n.choose m : K) =
      (p : K) * ∑ m ∈ Finset.range n,
        a ^ m * (b * ((p : K) * b) ^ (n - m - 1)) * (n.choose m : K) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [show ((p : K) * b) ^ (n - m) = ((p : K) * b) ^ (n - m - 1 + 1) by
      rw [Nat.sub_add_cancel (Nat.sub_pos_of_lt (Finset.mem_range.mp hm))], pow_succ]; ring
  rw [hrest]; dsimp [w]; ring

private lemma exists_isIntegral_one_sub_pow_prime_pow {K : Type*} [CommRing K] {p : ℕ}
    (hp : p.Prime) :
    ∀ (n : ℕ) {x : K}, IsIntegral ℤ x → x ^ (p ^ n) = 1 →
      ∃ w : K, IsIntegral ℤ w ∧ (1 - x) ^ (p ^ n) = (p : K) * w := by
  intro n
  induction n with
  | zero =>
    intro x _ hx; simp only [pow_zero, pow_one] at hx; exact ⟨0, isIntegral_zero, by simp [hx]⟩
  | succ n ih =>
    intro x hx hpow
    have hp1 : ∃ w₀ : K, IsIntegral ℤ w₀ ∧ (1 - x) ^ p = (1 - x ^ p) + (p : K) * w₀ := by
      obtain ⟨w, hw, heq⟩ := exists_isIntegral_add_pow_prime hp (isIntegral_one (R := ℤ)) hx.neg
      rw [← sub_eq_add_neg, one_pow] at heq
      rcases eq_or_ne p 2 with rfl | hp2
      · exact ⟨w + x ^ 2, hw.add (hx.pow 2), by linear_combination heq⟩
      · rw [(hp.odd_of_ne_two hp2).neg_pow] at heq; exact ⟨w, hw, by linear_combination heq⟩
    rcases hp1 with ⟨w₀, hw₀, hstep⟩
    have hxp : (x ^ p) ^ (p ^ n) = 1 := by rw [← pow_mul, mul_comm, ← pow_succ]; exact hpow
    obtain ⟨w₁, hw₁, ihw⟩ := ih (hx.pow p) hxp
    obtain ⟨w, hw, heq⟩ :=
      exists_isIntegral_add_mul_pow ((isIntegral_one (R := ℤ)).sub (hx.pow p)) hw₀ hw₁ (p ^ n) ihw
    exact ⟨w, hw, by rw [pow_succ', pow_mul, hstep]; exact heq⟩

private lemma exists_isIntegral_add_pow_prime_pow {K : Type*} [CommRing K] {p : ℕ}
    (hp : p.Prime) (n : ℕ) {a b wa wb : K} (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b)
    (hwa : IsIntegral ℤ wa) (hwb : IsIntegral ℤ wb)
    (hpa : a ^ (p ^ n) = (p : K) * wa) (hpb : b ^ (p ^ n) = (p : K) * wb) :
    ∃ w : K, IsIntegral ℤ w ∧ (a + b) ^ (p ^ n) = (p : K) * w := by
  let w : K := wa + wb + ∑ m ∈ (Finset.range (p ^ n)).erase 0,
    a ^ m * b ^ (p ^ n - m) * (((p ^ n).choose m / p : ℕ) : K)
  refine ⟨w, (hwa.add hwb).add (IsIntegral.sum _ fun m _ ↦
    ((ha.pow m).mul (hb.pow (p ^ n - m))).mul (isIntegral_natCast_local _)), ?_⟩
  rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
    Nat.cast_one, mul_one, hpa,
    ← Finset.add_sum_erase (Finset.range (p ^ n)) _ (Finset.mem_range.mpr (pow_pos hp.pos n)),
    pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, hpb]
  have hrest : ∑ m ∈ (Finset.range (p ^ n)).erase 0,
      a ^ m * b ^ (p ^ n - m) * ((p ^ n).choose m : K) =
      (p : K) * ∑ m ∈ (Finset.range (p ^ n)).erase 0,
        a ^ m * b ^ (p ^ n - m) * (((p ^ n).choose m / p : ℕ) : K) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_erase, Finset.mem_range] at hm
    rw [show ((p ^ n).choose m : K) = (p : K) * (((p ^ n).choose m / p : ℕ) : K) by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.Prime.dvd_choose_pow hp hm.1 hm.2.ne)]]; ring
  rw [hrest]; dsimp [w]; ring

private lemma exists_isIntegral_sum_pow_prime_pow {ι K : Type*} [CommRing K] {p : ℕ}
    (hp : p.Prime) (n : ℕ) (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, IsIntegral ℤ (f i) ∧ ∃ w : K, IsIntegral ℤ w ∧ (f i) ^ (p ^ n) = (p : K) * w) :
    ∃ W : K, IsIntegral ℤ W ∧ (∑ i ∈ s, f i) ^ (p ^ n) = (p : K) * W := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, isIntegral_zero, by simp [zero_pow (pow_ne_zero _ hp.ne_zero)]⟩
  | @insert i s his ih =>
    have hi := hf i (Finset.mem_insert_self i s)
    obtain ⟨wi, hwi, hipow⟩ := hi.2
    obtain ⟨Ws, hWs, hspow⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_int : IsIntegral ℤ (∑ j ∈ s, f j) :=
      IsIntegral.sum _ fun j hj ↦ (hf j (Finset.mem_insert_of_mem hj)).1
    rw [Finset.sum_insert his]
    exact exists_isIntegral_add_pow_prime_pow hp n hi.1 hsum_int hwi hWs hipow hspow

private lemma prime_dvd_charSum_sub_mul {G : Type*} [CommGroup G] [Fintype G]
    (D : Finset G) {p : ℕ} (hp : p.Prime) (n : ℕ)
    (η ψ : G →* (CyclotomicField (Fintype.card G) ℚ)ˣ)
    (hψ : ψ ^ (p ^ n) = 1) {z₁ z₂ : ℤ}
    (hη : mulCharSum D η = (z₁ : CyclotomicField (Fintype.card G) ℚ))
    (hηψ : mulCharSum D (η * ψ) = (z₂ : CyclotomicField (Fintype.card G) ℚ)) :
    (p : ℤ) ∣ z₁ - z₂ := by
  let K := CyclotomicField (Fintype.card G) ℚ
  let f : G → K := fun d ↦ (η d : K) * (1 - (ψ d : K))
  have hf : ∀ d ∈ D, IsIntegral ℤ (f d) ∧
      ∃ w : K, IsIntegral ℤ w ∧ (f d) ^ (p ^ n) = (p : K) * w := by
    intro d _
    have hηd : IsIntegral ℤ (η d : K) := isIntegral_char_apply η d
    have hψd : IsIntegral ℤ (ψ d : K) := isIntegral_char_apply ψ d
    have hψpow : (ψ d : K) ^ (p ^ n) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, hψ, MonoidHom.one_apply, Units.val_one]
    obtain ⟨w, hw, hweq⟩ := exists_isIntegral_one_sub_pow_prime_pow hp n hψd hψpow
    refine ⟨hηd.mul ((isIntegral_one (R := ℤ)).sub hψd),
      (η d : K) ^ (p ^ n) * w, (hηd.pow _).mul hw, ?_⟩
    dsimp [f]
    rw [mul_pow, hweq]
    ring
  obtain ⟨W, hW, hWeq⟩ := exists_isIntegral_sum_pow_prime_pow hp n D f hf
  have hsub : ((z₁ - z₂ : ℤ) : K) = ∑ d ∈ D, f d := by
    push_cast
    rw [← hη, ← hηψ, mulCharSum_def, mulCharSum_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp [f, MonoidHom.mul_apply, Units.val_mul, mul_sub]
  have hpow_int : (((z₁ - z₂) ^ (p ^ n) : ℤ) : K) = ((p : ℤ) : K) * W := by
    rw [Int.cast_pow, hsub, hWeq, Int.cast_natCast]
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hdvd_pow : (p : ℤ) ∣ (z₁ - z₂) ^ (p ^ n) :=
    int_dvd_of_mul_eq_int_of_isIntegral hp0 hW hpow_int
  exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow hdvd_pow

end FreshmanDream

section PrimeDivisorCore

private lemma mulCharSum_sq_eq_sum_mulDiffCount_local {H K : Type*} [CommGroup H] [Fintype H]
    [DecidableEq H] [CommSemiring K] {S : Finset H} (hinv : S.IsInvClosed) (φ : H →* Kˣ) :
    (mulCharSum S φ) ^ 2 = ∑ g : H, (mulDiffCount S S g : K) * (φ g : K) := by
  have hprod : (mulCharSum S φ) ^ 2 = ∑ p ∈ S ×ˢ S, (φ (p.1 * p.2⁻¹) : K) := by
    rw [sq]
    nth_rw 2 [← mulCharSum_inv_eq_of_isInvClosed hinv φ]
    rw [mulCharSum_def, Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ ↦ by rw [map_mul, map_inv, Units.val_mul]
  rw [hprod, ← Finset.sum_fiberwise_of_maps_to (s := S ×ˢ S) (t := (Finset.univ : Finset H))
    (g := fun p : H × H ↦ p.1 * p.2⁻¹) (f := fun p : H × H ↦ (φ (p.1 * p.2⁻¹) : K))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hconst : ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 * p.2⁻¹ = g), (φ (p.1 * p.2⁻¹) : K) =
      ∑ _p ∈ (S ×ˢ S).filter (fun p ↦ p.1 * p.2⁻¹ = g), (φ g : K) :=
    Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, mulDiffCount_def]

private lemma prime_dvd_sqrt_discriminant_of_isTypeIIMulPDS
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {v k l m : ℕ} {D : Finset G} (hD : D.IsRegularMulPDS v k l m)
    (hm0 : 0 < m) (hmk : m < k) (hkv : k < v - 1)
    {d : ℤ} (hd : 0 < d) (hsq : pdsDiscriminant k l m = d ^ 2)
    {p : ℕ} (hp : p.Prime) (hpv : p ∣ v) : (p : ℤ) ∣ d := by
  have hv0_pos : 0 < v := hD.1.card_group ▸ Fintype.card_pos
  let e : ℕ := v.factorization p
  let pa : ℕ := p ^ e
  let v0 : ℕ := v / pa
  have hmul : pa * v0 = v := Nat.ordProj_mul_ordCompl_eq_self v p
  have hcop : Nat.Coprime pa v0 := (Nat.coprime_ordCompl hp hv0_pos.ne').pow_left e
  have hpa_dvd : p ∣ pa := Nat.dvd_ordProj_of_dvd hv0_pos.ne' hp hpv
  have hpa2 : 2 ≤ pa := le_trans hp.two_le (Nat.le_of_dvd (Nat.ordProj_pos v p) hpa_dvd)
  have hv0_pos' : 0 < v0 := Nat.ordCompl_pos p hv0_pos.ne'
  obtain ⟨x₁, x₂, hdiff, hsum, hmul_roots, _, _, hkx_prod, hroots⟩ :=
    exists_roots_of_sq_discriminant hD hmk hd hsq
  have hd_dvd_v : d ∣ (v : ℤ) :=
    IsTypeIIMulPDS.sqrt_discriminant_dvd_card ⟨hD, ⟨d, by rw [← sq, hsq]⟩⟩ hmk hkv hsq
  rcases eq_or_ne v0 1 with hv0_1 | hv0_ne1
  · have hv_eq : v = pa := by rw [← hmul, hv0_1, mul_one]
    have hΔ4 : 4 ≤ pdsDiscriminant k l m := by
      rw [pdsDiscriminant_def]; have : (0 : ℤ) ≤ ((l : ℤ) - m) ^ 2 := sq_nonneg _; omega
    have hd2 : 2 ≤ d := by nlinarith
    have hdvd_nat : d.natAbs ∣ p ^ e := by
      simpa [hv_eq] using Int.natAbs_dvd_natAbs.mpr hd_dvd_v
    let q := d.natAbs.minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hqp : q = p :=
      (hp.dvd_iff_eq hq_prime.ne_one).mp
        (hq_prime.dvd_of_dvd_pow ((Nat.minFac_dvd d.natAbs).trans hdvd_nat)) |>.symm
    exact Int.natCast_dvd.mpr (hqp ▸ Nat.minFac_dvd d.natAbs)
  · have hv0_ge2 : 2 ≤ v0 := by omega
    by_contra hndvd
    let K := CyclotomicField (Fintype.card G) ℚ
    have hG_card : Fintype.card G = pa * v0 := by rw [hD.1.card_group, hmul]
    have hA_card : Fintype.card (G →* Kˣ) = pa * v0 := by rw [card_dual_eq_card, hG_card]
    let P : Subgroup G := powEqOneSubgroup G pa
    let Q : Subgroup G := powEqOneSubgroup G v0
    have hPQ_cards := coprime_subgroup_cards hG_card hcop
    let Phat : Subgroup (G →* Kˣ) := powEqOneSubgroup (G →* Kˣ) pa
    let Qhat : Subgroup (G →* Kˣ) := powEqOneSubgroup (G →* Kˣ) v0
    have hPQhat_cards := coprime_subgroup_cards hA_card hcop
    have hPhat_card : Nat.card Phat = pa := hPQhat_cards.1
    have hQhat_card : Nat.card Qhat = v0 := hPQhat_cards.2.1
    have hchar_int : ∀ φ : G →* Kˣ, ∃ z : ℤ, mulCharSum D φ = (z : K) := fun φ ↦
      PaperLib.Finset.IsTypeIIMulPDS.exists_int_charSum_eq ⟨hD, ⟨d, by rw [← sq, hsq]⟩⟩ φ
    have hmod_p : ∀ (η ψ : G →* Kˣ), ψ ∈ Phat →
        ∀ z₁ z₂ : ℤ, mulCharSum D η = (z₁ : K) → mulCharSum D (η * ψ) = (z₂ : K) →
          (p : ℤ) ∣ z₁ - z₂ := fun η ψ hψ z₁ z₂ hη hηψ ↦
      prime_dvd_charSum_sub_mul D hp e η ψ hψ hη hηψ
    have hPhat_nontriv : ∃ ψ₀ ∈ Phat, ψ₀ ≠ 1 := by
      classical
      have : Nontrivial Phat := Fintype.one_lt_card_iff_nontrivial.mp
        (by rw [← Nat.card_eq_fintype_card, hPhat_card]; omega)
      obtain ⟨⟨ψ₀, hψ₀P⟩, hψ₀1⟩ := exists_ne (1 : Phat)
      exact ⟨ψ₀, hψ₀P, fun h ↦ hψ₀1 (Subtype.ext h)⟩
    rcases hPhat_nontriv with ⟨ψ₀, hψ₀P, hψ₀1⟩
    obtain ⟨z₀, hz₀⟩ := hchar_int ψ₀
    have hz₀_mem : z₀ = x₁ ∨ z₀ = x₂ := by
      rcases hroots ψ₀ hψ₀1 with h | h
      · exact Or.inl (Int.cast_injective (hz₀.symm.trans h))
      · exact Or.inr (Int.cast_injective (hz₀.symm.trans h))
    have hsame_root : ∀ φ₁ φ₂ : G →* Kˣ, φ₁ ≠ 1 → φ₂ ≠ 1 →
        ∀ a b : ℤ, mulCharSum D φ₁ = (a : K) → mulCharSum D φ₂ = (b : K) →
          (p : ℤ) ∣ a - b → b = a := by
      intro φ₁ φ₂ h1 h2 a b ha hb hdvd
      have ha_m : a = x₁ ∨ a = x₂ := by
        rcases hroots φ₁ h1 with h | h
        · exact Or.inl (Int.cast_injective (ha.symm.trans h))
        · exact Or.inr (Int.cast_injective (ha.symm.trans h))
      have hb_m : b = x₁ ∨ b = x₂ := by
        rcases hroots φ₂ h2 with h | h
        · exact Or.inl (Int.cast_injective (hb.symm.trans h))
        · exact Or.inr (Int.cast_injective (hb.symm.trans h))
      rcases ha_m with rfl | rfl <;> rcases hb_m with rfl | rfl
      · rfl
      · exfalso; apply hndvd; rwa [← hdiff]
      · exfalso; apply hndvd; rw [← hdiff, ← neg_sub]; exact dvd_neg.mpr hdvd
      · rfl
    have hPhat_const : ∀ ψ ∈ Phat, ψ ≠ 1 → mulCharSum D ψ = (z₀ : K) := by
      intro ψ hψP hψ1
      obtain ⟨z, hz⟩ := hchar_int ψ
      have hd1 : (p : ℤ) ∣ (k : ℤ) - z₀ := by
        simpa using hmod_p 1 ψ₀ hψ₀P k z₀ (by simp [hD.1.card]) (by simpa using hz₀)
      have hd2 : (p : ℤ) ∣ (k : ℤ) - z := by
        simpa using hmod_p 1 ψ hψP k z (by simp [hD.1.card]) (by simpa using hz)
      have hdiff_z : (p : ℤ) ∣ z₀ - z := by
        have := dvd_sub hd2 hd1
        simpa [sub_sub_sub_cancel_left] using this
      rw [hz, hsame_root ψ₀ ψ hψ₀1 hψ1 z₀ z hz₀ hz hdiff_z]
    have hQhat_inv : ∀ η ∈ Qhat, η ≠ 1 → ∀ ψ ∈ Phat, mulCharSum D (η * ψ) = mulCharSum D η := by
      intro η hηQ hη1 ψ hψP
      have hηψ1 : η * ψ ≠ 1 := fun hmul1 ↦ by
        have hmem : η ∈ Phat ⊓ Qhat :=
          Subgroup.mem_inf.mpr ⟨(eq_inv_of_mul_eq_one_left hmul1) ▸ Phat.inv_mem hψP, hηQ⟩
        rw [hPQhat_cards.2.2, Subgroup.mem_bot] at hmem
        exact hη1 hmem
      obtain ⟨z₁, hz₁⟩ := hchar_int η
      obtain ⟨z₂, hz₂⟩ := hchar_int (η * ψ)
      rw [hz₂, hz₁, hsame_root η (η * ψ) hη1 hηψ1 z₁ z₂ hz₁ hz₂ (hmod_p η ψ hψP z₁ z₂ hz₁ hz₂)]
    classical
    let S : Finset G := D.filter (· ∈ Q)
    have hS_sub : S ⊆ D := Finset.filter_subset _ D
    have hS_one : (1 : G) ∉ S := fun h ↦ hD.one_notMem (hS_sub h)
    have hS_inv : S.IsInvClosed := fun x hx ↦ by
      rw [Finset.mem_filter] at hx ⊢; exact ⟨hD.isInvClosed hx.1, Q.inv_mem hx.2⟩
    have hsum_Phat : ∀ η : G →* Kˣ,
        ∑ ψ : Phat, mulCharSum D (η * ψ.1) = (pa : K) * mulCharSum S η := by
      intro η
      simp_rw [mulCharSum_def]
      rw [Finset.sum_comm]
      have hterm : ∀ d ∈ D, ∑ ψ : Phat, ((η * ψ.1) d : K) =
          if d ∈ Q then (pa : K) * (η d : K) else 0 := by
        intro d _
        simp_rw [MonoidHom.mul_apply, Units.val_mul, ← Finset.mul_sum]
        rw [sum_powEqOneSubgroup_dual_eq_ite hG_card hcop d]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.mul_sum]
    have hkS_rel : (k : ℤ) - z₀ = (pa : ℤ) * ((#S : ℤ) - z₀) := by
      have h1 := hsum_Phat 1
      simp only [one_mul, mulCharSum_one] at h1
      have hP1 : (1 : Phat) ∈ (Finset.univ : Finset Phat) := Finset.mem_univ 1
      rw [← Finset.add_sum_erase Finset.univ _ hP1] at h1
      have hhead : mulCharSum D ((1 : Phat) : G →* Kˣ) = (k : K) := by simp [hD.1.card]
      have htail : ∑ ψ ∈ (Finset.univ : Finset Phat).erase 1, mulCharSum D ψ.1 =
          ((pa - 1 : ℕ) : K) * (z₀ : K) := by
        have hconst : ∀ ψ ∈ (Finset.univ : Finset Phat).erase 1, mulCharSum D ψ.1 = (z₀ : K) :=
          fun ψ hψ ↦ hPhat_const ψ.1 ψ.2 fun h ↦ (Finset.mem_erase.mp hψ).1 (Subtype.ext h)
        rw [Finset.sum_congr rfl hconst, Finset.sum_const,
          Finset.card_erase_of_mem hP1, Finset.card_univ, ← Nat.card_eq_fintype_card (α := Phat),
          hPhat_card, nsmul_eq_mul]
      have h1pa : 1 ≤ pa := by omega
      have h1paK : ((pa - 1 : ℕ) : K) = (pa : K) - 1 := by rw [Nat.cast_sub h1pa, Nat.cast_one]
      rw [hhead, htail, h1paK] at h1
      have hZ' : (k : ℤ) + ((pa : ℤ) - 1) * z₀ = (pa : ℤ) * (#S : ℤ) := by exact_mod_cast h1
      linarith
    have hSQ_eq : ∀ η : Qhat, η ≠ 1 → mulCharSum S η.1 = mulCharSum D η.1 := by
      intro η hη1
      have h1 := hsum_Phat η.1
      have hconst : ∑ ψ : Phat, mulCharSum D (η.1 * ψ.1) = (pa : K) * mulCharSum D η.1 := by
        rw [Finset.sum_congr rfl fun ψ _ ↦ hQhat_inv η.1 η.2 (fun h ↦ hη1 (Subtype.ext h)) ψ.1 ψ.2,
          Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card (α := Phat), hPhat_card,
          nsmul_eq_mul]
      rw [hconst] at h1
      exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega)) h1).symm
    have hG_card' : Fintype.card G = v0 * pa := hG_card.trans (mul_comm pa v0)
    have hsum_S_Qhat : ∑ η : Qhat, mulCharSum S η.1 = 0 := by
      rw [Finset.sum_congr rfl fun η _ ↦ by rw [mulCharSum_def], Finset.sum_comm]
      refine Finset.sum_eq_zero fun d hdS ↦ ?_
      rw [sum_powEqOneSubgroup_dual_eq_ite hG_card' hcop.symm d]
      refine ite_eq_right_iff.mpr fun hdP ↦ False.elim ?_
      have hmem : d ∈ P ⊓ Q := Subgroup.mem_inf.mpr ⟨hdP, (Finset.mem_filter.mp hdS).2⟩
      rw [hPQ_cards.2.2, Subgroup.mem_bot] at hmem
      exact hS_one (hmem ▸ hdS)
    have hsum_S_sq : ∑ η : Qhat, (mulCharSum S η.1) ^ 2 = (v0 : K) * (#S : K) := by
      simp_rw [mulCharSum_sq_eq_sum_mulDiffCount_local hS_inv]
      rw [Finset.sum_comm]
      have hterm : ∀ g : G, ∑ η : Qhat, (mulDiffCount S S g : K) * (η.1 g : K) =
          if g = 1 then (v0 : K) * (#S : K) else 0 := by
        intro g
        rw [← Finset.mul_sum, sum_powEqOneSubgroup_dual_eq_ite hG_card' hcop.symm g]
        by_cases hg1 : g = 1
        · subst hg1; simp [mulDiffCount_self_one, mul_comm]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hg1 h).elim]
          split_ifs with hgP
          · have hzero : mulDiffCount S S g = 0 := by
              by_contra hpos
              obtain ⟨a, ha, b, hb, hab⟩ := mulDiffCount_pos_iff.mp (Nat.pos_of_ne_zero hpos)
              have hgQ : g ∈ Q := hab ▸ Q.mul_mem
                (Finset.mem_filter.mp ha).2 (Q.inv_mem (Finset.mem_filter.mp hb).2)
              have hmem : g ∈ P ⊓ Q := Subgroup.mem_inf.mpr ⟨hgP, hgQ⟩
              rw [hPQ_cards.2.2, Subgroup.mem_bot] at hmem
              exact hg1 hmem
            simp [hzero]
          · simp
      rw [Finset.sum_congr rfl fun g _ ↦ hterm g, Finset.sum_ite_eq']
      simp [Finset.mem_univ]
    have hsum_S_sq_rhs : ∑ η : Qhat, (mulCharSum S η.1) ^ 2 =
        (#S : K) ^ 2 + ((l : K) - (m : K)) * (-(#S : K)) +
          ((v0 - 1 : ℕ) : K) * ((k : K) - (m : K)) := by
      have hQ1 : (1 : Qhat) ∈ (Finset.univ : Finset Qhat) := Finset.mem_univ 1
      rw [← Finset.add_sum_erase Finset.univ _ hQ1]
      have hhead : (mulCharSum S ((1 : Qhat) : G →* Kˣ)) ^ 2 = (#S : K) ^ 2 := by simp
      have htail_sum :
          ∑ η ∈ (Finset.univ : Finset Qhat).erase 1, mulCharSum S η.1 = -(#S : K) := by
        have h1 := hsum_S_Qhat
        rw [← Finset.add_sum_erase Finset.univ _ hQ1,
          show mulCharSum S ((1 : Qhat) : G →* Kˣ) = (#S : K) by simp] at h1
        exact eq_neg_of_add_eq_zero_right h1
      have hquad : ∑ η ∈ (Finset.univ : Finset Qhat).erase 1, (mulCharSum S η.1) ^ 2 =
          ∑ η ∈ (Finset.univ : Finset Qhat).erase 1,
            (((l : K) - (m : K)) * mulCharSum S η.1 + ((k : K) - (m : K))) := by
        refine Finset.sum_congr rfl fun η hη ↦ ?_
        have hη1 : η ≠ 1 := (Finset.mem_erase.mp hη).1
        rw [hSQ_eq η hη1,
          PaperLib.Finset.IsRegularMulPDS.charSum_sq_eq hD (fun h ↦ hη1 (Subtype.ext h))]
      rw [hhead, hquad, Finset.sum_add_distrib, ← Finset.mul_sum, htail_sum, Finset.sum_const,
        Finset.card_erase_of_mem hQ1, Finset.card_univ, ← Nat.card_eq_fintype_card (α := Qhat),
        hQhat_card, nsmul_eq_mul, add_assoc]
    have hS_quad_Z : ((#S : ℤ) - x₁) * ((#S : ℤ) - x₂) =
        (v0 : ℤ) * (m : ℤ) - (v0 : ℤ) * ((k : ℤ) - (#S : ℤ)) := by
      have hK := hsum_S_sq.symm.trans hsum_S_sq_rhs
      have hsub1 : ((v0 - 1 : ℕ) : K) = (v0 : K) - 1 := by rw [Nat.cast_sub hv0_pos', Nat.cast_one]
      rw [hsub1] at hK
      have hZ : (v0 : ℤ) * (#S : ℤ) =
          (#S : ℤ) ^ 2 + ((l : ℤ) - m) * (-(#S : ℤ)) + ((v0 : ℤ) - 1) * ((k : ℤ) - m) := by
        exact_mod_cast hK
      linear_combination -hZ - (#S : ℤ) * hsum + hmul_roots
    let z₁ : ℤ := if z₀ = x₁ then x₂ else x₁
    have hroots_pair : z₀ + z₁ = x₁ + x₂ ∧ z₀ * z₁ = x₁ * x₂ := by
      rcases hz₀_mem with hz | hz
      · simp [z₁, hz]
      · have hne : x₂ ≠ x₁ := by linarith
        dsimp only [z₁]
        rw [hz, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
        exact ⟨add_comm _ _, mul_comm _ _⟩
    have hkz_prod : ((k : ℤ) - z₀) * ((k : ℤ) - z₁) = (m : ℤ) * (v : ℤ) := by
      linear_combination hkx_prod - (k : ℤ) * hroots_pair.1 + hroots_pair.2
    have hSz_prod : ((#S : ℤ) - z₀) * ((#S : ℤ) - z₁) =
        (v0 : ℤ) * (m : ℤ) - (v0 : ℤ) * ((k : ℤ) - (#S : ℤ)) := by
      linear_combination hS_quad_Z - (#S : ℤ) * hroots_pair.1 + hroots_pair.2
    have hSv0_prod : ((#S : ℤ) - z₀) * ((k : ℤ) - z₁) = (m : ℤ) * (v0 : ℤ) := by
      have hpa_ne0 : (pa : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt (by linarith [hpa2]))
      refine mul_left_cancel₀ hpa_ne0 ?_
      have h1 : (pa : ℤ) * (((#S : ℤ) - z₀) * ((k : ℤ) - z₁)) =
          ((k : ℤ) - z₀) * ((k : ℤ) - z₁) := by
        linear_combination -((k : ℤ) - z₁) * hkS_rel
      rw [h1, hkz_prod, ← hmul]; push_cast; ring
    have hdiff_prod : ((#S : ℤ) - z₀) * ((k : ℤ) - (#S : ℤ)) = (v0 : ℤ) * ((k : ℤ) - (#S : ℤ)) := by
      linear_combination hSv0_prod - hSz_prod
    have hkS_ne : (k : ℤ) - (#S : ℤ) ≠ 0 := by
      intro h0
      have hSD_eq : S = D := Finset.eq_of_subset_of_card_le hS_sub (by rw [hD.1.card]; omega)
      have hDQ : ∀ x ∈ D, x ∈ Q := fun x hx ↦ (Finset.mem_filter.mp (hSD_eq ▸ hx)).2
      have hex_g : ∃ g : G, g ∉ Q := by
        by_contra hall; push Not at hall
        have hle := Fintype.card_le_of_injective (fun g : G ↦ (⟨g, hall g⟩ : Q))
          (fun _ _ h ↦ congrArg Subtype.val h)
        rw [← Nat.card_eq_fintype_card (α := Q), hPQ_cards.2.1, hG_card] at hle; nlinarith
      rcases hex_g with ⟨g, hgQ⟩
      have hm_pos : 0 < mulDiffCount D D g :=
        (hD.1.mulDiffCount_eq_of_notMem (fun h ↦ by rw [h] at hgQ; exact hgQ Q.one_mem)
          (fun h ↦ hgQ (hDQ g h))) ▸ hm0
      obtain ⟨a, ha, b, hb, hab⟩ := mulDiffCount_pos_iff.mp hm_pos
      exact hgQ (hab ▸ Q.mul_mem (hDQ a ha) (Q.inv_mem (hDQ b hb)))
    have hSv0_eq : (#S : ℤ) - z₀ = (v0 : ℤ) := mul_right_cancel₀ hkS_ne hdiff_prod
    have hkv_eq : (k : ℤ) - z₀ = (v : ℤ) := by rw [hkS_rel, hSv0_eq, ← hmul]; push_cast; ring
    have hkz₁_eq : (k : ℤ) - z₁ = (m : ℤ) := by
      refine mul_left_cancel₀ (Int.natCast_ne_zero.mpr hv0_pos.ne') ?_
      rw [hkv_eq] at hkz_prod; linear_combination hkz_prod
    have hz₀_eq : z₀ = -1 := by
      refine mul_right_cancel₀ (by omega : (k : ℤ) - m ≠ 0) ?_
      have hzz_eq : z₀ * ((k : ℤ) - m) = -((k : ℤ) - m) := by
        nth_rw 1 [show (k : ℤ) - m = z₁ by linarith]
        rw [hroots_pair.2, hmul_roots]
      linear_combination hzz_eq
    rw [hz₀_eq] at hkv_eq; omega

end PrimeDivisorCore

section DualPDS

private lemma dualPDS_sum_inv_apply_mul_sq {A : Type*} [CommGroup A] [Fintype A] [DecidableEq A]
    {n v : ℕ} (hn : Fintype.card A = n) (hv : Fintype.card A = v)
    {S : Finset A} (hinv : S.IsInvClosed) (ψ : A) :
    ∑ χ : A →* (CyclotomicField n ℚ)ˣ,
      (((χ ψ)⁻¹ : (CyclotomicField n ℚ)ˣ) : CyclotomicField n ℚ) * (mulCharSum S χ) ^ 2 =
      (v : CyclotomicField n ℚ) * (mulDiffCount S S ψ : CyclotomicField n ℚ) := by
  let K := CyclotomicField n ℚ
  have := hasEnoughRootsOfUnity_cyclotomicField_of_card_eq hn
  simp_rw [mulCharSum_sq_eq_sum_mulDiffCount_local hinv, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ α : A, ∑ χ : A →* Kˣ, (((χ ψ)⁻¹ : Kˣ) : K) * ((mulDiffCount S S α : K) *
      (χ α : K)) = if α = ψ then (v : K) * (mulDiffCount S S α : K) else 0 := by
    intro α
    simp_rw [show ∀ χ : A →* Kˣ, (((χ ψ)⁻¹ : Kˣ) : K) * ((mulDiffCount S S α : K) * (χ α : K)) =
        (mulDiffCount S S α : K) * ((((χ ψ)⁻¹ : Kˣ) : K) * (χ α : K)) from fun χ ↦ by ring]
    rw [← Finset.mul_sum, CommGroup.sum_inv_mul_monoidHom_apply_eq_ite ψ α,
      Nat.card_eq_fintype_card, hv]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun α _ ↦ hterm α, Finset.sum_ite_eq']
  simp [Finset.mem_univ]

private lemma dualPDS_mulDiffCount_of_two_values {A : Type*} [CommGroup A] [Fintype A]
    [DecidableEq A] {n v : ℕ} (hn : Fintype.card A = n) (hv : Fintype.card A = v)
    {S : Finset A} (hinv : S.IsInvClosed) (hx₁ hx₂ : ℤ)
    (hval : ∀ χ : A →* (CyclotomicField n ℚ)ˣ, χ ≠ 1 →
      mulCharSum S χ = (hx₁ : CyclotomicField n ℚ) ∨
        mulCharSum S χ = (hx₂ : CyclotomicField n ℚ))
    {ψ : A} (hψ1 : ψ ≠ 1) :
    (v : ℤ) * (mulDiffCount S S ψ : ℤ) =
      ((#S : ℤ) - hx₁) * ((#S : ℤ) - hx₂) + (hx₁ + hx₂) * (if ψ ∈ S then (v : ℤ) else 0) := by
  classical
  let K := CyclotomicField n ℚ
  have := hasEnoughRootsOfUnity_cyclotomicField_of_card_eq hn
  have hlhs := dualPDS_sum_inv_apply_mul_sq hn hv hinv ψ
  have hquad : ∑ χ ∈ (Finset.univ : Finset (A →* Kˣ)).erase 1,
      (((χ ψ)⁻¹ : Kˣ) : K) * (mulCharSum S χ) ^ 2 =
      ((hx₁ : K) + (hx₂ : K)) * ∑ χ ∈ (Finset.univ : Finset (A →* Kˣ)).erase 1,
        (((χ ψ)⁻¹ : Kˣ) : K) * mulCharSum S χ -
      (hx₁ : K) * (hx₂ : K) * ∑ χ ∈ (Finset.univ : Finset (A →* Kˣ)).erase 1,
        (((χ ψ)⁻¹ : Kˣ) : K) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun χ hχ ↦ ?_
    rcases hval χ (Finset.mem_erase.mp hχ).1 with hc | hc <;> rw [hc] <;> ring
  have hsum_er : ∑ χ ∈ (Finset.univ : Finset (A →* Kˣ)).erase 1, (((χ ψ)⁻¹ : Kˣ) : K) = -1 := by
    have hall := Finset.add_sum_erase (Finset.univ : Finset (A →* Kˣ))
      (fun χ ↦ (((χ ψ)⁻¹ : Kˣ) : K)) (Finset.mem_univ 1)
    have hzero : ∑ χ : A →* Kˣ, (((χ ψ)⁻¹ : Kˣ) : K) = 0 := by
      simp_rw [← map_inv]; rw [CommGroup.sum_monoidHom_apply_eq_ite ψ⁻¹,
        ite_eq_right_iff.mpr fun h ↦ (inv_ne_one.mpr hψ1 h).elim]
    rw [hzero] at hall; simp only [MonoidHom.one_apply, inv_one, Units.val_one] at hall
    exact eq_neg_of_add_eq_zero_right hall
  have hsum_S : ∑ χ ∈ (Finset.univ : Finset (A →* Kˣ)).erase 1,
      (((χ ψ)⁻¹ : Kˣ) : K) * mulCharSum S χ = (if ψ ∈ S then (v : K) else 0) - (#S : K) := by
    have hall := Finset.add_sum_erase (Finset.univ : Finset (A →* Kˣ))
      (fun χ ↦ (((χ ψ)⁻¹ : Kˣ) : K) * mulCharSum S χ) (Finset.mem_univ 1)
    have hinv_eq : ∑ χ : A →* Kˣ, (((χ ψ)⁻¹ : Kˣ) : K) * mulCharSum S χ =
        if ψ ∈ S then (v : K) else 0 := by
      have hsumA := sum_char_apply_mul_charSum (H := A) hn hinv ψ⁻¹
      have hcardK : (n : K) = (v : K) := congrArg Nat.cast (hn.symm.trans hv)
      have hmem : ψ⁻¹ ∈ S ↔ ψ ∈ S := ⟨fun h ↦ inv_inv ψ ▸ hinv h, fun h ↦ hinv h⟩
      simp_rw [map_inv] at hsumA; rw [hcardK] at hsumA; simpa [hmem] using hsumA
    rw [hinv_eq] at hall
    simp only [MonoidHom.one_apply, inv_one, Units.val_one, one_mul, mulCharSum_one] at hall
    exact eq_sub_of_add_eq' hall
  have hhead : (((1 : A →* Kˣ) ψ)⁻¹ : Kˣ).val * (mulCharSum S (1 : A →* Kˣ)) ^ 2 =
      (#S : K) ^ 2 := by simp
  have hrhs : ∑ χ : A →* Kˣ, (((χ ψ)⁻¹ : Kˣ) : K) * (mulCharSum S χ) ^ 2 =
      (#S : K) ^ 2 + ((hx₁ : K) + (hx₂ : K)) * ((if ψ ∈ S then (v : K) else 0) - (#S : K)) +
        (hx₁ : K) * (hx₂ : K) := by
    rw [← Finset.add_sum_erase (Finset.univ : Finset (A →* Kˣ)) _ (Finset.mem_univ 1),
      hhead, hquad, hsum_er, hsum_S]; ring
  have hK_eq := hlhs.symm.trans hrhs
  by_cases hψS : ψ ∈ S
  · simp only [hψS, ↓reduceIte] at hK_eq ⊢
    refine Int.cast_injective (α := K) ?_; push_cast; linear_combination hK_eq
  · simp only [hψS, ↓reduceIte] at hK_eq ⊢
    refine Int.cast_injective (α := K) ?_; push_cast; linear_combination hK_eq

private lemma dualPDS_card_mul_eq_of_two_values {A : Type*} [CommGroup A] [Fintype A]
    {n v : ℕ} (hn : Fintype.card A = n) (hv : Fintype.card A = v)
    {S : Finset A} (hinv : S.IsInvClosed) (h1 : (1 : A) ∉ S) (hx₁ hx₂ : ℤ)
    (hval : ∀ χ : A →* (CyclotomicField n ℚ)ˣ, χ ≠ 1 →
      mulCharSum S χ = (hx₁ : CyclotomicField n ℚ) ∨
        mulCharSum S χ = (hx₂ : CyclotomicField n ℚ)) :
    (v : ℤ) * (#S : ℤ) = ((#S : ℤ) - hx₁) * ((#S : ℤ) - hx₂) - (v : ℤ) * (hx₁ * hx₂) := by
  classical
  let K := CyclotomicField n ℚ
  have := hasEnoughRootsOfUnity_cyclotomicField_of_card_eq hn
  have hv_pos : 0 < v := hv ▸ Fintype.card_pos
  have hlhs := dualPDS_sum_inv_apply_mul_sq hn hv hinv 1
  simp only [map_one, inv_one, Units.val_one, one_mul, mulDiffCount_self_one] at hlhs
  have hsum_1 : ∑ χ : A →* Kˣ, mulCharSum S χ = 0 := by
    simp_rw [mulCharSum_def]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    rw [CommGroup.sum_monoidHom_apply_eq_ite α,
      ite_eq_right_iff.mpr fun h ↦ (h1 (by rw [← h]; exact hα)).elim]
  have htail_sum : ∑ χ ∈ (Finset.univ : Finset (A →* Kˣ)).erase 1, mulCharSum S χ = -(#S : K) := by
    have hsum := hsum_1
    rw [← Finset.add_sum_erase (Finset.univ : Finset (A →* Kˣ)) _ (Finset.mem_univ 1),
      mulCharSum_one] at hsum
    exact eq_neg_of_add_eq_zero_right hsum
  have hquad : ∑ χ ∈ (Finset.univ : Finset (A →* Kˣ)).erase 1, (mulCharSum S χ) ^ 2 =
      ((hx₁ : K) + (hx₂ : K)) * ∑ χ ∈ (Finset.univ : Finset (A →* Kˣ)).erase 1, mulCharSum S χ -
      (hx₁ : K) * (hx₂ : K) * ∑ _χ ∈ (Finset.univ : Finset (A →* Kˣ)).erase 1, (1 : K) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun χ hχ ↦ ?_
    rcases hval χ (Finset.mem_erase.mp hχ).1 with hc | hc <;> rw [hc] <;> ring
  have hA_dual_card : Fintype.card (A →* Kˣ) = v := by
    rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity,
      Nat.card_eq_fintype_card, hv]
  have hrhs : ∑ χ : A →* Kˣ, (mulCharSum S χ) ^ 2 =
      (#S : K) ^ 2 + ((hx₁ : K) + (hx₂ : K)) * (-(#S : K)) -
        ((v - 1 : ℕ) : K) * ((hx₁ : K) * (hx₂ : K)) := by
    rw [← Finset.add_sum_erase (Finset.univ : Finset (A →* Kˣ)) _ (Finset.mem_univ 1),
      mulCharSum_one, hquad, htail_sum, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, hA_dual_card,
      nsmul_eq_mul, mul_one]; ring
  have hK_eq := hlhs.symm.trans hrhs
  have hsub1 : ((v - 1 : ℕ) : K) = (v : K) - 1 := by rw [Nat.cast_sub hv_pos, Nat.cast_one]
  rw [hsub1] at hK_eq
  refine Int.cast_injective (α := K) ?_; push_cast; linear_combination hK_eq

private lemma prime_dvd_sq_card_div_sqrt_discriminant_of_isTypeIIMulPDS
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {v k l m : ℕ} {D : Finset G} (hD : D.IsRegularMulPDS v k l m)
    (hm0 : 0 < m) (hmk : m < k) (hkv : k < v - 1)
    {d : ℤ} (hd : 0 < d) (hsq : pdsDiscriminant k l m = d ^ 2)
    {u : ℤ} (hu : d * u = (v : ℤ)) {p : ℕ} (hp : p.Prime) (hpv : p ∣ v) : (p : ℤ) ∣ u := by
  classical
  let K := CyclotomicField (Fintype.card G) ℚ
  let A := G →* Kˣ
  have hA_cardG : Fintype.card A = Fintype.card G := card_dual_eq_card G
  have hA_card : Fintype.card A = v := by rw [hA_cardG, hD.1.card_group]
  have hv_pos : 0 < v := hD.1.card_group ▸ Fintype.card_pos
  have hu_pos : 0 < u := by nlinarith only [hu, hd, hv_pos]
  obtain ⟨x₁, x₂, hdiff, _, hmul_roots, hx₁_pos, hx₂_neg, hkx_prod, hroots⟩ :=
    exists_roots_of_sq_discriminant hD hmk hd hsq
  have hx₂_le : x₂ ≤ -2 := by
    by_contra hgt
    have hx₂_eq : x₂ = -1 := by omega
    have hx₁_eq : x₁ = (k : ℤ) - m := by rw [hx₂_eq] at hmul_roots; linarith
    have hprod' : (m : ℤ) * ((k : ℤ) + 1) = (m : ℤ) * (v : ℤ) := by
      rw [← hkx_prod, hx₁_eq, hx₂_eq]; ring
    have hkv_eq := mul_left_cancel₀ (Int.natCast_ne_zero.mpr hm0.ne') hprod'
    omega
  have hkx₁_gt : (m : ℤ) < (k : ℤ) - x₁ := by
    have h1 : x₁ * 2 ≤ x₁ * (-x₂) := Int.mul_le_mul_of_nonneg_left (by omega) hx₁_pos.le
    linarith only [h1, hmul_roots, hx₁_pos]
  have hkx₂_lt : (k : ℤ) - x₂ < (v : ℤ) := by
    have hlt : (m : ℤ) * (v : ℤ) < ((k : ℤ) - x₁) * (v : ℤ) :=
      Int.mul_lt_mul_of_pos_right hkx₁_gt (Int.natCast_pos.mpr hv_pos)
    rw [← hkx_prod] at hlt
    exact Int.lt_of_mul_lt_mul_left hlt (by omega : 0 ≤ (k : ℤ) - x₁)
  let Dhat : Finset A := (Finset.univ.erase 1).filter fun φ ↦ mulCharSum D φ = (x₁ : K)
  have h1_notMem : (1 : A) ∉ Dhat := fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hinv_hat : Dhat.IsInvClosed := fun φ hφ ↦ by
    rw [Finset.mem_filter, Finset.mem_erase] at hφ ⊢
    refine ⟨⟨inv_ne_one.mpr hφ.1.1, Finset.mem_univ _⟩, ?_⟩
    have hinv_sum : mulCharSum D φ⁻¹ = mulCharSum D φ := by
      have heq := mulCharSum_inv_eq_of_isInvClosed hD.isInvClosed φ
      simp only [mulCharSum_def] at heq ⊢; rw [← heq]
      exact Finset.sum_congr rfl fun a _ ↦ by simp
    rw [hinv_sum, hφ.2]
  obtain ⟨q, hq⟩ := (sqrt_discriminant_dvd_card_and_sub_root hD hmk hkv hd hdiff
    fun φ hφ ↦ hroots φ hφ).2
  let hx₂ : ℤ := -q
  have dhx₂ : d * hx₂ = -((k : ℤ) - x₂) := by dsimp [hx₂]; linarith
  let hx₁ : ℤ := u + hx₂
  have hx_diff : hx₁ - hx₂ = u := by dsimp [hx₁]; ring
  have hx₂_neg' : hx₂ < 0 := by nlinarith only [dhx₂, hd, hx₂_neg]
  have dhx₁ : d * hx₁ = (v : ℤ) - ((k : ℤ) - x₂) := by dsimp [hx₁]; linarith
  have hx₁_pos' : 0 < hx₁ := by nlinarith only [dhx₁, hd, hkx₂_lt]
  have := hasEnoughRootsOfUnity_cyclotomicField_of_card_eq (H := G) rfl
  let e : (A →* Kˣ) ≃* G := CommGroup.monoidHomMonoidHomEquiv G K
  have hchar_hat_eval : ∀ (χ : A →* Kˣ), mulCharSum Dhat χ = ∑ φ ∈ Dhat, (φ (e χ) : K) :=
    fun χ ↦ Finset.sum_congr rfl fun φ _ ↦ by
      rw [← CommGroup.apply_monoidHomMonoidHomEquiv (G := G) (M := K) φ χ]
  have hD_split : ∀ φ : A, φ ≠ 1 →
      mulCharSum D φ = (x₂ : K) + (if φ ∈ Dhat then (d : K) else 0) := by
    intro φ hφ
    rcases hroots φ hφ with h1 | h2
    · have hmem : φ ∈ Dhat :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hφ, Finset.mem_univ _⟩, h1⟩
      rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim, h1]
      have hx := congrArg (Int.cast (R := K)) hdiff; push_cast at hx; linear_combination hx
    · have hnmem : φ ∉ Dhat := fun hmem ↦ by
        have hx : x₁ = x₂ := Int.cast_injective ((Finset.mem_filter.mp hmem).2.symm.trans h2)
        linarith only [hx, hdiff, hd]
      rw [ite_eq_right_iff.mpr fun h ↦ (hnmem h).elim, add_zero, h2]
  have hDhat_sum_rel := fun g hg ↦ sum_char_apply_mul_charSum_of_indicator hD.isInvClosed
    hD.1.card_group x₂ d Dhat (Finset.filter_subset _ _) hD_split g hg
  have hchar_hat_val : ∀ (χ : A →* Kˣ), χ ≠ 1 →
      mulCharSum Dhat χ = if e χ ∈ D then (hx₁ : K) else (hx₂ : K) := by
    intro χ hχ
    have hrel := hDhat_sum_rel (e χ) (fun h ↦ hχ (e.injective (h.trans (map_one e).symm)))
    rw [← hchar_hat_eval χ, hD.1.card] at hrel
    have hdK : (d : K) ≠ 0 := Int.cast_ne_zero.mpr hd.ne'
    by_cases hgD : e χ ∈ D
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hgD).elim] at hrel ⊢
      refine mul_left_cancel₀ hdK ?_
      have hdhx₁ := congrArg (Int.cast (R := K)) dhx₁
      push_cast at hdhx₁ ⊢; linear_combination -hrel - hdhx₁
    · rw [ite_eq_right_iff.mpr fun h ↦ (hgD h).elim] at hrel ⊢
      refine mul_left_cancel₀ hdK ?_
      have hdhx₂ := congrArg (Int.cast (R := K)) dhx₂
      push_cast at hdhx₂ ⊢; linear_combination -hrel - hdhx₂
  have hchar_hat_or : ∀ χ : A →* Kˣ, χ ≠ 1 →
      mulCharSum Dhat χ = (hx₁ : K) ∨ mulCharSum Dhat χ = (hx₂ : K) := by
    intro χ hχ; rw [hchar_hat_val χ hχ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hDhat_card_eq : (#Dhat : ℤ) = u * (-x₂) + hx₂ := by
    have h1 := sum_char_apply_mul_charSum (H := G) rfl hD.isInvClosed 1
    rw [ite_eq_right_iff.mpr fun h ↦ (hD.one_notMem h).elim] at h1
    have hsplit_univ : ∑ φ : A, ((φ 1 : K) * mulCharSum D φ) =
        (k : K) + ∑ φ ∈ (Finset.univ : Finset A).erase 1, mulCharSum D φ := by
      rw [← Finset.add_sum_erase (Finset.univ : Finset A) _ (Finset.mem_univ 1)]; simp [hD.1.card]
    have hsplit : ∑ φ ∈ (Finset.univ : Finset A).erase 1, mulCharSum D φ =
        ((v - 1 : ℕ) : K) * (x₂ : K) + (d : K) * (#Dhat : K) := by
      have hrew : ∑ φ ∈ (Finset.univ : Finset A).erase 1, mulCharSum D φ =
          ∑ φ ∈ (Finset.univ : Finset A).erase 1, ((x₂ : K) + if φ ∈ Dhat then (d : K) else 0) :=
        Finset.sum_congr rfl fun φ hφ ↦ hD_split φ (Finset.mem_erase.mp hφ).1
      rw [hrew, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, hA_card, nsmul_eq_mul,
        ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul]
      change ((v - 1 : ℕ) : K) * (x₂ : K) + (#Dhat : K) * (d : K) =
        ((v - 1 : ℕ) : K) * (x₂ : K) + (d : K) * (#Dhat : K)
      ring
    rw [hsplit_univ, hsplit] at h1
    have hZ' : (k : ℤ) + ((v : ℤ) - 1) * x₂ + d * (#Dhat : ℤ) = 0 := by
      refine Int.cast_injective (α := K) ?_
      rw [Nat.cast_sub hv_pos, Nat.cast_one] at h1
      simpa [add_assoc] using h1
    exact mul_left_cancel₀ hd.ne' (by linear_combination hZ' + x₂ * hu - dhx₂)
  have hDhat_lt : #Dhat < v - 1 := by
    have hle : #Dhat ≤ v - 1 := by
      have h1 := Finset.card_le_card (Finset.filter_subset (fun φ ↦ mulCharSum D φ = (x₁ : K))
        ((Finset.univ : Finset A).erase 1))
      rwa [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, hA_card] at h1
    by_contra hge
    have heq : (#Dhat : ℤ) = (v : ℤ) - 1 := by omega
    have h0 : d * (#Dhat : ℤ) = (v : ℤ) * (-x₂) - ((k : ℤ) - x₂) := by
      rw [hDhat_card_eq]; linear_combination -x₂ * hu + dhx₂
    rw [heq] at h0
    have h1 : (k : ℤ) + ((v : ℤ) - 1) * x₁ = 0 := by
      linear_combination h0 + ((v : ℤ) - 1) * hdiff
    have hpos1 : 0 < ((v : ℤ) - 1) * x₁ := Int.mul_pos (by omega) hx₁_pos
    omega
  have hDhat_pos : 0 < #Dhat := by
    have h_gt : -u < hx₂ := by nlinarith only [dhx₂, hkx₂_lt, hu, hd]
    have h2u : u * 2 ≤ u * (-x₂) := Int.mul_le_mul_of_nonneg_left (by omega) hu_pos.le
    omega
  have hDhat_diff := fun {ψ : A} (hψ : ψ ≠ 1) ↦
    dualPDS_mulDiffCount_of_two_values hA_cardG hA_card hinv_hat hx₁ hx₂ hchar_hat_or hψ
  obtain ⟨ψ₁, hψ₁⟩ := Finset.card_pos.mp hDhat_pos
  have hψ₁1 : ψ₁ ≠ 1 := (Finset.mem_erase.mp (Finset.mem_filter.mp hψ₁).1).1
  have hDhat_sub : Dhat ⊆ (Finset.univ : Finset A).erase 1 := Finset.filter_subset _ _
  have hcompl_pos : 0 < #((Finset.univ : Finset A).erase 1 \ Dhat) := by
    rw [Finset.card_sdiff_of_subset hDhat_sub,
      Finset.card_erase_of_mem (Finset.mem_univ (1 : A)), Finset.card_univ, hA_card]; omega
  obtain ⟨ψ₀, hψ₀⟩ := Finset.card_pos.mp hcompl_pos
  rw [Finset.mem_sdiff, Finset.mem_erase] at hψ₀
  let hl : ℕ := mulDiffCount Dhat Dhat ψ₁
  let hm : ℕ := mulDiffCount Dhat Dhat ψ₀
  have hDhat_pds : Dhat.IsRegularMulPDS v (#Dhat) hl hm := by
    refine ⟨⟨hA_card, rfl, fun ψ hψ ↦ ⟨fun hmem ↦ ?_, fun hnmem ↦ ?_⟩⟩, h1_notMem, hinv_hat⟩
    · have h1 := hDhat_diff hψ; have h2 := hDhat_diff hψ₁1
      rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim] at h1
      rw [ite_eq_left_iff.mpr fun h ↦ (h hψ₁).elim] at h2
      exact Int.ofNat.inj (mul_left_cancel₀ (Int.natCast_ne_zero.mpr hv_pos.ne') (h1.trans h2.symm))
    · have h1 := hDhat_diff hψ; have h2 := hDhat_diff hψ₀.1.1
      rw [ite_eq_right_iff.mpr fun h ↦ (hnmem h).elim] at h1
      rw [ite_eq_right_iff.mpr fun h ↦ (hψ₀.2 h).elim] at h2
      exact Int.ofNat.inj (mul_left_cancel₀ (Int.natCast_ne_zero.mpr hv_pos.ne') (h1.trans h2.symm))
  have hm_eq_Z : (v : ℤ) * (hm : ℤ) = ((#Dhat : ℤ) - hx₁) * ((#Dhat : ℤ) - hx₂) := by
    have h := hDhat_diff hψ₀.1.1
    rwa [ite_eq_right_iff.mpr fun h ↦ (hψ₀.2 h).elim, mul_zero, add_zero] at h
  have hl_eq_Z : (v : ℤ) * (hl : ℤ) =
      ((#Dhat : ℤ) - hx₁) * ((#Dhat : ℤ) - hx₂) + (hx₁ + hx₂) * (v : ℤ) := by
    have h := hDhat_diff hψ₁1; rwa [ite_eq_left_iff.mpr fun h ↦ (h hψ₁).elim] at h
  have hm_pos : 0 < hm := by
    have hsub2 : (#Dhat : ℤ) - hx₂ = u * (-x₂) := by linarith only [hDhat_card_eq]
    have hsub1 : (#Dhat : ℤ) - hx₁ = u * (-x₂ - 1) := by dsimp [hx₁]; linarith only [hDhat_card_eq]
    have hprod_pos : 0 < ((#Dhat : ℤ) - hx₁) * ((#Dhat : ℤ) - hx₂) := by
      rw [hsub1, hsub2]
      exact Int.mul_pos (Int.mul_pos hu_pos (by omega)) (Int.mul_pos hu_pos (by omega))
    have hvm : 0 < (v : ℤ) * (hm : ℤ) := hm_eq_Z.symm ▸ hprod_pos
    have hhmZ : (0 : ℤ) < (hm : ℤ) := Int.pos_of_mul_pos_right hvm (by positivity)
    omega
  have hlm_diff : (hl : ℤ) - (hm : ℤ) = hx₁ + hx₂ := by
    refine mul_left_cancel₀ (Int.natCast_ne_zero.mpr hv_pos.ne') ?_
    linear_combination hl_eq_Z - hm_eq_Z
  have hkm_eq : (#Dhat : ℤ) - (hm : ℤ) = -hx₁ * hx₂ := by
    have hcard_mul := dualPDS_card_mul_eq_of_two_values hA_cardG hA_card hinv_hat h1_notMem
      hx₁ hx₂ hchar_hat_or
    refine mul_left_cancel₀ (Int.natCast_ne_zero.mpr hv_pos.ne') ?_
    linear_combination hcard_mul - hm_eq_Z
  have hm_lt : hm < #Dhat := by
    have hpos_prod : 0 < hx₁ * (-hx₂) := Int.mul_pos hx₁_pos' (by omega)
    have hrew : -hx₁ * hx₂ = hx₁ * (-hx₂) := by ring
    omega
  have hdisc_hat : pdsDiscriminant (#Dhat) hl hm = u ^ 2 := by
    rw [pdsDiscriminant_def, hlm_diff, hkm_eq, ← hx_diff]; ring
  exact prime_dvd_sqrt_discriminant_of_isTypeIIMulPDS hDhat_pds hm_pos hm_lt hDhat_lt
    hu_pos hdisc_hat hp (hA_card ▸ hpv)

end DualPDS

section PrimeDivisorTheorem

/-- **Ma's Prime-Divisor Lemma (multiplicative)**: for every regular `(v, k, l, m)`-partial
difference set `D` in a finite abelian group `G` satisfying the non-degeneracy conditions `0 < m`,
`m < k`, and `k < v - 1`, and every prime `p`, the following are equivalent:
1. `p ∣ v`;
2. `(p : ℤ) ∣ pdsDiscriminant k l m`;
3. `(p : ℤ) ∣ (v : ℤ) ^ 2 / pdsDiscriminant k l m`. -/
theorem IsRegularMulPDS.prime_dvd_tfae {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {v k l m : ℕ} {D : Finset G} (hD : D.IsRegularMulPDS v k l m)
    (hm0 : 0 < m) (hmk : m < k) (hkv : k < v - 1) {p : ℕ} (hp : p.Prime) :
    List.TFAE [p ∣ v, (p : ℤ) ∣ pdsDiscriminant k l m,
      (p : ℤ) ∣ (v : ℤ) ^ 2 / pdsDiscriminant k l m] := by
  have hdvd_sq := hD.pdsDiscriminant_dvd_sq_card hmk hkv
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h12 : p ∣ v ↔ (p : ℤ) ∣ pdsDiscriminant k l m := by
    constructor
    · intro hpv
      by_cases hsq : IsSquare (pdsDiscriminant k l m)
      · obtain ⟨d, hd, hd2⟩ := exists_pos_sqrt_discriminant ⟨hD, hsq⟩ hmk
        rw [hd2]
        exact dvd_pow (prime_dvd_sqrt_discriminant_of_isTypeIIMulPDS hD hm0 hmk hkv hd hd2 hp hpv)
          two_ne_zero
      · have hv2 : 2 ≤ v := by omega
        have hdisc : pdsDiscriminant k l m = (v : ℤ) := by
          by_contra hne; exact hsq
            (PaperLib.Finset.IsRegularMulPDS.isTypeIIMulPDS_of_pdsDiscriminant_ne hD hv2 hne).2
        rw [hdisc]; exact Int.natCast_dvd_natCast.mpr hpv
    · intro hpΔ
      exact Int.natCast_dvd_natCast.mp (hpZ.dvd_of_dvd_pow (hpΔ.trans hdvd_sq))
  have h13 : p ∣ v ↔ (p : ℤ) ∣ (v : ℤ) ^ 2 / pdsDiscriminant k l m := by
    constructor
    · intro hpv
      by_cases hsq : IsSquare (pdsDiscriminant k l m)
      · obtain ⟨d, hd, hd2⟩ := exists_pos_sqrt_discriminant ⟨hD, hsq⟩ hmk
        obtain ⟨u, hu⟩ := IsTypeIIMulPDS.sqrt_discriminant_dvd_card ⟨hD, hsq⟩ hmk hkv hd2
        have hdiv : (v : ℤ) ^ 2 / pdsDiscriminant k l m = u ^ 2 := by
          rw [hd2, hu, mul_pow, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hd.ne')]
        rw [hdiv]
        exact dvd_pow
          (prime_dvd_sq_card_div_sqrt_discriminant_of_isTypeIIMulPDS hD hm0 hmk hkv hd hd2 hu.symm
            hp hpv) two_ne_zero
      · have hv2 : 2 ≤ v := by omega
        have hdisc : pdsDiscriminant k l m = (v : ℤ) := by
          by_contra hne; exact hsq
            (PaperLib.Finset.IsRegularMulPDS.isTypeIIMulPDS_of_pdsDiscriminant_ne hD hv2 hne).2
        rw [hdisc, sq, Int.mul_ediv_cancel_left _ (by omega : (v : ℤ) ≠ 0)]
        exact Int.natCast_dvd_natCast.mpr hpv
    · intro hpq
      have hmul_eq : pdsDiscriminant k l m * ((v : ℤ) ^ 2 / pdsDiscriminant k l m) = (v : ℤ) ^ 2 :=
        Int.mul_ediv_cancel' hdvd_sq
      exact Int.natCast_dvd_natCast.mp (hpZ.dvd_of_dvd_pow (hmul_eq ▸ hpq.mul_left _))
  refine List.tfae_of_forall (b := p ∣ v) fun a ha ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact Iff.rfl
  · exact h12.symm
  · exact h13.symm

/-- For a regular `(v, k, l, m)`-PDS in a finite abelian group with `0 < m < k < v - 1` and a prime
`p`, `(p : ℤ) ∣ pdsDiscriminant k l m ↔ p ∣ v`. -/
theorem IsRegularMulPDS.prime_dvd_pdsDiscriminant_iff {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {v k l m : ℕ} {D : Finset G} (hD : D.IsRegularMulPDS v k l m)
    (hm0 : 0 < m) (hmk : m < k) (hkv : k < v - 1) {p : ℕ} (hp : p.Prime) :
    (p : ℤ) ∣ pdsDiscriminant k l m ↔ p ∣ v :=
  (hD.prime_dvd_tfae hm0 hmk hkv hp).out 2 1

/-- For a regular `(v, k, l, m)`-PDS in a finite abelian group with `0 < m < k < v - 1` and a prime
`p`, `(p : ℤ) ∣ (v : ℤ) ^ 2 / pdsDiscriminant k l m ↔ p ∣ v`. -/
theorem IsRegularMulPDS.prime_dvd_sq_card_div_pdsDiscriminant_iff {G : Type*} [CommGroup G]
    [Fintype G] [DecidableEq G] {v k l m : ℕ} {D : Finset G} (hD : D.IsRegularMulPDS v k l m)
    (hm0 : 0 < m) (hmk : m < k) (hkv : k < v - 1) {p : ℕ} (hp : p.Prime) :
    (p : ℤ) ∣ (v : ℤ) ^ 2 / pdsDiscriminant k l m ↔ p ∣ v :=
  (hD.prime_dvd_tfae hm0 hmk hkv hp).out 3 1

/-- **Ma's Prime-Divisor Lemma (additive)**: for every additive regular `(v, k, l, m)`-partial
difference set `D` in a finite abelian group `G` satisfying `0 < m`, `m < k`, and `k < v - 1`,
and every prime `p`, the following are equivalent:
1. `p ∣ v`;
2. `(p : ℤ) ∣ pdsDiscriminant k l m`;
3. `(p : ℤ) ∣ (v : ℤ) ^ 2 / pdsDiscriminant k l m`. -/
theorem IsRegularPDS.prime_dvd_tfae {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {v k l m : ℕ} {D : Finset G} (hD : D.IsRegularPDS v k l m)
    (hm0 : 0 < m) (hmk : m < k) (hkv : k < v - 1) {p : ℕ} (hp : p.Prime) :
    List.TFAE [p ∣ v, (p : ℤ) ∣ pdsDiscriminant k l m,
      (p : ℤ) ∣ (v : ℤ) ^ 2 / pdsDiscriminant k l m] :=
  (isRegularMulPDS_map_ofAdd_iff.mpr hD).prime_dvd_tfae hm0 hmk hkv hp

/-- Additive version of `Finset.IsRegularMulPDS.prime_dvd_pdsDiscriminant_iff`. -/
theorem IsRegularPDS.prime_dvd_pdsDiscriminant_iff {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {v k l m : ℕ} {D : Finset G} (hD : D.IsRegularPDS v k l m)
    (hm0 : 0 < m) (hmk : m < k) (hkv : k < v - 1) {p : ℕ} (hp : p.Prime) :
    (p : ℤ) ∣ pdsDiscriminant k l m ↔ p ∣ v :=
  (hD.prime_dvd_tfae hm0 hmk hkv hp).out 2 1

/-- Additive version of `Finset.IsRegularMulPDS.prime_dvd_sq_card_div_pdsDiscriminant_iff`. -/
theorem IsRegularPDS.prime_dvd_sq_card_div_pdsDiscriminant_iff {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {v k l m : ℕ} {D : Finset G} (hD : D.IsRegularPDS v k l m)
    (hm0 : 0 < m) (hmk : m < k) (hkv : k < v - 1) {p : ℕ} (hp : p.Prime) :
    (p : ℤ) ∣ (v : ℤ) ^ 2 / pdsDiscriminant k l m ↔ p ∣ v :=
  (hD.prime_dvd_tfae hm0 hmk hkv hp).out 3 1

end PrimeDivisorTheorem

section Witnesses

/-- Sharpness witness for `0 < m`: `{2, 4} ⊆ ZMod 6` is a regular `(6, 2, 1, 0)`-PDS with
`0 < k`, `m < k`, `k < v - 1`, and discriminant `pdsDiscriminant 2 1 0 = 9`, which is not
divisible by `2 ∣ 6`. -/
theorem isRegularPDS_two_four_zmod_six : ({2, 4} : Finset (ZMod 6)).IsRegularPDS 6 2 1 0 :=
  ⟨by rw [isPartialDifferenceSet_iff, ZMod.card 6]; decide, by decide,
    by rw [isNegClosed_iff]; decide⟩

/-- Sharpness counterexample showing that the hypothesis `0 < m` in Ma's Prime-Divisor Lemma
cannot be omitted. -/
theorem not_forall_prime_dvd_pdsDiscriminant_of_m_eq_zero :
    ¬ (∀ (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H] (D : Finset H) (v k l m p : ℕ),
        D.IsRegularPDS v k l m → m < k → k < v - 1 → p.Prime →
          p ∣ v → (p : ℤ) ∣ pdsDiscriminant k l m) := by
  intro hall
  have h2 := hall (ZMod 6) ({2, 4} : Finset (ZMod 6)) 6 2 1 0 2
    isRegularPDS_two_four_zmod_six (by omega) (by omega) Nat.prime_two (by decide)
  rw [show pdsDiscriminant 2 1 0 = 9 by decide] at h2; norm_num at h2

/-- Sharpness witness for `m < k`: `{1, 3, 5} ⊆ ZMod 6` is a regular `(6, 3, 0, 3)`-PDS with
`0 < m`, `m = k`, `k < v - 1`, and discriminant `pdsDiscriminant 3 0 3 = 9`, which is not
divisible by `2 ∣ 6`. -/
theorem isRegularPDS_one_three_five_zmod_six :
    ({1, 3, 5} : Finset (ZMod 6)).IsRegularPDS 6 3 0 3 :=
  ⟨by rw [isPartialDifferenceSet_iff, ZMod.card 6]; decide, by decide,
    by rw [isNegClosed_iff]; decide⟩

/-- Sharpness counterexample showing that the hypothesis `m < k` in Ma's Prime-Divisor Lemma
cannot be omitted. -/
theorem not_forall_prime_dvd_pdsDiscriminant_of_m_eq_k :
    ¬ (∀ (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H] (D : Finset H) (v k l m p : ℕ),
        D.IsRegularPDS v k l m → 0 < m → k < v - 1 → p.Prime →
          p ∣ v → (p : ℤ) ∣ pdsDiscriminant k l m) := by
  intro hall
  have h2 := hall (ZMod 6) ({1, 3, 5} : Finset (ZMod 6)) 6 3 0 3 2
    isRegularPDS_one_three_five_zmod_six (by omega) (by omega) Nat.prime_two (by decide)
  rw [show pdsDiscriminant 3 0 3 = 9 by decide] at h2; norm_num at h2

/-- Sharpness witness for `k < v - 1`: `(Finset.univ : Finset (ZMod 6)).erase 0` is a regular
`(6, 5, 4, 1)`-PDS with `0 < m < k = v - 1` and discriminant `pdsDiscriminant 5 4 1 = 25`,
which satisfies neither `2 ∣ 25` nor `25 ∣ 36`. -/
theorem isRegularPDS_erase_zero_zmod_six :
    ((Finset.univ : Finset (ZMod 6)).erase 0).IsRegularPDS 6 5 4 1 :=
  ⟨by rw [isPartialDifferenceSet_iff, ZMod.card 6]; decide, by decide,
    by rw [isNegClosed_iff]; decide⟩

/-- Sharpness counterexample showing that the hypothesis `k < v - 1` in Ma's Prime-Divisor Lemma
(and in discriminant divisibility `Δ ∣ v ^ 2`) cannot be omitted. -/
theorem not_forall_prime_dvd_pdsDiscriminant_of_k_eq_sub_one :
    (¬ (∀ (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H] (D : Finset H) (v k l m p : ℕ),
        D.IsRegularPDS v k l m → 0 < m → m < k → p.Prime →
          p ∣ v → (p : ℤ) ∣ pdsDiscriminant k l m)) ∧
      (¬ (∀ (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H] (D : Finset H) (v k l m : ℕ),
        D.IsRegularPDS v k l m → 0 < m → m < k →
          pdsDiscriminant k l m ∣ (v : ℤ) ^ 2)) := by
  constructor
  · intro hall
    have h2 := hall (ZMod 6) ((Finset.univ : Finset (ZMod 6)).erase 0) 6 5 4 1 2
      isRegularPDS_erase_zero_zmod_six (by omega) (by omega) Nat.prime_two (by decide)
    rw [show pdsDiscriminant 5 4 1 = 25 by decide] at h2; norm_num at h2
  · intro hall
    have hdvd := hall (ZMod 6) ((Finset.univ : Finset (ZMod 6)).erase 0) 6 5 4 1
      isRegularPDS_erase_zero_zmod_six (by omega) (by omega)
    rw [show pdsDiscriminant 5 4 1 = 25 by decide] at hdvd; norm_num at hdvd

end Witnesses

end Finset
