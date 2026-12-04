/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm.RealConjugation

import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Artin–Schreier Conjugacy for Order-Two Involutions in `Gal(ℚ̄/ℚ)`

This file proves by the elementary Artin–Schreier real-closure construction that every nontrivial
order-two automorphism `c : Field.absoluteGaloisGroup ℚ` (`c * c = 1`, `c ≠ 1`) equals
`sepComplexConj ι₀` (after restriction to `SeparableClosure ℚ`) for an embedding
`ι₀ : SeparableClosure ℚ →+* ℂ`, and is therefore conjugate in `Field.absoluteGaloisGroup ℚ` to
every archimedean complex conjugation `sepComplexConj ι`.

## Main results

* `exists_sepComplexConj_eq_of_order_two`: realization of any nontrivial involution in
  `Field.absoluteGaloisGroup ℚ` as `sepComplexConj ι₀` for some complex embedding `ι₀`.
* `isConj_sepComplexConj_of_order_two`: conjugacy of every nontrivial involution in
  `Field.absoluteGaloisGroup ℚ` to the lift of `sepComplexConj ι`.

## References

* E. Artin and O. Schreier, *Eine Kennzeichnung der reell abgeschlossenen Körper*, Abh. Math. Sem.
  Univ. Hamburg 5 (1927), 225–231.
* S. Lang, *Algebra*, 3rd ed., GTM 211, Springer (2002), Chapter VI, §9 (Theorem 9.2).
-/

public section

noncomputable section

open IntermediateField TauCeti

namespace PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

section ArtinSchreierRealClosure

private theorem fixedField_mem_iff_of_sq_one {c : Field.absoluteGaloisGroup ℚ}
    (hc_sq : c * c = 1) (x : AlgebraicClosure ℚ) :
    x ∈ IntermediateField.fixedField (Subgroup.zpowers c) ↔ c.toRingEquiv x = x := by
  refine ⟨fun hx ↦ hx ⟨c, Subgroup.mem_zpowers c⟩, fun hcx ⟨g, hg⟩ ↦ ?_⟩
  rcases Subgroup.mem_zpowers_iff.mp hg with ⟨k, rfl⟩
  have hpow : ∀ n : ℕ, c ^ n = 1 ∨ c ^ n = c := by
    intro n
    induction n with
    | zero => exact Or.inl (pow_zero c)
    | succ n ih =>
      rcases ih with h1 | hc
      · right
        rw [pow_succ, h1, one_mul]
      · left
        rw [pow_succ, hc, hc_sq]
  have hzpow : c ^ k = 1 ∨ c ^ k = c := by
    cases k with
    | ofNat n => simpa using hpow n
    | negSucc n =>
      have hinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc_sq
      rw [zpow_negSucc, ← inv_pow, hinv]
      exact hpow (n + 1)
  rcases hzpow with h1 | hc
  · change (c ^ k).toRingEquiv x = x
    rw [h1]
    rfl
  · change (c ^ k).toRingEquiv x = x
    rw [hc]
    exact hcx

private theorem exists_neg_eigenvector_of_order_two {c : Field.absoluteGaloisGroup ℚ}
    (hc_sq : c * c = 1) (hc_ne : c ≠ 1) :
    ∃ β : AlgebraicClosure ℚ, β ≠ 0 ∧ c.toRingEquiv β = -β := by
  have hex : ∃ α : AlgebraicClosure ℚ, c.toRingEquiv α ≠ α := by
    by_contra h
    push Not at h
    exact hc_ne (AlgEquiv.ext (f := (c : Gal(AlgebraicClosure ℚ/ℚ))) (g := 1) h)
  obtain ⟨α, hα⟩ := hex
  refine ⟨α - c.toRingEquiv α, sub_ne_zero.mpr hα.symm, ?_⟩
  have hcc : c.toRingEquiv (c.toRingEquiv α) = α := by
    change (c * c).toRingEquiv α = α
    rw [hc_sq]
    rfl
  rw [map_sub, hcc, neg_sub]

private theorem decomp_of_neg_eigenvector {c : Field.absoluteGaloisGroup ℚ}
    (hc_sq : c * c = 1) {β : AlgebraicClosure ℚ} (hβ0 : β ≠ 0) (hβc : c.toRingEquiv β = -β)
    (x : AlgebraicClosure ℚ) :
    ∃ a b : IntermediateField.fixedField (Subgroup.zpowers c),
      x = (a : AlgebraicClosure ℚ) + (b : AlgebraicClosure ℚ) * β := by
  have hcc : c.toRingEquiv (c.toRingEquiv x) = x := by
    change (c * c).toRingEquiv x = x
    rw [hc_sq]
    rfl
  let aE : AlgebraicClosure ℚ := (2 : AlgebraicClosure ℚ)⁻¹ * (x + c.toRingEquiv x)
  let bE : AlgebraicClosure ℚ := (2 * β)⁻¹ * (x - c.toRingEquiv x)
  have ha : aE ∈ IntermediateField.fixedField (Subgroup.zpowers c) := by
    rw [fixedField_mem_iff_of_sq_one hc_sq]
    dsimp only [aE]
    rw [map_mul, map_inv₀, map_ofNat, map_add, hcc, add_comm]
  have hb : bE ∈ IntermediateField.fixedField (Subgroup.zpowers c) := by
    rw [fixedField_mem_iff_of_sq_one hc_sq]
    dsimp only [bE]
    rw [map_mul, map_inv₀, map_mul, map_ofNat, hβc, map_sub, hcc]
    field_simp [hβ0]
    ring
  refine ⟨⟨aE, ha⟩, ⟨bE, hb⟩, ?_⟩
  change x = aE + bE * β
  dsimp only [aE, bE]
  field_simp [hβ0]
  ring

private theorem decomp_unique_of_neg_eigenvector {c : Field.absoluteGaloisGroup ℚ}
    (hc_sq : c * c = 1) {β : AlgebraicClosure ℚ} (hβ0 : β ≠ 0) (hβc : c.toRingEquiv β = -β)
    {a b : IntermediateField.fixedField (Subgroup.zpowers c)}
    (h : (a : AlgebraicClosure ℚ) + (b : AlgebraicClosure ℚ) * β = 0) :
    a = 0 ∧ b = 0 := by
  have ha : c.toRingEquiv (a : AlgebraicClosure ℚ) = (a : AlgebraicClosure ℚ) :=
    (fixedField_mem_iff_of_sq_one hc_sq a.1).mp a.2
  have hb : c.toRingEquiv (b : AlgebraicClosure ℚ) = (b : AlgebraicClosure ℚ) :=
    (fixedField_mem_iff_of_sq_one hc_sq b.1).mp b.2
  have hc0 := congrArg c.toRingEquiv h
  rw [map_add, map_mul, ha, hb, hβc, map_zero, mul_neg] at hc0
  have h2a : (2 : AlgebraicClosure ℚ) * (a : AlgebraicClosure ℚ) = 0 := by
    linear_combination h + hc0
  have ha0 : (a : AlgebraicClosure ℚ) = 0 :=
    (mul_eq_zero.mp h2a).resolve_left two_ne_zero
  have hbβ : (b : AlgebraicClosure ℚ) * β = 0 := by
    linear_combination h - ha0
  have hb0 : (b : AlgebraicClosure ℚ) = 0 :=
    (mul_eq_zero.mp hbβ).resolve_right hβ0
  exact ⟨Subtype.ext ha0, Subtype.ext hb0⟩

private theorem exists_sqrt_neg_one_neg_fixed {c : Field.absoluteGaloisGroup ℚ}
    (hc_sq : c * c = 1) (hc_ne : c ≠ 1) :
    ∃ I : AlgebraicClosure ℚ, I ^ 2 = -1 ∧ c.toRingEquiv I = -I := by
  obtain ⟨β, hβ0, hβc⟩ := exists_neg_eigenvector_of_order_two hc_sq hc_ne
  obtain ⟨I, hI⟩ := IsAlgClosed.isSquare (-1 : AlgebraicClosure ℚ)
  have hI2 : I ^ 2 = -1 := by rw [sq, ← hI]
  have hInot : c.toRingEquiv I ≠ I := by
    intro hci
    let R := IntermediateField.fixedField (Subgroup.zpowers c)
    have hd_mem : β ^ 2 ∈ R :=
      (fixedField_mem_iff_of_sq_one hc_sq (β ^ 2)).mpr (by rw [map_pow, hβc, neg_sq])
    obtain ⟨u, hu⟩ := IsAlgClosed.isSquare β
    obtain ⟨a, b, hab⟩ := decomp_of_neg_eigenvector hc_sq hβ0 hβc u
    have heq : ((a : AlgebraicClosure ℚ) ^ 2 + (b : AlgebraicClosure ℚ) ^ 2 * β ^ 2) +
        (2 * (a : AlgebraicClosure ℚ) * (b : AlgebraicClosure ℚ) - 1) * β = 0 := by
      have hsq : ((a : AlgebraicClosure ℚ) + (b : AlgebraicClosure ℚ) * β) *
          ((a : AlgebraicClosure ℚ) + (b : AlgebraicClosure ℚ) * β) = β := by
        rw [← hab, ← hu]
      linear_combination hsq
    let x1 : R := a ^ 2 + b ^ 2 * ⟨β ^ 2, hd_mem⟩
    let x2 : R := 2 * a * b - 1
    have huniq := decomp_unique_of_neg_eigenvector hc_sq hβ0 hβc (a := x1) (b := x2) (by
      dsimp only [x1, x2]
      push_cast
      exact heq)
    have hx1 : (a : AlgebraicClosure ℚ) ^ 2 + (b : AlgebraicClosure ℚ) ^ 2 * β ^ 2 = 0 :=
      congrArg Subtype.val huniq.1
    have hx2 : 2 * (a : AlgebraicClosure ℚ) * (b : AlgebraicClosure ℚ) - 1 = 0 :=
      congrArg Subtype.val huniq.2
    have hb0 : (b : AlgebraicClosure ℚ) ≠ 0 := by
      intro hb0
      rw [hb0, mul_zero, zero_sub] at hx2
      exact neg_ne_zero.mpr one_ne_zero hx2
    let r : AlgebraicClosure ℚ := I * ((a : AlgebraicClosure ℚ) * (b : AlgebraicClosure ℚ)⁻¹)
    have hr_mem : r ∈ R := by
      rw [fixedField_mem_iff_of_sq_one hc_sq]
      dsimp only [r]
      rw [map_mul, map_mul, map_inv₀, hci,
        (fixedField_mem_iff_of_sq_one hc_sq a.1).mp a.2,
        (fixedField_mem_iff_of_sq_one hc_sq b.1).mp b.2]
    have hprod : (β - r) * (β + r) = 0 := by
      have hr2 : r ^ 2 = β ^ 2 := by
        dsimp only [r]
        have hb2 : (b : AlgebraicClosure ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hb0
        have hβ2 : β ^ 2 = -((a : AlgebraicClosure ℚ) ^ 2) / (b : AlgebraicClosure ℚ) ^ 2 := by
          field_simp [hb2]
          linear_combination hx1
        rw [mul_pow, hI2, hβ2]
        field_simp [hb0]
      linear_combination -hr2
    have hβ_mem : β ∈ R := by
      rcases mul_eq_zero.mp hprod with h1 | h2
      · rw [sub_eq_zero.mp h1]
        exact hr_mem
      · rw [eq_neg_of_add_eq_zero_left h2]
        exact R.neg_mem hr_mem
    have hβ_fix : c.toRingEquiv β = β := (fixedField_mem_iff_of_sq_one hc_sq β).mp hβ_mem
    have h2β : (2 : AlgebraicClosure ℚ) * β = 0 := by
      linear_combination hβc - hβ_fix
    exact hβ0 ((mul_eq_zero.mp h2β).resolve_left two_ne_zero)
  have hfac : (c.toRingEquiv I - I) * (c.toRingEquiv I + I) = 0 := by
    have hci2 : (c.toRingEquiv I) ^ 2 = -1 := by rw [← map_pow, hI2, map_neg, map_one]
    linear_combination hci2 - hI2
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact absurd (sub_eq_zero.mp h1) hInot
  · exact ⟨I, hI2, eq_neg_of_add_eq_zero_left h2⟩

/-- **Artin–Schreier Realization**: every nontrivial order-two automorphism
`c : Field.absoluteGaloisGroup ℚ` equals `sepComplexConj ι₀` (after restriction to
`SeparableClosure ℚ`) for some complex embedding `ι₀ : SeparableClosure ℚ →+* ℂ`. -/
theorem exists_sepComplexConj_eq_of_order_two (c : Field.absoluteGaloisGroup ℚ)
    (hc_sq : c * c = 1) (hc_ne : c ≠ 1) :
    ∃ ι₀ : SeparableClosure ℚ →+* ℂ,
      sepComplexConj ι₀ = TauCeti.absoluteGaloisGroupRestrictEquiv ℚ c := by
  let E := AlgebraicClosure ℚ
  let R := IntermediateField.fixedField (Subgroup.zpowers c)
  obtain ⟨I, hI2, hIc⟩ := exists_sqrt_neg_one_neg_fixed hc_sq hc_ne
  have hI0 : I ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : 2 ≠ 0)] at hI2
    exact one_ne_zero (neg_eq_zero.mp hI2.symm)
  have hInotR : I ∉ R := fun hI_mem ↦ by
    have hfix := (fixedField_mem_iff_of_sq_one hc_sq I).mp hI_mem
    have h2I : (2 : E) * I = 0 := by linear_combination hIc - hfix
    exact hI0 ((mul_eq_zero.mp h2I).resolve_left two_ne_zero)
  -- Positive cone `P := {x : R | ∃ u : R, x = u ^ 2}` and order `leR x y ↔ y - x ∈ P`.
  let posR : R → Prop := fun x ↦ ∃ u : R, x = u ^ 2
  let leR : R → R → Prop := fun x y ↦ posR (y - x)
  have hpos_add : ∀ {x y : R}, posR x → posR y → posR (x + y) := by
    rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
    obtain ⟨z, hz⟩ := IsAlgClosed.isSquare ((a : E) + (b : E) * I)
    obtain ⟨u, v, huv⟩ := decomp_of_neg_eigenvector hc_sq hI0 hIc z
    refine ⟨u ^ 2 + v ^ 2, Subtype.ext ?_⟩
    have ha : c.toRingEquiv (a : E) = (a : E) := (fixedField_mem_iff_of_sq_one hc_sq a.1).mp a.2
    have hb : c.toRingEquiv (b : E) = (b : E) := (fixedField_mem_iff_of_sq_one hc_sq b.1).mp b.2
    have hu : c.toRingEquiv (u : E) = (u : E) := (fixedField_mem_iff_of_sq_one hc_sq u.1).mp u.2
    have hv : c.toRingEquiv (v : E) = (v : E) := (fixedField_mem_iff_of_sq_one hc_sq v.1).mp v.2
    have hcz : c.toRingEquiv z = (u : E) - (v : E) * I := by
      rw [huv, map_add, map_mul, hu, hv, hIc, mul_neg, sub_eq_add_neg]
    have hcz2 : (a : E) - (b : E) * I = c.toRingEquiv z * c.toRingEquiv z := by
      have h1 := congrArg c.toRingEquiv hz
      rw [map_add, map_mul, ha, hb, hIc, mul_neg, ← sub_eq_add_neg, map_mul] at h1
      exact h1
    have hnorm : ((a : E) + (b : E) * I) * ((a : E) - (b : E) * I) = (z * c.toRingEquiv z) ^ 2 := by
      rw [hz, hcz2]
      ring
    have hzc : z * c.toRingEquiv z = (u : E) ^ 2 + (v : E) ^ 2 := by
      rw [hcz, huv]
      linear_combination -(v : E) ^ 2 * hI2
    change (a : E) ^ 2 + (b : E) ^ 2 = ((u : E) ^ 2 + (v : E) ^ 2) ^ 2
    rw [← hzc, ← hnorm]
    linear_combination (b : E) ^ 2 * hI2
  have hpos_neg_zero : ∀ {x : R}, posR x → posR (-x) → x = 0 := by
    rintro x ⟨a, ha⟩ ⟨b, hb⟩
    by_cases hb0 : b = 0
    · rw [hb0, zero_pow (by omega : 2 ≠ 0)] at hb
      exact neg_eq_zero.mp hb
    · exfalso
      have hsq : ((a / b : R) : E) ^ 2 = -1 := by
        have hsum : a ^ 2 + b ^ 2 = 0 := by linear_combination -ha - hb
        have h1 : (a / b) ^ 2 = -1 := by
          field_simp [hb0]
          linear_combination hsum
        exact_mod_cast h1
      have hfac : (I - ((a / b : R) : E)) * (I + ((a / b : R) : E)) = 0 := by
        linear_combination hI2 - hsq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · rw [sub_eq_zero.mp h1] at hInotR
        exact hInotR (a / b).2
      · rw [eq_neg_of_add_eq_zero_left h2] at hInotR
        exact hInotR (R.neg_mem (a / b).2)
  have hpos_total : ∀ x : R, posR x ∨ posR (-x) := fun x ↦ by
    obtain ⟨z, hz⟩ := IsAlgClosed.isSquare (x : E)
    obtain ⟨u, v, huv⟩ := decomp_of_neg_eigenvector hc_sq hI0 hIc z
    have heq : ((u : E) ^ 2 - (v : E) ^ 2 - (x : E)) + (2 * (u : E) * (v : E)) * I = 0 := by
      have h1 : ((u : E) + (v : E) * I) * ((u : E) + (v : E) * I) = (x : E) := by
        rw [← huv, ← hz]
      linear_combination h1 - (v : E) ^ 2 * hI2
    have huniq := decomp_unique_of_neg_eigenvector hc_sq hI0 hIc
      (a := u ^ 2 - v ^ 2 - x) (b := 2 * u * v) (by
      push_cast
      exact heq)
    have h2uv : (2 : R) * u * v = 0 := huniq.2
    rcases mul_eq_zero.mp h2uv with h2u | hv0
    · have hu0 : u = 0 := (mul_eq_zero.mp h2u).resolve_left two_ne_zero
      right
      refine ⟨v, ?_⟩
      have hx : u ^ 2 - v ^ 2 - x = 0 := huniq.1
      rw [hu0, zero_pow (by omega : 2 ≠ 0)] at hx
      linear_combination hx
    · left
      refine ⟨u, ?_⟩
      have hx : u ^ 2 - v ^ 2 - x = 0 := huniq.1
      rw [hv0, zero_pow (by omega : 2 ≠ 0)] at hx
      linear_combination -hx
  have hpos_mul : ∀ {x y : R}, posR x → posR y → posR (x * y) := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, by ring⟩
  have hle_zero_iff : ∀ {x : R}, leR 0 x ↔ posR x := fun {x} ↦ by simp [leR]
  have hle_refl : ∀ x : R, leR x x := fun x ↦ ⟨0, by simp⟩
  have hle_trans : ∀ {x y z : R}, leR x y → leR y z → leR x z := fun {x y z} hxy hyz ↦ by
    have h := hpos_add hxy hyz
    rwa [show (y - x) + (z - y) = z - x by ring] at h
  have hle_antisymm : ∀ {x y : R}, leR x y → leR y x → x = y := fun {x y} hxy hyx ↦ by
    have h0 := hpos_neg_zero hxy (by rwa [neg_sub])
    exact (sub_eq_zero.mp h0).symm
  have hle_total : ∀ x y : R, leR x y ∨ leR y x := fun x y ↦ by
    rcases hpos_total (y - x) with h | h
    · exact Or.inl h
    · exact Or.inr (by rwa [neg_sub] at h)
  have hle_add : ∀ {x₁ y₁ x₂ y₂ : R}, leR x₁ y₁ → leR x₂ y₂ → leR (x₁ + x₂) (y₁ + y₂) :=
    fun {x₁ y₁ x₂ y₂} h1 h2 ↦ by
      have h := hpos_add h1 h2
      rwa [show (y₁ - x₁) + (y₂ - x₂) = (y₁ + y₂) - (x₁ + x₂) by ring] at h
  have hle_mul_nonneg : ∀ {x₁ y₁ x₂ y₂ : R},
      leR 0 x₁ → leR 0 x₂ → leR x₁ y₁ → leR x₂ y₂ → leR (x₁ * x₂) (y₁ * y₂) :=
    fun {x₁ y₁ x₂ y₂} hx1 hx2 h1 h2 ↦ by
      have hy2 : posR y₂ := by
        have h := hpos_add hx2 h2
        rwa [sub_zero, add_sub_cancel] at h
      have hp1 : posR ((y₁ - x₁) * y₂) := hpos_mul h1 hy2
      have hp2 : posR (x₁ * (y₂ - x₂)) := hpos_mul (hle_zero_iff.mp hx1) h2
      have h := hpos_add hp1 hp2
      rwa [show (y₁ - x₁) * y₂ + x₁ * (y₂ - x₂) = y₁ * y₂ - x₁ * x₂ by ring] at h
  have hpos_nat : ∀ n : ℕ, posR (n : R) := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      rw [Nat.cast_succ]
      exact hpos_add ih ⟨1, by ring⟩
  have hpos_rat : ∀ q : ℚ, 0 ≤ q → posR (q : R) := fun q hq ↦ by
    have hq_eq : (q : R) = ((q.num.natAbs : R) * (q.den : R)) * ((q.den : R)⁻¹) ^ 2 := by
      have hden0 : (q.den : R) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
      rw [Rat.cast_def]
      have hnumZ : q.num = (q.num.natAbs : ℤ) := (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)).symm
      have hnumR : (q.num : R) = (q.num.natAbs : R) := by
        conv_lhs => rw [hnumZ]
        rw [Int.cast_natCast]
      rw [hnumR]
      field_simp [hden0]
    rw [hq_eq]
    exact hpos_mul (hpos_mul (hpos_nat q.num.natAbs) (hpos_nat q.den)) ⟨(q.den : R)⁻¹, rfl⟩
  have hle_rat_iff : ∀ q₁ q₂ : ℚ, leR (q₁ : R) (q₂ : R) ↔ q₁ ≤ q₂ := fun q₁ q₂ ↦ by
    refine ⟨fun hle ↦ ?_, fun hq ↦ ?_⟩
    · by_contra hlt
      push Not at hlt
      have hge : leR (q₂ : R) (q₁ : R) := by
        change posR ((q₁ : R) - (q₂ : R))
        rw [← Rat.cast_sub]
        exact hpos_rat (q₁ - q₂) (sub_nonneg.mpr hlt.le)
      have heq : (q₁ : R) = (q₂ : R) := hle_antisymm hle hge
      exact ne_of_gt hlt (Rat.cast_injective heq)
    · change posR ((q₂ : R) - (q₁ : R))
      rw [← Rat.cast_sub]
      exact hpos_rat (q₂ - q₁) (sub_nonneg.mpr hq)
  -- Archimedean bound on `R` via minimal polynomials over `ℚ`.
  have harch : ∀ x : R, ∃ N : ℕ, leR (-(N : R)) x ∧ leR x (N : R) := fun x ↦ by
    have hbound_pos : ∀ y : R, leR 0 y → ∃ N : ℕ, leR y (N : R) := fun y hy0 ↦ by
      have hint : IsIntegral ℚ (y : E) := Algebra.IsIntegral.isIntegral (y : E)
      let P : Polynomial ℚ := minpoly ℚ (y : E)
      have hmon : P.Monic := minpoly.monic hint
      have hdeg_pos : 0 < P.natDegree := minpoly.natDegree_pos hint
      have haeval : Polynomial.aeval y P = 0 := by
        apply R.val.injective
        change R.val (Polynomial.aeval y P) = R.val 0
        rw [← Polynomial.aeval_algHom_apply R.val y P, map_zero]
        exact minpoly.aeval ℚ (y : E)
      let M : ℚ := 1 + ∑ k ∈ Finset.range P.natDegree, |P.coeff k|
      refine ⟨⌈M⌉₊, ?_⟩
      have hM_le_N : leR (M : R) ((⌈M⌉₊ : ℕ) : R) := by
        rw [show ((⌈M⌉₊ : ℕ) : R) = (((⌈M⌉₊ : ℕ) : ℚ) : R) by simp]
        exact (hle_rat_iff M ⌈M⌉₊).mpr (Nat.le_ceil M)
      rcases hle_total y (M : R) with hle | hge
      · exact hle_trans hle hM_le_N
      · exfalso
        have h1_le_M : (1 : ℚ) ≤ M := by
          dsimp only [M]
          have hsum0 : 0 ≤ ∑ k ∈ Finset.range P.natDegree, |P.coeff k| :=
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          linarith
        have h1_le_y : leR 1 y :=
          hle_trans (by simpa using (hle_rat_iff 1 M).mpr h1_le_M) hge
        have hy_pow_le : ∀ k : ℕ, k ≤ P.natDegree - 1 → leR (y ^ k) (y ^ (P.natDegree - 1)) := by
          intro k hk
          have hdiff : P.natDegree - 1 = k + (P.natDegree - 1 - k) := by omega
          have hpk : leR 0 (y ^ k) := by
            clear hk hdiff
            induction k with
            | zero => exact ⟨1, by simp⟩
            | succ k ih =>
              rw [pow_succ]
              exact hle_zero_iff.mpr (hpos_mul (hle_zero_iff.mp ih) (hle_zero_iff.mp hy0))
          have hp1 : ∀ m : ℕ, leR 1 (y ^ m) := by
            intro m
            induction m with
            | zero =>
              rw [pow_zero]
              exact hle_refl 1
            | succ m ih =>
              rw [pow_succ, ← mul_one (1 : R)]
              exact hle_mul_nonneg ⟨1, by simp⟩ ⟨1, by simp⟩ ih h1_le_y
          rw [hdiff, pow_add]
          simpa using hle_mul_nonneg hpk ⟨1, by simp⟩ (hle_refl (y ^ k)) (hp1 (P.natDegree - 1 - k))
        have hyd : y ^ P.natDegree =
            -(∑ k ∈ Finset.range P.natDegree, (P.coeff k : R) * y ^ k) := by
          have hsum : Polynomial.aeval y P =
              ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k : R) * y ^ k := by
            rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [eq_ratCast]
          rw [Finset.sum_range_succ, hmon.coeff_natDegree, Rat.cast_one, one_mul] at hsum
          rw [haeval] at hsum
          exact eq_neg_of_add_eq_zero_right hsum.symm
        have hterm_le : ∀ k ∈ Finset.range P.natDegree,
            leR (-((P.coeff k : R) * y ^ k)) (((|P.coeff k| : ℚ) : R) * y ^ (P.natDegree - 1)) := by
          intro k hk
          have hk_le : k ≤ P.natDegree - 1 := by
            have := Finset.mem_range.mp hk
            omega
          have hck : leR (-(P.coeff k : R)) ((|P.coeff k| : ℚ) : R) := by
            rw [← Rat.cast_neg]
            exact (hle_rat_iff (-P.coeff k) |P.coeff k|).mpr (neg_le_abs _)
          have hpy : leR 0 (y ^ k) := by
            clear hk hk_le hck
            induction k with
            | zero => exact ⟨1, by simp⟩
            | succ k ih =>
              rw [pow_succ]
              exact hle_zero_iff.mpr (hpos_mul (hle_zero_iff.mp ih) (hle_zero_iff.mp hy0))
          have h1 : leR (-((P.coeff k : R) * y ^ k)) (((|P.coeff k| : ℚ) : R) * y ^ k) := by
            rw [← neg_mul]
            have hp : posR ((((|P.coeff k| : ℚ) : R) - (-(P.coeff k : R))) * y ^ k) :=
              hpos_mul hck (hle_zero_iff.mp hpy)
            rwa [show (((|P.coeff k| : ℚ) : R) - (-(P.coeff k : R))) * y ^ k =
              ((|P.coeff k| : ℚ) : R) * y ^ k - (-(P.coeff k : R)) * y ^ k by ring] at hp
          have h2 : leR (((|P.coeff k| : ℚ) : R) * y ^ k)
              (((|P.coeff k| : ℚ) : R) * y ^ (P.natDegree - 1)) :=
            hle_mul_nonneg (by simpa using (hle_rat_iff 0 |P.coeff k|).mpr (abs_nonneg _)) hpy
              (hle_refl _) (hy_pow_le k hk_le)
          exact hle_trans h1 h2
        have hsum_le : ∀ (s : Finset ℕ) (f g : ℕ → R),
            (∀ k ∈ s, leR (f k) (g k)) → leR (∑ k ∈ s, f k) (∑ k ∈ s, g k) := by
          intro s f g hfg
          classical
          induction s using Finset.induction_on with
          | empty => simpa using hle_refl 0
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact hle_add (hfg a (Finset.mem_insert_self a s))
              (ih fun k hk ↦ hfg k (Finset.mem_insert_of_mem hk))
        have hbd : leR (y ^ P.natDegree)
            ((∑ k ∈ Finset.range P.natDegree, ((|P.coeff k| : ℚ) : R)) *
              y ^ (P.natDegree - 1)) := by
          rw [hyd, ← Finset.sum_neg_distrib, Finset.sum_mul]
          exact hsum_le _ _ _ hterm_le
        have hy_pos : y ≠ 0 := fun h0 ↦ by
          rw [h0] at h1_le_y
          have h10 := hpos_neg_zero (show posR (1 : R) from ⟨1, by ring⟩)
            (by simpa [leR] using h1_le_y)
          exact one_ne_zero h10
        have hyd_split : y ^ P.natDegree = y * y ^ (P.natDegree - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hdeg_pos]
        have hinv_pow : posR ((y ^ (P.natDegree - 1))⁻¹) := by
          have hp : posR (y ^ (P.natDegree - 1)) := by
            have h0 : leR 0 (y ^ (P.natDegree - 1)) := by
              have h := hy_pow_le 0 (Nat.zero_le _)
              rw [pow_zero] at h
              exact hle_trans ⟨1, by simp⟩ h
            simpa [leR] using h0
          rcases hp with ⟨u, hu⟩
          exact ⟨u⁻¹, by rw [hu, inv_pow]⟩
        have hy_le_sum : leR y (∑ k ∈ Finset.range P.natDegree, ((|P.coeff k| : ℚ) : R)) := by
          rw [hyd_split] at hbd
          have hmul := hpos_mul hbd hinv_pow
          have hne : y ^ (P.natDegree - 1) ≠ 0 := pow_ne_zero _ hy_pos
          have heq : ((∑ k ∈ Finset.range P.natDegree, ((|P.coeff k| : ℚ) : R)) *
              y ^ (P.natDegree - 1) -
              y * y ^ (P.natDegree - 1)) * (y ^ (P.natDegree - 1))⁻¹ =
              (∑ k ∈ Finset.range P.natDegree, ((|P.coeff k| : ℚ) : R)) - y := by
            field_simp [hne]
          rwa [heq] at hmul
        have hM_le_sum : leR (M : R) ((∑ k ∈ Finset.range P.natDegree, |P.coeff k| : ℚ) : R) := by
          have h1 := hle_trans hge hy_le_sum
          simpa [Rat.cast_sum] using h1
        have hcontra := (hle_rat_iff M (∑ k ∈ Finset.range P.natDegree, |P.coeff k|)).mp hM_le_sum
        dsimp only [M] at hcontra
        linarith
    rcases hpos_total x with hx | hnx
    · obtain ⟨N, hN⟩ := hbound_pos x (by simpa [leR] using hx)
      refine ⟨N, ?_, hN⟩
      have h := hpos_add (hpos_nat N) hx
      simpa [leR, sub_neg_eq_add, add_comm] using h
    · obtain ⟨N, hN⟩ := hbound_pos (-x) (by simpa [leR] using hnx)
      refine ⟨N, ?_, ?_⟩
      · change posR (x - (-(N : R)))
        rwa [show x - (-(N : R)) = (N : R) - (-x) by ring]
      · have h := hpos_add (hpos_nat N) hnx
        simpa [leR, sub_eq_add_neg] using h
  -- Dedekind cut homomorphism `φ : R →+* ℝ`.
  let cutSet : R → Set ℝ := fun x ↦ {r : ℝ | ∃ q : ℚ, (q : ℝ) = r ∧ leR (q : R) x}
  let φFun : R → ℝ := fun x ↦ sSup (cutSet x)
  have hcut_ne : ∀ x : R, (cutSet x).Nonempty := fun x ↦ by
    obtain ⟨N, hN, _⟩ := harch x
    exact ⟨((-(N : ℚ) : ℚ) : ℝ), -(N : ℚ), rfl, by simpa using hN⟩
  have hcut_bdd : ∀ x : R, BddAbove (cutSet x) := fun x ↦ by
    obtain ⟨N, _, hN⟩ := harch x
    refine ⟨(N : ℝ), ?_⟩
    rintro _ ⟨q, rfl, hqx⟩
    have hqN : q ≤ (N : ℚ) := (hle_rat_iff q N).mp (hle_trans hqx (by simpa using hN))
    exact_mod_cast hqN
  have hle_φ : ∀ (x : R) (q : ℚ), leR (q : R) x → (q : ℝ) ≤ φFun x := fun x q hqx ↦
    le_csSup (hcut_bdd x) ⟨q, rfl, hqx⟩
  have hφ_le : ∀ (x : R) (q : ℚ), leR x (q : R) → φFun x ≤ (q : ℝ) := fun x q hxq ↦
    csSup_le (hcut_ne x) (by
      rintro _ ⟨r, rfl, hrx⟩
      exact_mod_cast (hle_rat_iff r q).mp (hle_trans hrx hxq))
  have hlt_φ_imp : ∀ (x : R) (q : ℚ), (q : ℝ) < φFun x → leR (q : R) x := fun x q hlt ↦ by
    obtain ⟨_, ⟨r, rfl, hrx⟩, hqr⟩ := (lt_csSup_iff (hcut_bdd x) (hcut_ne x)).mp hlt
    exact hle_trans ((hle_rat_iff q r).mpr (by exact_mod_cast hqr.le)) hrx
  have hφ_lt_imp : ∀ (x : R) (q : ℚ), φFun x < (q : ℝ) → leR x (q : R) := fun x q hlt ↦ by
    rcases hle_total x (q : R) with h | h
    · exact h
    · exfalso
      linarith [hle_φ x q h]
  have hφ_add : ∀ x y : R, φFun (x + y) = φFun x + φFun y := fun x y ↦ by
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨r₁, hr₁_gt, hr₁_lt⟩ := exists_rat_btwn (show φFun x < φFun x + ε / 2 by linarith)
      obtain ⟨r₂, hr₂_gt, hr₂_lt⟩ := exists_rat_btwn (show φFun y < φFun y + ε / 2 by linarith)
      have hxy : leR (x + y) ((r₁ + r₂ : ℚ) : R) := by
        rw [Rat.cast_add]
        exact hle_add (hφ_lt_imp x r₁ hr₁_gt) (hφ_lt_imp y r₂ hr₂_gt)
      have hle := hφ_le (x + y) (r₁ + r₂) hxy
      rw [Rat.cast_add] at hle
      linarith
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (show φFun x - ε / 2 < φFun x by linarith)
      obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (show φFun y - ε / 2 < φFun y by linarith)
      have hxy : leR ((q₁ + q₂ : ℚ) : R) (x + y) := by
        rw [Rat.cast_add]
        exact hle_add (hlt_φ_imp x q₁ hq₁_lt) (hlt_φ_imp y q₂ hq₂_lt)
      have hle := hle_φ (x + y) (q₁ + q₂) hxy
      rw [Rat.cast_add] at hle
      linarith
  have hφ_zero : φFun 0 = 0 :=
    le_antisymm (by simpa using hφ_le 0 0 (by simpa using hle_refl 0))
      (by simpa using hle_φ 0 0 (by simpa using hle_refl 0))
  have hφ_one : φFun 1 = 1 :=
    le_antisymm (by simpa using hφ_le 1 1 (by simpa using hle_refl 1))
      (by simpa using hle_φ 1 1 (by simpa using hle_refl 1))
  have hφ_neg : ∀ x : R, φFun (-x) = -φFun x := fun x ↦ by
    have h := hφ_add (-x) x
    rw [neg_add_cancel, hφ_zero] at h
    linarith
  have hφ_mul_nonneg : ∀ {x y : R}, leR 0 x → leR 0 y → φFun (x * y) = φFun x * φFun y :=
    fun {x y} hx0 hy0 ↦ by
      have hφx0 : 0 ≤ φFun x := by simpa using hle_φ x 0 (by simpa using hx0)
      have hφy0 : 0 ≤ φFun y := by simpa using hle_φ y 0 (by simpa using hy0)
      apply le_antisymm
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let B : ℝ := φFun x + φFun y + 1
        have hB : 0 < B := by dsimp only [B]; linarith
        let δ : ℝ := min 1 (ε / (2 * B))
        have hδ : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
        obtain ⟨r₁, hr₁_gt, hr₁_lt⟩ := exists_rat_btwn (show φFun x < φFun x + δ by linarith)
        obtain ⟨r₂, hr₂_gt, hr₂_lt⟩ := exists_rat_btwn (show φFun y < φFun y + δ by linarith)
        have hxy : leR (x * y) ((r₁ * r₂ : ℚ) : R) := by
          rw [Rat.cast_mul]
          exact hle_mul_nonneg hx0 hy0 (hφ_lt_imp x r₁ hr₁_gt) (hφ_lt_imp y r₂ hr₂_gt)
        have hle := hφ_le (x * y) (r₁ * r₂) hxy
        rw [Rat.cast_mul] at hle
        have hprod_lt : (r₁ : ℝ) * (r₂ : ℝ) < (φFun x + δ) * (φFun y + δ) :=
          mul_lt_mul'' hr₁_lt hr₂_lt (by linarith) (by linarith)
        have hδ1 : δ ≤ 1 := min_le_left _ _
        have hδ2 : δ * B ≤ ε / 2 := by
          have := min_le_right 1 (ε / (2 * B))
          have hmul := mul_le_mul_of_nonneg_right this hB.le
          have hcalc : ε / (2 * B) * B = ε / 2 := by field_simp [hB.ne']
          linarith
        have hδ_sq : δ * δ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ1 hδ.le
        have hdiff : (φFun x + δ) * (φFun y + δ) - φFun x * φFun y ≤ δ * B := by
          dsimp only [B]
          nlinarith
        linarith [hdiff]
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        by_cases hφx_pos : φFun x = 0
        · rw [hφx_pos, zero_mul]
          have h0xy : leR 0 (x * y) :=
            hle_zero_iff.mpr (hpos_mul (hle_zero_iff.mp hx0) (hle_zero_iff.mp hy0))
          have := hle_φ (x * y) 0 (by simpa using h0xy)
          simp only [Rat.cast_zero] at this
          linarith
        · by_cases hφy_pos : φFun y = 0
          · rw [hφy_pos, mul_zero]
            have h0xy : leR 0 (x * y) :=
              hle_zero_iff.mpr (hpos_mul (hle_zero_iff.mp hx0) (hle_zero_iff.mp hy0))
            have := hle_φ (x * y) 0 (by simpa using h0xy)
            simp only [Rat.cast_zero] at this
            linarith
          · have hxpos : 0 < φFun x := lt_of_le_of_ne hφx0 (Ne.symm hφx_pos)
            have hypos : 0 < φFun y := lt_of_le_of_ne hφy0 (Ne.symm hφy_pos)
            let B : ℝ := φFun x + φFun y
            have hB : 0 < B := by dsimp only [B]; linarith
            let δ : ℝ := min (min (φFun x / 2) (φFun y / 2)) (ε / (2 * B))
            have hδ : 0 < δ :=
              lt_min (lt_min (half_pos hxpos) (half_pos hypos)) (div_pos hε (by linarith))
            obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (show φFun x - δ < φFun x by linarith)
            obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (show φFun y - δ < φFun y by linarith)
            have hq₁0 : (0 : ℚ) ≤ q₁ := by
              have h1 : δ ≤ φFun x / 2 := (min_le_left _ _).trans (min_le_left _ _)
              exact_mod_cast (show (0 : ℝ) ≤ (q₁ : ℝ) by linarith)
            have hq₂0 : (0 : ℚ) ≤ q₂ := by
              have h2 : δ ≤ φFun y / 2 := (min_le_left _ _).trans (min_le_right _ _)
              exact_mod_cast (show (0 : ℝ) ≤ (q₂ : ℝ) by linarith)
            have hxy : leR ((q₁ * q₂ : ℚ) : R) (x * y) := by
              rw [Rat.cast_mul]
              exact hle_mul_nonneg (by simpa using (hle_rat_iff 0 q₁).mpr hq₁0)
                (by simpa using (hle_rat_iff 0 q₂).mpr hq₂0)
                (hlt_φ_imp x q₁ hq₁_lt) (hlt_φ_imp y q₂ hq₂_lt)
            have hle := hle_φ (x * y) (q₁ * q₂) hxy
            rw [Rat.cast_mul] at hle
            have hδ2 : δ * B ≤ ε / 2 := by
              have := min_le_right (min (φFun x / 2) (φFun y / 2)) (ε / (2 * B))
              have hmul := mul_le_mul_of_nonneg_right this hB.le
              have hcalc : ε / (2 * B) * B = ε / 2 := by field_simp [hB.ne']
              linarith
            have hprod_gt : (φFun x - δ) * (φFun y - δ) < (q₁ : ℝ) * (q₂ : ℝ) :=
              mul_lt_mul'' hq₁_gt hq₂_gt
                (by
                  have h1 : δ ≤ φFun x / 2 :=
                    (min_le_left (min (φFun x / 2) (φFun y / 2)) (ε / (2 * B))).trans
                      (min_le_left (φFun x / 2) (φFun y / 2))
                  linarith)
                (by
                  have h2 : δ ≤ φFun y / 2 :=
                    (min_le_left (min (φFun x / 2) (φFun y / 2)) (ε / (2 * B))).trans
                      (min_le_right (φFun x / 2) (φFun y / 2))
                  linarith)
            have hdiff : φFun x * φFun y - (φFun x - δ) * (φFun y - δ) ≤ δ * B := by
              dsimp only [B]
              nlinarith
            linarith
  have hφ_mul : ∀ x y : R, φFun (x * y) = φFun x * φFun y := fun x y ↦ by
    rcases hle_total 0 x with hx | hx
    · rcases hle_total 0 y with hy | hy
      · exact hφ_mul_nonneg hx hy
      · have hny : leR 0 (-y) := by simpa [leR] using hy
        have h := hφ_mul_nonneg hx hny
        rw [mul_neg, hφ_neg, hφ_neg] at h
        linarith
    · rcases hle_total 0 y with hy | hy
      · have hnx : leR 0 (-x) := by simpa [leR] using hx
        have h := hφ_mul_nonneg hnx hy
        rw [neg_mul, hφ_neg, hφ_neg] at h
        linarith
      · have hnx : leR 0 (-x) := by simpa [leR] using hx
        have hny : leR 0 (-y) := by simpa [leR] using hy
        have h := hφ_mul_nonneg hnx hny
        rw [neg_mul_neg, hφ_neg, hφ_neg, neg_mul_neg] at h
        exact h
  -- Extend `φFun : R →+* ℝ` to `ιBar : E →+* ℂ` sending `a + b * I ↦ φ(a) + φ(b) * Complex.I`.
  let reR : E → R := fun x ↦ (decomp_of_neg_eigenvector hc_sq hI0 hIc x).choose
  let imR : E → R := fun x ↦ (decomp_of_neg_eigenvector hc_sq hI0 hIc x).choose_spec.choose
  have hdecomp : ∀ x : E, x = (reR x : E) + (imR x : E) * I :=
    fun x ↦ (decomp_of_neg_eigenvector hc_sq hI0 hIc x).choose_spec.choose_spec
  have hre_im_eq : ∀ {x : E} {a b : R},
      x = (a : E) + (b : E) * I → reR x = a ∧ imR x = b := fun {x a b} h ↦ by
    have h0 : ((reR x - a : R) : E) + ((imR x - b : R) : E) * I = 0 := by
      have h1 := hdecomp x
      push_cast
      linear_combination h - h1
    have hu := decomp_unique_of_neg_eigenvector hc_sq hI0 hIc h0
    exact ⟨sub_eq_zero.mp hu.1, sub_eq_zero.mp hu.2⟩
  let ιBar : E →+* ℂ :=
    { toFun := fun x ↦ Complex.ofReal (φFun (reR x)) + Complex.ofReal (φFun (imR x)) * Complex.I
      map_one' := by
        obtain ⟨h1, h2⟩ := hre_im_eq (x := 1) (a := 1) (b := 0) (by simp)
        rw [h1, h2, hφ_one, hφ_zero]
        simp
      map_mul' := fun x y ↦ by
        have hxy : x * y = ((reR x * reR y - imR x * imR y : R) : E) +
            ((reR x * imR y + imR x * reR y : R) : E) * I := by
          conv_lhs => rw [hdecomp x, hdecomp y]
          push_cast
          linear_combination (imR x : E) * (imR y : E) * hI2
        obtain ⟨hr, hi⟩ := hre_im_eq hxy
        rw [hr, hi, sub_eq_add_neg, hφ_add, hφ_neg, hφ_mul, hφ_mul, hφ_add, hφ_mul, hφ_mul]
        push_cast
        linear_combination (Complex.ofReal (φFun (imR x)) * Complex.ofReal (φFun (imR y))) *
          Complex.I_sq.symm
      map_zero' := by
        obtain ⟨h1, h2⟩ := hre_im_eq (x := 0) (a := 0) (b := 0) (by simp)
        rw [h1, h2, hφ_zero]
        simp
      map_add' := fun x y ↦ by
        have hxy : x + y = ((reR x + reR y : R) : E) + ((imR x + imR y : R) : E) * I := by
          conv_lhs => rw [hdecomp x, hdecomp y]
          push_cast
          ring
        obtain ⟨hr, hi⟩ := hre_im_eq hxy
        rw [hr, hi, hφ_add, hφ_add]
        push_cast
        ring }
  have hιBar_conj : ∀ x : E, ιBar (c.toRingEquiv x) = star (ιBar x) := fun x ↦ by
    have hcx : c.toRingEquiv x = ((reR x : R) : E) + ((-imR x : R) : E) * I := by
      conv_lhs => rw [hdecomp x]
      rw [map_add, map_mul, (fixedField_mem_iff_of_sq_one hc_sq (reR x).1).mp (reR x).2,
        (fixedField_mem_iff_of_sq_one hc_sq (imR x).1).mp (imR x).2, hIc]
      push_cast
      ring
    obtain ⟨hr, hi⟩ := hre_im_eq hcx
    change Complex.ofReal (φFun (reR (c.toRingEquiv x))) +
      Complex.ofReal (φFun (imR (c.toRingEquiv x))) * Complex.I =
      star (Complex.ofReal (φFun (reR x)) + Complex.ofReal (φFun (imR x)) * Complex.I)
    rw [hr, hi, hφ_neg]
    simp [mul_comm]
  let emb : SeparableClosure ℚ →ₐ[ℚ] E :=
    IsScalarTower.toAlgHom ℚ (SeparableClosure ℚ) E
  let ι₀ : SeparableClosure ℚ →+* ℂ := ιBar.comp emb.toRingHom
  refine ⟨ι₀, AlgEquiv.ext fun x ↦ ι₀.injective ?_⟩
  rw [sepComplexConj_apply]
  change star (ιBar (emb x)) = ιBar (emb (TauCeti.absoluteGaloisGroupRestrictEquiv ℚ c x))
  have hres : emb (TauCeti.absoluteGaloisGroupRestrictEquiv ℚ c x) = c.toRingEquiv (emb x) :=
    TauCeti.coe_absoluteGaloisGroupRestrictEquiv_apply (K := ℚ) c x
  exact ((congrArg ιBar hres).trans (hιBar_conj (emb x))).symm

/-- **Conjugacy of Order-Two Involutions**: every nontrivial order-two automorphism
`c : Field.absoluteGaloisGroup ℚ` is conjugate in `Field.absoluteGaloisGroup ℚ` to the lift of
`sepComplexConj ι` for any complex embedding `ι : SeparableClosure ℚ →+* ℂ`. -/
theorem isConj_sepComplexConj_of_order_two (c : Field.absoluteGaloisGroup ℚ)
    (hc_sq : c * c = 1) (hc_ne : c ≠ 1) (ι : SeparableClosure ℚ →+* ℂ) :
    ∃ τ : Field.absoluteGaloisGroup ℚ,
      τ * (TauCeti.absoluteGaloisGroupRestrictEquiv ℚ).symm (sepComplexConj ι) * τ⁻¹ = c := by
  obtain ⟨ι₀, hι₀⟩ := exists_sepComplexConj_eq_of_order_two c hc_sq hc_ne
  obtain ⟨τ₀, hτ₀⟩ := exists_sepClosure_aut_of_embeddings ι₀ ι
  let τ : Field.absoluteGaloisGroup ℚ := (TauCeti.absoluteGaloisGroupRestrictEquiv ℚ).symm τ₀
  refine ⟨τ, (TauCeti.absoluteGaloisGroupRestrictEquiv ℚ).injective ?_⟩
  dsimp only [τ]
  rw [map_mul, map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply,
    ContinuousMulEquiv.apply_symm_apply, ← hι₀]
  refine AlgEquiv.ext fun x ↦ ι₀.injective ?_
  have hτ₀_inv : ∀ y : SeparableClosure ℚ, ι (τ₀⁻¹ y) = ι₀ y := fun y ↦ by
    have h := hτ₀ (τ₀⁻¹ y)
    change ι₀ (τ₀ (τ₀⁻¹ y)) = ι (τ₀⁻¹ y) at h
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h
    exact h.symm
  change ι₀ (τ₀ (sepComplexConj ι (τ₀⁻¹ x))) = ι₀ (sepComplexConj ι₀ x)
  rw [hτ₀, sepComplexConj_apply, hτ₀_inv, sepComplexConj_apply]

end ArtinSchreierRealClosure

end PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

end
