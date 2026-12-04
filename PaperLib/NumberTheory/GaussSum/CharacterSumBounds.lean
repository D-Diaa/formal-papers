/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import PaperLib.FieldTheory.Finite.SubfieldLattice
import PaperLib.NumberTheory.ArithmeticGeometry.DiagonalHypersurface
import PaperLib.NumberTheory.MulChar.DavenportHasse
import PaperLib.NumberTheory.MulChar.Orthogonality
import TauCeti.FieldTheory.Finite.Four
import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

/-!
# Finite-Field Character Sum Bounds, Quadratic Evaluations, and Cubic Gauss Sums

This module develops explicit evaluations and archimedean bounds for additive and multiplicative
character sums over finite fields `F`, proved unconditionally under standard Lean axioms:

1. **Multiplicative-shift scaling of Gauss sums (`PaperLib.FiniteField.gaussSum_mulShift`)**: for
   any `ψ : MulChar F ℂ`, `χ : AddChar F ℂ`, `a ≠ 0`, and `b : F`,
   `gaussSum ψ (χ.mulShift (a * b)) = star (ψ a) * gaussSum ψ (χ.mulShift b)`.
2. **Weil-type power exponential sum bound (`PaperLib.FiniteField.norm_sum_addChar_comp_pow_le`)**:
   for any nontrivial `χ : AddChar F ℂ`, `n ≥ 1`, `a ≠ 0`, and `b : F`,
   `‖∑ c : F, χ (a * c ^ n + b)‖ ≤ ((Nat.gcd n (Fintype.card F - 1) : ℝ) - 1) * √#F`.
3. **Characteristic-two quadratic exponential sum evaluation**:
   in characteristic `2` (`PaperLib.FiniteField.sum_addChar_comp_quadratic_even`), Frobenius
   invariance of `FiniteField.traceAddChar 2 F` evaluates
   `∑ c : F, (traceAddChar 2 F).mulShift b (a₂ * c ^ 2 + a₁ * c + a₀)` as
   `(traceAddChar 2 F).mulShift b a₀ * #F` when `b * a₂ + b ^ 2 * a₁ ^ 2 = 0` and `0` otherwise.
4. **Two-variable diagonal quadratic point count
   (`PaperLib.FiniteField.card_quadraticDiagonal_eq`)**:
   in odd characteristic, the number of solutions `(x, y) ∈ F × F` to `a₁ * x ^ 2 + a₂ * y ^ 2 = b`
   (`a₁, a₂ ≠ 0`) equals `#F + (if b = 0 then #F - 1 else -1) * quadraticChar F (-a₁ * a₂)`.
5. **Characteristic-two cubic Gauss sums and trace cube sums**:
   - For `#F = 2 ^ (2 * s)` and any cubic multiplicative character `χ` (`orderOf χ = 3`),
     `PaperLib.FiniteField.cubicGaussSum_charTwo` proves
     `gaussSum χ (traceAddChar 2 F) = (-1 : ℂ) ^ (s - 1) * √#F` by descending to `𝔽₄` via
     `IntermediateField.frobeniusPow` and applying the Davenport–Hasse relation.
   - `PaperLib.FiniteField.sum_traceAddChar_comp_cube_of_odd_finrank` and
     `PaperLib.FiniteField.sum_traceAddChar_comp_cube_of_even_finrank` evaluate
     `∑ x : F, traceAddChar 2 F (a * x ^ 3)` in odd and even extension degrees over `𝔽₂`.
6. **Two-variable sum-of-cubes lower bound (`PaperLib.FiniteField.card_sum_cubes_sub_ge`)**: over
   any finite field `F` and `b : F`, the number of `(x, y) ∈ F × F` with `x ^ 3 + y ^ 3 = b` is at
   least `#F - 2 * √#F - 2`.

## Main results

- `PaperLib.FiniteField.gaussSum_mulShift`
- `PaperLib.FiniteField.norm_sum_addChar_comp_pow_le`
- `PaperLib.FiniteField.sum_addChar_comp_quadratic_even`
- `PaperLib.FiniteField.card_quadraticDiagonal_eq`
- `PaperLib.FiniteField.cubicGaussSum_charTwo`
- `PaperLib.FiniteField.sum_traceAddChar_comp_cube_of_odd_finrank`
- `PaperLib.FiniteField.sum_traceAddChar_comp_cube_of_even_finrank`
- `PaperLib.FiniteField.card_sum_cubes_sub_ge`

## References

- Rudolf Lidl and Harald Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and
  Its Applications, Vol. 20, Cambridge University Press, Cambridge, 1996, Chapter 5
  (doi:10.1017/CBO9780511525926).
- Bruce C. Berndt, Ronald J. Evans, and Kenneth S. Williams, *Gauss and Jacobi Sums*, Canadian
  Mathematical Society Series of Monographs and Advanced Texts, John Wiley & Sons, New York, 1998.
-/

public section

open Finset

namespace PaperLib.FiniteField

/-! ### 1. Multiplicative-shift scaling and power exponential sum bounds -/

section PowerBounds

/-- Scaling the shift parameter of a Gauss sum by a nonzero element `a : F` multiplies the Gauss
sum by `star (ψ a)`: `gaussSum ψ (χ.mulShift (a * b)) = star (ψ a) * gaussSum ψ (χ.mulShift b)`. -/
theorem gaussSum_mulShift {F : Type*} [Field F] [Fintype F]
    (ψ : MulChar F ℂ) (χ : AddChar F ℂ) {a : F} (ha : a ≠ 0) (b : F) :
    gaussSum ψ (χ.mulShift (a * b)) = star (ψ a) * gaussSum ψ (χ.mulShift b) := by
  let ua : Fˣ := Units.mk0 a ha
  have hshift : χ.mulShift (a * b) = (χ.mulShift b).mulShift (ua : F) := by
    rw [mul_comm a b, ← AddChar.mulShift_mulShift]
    rfl
  rw [hshift, _root_.gaussSum_mulShift_eq ψ (χ.mulShift b) ua, MulChar.star_apply']
  rfl

private lemma norm_addChar_apply {F : Type*} [Field F] [Finite F]
    (χ : AddChar F ℂ) (x : F) : ‖χ x‖ = 1 := by
  let _ := Fintype.ofFinite F
  have hpow : χ x ^ Fintype.card F = 1 := by
    rw [← χ.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_card_eq_zero, zero_mul, χ.map_zero_eq_one]
  exact Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero

private lemma norm_mulChar_apply {F : Type*} [Field F] [Finite F]
    (ψ : MulChar F ℂ) {x : F} (hx : x ≠ 0) : ‖ψ x‖ = 1 := by
  classical
  let _ := Fintype.ofFinite F
  have h1 : (ψ ^ Fintype.card Fˣ) ((Units.mk0 x hx : Fˣ) : F) = 1 := by
    rw [ψ.pow_card_eq_one, MulChar.one_apply_coe]
  rw [MulChar.pow_apply_coe] at h1
  exact Complex.norm_eq_one_of_pow_eq_one h1 Fintype.card_ne_zero

private lemma sum_addChar_comp_mul_pow_eq_sum_torsion {F : Type*} [Field F] [Fintype F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {n : ℕ} (hn : 0 < n) {a : F} (ha : a ≠ 0) :
    ∑ c : F, χ (a * c ^ n) =
      ∑ ψ ∈ MulChar.nontrivialTorsionFinset F ℂ n, ψ a⁻¹ * gaussSum ψ χ := by
  classical
  have hfib : ∑ c : F, χ (a * c ^ n) =
      ∑ y : F, ((univ.filter fun c : F ↦ c ^ n = a⁻¹ * y).card : ℂ) * χ y := by
    rw [← sum_fiberwise_of_maps_to (g := fun c : F ↦ a * c ^ n) (fun _ _ ↦ mem_univ _)]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [sum_congr rfl (fun c hc ↦ by rw [(mem_filter.mp hc).2]), sum_const, nsmul_eq_mul]
    refine congrArg (fun s : Finset F ↦ (s.card : ℂ) * χ y) ?_
    ext c
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ by rw [← h, inv_mul_cancel_left₀ ha],
      fun h ↦ by rw [h, mul_inv_cancel_left₀ ha]⟩
  rw [hfib]
  have hcard_eq : ∀ y : F, ((univ.filter fun c : F ↦ c ^ n = a⁻¹ * y).card : ℂ) * χ y =
      χ y + ∑ ψ ∈ MulChar.nontrivialTorsionFinset F ℂ n, ψ a⁻¹ * (ψ y * χ y) := fun y ↦ by
    rw [MulChar.card_filter_pow_eq_one_add_sum_nontrivialTorsionFinset hn (a⁻¹ * y), add_mul,
      one_mul, sum_mul]
    congr 1
    refine sum_congr rfl fun ψ _ ↦ ?_
    rw [map_mul, mul_assoc]
  simp_rw [hcard_eq, sum_add_distrib]
  rw [AddChar.sum_eq_zero_of_ne_one hχ, zero_add, sum_comm]
  refine sum_congr rfl fun ψ _ ↦ ?_
  rw [← mul_sum]
  rfl

/-- **Weil power exponential sum bound**: for a nontrivial complex additive character `χ ≠ 1` on a
finite field `F`, `n ≥ 1`, `a ≠ 0`, and `b : F`,
`‖∑ c : F, χ (a * c ^ n + b)‖ ≤ ((Nat.gcd n (Fintype.card F - 1) : ℝ) - 1) * √#F`. -/
theorem norm_sum_addChar_comp_pow_le {F : Type*} [Field F] [Fintype F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {n : ℕ} (hn : 0 < n) {a : F} (ha : a ≠ 0) (b : F) :
    ‖∑ c : F, χ (a * c ^ n + b)‖ ≤
      ((Nat.gcd n (Fintype.card F - 1) : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  have hshift : ∑ c : F, χ (a * c ^ n + b) = (∑ c : F, χ (a * c ^ n)) * χ b := by
    simp_rw [χ.map_add_eq_mul, ← sum_mul]
  rw [hshift, norm_mul, norm_addChar_apply χ b, mul_one,
    sum_addChar_comp_mul_pow_eq_sum_torsion hχ hn ha]
  have hprim : χ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hχ
  have hterm : ∀ ψ ∈ MulChar.nontrivialTorsionFinset F ℂ n,
      ‖ψ a⁻¹ * gaussSum ψ χ‖ = Real.sqrt (Fintype.card F) := fun ψ hψ ↦ by
    have hψ_ne : ψ ≠ 1 := (MulChar.mem_nontrivialTorsionFinset_iff.mp hψ).2
    rw [norm_mul, norm_mulChar_apply ψ (inv_ne_zero ha), one_mul,
      TauCeti.norm_gaussSum hψ_ne hprim]
  have hgcd_pos : 1 ≤ Nat.gcd n (Fintype.card F - 1) := Nat.gcd_pos_of_pos_left _ hn
  calc ‖∑ ψ ∈ MulChar.nontrivialTorsionFinset F ℂ n, ψ a⁻¹ * gaussSum ψ χ‖
      ≤ ∑ ψ ∈ MulChar.nontrivialTorsionFinset F ℂ n, ‖ψ a⁻¹ * gaussSum ψ χ‖ := norm_sum_le _ _
    _ = ((MulChar.nontrivialTorsionFinset F ℂ n).card : ℝ) * Real.sqrt (Fintype.card F) := by
        rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
    _ = ((Nat.gcd n (Fintype.card F - 1) : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
        rw [MulChar.card_nontrivialTorsionFinset F hn, Nat.cast_sub hgcd_pos, Nat.cast_one]

end PowerBounds

/-! ### 2. Quadratic exponential sum evaluations and diagonal quadratic counts -/

section QuadraticEvaluations

/-- **Quadratic exponential sum evaluation in characteristic `2`**: over a finite field `F` of
characteristic `2`, for all `b, a₂, a₁, a₀ : F`,
`∑ c : F, (traceAddChar 2 F).mulShift b (a₂ * c ^ 2 + a₁ * c + a₀)` equals
`(traceAddChar 2 F).mulShift b a₀ * #F` when `b * a₂ + b ^ 2 * a₁ ^ 2 = 0` and `0` otherwise. -/
theorem sum_addChar_comp_quadratic_even {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [DecidableEq F] (b a₂ a₁ a₀ : F) :
    ∑ c : F, (_root_.FiniteField.traceAddChar 2 F).mulShift b (a₂ * c ^ 2 + a₁ * c + a₀) =
      if b * a₂ + b ^ 2 * a₁ ^ 2 = 0 then
        (_root_.FiniteField.traceAddChar 2 F).mulShift b a₀ * (Fintype.card F : ℂ)
      else 0 := by
  obtain ⟨m, _, hcard⟩ := _root_.FiniteField.card F 2
  have hcop : Nat.Coprime 2 (Fintype.card F - 1) := by
    rw [Nat.coprime_two_left, hcard]
    have hpow_even : Even (2 ^ m.val) := Even.pow_of_ne_zero even_two m.ne_zero
    have hpow_pos : 1 ≤ 2 ^ m.val := Nat.one_le_pow m.val 2 (by decide)
    obtain ⟨k, hk⟩ := hpow_even
    exact ⟨k - 1, by omega⟩
  obtain ⟨r, hr⟩ := (_root_.FiniteField.pow_bijective_of_coprime two_ne_zero hcop).2 (b * a₂)
  dsimp only at hr
  have hterm : ∀ c : F,
      (_root_.FiniteField.traceAddChar 2 F).mulShift b (a₂ * c ^ 2 + a₁ * c + a₀) =
        (_root_.FiniteField.traceAddChar 2 F).mulShift b a₀ *
          _root_.FiniteField.traceAddChar 2 F ((r + b * a₁) * c) := fun c ↦ by
    rw [AddChar.mulShift_apply, AddChar.mulShift_apply,
      show b * (a₂ * c ^ 2 + a₁ * c + a₀) = b * a₀ + ((r * c) ^ 2 + b * a₁ * c) by
        rw [mul_pow, hr]
        ring,
      AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
      _root_.FiniteField.traceAddChar_pow_char 2 (r * c),
      ← AddChar.map_add_eq_mul, ← add_mul]
  have hiff : r + b * a₁ = 0 ↔ b * a₂ + b ^ 2 * a₁ ^ 2 = 0 := by
    rw [← sq_eq_zero_iff (a := r + b * a₁), add_pow_char, hr]
    ring_nf
  simp_rw [hterm, ← mul_sum, _root_.FiniteField.sum_traceAddChar_mul 2 (r + b * a₁)]
  by_cases h0 : b * a₂ + b ^ 2 * a₁ ^ 2 = 0
  · rw [ite_eq_left (hiff.mpr h0), ite_eq_left h0]
  · rw [ite_eq_right (mt hiff.mp h0), ite_eq_right h0, mul_zero]

private lemma sum_quadraticChar_sq_sub {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (c : F) :
    ∑ y : F, quadraticChar F (y ^ 2 - c) = if c = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  have h1 := TauCeti.sum_comp_mul_sq hF (one_ne_zero (α := F)) (fun u : F ↦ quadraticChar F (u - c))
  simp only [one_mul, zsmul_eq_mul, Int.cast_add, Int.cast_one, Int.cast_id, add_mul, one_mul,
    sum_add_distrib] at h1
  have hlin : ∑ u : F, quadraticChar F (u - c) = 0 :=
    (Equiv.sum_comp (Equiv.subRight c) (quadraticChar F)).trans (quadraticChar_sum_zero hF)
  rw [h1, hlin, zero_add]
  have hquad : ∑ x : F, quadraticChar F x * quadraticChar F (x - c) =
      quadraticChar F (-1) * ∑ u : F, quadraticChar F (u * (c - u)) := by
    rw [mul_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [← map_mul, ← map_mul, show u * (u - c) = -1 * (u * (c - u)) by ring]
  rw [hquad, TauCeti.sum_quadraticChar_mul_sub hF c, ← mul_assoc, ← sq,
    quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero), one_mul]

/-- **Two-variable diagonal quadratic solution count**: in a finite field `F` of odd
characteristic (`ringChar F ≠ 2`), for `a₁, a₂ ≠ 0` and `b : F`,
`#{(x, y) ∈ F × F | a₁ * x ^ 2 + a₂ * y ^ 2 = b} =`
`#F + (if b = 0 then #F - 1 else -1) * quadraticChar F (-a₁ * a₂)`. -/
theorem card_quadraticDiagonal_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {a₁ a₂ : F} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (b : F) :
    ((univ.filter fun p : F × F ↦ a₁ * p.1 ^ 2 + a₂ * p.2 ^ 2 = b).card : ℤ) =
      (Fintype.card F : ℤ) +
        (if b = 0 then (Fintype.card F : ℤ) - 1 else -1) * quadraticChar F (-a₁ * a₂) := by
  have hfib : ((univ.filter fun p : F × F ↦ a₁ * p.1 ^ 2 + a₂ * p.2 ^ 2 = b).card : ℤ) =
      ∑ y : F, (quadraticChar F (a₁⁻¹ * (b - a₂ * y ^ 2)) + 1) := by
    rw [card_eq_sum_ones,
      ← sum_fiberwise_of_maps_to (g := fun p : F × F ↦ p.2) (fun _ _ ↦ mem_univ _), Nat.cast_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [sum_const, smul_eq_mul, mul_one,
      ← quadraticChar_card_sqrts hF (a₁⁻¹ * (b - a₂ * y ^ 2)), Set.toFinset_ofPred]
    congr 1
    refine card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun x hx ↦ ?_)
    · simp only [mem_filter, mem_univ, true_and] at hp ⊢
      rw [← hp.1, hp.2]
      field_simp [ha₁]
      ring
    · simp only [mem_filter, mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext heq (hp₁.2.trans hp₂.2.symm)
    · simp only [mem_filter, mem_univ, true_and] at hx ⊢
      refine ⟨(x, y), ⟨⟨?_, rfl⟩, rfl⟩⟩
      rw [hx]
      field_simp [ha₁]
      ring
  have hcoeff : quadraticChar F (-a₁⁻¹ * a₂) = quadraticChar F (-a₁ * a₂) := by
    have hmul : -a₁⁻¹ * a₂ * a₁ ^ 2 = -a₁ * a₂ := by
      field_simp [ha₁]
    have h1 := congrArg (quadraticChar F) hmul
    rw [map_mul, quadraticChar_sq_one' ha₁, mul_one] at h1
    exact h1
  have hsplit : ∀ y : F, quadraticChar F (a₁⁻¹ * (b - a₂ * y ^ 2)) + 1 =
      quadraticChar F (-a₁ * a₂) * quadraticChar F (y ^ 2 - a₂⁻¹ * b) + 1 := fun y ↦ by
    rw [show a₁⁻¹ * (b - a₂ * y ^ 2) = (-a₁⁻¹ * a₂) * (y ^ 2 - a₂⁻¹ * b) by
        field_simp [ha₁, ha₂]
        ring,
      map_mul, hcoeff]
  have hc0 : a₂⁻¹ * b = 0 ↔ b = 0 := by
    rw [mul_eq_zero, or_iff_right (inv_ne_zero ha₂)]
  rw [hfib]
  simp_rw [hsplit]
  rw [sum_add_distrib, ← mul_sum, sum_quadraticChar_sq_sub hF (a₂⁻¹ * b), sum_const, card_univ,
    nsmul_eq_mul, mul_one, add_comm]
  congr 1
  rw [mul_comm, ite_congr (propext hc0) (fun _ ↦ rfl) (fun _ ↦ rfl)]

end QuadraticEvaluations

/-! ### 3. Characteristic-two cubic Gauss sums and sum-of-cubes lower bound -/

section CubicSums

private lemma finrank_zmod_two_of_card_eq {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {n : ℕ} (hcard : Fintype.card F = 2 ^ n) :
    let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
    Module.finrank (ZMod 2) F = n := by
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
  rw [ZMod.card, hcard] at hc
  exact Nat.pow_right_injective le_rfl hc.symm

private lemma orderOf_mulChar_sq_of_eq_three {F : Type*} [Field F]
    {χ : MulChar F ℂ} (hχ : orderOf χ = 3) : orderOf (χ ^ 2) = 3 := by
  have hfin : IsOfFinOrder χ :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by decide, hχ ▸ pow_orderOf_eq_one χ⟩
  rw [hfin.orderOf_pow, hχ]
  decide

private lemma exists_normLift_eq_of_orderOf_eq_three {F : Type*} [Field F] [Fintype F]
    [CharP F 2] {s : ℕ} (hcard : Fintype.card F = 2 ^ (2 * s))
    {χ : MulChar F ℂ} (hχ : orderOf χ = 3) :
    let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
    ∃ χ₀ : MulChar (IntermediateField.frobeniusPow (ZMod 2) F 2) ℂ,
      orderOf χ₀ = 3 ∧ χ₀.normLift F = χ := by
  classical
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hfinrank_F : Module.finrank (ZMod 2) F = 2 * s := finrank_zmod_two_of_card_eq hcard
  let F₄ := IntermediateField.frobeniusPow (ZMod 2) F 2
  let _ : Fintype F₄ := Fintype.ofFinite F₄
  have hF4_card : Fintype.card F₄ = 4 := by
    rw [Fintype.card_eq_nat_card,
      IntermediateField.natCard_frobeniusPow_of_dvd (K := ZMod 2) (L := F)
        ⟨s, hfinrank_F⟩, Nat.card_zmod]
    norm_num
  obtain ⟨η₀, hη₀⟩ := MulChar.exists_mulChar_orderOf F₄
    (by rw [hF4_card]) (Complex.isPrimitiveRoot_exp 3 three_ne_zero)
  let η : MulChar F ℂ := η₀.normLift F
  have hη_ord : orderOf η = 3 := by
    rw [MulChar.orderOf_normLift, hη₀]
  have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent Fˣ) :=
    HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity _).ge
  have hcyc : IsCyclic (MulChar F ℂ) :=
    isCyclic_of_surjective _ (MulChar.mulEquiv_units F ℂ).some.symm.surjective
  obtain ⟨ξ, hξ⟩ := IsCyclic.exists_generator (α := MulChar F ℂ)
  have hξ_ord : orderOf ξ = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hξ,
      MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity,
      Nat.card_eq_fintype_card, Fintype.card_units]
  set N := Fintype.card F - 1
  have h3N : 3 ∣ N := hχ ▸ MulChar.orderOf_dvd_card_sub_one F χ
  have hN_pos : 0 < N := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hN_ne : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hpow_root : ∀ ψ : MulChar F ℂ, orderOf ψ = 3 → ψ = η ∨ ψ = η ^ 2 := by
    have heq_two : ∀ ψ : MulChar F ℂ, orderOf ψ = 3 →
        ∃ u ∈ ({1, 2} : Finset ℕ), ψ = ξ ^ ((N / 3) * u) := by
      intro ψ hψ
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hξ ψ)
      set a := (k % (N : ℤ)).toNat
      have ha_lt : a < N := by
        have hlt := Int.emod_lt_of_pos k (by exact_mod_cast hN_pos : (0 : ℤ) < N)
        exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg k hN_ne) ▸ hlt
      have hψa : ξ ^ k = ξ ^ a := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k hN_ne),
          ← hξ_ord, zpow_mod_orderOf]
      rw [hψa, orderOf_pow, hξ_ord] at hψ
      have hg_eq : Nat.gcd N a = N / 3 := by
        have hmul : Nat.gcd N a * 3 = N := by
          rw [← hψ, Nat.mul_div_cancel' (Nat.gcd_dvd_left N a)]
        omega
      obtain ⟨u, hu⟩ : N / 3 ∣ a := hg_eq ▸ Nat.gcd_dvd_right N a
      have hu_lt : u < 3 := by
        by_contra hge
        have : N ≤ (N / 3) * u := by
          calc N = (N / 3) * 3 := (Nat.div_mul_cancel h3N).symm
            _ ≤ (N / 3) * u := Nat.mul_le_mul_left _ (by omega)
        omega
      have hu_ne : u ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hu
        rw [hu, Nat.gcd_zero_right] at hg_eq
        omega
      refine ⟨u, ?_, by rw [hψa, hu]⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    intro ψ hψ
    obtain ⟨u, hu, rfl⟩ := heq_two ψ hψ
    obtain ⟨v, hv, hη_eq⟩ := heq_two η hη_ord
    have h3 : (ξ ^ (N / 3)) ^ 3 = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel h3N, ← hξ_ord, pow_orderOf_eq_one]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · left; rw [hη_eq]
    · right
      rw [hη_eq, ← pow_mul, show N / 3 * 2 * 2 = (N / 3) * 3 + N / 3 * 1 by ring,
        pow_add, pow_mul ξ (N / 3) 3, h3, one_mul]
    · right
      rw [hη_eq, ← pow_mul, show N / 3 * 1 * 2 = N / 3 * 2 by ring]
    · left; rw [hη_eq]
  rcases hpow_root χ hχ with rfl | rfl
  · exact ⟨η₀, hη₀, rfl⟩
  · exact ⟨η₀ ^ 2, orderOf_mulChar_sq_of_eq_three hη₀, MulChar.normLift_pow F η₀ 2⟩

private lemma gaussSum_f4_orderOf_three {F₄ : Type*} [Field F₄] [Fintype F₄]
    [Algebra (ZMod 2) F₄] [CharP F₄ 2] (hF4 : Fintype.card F₄ = 4)
    {χ₀ : MulChar F₄ ℂ} (hχ₀ : orderOf χ₀ = 3) :
    gaussSum χ₀ (_root_.FiniteField.traceAddChar 2 F₄) = 2 := by
  classical
  have hnat : Nat.card F₄ = 4 := by rw [Nat.card_eq_fintype_card, hF4]
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hnat
  have hω_ne : ω ≠ 0 ∧ ω ≠ 1 :=
    (TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hnat).mp hω
  have htwo : (2 : F₄) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hnat
  have hω2_ne0 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω_ne.1
  have hω2_ne1 : ω ^ 2 ≠ 1 := fun h1 ↦
    hω_ne.1 (by linear_combination hω - h1 - htwo)
  have hω2_ne_ω : ω ^ 2 ≠ ω := fun heq ↦ by
    have hmul : ω * (ω - 1) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact hω_ne.1 h0
    · exact hω_ne.2 (sub_eq_zero.mp h1)
  have huniv : (univ : Finset F₄) = {0, 1, ω, ω ^ 2} :=
    TauCeti.univ_eq_zero_one_root_sq hnat hω
  have htr1 : Algebra.trace (ZMod 2) F₄ 1 = 0 := by
    apply (algebraMap (ZMod 2) F₄).injective
    rw [TauCeti.algebraMap_trace_eq_add_sq_of_natCard_eq_four hnat, map_zero]
    linear_combination htwo
  have htrω : Algebra.trace (ZMod 2) F₄ ω = 1 := by
    apply (algebraMap (ZMod 2) F₄).injective
    rw [TauCeti.algebraMap_trace_eq_add_sq_of_natCard_eq_four hnat, map_one]
    linear_combination hω - htwo
  have htrω2 : Algebra.trace (ZMod 2) F₄ (ω ^ 2) = 1 := by
    apply (algebraMap (ZMod 2) F₄).injective
    rw [TauCeti.algebraMap_trace_eq_add_sq_of_natCard_eq_four hnat, map_one]
    linear_combination TauCeti.sq_sq_add_sq_add_one_eq_zero hω - htwo
  have hstd1 : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
    rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) by rfl, ZMod.stdAddChar_coe]
    have hpi : 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / (2 : ℕ) = Real.pi * Complex.I := by
      push_cast; ring
    rw [hpi, Complex.exp_pi_mul_I]
  have halg_eq : ZMod.algebra F₄ 2 = ‹Algebra (ZMod 2) F₄› := Subsingleton.elim _ _
  have hψ1 : _root_.FiniteField.traceAddChar 2 F₄ 1 = 1 := by
    rw [_root_.FiniteField.traceAddChar_apply, halg_eq, htr1, AddChar.map_zero_eq_one]
  have hψω : _root_.FiniteField.traceAddChar 2 F₄ ω = -1 := by
    rw [_root_.FiniteField.traceAddChar_apply, halg_eq, htrω, hstd1]
  have hψω2 : _root_.FiniteField.traceAddChar 2 F₄ (ω ^ 2) = -1 := by
    rw [_root_.FiniteField.traceAddChar_apply, halg_eq, htrω2, hstd1]
  have hχ_cube : χ₀ ω ^ 3 = 1 := by
    have hpow3 : χ₀ ^ 3 = 1 := hχ₀ ▸ pow_orderOf_eq_one χ₀
    rw [← MulChar.pow_apply' χ₀ (by decide), hpow3, MulChar.one_apply hω_ne.1.isUnit]
  have hχ_ne1 : χ₀ ω ≠ 1 := by
    intro h1
    have hχ1 : χ₀ = 1 := by
      ext x
      have hx : (x : F₄) ∈ ({0, 1, ω, ω ^ 2} : Finset F₄) := huniv ▸ mem_univ (x : F₄)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx0 | hx1 | hxω | hxω2
      · exact absurd hx0 x.ne_zero
      · have hx' : x = 1 := Units.ext hx1
        simp [hx']
      · change χ₀ (x : F₄) = (1 : MulChar F₄ ℂ) (x : F₄)
        rw [hxω, h1, MulChar.one_apply hω_ne.1.isUnit]
      · change χ₀ (x : F₄) = (1 : MulChar F₄ ℂ) (x : F₄)
        rw [hxω2, map_pow, h1, one_pow, MulChar.one_apply hω2_ne0.isUnit]
    rw [hχ1, orderOf_one] at hχ₀
    omega
  have hχ_quad : χ₀ ω + χ₀ (ω ^ 2) = -1 := by
    rw [map_pow]
    have hfac : (χ₀ ω - 1) * (χ₀ ω + χ₀ ω ^ 2 + 1) = 0 := by
      linear_combination hχ_cube
    have hsum0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hχ_ne1)
    linear_combination hsum0
  rw [gaussSum, huniv,
    sum_insert (by simp [hω_ne.1.symm, hω2_ne0.symm]),
    sum_insert (by simp [hω_ne.2.symm, hω2_ne1.symm]),
    sum_pair hω2_ne_ω.symm]
  simp only [MulChar.map_zero, zero_mul, zero_add, MulChar.map_one, one_mul, hψ1, hψω, hψω2]
  linear_combination -hχ_quad

/-- **Cubic Gauss sum evaluation in characteristic `2`**: over a finite field `F` of cardinality
`2 ^ (2 * s)`, for any multiplicative character `χ : MulChar F ℂ` of order `3`,
`gaussSum χ (FiniteField.traceAddChar 2 F) = (-1 : ℂ) ^ (s - 1) * √#F`. -/
theorem cubicGaussSum_charTwo {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {s : ℕ} (hcard : Fintype.card F = 2 ^ (2 * s)) {χ : MulChar F ℂ} (hχ : orderOf χ = 3) :
    gaussSum χ (_root_.FiniteField.traceAddChar 2 F) =
      (-1 : ℂ) ^ (s - 1) * (Real.sqrt (Fintype.card F) : ℂ) := by
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hs_pos : 1 ≤ s := by
    have hlt := Fintype.one_lt_card (α := F)
    rw [hcard] at hlt
    rcases s with _ | s <;> simp at hlt ⊢
  have hfinrank_F : Module.finrank (ZMod 2) F = 2 * s := finrank_zmod_two_of_card_eq hcard
  let F₄ := IntermediateField.frobeniusPow (ZMod 2) F 2
  let _ : Fintype F₄ := Fintype.ofFinite F₄
  have _ : CharP F₄ 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F₄).injective 2
  have hF4_finrank : Module.finrank (ZMod 2) F₄ = 2 :=
    IntermediateField.finrank_frobeniusPow_of_dvd (K := ZMod 2) (L := F) ⟨s, hfinrank_F⟩
  have hF4_card : Fintype.card F₄ = 4 := by
    rw [Fintype.card_eq_nat_card,
      IntermediateField.natCard_frobeniusPow_of_dvd (K := ZMod 2) (L := F) ⟨s, hfinrank_F⟩,
      Nat.card_zmod]
    norm_num
  have hF_over_F4 : Module.finrank F₄ F = s := by
    have hmul := Module.finrank_mul_finrank (ZMod 2) F₄ F
    rw [hF4_finrank, hfinrank_F] at hmul
    omega
  obtain ⟨χ₀, hχ₀_ord, hχ₀_lift⟩ := exists_normLift_eq_of_orderOf_eq_three hcard hχ
  have htrace_lift :
      _root_.FiniteField.traceAddChar 2 F =
        (_root_.FiniteField.traceAddChar 2 F₄).traceLift F := by
    ext x
    rw [_root_.FiniteField.traceAddChar_apply, AddChar.traceLift_apply,
      _root_.FiniteField.traceAddChar_apply]
    congr 1
    exact (Algebra.trace_trace (R := ZMod 2) (S := F₄) (T := F) x).symm
  have hχ₀_ne : χ₀ ≠ 1 := fun h1 ↦ by
    rw [h1, orderOf_one] at hχ₀_ord
    omega
  have hdh := MulChar.neg_gaussSum_normLift_traceLift (K := F₄) (E := F)
    (ψ := _root_.FiniteField.traceAddChar 2 F₄) (Or.inl hχ₀_ne)
  rw [hχ₀_lift, ← htrace_lift, hF_over_F4, gaussSum_f4_orderOf_three hF4_card hχ₀_ord] at hdh
  have hsqrt : (Real.sqrt (Fintype.card F) : ℂ) = (2 : ℂ) ^ s := by
    have hr : Real.sqrt (Fintype.card F) = (2 : ℝ) ^ s := by
      rw [hcard, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (2 * s),
        Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        show ((2 * s : ℕ) : ℝ) * (1 / 2) = (s : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [hr, Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [hsqrt]
  have hneg2 : (-2 : ℂ) ^ s = -((-1 : ℂ) ^ (s - 1) * (2 : ℂ) ^ s) := by
    have h1 : (-2 : ℂ) ^ s = (-2 : ℂ) ^ (s - 1) * (-2 : ℂ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hs_pos, pow_succ]
    have h2 : (2 : ℂ) ^ s = (2 : ℂ) ^ (s - 1) * (2 : ℂ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hs_pos, pow_succ]
    rw [h1, h2, show (-2 : ℂ) = (-1 : ℂ) * 2 by norm_num, mul_pow]
    ring
  rw [show gaussSum χ (_root_.FiniteField.traceAddChar 2 F) =
    -(-gaussSum χ (_root_.FiniteField.traceAddChar 2 F)) by ring, hdh, hneg2, neg_neg]

/-- **Trace cubic exponential sum in odd characteristic-`2` extension degree**: when
`Fintype.card F = 2 ^ m` with `Odd m`, `x ↦ x ^ 3` is bijective and
`∑ x : F, traceAddChar 2 F (a * x ^ 3) = if a = 0 then #F else 0`. -/
theorem sum_traceAddChar_comp_cube_of_odd_finrank {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [DecidableEq F] {m : ℕ} (hcard : Fintype.card F = 2 ^ m) (hm : Odd m) (a : F) :
    ∑ x : F, _root_.FiniteField.traceAddChar 2 F (a * x ^ 3) =
      if a = 0 then (Fintype.card F : ℂ) else 0 := by
  have hcop : Nat.Coprime 3 (Fintype.card F - 1) := by
    rw [Nat.prime_three.coprime_iff_not_dvd, hcard]
    intro hdvd
    have hpow_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have hmod : ((2 ^ m - 1 : ℕ) : ZMod 3) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 ^ m - 1) 3).mpr hdvd
    rw [Nat.cast_sub hpow_pos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      show (2 : ZMod 3) = -1 by decide, hm.neg_one_pow] at hmod
    revert hmod
    decide
  rw [Fintype.sum_bijective (fun x : F ↦ x ^ 3)
      (_root_.FiniteField.pow_bijective_of_coprime (by decide) hcop)
      (fun x : F ↦ _root_.FiniteField.traceAddChar 2 F (a * x ^ 3))
      (fun y : F ↦ _root_.FiniteField.traceAddChar 2 F (a * y)) fun _ ↦ rfl,
    _root_.FiniteField.sum_traceAddChar_mul 2 a]

/-- **Trace cubic exponential sum in even characteristic-`2` extension degree**: when
`Fintype.card F = 2 ^ (2 * s)`, `χ : MulChar F ℂ` has `orderOf χ = 3`, and `a ≠ 0`,
`∑ x : F, traceAddChar 2 F (a * x ^ 3) =`
`(-1 : ℂ) ^ (s - 1) * (star (χ a) + star ((χ ^ 2) a)) * √#F`. -/
theorem sum_traceAddChar_comp_cube_of_even_finrank {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {s : ℕ} (hcard : Fintype.card F = 2 ^ (2 * s)) {χ : MulChar F ℂ} (hχ : orderOf χ = 3)
    {a : F} (ha : a ≠ 0) :
    ∑ x : F, _root_.FiniteField.traceAddChar 2 F (a * x ^ 3) =
      (-1 : ℂ) ^ (s - 1) * (star (χ a) + star ((χ ^ 2) a)) *
        (Real.sqrt (Fintype.card F) : ℂ) := by
  classical
  have hχ2_ord : orderOf (χ ^ 2) = 3 := orderOf_mulChar_sq_of_eq_three hχ
  have hχ_ne1 : χ ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hχ; omega
  have hχ2_ne1 : χ ^ 2 ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hχ2_ord; omega
  have hχ_ne_χ2 : χ ≠ χ ^ 2 := fun heq ↦ hχ_ne1 (by
    calc χ = χ * 1 := (mul_one χ).symm
      _ = χ * (χ * χ⁻¹) := by rw [mul_inv_cancel]
      _ = χ ^ 2 * χ⁻¹ := by rw [pow_two, mul_assoc]
      _ = χ * χ⁻¹ := by rw [← heq]
      _ = 1 := mul_inv_cancel χ)
  have h3_dvd : 3 ∣ Fintype.card F - 1 := hχ ▸ MulChar.orderOf_dvd_card_sub_one F χ
  have htors_eq : MulChar.nontrivialTorsionFinset F ℂ 3 = {χ, χ ^ 2} := by
    refine (eq_of_subset_of_card_le (fun ψ hψ ↦ ?_) ?_).symm
    · rw [Finset.mem_insert, Finset.mem_singleton] at hψ
      rw [MulChar.mem_nontrivialTorsionFinset_iff]
      rcases hψ with hψ1 | hψ2
      · rw [hψ1]
        exact ⟨hχ ▸ pow_orderOf_eq_one χ, hχ_ne1⟩
      · rw [hψ2]
        have hχ3 : χ ^ 3 = 1 := hχ ▸ pow_orderOf_eq_one χ
        have hpow6 : (χ ^ 2) ^ 3 = 1 := by
          rw [← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, hχ3, one_pow]
        exact ⟨hpow6, hχ2_ne1⟩
    · rw [MulChar.card_nontrivialTorsionFinset F (by decide : 0 < 3),
        Nat.gcd_eq_left h3_dvd, card_pair hχ_ne_χ2]
  have hstar1 : χ a⁻¹ = star (χ a) := by
    rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_eq_inv]
  have hstar2 : (χ ^ 2) a⁻¹ = star ((χ ^ 2) a) := by
    rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_eq_inv]
  rw [sum_addChar_comp_mul_pow_eq_sum_torsion (_root_.FiniteField.traceAddChar_ne_one 2 F)
      (by decide : 0 < 3) ha,
    htors_eq, sum_pair hχ_ne_χ2, cubicGaussSum_charTwo hcard hχ,
    cubicGaussSum_charTwo hcard hχ2_ord, hstar1, hstar2]
  ring

/-- **Weil lower bound for two-variable sums of cubes**: over any finite field `F` and any
`b : F`, the number of pairs `(x, y) ∈ F × F` satisfying `x ^ 3 + y ^ 3 = b` satisfies
`#F - 2 * √#F - 2 ≤ #{(x, y) ∈ F × F | x ^ 3 + y ^ 3 = b}`. -/
theorem card_sum_cubes_sub_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F] (b : F) :
    (Fintype.card F : ℝ) - 2 * Real.sqrt (Fintype.card F) - 2 ≤
      ((univ.filter fun p : F × F ↦ p.1 ^ 3 + p.2 ^ 3 = b).card : ℝ) := by
  classical
  have hcard_eq : (univ.filter fun p : F × F ↦ p.1 ^ 3 + p.2 ^ 3 = b).card =
      _root_.FiniteField.affineDiagonalCount (fun _ : Fin 2 ↦ (1 : Fˣ)) (fun _ ↦ 3) b := by
    rw [_root_.FiniteField.affineDiagonalCount_def, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    refine card_bij (fun p _ ↦ ![p.1, p.2]) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ heq ↦ Prod.ext (congr_fun heq 0) (congr_fun heq 1)) (fun v hv ↦ ?_)
    · simp only [mem_filter, mem_univ, true_and, Fin.sum_univ_two] at hp ⊢
      simpa using hp
    · simp only [mem_filter, mem_univ, true_and, Fin.sum_univ_two] at hv ⊢
      exact ⟨(v 0, v 1), by simpa using hv, by ext i; fin_cases i <;> rfl⟩
  rw [hcard_eq]
  rcases eq_or_ne b 0 with rfl | hb
  · have hle : Fintype.card F ≤
        _root_.FiniteField.affineDiagonalCount (fun _ : Fin 2 ↦ (1 : Fˣ)) (fun _ ↦ 3) 0 := by
      rw [← hcard_eq]
      calc Fintype.card F = (univ : Finset F).card := (card_univ).symm
        _ ≤ (univ.filter fun p : F × F ↦ p.1 ^ 3 + p.2 ^ 3 = 0).card :=
            card_le_card_of_injOn (fun x ↦ (-x, x))
              (fun x _ ↦ mem_filter.mpr ⟨mem_univ _, by
                rw [neg_pow, show (-1 : F) ^ 3 = -1 by ring, neg_one_mul, neg_add_cancel]⟩)
              (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
    have hnonneg : 0 ≤ 2 * Real.sqrt (Fintype.card F) + 2 := by positivity
    have hle_r : (Fintype.card F : ℝ) ≤
        (_root_.FiniteField.affineDiagonalCount
          (fun _ : Fin 2 ↦ (1 : Fˣ)) (fun _ ↦ 3) 0 : ℝ) := by
      exact_mod_cast hle
    linarith
  · have href := _root_.FiniteField.abs_affineDiagonalCount_ne_zero_sub_le_refined (F := F)
      (by decide : 0 < 2) (fun _ : Fin 2 ↦ (1 : Fˣ)) (fun _ ↦ (by decide : 0 < 3)) hb
    simp only [Nat.cast_ofNat] at href
    have hpow0 : (Fintype.card F : ℝ) ^ (((2 : ℝ) - 2) / 2) = 1 := by simp
    have hpow1 : (Fintype.card F : ℝ) ^ (((2 : ℝ) - 1) / 2) = Real.sqrt (Fintype.card F) := by
      rw [Real.sqrt_eq_rpow]
      congr 1
      norm_num
    rw [hpow0, hpow1, mul_one, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at href
    set g := Nat.gcd 3 (Fintype.card F - 1)
    have hg_cases : g = 1 ∨ g = 3 :=
      (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_left 3 (Fintype.card F - 1))
    have hbal_sub : MulChar.balancedDiagonalTupleFinset F (fun _ : Fin 2 ↦ 3) ⊆
        MulChar.diagonalTupleFinset F (fun _ : Fin 2 ↦ 3) := filter_subset _ _
    have hsdiff_card : (MulChar.diagonalTupleFinset F (fun _ : Fin 2 ↦ 3) \
        MulChar.balancedDiagonalTupleFinset F (fun _ : Fin 2 ↦ 3)).card =
        (MulChar.diagonalTupleFinset F (fun _ : Fin 2 ↦ 3)).card -
          (MulChar.balancedDiagonalTupleFinset F (fun _ : Fin 2 ↦ 3)).card := by
      rw [card_sdiff, inter_eq_left.mpr hbal_sub]
    have hdiag_card : (MulChar.diagonalTupleFinset F (fun _ : Fin 2 ↦ 3)).card = (g - 1) ^ 2 := by
      rw [MulChar.diagonalTupleFinset_def, Fintype.card_piFinset, Fin.prod_univ_two,
        MulChar.card_nontrivialTorsionFinset F (by decide : 0 < 3), sq]
    have hbal_card : (MulChar.balancedDiagonalTupleFinset F (fun _ : Fin 2 ↦ 3)).card =
        Nat.balancedZeroSumCount g 2 :=
      MulChar.card_balancedDiagonalTupleFinset_const F (by decide : 0 < 3)
    rw [hsdiff_card, hdiag_card, hbal_card] at href
    rcases hg_cases with hg1 | hg3
    · have hbal0 : Nat.balancedZeroSumCount g 2 = 0 := by
        simp [hg1, Nat.balancedZeroSumCount_of_le_one]
      rw [hbal0, hg1] at href
      simp only [Nat.reduceSub, zero_pow two_ne_zero, Nat.cast_zero, zero_mul, add_zero,
        abs_nonpos_iff, sub_eq_zero] at href
      have hnonneg : 0 ≤ 2 * Real.sqrt (Fintype.card F) + 2 := by positivity
      linarith
    · have hbal2 : Nat.balancedZeroSumCount g 2 = 2 := by
        rw [hg3]
        decide
      rw [hbal2, hg3] at href
      norm_num at href
      linarith [(abs_le.mp href).1]

end CubicSums

/-! ### 4. Concrete non-vacuity witnesses -/

section Examples

example :
    ((univ.filter fun p : ZMod 5 × ZMod 5 ↦ p.1 ^ 2 + p.2 ^ 2 = 0).card : ℤ) = 9 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hchar : ringChar (ZMod 5) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  have h1 := card_quadraticDiagonal_eq hchar (one_ne_zero : (1 : ZMod 5) ≠ 0)
    (one_ne_zero : (1 : ZMod 5) ≠ 0) 0
  have hsq : IsSquare (-1 : ZMod 5) := ⟨2, by decide⟩
  have hchi : quadraticChar (ZMod 5) (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (by decide : (-1 : ZMod 5) ≠ 0)).mpr hsq
  simpa [ZMod.card, hchi] using h1

example [Fact (Nat.Prime 2)] [Fintype (GaloisField 2 2)] [DecidableEq (GaloisField 2 2)] :
    ∑ c : GaloisField 2 2,
      (_root_.FiniteField.traceAddChar 2 (GaloisField 2 2)).mulShift 1 (c ^ 2 + c) = 4 := by
  have h := sum_addChar_comp_quadratic_even (F := GaloisField 2 2) 1 1 1 0
  have hcond : (1 : GaloisField 2 2) * 1 + 1 ^ 2 * 1 ^ 2 = 0 := by
    simpa [one_add_one_eq_two] using CharTwo.two_eq_zero (R := GaloisField 2 2)
  rw [ite_eq_left hcond] at h
  simpa [← Nat.card_eq_fintype_card, GaloisField.card 2 2 two_ne_zero] using h

end Examples

end PaperLib.FiniteField
