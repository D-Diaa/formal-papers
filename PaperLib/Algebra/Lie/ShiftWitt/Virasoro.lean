/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.ShiftWitt.Basic

/-!
# Shifted Schwinger 2-Cocycle, Shift-Twisted Virasoro Extension, and Non-Coboundary

This module constructs the shifted Schwinger `2`-cocycle
`LieAlgebra.ShiftWitt.schwingerTwoCocycle R g` on
`LieAlgebra.ShiftWitt R (ℤ → R) (LieAlgebra.ShiftWitt.intShiftAction R) g` with values in
`TrivialLieModule R _ (ℤ → R)`, its central extension `LieAlgebra.ShiftVirasoro R g c`,
functoriality under Lie equivalences, central charge rescaling, and integer translations, and the
exact comparison with the division-free Gelfand–Fuks `2`-cocycle `FormalWitt.gelfandFuksForm R` at
`g(k) = (k : R)` and vacuum cutoff `s = 0`, proving that `schwingerTwoCocycle R (wittWeight R)` is
a non-coboundary over every nontrivial commutative ring `R`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `LieAlgebra.ShiftWitt.schwingerCell`, `LieAlgebra.ShiftWitt.schwingerForm`,
  `LieAlgebra.ShiftWitt.schwingerTwoCochain`, `LieAlgebra.ShiftWitt.schwingerTwoCocycle`: shifted
  Schwinger `2`-cocycle with values in `ℤ → R`.
* `LieAlgebra.ShiftVirasoro`, `LieAlgebra.ShiftVirasoro.proj`, `LieAlgebra.ShiftVirasoro.incl`,
  `LieAlgebra.ShiftVirasoro.map`, `LieAlgebra.ShiftVirasoro.mapEquiv`,
  `LieAlgebra.ShiftVirasoro.scaleChargeEquiv`, `LieAlgebra.ShiftVirasoro.translateEquiv`: central
  extension and functorial equivalences.

## Main results

* `LieAlgebra.ShiftWitt.schwingerForm_self`, `LieAlgebra.ShiftWitt.schwingerForm_swap`,
  `LieAlgebra.ShiftWitt.schwingerForm_jacobi`: alternating, skew-symmetric, and cyclic
  `2`-cocycle properties of `schwingerForm`.
* `LieAlgebra.ShiftVirasoro.proj_surjective`, `LieAlgebra.ShiftVirasoro.incl_injective`,
  `LieAlgebra.ShiftVirasoro.range_incl_eq_ker_proj`, `LieAlgebra.ShiftVirasoro.incl_mem_center`:
  central exact sequence properties of `ShiftVirasoro R g c`.
* `LieAlgebra.ShiftWitt.schwingerForm_wittWeight_gen_zero`,
  `LieAlgebra.ShiftWitt.schwingerTwoCocycle_wittWeight_mem_range_d₁₂_iff`,
  `LieAlgebra.ShiftWitt.schwingerTwoCocycle_wittWeight_notMem_range_d₁₂`,
  `LieAlgebra.ShiftWitt.not_exists_shiftVirasoro_section_wittWeight`: comparison with
  `FormalWitt.gelfandFuksForm R` and universal non-coboundary / non-splitting theorems (with `ℤ` and
  `ℚ` specializations).

## References

* I. M. Gel'fand and D. B. Fuks, *Cohomology of the Lie algebra of vector fields on the circle*,
  Funct. Anal. Appl. **2** (1968), 342–343.
* V. G. Kac and A. K. Raina, *Bombay Lectures on Highest Weight Representations of Infinite
  Dimensional Lie Algebras*, Advanced Series in Mathematical Physics, vol. 2, World Scientific,
  1987.
-/

public section

noncomputable section

open LieModule.Cohomology

namespace LieAlgebra

namespace ShiftWitt

section SchwingerCocycle

variable (R : Type*) [CommRing R]

/-- Mode-level `R`-bilinear cell defining the shifted Schwinger `2`-cocycle on
`ShiftWitt R (ℤ → R) (intShiftAction R) g` with values in `ℤ → R`. -/
@[expose]
def schwingerCell (g : ℤ → R) (m n : ℤ) : (ℤ → R) →ₗ[R] (ℤ → R) →ₗ[R] (ℤ → R) :=
  let w (ϕ ψ : ℤ → R) (s : ℤ) : R :=
    if m + n = 0 then
      (if 0 < m then
        -∑ j ∈ Finset.range m.toNat, ψ (s + j) * ϕ (s + j - m) * g (s + j) * g (s + j - m)
      else if 0 < n then
        ∑ j ∈ Finset.range n.toNat, ϕ (s + j) * ψ (s + j - n) * g (s + j) * g (s + j - n)
      else 0)
    else 0
  LinearMap.mk₂ R w
    (fun ϕ₁ ϕ₂ ψ ↦ funext fun s ↦ by
      dsimp only [w]; simp only [Pi.add_apply]
      split_ifs
      · simp only [mul_add, add_mul, Finset.sum_add_distrib, neg_add]
      · simp only [add_mul, Finset.sum_add_distrib]
      · simp
      · simp)
    (fun r ϕ ψ ↦ funext fun s ↦ by
      dsimp only [w]; simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs
      · rw [mul_neg, Finset.mul_sum]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ by ring)
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      · simp
      · simp)
    (fun ϕ ψ₁ ψ₂ ↦ funext fun s ↦ by
      dsimp only [w]; simp only [Pi.add_apply]
      split_ifs
      · simp only [add_mul, Finset.sum_add_distrib, neg_add]
      · simp only [mul_add, add_mul, Finset.sum_add_distrib]
      · simp
      · simp)
    (fun r ϕ ψ ↦ funext fun s ↦ by
      dsimp only [w]; simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs
      · rw [mul_neg, Finset.mul_sum]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ by ring)
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      · simp
      · simp)

/-- The shifted Schwinger `R`-bilinear form on `ShiftWitt R (ℤ → R) (intShiftAction R) g`
with values in `ℤ → R`. -/
@[expose]
def schwingerForm (g : ℤ → R) :
    ShiftWitt R (ℤ → R) (intShiftAction R) g →ₗ[R]
      ShiftWitt R (ℤ → R) (intShiftAction R) g →ₗ[R] (ℤ → R) :=
  liftBilin (T := intShiftAction R) (g := g) (schwingerCell R g)

/-- Mode evaluation of `ShiftWitt.schwingerForm R g` on generators `(gen ϕ m, gen ψ n)` at
vacuum cutoff `s : ℤ`. -/
@[simp, grind =]
theorem schwingerForm_gen (g : ℤ → R) (ϕ ψ : ℤ → R) (m n s : ℤ) :
    schwingerForm R g (gen ϕ m) (gen ψ n) s =
      if m + n = 0 then
        (if 0 < m then
          -∑ j ∈ Finset.range m.toNat, ψ (s + j) * ϕ (s + j - m) * g (s + j) * g (s + j - m)
        else if 0 < n then
          ∑ j ∈ Finset.range n.toNat, ϕ (s + j) * ψ (s + j - n) * g (s + j) * g (s + j - n)
        else 0)
      else 0 := by
  rw [schwingerForm, liftBilin_gen]; rfl

private lemma schwingerForm_gen_self (g : ℤ → R) (ϕ : ℤ → R) (m : ℤ) :
    schwingerForm R g (gen ϕ m) (gen ϕ m) = 0 := by
  ext s
  rw [schwingerForm_gen, Pi.zero_apply]
  split_ifs with h1 h2 <;> first | omega | rfl

private lemma schwingerForm_gen_add_symm (g : ℤ → R) (ϕ ψ : ℤ → R) (m n : ℤ) :
    schwingerForm R g (gen ϕ m) (gen ψ n) + schwingerForm R g (gen ψ n) (gen ϕ m) = 0 := by
  ext s
  simp only [Pi.add_apply, Pi.zero_apply, schwingerForm_gen]
  by_cases hmn : m + n = 0
  · have hnm : n + m = 0 := by omega
    rw [ite_eq_left hmn, ite_eq_left hnm]
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · have hn : 0 < n := by omega
      rw [ite_eq_right (not_lt.mpr hm.le), ite_eq_left hn, ite_eq_left hn, add_neg_cancel]
    · obtain rfl : n = 0 := by omega
      simp
    · have hn : ¬ 0 < n := by omega
      rw [ite_eq_left hm, ite_eq_right hn, ite_eq_left hm, neg_add_cancel]
  · have hnm : ¬ n + m = 0 := by omega
    rw [ite_eq_right hmn, ite_eq_right hnm, add_zero]

private lemma schwingerForm_add_symm (g : ℤ → R)
    (x y : ShiftWitt R (ℤ → R) (intShiftAction R) g) :
    schwingerForm R g x y + schwingerForm R g y x = 0 := by
  induction x using induction_on with
  | zero => simp
  | gen ϕ m =>
    induction y using induction_on with
    | zero => simp
    | gen ψ n => exact schwingerForm_gen_add_symm R g ϕ ψ m n
    | add y₁ y₂ ih₁ ih₂ =>
      simp only [map_add, LinearMap.add_apply] at ih₁ ih₂ ⊢
      have h0 : (((schwingerForm R g) (gen ϕ m)) y₁ + ((schwingerForm R g) y₁) (gen ϕ m)) +
          (((schwingerForm R g) (gen ϕ m)) y₂ + ((schwingerForm R g) y₂) (gen ϕ m)) = 0 := by
        rw [ih₁, ih₂, add_zero]
      rw [← h0]; abel
  | add x₁ x₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply] at ih₁ ih₂ ⊢
    have h0 : (((schwingerForm R g) x₁) y + ((schwingerForm R g) y) x₁) +
        (((schwingerForm R g) x₂) y + ((schwingerForm R g) y) x₂) = 0 := by
      rw [ih₁, ih₂, add_zero]
    rw [← h0]; abel

/-- Alternating property of `schwingerForm`: `schwingerForm R g x x = 0` for all `x`. -/
@[simp, grind =]
theorem schwingerForm_self (g : ℤ → R) (x : ShiftWitt R (ℤ → R) (intShiftAction R) g) :
    schwingerForm R g x x = 0 := by
  induction x using induction_on with
  | zero => simp
  | gen ϕ m => exact schwingerForm_gen_self R g ϕ m
  | add x₁ x₂ ih₁ ih₂ =>
    have hsym := schwingerForm_add_symm R g x₁ x₂
    simp only [map_add, LinearMap.add_apply] at ih₁ ih₂ hsym ⊢
    have h0 : ((schwingerForm R g) x₁) x₁ + ((schwingerForm R g) x₂) x₂ +
        (((schwingerForm R g) x₁) x₂ + ((schwingerForm R g) x₂) x₁) = 0 := by
      rw [ih₁, ih₂, hsym, add_zero, add_zero]
    rw [← h0]; abel

/-- Skew-symmetry of `schwingerForm`: `schwingerForm R g x y = -schwingerForm R g y x`. -/
theorem schwingerForm_swap (g : ℤ → R) (x y : ShiftWitt R (ℤ → R) (intShiftAction R) g) :
    schwingerForm R g x y = -schwingerForm R g y x :=
  eq_neg_of_add_eq_zero_left (schwingerForm_add_symm R g x y)

private def segSum (H : ℤ → R) (L a b : ℤ) : R :=
  (∑ r ∈ Finset.Ico L b, H r) - (∑ r ∈ Finset.Ico L a, H r)

private lemma segSum_refl (H : ℤ → R) (L a : ℤ) : segSum R H L a a = 0 := sub_self _

private lemma segSum_trans (H : ℤ → R) (L a b c : ℤ) :
    segSum R H L a b + segSum R H L b c = segSum R H L a c := by
  unfold segSum; ring

private lemma segSum_weaken_lower (H : ℤ → R) {L₁ L₂ a b : ℤ}
    (hL : L₁ ≤ L₂) (ha : L₂ ≤ a) (hb : L₂ ≤ b) :
    segSum R H L₁ a b = segSum R H L₂ a b := by
  have hcon : ∀ u : ℤ, L₂ ≤ u → ∑ r ∈ Finset.Ico L₁ u, H r =
      (∑ r ∈ Finset.Ico L₁ L₂, H r) + (∑ r ∈ Finset.Ico L₂ u, H r) := by
    intro u hu
    rw [← Finset.Ico_union_Ico_eq_Ico hL hu,
      Finset.sum_union (Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦ by
        rw [Finset.mem_Ico] at hr₁ hr₂; omega)]
  unfold segSum; rw [hcon b hb, hcon a ha]; ring

private lemma segSum_shift (H : ℤ → R) (L a b c : ℤ) :
    segSum R (fun r ↦ H (r + c)) L a b = segSum R H (L + c) (a + c) (b + c) := by
  have hshift : ∀ u : ℤ,
      ∑ r ∈ Finset.Ico L u, H (r + c) = ∑ r ∈ Finset.Ico (L + c) (u + c), H r := by
    intro u
    refine Finset.sum_bij (fun r _ ↦ r + c) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Ico] at hr ⊢; omega
    · intro r₁ _ r₂ _ h; omega
    · intro r hr; rw [Finset.mem_Ico] at hr; exact ⟨r - c, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro _ _; rfl
  unfold segSum
  rw [hshift b, hshift a]

private lemma schwingerForm_gen_eq_segSum (g : ℤ → R) (α β : ℤ → R) {k n : ℤ}
    (hkn : k + n = 0) (s : ℤ) :
    schwingerForm R g (gen α k) (gen β n) s =
      segSum R (fun r ↦ β r * α (r - k) * g r * g (r - k)) (min s (s + k)) (s + k) s := by
  obtain rfl : n = -k := by omega
  rw [schwingerForm_gen, ite_eq_left hkn]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hnk : ¬ 0 < k := not_lt.mpr hk.le
    have hpos : 0 < -k := by omega
    rw [ite_eq_right hnk, ite_eq_left hpos, min_eq_right (by omega : s + k ≤ s)]
    unfold segSum
    rw [Finset.Ico_self, Finset.sum_empty, sub_zero]
    refine Finset.sum_bij (M := R) (s := Finset.range (-k).toNat) (t := Finset.Ico (s + k) s)
      (fun (j : ℕ) _ ↦ s + k + (j : ℤ)) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
    · intro j₁ _ j₂ _ h; omega
    · intro r hr
      rw [Finset.mem_Ico] at hr
      refine ⟨(r - (s + k)).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · omega
    · intro j _
      rw [show s + k + (j : ℤ) - k = s + (j : ℤ) by omega,
        show s + (j : ℤ) - -k = s + k + (j : ℤ) by omega]
      ring
  · simp [segSum_refl]
  · rw [ite_eq_left hk, min_eq_left (by omega : s ≤ s + k)]
    unfold segSum
    rw [Finset.Ico_self, Finset.sum_empty, zero_sub]
    refine congrArg Neg.neg (Finset.sum_bij
      (fun (j : ℕ) (_ : j ∈ Finset.range k.toNat) ↦ s + (j : ℤ)) ?_ ?_ ?_ ?_)
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
    · intro j₁ _ j₂ _ h; omega
    · intro r hr
      rw [Finset.mem_Ico] at hr
      refine ⟨(r - s).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · omega
    · intro _ _; rfl

private lemma schwingerForm_gen_segSum_shifted (g : ℤ → R) (α β : ℤ → R) {k n : ℤ}
    (hkn : k + n = 0) (s c L₀ : ℤ) (hc : L₀ ≤ s + k + c ∧ L₀ ≤ s + c) :
    schwingerForm R g (gen α k) (gen β n) s =
      segSum R (fun q ↦ β (q - c) * α (q - c - k) * g (q - c) * g (q - c - k))
        L₀ (s + k + c) (s + c) := by
  have h1 : L₀ - c ≤ min s (s + k) := le_min (by omega) (by omega)
  have hfun : (fun r ↦ β r * α (r - k) * g r * g (r - k)) =
      (fun r ↦ β (r + c - c) * α (r + c - c - k) * g (r + c - c) * g (r + c - c - k)) := by
    funext r; rw [add_sub_cancel_right]
  rw [schwingerForm_gen_eq_segSum R g α β hkn s,
    ← segSum_weaken_lower R _ h1 (by omega) (by omega)]
  conv_lhs => rw [hfun]
  rw [segSum_shift R (fun q ↦ β (q - c) * α (q - c - k) * g (q - c) * g (q - c - k))
    (L₀ - c) (s + k) s c, sub_add_cancel]

private lemma schwingerForm_jacobi_gen (g : ℤ → R) (ϕ ψ χ : ℤ → R) (m n p : ℤ) :
    schwingerForm R g ⁅(gen ϕ m : ShiftWitt R (ℤ → R) (intShiftAction R) g), gen ψ n⁆ (gen χ p) +
      schwingerForm R g ⁅(gen ψ n : ShiftWitt R (ℤ → R) (intShiftAction R) g), gen χ p⁆ (gen ϕ m) +
      schwingerForm R g ⁅(gen χ p : ShiftWitt R (ℤ → R) (intShiftAction R) g), gen ϕ m⁆ (gen ψ n) =
      0 := by
  ext s
  simp only [Pi.add_apply, Pi.zero_apply]
  by_cases hsum : m + n + p = 0
  · -- Step 1: Choose a common lower cutoff `L₀` and normalized summands `Φ₁`, `Φ₂`.
    let M : ℤ := |m| + |n| + |p|
    have hm_abs : -M ≤ m ∧ m ≤ M := by
      have := neg_abs_le m; have := le_abs_self m; have := abs_nonneg n; have := abs_nonneg p
      dsimp only [M]; omega
    have hn_abs : -M ≤ n ∧ n ≤ M := by
      have := neg_abs_le n; have := le_abs_self n; have := abs_nonneg m; have := abs_nonneg p
      dsimp only [M]; omega
    have hp_abs : -M ≤ p ∧ p ≤ M := by
      have := neg_abs_le p; have := le_abs_self p; have := abs_nonneg m; have := abs_nonneg n
      dsimp only [M]; omega
    let L₀ : ℤ := s - 2 * M - 1
    let Φ₁ : ℤ → R := fun q ↦ ϕ q * ψ (q + m) * χ (q - p) * g q * g (q + m) * g (q - p)
    let Φ₂ : ℤ → R := fun q ↦ ψ q * ϕ (q + n) * χ (q - p) * g q * g (q + n) * g (q - p)
    have hL₀ : ∀ a : ℤ, -2 * M ≤ a - s → L₀ ≤ a := fun a ha ↦ by dsimp only [L₀]; omega
    -- Step 2: Express each cyclic bracket pair as a telescopic `segSum` difference.
    have hbr : ∀ (α β γ : ℤ → R) (u v w c₁ c₂ : ℤ), u + v + w = 0 →
        L₀ ≤ s + (u + v) + c₁ → L₀ ≤ s + c₁ → L₀ ≤ s + (u + v) + c₂ → L₀ ≤ s + c₂ →
        (∀ q, γ (q - c₁) * (α * shift (intShiftAction R) u β * shift (intShiftAction R) u g)
          (q - c₁ - (u + v)) * g (q - c₁) * g (q - c₁ - (u + v)) = Φ₁ q) →
        (∀ q, γ (q - c₂) * (β * shift (intShiftAction R) v α * shift (intShiftAction R) v g)
          (q - c₂ - (u + v)) * g (q - c₂) * g (q - c₂ - (u + v)) = Φ₂ q) →
        schwingerForm R g ⁅(gen α u : ShiftWitt R (ℤ → R) (intShiftAction R) g), gen β v⁆
          (gen γ w) s =
        segSum R Φ₁ L₀ (s + (u + v) + c₁) (s + c₁) -
          segSum R Φ₂ L₀ (s + (u + v) + c₂) (s + c₂) := by
      intro α β γ u v w c₁ c₂ huv h1a h1b h2a h2b h₁ h₂
      rw [lie_gen, gen_sub_left, map_sub, LinearMap.sub_apply, Pi.sub_apply,
        schwingerForm_gen_segSum_shifted R g _ γ (by omega) s c₁ L₀ ⟨h1a, h1b⟩,
        schwingerForm_gen_segSum_shifted R g _ γ (by omega) s c₂ L₀ ⟨h2a, h2b⟩,
        funext h₁, funext h₂]
    have ht1 := hbr ϕ ψ χ m n p p p hsum (hL₀ _ (by omega)) (hL₀ _ (by omega))
      (hL₀ _ (by omega)) (hL₀ _ (by omega))
      (fun q ↦ by simp only [Φ₁, Pi.mul_apply, shift_intShiftAction_apply,
        show q - p - (m + n) = q by omega]; ring)
      (fun q ↦ by simp only [Φ₂, Pi.mul_apply, shift_intShiftAction_apply,
        show q - p - (m + n) = q by omega]; ring)
    have ht2 := hbr ψ χ ϕ n p m 0 (-n) (by omega) (hL₀ _ (by omega)) (hL₀ _ (by omega))
      (hL₀ _ (by omega)) (hL₀ _ (by omega))
      (fun q ↦ by simp only [Φ₁, sub_zero, Pi.mul_apply, shift_intShiftAction_apply,
        show q - (n + p) = q + m by omega, show q + m + n = q - p by omega]; ring)
      (fun q ↦ by simp only [Φ₂, sub_neg_eq_add, Pi.mul_apply, shift_intShiftAction_apply,
        show q + n - (n + p) = q - p by omega, show q - p + p = q by omega]; ring)
    have ht3 := hbr χ ϕ ψ p m n (-m) 0 (by omega) (hL₀ _ (by omega)) (hL₀ _ (by omega))
      (hL₀ _ (by omega)) (hL₀ _ (by omega))
      (fun q ↦ by simp only [Φ₁, sub_neg_eq_add, Pi.mul_apply, shift_intShiftAction_apply,
        show q + m - (p + m) = q - p by omega, show q - p + p = q by omega]; ring)
      (fun q ↦ by simp only [Φ₂, sub_zero, Pi.mul_apply, shift_intShiftAction_apply,
        show q - (p + m) = q + n by omega, show q + n + m = q - p by omega]; ring)
    rw [show s + (m + n) + p = s by omega] at ht1
    rw [add_zero, show s + (n + p) = s - m by omega, show s - m + -n = s + p by omega,
      show s + -n = s - n by omega, add_zero] at ht2
    rw [add_zero, show s + (p + m) + -m = s + p by omega, show s + -m = s - m by omega,
      show s + (p + m) = s - n by omega, add_zero] at ht3
    -- Step 3: Telescope the three `Φ₁` segments and three `Φ₂` segments to `0`.
    rw [ht1, ht2, ht3]
    have hc1 := segSum_trans R Φ₁ L₀ s (s + p) (s - m)
    have hc1' := segSum_trans R Φ₁ L₀ s (s - m) s
    rw [segSum_refl] at hc1'
    have hc2 := segSum_trans R Φ₂ L₀ s (s + p) (s - n)
    have hc2' := segSum_trans R Φ₂ L₀ s (s - n) s
    rw [segSum_refl] at hc2'
    linear_combination hc1 + hc1' - hc2 - hc2'
  · simp only [lie_gen, gen_sub_left, map_sub, LinearMap.sub_apply, Pi.sub_apply,
      schwingerForm_gen, ite_eq_right (by omega : m + n + p ≠ 0),
      ite_eq_right (by omega : n + p + m ≠ 0), ite_eq_right (by omega : p + m + n ≠ 0),
      sub_self, add_zero]

/-- **2-Cocycle identity** for `schwingerForm`: for all `x, y, z` in
`ShiftWitt R (ℤ → R) (intShiftAction R) g`,
`schwingerForm R g ⁅x, y⁆ z + schwingerForm R g ⁅y, z⁆ x + schwingerForm R g ⁅z, x⁆ y = 0`. -/
theorem schwingerForm_jacobi (g : ℤ → R)
    (x y z : ShiftWitt R (ℤ → R) (intShiftAction R) g) :
    schwingerForm R g ⁅x, y⁆ z + schwingerForm R g ⁅y, z⁆ x + schwingerForm R g ⁅z, x⁆ y = 0 := by
  induction x using induction_on with
  | zero => simp
  | gen ϕ m =>
    induction y using induction_on with
    | zero => simp
    | gen ψ n =>
      induction z using induction_on with
      | zero => simp
      | gen χ p => exact schwingerForm_jacobi_gen R g ϕ ψ χ m n p
      | add z₁ z₂ ih₁ ih₂ =>
        let u : ShiftWitt R (ℤ → R) (intShiftAction R) g := gen ϕ m
        let v : ShiftWitt R (ℤ → R) (intShiftAction R) g := gen ψ n
        have hstep : schwingerForm R g ⁅u, v⁆ (z₁ + z₂) + schwingerForm R g ⁅v, z₁ + z₂⁆ u +
            schwingerForm R g ⁅z₁ + z₂, u⁆ v =
            (schwingerForm R g ⁅u, v⁆ z₁ + schwingerForm R g ⁅v, z₁⁆ u +
              schwingerForm R g ⁅z₁, u⁆ v) +
            (schwingerForm R g ⁅u, v⁆ z₂ + schwingerForm R g ⁅v, z₂⁆ u +
              schwingerForm R g ⁅z₂, u⁆ v) := by
          simp only [lie_add, add_lie, map_add, LinearMap.add_apply]; abel
        rw [hstep, ih₁, ih₂, add_zero]
    | add y₁ y₂ ih₁ ih₂ =>
      let u : ShiftWitt R (ℤ → R) (intShiftAction R) g := gen ϕ m
      have hstep : schwingerForm R g ⁅u, y₁ + y₂⁆ z + schwingerForm R g ⁅y₁ + y₂, z⁆ u +
          schwingerForm R g ⁅z, u⁆ (y₁ + y₂) =
          (schwingerForm R g ⁅u, y₁⁆ z + schwingerForm R g ⁅y₁, z⁆ u +
            schwingerForm R g ⁅z, u⁆ y₁) +
          (schwingerForm R g ⁅u, y₂⁆ z + schwingerForm R g ⁅y₂, z⁆ u +
            schwingerForm R g ⁅z, u⁆ y₂) := by
        simp only [lie_add, add_lie, map_add, LinearMap.add_apply]; abel
      rw [hstep, ih₁, ih₂, add_zero]
  | add x₁ x₂ ih₁ ih₂ =>
    have hstep : schwingerForm R g ⁅x₁ + x₂, y⁆ z + schwingerForm R g ⁅y, z⁆ (x₁ + x₂) +
        schwingerForm R g ⁅z, x₁ + x₂⁆ y =
        (schwingerForm R g ⁅x₁, y⁆ z + schwingerForm R g ⁅y, z⁆ x₁ +
          schwingerForm R g ⁅z, x₁⁆ y) +
        (schwingerForm R g ⁅x₂, y⁆ z + schwingerForm R g ⁅y, z⁆ x₂ +
          schwingerForm R g ⁅z, x₂⁆ y) := by
      simp only [lie_add, add_lie, map_add, LinearMap.add_apply]; abel
    rw [hstep, ih₁, ih₂, add_zero]

/-- The shifted Schwinger `2`-cochain on `ShiftWitt R (ℤ → R) (intShiftAction R) g` with values
in `TrivialLieModule R (ShiftWitt R (ℤ → R) (intShiftAction R) g) (ℤ → R)`. -/
@[expose]
def schwingerTwoCochain (g : ℤ → R) :
    twoCochain R (ShiftWitt R (ℤ → R) (intShiftAction R) g)
      (TrivialLieModule R (ShiftWitt R (ℤ → R) (intShiftAction R) g) (ℤ → R)) where
  val := (schwingerForm R g).compr₂
    (TrivialLieModule.equiv R (ShiftWitt R (ℤ → R) (intShiftAction R) g) (ℤ → R)).symm.toLinearMap
  property := mem_twoCochain_iff.mpr fun x ↦ by
    rw [LinearMap.compr₂_apply, schwingerForm_self, map_zero]

/-- Evaluating `schwingerTwoCochain R g` on `(x, y)` embeds `schwingerForm R g x y` into
`TrivialLieModule R _ (ℤ → R)`. -/
@[simp, grind =]
lemma schwingerTwoCochain_apply (g : ℤ → R)
    (x y : ShiftWitt R (ℤ → R) (intShiftAction R) g) :
    schwingerTwoCochain R g x y =
      (TrivialLieModule.equiv R (ShiftWitt R (ℤ → R) (intShiftAction R) g) (ℤ → R)).symm
        (schwingerForm R g x y) := rfl

/-- The shifted Schwinger `2`-cocycle in
`twoCocycle R (ShiftWitt R (ℤ → R) (intShiftAction R) g) (TrivialLieModule R _ (ℤ → R))`. -/
@[expose]
def schwingerTwoCocycle (g : ℤ → R) :
    twoCocycle R (ShiftWitt R (ℤ → R) (intShiftAction R) g)
      (TrivialLieModule R (ShiftWitt R (ℤ → R) (intShiftAction R) g) (ℤ → R)) where
  val := schwingerTwoCochain R g
  property := by
    rw [mem_twoCocycle_iff_of_trivial]
    intro x y z
    apply (TrivialLieModule.equiv R (ShiftWitt R (ℤ → R) (intShiftAction R) g) (ℤ → R)).injective
    simp only [schwingerTwoCochain_apply, map_add, LinearEquiv.apply_symm_apply]
    have hjac := schwingerForm_jacobi R g x y z
    have h1 := schwingerForm_swap R g x ⁅y, z⁆
    have h2 : schwingerForm R g y ⁅x, z⁆ = schwingerForm R g ⁅z, x⁆ y := by
      rw [schwingerForm_swap R g y ⁅x, z⁆, ← lie_skew z x, map_neg, LinearMap.neg_apply]
    linear_combination -hjac + h1 - h2

/-- Underlying `2`-cochain of `schwingerTwoCocycle R g`. -/
@[simp, grind =]
lemma coe_schwingerTwoCocycle (g : ℤ → R) :
    (schwingerTwoCocycle R g).val = schwingerTwoCochain R g := rfl

/-- Evaluating `(schwingerTwoCocycle R g).val` on `(x, y)` embeds `schwingerForm R g x y` into
`TrivialLieModule R _ (ℤ → R)`. -/
@[grind =]
lemma schwingerTwoCocycle_apply (g : ℤ → R)
    (x y : ShiftWitt R (ℤ → R) (intShiftAction R) g) :
    (schwingerTwoCocycle R g).val x y =
      (TrivialLieModule.equiv R (ShiftWitt R (ℤ → R) (intShiftAction R) g) (ℤ → R)).symm
        (schwingerForm R g x y) := rfl

end SchwingerCocycle

end ShiftWitt

/-- The **shift-twisted Virasoro central extension** `ShiftVirasoro R g c` of
`ShiftWitt R (ℤ → R) (intShiftAction R) g` by `TrivialLieModule R _ (ℤ → R)` at central charge
`c : R`, sheared by `c • ShiftWitt.schwingerTwoCocycle R g`. -/
abbrev ShiftVirasoro (R : Type*) [CommRing R] (g : ℤ → R) (c : R) :=
  LieAlgebra.ofTwoCocycle (c • ShiftWitt.schwingerTwoCocycle R g)

namespace ShiftVirasoro

variable (R : Type*) [CommRing R]

/-- Canonical surjective `R`-Lie algebra projection
`ShiftVirasoro R g c →ₗ⁅R⁆ ShiftWitt R (ℤ → R) (intShiftAction R) g`. -/
@[expose]
def proj (g : ℤ → R) (c : R) :
    ShiftVirasoro R g c →ₗ⁅R⁆ ShiftWitt R (ℤ → R) (ShiftWitt.intShiftAction R) g :=
  LieAlgebra.ofTwoCocycle.proj (c • ShiftWitt.schwingerTwoCocycle R g)

/-- Definitional unfolding of `ShiftVirasoro.proj`. -/
lemma proj_def (g : ℤ → R) (c : R) :
    proj R g c = LieAlgebra.ofTwoCocycle.proj (c • ShiftWitt.schwingerTwoCocycle R g) := rfl

/-- Surjectivity of `ShiftVirasoro.proj R g c`. -/
theorem proj_surjective (g : ℤ → R) (c : R) : Function.Surjective (proj R g c) :=
  LieAlgebra.ofTwoCocycle.proj_surjective (c • ShiftWitt.schwingerTwoCocycle R g)

/-- Canonical central `R`-Lie algebra inclusion
`TrivialLieModule R _ (ℤ → R) →ₗ⁅R⁆ ShiftVirasoro R g c`. -/
@[expose]
def incl (g : ℤ → R) (c : R) :
    TrivialLieModule R (ShiftWitt R (ℤ → R) (ShiftWitt.intShiftAction R) g) (ℤ → R) →ₗ⁅R⁆
      ShiftVirasoro R g c where
  toFun z := LieAlgebra.ofProd (c • ShiftWitt.schwingerTwoCocycle R g) (0, z)
  map_add' _ _ := by simp [← LieAlgebra.of_add]
  map_smul' _ _ := by simp [← LieAlgebra.of_smul]
  map_lie' {_ _} := by simp [LieAlgebra.bracket_ofTwoCocycle, trivial_lie_zero]

/-- Evaluating `ShiftVirasoro.incl R g c z` gives `(0, z)` in `ShiftVirasoro R g c`. -/
@[simp, grind =]
lemma incl_apply (g : ℤ → R) (c : R)
    (z : TrivialLieModule R (ShiftWitt R (ℤ → R) (ShiftWitt.intShiftAction R) g) (ℤ → R)) :
    incl R g c z = LieAlgebra.ofProd (c • ShiftWitt.schwingerTwoCocycle R g) (0, z) := rfl

/-- Injectivity of `ShiftVirasoro.incl R g c`. -/
theorem incl_injective (g : ℤ → R) (c : R) : Function.Injective (incl R g c) :=
  fun _ _ h ↦ congrArg Prod.snd ((LieAlgebra.ofProd _).injective h)

private lemma range_incl_ofProd {L M : Type*} [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] (coc : twoCocycle R L (TrivialLieModule R L M))
    (i : TrivialLieModule R L M →ₗ⁅R⁆ LieAlgebra.ofTwoCocycle coc)
    (hi : ∀ z, i z = LieAlgebra.ofProd coc (0, z)) :
    i.range = (LieAlgebra.ofTwoCocycle.proj coc).ker := by
  ext v
  obtain ⟨⟨x, m⟩, rfl⟩ := (LieAlgebra.ofProd coc).surjective v
  change (LieAlgebra.ofProd coc) (x, m) ∈ i.range ↔
    (LieAlgebra.ofProd coc) (x, m) ∈ (LieAlgebra.ofTwoCocycle.proj coc).ker
  rw [LieHom.mem_range, LieAlgebra.ofTwoCocycle.mem_ker_proj, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨z, hz⟩
    rw [hi z] at hz
    exact congrArg Prod.fst ((LieAlgebra.ofProd coc).injective hz).symm
  · rintro rfl
    exact ⟨m, hi m⟩

private lemma incl_ofProd_mem_center {L M : Type*} [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] (coc : twoCocycle R L (TrivialLieModule R L M))
    (i : TrivialLieModule R L M →ₗ⁅R⁆ LieAlgebra.ofTwoCocycle coc)
    (hi : ∀ z, i z = LieAlgebra.ofProd coc (0, z)) (z : TrivialLieModule R L M) :
    i z ∈ center R (LieAlgebra.ofTwoCocycle coc) :=
  (LieModule.mem_maxTrivSubmodule R _ _ _).mpr fun v ↦ by
    obtain ⟨⟨x, m⟩, rfl⟩ := (LieAlgebra.ofProd coc).surjective v
    rw [hi z, LieAlgebra.bracket_ofTwoCocycle, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simp only [trivial_lie_zero L (TrivialLieModule R L M), lie_zero, map_zero, sub_zero, add_zero]
    exact LieAlgebra.of_zero coc

/-- Exactness `(incl R g c).range = (proj R g c).ker` for `ShiftVirasoro R g c`. -/
theorem range_incl_eq_ker_proj (g : ℤ → R) (c : R) :
    (incl R g c).range = (proj R g c).ker :=
  range_incl_ofProd R (c • ShiftWitt.schwingerTwoCocycle R g) (incl R g c) (fun _ ↦ rfl)

/-- Every element in the image of `ShiftVirasoro.incl R g c` is central in `ShiftVirasoro R g c`. -/
theorem incl_mem_center (g : ℤ → R) (c : R)
    (z : TrivialLieModule R (ShiftWitt R (ℤ → R) (ShiftWitt.intShiftAction R) g) (ℤ → R)) :
    incl R g c z ∈ center R (ShiftVirasoro R g c) :=
  incl_ofProd_mem_center R (c • ShiftWitt.schwingerTwoCocycle R g) (incl R g c) (fun _ ↦ rfl) z

/-- Functoriality of `ShiftVirasoro` along a Lie morphism `φ` on the quotient and a linear map `e`
on `ℤ → R` intertwining the scaled Schwinger `2`-cocycles. -/
@[expose]
def map {g₁ g₂ : ℤ → R} {c₁ c₂ : R}
    (φ : ShiftWitt R (ℤ → R) (ShiftWitt.intShiftAction R) g₁ →ₗ⁅R⁆
      ShiftWitt R (ℤ → R) (ShiftWitt.intShiftAction R) g₂)
    (e : (ℤ → R) →ₗ[R] (ℤ → R))
    (h : ∀ x y, c₂ • ShiftWitt.schwingerForm R g₂ (φ x) (φ y) =
      e (c₁ • ShiftWitt.schwingerForm R g₁ x y)) :
    ShiftVirasoro R g₁ c₁ →ₗ⁅R⁆ ShiftVirasoro R g₂ c₂ :=
  let e₁ := TrivialLieModule.equiv R (ShiftWitt R (ℤ → R) (ShiftWitt.intShiftAction R) g₁) (ℤ → R)
  let e₂ := TrivialLieModule.equiv R (ShiftWitt R (ℤ → R) (ShiftWitt.intShiftAction R) g₂) (ℤ → R)
  LieAlgebra.ofTwoCocycle.map
    (M' := TrivialLieModule R (ShiftWitt R (ℤ → R) (ShiftWitt.intShiftAction R) g₂) (ℤ → R))
    (c₁ • ShiftWitt.schwingerTwoCocycle R g₁) φ
    (e₂.symm.toLinearMap.comp (e.comp e₁.toLinearMap))
    (c₂ • ShiftWitt.schwingerTwoCocycle R g₂)
    fun x y ↦ e₂.injective (by
      change e₂ (c₂ • e₂.symm (ShiftWitt.schwingerForm R g₂ (φ x) (φ y))) =
        e₂ (e₂.symm (e (e₁ (c₁ • e₁.symm (ShiftWitt.schwingerForm R g₁ x y)))))
      rw [← e₂.symm.map_smul, e₂.apply_symm_apply, e₂.apply_symm_apply,
        ← e₁.symm.map_smul, e₁.apply_symm_apply]
      exact h x y)

/-- Functorial isomorphism of `ShiftVirasoro` along a Lie equivalence `φ` on the quotient and a
linear equivalence `e` on `ℤ → R` intertwining the scaled Schwinger `2`-cocycles. -/
@[expose]
def mapEquiv {g₁ g₂ : ℤ → R} {c₁ c₂ : R}
    (φ : ShiftWitt R (ℤ → R) (ShiftWitt.intShiftAction R) g₁ ≃ₗ⁅R⁆
      ShiftWitt R (ℤ → R) (ShiftWitt.intShiftAction R) g₂)
    (e : (ℤ → R) ≃ₗ[R] (ℤ → R))
    (h : ∀ x y, c₂ • ShiftWitt.schwingerForm R g₂ (φ x) (φ y) =
      e (c₁ • ShiftWitt.schwingerForm R g₁ x y)) :
    ShiftVirasoro R g₁ c₁ ≃ₗ⁅R⁆ ShiftVirasoro R g₂ c₂ :=
  let e₁ := TrivialLieModule.equiv R (ShiftWitt R (ℤ → R) (ShiftWitt.intShiftAction R) g₁) (ℤ → R)
  let e₂ := TrivialLieModule.equiv R (ShiftWitt R (ℤ → R) (ShiftWitt.intShiftAction R) g₂) (ℤ → R)
  LieAlgebra.ofTwoCocycle.mapEquiv
    (M' := TrivialLieModule R (ShiftWitt R (ℤ → R) (ShiftWitt.intShiftAction R) g₂) (ℤ → R))
    (c₁ • ShiftWitt.schwingerTwoCocycle R g₁) φ
    (e₁.trans (e.trans e₂.symm))
    (c₂ • ShiftWitt.schwingerTwoCocycle R g₂)
    fun x y ↦ e₂.injective (by
      change e₂ (c₂ • e₂.symm (ShiftWitt.schwingerForm R g₂ (φ x) (φ y))) =
        e₂ (e₂.symm (e (e₁ (c₁ • e₁.symm (ShiftWitt.schwingerForm R g₁ x y)))))
      rw [← e₂.symm.map_smul, e₂.apply_symm_apply, e₂.apply_symm_apply,
        ← e₁.symm.map_smul, e₁.apply_symm_apply]
      exact h x y)

/-- Rescaling the central charge by a unit `u : Rˣ` (`(u : R) * c₁ = c₂`) induces a Lie
isomorphism `ShiftVirasoro R g c₁ ≃ₗ⁅R⁆ ShiftVirasoro R g c₂`. -/
@[expose]
def scaleChargeEquiv (g : ℤ → R) {c₁ c₂ : R} (u : Rˣ) (hu : (u : R) * c₁ = c₂) :
    ShiftVirasoro R g c₁ ≃ₗ⁅R⁆ ShiftVirasoro R g c₂ :=
  mapEquiv R LieEquiv.refl (DistribMulAction.toLinearEquiv R (ℤ → R) u) fun x y ↦ by
    simp only [LieEquiv.refl_apply, DistribMulAction.toLinearEquiv_apply, Units.smul_def, ← hu,
      mul_smul]

private lemma intShiftAction_commute (a : ℤ) (m : ℤ) (ϕ : ℤ → R) :
    ShiftWitt.shift (ShiftWitt.intShiftAction R) a
        (ShiftWitt.shift (ShiftWitt.intShiftAction R) m ϕ) =
      ShiftWitt.shift (ShiftWitt.intShiftAction R) m
        (ShiftWitt.shift (ShiftWitt.intShiftAction R) a ϕ) := by
  ext k
  simp only [ShiftWitt.shift_intShiftAction_apply]
  exact congrArg ϕ (add_right_comm k a m)

private lemma schwingerForm_translate (g : ℤ → R) (a : ℤ)
    (u v : ShiftWitt R (ℤ → R) (ShiftWitt.intShiftAction R) g) :
    let Ta := ShiftWitt.shift (ShiftWitt.intShiftAction R) a
    ShiftWitt.schwingerForm R (Ta g)
        (ShiftWitt.mapAlgEquiv Ta (intShiftAction_commute R a) rfl u)
        (ShiftWitt.mapAlgEquiv Ta (intShiftAction_commute R a) rfl v) =
      Ta (ShiftWitt.schwingerForm R g u v) := by
  intro Ta
  induction u using ShiftWitt.induction_on with
  | zero => simp
  | gen ϕ m =>
    induction v using ShiftWitt.induction_on with
    | zero => simp
    | gen ψ n =>
      ext s
      rw [ShiftWitt.mapAlgEquiv_gen, ShiftWitt.mapAlgEquiv_gen, ShiftWitt.schwingerForm_gen]
      change _ = (ShiftWitt.schwingerForm R g (ShiftWitt.gen ϕ m) (ShiftWitt.gen ψ n)) (s + a)
      rw [ShiftWitt.schwingerForm_gen]
      split_ifs
      · refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ ?_)
        dsimp only [Ta]
        simp only [ShiftWitt.shift_intShiftAction_apply,
          show s + a + j = s + j + a by omega, show s + j - m + a = s + j + a - m by omega]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [Ta]
        simp only [ShiftWitt.shift_intShiftAction_apply,
          show s + a + j = s + j + a by omega, show s + j - n + a = s + j + a - n by omega]
      · rfl
      · rfl
    | add v₁ v₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂, map_add]
  | add u₁ u₂ ih₁ ih₂ =>
    let φ := ShiftWitt.mapAlgEquiv (g := g) Ta (intShiftAction_commute R a) rfl
    change ShiftWitt.schwingerForm R (Ta g) (φ (u₁ + u₂)) (φ v) =
      Ta (ShiftWitt.schwingerForm R g (u₁ + u₂) v)
    rw [map_add φ, map_add (ShiftWitt.schwingerForm R (Ta g)), LinearMap.add_apply,
      ih₁, ih₂, map_add (ShiftWitt.schwingerForm R g), LinearMap.add_apply, map_add Ta]

/-- Integer translation by `a : ℤ` induces a Lie isomorphism
`ShiftVirasoro R g c ≃ₗ⁅R⁆ ShiftVirasoro R (ShiftWitt.shift (ShiftWitt.intShiftAction R) a g) c`. -/
@[expose]
def translateEquiv (g : ℤ → R) (c : R) (a : ℤ) :
    ShiftVirasoro R g c ≃ₗ⁅R⁆
      ShiftVirasoro R (ShiftWitt.shift (ShiftWitt.intShiftAction R) a g) c :=
  let Ta : (ℤ → R) ≃ₐ[R] (ℤ → R) := ShiftWitt.shift (ShiftWitt.intShiftAction R) a
  mapEquiv R (ShiftWitt.mapAlgEquiv Ta (by exact intShiftAction_commute R a) rfl) Ta.toLinearEquiv
    fun x y ↦ by
      change c • ShiftWitt.schwingerForm R (Ta g) _ _ = Ta (c • ShiftWitt.schwingerForm R g x y)
      rw [map_smul, schwingerForm_translate R g a x y]

end ShiftVirasoro

namespace ShiftWitt

section ClassicalVirasoroComparison

variable (R : Type*) [CommRing R]

private lemma sum_range_mul_sub_eq_choose (m : ℕ) :
    (∑ j ∈ Finset.range m, (j : ℤ) * ((m : ℤ) - j)) = Ring.choose ((m : ℤ) + 1) 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : (∑ j ∈ Finset.range (m + 1), (j : ℤ) * (((m + 1 : ℕ) : ℤ) - j)) =
        (∑ j ∈ Finset.range (m + 1), (j : ℤ) * ((m : ℤ) - j)) +
          ∑ j ∈ Finset.range (m + 1), (j : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast; ring
    have hfirst : (∑ j ∈ Finset.range (m + 1), (j : ℤ) * ((m : ℤ) - j)) =
        Ring.choose ((m : ℤ) + 1) 3 := by
      rw [Finset.sum_range_succ, sub_self, mul_zero, add_zero, ih]
    have hsum_j : ∀ k : ℕ, 2 * (∑ j ∈ Finset.range (k + 1), (j : ℤ)) = ((k : ℤ) + 1) * (k : ℤ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ, mul_add, ihk]
        push_cast; ring
    have hchoose2 : 2 * Ring.choose ((m : ℤ) + 1) 2 = ((m : ℤ) + 1) * (m : ℤ) := by
      have h := Ring.choose_smul_choose ((m : ℤ) + 1) (n := 2) (k := 1) (by decide)
      simp only [Nat.choose, Ring.choose_one_right, Nat.cast_one, add_sub_cancel_right] at h
      simpa [nsmul_eq_mul] using h
    have hj_eq : (∑ j ∈ Finset.range (m + 1), (j : ℤ)) = Ring.choose ((m : ℤ) + 1) 2 :=
      mul_left_cancel₀ (by decide) ((hsum_j m).trans hchoose2.symm)
    rw [hsplit, hfirst, hj_eq,
      show ((m + 1 : ℕ) : ℤ) + 1 = ((m : ℤ) + 1) + 1 by push_cast; ring,
      show (3 : ℕ) = 2 + 1 by rfl, Ring.choose_succ_succ ((m : ℤ) + 1) 2, add_comm]

/-- At vacuum cutoff `s = 0` and weight `wittWeight R k = (k : R)`, the shifted Schwinger form
on constant generators `(gen 1 m, gen 1 n)` restricts to `-FormalWitt.gelfandFuksForm R`. -/
theorem schwingerForm_wittWeight_gen_zero (m n : ℤ) :
    schwingerForm R (wittWeight R) (gen (1 : ℤ → R) m) (gen (1 : ℤ → R) n) 0 =
      -FormalWitt.gelfandFuksForm R (FormalWitt.gen R m) (FormalWitt.gen R n) := by
  rw [schwingerForm_gen, FormalWitt.gelfandFuksForm_gen]
  by_cases hmn : m + n = 0
  · rw [ite_eq_left hmn, ite_eq_left hmn]
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · have hn : 0 < n := by omega
      have hn_eq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn.le
      rw [ite_eq_right (not_lt.mpr hm.le), ite_eq_left hn]
      have hcast : (∑ j ∈ Finset.range n.toNat,
          (1 : ℤ → R) (0 + j) * (1 : ℤ → R) (0 + j - n) *
            wittWeight R (0 + j) * wittWeight R (0 + j - n)) =
          -((∑ j ∈ Finset.range n.toNat, (j : ℤ) * ((n.toNat : ℤ) - j)) : ℤ) := by
        rw [Int.cast_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Pi.one_apply, one_mul, zero_add, wittWeight_apply, Int.cast_mul,
          Int.cast_natCast, Int.cast_sub, hn_eq]
        ring
      rw [hcast, sum_range_mul_sub_eq_choose, hn_eq]
    · obtain rfl : n = 0 := by omega
      simp
    · have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm.le
      rw [ite_eq_left hm]
      have hcast : -(∑ j ∈ Finset.range m.toNat,
          (1 : ℤ → R) (0 + j) * (1 : ℤ → R) (0 + j - m) *
            wittWeight R (0 + j) * wittWeight R (0 + j - m)) =
          ((∑ j ∈ Finset.range m.toNat, (j : ℤ) * ((m.toNat : ℤ) - j)) : ℤ) := by
        rw [← Finset.sum_neg_distrib, Int.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Pi.one_apply, one_mul, zero_add, wittWeight_apply, Int.cast_mul,
          Int.cast_natCast, Int.cast_sub, hm_eq]
        ring
      rw [hcast, sum_range_mul_sub_eq_choose, hm_eq,
        show n + 1 = 2 - (m + 1) by omega, Ring.choose_two_sub_three_int, Int.cast_neg, neg_neg]
  · rw [ite_eq_right hmn, ite_eq_right hmn, neg_zero]

/-- Evaluating `schwingerForm R (wittWeight R)` on `(gen 1 1, gen 1 (-1))` at `s = 0` yields `0`. -/
@[grind =]
theorem schwingerForm_wittWeight_gen_one_neg_one :
    schwingerForm R (wittWeight R) (gen (1 : ℤ → R) 1) (gen (1 : ℤ → R) (-1)) 0 = 0 := by
  rw [schwingerForm_wittWeight_gen_zero, FormalWitt.gelfandFuksForm_gen, ite_eq_left (by omega),
    show (-1 : ℤ) + 1 = 0 by omega, Ring.choose_zero_succ, Int.cast_zero, neg_zero]

/-- Evaluating `schwingerForm R (wittWeight R)` on `(gen 1 2, gen 1 (-2))` at `s = 0` yields `1`. -/
@[grind =]
theorem schwingerForm_wittWeight_gen_two_neg_two :
    schwingerForm R (wittWeight R) (gen (1 : ℤ → R) 2) (gen (1 : ℤ → R) (-2)) 0 = 1 := by
  rw [schwingerForm_wittWeight_gen_zero, FormalWitt.gelfandFuksForm_gen_of_add_eq_zero (by omega),
    show (2 : ℤ) + 1 = 3 by omega, Ring.choose_three_three_int, Int.cast_one, neg_neg]

/-- **Universal non-coboundary theorem**: over an arbitrary commutative ring `R`, the shifted
Schwinger `2`-cocycle `schwingerTwoCocycle R (wittWeight R)` is a `2`-coboundary if and only if
`Subsingleton R`. -/
theorem schwingerTwoCocycle_wittWeight_mem_range_d₁₂_iff :
    (schwingerTwoCocycle R (wittWeight R)).val ∈
      LinearMap.range (d₁₂ R (ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R))
        (TrivialLieModule R (ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R)) (ℤ → R))) ↔
      Subsingleton R := by
  constructor
  · -- Step 1: Extract the `0`-th vacuum component `lam` of a cobounding `1`-cochain `μ`.
    rintro ⟨μ, hμ⟩
    let lam : ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R) →ₗ[R] R :=
      (LinearMap.proj (0 : ℤ)).comp
        ((TrivialLieModule.equiv R
          (ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R)) (ℤ → R)).toLinearMap.comp μ)
    have hcob : ∀ x y : ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R),
        schwingerForm R (wittWeight R) x y 0 = -lam ⁅x, y⁆ := by
      intro x y
      have hxy : d₁₂ R (ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R))
          (TrivialLieModule R _ (ℤ → R)) μ x y =
          schwingerTwoCochain R (wittWeight R) x y := by rw [hμ]; rfl
      rw [d₁₂_apply_apply_ofTrivial, schwingerTwoCochain_apply] at hxy
      have h0 := congrArg
        (fun v : TrivialLieModule R _ (ℤ → R) ↦
          (TrivialLieModule.equiv R
            (ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R)) (ℤ → R) v) 0) hxy.symm
      simpa [lam, map_neg] using h0
    -- Step 2: Evaluate on `(gen 1 1, gen 1 (-1))` and `(gen 1 2, gen 1 (-2))` to deduce `0 = 1`.
    have e1 := hcob (gen 1 1) (gen 1 (-1))
    rw [schwingerForm_wittWeight_gen_one_neg_one, lie_wittWeight_gen, map_zsmul] at e1
    have h2 : (2 : ℤ) • lam (gen 1 0) = 0 := by
      have : -((1 - (-1 : ℤ)) • lam (gen 1 0)) = 0 := e1.symm
      rw [show (1 - (-1 : ℤ)) = 2 by omega, neg_eq_zero] at this
      exact this
    have e2 := hcob (gen 1 2) (gen 1 (-2))
    rw [schwingerForm_wittWeight_gen_two_neg_two, lie_wittWeight_gen,
      show (2 : ℤ) + (-2) = 0 by omega, map_zsmul] at e2
    have h4 : (4 : ℤ) • lam (gen 1 0) = (2 : ℤ) • ((2 : ℤ) • lam (gen 1 0)) := by
      rw [smul_smul]; norm_num
    rw [show (2 - (-2 : ℤ)) = 4 by omega, h4, h2, smul_zero, neg_zero] at e2
    exact subsingleton_of_zero_eq_one e2.symm
  · intro _
    refine ⟨0, Subtype.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_)⟩
    exact (TrivialLieModule.equiv R _ (ℤ → R)).injective (funext fun s ↦ Subsingleton.elim _ _)

/-- Over every nontrivial commutative ring `R`, `schwingerTwoCocycle R (wittWeight R)` is not a
`2`-coboundary. -/
theorem schwingerTwoCocycle_wittWeight_notMem_range_d₁₂ [Nontrivial R] :
    (schwingerTwoCocycle R (wittWeight R)).val ∉
      LinearMap.range (d₁₂ R (ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R))
        (TrivialLieModule R (ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R)) (ℤ → R))) := by
  rw [schwingerTwoCocycle_wittWeight_mem_range_d₁₂_iff]
  exact not_subsingleton R

/-- Over every nontrivial commutative ring `R`, the shift-twisted Virasoro central extension
`ShiftVirasoro R (wittWeight R) 1` admits no `R`-Lie algebra splitting. -/
theorem not_exists_shiftVirasoro_section_wittWeight [Nontrivial R] :
    ¬ ∃ s : ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R) →ₗ⁅R⁆
        ShiftVirasoro R (wittWeight R) 1,
        ∀ x, ShiftVirasoro.proj R (wittWeight R) 1 (s x) = x := by
  rintro ⟨s, hs⟩
  let μ : ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R) →ₗ[R]
      TrivialLieModule R (ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R)) (ℤ → R) :=
    -((LinearMap.snd R (ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R))
      (TrivialLieModule R _ (ℤ → R))).comp
        ((LieAlgebra.ofProdLinearEquiv
          ((1 : R) • schwingerTwoCocycle R (wittWeight R))).symm.toLinearMap.comp s.toLinearMap))
  have hcob : d₁₂ R (ShiftWitt R (ℤ → R) (intShiftAction R) (wittWeight R))
      (TrivialLieModule R _ (ℤ → R)) μ = (schwingerTwoCocycle R (wittWeight R)).val := by
    refine Subtype.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_)
    have hsnd := congrArg
      (fun v : ShiftVirasoro R (wittWeight R) 1 ↦
        ((LieAlgebra.ofProd ((1 : R) • schwingerTwoCocycle R (wittWeight R))).symm v).2)
      (s.map_lie x y).symm
    have hx1 : ((LieAlgebra.ofProd ((1 : R) • schwingerTwoCocycle R (wittWeight R))).symm
        (s x)).1 = x := by
      simpa only [ShiftVirasoro.proj, LieAlgebra.ofTwoCocycle.proj_apply] using hs x
    have hy1 : ((LieAlgebra.ofProd ((1 : R) • schwingerTwoCocycle R (wittWeight R))).symm
        (s y)).1 = y := by
      simpa only [ShiftVirasoro.proj, LieAlgebra.ofTwoCocycle.proj_apply] using hs y
    rw [LieAlgebra.bracket_ofTwoCocycle] at hsnd
    simp only [Equiv.symm_apply_apply, trivial_lie_zero, sub_zero, add_zero, hx1, hy1,
      one_smul, twoCochain_val_apply, schwingerTwoCocycle_apply] at hsnd
    rw [twoCochain_val_apply, twoCochain_val_apply, d₁₂_apply_apply_ofTrivial,
      schwingerTwoCocycle_apply]
    simpa [μ] using hsnd.symm
  exact schwingerTwoCocycle_wittWeight_notMem_range_d₁₂ R ⟨μ, hcob⟩

/-- Over `ℤ`, the shifted Schwinger `2`-cocycle at `wittWeight ℤ` is not a coboundary. -/
theorem schwingerTwoCocycle_wittWeight_int_notMem_range_d₁₂ :
    (schwingerTwoCocycle ℤ (wittWeight ℤ)).val ∉
      LinearMap.range (d₁₂ ℤ (ShiftWitt ℤ (ℤ → ℤ) (intShiftAction ℤ) (wittWeight ℤ))
        (TrivialLieModule ℤ (ShiftWitt ℤ (ℤ → ℤ) (intShiftAction ℤ) (wittWeight ℤ)) (ℤ → ℤ))) :=
  schwingerTwoCocycle_wittWeight_notMem_range_d₁₂ ℤ

/-- Over `ℚ`, the shifted Schwinger `2`-cocycle at `wittWeight ℚ` is not a coboundary. -/
theorem schwingerTwoCocycle_wittWeight_rat_notMem_range_d₁₂ :
    (schwingerTwoCocycle ℚ (wittWeight ℚ)).val ∉
      LinearMap.range (d₁₂ ℚ (ShiftWitt ℚ (ℤ → ℚ) (intShiftAction ℚ) (wittWeight ℚ))
        (TrivialLieModule ℚ (ShiftWitt ℚ (ℤ → ℚ) (intShiftAction ℚ) (wittWeight ℚ)) (ℤ → ℚ))) :=
  schwingerTwoCocycle_wittWeight_notMem_range_d₁₂ ℚ

/-- Over `ℚ`, `ShiftVirasoro ℚ (wittWeight ℚ) 1` admits no `ℚ`-Lie algebra splitting. -/
theorem not_exists_shiftVirasoro_section_wittWeight_rat :
    ¬ ∃ s : ShiftWitt ℚ (ℤ → ℚ) (intShiftAction ℚ) (wittWeight ℚ) →ₗ⁅ℚ⁆
        ShiftVirasoro ℚ (wittWeight ℚ) 1,
        ∀ x, ShiftVirasoro.proj ℚ (wittWeight ℚ) 1 (s x) = x :=
  not_exists_shiftVirasoro_section_wittWeight ℚ

end ClassicalVirasoroComparison

end ShiftWitt

end LieAlgebra
