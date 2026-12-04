/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Additive.HigherSidon
public import PaperLib.Topology.Dimension.GeneralPosition

/-!
# The Diameter-Free Vinogradov Mean Value Conjecture

This module formalizes the diameter-free Vinogradov mean value conjecture on integer moment curves,
together with general higher-energy tuple-length interpolation from cubic energy, the unconditional
`k = 2` base case in all dimensions `n ≥ 2`, the conditional reduction of all `n = 2` cases to the
cubic case `(n, k) = (2, 3)`, and diagonal and interval-box lower bounds witnessing sharpness of
both main-term exponents at `n = 2`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.EuclideanSpace.intMomentCurveImage`: the image `{(x, x^2, …, x^n) : x ∈ X}` in
  `EuclideanSpace ℝ (Fin n)` of a finite integer set `X`.
* `PaperLib.EuclideanSpace.DiameterFreeVinogradovConjectureAt`,
  `PaperLib.EuclideanSpace.DiameterFreeVinogradovConjecture`: the `(n, k)` and global
  diameter-free Vinogradov mean value conjectures.

## Main results

* `PaperLib.Finset.addHigherEnergy_two_le_pow_mul`: for `3 ≤ k` and any `Y : Finset β` in an
  additive commutative group,
  `Finset.addHigherEnergy k 2 Y ≤ #Y ^ (2 * k - 6) * Finset.addHigherEnergy 3 2 Y`.
* `PaperLib.EuclideanSpace.addHigherEnergy_two_two_intMomentCurveImage_le`,
  `PaperLib.EuclideanSpace.diameterFreeVinogradovConjectureAt_two_right`:
  the unconditional quadratic-system bound `J_2(Γ_n(X)) ≤ 2 |X|^2` and unconditional proof of
  `PaperLib.EuclideanSpace.DiameterFreeVinogradovConjectureAt n 2` for every `n ≥ 2`.
* `PaperLib.EuclideanSpace.diameterFreeVinogradovConjectureAt_two_of_cubic`:
  conditional reduction at `n = 2` showing
  `PaperLib.EuclideanSpace.DiameterFreeVinogradovConjectureAt 2 3` implies
  `PaperLib.EuclideanSpace.DiameterFreeVinogradovConjectureAt 2 k` for every `k ≥ 2`.
* `PaperLib.EuclideanSpace.card_pow_le_addHigherEnergy_intMomentCurveImage`,
  `PaperLib.EuclideanSpace.card_pow_sub_three_div_le_addHigherEnergy_intMomentCurveImage_two_Icc`,
  `PaperLib.EuclideanSpace.rpow_sub_three_div_le_addHigherEnergy_intMomentCurveImage_two_Icc`,
  `PaperLib.EuclideanSpace.not_exists_pos_forall_addHigherEnergy_intMomentCurveImage_two_le`:
  diagonal lower bound `|X|^k ≤ J_k(Γ_n(X))`, interval-box lower bound
  `|X|^{2k - 3} / k^3 ≤ J_k(Γ_2([1, N]))`, and sharpness of `max(k, 2k - 3)` at `n = 2`.

## References

* A. Mudgal, *Trans. Amer. Math. Soc.* **373** (2020), 5491–5516.
* T. D. Wooley, *CANT VI*, Springer Proc. Math. Stat. **464** (2025), 461–502.

## Tags

Vinogradov mean value conjecture, moment curve, higher additive energy, diameter-free
-/

public section

open scoped Finset

namespace PaperLib

namespace Finset

open _root_.Finset

/-- For any finite subset `Y` of an additive commutative group and any `k ≥ 3`, the
`(k, 2)`-higher additive energy satisfies
`Finset.addHigherEnergy k 2 Y ≤ #Y ^ (2 * k - 6) * Finset.addHigherEnergy 3 2 Y`. -/
theorem addHigherEnergy_two_le_pow_mul {β : Type*} [AddCommGroup β] [DecidableEq β]
    {k : ℕ} (hk : 3 ≤ k) (Y : Finset β) :
    addHigherEnergy k 2 Y ≤ #Y ^ (2 * k - 6) * addHigherEnergy 3 2 Y := by
  have h := addHigherEnergy_le_card_pow_mul_addHigherEnergy hk Y
  have hexp : 2 * (k - 3) = 2 * k - 6 := by omega
  rwa [hexp] at h

end Finset

namespace EuclideanSpace

open _root_.EuclideanSpace

/-! ### Integer Moment Curve Images -/

/-- The finite image `{(x, x^2, …, x^n) : x ∈ X} ⊆ EuclideanSpace ℝ (Fin n)` of a finite integer
set `X : Finset ℤ` along `EuclideanSpace.momentCurve n`. -/
@[expose] noncomputable def intMomentCurveImage (n : ℕ) (X : Finset ℤ) :
    Finset (EuclideanSpace ℝ (Fin n)) :=
  X.image fun x : ℤ ↦ momentCurve n (x : ℝ)

/-- Definitional equality unfolding `PaperLib.EuclideanSpace.intMomentCurveImage`. -/
theorem intMomentCurveImage_def (n : ℕ) (X : Finset ℤ) :
    intMomentCurveImage n X = X.image fun x : ℤ ↦ momentCurve n (x : ℝ) :=
  rfl

/-- The integer moment-curve image of `∅` is `∅`. -/
@[simp]
theorem intMomentCurveImage_empty (n : ℕ) :
    intMomentCurveImage n ∅ = ∅ := by
  simp [intMomentCurveImage_def]

/-- Membership characterization for `PaperLib.EuclideanSpace.intMomentCurveImage`. -/
@[grind =]
theorem mem_intMomentCurveImage_iff {n : ℕ} {X : Finset ℤ} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ intMomentCurveImage n X ↔ ∃ x ∈ X, momentCurve n (x : ℝ) = v := by
  simp [intMomentCurveImage_def]

/-- Monotonicity of `PaperLib.EuclideanSpace.intMomentCurveImage` under subset inclusion. -/
theorem intMomentCurveImage_mono {n : ℕ} {X Y : Finset ℤ} (hXY : X ⊆ Y) :
    intMomentCurveImage n X ⊆ intMomentCurveImage n Y := by
  rw [intMomentCurveImage_def, intMomentCurveImage_def]
  exact Finset.image_subset_image hXY

/-- For `1 ≤ n`, `PaperLib.EuclideanSpace.intMomentCurveImage n X` has the same cardinality as
`X`. -/
@[simp]
theorem card_intMomentCurveImage {n : ℕ} (hn : 1 ≤ n) (X : Finset ℤ) :
    #(intMomentCurveImage n X) = #X := by
  rw [intMomentCurveImage_def]
  exact Finset.card_image_of_injective X
    ((momentCurve_injective (by omega : 0 < n)).comp Int.cast_injective)

/-! ### Diameter-Free Vinogradov Mean Value Conjecture -/

/-- `PaperLib.EuclideanSpace.DiameterFreeVinogradovConjectureAt n k` asserts that for every
`ε > 0` there exists `C > 0` such that every finite set `X ⊆ ℤ` with `2 ≤ #X` satisfies
`J_{k,n}(X) ≤ C * (|X|^{k + ε} + |X|^{2k - n(n + 1)/2 + ε})`, where `J_{k,n}(X)` is the
`(k, 2)`-higher additive energy of `intMomentCurveImage n X`. -/
@[expose] def DiameterFreeVinogradovConjectureAt (n k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ X : Finset ℤ, 2 ≤ #X →
      (_root_.Finset.addHigherEnergy k 2 (intMomentCurveImage n X) : ℝ) ≤
        C * ((#X : ℝ) ^ ((k : ℝ) + ε) +
          (#X : ℝ) ^ ((2 * k : ℝ) - (n * (n + 1) : ℝ) / 2 + ε))

/-- Definitional equality unfolding
`PaperLib.EuclideanSpace.DiameterFreeVinogradovConjectureAt`. -/
theorem diameterFreeVinogradovConjectureAt_def (n k : ℕ) :
    DiameterFreeVinogradovConjectureAt n k =
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ X : Finset ℤ, 2 ≤ #X →
          (_root_.Finset.addHigherEnergy k 2 (intMomentCurveImage n X) : ℝ) ≤
            C * ((#X : ℝ) ^ ((k : ℝ) + ε) +
              (#X : ℝ) ^ ((2 * k : ℝ) - (n * (n + 1) : ℝ) / 2 + ε))) :=
  rfl

/-- Logical characterization of `PaperLib.EuclideanSpace.DiameterFreeVinogradovConjectureAt`. -/
@[grind =]
theorem diameterFreeVinogradovConjectureAt_iff {n k : ℕ} :
    DiameterFreeVinogradovConjectureAt n k ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ X : Finset ℤ, 2 ≤ #X →
          (_root_.Finset.addHigherEnergy k 2 (intMomentCurveImage n X) : ℝ) ≤
            C * ((#X : ℝ) ^ ((k : ℝ) + ε) +
              (#X : ℝ) ^ ((2 * k : ℝ) - (n * (n + 1) : ℝ) / 2 + ε)) :=
  Iff.rfl

/-- The diameter-free Vinogradov mean value conjecture (Mudgal, *Trans. Amer. Math. Soc.* 373
(2020), 5491–5516; Wooley, *CANT VI*, Springer Proc. Math. Stat. 464 (2025), 461–502):
`DiameterFreeVinogradovConjectureAt n k` holds for all integers `n ≥ 2` and `k ≥ 2`. -/
@[expose] def DiameterFreeVinogradovConjecture : Prop :=
  ∀ n k : ℕ, 2 ≤ n → 2 ≤ k → DiameterFreeVinogradovConjectureAt n k

/-- Definitional equality unfolding
`PaperLib.EuclideanSpace.DiameterFreeVinogradovConjecture`. -/
theorem diameterFreeVinogradovConjecture_def :
    DiameterFreeVinogradovConjecture =
      (∀ n k : ℕ, 2 ≤ n → 2 ≤ k → DiameterFreeVinogradovConjectureAt n k) :=
  rfl

/-- Logical characterization of `PaperLib.EuclideanSpace.DiameterFreeVinogradovConjecture`. -/
@[grind =]
theorem diameterFreeVinogradovConjecture_iff :
    DiameterFreeVinogradovConjecture ↔
      ∀ n k : ℕ, 2 ≤ n → 2 ≤ k → DiameterFreeVinogradovConjectureAt n k :=
  Iff.rfl

/-- Specialization of `PaperLib.EuclideanSpace.DiameterFreeVinogradovConjecture` to given
`(n, k)`. -/
theorem DiameterFreeVinogradovConjecture.at_nk (h : DiameterFreeVinogradovConjecture)
    {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) : DiameterFreeVinogradovConjectureAt n k :=
  (diameterFreeVinogradovConjecture_iff.mp h) n k hn hk

/-! ### Unconditional Base Case `k = 2` (`n ≥ 2`) -/

/-- Any two pairs on `momentCurve n` (`n ≥ 2`) having equal sums coincide up to swapping. -/
private lemma momentCurve_add_eq_iff_of_two_le {n : ℕ} (hn : 2 ≤ n) {x₀ x₁ y₀ y₁ : ℝ}
    (hsum : momentCurve n x₀ + momentCurve n x₁ = momentCurve n y₀ + momentCurve n y₁) :
    (y₀ = x₀ ∧ y₁ = x₁) ∨ (y₀ = x₁ ∧ y₁ = x₀) := by
  have hj0 := congr_fun (congr_arg WithLp.ofLp hsum) ⟨0, by omega⟩
  have hj1 := congr_fun (congr_arg WithLp.ofLp hsum) ⟨1, by omega⟩
  simp only [PiLp.add_apply, momentCurve_apply, Nat.zero_add, pow_one] at hj0 hj1
  have hy₁ : y₁ = x₀ + x₁ - y₀ := by linarith
  have h2 : x₀ ^ 2 + x₁ ^ 2 = y₀ ^ 2 + y₁ ^ 2 := hj1
  rw [hy₁] at h2
  have hprod : (y₀ - x₀) * (y₀ - x₁) = 0 := by
    linarith [show 2 * ((y₀ - x₀) * (y₀ - x₁)) =
      y₀ ^ 2 + (x₀ + x₁ - y₀) ^ 2 - (x₀ ^ 2 + x₁ ^ 2) by ring]
  rcases mul_eq_zero.mp hprod with h0 | h1
  · left; exact ⟨by linarith, by linarith⟩
  · right; exact ⟨by linarith, by linarith⟩

/-- Every `2`-fold sum of `intMomentCurveImage n X` (`n ≥ 2`) has at most `2` ordered
representations. -/
private lemma addRepCount_two_intMomentCurveImage_le_two {n : ℕ} (hn : 2 ≤ n) (X : Finset ℤ)
    (s : EuclideanSpace ℝ (Fin n)) :
    Finset.addRepCount 2 (intMomentCurveImage n X) s ≤ 2 := by
  rw [Finset.addRepCount_def]
  let P := Fintype.piFinset fun _ : Fin 2 ↦ intMomentCurveImage n X
  let F := P.filter fun a ↦ ∑ i : Fin 2, a i = s
  change #F ≤ 2
  by_cases hF : F.Nonempty
  · obtain ⟨u, hu⟩ := hF
    have huF := Finset.mem_filter.mp hu
    let u_swap : Fin 2 → EuclideanSpace ℝ (Fin n) := fun i ↦ if i = 0 then u 1 else u 0
    have hsub : F ⊆ {u, u_swap} := by
      intro v hv
      have hvF := Finset.mem_filter.mp hv
      obtain ⟨x₀, _, hx₀⟩ := mem_intMomentCurveImage_iff.mp (Fintype.mem_piFinset.mp huF.1 0)
      obtain ⟨x₁, _, hx₁⟩ := mem_intMomentCurveImage_iff.mp (Fintype.mem_piFinset.mp huF.1 1)
      obtain ⟨y₀, _, hy₀⟩ := mem_intMomentCurveImage_iff.mp (Fintype.mem_piFinset.mp hvF.1 0)
      obtain ⟨y₁, _, hy₁⟩ := mem_intMomentCurveImage_iff.mp (Fintype.mem_piFinset.mp hvF.1 1)
      have heq : momentCurve n (x₀ : ℝ) + momentCurve n (x₁ : ℝ) =
          momentCurve n (y₀ : ℝ) + momentCurve n (y₁ : ℝ) := by
        rw [hx₀, hx₁, hy₀, hy₁, ← Fin.sum_univ_two, ← Fin.sum_univ_two, huF.2, hvF.2]
      rcases momentCurve_add_eq_iff_of_two_le hn heq with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have hvu : v = u := by
          funext i
          fin_cases i
          · simpa [← hx₀, ← hy₀] using congr_arg (momentCurve n) h0
          · simpa [← hx₁, ← hy₁] using congr_arg (momentCurve n) h1
        simp [hvu]
      · have hvu : v = u_swap := by
          funext i
          fin_cases i
          · simpa [u_swap, ← hx₁, ← hy₀] using congr_arg (momentCurve n) h0
          · simpa [u_swap, ← hx₀, ← hy₁] using congr_arg (momentCurve n) h1
        simp [hvu]
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF]
    simp

/-- For every `n ≥ 2` and finite `X ⊆ ℤ`, the `(2, 2)`-higher additive energy of
`intMomentCurveImage n X` is at most `2 * #X ^ 2`. -/
theorem addHigherEnergy_two_two_intMomentCurveImage_le {n : ℕ} (hn : 2 ≤ n) (X : Finset ℤ) :
    Finset.addHigherEnergy 2 2 (intMomentCurveImage n X) ≤ 2 * #X ^ 2 := by
  let Y := intMomentCurveImage n X
  rw [Finset.addHigherEnergy_def]
  calc
    ∑ s ∈ (Fintype.piFinset fun _ : Fin 2 ↦ Y).image (fun a ↦ ∑ i, a i),
        Finset.addRepCount 2 Y s ^ 2
      ≤ ∑ s ∈ (Fintype.piFinset fun _ : Fin 2 ↦ Y).image (fun a ↦ ∑ i, a i),
          2 * Finset.addRepCount 2 Y s := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        rw [sq]
        exact Nat.mul_le_mul_right _ (addRepCount_two_intMomentCurveImage_le_two hn X s)
    _ = 2 * ∑ s ∈ (Fintype.piFinset fun _ : Fin 2 ↦ Y).image (fun a ↦ ∑ i, a i),
          Finset.addRepCount 2 Y s := (Finset.mul_sum _ _ _).symm
    _ = 2 * #Y ^ 2 := by rw [Finset.sum_addRepCount]
    _ = 2 * #X ^ 2 := by rw [card_intMomentCurveImage (by omega : 1 ≤ n)]

/-- Unconditional proof of `DiameterFreeVinogradovConjectureAt n 2` for every dimension
`n ≥ 2`. -/
theorem diameterFreeVinogradovConjectureAt_two_right {n : ℕ} (hn : 2 ≤ n) :
    DiameterFreeVinogradovConjectureAt n 2 := by
  rw [diameterFreeVinogradovConjectureAt_iff]
  intro ε hε
  refine ⟨2, by norm_num, fun X hX ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ (#X : ℝ) := by exact_mod_cast (by omega : 1 ≤ #X)
  have hquad : (Finset.addHigherEnergy 2 2 (intMomentCurveImage n X) : ℝ) ≤
      2 * ((#X : ℝ) ^ (2 : ℕ)) := by
    exact_mod_cast addHigherEnergy_two_two_intMomentCurveImage_le hn X
  have hrpow1 : ((#X : ℝ) ^ (2 : ℕ)) ≤ (#X : ℝ) ^ (((2 : ℕ) : ℝ) + ε) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have hrpow2 : 0 ≤ (#X : ℝ) ^ ((2 * ((2 : ℕ) : ℝ)) - (n * (n + 1) : ℝ) / 2 + ε) := by
    positivity
  exact hquad.trans (mul_le_mul_of_nonneg_left
    (hrpow1.trans (le_add_of_nonneg_right hrpow2)) (by norm_num))

/-! ### Conditional Reduction at `n = 2` from the Cubic Case -/

/-- At `n = 2`, the cubic case `DiameterFreeVinogradovConjectureAt 2 3` implies
`DiameterFreeVinogradovConjectureAt 2 k` for every `k ≥ 2`. -/
theorem diameterFreeVinogradovConjectureAt_two_of_cubic
    (h3 : DiameterFreeVinogradovConjectureAt 2 3) {k : ℕ} (hk : 2 ≤ k) :
    DiameterFreeVinogradovConjectureAt 2 k := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · exact diameterFreeVinogradovConjectureAt_two_right (by omega)
  · have hk3_le : 3 ≤ k := by omega
    rw [diameterFreeVinogradovConjectureAt_iff] at h3 ⊢
    intro ε hε
    obtain ⟨C, hC, hbound3⟩ := h3 ε hε
    refine ⟨2 * C, by positivity, fun X hX ↦ ?_⟩
    have hXpos : (0 : ℝ) < (#X : ℝ) := by exact_mod_cast (by omega : 0 < #X)
    have hinterp : (Finset.addHigherEnergy k 2 (intMomentCurveImage 2 X) : ℝ) ≤
        (#X : ℝ) ^ ((2 * k - 6 : ℕ) : ℝ) *
          (Finset.addHigherEnergy 3 2 (intMomentCurveImage 2 X) : ℝ) := by
      rw [Real.rpow_natCast]
      have hnat := Finset.addHigherEnergy_two_le_pow_mul hk3_le (intMomentCurveImage 2 X)
      rw [card_intMomentCurveImage (by omega : 1 ≤ 2)] at hnat
      exact_mod_cast hnat
    have hc3 := hbound3 X hX
    have hexp3 : (2 * (3 : ℕ) : ℝ) - ((2 : ℕ) * ((2 : ℕ) + 1) : ℝ) / 2 + ε =
        ((3 : ℕ) : ℝ) + ε := by norm_num
    rw [hexp3, ← two_mul] at hc3
    have hstep : (Finset.addHigherEnergy k 2 (intMomentCurveImage 2 X) : ℝ) ≤
        2 * C * (#X : ℝ) ^ ((2 * k : ℝ) - ((2 : ℕ) * ((2 : ℕ) + 1) : ℝ) / 2 + ε) := by
      have hmul := hinterp.trans
        (mul_le_mul_of_nonneg_left hc3 (by positivity))
      have hexp_k : ((2 * k - 6 : ℕ) : ℝ) + (((3 : ℕ) : ℝ) + ε) =
          (2 * k : ℝ) - ((2 : ℕ) * ((2 : ℕ) + 1) : ℝ) / 2 + ε := by
        have hsub : ((2 * k - 6 : ℕ) : ℝ) = (2 * k : ℝ) - 6 := by
          have h6 : 6 ≤ 2 * k := by omega
          rw [Nat.cast_sub h6]
          push_cast
          rfl
        rw [hsub]
        norm_num
        ring
      calc
        (Finset.addHigherEnergy k 2 (intMomentCurveImage 2 X) : ℝ)
          ≤ (#X : ℝ) ^ ((2 * k - 6 : ℕ) : ℝ) *
              (C * (2 * (#X : ℝ) ^ (((3 : ℕ) : ℝ) + ε))) := hmul
        _ = 2 * C * ((#X : ℝ) ^ ((2 * k - 6 : ℕ) : ℝ) *
              (#X : ℝ) ^ (((3 : ℕ) : ℝ) + ε)) := by ring
        _ = 2 * C * (#X : ℝ) ^
              ((2 * k : ℝ) - ((2 : ℕ) * ((2 : ℕ) + 1) : ℝ) / 2 + ε) := by
            rw [← Real.rpow_add hXpos, hexp_k]
    have hnonneg : 0 ≤ (#X : ℝ) ^ ((k : ℝ) + ε) := by positivity
    nlinarith

/-! ### Diagonal and Interval-Box Sharpness Lower Bounds -/

/-- Diagonal lower bound: for `1 ≤ n` and any `k : ℕ`, `#X ^ k` is at most the `(k, 2)`-higher
additive energy of `intMomentCurveImage n X`. -/
theorem card_pow_le_addHigherEnergy_intMomentCurveImage {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (X : Finset ℤ) :
    #X ^ k ≤ Finset.addHigherEnergy k 2 (intMomentCurveImage n X) := by
  let Y := intMomentCurveImage n X
  calc
    #X ^ k = #Y ^ k := by rw [card_intMomentCurveImage hn]
    _ = ∑ s ∈ (Fintype.piFinset fun _ : Fin k ↦ Y).image (fun a ↦ ∑ i, a i),
          Finset.addRepCount k Y s := (Finset.sum_addRepCount k Y).symm
    _ ≤ ∑ s ∈ (Fintype.piFinset fun _ : Fin k ↦ Y).image (fun a ↦ ∑ i, a i),
          Finset.addRepCount k Y s ^ 2 :=
        Finset.sum_le_sum fun s _ ↦ Nat.le_self_pow (by omega : 2 ≠ 0) _
    _ = Finset.addHigherEnergy k 2 Y := (Finset.addHigherEnergy_def k 2 Y).symm

/-- Upper bound `#S ≤ (k * N) ^ 3` on the `k`-fold sumset of `intMomentCurveImage 2 [1, N]`. -/
private lemma card_sumset_intMomentCurveImage_two_Icc_le {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    #((Fintype.piFinset fun _ : Fin k ↦
        intMomentCurveImage 2 (Finset.Icc 1 (N : ℤ))).image fun u ↦ ∑ i, u i) ≤
      (k * N) ^ 3 := by
  let X : Finset ℤ := Finset.Icc 1 (N : ℤ)
  let Y : Finset (EuclideanSpace ℝ (Fin 2)) := intMomentCurveImage 2 X
  let S := (Fintype.piFinset fun _ : Fin k ↦ Y).image fun u ↦ ∑ i, u i
  let toCoord : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun v ↦ (v 0, v 1)
  have hinj : Function.Injective toCoord := by
    intro v w hvw
    simp only [toCoord, Prod.mk.injEq] at hvw
    ext j
    fin_cases j
    · exact hvw.1
    · exact hvw.2
  let B : Finset (ℤ × ℤ) :=
    Finset.Icc (k : ℤ) ((k : ℤ) * (N : ℤ)) ×ˢ Finset.Icc (k : ℤ) ((k : ℤ) * (N : ℤ) ^ 2)
  let castPair : ℤ × ℤ → ℝ × ℝ := fun p ↦ ((p.1 : ℝ), (p.2 : ℝ))
  have hsub : S.image toCoord ⊆ B.image castPair := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    have hu_mem : ∀ i : Fin k, ∃ x ∈ X, momentCurve 2 (x : ℝ) = u i :=
      fun i ↦ mem_intMomentCurveImage_iff.mp (Fintype.mem_piFinset.mp hu i)
    let a : Fin k → ℤ := fun i ↦ (hu_mem i).choose
    have haX : ∀ i : Fin k, a i ∈ X := fun i ↦ (hu_mem i).choose_spec.1
    have hau : ∀ i : Fin k, momentCurve 2 (a i : ℝ) = u i := fun i ↦ (hu_mem i).choose_spec.2
    have ha_ge : ∀ i : Fin k, (1 : ℤ) ≤ a i := fun i ↦ (Finset.mem_Icc.mp (haX i)).1
    have ha_le : ∀ i : Fin k, a i ≤ (N : ℤ) := fun i ↦ (Finset.mem_Icc.mp (haX i)).2
    have hsum1_ge : (k : ℤ) ≤ ∑ i : Fin k, a i := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ ha_ge i
    have hsum1_le : ∑ i : Fin k, a i ≤ (k : ℤ) * (N : ℤ) := by
      simpa [Int.nsmul_eq_mul] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ ha_le i
    have hsum2_ge : (k : ℤ) ≤ ∑ i : Fin k, a i ^ 2 := by
      have hsq_ge : ∀ i : Fin k, (1 : ℤ) ≤ a i ^ 2 := fun i ↦ by nlinarith [ha_ge i]
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hsq_ge i
    have hsum2_le : ∑ i : Fin k, a i ^ 2 ≤ (k : ℤ) * (N : ℤ) ^ 2 := by
      have hsq_le : ∀ i : Fin k, a i ^ 2 ≤ (N : ℤ) ^ 2 := fun i ↦ by
        nlinarith [ha_ge i, ha_le i]
      simpa [Int.nsmul_eq_mul] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hsq_le i
    refine Finset.mem_image.mpr ⟨(∑ i : Fin k, a i, ∑ i : Fin k, a i ^ 2), ?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hsum1_ge, hsum1_le⟩, Finset.mem_Icc.mpr ⟨hsum2_ge, hsum2_le⟩⟩
    · have hc0 : (∑ i : Fin k, u i) 0 = ((∑ i : Fin k, a i : ℤ) : ℝ) := by
        simp only [Fin.isValue, WithLp.ofLp_sum, Finset.sum_apply, Int.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hau i, momentCurve_apply]
        simp
      have hc1 : (∑ i : Fin k, u i) 1 = ((∑ i : Fin k, a i ^ 2 : ℤ) : ℝ) := by
        simp only [Fin.isValue, WithLp.ofLp_sum, Finset.sum_apply, Int.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hau i, momentCurve_apply]
        simp
      simp [toCoord, castPair, hc0, hc1]
  have hB1 : #(Finset.Icc (k : ℤ) ((k : ℤ) * (N : ℤ))) ≤ k * N := by
    rw [Int.card_Icc]
    omega
  have hB2 : #(Finset.Icc (k : ℤ) ((k : ℤ) * (N : ℤ) ^ 2)) ≤ k * N ^ 2 := by
    rw [Int.card_Icc]
    have hkN : (k : ℤ) ≤ (k : ℤ) * (N : ℤ) ^ 2 := by
      exact_mod_cast Nat.le_mul_of_pos_right k (pow_pos hN 2)
    have hle : ((k : ℤ) * (N : ℤ) ^ 2 + 1 - (k : ℤ)).toNat ≤
        ((k : ℤ) * (N : ℤ) ^ 2).toNat := by omega
    have heq : ((k : ℤ) * (N : ℤ) ^ 2).toNat = k * N ^ 2 := by
      have hcast : (k : ℤ) * (N : ℤ) ^ 2 = ((k * N ^ 2 : ℕ) : ℤ) := by push_cast; ring
      rw [hcast, Int.toNat_natCast]
    exact hle.trans_eq heq
  calc
    #S = #(S.image toCoord) := (Finset.card_image_of_injective S hinj).symm
    _ ≤ #(B.image castPair) := Finset.card_le_card hsub
    _ ≤ #B := Finset.card_image_le
    _ = #(Finset.Icc (k : ℤ) ((k : ℤ) * (N : ℤ))) *
          #(Finset.Icc (k : ℤ) ((k : ℤ) * (N : ℤ) ^ 2)) := Finset.card_product _ _
    _ ≤ (k * N) * (k * N ^ 2) := Nat.mul_le_mul hB1 hB2
    _ = k ^ 2 * N ^ 3 := by ring
    _ ≤ (k * N) ^ 3 := by
        rw [mul_pow]
        exact Nat.mul_le_mul_right (N ^ 3) (Nat.pow_le_pow_right hk (by omega : 2 ≤ 3))

/-- Natural-exponent Cauchy–Schwarz lower bound on `X = Finset.Icc 1 (N : ℤ)` at `n = 2`:
for `N ≥ 2` and `k ≥ 2`, `(#X : ℝ) ^ (2 * k - 3) / (k : ℝ) ^ 3` is at most the `(k, 2)`-higher
additive energy of `intMomentCurveImage 2 X`. -/
theorem card_pow_sub_three_div_le_addHigherEnergy_intMomentCurveImage_two_Icc
    {N k : ℕ} (hN : 2 ≤ N) (hk : 2 ≤ k) :
    (#(Finset.Icc 1 (N : ℤ)) : ℝ) ^ (2 * k - 3) / (k : ℝ) ^ 3 ≤
      (Finset.addHigherEnergy k 2 (intMomentCurveImage 2 (Finset.Icc 1 (N : ℤ))) : ℝ) := by
  let X : Finset ℤ := Finset.Icc 1 (N : ℤ)
  let Y := intMomentCurveImage 2 X
  have hcardX : #X = N := by
    simp only [X, Int.card_Icc]
    omega
  have hcardY : #Y = N := by
    rw [card_intMomentCurveImage (by omega : 1 ≤ 2), hcardX]
  have hcs := Finset.card_pow_le_card_image_add_addHigherEnergy k Y
  rw [hcardY] at hcs
  have hbox := card_sumset_intMomentCurveImage_two_Icc_le (by omega : 1 ≤ N) (by omega : 1 ≤ k)
  have hprod_nat : N ^ (2 * k - 3) * N ^ 3 ≤
      (Finset.addHigherEnergy k 2 Y * k ^ 3) * N ^ 3 := by
    have hexp : N ^ (2 * k - 3) * N ^ 3 = N ^ (2 * k) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      N ^ (2 * k - 3) * N ^ 3 = N ^ (2 * k) := hexp
      _ ≤ _ * Finset.addHigherEnergy k 2 Y := hcs
      _ ≤ (k * N) ^ 3 * Finset.addHigherEnergy k 2 Y := Nat.mul_le_mul_right _ hbox
      _ = (Finset.addHigherEnergy k 2 Y * k ^ 3) * N ^ 3 := by ring
  have hN3_pos : 0 < N ^ 3 := by positivity
  have hnat : N ^ (2 * k - 3) ≤ Finset.addHigherEnergy k 2 Y * k ^ 3 :=
    Nat.le_of_mul_le_mul_right hprod_nat hN3_pos
  have hk3_pos : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
  rw [hcardX, div_le_iff₀ hk3_pos]
  exact_mod_cast hnat

/-- Real-power Cauchy–Schwarz lower bound on `X = Finset.Icc 1 (N : ℤ)` at `n = 2`:
for `N ≥ 2` and `k ≥ 2`, `(#X : ℝ) ^ ((2 * k : ℝ) - 3) / (k : ℝ) ^ 3` is at most the
`(k, 2)`-higher additive energy of `intMomentCurveImage 2 X`. -/
theorem rpow_sub_three_div_le_addHigherEnergy_intMomentCurveImage_two_Icc
    {N k : ℕ} (hN : 2 ≤ N) (hk : 2 ≤ k) :
    (#(Finset.Icc 1 (N : ℤ)) : ℝ) ^ ((2 * k : ℝ) - 3) / (k : ℝ) ^ 3 ≤
      (Finset.addHigherEnergy k 2 (intMomentCurveImage 2 (Finset.Icc 1 (N : ℤ))) : ℝ) := by
  have hsub : (2 * k : ℝ) - 3 = ((2 * k - 3 : ℕ) : ℝ) := by
    have h3 : 3 ≤ 2 * k := by omega
    rw [Nat.cast_sub h3]
    push_cast
    rfl
  rw [hsub, Real.rpow_natCast]
  exact card_pow_sub_three_div_le_addHigherEnergy_intMomentCurveImage_two_Icc hN hk

/-- For `θ < α` and `M > 0`, some `N ≥ 2` violates `(N : ℝ) ^ α ≤ M * (N : ℝ) ^ θ`. -/
private lemma exists_nat_ge_two_not_rpow_le_mul {α θ M : ℝ} (hθ : θ < α) (hM : 0 < M) :
    ∃ N : ℕ, 2 ≤ N ∧ ¬ (N : ℝ) ^ α ≤ M * (N : ℝ) ^ θ := by
  let δ : ℝ := α - θ
  have hδ : 0 < δ := sub_pos.mpr hθ
  obtain ⟨N, hN⟩ := exists_nat_gt (max 2 (M ^ (1 / δ)))
  have hN2 : 2 ≤ N := by
    have hN_gt : (2 : ℝ) < (N : ℝ) := (le_max_left 2 _).trans_lt hN
    exact_mod_cast hN_gt.le
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNM : M ^ (1 / δ) < (N : ℝ) := (le_max_right 2 _).trans_lt hN
  refine ⟨N, hN2, fun hle ↦ ?_⟩
  have hcomp : (N : ℝ) ^ δ * (N : ℝ) ^ θ ≤ M * (N : ℝ) ^ θ := by
    have hexp : (N : ℝ) ^ δ * (N : ℝ) ^ θ = (N : ℝ) ^ α := by
      rw [← Real.rpow_add hNpos, sub_add_cancel]
    rwa [hexp]
  have hleM : (N : ℝ) ^ δ ≤ M :=
    le_of_mul_le_mul_right hcomp (Real.rpow_pos_of_pos hNpos θ)
  have hltM : M < (N : ℝ) ^ δ := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hM.le _) hNM hδ
    rwa [← Real.rpow_mul hM.le, one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow
  exact hltM.not_ge hleM

/-- Sharpness of both main-term exponents at `n = 2`: for every `k ≥ 2` and
`θ < max (k : ℝ) ((2 * k : ℝ) - 3)`, no constant `C > 0` bounds
`Finset.addHigherEnergy k 2 (intMomentCurveImage 2 X)` by `C * (#X : ℝ) ^ θ` across all finite
integer sets `X` with `2 ≤ #X`. -/
theorem not_exists_pos_forall_addHigherEnergy_intMomentCurveImage_two_le
    {k : ℕ} (hk : 2 ≤ k) {θ : ℝ} (hθ : θ < max (k : ℝ) ((2 * k : ℝ) - 3)) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ X : Finset ℤ, 2 ≤ #X →
      (Finset.addHigherEnergy k 2 (intMomentCurveImage 2 X) : ℝ) ≤ C * (#X : ℝ) ^ θ := by
  rintro ⟨C, hC, hbound⟩
  rcases lt_max_iff.mp hθ with hlt_k | hlt_2k
  · obtain ⟨N, hN2, hnot⟩ := exists_nat_ge_two_not_rpow_le_mul hlt_k hC
    let X : Finset ℤ := Finset.Icc 1 (N : ℤ)
    have hcardX : #X = N := by simp only [X, Int.card_Icc]; omega
    have hlow : (N : ℝ) ^ (k : ℝ) ≤
        (Finset.addHigherEnergy k 2 (intMomentCurveImage 2 X) : ℝ) := by
      rw [Real.rpow_natCast, ← hcardX]
      exact_mod_cast card_pow_le_addHigherEnergy_intMomentCurveImage (by omega : 1 ≤ 2) k X
    have hup := hbound X (by omega)
    rw [hcardX] at hup
    exact hnot (hlow.trans hup)
  · have hk3_pos : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
    obtain ⟨N, hN2, hnot⟩ :=
      exists_nat_ge_two_not_rpow_le_mul hlt_2k (mul_pos hC hk3_pos)
    let X : Finset ℤ := Finset.Icc 1 (N : ℤ)
    have hcardX : #X = N := by simp only [X, Int.card_Icc]; omega
    have hlow := rpow_sub_three_div_le_addHigherEnergy_intMomentCurveImage_two_Icc hN2 hk
    have hup := hbound X (by omega)
    rw [show (#X : ℝ) = (N : ℝ) from by exact_mod_cast hcardX] at hlow hup
    have hchain : (N : ℝ) ^ ((2 * k : ℝ) - 3) / (k : ℝ) ^ 3 ≤ C * (N : ℝ) ^ θ :=
      hlow.trans hup
    exact hnot (by
      have hdiv := (div_le_iff₀ hk3_pos).mp hchain
      nlinarith)

end EuclideanSpace

end PaperLib
