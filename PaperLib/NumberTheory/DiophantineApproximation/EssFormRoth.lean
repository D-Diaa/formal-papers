/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.Height.MvPolynomial
public import TauCeti.RingTheory.MvPolynomial.FormIndex.Dehomogenize
public import TauCeti.RingTheory.MvPolynomial.FormIndex.Hyperplane
public import TauCeti.RingTheory.MvPolynomial.FormIndex.Specialization

import TauCeti.NumberTheory.DiophantineApproximation.Roth.IndexEstimate
import TauCeti.NumberTheory.Height.Affine
import TauCeti.RingTheory.MvPolynomial.WeightedIndex

/-!
# Linear-form Roth's lemma

This file proves **Linear-Form Roth's Lemma** (`TauCeti.formIndex_le_of_logHeight_le`), bounding the
index `MvPolynomial.formIndex d M P` of a nonzero multihomogeneous polynomial `P` in `m` blocks of
`N ≥ 2` variables along nonzero linear forms `M h`, by reduction to the coordinate Roth's lemma
`TauCeti.weightedIndex_le_of_logHeight_le`.

## Proof outline

1. **Coordinate selection**: In each block `h`, pick `i₀ h` with `M h (i₀ h) ≠ 0`. Scaling `M h` by
   `(M h (i₀ h))⁻¹` bounds `Height.logHeight (M h)` by the sum of `Height.logHeight₁` of
   `-M h i / M h (i₀ h)` over `i ≠ i₀ h`, yielding `i₁ h ≠ i₀ h` with
   `Height.logHeight (M h) / N ≤ Height.logHeight₁ (β h)` where `β h = -M h (i₁ h) / M h (i₀ h)`.
2. **Two-coordinate truncation**: Let `M'` keep only coordinates `i₀ h` and `i₁ h` of `M`, and let
   `Φ = substForm M' i₀ ∘ substFormInv M i₀`. Then `formIndex d M' (Φ P) = formIndex d M P`, and
   `Φ (X (h, i₀ h)) - X (h, i₀ h)` is a linear combination of the remaining `Y`-variables.
3. **Minimal `Y`-degree extraction**: Let `s₀ ∈ P.support` minimize total `Y`-degree `k₀`, with
   `Y`-exponent part `μ`. Since `Φ (monomial s c) - monomial s c` strictly increases `Y`-degree,
   `Φ P` and `P` agree on all monomials of `Y`-degree `k₀`. Extracting the `Y`-part `μ` commutes
   with `substFormInv M' i₀`, giving a nonzero polynomial `P_μ` in the `(i₀, i₁)`-variables with
   `formIndex d M P ≤ formIndex d M' P_μ`.
4. **Dehomogenization**: Setting `X (h, i₀ h) ↦ X h`, `X (h, i₁ h) ↦ 1`, and `Y`-variables to `0`
   maps `P_μ` to a nonzero `Q : MvPolynomial (Fin m) K` with `Q.degreeOf h ≤ d h`,
   `Q.logHeight ≤ P.logHeight`, and `formIndex d M' P_μ ≤ weightedIndex d β Q`.
5. **Conclusion**: Apply `TauCeti.weightedIndex_le_of_logHeight_le` to `Q`.

## Main results

* `TauCeti.formIndex_le_of_logHeight_le`: Linear-form Roth's lemma in terms of `θ`.
* `TauCeti.formIndex_le_of_logHeight_le_sigma`: Convenience form in terms of `σ = θ ^ 2 ^ (m - 1)`.
-/

public section

namespace TauCeti

open Finset MvPolynomial
open scoped ENNReal Pointwise

/-! ### Step 1: Coordinate selection -/

section CoordinateSelection

variable {K : Type*} [Field K] [Height.AdmissibleAbsValues K]

/-- Pigeonhole on coordinate ratios: if `2 ≤ N` and `v i₀ ≠ 0`, there exists `i₁ ≠ i₀` such that
`Height.logHeight v / N ≤ Height.logHeight₁ (-v i₁ / v i₀)`. -/
private theorem exists_ne_logHeight_div_le_logHeight₁ {N : ℕ} (hN : 2 ≤ N) {v : Fin N → K}
    {i₀ : Fin N} (hi₀ : v i₀ ≠ 0) :
    ∃ i₁ : Fin N, i₁ ≠ i₀ ∧
      Height.logHeight v / (N : ℝ) ≤ Height.logHeight₁ (-v i₁ / v i₀) := by
  let e : Option {i : Fin N // i ≠ i₀} ≃ Fin N :=
    { toFun := fun o ↦ o.elim i₀ Subtype.val
      invFun := fun i ↦ if h : i = i₀ then none else some ⟨i, h⟩
      left_inv := fun o ↦ by cases o with | none => simp | some j => simp [j.prop]
      right_inv := fun i ↦ by by_cases h : i = i₀ <;> simp [h] }
  have hcomp : ((v i₀)⁻¹ • v) ∘ e =
      fun o : Option {i : Fin N // i ≠ i₀} ↦ o.elim 1 (fun i ↦ v i.1 / v i₀) := by
    funext o
    cases o with
    | none => simp [e, inv_mul_cancel₀ hi₀]
    | some j => simp [e, div_eq_inv_mul]
  have hsum_le : Height.logHeight v ≤
      ∑ i ∈ univ.erase i₀, Height.logHeight₁ (-v i / v i₀) := by
    have hle : Height.logHeight v ≤
        ∑ i : {i : Fin N // i ≠ i₀}, Height.logHeight₁ (v i.1 / v i₀) := by
      rw [← Height.logHeight_smul_eq_logHeight v (inv_ne_zero hi₀),
        ← Height.logHeight_comp_equiv e, hcomp, Height.logHeight_eq_log_mulHeight,
        ← Height.mulHeightAff_def, ← Height.logHeightAff_eq_log_mulHeightAff]
      exact Height.logHeightAff_le_sum_logHeight₁ _
    refine hle.trans_eq ?_
    rw [← Finset.sum_subtype (univ.erase i₀) (by simp) (fun i ↦ Height.logHeight₁ (v i / v i₀))]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [neg_div, Height.logHeight₁_neg]
  have hcard : #(univ.erase i₀) = N - 1 := by simp [card_erase_of_mem]
  have hne : (univ.erase i₀).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i₁, hi₁, hmax⟩ :=
    (univ.erase i₀).exists_max_image (fun i ↦ Height.logHeight₁ (-v i / v i₀)) hne
  refine ⟨i₁, Finset.ne_of_mem_erase hi₁, ?_⟩
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ))]
  have hbound : Height.logHeight v ≤
      (#(univ.erase i₀) : ℝ) * Height.logHeight₁ (-v i₁ / v i₀) := by
    calc Height.logHeight v
        ≤ ∑ i ∈ univ.erase i₀, Height.logHeight₁ (-v i / v i₀) := hsum_le
      _ ≤ ∑ _i ∈ univ.erase i₀, Height.logHeight₁ (-v i₁ / v i₀) := Finset.sum_le_sum hmax
      _ = (#(univ.erase i₀) : ℝ) * Height.logHeight₁ (-v i₁ / v i₀) := by simp [nsmul_eq_mul]
  have hleN : (#(univ.erase i₀) : ℝ) ≤ (N : ℝ) := by
    rw [hcard]; exact_mod_cast Nat.sub_le N 1
  have h0 : 0 ≤ Height.logHeight₁ (-v i₁ / v i₀) := Height.zero_le_logHeight₁ _
  nlinarith

end CoordinateSelection

/-! ### Step 2: Two-coordinate truncation and upper-triangular automorphism -/

section Truncation

variable {K : Type*} [Field K] {m N : ℕ}

/-- Two-coordinate truncation of linear forms `M`, retaining only coordinates `i₀ h` and `i₁ h`. -/
private def truncForm (M : Fin m → Fin N → K) (i₀ i₁ : Fin m → Fin N) : Fin m → Fin N → K :=
  fun h i ↦ if i = i₀ h ∨ i = i₁ h then M h i else 0

/-- The upper-triangular automorphism sending `M h (X h)` to `truncForm M i₀ i₁ h (X h)`. -/
private noncomputable def upperTri (M : Fin m → Fin N → K) (i₀ i₁ : Fin m → Fin N) :
    MvPolynomial (Fin m × Fin N) K →ₐ[K] MvPolynomial (Fin m × Fin N) K :=
  (substForm (truncForm M i₀ i₁) i₀).comp (substFormInv M i₀)

private theorem upperTri_X_self (M : Fin m → Fin N → K) {i₀ i₁ : Fin m → Fin N}
    (hi₀ : ∀ h, M h (i₀ h) ≠ 0) (hne : ∀ h, i₁ h ≠ i₀ h) (h : Fin m) :
    upperTri M i₀ i₁ (X (h, i₀ h)) =
      X (h, i₀ h) -
        ∑ j ∈ (univ.erase (i₀ h)).erase (i₁ h),
          C ((M h (i₀ h))⁻¹ * M h j) * X (h, j) := by
  simp only [upperTri, AlgHom.comp_apply, substFormInv_X_self, map_mul, map_sub, map_sum,
    algHom_C, algebraMap_eq, substForm_X_self]
  have hfix :
      ∑ j ∈ univ.erase (i₀ h), C (M h j) * substForm (truncForm M i₀ i₁) i₀ (X (h, j)) =
        ∑ j ∈ univ.erase (i₀ h), C (M h j) * X (h, j) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [substForm_X_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hfix]
  have hi1_mem : i₁ h ∈ univ.erase (i₀ h) := Finset.mem_erase.mpr ⟨hne h, mem_univ _⟩
  have hsumM' : ∑ j : Fin N, C (truncForm M i₀ i₁ h j) * X (h, j) =
      C (M h (i₀ h)) * X (h, i₀ h) + C (M h (i₁ h)) * X (h, i₁ h) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ (i₀ h)), ← Finset.add_sum_erase _ _ hi1_mem]
    have hzero :
        ∑ j ∈ (univ.erase (i₀ h)).erase (i₁ h), C (truncForm M i₀ i₁ h j) * X (h, j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have h1 : j ≠ i₁ h := (Finset.mem_erase.mp hj).1
        have h0 : j ≠ i₀ h := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [truncForm, h0, h1]
    rw [hzero, add_zero]
    simp [truncForm]
  have hsumM : ∑ j ∈ univ.erase (i₀ h), C (M h j) * X (h, j) =
      C (M h (i₁ h)) * X (h, i₁ h) +
        ∑ j ∈ (univ.erase (i₀ h)).erase (i₁ h), C (M h j) * X (h, j) :=
    (Finset.add_sum_erase _ _ hi1_mem).symm
  have hcancel :
      C (M h (i₀ h)) * X (h, i₀ h) + C (M h (i₁ h)) * X (h, i₁ h) -
        (C (M h (i₁ h)) * X (h, i₁ h) +
          ∑ j ∈ (univ.erase (i₀ h)).erase (i₁ h), C (M h j) * X (h, j)) =
      C (M h (i₀ h)) * X (h, i₀ h) -
        ∑ j ∈ (univ.erase (i₀ h)).erase (i₁ h), C (M h j) * X (h, j) := by abel
  rw [hsumM', hsumM, hcancel, mul_sub, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ (hi₀ h), C_1, one_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, ← C_mul]

end Truncation

/-! ### Step 3: Minimal `Y`-degree extraction -/

section Extraction

variable {K : Type*} [Field K] {m N : ℕ}

/-- Predicate identifying the `Y`-variables `X (h, i)` with `i ≠ i₀ h` and `i ≠ i₁ h`. -/
private def isY (i₀ i₁ : Fin m → Fin N) (p : Fin m × Fin N) : Prop :=
  p.2 ≠ i₀ p.1 ∧ p.2 ≠ i₁ p.1

private instance (i₀ i₁ : Fin m → Fin N) : DecidablePred (isY i₀ i₁) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- The `Y`-coordinate part of an exponent vector. -/
private def yPart (i₀ i₁ : Fin m → Fin N) (s : Fin m × Fin N →₀ ℕ) : Fin m × Fin N →₀ ℕ :=
  s.filter (isY i₀ i₁)

/-- The `(i₀, i₁)`-coordinate part of an exponent vector. -/
private def xyPart (i₀ i₁ : Fin m → Fin N) (s : Fin m × Fin N →₀ ℕ) : Fin m × Fin N →₀ ℕ :=
  s.filter (fun p ↦ ¬ isY i₀ i₁ p)

/-- The total degree of an exponent vector in the `Y`-variables. -/
private def yDeg (i₀ i₁ : Fin m → Fin N) (s : Fin m × Fin N →₀ ℕ) : ℕ :=
  ∑ p : Fin m × Fin N, yPart i₀ i₁ s p

private theorem yPart_add_xyPart (i₀ i₁ : Fin m → Fin N) (s : Fin m × Fin N →₀ ℕ) :
    yPart i₀ i₁ s + xyPart i₀ i₁ s = s :=
  Finsupp.filter_add_filter_not s (isY i₀ i₁)

private theorem yPart_xyPart (i₀ i₁ : Fin m → Fin N) (s : Fin m × Fin N →₀ ℕ) :
    yPart i₀ i₁ (xyPart i₀ i₁ s) = 0 := by
  ext p; by_cases hp : isY i₀ i₁ p <;> simp [yPart, xyPart, hp]

private theorem xyPart_yPart (i₀ i₁ : Fin m → Fin N) (s : Fin m × Fin N →₀ ℕ) :
    xyPart i₀ i₁ (yPart i₀ i₁ s) = 0 := by
  ext p; by_cases hp : isY i₀ i₁ p <;> simp [yPart, xyPart, hp]

private theorem yPart_yPart (i₀ i₁ : Fin m → Fin N) (s : Fin m × Fin N →₀ ℕ) :
    yPart i₀ i₁ (yPart i₀ i₁ s) = yPart i₀ i₁ s := by
  ext p; by_cases hp : isY i₀ i₁ p <;> simp [yPart, hp]

private theorem yPart_add (i₀ i₁ : Fin m → Fin N) (s t : Fin m × Fin N →₀ ℕ) :
    yPart i₀ i₁ (s + t) = yPart i₀ i₁ s + yPart i₀ i₁ t :=
  Finsupp.filter_add

private theorem xyPart_add (i₀ i₁ : Fin m → Fin N) (s t : Fin m × Fin N →₀ ℕ) :
    xyPart i₀ i₁ (s + t) = xyPart i₀ i₁ s + xyPart i₀ i₁ t :=
  Finsupp.filter_add

private theorem apply_eq_zero_of_yPart_eq_zero {i₀ i₁ : Fin m → Fin N} {v : Fin m × Fin N →₀ ℕ}
    (hv : yPart i₀ i₁ v = 0) {p : Fin m × Fin N} (hp : isY i₀ i₁ p) : v p = 0 := by
  have h := DFunLike.congr_fun hv p
  simpa [yPart, Finsupp.filter_apply, hp] using h

private theorem yDeg_add (i₀ i₁ : Fin m → Fin N) (s t : Fin m × Fin N →₀ ℕ) :
    yDeg i₀ i₁ (s + t) = yDeg i₀ i₁ s + yDeg i₀ i₁ t := by
  simp only [yDeg, yPart_add, Finsupp.add_apply, Finset.sum_add_distrib]

private theorem yDeg_single (i₀ i₁ : Fin m → Fin N) (p : Fin m × Fin N) (k : ℕ) :
    yDeg i₀ i₁ (Finsupp.single p k) = if isY i₀ i₁ p then k else 0 := by
  by_cases hp : isY i₀ i₁ p
  · simp [yDeg, yPart, Finsupp.filter_single_of_pos _ hp, hp]
  · simp [yDeg, yPart, Finsupp.filter_single_of_neg _ hp, hp]

/-- Every monomial in `G` has `Y`-degree at least `k`. -/
private def HasMinYDeg (i₀ i₁ : Fin m → Fin N) (k : ℕ)
    (G : MvPolynomial (Fin m × Fin N) K) : Prop :=
  ∀ u ∈ G.support, k ≤ yDeg i₀ i₁ u

private theorem HasMinYDeg.add {i₀ i₁ : Fin m → Fin N} {k : ℕ}
    {G₁ G₂ : MvPolynomial (Fin m × Fin N) K}
    (h₁ : HasMinYDeg i₀ i₁ k G₁) (h₂ : HasMinYDeg i₀ i₁ k G₂) :
    HasMinYDeg i₀ i₁ k (G₁ + G₂) := fun u hu ↦
  (Finset.mem_union.mp (MvPolynomial.support_add hu)).elim (h₁ u) (h₂ u)

private theorem HasMinYDeg.mul {i₀ i₁ : Fin m → Fin N} {k₁ k₂ : ℕ}
    {G₁ G₂ : MvPolynomial (Fin m × Fin N) K}
    (h₁ : HasMinYDeg i₀ i₁ k₁ G₁) (h₂ : HasMinYDeg i₀ i₁ k₂ G₂) :
    HasMinYDeg i₀ i₁ (k₁ + k₂) (G₁ * G₂) := fun u hu ↦ by
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul G₁ G₂ hu)
  rw [yDeg_add]
  exact Nat.add_le_add (h₁ u₁ hu₁) (h₂ u₂ hu₂)

private theorem HasMinYDeg.sum {α : Type*} {i₀ i₁ : Fin m → Fin N} {k : ℕ}
    {s : Finset α} {f : α → MvPolynomial (Fin m × Fin N) K}
    (h : ∀ a ∈ s, HasMinYDeg i₀ i₁ k (f a)) :
    HasMinYDeg i₀ i₁ k (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro u hu; simp at hu
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun b hb ↦ h b (mem_insert_of_mem hb))

private theorem hasMinYDeg_upperTri_sub_mul {M : Fin m → Fin N → K} {i₀ i₁ : Fin m → Fin N}
    {k₁ k₂ : ℕ} {A B : MvPolynomial (Fin m × Fin N) K}
    (hA : HasMinYDeg i₀ i₁ k₁ A) (hdA : HasMinYDeg i₀ i₁ (k₁ + 1) (upperTri M i₀ i₁ A - A))
    (hB : HasMinYDeg i₀ i₁ k₂ B) (hdB : HasMinYDeg i₀ i₁ (k₂ + 1) (upperTri M i₀ i₁ B - B)) :
    HasMinYDeg i₀ i₁ (k₁ + k₂ + 1) (upperTri M i₀ i₁ (A * B) - A * B) := by
  have hid : upperTri M i₀ i₁ (A * B) - A * B =
      (upperTri M i₀ i₁ A - A) * (upperTri M i₀ i₁ B - B) +
        (upperTri M i₀ i₁ A - A) * B + A * (upperTri M i₀ i₁ B - B) := by
    rw [map_mul]; ring
  rw [hid]
  refine (HasMinYDeg.add (fun u hu ↦ (by omega : k₁ + k₂ + 1 ≤ k₁ + 1 + (k₂ + 1)).trans
    (hdA.mul hdB u hu)) (fun u hu ↦ (by omega : k₁ + k₂ + 1 ≤ k₁ + 1 + k₂).trans
      (hdA.mul hB u hu))).add (fun u hu ↦ (by omega : k₁ + k₂ + 1 ≤ k₁ + (k₂ + 1)).trans
        (hA.mul hdB u hu))

private theorem hasMinYDeg_upperTri_sub_monomial {M : Fin m → Fin N → K} {i₀ i₁ : Fin m → Fin N}
    (hi₀ : ∀ h, M h (i₀ h) ≠ 0) (hne : ∀ h, i₁ h ≠ i₀ h) (s : Fin m × Fin N →₀ ℕ) (c : K) :
    HasMinYDeg i₀ i₁ (yDeg i₀ i₁ s + 1) (upperTri M i₀ i₁ (monomial s c) - monomial s c) := by
  have hX : ∀ p : Fin m × Fin N,
      HasMinYDeg i₀ i₁ (yDeg i₀ i₁ (Finsupp.single p 1) + 1) (upperTri M i₀ i₁ (X p) - X p) := by
    rintro ⟨h, i⟩
    by_cases hi : i = i₀ h
    · subst hi
      have hy0 : yDeg i₀ i₁ (Finsupp.single (h, i₀ h) 1) = 0 := by rw [yDeg_single]; simp [isY]
      rw [hy0, zero_add, upperTri_X_self M hi₀ hne h, sub_sub_cancel_left]
      intro u hu
      have hu' : u ∈ (∑ j ∈ (univ.erase (i₀ h)).erase (i₁ h),
          C ((M h (i₀ h))⁻¹ * M h j) * X (h, j)).support := by simpa using hu
      refine HasMinYDeg.sum (fun j hj ↦ ?_) u hu'
      have hj1 : j ≠ i₁ h := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ i₀ h := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hC : HasMinYDeg i₀ i₁ 0 (C ((M h (i₀ h))⁻¹ * M h j)) := fun _ _ ↦ Nat.zero_le _
      have hXj : HasMinYDeg i₀ i₁ 1 (X (h, j) : MvPolynomial (Fin m × Fin N) K) := fun w hw ↦ by
        have hw' : w = Finsupp.single (h, j) 1 := by simpa [MvPolynomial.support_X] using hw
        subst hw'; rw [yDeg_single]; simp [isY, hj0, hj1]
      simpa using hC.mul hXj
    · intro u hu; simp [upperTri, hi] at hu
  have h1 : ∀ t : Fin m × Fin N →₀ ℕ,
      HasMinYDeg i₀ i₁ (yDeg i₀ i₁ t + 1)
        (upperTri M i₀ i₁ (monomial t (1 : K)) - monomial t 1) := by
    intro t
    induction t using Finsupp.induction with
    | zero => intro u hu; simp at hu
    | single_add p a t _ _ ih =>
      have hpow : ∀ n : ℕ,
          HasMinYDeg i₀ i₁ (yDeg i₀ i₁ (Finsupp.single p n) + 1)
            (upperTri M i₀ i₁ (X p ^ n) - X p ^ n) := by
        intro n
        induction n with
        | zero => intro u hu; simp at hu
        | succ n ihn =>
          have hadd : Finsupp.single p (n + 1) = Finsupp.single p n + Finsupp.single p 1 := by
            rw [← Finsupp.single_add]
          rw [pow_succ, hadd, yDeg_add]
          refine hasMinYDeg_upperTri_sub_mul (fun u hu ↦ ?_) ihn (fun u hu ↦ ?_) (hX p)
          · rw [X_pow_eq_monomial] at hu
            rcases Finset.mem_singleton.mp (support_monomial_subset hu) with rfl; exact le_rfl
          · have hu' : u = Finsupp.single p 1 := by simpa [MvPolynomial.support_X] using hu
            subst hu'; exact le_rfl
      have hsplit : monomial (Finsupp.single p a + t) (1 : K) = X p ^ a * monomial t 1 := by
        rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      rw [hsplit, yDeg_add]
      refine hasMinYDeg_upperTri_sub_mul (fun u hu ↦ ?_) (hpow a) (fun u hu ↦ ?_) ih
      · rw [X_pow_eq_monomial] at hu
        rcases Finset.mem_singleton.mp (support_monomial_subset hu) with rfl; exact le_rfl
      · rcases Finset.mem_singleton.mp (support_monomial_subset hu) with rfl; exact le_rfl
  have hmc : monomial s c = C c * monomial s 1 := by rw [C_mul_monomial, mul_one]
  rw [hmc, map_mul, algHom_C, algebraMap_eq, ← mul_sub]
  simpa using (show HasMinYDeg i₀ i₁ 0 (C c) from fun _ _ ↦ Nat.zero_le _).mul (h1 s)

/-- Extract the coefficient of the `Y`-monomial `μ`, yielding a polynomial in the `(i₀, i₁)`
variables. -/
private noncomputable def extractY (i₀ i₁ : Fin m → Fin N) (μ : Fin m × Fin N →₀ ℕ)
    (F : MvPolynomial (Fin m × Fin N) K) : MvPolynomial (Fin m × Fin N) K :=
  ∑ s ∈ F.support.filter (fun s ↦ yPart i₀ i₁ s = μ),
    monomial (xyPart i₀ i₁ s) (F.coeff s)

private theorem coeff_extractY {i₀ i₁ : Fin m → Fin N} {μ : Fin m × Fin N →₀ ℕ}
    (hμ : yPart i₀ i₁ μ = μ) (F : MvPolynomial (Fin m × Fin N) K)
    (v : Fin m × Fin N →₀ ℕ) :
    (extractY i₀ i₁ μ F).coeff v = if yPart i₀ i₁ v = 0 then F.coeff (v + μ) else 0 := by
  classical
  have hxyμ : xyPart i₀ i₁ μ = 0 := by rw [← hμ]; exact xyPart_yPart i₀ i₁ μ
  rw [extractY, coeff_sum]
  simp only [coeff_monomial]
  split_ifs with hv
  · have hxyv : xyPart i₀ i₁ v = v := by
      have := yPart_add_xyPart i₀ i₁ v; rwa [hv, zero_add] at this
    by_cases hmem : v + μ ∈ F.support
    · have hmem' : v + μ ∈ F.support.filter (fun s ↦ yPart i₀ i₁ s = μ) :=
        Finset.mem_filter.mpr ⟨hmem, by rw [yPart_add, hv, hμ, zero_add]⟩
      rw [Finset.sum_eq_single (v + μ)]
      · have hxy : xyPart i₀ i₁ (v + μ) = v := by rw [xyPart_add, hxyv, hxyμ, add_zero]
        simp [hxy]
      · intro s hs hsne
        refine ite_eq_right fun heq ↦ hsne ?_
        rw [← yPart_add_xyPart i₀ i₁ s, (Finset.mem_filter.mp hs).2, heq, add_comm]
      · intro hnot; exact (hnot hmem').elim
    · rw [notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun s hs ↦ ite_eq_right fun heq ↦ hmem ?_
      have hs' : s = v + μ := by
        rw [← yPart_add_xyPart i₀ i₁ s, (Finset.mem_filter.mp hs).2, heq, add_comm]
      rw [← hs']; exact (Finset.mem_filter.mp hs).1
  · refine Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun heq ↦ hv ?_
    rw [← heq]; exact yPart_xyPart i₀ i₁ s

private theorem extractY_upperTri_eq {M : Fin m → Fin N → K} {i₀ i₁ : Fin m → Fin N}
    (hi₀ : ∀ h, M h (i₀ h) ≠ 0) (hne : ∀ h, i₁ h ≠ i₀ h) {μ : Fin m × Fin N →₀ ℕ}
    (hμ : yPart i₀ i₁ μ = μ) {P : MvPolynomial (Fin m × Fin N) K}
    (hmin : HasMinYDeg i₀ i₁ (yDeg i₀ i₁ μ) P) :
    extractY i₀ i₁ μ (upperTri M i₀ i₁ P) = extractY i₀ i₁ μ P := by
  have hdiff : HasMinYDeg i₀ i₁ (yDeg i₀ i₁ μ + 1) (upperTri M i₀ i₁ P - P) := by
    have hPeq : upperTri M i₀ i₁ P - P =
        ∑ s ∈ P.support, (upperTri M i₀ i₁ (monomial s (P.coeff s)) - monomial s (P.coeff s)) := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum, ← Finset.sum_sub_distrib]
    rw [hPeq]
    exact HasMinYDeg.sum fun s hs u hu ↦
      (Nat.add_le_add_right (hmin s hs) 1).trans
        (hasMinYDeg_upperTri_sub_monomial hi₀ hne s (P.coeff s) u hu)
  ext v
  rw [coeff_extractY hμ, coeff_extractY hμ]
  split_ifs with hv
  · have h0 : (upperTri M i₀ i₁ P - P).coeff (v + μ) = 0 := by
      by_contra hne0
      have hle := hdiff (v + μ) (mem_support_iff.mpr hne0)
      rw [yDeg_add, show yDeg i₀ i₁ v = 0 by simp [yDeg, hv], zero_add] at hle
      omega
    rwa [coeff_sub, sub_eq_zero] at h0
  · rfl

/-- Polynomials involving only the `(i₀, i₁)`-variables. -/
private def IsXY (i₀ i₁ : Fin m → Fin N) (G : MvPolynomial (Fin m × Fin N) K) : Prop :=
  ∀ w ∈ G.support, yPart i₀ i₁ w = 0

private theorem IsXY.mul {i₀ i₁ : Fin m → Fin N} {G₁ G₂ : MvPolynomial (Fin m × Fin N) K}
    (h₁ : IsXY i₀ i₁ G₁) (h₂ : IsXY i₀ i₁ G₂) : IsXY i₀ i₁ (G₁ * G₂) := fun w hw ↦ by
  obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul G₁ G₂ hw)
  rw [yPart_add, h₁ w₁ hw₁, h₂ w₂ hw₂, add_zero]

private theorem isXY_C (i₀ i₁ : Fin m → Fin N) (c : K) :
    IsXY i₀ i₁ (C c : MvPolynomial (Fin m × Fin N) K) := fun w hw ↦ by
  rw [C_apply] at hw
  rcases Finset.mem_singleton.mp (support_monomial_subset hw) with rfl
  simp [yPart, Finsupp.filter_zero]

private theorem isXY_substFormInv_truncForm_monomial (M : Fin m → Fin N → K)
    {i₀ i₁ : Fin m → Fin N} (v : Fin m × Fin N →₀ ℕ) (hv : yPart i₀ i₁ v = 0) (c : K) :
    IsXY i₀ i₁ (substFormInv (truncForm M i₀ i₁) i₀ (monomial v c)) := by
  have hX : ∀ p : Fin m × Fin N, ¬ isY i₀ i₁ p →
      IsXY i₀ i₁ (X p : MvPolynomial (Fin m × Fin N) K) := fun p hp w hw ↦ by
    have hw' : w = Finsupp.single p 1 := by simpa [MvPolynomial.support_X] using hw
    subst hw'; exact Finsupp.filter_single_of_neg _ hp
  have hsubX : ∀ p : Fin m × Fin N, ¬ isY i₀ i₁ p →
      IsXY i₀ i₁ (substFormInv (truncForm M i₀ i₁) i₀ (X p)) := by
    rintro ⟨h, i⟩ hp
    by_cases hi : i = i₀ h
    · subst hi
      rw [substFormInv_X_self]
      refine (isXY_C i₀ i₁ _).mul (fun w hw ↦ ?_)
      rw [sub_eq_add_neg] at hw
      rcases Finset.mem_union.mp (MvPolynomial.support_add hw) with hw₁ | hw₂
      · exact hX _ hp w hw₁
      · have hw₂' : w ∈ (∑ j ∈ univ.erase (i₀ h),
            C (truncForm M i₀ i₁ h j) * X (h, j)).support := by
          rwa [MvPolynomial.support_neg] at hw₂
        have hsum : ∀ s : Finset (Fin N),
            IsXY i₀ i₁ (∑ j ∈ s, C (truncForm M i₀ i₁ h j) * X (h, j)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro u hu; simp at hu
          | insert j s hj ih =>
            rw [Finset.sum_insert hj]
            intro u hu
            rcases Finset.mem_union.mp (MvPolynomial.support_add hu) with hu₁ | hu₂
            · by_cases hYj : isY i₀ i₁ (h, j)
              · simp [truncForm, hYj.1, hYj.2] at hu₁
              · exact ((isXY_C i₀ i₁ _).mul (hX _ hYj)) u hu₁
            · exact ih u hu₂
        exact hsum _ w hw₂'
    · rw [substFormInv_X_of_ne hi]; exact hX _ hp
  rw [monomial_eq, map_mul, algHom_C, algebraMap_eq]
  refine (isXY_C i₀ i₁ c).mul ?_
  rw [Finsupp.prod, map_prod]
  have hprod : ∀ s : Finset (Fin m × Fin N), (∀ p ∈ s, ¬ isY i₀ i₁ p) →
      IsXY i₀ i₁ (∏ p ∈ s, substFormInv (truncForm M i₀ i₁) i₀ (X p ^ v p)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simpa using isXY_C i₀ i₁ (1 : K)
    | insert p s hp ih =>
      rw [Finset.prod_insert hp, map_pow]
      have hpow : ∀ n : ℕ, IsXY i₀ i₁ (substFormInv (truncForm M i₀ i₁) i₀ (X p) ^ n) := by
        intro n
        induction n with
        | zero => simpa using isXY_C i₀ i₁ (1 : K)
        | succ n ihn => rw [pow_succ]; exact ihn.mul (hsubX p (hs p (mem_insert_self p s)))
      exact (hpow (v p)).mul (ih fun q hq ↦ hs q (mem_insert_of_mem hq))
  refine hprod v.support fun p hp hY ↦ ?_
  have h0 : v p = 0 := by
    have := DFunLike.congr_fun hv p; simpa [yPart, hY] using this
  exact Finsupp.mem_support_iff.mp hp h0

private theorem substFormInv_truncForm_extractY (M : Fin m → Fin N → K)
    {i₀ i₁ : Fin m → Fin N} {μ : Fin m × Fin N →₀ ℕ} (hμ : yPart i₀ i₁ μ = μ)
    (F : MvPolynomial (Fin m × Fin N) K) :
    substFormInv (truncForm M i₀ i₁) i₀ (extractY i₀ i₁ μ F) =
      extractY i₀ i₁ μ (substFormInv (truncForm M i₀ i₁) i₀ F) := by
  have hadd : ∀ F₁ F₂ : MvPolynomial (Fin m × Fin N) K,
      extractY i₀ i₁ μ (F₁ + F₂) = extractY i₀ i₁ μ F₁ + extractY i₀ i₁ μ F₂ := by
    intro F₁ F₂; ext v
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_extractY hμ]
    split_ifs <;> simp
  induction F using MvPolynomial.induction_on' with
  | monomial u c =>
    have hmon : extractY i₀ i₁ μ (monomial u c) =
        if yPart i₀ i₁ u = μ then monomial (xyPart i₀ i₁ u) c else 0 := by
      ext v
      rw [coeff_extractY hμ]
      split_ifs with h1 h2 h2
      · simp only [coeff_monomial]
        by_cases heq : u = v + μ
        · have hxy : xyPart i₀ i₁ u = v := by
            have hv' : xyPart i₀ i₁ v = v := by
              have := yPart_add_xyPart i₀ i₁ v; rwa [h1, zero_add] at this
            rw [heq, xyPart_add, ← hμ, xyPart_yPart, add_zero, hv']
          rw [ite_eq_left heq, ite_eq_left hxy]
        · have hxy : xyPart i₀ i₁ u ≠ v := fun hxy ↦ heq <| by
            rw [← yPart_add_xyPart i₀ i₁ u, h2, hxy, add_comm]
          simp [heq, hxy]
      · simp only [coeff_monomial]
        have hne' : u ≠ v + μ := fun heq ↦ h2 <| by rw [heq, yPart_add, h1, hμ, zero_add]
        simp [hne']
      · simp only [coeff_monomial]
        have hne' : xyPart i₀ i₁ u ≠ v := fun hxy ↦ h1 <| by rw [← hxy]; exact yPart_xyPart i₀ i₁ u
        simp [hne']
      · simp
    rw [hmon]
    have hsplit : monomial u c = monomial (xyPart i₀ i₁ u) c * monomial (yPart i₀ i₁ u) 1 := by
      rw [monomial_mul_monomial, mul_one, add_comm, yPart_add_xyPart]
    have hyfix : substFormInv (truncForm M i₀ i₁) i₀ (monomial (yPart i₀ i₁ u) (1 : K)) =
        monomial (yPart i₀ i₁ u) 1 := by
      rw [monomial_eq, C_1, one_mul, Finsupp.prod, map_prod]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hY : isY i₀ i₁ p := by
        by_contra hnotY
        have h0 : yPart i₀ i₁ u p = 0 := by simp [yPart, hnotY]
        exact Finsupp.mem_support_iff.mp hp h0
      rw [map_pow, substFormInv_X_of_ne hY.1]
    set G := substFormInv (truncForm M i₀ i₁) i₀ (monomial (xyPart i₀ i₁ u) c)
    have hG : IsXY i₀ i₁ G :=
      isXY_substFormInv_truncForm_monomial M _ (yPart_xyPart i₀ i₁ u) c
    rw [hsplit, map_mul, hyfix]
    split_ifs with heq
    · ext v
      rw [coeff_extractY hμ]
      split_ifs with hv
      · rw [heq, coeff_mul_monomial, mul_one]
      · by_contra hne0; exact hv (hG v (mem_support_iff.mpr hne0))
    · rw [map_zero]
      ext v
      rw [coeff_extractY hμ]
      split_ifs with hv
      · simp only [AddMonoidAlgebra.coeff_zero]
        symm
        by_contra hne0
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp
          (MvPolynomial.support_mul G (monomial (yPart i₀ i₁ u) 1) (mem_support_iff.mpr hne0))
        rcases Finset.mem_singleton.mp (support_monomial_subset hb) with rfl
        have hy := congrArg (yPart i₀ i₁) hab
        rw [yPart_add, yPart_add, hG a ha, yPart_yPart, hv, hμ, zero_add, zero_add] at hy
        exact heq hy
      · simp
  | add F₁ F₂ ih₁ ih₂ =>
    rw [hadd, map_add, map_add, hadd, ih₁, ih₂]

private theorem formIndex_le_formIndex_extractY (d : Fin m → ℕ) (M : Fin m → Fin N → K)
    {i₀ i₁ : Fin m → Fin N} (hi₀ : ∀ h, M h (i₀ h) ≠ 0) (hne : ∀ h, i₁ h ≠ i₀ h)
    {μ : Fin m × Fin N →₀ ℕ} (hμ : yPart i₀ i₁ μ = μ)
    {P : MvPolynomial (Fin m × Fin N) K} (hmin : HasMinYDeg i₀ i₁ (yDeg i₀ i₁ μ) P) :
    formIndex d M P ≤ formIndex d (truncForm M i₀ i₁) (extractY i₀ i₁ μ P) := by
  have hi₀' : ∀ h, truncForm M i₀ i₁ h (i₀ h) ≠ 0 := fun h ↦ by simp [truncForm, hi₀ h]
  have hPhi : formIndex d (truncForm M i₀ i₁) (upperTri M i₀ i₁ P) = formIndex d M P := by
    rw [formIndex_eq_iInf hi₀', formIndex_eq_iInf hi₀]
    simp only [upperTri, AlgHom.comp_apply, substFormInv_substForm hi₀']
  rw [← hPhi, ← extractY_upperTri_eq hi₀ hne hμ hmin, formIndex_eq_iInf hi₀',
    formIndex_eq_iInf hi₀', substFormInv_truncForm_extractY M hμ (upperTri M i₀ i₁ P)]
  refine le_iInf₂ fun v hv ↦ ?_
  have hvcoeff : (extractY i₀ i₁ μ (substFormInv (truncForm M i₀ i₁) i₀
      (upperTri M i₀ i₁ P))).coeff v ≠ 0 := mem_support_iff.mp hv
  rw [coeff_extractY hμ] at hvcoeff
  split_ifs at hvcoeff with hvy
  · refine (iInf₂_le (v + μ) (mem_support_iff.mpr hvcoeff)).trans_eq ?_
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hμ0 : μ (h, i₀ h) = 0 := by
      have := DFunLike.congr_fun hμ (h, i₀ h); simpa [yPart, isY] using this.symm
    simp [hμ0]
  · exact (hvcoeff rfl).elim

end Extraction

/-! ### Step 4: Dehomogenization to `MvPolynomial (Fin m) K` -/

section Dehomogenization

variable {K : Type*} [Field K] {m N : ℕ}

/-- Dehomogenization setting `X (h, i₀ h) ↦ X h`, `X (h, i₁ h) ↦ 1`, and `Y`-variables to `0`. -/
private noncomputable def dehom (i₀ i₁ : Fin m → Fin N) :
    MvPolynomial (Fin m × Fin N) K →ₐ[K] MvPolynomial (Fin m) K :=
  MvPolynomial.aeval fun p ↦
    if p.2 = i₀ p.1 then MvPolynomial.X p.1 else if p.2 = i₁ p.1 then 1 else 0

/-- Project an exponent vector in `Fin m × Fin N` to its `i₀`-coordinates in `Fin m`. -/
private noncomputable def proj (i₀ : Fin m → Fin N) (v : Fin m × Fin N →₀ ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun h ↦ v (h, i₀ h)

private theorem formIndex_truncForm_le_weightedIndex_dehom (d : Fin m → ℕ)
    (M : Fin m → Fin N → K) {i₀ i₁ : Fin m → Fin N} (hi₀ : ∀ h, M h (i₀ h) ≠ 0)
    (hne : ∀ h, i₁ h ≠ i₀ h) (F : MvPolynomial (Fin m × Fin N) K) :
    formIndex d (truncForm M i₀ i₁) F ≤
      weightedIndex d (fun h ↦ -M h (i₁ h) / M h (i₀ h)) (dehom i₀ i₁ F) := by
  set M' := truncForm M i₀ i₁
  set β : Fin m → K := fun h ↦ -M h (i₁ h) / M h (i₀ h)
  set t := formIndex d M' F
  have hM' : ∀ h, M' h ≠ 0 := fun h h0 ↦ hi₀ h (by
    have := congrFun h0 (i₀ h); simpa [M', truncForm] using this)
  let I : Ideal (MvPolynomial (Fin m) K) :=
    { carrier := {G | t ≤ weightedIndex d β G}
      add_mem' := fun h₁ h₂ ↦ (le_min h₁ h₂).trans (min_weightedIndex_le_add d β _ _)
      zero_mem' := by simp
      smul_mem' := fun R G hG ↦ hG.trans (le_add_self.trans (le_weightedIndex_mul d β R G)) }
  have hle : formIdeal t d M' ≤ I.comap (dehom i₀ i₁).toRingHom := by
    rw [formIdeal_def, Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    change t ≤ weightedIndex d β (dehom i₀ i₁ (∏ h, (∑ i, C (M' h i) * X (h, i)) ^ j h))
    have hform (h : Fin m) :
        dehom i₀ i₁ (∑ i, C (M' h i) * X (h, i)) = C (M h (i₀ h)) * (X h - C (β h)) := by
      have hi1_mem : i₁ h ∈ univ.erase (i₀ h) := Finset.mem_erase.mpr ⟨hne h, mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ (mem_univ (i₀ h)), ← Finset.add_sum_erase _ _ hi1_mem]
      have hzero : ∑ i ∈ (univ.erase (i₀ h)).erase (i₁ h), C (M' h i) * X (h, i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have h1 : i ≠ i₁ h := (Finset.mem_erase.mp hi).1
          have h0 : i ≠ i₀ h := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [M', truncForm, h0, h1]
      rw [hzero, add_zero, map_add, map_mul, map_mul, algHom_C, algHom_C, algebraMap_eq]
      simp only [dehom, aeval_X, ↓reduceIte, hne h, mul_one, M', truncForm, or_true, true_or]
      rw [mul_sub, ← C_mul, show M h (i₀ h) * β h = -M h (i₁ h) by
        simp only [β]; rw [mul_div_cancel₀ _ (hi₀ h)], map_neg, sub_neg_eq_add]
    rw [map_prod, Finset.prod_congr rfl fun h _ ↦ by rw [map_pow, hform h]]
    calc t ≤ ∑ h, (j h : ℝ≥0∞) / d h := hj
      _ = ∑ h, weightedIndex d β ((X h - C (β h)) ^ j h) :=
          Finset.sum_congr rfl fun h _ ↦ (weightedIndex_X_sub_C_pow d β h (j h)).symm
      _ ≤ ∑ h, weightedIndex d β ((C (M h (i₀ h)) * (X h - C (β h))) ^ j h) :=
          Finset.sum_le_sum fun h _ ↦ by
            rw [mul_pow]; exact le_add_self.trans (le_weightedIndex_mul d β _ _)
      _ ≤ weightedIndex d β (∏ h, (C (M h (i₀ h)) * (X h - C (β h))) ^ j h) :=
          le_weightedIndex_prod d β _ _
  exact hle ((mem_formIdeal_iff_le_formIndex hM').mpr le_rfl)

private theorem dehom_extractY_coeff_mem {d : Fin m → ℕ} {i₀ i₁ : Fin m → Fin N}
    (hne : ∀ h, i₁ h ≠ i₀ h) {μ : Fin m × Fin N →₀ ℕ} (hμ : yPart i₀ i₁ μ = μ)
    {P : MvPolynomial (Fin m × Fin N) K}
    (hPhom : ∀ s ∈ P.support, ∀ h : Fin m, ∑ i : Fin N, s (h, i) = d h) :
    (∀ v ∈ (extractY i₀ i₁ μ P).support,
      (dehom i₀ i₁ (extractY i₀ i₁ μ P)).coeff (proj i₀ v) = (extractY i₀ i₁ μ P).coeff v) ∧
    (∀ u ∈ (dehom i₀ i₁ (extractY i₀ i₁ μ P)).support,
      ∃ v ∈ (extractY i₀ i₁ μ P).support,
        proj i₀ v = u ∧
        (dehom i₀ i₁ (extractY i₀ i₁ μ P)).coeff u = P.coeff (v + μ) ∧
        v + μ ∈ P.support) := by
  classical
  set Pμ := extractY i₀ i₁ μ P
  have hQeq : dehom i₀ i₁ Pμ = ∑ v ∈ Pμ.support, monomial (proj i₀ v) (Pμ.coeff v) := by
    conv_lhs => rw [Pμ.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hc : Pμ.coeff v ≠ 0 := mem_support_iff.mp hv
    rw [coeff_extractY hμ] at hc
    split_ifs at hc with hvy
    · rw [monomial_eq, monomial_eq, map_mul, algHom_C, algebraMap_eq]
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_prod_type, map_prod]
      refine Finset.prod_congr rfl fun h _ ↦ ?_
      rw [map_prod, Finset.prod_eq_single (i₀ h)]
      · simp [dehom, proj]
      · intro i _ hi0
        by_cases hi1 : i = i₁ h
        · simp [dehom, hi1, hne h]
        · have hv0 : v (h, i) = 0 := apply_eq_zero_of_yPart_eq_zero hvy ⟨hi0, hi1⟩
          simp [hv0]
      · intro hnot; exact (hnot (mem_univ _)).elim
    · exact (hc rfl).elim
  have hinj : Set.InjOn (proj i₀) Pμ.support := by
    intro v₁ hv₁ v₂ hv₂ heq
    have hc₁ : Pμ.coeff v₁ ≠ 0 := mem_support_iff.mp hv₁
    have hc₂ : Pμ.coeff v₂ ≠ 0 := mem_support_iff.mp hv₂
    rw [coeff_extractY hμ] at hc₁ hc₂
    split_ifs at hc₁ with hy₁
    · split_ifs at hc₂ with hy₂
      · ext ⟨h, i⟩
        have h0eq : v₁ (h, i₀ h) = v₂ (h, i₀ h) := by
          simpa [proj] using DFunLike.congr_fun heq h
        by_cases hi0 : i = i₀ h
        · exact hi0 ▸ h0eq
        · by_cases hi1 : i = i₁ h
          · subst hi1
            have hsum_eq : ∀ v : Fin m × Fin N →₀ ℕ, yPart i₀ i₁ v = 0 →
                ∑ j : Fin N, v (h, j) = v (h, i₀ h) + v (h, i₁ h) := by
              intro v hyv
              have hi1_mem : i₁ h ∈ univ.erase (i₀ h) :=
                Finset.mem_erase.mpr ⟨hne h, mem_univ _⟩
              rw [← Finset.add_sum_erase _ _ (mem_univ (i₀ h)),
                ← Finset.add_sum_erase _ _ hi1_mem]
              have hrem : ∑ j ∈ (univ.erase (i₀ h)).erase (i₁ h), v (h, j) = 0 :=
                Finset.sum_eq_zero fun j hj ↦ by
                  have hj1 : j ≠ i₁ h := (Finset.mem_erase.mp hj).1
                  have hj0 : j ≠ i₀ h := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                  exact apply_eq_zero_of_yPart_eq_zero hyv ⟨hj0, hj1⟩
              rw [hrem, add_zero]
            have hd₁ := hPhom (v₁ + μ) (mem_support_iff.mpr hc₁) h
            have hd₂ := hPhom (v₂ + μ) (mem_support_iff.mpr hc₂) h
            simp only [Finsupp.add_apply, Finset.sum_add_distrib] at hd₁ hd₂
            have hs₁ := hsum_eq v₁ hy₁; have hs₂ := hsum_eq v₂ hy₂
            omega
          · rw [apply_eq_zero_of_yPart_eq_zero hy₁ ⟨hi0, hi1⟩,
              apply_eq_zero_of_yPart_eq_zero hy₂ ⟨hi0, hi1⟩]
      · exact (hc₂ rfl).elim
    · exact (hc₁ rfl).elim
  have hcoeff : ∀ v ∈ Pμ.support, (dehom i₀ i₁ Pμ).coeff (proj i₀ v) = Pμ.coeff v := by
    intro v hv
    rw [hQeq, coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_eq_single v]
    · simp
    · intro w hw hne'
      exact ite_eq_right fun hproj ↦ hne' (hinj hw hv hproj)
    · intro hnot; exact (hnot hv).elim
  refine ⟨hcoeff, fun u hu ↦ ?_⟩
  have hcu : (dehom i₀ i₁ Pμ).coeff u ≠ 0 := mem_support_iff.mp hu
  rw [hQeq, coeff_sum] at hcu
  obtain ⟨v, hv, hne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcu
  rw [coeff_monomial] at hne0
  split_ifs at hne0 with hproj
  · have hcv : Pμ.coeff v ≠ 0 := mem_support_iff.mp hv
    rw [coeff_extractY hμ] at hcv
    split_ifs at hcv with hvy
    · refine ⟨v, hv, hproj, ?_, mem_support_iff.mpr hcv⟩
      rw [← hproj, hcoeff v hv, coeff_extractY hμ]
      simp [hvy]
    · exact (hcv rfl).elim
  · exact (hne0 rfl).elim

end Dehomogenization

/-! ### Step 5: Linear-Form Roth's Lemma -/

/-- **Linear-Form Roth's Lemma** (in terms of `θ`, with `σ = θ ^ 2 ^ (m - 1)`).
Let `P ≠ 0` be a multihomogeneous polynomial of multidegree `d` in `m ≥ 1` blocks of `N ≥ 2`
variables over a number field `K`, with rapidly decreasing degrees `d_{h+1} ≤ θ ^ 2 ^ (m - 1) d_h`.
If the linear forms `M h ≠ 0` have relative logarithmic heights satisfying
`h(P) + 4 m d₀ [K : ℚ] ≤ θ ^ 2 ^ (m - 1) d_h (h(M h) / N)` for every `h`, then
`formIndex d M P ≤ 2 m θ`. -/
theorem formIndex_le_of_logHeight_le {K : Type*} [Field K] [NumberField K]
    {m N : ℕ} (hm : 0 < m) (hN : 2 ≤ N)
    {θ : ℝ} (hθ : 0 < θ) (hθσ : θ ^ 2 ^ (m - 1) ≤ 1 / 2)
    {d : Fin m → ℕ} (hd : ∀ h, 0 < d h)
    (hd_dec : ∀ h : Fin (m - 1),
      (d ⟨h.val + 1, by omega⟩ : ℝ) ≤ θ ^ 2 ^ (m - 1) * (d ⟨h.val, by omega⟩ : ℝ))
    {M : Fin m → Fin N → K} (hM : ∀ h, M h ≠ 0)
    {P : MvPolynomial (Fin m × Fin N) K} (hP : P ≠ 0)
    (hPhom : ∀ s ∈ P.support, ∀ h : Fin m, ∑ i : Fin N, s (h, i) = d h)
    (hMh : ∀ h : Fin m,
      P.logHeight + 4 * (m : ℝ) * (d ⟨0, hm⟩ : ℝ) * (Module.finrank ℚ K : ℝ) ≤
        θ ^ 2 ^ (m - 1) * ((d h : ℝ) * (Height.logHeight (M h) / (N : ℝ)))) :
    MvPolynomial.formIndex d M P ≤ ENNReal.ofReal (2 * (m : ℝ) * θ) := by
  classical
  -- Step 1: Select coordinates `i₀ h` (nonvanishing) and `i₁ h ≠ i₀ h` (large ratio height).
  choose i₀ hi₀ using fun h ↦ Function.ne_iff.mp (hM h)
  choose i₁ hne hβ_lb using fun h ↦ exists_ne_logHeight_div_le_logHeight₁ hN (hi₀ h)
  set β : Fin m → K := fun h ↦ -M h (i₁ h) / M h (i₀ h)
  -- Step 3: Pick `s₀ ∈ P.support` minimizing `Y`-degree and extract its `Y`-part `μ`.
  obtain ⟨s₀, hs₀, hs₀min⟩ := P.support.exists_min_image (yDeg i₀ i₁) (support_nonempty.mpr hP)
  set μ := yPart i₀ i₁ s₀
  have hμ : yPart i₀ i₁ μ = μ := yPart_yPart i₀ i₁ s₀
  have hmin : HasMinYDeg i₀ i₁ (yDeg i₀ i₁ μ) P := fun s hs ↦ by
    simpa [yDeg, hμ] using hs₀min s hs
  set Pμ := extractY i₀ i₁ μ P
  have hPμ_mem : xyPart i₀ i₁ s₀ ∈ Pμ.support := by
    rw [mem_support_iff, coeff_extractY hμ, ite_eq_left (yPart_xyPart i₀ i₁ s₀),
      add_comm, show μ = yPart i₀ i₁ s₀ from rfl, yPart_add_xyPart]
    exact mem_support_iff.mp hs₀
  -- Step 4: Dehomogenize `Pμ` to `Q : MvPolynomial (Fin m) K`.
  set Q := dehom i₀ i₁ Pμ
  obtain ⟨hQcoeff, hQsupp⟩ := dehom_extractY_coeff_mem hne hμ hPhom
  have hQne : Q ≠ 0 := by
    intro h0
    have hc : Q.coeff (proj i₀ (xyPart i₀ i₁ s₀)) = Pμ.coeff (xyPart i₀ i₁ s₀) :=
      hQcoeff (xyPart i₀ i₁ s₀) hPμ_mem
    rw [h0] at hc
    simp only [AddMonoidAlgebra.coeff_zero] at hc
    exact mem_support_iff.mp hPμ_mem hc.symm
  have hQdeg : ∀ h : Fin m, Q.degreeOf h ≤ d h := by
    intro h
    rw [degreeOf_le_iff]
    intro u hu
    obtain ⟨v, _, rfl, _, hvμ⟩ := hQsupp u hu
    calc proj i₀ v h = v (h, i₀ h) := by simp [proj]
      _ ≤ (v + μ) (h, i₀ h) := Nat.le_add_right _ _
      _ ≤ ∑ i : Fin N, (v + μ) (h, i) :=
          Finset.single_le_sum (f := fun i ↦ (v + μ) (h, i)) (fun _ _ ↦ Nat.zero_le _)
            (mem_univ (i₀ h))
      _ = d h := hPhom (v + μ) hvμ h
  have hQlog : Q.logHeight ≤ P.logHeight := by
    have hmap : ∀ u : Q.support, ∃ s : P.support, Q.coeff u.1 = P.coeff s.1 := by
      intro ⟨u, hu⟩
      obtain ⟨v, _, _, hcoeff, hvμ⟩ := hQsupp u hu
      exact ⟨⟨v + μ, hvμ⟩, hcoeff⟩
    choose g hg using hmap
    rw [logHeight_eq_coeff Q Q.support Subset.rfl, logHeight_eq_coeff P P.support Subset.rfl]
    rw [show (fun u : Q.support ↦ Q.coeff u.1) = (fun s : P.support ↦ P.coeff s.1) ∘ g from
      funext hg]
    exact Height.logHeight_comp_le g _
  -- Step 5: Close via `TauCeti.weightedIndex_le_of_logHeight_le`.
  let : NeZero m := ⟨hm.ne'⟩
  set σ : ℝ := θ ^ 2 ^ (m - 1)
  have hσ₀ : 0 < σ := by positivity
  have hratio : ∀ i j : Fin m, (j : ℕ) = i + 1 → (d j : ℝ) ≤ σ * d i := by
    intro i j hij
    have hi_lt : i.val < m - 1 := by omega
    have hi_eq : (⟨i.val, by omega⟩ : Fin m) = i := Fin.ext rfl
    have hj_eq : (⟨i.val + 1, by omega⟩ : Fin m) = j := Fin.ext hij.symm
    simpa [hi_eq, hj_eq] using hd_dec ⟨i.val, hi_lt⟩
  have hβ_hyp : ∀ h : Fin m,
      σ⁻¹ * (Q.logHeight + 4 * (m : ℝ) * (d 0 : ℝ) * (Module.finrank ℚ K : ℝ)) ≤
        (d h : ℝ) * Height.logHeight₁ (β h) := by
    intro h
    rw [inv_mul_le_iff₀ hσ₀]
    have h0 : (0 : Fin m) = ⟨0, hm⟩ := Fin.ext rfl
    calc Q.logHeight + 4 * (m : ℝ) * (d 0 : ℝ) * (Module.finrank ℚ K : ℝ)
        ≤ P.logHeight + 4 * (m : ℝ) * (d ⟨0, hm⟩ : ℝ) * (Module.finrank ℚ K : ℝ) := by
          rw [h0]; linarith
      _ ≤ σ * ((d h : ℝ) * (Height.logHeight (M h) / (N : ℝ))) := hMh h
      _ ≤ σ * ((d h : ℝ) * Height.logHeight₁ (β h)) := by gcongr; exact hβ_lb h
  have hRoth := weightedIndex_le_of_logHeight_le hQne hd hQdeg hσ₀ hθσ hratio β hβ_hyp
  have hσ_rpow : σ ^ ((1 : ℝ) / 2 ^ (m - 1)) = θ := by
    dsimp only [σ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ.le, Nat.cast_pow, Nat.cast_ofNat,
      mul_one_div_cancel (by positivity), Real.rpow_one]
  calc MvPolynomial.formIndex d M P
      ≤ MvPolynomial.formIndex d (truncForm M i₀ i₁) Pμ :=
        formIndex_le_formIndex_extractY d M hi₀ hne hμ hmin
    _ ≤ MvPolynomial.weightedIndex d β Q :=
        formIndex_truncForm_le_weightedIndex_dehom d M hi₀ hne Pμ
    _ ≤ ENNReal.ofReal (2 * (m : ℝ) * σ ^ ((1 : ℝ) / 2 ^ (m - 1))) := hRoth
    _ = ENNReal.ofReal (2 * (m : ℝ) * θ) := by rw [hσ_rpow]

/-- **Linear-Form Roth's Lemma** (in terms of `σ ∈ (0, 1/2]`). Convenience wrapper around
`TauCeti.formIndex_le_of_logHeight_le` with `θ = σ ^ (1 / 2 ^ (m - 1))`. -/
theorem formIndex_le_of_logHeight_le_sigma {K : Type*} [Field K] [NumberField K]
    {m N : ℕ} (hm : 0 < m) (hN : 2 ≤ N)
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ : σ ≤ 1 / 2)
    {d : Fin m → ℕ} (hd : ∀ h, 0 < d h)
    (hd_dec : ∀ h : Fin (m - 1),
      (d ⟨h.val + 1, by omega⟩ : ℝ) ≤ σ * (d ⟨h.val, by omega⟩ : ℝ))
    {M : Fin m → Fin N → K} (hM : ∀ h, M h ≠ 0)
    {P : MvPolynomial (Fin m × Fin N) K} (hP : P ≠ 0)
    (hPhom : ∀ s ∈ P.support, ∀ h : Fin m, ∑ i : Fin N, s (h, i) = d h)
    (hMh : ∀ h : Fin m,
      P.logHeight + 4 * (m : ℝ) * (d ⟨0, hm⟩ : ℝ) * (Module.finrank ℚ K : ℝ) ≤
        σ * ((d h : ℝ) * (Height.logHeight (M h) / (N : ℝ)))) :
    MvPolynomial.formIndex d M P ≤
      ENNReal.ofReal (2 * (m : ℝ) * σ ^ ((1 : ℝ) / 2 ^ (m - 1))) := by
  set θ : ℝ := σ ^ ((1 : ℝ) / 2 ^ (m - 1))
  have hθ : 0 < θ := Real.rpow_pos_of_pos hσ₀ _
  have hθσ : θ ^ 2 ^ (m - 1) = σ := by
    dsimp only [θ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hσ₀.le, Nat.cast_pow, Nat.cast_ofNat,
      one_div_mul_cancel (by positivity), Real.rpow_one]
  exact formIndex_le_of_logHeight_le hm hN hθ (hθσ.le.trans hσ) hd
    (fun h ↦ by rw [hθσ]; exact hd_dec h) hM hP hPhom
    (fun h ↦ by rw [hθσ]; exact hMh h)

end TauCeti
