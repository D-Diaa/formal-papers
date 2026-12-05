/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.FullColumns
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Dominant Coweights, Borel Half-Moduli, and Laurent–Schur Characters on $\mathrm{GL}_n$

Dominant coweight cone geometry, Weyl $2\rho$ positive-root pairings, algebraic and archimedean
Borel modulus and half-modulus characters, canonical determinant-twist Young diagram decomposition,
and Laurent–Schur character evaluations for $\mathrm{GL}_n$:
* **Coweights, dominance cone, contragredient involution, and Weyl $2\rho$ pairing**: `Coweight`,
  `IsDominantCoweight`, `IsEffectiveCoweight`, `shiftCoweight`, `contragredientCoweight`,
  `fundamentalCoweight`, `coweightSum`, and `weylTwoRhoExponent`, with positive-root difference
  expansion, nonnegativity, and shift/contragredient invariances;
* **Algebraic and real Borel modulus and half-modulus characters**: `algBorelHalfModulus`,
  `algBorelModulus`, `realBorelHalfModulus`, and `realBorelModulus`, with multiplicativity,
  central-shift and contragredient invariance, and exact Haar Jacobian cancellation;
* **Canonical shift bijection and Laurent–Schur evaluation**: `minEntry`, `coweightBaseDiagram`,
  `dominantCoweightEquivDiagramShift`, `laurentSchur`, and `dominantSchurOrZero`, proving
  shift-independence, effective partition agreement, central-shift covariance, $S_n$ Weyl symmetry,
  scalar Satake specialization, fundamental/single-row evaluations, and contragredient duality;
* **Low-rank evaluations and hypothesis-sharpness counterexamples**: explicit evaluations in ranks
  $n = 1, 2, 3$ and sharpness counterexamples for dominance, Young-diagram column height bounds,
  and unit Satake parameters, verified under standard Lean axioms.

## Main declarations

- `Automorphic.DominantCoweightSchur.Coweight`, `IsDominantCoweight`, `IsEffectiveCoweight`,
  `shiftCoweight`, `contragredientCoweight`, `fundamentalCoweight`, `coweightSum`,
  `weylTwoRhoExponent`
- `Automorphic.DominantCoweightSchur.algBorelHalfModulus`, `algBorelModulus`,
  `realBorelHalfModulus`, `realBorelModulus`
- `Automorphic.DominantCoweightSchur.minEntry`, `coweightBaseDiagram`,
  `dominantCoweightEquivDiagramShift`, `laurentSchur`, `dominantSchurOrZero`,
  `laurentSchur_inv_eq_contragredient`

## References

- W. Casselman and J. Shalika (1980), *The unramified principal series of p-adic groups II: The
  Whittaker function*, Compos. Math. 41, 207–231.
- D. Bump (1997), *Automorphic Forms and Representations*, Cambridge University Press, §§4.6–4.7.
- I. G. Macdonald (1995), *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University
  Press, Chapter I, §§3, 5.
-/

public section

open Finset MvPolynomial

namespace PaperLib.Automorphic.DominantCoweightSchur

/-! ### 1. Coweights, Dominance Cone, Contragredient Involution, and Degree -/

section Coweights

variable {n : ℕ}

/-- Torus coweight of $\mathrm{GL}_n$, represented as $\mathrm{Fin}\,n \to \mathbb{Z}$. -/
abbrev Coweight (n : ℕ) : Type := Fin n → ℤ

/-- A coweight $\lambda$ is dominant for the upper Borel of $\mathrm{GL}_n$ when `Antitone lam`. -/
@[expose] def IsDominantCoweight (lam : Fin n → ℤ) : Prop := Antitone lam

/-- Unfolding equivalence for `IsDominantCoweight`. -/
theorem isDominantCoweight_def (lam : Fin n → ℤ) : IsDominantCoweight lam ↔ Antitone lam := Iff.rfl

/-- Explicit coordinatewise characterization of `IsDominantCoweight`. -/
theorem isDominantCoweight_iff_forall_le (lam : Fin n → ℤ) :
    IsDominantCoweight lam ↔ ∀ i j : Fin n, i ≤ j → lam j ≤ lam i :=
  ⟨fun h _ _ hij ↦ h hij, fun h _ _ hij ↦ h _ _ hij⟩

/-- Computable decidability of `IsDominantCoweight` over `Fin n`. -/
scoped instance instDecidableIsDominantCoweight (lam : Fin n → ℤ) :
    Decidable (IsDominantCoweight lam) :=
  decidable_of_iff (∀ i j : Fin n, i ≤ j → lam j ≤ lam i)
    (isDominantCoweight_iff_forall_le lam).symm

/-- A coweight $\lambda$ is effective when $\lambda_i \ge 0$ for all $i$. -/
@[expose] def IsEffectiveCoweight (lam : Fin n → ℤ) : Prop := ∀ i : Fin n, 0 ≤ lam i

/-- Unfolding equivalence for `IsEffectiveCoweight`. -/
theorem isEffectiveCoweight_def (lam : Fin n → ℤ) :
    IsEffectiveCoweight lam ↔ ∀ i : Fin n, 0 ≤ lam i := Iff.rfl

/-- Computable decidability of `IsEffectiveCoweight` over `Fin n`. -/
scoped instance instDecidableIsEffectiveCoweight (lam : Fin n → ℤ) :
    Decidable (IsEffectiveCoweight lam) :=
  decidable_of_iff (∀ i : Fin n, 0 ≤ lam i) (isEffectiveCoweight_def lam).symm

/-- Central translation $\tau_c(\lambda)_i = \lambda_i + c$ of a coweight by $c(1, \dots, 1)$. -/
@[expose] def shiftCoweight (c : ℤ) (lam : Fin n → ℤ) : Fin n → ℤ := fun i ↦ lam i + c

/-- Unfolding formula for `shiftCoweight`. -/
theorem shiftCoweight_def (c : ℤ) (lam : Fin n → ℤ) :
    shiftCoweight c lam = fun i ↦ lam i + c := rfl

@[simp] theorem shiftCoweight_apply (c : ℤ) (lam : Fin n → ℤ) (i : Fin n) :
    shiftCoweight c lam i = lam i + c := rfl

/-- The contragredient coweight $\lambda^\vee_i = -\lambda_{n-1-i}$ via `Fin.rev`. -/
@[expose] def contragredientCoweight (lam : Fin n → ℤ) : Fin n → ℤ := fun i ↦ -lam (Fin.rev i)

/-- Unfolding formula for `contragredientCoweight`. -/
theorem contragredientCoweight_def (lam : Fin n → ℤ) :
    contragredientCoweight lam = fun i ↦ -lam (Fin.rev i) := rfl

@[simp] theorem contragredientCoweight_apply (lam : Fin n → ℤ) (i : Fin n) :
    contragredientCoweight lam i = -lam (Fin.rev i) := rfl

@[simp] theorem contragredientCoweight_contragredientCoweight (lam : Fin n → ℤ) :
    contragredientCoweight (contragredientCoweight lam) = lam := by
  ext i
  simp [contragredientCoweight]

/-- The $k$-th fundamental (minuscule) coweight $\omega_k = (1^k, 0^{n-k})$ on $\mathrm{GL}_n$. -/
@[expose] def fundamentalCoweight (k : ℕ) : Fin n → ℤ := fun i ↦ if (i : ℕ) < k then 1 else 0

@[simp] theorem fundamentalCoweight_apply (k : ℕ) (i : Fin n) :
    fundamentalCoweight k i = if (i : ℕ) < k then 1 else 0 := rfl

/-- The single-row symmetric-power coweight $(d, 0, \dots, 0)$ of degree $d \in \mathbb{N}$. -/
@[expose] def singleRowCoweight (d : ℕ) : Fin n → ℤ := fun i ↦ if (i : ℕ) = 0 then (d : ℤ) else 0

@[simp] theorem singleRowCoweight_apply (d : ℕ) (i : Fin n) :
    singleRowCoweight d i = if (i : ℕ) = 0 then (d : ℤ) else 0 := rfl

/-- Total degree $|\lambda| = \sum_{i=0}^{n-1} \lambda_i$ of $\lambda \in \mathbb{Z}^n$. -/
@[expose] def coweightSum (lam : Fin n → ℤ) : ℤ := ∑ i : Fin n, lam i

/-- Unfolding formula for `coweightSum`. -/
theorem coweightSum_def (lam : Fin n → ℤ) : coweightSum lam = ∑ i : Fin n, lam i := rfl

/-- Shifting every coordinate of $\lambda \in \mathbb{Z}^n$ by $c$ shifts `coweightSum` by $n c$. -/
@[simp] theorem coweightSum_shiftCoweight (c : ℤ) (lam : Fin n → ℤ) :
    coweightSum (shiftCoweight c lam) = coweightSum lam + (n : ℤ) * c := by
  simp [coweightSum, shiftCoweight, Finset.sum_add_distrib]

/-- Computable permutation of `Fin n` given by order reversal `Fin.rev`. -/
@[expose] def revPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

@[simp] theorem revPerm_apply (i : Fin n) : revPerm n i = Fin.rev i := rfl

/-- `coweightSum` negates under the contragredient involution. -/
@[simp] theorem coweightSum_contragredientCoweight (lam : Fin n → ℤ) :
    coweightSum (contragredientCoweight lam) = -coweightSum lam := by
  rw [coweightSum_def, coweightSum_def, ← Finset.sum_neg_distrib]
  exact Equiv.Perm.sum_comp (revPerm n) univ (fun i ↦ -lam i) (by simp)

/-- For $k \le n$, the $k$-th fundamental coweight $\omega_k$ has `coweightSum` equal to $k$. -/
theorem coweightSum_fundamentalCoweight {k : ℕ} (hk : k ≤ n) :
    coweightSum (fundamentalCoweight (n := n) k) = (k : ℤ) := by
  rw [coweightSum_def]
  simp only [fundamentalCoweight_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < k then (1 : ℤ) else 0) n,
    ← sum_subset (Finset.range_mono hk)]
  · have hcongr : ∑ x ∈ range k, (if x < k then (1 : ℤ) else 0) = ∑ _x ∈ range k, (1 : ℤ) :=
      sum_congr rfl fun x hx ↦ by simp [mem_range.mp hx]
    rw [hcongr, sum_const, card_range, nsmul_one]
  · intro x _ hxk
    simp [mem_range.not.mp hxk]

/-- The zero coweight is dominant in every rank. -/
theorem isDominantCoweight_zero : IsDominantCoweight (0 : Fin n → ℤ) := fun _ _ _ ↦ le_rfl

/-- Dominant coweights are closed under entrywise addition. -/
theorem IsDominantCoweight.add {lam mu : Fin n → ℤ}
    (hlam : IsDominantCoweight lam) (hmu : IsDominantCoweight mu) :
    IsDominantCoweight (lam + mu) := fun _ _ hij ↦ add_le_add (hlam hij) (hmu hij)

/-- Dominant coweights are closed under `ℕ`-scaling. -/
theorem IsDominantCoweight.nsmul {lam : Fin n → ℤ} (m : ℕ) (hlam : IsDominantCoweight lam) :
    IsDominantCoweight (m • lam) := fun _ _ hij ↦ nsmul_le_nsmul_right (hlam hij) m

/-- Dominant coweights are closed under central translation `shiftCoweight`. -/
theorem IsDominantCoweight.shift {lam : Fin n → ℤ} (c : ℤ) (hlam : IsDominantCoweight lam) :
    IsDominantCoweight (shiftCoweight c lam) := fun _ _ hij ↦ add_le_add_left (hlam hij) c

/-- Contragredient duality preserves dominance. -/
theorem IsDominantCoweight.contragredient {lam : Fin n → ℤ} (hlam : IsDominantCoweight lam) :
    IsDominantCoweight (contragredientCoweight lam) :=
  fun _ _ hij ↦ neg_le_neg (hlam (Fin.rev_le_rev.mpr hij))

/-- A coweight's contragredient is dominant if and only if the coweight itself is dominant. -/
@[simp] theorem isDominantCoweight_contragredientCoweight_iff (lam : Fin n → ℤ) :
    IsDominantCoweight (contragredientCoweight lam) ↔ IsDominantCoweight lam :=
  ⟨fun h ↦ by simpa using h.contragredient, fun h ↦ h.contragredient⟩

/-- Every fundamental coweight $\omega_k$ is dominant. -/
theorem isDominantCoweight_fundamentalCoweight (k : ℕ) :
    IsDominantCoweight (fundamentalCoweight (n := n) k) := by
  intro i j hij
  simp only [fundamentalCoweight_apply]
  split_ifs with hjk hik
  · exact le_rfl
  · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hij) hjk) hik
  · exact zero_le_one
  · exact le_rfl

/-- Every single-row coweight $(d, 0, \dots, 0)$ ($d \in \mathbb{N}$) is dominant. -/
theorem isDominantCoweight_singleRowCoweight (d : ℕ) :
    IsDominantCoweight (singleRowCoweight (n := n) d) := by
  intro i j hij
  simp only [singleRowCoweight_apply]
  split_ifs with hj0 hi0
  · exact le_rfl
  · exact absurd (Nat.eq_zero_of_le_zero (hj0 ▸ Fin.le_def.mp hij)) hi0
  · exact Int.natCast_nonneg d
  · exact le_rfl

/-- The zero coweight is effective in every rank. -/
theorem isEffectiveCoweight_zero : IsEffectiveCoweight (0 : Fin n → ℤ) := fun _ ↦ le_rfl

/-- Every fundamental coweight $\omega_k$ is effective. -/
theorem isEffectiveCoweight_fundamentalCoweight (k : ℕ) :
    IsEffectiveCoweight (fundamentalCoweight (n := n) k) := by
  intro i
  simp only [fundamentalCoweight_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- Every single-row coweight $(d, 0, \dots, 0)$ is effective. -/
theorem isEffectiveCoweight_singleRowCoweight (d : ℕ) :
    IsEffectiveCoweight (singleRowCoweight (n := n) d) := by
  intro i
  simp only [singleRowCoweight_apply]
  split_ifs
  · exact Int.natCast_nonneg d
  · exact le_rfl

end Coweights

/-! ### 2. The Weyl $2\rho$ Pairing and Positive-Root Differences -/

section WeylTwoRho

variable {n : ℕ}

/-- Weyl $2\rho$ pairing $\langle 2\rho, \lambda \rangle = \sum_i (n - 1 - 2 i)\lambda_i$. -/
@[expose] def weylTwoRhoExponent (lam : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * lam i

/-- Unfolding formula for `weylTwoRhoExponent`. -/
theorem weylTwoRhoExponent_def (lam : Fin n → ℤ) :
    weylTwoRhoExponent lam = ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * lam i := rfl

@[simp] theorem weylTwoRhoExponent_zero : weylTwoRhoExponent (0 : Fin n → ℤ) = 0 := by
  simp [weylTwoRhoExponent]

/-- Additivity of `weylTwoRhoExponent` under entrywise coweight addition. -/
theorem weylTwoRhoExponent_add (lam mu : Fin n → ℤ) :
    weylTwoRhoExponent (lam + mu) = weylTwoRhoExponent lam + weylTwoRhoExponent mu := by
  simp only [weylTwoRhoExponent, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The $2\rho$ coordinate weights $n - 1 - 2 i$ sum to zero over `Fin n`. -/
theorem sum_twoRho_weights_eq_zero (n : ℕ) :
    (∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ))) = 0 := by
  set S : ℤ := ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ))
  have hrev : S = -S := by
    calc S = ∑ i : Fin n, ((n : ℤ) - 1 - 2 * ((revPerm n i : Fin n) : ℤ)) :=
          (Equiv.Perm.sum_comp (revPerm n) univ
            (fun i : Fin n ↦ (n : ℤ) - 1 - 2 * (i : ℤ)) (by simp)).symm
      _ = ∑ i : Fin n, -((n : ℤ) - 1 - 2 * (i : ℤ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi : (i : ℕ) < n := i.isLt
          simp only [revPerm_apply, Fin.val_rev]
          omega
      _ = -S := Finset.sum_neg_distrib (f := fun i : Fin n ↦ (n : ℤ) - 1 - 2 * (i : ℤ))
  omega

/-- Root expansion $\langle 2\rho, \lambda \rangle = \sum_{i < j} (\lambda_i - \lambda_j)$. -/
theorem weylTwoRhoExponent_eq_sum_Ioi_sub (lam : Fin n → ℤ) :
    weylTwoRhoExponent lam = ∑ i : Fin n, ∑ j ∈ Ioi i, (lam i - lam j) := by
  have hsplit : (∑ i : Fin n, ∑ j ∈ Ioi i, (lam i - lam j)) =
      (∑ i : Fin n, ((Ioi i).card : ℤ) * lam i) - ∑ i : Fin n, ∑ j ∈ Ioi i, lam j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hswap : (∑ i : Fin n, ∑ j ∈ Ioi i, lam j) = ∑ j : Fin n, ((Iio j).card : ℤ) * lam j := by
    calc (∑ i : Fin n, ∑ j ∈ Ioi i, lam j)
        = ∑ i : Fin n, ∑ j : Fin n, if i < j then lam j else 0 :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [← Finset.sum_filter]
              congr 1
              ext j
              simp
      _ = ∑ j : Fin n, ∑ i : Fin n, if i < j then lam j else 0 := Finset.sum_comm
      _ = ∑ j : Fin n, ∑ _i ∈ Iio j, lam j :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [← Finset.sum_filter]
              congr 1
              ext i
              simp
      _ = ∑ j : Fin n, ((Iio j).card : ℤ) * lam j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsplit, hswap, ← Finset.sum_sub_distrib, weylTwoRhoExponent_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (i : ℕ) < n := i.isLt
  rw [Fin.card_Ioi, Fin.card_Iio, ← sub_mul]
  congr 1
  omega

/-- On any dominant coweight, $\langle 2\rho, \lambda \rangle \ge 0$. -/
theorem weylTwoRhoExponent_nonneg {lam : Fin n → ℤ} (hlam : IsDominantCoweight lam) :
    0 ≤ weylTwoRhoExponent lam := by
  rw [weylTwoRhoExponent_eq_sum_Ioi_sub]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦
    sub_nonneg.mpr (hlam (le_of_lt (mem_Ioi.mp hj)))

/-- A dominant coweight has $\langle 2\rho, \lambda \rangle = 0$ iff it is constant. -/
theorem weylTwoRhoExponent_eq_zero_iff_const_of_dominant {lam : Fin n → ℤ}
    (hlam : IsDominantCoweight lam) :
    weylTwoRhoExponent lam = 0 ↔ ∀ i j : Fin n, lam i = lam j := by
  rw [weylTwoRhoExponent_eq_sum_Ioi_sub]
  have hnonneg : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ ∑ j ∈ Ioi i, (lam i - lam j) :=
    fun i _ ↦ Finset.sum_nonneg fun j hj ↦ sub_nonneg.mpr (hlam (le_of_lt (mem_Ioi.mp hj)))
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  refine ⟨fun h i j ↦ ?_, fun h i _ ↦ Finset.sum_eq_zero fun j _ ↦ by rw [h i j, sub_self]⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hterm : ∀ k ∈ Ioi i, 0 ≤ lam i - lam k :=
      fun k hk ↦ sub_nonneg.mpr (hlam (le_of_lt (mem_Ioi.mp hk)))
    have hij0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp (h i (mem_univ i)) j (mem_Ioi.mpr hij)
    omega
  · rfl
  · have hterm : ∀ k ∈ Ioi j, 0 ≤ lam j - lam k :=
      fun k hk ↦ sub_nonneg.mpr (hlam (le_of_lt (mem_Ioi.mp hk)))
    have hji0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp (h j (mem_univ j)) i (mem_Ioi.mpr hji)
    omega

/-- Central shifts leave `weylTwoRhoExponent` invariant because $2\rho$ has coordinate sum $0$. -/
@[simp] theorem weylTwoRhoExponent_shiftCoweight (c : ℤ) (lam : Fin n → ℤ) :
    weylTwoRhoExponent (shiftCoweight c lam) = weylTwoRhoExponent lam := by
  calc weylTwoRhoExponent (shiftCoweight c lam)
      = ∑ i : Fin n, (((n : ℤ) - 1 - 2 * (i : ℤ)) * lam i + ((n : ℤ) - 1 - 2 * (i : ℤ)) * c) :=
          Finset.sum_congr rfl fun i _ ↦ by simp only [shiftCoweight_apply, mul_add]
    _ = weylTwoRhoExponent lam + (∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ))) * c := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, weylTwoRhoExponent_def]
    _ = weylTwoRhoExponent lam := by rw [sum_twoRho_weights_eq_zero, zero_mul, add_zero]

/-- Duality invariance: $\langle 2\rho, \lambda^\vee \rangle = \langle 2\rho, \lambda \rangle$. -/
@[simp] theorem weylTwoRhoExponent_contragredientCoweight (lam : Fin n → ℤ) :
    weylTwoRhoExponent (contragredientCoweight lam) = weylTwoRhoExponent lam := by
  rw [weylTwoRhoExponent_def, weylTwoRhoExponent_def]
  calc ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * (-lam (Fin.rev i))
      = ∑ i : Fin n, ((n : ℤ) - 1 - 2 * ((revPerm n i : Fin n) : ℤ)) *
          (-lam (Fin.rev (revPerm n i))) :=
          (Equiv.Perm.sum_comp (revPerm n) univ
            (fun i : Fin n ↦ ((n : ℤ) - 1 - 2 * (i : ℤ)) * (-lam (Fin.rev i))) (by simp)).symm
    _ = ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * lam i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi : (i : ℕ) < n := i.isLt
          simp only [revPerm_apply, Fin.rev_rev, Fin.val_rev]
          have hcast : ((n - ((i : ℕ) + 1) : ℕ) : ℤ) = (n : ℤ) - 1 - (i : ℤ) := by omega
          rw [hcast]
          ring

/-- For $k \le n$, $\langle 2\rho, \omega_k \rangle = k(n - k)$. -/
theorem weylTwoRhoExponent_fundamentalCoweight {k : ℕ} (hk : k ≤ n) :
    weylTwoRhoExponent (fundamentalCoweight (n := n) k) = (k : ℤ) * ((n : ℤ) - (k : ℤ)) := by
  rw [weylTwoRhoExponent_def]
  simp only [fundamentalCoweight_apply, mul_ite, mul_one, mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < k then (n : ℤ) - 1 - 2 * (i : ℤ) else 0) n,
    ← sum_subset (Finset.range_mono hk)]
  · have hcongr : (∑ i ∈ range k, if i < k then (n : ℤ) - 1 - 2 * (i : ℤ) else 0) =
        ∑ i ∈ range k, ((n : ℤ) - 1 - 2 * (i : ℤ)) :=
      sum_congr rfl fun i hi ↦ by simp [mem_range.mp hi]
    rw [hcongr]
    clear hk hcongr
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  · intro x _ hxk
    simp [mem_range.not.mp hxk]

end WeylTwoRho

/-! ### 3. Borel Modulus $\delta_B$ and Half-Modulus $\delta_B^{1/2}$ -/

section BorelModulus

variable {n : ℕ}

/-- Algebraic Borel half-modulus $q_{1/2}^{-\langle 2\rho, \lambda \rangle} \in R^\times$. -/
@[expose] def algBorelHalfModulus {R : Type*} [CommMonoid R] (q_half : Rˣ) (lam : Fin n → ℤ) : Rˣ :=
  q_half ^ (-weylTwoRhoExponent lam)

/-- Unfolding formula for `algBorelHalfModulus`. -/
theorem algBorelHalfModulus_def {R : Type*} [CommMonoid R] (q_half : Rˣ) (lam : Fin n → ℤ) :
    algBorelHalfModulus q_half lam = q_half ^ (-weylTwoRhoExponent lam) := rfl

/-- Algebraic Borel modulus $\delta_B(q_{1/2}, \lambda) = (\delta_B^{1/2}(q_{1/2}, \lambda))^2$. -/
@[expose] def algBorelModulus {R : Type*} [CommMonoid R] (q_half : Rˣ) (lam : Fin n → ℤ) : Rˣ :=
  (algBorelHalfModulus q_half lam) ^ 2

/-- Unfolding formula for `algBorelModulus`. -/
theorem algBorelModulus_def {R : Type*} [CommMonoid R] (q_half : Rˣ) (lam : Fin n → ℤ) :
    algBorelModulus q_half lam = (algBorelHalfModulus q_half lam) ^ 2 := rfl

@[simp] theorem algBorelHalfModulus_zero {R : Type*} [CommMonoid R] (q_half : Rˣ) :
    algBorelHalfModulus q_half (0 : Fin n → ℤ) = 1 := by simp [algBorelHalfModulus]

/-- Multiplicativity of `algBorelHalfModulus` under coweight addition. -/
theorem algBorelHalfModulus_add {R : Type*} [CommMonoid R] (q_half : Rˣ) (lam mu : Fin n → ℤ) :
    algBorelHalfModulus q_half (lam + mu) =
      algBorelHalfModulus q_half lam * algBorelHalfModulus q_half mu := by
  rw [algBorelHalfModulus_def, algBorelHalfModulus_def, algBorelHalfModulus_def,
    weylTwoRhoExponent_add, neg_add, zpow_add]

/-- Central-shift invariance of `algBorelHalfModulus`. -/
@[simp] theorem algBorelHalfModulus_shiftCoweight {R : Type*} [CommMonoid R]
    (q_half : Rˣ) (c : ℤ) (lam : Fin n → ℤ) :
    algBorelHalfModulus q_half (shiftCoweight c lam) = algBorelHalfModulus q_half lam := by
  simp [algBorelHalfModulus]

/-- Contragredient invariance of `algBorelHalfModulus`. -/
@[simp] theorem algBorelHalfModulus_contragredientCoweight {R : Type*} [CommMonoid R]
    (q_half : Rˣ) (lam : Fin n → ℤ) :
    algBorelHalfModulus q_half (contragredientCoweight lam) = algBorelHalfModulus q_half lam := by
  simp [algBorelHalfModulus]

/-- Algebraic Haar Jacobian cancellation $\delta_B^{1/2}\delta_B^{1/2}\delta_B^{-1} = 1$. -/
theorem algBorelHalfModulus_mul_self_mul_inv_modulus {R : Type*} [CommMonoid R]
    (q_half : Rˣ) (lam : Fin n → ℤ) :
    (algBorelHalfModulus q_half lam : R) * (algBorelHalfModulus q_half lam : R) *
      (((algBorelModulus q_half lam)⁻¹ : Rˣ) : R) = 1 := by
  have hunit : algBorelHalfModulus q_half lam * algBorelHalfModulus q_half lam *
      (algBorelModulus q_half lam)⁻¹ = 1 := by
    rw [algBorelModulus_def, ← sq, mul_inv_cancel]
  simpa only [Units.val_mul, Units.val_one] using congrArg (Units.val : Rˣ → R) hunit

/-- Real Borel half-modulus $q^{-\langle 2\rho, \lambda \rangle / 2}$. -/
@[expose] noncomputable def realBorelHalfModulus (q : ℝ) (lam : Fin n → ℤ) : ℝ :=
  q ^ (-(weylTwoRhoExponent lam : ℝ) / 2)

/-- Unfolding formula for `realBorelHalfModulus`. -/
theorem realBorelHalfModulus_def (q : ℝ) (lam : Fin n → ℤ) :
    realBorelHalfModulus q lam = q ^ (-(weylTwoRhoExponent lam : ℝ) / 2) := rfl

/-- Real Borel modulus $q^{-\langle 2\rho, \lambda \rangle}$. -/
@[expose] noncomputable def realBorelModulus (q : ℝ) (lam : Fin n → ℤ) : ℝ :=
  q ^ (-(weylTwoRhoExponent lam : ℝ))

/-- Unfolding formula for `realBorelModulus`. -/
theorem realBorelModulus_def (q : ℝ) (lam : Fin n → ℤ) :
    realBorelModulus q lam = q ^ (-(weylTwoRhoExponent lam : ℝ)) := rfl

/-- Multiplicativity of `realBorelHalfModulus` for $q > 0$. -/
theorem realBorelHalfModulus_add {q : ℝ} (hq : 0 < q) (lam mu : Fin n → ℤ) :
    realBorelHalfModulus q (lam + mu) =
      realBorelHalfModulus q lam * realBorelHalfModulus q mu := by
  rw [realBorelHalfModulus_def, realBorelHalfModulus_def, realBorelHalfModulus_def,
    weylTwoRhoExponent_add, Int.cast_add, ← Real.rpow_add hq]
  congr 1
  ring

/-- Exact real Haar Jacobian cancellation for $q > 0$. -/
theorem realBorelHalfModulus_mul_self_mul_inv_modulus {q : ℝ} (hq : 0 < q) (lam : Fin n → ℤ) :
    realBorelHalfModulus q lam * realBorelHalfModulus q lam *
      (realBorelModulus q lam)⁻¹ = 1 := by
  have hsq : realBorelHalfModulus q lam * realBorelHalfModulus q lam = realBorelModulus q lam := by
    rw [realBorelHalfModulus_def, ← Real.rpow_add hq, realBorelModulus_def]
    congr 1
    ring
  rw [hsq]
  exact mul_inv_cancel₀ (Real.rpow_pos_of_pos hq _).ne'

/-- Modulus decay: when $q \ge 1$ and $\lambda$ is dominant, $\delta_{B,\mathbb{R}}^{1/2} \le 1$. -/
theorem realBorelHalfModulus_le_one {q : ℝ} (hq : 1 ≤ q)
    {lam : Fin n → ℤ} (hlam : IsDominantCoweight lam) :
    realBorelHalfModulus q lam ≤ 1 := by
  rw [realBorelHalfModulus_def]
  have hnonneg : (0 : ℝ) ≤ (weylTwoRhoExponent lam : ℝ) := by
    exact_mod_cast weylTwoRhoExponent_nonneg hlam
  exact Real.rpow_le_one_of_one_le_of_nonpos hq (by linarith)

end BorelModulus

/-! ### 4. Canonical Shift Decomposition and Laurent–Schur Characters -/

section CanonicalShiftAndLaurentSchur

private theorem youngDiagram_eq_bot_of_colLen_le_zero {μ : YoungDiagram} (h : μ.colLen 0 ≤ 0) :
    μ = ⊥ :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by
    simpa using YoungDiagram.rowLen_eq_zero_of_colLen_le (h.trans (Nat.zero_le i)))

/-- Minimum (last) coordinate $\lambda_{n-1}$ of a coweight when $n > 0$, and $0$ when $n = 0$. -/
@[expose] def minEntry {n : ℕ} (lam : Fin n → ℤ) : ℤ :=
  if h : 0 < n then lam ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ else 0

@[simp] theorem minEntry_succ {n : ℕ} (lam : Fin (n + 1) → ℤ) :
    minEntry lam = lam (Fin.last n) := by simp [minEntry, Fin.last]

/-- Formula for `minEntry` in positive rank $n > 0$. -/
theorem minEntry_of_pos {n : ℕ} (hn : 0 < n) (lam : Fin n → ℤ) :
    minEntry lam = lam ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by simp [minEntry, hn]

@[simp] theorem minEntry_zero {n : ℕ} : minEntry (0 : Fin n → ℤ) = 0 := by simp [minEntry]

/-- For a dominant coweight $\lambda$, `minEntry lam` bounds every coordinate from below. -/
theorem minEntry_le {n : ℕ} {lam : Fin n → ℤ} (hlam : IsDominantCoweight lam) (i : Fin n) :
    minEntry lam ≤ lam i := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  rw [minEntry_of_pos hn]
  apply hlam
  rw [Fin.le_def]
  simp only
  have hi : (i : ℕ) < n := i.isLt
  omega

/-- Central translation adds $c$ to `minEntry` when $n > 0$. -/
theorem minEntry_shiftCoweight_of_pos {n : ℕ} (hn : 0 < n) (c : ℤ) (lam : Fin n → ℤ) :
    minEntry (shiftCoweight c lam) = minEntry lam + c := by
  rw [minEntry_of_pos hn, minEntry_of_pos hn, shiftCoweight_apply]

/-- On `contragredientCoweight lam` for $n > 0$, `minEntry` equals $-\lambda_0$. -/
theorem minEntry_contragredientCoweight_of_pos {n : ℕ} (hn : 0 < n) (lam : Fin n → ℤ) :
    minEntry (contragredientCoweight lam) = -lam ⟨0, hn⟩ := by
  rw [minEntry_of_pos hn, contragredientCoweight_apply]
  congr 2
  ext
  simp only [Fin.val_rev]
  omega

/-- Young diagram of a dominant coweight $\lambda$ shifted by $m \in \mathbb{Z}$. -/
@[expose] def shiftedDiagram {n : ℕ} (lam : Fin n → ℤ) (hlam : IsDominantCoweight lam) (m : ℤ) :
    YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin n ↦ (lam i - m).toNat)
    (fun _ _ hij ↦ Int.toNat_le_toNat (sub_le_sub_right (hlam hij) m))

@[simp] theorem rowLen_shiftedDiagram {n : ℕ} (lam : Fin n → ℤ) (hlam : IsDominantCoweight lam)
    (m : ℤ) (i : Fin n) : (shiftedDiagram lam hlam m).rowLen i = (lam i - m).toNat :=
  YoungDiagram.rowLen_ofRowLensFin _ _ i

@[simp] theorem rowLen_shiftedDiagram_eq_zero_of_le {n : ℕ} (lam : Fin n → ℤ)
    (hlam : IsDominantCoweight lam) (m : ℤ) {i : ℕ} (hi : n ≤ i) :
    (shiftedDiagram lam hlam m).rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

/-- First-column height bound $\mathrm{colLen}_0(\Delta(\lambda, m)) \le n$. -/
theorem colLen_zero_shiftedDiagram_le {n : ℕ} (lam : Fin n → ℤ)
    (hlam : IsDominantCoweight lam) (m : ℤ) : (shiftedDiagram lam hlam m).colLen 0 ≤ n :=
  YoungDiagram.colLen_zero_ofRowLensFin_le _ _

/-- Young diagram of an effective dominant coweight $\lambda$, equal to `shiftedDiagram` at $0$. -/
@[expose]
def effectiveDiagram {n : ℕ} (lam : Fin n → ℤ) (hlam : IsDominantCoweight lam) : YoungDiagram :=
  shiftedDiagram lam hlam 0

@[simp] theorem rowLen_effectiveDiagram {n : ℕ} (lam : Fin n → ℤ) (hlam : IsDominantCoweight lam)
    (i : Fin n) : (effectiveDiagram lam hlam).rowLen i = (lam i).toNat := by simp [effectiveDiagram]

@[simp] theorem rowLen_effectiveDiagram_eq_zero_of_le {n : ℕ} (lam : Fin n → ℤ)
    (hlam : IsDominantCoweight lam) {i : ℕ} (hi : n ≤ i) :
    (effectiveDiagram lam hlam).rowLen i = 0 := rowLen_shiftedDiagram_eq_zero_of_le lam hlam 0 hi

/-- Canonical base Young diagram $\Delta_0(\lambda)$ obtained by subtracting `minEntry lam`. -/
@[expose]
def coweightBaseDiagram {n : ℕ} (lam : Fin n → ℤ) (hlam : IsDominantCoweight lam) : YoungDiagram :=
  shiftedDiagram lam hlam (minEntry lam)

@[simp] theorem rowLen_coweightBaseDiagram {n : ℕ} (lam : Fin n → ℤ)
    (hlam : IsDominantCoweight lam) (i : Fin n) :
    (coweightBaseDiagram lam hlam).rowLen i = (lam i - minEntry lam).toNat :=
  rowLen_shiftedDiagram lam hlam (minEntry lam) i

@[simp] theorem rowLen_coweightBaseDiagram_eq_zero_of_le {n : ℕ} (lam : Fin n → ℤ)
    (hlam : IsDominantCoweight lam) {i : ℕ} (hi : n ≤ i) :
    (coweightBaseDiagram lam hlam).rowLen i = 0 :=
  rowLen_shiftedDiagram_eq_zero_of_le lam hlam (minEntry lam) hi

/-- Integer cast of the $i$-th row length of `coweightBaseDiagram`. -/
theorem natCast_rowLen_coweightBaseDiagram {n : ℕ} (lam : Fin n → ℤ)
    (hlam : IsDominantCoweight lam) (i : Fin n) :
    ((coweightBaseDiagram lam hlam).rowLen i : ℤ) = lam i - minEntry lam := by
  rw [rowLen_coweightBaseDiagram, Int.toNat_of_nonneg (sub_nonneg.mpr (minEntry_le hlam i))]

/-- Coarse height bound $\mathrm{colLen}_0(\Delta_0(\lambda)) \le n$. -/
theorem colLen_zero_coweightBaseDiagram_le {n : ℕ} (lam : Fin n → ℤ)
    (hlam : IsDominantCoweight lam) : (coweightBaseDiagram lam hlam).colLen 0 ≤ n :=
  colLen_zero_shiftedDiagram_le lam hlam (minEntry lam)

/-- Sharp height bound $\mathrm{colLen}_0(\Delta_0(\lambda)) \le n - 1$ (row $n - 1$ vanishes). -/
theorem colLen_zero_coweightBaseDiagram_le_pred {n : ℕ} (lam : Fin n → ℤ)
    (hlam : IsDominantCoweight lam) : (coweightBaseDiagram lam hlam).colLen 0 ≤ n - 1 := by
  cases n with
  | zero => exact colLen_zero_coweightBaseDiagram_le lam hlam
  | succ m =>
    by_contra hlt
    have hpos : 0 < (coweightBaseDiagram lam hlam).rowLen m :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_le hlt))
    have hlast : (coweightBaseDiagram lam hlam).rowLen (Fin.last m) = 0 := by
      rw [rowLen_coweightBaseDiagram, minEntry_succ, sub_self, Int.toNat_zero]
    simp only [Fin.val_last] at hlast
    omega

@[simp] theorem coweightBaseDiagram_zero {n : ℕ} :
    coweightBaseDiagram (0 : Fin n → ℤ) isDominantCoweight_zero = ⊥ := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  by_cases hi : i < n
  · simpa using rowLen_coweightBaseDiagram (0 : Fin n → ℤ) isDominantCoweight_zero ⟨i, hi⟩
  · simpa using rowLen_coweightBaseDiagram_eq_zero_of_le (0 : Fin n → ℤ)
      isDominantCoweight_zero (Nat.le_of_not_lt hi)

/-- Central translation preserves `coweightBaseDiagram`. -/
@[simp] theorem coweightBaseDiagram_shiftCoweight {n : ℕ} (c : ℤ) (lam : Fin n → ℤ)
    (hlam : IsDominantCoweight lam) :
    coweightBaseDiagram (shiftCoweight c lam) (hlam.shift c) = coweightBaseDiagram lam hlam := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  by_cases hi : i < n
  · have hn : 0 < n := Nat.zero_lt_of_lt hi
    rw [rowLen_coweightBaseDiagram (shiftCoweight c lam) (hlam.shift c) ⟨i, hi⟩,
      rowLen_coweightBaseDiagram lam hlam ⟨i, hi⟩, minEntry_shiftCoweight_of_pos hn,
      shiftCoweight_apply]
    congr 1
    omega
  · rw [rowLen_coweightBaseDiagram_eq_zero_of_le _ _ (Nat.le_of_not_lt hi),
      rowLen_coweightBaseDiagram_eq_zero_of_le _ _ (Nat.le_of_not_lt hi)]

/-- Number of boxes of `coweightBaseDiagram` equals $|\lambda| - n \cdot m_{\min}(\lambda)$. -/
theorem natCast_card_coweightBaseDiagram {n : ℕ} (lam : Fin n → ℤ)
    (hlam : IsDominantCoweight lam) :
    ((coweightBaseDiagram lam hlam).card : ℤ) = coweightSum lam - (n : ℤ) * minEntry lam := by
  have hcard : (coweightBaseDiagram lam hlam).card = ∑ i : Fin n, (lam i - minEntry lam).toNat :=
    YoungDiagram.card_ofRowLensFin _ _
  rw [hcard, Nat.cast_sum]
  calc (∑ i : Fin n, (((lam i - minEntry lam).toNat : ℕ) : ℤ))
      = ∑ i : Fin n, (lam i - minEntry lam) :=
          Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (sub_nonneg.mpr (minEntry_le hlam i))
    _ = coweightSum lam - (n : ℤ) * minEntry lam := by simp [coweightSum, Finset.sum_sub_distrib]

/-- Canonical bijection ($n \ge 1$) between dominant coweights and `{μ // colLen 0 ≤ n - 1} × ℤ`. -/
@[expose] def dominantCoweightEquivDiagramShift {n : ℕ} (hn : 0 < n) :
    {lam : Fin n → ℤ // IsDominantCoweight lam} ≃
      {μ : YoungDiagram // μ.colLen 0 ≤ n - 1} × ℤ where
  toFun l := (⟨coweightBaseDiagram l.1 l.2, colLen_zero_coweightBaseDiagram_le_pred l.1 l.2⟩,
    minEntry l.1)
  invFun p := ⟨fun i : Fin n ↦ (p.1.1.rowLen i : ℤ) + p.2,
    fun _ _ hij ↦ add_le_add_left (Int.ofNat_le.mpr (p.1.1.rowLen_anti _ _ hij)) p.2⟩
  left_inv l := by
    ext i
    dsimp only
    have h := natCast_rowLen_coweightBaseDiagram l.1 l.2 i
    omega
  right_inv p := by
    obtain ⟨⟨μ, hμ⟩, m⟩ := p
    have hmin : minEntry (fun i : Fin n ↦ (μ.rowLen i : ℤ) + m) = m := by
      rw [minEntry_of_pos hn]
      have hlast : μ.rowLen (n - 1) = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le hμ
      simp [hlast]
    refine Prod.ext (Subtype.ext (YoungDiagram.rowLen_injective (funext fun i ↦ ?_))) hmin
    by_cases hi : i < n
    · have hrow := rowLen_coweightBaseDiagram (fun j : Fin n ↦ (μ.rowLen j : ℤ) + m)
        (fun _ _ hij ↦ add_le_add_left (Int.ofNat_le.mpr (μ.rowLen_anti _ _ hij)) m) ⟨i, hi⟩
      rw [hrow, hmin, add_sub_cancel_right, Int.toNat_natCast]
    · rw [rowLen_coweightBaseDiagram_eq_zero_of_le _ _ (Nat.le_of_not_lt hi),
        YoungDiagram.rowLen_eq_zero_of_colLen_le (hμ.trans ((Nat.sub_le n 1).trans
          (Nat.le_of_not_lt hi)))]

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Laurent–Schur character $s_\lambda(\alpha_0, \dots, \alpha_{n-1}) \in R$ of a dominant coweight
$\lambda \in \mathbb{Z}^n$ at Satake parameters $\alpha : \mathrm{Fin}\,n \to R^\times$. -/
@[expose] noncomputable def laurentSchur (alpha : Fin n → Rˣ) (lam : Fin n → ℤ)
    (hlam : IsDominantCoweight lam) : R :=
  (((∏ i : Fin n, alpha i) ^ minEntry lam : Rˣ) : R) *
    MvPolynomial.eval (fun i ↦ (alpha i : R))
      (TauCeti.diagramSchurPoly n R (coweightBaseDiagram lam hlam))

/-- Unfolding formula for `laurentSchur`. -/
theorem laurentSchur_def (alpha : Fin n → Rˣ) (lam : Fin n → ℤ) (hlam : IsDominantCoweight lam) :
    laurentSchur alpha lam hlam =
      (((∏ i : Fin n, alpha i) ^ minEntry lam : Rˣ) : R) *
        MvPolynomial.eval (fun i ↦ (alpha i : R))
          (TauCeti.diagramSchurPoly n R (coweightBaseDiagram lam hlam)) := rfl

/-- Totalized Laurent–Schur character on $\mathbb{Z}^n$ (`0` outside the dominant cone). -/
@[expose] noncomputable def dominantSchurOrZero (alpha : Fin n → Rˣ) (lam : Fin n → ℤ) : R :=
  if h : IsDominantCoweight lam then laurentSchur alpha lam h else 0

@[simp] theorem dominantSchurOrZero_of_dominant (alpha : Fin n → Rˣ) {lam : Fin n → ℤ}
    (hlam : IsDominantCoweight lam) :
    dominantSchurOrZero alpha lam = laurentSchur alpha lam hlam := by
  simp [dominantSchurOrZero, hlam]

@[simp] theorem dominantSchurOrZero_of_not_dominant (alpha : Fin n → Rˣ) {lam : Fin n → ℤ}
    (hlam : ¬IsDominantCoweight lam) :
    dominantSchurOrZero alpha lam = 0 := by simp [dominantSchurOrZero, hlam]

/-- Shift-independence of `laurentSchur` for any uniform lower bound $m \le \lambda_i$. -/
theorem laurentSchur_eq_mul_eval_shiftedDiagram (alpha : Fin n → Rˣ) {lam : Fin n → ℤ}
    (hlam : IsDominantCoweight lam) (m : ℤ) (hm : ∀ i : Fin n, m ≤ lam i) :
    laurentSchur alpha lam hlam =
      (((∏ i : Fin n, alpha i) ^ m : Rˣ) : R) *
        MvPolynomial.eval (fun i ↦ (alpha i : R))
          (TauCeti.diagramSchurPoly n R (shiftedDiagram lam hlam m)) := by
  cases n with
  | zero =>
    rw [laurentSchur_def,
      youngDiagram_eq_bot_of_colLen_le_zero (colLen_zero_coweightBaseDiagram_le lam hlam),
      youngDiagram_eq_bot_of_colLen_le_zero (colLen_zero_shiftedDiagram_le lam hlam m)]
    simp [TauCeti.diagramSchurPoly_bot]
  | succ r =>
    have hm_min : m ≤ minEntry lam := by
      rw [minEntry_succ]
      exact hm (Fin.last r)
    set k : ℕ := (minEntry lam - m).toNat
    have hk : (k : ℤ) = minEntry lam - m := Int.toNat_of_nonneg (sub_nonneg.mpr hm_min)
    have hrow : ∀ j < r + 1, (shiftedDiagram lam hlam m).rowLen j =
        (coweightBaseDiagram lam hlam).rowLen j + k := fun j hj ↦ by
      have hs := rowLen_shiftedDiagram lam hlam m ⟨j, hj⟩
      have hb := rowLen_coweightBaseDiagram lam hlam ⟨j, hj⟩
      have hmin_j := minEntry_le hlam ⟨j, hj⟩
      rw [hs, hb]
      omega
    have hpoly := TauCeti.diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add R
      (colLen_zero_coweightBaseDiagram_le lam hlam)
      (colLen_zero_shiftedDiagram_le lam hlam m) hrow
    have hm_add : minEntry lam = m + (k : ℤ) := by omega
    rw [hpoly, map_mul, map_pow, map_prod]
    simp only [eval_X]
    rw [laurentSchur_def, hm_add, zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val,
      Units.coe_prod, mul_assoc]

/-- Effective partition agreement: for effective $\lambda$, `laurentSchur` equals `s_μ(α)`. -/
theorem laurentSchur_eq_eval_effectiveDiagram (alpha : Fin n → Rˣ) {lam : Fin n → ℤ}
    (hlam : IsDominantCoweight lam) (heff : IsEffectiveCoweight lam) :
    laurentSchur alpha lam hlam =
      MvPolynomial.eval (fun i ↦ (alpha i : R))
        (TauCeti.diagramSchurPoly n R (effectiveDiagram lam hlam)) := by
  rw [effectiveDiagram, laurentSchur_eq_mul_eval_shiftedDiagram alpha hlam 0 heff, zpow_zero,
    Units.val_one, one_mul]

/-- Central-character shift law: shifting $\lambda$ by $c$ multiplies by $(\prod_i \alpha_i)^c$. -/
theorem laurentSchur_shiftCoweight (alpha : Fin n → Rˣ) (c : ℤ) (lam : Fin n → ℤ)
    (hlam : IsDominantCoweight lam) :
    laurentSchur alpha (shiftCoweight c lam) (hlam.shift c) =
      (((∏ i : Fin n, alpha i) ^ c : Rˣ) : R) * laurentSchur alpha lam hlam := by
  by_cases hn : 0 < n
  · rw [laurentSchur_def, laurentSchur_def, coweightBaseDiagram_shiftCoweight c lam hlam,
      minEntry_shiftCoweight_of_pos hn, zpow_add, Units.val_mul]
    ring
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    rw [laurentSchur_def, laurentSchur_def,
      youngDiagram_eq_bot_of_colLen_le_zero
        (colLen_zero_coweightBaseDiagram_le (shiftCoweight c lam) (hlam.shift c)),
      youngDiagram_eq_bot_of_colLen_le_zero (colLen_zero_coweightBaseDiagram_le lam hlam)]
    simp [TauCeti.diagramSchurPoly_bot]

/-- $S_n$ Weyl symmetry of `laurentSchur` in the Satake parameters $\alpha$. -/
theorem laurentSchur_comp_perm (alpha : Fin n → Rˣ) (w : Equiv.Perm (Fin n))
    (lam : Fin n → ℤ) (hlam : IsDominantCoweight lam) :
    laurentSchur (alpha ∘ w) lam hlam = laurentSchur alpha lam hlam := by
  rw [laurentSchur_def, laurentSchur_def]
  have hprod : (∏ i : Fin n, alpha (w i)) = ∏ i : Fin n, alpha i :=
    Equiv.Perm.prod_comp w univ alpha (by simp)
  have heval : MvPolynomial.eval (fun i ↦ ((alpha (w i) : Rˣ) : R))
        (TauCeti.diagramSchurPoly n R (coweightBaseDiagram lam hlam)) =
      MvPolynomial.eval (fun i ↦ (alpha i : R))
        (TauCeti.diagramSchurPoly n R (coweightBaseDiagram lam hlam)) := by
    have hcomp : (fun i : Fin n ↦ ((alpha (w i) : Rˣ) : R)) =
        (fun i : Fin n ↦ (alpha i : R)) ∘ w := rfl
    rw [hcomp, ← MvPolynomial.eval_rename,
      TauCeti.isSymmetric_diagramSchurPoly n R (coweightBaseDiagram lam hlam) w]
  rw [Function.comp_def, hprod, heval]

/-- At the zero coweight, `laurentSchur` evaluates to $1$. -/
@[simp] theorem laurentSchur_zero (alpha : Fin n → Rˣ) :
    laurentSchur alpha (0 : Fin n → ℤ) isDominantCoweight_zero = 1 := by simp [laurentSchur]

/-- Scalar Satake specialization at $(u, \dots, u)$ gives $u^{|\lambda|} \#\mathrm{SSYT}_n$. -/
theorem laurentSchur_const (u : Rˣ) (lam : Fin n → ℤ) (hlam : IsDominantCoweight lam) :
    laurentSchur (fun _ : Fin n ↦ u) lam hlam =
      ((u ^ coweightSum lam : Rˣ) : R) *
        (Nat.card (TauCeti.BoundedSSYT n (coweightBaseDiagram lam hlam)) : R) := by
  set μ := coweightBaseDiagram lam hlam
  have heval : MvPolynomial.eval (fun _ : Fin n ↦ (u : R)) (TauCeti.diagramSchurPoly n R μ) =
      ((u ^ (μ.card : ℤ) : Rˣ) : R) * (Nat.card (TauCeti.BoundedSSYT n μ) : R) := by
    rw [TauCeti.eval_diagramSchurPoly]
    have hterm : ∀ T : TauCeti.BoundedSSYT n μ,
        (∏ i : Fin n, (u : R) ^ TauCeti.BoundedSSYT.weight T i) = (u : R) ^ μ.card := fun T ↦ by
      rw [Finset.prod_pow_eq_pow_sum, TauCeti.BoundedSSYT.sum_weight T]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul,
      zpow_natCast, Units.val_pow_eq_pow_val, mul_comm]
  have hexp : (n : ℤ) * minEntry lam + (μ.card : ℤ) = coweightSum lam := by
    have hcard := natCast_card_coweightBaseDiagram lam hlam
    change (μ.card : ℤ) = coweightSum lam - (n : ℤ) * minEntry lam at hcard
    omega
  rw [laurentSchur_def, heval, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← zpow_natCast, ← zpow_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add, hexp]

/-- Minuscule evaluation: for $0 \le k \le n$, $s_{\omega_k}(\alpha) = e_k(\alpha)$. -/
theorem laurentSchur_fundamentalCoweight {k : ℕ} (hk : k ≤ n) (alpha : Fin n → Rˣ) :
    laurentSchur alpha (fundamentalCoweight (n := n) k)
        (isDominantCoweight_fundamentalCoweight k) =
      MvPolynomial.eval (fun i ↦ (alpha i : R)) (MvPolynomial.esymm (Fin n) R k) := by
  rw [laurentSchur_eq_eval_effectiveDiagram alpha (isDominantCoweight_fundamentalCoweight k)
    (isEffectiveCoweight_fundamentalCoweight k)]
  set μ := effectiveDiagram (fundamentalCoweight (n := n) k)
    (isDominantCoweight_fundamentalCoweight k)
  have hle1 : μ.rowLen 0 ≤ 1 := by
    by_cases hn : 0 < n
    · have h0 := rowLen_effectiveDiagram (fundamentalCoweight (n := n) k)
        (isDominantCoweight_fundamentalCoweight k) ⟨0, hn⟩
      simp only [fundamentalCoweight_apply] at h0
      change μ.rowLen 0 = _ at h0
      rw [h0]
      split_ifs <;> omega
    · have h0 := rowLen_effectiveDiagram_eq_zero_of_le (fundamentalCoweight (n := n) k)
        (isDominantCoweight_fundamentalCoweight k) (Nat.le_of_not_lt hn)
      change μ.rowLen 0 = 0 at h0
      omega
  have hcard : μ.card = k := by
    have h1 : μ.card = ∑ i : Fin n, (fundamentalCoweight (n := n) k i - 0).toNat :=
      YoungDiagram.card_ofRowLensFin _ _
    have hc : (μ.card : ℤ) = ∑ i : Fin n, ((fundamentalCoweight (n := n) k i - 0).toNat : ℤ) := by
      exact_mod_cast h1
    have h2 : (∑ i : Fin n, ((fundamentalCoweight (n := n) k i - 0).toNat : ℤ)) =
        coweightSum (fundamentalCoweight (n := n) k) := by
      rw [coweightSum_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sub_zero]
      exact Int.toNat_of_nonneg (isEffectiveCoweight_fundamentalCoweight k i)
    have h3 := coweightSum_fundamentalCoweight hk
    omega
  rw [TauCeti.diagramSchurPoly_eq_esymm_of_rowLen_le_one hle1, hcard]

/-- Single-row evaluation: for $n \ge 1$, $s_{(d, 0, \dots, 0)}(\alpha) = h_d(\alpha)$. -/
theorem laurentSchur_singleRowCoweight (hn : 0 < n) (d : ℕ) (alpha : Fin n → Rˣ) :
    laurentSchur alpha (singleRowCoweight (n := n) d) (isDominantCoweight_singleRowCoweight d) =
      MvPolynomial.eval (fun i ↦ (alpha i : R)) (MvPolynomial.hsymm (Fin n) R d) := by
  rw [laurentSchur_eq_eval_effectiveDiagram alpha (isDominantCoweight_singleRowCoweight d)
    (isEffectiveCoweight_singleRowCoweight d)]
  set μ := effectiveDiagram (singleRowCoweight (n := n) d) (isDominantCoweight_singleRowCoweight d)
  have hcol : μ.colLen 0 ≤ 1 := by
    by_contra hlt
    have hpos : 0 < μ.rowLen 1 :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_le hlt))
    by_cases h1 : 1 < n
    · have hr1 := rowLen_effectiveDiagram (singleRowCoweight (n := n) d)
        (isDominantCoweight_singleRowCoweight d) ⟨1, h1⟩
      change μ.rowLen 1 = _ at hr1
      simp [singleRowCoweight] at hr1
      omega
    · have hr1 := rowLen_effectiveDiagram_eq_zero_of_le (singleRowCoweight (n := n) d)
        (isDominantCoweight_singleRowCoweight d) (Nat.le_of_not_lt h1)
      change μ.rowLen 1 = 0 at hr1
      omega
  have hcard : μ.card = d := by
    rw [YoungDiagram.card_eq_rowLen_of_colLen_le_one hcol]
    have hr0 := rowLen_effectiveDiagram (singleRowCoweight (n := n) d)
      (isDominantCoweight_singleRowCoweight d) ⟨0, hn⟩
    simpa [singleRowCoweight] using hr0
  rw [TauCeti.diagramSchurPoly_eq_hsymm_of_colLen_le_one hcol, hcard]

end CanonicalShiftAndLaurentSchur

/-! ### 5. Contragredient Duality of Laurent–Schur Characters -/

section ContragredientDuality

private theorem boundedSSYT_weight_le_of_rowLen_zero_le {n M : ℕ} {μ : YoungDiagram}
    (hM : μ.rowLen 0 ≤ M) (T : TauCeti.BoundedSSYT n μ) (i : Fin n) :
    TauCeti.BoundedSSYT.weight T i ≤ M := by
  rw [TauCeti.BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply]
  calc (μ.cells.filter fun c ↦ T.1 c.1 c.2 = (i : ℕ)).card
      ≤ (Finset.range M).card := by
        refine Finset.card_le_card_of_injOn Prod.snd (fun c hc ↦ ?_) (fun a ha b hb hab ↦ ?_)
        · have hmem : c ∈ μ := (YoungDiagram.mem_cells c).mp (Finset.mem_filter.mp hc).1
          exact Finset.mem_range.mpr ((YoungDiagram.mem_iff_lt_rowLen.mp hmem).trans_le
            ((μ.rowLen_anti 0 c.1 (Nat.zero_le _)).trans hM))
        · obtain ⟨ra, ca⟩ := a
          obtain ⟨rb, cb⟩ := b
          dsimp only at hab ha hb
          subst hab
          simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at ha hb
          have hfst : ra = rb := by
            rcases lt_trichotomy ra rb with hlt | heq | hgt
            · have hcs := T.1.col_strict hlt hb.1
              omega
            · exact heq
            · have hcs := T.1.col_strict hgt ha.1
              omega
          exact Prod.ext hfst rfl
    _ = M := Finset.card_range M

private theorem diagramSchurPoly_int_boxComplement {n M : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) (hν : ν.colLen 0 ≤ n)
    (hcomp : ∀ j : Fin n, ν.rowLen j + μ.rowLen (Fin.rev j) = M) :
    TauCeti.diagramSchurPoly n ℤ ν =
      ∑ T : TauCeti.BoundedSSYT n μ,
        ∏ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ (M - TauCeti.BoundedSSYT.weight T i) := by
  cases n with
  | zero =>
    rw [youngDiagram_eq_bot_of_colLen_le_zero hν, youngDiagram_eq_bot_of_colLen_le_zero hμ,
      TauCeti.diagramSchurPoly_bot, Finset.univ_unique, Finset.sum_singleton]
    simp
  | succ m =>
    have hM0 : μ.rowLen 0 ≤ M := by
      have hc := hcomp (Fin.last m)
      simp only [Fin.rev_last, Fin.val_zero] at hc
      omega
    let A := MvPolynomial (Fin (m + 1)) ℤ
    let K := FractionRing A
    let ι : A →+* K := algebraMap A K
    have hι_inj : Function.Injective ι := IsFractionRing.injective A K
    let x : Fin (m + 1) → K := fun i ↦ ι (X i)
    have hx : ∀ i : Fin (m + 1), x i ≠ 0 := fun i ↦
      (map_ne_zero_iff ι hι_inj).mpr (MvPolynomial.X_ne_zero i)
    let φ : A →+* K := MvPolynomial.eval₂Hom (Int.castRingHom K) (fun i ↦ (x i)⁻¹)
    have halt_flip : ∀ (B : ℕ) (α : Fin (m + 1) → ℕ), (∀ j, α j ≤ B) →
        (∏ i : Fin (m + 1), x i ^ B) * φ (TauCeti.alternant (Fin (m + 1)) ℤ α) =
          ι (TauCeti.alternant (Fin (m + 1)) ℤ fun j ↦ B - α j) := by
      intro B α hα
      rw [TauCeti.alternant_eq_sum, TauCeti.alternant_eq_sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, map_mul, map_mul,
        map_intCast, map_intCast, mul_left_comm]
      congr 1
      have hreidx : (∏ i : Fin (m + 1), x i ^ B) = ∏ i : Fin (m + 1), x (τ i) ^ B :=
        (Equiv.Perm.prod_comp τ univ (fun i ↦ x i ^ B) (by simp)).symm
      rw [hreidx, map_prod, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hφX : φ (X (τ i) ^ α i) = (x (τ i) ^ α i)⁻¹ := by
        rw [map_pow]
        dsimp only [φ]
        rw [MvPolynomial.eval₂Hom_X', inv_pow]
      have hιX : ι (X (τ i) ^ (B - α i)) = x (τ i) ^ (B - α i) := by simp [x]
      rw [hφX, hιX, ← pow_sub₀ (x (τ i)) (hx (τ i)) (hα i)]
    set P : A := ∑ T : TauCeti.BoundedSSYT (m + 1) μ,
      ∏ i : Fin (m + 1), (X i : A) ^ (M - TauCeti.BoundedSSYT.weight T i)
    have hschur_flip :
        (∏ i : Fin (m + 1), x i ^ M) * φ (TauCeti.diagramSchurPoly (m + 1) ℤ μ) = ι P := by
      have hφ_eval : φ (TauCeti.diagramSchurPoly (m + 1) ℤ μ) =
          MvPolynomial.eval (fun i ↦ (x i)⁻¹) (TauCeti.diagramSchurPoly (m + 1) K μ) := by
        rw [← TauCeti.map_diagramSchurPoly (Int.castRingHom K), MvPolynomial.eval_map]
        rfl
      rw [hφ_eval, TauCeti.eval_diagramSchurPoly, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hw := boundedSSYT_weight_le_of_rowLen_zero_le hM0 T i
      simp only [map_pow, x]
      rw [inv_pow, ← pow_sub₀ (ι (X i)) (hx i) hw]
    set δ : Fin (m + 1) → ℕ := fun j ↦ m - (j : ℕ)
    have hδ_le : ∀ j : Fin (m + 1), δ j ≤ m := fun j ↦ Nat.sub_le m j
    have hβ_le : ∀ j : Fin (m + 1), μ.betaNumber (m + 1) j ≤ M + m := fun j ↦ by
      rw [YoungDiagram.betaNumber_def]
      have hr : μ.rowLen j ≤ M := (μ.rowLen_anti 0 j (Nat.zero_le _)).trans hM0
      omega
    have hδ_rev : (fun j : Fin (m + 1) ↦ m - δ j) = δ ∘ revPerm (m + 1) := by
      funext j
      have hj : (j : ℕ) < m + 1 := j.isLt
      simp only [δ, Function.comp_apply, revPerm_apply, Fin.val_rev]
      omega
    have hβ_rev : (fun j : Fin (m + 1) ↦ (M + m) - μ.betaNumber (m + 1) j) =
        (fun j : Fin (m + 1) ↦ ν.betaNumber (m + 1) j) ∘ revPerm (m + 1) := by
      funext j
      have hj : (j : ℕ) < m + 1 := j.isLt
      have hc := hcomp (Fin.rev j)
      simp only [Fin.rev_rev] at hc
      have hrev_val : ((Fin.rev j : Fin (m + 1)) : ℕ) = m - (j : ℕ) := by
        simp only [Fin.val_rev]
        omega
      simp only [YoungDiagram.betaNumber_def, Function.comp_apply, revPerm_apply, hrev_val] at hc ⊢
      omega
    have hprod_split : (∏ i : Fin (m + 1), x i ^ (M + m)) =
        (∏ i : Fin (m + 1), x i ^ M) * (∏ i : Fin (m + 1), x i ^ m) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ pow_add (x i) M m
    have hmain_K :
        ι (P * (Equiv.Perm.sign (revPerm (m + 1)) • TauCeti.alternant (Fin (m + 1)) ℤ δ)) =
          ι (Equiv.Perm.sign (revPerm (m + 1)) •
            (TauCeti.diagramSchurPoly (m + 1) ℤ ν * TauCeti.alternant (Fin (m + 1)) ℤ δ)) := by
      have hb_μ : TauCeti.diagramSchurPoly (m + 1) ℤ μ * TauCeti.alternant (Fin (m + 1)) ℤ δ =
          TauCeti.alternant (Fin (m + 1)) ℤ (fun j ↦ μ.betaNumber (m + 1) j) := by
        simpa [δ] using TauCeti.diagramSchurPoly_mul_alternant (R := ℤ) (m + 1) μ hμ
      have hb_ν : TauCeti.diagramSchurPoly (m + 1) ℤ ν * TauCeti.alternant (Fin (m + 1)) ℤ δ =
          TauCeti.alternant (Fin (m + 1)) ℤ (fun j ↦ ν.betaNumber (m + 1) j) := by
        simpa [δ] using TauCeti.diagramSchurPoly_mul_alternant (R := ℤ) (m + 1) ν hν
      rw [map_mul, ← hschur_flip, ← TauCeti.alternant_comp_perm, ← hδ_rev, ← halt_flip m δ hδ_le,
        hb_ν, ← TauCeti.alternant_comp_perm, ← hβ_rev, ← halt_flip (M + m) _ hβ_le, ← hb_μ,
        map_mul, hprod_split]
      ring
    have hmain_A := hι_inj hmain_K
    rw [mul_smul_comm] at hmain_A
    have hsmul_eq : P * TauCeti.alternant (Fin (m + 1)) ℤ δ =
        TauCeti.diagramSchurPoly (m + 1) ℤ ν * TauCeti.alternant (Fin (m + 1)) ℤ δ := by
      simpa [smul_smul] using congrArg (fun q : A ↦ Equiv.Perm.sign (revPerm (m + 1)) • q) hmain_A
    have hinj_δ : Function.Injective δ := by simpa [δ] using TauCeti.injective_staircase (m + 1)
    exact (mul_right_cancel₀ (TauCeti.alternant_ne_zero_of_injective hinj_δ) hsmul_eq).symm

private theorem eval_diagramSchurPoly_boxComplement {n M : ℕ} {R : Type*} [CommRing R]
    {μ ν : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (hν : ν.colLen 0 ≤ n)
    (hcomp : ∀ j : Fin n, ν.rowLen j + μ.rowLen (Fin.rev j) = M) (alpha : Fin n → Rˣ) :
    MvPolynomial.eval (fun i ↦ (alpha i : R)) (TauCeti.diagramSchurPoly n R ν) =
      (((∏ i : Fin n, alpha i) ^ M : Rˣ) : R) *
        MvPolynomial.eval (fun i ↦ (((alpha i)⁻¹ : Rˣ) : R))
          (TauCeti.diagramSchurPoly n R μ) := by
  cases n with
  | zero =>
    rw [youngDiagram_eq_bot_of_colLen_le_zero hν, youngDiagram_eq_bot_of_colLen_le_zero hμ]
    simp [TauCeti.diagramSchurPoly_bot]
  | succ m =>
    have hM0 : μ.rowLen 0 ≤ M := by
      have hc := hcomp (Fin.last m)
      simp only [Fin.rev_last, Fin.val_zero] at hc
      omega
    have hpolyR : TauCeti.diagramSchurPoly (m + 1) R ν =
        ∑ T : TauCeti.BoundedSSYT (m + 1) μ,
          ∏ i : Fin (m + 1),
            (X i : MvPolynomial (Fin (m + 1)) R) ^ (M - TauCeti.BoundedSSYT.weight T i) := by
      rw [← TauCeti.map_diagramSchurPoly (Int.castRingHom R),
        diagramSchurPoly_int_boxComplement hμ hν hcomp]
      simp [map_sum, map_prod, map_pow]
    rw [hpolyR, map_sum, TauCeti.eval_diagramSchurPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [map_prod, Units.val_pow_eq_pow_val, Units.coe_prod, ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [eval_pow, eval_X]
    set w := TauCeti.BoundedSSYT.weight T i
    have hw : w ≤ M := boundedSSYT_weight_le_of_rowLen_zero_le hM0 T i
    have hu : (alpha i : R) ^ M = (alpha i : R) ^ (M - w) * (alpha i : R) ^ w := by
      rw [← pow_add, Nat.sub_add_cancel hw]
    have hcancel : (alpha i : R) ^ w * (((alpha i)⁻¹ : Rˣ) : R) ^ w = 1 := by
      rw [← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow]
    rw [hu, mul_assoc, hcancel, mul_one]

/-- **Contragredient duality**: $s_\lambda(\alpha^{-1}) = s_{\lambda^\vee}(\alpha)$. -/
theorem laurentSchur_inv_eq_contragredient {n : ℕ} {R : Type*} [CommRing R]
    (alpha : Fin n → Rˣ) (lam : Fin n → ℤ) (hlam : IsDominantCoweight lam) :
    laurentSchur (fun i ↦ (alpha i)⁻¹) lam hlam =
      laurentSchur alpha (contragredientCoweight lam) hlam.contragredient := by
  by_cases hn : 0 < n
  · set μ := coweightBaseDiagram lam hlam
    set ν := coweightBaseDiagram (contragredientCoweight lam) hlam.contragredient
    set M : ℕ := (lam ⟨0, hn⟩ - minEntry lam).toNat
    have hM_int : (M : ℤ) = lam ⟨0, hn⟩ - minEntry lam :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (minEntry_le hlam ⟨0, hn⟩))
    have hcomp : ∀ j : Fin n, ν.rowLen j + μ.rowLen (Fin.rev j) = M := fun j ↦ by
      have hν_j := natCast_rowLen_coweightBaseDiagram
        (contragredientCoweight lam) hlam.contragredient j
      have hμ_j := natCast_rowLen_coweightBaseDiagram lam hlam (Fin.rev j)
      rw [minEntry_contragredientCoweight_of_pos hn, contragredientCoweight_apply] at hν_j
      change (ν.rowLen j : ℤ) = _ at hν_j
      change (μ.rowLen (Fin.rev j) : ℤ) = _ at hμ_j
      omega
    have heval := eval_diagramSchurPoly_boxComplement (R := R)
      (colLen_zero_coweightBaseDiagram_le lam hlam)
      (colLen_zero_coweightBaseDiagram_le (contragredientCoweight lam) hlam.contragredient)
      hcomp alpha
    rw [laurentSchur_def, laurentSchur_def]
    change _ = (((∏ i : Fin n, alpha i) ^ minEntry (contragredientCoweight lam) : Rˣ) : R) *
      MvPolynomial.eval (fun i ↦ (alpha i : R)) (TauCeti.diagramSchurPoly n R ν)
    rw [heval, minEntry_contragredientCoweight_of_pos hn, ← mul_assoc, ← Units.val_mul]
    congr 1
    congr 1
    rw [Finset.prod_inv_distrib, inv_zpow, ← zpow_neg, ← zpow_natCast, ← zpow_add]
    congr 1
    omega
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    rw [laurentSchur_def, laurentSchur_def,
      youngDiagram_eq_bot_of_colLen_le_zero (colLen_zero_coweightBaseDiagram_le lam hlam),
      youngDiagram_eq_bot_of_colLen_le_zero
        (colLen_zero_coweightBaseDiagram_le (contragredientCoweight lam) hlam.contragredient)]
    simp [TauCeti.diagramSchurPoly_bot]

/-- **Contragredient duality for `dominantSchurOrZero`** across all coweights in $\mathbb{Z}^n$. -/
theorem dominantSchurOrZero_inv_eq_contragredient {n : ℕ} {R : Type*} [CommRing R]
    (alpha : Fin n → Rˣ) (lam : Fin n → ℤ) :
    dominantSchurOrZero (fun i ↦ (alpha i)⁻¹) lam =
      dominantSchurOrZero alpha (contragredientCoweight lam) := by
  by_cases hlam : IsDominantCoweight lam
  · rw [dominantSchurOrZero_of_dominant _ hlam,
      dominantSchurOrZero_of_dominant _ hlam.contragredient, laurentSchur_inv_eq_contragredient]
  · have hnc : ¬IsDominantCoweight (contragredientCoweight lam) := by
      rwa [isDominantCoweight_contragredientCoweight_iff]
    rw [dominantSchurOrZero_of_not_dominant _ hlam, dominantSchurOrZero_of_not_dominant _ hnc]

end ContragredientDuality

/-! ### 6. Explicit Low-Rank Evaluations ($n = 1, 2, 3$) and Concrete Witnesses -/

section LowRankEvaluations

/-- Every coweight in rank $1$ is automatically dominant. -/
theorem isDominantCoweight_fin_one (lam : Fin 1 → ℤ) : IsDominantCoweight lam :=
  fun i j _ ↦ by rw [Subsingleton.elim i j]

/-- Rank-$1$ Laurent–Schur evaluation: $s_{(\lambda_0)}(\alpha_0) = \alpha_0^{\lambda_0}$. -/
theorem laurentSchur_fin_one {R : Type*} [CommRing R]
    (alpha : Fin 1 → Rˣ) (lam : Fin 1 → ℤ) :
    laurentSchur alpha lam (isDominantCoweight_fin_one lam) =
      (((alpha 0) ^ (lam 0) : Rˣ) : R) := by
  have hbot : coweightBaseDiagram lam (isDominantCoweight_fin_one lam) = ⊥ :=
    youngDiagram_eq_bot_of_colLen_le_zero
      (colLen_zero_coweightBaseDiagram_le_pred lam (isDominantCoweight_fin_one lam))
  rw [laurentSchur_def, hbot, TauCeti.diagramSchurPoly_bot, map_one, mul_one,
    Fin.prod_univ_one, minEntry_succ, Fin.last_zero]

/-- Explicit rank-$2$ Weyl $2\rho$ formula $\langle 2\rho, (a, b) \rangle = a - b$. -/
theorem weylTwoRhoExponent_fin_two (a b : ℤ) :
    weylTwoRhoExponent (![a, b] : Fin 2 → ℤ) = a - b := by
  rw [weylTwoRhoExponent_def, Fin.sum_univ_two]
  simp
  ring

private theorem diagramSchurPoly_fin_two_singleRow {d : ℕ} {R : Type*} [CommRing R]
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 1) (hd : μ.rowLen 0 = d) :
    TauCeti.diagramSchurPoly 2 R μ =
      ∑ k ∈ Finset.range (d + 1),
        (X 0 : MvPolynomial (Fin 2) R) ^ k * (X 1 : MvPolynomial (Fin 2) R) ^ (d - k) := by
  have hint : TauCeti.diagramSchurPoly 2 ℤ μ =
      ∑ k ∈ Finset.range (d + 1),
        (X 0 : MvPolynomial (Fin 2) ℤ) ^ k * (X 1 : MvPolynomial (Fin 2) ℤ) ^ (d - k) := by
    have hμ2 : μ.colLen 0 ≤ 2 := hμ.trans (by omega)
    have hvan_ne : TauCeti.alternant (Fin 2) ℤ (fun j : Fin 2 ↦ 2 - 1 - (j : ℕ)) ≠ 0 :=
      TauCeti.alternant_ne_zero_of_injective (TauCeti.injective_staircase 2)
    refine mul_right_cancel₀ hvan_ne ?_
    rw [TauCeti.diagramSchurPoly_mul_alternant 2 μ hμ2, TauCeti.alternant_def,
      TauCeti.alternant_def, Matrix.det_fin_two, Matrix.det_fin_two]
    have hr1 : μ.rowLen 1 = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le hμ
    have hb0 : μ.betaNumber 2 0 = d + 1 := by simp [YoungDiagram.betaNumber_def, hd]
    have hb1 : μ.betaNumber 2 1 = 0 := by simp [YoungDiagram.betaNumber_def, hr1]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, hb0, hb1, Nat.reduceSub, pow_one,
      pow_zero, mul_one, one_mul]
    exact ((Commute.all (X 0 : MvPolynomial (Fin 2) ℤ) (X 1)).geom_sum₂_mul (d + 1)).symm
  rw [← TauCeti.map_diagramSchurPoly (Int.castRingHom R), hint]
  simp [map_sum, map_mul, map_pow]

/-- Explicit rank-$2$ Laurent–Schur formula for $b \le a$ ($d = (a - b)_+$):
$s_{(a, b)}(\alpha) = (\alpha_0 \alpha_1)^b \sum_{k=0}^d \alpha_0^k \alpha_1^{d - k}$. -/
theorem laurentSchur_fin_two {R : Type*} [CommRing R]
    (alpha : Fin 2 → Rˣ) {a b : ℤ} (hlam : IsDominantCoweight (![a, b] : Fin 2 → ℤ)) :
    laurentSchur alpha (![a, b] : Fin 2 → ℤ) hlam =
      (((alpha 0 * alpha 1) ^ b : Rˣ) : R) *
        ∑ k ∈ Finset.range ((a - b).toNat + 1),
          (alpha 0 : R) ^ k * (alpha 1 : R) ^ ((a - b).toNat - k) := by
  have hcol := colLen_zero_coweightBaseDiagram_le_pred (![a, b] : Fin 2 → ℤ) hlam
  have hmin : minEntry (![a, b] : Fin 2 → ℤ) = b := rfl
  have hr0 : (coweightBaseDiagram (![a, b] : Fin 2 → ℤ) hlam).rowLen 0 = (a - b).toNat := by
    simpa [hmin] using rowLen_coweightBaseDiagram (![a, b] : Fin 2 → ℤ) hlam 0
  rw [laurentSchur_def, diagramSchurPoly_fin_two_singleRow hcol hr0, Fin.prod_univ_two, hmin]
  simp [map_sum]

/-- Non-effective dominant witness $\lambda = (2, -1)$ on $\mathrm{GL}_2$. -/
theorem isDominantCoweight_two_neg_one : IsDominantCoweight (![2, -1] : Fin 2 → ℤ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- Effective dominant witness $\lambda = (2, 1)$ on $\mathrm{GL}_2$. -/
private theorem witness_isDominantCoweight_gl2_eff :
    IsDominantCoweight (![2, 1] : Fin 2 → ℤ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- Effectiveness witness $\lambda = (2, 1)$ on $\mathrm{GL}_2$. -/
private theorem witness_isEffectiveCoweight_gl2 :
    IsEffectiveCoweight (![2, 1] : Fin 2 → ℤ) := by
  intro i; fin_cases i <;> simp

/-- Staircase effective dominant witness $\lambda = (2, 1, 0)$ on $\mathrm{GL}_3$. -/
private theorem witness_isDominantCoweight_gl3_stair :
    IsDominantCoweight (![2, 1, 0] : Fin 3 → ℤ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- Staircase effectiveness witness $\lambda = (2, 1, 0)$ on $\mathrm{GL}_3$. -/
private theorem witness_isEffectiveCoweight_gl3_stair :
    IsEffectiveCoweight (![2, 1, 0] : Fin 3 → ℤ) := by
  intro i; fin_cases i <;> simp

/-- Self-contragredient adjoint dominant witness $\theta = (1, 0, -1)$ on $\mathrm{GL}_3$. -/
theorem isDominantCoweight_one_zero_neg_one :
    IsDominantCoweight (![1, 0, -1] : Fin 3 → ℤ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- Factored Laurent–Schur evaluation of $\lambda = (2, -1)$ on $\mathrm{GL}_2$. -/
theorem laurentSchur_gl2_two_neg_one {R : Type*} [CommRing R] (alpha : Fin 2 → Rˣ) :
    laurentSchur alpha (![2, -1] : Fin 2 → ℤ) isDominantCoweight_two_neg_one =
      (((alpha 0 * alpha 1)⁻¹ : Rˣ) : R) *
        ((alpha 0 : R) ^ 3 + (alpha 0 : R) ^ 2 * (alpha 1 : R) +
          (alpha 0 : R) * (alpha 1 : R) ^ 2 + (alpha 1 : R) ^ 3) := by
  rw [laurentSchur_fin_two alpha isDominantCoweight_two_neg_one]
  have htoNat : ((2 : ℤ) - (-1)).toNat = 3 := rfl
  rw [htoNat, zpow_neg_one]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- Expanded sum $\alpha_0^2\alpha_1^{-1} + \alpha_0 + \alpha_1 + \alpha_0^{-1}\alpha_1^2$. -/
theorem laurentSchur_gl2_two_neg_one_expanded {R : Type*} [CommRing R] (alpha : Fin 2 → Rˣ) :
    laurentSchur alpha (![2, -1] : Fin 2 → ℤ) isDominantCoweight_two_neg_one =
      (alpha 0 : R) ^ 2 * (((alpha 1)⁻¹ : Rˣ) : R) + (alpha 0 : R) + (alpha 1 : R) +
        (((alpha 0)⁻¹ : Rˣ) : R) * (alpha 1 : R) ^ 2 := by
  rw [laurentSchur_gl2_two_neg_one, mul_inv_rev, Units.val_mul]
  set a0 : R := (alpha 0 : R)
  set a1 : R := (alpha 1 : R)
  set b0 : R := (((alpha 0)⁻¹ : Rˣ) : R)
  set b1 : R := (((alpha 1)⁻¹ : Rˣ) : R)
  have h0 : b0 * a0 = 1 := by simp [a0, b0, ← Units.val_mul]
  have h1 : b1 * a1 = 1 := by simp [a1, b1, ← Units.val_mul]
  calc (b1 * b0) * (a0 ^ 3 + a0 ^ 2 * a1 + a0 * a1 ^ 2 + a1 ^ 3)
      = (b0 * a0) * (a0 ^ 2 * b1) + (b0 * a0) * (b1 * a1) * (a0 + a1) +
          (b1 * a1) * (b0 * a1 ^ 2) := by ring
    _ = a0 ^ 2 * b1 + a0 + a1 + b0 * a1 ^ 2 := by
        rw [h0, h1]
        ring

/-- Explicit rank-$3$ Laurent–Schur evaluation on the adjoint coweight $\theta = (1, 0, -1)$:
$(\alpha_0 + \alpha_1 + \alpha_2)(\alpha_0^{-1} + \alpha_1^{-1} + \alpha_2^{-1}) - 1$. -/
theorem laurentSchur_gl3_adjoint {R : Type*} [CommRing R] (alpha : Fin 3 → Rˣ) :
    laurentSchur alpha (![1, 0, -1] : Fin 3 → ℤ) isDominantCoweight_one_zero_neg_one =
      ((alpha 0 : R) + (alpha 1 : R) + (alpha 2 : R)) *
        ((((alpha 0)⁻¹ : Rˣ) : R) + (((alpha 1)⁻¹ : Rˣ) : R) + (((alpha 2)⁻¹ : Rˣ) : R)) - 1 := by
  set μ := coweightBaseDiagram (![1, 0, -1] : Fin 3 → ℤ) isDominantCoweight_one_zero_neg_one
  have hmin : minEntry (![1, 0, -1] : Fin 3 → ℤ) = -1 := rfl
  have hpoly_int : TauCeti.diagramSchurPoly 3 ℤ μ =
      ((X 0 : MvPolynomial (Fin 3) ℤ) + X 1 + X 2) * (X 0 * X 1 + X 0 * X 2 + X 1 * X 2) -
        X 0 * X 1 * X 2 := by
    have hμ3 := colLen_zero_coweightBaseDiagram_le _ isDominantCoweight_one_zero_neg_one
    refine mul_right_cancel₀
      (TauCeti.alternant_ne_zero_of_injective (TauCeti.injective_staircase 3)) ?_
    rw [TauCeti.diagramSchurPoly_mul_alternant 3 μ hμ3, TauCeti.alternant_def,
      TauCeti.alternant_def, Matrix.det_fin_three, Matrix.det_fin_three]
    have hr0 : μ.rowLen 0 = 2 := by
      simpa [hmin] using rowLen_coweightBaseDiagram _ isDominantCoweight_one_zero_neg_one 0
    have hr1 : μ.rowLen 1 = 1 := by
      simpa [hmin] using rowLen_coweightBaseDiagram _ isDominantCoweight_one_zero_neg_one 1
    have hr2 : μ.rowLen 2 = 0 := by
      simpa [hmin] using rowLen_coweightBaseDiagram _ isDominantCoweight_one_zero_neg_one 2
    have hb0 : μ.betaNumber 3 0 = 4 := by simp [YoungDiagram.betaNumber_def, hr0]
    have hb1 : μ.betaNumber 3 1 = 2 := by simp [YoungDiagram.betaNumber_def, hr1]
    have hb2 : μ.betaNumber 3 2 = 0 := by simp [YoungDiagram.betaNumber_def, hr2]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, hb0, hb1, hb2]
    ring
  have hpoly_R : TauCeti.diagramSchurPoly 3 R μ =
      ((X 0 : MvPolynomial (Fin 3) R) + X 1 + X 2) * (X 0 * X 1 + X 0 * X 2 + X 1 * X 2) -
        X 0 * X 1 * X 2 := by
    rw [← TauCeti.map_diagramSchurPoly (Int.castRingHom R), hpoly_int]
    simp
  rw [laurentSchur_def]
  change (((∏ i : Fin 3, alpha i) ^ minEntry (![1, 0, -1] : Fin 3 → ℤ) : Rˣ) : R) *
    MvPolynomial.eval (fun i ↦ (alpha i : R)) (TauCeti.diagramSchurPoly 3 R μ) = _
  rw [hmin, hpoly_R, Fin.prod_univ_three, zpow_neg_one]
  simp only [map_sub, map_mul, map_add, eval_X, mul_inv_rev, Units.val_mul]
  set a0 : R := (alpha 0 : R)
  set a1 : R := (alpha 1 : R)
  set a2 : R := (alpha 2 : R)
  set b0 : R := (((alpha 0)⁻¹ : Rˣ) : R)
  set b1 : R := (((alpha 1)⁻¹ : Rˣ) : R)
  set b2 : R := (((alpha 2)⁻¹ : Rˣ) : R)
  have h0 : b0 * a0 = 1 := by simp [a0, b0, ← Units.val_mul]
  have h1 : b1 * a1 = 1 := by simp [a1, b1, ← Units.val_mul]
  have h2 : b2 * a2 = 1 := by simp [a2, b2, ← Units.val_mul]
  calc (b2 * (b1 * b0)) * ((a0 + a1 + a2) * (a0 * a1 + a0 * a2 + a1 * a2) - a0 * a1 * a2)
      = (a0 + a1 + a2) * ((b0 * a0) * (b1 * a1) * b2 + (b0 * a0) * (b2 * a2) * b1 +
          (b1 * a1) * (b2 * a2) * b0) - (b0 * a0) * (b1 * a1) * (b2 * a2) := by ring
    _ = (a0 + a1 + a2) * (b0 + b1 + b2) - 1 := by
        rw [h0, h1, h2]
        ring

end LowRankEvaluations

/-! ### 7. Hypothesis-Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- Sharpness (a1): the coweight $(0, 1) \in \mathbb{Z}^2$ is NOT dominant. -/
theorem not_isDominantCoweight_zero_one : ¬IsDominantCoweight (![0, 1] : Fin 2 → ℤ) := fun h ↦ by
  have h01 := h (show (0 : Fin 2) ≤ 1 by simp)
  simp at h01

/-- Sharpness (a2): `dominantSchurOrZero` vanishes on the non-dominant coweight $(0, 1)$. -/
theorem dominantSchurOrZero_zero_one_eq_zero {R : Type*} [CommRing R] (alpha : Fin 2 → Rˣ) :
    dominantSchurOrZero alpha (![0, 1] : Fin 2 → ℤ) = 0 :=
  dominantSchurOrZero_of_not_dominant alpha not_isDominantCoweight_zero_one

/-- Sharpness (a3): without dominance, $\langle 2\rho, (0, 1) \rangle = -1 < 0$. -/
theorem weylTwoRhoExponent_zero_one_lt_zero :
    weylTwoRhoExponent (![0, 1] : Fin 2 → ℤ) = -1 ∧
      weylTwoRhoExponent (![0, 1] : Fin 2 → ℤ) < 0 := by
  have hval : weylTwoRhoExponent (![0, 1] : Fin 2 → ℤ) = -1 := by
    rw [weylTwoRhoExponent_fin_two]
    omega
  exact ⟨hval, by omega⟩

/-- Single-column Young diagram $C_h$ of height $h \in \mathbb{N}$. -/
@[expose] def tallColumnDiagram (h : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun _ : Fin h ↦ 1) (fun _ _ _ ↦ le_rfl)

@[simp] theorem colLen_zero_tallColumnDiagram (h : ℕ) : (tallColumnDiagram h).colLen 0 = h := by
  have hle : (tallColumnDiagram h).colLen 0 ≤ h := YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  have hge : h ≤ (tallColumnDiagram h).colLen 0 := by
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · exact Nat.zero_le _
    · have hmem : ((h - 1, 0) : ℕ × ℕ) ∈ tallColumnDiagram h := by
        rw [YoungDiagram.mem_iff_lt_rowLen]
        have hr := YoungDiagram.rowLen_ofRowLensFin (fun _ : Fin h ↦ 1) (fun _ _ _ ↦ le_rfl)
          ⟨h - 1, Nat.sub_lt hh Nat.one_pos⟩
        simpa [tallColumnDiagram] using hr.symm ▸ Nat.one_pos
      have hlt := YoungDiagram.mem_iff_lt_colLen.mp hmem
      omega
  omega

/-- Sharpness (b1): $C_{n+1}$ has `colLen 0 = n + 1` and zero Schur polynomial in $n$ vars. -/
theorem diagramSchurPoly_tallColumnDiagram_eq_zero (n : ℕ) (R : Type*) [CommSemiring R] :
    TauCeti.diagramSchurPoly n R (tallColumnDiagram (n + 1)) = 0 := by
  apply TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen
  rw [colLen_zero_tallColumnDiagram]
  exact Nat.lt_succ_self n

/-- Sharpness (b2): $\nu.\mathrm{colLen}_0 > n$ breaks the full-column shift over $\mathbb{Z}$. -/
theorem tallColumnDiagram_fullColumn_shift_counterexample (n : ℕ) :
    (∀ j < n, (tallColumnDiagram (n + 1)).rowLen j = (⊥ : YoungDiagram).rowLen j + 1) ∧
      TauCeti.diagramSchurPoly n ℤ (tallColumnDiagram (n + 1)) ≠
        (∏ i : Fin n, (X i : MvPolynomial (Fin n) ℤ)) ^ 1 *
          TauCeti.diagramSchurPoly n ℤ (⊥ : YoungDiagram) := by
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · simpa [tallColumnDiagram] using YoungDiagram.rowLen_ofRowLensFin (fun _ : Fin (n + 1) ↦ 1)
      (fun _ _ _ ↦ le_rfl) ⟨j, Nat.lt_succ_of_lt hj⟩
  · rw [diagramSchurPoly_tallColumnDiagram_eq_zero, TauCeti.diagramSchurPoly_bot, pow_one, mul_one]
    intro hcontra
    have heval := congrArg (MvPolynomial.eval (fun _ : Fin n ↦ (1 : ℤ))) hcontra
    simp at heval

/-- Dominant witness $(1, 1) \in \mathbb{Z}^2$ on $\mathrm{GL}_2$. -/
theorem isDominantCoweight_one_one : IsDominantCoweight (![1, 1] : Fin 2 → ℤ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- Sharpness (c): non-unit parameter $\beta = (0, 1)$ breaks central shift at $c = -1$. -/
theorem nonUnit_satake_central_shift_counterexample :
    (∀ (R : Type*) [CommRing R] [Nontrivial R] (z : R),
      z * (∏ i : Fin 2, (![(0 : R), 1] : Fin 2 → R) i) ≠ 1) ∧
    (((∏ i : Fin 2, (![(0 : ℚ), 1] : Fin 2 → ℚ) i) ^ (-1 : ℤ)) *
        MvPolynomial.eval (![(0 : ℚ), 1] : Fin 2 → ℚ)
          (TauCeti.diagramSchurPoly 2 ℚ
            (effectiveDiagram (![1, 1] : Fin 2 → ℤ) isDominantCoweight_one_one)) ≠
      MvPolynomial.eval (![(0 : ℚ), 1] : Fin 2 → ℚ)
        (TauCeti.diagramSchurPoly 2 ℚ
          (effectiveDiagram (shiftCoweight (-1) (![1, 1] : Fin 2 → ℤ))
            (isDominantCoweight_one_one.shift (-1))))) := by
  refine ⟨fun R _ _ z ↦ ?_, ?_⟩
  · rw [Fin.prod_univ_two]
    simp
  · have hshift0 : effectiveDiagram (shiftCoweight (-1) (![1, 1] : Fin 2 → ℤ))
        (isDominantCoweight_one_one.shift (-1)) = ⊥ := by
      refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
      by_cases hi : i < 2
      · have hr := rowLen_effectiveDiagram (shiftCoweight (-1) (![1, 1] : Fin 2 → ℤ))
          (isDominantCoweight_one_one.shift (-1)) ⟨i, hi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi0 | rfl
        · have hi0' : i = 0 := Nat.lt_one_iff.mp hi0
          subst hi0'
          simpa [shiftCoweight] using hr
        · simpa [shiftCoweight] using hr
      · simpa using rowLen_effectiveDiagram_eq_zero_of_le _ _ (Nat.le_of_not_lt hi)
    rw [hshift0, TauCeti.diagramSchurPoly_bot, Fin.prod_univ_two]
    simp

end SharpnessCounterexamples

end PaperLib.Automorphic.DominantCoweightSchur
