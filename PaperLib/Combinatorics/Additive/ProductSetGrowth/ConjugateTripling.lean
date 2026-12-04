module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.Additive.ProductSetGrowth.MinimalGrowth
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Abelian Conjugate-Tripling and Alternating Product-Set Bounds

This module develops explicit non-abelian Plünnecke–Ruzsa–Tao product-set inequalities via
Petridis's minimal-growth method, proved under standard Lean axioms:

1. **Right-handed Ruzsa covering and symmetric non-abelian Ruzsa triangle**:
   `PaperLib.Finset.exists_subset_card_le_and_subset_inv_mul_mul` (`B ⊆ A⁻¹ * A * S` with
   `S ⊆ B` and `#S ≤ K` from `#(A * B) ≤ K * #A`) and
   `PaperLib.Finset.card_mul_card_mul_le_card_mul_inv_mul_card_mul`
   (`#X * #(Y * Z) ≤ #(Y * X⁻¹) * #(X * Z)`).
2. **Alternating four-fold product bounds**:
   `PaperLib.Finset.card_mul_inv_mul_mul_inv_le` (`#(B * A⁻¹ * A * B⁻¹) ≤ α ^ 6 * #B` from
   `#(B * B) ≤ α * #B` and `#(B * A * B) ≤ α ^ 2 * #B`), the general asymmetric bound
   `PaperLib.Finset.card_mul_inv_mul_inv_le_of_forall_card_mul_mul_le_inv_mul`
   (`#(S * S⁻¹ * S * S⁻¹) ≤ α ^ 4 * (#S / #B) ^ 2 * #(S⁻¹ * S)`), and the symmetric/abelian
   bound `PaperLib.Finset.card_mul_inv_mul_inv_le_of_card_inv_mul_le` when
   `#(S⁻¹ * S) ≤ #(S * S⁻¹)`.
3. **Petridis–Tao conjugate-tripling, higher powers, and `2 h` alternating powers**:
   `PaperLib.Finset.card_mul_mul_self_le_of_forall_conj` (`#(B * B * B) ≤ α ^ 7 * β * #B`),
   `PaperLib.Finset.card_pow_le_of_forall_conj`
   (`#(B ^ h) ≤ α ^ (8 * h - 17) * β ^ (h - 2) * #B` for `2 < h`),
   `PaperLib.Finset.card_pow_le_pow_nine_mul_of_forall_conj` (explicit `c = 9` Tao bound
   `#(B ^ h) ≤ α ^ (9 * h) * #B`), and Ruzsa's sharpened `2 h` alternating-product bound
   `PaperLib.Finset.card_mul_alternating_pow_mul_inv_le_of_small_tripling`
   (`#(B * B ^ ε₀ * ... * B ^ ε_{h-1} * B⁻¹) ≤ K ^ (2 * h) * #B` for `1 ≤ h`).

## Main results

* `PaperLib.Finset.exists_subset_card_le_and_subset_inv_mul_mul`,
  `PaperLib.Finset.card_mul_card_mul_le_card_mul_inv_mul_card_mul`: right-handed Ruzsa covering
  and symmetric non-abelian Ruzsa triangle inequality.
* `PaperLib.Finset.card_mul_mul_inv_le`, `PaperLib.Finset.card_mul_inv_mul_mul_inv_le`,
  `PaperLib.Finset.card_mul_inv_mul_inv_le_of_forall_card_mul_mul_le_inv_mul`,
  `PaperLib.Finset.card_mul_inv_mul_inv_le_of_card_inv_mul_le`: symmetric and asymmetric
  four-fold alternating product bounds.
* `PaperLib.Finset.card_mul_subset_mul_le_of_forall_conj`,
  `PaperLib.Finset.card_mul_mul_self_le_of_forall_conj`,
  `PaperLib.Finset.card_pow_three_le_of_forall_conj`,
  `PaperLib.Finset.card_pow_succ_le_of_forall_conj`,
  `PaperLib.Finset.card_pow_le_of_forall_conj`,
  `PaperLib.Finset.card_pow_le_pow_nine_mul_of_forall_conj`: Petridis–Tao non-abelian tripling
  and power estimates.
* `PaperLib.Finset.card_mul_alternating_pow_mul_inv_le_of_small_tripling`,
  `PaperLib.Finset.card_mul_alternating_pow_mul_inv_le_of_forall_conj`: sharpened `2 h`
  alternating-power estimates bounded by `B` and `B⁻¹`.

## References

* T. Tao, *Product set estimates for non-commutative groups*, Combinatorica, 2008,
  doi:10.1007/s00493-008-2271-7.
* E. Breuillard, B. Green, and T. Tao, *The structure of approximate groups*,
  Publications Mathématiques de l'IHÉS, 2012, doi:10.1007/s10240-012-0043-9.
* H. Helfgott, *Growth and generation in SL₂(ℤ/pℤ)*, Annals of Mathematics, 2008,
  doi:10.4007/annals.2008.167.601.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006,
  doi:10.1017/cbo9780511755149.
-/

public section

open Finset
open List hiding tail
open scoped BigOperators Pointwise

namespace PaperLib

namespace Finset

/-! ### 1. Right-Handed Ruzsa Covering and Symmetric Ruzsa Triangle -/

section CoveringAndTriangle

variable {G : Type*} [Group G] [DecidableEq G]

/-- **Right-handed Ruzsa covering lemma**: if `A` is nonempty and `#(A * B) ≤ K * #A`, then there
exists a subset `S ⊆ B` with `#S ≤ K` such that `B ⊆ A⁻¹ * A * S`. -/
@[to_additive
  /-- **Right-handed Ruzsa additive covering lemma**: if `A` is nonempty and `#(A + B) ≤ K * #A`,
  then there exists a subset `S ⊆ B` with `#S ≤ K` such that `B ⊆ -A + A + S`. -/]
theorem exists_subset_card_le_and_subset_inv_mul_mul {A B : Finset G} {K : ℝ}
    (hA : A.Nonempty) (hAB : (#(A * B) : ℝ) ≤ K * (#A : ℝ)) :
    ∃ S ⊆ B, (#S : ℝ) ≤ K ∧ B ⊆ A⁻¹ * A * S := by
  have hBA_inv : (#(B⁻¹ * A⁻¹) : ℝ) ≤ K * (#(A⁻¹) : ℝ) := by
    rw [← mul_inv_rev, card_inv, card_inv]
    exact hAB
  obtain ⟨F, hFB, hFK, hcov⟩ := ruzsa_covering_mul hA.inv hBA_inv
  refine ⟨F⁻¹, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨f, hf, rfl⟩ := mem_inv.mp hs
    obtain ⟨b, hb, hbf⟩ := mem_inv.mp (hFB hf)
    have hfb : f⁻¹ = b := by
      rw [← hbf, inv_inv]
    rwa [hfb]
  · rw [card_inv]
    exact hFK
  · intro b hb
    have hbinv : b⁻¹ ∈ F * (A⁻¹ / A⁻¹) := hcov (mem_inv.mpr ⟨b, hb, rfl⟩)
    obtain ⟨f, hf, q, hq, hfq⟩ := mem_mul.mp hbinv
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_div.mp hq
    obtain ⟨a₁, ha₁, rfl⟩ := mem_inv.mp hu
    have hfS : f⁻¹ ∈ F⁻¹ := mem_inv.mpr ⟨f, hf, rfl⟩
    have hbeq : b = v * a₁ * f⁻¹ := by
      have h1 : (f * (a₁⁻¹ / v))⁻¹ = (b⁻¹)⁻¹ := congrArg Inv.inv hfq
      rw [inv_inv] at h1
      rw [← h1, mul_inv_rev, inv_div, div_inv_eq_mul]
    rw [hbeq]
    exact mul_mem_mul (mul_mem_mul hv ha₁) hfS

/-- **Symmetric non-abelian Ruzsa triangle inequality**: `#X * #(Y * Z) ≤ #(Y * X⁻¹) * #(X * Z)`
for any finite subsets `X, Y, Z ⊆ G`. -/
@[to_additive
  /-- **Symmetric Ruzsa triangle inequality**: `#X * #(Y + Z) ≤ #(Y + -X) * #(X + Z)` for any
  finite subsets `X, Y, Z ⊆ G`. -/]
theorem card_mul_card_mul_le_card_mul_inv_mul_card_mul (X Y Z : Finset G) :
    #X * #(Y * Z) ≤ #(Y * X⁻¹) * #(X * Z) := by
  have h := ruzsa_triangle_inequality_mul_mul_invMul Y X⁻¹ Z
  rw [card_inv, ← mul_inv_rev, card_inv, mul_comm #(Y * Z) #X] at h
  exact h

end CoveringAndTriangle

/-! ### 2. Alternating Four-Fold Product Bounds -/

section UnionSubsetBound

variable {G : Type*} [Mul G] [DecidableEq G]

/-- Union bound over a middle subset `T ⊆ B`: if `S ⊆ A` and `#(A * {b} * B) ≤ β * #A` for all
`b ∈ B`, then `#(S * T * B) ≤ #T * β * #A`. -/
@[to_additive]
theorem card_mul_subset_mul_le_of_forall_conj {S A T B : Finset G} {β : ℝ}
    (hSA : S ⊆ A) (hTB : T ⊆ B)
    (hconj : ∀ b ∈ B, (#(A * {b} * B) : ℝ) ≤ β * (#A : ℝ)) :
    (#(S * T * B) : ℝ) ≤ (#T : ℝ) * β * (#A : ℝ) := by
  have hsub : S * T * B ⊆ T.biUnion fun t ↦ A * {t} * B := by
    intro w hw
    obtain ⟨st, hst, b, hb, rfl⟩ := mem_mul.mp hw
    obtain ⟨s, hs, t, ht, rfl⟩ := mem_mul.mp hst
    exact mem_biUnion.mpr ⟨t, ht,
      mul_mem_mul (mul_mem_mul (hSA hs) (Finset.mem_singleton_self t)) hb⟩
  have hbi_nat : #(S * T * B) ≤ ∑ t ∈ T, #(A * {t} * B) :=
    (card_le_card hsub).trans card_biUnion_le
  have hbi_real : (#(S * T * B) : ℝ) ≤ ∑ t ∈ T, (#(A * {t} * B) : ℝ) := by
    have hcast : ((#(S * T * B) : ℕ) : ℝ) ≤ ((∑ t ∈ T, #(A * {t} * B) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hbi_nat
    rwa [Nat.cast_sum] at hcast
  have hsum_le : ∑ t ∈ T, (#(A * {t} * B) : ℝ) ≤ ∑ _t ∈ T, β * (#A : ℝ) :=
    sum_le_sum fun t ht ↦ hconj t (hTB ht)
  have hconst : (∑ _t ∈ T, β * (#A : ℝ)) = (#T : ℝ) * β * (#A : ℝ) := by
    rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  exact hbi_real.trans (hsum_le.trans hconst.le)

end UnionSubsetBound

section FourFoldBounds

variable {G : Type*} [Group G] [DecidableEq G]

@[to_additive]
private lemma card_singleton_mul_left_eq (g : G) (S : Finset G) : #({g} * S) = #S := by
  refine (card_bij (fun s _ ↦ g * s) (fun s hs ↦ mul_mem_mul (Finset.mem_singleton_self g) hs)
    (fun _ _ _ _ h ↦ mul_left_cancel h) ?_).symm
  intro w hw
  obtain ⟨u, hu, s, hs, rfl⟩ := mem_mul.mp hw
  rw [Finset.mem_singleton.mp hu]
  exact ⟨s, hs, rfl⟩

@[to_additive]
private lemma card_singleton_mul_right_eq (S : Finset G) (g : G) : #(S * {g}) = #S := by
  refine (card_bij (fun s _ ↦ s * g) (fun s hs ↦ mul_mem_mul hs (Finset.mem_singleton_self g))
    (fun _ _ _ _ h ↦ mul_right_cancel h) ?_).symm
  intro w hw
  obtain ⟨s, hs, u, hu, rfl⟩ := mem_mul.mp hw
  rw [Finset.mem_singleton.mp hu]
  exact ⟨s, hs, rfl⟩

@[to_additive]
private lemma one_le_of_nonempty_card_mul_self_le {B : Finset G} {α : ℝ}
    (hB : B.Nonempty) (hBB : (#(B * B) : ℝ) ≤ α * (#B : ℝ)) : 1 ≤ α := by
  have ⟨b₀, hb₀⟩ := hB
  have hsub : ({b₀} : Finset G) * B ⊆ B * B :=
    mul_subset_mul (singleton_subset_iff.mpr hb₀) Subset.rfl
  have hle : (#B : ℝ) ≤ α * (#B : ℝ) := by
    calc
      (#B : ℝ) = (#(({b₀} : Finset G) * B) : ℝ) := by rw [card_singleton_mul_left_eq]
      _ ≤ (#(B * B) : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
      _ ≤ α * (#B : ℝ) := hBB
  have hB_pos : (0 : ℝ) < #B := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
  exact (le_mul_iff_one_le_left hB_pos).mp hle

@[to_additive]
private lemma one_le_of_nonempty_forall_conj {A B : Finset G} {β : ℝ}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hconj : ∀ b ∈ B, (#(A * {b} * B) : ℝ) ≤ β * (#A : ℝ)) : 1 ≤ β := by
  have ⟨b₀, hb₀⟩ := hB
  have hsub : A * {b₀ * b₀} ⊆ A * {b₀} * B := by
    intro w hw
    obtain ⟨a, ha, u, hu, rfl⟩ := mem_mul.mp hw
    rw [Finset.mem_singleton.mp hu, ← mul_assoc]
    exact mul_mem_mul (mul_mem_mul ha (Finset.mem_singleton_self b₀)) hb₀
  have hle : (#A : ℝ) ≤ β * (#A : ℝ) := by
    calc
      (#A : ℝ) = (#(A * {b₀ * b₀}) : ℝ) := by rw [card_singleton_mul_right_eq]
      _ ≤ (#(A * {b₀} * B) : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
      _ ≤ β * (#A : ℝ) := hconj b₀ hb₀
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  exact (le_mul_iff_one_le_left hA_pos).mp hle

/-- Intermediate conjugate-inverse bound: `#(B * B) ≤ α * #B` and `#(B * A * B) ≤ α ^ 2 * #B`
imply `#(B * A * B⁻¹) ≤ α ^ 3 * #B`. -/
@[to_additive]
theorem card_mul_mul_inv_le {A B : Finset G} {α : ℝ}
    (hBB : (#(B * B) : ℝ) ≤ α * (#B : ℝ)) (hBAB : (#(B * A * B) : ℝ) ≤ α ^ 2 * (#B : ℝ)) :
    (#(B * A * B⁻¹) : ℝ) ≤ α ^ 3 * (#B : ℝ) := by
  obtain rfl | hB := B.eq_empty_or_nonempty
  · simp
  · have hB_pos : (0 : ℝ) < #B := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
    have htri_nat := card_mul_card_mul_le_card_mul_inv_mul_card_mul B⁻¹ (B * A) B⁻¹
    rw [card_inv, inv_inv, ← mul_inv_rev, card_inv] at htri_nat
    have htri : (#B : ℝ) * (#(B * A * B⁻¹) : ℝ) ≤ (#(B * A * B) : ℝ) * (#(B * B) : ℝ) := by
      exact_mod_cast htri_nat
    have hmul : (#B : ℝ) * (#(B * A * B⁻¹) : ℝ) ≤ (#B : ℝ) * (α ^ 3 * (#B : ℝ)) := by
      calc
        (#B : ℝ) * (#(B * A * B⁻¹) : ℝ) ≤ (#(B * A * B) : ℝ) * (#(B * B) : ℝ) := htri
        _ ≤ (α ^ 2 * (#B : ℝ)) * (α * (#B : ℝ)) :=
            mul_le_mul hBAB hBB (Nat.cast_nonneg _)
              (mul_nonneg (sq_nonneg α) (Nat.cast_nonneg _))
        _ = (#B : ℝ) * (α ^ 3 * (#B : ℝ)) := by ring
    exact le_of_mul_le_mul_left hmul hB_pos

/-- **Symmetric four-fold alternating bound**: if `#(B * B) ≤ α * #B` and
`#(B * A * B) ≤ α ^ 2 * #B`, then `#(B * A⁻¹ * A * B⁻¹) ≤ α ^ 6 * #B`. -/
@[to_additive
  /-- **Symmetric four-fold alternating sum-difference bound**: if `#(B + B) ≤ α * #B` and
  `#(B + A + B) ≤ α ^ 2 * #B`, then `#(B + -A + A + -B) ≤ α ^ 6 * #B`. -/]
theorem card_mul_inv_mul_mul_inv_le {A B : Finset G} {α : ℝ}
    (hBB : (#(B * B) : ℝ) ≤ α * (#B : ℝ)) (hBAB : (#(B * A * B) : ℝ) ≤ α ^ 2 * (#B : ℝ)) :
    (#(B * A⁻¹ * A * B⁻¹) : ℝ) ≤ α ^ 6 * (#B : ℝ) := by
  obtain rfl | hB := B.eq_empty_or_nonempty
  · simp
  · have hB_pos : (0 : ℝ) < #B := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
    have hα_ge : 1 ≤ α := one_le_of_nonempty_card_mul_self_le hB hBB
    have hBAB_inv : (#(B * A * B⁻¹) : ℝ) ≤ α ^ 3 * (#B : ℝ) := card_mul_mul_inv_le hBB hBAB
    have hBAinvBinv_eq : #(B * A⁻¹ * B⁻¹) = #(B * A * B⁻¹) := by
      have hinv : (B * A⁻¹ * B⁻¹)⁻¹ = B * A * B⁻¹ := by
        simp [mul_inv_rev, mul_assoc]
      rw [← card_inv (B * A⁻¹ * B⁻¹), hinv]
    have htri_nat := card_mul_card_mul_le_card_mul_inv_mul_card_mul B (B * A⁻¹) (A * B⁻¹)
    have hassoc1 : (B * A⁻¹) * (A * B⁻¹) = B * A⁻¹ * A * B⁻¹ := by simp [mul_assoc]
    have hassoc2 : B * (A * B⁻¹) = B * A * B⁻¹ := by simp [mul_assoc]
    rw [hassoc1, hassoc2, hBAinvBinv_eq] at htri_nat
    have htri : (#B : ℝ) * (#(B * A⁻¹ * A * B⁻¹) : ℝ) ≤
        (#(B * A * B⁻¹) : ℝ) * (#(B * A * B⁻¹) : ℝ) := by
      exact_mod_cast htri_nat
    have hmul : (#B : ℝ) * (#(B * A⁻¹ * A * B⁻¹) : ℝ) ≤ (#B : ℝ) * (α ^ 6 * (#B : ℝ)) := by
      calc
        (#B : ℝ) * (#(B * A⁻¹ * A * B⁻¹) : ℝ)
          ≤ (#(B * A * B⁻¹) : ℝ) * (#(B * A * B⁻¹) : ℝ) := htri
        _ ≤ (α ^ 3 * (#B : ℝ)) * (α ^ 3 * (#B : ℝ)) :=
            mul_le_mul hBAB_inv hBAB_inv (Nat.cast_nonneg _)
              (mul_nonneg (pow_nonneg (by linarith) 3) (Nat.cast_nonneg _))
        _ = (#B : ℝ) * (α ^ 6 * (#B : ℝ)) := by ring
    exact le_of_mul_le_mul_left hmul hB_pos

/-- **General non-abelian asymmetric four-fold alternating bound**: if `B` is nonempty and
`#(C * S * B) ≤ α * #(C * S)` for all finite `C`, then
`#(S * S⁻¹ * S * S⁻¹) ≤ α ^ 4 * (#S / #B) ^ 2 * #(S⁻¹ * S)` and
`#(S * S⁻¹) ≤ α ^ 2 * (#S / #B) * #S`. -/
@[to_additive]
theorem card_mul_inv_mul_inv_le_of_forall_card_mul_mul_le_inv_mul {S B : Finset G} {α : ℝ}
    (hB : B.Nonempty) (hCSB : ∀ C : Finset G, (#(C * S * B) : ℝ) ≤ α * (#(C * S) : ℝ)) :
    (#(S * S⁻¹ * S * S⁻¹) : ℝ) ≤ α ^ 4 * ((#S : ℝ) / (#B : ℝ)) ^ 2 * (#(S⁻¹ * S) : ℝ) ∧
      (#(S * S⁻¹) : ℝ) ≤ α ^ 2 * ((#S : ℝ) / (#B : ℝ)) * (#S : ℝ) := by
  have hB_pos : (0 : ℝ) < #B := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
  obtain rfl | hS := S.eq_empty_or_nonempty
  · simp
  · have hSB : (#(S * B) : ℝ) ≤ α * (#S : ℝ) := by
      simpa using hCSB 1
    have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
    have hα_nonneg : 0 ≤ α :=
      nonneg_of_mul_nonneg_left (le_trans (Nat.cast_nonneg _) hSB) hS_pos
    have hBinvSinv : #(B⁻¹ * S⁻¹) = #(S * B) := by
      rw [← mul_inv_rev, card_inv]
    have h1_nat := card_mul_card_mul_le_card_mul_inv_mul_card_mul B⁻¹ S S⁻¹
    rw [card_inv, inv_inv, hBinvSinv] at h1_nat
    have h1 : (#B : ℝ) * (#(S * S⁻¹) : ℝ) ≤ α ^ 2 * (#S : ℝ) ^ 2 := by
      calc
        (#B : ℝ) * (#(S * S⁻¹) : ℝ) ≤ (#(S * B) : ℝ) * (#(S * B) : ℝ) := by
          exact_mod_cast h1_nat
        _ ≤ (α * (#S : ℝ)) * (α * (#S : ℝ)) :=
            mul_le_mul hSB hSB (Nat.cast_nonneg _) (mul_nonneg hα_nonneg (Nat.cast_nonneg _))
        _ = α ^ 2 * (#S : ℝ) ^ 2 := by ring
    have hSSinv_div : (#(S * S⁻¹) : ℝ) ≤ α ^ 2 * ((#S : ℝ) / (#B : ℝ)) * (#S : ℝ) := by
      have hdiv := (le_div_iff₀' hB_pos).mpr h1
      calc
        (#(S * S⁻¹) : ℝ) ≤ (α ^ 2 * (#S : ℝ) ^ 2) / (#B : ℝ) := hdiv
        _ = α ^ 2 * ((#S : ℝ) / (#B : ℝ)) * (#S : ℝ) := by ring
    have h2_nat := card_mul_card_mul_le_card_mul_inv_mul_card_mul B⁻¹ S (S⁻¹ * S)
    have hinv3 : #(B⁻¹ * (S⁻¹ * S)) = #(S⁻¹ * S * B) := by
      have heq : (S⁻¹ * S * B)⁻¹ = B⁻¹ * (S⁻¹ * S) := by
        simp [mul_inv_rev]
      rw [← card_inv (S⁻¹ * S * B), heq]
    have hassoc3 : S * (S⁻¹ * S) = S * S⁻¹ * S := by simp [mul_assoc]
    rw [card_inv, inv_inv, hinv3, hassoc3] at h2_nat
    have h2 : (#B : ℝ) * (#(S * S⁻¹ * S) : ℝ) ≤ α ^ 2 * (#S : ℝ) * (#(S⁻¹ * S) : ℝ) := by
      calc
        (#B : ℝ) * (#(S * S⁻¹ * S) : ℝ) ≤ (#(S * B) : ℝ) * (#(S⁻¹ * S * B) : ℝ) := by
          exact_mod_cast h2_nat
        _ ≤ (α * (#S : ℝ)) * (α * (#(S⁻¹ * S) : ℝ)) :=
            mul_le_mul hSB (hCSB S⁻¹) (Nat.cast_nonneg _)
              (mul_nonneg hα_nonneg (Nat.cast_nonneg _))
        _ = α ^ 2 * (#S : ℝ) * (#(S⁻¹ * S) : ℝ) := by ring
    have h3_nat := card_mul_card_mul_le_card_mul_inv_mul_card_mul B⁻¹ (S * S⁻¹ * S) S⁻¹
    rw [card_inv, inv_inv, hBinvSinv] at h3_nat
    have h3 : (#B : ℝ) * (#(S * S⁻¹ * S * S⁻¹) : ℝ) ≤
        α ^ 2 * (#S : ℝ) * (#(S * S⁻¹ * S) : ℝ) := by
      calc
        (#B : ℝ) * (#(S * S⁻¹ * S * S⁻¹) : ℝ)
          ≤ (#((S * S⁻¹) * S * B) : ℝ) * (#(S * B) : ℝ) := by
          simpa [mul_assoc] using (show (#B : ℝ) * (#(S * S⁻¹ * S * S⁻¹) : ℝ) ≤
            (#(S * S⁻¹ * S * B) : ℝ) * (#(S * B) : ℝ) by exact_mod_cast h3_nat)
        _ ≤ (α * (#(S * S⁻¹ * S) : ℝ)) * (α * (#S : ℝ)) := by
            have hCSB3 : (#((S * S⁻¹) * S * B) : ℝ) ≤ α * (#(S * S⁻¹ * S) : ℝ) := by
              simpa [mul_assoc] using hCSB (S * S⁻¹)
            exact mul_le_mul hCSB3 hSB (Nat.cast_nonneg _)
              (mul_nonneg hα_nonneg (Nat.cast_nonneg _))
        _ = α ^ 2 * (#S : ℝ) * (#(S * S⁻¹ * S) : ℝ) := by ring
    have hcomb : (#B : ℝ) ^ 2 * (#(S * S⁻¹ * S * S⁻¹) : ℝ) ≤
        α ^ 4 * (#S : ℝ) ^ 2 * (#(S⁻¹ * S) : ℝ) := by
      calc
        (#B : ℝ) ^ 2 * (#(S * S⁻¹ * S * S⁻¹) : ℝ)
          = (#B : ℝ) * ((#B : ℝ) * (#(S * S⁻¹ * S * S⁻¹) : ℝ)) := by ring
        _ ≤ (#B : ℝ) * (α ^ 2 * (#S : ℝ) * (#(S * S⁻¹ * S) : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 hB_pos.le
        _ = α ^ 2 * (#S : ℝ) * ((#B : ℝ) * (#(S * S⁻¹ * S) : ℝ)) := by ring
        _ ≤ α ^ 2 * (#S : ℝ) * (α ^ 2 * (#S : ℝ) * (#(S⁻¹ * S) : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg α) (Nat.cast_nonneg _))
        _ = α ^ 4 * (#S : ℝ) ^ 2 * (#(S⁻¹ * S) : ℝ) := by ring
    refine ⟨?_, hSSinv_div⟩
    have hdiv := (le_div_iff₀' (pow_pos hB_pos 2)).mpr hcomb
    calc
      (#(S * S⁻¹ * S * S⁻¹) : ℝ)
        ≤ (α ^ 4 * (#S : ℝ) ^ 2 * (#(S⁻¹ * S) : ℝ)) / (#B : ℝ) ^ 2 := hdiv
      _ = α ^ 4 * ((#S : ℝ) / (#B : ℝ)) ^ 2 * (#(S⁻¹ * S) : ℝ) := by ring

/-- **Repaired asymmetric four-fold alternating bound**: whenever `B` is nonempty,
`#(C * S * B) ≤ α * #(C * S)` for all finite `C`, and `#(S⁻¹ * S) ≤ #(S * S⁻¹)` (which holds
automatically when `G` is commutative or `S⁻¹ = S`), one has
`#(S * S⁻¹ * S * S⁻¹) ≤ α ^ 6 * (#S / #B) ^ 3 * #S`. -/
@[to_additive]
theorem card_mul_inv_mul_inv_le_of_card_inv_mul_le {S B : Finset G} {α : ℝ}
    (hB : B.Nonempty) (hCSB : ∀ C : Finset G, (#(C * S * B) : ℝ) ≤ α * (#(C * S) : ℝ))
    (hsym : #(S⁻¹ * S) ≤ #(S * S⁻¹)) :
    (#(S * S⁻¹ * S * S⁻¹) : ℝ) ≤ α ^ 6 * ((#S : ℝ) / (#B : ℝ)) ^ 3 * (#S : ℝ) := by
  obtain ⟨h4, h2⟩ := card_mul_inv_mul_inv_le_of_forall_card_mul_mul_le_inv_mul hB hCSB
  have hcoef_nonneg : 0 ≤ α ^ 4 * ((#S : ℝ) / (#B : ℝ)) ^ 2 := by positivity
  calc
    (#(S * S⁻¹ * S * S⁻¹) : ℝ)
      ≤ α ^ 4 * ((#S : ℝ) / (#B : ℝ)) ^ 2 * (#(S⁻¹ * S) : ℝ) := h4
    _ ≤ α ^ 4 * ((#S : ℝ) / (#B : ℝ)) ^ 2 * (#(S * S⁻¹) : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsym) hcoef_nonneg
    _ ≤ α ^ 4 * ((#S : ℝ) / (#B : ℝ)) ^ 2 * (α ^ 2 * ((#S : ℝ) / (#B : ℝ)) * (#S : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 hcoef_nonneg
    _ = α ^ 6 * ((#S : ℝ) / (#B : ℝ)) ^ 3 * (#S : ℝ) := by ring

/-! ### 3. Petridis–Tao Non-Abelian Tripling, Higher Powers, and `2 h` Alternating Powers -/

/-- **Petridis's non-abelian tripling theorem**: if `#(B * B) ≤ α * #B` and
`#(B * {b} * B) ≤ β * #B` for all `b ∈ B`, then `#(B * B * B) ≤ α ^ 7 * β * #B`. -/
@[to_additive
  /-- **Petridis's tripling sumset theorem**: if `#(B + B) ≤ α * #B` and
  `#(B + {b} + B) ≤ β * #B` for all `b ∈ B`, then `#(B + B + B) ≤ α ^ 7 * β * #B`. -/]
theorem card_mul_mul_self_le_of_forall_conj {B : Finset G} {α β : ℝ}
    (hBB : (#(B * B) : ℝ) ≤ α * (#B : ℝ))
    (hBbB : ∀ b ∈ B, (#(B * {b} * B) : ℝ) ≤ β * (#B : ℝ)) :
    (#(B * B * B) : ℝ) ≤ α ^ 7 * β * (#B : ℝ) := by
  obtain rfl | hB := B.eq_empty_or_nonempty
  · simp
  · have hB_pos : (0 : ℝ) < #B := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
    have hα_ge : 1 ≤ α := one_le_of_nonempty_card_mul_self_le hB hBB
    have hβ_ge : 1 ≤ β := one_le_of_nonempty_forall_conj hB hB hBbB
    obtain ⟨A, hA_ne, hA_min⟩ := exists_nonempty_isSubsetMinimalMulGrowth hB B
    have hAB : (#(A * B) : ℝ) ≤ α * (#A : ℝ) := hA_min.card_mul_le_of_le hBB
    have hBAB : (#(B * A * B) : ℝ) ≤ α ^ 2 * (#B : ℝ) := by
      calc
        (#(B * A * B) : ℝ) ≤ α * (#(B * A) : ℝ) := hA_min.card_mul_mul_le_of_le hBB B
        _ ≤ α * (#(B * B) : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Nat.cast_le.mpr (card_le_card (mul_subset_mul Subset.rfl hA_min.subset)))
              (by linarith)
        _ ≤ α * (α * (#B : ℝ)) := mul_le_mul_of_nonneg_left hBB (by linarith)
        _ = α ^ 2 * (#B : ℝ) := by ring
    obtain ⟨T, hTB, hTK, hcov⟩ := exists_subset_card_le_and_subset_inv_mul_mul hA_ne hAB
    have hBBB_sub : B * B * B ⊆ (B * A⁻¹ * A) * (T * B) := by
      have h1 : B * B * B ⊆ B * (A⁻¹ * A * T) * B :=
        mul_subset_mul (mul_subset_mul Subset.rfl hcov) Subset.rfl
      simpa [mul_assoc] using h1
    have htri_nat := card_mul_card_mul_le_card_mul_inv_mul_card_mul B (B * A⁻¹ * A) (T * B)
    have hBTB : (#(B * (T * B)) : ℝ) ≤ α * β * (#B : ℝ) := by
      calc
        (#(B * (T * B)) : ℝ) = (#(B * T * B) : ℝ) := by rw [mul_assoc]
        _ ≤ (#T : ℝ) * β * (#B : ℝ) :=
            card_mul_subset_mul_le_of_forall_conj Subset.rfl hTB hBbB
        _ ≤ α * β * (#B : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hTK (by linarith)) (Nat.cast_nonneg _)
    have h4fold : (#(B * A⁻¹ * A * B⁻¹) : ℝ) ≤ α ^ 6 * (#B : ℝ) :=
      card_mul_inv_mul_mul_inv_le hBB hBAB
    have hmul : (#B : ℝ) * (#(B * B * B) : ℝ) ≤ (#B : ℝ) * (α ^ 7 * β * (#B : ℝ)) := by
      calc
        (#B : ℝ) * (#(B * B * B) : ℝ)
          ≤ (#B : ℝ) * (#((B * A⁻¹ * A) * (T * B)) : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hBBB_sub)) hB_pos.le
        _ ≤ (#(B * A⁻¹ * A * B⁻¹) : ℝ) * (#(B * (T * B)) : ℝ) := by exact_mod_cast htri_nat
        _ ≤ (α ^ 6 * (#B : ℝ)) * (α * β * (#B : ℝ)) :=
            mul_le_mul h4fold hBTB (Nat.cast_nonneg _)
              (mul_nonneg (pow_nonneg (by linarith) 6) (Nat.cast_nonneg _))
        _ = (#B : ℝ) * (α ^ 7 * β * (#B : ℝ)) := by ring
    exact le_of_mul_le_mul_left hmul hB_pos

/-- Power-three formulation of Petridis's non-abelian tripling bound:
`#(B ^ 3) ≤ α ^ 7 * β * #B`. -/
@[to_additive]
theorem card_pow_three_le_of_forall_conj {B : Finset G} {α β : ℝ}
    (hBB : (#(B * B) : ℝ) ≤ α * (#B : ℝ))
    (hBbB : ∀ b ∈ B, (#(B * {b} * B) : ℝ) ≤ β * (#B : ℝ)) :
    (#(B ^ 3) : ℝ) ≤ α ^ 7 * β * (#B : ℝ) := by
  rw [pow_three']
  exact card_mul_mul_self_le_of_forall_conj hBB hBbB

/-- Inductive step for Petridis's higher-power bound: for `2 ≤ m`, `#(B * B) ≤ α * #B` and
`∀ b ∈ B, #(B * {b} * B) ≤ β * #B` imply `#(B ^ (m + 1)) ≤ α ^ 8 * β * #(B ^ m)`. -/
@[to_additive]
theorem card_pow_succ_le_of_forall_conj {B : Finset G} {α β : ℝ}
    (hBB : (#(B * B) : ℝ) ≤ α * (#B : ℝ))
    (hBbB : ∀ b ∈ B, (#(B * {b} * B) : ℝ) ≤ β * (#B : ℝ))
    {m : ℕ} (hm : 2 ≤ m) :
    (#(B ^ (m + 1)) : ℝ) ≤ α ^ 8 * β * (#(B ^ m) : ℝ) := by
  obtain rfl | hB := B.eq_empty_or_nonempty
  · have hm0 : m ≠ 0 := by omega
    simp [empty_pow hm0]
  · have hB_pos : (0 : ℝ) < #B := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
    have hα_ge : 1 ≤ α := one_le_of_nonempty_card_mul_self_le hB hBB
    have hβ_ge : 1 ≤ β := one_le_of_nonempty_forall_conj hB hB hBbB
    obtain ⟨A, hA_ne, hA_min⟩ := exists_nonempty_isSubsetMinimalMulGrowth hB B
    have hAB : (#(A * B) : ℝ) ≤ α * (#A : ℝ) := hA_min.card_mul_le_of_le hBB
    have hBAB : (#(B * A * B) : ℝ) ≤ α ^ 2 * (#B : ℝ) := by
      calc
        (#(B * A * B) : ℝ) ≤ α * (#(B * A) : ℝ) := hA_min.card_mul_mul_le_of_le hBB B
        _ ≤ α * (#(B * B) : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Nat.cast_le.mpr (card_le_card (mul_subset_mul Subset.rfl hA_min.subset)))
              (by linarith)
        _ ≤ α * (α * (#B : ℝ)) := mul_le_mul_of_nonneg_left hBB (by linarith)
        _ = α ^ 2 * (#B : ℝ) := by ring
    obtain ⟨T, hTB, hTK, hcov⟩ := exists_subset_card_le_and_subset_inv_mul_mul hA_ne hAB
    let k : ℕ := m - 1
    have hmk : m = k + 1 := by omega
    have hpow_decomp : B ^ (m + 1) = B * B * B ^ k := by
      rw [hmk, pow_succ', pow_succ', mul_assoc]
    have hsub : B ^ (m + 1) ⊆ (B * A⁻¹ * A) * (T * B ^ k) := by
      rw [hpow_decomp]
      have h1 : B * B * B ^ k ⊆ B * (A⁻¹ * A * T) * B ^ k :=
        mul_subset_mul (mul_subset_mul Subset.rfl hcov) Subset.rfl
      simpa [mul_assoc] using h1
    have h1_nat := card_mul_card_mul_le_card_mul_inv_mul_card_mul B (B * A⁻¹ * A) (T * B ^ k)
    have h4fold : (#(B * A⁻¹ * A * B⁻¹) : ℝ) ≤ α ^ 6 * (#B : ℝ) :=
      card_mul_inv_mul_mul_inv_le hBB hBAB
    have h1_mul : (#B : ℝ) * (#(B ^ (m + 1)) : ℝ) ≤
        (#B : ℝ) * (α ^ 6 * (#(B * T * B ^ k) : ℝ)) := by
      calc
        (#B : ℝ) * (#(B ^ (m + 1)) : ℝ)
          ≤ (#B : ℝ) * (#((B * A⁻¹ * A) * (T * B ^ k)) : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) hB_pos.le
        _ ≤ (#(B * A⁻¹ * A * B⁻¹) : ℝ) * (#(B * (T * B ^ k)) : ℝ) := by exact_mod_cast h1_nat
        _ = (#(B * A⁻¹ * A * B⁻¹) : ℝ) * (#(B * T * B ^ k) : ℝ) := by rw [mul_assoc B T]
        _ ≤ (α ^ 6 * (#B : ℝ)) * (#(B * T * B ^ k) : ℝ) :=
            mul_le_mul_of_nonneg_right h4fold (Nat.cast_nonneg _)
        _ = (#B : ℝ) * (α ^ 6 * (#(B * T * B ^ k) : ℝ)) := by ring
    have h1 : (#(B ^ (m + 1)) : ℝ) ≤ α ^ 6 * (#(B * T * B ^ k) : ℝ) :=
      le_of_mul_le_mul_left h1_mul hB_pos
    have h2_nat := card_mul_card_mul_le_card_mul_inv_mul_card_mul B⁻¹ (B * T) (B ^ k)
    rw [card_inv, inv_inv] at h2_nat
    have hBTB : (#(B * T * B) : ℝ) ≤ α * β * (#B : ℝ) := by
      calc
        (#(B * T * B) : ℝ) ≤ (#T : ℝ) * β * (#B : ℝ) :=
            card_mul_subset_mul_le_of_forall_conj Subset.rfl hTB hBbB
        _ ≤ α * β * (#B : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hTK (by linarith)) (Nat.cast_nonneg _)
    have h2_mul : (#B : ℝ) * (#(B * T * B ^ k) : ℝ) ≤
        (#B : ℝ) * (α * β * (#(B⁻¹ * B ^ k) : ℝ)) := by
      calc
        (#B : ℝ) * (#(B * T * B ^ k) : ℝ)
          ≤ (#(B * T * B) : ℝ) * (#(B⁻¹ * B ^ k) : ℝ) := by exact_mod_cast h2_nat
        _ ≤ (α * β * (#B : ℝ)) * (#(B⁻¹ * B ^ k) : ℝ) :=
            mul_le_mul_of_nonneg_right hBTB (Nat.cast_nonneg _)
        _ = (#B : ℝ) * (α * β * (#(B⁻¹ * B ^ k) : ℝ)) := by ring
    have h2 : (#(B * T * B ^ k) : ℝ) ≤ α * β * (#(B⁻¹ * B ^ k) : ℝ) :=
      le_of_mul_le_mul_left h2_mul hB_pos
    have h3_nat := card_mul_card_mul_le_card_mul_inv_mul_card_mul B B⁻¹ (B ^ k)
    have hBinv2 : #(B⁻¹ * B⁻¹) = #(B * B) := by
      rw [← mul_inv_rev, card_inv]
    have hBk_succ : B * B ^ k = B ^ m := by
      rw [hmk, pow_succ']
    rw [hBinv2, hBk_succ] at h3_nat
    have h3_mul : (#B : ℝ) * (#(B⁻¹ * B ^ k) : ℝ) ≤ (#B : ℝ) * (α * (#(B ^ m) : ℝ)) := by
      calc
        (#B : ℝ) * (#(B⁻¹ * B ^ k) : ℝ)
          ≤ (#(B * B) : ℝ) * (#(B ^ m) : ℝ) := by exact_mod_cast h3_nat
        _ ≤ (α * (#B : ℝ)) * (#(B ^ m) : ℝ) :=
            mul_le_mul_of_nonneg_right hBB (Nat.cast_nonneg _)
        _ = (#B : ℝ) * (α * (#(B ^ m) : ℝ)) := by ring
    have h3 : (#(B⁻¹ * B ^ k) : ℝ) ≤ α * (#(B ^ m) : ℝ) :=
      le_of_mul_le_mul_left h3_mul hB_pos
    calc
      (#(B ^ (m + 1)) : ℝ) ≤ α ^ 6 * (#(B * T * B ^ k) : ℝ) := h1
      _ ≤ α ^ 6 * (α * β * (#(B⁻¹ * B ^ k) : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) 6)
      _ ≤ α ^ 6 * (α * β * (α * (#(B ^ m) : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h3 (mul_nonneg (by linarith) (by linarith)))
            (pow_nonneg (by linarith) 6)
      _ = α ^ 8 * β * (#(B ^ m) : ℝ) := by ring

/-- **Petridis's explicit non-abelian Plünnecke power theorem**: if `#(B * B) ≤ α * #B` and
`#(B * {b} * B) ≤ β * #B` for all `b ∈ B`, then for all `h > 2`,
`#(B ^ h) ≤ α ^ (8 * h - 17) * β ^ (h - 2) * #B`. -/
@[to_additive
  /-- **Petridis's explicit higher-sumset theorem**: if `#(B + B) ≤ α * #B` and
  `#(B + {b} + B) ≤ β * #B` for all `b ∈ B`, then for all `h > 2`,
  `#(h • B) ≤ α ^ (8 * h - 17) * β ^ (h - 2) * #B`. -/]
theorem card_pow_le_of_forall_conj {B : Finset G} {α β : ℝ}
    (hBB : (#(B * B) : ℝ) ≤ α * (#B : ℝ))
    (hBbB : ∀ b ∈ B, (#(B * {b} * B) : ℝ) ≤ β * (#B : ℝ))
    {h : ℕ} (hh : 2 < h) :
    (#(B ^ h) : ℝ) ≤ α ^ (8 * h - 17) * β ^ (h - 2) * (#B : ℝ) := by
  obtain rfl | hB := B.eq_empty_or_nonempty
  · have hh0 : h ≠ 0 := by omega
    simp [empty_pow hh0]
  · have hα_ge : 1 ≤ α := one_le_of_nonempty_card_mul_self_le hB hBB
    have hβ_ge : 1 ≤ β := one_le_of_nonempty_forall_conj hB hB hBbB
    have hh3 : 3 ≤ h := Nat.succ_le_of_lt hh
    clear hh
    induction h, hh3 using Nat.le_induction with
    | base =>
      simpa using card_pow_three_le_of_forall_conj hBB hBbB
    | succ m hm ih =>
      have hm2 : 2 ≤ m := by omega
      have hexp_α : (8 * m - 17) + 8 = 8 * (m + 1) - 17 := by omega
      have hexp_β : (m - 2) + 1 = (m + 1) - 2 := by omega
      calc
        (#(B ^ (m + 1)) : ℝ) ≤ α ^ 8 * β * (#(B ^ m) : ℝ) :=
            card_pow_succ_le_of_forall_conj hBB hBbB hm2
        _ ≤ α ^ 8 * β * (α ^ (8 * m - 17) * β ^ (m - 2) * (#B : ℝ)) :=
            mul_le_mul_of_nonneg_left ih
              (mul_nonneg (pow_nonneg (by linarith) 8) (by linarith))
        _ = (α ^ (8 * m - 17) * α ^ 8) * (β ^ (m - 2) * β ^ 1) * (#B : ℝ) := by ring
        _ = α ^ (8 * (m + 1) - 17) * β ^ ((m + 1) - 2) * (#B : ℝ) := by
            rw [← pow_add, ← pow_add, hexp_α, hexp_β]

/-- **Explicit `c = 9` Tao product theorem**: if `#(B * B) ≤ α * #B` and
`#(B * {b} * B) ≤ α * #B` for all `b ∈ B`, then `#(B ^ h) ≤ α ^ (9 * h) * #B` for all `1 ≤ h`. -/
@[to_additive
  /-- **Explicit `c = 9` Tao sumset theorem**: if `#(B + B) ≤ α * #B` and
  `#(B + {b} + B) ≤ α * #B` for all `b ∈ B`, then `#(h • B) ≤ α ^ (9 * h) * #B` for all `1 ≤ h`. -/]
theorem card_pow_le_pow_nine_mul_of_forall_conj {B : Finset G} {α : ℝ}
    (hBB : (#(B * B) : ℝ) ≤ α * (#B : ℝ))
    (hBbB : ∀ b ∈ B, (#(B * {b} * B) : ℝ) ≤ α * (#B : ℝ))
    {h : ℕ} (hh : 1 ≤ h) :
    (#(B ^ h) : ℝ) ≤ α ^ (9 * h) * (#B : ℝ) := by
  obtain rfl | hB := B.eq_empty_or_nonempty
  · have hh0 : h ≠ 0 := by omega
    simp [empty_pow hh0]
  · have hα_ge : 1 ≤ α := one_le_of_nonempty_card_mul_self_le hB hBB
    rcases lt_trichotomy h 2 with hh1 | rfl | hh3
    · have hh_eq : h = 1 := by omega
      subst hh_eq
      simp only [pow_one, mul_one]
      calc
        (#B : ℝ) = 1 * (#B : ℝ) := (one_mul _).symm
        _ ≤ α ^ 9 * (#B : ℝ) :=
            mul_le_mul_of_nonneg_right (one_le_pow₀ hα_ge) (Nat.cast_nonneg _)
    · have hpow2 : B ^ 2 = B * B := sq B
      rw [hpow2]
      calc
        (#(B * B) : ℝ) ≤ α ^ 1 * (#B : ℝ) := by simpa using hBB
        _ ≤ α ^ (9 * 2) * (#B : ℝ) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hα_ge (by omega)) (Nat.cast_nonneg _)
    · have hnap := card_pow_le_of_forall_conj hBB hBbB hh3
      have hexp_sum : (8 * h - 17) + (h - 2) ≤ 9 * h := by omega
      calc
        (#(B ^ h) : ℝ) ≤ α ^ (8 * h - 17) * α ^ (h - 2) * (#B : ℝ) := hnap
        _ = α ^ ((8 * h - 17) + (h - 2)) * (#B : ℝ) := by rw [← pow_add]
        _ ≤ α ^ (9 * h) * (#B : ℝ) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hα_ge hexp_sum) (Nat.cast_nonneg _)

@[to_additive]
private lemma card_inv_mul_mul_le_sq_of_pow_three {B : Finset G} {K : ℝ}
    (hB3 : (#(B ^ 3) : ℝ) ≤ K * (#B : ℝ)) :
    (#(B⁻¹ * B * B) : ℝ) ≤ K ^ 2 * (#B : ℝ) := by
  obtain rfl | hB := B.eq_empty_or_nonempty
  · simp
  · have hB_pos : (0 : ℝ) < #B := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
    have hK_nonneg : 0 ≤ K :=
      nonneg_of_mul_nonneg_left (le_trans (Nat.cast_nonneg _) hB3) hB_pos
    have hBB_le_B3 : (#(B * B) : ℝ) ≤ K * (#B : ℝ) := by
      obtain ⟨b₀, hb₀⟩ := hB
      have hsub : {b₀} * (B * B) ⊆ B ^ 3 := by
        rw [pow_three]
        exact mul_subset_mul (singleton_subset_iff.mpr hb₀) Subset.rfl
      calc
        (#(B * B) : ℝ) = (#({b₀} * (B * B)) : ℝ) := by rw [card_singleton_mul_left_eq]
        _ ≤ (#(B ^ 3) : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
        _ ≤ K * (#B : ℝ) := hB3
    have htri_nat := card_mul_card_mul_le_card_mul_inv_mul_card_mul B B⁻¹ (B * B)
    have hBinv2 : #(B⁻¹ * B⁻¹) = #(B * B) := by
      rw [← mul_inv_rev, card_inv]
    have hassoc : B⁻¹ * (B * B) = B⁻¹ * B * B := (mul_assoc _ _ _).symm
    rw [hBinv2, hassoc, ← pow_three] at htri_nat
    have hmul : (#B : ℝ) * (#(B⁻¹ * B * B) : ℝ) ≤ (#B : ℝ) * (K ^ 2 * (#B : ℝ)) := by
      calc
        (#B : ℝ) * (#(B⁻¹ * B * B) : ℝ) ≤ (#(B * B) : ℝ) * (#(B ^ 3) : ℝ) := by
          exact_mod_cast htri_nat
        _ ≤ (K * (#B : ℝ)) * (K * (#B : ℝ)) :=
            mul_le_mul hBB_le_B3 hB3 (Nat.cast_nonneg _)
              (mul_nonneg hK_nonneg (Nat.cast_nonneg _))
        _ = (#B : ℝ) * (K ^ 2 * (#B : ℝ)) := by ring
    exact le_of_mul_le_mul_left hmul hB_pos

@[to_additive]
private lemma card_mul_zpow_mul_inv_le_sq_of_pow_three {B : Finset G} {K : ℝ}
    (hB3 : (#(B ^ 3) : ℝ) ≤ K * (#B : ℝ)) {e : ℤ} (he : |e| = 1) :
    (#(B * B ^ e * B⁻¹) : ℝ) ≤ K ^ 2 * (#B : ℝ) := by
  have hBinv3 : (#((B⁻¹) ^ 3) : ℝ) ≤ K * (#(B⁻¹) : ℝ) := by
    rw [inv_pow B 3, card_inv, card_inv]
    exact hB3
  have h_pos_neg_neg : (#(B * B⁻¹ * B⁻¹) : ℝ) ≤ K ^ 2 * (#B : ℝ) := by
    have h := card_inv_mul_mul_le_sq_of_pow_three hBinv3
    simpa [inv_inv] using h
  rcases eq_or_eq_neg_of_abs_eq he with rfl | rfl
  · simp only [zpow_one]
    have hinv_eq : #(B * B * B⁻¹) = #(B * B⁻¹ * B⁻¹) := by
      have heq : (B * B⁻¹ * B⁻¹)⁻¹ = B * B * B⁻¹ := by
        simp [mul_inv_rev, mul_assoc]
      rw [← card_inv (B * B⁻¹ * B⁻¹), heq]
    rwa [hinv_eq]
  · simpa [zpow_neg_one] using h_pos_neg_neg

/-- **Ruzsa's sharpened `2 h` alternating-product bound from small tripling**: if
`#(B ^ 3) ≤ K * #B`, `1 ≤ h`, and `ε : Fin h → ℤ` satisfies `∀ i, |ε i| = 1`, then
`#(B * (B ^ ε₀ * ... * B ^ ε_{h-1}) * B⁻¹) ≤ K ^ (2 * h) * #B`. -/
@[to_additive
  /-- **Ruzsa's sharpened `2 h` alternating-sum bound from small tripling**: if
  `#(3 • B) ≤ K * #B`, `1 ≤ h`, and `ε : Fin h → ℤ` satisfies `∀ i, |ε i| = 1`, then
  `#(B + (ε₀ • B + ... + ε_{h-1} • B) + -B) ≤ K ^ (2 * h) * #B`. -/]
theorem card_mul_alternating_pow_mul_inv_le_of_small_tripling {B : Finset G} {K : ℝ}
    (hB3 : (#(B ^ 3) : ℝ) ≤ K * (#B : ℝ)) {h : ℕ} (hh : 1 ≤ h)
    (ε : Fin h → ℤ) (hε : ∀ i, |ε i| = 1) :
    (#(B * ((finRange h).map fun i ↦ B ^ ε i).prod * B⁻¹) : ℝ) ≤ K ^ (2 * h) * (#B : ℝ) := by
  obtain rfl | hB := B.eq_empty_or_nonempty
  · rw [empty_mul, empty_mul, card_empty, Nat.cast_zero, mul_zero]
  · have hB_pos : (0 : ℝ) < #B := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
    induction h, hh using Nat.le_induction with
    | base =>
      have h1 : ((finRange 1).map fun i ↦ B ^ ε i).prod = B ^ ε 0 := by
        simp [finRange_succ]
      rw [h1, Nat.mul_one]
      exact card_mul_zpow_mul_inv_le_sq_of_pow_three hB3 (hε 0)
    | succ m _ ih =>
      let W' : Finset G := ((finRange m).map fun i ↦ B ^ ε i.succ).prod
      have hsplit : ((finRange (m + 1)).map fun i ↦ B ^ ε i).prod = B ^ ε 0 * W' := by
        simp [W', finRange_succ, Function.comp_def]
      have hassoc : B * (B ^ ε 0 * W') * B⁻¹ = (B * B ^ ε 0) * (W' * B⁻¹) := by
        simp [mul_assoc]
      rw [hsplit, hassoc]
      have htri_nat := card_mul_card_mul_le_card_mul_inv_mul_card_mul B (B * B ^ ε 0) (W' * B⁻¹)
      have hassoc2 : B * (W' * B⁻¹) = B * W' * B⁻¹ := (mul_assoc _ _ _).symm
      rw [hassoc2] at htri_nat
      have hhead : (#(B * B ^ ε 0 * B⁻¹) : ℝ) ≤ K ^ 2 * (#B : ℝ) :=
        card_mul_zpow_mul_inv_le_sq_of_pow_three hB3 (hε 0)
      have htail : (#(B * W' * B⁻¹) : ℝ) ≤ K ^ (2 * m) * (#B : ℝ) :=
        ih (fun i ↦ ε i.succ) (fun i ↦ hε i.succ)
      have hmul : (#B : ℝ) * (#((B * B ^ ε 0) * (W' * B⁻¹)) : ℝ) ≤
          (#B : ℝ) * (K ^ (2 * (m + 1)) * (#B : ℝ)) := by
        calc
          (#B : ℝ) * (#((B * B ^ ε 0) * (W' * B⁻¹)) : ℝ)
            ≤ (#(B * B ^ ε 0 * B⁻¹) : ℝ) * (#(B * W' * B⁻¹) : ℝ) := by exact_mod_cast htri_nat
          _ ≤ (K ^ 2 * (#B : ℝ)) * (K ^ (2 * m) * (#B : ℝ)) :=
              mul_le_mul hhead htail (Nat.cast_nonneg _)
                (mul_nonneg (sq_nonneg K) (Nat.cast_nonneg _))
          _ = (#B : ℝ) * ((K ^ (2 * m) * K ^ 2) * (#B : ℝ)) := by ring
          _ = (#B : ℝ) * (K ^ (2 * (m + 1)) * (#B : ℝ)) := by
              rw [← pow_add, show 2 * m + 2 = 2 * (m + 1) by ring]
      exact le_of_mul_le_mul_left hmul hB_pos

/-- **Petridis–Ruzsa alternating-product theorem**: if `#(B * B) ≤ α * #B`,
`∀ b ∈ B, #(B * {b} * B) ≤ β * #B`, `1 ≤ h`, and `∀ i : Fin h, |ε i| = 1`, then
`#(B * (B ^ ε₀ * ... * B ^ ε_{h-1}) * B⁻¹) ≤ (α ^ 7 * β) ^ (2 * h) * #B`. -/
@[to_additive]
theorem card_mul_alternating_pow_mul_inv_le_of_forall_conj {B : Finset G} {α β : ℝ}
    (hBB : (#(B * B) : ℝ) ≤ α * (#B : ℝ))
    (hBbB : ∀ b ∈ B, (#(B * {b} * B) : ℝ) ≤ β * (#B : ℝ))
    {h : ℕ} (hh : 1 ≤ h) (ε : Fin h → ℤ) (hε : ∀ i, |ε i| = 1) :
    (#(B * ((finRange h).map fun i ↦ B ^ ε i).prod * B⁻¹) : ℝ) ≤
      (α ^ 7 * β) ^ (2 * h) * (#B : ℝ) :=
  card_mul_alternating_pow_mul_inv_le_of_small_tripling
    (card_pow_three_le_of_forall_conj hBB hBbB) hh ε hε

end FourFoldBounds

section Witnesses

/- Domain-authentic non-commuting asymmetric witness in `DihedralGroup 3` (order `6`):
`B = {1, r 1, sr 0}` contains non-commuting elements, is asymmetric (`B⁻¹ ≠ B`), is not a subgroup,
satisfies `#(B * B) ≤ 2 * #B` and `∀ b ∈ B, #(B * {b} * B) ≤ 2 * #B`, and hence satisfies
`#(B ^ h) ≤ 2 ^ (8 * h - 17) * 2 ^ (h - 2) * #B` for all `h > 2`. -/
example :
    ∃ (B : Finset (DihedralGroup 3)),
      B.Nonempty ∧
      B⁻¹ ≠ B ∧
      (∃ x ∈ B, ∃ y ∈ B, x * y ≠ y * x) ∧
      (∃ x ∈ B, ∃ y ∈ B, x * y ∉ B) ∧
      (#(B * B) : ℝ) ≤ 2 * (#B : ℝ) ∧
      (∀ b ∈ B, (#(B * {b} * B) : ℝ) ≤ 2 * (#B : ℝ)) ∧
      (∀ h : ℕ, 2 < h →
        (#(B ^ h) : ℝ) ≤ (2 : ℝ) ^ (8 * h - 17) * (2 : ℝ) ^ (h - 2) * (#B : ℝ)) := by
  let r0 : DihedralGroup 3 := DihedralGroup.r 0
  let r1 : DihedralGroup 3 := DihedralGroup.r 1
  let sr0 : DihedralGroup 3 := DihedralGroup.sr 0
  let B : Finset (DihedralGroup 3) := {r0, r1, sr0}
  have hr0_ne_r1 : r0 ≠ r1 := fun h ↦ zero_ne_one (DihedralGroup.r.inj h)
  have hr0_ne_sr0 : r0 ≠ sr0 := fun (h : DihedralGroup.r 0 = DihedralGroup.sr 0) ↦ nomatch h
  have hr1_ne_sr0 : r1 ≠ sr0 := fun (h : DihedralGroup.r 1 = DihedralGroup.sr 0) ↦ nomatch h
  have hcard_B : #B = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp only [Finset.mem_singleton]
      exact hr1_ne_sr0
    · simp only [mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hr0_ne_r1, hr0_ne_sr0⟩
  have hcard_D3 : Fintype.card (DihedralGroup 3) = 6 := DihedralGroup.card
  have huniv_bound : ∀ {S : Finset (DihedralGroup 3)}, (#S : ℝ) ≤ 2 * (#B : ℝ) := by
    intro S
    have hle : #S ≤ 6 := (Finset.card_le_univ S).trans_eq hcard_D3
    have hle_real : (#S : ℝ) ≤ 6 := Nat.cast_le.mpr hle
    rw [hcard_B]
    norm_num at hle_real ⊢
    linarith
  have hr2_not_B : DihedralGroup.r (2 : ZMod 3) ∉ B := by
    simp only [B, r0, r1, sr0, mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, fun (h : DihedralGroup.r 2 = DihedralGroup.sr 0) ↦ nomatch h⟩
    · intro h
      have hv : ((2 : ZMod 3).val) = ((0 : ZMod 3).val) :=
        congrArg ZMod.val (DihedralGroup.r.inj h)
      change (2 : ℕ) = 0 at hv
      omega
    · intro h
      have hv : ((2 : ZMod 3).val) = ((1 : ZMod 3).val) :=
        congrArg ZMod.val (DihedralGroup.r.inj h)
      change (2 : ℕ) = 1 at hv
      omega
  have hasym : B⁻¹ ≠ B := by
    intro heq
    have hr1_mem : r1 ∈ B := mem_insert_of_mem (mem_insert_self _ _)
    have hinv_mem : r1⁻¹ ∈ B⁻¹ := mem_inv.mpr ⟨r1, hr1_mem, rfl⟩
    rw [heq] at hinv_mem
    have hr1_inv : r1⁻¹ = DihedralGroup.r (2 : ZMod 3) := by
      change (DihedralGroup.r (1 : ZMod 3))⁻¹ = DihedralGroup.r 2
      rw [DihedralGroup.inv_r]
      exact congrArg DihedralGroup.r rfl
    rw [hr1_inv] at hinv_mem
    exact hr2_not_B hinv_mem
  have hnoncomm : r1 * sr0 ≠ sr0 * r1 := by
    intro hcomm
    change DihedralGroup.r 1 * DihedralGroup.sr 0 =
      DihedralGroup.sr 0 * DihedralGroup.r 1 at hcomm
    rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at hcomm
    have hz : (0 - 1 : ZMod 3) = 0 + 1 := DihedralGroup.sr.inj hcomm
    have hv : ((0 - 1 : ZMod 3).val) = ((0 + 1 : ZMod 3).val) := congrArg ZMod.val hz
    change (2 : ℕ) = 1 at hv
    omega
  have hnot_sub : r1 * r1 ∉ B := by
    have hrr : r1 * r1 = DihedralGroup.r (2 : ZMod 3) := by
      change DihedralGroup.r 1 * DihedralGroup.r 1 = DihedralGroup.r 2
      rw [DihedralGroup.r_mul_r]
      exact congrArg DihedralGroup.r rfl
    rwa [hrr]
  have hr0_mem : r0 ∈ B := mem_insert_self _ _
  have hr1_mem : r1 ∈ B := mem_insert_of_mem (mem_insert_self _ _)
  have hsr0_mem : sr0 ∈ B :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hBB : (#(B * B) : ℝ) ≤ 2 * (#B : ℝ) := huniv_bound
  have hBbB : ∀ b ∈ B, (#(B * {b} * B) : ℝ) ≤ 2 * (#B : ℝ) := fun _ _ ↦ huniv_bound
  exact ⟨B, ⟨r0, hr0_mem⟩, hasym, ⟨r1, hr1_mem, sr0, hsr0_mem, hnoncomm⟩,
    ⟨r1, hr1_mem, r1, hr1_mem, hnot_sub⟩, hBB, hBbB,
    fun h hh ↦ card_pow_le_of_forall_conj hBB hBbB hh⟩

end Witnesses

end Finset

end PaperLib
