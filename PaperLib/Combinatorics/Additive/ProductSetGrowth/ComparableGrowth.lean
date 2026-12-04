module

public import PaperLib.Combinatorics.Additive.ProductSetGrowth.MinimalGrowth

import PaperLib.Combinatorics.Additive.ProductSetGrowth.ConjugateTripling
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparable-Set Non-Abelian Plünnecke Bounds

This module establishes explicit non-abelian Plünnecke-type product-set bounds for comparable
finite subsets `A, B ⊆ G` (`#A ≤ γ * #B`) satisfying `#(A * B) ≤ α * #A` and
`∀ b ∈ B, #(A * {b} * B) ≤ β * #A`, proved under standard Lean axioms:

1. **Unconditional non-abelian bounds in all groups**: using Cauchy–Schwarz multiplicative energy
   on `S × B → S * B`, we extract a dense subset `B_* ⊆ B` with `{s₂} * B_* * {b₁⁻¹} ⊆ S` whose
   right translate `D = B_* * {b₁⁻¹}` satisfies `#B ≤ α * #D` and
   `#(D⁻¹ * D) ≤ #(B⁻¹ * B) ≤ α ^ 2 * #S`. Passing to a minimal-growth subset `W ⊆ D` yields
   `#(S * B * B) ≤ α ^ 10 * β * γ ^ 5 * #S` and
   `#(S * B ^ h) ≤ α ^ (11 * h - 12) * β ^ (h - 1) * γ ^ (6 * h - 7) * #S` for all `h > 1` with
   zero symmetry or commutativity hypotheses.
2. **Sharpened symmetric/abelian bounds under `#(S⁻¹ * S) ≤ #(S * S⁻¹)`**: when
   `#(S⁻¹ * S) ≤ #(S * S⁻¹)` holds (in particular whenever `G` is abelian or `S⁻¹ = S`), direct
   covering of `B` by `S` yields `#(S * B * B) ≤ α ^ 7 * β * γ ^ 3 * #S` and
   `#(S * B ^ h) ≤ α ^ (8 * h - 9) * β ^ (h - 1) * γ ^ (4 * h - 5) * #S` for all `h > 1`.

## Main results

* `PaperLib.Finset.IsSubsetMinimalMulGrowth.card_mul_mul_self_le_ten_of_forall_conj`,
  `PaperLib.Finset.IsSubsetMinimalMulGrowth.card_mul_pow_le_eleven_of_forall_conj`,
  `PaperLib.Finset.exists_nonempty_forall_card_mul_pow_le_eleven_of_forall_conj`: unconditional
  non-abelian comparable-set triple-product and higher-power bounds.
* `PaperLib.Finset.IsSubsetMinimalMulGrowth.card_mul_mul_self_le_of_card_inv_mul_le`,
  `PaperLib.Finset.IsSubsetMinimalMulGrowth.card_mul_pow_le_of_card_inv_mul_le`: comparable-set
  bounds under `#(S⁻¹ * S) ≤ #(S * S⁻¹)`.

## References

* T. Tao, *Product set estimates for non-commutative groups*, Combinatorica, 2008,
  doi:10.1007/s00493-008-2271-7.
* E. Breuillard, B. Green, and T. Tao, *The structure of approximate groups*,
  Publications Mathématiques de l'IHÉS, 2012, doi:10.1007/s10240-012-0043-9.
* H. Helfgott, *Growth and generation in SL₂(ℤ/pℤ)*, Annals of Mathematics, 2008,
  doi:10.4007/annals.2008.167.601.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006,
  doi:10.1017/cbo9780511755149.
* M. B. Nathanson, *Additive Number Theory*, Springer, 1996,
  doi:10.1007/978-1-4757-3845-2.
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace PaperLib

namespace Finset

section CauchySchwarz

/-- Elementary finite Cauchy–Schwarz inequality `(∑ u ∈ U, f u) ^ 2 ≤ #U * ∑ u ∈ U, (f u) ^ 2`. -/
private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (U : Finset ι) (f : ι → ℝ) :
    (∑ u ∈ U, f u) ^ 2 ≤ (#U : ℝ) * ∑ u ∈ U, (f u) ^ 2 := by
  obtain rfl | hU := U.eq_empty_or_nonempty
  · simp
  · have hU_pos : (0 : ℝ) < #U := Nat.cast_pos.mpr (Finset.card_pos.mpr hU)
    let M : ℝ := ∑ v ∈ U, f v
    have hnonneg : 0 ≤ ∑ u ∈ U, (f u * (#U : ℝ) - M) ^ 2 :=
      sum_nonneg fun u _ ↦ sq_nonneg _
    have hexpand : ∑ u ∈ U, (f u * (#U : ℝ) - M) ^ 2 =
        (#U : ℝ) * ((#U : ℝ) * (∑ u ∈ U, (f u) ^ 2) - M ^ 2) := by
      have hterm : ∀ u, (f u * (#U : ℝ) - M) ^ 2 =
          (#U : ℝ) ^ 2 * (f u) ^ 2 - 2 * (#U : ℝ) * M * f u + M ^ 2 := fun u ↦ by ring
      simp_rw [hterm]
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul]
      change (#U : ℝ) ^ 2 * ∑ u ∈ U, f u ^ 2 - 2 * (#U : ℝ) * M * M + (#U : ℝ) * M ^ 2 = _
      ring
    rw [hexpand] at hnonneg
    have hinner := nonneg_of_mul_nonneg_right hnonneg hU_pos
    linarith

private lemma mul_pow_triple_eq {α β γ : ℝ} {a₀ b₀ c₀ a₁ b₁ c₁ k : ℕ} :
    α ^ a₀ * β ^ b₀ * γ ^ c₀ * (α ^ a₁ * β ^ b₁ * γ ^ c₁) ^ k =
      α ^ (a₀ + a₁ * k) * β ^ (b₀ + b₁ * k) * γ ^ (c₀ + c₁ * k) := by
  simp only [mul_pow, ← pow_mul, pow_add]
  ring

end CauchySchwarz

section ComparableSets

variable {G : Type*} [Group G] [DecidableEq G]

@[to_additive]
private lemma card_singleton_mul_left_eq' (g : G) (S : Finset G) : #({g} * S) = #S := by
  refine (card_bij (fun s _ ↦ g * s) (fun s hs ↦ mul_mem_mul (mem_singleton_self g) hs)
    (fun _ _ _ _ h ↦ mul_left_cancel h) ?_).symm
  intro w hw
  obtain ⟨u, hu, s, hs, rfl⟩ := mem_mul.mp hw
  rw [mem_singleton.mp hu]
  exact ⟨s, hs, rfl⟩

@[to_additive]
private lemma card_singleton_mul_right_eq' (S : Finset G) (g : G) : #(S * {g}) = #S := by
  refine (card_bij (fun s _ ↦ s * g) (fun s hs ↦ mul_mem_mul hs (mem_singleton_self g))
    (fun _ _ _ _ h ↦ mul_right_cancel h) ?_).symm
  intro w hw
  obtain ⟨s, hs, u, hu, rfl⟩ := mem_mul.mp hw
  rw [mem_singleton.mp hu]
  exact ⟨s, hs, rfl⟩

/-- Parameter positivity and lower bounds for comparable sets `A, B` with `S ⊆ A` nonempty. -/
@[to_additive]
private lemma comparable_mul_params_bounds {S A B : Finset G} {α β γ : ℝ}
    (hS_ne : S.Nonempty) (hSA : S ⊆ A)
    (hAB : (#(A * B) : ℝ) ≤ α * (#A : ℝ))
    (hAbB : ∀ b ∈ B, (#(A * {b} * B) : ℝ) ≤ β * (#A : ℝ))
    (hA_le_B : (#A : ℝ) ≤ γ * (#B : ℝ)) :
    B.Nonempty ∧ 1 ≤ α ∧ 1 ≤ β ∧ 0 < γ := by
  have hA_ne : A.Nonempty := hS_ne.mono hSA
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr (Finset.card_pos.mpr hA_ne)
  have hB_ne : B.Nonempty := by
    by_contra hBe
    rw [not_nonempty_iff_eq_empty] at hBe
    subst hBe
    simp only [card_empty, Nat.cast_zero, mul_zero] at hA_le_B
    linarith
  have hB_pos : (0 : ℝ) < #B := Nat.cast_pos.mpr (Finset.card_pos.mpr hB_ne)
  have hγ_pos : 0 < γ :=
    (mul_pos_iff_of_pos_right hB_pos).mp (lt_of_lt_of_le hA_pos hA_le_B)
  have hα_ge : 1 ≤ α := by
    have ⟨b₀, hb₀⟩ := hB_ne
    have hsub : A * {b₀} ⊆ A * B := mul_subset_mul Subset.rfl (singleton_subset_iff.mpr hb₀)
    have hle : (#A : ℝ) ≤ α * (#A : ℝ) := by
      calc
        (#A : ℝ) = (#(A * {b₀}) : ℝ) := by rw [card_singleton_mul_right_eq']
        _ ≤ (#(A * B) : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
        _ ≤ α * (#A : ℝ) := hAB
    exact (le_mul_iff_one_le_left hA_pos).mp hle
  have hβ_ge : 1 ≤ β := by
    have ⟨b₀, hb₀⟩ := hB_ne
    have hsub : A * {b₀ * b₀} ⊆ A * {b₀} * B := by
      intro w hw
      obtain ⟨a, ha, u, hu, rfl⟩ := mem_mul.mp hw
      rw [mem_singleton.mp hu, ← mul_assoc]
      exact mul_mem_mul (mul_mem_mul ha (mem_singleton_self b₀)) hb₀
    have hle : (#A : ℝ) ≤ β * (#A : ℝ) := by
      calc
        (#A : ℝ) = (#(A * {b₀ * b₀}) : ℝ) := by rw [card_singleton_mul_right_eq']
        _ ≤ (#(A * {b₀} * B) : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
        _ ≤ β * (#A : ℝ) := hAbB b₀ hb₀
    exact (le_mul_iff_one_le_left hA_pos).mp hle
  exact ⟨hB_ne, hα_ge, hβ_ge, hγ_pos⟩

/-- Generic triple-product bound from a cover `B ⊆ W⁻¹ * W * T` and a four-fold bound on
`S * W⁻¹ * W * S⁻¹`. -/
@[to_additive]
private lemma card_mul_mul_self_le_of_cover {S W T B : Finset G} {C₁ C₂ : ℝ}
    (hS_ne : S.Nonempty) (hC₁ : 0 ≤ C₁) (hcov : B ⊆ W⁻¹ * W * T)
    (h4 : (#(S * W⁻¹ * W * S⁻¹) : ℝ) ≤ C₁ * (#S : ℝ))
    (hSTB : (#(S * T * B) : ℝ) ≤ C₂) :
    (#(S * B * B) : ℝ) ≤ C₁ * C₂ := by
  have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr (Finset.card_pos.mpr hS_ne)
  have hsub : S * B * B ⊆ (S * W⁻¹ * W) * (T * B) := by
    have h1 : S * B * B ⊆ S * (W⁻¹ * W * T) * B :=
      mul_subset_mul (mul_subset_mul Subset.rfl hcov) Subset.rfl
    simpa [mul_assoc] using h1
  have htri_nat := card_mul_card_mul_le_card_mul_inv_mul_card_mul S (S * W⁻¹ * W) (T * B)
  have hmul : (#S : ℝ) * (#(S * B * B) : ℝ) ≤ (#S : ℝ) * (C₁ * C₂) := by
    calc
      (#S : ℝ) * (#(S * B * B) : ℝ)
        ≤ (#S : ℝ) * (#((S * W⁻¹ * W) * (T * B)) : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) hS_pos.le
      _ ≤ (#(S * W⁻¹ * W * S⁻¹) : ℝ) * (#(S * (T * B)) : ℝ) := by exact_mod_cast htri_nat
      _ = (#(S * W⁻¹ * W * S⁻¹) : ℝ) * (#(S * T * B) : ℝ) := by rw [mul_assoc S T B]
      _ ≤ (C₁ * (#S : ℝ)) * C₂ :=
          mul_le_mul h4 hSTB (Nat.cast_nonneg _) (mul_nonneg hC₁ (Nat.cast_nonneg _))
      _ = (#S : ℝ) * (C₁ * C₂) := by ring
  exact le_of_mul_le_mul_left hmul hS_pos

/-- Generic three-step Ruzsa-triangle inductive step `S * B ^ (m + 1)` from a cover
`B ⊆ W⁻¹ * W * T`. -/
@[to_additive]
private lemma card_mul_pow_succ_le_of_cover {S W T B : Finset G} {C₁ C₂ α : ℝ}
    (hS_ne : S.Nonempty) (hB_ne : B.Nonempty) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hcov : B ⊆ W⁻¹ * W * T)
    (h4 : (#(S * W⁻¹ * W * S⁻¹) : ℝ) ≤ C₁ * (#S : ℝ))
    (hSTB_B : (#(S * T * B) : ℝ) ≤ C₂ * (#B : ℝ))
    (hSB : (#(S * B) : ℝ) ≤ α * (#S : ℝ))
    (m : ℕ) :
    (#(S * B ^ (m + 1)) : ℝ) ≤ C₁ * C₂ * α * (#(S * B ^ m) : ℝ) := by
  have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr (Finset.card_pos.mpr hS_ne)
  have hB_pos : (0 : ℝ) < #B := Nat.cast_pos.mpr (Finset.card_pos.mpr hB_ne)
  have hdecomp : S * B ^ (m + 1) = S * B * B ^ m := by
    rw [pow_succ', mul_assoc]
  have hsub : S * B ^ (m + 1) ⊆ (S * W⁻¹ * W) * (T * B ^ m) := by
    rw [hdecomp]
    have h1 : S * B * B ^ m ⊆ S * (W⁻¹ * W * T) * B ^ m :=
      mul_subset_mul (mul_subset_mul Subset.rfl hcov) Subset.rfl
    simpa [mul_assoc] using h1
  have h1_nat := card_mul_card_mul_le_card_mul_inv_mul_card_mul S (S * W⁻¹ * W) (T * B ^ m)
  have h1_mul : (#S : ℝ) * (#(S * B ^ (m + 1)) : ℝ) ≤
      (#S : ℝ) * (C₁ * (#(S * T * B ^ m) : ℝ)) := by
    calc
      (#S : ℝ) * (#(S * B ^ (m + 1)) : ℝ)
        ≤ (#S : ℝ) * (#((S * W⁻¹ * W) * (T * B ^ m)) : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) hS_pos.le
      _ ≤ (#(S * W⁻¹ * W * S⁻¹) : ℝ) * (#(S * (T * B ^ m)) : ℝ) := by exact_mod_cast h1_nat
      _ = (#(S * W⁻¹ * W * S⁻¹) : ℝ) * (#(S * T * B ^ m) : ℝ) := by rw [mul_assoc S T]
      _ ≤ (C₁ * (#S : ℝ)) * (#(S * T * B ^ m) : ℝ) :=
          mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)
      _ = (#S : ℝ) * (C₁ * (#(S * T * B ^ m) : ℝ)) := by ring
  have h1 : (#(S * B ^ (m + 1)) : ℝ) ≤ C₁ * (#(S * T * B ^ m) : ℝ) :=
    le_of_mul_le_mul_left h1_mul hS_pos
  have h2_nat := card_mul_card_mul_le_card_mul_inv_mul_card_mul B⁻¹ (S * T) (B ^ m)
  rw [card_inv, inv_inv] at h2_nat
  have h2_mul : (#B : ℝ) * (#(S * T * B ^ m) : ℝ) ≤
      (#B : ℝ) * (C₂ * (#(B⁻¹ * B ^ m) : ℝ)) := by
    calc
      (#B : ℝ) * (#(S * T * B ^ m) : ℝ)
        ≤ (#(S * T * B) : ℝ) * (#(B⁻¹ * B ^ m) : ℝ) := by exact_mod_cast h2_nat
      _ ≤ (C₂ * (#B : ℝ)) * (#(B⁻¹ * B ^ m) : ℝ) :=
          mul_le_mul_of_nonneg_right hSTB_B (Nat.cast_nonneg _)
      _ = (#B : ℝ) * (C₂ * (#(B⁻¹ * B ^ m) : ℝ)) := by ring
  have h2 : (#(S * T * B ^ m) : ℝ) ≤ C₂ * (#(B⁻¹ * B ^ m) : ℝ) :=
    le_of_mul_le_mul_left h2_mul hB_pos
  have h3_nat := card_mul_card_mul_le_card_mul_inv_mul_card_mul S B⁻¹ (B ^ m)
  have hBinvSinv : #(B⁻¹ * S⁻¹) = #(S * B) := by
    rw [← mul_inv_rev, card_inv]
  rw [hBinvSinv] at h3_nat
  have h3_mul : (#S : ℝ) * (#(B⁻¹ * B ^ m) : ℝ) ≤
      (#S : ℝ) * (α * (#(S * B ^ m) : ℝ)) := by
    calc
      (#S : ℝ) * (#(B⁻¹ * B ^ m) : ℝ)
        ≤ (#(S * B) : ℝ) * (#(S * B ^ m) : ℝ) := by exact_mod_cast h3_nat
      _ ≤ (α * (#S : ℝ)) * (#(S * B ^ m) : ℝ) :=
          mul_le_mul_of_nonneg_right hSB (Nat.cast_nonneg _)
      _ = (#S : ℝ) * (α * (#(S * B ^ m) : ℝ)) := by ring
  have h3 : (#(B⁻¹ * B ^ m) : ℝ) ≤ α * (#(S * B ^ m) : ℝ) :=
    le_of_mul_le_mul_left h3_mul hS_pos
  calc
    (#(S * B ^ (m + 1)) : ℝ) ≤ C₁ * (#(S * T * B ^ m) : ℝ) := h1
    _ ≤ C₁ * (C₂ * (#(B⁻¹ * B ^ m) : ℝ)) := mul_le_mul_of_nonneg_left h2 hC₁
    _ ≤ C₁ * (C₂ * (α * (#(S * B ^ m) : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hC₂) hC₁
    _ = C₁ * C₂ * α * (#(S * B ^ m) : ℝ) := by ring

/-- Inductive accumulation from `h = 2` to arbitrary `h > 1` given a constant multiplicative step
bound `R ≥ 0`. -/
@[to_additive]
private lemma card_mul_pow_le_of_step {S B : Finset G} {C₀ R : ℝ}
    (hR : 0 ≤ R)
    (hbase : (#(S * B * B) : ℝ) ≤ C₀ * (#S : ℝ))
    (hstep : ∀ m : ℕ, 2 ≤ m → (#(S * B ^ (m + 1)) : ℝ) ≤ R * (#(S * B ^ m) : ℝ))
    {h : ℕ} (hh : 1 < h) :
    (#(S * B ^ h) : ℝ) ≤ C₀ * R ^ (h - 2) * (#S : ℝ) := by
  have hh2 : 2 ≤ h := Nat.succ_le_of_lt hh
  clear hh
  induction h, hh2 using Nat.le_induction with
  | base =>
    have hp2 : S * B ^ 2 = S * B * B := by rw [sq, mul_assoc]
    rw [hp2, Nat.sub_self, pow_zero, mul_one]
    exact hbase
  | succ m hm ih =>
    have hexp : m - 2 + 1 = m + 1 - 2 := by omega
    calc
      (#(S * B ^ (m + 1)) : ℝ) ≤ R * (#(S * B ^ m) : ℝ) := hstep m hm
      _ ≤ R * (C₀ * R ^ (m - 2) * (#S : ℝ)) := mul_le_mul_of_nonneg_left ih hR
      _ = C₀ * (R ^ (m - 2) * R) * (#S : ℝ) := by ring
      _ = C₀ * R ^ (m + 1 - 2) * (#S : ℝ) := by rw [← pow_succ, hexp]

/-- Multiplicative-energy pigeonhole lemma: if `S` and `B` are nonempty and `#(S * B) ≤ α * #S`,
then there exist `s₂ ∈ S` and `b₁ ∈ B` such that `B_* = {b₂ ∈ B | s₂ * b₂ * b₁⁻¹ ∈ S}` satisfies
`#B ≤ α * #B_*`. -/
@[to_additive]
private lemma exists_dense_mul_translate_subset {S B : Finset G} {α : ℝ}
    (hS : S.Nonempty) (hB : B.Nonempty) (hSB : (#(S * B) : ℝ) ≤ α * (#S : ℝ)) :
    ∃ s₂ ∈ S, ∃ b₁ ∈ B,
      (#B : ℝ) ≤ α * (#(B.filter fun b₂ ↦ s₂ * b₂ * b₁⁻¹ ∈ S) : ℝ) := by
  let r : G → ℕ := fun u ↦ #((S ×ˢ B).filter fun p ↦ p.1 * p.2 = u)
  have hr_sum : ∑ u ∈ S * B, r u = #S * #B := by
    have hpart : S ×ˢ B = (S * B).biUnion fun u ↦ (S ×ˢ B).filter fun p ↦ p.1 * p.2 = u := by
      ext ⟨s, b⟩
      simp only [mem_biUnion, mem_filter, mem_product]
      constructor
      · rintro ⟨hs, hb⟩
        exact ⟨s * b, mul_mem_mul hs hb, ⟨hs, hb⟩, rfl⟩
      · rintro ⟨_, _, ⟨hs, hb⟩, _⟩
        exact ⟨hs, hb⟩
    have hcard_eq : #(S ×ˢ B) = ∑ u ∈ S * B, r u := by
      rw [hpart, card_biUnion]
      intro u₁ _ u₂ _ hne w hw₁ hw₂ p hp
      have h1 := (mem_filter.mp (hw₁ hp)).2
      have h2 := (mem_filter.mp (hw₂ hp)).2
      exact (hne (h1.symm.trans h2)).elim
    rw [← hcard_eq, card_product]
  let Q : Finset ((G × G) × (G × G)) :=
    ((S ×ˢ B) ×ˢ (S ×ˢ B)).filter fun pq ↦ pq.1.1 * pq.1.2 = pq.2.1 * pq.2.2
  have hQ_eq_sum_sq : #Q = ∑ u ∈ S * B, (r u) ^ 2 := by
    have hpart : Q = (S * B).biUnion fun u ↦
        (((S ×ˢ B).filter fun p ↦ p.1 * p.2 = u) ×ˢ
          ((S ×ˢ B).filter fun q ↦ q.1 * q.2 = u)) := by
      ext ⟨p, q⟩
      simp only [Q, mem_filter, mem_product, mem_biUnion]
      constructor
      · rintro ⟨⟨⟨hpS, hpB⟩, ⟨hqS, hqB⟩⟩, hpq⟩
        exact ⟨p.1 * p.2, mul_mem_mul hpS hpB, ⟨⟨hpS, hpB⟩, rfl⟩, ⟨⟨hqS, hqB⟩, hpq.symm⟩⟩
      · rintro ⟨u, _, ⟨⟨hpS, hpB⟩, hpu⟩, ⟨⟨hqS, hqB⟩, hqu⟩⟩
        exact ⟨⟨⟨hpS, hpB⟩, ⟨hqS, hqB⟩⟩, hpu.trans hqu.symm⟩
    rw [hpart, card_biUnion]
    · refine sum_congr rfl fun u _ ↦ ?_
      rw [card_product, sq]
    · intro u₁ _ u₂ _ hne w hw₁ hw₂ pq hpq
      have h1 := (mem_filter.mp (mem_product.mp (hw₁ hpq)).1).2
      have h2 := (mem_filter.mp (mem_product.mp (hw₂ hpq)).1).2
      exact (hne (h1.symm.trans h2)).elim
  have hQ_le_sum : #Q ≤ ∑ sb ∈ S ×ˢ B, #(B.filter fun b₂ ↦ sb.1 * b₂ * sb.2⁻¹ ∈ S) := by
    have hsub : Q ⊆ (S ×ˢ B).biUnion fun sb ↦
        (B.filter fun b₂ ↦ sb.1 * b₂ * sb.2⁻¹ ∈ S).image
          fun b₂ ↦ ((sb.1 * b₂ * sb.2⁻¹, sb.2), (sb.1, b₂)) := by
      intro ⟨⟨s₁, b₁⟩, ⟨s₂, b₂⟩⟩ hpq
      obtain ⟨hprod, heq⟩ := mem_filter.mp hpq
      obtain ⟨hp₁, hp₂⟩ := mem_product.mp hprod
      obtain ⟨hs₁, hb₁⟩ := mem_product.mp hp₁
      obtain ⟨hs₂, hb₂⟩ := mem_product.mp hp₂
      have hs₁_eq : s₂ * b₂ * b₁⁻¹ = s₁ := by
        calc
          s₂ * b₂ * b₁⁻¹ = (s₁ * b₁) * b₁⁻¹ := by rw [heq]
          _ = s₁ := by group
      refine mem_biUnion.mpr ⟨(s₂, b₁), mem_product.mpr ⟨hs₂, hb₁⟩, ?_⟩
      refine mem_image.mpr ⟨b₂, mem_filter.mpr ⟨hb₂, hs₁_eq.symm ▸ hs₁⟩, ?_⟩
      simp [hs₁_eq]
    calc
      #Q ≤ #((S ×ˢ B).biUnion fun sb ↦
          (B.filter fun b₂ ↦ sb.1 * b₂ * sb.2⁻¹ ∈ S).image
            fun b₂ ↦ ((sb.1 * b₂ * sb.2⁻¹, sb.2), (sb.1, b₂))) := card_le_card hsub
      _ ≤ ∑ sb ∈ S ×ˢ B,
            #((B.filter fun b₂ ↦ sb.1 * b₂ * sb.2⁻¹ ∈ S).image
              fun b₂ ↦ ((sb.1 * b₂ * sb.2⁻¹, sb.2), (sb.1, b₂))) := card_biUnion_le
      _ ≤ ∑ sb ∈ S ×ˢ B, #(B.filter fun b₂ ↦ sb.1 * b₂ * sb.2⁻¹ ∈ S) :=
          sum_le_sum fun _ _ ↦ card_image_le
  have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hα_nonneg : 0 ≤ α :=
    nonneg_of_mul_nonneg_left (le_trans (Nat.cast_nonneg _) hSB) hS_pos
  have hcs := sq_sum_le_card_mul_sum_sq (S * B) (fun u ↦ (r u : ℝ))
  have hr_sum_real : (∑ u ∈ S * B, (r u : ℝ)) = (#S : ℝ) * (#B : ℝ) := by
    rw [← Nat.cast_sum, hr_sum, Nat.cast_mul]
  have hQ_real : (∑ u ∈ S * B, (r u : ℝ) ^ 2) = (#Q : ℝ) := by
    have hsq_cast : (∑ u ∈ S * B, (r u : ℝ) ^ 2) = ((∑ u ∈ S * B, (r u) ^ 2 : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [hsq_cast, ← hQ_eq_sum_sq]
  rw [hr_sum_real, hQ_real] at hcs
  have henergy_low : (#S : ℝ) * (#B : ℝ) ^ 2 ≤ α * (#Q : ℝ) := by
    have hmul : (#S : ℝ) * ((#S : ℝ) * (#B : ℝ) ^ 2) ≤ (#S : ℝ) * (α * (#Q : ℝ)) := by
      calc
        (#S : ℝ) * ((#S : ℝ) * (#B : ℝ) ^ 2) = ((#S : ℝ) * (#B : ℝ)) ^ 2 := by ring
        _ ≤ (#(S * B) : ℝ) * (#Q : ℝ) := hcs
        _ ≤ (α * (#S : ℝ)) * (#Q : ℝ) := mul_le_mul_of_nonneg_right hSB (Nat.cast_nonneg _)
        _ = (#S : ℝ) * (α * (#Q : ℝ)) := by ring
    exact le_of_mul_le_mul_left hmul hS_pos
  by_contra! hcontra
  have hsum_lt : ∑ sb ∈ S ×ˢ B, α * (#(B.filter fun b₂ ↦ sb.1 * b₂ * sb.2⁻¹ ∈ S) : ℝ) <
      ∑ _sb ∈ S ×ˢ B, (#B : ℝ) := by
    refine sum_lt_sum_of_nonempty (hS.product hB) fun sb hsb ↦ ?_
    obtain ⟨hs₂, hb₁⟩ := mem_product.mp hsb
    exact hcontra sb.1 hs₂ sb.2 hb₁
  rw [← mul_sum, sum_const, card_product, nsmul_eq_mul, Nat.cast_mul] at hsum_lt
  have hQ_real_le : α * (#Q : ℝ) ≤
      α * ∑ sb ∈ S ×ˢ B, (#(B.filter fun b₂ ↦ sb.1 * b₂ * sb.2⁻¹ ∈ S) : ℝ) := by
    refine mul_le_mul_of_nonneg_left ?_ hα_nonneg
    exact_mod_cast hQ_le_sum
  linarith

/-- Energy-translate extraction: constructs a nonempty `D = B_* * {b₁⁻¹}` satisfying
`#(D * B) ≤ α ^ 2 * (#S / #B) * #D` and `#(D⁻¹ * D) ≤ α ^ 2 * #S`. -/
@[to_additive]
private lemma exists_energy_mul_translate_set {S B : Finset G} {α : ℝ}
    (hS_ne : S.Nonempty) (hB_ne : B.Nonempty) (hα_ge : 1 ≤ α)
    (hSB : (#(S * B) : ℝ) ≤ α * (#S : ℝ)) :
    ∃ D : Finset G, D.Nonempty ∧
      (#(D * B) : ℝ) ≤ (α ^ 2 * ((#S : ℝ) / (#B : ℝ))) * (#D : ℝ) ∧
      (#(D⁻¹ * D) : ℝ) ≤ α ^ 2 * (#S : ℝ) := by
  have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr (Finset.card_pos.mpr hS_ne)
  have hB_pos : (0 : ℝ) < #B := Nat.cast_pos.mpr (Finset.card_pos.mpr hB_ne)
  have hBinvSinv : #(B⁻¹ * S⁻¹) = #(S * B) := by
    rw [← mul_inv_rev, card_inv]
  have hBinvB_nat := card_mul_card_mul_le_card_mul_inv_mul_card_mul S B⁻¹ B
  rw [hBinvSinv] at hBinvB_nat
  have hBinvB_le : (#(B⁻¹ * B) : ℝ) ≤ α ^ 2 * (#S : ℝ) := by
    have hmul : (#S : ℝ) * (#(B⁻¹ * B) : ℝ) ≤ (#S : ℝ) * (α ^ 2 * (#S : ℝ)) := by
      calc
        (#S : ℝ) * (#(B⁻¹ * B) : ℝ) ≤ (#(S * B) : ℝ) * (#(S * B) : ℝ) := by
          exact_mod_cast hBinvB_nat
        _ ≤ (α * (#S : ℝ)) * (α * (#S : ℝ)) :=
            mul_le_mul hSB hSB (Nat.cast_nonneg _)
              (mul_nonneg (by linarith) (Nat.cast_nonneg _))
        _ = (#S : ℝ) * (α ^ 2 * (#S : ℝ)) := by ring
    exact le_of_mul_le_mul_left hmul hS_pos
  obtain ⟨s₂, _, b₁, _, hBstar_ge⟩ := exists_dense_mul_translate_subset hS_ne hB_ne hSB
  let Bstar : Finset G := B.filter fun b₂ ↦ s₂ * b₂ * b₁⁻¹ ∈ S
  let D : Finset G := Bstar * {b₁⁻¹}
  have hD_card : #D = #Bstar := card_singleton_mul_right_eq' Bstar b₁⁻¹
  have hB_le_αD : (#B : ℝ) ≤ α * (#D : ℝ) := by rwa [hD_card]
  have hD_pos : (0 : ℝ) < #D := by
    have h0 : 0 < α * (#D : ℝ) := lt_of_lt_of_le hB_pos hB_le_αD
    exact (mul_pos_iff_of_pos_left (by linarith)).mp h0
  have hD_ne : D.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hD_pos)
  have hs₂D_sub_S : {s₂} * D ⊆ S := by
    intro w hw
    obtain ⟨u, hu, d, hd, rfl⟩ := mem_mul.mp hw
    rw [mem_singleton.mp hu]
    obtain ⟨b₂, hb₂, v, hv, rfl⟩ := mem_mul.mp hd
    rw [mem_singleton.mp hv, ← mul_assoc]
    exact (mem_filter.mp hb₂).2
  let KD : ℝ := α ^ 2 * ((#S : ℝ) / (#B : ℝ))
  have hDB_le : (#(D * B) : ℝ) ≤ KD * (#D : ℝ) := by
    have hsub : {s₂} * (D * B) ⊆ S * B := by
      rw [← mul_assoc]
      exact mul_subset_mul hs₂D_sub_S Subset.rfl
    have hDB_S : (#(D * B) : ℝ) ≤ α * (#S : ℝ) := by
      calc
        (#(D * B) : ℝ) = (#({s₂} * (D * B)) : ℝ) := by rw [card_singleton_mul_left_eq']
        _ ≤ (#(S * B) : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
        _ ≤ α * (#S : ℝ) := hSB
    have hαS_le : α * (#S : ℝ) ≤ KD * (#D : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hB_le_αD
        (show (0 : ℝ) ≤ α * (#S : ℝ) / (#B : ℝ) by positivity)
      have hlhs : (α * (#S : ℝ) / (#B : ℝ)) * (#B : ℝ) = α * (#S : ℝ) :=
        div_mul_cancel₀ _ hB_pos.ne'
      have hrhs : (α * (#S : ℝ) / (#B : ℝ)) * (α * (#D : ℝ)) = KD * (#D : ℝ) := by
        dsimp [KD]
        ring
      linarith
    exact le_trans hDB_S hαS_le
  have hDinvD_le : (#(D⁻¹ * D) : ℝ) ≤ α ^ 2 * (#S : ℝ) := by
    have hsub : D⁻¹ * D ⊆ {b₁} * (B⁻¹ * B) * {b₁⁻¹} := by
      intro w hw
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hw
      obtain ⟨d₁, hd₁, rfl⟩ := mem_inv.mp hx
      obtain ⟨c₁, hc₁, u₁, hu₁, rfl⟩ := mem_mul.mp hd₁
      obtain ⟨c₂, hc₂, u₂, hu₂, rfl⟩ := mem_mul.mp hy
      rw [mem_singleton.mp hu₁, mem_singleton.mp hu₂]
      have hc₁B : c₁⁻¹ ∈ B⁻¹ := mem_inv.mpr ⟨c₁, filter_subset _ B hc₁, rfl⟩
      have hc₂B : c₂ ∈ B := filter_subset _ B hc₂
      have heq : (c₁ * b₁⁻¹)⁻¹ * (c₂ * b₁⁻¹) = b₁ * (c₁⁻¹ * c₂) * b₁⁻¹ := by group
      rw [heq]
      exact mul_mem_mul (mul_mem_mul (mem_singleton_self b₁) (mul_mem_mul hc₁B hc₂B))
        (mem_singleton_self b₁⁻¹)
    have hcard_conj : #({b₁} * (B⁻¹ * B) * {b₁⁻¹}) = #(B⁻¹ * B) := by
      rw [card_singleton_mul_right_eq', card_singleton_mul_left_eq']
    calc
      (#(D⁻¹ * D) : ℝ) ≤ (#({b₁} * (B⁻¹ * B) * {b₁⁻¹}) : ℝ) :=
          Nat.cast_le.mpr (card_le_card hsub)
      _ = (#(B⁻¹ * B) : ℝ) := by rw [hcard_conj]
      _ ≤ α ^ 2 * (#S : ℝ) := hBinvB_le
  exact ⟨D, hD_ne, hDB_le, hDinvD_le⟩

/-- Core unconditional energy-translate cover bounds for comparable sets: produces `W, T ⊆ G` with
`T ⊆ B`, `B ⊆ W⁻¹ * W * T`, `#(S * W⁻¹ * W * S⁻¹) ≤ α ^ 8 * γ ^ 4 * #S`,
`#(S * T * B) ≤ α ^ 2 * β * γ * #S`, and `#(S * T * B) ≤ α ^ 2 * β * γ ^ 2 * #B`. -/
@[to_additive]
private lemma exists_unconditional_mul_cover_bounds {S A B : Finset G} {α β γ : ℝ}
    (hS_ne : S.Nonempty) (hS : IsSubsetMinimalMulGrowth S A B)
    (hAB : (#(A * B) : ℝ) ≤ α * (#A : ℝ))
    (hAbB : ∀ b ∈ B, (#(A * {b} * B) : ℝ) ≤ β * (#A : ℝ))
    (hA_le_B : (#A : ℝ) ≤ γ * (#B : ℝ)) :
    B.Nonempty ∧ 1 ≤ α ∧ 1 ≤ β ∧ 0 < γ ∧
      ∃ W T : Finset G, T ⊆ B ∧ B ⊆ W⁻¹ * W * T ∧
        (#(S * W⁻¹ * W * S⁻¹) : ℝ) ≤ α ^ 8 * γ ^ 4 * (#S : ℝ) ∧
        (#(S * T * B) : ℝ) ≤ α ^ 2 * β * γ * (#S : ℝ) ∧
        (#(S * T * B) : ℝ) ≤ α ^ 2 * β * γ ^ 2 * (#B : ℝ) := by
  obtain ⟨hB_ne, hα_ge, hβ_ge, hγ_pos⟩ :=
    comparable_mul_params_bounds hS_ne hS.subset hAB hAbB hA_le_B
  have hB_pos : (0 : ℝ) < #B := Nat.cast_pos.mpr (Finset.card_pos.mpr hB_ne)
  have hSB : (#(S * B) : ℝ) ≤ α * (#S : ℝ) := hS.card_mul_le_of_le hAB
  have hS_div_B : (#S : ℝ) / (#B : ℝ) ≤ γ :=
    (div_le_iff₀ hB_pos).mpr (le_trans (Nat.cast_le.mpr (card_le_card hS.subset)) hA_le_B)
  have hA_div_B : (#A : ℝ) / (#B : ℝ) ≤ γ := (div_le_iff₀ hB_pos).mpr hA_le_B
  obtain ⟨D, hD_ne, hDB_le, hDinvD_le⟩ :=
    exists_energy_mul_translate_set hS_ne hB_ne hα_ge hSB
  let KD : ℝ := α ^ 2 * ((#S : ℝ) / (#B : ℝ))
  have hKD_nonneg : 0 ≤ KD := by positivity
  obtain ⟨W, hW_ne, hW_min⟩ := exists_nonempty_isSubsetMinimalMulGrowth hD_ne B
  have hWB : (#(W * B) : ℝ) ≤ KD * (#W : ℝ) := hW_min.card_mul_le_of_le hDB_le
  obtain ⟨T, hTB, hTK, hcov⟩ := exists_subset_card_le_and_subset_inv_mul_mul hW_ne hWB
  have hWinvW_le : (#(W⁻¹ * W) : ℝ) ≤ α ^ 2 * (#S : ℝ) := by
    have hinv_sub : W⁻¹ ⊆ D⁻¹ := by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := mem_inv.mp hw
      exact mem_inv.mpr ⟨x, hW_min.subset hx, rfl⟩
    exact le_trans (Nat.cast_le.mpr (card_le_card (mul_subset_mul hinv_sub hW_min.subset)))
      hDinvD_le
  have hBinvSinv : #(B⁻¹ * S⁻¹) = #(S * B) := by
    rw [← mul_inv_rev, card_inv]
  have hSWW_nat := card_mul_card_mul_le_card_mul_inv_mul_card_mul B⁻¹ S (W⁻¹ * W)
  have hinv_WWB : #(B⁻¹ * (W⁻¹ * W)) = #(W⁻¹ * W * B) := by
    have heq : (W⁻¹ * W * B)⁻¹ = B⁻¹ * (W⁻¹ * W) := by simp [mul_inv_rev]
    rw [← card_inv (W⁻¹ * W * B), heq]
  have hassoc_SWW : S * (W⁻¹ * W) = S * W⁻¹ * W := by simp [mul_assoc]
  rw [card_inv, inv_inv, hinv_WWB, hassoc_SWW] at hSWW_nat
  have hWWB_le : (#(W⁻¹ * W * B) : ℝ) ≤ KD * (α ^ 2 * (#S : ℝ)) :=
    le_trans (hW_min.card_mul_mul_le_of_le hDB_le W⁻¹)
      (mul_le_mul_of_nonneg_left hWinvW_le hKD_nonneg)
  have hSWW_mul : (#B : ℝ) * (#(S * W⁻¹ * W) : ℝ) ≤
      (α * (#S : ℝ)) * (KD * (α ^ 2 * (#S : ℝ))) :=
    le_trans (by exact_mod_cast hSWW_nat)
      (mul_le_mul hSB hWWB_le (Nat.cast_nonneg _) (by positivity))
  have h4_nat := card_mul_card_mul_le_card_mul_inv_mul_card_mul B⁻¹ (S * W⁻¹ * W) S⁻¹
  rw [card_inv, inv_inv, hBinvSinv] at h4_nat
  have hSWWB_le : (#(S * W⁻¹ * W * B) : ℝ) ≤ KD * (#(S * W⁻¹ * W) : ℝ) :=
    hW_min.card_mul_mul_le_of_le hDB_le (S * W⁻¹)
  have h4_comb : (#B : ℝ) ^ 2 * (#(S * W⁻¹ * W * S⁻¹) : ℝ) ≤
      KD ^ 2 * α ^ 4 * (#S : ℝ) ^ 3 := by
    calc
      (#B : ℝ) ^ 2 * (#(S * W⁻¹ * W * S⁻¹) : ℝ)
        = (#B : ℝ) * ((#B : ℝ) * (#(S * W⁻¹ * W * S⁻¹) : ℝ)) := by ring
      _ ≤ (#B : ℝ) * ((#(S * W⁻¹ * W * B) : ℝ) * (#(S * B) : ℝ)) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast h4_nat) hB_pos.le
      _ ≤ (#B : ℝ) * ((KD * (#(S * W⁻¹ * W) : ℝ)) * (α * (#S : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hSWWB_le hSB (Nat.cast_nonneg _) (by positivity)) hB_pos.le
      _ = (KD * α * (#S : ℝ)) * ((#B : ℝ) * (#(S * W⁻¹ * W) : ℝ)) := by ring
      _ ≤ (KD * α * (#S : ℝ)) * ((α * (#S : ℝ)) * (KD * (α ^ 2 * (#S : ℝ)))) :=
          mul_le_mul_of_nonneg_left hSWW_mul (by positivity)
      _ = KD ^ 2 * α ^ 4 * (#S : ℝ) ^ 3 := by ring
  have h4_div : (#(S * W⁻¹ * W * S⁻¹) : ℝ) ≤ α ^ 8 * γ ^ 4 * (#S : ℝ) := by
    have hdiv := (le_div_iff₀' (pow_pos hB_pos 2)).mpr h4_comb
    have hrew : (KD ^ 2 * α ^ 4 * (#S : ℝ) ^ 3) / (#B : ℝ) ^ 2 =
        α ^ 8 * ((#S : ℝ) / (#B : ℝ)) ^ 4 * (#S : ℝ) := by dsimp [KD]; ring
    rw [hrew] at hdiv
    exact le_trans hdiv (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hS_div_B 4) (by positivity))
      (Nat.cast_nonneg _))
  have hSTB_raw : (#(S * T * B) : ℝ) ≤ KD * β * (#A : ℝ) :=
    le_trans (card_mul_subset_mul_le_of_forall_conj hS.subset hTB hAbB)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTK (by linarith))
        (Nat.cast_nonneg _))
  have hSTB_S : (#(S * T * B) : ℝ) ≤ α ^ 2 * β * γ * (#S : ℝ) := by
    have hrew : KD * β * (#A : ℝ) = α ^ 2 * β * ((#A : ℝ) / (#B : ℝ)) * (#S : ℝ) := by
      dsimp [KD]; ring
    rw [hrew] at hSTB_raw
    exact le_trans hSTB_raw (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA_div_B (by positivity)) (Nat.cast_nonneg _))
  have hSTB_B : (#(S * T * B) : ℝ) ≤ α ^ 2 * β * γ ^ 2 * (#B : ℝ) := by
    have hKD_le : KD ≤ α ^ 2 * γ := mul_le_mul_of_nonneg_left hS_div_B (sq_nonneg α)
    calc
      (#(S * T * B) : ℝ) ≤ KD * β * (#A : ℝ) := hSTB_raw
      _ ≤ (α ^ 2 * γ) * β * (γ * (#B : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hKD_le (by linarith))
            hA_le_B (Nat.cast_nonneg _) (by positivity)
      _ = α ^ 2 * β * γ ^ 2 * (#B : ℝ) := by ring
  exact ⟨hB_ne, hα_ge, hβ_ge, hγ_pos, W, T, hTB, hcov, h4_div, hSTB_S, hSTB_B⟩

/-- Direct symmetric cover bounds for comparable sets under `#(S⁻¹ * S) ≤ #(S * S⁻¹)`. -/
@[to_additive]
private lemma exists_symmetric_mul_cover_bounds {S A B : Finset G} {α β γ : ℝ}
    (hS_ne : S.Nonempty) (hS : IsSubsetMinimalMulGrowth S A B)
    (hAB : (#(A * B) : ℝ) ≤ α * (#A : ℝ))
    (hAbB : ∀ b ∈ B, (#(A * {b} * B) : ℝ) ≤ β * (#A : ℝ))
    (hA_le_B : (#A : ℝ) ≤ γ * (#B : ℝ))
    (hsym : #(S⁻¹ * S) ≤ #(S * S⁻¹)) :
    B.Nonempty ∧ 1 ≤ α ∧ 1 ≤ β ∧ 0 < γ ∧
      ∃ T : Finset G, T ⊆ B ∧ B ⊆ S⁻¹ * S * T ∧
        (#(S * S⁻¹ * S * S⁻¹) : ℝ) ≤ α ^ 6 * γ ^ 2 * ((#S : ℝ) / (#B : ℝ)) * (#S : ℝ) ∧
        (#(S * S⁻¹ * S * S⁻¹) : ℝ) ≤ α ^ 6 * γ ^ 3 * (#S : ℝ) ∧
        (#(S * T * B) : ℝ) ≤ α * β * (#A : ℝ) ∧
        (#(S * T * B) : ℝ) ≤ α * β * γ * (#B : ℝ) ∧
        (#A : ℝ) / (#B : ℝ) ≤ γ := by
  obtain ⟨hB_ne, hα_ge, hβ_ge, hγ_pos⟩ :=
    comparable_mul_params_bounds hS_ne hS.subset hAB hAbB hA_le_B
  have hB_pos : (0 : ℝ) < #B := Nat.cast_pos.mpr (Finset.card_pos.mpr hB_ne)
  have hSB : (#(S * B) : ℝ) ≤ α * (#S : ℝ) := hS.card_mul_le_of_le hAB
  have hCSB : ∀ C : Finset G, (#(C * S * B) : ℝ) ≤ α * (#(C * S) : ℝ) :=
    hS.card_mul_mul_le_of_le hAB
  obtain ⟨T, hTB, hTK, hcov⟩ := exists_subset_card_le_and_subset_inv_mul_mul hS_ne hSB
  have h4 := card_mul_inv_mul_inv_le_of_card_inv_mul_le hB_ne hCSB hsym
  have hS_div_B : (#S : ℝ) / (#B : ℝ) ≤ γ :=
    (div_le_iff₀ hB_pos).mpr (le_trans (Nat.cast_le.mpr (card_le_card hS.subset)) hA_le_B)
  have hA_div_B : (#A : ℝ) / (#B : ℝ) ≤ γ := (div_le_iff₀ hB_pos).mpr hA_le_B
  have h4_g2 :
      (#(S * S⁻¹ * S * S⁻¹) : ℝ) ≤ α ^ 6 * γ ^ 2 * ((#S : ℝ) / (#B : ℝ)) * (#S : ℝ) := by
    have hsq : ((#S : ℝ) / (#B : ℝ)) ^ 2 ≤ γ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hS_div_B 2
    calc
      (#(S * S⁻¹ * S * S⁻¹) : ℝ)
        ≤ α ^ 6 * ((#S : ℝ) / (#B : ℝ)) ^ 3 * (#S : ℝ) := h4
      _ = α ^ 6 * ((#S : ℝ) / (#B : ℝ)) ^ 2 * (((#S : ℝ) / (#B : ℝ)) * (#S : ℝ)) := by ring
      _ ≤ α ^ 6 * γ ^ 2 * (((#S : ℝ) / (#B : ℝ)) * (#S : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq (pow_nonneg (by linarith) 6)) (by positivity)
      _ = α ^ 6 * γ ^ 2 * ((#S : ℝ) / (#B : ℝ)) * (#S : ℝ) := by ring
  have h4_g3 : (#(S * S⁻¹ * S * S⁻¹) : ℝ) ≤ α ^ 6 * γ ^ 3 * (#S : ℝ) := by
    have h3 : ((#S : ℝ) / (#B : ℝ)) ^ 3 ≤ γ ^ 3 :=
      pow_le_pow_left₀ (by positivity) hS_div_B 3
    exact le_trans h4 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h3 (pow_nonneg (by linarith) 6)) (Nat.cast_nonneg _))
  have hSTB : (#(S * T * B) : ℝ) ≤ α * β * (#A : ℝ) :=
    le_trans (card_mul_subset_mul_le_of_forall_conj hS.subset hTB hAbB)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTK (by linarith))
        (Nat.cast_nonneg _))
  have hSTB_B : (#(S * T * B) : ℝ) ≤ α * β * γ * (#B : ℝ) := by
    calc
      (#(S * T * B) : ℝ) ≤ α * β * (#A : ℝ) := hSTB
      _ ≤ α * β * (γ * (#B : ℝ)) := mul_le_mul_of_nonneg_left hA_le_B (by positivity)
      _ = α * β * γ * (#B : ℝ) := by ring
  exact ⟨hB_ne, hα_ge, hβ_ge, hγ_pos, T, hTB, hcov, h4_g2, h4_g3, hSTB, hSTB_B, hA_div_B⟩

/-- **Unconditional comparable-set triple-product theorem**: in any (not necessarily abelian) group,
if `S` is a minimal-growth subset of `A` with respect to `B` and `(1)` `#(A * B) ≤ α * #A`, `(2)`
`∀ b ∈ B, #(A * {b} * B) ≤ β * #A`, `(3)` `#A ≤ γ * #B`, then
`#(S * B * B) ≤ α ^ 10 * β * γ ^ 5 * #S`. -/
@[to_additive]
theorem IsSubsetMinimalMulGrowth.card_mul_mul_self_le_ten_of_forall_conj
    {S A B : Finset G} {α β γ : ℝ}
    (hS : IsSubsetMinimalMulGrowth S A B)
    (hAB : (#(A * B) : ℝ) ≤ α * (#A : ℝ))
    (hAbB : ∀ b ∈ B, (#(A * {b} * B) : ℝ) ≤ β * (#A : ℝ))
    (hA_le_B : (#A : ℝ) ≤ γ * (#B : ℝ)) :
    (#(S * B * B) : ℝ) ≤ α ^ 10 * β * γ ^ 5 * (#S : ℝ) := by
  obtain rfl | hS_ne := S.eq_empty_or_nonempty
  · simp
  · obtain ⟨_, hα_ge, _, hγ_pos, W, T, _, hcov, h4_div, hSTB_S, _⟩ :=
      exists_unconditional_mul_cover_bounds hS_ne hS hAB hAbB hA_le_B
    have h := card_mul_mul_self_le_of_cover hS_ne (by positivity) hcov h4_div hSTB_S
    linarith [show α ^ 8 * γ ^ 4 * (α ^ 2 * β * γ * (#S : ℝ)) =
      α ^ 10 * β * γ ^ 5 * (#S : ℝ) by ring]

/-- **Unconditional comparable-set higher-power theorem**: for any minimal-growth subset `S` of `A`
with respect to `B` and any `h > 1`,
`#(S * B ^ h) ≤ α ^ (11 * h - 12) * β ^ (h - 1) * γ ^ (6 * h - 7) * #S`. -/
@[to_additive]
theorem IsSubsetMinimalMulGrowth.card_mul_pow_le_eleven_of_forall_conj
    {S A B : Finset G} {α β γ : ℝ}
    (hS : IsSubsetMinimalMulGrowth S A B)
    (hAB : (#(A * B) : ℝ) ≤ α * (#A : ℝ))
    (hAbB : ∀ b ∈ B, (#(A * {b} * B) : ℝ) ≤ β * (#A : ℝ))
    (hA_le_B : (#A : ℝ) ≤ γ * (#B : ℝ))
    {h : ℕ} (hh : 1 < h) :
    (#(S * B ^ h) : ℝ) ≤
      α ^ (11 * h - 12) * β ^ (h - 1) * γ ^ (6 * h - 7) * (#S : ℝ) := by
  obtain rfl | hS_ne := S.eq_empty_or_nonempty
  · simp
  · obtain ⟨hB_ne, hα_ge, hβ_ge, hγ_pos, W, T, _, hcov, h4_div, _, hSTB_B⟩ :=
      exists_unconditional_mul_cover_bounds hS_ne hS hAB hAbB hA_le_B
    have hSB : (#(S * B) : ℝ) ≤ α * (#S : ℝ) := hS.card_mul_le_of_le hAB
    have hstep : ∀ m : ℕ, 2 ≤ m →
        (#(S * B ^ (m + 1)) : ℝ) ≤ α ^ 11 * β * γ ^ 6 * (#(S * B ^ m) : ℝ) := by
      intro m _
      have hs := card_mul_pow_succ_le_of_cover hS_ne hB_ne (by positivity) (by positivity)
        hcov h4_div hSTB_B hSB m
      linarith [show α ^ 8 * γ ^ 4 * (α ^ 2 * β * γ ^ 2) * α * (#(S * B ^ m) : ℝ) =
        α ^ 11 * β * γ ^ 6 * (#(S * B ^ m) : ℝ) by ring]
    have hacc := card_mul_pow_le_of_step (by positivity)
      (hS.card_mul_mul_self_le_ten_of_forall_conj hAB hAbB hA_le_B) hstep hh
    have hcoef : α ^ 10 * β * γ ^ 5 * (α ^ 11 * β * γ ^ 6) ^ (h - 2) =
        α ^ (11 * h - 12) * β ^ (h - 1) * γ ^ (6 * h - 7) := by
      simpa only [pow_one, show 10 + 11 * (h - 2) = 11 * h - 12 by omega,
        show 1 + 1 * (h - 2) = h - 1 by omega, show 5 + 6 * (h - 2) = 6 * h - 7 by omega] using
        (mul_pow_triple_eq (α := α) (β := β) (γ := γ)
          (a₀ := 10) (b₀ := 1) (c₀ := 5) (a₁ := 11) (b₁ := 1) (c₁ := 6) (k := h - 2))
    rwa [hcoef] at hacc

/-- **Unconditional comparable-set existential Plünnecke theorem**: if `A` is nonempty and
`(1)` `#(A * B) ≤ α * #A`, `(2)` `∀ b ∈ B, #(A * {b} * B) ≤ β * #A`, `(3)` `#A ≤ γ * #B`, then
there exists a nonempty `S ⊆ A` such that for all `h > 1`,
`#(S * B ^ h) ≤ α ^ (11 * h - 12) * β ^ (h - 1) * γ ^ (6 * h - 7) * #S`. -/
@[to_additive]
theorem exists_nonempty_forall_card_mul_pow_le_eleven_of_forall_conj {A B : Finset G} {α β γ : ℝ}
    (hA : A.Nonempty)
    (hAB : (#(A * B) : ℝ) ≤ α * (#A : ℝ))
    (hAbB : ∀ b ∈ B, (#(A * {b} * B) : ℝ) ≤ β * (#A : ℝ))
    (hA_le_B : (#A : ℝ) ≤ γ * (#B : ℝ)) :
    ∃ S ⊆ A, S.Nonempty ∧ ∀ h : ℕ, 1 < h →
      (#(S * B ^ h) : ℝ) ≤ α ^ (11 * h - 12) * β ^ (h - 1) * γ ^ (6 * h - 7) * (#S : ℝ) := by
  obtain ⟨S, hS_ne, hS_min⟩ := exists_nonempty_isSubsetMinimalMulGrowth hA B
  exact ⟨S, hS_min.subset, hS_ne,
    fun _ hh ↦ hS_min.card_mul_pow_le_eleven_of_forall_conj hAB hAbB hA_le_B hh⟩

/-- **Comparable-set triple-product bound under `#(S⁻¹ * S) ≤ #(S * S⁻¹)` (`α ^ 7 * β * γ ^ 3`)**:
when `#(S⁻¹ * S) ≤ #(S * S⁻¹)` holds, Petridis's formula
`#(S * B * B) ≤ α ^ 7 * β * γ ^ 3 * #S` follows directly from
`PaperLib.Finset.card_mul_inv_mul_inv_le_of_card_inv_mul_le`. -/
@[to_additive]
theorem IsSubsetMinimalMulGrowth.card_mul_mul_self_le_of_card_inv_mul_le
    {S A B : Finset G} {α β γ : ℝ}
    (hS : IsSubsetMinimalMulGrowth S A B)
    (hAB : (#(A * B) : ℝ) ≤ α * (#A : ℝ))
    (hAbB : ∀ b ∈ B, (#(A * {b} * B) : ℝ) ≤ β * (#A : ℝ))
    (hA_le_B : (#A : ℝ) ≤ γ * (#B : ℝ))
    (hsym : #(S⁻¹ * S) ≤ #(S * S⁻¹)) :
    (#(S * B * B) : ℝ) ≤ α ^ 7 * β * γ ^ 3 * (#S : ℝ) := by
  obtain rfl | hS_ne := S.eq_empty_or_nonempty
  · simp
  · obtain ⟨_, hα_ge, hβ_ge, hγ_pos, T, _, hcov, h4_g2, _, hSTB, _, hA_div_B⟩ :=
      exists_symmetric_mul_cover_bounds hS_ne hS hAB hAbB hA_le_B hsym
    calc
      (#(S * B * B) : ℝ)
        ≤ α ^ 6 * γ ^ 2 * ((#S : ℝ) / (#B : ℝ)) * (α * β * (#A : ℝ)) :=
          card_mul_mul_self_le_of_cover hS_ne (by positivity) hcov h4_g2 hSTB
      _ = α ^ 7 * β * γ ^ 2 * ((#A : ℝ) / (#B : ℝ)) * (#S : ℝ) := by ring
      _ ≤ α ^ 7 * β * γ ^ 2 * γ * (#S : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hA_div_B (by positivity)) (Nat.cast_nonneg _)
      _ = α ^ 7 * β * γ ^ 3 * (#S : ℝ) := by ring

/-- **Comparable-set higher-power bound under `#(S⁻¹ * S) ≤ #(S * S⁻¹)` (`α ^ (8 * h - 9)`)**:
when `#(S⁻¹ * S) ≤ #(S * S⁻¹)` holds,
`#(S * B ^ h) ≤ α ^ (8 * h - 9) * β ^ (h - 1) * γ ^ (4 * h - 5) * #S` for all `h > 1`. -/
@[to_additive]
theorem IsSubsetMinimalMulGrowth.card_mul_pow_le_of_card_inv_mul_le
    {S A B : Finset G} {α β γ : ℝ}
    (hS : IsSubsetMinimalMulGrowth S A B)
    (hAB : (#(A * B) : ℝ) ≤ α * (#A : ℝ))
    (hAbB : ∀ b ∈ B, (#(A * {b} * B) : ℝ) ≤ β * (#A : ℝ))
    (hA_le_B : (#A : ℝ) ≤ γ * (#B : ℝ))
    (hsym : #(S⁻¹ * S) ≤ #(S * S⁻¹))
    {h : ℕ} (hh : 1 < h) :
    (#(S * B ^ h) : ℝ) ≤
      α ^ (8 * h - 9) * β ^ (h - 1) * γ ^ (4 * h - 5) * (#S : ℝ) := by
  obtain rfl | hS_ne := S.eq_empty_or_nonempty
  · simp
  · obtain ⟨hB_ne, hα_ge, hβ_ge, hγ_pos, T, _, hcov, _, h4_g3, _, hSTB_B, _⟩ :=
      exists_symmetric_mul_cover_bounds hS_ne hS hAB hAbB hA_le_B hsym
    have hSB : (#(S * B) : ℝ) ≤ α * (#S : ℝ) := hS.card_mul_le_of_le hAB
    have hstep : ∀ m : ℕ, 2 ≤ m →
        (#(S * B ^ (m + 1)) : ℝ) ≤ α ^ 8 * β * γ ^ 4 * (#(S * B ^ m) : ℝ) := by
      intro m _
      have hs := card_mul_pow_succ_le_of_cover hS_ne hB_ne (by positivity) (by positivity)
        hcov h4_g3 hSTB_B hSB m
      linarith [show α ^ 6 * γ ^ 3 * (α * β * γ) * α * (#(S * B ^ m) : ℝ) =
        α ^ 8 * β * γ ^ 4 * (#(S * B ^ m) : ℝ) by ring]
    have hacc := card_mul_pow_le_of_step (by positivity)
      (hS.card_mul_mul_self_le_of_card_inv_mul_le hAB hAbB hA_le_B hsym) hstep hh
    have hcoef : α ^ 7 * β * γ ^ 3 * (α ^ 8 * β * γ ^ 4) ^ (h - 2) =
        α ^ (8 * h - 9) * β ^ (h - 1) * γ ^ (4 * h - 5) := by
      simpa only [pow_one, show 7 + 8 * (h - 2) = 8 * h - 9 by omega,
        show 1 + 1 * (h - 2) = h - 1 by omega, show 3 + 4 * (h - 2) = 4 * h - 5 by omega] using
        (mul_pow_triple_eq (α := α) (β := β) (γ := γ)
          (a₀ := 7) (b₀ := 1) (c₀ := 3) (a₁ := 8) (b₁ := 1) (c₁ := 4) (k := h - 2))
    rwa [hcoef] at hacc

end ComparableSets

end Finset

end PaperLib
