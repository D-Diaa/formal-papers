module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Sumsets and the $(2 + \varepsilon)$ Robust Freiman Structure Theorem

This module defines the robust sumset `PaperLib.AdditiveCombinatorics.robustSumset` associated
with a set of pairs $\Gamma \subseteq G \times G$ in an additive magma $G$, establishes its basic
finitary API and the Cauchy–Davenport / order lower bound $|A +_{A \times A} A| \ge 2|A| - 1$ on
$\mathbb{Z}$, proves unconditionally under standard Lean axioms the $(2 + \varepsilon)$ robust
Freiman structure theorem `PaperLib.AdditiveCombinatorics.robust_freiman_two_add_eps`, and
provides sharpness counterexamples under standard Lean axioms.

## Main declarations

* `PaperLib.AdditiveCombinatorics.robustSumset`,
  `PaperLib.AdditiveCombinatorics.robustSumset_def`,
  `PaperLib.AdditiveCombinatorics.mem_robustSumset_iff`,
  `PaperLib.AdditiveCombinatorics.robustSumset_empty`,
  `PaperLib.AdditiveCombinatorics.robustSumset_mono`,
  `PaperLib.AdditiveCombinatorics.robustSumset_subset_add`,
  `PaperLib.AdditiveCombinatorics.card_robustSumset_le`: the robust sumset
  $\{a + b : (a, b) \in \Gamma\}$ and its fundamental algebraic and cardinality properties.
* `PaperLib.AdditiveCombinatorics.card_robustSumset_full_ge`: unconditional lower bound
  $2|A| - 1 \le |A +_{A \times A} A|$ for any nonempty finite set $A \subset \mathbb{Z}$.
* `PaperLib.AdditiveCombinatorics.robust_freiman_two_add_eps`: unconditional proof of the
  $(2 + \varepsilon)$ robust Freiman structure theorem for dense pair sets
  $\Gamma \subseteq A \times A$ with $|A +_\Gamma A| < (2 + \varepsilon)|A|$.
* `PaperLib.AdditiveCombinatorics.robustSumset_sharpness_empty`,
  `PaperLib.AdditiveCombinatorics.robust_freiman_two_add_eps_sharpness_without_sumset`: explicit
  sharpness counterexamples under standard Lean axioms showing that neither the pair-density
  hypothesis nor the sumset-size bound can be omitted.
-/

public section

namespace PaperLib.AdditiveCombinatorics

open Finset

section RobustSumsetAPI

/-- The robust sumset $A +_\Gamma B = \{a + b : (a, b) \in \Gamma\}$ of a finite set of pairs
$\Gamma \subseteq G \times G$ in an additive magma $G$. -/
@[expose] def robustSumset {G : Type*} [Add G] [DecidableEq G]
    (Γ : Finset (G × G)) : Finset G :=
  Γ.image fun p ↦ p.1 + p.2

/-- Definitional unfolding of `PaperLib.AdditiveCombinatorics.robustSumset`. -/
theorem robustSumset_def {G : Type*} [Add G] [DecidableEq G] (Γ : Finset (G × G)) :
    robustSumset Γ = Γ.image fun p ↦ p.1 + p.2 :=
  rfl

/-- Membership characterization for `PaperLib.AdditiveCombinatorics.robustSumset`. -/
@[grind =]
theorem mem_robustSumset_iff {G : Type*} [Add G] [DecidableEq G]
    {Γ : Finset (G × G)} {s : G} :
    s ∈ robustSumset Γ ↔ ∃ p ∈ Γ, p.1 + p.2 = s := by
  simp [robustSumset]

/-- The robust sumset of the empty pair set is empty. -/
@[simp]
theorem robustSumset_empty {G : Type*} [Add G] [DecidableEq G] :
    robustSumset (∅ : Finset (G × G)) = ∅ := by
  simp [robustSumset]

/-- Monotonicity of `PaperLib.AdditiveCombinatorics.robustSumset` under inclusion of pair
sets. -/
theorem robustSumset_mono {G : Type*} [Add G] [DecidableEq G]
    {Γ₁ Γ₂ : Finset (G × G)} (h : Γ₁ ⊆ Γ₂) :
    robustSumset Γ₁ ⊆ robustSumset Γ₂ :=
  Finset.image_subset_image h

section PointwiseAdd

open scoped Pointwise

/-- If `Γ ⊆ A ×ˢ B`, then `robustSumset Γ` is a subset of the pointwise sumset `A + B`. -/
theorem robustSumset_subset_add {G : Type*} [Add G] [DecidableEq G]
    {Γ : Finset (G × G)} {A B : Finset G} (hΓ : Γ ⊆ A ×ˢ B) :
    robustSumset Γ ⊆ A + B := by
  intro s hs
  obtain ⟨p, hp, rfl⟩ := mem_robustSumset_iff.mp hs
  have hpAB := Finset.mem_product.mp (hΓ hp)
  exact Finset.mem_add.mpr ⟨p.1, hpAB.1, p.2, hpAB.2, rfl⟩

end PointwiseAdd

/-- The cardinality of `robustSumset Γ` is at most `#Γ`. -/
theorem card_robustSumset_le {G : Type*} [Add G] [DecidableEq G] (Γ : Finset (G × G)) :
    #(robustSumset Γ) ≤ #Γ :=
  Finset.card_image_le

/-- For any nonempty finite set `A : Finset ℤ`, the full sumset `robustSumset (A ×ˢ A)` has
cardinality at least `2 * #A - 1`. -/
theorem card_robustSumset_full_ge {A : Finset ℤ} (hA : A.Nonempty) :
    2 * #A - 1 ≤ #(robustSumset (A ×ˢ A)) := by
  let m : ℤ := A.min' hA
  let M : ℤ := A.max' hA
  let S₁ : Finset ℤ := A.image fun a ↦ m + a
  let S₂ : Finset ℤ := A.image fun a ↦ a + M
  have hm_mem : m ∈ A := Finset.min'_mem A hA
  have hM_mem : M ∈ A := Finset.max'_mem A hA
  have hS₁_sub : S₁ ⊆ robustSumset (A ×ˢ A) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact mem_robustSumset_iff.mpr ⟨(m, a), Finset.mem_product.mpr ⟨hm_mem, ha⟩, rfl⟩
  have hS₂_sub : S₂ ⊆ robustSumset (A ×ˢ A) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact mem_robustSumset_iff.mpr ⟨(a, M), Finset.mem_product.mpr ⟨ha, hM_mem⟩, rfl⟩
  have hS₁_card : #S₁ = #A :=
    Finset.card_image_of_injective A fun _ _ h ↦ by omega
  have hS₂_card : #S₂ = #A :=
    Finset.card_image_of_injective A fun _ _ h ↦ by omega
  have hinter_sub : S₁ ∩ S₂ ⊆ ({m + M} : Finset ℤ) := by
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨a₂, ha₂, hsum⟩ := Finset.mem_image.mp hx₂
    have hm_le : m ≤ a₂ := Finset.min'_le A a₂ ha₂
    have ha₁_le : a₁ ≤ M := Finset.le_max' A a₁ ha₁
    have ha₁_eq : a₁ = M := by omega
    rw [ha₁_eq, Finset.mem_singleton]
  have hinter_le : #(S₁ ∩ S₂) ≤ 1 :=
    (Finset.card_le_card hinter_sub).trans_eq (Finset.card_singleton (m + M))
  have hunion_le : #(S₁ ∪ S₂) ≤ #(robustSumset (A ×ˢ A)) :=
    Finset.card_le_card (Finset.union_subset hS₁_sub hS₂_sub)
  have hcard_eq := Finset.card_union_add_card_inter S₁ S₂
  omega

end RobustSumsetAPI

section RobustFreimanTwoAddEps

private lemma natCast_sum {α : Type*} (s : Finset α) (f : α → ℕ) :
    ((∑ x ∈ s, f x : ℕ) : ℝ) = ∑ x ∈ s, (f x : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma card_pair_subset_eq_sum_deg {A : Finset ℤ} {Γ : Finset (ℤ × ℤ)}
    (hΓ_sub : Γ ⊆ A ×ˢ A) :
    #Γ = ∑ x ∈ A, #(A.filter fun y ↦ (x, y) ∈ Γ) := by
  have hcard :
      #(A.sigma fun x ↦ A.filter fun y ↦ (x, y) ∈ Γ) = #Γ := by
    refine Finset.card_bij (fun p _ ↦ (p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_filter] at hp
      exact hp.2.2
    · intro p₁ _ p₂ _ h
      cases p₁
      cases p₂
      cases h
      rfl
    · intro ⟨x, y⟩ hxy
      have hmem := Finset.mem_product.mp (hΓ_sub hxy)
      exact ⟨⟨x, y⟩, Finset.mem_sigma.mpr ⟨hmem.1, Finset.mem_filter.mpr ⟨hmem.2, hxy⟩⟩, rfl⟩
  rw [← hcard, Finset.card_sigma]

private lemma degree_pruning_sdiff_lt {γ : ℝ} (hγ : 0 < γ)
    {A : Finset ℤ} (hA_pos : (0 : ℝ) < (#A : ℝ))
    {Γ : Finset (ℤ × ℤ)} (hΓ_sub : Γ ⊆ A ×ˢ A)
    (hΓ_card : (1 - γ ^ 2) * (#A : ℝ) ^ 2 ≤ (#Γ : ℝ)) :
    (#(A \ A.filter fun x ↦
      (1 - γ) * (#A : ℝ) ≤ (#(A.filter fun y ↦ (x, y) ∈ Γ) : ℝ)) : ℝ) <
      γ * (#A : ℝ) := by
  let deg : ℤ → ℕ := fun x ↦ #(A.filter fun y ↦ (x, y) ∈ Γ)
  let A'' : Finset ℤ := A.filter fun x ↦ (1 - γ) * (#A : ℝ) ≤ (deg x : ℝ)
  change (#(A \ A'') : ℝ) < γ * (#A : ℝ)
  have hA''_sub : A'' ⊆ A := Finset.filter_subset _ _
  by_cases hne : (A \ A'').Nonempty
  · have hsum_deg : #Γ = ∑ x ∈ A, deg x := card_pair_subset_eq_sum_deg hΓ_sub
    have hsplit : ∑ x ∈ A, deg x = (∑ x ∈ A'', deg x) + ∑ x ∈ A \ A'', deg x := by
      rw [← Finset.sum_sdiff hA''_sub, add_comm]
    have hΓ_real :
        (#Γ : ℝ) = (∑ x ∈ A'', (deg x : ℝ)) + ∑ x ∈ A \ A'', (deg x : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) (hsum_deg.trans hsplit)
      rw [Nat.cast_add, natCast_sum, natCast_sum] at this
      exact this
    have hsum_hi : ∑ x ∈ A'', (deg x : ℝ) ≤ (#A'' : ℝ) * (#A : ℝ) := by
      calc ∑ x ∈ A'', (deg x : ℝ)
          ≤ ∑ _ ∈ A'', (#A : ℝ) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        _ = (#A'' : ℝ) * (#A : ℝ) := by simp
    have hsum_lo :
        ∑ x ∈ A \ A'', (deg x : ℝ) < (#(A \ A'') : ℝ) * ((1 - γ) * (#A : ℝ)) := by
      calc ∑ x ∈ A \ A'', (deg x : ℝ)
          < ∑ _ ∈ A \ A'', ((1 - γ) * (#A : ℝ)) := by
            refine Finset.sum_lt_sum_of_nonempty hne fun x hx ↦ ?_
            obtain ⟨hxA, hx_not⟩ := Finset.mem_sdiff.mp hx
            have hnot : ¬ (1 - γ) * (#A : ℝ) ≤ (deg x : ℝ) := fun h ↦
              hx_not (Finset.mem_filter.mpr ⟨hxA, h⟩)
            exact lt_of_not_ge hnot
        _ = (#(A \ A'') : ℝ) * ((1 - γ) * (#A : ℝ)) := by simp
    have hcard_split : (#A'' : ℝ) + (#(A \ A'') : ℝ) = (#A : ℝ) := by
      have hnat : #(A \ A'') + #A'' = #A := Finset.card_sdiff_add_card_eq_card hA''_sub
      have := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at this
      linarith
    have hmul :
        γ * (#A : ℝ) * (#(A \ A'') : ℝ) < γ * (#A : ℝ) * (γ * (#A : ℝ)) := by
      nlinarith
    exact lt_of_mul_lt_mul_left hmul (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma card_image_add_sdiff_sumset_le {γ : ℝ}
    {A A'' : Finset ℤ} (hA''_sub : A'' ⊆ A)
    {Γ : Finset (ℤ × ℤ)} {x : ℤ}
    (hx_deg : (1 - γ) * (#A : ℝ) ≤ (#(A.filter fun y ↦ (x, y) ∈ Γ) : ℝ)) :
    (#((A''.image fun y ↦ x + y) \ robustSumset Γ) : ℝ) ≤ γ * (#A : ℝ) := by
  have hcard_le :
      #((A''.image fun y ↦ x + y) \ robustSumset Γ) ≤ #(A.filter fun y ↦ (x, y) ∉ Γ) := by
    refine Finset.card_le_card_of_injOn (fun s ↦ s - x) ?_ ?_
    · intro s hs
      rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_image] at hs
      obtain ⟨⟨y, hyA'', hxy⟩, hs_not⟩ := hs
      have hy_eq : s - x = y := by omega
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨?_, fun hmem ↦ hs_not ?_⟩
      · dsimp only
        rw [hy_eq]
        exact hA''_sub hyA''
      · exact mem_robustSumset_iff.mpr ⟨(x, s - x), hmem, by omega⟩
    · intro s₁ _ s₂ _ h
      dsimp only at h
      omega
  have hpart :
      #(A.filter fun y ↦ (x, y) ∈ Γ) + #(A.filter fun y ↦ (x, y) ∉ Γ) = #A :=
    Finset.card_filter_add_card_filter_not (fun y ↦ (x, y) ∈ Γ)
  have hpart_real :
      (#(A.filter fun y ↦ (x, y) ∈ Γ) : ℝ) + (#(A.filter fun y ↦ (x, y) ∉ Γ) : ℝ) = (#A : ℝ) := by
    exact_mod_cast hpart
  have hle_real :
      (#((A''.image fun y ↦ x + y) \ robustSumset Γ) : ℝ) ≤
        (#(A.filter fun y ↦ (x, y) ∉ Γ) : ℝ) := by
    exact_mod_cast hcard_le
  linarith

private lemma card_union_extremes_ge {A'' : Finset ℤ} (hne : A''.Nonempty) :
    2 * (#A'' : ℝ) - 1 ≤
      (#(A''.image (fun y ↦ A''.min' hne + y) ∪
        A''.image (fun y ↦ A''.max' hne + y)) : ℝ) := by
  let a_min := A''.min' hne
  let a_max := A''.max' hne
  let T₁ := A''.image fun y ↦ a_min + y
  let T₂ := A''.image fun y ↦ a_max + y
  have hT₁_card : #T₁ = #A'' := Finset.card_image_of_injective A'' fun _ _ h ↦ by omega
  have hT₂_card : #T₂ = #A'' := Finset.card_image_of_injective A'' fun _ _ h ↦ by omega
  have hinter_sub : T₁ ∩ T₂ ⊆ ({a_min + a_max} : Finset ℤ) := by
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_inter.mp hz
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨y₂, hy₂, hsum⟩ := Finset.mem_image.mp hz₂
    have h1 : a_min ≤ y₂ := Finset.min'_le A'' y₂ hy₂
    have h2 : y₁ ≤ a_max := Finset.le_max' A'' y₁ hy₁
    have hy₁_eq : y₁ = a_max := by omega
    rw [hy₁_eq, Finset.mem_singleton]
  have hinter_le : #(T₁ ∩ T₂) ≤ 1 :=
    (Finset.card_le_card hinter_sub).trans_eq (Finset.card_singleton (a_min + a_max))
  have hcard_eq := Finset.card_union_add_card_inter T₁ T₂
  have hnat : 2 * #A'' ≤ #(T₁ ∪ T₂) + 1 := by omega
  have hreal : 2 * (#A'' : ℝ) ≤ (#(T₁ ∪ T₂) : ℝ) + 1 := by
    exact_mod_cast hnat
  linarith

private lemma card_sdiff_neg_add_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) (g : G) :
    #((B.image fun b ↦ (-g) + b) \ B) = #((B.image fun b ↦ g + b) \ B) := by
  let Tpos := B.image fun b ↦ g + b
  let Tneg := B.image fun b ↦ (-g) + b
  have hTpos_card : #Tpos = #B :=
    Finset.card_image_of_injective B fun _ _ h ↦ add_left_cancel h
  have h1 := Finset.card_sdiff_add_card_inter B Tpos
  have h2 := Finset.card_sdiff_add_card_inter Tpos B
  rw [Finset.inter_comm] at h2
  have hsdiff_symm : #(B \ Tpos) = #(Tpos \ B) := by omega
  have himg_eq : Tneg \ B = (B \ Tpos).image fun b ↦ (-g) + b := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_image, Tneg, Tpos]
    constructor
    · rintro ⟨⟨b, hbB, rfl⟩, hnotB⟩
      refine ⟨b, ⟨hbB, ?_⟩, rfl⟩
      rintro ⟨b', hb'B, hbb'⟩
      have hb'z : b' = (-g) + b := by
        rw [← hbb', neg_add_cancel_left]
      rw [← hb'z] at hnotB
      exact hnotB hb'B
    · rintro ⟨b, ⟨hbB, hnotTpos⟩, rfl⟩
      refine ⟨⟨b, hbB, rfl⟩, fun hzB ↦ hnotTpos ?_⟩
      exact ⟨-g + b, hzB, add_neg_cancel_left g b⟩
  rw [himg_eq, Finset.card_image_of_injective _ fun _ _ h ↦ add_left_cancel h, hsdiff_symm]

private lemma add_mem_approx_subgroup {G : Type*} [AddCommGroup G] [DecidableEq G]
    {B : Finset G} {E : ℝ}
    (hB_large : 4 * E < (#B : ℝ))
    (hB_step : ∀ b ∈ B, (#((B.image fun c ↦ b + c) \ B) : ℝ) ≤ E)
    {g₁ g₂ : G}
    (hg₁ : (#((B.image fun b ↦ g₁ + b) \ B) : ℝ) ≤ 2 * E)
    (hg₂ : (#((B.image fun b ↦ g₂ + b) \ B) : ℝ) ≤ 2 * E) :
    (#((B.image fun b ↦ (g₁ + g₂) + b) \ B) : ℝ) ≤ 2 * E := by
  let K₁ := B ∩ B.image fun b ↦ g₁ + b
  let K₂ := B ∩ B.image fun b ↦ (-g₂) + b
  have hK₁_card : (#B : ℝ) - 2 * E ≤ (#K₁ : ℝ) := by
    have hsplit : #((B.image fun b ↦ g₁ + b) ∩ B) + #((B.image fun b ↦ g₁ + b) \ B) =
        #(B.image fun b ↦ g₁ + b) := Finset.card_inter_add_card_sdiff _ _
    have himg : #(B.image fun b ↦ g₁ + b) = #B :=
      Finset.card_image_of_injective B fun _ _ h ↦ add_left_cancel h
    rw [Finset.inter_comm] at hsplit
    have hreal : (#K₁ : ℝ) + (#((B.image fun b ↦ g₁ + b) \ B) : ℝ) = (#B : ℝ) := by
      exact_mod_cast hsplit.trans himg
    linarith
  have hK₂_card : (#B : ℝ) - 2 * E ≤ (#K₂ : ℝ) := by
    have hsplit : #((B.image fun b ↦ (-g₂) + b) ∩ B) + #((B.image fun b ↦ (-g₂) + b) \ B) =
        #(B.image fun b ↦ (-g₂) + b) := Finset.card_inter_add_card_sdiff _ _
    have himg : #(B.image fun b ↦ (-g₂) + b) = #B :=
      Finset.card_image_of_injective B fun _ _ h ↦ add_left_cancel h
    rw [Finset.inter_comm] at hsplit
    have hneg : #((B.image fun b ↦ (-g₂) + b) \ B) = #((B.image fun b ↦ g₂ + b) \ B) :=
      card_sdiff_neg_add_eq B g₂
    have hreal : (#K₂ : ℝ) + (#((B.image fun b ↦ (-g₂) + b) \ B) : ℝ) = (#B : ℝ) := by
      exact_mod_cast hsplit.trans himg
    have hg₂' : (#((B.image fun b ↦ (-g₂) + b) \ B) : ℝ) ≤ 2 * E := by
      rw [hneg]
      exact hg₂
    linarith
  have hsum_gt : #B < #K₁ + #K₂ := by
    have hsum_real : (#B : ℝ) < (#K₁ : ℝ) + (#K₂ : ℝ) := by linarith
    exact_mod_cast hsum_real
  have hinter_ne : (K₁ ∩ K₂).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hle : #(K₁ ∪ K₂) ≤ #B :=
      Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
    have huc := Finset.card_union_add_card_inter K₁ K₂
    rw [hemp, Finset.card_empty] at huc
    omega
  obtain ⟨x, hx⟩ := hinter_ne
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
  obtain ⟨_, hx₁_img⟩ := Finset.mem_inter.mp hx₁
  obtain ⟨_, hx₂_img⟩ := Finset.mem_inter.mp hx₂
  obtain ⟨b₁, hb₁, hxb₁⟩ := Finset.mem_image.mp hx₁_img
  obtain ⟨b₂, hb₂, hxb₂⟩ := Finset.mem_image.mp hx₂_img
  have hsum_eq : g₁ + g₂ = b₂ + (-b₁) := by
    have heq : g₁ + b₁ = (-g₂) + b₂ := hxb₁.trans hxb₂.symm
    have h1 : g₁ + g₂ + b₁ = b₂ := by
      calc g₁ + g₂ + b₁ = (g₁ + b₁) + g₂ := add_right_comm g₁ g₂ b₁
        _ = ((-g₂) + b₂) + g₂ := by rw [heq]
        _ = g₂ + ((-g₂) + b₂) := add_comm _ g₂
        _ = b₂ := add_neg_cancel_left g₂ b₂
    calc g₁ + g₂ = (g₁ + g₂ + b₁) + (-b₁) := (add_neg_cancel_right (g₁ + g₂) b₁).symm
      _ = b₂ + (-b₁) := by rw [h1]
  have hsub :
      (B.image fun b ↦ (g₁ + g₂) + b) \ B ⊆
        ((B.image fun b ↦ (-b₁) + b) \ B).image (fun w ↦ b₂ + w) ∪
          ((B.image fun b ↦ b₂ + b) \ B) := by
    intro y hy
    rw [Finset.mem_sdiff, Finset.mem_image] at hy
    obtain ⟨⟨c, hcB, rfl⟩, hy_not⟩ := hy
    rw [hsum_eq] at hy_not ⊢
    by_cases hw : (-b₁) + c ∈ B
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, hy_not⟩)
      exact Finset.mem_image.mpr ⟨(-b₁) + c, hw, (add_assoc b₂ (-b₁) c).symm⟩
    · refine Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(-b₁) + c, ?_, (add_assoc b₂ (-b₁) c).symm⟩)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨c, hcB, rfl⟩, hw⟩
  have hcard_le :
      #((B.image fun b ↦ (g₁ + g₂) + b) \ B) ≤
        #((B.image fun b ↦ (-b₁) + b) \ B) + #((B.image fun b ↦ b₂ + b) \ B) := by
    calc #((B.image fun b ↦ (g₁ + g₂) + b) \ B)
        ≤ #(((B.image fun b ↦ (-b₁) + b) \ B).image (fun w ↦ b₂ + w) ∪
            ((B.image fun b ↦ b₂ + b) \ B)) := Finset.card_le_card hsub
      _ ≤ #(((B.image fun b ↦ (-b₁) + b) \ B).image (fun w ↦ b₂ + w)) +
            #((B.image fun b ↦ b₂ + b) \ B) := Finset.card_union_le _ _
      _ ≤ #((B.image fun b ↦ (-b₁) + b) \ B) + #((B.image fun b ↦ b₂ + b) \ B) :=
            Nat.add_le_add_right Finset.card_image_le _
  have h1 : (#((B.image fun b ↦ (-b₁) + b) \ B) : ℝ) ≤ E := by
    rw [card_sdiff_neg_add_eq B b₁]
    exact hB_step b₁ hb₁
  have h2 : (#((B.image fun b ↦ b₂ + b) \ B) : ℝ) ≤ E := hB_step b₂ hb₂
  have hreal :
      (#((B.image fun b ↦ (g₁ + g₂) + b) \ B) : ℝ) ≤
        (#((B.image fun b ↦ (-b₁) + b) \ B) : ℝ) + (#((B.image fun b ↦ b₂ + b) \ B) : ℝ) := by
    exact_mod_cast hcard_le
  linarith

private lemma card_approx_subgroup_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {B : Finset G} {E : ℝ} (hE_nn : 0 ≤ E) (hB_large : 4 * E < (#B : ℝ)) :
    let H := (Finset.univ : Finset G).filter fun g ↦ (#((B.image fun b ↦ g + b) \ B) : ℝ) ≤ 2 * E
    (#H : ℝ) ≤ (#B : ℝ) + 4 * E := by
  intro H
  let W : Finset (G × G) := (H ×ˢ B).filter fun p ↦ p.1 + p.2 ∈ B
  have hW_lo_nat :
      ∑ h ∈ H, #(B.filter fun b ↦ h + b ∈ B) = #W := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ (p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hp2a, hp2b⟩ := Finset.mem_filter.mp hp2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, hp2a⟩, hp2b⟩
    · intro p₁ _ p₂ _ h
      cases p₁
      cases p₂
      cases h
      rfl
    · intro ⟨h, b⟩ hmem
      rw [Finset.mem_filter, Finset.mem_product] at hmem
      exact ⟨⟨h, b⟩, Finset.mem_sigma.mpr ⟨hmem.1.1, Finset.mem_filter.mpr ⟨hmem.1.2, hmem.2⟩⟩,
        rfl⟩
  have hW_lo : (#H : ℝ) * ((#B : ℝ) - 2 * E) ≤ (#W : ℝ) := by
    have hsum_le :
        ∑ _ ∈ H, ((#B : ℝ) - 2 * E) ≤ ∑ h ∈ H, (#(B.filter fun b ↦ h + b ∈ B) : ℝ) := by
      refine Finset.sum_le_sum fun h hh ↦ ?_
      have hH_mem : (#((B.image fun b ↦ h + b) \ B) : ℝ) ≤ 2 * E := (Finset.mem_filter.mp hh).2
      have hbij : (B.filter fun b ↦ h + b ∈ B).image (fun b ↦ h + b) =
          (B.image fun b ↦ h + b) ∩ B := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
        constructor
        · rintro ⟨b, ⟨hbB, hhbB⟩, rfl⟩
          exact ⟨⟨b, hbB, rfl⟩, hhbB⟩
        · rintro ⟨⟨b, hbB, rfl⟩, hxB⟩
          exact ⟨b, ⟨hbB, hxB⟩, rfl⟩
      have hcard_filt :
          #(B.filter fun b ↦ h + b ∈ B) = #((B.image fun b ↦ h + b) ∩ B) := by
        rw [← hbij, Finset.card_image_of_injective _ fun _ _ h' ↦ add_left_cancel h']
      have hsplit := Finset.card_inter_add_card_sdiff (B.image fun b ↦ h + b) B
      have himg : #(B.image fun b ↦ h + b) = #B :=
        Finset.card_image_of_injective B fun _ _ h' ↦ add_left_cancel h'
      have hreal :
          (#(B.filter fun b ↦ h + b ∈ B) : ℝ) + (#((B.image fun b ↦ h + b) \ B) : ℝ) =
            (#B : ℝ) := by
        exact_mod_cast hcard_filt ▸ hsplit.trans himg
      linarith
    have hW_eq : (#W : ℝ) = ∑ h ∈ H, (#(B.filter fun b ↦ h + b ∈ B) : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hW_lo_nat.symm
      rw [natCast_sum] at this
      exact this
    have hconst : ∑ _ ∈ H, ((#B : ℝ) - 2 * E) = (#H : ℝ) * ((#B : ℝ) - 2 * E) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hW_eq, ← hconst]
    exact hsum_le
  have hW_hi_nat : #W ≤ #(B ×ˢ B) := by
    refine Finset.card_le_card_of_injOn (fun p ↦ (p.1 + p.2, p.2)) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hp.2, hp.1.2⟩)
    · intro p₁ _ p₂ _ h
      dsimp only at h
      have h2 : p₁.2 = p₂.2 := (Prod.ext_iff.mp h).2
      have h1 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := (Prod.ext_iff.mp h).1
      have h1' : p₁.1 = p₂.1 := add_right_cancel (h1.trans (congrArg (p₂.1 + ·) h2.symm))
      exact Prod.ext h1' h2
  have hW_hi : (#W : ℝ) ≤ (#B : ℝ) ^ 2 := by
    have : #W ≤ #B * #B := by simpa [Finset.card_product] using hW_hi_nat
    have hreal : (#W : ℝ) ≤ (#B : ℝ) * (#B : ℝ) := by exact_mod_cast this
    linarith [sq (#B : ℝ)]
  have hpos : 0 < (#B : ℝ) - 2 * E := by linarith
  have hmul : (#H : ℝ) * ((#B : ℝ) - 2 * E) ≤ ((#B : ℝ) + 4 * E) * ((#B : ℝ) - 2 * E) := by
    nlinarith
  exact le_of_mul_le_mul_right hmul hpos

private lemma zmod_subgroup_dvd {D : ℕ} (hD : 1 ≤ D) (H : Finset (ZMod D))
    (h0 : (0 : ZMod D) ∈ H)
    (hneg : ∀ g ∈ H, -g ∈ H)
    (hadd : ∀ g₁ ∈ H, ∀ g₂ ∈ H, g₁ + g₂ ∈ H) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ D ∧ d ∣ D ∧ D / d ≤ #H ∧
      ∀ z : ℤ, (z : ZMod D) ∈ H → (d : ℤ) ∣ z := by
  let PosK : Finset ℕ := (Finset.Icc 1 D).filter fun k : ℕ ↦ ((k : ℤ) : ZMod D) ∈ H
  have hD_mem : D ∈ PosK := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hD, le_rfl⟩, ?_⟩
    simpa using h0
  have hne : PosK.Nonempty := ⟨D, hD_mem⟩
  let d : ℕ := PosK.min' hne
  have hd_mem : d ∈ PosK := Finset.min'_mem PosK hne
  obtain ⟨hd_icc, hd_H⟩ := Finset.mem_filter.mp hd_mem
  obtain ⟨hd_pos, hd_le⟩ := Finset.mem_Icc.mp hd_icc
  have hnat_mul : ∀ n : ℕ, (((n : ℤ) * (d : ℤ) : ℤ) : ZMod D) ∈ H := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have heq :
          ((((n + 1 : ℕ) : ℤ) * (d : ℤ) : ℤ) : ZMod D) =
            (((n : ℤ) * (d : ℤ) : ℤ) : ZMod D) + ((d : ℤ) : ZMod D) := by
        push_cast
        ring
      rw [heq]
      exact hadd _ ih _ hd_H
  have hint_mul : ∀ q : ℤ, ((q * (d : ℤ) : ℤ) : ZMod D) ∈ H := by
    intro q
    by_cases hq : 0 ≤ q
    · have hq_eq : q = (q.toNat : ℤ) := by omega
      rw [hq_eq]
      exact hnat_mul q.toNat
    · have hq_eq : q = -((-q).toNat : ℤ) := by omega
      rw [hq_eq, neg_mul, Int.cast_neg]
      exact hneg _ (hnat_mul (-q).toNat)
  have hdvd : ∀ z : ℤ, (z : ZMod D) ∈ H → (d : ℤ) ∣ z := by
    intro z hz
    let r : ℤ := z % (d : ℤ)
    let q : ℤ := z / (d : ℤ)
    have hd_pos_z : (0 : ℤ) < (d : ℤ) := by omega
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg z (by omega)
    have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos z hd_pos_z
    have hr_eq : r = z - q * (d : ℤ) := by
      have hdiv : r + (d : ℤ) * q = z := Int.emod_add_mul_ediv z (d : ℤ)
      rw [mul_comm] at hdiv
      exact eq_sub_of_add_eq hdiv
    have hr_H : (r : ZMod D) ∈ H := by
      rw [hr_eq, Int.cast_sub, sub_eq_add_neg]
      exact hadd _ hz _ (hneg _ (hint_mul q))
    by_contra hnot
    have hr_ne : r ≠ 0 := fun h ↦ hnot (Int.dvd_of_emod_eq_zero h)
    let k : ℕ := r.toNat
    have hk_pos : 1 ≤ k := by omega
    have hk_lt : k < d := by omega
    have hk_H : ((k : ℤ) : ZMod D) ∈ H := by
      have : (k : ℤ) = r := by omega
      rwa [this]
    have hk_mem : k ∈ PosK :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_lt.le.trans hd_le⟩, hk_H⟩
    have hdk : d ≤ k := Finset.min'_le PosK k hk_mem
    omega
  have hd_dvd_D : d ∣ D := by
    have hDZ : ((D : ℤ) : ZMod D) ∈ H := by simpa using h0
    exact Int.natCast_dvd_natCast.mp (hdvd (D : ℤ) hDZ)
  have hdiv_le : D / d ≤ #H := by
    let f : ℕ → ZMod D := fun j ↦ (((j : ℤ) * (d : ℤ) : ℤ) : ZMod D)
    have hsub : (Finset.range (D / d)).image f ⊆ H := by
      intro g hg
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg
      exact hnat_mul j
    have hinj : Set.InjOn f (Finset.range (D / d) : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ hfj
      rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      have hdiff0 : ((((j₂ : ℤ) - (j₁ : ℤ)) * (d : ℤ) : ℤ) : ZMod D) = 0 := by
        calc ((((j₂ : ℤ) - (j₁ : ℤ)) * (d : ℤ) : ℤ) : ZMod D)
            = f j₂ - f j₁ := by
              dsimp only [f]
              push_cast
              ring
          _ = 0 := sub_eq_zero.mpr hfj.symm
      have hdvd_diff : (D : ℤ) ∣ ((j₂ : ℤ) - (j₁ : ℤ)) * (d : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ D).mp hdiff0
      have hD_eq : (D : ℤ) = ((D / d : ℕ) : ℤ) * (d : ℤ) := by
        exact_mod_cast (Nat.div_mul_cancel hd_dvd_D).symm
      rw [hD_eq] at hdvd_diff
      have hdvd_q : ((D / d : ℕ) : ℤ) ∣ (j₂ : ℤ) - (j₁ : ℤ) :=
        Int.dvd_of_mul_dvd_mul_right (by omega : (d : ℤ) ≠ 0) hdvd_diff
      obtain ⟨c, hc⟩ := hdvd_q
      have hq_pos : (0 : ℤ) < ((D / d : ℕ) : ℤ) := by
        have : 0 < D / d := Nat.div_pos hd_le hd_pos
        exact_mod_cast this
      have hc0 : c = 0 := by
        have h1 : -((D / d : ℕ) : ℤ) < ((D / d : ℕ) : ℤ) * c := by omega
        have h2 : ((D / d : ℕ) : ℤ) * c < ((D / d : ℕ) : ℤ) := by omega
        have hc_lt : c < 1 := by nlinarith
        have hc_gt : -1 < c := by nlinarith
        omega
      rw [hc0, mul_zero] at hc
      omega
    calc D / d = #(Finset.range (D / d)) := (Finset.card_range (D / d)).symm
      _ = #((Finset.range (D / d)).image f) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #H := Finset.card_le_card hsub
  exact ⟨d, hd_pos, hd_le, hd_dvd_D, hdiv_le, hdvd⟩

private lemma card_zmod_proj_eq {A'' : Finset ℤ} (hne : A''.Nonempty)
    (h_lt : A''.min' hne < A''.max' hne) :
    let a_min := A''.min' hne
    let a_max := A''.max' hne
    let D := (a_max - a_min).toNat
    let B : Finset (ZMod D) := (A''.image (· - a_min)).image Int.cast
    #B = #A'' - 1 := by
  intro a_min a_max D B
  let A₀ := A''.image (· - a_min)
  let A₀' := A₀.erase (D : ℤ)
  have hD_pos : 1 ≤ D := by omega
  have hD_eq : (D : ℤ) = a_max - a_min := by omega
  have h0_mem : (0 : ℤ) ∈ A₀' :=
    Finset.mem_erase.mpr
      ⟨by omega, Finset.mem_image.mpr ⟨a_min, Finset.min'_mem A'' hne, by omega⟩⟩
  have hD_mem : (D : ℤ) ∈ A₀ :=
    Finset.mem_image.mpr ⟨a_max, Finset.max'_mem A'' hne, by omega⟩
  have hB_eq : B = A₀'.image Int.cast := by
    change A₀.image Int.cast = A₀'.image Int.cast
    ext g
    simp only [A₀', Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨z, hzA₀, rfl⟩
      by_cases hzD : z = (D : ℤ)
      · refine ⟨0, Finset.mem_erase.mp h0_mem, ?_⟩
        rw [hzD]
        simp
      · exact ⟨z, ⟨hzD, hzA₀⟩, rfl⟩
    · rintro ⟨z, ⟨_, hzA₀⟩, rfl⟩
      exact ⟨z, hzA₀, rfl⟩
  have hinj : Set.InjOn (Int.cast : ℤ → ZMod D) (A₀' : Set ℤ) := by
    intro z₁ hz₁ z₂ hz₂ hz_eq
    rw [Finset.mem_coe, Finset.mem_erase] at hz₁ hz₂
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hz₁.2
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hz₂.2
    have hy₁_lo : a_min ≤ y₁ := Finset.min'_le A'' y₁ hy₁
    have hy₁_hi : y₁ ≤ a_max := Finset.le_max' A'' y₁ hy₁
    have hy₂_lo : a_min ≤ y₂ := Finset.min'_le A'' y₂ hy₂
    have hy₂_hi : y₂ ≤ a_max := Finset.le_max' A'' y₂ hy₂
    have hdiff0 : (((y₁ - a_min) - (y₂ - a_min) : ℤ) : ZMod D) = 0 := by
      rw [Int.cast_sub, hz_eq, sub_self]
    have hdvd : (D : ℤ) ∣ (y₁ - a_min) - (y₂ - a_min) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ D).mp hdiff0
    obtain ⟨c, hc⟩ := hdvd
    have hc0 : c = 0 := by
      have h1 : -(D : ℤ) < (D : ℤ) * c := by omega
      have h2 : (D : ℤ) * c < (D : ℤ) := by omega
      have hc_lt : c < 1 := by nlinarith
      have hc_gt : -1 < c := by nlinarith
      omega
    rw [hc0, mul_zero] at hc
    omega
  have hA₀_card : #A₀ = #A'' :=
    Finset.card_image_of_injective A'' fun _ _ h ↦ by omega
  calc #B = #(A₀'.image Int.cast) := by rw [hB_eq]
    _ = #A₀' := Finset.card_image_of_injOn hinj
    _ = #A₀ - 1 := Finset.card_erase_of_mem hD_mem
    _ = #A'' - 1 := by rw [hA₀_card]

/-- **$(2 + \varepsilon)$ Robust Freiman Structure Theorem**: if $\varepsilon, \gamma > 0$,
$\Gamma \subseteq A \times A$ satisfies $|\Gamma| \ge (1 - \gamma^2)|A|^2$,
$|A +_\Gamma A| < (2 + \varepsilon)|A|$, and
$4\bigl((\varepsilon + 5\gamma)|A| + 1\bigr) \le (1 - \gamma)|A| - 1$, then $A$ has density at
least $1 - \gamma$ inside an arithmetic progression $P$ of length at most
$(1 + 4\varepsilon + 20\gamma)|A| + 4$. -/
theorem robust_freiman_two_add_eps
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    {A : Finset ℤ} {Γ : Finset (ℤ × ℤ)} (hΓ_sub : Γ ⊆ A ×ˢ A)
    (hΓ_card : (1 - γ ^ 2) * (#A : ℝ) ^ 2 ≤ (#Γ : ℝ))
    (hsum : (#(robustSumset Γ) : ℝ) < (2 + ε) * (#A : ℝ))
    (hE_small : 4 * ((ε + 5 * γ) * (#A : ℝ) + 1) ≤ (1 - γ) * (#A : ℝ) - 1) :
    ∃ (a₀ d : ℤ) (L : ℕ), 0 < d ∧
      let P := (Finset.range L).image (fun j : ℕ ↦ a₀ + (j : ℤ) * d)
      (#P : ℝ) ≤ (1 + 4 * ε + 20 * γ) * (#A : ℝ) + 4 ∧
      (1 - γ) * (#A : ℝ) ≤ (#(A ∩ P) : ℝ) := by
  let E : ℝ := (ε + 5 * γ) * (#A : ℝ) + 1
  have hE_pos : 0 < E := by dsimp only [E]; positivity
  have h5_le : (5 : ℝ) ≤ (1 - γ) * (#A : ℝ) := by
    have h4_le : (4 : ℝ) ≤ 4 * E := by dsimp only [E]; nlinarith [Nat.cast_nonneg (α := ℝ) #A]
    dsimp only [E] at h4_le
    linarith
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by
    by_contra hle
    have h0 : (#A : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    rw [h0, mul_zero] at h5_le
    linarith
  have hγ_lt_one : γ < 1 := by
    have hpos : 0 < (1 - γ) * (#A : ℝ) := by linarith
    nlinarith
  let deg : ℤ → ℕ := fun x ↦ #(A.filter fun y ↦ (x, y) ∈ Γ)
  let A'' : Finset ℤ := A.filter fun x ↦ (1 - γ) * (#A : ℝ) ≤ (deg x : ℝ)
  have hA''_sub : A'' ⊆ A := Finset.filter_subset _ _
  have hsdiff_lt : (#(A \ A'') : ℝ) < γ * (#A : ℝ) :=
    degree_pruning_sdiff_lt hγ hA_pos hΓ_sub hΓ_card
  have hA''_gt : (1 - γ) * (#A : ℝ) < (#A'' : ℝ) := by
    have hnat : #(A \ A'') + #A'' = #A := Finset.card_sdiff_add_card_eq_card hA''_sub
    have hreal : (#(A \ A'') : ℝ) + (#A'' : ℝ) = (#A : ℝ) := by exact_mod_cast hnat
    linarith
  have hA''_card_ge5 : 5 ≤ #A'' := by
    have h5 : (5 : ℝ) ≤ (#A'' : ℝ) := by linarith
    exact_mod_cast h5
  have hne : A''.Nonempty := Finset.card_pos.mp (by omega)
  let a_min : ℤ := A''.min' hne
  let a_max : ℤ := A''.max' hne
  have ha_min_mem : a_min ∈ A'' := Finset.min'_mem A'' hne
  have ha_max_mem : a_max ∈ A'' := Finset.max'_mem A'' hne
  have h_min_lt_max : a_min < a_max := by
    by_contra hle
    have hsub : A'' ⊆ ({a_min} : Finset ℤ) := by
      intro x hx
      have h1 : a_min ≤ x := Finset.min'_le A'' x hx
      have h2 : x ≤ a_max := Finset.le_max' A'' x hx
      rw [Finset.mem_singleton]
      omega
    have hcard1 : #A'' ≤ 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton a_min)
    omega
  let S : Finset ℤ := robustSumset Γ
  let T₁ : Finset ℤ := A''.image fun y ↦ a_min + y
  let T₂ : Finset ℤ := A''.image fun y ↦ a_max + y
  let U : Finset ℤ := T₁ ∪ T₂
  have h_sdiff_S : ∀ x ∈ A'', (#((A''.image fun y ↦ x + y) \ S) : ℝ) ≤ γ * (#A : ℝ) := by
    intro x hx
    exact card_image_add_sdiff_sumset_le hA''_sub (Finset.mem_filter.mp hx).2
  have hUS_diff : (#(U \ S) : ℝ) ≤ 2 * γ * (#A : ℝ) := by
    have hsub : U \ S = (T₁ \ S) ∪ (T₂ \ S) := Finset.union_sdiff_distrib T₁ T₂ S
    have hle_nat : #(U \ S) ≤ #(T₁ \ S) + #(T₂ \ S) := by
      rw [hsub]
      exact Finset.card_union_le _ _
    have hle_real : (#(U \ S) : ℝ) ≤ (#(T₁ \ S) : ℝ) + (#(T₂ \ S) : ℝ) := by exact_mod_cast hle_nat
    have h1 := h_sdiff_S a_min ha_min_mem
    have h2 := h_sdiff_S a_max ha_max_mem
    linarith
  have hU_ge : 2 * (#A'' : ℝ) - 1 ≤ (#U : ℝ) := card_union_extremes_ge hne
  have hUS_inter : (2 - 4 * γ) * (#A : ℝ) - 1 ≤ (#(U ∩ S) : ℝ) := by
    have hsplit : #(U ∩ S) + #(U \ S) = #U := Finset.card_inter_add_card_sdiff U S
    have hreal : (#(U ∩ S) : ℝ) + (#(U \ S) : ℝ) = (#U : ℝ) := by exact_mod_cast hsplit
    linarith
  have hSU_diff : (#(S \ U) : ℝ) ≤ (ε + 4 * γ) * (#A : ℝ) + 1 := by
    have hsplit : #(S ∩ U) + #(S \ U) = #S := Finset.card_inter_add_card_sdiff S U
    rw [Finset.inter_comm] at hsplit
    have hreal : (#(U ∩ S) : ℝ) + (#(S \ U) : ℝ) = (#S : ℝ) := by exact_mod_cast hsplit
    linarith
  have h_sdiff_U : ∀ x ∈ A'', (#((A''.image fun y ↦ x + y) \ U) : ℝ) ≤ E := by
    intro x hx
    have hsub : (A''.image fun y ↦ x + y) \ U ⊆ ((A''.image fun y ↦ x + y) \ S) ∪ (S \ U) := by
      intro z hz
      rw [Finset.mem_sdiff] at hz
      by_cases hzS : z ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzS, hz.2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz.1, hzS⟩)
    have hcard :
        #((A''.image fun y ↦ x + y) \ U) ≤ #((A''.image fun y ↦ x + y) \ S) + #(S \ U) :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hreal :
        (#((A''.image fun y ↦ x + y) \ U) : ℝ) ≤
          (#((A''.image fun y ↦ x + y) \ S) : ℝ) + (#(S \ U) : ℝ) := by
      exact_mod_cast hcard
    have h1 := h_sdiff_S x hx
    dsimp only [E]
    linarith
  let D : ℕ := (a_max - a_min).toNat
  have hD_pos : 1 ≤ D := by omega
  have hD_eq : (D : ℤ) = a_max - a_min := by omega
  let A₀ : Finset ℤ := A''.image fun y ↦ y - a_min
  let B : Finset (ZMod D) := A₀.image Int.cast
  have hB_card : #B = #A'' - 1 := card_zmod_proj_eq hne h_min_lt_max
  have hB_large : 4 * E < (#B : ℝ) := by
    have hnat : #B + 1 = #A'' := by omega
    have hreal : (#B : ℝ) + 1 = (#A'' : ℝ) := by exact_mod_cast hnat
    dsimp only [E] at hE_small ⊢
    linarith
  have hB_step : ∀ g ∈ B, (#((B.image fun b ↦ g + b) \ B) : ℝ) ≤ E := by
    intro g hg
    obtain ⟨z, hzA₀, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨x, hxA'', rfl⟩ := Finset.mem_image.mp hzA₀
    let ψ : ℤ → ZMod D := fun s ↦ ((s - 2 * a_min : ℤ) : ZMod D)
    have hsub : (B.image fun b ↦ ((x - a_min : ℤ) : ZMod D) + b) \ B ⊆
        ((A''.image fun y ↦ x + y) \ U).image ψ := by
      intro w hw
      rw [Finset.mem_sdiff, Finset.mem_image] at hw
      obtain ⟨⟨b, hbB, rfl⟩, hw_not⟩ := hw
      obtain ⟨z', hz'A₀, rfl⟩ := Finset.mem_image.mp hbB
      obtain ⟨y, hyA'', rfl⟩ := Finset.mem_image.mp hz'A₀
      refine Finset.mem_image.mpr ⟨x + y, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_image.mpr ⟨y, hyA'', rfl⟩
      · intro hU
        apply hw_not
        have hψ_mem : ψ (x + y) ∈ B := by
          rcases Finset.mem_union.mp hU with hT₁ | hT₂
          · obtain ⟨v, hvA'', hv_eq⟩ := Finset.mem_image.mp hT₁
            have hEq : ψ (x + y) = ((v - a_min : ℤ) : ZMod D) := by
              dsimp only [ψ]
              have : (x + y) - 2 * a_min = v - a_min := by omega
              rw [this]
            rw [hEq]
            exact Finset.mem_image.mpr ⟨v - a_min, Finset.mem_image.mpr ⟨v, hvA'', rfl⟩, rfl⟩
          · obtain ⟨v, hvA'', hv_eq⟩ := Finset.mem_image.mp hT₂
            have hEq : ψ (x + y) = ((v - a_min : ℤ) : ZMod D) := by
              dsimp only [ψ]
              have : (x + y) - 2 * a_min = (D : ℤ) + (v - a_min) := by omega
              rw [this, Int.cast_add]
              simp
            rw [hEq]
            exact Finset.mem_image.mpr ⟨v - a_min, Finset.mem_image.mpr ⟨v, hvA'', rfl⟩, rfl⟩
        convert hψ_mem using 1
        dsimp only [ψ]
        push_cast
        ring
      · dsimp only [ψ]
        push_cast
        ring
    have hcard_le :
        #((B.image fun b ↦ ((x - a_min : ℤ) : ZMod D) + b) \ B) ≤
          #((A''.image fun y ↦ x + y) \ U) :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    have hreal :
        (#((B.image fun b ↦ ((x - a_min : ℤ) : ZMod D) + b) \ B) : ℝ) ≤
          (#((A''.image fun y ↦ x + y) \ U) : ℝ) := by
      exact_mod_cast hcard_le
    exact hreal.trans (h_sdiff_U x hxA'')
  have : NeZero D := ⟨by omega⟩
  let H : Finset (ZMod D) :=
    (Finset.univ : Finset (ZMod D)).filter fun g ↦ (#((B.image fun b ↦ g + b) \ B) : ℝ) ≤ 2 * E
  have h0_H : (0 : ZMod D) ∈ H := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have himg : (B.image fun b ↦ (0 : ZMod D) + b) = B := by simp
    rw [himg, Finset.sdiff_self, Finset.card_empty, Nat.cast_zero]
    linarith
  have hB_sub_H : B ⊆ H := fun g hg ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [hB_step g hg]⟩
  have hneg_H : ∀ g ∈ H, -g ∈ H := by
    intro g hg
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [card_sdiff_neg_add_eq B g]
    exact (Finset.mem_filter.mp hg).2
  have hadd_H : ∀ g₁ ∈ H, ∀ g₂ ∈ H, g₁ + g₂ ∈ H := by
    intro g₁ hg₁ g₂ hg₂
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact add_mem_approx_subgroup hB_large hB_step
      (Finset.mem_filter.mp hg₁).2 (Finset.mem_filter.mp hg₂).2
  have hH_le : (#H : ℝ) ≤ (#B : ℝ) + 4 * E :=
    card_approx_subgroup_le hE_pos.le hB_large
  obtain ⟨d, hd_pos, hd_le, hd_dvd, hdiv_le, hdvd⟩ :=
    zmod_subgroup_dvd hD_pos H h0_H hneg_H hadd_H
  let L₀ : ℕ := D / d
  let L : ℕ := L₀ + 1
  let P : Finset ℤ := (Finset.range L).image fun j : ℕ ↦ a_min + (j : ℤ) * (d : ℤ)
  refine ⟨a_min, (d : ℤ), L, by omega, ?_, ?_⟩
  · have hP_le : #P ≤ L := (Finset.card_image_le).trans_eq (Finset.card_range L)
    have hP_H : (#P : ℝ) ≤ (#H : ℝ) + 1 := by
      have hnat : #P ≤ #H + 1 := by omega
      exact_mod_cast hnat
    have hB_A'' : (#B : ℝ) + 1 = (#A'' : ℝ) := by
      have hnat : #B + 1 = #A'' := by omega
      exact_mod_cast hnat
    have hA''_A : (#A'' : ℝ) ≤ (#A : ℝ) := by
      exact_mod_cast Finset.card_le_card hA''_sub
    dsimp only [E] at hH_le
    linarith
  · have hA''_sub_P : A'' ⊆ P := by
      intro a ha
      have ha_proj : ((a - a_min : ℤ) : ZMod D) ∈ H :=
        hB_sub_H (Finset.mem_image.mpr ⟨a - a_min, Finset.mem_image.mpr ⟨a, ha, rfl⟩, rfl⟩)
      obtain ⟨k, hk⟩ := hdvd (a - a_min) ha_proj
      have ha_lo : a_min ≤ a := Finset.min'_le A'' a ha
      have ha_hi : a ≤ a_max := Finset.le_max' A'' a ha
      have hk_nn : 0 ≤ k := by nlinarith
      let j : ℕ := k.toNat
      have hj_eq : (j : ℤ) = k := by omega
      have hD_mul : (D : ℤ) = (L₀ : ℤ) * (d : ℤ) := by
        exact_mod_cast (Nat.div_mul_cancel hd_dvd).symm
      have hj_le : j ≤ L₀ := by
        have hmul_le : (j : ℤ) * (d : ℤ) ≤ (L₀ : ℤ) * (d : ℤ) := by
          rw [← hD_mul, hj_eq, mul_comm, ← hk]
          omega
        have hjn : (j : ℤ) ≤ (L₀ : ℤ) := by nlinarith
        exact_mod_cast hjn
      refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
      rw [hj_eq, mul_comm, ← hk]
      omega
    have hA''_inter : A'' ⊆ A ∩ P := Finset.subset_inter hA''_sub hA''_sub_P
    have hcard_inter : (#A'' : ℝ) ≤ (#(A ∩ P) : ℝ) := by
      exact_mod_cast Finset.card_le_card hA''_inter
    linarith

end RobustFreimanTwoAddEps

section SharpnessAndExamples

private lemma card_Icc_one_nat (N : ℕ) : #(Finset.Icc (1 : ℤ) N) = N := by
  rw [Int.card_Icc]
  omega

private lemma robustSumset_Icc_le (N : ℕ) :
    #(robustSumset (Finset.Icc (1 : ℤ) N ×ˢ Finset.Icc (1 : ℤ) N)) ≤ 2 * N - 1 := by
  have hsub :
      robustSumset (Finset.Icc (1 : ℤ) N ×ˢ Finset.Icc (1 : ℤ) N) ⊆
        Finset.Icc (2 : ℤ) (2 * (N : ℤ)) := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := mem_robustSumset_iff.mp hs
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_Icc] at hp1 hp2 ⊢
    omega
  have hcard : #(Finset.Icc (2 : ℤ) (2 * (N : ℤ))) = 2 * N - 1 := by
    rw [Int.card_Icc]
    omega
  exact (Finset.card_le_card hsub).trans_eq hcard

private lemma card_outlier_set :
    #(insert (1000 : ℤ) (Finset.Icc (1 : ℤ) 99)) = 100 := by
  have h1000_not : (1000 : ℤ) ∉ Finset.Icc (1 : ℤ) 99 := by
    rw [Finset.mem_Icc]
    omega
  rw [Finset.card_insert_of_notMem h1000_not, Int.card_Icc]
  omega

private lemma outlier_interval_no_short_ap :
    let ε : ℝ := 1 / 100
    let γ : ℝ := 1 / 200
    let A : Finset ℤ := insert 1000 (Finset.Icc (1 : ℤ) 99)
    ¬ ∃ (a₀ d : ℤ) (L : ℕ), 0 < d ∧
      let P := (Finset.range L).image (fun j : ℕ ↦ a₀ + (j : ℤ) * d)
      (#P : ℝ) ≤ (1 + 4 * ε + 20 * γ) * (#A : ℝ) + 4 ∧
      (1 - γ) * (#A : ℝ) ≤ (#(A ∩ P) : ℝ) := by
  dsimp only
  let A : Finset ℤ := insert 1000 (Finset.Icc (1 : ℤ) 99)
  have hA_nat : #A = 100 := card_outlier_set
  have hA_card : (#A : ℝ) = 100 := by exact_mod_cast hA_nat
  rintro ⟨a₀, d, L, hd_pos, hP_ub, hAP_lb⟩
  rw [hA_card] at hP_ub hAP_lb
  have hAP_ge : 100 ≤ #(A ∩ (Finset.range L).image (fun j : ℕ ↦ a₀ + (j : ℤ) * d)) := by
    by_contra hlt
    have hle : (#(A ∩ (Finset.range L).image (fun j : ℕ ↦ a₀ + (j : ℤ) * d)) : ℝ) ≤ 99 := by
      exact_mod_cast Nat.le_pred_of_lt (not_le.mp hlt)
    linarith
  have hAP_eq : A ∩ (Finset.range L).image (fun j : ℕ ↦ a₀ + (j : ℤ) * d) = A :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hA_nat.symm ▸ hAP_ge)
  have hA_sub : A ⊆ (Finset.range L).image (fun j : ℕ ↦ a₀ + (j : ℤ) * d) := by
    rw [← hAP_eq]
    exact Finset.inter_subset_right
  have h1_mem : (1 : ℤ) ∈ (Finset.range L).image (fun j : ℕ ↦ a₀ + (j : ℤ) * d) :=
    hA_sub (Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have h2_mem : (2 : ℤ) ∈ (Finset.range L).image (fun j : ℕ ↦ a₀ + (j : ℤ) * d) :=
    hA_sub (Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have h1000_mem : (1000 : ℤ) ∈ (Finset.range L).image (fun j : ℕ ↦ a₀ + (j : ℤ) * d) :=
    hA_sub (Finset.mem_insert_self 1000 _)
  obtain ⟨j₁, hj₁, hj₁_eq⟩ := Finset.mem_image.mp h1_mem
  obtain ⟨j₂, hj₂, hj₂_eq⟩ := Finset.mem_image.mp h2_mem
  obtain ⟨j₃, hj₃, hj₃_eq⟩ := Finset.mem_image.mp h1000_mem
  rw [Finset.mem_range] at hj₁ hj₂ hj₃
  have hdvd1 : ((j₂ : ℤ) - (j₁ : ℤ)) * d = 1 := by nlinarith
  have hd_eq_1 : d = 1 := by
    have hk_pos : 0 < (j₂ : ℤ) - (j₁ : ℤ) := by nlinarith
    nlinarith
  have hL_ge : 1000 ≤ L := by
    rw [hd_eq_1] at hj₁_eq hj₃_eq
    omega
  have hP_card : #((Finset.range L).image (fun j : ℕ ↦ a₀ + (j : ℤ) * d)) = L := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range L
    · intro i₁ i₂ h
      dsimp only at h
      have hmul : (i₁ : ℤ) * d = (i₂ : ℤ) * d := add_left_cancel h
      have : (i₁ : ℤ) = (i₂ : ℤ) := mul_right_cancel₀ hd_pos.ne' hmul
      exact_mod_cast this
  have hP_ge : (1000 : ℝ) ≤ (#((Finset.range L).image (fun j : ℕ ↦ a₀ + (j : ℤ) * d)) : ℝ) := by
    rw [hP_card]
    exact_mod_cast hL_ge
  linarith

/-- Joint non-vacuity check under standard Lean axioms showing that `ε = 1 / 100`,
`γ = 1 / 100`, `A = Finset.Icc (1 : ℤ) 100`, and `Γ = A ×ˢ A` satisfy all hypotheses of
`robust_freiman_two_add_eps`. -/
private theorem robust_freiman_two_add_eps_hypotheses_nonvacuous :
    ∃ (ε γ : ℝ) (A : Finset ℤ) (Γ : Finset (ℤ × ℤ)),
      0 < ε ∧
      0 < γ ∧
      Γ ⊆ A ×ˢ A ∧
      (1 - γ ^ 2) * (#A : ℝ) ^ 2 ≤ (#Γ : ℝ) ∧
      (#(robustSumset Γ) : ℝ) < (2 + ε) * (#A : ℝ) ∧
      4 * ((ε + 5 * γ) * (#A : ℝ) + 1) ≤ (1 - γ) * (#A : ℝ) - 1 := by
  let A : Finset ℤ := Finset.Icc (1 : ℤ) 100
  have hA_card : (#A : ℝ) = 100 := by
    have : #A = 100 := card_Icc_one_nat 100
    exact_mod_cast this
  refine ⟨1 / 100, 1 / 100, A, A ×ˢ A, by norm_num, by norm_num, Subset.rfl, ?_, ?_, ?_⟩
  · rw [Finset.card_product, Nat.cast_mul, hA_card]
    norm_num
  · have hsum_le : (#(robustSumset (A ×ˢ A)) : ℝ) ≤ 199 := by
      have : #(robustSumset (A ×ˢ A)) ≤ 199 := robustSumset_Icc_le 100
      exact_mod_cast this
    rw [hA_card]
    linarith
  · rw [hA_card]
    norm_num

/-- Sharpness counterexample under standard Lean axioms showing that for `Γ = ∅`,
`#(robustSumset Γ) = 0` and all hypotheses of `robust_freiman_two_add_eps` except the
pair-density condition hold for `ε = 1 / 100`, `γ = 1 / 200`, and
`A = insert 1000 (Finset.Icc 1 99)`, yet no short arithmetic progression captures
`(1 - γ) * #A` elements of `A`. -/
theorem robustSumset_sharpness_empty :
    let ε : ℝ := 1 / 100
    let γ : ℝ := 1 / 200
    let A : Finset ℤ := insert 1000 (Finset.Icc (1 : ℤ) 99)
    let Γ : Finset (ℤ × ℤ) := ∅
    #(robustSumset Γ) = 0 ∧
      (#(robustSumset Γ) : ℝ) < (2 + ε) * (#A : ℝ) ∧
      4 * ((ε + 5 * γ) * (#A : ℝ) + 1) ≤ (1 - γ) * (#A : ℝ) - 1 ∧
      ¬ ∃ (a₀ d : ℤ) (L : ℕ), 0 < d ∧
        let P := (Finset.range L).image (fun j : ℕ ↦ a₀ + (j : ℤ) * d)
        (#P : ℝ) ≤ (1 + 4 * ε + 20 * γ) * (#A : ℝ) + 4 ∧
        (1 - γ) * (#A : ℝ) ≤ (#(A ∩ P) : ℝ) := by
  dsimp only
  have hA_card : (#(insert (1000 : ℤ) (Finset.Icc (1 : ℤ) 99)) : ℝ) = 100 := by
    exact_mod_cast card_outlier_set
  refine ⟨by simp, ?_, ?_, outlier_interval_no_short_ap⟩
  · rw [robustSumset_empty, Finset.card_empty, Nat.cast_zero, hA_card]
    norm_num
  · rw [hA_card]
    norm_num

/-- Hypothesis-sharpness counterexample under standard Lean axioms showing that all remaining
hypotheses of `robust_freiman_two_add_eps` (`0 < ε`, `0 < γ`, `Γ ⊆ A ×ˢ A`,
`(1 - γ^2) * #A^2 ≤ #Γ`, and `4 * ((ε + 5 * γ) * #A + 1) ≤ (1 - γ) * #A - 1`) hold for
`ε = 1 / 100`, `γ = 1 / 200`, `A = insert 1000 (Finset.Icc 1 99)`, and `Γ = A ×ˢ A`, while the
progression conclusion fails when `#(robustSumset Γ) < (2 + ε) * #A` is omitted. -/
theorem robust_freiman_two_add_eps_sharpness_without_sumset :
    ∃ (ε γ : ℝ) (A : Finset ℤ) (Γ : Finset (ℤ × ℤ)),
      0 < ε ∧
      0 < γ ∧
      Γ ⊆ A ×ˢ A ∧
      (1 - γ ^ 2) * (#A : ℝ) ^ 2 ≤ (#Γ : ℝ) ∧
      4 * ((ε + 5 * γ) * (#A : ℝ) + 1) ≤ (1 - γ) * (#A : ℝ) - 1 ∧
      ¬ ∃ (a₀ d : ℤ) (L : ℕ), 0 < d ∧
        let P := (Finset.range L).image (fun j : ℕ ↦ a₀ + (j : ℤ) * d)
        (#P : ℝ) ≤ (1 + 4 * ε + 20 * γ) * (#A : ℝ) + 4 ∧
        (1 - γ) * (#A : ℝ) ≤ (#(A ∩ P) : ℝ) := by
  let A : Finset ℤ := insert 1000 (Finset.Icc (1 : ℤ) 99)
  have hA_card : (#A : ℝ) = 100 := by exact_mod_cast card_outlier_set
  refine ⟨1 / 100, 1 / 200, A, A ×ˢ A, by norm_num, by norm_num, Subset.rfl, ?_, ?_,
    outlier_interval_no_short_ap⟩
  · rw [Finset.card_product, Nat.cast_mul, hA_card]
    norm_num
  · rw [hA_card]
    norm_num

end SharpnessAndExamples

end PaperLib.AdditiveCombinatorics
