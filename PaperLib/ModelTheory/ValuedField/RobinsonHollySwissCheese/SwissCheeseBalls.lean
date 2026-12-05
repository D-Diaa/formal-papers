module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Robinson–Holly Ultrametric Swiss-Cheese Geometry and ACVF $C$-Minimality

This module develops ultrametric Swiss-cheese geometry over valued fields inside
`namespace Valuation` and proves univariate $C$-minimality of algebraically closed valued fields
(ACVF) under standard Lean axioms:

1. **Valuative balls and ultrametric dichotomy** (`Valuation.closedBall`, `Valuation.openBall`,
   `Valuation.IsValuativeBall`, `Valuation.ultrametricBalls_nested_or_disjoint`).
2. **Non-covering property** (`Valuation.NoFiniteProperSubballCover`,
   `Valuation.noFiniteProperSubballCover_of_isAlgClosed`): no valuative ball is a finite union of
   strictly smaller valuative subballs in any algebraically closed valued field.
3. **Holly's Canonical Swiss-Cheese Theorem** (`Valuation.ValuedSwissCheese`,
   `Valuation.IsBallBoolComb`, `Valuation.hollyTheorem_canonicalSwissCheese_decomp`): unique
   decomposition of sets in the ball Boolean algebra as finite disjoint non-merging unions of Swiss
   cheeses.
4. **Newton-polygon root-hole lemma and ACVF $C$-minimality**
   (`Valuation.acvfPoly_valuation_eq_outsideRootHoles`,
   `Valuation.acvfPoly_constantValuation_outsideRootHoles`,
   `Valuation.acvfPoly_valLe_mem_ballBoolComb`, `Valuation.acvfPoly_valLt_mem_ballBoolComb`,
   `Valuation.acvfPoly_valEq_mem_ballBoolComb`, and canonical Swiss-cheese decomposition
   corollaries).
5. **Witnesses**: nontrivial ACVF witness on `ℂ_[2]` and sharpness counterexamples on `ZMod 2`
   (trivial valuation) and `ℚ` (2-adic valuation with finite residue field).
-/

public section

namespace Valuation

open scoped Polynomial

section Balls

variable {K : Type*} {Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

/-- Closed valuative ball around `a` of radius `γ` with respect to `v`. -/
def closedBall (v : Valuation K Γ₀) (a : K) (γ : Γ₀) : Set K := {x : K | v (x - a) ≤ γ}

/-- Definition unfolding lemma for `closedBall`. -/
theorem closedBall_def (v : Valuation K Γ₀) (a : K) (γ : Γ₀) :
    closedBall v a γ = {x : K | v (x - a) ≤ γ} := by rfl

/-- Membership characterization for `closedBall`. -/
@[simp] theorem mem_closedBall_iff {v : Valuation K Γ₀} {a x : K} {γ : Γ₀} :
    x ∈ closedBall v a γ ↔ v (x - a) ≤ γ := by rfl

/-- Every closed ball contains its center. -/
theorem center_mem_closedBall (v : Valuation K Γ₀) (a : K) (γ : Γ₀) :
    a ∈ closedBall v a γ := by simp

/-- Every closed ball is nonempty. -/
theorem closedBall_nonempty (v : Valuation K Γ₀) (a : K) (γ : Γ₀) :
    (closedBall v a γ).Nonempty := ⟨a, center_mem_closedBall v a γ⟩

/-- A closed ball of radius `0` is a singleton. -/
@[simp] theorem closedBall_zero_eq_singleton (v : Valuation K Γ₀) (a : K) :
    closedBall v a 0 = {a} := by ext x; simp [sub_eq_zero]

/-- Open valuative ball around `a` of radius `γ` with respect to `v`. -/
def openBall (v : Valuation K Γ₀) (a : K) (γ : Γ₀) : Set K := {x : K | v (x - a) < γ}

/-- Definition unfolding lemma for `openBall`. -/
theorem openBall_def (v : Valuation K Γ₀) (a : K) (γ : Γ₀) :
    openBall v a γ = {x : K | v (x - a) < γ} := by rfl

/-- Membership characterization for `openBall`. -/
@[simp] theorem mem_openBall_iff {v : Valuation K Γ₀} {a x : K} {γ : Γ₀} :
    x ∈ openBall v a γ ↔ v (x - a) < γ := by rfl

/-- An open ball of positive radius contains its center. -/
theorem center_mem_openBall (v : Valuation K Γ₀) (a : K) {γ : Γ₀} (hγ : 0 < γ) :
    a ∈ openBall v a γ := by simpa using hγ

/-- An open ball of positive radius is nonempty. -/
theorem openBall_nonempty (v : Valuation K Γ₀) (a : K) {γ : Γ₀} (hγ : 0 < γ) :
    (openBall v a γ).Nonempty := ⟨a, center_mem_openBall v a hγ⟩

/-- An open ball of radius `0` is empty. -/
@[simp] theorem openBall_zero_eq_empty (v : Valuation K Γ₀) (a : K) :
    openBall v a 0 = ∅ := by ext x; simp

/-- Every open ball is contained in the closed ball of the same center and radius. -/
theorem openBall_subset_closedBall (v : Valuation K Γ₀) (a : K) (γ : Γ₀) :
    openBall v a γ ⊆ closedBall v a γ := fun _ hx ↦ le_of_lt hx

/-- Any point of a closed ball serves as a center of the same closed ball. -/
theorem closedBall_eq_of_mem {v : Valuation K Γ₀} {a b : K} {γ : Γ₀}
    (hb : b ∈ closedBall v a γ) : closedBall v b γ = closedBall v a γ := Set.ext fun x ↦
  ⟨fun hx ↦ mem_closedBall_iff.mpr (sub_add_sub_cancel x b a ▸ v.map_add_le hx hb),
   fun hx ↦ mem_closedBall_iff.mpr (sub_sub_sub_cancel_right x b a ▸ v.map_sub_le hx hb)⟩

/-- Any point of an open ball serves as a center of the same open ball. -/
theorem openBall_eq_of_mem {v : Valuation K Γ₀} {a b : K} {γ : Γ₀}
    (hb : b ∈ openBall v a γ) : openBall v b γ = openBall v a γ := Set.ext fun x ↦
  ⟨fun hx ↦ mem_openBall_iff.mpr (sub_add_sub_cancel x b a ▸ v.map_add_lt hx hb),
   fun hx ↦ mem_openBall_iff.mpr (sub_sub_sub_cancel_right x b a ▸ v.map_sub_lt hx hb)⟩

/-- Predicate characterizing generalized valuative balls: `Set.univ`, singletons `{a}`,
closed balls `closedBall v a γ`, and positive-radius open balls `openBall v a γ`. -/
def IsValuativeBall (v : Valuation K Γ₀) (S : Set K) : Prop :=
  S = Set.univ ∨ (∃ a : K, S = {a}) ∨ (∃ (a : K) (γ : Γ₀), S = closedBall v a γ) ∨
    (∃ (a : K) (γ : Γ₀), 0 < γ ∧ S = openBall v a γ)

/-- Definition unfolding lemma for `IsValuativeBall`. -/
theorem isValuativeBall_def (v : Valuation K Γ₀) (S : Set K) :
    IsValuativeBall v S = (S = Set.univ ∨ (∃ a : K, S = {a}) ∨
      (∃ (a : K) (γ : Γ₀), S = closedBall v a γ) ∨
      (∃ (a : K) (γ : Γ₀), 0 < γ ∧ S = openBall v a γ)) := by rfl

/-- `Set.univ` is a valuative ball. -/
@[simp] theorem isValuativeBall_univ (v : Valuation K Γ₀) : IsValuativeBall v Set.univ := Or.inl rfl

/-- Singletons `{a}` are valuative balls. -/
@[simp] theorem isValuativeBall_singleton (v : Valuation K Γ₀) (a : K) : IsValuativeBall v {a} :=
  Or.inr (Or.inl ⟨a, rfl⟩)

/-- Closed balls are valuative balls. -/
@[simp] theorem isValuativeBall_closedBall (v : Valuation K Γ₀) (a : K) (γ : Γ₀) :
    IsValuativeBall v (closedBall v a γ) := Or.inr (Or.inr (Or.inl ⟨a, γ, rfl⟩))

/-- Positive-radius open balls are valuative balls. -/
theorem isValuativeBall_openBall (v : Valuation K Γ₀) (a : K) {γ : Γ₀} (hγ : 0 < γ) :
    IsValuativeBall v (openBall v a γ) := Or.inr (Or.inr (Or.inr ⟨a, γ, hγ, rfl⟩))

/-- Every valuative ball is nonempty. -/
theorem IsValuativeBall.nonempty {v : Valuation K Γ₀} {S : Set K} (hS : IsValuativeBall v S) :
    S.Nonempty := by
  rcases hS with rfl | ⟨a, rfl⟩ | ⟨a, γ, rfl⟩ | ⟨a, γ, hγ, rfl⟩ <;>
    [exact ⟨0, Set.mem_univ 0⟩; exact ⟨a, rfl⟩;
     exact closedBall_nonempty v a γ; exact openBall_nonempty v a hγ]

private theorem isValuativeBall_centered_at {v : Valuation K Γ₀} {S : Set K}
    (hS : IsValuativeBall v S) {p : K} (hp : p ∈ S) :
    S = Set.univ ∨ S = {p} ∨ (∃ γ : Γ₀, S = closedBall v p γ) ∨
      (∃ γ : Γ₀, 0 < γ ∧ S = openBall v p γ) := by
  rcases hS with rfl | ⟨a, rfl⟩ | ⟨a, γ, rfl⟩ | ⟨a, γ, hγ, rfl⟩
  · exact Or.inl rfl
  · exact (Set.mem_singleton_iff.mp hp) ▸ Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨γ, (closedBall_eq_of_mem hp).symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨γ, hγ, (openBall_eq_of_mem hp).symm⟩))

/-- **Strict Ultrametric Dichotomy**: any two valuative balls in a valued field are either disjoint
or one is contained in the other. -/
theorem ultrametricBalls_nested_or_disjoint {v : Valuation K Γ₀} {B₁ B₂ : Set K}
    (h₁ : IsValuativeBall v B₁) (h₂ : IsValuativeBall v B₂) :
    Disjoint B₁ B₂ ∨ B₁ ⊆ B₂ ∨ B₂ ⊆ B₁ := by
  by_cases hdisj : Disjoint B₁ B₂
  · exact Or.inl hdisj
  · right; obtain ⟨p, hp₁, hp₂⟩ := Set.not_disjoint_iff.mp hdisj
    rcases isValuativeBall_centered_at h₁ hp₁ with rfl | rfl | ⟨γ₁, rfl⟩ | ⟨γ₁, _, rfl⟩ <;>
    rcases isValuativeBall_centered_at h₂ hp₂ with rfl | rfl | ⟨γ₂, rfl⟩ | ⟨γ₂, _, rfl⟩
    all_goals try first
      | exact Or.inl (Set.subset_univ _)
      | exact Or.inr (Set.subset_univ _)
      | exact Or.inl (Set.singleton_subset_iff.mpr hp₂)
      | exact Or.inr (Set.singleton_subset_iff.mpr hp₁)
    · exact (le_total γ₁ γ₂).imp (fun h _ hx ↦ le_trans hx h) (fun h _ hx ↦ le_trans hx h)
    · exact (lt_or_ge γ₁ γ₂).imp (fun h _ hx ↦ lt_of_le_of_lt hx h)
        (fun h _ hx ↦ le_of_lt (lt_of_lt_of_le hx h))
    · exact (lt_or_ge γ₂ γ₁).symm.imp (fun h _ hx ↦ le_of_lt (lt_of_lt_of_le hx h))
        (fun h _ hx ↦ lt_of_le_of_lt hx h)
    · exact (le_total γ₁ γ₂).imp (fun h _ hx ↦ lt_of_lt_of_le hx h)
        (fun h _ hx ↦ lt_of_lt_of_le hx h)

/-- The nonempty intersection of two valuative balls is a valuative ball. -/
theorem IsValuativeBall.inter_of_nonempty {v : Valuation K Γ₀} {B₁ B₂ : Set K}
    (h₁ : IsValuativeBall v B₁) (h₂ : IsValuativeBall v B₂) (hne : (B₁ ∩ B₂).Nonempty) :
    IsValuativeBall v (B₁ ∩ B₂) :=
  (ultrametricBalls_nested_or_disjoint h₁ h₂).elim
    (fun hd ↦ absurd hd (Set.not_disjoint_iff_nonempty_inter.mpr hne))
    (Or.elim · (fun hsub ↦ (Set.inter_eq_left.mpr hsub).symm ▸ h₁)
      fun hsub ↦ (Set.inter_eq_right.mpr hsub).symm ▸ h₂)

end Balls

section NonCovering

variable {K : Type*} {Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

/-- **Non-covering property**: no valuative ball can be covered by finitely many strictly smaller
valuative subballs. -/
def NoFiniteProperSubballCover (v : Valuation K Γ₀) : Prop :=
  ∀ (B : Set K), IsValuativeBall v B →
    ∀ (ℋ : Finset (Set K)), (∀ H ∈ ℋ, IsValuativeBall v H) →
      (∀ H ∈ ℋ, H ⊂ B) → ¬ (B ⊆ ⋃ H ∈ ℋ, H)

/-- Definition unfolding lemma for `NoFiniteProperSubballCover`. -/
theorem noFiniteProperSubballCover_def (v : Valuation K Γ₀) :
    NoFiniteProperSubballCover v =
      (∀ (B : Set K), IsValuativeBall v B →
        ∀ (ℋ : Finset (Set K)), (∀ H ∈ ℋ, IsValuativeBall v H) →
          (∀ H ∈ ℋ, H ⊂ B) → ¬ (B ⊆ ⋃ H ∈ ℋ, H)) := by rfl

/-- Pointwise existence form of `NoFiniteProperSubballCover`. -/
theorem noFiniteProperSubballCover_iff_exists_notMem (v : Valuation K Γ₀) :
    NoFiniteProperSubballCover v ↔
      ∀ (B : Set K), IsValuativeBall v B →
        ∀ (ℋ : Finset (Set K)), (∀ H ∈ ℋ, IsValuativeBall v H) →
          (∀ H ∈ ℋ, H ⊂ B) → ∃ x ∈ B, ∀ H ∈ ℋ, x ∉ H := by
  simp only [noFiniteProperSubballCover_def, Set.not_subset, Set.mem_iUnion, exists_prop,
    not_exists, not_and]

private theorem ball_sub_lt_of_mem_of_notMem {v : Valuation K Γ₀} {H : Set K}
    (hH : IsValuativeBall v H) {b y : K} (hb : b ∈ H) (hy : y ∉ H) :
    ∀ z ∈ H, v (z - b) < v (y - b) := by
  rcases isValuativeBall_centered_at hH hb with rfl | rfl | ⟨γ, rfl⟩ | ⟨γ, _, rfl⟩
  · exact absurd (Set.mem_univ y) hy
  · rintro z rfl
    simpa using (Valuation.pos_iff v).mpr (sub_ne_zero.mpr fun h ↦ hy (by rw [h]; rfl))
  · rw [mem_closedBall_iff] at hy; exact fun _ hz ↦ lt_of_le_of_lt hz (not_le.mp hy)
  · rw [mem_openBall_iff] at hy; exact fun _ hz ↦ lt_of_lt_of_le hz (not_lt.mp hy)

private theorem exists_witness_pair {v : Valuation K Γ₀} {B : Set K} {ℋ : Finset (Set K)}
    (hℋ_ball : ∀ H ∈ ℋ, IsValuativeBall v H) (hℋ_sub : ∀ H ∈ ℋ, H ⊂ B) :
    ∃ (b y : Set K → K), (∀ H ∈ ℋ, b H ∈ H) ∧ (∀ H ∈ ℋ, y H ∈ B) ∧ (∀ H ∈ ℋ, y H ∉ H) := by
  classical
  have hy : ∀ H ∈ ℋ, ∃ y ∈ B, y ∉ H := fun H hH ↦
    Set.not_subset.mp fun hs ↦ (hℋ_sub H hH).ne (Set.Subset.antisymm (hℋ_sub H hH).subset hs)
  exact ⟨fun H ↦ if hH : H ∈ ℋ then (hℋ_ball H hH).nonempty.choose else 0,
    fun H ↦ if hH : H ∈ ℋ then (hy H hH).choose else 0,
    fun H hH ↦ by simpa [hH] using (hℋ_ball H hH).nonempty.choose_spec,
    fun H hH ↦ by simpa [hH] using (hy H hH).choose_spec.1,
    fun H hH ↦ by simpa [hH] using (hy H hH).choose_spec.2⟩

private theorem closedBall_range_avoid [IsAlgClosed K] (v : Valuation K Γ₀)
    (a c₀ : K) (hc₀ : c₀ ≠ 0) (ℋ : Finset (Set K))
    (hℋ_ball : ∀ H ∈ ℋ, IsValuativeBall v H) (hℋ_sub : ∀ H ∈ ℋ, H ⊂ closedBall v a (v c₀)) :
    ∃ x ∈ closedBall v a (v c₀), ∀ H ∈ ℋ, x ∉ H := by
  classical
  by_cases hne : ℋ.Nonempty
  · obtain ⟨b, y, hb_mem, hy_mem, hy_not⟩ := exists_witness_pair hℋ_ball hℋ_sub
    let w : Set K → K := fun H ↦ (b H - a) / c₀
    have hw_le : ∀ H ∈ ℋ, v (w H) ≤ 1 := fun H hH ↦ by
      simpa [w, Valuation.map_div] using (div_le_one₀ ((Valuation.pos_iff v).mpr hc₀)).mpr
        ((hℋ_sub H hH).subset (hb_mem H hH))
    let Q : K[X] := ∏ H ∈ ℋ, (Polynomial.X - Polynomial.C (w H))
    have hP_deg : (1 + Q).degree ≠ 0 := by
      have h1lt : (1 : K[X]).natDegree < Q.natDegree := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
        simpa using hne.card_pos
      intro h; have h0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h)
      rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1lt] at h0; omega
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (1 + Q) hP_deg
    have hQ_eval : ∏ H ∈ ℋ, (z - w H) = -1 := by
      have h1Q : 1 + Q.eval z = 0 := by simpa using hz
      exact eq_neg_of_add_eq_zero_right ((by simp [Q, Polynomial.eval_prod] :
        Q.eval z = ∏ H ∈ ℋ, (z - w H)) ▸ h1Q)
    have hz_le : v z ≤ 1 := by_contra fun hz_gt ↦ by
      push Not at hz_gt
      have hvprod : v (∏ H ∈ ℋ, (z - w H)) = v z ^ ℋ.card := by
        rw [map_prod, Finset.prod_congr rfl fun H hH ↦
          v.map_sub_eq_of_lt_left (lt_of_le_of_lt (hw_le H hH) hz_gt), Finset.prod_const]
      rw [hQ_eval, Valuation.map_neg, Valuation.map_one] at hvprod
      exact (lt_irrefl (1 : Γ₀)) (hvprod ▸ one_lt_pow₀ hz_gt hne.card_ne_zero)
    have hzw_eq : ∀ H ∈ ℋ, v (z - w H) = 1 := fun H hH ↦ by
      have hprod_le : ∏ H' ∈ ℋ.erase H, v (z - w H') ≤ 1 := Finset.prod_le_one
        fun H' hH' ↦ v.map_sub_le hz_le (hw_le H' (Finset.mem_of_mem_erase hH'))
      have h1 : (1 : Γ₀) = v (z - w H) * ∏ H' ∈ ℋ.erase H, v (z - w H') := by
        rw [← show v (∏ H' ∈ ℋ, (z - w H')) = 1 by
            rw [hQ_eval, Valuation.map_neg, Valuation.map_one],
          map_prod, ← Finset.mul_prod_erase ℋ (fun H' ↦ v (z - w H')) hH]
      exact le_antisymm (v.map_sub_le hz_le (hw_le H hH))
        (h1 ▸ (mul_le_mul_of_nonneg_left hprod_le zero_le).trans_eq (mul_one _))
    refine ⟨a + c₀ * z, ?_, fun H hH hxH ↦ ?_⟩
    · rw [mem_closedBall_iff, show (a + c₀ * z) - a = c₀ * z by ring, Valuation.map_mul]
      simpa using mul_le_mul_of_nonneg_left hz_le (zero_le : (0 : Γ₀) ≤ v c₀)
    · have hvx : v ((a + c₀ * z) - b H) = v c₀ := by
        rw [show (a + c₀ * z) - b H = c₀ * (z - w H) by dsimp [w]; field_simp [hc₀]; ring,
          Valuation.map_mul, hzw_eq H hH, mul_one]
      have hlt := ball_sub_lt_of_mem_of_notMem (hℋ_ball H hH) (hb_mem H hH) (hy_not H hH) _ hxH
      have hyb : v (y H - b H) ≤ v c₀ := by
        rw [show y H - b H = (y H - a) - (b H - a) by ring]
        exact v.map_sub_le (hy_mem H hH) ((hℋ_sub H hH).subset (hb_mem H hH))
      exact (lt_irrefl (v c₀)) (lt_of_lt_of_le (hvx ▸ hlt) hyb)
  · exact ⟨a, center_mem_closedBall v a (v c₀), by simp [Finset.not_nonempty_iff_eq_empty.mp hne]⟩

private theorem not_isNontrivial_ball_eq_singleton_or_univ {v : Valuation K Γ₀}
    (htriv : ¬ v.IsNontrivial) {H : Set K} (hH : IsValuativeBall v H) :
    H = Set.univ ∨ ∃ a : K, H = {a} := by
  have hval : ∀ x : K, x ≠ 0 → v x = 1 := fun x hx ↦
    by_contra fun hne ↦ htriv ⟨⟨x, (Valuation.ne_zero_iff v).mpr hx, hne⟩⟩
  rcases hH with rfl | ⟨a, rfl⟩ | ⟨a, γ, rfl⟩ | ⟨a, γ, hγ, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨a, rfl⟩
  · by_cases hle : 1 ≤ γ
    · left; ext x; simp only [mem_closedBall_iff, Set.mem_univ, iff_true]
      by_cases h : x - a = 0 <;> simp [h, hval, hle]
    · exact Or.inr ⟨a, by ext x; exact ⟨fun hx ↦ by_contra fun hne ↦
        hle (hval _ (sub_ne_zero.mpr hne) ▸ hx), fun hx ↦ by simp [Set.mem_singleton_iff.mp hx]⟩⟩
  · by_cases hlt : 1 < γ
    · left; ext x; simp only [mem_openBall_iff, Set.mem_univ, iff_true]
      by_cases h : x - a = 0 <;> simp [h, hval, hγ, hlt]
    · exact Or.inr ⟨a, by ext x; exact ⟨fun hx ↦ by_contra fun hne ↦
        hlt (hval _ (sub_ne_zero.mpr hne) ▸ hx), fun hx ↦ by
          simp [Set.mem_singleton_iff.mp hx, hγ]⟩⟩

/-- **ACVF Non-Covering Theorem**: in any algebraically closed field equipped with any valuation,
no valuative ball is a finite union of strictly smaller valuative subballs. -/
theorem noFiniteProperSubballCover_of_isAlgClosed [IsAlgClosed K] (v : Valuation K Γ₀) :
    NoFiniteProperSubballCover v := by
  classical
  rw [noFiniteProperSubballCover_iff_exists_notMem]
  intro B hB ℋ hℋ_ball hℋ_sub
  by_cases hne : ℋ.Nonempty
  · obtain ⟨b, y, hb_mem, hy_mem, hy_not⟩ := exists_witness_pair hℋ_ball hℋ_sub
    have h_not_singleton : ∀ a : K, B ≠ {a} := fun a ha ↦
      let ⟨H, hH⟩ := hne
      hy_not H hH ((by simpa [ha] using hy_mem H hH : y H = a).symm ▸
        (by simpa [ha] using (hℋ_sub H hH).subset (hb_mem H hH) : b H = a) ▸ hb_mem H hH)
    have avoid_of_gt : ∀ (a d : K), (∀ H ∈ ℋ, max (v (b H - a)) (v (y H - b H)) < v d) →
        ∀ H ∈ ℋ, a + d ∉ H := fun a d hd H hH hxH ↦ by
      have hxb : v ((a + d) - b H) = v d := by
        rw [show (a + d) - b H = d - (b H - a) by ring]
        exact v.map_sub_eq_of_lt_left (lt_of_le_of_lt (le_max_left _ _) (hd H hH))
      have hlt := ball_sub_lt_of_mem_of_notMem (hℋ_ball H hH) (hb_mem H hH) (hy_not H hH) _ hxH
      exact (lt_irrefl (v d)) (lt_trans (hxb ▸ hlt) (lt_of_le_of_lt (le_max_right _ _) (hd H hH)))
    have exists_max_g : ∀ a : K, ∃ (H₀ : Set K) (c₀ : K), H₀ ∈ ℋ ∧
        v c₀ = max (v (b H₀ - a)) (v (y H₀ - b H₀)) ∧
        ∀ H ∈ ℋ, max (v (b H - a)) (v (y H - b H)) ≤ v c₀ := fun a ↦
      let ⟨H₀, hH₀, hmax⟩ := Finset.exists_max_image ℋ
        (fun H ↦ max (v (b H - a)) (v (y H - b H))) hne
      (le_total (v (b H₀ - a)) (v (y H₀ - b H₀))).elim
        (fun h ↦ ⟨H₀, y H₀ - b H₀, hH₀, (max_eq_right h).symm,
          fun H hH ↦ (max_eq_right h).symm ▸ hmax H hH⟩)
        fun h ↦ ⟨H₀, b H₀ - a, hH₀, (max_eq_left h).symm,
          fun H hH ↦ (max_eq_left h).symm ▸ hmax H hH⟩
    have open_avoid : ∀ (a : K) (γ : Γ₀), 0 < γ → B = openBall v a γ →
        ∃ x ∈ B, ∀ H ∈ ℋ, x ∉ H := fun a γ _ hBa ↦ by
      subst hBa; obtain ⟨H₀, c₀, hH₀, hc₀, hmax⟩ := exists_max_g a
      have hg_lt : v c₀ < γ := by
        rw [hc₀]
        have hb0 : v (b H₀ - a) < γ := (hℋ_sub H₀ hH₀).subset (hb_mem H₀ hH₀)
        exact max_lt hb0 (by
          rw [show y H₀ - b H₀ = (y H₀ - a) - (b H₀ - a) by ring]
          exact v.map_sub_lt (hy_mem H₀ hH₀) hb0)
      by_cases hmid : ∃ d : K, v c₀ < v d ∧ v d < γ
      · exact let ⟨d, hd₁, hd₂⟩ := hmid
          ⟨a + d, by simpa [mem_openBall_iff] using hd₂,
            avoid_of_gt a d fun H hH ↦ lt_of_le_of_lt (hmax H hH) hd₁⟩
      · push Not at hmid
        have hBeq : openBall v a γ = closedBall v a (v c₀) := by
          ext x; simp only [mem_openBall_iff, mem_closedBall_iff]
          exact ⟨fun hx ↦ by_contra fun hgt ↦ (lt_irrefl γ)
            (lt_of_le_of_lt (hmid (x - a) (not_le.mp hgt)) hx), fun hx ↦ lt_of_le_of_lt hx hg_lt⟩
        by_cases hc₀0 : c₀ = 0
        · rw [hc₀0, Valuation.map_zero, closedBall_zero_eq_singleton] at hBeq
          exact absurd hBeq (h_not_singleton a)
        · rw [hBeq] at hℋ_sub ⊢; exact closedBall_range_avoid v a c₀ hc₀0 ℋ hℋ_ball hℋ_sub
    rcases hB with rfl | ⟨a, rfl⟩ | ⟨a, γ, rfl⟩ | ⟨a, γ, hγ, rfl⟩
    · by_cases hnt : v.IsNontrivial
      · obtain ⟨t, ht⟩ := hnt.exists_one_lt; obtain ⟨_, m, _, _, hmax⟩ := exists_max_g 0
        obtain ⟨d, hd⟩ : ∃ d : K, v m < v d := by
          by_cases hm0 : m = 0; · exact ⟨1, by simp [hm0]⟩
          · exact ⟨m * t, by rw [Valuation.map_mul]; simpa using
              mul_lt_mul_of_pos_left ht ((Valuation.pos_iff v).mpr hm0)⟩
        exact ⟨0 + d, Set.mem_univ _, avoid_of_gt 0 d fun H hH ↦ lt_of_le_of_lt (hmax H hH) hd⟩
      · obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (ℋ.image b)
        refine ⟨x, Set.mem_univ x, fun H hH hxH ↦ ?_⟩
        rcases not_isNontrivial_ball_eq_singleton_or_univ hnt (hℋ_ball H hH) with hU | ⟨p, hp⟩
        · exact absurd hU (hℋ_sub H hH).ne
        · exact hx (Finset.mem_image.mpr ⟨H, hH, (by simpa [hp] using hb_mem H hH : b H = p).trans
            (by simpa [hp] using hxH : x = p).symm⟩)
    · exact absurd rfl (h_not_singleton a)
    · by_cases hrange : ∃ c₀ : K, c₀ ≠ 0 ∧ v c₀ = γ
      · obtain ⟨c₀, hc₀, rfl⟩ := hrange; exact closedBall_range_avoid v a c₀ hc₀ ℋ hℋ_ball hℋ_sub
      · by_cases hγ0 : γ = 0
        · exact absurd (hγ0 ▸ closedBall_zero_eq_singleton v a) (h_not_singleton a)
        · have hBeq : closedBall v a γ = openBall v a γ := by
            ext x; simp only [mem_closedBall_iff, mem_openBall_iff]
            refine ⟨fun hx ↦ lt_of_le_of_ne hx fun heq ↦ hrange ⟨x - a, ?_, heq⟩, le_of_lt⟩
            intro h0; rw [h0, Valuation.map_zero] at heq; exact hγ0 heq.symm
          exact open_avoid a γ (zero_lt_iff.mpr hγ0) hBeq
    · exact open_avoid a γ hγ rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    exact let ⟨x, hx⟩ := hB.nonempty; ⟨x, hx, fun _ hH ↦ by simp at hH⟩

end NonCovering

section SwissCheese

variable {K : Type*} {Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

/-- **Valued Swiss Cheese**: a valuative ball `outer` minus finitely many pairwise-disjoint
strictly smaller valuative subballs `holes`. -/
@[ext]
structure ValuedSwissCheese (v : Valuation K Γ₀) where
  /-- Outer generalized valuative ball. -/
  outer : Set K
  outer_isBall : IsValuativeBall v outer
  /-- Finite set of pairwise-disjoint strict subball holes removed from `outer`. -/
  holes : Finset (Set K)
  holes_isBall : ∀ H ∈ holes, IsValuativeBall v H
  holes_ssubset : ∀ H ∈ holes, H ⊂ outer
  holes_pairwiseDisjoint : (holes : Set (Set K)).Pairwise Disjoint

/-- Extensionality equivalence for `ValuedSwissCheese`. -/
theorem valuedSwissCheese_ext_iff {v : Valuation K Γ₀} {S₁ S₂ : ValuedSwissCheese v} :
    S₁ = S₂ ↔ S₁.outer = S₂.outer ∧ S₁.holes = S₂.holes :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨ho, hh⟩ ↦ ValuedSwissCheese.ext ho hh⟩

/-- Underlying subset of `K` represented by a `ValuedSwissCheese`. -/
def ValuedSwissCheese.toSet {v : Valuation K Γ₀} (S : ValuedSwissCheese v) : Set K :=
  S.outer \ ⋃ H ∈ S.holes, H

/-- Unfolding lemma for `ValuedSwissCheese.toSet`. -/
theorem ValuedSwissCheese.toSet_def {v : Valuation K Γ₀} (S : ValuedSwissCheese v) :
    S.toSet = S.outer \ ⋃ H ∈ S.holes, H := by rfl

/-- Membership characterization for `ValuedSwissCheese.toSet`. -/
@[simp] theorem ValuedSwissCheese.mem_toSet_iff {v : Valuation K Γ₀} {S : ValuedSwissCheese v}
    {x : K} : x ∈ S.toSet ↔ x ∈ S.outer ∧ ∀ H ∈ S.holes, x ∉ H := by
  simp [ValuedSwissCheese.toSet_def]

/-- A Swiss cheese is a subset of its outer ball. -/
theorem ValuedSwissCheese.toSet_subset_outer {v : Valuation K Γ₀} (S : ValuedSwissCheese v) :
    S.toSet ⊆ S.outer := fun _ hx ↦ (ValuedSwissCheese.mem_toSet_iff.mp hx).1

/-- Every hole of a Swiss cheese is disjoint from `S.toSet`. -/
theorem ValuedSwissCheese.hole_disjoint_toSet {v : Valuation K Γ₀} (S : ValuedSwissCheese v)
    {H : Set K} (hH : H ∈ S.holes) : Disjoint H S.toSet :=
  Set.disjoint_left.mpr fun _ hxH hxS ↦ (ValuedSwissCheese.mem_toSet_iff.mp hxS).2 H hH hxH

/-- Under the non-covering property, every `ValuedSwissCheese` is nonempty. -/
theorem ValuedSwissCheese.toSet_nonempty {v : Valuation K Γ₀}
    (hnc : NoFiniteProperSubballCover v) (S : ValuedSwissCheese v) : S.toSet.Nonempty :=
  let ⟨x, hxO, hxU⟩ := Set.not_subset.mp
    (hnc S.outer S.outer_isBall S.holes S.holes_isBall S.holes_ssubset); ⟨x, hxO, hxU⟩

/-- Construct a hole-free `ValuedSwissCheese` from a single valuative ball. -/
def ValuedSwissCheese.ofBall {v : Valuation K Γ₀} (B : Set K) (hB : IsValuativeBall v B) :
    ValuedSwissCheese v :=
  { outer := B, outer_isBall := hB, holes := ∅,
    holes_isBall := by simp, holes_ssubset := by simp, holes_pairwiseDisjoint := by simp }

@[simp] theorem ValuedSwissCheese.outer_ofBall {v : Valuation K Γ₀} {B : Set K}
    (hB : IsValuativeBall v B) : (ValuedSwissCheese.ofBall B hB).outer = B := by rfl

@[simp] theorem ValuedSwissCheese.holes_ofBall {v : Valuation K Γ₀} {B : Set K}
    (hB : IsValuativeBall v B) : (ValuedSwissCheese.ofBall B hB).holes = ∅ := by rfl

@[simp] theorem ValuedSwissCheese.toSet_ofBall {v : Valuation K Γ₀} {B : Set K}
    (hB : IsValuativeBall v B) : (ValuedSwissCheese.ofBall B hB).toSet = B := by ext x; simp

/-- Boolean algebra of subsets of `K` generated by valuative balls. -/
inductive IsBallBoolComb (v : Valuation K Γ₀) : Set K → Prop
  | ball {S : Set K} : IsValuativeBall v S → IsBallBoolComb v S
  | empty : IsBallBoolComb v ∅
  | compl {E : Set K} : IsBallBoolComb v E → IsBallBoolComb v Eᶜ
  | union {E₁ E₂ : Set K} : IsBallBoolComb v E₁ → IsBallBoolComb v E₂ →
      IsBallBoolComb v (E₁ ∪ E₂)

/-- `Set.univ` lies in `IsBallBoolComb`. -/
@[simp] theorem isBallBoolComb_univ (v : Valuation K Γ₀) : IsBallBoolComb v Set.univ :=
  IsBallBoolComb.ball (isValuativeBall_univ v)

/-- Singletons lie in `IsBallBoolComb`. -/
@[simp] theorem isBallBoolComb_singleton (v : Valuation K Γ₀) (a : K) : IsBallBoolComb v {a} :=
  IsBallBoolComb.ball (isValuativeBall_singleton v a)

/-- Closed balls lie in `IsBallBoolComb`. -/
@[simp] theorem isBallBoolComb_closedBall (v : Valuation K Γ₀) (a : K) (γ : Γ₀) :
    IsBallBoolComb v (closedBall v a γ) := IsBallBoolComb.ball (isValuativeBall_closedBall v a γ)

/-- All open balls lie in `IsBallBoolComb` (including `γ = 0`, which is empty). -/
@[simp] theorem isBallBoolComb_openBall (v : Valuation K Γ₀) (a : K) (γ : Γ₀) :
    IsBallBoolComb v (openBall v a γ) := by
  rcases eq_or_lt_of_le (zero_le : (0 : Γ₀) ≤ γ) with hγ | hγ
  · rw [← hγ, openBall_zero_eq_empty]; exact IsBallBoolComb.empty
  · exact IsBallBoolComb.ball (isValuativeBall_openBall v a hγ)

/-- `IsBallBoolComb` is closed under intersections. -/
theorem IsBallBoolComb.inter {v : Valuation K Γ₀} {E₁ E₂ : Set K}
    (h₁ : IsBallBoolComb v E₁) (h₂ : IsBallBoolComb v E₂) : IsBallBoolComb v (E₁ ∩ E₂) :=
  (show E₁ ∩ E₂ = (E₁ᶜ ∪ E₂ᶜ)ᶜ by ext x; simp) ▸ (h₁.compl.union h₂.compl).compl

/-- `IsBallBoolComb` is closed under set differences. -/
theorem IsBallBoolComb.sdiff {v : Valuation K Γ₀} {E₁ E₂ : Set K}
    (h₁ : IsBallBoolComb v E₁) (h₂ : IsBallBoolComb v E₂) : IsBallBoolComb v (E₁ \ E₂) :=
  h₁.inter h₂.compl

/-- `IsBallBoolComb` is closed under finite unions. -/
theorem IsBallBoolComb.biUnion {ι : Type*} {v : Valuation K Γ₀} (s : Finset ι)
    {f : ι → Set K} (hf : ∀ i ∈ s, IsBallBoolComb v (f i)) :
    IsBallBoolComb v (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsBallBoolComb.empty (v := v)
  | @insert a s _ ih =>
    rw [show (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i by ext x; simp [Finset.mem_insert]]
    exact IsBallBoolComb.union (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `IsBallBoolComb` is closed under finite intersections. -/
theorem IsBallBoolComb.biInter {ι : Type*} {v : Valuation K Γ₀} (s : Finset ι)
    {f : ι → Set K} (hf : ∀ i ∈ s, IsBallBoolComb v (f i)) :
    IsBallBoolComb v (⋂ i ∈ s, f i) :=
  (show (⋂ i ∈ s, f i) = (⋃ i ∈ s, (f i)ᶜ)ᶜ by ext x; simp) ▸
    (IsBallBoolComb.biUnion s fun i hi ↦ (hf i hi).compl).compl

/-- Every `ValuedSwissCheese` lies in `IsBallBoolComb`. -/
theorem IsBallBoolComb.swissCheese {v : Valuation K Γ₀} (S : ValuedSwissCheese v) :
    IsBallBoolComb v S.toSet := S.toSet_def ▸ (IsBallBoolComb.ball S.outer_isBall).sdiff
  (IsBallBoolComb.biUnion S.holes fun H hH ↦ IsBallBoolComb.ball (S.holes_isBall H hH))

/-- Canonical Swiss-cheese decomposition predicate: `E` is the union of `𝒞`, the cheeses in `𝒞`
have pairwise disjoint carrier sets, and no outer ball of one cheese equals a hole of another. -/
def IsCanonicalSwissCheeseDecomp (v : Valuation K Γ₀) (E : Set K)
    (𝒞 : Finset (ValuedSwissCheese v)) : Prop :=
  E = (⋃ S ∈ 𝒞, S.toSet) ∧
    (𝒞 : Set (ValuedSwissCheese v)).Pairwise (fun S₁ S₂ ↦ Disjoint S₁.toSet S₂.toSet) ∧
    ∀ S₁ ∈ 𝒞, ∀ S₂ ∈ 𝒞, S₁.outer ∉ S₂.holes

/-- Unfolding lemma for `IsCanonicalSwissCheeseDecomp`. -/
theorem isCanonicalSwissCheeseDecomp_def (v : Valuation K Γ₀) (E : Set K)
    (𝒞 : Finset (ValuedSwissCheese v)) :
    IsCanonicalSwissCheeseDecomp v E 𝒞 = (E = (⋃ S ∈ 𝒞, S.toSet) ∧
      (𝒞 : Set (ValuedSwissCheese v)).Pairwise (fun S₁ S₂ ↦ Disjoint S₁.toSet S₂.toSet) ∧
      ∀ S₁ ∈ 𝒞, ∀ S₂ ∈ 𝒞, S₁.outer ∉ S₂.holes) := by rfl

/-- Characterization lemma for `IsCanonicalSwissCheeseDecomp`. -/
theorem isCanonicalSwissCheeseDecomp_iff {v : Valuation K Γ₀} {E : Set K}
    {𝒞 : Finset (ValuedSwissCheese v)} :
    IsCanonicalSwissCheeseDecomp v E 𝒞 ↔ E = (⋃ S ∈ 𝒞, S.toSet) ∧
      (∀ S₁ ∈ 𝒞, ∀ S₂ ∈ 𝒞, S₁ ≠ S₂ → Disjoint S₁.toSet S₂.toSet) ∧
      (∀ S₁ ∈ 𝒞, ∀ S₂ ∈ 𝒞, S₁.outer ∉ S₂.holes) := by rfl

private noncomputable def interBalls (ℋ₁ ℋ₂ : Finset (Set K)) : Finset (Set K) := by
  classical
  exact ℋ₁.filter (fun H₁ ↦ ∃ H₂ ∈ ℋ₂, H₁ ⊆ H₂) ∪ ℋ₂.filter (fun H₂ ↦ ∃ H₁ ∈ ℋ₁, H₂ ⊆ H₁)

omit [Field K] in
private theorem mem_interBalls_subset {ℋ₁ ℋ₂ : Finset (Set K)} {H : Set K}
    (hH : H ∈ interBalls ℋ₁ ℋ₂) : (∃ H₁ ∈ ℋ₁, H ⊆ H₁) ∧ (∃ H₂ ∈ ℋ₂, H ⊆ H₂) := by
  classical
  simp only [interBalls, Finset.mem_union, Finset.mem_filter] at hH
  exact hH.elim (fun ⟨h1, h2⟩ ↦ ⟨⟨H, h1, le_rfl⟩, h2⟩) (fun ⟨h2, h1⟩ ↦ ⟨h1, ⟨H, h2, le_rfl⟩⟩)

private theorem mem_interBalls_isBall {v : Valuation K Γ₀} {ℋ₁ ℋ₂ : Finset (Set K)}
    (h₁ : ∀ H ∈ ℋ₁, IsValuativeBall v H) (h₂ : ∀ H ∈ ℋ₂, IsValuativeBall v H)
    {H : Set K} (hH : H ∈ interBalls ℋ₁ ℋ₂) : IsValuativeBall v H := by
  classical
  simp only [interBalls, Finset.mem_union, Finset.mem_filter] at hH
  exact hH.elim (fun ⟨h1, _⟩ ↦ h₁ H h1) (fun ⟨h2, _⟩ ↦ h₂ H h2)

private theorem iUnion_interBalls {v : Valuation K Γ₀} {ℋ₁ ℋ₂ : Finset (Set K)}
    (h₁ : ∀ H ∈ ℋ₁, IsValuativeBall v H) (h₂ : ∀ H ∈ ℋ₂, IsValuativeBall v H) :
    (⋃ H ∈ interBalls ℋ₁ ℋ₂, H) = (⋃ H₁ ∈ ℋ₁, H₁) ∩ (⋃ H₂ ∈ ℋ₂, H₂) := by
  classical
  ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
  refine ⟨fun ⟨H, hH, hx⟩ ↦ let ⟨⟨H₁, h₁, s₁⟩, ⟨H₂, h₂, s₂⟩⟩ := mem_interBalls_subset hH
      ⟨⟨H₁, h₁, s₁ hx⟩, ⟨H₂, h₂, s₂ hx⟩⟩,
    fun ⟨⟨H₁, hH₁, hx₁⟩, ⟨H₂, hH₂, hx₂⟩⟩ ↦ ?_⟩
  rcases ultrametricBalls_nested_or_disjoint (h₁ H₁ hH₁) (h₂ H₂ hH₂) with hd | hs | hs
  · exact absurd hx₂ (Set.disjoint_left.mp hd hx₁)
  · refine ⟨H₁, ?_, hx₁⟩; simp only [interBalls, Finset.mem_union, Finset.mem_filter]
    exact Or.inl ⟨hH₁, H₂, hH₂, hs⟩
  · refine ⟨H₂, ?_, hx₂⟩; simp only [interBalls, Finset.mem_union, Finset.mem_filter]
    exact Or.inr ⟨hH₂, H₁, hH₁, hs⟩

private noncomputable def maximalBalls (ℋ : Finset (Set K)) : Finset (Set K) := by
  classical
  exact ℋ.filter (fun H ↦ ∀ H' ∈ ℋ, H ⊆ H' → H' = H)

omit [Field K] in
private theorem maximalBalls_subset (ℋ : Finset (Set K)) : maximalBalls ℋ ⊆ ℋ := fun _ hH ↦ by
  classical
  simp only [maximalBalls, Finset.mem_filter] at hH; exact hH.1

private theorem maximalBalls_pairwiseDisjoint {v : Valuation K Γ₀} {ℋ : Finset (Set K)}
    (hℋ : ∀ H ∈ ℋ, IsValuativeBall v H) :
    (maximalBalls ℋ : Set (Set K)).Pairwise Disjoint := fun H₁ h₁ H₂ h₂ hne ↦ by
  classical
  simp only [Finset.mem_coe, maximalBalls, Finset.mem_filter] at h₁ h₂
  rcases ultrametricBalls_nested_or_disjoint (hℋ H₁ h₁.1) (hℋ H₂ h₂.1) with hd | hs | hs
  · exact hd
  · exact absurd (h₁.2 H₂ h₂.1 hs).symm hne
  · exact absurd (h₂.2 H₁ h₁.1 hs) hne

omit [Field K] in
private theorem iUnion_maximalBalls (ℋ : Finset (Set K)) :
    (⋃ H ∈ maximalBalls ℋ, H) = ⋃ H ∈ ℋ, H := by
  classical
  refine Set.Subset.antisymm (fun x hx ↦ let ⟨H, hH, hxH⟩ := Set.mem_iUnion₂.mp hx
      Set.mem_iUnion₂.mpr ⟨H, maximalBalls_subset ℋ hH, hxH⟩) fun x hx ↦ ?_
  obtain ⟨H, hH, hxH⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨M, hMmax⟩ := Finset.exists_maximal (s := ℋ.filter (H ⊆ ·))
    ⟨H, Finset.mem_filter.mpr ⟨hH, le_rfl⟩⟩
  have hM' := Finset.mem_filter.mp hMmax.prop
  refine Set.mem_iUnion₂.mpr ⟨M, ?_, hM'.2 hxH⟩
  simp only [maximalBalls, Finset.mem_filter]
  exact ⟨hM'.1, fun H' hH' hs ↦
    Set.Subset.antisymm (hMmax.le_of_ge (Finset.mem_filter.mpr ⟨hH', hM'.2.trans hs⟩) hs) hs⟩

private theorem swissCheese_inter_of_subset {v : Valuation K Γ₀}
    (S₁ S₂ : ValuedSwissCheese v) (hsub : S₁.outer ⊆ S₂.outer) :
    ∃ 𝒞 : Finset (ValuedSwissCheese v), S₁.toSet ∩ S₂.toSet = ⋃ S ∈ 𝒞, S.toSet := by
  classical
  by_cases hhole : ∃ H₂ ∈ S₂.holes, S₁.outer ⊆ H₂
  · obtain ⟨H₂, hH₂, hsubH⟩ := hhole
    exact ⟨∅, by ext x; simp only [Set.mem_inter_iff, ValuedSwissCheese.mem_toSet_iff,
      Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.mem_empty_iff_false,
      iff_false, not_and]; exact fun hx₁ _ hx₂ ↦ hx₂ H₂ hH₂ (hsubH hx₁.1)⟩
  · push Not at hhole
    let ℋ₂_in := S₂.holes.filter (· ⊂ S₁.outer)
    let ℋ := maximalBalls (S₁.holes ∪ ℋ₂_in)
    have h_ball : ∀ H ∈ S₁.holes ∪ ℋ₂_in, IsValuativeBall v H := fun H hH ↦
      (Finset.mem_union.mp hH).elim (S₁.holes_isBall H)
        fun h2 ↦ S₂.holes_isBall H (Finset.mem_filter.mp h2).1
    let T : ValuedSwissCheese v :=
      { outer := S₁.outer, outer_isBall := S₁.outer_isBall, holes := ℋ
        holes_isBall := fun H hH ↦ h_ball H (maximalBalls_subset _ hH)
        holes_ssubset := fun H hH ↦ (Finset.mem_union.mp (maximalBalls_subset _ hH)).elim
          (S₁.holes_ssubset H) fun h2 ↦ (Finset.mem_filter.mp h2).2
        holes_pairwiseDisjoint := maximalBalls_pairwiseDisjoint h_ball }
    refine ⟨{T}, ?_⟩; ext x
    simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, ValuedSwissCheese.toSet_def,
      Set.mem_inter_iff, Set.mem_sdiff, T, ℋ, iUnion_maximalBalls, Set.mem_iUnion, exists_prop,
      Finset.mem_union, Finset.mem_filter, ℋ₂_in]
    refine ⟨fun ⟨⟨hxO, hx₁⟩, ⟨_, hx₂⟩⟩ ↦ ⟨hxO, fun ⟨H, hH, hxH⟩ ↦
        hH.elim (fun h1 ↦ hx₁ ⟨H, h1, hxH⟩) (fun ⟨h2, _⟩ ↦ hx₂ ⟨H, h2, hxH⟩)⟩,
      fun ⟨hxO, hxℋ⟩ ↦ ⟨⟨hxO, fun ⟨H, hH, hxH⟩ ↦ hxℋ ⟨H, Or.inl hH, hxH⟩⟩, ⟨hsub hxO, ?_⟩⟩⟩
    rintro ⟨H₂, hH₂, hxH₂⟩
    rcases ultrametricBalls_nested_or_disjoint (S₂.holes_isBall H₂ hH₂) S₁.outer_isBall with
      hd | hs | hs
    · exact Set.disjoint_left.mp hd hxH₂ hxO
    · exact (eq_or_ssubset_of_subset hs).elim (fun heq ↦ hhole H₂ hH₂ (heq ▸ le_rfl))
        fun hss ↦ hxℋ ⟨H₂, Or.inr ⟨hH₂, hss⟩, hxH₂⟩
    · exact hhole H₂ hH₂ hs

private theorem swissCheese_inter {v : Valuation K Γ₀} (S₁ S₂ : ValuedSwissCheese v) :
    ∃ 𝒞 : Finset (ValuedSwissCheese v), S₁.toSet ∩ S₂.toSet = ⋃ S ∈ 𝒞, S.toSet := by
  rcases ultrametricBalls_nested_or_disjoint S₁.outer_isBall S₂.outer_isBall with hd | hs | hs
  · exact ⟨∅, by ext x; simp only [Set.mem_inter_iff, Finset.notMem_empty, Set.iUnion_of_empty,
      Set.iUnion_empty, Set.mem_empty_iff_false, iff_false, not_and]; exact fun h1 h2 ↦
      Set.disjoint_left.mp hd (S₁.toSet_subset_outer h1) (S₂.toSet_subset_outer h2)⟩
  · exact swissCheese_inter_of_subset S₁ S₂ hs
  · obtain ⟨𝒞, h𝒞⟩ := swissCheese_inter_of_subset S₂ S₁ hs
    exact ⟨𝒞, by simpa [Set.inter_comm] using h𝒞⟩

private theorem swissCheese_compl {v : Valuation K Γ₀} (S : ValuedSwissCheese v) :
    ∃ 𝒞 : Finset (ValuedSwissCheese v), S.toSetᶜ = ⋃ T ∈ 𝒞, T.toSet := by
  classical
  let holeCheeses :=
    S.holes.attach.image fun H ↦ ValuedSwissCheese.ofBall H.1 (S.holes_isBall H.1 H.2)
  have hmem_holes : ∀ x, (x ∈ ⋃ T ∈ holeCheeses, T.toSet) ↔ ∃ H ∈ S.holes, x ∈ H := fun x ↦ by
    simp only [Set.mem_iUnion, exists_prop, holeCheeses, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists]
    exact ⟨fun ⟨_, ⟨H, hH, rfl⟩, hx⟩ ↦ ⟨H, hH, by simpa using hx⟩,
      fun ⟨H, hH, hx⟩ ↦ ⟨_, ⟨H, hH, rfl⟩, by simpa using hx⟩⟩
  by_cases hU : S.outer = Set.univ
  · exact ⟨holeCheeses, by ext x; rw [hmem_holes]; simp [ValuedSwissCheese.mem_toSet_iff, hU]⟩
  · let outerCompl : ValuedSwissCheese v :=
      { outer := Set.univ, outer_isBall := isValuativeBall_univ v, holes := {S.outer}
        holes_isBall := fun H hH ↦ Finset.mem_singleton.mp hH ▸ S.outer_isBall
        holes_ssubset := fun H hH ↦ Finset.mem_singleton.mp hH ▸ Set.ssubset_univ_iff.mpr hU
        holes_pairwiseDisjoint := by simp }
    refine ⟨insert outerCompl holeCheeses, ?_⟩; ext x
    rw [show (x ∈ ⋃ T ∈ insert outerCompl holeCheeses, T.toSet) ↔
        x ∈ outerCompl.toSet ∨ x ∈ ⋃ T ∈ holeCheeses, T.toSet by
      simp [Set.mem_iUnion, Finset.mem_insert], hmem_holes]
    simp [outerCompl, ValuedSwissCheese.mem_toSet_iff, or_iff_not_imp_left]

private theorem swissCheese_pair_canonical_or_merge_of_subset {v : Valuation K Γ₀}
    (S₁ S₂ : ValuedSwissCheese v) (hsub : S₂.outer ⊆ S₁.outer) :
    (Disjoint S₁.toSet S₂.toSet ∧ S₁.outer ∉ S₂.holes ∧ S₂.outer ∉ S₁.holes) ∨
      ∃ M : ValuedSwissCheese v, M.toSet = S₁.toSet ∪ S₂.toSet := by
  classical
  by_cases h_in_hole : ∃ H₁ ∈ S₁.holes, S₂.outer ⊂ H₁
  · obtain ⟨H₁, hH₁, hsub₁⟩ := h_in_hole
    left; refine ⟨Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      (ValuedSwissCheese.mem_toSet_iff.mp hx₁).2 H₁ hH₁ (hsub₁.subset (S₂.toSet_subset_outer hx₂)),
      fun hmem ↦ (lt_of_lt_of_le (S₂.holes_ssubset S₁.outer hmem) hsub).ne rfl,
      fun hmem ↦ let ⟨_, hp⟩ := S₂.outer_isBall.nonempty
        Set.disjoint_left.mp (S₁.holes_pairwiseDisjoint hmem hH₁ hsub₁.ne) hp (hsub₁.subset hp)⟩
  · push Not at h_in_hole; right
    let ℋ₁_in := S₁.holes.filter (· ⊆ S₂.outer)
    let ℋ₁_out := S₁.holes.filter (Disjoint · S₂.outer)
    have h_split : ∀ H₁ ∈ S₁.holes, H₁ ∈ ℋ₁_in ∨ H₁ ∈ ℋ₁_out := fun H₁ hH₁ ↦ by
      rcases ultrametricBalls_nested_or_disjoint (S₁.holes_isBall H₁ hH₁) S₂.outer_isBall with
        hd | hs | hs
      · exact Or.inr (Finset.mem_filter.mpr ⟨hH₁, hd⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨hH₁, hs⟩)
      · exact (eq_or_ssubset_of_subset hs).elim
          (fun heq ↦ Or.inl (Finset.mem_filter.mpr ⟨hH₁, heq ▸ le_rfl⟩))
          fun hss ↦ absurd hss (h_in_hole H₁ hH₁)
    let ℋ_int := maximalBalls (interBalls ℋ₁_in S₂.holes)
    let ℋ := ℋ₁_out ∪ ℋ_int
    have h_int_ball : ∀ H ∈ interBalls ℋ₁_in S₂.holes, IsValuativeBall v H := fun _ hH ↦
      mem_interBalls_isBall (fun A hA ↦ S₁.holes_isBall A (Finset.mem_filter.mp hA).1)
        S₂.holes_isBall hH
    have h_int_sub_S₂ : ∀ H ∈ ℋ_int, H ⊂ S₂.outer := fun H hH ↦
      let ⟨_, H₂, hH₂, hs₂⟩ := mem_interBalls_subset (maximalBalls_subset _ hH)
      lt_of_le_of_lt hs₂ (S₂.holes_ssubset H₂ hH₂)
    have hU_int : (⋃ H ∈ ℋ_int, H) = (⋃ H₁ ∈ ℋ₁_in, H₁) ∩ (⋃ H₂ ∈ S₂.holes, H₂) := by
      rw [iUnion_maximalBalls, iUnion_interBalls
        (fun A hA ↦ S₁.holes_isBall A (Finset.mem_filter.mp hA).1) S₂.holes_isBall]
    refine ⟨{
      outer := S₁.outer, outer_isBall := S₁.outer_isBall, holes := ℋ
      holes_isBall := fun H hH ↦ (Finset.mem_union.mp hH).elim
        (fun h1 ↦ S₁.holes_isBall H (Finset.mem_filter.mp h1).1)
        fun h2 ↦ h_int_ball H (maximalBalls_subset _ h2)
      holes_ssubset := fun H hH ↦ (Finset.mem_union.mp hH).elim
        (fun h1 ↦ S₁.holes_ssubset H (Finset.mem_filter.mp h1).1)
        fun h2 ↦ lt_of_lt_of_le (h_int_sub_S₂ H h2) hsub
      holes_pairwiseDisjoint := fun A hA B hB hAB ↦ by
        simp only [ℋ, Finset.coe_union, Set.mem_union, Finset.mem_coe] at hA hB
        rcases hA with hA₁ | hA₂ <;> rcases hB with hB₁ | hB₂
        · exact S₁.holes_pairwiseDisjoint (Finset.mem_filter.mp hA₁).1
            (Finset.mem_filter.mp hB₁).1 hAB
        · exact (Finset.mem_filter.mp hA₁).2.mono_right (h_int_sub_S₂ B hB₂).subset
        · exact (Finset.mem_filter.mp hB₁).2.symm.mono_left (h_int_sub_S₂ A hA₂).subset
        · exact maximalBalls_pairwiseDisjoint h_int_ball hA₂ hB₂ hAB }, ?_⟩
    ext x
    have hU_ℋ : (⋃ H ∈ ℋ, H) = (⋃ H₁ ∈ ℋ₁_out, H₁) ∪ (⋃ H ∈ ℋ_int, H) := by
      ext y; simp only [ℋ, Set.mem_iUnion, exists_prop, Finset.mem_union, Set.mem_union]
      exact ⟨fun ⟨H, hH, hy⟩ ↦ hH.imp (⟨H, ·, hy⟩) (⟨H, ·, hy⟩),
        fun h ↦ h.elim (fun ⟨H, h, hy⟩ ↦ ⟨H, Or.inl h, hy⟩) fun ⟨H, h, hy⟩ ↦ ⟨H, Or.inr h, hy⟩⟩
    have hU₁ : (⋃ H₁ ∈ S₁.holes, H₁) = (⋃ H₁ ∈ ℋ₁_out, H₁) ∪ (⋃ H₁ ∈ ℋ₁_in, H₁) := by
      ext y; simp only [Set.mem_iUnion, exists_prop, Set.mem_union]
      exact ⟨fun ⟨H₁, hH₁, hy⟩ ↦ (h_split H₁ hH₁).symm.imp (⟨H₁, ·, hy⟩) (⟨H₁, ·, hy⟩),
        fun h ↦ h.elim (fun ⟨H₁, h1, hy⟩ ↦ ⟨H₁, (Finset.mem_filter.mp h1).1, hy⟩)
          fun ⟨H₁, h1, hy⟩ ↦ ⟨H₁, (Finset.mem_filter.mp h1).1, hy⟩⟩
    simp only [ValuedSwissCheese.toSet_def, Set.mem_sdiff, Set.mem_union, hU_ℋ, hU_int, hU₁,
      Set.mem_inter_iff]
    by_cases hx₂ : x ∈ S₂.outer
    · have hno : x ∉ ⋃ H₁ ∈ ℋ₁_out, H₁ := fun hx ↦
        let ⟨_, hH₁, hxH₁⟩ := Set.mem_iUnion₂.mp hx
        Set.disjoint_left.mp (Finset.mem_filter.mp hH₁).2 hxH₁ hx₂
      have hx₁ := hsub hx₂; tauto
    · have hni : x ∉ ⋃ H₁ ∈ ℋ₁_in, H₁ := fun hx ↦
        let ⟨_, hH₁, hxH₁⟩ := Set.mem_iUnion₂.mp hx; hx₂ ((Finset.mem_filter.mp hH₁).2 hxH₁)
      tauto

private theorem swissCheese_pair_canonical_or_merge {v : Valuation K Γ₀}
    (S₁ S₂ : ValuedSwissCheese v) :
    (Disjoint S₁.toSet S₂.toSet ∧ S₁.outer ∉ S₂.holes ∧ S₂.outer ∉ S₁.holes) ∨
      ∃ M : ValuedSwissCheese v, M.toSet = S₁.toSet ∪ S₂.toSet := by
  rcases ultrametricBalls_nested_or_disjoint S₁.outer_isBall S₂.outer_isBall with hd | hs | hs
  · left; refine ⟨hd.mono S₁.toSet_subset_outer S₂.toSet_subset_outer, fun hmem ↦ ?_, fun hmem ↦ ?_⟩
    · exact let ⟨_, hp⟩ := S₁.outer_isBall.nonempty
        Set.disjoint_left.mp hd hp ((S₂.holes_ssubset S₁.outer hmem).subset hp)
    · exact let ⟨_, hp⟩ := S₂.outer_isBall.nonempty
        Set.disjoint_left.mp hd ((S₁.holes_ssubset S₂.outer hmem).subset hp) hp
  · rcases swissCheese_pair_canonical_or_merge_of_subset S₂ S₁ hs with ⟨hd', h1, h2⟩ | ⟨M, hM⟩
    · exact Or.inl ⟨hd'.symm, h2, h1⟩
    · exact Or.inr ⟨M, by simpa [Set.union_comm] using hM⟩
  · exact swissCheese_pair_canonical_or_merge_of_subset S₁ S₂ hs

private theorem normalize_swissCheese_finset {v : Valuation K Γ₀} :
    ∀ (n : ℕ) (𝒞₀ : Finset (ValuedSwissCheese v)), 𝒞₀.card = n →
      ∃ 𝒞 : Finset (ValuedSwissCheese v),
        IsCanonicalSwissCheeseDecomp v (⋃ S ∈ 𝒞₀, S.toSet) 𝒞 := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝒞₀ hcard
    by_cases hcan :
        ((𝒞₀ : Set (ValuedSwissCheese v)).Pairwise fun S₁ S₂ ↦ Disjoint S₁.toSet S₂.toSet) ∧
          ∀ S₁ ∈ 𝒞₀, ∀ S₂ ∈ 𝒞₀, S₁.outer ∉ S₂.holes
    · exact ⟨𝒞₀, rfl, hcan.1, hcan.2⟩
    · have hpair : ∃ S₁ ∈ 𝒞₀, ∃ S₂ ∈ 𝒞₀, S₁ ≠ S₂ ∧
          ¬ (Disjoint S₁.toSet S₂.toSet ∧ S₁.outer ∉ S₂.holes ∧ S₂.outer ∉ S₁.holes) := by
        by_contra hnone; push Not at hnone
        refine hcan ⟨fun S₁ h₁ S₂ h₂ hne ↦ (hnone S₁ h₁ S₂ h₂ hne).1, fun S₁ h₁ S₂ h₂ ↦ ?_⟩
        by_cases hne : S₁ = S₂
        · subst hne; exact fun hmem ↦ (S₁.holes_ssubset S₁.outer hmem).ne rfl
        · exact (hnone S₁ h₁ S₂ h₂ hne).2.1
      obtain ⟨S₁, h₁, S₂, h₂, hne, hbad⟩ := hpair
      obtain ⟨M, hM⟩ := (swissCheese_pair_canonical_or_merge S₁ S₂).resolve_left hbad
      let 𝒞₁ : Finset (ValuedSwissCheese v) := insert M ((𝒞₀.erase S₁).erase S₂)
      have hlt : 𝒞₁.card < n := by
        have hc1 : (𝒞₀.erase S₁).card = n - 1 := hcard ▸ Finset.card_erase_of_mem h₁
        have hc2 : ((𝒞₀.erase S₁).erase S₂).card = n - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, h₂⟩), hc1, Nat.sub_sub]
        have h1lt : 1 < 𝒞₀.card := Finset.one_lt_card.mpr ⟨S₁, h₁, S₂, h₂, hne⟩
        have hle1 : 𝒞₁.card ≤ ((𝒞₀.erase S₁).erase S₂).card + 1 := Finset.card_insert_le _ _
        omega
      obtain ⟨𝒞, h𝒞⟩ := ih 𝒞₁.card hlt 𝒞₁ rfl
      refine ⟨𝒞, ?_, h𝒞.2.1, h𝒞.2.2⟩; rw [← h𝒞.1]; ext x
      simp only [Set.mem_iUnion, exists_prop, 𝒞₁, Finset.mem_insert, Finset.mem_erase]
      refine ⟨fun ⟨S, hS, hxS⟩ ↦ ?_, fun ⟨S, hS, hxS⟩ ↦ hS.elim
          (fun h ↦ (hM ▸ h ▸ hxS).elim (fun h' ↦ ⟨S₁, h₁, h'⟩) fun h' ↦ ⟨S₂, h₂, h'⟩)
          fun ⟨_, _, hS⟩ ↦ ⟨S, hS, hxS⟩⟩
      · by_cases hS1 : S = S₁; · exact ⟨M, Or.inl rfl, hM ▸ Or.inl (hS1 ▸ hxS)⟩
        · by_cases hS2 : S = S₂; · exact ⟨M, Or.inl rfl, hM ▸ Or.inr (hS2 ▸ hxS)⟩
          · exact ⟨S, Or.inr ⟨hS2, hS1, hS⟩, hxS⟩

private theorem exists_finset_swissCheese_of_isBallBoolComb {v : Valuation K Γ₀} {E : Set K}
    (hE : IsBallBoolComb v E) :
    ∃ 𝒞₀ : Finset (ValuedSwissCheese v), E = ⋃ S ∈ 𝒞₀, S.toSet := by
  classical
  have h_inter_fin : ∀ 𝒞₁ 𝒞₂ : Finset (ValuedSwissCheese v), ∃ 𝒞 : Finset (ValuedSwissCheese v),
      (⋃ S ∈ 𝒞₁, S.toSet) ∩ (⋃ T ∈ 𝒞₂, T.toSet) = ⋃ U ∈ 𝒞, U.toSet := fun 𝒞₁ 𝒞₂ ↦ by
    choose f hf using fun S T ↦ swissCheese_inter (v := v) S T
    refine ⟨𝒞₁.biUnion fun S ↦ 𝒞₂.biUnion fun T ↦ f S T, ?_⟩; ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, Finset.mem_biUnion]
    exact ⟨fun ⟨⟨S, hS, hxS⟩, ⟨T, hT, hxT⟩⟩ ↦
        let ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (hf S T ▸ ⟨hxS, hxT⟩); ⟨U, ⟨S, hS, T, hT, hU⟩, hxU⟩,
      fun ⟨U, ⟨S, hS, T, hT, hU⟩, hxU⟩ ↦
        let h := (hf S T).symm ▸ Set.mem_iUnion₂.mpr ⟨U, hU, hxU⟩; ⟨⟨S, hS, h.1⟩, ⟨T, hT, h.2⟩⟩⟩
  induction hE with
  | ball hS => exact ⟨{ValuedSwissCheese.ofBall _ hS}, by simp⟩
  | empty => exact ⟨∅, by simp⟩
  | union _ _ ih₁ ih₂ =>
    obtain ⟨𝒞₁, h𝒞₁⟩ := ih₁; obtain ⟨𝒞₂, h𝒞₂⟩ := ih₂
    refine ⟨𝒞₁ ∪ 𝒞₂, ?_⟩; rw [h𝒞₁, h𝒞₂]; ext x
    simp only [Set.mem_union, Set.mem_iUnion, exists_prop, Finset.mem_union]
    exact ⟨fun h ↦ h.elim (fun ⟨S, h, hx⟩ ↦ ⟨S, Or.inl h, hx⟩) (fun ⟨S, h, hx⟩ ↦ ⟨S, Or.inr h, hx⟩),
      fun ⟨S, hS, hx⟩ ↦ hS.imp (⟨S, ·, hx⟩) (⟨S, ·, hx⟩)⟩
  | compl _ ih =>
    obtain ⟨𝒞, h𝒞⟩ := ih; rw [h𝒞]; clear h𝒞
    induction 𝒞 using Finset.induction with
    | empty => exact ⟨{ValuedSwissCheese.ofBall Set.univ (isValuativeBall_univ v)}, by simp⟩
    | @insert S 𝒞 _ ihC =>
      obtain ⟨𝒞_S, h𝒞_S⟩ := swissCheese_compl S; obtain ⟨𝒞_rest, h𝒞_rest⟩ := ihC
      obtain ⟨𝒞_out, h𝒞_out⟩ := h_inter_fin 𝒞_S 𝒞_rest
      refine ⟨𝒞_out, ?_⟩
      rw [show (⋃ T ∈ insert S 𝒞, T.toSet)ᶜ = S.toSetᶜ ∩ (⋃ T ∈ 𝒞, T.toSet)ᶜ by
          ext x; simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, Finset.mem_insert,
            Set.mem_inter_iff, not_exists, not_and]
          exact ⟨fun h ↦ ⟨h S (Or.inl rfl), fun T hT ↦ h T (Or.inr hT)⟩,
            fun ⟨h1, h2⟩ T hT ↦ hT.elim (· ▸ h1) (h2 T)⟩, h𝒞_S, h𝒞_rest, h𝒞_out]

private theorem decomp_no_hole_in_subball {v : Valuation K Γ₀}
    (hnc : NoFiniteProperSubballCover v) {𝒞 : Finset (ValuedSwissCheese v)}
    (hpw : (𝒞 : Set (ValuedSwissCheese v)).Pairwise (fun S₁ S₂ ↦ Disjoint S₁.toSet S₂.toSet))
    (hnm : ∀ A ∈ 𝒞, ∀ B ∈ 𝒞, A.outer ∉ B.holes)
    {S S' : ValuedSwissCheese v} (hS : S ∈ 𝒞) (hS' : S' ∈ 𝒞) (hne : S' ≠ S)
    (hsub : S'.outer ⊆ S.outer) {H : Set K} (hH : H ∈ S.holes) : ¬ (H ⊆ S'.outer) := by
  classical
  intro hHS'
  rcases eq_or_ssubset_of_subset hHS' with heq | hss
  · exact hnm S' hS' S hS (heq ▸ hH)
  · apply hnc S'.outer S'.outer_isBall (S'.holes ∪ S.holes.filter (· ⊂ S'.outer))
      (fun A hA ↦ (Finset.mem_union.mp hA).elim (S'.holes_isBall A)
        fun hb ↦ S.holes_isBall A (Finset.mem_filter.mp hb).1)
      (fun A hA ↦ (Finset.mem_union.mp hA).elim (S'.holes_ssubset A)
        fun hb ↦ (Finset.mem_filter.mp hb).2)
    intro x hx; simp only [Set.mem_iUnion, exists_prop, Finset.mem_union]
    by_cases hxS : ∃ H' ∈ S.holes, x ∈ H'
    · obtain ⟨H', hH', hxH'⟩ := hxS
      rcases ultrametricBalls_nested_or_disjoint (S.holes_isBall H' hH') S'.outer_isBall with
        hd | hs | hs
      · exact absurd hx (Set.disjoint_left.mp hd hxH')
      · exact (eq_or_ssubset_of_subset hs).elim (fun heq' ↦ absurd (heq' ▸ hH') (hnm S' hS' S hS))
          fun hss' ↦ ⟨H', Or.inr (Finset.mem_filter.mpr ⟨hH', hss'⟩), hxH'⟩
      · obtain ⟨p, hp⟩ := (S.holes_isBall H hH).nonempty
        have hHeq : H = H' := by_contra fun hneH ↦
          Set.disjoint_left.mp (S.holes_pairwiseDisjoint hH hH' hneH) hp (hs (hss.subset hp))
        exact absurd (Set.Subset.antisymm hss.subset (hHeq ▸ hs)) hss.ne
    · push Not at hxS
      have hx_not : x ∉ S'.toSet := Set.disjoint_left.mp (hpw hS hS' hne.symm)
        (ValuedSwissCheese.mem_toSet_iff.mpr ⟨hsub hx, hxS⟩)
      rw [ValuedSwissCheese.mem_toSet_iff] at hx_not; push Not at hx_not
      exact let ⟨H', hH', hxH'⟩ := hx_not hx; ⟨H', Or.inl hH', hxH'⟩

private theorem decomp_hole_subset_other {v : Valuation K Γ₀}
    (hnc : NoFiniteProperSubballCover v) {E B : Set K}
    {𝒞X 𝒞Y : Finset (ValuedSwissCheese v)} {SX SY : ValuedSwissCheese v}
    (hX : IsCanonicalSwissCheeseDecomp v E 𝒞X) (hY : IsCanonicalSwissCheeseDecomp v E 𝒞Y)
    (hSX : SX ∈ 𝒞X) (hSY : SY ∈ 𝒞Y) (hSXB : SX.outer = B) (hSYB : SY.outer = B)
    (hMax : ∀ S, (S ∈ 𝒞X ∨ S ∈ 𝒞Y) → S.outer ∩ B ≠ ∅ → S.outer ⊆ B)
    {H : Set K} (hH : H ∈ SY.holes) : ∃ H' ∈ SX.holes, H ⊆ H' := by
  classical
  by_contra hno; push Not at hno
  apply hnc H (SY.holes_isBall H hH)
    (SX.holes.filter (· ⊂ H) ∪ (𝒞Y.filter (·.outer ⊂ H)).image ValuedSwissCheese.outer)
    (fun A hA ↦ (Finset.mem_union.mp hA).elim
      (fun ha ↦ SX.holes_isBall A (Finset.mem_filter.mp ha).1)
      fun hb ↦ let ⟨S', _, hEq⟩ := Finset.mem_image.mp hb; hEq ▸ S'.outer_isBall)
    (fun A hA ↦ (Finset.mem_union.mp hA).elim (fun ha ↦ (Finset.mem_filter.mp ha).2)
      fun hb ↦ let ⟨S', hS', hEq⟩ := Finset.mem_image.mp hb; hEq ▸ (Finset.mem_filter.mp hS').2)
  intro z hz; simp only [Set.mem_iUnion, exists_prop, Finset.mem_union]
  by_cases hzX : ∃ H' ∈ SX.holes, z ∈ H'
  · obtain ⟨H', hH', hzH'⟩ := hzX
    rcases ultrametricBalls_nested_or_disjoint
        (SX.holes_isBall H' hH') (SY.holes_isBall H hH) with hd | hs | hs
    · exact absurd hz (Set.disjoint_left.mp hd hzH')
    · exact (eq_or_ssubset_of_subset hs).elim (fun heq ↦ absurd (heq ▸ le_rfl) (hno H' hH'))
        fun hss' ↦ ⟨H', Or.inl (Finset.mem_filter.mpr ⟨hH', hss'⟩), hzH'⟩
    · exact absurd hs (hno H' hH')
  · push Not at hzX
    have hzB : z ∈ B := hSYB ▸ (SY.holes_ssubset H hH).subset hz
    obtain ⟨SY', hSY', hzSY'⟩ := Set.mem_iUnion₂.mp (hY.1 ▸ hX.1 ▸ Set.mem_iUnion₂.mpr
      ⟨SX, hSX, ValuedSwissCheese.mem_toSet_iff.mpr ⟨hSXB ▸ hzB, hzX⟩⟩)
    have hnot_H := decomp_no_hole_in_subball hnc hY.2.1 hY.2.2 hSY hSY'
      (fun heq ↦ (SY.hole_disjoint_toSet hH).notMem_of_mem_left hz (heq ▸ hzSY'))
      (hSYB ▸ hMax SY' (Or.inr hSY')
        (Set.nonempty_iff_ne_empty.mp ⟨z, SY'.toSet_subset_outer hzSY', hzB⟩)) hH
    rcases ultrametricBalls_nested_or_disjoint SY'.outer_isBall (SY.holes_isBall H hH) with
      hd | hs | hs
    · exact absurd hz (Set.disjoint_left.mp hd (SY'.toSet_subset_outer hzSY'))
    · exact (eq_or_ssubset_of_subset hs).elim (fun heq ↦ absurd (heq ▸ le_rfl) hnot_H)
        fun hss' ↦ ⟨SY'.outer, Or.inr (Finset.mem_image.mpr
          ⟨SY', Finset.mem_filter.mpr ⟨hSY', hss'⟩, rfl⟩), SY'.toSet_subset_outer hzSY'⟩
    · exact absurd hs hnot_H

private theorem decomp_erase {v : Valuation K Γ₀} [DecidableEq (ValuedSwissCheese v)] {E : Set K}
    {𝒞 : Finset (ValuedSwissCheese v)} {S : ValuedSwissCheese v}
    (h𝒞 : IsCanonicalSwissCheeseDecomp v E 𝒞) (hS : S ∈ 𝒞) :
    IsCanonicalSwissCheeseDecomp v (E \ S.toSet) (𝒞.erase S) :=
  ⟨by ext x; simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop, Finset.mem_erase, h𝒞.1]
      exact ⟨fun ⟨⟨T, hT, hxT⟩, hxS⟩ ↦ ⟨T, ⟨fun heq ↦ hxS (heq ▸ hxT), hT⟩, hxT⟩,
        fun ⟨T, ⟨hne, hT⟩, hxT⟩ ↦ ⟨⟨T, hT, hxT⟩, Set.disjoint_left.mp (h𝒞.2.1 hT hS hne) hxT⟩⟩,
    fun _ hX _ hY hXY ↦ h𝒞.2.1 (Finset.mem_of_mem_erase hX) (Finset.mem_of_mem_erase hY) hXY,
    fun X hX Y hY ↦ h𝒞.2.2 X (Finset.mem_of_mem_erase hX) Y (Finset.mem_of_mem_erase hY)⟩

/-- **Uniqueness of Canonical Swiss-Cheese Decompositions**: under `NoFiniteProperSubballCover`,
any two canonical decompositions of the same set `E` are identical. -/
theorem isCanonicalSwissCheeseDecomp_unique {v : Valuation K Γ₀}
    (hnc : NoFiniteProperSubballCover v) {E : Set K} {𝒞₁ 𝒞₂ : Finset (ValuedSwissCheese v)}
    (h₁ : IsCanonicalSwissCheeseDecomp v E 𝒞₁) (h₂ : IsCanonicalSwissCheeseDecomp v E 𝒞₂) :
    𝒞₁ = 𝒞₂ := by
  classical
  suffices h : ∀ (n : ℕ) (E : Set K) (𝒞₁ 𝒞₂ : Finset (ValuedSwissCheese v)), 𝒞₁.card + 𝒞₂.card = n →
      IsCanonicalSwissCheeseDecomp v E 𝒞₁ → IsCanonicalSwissCheeseDecomp v E 𝒞₂ → 𝒞₁ = 𝒞₂ from
    h (𝒞₁.card + 𝒞₂.card) E 𝒞₁ 𝒞₂ rfl h₁ h₂
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E 𝒞₁ 𝒞₂ hcard h₁ h₂
    by_cases he₁ : 𝒞₁ = ∅
    · subst he₁; symm; by_contra hne
      obtain ⟨S, hS⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hxE : (S.toSet_nonempty hnc).choose ∈ ⋃ T ∈ 𝒞₂, T.toSet :=
        Set.mem_iUnion₂.mpr ⟨S, hS, (S.toSet_nonempty hnc).choose_spec⟩
      rw [← h₂.1, h₁.1] at hxE; simp at hxE
    · obtain ⟨S₁, hS₁⟩ := Finset.nonempty_iff_ne_empty.mpr he₁
      obtain ⟨B, hBmax⟩ := Finset.exists_maximal (s := (𝒞₁ ∪ 𝒞₂).image ValuedSwissCheese.outer)
        ⟨S₁.outer, Finset.mem_image.mpr ⟨S₁, Finset.mem_union_left _ hS₁, rfl⟩⟩
      obtain ⟨Sstar, hSstar, hB_eq⟩ := Finset.mem_image.mp hBmax.prop
      have hB_isMax : ∀ S, (S ∈ 𝒞₁ ∨ S ∈ 𝒞₂) → S.outer ∩ B ≠ ∅ → S.outer ⊆ B := fun S hS hne ↦ by
        rcases ultrametricBalls_nested_or_disjoint S.outer_isBall (hB_eq ▸ Sstar.outer_isBall) with
          hd | hs | hs
        · exact absurd (Set.disjoint_iff_inter_eq_empty.mp hd) hne
        · exact hs
        · exact Set.Subset.antisymm (hBmax.le_of_ge
            (Finset.mem_image.mpr ⟨S, Finset.mem_union.mpr hS, rfl⟩) hs) hs ▸ le_rfl
      have h_wlog : ∀ (𝒞A 𝒞B : Finset (ValuedSwissCheese v)), 𝒞A.card + 𝒞B.card = n →
          IsCanonicalSwissCheeseDecomp v E 𝒞A → IsCanonicalSwissCheeseDecomp v E 𝒞B →
          (∀ S, (S ∈ 𝒞A ∨ S ∈ 𝒞B) → S.outer ∩ B ≠ ∅ → S.outer ⊆ B) →
          (∃ SA ∈ 𝒞A, SA.outer = B) → 𝒞A = 𝒞B := by
        intro 𝒞A 𝒞B hcard' hA hB' hMax ⟨SA, hSA, hSA_eq⟩
        obtain ⟨SB, hSB, hSB_eq⟩ : ∃ SB ∈ 𝒞B, SB.outer = B := by
          by_contra hno; push Not at hno
          apply hnc B (hSA_eq ▸ SA.outer_isBall)
            (SA.holes ∪ (𝒞B.filter (·.outer ⊂ B)).image ValuedSwissCheese.outer)
            (fun H hH ↦ (Finset.mem_union.mp hH).elim (SA.holes_isBall H)
              fun hb ↦ let ⟨SB, _, hEq⟩ := Finset.mem_image.mp hb; hEq ▸ SB.outer_isBall)
            (fun H hH ↦ (Finset.mem_union.mp hH).elim (fun ha ↦ hSA_eq ▸ SA.holes_ssubset H ha)
              fun hb ↦ let ⟨SB, hSB, hEq⟩ := Finset.mem_image.mp hb
                hEq ▸ (Finset.mem_filter.mp hSB).2)
          intro x hx; simp only [Set.mem_iUnion, exists_prop, Finset.mem_union]
          by_cases hxH : ∃ H ∈ SA.holes, x ∈ H
          · exact let ⟨H, hH, hxH'⟩ := hxH; ⟨H, Or.inl hH, hxH'⟩
          · push Not at hxH
            obtain ⟨SB, hSB, hxSB⟩ := Set.mem_iUnion₂.mp (hB'.1 ▸ hA.1 ▸ Set.mem_iUnion₂.mpr
              ⟨SA, hSA, ValuedSwissCheese.mem_toSet_iff.mpr ⟨hSA_eq ▸ hx, hxH⟩⟩)
            have hssB : SB.outer ⊂ B := lt_of_le_of_ne (hMax SB (Or.inr hSB)
              (Set.nonempty_iff_ne_empty.mp ⟨x, SB.toSet_subset_outer hxSB, hx⟩)) (hno SB hSB)
            exact ⟨SB.outer, Or.inr (Finset.mem_image.mpr
              ⟨SB, Finset.mem_filter.mpr ⟨hSB, hssB⟩, rfl⟩), SB.toSet_subset_outer hxSB⟩
        have hholes_sub : ∀ {𝒞X 𝒞Y : Finset (ValuedSwissCheese v)} {SX SY : ValuedSwissCheese v},
            IsCanonicalSwissCheeseDecomp v E 𝒞X → IsCanonicalSwissCheeseDecomp v E 𝒞Y →
            SX ∈ 𝒞X → SY ∈ 𝒞Y → SX.outer = B → SY.outer = B →
            (∀ S, (S ∈ 𝒞X ∨ S ∈ 𝒞Y) → S.outer ∩ B ≠ ∅ → S.outer ⊆ B) → SY.holes ⊆ SX.holes := by
          intro 𝒞X 𝒞Y SX SY hX hY hSX hSY hSXB hSYB hMaxXY H hH
          obtain ⟨H', hH', hsub₁⟩ := decomp_hole_subset_other hnc hX hY hSX hSY hSXB hSYB hMaxXY hH
          obtain ⟨H'', hH'', hsub₂⟩ := decomp_hole_subset_other hnc hY hX hSY hSX hSYB hSXB
            (fun S hS ↦ hMaxXY S hS.symm) hH'
          have hHeq : H = H'' := by_contra fun hne ↦
            let ⟨p, hp⟩ := (SY.holes_isBall H hH).nonempty
            Set.disjoint_left.mp (SY.holes_pairwiseDisjoint hH hH'' hne) hp (hsub₂ (hsub₁ hp))
          exact (Set.Subset.antisymm hsub₁ (hHeq ▸ hsub₂)).symm ▸ hH'
        have hSASB : SA = SB := ValuedSwissCheese.ext (hSA_eq.trans hSB_eq.symm)
          (Finset.Subset.antisymm
            (hholes_sub hB' hA hSB hSA hSB_eq hSA_eq fun S hS ↦ hMax S hS.symm)
            (hholes_sub hA hB' hSA hSB hSA_eq hSB_eq hMax))
        subst hSASB
        have hlt_card : (𝒞A.erase SA).card + (𝒞B.erase SA).card < n := by
          rw [Finset.card_erase_of_mem hSA, Finset.card_erase_of_mem hSB]
          have := Finset.card_pos.mpr ⟨SA, hSA⟩; have := Finset.card_pos.mpr ⟨SA, hSB⟩; omega
        rw [← Finset.insert_erase hSA, ← Finset.insert_erase hSB, ih _ hlt_card (E \ SA.toSet)
          (𝒞A.erase SA) (𝒞B.erase SA) rfl (decomp_erase hA hSA) (decomp_erase hB' hSB)]
      exact (Finset.mem_union.mp hSstar).elim
        (fun h1 ↦ h_wlog 𝒞₁ 𝒞₂ hcard h₁ h₂ hB_isMax ⟨Sstar, h1, hB_eq⟩)
        fun h2 ↦ (h_wlog 𝒞₂ 𝒞₁ (by omega) h₂ h₁ (fun S hS ↦ hB_isMax S hS.symm)
          ⟨Sstar, h2, hB_eq⟩).symm

/-- **Holly's Canonical Swiss-Cheese Theorem**: in any valued field satisfying the non-covering
property `NoFiniteProperSubballCover v`, every set in the Boolean algebra generated by valuative
balls decomposes uniquely as a finite pairwise-disjoint non-merging union of `ValuedSwissCheese`
blocks. -/
theorem hollyTheorem_canonicalSwissCheese_decomp {v : Valuation K Γ₀}
    (hnc : NoFiniteProperSubballCover v) {E : Set K} (hE : IsBallBoolComb v E) :
    ∃! 𝒞 : Finset (ValuedSwissCheese v), IsCanonicalSwissCheeseDecomp v E 𝒞 := by
  obtain ⟨𝒞₀, h𝒞₀⟩ := exists_finset_swissCheese_of_isBallBoolComb hE
  obtain ⟨𝒞, h𝒞⟩ := normalize_swissCheese_finset 𝒞₀.card 𝒞₀ rfl
  rw [← h𝒞₀] at h𝒞
  exact ⟨𝒞, h𝒞, fun 𝒞' h𝒞' ↦ isCanonicalSwissCheeseDecomp_unique hnc h𝒞' h𝒞⟩

/-- **ACVF Canonical Swiss-Cheese Theorem**: in any algebraically closed valued field, every set in
the Boolean algebra generated by valuative balls admits a unique canonical Swiss-cheese
decomposition. -/
theorem hollyTheorem_canonicalSwissCheese_decomp_of_isAlgClosed [IsAlgClosed K]
    (v : Valuation K Γ₀) {E : Set K} (hE : IsBallBoolComb v E) :
    ∃! 𝒞 : Finset (ValuedSwissCheese v), IsCanonicalSwissCheeseDecomp v E 𝒞 :=
  hollyTheorem_canonicalSwissCheese_decomp (noFiniteProperSubballCover_of_isAlgClosed v) hE

end SwissCheese

section ACVFPolynomialGeometry

variable {K : Type*} {Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

private theorem val_eval_eq_prod_roots [IsAlgClosed K] (v : Valuation K Γ₀) (P : K[X]) (x : K) :
    v (P.eval x) = v P.leadingCoeff * (P.roots.map fun r ↦ v (x - r)).prod := by
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots x, Valuation.map_mul, map_multiset_prod,
    Multiset.map_map]; rfl

/-- **Explicit Root-Hole Valuation Formula**: over an algebraically closed valued field, the
valuation of a polynomial `P` at any point of a closed ball `closedBall v a γ` outside the open
root holes `openBall v r γ` (for roots `r` with `v (r - a) ≤ γ`) equals the explicit constant
product formula determined by `a`, `γ`, and the roots of `P`. -/
theorem acvfPoly_valuation_eq_outsideRootHoles [IsAlgClosed K] (v : Valuation K Γ₀)
    (P : K[X]) (a : K) (γ : Γ₀) {x : K}
    (hx : x ∈ closedBall v a γ \
      ⋃ r ∈ {r : K | r ∈ P.roots ∧ v (r - a) ≤ γ}, openBall v r γ) :
    v (P.eval x) =
      v P.leadingCoeff * (P.roots.map fun r ↦ if v (r - a) ≤ γ then γ else v (a - r)).prod := by
  rw [val_eval_eq_prod_roots]; congr 1
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun r hr ↦ ?_)
  have hxa : v (x - a) ≤ γ := hx.1
  split_ifs with hra
  · exact le_antisymm
      (by rw [show x - r = (x - a) - (r - a) by ring]; exact v.map_sub_le hxa hra)
      (by_contra fun hlt ↦ hx.2 (Set.mem_iUnion₂.mpr ⟨r, ⟨hr, hra⟩, not_le.mp hlt⟩))
  · have hlt : v (x - a) < v (a - r) := by
      rw [v.map_sub_swap a r]; exact lt_of_le_of_lt hxa (not_le.mp hra)
    rw [show x - r = (x - a) + (a - r) by ring]; exact v.map_add_eq_of_lt_right hlt

/-- **Constant Valuation Outside Root Holes**: over an algebraically closed valued field, any two
points of `closedBall v a γ` avoiding the open root holes `openBall v r γ` (for roots `r` inside
the closed ball) give the same valuation under `P`. -/
theorem acvfPoly_constantValuation_outsideRootHoles [IsAlgClosed K] (v : Valuation K Γ₀)
    (P : K[X]) (a : K) (γ : Γ₀) {x y : K}
    (hx : x ∈ closedBall v a γ \
      ⋃ r ∈ {r : K | r ∈ P.roots ∧ v (r - a) ≤ γ}, openBall v r γ)
    (hy : y ∈ closedBall v a γ \
      ⋃ r ∈ {r : K | r ∈ P.roots ∧ v (r - a) ≤ γ}, openBall v r γ) :
    v (P.eval x) = v (P.eval y) :=
  (acvfPoly_valuation_eq_outsideRootHoles v P a γ hx).trans
    (acvfPoly_valuation_eq_outsideRootHoles v P a γ hy).symm

private theorem val_le_sub_iff_notMem_openBall (v : Valuation K Γ₀) (r₀ r x : K) :
    v (x - r₀) ≤ v (x - r) ↔ x ∉ openBall v r (v (r₀ - r)) := by
  rw [mem_openBall_iff, not_lt]
  refine ⟨fun h ↦ by_contra fun hlt ↦ ?_, fun h ↦ by
    rw [show x - r₀ = (x - r) - (r₀ - r) by ring]; exact v.map_sub_le le_rfl h⟩
  push Not at hlt
  have heq : v (x - r₀) = v (r₀ - r) := by
    rw [show x - r₀ = (x - r) - (r₀ - r) by ring]; exact v.map_sub_eq_of_lt_right hlt
  exact (not_lt_of_ge (heq ▸ h)) hlt

private theorem val_sub_eq_max_of_le (v : Valuation K Γ₀) {r₀ r x : K}
    (h : v (x - r₀) ≤ v (x - r)) : v (x - r) = max (v (x - r₀)) (v (r₀ - r)) :=
  le_antisymm (by rw [show x - r = (x - r₀) + (r₀ - r) by ring]; exact v.map_add _ _)
    (max_le h (by rw [show r₀ - r = (x - r) - (x - r₀) by ring]; exact v.map_sub_le le_rfl h))

private theorem pow_le_pow_iff_of_pos {a b : Γ₀} {d : ℕ} (hd : 0 < d) :
    a ^ d ≤ b ^ d ↔ a ≤ b :=
  ⟨fun h ↦ by_contra fun hlt ↦ (not_lt_of_ge h) (pow_lt_pow_left₀ (not_le.mp hlt) zero_le hd.ne'),
    fun h ↦ pow_le_pow_left' h d⟩

private theorem mul_pow_le_ballBoolComb [IsAlgClosed K] (v : Valuation K Γ₀) {A : Set K}
    (hA : IsBallBoolComb v A) (r₀ wP wQ : K) (hwP : wP ≠ 0) (hwQ : wQ ≠ 0) (mP mQ : ℕ)
    (hpos : ∀ x ∈ A, 0 < v (x - r₀)) :
    IsBallBoolComb v (A ∩ {x : K | v wP * v (x - r₀) ^ mP ≤ v wQ * v (x - r₀) ^ mQ}) := by
  have pow_cmp : ∀ (a b c d : Γ₀) (m k : ℕ), 0 < k → 0 < d → 0 < a → a * b ^ k = c →
      (c * d ^ m ≤ a * d ^ (m + k) ↔ b ≤ d) ∧ (a * d ^ (m + k) ≤ c * d ^ m ↔ d ≤ b) :=
    fun a b c d m k hk hd ha hEq ↦ by
      rw [← hEq, pow_add, show a * b ^ k * d ^ m = (a * d ^ m) * b ^ k by ac_rfl,
        show a * (d ^ m * d ^ k) = (a * d ^ m) * d ^ k by ac_rfl,
        mul_le_mul_iff_right₀ (mul_pos ha (pow_pos hd m)),
        mul_le_mul_iff_right₀ (mul_pos ha (pow_pos hd m)),
        pow_le_pow_iff_of_pos hk, pow_le_pow_iff_of_pos hk]; exact ⟨Iff.rfl, Iff.rfl⟩
  rcases lt_trichotomy mP mQ with hlt | rfl | hgt
  · obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (wP / wQ) (Nat.sub_pos_of_lt hlt)
    have hvu : v wQ * v u ^ (mQ - mP) = v wP := by
      rw [← map_pow, hu, Valuation.map_div, mul_div_cancel₀ _ ((Valuation.ne_zero_iff v).mpr hwQ)]
    rw [show A ∩ {x : K | v wP * v (x - r₀) ^ mP ≤ v wQ * v (x - r₀) ^ mQ} =
        A ∩ (openBall v r₀ (v u))ᶜ by
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, mem_openBall_iff,
        not_lt]
      exact and_congr_right fun hx ↦ by
        rw [show mQ = mP + (mQ - mP) from (Nat.add_sub_of_le hlt.le).symm]
        exact (pow_cmp (v wQ) (v u) (v wP) (v (x - r₀)) mP (mQ - mP)
          (Nat.sub_pos_of_lt hlt) (hpos x hx) ((Valuation.pos_iff v).mpr hwQ) hvu).1]
    exact hA.inter (isBallBoolComb_openBall v r₀ (v u)).compl
  · by_cases hw : v wP ≤ v wQ
    · rw [Set.inter_eq_left.mpr fun _ _ ↦ mul_le_mul_of_nonneg_right hw zero_le]; exact hA
    · rw [show A ∩ {x : K | v wP * v (x - r₀) ^ mP ≤ v wQ * v (x - r₀) ^ mP} = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx, hle⟩ ↦
          hw ((mul_le_mul_iff_left₀ (pow_pos (hpos x hx) mP)).mp hle)]; exact IsBallBoolComb.empty
  · obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (wQ / wP) (Nat.sub_pos_of_lt hgt)
    have hvu : v wP * v u ^ (mP - mQ) = v wQ := by
      rw [← map_pow, hu, Valuation.map_div, mul_div_cancel₀ _ ((Valuation.ne_zero_iff v).mpr hwP)]
    rw [show A ∩ {x : K | v wP * v (x - r₀) ^ mP ≤ v wQ * v (x - r₀) ^ mQ} =
        A ∩ closedBall v r₀ (v u) by
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_closedBall_iff]
      exact and_congr_right fun hx ↦ by
        rw [show mP = mQ + (mP - mQ) from (Nat.add_sub_of_le hgt.le).symm]
        exact (pow_cmp (v wP) (v u) (v wQ) (v (x - r₀)) mQ (mP - mQ)
          (Nat.sub_pos_of_lt hgt) (hpos x hx) ((Valuation.pos_iff v).mpr hwP) hvu).2]
    exact hA.inter (isBallBoolComb_closedBall v r₀ (v u))

private theorem val_eval_on_annulus [IsAlgClosed K] (v : Valuation K Γ₀) (P : K[X])
    (r₀ : K) (δ : Γ₀) {x : K}
    (hU : ∀ r ∈ P.roots, v (x - r) = max (v (x - r₀)) (v (r₀ - r)))
    (hgap : ∀ r ∈ P.roots, v (r₀ - r) ≤ δ ∧ v (r₀ - r) < v (x - r₀) ∨
      δ < v (r₀ - r) ∧ v (x - r₀) < v (r₀ - r)) :
    v (P.eval x) =
      v (P.leadingCoeff * ((P.roots.filter fun r ↦ δ < v (r₀ - r)).map (r₀ - ·)).prod) *
        v (x - r₀) ^ (P.roots.filter fun r ↦ v (r₀ - r) ≤ δ).card := by
  rw [val_eval_eq_prod_roots, Valuation.map_mul, map_multiset_prod, Multiset.map_map, mul_assoc]
  congr 1
  have h1 : ((P.roots.filter fun r ↦ v (r₀ - r) ≤ δ).map fun r ↦ v (x - r)).prod =
      v (x - r₀) ^ (P.roots.filter fun r ↦ v (r₀ - r) ≤ δ).card := by
    rw [Multiset.map_congr rfl (f := fun r ↦ v (x - r)) (g := fun _ ↦ v (x - r₀)) fun r hr ↦ by
        rw [Multiset.mem_filter] at hr; rw [hU r hr.1]
        exact (hgap r hr.1).elim (fun h ↦ max_eq_left h.2.le)
          fun h ↦ absurd hr.2 (not_le_of_gt h.1),
      Multiset.map_const', Multiset.prod_replicate]
  have h2 : ((P.roots.filter fun r ↦ ¬ v (r₀ - r) ≤ δ).map fun r ↦ v (x - r)).prod =
      ((P.roots.filter fun r ↦ δ < v (r₀ - r)).map (v ∘ (r₀ - ·))).prod := by
    rw [show P.roots.filter (fun r ↦ ¬ v (r₀ - r) ≤ δ) = P.roots.filter (fun r ↦ δ < v (r₀ - r))
      by congr 1; ext r; exact not_le]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun r hr ↦ ?_)
    rw [Multiset.mem_filter] at hr; rw [hU r hr.1]
    exact (hgap r hr.1).elim (fun h ↦ absurd hr.2 (not_lt_of_ge h.1)) fun h ↦ max_eq_right h.2.le
  conv_lhs =>
    rw [(Multiset.filter_add_not (fun r ↦ v (r₀ - r) ≤ δ) P.roots).symm,
      Multiset.map_add, Multiset.prod_add, mul_comm, h1, h2]

private theorem multiset_prod_ne_zero {s : Multiset K} (hs : ∀ y ∈ s, y ≠ 0) : s.prod ≠ 0 :=
  Multiset.prod_ne_zero fun h ↦ hs 0 h rfl

/-- **ACVF Univariate $C$-Minimality (`≤`)**: over any algebraically closed valued field `(K, v)`,
for any polynomials `P, Q : K[X]`, the set `{x : K | v (P.eval x) ≤ v (Q.eval x)}` lies in the
Boolean algebra generated by valuative balls. -/
theorem acvfPoly_valLe_mem_ballBoolComb [IsAlgClosed K] (v : Valuation K Γ₀) (P Q : K[X]) :
    IsBallBoolComb v {x : K | v (P.eval x) ≤ v (Q.eval x)} := by
  classical
  by_cases hP : P = 0
  · subst hP; exact (show Set.univ = {x : K | v ((0 : K[X]).eval x) ≤ v (Q.eval x)} by
      ext x; simp) ▸ isBallBoolComb_univ v
  by_cases hQ : Q = 0
  · subst hQ
    exact (show ⋃ r ∈ P.roots.toFinset, {r} = {x : K | v (P.eval x) ≤ v ((0 : K[X]).eval x)} by
      ext x; simp only [Polynomial.eval_zero, Valuation.map_zero, Set.mem_ofPred_eq,
        nonpos_iff_eq_zero, Valuation.zero_iff, Set.mem_iUnion, Multiset.mem_toFinset,
        Polynomial.mem_roots hP, Polynomial.IsRoot.def, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h, rfl⟩ ↦ h, fun h ↦ ⟨x, h, rfl⟩⟩) ▸
      IsBallBoolComb.biUnion _ fun r _ ↦ isBallBoolComb_singleton v r
  let R : Finset K := P.roots.toFinset ∪ Q.roots.toFinset
  by_cases hR : R.Nonempty
  · let U : K → Set K := fun r₀ ↦ {x : K | ∀ r ∈ R, v (x - r₀) ≤ v (x - r)}
    have hU_comb : ∀ r₀ : K, IsBallBoolComb v (U r₀) := fun r₀ ↦ by
      rw [show U r₀ = ⋂ r ∈ R, (openBall v r (v (r₀ - r)))ᶜ by
        ext x; simp [U, val_le_sub_iff_notMem_openBall]]
      exact IsBallBoolComb.biInter R fun r _ ↦ (isBallBoolComb_openBall v r _).compl
    rw [show {x : K | v (P.eval x) ≤ v (Q.eval x)} =
        ⋃ r₀ ∈ R, (U r₀ ∩ {x : K | v (P.eval x) ≤ v (Q.eval x)}) by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      exact ⟨fun hx ↦ let ⟨r₀, hr₀, hmin⟩ := Finset.exists_min_image R (fun r ↦ v (x - r)) hR
        ⟨r₀, hr₀, hmin, hx⟩, fun ⟨_, _, _, hx⟩ ↦ hx⟩]
    refine IsBallBoolComb.biUnion R fun r₀ hr₀ ↦ ?_
    let D : Finset Γ₀ := R.image (fun r ↦ v (r₀ - r))
    let Sph : Γ₀ → Set K := fun δ ↦ closedBall v r₀ δ \ openBall v r₀ δ
    let Ann : Γ₀ → Set K := fun δ ↦
      if h : (D.filter (δ < ·)).Nonempty then
        openBall v r₀ ((D.filter (δ < ·)).min' h) \ closedBall v r₀ δ
      else (closedBall v r₀ δ)ᶜ
    rw [show U r₀ ∩ {x : K | v (P.eval x) ≤ v (Q.eval x)} =
        ⋃ δ ∈ D, ((U r₀ ∩ Sph δ) ∩ {x : K | v (P.eval x) ≤ v (Q.eval x)}) ∪
          ((U r₀ ∩ Ann δ) ∩ {x : K | v (P.eval x) ≤ v (Q.eval x)}) by
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_union,
        exists_prop]
      refine ⟨fun ⟨hxU, hxPQ⟩ ↦ ?_, fun ⟨_, _, h⟩ ↦
        h.elim (fun ⟨⟨a, _⟩, b⟩ ↦ ⟨a, b⟩) (fun ⟨⟨a, _⟩, b⟩ ↦ ⟨a, b⟩)⟩
      let D_le := D.filter (· ≤ v (x - r₀))
      have hle_ne : D_le.Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r₀, hr₀, by simp⟩, zero_le⟩⟩
      let δ := D_le.max' hle_ne
      have hδmem : δ ∈ D ∧ δ ≤ v (x - r₀) := Finset.mem_filter.mp (Finset.max'_mem D_le hle_ne)
      refine ⟨δ, hδmem.1, (eq_or_lt_of_le hδmem.2).elim
        (fun heq ↦ Or.inl ⟨⟨hxU, by simp [Sph, heq]⟩, hxPQ⟩) fun hlt ↦ Or.inr ⟨⟨hxU, ?_⟩, hxPQ⟩⟩
      dsimp only [Ann]; split_ifs with hgt
      · refine ⟨by_contra fun hge ↦ ?_, by simp [hlt]⟩
        rw [mem_openBall_iff, not_lt] at hge
        have hm := Finset.mem_filter.mp (Finset.min'_mem _ hgt)
        exact not_lt_of_ge (Finset.le_max' D_le _ (Finset.mem_filter.mpr ⟨hm.1, hge⟩)) hm.2
      · simp [hlt]]
    refine IsBallBoolComb.biUnion D fun δ _ ↦ IsBallBoolComb.union ?_ ?_
    · have hconst : ∀ x ∈ U r₀ ∩ Sph δ, (v (P.eval x) ≤ v (Q.eval x)) ↔
          v P.leadingCoeff * (P.roots.map fun r ↦ max δ (v (r₀ - r))).prod ≤
            v Q.leadingCoeff * (Q.roots.map fun r ↦ max δ (v (r₀ - r))).prod :=
              fun x ⟨hxU, hxS⟩ ↦ by
        have hxr₀ : v (x - r₀) = δ := le_antisymm hxS.1 (not_lt.mp hxS.2)
        have hval : ∀ F : K[X], (∀ r ∈ F.roots, r ∈ R) → v (F.eval x) =
            v F.leadingCoeff * (F.roots.map fun r ↦ max δ (v (r₀ - r))).prod := fun F hFR ↦ by
          rw [val_eval_eq_prod_roots]; congr 1
          exact congrArg Multiset.prod (Multiset.map_congr rfl fun r hr ↦ by
            rw [val_sub_eq_max_of_le v (hxU r (hFR r hr)), hxr₀])
        rw [hval P fun r hr ↦ Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hr),
          hval Q fun r hr ↦ Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hr)]
      by_cases hc : v P.leadingCoeff * (P.roots.map fun r ↦ max δ (v (r₀ - r))).prod ≤
          v Q.leadingCoeff * (Q.roots.map fun r ↦ max δ (v (r₀ - r))).prod
      · rw [Set.inter_eq_left.mpr fun x hx ↦ (hconst x hx).mpr hc]
        exact (hU_comb r₀).inter
          ((isBallBoolComb_closedBall v r₀ δ).sdiff (isBallBoolComb_openBall v r₀ δ))
      · exact (show (U r₀ ∩ Sph δ) ∩ {x : K | v (P.eval x) ≤ v (Q.eval x)} = ∅ from
          Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx, hle⟩ ↦ hc ((hconst x hx).mp hle)) ▸
          IsBallBoolComb.empty
    · let wP : K := P.leadingCoeff * ((P.roots.filter fun r ↦ δ < v (r₀ - r)).map (r₀ - ·)).prod
      let wQ : K := Q.leadingCoeff * ((Q.roots.filter fun r ↦ δ < v (r₀ - r)).map (r₀ - ·)).prod
      let mP := (P.roots.filter fun r ↦ v (r₀ - r) ≤ δ).card
      let mQ := (Q.roots.filter fun r ↦ v (r₀ - r) ≤ δ).card
      have hw_ne : ∀ F : K[X], F ≠ 0 →
          F.leadingCoeff * ((F.roots.filter fun r ↦ δ < v (r₀ - r)).map (r₀ - ·)).prod ≠ 0 :=
        fun F hF ↦ mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hF) (multiset_prod_ne_zero
          fun y hy ↦ let ⟨_, hr, h⟩ := Multiset.mem_map.mp hy
            h ▸ (Valuation.pos_iff v).mp (lt_of_le_of_lt zero_le (Multiset.mem_filter.mp hr).2))
      have hAnn_gt : ∀ x ∈ Ann δ, δ < v (x - r₀) := fun x hx ↦ by
        dsimp only [Ann] at hx; split_ifs at hx <;> [exact not_le.mp hx.2; exact not_le.mp hx]
      have hAnn_gap : ∀ x ∈ Ann δ, ∀ r ∈ R, v (r₀ - r) ≤ δ ∧ v (r₀ - r) < v (x - r₀) ∨
          δ < v (r₀ - r) ∧ v (x - r₀) < v (r₀ - r) := fun x hx r hr ↦ by
        by_cases hle : v (r₀ - r) ≤ δ
        · exact Or.inl ⟨hle, lt_of_le_of_lt hle (hAnn_gt x hx)⟩
        · push Not at hle; right; refine ⟨hle, ?_⟩
          have hrD : v (r₀ - r) ∈ D.filter (δ < ·) :=
            Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r, hr, rfl⟩, hle⟩
          dsimp only [Ann] at hx; split_ifs at hx with hne
          · exact lt_of_lt_of_le hx.1 (Finset.min'_le _ _ hrD)
          · exact absurd ⟨_, hrD⟩ hne
      rw [show (U r₀ ∩ Ann δ) ∩ {x : K | v (P.eval x) ≤ v (Q.eval x)} =
          (U r₀ ∩ Ann δ) ∩ {x : K | v wP * v (x - r₀) ^ mP ≤ v wQ * v (x - r₀) ^ mQ} by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        refine and_congr_right fun ⟨hxU, hxA⟩ ↦ ?_
        have hF : ∀ F : K[X], (∀ r ∈ F.roots, r ∈ R) → v (F.eval x) =
            v (F.leadingCoeff * ((F.roots.filter fun r ↦ δ < v (r₀ - r)).map (r₀ - ·)).prod) *
              v (x - r₀) ^ (F.roots.filter fun r ↦ v (r₀ - r) ≤ δ).card := fun F hFR ↦
          val_eval_on_annulus v F r₀ δ (fun r hr ↦ val_sub_eq_max_of_le v (hxU r (hFR r hr)))
            (fun r hr ↦ hAnn_gap x hxA r (hFR r hr))
        rw [hF P fun r hr ↦ Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hr),
          hF Q fun r hr ↦ Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hr)]]
      refine mul_pow_le_ballBoolComb v ((hU_comb r₀).inter ?_) r₀ wP wQ
        (hw_ne P hP) (hw_ne Q hQ) mP mQ fun x hx ↦ lt_of_le_of_lt zero_le (hAnn_gt x hx.2)
      dsimp only [Ann]; split_ifs
      · exact (isBallBoolComb_openBall v r₀ _).sdiff (isBallBoolComb_closedBall v r₀ δ)
      · exact (isBallBoolComb_closedBall v r₀ δ).compl
  · rw [Finset.not_nonempty_iff_eq_empty] at hR
    have hval : ∀ x : K, (v (P.eval x) ≤ v (Q.eval x)) ↔ v P.leadingCoeff ≤ v Q.leadingCoeff :=
      fun x ↦ by simp [val_eval_eq_prod_roots,
        Multiset.toFinset_eq_empty.mp (Finset.union_eq_empty.mp hR).1,
        Multiset.toFinset_eq_empty.mp (Finset.union_eq_empty.mp hR).2]
    by_cases hle : v P.leadingCoeff ≤ v Q.leadingCoeff
    · exact (show Set.univ = {x : K | v (P.eval x) ≤ v (Q.eval x)} by ext x; simp [hval, hle]) ▸
        isBallBoolComb_univ v
    · exact (show ∅ = {x : K | v (P.eval x) ≤ v (Q.eval x)} by ext x; simp [hval, hle]) ▸
        IsBallBoolComb.empty

/-- **ACVF Univariate $C$-Minimality (`<`)**: over any algebraically closed valued field `(K, v)`,
`{x : K | v (P.eval x) < v (Q.eval x)}` lies in `IsBallBoolComb v`. -/
theorem acvfPoly_valLt_mem_ballBoolComb [IsAlgClosed K] (v : Valuation K Γ₀) (P Q : K[X]) :
    IsBallBoolComb v {x : K | v (P.eval x) < v (Q.eval x)} :=
  (show ({x : K | v (Q.eval x) ≤ v (P.eval x)})ᶜ = {x : K | v (P.eval x) < v (Q.eval x)} by
    ext x; simp) ▸ (acvfPoly_valLe_mem_ballBoolComb v Q P).compl

/-- **ACVF Univariate $C$-Minimality (`=`)**: over any algebraically closed valued field `(K, v)`,
`{x : K | v (P.eval x) = v (Q.eval x)}` lies in `IsBallBoolComb v`. -/
theorem acvfPoly_valEq_mem_ballBoolComb [IsAlgClosed K] (v : Valuation K Γ₀) (P Q : K[X]) :
    IsBallBoolComb v {x : K | v (P.eval x) = v (Q.eval x)} :=
  (show {x : K | v (P.eval x) ≤ v (Q.eval x)} ∩ {x : K | v (Q.eval x) ≤ v (P.eval x)} =
      {x : K | v (P.eval x) = v (Q.eval x)} by ext x; simp [le_antisymm_iff]) ▸
    (acvfPoly_valLe_mem_ballBoolComb v P Q).inter (acvfPoly_valLe_mem_ballBoolComb v Q P)

/-- **ACVF Polynomial Swiss-Cheese Decomposition (`≤`)**: every set
`{x : K | v (P.eval x) ≤ v (Q.eval x)}` over an algebraically closed valued field admits a unique
canonical Swiss-cheese decomposition. -/
theorem acvfPoly_valLe_canonicalSwissCheese_decomp [IsAlgClosed K] (v : Valuation K Γ₀)
    (P Q : K[X]) : ∃! 𝒞 : Finset (ValuedSwissCheese v),
      IsCanonicalSwissCheeseDecomp v {x : K | v (P.eval x) ≤ v (Q.eval x)} 𝒞 :=
  hollyTheorem_canonicalSwissCheese_decomp_of_isAlgClosed v (acvfPoly_valLe_mem_ballBoolComb v P Q)

/-- **ACVF Polynomial Swiss-Cheese Decomposition (`<`)**: every set
`{x : K | v (P.eval x) < v (Q.eval x)}` over an algebraically closed valued field admits a unique
canonical Swiss-cheese decomposition. -/
theorem acvfPoly_valLt_canonicalSwissCheese_decomp [IsAlgClosed K] (v : Valuation K Γ₀)
    (P Q : K[X]) : ∃! 𝒞 : Finset (ValuedSwissCheese v),
      IsCanonicalSwissCheeseDecomp v {x : K | v (P.eval x) < v (Q.eval x)} 𝒞 :=
  hollyTheorem_canonicalSwissCheese_decomp_of_isAlgClosed v (acvfPoly_valLt_mem_ballBoolComb v P Q)

/-- **ACVF Polynomial Swiss-Cheese Decomposition (`=`)**: every set
`{x : K | v (P.eval x) = v (Q.eval x)}` over an algebraically closed valued field admits a unique
canonical Swiss-cheese decomposition. -/
theorem acvfPoly_valEq_canonicalSwissCheese_decomp [IsAlgClosed K] (v : Valuation K Γ₀)
    (P Q : K[X]) : ∃! 𝒞 : Finset (ValuedSwissCheese v),
      IsCanonicalSwissCheeseDecomp v {x : K | v (P.eval x) = v (Q.eval x)} 𝒞 :=
  hollyTheorem_canonicalSwissCheese_decomp_of_isAlgClosed v (acvfPoly_valEq_mem_ballBoolComb v P Q)

end ACVFPolynomialGeometry

section Witnesses

private theorem padicComplex_two_val_nontrivial : (PadicComplex.valued 2).v.IsNontrivial := by
  have h2 : Valued.v (2 : ℂ_[2]) = 1 / (2 : NNReal) := by
    simpa using PadicComplex.valuation_p (p := 2)
  refine ⟨⟨2, ?_, ?_⟩⟩ <;> [change Valued.v (2 : ℂ_[2]) ≠ 0; change Valued.v (2 : ℂ_[2]) ≠ 1] <;>
    rw [h2] <;> norm_num

/-- **Positive Witness (ACVF on `ℂ_[2]`)**: there exists a non-trivially valued algebraically
closed field satisfying `NoFiniteProperSubballCover`, Holly's unique canonical Swiss-cheese
decomposition for all polynomial valuation sets, and the root-hole constant-valuation property. -/
theorem exists_nontrivial_acvf_swissCheese_witness :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (Γ₀ : Type)
      (_ : LinearOrderedCommGroupWithZero Γ₀) (v : Valuation K Γ₀),
      v.IsNontrivial ∧ NoFiniteProperSubballCover v ∧
      (∀ (P Q : K[X]), ∃! 𝒞 : Finset (ValuedSwissCheese v),
        IsCanonicalSwissCheeseDecomp v {x : K | v (P.eval x) ≤ v (Q.eval x)} 𝒞) ∧
      (∀ (P : K[X]) (a : K) (γ : Γ₀) {x y : K},
        x ∈ closedBall v a γ \
          ⋃ r ∈ {r : K | r ∈ P.roots ∧ v (r - a) ≤ γ}, openBall v r γ →
        y ∈ closedBall v a γ \
          ⋃ r ∈ {r : K | r ∈ P.roots ∧ v (r - a) ≤ γ}, openBall v r γ →
        v (P.eval x) = v (P.eval y)) :=
  ⟨ℂ_[2], inferInstance, inferInstance, NNReal, inferInstance, (PadicComplex.valued 2).v,
    padicComplex_two_val_nontrivial, noFiniteProperSubballCover_of_isAlgClosed _,
    fun P Q ↦ acvfPoly_valLe_canonicalSwissCheese_decomp _ P Q,
    fun P a γ _ _ hx hy ↦ acvfPoly_constantValuation_outsideRootHoles _ P a γ hx hy⟩

/-- **Negative Sharpness Witness (Finite Trivial Valuation)**: over `ZMod 2` with the trivial
valuation, `Set.univ` is covered by the two proper singleton subballs `{0}` and `{1}`, so
`NoFiniteProperSubballCover` fails. -/
theorem exists_trivial_valuation_not_noFiniteProperSubballCover :
    ∃ (K : Type) (_ : Field K) (Γ₀ : Type)
      (_ : LinearOrderedCommGroupWithZero Γ₀) (v : Valuation K Γ₀),
      ¬ v.IsNontrivial ∧ ¬ NoFiniteProperSubballCover v := by
  classical
  refine ⟨ZMod 2, inferInstance, WithZero (Multiplicative ℤ), inferInstance, 1,
    fun ⟨⟨x, hx0, hx1⟩⟩ ↦ by by_cases hx : x = 0 <;> simp_all, fun hnc ↦ ?_⟩
  refine hnc Set.univ (isValuativeBall_univ _) ({{(0 : ZMod 2)}, {(1 : ZMod 2)}} : Finset _)
    (fun H hH ↦ (Finset.mem_insert.mp hH).elim (fun h ↦ h ▸ isValuativeBall_singleton _ _)
      fun h ↦ Finset.mem_singleton.mp h ▸ isValuativeBall_singleton _ _)
    (fun H hH ↦ (Finset.mem_insert.mp hH).elim
      (fun h ↦ h ▸ ⟨Set.subset_univ _, fun hs ↦ by
        have h1 := hs (Set.mem_univ (1 : ZMod 2)); simp at h1⟩)
      fun h ↦ Finset.mem_singleton.mp h ▸ ⟨Set.subset_univ _, fun hs ↦ by
        have h0 := hs (Set.mem_univ (0 : ZMod 2)); simp at h0⟩)
    fun x _ ↦ by
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_insert, Finset.mem_singleton]
      fin_cases x <;> [exact ⟨_, Or.inl rfl, rfl⟩; exact ⟨_, Or.inr rfl, rfl⟩]

/-- **Negative Sharpness Witness (2-adic Valuation on `ℚ`)**: over the non-trivially valued
infinite field `ℚ` with the 2-adic valuation, the closed unit ball is covered by the two proper
open subballs `openBall v 0 1` and `openBall v 1 1`, showing that `IsAlgClosed` (or infinite
residue field) is essential for `NoFiniteProperSubballCover`. -/
theorem exists_nontrivial_valuation_not_noFiniteProperSubballCover :
    ∃ (K : Type) (_ : Field K) (Γ₀ : Type)
      (_ : LinearOrderedCommGroupWithZero Γ₀) (v : Valuation K Γ₀),
      v.IsNontrivial ∧ ¬ NoFiniteProperSubballCover v := by
  classical
  let v : Valuation ℚ (WithZero (Multiplicative ℤ)) := Rat.padicValuation 2
  refine ⟨ℚ, inferInstance, WithZero (Multiplicative ℤ), inferInstance, v, ?_, fun hnc ↦ ?_⟩
  · have h2 : v 2 = WithZero.exp (-1 : ℤ) := by simpa [v] using Rat.padicValuation_self 2
    exact ⟨⟨2, h2 ▸ WithZero.coe_ne_zero, by rw [h2]; decide⟩⟩
  · refine hnc (closedBall v 0 1) (isValuativeBall_closedBall v 0 1)
      ({openBall v 0 1, openBall v 1 1} : Finset _)
      (fun H hH ↦ (Finset.mem_insert.mp hH).elim
        (fun h ↦ h ▸ isValuativeBall_openBall v _ zero_lt_one)
        fun h ↦ Finset.mem_singleton.mp h ▸ isValuativeBall_openBall v _ zero_lt_one)
      (fun H hH ↦ (Finset.mem_insert.mp hH).elim
        (fun h ↦ h ▸ ⟨openBall_subset_closedBall v 0 1,
          fun hs ↦ by have h1 : (1 : ℚ) ∈ openBall v 0 1 := hs (by simp); simp at h1⟩)
        fun h ↦ Finset.mem_singleton.mp h ▸ ⟨fun x hx ↦ by
            rw [mem_closedBall_iff, sub_zero, show x = (x - 1) + 1 by ring]
            exact v.map_add_le (le_of_lt hx) (by simp),
          fun hs ↦ by have h0 : (0 : ℚ) ∈ openBall v 1 1 := hs (by simp); simp at h0⟩)
      fun q hq ↦ by
        rw [mem_closedBall_iff, sub_zero] at hq
        have hden_odd : ¬ (2 ∣ q.den) := Rat.padicValuation_le_one_iff.mp hq
        have hden_val : v (q.den : ℚ) = 1 := by
          rw [show v = Rat.padicValuation 2 from rfl, Rat.padicValuation_natCast,
            Int.padicValuation_eq_one_iff]; exact_mod_cast hden_odd
        have hq_eq : (q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
        simp only [Set.mem_iUnion, exists_prop, Finset.mem_insert, Finset.mem_singleton]
        by_cases hnum : (2 : ℤ) ∣ q.num
        · exact ⟨openBall v 0 1, Or.inl rfl, by
            rw [mem_openBall_iff, sub_zero, hq_eq, Valuation.map_div, hden_val, div_one,
              show v = Rat.padicValuation 2 from rfl, Rat.padicValuation_cast,
              Int.padicValuation_lt_one_iff]; exact hnum⟩
        · have hsub : (2 : ℤ) ∣ q.num - (q.den : ℤ) := by
            have : ¬ ((2 : ℤ) ∣ (q.den : ℤ)) := by exact_mod_cast hden_odd
            omega
          exact ⟨openBall v 1 1, Or.inr rfl, by
            rw [mem_openBall_iff, show q - 1 = ((q.num - (q.den : ℤ) : ℤ) : ℚ) / (q.den : ℚ) by
                push_cast; rw [sub_div, ← hq_eq, div_self (Nat.cast_ne_zero.mpr q.den_nz)],
              Valuation.map_div, hden_val, div_one, show v = Rat.padicValuation 2 from rfl,
              Rat.padicValuation_cast, Int.padicValuation_lt_one_iff]; exact hsub⟩

end Witnesses

end Valuation

end
