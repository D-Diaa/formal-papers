module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Shift-Avoiding Subset Pairs and Universal Combinatorial Bounds

For a permutation $\pi$ of a finite type $\alpha$ and cardinalities $u, v \in \mathbb{N}$, a
*shift-avoiding subset pair* is an ordered pair $(U, V)$ of disjoint subsets of $\alpha$ with
$|U| = u$, $|V| = v$, and $U \cap \pi(V) = \varnothing$. When $\pi$ is fixed-point-free on a
$d$-element set, the number of such pairs satisfies a sharp piecewise combinatorial upper bound
`PaperLib.InformationTheory.Coding.uvBound d u v` governed by the cycle structure of $\pi$ on small
subset sizes $u, v \in \{0, 1, 2, 3\}$.

## Main declarations

* `PaperLib.InformationTheory.Coding.shiftAvoidingPairs`: finite set of disjoint subset pairs
  $(U, V)$ with $|U| = u$, $|V| = v$, and $U \cap \pi(V) = \varnothing$.
* `PaperLib.InformationTheory.Coding.shiftAvoidingPairsSymmEquiv`,
  `PaperLib.InformationTheory.Coding.card_shiftAvoidingPairs_symm`: symmetry equivalence exchanging
  $(U, V)$ for $\pi$ with $(V, U)$ for $\pi^{-1}$.
* `PaperLib.InformationTheory.Coding.shiftAvoidingPairsCongr`,
  `PaperLib.InformationTheory.Coding.card_shiftAvoidingPairs_congr`: transport of shift-avoiding
  pairs along an equivalence $\alpha \simeq \beta$.
* `PaperLib.InformationTheory.Coding.card_shiftAvoidingPairs_eq_sum_powersetCard`: fiber
  enumeration over $v$-element subsets $V$ summing $\binom{|\alpha| - |V \cup \pi(V)|}{u}$.
* `PaperLib.InformationTheory.Coding.uvTwoCycleExpr`,
  `PaperLib.InformationTheory.Coding.uvBound`, `PaperLib.InformationTheory.Coding.uvBound_comm`:
  symmetric universal combinatorial upper bound function on $(d, u, v)$.
* `PaperLib.InformationTheory.Coding.card_shiftAvoidingPairs_le_uvBound`: universal upper bound
  `|shiftAvoidingPairs π u v| ≤ uvBound (Fintype.card α) u v` for fixed-point-free $\pi$.
* `PaperLib.InformationTheory.Coding.card_shiftAvoidingPairs_swap_mul_swap_two_two`,
  `PaperLib.InformationTheory.Coding.uvBound_four_two_two`,
  `PaperLib.InformationTheory.Coding.card_shiftAvoidingPairs_finRotate_four_two_two`: sharpness and
  cycle-dependence benchmarks on `Perm (Fin 4)` at $(d, u, v) = (4, 2, 2)$.
-/

public section

namespace PaperLib.InformationTheory.Coding

open Equiv Equiv.Perm

/-! ### Shift-avoiding subset pairs, symmetry, transport, and fiber enumeration -/

section ShiftAvoidingPairs

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- For a permutation `π` of a finite type `α` and cardinalities `u` and `v`,
`shiftAvoidingPairs π u v` is the finite set of ordered pairs `(U, V)` of disjoint subsets of `α`
with `|U| = u`, `|V| = v`, and `U` disjoint from `π(V)`. -/
@[expose]
def shiftAvoidingPairs (π : Perm α) (u v : ℕ) : Finset (Finset α × Finset α) :=
  {p : Finset α × Finset α |
    p.1.card = u ∧ p.2.card = v ∧ Disjoint p.1 p.2 ∧ Disjoint p.1 (p.2.map π.toEmbedding)}

/-- Unfolding equation for `shiftAvoidingPairs`. -/
theorem shiftAvoidingPairs_def (π : Perm α) (u v : ℕ) :
    shiftAvoidingPairs π u v =
      ({p : Finset α × Finset α |
        p.1.card = u ∧ p.2.card = v ∧ Disjoint p.1 p.2 ∧
          Disjoint p.1 (p.2.map π.toEmbedding)} : Finset (Finset α × Finset α)) := rfl

@[simp, grind =]
theorem mem_shiftAvoidingPairs {π : Perm α} {u v : ℕ} {p : Finset α × Finset α} :
    p ∈ shiftAvoidingPairs π u v ↔
      p.1.card = u ∧ p.2.card = v ∧ Disjoint p.1 p.2 ∧
        Disjoint p.1 (p.2.map π.toEmbedding) := by
  simp [shiftAvoidingPairs]

/-- Symmetry equivalence sending `(U, V) ∈ shiftAvoidingPairs π u v` to
`(V, U) ∈ shiftAvoidingPairs π⁻¹ v u`. -/
@[expose]
def shiftAvoidingPairsSymmEquiv (π : Perm α) (u v : ℕ) :
    shiftAvoidingPairs π u v ≃ shiftAvoidingPairs π⁻¹ v u where
  toFun p := ⟨p.1.swap, by
    rcases mem_shiftAvoidingPairs.mp p.2 with ⟨hu, hv, hdisj, hmap⟩
    refine mem_shiftAvoidingPairs.mpr ⟨hv, hu, hdisj.symm, Finset.disjoint_left.mpr ?_⟩
    intro y hy hmem
    rcases Finset.mem_map.mp hmem with ⟨x, hx, hxy⟩
    exact Finset.disjoint_left.mp hmap hx
      (Finset.mem_map.mpr ⟨y, hy, by simp [← hxy]⟩)⟩
  invFun p := ⟨p.1.swap, by
    rcases mem_shiftAvoidingPairs.mp p.2 with ⟨hv, hu, hdisj, hmap⟩
    refine mem_shiftAvoidingPairs.mpr ⟨hu, hv, hdisj.symm, Finset.disjoint_left.mpr ?_⟩
    intro x hx hmem
    rcases Finset.mem_map.mp hmem with ⟨y, hy, hyx⟩
    exact Finset.disjoint_left.mp hmap hy
      (Finset.mem_map.mpr ⟨x, hx, by simp [← hyx]⟩)⟩
  left_inv p := Subtype.ext (Prod.swap_swap p.1)
  right_inv p := Subtype.ext (Prod.swap_swap p.1)

@[simp]
theorem shiftAvoidingPairsSymmEquiv_apply (π : Perm α) (u v : ℕ)
    (p : shiftAvoidingPairs π u v) :
    (shiftAvoidingPairsSymmEquiv π u v p : Finset α × Finset α) = p.1.swap := rfl

@[simp]
theorem shiftAvoidingPairsSymmEquiv_symm_apply (π : Perm α) (u v : ℕ)
    (p : shiftAvoidingPairs π⁻¹ v u) :
    ((shiftAvoidingPairsSymmEquiv π u v).symm p : Finset α × Finset α) = p.1.swap := rfl

/-- Switching `(U, V)` to `(V, U)` and replacing `π` by `π⁻¹` preserves the number of
shift-avoiding subset pairs. -/
theorem card_shiftAvoidingPairs_symm (π : Perm α) (u v : ℕ) :
    (shiftAvoidingPairs π u v).card = (shiftAvoidingPairs π⁻¹ v u).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (shiftAvoidingPairsSymmEquiv π u v)

/-- Equivalence transporting shift-avoiding subset pairs along a bijection `e : α ≃ β`. -/
@[expose]
def shiftAvoidingPairsCongr {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (π : Perm α) (u v : ℕ) :
    shiftAvoidingPairs π u v ≃ shiftAvoidingPairs (e.permCongr π) u v where
  toFun p := ⟨(p.1.1.map e.toEmbedding, p.1.2.map e.toEmbedding), by
    rcases mem_shiftAvoidingPairs.mp p.2 with ⟨hu, hv, hdisj, hmap⟩
    refine mem_shiftAvoidingPairs.mpr ⟨by simpa using hu, by simpa using hv,
      Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_⟩
    · intro y hy₁ hy₂
      rcases Finset.mem_map.mp hy₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_map.mp hy₂ with ⟨x₂, hx₂, heq⟩
      exact Finset.disjoint_left.mp hdisj hx₁ (e.injective heq ▸ hx₂)
    · intro y hy₁ hy₂
      rcases Finset.mem_map.mp hy₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_map.mp hy₂ with ⟨_, hy₂', heq⟩
      rcases Finset.mem_map.mp hy₂' with ⟨x₂, hx₂, rfl⟩
      simp only [Equiv.coe_toEmbedding, Equiv.permCongr_apply, Equiv.symm_apply_apply] at heq
      exact Finset.disjoint_left.mp hmap hx₁
        (Finset.mem_map.mpr ⟨x₂, hx₂, e.injective heq⟩)⟩
  invFun p := ⟨(p.1.1.map e.symm.toEmbedding, p.1.2.map e.symm.toEmbedding), by
    rcases mem_shiftAvoidingPairs.mp p.2 with ⟨hu, hv, hdisj, hmap⟩
    refine mem_shiftAvoidingPairs.mpr ⟨by simpa using hu, by simpa using hv,
      Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_⟩
    · intro x hx₁ hx₂
      rcases Finset.mem_map.mp hx₁ with ⟨y₁, hy₁, rfl⟩
      rcases Finset.mem_map.mp hx₂ with ⟨y₂, hy₂, heq⟩
      exact Finset.disjoint_left.mp hdisj hy₁ (e.symm.injective heq ▸ hy₂)
    · intro x hx₁ hx₂
      rcases Finset.mem_map.mp hx₁ with ⟨y₁, hy₁, rfl⟩
      rcases Finset.mem_map.mp hx₂ with ⟨_, hx₂', heq⟩
      rcases Finset.mem_map.mp hx₂' with ⟨y₂, hy₂, rfl⟩
      simp only [Equiv.coe_toEmbedding] at heq
      have heq' : (e.permCongr π) y₂ = y₁ := by
        simpa [Equiv.permCongr_apply] using congrArg e heq
      exact Finset.disjoint_left.mp hmap hy₁
        (Finset.mem_map.mpr ⟨y₂, hy₂, heq'⟩)⟩
  left_inv p := by
    ext x <;> simp
  right_inv p := by
    ext y <;> simp

@[simp]
theorem shiftAvoidingPairsCongr_apply {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (π : Perm α) (u v : ℕ) (p : shiftAvoidingPairs π u v) :
    (shiftAvoidingPairsCongr e π u v p : Finset β × Finset β) =
      (p.1.1.map e.toEmbedding, p.1.2.map e.toEmbedding) := rfl

@[simp]
theorem shiftAvoidingPairsCongr_symm_apply {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (π : Perm α) (u v : ℕ) (p : shiftAvoidingPairs (e.permCongr π) u v) :
    ((shiftAvoidingPairsCongr e π u v).symm p : Finset α × Finset α) =
      (p.1.1.map e.symm.toEmbedding, p.1.2.map e.symm.toEmbedding) := rfl

/-- Transporting `π` along an equivalence `e : α ≃ β` preserves the cardinality of
`shiftAvoidingPairs`. -/
theorem card_shiftAvoidingPairs_congr {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (π : Perm α) (u v : ℕ) :
    (shiftAvoidingPairs π u v).card = (shiftAvoidingPairs (e.permCongr π) u v).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (shiftAvoidingPairsCongr e π u v)

/-- Fiber formula enumerating `shiftAvoidingPairs π u v` over all `v`-element subsets `V` of `α`:
for each `V`, the valid subsets `U` are precisely the `u`-element subsets of the complement of
`V ∪ π(V)`. -/
theorem card_shiftAvoidingPairs_eq_sum_powersetCard (π : Perm α) (u v : ℕ) :
    (shiftAvoidingPairs π u v).card =
      ∑ V ∈ (Finset.univ : Finset α).powersetCard v,
        (Fintype.card α - (V ∪ V.map π.toEmbedding).card).choose u := by
  let fiber (V : Finset α) : Finset (Finset α × Finset α) :=
    ((V ∪ V.map π.toEmbedding)ᶜ.powersetCard u).map
      ⟨fun U ↦ (U, V), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hbij : shiftAvoidingPairs π u v =
      ((Finset.univ : Finset α).powersetCard v).biUnion fiber := by
    ext ⟨U, V⟩
    simp only [mem_shiftAvoidingPairs, Finset.mem_biUnion, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, fiber, Finset.mem_map,
      Finset.subset_compl_iff_disjoint_right, Finset.disjoint_union_right]
    constructor
    · rintro ⟨hu, hv, hUV, hUπV⟩
      exact ⟨V, hv, U, ⟨⟨hUV, hUπV⟩, hu⟩, rfl⟩
    · rintro ⟨V', hv, U', ⟨⟨hUV, hUπV⟩, hu⟩, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨hu, hv, hUV, hUπV⟩
  have hdisj : (((Finset.univ : Finset α).powersetCard v : Finset (Finset α)) :
      Set (Finset α)).PairwiseDisjoint fiber := by
    intro V₁ _ V₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro p hp₁ hp₂
    simp only [fiber, Finset.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨U₁, _, rfl⟩
    rcases hp₂ with ⟨U₂, _, hEq⟩
    exact hne (Prod.mk.inj hEq).2.symm
  rw [hbij, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun V _ ↦ ?_
  dsimp only [fiber]
  rw [Finset.card_map, Finset.card_powersetCard, Finset.card_compl]

end ShiftAvoidingPairs

/-! ### Universal combinatorial upper bound `uvBound` -/

section UvBound

/-- Combinatorial expression counting shift-avoiding pairs `(U, V)` with `|U| = u` and `|V| = 2`
on a `d`-element set for a fixed-point-free permutation having `t₂` disjoint transpositions. -/
@[expose]
def uvTwoCycleExpr (d u t₂ : ℕ) : ℕ :=
  t₂ * (d - 2).choose u + (d - 2 * t₂) * (d - 3).choose u +
    (d.choose 2 + t₂ - d) * (d - 4).choose u

/-- Unfolding equation for `uvTwoCycleExpr`. -/
theorem uvTwoCycleExpr_def (d u t₂ : ℕ) :
    uvTwoCycleExpr d u t₂ =
      t₂ * (d - 2).choose u + (d - 2 * t₂) * (d - 3).choose u +
        (d.choose 2 + t₂ - d) * (d - 4).choose u := rfl

/-- Universal piecewise upper bound on `(shiftAvoidingPairs π u v).card` over all fixed-point-free
permutations `π` of a `d`-element finite set. -/
@[expose]
def uvBound (d u v : ℕ) : ℕ :=
  if d < u + v then 0
  else if u = 0 then d.choose v
  else if v = 0 then d.choose u
  else if d - 1 ≤ u ∨ d - 1 ≤ v then 0
  else if u = 1 then d * (d - 2).choose v
  else if v = 1 then d * (d - 2).choose u
  else if v = 2 then (Finset.range (d / 2 + 1)).sup fun t₂ ↦ uvTwoCycleExpr d u t₂
  else if u = 2 then (Finset.range (d / 2 + 1)).sup fun t₂ ↦ uvTwoCycleExpr d v t₂
  else if v = 3 then (d / 3) * (d - 3).choose u + (d.choose 3 - d / 3) * (d - 4).choose u
  else if u = 3 then (d / 3) * (d - 3).choose v + (d.choose 3 - d / 3) * (d - 4).choose v
  else d.choose u * (d - u).choose v

/-- Unfolding equation for `uvBound`. -/
theorem uvBound_def (d u v : ℕ) :
    uvBound d u v =
      if d < u + v then 0
      else if u = 0 then d.choose v
      else if v = 0 then d.choose u
      else if d - 1 ≤ u ∨ d - 1 ≤ v then 0
      else if u = 1 then d * (d - 2).choose v
      else if v = 1 then d * (d - 2).choose u
      else if v = 2 then (Finset.range (d / 2 + 1)).sup fun t₂ ↦ uvTwoCycleExpr d u t₂
      else if u = 2 then (Finset.range (d / 2 + 1)).sup fun t₂ ↦ uvTwoCycleExpr d v t₂
      else if v = 3 then (d / 3) * (d - 3).choose u + (d.choose 3 - d / 3) * (d - 4).choose u
      else if u = 3 then (d / 3) * (d - 3).choose v + (d.choose 3 - d / 3) * (d - 4).choose v
      else d.choose u * (d - u).choose v := rfl

private lemma choose_mul_choose_sub_comm (d u v : ℕ) :
    d.choose u * (d - u).choose v = d.choose v * (d - v).choose u := by
  have h1 := Nat.choose_mul (n := d) (Nat.le_add_right u v)
  have h2 := Nat.choose_mul (n := d) (Nat.le_add_left v u)
  rw [Nat.add_sub_cancel_left] at h1
  rw [Nat.add_sub_cancel] at h2
  rw [← h1, ← h2, Nat.choose_symm_add]

/-- The universal upper bound `uvBound d u v` is symmetric in `u` and `v`. -/
theorem uvBound_comm (d u v : ℕ) : uvBound d u v = uvBound d v u := by
  rw [uvBound_def, uvBound_def, add_comm v u]
  split_ifs with hlt hu0 hv0 huv0 hd1 hd2 hu1 hv1 hv2 hu2 hv3 hu3
  all_goals subst_vars; try rfl
  all_goals try omega
  exact choose_mul_choose_sub_comm d u v

end UvBound

/-! ### Proof of the universal upper bound `card_shiftAvoidingPairs_le_uvBound` -/

section UpperBoundHelpers

private lemma inv_apply_ne_self {α : Type*} {π : Perm α} (hπ : ∀ x : α, π x ≠ x) (x : α) :
    π⁻¹ x ≠ x := by
  intro h
  exact hπ x (by simpa using (congrArg π h).symm)

private lemma div_three_le_choose_three (d : ℕ) : d / 3 ≤ d.choose 3 := by
  match d with
  | 0 | 1 | 2 => simp
  | m + 3 =>
    have h1 : m + 1 ≤ (m + 3).choose 3 := by
      induction m with
      | zero => decide
      | succ k ih =>
        have hstep : (k + 1 + 3).choose 3 = (k + 3).choose 2 + (k + 3).choose 3 := by
          rw [show k + 1 + 3 = (k + 3) + 1 by omega]
          exact Nat.choose_succ_succ (k + 3) 2
        have hpos : 1 ≤ (k + 3).choose 2 := by
          have hle : (3 : ℕ).choose 2 ≤ (k + 3).choose 2 := Nat.choose_le_choose 2 (by omega)
          have h32 : (3 : ℕ).choose 2 = 3 := by decide
          omega
        omega
    omega

section DecidableHelpers

variable {α : Type*} [DecidableEq α]

private lemma pair_eq_imp_eq_of_apply_apply_ne {π : Perm α} (hπ : ∀ x : α, π x ≠ x)
    {x y : α} (hx : π (π x) ≠ x)
    (heq : ({x, π x} : Finset α) = {y, π y}) : x = y := by
  have hy_mem : y ∈ ({x, π x} : Finset α) := by
    rw [heq]
    simp
  rcases Finset.mem_insert.mp hy_mem with rfl | hy_eq
  · rfl
  · rw [Finset.mem_singleton] at hy_eq
    subst hy_eq
    have hx_mem : x ∈ ({π x, π (π x)} : Finset α) := by
      rw [← heq]
      simp
    rcases Finset.mem_insert.mp hx_mem with hx1 | hx2
    · exact False.elim (hπ x hx1.symm)
    · rw [Finset.mem_singleton] at hx2
      exact False.elim (hx hx2.symm)

private lemma eq_three_cycle_of_card_three_invariant {π : Perm α} (hπ : ∀ x : α, π x ≠ x)
    {V : Finset α} (hcard : V.card = 3) (hinv : V.map π.toEmbedding = V)
    {x : α} (hx : x ∈ V) :
    V = {x, π x, π (π x)} := by
  have hπx : π x ∈ V := by
    rw [← hinv]
    exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
  have hπ2x : π (π x) ∈ V := by
    rw [← hinv]
    exact Finset.mem_map.mpr ⟨π x, hπx, rfl⟩
  have hne2 : π (π x) ≠ x := by
    intro h2
    let S : Finset α := {x, π x}
    have hS_sub : S ⊆ V := by
      intro y hy
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    have hS_card : S.card = 2 := Finset.card_pair (hπ x).symm
    have hdiff_card : (V \ S).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS_sub, hcard, hS_card]
    rcases Finset.card_eq_one.mp hdiff_card with ⟨z, hz⟩
    have hz_mem : z ∈ V \ S := by rw [hz]; simp
    have hzV : z ∈ V := (Finset.mem_sdiff.mp hz_mem).1
    have hznotS : z ∉ S := (Finset.mem_sdiff.mp hz_mem).2
    have hπzV : π z ∈ V := by
      rw [← hinv]
      exact Finset.mem_map.mpr ⟨z, hzV, rfl⟩
    have hπznotS : π z ∉ S := by
      intro hmemS
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmemS
      rcases hmemS with hzx | hzx'
      · have hzx2 : π z = π (π x) := hzx.trans h2.symm
        exact hznotS (by simp [S, π.injective hzx2])
      · exact hznotS (by simp [S, π.injective hzx'])
    have hπz_diff : π z ∈ V \ S := Finset.mem_sdiff.mpr ⟨hπzV, hπznotS⟩
    rw [hz, Finset.mem_singleton] at hπz_diff
    exact hπ z hπz_diff
  have hsub3 : ({x, π x, π (π x)} : Finset α) ⊆ V := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have hnotmem : x ∉ ({π x, π (π x)} : Finset α) := by
    simp [(hπ x).symm, hne2.symm]
  have hcard3 : ({x, π x, π (π x)} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_pair (hπ (π x)).symm]
  exact (Finset.eq_of_subset_of_card_le hsub3 (by rw [hcard, hcard3])).symm

end DecidableHelpers

section FintypeProof

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma card_shiftAvoidingPairs_eq_zero_of_lt_add (π : Perm α) {u v : ℕ}
    (h : Fintype.card α < u + v) :
    (shiftAvoidingPairs π u v).card = 0 := by
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
  intro p hp
  rcases mem_shiftAvoidingPairs.mp hp with ⟨hu, hv, hdisj, -⟩
  have hle : (p.1 ∪ p.2).card ≤ Fintype.card α := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hu, hv] at hle
  omega

private lemma card_shiftAvoidingPairs_zero_left (π : Perm α) (v : ℕ) :
    (shiftAvoidingPairs π 0 v).card = (Fintype.card α).choose v := by
  rw [card_shiftAvoidingPairs_eq_sum_powersetCard]
  simp

private lemma card_shiftAvoidingPairs_eq_zero_of_sub_one_le_right {π : Perm α}
    (hπ : ∀ x : α, π x ≠ x) {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : Fintype.card α - 1 ≤ v) :
    (shiftAvoidingPairs π u v).card = 0 := by
  rw [card_shiftAvoidingPairs_eq_sum_powersetCard]
  refine Finset.sum_eq_zero fun V hV ↦ ?_
  rw [Finset.mem_powersetCard] at hV
  have hVle : V.card ≤ Fintype.card α := hV.2 ▸ Finset.card_le_univ V
  have hcases : V.card = Fintype.card α ∨ V.card = Fintype.card α - 1 := by omega
  have huniv : (V ∪ V.map π.toEmbedding).card = Fintype.card α := by
    rcases hcases with hfull | hsub1
    · have hVeq : V = Finset.univ := Finset.eq_univ_of_card V hfull
      simp [hVeq]
    · have hc1 : Vᶜ.card = 1 := by
        rw [Finset.card_compl, hsub1]
        omega
      rcases Finset.card_eq_one.mp hc1 with ⟨x, hx⟩
      have hinv_ne : π⁻¹ x ≠ x := inv_apply_ne_self hπ x
      have hinv_mem : π⁻¹ x ∈ V := by
        by_contra hnot
        have hmemc : π⁻¹ x ∈ Vᶜ := Finset.mem_compl.mpr hnot
        rw [hx, Finset.mem_singleton] at hmemc
        exact hinv_ne hmemc
      have hx_map : x ∈ V.map π.toEmbedding := by
        refine Finset.mem_map.mpr ⟨π⁻¹ x, hinv_mem, ?_⟩
        simp
      have heq_univ : V ∪ V.map π.toEmbedding = Finset.univ := by
        ext y
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        by_cases hyx : y = x
        · exact Or.inr (hyx ▸ hx_map)
        · refine Or.inl ?_
          by_contra hnot
          have hmemc : y ∈ Vᶜ := Finset.mem_compl.mpr hnot
          rw [hx, Finset.mem_singleton] at hmemc
          exact hyx hmemc
      simp [heq_univ]
  rw [huniv, Nat.sub_self]
  exact Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hu)

private lemma card_shiftAvoidingPairs_one_right {π : Perm α} (hπ : ∀ x : α, π x ≠ x) (u : ℕ) :
    (shiftAvoidingPairs π u 1).card = Fintype.card α * (Fintype.card α - 2).choose u := by
  rw [card_shiftAvoidingPairs_eq_sum_powersetCard]
  have hterm : ∀ V ∈ (Finset.univ : Finset α).powersetCard 1,
      (Fintype.card α - (V ∪ V.map π.toEmbedding).card).choose u =
        (Fintype.card α - 2).choose u := by
    intro V hV
    rw [Finset.mem_powersetCard] at hV
    rcases Finset.card_eq_one.mp hV.2 with ⟨x, rfl⟩
    have hcard2 : (({x} : Finset α) ∪ ({x} : Finset α).map π.toEmbedding).card = 2 := by
      have hunion : ({x} : Finset α) ∪ ({x} : Finset α).map π.toEmbedding = {x, π x} := by
        ext y
        simp
      rw [hunion]
      exact Finset.card_pair (hπ x).symm
    rw [hcard2]
  rw [Finset.sum_congr rfl hterm]
  simp

private lemma card_shiftAvoidingPairs_two_right_le {π : Perm α} (hπ : ∀ x : α, π x ≠ x)
    (u : ℕ) :
    (shiftAvoidingPairs π u 2).card ≤
      (Finset.range (Fintype.card α / 2 + 1)).sup fun t₂ ↦
        uvTwoCycleExpr (Fintype.card α) u t₂ := by
  set d := Fintype.card α
  let pairOf : α → Finset α := fun x ↦ {x, π x}
  let P₂ : Finset (Finset α) := (Finset.univ : Finset α).powersetCard 2
  let I₂ : Finset α := {x : α | π (π x) = x}
  let C₂ : Finset (Finset α) := I₂.image pairOf
  let E₁ : Finset (Finset α) := (Finset.univ \ I₂).image pairOf
  have hpair_mem : ∀ x : α, pairOf x ∈ P₂ := fun x ↦ by
    simp [P₂, pairOf, Finset.card_pair (hπ x).symm]
  have hC₂_sub : C₂ ⊆ P₂ := by
    intro V hV
    rcases Finset.mem_image.mp hV with ⟨x, _, rfl⟩
    exact hpair_mem x
  have hE₁_sub : E₁ ⊆ P₂ := by
    intro V hV
    rcases Finset.mem_image.mp hV with ⟨x, _, rfl⟩
    exact hpair_mem x
  have hI₂_card : I₂.card = 2 * C₂.card := by
    rw [Finset.card_eq_sum_card_image pairOf]
    have hfib : ∀ V ∈ C₂, ({y ∈ I₂ | pairOf y = V}).card = 2 := by
      intro V hV
      rcases Finset.mem_image.mp hV with ⟨x, hxI, rfl⟩
      have hx_inv : π (π x) = x := by simpa [I₂] using hxI
      have hset : {y ∈ I₂ | pairOf y = pairOf x} = {x, π x} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hy⟩
          have hym : y ∈ pairOf x := by rw [← hy]; simp [pairOf]
          simpa [pairOf] using hym
        · rintro (hy | hy)
          · rw [hy]
            exact ⟨hxI, rfl⟩
          · rw [hy]
            exact ⟨by simp [I₂, hx_inv], by simp [pairOf, hx_inv, Finset.pair_comm]⟩
      rw [hset]
      exact Finset.card_pair (hπ x).symm
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hI₂_le : I₂.card ≤ d := Finset.card_le_univ I₂
  have hE₁_card : E₁.card = d - 2 * C₂.card := by
    have hinj : Set.InjOn pairOf (Finset.univ \ I₂ : Finset α) := by
      intro x hx y _ hxy
      have hxnot : π (π x) ≠ x := by
        simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and, I₂,
          Finset.mem_filter] at hx
        exact hx
      exact pair_eq_imp_eq_of_apply_apply_ne hπ hxnot hxy
    rw [Finset.card_image_of_injOn hinj, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ I₂), Finset.card_univ, hI₂_card]
  have hdisj_CE : Disjoint C₂ E₁ := by
    refine Finset.disjoint_left.mpr fun V hVC hVE ↦ ?_
    rcases Finset.mem_image.mp hVC with ⟨y, hyI, rfl⟩
    rcases Finset.mem_image.mp hVE with ⟨x, hxE, hxy⟩
    have hxnot : π (π x) ≠ x := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, I₂, Finset.mem_filter] at hxE
      exact hxE
    have hxeq : x = y := pair_eq_imp_eq_of_apply_apply_ne hπ hxnot hxy
    subst hxeq
    exact hxnot (by simpa [I₂] using hyI)
  let R₂ : Finset (Finset α) := P₂ \ (C₂ ∪ E₁)
  have hCE_sub : C₂ ∪ E₁ ⊆ P₂ := Finset.union_subset hC₂_sub hE₁_sub
  have hCE_card : (C₂ ∪ E₁).card = d - C₂.card := by
    rw [Finset.card_union_of_disjoint hdisj_CE, hE₁_card]
    omega
  have hCE_le_P₂ : d - C₂.card ≤ d.choose 2 := by
    have hle : (C₂ ∪ E₁).card ≤ P₂.card := Finset.card_le_card hCE_sub
    simpa [hCE_card, P₂, d] using hle
  have hR₂_card : R₂.card = d.choose 2 + C₂.card - d := by
    have hs : R₂.card = P₂.card - (C₂ ∪ E₁).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCE_sub]
    have hP₂_card : P₂.card = d.choose 2 := by simp [P₂, d]
    rw [hs, hP₂_card, hCE_card]
    omega
  have hval_C₂ : ∀ V ∈ C₂, (V ∪ V.map π.toEmbedding).card = 2 := by
    intro V hV
    rcases Finset.mem_image.mp hV with ⟨x, hxI, rfl⟩
    have hx_inv : π (π x) = x := by simpa [I₂] using hxI
    have hmap : (pairOf x).map π.toEmbedding = pairOf x := by
      ext z
      simp only [pairOf, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
        Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨w, hw | hw, rfl⟩
        · exact Or.inr (congrArg π hw)
        · rw [hw]
          exact Or.inl hx_inv
      · rintro (hz | hz)
        · exact ⟨π x, Or.inr rfl, hx_inv.trans hz.symm⟩
        · exact ⟨x, Or.inl rfl, hz.symm⟩
    rw [hmap, Finset.union_idempotent]
    exact Finset.card_pair (hπ x).symm
  have hval_E₁ : ∀ V ∈ E₁, (V ∪ V.map π.toEmbedding).card = 3 := by
    intro V hV
    rcases Finset.mem_image.mp hV with ⟨x, hxE, rfl⟩
    have hxnot : π (π x) ≠ x := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, I₂, Finset.mem_filter] at hxE
      exact hxE
    have hunion : pairOf x ∪ (pairOf x).map π.toEmbedding = insert x {π x, π (π x)} := by
      ext z
      simp only [pairOf, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ((hz | hz) | ⟨w, hw | hw, rfl⟩)
        · exact Or.inl hz
        · exact Or.inr (Or.inl hz)
        · exact Or.inr (Or.inl (congrArg π hw))
        · exact Or.inr (Or.inr (congrArg π hw))
      · rintro (hz | hz | hz)
        · exact Or.inl (Or.inl hz)
        · exact Or.inl (Or.inr hz)
        · exact Or.inr ⟨π x, Or.inr rfl, hz.symm⟩
    have hnotmem : x ∉ ({π x, π (π x)} : Finset α) := by
      simp [(hπ x).symm, hxnot.symm]
    rw [hunion, Finset.card_insert_of_notMem hnotmem, Finset.card_pair (hπ (π x)).symm]
  have hval_R₂ : ∀ V ∈ R₂, (V ∪ V.map π.toEmbedding).card = 4 := by
    intro V hVR
    have hVP : V ∈ P₂ := (Finset.mem_sdiff.mp hVR).1
    have hVnot : V ∉ C₂ ∪ E₁ := (Finset.mem_sdiff.mp hVR).2
    have hVcard : V.card = 2 := (Finset.mem_powersetCard.mp hVP).2
    have hdisj_V : Disjoint V (V.map π.toEmbedding) := by
      refine Finset.disjoint_right.mpr fun z hzmap hzV ↦ ?_
      rcases Finset.mem_map.mp hzmap with ⟨x, hxV, rfl⟩
      have hsub : pairOf x ⊆ V := by
        intro w hw
        simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have hpeq : pairOf x = V :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hVcard, Finset.card_pair (hπ x).symm])
      by_cases hxI : x ∈ I₂
      · exact hVnot (Finset.mem_union_left E₁ (hpeq ▸ Finset.mem_image_of_mem pairOf hxI))
      · have hxE : x ∈ Finset.univ \ I₂ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxI⟩
        exact hVnot (Finset.mem_union_right C₂ (hpeq ▸ Finset.mem_image_of_mem pairOf hxE))
    rw [Finset.card_union_of_disjoint hdisj_V, Finset.card_map, hVcard]
  have heq : (shiftAvoidingPairs π u 2).card = uvTwoCycleExpr d u C₂.card := by
    rw [card_shiftAvoidingPairs_eq_sum_powersetCard]
    change ∑ V ∈ P₂, (d - (V ∪ V.map π.toEmbedding).card).choose u =
      uvTwoCycleExpr d u C₂.card
    have hpart : P₂ = (C₂ ∪ E₁) ∪ R₂ := (Finset.union_sdiff_of_subset hCE_sub).symm
    rw [hpart, Finset.sum_union Finset.disjoint_sdiff, Finset.sum_union hdisj_CE]
    have hsumC : ∑ V ∈ C₂, (d - (V ∪ V.map π.toEmbedding).card).choose u =
        C₂.card * (d - 2).choose u := by
      rw [Finset.sum_congr rfl fun V hV ↦ by rw [hval_C₂ V hV], Finset.sum_const, smul_eq_mul]
    have hsumE : ∑ V ∈ E₁, (d - (V ∪ V.map π.toEmbedding).card).choose u =
        (d - 2 * C₂.card) * (d - 3).choose u := by
      rw [Finset.sum_congr rfl fun V hV ↦ by rw [hval_E₁ V hV], Finset.sum_const, smul_eq_mul,
        hE₁_card]
    have hsumR : ∑ V ∈ R₂, (d - (V ∪ V.map π.toEmbedding).card).choose u =
        (d.choose 2 + C₂.card - d) * (d - 4).choose u := by
      rw [Finset.sum_congr rfl fun V hV ↦ by rw [hval_R₂ V hV], Finset.sum_const, smul_eq_mul,
        hR₂_card]
    rw [hsumC, hsumE, hsumR, uvTwoCycleExpr_def]
  rw [heq]
  have hmem : C₂.card ∈ Finset.range (d / 2 + 1) := Finset.mem_range.mpr (by omega)
  exact Finset.le_sup (f := fun t₂ ↦ uvTwoCycleExpr d u t₂) hmem

private lemma card_shiftAvoidingPairs_three_right_le {π : Perm α} (hπ : ∀ x : α, π x ≠ x)
    (u : ℕ) :
    (shiftAvoidingPairs π u 3).card ≤
      (Fintype.card α / 3) * (Fintype.card α - 3).choose u +
        ((Fintype.card α).choose 3 - Fintype.card α / 3) * (Fintype.card α - 4).choose u := by
  set d := Fintype.card α
  let P₃ : Finset (Finset α) := (Finset.univ : Finset α).powersetCard 3
  let C₃ : Finset (Finset α) := {V ∈ P₃ | V.map π.toEmbedding = V}
  have hC₃_sub : C₃ ⊆ P₃ := Finset.filter_subset _ P₃
  have hdisj_C₃ : (C₃ : Set (Finset α)).PairwiseDisjoint id := by
    intro V₁ hV₁ V₂ hV₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    simp only [Finset.mem_coe, C₃, Finset.mem_filter, P₃, Finset.mem_powersetCard] at hV₁ hV₂
    have heq₁ := eq_three_cycle_of_card_three_invariant hπ hV₁.1.2 hV₁.2 hx₁
    have heq₂ := eq_three_cycle_of_card_three_invariant hπ hV₂.1.2 hV₂.2 hx₂
    exact heq₁.trans heq₂.symm
  have ht₃_le : C₃.card ≤ d / 3 := by
    have hbi : (C₃.biUnion id).card ≤ d := Finset.card_le_univ _
    rw [Finset.card_biUnion hdisj_C₃] at hbi
    dsimp only [id] at hbi
    have h3 : ∑ V ∈ C₃, V.card = C₃.card * 3 := by
      have hcardV : ∀ V ∈ C₃, V.card = 3 := fun V hV ↦
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hV).1).2
      rw [Finset.sum_congr rfl hcardV, Finset.sum_const, smul_eq_mul]
    rw [h3] at hbi
    omega
  rw [card_shiftAvoidingPairs_eq_sum_powersetCard]
  change ∑ V ∈ P₃, (d - (V ∪ V.map π.toEmbedding).card).choose u ≤ _
  rw [← Finset.union_sdiff_of_subset hC₃_sub, Finset.sum_union Finset.disjoint_sdiff]
  have hsumC : ∑ V ∈ C₃, (d - (V ∪ V.map π.toEmbedding).card).choose u =
      C₃.card * (d - 3).choose u := by
    have hterm : ∀ V ∈ C₃,
        (d - (V ∪ V.map π.toEmbedding).card).choose u = (d - 3).choose u := by
      intro V hV
      rcases Finset.mem_filter.mp hV with ⟨hVP, hinv⟩
      rw [hinv, Finset.union_idempotent, (Finset.mem_powersetCard.mp hVP).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hsumR : ∑ V ∈ P₃ \ C₃, (d - (V ∪ V.map π.toEmbedding).card).choose u ≤
      (d.choose 3 - C₃.card) * (d - 4).choose u := by
    have hterm : ∀ V ∈ P₃ \ C₃,
        (d - (V ∪ V.map π.toEmbedding).card).choose u ≤ (d - 4).choose u := by
      intro V hVR
      rcases Finset.mem_sdiff.mp hVR with ⟨hVP, hnotC⟩
      have hVcard : V.card = 3 := (Finset.mem_powersetCard.mp hVP).2
      have hne_inv : V.map π.toEmbedding ≠ V := fun hinv ↦
        hnotC (Finset.mem_filter.mpr ⟨hVP, hinv⟩)
      have hge4 : 4 ≤ (V ∪ V.map π.toEmbedding).card := by
        by_contra hlt4
        have hle3 : (V ∪ V.map π.toEmbedding).card ≤ 3 := by omega
        have hu_eq : V ∪ V.map π.toEmbedding = V :=
          (Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)).symm
        have hmap_sub : V.map π.toEmbedding ⊆ V := fun y hy ↦ by
          rw [← hu_eq]
          exact Finset.mem_union_right V hy
        have hmap_eq : V.map π.toEmbedding = V :=
          Finset.eq_of_subset_of_card_le hmap_sub (by simp [hVcard])
        exact hne_inv hmap_eq
      exact Nat.choose_le_choose u (by omega)
    have hle := Finset.sum_le_card_nsmul (P₃ \ C₃) _ ((d - 4).choose u) hterm
    have hP₃_card : (P₃ \ C₃).card = d.choose 3 - C₃.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC₃_sub]
      simp [P₃, d]
    simpa [hP₃_card] using hle
  have hmono : (d - 4).choose u ≤ (d - 3).choose u := Nat.choose_le_choose u (by omega)
  have hdiv_le : d / 3 ≤ d.choose 3 := div_three_le_choose_three d
  have hsplit : d.choose 3 - C₃.card = (d.choose 3 - d / 3) + (d / 3 - C₃.card) := by omega
  calc
    (∑ V ∈ C₃, (d - (V ∪ V.map π.toEmbedding).card).choose u) +
        ∑ V ∈ P₃ \ C₃, (d - (V ∪ V.map π.toEmbedding).card).choose u
      ≤ C₃.card * (d - 3).choose u + (d.choose 3 - C₃.card) * (d - 4).choose u := by
          rw [hsumC]
          exact Nat.add_le_add_left hsumR _
    _ = C₃.card * (d - 3).choose u + (d / 3 - C₃.card) * (d - 4).choose u +
          (d.choose 3 - d / 3) * (d - 4).choose u := by
          rw [hsplit, Nat.add_mul]
          omega
    _ ≤ C₃.card * (d - 3).choose u + (d / 3 - C₃.card) * (d - 3).choose u +
          (d.choose 3 - d / 3) * (d - 4).choose u :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hmono) _) _
    _ = (d / 3) * (d - 3).choose u + (d.choose 3 - d / 3) * (d - 4).choose u := by
          rw [← Nat.add_mul, Nat.add_sub_of_le ht₃_le]

private lemma card_shiftAvoidingPairs_le_choose_mul (π : Perm α) (u v : ℕ) :
    (shiftAvoidingPairs π u v).card ≤
      (Fintype.card α).choose u * (Fintype.card α - u).choose v := by
  rw [card_shiftAvoidingPairs_symm, card_shiftAvoidingPairs_eq_sum_powersetCard]
  have hterm : ∀ U ∈ (Finset.univ : Finset α).powersetCard u,
      (Fintype.card α - (U ∪ U.map π⁻¹.toEmbedding).card).choose v ≤
        (Fintype.card α - u).choose v := by
    intro U hU
    have hUcard : U.card = u := (Finset.mem_powersetCard.mp hU).2
    have hle : u ≤ (U ∪ U.map π⁻¹.toEmbedding).card :=
      hUcard ▸ Finset.card_le_card Finset.subset_union_left
    exact Nat.choose_le_choose v (Nat.sub_le_sub_left hle _)
  simpa using Finset.sum_le_card_nsmul ((Finset.univ : Finset α).powersetCard u) _
    ((Fintype.card α - u).choose v) hterm

/-- For every fixed-point-free permutation `π` of a finite type `α` and all `u, v : ℕ`, the
number of shift-avoiding subset pairs `(U, V)` is bounded above by
`uvBound (Fintype.card α) u v`. -/
theorem card_shiftAvoidingPairs_le_uvBound {π : Perm α} (hπ : ∀ x : α, π x ≠ x) (u v : ℕ) :
    (shiftAvoidingPairs π u v).card ≤ uvBound (Fintype.card α) u v := by
  have hπ_inv : ∀ x : α, π⁻¹ x ≠ x := inv_apply_ne_self hπ
  rw [uvBound_def]
  split_ifs with hlt hu0 hv0 hd1 hu1 hv1 hv2 hu2 hv3 hu3
  · exact (card_shiftAvoidingPairs_eq_zero_of_lt_add π hlt).le
  · subst hu0
    exact (card_shiftAvoidingPairs_zero_left π v).le
  · subst hv0
    rw [card_shiftAvoidingPairs_symm]
    exact (card_shiftAvoidingPairs_zero_left π⁻¹ u).le
  · rcases hd1 with hdu | hdv
    · rw [card_shiftAvoidingPairs_symm]
      exact (card_shiftAvoidingPairs_eq_zero_of_sub_one_le_right hπ_inv hv0 hu0 hdu).le
    · exact (card_shiftAvoidingPairs_eq_zero_of_sub_one_le_right hπ hu0 hv0 hdv).le
  · subst hu1
    rw [card_shiftAvoidingPairs_symm]
    exact (card_shiftAvoidingPairs_one_right hπ_inv v).le
  · subst hv1
    exact (card_shiftAvoidingPairs_one_right hπ u).le
  · subst hv2
    exact card_shiftAvoidingPairs_two_right_le hπ u
  · subst hu2
    rw [card_shiftAvoidingPairs_symm]
    exact card_shiftAvoidingPairs_two_right_le hπ_inv v
  · subst hv3
    exact card_shiftAvoidingPairs_three_right_le hπ u
  · subst hu3
    rw [card_shiftAvoidingPairs_symm]
    exact card_shiftAvoidingPairs_three_right_le hπ_inv v
  · exact card_shiftAvoidingPairs_le_choose_mul π u v

end FintypeProof

end UpperBoundHelpers

/-! ### Sharpness and cycle-structure benchmarks on `Perm (Fin 4)` -/

section Benchmarks

/-- On `Fin 4`, the product of two disjoint transpositions `(0 1)(2 3)` admits exactly `2`
shift-avoiding subset pairs of sizes `(2, 2)`, attaining `uvBound 4 2 2`. -/
theorem card_shiftAvoidingPairs_swap_mul_swap_two_two :
    (shiftAvoidingPairs (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) 2 2).card = 2 := by
  rw [card_shiftAvoidingPairs_eq_sum_powersetCard]
  decide

/-- At `(d, u, v) = (4, 2, 2)`, the universal upper bound `uvBound 4 2 2` equals `2`. -/
theorem uvBound_four_two_two : uvBound 4 2 2 = 2 := by
  decide

/-- On `Fin 4`, the `4`-cycle `finRotate 4` admits `0` shift-avoiding subset pairs of sizes
`(2, 2)`, demonstrating strict cycle-structure dependence among fixed-point-free permutations. -/
theorem card_shiftAvoidingPairs_finRotate_four_two_two :
    (shiftAvoidingPairs (finRotate 4) 2 2).card = 0 := by
  rw [card_shiftAvoidingPairs_eq_sum_powersetCard]
  decide

end Benchmarks

end PaperLib.InformationTheory.Coding
