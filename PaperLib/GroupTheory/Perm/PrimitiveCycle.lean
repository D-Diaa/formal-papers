module

public import PaperLib.GroupTheory.Perm.LivingstoneWagner
public import PaperLib.Meta.Megatheorem

import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Jordan

/-!
# Primitive Permutation Groups Containing a Cycle

Canonical theory and external-pillar module for primitive permutation groups containing a cycle:

1. **Unconditional short-cycle and prime-cycle giant criteria (under standard Lean axioms)**:
  - `PaperLib.Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isCycle_of_card_support_le_three`:
    any finite primitive permutation group containing a cycle of length at most `3` contains the
    alternating group (without any fixed-point lower bound).
  - `PaperLib.Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isCycle_of_prime_card_support`:
    Jordan's 1873 prime-cycle theorem via
    `TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem`.
2. **Sharpness counterexamples (under standard Lean axioms)**:
  - `PaperLib.Equiv.Perm.exists_isPreprimitive_isCycle_add_two_not_alternatingGroup_le`:
    $\mathrm{PGL}_2(5)$ acting on
    $\mathbb{P}^1(\mathbb{F}_5) \simeq \mathrm{Option}\,(\mathbb{Z}/5\mathbb{Z})$ of degree $6$ is
    $2$-transitive (hence primitive), contains the composite $4$-cycle $(1\,2\,4\,3)$ with $2$
    fixed points ($4 + 2 = 6$), and does not contain $A_6$.
  - `PaperLib.Equiv.Perm.exists_isPretransitive_isCycle_add_three_not_alternatingGroup_le`: the
    imprimitive wreath subgroup $\mathfrak{S}_2 \wr \mathfrak{S}_3 \le \mathfrak{S}_6$ acts
    transitively on `Fin 6`, contains a transposition with $4$ fixed points ($2 + 3 \le 6$), and
    does not contain $A_6$.
3. **Canonical Jones primitive-cycle megatheorem and `@[megatheorem_corollary]` consequences**:
  - `PaperLib.Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem`: Gareth A. Jones
    (2014), *Primitive permutation groups containing a cycle*, Corollary 1.3 (using CFSG and
    O'Nan–Scott).
  - `PaperLib.Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem_of_natCard`,
    `PaperLib.Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isCycle_of_three_le_fixedPoints`,
    `PaperLib.Equiv.Perm.eq_top_of_isPreprimitive_of_isCycle_mem_of_even_support`, and
    `PaperLib.Equiv.Perm.isMultiplyPretransitive_of_isPreprimitive_of_isCycle_mem`.

## Main declarations

- `PaperLib.Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isCycle_of_card_support_le_three`
- `PaperLib.Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isCycle_of_prime_card_support`
- `PaperLib.Equiv.Perm.exists_isPreprimitive_isCycle_add_two_not_alternatingGroup_le`
- `PaperLib.Equiv.Perm.exists_isPretransitive_isCycle_add_three_not_alternatingGroup_le`
- `PaperLib.Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem`
- `PaperLib.Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem_of_natCard`
- `PaperLib.Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isCycle_of_three_le_fixedPoints`
- `PaperLib.Equiv.Perm.eq_top_of_isPreprimitive_of_isCycle_mem_of_even_support`
- `PaperLib.Equiv.Perm.isMultiplyPretransitive_of_isPreprimitive_of_isCycle_mem`
-/

public section

universe u

open Equiv Equiv.Perm

namespace PaperLib.Equiv.Perm

section StandardAxioms

/-- **Unconditional short-cycle giant criterion**: any finite primitive permutation group containing
a nontrivial cycle `γ` of support cardinality at most `3` (i.e. a transposition or `3`-cycle)
contains `alternatingGroup α` without any fixed-point lower bound. -/
theorem alternatingGroup_le_of_isPreprimitive_of_isCycle_of_card_support_le_three
    {α : Type u} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)}
    (hG : MulAction.IsPreprimitive G α) {γ : Perm α} (hγ : γ ∈ G)
    (hcyc : γ.IsCycle) (hle3 : γ.support.card ≤ 3) :
    alternatingGroup α ≤ G := by
  have h2 : 2 ≤ γ.support.card := hcyc.two_le_card_support
  by_cases hswap_card : γ.support.card = 2
  · have hswap : γ.IsSwap := card_support_eq_two.mp hswap_card
    exact (subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hG γ hswap hγ).symm ▸ le_top
  · have hcard3 : γ.support.card = 3 := by omega
    have h3 : γ.IsThreeCycle := by
      change γ.cycleType = {3}
      rcases Multiset.card_eq_one.mp (card_cycleType_eq_one.mpr hcyc) with ⟨c, hc⟩
      have hsum := γ.sum_cycleType
      rw [hc, Multiset.sum_singleton, hcard3] at hsum
      rw [hc, hsum]
    exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG h3 hγ

/-- **Jordan's prime-cycle theorem (1873)**: any finite primitive permutation group containing a
cycle `γ` of prime length `p` with `γ.support.card + 3 ≤ Fintype.card α` contains
`alternatingGroup α`. -/
theorem alternatingGroup_le_of_isPreprimitive_of_isCycle_of_prime_card_support
    {α : Type u} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)}
    (hG : MulAction.IsPreprimitive G α) {γ : Perm α} (hγ : γ ∈ G)
    (hcyc : γ.IsCycle) (hp : γ.support.card.Prime)
    (hlen : γ.support.card + 3 ≤ Fintype.card α) :
    alternatingGroup α ≤ G := by
  rw [← Nat.card_eq_fintype_card] at hlen
  exact TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hG hp hlen hcyc rfl hγ

/-! ### Sharpness witnesses under standard Lean axioms -/

private lemma zmod5_pow_four_eq_one {k : ZMod 5} (hk : k ≠ 0) : k ^ 4 = 1 := by
  fin_cases k
  · exact False.elim (hk rfl)
  all_goals decide

private lemma zmod5_mul_ne_zero {a b : ZMod 5} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  fin_cases a <;> fin_cases b
  all_goals first | exact False.elim (ha rfl) | exact False.elim (hb rfl) | decide

private def pgl5Lift : Option (ZMod 5) → ZMod 5 × ZMod 5
  | none => (1, 0)
  | some x => (x, 1)

private def pgl5Det (u v : ZMod 5 × ZMod 5) : ZMod 5 :=
  u.1 * v.2 - u.2 * v.1

private def pgl5CrossRatio (w x y z : Option (ZMod 5)) : ZMod 5 :=
  (pgl5Det (pgl5Lift w) (pgl5Lift x) * pgl5Det (pgl5Lift y) (pgl5Lift z)) *
    (pgl5Det (pgl5Lift w) (pgl5Lift z) * pgl5Det (pgl5Lift y) (pgl5Lift x)) ^ 3

private def pgl5InvFun : Option (ZMod 5) → Option (ZMod 5)
  | none => some 0
  | some x => if x = 0 then none else some (-x ^ 3)

private lemma pgl5InvFun_involutive : Function.Involutive pgl5InvFun := by
  rintro (_ | x)
  · rfl
  · fin_cases x <;> decide

private def pgl5InvLam : Option (ZMod 5) → ZMod 5
  | none => 1
  | some x => if x = 0 then -1 else x ^ 3

private lemma pgl5CrossRatio_mem_of_linear {σ : Perm (Option (ZMod 5))}
    (a b c d : ZMod 5) (hdet : a * d - b * c ≠ 0) (lam : Option (ZMod 5) → ZMod 5)
    (hlam : ∀ p, lam p ≠ 0)
    (hmap : ∀ p, pgl5Lift (σ p) =
      (lam p * (a * (pgl5Lift p).1 + b * (pgl5Lift p).2),
       lam p * (c * (pgl5Lift p).1 + d * (pgl5Lift p).2))) :
    ∀ w x y z : Option (ZMod 5), pgl5CrossRatio (σ w) (σ x) (σ y) (σ z) =
      pgl5CrossRatio w x y z := by
  have hdet_eq : ∀ u v : Option (ZMod 5),
      pgl5Det (pgl5Lift (σ u)) (pgl5Lift (σ v)) =
        (lam u * lam v * (a * d - b * c)) * pgl5Det (pgl5Lift u) (pgl5Lift v) := by
    intro u v
    rw [pgl5Det, hmap u, hmap v, pgl5Det]
    ring
  intro w x y z
  simp only [pgl5CrossRatio, hdet_eq]
  set k : ZMod 5 :=
    lam w * lam x * (a * d - b * c) * (lam y * lam z * (a * d - b * c))
  have hnz_k : k ≠ 0 :=
    zmod5_mul_ne_zero (zmod5_mul_ne_zero (zmod5_mul_ne_zero (hlam w) (hlam x)) hdet)
      (zmod5_mul_ne_zero (zmod5_mul_ne_zero (hlam y) (hlam z)) hdet)
  set A : ZMod 5 := pgl5Det (pgl5Lift w) (pgl5Lift x) * pgl5Det (pgl5Lift y) (pgl5Lift z)
  set B : ZMod 5 := pgl5Det (pgl5Lift w) (pgl5Lift z) * pgl5Det (pgl5Lift y) (pgl5Lift x)
  have hpoly :
      (lam w * lam x * (a * d - b * c) * pgl5Det (pgl5Lift w) (pgl5Lift x) *
        (lam y * lam z * (a * d - b * c) * pgl5Det (pgl5Lift y) (pgl5Lift z))) *
      (lam w * lam z * (a * d - b * c) * pgl5Det (pgl5Lift w) (pgl5Lift z) *
        (lam y * lam x * (a * d - b * c) * pgl5Det (pgl5Lift y) (pgl5Lift x))) ^ 3 =
      k ^ 4 * (A * B ^ 3) := by
    dsimp [k, A, B]
    ring
  rw [hpoly, zmod5_pow_four_eq_one hnz_k, one_mul]

/-- **Sharpness of `+ 3` vs `+ 2` (`PGL₂(5)` on `ℙ¹(𝔽₅)`, degree `6`)**: there exists a primitive
(in fact `2`-transitive) permutation group `G` on `Option (ZMod 5)` containing a composite
`4`-cycle `γ` satisfying `γ.support.card + 2 = Fintype.card (Option (ZMod 5))`, yet
`¬ alternatingGroup (Option (ZMod 5)) ≤ G`. -/
theorem exists_isPreprimitive_isCycle_add_two_not_alternatingGroup_le :
    ∃ (G : Subgroup (Perm (Option (ZMod 5)))) (γ : Perm (Option (ZMod 5))),
      MulAction.IsPreprimitive G (Option (ZMod 5)) ∧
      γ ∈ G ∧ γ.IsCycle ∧ γ.support.card = 4 ∧
      γ.support.card + 2 = Fintype.card (Option (ZMod 5)) ∧
      ¬ alternatingGroup (Option (ZMod 5)) ≤ G := by
  let G : Subgroup (Perm (Option (ZMod 5))) :=
    { carrier := {σ | ∀ w x y z, pgl5CrossRatio (σ w) (σ x) (σ y) (σ z) =
        pgl5CrossRatio w x y z}
      mul_mem' := fun {σ τ} hσ hτ w x y z ↦ by
        simp only [Perm.mul_apply, hσ (τ w) (τ x) (τ y) (τ z), hτ w x y z]
      one_mem' := fun _ _ _ _ ↦ rfl
      inv_mem' := fun {σ} hσ w x y z ↦ by
        have h := hσ (σ⁻¹ w) (σ⁻¹ x) (σ⁻¹ y) (σ⁻¹ z)
        simpa [Perm.inv_def] using h.symm }
  let transl (c : ZMod 5) : Perm (Option (ZMod 5)) := Equiv.optionCongr (Equiv.addRight c)
  have h10 : (1 : ZMod 5) ≠ 0 := by decide
  have htransl_mem : ∀ c : ZMod 5, transl c ∈ G := fun c ↦ by
    refine pgl5CrossRatio_mem_of_linear 1 c 0 1 (by simpa using h10) (fun _ ↦ 1) (fun _ ↦ h10) ?_
    rintro (_ | x) <;> simp [transl, pgl5Lift, add_comm]
  let mul2Equiv : ZMod 5 ≃ ZMod 5 :=
    { toFun := fun x ↦ 2 * x
      invFun := fun x ↦ 3 * x
      left_inv := fun x ↦ by
        change 3 * (2 * x) = x
        rw [← mul_assoc, show (3 * 2 : ZMod 5) = 1 by decide, one_mul]
      right_inv := fun x ↦ by
        change 2 * (3 * x) = x
        rw [← mul_assoc, show (2 * 3 : ZMod 5) = 1 by decide, one_mul] }
  let γ : Perm (Option (ZMod 5)) := Equiv.optionCongr mul2Equiv
  have hγ_mem : γ ∈ G := by
    let lamγ : Option (ZMod 5) → ZMod 5
      | none => 3
      | some _ => 1
    have hlamγ : ∀ p, lamγ p ≠ 0 := by
      rintro (_ | _)
      · exact by decide
      · exact h10
    refine pgl5CrossRatio_mem_of_linear 2 0 0 1 (by decide) lamγ hlamγ ?_
    rintro (_ | x)
    · decide
    · simp [γ, mul2Equiv, pgl5Lift, lamγ]
  let ι : Perm (Option (ZMod 5)) := pgl5InvFun_involutive.toPerm
  have hι_mem : ι ∈ G := by
    have hlam : ∀ p, pgl5InvLam p ≠ 0 := by
      rintro (_ | x)
      · decide
      · fin_cases x <;> decide
    refine pgl5CrossRatio_mem_of_linear 0 (-1) 1 0 (by decide) pgl5InvLam hlam ?_
    rintro (_ | x)
    · decide
    · fin_cases x <;> decide
  have hto_none_zero : ∀ a b : Option (ZMod 5), a ≠ b →
      ∃ g : G, g • a = none ∧ g • b = some (0 : ZMod 5) := by
    intro a b hab
    have hnone_to_zero : ∀ y : ZMod 5, ∃ g : G, g • (none : Option (ZMod 5)) = none ∧
        g • some y = some (0 : ZMod 5) := fun y ↦
      ⟨⟨transl (-y), htransl_mem (-y)⟩, rfl, by simp [transl]⟩
    rcases a with _ | xa
    · rcases b with _ | yb
      · exact False.elim (hab rfl)
      · exact hnone_to_zero yb
    · let σ₁ : Perm (Option (ZMod 5)) := ι * transl (-xa)
      have hσ₁ : σ₁ ∈ G := mul_mem hι_mem (htransl_mem (-xa))
      have hσ₁_a : σ₁ (some xa) = none := by
        simp [σ₁, transl, ι, pgl5InvFun]
      have hσ₁_b_ne : σ₁ b ≠ none := fun h ↦ hab (σ₁.injective (hσ₁_a.trans h.symm))
      obtain ⟨yb, hyb⟩ := Option.ne_none_iff_exists'.mp hσ₁_b_ne
      obtain ⟨g₂, hg₂n, hg₂b⟩ := hnone_to_zero yb
      refine ⟨g₂ * ⟨σ₁, hσ₁⟩, ?_, ?_⟩
      · change (g₂ : Perm (Option (ZMod 5))) (σ₁ (some xa)) = none
        rw [hσ₁_a]; exact hg₂n
      · change (g₂ : Perm (Option (ZMod 5))) (σ₁ b) = some 0
        rw [hyb]; exact hg₂b
  have h2trans : MulAction.IsMultiplyPretransitive G (Option (ZMod 5)) 2 := by
    rw [MulAction.is_two_pretransitive_iff]
    intro a b c d hab hcd
    obtain ⟨g₁, h1a, h1b⟩ := hto_none_zero a b hab
    obtain ⟨g₂, h2c, h2d⟩ := hto_none_zero c d hcd
    refine ⟨g₂⁻¹ * g₁, ?_, ?_⟩
    · rw [mul_smul, h1a, ← h2c, inv_smul_smul]
    · rw [mul_smul, h1b, ← h2d, inv_smul_smul]
  have hprim : MulAction.IsPreprimitive G (Option (ZMod 5)) :=
    MulAction.isPreprimitive_of_is_two_pretransitive h2trans
  have hγ_cyc : γ.IsCycle := by
    refine ⟨some 1, by decide, fun y hy ↦ ?_⟩
    · rcases y with _ | y
      · simp [γ] at hy
      · fin_cases y
        · exact False.elim (hy (by decide))
        · exact ⟨0, rfl⟩
        · exact ⟨1, by decide⟩
        · exact ⟨3, by decide⟩
        · exact ⟨2, by decide⟩
  have hγ_supp : γ.support.card = 4 := by decide
  have hcard6 : γ.support.card + 2 = Fintype.card (Option (ZMod 5)) := by
    rw [hγ_supp]; decide
  have hnot_alt : ¬ alternatingGroup (Option (ZMod 5)) ≤ G := by
    intro hle
    let τ : Perm (Option (ZMod 5)) :=
      Equiv.swap (some 0) (some 2) * Equiv.swap (some 0) (some 1)
    have hτA : τ ∈ alternatingGroup (Option (ZMod 5)) := by
      rw [mem_alternatingGroup, map_mul, sign_swap (by decide), sign_swap (by decide)]
      norm_num
    have hcr := hle hτA none (some 0) (some 1) (some 3)
    have hτ_eval :
        τ none = none ∧ τ (some 0) = some 1 ∧ τ (some 1) = some 2 ∧ τ (some 3) = some 3 := by
      refine ⟨by decide, by decide, by decide, by decide⟩
    rw [hτ_eval.1, hτ_eval.2.1, hτ_eval.2.2.1, hτ_eval.2.2.2] at hcr
    exact absurd hcr (by decide)
  exact ⟨G, γ, hprim, hγ_mem, hγ_cyc, hγ_supp, hcard6, hnot_alt⟩

/-- **Sharpness of primitivity (`Fin 6`)**: there exists a transitive, imprimitive subgroup
`G ≤ Perm (Fin 6)` containing a `2`-cycle `γ` with `γ.support.card + 3 ≤ Fintype.card (Fin 6)`,
yet `¬ alternatingGroup (Fin 6) ≤ G`. -/
theorem exists_isPretransitive_isCycle_add_three_not_alternatingGroup_le :
    ∃ (G : Subgroup (Perm (Fin 6))) (γ : Perm (Fin 6)),
      MulAction.IsPretransitive G (Fin 6) ∧
      ¬ MulAction.IsPreprimitive G (Fin 6) ∧
      γ ∈ G ∧ γ.IsCycle ∧
      γ.support.card + 3 ≤ Fintype.card (Fin 6) ∧
      ¬ alternatingGroup (Fin 6) ≤ G := by
  let blk (i : Fin 6) : ℕ := i.1 / 2
  let G : Subgroup (Perm (Fin 6)) :=
    { carrier := {σ | ∀ i j : Fin 6, blk (σ i) = blk (σ j) ↔ blk i = blk j}
      mul_mem' := fun {σ τ} hσ hτ i j ↦ (hσ (τ i) (τ j)).trans (hτ i j)
      one_mem' := fun _ _ ↦ Iff.rfl
      inv_mem' := fun {σ} hσ i j ↦ by
        have h := (hσ (σ⁻¹ i) (σ⁻¹ j)).symm
        simpa [Perm.inv_def] using h }
  let γ : Perm (Fin 6) := Equiv.swap 0 1
  have hγ_mem : γ ∈ G := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  let s2 : Perm (Fin 6) := Equiv.addRight 2
  have hs2_mem : s2 ∈ G := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have htrans : MulAction.IsPretransitive G (Fin 6) := by
    have hreach : ∀ y : Fin 6, ∃ g : G, g • (0 : Fin 6) = y := by
      intro y
      fin_cases y
      · exact ⟨1, rfl⟩
      · exact ⟨⟨γ, hγ_mem⟩, by change γ 0 = 1; decide⟩
      · exact ⟨⟨s2, hs2_mem⟩, by change s2 0 = 2; decide⟩
      · exact ⟨⟨s2 * γ, mul_mem hs2_mem hγ_mem⟩, by change (s2 * γ) 0 = 3; decide⟩
      · exact ⟨⟨s2 ^ 2, pow_mem hs2_mem 2⟩, by change (s2 ^ 2) 0 = 4; decide⟩
      · exact ⟨⟨s2 ^ 2 * γ, mul_mem (pow_mem hs2_mem 2) hγ_mem⟩,
          by change (s2 ^ 2 * γ) 0 = 5; decide⟩
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨gx, hgx⟩ := hreach x
    obtain ⟨gy, hgy⟩ := hreach y
    exact ⟨gy * gx⁻¹, by simp [mul_smul, ← hgx, hgy]⟩
  have himp : ¬ MulAction.IsPreprimitive G (Fin 6) := by
    intro hprim
    let B : _root_.Set (Fin 6) := {0, 1}
    have hmemB : ∀ z : Fin 6, z ∈ B ↔ blk z = 0 := by
      intro z; fin_cases z <;> decide
    have hB_blk : MulAction.IsBlock G B := by
      rw [MulAction.isBlock_iff_smul_eq_of_mem]
      rintro ⟨σ, hσ⟩ a ha hσa
      ext x
      rw [_root_.Set.mem_smul_set_iff_inv_smul_mem, hmemB, hmemB]
      change blk (σ⁻¹ x) = 0 ↔ blk x = 0
      have ha0 : blk a = 0 := (hmemB a).mp ha
      have hσa0 : blk (σ a) = 0 := (hmemB (σ a)).mp hσa
      constructor
      · intro hinv0
        have hEq : blk (σ (σ⁻¹ x)) = blk (σ a) := (hσ (σ⁻¹ x) a).mpr (hinv0.trans ha0.symm)
        simpa [Perm.inv_def, hσa0] using hEq
      · intro hx0
        have hEq : blk (σ (σ⁻¹ x)) = blk (σ a) := by
          simp [Perm.inv_def, hx0, hσa0]
        exact ((hσ (σ⁻¹ x) a).mp hEq).trans ha0
    rcases hprim.isTrivialBlock_of_isBlock hB_blk with hsub | huniv
    · have h01 : (0 : Fin 6) = 1 := hsub (by simp [B]) (by simp [B])
      exact absurd h01 (by decide)
    · have h2 : (2 : Fin 6) ∈ B := huniv ▸ _root_.Set.mem_univ 2
      simp [B] at h2
  have hγ_cyc : γ.IsCycle := isCycle_swap (by decide : (0 : Fin 6) ≠ 1)
  have hγ_card : γ.support.card + 3 ≤ Fintype.card (Fin 6) := by decide
  have hnot_alt : ¬ alternatingGroup (Fin 6) ≤ G := by
    intro hle
    let τ : Perm (Fin 6) := Equiv.swap 0 2 * Equiv.swap 0 1
    have hτA : τ ∈ alternatingGroup (Fin 6) := by
      rw [mem_alternatingGroup, map_mul, sign_swap (by decide), sign_swap (by decide)]
      norm_num
    have h01 := hle hτA 0 1
    exact absurd h01 (by decide)
  exact ⟨G, γ, htrans, himp, hγ_mem, hγ_cyc, hγ_card, hnot_alt⟩

end StandardAxioms

section JonesMegatheorem

/-- **Jones's primitive-cycle theorem** (G. A. Jones, *Primitive permutation groups containing a
cycle*, Bull. Aust. Math. Soc. 89(1), 2014, Cor. 1.3): every finite primitive permutation group
`G ≤ Perm α` containing a nontrivial cycle `γ` with `γ.support.card + 3 ≤ Fintype.card α` contains
`alternatingGroup α`. -/
megatheorem alternatingGroup_le_of_isPreprimitive_of_isCycle_mem
    {α : Type u} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)}
    (hG : MulAction.IsPreprimitive G α) {γ : Perm α} (hγ : γ ∈ G)
    (hcyc : γ.IsCycle) (hlen : γ.support.card + 3 ≤ Fintype.card α) :
    alternatingGroup α ≤ G

/-- `Nat.card` variant of
`PaperLib.Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem`. -/
@[megatheorem_corollary]
theorem alternatingGroup_le_of_isPreprimitive_of_isCycle_mem_of_natCard
    {α : Type u} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)}
    (hG : MulAction.IsPreprimitive G α) {γ : Perm α} (hγ : γ ∈ G)
    (hcyc : γ.IsCycle) (hlen : γ.support.card + 3 ≤ Nat.card α) :
    alternatingGroup α ≤ G :=
  alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hG hγ hcyc
    (by rwa [← Nat.card_eq_fintype_card])

/-- Fixed-point form of Jones's primitive-cycle theorem: any finite primitive permutation group
`G ≤ Perm α` containing a nontrivial cycle with at least `3` fixed points contains
`alternatingGroup α`. -/
@[megatheorem_corollary]
theorem alternatingGroup_le_of_isPreprimitive_of_isCycle_of_three_le_fixedPoints
    {α : Type u} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)}
    (hG : MulAction.IsPreprimitive G α) {γ : Perm α} (hγ : γ ∈ G)
    (hcyc : γ.IsCycle) (hfix : 3 ≤ (_root_.Function.fixedPoints γ).ncard) :
    alternatingGroup α ≤ G := by
  have hfix_eq : _root_.Function.fixedPoints γ = ((γ.supportᶜ : Finset α) : _root_.Set α) := by
    ext x
    simp [Function.IsFixedPt]
  have hcard_fix : (_root_.Function.fixedPoints γ).ncard = Fintype.card α - γ.support.card := by
    rw [hfix_eq, Set.ncard_coe_finset, Finset.card_compl]
  have hsupp_le : γ.support.card ≤ Fintype.card α := γ.support.card_le_univ
  exact alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hG hγ hcyc (by omega)

/-- Any finite primitive permutation group containing a nontrivial cycle of even length with at
least `3` fixed points equals the full symmetric group. -/
@[megatheorem_corollary]
theorem eq_top_of_isPreprimitive_of_isCycle_mem_of_even_support
    {α : Type u} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)}
    (hG : MulAction.IsPreprimitive G α) {γ : Perm α} (hγ : γ ∈ G)
    (hcyc : γ.IsCycle) (heven : Even γ.support.card)
    (hlen : γ.support.card + 3 ≤ Fintype.card α) :
    G = ⊤ := by
  have halt : alternatingGroup α ≤ G :=
    alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hG hγ hcyc hlen
  have hsign : γ.sign = -1 := by
    rw [hcyc.sign, heven.neg_one_pow]
  refine eq_top_iff.mpr fun σ _ ↦ ?_
  by_cases hσ : σ.sign = 1
  · exact halt (mem_alternatingGroup.mpr hσ)
  · have hσ_neg : σ.sign = -1 := (Int.units_eq_one_or σ.sign).resolve_left hσ
    have hprod_sign : (σ * γ⁻¹).sign = 1 := by
      simp [hσ_neg, hsign]
    have hmem_alt : σ * γ⁻¹ ∈ G := halt (mem_alternatingGroup.mpr hprod_sign)
    simpa using mul_mem hmem_alt hγ

/-- Any finite primitive permutation group `G ≤ Perm α` containing a nontrivial cycle `γ` with
`γ.support.card + 3 ≤ Fintype.card α` acts `(Fintype.card α - 2)`-pretransitively on `α`. -/
@[megatheorem_corollary]
theorem isMultiplyPretransitive_of_isPreprimitive_of_isCycle_mem
    {α : Type u} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)}
    (hG : MulAction.IsPreprimitive G α) {γ : Perm α} (hγ : γ ∈ G)
    (hcyc : γ.IsCycle) (hlen : γ.support.card + 3 ≤ Fintype.card α) :
    MulAction.IsMultiplyPretransitive G α (Fintype.card α - 2) := by
  have halt : alternatingGroup α ≤ G :=
    alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hG hγ hcyc hlen
  have halt_mt :
      MulAction.IsMultiplyPretransitive (alternatingGroup α) α (Fintype.card α - 2) := by
    have h2 : 2 ≤ γ.support.card := hcyc.two_le_card_support
    exact isMultiplyPretransitive_alternatingGroup (by omega)
  rw [MulAction.isMultiplyPretransitive_iff] at halt_mt ⊢
  intro u v
  obtain ⟨⟨σ, hσ⟩, hgu⟩ := halt_mt u v
  exact ⟨⟨σ, halt hσ⟩, hgu⟩

end JonesMegatheorem

end PaperLib.Equiv.Perm
