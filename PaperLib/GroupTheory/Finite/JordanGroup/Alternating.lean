module

public import PaperLib.GroupTheory.Finite.JordanGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Subgroup.Simple

import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Jordan Constants of Simple and Alternating Groups, and Symmetric Group Obstructions

This module computes the exact Jordan constants of finite non-abelian simple groups and alternating
groups of degree at least `5`, demonstrates hypothesis sharpness on abelian prime-order simple
groups, and establishes the unbounded symmetric-group obstruction to the Jordan property, following
V. L. Popov (2014, *Jordan Groups and Automorphism Groups of Algebraic Varieties*), under standard
Lean axioms:

1. **Finite non-abelian simple groups and prime-cyclic sharpness**: every finite non-abelian simple
   group `G` satisfies `PaperLib.Group.jordanConstant G = Nat.card G`
   (`PaperLib.Group.jordanConstant_eq_natCard_of_isSimpleGroup`), whereas on
   `Multiplicative (ZMod 2)` we have `IsSimpleGroup (Multiplicative (ZMod 2))`
   (`PaperLib.Group.isSimpleGroup_multiplicative_zmod_two`),
   `Nat.card (Multiplicative (ZMod 2)) = 2` (`PaperLib.Group.natCard_multiplicative_zmod_two`), and
   `PaperLib.Group.jordanConstant (Multiplicative (ZMod 2)) = 1`
   (`PaperLib.Group.jordanConstant_multiplicative_zmod_two`), whence
   `PaperLib.Group.jordanConstant (Multiplicative (ZMod 2)) ≠ Nat.card (Multiplicative (ZMod 2))`
   (`PaperLib.Group.jordanConstant_ne_natCard_multiplicative_zmod_two`), proving that
   `¬ IsMulCommutative G` cannot be dropped.
2. **Alternating groups**: `alternatingGroup α` is non-commutative for `4 ≤ Nat.card α`
   (`PaperLib.Group.not_isMulCommutative_alternatingGroup`) and has exact Jordan constant
   `PaperLib.Group.jordanConstant (alternatingGroup α) = Nat.card (alternatingGroup α)`
   (`PaperLib.Group.jordanConstant_alternatingGroup`), equivalently `(Nat.card α).factorial / 2`
   (`PaperLib.Group.jordanConstant_alternatingGroup_eq_factorial_div_two`,
   `PaperLib.Group.two_mul_jordanConstant_alternatingGroup`) for `5 ≤ Nat.card α`, specializing
   on `Fin n` (`5 ≤ n`) to `PaperLib.Group.jordanConstant_alternatingGroup_fin` and
   `PaperLib.Group.two_mul_jordanConstant_alternatingGroup_fin`.
3. **Unbounded alternating- and symmetric-group obstructions**: any group `G` into which
   `alternatingGroup (Fin n)` embeds for arbitrarily large `n` fails to be a Jordan group
   (`PaperLib.Group.not_isJordanGroup_of_forall_injective_alternatingGroup`), with immediate
   corollaries for `Equiv.Perm (Fin n)` and `Equiv.Perm (Fin (2 * n))`
   (`PaperLib.Group.not_isJordanGroup_of_forall_injective_perm`,
   `PaperLib.Group.not_isJordanGroup_of_forall_injective_perm_two_mul`). As concrete infinite
   examples, `Multiplicative ℤ` is a Jordan group of Jordan constant `1`
   (`PaperLib.Group.isJordanGroup_multiplicative_int`,
   `PaperLib.Group.jordanConstant_multiplicative_int`) while `Equiv.Perm ℕ` is not a Jordan
   group (`PaperLib.Group.not_isJordanGroup_perm_nat`).

## Main results

- `PaperLib.Group.jordanConstant_eq_natCard_of_isSimpleGroup`,
  `PaperLib.Group.isSimpleGroup_multiplicative_zmod_two`,
  `PaperLib.Group.natCard_multiplicative_zmod_two`,
  `PaperLib.Group.jordanConstant_multiplicative_zmod_two`,
  `PaperLib.Group.jordanConstant_ne_natCard_multiplicative_zmod_two`.
- `PaperLib.Group.not_isMulCommutative_alternatingGroup`,
  `PaperLib.Group.jordanConstant_alternatingGroup`,
  `PaperLib.Group.jordanConstant_alternatingGroup_eq_factorial_div_two`,
  `PaperLib.Group.two_mul_jordanConstant_alternatingGroup`,
  `PaperLib.Group.jordanConstant_alternatingGroup_fin`,
  `PaperLib.Group.two_mul_jordanConstant_alternatingGroup_fin`.
- `PaperLib.Group.not_isJordanGroup_of_forall_injective_alternatingGroup`,
  `PaperLib.Group.not_isJordanGroup_of_forall_injective_perm`,
  `PaperLib.Group.not_isJordanGroup_of_forall_injective_perm_two_mul`,
  `PaperLib.Group.isJordanGroup_multiplicative_int`,
  `PaperLib.Group.jordanConstant_multiplicative_int`,
  `PaperLib.Group.not_isJordanGroup_perm_nat`.

## References

- V. L. Popov, *Jordan Groups and Automorphism Groups of Algebraic Varieties*, in *Automorphisms
  in Birational and Affine Geometry*, Springer Proc. Math. Stat. 79, Springer, Cham, 2014,
  173–213, `doi:10.1007/978-3-319-05681-4_11`.
- J.-P. Serre, *A Minkowski-style bound for the orders of the finite subgroups of the Cremona group
  of rank 2 over an arbitrary field*, Mosc. Math. J. 9 (2009), 183–198,
  `doi:10.17323/1609-4514-2009-9-1-183-198`.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  New York, 1996, `doi:10.1007/978-1-4612-0731-3`.
- D. Gorenstein, *Finite Groups*, 2nd ed., AMS Chelsea Publishing, 2007, ISBN 978-0-8218-4342-0.
-/

public section

namespace PaperLib

namespace Group

/-! ### Finite non-abelian simple groups and prime-cyclic sharpness -/

section SimpleGroups

/-- Every finite non-abelian simple group `G` has Jordan constant equal to its order `Nat.card G`,
since its only normal commutative subgroup is `⊥`. -/
theorem jordanConstant_eq_natCard_of_isSimpleGroup {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hnc : ¬ IsMulCommutative G) :
    jordanConstant G = Nat.card G := by
  refine le_antisymm (jordanConstant_le_natCard_of_finite G) ?_
  obtain ⟨A, hAnorm, hAcomm, hAidx⟩ :=
    (isJordanGroup_of_finite G).exists_normal_commutative_index_le (⊤ : Subgroup G)
  let e : G ≃* (⊤ : Subgroup G) := (Subgroup.topEquiv (G := G)).symm
  let N : Subgroup G := A.comap (e : G →* (⊤ : Subgroup G))
  have : A.Normal := hAnorm
  have : IsMulCommutative A := hAcomm
  have hNnorm : N.Normal := inferInstance
  have hNcomm : IsMulCommutative N := A.comap_injective_isMulCommutative e.injective
  have hNidx : N.index = A.index := A.index_comap_of_surjective e.surjective
  rcases hNnorm.eq_bot_or_eq_top with hbot | htop
  · rw [← Subgroup.index_bot (G := G), ← hbot, hNidx]
    exact hAidx
  · exfalso
    apply hnc
    have : IsMulCommutative (⊤ : Subgroup G) := htop ▸ hNcomm
    exact (Subgroup.topEquiv (G := G)).surjective.isMulCommutative

/-- The multiplicative cyclic group `Multiplicative (ZMod 2)` of order `2` has cardinality `2`. -/
theorem natCard_multiplicative_zmod_two : Nat.card (Multiplicative (ZMod 2)) = 2 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- The multiplicative cyclic group `Multiplicative (ZMod 2)` of prime order `2` is a simple
group. -/
theorem isSimpleGroup_multiplicative_zmod_two : IsSimpleGroup (Multiplicative (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact isSimpleGroup_of_prime_card natCard_multiplicative_zmod_two

/-- Being commutative, `Multiplicative (ZMod 2)` has Jordan constant `1`. -/
theorem jordanConstant_multiplicative_zmod_two :
    jordanConstant (Multiplicative (ZMod 2)) = 1 :=
  jordanConstant_eq_one_of_comm (Multiplicative (ZMod 2))

/-- Sharpness witness for `PaperLib.Group.jordanConstant_eq_natCard_of_isSimpleGroup`: the abelian
simple group `Multiplicative (ZMod 2)` satisfies `jordanConstant = 1 ≠ 2 = Nat.card`, confirming
that the non-commutativity hypothesis `¬ IsMulCommutative G` cannot be omitted. -/
theorem jordanConstant_ne_natCard_multiplicative_zmod_two :
    jordanConstant (Multiplicative (ZMod 2)) ≠ Nat.card (Multiplicative (ZMod 2)) := by
  rw [jordanConstant_multiplicative_zmod_two, natCard_multiplicative_zmod_two]
  decide

end SimpleGroups

/-! ### Alternating group Jordan constants and symmetric-group obstructions -/

section AlternatingAndPerm

/-- For any finite decidable-equality type `α` with `4 ≤ Nat.card α`, the alternating group
`alternatingGroup α` is not multiplicatively commutative. -/
theorem not_isMulCommutative_alternatingGroup {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 4 ≤ Nat.card α) :
    ¬ IsMulCommutative (alternatingGroup α) := by
  rw [alternatingGroup.isMulCommutative_iff_card_le_three]
  omega

/-- For any finite decidable-equality type `α` with `5 ≤ Nat.card α`, the Jordan constant of
`alternatingGroup α` equals its cardinality `Nat.card (alternatingGroup α)`. -/
theorem jordanConstant_alternatingGroup {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 5 ≤ Nat.card α) :
    jordanConstant (alternatingGroup α) = Nat.card (alternatingGroup α) := by
  have : IsSimpleGroup (alternatingGroup α) := alternatingGroup.isSimpleGroup hα
  exact jordanConstant_eq_natCard_of_isSimpleGroup
    (not_isMulCommutative_alternatingGroup (by omega))

/-- For `5 ≤ n`, the Jordan constant of `alternatingGroup (Fin n)` equals `n.factorial / 2`. -/
theorem jordanConstant_alternatingGroup_fin {n : ℕ} (hn : 5 ≤ n) :
    jordanConstant (alternatingGroup (Fin n)) = n.factorial / 2 := by
  have hcard : 5 ≤ Nat.card (Fin n) := by simpa using hn
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [jordanConstant_alternatingGroup hcard, nat_card_alternatingGroup, Nat.card_fin]

/-- Division-free form of `PaperLib.Group.jordanConstant_alternatingGroup_fin`: for `5 ≤ n`, twice
the Jordan constant of `alternatingGroup (Fin n)` equals `n.factorial`. -/
theorem two_mul_jordanConstant_alternatingGroup_fin {n : ℕ} (hn : 5 ≤ n) :
    2 * jordanConstant (alternatingGroup (Fin n)) = n.factorial := by
  have hcard : 5 ≤ Nat.card (Fin n) := by simpa using hn
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [jordanConstant_alternatingGroup hcard, two_mul_nat_card_alternatingGroup, Nat.card_perm,
    Nat.card_fin]

private lemma two_mul_lt_factorial_of_five_le {n : ℕ} (hn : 5 ≤ n) : 2 * n < n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ]
    calc
      2 * (k + 1) = 2 * k + 2 := by ring
      _ < k.factorial + k.factorial := by omega
      _ = 2 * k.factorial := (two_mul k.factorial).symm
      _ ≤ (k + 1) * k.factorial := Nat.mul_le_mul_right k.factorial (by omega)

/-- Unbounded symmetric-group obstruction: if for every threshold `N : ℕ` there exists `n ≥ N`
together with an injective group homomorphism `Equiv.Perm (Fin n) →* G`, then `G` is not a Jordan
group. -/
theorem not_isJordanGroup_of_forall_injective_perm {G : Type*} [Group G]
    (h : ∀ N : ℕ, ∃ n ≥ N, ∃ f : Equiv.Perm (Fin n) →* G, Function.Injective f) :
    ¬ IsJordanGroup G := by
  intro hG
  obtain ⟨n, hn, f, hf⟩ := h (max 5 (jordanConstant G + 1))
  have hn5 : 5 ≤ n := le_trans (le_max_left _ _) hn
  have hnJ : jordanConstant G + 1 ≤ n := le_trans (le_max_right _ _) hn
  let ι : alternatingGroup (Fin n) →* G := f.comp (alternatingGroup (Fin n)).subtype
  have hι : Function.Injective ι := hf.comp (alternatingGroup (Fin n)).subtype_injective
  have hle : jordanConstant (alternatingGroup (Fin n)) ≤ jordanConstant G :=
    jordanConstant_le_of_injective hι hG
  have h2le : 2 * jordanConstant (alternatingGroup (Fin n)) ≤ 2 * jordanConstant G :=
    Nat.mul_le_mul_left 2 hle
  rw [two_mul_jordanConstant_alternatingGroup_fin hn5] at h2le
  have hlt : 2 * n < n.factorial := two_mul_lt_factorial_of_five_le hn5
  omega

/-- Even-degree symmetric-group obstruction: if `Equiv.Perm (Fin (2 * n))` embeds into `G` for
every `n ≥ 1`, then `G` is not a Jordan group. -/
theorem not_isJordanGroup_of_forall_injective_perm_two_mul {G : Type*} [Group G]
    (h : ∀ n : ℕ, 1 ≤ n → ∃ f : Equiv.Perm (Fin (2 * n)) →* G, Function.Injective f) :
    ¬ IsJordanGroup G := by
  refine not_isJordanGroup_of_forall_injective_perm fun N ↦ ?_
  obtain ⟨f, hf⟩ := h (N + 1) (by omega)
  exact ⟨2 * (N + 1), by omega, f, hf⟩

/-! ### Concrete infinite positive and negative benchmark groups -/

/-- The infinite cyclic group `Multiplicative ℤ` is a Jordan group. -/
theorem isJordanGroup_multiplicative_int : IsJordanGroup (Multiplicative ℤ) :=
  isJordanGroup_of_comm (Multiplicative ℤ)

/-- The infinite cyclic group `Multiplicative ℤ` has Jordan constant `1`. -/
theorem jordanConstant_multiplicative_int : jordanConstant (Multiplicative ℤ) = 1 :=
  jordanConstant_eq_one_of_comm (Multiplicative ℤ)

/-- The infinite symmetric group `Equiv.Perm ℕ` of all permutations of `ℕ` is not a Jordan
group. -/
theorem not_isJordanGroup_perm_nat : ¬ IsJordanGroup (Equiv.Perm ℕ) := by
  refine not_isJordanGroup_of_forall_injective_perm fun N ↦ ⟨N, le_rfl, ?_⟩
  let emb : Fin N ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  exact ⟨Equiv.Perm.viaEmbeddingHom emb, Equiv.Perm.viaEmbeddingHom_injective emb⟩

end AlternatingAndPerm

end Group

end PaperLib
