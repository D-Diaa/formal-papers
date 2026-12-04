module

public import PaperLib.Algebra.Hyperstructure.NAry.Operation
public import Mathlib.Algebra.Group.Defs

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Canonical $m$-ary Hypergroups and Krasner $(m, n)$-Hyperrings

This module defines canonical $m$-ary hypergroups (Leoreanu-Fotea) and unital / commutative
Krasner $(m, n)$-hyperrings (Mirvakili--Davvaz) inside `namespace NAryHyperstructure`, together
with their smart constructors, basic sign and negation calculus, and sharpness witnesses:

1. `NAryHyperstructure.HasNAryHyperAdd`, `NAryHyperstructure.HasNAryMul`: notation-free carrier
   typeclasses for $m$-ary hyperaddition and $n$-ary multiplication.
2. `NAryHyperstructure.CanonicalNAryHypergroup`: canonical $m$-ary hypergroup (`2 ≤ m`), smart
   constructor `mkOfAxioms` deriving reproductivity automatically, uniqueness of zero in the
   binary slice and for `m = 2`, involutive negation, negation distributivity `haddN_neg_eq`, and
   sharpness witness `exists_isScalarId_ne_zero_three` showing non-uniqueness of scalar identities
   in arity `m = 3`.
3. `NAryHyperstructure.KrasnerNAryHyperring` and `NAryHyperstructure.CommKrasnerNAryHyperring`:
   unital and commutative Krasner $(m, n)$-hyperrings (`2 ≤ m, n`), slotwise sign law
   `mulN_neg_slot`, smart constructor `mkOfZeroSlot`, and permutation laws.

## Main declarations
- `NAryHyperstructure.HasNAryHyperAdd`, `NAryHyperstructure.HasNAryMul`: $m$-ary hyperaddition and
  $n$-ary multiplication typeclasses.
- `NAryHyperstructure.CanonicalNAryHypergroup`,
  `NAryHyperstructure.CanonicalNAryHypergroup.mkOfAxioms`,
  `NAryHyperstructure.CanonicalNAryHypergroup.haddN_neg_eq`,
  `NAryHyperstructure.CanonicalNAryHypergroup.exists_isScalarId_ne_zero_three`: canonical $m$-ary
  hypergroups and their calculus.
- `NAryHyperstructure.KrasnerNAryHyperring`,
  `NAryHyperstructure.KrasnerNAryHyperring.mulN_neg_slot`,
  `NAryHyperstructure.CommKrasnerNAryHyperring`,
  `NAryHyperstructure.CommKrasnerNAryHyperring.mkOfZeroSlot`: Krasner $(m, n)$-hyperrings.
-/

public section

namespace NAryHyperstructure

/-- Typeclass equipping a carrier `H` with a set-valued `m`-ary hyperaddition
`haddN : (Fin m → H) → Set H`. -/
class HasNAryHyperAdd (H : Type*) (m : ℕ) where
  /-- The `m`-ary hyperaddition on `H`. -/
  haddN : (Fin m → H) → Set H

/-- Typeclass equipping a carrier `R` with a single-valued `n`-ary multiplication
`mulN : (Fin n → R) → R`. -/
class HasNAryMul (R : Type*) (n : ℕ) where
  /-- The `n`-ary multiplication on `R`. -/
  mulN : (Fin n → R) → R

/-- A canonical `m`-ary hypergroup (Leoreanu-Fotea, Mirvakili--Davvaz): a carrier `H` with `m`-ary
hyperaddition (`m ≥ 2`), scalar zero `0`, and unary negation `-` satisfying totality, associativity,
commutativity, reproductivity, scalar identity `haddN (x, 0, …, 0) = {x}`, unique additive
inverses relative to `0`, and reversibility. -/
class CanonicalNAryHypergroup (H : Type*) (m : ℕ) extends HasNAryHyperAdd H m, Zero H, Neg H where
  /-- Arity bound `2 ≤ m`. -/
  two_le : 2 ≤ m
  /-- Every `m`-ary hypersum is nonempty. -/
  haddN_nonempty : NAryHyperop.IsTotal (haddN : (Fin m → H) → Set H)
  /-- Associativity of `m`-ary hyperaddition. -/
  haddN_assoc : NAryHyperop.IsAssoc (haddN : (Fin m → H) → Set H)
  /-- Commutativity (permutation invariance) of `m`-ary hyperaddition. -/
  haddN_comm : NAryHyperop.IsComm (haddN : (Fin m → H) → Set H)
  /-- Reproductivity of `m`-ary hyperaddition in every slot. -/
  haddN_reproductive : NAryHyperop.IsReproductive (haddN : (Fin m → H) → Set H)
  /-- Scalar zero identity `haddN (x, 0, …, 0) = {x}`. -/
  haddN_zero : ∀ x : H, haddN (NAryTuple.single two_le x 0) = {x}
  /-- Existence of additive inverse: `0 ∈ haddN (x, -x, 0, …, 0)`. -/
  zero_mem_haddN_neg : ∀ x : H, (0 : H) ∈ haddN (NAryTuple.pair two_le x (-x) 0)
  /-- Uniqueness of additive inverse: `0 ∈ haddN (x, y, 0, …, 0) → y = -x`. -/
  eq_neg_of_zero_mem_haddN : ∀ {x y : H}, (0 : H) ∈ haddN (NAryTuple.pair two_le x y 0) → y = -x
  /-- Reversibility: `x ∈ haddN v` implies `v i ∈ haddN (update (fun j ↦ -(v j)) i x)`. -/
  reversible :
    ∀ {x : H} {v : Fin m → H} (i : Fin m),
      x ∈ haddN v → v i ∈ haddN (Function.update (fun j ↦ -(v j)) i x)

namespace CanonicalNAryHypergroup

/-- Smart constructor for `CanonicalNAryHypergroup` that derives `haddN_reproductive` automatically
from nonemptiness, commutativity, additive inverses, and reversibility. -/
@[expose, instance_reducible] def mkOfAxioms (H : Type*) (m : ℕ) [HasNAryHyperAdd H m] [Zero H]
    [Neg H]
    (two_le : 2 ≤ m)
    (haddN_nonempty : NAryHyperop.IsTotal (HasNAryHyperAdd.haddN (H := H) (m := m)))
    (haddN_assoc : NAryHyperop.IsAssoc (HasNAryHyperAdd.haddN (H := H) (m := m)))
    (haddN_comm : NAryHyperop.IsComm (HasNAryHyperAdd.haddN (H := H) (m := m)))
    (haddN_zero : ∀ x : H, HasNAryHyperAdd.haddN (NAryTuple.single two_le x 0) = {x})
    (zero_mem_haddN_neg :
      ∀ x : H, (0 : H) ∈ HasNAryHyperAdd.haddN (NAryTuple.pair two_le x (-x) 0))
    (eq_neg_of_zero_mem_haddN :
      ∀ {x y : H}, (0 : H) ∈ HasNAryHyperAdd.haddN (NAryTuple.pair two_le x y 0) → y = -x)
    (reversible :
      ∀ {x : H} {v : Fin m → H} (i : Fin m),
        x ∈ HasNAryHyperAdd.haddN v →
          v i ∈ HasNAryHyperAdd.haddN (Function.update (fun j ↦ -(v j)) i x)) :
    CanonicalNAryHypergroup H m where
  two_le := two_le
  haddN_nonempty := haddN_nonempty
  haddN_assoc := haddN_assoc
  haddN_comm := haddN_comm
  haddN_reproductive := by
    have hneg_neg : ∀ x : H, -(-x) = x := fun x ↦ by
      have h0 : (0 : H) ∈ HasNAryHyperAdd.haddN (NAryTuple.pair two_le (-x) x 0) := by
        rw [← NAryTuple.pair_swap two_le x (-x) 0, NAryHyperop.isComm_iff.mp haddN_comm]
        exact zero_mem_haddN_neg x
      exact (eq_neg_of_zero_mem_haddN h0).symm
    rw [NAryHyperop.isReproductive_iff]
    intro i a b
    let w : Fin m → H := Function.update (fun j ↦ -(a j)) i b
    obtain ⟨x, hx⟩ := NAryHyperop.isTotal_iff.mp haddN_nonempty w
    refine ⟨x, ?_⟩
    have hrev := reversible i hx
    have hwi : w i = b := by simp [w]
    have hw_upd : Function.update (fun j ↦ -(w j)) i x = Function.update a i x := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [w, hj, hneg_neg]
    rwa [hwi, hw_upd] at hrev
  haddN_zero := haddN_zero
  zero_mem_haddN_neg := zero_mem_haddN_neg
  eq_neg_of_zero_mem_haddN := eq_neg_of_zero_mem_haddN
  reversible := reversible

section Basic
variable {H : Type*} {m : ℕ} [CanonicalNAryHypergroup H m]

/-- Scalar zero identity holds on every slot `i : Fin m` of a canonical `m`-ary hypergroup. -/
theorem haddN_zero_slot :
    NAryHyperop.IsScalarId (HasNAryHyperAdd.haddN (H := H) (m := m)) 0 :=
  NAryHyperop.IsComm.isScalarId_of_zero_slot
    CanonicalNAryHypergroup.haddN_comm
    (by have := CanonicalNAryHypergroup.two_le (H := H) (m := m); omega)
    (fun x ↦ by
      rw [← NAryTuple.single_def (CanonicalNAryHypergroup.two_le (H := H) (m := m))]
      exact CanonicalNAryHypergroup.haddN_zero x)

/-- The additive inverse of `0` in a canonical `m`-ary hypergroup is `0`. -/
theorem neg_zero : -(0 : H) = 0 := by
  have hm := CanonicalNAryHypergroup.two_le (H := H) (m := m)
  have h0 : (0 : H) ∈ HasNAryHyperAdd.haddN (NAryTuple.pair hm (0 : H) 0 0) := by
    rw [NAryTuple.pair_eq_single, CanonicalNAryHypergroup.haddN_zero]
    exact Set.mem_singleton 0
  exact (CanonicalNAryHypergroup.eq_neg_of_zero_mem_haddN h0).symm

/-- Uniqueness of the additive zero element in the binary slice `haddN (x, e, 0, …, 0) = {x}`. -/
theorem eq_zero_of_haddN_zero {e : H}
    (he : ∀ x : H,
      HasNAryHyperAdd.haddN
        (NAryTuple.pair (CanonicalNAryHypergroup.two_le (H := H) (m := m)) x e 0) = {x}) :
    e = 0 := by
  have h0 : (0 : H) ∈ HasNAryHyperAdd.haddN
      (NAryTuple.pair (CanonicalNAryHypergroup.two_le (H := H) (m := m)) 0 e 0) := by
    rw [he 0]; exact Set.mem_singleton 0
  rw [CanonicalNAryHypergroup.eq_neg_of_zero_mem_haddN h0, neg_zero (H := H) (m := m)]

/-- In a binary canonical hypergroup (`m = 2`), the scalar identity `0` is unique among all
elements satisfying `NAryHyperop.IsScalarId haddN e`. -/
theorem eq_zero_of_isScalarId_two {H : Type*} [CanonicalNAryHypergroup H 2] {e : H}
    (he : NAryHyperop.IsScalarId (HasNAryHyperAdd.haddN (H := H) (m := 2)) e) : e = 0 := by
  have hm := CanonicalNAryHypergroup.two_le (H := H) (m := 2)
  have hpair : NAryTuple.pair hm (0 : H) e 0 = Function.update (fun _ ↦ e) ⟨0, by omega⟩ 0 := by
    funext i
    fin_cases i
    · rw [NAryTuple.pair_zero, Function.update_self]
    · have hne : (⟨1, by omega⟩ : Fin 2) ≠ ⟨0, by omega⟩ := by decide
      rw [NAryTuple.pair_one, Function.update_of_ne hne]
  have h0 : (0 : H) ∈ HasNAryHyperAdd.haddN (NAryTuple.pair hm (0 : H) e 0) := by
    rw [hpair, NAryHyperop.isScalarId_iff.mp he ⟨0, by omega⟩ 0]; exact Set.mem_singleton 0
  rw [CanonicalNAryHypergroup.eq_neg_of_zero_mem_haddN h0, neg_zero (H := H) (m := 2)]

/-- Negation in a canonical `m`-ary hypergroup is involutive: `-(-x) = x`. -/
theorem neg_neg (x : H) : -(-x) = x := by
  have hm := CanonicalNAryHypergroup.two_le (H := H) (m := m)
  have h0 : (0 : H) ∈ HasNAryHyperAdd.haddN (NAryTuple.pair hm (-x) x 0) := by
    rw [← NAryTuple.pair_swap hm x (-x) 0,
      NAryHyperop.isComm_iff.mp CanonicalNAryHypergroup.haddN_comm]
    exact CanonicalNAryHypergroup.zero_mem_haddN_neg x
  exact (CanonicalNAryHypergroup.eq_neg_of_zero_mem_haddN h0).symm

/-- Characterization of additive inverses: `0 ∈ haddN (x, y, 0, …, 0) ↔ y = -x`. -/
@[simp, grind =] theorem zero_mem_haddN_pair_iff {x y : H} :
    (0 : H) ∈ HasNAryHyperAdd.haddN
      (NAryTuple.pair (CanonicalNAryHypergroup.two_le (H := H) (m := m)) x y 0) ↔ y = -x :=
  ⟨CanonicalNAryHypergroup.eq_neg_of_zero_mem_haddN,
    fun h ↦ h ▸ CanonicalNAryHypergroup.zero_mem_haddN_neg x⟩

/-- Characterization of equality via additive inverses:
`0 ∈ haddN (x, -y, 0, …, 0) ↔ x = y`. -/
@[grind =] theorem zero_mem_haddN_pair_neg_iff {x y : H} :
    (0 : H) ∈ HasNAryHyperAdd.haddN
      (NAryTuple.pair (CanonicalNAryHypergroup.two_le (H := H) (m := m)) x (-y) 0) ↔ x = y := by
  rw [zero_mem_haddN_pair_iff]
  exact ⟨fun h ↦ by simpa only [neg_neg (H := H) (m := m)] using (congrArg (- ·) h).symm,
    fun h ↦ by rw [h]⟩

private lemma neg_mem_haddN_neg {v : Fin m → H} {x : H} (hx : x ∈ HasNAryHyperAdd.haddN v) :
    -x ∈ HasNAryHyperAdd.haddN (fun j ↦ -(v j)) := by
  have hm := CanonicalNAryHypergroup.two_le (H := H) (m := m)
  let u : Fin (2 * m - 1) → H := fun t ↦
    if h0 : t.1 = 0 then -x
    else if h1 : t.1 ≤ m then v ⟨t.1 - 1, by omega⟩
    else 0
  have hinner1 : NAryTuple.innerSlice u ⟨1, by omega⟩ = v := by
    funext k
    have h0 : 1 + k.1 ≠ 0 := by omega
    have h1 : 1 + k.1 ≤ m := by omega
    simp only [NAryTuple.innerSlice_apply, u, h0, h1, ↓reduceDIte]
    congr 1; exact Fin.ext (by simp)
  have houter1 : NAryTuple.outerTuple u ⟨1, by omega⟩ x = NAryTuple.pair hm (-x) x 0 := by
    funext k
    by_cases hk0 : k.1 = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]
      simp [NAryTuple.outerTuple_of_lt, u]
    · by_cases hk1 : k.1 = 1
      · rw [show k = ⟨1, by omega⟩ from Fin.ext hk1]; simp
      · have hgt : (⟨1, by omega⟩ : Fin m).1 < k.1 := by simp; omega
        have hn0 : k.1 + m - 1 ≠ 0 := by omega
        have hn1 : ¬k.1 + m - 1 ≤ m := by omega
        simp [NAryTuple.outerTuple_of_gt _ _ _ hgt, u, hn0, hn1, show 2 ≤ k.1 by omega]
  have h0_mem1 : (0 : H) ∈ NAryHyperop.assocEval HasNAryHyperAdd.haddN u ⟨1, by omega⟩ := by
    refine NAryHyperop.mem_assocEval_iff.mpr ⟨x, hinner1.symm ▸ hx, ?_⟩
    rw [houter1, ← NAryTuple.pair_swap hm x (-x) 0,
      NAryHyperop.isComm_iff.mp CanonicalNAryHypergroup.haddN_comm]
    exact CanonicalNAryHypergroup.zero_mem_haddN_neg x
  rw [NAryHyperop.isAssoc_iff.mp CanonicalNAryHypergroup.haddN_assoc u ⟨1, by omega⟩ ⟨0, by omega⟩,
    NAryHyperop.mem_assocEval_iff] at h0_mem1
  rcases h0_mem1 with ⟨y, hy, h0y⟩
  have houter0 : NAryTuple.outerTuple u ⟨0, by omega⟩ y =
      NAryTuple.pair hm y (v ⟨m - 1, by omega⟩) 0 := by
    funext k
    by_cases hk0 : k.1 = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]; simp
    · by_cases hk1 : k.1 = 1
      · rw [show k = ⟨1, by omega⟩ from Fin.ext hk1]
        have hgt : (⟨0, by omega⟩ : Fin m).1 < (⟨1, by omega⟩ : Fin m).1 := by simp
        have hn0 : 1 + m - 1 ≠ 0 := by omega
        have hn1 : 1 + m - 1 ≤ m := by omega
        simp only [NAryTuple.outerTuple_of_gt _ _ _ hgt, u, hn0, hn1, ↓reduceDIte,
          NAryTuple.pair_one]
        congr 1; exact Fin.ext (by simp)
      · have hgt : (⟨0, by omega⟩ : Fin m).1 < k.1 := by simp; omega
        have hn0 : k.1 + m - 1 ≠ 0 := by omega
        have hn1 : ¬k.1 + m - 1 ≤ m := by omega
        simp [NAryTuple.outerTuple_of_gt _ _ _ hgt, u, hn0, hn1, show 2 ≤ k.1 by omega]
  rw [houter0, zero_mem_haddN_pair_iff] at h0y
  have hy_eq : y = -(v ⟨m - 1, by omega⟩) := by
    simpa only [neg_neg (H := H) (m := m)] using (congrArg (- ·) h0y).symm
  have hrev := CanonicalNAryHypergroup.reversible ⟨0, by omega⟩ hy
  have hinner0_zero : NAryTuple.innerSlice u ⟨0, by omega⟩ ⟨0, by omega⟩ = -x := by
    simp [u]
  rw [hinner0_zero] at hrev
  let σ : Equiv.Perm (Fin m) :=
    { toFun := fun k ↦ ⟨if k.1 = 0 then m - 1 else k.1 - 1, by
        by_cases hk : k.1 = 0
        · simp [hk]; omega
        · simp [hk]; omega⟩
      invFun := fun k ↦ ⟨if k.1 = m - 1 then 0 else k.1 + 1, by
        by_cases hk : k.1 = m - 1
        · simp [hk]; omega
        · simp [hk]; omega⟩
      left_inv := fun k ↦ by
        ext; by_cases hk : k.1 = 0
        · simp [hk]
        · have hk1 : k.1 - 1 ≠ m - 1 := by omega
          simp [hk, hk1]; omega
      right_inv := fun k ↦ by
        ext; by_cases hk : k.1 = m - 1
        · simp [hk]
        · simp [hk] }
  have htuple : Function.update (fun j ↦ -(NAryTuple.innerSlice u ⟨0, by omega⟩ j))
      ⟨0, by omega⟩ y = (fun j ↦ -(v j)) ∘ σ := by
    funext k; simp only [Function.comp_apply]
    by_cases hk0 : k.1 = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]; simp [hy_eq, σ]
    · have hne : k ≠ ⟨0, by omega⟩ := fun h ↦ hk0 (congrArg Fin.val h)
      have hn0 : 0 + k.1 ≠ 0 := by omega
      have hn1 : 0 + k.1 ≤ m := by omega
      simp only [Function.update_of_ne hne, NAryTuple.innerSlice_apply, u, hn0, hn1, ↓reduceDIte,
        σ, Equiv.coe_fn_mk, hk0]
      congr 2; exact Fin.ext (by simp)
  rw [htuple, NAryHyperop.isComm_iff.mp CanonicalNAryHypergroup.haddN_comm] at hrev
  exact hrev

/-- In a canonical `m`-ary hypergroup, negation distributes over `m`-ary hyperaddition:
`haddN (fun j ↦ -(v j)) = Neg.neg '' haddN v`. -/
theorem haddN_neg_eq (v : Fin m → H) :
    HasNAryHyperAdd.haddN (fun j ↦ -(v j)) = Neg.neg '' HasNAryHyperAdd.haddN v := by
  ext z; simp only [Set.mem_image]; constructor
  · intro hz
    refine ⟨-z, ?_, neg_neg (H := H) (m := m) z⟩
    have h := neg_mem_haddN_neg hz
    simpa only [neg_neg (H := H) (m := m)] using h
  · rintro ⟨x, hx, rfl⟩
    exact neg_mem_haddN_neg hx

end Basic

/-- Sharpness for arity `m = 3`: on `Bool` equipped with ternary XOR hyperaddition and `0 = false`,
`true ≠ false` is also a scalar identity, so `NAryHyperop.IsScalarId haddN e` does not uniquely
determine `0` when `m ≥ 3`. -/
theorem exists_isScalarId_ne_zero_three :
    ∃ (f : (Fin 3 → Bool) → Set Bool) (e : Bool),
      NAryHyperop.IsTotal f ∧ NAryHyperop.IsAssoc f ∧ NAryHyperop.IsComm f ∧
        NAryHyperop.IsScalarId f false ∧ NAryHyperop.IsScalarId f e ∧ e ≠ false := by
  let f : (Fin 3 → Bool) → Set Bool :=
    fun v ↦ {xor (xor (v ⟨0, by omega⟩) (v ⟨1, by omega⟩)) (v ⟨2, by omega⟩)}
  refine ⟨f, true, NAryHyperop.isTotal_iff.mpr (fun v ↦ ⟨_, rfl⟩), ?_, ?_, ?_, ?_, by decide⟩
  · rw [NAryHyperop.isAssoc_iff]
    intro x i j
    have hexact : ∀ a : Fin 3,
        f (NAryTuple.outerTuple x a (xor (xor (NAryTuple.innerSlice x a 0)
          (NAryTuple.innerSlice x a 1)) (NAryTuple.innerSlice x a 2))) =
        {xor (xor (xor (xor (x 0) (x 1)) (x 2)) (x 3)) (x 4)} := fun a ↦ by
      fin_cases a <;>
        simp [f, NAryTuple.innerSlice_apply, NAryTuple.outerTuple_def]
    have hstep : ∀ a : Fin 3, NAryHyperop.assocEval f x a =
        {xor (xor (xor (xor (x 0) (x 1)) (x 2)) (x 3)) (x 4)} := fun a ↦ by
      ext z
      simpa [NAryHyperop.mem_assocEval_iff, f] using congrArg (z ∈ ·) (hexact a)
    rw [hstep i, hstep j]
  · rw [NAryHyperop.isComm_iff]
    intro σ x
    have hbij : Function.Bijective σ := σ.bijective
    have hcases : (σ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ σ ⟨1, by omega⟩ = ⟨1, by omega⟩ ∧
        σ ⟨2, by omega⟩ = ⟨2, by omega⟩) ∨
      (σ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ σ ⟨1, by omega⟩ = ⟨2, by omega⟩ ∧
        σ ⟨2, by omega⟩ = ⟨1, by omega⟩) ∨
      (σ ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧ σ ⟨1, by omega⟩ = ⟨0, by omega⟩ ∧
        σ ⟨2, by omega⟩ = ⟨2, by omega⟩) ∨
      (σ ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧ σ ⟨1, by omega⟩ = ⟨2, by omega⟩ ∧
        σ ⟨2, by omega⟩ = ⟨0, by omega⟩) ∨
      (σ ⟨0, by omega⟩ = ⟨2, by omega⟩ ∧ σ ⟨1, by omega⟩ = ⟨0, by omega⟩ ∧
        σ ⟨2, by omega⟩ = ⟨1, by omega⟩) ∨
      (σ ⟨0, by omega⟩ = ⟨2, by omega⟩ ∧ σ ⟨1, by omega⟩ = ⟨1, by omega⟩ ∧
        σ ⟨2, by omega⟩ = ⟨0, by omega⟩) := by
      have h01 : σ ⟨0, by omega⟩ ≠ σ ⟨1, by omega⟩ := fun h ↦ by
        have := hbij.1 h; have hv := congrArg Fin.val this; simp at hv
      have h02 : σ ⟨0, by omega⟩ ≠ σ ⟨2, by omega⟩ := fun h ↦ by
        have := hbij.1 h; have hv := congrArg Fin.val this; simp at hv
      have h12 : σ ⟨1, by omega⟩ ≠ σ ⟨2, by omega⟩ := fun h ↦ by
        have := hbij.1 h; have hv := congrArg Fin.val this; simp at hv
      generalize σ ⟨0, by omega⟩ = a at h01 h02
      generalize σ ⟨1, by omega⟩ = b at h01 h12
      generalize σ ⟨2, by omega⟩ = c at h02 h12
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      simp only [f, Function.comp_apply, h0, h1, h2] <;>
      cases x ⟨0, by omega⟩ <;> cases x ⟨1, by omega⟩ <;> cases x ⟨2, by omega⟩ <;> rfl
  · rw [NAryHyperop.isScalarId_iff]; intro i x; fin_cases i <;> cases x <;> simp [f]
  · rw [NAryHyperop.isScalarId_iff]; intro i x; fin_cases i <;> cases x <;> simp [f]

end CanonicalNAryHypergroup

/-- A Krasner `(m, n)`-hyperring (Mirvakili--Davvaz): a canonical `m`-ary hypergroup
`(R, haddN, 0, -)` equipped with an associative `n`-ary multiplication (`n ≥ 2`) with absorbing
zero `0`, scalar identity `1`, and full-slot distributivity over `haddN`. -/
class KrasnerNAryHyperring (R : Type*) (m n : ℕ) extends
    CanonicalNAryHypergroup R m, HasNAryMul R n, One R where
  /-- Arity bound `2 ≤ n` for multiplication. -/
  two_le_mul : 2 ≤ n
  /-- Associativity of `n`-ary multiplication. -/
  mulN_assoc : NAryOp.IsAssoc (mulN : (Fin n → R) → R)
  /-- Full-slot distributivity of `mulN` over `haddN`. -/
  mulN_haddN :
    NAryHyperop.IsDistributive (HasNAryHyperAdd.haddN (H := R) (m := m)) (mulN : (Fin n → R) → R)
  /-- Zero absorption of `0` in every multiplicative slot. -/
  mulN_zero : NAryOp.IsZero (mulN : (Fin n → R) → R) 0
  /-- Scalar multiplicative identity `1` in every slot. -/
  mulN_one : NAryOp.IsScalarId (mulN : (Fin n → R) → R) 1

namespace KrasnerNAryHyperring
variable {R : Type*} {m n : ℕ} [KrasnerNAryHyperring R m n]

/-- Negating a single multiplicative slot `i` negates the `n`-ary product:
`mulN (update a i (-(a i))) = -(mulN a)`. -/
theorem mulN_neg_slot (i : Fin n) (a : Fin n → R) :
    HasNAryMul.mulN (Function.update a i (-(a i))) = -(HasNAryMul.mulN a) := by
  have hm := CanonicalNAryHypergroup.two_le (H := R) (m := m)
  have hzero := NAryOp.isZero_iff.mp (KrasnerNAryHyperring.mulN_zero (R := R) (m := m) (n := n))
  have h0_mem : (0 : R) ∈
      (fun y ↦ HasNAryMul.mulN (Function.update a i y)) ''
        HasNAryHyperAdd.haddN (NAryTuple.pair hm (a i) (-(a i)) 0) :=
    ⟨0, CanonicalNAryHypergroup.zero_mem_haddN_neg (a i), hzero i a⟩
  rw [NAryHyperop.isDistributive_iff.mp KrasnerNAryHyperring.mulN_haddN i a] at h0_mem
  have htuple :
      (fun j ↦ HasNAryMul.mulN (Function.update a i (NAryTuple.pair hm (a i) (-(a i)) 0 j))) =
        NAryTuple.pair hm (HasNAryMul.mulN a)
          (HasNAryMul.mulN (Function.update a i (-(a i)))) 0 := by
    funext j
    by_cases hj0 : j.1 = 0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]; simp
    · by_cases hj1 : j.1 = 1
      · rw [show j = ⟨1, by omega⟩ from Fin.ext hj1]; simp
      · simp [show 2 ≤ j.1 by omega, hzero i a]
  rw [htuple] at h0_mem
  exact CanonicalNAryHypergroup.eq_neg_of_zero_mem_haddN h0_mem

/-- Evaluating `mulN` on the constant zero tuple returns `0`. -/
theorem mulN_const_zero : HasNAryMul.mulN (fun _ : Fin n ↦ (0 : R)) = 0 :=
  NAryOp.IsZero.const (by have := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n); omega)
    KrasnerNAryHyperring.mulN_zero

/-- Evaluating `mulN` on the constant one tuple returns `1`. -/
theorem mulN_const_one : HasNAryMul.mulN (fun _ : Fin n ↦ (1 : R)) = 1 :=
  NAryOp.IsScalarId.const
    (by have := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n); omega)
    KrasnerNAryHyperring.mulN_one

/-- Evaluating `mulN` on `(x, 1, …, 1)` returns `x`. -/
theorem mulN_single_one (x : R) :
    HasNAryMul.mulN
      (NAryTuple.single (KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)) x 1) = x := by
  rw [NAryTuple.single_def]
  exact NAryOp.isScalarId_iff.mp KrasnerNAryHyperring.mulN_one ⟨0, by
    have := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n); omega⟩ x

/-- Single-slot `n`-ary multiplication distributes over setwise `m`-ary hyperaddition `liftSet`. -/
theorem mulN_haddN_liftSet (i : Fin n) (a : Fin n → R) (A : Fin m → Set R) :
    NAryOp.liftSlot (HasNAryMul.mulN (R := R) (n := n)) i a
        (NAryHyperop.liftSet (HasNAryHyperAdd.haddN (H := R) (m := m)) A) =
      NAryHyperop.liftSet (HasNAryHyperAdd.haddN (H := R) (m := m))
        (fun j ↦ NAryOp.liftSlot (HasNAryMul.mulN (R := R) (n := n)) i a (A j)) :=
  NAryHyperop.IsDistributive.liftSlot_liftSet KrasnerNAryHyperring.mulN_haddN i a A

end KrasnerNAryHyperring

/-- A commutative Krasner `(m, n)`-hyperring: a Krasner `(m, n)`-hyperring whose `n`-ary
multiplication is invariant under all permutations of its arguments. -/
class CommKrasnerNAryHyperring (R : Type*) (m n : ℕ) extends KrasnerNAryHyperring R m n where
  /-- Commutativity (permutation invariance) of `n`-ary multiplication. -/
  mulN_comm : NAryOp.IsComm (mulN : (Fin n → R) → R)

namespace CommKrasnerNAryHyperring

/-- Smart constructor for `CommKrasnerNAryHyperring` requiring distributivity, zero absorption,
and scalar identity only at slot `0`, deriving all slots automatically from `mulN_comm`. -/
@[expose, instance_reducible] def mkOfZeroSlot {R : Type*} {m n : ℕ}
    [CanonicalNAryHypergroup R m] [HasNAryMul R n] [One R]
    (two_le_mul : 2 ≤ n)
    (mulN_assoc : NAryOp.IsAssoc (HasNAryMul.mulN (R := R) (n := n)))
    (mulN_comm : NAryOp.IsComm (HasNAryMul.mulN (R := R) (n := n)))
    (mulN_haddN_zero :
      ∀ (a : Fin n → R) (x : Fin m → R),
        (fun y ↦ HasNAryMul.mulN
            (Function.update a ⟨0, Nat.lt_of_lt_of_le (by omega) two_le_mul⟩ y)) ''
            HasNAryHyperAdd.haddN x =
          HasNAryHyperAdd.haddN
            (fun j ↦ HasNAryMul.mulN
              (Function.update a ⟨0, Nat.lt_of_lt_of_le (by omega) two_le_mul⟩ (x j))))
    (mulN_zero_slot0 :
      ∀ a : Fin n → R,
        HasNAryMul.mulN (Function.update a ⟨0, Nat.lt_of_lt_of_le (by omega) two_le_mul⟩ 0) = 0)
    (mulN_one_slot0 :
      ∀ x : R,
        HasNAryMul.mulN
          (Function.update (fun _ ↦ 1) ⟨0, Nat.lt_of_lt_of_le (by omega) two_le_mul⟩ x) = x) :
    CommKrasnerNAryHyperring R m n where
  two_le_mul := two_le_mul
  mulN_assoc := mulN_assoc
  mulN_haddN :=
    NAryHyperop.isDistributive_of_zero_slot mulN_comm (by omega) mulN_haddN_zero
  mulN_zero := NAryOp.IsComm.isZero_of_zero_slot mulN_comm (by omega) mulN_zero_slot0
  mulN_one := NAryOp.IsComm.isScalarId_of_zero_slot mulN_comm (by omega) mulN_one_slot0
  mulN_comm := mulN_comm

variable {R : Type*} {m n : ℕ} [CommKrasnerNAryHyperring R m n]

/-- In a commutative Krasner `(m, n)`-hyperring, `mulN` is invariant under coordinate
permutations. -/
theorem mulN_comp_perm (σ : Equiv.Perm (Fin n)) (a : Fin n → R) :
    HasNAryMul.mulN (a ∘ σ) = HasNAryMul.mulN a :=
  NAryOp.isComm_iff.mp CommKrasnerNAryHyperring.mulN_comm σ a

/-- In a commutative Krasner `(m, n)`-hyperring, swapping the first two coordinates of
`NAryTuple.pair` preserves `mulN`. -/
theorem mulN_pair_comm (x y e : R) :
    HasNAryMul.mulN
        (NAryTuple.pair (KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)) x y e) =
      HasNAryMul.mulN
        (NAryTuple.pair (KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)) y x e) := by
  have hn := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)
  rw [← NAryTuple.pair_swap hn x y e, mulN_comp_perm]

end CommKrasnerNAryHyperring

end NAryHyperstructure

end
