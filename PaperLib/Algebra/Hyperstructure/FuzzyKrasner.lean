module

public import PaperLib.Algebra.Hyperstructure.FuzzyHyperop
public import Mathlib.Algebra.Ring.Defs

import Mathlib.Algebra.Ring.Int.Defs

/-!
# Krasner $F^{(m,n)}$-Hyperrings, Scalar $F$-Identities, and Discrete Embeddings

This module develops Krasner $F^{(m,n)}$-hyperrings on top of the fuzzy $n$-ary hyperoperation
and canonical $F^m$-hypergroup framework in `PaperLib.Algebra.Hyperstructure.FuzzyHyperop`:

1. **Single-valued $F^n$-semigroups and `mulVal` (`FSemigroup.mulVal`, `iterMulVal`)**: canonical
   extraction of the unique support element `mulVal x` of an $F^n$-semigroup, $n$-ary
   associativity `mulVal_assoc`, and singleton support `supp_iterOp_fhop` for iterated products.
2. **Krasner $F^{(m,n)}$-hyperrings (`KrasnerFHyperring`, `CommKrasnerFHyperring`)**: typeclasses
   combining a `CanonicalFHypergroup m R` and `FSemigroup n R` (`2 ≤ n`) with full fuzzy
   distributivity and bilateral zero absorption, together with scalar $F$-identities `IsScalarFId`,
   $F$-invertibility `IsFInvertible`, lifted fuzzy distributivity, and sign rules
   `mulVal_update_inv`.
3. **Discrete ring embeddings (`DiscreteFHyper`, `DiscreteCommFHyper`)**: every ring `(R, +, *, 0,
   1)` (and commutative ring) embeds as a constant-level Krasner $F^{(m,n)}$-hyperring at any
   positive level `t ∈ (0, 1]` with `1` as a scalar $F$-identity, giving a concrete nontrivial
   witness `exists_nontrivial_commKrasnerFHyperring`.

## Main declarations

- `FuzzyHyperstructure.FSemigroup.mulVal`, `FuzzyHyperstructure.FSemigroup.iterMulVal`,
  `FuzzyHyperstructure.FSemigroup.mulVal_assoc`, `FuzzyHyperstructure.FSemigroup.supp_iterOp_fhop`:
  single-valued product extraction, associativity, and iterated product supports.
- `FuzzyHyperstructure.KrasnerFHyperring`, `FuzzyHyperstructure.CommKrasnerFHyperring`,
  `FuzzyHyperstructure.IsScalarFId`, `FuzzyHyperstructure.IsFInvertible`: Krasner
  $F^{(m,n)}$-hyperring typeclasses, scalar $F$-identities, and $F$-invertibility.
- `FuzzyHyperstructure.KrasnerFHyperring.supp_hmul_hadd_singleton`,
  `FuzzyHyperstructure.KrasnerFHyperring.eval_hmul_eval_hadd`,
  `FuzzyHyperstructure.KrasnerFHyperring.supp_eval_hmul_hadd_subset`,
  `FuzzyHyperstructure.KrasnerFHyperring.mulVal_update_inv`: distributivity and sign calculus.
- `FuzzyHyperstructure.DiscreteFHyper`, `FuzzyHyperstructure.DiscreteCommFHyper`,
  `FuzzyHyperstructure.discreteFHyper_isScalarFId`,
  `FuzzyHyperstructure.exists_nontrivial_commKrasnerFHyperring`: discrete ring embeddings and
  nontrivial witness.
-/

public section

namespace FuzzyHyperstructure

open FuzzySet FuzzySet.LFuzzySet PaperLib.FuzzySet.LFuzzySet

section FSemigroupMulVal

namespace FSemigroup

variable {n : ℕ} {G : Type*} [FSemigroup n G]

/-- The unique element in `supp (FSemihypergroup.fhop x)` of an $F^n$-semigroup. -/
@[expose] noncomputable def mulVal (x : Fin n → G) : G :=
  Classical.choose (supp_nonempty (FSemihypergroup.fhop_ne_bot x))

/-- `mulVal x` lies in `supp (FSemihypergroup.fhop x)`. -/
theorem mulVal_mem_supp (x : Fin n → G) : mulVal x ∈ supp (FSemihypergroup.fhop x) :=
  Classical.choose_spec (supp_nonempty (FSemihypergroup.fhop_ne_bot x))

/-- Any element in `supp (FSemihypergroup.fhop x)` equals `mulVal x`. -/
theorem eq_mulVal_of_mem_supp {x : Fin n → G} {z : G}
    (hz : z ∈ supp (FSemihypergroup.fhop x)) : z = mulVal x :=
  FSemigroup.fhop_singleValued x hz (mulVal_mem_supp x)

/-- Characterization of membership in `supp (FSemihypergroup.fhop x)` via `mulVal`. -/
theorem mem_supp_fhop_iff {x : Fin n → G} {z : G} :
    z ∈ supp (FSemihypergroup.fhop x) ↔ z = mulVal x :=
  ⟨eq_mulVal_of_mem_supp, fun h ↦ h ▸ mulVal_mem_supp x⟩

/-- In an $F^n$-semigroup, `supp (FSemihypergroup.fhop x) = {mulVal x}`. -/
@[simp] theorem supp_fhop_eq_singleton (x : Fin n → G) :
    supp (FSemihypergroup.fhop x) = {mulVal x} := by
  ext z
  exact mem_supp_fhop_iff

/-- Iterated product value `iterMulVal hn k x` matching `iterOp hn FSemihypergroup.fhop k x`. -/
@[expose] noncomputable def iterMulVal (hn : 1 ≤ n) :
    (k : ℕ) → (Fin ((k + 1) * (n - 1) + 1) → G) → G
  | 0, x => mulVal (fun i : Fin n ↦ x ⟨i.val, by omega⟩)
  | k + 1, x =>
    mulVal (fun i : Fin n ↦
      if i.val = 0 then
        iterMulVal hn k (fun j : Fin ((k + 1) * (n - 1) + 1) ↦ x ⟨j.val, by
          have hj := j.isLt
          have hmul : (k + 1 + 1) * (n - 1) = (k + 1) * (n - 1) + (n - 1) := by ring
          omega⟩)
      else
        x ⟨(k + 1) * (n - 1) + i.val, by
          have hi : i.val ≤ n - 1 := Nat.le_pred_of_lt i.isLt
          have hmul : (k + 1 + 1) * (n - 1) = (k + 1) * (n - 1) + (n - 1) := by ring
          omega⟩)

/-- Base case `k = 0` of `iterMulVal`. -/
lemma iterMulVal_zero (hn : 1 ≤ n) (x : Fin (1 * (n - 1) + 1) → G) :
    iterMulVal (n := n) (G := G) hn 0 x = mulVal (fun i : Fin n ↦ x ⟨i.val, by omega⟩) := rfl

/-- Recursive step `k + 1` of `iterMulVal`. -/
lemma iterMulVal_succ (hn : 1 ≤ n) (k : ℕ) (x : Fin ((k + 2) * (n - 1) + 1) → G) :
    iterMulVal (n := n) (G := G) hn (k + 1) x =
      mulVal (fun i : Fin n ↦
        if i.val = 0 then
          iterMulVal hn k (fun j : Fin ((k + 1) * (n - 1) + 1) ↦ x ⟨j.val, by
            have hj := j.isLt
            have hmul : (k + 2) * (n - 1) = (k + 1) * (n - 1) + (n - 1) := by ring
            omega⟩)
        else
          x ⟨(k + 1) * (n - 1) + i.val, by
            have hi : i.val ≤ n - 1 := Nat.le_pred_of_lt i.isLt
            have hmul : (k + 2) * (n - 1) = (k + 1) * (n - 1) + (n - 1) := by ring
            omega⟩) := rfl

/-- Support of `iterOp hn FSemihypergroup.fhop k x` is `{iterMulVal hn k x}`. -/
@[simp] theorem supp_iterOp_fhop (hn : 1 ≤ n) :
    ∀ (k : ℕ) (x : Fin ((k + 1) * (n - 1) + 1) → G),
      supp (iterOp hn (FSemihypergroup.fhop (n := n) (G := G)) k x) =
        {iterMulVal (n := n) (G := G) hn k x}
  | 0, x => by
    rw [iterOp_zero, iterMulVal_zero, supp_fhop_eq_singleton]
  | k + 1, x => by
    rw [iterOp_succ, iterMulVal_succ]
    ext z
    rw [mem_supp_eval_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, hza⟩
      have ha_eq : a = fun i : Fin n ↦
          if i.val = 0 then
            iterMulVal hn k (fun j : Fin ((k + 1) * (n - 1) + 1) ↦ x ⟨j.val, by
              have hj := j.isLt
              have hmul : (k + 1 + 1) * (n - 1) = (k + 1) * (n - 1) + (n - 1) := by ring
              omega⟩)
          else
            x ⟨(k + 1) * (n - 1) + i.val, by
              have hi : i.val ≤ n - 1 := Nat.le_pred_of_lt i.isLt
              have hmul : (k + 1 + 1) * (n - 1) = (k + 1) * (n - 1) + (n - 1) := by ring
              omega⟩ := by
        ext i
        have hai := ha i
        split_ifs with hi0
        · simp only [hi0, ↓reduceIte, supp_iterOp_fhop hn k, Set.mem_singleton_iff] at hai
          exact hai
        · simp only [hi0, ↓reduceIte, supp_crisp, Set.mem_singleton_iff] at hai
          exact hai
      rw [ha_eq] at hza
      exact eq_mulVal_of_mem_supp hza
    · intro hz
      subst hz
      let b : Fin n → G := fun i ↦
        if hi0 : i.val = 0 then
          iterMulVal hn k (fun j : Fin ((k + 1) * (n - 1) + 1) ↦ x ⟨j.val, by
            have hj := j.isLt
            have hmul : (k + 1 + 1) * (n - 1) = (k + 1) * (n - 1) + (n - 1) := by ring
            omega⟩)
        else
          x ⟨(k + 1) * (n - 1) + i.val, by
            have hi : i.val ≤ n - 1 := Nat.le_pred_of_lt i.isLt
            have hmul : (k + 1 + 1) * (n - 1) = (k + 1) * (n - 1) + (n - 1) := by ring
            omega⟩
      refine ⟨b, fun i ↦ ?_, ?_⟩
      · dsimp only [b]
        split_ifs with hi0
        · rw [supp_iterOp_fhop hn k, Set.mem_singleton_iff]
        · simp
      · have hb : b = fun i : Fin n ↦
            if i.val = 0 then
              iterMulVal hn k (fun j : Fin ((k + 1) * (n - 1) + 1) ↦ x ⟨j.val, by
                have hj := j.isLt
                have hmul : (k + 1 + 1) * (n - 1) = (k + 1) * (n - 1) + (n - 1) := by ring
                omega⟩)
            else
              x ⟨(k + 1) * (n - 1) + i.val, by
                have hi : i.val ≤ n - 1 := Nat.le_pred_of_lt i.isLt
                have hmul : (k + 1 + 1) * (n - 1) = (k + 1) * (n - 1) + (n - 1) := by ring
                omega⟩ := funext fun i ↦ by dsimp only [b]; split_ifs <;> rfl
        rw [← hb]
        exact mulVal_mem_supp b

/-- Associativity of `mulVal` across $(2n - 1)$-tuples: any two slots `i, j : Fin n` yield the
same nested `mulVal`. -/
theorem mulVal_assoc (i j : Fin n) (a : Fin (2 * n - 1) → G) :
    mulVal (fun k : Fin n ↦
      if k < i then a ⟨k.val, by have := k.isLt; have := i.isLt; omega⟩
      else if k = i then mulVal (innerSlice i a)
      else a ⟨n - 1 + k.val, by have := k.isLt; omega⟩) =
    mulVal (fun k : Fin n ↦
      if k < j then a ⟨k.val, by have := k.isLt; have := j.isLt; omega⟩
      else if k = j then mulVal (innerSlice j a)
      else a ⟨n - 1 + k.val, by have := k.isLt; omega⟩) := by
  have hterm : ∀ r : Fin n, supp (assocTerm (FSemihypergroup.fhop (n := n) (G := G)) r a) =
      {mulVal (fun k : Fin n ↦
        if k < r then a ⟨k.val, by have := k.isLt; have := r.isLt; omega⟩
        else if k = r then mulVal (innerSlice r a)
        else a ⟨n - 1 + k.val, by have := k.isLt; omega⟩)} := by
    intro r
    ext z
    rw [assocTerm_def, mem_supp_eval_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨b, hb, hzb⟩
      have hbeq : b = fun k : Fin n ↦
          if k < r then a ⟨k.val, by have := k.isLt; have := r.isLt; omega⟩
          else if k = r then mulVal (innerSlice r a)
          else a ⟨n - 1 + k.val, by have := k.isLt; omega⟩ := by
        ext k
        have hbk := hb k
        by_cases hkr : k < r
        · simp only [hkr, ↓reduceIte, supp_crisp, Set.mem_singleton_iff] at hbk ⊢
          exact hbk
        · by_cases hke : k = r
          · subst hke
            simp only [lt_irrefl, ↓reduceIte] at hbk ⊢
            exact eq_mulVal_of_mem_supp hbk
          · simp only [hkr, hke, ↓reduceIte, supp_crisp, Set.mem_singleton_iff] at hbk ⊢
            exact hbk
      rw [hbeq] at hzb
      exact eq_mulVal_of_mem_supp hzb
    · intro hz
      subst hz
      refine ⟨fun k : Fin n ↦
        if k < r then a ⟨k.val, by have := k.isLt; have := r.isLt; omega⟩
        else if k = r then mulVal (innerSlice r a)
        else a ⟨n - 1 + k.val, by have := k.isLt; omega⟩, fun k ↦ ?_, mulVal_mem_supp _⟩
      by_cases hkr : k < r
      · simp [hkr]
      · by_cases hke : k = r
        · subst hke
          simp only [lt_irrefl, ↓reduceIte]
          exact mulVal_mem_supp _
        · simp [hkr, hke]
  have heq := congrArg supp (FSemihypergroup.fhop_assoc (n := n) (G := G) i j a)
  rw [hterm i, hterm j, Set.singleton_eq_singleton_iff] at heq
  exact heq

end FSemigroup

end FSemigroupMulVal

section KrasnerFHyperringDefs

/-- A Krasner $F^{(m,n)}$-hyperring `(R, f, g, e, ⁻¹)` for `2 ≤ m` and `2 ≤ n`:
`(R, f, e, ⁻¹)` is a canonical $F^m$-hypergroup, `(R, g)` is an $F^n$-semigroup, `g` distributes
over `f` in every slot, and `e` is a bilateral absorbing element for `g`. -/
class KrasnerFHyperring (m n : ℕ) (R : Type*) extends
    CanonicalFHypergroup m R, FSemigroup n R where
  /-- Multiplication arity `2 ≤ n`. -/
  two_le_mul : 2 ≤ n
  /-- Distributivity of `fhop` over `hadd` in every slot `i : Fin n`:
  $g(x_1^{i-1}, f(a_1^m), x_{i+1}^n) =
  f(g(x_1^{i-1}, a_1, x_{i+1}^n), \dots, g(x_1^{i-1}, a_m, x_{i+1}^n))$. -/
  hmul_hadd : ∀ (i : Fin n) (x : Fin n → R) (a : Fin m → R),
    eval fhop (Function.update (fun j ↦ crisp {x j}) i (hadd a)) =
      eval hadd (fun k : Fin m ↦ fhop (Function.update x i (a k)))
  /-- Bilateral absorbing $F$-zero: if any entry `x i` equals `zero`,
  `supp (fhop x) = {zero}`. -/
  zero_hmul : ∀ (x : Fin n → R) (i : Fin n), x i = zero → supp (fhop x) = {zero}

/-- A commutative Krasner $F^{(m,n)}$-hyperring: a Krasner $F^{(m,n)}$-hyperring whose $n$-ary
multiplication is invariant under all permutations in $\mathbb{S}_n$. -/
class CommKrasnerFHyperring (m n : ℕ) (R : Type*) extends KrasnerFHyperring m n R where
  /-- Permutation invariance of `fhop` under $\mathbb{S}_n$. -/
  hmul_comm : IsComm fhop

namespace CommKrasnerFHyperring

/-- Build a `CommKrasnerFHyperring` by checking zero absorption only in slot `0`. -/
@[expose, instance_reducible] def mkOfZeroLeft {m n : ℕ} {R : Type*}
    [hCanon : CanonicalFHypergroup m R] [hSem : FSemigroup n R]
    (hmul_two : 2 ≤ n)
    (hmul_hadd : ∀ (i : Fin n) (x : Fin n → R) (a : Fin m → R),
      eval (FSemihypergroup.fhop (n := n))
        (Function.update (fun j ↦ crisp {x j}) i (CanonicalFHypergroup.hadd a)) =
        eval (CanonicalFHypergroup.hadd (m := m))
          (fun k : Fin m ↦ FSemihypergroup.fhop (Function.update x i (a k))))
    (hmul_comm : IsComm (FSemihypergroup.fhop (n := n) (G := R)))
    (zero_hmul_left : ∀ x : Fin n → R,
      x ⟨0, by omega⟩ = CanonicalFHypergroup.zero m →
        supp (FSemihypergroup.fhop x) = {CanonicalFHypergroup.zero m}) :
    CommKrasnerFHyperring m n R where
  __ := hCanon
  __ := hSem
  two_le_mul := hmul_two
  hmul_hadd := hmul_hadd
  zero_hmul x i hi := by
    let i₀ : Fin n := ⟨0, by omega⟩
    let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ i
    have hcomm := hmul_comm x σ
    rw [← hcomm]
    apply zero_hmul_left
    simpa [σ, i₀] using hi
  hmul_comm := hmul_comm

/-- Commutativity of `FSemigroup.mulVal` under permutations in a `CommKrasnerFHyperring`. -/
theorem mulVal_perm {m n : ℕ} {R : Type*} [CommKrasnerFHyperring m n R]
    (x : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    FSemigroup.mulVal (x ∘ σ) = FSemigroup.mulVal x := by
  rw [← Set.singleton_eq_singleton_iff, ← FSemigroup.supp_fhop_eq_singleton,
    ← FSemigroup.supp_fhop_eq_singleton, hmul_comm x σ]

end CommKrasnerFHyperring

/-- An element `e' : R` is a scalar $F$-identity of `(R, f, g)` if
`supp (g (a, e'^{(n-1)})) = {a}` for every `a : R`. -/
@[expose] def IsScalarFId (m n : ℕ) (R : Type*) [KrasnerFHyperring m n R] (e' : R) : Prop :=
  ∀ a : R, supp (FSemihypergroup.fhop (singleVec (m := n)
    ⟨0, by have := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R); omega⟩ a e')) = {a}

/-- Definitional unfolding of `FuzzyHyperstructure.IsScalarFId`. -/
lemma isScalarFId_def (m n : ℕ) (R : Type*) [KrasnerFHyperring m n R] (e' : R) :
    IsScalarFId m n R e' = (∀ a : R, supp (FSemihypergroup.fhop (singleVec (m := n)
      ⟨0, by have := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R); omega⟩ a e')) =
        {a}) := rfl

/-- An element `x : R` is $F$-invertible with respect to scalar $F$-identity `e'` if there exists
`y : R` with `supp (g (x, y, e'^{(n-2)})) = {e'}`. -/
@[expose] def IsFInvertible (m n : ℕ) {R : Type*} [KrasnerFHyperring m n R]
    (e' x : R) : Prop :=
  ∃ y : R, supp (FSemihypergroup.fhop (pairVec (m := n) x y e')) = {e'}

/-- Definitional unfolding of `FuzzyHyperstructure.IsFInvertible`. -/
lemma isFInvertible_def (m n : ℕ) {R : Type*} [KrasnerFHyperring m n R] (e' x : R) :
    IsFInvertible m n e' x =
      (∃ y : R, supp (FSemihypergroup.fhop (pairVec (m := n) x y e')) = {e'}) := rfl

namespace IsScalarFId

/-- `mulVal (singleVec ⟨0, _⟩ a e') = a` when `IsScalarFId m n R e'`. -/
@[simp] theorem mulVal_singleVec_zero {m n : ℕ} {R : Type*} [KrasnerFHyperring m n R]
    {e' : R} (he' : IsScalarFId m n R e') (a : R) :
    FSemigroup.mulVal (singleVec (m := n)
      ⟨0, by have := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R); omega⟩ a e') =
        a := by
  have h := he' a
  rw [FSemigroup.supp_fhop_eq_singleton, Set.singleton_eq_singleton_iff] at h
  exact h

/-- In a `CommKrasnerFHyperring`, `supp (fhop (singleVec i a e')) = {a}` for every slot `i`. -/
theorem supp_singleVec {m n : ℕ} {R : Type*} [CommKrasnerFHyperring m n R]
    {e' : R} (he' : IsScalarFId m n R e') (i : Fin n) (a : R) :
    supp (FSemihypergroup.fhop (singleVec i a e')) = {a} := by
  have hn : 2 ≤ n := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R)
  let i₀ : Fin n := ⟨0, by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ i
  have hvec : singleVec i₀ a e' ∘ σ = singleVec i a e' := by
    ext k
    by_cases hk : k = i
    · subst hk; simp [σ]
    · have hk0 : σ k ≠ i₀ := fun h ↦ hk (σ.injective (by simpa [σ] using h))
      simp [singleVec_of_ne hk, singleVec_of_ne hk0]
  rw [← hvec, CommKrasnerFHyperring.hmul_comm]
  exact he' a

/-- In a `CommKrasnerFHyperring`, `mulVal (singleVec i a e') = a` for every slot `i : Fin n`. -/
@[simp] theorem mulVal_singleVec {m n : ℕ} {R : Type*} [CommKrasnerFHyperring m n R]
    {e' : R} (he' : IsScalarFId m n R e') (i : Fin n) (a : R) :
    FSemigroup.mulVal (singleVec i a e') = a := by
  have h := he'.supp_singleVec i a
  rw [FSemigroup.supp_fhop_eq_singleton, Set.singleton_eq_singleton_iff] at h
  exact h

/-- `IsFInvertible` expressed in terms of `mulVal`. -/
theorem isFInvertible_iff_mulVal {m n : ℕ} {R : Type*} [KrasnerFHyperring m n R]
    {e' x : R} :
    IsFInvertible m n e' x ↔ ∃ y : R, FSemigroup.mulVal (pairVec (m := n) x y e') = e' := by
  simp [isFInvertible_def, FSemigroup.supp_fhop_eq_singleton]

end IsScalarFId

namespace KrasnerFHyperring

variable {m n : ℕ} {R : Type*} [KrasnerFHyperring m n R]

/-- If any entry `x i` is `CanonicalFHypergroup.zero m`, then `FSemigroup.mulVal x = zero m`. -/
theorem mulVal_of_eq_zero {x : Fin n → R} (i : Fin n)
    (hi : x i = CanonicalFHypergroup.zero m) :
    FSemigroup.mulVal x = CanonicalFHypergroup.zero m := by
  have h := zero_hmul x i hi
  rw [FSemigroup.supp_fhop_eq_singleton, Set.singleton_eq_singleton_iff] at h
  exact h

/-- Updating any slot `i` of `x` with `CanonicalFHypergroup.zero m` yields `mulVal = zero m`. -/
@[simp] theorem mulVal_update_zero (x : Fin n → R) (i : Fin n) :
    FSemigroup.mulVal (Function.update x i (CanonicalFHypergroup.zero m)) =
      CanonicalFHypergroup.zero m :=
  mulVal_of_eq_zero i (Function.update_self i (CanonicalFHypergroup.zero m) x)

/-- Distributivity of `fhop` over `hadd` at the support level when a single slot is hyperadded. -/
theorem supp_hmul_hadd_singleton (i : Fin n) (x : Fin n → R) (a : Fin m → R) :
    supp (eval FSemihypergroup.fhop
      (Function.update (fun j ↦ crisp {x j}) i (CanonicalFHypergroup.hadd a))) =
    supp (CanonicalFHypergroup.hadd
      (fun k : Fin m ↦ FSemigroup.mulVal (Function.update x i (a k)))) := by
  rw [hmul_hadd]
  ext z
  rw [mem_supp_eval_iff]
  constructor
  · rintro ⟨w, hw, hzw⟩
    have hw_eq : w = fun k : Fin m ↦ FSemigroup.mulVal (Function.update x i (a k)) := by
      ext k
      exact FSemigroup.eq_mulVal_of_mem_supp (hw k)
    rwa [← hw_eq]
  · intro hz
    exact ⟨fun k ↦ FSemigroup.mulVal (Function.update x i (a k)),
      fun k ↦ FSemigroup.mulVal_mem_supp _, hz⟩

/-- Left and right equality for `eval fhop` vs `eval hadd` when slot `i` is `eval hadd ν` and
all other slots are crisp singletons `{x j}`. -/
theorem eval_hmul_eval_hadd (i : Fin n) (x : Fin n → R)
    (ν : Fin m → LFuzzySet unitInterval R) :
    eval (FSemihypergroup.fhop (n := n))
      (Function.update (fun j ↦ crisp {x j}) i (eval CanonicalFHypergroup.hadd ν)) =
    eval (CanonicalFHypergroup.hadd (m := m))
      (fun k : Fin m ↦
        eval FSemihypergroup.fhop (Function.update (fun j ↦ crisp {x j}) i (ν k))) := by
  refine LFuzzySet.ext (funext fun z ↦ ?_)
  conv_lhs => rw [eval_def]
  conv_rhs => rw [eval_def]
  simp_rw [LFuzzySet.iSup_apply]
  refine le_antisymm (iSup₂_le fun c hc ↦ ?_) (iSup₂_le fun w hw ↦ ?_)
  · have hcx : ∀ j, j ≠ i → c j = x j := fun j hj ↦ by
      have := hc j
      rwa [Function.update_of_ne hj, supp_crisp, Set.mem_singleton_iff] at this
    have hci := hc i
    rw [Function.update_self, mem_supp_eval_iff] at hci
    rcases hci with ⟨a, ha, hcia⟩
    have hmem_lhs : (FSemihypergroup.fhop c).memGrade z ≤
        (eval FSemihypergroup.fhop
          (Function.update (fun j ↦ crisp {x j}) i (CanonicalFHypergroup.hadd a))).memGrade z := by
      rw [eval_def]
      simp_rw [LFuzzySet.iSup_apply]
      refine le_iSup₂_of_le c (fun j ↦ ?_) le_rfl
      by_cases hj : j = i
      · subst hj; simpa using hcia
      · simp [Function.update_of_ne hj, hcx j hj]
    rw [hmul_hadd, eval_def] at hmem_lhs
    simp_rw [LFuzzySet.iSup_apply] at hmem_lhs
    refine le_trans hmem_lhs (iSup₂_le fun w hw ↦ ?_)
    refine le_iSup₂_of_le w (fun k ↦ ?_) le_rfl
    have hwk := hw k
    rw [FSemigroup.mem_supp_fhop_iff] at hwk
    rw [mem_supp_eval_iff]
    refine ⟨Function.update x i (a k), fun j ↦ ?_, hwk ▸ FSemigroup.mulVal_mem_supp _⟩
    by_cases hj : j = i
    · subst hj; simp [ha k]
    · simp [Function.update_of_ne hj]
  · have hwa : ∀ k : Fin m, ∃ a_k ∈ supp (ν k),
        w k = FSemigroup.mulVal (Function.update x i a_k) := fun k ↦ by
      have hwk := hw k
      rw [mem_supp_eval_iff] at hwk
      rcases hwk with ⟨b, hb, hbw⟩
      have hb_eq : b = Function.update x i (b i) := by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · have hbj := hb j
          rw [Function.update_of_ne hj, supp_crisp, Set.mem_singleton_iff] at hbj
          rw [Function.update_of_ne hj, hbj]
      have hbi := hb i
      rw [Function.update_self] at hbi
      rw [hb_eq] at hbw
      exact ⟨b i, hbi, FSemigroup.eq_mulVal_of_mem_supp hbw⟩
    choose a ha hwa using hwa
    have hmem_rhs : (CanonicalFHypergroup.hadd w).memGrade z ≤
        (eval CanonicalFHypergroup.hadd
          (fun k : Fin m ↦ FSemihypergroup.fhop (Function.update x i (a k)))).memGrade z := by
      rw [eval_def]
      simp_rw [LFuzzySet.iSup_apply]
      refine le_iSup₂_of_le w (fun k ↦ ?_) le_rfl
      rw [hwa k]
      exact FSemigroup.mulVal_mem_supp _
    rw [← hmul_hadd, eval_def] at hmem_rhs
    simp_rw [LFuzzySet.iSup_apply] at hmem_rhs
    refine le_trans hmem_rhs (iSup₂_le fun c hc ↦ ?_)
    refine le_iSup₂_of_le c (fun j ↦ ?_) le_rfl
    have hcj := hc j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self] at hcj ⊢
      exact (mem_supp_eval_iff _ _ _).mpr ⟨a, ha, hcj⟩
    · simpa [Function.update_of_ne hj] using hcj

/-- Support inclusion for distributivity over general fuzzy-set tuples `μ` and `ν`. -/
theorem supp_eval_hmul_hadd_subset (i : Fin n) (μ : Fin n → LFuzzySet unitInterval R)
    (ν : Fin m → LFuzzySet unitInterval R) :
    supp (eval (FSemihypergroup.fhop (n := n))
      (Function.update μ i (eval CanonicalFHypergroup.hadd ν))) ⊆
      supp (eval (CanonicalFHypergroup.hadd (m := m))
        (fun k : Fin m ↦ eval FSemihypergroup.fhop (Function.update μ i (ν k)))) := by
  intro z hz
  rw [mem_supp_eval_iff] at hz
  rcases hz with ⟨c, hc, hzc⟩
  have hci := hc i
  rw [Function.update_self, mem_supp_eval_iff] at hci
  rcases hci with ⟨a, ha, hcia⟩
  have hsingle : z ∈ supp (eval (FSemihypergroup.fhop (n := n))
      (Function.update (fun j ↦ crisp {c j}) i (CanonicalFHypergroup.hadd a))) := by
    rw [mem_supp_eval_iff]
    refine ⟨c, fun j ↦ ?_, hzc⟩
    by_cases hj : j = i
    · subst hj; simpa using hcia
    · simp [Function.update_of_ne hj]
  rw [hmul_hadd, mem_supp_eval_iff] at hsingle
  rcases hsingle with ⟨w, hw, hzw⟩
  rw [mem_supp_eval_iff]
  refine ⟨w, fun k ↦ ?_, hzw⟩
  rw [mem_supp_eval_iff]
  refine ⟨Function.update c i (a k), fun j ↦ ?_, hw k⟩
  by_cases hj : j = i
  · subst hj; simp [ha k]
  · have hcj := hc j
    rw [Function.update_of_ne hj] at hcj
    simpa [Function.update_of_ne hj] using hcj

/-- Sign rule for `mulVal` under additive inversion in any slot `i : Fin n`:
`mulVal (Function.update x i (inv m a)) = inv m (mulVal (Function.update x i a))`. -/
@[simp] theorem mulVal_update_inv (x : Fin n → R) (i : Fin n) (a : R) :
    FSemigroup.mulVal (Function.update x i (CanonicalFHypergroup.inv m a)) =
      CanonicalFHypergroup.inv m (FSemigroup.mulVal (Function.update x i a)) := by
  have hm : 2 ≤ m := CanonicalFHypergroup.two_le_add (m := m) R
  let pv := pairVec (m := m) a (CanonicalFHypergroup.inv m a) (CanonicalFHypergroup.zero m)
  have h0_pv : CanonicalFHypergroup.zero m ∈ supp (CanonicalFHypergroup.hadd pv) :=
    CanonicalFHypergroup.zero_mem_hadd_inv a
  have h0_eval : CanonicalFHypergroup.zero m ∈
      supp (eval (FSemihypergroup.fhop (n := n))
        (Function.update (fun j ↦ crisp {x j}) i (CanonicalFHypergroup.hadd pv))) := by
    rw [mem_supp_eval_iff]
    refine ⟨Function.update x i (CanonicalFHypergroup.zero m), fun j ↦ ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj; simpa using h0_pv
      · simp [Function.update_of_ne hj]
    · rw [FSemigroup.mem_supp_fhop_iff, mulVal_update_zero]
  rw [supp_hmul_hadd_singleton] at h0_eval
  have hvec : (fun k : Fin m ↦ FSemigroup.mulVal (Function.update x i (pv k))) =
      pairVec (m := m)
        (FSemigroup.mulVal (Function.update x i a))
        (FSemigroup.mulVal (Function.update x i (CanonicalFHypergroup.inv m a)))
        (CanonicalFHypergroup.zero m) := by
    ext k
    by_cases hk0 : k.val = 0
    · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0
      simp [hk, pv, pairVec_def]
    · by_cases hk1 : k.val = 1
      · have hk : k = ⟨1, hm⟩ := Fin.ext hk1
        simp [hk, pv, pairVec_def]
      · have hge : 2 ≤ k.val := by omega
        have hpv : pv k = CanonicalFHypergroup.zero m := pairVec_of_two_le hge _ _ _
        rw [hpv, mulVal_update_zero, pairVec_of_two_le hge]
  rw [hvec] at h0_eval
  exact CanonicalFHypergroup.eq_inv_of_zero_mem h0_eval

end KrasnerFHyperring

end KrasnerFHyperringDefs

section DiscreteFHyper

/-- Associative ordered $k$-ary product of a tuple `x : Fin k → R` in an arbitrary monoid `R`. -/
@[expose] def finProd {R : Type*} [Mul R] [One R] : {k : ℕ} → (Fin k → R) → R
  | 0, _ => 1
  | _ + 1, x => x 0 * finProd (fun j ↦ x j.succ)

/-- `finProd` on length `0` evaluates to `1`. -/
@[simp] lemma finProd_zero {R : Type*} [Mul R] [One R] (x : Fin 0 → R) : finProd x = 1 := rfl

/-- `finProd` on length `k + 1` peels off index `0`. -/
@[simp] lemma finProd_succ {R : Type*} [Mul R] [One R] {k : ℕ} (x : Fin (k + 1) → R) :
    finProd x = x 0 * finProd (fun j ↦ x j.succ) := rfl

/-- Over any `CommMonoid`, `finProd x` coincides with `∏ i, x i`. -/
lemma finProd_eq_prod {M : Type*} [CommMonoid M] :
    ∀ {k : ℕ} (x : Fin k → M), finProd x = ∏ i : Fin k, x i
  | 0, _ => rfl
  | k + 1, x => by
    rw [finProd_succ, Fin.prod_univ_succ, finProd_eq_prod (fun j ↦ x j.succ)]

private def natProd {M : Type*} [Mul M] [One M] (f : ℕ → M) (s : ℕ) : ℕ → M
  | 0 => 1
  | l + 1 => f s * natProd f (s + 1) l

private lemma natProd_add {M : Type*} [Monoid M] (f : ℕ → M) (s a b : ℕ) :
    natProd f s (a + b) = natProd f s a * natProd f (s + a) b := by
  induction a generalizing s with
  | zero => simp [natProd]
  | succ a ih =>
    rw [Nat.succ_add, natProd, natProd, mul_assoc, ih (s + 1)]
    have hadj : s + 1 + a = s + (a + 1) := by omega
    rw [hadj]

private lemma natProd_congr {M : Type*} [Mul M] [One M] {f g : ℕ → M} (s₁ s₂ l : ℕ)
    (h : ∀ i < l, f (s₁ + i) = g (s₂ + i)) : natProd f s₁ l = natProd g s₂ l := by
  induction l generalizing s₁ s₂ with
  | zero => rfl
  | succ l ih =>
    simp only [natProd]
    have h0 := h 0 (Nat.zero_lt_succ l)
    rw [add_zero, add_zero] at h0
    rw [h0, ih (s₁ + 1) (s₂ + 1) fun i hi ↦ by
      simpa [add_assoc, add_comm 1 i] using h (i + 1) (Nat.succ_lt_succ hi)]

private lemma finProd_eq_natProd_shift {M : Type*} [Mul M] [One M] (f : ℕ → M) :
    ∀ (s l : ℕ), finProd (fun i : Fin l ↦ f (s + i.val)) = natProd f s l
  | _, 0 => rfl
  | s, l + 1 => by
    rw [finProd_succ, natProd]
    simp only [Fin.val_zero, add_zero]
    congr 1
    simpa [add_assoc, add_comm 1] using finProd_eq_natProd_shift f (s + 1) l

private lemma finProd_eq_natProd {M : Type*} [Mul M] [One M] {k : ℕ} (x : Fin k → M) :
    finProd x = natProd (fun p ↦ if hp : p < k then x ⟨p, hp⟩ else 1) 0 k := by
  have h := finProd_eq_natProd_shift (fun p ↦ if hp : p < k then x ⟨p, hp⟩ else 1) 0 k
  convert h using 2
  ext i
  simp [i.isLt]

/-- Associativity of `finProd` across `(2 * n - 1)`-tuples in any monoid `M`. -/
lemma finProd_assocTerm_vec {M : Type*} [Monoid M] {n : ℕ} (hn : 1 ≤ n)
    (k : Fin n) (a : Fin (2 * n - 1) → M) :
    finProd (fun r : Fin n ↦
      if r < k then a ⟨r.val, by have := r.isLt; have := k.isLt; omega⟩
      else if r = k then finProd (innerSlice k a)
      else a ⟨n - 1 + r.val, by have := r.isLt; omega⟩) =
    finProd a := by
  let w : Fin n → M := fun r ↦
    if r < k then a ⟨r.val, by have := r.isLt; have := k.isLt; omega⟩
    else if r = k then finProd (innerSlice k a)
    else a ⟨n - 1 + r.val, by have := r.isLt; omega⟩
  let wExt : ℕ → M := fun r ↦ if hr : r < n then w ⟨r, hr⟩ else 1
  let aExt : ℕ → M := fun p ↦ if hp : p < 2 * n - 1 then a ⟨p, hp⟩ else 1
  have hk : k.val < n := k.isLt
  have hn_eq : n = k.val + (1 + (n - 1 - k.val)) := by omega
  have h2n_eq : 2 * n - 1 = k.val + (n + (n - 1 - k.val)) := by omega
  change finProd w = finProd a
  rw [finProd_eq_natProd w, finProd_eq_natProd a]
  change natProd wExt 0 n = natProd aExt 0 (2 * n - 1)
  conv_lhs => rw [hn_eq, natProd_add, zero_add, natProd_add]
  conv_rhs => rw [h2n_eq, natProd_add, zero_add, natProd_add]
  have h1 : natProd wExt 0 k.val = natProd aExt 0 k.val :=
    natProd_congr 0 0 k.val fun r hr ↦ by
      have hrn : r < n := by omega
      have hr2 : r < 2 * n - 1 := by omega
      have hlt : (⟨r, hrn⟩ : Fin n) < k := hr
      simp [wExt, w, aExt, hrn, hr2, hlt]
  have h2 : natProd wExt k.val 1 = natProd aExt k.val n := by
    have hk_eq : natProd wExt k.val 1 = wExt k.val * 1 := rfl
    rw [hk_eq, mul_one]
    have hwk : wExt k.val = finProd (innerSlice k a) := by simp [wExt, w, hk]
    rw [hwk, ← finProd_eq_natProd_shift aExt k.val n]
    congr 1
    ext s
    have hks : k.val + s.val < 2 * n - 1 := by have := s.isLt; omega
    simp [innerSlice_def, aExt, hks]
  have h3 : natProd wExt (k.val + 1) (n - 1 - k.val) =
      natProd aExt (k.val + n) (n - 1 - k.val) := by
    refine natProd_congr (k.val + 1) (k.val + n) (n - 1 - k.val) fun i hi ↦ ?_
    have hrn : k.val + 1 + i < n := by omega
    have hlt : ¬ (⟨k.val + 1 + i, hrn⟩ : Fin n) < k := by
      change ¬ (k.val + 1 + i < k.val); omega
    have hne : (⟨k.val + 1 + i, hrn⟩ : Fin n) ≠ k := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h2n : k.val + n + i < 2 * n - 1 := by omega
    have hid : n - 1 + (k.val + 1 + i) = k.val + n + i := by omega
    simp only [wExt, w, aExt, hrn, hlt, hne, h2n, ↓reduceDIte, ↓reduceIte]
    congr 1
    exact Fin.ext hid
  rw [h1, h2, h3]

/-- Zero annihilation for `finProd` when any coordinate equals `0`. -/
lemma finProd_eq_zero_of_eq_zero {R : Type*} [MulZeroOneClass R] :
    ∀ {k : ℕ} {x : Fin k → R} (i : Fin k), x i = 0 → finProd x = 0
  | 0, _, i, _ => Fin.elim0 i
  | k + 1, x, i, hi => by
    rw [finProd_succ]
    refine Fin.cases (fun hi0 ↦ by rw [hi0, zero_mul])
      (fun i' hi' ↦ by rw [finProd_eq_zero_of_eq_zero i' hi', mul_zero]) i hi

/-- Single-slot evaluation for `finProd`: if all coordinates away from `i` are `1`,
`finProd x = x i`. -/
lemma finProd_eq_of_ne_eq_one {R : Type*} [MulZeroOneClass R] :
    ∀ {k : ℕ} {x : Fin k → R} (i : Fin k), (∀ j, j ≠ i → x j = 1) → finProd x = x i
  | 0, _, i, _ => Fin.elim0 i
  | k + 1, x, i, hx => by
    rw [finProd_succ]
    by_cases hi0 : i = 0
    · subst hi0
      have htail : (fun j : Fin k ↦ x j.succ) = fun _ ↦ 1 := by
        ext j; exact hx j.succ (Fin.succ_ne_zero j)
      have hone : ∀ (l : ℕ) (f : Fin l → R), (∀ r, f r = 1) → finProd f = 1 := by
        intro l
        induction l with
        | zero => intros; rfl
        | succ l ih => intro f hf; rw [finProd_succ, hf 0, one_mul, ih _ (fun r ↦ hf _)]
      rw [htail, hone k _ (fun _ ↦ rfl), mul_one]
    · have hi0v : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      obtain ⟨i', hi'⟩ : ∃ i' : Fin k, i = i'.succ :=
        ⟨⟨i.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
      subst hi'
      have h0 : x 0 = 1 := hx 0 (Fin.succ_ne_zero i').symm
      rw [h0, one_mul]
      exact finProd_eq_of_ne_eq_one i' fun j hj ↦ hx j.succ (fun h ↦ hj (Fin.succ_inj.mp h))

/-- Binary distributivity of `finProd` under single-coordinate update `u + v`. -/
lemma finProd_update_add {R : Type*} [Ring R] :
    ∀ {n : ℕ} (x : Fin n → R) (i : Fin n) (u v : R),
      finProd (Function.update x i (u + v)) =
        finProd (Function.update x i u) + finProd (Function.update x i v)
  | 0, _, i, _, _ => Fin.elim0 i
  | n + 1, x, i, u, v => by
    rw [finProd_succ, finProd_succ, finProd_succ]
    refine Fin.cases ?_ ?_ i
    · simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
      exact add_mul u v _
    · intro i'
      have hne0 : (0 : Fin (n + 1)) ≠ i'.succ := (Fin.succ_ne_zero i').symm
      have hupd : ∀ w : R, (fun j : Fin n ↦ Function.update x i'.succ w j.succ) =
          Function.update (fun j ↦ x j.succ) i' w := fun w ↦ by
        ext j
        by_cases hj : j = i'
        · subst hj; simp
        · have hne : j.succ ≠ i'.succ := fun h ↦ hj (Fin.succ_inj.mp h)
          simp [Function.update_of_ne hj, Function.update_of_ne hne]
      rw [Function.update_of_ne hne0, Function.update_of_ne hne0, Function.update_of_ne hne0,
        hupd (u + v), hupd u, hupd v, finProd_update_add (fun j ↦ x j.succ) i' u v, mul_add]

/-- Finite-sum distributivity of `finProd` under single-coordinate update `∑ k, a k`. -/
lemma finProd_update_sum {R : Type*} [Ring R] {n : ℕ} (x : Fin n → R) (i : Fin n) :
    ∀ {m : ℕ} (a : Fin m → R),
      finProd (Function.update x i (∑ k : Fin m, a k)) =
        ∑ k : Fin m, finProd (Function.update x i (a k))
  | 0, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact finProd_eq_zero_of_eq_zero i (Function.update_self i 0 x)
  | m + 1, a => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, finProd_update_add,
      finProd_update_sum x i (fun k ↦ a k.succ)]

/-- Constant-level discrete Krasner $F^{(m,n)}$-hyperring on any ring `R` at level
`t : unitInterval` (`0 < t`), where $f(a_1,\dots,a_m) = \{a_1 + \dots + a_m\}_t$ and
$g(b_1,\dots,b_n) = \{b_1 \cdots b_n\}_t$. -/
@[expose, instance_reducible] noncomputable def DiscreteFHyper {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {R : Type*} [Ring R] (t : unitInterval) (ht : 0 < t) :
    KrasnerFHyperring m n R where
  __ := DiscreteAddFHyper hm t ht
  fhop b := fuzzySetOfSet {finProd b} t
  fhop_ne_bot b := fuzzySetOfSet_ne_bot (Set.singleton_nonempty _) ht
  one_le := by omega
  fhop_assoc i j a := by
    have hterm : ∀ k : Fin n, assocTerm (fun b : Fin n → R ↦ fuzzySetOfSet {finProd b} t) k a =
        fuzzySetOfSet {finProd a} t := fun k ↦ by
      rw [assocTerm_fuzzySetOfSet_singleton t ht (fun b : Fin n → R ↦ finProd b) k a,
        finProd_assocTerm_vec (by omega) k a]
    rw [hterm i, hterm j]
  fhop_singleValued x := by
    rw [supp_fuzzySetOfSet ht]
    exact Set.subsingleton_singleton
  two_le_mul := hn
  hmul_hadd i x a := by
    refine LFuzzySet.ext (funext fun z ↦ ?_)
    rw [eval_def, eval_def]
    simp_rw [LFuzzySet.iSup_apply]
    let lhsArg : Fin n → R := Function.update x i (∑ k : Fin m, a k)
    let rhsArg : Fin m → R := fun k ↦ finProd (Function.update x i (a k))
    have hL : (⨆ b : Fin n → R, ⨆ (_ : ∀ j, b j ∈ supp (Function.update (fun j ↦ crisp {x j}) i
          (fuzzySetOfSet {∑ k, a k} t) j)),
        (fuzzySetOfSet {finProd b} t).memGrade z) =
        (fuzzySetOfSet {finProd lhsArg} t).memGrade z := by
      refine le_antisymm (iSup₂_le fun b hb ↦ ?_) (le_iSup₂_of_le lhsArg (fun j ↦ ?_) le_rfl)
      · have hbeq : b = lhsArg := by
          ext j
          have hbj := hb j
          by_cases hj : j = i
          · subst hj; simpa [lhsArg, supp_fuzzySetOfSet ht] using hbj
          · simpa [lhsArg, Function.update_of_ne hj] using hbj
        rw [hbeq]
      · by_cases hj : j = i
        · subst hj; simp [lhsArg, supp_fuzzySetOfSet ht]
        · simp [lhsArg, Function.update_of_ne hj]
    have hR : (⨆ b : Fin m → R, ⨆ (_ : ∀ k, b k ∈ supp (fuzzySetOfSet
          {finProd (Function.update x i (a k))} t)),
        (fuzzySetOfSet {∑ k, b k} t).memGrade z) =
        (fuzzySetOfSet {∑ k, rhsArg k} t).memGrade z := by
      refine le_antisymm (iSup₂_le fun b hb ↦ ?_) (le_iSup₂_of_le rhsArg (fun k ↦ ?_) le_rfl)
      · have hbeq : b = rhsArg := by
          ext k
          have hbk := hb k
          rwa [supp_fuzzySetOfSet ht, Set.mem_singleton_iff] at hbk
        rw [hbeq]
      · simp [rhsArg, supp_fuzzySetOfSet ht]
    change (⨆ b, ⨆ (_ : ∀ j, b j ∈ supp (Function.update (fun j ↦ crisp {x j}) i
        (fuzzySetOfSet {∑ k, a k} t) j)),
      (fuzzySetOfSet {finProd b} t).memGrade z) = _
    simp only [discreteAddFHyper_hadd]
    rw [hL, hR, finProd_update_sum x i a]
  zero_hmul x i hi := by
    rw [supp_fuzzySetOfSet ht, Set.singleton_eq_singleton_iff]
    exact finProd_eq_zero_of_eq_zero i hi

/-- Constant-level discrete commutative Krasner $F^{(m,n)}$-hyperring on any `CommRing R` at
level `t : unitInterval` (`0 < t`). -/
@[expose, instance_reducible] noncomputable def DiscreteCommFHyper {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) {R : Type*} [CommRing R] (t : unitInterval) (ht : 0 < t) :
    CommKrasnerFHyperring m n R where
  __ := DiscreteFHyper hm hn t ht
  hmul_comm x σ := by
    change fuzzySetOfSet {finProd (x ∘ σ)} t = fuzzySetOfSet {finProd x} t
    rw [finProd_eq_prod, finProd_eq_prod]
    congr 2
    exact Equiv.prod_comp σ x

/-- Hyperaddition in `DiscreteFHyper`. -/
@[simp] lemma discreteFHyper_hadd {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*} [Ring R]
    (t : unitInterval) (ht : 0 < t) (a : Fin m → R) :
    (@CanonicalFHypergroup.hadd m R (DiscreteFHyper hm hn t ht).toCanonicalFHypergroup) a =
      fuzzySetOfSet {∑ i : Fin m, a i} t := rfl

/-- Hypermultiplication in `DiscreteFHyper`. -/
@[simp] lemma discreteFHyper_fhop {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*} [Ring R]
    (t : unitInterval) (ht : 0 < t) (x : Fin n → R) :
    (@FSemihypergroup.fhop n R (DiscreteFHyper hm hn t ht).toFSemihypergroup) x =
      fuzzySetOfSet {finProd x} t := rfl

/-- Zero element in `DiscreteFHyper`. -/
@[simp] lemma discreteFHyper_zero {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*} [Ring R]
    (t : unitInterval) (ht : 0 < t) :
    (@CanonicalFHypergroup.zero m R (DiscreteFHyper hm hn t ht).toCanonicalFHypergroup) =
      (0 : R) := rfl

/-- Additive inverse in `DiscreteFHyper`. -/
@[simp] lemma discreteFHyper_inv {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*} [Ring R]
    (t : unitInterval) (ht : 0 < t) (a : R) :
    (@CanonicalFHypergroup.inv m R (DiscreteFHyper hm hn t ht).toCanonicalFHypergroup) a =
      -a := rfl

/-- `mulVal x = finProd x` in `DiscreteFHyper`. -/
@[simp] lemma discreteFHyper_mulVal {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*} [Ring R]
    (t : unitInterval) (ht : 0 < t) (x : Fin n → R) :
    @FSemigroup.mulVal n R (DiscreteFHyper hm hn t ht).toFSemigroup x = finProd x := by
  have h := @FSemigroup.supp_fhop_eq_singleton n R (DiscreteFHyper hm hn t ht).toFSemigroup x
  change supp (fuzzySetOfSet {finProd x} t) = {_} at h
  rw [supp_fuzzySetOfSet ht, Set.singleton_eq_singleton_iff] at h
  exact h.symm

/-- Over a `CommRing R`, `mulVal x = ∏ i, x i` in `DiscreteCommFHyper`. -/
lemma discreteCommFHyper_mulVal {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*}
    [CommRing R] (t : unitInterval) (ht : 0 < t) (x : Fin n → R) :
    @FSemigroup.mulVal n R (DiscreteCommFHyper hm hn t ht).toFSemigroup x =
      ∏ i : Fin n, x i := by
  have h :=
    @FSemigroup.supp_fhop_eq_singleton n R (DiscreteCommFHyper hm hn t ht).toFSemigroup x
  change supp (fuzzySetOfSet {finProd x} t) = {_} at h
  rw [supp_fuzzySetOfSet ht, Set.singleton_eq_singleton_iff, finProd_eq_prod] at h
  exact h.symm

/-- Multiplicative identity `1` of `R` is a scalar $F$-identity of `DiscreteFHyper`. -/
theorem discreteFHyper_isScalarFId {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {R : Type*} [Ring R]
    (t : unitInterval) (ht : 0 < t) :
    @IsScalarFId m n R (DiscreteFHyper hm hn t ht) (1 : R) := by
  intro a
  rw [discreteFHyper_fhop, supp_fuzzySetOfSet ht, Set.singleton_eq_singleton_iff]
  have h := finProd_eq_of_ne_eq_one (⟨0, by omega⟩ : Fin n) (R := R)
    (x := singleVec (m := n) ⟨0, by omega⟩ a (1 : R)) fun j hj ↦ by
      rw [singleVec_def, Function.update_of_ne hj]
  exact h.trans (by simp)

/-- Nontrivial witness for `CommKrasnerFHyperring`: `ℤ` with ternary addition and multiplication
at level `1` is a nontrivial commutative Krasner $F^{(3,3)}$-hyperring. -/
theorem exists_nontrivial_commKrasnerFHyperring :
    ∃ (R : Type) (_ : Nontrivial R), Nonempty (CommKrasnerFHyperring 3 3 R) :=
  ⟨ℤ, inferInstance, ⟨DiscreteCommFHyper (by omega) (by omega) 1 zero_lt_one⟩⟩

end DiscreteFHyper

end FuzzyHyperstructure
