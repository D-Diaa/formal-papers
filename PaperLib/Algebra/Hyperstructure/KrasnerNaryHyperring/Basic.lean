module

public import PaperLib.Algebra.Hyperstructure.KrasnerHyperring
public import PaperLib.Algebra.Hyperstructure.KrasnerNaryHyperring.Defs

import PaperLib.Algebra.Hyperstructure.KrasnerQuotient
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# Binary Lifts, Arbitrary-Arity `NaryKrasner` Embeddings, and Products

Building on the typeclass hierarchy and `mul₂` calculus in
`PaperLib.Algebra.Hyperstructure.KrasnerNaryHyperring.Defs`, this module develops the canonical
bridges from binary Krasner hyperrings, arbitrary-arity extensions, and Cartesian products:

1. **Binary `(2, 2)` lifts (`KrasnerNaryBinary`)**: canonical translations from
   `AddCanonicalHypergroup` to `CanonicalNaryHypergroup 2` and from `CommKrasnerHyperring` to
   `CommKrasnerNaryHyperring 2 2`, exposed as scoped instances under `KrasnerNaryBinary` to avoid
   typeclass diamonds against higher-arity embeddings.
2. **Arbitrary-arity lifts `NaryKrasner m n R`**: for any `CommKrasnerHyperring R` and any
   `m, n ≥ 2`, equips the wrapper `NaryKrasner m n R` with $m$-ary hyperaddition via `haddList` and
   $n$-ary multiplication via `List.prod`, yielding genuine `CommKrasnerNaryHyperring m n`
   instances in arbitrary arity.
3. **Direct products `H₁ × H₂`**: pointwise `CanonicalNaryHypergroup m (H₁ × H₂)` and
   `CommKrasnerNaryHyperring m n (H₁ × H₂)` instances together with coordinatewise evaluation
   lemmas for `haddN`, `mulN`, `mul₂`, and `mul₂Pow`.
4. **Multivalued higher-arity witnesses**: concrete nontrivial examples in arities `(3, 2)` and
   `(2, 3)` built over `NatSignHyper` and `KrasnerQuotient (⊤ : Subgroup ℚˣ)`.

## Main declarations

- `toCanonicalNaryHypergroup`, `toCommKrasnerNaryHyperring`: binary-to-$(2,2)$ lifts and scoped
  `KrasnerNaryBinary` instances.
- `NaryKrasner`, `NaryKrasner.instCanonicalNaryHypergroup`,
  `NaryKrasner.instCommKrasnerNaryHyperring`, `NaryKrasner.mul₂_eq`: arbitrary-arity Krasner
  $(m,n)$-hyperring lift of any commutative Krasner hyperring.
- `instCanonicalNaryHypergroupProd`, `instCommKrasnerNaryHyperringProd`, `prod_mem_haddN_iff`,
  `prod_mulN_eq`, `prod_mul₂_eq`, `prod_mul₂Pow_eq`: product instances and coordinatewise calculus.
- `exists_commKrasnerNaryHyperring_of_three_two`, `exists_commKrasnerNaryHyperring_of_two_three`:
  nontrivial genuinely multivalued witnesses in arities `(3, 2)` and `(2, 3)`.

## References

- S. Mirvakili and B. Davvaz, *Relations on Krasner $(m, n)$-hyperrings*, European J. Combin.
  **31** (2010), no. 3, 790–802, `doi:10.1016/j.ejc.2009.07.006`.
- B. Davvaz, *Polygroup Theory and Related Systems*, World Scientific, 2012,
  `doi:10.1142/8593`.
- M. Krasner, *A class of hyperrings and hyperfields*, Int. J. Math. Math. Sci. **6** (1983),
  no. 2, 307–311, `doi:10.1155/s0161171283000265`.
- P. Corsini and V. Leoreanu, *Applications of Hyperstructure Theory*, Springer, 2003,
  `doi:10.1007/978-1-4757-3714-1`.
-/

public section

namespace PaperLib.KrasnerNaryHyperring

open NaryHyperop

private lemma haddLeft_zero {H : Type*} [Polygroup H] (B : Set H) : haddLeft (0 : H) B = B := by
  ext z; simp

private lemma haddRight_zero {H : Type*} [Polygroup H] (A : Set H) : haddRight A (0 : H) = A := by
  ext z; simp

private lemma haddList_nonempty {H : Type*} [Polygroup H] (l : List H) :
    (haddList l).Nonempty := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x, by simp⟩
    | cons y ys =>
      rcases ih with ⟨u, hu⟩
      rcases Polygroup.hadd_nonempty x u with ⟨z, hz⟩
      exact ⟨z, by rw [haddList_cons_cons, mem_haddLeft_iff]; exact ⟨u, hu, hz⟩⟩

private lemma haddList_append {H : Type*} [Polygroup H] (l₁ l₂ : List H) :
    haddList (l₁ ++ l₂) = haddSet (haddList l₁) (haddList l₂) :=
  match l₁ with
  | [] => by simp [haddLeft_zero]
  | x :: xs => by
    rw [List.cons_append, Polygroup.haddList_cons, Polygroup.haddList_cons,
      haddList_append xs l₂, ← haddSet_singleton_left, ← haddSet_singleton_left,
      AddMartyHypergroup.haddSet_assoc]

private lemma haddList_perm {H : Type*} [AddCanonicalHypergroup H] {l₁ l₂ : List H}
    (h : l₁.Perm l₂) : haddList l₁ = haddList l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [Polygroup.haddList_cons, Polygroup.haddList_cons, ih]
  | swap x y l =>
    rw [Polygroup.haddList_cons, Polygroup.haddList_cons, Polygroup.haddList_cons,
      Polygroup.haddList_cons, ← haddSet_singleton_left, ← haddSet_singleton_left,
      ← haddSet_singleton_left, ← haddSet_singleton_left, ← AddMartyHypergroup.haddSet_assoc,
      AddCanonicalHypergroup.haddSet_comm {y} {x}, AddMartyHypergroup.haddSet_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma perm_finRange_comp {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    ((List.finRange k).map σ).Perm (List.finRange k) := by
  refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange k).map σ.injective)
    (List.nodup_finRange k)).2 fun i ↦ ?_
  simp only [List.mem_map, List.mem_finRange, true_and]
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨σ.symm i, σ.apply_symm_apply i⟩⟩

private lemma haddSet_iUnion_singleton {H : Type*} [HyperAdd H] (A S B : Set H) :
    (⋃ z ∈ S, haddSet (haddSet A {z}) B) = haddSet (haddSet A S) B := by
  ext w
  simp only [Set.mem_iUnion, mem_haddSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, hz, u, ⟨a, ha, z', hzz, hu⟩, b, hb, hw⟩
    rw [hzz] at hu
    exact ⟨u, ⟨a, ha, z, hz, hu⟩, b, hb, hw⟩
  · rintro ⟨u, ⟨a, ha, z, hz, hu⟩, b, hb, hw⟩
    exact ⟨z, hz, u, ⟨a, ha, z, rfl, hu⟩, b, hb, hw⟩

/-! ### Section 1: Binary-to-`(2, 2)` Lifts (`KrasnerNaryBinary`) -/

section BinaryLift

/-- Canonical `CanonicalNaryHypergroup 2 H` induced by a binary `AddCanonicalHypergroup H`. -/
@[expose, instance_reducible]
def toCanonicalNaryHypergroup (H : Type*) [AddCanonicalHypergroup H] :
    CanonicalNaryHypergroup 2 H where
  haddN x := HyperAdd.hadd (x 0) (x 1)
  two_le := le_refl 2
  haddN_nonempty x := Polygroup.hadd_nonempty (x 0) (x 1)
  haddN_assoc i j y := by
    fin_cases i <;> fin_cases j
    · rfl
    · change haddRight (HyperAdd.hadd (y 0) (y 1)) (y 2) =
          haddLeft (y 0) (HyperAdd.hadd (y 1) (y 2))
      exact Polygroup.hadd_assoc (y 0) (y 1) (y 2)
    · change haddLeft (y 0) (HyperAdd.hadd (y 1) (y 2)) =
          haddRight (HyperAdd.hadd (y 0) (y 1)) (y 2)
      exact (Polygroup.hadd_assoc (y 0) (y 1) (y 2)).symm
    · rfl
  haddN_comm σ x := by
    change HyperAdd.hadd (x (σ 0)) (x (σ 1)) = HyperAdd.hadd (x 0) (x 1)
    rcases (by omega : (σ 0).1 = 0 ∨ (σ 0).1 = 1) with h0 | h0 <;>
      rcases (by omega : (σ 1).1 = 0 ∨ (σ 1).1 = 1) with h1 | h1
    · exact absurd (σ.injective (Fin.ext (h0.trans h1.symm))) (by decide)
    · rw [show σ 0 = 0 from Fin.ext h0, show σ 1 = 1 from Fin.ext h1]
    · rw [show σ 0 = 1 from Fin.ext h0, show σ 1 = 0 from Fin.ext h1,
        AddCanonicalHypergroup.hadd_comm]
    · exact absurd (σ.injective (Fin.ext (h0.trans h1.symm))) (by decide)
  haddN_zero a := by
    simp [Polygroup.hadd_zero]
  neg_zero' := Polygroup.neg_zero
  zero_mem_haddN_neg a := by
    simpa only [pairTuple_apply, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] using
      Polygroup.zero_mem_hadd_neg a
  eq_neg_of_zero_mem_haddN {a b} h := by
    change (0 : H) ∈ HyperAdd.hadd (pairTuple (k := 2) a b (0 : H) 0)
      (pairTuple (k := 2) a b (0 : H) 1) at h
    simpa only [pairTuple_apply, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
      Polygroup.zero_mem_hadd_iff] using h
  mem_haddN_rev {a} {x} hx i := by
    fin_cases i
    · change x 0 ∈ HyperAdd.hadd (Function.update (fun j : Fin 2 ↦ -x j) 0 a 0)
        (Function.update (fun j : Fin 2 ↦ -x j) 0 a 1)
      simpa only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        using (Polygroup.mem_hadd_rev hx).1
    · change x 1 ∈ HyperAdd.hadd (Function.update (fun j : Fin 2 ↦ -x j) 1 a 0)
        (Function.update (fun j : Fin 2 ↦ -x j) 1 a 1)
      simpa only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        using (Polygroup.mem_hadd_rev hx).2

/-- Canonical `CommKrasnerNaryHyperring 2 2 R` induced by a binary `CommKrasnerHyperring R`. -/
@[expose, instance_reducible]
def toCommKrasnerNaryHyperring (R : Type*) [CommKrasnerHyperring R] :
    CommKrasnerNaryHyperring 2 2 R where
  toCanonicalNaryHypergroup := toCanonicalNaryHypergroup R
  mulN x := x 0 * x 1
  two_le_n := le_refl 2
  mulN_assoc i j y := by
    fin_cases i <;> fin_cases j <;>
      simp only [mulNAt_def, innerSlice_apply, outerSlice_apply, Fin.val_zero, Fin.val_one,
        Nat.add_zero, Nat.lt_irrefl, ↓reduceDIte, Nat.not_lt_zero, zero_lt_one,
        Nat.add_one_sub_one]
    · exact mul_assoc (y 0) (y 1) (y 2)
    · exact (mul_assoc (y 0) (y 1) (y 2)).symm
  mulN_comm σ x := by
    change x (σ 0) * x (σ 1) = x 0 * x 1
    rcases (by omega : (σ 0).1 = 0 ∨ (σ 0).1 = 1) with h0 | h0 <;>
      rcases (by omega : (σ 1).1 = 0 ∨ (σ 1).1 = 1) with h1 | h1
    · exact absurd (σ.injective (Fin.ext (h0.trans h1.symm))) (by decide)
    · rw [show σ 0 = 0 from Fin.ext h0, show σ 1 = 1 from Fin.ext h1]
    · rw [show σ 0 = 1 from Fin.ext h0, show σ 1 = 0 from Fin.ext h1, mul_comm]
    · exact absurd (σ.injective (Fin.ext (h0.trans h1.symm))) (by decide)
  mulN_haddN i a x := by
    fin_cases i
    · change (fun u ↦ Function.update a 0 u 0 * Function.update a 0 u 1) ''
          HyperAdd.hadd (x 0) (x 1) =
        HyperAdd.hadd (Function.update a 0 (x 0) 0 * Function.update a 0 (x 0) 1)
          (Function.update a 0 (x 1) 0 * Function.update a 0 (x 1) 1)
      simpa only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        using NonUnitalKrasnerHyperring.hadd_mul (x 0) (x 1) (a 1)
    · change (fun u ↦ Function.update a 1 u 0 * Function.update a 1 u 1) ''
          HyperAdd.hadd (x 0) (x 1) =
        HyperAdd.hadd (Function.update a 1 (x 0) 0 * Function.update a 1 (x 0) 1)
          (Function.update a 1 (x 1) 0 * Function.update a 1 (x 1) 1)
      simpa only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        using NonUnitalKrasnerHyperring.mul_hadd (a 0) (x 0) (x 1)
  mulN_zero i a ha := by
    fin_cases i
    · have h0 : a 0 = 0 := ha; change a 0 * a 1 = 0; rw [h0, zero_mul]
    · have h1 : a 1 = 0 := ha; change a 0 * a 1 = 0; rw [h1, mul_zero]
  mulN_one a := by
    simp [mul_one]

namespace KrasnerNaryBinary

/-- Scoped `(2)` canonical hypergroup instance from `AddCanonicalHypergroup`. -/
scoped instance instCanonicalNaryHypergroup {H : Type*}
    [AddCanonicalHypergroup H] : CanonicalNaryHypergroup 2 H :=
  toCanonicalNaryHypergroup H

/-- Scoped `(2, 2)` commutative Krasner hyperring instance from `CommKrasnerHyperring`. -/
scoped instance instCommKrasnerNaryHyperring {R : Type*}
    [CommKrasnerHyperring R] : CommKrasnerNaryHyperring 2 2 R :=
  toCommKrasnerNaryHyperring R

/-- Under `KrasnerNaryBinary`, `haddN x` agrees with binary `HyperAdd.hadd (x 0) (x 1)`. -/
@[simp] theorem haddN_eq {H : Type*} [AddCanonicalHypergroup H] (x : Fin 2 → H) :
    @HyperAddN.haddN 2 H (instCanonicalNaryHypergroup.toHyperAddN) x =
      HyperAdd.hadd (x 0) (x 1) := rfl

/-- Under `KrasnerNaryBinary`, `mulN x` agrees with binary multiplication `x 0 * x 1`. -/
@[simp] theorem mulN_eq {R : Type*} [CommKrasnerHyperring R] (x : Fin 2 → R) :
    @HyperMulN.mulN 2 R (instCommKrasnerNaryHyperring.toHyperMulN) x = x 0 * x 1 := rfl

/-- Under `KrasnerNaryBinary`, the induced `mul₂` coincides definitionally with `*`. -/
@[simp] theorem mul₂_eq {R : Type*} [CommKrasnerHyperring R] (a b : R) :
    @CommKrasnerNaryHyperring.mul₂ 2 2 R _ _ _ instCommKrasnerNaryHyperring a b = a * b := by
  change pairTuple (k := 2) a b (1 : R) 0 * pairTuple (k := 2) a b (1 : R) 1 = a * b
  simp

/-- Under `KrasnerNaryBinary`, `mul₂Pow a t` agrees with ordinary power `a ^ t`. -/
@[simp] theorem mul₂Pow_eq {R : Type*} [CommKrasnerHyperring R] (a : R) (t : ℕ) :
    @CommKrasnerNaryHyperring.mul₂Pow 2 2 R _ _ _ instCommKrasnerNaryHyperring a t = a ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    change @CommKrasnerNaryHyperring.mul₂ 2 2 R _ _ _ instCommKrasnerNaryHyperring a
      (@CommKrasnerNaryHyperring.mul₂Pow 2 2 R _ _ _ instCommKrasnerNaryHyperring a t) =
        a ^ (t + 1)
    rw [mul₂_eq, ih, pow_succ']

end KrasnerNaryBinary

end BinaryLift

/-! ### Section 2: Arbitrary-Arity Lift `NaryKrasner m n R` -/

/-- Type wrapper equipping a binary hyperstructure `R` with $m$-ary hyperaddition via `haddList`
and $n$-ary multiplication via `List.prod`. -/
@[ext] structure NaryKrasner (m n : ℕ) (R : Type*) where
  /-- Underlying element of `R`. -/
  val : R

namespace NaryKrasner

section Basic
variable {m n : ℕ} {R : Type*}

/-- Canonical bijection `R ≃ NaryKrasner m n R`. -/
@[expose] def equiv : R ≃ NaryKrasner m n R :=
  ⟨NaryKrasner.mk, NaryKrasner.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `NaryKrasner.equiv`. -/
@[simp, grind =] theorem equiv_apply (a : R) : (equiv (m := m) (n := n) a) = ⟨a⟩ := rfl

/-- Inverse evaluation of `NaryKrasner.equiv`. -/
@[simp, grind =] theorem equiv_symm_apply (x : NaryKrasner m n R) : equiv.symm x = x.val := rfl

/-- `NaryKrasner m n R` inherits nontriviality from `R`. -/
@[expose]
instance instNontrivial [Nontrivial R] : Nontrivial (NaryKrasner m n R) := equiv.symm.nontrivial

/-- Zero element on `NaryKrasner m n R`. -/
instance instZero [Zero R] : Zero (NaryKrasner m n R) := ⟨⟨0⟩⟩

/-- Multiplicative identity on `NaryKrasner m n R`. -/
instance instOne [One R] : One (NaryKrasner m n R) := ⟨⟨1⟩⟩

/-- Additive negation on `NaryKrasner m n R`. -/
instance instNeg [Neg R] : Neg (NaryKrasner m n R) := ⟨fun x ↦ ⟨-x.val⟩⟩

@[simp, grind =] theorem val_zero [Zero R] : (0 : NaryKrasner m n R).val = 0 := rfl

@[simp, grind =] theorem val_one [One R] : (1 : NaryKrasner m n R).val = 1 := rfl

@[simp, grind =] theorem val_neg [Neg R] (x : NaryKrasner m n R) : (-x).val = -x.val := rfl

@[simp, grind =] theorem mk_zero [Zero R] : (⟨0⟩ : NaryKrasner m n R) = 0 := rfl

@[simp, grind =] theorem mk_one [One R] : (⟨1⟩ : NaryKrasner m n R) = 1 := rfl

@[simp, grind =] theorem mk_neg [Neg R] (a : R) : (⟨-a⟩ : NaryKrasner m n R) = -⟨a⟩ := rfl

/-- $m$-ary hyperaddition on `NaryKrasner m n R` induced by `haddList`. -/
@[instance_reducible]
instance instHyperAddN [HyperAdd R] [Zero R] : HyperAddN m (NaryKrasner m n R) where
  haddN x := NaryKrasner.mk '' haddList (List.ofFn fun i : Fin m ↦ (x i).val)

/-- $n$-ary multiplication on `NaryKrasner m n R` induced by `List.prod`. -/
@[instance_reducible]
instance instHyperMulN [Mul R] [One R] : HyperMulN n (NaryKrasner m n R) where
  mulN x := ⟨(List.ofFn fun i : Fin n ↦ (x i).val).prod⟩

/-- Membership in `haddN x` on `NaryKrasner m n R`. -/
@[simp, grind =] theorem mem_haddN_iff [HyperAdd R] [Zero R]
    {x : Fin m → NaryKrasner m n R} {z : NaryKrasner m n R} :
    z ∈ HyperAddN.haddN x ↔ z.val ∈ haddList (List.ofFn fun i : Fin m ↦ (x i).val) := by
  change z ∈ NaryKrasner.mk '' haddList (List.ofFn fun i : Fin m ↦ (x i).val) ↔ _
  simp only [Set.mem_image]
  exact ⟨fun ⟨_, hw, hwz⟩ ↦ hwz ▸ hw, fun hz ↦ ⟨z.val, hz, rfl⟩⟩

/-- Value of `mulN x` on `NaryKrasner m n R`. -/
@[simp, grind =] theorem val_mulN [Mul R] [One R] (x : Fin n → NaryKrasner m n R) :
    (HyperMulN.mulN x).val = (List.ofFn fun i : Fin n ↦ (x i).val).prod := rfl

end Basic

section Algebra

lemma list_ofFn_slice {k : ℕ} {α : Type*} (hk : 2 ≤ k) (i : Fin k)
    (y : Fin (k + k - 1) → α) :
    List.ofFn y =
      List.ofFn (fun s : Fin i.1 ↦ y ⟨s.1, by omega⟩) ++
        List.ofFn (innerSlice hk i y) ++
        List.ofFn (fun s : Fin (k - 1 - i.1) ↦ y ⟨i.1 + k + s.1, by omega⟩) := by
  have hi := i.isLt
  apply List.ext_getElem
  · simp; omega
  · intro t h1 h2
    rw [List.getElem_ofFn]
    by_cases ht1 : t < i.1
    · have hlen1 : t < (List.ofFn (fun s : Fin i.1 ↦ y ⟨s.1, by omega⟩) ++
          List.ofFn (innerSlice hk i y)).length := by simp; omega
      rw [List.getElem_append_left hlen1,
        List.getElem_append_left (by simp only [List.length_ofFn]; exact ht1), List.getElem_ofFn]
    · by_cases ht2 : t < i.1 + k
      · have hlen1 : t < (List.ofFn (fun s : Fin i.1 ↦ y ⟨s.1, by omega⟩) ++
            List.ofFn (innerSlice hk i y)).length := by simp; omega
        have hlen2 : (List.ofFn (fun s : Fin i.1 ↦ y ⟨s.1, by omega⟩)).length ≤ t := by
          simp; omega
        rw [List.getElem_append_left hlen1, List.getElem_append_right hlen2, List.getElem_ofFn,
          innerSlice_apply]
        exact congrArg y (Fin.ext (by simp only [List.length_ofFn]; omega))
      · have hlen1 : (List.ofFn (fun s : Fin i.1 ↦ y ⟨s.1, by omega⟩) ++
            List.ofFn (innerSlice hk i y)).length ≤ t := by simp; omega
        rw [List.getElem_append_right hlen1, List.getElem_ofFn]
        exact congrArg y (Fin.ext (by
          simp only [List.length_append, List.length_ofFn]; omega))

lemma list_ofFn_outerSlice {k : ℕ} {α : Type*} (hk : 2 ≤ k) (i : Fin k)
    (y : Fin (k + k - 1) → α) (z : α) :
    List.ofFn (outerSlice hk i y z) =
      List.ofFn (fun s : Fin i.1 ↦ y ⟨s.1, by omega⟩) ++ [z] ++
        List.ofFn (fun s : Fin (k - 1 - i.1) ↦ y ⟨i.1 + k + s.1, by omega⟩) := by
  have hi := i.isLt
  apply List.ext_getElem
  · simp; omega
  · intro t h1 h2
    rw [List.getElem_ofFn, outerSlice_apply]
    by_cases ht1 : t < i.1
    · have hlen1 : t < (List.ofFn (fun s : Fin i.1 ↦ y ⟨s.1, by omega⟩) ++ [z]).length := by
        simp; omega
      rw [List.getElem_append_left hlen1,
        List.getElem_append_left (by simp only [List.length_ofFn]; exact ht1), List.getElem_ofFn]
      simp [ht1]
    · by_cases ht2 : t = i.1
      · have hlen1 : t < (List.ofFn (fun s : Fin i.1 ↦ y ⟨s.1, by omega⟩) ++ [z]).length := by
          simp; omega
        have hlen2 : (List.ofFn (fun s : Fin i.1 ↦ y ⟨s.1, by omega⟩)).length ≤ t := by
          simp; omega
        rw [List.getElem_append_left hlen1, List.getElem_append_right hlen2]
        have hlen : (List.ofFn (fun s : Fin i.1 ↦ y ⟨s.1, by omega⟩)).length = i.1 := by simp
        simp [ht2, hlen]
      · have hlen1 : (List.ofFn (fun s : Fin i.1 ↦ y ⟨s.1, by omega⟩) ++ [z]).length ≤ t := by
          simp; omega
        rw [List.getElem_append_right hlen1, List.getElem_ofFn]
        simp only [List.length_append, List.length_ofFn, List.length_singleton]
        simp only [ht1, ↓reduceDIte, ht2]
        exact congrArg y (Fin.ext (by dsimp; omega))

/-- Canonical $m$-ary hypergroup instance on `NaryKrasner m n H` for `2 ≤ m`. -/
@[instance_reducible]
instance instCanonicalNaryHypergroup {m n : ℕ} {H : Type*} [AddCanonicalHypergroup H]
    [Fact (2 ≤ m)] : CanonicalNaryHypergroup m (NaryKrasner m n H) where
  toHyperAddN := instHyperAddN
  two_le := Fact.out
  haddN_nonempty x := by
    rcases haddList_nonempty (List.ofFn fun i : Fin m ↦ (x i).val) with ⟨w, hw⟩
    exact ⟨⟨w⟩, mem_haddN_iff.mpr hw⟩
  haddN_assoc i j y := by
    have hm : 2 ≤ m := Fact.out
    have hAt : ∀ (k : Fin m),
        haddNAt hm k y = NaryKrasner.mk '' haddList (List.ofFn fun s ↦ (y s).val) := by
      intro k
      ext w
      simp only [mem_haddNAt_iff, mem_haddN_iff, Set.mem_image]
      constructor
      · rintro ⟨z, hz, hw⟩
        have houter : (List.ofFn fun s ↦ (outerSlice hm k y z s).val) =
            List.ofFn (fun s : Fin k.1 ↦ (y ⟨s.1, by omega⟩).val) ++ [z.val] ++
              List.ofFn (fun s : Fin (m - 1 - k.1) ↦ (y ⟨k.1 + m + s.1, by omega⟩).val) := by
          have h := congrArg (List.map NaryKrasner.val) (list_ofFn_outerSlice hm k y z)
          simpa only [List.map_ofFn, List.map_append, List.map_cons, List.map_nil,
            Function.comp_def] using h
        rw [houter, haddList_append, haddList_append,
          haddList_singleton] at hw
        have hU : w.val ∈ haddSet (haddSet
            (haddList (List.ofFn fun s : Fin k.1 ↦ (y ⟨s.1, by omega⟩).val))
            (haddList (List.ofFn fun t : Fin m ↦ (innerSlice hm k y t).val)))
            (haddList (List.ofFn fun s : Fin (m - 1 - k.1) ↦
              (y ⟨k.1 + m + s.1, by omega⟩).val)) := by
          rw [← haddSet_iUnion_singleton]
          exact Set.mem_iUnion₂.mpr ⟨z.val, hz, hw⟩
        rw [← haddList_append, ← haddList_append] at hU
        have hslice := congrArg (List.map NaryKrasner.val) (list_ofFn_slice hm k y)
        simp only [List.map_ofFn, List.map_append, Function.comp_def] at hslice
        rw [← hslice] at hU
        exact ⟨w.val, hU, rfl⟩
      · rintro ⟨w', hw', rfl⟩
        have hslice := congrArg (List.map NaryKrasner.val) (list_ofFn_slice hm k y)
        simp only [List.map_ofFn, List.map_append, Function.comp_def] at hslice
        rw [hslice, haddList_append, haddList_append,
          ← haddSet_iUnion_singleton] at hw'
        rcases Set.mem_iUnion₂.mp hw' with ⟨z', hz', hmem⟩
        refine ⟨⟨z'⟩, hz', ?_⟩
        have houter : (List.ofFn fun s ↦ (outerSlice hm k y ⟨z'⟩ s).val) =
            List.ofFn (fun s : Fin k.1 ↦ (y ⟨s.1, by omega⟩).val) ++ [z'] ++
              List.ofFn (fun s : Fin (m - 1 - k.1) ↦ (y ⟨k.1 + m + s.1, by omega⟩).val) := by
          have h := congrArg (List.map NaryKrasner.val) (list_ofFn_outerSlice hm k y ⟨z'⟩)
          simpa only [List.map_ofFn, List.map_append, List.map_cons, List.map_nil,
            Function.comp_def] using h
        rwa [houter, haddList_append, haddList_append,
          haddList_singleton]
    rw [hAt i, hAt j]
  haddN_comm σ x := by
    ext z
    simp only [mem_haddN_iff, Function.comp_apply]
    have hp : (List.ofFn fun i : Fin m ↦ (x (σ i)).val).Perm
        (List.ofFn fun i : Fin m ↦ (x i).val) := by
      simpa only [List.ofFn_eq_map, List.map_map, Function.comp_def] using
        (perm_finRange_comp σ).map (fun i ↦ (x i).val)
    rw [haddList_perm hp]
  haddN_zero a := by
    have hm : 2 ≤ m := Fact.out
    ext z
    simp only [mem_haddN_iff, Set.mem_singleton_iff, NaryKrasner.ext_iff]
    have hof : (List.ofFn fun i : Fin m ↦ (repPrefix (k := m) 1 a (0 : NaryKrasner m n H) i).val) =
        a.val :: List.replicate (m - 1) (0 : H) := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        rw [List.getElem_ofFn, repPrefix_apply]
        cases i with
        | zero => simp
        | succ k => simp [List.getElem_replicate]
    rw [hof]
    have hrep0 : ∀ r : ℕ, haddList (List.replicate r (0 : H)) = {0} := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih => rw [List.replicate_succ, Polygroup.haddList_cons, ih, haddLeft_singleton,
          Polygroup.zero_hadd]
    rw [Polygroup.haddList_cons, hrep0 (m - 1), haddLeft_singleton, Polygroup.hadd_zero,
      Set.mem_singleton_iff]
  neg_zero' := NaryKrasner.ext Polygroup.neg_zero
  zero_mem_haddN_neg a := by
    have hm : 2 ≤ m := Fact.out
    rw [mem_haddN_iff]
    have hof : (List.ofFn fun i : Fin m ↦
          (pairTuple (k := m) a (-a) (0 : NaryKrasner m n H) i).val) =
        [a.val, -a.val] ++ List.replicate (m - 2) (0 : H) := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        rw [List.getElem_ofFn, pairTuple_apply]
        cases i with
        | zero => simp
        | succ k =>
          cases k with
          | zero => simp
          | succ k => simp [List.getElem_replicate]
    have hrep0 : ∀ r : ℕ, haddList (List.replicate r (0 : H)) = {0} := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih => rw [List.replicate_succ, Polygroup.haddList_cons, ih, haddLeft_singleton,
          Polygroup.zero_hadd]
    rw [hof, haddList_append, hrep0 (m - 2), haddSet_singleton_right,
      haddRight_zero]
    change (0 : H) ∈ haddLeft a.val (haddList [-a.val])
    rw [haddList_singleton, haddLeft_singleton]
    exact Polygroup.zero_mem_hadd_neg a.val
  eq_neg_of_zero_mem_haddN {a b} h := by
    have hm : 2 ≤ m := Fact.out
    rw [mem_haddN_iff] at h
    have hof : (List.ofFn fun i : Fin m ↦
          (pairTuple (k := m) a b (0 : NaryKrasner m n H) i).val) =
        [a.val, b.val] ++ List.replicate (m - 2) (0 : H) := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        rw [List.getElem_ofFn, pairTuple_apply]
        cases i with
        | zero => simp
        | succ k =>
          cases k with
          | zero => simp
          | succ k => simp [List.getElem_replicate]
    have hrep0 : ∀ r : ℕ, haddList (List.replicate r (0 : H)) = {0} := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih => rw [List.replicate_succ, Polygroup.haddList_cons, ih, haddLeft_singleton,
          Polygroup.zero_hadd]
    rw [hof, haddList_append, hrep0 (m - 2), haddSet_singleton_right,
      haddRight_zero] at h
    change (0 : H) ∈ haddLeft a.val (haddList [b.val]) at h
    rw [haddList_singleton, haddLeft_singleton, Polygroup.zero_mem_hadd_iff] at h
    exact NaryKrasner.ext h
  mem_haddN_rev {a} {x} hx i := by
    have hm : 2 ≤ m := Fact.out
    rw [mem_haddN_iff] at hx ⊢
    let i₀ : Fin m := ⟨0, by omega⟩
    let σ : Equiv.Perm (Fin m) := Equiv.swap i₀ i
    have hx' : a.val ∈ haddList (List.ofFn fun j : Fin m ↦ (x (σ j)).val) := by
      have hp : (List.ofFn fun j : Fin m ↦ (x (σ j)).val).Perm
          (List.ofFn fun j : Fin m ↦ (x j).val) := by
        simpa only [List.ofFn_eq_map, List.map_map, Function.comp_def] using
          (perm_finRange_comp σ).map (fun j ↦ (x j).val)
      rwa [haddList_perm hp]
    let tail : List H := List.ofFn fun j : Fin (m - 1) ↦ (x (σ ⟨j.1 + 1, by omega⟩)).val
    have hof1 : (List.ofFn fun j : Fin m ↦ (x (σ j)).val) = (x i).val :: tail := by
      apply List.ext_getElem
      · simp [tail]; omega
      · intro k h1 h2
        rw [List.getElem_ofFn]
        cases k with
        | zero => simp [σ, i₀]
        | succ k => simp only [List.getElem_cons_succ, tail, List.getElem_ofFn]
    have hof2 : (List.ofFn fun j : Fin m ↦
          ((Function.update (fun k ↦ -x k) i a) (σ j)).val) =
        a.val :: tail.map (- ·) := by
      apply List.ext_getElem
      · simp [tail]; omega
      · intro k h1 h2
        rw [List.getElem_ofFn]
        cases k with
        | zero => simp [σ, i₀]
        | succ k =>
          simp only [List.getElem_cons_succ, List.getElem_map, tail, List.getElem_ofFn]
          have hne : σ ⟨k + 1, by simp only [List.length_ofFn] at h1; exact h1⟩ ≠ i := by
            intro h
            have h0 := σ.injective (h.trans (Equiv.swap_apply_left i₀ i).symm)
            have hval := congrArg Fin.val h0
            simp [i₀] at hval
          simp [Function.update_of_ne hne]
    have hperm2 : (List.ofFn fun j : Fin m ↦
          ((Function.update (fun k ↦ -x k) i a) (σ j)).val).Perm
        (List.ofFn fun j : Fin m ↦ (Function.update (fun k ↦ -x k) i a j).val) := by
      simpa only [List.ofFn_eq_map, List.map_map, Function.comp_def] using
        (perm_finRange_comp σ).map
          (fun j ↦ (Function.update (fun k ↦ -x k) i a j).val)
    rw [← haddList_perm hperm2, hof2, Polygroup.haddList_cons, mem_haddLeft_iff]
    rw [hof1, Polygroup.haddList_cons, mem_haddLeft_iff] at hx'
    rcases hx' with ⟨s, hs, has⟩
    refine ⟨-s, ?_, (Polygroup.mem_hadd_rev has).1⟩
    rw [← AddCanonicalHypergroup.image_neg_haddList]
    exact ⟨s, hs, rfl⟩

/-- Commutative Krasner $(m, n)$-hyperring instance on `NaryKrasner m n R` for `2 ≤ m, 2 ≤ n`. -/
@[instance_reducible]
instance instCommKrasnerNaryHyperring {m n : ℕ} {R : Type*} [CommKrasnerHyperring R]
    [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    CommKrasnerNaryHyperring m n (NaryKrasner m n R) where
  toCanonicalNaryHypergroup := instCanonicalNaryHypergroup
  toHyperMulN := instHyperMulN
  two_le_n := Fact.out
  mulN_assoc i j y := by
    have hn : 2 ≤ n := Fact.out
    have hAt : ∀ (k : Fin n),
        mulNAt hn k y = ⟨(List.ofFn fun s ↦ (y s).val).prod⟩ := by
      intro k
      apply NaryKrasner.ext
      rw [mulNAt_def, val_mulN]
      have houter : (List.ofFn fun s ↦
            (outerSlice hn k y (HyperMulN.mulN (innerSlice hn k y)) s).val) =
          List.ofFn (fun s : Fin k.1 ↦ (y ⟨s.1, by omega⟩).val) ++
            [(HyperMulN.mulN (innerSlice hn k y)).val] ++
            List.ofFn (fun s : Fin (n - 1 - k.1) ↦ (y ⟨k.1 + n + s.1, by omega⟩).val) := by
        have h := congrArg (List.map NaryKrasner.val)
          (list_ofFn_outerSlice hn k y (HyperMulN.mulN (innerSlice hn k y)))
        simpa only [List.map_ofFn, List.map_append, List.map_cons, List.map_nil,
          Function.comp_def] using h
      have hslice := congrArg (List.map NaryKrasner.val) (list_ofFn_slice hn k y)
      simp only [List.map_ofFn, List.map_append, Function.comp_def] at hslice
      rw [houter, List.prod_append, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
        val_mulN, ← List.prod_append, ← List.prod_append, ← hslice]
    rw [hAt i, hAt j]
  mulN_comm σ x := by
    apply NaryKrasner.ext
    simp only [val_mulN]
    have hp : (List.ofFn fun i : Fin n ↦ (x (σ i)).val).Perm
        (List.ofFn fun i : Fin n ↦ (x i).val) := by
      simpa only [List.ofFn_eq_map, List.map_map, Function.comp_def] using
        (perm_finRange_comp σ).map (fun i ↦ (x i).val)
    exact hp.prod_eq
  mulN_haddN i a x := by
    have hn : 2 ≤ n := Fact.out
    let i₀ : Fin n := ⟨0, by omega⟩
    let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ i
    let rest : R := (List.ofFn fun j : Fin (n - 1) ↦ (a (σ ⟨j.1 + 1, by omega⟩)).val).prod
    have hprod : ∀ u : NaryKrasner m n R,
        (HyperMulN.mulN (Function.update a i u)).val = u.val * rest := by
      intro u
      have hp : (List.ofFn fun j : Fin n ↦ (Function.update a i u (σ j)).val).Perm
          (List.ofFn fun j : Fin n ↦ (Function.update a i u j).val) := by
        simpa only [List.ofFn_eq_map, List.map_map, Function.comp_def] using
          (perm_finRange_comp σ).map (fun j ↦ (Function.update a i u j).val)
      rw [val_mulN, ← hp.prod_eq]
      have hof : (List.ofFn fun j : Fin n ↦ (Function.update a i u (σ j)).val) =
          u.val :: List.ofFn fun j : Fin (n - 1) ↦ (a (σ ⟨j.1 + 1, by omega⟩)).val := by
        apply List.ext_getElem
        · simp; omega
        · intro k h1 h2
          rw [List.getElem_ofFn]
          cases k with
          | zero => simp [σ, i₀]
          | succ k =>
            simp only [List.getElem_cons_succ, List.getElem_ofFn]
            have hne : σ ⟨k + 1, by simp only [List.length_ofFn] at h1; exact h1⟩ ≠ i := by
              intro h
              have h0 := σ.injective (h.trans (Equiv.swap_apply_left i₀ i).symm)
              have hval := congrArg Fin.val h0
              simp [i₀] at hval
            simp [Function.update_of_ne hne]
      rw [hof, List.prod_cons]
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_haddN_iff] at hw ⊢
      rw [hprod w]
      have him : w.val * rest ∈ haddList
          ((List.ofFn fun k : Fin m ↦ (x k).val).map (· * rest)) := by
        rw [← NonUnitalKrasnerHyperring.image_mul_right_haddList]
        exact ⟨w.val, hw, rfl⟩
      have hmap : (List.ofFn fun k : Fin m ↦ (x k).val).map (· * rest) =
          List.ofFn fun k : Fin m ↦ (HyperMulN.mulN (Function.update a i (x k))).val := by
        rw [List.map_ofFn]
        congr 1; funext k; exact (hprod (x k)).symm
      rwa [hmap] at him
    · intro hz
      rw [mem_haddN_iff] at hz
      have hmap : (List.ofFn fun k : Fin m ↦
            (HyperMulN.mulN (Function.update a i (x k))).val) =
          (List.ofFn fun k : Fin m ↦ (x k).val).map (· * rest) := by
        rw [List.map_ofFn]
        congr 1; funext k; exact hprod (x k)
      rw [hmap, ← NonUnitalKrasnerHyperring.image_mul_right_haddList] at hz
      rcases hz with ⟨w, hw, hwz⟩
      exact ⟨⟨w⟩, mem_haddN_iff.mpr hw, NaryKrasner.ext (by rw [hprod ⟨w⟩]; exact hwz)⟩
  mulN_zero i a ha := by
    apply NaryKrasner.ext
    rw [val_mulN]
    have hmem : (0 : R) ∈ List.ofFn fun j : Fin n ↦ (a j).val :=
      List.mem_ofFn.mpr ⟨i, by rw [ha]; rfl⟩
    exact List.prod_eq_zero hmem
  mulN_one a := by
    have hn : 2 ≤ n := Fact.out
    apply NaryKrasner.ext
    rw [val_mulN]
    have hof : (List.ofFn fun i : Fin n ↦ (repPrefix (k := n) 1 a (1 : NaryKrasner m n R) i).val) =
        a.val :: List.replicate (n - 1) (1 : R) := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        rw [List.getElem_ofFn, repPrefix_apply]
        cases i with
        | zero => simp
        | succ k => simp [List.getElem_replicate]
    rw [hof, List.prod_cons, List.prod_replicate, one_pow, mul_one]

/-- Induced binary multiplication `mul₂` on `NaryKrasner m n R` coincides with `*` on `R`. -/
@[simp, grind =] theorem mul₂_eq {m n : ℕ} {R : Type*} [CommKrasnerHyperring R]
    [Fact (2 ≤ m)] [Fact (2 ≤ n)] (a b : NaryKrasner m n R) :
    CommKrasnerNaryHyperring.mul₂ a b = ⟨a.val * b.val⟩ := by
  have hn : 2 ≤ n := Fact.out
  apply NaryKrasner.ext
  rw [CommKrasnerNaryHyperring.mul₂_def]
  change (HyperMulN.mulN (pairTuple (k := n) a b (1 : NaryKrasner m n R))).val = a.val * b.val
  rw [val_mulN]
  have hof : (List.ofFn fun i : Fin n ↦
        (pairTuple (k := n) a b (1 : NaryKrasner m n R) i).val) =
      [a.val, b.val] ++ List.replicate (n - 2) (1 : R) := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      rw [List.getElem_ofFn, pairTuple_apply]
      cases i with
      | zero => simp
      | succ k =>
        cases k with
        | zero => simp
        | succ k => simp [List.getElem_replicate]
  rw [hof, List.prod_append, List.prod_cons, List.prod_cons, List.prod_nil,
    List.prod_replicate, one_pow, mul_one, mul_one]

/-- Induced `mul₂Pow` on `NaryKrasner m n R` coincides with ordinary power `a.val ^ t`. -/
@[simp, grind =] theorem mul₂Pow_eq {m n : ℕ} {R : Type*} [CommKrasnerHyperring R]
    [Fact (2 ≤ m)] [Fact (2 ≤ n)] (a : NaryKrasner m n R) (t : ℕ) :
    CommKrasnerNaryHyperring.mul₂Pow a t = ⟨a.val ^ t⟩ := by
  induction t with
  | zero =>
    change (1 : NaryKrasner m n R) = ⟨a.val ^ 0⟩
    simp
  | succ t ih => simp [CommKrasnerNaryHyperring.mul₂Pow_succ, ih, pow_succ']

end Algebra

end NaryKrasner

/-! ### Section 3: Direct Products `H₁ × H₂` -/

section ProdInstances

/-- Pointwise $m$-ary hyperaddition on a product `H₁ × H₂`. -/
@[instance_reducible]
instance instHyperAddNProd {m : ℕ} {H₁ H₂ : Type*} [HyperAddN m H₁] [HyperAddN m H₂] :
    HyperAddN m (H₁ × H₂) where
  haddN x := {p : H₁ × H₂ |
    p.1 ∈ HyperAddN.haddN (fun i ↦ (x i).1) ∧ p.2 ∈ HyperAddN.haddN (fun i ↦ (x i).2)}

/-- Pointwise $n$-ary multiplication on a product `H₁ × H₂`. -/
@[instance_reducible]
instance instHyperMulNProd {n : ℕ} {H₁ H₂ : Type*} [HyperMulN n H₁] [HyperMulN n H₂] :
    HyperMulN n (H₁ × H₂) where
  mulN x := (HyperMulN.mulN (fun i ↦ (x i).1), HyperMulN.mulN (fun i ↦ (x i).2))

/-- Membership characterization for `haddN` on `H₁ × H₂`. -/
@[simp, grind =] theorem prod_mem_haddN_iff {m : ℕ} {H₁ H₂ : Type*} [HyperAddN m H₁]
    [HyperAddN m H₂] {x : Fin m → H₁ × H₂} {p : H₁ × H₂} :
    p ∈ HyperAddN.haddN x ↔
      p.1 ∈ HyperAddN.haddN (fun i ↦ (x i).1) ∧ p.2 ∈ HyperAddN.haddN (fun i ↦ (x i).2) :=
  Iff.rfl

/-- Evaluation of `mulN` on `H₁ × H₂`. -/
@[simp, grind =] theorem prod_mulN_eq {n : ℕ} {H₁ H₂ : Type*} [HyperMulN n H₁] [HyperMulN n H₂]
    (x : Fin n → H₁ × H₂) :
    HyperMulN.mulN x = (HyperMulN.mulN (fun i ↦ (x i).1), HyperMulN.mulN (fun i ↦ (x i).2)) :=
  rfl

/-- Canonical $m$-ary hypergroup structure on the direct product `H₁ × H₂`. -/
@[instance_reducible]
instance instCanonicalNaryHypergroupProd {m : ℕ} {H₁ H₂ : Type*}
    [Zero H₁] [Neg H₁] [Zero H₂] [Neg H₂]
    [CanonicalNaryHypergroup m H₁] [CanonicalNaryHypergroup m H₂] :
    CanonicalNaryHypergroup m (H₁ × H₂) where
  toHyperAddN := instHyperAddNProd
  two_le := CanonicalNaryHypergroup.two_le (m := m) (H := H₁)
  haddN_nonempty x :=
    let ⟨z₁, hz₁⟩ := CanonicalNaryHypergroup.haddN_nonempty (fun i ↦ (x i).1)
    let ⟨z₂, hz₂⟩ := CanonicalNaryHypergroup.haddN_nonempty (fun i ↦ (x i).2)
    ⟨(z₁, z₂), hz₁, hz₂⟩
  haddN_assoc i j y := by
    have hm : 2 ≤ m := CanonicalNaryHypergroup.two_le (m := m) (H := H₁)
    ext p
    simp only [mem_haddNAt_iff, prod_mem_haddN_iff]
    have h₁ : (∃ z₁ ∈ HyperAddN.haddN (innerSlice hm i (fun s ↦ (y s).1)),
          p.1 ∈ HyperAddN.haddN (outerSlice hm i (fun s ↦ (y s).1) z₁)) ↔
        (∃ z₁ ∈ HyperAddN.haddN (innerSlice hm j (fun s ↦ (y s).1)),
          p.1 ∈ HyperAddN.haddN (outerSlice hm j (fun s ↦ (y s).1) z₁)) := by
      have ha := congrArg (p.1 ∈ ·) (CanonicalNaryHypergroup.haddN_assoc i j (fun s ↦ (y s).1))
      simpa only [mem_haddNAt_iff] using eq_iff_iff.mp ha
    have h₂ : (∃ z₂ ∈ HyperAddN.haddN (innerSlice hm i (fun s ↦ (y s).2)),
          p.2 ∈ HyperAddN.haddN (outerSlice hm i (fun s ↦ (y s).2) z₂)) ↔
        (∃ z₂ ∈ HyperAddN.haddN (innerSlice hm j (fun s ↦ (y s).2)),
          p.2 ∈ HyperAddN.haddN (outerSlice hm j (fun s ↦ (y s).2) z₂)) := by
      have ha := congrArg (p.2 ∈ ·) (CanonicalNaryHypergroup.haddN_assoc i j (fun s ↦ (y s).2))
      simpa only [mem_haddNAt_iff] using eq_iff_iff.mp ha
    have hInner₁ : ∀ k : Fin m, (fun t ↦ (innerSlice hm k y t).1) =
        innerSlice hm k (fun s ↦ (y s).1) := fun _ ↦ rfl
    have hInner₂ : ∀ k : Fin m, (fun t ↦ (innerSlice hm k y t).2) =
        innerSlice hm k (fun s ↦ (y s).2) := fun _ ↦ rfl
    have hOuter₁ : ∀ (k : Fin m) (z : H₁ × H₂), (fun t ↦ (outerSlice hm k y z t).1) =
        outerSlice hm k (fun s ↦ (y s).1) z.1 := fun k z ↦ by
      ext t; simp only [outerSlice_apply]; split_ifs <;> rfl
    have hOuter₂ : ∀ (k : Fin m) (z : H₁ × H₂), (fun t ↦ (outerSlice hm k y z t).2) =
        outerSlice hm k (fun s ↦ (y s).2) z.2 := fun k z ↦ by
      ext t; simp only [outerSlice_apply]; split_ifs <;> rfl
    have hSplit : ∀ k : Fin m,
        (∃ z : H₁ × H₂,
            (z.1 ∈ HyperAddN.haddN (fun t ↦ (innerSlice hm k y t).1) ∧
              z.2 ∈ HyperAddN.haddN (fun t ↦ (innerSlice hm k y t).2)) ∧
            p.1 ∈ HyperAddN.haddN (fun t ↦ (outerSlice hm k y z t).1) ∧
            p.2 ∈ HyperAddN.haddN (fun t ↦ (outerSlice hm k y z t).2)) ↔
          (∃ z₁ ∈ HyperAddN.haddN (innerSlice hm k (fun s ↦ (y s).1)),
            p.1 ∈ HyperAddN.haddN (outerSlice hm k (fun s ↦ (y s).1) z₁)) ∧
          (∃ z₂ ∈ HyperAddN.haddN (innerSlice hm k (fun s ↦ (y s).2)),
            p.2 ∈ HyperAddN.haddN (outerSlice hm k (fun s ↦ (y s).2) z₂)) := by
      intro k
      constructor
      · rintro ⟨z, ⟨hz₁, hz₂⟩, hp₁, hp₂⟩
        exact ⟨⟨z.1, hInner₁ k ▸ hz₁, hOuter₁ k z ▸ hp₁⟩,
          ⟨z.2, hInner₂ k ▸ hz₂, hOuter₂ k z ▸ hp₂⟩⟩
      · rintro ⟨⟨z₁, hz₁, hp₁⟩, ⟨z₂, hz₂, hp₂⟩⟩
        exact ⟨(z₁, z₂), ⟨hInner₁ k ▸ hz₁, hInner₂ k ▸ hz₂⟩,
          hOuter₁ k (z₁, z₂) ▸ hp₁, hOuter₂ k (z₁, z₂) ▸ hp₂⟩
    exact (hSplit i).trans ((and_congr h₁ h₂).trans (hSplit j).symm)
  haddN_comm σ x := by
    ext p
    simp only [prod_mem_haddN_iff]
    change (p.1 ∈ HyperAddN.haddN ((fun i ↦ (x i).1) ∘ σ) ∧
        p.2 ∈ HyperAddN.haddN ((fun i ↦ (x i).2) ∘ σ)) ↔ _
    rw [CanonicalNaryHypergroup.haddN_comm σ (fun i ↦ (x i).1),
      CanonicalNaryHypergroup.haddN_comm σ (fun i ↦ (x i).2)]
  haddN_zero a := by
    ext p
    simp only [prod_mem_haddN_iff, Set.mem_singleton_iff, Prod.ext_iff]
    have h₁ : (fun i : Fin m ↦ (repPrefix (k := m) 1 a (0 : H₁ × H₂) i).1) =
        repPrefix (k := m) 1 a.1 (0 : H₁) := by
      ext i; simp only [repPrefix_apply]; split_ifs <;> rfl
    have h₂ : (fun i : Fin m ↦ (repPrefix (k := m) 1 a (0 : H₁ × H₂) i).2) =
        repPrefix (k := m) 1 a.2 (0 : H₂) := by
      ext i; simp only [repPrefix_apply]; split_ifs <;> rfl
    rw [h₁, h₂, CanonicalNaryHypergroup.haddN_zero a.1, CanonicalNaryHypergroup.haddN_zero a.2]
    rfl
  neg_zero' := Prod.ext CanonicalNaryHypergroup.neg_zero CanonicalNaryHypergroup.neg_zero
  zero_mem_haddN_neg a := by
    simp only [prod_mem_haddN_iff]
    constructor
    · convert CanonicalNaryHypergroup.zero_mem_haddN_neg a.1 using 2
      ext i; simp only [pairTuple_apply]; split_ifs <;> rfl
    · convert CanonicalNaryHypergroup.zero_mem_haddN_neg a.2 using 2
      ext i; simp only [pairTuple_apply]; split_ifs <;> rfl
  eq_neg_of_zero_mem_haddN {a b} h := by
    simp only [prod_mem_haddN_iff] at h
    apply Prod.ext
    · apply CanonicalNaryHypergroup.eq_neg_of_zero_mem_haddN
      convert h.1 using 2; ext i; simp only [pairTuple_apply]; split_ifs <;> rfl
    · apply CanonicalNaryHypergroup.eq_neg_of_zero_mem_haddN
      convert h.2 using 2; ext i; simp only [pairTuple_apply]; split_ifs <;> rfl
  mem_haddN_rev {a} {x} hx i := by
    simp only [prod_mem_haddN_iff] at hx ⊢
    constructor
    · convert CanonicalNaryHypergroup.mem_haddN_rev hx.1 i using 2
      ext j; by_cases hj : j = i <;> simp [hj]
    · convert CanonicalNaryHypergroup.mem_haddN_rev hx.2 i using 2
      ext j; by_cases hj : j = i <;> simp [hj]

/-- Commutative Krasner $(m, n)$-hyperring structure on the direct product `H₁ × H₂`. -/
@[instance_reducible]
instance instCommKrasnerNaryHyperringProd {m n : ℕ} {H₁ H₂ : Type*}
    [Zero H₁] [Neg H₁] [One H₁] [Zero H₂] [Neg H₂] [One H₂]
    [CommKrasnerNaryHyperring m n H₁] [CommKrasnerNaryHyperring m n H₂] :
    CommKrasnerNaryHyperring m n (H₁ × H₂) where
  toCanonicalNaryHypergroup := instCanonicalNaryHypergroupProd
  toHyperMulN := instHyperMulNProd
  two_le_n := CommKrasnerNaryHyperring.two_le_n (m := m) (n := n) (H := H₁)
  mulN_assoc i j y := by
    have hn : 2 ≤ n := CommKrasnerNaryHyperring.two_le_n (m := m) (n := n) (H := H₁)
    have h₁ := CommKrasnerNaryHyperring.mulN_assoc (m := m) (n := n) (H := H₁) i j
      (fun s ↦ (y s).1)
    have h₂ := CommKrasnerNaryHyperring.mulN_assoc (m := m) (n := n) (H := H₂) i j
      (fun s ↦ (y s).2)
    have hOut₁ : ∀ k : Fin n,
        (fun s ↦ (outerSlice hn k y (HyperMulN.mulN (innerSlice hn k y)) s).1) =
          outerSlice hn k (fun s ↦ (y s).1)
            (HyperMulN.mulN (innerSlice hn k (fun s ↦ (y s).1))) := fun k ↦ by
      ext s; simp only [outerSlice_apply]; split_ifs <;> rfl
    have hOut₂ : ∀ k : Fin n,
        (fun s ↦ (outerSlice hn k y (HyperMulN.mulN (innerSlice hn k y)) s).2) =
          outerSlice hn k (fun s ↦ (y s).2)
            (HyperMulN.mulN (innerSlice hn k (fun s ↦ (y s).2))) := fun k ↦ by
      ext s; simp only [outerSlice_apply]; split_ifs <;> rfl
    have hFst : ∀ k : Fin n, (mulNAt hn k y).1 = mulNAt hn k (fun s ↦ (y s).1) := fun k ↦ by
      change HyperMulN.mulN (fun s ↦ (outerSlice hn k y (HyperMulN.mulN (innerSlice hn k y)) s).1) =
        HyperMulN.mulN (outerSlice hn k (fun s ↦ (y s).1)
          (HyperMulN.mulN (innerSlice hn k (fun s ↦ (y s).1))))
      rw [hOut₁ k]
    have hSnd : ∀ k : Fin n, (mulNAt hn k y).2 = mulNAt hn k (fun s ↦ (y s).2) := fun k ↦ by
      change HyperMulN.mulN (fun s ↦ (outerSlice hn k y (HyperMulN.mulN (innerSlice hn k y)) s).2) =
        HyperMulN.mulN (outerSlice hn k (fun s ↦ (y s).2)
          (HyperMulN.mulN (innerSlice hn k (fun s ↦ (y s).2))))
      rw [hOut₂ k]
    exact Prod.ext (by rw [hFst i, h₁, ← hFst j]) (by rw [hSnd i, h₂, ← hSnd j])
  mulN_comm σ x := by
    apply Prod.ext
    · exact CommKrasnerNaryHyperring.mulN_comm σ (fun i ↦ (x i).1)
    · exact CommKrasnerNaryHyperring.mulN_comm σ (fun i ↦ (x i).2)
  mulN_haddN i a x := by
    ext p
    simp only [Set.mem_image, prod_mem_haddN_iff, prod_mulN_eq]
    constructor
    · rintro ⟨u, ⟨hu₁, hu₂⟩, rfl⟩
      have h₁ : HyperMulN.mulN (Function.update (fun j ↦ (a j).1) i u.1) ∈
          HyperAddN.haddN (fun k ↦ HyperMulN.mulN (Function.update (fun j ↦ (a j).1) i (x k).1)) :=
        CommKrasnerNaryHyperring.mulN_haddN_mem hu₁
      have h₂ : HyperMulN.mulN (Function.update (fun j ↦ (a j).2) i u.2) ∈
          HyperAddN.haddN (fun k ↦ HyperMulN.mulN (Function.update (fun j ↦ (a j).2) i (x k).2)) :=
        CommKrasnerNaryHyperring.mulN_haddN_mem hu₂
      constructor
      · refine (show (fun j ↦ (Function.update a i u j).1) =
            Function.update (fun j ↦ (a j).1) i u.1 by
          ext j; by_cases hj : j = i <;> simp [hj]) ▸ ?_
        convert h₁ using 2; ext k; congr 1; funext j; by_cases hj : j = i <;> simp [hj]
      · refine (show (fun j ↦ (Function.update a i u j).2) =
            Function.update (fun j ↦ (a j).2) i u.2 by
          ext j; by_cases hj : j = i <;> simp [hj]) ▸ ?_
        convert h₂ using 2; ext k; congr 1; funext j; by_cases hj : j = i <;> simp [hj]
    · rintro ⟨hp₁, hp₂⟩
      have h₁ : p.1 ∈ (fun u₁ ↦ HyperMulN.mulN (Function.update (fun j ↦ (a j).1) i u₁)) ''
          HyperAddN.haddN (fun k ↦ (x k).1) := by
        rw [CommKrasnerNaryHyperring.mulN_haddN]
        convert hp₁ using 2; ext k; congr 1; funext j; by_cases hj : j = i <;> simp [hj]
      have h₂ : p.2 ∈ (fun u₂ ↦ HyperMulN.mulN (Function.update (fun j ↦ (a j).2) i u₂)) ''
          HyperAddN.haddN (fun k ↦ (x k).2) := by
        rw [CommKrasnerNaryHyperring.mulN_haddN]
        convert hp₂ using 2; ext k; congr 1; funext j; by_cases hj : j = i <;> simp [hj]
      rcases h₁ with ⟨u₁, hu₁, hu₁p⟩
      rcases h₂ with ⟨u₂, hu₂, hu₂p⟩
      refine ⟨(u₁, u₂), ⟨hu₁, hu₂⟩, Prod.ext ?_ ?_⟩
      · simpa only [← hu₁p] using congrArg HyperMulN.mulN
          (show (fun j ↦ (Function.update a i (u₁, u₂) j).1) =
              Function.update (fun j ↦ (a j).1) i u₁ by
            ext j; by_cases hj : j = i <;> simp [hj])
      · simpa only [← hu₂p] using congrArg HyperMulN.mulN
          (show (fun j ↦ (Function.update a i (u₁, u₂) j).2) =
              Function.update (fun j ↦ (a j).2) i u₂ by
            ext j; by_cases hj : j = i <;> simp [hj])
  mulN_zero i a ha := by
    apply Prod.ext
    · exact CommKrasnerNaryHyperring.mulN_zero i (fun j ↦ (a j).1) (congrArg Prod.fst ha)
    · exact CommKrasnerNaryHyperring.mulN_zero i (fun j ↦ (a j).2) (congrArg Prod.snd ha)
  mulN_one a := by
    apply Prod.ext
    · rw [prod_mulN_eq]
      convert CommKrasnerNaryHyperring.mulN_one a.1 using 2
      ext i; simp only [repPrefix_apply]; split_ifs <;> rfl
    · rw [prod_mulN_eq]
      convert CommKrasnerNaryHyperring.mulN_one a.2 using 2
      ext i; simp only [repPrefix_apply]; split_ifs <;> rfl

/-- Coordinatewise formula for `mul₂` on `H₁ × H₂`. -/
@[simp, grind =] theorem prod_mul₂_eq {m n : ℕ} {H₁ H₂ : Type*}
    [Zero H₁] [Neg H₁] [One H₁] [Zero H₂] [Neg H₂] [One H₂]
    [CommKrasnerNaryHyperring m n H₁] [CommKrasnerNaryHyperring m n H₂] (p q : H₁ × H₂) :
    CommKrasnerNaryHyperring.mul₂ p q =
      (CommKrasnerNaryHyperring.mul₂ p.1 q.1, CommKrasnerNaryHyperring.mul₂ p.2 q.2) := by
  apply Prod.ext <;>
    simp only [CommKrasnerNaryHyperring.mul₂_def, prod_mulN_eq] <;>
    congr 1 <;> funext i <;> simp only [pairTuple_apply] <;> split_ifs <;> rfl

/-- Coordinatewise formula for `mul₂Pow` on `H₁ × H₂`. -/
@[simp, grind =] theorem prod_mul₂Pow_eq {m n : ℕ} {H₁ H₂ : Type*}
    [Zero H₁] [Neg H₁] [One H₁] [Zero H₂] [Neg H₂] [One H₂]
    [CommKrasnerNaryHyperring m n H₁] [CommKrasnerNaryHyperring m n H₂] (p : H₁ × H₂) (t : ℕ) :
    CommKrasnerNaryHyperring.mul₂Pow p t =
      (CommKrasnerNaryHyperring.mul₂Pow p.1 t, CommKrasnerNaryHyperring.mul₂Pow p.2 t) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [CommKrasnerNaryHyperring.mul₂Pow_succ, ih]

end ProdInstances

/-! ### Section 4: Nontrivial Higher-Arity Multivalued Witnesses -/

section Witnesses

/-- Nontrivial genuinely multivalued commutative Krasner `(3, 2)`-hyperring witness built from
`NatSignHyper` via `NaryKrasner 3 2 NatSignHyper`. -/
theorem exists_commKrasnerNaryHyperring_of_three_two :
    ∃ (H : Type) (_ : Zero H) (_ : Neg H) (_ : One H) (hH : CommKrasnerNaryHyperring 3 2 H),
      Nontrivial H ∧
        ∃ x : Fin 3 → H, (@HyperAddN.haddN 3 H hH.toHyperAddN x).Nontrivial := by
  let _ : Fact (2 ≤ 3) := ⟨by decide⟩
  let _ : Fact (2 ≤ 2) := ⟨by decide⟩
  refine ⟨NaryKrasner 3 2 NatSignHyper, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ![1, 1, 0], ?_⟩
  refine ⟨⟨⟨2⟩⟩, ?_, ⟨0⟩, ?_,
    fun h ↦ absurd (congrArg (fun p ↦ p.val.val) h) (by decide)⟩
  · change (⟨⟨2⟩⟩ : NaryKrasner 3 2 NatSignHyper) ∈ HyperAddN.haddN ![1, 1, 0]
    rw [NaryKrasner.mem_haddN_iff]
    have hof : (List.ofFn fun i : Fin 3 ↦ ((![1, 1, 0] : Fin 3 →
          NaryKrasner 3 2 NatSignHyper) i).val) = [1, 1, 0] := rfl
    rw [hof, Polygroup.haddList_cons, Polygroup.haddList_cons, haddList_singleton,
      haddLeft_singleton, Polygroup.hadd_zero, mem_haddLeft_iff]
    exact ⟨1, rfl, NatSignHyper.hadd_mk 1 1 ▸ by simp⟩
  · change (⟨0⟩ : NaryKrasner 3 2 NatSignHyper) ∈ HyperAddN.haddN ![1, 1, 0]
    rw [NaryKrasner.mem_haddN_iff]
    have hof : (List.ofFn fun i : Fin 3 ↦ ((![1, 1, 0] : Fin 3 →
          NaryKrasner 3 2 NatSignHyper) i).val) = [1, 1, 0] := rfl
    rw [hof, Polygroup.haddList_cons, Polygroup.haddList_cons, haddList_singleton,
      haddLeft_singleton, Polygroup.hadd_zero, mem_haddLeft_iff]
    exact ⟨1, rfl, NatSignHyper.hadd_mk 1 1 ▸ by simp⟩

/-- Nontrivial genuinely multivalued commutative Krasner `(2, 3)`-hyperring witness built from
`KrasnerQuotient (⊤ : Subgroup ℚˣ)`. -/
theorem exists_commKrasnerNaryHyperring_of_two_three :
    ∃ (H : Type) (_ : Zero H) (_ : Neg H) (_ : One H) (hH : CommKrasnerNaryHyperring 2 3 H),
      Nontrivial H ∧
        ∃ x : Fin 2 → H, (@HyperAddN.haddN 2 H hH.toHyperAddN x).Nontrivial := by
  let _ : Fact (2 ≤ 2) := ⟨by decide⟩
  let _ : Fact (2 ≤ 3) := ⟨by decide⟩
  refine ⟨NaryKrasner 2 3 (KrasnerQuotient (⊤ : Subgroup ℚˣ)), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ![1, 1], ?_⟩
  refine ⟨0, ?_, 1, ?_, fun h ↦ absurd (congrArg NaryKrasner.val h) zero_ne_one⟩
  · change (0 : NaryKrasner 2 3 (KrasnerQuotient (⊤ : Subgroup ℚˣ))) ∈ HyperAddN.haddN ![1, 1]
    rw [NaryKrasner.mem_haddN_iff]
    have hof : (List.ofFn fun i : Fin 2 ↦ ((![1, 1] : Fin 2 →
          NaryKrasner 2 3 (KrasnerQuotient (⊤ : Subgroup ℚˣ))) i).val) = [1, 1] := rfl
    rw [hof, haddList_cons_cons, haddList_singleton, haddLeft_singleton,
      krasnerQuotientRatTop_hadd_one_one]
    simp
  · change (1 : NaryKrasner 2 3 (KrasnerQuotient (⊤ : Subgroup ℚˣ))) ∈ HyperAddN.haddN ![1, 1]
    rw [NaryKrasner.mem_haddN_iff]
    have hof : (List.ofFn fun i : Fin 2 ↦ ((![1, 1] : Fin 2 →
          NaryKrasner 2 3 (KrasnerQuotient (⊤ : Subgroup ℚˣ))) i).val) = [1, 1] := rfl
    rw [hof, haddList_cons_cons, haddList_singleton, haddLeft_singleton,
      krasnerQuotientRatTop_hadd_one_one]
    simp

end Witnesses

end PaperLib.KrasnerNaryHyperring

end
