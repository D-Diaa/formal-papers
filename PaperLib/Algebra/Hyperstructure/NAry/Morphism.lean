module

public import PaperLib.Algebra.Hyperstructure.NAry.BinaryBridge
public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Basic.FunLike.Equiv
public import Mathlib.Basic.SetLike.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Invertible Elements, Homomorphisms, Multiplicative Subsets, and Hyperintegral Domains

This module develops the morphism and multiplicative arithmetic layer for commutative unital
Krasner $(m, n)$-hyperrings (`m, n ≥ 2`):

1. **Invertible elements (`IsInvertible`, `IsInvertible.inv`)**: an element `x : R` is invertible if
   `∃ y, 1 = mulN (x, y, 1, …, 1)` (equivalently `IsUnit (BinarySlice.mk x)`), with unique inverse
   `hx.inv` and closure under `1`, `inv`, `mul2`, `mulN`, and finite products.
2. **Homomorphisms and isomorphisms (`NAryHyperringHom`, `NAryHyperringEquiv`)**: strong
   homomorphisms preserving `haddN` and `mulN` (without assuming `k 0 = 0` or `k 1 = 1`),
   together with automatic preservation laws when `k 1` is invertible or `∃ r, k r = 0`, and
   `NAryHyperringEquiv.ofBijective`.
3. **$n$-ary multiplicative subsets (`NAryMultSubset`)**: subsets containing `1` and closed under
   `mulN`, together with closure under `mul2`, finite products, powers, and homomorphism images.
4. **$n$-ary hyperintegral domains (`IsHyperIntegralDomain`)**: `mulN x = 0 → ∃ i, x i = 0`,
   its binary-slice equivalence `∀ a b, mul2 a b = 0 → a = 0 ∨ b = 0`, and the multiplicative subset
   `R \ {0}` for nontrivial domains.

## Main declarations
- `NAryHyperstructure.IsInvertible`, `NAryHyperstructure.IsInvertible.inv`,
  `NAryHyperstructure.isInvertible_iff_mul2`, `NAryHyperstructure.isInvertible_iff_isUnit`.
- `NAryHyperstructure.NAryHyperringHom`, `NAryHyperstructure.NAryHyperringEquiv`,
  `NAryHyperstructure.NAryHyperringHom.map_mul2_of_invertible_one`,
  `NAryHyperstructure.NAryHyperringHom.map_finset_prod_of_invertible_one`,
  `NAryHyperstructure.NAryHyperringHom.map_zero_of_exists_map_eq_zero`,
  `NAryHyperstructure.NAryHyperringHom.map_neg_of_map_zero`.
- `NAryHyperstructure.NAryMultSubset`, `NAryHyperstructure.NAryMultSubset.ofMul2`,
  `NAryHyperstructure.NAryMultSubset.map`.
- `NAryHyperstructure.IsHyperIntegralDomain`,
  `NAryHyperstructure.isHyperIntegralDomain_iff_mul2`,
  `NAryHyperstructure.IsHyperIntegralDomain.nonZeroMultSubset`.
-/

public section

namespace NAryHyperstructure

/-! ### Section 1: Invertible Elements -/

section Invertible
variable {R : Type*} {m n : ℕ} [CommKrasnerNAryHyperring R m n]

/-- An element `x` of a commutative unital Krasner `(m, n)`-hyperring is invertible if there exists
`y : R` with `1 = mulN (x, y, 1, …, 1)`. -/
def IsInvertible (x : R) : Prop :=
  ∃ y : R, (1 : R) = HasNAryMul.mulN
    (NAryTuple.pair (KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)) x y 1)

/-- Characterization of `IsInvertible` in terms of binary slice multiplication `mul2`. -/
theorem isInvertible_iff_mul2 {x : R} :
    IsInvertible (m := m) (n := n) x ↔ ∃ y : R, mul2 (m := m) (n := n) x y = 1 := by
  constructor
  · rintro ⟨y, hy⟩; exact ⟨y, by rw [mul2_def, ← hy]⟩
  · rintro ⟨y, hy⟩; exact ⟨y, by rw [← mul2_def, hy]⟩

/-- Characterization of `IsInvertible` as `IsUnit` in `BinarySlice R m n`. -/
theorem isInvertible_iff_isUnit {x : R} :
    IsInvertible (m := m) (n := n) x ↔ IsUnit (BinarySlice.mk (m := m) (n := n) x) := by
  rw [isInvertible_iff_mul2, isUnit_iff_exists_inv]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨⟨y⟩, BinarySlice.ext hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y.val, congrArg BinarySlice.val hy⟩

/-- Uniqueness of multiplicative inverses in a commutative unital Krasner `(m, n)`-hyperring. -/
theorem IsInvertible.unique_inv {x y₁ y₂ : R}
    (h₁ : mul2 (m := m) (n := n) x y₁ = 1) (h₂ : mul2 (m := m) (n := n) x y₂ = 1) :
    y₁ = y₂ := by
  calc y₁ = mul2 (m := m) (n := n) y₁ 1 := (mul2_one y₁).symm
    _ = mul2 (m := m) (n := n) y₁ (mul2 (m := m) (n := n) x y₂) := by rw [h₂]
    _ = mul2 (m := m) (n := n) (mul2 (m := m) (n := n) x y₁) y₂ := by
      rw [← mul2_assoc, mul2_comm y₁ x]
    _ = y₂ := by rw [h₁, one_mul2]

/-- The unique multiplicative inverse of an invertible element. -/
noncomputable def IsInvertible.inv {x : R} (hx : IsInvertible (m := m) (n := n) x) : R :=
  Classical.choose hx

/-- Right-inverse identity for `IsInvertible.inv` in `n`-ary form. -/
theorem IsInvertible.mulN_pair_inv {x : R} (hx : IsInvertible (m := m) (n := n) x) :
    HasNAryMul.mulN
        (NAryTuple.pair (KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)) x hx.inv 1) =
      1 :=
  (Classical.choose_spec hx).symm

/-- Right-inverse identity `mul2 x hx.inv = 1`. -/
@[simp] theorem IsInvertible.mul2_inv {x : R} (hx : IsInvertible (m := m) (n := n) x) :
    mul2 (m := m) (n := n) x hx.inv = 1 := by
  rw [mul2_def]
  exact hx.mulN_pair_inv

/-- Left-inverse identity `mul2 hx.inv x = 1`. -/
@[simp] theorem IsInvertible.inv_mul2 {x : R} (hx : IsInvertible (m := m) (n := n) x) :
    mul2 (m := m) (n := n) hx.inv x = 1 := by
  rw [mul2_comm]
  exact hx.mul2_inv

/-- Uniqueness characterization of `IsInvertible.inv`. -/
theorem IsInvertible.eq_inv_of_mul2_eq_one {x y : R}
    (hx : IsInvertible (m := m) (n := n) x) (hy : mul2 (m := m) (n := n) x y = 1) :
    y = hx.inv :=
  IsInvertible.unique_inv hy hx.mul2_inv

/-- Proof irrelevance for `IsInvertible.inv`. -/
theorem IsInvertible.inv_eq_of_eq {x y : R} (hx : IsInvertible (m := m) (n := n) x)
    (hy : IsInvertible (m := m) (n := n) y) (h : x = y) : hx.inv = hy.inv := by
  subst h; rfl

/-- The scalar identity `1` is invertible. -/
theorem isInvertible_one : IsInvertible (m := m) (n := n) (1 : R) :=
  isInvertible_iff_mul2.mpr ⟨1, mul2_one 1⟩

/-- The inverse of `1` is `1`. -/
@[simp] theorem isInvertible_one_inv :
    (isInvertible_one (R := R) (m := m) (n := n)).inv = 1 :=
  ((isInvertible_one (R := R) (m := m) (n := n)).eq_inv_of_mul2_eq_one (mul2_one 1)).symm

/-- The inverse of an invertible element is invertible. -/
theorem IsInvertible.inv_isInvertible {x : R} (hx : IsInvertible (m := m) (n := n) x) :
    IsInvertible (m := m) (n := n) hx.inv :=
  isInvertible_iff_mul2.mpr ⟨x, hx.inv_mul2⟩

/-- Involution law `(x⁻¹)⁻¹ = x`. -/
@[simp] theorem IsInvertible.inv_inv {x : R} (hx : IsInvertible (m := m) (n := n) x) :
    hx.inv_isInvertible.inv = x :=
  (hx.inv_isInvertible.eq_inv_of_mul2_eq_one hx.inv_mul2).symm

/-- Binary product of invertible elements is invertible. -/
theorem IsInvertible.mul2 {x y : R} (hx : IsInvertible (m := m) (n := n) x)
    (hy : IsInvertible (m := m) (n := n) y) :
    IsInvertible (m := m) (n := n) (NAryHyperstructure.mul2 (m := m) (n := n) x y) := by
  rw [isInvertible_iff_mul2]
  refine ⟨NAryHyperstructure.mul2 (m := m) (n := n) hx.inv hy.inv, ?_⟩
  have hx1 : BinarySlice.mk (m := m) (n := n) x * BinarySlice.mk hx.inv = 1 :=
    BinarySlice.ext hx.mul2_inv
  have hy1 : BinarySlice.mk (m := m) (n := n) y * BinarySlice.mk hy.inv = 1 :=
    BinarySlice.ext hy.mul2_inv
  have h : BinarySlice.mk (m := m) (n := n) x * BinarySlice.mk y *
      (BinarySlice.mk hx.inv * BinarySlice.mk hy.inv) = 1 := by
    rw [mul_mul_mul_comm, hx1, hy1, mul_one]
  exact congrArg BinarySlice.val h

/-- Inverse of a binary product equals the product of inverses. -/
theorem IsInvertible.inv_mul2_eq {x y : R} (hx : IsInvertible (m := m) (n := n) x)
    (hy : IsInvertible (m := m) (n := n) y) :
    (hx.mul2 hy).inv = NAryHyperstructure.mul2 (m := m) (n := n) hx.inv hy.inv := by
  symm
  apply (hx.mul2 hy).eq_inv_of_mul2_eq_one
  have hx1 : BinarySlice.mk (m := m) (n := n) x * BinarySlice.mk hx.inv = 1 :=
    BinarySlice.ext hx.mul2_inv
  have hy1 : BinarySlice.mk (m := m) (n := n) y * BinarySlice.mk hy.inv = 1 :=
    BinarySlice.ext hy.mul2_inv
  have h : BinarySlice.mk (m := m) (n := n) x * BinarySlice.mk y *
      (BinarySlice.mk hx.inv * BinarySlice.mk hy.inv) = 1 := by
    rw [mul_mul_mul_comm, hx1, hy1, mul_one]
  exact congrArg BinarySlice.val h

/-- Finite products of invertible elements in `BinarySlice R m n` are invertible. -/
theorem IsInvertible.finset_prod {ι : Type*} (s : Finset ι) {f : ι → R}
    (hf : ∀ i ∈ s, IsInvertible (m := m) (n := n) (f i)) :
    IsInvertible (m := m) (n := n) (∏ i ∈ s, BinarySlice.mk (m := m) (n := n) (f i)).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isInvertible_one (R := R) (m := m) (n := n)
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, BinarySlice.val_mul, BinarySlice.val_mk]
    exact (hf a (Finset.mem_insert_self a t)).mul2
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `n`-ary products of invertible elements are invertible. -/
theorem IsInvertible.mulN {v : Fin n → R} (hv : ∀ i, IsInvertible (m := m) (n := n) (v i)) :
    IsInvertible (m := m) (n := n) (HasNAryMul.mulN v) := by
  rw [mulN_eq_finset_prod (m := m) (n := n)]
  exact IsInvertible.finset_prod Finset.univ fun i _ ↦ hv i

/-- Inverse of an `n`-ary product equals the `n`-ary product of the inverses. -/
theorem IsInvertible.inv_mulN_eq {v : Fin n → R}
    (hv : ∀ i, IsInvertible (m := m) (n := n) (v i)) :
    (IsInvertible.mulN (m := m) (n := n) hv).inv = HasNAryMul.mulN (fun i ↦ (hv i).inv) := by
  symm
  apply (IsInvertible.mulN (m := m) (n := n) hv).eq_inv_of_mul2_eq_one
  have h : (∏ i : Fin n, BinarySlice.mk (m := m) (n := n) (v i)) *
      (∏ i : Fin n, BinarySlice.mk (m := m) (n := n) (hv i).inv) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ BinarySlice.ext (hv i).mul2_inv
  rw [mulN_eq_finset_prod (m := m) (n := n), mulN_eq_finset_prod (m := m) (n := n)]
  exact congrArg BinarySlice.val h

/-- In a nontrivial hyperring, no invertible element equals `0`. -/
theorem IsInvertible.ne_zero [Nontrivial R] {x : R}
    (hx : IsInvertible (m := m) (n := n) x) : x ≠ 0 := by
  rintro rfl
  have h10 : (1 : R) = 0 := by
    have h := hx.mul2_inv
    rw [zero_mul2] at h
    exact h.symm
  obtain ⟨a, b, hab⟩ := exists_pair_ne R
  apply hab
  calc a = NAryHyperstructure.mul2 (m := m) (n := n) a 1 := (mul2_one a).symm
    _ = 0 := by rw [h10, mul2_zero]
    _ = NAryHyperstructure.mul2 (m := m) (n := n) b 1 := by rw [h10, mul2_zero]
    _ = b := mul2_one b

end Invertible

/-! ### Section 2: Homomorphisms and Isomorphisms -/

/-- A homomorphism of commutative unital Krasner `(m, n)`-hyperrings preserves `haddN` (strongly)
and `mulN`. In keeping with the standard hyperring literature (Mirvakili–Davvaz), preservation of
`0` and `1` is not required as an axiom. -/
structure NAryHyperringHom (R₁ : Type*) (R₂ : Type*) (m n : ℕ)
    [CommKrasnerNAryHyperring R₁ m n] [CommKrasnerNAryHyperring R₂ m n] where
  /-- Underlying function `R₁ → R₂`. -/
  toFun : R₁ → R₂
  /-- Strong preservation of `m`-ary hyperaddition. -/
  map_haddN' : ∀ x : Fin m → R₁,
    toFun '' HasNAryHyperAdd.haddN x = HasNAryHyperAdd.haddN (toFun ∘ x)
  /-- Preservation of `n`-ary multiplication. -/
  map_mulN' : ∀ x : Fin n → R₁,
    toFun (HasNAryMul.mulN x) = HasNAryMul.mulN (toFun ∘ x)

namespace NAryHyperringHom
section Basic
variable {R₁ R₂ R₃ : Type*} {m n : ℕ}
variable [CommKrasnerNAryHyperring R₁ m n] [CommKrasnerNAryHyperring R₂ m n]
variable [CommKrasnerNAryHyperring R₃ m n]

/-- `FunLike` instance viewing a `NAryHyperringHom` as a function `R₁ → R₂`. -/
instance instFunLike : FunLike (NAryHyperringHom R₁ R₂ m n) R₁ R₂ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] lemma coe_mk (f : R₁ → R₂) (ha hm) :
    ((⟨f, ha, hm⟩ : NAryHyperringHom R₁ R₂ m n) : R₁ → R₂) = f := by rfl

/-- Extensionality for `NAryHyperringHom`: two homomorphisms agree iff they agree pointwise. -/
@[ext] theorem ext {f g : NAryHyperringHom R₁ R₂ m n} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Strong preservation of `haddN`. -/
@[simp] theorem map_haddN (f : NAryHyperringHom R₁ R₂ m n) (x : Fin m → R₁) :
    f '' HasNAryHyperAdd.haddN x = HasNAryHyperAdd.haddN (f ∘ x) :=
  f.map_haddN' x

/-- Preservation of `mulN`. -/
@[simp] theorem map_mulN (f : NAryHyperringHom R₁ R₂ m n) (x : Fin n → R₁) :
    f (HasNAryMul.mulN x) = HasNAryMul.mulN (f ∘ x) :=
  f.map_mulN' x

/-- The identity homomorphism. -/
def id (R : Type*) (m n : ℕ) [CommKrasnerNAryHyperring R m n] : NAryHyperringHom R R m n where
  toFun := _root_.id
  map_haddN' x := by simp
  map_mulN' x := by simp

@[simp] lemma id_apply (x : R₁) : id R₁ m n x = x := by rfl

/-- Composition of homomorphisms. -/
def comp (g : NAryHyperringHom R₂ R₃ m n) (f : NAryHyperringHom R₁ R₂ m n) :
    NAryHyperringHom R₁ R₃ m n where
  toFun := g ∘ f
  map_haddN' x := by
    rw [Set.image_comp, f.map_haddN, g.map_haddN]
    rfl
  map_mulN' x := by
    simp only [Function.comp_apply, f.map_mulN, g.map_mulN]
    rfl

@[simp] lemma comp_apply (g : NAryHyperringHom R₂ R₃ m n) (f : NAryHyperringHom R₁ R₂ m n)
    (x : R₁) : g.comp f x = g (f x) := by rfl

/-- For every homomorphism `k`, `k 1 ^ n = k 1` in `BinarySlice R₂ m n`. -/
theorem map_one_pow_n (k : NAryHyperringHom R₁ R₂ m n) :
    (BinarySlice.mk (m := m) (n := n) (k 1)) ^ n = BinarySlice.mk (m := m) (n := n) (k 1) := by
  have h := k.map_mulN (NAryTuple.const n (1 : R₁))
  rw [NAryTuple.const_def, KrasnerNAryHyperring.mulN_const_one,
    mulN_eq_finset_prod (m := m) (n := n)] at h
  have hconst : (∏ i : Fin n, BinarySlice.mk (m := m) (n := n) ((k ∘ fun _ ↦ (1 : R₁)) i)) =
      (BinarySlice.mk (m := m) (n := n) (k 1)) ^ n := by
    simp [Finset.prod_const]
  rw [hconst] at h
  exact BinarySlice.ext h.symm

/-- If `k 1` is invertible in `R₂`, then `(k 1) ^ (n - 1) = 1` in `BinarySlice R₂ m n`. -/
theorem map_one_pow_pred (k : NAryHyperringHom R₁ R₂ m n)
    (hk1 : IsInvertible (m := m) (n := n) (k 1)) :
    (BinarySlice.mk (m := m) (n := n) (k 1)) ^ (n - 1) = 1 := by
  have hn := KrasnerNAryHyperring.two_le_mul (R := R₂) (m := m) (n := n)
  have hpow : (BinarySlice.mk (m := m) (n := n) (k 1)) ^ ((n - 1) + 1) =
      BinarySlice.mk (m := m) (n := n) (k 1) := by
    rw [Nat.sub_add_cancel (by omega)]
    exact k.map_one_pow_n
  rw [pow_succ] at hpow
  have hk1' : BinarySlice.mk (m := m) (n := n) (k 1) * BinarySlice.mk hk1.inv = 1 :=
    BinarySlice.ext hk1.mul2_inv
  have hmul := congrArg (· * BinarySlice.mk (m := m) (n := n) hk1.inv) hpow
  rw [mul_assoc, hk1', mul_one] at hmul
  exact hmul

/-- If `k 1` is invertible in `R₂`, then `(k 1) ^ (n - 2) = (k 1)⁻¹` in `BinarySlice R₂ m n`. -/
theorem map_one_pow_sub_two (k : NAryHyperringHom R₁ R₂ m n)
    (hk1 : IsInvertible (m := m) (n := n) (k 1)) :
    (BinarySlice.mk (m := m) (n := n) (k 1)) ^ (n - 2) =
      BinarySlice.mk (m := m) (n := n) hk1.inv := by
  have hn := KrasnerNAryHyperring.two_le_mul (R := R₂) (m := m) (n := n)
  have hpred : (BinarySlice.mk (m := m) (n := n) (k 1)) ^ ((n - 2) + 1) = 1 := by
    have heq : (n - 2) + 1 = n - 1 := by omega
    rw [heq]
    exact k.map_one_pow_pred hk1
  rw [pow_succ] at hpred
  have hk1' : BinarySlice.mk (m := m) (n := n) (k 1) * BinarySlice.mk hk1.inv = 1 :=
    BinarySlice.ext hk1.mul2_inv
  have hmul := congrArg (· * BinarySlice.mk (m := m) (n := n) hk1.inv) hpred
  rw [mul_assoc, hk1', mul_one, one_mul] at hmul
  exact hmul

/-- Automatic binary-product formula for any homomorphism with invertible `k 1`:
`k (mul2 a b) = k a ⊙ k b ⊙ (k 1)⁻¹`. -/
theorem map_mul2_of_invertible_one (k : NAryHyperringHom R₁ R₂ m n)
    (hk1 : IsInvertible (m := m) (n := n) (k 1)) (a b : R₁) :
    k (mul2 (m := m) (n := n) a b) =
      mul2 (m := m) (n := n) (mul2 (m := m) (n := n) (k a) (k b)) hk1.inv := by
  have hn := KrasnerNAryHyperring.two_le_mul (R := R₁) (m := m) (n := n)
  have hm := k.map_mulN (NAryTuple.pair hn a b 1)
  rw [← mul2_def, NAryTuple.map_pair, mulN_eq_finset_prod (m := m) (n := n)] at hm
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h10 : i1 ≠ i0 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  have hprod :
      (∏ i : Fin n, BinarySlice.mk (m := m) (n := n) (NAryTuple.pair hn (k a) (k b) (k 1) i)) =
        BinarySlice.mk (m := m) (n := n) (k a) * BinarySlice.mk (k b) *
          (BinarySlice.mk (m := m) (n := n) (k 1)) ^ (n - 2) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ i1⟩),
      ← mul_assoc]
    have hrest :
        (∏ i ∈ (Finset.univ.erase i0).erase i1,
          BinarySlice.mk (m := m) (n := n) (NAryTuple.pair hn (k a) (k b) (k 1) i)) =
          (BinarySlice.mk (m := m) (n := n) (k 1)) ^ (n - 2) := by
      have hcongr : ∀ i ∈ (Finset.univ.erase i0).erase i1,
          BinarySlice.mk (m := m) (n := n) (NAryTuple.pair hn (k a) (k b) (k 1) i) =
            BinarySlice.mk (m := m) (n := n) (k 1) := fun i hi ↦ by
        have hne1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
        have hne0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have h0' : i.1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
        have h1' : i.1 ≠ 1 := fun h ↦ hne1 (Fin.ext h)
        exact congrArg BinarySlice.mk (NAryTuple.pair_of_two_le hn (k a) (k b) (k 1) (by omega))
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ i1⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
      rfl
    rw [hrest, NAryTuple.pair_zero, NAryTuple.pair_one]
  rw [hprod, k.map_one_pow_sub_two hk1] at hm
  exact hm

/-- Automatic finite-product formula for any homomorphism with invertible `k 1`: on a nonempty
`(l + 1)`-tuple `v`, `k (∏ v_i) = (∏ k (v_i)) * (k 1)⁻¹ ^ l` in `BinarySlice R₂ m n`. -/
theorem map_finset_prod_of_invertible_one (k : NAryHyperringHom R₁ R₂ m n)
    (hk1 : IsInvertible (m := m) (n := n) (k 1)) :
    ∀ {l : ℕ} (v : Fin (l + 1) → R₁),
      BinarySlice.mk (m := m) (n := n)
          (k (∏ i : Fin (l + 1), BinarySlice.mk (m := m) (n := n) (v i)).val) =
        (∏ i : Fin (l + 1), BinarySlice.mk (m := m) (n := n) (k (v i))) *
          (BinarySlice.mk (m := m) (n := n) hk1.inv) ^ l
  | 0, v => by simp
  | l + 1, v => by
    conv_lhs => rw [Fin.prod_univ_castSucc]
    conv_rhs => rw [Fin.prod_univ_castSucc]
    rw [BinarySlice.val_mul, BinarySlice.val_mk]
    have hmul := k.map_mul2_of_invertible_one hk1
      (∏ i : Fin (l + 1), BinarySlice.mk (m := m) (n := n) (v i.castSucc)).val
      (v (Fin.last (l + 1)))
    have ih := k.map_finset_prod_of_invertible_one hk1 (v ∘ Fin.castSucc)
    apply BinarySlice.ext
    rw [hmul, ← BinarySlice.val_mul, ← BinarySlice.val_mul]
    have hih : BinarySlice.mk (m := m) (n := n)
        (k (∏ i : Fin (l + 1), BinarySlice.mk (m := m) (n := n) (v i.castSucc)).val) =
        (∏ i : Fin (l + 1), BinarySlice.mk (m := m) (n := n) (k (v i.castSucc))) *
          (BinarySlice.mk (m := m) (n := n) hk1.inv) ^ l := ih
    rw [hih]
    simp only [BinarySlice.mk_val, pow_succ]
    ac_rfl

/-- If `k 1 = 1`, then `k` preserves binary slice multiplication `mul2`. -/
theorem map_mul2_of_map_one (k : NAryHyperringHom R₁ R₂ m n) (hk1 : k 1 = 1) (a b : R₁) :
    k (mul2 (m := m) (n := n) a b) = mul2 (m := m) (n := n) (k a) (k b) := by
  have hk1_inv : IsInvertible (m := m) (n := n) (k 1) := by
    rw [hk1]; exact isInvertible_one
  have hinv1 : hk1_inv.inv = 1 := by
    rw [hk1_inv.inv_eq_of_eq (isInvertible_one (R := R₂) (m := m) (n := n)) hk1,
      isInvertible_one_inv]
  rw [k.map_mul2_of_invertible_one hk1_inv a b, hinv1, mul2_one]

/-- If `k` hits `0` anywhere in `R₂`, then automatically `k 0 = 0`. -/
theorem map_zero_of_exists_map_eq_zero (k : NAryHyperringHom R₁ R₂ m n)
    (h0 : ∃ r : R₁, k r = 0) : k 0 = 0 := by
  obtain ⟨r, hr⟩ := h0
  have hn := KrasnerNAryHyperring.two_le_mul (R := R₁) (m := m) (n := n)
  have h := k.map_mulN (NAryTuple.pair hn r 0 1)
  rw [← mul2_def, mul2_zero, NAryTuple.map_pair, hr,
    ← NAryTuple.update_pair_zero hn 0 (k 0) 0 (k 1),
    NAryOp.isZero_iff.mp KrasnerNAryHyperring.mulN_zero ⟨0, by omega⟩] at h
  exact h

/-- If `k 0 = 0`, then `k` strongly preserves binary slice hyperaddition `add2`. -/
theorem map_add2_of_map_zero (k : NAryHyperringHom R₁ R₂ m n) (hk0 : k 0 = 0) (a b : R₁) :
    k '' add2 (m := m) a b = add2 (m := m) (k a) (k b) := by
  have hm := CanonicalNAryHypergroup.two_le (H := R₁) (m := m)
  rw [add2_def, k.map_haddN, NAryTuple.map_pair, hk0, ← add2_def]

/-- If `k 0 = 0`, then `k` preserves additive inverses. -/
theorem map_neg_of_map_zero (k : NAryHyperringHom R₁ R₂ m n) (hk0 : k 0 = 0) (x : R₁) :
    k (-x) = -(k x) := by
  have h0 : (0 : R₂) ∈ add2 (m := m) (k x) (k (-x)) := by
    rw [← k.map_add2_of_map_zero hk0 x (-x)]
    exact ⟨0, zero_mem_add2_iff.mpr rfl, hk0⟩
  exact zero_mem_add2_iff.mp h0

/-- If `k 1 = 1`, then `k` preserves invertibility and inverses. -/
theorem map_isInvertible_of_map_one (k : NAryHyperringHom R₁ R₂ m n) (hk1 : k 1 = 1) {x : R₁}
    (hx : IsInvertible (m := m) (n := n) x) : IsInvertible (m := m) (n := n) (k x) := by
  rw [isInvertible_iff_mul2]
  exact ⟨k hx.inv, by rw [← k.map_mul2_of_map_one hk1, hx.mul2_inv, hk1]⟩

end Basic
end NAryHyperringHom

/-- An isomorphism of commutative unital Krasner `(m, n)`-hyperrings is a bijection preserving
`haddN` (strongly) and `mulN`. -/
structure NAryHyperringEquiv (R₁ : Type*) (R₂ : Type*) (m n : ℕ)
    [CommKrasnerNAryHyperring R₁ m n] [CommKrasnerNAryHyperring R₂ m n] extends R₁ ≃ R₂ where
  /-- Strong preservation of `m`-ary hyperaddition. -/
  map_haddN' : ∀ x : Fin m → R₁,
    toFun '' HasNAryHyperAdd.haddN x = HasNAryHyperAdd.haddN (toFun ∘ x)
  /-- Preservation of `n`-ary multiplication. -/
  map_mulN' : ∀ x : Fin n → R₁,
    toFun (HasNAryMul.mulN x) = HasNAryMul.mulN (toFun ∘ x)

namespace NAryHyperringEquiv
section Basic
variable {R₁ R₂ R₃ : Type*} {m n : ℕ}
variable [CommKrasnerNAryHyperring R₁ m n] [CommKrasnerNAryHyperring R₂ m n]
variable [CommKrasnerNAryHyperring R₃ m n]

/-- `EquivLike` instance viewing a `NAryHyperringEquiv` as an equivalence `R₁ ≃ R₂`. -/
instance instEquivLike : EquivLike (NAryHyperringEquiv R₁ R₂ m n) R₁ R₂ where
  coe f := f.toEquiv
  inv f := f.toEquiv.symm
  left_inv f := f.toEquiv.left_inv
  right_inv f := f.toEquiv.right_inv
  coe_injective' f g h₁ h₂ := by
    cases f; cases g
    congr
    exact Equiv.coe_fn_injective h₁

/-- Extensionality for `NAryHyperringEquiv`: two isomorphisms agree iff they agree pointwise. -/
@[ext] theorem ext {f g : NAryHyperringEquiv R₁ R₂ m n} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Underlying homomorphism of an isomorphism. -/
def toHom (e : NAryHyperringEquiv R₁ R₂ m n) : NAryHyperringHom R₁ R₂ m n where
  toFun := e
  map_haddN' := e.map_haddN'
  map_mulN' := e.map_mulN'

@[simp] lemma toHom_apply (e : NAryHyperringEquiv R₁ R₂ m n) (x : R₁) : e.toHom x = e x := by rfl

/-- Strong preservation of `haddN` under an isomorphism. -/
@[simp] theorem map_haddN (e : NAryHyperringEquiv R₁ R₂ m n) (x : Fin m → R₁) :
    e '' HasNAryHyperAdd.haddN x = HasNAryHyperAdd.haddN (e ∘ x) :=
  e.map_haddN' x

/-- Preservation of `mulN` under an isomorphism. -/
@[simp] theorem map_mulN (e : NAryHyperringEquiv R₁ R₂ m n) (x : Fin n → R₁) :
    e (HasNAryMul.mulN x) = HasNAryMul.mulN (e ∘ x) :=
  e.map_mulN' x

/-- Reflexivity isomorphism. -/
def refl (R : Type*) (m n : ℕ) [CommKrasnerNAryHyperring R m n] :
    NAryHyperringEquiv R R m n where
  toEquiv := Equiv.refl R
  map_haddN' x := by simp
  map_mulN' x := by simp

/-- Inverse isomorphism. -/
def symm (e : NAryHyperringEquiv R₁ R₂ m n) : NAryHyperringEquiv R₂ R₁ m n where
  toEquiv := e.toEquiv.symm
  map_haddN' x := by
    have h := congrArg (e.toEquiv.symm '' ·) (e.map_haddN (e.toEquiv.symm ∘ x))
    have hcomp : ((e : R₁ → R₂) ∘ (e.toEquiv.symm ∘ x)) = x := by
      funext i; exact e.toEquiv.apply_symm_apply (x i)
    rw [hcomp, ← Set.image_comp] at h
    have hid : ((e.toEquiv.symm : R₂ → R₁) ∘ (e : R₁ → R₂)) = _root_.id := by
      funext y; exact e.toEquiv.symm_apply_apply y
    rw [hid, Set.image_id] at h
    exact h.symm
  map_mulN' x := by
    have h := congrArg e.toEquiv.symm (e.map_mulN (e.toEquiv.symm ∘ x))
    have hcomp : ((e : R₁ → R₂) ∘ (e.toEquiv.symm ∘ x)) = x := by
      funext i; exact e.toEquiv.apply_symm_apply (x i)
    rw [hcomp] at h
    change e.toEquiv.symm (e.toEquiv (HasNAryMul.mulN (e.toEquiv.symm ∘ x))) = _ at h
    rw [e.toEquiv.symm_apply_apply] at h
    exact h.symm

/-- Composition of isomorphisms. -/
def trans (e₁ : NAryHyperringEquiv R₁ R₂ m n) (e₂ : NAryHyperringEquiv R₂ R₃ m n) :
    NAryHyperringEquiv R₁ R₃ m n where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_haddN' x := by
    change (e₂ ∘ e₁) '' HasNAryHyperAdd.haddN x = _
    rw [Set.image_comp, e₁.map_haddN, e₂.map_haddN]
    rfl
  map_mulN' x := by
    change e₂ (e₁ (HasNAryMul.mulN x)) = _
    rw [e₁.map_mulN, e₂.map_mulN]
    rfl

/-- Construct a `NAryHyperringEquiv` from a bijective `NAryHyperringHom`. -/
noncomputable def ofBijective (f : NAryHyperringHom R₁ R₂ m n) (hf : Function.Bijective f) :
    NAryHyperringEquiv R₁ R₂ m n where
  toEquiv := Equiv.ofBijective f hf
  map_haddN' := f.map_haddN
  map_mulN' := f.map_mulN

@[simp] lemma ofBijective_apply (f : NAryHyperringHom R₁ R₂ m n) (hf : Function.Bijective f)
    (x : R₁) : ofBijective f hf x = f x := by rfl

end Basic
end NAryHyperringEquiv

/-! ### Section 3: $n$-ary Multiplicative Subsets -/

/-- An `n`-ary multiplicative subset `S` of a commutative unital Krasner `(m, n)`-hyperring `R`
containing the scalar identity `1` and closed under `n`-ary multiplication `mulN`. -/
structure NAryMultSubset (R : Type*) (m n : ℕ) [CommKrasnerNAryHyperring R m n] where
  /-- Underlying carrier set. -/
  carrier : Set R
  /-- The scalar identity `1` belongs to `S`. -/
  one_mem' : (1 : R) ∈ carrier
  /-- Closure under `n`-ary multiplication. -/
  mulN_mem' : ∀ x : Fin n → R, (∀ i, x i ∈ carrier) → HasNAryMul.mulN x ∈ carrier

namespace NAryMultSubset
section Basic
variable {R R' : Type*} {m n : ℕ}
variable [CommKrasnerNAryHyperring R m n] [CommKrasnerNAryHyperring R' m n]

/-- `SetLike` instance viewing a `NAryMultSubset` as a subset of `R`. -/
instance instSetLike : SetLike (NAryMultSubset R m n) R where
  coe := carrier
  coe_injective S T h := by cases S; cases T; congr

/-- Extensionality for `NAryMultSubset`: two multiplicative subsets agree iff their elements do. -/
@[ext] theorem ext {S T : NAryMultSubset R m n} (h : ∀ x, x ∈ S ↔ x ∈ T) : S = T :=
  SetLike.ext h

/-- The scalar identity `1` belongs to every `NAryMultSubset`. -/
@[simp] theorem one_mem (S : NAryMultSubset R m n) : (1 : R) ∈ S := S.one_mem'

/-- Closure of `S` under `n`-ary multiplication `mulN`. -/
theorem mulN_mem (S : NAryMultSubset R m n) {x : Fin n → R} (hx : ∀ i, x i ∈ S) :
    HasNAryMul.mulN x ∈ S := S.mulN_mem' x hx

/-- Closure of `S` under binary slice multiplication `mul2`. -/
theorem mul2_mem (S : NAryMultSubset R m n) {a b : R} (ha : a ∈ S) (hb : b ∈ S) :
    mul2 (m := m) (n := n) a b ∈ S := by
  rw [mul2_def]
  apply S.mulN_mem
  intro i
  by_cases h0 : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, NAryTuple.pair_zero]; exact ha
  · by_cases h1 : i.1 = 1
    · rw [show i = ⟨1, by omega⟩ from Fin.ext h1, NAryTuple.pair_one]; exact hb
    · rw [NAryTuple.pair_of_two_le _ a b 1 (by omega)]; exact S.one_mem

/-- Closure of `S` under finite products in `BinarySlice R m n`. -/
theorem finset_prod_mem (S : NAryMultSubset R m n) {ι : Type*} (t : Finset ι) {f : ι → R}
    (hf : ∀ i ∈ t, f i ∈ S) :
    (∏ i ∈ t, BinarySlice.mk (m := m) (n := n) (f i)).val ∈ S := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [S.one_mem]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, BinarySlice.val_mul, BinarySlice.val_mk]
    exact S.mul2_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Closure of `S` under right-padded `mulN`. -/
theorem mulN_padConst_mem (S : NAryMultSubset R m n) {k : ℕ} (hk : k ≤ n) {v : Fin k → R}
    (hv : ∀ i, v i ∈ S) : HasNAryMul.mulN (NAryTuple.padConst hk 1 v) ∈ S := by
  rw [mulN_padConst_eq_finset_prod (m := m) (n := n)]
  exact S.finset_prod_mem Finset.univ fun i _ ↦ hv i

/-- Closure of `S` under powers in `BinarySlice R m n`. -/
theorem pow_mem (S : NAryMultSubset R m n) {s : R} (hs : s ∈ S) (k : ℕ) :
    ((BinarySlice.mk (m := m) (n := n) s) ^ k).val ∈ S := by
  induction k with
  | zero => simp [S.one_mem]
  | succ k ih =>
    rw [pow_succ, BinarySlice.val_mul, BinarySlice.val_mk]
    exact S.mul2_mem ih hs

/-- Construct a `NAryMultSubset` from a set containing `1` and closed under `mul2`. -/
def ofMul2 (carrier : Set R) (h1 : (1 : R) ∈ carrier)
    (hmul : ∀ a b, a ∈ carrier → b ∈ carrier → mul2 (m := m) (n := n) a b ∈ carrier) :
    NAryMultSubset R m n where
  carrier := carrier
  one_mem' := h1
  mulN_mem' x hx := by
    rw [mulN_eq_finset_prod (m := m) (n := n)]
    have haux : ∀ (t : Finset (Fin n)), (∏ i ∈ t, BinarySlice.mk (m := m) (n := n) (x i)).val ∈
        carrier := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => simpa using h1
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, BinarySlice.val_mul, BinarySlice.val_mk]
        exact hmul _ _ (hx a) ih
    exact haux Finset.univ

/-- Direct image of a `NAryMultSubset` under a homomorphism preserving `1`. -/
def map (k : NAryHyperringHom R R' m n) (hk1 : k 1 = 1) (S : NAryMultSubset R m n) :
    NAryMultSubset R' m n where
  carrier := k '' (S : Set R)
  one_mem' := ⟨1, S.one_mem, hk1⟩
  mulN_mem' y hy := by
    choose x hxS hxy using hy
    refine ⟨HasNAryMul.mulN x, S.mulN_mem hxS, ?_⟩
    rw [k.map_mulN]
    congr 1; funext i; exact hxy i

/-- Membership in the image multiplicative subset `S.map k hk1`. -/
@[simp] theorem mem_map_iff (k : NAryHyperringHom R R' m n) (hk1 : k 1 = 1)
    (S : NAryMultSubset R m n) {y : R'} : y ∈ S.map k hk1 ↔ ∃ s ∈ S, k s = y := by rfl

end Basic
end NAryMultSubset

/-! ### Section 4: $n$-ary Hyperintegral Domains -/

/-- A commutative unital Krasner `(m, n)`-hyperring `R` is an `n`-ary hyperintegral domain if
`mulN x = 0` implies `x i = 0` for some coordinate `i : Fin n` (Ameri–Norouzi). -/
def IsHyperIntegralDomain (R : Type*) (m n : ℕ) [CommKrasnerNAryHyperring R m n] : Prop :=
  ∀ x : Fin n → R, HasNAryMul.mulN x = 0 → ∃ i : Fin n, x i = 0

section Domain
variable {R : Type*} {m n : ℕ} [CommKrasnerNAryHyperring R m n]

/-- Equivalence between `IsHyperIntegralDomain` and absence of binary zero divisors in `mul2`. -/
theorem isHyperIntegralDomain_iff_mul2 :
    IsHyperIntegralDomain R m n ↔
      ∀ a b : R, mul2 (m := m) (n := n) a b = 0 → a = 0 ∨ b = 0 := by
  have hn := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)
  constructor
  · intro hdom a b hab
    rw [mul2_def] at hab
    obtain ⟨i, hi⟩ := hdom (NAryTuple.pair hn a b 1) hab
    by_cases h0 : i.1 = 0
    · left; rw [show i = ⟨0, by omega⟩ from Fin.ext h0, NAryTuple.pair_zero] at hi; exact hi
    · by_cases h1 : i.1 = 1
      · right; rw [show i = ⟨1, by omega⟩ from Fin.ext h1, NAryTuple.pair_one] at hi; exact hi
      · rw [NAryTuple.pair_of_two_le hn a b 1 (by omega)] at hi
        left
        calc a = mul2 (m := m) (n := n) a 1 := (mul2_one a).symm
          _ = 0 := by rw [hi, mul2_zero]
  · intro hmul x hx
    rw [mulN_eq_finset_prod (m := m) (n := n)] at hx
    by_cases h10 : (1 : R) = 0
    · exact ⟨⟨0, by omega⟩, by
        calc x ⟨0, by omega⟩ = mul2 (m := m) (n := n) (x ⟨0, by omega⟩) 1 := (mul2_one _).symm
          _ = 0 := by rw [h10, mul2_zero]⟩
    · have haux' : ∀ (t : Finset (Fin n)),
          (∏ i ∈ t, BinarySlice.mk (m := m) (n := n) (x i)).val = 0 → ∃ i ∈ t, x i = 0 := by
        intro t
        classical
        induction t using Finset.induction_on with
        | empty =>
          intro h; simp only [Finset.prod_empty, BinarySlice.val_one] at h; exact (h10 h).elim
        | insert a s ha ih =>
          intro hprod
          rw [Finset.prod_insert ha, BinarySlice.val_mul, BinarySlice.val_mk] at hprod
          rcases hmul _ _ hprod with ha0 | hs0
          · exact ⟨a, Finset.mem_insert_self a s, ha0⟩
          · obtain ⟨i, hi, hi0⟩ := ih hs0
            exact ⟨i, Finset.mem_insert_of_mem hi, hi0⟩
      obtain ⟨i, _, hi⟩ := haux' Finset.univ hx
      exact ⟨i, hi⟩

/-- In a nontrivial `n`-ary hyperintegral domain, the set `R \ {0}` of nonzero elements is an
`n`-ary multiplicative subset containing `1`. -/
def IsHyperIntegralDomain.nonZeroMultSubset [Nontrivial R]
    (hdom : IsHyperIntegralDomain R m n) : NAryMultSubset R m n where
  carrier := {x : R | x ≠ 0}
  one_mem' := (isInvertible_one (R := R) (m := m) (n := n)).ne_zero
  mulN_mem' x hx hzero := by
    obtain ⟨i, hi⟩ := hdom x hzero
    exact hx i hi

/-- Membership in `hdom.nonZeroMultSubset` holds iff `x ≠ 0`. -/
@[simp] theorem IsHyperIntegralDomain.mem_nonZeroMultSubset_iff [Nontrivial R]
    (hdom : IsHyperIntegralDomain R m n) {x : R} :
    x ∈ hdom.nonZeroMultSubset ↔ x ≠ 0 := by rfl

end Domain

end NAryHyperstructure

end
