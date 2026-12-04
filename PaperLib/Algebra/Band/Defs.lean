module

public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Multiset.Count

/-!
# Bands, Idylls, and Null-Set Calculus

This module defines the algebraic hierarchy of bands and idylls (Baker–Lorscheid) together with
their fundamental null-set, additive-inverse, sign-unit, null-family, and formal-orthogonality
calculus:

1. **`Band` and `Band.IsIdyll`**: a `Band` equips a `CommMonoidWithZero` with a `nullSet` of
   multisets closed under empty sum, zero-insertion/removal, multiset addition, and scalar
   multiplication, together with unique additive inverses (`existsUnique_add_mem_nullSet`).
   A `Band.IsIdyll` is a nontrivial band in which every nonzero element is a multiplicative unit.
2. **Additive inversion and fundamental involution `eps`**: `Band.addInv` and `Band.eps`
   (`-₁`), with `addInv a = eps B * a`, involutivity, `eps ^ 2 = 1`, and unit membership.
3. **Null families and formal orthogonality**: `Band.IsNullFamily` on finite indexed sets and
   `Band.IsOrthogonal` on `Fin n → B`, with empty, singleton, pair, disjoint-union, scaling,
   congruence, reindexing, and zero-padding/filtering calculus.

## Main declarations

- `Band`: typeclass of bands extending `CommMonoidWithZero`.
- `Band.addInv`, `Band.eps`: unique additive inverse and fundamental involution `-_B 1`.
- `Band.add_addInv_mem_nullSet`, `Band.addInv_eq_iff`, `Band.singleton_mem_nullSet_iff`,
  `Band.addInv_zero`, `Band.addInv_mul_left`, `Band.addInv_eq_eps_mul`, `Band.addInv_addInv`,
  `Band.eps_mul_eps`, `Band.eps_sq`, `Band.eps_pow_mod_two`, `Band.isUnit_eps`: null-set and
  involution calculus.
- `Band.IsNullFamily`, `Band.isNullFamily_empty`, `Band.isNullFamily_singleton`,
  `Band.isNullFamily_pair_eps`, `Band.isNullFamily_union_disjoint`, `Band.isNullFamily_mul_left`,
  `Band.isNullFamily_congr`, `Band.isNullFamily_equiv`, `Band.isNullFamily_filter_ne_zero`,
  `Band.isNullFamily_subset_of_zero_off`: finite null-family API.
- `Band.IsOrthogonal`, `Band.isOrthogonal_def`, `Band.isOrthogonal_symm`: formal orthogonality.
- `Band.IsIdyll`, `Band.isUnit_iff`: idyll typeclass and unit characterization.
-/

@[expose] public section

/-- A band is a commutative monoid with zero equipped with a `nullSet` of finite multisets
containing `0`, invariant under inserting/deleting `0`, closed under multiset addition and
multiplicative scaling, and admitting unique additive inverses. -/
class Band (B : Type*) extends CommMonoidWithZero B where
  /-- The null ideal of formal finite sums equal to zero in the band. -/
  nullSet : Set (Multiset B)
  /-- The empty multiset is null. -/
  zero_mem_nullSet : (0 : Multiset B) ∈ nullSet
  /-- Adding or removing `0` preserves membership in the null set. -/
  zero_cons_mem_nullSet : ∀ s : Multiset B, (0 : B) ::ₘ s ∈ nullSet ↔ s ∈ nullSet
  /-- The null set is closed under multiset addition (concatenation). -/
  add_mem_nullSet : ∀ s t : Multiset B, s ∈ nullSet → t ∈ nullSet → s + t ∈ nullSet
  /-- The null set is closed under scalar multiplication. -/
  mul_mem_nullSet : ∀ (a : B) (s : Multiset B), s ∈ nullSet → s.map (a * ·) ∈ nullSet
  /-- Every element admits a unique additive inverse in the null set. -/
  existsUnique_add_mem_nullSet : ∀ a : B, ∃! b : B, ({a, b} : Multiset B) ∈ nullSet

attribute [simp] Band.zero_mem_nullSet Band.zero_cons_mem_nullSet

namespace Band

section Calculus

/-- The unique additive inverse `-_B a` of `a : B` characterized by `{a, addInv a} ∈ nullSet`. -/
noncomputable def addInv {B : Type*} [Band B] (a : B) : B :=
  Classical.choose (existsUnique_add_mem_nullSet a).exists

/-- The fundamental involution `ε = -_B 1` of a band `B`. -/
noncomputable def eps (B : Type*) [Band B] : B :=
  addInv (1 : B)

variable {B : Type*} [Band B]

/-- The pair `{a, addInv a}` belongs to `nullSet`. -/
theorem add_addInv_mem_nullSet (a : B) : ({a, addInv a} : Multiset B) ∈ nullSet :=
  Classical.choose_spec (existsUnique_add_mem_nullSet a).exists

/-- `addInv a = b` if and only if `{a, b}` lies in `nullSet`. -/
theorem addInv_eq_iff {a b : B} : addInv a = b ↔ ({a, b} : Multiset B) ∈ nullSet :=
  ⟨fun h ↦ h ▸ add_addInv_mem_nullSet a,
    fun h ↦ (existsUnique_add_mem_nullSet a).unique (add_addInv_mem_nullSet a) h⟩

/-- Uniqueness of additive inverses: if `{a, b} ∈ nullSet`, then `b = addInv a`. -/
theorem addInv_unique {a b : B} (h : ({a, b} : Multiset B) ∈ nullSet) : b = addInv a :=
  (addInv_eq_iff.mpr h).symm

/-- A singleton multiset `{a}` is null if and only if `a = 0`. -/
@[simp, grind =]
theorem singleton_mem_nullSet_iff {a : B} : ({a} : Multiset B) ∈ nullSet ↔ a = 0 := by
  constructor
  · intro h
    have h00 : ({(0 : B), (0 : B)} : Multiset B) ∈ nullSet := by
      change (0 : B) ::ₘ (0 : B) ::ₘ (0 : Multiset B) ∈ nullSet
      rw [zero_cons_mem_nullSet, zero_cons_mem_nullSet]
      exact zero_mem_nullSet
    have h0a : ({(0 : B), a} : Multiset B) ∈ nullSet := by
      rw [Multiset.insert_eq_cons]
      exact (zero_cons_mem_nullSet {a}).mpr h
    exact (existsUnique_add_mem_nullSet (0 : B)).unique h0a h00
  · rintro rfl
    change (0 : B) ::ₘ (0 : Multiset B) ∈ nullSet
    rw [zero_cons_mem_nullSet]
    exact zero_mem_nullSet

/-- The additive inverse of `0` is `0`. -/
@[simp]
theorem addInv_zero : addInv (0 : B) = 0 :=
  addInv_eq_iff.mpr (by
    change (0 : B) ::ₘ (0 : B) ::ₘ (0 : Multiset B) ∈ nullSet
    rw [zero_cons_mem_nullSet, zero_cons_mem_nullSet]
    exact zero_mem_nullSet)

/-- Additive inversion commutes with left multiplication: `addInv (a * b) = a * addInv b`. -/
theorem addInv_mul_left (a b : B) : addInv (a * b) = a * addInv b := by
  apply addInv_eq_iff.mpr
  have h := mul_mem_nullSet a ({b, addInv b} : Multiset B) (add_addInv_mem_nullSet b)
  simpa [Multiset.insert_eq_cons] using h

/-- Every additive inverse is given by multiplication by `eps B`: `addInv a = eps B * a`. -/
theorem addInv_eq_eps_mul (a : B) : addInv a = eps B * a := by
  have h := addInv_mul_left a (1 : B)
  simpa [eps, mul_comm] using h

/-- Additive inversion is an involution: `addInv (addInv a) = a`. -/
@[simp]
theorem addInv_addInv (a : B) : addInv (addInv a) = a := by
  apply addInv_eq_iff.mpr
  rw [Multiset.pair_comm]
  exact add_addInv_mem_nullSet a

/-- The pair `{1, eps B}` belongs to `nullSet`. -/
theorem one_add_eps_mem_nullSet : ({(1 : B), eps B} : Multiset B) ∈ nullSet :=
  add_addInv_mem_nullSet (1 : B)

/-- Characterization of `eps B = e` via `{1, e} ∈ nullSet`. -/
theorem eps_eq_iff {e : B} : eps B = e ↔ ({(1 : B), e} : Multiset B) ∈ nullSet :=
  addInv_eq_iff

/-- Multiplication of `eps B` with itself equals `1`. -/
@[simp]
theorem eps_mul_eps : eps B * eps B = 1 := by
  have h := addInv_eq_eps_mul (eps B)
  rw [eps, addInv_addInv] at h
  exact h.symm

/-- Squaring `eps B` equals `1`. -/
@[simp]
theorem eps_sq : eps B ^ 2 = 1 := by
  rw [sq, eps_mul_eps]

/-- Additive power law for `eps B`. -/
theorem eps_pow_add (m n : ℕ) : eps B ^ (m + n) = eps B ^ m * eps B ^ n :=
  pow_add (eps B) m n

/-- Powers of `eps B` depend only on the exponent modulo `2`. -/
theorem eps_pow_mod_two (n : ℕ) : eps B ^ n = eps B ^ (n % 2) := by
  conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, eps_sq, one_pow, one_mul]

/-- The fundamental involution `eps B` is a multiplicative unit. -/
@[simp]
theorem isUnit_eps : IsUnit (eps B) :=
  ⟨⟨eps B, eps B, eps_mul_eps, eps_mul_eps⟩, rfl⟩

end Calculus

section NullFamily

variable {B : Type*} [Band B]

/-- A finite family `(f i)_{i ∈ s}` is null if its image multiset `s.val.map f` lies in
`Band.nullSet`. -/
def IsNullFamily {ι : Type*} (s : Finset ι) (f : ι → B) : Prop :=
  s.val.map f ∈ Band.nullSet

/-- Definitional characterization of `Band.IsNullFamily`. -/
theorem isNullFamily_def {ι : Type*} (s : Finset ι) (f : ι → B) :
    IsNullFamily s f ↔ s.val.map f ∈ Band.nullSet :=
  Iff.rfl

/-- The empty family is always null. -/
@[simp]
theorem isNullFamily_empty {ι : Type*} (f : ι → B) : IsNullFamily (∅ : Finset ι) f := by
  simp [IsNullFamily]

/-- A singleton family `{i}` is null if and only if `f i = 0`. -/
@[simp, grind =]
theorem isNullFamily_singleton {ι : Type*} (i : ι) (f : ι → B) :
    IsNullFamily ({i} : Finset ι) f ↔ f i = 0 := by
  simp [IsNullFamily]

/-- A two-element family `{i, j}` (`i ≠ j`) is null if and only if `f j = eps B * f i`. -/
theorem isNullFamily_pair_eps {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (f : ι → B) : IsNullFamily ({i, j} : Finset ι) f ↔ f j = eps B * f i := by
  rw [IsNullFamily, Finset.insert_val_of_notMem (by simpa using hij), Finset.singleton_val,
    Multiset.map_cons, Multiset.map_singleton, ← Multiset.insert_eq_cons, ← addInv_eq_iff,
    addInv_eq_eps_mul, eq_comm]

/-- Null families are closed under disjoint union (concatenation). -/
theorem isNullFamily_union_disjoint {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    (hst : Disjoint s t) {f : ι → B} (hs : IsNullFamily s f) (ht : IsNullFamily t f) :
    IsNullFamily (s ∪ t) f := by
  rw [IsNullFamily, ← Finset.disjUnion_eq_union s t hst, Finset.disjUnion_val, Multiset.map_add]
  exact add_mem_nullSet _ _ hs ht

/-- Null families are closed under left scalar multiplication. -/
theorem isNullFamily_mul_left {ι : Type*} (s : Finset ι) (a : B) {f : ι → B}
    (hf : IsNullFamily s f) : IsNullFamily s (fun i ↦ a * f i) := by
  rw [IsNullFamily]
  have hmap : s.val.map (fun i ↦ a * f i) = (s.val.map f).map (a * ·) := by
    simp [Multiset.map_map]
  rw [hmap]
  exact mul_mem_nullSet a _ hf

/-- Congruence for `IsNullFamily` under equal index sets and pointwise equal functions on `t`. -/
theorem isNullFamily_congr {ι : Type*} {s t : Finset ι} (hst : s = t) {f g : ι → B}
    (hfg : ∀ i ∈ t, f i = g i) : IsNullFamily s f ↔ IsNullFamily t g := by
  subst hst
  simp only [IsNullFamily]
  rw [Multiset.map_congr rfl (fun i hi ↦ hfg i hi)]

/-- Reindexing invariance of `IsNullFamily` along an equivalence `e : ι ≃ κ`. -/
theorem isNullFamily_equiv {ι κ : Type*} (e : ι ≃ κ) (s : Finset ι) (f : κ → B) :
    IsNullFamily (s.map e.toEmbedding) f ↔ IsNullFamily s (f ∘ e) := by
  simp [IsNullFamily, Finset.map_val, Multiset.map_map]

private theorem replicate_zero_add_mem_nullSet (n : ℕ) (s : Multiset B) :
    Multiset.replicate n (0 : B) + s ∈ Band.nullSet ↔ s ∈ Band.nullSet := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Multiset.replicate_succ, Multiset.cons_add, zero_cons_mem_nullSet, ih]

private theorem filter_ne_zero_mem_nullSet (s : Multiset B) [DecidablePred (· ≠ (0 : B))] :
    s.filter (· ≠ 0) ∈ Band.nullSet ↔ s ∈ Band.nullSet := by
  classical
  have hdecomp : Multiset.replicate (s.count 0) (0 : B) + s.filter (· ≠ 0) = s := by
    apply Multiset.ext.mpr
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    · simp [hx, Multiset.mem_replicate]
  rw [← replicate_zero_add_mem_nullSet (s.count 0) (s.filter (· ≠ 0)), hdecomp]

/-- Filtering out zero-valued indices preserves `IsNullFamily`. -/
theorem isNullFamily_filter_ne_zero {ι : Type*} (s : Finset ι) (f : ι → B)
    [DecidablePred fun i ↦ f i ≠ 0] :
    IsNullFamily (s.filter fun i ↦ f i ≠ 0) f ↔ IsNullFamily s f := by
  classical
  rw [IsNullFamily, IsNullFamily, Finset.filter_val]
  have hfilt : (s.val.filter fun i ↦ f i ≠ 0).map f = (s.val.map f).filter (· ≠ 0) := by
    rw [Multiset.filter_map]
    congr 1
    exact Multiset.filter_congr (fun _ _ ↦ Iff.rfl)
  rw [hfilt, filter_ne_zero_mem_nullSet]

/-- Extending or restricting a finite index set along indices where `f` vanishes preserves
`IsNullFamily`. -/
theorem isNullFamily_subset_of_zero_off {ι : Type*} {s t : Finset ι} (hst : s ⊆ t)
    {f : ι → B} (hzero : ∀ i ∈ t, i ∉ s → f i = 0) :
    IsNullFamily s f ↔ IsNullFamily t f := by
  classical
  have hfilt : s.filter (fun i ↦ f i ≠ 0) = t.filter (fun i ↦ f i ≠ 0) := by
    ext i
    simp only [Finset.mem_filter, ne_eq]
    constructor
    · rintro ⟨his, hfi⟩
      exact ⟨hst his, hfi⟩
    · rintro ⟨hit, hfi⟩
      refine ⟨?_, hfi⟩
      by_contra his
      exact hfi (hzero i hit his)
  rw [← isNullFamily_filter_ne_zero s f, ← isNullFamily_filter_ne_zero t f, hfilt]

end NullFamily

section Orthogonality

variable {B : Type*} [Band B]

/-- Two vectors `x y : Fin n → B` are formally orthogonal if `(x i * y i)_{i}` is a null
family. -/
def IsOrthogonal {n : ℕ} (x y : Fin n → B) : Prop :=
  IsNullFamily Finset.univ fun i ↦ x i * y i

/-- Definitional characterization of `Band.IsOrthogonal`. -/
theorem isOrthogonal_def {n : ℕ} (x y : Fin n → B) :
    IsOrthogonal x y ↔ IsNullFamily Finset.univ fun i ↦ x i * y i :=
  Iff.rfl

/-- Formal orthogonality is symmetric: `IsOrthogonal x y ↔ IsOrthogonal y x`. -/
theorem isOrthogonal_symm {n : ℕ} {x y : Fin n → B} :
    IsOrthogonal x y ↔ IsOrthogonal y x := by
  simp only [IsOrthogonal]
  exact isNullFamily_congr rfl fun i _ ↦ mul_comm (x i) (y i)

end Orthogonality

section Idyll

/-- An idyll is a nontrivial band in which every nonzero element is a multiplicative unit. -/
class IsIdyll (B : Type*) [Band B] : Prop extends Nontrivial B where
  /-- Every nonzero element of an idyll is a multiplicative unit. -/
  isUnit_of_ne_zero : ∀ a : B, a ≠ 0 → IsUnit a

/-- In an idyll, an element is a unit if and only if it is nonzero. -/
@[simp, grind =]
theorem isUnit_iff {B : Type*} [Band B] [IsIdyll B] {a : B} : IsUnit a ↔ a ≠ 0 :=
  ⟨fun ⟨u, hu⟩ ha ↦ by
    have hmul : (u : B) * (u⁻¹ : Bˣ) = 1 := u.mul_inv
    rw [hu, ha, zero_mul] at hmul
    exact zero_ne_one hmul,
    IsIdyll.isUnit_of_ne_zero a⟩

end Idyll

end Band
