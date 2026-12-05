module

public import PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.Constructions
public import PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.PrimeTheory
public import Mathlib.Order.Atoms

import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.Zorn

/-!
# $\mathbf{C}$-Hyperideals, Prime Radicals, Quotients, Products, and Local Hyperrings

This module develops bundled $\mathbf{C}$-hyperideals (`CHyperideal`) and local multiplicative
hyperrings (`IsLocalHyperring`) on top of
`PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring`:

1. **Hyperpower and product helpers**: commutativity interchange `hmulSet_hmulSet_comm`,
   positive-hyperpower product inclusion `hmulPowSucc_hmul_subset`, iterated hyperpower inclusion
   `hmulPowSucc_mul_subset`, product hyperpowers `Prod.mem_hmulPowSucc_iff`, and coordinate
   projections `Prod.fstGoodHom` and `Prod.sndGoodHom`.
2. **Bundled $\mathbf{C}$-hyperideals (`CHyperideal`)**: `SetLike`, `AddSubgroupClass`,
   `CompleteLattice`, closure `cSpan` and Galois insertion `giCSpan`, directed/chain unions, ideal
   multiplication `I * J := cSpan (hmulSet I J)`, and colon $\mathbf{C}$-hyperideals
   `colonSet`, `colon`, and `colonElem`.
3. **Maximal, prime, primary, semiprime, and radicals**: `IsMaximal`, `IsPrime`, `cRadical`,
   `IsPrimary`, `IsSemiprime`, Zorn maximal existence `exists_le_isMaximal`,
   `IsMaximal.isPrime`, and Dasgupta's radical formula
   `mem_cRadical_iff_exists_hmulPowSucc_subset` via `Hyperideal.primeRadical`.
4. **Functoriality and correspondences**: `comap`, `map`, `quotientOrderIso` over `QuotHyperring`,
   `prod` on `R₁ × R₂`, `DiscreteMulHyper.cHyperidealOrderIso`, and `IsLocalHyperring`.

## Main definitions

- `PaperLib.Hyperring.Prod.fstGoodHom`, `PaperLib.Hyperring.Prod.sndGoodHom`: coordinate projection
    good
  homomorphisms on `R₁ × R₂`.
- `PaperLib.Hyperring.CHyperideal`, `PaperLib.Hyperring.CHyperideal.instCompleteLattice`,
  `PaperLib.Hyperring.CHyperideal.cSpan`, `PaperLib.Hyperring.CHyperideal.giCSpan`,
  `PaperLib.Hyperring.CHyperideal.directedUnion`, `PaperLib.Hyperring.CHyperideal.chainUnion`,
  `PaperLib.Hyperring.CHyperideal.instMul`, `PaperLib.Hyperring.CHyperideal.colonSet`,
  `PaperLib.Hyperring.CHyperideal.colon`, `PaperLib.Hyperring.CHyperideal.colonElem`: bundled
  $\mathbf{C}$-hyperideals, lattice operations, closure, products, and colons.
- `PaperLib.Hyperring.CHyperideal.IsMaximal`, `PaperLib.Hyperring.CHyperideal.IsPrime`,
  `PaperLib.Hyperring.CHyperideal.cRadical`, `PaperLib.Hyperring.CHyperideal.IsPrimary`,
  `PaperLib.Hyperring.CHyperideal.IsSemiprime`, `PaperLib.Hyperring.IsLocalHyperring`: maximal,
  prime, primary, semiprime $\mathbf{C}$-hyperideals, prime radicals, and local hyperrings.
- `PaperLib.Hyperring.CHyperideal.comap`, `PaperLib.Hyperring.CHyperideal.map`,
  `PaperLib.Hyperring.CHyperideal.quotientOrderIso`, `PaperLib.Hyperring.CHyperideal.prod`,
  `PaperLib.Hyperring.DiscreteMulHyper.cHyperidealOrderIso`: functoriality, quotient/product
  correspondences, and the discrete ring order isomorphism.

## Main results

- `PaperLib.Hyperring.hmulSet_hmulSet_comm`, `PaperLib.Hyperring.hmulPowSucc_hmul_subset`,
  `PaperLib.Hyperring.hmulPowSucc_mul_subset`, `PaperLib.Hyperring.Prod.mem_hmulPowSucc_iff`:
  hyperpower and product calculus.
- `PaperLib.Hyperring.CHyperideal.exists_le_isMaximal`,
  `PaperLib.Hyperring.CHyperideal.IsMaximal.isPrime`,
  `PaperLib.Hyperring.CHyperideal.mem_cRadical_iff_exists_hmulPowSucc_subset`,
  `PaperLib.Hyperring.CHyperideal.toHyperideal_cRadical`,
  `PaperLib.Hyperring.CHyperideal.cRadical_mul`: Zorn maximal existence, primality of maximal
  $\mathbf{C}$-hyperideals, and Dasgupta's prime-radical formula.
- `PaperLib.Hyperring.CHyperideal.gc_map_comap`,
  `PaperLib.Hyperring.CHyperideal.coe_map_of_surjective_of_ker_le`,
  `PaperLib.Hyperring.IsLocalHyperring.le_maximal`: Galois connection, correspondence theorems,
  and local hyperring maximality.

## References

- R. Rota, *Sugli iperanelli moltiplicativi*, Rend. Mat. (7) **2** (1982), no. 4, 711–724.
- P. Corsini and V. Leoreanu, *Applications of Hyperstructure Theory*, Springer, 2003,
  `doi:10.1007/978-1-4757-3714-1`.
- U. Dasgupta, *On prime and primary hyperideals of a multiplicative hyperring*,
  An. Ştiinţ. Univ. Al. I. Cuza Iaşi. Mat. (N.S.) **58** (2012), no. 1, 19–37,
  `doi:10.2478/v10157-011-0039-7`.
-/

public section

namespace PaperLib.Hyperring

/-! ### Section 1: Additional Hyperpower and Product Calculus -/

section SetCalculus

/-- Setwise interchange `(A ∘ B) ∘ (C ∘ D) = (A ∘ C) ∘ (B ∘ D)` in a commutative multiplicative
hyperring. -/
theorem hmulSet_hmulSet_comm {R : Type*} [AddCommGroup R] [CommMultiplicativeHyperring R] (A B C D :
    Set R) :
    hmulSet (hmulSet A B) (hmulSet C D) = hmulSet (hmulSet A C) (hmulSet B D) := by
  calc hmulSet (hmulSet A B) (hmulSet C D)
      = hmulSet A (hmulSet B (hmulSet C D)) := MultiplicativeHyperring.hmulSet_assoc A B _
    _ = hmulSet A (hmulSet (hmulSet B C) D) := by
        rw [← MultiplicativeHyperring.hmulSet_assoc B C D]
    _ = hmulSet A (hmulSet (hmulSet C B) D) := by rw [MultiplicativeHyperring.hmulSet_comm B C]
    _ = hmulSet A (hmulSet C (hmulSet B D)) := by rw [MultiplicativeHyperring.hmulSet_assoc C B D]
    _ = hmulSet (hmulSet A C) (hmulSet B D) := (MultiplicativeHyperring.hmulSet_assoc A C _).symm

/-- If `d ∈ x ∘ y`, then `d^(n+1) ⊆ x^(n+1) ∘ y^(n+1)` in any commutative multiplicative
hyperring. -/
theorem hmulPowSucc_hmul_subset {R : Type*} [AddCommGroup R] [CommMultiplicativeHyperring R] {x y d
    : R}
    (hd : d ∈ HyperMul.hmul x y) :
    ∀ n : ℕ, hmulPowSucc d n ⊆ hmulSet (hmulPowSucc x n) (hmulPowSucc y n)
  | 0 => by
    rw [hmulPowSucc_zero, hmulPowSucc_zero, hmulPowSucc_zero, hmulSet_singleton_singleton]
    exact Set.singleton_subset_iff.mpr hd
  | n + 1 => by
    rw [hmulPowSucc_succ, ← hmulSet_singleton_right, hmulPowSucc_succ, ← hmulSet_singleton_right,
      hmulPowSucc_succ, ← hmulSet_singleton_right]
    have hstep : hmulSet (hmulPowSucc d n) {d} ⊆
        hmulSet (hmulSet (hmulPowSucc x n) (hmulPowSucc y n)) (hmulSet {x} {y}) := by
      refine hmulSet_mono (hmulPowSucc_hmul_subset hd n) ?_
      rw [hmulSet_singleton_singleton]
      exact Set.singleton_subset_iff.mpr hd
    rwa [hmulSet_hmulSet_comm] at hstep

/-- If `c ∈ z^(n+1)`, then `c^(k+1) ⊆ z^((n+1)*(k+1))` (`n * k + n + k`). -/
theorem hmulPowSucc_mul_subset {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R] {z c : R} {n
    : ℕ}
    (hc : c ∈ hmulPowSucc z n) :
    ∀ k : ℕ, hmulPowSucc c k ⊆ hmulPowSucc z (n * k + n + k)
  | 0 => by simpa using Set.singleton_subset_iff.mpr hc
  | k + 1 => by
    rw [hmulPowSucc_succ, ← hmulSet_singleton_right]
    have ih := hmulPowSucc_mul_subset hc k
    have hsub : hmulSet (hmulPowSucc c k) {c} ⊆
        hmulSet (hmulPowSucc z (n * k + n + k)) (hmulPowSucc z n) :=
      hmulSet_mono ih (Set.singleton_subset_iff.mpr hc)
    rw [MultiplicativeHyperring.hmulPowSucc_add] at hsub
    have hidx : n * k + n + k + n + 1 = n * (k + 1) + n + (k + 1) := by ring
    rwa [hidx] at hsub

end SetCalculus

namespace Prod

/-- Positive hyperpowers on `R₁ × R₂` split coordinatewise. -/
@[simp, grind =] theorem mem_hmulPowSucc_iff {R₁ R₂ : Type*} [AddCommGroup R₁]
    [MultiplicativeHyperring R₁]
    [AddCommGroup R₂] [MultiplicativeHyperring R₂] {p q : R₁ × R₂} {n : ℕ} :
    p ∈ hmulPowSucc q n ↔ p.1 ∈ hmulPowSucc q.1 n ∧ p.2 ∈ hmulPowSucc q.2 n := by
  induction n generalizing p with
  | zero => simp [Prod.ext_iff]
  | succ n ih =>
    simp only [hmulPowSucc_succ, mem_hmulRight_iff, Prod.exists, Prod.mem_hmul_iff, ih]
    exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hpa, hpb⟩ ↦ ⟨⟨a, ha, hpa⟩, ⟨b, hb, hpb⟩⟩,
      fun ⟨⟨a, ha, hpa⟩, ⟨b, hb, hpb⟩⟩ ↦ ⟨a, b, ⟨ha, hb⟩, hpa, hpb⟩⟩

/-- First coordinate projection `R₁ × R₂ → R₁` as a good homomorphism. -/
def fstGoodHom {R₁ R₂ : Type*} [AddCommGroup R₁] [HyperMul R₁] [AddCommGroup R₂]
    [MultiplicativeHyperring R₂] :
    HyperringGoodHom (R₁ × R₂) R₁ where
  toAddMonoidHom := AddMonoidHom.fst R₁ R₂
  image_hmul' p q := by
    ext z
    simp only [Set.mem_image, mem_hmul_iff, Prod.exists]
    refine ⟨fun ⟨_, _, ⟨hz, _⟩, rfl⟩ ↦ hz, fun hz ↦ ?_⟩
    obtain ⟨w, hw⟩ := MultiplicativeHyperring.hmul_nonempty p.2 q.2
    exact ⟨z, w, ⟨hz, hw⟩, rfl⟩

@[simp, grind =] lemma fstGoodHom_apply {R₁ R₂ : Type*} [AddCommGroup R₁] [HyperMul R₁]
    [AddCommGroup R₂] [MultiplicativeHyperring R₂] (p : R₁ × R₂) : fstGoodHom p = p.1 := by rfl

lemma fstGoodHom_surjective {R₁ R₂ : Type*} [AddCommGroup R₁] [HyperMul R₁]
    [AddCommGroup R₂] [MultiplicativeHyperring R₂] : Function.Surjective (fstGoodHom (R₁ := R₁) (R₂
    :=
    R₂)) :=
  fun x ↦ ⟨(x, 0), rfl⟩

/-- Second coordinate projection `R₁ × R₂ → R₂` as a good homomorphism. -/
def sndGoodHom {R₁ R₂ : Type*} [AddCommGroup R₁] [MultiplicativeHyperring R₁] [AddCommGroup R₂]
    [HyperMul R₂] :
    HyperringGoodHom (R₁ × R₂) R₂ where
  toAddMonoidHom := AddMonoidHom.snd R₁ R₂
  image_hmul' p q := by
    ext w
    simp only [Set.mem_image, mem_hmul_iff, Prod.exists]
    refine ⟨fun ⟨_, _, ⟨_, hw⟩, rfl⟩ ↦ hw, fun hw ↦ ?_⟩
    obtain ⟨z, hz⟩ := MultiplicativeHyperring.hmul_nonempty p.1 q.1
    exact ⟨z, w, ⟨hz, hw⟩, rfl⟩

@[simp, grind =] lemma sndGoodHom_apply {R₁ R₂ : Type*} [AddCommGroup R₁] [MultiplicativeHyperring
    R₁]
    [AddCommGroup R₂]
    [HyperMul R₂] (p : R₁ × R₂) : sndGoodHom p = p.2 := by rfl

lemma sndGoodHom_surjective {R₁ R₂ : Type*} [AddCommGroup R₁] [MultiplicativeHyperring R₁]
    [AddCommGroup
    R₂]
    [HyperMul R₂] : Function.Surjective (sndGoodHom (R₁ := R₁) (R₂ := R₂)) :=
  fun y ↦ ⟨(0, y), rfl⟩

end Prod

/-! ### Section 2: Bundled $\mathbf{C}$-Hyperideals and Complete Lattice Structure -/

/-- A bundled **C**-hyperideal of a multiplicative hyperring `R`: a two-sided hyperideal
`toHyperideal : Hyperideal R` satisfying `Hyperideal.IsCHyperideal`. -/
@[ext] structure CHyperideal (R : Type*) [AddCommGroup R] [MultiplicativeHyperring R] where
  /-- Underlying two-sided hyperideal. -/
  toHyperideal : Hyperideal R
  /-- Proof that `toHyperideal` is closed under finite hyperproducts meeting it. -/
  isCHyperideal' : toHyperideal.IsCHyperideal

namespace CHyperideal

section Basic
variable {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R] {I J : CHyperideal R} {x y : R}

/-- `SetLike` instance for `CHyperideal R`. -/
instance instSetLike : SetLike (CHyperideal R) R where
  coe I := (I.toHyperideal : Set R)
  coe_injective I₁ I₂ h := by
    cases I₁; cases I₂; congr; exact SetLike.coe_injective h

/-- `AddSubgroupClass` instance for `CHyperideal R`. -/
instance instAddSubgroupClass : AddSubgroupClass (CHyperideal R) R where
  add_mem {I} := I.toHyperideal.add_mem
  zero_mem {I} := I.toHyperideal.zero_mem
  neg_mem {I} := I.toHyperideal.neg_mem

@[simp, grind =] lemma mem_toHyperideal : x ∈ I.toHyperideal ↔ x ∈ I := Iff.rfl

@[simp] lemma coe_toHyperideal (I : CHyperideal R) : (I.toHyperideal : Set R) = (I : Set R) := by
  rfl

/-- Injectivity of the forgetful map `CHyperideal.toHyperideal`. -/
lemma toHyperideal_injective : Function.Injective (toHyperideal (R := R)) := fun I₁ I₂ h ↦ by
  ext x; exact SetLike.ext_iff.mp h x

/-- Partial order instance on `CHyperideal R` via inclusion. -/
instance instPartialOrder : PartialOrder (CHyperideal R) := .ofSetLike (CHyperideal R)

@[simp] lemma toHyperideal_le_iff : I.toHyperideal ≤ J.toHyperideal ↔ I ≤ J := Iff.rfl

lemma zero_mem (I : CHyperideal R) : (0 : R) ∈ I := I.toHyperideal.zero_mem

lemma add_mem (I : CHyperideal R) {a b : R} (ha : a ∈ I) (hb : b ∈ I) : a + b ∈ I :=
  I.toHyperideal.add_mem ha hb

lemma neg_mem (I : CHyperideal R) {a : R} (ha : a ∈ I) : -a ∈ I := I.toHyperideal.neg_mem ha

lemma sub_mem (I : CHyperideal R) {a b : R} (ha : a ∈ I) (hb : b ∈ I) : a - b ∈ I :=
  I.toHyperideal.sub_mem ha hb

lemma sum_mem (I : CHyperideal R) {ι : Type*} {s : Finset ι} {f : ι → R}
    (h : ∀ i ∈ s, f i ∈ I) : ∑ i ∈ s, f i ∈ I := I.toHyperideal.sum_mem h

/-- Left hyperideal absorption `r ∘ x ⊆ I`. -/
lemma hmul_subset_left (I : CHyperideal R) (r : R) {x : R} (hx : x ∈ I) :
    HyperMul.hmul r x ⊆ (I : Set R) := I.toHyperideal.hmul_subset_left r hx

/-- Right hyperideal absorption `x ∘ r ⊆ I`. -/
lemma hmul_subset_right (I : CHyperideal R) {x : R} (hx : x ∈ I) (r : R) :
    HyperMul.hmul x r ⊆ (I : Set R) := I.toHyperideal.hmul_subset_right hx r

/-- Left setwise hyperideal absorption `A ∘ B ⊆ I` when `B ⊆ I`. -/
lemma hmulSet_subset_left (I : CHyperideal R) (A : Set R) {B : Set R} (hB : B ⊆ (I : Set R)) :
    hmulSet A B ⊆ (I : Set R) :=
  (hmulSet_mono Set.Subset.rfl hB).trans (I.toHyperideal.hmulSet_subset_left A)

/-- Right setwise hyperideal absorption `A ∘ B ⊆ I` when `A ⊆ I`. -/
lemma hmulSet_subset_right (I : CHyperideal R) {A : Set R} (hA : A ⊆ (I : Set R)) (B : Set R) :
    hmulSet A B ⊆ (I : Set R) :=
  (hmulSet_mono hA Set.Subset.rfl).trans (I.toHyperideal.hmulSet_subset_right B)

/-- Positive hyperpowers `hmulPowSucc x n` of any `x ∈ I` remain inside `I`. -/
lemma hmulPowSucc_subset (I : CHyperideal R) {x : R} (hx : x ∈ I) :
    ∀ n : ℕ, hmulPowSucc x n ⊆ (I : Set R)
  | 0 => Set.singleton_subset_iff.mpr hx
  | n + 1 => by
    rw [hmulPowSucc_succ, ← hmulSet_singleton_right]
    exact I.hmulSet_subset_right (I.hmulPowSucc_subset hx n) {x}

/-- Finite hyperproducts `hmulList₁ r l` meeting `I` are contained in `I`. -/
lemma hmulList₁_subset_of_inter (I : CHyperideal R) {r : R} {l : List R}
    (hne : (hmulList₁ r l ∩ (I : Set R)).Nonempty) : hmulList₁ r l ⊆ (I : Set R) :=
  I.isCHyperideal' r l hne

/-- If `x ∘ y` meets `I`, then `x ∘ y ⊆ I`. -/
lemma hmul_subset_of_inter (I : CHyperideal R) {x y : R}
    (hinter : (HyperMul.hmul x y ∩ (I : Set R)).Nonempty) : HyperMul.hmul x y ⊆ (I : Set R) :=
  I.isCHyperideal'.hmul_subset_of_inter hinter

/-- Constructor for **C**-hyperideals in a commutative multiplicative hyperring. -/
def ofComm {S : Type*} [AddCommGroup S] [CommMultiplicativeHyperring S] (H : AddSubgroup S)
    (hmul : ∀ r : S, ∀ {x : S}, x ∈ H → HyperMul.hmul r x ⊆ (H : Set S))
    (hc : ∀ (r : S) (l : List S),
      (hmulList₁ r l ∩ (H : Set S)).Nonempty → hmulList₁ r l ⊆ (H : Set S)) :
    CHyperideal S where
  toHyperideal :=
    { toAddSubgroup := H
      hmul_mem_left' := fun {r _} hx ↦ hmul r hx
      hmul_mem_right' := fun {r z} hx ↦
        CommMultiplicativeHyperring.hmul_comm r z ▸ hmul r hx }
  isCHyperideal' := hc

/-- Arbitrary intersection of a set of **C**-hyperideals. -/
def iInter₂ (𝒮 : Set (CHyperideal R)) : CHyperideal R where
  toHyperideal := sInf (toHyperideal '' 𝒮)
  isCHyperideal' := Hyperideal.isCHyperideal_sInf fun _ ⟨I, _, hI⟩ ↦ hI ▸ I.isCHyperideal'

@[simp, grind =] lemma mem_iInter₂ {𝒮 : Set (CHyperideal R)} {x : R} :
    x ∈ iInter₂ 𝒮 ↔ ∀ I ∈ 𝒮, x ∈ I := by
  change x ∈ sInf (toHyperideal '' 𝒮) ↔ ∀ I ∈ 𝒮, x ∈ I
  rw [Hyperideal.mem_sInf]
  exact ⟨fun h I hI ↦ h I.toHyperideal ⟨I, hI, rfl⟩, fun h _ ⟨I, hI, hEq⟩ ↦ hEq ▸ h I hI⟩

/-- Complete lattice structure on `CHyperideal R`. -/
instance instCompleteLattice : CompleteLattice (CHyperideal R) where
  __ := instPartialOrder
  top := ⟨⊤, Hyperideal.isCHyperideal_top⟩
  le_top _ _ _ := trivial
  bot := iInter₂ Set.univ
  bot_le I _ hx := mem_iInter₂.mp hx I (Set.mem_univ _)
  inf I J :=
    { toHyperideal := I.toHyperideal ⊓ J.toHyperideal
      isCHyperideal' := fun r l ⟨z, hzA, hzI, hzJ⟩ ↦
        Set.subset_inter (I.isCHyperideal' r l ⟨z, hzA, hzI⟩)
          (J.isCHyperideal' r l ⟨z, hzA, hzJ⟩) }
  inf_le_left _ _ _ hx := hx.1
  inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  sup I J := iInter₂ {K : CHyperideal R | I ≤ K ∧ J ≤ K}
  le_sup_left _ _ _ hx := mem_iInter₂.mpr fun _ hK ↦ hK.1 hx
  le_sup_right _ _ _ hx := mem_iInter₂.mpr fun _ hK ↦ hK.2 hx
  sup_le _ _ _ h₁ h₂ _ hx := mem_iInter₂.mp hx _ ⟨h₁, h₂⟩
  sInf := iInter₂
  isGLB_sInf _ := ⟨fun _ hI _ hx ↦ mem_iInter₂.mp hx _ hI,
    fun _ hM _ hx ↦ mem_iInter₂.mpr fun _ hI ↦ hM hI hx⟩
  sSup 𝒮 := iInter₂ {K : CHyperideal R | ∀ I ∈ 𝒮, I ≤ K}
  isLUB_sSup _ := ⟨fun _ hI _ hx ↦ mem_iInter₂.mpr fun _ hK ↦ hK _ hI hx,
    fun _ hM _ hx ↦ mem_iInter₂.mp hx _ hM⟩

@[simp] lemma coe_top : ((⊤ : CHyperideal R) : Set R) = Set.univ := by rfl

@[simp] lemma mem_top (x : R) : x ∈ (⊤ : CHyperideal R) := trivial

@[simp] lemma toHyperideal_top : (⊤ : CHyperideal R).toHyperideal = ⊤ := by rfl

@[simp] lemma coe_inf (I J : CHyperideal R) :
    ((I ⊓ J : CHyperideal R) : Set R) = (I : Set R) ∩ J := by rfl

@[simp, grind =] lemma mem_inf : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

@[simp] lemma toHyperideal_inf (I J : CHyperideal R) :
    (I ⊓ J).toHyperideal = I.toHyperideal ⊓ J.toHyperideal := by rfl

@[simp] lemma coe_sInf (𝒮 : Set (CHyperideal R)) :
    ((sInf 𝒮 : CHyperideal R) : Set R) = ⋂ I ∈ 𝒮, (I : Set R) := by
  ext y; change y ∈ iInter₂ 𝒮 ↔ _; simp

@[simp, grind =] lemma mem_sInf {𝒮 : Set (CHyperideal R)} :
    x ∈ sInf 𝒮 ↔ ∀ I ∈ 𝒮, x ∈ I := mem_iInter₂

@[simp, grind =] lemma mem_iInf {ι : Sort*} {f : ι → CHyperideal R} {x : R} :
    x ∈ ⨅ i, f i ↔ ∀ i, x ∈ f i := by
  change x ∈ sInf (Set.range f) ↔ _
  simp

lemma bot_eq_sInf_univ : (⊥ : CHyperideal R) = sInf Set.univ := by rfl

/-- When `⊥ : Hyperideal R` is a **C**-hyperideal and zero absorbs, `(⊥ : CHyperideal R)` is
`{0}`. -/
lemma mem_bot_of_isCHyperideal [HyperringZeroAbsorb R] (hbot : (⊥ : Hyperideal R).IsCHyperideal)
    {x : R} : x ∈ (⊥ : CHyperideal R) ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ zero_mem _⟩
  let J : CHyperideal R := ⟨⊥, hbot⟩
  exact Hyperideal.mem_bot.mp ((bot_le : (⊥ : CHyperideal R) ≤ J) hx)

/-- Smallest **C**-hyperideal `cSpan X` containing `X : Set R`. -/
def cSpan (X : Set R) : CHyperideal R :=
  ⟨(Hyperideal.span X).cSpan, Hyperideal.isCHyperideal_cSpan _⟩

lemma cSpan_def (X : Set R) :
    cSpan X = ⟨(Hyperideal.span X).cSpan, Hyperideal.isCHyperideal_cSpan _⟩ := by rfl

/-- Generating set `X` is contained in `CHyperideal.cSpan X`. -/
lemma subset_cSpan {X : Set R} : X ⊆ (cSpan X : Set R) :=
  Hyperideal.subset_span.trans (Hyperideal.le_cSpan _)

/-- Universal property `cSpan X ≤ I ↔ X ⊆ I`. -/
lemma cSpan_le {X : Set R} : cSpan X ≤ I ↔ X ⊆ I := by
  change (Hyperideal.span X).cSpan ≤ I.toHyperideal ↔ X ⊆ (I.toHyperideal : Set R)
  rw [Hyperideal.cSpan_le_iff I.isCHyperideal', Hyperideal.span_le]

@[grind =] lemma mem_cSpan_iff {X : Set R} : x ∈ cSpan X ↔ ∀ K : CHyperideal R, X ⊆ K → x ∈ K :=
  ⟨fun hx _ hXK ↦ cSpan_le.mpr hXK hx, fun h ↦ h (cSpan X) subset_cSpan⟩

lemma cSpan_mono {X Y : Set R} (h : X ⊆ Y) : cSpan X ≤ cSpan Y :=
  cSpan_le.mpr (h.trans subset_cSpan)

/-- Galois insertion between `CHyperideal.cSpan` and the set coercion. -/
def giCSpan : GaloisInsertion (cSpan (R := R)) (↑) :=
  ⟨fun X _ ↦ cSpan X, fun _ _ ↦ cSpan_le, fun _ ↦ subset_cSpan, fun _ _ ↦ rfl⟩

lemma sup_eq_cSpan (I J : CHyperideal R) : I ⊔ J = cSpan ((I : Set R) ∪ J) :=
  le_antisymm
    (sup_le (Set.subset_union_left.trans subset_cSpan) (Set.subset_union_right.trans subset_cSpan))
    (cSpan_le.mpr (Set.union_subset (le_sup_left : I ≤ I ⊔ J) (le_sup_right : J ≤ I ⊔ J)))

/-- Directed union of a nonempty directed family of **C**-hyperideals. -/
def directedUnion {ι : Sort*} [Nonempty ι] (I : ι → CHyperideal R)
    (hdir : Directed (· ≤ ·) I) : CHyperideal R where
  toHyperideal :=
    { carrier := ⋃ i, (I i : Set R)
      zero_mem' := by
        inhabit ι
        exact Set.mem_iUnion.mpr ⟨default, (I default).zero_mem⟩
      add_mem' := fun {a b} ha hb ↦ by
        rcases Set.mem_iUnion.mp ha with ⟨i, hi⟩
        rcases Set.mem_iUnion.mp hb with ⟨j, hj⟩
        rcases hdir i j with ⟨k, hik, hjk⟩
        exact Set.mem_iUnion.mpr ⟨k, (I k).add_mem (hik hi) (hjk hj)⟩
      neg_mem' := fun {a} ha ↦ by
        rcases Set.mem_iUnion.mp ha with ⟨i, hi⟩
        exact Set.mem_iUnion.mpr ⟨i, (I i).neg_mem hi⟩
      hmul_mem_left' := fun {r x} hx z hzw ↦ by
        rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
        exact Set.mem_iUnion.mpr ⟨i, (I i).hmul_subset_left r hi hzw⟩
      hmul_mem_right' := fun {r x} hx z hzw ↦ by
        rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
        exact Set.mem_iUnion.mpr ⟨i, (I i).hmul_subset_right hi r hzw⟩ }
  isCHyperideal' := fun r l ⟨z, hzA, hzU⟩ w hwA ↦ by
    rcases Set.mem_iUnion.mp hzU with ⟨i, hzi⟩
    exact Set.mem_iUnion.mpr ⟨i, (I i).isCHyperideal' r l ⟨z, hzA, hzi⟩ hwA⟩

@[grind =] lemma mem_directedUnion_iff {ι : Sort*} [Nonempty ι]
    {I : ι → CHyperideal R} {hdir : Directed (· ≤ ·) I} {x : R} :
    x ∈ directedUnion I hdir ↔ ∃ i, x ∈ I i := Set.mem_iUnion

/-- Chain union of a nonempty chain of **C**-hyperideals. -/
def chainUnion (c : Set (CHyperideal R)) (hc : IsChain (· ≤ ·) c) {I₀ : CHyperideal R}
    (hI₀ : I₀ ∈ c) : CHyperideal R :=
  let _ : Nonempty c := ⟨⟨I₀, hI₀⟩⟩
  directedUnion (fun I : c ↦ (I : CHyperideal R)) fun a b ↦
    (hc.total a.2 b.2).elim (fun hab ↦ ⟨b, hab, le_rfl⟩) (fun hba ↦ ⟨a, le_rfl, hba⟩)

@[grind =] lemma mem_chainUnion_iff {c : Set (CHyperideal R)} {hc : IsChain (· ≤ ·) c}
    {I₀ : CHyperideal R} {hI₀ : I₀ ∈ c} {x : R} :
    x ∈ chainUnion c hc hI₀ ↔ ∃ I ∈ c, x ∈ I := by
  change x ∈ ⋃ I : c, ((I : CHyperideal R) : Set R) ↔ ∃ I ∈ c, x ∈ I
  rw [Set.mem_iUnion]
  exact ⟨fun ⟨I, h⟩ ↦ ⟨I.1, I.2, h⟩, fun ⟨I, hI, hx⟩ ↦ ⟨⟨I, hI⟩, hx⟩⟩

/-- Product `I * J` of two **C**-hyperideals, defined as `cSpan (hmulSet I J)`. -/
instance instMul : Mul (CHyperideal R) where
  mul I J := cSpan (hmulSet (I : Set R) (J : Set R))

lemma mul_def (I J : CHyperideal R) : I * J = cSpan (hmulSet (I : Set R) (J : Set R)) := by rfl

lemma hmulSet_subset_mul (I J : CHyperideal R) :
    hmulSet (I : Set R) (J : Set R) ⊆ ((I * J : CHyperideal R) : Set R) := subset_cSpan

lemma mul_le_left (I J : CHyperideal R) : I * J ≤ I :=
  cSpan_le.mpr (I.hmulSet_subset_right Set.Subset.rfl _)

lemma mul_le_right (I J : CHyperideal R) : I * J ≤ J :=
  cSpan_le.mpr (J.hmulSet_subset_left _ Set.Subset.rfl)

lemma mul_le_inf (I J : CHyperideal R) : I * J ≤ I ⊓ J :=
  le_inf (mul_le_left I J) (mul_le_right I J)

lemma mul_mono {I₁ I₂ J₁ J₂ : CHyperideal R} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    I₁ * J₁ ≤ I₂ * J₂ :=
  cSpan_le.mpr ((hmulSet_mono hI hJ).trans (hmulSet_subset_mul I₂ J₂))

lemma hmul_subset_mul {I J : CHyperideal R} {a b : R} (ha : a ∈ I) (hb : b ∈ J) :
    HyperMul.hmul a b ⊆ ((I * J : CHyperideal R) : Set R) := fun _ hz ↦
  hmulSet_subset_mul I J (mem_hmulSet_iff.mpr ⟨a, ha, b, hb, hz⟩)

/-- Over a multiplicative hyperring with weak identity `1`, `I = ⊤ ↔ 1 ∈ I`. -/
theorem eq_top_iff_one_mem [One R] [IsHyperringIdentity R] {I : CHyperideal R} :
    I = ⊤ ↔ (1 : R) ∈ I := by
  have h := Hyperideal.isProper_iff_one_not_mem (I := I.toHyperideal)
  rw [Hyperideal.isProper_def, ne_eq, not_iff_not] at h
  simpa [← toHyperideal_injective.eq_iff] using h

lemma one_not_mem_of_ne_top [One R] [IsHyperringIdentity R] {I : CHyperideal R} (hI : I ≠ ⊤) :
    (1 : R) ∉ I :=
  fun h1 ↦ hI (eq_top_iff_one_mem.mpr h1)

end Basic

section Colon
variable {R : Type*} [AddCommGroup R] [CommMultiplicativeHyperring R]

/-- Colon **C**-hyperideal `(I : S) = {x | ∀ s ∈ S, x ∘ s ⊆ I}` for `S : Set R`. -/
def colonSet (I : CHyperideal R) (S : Set R) : CHyperideal R :=
  ⟨I.toHyperideal.colonSet S, Hyperideal.isCHyperideal_colonSet I.isCHyperideal' S⟩

@[grind =] lemma mem_colonSet_iff {I : CHyperideal R} {S : Set R} {x : R} :
    x ∈ colonSet I S ↔ ∀ s ∈ S, HyperMul.hmul x s ⊆ (I : Set R) := Iff.rfl

lemma le_colonSet (I : CHyperideal R) (S : Set R) : I ≤ colonSet I S :=
  I.toHyperideal.le_colonSet S

lemma colonSet_mono_left {I J : CHyperideal R} (h : I ≤ J) (S : Set R) :
    colonSet I S ≤ colonSet J S :=
  fun _ hx s hs _ hw ↦ h (hx s hs hw)

lemma colonSet_anti_right (I : CHyperideal R) {S T : Set R} (h : S ⊆ T) :
    colonSet I T ≤ colonSet I S :=
  fun _ hx s hs ↦ hx s (h hs)

/-- Colon **C**-hyperideal `(I : J)` of two **C**-hyperideals. -/
def colon (I J : CHyperideal R) : CHyperideal R := colonSet I (J : Set R)

@[grind =] lemma mem_colon_iff {I J : CHyperideal R} {x : R} :
    x ∈ colon I J ↔ ∀ s ∈ J, HyperMul.hmul x s ⊆ (I : Set R) := Iff.rfl

/-- Principal colon **C**-hyperideal `(I : a) = (I : {a})`. -/
def colonElem (I : CHyperideal R) (a : R) : CHyperideal R := colonSet I {a}

lemma colonElem_def (I : CHyperideal R) (a : R) : colonElem I a = colonSet I {a} := by rfl

@[simp, grind =] lemma mem_colonElem_iff {I : CHyperideal R} {a x : R} :
    x ∈ colonElem I a ↔ HyperMul.hmul x a ⊆ (I : Set R) := by
  simp [colonElem_def, mem_colonSet_iff]

lemma le_colonElem (I : CHyperideal R) (a : R) : I ≤ colonElem I a :=
  I.le_colonSet {a}

/-- `(I : a) ≤ (I : a²)`. -/
lemma colonElem_le_colonSet_hmulPowSucc_one (I : CHyperideal R) (a : R) :
    colonElem I a ≤ colonSet I (hmulPowSucc a 1) := by
  intro x hx z hz w hw
  rw [hmulPowSucc_one] at hz
  have hw' : w ∈ hmulLeft x (HyperMul.hmul a a) := mem_hmulLeft_iff.mpr ⟨z, hz, hw⟩
  rw [hmulLeft_def, ← MultiplicativeHyperring.hmul_assoc, ← hmulRight_def, mem_hmulRight_iff]
    at hw'
  rcases hw' with ⟨u, hu, huw⟩
  exact I.hmul_subset_right (mem_colonElem_iff.mp hx hu) a huw

end Colon

/-! ### Section 3: Maximal, Prime, Primary, Semiprime **C**-Hyperideals and Radicals -/

section MaximalPrimeRadical
variable {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R]

/-- A **C**-hyperideal `M` is maximal if it is a coatom in `CHyperideal R`. -/
def IsMaximal (M : CHyperideal R) : Prop := IsCoatom M

lemma isMaximal_def (M : CHyperideal R) : M.IsMaximal = IsCoatom M := by rfl

@[grind =] lemma isMaximal_iff {M : CHyperideal R} :
    M.IsMaximal ↔ M ≠ ⊤ ∧ ∀ J : CHyperideal R, M < J → J = ⊤ := Iff.rfl

/-- A **C**-hyperideal `P` is prime if `P ≠ ⊤` and `x ∘ y ⊆ P → x ∈ P ∨ y ∈ P`. -/
def IsPrime (P : CHyperideal R) : Prop := P.toHyperideal.IsPrimeHyperideal

lemma isPrime_def (P : CHyperideal R) : P.IsPrime = P.toHyperideal.IsPrimeHyperideal := by rfl

@[grind =] lemma isPrime_iff {P : CHyperideal R} :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ x y : R, HyperMul.hmul x y ⊆ (P : Set R) → x ∈ P ∨ y ∈ P := by
  rw [isPrime_def, Hyperideal.isPrimeHyperideal_iff, Hyperideal.isProper_def, ne_eq, ne_eq,
    ← toHyperideal_top, toHyperideal_injective.eq_iff]
  rfl

lemma IsPrime.ne_top {P : CHyperideal R} (hP : P.IsPrime) : P ≠ ⊤ := (isPrime_iff.mp hP).1

lemma IsPrime.mem_or_mem {P : CHyperideal R} (hP : P.IsPrime) {x y : R}
    (hxy : HyperMul.hmul x y ⊆ (P : Set R)) : x ∈ P ∨ y ∈ P :=
  (isPrime_iff.mp hP).2 x y hxy

/-- Prime radical `√I` of a **C**-hyperideal `I`: intersection of all prime **C**-hyperideals
containing `I` (`⊤` if none exist). -/
def cRadical (I : CHyperideal R) : CHyperideal R :=
  sInf {P : CHyperideal R | P.IsPrime ∧ I ≤ P}

lemma cRadical_def (I : CHyperideal R) :
    cRadical I = sInf {P : CHyperideal R | P.IsPrime ∧ I ≤ P} := by rfl

@[grind =] lemma mem_cRadical_iff {I : CHyperideal R} {x : R} :
    x ∈ cRadical I ↔ ∀ P : CHyperideal R, P.IsPrime → I ≤ P → x ∈ P := by
  rw [cRadical_def, mem_sInf]
  exact ⟨fun h P hP hIP ↦ h P ⟨hP, hIP⟩, fun h P ⟨hP, hIP⟩ ↦ h P hP hIP⟩

lemma le_cRadical (I : CHyperideal R) : I ≤ cRadical I :=
  fun _ hx ↦ mem_cRadical_iff.mpr fun _ _ hIP ↦ hIP hx

lemma cRadical_mono {I J : CHyperideal R} (h : I ≤ J) : cRadical I ≤ cRadical J :=
  fun _ hx ↦ mem_cRadical_iff.mpr fun P hP hJP ↦ mem_cRadical_iff.mp hx P hP (h.trans hJP)

lemma cRadical_le_of_isPrime {I P : CHyperideal R} (hP : P.IsPrime) (hIP : I ≤ P) :
    cRadical I ≤ P :=
  fun _ hx ↦ mem_cRadical_iff.mp hx P hP hIP

@[simp] lemma IsPrime.cRadical_eq {P : CHyperideal R} (hP : P.IsPrime) : cRadical P = P :=
  le_antisymm (cRadical_le_of_isPrime hP le_rfl) (le_cRadical P)

@[simp] lemma cRadical_cRadical (I : CHyperideal R) : cRadical (cRadical I) = cRadical I := by
  refine le_antisymm ?_ (le_cRadical _)
  intro x hx
  rw [mem_cRadical_iff]
  intro P hP hIP
  exact mem_cRadical_iff.mp hx P hP (cRadical_le_of_isPrime hP hIP)

/-- A nonzero proper **C**-hyperideal `Q` is primary if `x ∘ y ⊆ Q` implies `x ∈ Q` or
`y ∈ √Q`. -/
def IsPrimary (Q : CHyperideal R) : Prop :=
  Q ≠ ⊥ ∧ Q ≠ ⊤ ∧ ∀ x y : R, HyperMul.hmul x y ⊆ (Q : Set R) → x ∈ Q ∨ y ∈ cRadical Q

lemma isPrimary_def (Q : CHyperideal R) :
    Q.IsPrimary =
      (Q ≠ ⊥ ∧ Q ≠ ⊤ ∧ ∀ x y : R, HyperMul.hmul x y ⊆ (Q : Set R) → x ∈ Q ∨ y ∈ cRadical Q) := by
  rfl

@[grind =] lemma isPrimary_iff {Q : CHyperideal R} :
    Q.IsPrimary ↔
      Q ≠ ⊥ ∧ Q ≠ ⊤ ∧ ∀ x y : R, HyperMul.hmul x y ⊆ (Q : Set R) → x ∈ Q ∨ y ∈ cRadical Q :=
  Iff.rfl

/-- A proper **C**-hyperideal `I` is semiprime if `x^(k+1) ∘ {y} ⊆ I` implies `x ∘ y ⊆ I`. -/
def IsSemiprime (I : CHyperideal R) : Prop :=
  I ≠ ⊤ ∧ ∀ (x y : R) (k : ℕ),
    hmulSet (hmulPowSucc x k) {y} ⊆ (I : Set R) → HyperMul.hmul x y ⊆ (I : Set R)

lemma isSemiprime_def (I : CHyperideal R) :
    I.IsSemiprime =
      (I ≠ ⊤ ∧ ∀ (x y : R) (k : ℕ),
        hmulSet (hmulPowSucc x k) {y} ⊆ (I : Set R) → HyperMul.hmul x y ⊆ (I : Set R)) := by rfl

@[grind =] lemma isSemiprime_iff {I : CHyperideal R} :
    I.IsSemiprime ↔
      I ≠ ⊤ ∧ ∀ (x y : R) (k : ℕ),
        hmulSet (hmulPowSucc x k) {y} ⊆ (I : Set R) → HyperMul.hmul x y ⊆ (I : Set R) := Iff.rfl

/-- Every prime **C**-hyperideal is semiprime. -/
theorem IsPrime.isSemiprime {P : CHyperideal R} (hP : P.IsPrime) : P.IsSemiprime := by
  refine ⟨hP.ne_top, fun x y k hk ↦ ?_⟩
  have hxy : x ∈ P ∨ y ∈ P := by
    induction k with
    | zero =>
      rw [hmulPowSucc_zero, hmulSet_singleton_singleton] at hk
      exact hP.mem_or_mem hk
    | succ m ih =>
      rw [hmulPowSucc_succ, ← hmulSet_singleton_right] at hk
      have hcomm : hmulSet (hmulSet (hmulPowSucc x m) {x}) {y} =
          hmulSet (hmulPowSucc x m) (HyperMul.hmul x y) := by
        rw [MultiplicativeHyperring.hmulSet_assoc, hmulSet_singleton_singleton]
      obtain ⟨w, hw⟩ := MultiplicativeHyperring.hmulPowSucc_nonempty x m
      obtain ⟨u, hu⟩ := MultiplicativeHyperring.hmul_nonempty x y
      rw [hcomm] at hk
      have hwu : HyperMul.hmul w u ⊆ (P : Set R) := fun z hz ↦
        hk (mem_hmulSet_iff.mpr ⟨w, hw, u, hu, hz⟩)
      rcases hP.mem_or_mem hwu with hwP | huP
      · have hsub : hmulPowSucc x m ⊆ (P : Set R) := by
          rw [hmulPowSucc_eq_hmulList₁] at hw ⊢
          exact P.hmulList₁_subset_of_inter ⟨w, hw, hwP⟩
        exact ih (P.hmulSet_subset_right hsub {y})
      · exact hP.mem_or_mem (P.hmul_subset_of_inter ⟨u, hu, huP⟩)
  exact hxy.elim (fun hx ↦ P.hmul_subset_right hx y) (fun hy ↦ P.hmul_subset_left x hy)

/-- If `x^(n+1) ⊆ P` for a prime **C**-hyperideal `P`, then `x ∈ P`. -/
theorem IsPrime.mem_of_hmulPowSucc_subset {P : CHyperideal R} (hP : P.IsPrime) {x : R} :
    ∀ {n : ℕ}, hmulPowSucc x n ⊆ (P : Set R) → x ∈ P
  | 0, h => h (by simp)
  | k + 1, h => by
    rw [hmulPowSucc_succ, ← hmulSet_singleton_right] at h
    obtain ⟨w, hw⟩ := MultiplicativeHyperring.hmulPowSucc_nonempty x k
    have hwx : HyperMul.hmul w x ⊆ (P : Set R) := fun z hz ↦
      h (mem_hmulSet_iff.mpr ⟨w, hw, x, rfl, hz⟩)
    rcases hP.mem_or_mem hwx with hwP | hxP
    · have hsub : hmulPowSucc x k ⊆ (P : Set R) := by
        rw [hmulPowSucc_eq_hmulList₁] at hw ⊢
        exact P.hmulList₁_subset_of_inter ⟨w, hw, hwP⟩
      exact hP.mem_of_hmulPowSucc_subset hsub
    · exact hxP

/-- If `x^(n+1) ⊆ I`, then `x ∈ √I` in any multiplicative hyperring. -/
lemma mem_cRadical_of_hmulPowSucc_subset {I : CHyperideal R} {x : R} {n : ℕ}
    (hx : hmulPowSucc x n ⊆ (I : Set R)) : x ∈ cRadical I :=
  mem_cRadical_iff.mpr fun _ hP hIP ↦ hP.mem_of_hmulPowSucc_subset (hx.trans hIP)

/-- Over a hyperring with weak identity `1`, if `x^(k+1) ⊆ I` and `I` is semiprime, then
`x ∈ I`. -/
theorem IsSemiprime.mem_of_hmulPowSucc_subset [One R] [IsHyperringIdentity R] {I : CHyperideal R}
    (hI : I.IsSemiprime) {x : R} {k : ℕ} (h : hmulPowSucc x k ⊆ (I : Set R)) : x ∈ I := by
  have hk1 : hmulSet (hmulPowSucc x k) {1} ⊆ (I : Set R) :=
    (hmulSet_mono h Set.Subset.rfl).trans (I.hmulSet_subset_right Set.Subset.rfl _)
  exact hI.2 x 1 k hk1 (IsHyperringIdentity.mem_hmul_one x)

/-- Every proper **C**-hyperideal in a hyperring with weak identity `1` is contained in a maximal
**C**-hyperideal. -/
theorem exists_le_isMaximal [One R] [IsHyperringIdentity R] {I : CHyperideal R} (hI : I ≠ ⊤) :
    ∃ M : CHyperideal R, I ≤ M ∧ M.IsMaximal := by
  let 𝒮 : Set (CHyperideal R) := {J : CHyperideal R | I ≤ J ∧ J ≠ ⊤}
  have hz := zorn_le_nonempty₀ 𝒮 (fun c hcS hc y hy ↦ by
    refine ⟨chainUnion c hc hy, ⟨(hcS hy).1.trans fun _ hx ↦ mem_chainUnion_iff.mpr ⟨y, hy, hx⟩,
      fun htop ↦ ?_⟩, fun z hz _ hx ↦ mem_chainUnion_iff.mpr ⟨z, hz, hx⟩⟩
    have h1 : (1 : R) ∈ chainUnion c hc hy := htop ▸ trivial
    rcases mem_chainUnion_iff.mp h1 with ⟨J, hJc, h1J⟩
    exact one_not_mem_of_ne_top (hcS hJc).2 h1J) I ⟨le_rfl, hI⟩
  rcases hz with ⟨M, hIM, hmax⟩
  refine ⟨M, hIM, hmax.prop.2, fun J hMJ ↦ ?_⟩
  by_contra hJtop
  exact absurd (hmax.le_of_ge ⟨hIM.trans hMJ.le, hJtop⟩ hMJ.le) hMJ.not_ge

end MaximalPrimeRadical

section CommRadical
variable {R : Type*} [AddCommGroup R] [CommMultiplicativeHyperring R]

/-- In a commutative multiplicative hyperring with weak identity `1`, every maximal
**C**-hyperideal is prime. -/
theorem IsMaximal.isPrime [One R] [IsHyperringIdentity R] {M : CHyperideal R} (hM : M.IsMaximal) :
    M.IsPrime := by
  refine isPrime_iff.mpr ⟨hM.1, fun x y hxy ↦ ?_⟩
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨hxM, hyM⟩
  let K : CHyperideal R := M.colonElem y
  have hMK : M ⊔ cSpan {x} ≤ K := sup_le (M.le_colonElem y)
    (cSpan_le.mpr (Set.singleton_subset_iff.mpr (mem_colonElem_iff.mpr hxy)))
  have htop : M ⊔ cSpan {x} = ⊤ := hM.2 (M ⊔ cSpan {x})
    (lt_of_le_of_ne le_sup_left fun hEq ↦ hxM (hEq ▸ (le_sup_right : cSpan {x} ≤ M ⊔ cSpan {x})
      (subset_cSpan rfl)))
  have h1K : (1 : R) ∈ K := hMK (htop ▸ trivial)
  exact hyM (mem_colonElem_iff.mp h1K (IsHyperringIdentity.one_mem_hmul y))

/-- In a commutative multiplicative hyperring with weak identity `1`, the prime radical of any
proper **C**-hyperideal is proper. -/
theorem cRadical_ne_top [One R] [IsHyperringIdentity R] {I : CHyperideal R} (hI : I ≠ ⊤) :
    cRadical I ≠ ⊤ := by
  rcases exists_le_isMaximal hI with ⟨M, hIM, hM⟩
  intro htop
  have hle : cRadical I ≤ M := cRadical_le_of_isPrime hM.isPrime hIM
  rw [htop] at hle
  exact hM.1 (top_le_iff.mp hle)

/-- **Dasgupta (2012), Proposition 3.2**: for any **C**-hyperideal `I` in a commutative
multiplicative hyperring, `a ∈ cRadical I ↔ ∃ n : ℕ, hmulPowSucc a n ⊆ I`. -/
theorem mem_cRadical_iff_exists_hmulPowSucc_subset {I : CHyperideal R} {a : R} :
    a ∈ cRadical I ↔ ∃ n : ℕ, hmulPowSucc a n ⊆ (I : Set R) := by
  constructor
  · intro ha
    by_contra hnot; push Not at hnot
    let 𝒮 : Set (CHyperideal R) :=
      {J : CHyperideal R | I ≤ J ∧ ∀ n : ℕ, ¬(hmulPowSucc a n ⊆ (J : Set R))}
    have hz := zorn_le_nonempty₀ 𝒮 (fun c hcS hc y hy ↦ by
      refine ⟨chainUnion c hc hy, ⟨(hcS hy).1.trans fun _ hx ↦
        mem_chainUnion_iff.mpr ⟨y, hy, hx⟩, fun n hn ↦ ?_⟩,
        fun z hz _ hx ↦ mem_chainUnion_iff.mpr ⟨z, hz, hx⟩⟩
      obtain ⟨z, hz⟩ := MultiplicativeHyperring.hmulPowSucc_nonempty a n
      rcases mem_chainUnion_iff.mp (hn hz) with ⟨J, hJc, hzJ⟩
      have hpow_J : hmulPowSucc a n ⊆ (J : Set R) := by
        rw [hmulPowSucc_eq_hmulList₁] at hz ⊢
        exact J.isCHyperideal' a (List.replicate n a) ⟨z, hz, hzJ⟩
      exact (hcS hJc).2 n hpow_J) I ⟨le_rfl, hnot⟩
    rcases hz with ⟨P, hIP, hPmax⟩
    have hPprime : P.IsPrime := by
      refine isPrime_iff.mpr ⟨fun htop ↦ hPmax.prop.2 0 (htop ▸ Set.subset_univ _),
        fun x y hxy ↦ ?_⟩
      by_contra hxyP; push Not at hxyP
      rcases hxyP with ⟨hxP, hyP⟩
      let J₁ : CHyperideal R := ⟨P.toHyperideal.cInsert x, Hyperideal.isCHyperideal_cInsert _ x⟩
      let J₂ : CHyperideal R := ⟨P.toHyperideal.cInsert y, Hyperideal.isCHyperideal_cInsert _ y⟩
      have hP1 : P < J₁ := lt_of_le_of_ne (P.toHyperideal.le_cInsert x)
        fun hEq ↦ hxP (hEq ▸ P.toHyperideal.mem_cInsert_self x)
      have hP2 : P < J₂ := lt_of_le_of_ne (P.toHyperideal.le_cInsert y)
        fun hEq ↦ hyP (hEq ▸ P.toHyperideal.mem_cInsert_self y)
      have hn1 : ¬(J₁ ∈ 𝒮) := fun hmem ↦ (hPmax.le_of_ge hmem hP1.le).not_gt hP1
      have hn2 : ¬(J₂ ∈ 𝒮) := fun hmem ↦ (hPmax.le_of_ge hmem hP2.le).not_gt hP2
      change ¬(I ≤ J₁ ∧ ∀ n : ℕ, ¬(hmulPowSucc a n ⊆ (J₁ : Set R))) at hn1
      change ¬(I ≤ J₂ ∧ ∀ n : ℕ, ¬(hmulPowSucc a n ⊆ (J₂ : Set R))) at hn2
      have hm : ∃ m : ℕ, hmulPowSucc a m ⊆ (J₁ : Set R) := by
        by_contra hall; push Not at hall
        exact hn1 ⟨hIP.trans (P.toHyperideal.le_cInsert x), hall⟩
      have hn : ∃ n : ℕ, hmulPowSucc a n ⊆ (J₂ : Set R) := by
        by_contra hall; push Not at hall
        exact hn2 ⟨hIP.trans (P.toHyperideal.le_cInsert y), hall⟩
      rcases hm with ⟨m, hm⟩
      rcases hn with ⟨n, hn⟩
      have hmulP : hmulSet (J₁ : Set R) (J₂ : Set R) ⊆ (P : Set R) :=
        Hyperideal.hmulSet_cInsert_subset P.isCHyperideal' hxy
      have hmn : hmulPowSucc a (m + n + 1) ⊆ (P : Set R) := by
        rw [← MultiplicativeHyperring.hmulPowSucc_add]
        exact (hmulSet_mono hm hn).trans hmulP
      exact hPmax.prop.2 (m + n + 1) hmn
    exact hPmax.prop.2 0 (Set.singleton_subset_iff.mpr (mem_cRadical_iff.mp ha P hPprime hIP))
  · rintro ⟨n, hn⟩
    rw [mem_cRadical_iff]
    exact fun P hP hIP ↦ hP.mem_of_hmulPowSucc_subset (hn.trans hIP)

/-- The bundled `CHyperideal.cRadical I` agrees with `I.toHyperideal.primeRadical` when `R` is
commutative. -/
theorem toHyperideal_cRadical (I : CHyperideal R) :
    I.cRadical.toHyperideal = I.toHyperideal.primeRadical := by
  apply SetLike.ext
  intro x
  change x ∈ I.cRadical ↔ x ∈ I.toHyperideal.primeRadical
  rw [mem_cRadical_iff_exists_hmulPowSucc_subset,
    Hyperideal.mem_primeRadical_iff_of_isCHyperideal I.isCHyperideal']
  simp only [coe_toHyperideal]

/-- If `x^2 ⊆ I`, then `x ∈ √I`. -/
lemma mem_cRadical_of_hmulPowSucc_one_subset {I : CHyperideal R} {x : R}
    (hx : hmulPowSucc x 1 ⊆ (I : Set R)) : x ∈ cRadical I :=
  mem_cRadical_iff_exists_hmulPowSucc_subset.mpr ⟨1, hx⟩

/-- `√(I * J) = √I ⊓ √J`. -/
theorem cRadical_mul (I J : CHyperideal R) : cRadical (I * J) = cRadical I ⊓ cRadical J := by
  refine le_antisymm
    (le_inf (cRadical_mono (mul_le_left I J)) (cRadical_mono (mul_le_right I J))) fun x hx ↦ ?_
  rw [mem_inf, mem_cRadical_iff_exists_hmulPowSucc_subset,
    mem_cRadical_iff_exists_hmulPowSucc_subset] at hx
  rcases hx with ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
  refine mem_cRadical_iff_exists_hmulPowSucc_subset.mpr ⟨m + n + 1, ?_⟩
  rw [← MultiplicativeHyperring.hmulPowSucc_add]
  exact (hmulSet_mono hm hn).trans (hmulSet_subset_mul I J)

@[simp] theorem cRadical_mul_self (I : CHyperideal R) : cRadical (I * I) = cRadical I := by
  rw [cRadical_mul, inf_idem]

end CommRadical

/-! ### Section 4: Functoriality, Quotients, Products, and Discrete Isomorphism -/

section MorphismsAndProd
variable {R S : Type*} [AddCommGroup R] [MultiplicativeHyperring R] [AddCommGroup S]
    [MultiplicativeHyperring S]

/-- Pullback of a **C**-hyperideal along a good homomorphism `f : HyperringGoodHom R S`. -/
def comap (f : HyperringGoodHom R S) (J : CHyperideal S) : CHyperideal R :=
  ⟨J.toHyperideal.comap f, J.isCHyperideal'.comap⟩

@[simp] lemma coe_comap (f : HyperringGoodHom R S) (J : CHyperideal S) :
    (comap f J : Set R) = f ⁻¹' (J : Set S) := by rfl

@[simp, grind =] lemma mem_comap {f : HyperringGoodHom R S} {J : CHyperideal S} {x : R} :
    x ∈ comap f J ↔ f x ∈ J := Iff.rfl

/-- Pushforward **C**-hyperideal `map f I = cSpan (f '' I)`. -/
def map (f : HyperringGoodHom R S) (I : CHyperideal R) : CHyperideal S := cSpan (f '' (I : Set R))

lemma map_def (f : HyperringGoodHom R S) (I : CHyperideal R) :
    map f I = cSpan (f '' (I : Set R)) := by rfl

theorem gc_map_comap (f : HyperringGoodHom R S) : GaloisConnection (map f) (comap f) :=
  fun _ J ↦ (cSpan_le (I := J)).trans Set.image_subset_iff

lemma map_mono (f : HyperringGoodHom R S) {I J : CHyperideal R} (h : I ≤ J) :
    map f I ≤ map f J :=
  (gc_map_comap f).monotone_l h

/-- For a surjective good homomorphism `f` with `ker f ⊆ I`, `map f I` equals `f '' I`. -/
theorem coe_map_of_surjective_of_ker_le {f : HyperringGoodHom R S} (hf : Function.Surjective f)
    {I : CHyperideal R} (hker : (f.toAddMonoidHom.ker : Set R) ⊆ I) :
    (map f I : Set S) = f '' (I : Set R) := by
  let J : CHyperideal S :=
    ⟨I.toHyperideal.mapOfSurjective f hf,
     I.isCHyperideal'.mapOfSurjective hf fun x hx ↦ hker hx⟩
  exact Set.Subset.antisymm (cSpan_le.mpr (Set.Subset.refl (J : Set S))) subset_cSpan

theorem mem_map_of_surjective_of_ker_le {f : HyperringGoodHom R S} (hf : Function.Surjective f)
    {I : CHyperideal R} (hker : (f.toAddMonoidHom.ker : Set R) ⊆ I) {y : S} :
    y ∈ map f I ↔ ∃ x ∈ I, f x = y := by
  rw [← SetLike.mem_coe, coe_map_of_surjective_of_ker_le hf hker]
  rfl

theorem comap_map_of_ker_le {f : HyperringGoodHom R S} (hf : Function.Surjective f)
    {I : CHyperideal R} (hker : (f.toAddMonoidHom.ker : Set R) ⊆ I) :
    comap f (map f I) = I := by
  refine le_antisymm (fun x hx ↦ ?_) ((gc_map_comap f).le_u_l I)
  have hfx : f x ∈ map f I := hx
  rcases (mem_map_of_surjective_of_ker_le hf hker).mp hfx with ⟨w, hw, hwx⟩
  have hxw : x - w ∈ (f.toAddMonoidHom.ker : Set R) := by
    change f (x - w) = 0; rw [f.map_sub, hwx, sub_self]
  simpa only [sub_add_cancel] using I.add_mem (hker hxw) hw

theorem map_comap_of_surjective {f : HyperringGoodHom R S} (hf : Function.Surjective f)
    (J : CHyperideal S) : map f (comap f J) = J := by
  refine le_antisymm ((gc_map_comap f).l_u_le J) fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ := hf y
  exact subset_cSpan ⟨x, hy, rfl⟩

/-- Order isomorphism `{J : CHyperideal R // I ≤ J} ≃o CHyperideal (QuotHyperring I.toHyperideal)`.
-/
def quotientOrderIso (I : CHyperideal R) :
    {J : CHyperideal R // I ≤ J} ≃o CHyperideal (QuotHyperring I.toHyperideal) where
  toFun J := map (QuotHyperring.mkHom I.toHyperideal) J.1
  invFun K := ⟨comap (QuotHyperring.mkHom I.toHyperideal) K, fun x hx ↦ by
    change QuotHyperring.of I.toHyperideal x ∈ K
    rw [QuotHyperring.of_eq_zero_iff.mpr hx]
    exact K.zero_mem⟩
  left_inv J := Subtype.ext (comap_map_of_ker_le (QuotHyperring.mkHom_surjective _)
    fun x hx ↦ J.2 (QuotHyperring.of_eq_zero_iff.mp hx))
  right_inv K := map_comap_of_surjective (QuotHyperring.mkHom_surjective _) K
  map_rel_iff' := by
    intro J₁ J₂
    refine ⟨fun hle x hx ↦ ?_, fun hle ↦ map_mono _ hle⟩
    have h1 : QuotHyperring.mkHom I.toHyperideal x ∈
        map (QuotHyperring.mkHom I.toHyperideal) J₁.1 := subset_cSpan ⟨x, hx, rfl⟩
    have h2 : QuotHyperring.mkHom I.toHyperideal x ∈
        map (QuotHyperring.mkHom I.toHyperideal) J₂.1 := hle h1
    have hker : ((QuotHyperring.mkHom I.toHyperideal).toAddMonoidHom.ker : Set R) ⊆ J₂.1 :=
      fun _ hk ↦ J₂.2 (QuotHyperring.of_eq_zero_iff.mp hk)
    rcases (mem_map_of_surjective_of_ker_le (QuotHyperring.mkHom_surjective _) hker).mp h2
      with ⟨w, hw, hwx⟩
    have hxw : x - w ∈ ((QuotHyperring.mkHom I.toHyperideal).toAddMonoidHom.ker : Set R) := by
      change QuotHyperring.mkHom I.toHyperideal (x - w) = 0
      rw [HyperringGoodHom.map_sub, hwx, sub_self]
    simpa only [sub_add_cancel] using J₂.1.add_mem (hker hxw) hw

/-- Product **C**-hyperideal `I₁ × I₂` in `R₁ × R₂`. -/
def prod {R₁ R₂ : Type*} [AddCommGroup R₁] [MultiplicativeHyperring R₁] [AddCommGroup R₂]
    [MultiplicativeHyperring R₂]
    (I₁ : CHyperideal R₁) (I₂ : CHyperideal R₂) : CHyperideal (R₁ × R₂) :=
  ⟨I₁.toHyperideal.prodHyperideal I₂.toHyperideal, I₁.isCHyperideal'.prod I₂.isCHyperideal'⟩

@[simp, grind =] lemma mem_prod_iff {R₁ R₂ : Type*} [AddCommGroup R₁] [MultiplicativeHyperring R₁]
    [AddCommGroup R₂] [MultiplicativeHyperring R₂] {I₁ : CHyperideal R₁} {I₂ : CHyperideal R₂} {p :
    R₁ × R₂} :
    p ∈ prod I₁ I₂ ↔ p.1 ∈ I₁ ∧ p.2 ∈ I₂ := Iff.rfl

lemma prod_ne_top_iff {R₁ R₂ : Type*} [AddCommGroup R₁] [MultiplicativeHyperring R₁] [AddCommGroup
    R₂] [MultiplicativeHyperring R₂]
    {I₁ : CHyperideal R₁} {I₂ : CHyperideal R₂} :
    prod I₁ I₂ ≠ ⊤ ↔ I₁ ≠ ⊤ ∨ I₂ ≠ ⊤ := by
  have h := Hyperideal.isProper_prod_iff (I₁ := I₁.toHyperideal) (I₂ := I₂.toHyperideal)
  have hEq : (prod I₁ I₂).toHyperideal = I₁.toHyperideal.prodHyperideal I₂.toHyperideal := by rfl
  rw [ne_eq, ← toHyperideal_injective.eq_iff, toHyperideal_top, hEq]
  simpa only [Hyperideal.isProper_def, ne_eq, ← toHyperideal_injective.eq_iff,
    toHyperideal_top] using h

end MorphismsAndProd
end CHyperideal

namespace DiscreteMulHyper

/-- Canonical order isomorphism between `Ideal A` and `CHyperideal (DiscreteMulHyper A)` for any
commutative ring `A`. -/
def cHyperidealOrderIso {A : Type*} [CommRing A] :
    Ideal A ≃o CHyperideal (DiscreteMulHyper A) where
  toFun I := ⟨idealOrderIso A I, Hyperideal.isCHyperideal_discrete _⟩
  invFun J := (idealOrderIso A).symm J.toHyperideal
  left_inv I := (idealOrderIso A).left_inv I
  right_inv J := CHyperideal.toHyperideal_injective ((idealOrderIso A).right_inv J.toHyperideal)
  map_rel_iff' := (idealOrderIso A).map_rel_iff'

@[simp, grind =] lemma mem_cHyperidealOrderIso {A : Type*} [CommRing A] (I : Ideal A)
    (x : DiscreteMulHyper A) : x ∈ cHyperidealOrderIso I ↔ x.val ∈ I := Iff.rfl

@[simp, grind =] lemma mem_cHyperidealOrderIso_symm {A : Type*} [CommRing A]
    (I : CHyperideal (DiscreteMulHyper A)) (x : A) :
    x ∈ (cHyperidealOrderIso).symm I ↔ (⟨x⟩ : DiscreteMulHyper A) ∈ I := Iff.rfl

@[simp, grind =] lemma mem_bot_chyperideal {A : Type*} [NonUnitalRing A]
    {x : DiscreteMulHyper A} : x ∈ (⊥ : CHyperideal (DiscreteMulHyper A)) ↔ x = 0 :=
  CHyperideal.mem_bot_of_isCHyperideal (Hyperideal.isCHyperideal_discrete _)

end DiscreteMulHyper

/-- A multiplicative hyperring is local if it possesses a unique maximal **C**-hyperideal. -/
def IsLocalHyperring (R : Type*) [AddCommGroup R] [MultiplicativeHyperring R] : Prop :=
  ∃! M : CHyperideal R, M.IsMaximal

lemma isLocalHyperring_def (R : Type*) [AddCommGroup R] [MultiplicativeHyperring R] :
    IsLocalHyperring R = ∃! M : CHyperideal R, M.IsMaximal := by rfl

@[grind =] lemma isLocalHyperring_iff {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R] :
    IsLocalHyperring R ↔ ∃! M : CHyperideal R, M.IsMaximal := Iff.rfl

/-- Any two maximal **C**-hyperideals of a local multiplicative hyperring coincide. -/
theorem IsLocalHyperring.isMaximal_unique {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R]
    (hloc : IsLocalHyperring R) {M₁ M₂ : CHyperideal R} (h₁ : M₁.IsMaximal) (h₂ : M₂.IsMaximal) :
    M₁ = M₂ := by
  rcases hloc with ⟨M, _, hM⟩
  exact (hM M₁ h₁).trans (hM M₂ h₂).symm

/-- Every proper **C**-hyperideal of a local multiplicative hyperring with weak identity `1` is
contained in its maximal **C**-hyperideal `M`. -/
theorem IsLocalHyperring.le_maximal {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R] [One R]
    [IsHyperringIdentity R] (hloc : IsLocalHyperring R) {M I : CHyperideal R} (hM : M.IsMaximal)
    (hI : I ≠ ⊤) : I ≤ M := by
  rcases CHyperideal.exists_le_isMaximal hI with ⟨M', hIM', hM'⟩
  rwa [hloc.isMaximal_unique hM' hM] at hIM'

end PaperLib.Hyperring

end
