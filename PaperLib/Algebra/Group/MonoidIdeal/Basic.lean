module

public import PaperLib.Order.MultiplicativeLattice.Basic
public import Mathlib.Algebra.Group.Ideal
public import Mathlib.Algebra.GroupWithZero.Hom
public import Mathlib.Algebra.Prime.Defs
public import Mathlib.GroupTheory.Congruence.Hom

import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.Zorn

/-!
# Ideals of Pointed Commutative Monoids

This module develops the foundational ideal theory of pointed commutative monoids
(`[CommMonoidWithZero M]`):

- `PaperLib.MonoidIdeal M`: nonempty subsets of `M` closed under multiplication by `M`
  (equivalently, subsets containing `0` and closed under right multiplication), together with the
  canonical equivalence to nonempty `SemigroupIdeal M`s (`toSemigroupIdeal`, `ofSemigroupIdeal`).
- Lattice and quantale structure: `CompleteDistribLattice (MonoidIdeal M)` with `⊥ = {0}`,
  `⊤ = univ`, `⊓ = (· ∩ ·)`, `⊔ = (· ∪ ·)`, `sInf`, and `sSup`; `CommMonoid (MonoidIdeal M)`
  under setwise ideal multiplication with identity `⊤`, `IsQuantale (MonoidIdeal M)`, and
  `MultiplicativeLattice.IsIntegral (MonoidIdeal M)`.
- Generation, colon ideals, radicals, and Rees congruences: `MonoidIdeal.span`,
  `MonoidIdeal.colon`, `MonoidIdeal.radical`, `MonoidIdeal.reesCon`, together with residuation
  (`le_colon_iff`, `colon_coe_eq_residual`) and colon calculus (`colon_mul`, `colon_comm`,
  `colon_iSup`, `iInf_colon`).
- Spectral classes and irreducible ideal theorems: `MonoidIdeal.nonUnitsIdeal`,
  `MonoidIdeal.IsProper`, `MonoidIdeal.IsMaximal`, `MonoidIdeal.IsPrime`,
  `MonoidIdeal.IsSemiprime`, `MonoidIdeal.IsPrimary`, `MonoidIdeal.IsIrreducible`,
  `MonoidIdeal.IsStronglyIrreducible`, bridges to `MultiplicativeLattice`, elementwise
  irreducibility and comparability criteria, existence of minimal irreducible ideals over proper
  ideals, the irreducible intersection representation, and congruence-based pullback preservation.

## Main definitions

- `PaperLib.MonoidIdeal`, `PaperLib.MonoidIdeal.toSemigroupIdeal`,
  `PaperLib.MonoidIdeal.ofSemigroupIdeal`, `PaperLib.MonoidIdeal.equivNonemptySemigroupIdeal`.
- `PaperLib.MonoidIdeal.instCompleteDistribLattice`, `PaperLib.MonoidIdeal.instCommMonoid`,
  `PaperLib.MonoidIdeal.instIsQuantale`, `PaperLib.MonoidIdeal.instIsIntegral`.
- `PaperLib.MonoidIdeal.span`, `PaperLib.MonoidIdeal.colon`, `PaperLib.MonoidIdeal.radical`,
  `PaperLib.MonoidIdeal.reesCon`, `PaperLib.MonoidIdeal.nonUnitsIdeal`,
  `PaperLib.MonoidIdeal.comap`, `PaperLib.MonoidIdeal.map`.
- `PaperLib.MonoidIdeal.IsProper`, `PaperLib.MonoidIdeal.IsMaximal`,
  `PaperLib.MonoidIdeal.IsPrime`, `PaperLib.MonoidIdeal.IsSemiprime`,
  `PaperLib.MonoidIdeal.IsPrimary`, `PaperLib.MonoidIdeal.IsIrreducible`,
  `PaperLib.MonoidIdeal.IsStronglyIrreducible`.

## Main results

- `PaperLib.MonoidIdeal.nonUnitsIdeal_isMaximal`,
  `PaperLib.MonoidIdeal.le_nonUnitsIdeal_of_isProper`,
  `PaperLib.MonoidIdeal.isPrime_iff_mul_le`, `PaperLib.MonoidIdeal.isSemiprime_iff_sq_le`,
  `PaperLib.MonoidIdeal.isIrreducible_iff_isStronglyIrreducible`,
  `PaperLib.MonoidIdeal.isIrreducible_iff_span_singleton_inf_le`,
  `PaperLib.MonoidIdeal.forall_isProper_isIrreducible_iff_total`,
  `PaperLib.MonoidIdeal.IsPrime.isStronglyIrreducible`,
  `PaperLib.MonoidIdeal.isPrime_iff_isProper_and_isSemiprime_and_isIrreducible`,
  `PaperLib.MonoidIdeal.exists_minimal_isIrreducible_le`,
  `PaperLib.MonoidIdeal.sInf_isIrreducible_eq`,
  `PaperLib.MonoidIdeal.isIrreducible_comap_of_surjective_ker_le_reesCon`,
  `PaperLib.MonoidIdeal.isIrreducible_colon_singleton`.

## References

* [P. A. Grillet, *Commutative Semigroups*][grillet_2001] (2001), Kluwer Academic Publishers,
  doi:10.1007/978-1-4757-3389-1.
* [A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups, Volume
  I*][clifford_preston_1961] (1961), American Mathematical Society, doi:10.1090/surv/007.1.
* [F. Halter-Koch, *Ideal Systems: An Introduction to Multiplicative Ideal
  Theory*][halter_koch_1998] (1998), Marcel Dekker.
* [D. D. Anderson and E. W. Johnson, *Dilworth's principal elements*][anderson_johnson_1996]
  (1996), Algebra Universalis, doi:10.1007/bf01236764.
* [D. N. Yetter, *Quantales and (noncommutative) linear logic*][yetter_1990] (1990), The Journal
  of Symbolic Logic, doi:10.2307/2274953.
-/

public section

open Set

namespace PaperLib

/-- An ideal of a pointed commutative monoid `M` is a nonempty subset closed under multiplication
by `M` (equivalently, a subset containing `0` and closed under right multiplication). -/
structure MonoidIdeal (M : Type*) [CommMonoidWithZero M] where
  /-- The underlying subset of `M`. -/
  carrier : Set M
  /-- Every ideal of a pointed monoid contains `0`. -/
  zero_mem' : (0 : M) ∈ carrier
  /-- An ideal is closed under multiplication by arbitrary elements of `M`. -/
  mul_mem' : ∀ {x : M}, x ∈ carrier → ∀ m : M, x * m ∈ carrier

namespace MonoidIdeal

section Core

variable {M : Type*} [CommMonoidWithZero M]

instance : SetLike (MonoidIdeal M) M where
  coe I := I.carrier
  coe_injective := fun I J h ↦ by cases I; cases J; congr

@[simp]
lemma mem_carrier {I : MonoidIdeal M} {x : M} : x ∈ I.carrier ↔ x ∈ I := Iff.rfl

@[simp]
lemma mem_mk {s : Set M} {hz : (0 : M) ∈ s} {hm : ∀ {x : M}, x ∈ s → ∀ m : M, x * m ∈ s}
    {x : M} : x ∈ (⟨s, hz, hm⟩ : MonoidIdeal M) ↔ x ∈ s := Iff.rfl

@[simp]
lemma coe_mk {s : Set M} {hz : (0 : M) ∈ s} {hm : ∀ {x : M}, x ∈ s → ∀ m : M, x * m ∈ s} :
    ((⟨s, hz, hm⟩ : MonoidIdeal M) : Set M) = s := rfl

@[ext]
theorem ext {I J : MonoidIdeal M} (h : ∀ x : M, x ∈ I ↔ x ∈ J) : I = J :=
  SetLike.ext h

/-- Every ideal of a pointed commutative monoid contains `0`. -/
@[simp]
lemma zero_mem (I : MonoidIdeal M) : (0 : M) ∈ I := I.zero_mem'

/-- Ideals are closed under right multiplication by elements of `M`. -/
lemma mul_mem_right {I : MonoidIdeal M} {x : M} (hx : x ∈ I) (m : M) : x * m ∈ I :=
  I.mul_mem' hx m

/-- Ideals are closed under left multiplication by elements of `M`. -/
lemma mul_mem_left {I : MonoidIdeal M} (m : M) {x : M} (hx : x ∈ I) : m * x ∈ I := by
  rw [mul_comm]
  exact I.mul_mem' hx m

/-- Every ideal of a pointed commutative monoid is nonempty. -/
lemma nonempty (I : MonoidIdeal M) : (I : Set M).Nonempty := ⟨0, I.zero_mem⟩

/-- View a `MonoidIdeal M` as a `SemigroupIdeal M`. -/
@[expose]
def toSemigroupIdeal (I : MonoidIdeal M) : SemigroupIdeal M where
  carrier := I.carrier
  smul_mem' m _ hx := I.mul_mem_left m hx

/-- Definitional unfolding of `MonoidIdeal.toSemigroupIdeal`. -/
lemma toSemigroupIdeal_def (I : MonoidIdeal M) :
    I.toSemigroupIdeal = ⟨I.carrier, fun m _ hx ↦ I.mul_mem_left m hx⟩ := by rfl

@[simp, grind =]
lemma mem_toSemigroupIdeal {I : MonoidIdeal M} {x : M} :
    x ∈ I.toSemigroupIdeal ↔ x ∈ I := Iff.rfl

/-- Construct a `MonoidIdeal M` from a nonempty `SemigroupIdeal M`. -/
def ofSemigroupIdeal (I : SemigroupIdeal M) (hne : (I : Set M).Nonempty) : MonoidIdeal M where
  carrier := I
  zero_mem' := by
    obtain ⟨x, hx⟩ := hne
    have h0 : (0 : M) * x ∈ I := I.mul_mem 0 hx
    simpa only [zero_mul, SetLike.mem_coe] using h0
  mul_mem' {x} hx m := by
    change x * m ∈ I
    rw [mul_comm]
    exact I.mul_mem m hx

/-- Definitional unfolding of `MonoidIdeal.ofSemigroupIdeal`. -/
lemma ofSemigroupIdeal_def (I : SemigroupIdeal M) (hne : (I : Set M).Nonempty) :
    ofSemigroupIdeal I hne =
      { carrier := I
        zero_mem' := by
          obtain ⟨x, hx⟩ := hne
          have h0 : (0 : M) * x ∈ I := I.mul_mem 0 hx
          simpa only [zero_mul, SetLike.mem_coe] using h0
        mul_mem' := fun {x} hx m ↦ by
          change x * m ∈ I
          rw [mul_comm]
          exact I.mul_mem m hx } := by rfl

@[simp, grind =]
lemma mem_ofSemigroupIdeal {I : SemigroupIdeal M} {hne : (I : Set M).Nonempty} {x : M} :
    x ∈ ofSemigroupIdeal I hne ↔ x ∈ I := by rfl

@[simp]
lemma ofSemigroupIdeal_toSemigroupIdeal (I : MonoidIdeal M) :
    ofSemigroupIdeal I.toSemigroupIdeal I.nonempty = I := by rfl

@[simp]
lemma toSemigroupIdeal_ofSemigroupIdeal (I : SemigroupIdeal M) (hne : (I : Set M).Nonempty) :
    (ofSemigroupIdeal I hne).toSemigroupIdeal = I := by rfl

/-- Bijection between `MonoidIdeal M` and nonempty `SemigroupIdeal M`s. -/
def equivNonemptySemigroupIdeal :
    MonoidIdeal M ≃ {I : SemigroupIdeal M // (I : Set M).Nonempty} where
  toFun I := ⟨I.toSemigroupIdeal, I.nonempty⟩
  invFun I := ofSemigroupIdeal I.1 I.2
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

@[simp, grind =]
lemma equivNonemptySemigroupIdeal_apply (I : MonoidIdeal M) :
    (equivNonemptySemigroupIdeal I).1 = I.toSemigroupIdeal := by rfl

@[simp, grind =]
lemma equivNonemptySemigroupIdeal_symm_apply (I : {J : SemigroupIdeal M // (J : Set M).Nonempty}) :
    equivNonemptySemigroupIdeal.symm I = ofSemigroupIdeal I.1 I.2 := by rfl

end Core

/-! ### Complete Distributive Lattice Structure -/

section Lattice

variable {M : Type*} [CommMonoidWithZero M]

instance instCompleteLattice : CompleteLattice (MonoidIdeal M) where
  le I J := (I : Set M) ⊆ J
  lt I J := (I : Set M) ⊆ J ∧ ¬ (J : Set M) ⊆ I
  le_refl _ _ h := h
  le_trans _ _ _ h₁ h₂ _ h := h₂ (h₁ h)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h₁ h₂ := ext fun _ ↦ ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩
  bot :=
    { carrier := {0}
      zero_mem' := rfl
      mul_mem' := fun hx m ↦ by simp only [Set.mem_singleton_iff] at hx ⊢; rw [hx, zero_mul] }
  top :=
    { carrier := Set.univ
      zero_mem' := Set.mem_univ 0
      mul_mem' := fun _ _ ↦ Set.mem_univ _ }
  bot_le I _ hx := (Set.mem_singleton_iff.mp hx).symm ▸ I.zero_mem
  le_top _ _ _ := Set.mem_univ _
  inf I J :=
    { carrier := (I : Set M) ∩ J
      zero_mem' := ⟨I.zero_mem, J.zero_mem⟩
      mul_mem' := fun hx m ↦ ⟨I.mul_mem_right hx.1 m, J.mul_mem_right hx.2 m⟩ }
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  sup I J :=
    { carrier := (I : Set M) ∪ J
      zero_mem' := Or.inl I.zero_mem
      mul_mem' := fun hx m ↦
        hx.elim (fun h ↦ Or.inl (I.mul_mem_right h m)) (fun h ↦ Or.inr (J.mul_mem_right h m)) }
  le_sup_left _ _ _ h := Or.inl h
  le_sup_right _ _ _ h := Or.inr h
  sup_le _ _ _ h₁ h₂ _ h := h.elim (fun ha ↦ h₁ ha) (fun hb ↦ h₂ hb)
  sInf S :=
    { carrier := ⋂ I ∈ S, (I : Set M)
      zero_mem' := Set.mem_biInter fun I _ ↦ I.zero_mem
      mul_mem' := fun hx m ↦ Set.mem_biInter fun I hI ↦
        I.mul_mem_right (Set.mem_iInter₂.mp hx I hI) m }
  isGLB_sInf S :=
    ⟨fun _ hI _ hx ↦ Set.mem_iInter₂.mp hx _ hI,
     fun _ hb _ hx ↦ Set.mem_iInter₂.mpr fun _ hI ↦ hb hI hx⟩
  sSup S :=
    { carrier := {0} ∪ ⋃ I ∈ S, (I : Set M)
      zero_mem' := Or.inl rfl
      mul_mem' := by
        rintro z hz m
        rcases Set.mem_union _ _ _ |>.mp hz with hz0 | hx
        · exact Or.inl ((Set.mem_singleton_iff.mp hz0).symm ▸ zero_mul m)
        · obtain ⟨I, hI, hxI⟩ := Set.mem_iUnion₂.mp hx
          exact Or.inr (Set.mem_biUnion hI (I.mul_mem_right hxI m)) }
  isLUB_sSup S :=
    ⟨fun _ hI _ hx ↦ Or.inr (Set.mem_biUnion hI hx),
     fun J hb _ hx ↦ by
       rcases hx with rfl | hx
       · exact J.zero_mem
       · obtain ⟨I, hI, hxI⟩ := Set.mem_iUnion₂.mp hx
         exact hb hI hxI⟩

instance instCompleteDistribLattice : CompleteDistribLattice (MonoidIdeal M) :=
  CompleteDistribLattice.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun I S x hx ↦ by
        obtain ⟨hxI, hxS⟩ := hx
        rcases hxS with rfl | hxS
        · exact zero_mem _
        · obtain ⟨J, hJ, hxJ⟩ := Set.mem_iUnion₂.mp hxS
          have hmem : x ∈ I ⊓ J := ⟨hxI, hxJ⟩
          exact le_iSup₂ (f := fun J _ ↦ I ⊓ J) J hJ hmem
      iInf_sup_le_sup_sInf := fun I S x hx ↦ by
        change x ∈ I ⊔ sInf S
        by_cases hxI : x ∈ I
        · exact Or.inl hxI
        · refine Or.inr (Set.mem_iInter₂.mpr fun J hJ ↦ ?_)
          have h1 : x ∈ ⨅ _ : J ∈ S, I ⊔ J :=
            Set.mem_iInter₂.mp hx (⨅ _ : J ∈ S, I ⊔ J) ⟨J, rfl⟩
          have hxIJ : x ∈ I ⊔ J := Set.mem_iInter₂.mp h1 (I ⊔ J) ⟨hJ, rfl⟩
          exact hxIJ.resolve_left hxI }

instance : Inhabited (MonoidIdeal M) := ⟨⊥⟩

@[simp, grind =]
lemma coe_bot : ((⊥ : MonoidIdeal M) : Set M) = {0} := rfl

@[simp, grind =]
lemma mem_bot {x : M} : x ∈ (⊥ : MonoidIdeal M) ↔ x = 0 := Iff.rfl

@[simp, grind =]
lemma coe_top : ((⊤ : MonoidIdeal M) : Set M) = Set.univ := rfl

@[simp]
lemma mem_top {x : M} : x ∈ (⊤ : MonoidIdeal M) := trivial

@[simp, grind =]
lemma coe_inf (I J : MonoidIdeal M) : ((I ⊓ J : MonoidIdeal M) : Set M) = (I : Set M) ∩ J := rfl

@[simp, grind =]
lemma mem_inf {I J : MonoidIdeal M} {x : M} : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

@[simp, grind =]
lemma coe_sup (I J : MonoidIdeal M) : ((I ⊔ J : MonoidIdeal M) : Set M) = (I : Set M) ∪ J := rfl

@[simp, grind =]
lemma mem_sup {I J : MonoidIdeal M} {x : M} : x ∈ I ⊔ J ↔ x ∈ I ∨ x ∈ J := Iff.rfl

@[simp, grind =]
lemma coe_sInf (S : Set (MonoidIdeal M)) :
    ((sInf S : MonoidIdeal M) : Set M) = ⋂ I ∈ S, (I : Set M) := rfl

@[simp, grind =]
lemma mem_sInf {S : Set (MonoidIdeal M)} {x : M} : x ∈ sInf S ↔ ∀ I ∈ S, x ∈ I := by
  change x ∈ (⋂ I ∈ S, (I : Set M)) ↔ _
  simp only [Set.mem_iInter, SetLike.mem_coe]

@[simp, grind =]
lemma mem_iInf {ι : Sort*} {f : ι → MonoidIdeal M} {x : M} :
    x ∈ (⨅ i, f i) ↔ ∀ i, x ∈ f i := by
  rw [iInf, mem_sInf]
  exact ⟨fun h i ↦ h (f i) ⟨i, rfl⟩, by rintro h _ ⟨i, rfl⟩; exact h i⟩

@[simp, grind =]
lemma coe_sSup (S : Set (MonoidIdeal M)) :
    ((sSup S : MonoidIdeal M) : Set M) = {0} ∪ ⋃ I ∈ S, (I : Set M) := rfl

@[simp, grind =]
lemma mem_sSup {S : Set (MonoidIdeal M)} {x : M} :
    x ∈ sSup S ↔ x = 0 ∨ ∃ I ∈ S, x ∈ I := by
  change x ∈ ({0} ∪ ⋃ I ∈ S, (I : Set M)) ↔ _
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop, SetLike.mem_coe]

lemma mem_sSup_of_nonempty {S : Set (MonoidIdeal M)} (hS : S.Nonempty) {x : M} :
    x ∈ sSup S ↔ ∃ I ∈ S, x ∈ I := by
  rw [mem_sSup]
  refine ⟨fun h ↦ h.elim (fun hx ↦ ?_) id, fun h ↦ Or.inr h⟩
  obtain ⟨I, hI⟩ := hS
  exact ⟨I, hI, hx ▸ I.zero_mem⟩

@[simp, grind =]
lemma mem_iSup {ι : Sort*} {f : ι → MonoidIdeal M} {x : M} :
    x ∈ (⨆ i, f i) ↔ x = 0 ∨ ∃ i, x ∈ f i := by
  rw [iSup, mem_sSup]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨_, ⟨i, rfl⟩, hx⟩
    exact ⟨i, hx⟩
  · rintro ⟨i, hx⟩
    exact ⟨f i, ⟨i, rfl⟩, hx⟩

lemma mem_iSup_of_nonempty {ι : Sort*} [Nonempty ι] {f : ι → MonoidIdeal M} {x : M} :
    x ∈ (⨆ i, f i) ↔ ∃ i, x ∈ f i := by
  rw [mem_iSup]
  refine ⟨fun h ↦ h.elim (fun hx ↦ ?_) id, fun h ↦ Or.inr h⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨i₀, hx ▸ (f i₀).zero_mem⟩

end Lattice

/-! ### Ideal Multiplication and Integral Quantale Structure -/

section Mul

variable {M : Type*} [CommMonoidWithZero M]

instance : Mul (MonoidIdeal M) where
  mul I J :=
    { carrier := {z : M | ∃ i ∈ I, ∃ j ∈ J, i * j = z}
      zero_mem' := ⟨0, I.zero_mem, 0, J.zero_mem, zero_mul 0⟩
      mul_mem' := by
        rintro _ ⟨i, hi, j, hj, rfl⟩ m
        exact ⟨i, hi, j * m, J.mul_mem_right hj m, (mul_assoc i j m).symm⟩ }

instance : One (MonoidIdeal M) := ⟨⊤⟩

@[simp, grind =]
lemma mem_mul {I J : MonoidIdeal M} {z : M} :
    z ∈ I * J ↔ ∃ i ∈ I, ∃ j ∈ J, i * j = z := Iff.rfl

lemma mul_mem_mul {I J : MonoidIdeal M} {i j : M} (hi : i ∈ I) (hj : j ∈ J) :
    i * j ∈ I * J :=
  ⟨i, hi, j, hj, rfl⟩

@[simp, grind =]
lemma one_eq_top : (1 : MonoidIdeal M) = ⊤ := rfl

instance instCommMonoid : CommMonoid (MonoidIdeal M) where
  mul := (· * ·)
  one := ⊤
  mul_assoc I J K := by
    ext z
    simp only [mem_mul]
    constructor
    · rintro ⟨_, ⟨i, hi, j, hj, rfl⟩, k, hk, rfl⟩
      exact ⟨i, hi, j * k, ⟨j, hj, k, hk, rfl⟩, (mul_assoc i j k).symm⟩
    · rintro ⟨i, hi, _, ⟨j, hj, k, hk, rfl⟩, rfl⟩
      exact ⟨i * j, ⟨i, hi, j, hj, rfl⟩, k, hk, mul_assoc i j k⟩
  one_mul I := by
    ext z
    simp only [mem_mul]
    constructor
    · rintro ⟨m, _, j, hj, rfl⟩
      exact I.mul_mem_left m hj
    · intro hz
      exact ⟨1, mem_top, z, hz, one_mul z⟩
  mul_one I := by
    ext z
    simp only [mem_mul]
    constructor
    · rintro ⟨i, hi, m, _, rfl⟩
      exact I.mul_mem_right hi m
    · intro hz
      exact ⟨z, hz, 1, mem_top, mul_one z⟩
  mul_comm I J := by
    ext z
    simp only [mem_mul]
    constructor <;> rintro ⟨a, ha, b, hb, rfl⟩ <;> exact ⟨b, hb, a, ha, mul_comm b a⟩

instance instIsQuantale : IsQuantale (MonoidIdeal M) where
  mul_sSup_distrib I S := by
    apply le_antisymm
    · rintro z ⟨i, hi, j, hj, rfl⟩
      rcases mem_sSup.mp hj with rfl | ⟨J, hJ, hjJ⟩
      · rw [mul_zero]
        exact zero_mem _
      · exact le_iSup₂ (f := fun J _ ↦ I * J) J hJ (mul_mem_mul hi hjJ)
    · refine iSup₂_le fun J hJ z hz ↦ ?_
      obtain ⟨i, hi, j, hj, rfl⟩ := hz
      exact mul_mem_mul hi (le_sSup hJ hj)
  sSup_mul_distrib S J := by
    apply le_antisymm
    · rintro z ⟨i, hi, j, hj, rfl⟩
      rcases mem_sSup.mp hi with rfl | ⟨I, hI, hiI⟩
      · rw [zero_mul]
        exact zero_mem _
      · exact le_iSup₂ (f := fun I _ ↦ I * J) I hI (mul_mem_mul hiI hj)
    · refine iSup₂_le fun I hI z hz ↦ ?_
      obtain ⟨i, hi, j, hj, rfl⟩ := hz
      exact mul_mem_mul (le_sSup hI hi) hj

instance instIsIntegral : MultiplicativeLattice.IsIntegral (MonoidIdeal M) := ⟨rfl⟩

/-- Product of two ideals is contained in their intersection (`I * J ≤ I ⊓ J`). -/
lemma mul_le_inf (I J : MonoidIdeal M) : I * J ≤ I ⊓ J :=
  MultiplicativeLattice.mul_le_inf I J

/-- Ideal multiplication is monotone in both arguments. -/
lemma mul_mono {I₁ I₂ J₁ J₂ : MonoidIdeal M} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    I₁ * J₁ ≤ I₂ * J₂ :=
  MultiplicativeLattice.mul_le_mul hI hJ

/-- `⊥ * I = ⊥`. -/
lemma bot_mul (I : MonoidIdeal M) : ⊥ * I = ⊥ := Quantale.bot_mul

/-- `I * ⊥ = ⊥`. -/
lemma mul_bot (I : MonoidIdeal M) : I * ⊥ = ⊥ := Quantale.mul_bot

end Mul

/-! ### Generated Ideals and Principal Ideals -/

section Span

variable {M : Type*} [CommMonoidWithZero M]

/-- The ideal generated by a subset `s ⊆ M`, i.e., `{0} ∪ {x * m | x ∈ s, m ∈ M}`. -/
def span (s : Set M) : MonoidIdeal M where
  carrier := {z : M | z = 0 ∨ ∃ x ∈ s, ∃ m : M, x * m = z}
  zero_mem' := Or.inl rfl
  mul_mem' := by
    rintro z (rfl | ⟨x, hx, k, rfl⟩) m
    · exact Or.inl (zero_mul m)
    · exact Or.inr ⟨x, hx, k * m, (mul_assoc x k m).symm⟩

/-- Definitional unfolding of `MonoidIdeal.span`. -/
lemma span_def (s : Set M) :
    span s =
      { carrier := {z : M | z = 0 ∨ ∃ x ∈ s, ∃ m : M, x * m = z}
        zero_mem' := Or.inl rfl
        mul_mem' := by
          rintro z (rfl | ⟨x, hx, k, rfl⟩) m
          · exact Or.inl (zero_mul m)
          · exact Or.inr ⟨x, hx, k * m, (mul_assoc x k m).symm⟩ } := by rfl

@[simp, grind =]
lemma mem_span {s : Set M} {z : M} :
    z ∈ span s ↔ z = 0 ∨ ∃ x ∈ s, ∃ m : M, x * m = z := by rfl

lemma mem_span_of_nonempty {s : Set M} (hs : s.Nonempty) {z : M} :
    z ∈ span s ↔ ∃ x ∈ s, ∃ m : M, x * m = z := by
  rw [mem_span]
  refine ⟨fun h ↦ h.elim (fun hz ↦ ?_) id, fun h ↦ Or.inr h⟩
  obtain ⟨x, hx⟩ := hs
  exact ⟨x, hx, 0, by rw [mul_zero, hz]⟩

lemma subset_span (s : Set M) : s ⊆ (span s : Set M) :=
  fun x hx ↦ Or.inr ⟨x, hx, 1, mul_one x⟩

lemma mem_span_of_mem {s : Set M} {x : M} (hx : x ∈ s) : x ∈ span s :=
  subset_span s hx

@[simp]
lemma span_le {s : Set M} {I : MonoidIdeal M} : span s ≤ I ↔ s ⊆ I := by
  refine ⟨fun h ↦ (subset_span s).trans h, fun h z hz ↦ ?_⟩
  rcases mem_span.mp hz with rfl | ⟨x, hx, m, rfl⟩
  · exact I.zero_mem
  · exact I.mul_mem_right (h hx) m

lemma span_mono {s t : Set M} (h : s ⊆ t) : span s ≤ span t :=
  span_le.mpr (h.trans (subset_span t))

/-- Galois insertion between `Set M` and `MonoidIdeal M`. -/
def gi : GaloisInsertion (span (M := M)) SetLike.coe where
  choice s _ := span s
  gc _ _ := span_le
  le_l_u _ := subset_span _
  choice_eq _ _ := rfl

@[simp]
lemma span_eq (I : MonoidIdeal M) : span (I : Set M) = I :=
  gi.l_u_eq I

@[simp]
lemma span_empty : span (∅ : Set M) = ⊥ :=
  le_bot_iff.mp (span_le.mpr (Set.empty_subset _))

@[simp]
lemma span_union (s t : Set M) : span (s ∪ t) = span s ⊔ span t :=
  gi.gc.l_sup

@[simp]
lemma span_iUnion {ι : Sort*} (f : ι → Set M) : span (⋃ i, f i) = ⨆ i, span (f i) :=
  gi.gc.l_iSup

@[grind =]
lemma mem_span_singleton {a z : M} : z ∈ span ({a} : Set M) ↔ ∃ m : M, a * m = z := by
  rw [mem_span_of_nonempty (Set.singleton_nonempty a)]
  simp

lemma mem_span_singleton_self (a : M) : a ∈ span ({a} : Set M) :=
  mem_span_singleton.mpr ⟨1, mul_one a⟩

lemma span_singleton_le_iff_mem {a : M} {I : MonoidIdeal M} : span {a} ≤ I ↔ a ∈ I := by
  rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe]

/-- Membership in a principal ideal `span {a}` is equivalent to divisibility `a ∣ z`. -/
lemma dvd_iff_mem_span_singleton {a z : M} : a ∣ z ↔ z ∈ span ({a} : Set M) :=
  ⟨fun ⟨m, hm⟩ ↦ mem_span_singleton.mpr ⟨m, hm.symm⟩,
   fun h ↦ let ⟨m, hm⟩ := mem_span_singleton.mp h; ⟨m, hm.symm⟩⟩

@[simp]
lemma span_singleton_zero : span ({(0 : M)} : Set M) = ⊥ := by
  ext z
  simp [eq_comm]

lemma span_singleton_eq_top_iff {u : M} : span ({u} : Set M) = ⊤ ↔ IsUnit u := by
  constructor
  · intro h
    have h1 : (1 : M) ∈ span ({u} : Set M) := h ▸ mem_top
    obtain ⟨m, hm⟩ := mem_span_singleton.mp h1
    exact isUnit_iff_exists_inv.mpr ⟨m, hm⟩
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    refine top_unique fun z _ ↦ mem_span_singleton.mpr ⟨v * z, ?_⟩
    rw [← mul_assoc, huv, one_mul]

/-- Product of two principal ideals is the principal ideal of the product:
`⟨i⟩ * ⟨j⟩ = ⟨i * j⟩`. -/
@[simp, grind =]
lemma span_singleton_mul_span_singleton (i j : M) :
    span ({i} : Set M) * span ({j} : Set M) = span ({i * j} : Set M) := by
  ext z
  simp only [mem_mul, mem_span_singleton]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact ⟨a * b, by ac_rfl⟩
  · rintro ⟨m, rfl⟩
    exact ⟨i, ⟨1, mul_one i⟩, j * m, ⟨m, rfl⟩, (mul_assoc i j m).symm⟩

/-- Product of two arbitrary generated ideals `span s * span t`. -/
lemma span_mul_span (s t : Set M) :
    span s * span t = span {z : M | ∃ a ∈ s, ∃ b ∈ t, a * b = z} := by
  apply le_antisymm
  · rintro z ⟨x, hx, y, hy, rfl⟩
    rcases mem_span.mp hx with rfl | ⟨a, ha, m₁, rfl⟩
    · rw [zero_mul]; exact zero_mem _
    rcases mem_span.mp hy with rfl | ⟨b, hb, m₂, rfl⟩
    · rw [mul_zero]; exact zero_mem _
    refine mem_span.mpr (Or.inr ⟨a * b, ⟨a, ha, b, hb, rfl⟩, m₁ * m₂, ?_⟩)
    ac_rfl
  · rw [span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact mul_mem_mul (mem_span_of_mem ha) (mem_span_of_mem hb)

end Span

/-! ### Colon Ideals and Residuation Calculus -/

section Colon

variable {M : Type*} [CommMonoidWithZero M]

/-- The colon ideal `(I : S) = {m ∈ M | ∀ s ∈ S, m * s ∈ I}`. -/
def colon (I : MonoidIdeal M) (S : Set M) : MonoidIdeal M where
  carrier := {m : M | ∀ s ∈ S, m * s ∈ I}
  zero_mem' := fun s _ ↦ by rw [zero_mul]; exact I.zero_mem
  mul_mem' := fun hx k s hs ↦ by
    rw [mul_assoc, mul_comm k s, ← mul_assoc]
    exact I.mul_mem_right (hx s hs) k

/-- Definitional unfolding of `MonoidIdeal.colon`. -/
lemma colon_def (I : MonoidIdeal M) (S : Set M) :
    I.colon S =
      { carrier := {m : M | ∀ s ∈ S, m * s ∈ I}
        zero_mem' := fun s _ ↦ by rw [zero_mul]; exact I.zero_mem
        mul_mem' := fun hx k s hs ↦ by
          rw [mul_assoc, mul_comm k s, ← mul_assoc]
          exact I.mul_mem_right (hx s hs) k } := by rfl

@[grind =]
lemma mem_colon_iff {I : MonoidIdeal M} {S : Set M} {m : M} :
    m ∈ I.colon S ↔ ∀ s ∈ S, m * s ∈ I := by rfl

@[grind =]
lemma mem_colon_singleton {I : MonoidIdeal M} {a m : M} :
    m ∈ I.colon {a} ↔ m * a ∈ I := by simp [mem_colon_iff]

lemma le_colon_set_iff {I K : MonoidIdeal M} {S : Set M} :
    K ≤ I.colon S ↔ ∀ k ∈ K, ∀ s ∈ S, k * s ∈ I := by rfl

/-- Adjunction characterization of ideal-by-ideal colon: `K ≤ I.colon J ↔ K * J ≤ I`. -/
lemma le_colon_iff {I J K : MonoidIdeal M} : K ≤ I.colon (J : Set M) ↔ K * J ≤ I := by
  constructor
  · rintro h z ⟨k, hk, j, hj, rfl⟩
    exact mem_colon_iff.mp (h hk) j hj
  · intro h k hk j hj
    exact h (mul_mem_mul hk hj)

/-- Over `MonoidIdeal M`, `I.colon (J : Set M)` coincides with `MultiplicativeLattice.residual I J`.
-/
@[grind =]
lemma colon_coe_eq_residual (I J : MonoidIdeal M) :
    I.colon (J : Set M) = MultiplicativeLattice.residual I J :=
  le_antisymm
    (MultiplicativeLattice.le_residual_iff.mpr (le_colon_iff.mp le_rfl))
    (le_colon_iff.mpr (MultiplicativeLattice.residual_mul_le I J))

lemma le_colon (I : MonoidIdeal M) (S : Set M) : I ≤ I.colon S :=
  fun _ hm _ _ ↦ I.mul_mem_right hm _

lemma colon_mono_left {I₁ I₂ : MonoidIdeal M} (h : I₁ ≤ I₂) (S : Set M) :
    I₁.colon S ≤ I₂.colon S :=
  fun _ hm s hs ↦ h (hm s hs)

lemma colon_anti_right (I : MonoidIdeal M) {S₁ S₂ : Set M} (h : S₁ ⊆ S₂) :
    I.colon S₂ ≤ I.colon S₁ :=
  fun _ hm s hs ↦ hm s (h hs)

@[simp]
lemma colon_span (I : MonoidIdeal M) (S : Set M) :
    I.colon (span S : Set M) = I.colon S := by
  refine le_antisymm (colon_anti_right I (subset_span S)) fun m hm z hz ↦ ?_
  rcases mem_span.mp hz with rfl | ⟨s, hs, k, rfl⟩
  · rw [mul_zero]; exact I.zero_mem
  · rw [← mul_assoc]
    exact I.mul_mem_right (hm s hs) k

lemma colon_top (I : MonoidIdeal M) : I.colon ((⊤ : MonoidIdeal M) : Set M) = I := by
  refine le_antisymm (fun m hm ↦ ?_) (le_colon I _)
  exact mul_one m ▸ hm 1 mem_top

@[simp]
lemma colon_univ (I : MonoidIdeal M) : I.colon Set.univ = I :=
  colon_top I

@[simp]
lemma colon_self (I : MonoidIdeal M) : I.colon (I : Set M) = ⊤ :=
  top_unique (le_colon_iff.mpr ((mul_le_inf ⊤ I).trans inf_le_right))

lemma colon_eq_top_iff {I J : MonoidIdeal M} : I.colon (J : Set M) = ⊤ ↔ J ≤ I := by
  rw [eq_top_iff, le_colon_iff, MultiplicativeLattice.top_mul]

/-- Colon by a product equals iterated colon: `(I : J * K) = ((I : J) : K)`. -/
lemma colon_mul (I J K : MonoidIdeal M) :
    I.colon ((J * K : MonoidIdeal M) : Set M) = (I.colon (J : Set M)).colon (K : Set M) := by
  simp only [colon_coe_eq_residual, MultiplicativeLattice.residual_residual]

/-- Iterated colons commute: `((I : J) : K) = ((I : K) : J)`. -/
lemma colon_comm (I J K : MonoidIdeal M) :
    (I.colon (J : Set M)).colon (K : Set M) = (I.colon (K : Set M)).colon (J : Set M) := by
  rw [← colon_mul, mul_comm J K, colon_mul]

/-- Colon distributes over indexed infima on the left: `(⨅ i, I i : S) = ⨅ i, (I i : S)`. -/
lemma iInf_colon {ι : Sort*} (I : ι → MonoidIdeal M) (S : Set M) :
    (⨅ i, I i).colon S = ⨅ i, (I i).colon S := by
  ext m
  simp only [mem_colon_iff, mem_iInf]
  exact ⟨fun h i s hs ↦ h s hs i, fun h s hs i ↦ h i s hs⟩

lemma sInf_colon (S : Set (MonoidIdeal M)) (T : Set M) :
    (sInf S).colon T = ⨅ I ∈ S, I.colon T := by
  rw [sInf_eq_iInf, iInf_colon]
  exact iInf_congr fun I ↦ iInf_colon _ T

/-- Colon turns indexed suprema on the right into infima: `(I : ⨆ i, J i) = ⨅ i, (I : J i)`. -/
lemma colon_iSup {ι : Sort*} (I : MonoidIdeal M) (J : ι → MonoidIdeal M) :
    I.colon ((⨆ i, J i : MonoidIdeal M) : Set M) = ⨅ i, I.colon (J i : Set M) := by
  ext m
  simp only [mem_colon_iff, mem_iInf]
  constructor
  · intro hm i s hs
    exact hm s (mem_iSup.mpr (Or.inr ⟨i, hs⟩))
  · intro hm s hs
    rcases mem_iSup.mp hs with rfl | ⟨i, his⟩
    · rw [mul_zero]
      exact I.zero_mem
    · exact hm i s his

lemma colon_sSup (I : MonoidIdeal M) (S : Set (MonoidIdeal M)) :
    I.colon ((sSup S : MonoidIdeal M) : Set M) = ⨅ J ∈ S, I.colon (J : Set M) := by
  rw [sSup_eq_iSup, colon_iSup]
  exact iInf_congr fun J ↦ colon_iSup I _

end Colon

/-! ### Radicals and Rees Congruences -/

section RadicalAndCongruence

variable {M : Type*} [CommMonoidWithZero M]

/-- The radical `√I = {m ∈ M | ∃ k > 0, m ^ k ∈ I}` of an ideal `I`. -/
def radical (I : MonoidIdeal M) : MonoidIdeal M where
  carrier := {m : M | ∃ k : ℕ, 0 < k ∧ m ^ k ∈ I}
  zero_mem' := ⟨1, Nat.one_pos, by rw [pow_one]; exact I.zero_mem⟩
  mul_mem' := by
    rintro m ⟨k, hk, hmk⟩ a
    refine ⟨k, hk, ?_⟩
    rw [mul_pow]
    exact I.mul_mem_right hmk (a ^ k)

/-- Definitional unfolding of `MonoidIdeal.radical`. -/
lemma radical_def (I : MonoidIdeal M) :
    I.radical =
      { carrier := {m : M | ∃ k : ℕ, 0 < k ∧ m ^ k ∈ I}
        zero_mem' := ⟨1, Nat.one_pos, by rw [pow_one]; exact I.zero_mem⟩
        mul_mem' := by
          rintro m ⟨k, hk, hmk⟩ a
          refine ⟨k, hk, ?_⟩
          rw [mul_pow]
          exact I.mul_mem_right hmk (a ^ k) } := by rfl

@[grind =]
lemma mem_radical_iff {I : MonoidIdeal M} {m : M} :
    m ∈ I.radical ↔ ∃ k : ℕ, 0 < k ∧ m ^ k ∈ I := by rfl

lemma le_radical (I : MonoidIdeal M) : I ≤ I.radical :=
  fun m hm ↦ ⟨1, Nat.one_pos, by rwa [pow_one]⟩

lemma radical_mono {I J : MonoidIdeal M} (h : I ≤ J) : I.radical ≤ J.radical :=
  fun _ ⟨k, hk, hmk⟩ ↦ ⟨k, hk, h hmk⟩

@[simp]
lemma radical_idem (I : MonoidIdeal M) : I.radical.radical = I.radical := by
  refine le_antisymm ?_ (le_radical _)
  rintro m ⟨k, hk, ⟨l, hl, hmkl⟩⟩
  refine ⟨k * l, Nat.mul_pos hk hl, ?_⟩
  rwa [pow_mul]

@[simp]
lemma radical_inf (I J : MonoidIdeal M) : (I ⊓ J).radical = I.radical ⊓ J.radical := by
  refine le_antisymm (le_inf (radical_mono inf_le_left) (radical_mono inf_le_right)) ?_
  rintro m ⟨⟨k, hk, hmk⟩, ⟨l, _, hml⟩⟩
  refine ⟨k + l, Nat.add_pos_left hk l, ?_⟩
  rw [pow_add]
  exact ⟨I.mul_mem_right hmk _, J.mul_mem_left _ hml⟩

@[simp]
lemma radical_top : (⊤ : MonoidIdeal M).radical = ⊤ :=
  top_unique (le_radical ⊤)

/-- The Rees congruence of an ideal `I`: `x ≈ y` iff `x = y` or `x, y ∈ I`. -/
def reesCon (I : MonoidIdeal M) : Con M where
  r x y := x = y ∨ (x ∈ I ∧ y ∈ I)
  iseqv :=
    ⟨fun _ ↦ Or.inl rfl,
     fun h ↦ h.elim (fun heq ↦ Or.inl heq.symm) (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩),
     fun h₁ h₂ ↦ match h₁, h₂ with
       | Or.inl rfl, h => h
       | h, Or.inl rfl => h
       | Or.inr ⟨hx, _⟩, Or.inr ⟨_, hz⟩ => Or.inr ⟨hx, hz⟩⟩
  mul' := by
    rintro a₁ a₂ b₁ b₂ (rfl | ⟨ha₁, ha₂⟩) (rfl | ⟨hb₁, hb₂⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨I.mul_mem_left a₁ hb₁, I.mul_mem_left a₁ hb₂⟩
    · exact Or.inr ⟨I.mul_mem_right ha₁ b₁, I.mul_mem_right ha₂ b₁⟩
    · exact Or.inr ⟨I.mul_mem_right ha₁ b₁, I.mul_mem_right ha₂ b₂⟩

/-- Definitional unfolding of `MonoidIdeal.reesCon`. -/
lemma reesCon_def (I : MonoidIdeal M) :
    (reesCon I : M → M → Prop) = fun x y ↦ x = y ∨ (x ∈ I ∧ y ∈ I) := by rfl

@[simp, grind =]
lemma reesCon_rel (I : MonoidIdeal M) {x y : M} :
    I.reesCon x y ↔ x = y ∨ (x ∈ I ∧ y ∈ I) := by rfl

end RadicalAndCongruence

/-! ### Spectral Predicates, Maximal Ideal, Primes, and Irreducible Ideals -/

section Spectral

variable {M : Type*} [CommMonoidWithZero M]

/-- An ideal `I` is *proper* if `I ≠ ⊤` (equivalently `I < ⊤`). -/
@[expose]
def IsProper (I : MonoidIdeal M) : Prop := I ≠ ⊤

lemma isProper_def (I : MonoidIdeal M) : I.IsProper = (I ≠ ⊤) := by rfl

@[simp, grind =]
lemma isProper_iff {I : MonoidIdeal M} : I.IsProper ↔ I ≠ ⊤ := Iff.rfl

lemma isProper_iff_lt_top {I : MonoidIdeal M} :
    I.IsProper ↔ MultiplicativeLattice.IsProper I := by
  rw [isProper_iff, MultiplicativeLattice.isProper_iff, lt_top_iff_ne_top]

lemma isProper_iff_one_notMem {I : MonoidIdeal M} : I.IsProper ↔ (1 : M) ∉ I := by
  constructor
  · intro h h1
    apply h
    exact top_unique fun x _ ↦ one_mul x ▸ I.mul_mem_right h1 x
  · intro h htop
    exact h (htop ▸ mem_top)

/-- If a pointed commutative monoid admits a proper ideal, it is nontrivial (`0 ≠ 1`). -/
lemma nontrivial_of_isProper {I : MonoidIdeal M} (hI : I.IsProper) : Nontrivial M :=
  ⟨⟨0, 1, fun h01 ↦ (isProper_iff_one_notMem.mp hI) (h01 ▸ I.zero_mem)⟩⟩

/-- An ideal `I` is *maximal* if it is proper and not strictly contained in any proper ideal. -/
@[expose]
def IsMaximal (I : MonoidIdeal M) : Prop :=
  I.IsProper ∧ ∀ J : MonoidIdeal M, I ≤ J → J.IsProper → I = J

lemma isMaximal_def (I : MonoidIdeal M) :
    I.IsMaximal = (I.IsProper ∧ ∀ J : MonoidIdeal M, I ≤ J → J.IsProper → I = J) := by rfl

@[grind =]
lemma isMaximal_iff {I : MonoidIdeal M} :
    I.IsMaximal ↔ I.IsProper ∧ ∀ J : MonoidIdeal M, I ≤ J → J.IsProper → I = J := Iff.rfl

lemma isMaximal_iff_multiplicativeLattice {I : MonoidIdeal M} :
    I.IsMaximal ↔ MultiplicativeLattice.IsMaximal I := by
  rw [isMaximal_iff, MultiplicativeLattice.isMaximal_iff, isProper_iff_lt_top]
  refine and_congr_right fun _ ↦ forall_congr' fun J ↦ ?_
  rw [isProper_iff, lt_top_iff_ne_top]

end Spectral

section NonUnits

/-- In a nontrivial pointed commutative monoid, the set of non-invertible elements forms an ideal.
-/
def nonUnitsIdeal (M : Type*) [CommMonoidWithZero M] [Nontrivial M] : MonoidIdeal M where
  carrier := {x : M | ¬ IsUnit x}
  zero_mem' := not_isUnit_zero
  mul_mem' hx _ hm := hx (isUnit_of_mul_isUnit_left hm)

lemma nonUnitsIdeal_def (M : Type*) [CommMonoidWithZero M] [Nontrivial M] :
    (nonUnitsIdeal M : Set M) = {x : M | ¬ IsUnit x} := by rfl

@[simp, grind =]
lemma mem_nonUnitsIdeal {M : Type*} [CommMonoidWithZero M] [Nontrivial M] {x : M} :
    x ∈ nonUnitsIdeal M ↔ ¬ IsUnit x := by rfl

end NonUnits

section Spectral

variable {M : Type*} [CommMonoidWithZero M]

/-- Every proper ideal of a nontrivial pointed commutative monoid is contained in
`nonUnitsIdeal M`. -/
lemma le_nonUnitsIdeal_of_isProper [Nontrivial M] {I : MonoidIdeal M} (hI : I.IsProper) :
    I ≤ nonUnitsIdeal M := by
  intro x hx hu
  apply isProper_iff_one_notMem.mp hI
  have htop : span ({x} : Set M) = ⊤ := span_singleton_eq_top_iff.mpr hu
  have hle : span ({x} : Set M) ≤ I := span_singleton_le_iff_mem.mpr hx
  rw [htop] at hle
  exact hle mem_top

/-- `nonUnitsIdeal M` is the unique maximal ideal of a nontrivial pointed commutative monoid. -/
theorem nonUnitsIdeal_isMaximal [Nontrivial M] : (nonUnitsIdeal M).IsMaximal := by
  refine ⟨isProper_iff_one_notMem.mpr (by simp), fun J hle hJ ↦ ?_⟩
  exact le_antisymm hle (le_nonUnitsIdeal_of_isProper hJ)

/-- An ideal of a nontrivial pointed commutative monoid is maximal iff it equals
`nonUnitsIdeal M`. -/
theorem isMaximal_iff_eq_nonUnitsIdeal [Nontrivial M] {I : MonoidIdeal M} :
    I.IsMaximal ↔ I = nonUnitsIdeal M :=
  ⟨fun hI ↦ hI.2 (nonUnitsIdeal M) (le_nonUnitsIdeal_of_isProper hI.1) nonUnitsIdeal_isMaximal.1,
   fun h ↦ h ▸ nonUnitsIdeal_isMaximal⟩

/-- An ideal `P` is *prime* if it is proper and `x * y ∈ P → x ∈ P ∨ y ∈ P`. -/
@[expose]
def IsPrime (P : MonoidIdeal M) : Prop :=
  P.IsProper ∧ ∀ x y : M, x * y ∈ P → x ∈ P ∨ y ∈ P

lemma isPrime_def (P : MonoidIdeal M) :
    P.IsPrime = (P.IsProper ∧ ∀ x y : M, x * y ∈ P → x ∈ P ∨ y ∈ P) := by rfl

@[grind =]
lemma isPrime_iff {P : MonoidIdeal M} :
    P.IsPrime ↔ P.IsProper ∧ ∀ x y : M, x * y ∈ P → x ∈ P ∨ y ∈ P := Iff.rfl

/-- Ideal-level characterization of prime ideals: `P` is prime iff `P` is proper and
`I * J ≤ P → I ≤ P ∨ J ≤ P` for all ideals `I, J`. -/
theorem isPrime_iff_mul_le {P : MonoidIdeal M} :
    P.IsPrime ↔ P.IsProper ∧ ∀ I J : MonoidIdeal M, I * J ≤ P → I ≤ P ∨ J ≤ P := by
  constructor
  · rintro ⟨hP, hmul⟩
    refine ⟨hP, fun I J hIJ ↦ ?_⟩
    rw [or_iff_not_imp_left]
    intro hI
    obtain ⟨i, hiI, hiP⟩ := Set.not_subset.mp hI
    intro j hjJ
    exact (hmul i j (hIJ (mul_mem_mul hiI hjJ))).resolve_left hiP
  · rintro ⟨hP, hIJ⟩
    refine ⟨hP, fun x y hxy ↦ ?_⟩
    have hmul : span ({x} : Set M) * span ({y} : Set M) ≤ P := by
      rw [span_singleton_mul_span_singleton, span_singleton_le_iff_mem]
      exact hxy
    exact (hIJ _ _ hmul).imp (fun hx ↦ hx (mem_span_singleton_self x))
      (fun hy ↦ hy (mem_span_singleton_self y))

lemma isPrime_iff_multiplicativeLattice {P : MonoidIdeal M} :
    P.IsPrime ↔ MultiplicativeLattice.IsPrime P := by
  rw [isPrime_iff_mul_le, MultiplicativeLattice.isPrime_iff, isProper_iff_lt_top,
    MultiplicativeLattice.isProper_iff]

/-- An ideal `I` is *semiprime* (a radical ideal) if `I.radical = I`. -/
@[expose]
def IsSemiprime (I : MonoidIdeal M) : Prop := I.radical = I

lemma isSemiprime_def (I : MonoidIdeal M) : I.IsSemiprime = (I.radical = I) := by rfl

@[simp, grind =]
lemma isSemiprime_iff {I : MonoidIdeal M} : I.IsSemiprime ↔ I.radical = I := Iff.rfl

lemma isSemiprime_iff_pow_mem {I : MonoidIdeal M} :
    I.IsSemiprime ↔ ∀ m : M, ∀ k : ℕ, 0 < k → m ^ k ∈ I → m ∈ I := by
  rw [isSemiprime_iff, le_antisymm_iff]
  refine ⟨fun h m k hk hm ↦ h.1 ⟨k, hk, hm⟩, fun h ↦ ⟨?_, le_radical I⟩⟩
  rintro m ⟨k, hk, hm⟩
  exact h m k hk hm

/-- Ideal-level characterization of semiprime ideals: `I` is semiprime iff `J ^ 2 ≤ I → J ≤ I`
for every ideal `J`. -/
theorem isSemiprime_iff_sq_le {I : MonoidIdeal M} :
    I.IsSemiprime ↔ ∀ J : MonoidIdeal M, J ^ 2 ≤ I → J ≤ I := by
  constructor
  · intro h J hJ j hj
    refine isSemiprime_iff_pow_mem.mp h j 2 Nat.two_pos (hJ ?_)
    rw [SetLike.mem_coe, sq, sq]
    exact mul_mem_mul hj hj
  · intro h
    rw [isSemiprime_iff_pow_mem]
    intro m k _ hm
    have hpow2 (n : ℕ) : ∀ x : M, x ^ (2 ^ n) ∈ I → x ∈ I := by
      induction n with
      | zero => intro x hx; simpa using hx
      | succ n ih =>
        intro x hx
        apply ih
        have hsq : (span {x ^ (2 ^ n)} : MonoidIdeal M) ^ 2 ≤ I := by
          rw [sq, span_singleton_mul_span_singleton, ← pow_add,
            show (2 : ℕ) ^ n + 2 ^ n = 2 ^ (n + 1) by rw [pow_succ, ← Nat.mul_two]]
          exact span_singleton_le_iff_mem.mpr hx
        exact h _ hsq (mem_span_singleton_self _)
    have hle : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    refine hpow2 k m ?_
    rw [hd, pow_add]
    exact I.mul_mem_right hm _

lemma isSemiprime_iff_multiplicativeLattice {I : MonoidIdeal M} :
    I.IsSemiprime ↔ MultiplicativeLattice.IsSemiprime I := by
  rw [isSemiprime_iff_sq_le, MultiplicativeLattice.isSemiprime_iff]

/-- Every prime ideal is semiprime. -/
lemma IsPrime.isSemiprime {P : MonoidIdeal M} (hP : P.IsPrime) : P.IsSemiprime :=
  isSemiprime_iff_multiplicativeLattice.mpr
    (isPrime_iff_multiplicativeLattice.mp hP).isSemiprime

/-- An ideal `I` is *primary* if it is proper and `x * y ∈ I` implies `x ∈ I` or `y ∈ I.radical`. -/
@[expose]
def IsPrimary (I : MonoidIdeal M) : Prop :=
  I.IsProper ∧ ∀ x y : M, x * y ∈ I → x ∈ I ∨ ∃ k : ℕ, 0 < k ∧ y ^ k ∈ I

lemma isPrimary_def (I : MonoidIdeal M) :
    I.IsPrimary = (I.IsProper ∧ ∀ x y : M, x * y ∈ I → x ∈ I ∨ ∃ k : ℕ, 0 < k ∧ y ^ k ∈ I) := by
  rfl

@[grind =]
lemma isPrimary_iff {I : MonoidIdeal M} :
    I.IsPrimary ↔ I.IsProper ∧ ∀ x y : M, x * y ∈ I → x ∈ I ∨ ∃ k : ℕ, 0 < k ∧ y ^ k ∈ I :=
  Iff.rfl

/-- Every prime ideal is primary. -/
lemma IsPrime.isPrimary {P : MonoidIdeal M} (hP : P.IsPrime) : P.IsPrimary :=
  ⟨hP.1, fun x y hxy ↦ (hP.2 x y hxy).imp id fun hy ↦ ⟨1, Nat.one_pos, by simpa using hy⟩⟩

/-- The radical of a primary ideal is prime. -/
lemma IsPrimary.isPrime_radical {I : MonoidIdeal M} (hI : I.IsPrimary) : I.radical.IsPrime := by
  refine ⟨isProper_iff_one_notMem.mpr ?_, fun x y hxy ↦ ?_⟩
  · rintro ⟨k, _, h1⟩
    rw [one_pow] at h1
    exact isProper_iff_one_notMem.mp hI.1 h1
  · obtain ⟨k, hk, hxyk⟩ := hxy
    rw [mul_pow] at hxyk
    rcases hI.2 (x ^ k) (y ^ k) hxyk with hx | ⟨l, hl, hyl⟩
    · exact Or.inl ⟨k, hk, hx⟩
    · exact Or.inr ⟨k * l, Nat.mul_pos hk hl, by rwa [pow_mul]⟩

/-- An ideal `L` is *irreducible* if `I ⊓ J = L` implies `L = I ∨ L = J`. -/
@[expose]
def IsIrreducible (L : MonoidIdeal M) : Prop :=
  ∀ I J : MonoidIdeal M, I ⊓ J = L → L = I ∨ L = J

lemma isIrreducible_def (L : MonoidIdeal M) :
    L.IsIrreducible = (∀ I J : MonoidIdeal M, I ⊓ J = L → L = I ∨ L = J) := by rfl

@[grind =]
lemma isIrreducible_iff {L : MonoidIdeal M} :
    L.IsIrreducible ↔ ∀ I J : MonoidIdeal M, I ⊓ J = L → L = I ∨ L = J := Iff.rfl

/-- An ideal `L` is *strongly irreducible* if `I ⊓ J ≤ L` implies `I ≤ L ∨ J ≤ L`. -/
@[expose]
def IsStronglyIrreducible (L : MonoidIdeal M) : Prop :=
  ∀ I J : MonoidIdeal M, I ⊓ J ≤ L → I ≤ L ∨ J ≤ L

lemma isStronglyIrreducible_def (L : MonoidIdeal M) :
    L.IsStronglyIrreducible = (∀ I J : MonoidIdeal M, I ⊓ J ≤ L → I ≤ L ∨ J ≤ L) := by rfl

@[grind =]
lemma isStronglyIrreducible_iff {L : MonoidIdeal M} :
    L.IsStronglyIrreducible ↔ ∀ I J : MonoidIdeal M, I ⊓ J ≤ L → I ≤ L ∨ J ≤ L := Iff.rfl

lemma isStronglyIrreducible_iff_multiplicativeLattice {L : MonoidIdeal M} :
    L.IsStronglyIrreducible ↔ MultiplicativeLattice.IsMeetIrreducible L := Iff.rfl

/-- In a pointed commutative monoid, irreducibility and strong irreducibility coincide because
the lattice of ideals is distributive. -/
theorem isIrreducible_iff_isStronglyIrreducible {L : MonoidIdeal M} :
    L.IsIrreducible ↔ L.IsStronglyIrreducible := by
  constructor
  · intro hL I J hIJ
    have hmeet : (L ⊔ I) ⊓ (L ⊔ J) = L := by
      rw [← sup_inf_left, sup_of_le_left hIJ]
    rcases hL (L ⊔ I) (L ⊔ J) hmeet with h1 | h2
    · exact Or.inl (le_sup_right.trans h1.symm.le)
    · exact Or.inr (le_sup_right.trans h2.symm.le)
  · intro hL I J hIJ
    rcases hL I J hIJ.le with h1 | h2
    · exact Or.inl (le_antisymm (hIJ ▸ inf_le_left) h1)
    · exact Or.inr (le_antisymm (hIJ ▸ inf_le_right) h2)

/-- The top ideal `⊤` is irreducible (and strongly irreducible). -/
lemma isIrreducible_top : (⊤ : MonoidIdeal M).IsIrreducible :=
  isIrreducible_iff_isStronglyIrreducible.mpr fun _ _ _ ↦ Or.inl le_top

/-- Elementwise characterization of irreducibility: `I` is irreducible iff
`⟨m⟩ ⊓ ⟨m'⟩ ≤ I` implies `m ∈ I ∨ m' ∈ I` for all `m, m' ∈ M`. -/
theorem isIrreducible_iff_span_singleton_inf_le {I : MonoidIdeal M} :
    I.IsIrreducible ↔ ∀ m m' : M, span {m} ⊓ span {m'} ≤ I → m ∈ I ∨ m' ∈ I := by
  rw [isIrreducible_iff_isStronglyIrreducible]
  constructor
  · intro hI m m' hmm'
    exact (hI _ _ hmm').imp (fun h ↦ h (mem_span_singleton_self m))
      (fun h ↦ h (mem_span_singleton_self m'))
  · intro hI J K hJK
    rw [or_iff_not_imp_left]
    intro hJ
    obtain ⟨j, hjJ, hjI⟩ := Set.not_subset.mp hJ
    intro k hkK
    have hinf : span {j} ⊓ span {k} ≤ I :=
      (inf_le_inf (span_singleton_le_iff_mem.mpr hjJ)
        (span_singleton_le_iff_mem.mpr hkK)).trans hJK
    exact (hI j k hinf).resolve_left hjI

/-- Every proper ideal is irreducible if and only if the lattice of ideals is totally ordered. -/
theorem forall_isProper_isIrreducible_iff_total :
    (∀ I : MonoidIdeal M, I.IsProper → I.IsIrreducible) ↔ ∀ I J : MonoidIdeal M, I ≤ J ∨ J ≤ I := by
  constructor
  · intro hirr I J
    by_cases hIJ : I ⊓ J = ⊤
    · have hle : (⊤ : MonoidIdeal M) ≤ I ⊓ J := hIJ.symm.le
      exact Or.inl (le_top.trans (hle.trans inf_le_right))
    · have hproper : (I ⊓ J).IsProper := hIJ
      rcases (isIrreducible_iff_isStronglyIrreducible.mp (hirr _ hproper)) I J le_rfl with h | h
      · exact Or.inl (h.trans inf_le_right)
      · exact Or.inr (h.trans inf_le_left)
  · intro htot I _
    exact isIrreducible_iff_isStronglyIrreducible.mpr fun J K hJK ↦
      (htot J K).elim (fun h ↦ Or.inl ((le_inf le_rfl h).trans hJK))
        (fun h ↦ Or.inr ((le_inf h le_rfl).trans hJK))

/-- Every prime ideal is strongly irreducible (hence irreducible). -/
lemma IsPrime.isStronglyIrreducible {P : MonoidIdeal M} (hP : P.IsPrime) :
    P.IsStronglyIrreducible := fun I J hIJ ↦
  (isPrime_iff_mul_le.mp hP).2 I J ((mul_le_inf I J).trans hIJ)

/-- Every prime ideal is irreducible. -/
lemma IsPrime.isIrreducible {P : MonoidIdeal M} (hP : P.IsPrime) : P.IsIrreducible :=
  isIrreducible_iff_isStronglyIrreducible.mpr hP.isStronglyIrreducible

/-- Every maximal ideal is prime (hence irreducible). -/
lemma IsMaximal.isPrime {I : MonoidIdeal M} (hI : I.IsMaximal) : I.IsPrime :=
  isPrime_iff_multiplicativeLattice.mpr
    (isMaximal_iff_multiplicativeLattice.mp hI).isPrime

/-- An ideal `P` is prime if and only if it is proper, semiprime, and irreducible. -/
theorem isPrime_iff_isProper_and_isSemiprime_and_isIrreducible {P : MonoidIdeal M} :
    P.IsPrime ↔ P.IsProper ∧ P.IsSemiprime ∧ P.IsIrreducible := by
  constructor
  · intro hP
    exact ⟨hP.1, hP.isSemiprime, hP.isIrreducible⟩
  · rintro ⟨hproper, hsemi, hirr⟩
    refine isPrime_iff_mul_le.mpr ⟨hproper, fun I J hIJ ↦ ?_⟩
    have hsq : (I ⊓ J) ^ 2 ≤ P := by
      rw [sq]
      exact (mul_mono inf_le_left inf_le_right).trans hIJ
    have hinf : I ⊓ J ≤ P := isSemiprime_iff_sq_le.mp hsemi (I ⊓ J) hsq
    exact isIrreducible_iff_isStronglyIrreducible.mp hirr I J hinf

/-- The intersection of a nonempty chain of irreducible ideals is irreducible. -/
lemma isIrreducible_sInf_chain {C : Set (MonoidIdeal M)} (_hne : C.Nonempty)
    (hchain : IsChain (· ≤ ·) C) (hC : ∀ I ∈ C, I.IsIrreducible) : (sInf C).IsIrreducible := by
  rw [isIrreducible_iff_isStronglyIrreducible]
  intro A B hAB
  by_contra hnot
  push Not at hnot
  obtain ⟨I, hIC, hAI⟩ : ∃ I ∈ C, ¬ A ≤ I := by
    by_contra hall
    push Not at hall
    exact hnot.1 (le_sInf hall)
  obtain ⟨J, hJC, hBJ⟩ : ∃ J ∈ C, ¬ B ≤ J := by
    by_contra hall
    push Not at hall
    exact hnot.2 (le_sInf hall)
  rcases hchain.total hIC hJC with hIJ | hJI
  · have hAB_I : A ⊓ B ≤ I := hAB.trans (sInf_le hIC)
    rcases isIrreducible_iff_isStronglyIrreducible.mp (hC I hIC) A B hAB_I with hA | hB
    · exact hAI hA
    · exact hBJ (hB.trans hIJ)
  · have hAB_J : A ⊓ B ≤ J := hAB.trans (sInf_le hJC)
    rcases isIrreducible_iff_isStronglyIrreducible.mp (hC J hJC) A B hAB_J with hA | hB
    · exact hAI (hA.trans hJI)
    · exact hBJ hB

/-- Every proper ideal `J` is contained in a minimal irreducible ideal over `J`. -/
theorem exists_minimal_isIrreducible_le {J : MonoidIdeal M} (hJ : J.IsProper) :
    ∃ I : MonoidIdeal M, I.IsIrreducible ∧ J ≤ I ∧
      ∀ K : MonoidIdeal M, K.IsIrreducible → J ≤ K → K ≤ I → K = I := by
  have : Nontrivial M := nontrivial_of_isProper hJ
  let S : Set (MonoidIdeal M) := {I : MonoidIdeal M | I.IsIrreducible ∧ J ≤ I}
  have hm_mem : nonUnitsIdeal M ∈ S :=
    ⟨nonUnitsIdeal_isMaximal.isPrime.isIrreducible, le_nonUnitsIdeal_of_isProper hJ⟩
  have hchain : ∀ C ⊆ S, IsChain (· ≥ ·) C → ∀ y ∈ C, ∃ lb ∈ S, ∀ z ∈ C, lb ≤ z := by
    intro C hCS hC y hy
    refine ⟨sInf C, ⟨isIrreducible_sInf_chain ⟨y, hy⟩ hC.symm fun I hI ↦ (hCS hI).1,
      le_sInf fun I hI ↦ (hCS hI).2⟩, fun I hI ↦ sInf_le hI⟩
  obtain ⟨I, _, hImin⟩ := zorn_ge_nonempty₀ S hchain (nonUnitsIdeal M) hm_mem
  refine ⟨I, hImin.prop.1, hImin.prop.2, fun K hK hJK hKI ↦ ?_⟩
  exact hImin.eq_of_le ⟨hK, hJK⟩ hKI

/-- Separation by irreducible ideals: if `x ∉ I`, there exists an irreducible ideal `K ≥ I`
such that `x ∉ K`. -/
theorem exists_isIrreducible_le_notMem {I : MonoidIdeal M} {x : M} (hx : x ∉ I) :
    ∃ K : MonoidIdeal M, K.IsIrreducible ∧ I ≤ K ∧ x ∉ K := by
  let S : Set (MonoidIdeal M) := {K : MonoidIdeal M | I ≤ K ∧ x ∉ K}
  have hIS : I ∈ S := ⟨le_rfl, hx⟩
  have hchain : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∀ y ∈ C, ∃ ub ∈ S, ∀ z ∈ C, z ≤ ub := by
    intro C hCS _ y hy
    refine ⟨sSup C, ⟨(hCS hy).1.trans (le_sSup hy), fun hxSup ↦ ?_⟩, fun z hz ↦ le_sSup hz⟩
    rcases mem_sSup.mp hxSup with rfl | ⟨K, hK, hxK⟩
    · exact hx I.zero_mem
    · exact (hCS hK).2 hxK
  obtain ⟨K, _, hKmax⟩ := zorn_le_nonempty₀ S hchain I hIS
  refine ⟨K, isIrreducible_iff_isStronglyIrreducible.mpr fun A B hAB ↦ ?_,
    hKmax.prop.1, hKmax.prop.2⟩
  by_contra hnot
  push Not at hnot
  have hKA_ne : K ≠ K ⊔ A := fun h ↦ hnot.1 (le_sup_right.trans h.symm.le)
  have hKB_ne : K ≠ K ⊔ B := fun h ↦ hnot.2 (le_sup_right.trans h.symm.le)
  have hxKA : x ∈ K ⊔ A := by
    by_contra hxKA
    exact hKA_ne (hKmax.eq_of_le ⟨hKmax.prop.1.trans le_sup_left, hxKA⟩ le_sup_left)
  have hxKB : x ∈ K ⊔ B := by
    by_contra hxKB
    exact hKB_ne (hKmax.eq_of_le ⟨hKmax.prop.1.trans le_sup_left, hxKB⟩ le_sup_left)
  rcases mem_sup.mp hxKA with hxK | hxA
  · exact hKmax.prop.2 hxK
  · rcases mem_sup.mp hxKB with hxK | hxB
    · exact hKmax.prop.2 hxK
    · exact hKmax.prop.2 (hAB ⟨hxA, hxB⟩)

/-- Every ideal `I` of a pointed commutative monoid equals the intersection of all irreducible
ideals containing `I`. -/
theorem sInf_isIrreducible_eq (I : MonoidIdeal M) :
    sInf {J : MonoidIdeal M | J.IsIrreducible ∧ I ≤ J} = I := by
  refine le_antisymm (fun x hx ↦ ?_) (le_sInf fun _ hJ ↦ hJ.2)
  by_contra hxI
  obtain ⟨K, hKirr, hIK, hxK⟩ := exists_isIrreducible_le_notMem hxI
  exact hxK (mem_sInf.mp hx K ⟨hKirr, hIK⟩)

/-- An ideal generated by prime elements in a pointed commutative monoid without zero divisors is
prime. -/
lemma isPrime_span_of_forall_prime [Nontrivial M] [NoZeroDivisors M] {s : Set M}
    (hs : ∀ p ∈ s, Prime p) : (span s).IsPrime := by
  refine ⟨isProper_iff_one_notMem.mpr ?_, fun x y hxy ↦ ?_⟩
  · rintro (h01 | ⟨p, hp, m, hpm⟩)
    · exact one_ne_zero h01
    · exact (hs p hp).not_isUnit (isUnit_iff_exists_inv.mpr ⟨m, hpm⟩)
  · rcases mem_span.mp hxy with hxy0 | ⟨p, hp, m, hpm⟩
    · rcases eq_zero_or_eq_zero_of_mul_eq_zero hxy0 with rfl | rfl
      · exact Or.inl (zero_mem _)
      · exact Or.inr (zero_mem _)
    · have hdvd : p ∣ x * y := ⟨m, hpm.symm⟩
      rcases (hs p hp).dvd_or_dvd hdvd with ⟨k, hkx⟩ | ⟨k, hky⟩
      · exact Or.inl (mem_span.mpr (Or.inr ⟨p, hp, k, hkx.symm⟩))
      · exact Or.inr (mem_span.mpr (Or.inr ⟨p, hp, k, hky.symm⟩))

/-- An ideal generated by prime elements in a pointed commutative monoid without zero divisors is
irreducible. -/
lemma isIrreducible_span_of_forall_prime [Nontrivial M] [NoZeroDivisors M] {s : Set M}
    (hs : ∀ p ∈ s, Prime p) : (span s).IsIrreducible :=
  (isPrime_span_of_forall_prime hs).isIrreducible

end Spectral

/-! ### Contraction and Extension along Pointed Monoid Homomorphisms -/

section Hom

variable {M M' : Type*} [CommMonoidWithZero M] [CommMonoidWithZero M']

/-- Contraction (preimage) `f⁻¹(J)` of an ideal `J` along `f : M →*₀ M'`. -/
def comap (f : M →*₀ M') (J : MonoidIdeal M') : MonoidIdeal M where
  carrier := f ⁻¹' (J : Set M')
  zero_mem' := by simp
  mul_mem' {x} hx m := by
    change f (x * m) ∈ J
    rw [map_mul]
    exact J.mul_mem_right hx (f m)

/-- Definitional unfolding of `MonoidIdeal.comap`. -/
lemma comap_def (f : M →*₀ M') (J : MonoidIdeal M') :
    J.comap f =
      { carrier := f ⁻¹' (J : Set M')
        zero_mem' := by simp
        mul_mem' := fun {x} hx m ↦ by
          change f (x * m) ∈ J
          rw [map_mul]
          exact J.mul_mem_right hx (f m) } := by rfl

@[simp, grind =]
lemma mem_comap {f : M →*₀ M'} {J : MonoidIdeal M'} {x : M} :
    x ∈ J.comap f ↔ f x ∈ J := by rfl

@[simp]
lemma comap_top (f : M →*₀ M') : (⊤ : MonoidIdeal M').comap f = ⊤ := by rfl

lemma comap_mono (f : M →*₀ M') {J₁ J₂ : MonoidIdeal M'} (h : J₁ ≤ J₂) :
    J₁.comap f ≤ J₂.comap f :=
  fun _ hx ↦ h hx

@[simp]
lemma comap_inf (f : M →*₀ M') (J₁ J₂ : MonoidIdeal M') :
    (J₁ ⊓ J₂).comap f = J₁.comap f ⊓ J₂.comap f := by rfl

@[simp]
lemma comap_sInf (f : M →*₀ M') (S : Set (MonoidIdeal M')) :
    (sInf S).comap f = sInf ((fun J ↦ J.comap f) '' S) := by
  ext x
  simp

/-- Extension `span (f '' I)` of an ideal `I` along `f : M →*₀ M'`. -/
def map (f : M →*₀ M') (I : MonoidIdeal M) : MonoidIdeal M' :=
  span (f '' (I : Set M))

/-- Definitional unfolding of `MonoidIdeal.map`. -/
lemma map_def (f : M →*₀ M') (I : MonoidIdeal M) :
    I.map f = span (f '' (I : Set M)) := by rfl

lemma mem_map_iff {f : M →*₀ M'} {I : MonoidIdeal M} {y : M'} :
    y ∈ I.map f ↔ ∃ x ∈ I, ∃ m' : M', f x * m' = y := by
  have hne : (f '' (I : Set M)).Nonempty := ⟨0, 0, I.zero_mem, map_zero f⟩
  rw [map_def, mem_span_of_nonempty hne]
  simp only [Set.mem_image, exists_exists_and_eq_and, SetLike.mem_coe]

lemma map_le_iff_le_comap {f : M →*₀ M'} {I : MonoidIdeal M} {J : MonoidIdeal M'} :
    I.map f ≤ J ↔ I ≤ J.comap f := by
  rw [map_def, span_le, Set.image_subset_iff]
  rfl

lemma le_comap_map (f : M →*₀ M') (I : MonoidIdeal M) : I ≤ (I.map f).comap f :=
  map_le_iff_le_comap.mp le_rfl

lemma map_comap_le (f : M →*₀ M') (J : MonoidIdeal M') : (J.comap f).map f ≤ J :=
  map_le_iff_le_comap.mpr le_rfl

lemma map_mono (f : M →*₀ M') {I₁ I₂ : MonoidIdeal M} (h : I₁ ≤ I₂) :
    I₁.map f ≤ I₂.map f :=
  span_mono (Set.image_mono h)

/-- Contraction of a prime ideal along a `MonoidWithZeroHom` is prime. -/
lemma IsPrime.comap {f : M →*₀ M'} {P : MonoidIdeal M'} (hP : P.IsPrime) :
    (P.comap f).IsPrime := by
  refine ⟨isProper_iff_one_notMem.mpr ?_, fun x y hxy ↦ ?_⟩
  · simpa only [mem_comap, map_one] using isProper_iff_one_notMem.mp hP.1
  · rw [mem_comap, map_mul] at hxy
    exact hP.2 (f x) (f y) hxy

/-- Contraction of a primary ideal along a `MonoidWithZeroHom` is primary. -/
lemma IsPrimary.comap {f : M →*₀ M'} {Q : MonoidIdeal M'} (hQ : Q.IsPrimary) :
    (Q.comap f).IsPrimary := by
  refine ⟨isProper_iff_one_notMem.mpr ?_, fun x y hxy ↦ ?_⟩
  · simpa only [mem_comap, map_one] using isProper_iff_one_notMem.mp hQ.1
  · rw [mem_comap, map_mul] at hxy
    rcases hQ.2 (f x) (f y) hxy with hx | ⟨k, hk, hyk⟩
    · exact Or.inl hx
    · exact Or.inr ⟨k, hk, by simpa only [mem_comap, map_pow] using hyk⟩

/-- If `f : M →*₀ M'` is surjective and `Con.ker f.toMonoidHom ≤ (span {x}).reesCon` for every
`x : M` with `f x ≠ 0`, then `J.comap f` is irreducible whenever `J` is irreducible. -/
theorem isIrreducible_comap_of_surjective_ker_le_reesCon
    (f : M →*₀ M') (hsurj : Function.Surjective f)
    (hker : ∀ x : M, f x ≠ 0 → Con.ker f.toMonoidHom ≤ (span ({x} : Set M)).reesCon)
    {J : MonoidIdeal M'} (hJ : J.IsIrreducible) : (J.comap f).IsIrreducible := by
  rw [isIrreducible_iff_span_singleton_inf_le]
  intro x x' hxx'
  by_contra hnot
  push Not at hnot
  have hfx : f x ∉ J := hnot.1
  have hfx' : f x' ∉ J := hnot.2
  have hfx0 : f x ≠ 0 := fun h0 ↦ hfx (h0 ▸ J.zero_mem)
  have hne : ¬ (span ({f x} : Set M') ⊓ span ({f x'} : Set M') ≤ J) := by
    intro hle
    rcases (isIrreducible_iff_span_singleton_inf_le.mp hJ) (f x) (f x') hle with h | h
    · exact hfx h
    · exact hfx' h
  obtain ⟨w, hw_inf, hwJ⟩ := Set.not_subset.mp hne
  obtain ⟨y, hy⟩ := mem_span_singleton.mp hw_inf.1
  obtain ⟨y', hy'⟩ := mem_span_singleton.mp hw_inf.2
  obtain ⟨z, rfl⟩ := hsurj y
  obtain ⟨z', rfl⟩ := hsurj y'
  have hrel : Con.ker f.toMonoidHom (x * z) (x' * z') := by
    change f (x * z) = f (x' * z')
    rw [map_mul, map_mul, hy, hy']
  have hx'z'_not : x' * z' ∉ J.comap f := by
    intro hmem
    apply hwJ
    rw [← hy', ← map_mul]
    exact hmem
  rcases hker x hfx0 hrel with heq | ⟨_, hx'z'_mem⟩
  · exact hx'z'_not (hxx' ⟨heq ▸ mem_span_singleton.mpr ⟨z, rfl⟩,
      mem_span_singleton.mpr ⟨z', rfl⟩⟩)
  · exact hx'z'_not (hxx' ⟨hx'z'_mem, mem_span_singleton.mpr ⟨z', rfl⟩⟩)

/-- In a cancellative pointed commutative monoid, principal colon preserves irreducibility:
if `I` is irreducible and `a : M`, then `I.colon {a}` is irreducible. -/
theorem isIrreducible_colon_singleton [IsCancelMulZero M] {I : MonoidIdeal M}
    (hI : I.IsIrreducible) (a : M) : (I.colon {a}).IsIrreducible := by
  by_cases ha : a = 0
  · subst ha
    have htop : I.colon {(0 : M)} = ⊤ := ext fun m ↦ by simp [mem_colon_iff]
    rw [htop]
    exact isIrreducible_top
  · rw [isIrreducible_iff_isStronglyIrreducible]
    intro K L hKL
    have hmul : (K * span ({a} : Set M)) ⊓ (L * span ({a} : Set M)) ≤ I := by
      rintro z ⟨hzK, hzL⟩
      obtain ⟨k, hk, u, hu, rfl⟩ := mem_mul.mp hzK
      obtain ⟨m₁, hm₁⟩ := mem_span_singleton.mp hu
      obtain ⟨l, hl, v, hv, hkl⟩ := mem_mul.mp hzL
      obtain ⟨m₂, hm₂⟩ := mem_span_singleton.mp hv
      have hkm : (k * m₁) * a = (l * m₂) * a := by
        calc (k * m₁) * a = k * (a * m₁) := by ac_rfl
          _ = k * u := by rw [hm₁]
          _ = l * v := hkl.symm
          _ = l * (a * m₂) := by rw [hm₂]
          _ = (l * m₂) * a := by ac_rfl
      have hklm : k * m₁ = l * m₂ := mul_right_cancel₀ ha hkm
      have hmem : k * m₁ ∈ K ⊓ L :=
        ⟨K.mul_mem_right hk m₁, hklm ▸ L.mul_mem_right hl m₂⟩
      have hres : (k * m₁) * a ∈ I := mem_colon_singleton.mp (hKL hmem)
      rwa [show (k * m₁) * a = k * u by rw [← hm₁]; ac_rfl] at hres
    rcases isIrreducible_iff_isStronglyIrreducible.mp hI _ _ hmul with hK | hL
    · left
      intro k hk
      exact mem_colon_singleton.mpr (hK (mul_mem_mul hk (mem_span_singleton_self a)))
    · right
      intro l hl
      exact mem_colon_singleton.mpr (hL (mul_mem_mul hl (mem_span_singleton_self a)))

end Hom

end MonoidIdeal

end PaperLib
