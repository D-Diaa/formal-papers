module

public import PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.RelClasses
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Order.Zorn

/-!
# Hyperideals, $\mathbf{C}$-Hyperideals, Products, Prime Radicals, and Primary Hyperideals

This module develops the ideal theory of multiplicative hyperrings on top of
`PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.Defs`:

1. **Hyperideals and complete lattice structure (`Hyperideal`)**: two-sided absorbing additive
   subgroups of a multiplicative hyperring, complete lattice operations (`⊥`, `⊤`, `⊓`, `⊔`,
   `sInf`, `sSup`), Minkowski-sum join (`coe_sup_eq_add`), Galois insertion `giSpan`, proper
   hyperideals (`Hyperideal.IsProper`), generated hyperideals (`Hyperideal.span`), directed unions
   (`Hyperideal.directedUnion`), colon hyperideals (`Hyperideal.colonSet`, `Hyperideal.colon`,
   `Hyperideal.colonElem`), and annihilator hyperideals (`Hyperideal.ann`).
2. **$\mathbf{C}$-hyperideals (`IsCHyperideal`), $\mathbf{C}$-closure, and $\mathbf{C}$-products**:
   finite hyperproducts `hmulList₁ r l`, stability of `IsCHyperideal` under intersections, directed
   unions, and colons, $\mathbf{C}$-closures `cSpan` and `cSpanSet`, associative
   $\mathbf{C}$-products `cProd`, finite indexed products `finCProd`, and the product lemma for
   `cInsert`.
3. **Prime, primary, and minimal prime hyperideals and the prime radical**:
   `IsPrimeHyperideal`, `primeRadical` ($r(I)$), `IsPrimaryHyperideal`, `IsMinimalPrimeOver`,
   existence of minimal prime hyperideals below any prime (`exists_minimalPrimeOver_le`), and
   Dasgupta's radical theorem (`mem_primeRadical_iff_of_isCHyperideal`: for any
   $\mathbf{C}$-hyperideal $I$, $x \in r(I) \iff \exists n \ge 1,\, x^n \subseteq I$).
4. **Functoriality along good homomorphisms**: `Hyperideal.comap` and
   `Hyperideal.mapOfSurjective` preserving properness, `IsCHyperideal`, and primality.

## Main definitions

- `PaperLib.Hyperring.Hyperideal`, `PaperLib.Hyperring.Hyperideal.instCompleteLattice`,
  `PaperLib.Hyperring.Hyperideal.span`, `PaperLib.Hyperring.Hyperideal.giSpan`,
  `PaperLib.Hyperring.Hyperideal.IsProper`, `PaperLib.Hyperring.Hyperideal.directedUnion`,
  `PaperLib.Hyperring.Hyperideal.colonSet`, `PaperLib.Hyperring.Hyperideal.colon`,
  `PaperLib.Hyperring.Hyperideal.colonElem`, `PaperLib.Hyperring.Hyperideal.ann`:
  hyperideals, complete lattice structure, colons, and annihilators.
- `PaperLib.Hyperring.hmulList₁`, `PaperLib.Hyperring.Hyperideal.IsCHyperideal`,
  `PaperLib.Hyperring.Hyperideal.cSpan`, `PaperLib.Hyperring.Hyperideal.cSpanSet`,
  `PaperLib.Hyperring.Hyperideal.cInsert`, `PaperLib.Hyperring.Hyperideal.cProd`,
  `PaperLib.Hyperring.Hyperideal.finCProd`: finite hyperproducts, $\mathbf{C}$-hyperideals,
  $\mathbf{C}$-closure, and $\mathbf{C}$-products.
- `PaperLib.Hyperring.Hyperideal.IsPrimeHyperideal`, `PaperLib.Hyperring.Hyperideal.primeRadical`,
  `PaperLib.Hyperring.Hyperideal.IsPrimaryHyperideal`,
  `PaperLib.Hyperring.Hyperideal.IsMinimalPrimeOver`,
  `PaperLib.Hyperring.Hyperideal.comap`, `PaperLib.Hyperring.Hyperideal.mapOfSurjective`:
  prime/primary hyperideals, prime radical, and functoriality.

## Main results

- `PaperLib.Hyperring.Hyperideal.coe_sup_eq_add`: Minkowski-sum formula for hyperideal joins.
- `PaperLib.Hyperring.Hyperideal.cProd_assoc`,
  `PaperLib.Hyperring.Hyperideal.hmulList_ofFn_subset_finCProd`: associativity and list-product
  containment for $\mathbf{C}$-hyperideal products.
- `PaperLib.Hyperring.Hyperideal.mem_primeRadical_iff_of_isCHyperideal`: Dasgupta's elementwise
  hyperpower characterization of the prime radical of a $\mathbf{C}$-hyperideal.
- `PaperLib.Hyperring.Hyperideal.exists_minimalPrimeOver_le`: existence of minimal prime
  hyperideals below any prime hyperideal.
- `PaperLib.Hyperring.Hyperideal.isReducedHyperring_iff_primeRadical_bot`,
  `PaperLib.Hyperring.Hyperideal.isIntegralHyperdomain_iff_isPrime_bot`: radical and primality
  characterizations of reduced hyperrings and integral hyperdomains.

## References

- R. Rota, *Strongly distributive multiplicative hyperrings*, J. Geom. **39** (1990), 130–138,
  `doi:10.1007/bf01222145`.
- P. Corsini and V. Leoreanu, *Applications of Hyperstructure Theory*, Springer, 2003,
  `doi:10.1007/978-1-4757-3714-1`.
- U. Dasgupta, *On prime and primary hyperideals of a multiplicative hyperring*,
  An. Ştiinţ. Univ. Al. I. Cuza Iaşi. Mat. (N.S.) **58** (2012), no. 1, 19–37,
  `doi:10.2478/v10157-011-0039-7`.
- R. Ameri, A. Kordi, and Š. Hošková-Mayerová, *Multiplicative hyperring of fractions and coprime
  hyperideals*, An. Ştiinţ. Univ. "Ovidius" Constanţa Ser. Mat. **25** (2017), no. 1, 5–23,
  `doi:10.1515/auom-2017-0001`.
-/

public section

namespace PaperLib.Hyperring

open scoped Pointwise

/-! ### Section 1: Hyperideals and Complete Lattice Structure -/

/-- A two-sided hyperideal of a multiplicative hyperring `R`: an additive subgroup closed under
left and right hypermultiplication by arbitrary elements of `R`. -/
@[ext] structure Hyperideal (R : Type*) [AddCommGroup R] [HyperMul R] extends AddSubgroup R where
  /-- Left absorption `r ∘ x ⊆ I` for `x ∈ I`. -/
  hmul_mem_left' : ∀ {r x : R}, x ∈ carrier → HyperMul.hmul r x ⊆ carrier
  /-- Right absorption `x ∘ r ⊆ I` for `x ∈ I`. -/
  hmul_mem_right' : ∀ {r x : R}, x ∈ carrier → HyperMul.hmul x r ⊆ carrier

namespace Hyperideal

section SetLike
variable {R : Type*} [AddCommGroup R] [HyperMul R]

/-- `SetLike` instance for `Hyperideal R`. -/
instance instSetLike : SetLike (Hyperideal R) R where
  coe I := I.carrier
  coe_injective := by
    intro I₁ I₂ h
    cases I₁; cases I₂; congr; exact SetLike.coe_injective h

/-- `AddSubgroupClass` instance for `Hyperideal R`. -/
instance instAddSubgroupClass : AddSubgroupClass (Hyperideal R) R where
  add_mem {I} := I.add_mem'
  zero_mem {I} := I.zero_mem'
  neg_mem {I} := I.neg_mem'

/-- Membership in `I.toAddSubgroup` coincides with membership in `I`. -/
@[simp] lemma mem_toAddSubgroup {I : Hyperideal R} {x : R} : x ∈ I.toAddSubgroup ↔ x ∈ I :=
  Iff.rfl

/-- Left hyperideal absorption `r ∘ x ⊆ I`. -/
lemma hmul_subset_left (I : Hyperideal R) (r : R) {x : R} (hx : x ∈ I) :
    HyperMul.hmul r x ⊆ (I : Set R) := I.hmul_mem_left' hx

/-- Right hyperideal absorption `x ∘ r ⊆ I`. -/
lemma hmul_subset_right (I : Hyperideal R) {x : R} (hx : x ∈ I) (r : R) :
    HyperMul.hmul x r ⊆ (I : Set R) := I.hmul_mem_right' hx

/-- Left setwise hyperideal absorption `A ∘ I ⊆ I`. -/
lemma hmulSet_subset_left (I : Hyperideal R) (A : Set R) :
    hmulSet A (I : Set R) ⊆ (I : Set R) := by
  rintro z hz; rcases mem_hmulSet_iff.mp hz with ⟨a, _, b, hb, hzab⟩
  exact I.hmul_subset_left a hb hzab

/-- Right setwise hyperideal absorption `I ∘ B ⊆ I`. -/
lemma hmulSet_subset_right (I : Hyperideal R) (B : Set R) :
    hmulSet (I : Set R) B ⊆ (I : Set R) := by
  rintro z hz; rcases mem_hmulSet_iff.mp hz with ⟨a, ha, b, _, hzab⟩
  exact I.hmul_subset_right ha b hzab

/-- Left element-to-subset hypermultiplication into a hyperideal: `r ∘ I ⊆ I`. -/
lemma hmulLeft_subset (I : Hyperideal R) (r : R) : hmulLeft r (I : Set R) ⊆ (I : Set R) := by
  rintro z hz; rcases mem_hmulLeft_iff.mp hz with ⟨x, hx, hzx⟩; exact I.hmul_subset_left r hx hzx

/-- Right subset-to-element hypermultiplication into a hyperideal: `I ∘ r ⊆ I`. -/
lemma hmulRight_subset (I : Hyperideal R) (r : R) : hmulRight (I : Set R) r ⊆ (I : Set R) := by
  rintro z hz; rcases mem_hmulRight_iff.mp hz with ⟨x, hx, hzx⟩; exact I.hmul_subset_right hx r hzx

/-- Positive hyperpower of an element in `I` remains contained in `I`. -/
lemma hmulPowSucc_subset_of_mem (I : Hyperideal R) {x : R} (hx : x ∈ I) (n : ℕ) :
    hmulPowSucc x n ⊆ (I : Set R) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [hmulPowSucc_succ]
    exact (hmulRight_mono ih).trans (I.hmulRight_subset x)

/-- Partial order instance on `Hyperideal R` via membership inclusion. -/
instance instPartialOrder : PartialOrder (Hyperideal R) := .ofSetLike (Hyperideal R)

/-- Characterization of `I ≤ J` as carrier inclusion. -/
@[grind =] lemma le_iff_subset {I J : Hyperideal R} : I ≤ J ↔ (I : Set R) ⊆ J := Iff.rfl

/-- Top hyperideal `⊤` with carrier `Set.univ`. -/
instance instTop : Top (Hyperideal R) where
  top :=
    { toAddSubgroup := ⊤
      hmul_mem_left' := fun _ _ _ ↦ Set.mem_univ _
      hmul_mem_right' := fun _ _ _ ↦ Set.mem_univ _ }

/-- `OrderTop` instance for `Hyperideal R`. -/
instance instOrderTop : OrderTop (Hyperideal R) where
  le_top _ _ _ := Set.mem_univ _

/-- Carrier of `⊤` is `Set.univ`. -/
@[simp, grind =] lemma coe_top : ((⊤ : Hyperideal R) : Set R) = Set.univ := rfl

/-- Every element belongs to `⊤`. -/
@[simp] lemma mem_top (x : R) : x ∈ (⊤ : Hyperideal R) := Set.mem_univ x

/-- Binary intersection `I ⊓ J` of two hyperideals. -/
instance instMin : Min (Hyperideal R) where
  min I J :=
    { toAddSubgroup := I.toAddSubgroup ⊓ J.toAddSubgroup
      hmul_mem_left' := fun {_ _} hx _ hzw ↦
        ⟨I.hmul_subset_left _ hx.1 hzw, J.hmul_subset_left _ hx.2 hzw⟩
      hmul_mem_right' := fun {_ _} hx _ hzw ↦
        ⟨I.hmul_subset_right hx.1 _ hzw, J.hmul_subset_right hx.2 _ hzw⟩ }

/-- Carrier of `I ⊓ J`. -/
@[simp, grind =] lemma coe_inf (I J : Hyperideal R) :
    ((I ⊓ J : Hyperideal R) : Set R) = (I : Set R) ∩ J := rfl

/-- Membership in `I ⊓ J`. -/
@[grind =] lemma mem_inf {I J : Hyperideal R} {x : R} : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J :=
  Iff.rfl

/-- Infimum `sInf S` of an arbitrary set of hyperideals. -/
instance instInfSet : InfSet (Hyperideal R) where
  sInf S :=
    { carrier := ⋂ I ∈ S, (I : Set R)
      zero_mem' := Set.mem_iInter₂.mpr fun I _ ↦ I.zero_mem
      add_mem' := fun hx hy ↦ Set.mem_iInter₂.mpr fun I hI ↦
        I.add_mem (Set.mem_iInter₂.mp hx I hI) (Set.mem_iInter₂.mp hy I hI)
      neg_mem' := fun hx ↦ Set.mem_iInter₂.mpr fun I hI ↦
        I.neg_mem (Set.mem_iInter₂.mp hx I hI)
      hmul_mem_left' := fun {r _} hx _ hzw ↦ Set.mem_iInter₂.mpr fun I hI ↦
        I.hmul_subset_left r (Set.mem_iInter₂.mp hx I hI) hzw
      hmul_mem_right' := fun {r _} hx _ hzw ↦ Set.mem_iInter₂.mpr fun I hI ↦
        I.hmul_subset_right (Set.mem_iInter₂.mp hx I hI) r hzw }

/-- Carrier of `sInf S`. -/
@[simp, norm_cast] lemma coe_sInf (S : Set (Hyperideal R)) :
    ((sInf S : Hyperideal R) : Set R) = ⋂ I ∈ S, (I : Set R) := rfl

/-- Membership in `sInf S`. -/
@[simp, grind =] lemma mem_sInf {S : Set (Hyperideal R)} {x : R} :
    x ∈ sInf S ↔ ∀ I ∈ S, x ∈ I := Set.mem_iInter₂

/-- Membership in `iInf f`. -/
@[simp, grind =] lemma mem_iInf {ι : Sort*} {f : ι → Hyperideal R} {x : R} :
    x ∈ ⨅ i, f i ↔ ∀ i, x ∈ f i := by
  change x ∈ sInf (Set.range f) ↔ _
  simp

/-- Bottom hyperideal `⊥ := sInf Set.univ`. -/
instance instBot : Bot (Hyperideal R) := ⟨sInf Set.univ⟩

/-- `OrderBot` instance for `Hyperideal R`. -/
instance instOrderBot : OrderBot (Hyperideal R) where
  bot_le I _ hx := mem_sInf.mp hx I (Set.mem_univ _)

/-- Complete lattice structure on `Hyperideal R`. -/
instance instCompleteLattice : CompleteLattice (Hyperideal R) where
  sup I J := sInf {K : Hyperideal R | I ≤ K ∧ J ≤ K}
  le_sup_left _ _ _ hx := mem_sInf.mpr fun _ ⟨hI, _⟩ ↦ hI hx
  le_sup_right _ _ _ hx := mem_sInf.mpr fun _ ⟨_, hJ⟩ ↦ hJ hx
  sup_le _ _ _ hI hJ _ hx := mem_sInf.mp hx _ ⟨hI, hJ⟩
  inf := (· ⊓ ·)
  le_inf _ _ _ h1 h2 _ hx := ⟨h1 hx, h2 hx⟩
  inf_le_left _ _ _ hx := hx.1
  inf_le_right _ _ _ hx := hx.2
  sSup S := sInf {K : Hyperideal R | ∀ I ∈ S, I ≤ K}
  isLUB_sSup _ :=
    ⟨fun _ hI _ hx ↦ mem_sInf.mpr fun _ hK ↦ hK _ hI hx,
     fun _ hK _ hx ↦ mem_sInf.mp hx _ hK⟩
  isGLB_sInf _ :=
    ⟨fun I hI _ hx ↦ mem_sInf.mp hx I hI,
     fun _ hK _ hx ↦ mem_sInf.mpr fun _ hI ↦ hK hI hx⟩

/-- Hyperideal generated by a subset `s : Set R`. -/
@[expose] def span (s : Set R) : Hyperideal R := sInf {I : Hyperideal R | s ⊆ I}

/-- Subset containment in `span s`. -/
lemma subset_span {s : Set R} : s ⊆ (span s : Set R) := fun _ hx ↦
  mem_sInf.mpr fun _ hI ↦ hI hx

/-- Galois insertion property `span s ≤ I ↔ s ⊆ I`. -/
@[grind =] lemma span_le {s : Set R} {I : Hyperideal R} : span s ≤ I ↔ s ⊆ I :=
  ⟨fun h ↦ subset_span.trans h, fun h _ hx ↦ mem_sInf.mp hx I h⟩

/-- Monotonicity of `span`. -/
lemma span_mono {s t : Set R} (h : s ⊆ t) : span s ≤ span t :=
  span_le.mpr (h.trans subset_span)

/-- `span (I : Set R) = I` for any hyperideal `I`. -/
@[simp] lemma span_eq (I : Hyperideal R) : span (I : Set R) = I :=
  le_antisymm (span_le.mpr Set.Subset.rfl) subset_span

/-- Galois insertion between `Set R` and `Hyperideal R` via `Hyperideal.span`. -/
@[expose] def giSpan : GaloisInsertion (span (R := R)) (SetLike.coe) where
  choice S _ := span S
  gc _ _ := span_le
  le_l_u _ := subset_span
  choice_eq _ _ := rfl

/-- Zero hyperideal `{0}` under `HyperringZeroAbsorb R`. -/
@[expose] def zeroHyperideal [HyperringZeroAbsorb R] : Hyperideal R where
  toAddSubgroup := ⊥
  hmul_mem_left' := fun {r x} hx z hzw ↦ by
    change x = 0 at hx
    rcases hx with rfl
    rw [HyperringZeroAbsorb.hmul_zero] at hzw
    exact hzw
  hmul_mem_right' := fun {r x} hx z hzw ↦ by
    change x = 0 at hx
    rcases hx with rfl
    rw [HyperringZeroAbsorb.zero_hmul] at hzw
    exact hzw

/-- Under `HyperringZeroAbsorb R`, `⊥` equals `{0}`. -/
@[simp, grind =] lemma mem_bot [HyperringZeroAbsorb R] {x : R} :
    x ∈ (⊥ : Hyperideal R) ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ zero_mem _⟩
  exact mem_sInf.mp hx zeroHyperideal (Set.mem_univ _)

/-- Carrier of `⊥` is `{0}` under `HyperringZeroAbsorb R`. -/
@[simp] lemma coe_bot [HyperringZeroAbsorb R] :
    ((⊥ : Hyperideal R) : Set R) = {0} := by
  ext x; simp

/-- A hyperideal `I` is proper if `I ≠ ⊤`. -/
@[expose] def IsProper (I : Hyperideal R) : Prop := I ≠ ⊤

/-- Definitional unfolding of `Hyperideal.IsProper`. -/
lemma isProper_def (I : Hyperideal R) : I.IsProper = (I ≠ ⊤) := rfl

/-- Characterization of `Hyperideal.IsProper` by existence of an outside element. -/
@[grind =] theorem isProper_iff_exists_not_mem {I : Hyperideal R} :
    I.IsProper ↔ ∃ x : R, x ∉ I := by
  rw [isProper_def, ne_eq, SetLike.ext_iff]
  simp only [mem_top, iff_true, not_forall]

/-- Under `IsHyperringIdentity R`, a hyperideal is proper iff `1 ∉ I`. -/
@[simp, grind =] theorem isProper_iff_one_not_mem [One R] [IsHyperringIdentity R]
    {I : Hyperideal R} : I.IsProper ↔ (1 : R) ∉ I := by
  rw [isProper_iff_exists_not_mem]
  constructor
  · rintro ⟨x, hx⟩ h1
    exact hx (I.hmul_subset_left x h1 (IsHyperringIdentity.mem_hmul_one x))
  · intro h1; exact ⟨1, h1⟩

/-- In a nontrivial zero-absorbing multiplicative hyperring, `⊥` is proper. -/
lemma isProper_bot [HyperringZeroAbsorb R] [Nontrivial R] : (⊥ : Hyperideal R).IsProper := by
  rw [isProper_iff_exists_not_mem]
  obtain ⟨x, hx⟩ := exists_ne (0 : R)
  exact ⟨x, by simp [hx]⟩

end SetLike

section Lattice
variable {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R]

/-- In a multiplicative hyperring, `x ∈ I ⊔ J` iff `x = a + b` with `a ∈ I` and `b ∈ J`. -/
@[grind =] lemma mem_sup {I J : Hyperideal R} {x : R} :
    x ∈ I ⊔ J ↔ ∃ a ∈ I, ∃ b ∈ J, a + b = x := by
  let S : Hyperideal R :=
    { toAddSubgroup := I.toAddSubgroup ⊔ J.toAddSubgroup
      hmul_mem_left' := fun {r x} hx z hzw ↦ by
        rcases AddSubgroup.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
        rcases MultiplicativeHyperring.hmul_add_subset r a b hzw with ⟨u, hu, v, hv, rfl⟩
        exact AddSubgroup.mem_sup.mpr ⟨u, I.hmul_subset_left r ha hu, v,
          J.hmul_subset_left r hb hv, rfl⟩
      hmul_mem_right' := fun {r x} hx z hzw ↦ by
        rcases AddSubgroup.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
        rcases MultiplicativeHyperring.add_hmul_subset r a b hzw with ⟨u, hu, v, hv, rfl⟩
        exact AddSubgroup.mem_sup.mpr ⟨u, I.hmul_subset_right ha r hu, v,
          J.hmul_subset_right hb r hv, rfl⟩ }
  have hEq : I ⊔ J = S := le_antisymm
    (sup_le (fun _ hx ↦ AddSubgroup.mem_sup.mpr ⟨_, hx, 0, J.zero_mem, add_zero _⟩)
      (fun _ hx ↦ AddSubgroup.mem_sup.mpr ⟨0, I.zero_mem, _, hx, zero_add _⟩))
    fun _ hx ↦ by
      rcases AddSubgroup.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
      exact (I ⊔ J).add_mem ((le_sup_left : I ≤ I ⊔ J) ha) ((le_sup_right : J ≤ I ⊔ J) hb)
  rw [hEq]
  exact AddSubgroup.mem_sup

/-- Minkowski-sum characterization of the join `I ⊔ J` in any multiplicative hyperring. -/
theorem coe_sup_eq_add (I J : Hyperideal R) :
    ((I ⊔ J : Hyperideal R) : Set R) = (I : Set R) + (J : Set R) := by
  ext x
  exact mem_sup

/-- Setwise product of two hyperideals `I` and `J` lies in `I ⊓ J`. -/
lemma hmulSet_le_inf (I J : Hyperideal R) : hmulSet (I : Set R) (J : Set R) ⊆ (I ⊓ J : Set R) :=
  fun _ hz ↦ ⟨I.hmulSet_subset_right _ hz, J.hmulSet_subset_left _ hz⟩

/-- Directed union of a nonempty directed family of hyperideals as a `Hyperideal`. -/
@[expose] def directedUnion {ι : Type*} [Nonempty ι] (f : ι → Hyperideal R)
    (hdir : ∀ i j : ι, ∃ k : ι, f i ≤ f k ∧ f j ≤ f k) : Hyperideal R where
  carrier := ⋃ i : ι, (f i : Set R)
  zero_mem' := by
    inhabit ι
    exact Set.mem_iUnion.mpr ⟨default, (f default).zero_mem⟩
  add_mem' := by
    rintro a b ha hb
    rcases Set.mem_iUnion.mp ha with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hb with ⟨j, hj⟩
    rcases hdir i j with ⟨k, hik, hjk⟩
    exact Set.mem_iUnion.mpr ⟨k, (f k).add_mem (hik hi) (hjk hj)⟩
  neg_mem' := by
    rintro a ha
    rcases Set.mem_iUnion.mp ha with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, (f i).neg_mem hi⟩
  hmul_mem_left' := by
    rintro r x hx z hzw
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, (f i).hmul_subset_left r hi hzw⟩
  hmul_mem_right' := by
    rintro r x hx z hzw
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, (f i).hmul_subset_right hi r hzw⟩

/-- Membership in `directedUnion`. -/
@[simp, grind =] lemma mem_directedUnion {ι : Type*} [Nonempty ι] {f : ι → Hyperideal R}
    {hdir : ∀ i j : ι, ∃ k : ι, f i ≤ f k ∧ f j ≤ f k} {x : R} :
    x ∈ directedUnion f hdir ↔ ∃ i : ι, x ∈ f i := Set.mem_iUnion

/-- Under `directedUnion`, `directedUnion f hdir` equals `⨆ i, f i`. -/
theorem directedUnion_eq_iSup {ι : Type*} [Nonempty ι] (f : ι → Hyperideal R)
    (hdir : ∀ i j : ι, ∃ k : ι, f i ≤ f k ∧ f j ≤ f k) :
    directedUnion f hdir = ⨆ i, f i :=
  le_antisymm (fun _ hx ↦ by
    rcases mem_directedUnion.mp hx with ⟨i, hi⟩
    exact (le_iSup f i : f i ≤ ⨆ j, f j) hi)
    (iSup_le fun i _ hx ↦ mem_directedUnion.mpr ⟨i, hx⟩)

end Lattice

section ColonAndAnn
variable {R : Type*} [AddCommGroup R] [CommMultiplicativeHyperring R]

/-- Colon hyperideal `(I : T) = {r ∈ R | ∀ t ∈ T, r ∘ t ⊆ I}` of a hyperideal `I` by an
arbitrary subset `T : Set R` in a commutative multiplicative hyperring. -/
@[expose] def colonSet (I : Hyperideal R) (T : Set R) : Hyperideal R where
  carrier := {r : R | ∀ t ∈ T, HyperMul.hmul r t ⊆ (I : Set R)}
  zero_mem' := fun t _ _ hzw ↦ I.hmul_subset_right I.zero_mem t hzw
  add_mem' := fun {a b} ha hb t ht z hzw ↦ by
    rcases MultiplicativeHyperring.add_hmul_subset t a b hzw with ⟨u, hu, v, hv, rfl⟩
    exact I.add_mem (ha t ht hu) (hb t ht hv)
  neg_mem' := fun {a} ha t ht z hzw ↦ by
    rw [MultiplicativeHyperring.neg_hmul] at hzw
    rcases hzw with ⟨w, hw, rfl⟩
    exact I.neg_mem (ha t ht hw)
  hmul_mem_left' := fun {s r} hr u hsu t ht z hzu ↦ by
    have hz : z ∈ hmulRight (HyperMul.hmul s r) t := mem_hmulRight_iff.mpr ⟨u, hsu, hzu⟩
    rw [hmulRight_def, MultiplicativeHyperring.hmul_assoc, ← hmulLeft_def] at hz
    rcases mem_hmulLeft_iff.mp hz with ⟨v, hv, hzv⟩
    exact I.hmul_subset_left s (hr t ht hv) hzv
  hmul_mem_right' := fun {s r} hr u hsu t ht z hzu ↦ by
    rw [CommMultiplicativeHyperring.hmul_comm] at hsu
    have hz : z ∈ hmulRight (HyperMul.hmul s r) t := mem_hmulRight_iff.mpr ⟨u, hsu, hzu⟩
    rw [hmulRight_def, MultiplicativeHyperring.hmul_assoc, ← hmulLeft_def] at hz
    rcases mem_hmulLeft_iff.mp hz with ⟨v, hv, hzv⟩
    exact I.hmul_subset_left s (hr t ht hv) hzv

/-- Membership characterization for `colonSet`. -/
@[grind =] lemma mem_colonSet_iff {I : Hyperideal R} {T : Set R} {r : R} :
    r ∈ I.colonSet T ↔ ∀ t ∈ T, HyperMul.hmul r t ⊆ (I : Set R) := Iff.rfl

/-- `I ≤ I.colonSet T` always holds. -/
lemma le_colonSet (I : Hyperideal R) (T : Set R) : I ≤ I.colonSet T :=
  fun _ hr t _ _ hzw ↦ I.hmul_subset_right hr t hzw

/-- Colon of two hyperideals `(I : J)`. -/
@[expose] def colon (I J : Hyperideal R) : Hyperideal R := I.colonSet (J : Set R)

/-- Membership characterization for `colon`. -/
@[grind =] lemma mem_colon_iff {I J : Hyperideal R} {r : R} :
    r ∈ I.colon J ↔ ∀ t ∈ J, HyperMul.hmul r t ⊆ (I : Set R) := Iff.rfl

/-- Principal colon `(I : a) = {r ∈ R | r ∘ a ⊆ I}`. -/
@[expose] def colonElem (I : Hyperideal R) (a : R) : Hyperideal R := I.colonSet {a}

/-- Membership characterization for `colonElem`. -/
@[simp, grind =] lemma mem_colonElem_iff {I : Hyperideal R} {a r : R} :
    r ∈ I.colonElem a ↔ HyperMul.hmul r a ⊆ (I : Set R) := by
  simp [colonElem, mem_colonSet_iff]

/-- `I ≤ I.colonElem a`. -/
lemma le_colonElem (I : Hyperideal R) (a : R) : I ≤ I.colonElem a :=
  I.le_colonSet {a}

/-- When `T` is not contained in `I`, `I.colonSet T` is proper (assuming weak identity `1`). -/
lemma isProper_colonSet_of_not_subset [One R] [IsHyperringIdentity R] {I : Hyperideal R}
    {T : Set R} (hT : ¬T ⊆ I) : (I.colonSet T).IsProper := by
  rw [isProper_iff_one_not_mem]
  intro h1
  apply hT
  intro t ht
  exact mem_colonSet_iff.mp h1 t ht (IsHyperringIdentity.one_mem_hmul t)

/-- In a commutative hyperring with weak identity `1`, `I.colonSet T = ⊤ ↔ T ⊆ I`. -/
lemma colonSet_eq_top_iff [One R] [IsHyperringIdentity R] {I : Hyperideal R} {T : Set R} :
    I.colonSet T = ⊤ ↔ T ⊆ (I : Set R) := by
  constructor
  · intro htop t ht
    have h1 : (1 : R) ∈ I.colonSet T := by rw [htop]; exact mem_top 1
    exact mem_colonSet_iff.mp h1 t ht (IsHyperringIdentity.one_mem_hmul t)
  · intro hT
    ext r
    exact ⟨fun _ ↦ mem_top r, fun _ t ht ↦ I.hmul_subset_left r (hT ht)⟩

/-- Annihilator `ann(x)` as a `Hyperideal R`. -/
@[expose] def ann (x : R) : Hyperideal R := (⊥ : Hyperideal R).colonElem x

/-- Membership in `Hyperideal.ann x` matches `y ∈ hyperAnnSet x`. -/
@[simp, grind =] lemma mem_ann_iff [HyperringZeroAbsorb R] {x y : R} :
    y ∈ ann x ↔ HyperMul.hmul x y = ({0} : Set R) := by
  rw [ann, mem_colonElem_iff, coe_bot, Set.subset_singleton_iff_eq,
    CommMultiplicativeHyperring.hmul_comm]
  exact ⟨fun h ↦ h.resolve_left (MultiplicativeHyperring.hmul_nonempty x y).ne_empty,
    fun h ↦ Or.inr h⟩

/-- Carrier of `Hyperideal.ann x` is `hyperAnnSet x`. -/
@[simp] lemma coe_ann [HyperringZeroAbsorb R] (x : R) :
    ((ann x : Hyperideal R) : Set R) = hyperAnnSet x := by
  ext y; simp

/-- `Hyperideal.ann x` is proper for every `x ≠ 0` under `IsHyperringIdentity R`. -/
lemma isProper_ann [HyperringZeroAbsorb R] [One R] [IsHyperringIdentity R] {x : R}
    (hx : x ≠ 0) : (ann x).IsProper := by
  rw [isProper_iff_one_not_mem, mem_ann_iff]
  intro h
  have hx0 : x ∈ ({0} : Set R) := h ▸ IsHyperringIdentity.mem_hmul_one x
  exact hx (Set.mem_singleton_iff.mp hx0)

end ColonAndAnn

end Hyperideal

/-! ### Section 2: Finite Hyperproducts, $\mathbf{C}$-Hyperideals, and $\mathbf{C}$-Closure -/

section CHyperideals
variable {R : Type*} [HyperMul R]

/-- Nonempty finite hyperproduct `hmulList₁ r l` representing `r ∘ l₁ ∘ ... ∘ l_k` without a
dummy identity element (`hmulList₁ r [] = {r}`). -/
@[expose] def hmulList₁ (r : R) : List R → Set R
  | [] => {r}
  | x :: xs => hmulLeft r (hmulList₁ x xs)

/-- Base case `hmulList₁ r [] = {r}`. -/
@[simp, grind =] lemma hmulList₁_nil (r : R) : hmulList₁ r [] = {r} := rfl

/-- Recursive step `hmulList₁ r (x :: xs) = hmulLeft r (hmulList₁ x xs)`. -/
@[simp, grind =] lemma hmulList₁_cons (r x : R) (xs : List R) :
    hmulList₁ r (x :: xs) = hmulLeft r (hmulList₁ x xs) := rfl

/-- Length-two hyperproduct `hmulList₁ r [x]` equals `HyperMul.hmul r x`. -/
@[grind =] lemma hmulList₁_singleton (r x : R) : hmulList₁ r [x] = HyperMul.hmul r x := by
  simp

/-- `hmulList₁ r l` agrees with `Hyperop.hopList HyperMul.hmul e (r :: l)` for any `e`. -/
lemma hmulList₁_eq_hopList (e r : R) (l : List R) :
    hmulList₁ r l = Hyperop.hopList HyperMul.hmul e (r :: l) := by
  induction l generalizing r with
  | nil => simp
  | cons x xs ih =>
    rw [hmulList₁_cons, ih x]
    rfl

end CHyperideals

section CHyperidealsMul
variable {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R]

/-- Every finite hyperproduct `hmulList₁ r l` is nonempty. -/
lemma hmulList₁_nonempty (r : R) (l : List R) : (hmulList₁ r l).Nonempty := by
  induction l generalizing r with
  | nil => exact ⟨r, rfl⟩
  | cons x xs ih =>
    rw [hmulList₁_cons, ← hmulSet_singleton_left]
    exact MultiplicativeHyperring.hmulSet_nonempty ⟨r, rfl⟩ (ih x)

/-- Concatenation of nonempty hyperproducts: `hmulSet (hmulList₁ r₁ l₁) (hmulList₁ r₂ l₂) =
hmulList₁ r₁ (l₁ ++ r₂ :: l₂)`. -/
theorem hmulSet_hmulList₁ (r₁ r₂ : R) (l₁ l₂ : List R) :
    hmulSet (hmulList₁ r₁ l₁) (hmulList₁ r₂ l₂) = hmulList₁ r₁ (l₁ ++ r₂ :: l₂) := by
  induction l₁ generalizing r₁ with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, hmulList₁_cons, hmulList₁_cons, ← hmulSet_singleton_left,
      MultiplicativeHyperring.hmulSet_assoc, hmulSet_singleton_left, ih x]

/-- Positive hyperpower `hmulPowSucc x n` equals `hmulList₁ x (List.replicate n x)`. -/
theorem hmulPowSucc_eq_hmulList₁ (x : R) (n : ℕ) :
    hmulPowSucc x n = hmulList₁ x (List.replicate n x) := by
  rw [MultiplicativeHyperring.hmulPowSucc_eq_hopList, List.replicate_succ,
    hmulList₁_eq_hopList x x (List.replicate n x)]

/-- A hyperideal `I` is a **C**-hyperideal if any finite hyperproduct `A ∈ C` meeting `I` is
contained in `I`. -/
@[expose] def Hyperideal.IsCHyperideal (I : Hyperideal R) : Prop :=
  ∀ (r : R) (l : List R), (hmulList₁ r l ∩ (I : Set R)).Nonempty → hmulList₁ r l ⊆ (I : Set R)

/-- Definitional unfolding of `Hyperideal.IsCHyperideal`. -/
lemma Hyperideal.isCHyperideal_def (I : Hyperideal R) :
    I.IsCHyperideal =
      ∀ (r : R) (l : List R), (hmulList₁ r l ∩ (I : Set R)).Nonempty →
        hmulList₁ r l ⊆ (I : Set R) := rfl

namespace Hyperideal

/-- For a `C`-hyperideal `I`, if `x ∘ y` meets `I`, then `x ∘ y ⊆ I`. -/
lemma IsCHyperideal.hmul_subset_of_inter {I : Hyperideal R} (hI : I.IsCHyperideal) {x y : R}
    (hinter : (HyperMul.hmul x y ∩ (I : Set R)).Nonempty) : HyperMul.hmul x y ⊆ (I : Set R) := by
  simpa using hI x [y] (by simpa using hinter)

/-- `⊤` is a `C`-hyperideal. -/
lemma isCHyperideal_top : (⊤ : Hyperideal R).IsCHyperideal := fun _ _ _ _ _ ↦ Set.mem_univ _

/-- An arbitrary intersection (`sInf`) of `C`-hyperideals is a `C`-hyperideal. -/
theorem isCHyperideal_sInf {S : Set (Hyperideal R)} (hS : ∀ I ∈ S, I.IsCHyperideal) :
    (sInf S).IsCHyperideal := by
  rintro r l ⟨z, hzA, hzS⟩ w hw
  rw [SetLike.mem_coe, mem_sInf] at hzS ⊢
  intro I hI
  exact hS I hI r l ⟨z, hzA, hzS I hI⟩ hw

/-- An indexed intersection (`iInf`) of `C`-hyperideals is a `C`-hyperideal. -/
theorem isCHyperideal_iInf {ι : Sort*} {f : ι → Hyperideal R} (hf : ∀ i, (f i).IsCHyperideal) :
    (⨅ i, f i).IsCHyperideal :=
  isCHyperideal_sInf fun _ ⟨i, hi⟩ ↦ hi ▸ hf i

/-- A directed union of `C`-hyperideals is a `C`-hyperideal. -/
theorem isCHyperideal_directedUnion {ι : Type*} [Nonempty ι] {f : ι → Hyperideal R}
    (hdir : ∀ i j : ι, ∃ k : ι, f i ≤ f k ∧ f j ≤ f k)
    (hf : ∀ i : ι, (f i).IsCHyperideal) : (directedUnion f hdir).IsCHyperideal := by
  rintro r l ⟨z, hzA, hzU⟩ w hw
  rcases Set.mem_iUnion.mp hzU with ⟨i, hi⟩
  exact Set.mem_iUnion.mpr ⟨i, hf i r l ⟨z, hzA, hi⟩ hw⟩

/-- The smallest `C`-hyperideal containing a hyperideal `I`. -/
@[expose] def cSpan (I : Hyperideal R) : Hyperideal R :=
  sInf {J : Hyperideal R | I ≤ J ∧ J.IsCHyperideal}

/-- `I ≤ I.cSpan`. -/
lemma le_cSpan (I : Hyperideal R) : I ≤ I.cSpan :=
  fun _ hx ↦ mem_sInf.mpr fun _ ⟨hIJ, _⟩ ↦ hIJ hx

/-- `I.cSpan` is a `C`-hyperideal. -/
lemma isCHyperideal_cSpan (I : Hyperideal R) : I.cSpan.IsCHyperideal :=
  isCHyperideal_sInf fun _ ⟨_, hJ⟩ ↦ hJ

/-- Universal property `I.cSpan ≤ J ↔ I ≤ J` when `J` is a `C`-hyperideal. -/
lemma cSpan_le_iff {I J : Hyperideal R} (hJ : J.IsCHyperideal) : I.cSpan ≤ J ↔ I ≤ J :=
  ⟨fun h ↦ (le_cSpan I).trans h, fun h _ hx ↦ mem_sInf.mp hx J ⟨h, hJ⟩⟩

/-- The intersection of two `C`-hyperideals is a `C`-hyperideal. -/
lemma isCHyperideal_inf {I J : Hyperideal R} (hI : I.IsCHyperideal) (hJ : J.IsCHyperideal) :
    (I ⊓ J).IsCHyperideal := by
  rintro r l ⟨z, hzA, hzI, hzJ⟩
  exact Set.subset_inter (hI r l ⟨z, hzA, hzI⟩) (hJ r l ⟨z, hzA, hzJ⟩)

/-- `cSpan` of a `C`-hyperideal recovers the hyperideal itself. -/
lemma cSpan_eq_self {I : Hyperideal R} (hI : I.IsCHyperideal) : I.cSpan = I :=
  le_antisymm ((cSpan_le_iff hI).mpr le_rfl) (le_cSpan I)

/-- The smallest `C`-hyperideal containing a subset `S : Set R`. -/
@[expose] def cSpanSet (S : Set R) : Hyperideal R :=
  sInf {I : Hyperideal R | I.IsCHyperideal ∧ S ⊆ (I : Set R)}

/-- `cSpanSet S` is always a `C`-hyperideal. -/
lemma isCHyperideal_cSpanSet (S : Set R) : (cSpanSet S).IsCHyperideal :=
  isCHyperideal_sInf fun _ hI ↦ hI.1

/-- Every subset `S` is contained in `cSpanSet S`. -/
lemma subset_cSpanSet (S : Set R) : S ⊆ (cSpanSet S : Set R) := fun _ hx ↦
  mem_sInf.mpr fun _ hI ↦ hI.2 hx

/-- Universal property of `cSpanSet`: for any `C`-hyperideal `I`, `cSpanSet S ≤ I ↔ S ⊆ I`. -/
lemma cSpanSet_le {S : Set R} {I : Hyperideal R} (hI : I.IsCHyperideal) :
    cSpanSet S ≤ I ↔ S ⊆ (I : Set R) :=
  ⟨fun h ↦ (subset_cSpanSet S).trans h, fun h _ hx ↦ mem_sInf.mp hx I ⟨hI, h⟩⟩

/-- Monotonicity of `cSpanSet`. -/
lemma cSpanSet_mono {S T : Set R} (h : S ⊆ T) : cSpanSet S ≤ cSpanSet T :=
  (cSpanSet_le (isCHyperideal_cSpanSet T)).mpr (h.trans (subset_cSpanSet T))

/-- `cSpanSet` of a `C`-hyperideal recovers the hyperideal itself. -/
lemma cSpanSet_eq_self {I : Hyperideal R} (hI : I.IsCHyperideal) : cSpanSet (I : Set R) = I :=
  le_antisymm ((cSpanSet_le hI).mpr Set.Subset.rfl) (subset_cSpanSet (I : Set R))

/-- `cSpanSet S` coincides with `(span S).cSpan`. -/
lemma cSpanSet_eq_cSpan_span (S : Set R) : cSpanSet S = (span S).cSpan :=
  le_antisymm ((cSpanSet_le (isCHyperideal_cSpan _)).mpr (subset_span.trans (le_cSpan _)))
    ((cSpan_le_iff (isCHyperideal_cSpanSet S)).mpr (span_le.mpr (subset_cSpanSet S)))

/-- The `C`-hyperideal product `cProd I J = ⟨I ∘ J⟩_C`. -/
@[expose] def cProd (I J : Hyperideal R) : Hyperideal R :=
  cSpanSet (hmulSet (I : Set R) (J : Set R))

/-- `cProd I J` is a `C`-hyperideal. -/
lemma isCHyperideal_cProd (I J : Hyperideal R) : (cProd I J).IsCHyperideal :=
  isCHyperideal_cSpanSet _

/-- Setwise product `I ∘ J` is contained in `cProd I J`. -/
lemma hmulSet_subset_cProd (I J : Hyperideal R) :
    hmulSet (I : Set R) (J : Set R) ⊆ (cProd I J : Set R) :=
  subset_cSpanSet _

/-- When `I` and `J` are `C`-hyperideals, `cProd I J ≤ I ⊓ J`. -/
lemma cProd_le_inf {I J : Hyperideal R} (hI : I.IsCHyperideal) (hJ : J.IsCHyperideal) :
    cProd I J ≤ I ⊓ J :=
  (cSpanSet_le (isCHyperideal_inf hI hJ)).mpr (hmulSet_le_inf I J)

/-- Finite nonempty indexed `C`-hyperideal product `∏_{i=0}^n I_i`. -/
@[expose] def finCProd : {n : ℕ} → (Fin (n + 1) → Hyperideal R) → Hyperideal R
  | 0, I => I 0
  | _ + 1, I => cProd (finCProd (Fin.init I)) (I (Fin.last _))

/-- `finCProd I` is a `C`-hyperideal when every factor `I i` is a `C`-hyperideal. -/
lemma isCHyperideal_finCProd {n : ℕ} {I : Fin (n + 1) → Hyperideal R}
    (hI : ∀ i, (I i).IsCHyperideal) : (finCProd I).IsCHyperideal := by
  cases n with
  | zero => exact hI 0
  | succ _ => exact isCHyperideal_cProd _ _

/-- If every factor `I i` is a `C`-hyperideal, then `finCProd I ≤ ⨅ i, I i`. -/
lemma finCProd_le_iInf {n : ℕ} {I : Fin (n + 1) → Hyperideal R}
    (hI : ∀ i, (I i).IsCHyperideal) : finCProd I ≤ ⨅ i, I i := by
  induction n with
  | zero =>
    intro x hx
    rw [mem_iInf]
    intro i; rw [Fin.eq_zero i]; exact hx
  | succ n ih =>
    have hinit : ∀ i : Fin (n + 1), (Fin.init I i).IsCHyperideal := fun i ↦ hI i.castSucc
    have h1 : finCProd (Fin.init I) ≤ ⨅ i, Fin.init I i := ih hinit
    have h2 : cProd (finCProd (Fin.init I)) (I (Fin.last _)) ≤
        finCProd (Fin.init I) ⊓ I (Fin.last _) :=
      cProd_le_inf (isCHyperideal_finCProd hinit) (hI (Fin.last _))
    intro x hx
    have hx' := h2 hx
    rw [mem_iInf]
    intro i
    refine Fin.lastCases hx'.2 (fun j ↦ mem_iInf.mp (h1 hx'.1) j) i

/-- If `x i ∈ I i` for each `i : Fin (n + 1)`, then the list hyperproduct of `List.ofFn x` is
contained in `finCProd I`. -/
lemma hmulList_ofFn_subset_finCProd [One R] {n : ℕ} {I : Fin (n + 1) → Hyperideal R}
    {x : Fin (n + 1) → R} (hx : ∀ i, x i ∈ I i) :
    hmulList (List.ofFn x) ⊆ (finCProd I : Set R) := by
  induction n with
  | zero =>
    simp only [List.ofFn_succ, List.ofFn_zero, hmulList_singleton, finCProd,
      Set.singleton_subset_iff]
    exact hx 0
  | succ n ih =>
    have hinit : hmulList (List.ofFn (Fin.init x)) ⊆ (finCProd (Fin.init I) : Set R) :=
      ih fun i ↦ hx i.castSucc
    have hconcat : List.ofFn x = List.ofFn (Fin.init x) ++ [x (Fin.last _)] :=
      List.ofFn_succ_last (f := x)
    rw [hconcat, finCProd]
    have hsub : hmulSet (hmulList (List.ofFn (Fin.init x))) {x (Fin.last _)} ⊆
        (cProd (finCProd (Fin.init I)) (I (Fin.last _)) : Set R) :=
      (hmulSet_mono hinit (Set.singleton_subset_iff.mpr (hx (Fin.last _)))).trans
        (hmulSet_subset_cProd _ _)
    refine Set.Subset.trans ?_ hsub
    have hne : (List.ofFn (Fin.init x)) ≠ [] := by simp
    generalize List.ofFn (Fin.init x) = l at hne ⊢
    induction l with
    | nil => exact absurd rfl hne
    | cons a as ih_l =>
      cases as with
      | nil =>
        simp only [List.singleton_append, hmulList_cons_cons, hmulList_singleton,
          hmulSet_singleton_left, hmulLeft_singleton]
        exact Set.Subset.rfl
      | cons b bs =>
        simp only [List.cons_append, hmulList_cons_cons]
        rw [← MultiplicativeHyperring.hmulLeft_hmulSet]
        exact hmulLeft_mono (ih_l (List.cons_ne_nil b bs))

/-- Every hyperideal in `DiscreteMulHyper R` is automatically a `C`-hyperideal. -/
lemma isCHyperideal_discrete {A : Type*} [NonUnitalRing A] (I : Hyperideal (DiscreteMulHyper A)) :
    I.IsCHyperideal := by
  have hsing : ∀ (r : DiscreteMulHyper A) (l : List (DiscreteMulHyper A)),
      ∃ z, hmulList₁ r l = {z} := by
    intro r l
    induction l generalizing r with
    | nil => exact ⟨r, rfl⟩
    | cons x xs ih =>
      rcases ih x with ⟨z, hz⟩
      refine ⟨⟨r.val * z.val⟩, ?_⟩
      rw [hmulList₁_cons, hz, hmulLeft_singleton, DiscreteMulHyper.hmul_mk]
  rintro r l ⟨z, hzA, hzI⟩ w hw
  rcases hsing r l with ⟨u, hu⟩
  rw [hu, Set.mem_singleton_iff] at hzA hw
  rwa [hw, ← hzA]

end Hyperideal
end CHyperidealsMul

section CColon
variable {R : Type*} [AddCommGroup R] [CommMultiplicativeHyperring R]

namespace Hyperideal

/-- The colon hyperideal `(I : T)` of a `C`-hyperideal `I` by any subset `T` is a `C`-hyperideal. -/
theorem isCHyperideal_colonSet {I : Hyperideal R} (hI : I.IsCHyperideal) (T : Set R) :
    (I.colonSet T).IsCHyperideal := by
  rintro r l ⟨z, hzA, hzC⟩ w hw t ht u hut
  have heq : hmulSet (hmulList₁ r l) {t} = hmulList₁ r (l ++ [t]) := by
    simpa [hmulList₁_nil] using hmulSet_hmulList₁ r t l []
  have hsub : hmulList₁ r (l ++ [t]) ⊆ (I : Set R) := by
    apply hI r (l ++ [t])
    obtain ⟨p, hp⟩ := MultiplicativeHyperring.hmul_nonempty z t
    have hpL : p ∈ hmulList₁ r (l ++ [t]) := by
      rw [← heq]
      exact mem_hmulSet_iff.mpr ⟨z, hzA, t, rfl, hp⟩
    exact ⟨p, hpL, mem_colonSet_iff.mp hzC t ht hp⟩
  apply hsub
  rw [← heq]
  exact mem_hmulSet_iff.mpr ⟨w, hw, t, rfl, hut⟩

/-- Smallest `C`-hyperideal containing `I` and `x`. -/
@[expose] def cInsert (I : Hyperideal R) (x : R) : Hyperideal R := (I ⊔ span {x}).cSpan

/-- `I ≤ I.cInsert x`. -/
lemma le_cInsert (I : Hyperideal R) (x : R) : I ≤ I.cInsert x :=
  (le_sup_left : I ≤ I ⊔ span {x}).trans (le_cSpan _)

/-- `x ∈ I.cInsert x`. -/
lemma mem_cInsert_self (I : Hyperideal R) (x : R) : x ∈ I.cInsert x :=
  le_cSpan _ ((le_sup_right : span {x} ≤ I ⊔ span {x}) (subset_span (Set.mem_singleton x)))

/-- `I.cInsert x` is a `C`-hyperideal. -/
lemma isCHyperideal_cInsert (I : Hyperideal R) (x : R) : (I.cInsert x).IsCHyperideal :=
  isCHyperideal_cSpan _

/-- Universal property of `cInsert`: for a `C`-hyperideal `J`, `I.cInsert x ≤ J ↔ I ≤ J ∧ x ∈ J`. -/
lemma cInsert_le_iff {I J : Hyperideal R} (hJ : J.IsCHyperideal) {x : R} :
    I.cInsert x ≤ J ↔ I ≤ J ∧ x ∈ J := by
  rw [cInsert, cSpan_le_iff hJ, sup_le_iff, span_le, Set.singleton_subset_iff, SetLike.mem_coe]

/-- Key product property of `cInsert`: if `P` is a `C`-hyperideal and `x ∘ y ⊆ P`, then
`(P.cInsert x) ∘ (P.cInsert y) ⊆ P`. -/
theorem hmulSet_cInsert_subset {P : Hyperideal R} (hP : P.IsCHyperideal) {x y : R}
    (hxy : HyperMul.hmul x y ⊆ (P : Set R)) :
    hmulSet (P.cInsert x : Set R) (P.cInsert y : Set R) ⊆ (P : Set R) := by
  have hyK : P.cInsert y ≤ P.colonElem x := by
    rw [colonElem, cInsert_le_iff (isCHyperideal_colonSet hP {x})]
    refine ⟨P.le_colonElem x, ?_⟩
    rw [mem_colonSet_iff]
    intro t ht
    rw [Set.mem_singleton_iff.mp ht, CommMultiplicativeHyperring.hmul_comm]
    exact hxy
  have hxK : P.cInsert x ≤ P.colonSet (P.cInsert y : Set R) := by
    rw [cInsert_le_iff (isCHyperideal_colonSet hP _)]
    refine ⟨P.le_colonSet _, fun v hv ↦ ?_⟩
    rw [CommMultiplicativeHyperring.hmul_comm]
    exact mem_colonElem_iff.mp (hyK hv)
  rintro z hz
  rcases mem_hmulSet_iff.mp hz with ⟨u, hu, v, hv, hzu⟩
  exact mem_colonSet_iff.mp (hxK hu) v hv hzu

/-- Colon of a `C`-hyperideal by an element is again a `C`-hyperideal. -/
lemma isCHyperideal_colonElem {I : Hyperideal R} (hI : I.IsCHyperideal) (a : R) :
    (I.colonElem a).IsCHyperideal :=
  isCHyperideal_colonSet hI {a}

/-- Left colonization preserves `cSpanSet`: `hmulSet (cSpanSet A) B ⊆ cSpanSet (hmulSet A B)`. -/
lemma hmulSet_cSpanSet_left (A B : Set R) :
    hmulSet (cSpanSet A : Set R) B ⊆ (cSpanSet (hmulSet A B) : Set R) := by
  rintro z hz
  rcases mem_hmulSet_iff.mp hz with ⟨a, ha, b, hb, hzab⟩
  have hle : cSpanSet A ≤ (cSpanSet (hmulSet A B)).colonElem b := by
    refine (cSpanSet_le (isCHyperideal_colonElem (isCHyperideal_cSpanSet _) b)).mpr ?_
    intro x hx
    rw [SetLike.mem_coe, mem_colonElem_iff]
    exact (subset_hmulSet_of_mem hx hb).trans (subset_cSpanSet _)
  exact mem_colonElem_iff.mp (hle ha) hzab

/-- Right colonization preserves `cSpanSet`: `hmulSet A (cSpanSet B) ⊆ cSpanSet (hmulSet A B)`. -/
lemma hmulSet_cSpanSet_right (A B : Set R) :
    hmulSet A (cSpanSet B : Set R) ⊆ (cSpanSet (hmulSet A B) : Set R) := by
  rw [MultiplicativeHyperring.hmulSet_comm, MultiplicativeHyperring.hmulSet_comm A B]
  exact hmulSet_cSpanSet_left B A

/-- Associativity of `cProd` in a commutative multiplicative hyperring. -/
lemma cProd_assoc (I J K : Hyperideal R) : cProd (cProd I J) K = cProd I (cProd J K) := by
  apply le_antisymm
  · refine (cSpanSet_le (isCHyperideal_cProd _ _)).mpr ?_
    refine (hmulSet_cSpanSet_left (hmulSet (I : Set R) (J : Set R)) (K : Set R)).trans ?_
    rw [MultiplicativeHyperring.hmulSet_assoc (I : Set R) (J : Set R) (K : Set R)]
    exact (cSpanSet_le (isCHyperideal_cProd _ _)).mpr
      ((hmulSet_mono Set.Subset.rfl (subset_cSpanSet _)).trans (subset_cSpanSet _))
  · refine (cSpanSet_le (isCHyperideal_cProd _ _)).mpr ?_
    refine (hmulSet_cSpanSet_right (I : Set R) (hmulSet (J : Set R) (K : Set R))).trans ?_
    rw [← MultiplicativeHyperring.hmulSet_assoc (I : Set R) (J : Set R) (K : Set R)]
    exact (cSpanSet_le (isCHyperideal_cProd _ _)).mpr
      ((hmulSet_mono (subset_cSpanSet _) Set.Subset.rfl).trans (subset_cSpanSet _))

end Hyperideal
end CColon

/-! ### Section 3: Prime, Primary, Minimal Prime Hyperideals, and Prime Radical -/

namespace Hyperideal
section PrimeAndRadical
variable {R : Type*} [AddCommGroup R] [HyperMul R]

/-- A hyperideal `P` is prime if it is proper and `x ∘ y ⊆ P → x ∈ P ∨ y ∈ P` for all
`x, y : R`. -/
@[expose] def IsPrimeHyperideal (P : Hyperideal R) : Prop :=
  P.IsProper ∧ ∀ x y : R, HyperMul.hmul x y ⊆ (P : Set R) → x ∈ P ∨ y ∈ P

/-- Definitional unfolding of `Hyperideal.IsPrimeHyperideal`. -/
lemma isPrimeHyperideal_def (P : Hyperideal R) :
    P.IsPrimeHyperideal =
      (P.IsProper ∧ ∀ x y : R, HyperMul.hmul x y ⊆ (P : Set R) → x ∈ P ∨ y ∈ P) := rfl

/-- Characterization of `Hyperideal.IsPrimeHyperideal`. -/
@[grind =] lemma isPrimeHyperideal_iff {P : Hyperideal R} :
    P.IsPrimeHyperideal ↔
      P.IsProper ∧ ∀ x y : R, HyperMul.hmul x y ⊆ (P : Set R) → x ∈ P ∨ y ∈ P := Iff.rfl

/-- Properness extracted from `Hyperideal.IsPrimeHyperideal`. -/
lemma IsPrimeHyperideal.isProper {P : Hyperideal R} (hP : P.IsPrimeHyperideal) : P.IsProper := hP.1

/-- Primality implication extracted from `Hyperideal.IsPrimeHyperideal`. -/
lemma IsPrimeHyperideal.mem_or_mem {P : Hyperideal R} (hP : P.IsPrimeHyperideal) {x y : R}
    (hxy : HyperMul.hmul x y ⊆ (P : Set R)) : x ∈ P ∨ y ∈ P := hP.2 x y hxy

/-- The prime radical `r(I)` of a hyperideal `I`: intersection of all prime hyperideals containing
`I` (`⊤ = R` when no such prime hyperideal exists). -/
@[expose] def primeRadical (I : Hyperideal R) : Hyperideal R :=
  sInf {P : Hyperideal R | P.IsPrimeHyperideal ∧ I ≤ P}

/-- Definitional unfolding of `Hyperideal.primeRadical`. -/
lemma primeRadical_def (I : Hyperideal R) :
    I.primeRadical = sInf {P : Hyperideal R | P.IsPrimeHyperideal ∧ I ≤ P} := rfl

/-- Membership characterization for `Hyperideal.primeRadical`. -/
@[grind =] lemma mem_primeRadical_iff {I : Hyperideal R} {x : R} :
    x ∈ I.primeRadical ↔ ∀ P : Hyperideal R, P.IsPrimeHyperideal → I ≤ P → x ∈ P := by
  rw [primeRadical_def, mem_sInf]
  exact ⟨fun h P hP hIP ↦ h P ⟨hP, hIP⟩, fun h P ⟨hP, hIP⟩ ↦ h P hP hIP⟩

/-- Any hyperideal `I` is contained in its prime radical `r(I)`. -/
lemma le_primeRadical (I : Hyperideal R) : I ≤ I.primeRadical :=
  fun _ hx ↦ mem_primeRadical_iff.mpr fun _ _ hIP ↦ hIP hx

/-- Monotonicity of `Hyperideal.primeRadical`. -/
lemma primeRadical_mono {I J : Hyperideal R} (h : I ≤ J) : I.primeRadical ≤ J.primeRadical :=
  fun _ hx ↦ mem_primeRadical_iff.mpr fun P hP hJP ↦ mem_primeRadical_iff.mp hx P hP (h.trans hJP)

/-- If `P` is a prime hyperideal, then `r(P) = P`. -/
lemma primeRadical_eq_self {P : Hyperideal R} (hP : P.IsPrimeHyperideal) :
    P.primeRadical = P :=
  le_antisymm (fun _ hx ↦ mem_primeRadical_iff.mp hx P hP le_rfl) (le_primeRadical P)

/-- Idempotence `r(r(I)) = r(I)` of the prime radical. -/
@[simp] lemma primeRadical_idem (I : Hyperideal R) :
    I.primeRadical.primeRadical = I.primeRadical := by
  apply le_antisymm
  · intro x hx
    rw [mem_primeRadical_iff] at hx ⊢
    intro P hP hIP
    exact hx P hP fun _ hy ↦ mem_primeRadical_iff.mp hy P hP hIP
  · exact le_primeRadical _

/-- A hyperideal `Q` is primary if it is proper and `x ∘ y ⊆ Q → x ∈ Q ∨ y ∈ r(Q)` for all
`x, y : R`. -/
@[expose] def IsPrimaryHyperideal (Q : Hyperideal R) : Prop :=
  Q.IsProper ∧ ∀ x y : R, HyperMul.hmul x y ⊆ (Q : Set R) → x ∈ Q ∨ y ∈ Q.primeRadical

/-- Definitional unfolding of `Hyperideal.IsPrimaryHyperideal`. -/
lemma isPrimaryHyperideal_def (Q : Hyperideal R) :
    Q.IsPrimaryHyperideal =
      (Q.IsProper ∧ ∀ x y : R, HyperMul.hmul x y ⊆ (Q : Set R) → x ∈ Q ∨ y ∈ Q.primeRadical) :=
  rfl

/-- `P` is a minimal prime hyperideal over `I` (`I ≤ P`). -/
@[expose] def IsMinimalPrimeOver (P I : Hyperideal R) : Prop :=
  P.IsPrimeHyperideal ∧ I ≤ P ∧ ∀ Q : Hyperideal R, Q.IsPrimeHyperideal → I ≤ Q → Q ≤ P → Q = P

/-- `P` is a minimal prime hyperideal of `R` (minimal over `⊥`). -/
@[expose] def IsMinimalPrime (P : Hyperideal R) : Prop := P.IsMinimalPrimeOver ⊥

end PrimeAndRadical

section RadicalCalculus
variable {R : Type*} [AddCommGroup R] [CommMultiplicativeHyperring R]

/-- Every element `r` with `r^(n+1) ⊆ I` belongs to `I.primeRadical`. -/
lemma mem_primeRadical_of_hmulPowSucc_subset {I : Hyperideal R} {x : R} {n : ℕ}
    (hn : hmulPowSucc x n ⊆ (I : Set R)) : x ∈ I.primeRadical := by
  rw [mem_primeRadical_iff]
  intro P hP hIP
  have hPpow : hmulPowSucc x n ⊆ (P : Set R) := hn.trans (SetLike.coe_subset_coe.mpr hIP)
  clear hn
  induction n with
  | zero => exact hPpow (by simp)
  | succ n ih =>
    by_contra hxP
    apply hxP
    apply ih
    intro u hu
    have hux : HyperMul.hmul u x ⊆ (P : Set R) := by
      intro z hz
      exact hPpow (mem_hmulRight_iff.mpr ⟨u, hu, hz⟩)
    exact (hP.mem_or_mem hux).resolve_right hxP

/-- **Dasgupta (2007), Proposition 3.2**: If `I` is a `C`-hyperideal of a commutative multiplicative
hyperring `R`, then `x ∈ I.primeRadical ↔ ∃ n : ℕ, hmulPowSucc x n ⊆ I`. -/
theorem mem_primeRadical_iff_of_isCHyperideal {I : Hyperideal R} (hI : I.IsCHyperideal) {x : R} :
    x ∈ I.primeRadical ↔ ∃ n : ℕ, hmulPowSucc x n ⊆ (I : Set R) := by
  constructor
  · intro hx
    by_contra hnone
    push Not at hnone
    let Δ : Set (Hyperideal R) :=
      {J : Hyperideal R | I ≤ J ∧ J.IsCHyperideal ∧ ∀ n : ℕ, (hmulPowSucc x n ∩ (J : Set R)) = ∅}
    have hIΔ : I ∈ Δ := by
      refine ⟨le_rfl, hI, fun n ↦ ?_⟩
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨hzp, hzI⟩
      apply hnone n
      rw [hmulPowSucc_eq_hmulList₁] at hzp ⊢
      exact hI x (List.replicate n x) ⟨z, hzp, hzI⟩
    have hzorn : ∀ c ⊆ Δ, IsChain (· ≤ ·) c → ∃ ub ∈ Δ, ∀ J ∈ c, J ≤ ub := by
      intro c hcΔ hchain
      rcases c.eq_empty_or_nonempty with rfl | hne
      · exact ⟨I, hIΔ, fun _ h ↦ absurd h (Set.notMem_empty _)⟩
      · have _instC : Nonempty c := hne.to_subtype
        have hdir : ∀ i j : c, ∃ k : c, i.1 ≤ k.1 ∧ j.1 ≤ k.1 := by
          intro i j
          rcases hchain.total i.2 j.2 with hij | hji
          · exact ⟨j, hij, le_rfl⟩
          · exact ⟨i, le_rfl, hji⟩
        let U := directedUnion (fun i : c ↦ i.1) hdir
        refine ⟨U, ⟨?_, ?_, ?_⟩, fun J hJ _ hz ↦ ?_⟩
        · exact fun _ hz ↦ mem_directedUnion.mpr ⟨⟨_, hne.some_mem⟩, (hcΔ hne.some_mem).1 hz⟩
        · exact isCHyperideal_directedUnion hdir fun i ↦ (hcΔ i.2).2.1
        · intro n
          rw [Set.eq_empty_iff_forall_notMem]
          rintro z ⟨hzp, hzU⟩
          rcases mem_directedUnion.mp hzU with ⟨⟨J, hJ⟩, hzJ⟩
          have hempty := (hcΔ hJ).2.2 n
          have hmem : z ∈ hmulPowSucc x n ∩ (J : Set R) := ⟨hzp, hzJ⟩
          rw [hempty] at hmem
          exact hmem
        · exact mem_directedUnion.mpr ⟨⟨J, hJ⟩, hz⟩
    obtain ⟨P, hPΔ, hPmax⟩ := zorn_le₀ Δ hzorn
    have hPproper : P.IsProper := by
      rw [isProper_iff_exists_not_mem]
      refine ⟨x, fun hxP ↦ ?_⟩
      have hempty := hPΔ.2.2 0
      have hmem : x ∈ hmulPowSucc x 0 ∩ (P : Set R) := ⟨rfl, hxP⟩
      rw [hempty] at hmem
      exact hmem
    have hPprime : P.IsPrimeHyperideal := by
      refine ⟨hPproper, fun a b hab ↦ ?_⟩
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨haP, hbP⟩
      have hPa : P < P.cInsert a :=
        lt_of_le_of_ne (P.le_cInsert a) fun heq ↦ haP (heq ▸ P.mem_cInsert_self a)
      have hPb : P < P.cInsert b :=
        lt_of_le_of_ne (P.le_cInsert b) fun heq ↦ hbP (heq ▸ P.mem_cInsert_self b)
      have hnot_a : ¬(P.cInsert a ∈ Δ) := fun h ↦ hPa.not_ge (hPmax h hPa.le)
      have hnot_b : ¬(P.cInsert b ∈ Δ) := fun h ↦ hPb.not_ge (hPmax h hPb.le)
      have hmeet : ∀ (y : R), P < P.cInsert y → ¬(P.cInsert y ∈ Δ) →
          ∃ n : ℕ, (hmulPowSucc x n ∩ (P.cInsert y : Set R)).Nonempty := by
        intro y _ hnoty
        by_contra hnone'
        push Not at hnone'
        apply hnoty
        exact ⟨hPΔ.1.trans (P.le_cInsert y), P.isCHyperideal_cInsert y, hnone'⟩
      obtain ⟨m, u, hum, hua⟩ := hmeet a hPa hnot_a
      obtain ⟨n, v, hvn, hvb⟩ := hmeet b hPb hnot_b
      have huv_sub : HyperMul.hmul u v ⊆ (P : Set R) := by
        have hsub := hmulSet_cInsert_subset hPΔ.2.1 hab
        exact (subset_hmulSet_of_mem hua hvb).trans hsub
      obtain ⟨w, hw⟩ := MultiplicativeHyperring.hmul_nonempty u v
      have hwP : w ∈ P := huv_sub hw
      have hwPow : w ∈ hmulPowSucc x (m + n + 1) := by
        rw [← MultiplicativeHyperring.hmulPowSucc_add]
        exact subset_hmulSet_of_mem hum hvn hw
      have hmem : w ∈ hmulPowSucc x (m + n + 1) ∩ (P : Set R) := ⟨hwPow, hwP⟩
      rw [hPΔ.2.2 (m + n + 1)] at hmem
      exact hmem
    have hxP := mem_primeRadical_iff.mp hx P hPprime hPΔ.1
    have hmem : x ∈ hmulPowSucc x 0 ∩ (P : Set R) := ⟨rfl, hxP⟩
    rw [hPΔ.2.2 0] at hmem
    exact hmem
  · rintro ⟨n, hn⟩
    exact mem_primeRadical_of_hmulPowSucc_subset hn

private def hmulSetPowSucc {R : Type*} [HyperMul R] (A : Set R) : ℕ → Set R
  | 0 => A
  | n + 1 => hmulSet (hmulSetPowSucc A n) A

private lemma hmulPowSucc_subset_hmulSetPowSucc {R : Type*} [HyperMul R] {A : Set R} {a : R}
    (ha : a ∈ A) (n : ℕ) : hmulPowSucc a n ⊆ hmulSetPowSucc A n := by
  induction n with
  | zero => exact Set.singleton_subset_iff.mpr ha
  | succ n ih =>
    rw [hmulPowSucc_succ, ← hmulSet_singleton_right]
    exact hmulSet_mono ih (Set.singleton_subset_iff.mpr ha)

private lemma exists_list_hmulSetPowSucc_hmulList₁ {S : Type*} [AddCommGroup S]
    [MultiplicativeHyperring S] (r : S) (l : List S) (n : ℕ) :
    ∃ l' : List S, hmulSetPowSucc (hmulList₁ r l) n = hmulList₁ r l' := by
  induction n with
  | zero => exact ⟨l, rfl⟩
  | succ n ih =>
    rcases ih with ⟨l', hl'⟩
    refine ⟨l' ++ r :: l, ?_⟩
    rw [hmulSetPowSucc, hl', hmulSet_hmulList₁]

/-- If `I` is a `C`-hyperideal of a commutative multiplicative hyperring, then `I.primeRadical` is
also a `C`-hyperideal. -/
theorem isCHyperideal_primeRadical_of_isCHyperideal {I : Hyperideal R} (hI : I.IsCHyperideal) :
    I.primeRadical.IsCHyperideal := by
  rintro r l ⟨z, hzA, hzR⟩ w hw
  rw [SetLike.mem_coe, mem_primeRadical_iff_of_isCHyperideal hI] at hzR ⊢
  obtain ⟨n, hn⟩ := hzR
  refine ⟨n, ?_⟩
  obtain ⟨l', hl'⟩ := exists_list_hmulSetPowSucc_hmulList₁ r l n
  have hsub : hmulSetPowSucc (hmulList₁ r l) n ⊆ (I : Set R) := by
    obtain ⟨p, hp⟩ := MultiplicativeHyperring.hmulPowSucc_nonempty z n
    have hp_set : p ∈ hmulSetPowSucc (hmulList₁ r l) n :=
      hmulPowSucc_subset_hmulSetPowSucc hzA n hp
    rw [hl'] at hp_set ⊢
    exact hI r l' ⟨p, hp_set, hn hp⟩
  exact (hmulPowSucc_subset_hmulSetPowSucc hw n).trans hsub

/-- Every prime hyperideal `P` containing `I` contains a minimal prime hyperideal over `I`. -/
theorem exists_minimalPrimeOver_le {I P : Hyperideal R} (hP : P.IsPrimeHyperideal) (hIP : I ≤ P) :
    ∃ Q : Hyperideal R, Q.IsMinimalPrimeOver I ∧ Q ≤ P := by
  let Δ : Set (Hyperideal R) := {Q : Hyperideal R | Q.IsPrimeHyperideal ∧ I ≤ Q ∧ Q ≤ P}
  have hPΔ : P ∈ Δ := ⟨hP, hIP, le_rfl⟩
  have hzorn : ∀ c ⊆ Δ, IsChain (fun A B : Hyperideal R ↦ B ≤ A) c →
      ∃ lb ∈ Δ, ∀ Q ∈ c, lb ≤ Q := by
    intro c hcΔ hchain
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨P, hPΔ, fun _ h ↦ absurd h (Set.notMem_empty _)⟩
    · refine ⟨sInf c, ⟨⟨?_, fun x y hxy ↦ ?_⟩, ?_, ?_⟩, fun Q hQ ↦ sInf_le hQ⟩
      · rcases hne with ⟨Q₀, hQ₀⟩
        obtain ⟨x, hx⟩ := isProper_iff_exists_not_mem.mp (hcΔ hQ₀).1.isProper
        exact isProper_iff_exists_not_mem.mpr ⟨x, fun hxs ↦ hx (mem_sInf.mp hxs Q₀ hQ₀)⟩
      · by_contra hnot
        push Not at hnot
        rcases hnot with ⟨hx, hy⟩
        rw [mem_sInf] at hx hy
        push Not at hx hy
        rcases hx with ⟨Q₁, hQ₁, hxQ₁⟩
        rcases hy with ⟨Q₂, hQ₂, hyQ₂⟩
        rcases hchain.total hQ₁ hQ₂ with h21 | h12
        · have hsub : HyperMul.hmul x y ⊆ (Q₂ : Set R) :=
            hxy.trans (fun _ hz ↦ mem_sInf.mp hz Q₂ hQ₂)
          exact ((hcΔ hQ₂).1.mem_or_mem hsub).elim (fun hx2 ↦ hxQ₁ (h21 hx2)) hyQ₂
        · have hsub : HyperMul.hmul x y ⊆ (Q₁ : Set R) :=
            hxy.trans (fun _ hz ↦ mem_sInf.mp hz Q₁ hQ₁)
          exact ((hcΔ hQ₁).1.mem_or_mem hsub).elim hxQ₁ fun hy1 ↦ hyQ₂ (h12 hy1)
      · exact le_sInf fun Q hQ ↦ (hcΔ hQ).2.1
      · rcases hne with ⟨Q₀, hQ₀⟩
        exact (sInf_le hQ₀).trans (hcΔ hQ₀).2.2
  obtain ⟨Q, hQΔ, hQmin⟩ := zorn_le₀ (α := (Hyperideal R)ᵒᵈ) Δ hzorn
  exact ⟨Q, ⟨hQΔ.1, hQΔ.2.1, fun Q' hQ' hIQ' hQ'Q ↦
    le_antisymm hQ'Q (hQmin ⟨hQ', hIQ', hQ'Q.trans hQΔ.2.2⟩ hQ'Q)⟩, hQΔ.2.2⟩

/-- In a commutative zero-absorbing multiplicative hyperring where `⊥` is a `C`-hyperideal,
`IsReducedHyperring R` holds if and only if `(⊥ : Hyperideal R).primeRadical = ⊥`. -/
theorem isReducedHyperring_iff_primeRadical_bot [HyperringZeroAbsorb R]
    (hbot : (⊥ : Hyperideal R).IsCHyperideal) :
    IsReducedHyperring R ↔ (⊥ : Hyperideal R).primeRadical = ⊥ := by
  constructor
  · intro hred
    apply le_antisymm
    · intro x hx
      rw [mem_primeRadical_iff_of_isCHyperideal hbot] at hx
      obtain ⟨n, hn⟩ := hx
      have hpow0 : hmulPowSucc x n = ({0} : Set R) := by
        ext y
        constructor
        · intro hy
          exact mem_bot.mp (hn hy)
        · rintro rfl
          obtain ⟨z, hz⟩ := MultiplicativeHyperring.hmulPowSucc_nonempty x n
          rwa [mem_bot.mp (hn hz)] at hz
      rw [mem_bot]
      exact hred x n hpow0
    · exact le_primeRadical ⊥
  · intro hrad x n hpow0
    have hx : x ∈ (⊥ : Hyperideal R).primeRadical :=
      mem_primeRadical_of_hmulPowSucc_subset (by rw [hpow0, coe_bot])
    rw [hrad, mem_bot] at hx
    exact hx

/-- In a commutative zero-absorbing multiplicative hyperring where `⊥` is a `C`-hyperideal,
`IsIntegralHyperdomain R` holds iff `⊥` is a prime hyperideal (assuming `Nontrivial R`). -/
theorem isIntegralHyperdomain_iff_isPrime_bot [HyperringZeroAbsorb R] [Nontrivial R]
    (hbot : (⊥ : Hyperideal R).IsCHyperideal) :
    IsIntegralHyperdomain R ↔ (⊥ : Hyperideal R).IsPrimeHyperideal := by
  constructor
  · intro hdom
    refine ⟨isProper_bot, fun x y hxy ↦ ?_⟩
    obtain ⟨z, hz⟩ := MultiplicativeHyperring.hmul_nonempty x y
    have hz0 : z = 0 := mem_bot.mp (hxy hz)
    rcases hdom x y (hz0 ▸ hz) with rfl | rfl <;> simp
  · rintro ⟨_, hprime⟩ x y h0
    have hsub : HyperMul.hmul x y ⊆ ((⊥ : Hyperideal R) : Set R) :=
      hbot.hmul_subset_of_inter ⟨0, h0, zero_mem _⟩
    simpa using hprime x y hsub

end RadicalCalculus
end Hyperideal

/-! ### Section 4: Functoriality Along Good Homomorphisms -/

namespace Hyperideal
section Functoriality
variable {R S : Type*} [AddCommGroup R] [HyperMul R] [AddCommGroup S] [HyperMul S]

/-- Preimage hyperideal `f⁻¹(J)` along a good homomorphism `f : R → S`. -/
@[expose] def comap (f : HyperringGoodHom R S) (J : Hyperideal S) : Hyperideal R where
  toAddSubgroup := J.toAddSubgroup.comap f.toAddMonoidHom
  hmul_mem_left' := fun {r x} hx z hzw ↦ by
    change f z ∈ J
    exact J.hmul_subset_left (f r) hx (f.image_hmul r x ▸ ⟨z, hzw, rfl⟩)
  hmul_mem_right' := fun {r x} hx z hzw ↦ by
    change f z ∈ J
    exact J.hmul_subset_right hx (f r) (f.image_hmul x r ▸ ⟨z, hzw, rfl⟩)

/-- Membership characterization for `Hyperideal.comap`. -/
@[simp, grind =] lemma mem_comap_iff {f : HyperringGoodHom R S} {J : Hyperideal S} {x : R} :
    x ∈ J.comap f ↔ f x ∈ J := Iff.rfl

/-- Preimage of a proper hyperideal is proper if `f` is surjective. -/
lemma IsProper.comap_of_surjective {f : HyperringGoodHom R S} (hf : Function.Surjective f)
    {J : Hyperideal S} (hJ : J.IsProper) : (J.comap f).IsProper := by
  rw [isProper_iff_exists_not_mem] at hJ ⊢
  rcases hJ with ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨x, hy⟩

/-- Image hyperideal `f(I)` along a surjective good homomorphism `f : R → S`. -/
@[expose] def mapOfSurjective (f : HyperringGoodHom R S) (hf : Function.Surjective f)
    (I : Hyperideal R) :
    Hyperideal S where
  toAddSubgroup := I.toAddSubgroup.map f.toAddMonoidHom
  hmul_mem_left' := fun {s y} hy z hzw ↦ by
    rcases hy with ⟨x, hx, rfl⟩
    obtain ⟨r, rfl⟩ := hf s
    rw [f.coe_toAddMonoidHom, ← f.image_hmul] at hzw
    rcases hzw with ⟨u, hu, rfl⟩
    exact ⟨u, I.hmul_subset_left r hx hu, rfl⟩
  hmul_mem_right' := fun {s y} hy z hzw ↦ by
    rcases hy with ⟨x, hx, rfl⟩
    obtain ⟨r, rfl⟩ := hf s
    rw [f.coe_toAddMonoidHom, ← f.image_hmul] at hzw
    rcases hzw with ⟨u, hu, rfl⟩
    exact ⟨u, I.hmul_subset_right hx r hu, rfl⟩

/-- Membership characterization for `Hyperideal.mapOfSurjective`. -/
@[grind =] lemma mem_mapOfSurjective_iff {f : HyperringGoodHom R S}
    (hf : Function.Surjective f) {I : Hyperideal R} {y : S} :
    y ∈ I.mapOfSurjective f hf ↔ ∃ x ∈ I, f x = y := Iff.rfl

/-- Surjective image of a proper hyperideal containing `ker f` is proper. -/
lemma IsProper.mapOfSurjective {f : HyperringGoodHom R S} (hf : Function.Surjective f)
    {I : Hyperideal R} (hI : I.IsProper) (hker : ∀ x : R, f x = 0 → x ∈ I) :
    (I.mapOfSurjective f hf).IsProper := by
  rw [isProper_iff_exists_not_mem] at hI ⊢
  rcases hI with ⟨z, hzI⟩
  refine ⟨f z, fun hzimg ↦ ?_⟩
  rcases (mem_mapOfSurjective_iff hf).mp hzimg with ⟨w, hwI, hfw⟩
  have hsub : z - w ∈ I := hker (z - w) (by simp [hfw])
  exact hzI (by simpa using I.add_mem hsub hwI)

/-- Preimage of a prime hyperideal along a surjective good homomorphism is prime. -/
theorem IsPrimeHyperideal.comap_of_surjective {f : HyperringGoodHom R S}
    (hf : Function.Surjective f) {P : Hyperideal S} (hP : P.IsPrimeHyperideal) :
    (P.comap f).IsPrimeHyperideal := by
  refine ⟨hP.isProper.comap_of_surjective hf, fun x y hxy ↦ ?_⟩
  have hsub : HyperMul.hmul (f x) (f y) ⊆ (P : Set S) := by
    rw [← f.image_hmul]
    rintro _ ⟨z, hz, rfl⟩
    exact hxy hz
  exact hP.mem_or_mem hsub

/-- Surjective image of a prime hyperideal containing `ker f` is prime. -/
theorem IsPrimeHyperideal.mapOfSurjective {f : HyperringGoodHom R S}
    (hf : Function.Surjective f) {P : Hyperideal R} (hP : P.IsPrimeHyperideal)
    (hker : ∀ x : R, f x = 0 → x ∈ P) :
    (P.mapOfSurjective f hf).IsPrimeHyperideal := by
  refine ⟨hP.isProper.mapOfSurjective hf hker, fun s₁ s₂ hs ↦ ?_⟩
  obtain ⟨x₁, rfl⟩ := hf s₁
  obtain ⟨x₂, rfl⟩ := hf s₂
  have hsub : HyperMul.hmul x₁ x₂ ⊆ (P : Set R) := by
    intro u hu
    have hfu : f u ∈ P.mapOfSurjective f hf := hs (f.image_hmul x₁ x₂ ▸ ⟨u, hu, rfl⟩)
    rcases (mem_mapOfSurjective_iff hf).mp hfu with ⟨w, hwP, hfw⟩
    have hkerw : u - w ∈ P := hker (u - w) (by simp [hfw])
    simpa using P.add_mem hkerw hwP
  exact (hP.mem_or_mem hsub).elim (fun hx ↦ Or.inl ⟨x₁, hx, rfl⟩)
    (fun hx ↦ Or.inr ⟨x₂, hx, rfl⟩)

/-- For a surjective good homomorphism `f : R → S`, `x ∈ (⊥ : Hyperideal R).primeRadical` implies
`f x ∈ (⊥ : Hyperideal S).primeRadical`. -/
theorem mem_primeRadical_bot_map_of_surjective {f : HyperringGoodHom R S}
    (hf : Function.Surjective f) {x : R}
    (hx : x ∈ (⊥ : Hyperideal R).primeRadical) :
    f x ∈ (⊥ : Hyperideal S).primeRadical := by
  rw [mem_primeRadical_iff] at hx ⊢
  intro P hP _
  exact hx (P.comap f) (hP.comap_of_surjective hf) bot_le

end Functoriality

section FunctorialityC
variable {R S : Type*} [AddCommGroup R] [MultiplicativeHyperring R] [AddCommGroup S]
    [MultiplicativeHyperring S]

/-- Preimage of a `C`-hyperideal along a good homomorphism is a `C`-hyperideal. -/
theorem IsCHyperideal.comap {f : HyperringGoodHom R S} {J : Hyperideal S} (hJ : J.IsCHyperideal) :
    (J.comap f).IsCHyperideal := by
  rintro r l ⟨z, hzA, hzC⟩ w hw
  have himg : f '' hmulList₁ r l = hmulList₁ (f r) (l.map f) := by
    rw [hmulList₁_eq_hopList r, f.image_hopList r (r :: l) (List.cons_ne_nil _ _),
      List.map_cons, ← hmulList₁_eq_hopList (f r)]
  have hsub : hmulList₁ (f r) (l.map f) ⊆ (J : Set S) := by
    apply hJ (f r) (l.map f)
    exact ⟨f z, himg ▸ ⟨z, hzA, rfl⟩, hzC⟩
  exact hsub (himg ▸ ⟨w, hw, rfl⟩)

/-- Surjective image of a `C`-hyperideal containing `ker f` is a `C`-hyperideal. -/
theorem IsCHyperideal.mapOfSurjective {f : HyperringGoodHom R S} (hf : Function.Surjective f)
    {I : Hyperideal R} (hI : I.IsCHyperideal) (hker : ∀ x : R, f x = 0 → x ∈ I) :
    (I.mapOfSurjective f hf).IsCHyperideal := by
  rintro s l ⟨z, hzA, x₀, hx₀I, hfx₀⟩ w hw
  obtain ⟨r, rfl⟩ := hf s
  choose l' hl' using fun y : S ↦ hf y
  have hl_map : ∀ m : List S, List.map (⇑f ∘ l') m = m := by
    intro m
    induction m with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons, Function.comp_apply, hl' a, ih]
  have himg : f '' hmulList₁ r (l.map l') = hmulList₁ (f r) l := by
    rw [hmulList₁_eq_hopList r, f.image_hopList r (r :: l.map l') (List.cons_ne_nil _ _),
      List.map_cons, List.map_map, ← hmulList₁_eq_hopList (f r), hl_map l]
  rw [← himg] at hzA hw
  rcases hzA with ⟨u, huA, rfl⟩
  rcases hw with ⟨v, hvA, rfl⟩
  have huI : u ∈ I := by
    rw [f.coe_toAddMonoidHom] at hfx₀
    have hsub : f (u - x₀) = 0 := by simp [hfx₀]
    have hmem := hker (u - x₀) hsub
    simpa using I.add_mem hmem hx₀I
  have hsubI : hmulList₁ r (l.map l') ⊆ (I : Set R) := hI r (l.map l') ⟨u, huA, huI⟩
  exact ⟨v, hsubI hvA, rfl⟩

end FunctorialityC
end Hyperideal

end PaperLib.Hyperring

end
