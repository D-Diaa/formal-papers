module

public import PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.Hyperideal
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.GroupTheory.QuotientGroup.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Int.Defs

/-!
# Quotient, Direct Product, and Hypermatrix Constructions

This module develops three canonical constructions on multiplicative hyperrings on top of
`PaperLib.Algebra.Hyperstructure.MultiplicativeHyperring.Hyperideal`:

1. **Quotient multiplicative hyperrings (`QuotHyperring`)**: the additive quotient `R / I` by a
   hyperideal `I` equipped with `of I a ∘ of I b = of I '' (a ∘ b)`, canonical good epimorphism
   `QuotHyperring.mkHom`, and preservation of `IsCHyperideal` and prime radicals.
2. **Direct products (`Prod`)**: the coordinatewise multiplicative hyperring `R₁ × R₂`, product
   hyperideals `Hyperideal.prodHyperideal`, and prime/`C`-hyperideal compatibility.
3. **Hypermatrices (`HyperringMatrix`)**: `n × n` matrices `HyperringMatrix n R` with entrywise
   sum-product hypermultiplication `C ∈ A ∘ B ↔ ∀ i j, C i j ∈ ∑ k, A i k ∘ B k j`, matrix units
   `HyperringMatrix.single`, hyperideal lifts `HyperringMatrix.ideal`, the `1 × 1` hyperring
   equivalence `HyperringMatrix.equivOne`, and a concrete `2 × 2` counterexample showing
   `HyperringMatrix (Fin 2)` fails associativity over genuinely multivalued scalar hyperrings
   (`ScaledMulHyper ℤ {5, 7}`).

## Main definitions

- `PaperLib.Hyperring.QuotHyperring`, `PaperLib.Hyperring.QuotHyperring.of`,
  `PaperLib.Hyperring.QuotHyperring.equivQuotient`, `PaperLib.Hyperring.QuotHyperring.mkHom`,
  `PaperLib.Hyperring.QuotHyperring.instMultiplicativeHyperring`,
  `PaperLib.Hyperring.QuotHyperring.instCommMultiplicativeHyperring`:
  quotient multiplicative hyperrings and the canonical good epimorphism.
- `PaperLib.Hyperring.Prod.instHyperMul`, `PaperLib.Hyperring.Prod.instMultiplicativeHyperring`,
  `PaperLib.Hyperring.Prod.instCommMultiplicativeHyperring`,
  `PaperLib.Hyperring.Hyperideal.prodHyperideal`: direct products of multiplicative hyperrings and
  hyperideals.
- `PaperLib.Hyperring.HyperringMatrix`, `PaperLib.Hyperring.HyperringMatrix.instHyperMul`,
  `PaperLib.Hyperring.HyperringMatrix.single`, `PaperLib.Hyperring.HyperringMatrix.ideal`,
  `PaperLib.Hyperring.HyperringMatrix.equivOne`: hypermatrix algebras, matrix units, and
  hyperideal lifts.

## Main results

- `PaperLib.Hyperring.QuotHyperring.isCHyperideal_bot`,
  `PaperLib.Hyperring.QuotHyperring.mem_primeRadical_bot_of_iff`: preservation of
  $\mathbf{C}$-hyperideals and prime radical correspondence in quotient hyperrings.
- `PaperLib.Hyperring.Hyperideal.IsPrimeHyperideal.prod_top`,
  `PaperLib.Hyperring.Hyperideal.IsPrimeHyperideal.top_prod`,
  `PaperLib.Hyperring.Hyperideal.IsCHyperideal.prod`: prime and $\mathbf{C}$-hyperideal
  compatibility under direct products.
- `PaperLib.Hyperring.HyperringMatrix.hmul_single_same`,
  `PaperLib.Hyperring.HyperringMatrix.hmul_single_of_ne`: multiplication rules for matrix units.
- `PaperLib.Hyperring.HyperringMatrix.exists_not_assoc_two`: $2 \times 2$ non-associativity
  separation for hypermatrices over `ScaledMulHyper ℤ {5, 7}`.

## References

- R. Rota, *Sugli iperanelli moltiplicativi*, Rend. Mat. (7) **2** (1982), no. 4, 711–724.
- T. Vougiouklis, *Hyperstructures and Their Representations*, Hadronic Press, 1994.
- P. Corsini and V. Leoreanu, *Applications of Hyperstructure Theory*, Springer, 2003,
  `doi:10.1007/978-1-4757-3714-1`.
- U. Dasgupta, *On prime and primary hyperideals of a multiplicative hyperring*,
  An. Ştiinţ. Univ. Al. I. Cuza Iaşi. Mat. (N.S.) **58** (2012), no. 1, 19–37,
  `doi:10.2478/v10157-011-0039-7`.
-/

public section

namespace PaperLib.Hyperring

open scoped Pointwise

/-! ### Section 1: Quotient Multiplicative Hyperrings -/

/-- Quotient multiplicative hyperring `R / I` of an additive group with hypermultiplication by a
hyperideal `I`. -/
@[ext] structure QuotHyperring {R : Type*} [AddCommGroup R] [HyperMul R] (I : Hyperideal R) where
  /-- Underlying element of the additive quotient group `R ⧸ I.toAddSubgroup`. -/
  toQuotient : R ⧸ I.toAddSubgroup

namespace QuotHyperring

section AddGroup
variable {R : Type*} [AddCommGroup R] [HyperMul R] {I : Hyperideal R}

/-- Canonical projection `R → QuotHyperring I`. -/
@[expose] def of (I : Hyperideal R) (x : R) : QuotHyperring I := ⟨QuotientAddGroup.mk x⟩

/-- Underlying bijection `R ⧸ I.toAddSubgroup ≃ QuotHyperring I`. -/
@[expose] def equivQuotient (I : Hyperideal R) : (R ⧸ I.toAddSubgroup) ≃ QuotHyperring I :=
  ⟨QuotHyperring.mk, QuotHyperring.toQuotient, fun _ ↦ rfl, fun _ ↦ rfl⟩

lemma equivQuotient_apply (q : R ⧸ I.toAddSubgroup) : equivQuotient I q = ⟨q⟩ := rfl

lemma equivQuotient_symm_apply (q : QuotHyperring I) : (equivQuotient I).symm q = q.toQuotient :=
  rfl

/-- Surjectivity of `QuotHyperring.of I`. -/
lemma of_surjective (I : Hyperideal R) : Function.Surjective (of I) := fun ⟨q⟩ ↦ by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective q
  exact ⟨r, rfl⟩

/-- Induction principle for `QuotHyperring I`. -/
@[elab_as_elim]
lemma induction_on {motive : QuotHyperring I → Prop} (q : QuotHyperring I)
    (h : ∀ x : R, motive (of I x)) : motive q := by
  rcases q with ⟨q⟩
  exact QuotientAddGroup.induction_on q h

instance instZero : Zero (QuotHyperring I) := ⟨⟨0⟩⟩

instance instAdd : Add (QuotHyperring I) := ⟨fun x y ↦ ⟨x.toQuotient + y.toQuotient⟩⟩

instance instNeg : Neg (QuotHyperring I) := ⟨fun x ↦ ⟨-x.toQuotient⟩⟩

instance instSub : Sub (QuotHyperring I) := ⟨fun x y ↦ ⟨x.toQuotient - y.toQuotient⟩⟩

instance instAddCommGroup : AddCommGroup (QuotHyperring I) where
  add_assoc a b c := QuotHyperring.ext (add_assoc a.toQuotient b.toQuotient c.toQuotient)
  zero_add a := QuotHyperring.ext (zero_add a.toQuotient)
  add_zero a := QuotHyperring.ext (add_zero a.toQuotient)
  nsmul n a := ⟨n • a.toQuotient⟩
  nsmul_zero a := QuotHyperring.ext (zero_nsmul a.toQuotient)
  nsmul_succ n a := QuotHyperring.ext (succ_nsmul a.toQuotient n)
  sub_eq_add_neg a b := QuotHyperring.ext (sub_eq_add_neg a.toQuotient b.toQuotient)
  zsmul n a := ⟨n • a.toQuotient⟩
  zsmul_zero' a := QuotHyperring.ext (zero_zsmul a.toQuotient)
  zsmul_succ' n a := QuotHyperring.ext (SubNegMonoid.zsmul_succ' n a.toQuotient)
  zsmul_neg' n a := QuotHyperring.ext (SubNegMonoid.zsmul_neg' n a.toQuotient)
  neg_add_cancel a := QuotHyperring.ext (neg_add_cancel a.toQuotient)
  add_comm a b := QuotHyperring.ext (add_comm a.toQuotient b.toQuotient)

@[simp, grind =] lemma of_zero : of I 0 = (0 : QuotHyperring I) := rfl

@[simp, grind =] lemma of_add (x y : R) : of I (x + y) = of I x + of I y := rfl

@[simp, grind =] lemma of_neg (x : R) : of I (-x) = -of I x := rfl

@[simp, grind =] lemma of_sub (x y : R) : of I (x - y) = of I x - of I y := rfl

/-- Equality of cosets `of I x = of I y` iff `x - y ∈ I`. -/
@[simp, grind =] lemma of_eq_iff {x y : R} : of I x = of I y ↔ x - y ∈ I := by
  rw [QuotHyperring.ext_iff]
  change QuotientAddGroup.mk x = QuotientAddGroup.mk y ↔ _
  rw [QuotientAddGroup.eq, ← Hyperideal.mem_toAddSubgroup]
  constructor
  · intro h; simpa [sub_eq_add_neg, add_comm] using I.neg_mem h
  · intro h; simpa [sub_eq_add_neg, add_comm] using I.neg_mem h

/-- `of I x = 0 ↔ x ∈ I`. -/
@[simp, grind =] lemma of_eq_zero_iff {x : R} : of I x = 0 ↔ x ∈ I := by
  rw [← of_zero, of_eq_iff, sub_zero]

end AddGroup

section Hyperring
variable {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R] {I : Hyperideal R}

/-- Quotient hypermultiplication `(a + I) ∘ (b + I) = {z + I | z ∈ a ∘ b}` on `QuotHyperring I`. -/
instance instHyperMul : HyperMul (QuotHyperring I) where
  hmul x y := Quotient.liftOn₂ x.toQuotient y.toQuotient (fun a b ↦ of I '' HyperMul.hmul a b)
    fun a₁ b₁ a₂ b₂ ha hb ↦ by
      have hsub : ∀ {x₁ x₂ y₁ y₂ : R},
          (QuotientAddGroup.leftRel I.toAddSubgroup) x₁ x₂ →
          (QuotientAddGroup.leftRel I.toAddSubgroup) y₁ y₂ →
          of I '' HyperMul.hmul x₁ y₁ ⊆ of I '' HyperMul.hmul x₂ y₂ := by
        intro x₁ x₂ y₁ y₂ hx hy
        rw [QuotientAddGroup.leftRel_apply] at hx hy
        have hi : x₁ - x₂ ∈ I := by simpa [sub_eq_add_neg, add_comm] using I.neg_mem hx
        have hj : y₁ - y₂ ∈ I := by simpa [sub_eq_add_neg, add_comm] using I.neg_mem hy
        rintro _ ⟨z, hz, rfl⟩
        have hz' : z ∈ HyperMul.hmul (x₂ + (x₁ - x₂)) (y₂ + (y₁ - y₂)) := by
          simpa [add_sub_cancel] using hz
        rcases MultiplicativeHyperring.add_hmul_subset (y₂ + (y₁ - y₂)) x₂ (x₁ - x₂) hz' with
          ⟨u₁, hu₁, u₂, hu₂, rfl⟩
        rcases MultiplicativeHyperring.hmul_add_subset x₂ y₂ (y₁ - y₂) hu₁ with
          ⟨v₁, hv₁, v₂, hv₂, rfl⟩
        refine ⟨v₁, hv₁, ?_⟩
        rw [of_eq_iff]
        change v₁ - (v₁ + v₂ + u₂) ∈ I
        rw [add_assoc, sub_add_eq_sub_sub, sub_self, zero_sub]
        exact I.neg_mem (I.add_mem (I.hmul_subset_left x₂ hj hv₂) (I.hmul_subset_right hi _ hu₂))
      exact Set.Subset.antisymm (hsub ha hb)
        (hsub ((QuotientAddGroup.leftRel I.toAddSubgroup).symm ha)
          ((QuotientAddGroup.leftRel I.toAddSubgroup).symm hb))

/-- Hypermultiplication of cosets equals the image of the elementwise hyperproduct. -/
@[simp, grind =] lemma hmul_of (a b : R) :
    HyperMul.hmul (of I a) (of I b) = of I '' HyperMul.hmul a b := rfl

/-- Canonical good epimorphism `R → QuotHyperring I`. -/
@[expose] def mkHom (I : Hyperideal R) : HyperringGoodHom R (QuotHyperring I) where
  toFun := of I
  map_zero' := rfl
  map_add' _ _ := rfl
  image_hmul' _ _ := rfl

@[simp, grind =] lemma coe_mkHom (I : Hyperideal R) : ⇑(mkHom I) = of I := rfl

/-- `mkHom I` is surjective. -/
lemma mkHom_surjective (I : Hyperideal R) : Function.Surjective (mkHom I) := of_surjective I

/-- `QuotHyperring I` is a multiplicative hyperring whenever `R` is. -/
instance instMultiplicativeHyperring : MultiplicativeHyperring (QuotHyperring I) where
  hmul_nonempty x y := by
    induction x using induction_on with | h a =>
    induction y using induction_on with | h b =>
    obtain ⟨z, hz⟩ := MultiplicativeHyperring.hmul_nonempty a b
    exact ⟨of I z, ⟨z, hz, rfl⟩⟩
  hmul_assoc x y z := by
    induction x using induction_on with | h a =>
    induction y using induction_on with | h b =>
    induction z using induction_on with | h c =>
    ext w
    simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, hmul_of, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, v, hv, rfl⟩
      have hv' : v ∈ hmulRight (HyperMul.hmul a b) c := mem_hmulRight_iff.mpr ⟨u, hu, hv⟩
      rw [hmulRight_def, MultiplicativeHyperring.hmul_assoc, ← hmulLeft_def] at hv'
      rcases mem_hmulLeft_iff.mp hv' with ⟨s, hs, hvs⟩
      exact ⟨of I s, ⟨s, hs, rfl⟩, v, hvs, rfl⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, v, hv, rfl⟩
      have hv' : v ∈ hmulLeft a (HyperMul.hmul b c) := mem_hmulLeft_iff.mpr ⟨s, hs, hv⟩
      rw [hmulLeft_def, ← MultiplicativeHyperring.hmul_assoc, ← hmulRight_def] at hv'
      rcases mem_hmulRight_iff.mp hv' with ⟨u, hu, hvu⟩
      exact ⟨of I u, ⟨u, hu, rfl⟩, v, hvu, rfl⟩
  hmul_add_subset x y z w hw := by
    induction x using induction_on with | h a =>
    induction y using induction_on with | h b =>
    induction z using induction_on with | h c =>
    rw [← of_add, hmul_of] at hw
    rcases hw with ⟨t, ht, rfl⟩
    rcases MultiplicativeHyperring.hmul_add_subset a b c ht with ⟨u, hu, v, hv, rfl⟩
    exact ⟨of I u, ⟨u, hu, rfl⟩, of I v, ⟨v, hv, rfl⟩, rfl⟩
  add_hmul_subset x y z w hw := by
    induction x using induction_on with | h a =>
    induction y using induction_on with | h b =>
    induction z using induction_on with | h c =>
    rw [← of_add, hmul_of] at hw
    rcases hw with ⟨t, ht, rfl⟩
    rcases MultiplicativeHyperring.add_hmul_subset a b c ht with ⟨u, hu, v, hv, rfl⟩
    exact ⟨of I u, ⟨u, hu, rfl⟩, of I v, ⟨v, hv, rfl⟩, rfl⟩
  hmul_neg x y := by
    induction x using induction_on with | h a =>
    induction y using induction_on with | h b =>
    ext w
    simp only [← of_neg, hmul_of, MultiplicativeHyperring.hmul_neg, Set.mem_image]
    exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨of I u, ⟨u, hu, rfl⟩, h ▸ of_neg u⟩,
      fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨-u, ⟨u, hu, rfl⟩, h ▸ (of_neg u).symm⟩⟩
  neg_hmul x y := by
    induction x using induction_on with | h a =>
    induction y using induction_on with | h b =>
    ext w
    simp only [← of_neg, hmul_of, MultiplicativeHyperring.neg_hmul, Set.mem_image]
    exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨of I u, ⟨u, hu, rfl⟩, h ▸ of_neg u⟩,
      fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨-u, ⟨u, hu, rfl⟩, h ▸ (of_neg u).symm⟩⟩

/-- `QuotHyperring I` inherits commutativity from `R`. -/
instance instCommMultiplicativeHyperring {S : Type*} [AddCommGroup S]
    [CommMultiplicativeHyperring S] {I : Hyperideal S} :
    CommMultiplicativeHyperring (QuotHyperring I) where
  hmul_comm x y := by
    induction x using induction_on with | h a =>
    induction y using induction_on with | h b =>
    rw [hmul_of, hmul_of, CommMultiplicativeHyperring.hmul_comm]

/-- `QuotHyperring I` inherits zero absorption from `R`. -/
instance instHyperringZeroAbsorb [HyperringZeroAbsorb R] :
    HyperringZeroAbsorb (QuotHyperring I) where
  zero_hmul x := by
    induction x using induction_on with | h a =>
    rw [← of_zero, hmul_of, HyperringZeroAbsorb.zero_hmul, Set.image_singleton, of_zero]
  hmul_zero x := by
    induction x using induction_on with | h a =>
    rw [← of_zero, hmul_of, HyperringZeroAbsorb.hmul_zero, Set.image_singleton, of_zero]

/-- Multiplicative identity `1 := of I 1` on `QuotHyperring I`. -/
instance instOne [One R] : One (QuotHyperring I) := ⟨of I 1⟩

@[simp, grind =] lemma of_one [One R] : of I 1 = (1 : QuotHyperring I) := rfl

/-- `QuotHyperring I` inherits weak multiplicative identity from `R`. -/
instance instIsHyperringIdentity [One R] [IsHyperringIdentity R] :
    IsHyperringIdentity (QuotHyperring I) where
  one_mem_hmul x := by
    induction x using induction_on with | h a =>
    exact ⟨a, IsHyperringIdentity.one_mem_hmul a, rfl⟩
  mem_hmul_one x := by
    induction x using induction_on with | h a =>
    exact ⟨a, IsHyperringIdentity.mem_hmul_one a, rfl⟩

/-- `QuotHyperring I` inherits scalar multiplicative identity from `R`. -/
instance instIsScalarHyperringIdentity [One R] [IsScalarHyperringIdentity R] :
    IsScalarHyperringIdentity (QuotHyperring I) where
  one_hmul x := by
    induction x using induction_on with | h a =>
    rw [← of_one, hmul_of, IsScalarHyperringIdentity.one_hmul, Set.image_singleton]
  hmul_one x := by
    induction x using induction_on with | h a =>
    rw [← of_one, hmul_of, IsScalarHyperringIdentity.hmul_one, Set.image_singleton]

/-- If `I` is a `C`-hyperideal of `R`, then `⊥` is a `C`-hyperideal of `QuotHyperring I`. -/
theorem isCHyperideal_bot (hI : I.IsCHyperideal) :
    (⊥ : Hyperideal (QuotHyperring I)).IsCHyperideal := by
  rintro x l ⟨z, hzA, hz0⟩ w hw
  obtain ⟨r, rfl⟩ := of_surjective I x
  choose l' hl' using fun y : QuotHyperring I ↦ of_surjective I y
  have hl_map : List.map (of I ∘ l') l = l := by
    clear hzA hz0 hw
    induction l with
    | nil => rfl
    | cons a as ih => simp [hl' a, ih]
  have himg : of I '' hmulList₁ r (l.map l') = hmulList₁ (of I r) l := by
    rw [hmulList₁_eq_hopList r]
    have hhop := (mkHom I).image_hopList r (r :: l.map l') (List.cons_ne_nil _ _)
    rw [coe_mkHom, List.map_cons, List.map_map] at hhop
    rw [hhop, ← hmulList₁_eq_hopList (of I r), hl_map]
  rw [← himg] at hzA hw
  rcases hzA with ⟨u, huA, rfl⟩
  rcases hw with ⟨v, hvA, rfl⟩
  have huI : u ∈ I := by
    have h0 : of I u = 0 := by
      rw [SetLike.mem_coe] at hz0
      exact Hyperideal.mem_sInf.mp hz0
        { toAddSubgroup := ⊥
          hmul_mem_left' := by
            rintro s _ rfl t htw
            rw [← of_zero] at htw
            obtain ⟨c, rfl⟩ := of_surjective I s
            rcases htw with ⟨d, hd, hcd⟩
            rw [← hcd]
            exact AddSubgroup.mem_bot.mpr (of_eq_zero_iff.mpr (I.hmul_subset_left c I.zero_mem hd))
          hmul_mem_right' := by
            rintro s _ rfl t htw
            rw [← of_zero] at htw
            obtain ⟨c, rfl⟩ := of_surjective I s
            rcases htw with ⟨d, hd, hcd⟩
            rw [← hcd]
            exact AddSubgroup.mem_bot.mpr
              (of_eq_zero_iff.mpr (I.hmul_subset_right I.zero_mem c hd)) } (Set.mem_univ _)
    exact of_eq_zero_iff.mp h0
  have hvI : v ∈ I := hI r (l.map l') ⟨u, huA, huI⟩ hvA
  have hv0 : of I v = 0 := of_eq_zero_iff.mpr hvI
  rw [hv0]
  exact (⊥ : Hyperideal (QuotHyperring I)).zero_mem

/-- If `I ≤ (⊥ : Hyperideal R).primeRadical`, then `of I x` lies in `r(0_{R/I})` iff
`x ∈ r(0_R)`. -/
theorem mem_primeRadical_bot_of_iff (hI : I ≤ (⊥ : Hyperideal R).primeRadical) {x : R} :
    of I x ∈ (⊥ : Hyperideal (QuotHyperring I)).primeRadical ↔
      x ∈ (⊥ : Hyperideal R).primeRadical := by
  constructor
  · intro hx
    rw [Hyperideal.mem_primeRadical_iff] at hx ⊢
    intro P hP _
    have hIP : I ≤ P := hI.trans fun _ hy ↦ Hyperideal.mem_primeRadical_iff.mp hy P hP bot_le
    have hker : ∀ a : R, mkHom I a = 0 → a ∈ P := fun a ha ↦ hIP (of_eq_zero_iff.mp ha)
    have hPm := hP.mapOfSurjective (mkHom_surjective I) hker
    have hximg : of I x ∈ P.mapOfSurjective (mkHom I) (mkHom_surjective I) := hx _ hPm bot_le
    rcases (Hyperideal.mem_mapOfSurjective_iff (mkHom_surjective I)).mp hximg with ⟨y, hyP, hyx⟩
    have hsub : x - y ∈ P := hIP (of_eq_iff.mp hyx.symm)
    simpa using P.add_mem hsub hyP
  · intro hx
    exact Hyperideal.mem_primeRadical_bot_map_of_surjective (mkHom_surjective I) hx

end Hyperring

end QuotHyperring

/-! ### Section 2: Direct Products of Multiplicative Hyperrings -/

section ProdHyperring

/-- Coordinatewise hypermultiplication on `R₁ × R₂`. -/
instance Prod.instHyperMul {R₁ R₂ : Type*} [HyperMul R₁] [HyperMul R₂] :
    HyperMul (R₁ × R₂) where
  hmul x y := HyperMul.hmul x.1 y.1 ×ˢ HyperMul.hmul x.2 y.2

@[simp, grind =] lemma Prod.mem_hmul_iff {R₁ R₂ : Type*} [HyperMul R₁] [HyperMul R₂]
    {x y z : R₁ × R₂} :
    z ∈ HyperMul.hmul x y ↔ z.1 ∈ HyperMul.hmul x.1 y.1 ∧ z.2 ∈ HyperMul.hmul x.2 y.2 :=
  Iff.rfl

/-- Direct product of two multiplicative hyperrings. -/
instance Prod.instMultiplicativeHyperring {R₁ R₂ : Type*} [AddCommGroup R₁] [MultiplicativeHyperring
    R₁]
    [AddCommGroup R₂] [MultiplicativeHyperring R₂] : MultiplicativeHyperring (R₁ × R₂) where
  hmul_nonempty x y := by
    obtain ⟨a, ha⟩ := MultiplicativeHyperring.hmul_nonempty x.1 y.1
    obtain ⟨b, hb⟩ := MultiplicativeHyperring.hmul_nonempty x.2 y.2
    exact ⟨(a, b), ha, hb⟩
  hmul_assoc a b c := by
    ext z
    simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, Prod.mem_hmul_iff]
    constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, hz1, hz2⟩
      have h1 : z.1 ∈ hmulRight (HyperMul.hmul a.1 b.1) c.1 := mem_hmulRight_iff.mpr ⟨u.1, hu1, hz1⟩
      have h2 : z.2 ∈ hmulRight (HyperMul.hmul a.2 b.2) c.2 := mem_hmulRight_iff.mpr ⟨u.2, hu2, hz2⟩
      rw [hmulRight_def, MultiplicativeHyperring.hmul_assoc, ← hmulLeft_def] at h1 h2
      rcases mem_hmulLeft_iff.mp h1 with ⟨v1, hv1, hzv1⟩
      rcases mem_hmulLeft_iff.mp h2 with ⟨v2, hv2, hzv2⟩
      exact ⟨(v1, v2), ⟨hv1, hv2⟩, hzv1, hzv2⟩
    · rintro ⟨v, ⟨hv1, hv2⟩, hz1, hz2⟩
      have h1 : z.1 ∈ hmulLeft a.1 (HyperMul.hmul b.1 c.1) := mem_hmulLeft_iff.mpr ⟨v.1, hv1, hz1⟩
      have h2 : z.2 ∈ hmulLeft a.2 (HyperMul.hmul b.2 c.2) := mem_hmulLeft_iff.mpr ⟨v.2, hv2, hz2⟩
      rw [hmulLeft_def, ← MultiplicativeHyperring.hmul_assoc, ← hmulRight_def] at h1 h2
      rcases mem_hmulRight_iff.mp h1 with ⟨u1, hu1, hzu1⟩
      rcases mem_hmulRight_iff.mp h2 with ⟨u2, hu2, hzu2⟩
      exact ⟨(u1, u2), ⟨hu1, hu2⟩, hzu1, hzu2⟩
  hmul_add_subset a b c z hz := by
    rcases MultiplicativeHyperring.hmul_add_subset a.1 b.1 c.1 hz.1 with ⟨u1, hu1, v1, hv1, h1⟩
    rcases MultiplicativeHyperring.hmul_add_subset a.2 b.2 c.2 hz.2 with ⟨u2, hu2, v2, hv2, h2⟩
    exact ⟨(u1, u2), ⟨hu1, hu2⟩, (v1, v2), ⟨hv1, hv2⟩, Prod.ext h1 h2⟩
  add_hmul_subset a b c z hz := by
    rcases MultiplicativeHyperring.add_hmul_subset a.1 b.1 c.1 hz.1 with ⟨u1, hu1, v1, hv1, h1⟩
    rcases MultiplicativeHyperring.add_hmul_subset a.2 b.2 c.2 hz.2 with ⟨u2, hu2, v2, hv2, h2⟩
    exact ⟨(u1, u2), ⟨hu1, hu2⟩, (v1, v2), ⟨hv1, hv2⟩, Prod.ext h1 h2⟩
  hmul_neg a b := by
    ext z
    simp only [Prod.mem_hmul_iff, Prod.fst_neg, Prod.snd_neg, MultiplicativeHyperring.hmul_neg,
      Set.mem_image, Prod.exists]
    constructor
    · rintro ⟨⟨w1, hw1, h1⟩, ⟨w2, hw2, h2⟩⟩
      exact ⟨w1, w2, ⟨hw1, hw2⟩, Prod.ext h1 h2⟩
    · rintro ⟨w1, w2, ⟨hw1, hw2⟩, h⟩
      exact ⟨⟨w1, hw1, congrArg Prod.fst h⟩, ⟨w2, hw2, congrArg Prod.snd h⟩⟩
  neg_hmul a b := by
    ext z
    simp only [Prod.mem_hmul_iff, Prod.fst_neg, Prod.snd_neg, MultiplicativeHyperring.neg_hmul,
      Set.mem_image, Prod.exists]
    constructor
    · rintro ⟨⟨w1, hw1, h1⟩, ⟨w2, hw2, h2⟩⟩
      exact ⟨w1, w2, ⟨hw1, hw2⟩, Prod.ext h1 h2⟩
    · rintro ⟨w1, w2, ⟨hw1, hw2⟩, h⟩
      exact ⟨⟨w1, hw1, congrArg Prod.fst h⟩, ⟨w2, hw2, congrArg Prod.snd h⟩⟩

/-- Direct product of commutative multiplicative hyperrings is commutative. -/
instance Prod.instCommMultiplicativeHyperring {R₁ R₂ : Type*} [AddCommGroup R₁]
    [CommMultiplicativeHyperring R₁]
    [AddCommGroup R₂] [CommMultiplicativeHyperring R₂] : CommMultiplicativeHyperring (R₁ × R₂) where
  hmul_comm a b := by
    ext z; simp [CommMultiplicativeHyperring.hmul_comm]

/-- Direct product inherits `HyperringZeroAbsorb`. -/
instance Prod.instHyperringZeroAbsorb {R₁ R₂ : Type*} [HyperMul R₁] [Zero R₁]
    [HyperringZeroAbsorb R₁] [HyperMul R₂] [Zero R₂] [HyperringZeroAbsorb R₂] :
    HyperringZeroAbsorb (R₁ × R₂) where
  zero_hmul a := by
    ext z; simp [HyperringZeroAbsorb.zero_hmul, Prod.ext_iff]
  hmul_zero a := by
    ext z; simp [HyperringZeroAbsorb.hmul_zero, Prod.ext_iff]

/-- Direct product inherits weak multiplicative identity. -/
instance Prod.instIsHyperringIdentity {R₁ R₂ : Type*} [HyperMul R₁] [One R₁]
    [IsHyperringIdentity R₁] [HyperMul R₂] [One R₂] [IsHyperringIdentity R₂] :
    IsHyperringIdentity (R₁ × R₂) where
  one_mem_hmul a := ⟨IsHyperringIdentity.one_mem_hmul a.1, IsHyperringIdentity.one_mem_hmul a.2⟩
  mem_hmul_one a := ⟨IsHyperringIdentity.mem_hmul_one a.1, IsHyperringIdentity.mem_hmul_one a.2⟩

/-- Direct product inherits scalar multiplicative identity. -/
instance Prod.instIsScalarHyperringIdentity {R₁ R₂ : Type*} [HyperMul R₁] [One R₁]
    [IsScalarHyperringIdentity R₁] [HyperMul R₂] [One R₂] [IsScalarHyperringIdentity R₂] :
    IsScalarHyperringIdentity (R₁ × R₂) where
  one_hmul a := by ext z; simp [Prod.ext_iff]
  hmul_one a := by ext z; simp [Prod.ext_iff]

namespace Hyperideal

/-- Product hyperideal `I₁ × I₂` in `R₁ × R₂`. -/
@[expose] def prodHyperideal {R₁ R₂ : Type*} [AddCommGroup R₁] [HyperMul R₁] [AddCommGroup R₂]
    [HyperMul R₂]
    (I₁ : Hyperideal R₁) (I₂ : Hyperideal R₂) : Hyperideal (R₁ × R₂) where
  toAddSubgroup := I₁.toAddSubgroup.prod I₂.toAddSubgroup
  hmul_mem_left' := fun {r _} hx _ hzw ↦
    ⟨I₁.hmul_subset_left r.1 hx.1 hzw.1, I₂.hmul_subset_left r.2 hx.2 hzw.2⟩
  hmul_mem_right' := fun {r _} hx _ hzw ↦
    ⟨I₁.hmul_subset_right hx.1 r.1 hzw.1, I₂.hmul_subset_right hx.2 r.2 hzw.2⟩

@[simp, grind =] lemma mem_prod {R₁ R₂ : Type*} [AddCommGroup R₁] [HyperMul R₁]
    [AddCommGroup R₂] [HyperMul R₂] {I₁ : Hyperideal R₁} {I₂ : Hyperideal R₂} {x : R₁ × R₂} :
    x ∈ I₁.prodHyperideal I₂ ↔ x.1 ∈ I₁ ∧ x.2 ∈ I₂ := Iff.rfl

/-- `I₁.prodHyperideal I₂` is proper iff `I₁` or `I₂` is proper. -/
lemma isProper_prod_iff {R₁ R₂ : Type*} [AddCommGroup R₁] [HyperMul R₁]
    [AddCommGroup R₂] [HyperMul R₂] {I₁ : Hyperideal R₁} {I₂ : Hyperideal R₂} :
    (I₁.prodHyperideal I₂).IsProper ↔ I₁.IsProper ∨ I₂.IsProper := by
  simp only [isProper_iff_exists_not_mem, mem_prod, not_and_or, Prod.exists]
  exact ⟨fun ⟨a, b, h⟩ ↦ h.elim (fun ha ↦ Or.inl ⟨a, ha⟩) (fun hb ↦ Or.inr ⟨b, hb⟩),
    fun h ↦ h.elim (fun ⟨a, ha⟩ ↦ ⟨a, 0, Or.inl ha⟩) (fun ⟨b, hb⟩ ↦ ⟨0, b, Or.inr hb⟩)⟩

/-- `P₁.prodHyperideal ⊤` is a prime hyperideal of `R₁ × R₂` when `P₁` is prime in `R₁`. -/
lemma IsPrimeHyperideal.prod_top {R₁ R₂ : Type*} [AddCommGroup R₁] [HyperMul R₁]
    [AddCommGroup R₂] [MultiplicativeHyperring R₂] {P₁ : Hyperideal R₁} (hP₁ : P₁.IsPrimeHyperideal)
    :
    (P₁.prodHyperideal (⊤ : Hyperideal R₂)).IsPrimeHyperideal := by
  refine ⟨isProper_prod_iff.mpr (Or.inl hP₁.isProper), fun x y hxy ↦ ?_⟩
  have hsub : HyperMul.hmul x.1 y.1 ⊆ (P₁ : Set R₁) := by
    intro z hz
    obtain ⟨w, hw⟩ := MultiplicativeHyperring.hmul_nonempty x.2 y.2
    exact (hxy (show (z, w) ∈ HyperMul.hmul x y from ⟨hz, hw⟩)).1
  exact (hP₁.mem_or_mem hsub).elim (fun h ↦ Or.inl ⟨h, Set.mem_univ _⟩)
    (fun h ↦ Or.inr ⟨h, Set.mem_univ _⟩)

/-- `⊤.prodHyperideal P₂` is a prime hyperideal of `R₁ × R₂` when `P₂` is prime in `R₂`. -/
lemma IsPrimeHyperideal.top_prod {R₁ R₂ : Type*} [AddCommGroup R₁] [MultiplicativeHyperring R₁]
    [AddCommGroup R₂] [HyperMul R₂] {P₂ : Hyperideal R₂} (hP₂ : P₂.IsPrimeHyperideal) :
    ((⊤ : Hyperideal R₁).prodHyperideal P₂).IsPrimeHyperideal := by
  refine ⟨isProper_prod_iff.mpr (Or.inr hP₂.isProper), fun x y hxy ↦ ?_⟩
  have hsub : HyperMul.hmul x.2 y.2 ⊆ (P₂ : Set R₂) := by
    intro w hw
    obtain ⟨z, hz⟩ := MultiplicativeHyperring.hmul_nonempty x.1 y.1
    exact (hxy (show (z, w) ∈ HyperMul.hmul x y from ⟨hz, hw⟩)).2
  exact (hP₂.mem_or_mem hsub).elim (fun h ↦ Or.inl ⟨Set.mem_univ _, h⟩)
    (fun h ↦ Or.inr ⟨Set.mem_univ _, h⟩)

private lemma mem_hmulList₁_prod {R₁ R₂ : Type*} [HyperMul R₁] [HyperMul R₂]
    (r : R₁ × R₂) (l : List (R₁ × R₂)) (z : R₁ × R₂) :
    z ∈ hmulList₁ r l ↔ z.1 ∈ hmulList₁ r.1 (l.map Prod.fst) ∧
      z.2 ∈ hmulList₁ r.2 (l.map Prod.snd) := by
  induction l generalizing r z with
  | nil => simp [Prod.ext_iff]
  | cons x xs ih =>
    simp only [hmulList₁_cons, List.map_cons, mem_hmulLeft_iff, Prod.exists, Prod.mem_hmul_iff]
    constructor
    · rintro ⟨a, b, hab, hza, hzb⟩
      rcases (ih x (a, b)).mp hab with ⟨ha, hb⟩
      exact ⟨⟨a, ha, hza⟩, ⟨b, hb, hzb⟩⟩
    · rintro ⟨⟨a, ha, hza⟩, ⟨b, hb, hzb⟩⟩
      exact ⟨a, b, (ih x (a, b)).mpr ⟨ha, hb⟩, hza, hzb⟩

/-- Direct product of two `C`-hyperideals is a `C`-hyperideal. -/
theorem IsCHyperideal.prod {R₁ R₂ : Type*} [AddCommGroup R₁] [MultiplicativeHyperring R₁]
    [AddCommGroup R₂] [MultiplicativeHyperring R₂] {I₁ : Hyperideal R₁} {I₂ : Hyperideal R₂}
    (h1 : I₁.IsCHyperideal) (h2 : I₂.IsCHyperideal) : (I₁.prodHyperideal I₂).IsCHyperideal := by
  rintro r l ⟨z, hzA, hzP⟩ w hw
  rcases (mem_hmulList₁_prod r l z).mp hzA with ⟨hz1, hz2⟩
  rcases (mem_hmulList₁_prod r l w).mp hw with ⟨hw1, hw2⟩
  exact ⟨h1 r.1 (l.map Prod.fst) ⟨z.1, hz1, hzP.1⟩ hw1,
    h2 r.2 (l.map Prod.snd) ⟨z.2, hz2, hzP.2⟩ hw2⟩

end Hyperideal

end ProdHyperring

/-! ### Section 3: Hypermatrices `M_n(R)` and Non-Associativity Separation -/

/-- `n × n` hypermatrices over `R`, wrapping `Matrix n n R`. -/
@[ext] structure HyperringMatrix (n : Type*) (R : Type*) where
  /-- Underlying `n × n` matrix. -/
  val : Matrix n n R

namespace HyperringMatrix

section AddGroup
variable {n R : Type*} [AddCommGroup R]

instance instZero : Zero (HyperringMatrix n R) := ⟨⟨0⟩⟩

instance instAdd : Add (HyperringMatrix n R) := ⟨fun A B ↦ ⟨A.val + B.val⟩⟩

instance instNeg : Neg (HyperringMatrix n R) := ⟨fun A ↦ ⟨-A.val⟩⟩

instance instSub : Sub (HyperringMatrix n R) := ⟨fun A B ↦ ⟨A.val - B.val⟩⟩

@[simp, grind =] lemma val_zero : (0 : HyperringMatrix n R).val = 0 := rfl

@[simp, grind =] lemma val_add (A B : HyperringMatrix n R) : (A + B).val = A.val + B.val := rfl

@[simp, grind =] lemma val_neg (A : HyperringMatrix n R) : (-A).val = -A.val := rfl

@[simp, grind =] lemma val_sub (A B : HyperringMatrix n R) : (A - B).val = A.val - B.val := rfl

/-- Additive abelian group structure on `HyperringMatrix n R`. -/
instance instAddCommGroup : AddCommGroup (HyperringMatrix n R) where
  add_assoc A B C := HyperringMatrix.ext (add_assoc A.val B.val C.val)
  zero_add A := HyperringMatrix.ext (zero_add A.val)
  add_zero A := HyperringMatrix.ext (add_zero A.val)
  nsmul k A := ⟨k • A.val⟩
  nsmul_zero A := HyperringMatrix.ext (zero_nsmul A.val)
  nsmul_succ k A := HyperringMatrix.ext (succ_nsmul A.val k)
  sub_eq_add_neg A B := HyperringMatrix.ext (sub_eq_add_neg A.val B.val)
  zsmul k A := ⟨k • A.val⟩
  zsmul_zero' A := HyperringMatrix.ext (zero_zsmul A.val)
  zsmul_succ' k A := HyperringMatrix.ext (SubNegMonoid.zsmul_succ' k A.val)
  zsmul_neg' k A := HyperringMatrix.ext (SubNegMonoid.zsmul_neg' k A.val)
  neg_add_cancel A := HyperringMatrix.ext (neg_add_cancel A.val)
  add_comm A B := HyperringMatrix.ext (add_comm A.val B.val)

end AddGroup

section HyperMulMatrix

private lemma mem_finset_sum_set {ι R : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → Set R) (z : R) :
    z ∈ ∑ i ∈ s, f i ↔ ∃ g : ι → R, (∀ i ∈ s, g i ∈ f i) ∧ ∑ i ∈ s, g i = z := by
  classical
  induction s using Finset.induction generalizing z with
  | empty =>
    simp only [Finset.sum_empty, Finset.notMem_empty, false_implies, implies_true, true_and]
    exact ⟨fun hz ↦ ⟨fun _ ↦ 0, hz.symm⟩, fun ⟨_, hz⟩ ↦ hz.symm⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      rcases (ih v).mp hv with ⟨g, hg, hsum⟩
      refine ⟨fun i ↦ if i = a then u else g i, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | his
        · simp [hu]
        · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
          simp [hne, hg i his]
      · rw [Finset.sum_insert ha]
        simp only [ite_true]
        have hcong : ∑ i ∈ s, (if i = a then u else g i) = ∑ i ∈ s, g i :=
          Finset.sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hi) ha
        rw [hcong, hsum]
    · rintro ⟨g, hg, rfl⟩
      rw [Finset.sum_insert ha]
      exact ⟨g a, hg a (Finset.mem_insert_self a s), ∑ i ∈ s, g i,
        (ih _).mpr ⟨g, fun i hi ↦ hg i (Finset.mem_insert_of_mem hi), rfl⟩, rfl⟩

private lemma finset_sum_set_nonempty {ι R : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → Set R) (hf : ∀ i ∈ s, (f i).Nonempty) : (∑ i ∈ s, f i).Nonempty := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨u, hu⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨v, hv⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact ⟨u + v, Set.add_mem_add hu hv⟩

private lemma finset_sum_set_mono {ι R : Type*} [AddCommMonoid R] (s : Finset ι)
    {f g : ι → Set R} (h : ∀ i ∈ s, f i ⊆ g i) : ∑ i ∈ s, f i ⊆ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => exact Set.Subset.rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Set.add_subset_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma finset_sum_image_neg {ι R : Type*} [AddCommGroup R] (s : Finset ι)
    (f : ι → Set R) : (∑ i ∈ s, Neg.neg '' f i) = -(∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
    ext z
    simp only [Set.mem_neg, Set.mem_add, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, v, hv, huv⟩
      refine ⟨u, hu, -v, hv, ?_⟩
      rw [← huv, neg_add_rev, add_comm, neg_neg]
    · rintro ⟨u, hu, v, hv, huv⟩
      refine ⟨-u, ⟨u, hu, rfl⟩, -v, by simpa using hv, ?_⟩
      have h1 : u + v = -z := huv
      calc
        -u + -v = -(u + v) := by rw [neg_add_rev, add_comm]
        _ = -(-z) := by rw [h1]
        _ = z := neg_neg z

/-- HyperringMatrix hypermultiplication `C ∈ A ∘ B ↔ ∀ i j, C i j ∈ ∑ k, A i k ∘ B k j`. -/
instance instHyperMul {n R : Type*} [Fintype n] [AddCommMonoid R] [HyperMul R] :
    HyperMul (HyperringMatrix n R) where
  hmul A B :=
    {C : HyperringMatrix n R |
      ∀ i j : n, C.val i j ∈ ∑ k : n, HyperMul.hmul (A.val i k) (B.val k j)}

@[grind =] lemma mem_hmul_iff {n R : Type*} [Fintype n] [AddCommMonoid R] [HyperMul R]
    {A B C : HyperringMatrix n R} :
    C ∈ HyperMul.hmul A B ↔
      ∀ i j : n, C.val i j ∈ ∑ k : n, HyperMul.hmul (A.val i k) (B.val k j) := Iff.rfl

/-- Identity matrix `1` on `HyperringMatrix n R`. -/
instance instOne {n R : Type*} [DecidableEq n] [Zero R] [One R] : One (HyperringMatrix n R) := ⟨⟨1⟩⟩

@[simp, grind =] lemma val_one {n R : Type*} [DecidableEq n] [Zero R] [One R] :
    (1 : HyperringMatrix n R).val = (1 : Matrix n n R) := rfl

/-- Matrix unit `E_{ij}(a)` in `HyperringMatrix n R`. -/
@[expose] def single {n R : Type*} [DecidableEq n] [Zero R] (i j : n) (a : R) :
    HyperringMatrix n R :=
  ⟨Matrix.single i j a⟩

@[simp, grind =] lemma val_single {n R : Type*} [DecidableEq n] [Zero R] (i j : n) (a : R) :
    (single i j a).val = Matrix.single i j a := rfl

section MulHyper
variable {n R : Type*} [Fintype n] [AddCommGroup R] [MultiplicativeHyperring R]

/-- Every hypermatrix product `A ∘ B` is nonempty. -/
lemma hmul_nonempty (A B : HyperringMatrix n R) : (HyperMul.hmul A B).Nonempty := by
  have hne : ∀ i j : n, (∑ k : n, HyperMul.hmul (A.val i k) (B.val k j)).Nonempty :=
    fun i j ↦ finset_sum_set_nonempty Finset.univ _
      fun k _ ↦ MultiplicativeHyperring.hmul_nonempty _ _
  choose C hC using hne
  exact ⟨⟨Matrix.of C⟩, hC⟩

/-- Left sub-distributivity `A ∘ (B + C) ⊆ A ∘ B + A ∘ C` for hypermatrices. -/
lemma hmul_add_subset (A B C : HyperringMatrix n R) :
    HyperMul.hmul A (B + C) ⊆ HyperMul.hmul A B + HyperMul.hmul A C := by
  intro D hD
  have hsplit : ∀ i j : n, ∃ u v : R,
      u ∈ (∑ k : n, HyperMul.hmul (A.val i k) (B.val k j)) ∧
      v ∈ (∑ k : n, HyperMul.hmul (A.val i k) (C.val k j)) ∧
      u + v = D.val i j := by
    intro i j
    have hmem : D.val i j ∈ ∑ k : n, HyperMul.hmul (A.val i k) (B.val k j + C.val k j) := hD i j
    have hsub : (∑ k : n, HyperMul.hmul (A.val i k) (B.val k j + C.val k j)) ⊆
        (∑ k : n, HyperMul.hmul (A.val i k) (B.val k j)) +
          (∑ k : n, HyperMul.hmul (A.val i k) (C.val k j)) := by
      rw [← Finset.sum_add_distrib]
      exact finset_sum_set_mono Finset.univ fun k _ ↦ MultiplicativeHyperring.hmul_add_subset' _ _ _
    rcases Set.mem_add.mp (hsub hmem) with ⟨u, hu, v, hv, huv⟩
    exact ⟨u, v, hu, hv, huv⟩
  choose u v hu hv huv using fun i j ↦ hsplit i j
  refine ⟨⟨Matrix.of u⟩, fun i j ↦ hu i j, ⟨Matrix.of v⟩, fun i j ↦ hv i j, ?_⟩
  ext i j
  exact huv i j

/-- Right sub-distributivity `(B + C) ∘ A ⊆ B ∘ A + C ∘ A` for hypermatrices. -/
lemma add_hmul_subset (A B C : HyperringMatrix n R) :
    HyperMul.hmul (B + C) A ⊆ HyperMul.hmul B A + HyperMul.hmul C A := by
  intro D hD
  have hsplit : ∀ i j : n, ∃ u v : R,
      u ∈ (∑ k : n, HyperMul.hmul (B.val i k) (A.val k j)) ∧
      v ∈ (∑ k : n, HyperMul.hmul (C.val i k) (A.val k j)) ∧
      u + v = D.val i j := by
    intro i j
    have hmem : D.val i j ∈ ∑ k : n, HyperMul.hmul (B.val i k + C.val i k) (A.val k j) := hD i j
    have hsub : (∑ k : n, HyperMul.hmul (B.val i k + C.val i k) (A.val k j)) ⊆
        (∑ k : n, HyperMul.hmul (B.val i k) (A.val k j)) +
          (∑ k : n, HyperMul.hmul (C.val i k) (A.val k j)) := by
      rw [← Finset.sum_add_distrib]
      exact finset_sum_set_mono Finset.univ fun k _ ↦ MultiplicativeHyperring.add_hmul_subset' _ _ _
    rcases Set.mem_add.mp (hsub hmem) with ⟨u, hu, v, hv, huv⟩
    exact ⟨u, v, hu, hv, huv⟩
  choose u v hu hv huv using fun i j ↦ hsplit i j
  refine ⟨⟨Matrix.of u⟩, fun i j ↦ hu i j, ⟨Matrix.of v⟩, fun i j ↦ hv i j, ?_⟩
  ext i j
  exact huv i j

/-- Right negation compatibility `A ∘ (-B) = -(A ∘ B)` for hypermatrices. -/
lemma hmul_neg (A B : HyperringMatrix n R) :
    HyperMul.hmul A (-B) = Neg.neg '' HyperMul.hmul A B := by
  ext C
  simp only [mem_hmul_iff, val_neg, Matrix.neg_apply, MultiplicativeHyperring.hmul_neg,
    Set.mem_image]
  constructor
  · intro hC
    refine ⟨-C, fun i j ↦ ?_, neg_neg C⟩
    have h := hC i j
    rw [finset_sum_image_neg] at h
    exact h
  · rintro ⟨D, hD, rfl⟩ i j
    rw [finset_sum_image_neg]
    exact Set.neg_mem_neg.mpr (hD i j)

/-- Left negation compatibility `(-A) ∘ B = -(A ∘ B)` for hypermatrices. -/
lemma neg_hmul (A B : HyperringMatrix n R) :
    HyperMul.hmul (-A) B = Neg.neg '' HyperMul.hmul A B := by
  ext C
  simp only [mem_hmul_iff, val_neg, Matrix.neg_apply, MultiplicativeHyperring.neg_hmul,
    Set.mem_image]
  constructor
  · intro hC
    refine ⟨-C, fun i j ↦ ?_, neg_neg C⟩
    have h := hC i j
    rw [finset_sum_image_neg] at h
    exact h
  · rintro ⟨D, hD, rfl⟩ i j
    rw [finset_sum_image_neg]
    exact Set.neg_mem_neg.mpr (hD i j)

/-- Zero absorption on `HyperringMatrix n R` when `HyperringZeroAbsorb R` holds. -/
instance instHyperringZeroAbsorb [HyperringZeroAbsorb R] :
    HyperringZeroAbsorb (HyperringMatrix n R) where
  zero_hmul A := by
    ext C
    simp only [mem_hmul_iff, val_zero, Matrix.zero_apply, HyperringZeroAbsorb.zero_hmul,
      Set.mem_singleton_iff]
    have hsum0 : (∑ _k : n, ({0} : Set R)) = {0} := by
      simp_rw [Set.singleton_zero]; rw [Finset.sum_const_zero, ← Set.singleton_zero]
    constructor
    · intro hC
      apply HyperringMatrix.ext
      apply Matrix.ext
      intro i j
      have h := hC i j
      rwa [hsum0, Set.mem_singleton_iff] at h
    · rintro rfl i j
      rw [hsum0]
      rfl
  hmul_zero A := by
    ext C
    simp only [mem_hmul_iff, val_zero, Matrix.zero_apply, HyperringZeroAbsorb.hmul_zero,
      Set.mem_singleton_iff]
    have hsum0 : (∑ _k : n, ({0} : Set R)) = {0} := by
      simp_rw [Set.singleton_zero]; rw [Finset.sum_const_zero, ← Set.singleton_zero]
    constructor
    · intro hC
      apply HyperringMatrix.ext
      apply Matrix.ext
      intro i j
      have h := hC i j
      rwa [hsum0, Set.mem_singleton_iff] at h
    · rintro rfl i j
      rw [hsum0]
      rfl

/-- Weak identity `1` on `HyperringMatrix n R`. -/
instance instIsHyperringIdentity [DecidableEq n] [HyperringZeroAbsorb R] [One R]
    [IsHyperringIdentity R] : IsHyperringIdentity (HyperringMatrix n R) where
  one_mem_hmul A i j := by
    have hsing : ∀ k : n, k ≠ i →
        HyperMul.hmul ((1 : Matrix n n R) i k) (A.val k j) = (0 : Set R) := fun k hki ↦ by
      rw [Matrix.one_apply_ne (Ne.symm hki), HyperringZeroAbsorb.zero_hmul, Set.singleton_zero]
    change A.val i j ∈ ∑ k : n, HyperMul.hmul ((1 : Matrix n n R) i k) (A.val k j)
    rw [Finset.sum_eq_single i (fun k _ hki ↦ hsing k hki) (fun h ↦ absurd (Finset.mem_univ i) h),
      Matrix.one_apply_eq]
    exact IsHyperringIdentity.one_mem_hmul (A.val i j)
  mem_hmul_one A i j := by
    have hsing : ∀ k : n, k ≠ j →
        HyperMul.hmul (A.val i k) ((1 : Matrix n n R) k j) = (0 : Set R) := fun k hkj ↦ by
      rw [Matrix.one_apply_ne hkj, HyperringZeroAbsorb.hmul_zero, Set.singleton_zero]
    change A.val i j ∈ ∑ k : n, HyperMul.hmul (A.val i k) ((1 : Matrix n n R) k j)
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ hsing k hkj) (fun h ↦ absurd (Finset.mem_univ j) h),
      Matrix.one_apply_eq]
    exact IsHyperringIdentity.mem_hmul_one (A.val i j)

/-- Scalar identity `1` on `HyperringMatrix n R`. -/
instance instIsScalarHyperringIdentity [DecidableEq n] [One R] [IsScalarHyperringIdentity R] :
    IsScalarHyperringIdentity (HyperringMatrix n R) where
  one_hmul A := by
    ext C
    simp only [mem_hmul_iff, val_one, Set.mem_singleton_iff]
    constructor
    · intro hC
      ext i j
      have h := hC i j
      have hsing : ∀ k : n, k ≠ i →
          HyperMul.hmul ((1 : Matrix n n R) i k) (A.val k j) = (0 : Set R) := fun k hki ↦ by
        rw [Matrix.one_apply_ne (Ne.symm hki), HyperringZeroAbsorb.zero_hmul, Set.singleton_zero]
      rw [Finset.sum_eq_single i (fun k _ hki ↦ hsing k hki)
        (fun h' ↦ absurd (Finset.mem_univ i) h'), Matrix.one_apply_eq,
        IsScalarHyperringIdentity.one_hmul, Set.mem_singleton_iff] at h
      exact h
    · intro hC i j
      rw [hC]
      have hsing : ∀ k : n, k ≠ i →
          HyperMul.hmul ((1 : Matrix n n R) i k) (A.val k j) = (0 : Set R) := fun k hki ↦ by
        rw [Matrix.one_apply_ne (Ne.symm hki), HyperringZeroAbsorb.zero_hmul, Set.singleton_zero]
      rw [Finset.sum_eq_single i (fun k _ hki ↦ hsing k hki)
        (fun h' ↦ absurd (Finset.mem_univ i) h'), Matrix.one_apply_eq,
        IsScalarHyperringIdentity.one_hmul]
      rfl
  hmul_one A := by
    ext C
    simp only [mem_hmul_iff, val_one, Set.mem_singleton_iff]
    constructor
    · intro hC
      ext i j
      have h := hC i j
      have hsing : ∀ k : n, k ≠ j →
          HyperMul.hmul (A.val i k) ((1 : Matrix n n R) k j) = (0 : Set R) := fun k hkj ↦ by
        rw [Matrix.one_apply_ne hkj, HyperringZeroAbsorb.hmul_zero, Set.singleton_zero]
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ hsing k hkj)
        (fun h' ↦ absurd (Finset.mem_univ j) h'), Matrix.one_apply_eq,
        IsScalarHyperringIdentity.hmul_one, Set.mem_singleton_iff] at h
      exact h
    · intro hC i j
      rw [hC]
      have hsing : ∀ k : n, k ≠ j →
          HyperMul.hmul (A.val i k) ((1 : Matrix n n R) k j) = (0 : Set R) := fun k hkj ↦ by
        rw [Matrix.one_apply_ne hkj, HyperringZeroAbsorb.hmul_zero, Set.singleton_zero]
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ hsing k hkj)
        (fun h' ↦ absurd (Finset.mem_univ j) h'), Matrix.one_apply_eq,
        IsScalarHyperringIdentity.hmul_one]
      rfl

/-- Product of compatible matrix units `E_{ik}(a) ∘ E_{kj}(b) = E_{ij} '' (a ∘ b)`. -/
theorem hmul_single_same [DecidableEq n] [HyperringZeroAbsorb R] (i k j : n) (a b : R) :
    HyperMul.hmul (single i k a) (single k j b) = single i j '' HyperMul.hmul a b := by
  ext C
  simp only [mem_hmul_iff, val_single, Set.mem_image]
  constructor
  · intro hC
    have hij := hC i j
    have hsing : ∀ l : n, l ≠ k →
        HyperMul.hmul (Matrix.single i k a i l) (Matrix.single k j b l j) = (0 : Set R) :=
      fun l hlk ↦ by
        rw [Matrix.single_apply_of_col_ne _ _ hlk.symm, HyperringZeroAbsorb.zero_hmul,
          Set.singleton_zero]
    rw [Finset.sum_eq_single k (fun l _ hl ↦ hsing l hl)
      (fun h' ↦ absurd (Finset.mem_univ k) h'), Matrix.single_apply_same,
      Matrix.single_apply_same] at hij
    refine ⟨C.val i j, hij, ?_⟩
    apply HyperringMatrix.ext
    apply Matrix.ext
    intro r s
    by_cases hrs : r = i ∧ s = j
    · rcases hrs with ⟨rfl, rfl⟩; simp
    · have hrs' := hC r s
      have h0 : ∀ l : n,
          HyperMul.hmul (Matrix.single i k a r l) (Matrix.single k j b l s) = (0 : Set R) := by
        intro l
        by_cases hr : i = r
        · have hs : j ≠ s := fun h ↦ hrs ⟨hr.symm, h.symm⟩
          rw [Matrix.single_apply_of_col_ne _ _ hs _, HyperringZeroAbsorb.hmul_zero,
            Set.singleton_zero]
        · rw [Matrix.single_apply_of_row_ne hr _ _ _, HyperringZeroAbsorb.zero_hmul,
            Set.singleton_zero]
      simp_rw [h0] at hrs'
      rw [Finset.sum_const_zero, ← Set.singleton_zero, Set.mem_singleton_iff] at hrs'
      rw [val_single, Matrix.single_apply_of_ne _ _ _ _ _ fun h ↦ hrs ⟨h.1.symm, h.2.symm⟩, hrs']
  · rintro ⟨z, hz, rfl⟩ r s
    by_cases hrs : r = i ∧ s = j
    · rcases hrs with ⟨rfl, rfl⟩
      have hsing : ∀ l : n, l ≠ k →
          HyperMul.hmul (Matrix.single r k a r l) (Matrix.single k s b l s) = (0 : Set R) :=
        fun l hlk ↦ by
          rw [Matrix.single_apply_of_col_ne _ _ hlk.symm _, HyperringZeroAbsorb.zero_hmul,
            Set.singleton_zero]
      rw [Finset.sum_eq_single k (fun l _ hl ↦ hsing l hl)
        (fun h' ↦ absurd (Finset.mem_univ k) h')]
      simpa using hz
    · have h0 : ∀ l : n,
          HyperMul.hmul (Matrix.single i k a r l) (Matrix.single k j b l s) = (0 : Set R) := by
        intro l
        by_cases hr : i = r
        · have hs : j ≠ s := fun h ↦ hrs ⟨hr.symm, h.symm⟩
          rw [Matrix.single_apply_of_col_ne _ _ hs _, HyperringZeroAbsorb.hmul_zero,
            Set.singleton_zero]
        · rw [Matrix.single_apply_of_row_ne hr _ _ _, HyperringZeroAbsorb.zero_hmul,
            Set.singleton_zero]
      simp_rw [h0, Finset.sum_const_zero, ← Set.singleton_zero]
      rw [val_single, Matrix.single_apply_of_ne _ _ _ _ _ fun h ↦ hrs ⟨h.1.symm, h.2.symm⟩]
      rfl

/-- Product of incompatible matrix units `E_{ik}(a) ∘ E_{lj}(b) = {0}` when `k ≠ l`. -/
theorem hmul_single_of_ne [DecidableEq n] [HyperringZeroAbsorb R] {k l : n} (hkl : k ≠ l)
    (i j : n) (a b : R) :
    HyperMul.hmul (single i k a) (single l j b) = ({0} : Set (HyperringMatrix n R)) := by
  ext C
  simp only [mem_hmul_iff, val_single, Set.mem_singleton_iff]
  constructor
  · intro hC
    apply HyperringMatrix.ext
    apply Matrix.ext
    intro r s
    have hrs := hC r s
    have h0 : ∀ m : n,
        HyperMul.hmul (Matrix.single i k a r m) (Matrix.single l j b m s) = (0 : Set R) := by
      intro m
      by_cases hmk : m = k
      · subst hmk
        rw [Matrix.single_apply_of_row_ne hkl.symm _ _ _, HyperringZeroAbsorb.hmul_zero,
          Set.singleton_zero]
      · rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hmk) _, HyperringZeroAbsorb.zero_hmul,
          Set.singleton_zero]
    simp_rw [h0, Finset.sum_const_zero, ← Set.singleton_zero, Set.mem_singleton_iff] at hrs
    exact hrs
  · rintro rfl r s
    have h0 : ∀ m : n,
        HyperMul.hmul (Matrix.single i k a r m) (Matrix.single l j b m s) = (0 : Set R) := by
      intro m
      by_cases hmk : m = k
      · subst hmk
        rw [Matrix.single_apply_of_row_ne hkl.symm _ _ _, HyperringZeroAbsorb.hmul_zero,
          Set.singleton_zero]
      · rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hmk) _, HyperringZeroAbsorb.zero_hmul,
          Set.singleton_zero]
    simp_rw [h0, Finset.sum_const_zero, ← Set.singleton_zero]
    rfl

end MulHyper

section IdealMatrix

/-- Hyperideal `M_n(I)` of `HyperringMatrix n R` induced by a hyperideal `I` of `R`. -/
@[expose] def ideal (n : Type*) {R : Type*} [Fintype n] [AddCommGroup R] [MultiplicativeHyperring R]
    (I : Hyperideal R) : Hyperideal (HyperringMatrix n R) where
  carrier := {A : HyperringMatrix n R | ∀ i j : n, A.val i j ∈ I}
  zero_mem' _ _ := I.zero_mem
  add_mem' ha hb i j := I.add_mem (ha i j) (hb i j)
  neg_mem' ha i j := I.neg_mem (ha i j)
  hmul_mem_left' := by
    intro A B hB C hC i j
    have hij := hC i j
    rw [mem_finset_sum_set] at hij
    rcases hij with ⟨g, hg, hsum⟩
    rw [← hsum]
    exact I.sum_mem fun k _ ↦ I.hmul_subset_left (A.val i k) (hB k j) (hg k (Finset.mem_univ k))
  hmul_mem_right' := by
    intro A B hB C hC i j
    have hij := hC i j
    rw [mem_finset_sum_set] at hij
    rcases hij with ⟨g, hg, hsum⟩
    rw [← hsum]
    exact I.sum_mem fun k _ ↦ I.hmul_subset_right (hB i k) (A.val k j) (hg k (Finset.mem_univ k))

@[simp, grind =] lemma mem_ideal {n R : Type*} [Fintype n] [AddCommGroup R] [MultiplicativeHyperring
    R]
    {I : Hyperideal R} {A : HyperringMatrix n R} :
    A ∈ ideal n I ↔ ∀ i j : n, A.val i j ∈ I := Iff.rfl

/-- For nonempty `n`, `M_n(I)` is proper iff `I` is proper. -/
lemma isProper_ideal_iff {n R : Type*} [Fintype n] [Nonempty n] [AddCommGroup R]
    [MultiplicativeHyperring R]
    {I : Hyperideal R} : (ideal n I).IsProper ↔ I.IsProper := by
  simp only [Hyperideal.isProper_iff_exists_not_mem, mem_ideal, not_forall]
  constructor
  · rintro ⟨A, i, j, hij⟩; exact ⟨A.val i j, hij⟩
  · rintro ⟨x, hx⟩
    inhabit n
    exact ⟨⟨Matrix.of fun _ _ ↦ x⟩, default, default, hx⟩

/-- For `Fin 1`, `HyperringMatrix (Fin 1) R` is isomorphic to `R` as a multiplicative hyperring. -/
@[expose] def equivOne (R : Type*) [AddCommGroup R] [MultiplicativeHyperring R] :
    HyperringEquiv (HyperringMatrix (Fin 1) R) R where
  toFun A := A.val 0 0
  invFun x := ⟨Matrix.of fun _ _ ↦ x⟩
  left_inv A := HyperringMatrix.ext <| Matrix.ext fun i j ↦ by
    rw [Fin.eq_zero i, Fin.eq_zero j]; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  image_hmul' A B := by
    ext z
    simp only [Set.mem_image, mem_hmul_iff, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    constructor
    · rintro ⟨C, hC, rfl⟩; exact hC 0 0
    · intro hz
      refine ⟨⟨Matrix.of fun _ _ ↦ z⟩, fun i j ↦ ?_, rfl⟩
      rw [Fin.eq_zero i, Fin.eq_zero j]
      exact hz

/-- `HyperringMatrix (Fin 1) R` is a `MultiplicativeHyperring`. -/
instance instMultiplicativeHyperringFinOne {R : Type*} [AddCommGroup R] [MultiplicativeHyperring R]
    :
    MultiplicativeHyperring (HyperringMatrix (Fin 1) R) where
  hmul_nonempty := hmul_nonempty
  hmul_assoc A B C := by
    let e := equivOne R
    have hinj : Function.Injective e := fun x y hxy ↦ by
      have := congrArg e.symm hxy
      simpa using this
    apply Set.image_injective.mpr hinj
    change ⇑e '' hmulRight (HyperMul.hmul A B) C = ⇑e '' hmulLeft A (HyperMul.hmul B C)
    have hR : ⇑e '' hmulRight (HyperMul.hmul A B) C =
        hmulRight (HyperMul.hmul (e A) (e B)) (e C) := by
      have h1 := e.toGoodHom.image_hmulRight (HyperMul.hmul A B) C
      have h2 := e.toGoodHom.image_hmul A B
      simp only [HyperringEquiv.coe_toGoodHom] at h1 h2
      rw [h2] at h1
      exact h1
    have hL : ⇑e '' hmulLeft A (HyperMul.hmul B C) =
        hmulLeft (e A) (HyperMul.hmul (e B) (e C)) := by
      have h1 := e.toGoodHom.image_hmulLeft A (HyperMul.hmul B C)
      have h2 := e.toGoodHom.image_hmul B C
      simp only [HyperringEquiv.coe_toGoodHom] at h1 h2
      rw [h2] at h1
      exact h1
    rw [hR, hL, hmulRight_def, hmulLeft_def, MultiplicativeHyperring.hmul_assoc]
  hmul_add_subset := hmul_add_subset
  add_hmul_subset := add_hmul_subset
  hmul_neg := hmul_neg
  neg_hmul := neg_hmul

/-- Failure of associativity for `2 × 2` hypermatrices over the genuinely multivalued commutative
multiplicative hyperring `ScaledMulHyper ℤ {5, 7}`: `M₂(ℤ_{5,7})` is not associative because
`(A ∘ B) ∘ C` allows independent choices per row in the intermediate product. -/
theorem exists_not_assoc_two :
    let A : Set ℤ := {5, 7}
    have _inst : Nonempty A := ⟨⟨5, by simp [A]⟩⟩
    ¬ Hyperop.IsAssoc (HyperMul.hmul (R := HyperringMatrix (Fin 2) (ScaledMulHyper ℤ A))) := by
  intro A _inst hassoc
  let R := ScaledMulHyper ℤ A
  let M := HyperringMatrix (Fin 2) R
  let matA : M := ⟨Matrix.of fun _ _ ↦ ⟨1⟩⟩
  let matB : M := ⟨Matrix.diagonal fun _ ↦ ⟨1⟩⟩
  let matC : M := single 0 0 ⟨1⟩
  let matU : M := ⟨Matrix.of fun i _ ↦ if i = 0 then ⟨(5 : ℤ)⟩ else ⟨(7 : ℤ)⟩⟩
  let matD : M :=
    ⟨Matrix.of fun i j ↦ if j = 0 then (if i = 0 then ⟨(25 : ℤ)⟩ else ⟨(49 : ℤ)⟩) else ⟨0⟩⟩
  have h5 : (5 : ℤ) ∈ A := Or.inl rfl
  have h7 : (7 : ℤ) ∈ A := Or.inr rfl
  have hU : matU ∈ HyperMul.hmul matA matB := fun i j ↦ by
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · exact Set.mem_add.mpr ⟨⟨(5 : ℤ)⟩, ScaledMulHyper.mem_hmul_iff.mpr ⟨5, h5, by simp [matA,
      matB]⟩,
        ⟨0⟩, ScaledMulHyper.mem_hmul_iff.mpr ⟨5, h5, by simp [matA, matB]⟩, ScaledMulHyper.ext rfl⟩
    · exact Set.mem_add.mpr ⟨⟨0⟩, ScaledMulHyper.mem_hmul_iff.mpr ⟨5, h5, by simp [matA, matB]⟩,
        ⟨(5 : ℤ)⟩, ScaledMulHyper.mem_hmul_iff.mpr ⟨5, h5, by simp [matA, matB]⟩,
        ScaledMulHyper.ext rfl⟩
    · exact Set.mem_add.mpr ⟨⟨(7 : ℤ)⟩, ScaledMulHyper.mem_hmul_iff.mpr ⟨7, h7, by simp [matA,
      matB]⟩,
        ⟨0⟩, ScaledMulHyper.mem_hmul_iff.mpr ⟨5, h5, by simp [matA, matB]⟩, ScaledMulHyper.ext rfl⟩
    · exact Set.mem_add.mpr ⟨⟨0⟩, ScaledMulHyper.mem_hmul_iff.mpr ⟨5, h5, by simp [matA, matB]⟩,
        ⟨(7 : ℤ)⟩, ScaledMulHyper.mem_hmul_iff.mpr ⟨7, h7, by simp [matA, matB]⟩,
        ScaledMulHyper.ext rfl⟩
  have hD : matD ∈ HyperMul.hmul matU matC := fun i j ↦ by
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · exact Set.mem_add.mpr ⟨⟨(25 : ℤ)⟩,
        ScaledMulHyper.mem_hmul_iff.mpr ⟨5, h5, by simp [matU, matC]⟩, ⟨0⟩,
        ScaledMulHyper.mem_hmul_iff.mpr ⟨5, h5, by simp [matU, matC]⟩, ScaledMulHyper.ext rfl⟩
    · exact Set.mem_add.mpr ⟨⟨0⟩, ScaledMulHyper.mem_hmul_iff.mpr ⟨5, h5, by simp [matU, matC]⟩,
        ⟨0⟩, ScaledMulHyper.mem_hmul_iff.mpr ⟨5, h5, by simp [matU, matC]⟩, ScaledMulHyper.ext rfl⟩
    · exact Set.mem_add.mpr ⟨⟨(49 : ℤ)⟩,
        ScaledMulHyper.mem_hmul_iff.mpr ⟨7, h7, by simp [matU, matC]⟩, ⟨0⟩,
        ScaledMulHyper.mem_hmul_iff.mpr ⟨5, h5, by simp [matU, matC]⟩, ScaledMulHyper.ext rfl⟩
    · exact Set.mem_add.mpr ⟨⟨0⟩, ScaledMulHyper.mem_hmul_iff.mpr ⟨5, h5, by simp [matU, matC]⟩,
        ⟨0⟩, ScaledMulHyper.mem_hmul_iff.mpr ⟨5, h5, by simp [matU, matC]⟩, ScaledMulHyper.ext rfl⟩
  have hDL : matD ∈ hmulLeft matA (HyperMul.hmul matB matC) := by
    rw [hmulLeft_def, ← hassoc matA matB matC]
    exact mem_hmulRight_iff.mpr ⟨matU, hU, hD⟩
  rcases mem_hmulLeft_iff.mp hDL with ⟨V, hV, hDV⟩
  have hV10 : V.val 1 0 = 0 := by
    have h := hV 1 0
    rw [Fin.sum_univ_two] at h
    rcases Set.mem_add.mp h with ⟨u, hu, v, hv, huv⟩
    rcases ScaledMulHyper.mem_hmul_iff.mp hu with ⟨a, _, hu⟩
    rcases ScaledMulHyper.mem_hmul_iff.mp hv with ⟨b, _, hv⟩
    apply ScaledMulHyper.ext
    have h0 := congrArg ScaledMulHyper.val huv.symm
    change (V.val 1 0).val = u.val + v.val at h0
    rw [h0, hu, hv]
    simp [matB, matC]
  have hV00 : V.val 0 0 = ⟨(5 : ℤ)⟩ ∨ V.val 0 0 = ⟨(7 : ℤ)⟩ := by
    have h := hV 0 0
    rw [Fin.sum_univ_two] at h
    rcases Set.mem_add.mp h with ⟨u, hu, v, hv, huv⟩
    rcases ScaledMulHyper.mem_hmul_iff.mp hu with ⟨a, haA, hu⟩
    rcases ScaledMulHyper.mem_hmul_iff.mp hv with ⟨b, _, hv⟩
    have hv0 : v.val = 0 := by rw [hv]; simp [matB, matC]
    have h0 := congrArg ScaledMulHyper.val huv.symm
    change (V.val 0 0).val = u.val + v.val at h0
    rw [hu, hv0] at h0
    simp only [matB, matC, Matrix.diagonal_apply_eq, val_single, Matrix.single_apply_same,
      one_mul, mul_one, add_zero] at h0
    rcases haA with rfl | rfl
    · exact Or.inl (ScaledMulHyper.ext h0)
    · exact Or.inr (ScaledMulHyper.ext h0)
  have h00 := hDV 0 0
  have h10 := hDV 1 0
  rw [Fin.sum_univ_two] at h00 h10
  rcases Set.mem_add.mp h00 with ⟨u0, hu0, v0, hv0, huv0⟩
  rcases ScaledMulHyper.mem_hmul_iff.mp hu0 with ⟨a0, ha0, hu0⟩
  rcases ScaledMulHyper.mem_hmul_iff.mp hv0 with ⟨b0, _, hv0⟩
  rcases Set.mem_add.mp h10 with ⟨u1, hu1, v1, hv1, huv1⟩
  rcases ScaledMulHyper.mem_hmul_iff.mp hu1 with ⟨a1, ha1, hu1⟩
  rcases ScaledMulHyper.mem_hmul_iff.mp hv1 with ⟨b1, _, hv1⟩
  have h25 : 25 = 1 * a0 * (V.val 0 0).val := by
    have e0 := congrArg ScaledMulHyper.val huv0
    have ev0 : v0.val = 0 := by rw [hv0, hV10]; simp
    change u0.val + v0.val = (matD.val 0 0).val at e0
    rw [hu0, ev0] at e0
    simpa [matA, matD] using e0.symm
  have h49 : 49 = 1 * a1 * (V.val 0 0).val := by
    have e1 := congrArg ScaledMulHyper.val huv1
    have ev1 : v1.val = 0 := by rw [hv1, hV10]; simp
    change u1.val + v1.val = (matD.val 1 0).val at e1
    rw [hu1, ev1] at e1
    simpa [matA, matD] using e1.symm
  rcases hV00 with hV5 | hV7
  · rw [hV5] at h25 h49
    rcases ha0 with rfl | rfl <;> rcases ha1 with rfl | rfl <;> (dsimp at h25 h49; omega)
  · rw [hV7] at h25 h49
    rcases ha0 with rfl | rfl <;> rcases ha1 with rfl | rfl <;> (dsimp at h25 h49; omega)

end IdealMatrix

end HyperMulMatrix

end HyperringMatrix

end PaperLib.Hyperring
