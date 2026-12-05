module

public import PaperLib.Algebra.Hyperstructure.MulHyperring.Hyperideal
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.RingTheory.Ideal.Defs

/-!
# Morphism Functoriality, Quotient Multiplicative Hyperrings, and Hyperideal Isomorphisms

This module (`PaperLib.Algebra.Hyperstructure.MulHyperring.Quotient`) develops functoriality of
hyperideals along multiplicative hyperring homomorphisms, quotient multiplicative hyperrings
`G ⧸ B`, direct-product hyperideal decompositions, and ideal-to-hyperideal order isomorphisms on
discrete ring lifts `PaperLib.MulHyper.RingMulHyper`:

1. **Morphism kernels, contraction, and pushforward (`addKer`, `comap`, `map`)**: the additive
   kernel `PaperLib.MulHyper.MulHyperringHom.addKer`, Galois connection `gc_map_comap` between
   `PaperLib.MulHyper.MulHyperideal.map` and `PaperLib.MulHyper.MulHyperideal.comap`, carrier
   characterization of surjective pushforwards, and preservation of `IsCHyperideal` under `comap`
   and surjective `map` with `η.addKer ≤ A.toAddSubgroup`.
2. **Quotient multiplicative hyperrings (`G ⧸ B`)**: `HasQuotient`, `HyperMul`,
   `NonUnitalMulHyperring`, `IsStronglyDistributive`, `IsZeroAbsorbing` (unconditionally, even
   when `G` is not zero-absorbing), `MulHyperring`, and `CommMulHyperring` structures on `G ⧸ B`,
   canonical surjective projection `mkQ`, and the correspondence theorem for `C`-hyperideals.
3. **Product decompositions and discrete ring ideals**: order isomorphism
   `PaperLib.MulHyper.MulHyperideal.prodOrderIso` decomposing hyperideals of `G₁ × G₂`,
   `C`-hyperideal equivalence `isCHyperideal_prod_iff`, strong `C`-hyperideality of all hyperideals
   of `RingMulHyper R`, and
   `PaperLib.MulHyper.RingMulHyper.mulHyperidealOrderIso` giving
   `Ideal R ≃o MulHyperideal (RingMulHyper R)`.

## Main declarations
- `PaperLib.MulHyper.MulHyperringHom.addKer`, `PaperLib.MulHyper.MulHyperideal.comap`,
  `PaperLib.MulHyper.MulHyperideal.map`, `PaperLib.MulHyper.MulHyperideal.gc_map_comap`: morphism
  functoriality.
- `PaperLib.MulHyper.MulHyperideal.Quotient`, `PaperLib.MulHyper.MulHyperideal.mkQ`,
  `PaperLib.MulHyper.MulHyperideal.instMulHyperringQuotient`,
  `PaperLib.MulHyper.MulHyperideal.instIsZeroAbsorbingQuotient`: quotient multiplicative hyperrings
  and canonical projection.
- `PaperLib.MulHyper.MulHyperideal.prodOrderIso`,
  `PaperLib.MulHyper.MulHyperideal.isCHyperideal_prod_iff`,
  `PaperLib.MulHyper.RingMulHyper.mulHyperidealOrderIso`: direct product and discrete-ring
  hyperideal classifications.
-/

public section

open scoped Pointwise

namespace PaperLib.MulHyper

/-! ### Section 1: Morphism Functoriality (`addKer`, `comap`, `map`) -/

namespace MulHyperringHom
variable {G₁ G₂ : Type*} [AddCommGroup G₁] [One G₁] [MulHyperring G₁]
  [AddCommGroup G₂] [One G₂] [MulHyperring G₂]

/-- Additive kernel `{x : G₁ | η x = 0}` of a good homomorphism `η : MulHyperringHom G₁ G₂` as an
`AddSubgroup G₁`. -/
@[expose] def addKer (η : MulHyperringHom G₁ G₂) : AddSubgroup G₁ := η.toAddMonoidHom.ker

lemma addKer_def (η : MulHyperringHom G₁ G₂) : η.addKer = η.toAddMonoidHom.ker := rfl

@[simp, grind =] theorem mem_addKer {η : MulHyperringHom G₁ G₂} {x : G₁} :
    x ∈ η.addKer ↔ η x = 0 := Iff.rfl

@[simp] theorem coe_addKer (η : MulHyperringHom G₁ G₂) :
    (η.addKer : Set G₁) = {x : G₁ | η x = 0} := rfl

end MulHyperringHom

namespace MulHyperideal
section Functoriality
variable {G₁ G₂ : Type*} [AddCommGroup G₁] [One G₁] [MulHyperring G₁]
  [AddCommGroup G₂] [One G₂] [MulHyperring G₂]

/-- Preimage (contraction) `η ⁻¹' J` of a hyperideal along `η : MulHyperringHom G₁ G₂`. -/
@[expose] def comap (η : MulHyperringHom G₁ G₂) (J : MulHyperideal G₂) : MulHyperideal G₁ where
  toAddSubgroup := J.toAddSubgroup.comap η.toAddMonoidHom
  hmul_left_subset' r {x} hx z hz := by
    change η z ∈ J
    have hmem : η z ∈ η '' HyperMul.hmul r x := ⟨z, hz, rfl⟩
    rw [η.image_hmul] at hmem; exact J.hmul_left_subset (η r) hx hmem
  hmul_right_subset' {x} r hx z hz := by
    change η z ∈ J
    have hmem : η z ∈ η '' HyperMul.hmul x r := ⟨z, hz, rfl⟩
    rw [η.image_hmul] at hmem; exact J.hmul_right_subset (η r) hx hmem

@[simp] theorem coe_comap (η : MulHyperringHom G₁ G₂) (J : MulHyperideal G₂) :
    (comap η J : Set G₁) = η ⁻¹' (J : Set G₂) := rfl

@[simp, grind =] theorem mem_comap {η : MulHyperringHom G₁ G₂} {J : MulHyperideal G₂} {x : G₁} :
    x ∈ comap η J ↔ η x ∈ J := Iff.rfl

theorem addKer_le_comap (η : MulHyperringHom G₁ G₂) (J : MulHyperideal G₂) :
    η.addKer ≤ (comap η J).toAddSubgroup := fun _ hx ↦ by
  change η _ ∈ J; rw [MulHyperringHom.mem_addKer.mp hx]; exact J.zero_mem

/-- Preimage of a `C`-hyperideal under a good homomorphism `MulHyperringHom` is a `C`-hyperideal. -/
theorem IsCHyperideal.comap {η : MulHyperringHom G₁ G₂} {J : MulHyperideal G₂}
    (hJ : J.IsCHyperideal) : (MulHyperideal.comap η J).IsCHyperideal := by
  intro a l ⟨z, hz, hzJ⟩ w hw
  have h1 : η z ∈ hmulList1 (η a) (l.map η) ∩ (J : Set G₂) :=
    ⟨η.image_hmulList1 a l ▸ ⟨z, hz, rfl⟩, hzJ⟩
  exact hJ (η a) (l.map η) ⟨η z, h1⟩ (η.image_hmulList1 a l ▸ ⟨w, hw, rfl⟩)

/-- Pushforward hyperideal `map η I = span (η '' I)` along `η : MulHyperringHom G₁ G₂`. -/
@[expose] def map (η : MulHyperringHom G₁ G₂) (I : MulHyperideal G₁) : MulHyperideal G₂ :=
  span (η '' (I : Set G₁))

lemma map_def (η : MulHyperringHom G₁ G₂) (I : MulHyperideal G₁) :
    map η I = span (η '' (I : Set G₁)) := rfl

/-- `(map η, comap η)` forms a `GaloisConnection` between hyperideal lattices. -/
theorem gc_map_comap (η : MulHyperringHom G₁ G₂) : GaloisConnection (map η) (comap η) :=
  fun _ _ ↦ span_le.trans Set.image_subset_iff

theorem map_span (η : MulHyperringHom G₁ G₂) (X : Set G₁) :
    map η (span X) = span (η '' X) := by
  refine le_antisymm ?_ (span_mono (Set.image_mono subset_span))
  rw [(gc_map_comap η), span_le]
  exact fun x hx ↦ subset_span ⟨x, hx, rfl⟩

/-- When `η : MulHyperringHom G₁ G₂` is surjective, `map η I` has underlying carrier `η '' I`. -/
theorem coe_map_of_surjective {η : MulHyperringHom G₁ G₂} (hη : Function.Surjective η)
    (I : MulHyperideal G₁) : (map η I : Set G₂) = η '' (I : Set G₁) := by
  let J : MulHyperideal G₂ :=
    { toAddSubgroup := I.toAddSubgroup.map η.toAddMonoidHom
      hmul_left_subset' := by
        rintro s _ ⟨a, ha, rfl⟩ z hz; obtain ⟨r, rfl⟩ := hη s
        change z ∈ HyperMul.hmul (η r) (η a) at hz
        rw [← η.image_hmul] at hz; rcases hz with ⟨w, hw, rfl⟩
        exact ⟨w, I.hmul_left_subset r ha hw, rfl⟩
      hmul_right_subset' := by
        rintro _ s ⟨a, ha, rfl⟩ z hz; obtain ⟨r, rfl⟩ := hη s
        change z ∈ HyperMul.hmul (η a) (η r) at hz
        rw [← η.image_hmul] at hz; rcases hz with ⟨w, hw, rfl⟩
        exact ⟨w, I.hmul_right_subset r ha hw, rfl⟩ }
  exact Set.Subset.antisymm (span_le.mpr (Set.Subset.refl (J : Set G₂))) subset_span

theorem mem_map_of_surjective {η : MulHyperringHom G₁ G₂} (hη : Function.Surjective η)
    {I : MulHyperideal G₁} {y : G₂} : y ∈ map η I ↔ ∃ x ∈ I, η x = y := by
  rw [← SetLike.mem_coe, coe_map_of_surjective hη]; rfl

/-- Surjective `map` commutes with multiplication: `map η (I * J) = map η I * map η J`. -/
theorem map_mul_of_surjective {η : MulHyperringHom G₁ G₂} (hη : Function.Surjective η)
    (I J : MulHyperideal G₁) : map η (I * J) = map η I * map η J := by
  rw [mul_def, map_span, η.image_hmulSet, ← coe_map_of_surjective hη I,
    ← coe_map_of_surjective hη J, ← mul_def]

/-- If `η` is surjective and `η.addKer ≤ I.toAddSubgroup`, then `comap η (map η I) = I`. -/
theorem comap_map_of_addKer_le {η : MulHyperringHom G₁ G₂} (hη : Function.Surjective η)
    {I : MulHyperideal G₁} (hker : η.addKer ≤ I.toAddSubgroup) : comap η (map η I) = I := by
  refine le_antisymm (fun x hx ↦ ?_) ((gc_map_comap η).le_u_l I)
  rcases (mem_map_of_surjective hη).mp (mem_comap.mp hx) with ⟨a, ha, hax⟩
  have hsub : x - a ∈ η.addKer := by rw [MulHyperringHom.mem_addKer, map_sub, hax, sub_self]
  simpa only [sub_add_cancel] using I.add_mem (hker hsub) ha

theorem map_comap_of_surjective {η : MulHyperringHom G₁ G₂} (hη : Function.Surjective η)
    (J : MulHyperideal G₂) : map η (comap η J) = J := by
  ext y; rw [mem_map_of_surjective hη]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ mem_comap.mp hx,
    fun hy ↦ let ⟨x, hx⟩ := hη y; ⟨x, mem_comap.mpr (hx.symm ▸ hy), hx⟩⟩

/-- If `η` is surjective and `η.addKer ≤ A.toAddSubgroup`, then `A.IsCHyperideal` implies
`(map η A).IsCHyperideal`. -/
theorem IsCHyperideal.map_of_surjective {η : MulHyperringHom G₁ G₂} (hη : Function.Surjective η)
    {A : MulHyperideal G₁} (hker : η.addKer ≤ A.toAddSubgroup) (hA : A.IsCHyperideal) :
    (MulHyperideal.map η A).IsCHyperideal := by
  have liftList : ∀ ys : List G₂, ∃ l : List G₁, l.map η = ys := fun ys ↦ by
    induction ys with
    | nil => exact ⟨[], rfl⟩
    | cons y _ ih => obtain ⟨x, rfl⟩ := hη y; obtain ⟨l, rfl⟩ := ih; exact ⟨x :: l, rfl⟩
  intro b ys ⟨w, hw, hwA⟩
  obtain ⟨a, rfl⟩ := hη b; obtain ⟨l, rfl⟩ := liftList ys
  rw [← η.image_hmulList1] at hw ⊢
  rcases hw with ⟨z, hz, rfl⟩
  have hzA : z ∈ A := by
    have hmem : z ∈ MulHyperideal.comap η (MulHyperideal.map η A) := hwA
    rwa [comap_map_of_addKer_le hη hker] at hmem
  rw [coe_map_of_surjective hη]
  exact Set.image_mono (hA a l ⟨z, hz, hzA⟩)

end Functoriality

/-! ### Section 2: Quotient Multiplicative Hyperrings `G ⧸ B` -/

section Quotient
variable {G : Type*} [AddCommGroup G] [NonUnitalMulHyperring G]

/-- `HasQuotient` instance enabling `G ⧸ B` for `B : MulHyperideal G`. -/
instance instHasQuotient : HasQuotient G (MulHyperideal G) := ⟨fun B ↦ G ⧸ B.toAddSubgroup⟩

/-- Quotient carrier `G ⧸ B` of a multiplicative hyperring modulo `B : MulHyperideal G`. -/
abbrev Quotient (B : MulHyperideal G) : Type _ := G ⧸ B

/-- Additive abelian group structure on `G ⧸ B` inherited from `B.toAddSubgroup`. -/
instance instAddCommGroupQuotient (B : MulHyperideal G) : AddCommGroup (G ⧸ B) :=
  inferInstanceAs (AddCommGroup (G ⧸ B.toAddSubgroup))

/-- Canonical additive group projection `G →+ G ⧸ B` typed with codomain `G ⧸ B`. -/
@[expose] def mkAddHom (B : MulHyperideal G) : G →+ G ⧸ B := QuotientAddGroup.mk' B.toAddSubgroup

private lemma image_mk_hmul_subset (B : MulHyperideal G) {x₁ x₂ y₁ y₂ : G}
    (hx : mkAddHom B x₁ = mkAddHom B x₂) (hy : mkAddHom B y₁ = mkAddHom B y₂) :
    ⇑(mkAddHom B) '' HyperMul.hmul x₁ y₁ ⊆ ⇑(mkAddHom B) '' HyperMul.hmul x₂ y₂ := by
  have hxB : x₁ - x₂ ∈ B :=
    (QuotientAddGroup.eq_iff_sub_mem (N := B.toAddSubgroup)).mp hx
  have hyB : y₁ - y₂ ∈ B :=
    (QuotientAddGroup.eq_iff_sub_mem (N := B.toAddSubgroup)).mp hy
  rintro _ ⟨z₁, hz₁, rfl⟩
  have hx₁ : x₁ = x₂ + (x₁ - x₂) := (add_sub_cancel x₂ x₁).symm
  have hy₁ : y₁ = y₂ + (y₁ - y₂) := (add_sub_cancel y₂ y₁).symm
  rw [hx₁] at hz₁
  rcases NonUnitalMulHyperring.add_hmul_subset y₁ x₂ (x₁ - x₂) hz₁ with ⟨u, hu, b₁, hb₁, rfl⟩
  rw [hy₁] at hu
  rcases NonUnitalMulHyperring.hmul_add_subset x₂ y₂ (y₁ - y₂) hu with ⟨z₂, hz₂, b₂, hb₂, rfl⟩
  refine ⟨z₂, hz₂, (QuotientAddGroup.eq_iff_sub_mem (N := B.toAddSubgroup)).mpr ?_⟩
  change z₂ - (z₂ + b₂ + b₁) ∈ B
  have hdiff : z₂ - (z₂ + b₂ + b₁) = -(b₂ + b₁) := by
    rw [add_assoc z₂ b₂ b₁, sub_add_eq_sub_sub, sub_self, zero_sub]
  rw [hdiff]
  exact B.neg_mem (B.add_mem (B.hmul_left_subset x₂ hyB hb₂) (B.hmul_right_subset y₁ hxB hb₁))

/-- Induced hypermultiplication `[x] ∘ [y] = mk '' (x ∘ y)` on `G ⧸ B`. -/
instance instHyperMulQuotient (B : MulHyperideal G) : HyperMul (G ⧸ B) where
  hmul := _root_.Quotient.lift₂
    (fun x y : G ↦ ⇑(mkAddHom B) '' HyperMul.hmul x y)
    fun x₁ y₁ x₂ y₂ hx hy ↦ by
      have hx' : mkAddHom B x₁ = mkAddHom B x₂ := _root_.Quotient.sound hx
      have hy' : mkAddHom B y₁ = mkAddHom B y₂ := _root_.Quotient.sound hy
      exact Set.Subset.antisymm (image_mk_hmul_subset B hx' hy')
        (image_mk_hmul_subset B hx'.symm hy'.symm)

@[simp] theorem hmul_mkAddHom (B : MulHyperideal G) (x y : G) :
    HyperMul.hmul (mkAddHom B x) (mkAddHom B y) = ⇑(mkAddHom B) '' HyperMul.hmul x y := rfl

/-- Induced `NonUnitalMulHyperring` structure on `G ⧸ B`. -/
instance instNonUnitalMulHyperringQuotient (B : MulHyperideal G) :
    NonUnitalMulHyperring (G ⧸ B) where
  hmul_nonempty := _root_.Quotient.ind₂ fun x y ↦
    (NonUnitalMulHyperring.hmul_nonempty x y).image (mkAddHom B)
  hmul_assoc := _root_.Quotient.ind₂ fun x y ↦ _root_.Quotient.ind fun z ↦ by
    have hg : Hyperop.IsGoodHom (HyperMul.hmul (G := G)) (HyperMul.hmul (G := G ⧸ B))
        (mkAddHom B) := hmul_mkAddHom B
    change hmulRight (⇑(mkAddHom B) '' HyperMul.hmul x y) (mkAddHom B z) =
      hmulLeft (mkAddHom B x) (⇑(mkAddHom B) '' HyperMul.hmul y z)
    rw [← hmulSet_singleton_right, ← hmulSet_singleton_left,
      ← Set.image_singleton (f := mkAddHom B), ← Set.image_singleton (f := mkAddHom B),
      hmulSet_def, hmulSet_def, ← hg.image_hopSet, ← hg.image_hopSet, ← hmulSet_def, ← hmulSet_def,
      hmulSet_singleton_right, hmulSet_singleton_left, NonUnitalMulHyperring.hmul_assoc]
  neg_hmul := _root_.Quotient.ind₂ fun x y ↦ by
    change HyperMul.hmul (-mkAddHom B x) (mkAddHom B y) =
      -HyperMul.hmul (mkAddHom B x) (mkAddHom B y)
    rw [← map_neg (mkAddHom B), hmul_mkAddHom, hmul_mkAddHom, NonUnitalMulHyperring.neg_hmul,
      ← Set.image_neg_eq_neg, ← Set.image_neg_eq_neg, Set.image_image, Set.image_image]
    simp [map_neg]
  hmul_neg := _root_.Quotient.ind₂ fun x y ↦ by
    change HyperMul.hmul (mkAddHom B x) (-mkAddHom B y) =
      -HyperMul.hmul (mkAddHom B x) (mkAddHom B y)
    rw [← map_neg (mkAddHom B), hmul_mkAddHom, hmul_mkAddHom, NonUnitalMulHyperring.hmul_neg,
      ← Set.image_neg_eq_neg, ← Set.image_neg_eq_neg, Set.image_image, Set.image_image]
    simp [map_neg]
  add_hmul_subset := _root_.Quotient.ind₂ fun x y ↦ _root_.Quotient.ind fun z ↦ by
    change HyperMul.hmul (mkAddHom B y + mkAddHom B z) (mkAddHom B x) ⊆
      HyperMul.hmul (mkAddHom B y) (mkAddHom B x) + HyperMul.hmul (mkAddHom B z) (mkAddHom B x)
    rw [← map_add (mkAddHom B), hmul_mkAddHom, hmul_mkAddHom, hmul_mkAddHom]
    rintro _ ⟨w, hw, rfl⟩
    rcases NonUnitalMulHyperring.add_hmul_subset x y z hw with ⟨u, hu, v, hv, rfl⟩
    rw [map_add (mkAddHom B)]; exact Set.add_mem_add ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
  hmul_add_subset := _root_.Quotient.ind₂ fun x y ↦ _root_.Quotient.ind fun z ↦ by
    change HyperMul.hmul (mkAddHom B x) (mkAddHom B y + mkAddHom B z) ⊆
      HyperMul.hmul (mkAddHom B x) (mkAddHom B y) + HyperMul.hmul (mkAddHom B x) (mkAddHom B z)
    rw [← map_add (mkAddHom B), hmul_mkAddHom, hmul_mkAddHom, hmul_mkAddHom]
    rintro _ ⟨w, hw, rfl⟩
    rcases NonUnitalMulHyperring.hmul_add_subset x y z hw with ⟨u, hu, v, hv, rfl⟩
    rw [map_add (mkAddHom B)]; exact Set.add_mem_add ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩

/-- Every quotient multiplicative hyperring `G ⧸ B` of a strongly distributive multiplicative
hyperring is strongly distributive. -/
instance instIsStronglyDistributiveQuotient [IsStronglyDistributive G] (B : MulHyperideal G) :
    IsStronglyDistributive (G ⧸ B) where
  add_hmul := _root_.Quotient.ind₂ fun x y ↦ _root_.Quotient.ind fun z ↦ by
    change HyperMul.hmul (mkAddHom B y + mkAddHom B z) (mkAddHom B x) =
      HyperMul.hmul (mkAddHom B y) (mkAddHom B x) + HyperMul.hmul (mkAddHom B z) (mkAddHom B x)
    rw [← map_add (mkAddHom B), hmul_mkAddHom, hmul_mkAddHom, hmul_mkAddHom,
      IsStronglyDistributive.add_hmul]
    ext q
    refine ⟨?_, ?_⟩
    · rintro ⟨w, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      rw [map_add]
      exact Set.add_mem_add ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u + v, Set.add_mem_add hu hv, map_add (mkAddHom B) u v⟩
  hmul_add := _root_.Quotient.ind₂ fun x y ↦ _root_.Quotient.ind fun z ↦ by
    change HyperMul.hmul (mkAddHom B x) (mkAddHom B y + mkAddHom B z) =
      HyperMul.hmul (mkAddHom B x) (mkAddHom B y) + HyperMul.hmul (mkAddHom B x) (mkAddHom B z)
    rw [← map_add (mkAddHom B), hmul_mkAddHom, hmul_mkAddHom, hmul_mkAddHom,
      IsStronglyDistributive.hmul_add]
    ext q
    refine ⟨?_, ?_⟩
    · rintro ⟨w, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      rw [map_add]
      exact Set.add_mem_add ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u + v, Set.add_mem_add hu hv, map_add (mkAddHom B) u v⟩

/-- Every quotient multiplicative hyperring `G ⧸ B` is bilaterally zero-absorbing (`0 ∘ q = {0}`
and `q ∘ 0 = {0}`), even when `G` itself is not zero-absorbing. -/
instance instIsZeroAbsorbingQuotient (B : MulHyperideal G) : IsZeroAbsorbing (G ⧸ B) where
  zero_hmul := _root_.Quotient.ind fun y ↦ by
    change HyperMul.hmul (mkAddHom B 0) (mkAddHom B y) = {0}; rw [hmul_mkAddHom]
    refine Set.Subset.antisymm (by
      rintro _ ⟨z, hz, rfl⟩
      exact Set.mem_singleton_iff.mpr ((QuotientAddGroup.eq_zero_iff (N := B.toAddSubgroup) z).mpr
        (B.zero_hmul_left_subset y hz))) ?_
    rcases NonUnitalMulHyperring.hmul_nonempty (0 : G) y with ⟨z, hz⟩
    exact Set.singleton_subset_iff.mpr
      ⟨z, hz, (QuotientAddGroup.eq_zero_iff (N := B.toAddSubgroup) z).mpr
        (B.zero_hmul_left_subset y hz)⟩
  hmul_zero := _root_.Quotient.ind fun x ↦ by
    change HyperMul.hmul (mkAddHom B x) (mkAddHom B 0) = {0}; rw [hmul_mkAddHom]
    refine Set.Subset.antisymm (by
      rintro _ ⟨z, hz, rfl⟩
      exact Set.mem_singleton_iff.mpr ((QuotientAddGroup.eq_zero_iff (N := B.toAddSubgroup) z).mpr
        (B.hmul_zero_right_subset x hz))) ?_
    rcases NonUnitalMulHyperring.hmul_nonempty x (0 : G) with ⟨z, hz⟩
    exact Set.singleton_subset_iff.mpr
      ⟨z, hz, (QuotientAddGroup.eq_zero_iff (N := B.toAddSubgroup) z).mpr
        (B.hmul_zero_right_subset x hz)⟩

end Quotient

section QuotientUnital
variable {G : Type*} [AddCommGroup G] [One G] [MulHyperring G]

/-- Multiplicative identity `[1]` on `G ⧸ B`. -/
instance instOneQuotient (B : MulHyperideal G) : One (G ⧸ B) := ⟨mkAddHom B 1⟩

/-- Unital `MulHyperring` structure on `G ⧸ B`. -/
instance instMulHyperringQuotient (B : MulHyperideal G) : MulHyperring (G ⧸ B) where
  mem_one_hmul := _root_.Quotient.ind fun x ↦ ⟨x, MulHyperring.mem_one_hmul x, rfl⟩
  mem_hmul_one := _root_.Quotient.ind fun x ↦ ⟨x, MulHyperring.mem_hmul_one x, rfl⟩

/-- Canonical surjective good homomorphism `G → G ⧸ B`. -/
@[expose] def mkQ (B : MulHyperideal G) : MulHyperringHom G (G ⧸ B) where
  toAddMonoidHom := mkAddHom B
  map_hmul' := hmul_mkAddHom B
  map_one' := rfl

theorem mkQ_surjective (B : MulHyperideal G) : Function.Surjective (mkQ B) :=
  QuotientAddGroup.mk'_surjective B.toAddSubgroup

@[simp, grind =] theorem mkQ_eq_zero_iff {B : MulHyperideal G} {x : G} :
    mkQ B x = 0 ↔ x ∈ B := QuotientAddGroup.eq_zero_iff (N := B.toAddSubgroup) x

theorem mkQ_eq_iff {B : MulHyperideal G} {x y : G} :
    mkQ B x = mkQ B y ↔ x - y ∈ B := QuotientAddGroup.eq_iff_sub_mem (N := B.toAddSubgroup)

@[simp] theorem addKer_mkQ (B : MulHyperideal G) : (mkQ B).addKer = B.toAddSubgroup :=
  QuotientAddGroup.ker_mk' B.toAddSubgroup

@[simp] theorem comap_mkQ_bot (B : MulHyperideal G) : comap (mkQ B) ⊥ = B := by
  ext x; rw [mem_comap, mem_bot_iff_of_isZeroAbsorbing, mkQ_eq_zero_iff]

@[simp] theorem map_mkQ_self (B : MulHyperideal G) : map (mkQ B) B = ⊥ := by
  ext q; obtain ⟨x, rfl⟩ := mkQ_surjective B q
  rw [mem_map_of_surjective (mkQ_surjective B), mem_bot_iff_of_isZeroAbsorbing, mkQ_eq_zero_iff]
  refine ⟨fun ⟨a, ha, hax⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  simpa only [sub_add_cancel] using B.add_mem (mkQ_eq_iff.mp hax.symm) ha

/-- `B` is a `C`-hyperideal of `G` if and only if `⊥` is a `C`-hyperideal of `G ⧸ B`. -/
theorem isCHyperideal_iff_bot_quotient {B : MulHyperideal G} :
    B.IsCHyperideal ↔ (⊥ : MulHyperideal (G ⧸ B)).IsCHyperideal := by
  refine ⟨fun hB ↦ ?_, fun hbot ↦ ?_⟩
  · rw [← map_mkQ_self B]; exact hB.map_of_surjective (mkQ_surjective B) (by rw [addKer_mkQ])
  · rw [← comap_mkQ_bot B]; exact IsCHyperideal.comap hbot

/-- For any hyperideal `A` with `B ≤ A`, `(map (mkQ B) A).IsCHyperideal ↔ A.IsCHyperideal`. -/
theorem isCHyperideal_map_mkQ_iff {B A : MulHyperideal G} (hBA : B ≤ A) :
    (map (mkQ B) A).IsCHyperideal ↔ A.IsCHyperideal := by
  have hker : (mkQ B).addKer ≤ A.toAddSubgroup := by rw [addKer_mkQ]; exact hBA
  refine ⟨fun hmap ↦ ?_, fun hA ↦ hA.map_of_surjective (mkQ_surjective B) hker⟩
  rw [← comap_map_of_addKer_le (mkQ_surjective B) hker]; exact IsCHyperideal.comap hmap

/-- When `B.IsCHyperideal`, `0 ∈ mkQ B x ∘ mkQ B y` holds if and only if `hmul x y ⊆ B`. -/
theorem zero_mem_hmul_mkQ_iff_of_isCHyperideal {B : MulHyperideal G} (hB : B.IsCHyperideal)
    {x y : G} :
    (0 : G ⧸ B) ∈ HyperMul.hmul (mkQ B x) (mkQ B y) ↔ HyperMul.hmul x y ⊆ (B : Set G) := by
  rw [← (mkQ B).image_hmul]
  refine ⟨fun ⟨z, hz, hz0⟩ ↦ hB.hmul_subset_of_inter_nonempty ⟨z, hz, mkQ_eq_zero_iff.mp hz0⟩,
    fun hsub ↦ ?_⟩
  rcases NonUnitalMulHyperring.hmul_nonempty x y with ⟨z, hz⟩
  exact ⟨z, hz, mkQ_eq_zero_iff.mpr (hsub hz)⟩

end QuotientUnital

section QuotientComm
variable {G : Type*} [AddCommGroup G] [One G] [CommMulHyperring G]

/-- `CommMulHyperring` structure on `G ⧸ B` when `G` is a `CommMulHyperring`. -/
instance instCommMulHyperringQuotient (B : MulHyperideal G) : CommMulHyperring (G ⧸ B) where
  hmul_comm := _root_.Quotient.ind₂ fun x y ↦ by
    change ⇑(mkAddHom B) '' HyperMul.hmul x y = ⇑(mkAddHom B) '' HyperMul.hmul y x
    rw [CommMulHyperring.hmul_comm]

end QuotientComm

/-! ### Section 3: Direct Product and Discrete `RingMulHyper` Hyperideal Decompositions -/

section ProdIdeals
variable {G₁ G₂ : Type*}

/-- Product hyperideal `I₁ ×ˢ I₂` on `G₁ × G₂`. -/
@[expose] def prod [AddCommGroup G₁] [NonUnitalMulHyperring G₁]
    [AddCommGroup G₂] [NonUnitalMulHyperring G₂]
    (I₁ : MulHyperideal G₁) (I₂ : MulHyperideal G₂) : MulHyperideal (G₁ × G₂) where
  toAddSubgroup := I₁.toAddSubgroup.prod I₂.toAddSubgroup
  hmul_left_subset' r _ hx _ hz :=
    ⟨I₁.hmul_left_subset r.1 hx.1 hz.1, I₂.hmul_left_subset r.2 hx.2 hz.2⟩
  hmul_right_subset' r hx _ hz :=
    ⟨I₁.hmul_right_subset r.1 hx.1 hz.1, I₂.hmul_right_subset r.2 hx.2 hz.2⟩

@[simp] theorem coe_prod [AddCommGroup G₁] [NonUnitalMulHyperring G₁]
    [AddCommGroup G₂] [NonUnitalMulHyperring G₂]
    (I₁ : MulHyperideal G₁) (I₂ : MulHyperideal G₂) :
    (I₁.prod I₂ : Set (G₁ × G₂)) = (I₁ : Set G₁) ×ˢ (I₂ : Set G₂) := rfl

@[simp, grind =] theorem mem_prod_iff [AddCommGroup G₁] [NonUnitalMulHyperring G₁]
    [AddCommGroup G₂] [NonUnitalMulHyperring G₂]
    {I₁ : MulHyperideal G₁} {I₂ : MulHyperideal G₂} {x : G₁ × G₂} :
    x ∈ I₁.prod I₂ ↔ x.1 ∈ I₁ ∧ x.2 ∈ I₂ := Iff.rfl

/-- Every hyperideal `A` of a unital product `G₁ × G₂` decomposes uniquely as
`(map fst A).prod (map snd A)`, giving an order isomorphism
`MulHyperideal G₁ × MulHyperideal G₂ ≃o MulHyperideal (G₁ × G₂)`. -/
@[expose] def prodOrderIso [AddCommGroup G₁] [One G₁] [MulHyperring G₁]
    [AddCommGroup G₂] [One G₂] [MulHyperring G₂] :
    MulHyperideal G₁ × MulHyperideal G₂ ≃o MulHyperideal (G₁ × G₂) where
  toFun p := p.1.prod p.2
  invFun A := (map MulHyperringHom.fst A, map MulHyperringHom.snd A)
  left_inv := fun ⟨I₁, I₂⟩ ↦ by
    refine _root_.Prod.ext (ext fun x₁ ↦ ?_) (ext fun x₂ ↦ ?_)
    · rw [mem_map_of_surjective MulHyperringHom.fst_surjective]
      exact ⟨fun ⟨p, hp, hp₁⟩ ↦ hp₁ ▸ hp.1, fun hx₁ ↦ ⟨(x₁, 0), ⟨hx₁, I₂.zero_mem⟩, rfl⟩⟩
    · rw [mem_map_of_surjective MulHyperringHom.snd_surjective]
      exact ⟨fun ⟨p, hp, hp₂⟩ ↦ hp₂ ▸ hp.2, fun hx₂ ↦ ⟨(0, x₂), ⟨I₁.zero_mem, hx₂⟩, rfl⟩⟩
  right_inv A := by
    refine ext fun ⟨x₁, x₂⟩ ↦ ?_
    rw [mem_prod_iff, mem_map_of_surjective MulHyperringHom.fst_surjective,
      mem_map_of_surjective MulHyperringHom.snd_surjective]
    refine ⟨?_, fun hA ↦ ⟨⟨(x₁, x₂), hA, rfl⟩, ⟨(x₁, x₂), hA, rfl⟩⟩⟩
    rintro ⟨⟨⟨u₁, y₂⟩, hyA, hu₁⟩, ⟨⟨y₁, u₂⟩, hxA, hu₂⟩⟩
    change u₁ = x₁ at hu₁; change u₂ = x₂ at hu₂; subst hu₁; subst hu₂
    rcases NonUnitalMulHyperring.hmul_nonempty (0 : G₂) y₂ with ⟨z₂, hz₂⟩
    have h₁ : (u₁, z₂) ∈ A :=
      A.hmul_left_subset (1, 0) hyA ⟨MulHyperring.mem_one_hmul u₁, hz₂⟩
    have h₂ : (0, z₂) ∈ A :=
      A.hmul_right_subset (1, y₂) A.zero_mem ⟨MulHyperring.zero_mem_hmul_one, hz₂⟩
    have hx₁0 : (u₁, 0) ∈ A := by
      simpa only [_root_.Prod.mk_sub_mk, sub_zero, sub_self] using A.sub_mem h₁ h₂
    rcases NonUnitalMulHyperring.hmul_nonempty (0 : G₁) y₁ with ⟨z₁, hz₁⟩
    have h₃ : (z₁, u₂) ∈ A :=
      A.hmul_left_subset (0, 1) hxA ⟨hz₁, MulHyperring.mem_one_hmul u₂⟩
    have h₄ : (z₁, 0) ∈ A :=
      A.hmul_right_subset (y₁, 1) A.zero_mem ⟨hz₁, MulHyperring.zero_mem_hmul_one⟩
    have h0x₂ : (0, u₂) ∈ A := by
      simpa only [_root_.Prod.mk_sub_mk, sub_self, sub_zero] using A.sub_mem h₃ h₄
    simpa only [_root_.Prod.mk_add_mk, add_zero, zero_add] using A.add_mem hx₁0 h0x₂
  map_rel_iff' {p _} :=
    ⟨fun h ↦ ⟨fun x₁ hx₁ ↦ (h (show (x₁, 0) ∈ p.1.prod p.2 from ⟨hx₁, p.2.zero_mem⟩)).1,
      fun x₂ hx₂ ↦ (h (show (0, x₂) ∈ p.1.prod p.2 from ⟨p.1.zero_mem, hx₂⟩)).2⟩,
     fun ⟨h₁, h₂⟩ _ hx ↦ ⟨h₁ hx.1, h₂ hx.2⟩⟩

/-- `I₁.prod I₂` is a `C`-hyperideal of `G₁ × G₂` if and only if both `I₁` and `I₂` are
`C`-hyperideals. -/
theorem isCHyperideal_prod_iff [AddCommGroup G₁] [NonUnitalMulHyperring G₁]
    [AddCommGroup G₂] [NonUnitalMulHyperring G₂]
    {I₁ : MulHyperideal G₁} {I₂ : MulHyperideal G₂} :
    (I₁.prod I₂).IsCHyperideal ↔ I₁.IsCHyperideal ∧ I₂.IsCHyperideal := by
  have mapSnd : ∀ xs : List G₁,
      (xs.map fun x₁ ↦ (x₁, (0 : G₂))).map _root_.Prod.snd =
        List.replicate xs.length (0 : G₂) :=
    fun xs ↦ by induction xs with
      | nil => rfl
      | cons _ _ ih => exact congrArg ((0 : G₂) :: ·) ih
  have mapFst : ∀ xs : List G₂,
      (xs.map fun x₂ ↦ ((0 : G₁), x₂)).map _root_.Prod.fst =
        List.replicate xs.length (0 : G₁) :=
    fun xs ↦ by induction xs with
      | nil => rfl
      | cons _ _ ih => exact congrArg ((0 : G₁) :: ·) ih
  refine ⟨fun h ↦ ⟨fun a₁ l₁ ⟨z₁, hz₁, hz₁I⟩ w₁ hw₁ ↦ ?_,
    fun a₂ l₂ ⟨z₂, hz₂, hz₂I⟩ w₂ hw₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ a l ⟨z, hz, hzI⟩ w hw ↦ ?_⟩
  · rcases NonUnitalMulHyperring.hmulList1_nonempty (0 : G₂) (List.replicate l₁.length 0) with
      ⟨z₂, hz₂⟩
    have hz₂I : z₂ ∈ I₂ := I₂.hmulList1_subset_of_mem (.inl I₂.zero_mem) hz₂
    let l : List (G₁ × G₂) := l₁.map fun x₁ ↦ (x₁, (0 : G₂))
    have hmap₁ : l.map _root_.Prod.fst = l₁ := by simp [l, Function.comp_def]
    have hmap₂ : l.map _root_.Prod.snd = List.replicate l₁.length (0 : G₂) := mapSnd l₁
    have hprod : hmulList1 (a₁, (0 : G₂)) l =
        hmulList1 a₁ l₁ ×ˢ hmulList1 (0 : G₂) (List.replicate l₁.length (0 : G₂)) := by
      simpa only [hmap₁, hmap₂] using Prod.hmulList1_prod (a₁, (0 : G₂)) l
    have hmem : (w₁, z₂) ∈ (I₁.prod I₂ : Set (G₁ × G₂)) :=
      h (a₁, 0) l ⟨(z₁, z₂), by rw [hprod]; exact ⟨hz₁, hz₂⟩, ⟨hz₁I, hz₂I⟩⟩
        (by rw [hprod]; exact ⟨hw₁, hz₂⟩)
    exact hmem.1
  · rcases NonUnitalMulHyperring.hmulList1_nonempty (0 : G₁) (List.replicate l₂.length 0) with
      ⟨z₁, hz₁⟩
    have hz₁I : z₁ ∈ I₁ := I₁.hmulList1_subset_of_mem (.inl I₁.zero_mem) hz₁
    let l : List (G₁ × G₂) := l₂.map fun x₂ ↦ ((0 : G₁), x₂)
    have hmap₁ : l.map _root_.Prod.fst = List.replicate l₂.length (0 : G₁) := mapFst l₂
    have hmap₂ : l.map _root_.Prod.snd = l₂ := by simp [l, Function.comp_def]
    have hprod : hmulList1 ((0 : G₁), a₂) l =
        hmulList1 (0 : G₁) (List.replicate l₂.length (0 : G₁)) ×ˢ hmulList1 a₂ l₂ := by
      simpa only [hmap₁, hmap₂] using Prod.hmulList1_prod ((0 : G₁), a₂) l
    have hmem : (z₁, w₂) ∈ (I₁.prod I₂ : Set (G₁ × G₂)) :=
      h (0, a₂) l ⟨(z₁, z₂), by rw [hprod]; exact ⟨hz₁, hz₂⟩, ⟨hz₁I, hz₂I⟩⟩
        (by rw [hprod]; exact ⟨hz₁, hw₂⟩)
    exact hmem.2
  · rw [Prod.hmulList1_prod] at hz hw
    exact ⟨h₁ a.1 (l.map _root_.Prod.fst) ⟨z.1, hz.1, hzI.1⟩ hw.1,
      h₂ a.2 (l.map _root_.Prod.snd) ⟨z.2, hz.2, hzI.2⟩ hw.2⟩

end ProdIdeals

end MulHyperideal

namespace RingMulHyper
variable {R : Type*}

/-- Every hyperideal of `RingMulHyper R` is a strong `C`-hyperideal because all finite
hyperproducts and their pointwise sums are singletons. -/
theorem isStrongCHyperideal [Ring R] (A : MulHyperideal (RingMulHyper R)) :
    A.IsStrongCHyperideal := by
  have sumSingle : ∀ terms : List (RingMulHyper R × List (RingMulHyper R)),
      ∃ u : RingMulHyper R, (terms.map fun p ↦ hmulList1 p.1 p.2).sum = {u} := fun terms ↦ by
    induction terms with
    | nil => exact ⟨0, rfl⟩
    | cons p _ ih =>
      obtain ⟨v, hv⟩ := ih
      refine ⟨⟨p.1.val * (p.2.map val).prod⟩ + v, ?_⟩
      rw [List.map_cons, List.sum_cons, hmulList1_eq_singleton, hv, Set.singleton_add_singleton]
  intro terms _ ⟨z, hz, hzA⟩
  obtain ⟨u, hu⟩ := sumSingle terms
  rw [hu] at hz ⊢
  rw [Set.mem_singleton_iff.mp hz] at hzA
  exact Set.singleton_subset_iff.mpr hzA

/-- Every hyperideal of `RingMulHyper R` is a `C`-hyperideal. -/
theorem isCHyperideal [Ring R] (A : MulHyperideal (RingMulHyper R)) : A.IsCHyperideal :=
  (isStrongCHyperideal A).isCHyperideal

/-- Order isomorphism between ring ideals `Ideal R` of a commutative ring `R` and hyperideals
`MulHyperideal (RingMulHyper R)`. -/
@[expose] def mulHyperidealOrderIso [CommRing R] : Ideal R ≃o MulHyperideal (RingMulHyper R) where
  toFun I := MulHyperideal.ofComm {x : RingMulHyper R | x.val ∈ I} I.zero_mem
    (fun ha hb ↦ I.sub_mem ha hb)
    (fun r {_} hx _ hz ↦ by
      rw [hmul_eq_singleton, Set.mem_singleton_iff] at hz
      subst hz; exact I.mul_mem_left r.val hx)
  invFun J :=
    { carrier := {r : R | (⟨r⟩ : RingMulHyper R) ∈ J}
      add_mem' := fun ha hb ↦ J.add_mem ha hb
      zero_mem' := J.zero_mem
      smul_mem' := fun r _ hx ↦ J.hmul_left_subset ⟨r⟩ hx (by simp) }
  left_inv _ := rfl
  right_inv _ := MulHyperideal.ext fun ⟨_⟩ ↦ Iff.rfl
  map_rel_iff' :=
    ⟨fun h r hr ↦ @h ⟨r⟩ hr,
     fun h _ hr ↦ h hr⟩

end RingMulHyper

end PaperLib.MulHyper
