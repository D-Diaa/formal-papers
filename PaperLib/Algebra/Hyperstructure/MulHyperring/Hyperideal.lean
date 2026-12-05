module

public import PaperLib.Algebra.Hyperstructure.MulHyperring.Constructions
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Order.GaloisConnection.Basic

/-!
# Multiplicative Subhyperrings, Hyperideals, `C`-Hyperideals, and Multiplicatively Closed Sets

This module (`PaperLib.Algebra.Hyperstructure.MulHyperring.Hyperideal`) develops subhyperrings,
one- and two-sided hyperideals, `C`-hyperideals, pure hyperideals, and multiplicatively closed
subsets in Rota's multiplicative hyperring hierarchy:

1. **Subhyperrings (`PaperLib.MulHyper.MulSubhyperring`)**: additive subgroups containing `1` and
   closed setwise under `PaperLib.MulHyper.HyperMul.hmul`, with induced `MulHyperring` /
   `CommMulHyperring` structures and canonical injective good homomorphism
   `PaperLib.MulHyper.MulSubhyperring.subtype`.
2. **One- and two-sided hyperideals and complete lattice (`PaperLib.MulHyper.LeftMulHyperideal`,
   `PaperLib.MulHyper.RightMulHyperideal`, `PaperLib.MulHyper.MulHyperideal`)**: left, right, and
   two-sided hyperabsorbing additive subgroups of a `NonUnitalMulHyperring`, forming a complete
   lattice in which `⊥ = sInf Set.univ` is the least hyperideal `⟨0⟩` (with carrier `{0}` under
   `[IsZeroAbsorbing G]`) and `(I ⊔ J).toAddSubgroup = I.toAddSubgroup ⊔ J.toAddSubgroup`.
3. **Span, hyperideal products, powers, and colon residuals**:
   `PaperLib.MulHyper.MulHyperideal.span`, explicit additive closure description of `span X` for
   nonempty `X` in `CommMulHyperring`, associative hyperideal multiplication (`Semigroup`,
   `Monoid`, `CommMonoid` with `1 = ⊤`), `span_mul_span`, `span_pow`, and bilateral/commutative
   colon hyperideals (`lcolon`, `rcolon`, `colon`, `colonElem`).
4. **`C`-hyperideals, strong `C`-hyperideals, pure hyperideals, and MCS**: `IsCHyperideal`
   (closed under `sInf` and colon residuals), `IsStrongCHyperideal`, `pureCore`, `IsPure`,
   `IsMulClosedSubset`, and `mulClosedSaturation`.

## Main declarations
- `PaperLib.MulHyper.MulSubhyperring`, `PaperLib.MulHyper.MulSubhyperring.subtype`: unital
  subhyperrings and inclusion.
- `PaperLib.MulHyper.LeftMulHyperideal`, `PaperLib.MulHyper.RightMulHyperideal`,
  `PaperLib.MulHyper.MulHyperideal`, `PaperLib.MulHyper.MulHyperideal.ofComm`,
  `PaperLib.MulHyper.MulHyperideal.instCompleteLattice`: one-sided and two-sided hyperideals and
  complete lattice structure.
- `PaperLib.MulHyper.MulHyperideal.span`, `PaperLib.MulHyper.MulHyperideal.giSpan`,
  `PaperLib.MulHyper.MulHyperideal.colon`, `PaperLib.MulHyper.MulHyperideal.colonElem`: generated
  hyperideals, hyperideal products/powers, and colon hyperideals.
- `PaperLib.MulHyper.MulHyperideal.IsCHyperideal`,
  `PaperLib.MulHyper.MulHyperideal.IsStrongCHyperideal`,
  `PaperLib.MulHyper.MulHyperideal.pureCore`, `PaperLib.MulHyper.MulHyperideal.IsPure`,
  `PaperLib.MulHyper.IsMulClosedSubset`, `PaperLib.MulHyper.mulClosedSaturation`: `C`-hyperideals,
  purity, and multiplicatively closed subsets.
-/

public section

open scoped Pointwise

namespace PaperLib.MulHyper

/-! ### Section 1: Multiplicative Subhyperrings (`MulSubhyperring`) -/

/-- A unital multiplicative subhyperring of `H`: an additive subgroup containing `1` and closed
setwise under binary hypermultiplication `HyperMul.hmul`. -/
structure MulSubhyperring (H : Type*) [AddCommGroup H] [One H] [MulHyperring H]
    extends AddSubgroup H where
  /-- Membership of the multiplicative hyperidentity `1`. -/
  one_mem' : (1 : H) ∈ carrier
  /-- Setwise closure under binary hypermultiplication. -/
  hmul_subset' : ∀ {a b : H}, a ∈ carrier → b ∈ carrier → HyperMul.hmul a b ⊆ carrier

namespace MulSubhyperring
variable {H : Type*} [AddCommGroup H] [One H] [MulHyperring H] {S : MulSubhyperring H} {x a b : H}

/-- `SetLike` coercion from `MulSubhyperring H` to `Set H`. -/
instance instSetLike : SetLike (MulSubhyperring H) H where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr; exact SetLike.coe_injective h

/-- Extensionality for `MulSubhyperring H` via membership. -/
@[ext] theorem ext {S₁ S₂ : MulSubhyperring H} (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

/-- `AddSubgroupClass` instance for `MulSubhyperring H`. -/
instance instAddSubgroupClass : AddSubgroupClass (MulSubhyperring H) H where
  add_mem {S} := S.add_mem'
  zero_mem {S} := S.zero_mem'
  neg_mem {S} := S.neg_mem'

/-- `OneMemClass` instance for `MulSubhyperring H`. -/
instance instOneMemClass : OneMemClass (MulSubhyperring H) H where
  one_mem {S} := S.one_mem'

/-- Partial order on `MulSubhyperring H` by subset inclusion. -/
instance instPartialOrder : PartialOrder (MulSubhyperring H) := PartialOrder.ofSetLike _

/-- Top multiplicative subhyperring `⊤` with carrier `Set.univ`. -/
instance instTop : Top (MulSubhyperring H) where
  top := ⟨⊤, trivial, fun _ _ _ _ ↦ trivial⟩

@[simp] theorem coe_top : ((⊤ : MulSubhyperring H) : Set H) = Set.univ := rfl

@[simp, grind =] theorem mem_toAddSubgroup : x ∈ S.toAddSubgroup ↔ x ∈ S := Iff.rfl

/-- Hyperproduct of elements of `S : MulSubhyperring H` stays inside `S`. -/
theorem hmul_subset (S : MulSubhyperring H) (ha : a ∈ S) (hb : b ∈ S) :
    HyperMul.hmul a b ⊆ (S : Set H) := S.hmul_subset' ha hb

/-- Additive abelian group structure on `↥S` inherited from `S.toAddSubgroup`. -/
instance instAddCommGroup (S : MulSubhyperring H) : AddCommGroup S :=
  inferInstanceAs (AddCommGroup S.toAddSubgroup)

/-- Multiplicative hyperidentity `⟨1, S.one_mem'⟩` on `↥S`. -/
instance instOne (S : MulSubhyperring H) : One S := ⟨⟨1, S.one_mem'⟩⟩

@[simp] theorem coe_one (S : MulSubhyperring H) : ((1 : S) : H) = 1 := rfl

@[simp] theorem coe_zero (S : MulSubhyperring H) : ((0 : S) : H) = 0 := rfl

/-- Restricted hypermultiplication on `↥S` for `S : MulSubhyperring H`. -/
instance instHyperMul (S : MulSubhyperring H) : HyperMul S where
  hmul x y := {z : S | (z : H) ∈ HyperMul.hmul (x : H) (y : H)}

@[simp, grind =] theorem mem_hmul_subtype_iff {x y z : S} :
    z ∈ HyperMul.hmul x y ↔ (z : H) ∈ HyperMul.hmul (x : H) (y : H) := Iff.rfl

/-- Induced `NonUnitalMulHyperring` structure on `↥S`. -/
instance instNonUnitalMulHyperring (S : MulSubhyperring H) : NonUnitalMulHyperring S where
  hmul_nonempty x y :=
    let ⟨w, hw⟩ := NonUnitalMulHyperring.hmul_nonempty (x : H) (y : H)
    ⟨⟨w, S.hmul_subset x.2 y.2 hw⟩, hw⟩
  hmul_assoc x y z := by
    ext w; simp only [mem_hmulRight_iff, mem_hmulLeft_iff, mem_hmul_subtype_iff]
    have hL : (∃ u : S, (u : H) ∈ HyperMul.hmul x.1 y.1 ∧ w.1 ∈ HyperMul.hmul u.1 z.1) ↔
        w.1 ∈ hmulRight (HyperMul.hmul x.1 y.1) z.1 :=
      ⟨fun ⟨u, hu, hw⟩ ↦ mem_hmulRight_iff.mpr ⟨u.1, hu, hw⟩,
       fun h ↦ let ⟨u, hu, hw⟩ := mem_hmulRight_iff.mp h; ⟨⟨u, S.hmul_subset x.2 y.2 hu⟩, hu, hw⟩⟩
    have hR : (∃ v : S, (v : H) ∈ HyperMul.hmul y.1 z.1 ∧ w.1 ∈ HyperMul.hmul x.1 v.1) ↔
        w.1 ∈ hmulLeft x.1 (HyperMul.hmul y.1 z.1) :=
      ⟨fun ⟨v, hv, hw⟩ ↦ mem_hmulLeft_iff.mpr ⟨v.1, hv, hw⟩,
       fun h ↦ let ⟨v, hv, hw⟩ := mem_hmulLeft_iff.mp h; ⟨⟨v, S.hmul_subset y.2 z.2 hv⟩, hv, hw⟩⟩
    rw [hL, hR, NonUnitalMulHyperring.hmul_assoc]
  neg_hmul x y := by ext w; simp [NonUnitalMulHyperring.neg_hmul]
  hmul_neg x y := by ext w; simp [NonUnitalMulHyperring.hmul_neg]
  add_hmul_subset x y z w hw := by
    rcases NonUnitalMulHyperring.add_hmul_subset x.1 y.1 z.1 hw with ⟨u, hu, v, hv, huv⟩
    exact ⟨⟨u, S.hmul_subset y.2 x.2 hu⟩, hu, ⟨v, S.hmul_subset z.2 x.2 hv⟩, hv, Subtype.ext huv⟩
  hmul_add_subset x y z w hw := by
    rcases NonUnitalMulHyperring.hmul_add_subset x.1 y.1 z.1 hw with ⟨u, hu, v, hv, huv⟩
    exact ⟨⟨u, S.hmul_subset x.2 y.2 hu⟩, hu, ⟨v, S.hmul_subset x.2 z.2 hv⟩, hv, Subtype.ext huv⟩

/-- Induced `IsZeroAbsorbing` structure on `↥S` when `H` is zero-absorbing. -/
instance instIsZeroAbsorbing [IsZeroAbsorbing H] (S : MulSubhyperring H) : IsZeroAbsorbing S where
  zero_hmul x := Set.Subset.antisymm
    (fun w hw ↦ Subtype.ext (Set.mem_singleton_iff.mp
      (IsZeroAbsorbing.zero_hmul (x : H) ▸ (mem_hmul_subtype_iff.mp hw))))
    (fun w hw ↦ by
      rw [Set.mem_singleton_iff.mp hw, mem_hmul_subtype_iff, coe_zero]
      exact zero_mem_zero_hmul (x : H))
  hmul_zero x := Set.Subset.antisymm
    (fun w hw ↦ Subtype.ext (Set.mem_singleton_iff.mp
      (IsZeroAbsorbing.hmul_zero (x : H) ▸ (mem_hmul_subtype_iff.mp hw))))
    (fun w hw ↦ by
      rw [Set.mem_singleton_iff.mp hw, mem_hmul_subtype_iff, coe_zero]
      exact zero_mem_hmul_zero (x : H))

/-- Induced unital `MulHyperring` structure on `↥S`. -/
instance instMulHyperring (S : MulSubhyperring H) : MulHyperring S where
  mem_one_hmul x := MulHyperring.mem_one_hmul x.1
  mem_hmul_one x := MulHyperring.mem_hmul_one x.1

/-- Induced `CommMulHyperring` structure on `↥S` when `H` is commutative. -/
instance instCommMulHyperring {C : Type*} [AddCommGroup C] [One C] [CommMulHyperring C]
    (S : MulSubhyperring C) : CommMulHyperring S where
  hmul_comm x y := by ext w; simp [CommMulHyperring.hmul_comm]

/-- Canonical injective good homomorphism `↥S → H` embedding a subhyperring into `H`. -/
@[expose] def subtype (S : MulSubhyperring H) : MulHyperringHom S H where
  toAddMonoidHom := S.toAddSubgroup.subtype
  map_hmul' x y := Set.Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hz) fun w hw ↦
    ⟨⟨w, S.hmul_subset x.2 y.2 hw⟩, hw, rfl⟩
  map_one' := rfl

@[simp, grind =] theorem subtype_apply (S : MulSubhyperring H) (x : S) : S.subtype x = x.1 := rfl

theorem subtype_injective (S : MulSubhyperring H) : Function.Injective S.subtype :=
  Subtype.val_injective

end MulSubhyperring

/-! ### Section 2: One- and Two-Sided Hyperideals and Complete Lattice -/

/-- A left hyperideal of a `NonUnitalMulHyperring G`: an additive subgroup `L ≤ G` absorbing
left hypermultiplication (`r ∘ x ⊆ L` for all `x ∈ L` and `r : G`). -/
structure LeftMulHyperideal (G : Type*) [AddCommGroup G] [NonUnitalMulHyperring G]
    extends AddSubgroup G where
  /-- Left hypermultiplicative absorption `x ∈ carrier → r ∘ x ⊆ carrier`. -/
  hmul_left_subset' : ∀ (r : G) {x : G}, x ∈ carrier → HyperMul.hmul r x ⊆ carrier

namespace LeftMulHyperideal
variable {G : Type*} [AddCommGroup G] [NonUnitalMulHyperring G]

instance instSetLike : SetLike (LeftMulHyperideal G) G where
  coe L := L.carrier
  coe_injective L₁ L₂ h := by cases L₁; cases L₂; congr; exact SetLike.coe_injective h

@[ext] theorem ext {L₁ L₂ : LeftMulHyperideal G} (h : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : L₁ = L₂ :=
  SetLike.ext h

instance instAddSubgroupClass : AddSubgroupClass (LeftMulHyperideal G) G where
  add_mem {L} := L.add_mem'
  zero_mem {L} := L.zero_mem'
  neg_mem {L} := L.neg_mem'

instance instPartialOrder : PartialOrder (LeftMulHyperideal G) := PartialOrder.ofSetLike _

theorem hmul_left_subset (L : LeftMulHyperideal G) (r : G) {x : G} (hx : x ∈ L) :
    HyperMul.hmul r x ⊆ (L : Set G) := L.hmul_left_subset' r hx

end LeftMulHyperideal

/-- A right hyperideal of a `NonUnitalMulHyperring G`: an additive subgroup `R ≤ G` absorbing
right hypermultiplication (`x ∘ r ⊆ R` for all `x ∈ R` and `r : G`). -/
structure RightMulHyperideal (G : Type*) [AddCommGroup G] [NonUnitalMulHyperring G]
    extends AddSubgroup G where
  /-- Right hypermultiplicative absorption `x ∈ carrier → x ∘ r ⊆ carrier`. -/
  hmul_right_subset' : ∀ {x : G} (r : G), x ∈ carrier → HyperMul.hmul x r ⊆ carrier

namespace RightMulHyperideal
variable {G : Type*} [AddCommGroup G] [NonUnitalMulHyperring G]

instance instSetLike : SetLike (RightMulHyperideal G) G where
  coe R := R.carrier
  coe_injective R₁ R₂ h := by cases R₁; cases R₂; congr; exact SetLike.coe_injective h

@[ext] theorem ext {R₁ R₂ : RightMulHyperideal G} (h : ∀ x, x ∈ R₁ ↔ x ∈ R₂) : R₁ = R₂ :=
  SetLike.ext h

instance instAddSubgroupClass : AddSubgroupClass (RightMulHyperideal G) G where
  add_mem {R} := R.add_mem'
  zero_mem {R} := R.zero_mem'
  neg_mem {R} := R.neg_mem'

instance instPartialOrder : PartialOrder (RightMulHyperideal G) := PartialOrder.ofSetLike _

theorem hmul_right_subset (R : RightMulHyperideal G) {x : G} (r : G) (hx : x ∈ R) :
    HyperMul.hmul x r ⊆ (R : Set G) := R.hmul_right_subset' r hx

end RightMulHyperideal

/-- A two-sided hyperideal of a `NonUnitalMulHyperring G`: an additive subgroup `I ≤ G` absorbing
hypermultiplication on both sides (`r ∘ x ⊆ I` and `x ∘ r ⊆ I` for all `x ∈ I` and `r : G`). -/
structure MulHyperideal (G : Type*) [AddCommGroup G] [NonUnitalMulHyperring G]
    extends AddSubgroup G where
  /-- Left hypermultiplicative absorption `x ∈ carrier → r ∘ x ⊆ carrier`. -/
  hmul_left_subset' : ∀ (r : G) {x : G}, x ∈ carrier → HyperMul.hmul r x ⊆ carrier
  /-- Right hypermultiplicative absorption `x ∈ carrier → x ∘ r ⊆ carrier`. -/
  hmul_right_subset' : ∀ {x : G} (r : G), x ∈ carrier → HyperMul.hmul x r ⊆ carrier

namespace MulHyperideal
section Lattice
variable {G : Type*} [AddCommGroup G] [NonUnitalMulHyperring G]
  {I J K : MulHyperideal G} {x : G}

/-- `SetLike` coercion from `MulHyperideal G` to `Set G`. -/
instance instSetLike : SetLike (MulHyperideal G) G where
  coe I := I.carrier
  coe_injective I₁ I₂ h := by cases I₁; cases I₂; congr; exact SetLike.coe_injective h

/-- Extensionality for `MulHyperideal G` via element membership. -/
@[ext] theorem ext {I₁ I₂ : MulHyperideal G} (h : ∀ x, x ∈ I₁ ↔ x ∈ I₂) : I₁ = I₂ :=
  SetLike.ext h

/-- `AddSubgroupClass` instance for `MulHyperideal G`. -/
instance instAddSubgroupClass : AddSubgroupClass (MulHyperideal G) G where
  add_mem {I} := I.add_mem'
  zero_mem {I} := I.zero_mem'
  neg_mem {I} := I.neg_mem'

@[grind =] theorem mem_carrier : x ∈ I.carrier ↔ x ∈ I := Iff.rfl

@[simp, grind =] theorem mem_toAddSubgroup : x ∈ I.toAddSubgroup ↔ x ∈ I := Iff.rfl

@[simp] theorem coe_toAddSubgroup (I : MulHyperideal G) :
    (I.toAddSubgroup : Set G) = (I : Set G) := rfl

theorem toAddSubgroup_injective :
    Function.Injective (MulHyperideal.toAddSubgroup (G := G)) := fun _ _ h ↦
  SetLike.coe_injective (congrArg (SetLike.coe (A := AddSubgroup G)) h)

/-- Forgetful view of a two-sided hyperideal as a `LeftMulHyperideal`. -/
@[expose] def toLeft (I : MulHyperideal G) : LeftMulHyperideal G where
  toAddSubgroup := I.toAddSubgroup
  hmul_left_subset' := I.hmul_left_subset'

/-- Forgetful view of a two-sided hyperideal as a `RightMulHyperideal`. -/
@[expose] def toRight (I : MulHyperideal G) : RightMulHyperideal G where
  toAddSubgroup := I.toAddSubgroup
  hmul_right_subset' := I.hmul_right_subset'

/-- Assemble a two-sided `MulHyperideal` from coinciding left and right hyperideals. -/
@[expose] def ofLeftRight (L : LeftMulHyperideal G) (R : RightMulHyperideal G)
    (h : (L : Set G) = (R : Set G)) : MulHyperideal G where
  toAddSubgroup := L.toAddSubgroup
  hmul_left_subset' := L.hmul_left_subset'
  hmul_right_subset' {x} r hx :=
    (R.hmul_right_subset r (h.subset (show x ∈ (L : Set G) from hx))).trans h.symm.subset

theorem zero_mem (I : MulHyperideal G) : (0 : G) ∈ I := I.zero_mem'

theorem add_mem (I : MulHyperideal G) {a b : G} (ha : a ∈ I) (hb : b ∈ I) : a + b ∈ I :=
  I.add_mem' ha hb

theorem neg_mem (I : MulHyperideal G) {a : G} (ha : a ∈ I) : -a ∈ I := I.neg_mem' ha

theorem sub_mem (I : MulHyperideal G) {a b : G} (ha : a ∈ I) (hb : b ∈ I) : a - b ∈ I :=
  _root_.sub_mem ha hb

/-- Left absorption `x ∈ I → r ∘ x ⊆ I`. -/
theorem hmul_left_subset (I : MulHyperideal G) (r : G) (hx : x ∈ I) :
    HyperMul.hmul r x ⊆ (I : Set G) := I.hmul_left_subset' r hx

/-- Right absorption `x ∈ I → x ∘ r ⊆ I`. -/
theorem hmul_right_subset (I : MulHyperideal G) (r : G) (hx : x ∈ I) :
    HyperMul.hmul x r ⊆ (I : Set G) := I.hmul_right_subset' r hx

theorem hmul_zero_right_subset (I : MulHyperideal G) (r : G) :
    HyperMul.hmul r 0 ⊆ (I : Set G) := I.hmul_left_subset r I.zero_mem

theorem zero_hmul_left_subset (I : MulHyperideal G) (r : G) :
    HyperMul.hmul 0 r ⊆ (I : Set G) := I.hmul_right_subset r I.zero_mem

/-- Setwise left absorption `B ⊆ I → hmulSet A B ⊆ I`. -/
theorem hmulSet_left_subset (I : MulHyperideal G) (A : Set G) {B : Set G} (hB : B ⊆ I) :
    hmulSet A B ⊆ (I : Set G) := fun _ hz ↦
  let ⟨r, _, _, hb, hz⟩ := mem_hmulSet_iff.mp hz; I.hmul_left_subset r (hB hb) hz

/-- Setwise right absorption `A ⊆ I → hmulSet A B ⊆ I`. -/
theorem hmulSet_right_subset (I : MulHyperideal G) {A : Set G} (hA : A ⊆ I) (B : Set G) :
    hmulSet A B ⊆ (I : Set G) := fun _ hz ↦
  let ⟨_, ha, r, _, hz⟩ := mem_hmulSet_iff.mp hz; I.hmul_right_subset r (hA ha) hz

theorem hmulLeft_subset (I : MulHyperideal G) (r : G) {B : Set G} (hB : B ⊆ I) :
    hmulLeft r B ⊆ (I : Set G) := by
  rw [← hmulSet_singleton_left]; exact I.hmulSet_left_subset {r} hB

theorem hmulRight_subset (I : MulHyperideal G) {A : Set G} (hA : A ⊆ I) (r : G) :
    hmulRight A r ⊆ (I : Set G) := by
  rw [← hmulSet_singleton_right]; exact I.hmulSet_right_subset hA {r}

theorem sub_self_subset (I : MulHyperideal G) : (I : Set G) - (I : Set G) ⊆ (I : Set G) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩; exact I.sub_mem ha hb

theorem add_self_subset (I : MulHyperideal G) : (I : Set G) + (I : Set G) ⊆ (I : Set G) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩; exact I.add_mem ha hb

/-- If at least one factor in `a :: l` belongs to `I`, then `hmulList1 a l ⊆ I`. -/
theorem hmulList1_subset_of_mem (I : MulHyperideal G) {a : G} {l : List G}
    (h : a ∈ I ∨ ∃ b ∈ l, b ∈ I) : hmulList1 a l ⊆ (I : Set G) := by
  induction l generalizing a with
  | nil =>
    rcases h with ha | ⟨_, hmem, _⟩
    · exact Set.singleton_subset_iff.mpr ha
    · cases hmem
  | cons b xs ih =>
    rw [hmulList1_cons]
    rcases h with ha | ⟨c, hc, hcI⟩
    · rw [← hmulSet_singleton_left]
      exact I.hmulSet_right_subset (Set.singleton_subset_iff.mpr ha) _
    · rcases List.mem_cons.mp hc with rfl | hcxs
      · exact I.hmulLeft_subset a (ih (.inl hcI))
      · exact I.hmulLeft_subset a (ih (.inr ⟨c, hcxs, hcI⟩))

/-- Intersection of an arbitrary set of hyperideals as a `MulHyperideal G`. -/
@[expose] def sInfAux (𝒮 : Set (MulHyperideal G)) : MulHyperideal G where
  carrier := ⋂ I ∈ 𝒮, (I : Set G)
  zero_mem' := Set.mem_iInter₂.mpr fun I _ ↦ I.zero_mem
  add_mem' ha hb := Set.mem_iInter₂.mpr fun I hI ↦
    I.add_mem (Set.mem_iInter₂.mp ha I hI) (Set.mem_iInter₂.mp hb I hI)
  neg_mem' ha := Set.mem_iInter₂.mpr fun I hI ↦ I.neg_mem (Set.mem_iInter₂.mp ha I hI)
  hmul_left_subset' r _ hx _ hz := Set.mem_iInter₂.mpr fun I hI ↦
    I.hmul_left_subset r (Set.mem_iInter₂.mp hx I hI) hz
  hmul_right_subset' r hx _ hz := Set.mem_iInter₂.mpr fun I hI ↦
    I.hmul_right_subset r (Set.mem_iInter₂.mp hx I hI) hz

/-- Binary supremum of two hyperideals, with underlying additive subgroup
`I.toAddSubgroup ⊔ J.toAddSubgroup`. -/
@[expose] def supAux (I J : MulHyperideal G) : MulHyperideal G where
  toAddSubgroup := I.toAddSubgroup ⊔ J.toAddSubgroup
  hmul_left_subset' r {_} hx _ hz := by
    rcases AddSubgroup.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    rcases NonUnitalMulHyperring.hmul_add_subset r a b hz with ⟨u, hu, v, hv, rfl⟩
    exact AddSubgroup.mem_sup.mpr
      ⟨u, I.hmul_left_subset r ha hu, v, J.hmul_left_subset r hb hv, rfl⟩
  hmul_right_subset' {_} r hx _ hz := by
    rcases AddSubgroup.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    rcases NonUnitalMulHyperring.add_hmul_subset r a b hz with ⟨u, hu, v, hv, rfl⟩
    exact AddSubgroup.mem_sup.mpr
      ⟨u, I.hmul_right_subset r ha hu, v, J.hmul_right_subset r hb hv, rfl⟩

/-- Complete lattice structure on `MulHyperideal G`, with `⊤` having carrier `Set.univ`, `sInf`
given by intersection, `⊥ = sInf Set.univ` equal to the least hyperideal `⟨0⟩`, and `I ⊔ J` given
by `I.toAddSubgroup ⊔ J.toAddSubgroup`. -/
instance instCompleteLattice : CompleteLattice (MulHyperideal G) where
  __ := PartialOrder.ofSetLike (MulHyperideal G)
  top := ⟨⊤, fun _ {_} _ ↦ Set.subset_univ _, fun _ _ ↦ Set.subset_univ _⟩
  le_top _ _ _ := trivial
  bot := sInfAux Set.univ
  bot_le I _ hx := Set.mem_iInter₂.mp hx I trivial
  inf I J := ⟨I.toAddSubgroup ⊓ J.toAddSubgroup,
    fun r _ hx _ hz ↦ ⟨I.hmul_left_subset r hx.1 hz, J.hmul_left_subset r hx.2 hz⟩,
    fun r hx _ hz ↦ ⟨I.hmul_right_subset r hx.1 hz, J.hmul_right_subset r hx.2 hz⟩⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  sup := supAux
  le_sup_left I J := (le_sup_left : I.toAddSubgroup ≤ I.toAddSubgroup ⊔ J.toAddSubgroup)
  le_sup_right I J := (le_sup_right : J.toAddSubgroup ≤ I.toAddSubgroup ⊔ J.toAddSubgroup)
  sup_le I J K h₁ h₂ := (sup_le h₁ h₂ : I.toAddSubgroup ⊔ J.toAddSubgroup ≤ K.toAddSubgroup)
  sInf := sInfAux
  isGLB_sInf _ := ⟨fun I hI _ hx ↦ Set.mem_iInter₂.mp hx I hI,
    fun _ hM _ hx ↦ Set.mem_iInter₂.mpr fun _ hI ↦ hM hI hx⟩
  sSup 𝒮 := sInfAux {K : MulHyperideal G | ∀ I ∈ 𝒮, I ≤ K}
  isLUB_sSup _ := ⟨fun _ hI _ hx ↦ Set.mem_iInter₂.mpr fun _ hK ↦ hK _ hI hx,
    fun K hK _ hx ↦ Set.mem_iInter₂.mp hx K hK⟩

/-- Additive cancellation in hyperproducts: if `a ∈ I`, `I ≤ J`, and `hmul t (a + v) ⊆ J`, then
`hmul t v ⊆ J`. -/
theorem hmul_right_of_add_subset {t a v : G} (ha : a ∈ I) (hIJ : I ≤ J)
    (h : HyperMul.hmul t (a + v) ⊆ (J : Set G)) : HyperMul.hmul t v ⊆ (J : Set G) := by
  have heq : v = a + v - a := (add_sub_cancel_left a v).symm
  rw [heq]
  exact (NonUnitalMulHyperring.hmul_sub_subset t (a + v) a).trans
    ((Set.sub_subset_sub h (J.hmul_left_subset t (hIJ ha))).trans J.sub_self_subset)

/-- Left additive cancellation in hyperproducts: if `a ∈ I`, `I ≤ J`, and `hmul (a + v) t ⊆ J`,
then `hmul v t ⊆ J`. -/
theorem hmul_left_of_add_subset {t a v : G} (ha : a ∈ I) (hIJ : I ≤ J)
    (h : HyperMul.hmul (a + v) t ⊆ (J : Set G)) : HyperMul.hmul v t ⊆ (J : Set G) := by
  have heq : v = a + v - a := (add_sub_cancel_left a v).symm
  rw [heq]
  exact (NonUnitalMulHyperring.sub_hmul_subset t (a + v) a).trans
    ((Set.sub_subset_sub h (J.hmul_right_subset t (hIJ ha))).trans J.sub_self_subset)

@[simp] theorem coe_top : ((⊤ : MulHyperideal G) : Set G) = Set.univ := rfl

@[simp] theorem mem_top (x : G) : x ∈ (⊤ : MulHyperideal G) := trivial

@[simp] theorem coe_inf (I J : MulHyperideal G) :
    ((I ⊓ J : MulHyperideal G) : Set G) = (I : Set G) ∩ J := rfl

@[simp, grind =] theorem mem_inf : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

@[simp] theorem coe_sInf (𝒮 : Set (MulHyperideal G)) :
    ((sInf 𝒮 : MulHyperideal G) : Set G) = ⋂ I ∈ 𝒮, (I : Set G) := rfl

@[simp, grind =] theorem mem_sInf {𝒮 : Set (MulHyperideal G)} :
    x ∈ sInf 𝒮 ↔ ∀ I ∈ 𝒮, x ∈ I := by rw [← SetLike.mem_coe, coe_sInf]; simp

@[simp] theorem coe_iInf {ι : Sort*} (I : ι → MulHyperideal G) :
    ((⨅ i, I i : MulHyperideal G) : Set G) = ⋂ i, (I i : Set G) := by ext y; simp [iInf]

@[simp, grind =] theorem mem_iInf {ι : Sort*} {I : ι → MulHyperideal G} :
    x ∈ ⨅ i, I i ↔ ∀ i, x ∈ I i := by rw [← SetLike.mem_coe, coe_iInf, Set.mem_iInter]; rfl

/-- Underlying additive subgroup of `I ⊔ J` is `I.toAddSubgroup ⊔ J.toAddSubgroup`. -/
@[simp] theorem toAddSubgroup_sup (I J : MulHyperideal G) :
    (I ⊔ J).toAddSubgroup = I.toAddSubgroup ⊔ J.toAddSubgroup := rfl

/-- Membership in `I ⊔ J` is witnessed by `a + b = x` with `a ∈ I` and `b ∈ J`. -/
theorem mem_sup : x ∈ I ⊔ J ↔ ∃ a ∈ I, ∃ b ∈ J, a + b = x := AddSubgroup.mem_sup

/-- Carrier of `I ⊔ J` equals the pointwise sum `(I : Set G) + (J : Set G)`. -/
@[simp] theorem coe_sup (I J : MulHyperideal G) :
    ((I ⊔ J : MulHyperideal G) : Set G) = (I : Set G) + (J : Set G) := by
  ext z; exact mem_sup

/-- When `G` is zero-absorbing, the bottom hyperideal `⊥` has carrier `{0}`. -/
@[simp] theorem coe_bot_of_isZeroAbsorbing [IsZeroAbsorbing G] :
    ((⊥ : MulHyperideal G) : Set G) = {0} := by
  let Z : MulHyperideal G :=
    { toAddSubgroup := ⊥
      hmul_left_subset' := fun r {x} hx ↦ by rw [AddSubgroup.mem_bot.mp hx, hmul_zero]; rfl
      hmul_right_subset' := fun {x} r hx ↦ by rw [AddSubgroup.mem_bot.mp hx, zero_hmul]; rfl }
  refine Set.Subset.antisymm (fun x hx ↦ ?_)
    (Set.singleton_subset_iff.mpr (⊥ : MulHyperideal G).zero_mem)
  exact (bot_le : (⊥ : MulHyperideal G) ≤ Z) hx

/-- When `G` is zero-absorbing, `x ∈ (⊥ : MulHyperideal G)` holds if and only if `x = 0`. -/
@[simp, grind =] theorem mem_bot_iff_of_isZeroAbsorbing [IsZeroAbsorbing G] :
    x ∈ (⊥ : MulHyperideal G) ↔ x = 0 := by
  rw [← SetLike.mem_coe, coe_bot_of_isZeroAbsorbing, Set.mem_singleton_iff]

end Lattice

section CommConstructors
variable {G : Type*} [AddCommGroup G] [One G] [CommMulHyperring G]

/-- Construct a `MulHyperideal G` on a `CommMulHyperring` from an `AddSubgroup G` closed under left
hypermultiplication. -/
@[expose] def ofAddSubgroupComm (H : AddSubgroup G)
    (hmul_left : ∀ (r : G) {x : G}, x ∈ H → HyperMul.hmul r x ⊆ H) : MulHyperideal G where
  toAddSubgroup := H
  hmul_left_subset' := hmul_left
  hmul_right_subset' {x} r hx := CommMulHyperring.hmul_comm x r ▸ hmul_left r hx

/-- Construct a `MulHyperideal G` on a `CommMulHyperring` from `0 ∈ S`, subtraction closure, and
left hypermultiplicative absorption. -/
@[expose] def ofComm (S : Set G) (h0 : (0 : G) ∈ S)
    (hsub : ∀ {a b : G}, a ∈ S → b ∈ S → a - b ∈ S)
    (hmul_left : ∀ (r : G) {x : G}, x ∈ S → HyperMul.hmul r x ⊆ S) : MulHyperideal G :=
  have hneg : ∀ {a : G}, a ∈ S → -a ∈ S := fun {a} ha ↦ zero_sub a ▸ hsub h0 ha
  ofAddSubgroupComm
    { carrier := S
      zero_mem' := h0
      add_mem' := fun {a b} ha hb ↦ sub_neg_eq_add a b ▸ hsub ha (hneg hb)
      neg_mem' := hneg }
    hmul_left

@[simp, grind =] theorem mem_ofComm {S : Set G} {h0 hsub hmul_left} {x : G} :
    x ∈ ofComm S h0 hsub hmul_left ↔ x ∈ S := Iff.rfl

end CommConstructors

/-! ### Section 3: Span, Products, Powers, and Colon Hyperideals -/

section SpanAndMul
variable {G : Type*} [AddCommGroup G] [NonUnitalMulHyperring G]
  {I J K : MulHyperideal G} {x : G}

/-- Hyperideal generated by an arbitrary subset `X ⊆ G`. -/
@[expose] def span (X : Set G) : MulHyperideal G := sInf {I : MulHyperideal G | X ⊆ I}

lemma span_def (X : Set G) : span X = sInf {I : MulHyperideal G | X ⊆ I} := rfl

theorem mem_span_iff {X : Set G} : x ∈ span X ↔ ∀ I : MulHyperideal G, X ⊆ I → x ∈ I := by
  rw [span_def, mem_sInf]; rfl

theorem subset_span {X : Set G} : X ⊆ (span X : Set G) := fun _ hx ↦
  mem_span_iff.mpr fun _ hI ↦ hI hx

@[simp] theorem span_le {X : Set G} : span X ≤ I ↔ X ⊆ (I : Set G) :=
  ⟨subset_span.trans, fun h _ hx ↦ mem_span_iff.mp hx I h⟩

theorem span_mono {X Y : Set G} (hXY : X ⊆ Y) : span X ≤ span Y :=
  span_le.mpr (hXY.trans subset_span)

/-- `MulHyperideal.span` forms a `GaloisInsertion` with the carrier coercion to `Set G`. -/
@[expose] def giSpan : GaloisInsertion (span (G := G)) (↑) :=
  ⟨fun X _ ↦ span X, fun _ _ ↦ span_le, fun _ ↦ subset_span, fun _ _ ↦ rfl⟩

@[simp] theorem span_empty : span (∅ : Set G) = ⊥ := giSpan.gc.l_bot

@[simp] theorem span_zero_eq_bot : span {(0 : G)} = ⊥ :=
  le_antisymm (span_le.mpr (Set.singleton_subset_iff.mpr (⊥ : MulHyperideal G).zero_mem)) bot_le

@[simp] theorem span_coe (I : MulHyperideal G) : span (I : Set G) = I := giSpan.l_u_eq I

theorem span_union (X Y : Set G) : span (X ∪ Y) = span X ⊔ span Y := giSpan.gc.l_sup

/-- Left residual hyperideal `{x : G | hmulLeft x K ⊆ L}` in a `NonUnitalMulHyperring`. -/
@[expose] def lcolon (L K : MulHyperideal G) : MulHyperideal G where
  carrier := {x : G | hmulLeft x (K : Set G) ⊆ (L : Set G)}
  zero_mem' := fun _ hz ↦
    let ⟨k, _, hzk⟩ := mem_hmulLeft_iff.mp hz; L.zero_hmul_left_subset k hzk
  add_mem' {a b} ha hb _ hz := by
    rcases mem_hmulLeft_iff.mp hz with ⟨k, hk, hzk⟩
    rcases NonUnitalMulHyperring.add_hmul_subset k a b hzk with ⟨u, hu, v, hv, rfl⟩
    exact L.add_mem (ha (mem_hmulLeft_iff.mpr ⟨k, hk, hu⟩))
      (hb (mem_hmulLeft_iff.mpr ⟨k, hk, hv⟩))
  neg_mem' {_} ha z hz := by
    rw [NonUnitalMulHyperring.neg_hmulLeft, Set.mem_neg] at hz
    exact neg_neg z ▸ L.neg_mem (ha hz)
  hmul_left_subset' r {a} ha z hz w hw := by
    rcases mem_hmulLeft_iff.mp hw with ⟨k, hk, hwk⟩
    have h1 : w ∈ hmulRight (HyperMul.hmul r a) k := mem_hmulRight_iff.mpr ⟨z, hz, hwk⟩
    rw [NonUnitalMulHyperring.hmul_assoc] at h1
    rcases mem_hmulLeft_iff.mp h1 with ⟨v, hv, hwv⟩
    exact L.hmul_left_subset r (ha (mem_hmulLeft_iff.mpr ⟨k, hk, hv⟩)) hwv
  hmul_right_subset' {a} r ha z hz w hw := by
    rcases mem_hmulLeft_iff.mp hw with ⟨k, hk, hwk⟩
    have h1 : w ∈ hmulRight (HyperMul.hmul a r) k := mem_hmulRight_iff.mpr ⟨z, hz, hwk⟩
    rw [NonUnitalMulHyperring.hmul_assoc] at h1
    rcases mem_hmulLeft_iff.mp h1 with ⟨v, hv, hwv⟩
    exact ha (mem_hmulLeft_iff.mpr ⟨v, K.hmul_left_subset r hk hv, hwv⟩)

/-- Right residual hyperideal `{y : G | hmulRight I y ⊆ L}` in a `NonUnitalMulHyperring`. -/
@[expose] def rcolon (L I : MulHyperideal G) : MulHyperideal G where
  carrier := {y : G | hmulRight (I : Set G) y ⊆ (L : Set G)}
  zero_mem' := fun _ hz ↦
    let ⟨i, _, hzi⟩ := mem_hmulRight_iff.mp hz; L.hmul_zero_right_subset i hzi
  add_mem' {a b} ha hb _ hz := by
    rcases mem_hmulRight_iff.mp hz with ⟨i, hi, hzi⟩
    rcases NonUnitalMulHyperring.hmul_add_subset i a b hzi with ⟨u, hu, v, hv, rfl⟩
    exact L.add_mem (ha (mem_hmulRight_iff.mpr ⟨i, hi, hu⟩))
      (hb (mem_hmulRight_iff.mpr ⟨i, hi, hv⟩))
  neg_mem' {_} ha z hz := by
    rw [NonUnitalMulHyperring.hmulRight_neg, Set.mem_neg] at hz
    exact neg_neg z ▸ L.neg_mem (ha hz)
  hmul_left_subset' r {a} ha z hz w hw := by
    rcases mem_hmulRight_iff.mp hw with ⟨i, hi, hwi⟩
    have h1 : w ∈ hmulLeft i (HyperMul.hmul r a) := mem_hmulLeft_iff.mpr ⟨z, hz, hwi⟩
    rw [← NonUnitalMulHyperring.hmul_assoc] at h1
    rcases mem_hmulRight_iff.mp h1 with ⟨u, hu, hwu⟩
    exact ha (mem_hmulRight_iff.mpr ⟨u, I.hmul_right_subset r hi hu, hwu⟩)
  hmul_right_subset' {a} r ha z hz w hw := by
    rcases mem_hmulRight_iff.mp hw with ⟨i, hi, hwi⟩
    have h1 : w ∈ hmulLeft i (HyperMul.hmul a r) := mem_hmulLeft_iff.mpr ⟨z, hz, hwi⟩
    rw [← NonUnitalMulHyperring.hmul_assoc] at h1
    rcases mem_hmulRight_iff.mp h1 with ⟨u, hu, hwu⟩
    exact L.hmul_right_subset r (ha (mem_hmulRight_iff.mpr ⟨i, hi, hu⟩)) hwu

/-- Product `I * J = span (hmulSet I J)` of two hyperideals. -/
instance instMul : Mul (MulHyperideal G) where
  mul I J := span (hmulSet (I : Set G) (J : Set G))

lemma mul_def (I J : MulHyperideal G) : I * J = span (hmulSet (I : Set G) (J : Set G)) := rfl

theorem hmulSet_subset_mul (I J : MulHyperideal G) :
    hmulSet (I : Set G) (J : Set G) ⊆ (I * J : Set G) := subset_span

theorem hmul_subset_mul {a b : G} (ha : a ∈ I) (hb : b ∈ J) :
    HyperMul.hmul a b ⊆ (I * J : Set G) :=
  (hmul_subset_hmulSet ha hb).trans (hmulSet_subset_mul I J)

@[simp] theorem mul_le_iff : I * J ≤ K ↔ hmulSet (I : Set G) (J : Set G) ⊆ (K : Set G) := span_le

theorem le_lcolon_iff {I K L : MulHyperideal G} : I ≤ lcolon L K ↔ I * K ≤ L := by
  rw [mul_le_iff]
  exact ⟨fun h _ hz ↦ let ⟨a, ha, k, hk, hzak⟩ := mem_hmulSet_iff.mp hz
      h ha (mem_hmulLeft_iff.mpr ⟨k, hk, hzak⟩),
    fun h a ha _ hz ↦ let ⟨k, hk, hzak⟩ := mem_hmulLeft_iff.mp hz
      h (mem_hmulSet_iff.mpr ⟨a, ha, k, hk, hzak⟩)⟩

theorem le_rcolon_iff {I K L : MulHyperideal G} : K ≤ rcolon L I ↔ I * K ≤ L := by
  rw [mul_le_iff]
  exact ⟨fun h _ hz ↦ let ⟨a, ha, k, hk, hzak⟩ := mem_hmulSet_iff.mp hz
      h hk (mem_hmulRight_iff.mpr ⟨a, ha, hzak⟩),
    fun h k hk _ hz ↦ let ⟨a, ha, hzak⟩ := mem_hmulRight_iff.mp hz
      h (mem_hmulSet_iff.mpr ⟨a, ha, k, hk, hzak⟩)⟩

theorem mul_le_left : I * J ≤ I := mul_le_iff.mpr (I.hmulSet_right_subset Set.Subset.rfl _)

theorem mul_le_right : I * J ≤ J := mul_le_iff.mpr (J.hmulSet_left_subset _ Set.Subset.rfl)

theorem mul_le_inf : I * J ≤ I ⊓ J := le_inf mul_le_left mul_le_right

theorem mul_mono {I₁ I₂ J₁ J₂ : MulHyperideal G} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    I₁ * J₁ ≤ I₂ * J₂ :=
  mul_le_iff.mpr ((hmulSet_mono hI hJ).trans (hmulSet_subset_mul I₂ J₂))

/-- Associativity `(I * J) * K = I * (J * K)` of hyperideal multiplication. -/
instance instSemigroup : Semigroup (MulHyperideal G) where
  mul_assoc I J K := by
    refine le_antisymm ?_ ?_
    · rw [← le_lcolon_iff, mul_le_iff]
      intro u hu z hz
      rcases mem_hmulSet_iff.mp hu with ⟨a, ha, b, hb, huab⟩
      rcases mem_hmulLeft_iff.mp hz with ⟨c, hc, hzuc⟩
      have h1 : z ∈ hmulRight (HyperMul.hmul a b) c := mem_hmulRight_iff.mpr ⟨u, huab, hzuc⟩
      rw [NonUnitalMulHyperring.hmul_assoc] at h1
      rcases mem_hmulLeft_iff.mp h1 with ⟨v, hv, hzv⟩
      exact hmul_subset_mul ha (hmul_subset_mul hb hc hv) hzv
    · rw [← le_rcolon_iff, mul_le_iff]
      intro v hv z hz
      rcases mem_hmulSet_iff.mp hv with ⟨b, hb, c, hc, hvbc⟩
      rcases mem_hmulRight_iff.mp hz with ⟨a, ha, hza⟩
      have h1 : z ∈ hmulLeft a (HyperMul.hmul b c) := mem_hmulLeft_iff.mpr ⟨v, hvbc, hza⟩
      rw [← NonUnitalMulHyperring.hmul_assoc] at h1
      rcases mem_hmulRight_iff.mp h1 with ⟨u, hu, hzu⟩
      exact hmul_subset_mul (hmul_subset_mul ha hb hu) hc hzu

@[simp] theorem bot_mul (I : MulHyperideal G) : ⊥ * I = ⊥ := le_antisymm mul_le_left bot_le

@[simp] theorem mul_bot (I : MulHyperideal G) : I * ⊥ = ⊥ := le_antisymm mul_le_right bot_le

/-- Right distributivity `(I ⊔ J) * K = I * K ⊔ J * K` of hyperideal multiplication over `⊔`. -/
theorem sup_mul (I J K : MulHyperideal G) : (I ⊔ J) * K = I * K ⊔ J * K := by
  refine le_antisymm (mul_le_iff.mpr ?_) (sup_le (mul_mono le_sup_left le_rfl)
    (mul_mono le_sup_right le_rfl))
  rw [coe_sup, coe_sup]
  exact (NonUnitalMulHyperring.add_hmulSet_subset (I : Set G) (J : Set G) (K : Set G)).trans
    (Set.add_subset_add (hmulSet_subset_mul I K) (hmulSet_subset_mul J K))

/-- Left distributivity `I * (J ⊔ K) = I * J ⊔ I * K` of hyperideal multiplication over `⊔`. -/
theorem mul_sup (I J K : MulHyperideal G) : I * (J ⊔ K) = I * J ⊔ I * K := by
  refine le_antisymm (mul_le_iff.mpr ?_) (sup_le (mul_mono le_rfl le_sup_left)
    (mul_mono le_rfl le_sup_right))
  rw [coe_sup, coe_sup]
  exact (NonUnitalMulHyperring.hmulSet_add_subset (I : Set G) (J : Set G) (K : Set G)).trans
    (Set.add_subset_add (hmulSet_subset_mul I J) (hmulSet_subset_mul I K))

end SpanAndMul

section UnitalIdeals
variable {G : Type*} [AddCommGroup G] [One G] [MulHyperring G] {I : MulHyperideal G}

/-- Over a unital `MulHyperring`, `I = ⊤` if and only if `1 ∈ I`. -/
theorem eq_top_iff_one_mem : I = ⊤ ↔ (1 : G) ∈ I :=
  ⟨fun h ↦ h ▸ mem_top 1, fun h1 ↦ ext fun x ↦
    ⟨fun _ ↦ mem_top x, fun _ ↦ I.hmul_left_subset x h1 (MulHyperring.mem_hmul_one x)⟩⟩

theorem ne_top_iff_one_not_mem : I ≠ ⊤ ↔ (1 : G) ∉ I := eq_top_iff_one_mem.not

@[simp] theorem span_singleton_one : span ({(1 : G)} : Set G) = ⊤ :=
  eq_top_iff_one_mem.mpr (subset_span rfl)

theorem span_singleton_le_iff_mem {x : G} : span {x} ≤ I ↔ x ∈ I := by
  rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe]

/-- `1 : MulHyperideal G` is the top hyperideal `⊤`. -/
instance instOne : One (MulHyperideal G) := ⟨⊤⟩

theorem one_eq_top : (1 : MulHyperideal G) = ⊤ := rfl

@[simp] theorem top_mul (I : MulHyperideal G) : ⊤ * I = I :=
  le_antisymm mul_le_right fun _ hx ↦
    hmulSet_subset_mul ⊤ I (mem_hmulSet_iff.mpr ⟨1, mem_top 1, _, hx, MulHyperring.mem_one_hmul _⟩)

@[simp] theorem mul_top (I : MulHyperideal G) : I * ⊤ = I :=
  le_antisymm mul_le_left fun _ hx ↦
    hmulSet_subset_mul I ⊤ (mem_hmulSet_iff.mpr ⟨_, hx, 1, mem_top 1, MulHyperring.mem_hmul_one _⟩)

/-- `Monoid` structure on `MulHyperideal G` with `1 = ⊤`, giving `I ^ 0 = ⊤`, `I ^ 1 = I`, and
`I ^ 2 = I * I`. -/
instance instMonoid : Monoid (MulHyperideal G) where
  one_mul := top_mul
  mul_one := mul_top

@[simp] theorem pow_zero_eq_top (I : MulHyperideal G) : I ^ 0 = ⊤ := rfl

/-- Positive powers of a hyperideal satisfy `I ^ n ≤ I` (`0 < n`). -/
theorem pow_le_self {n : ℕ} (hn : 0 < n) : I ^ n ≤ I := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ _ => rw [pow_succ]; exact mul_le_right

/-- Setwise hyperpower `hpowSet I n` is contained in the `n`-th hyperideal power `I ^ n`. -/
theorem hpowSet_subset_pow (I : MulHyperideal G) :
    ∀ n : ℕ, hpowSet (I : Set G) n ⊆ ((I ^ n : MulHyperideal G) : Set G)
  | 0 => by rw [hpowSet_zero, pow_zero_eq_top, coe_top]; exact Set.subset_univ _
  | 1 => by rw [hpowSet_one, pow_one]
  | n + 2 => by
    rw [hpowSet_succ_succ, pow_succ']
    exact (hmulSet_mono Set.Subset.rfl (hpowSet_subset_pow I (n + 1))).trans
      (hmulSet_subset_mul I (I ^ (n + 1)))

theorem hpow_subset_pow {x : G} (hx : x ∈ I) (n : ℕ) :
    hpow x n ⊆ ((I ^ n : MulHyperideal G) : Set G) :=
  (hpow_subset_hpowSet hx n).trans (hpowSet_subset_pow I n)

theorem hpow_subset {x : G} (hx : x ∈ I) {n : ℕ} (hn : 0 < n) : hpow x n ⊆ (I : Set G) :=
  (hpow_subset_pow hx n).trans (pow_le_self hn)

end UnitalIdeals

section CommIdeals
variable {G : Type*} [AddCommGroup G] [One G] [CommMulHyperring G]

/-- `CommMonoid` structure on `MulHyperideal G` when `G` is a `CommMulHyperring`. -/
instance instCommMonoid : CommMonoid (MulHyperideal G) where
  mul_comm I J := by rw [mul_def, mul_def, CommMulHyperring.hmulSet_comm]

/-- Colon hyperideal `(A : B) = {x : G | hmulLeft x B ⊆ A}` in a `CommMulHyperring`. -/
@[expose] def colon (A B : MulHyperideal G) : MulHyperideal G := lcolon A B

@[simp, grind =] theorem mem_colon_iff {A B : MulHyperideal G} {x : G} :
    x ∈ colon A B ↔ hmulLeft x (B : Set G) ⊆ (A : Set G) := Iff.rfl

/-- Galois residuation `C ≤ colon A B ↔ C * B ≤ A`. -/
theorem le_colon_iff {A B C : MulHyperideal G} : C ≤ colon A B ↔ C * B ≤ A := le_lcolon_iff

theorem self_le_colon (A B : MulHyperideal G) : A ≤ colon A B := le_colon_iff.mpr mul_le_left

/-- Element colon hyperideal `(A : u) = {x : G | hmul x u ⊆ A}` in a `CommMulHyperring`. -/
@[expose] def colonElem (A : MulHyperideal G) (u : G) : MulHyperideal G :=
  ofComm {x : G | HyperMul.hmul x u ⊆ (A : Set G)}
    (A.zero_hmul_left_subset u)
    (fun {a b} ha hb ↦ (NonUnitalMulHyperring.sub_hmul_subset u a b).trans
      ((Set.sub_subset_sub ha hb).trans A.sub_self_subset))
    (fun r {_} hx z hz ↦ by
      have hsub : HyperMul.hmul z u ⊆ hmulRight (HyperMul.hmul r _) u :=
        fun _ hw ↦ mem_hmulRight_iff.mpr ⟨z, hz, hw⟩
      rw [NonUnitalMulHyperring.hmul_assoc] at hsub
      exact hsub.trans (A.hmulLeft_subset r hx))

@[simp, grind =] theorem mem_colonElem_iff {A : MulHyperideal G} {u x : G} :
    x ∈ colonElem A u ↔ HyperMul.hmul x u ⊆ (A : Set G) := Iff.rfl

theorem self_le_colonElem (A : MulHyperideal G) (u : G) : A ≤ colonElem A u :=
  fun _ hx ↦ A.hmul_right_subset u hx

/-- `colonElem A u = ⊤` holds if and only if `u ∈ A`. -/
theorem colonElem_eq_top_iff {A : MulHyperideal G} {u : G} : colonElem A u = ⊤ ↔ u ∈ A := by
  rw [eq_top_iff_one_mem, mem_colonElem_iff]
  exact ⟨fun h ↦ h (MulHyperring.mem_one_hmul u), fun hu ↦ A.hmul_left_subset 1 hu⟩

/-- Left element-set absorption over `span X`: `hmulLeft t (span X) ⊆ J ↔ hmulLeft t X ⊆ J`. -/
theorem hmulLeft_span_subset_iff {t : G} {X : Set G} {J : MulHyperideal G} :
    hmulLeft t (span X : Set G) ⊆ (J : Set G) ↔ hmulLeft t X ⊆ (J : Set G) := by
  have hL : hmulLeft t (span X : Set G) ⊆ (J : Set G) ↔ span X ≤ colonElem J t := by
    refine ⟨fun h z hz ↦ mem_colonElem_iff.mpr ?_, fun h w hw ↦ ?_⟩
    · rw [CommMulHyperring.hmul_comm]; exact fun w hw ↦ h (mem_hmulLeft_iff.mpr ⟨z, hz, hw⟩)
    · rcases mem_hmulLeft_iff.mp hw with ⟨z, hz, hwz⟩
      exact mem_colonElem_iff.mp (h hz) (CommMulHyperring.hmul_comm t z ▸ hwz)
  rw [hL, span_le]
  refine ⟨fun h w hw ↦ ?_, fun h x hx ↦ mem_colonElem_iff.mpr ?_⟩
  · rcases mem_hmulLeft_iff.mp hw with ⟨x, hx, hwx⟩
    exact mem_colonElem_iff.mp (h hx) (CommMulHyperring.hmul_comm t x ▸ hwx)
  · rw [CommMulHyperring.hmul_comm]
    exact fun w hw ↦ h (mem_hmulLeft_iff.mpr ⟨x, hx, hw⟩)

@[simp] theorem hmulLeft_span_singleton_subset_iff {t u : G} {J : MulHyperideal G} :
    hmulLeft t (span {u} : Set G) ⊆ (J : Set G) ↔ HyperMul.hmul t u ⊆ (J : Set G) := by
  rw [hmulLeft_span_subset_iff, hmulLeft_singleton]

/-- `colon A (span {u})` coincides with `colonElem A u`. -/
theorem colon_span_singleton_eq_colonElem (A : MulHyperideal G) (u : G) :
    colon A (span {u}) = colonElem A u := by ext x; simp

/-- In a `CommMulHyperring`, `span X * span Y = span (hmulSet X Y)` for all subsets `X, Y ⊆ G`. -/
theorem span_mul_span (X Y : Set G) : span X * span Y = span (hmulSet X Y) := by
  refine le_antisymm ?_ (span_le.mpr ((hmulSet_mono subset_span subset_span).trans
    (hmulSet_subset_mul (span X) (span Y))))
  rw [← le_colon_iff, span_le]
  intro x hx
  rw [SetLike.mem_coe, mem_colon_iff, hmulLeft_span_subset_iff]
  exact fun z hz ↦
    let ⟨y, hy, hzxy⟩ := mem_hmulLeft_iff.mp hz
    subset_span (mem_hmulSet_iff.mpr ⟨x, hx, y, hy, hzxy⟩)

/-- Product of two principal hyperideals equals `span (HyperMul.hmul u v)`. -/
theorem span_singleton_mul_span_singleton (u v : G) :
    span {u} * span {v} = span (HyperMul.hmul u v) := by
  rw [span_mul_span, hmulSet_singleton_singleton]

theorem span_singleton_mul_span_singleton_le_iff {u v : G} {J : MulHyperideal G} :
    span {u} * span {v} ≤ J ↔ HyperMul.hmul u v ⊆ (J : Set G) := by
  rw [span_singleton_mul_span_singleton, span_le]

/-- Powers of `span X` satisfy `(span X) ^ n = span (hpowSet X n)` for all `n : ℕ`. -/
theorem span_pow (X : Set G) : ∀ n : ℕ, (span X) ^ n = span (hpowSet X n)
  | 0 => by rw [pow_zero_eq_top, hpowSet_zero, span_singleton_one]
  | 1 => by simp
  | n + 2 => by rw [pow_succ', span_pow X (n + 1), span_mul_span, hpowSet_succ_succ]

/-- Powers of a principal hyperideal satisfy `(span {x}) ^ n = span (hpow x n)`. -/
theorem span_singleton_pow (x : G) (n : ℕ) : (span {x}) ^ n = span (hpow x n) := by
  rw [span_pow, hpowSet_singleton]

@[simp] theorem span_singleton_pow_le_iff {x : G} {n : ℕ} {J : MulHyperideal G} :
    (span {x}) ^ n ≤ J ↔ hpow x n ⊆ (J : Set G) := by rw [span_singleton_pow, span_le]

/-- Explicit additive-closure description of `span X` for any nonempty subset `X ⊆ G`:
`(span X : Set G) = AddSubgroup.closure (hmulSet Set.univ X)`. -/
theorem coe_span_of_nonempty {X : Set G} (hX : X.Nonempty) :
    (span X : Set G) = (AddSubgroup.closure (hmulSet Set.univ X) : Set G) := by
  let H : AddSubgroup G := AddSubgroup.closure (hmulSet Set.univ X)
  rcases hX with ⟨x₀, hx₀⟩
  have hgen : ∀ (r : G) {w : G}, w ∈ hmulSet Set.univ X → HyperMul.hmul r w ⊆ (H : Set G) := by
    intro r w hw z hz
    rcases mem_hmulSet_iff.mp hw with ⟨s, _, x, hx, hwsx⟩
    have h1 : z ∈ hmulLeft r (HyperMul.hmul s x) := mem_hmulLeft_iff.mpr ⟨w, hwsx, hz⟩
    rw [← NonUnitalMulHyperring.hmul_assoc] at h1
    rcases mem_hmulRight_iff.mp h1 with ⟨t, _, hzt⟩
    exact AddSubgroup.subset_closure (mem_hmulSet_iff.mpr ⟨t, trivial, x, hx, hzt⟩)
  have habs : ∀ r : G, H ≤
      { carrier := {z : G | HyperMul.hmul r z ⊆ (H : Set G)}
        zero_mem' := by
          have hsub0 : (0 : G) = x₀ - x₀ := (sub_self x₀).symm
          intro z hz; rw [hsub0] at hz
          rcases NonUnitalMulHyperring.hmul_sub_subset r x₀ x₀ hz with ⟨u, hu, v, hv, rfl⟩
          have hx₀U : x₀ ∈ hmulSet Set.univ X :=
            mem_hmulSet_iff.mpr ⟨1, trivial, x₀, hx₀, MulHyperring.mem_one_hmul x₀⟩
          exact H.sub_mem (hgen r hx₀U hu) (hgen r hx₀U hv)
        add_mem' := fun {a b} ha hb z hz ↦ by
          rcases NonUnitalMulHyperring.hmul_add_subset r a b hz with ⟨u, hu, v, hv, rfl⟩
          exact H.add_mem (ha hu) (hb hv)
        neg_mem' := fun {_} ha z hz ↦ by
          rw [NonUnitalMulHyperring.hmul_neg, Set.mem_neg] at hz
          exact neg_neg z ▸ H.neg_mem (ha hz) } :=
    fun r ↦ (AddSubgroup.closure_le _).mpr fun _ hw ↦ hgen r hw
  let I : MulHyperideal G := ofAddSubgroupComm H fun r _ hx ↦ habs r hx
  refine Set.Subset.antisymm ?_ ?_
  · change (span X : Set G) ⊆ (I : Set G)
    exact span_le.mpr fun x hx ↦ AddSubgroup.subset_closure
      (mem_hmulSet_iff.mpr ⟨1, trivial, x, hx, MulHyperring.mem_one_hmul x⟩)
  · exact (AddSubgroup.closure_le (span X).toAddSubgroup).mpr
      ((span X).hmulSet_left_subset Set.univ subset_span)

/-- Explicit additive-closure description of a principal hyperideal `span {x}`. -/
theorem coe_span_singleton (x : G) :
    (span {x} : Set G) = (AddSubgroup.closure (hmulRight Set.univ x) : Set G) := by
  rw [coe_span_of_nonempty ⟨x, rfl⟩, hmulSet_singleton_right]

end CommIdeals

/-! ### Section 4: `C`-Hyperideals, Strong `C`-Hyperideals, Purity, and Colon Preservation -/

section CHyperidealAndPure
variable {G : Type*} [AddCommGroup G] [NonUnitalMulHyperring G]

/-- A hyperideal `A` is a `C`-hyperideal if every nonempty finite hyperproduct intersecting `A` is
contained in `A`: `(hmulList1 a l ∩ A).Nonempty → hmulList1 a l ⊆ A`. -/
@[expose] def IsCHyperideal (A : MulHyperideal G) : Prop :=
  ∀ (a : G) (l : List G), (hmulList1 a l ∩ (A : Set G)).Nonempty → hmulList1 a l ⊆ (A : Set G)

lemma isCHyperideal_def (A : MulHyperideal G) :
    A.IsCHyperideal =
      ∀ (a : G) (l : List G),
        (hmulList1 a l ∩ (A : Set G)).Nonempty → hmulList1 a l ⊆ (A : Set G) := rfl

@[grind =] theorem isCHyperideal_iff {A : MulHyperideal G} :
    A.IsCHyperideal ↔
      ∀ (a : G) (l : List G),
        (hmulList1 a l ∩ (A : Set G)).Nonempty → hmulList1 a l ⊆ (A : Set G) := Iff.rfl

/-- Binary hyperproduct specialization `(hmul x y ∩ A).Nonempty → hmul x y ⊆ A`. -/
theorem IsCHyperideal.hmul_subset_of_inter_nonempty {A : MulHyperideal G} (hA : A.IsCHyperideal)
    {x y : G} (h : (HyperMul.hmul x y ∩ (A : Set G)).Nonempty) :
    HyperMul.hmul x y ⊆ (A : Set G) := by
  rw [← hmulList1_singleton]; exact hA x [y] (by rwa [hmulList1_singleton])

/-- Positive hyperpower specialization `(hpow x n ∩ A).Nonempty → hpow x n ⊆ A` for `0 < n`. -/
theorem IsCHyperideal.hpow_subset_of_inter_nonempty {U : Type*} [AddCommGroup U] [One U]
    [MulHyperring U] {A : MulHyperideal U} (hA : A.IsCHyperideal) {x : U} {n : ℕ} (hn : 0 < n)
    (h : (hpow x n ∩ (A : Set U)).Nonempty) : hpow x n ⊆ (A : Set U) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [← hmulList1_replicate] at h ⊢
  exact hA x (List.replicate k x) h

/-- Left-multiplied hyperpower specialization
`(hmulLeft t (hpow x n) ∩ A).Nonempty → hmulLeft t (hpow x n) ⊆ A` for `0 < n`. -/
theorem IsCHyperideal.hmulLeft_hpow_subset_of_inter_nonempty {U : Type*} [AddCommGroup U] [One U]
    [MulHyperring U] {A : MulHyperideal U} (hA : A.IsCHyperideal) {t x : U} {n : ℕ} (hn : 0 < n)
    (h : (hmulLeft t (hpow x n) ∩ (A : Set U)).Nonempty) :
    hmulLeft t (hpow x n) ⊆ (A : Set U) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [← hmulList1_replicate, ← hmulList1_cons] at h ⊢
  exact hA t (x :: List.replicate k x) h

theorem IsCHyperideal.top : (⊤ : MulHyperideal G).IsCHyperideal := fun _ _ _ x _ ↦ mem_top x

theorem IsCHyperideal.inf {A B : MulHyperideal G} (hA : A.IsCHyperideal) (hB : B.IsCHyperideal) :
    (A ⊓ B).IsCHyperideal := fun a l ⟨z, hz, hzAB⟩ ↦ by
  rw [SetLike.mem_coe, mem_inf] at hzAB
  rw [coe_inf]
  exact Set.subset_inter (hA a l ⟨z, hz, hzAB.1⟩) (hB a l ⟨z, hz, hzAB.2⟩)

theorem IsCHyperideal.sInf {𝒮 : Set (MulHyperideal G)} (h𝒮 : ∀ I ∈ 𝒮, I.IsCHyperideal) :
    (sInf 𝒮).IsCHyperideal := fun a l ⟨z, hz, hzS⟩ _ hw ↦
  mem_sInf.mpr fun I hI ↦ h𝒮 I hI a l ⟨z, hz, mem_sInf.mp hzS I hI⟩ hw

/-- If `A` is a `C`-hyperideal of a `CommMulHyperring`, then `A.colonElem t` is a `C`-hyperideal.
-/
theorem IsCHyperideal.colonElem {C : Type*} [AddCommGroup C] [One C] [CommMulHyperring C]
    {A : MulHyperideal C} (hA : A.IsCHyperideal) (t : C) : (A.colonElem t).IsCHyperideal := by
  intro a l ⟨u, hu, hucol⟩ z hz
  rw [SetLike.mem_coe, mem_colonElem_iff] at hucol ⊢
  rcases NonUnitalMulHyperring.hmul_nonempty u t with ⟨w, hw⟩
  have hw_app : w ∈ hmulList1 a (l ++ [t]) := by
    rw [NonUnitalMulHyperring.hmulList1_concat]
    exact mem_hmulRight_iff.mpr ⟨u, hu, hw⟩
  have hsub : hmulList1 a (l ++ [t]) ⊆ (A : Set C) := hA a (l ++ [t]) ⟨w, hw_app, hucol hw⟩
  intro q hq
  rw [NonUnitalMulHyperring.hmulList1_concat] at hsub
  exact hsub (mem_hmulRight_iff.mpr ⟨z, hz, hq⟩)

/-- If `A` is a `C`-hyperideal of a `CommMulHyperring`, then `A.colon B` is a `C`-hyperideal for
every hyperideal `B`. -/
theorem IsCHyperideal.colon {C : Type*} [AddCommGroup C] [One C] [CommMulHyperring C]
    {A : MulHyperideal C} (hA : A.IsCHyperideal) (B : MulHyperideal C) :
    (A.colon B).IsCHyperideal := by
  intro a l ⟨u, hu, hucol⟩ z hz
  rw [SetLike.mem_coe, mem_colon_iff] at hucol ⊢
  intro q hq
  rcases mem_hmulLeft_iff.mp hq with ⟨b, hb, hqb⟩
  have hub : u ∈ A.colonElem b := mem_colonElem_iff.mpr fun r hr ↦
    hucol (mem_hmulLeft_iff.mpr ⟨b, hb, hr⟩)
  exact hA.colonElem b a l ⟨u, hu, hub⟩ hz hqb

/-- A hyperideal `A` is a strong `C`-hyperideal if every nonempty finite pointwise sum of finite
hyperproducts intersecting `A` is contained in `A`. -/
@[expose] def IsStrongCHyperideal (A : MulHyperideal G) : Prop :=
  ∀ terms : List (G × List G), terms ≠ [] →
    (((terms.map fun p ↦ hmulList1 p.1 p.2).sum) ∩ (A : Set G)).Nonempty →
      (terms.map fun p ↦ hmulList1 p.1 p.2).sum ⊆ (A : Set G)

lemma isStrongCHyperideal_def (A : MulHyperideal G) :
    A.IsStrongCHyperideal =
      ∀ terms : List (G × List G), terms ≠ [] →
        (((terms.map fun p ↦ hmulList1 p.1 p.2).sum) ∩ (A : Set G)).Nonempty →
          (terms.map fun p ↦ hmulList1 p.1 p.2).sum ⊆ (A : Set G) := rfl

/-- Every strong `C`-hyperideal is a `C`-hyperideal. -/
theorem IsStrongCHyperideal.isCHyperideal {A : MulHyperideal G} (hA : A.IsStrongCHyperideal) :
    A.IsCHyperideal := fun a l h ↦ by
  have hsum : ([(a, l)].map fun p : G × List G ↦ hmulList1 p.1 p.2).sum = hmulList1 a l := by simp
  exact hsum ▸ hA [(a, l)] (List.cons_ne_nil _ _) (hsum.symm ▸ h)

theorem IsStrongCHyperideal.top : (⊤ : MulHyperideal G).IsStrongCHyperideal :=
  fun _ _ _ x _ ↦ mem_top x

theorem IsStrongCHyperideal.inf {A B : MulHyperideal G} (hA : A.IsStrongCHyperideal)
    (hB : B.IsStrongCHyperideal) : (A ⊓ B).IsStrongCHyperideal :=
  fun terms hne ⟨z, hz, hzAB⟩ ↦ by
    rw [SetLike.mem_coe, mem_inf] at hzAB
    rw [coe_inf]
    exact Set.subset_inter (hA terms hne ⟨z, hz, hzAB.1⟩) (hB terms hne ⟨z, hz, hzAB.2⟩)

theorem IsStrongCHyperideal.sInf {𝒮 : Set (MulHyperideal G)}
    (h𝒮 : ∀ I ∈ 𝒮, I.IsStrongCHyperideal) : (sInf 𝒮).IsStrongCHyperideal :=
  fun terms hne ⟨z, hz, hzS⟩ _ hw ↦
    mem_sInf.mpr fun I hI ↦ h𝒮 I hI terms hne ⟨z, hz, mem_sInf.mp hzS I hI⟩ hw

/-- Pure core `O_A = {x ∈ A | x ∈ hmulLeft x A}` of a hyperideal `A`. -/
@[expose] def pureCore (A : MulHyperideal G) : Set G :=
  {x ∈ (A : Set G) | x ∈ hmulLeft x (A : Set G)}

lemma pureCore_def (A : MulHyperideal G) :
    A.pureCore = {x ∈ (A : Set G) | x ∈ hmulLeft x (A : Set G)} := rfl

@[simp, grind =] theorem mem_pureCore_iff {A : MulHyperideal G} {x : G} :
    x ∈ A.pureCore ↔ x ∈ A ∧ x ∈ hmulLeft x (A : Set G) := Iff.rfl

theorem pureCore_subset (A : MulHyperideal G) : A.pureCore ⊆ (A : Set G) := fun _ h ↦ h.1

/-- A hyperideal `A` is pure if `(A : Set G) = A.pureCore` (equivalently
`∀ x ∈ A, x ∈ hmulLeft x A`). -/
@[expose] def IsPure (A : MulHyperideal G) : Prop := (A : Set G) = A.pureCore

lemma isPure_def (A : MulHyperideal G) : A.IsPure = ((A : Set G) = A.pureCore) := rfl

@[grind =] theorem isPure_iff {A : MulHyperideal G} :
    A.IsPure ↔ ∀ x ∈ A, x ∈ hmulLeft x (A : Set G) :=
  ⟨fun h x hx ↦ (h ▸ hx : x ∈ A.pureCore).2,
   fun h ↦ Set.Subset.antisymm (fun x hx ↦ ⟨hx, h x hx⟩) A.pureCore_subset⟩

end CHyperidealAndPure

end MulHyperideal

/-! ### Section 5: Multiplicatively Closed Subsets (`IsMulClosedSubset`) and Saturation -/

section MCS
variable {G G₁ G₂ : Type*} [AddCommGroup G] [One G] [MulHyperring G]
  [AddCommGroup G₁] [One G₁] [MulHyperring G₁] [AddCommGroup G₂] [One G₂] [MulHyperring G₂]

/-- A subset `S ⊆ G` of a unital `MulHyperring` is a multiplicatively closed subset (MCS) if
`1 ∈ S` and `(hmul s₁ s₂ ∩ S).Nonempty` for all `s₁, s₂ ∈ S`. -/
@[expose] def IsMulClosedSubset (S : Set G) : Prop :=
  (1 : G) ∈ S ∧ ∀ ⦃s₁ s₂ : G⦄, s₁ ∈ S → s₂ ∈ S → (HyperMul.hmul s₁ s₂ ∩ S).Nonempty

lemma isMulClosedSubset_def (S : Set G) :
    IsMulClosedSubset S =
      ((1 : G) ∈ S ∧ ∀ ⦃s₁ s₂ : G⦄, s₁ ∈ S → s₂ ∈ S → (HyperMul.hmul s₁ s₂ ∩ S).Nonempty) := rfl

@[grind =] theorem isMulClosedSubset_iff {S : Set G} :
    IsMulClosedSubset S ↔
      (1 : G) ∈ S ∧ ∀ ⦃s₁ s₂ : G⦄, s₁ ∈ S → s₂ ∈ S → (HyperMul.hmul s₁ s₂ ∩ S).Nonempty := Iff.rfl

theorem IsMulClosedSubset.one_mem {S : Set G} (hS : IsMulClosedSubset S) : (1 : G) ∈ S := hS.1

theorem IsMulClosedSubset.nonempty {S : Set G} (hS : IsMulClosedSubset S) : S.Nonempty :=
  ⟨1, hS.1⟩

theorem IsMulClosedSubset.hmul_inter_nonempty {S : Set G} (hS : IsMulClosedSubset S)
    {s₁ s₂ : G} (h₁ : s₁ ∈ S) (h₂ : s₂ ∈ S) : (HyperMul.hmul s₁ s₂ ∩ S).Nonempty := hS.2 h₁ h₂

/-- The singleton `{1}` is a multiplicatively closed subset in every unital `MulHyperring`. -/
theorem isMulClosedSubset_singleton_one : IsMulClosedSubset ({(1 : G)} : Set G) :=
  ⟨rfl, fun _ _ hs₁ hs₂ ↦ by
    rw [Set.mem_singleton_iff.mp hs₁, Set.mem_singleton_iff.mp hs₂]
    exact ⟨1, MulHyperring.mem_one_hmul 1, rfl⟩⟩

theorem isMulClosedSubset_univ : IsMulClosedSubset (Set.univ : Set G) :=
  ⟨trivial, fun s₁ s₂ _ _ ↦
    let ⟨z, hz⟩ := NonUnitalMulHyperring.hmul_nonempty s₁ s₂; ⟨z, hz, trivial⟩⟩

/-- Nonempty finite-list hyperproduct intersection property for an MCS `S`: if `a ∈ S` and every
element of `l` belongs to `S`, then `(hmulList1 a l ∩ S).Nonempty`. -/
theorem IsMulClosedSubset.hmulList1_inter_nonempty {S : Set G} (hS : IsMulClosedSubset S)
    {a : G} {l : List G} (ha : a ∈ S) (hl : ∀ x ∈ l, x ∈ S) :
    (hmulList1 a l ∩ S).Nonempty := by
  induction l generalizing a with
  | nil => exact ⟨a, rfl, ha⟩
  | cons b xs ih =>
    rcases ih (hl b List.mem_cons_self) (fun x hx ↦ hl x (List.mem_cons_of_mem b hx)) with
      ⟨u, hu, huS⟩
    rcases hS.hmul_inter_nonempty ha huS with ⟨w, hw, hwS⟩
    exact ⟨w, mem_hmulLeft_iff.mpr ⟨u, hu, hw⟩, hwS⟩

/-- Every hyperpower `hpow t n` (`t ∈ S`, `n : ℕ`) of an element of an MCS `S` intersects `S`. -/
theorem IsMulClosedSubset.hpow_inter_nonempty {S : Set G} (hS : IsMulClosedSubset S) {t : G}
    (ht : t ∈ S) : ∀ n : ℕ, (hpow t n ∩ S).Nonempty
  | 0 => ⟨1, rfl, hS.one_mem⟩
  | 1 => ⟨t, rfl, ht⟩
  | n + 2 => by
    rcases hS.hpow_inter_nonempty ht (n + 1) with ⟨u, hu, huS⟩
    rcases hS.hmul_inter_nonempty ht huS with ⟨w, hw, hwS⟩
    exact ⟨w, mem_hmulLeft_iff.mpr ⟨u, hu, hw⟩, hwS⟩

/-- Image of an MCS under a good homomorphism `MulHyperringHom` is an MCS. -/
theorem IsMulClosedSubset.image (η : MulHyperringHom G₁ G₂) {S : Set G₁}
    (hS : IsMulClosedSubset S) : IsMulClosedSubset (η '' S) := by
  refine ⟨⟨1, hS.one_mem, η.map_one⟩, ?_⟩
  rintro _ _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩
  rcases hS.hmul_inter_nonempty hs₁ hs₂ with ⟨z, hz, hzS⟩
  exact ⟨η z, η.image_hmul s₁ s₂ ▸ ⟨z, hz, rfl⟩, ⟨z, hzS, rfl⟩⟩

/-- Cartesian product `S₁ ×ˢ S₂` of two multiplicatively closed subsets is an MCS. -/
theorem IsMulClosedSubset.prod {S₁ : Set G₁} {S₂ : Set G₂} (h₁ : IsMulClosedSubset S₁)
    (h₂ : IsMulClosedSubset S₂) : IsMulClosedSubset (S₁ ×ˢ S₂) := by
  refine ⟨⟨h₁.one_mem, h₂.one_mem⟩, fun _ _ ha hb ↦ ?_⟩
  rcases h₁.hmul_inter_nonempty ha.1 hb.1 with ⟨z₁, hz₁, hz₁S⟩
  rcases h₂.hmul_inter_nonempty ha.2 hb.2 with ⟨z₂, hz₂, hz₂S⟩
  exact ⟨(z₁, z₂), ⟨hz₁, hz₂⟩, ⟨hz₁S, hz₂S⟩⟩

/-- Indexed product `Set.univ.pi S` of multiplicatively closed subsets is an MCS. -/
theorem IsMulClosedSubset.pi {ι : Type*} {H : ι → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, One (H i)] [∀ i, MulHyperring (H i)]
    {S : ∀ i, Set (H i)} (hS : ∀ i, IsMulClosedSubset (S i)) :
    IsMulClosedSubset (Set.univ.pi S) := by
  refine ⟨fun i _ ↦ (hS i).one_mem, fun _ _ hf hg ↦ ?_⟩
  choose z hz hzS using fun i ↦ (hS i).hmul_inter_nonempty (hf i trivial) (hg i trivial)
  exact ⟨z, Pi.mem_pi_hmul_iff.mpr hz, fun i _ ↦ hzS i⟩

/-- Multiplicative saturation `{a : G | ∃ b : G, (hmul a b ∩ S).Nonempty}` of a subset `S ⊆ G`. -/
@[expose] def mulClosedSaturation (S : Set G) : Set G :=
  {a : G | ∃ b : G, (HyperMul.hmul a b ∩ S).Nonempty}

lemma mulClosedSaturation_def (S : Set G) :
    mulClosedSaturation S = {a : G | ∃ b : G, (HyperMul.hmul a b ∩ S).Nonempty} := rfl

@[grind =] theorem mem_mulClosedSaturation_iff {S : Set G} {a : G} :
    a ∈ mulClosedSaturation S ↔ ∃ b : G, (HyperMul.hmul a b ∩ S).Nonempty := Iff.rfl

theorem subset_mulClosedSaturation (S : Set G) : S ⊆ mulClosedSaturation S :=
  fun a ha ↦ ⟨1, a, MulHyperring.mem_hmul_one a, ha⟩

/-- In a `CommMulHyperring`, the saturation `mulClosedSaturation S` of an MCS `S` is an MCS. -/
theorem IsMulClosedSubset.mulClosedSaturation {C : Type*} [AddCommGroup C] [One C]
    [CommMulHyperring C] {S : Set C} (hS : IsMulClosedSubset S) :
    IsMulClosedSubset (mulClosedSaturation S) := by
  refine ⟨subset_mulClosedSaturation S hS.one_mem, ?_⟩
  rintro a₁ a₂ ⟨b₁, c₁, hc₁, hc₁S⟩ ⟨b₂, c₂, hc₂, hc₂S⟩
  rcases hS.hmul_inter_nonempty hc₁S hc₂S with ⟨c, hc, hcS⟩
  have hmem : c ∈ hmulSet (HyperMul.hmul a₁ b₁) (HyperMul.hmul a₂ b₂) :=
    mem_hmulSet_iff.mpr ⟨c₁, hc₁, c₂, hc₂, hc⟩
  rw [← hmulSet_singleton_singleton a₁ b₁, ← hmulSet_singleton_singleton a₂ b₂,
    CommMulHyperring.hmulSet_hmulSet_comm, hmulSet_singleton_singleton,
    hmulSet_singleton_singleton] at hmem
  rcases mem_hmulSet_iff.mp hmem with ⟨d, hd, b, _, hcdb⟩
  exact ⟨d, hd, b, c, hcdb, hcS⟩

/-- A hyperideal `A` is disjoint from `mulClosedSaturation S` if and only if it is disjoint
from `S`. -/
@[simp] theorem disjoint_mulClosedSaturation_iff {A : MulHyperideal G} {S : Set G} :
    Disjoint (A : Set G) (mulClosedSaturation S) ↔ Disjoint (A : Set G) S := by
  refine ⟨fun h ↦ h.mono_right (subset_mulClosedSaturation S), fun h ↦ Set.disjoint_left.mpr ?_⟩
  rintro a haA ⟨b, c, hcab, hcS⟩
  exact Set.disjoint_left.mp h (A.hmul_right_subset b haA hcab) hcS

end MCS

end PaperLib.MulHyper
