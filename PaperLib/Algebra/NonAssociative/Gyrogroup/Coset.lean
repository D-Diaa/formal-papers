module

public import PaperLib.Algebra.NonAssociative.Gyrogroup.Subgyrogroup
public import Mathlib.Order.Setoid.Partition

/-!
# Left Cosets and Quotient Spaces of $L$-Subgyrogroups

Left coset theory for additive gyrogroups `G` (`PaperLib.AddGyrogroup G`) and $L$-subgyrogroups `H`
(`PaperLib.AddSubgyrogroup.IsLSubgyrogroup`), establishing Suksumran--Wiboonton's left-coset
partition theorem, the induced equivalence relation `PaperLib.AddSubgyrogroup.leftCosetSetoid`, the
coset quotient `PaperLib.AddSubgyrogroup.CosetQuotient` with canonical projection
`PaperLib.AddSubgyrogroup.CosetQuotient.mk`, the fiber equivalence
`PaperLib.AddSubgyrogroup.fiberEquiv`, product decompositions, and concrete coset-quotient
identifications on `PaperLib.MobiusDisk × ℝ` alongside a sharpness witness on
`PaperLib.MobiusDisk.mobiusRealAxis`.

## Main definitions

- `PaperLib.AddSubgyrogroup.leftCoset`, `PaperLib.AddSubgyrogroup.leftCosetEquiv`: left cosets
  `(a + ·) '' H` and canonical bijections with `H`.
- `PaperLib.AddSubgyrogroup.leftCosetSetoid`, `PaperLib.AddSubgyrogroup.CosetQuotient`,
  `PaperLib.AddSubgyrogroup.CosetQuotient.mk`, `PaperLib.AddSubgyrogroup.fiberEquiv`,
  `PaperLib.AddSubgyrogroup.cosetQuotientBotEquiv`,
  `PaperLib.AddSubgyrogroup.cosetQuotientProdEquiv`: coset setoid, quotient space, projection,
  and canonical quotient equivalences.
- `PaperLib.MobiusDisk.mobiusDiskProdLeftQuotientEquiv`,
  `PaperLib.MobiusDisk.mobiusDiskProdRightQuotientEquiv`: concrete quotient identifications on
  `PaperLib.MobiusDisk × ℝ`.

## Main results

- `PaperLib.AddSubgyrogroup.leftCoset_add_of_mem`, `PaperLib.AddSubgyrogroup.leftCoset_eq_iff`,
  `PaperLib.AddSubgyrogroup.leftCoset_disjoint_or_eq`,
  `PaperLib.AddSubgyrogroup.isPartition_range_leftCoset`: Suksumran--Wiboonton left-coset
  partition theorem for $L$-subgyrogroups.
- `PaperLib.AddSubgyrogroup.classes_leftCosetSetoid`,
  `PaperLib.AddSubgyrogroup.CosetQuotient.preimage_singleton_mk_eq_leftCoset`,
  `PaperLib.AddSubgyrogroup.CosetQuotient.preimage_image_mk_eq_add`: quotient class and saturation
  characterizations.
- `PaperLib.MobiusDisk.exists_mem_leftCoset_leftCoset_ne_mobiusRealAxis`,
  `PaperLib.MobiusDisk.not_leftCoset_disjoint_or_eq_mobiusRealAxis`: sharpness witness showing
  left cosets of a non-$L$-subgyrogroup need not partition the ambient gyrogroup.

## References

- A. A. Ungar, *Analytic Hyperbolic Geometry and Albert Einstein's Special Theory of Relativity*,
  World Scientific, 2008, DOI: `10.1142/9789812772305`, ISBN: `978-981-277-229-9`.
- T. Suksumran and K. Wiboonton, *Isomorphism Theorems for Gyrogroups and $L$-Subgyrogroups*,
  *J. Geom. Symmetry Phys.* 37 (2015), 67--83, DOI: `10.7546/jgsp-37-2015-67-83`.
- T. Suksumran, *The Algebra of Gyrogroups: Cayley's Theorem, Lagrange's Theorem, and
  Isomorphism Theorems*, in *Essays in Mathematics and its Applications*, Springer, 2016,
  pp. 369--437, DOI: `10.1007/978-3-319-31338-2_15`.
-/

public section

open scoped Pointwise

namespace PaperLib

namespace AddSubgyrogroup

/-! ### Left Cosets of Additive Subgyrogroups -/

section LeftCoset

variable {G : Type*} [AddZeroClass G] [Neg G] [AddGyrogroup G]

/-- The **left coset** of an additive subgyrogroup `H` by `a : G`, defined as the
left-translation image `(a + ·) '' (H : Set G)`. -/
@[expose]
def leftCoset (H : AddSubgyrogroup G) (a : G) : Set G :=
  (a + ·) '' (H : Set G)

/-- Definitional unfolding of `AddSubgyrogroup.leftCoset`. -/
theorem leftCoset_def (H : AddSubgyrogroup G) (a : G) :
    leftCoset H a = (a + ·) '' (H : Set G) :=
  rfl

/-- Membership in the left coset `leftCoset H a` is equivalent to `-a + x ∈ H`. -/
@[simp, grind =]
theorem mem_leftCoset_iff {H : AddSubgyrogroup G} {a x : G} :
    x ∈ leftCoset H a ↔ -a + x ∈ H := by
  refine ⟨?_, fun hx ↦ ⟨-a + x, hx, AddGyrogroup.add_neg_cancel_left a x⟩⟩
  rintro ⟨h, hh, rfl⟩
  rw [AddGyrogroup.neg_add_cancel_left]
  exact SetLike.mem_coe.mp hh

/-- Preimage characterization of a left coset `leftCoset H a = (-a + ·) ⁻¹' (H : Set G)`. -/
theorem leftCoset_eq_preimage (H : AddSubgyrogroup G) (a : G) :
    leftCoset H a = (-a + ·) ⁻¹' (H : Set G) := by
  ext x
  exact mem_leftCoset_iff

/-- For any `h ∈ H`, the sum `a + h` belongs to `leftCoset H a`. -/
theorem mem_leftCoset {H : AddSubgyrogroup G} {a h : G} (hh : h ∈ H) :
    a + h ∈ leftCoset H a :=
  ⟨h, hh, rfl⟩

/-- Every element `a : G` belongs to its own left coset `leftCoset H a`. -/
theorem self_mem_leftCoset (H : AddSubgyrogroup G) (a : G) : a ∈ leftCoset H a := by
  refine mem_leftCoset_iff.mpr ?_
  rw [AddGyrogroup.neg_add_cancel]
  exact H.zero_mem

/-- Every left coset `leftCoset H a` is nonempty. -/
theorem leftCoset_nonempty (H : AddSubgyrogroup G) (a : G) : (leftCoset H a).Nonempty :=
  ⟨a, self_mem_leftCoset H a⟩

/-- The left coset `leftCoset H 0` at `0` coincides with `(H : Set G)`. -/
@[simp]
theorem leftCoset_zero (H : AddSubgyrogroup G) : leftCoset H 0 = (H : Set G) := by
  ext x
  rw [mem_leftCoset_iff, AddGyrogroup.neg_zero, zero_add, SetLike.mem_coe]

/-- If `a ∈ H`, then the left coset `leftCoset H a` coincides with `(H : Set G)`. -/
theorem leftCoset_eq_self_of_mem {H : AddSubgyrogroup G} {a : G} (ha : a ∈ H) :
    leftCoset H a = (H : Set G) := by
  ext x
  rw [mem_leftCoset_iff, H.neg_add_mem_cancel_left ha, SetLike.mem_coe]

/-- A left coset `leftCoset H a` equals `(H : Set G)` if and only if `a ∈ H`. -/
@[simp]
theorem leftCoset_eq_self_iff {H : AddSubgyrogroup G} {a : G} :
    leftCoset H a = (H : Set G) ↔ a ∈ H := by
  refine ⟨fun h ↦ ?_, leftCoset_eq_self_of_mem⟩
  rw [← SetLike.mem_coe, ← h]
  exact self_mem_leftCoset H a

/-- Left cosets of the trivial subgyrogroup `⊥` are singletons. -/
@[simp]
theorem leftCoset_bot (a : G) : leftCoset (⊥ : AddSubgyrogroup G) a = {a} := by
  ext x
  rw [mem_leftCoset_iff, mem_bot, Set.mem_singleton_iff]
  exact ⟨fun h ↦ by rw [← AddGyrogroup.add_neg_cancel_left a x, h, add_zero],
    fun h ↦ by rw [h, AddGyrogroup.neg_add_cancel]⟩

/-- Every left coset of the improper subgyrogroup `⊤` is `Set.univ`. -/
@[simp]
theorem leftCoset_top (a : G) : leftCoset (⊤ : AddSubgyrogroup G) a = Set.univ := by
  ext x
  simp only [mem_leftCoset_iff, mem_top, Set.mem_univ]

/-- The union of all left cosets `leftCoset H a` covers `G`. -/
theorem iUnion_leftCoset (H : AddSubgyrogroup G) : (⋃ a : G, leftCoset H a) = Set.univ :=
  Set.eq_univ_of_forall fun a ↦ Set.mem_iUnion.mpr ⟨a, self_mem_leftCoset H a⟩

/-- The canonical bijection `leftCoset H a ≃ H` sending `x` to `-a + x` and `h` to `a + h`. -/
@[expose]
def leftCosetEquiv (H : AddSubgyrogroup G) (a : G) : leftCoset H a ≃ H where
  toFun x := ⟨-a + x.1, mem_leftCoset_iff.mp x.2⟩
  invFun h := ⟨a + h.1, mem_leftCoset h.2⟩
  left_inv x := Subtype.ext (AddGyrogroup.add_neg_cancel_left a x.1)
  right_inv h := Subtype.ext (AddGyrogroup.neg_add_cancel_left a h.1)

/-- Underlying element of `G` for `leftCosetEquiv H a x`. -/
@[simp, norm_cast, grind =]
theorem coe_leftCosetEquiv (H : AddSubgyrogroup G) (a : G) (x : leftCoset H a) :
    (leftCosetEquiv H a x : G) = -a + x.1 :=
  rfl

/-- Underlying element of `G` for `(leftCosetEquiv H a).symm h`. -/
@[simp, norm_cast, grind =]
theorem coe_leftCosetEquiv_symm (H : AddSubgyrogroup G) (a : G) (h : H) :
    ((leftCosetEquiv H a).symm h : G) = a + h.1 :=
  rfl

/-- The pointwise sum `s + (H : Set G)` is the union of the left cosets `leftCoset H a` over
`a ∈ s`. -/
theorem add_leftCoset_eq_biUnion (H : AddSubgyrogroup G) (s : Set G) :
    s + (H : Set G) = ⋃ a ∈ s, leftCoset H a := by
  ext x
  simp only [Set.mem_add, SetLike.mem_coe, Set.mem_iUnion, exists_prop, mem_leftCoset_iff]
  exact ⟨fun ⟨a, ha, h, hh, hax⟩ ↦ ⟨a, ha, by
      rw [← hax, AddGyrogroup.neg_add_cancel_left]
      exact hh⟩,
    fun ⟨a, ha, hx⟩ ↦ ⟨a, ha, -a + x, hx, AddGyrogroup.add_neg_cancel_left a x⟩⟩

end LeftCoset

section LeftCosetProd

variable {G₁ G₂ : Type*} [AddZeroClass G₁] [Neg G₁] [AddGyrogroup G₁] [AddZeroClass G₂] [Neg G₂]
    [AddGyrogroup G₂]

/-- Left cosets of a product subgyrogroup `H₁.prod H₂` decompose as Cartesian products of left
cosets. -/
theorem leftCoset_prod (H₁ : AddSubgyrogroup G₁) (H₂ : AddSubgyrogroup G₂) (p : G₁ × G₂) :
    leftCoset (H₁.prod H₂) p = leftCoset H₁ p.1 ×ˢ leftCoset H₂ p.2 := by
  ext q
  simp only [mem_leftCoset_iff, mem_prod, Set.mem_prod]
  rfl

end LeftCosetProd

/-! ### Left Coset Partition for $L$-Subgyrogroups -/

section LSubgyrogroup

variable {G : Type*} [AddZeroClass G] [Neg G] [AddGyrogroup G]

/-- Translating a representative `a` on the right by an element `h ∈ H` of an $L$-subgyrogroup
preserves the left coset `leftCoset H a`. -/
@[simp]
theorem leftCoset_add_of_mem {H : AddSubgyrogroup G} [hL : H.IsLSubgyrogroup]
    (a : G) {h : G} (hh : h ∈ H) : leftCoset H (a + h) = leftCoset H a := by
  calc leftCoset H (a + h)
      = ((a + h) + ·) '' (H : Set G) := rfl
    _ = ((a + h) + ·) '' (AddGyrogroup.gyr a h '' (H : Set G)) := by
        rw [hL.gyr_image_eq a h hh]
    _ = (fun u ↦ (a + h) + AddGyrogroup.gyr a h u) '' (H : Set G) := by
        rw [Set.image_image]
    _ = (fun u ↦ a + (h + u)) '' (H : Set G) := by
        congr 1
        funext u
        exact (AddGyrogroup.add_assoc_gyr a h u).symm
    _ = (a + ·) '' ((h + ·) '' (H : Set G)) := by
        rw [Set.image_image]
    _ = (a + ·) '' (H : Set G) := by
        rw [← leftCoset_def, leftCoset_eq_self_of_mem hh]
    _ = leftCoset H a := rfl

/-- If `b ∈ leftCoset H a` for an $L$-subgyrogroup `H`, then `leftCoset H b = leftCoset H a`. -/
theorem leftCoset_add_eq_of_mem {H : AddSubgyrogroup G} [H.IsLSubgyrogroup] {a b : G}
    (hb : b ∈ leftCoset H a) : leftCoset H b = leftCoset H a := by
  have hmem : -a + b ∈ H := mem_leftCoset_iff.mp hb
  rw [← AddGyrogroup.add_neg_cancel_left a b]
  exact leftCoset_add_of_mem a hmem

/-- Two left cosets of an $L$-subgyrogroup `H` are equal if and only if `-a + b ∈ H`. -/
theorem leftCoset_eq_iff {H : AddSubgyrogroup G} [H.IsLSubgyrogroup] {a b : G} :
    leftCoset H a = leftCoset H b ↔ -a + b ∈ H := by
  refine ⟨fun h ↦ ?_, fun h ↦ (leftCoset_add_eq_of_mem (mem_leftCoset_iff.mpr h)).symm⟩
  rw [← mem_leftCoset_iff, h]
  exact self_mem_leftCoset H b

/-- Symmetry of the left-coset relation `-a + b ∈ H` for an $L$-subgyrogroup `H`. -/
theorem neg_add_mem_comm {H : AddSubgyrogroup G} [H.IsLSubgyrogroup] {a b : G} :
    -a + b ∈ H ↔ -b + a ∈ H := by
  rw [← leftCoset_eq_iff, ← leftCoset_eq_iff, eq_comm]

/-- Transitivity of the left-coset relation `-a + b ∈ H` for an $L$-subgyrogroup `H`. -/
theorem neg_add_mem_trans {H : AddSubgyrogroup G} [H.IsLSubgyrogroup] {a b c : G}
    (hab : -a + b ∈ H) (hbc : -b + c ∈ H) : -a + c ∈ H := by
  rw [← leftCoset_eq_iff] at hab hbc ⊢
  exact hab.trans hbc

/-- Any two left cosets of an $L$-subgyrogroup `H` are either equal or disjoint. -/
theorem leftCoset_disjoint_or_eq (H : AddSubgyrogroup G) [H.IsLSubgyrogroup] (a b : G) :
    leftCoset H a = leftCoset H b ∨ Disjoint (leftCoset H a) (leftCoset H b) := by
  by_cases h : Disjoint (leftCoset H a) (leftCoset H b)
  · exact Or.inr h
  · obtain ⟨c, hca, hcb⟩ := Set.not_disjoint_iff.mp h
    exact Or.inl ((leftCoset_add_eq_of_mem hca).symm.trans (leftCoset_add_eq_of_mem hcb))

/-- Distinct left cosets of an $L$-subgyrogroup `H` are pairwise disjoint. -/
theorem pairwiseDisjoint_range_leftCoset (H : AddSubgyrogroup G) [H.IsLSubgyrogroup] :
    (Set.range (leftCoset H)).PairwiseDisjoint id := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
  exact (leftCoset_disjoint_or_eq H a b).resolve_left hne

/-- The family `{leftCoset H a | a : G}` of left cosets of an $L$-subgyrogroup `H` forms a
partition of `G`. -/
theorem isPartition_range_leftCoset (H : AddSubgyrogroup G) [H.IsLSubgyrogroup] :
    Setoid.IsPartition (Set.range (leftCoset H)) := by
  refine ⟨?_, fun a ↦ ⟨leftCoset H a, ⟨⟨a, rfl⟩, self_mem_leftCoset H a⟩, ?_⟩⟩
  · rintro ⟨a, ha⟩
    exact (leftCoset_nonempty H a).ne_empty ha
  · rintro _ ⟨⟨b, rfl⟩, hab⟩
    exact (leftCoset_add_eq_of_mem hab).symm

end LSubgyrogroup

/-! ### Left Coset Setoid, Quotient Type, and Fiber Equivalence -/

section SetoidAndQuotient

variable {G : Type*} [AddZeroClass G] [Neg G] [AddGyrogroup G]

/-- The equivalence relation on `G` induced by the left cosets of an $L$-subgyrogroup `H`,
relating `a` and `b` when `-a + b ∈ H`. -/
@[expose]
def leftCosetSetoid (H : AddSubgyrogroup G) [H.IsLSubgyrogroup] : Setoid G where
  r a b := -a + b ∈ H
  iseqv :=
    { refl := fun a ↦ by
        rw [AddGyrogroup.neg_add_cancel]
        exact H.zero_mem
      symm := fun h ↦ neg_add_mem_comm.mp h
      trans := fun hab hbc ↦ neg_add_mem_trans hab hbc }

/-- Definitional characterization of `leftCosetSetoid H`. -/
theorem leftCosetSetoid_def (H : AddSubgyrogroup G) [H.IsLSubgyrogroup] (a b : G) :
    (leftCosetSetoid H).r a b ↔ -a + b ∈ H :=
  Iff.rfl

/-- Application of `leftCosetSetoid H` coincides with `-a + b ∈ H`. -/
theorem leftCosetSetoid_apply {H : AddSubgyrogroup G} [H.IsLSubgyrogroup] {a b : G} :
    leftCosetSetoid H a b ↔ -a + b ∈ H :=
  Iff.rfl

/-- Equivalence under `leftCosetSetoid H` coincides with equality of left cosets. -/
theorem leftCosetSetoid_iff_leftCoset_eq {H : AddSubgyrogroup G} [H.IsLSubgyrogroup] {a b : G} :
    leftCosetSetoid H a b ↔ leftCoset H a = leftCoset H b :=
  leftCoset_eq_iff.symm

/-- The equivalence classes of `leftCosetSetoid H` are precisely the left cosets of `H`. -/
theorem classes_leftCosetSetoid (H : AddSubgyrogroup G) [H.IsLSubgyrogroup] :
    (leftCosetSetoid H).classes = Set.range (leftCoset H) := by
  ext s
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    ext x
    change x ∈ leftCoset H y ↔ (leftCosetSetoid H).r x y
    rw [leftCosetSetoid_def, mem_leftCoset_iff]
    exact neg_add_mem_comm
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    ext x
    change x ∈ leftCoset H y ↔ (leftCosetSetoid H).r x y
    rw [leftCosetSetoid_def, mem_leftCoset_iff]
    exact neg_add_mem_comm

/-- The **left coset space** `CosetQuotient H` of an $L$-subgyrogroup `H` of `G`, defined as the
quotient `Quotient (leftCosetSetoid H)`. -/
abbrev CosetQuotient (H : AddSubgyrogroup G) [H.IsLSubgyrogroup] :=
  Quotient (leftCosetSetoid H)

namespace CosetQuotient

/-- The canonical quotient projection `CosetQuotient.mk H : G → CosetQuotient H` sending `a` to
its left coset equivalence class. -/
@[expose]
def mk (H : AddSubgyrogroup G) [H.IsLSubgyrogroup] (a : G) : CosetQuotient H :=
  Quotient.mk (leftCosetSetoid H) a

/-- Definitional identification of `CosetQuotient.mk H` with `Quotient.mk (leftCosetSetoid H)`. -/
theorem mk_def (H : AddSubgyrogroup G) [H.IsLSubgyrogroup] :
    mk H = Quotient.mk (leftCosetSetoid H) :=
  rfl

/-- Definitional identification of `CosetQuotient.mk H a` with
`Quotient.mk (leftCosetSetoid H) a`. -/
theorem mk_eq_quotient_mk (H : AddSubgyrogroup G) [H.IsLSubgyrogroup] (a : G) :
    mk H a = Quotient.mk (leftCosetSetoid H) a :=
  rfl

/-- Default inhabitant of `CosetQuotient H`, given by `mk H 0`. -/
instance instInhabited (H : AddSubgyrogroup G) [H.IsLSubgyrogroup] :
    Inhabited (CosetQuotient H) :=
  ⟨mk H 0⟩

/-- Two elements `a, b : G` have the same image under `mk H` if and only if `-a + b ∈ H`. -/
@[simp, grind =]
theorem mk_eq_mk_iff {H : AddSubgyrogroup G} [H.IsLSubgyrogroup] {a b : G} :
    mk H a = mk H b ↔ -a + b ∈ H :=
  Quotient.eq

/-- Quotient soundness for `CosetQuotient.mk H`: `-a + b ∈ H` implies `mk H a = mk H b`. -/
theorem sound {H : AddSubgyrogroup G} [H.IsLSubgyrogroup] {a b : G} (h : -a + b ∈ H) :
    mk H a = mk H b :=
  mk_eq_mk_iff.mpr h

/-- Quotient exactness for `CosetQuotient.mk H`: `mk H a = mk H b` implies `-a + b ∈ H`. -/
theorem exact {H : AddSubgyrogroup G} [H.IsLSubgyrogroup] {a b : G} (h : mk H a = mk H b) :
    -a + b ∈ H :=
  mk_eq_mk_iff.mp h

/-- Equality of quotient classes `mk H a = mk H b` is equivalent to equality of left cosets. -/
theorem mk_eq_mk_iff_leftCoset {H : AddSubgyrogroup G} [H.IsLSubgyrogroup] {a b : G} :
    mk H a = mk H b ↔ leftCoset H a = leftCoset H b :=
  mk_eq_mk_iff.trans leftCoset_eq_iff.symm

/-- Equality `mk H a = mk H b` holds if and only if `b ∈ leftCoset H a`. -/
theorem mk_eq_mk_iff_mem_leftCoset {H : AddSubgyrogroup G} [H.IsLSubgyrogroup] {a b : G} :
    mk H a = mk H b ↔ b ∈ leftCoset H a :=
  mk_eq_mk_iff.trans mem_leftCoset_iff.symm

/-- Translating `a` on the right by `h ∈ H` leaves its class `mk H a` unchanged. -/
@[simp]
theorem mk_add_of_mem {H : AddSubgyrogroup G} [H.IsLSubgyrogroup] (a : G) {h : G} (hh : h ∈ H) :
    mk H (a + h) = mk H a :=
  mk_eq_mk_iff_leftCoset.mpr (leftCoset_add_of_mem a hh)

/-- An element `a : G` maps to `mk H 0` if and only if `a ∈ H`. -/
theorem mk_eq_mk_zero_iff {H : AddSubgyrogroup G} [H.IsLSubgyrogroup] {a : G} :
    mk H a = mk H 0 ↔ a ∈ H := by
  rw [mk_eq_mk_iff, add_zero, H.neg_mem_iff]

/-- The class `mk H 0` equals `mk H a` if and only if `a ∈ H`. -/
theorem mk_zero_eq_mk_iff {H : AddSubgyrogroup G} [H.IsLSubgyrogroup] {a : G} :
    mk H 0 = mk H a ↔ a ∈ H := by
  rw [mk_eq_mk_iff, AddGyrogroup.neg_zero, zero_add]

/-- The canonical quotient projection `mk H : G → CosetQuotient H` is surjective. -/
@[simp]
theorem mk_surjective (H : AddSubgyrogroup G) [H.IsLSubgyrogroup] : Function.Surjective (mk H) :=
  Quotient.mk_surjective

/-- The range of `mk H` is all of `CosetQuotient H`. -/
@[simp]
theorem range_mk (H : AddSubgyrogroup G) [H.IsLSubgyrogroup] : Set.range (mk H) = Set.univ :=
  Set.range_eq_univ.mpr (mk_surjective H)

/-- Induction principle on `CosetQuotient H` via representatives `mk H a`. -/
@[elab_as_elim]
theorem inductionOn {H : AddSubgyrogroup G} [H.IsLSubgyrogroup]
    {C : CosetQuotient H → Prop} (q : CosetQuotient H) (h : ∀ a : G, C (mk H a)) : C q :=
  Quotient.inductionOn q h

/-- Applying `mk H` to `Quotient.out q` recovers `q`. -/
theorem out_eq {H : AddSubgyrogroup G} [H.IsLSubgyrogroup] (q : CosetQuotient H) :
    mk H q.out = q :=
  Quotient.out_eq q

/-- Evaluation of `Quotient.lift f hf` at `mk H a`. -/
@[simp]
theorem lift_mk {H : AddSubgyrogroup G} [H.IsLSubgyrogroup] {α : Sort*} (f : G → α)
    (hf : ∀ a b : G, (leftCosetSetoid H).r a b → f a = f b) (a : G) :
    Quotient.lift f hf (mk H a) = f a :=
  rfl

/-- The preimage of `{mk H a}` under `mk H` is the left coset `leftCoset H a`. -/
@[simp]
theorem preimage_singleton_mk_eq_leftCoset (H : AddSubgyrogroup G) [H.IsLSubgyrogroup] (a : G) :
    mk H ⁻¹' {mk H a} = leftCoset H a := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, mk_eq_mk_iff, mem_leftCoset_iff]
  exact neg_add_mem_comm

/-- The preimage of `{mk H 0}` under `mk H` is `(H : Set G)`. -/
theorem preimage_singleton_mk_zero (H : AddSubgyrogroup G) [H.IsLSubgyrogroup] :
    mk H ⁻¹' {mk H 0} = (H : Set G) := by
  rw [preimage_singleton_mk_eq_leftCoset, leftCoset_zero]

/-- The saturation `mk H ⁻¹' (mk H '' s)` of a subset `s` is the union of left cosets over `s`. -/
theorem preimage_image_mk_eq_biUnion_leftCoset (H : AddSubgyrogroup G) [H.IsLSubgyrogroup]
    (s : Set G) : mk H ⁻¹' (mk H '' s) = ⋃ a ∈ s, leftCoset H a := by
  ext x
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, exists_prop,
    mk_eq_mk_iff_mem_leftCoset]

/-- The saturation `mk H ⁻¹' (mk H '' s)` of a subset `s` equals the pointwise sum `s + H`. -/
theorem preimage_image_mk_eq_add (H : AddSubgyrogroup G) [H.IsLSubgyrogroup] (s : Set G) :
    mk H ⁻¹' (mk H '' s) = s + (H : Set G) := by
  rw [preimage_image_mk_eq_biUnion_leftCoset, add_leftCoset_eq_biUnion]

end CosetQuotient

/-- The canonical bijection `{x : G // CosetQuotient.mk H x = CosetQuotient.mk H a} ≃ H` between
any fiber of `CosetQuotient.mk H` and `H`, sending `⟨x, hx⟩` to `⟨-a + x, ...⟩` and `h` to
`⟨a + h, ...⟩`. -/
@[expose]
def fiberEquiv (H : AddSubgyrogroup G) [H.IsLSubgyrogroup] (a : G) :
    {x : G // CosetQuotient.mk H x = CosetQuotient.mk H a} ≃ H where
  toFun x := ⟨-a + x.1, mem_leftCoset_iff.mp (by
    rw [← CosetQuotient.preimage_singleton_mk_eq_leftCoset]
    exact x.2)⟩
  invFun h := ⟨a + h.1, CosetQuotient.mk_add_of_mem a h.2⟩
  left_inv x := Subtype.ext (AddGyrogroup.add_neg_cancel_left a x.1)
  right_inv h := Subtype.ext (AddGyrogroup.neg_add_cancel_left a h.1)

/-- Underlying element of `G` for `fiberEquiv H a x`. -/
@[simp, norm_cast, grind =]
theorem coe_fiberEquiv {H : AddSubgyrogroup G} [H.IsLSubgyrogroup] (a : G)
    (x : {x : G // CosetQuotient.mk H x = CosetQuotient.mk H a}) :
    (fiberEquiv H a x : G) = -a + x.1 :=
  rfl

/-- Underlying element of `G` for `(fiberEquiv H a).symm h`. -/
@[simp, norm_cast, grind =]
theorem coe_fiberEquiv_symm {H : AddSubgyrogroup G} [H.IsLSubgyrogroup] (a : G) (h : H) :
    ((fiberEquiv H a).symm h : G) = a + h.1 :=
  rfl

end SetoidAndQuotient

section QuotientEquivs

/-- The coset quotient by the trivial subgyrogroup `⊥` is in canonical bijection with `G`. -/
@[expose]
def cosetQuotientBotEquiv (G : Type*) [AddZeroClass G] [Neg G] [AddGyrogroup G] :
    CosetQuotient (⊥ : AddSubgyrogroup G) ≃ G where
  toFun := Quotient.lift id fun a b hab ↦ by
    have hab' : -a + b ∈ (⊥ : AddSubgyrogroup G) := hab
    rw [mem_bot] at hab'
    calc a = a + 0 := (add_zero a).symm
      _ = a + (-a + b) := by rw [hab']
      _ = b := AddGyrogroup.add_neg_cancel_left a b
  invFun := CosetQuotient.mk (⊥ : AddSubgyrogroup G)
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv _ := rfl

/-- Evaluation of `cosetQuotientBotEquiv G` at `CosetQuotient.mk ⊥ a`. -/
@[simp]
theorem cosetQuotientBotEquiv_mk {G : Type*} [AddZeroClass G] [Neg G] [AddGyrogroup G] (a : G) :
    cosetQuotientBotEquiv G (CosetQuotient.mk ⊥ a) = a :=
  rfl

/-- Evaluation of `(cosetQuotientBotEquiv G).symm` at `a`. -/
@[simp]
theorem cosetQuotientBotEquiv_symm_apply {G : Type*} [AddZeroClass G] [Neg G] [AddGyrogroup G] (a
    : G) :
    (cosetQuotientBotEquiv G).symm a = CosetQuotient.mk ⊥ a :=
  rfl

/-- The coset quotient by the improper subgyrogroup `⊤` has a unique element
`CosetQuotient.mk ⊤ 0`. -/
instance instUniqueCosetQuotientTop (G : Type*) [AddZeroClass G] [Neg G] [AddGyrogroup G] :
    Unique (CosetQuotient (⊤ : AddSubgyrogroup G)) where
  default := CosetQuotient.mk ⊤ 0
  uniq q := Quotient.inductionOn q fun _ ↦ CosetQuotient.mk_eq_mk_iff.mpr (mem_top _)

end QuotientEquivs

section QuotientProd

variable {G₁ G₂ : Type*} [AddZeroClass G₁] [Neg G₁] [AddGyrogroup G₁] [AddZeroClass G₂] [Neg G₂]
    [AddGyrogroup G₂]

/-- The coset quotient of a direct product by a product $L$-subgyrogroup `H₁.prod H₂` decomposes
as the product of the factor coset quotients. -/
@[expose]
def cosetQuotientProdEquiv (H₁ : AddSubgyrogroup G₁) (H₂ : AddSubgyrogroup G₂)
    [H₁.IsLSubgyrogroup] [H₂.IsLSubgyrogroup] :
    CosetQuotient (H₁.prod H₂) ≃ CosetQuotient H₁ × CosetQuotient H₂ where
  toFun := Quotient.lift (fun p : G₁ × G₂ ↦ (CosetQuotient.mk H₁ p.1, CosetQuotient.mk H₂ p.2))
    fun p q hpq ↦ by
      have hpq' : -p + q ∈ H₁.prod H₂ := hpq
      rw [mem_prod] at hpq'
      exact Prod.ext (CosetQuotient.mk_eq_mk_iff.mpr hpq'.1)
        (CosetQuotient.mk_eq_mk_iff.mpr hpq'.2)
  invFun pq := Quotient.liftOn₂ pq.1 pq.2 (fun a b ↦ CosetQuotient.mk (H₁.prod H₂) (a, b))
    fun a₁ b₁ a₂ b₂ ha hb ↦ by
      have ha' : -a₁ + a₂ ∈ H₁ := ha
      have hb' : -b₁ + b₂ ∈ H₂ := hb
      rw [CosetQuotient.mk_eq_mk_iff, mem_prod]
      exact ⟨ha', hb'⟩
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv pq := by
    rcases pq with ⟨q₁, q₂⟩
    induction q₁ using Quotient.inductionOn with | h a =>
    induction q₂ using Quotient.inductionOn with | h b => rfl

/-- Evaluation of `cosetQuotientProdEquiv H₁ H₂` at `CosetQuotient.mk (H₁.prod H₂) p`. -/
@[simp]
theorem cosetQuotientProdEquiv_mk (H₁ : AddSubgyrogroup G₁) (H₂ : AddSubgyrogroup G₂)
    [H₁.IsLSubgyrogroup] [H₂.IsLSubgyrogroup] (p : G₁ × G₂) :
    cosetQuotientProdEquiv H₁ H₂ (CosetQuotient.mk (H₁.prod H₂) p) =
      (CosetQuotient.mk H₁ p.1, CosetQuotient.mk H₂ p.2) :=
  rfl

/-- Evaluation of `(cosetQuotientProdEquiv H₁ H₂).symm` at a pair of quotient classes. -/
@[simp]
theorem cosetQuotientProdEquiv_symm_mk (H₁ : AddSubgyrogroup G₁) (H₂ : AddSubgyrogroup G₂)
    [H₁.IsLSubgyrogroup] [H₂.IsLSubgyrogroup] (a : G₁) (b : G₂) :
    (cosetQuotientProdEquiv H₁ H₂).symm (CosetQuotient.mk H₁ a, CosetQuotient.mk H₂ b) =
      CosetQuotient.mk (H₁.prod H₂) (a, b) :=
  rfl

end QuotientProd

end AddSubgyrogroup

/-! ### Concrete Coset Quotient Witnesses on `MobiusDisk × ℝ` and `MobiusDisk` -/

namespace MobiusDisk

/-- Left cosets of `mobiusDiskProdLeft` in `MobiusDisk × ℝ` are horizontal fibers
`{q | q.2 = p.2}`. -/
theorem leftCoset_mobiusDiskProdLeft (p : MobiusDisk × ℝ) :
    AddSubgyrogroup.leftCoset mobiusDiskProdLeft p = {q : MobiusDisk × ℝ | q.2 = p.2} := by
  ext q
  rw [AddSubgyrogroup.mem_leftCoset_iff, mem_mobiusDiskProdLeft, Set.mem_ofPred_eq]
  change -p.2 + q.2 = 0 ↔ q.2 = p.2
  exact neg_add_eq_zero.trans eq_comm

/-- The coset quotient `AddSubgyrogroup.CosetQuotient mobiusDiskProdLeft` of the non-group
`MobiusDisk × ℝ` by the infinite non-group $L$-subgyrogroup `mobiusDiskProdLeft` is canonically
in bijection with `ℝ`. -/
@[expose]
noncomputable def mobiusDiskProdLeftQuotientEquiv :
    AddSubgyrogroup.CosetQuotient mobiusDiskProdLeft ≃ ℝ where
  toFun := Quotient.lift (fun p : MobiusDisk × ℝ ↦ p.2) fun p q hpq ↦ by
    have hpq' : -p + q ∈ mobiusDiskProdLeft := hpq
    rw [mem_mobiusDiskProdLeft] at hpq'
    change -p.2 + q.2 = 0 at hpq'
    exact neg_add_eq_zero.mp hpq'
  invFun r := AddSubgyrogroup.CosetQuotient.mk mobiusDiskProdLeft (0, r)
  left_inv q := by
    induction q using AddSubgyrogroup.CosetQuotient.inductionOn with
    | h p =>
      dsimp only
      rw [AddSubgyrogroup.CosetQuotient.mk_eq_mk_iff, mem_mobiusDiskProdLeft]
      simp
  right_inv _ := rfl

/-- Evaluation of `mobiusDiskProdLeftQuotientEquiv` on a quotient class. -/
@[simp]
theorem mobiusDiskProdLeftQuotientEquiv_mk (p : MobiusDisk × ℝ) :
    mobiusDiskProdLeftQuotientEquiv
      (AddSubgyrogroup.CosetQuotient.mk mobiusDiskProdLeft p) = p.2 :=
  rfl

/-- Evaluation of `mobiusDiskProdLeftQuotientEquiv.symm` on `r : ℝ`. -/
@[simp]
theorem mobiusDiskProdLeftQuotientEquiv_symm_apply (r : ℝ) :
    mobiusDiskProdLeftQuotientEquiv.symm r =
      AddSubgyrogroup.CosetQuotient.mk mobiusDiskProdLeft (0, r) :=
  rfl

/-- Left cosets of `mobiusDiskProdRight` in `MobiusDisk × ℝ` are vertical fibers
`{q | q.1 = p.1}`. -/
theorem leftCoset_mobiusDiskProdRight (p : MobiusDisk × ℝ) :
    AddSubgyrogroup.leftCoset mobiusDiskProdRight p = {q : MobiusDisk × ℝ | q.1 = p.1} := by
  ext q
  rw [AddSubgyrogroup.mem_leftCoset_iff, mem_mobiusDiskProdRight, Set.mem_ofPred_eq]
  change -p.1 + q.1 = 0 ↔ q.1 = p.1
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, AddGyrogroup.neg_add_cancel]⟩
  calc q.1 = -(-p.1) := AddGyrogroup.eq_neg_of_add_eq_zero_right h
    _ = p.1 := AddGyrogroup.neg_neg p.1

/-- The coset quotient `AddSubgyrogroup.CosetQuotient mobiusDiskProdRight` of `MobiusDisk × ℝ` by
`mobiusDiskProdRight` is canonically in bijection with `MobiusDisk`. -/
@[expose]
noncomputable def mobiusDiskProdRightQuotientEquiv :
    AddSubgyrogroup.CosetQuotient mobiusDiskProdRight ≃ MobiusDisk where
  toFun := Quotient.lift (fun p : MobiusDisk × ℝ ↦ p.1) fun p q hpq ↦ by
    have hpq' : -p + q ∈ mobiusDiskProdRight := hpq
    rw [mem_mobiusDiskProdRight] at hpq'
    change -p.1 + q.1 = 0 at hpq'
    calc p.1 = -(-p.1) := (AddGyrogroup.neg_neg p.1).symm
      _ = q.1 := (AddGyrogroup.eq_neg_of_add_eq_zero_right hpq').symm
  invFun z := AddSubgyrogroup.CosetQuotient.mk mobiusDiskProdRight (z, 0)
  left_inv q := by
    induction q using AddSubgyrogroup.CosetQuotient.inductionOn with
    | h p =>
      dsimp only
      rw [AddSubgyrogroup.CosetQuotient.mk_eq_mk_iff, mem_mobiusDiskProdRight]
      simp
  right_inv _ := rfl

/-- Evaluation of `mobiusDiskProdRightQuotientEquiv` on a quotient class. -/
@[simp]
theorem mobiusDiskProdRightQuotientEquiv_mk (p : MobiusDisk × ℝ) :
    mobiusDiskProdRightQuotientEquiv
      (AddSubgyrogroup.CosetQuotient.mk mobiusDiskProdRight p) = p.1 :=
  rfl

/-- Evaluation of `mobiusDiskProdRightQuotientEquiv.symm` on `z : MobiusDisk`. -/
@[simp]
theorem mobiusDiskProdRightQuotientEquiv_symm_apply (z : MobiusDisk) :
    mobiusDiskProdRightQuotientEquiv.symm z =
      AddSubgyrogroup.CosetQuotient.mk mobiusDiskProdRight (z, 0) :=
  rfl

/-- Sharpness witness for the $L$-subgyrogroup hypothesis: for the non-$L$-subgyrogroup
`mobiusRealAxis`, there exist `a, b : MobiusDisk` with `b ∈ leftCoset mobiusRealAxis a` yet
`leftCoset mobiusRealAxis b ≠ leftCoset mobiusRealAxis a`. -/
theorem exists_mem_leftCoset_leftCoset_ne_mobiusRealAxis :
    ∃ a b : MobiusDisk,
      b ∈ AddSubgyrogroup.leftCoset mobiusRealAxis a ∧
        AddSubgyrogroup.leftCoset mobiusRealAxis b ≠
          AddSubgyrogroup.leftCoset mobiusRealAxis a := by
  let a : MobiusDisk := ⟨Complex.I / 2, by norm_num⟩
  let h : MobiusDisk := ⟨(1 : ℂ) / 2, by norm_num⟩
  have hh : h ∈ mobiusRealAxis := by simp [h]
  refine ⟨a, a + h, AddSubgyrogroup.mem_leftCoset hh, fun heq ↦ ?_⟩
  have hmem : a + (h + h) ∈ AddSubgyrogroup.leftCoset mobiusRealAxis a :=
    AddSubgyrogroup.mem_leftCoset (mobiusRealAxis.add_mem hh hh)
  rw [← heq, AddSubgyrogroup.mem_leftCoset_iff, ← AddGyrogroup.gyr_apply_eq,
    mem_mobiusRealAxis, val_gyr] at hmem
  have him :
      (((1 + a.val * starRingEnd ℂ h.val) /
          (1 + starRingEnd ℂ a.val * h.val)) * h.val).im = 0 :=
    hmem
  dsimp only [a, h] at him
  simp only [map_div₀, map_one, map_ofNat, Complex.conj_I] at him
  have hden : 1 + -Complex.I / 2 * (1 / 2 : ℂ) ≠ 0 := by
    intro hd
    have hre := congrArg Complex.re hd
    norm_num at hre
  have hmul :
      ((1 + Complex.I / 2 * (1 / 2 : ℂ)) / (1 + -Complex.I / 2 * (1 / 2 : ℂ))) * (1 / 2 : ℂ) =
        (15 : ℂ) / 34 + (4 / 17 : ℂ) * Complex.I := by
    rw [div_mul_eq_mul_div, div_eq_iff hden]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hmul] at him
  norm_num at him

/-- The left cosets of the non-$L$-subgyrogroup `mobiusRealAxis` do not partition `MobiusDisk`:
there exist two left cosets that are neither equal nor disjoint. -/
theorem not_leftCoset_disjoint_or_eq_mobiusRealAxis :
    ∃ a b : MobiusDisk,
      AddSubgyrogroup.leftCoset mobiusRealAxis a ≠
          AddSubgyrogroup.leftCoset mobiusRealAxis b ∧
        ¬ Disjoint (AddSubgyrogroup.leftCoset mobiusRealAxis a)
          (AddSubgyrogroup.leftCoset mobiusRealAxis b) := by
  obtain ⟨a, b, hb, hne⟩ := exists_mem_leftCoset_leftCoset_ne_mobiusRealAxis
  refine ⟨a, b, hne.symm, ?_⟩
  rw [Set.not_disjoint_iff]
  exact ⟨b, hb, AddSubgyrogroup.self_mem_leftCoset mobiusRealAxis b⟩

end MobiusDisk

end PaperLib
