module

public import PaperLib.Algebra.NonAssociative.Gyrogroup.Basic

/-!
# Subgyrogroups and $L$-Subgyrogroups

Substructures of additive gyrogroups `(G, +, 0, -, gyr)`: bundled `PaperLib.AddSubgyrogroup G`, the
subgyrogroup criterion characterizing subgyrogroups by closure under `+` and `-`, the complete
lattice structure on `PaperLib.AddSubgyrogroup G`, direct products, inclusions of `AddSubgroup G`,
the $L$-subgyrogroup class `PaperLib.AddSubgyrogroup.IsLSubgyrogroup`, and concrete infinite
non-group and non-$L$-subgyrogroup witnesses on `PaperLib.MobiusDisk` and `PaperLib.MobiusDisk × ℝ`.

## Main definitions

- `PaperLib.AddSubgyrogroup`, `PaperLib.AddSubgyrogroup.gyrRestr`,
  `PaperLib.AddSubgyrogroup.instAddGyrogroup`: bundled subgyrogroups, restricted gyration
  automorphisms, and inherited `PaperLib.AddGyrogroup` structure.
- `PaperLib.IsAddSubgyrogroup`, `PaperLib.AddSubgyrogroup.ofClosed`: set-level subgyrogroup
  predicate and construction from closed subsets.
- `PaperLib.AddSubgyrogroup.instCompleteLattice`, `PaperLib.AddSubgyrogroup.closure`,
  `PaperLib.AddSubgyrogroup.gi`, `PaperLib.AddSubgyrogroup.prod`,
  `PaperLib.AddSubgroup.toAddSubgyrogroup`: complete lattice structure, generated subgyrogroups,
  direct products, and embeddings of additive subgroups.
- `PaperLib.AddSubgyrogroup.IsLSubgyrogroup`: $L$-subgyrogroup typeclass.
- `PaperLib.MobiusDisk.mobiusDiskProdLeft`, `PaperLib.MobiusDisk.mobiusDiskProdRight`,
  `PaperLib.MobiusDisk.mobiusRealAxis`: concrete subgyrogroup witnesses.

## Main results

- `PaperLib.isAddSubgyrogroup_iff_closed`, `PaperLib.isAddSubgyrogroup_iff_exists`: the
  subgyrogroup criterion.
- `PaperLib.AddSubgyrogroup.isLSubgyrogroup_iff_gyr_mem`,
  `PaperLib.AddSubgyrogroup.instIsLSubgyrogroupTop`,
  `PaperLib.AddSubgyrogroup.instIsLSubgyrogroupBot`,
  `PaperLib.AddSubgroup.instIsLSubgyrogroupToAddSubgyrogroup`,
  `PaperLib.AddSubgyrogroup.IsLSubgyrogroup.prod`: $L$-subgyrogroup characterization and closure
  properties.
- `PaperLib.MobiusDisk.not_add_assoc_mobiusDiskProdLeft`,
  `PaperLib.MobiusDisk.not_isLSubgyrogroup_mobiusRealAxis`: non-associative $L$-subgyrogroup and
  non-$L$-subgyrogroup witnesses.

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

namespace PaperLib

/-! ### Bundled Additive Subgyrogroups -/

/-- An **additive subgyrogroup** of an additive gyrogroup `G` is a subset containing `0` and
closed under `+` and `-`. By the subgyrogroup criterion, such subsets are automatically closed
under all gyrations `AddGyrogroup.gyr a b` and inherit an `AddGyrogroup` structure. -/
structure AddSubgyrogroup (G : Type*) [AddZeroClass G] [Neg G] [AddGyrogroup G] where
  /-- The underlying subset of `G`. -/
  carrier : Set G
  /-- An additive subgyrogroup contains `0`. -/
  zero_mem' : (0 : G) ∈ carrier
  /-- An additive subgyrogroup is closed under addition. -/
  add_mem' : ∀ {a b : G}, a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  /-- An additive subgyrogroup is closed under negation. -/
  neg_mem' : ∀ {a : G}, a ∈ carrier → -a ∈ carrier

namespace AddSubgyrogroup

section Basic

variable {G : Type*} [AddZeroClass G] [Neg G] [AddGyrogroup G]

/-- `SetLike` instance for additive subgyrogroups of `G`. -/
instance instSetLike : SetLike (AddSubgyrogroup G) G where
  coe H := H.carrier
  coe_injective H K h := by cases H; cases K; congr

/-- Inclusion partial order on `AddSubgyrogroup G`. -/
instance instPartialOrder : PartialOrder (AddSubgyrogroup G) :=
  .ofSetLike (AddSubgyrogroup G)

initialize_simps_projections AddSubgyrogroup (carrier → coe, as_prefix coe)

/-- `AddSubmonoidClass` instance for `AddSubgyrogroup G`, providing `AddMemClass` and
`ZeroMemClass`. -/
instance instAddSubmonoidClass : AddSubmonoidClass (AddSubgyrogroup G) G where
  zero_mem H := H.zero_mem'
  add_mem {H} := H.add_mem'

/-- `NegMemClass` instance for `AddSubgyrogroup G`. -/
instance instNegMemClass : NegMemClass (AddSubgyrogroup G) G where
  neg_mem {H} := H.neg_mem'

/-- `CanLift` instance from subsets closed under `0`, `+`, `-` to `AddSubgyrogroup G`. -/
instance (priority := 100) instCanLift :
    CanLift (Set G) (AddSubgyrogroup G) (↑)
      (fun s ↦ (0 : G) ∈ s ∧ (∀ {a b : G}, a ∈ s → b ∈ s → a + b ∈ s) ∧
        ∀ {a : G}, a ∈ s → -a ∈ s) where
  prf s h := ⟨⟨s, h.1, h.2.1, h.2.2⟩, rfl⟩

/-- Two additive subgyrogroups are equal if they have the same elements. -/
@[ext]
theorem ext {H K : AddSubgyrogroup G} (h : ∀ x : G, x ∈ H ↔ x ∈ K) : H = K :=
  SetLike.ext h

/-- Membership in `H.carrier` coincides with membership in `H`. -/
@[simp, grind =]
theorem mem_carrier {H : AddSubgyrogroup G} {x : G} : x ∈ H.carrier ↔ x ∈ H :=
  Iff.rfl

@[simp]
theorem mem_mk {s : Set G} (h0 ha hn) {x : G} : x ∈ mk s h0 ha hn ↔ x ∈ s :=
  Iff.rfl

@[simp, norm_cast]
theorem coe_set_mk {s : Set G} (h0 ha hn) : (mk s h0 ha hn : Set G) = s :=
  rfl

@[simp]
theorem mk_le_mk {s t : Set G} (h0 ha hn h0' ha' hn') :
    mk s h0 ha hn ≤ mk t h0' ha' hn' ↔ s ⊆ t :=
  Iff.rfl

/-- Copy of an additive subgyrogroup with a new `carrier` definitionally equal to a given set. -/
@[expose, simps]
protected def copy (H : AddSubgyrogroup G) (s : Set G) (hs : s = H) : AddSubgyrogroup G where
  carrier := s
  zero_mem' := hs.symm ▸ H.zero_mem'
  add_mem' := hs.symm ▸ H.add_mem'
  neg_mem' := hs.symm ▸ H.neg_mem'

/-- Replacing the carrier of `H` with an equal set produces an equal `AddSubgyrogroup`. -/
theorem copy_eq (H : AddSubgyrogroup G) (s : Set G) (hs : s = (H : Set G)) :
    H.copy s hs = H :=
  SetLike.coe_injective hs

variable (H : AddSubgyrogroup G)

/-- An additive subgyrogroup contains `0`. -/
protected theorem zero_mem : (0 : G) ∈ H :=
  zero_mem H

/-- An additive subgyrogroup is closed under addition. -/
protected theorem add_mem {a b : G} : a ∈ H → b ∈ H → a + b ∈ H :=
  add_mem

/-- An additive subgyrogroup is closed under negation. -/
protected theorem neg_mem {a : G} : a ∈ H → -a ∈ H :=
  neg_mem

/-- Membership in an additive subgyrogroup is invariant under negation. -/
@[simp]
protected theorem neg_mem_iff {a : G} : -a ∈ H ↔ a ∈ H :=
  ⟨fun ha ↦ AddGyrogroup.neg_neg a ▸ H.neg_mem ha, H.neg_mem⟩

/-- Left cancellation for membership in an additive subgyrogroup. -/
theorem add_mem_cancel_left {a b : G} (ha : a ∈ H) : a + b ∈ H ↔ b ∈ H :=
  ⟨fun hab ↦ AddGyrogroup.neg_add_cancel_left a b ▸ H.add_mem (H.neg_mem ha) hab,
    fun hb ↦ H.add_mem ha hb⟩

/-- Left cancellation with negated left term for membership in an additive subgyrogroup. -/
theorem neg_add_mem_cancel_left {a b : G} (ha : a ∈ H) : -a + b ∈ H ↔ b ∈ H :=
  ⟨fun hab ↦ AddGyrogroup.add_neg_cancel_left a b ▸ H.add_mem ha hab,
    fun hb ↦ H.add_mem (H.neg_mem ha) hb⟩

/-- Right cancellation for membership in an additive subgyrogroup. -/
theorem add_mem_cancel_right {a b : G} (hb : b ∈ H) : a + b ∈ H ↔ a ∈ H := by
  refine ⟨fun hab ↦ ?_, fun ha ↦ H.add_mem ha hb⟩
  have hcancel : (a + b) + AddGyrogroup.gyr a b (-b) = a := by
    rw [← AddGyrogroup.add_assoc_gyr, AddGyrogroup.add_neg_cancel, add_zero]
  rw [← AddGyrogroup.gyr_add_left a b] at hcancel
  rw [← hcancel]
  exact H.add_mem hab (by
    rw [AddGyrogroup.gyr_apply_eq]
    exact H.add_mem (H.neg_mem (H.add_mem hab hb))
      (H.add_mem hab (H.add_mem hb (H.neg_mem hb))))

/-- An additive subgyrogroup inherits a zero element. -/
instance zero : Zero H :=
  ⟨⟨0, H.zero_mem⟩⟩

/-- An additive subgyrogroup inherits an addition operation. -/
instance add : Add H :=
  ⟨fun a b ↦ ⟨a.1 + b.1, H.add_mem a.2 b.2⟩⟩

/-- An additive subgyrogroup inherits a negation operation. -/
instance neg : Neg H :=
  ⟨fun a ↦ ⟨-a.1, H.neg_mem a.2⟩⟩

@[simp, norm_cast]
theorem coe_zero : ((0 : H) : G) = 0 :=
  rfl

@[simp, norm_cast]
theorem coe_add (x y : H) : (↑(x + y) : G) = ↑x + ↑y :=
  rfl

@[simp, norm_cast]
theorem coe_neg (x : H) : (↑(-x) : G) = -↑x :=
  rfl

@[norm_cast]
theorem coe_mk (x : G) (hx : x ∈ H) : ((⟨x, hx⟩ : H) : G) = x :=
  rfl

@[simp]
theorem mk_eq_zero {x : G} (hx : x ∈ H) : (⟨x, hx⟩ : H) = 0 ↔ x = 0 :=
  Subtype.ext_iff

variable {H}

/-- An additive subgyrogroup is closed under all gyrations with parameters in `H`. -/
theorem gyr_mem {a b h : G} (ha : a ∈ H) (hb : b ∈ H) (hh : h ∈ H) :
    AddGyrogroup.gyr a b h ∈ H := by
  rw [AddGyrogroup.gyr_apply_eq]
  exact H.add_mem (H.neg_mem (H.add_mem ha hb)) (H.add_mem ha (H.add_mem hb hh))

/-- An additive subgyrogroup is closed under all inverse gyrations `(gyr a b).symm` with
parameters in `H`. -/
theorem gyr_symm_mem {a b h : G} (ha : a ∈ H) (hb : b ∈ H) (hh : h ∈ H) :
    (AddGyrogroup.gyr a b).symm h ∈ H := by
  rw [AddGyrogroup.gyr_symm_eq]
  exact H.gyr_mem ha (H.gyr_mem ha hb (H.neg_mem hb)) hh

/-- For `a, b ∈ H`, gyration membership `(gyr a b) h ∈ H` is equivalent to `h ∈ H`. -/
@[simp]
theorem gyr_mem_iff {a b h : G} (ha : a ∈ H) (hb : b ∈ H) :
    AddGyrogroup.gyr a b h ∈ H ↔ h ∈ H :=
  ⟨fun hmem ↦ by
    simpa only [AddEquiv.symm_apply_apply] using H.gyr_symm_mem ha hb hmem,
    H.gyr_mem ha hb⟩

/-- For `a, b ∈ H`, inverse gyration membership `(gyr a b).symm h ∈ H` is equivalent to
`h ∈ H`. -/
@[simp]
theorem gyr_symm_mem_iff {a b h : G} (ha : a ∈ H) (hb : b ∈ H) :
    (AddGyrogroup.gyr a b).symm h ∈ H ↔ h ∈ H :=
  ⟨fun hmem ↦ by
    simpa only [AddEquiv.apply_symm_apply] using H.gyr_mem ha hb hmem,
    H.gyr_symm_mem ha hb⟩

/-- For `a, b ∈ H`, `AddGyrogroup.gyr a b` maps `H` bijectively onto `H`. -/
theorem gyr_image_eq {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    AddGyrogroup.gyr a b '' (H : Set G) = H := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨(AddGyrogroup.gyr a b).symm y, H.gyr_symm_mem ha hb hy,
    AddEquiv.apply_symm_apply _ _⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact H.gyr_mem ha hb hx

variable (H)

/-- Restriction of the Thomas gyration automorphism `AddGyrogroup.gyr a.1 b.1` to an additive
subgyrogroup `H`. -/
@[expose]
def gyrRestr (a b : H) : H ≃+ H where
  toFun u := ⟨AddGyrogroup.gyr a.1 b.1 u.1, H.gyr_mem a.2 b.2 u.2⟩
  invFun u := ⟨(AddGyrogroup.gyr a.1 b.1).symm u.1, H.gyr_symm_mem a.2 b.2 u.2⟩
  left_inv u := Subtype.ext ((AddGyrogroup.gyr a.1 b.1).left_inv u.1)
  right_inv u := Subtype.ext ((AddGyrogroup.gyr a.1 b.1).right_inv u.1)
  map_add' u v := Subtype.ext (map_add (AddGyrogroup.gyr a.1 b.1) u.1 v.1)

@[simp, norm_cast, grind =]
theorem coe_gyrRestr (a b u : H) :
    (H.gyrRestr a b u : G) = AddGyrogroup.gyr (a : G) (b : G) (u : G) :=
  rfl

@[simp, norm_cast, grind =]
theorem coe_gyrRestr_symm (a b u : H) :
    ((H.gyrRestr a b).symm u : G) = (AddGyrogroup.gyr (a : G) (b : G)).symm (u : G) :=
  rfl

/-- Every additive subgyrogroup `H` inherits an `AddZeroClass` structure from `G`. -/
instance instAddZeroClass : AddZeroClass H where
  zero := 0
  add := (· + ·)
  zero_add x := Subtype.ext (zero_add (x : G))
  add_zero x := Subtype.ext (add_zero (x : G))

/-- Every additive subgyrogroup `H` inherits an `AddGyrogroup` structure from `G`. -/
instance instAddGyrogroup : AddGyrogroup H where
  gyr := H.gyrRestr
  neg_add_cancel x := Subtype.ext (AddGyrogroup.neg_add_cancel (x : G))
  add_neg_cancel x := Subtype.ext (AddGyrogroup.add_neg_cancel (x : G))
  add_assoc_gyr x y z := Subtype.ext (AddGyrogroup.add_assoc_gyr (x : G) (y : G) (z : G))
  gyr_add_left x y := AddEquiv.ext fun u ↦
    Subtype.coe_injective
      (DFunLike.congr_fun (AddGyrogroup.gyr_add_left (x : G) (y : G)) (u : G))

/-- Definitional identification of `AddGyrogroup.gyr` on `H` with `H.gyrRestr`. -/
theorem gyr_def (a b : H) : AddGyrogroup.gyr a b = H.gyrRestr a b :=
  rfl

end Basic

end AddSubgyrogroup

namespace Subtype

variable {G : Type*} [AddZeroClass G] [Neg G] [AddGyrogroup G] {H : AddSubgyrogroup G}

/-- Coercion of `AddGyrogroup.gyr a b u` from an additive subgyrogroup `H` to `G`. -/
@[simp, norm_cast, grind =]
theorem coe_gyr (a b u : H) :
    ((AddGyrogroup.gyr a b u : H) : G) = AddGyrogroup.gyr (a : G) (b : G) (u : G) :=
  rfl

/-- Coercion of `(AddGyrogroup.gyr a b).symm u` from an additive subgyrogroup `H` to `G`. -/
@[simp, norm_cast, grind =]
theorem coe_gyr_symm (a b u : H) :
    (((AddGyrogroup.gyr a b).symm u : H) : G) =
      (AddGyrogroup.gyr (a : G) (b : G)).symm (u : G) :=
  rfl

end Subtype

/-! ### Set-Level Predicate and the Subgyrogroup Criterion -/

/-- A subset `S` of an additive gyrogroup `G` is an **additive subgyrogroup**
(`IsAddSubgyrogroup S`) if it is nonempty, closed under `+` and `-`, and invariant under
`AddGyrogroup.gyr a b` for all `a, b ∈ S`. -/
@[expose]
def IsAddSubgyrogroup {G : Type*} [AddZeroClass G] [Neg G] [AddGyrogroup G] (S : Set G) : Prop :=
  S.Nonempty ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) ∧ (∀ a ∈ S, -a ∈ S) ∧
    ∀ a ∈ S, ∀ b ∈ S, AddGyrogroup.gyr a b '' S = S

/-- Definitional characterization of `IsAddSubgyrogroup S`. -/
theorem isAddSubgyrogroup_def {G : Type*} [AddZeroClass G] [Neg G] [AddGyrogroup G] (S : Set G) :
    IsAddSubgyrogroup S ↔
      S.Nonempty ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) ∧ (∀ a ∈ S, -a ∈ S) ∧
        ∀ a ∈ S, ∀ b ∈ S, AddGyrogroup.gyr a b '' S = S :=
  Iff.rfl

namespace AddSubgyrogroup

section OfClosed

variable {G : Type*} [AddZeroClass G] [Neg G] [AddGyrogroup G]

/-- Construct an `AddSubgyrogroup G` from a nonempty subset closed under `+` and `-`. -/
@[expose]
def ofClosed (S : Set G) (hne : S.Nonempty) (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S)
    (hneg : ∀ a ∈ S, -a ∈ S) : AddSubgyrogroup G where
  carrier := S
  zero_mem' := by
    obtain ⟨x, hx⟩ := hne
    simpa only [AddGyrogroup.neg_add_cancel] using hadd (-x) (hneg x hx) x hx
  add_mem' ha hb := hadd _ ha _ hb
  neg_mem' ha := hneg _ ha

@[simp, norm_cast]
theorem coe_ofClosed (S : Set G) (hne : S.Nonempty) (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S)
    (hneg : ∀ a ∈ S, -a ∈ S) : (ofClosed S hne hadd hneg : Set G) = S :=
  rfl

@[simp, grind =]
theorem mem_ofClosed {S : Set G} (hne : S.Nonempty) (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S)
    (hneg : ∀ a ∈ S, -a ∈ S) {x : G} : x ∈ ofClosed S hne hadd hneg ↔ x ∈ S :=
  Iff.rfl

/-- The carrier of every bundled `AddSubgyrogroup G` satisfies `IsAddSubgyrogroup`. -/
theorem coe_isAddSubgyrogroup (H : AddSubgyrogroup G) : IsAddSubgyrogroup (H : Set G) :=
  ⟨⟨0, H.zero_mem⟩, fun _ ha _ hb ↦ H.add_mem ha hb, fun _ ha ↦ H.neg_mem ha,
    fun _ ha _ hb ↦ H.gyr_image_eq ha hb⟩

end OfClosed

end AddSubgyrogroup

/-- **Subgyrogroup criterion**: a subset `S` of an additive gyrogroup `G` is a subgyrogroup
(`IsAddSubgyrogroup S`) if and only if `S` is nonempty and closed under `+` and `-`. -/
theorem isAddSubgyrogroup_iff_closed {G : Type*} [AddZeroClass G] [Neg G] [AddGyrogroup G] (S
    : Set G) :
    IsAddSubgyrogroup S ↔
      S.Nonempty ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) ∧ (∀ a ∈ S, -a ∈ S) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩, fun ⟨hne, hadd, hneg⟩ ↦ ?_⟩
  exact AddSubgyrogroup.coe_isAddSubgyrogroup (AddSubgyrogroup.ofClosed S hne hadd hneg)

/-- A subset `S` satisfies `IsAddSubgyrogroup S` if and only if it is the carrier of some
bundled `AddSubgyrogroup G`. -/
theorem isAddSubgyrogroup_iff_exists {G : Type*} [AddZeroClass G] [Neg G] [AddGyrogroup G] (S
    : Set G) :
    IsAddSubgyrogroup S ↔ ∃ H : AddSubgyrogroup G, (H : Set G) = S := by
  refine ⟨fun h ↦ ⟨AddSubgyrogroup.ofClosed S h.1 h.2.1 h.2.2.1, rfl⟩, ?_⟩
  rintro ⟨H, rfl⟩
  exact H.coe_isAddSubgyrogroup

/-! ### Complete Lattice Structure and Direct Products -/

namespace AddSubgyrogroup

section Lattice

variable {G : Type*} [AddZeroClass G] [Neg G] [AddGyrogroup G]

/-- The improper additive subgyrogroup `⊤` with carrier `Set.univ`. -/
instance instTop : Top (AddSubgyrogroup G) where
  top :=
    { carrier := Set.univ
      zero_mem' := Set.mem_univ 0
      add_mem' := fun _ _ ↦ Set.mem_univ _
      neg_mem' := fun _ ↦ Set.mem_univ _ }

/-- The trivial additive subgyrogroup `⊥` with carrier `{0}`. -/
instance instBot : Bot (AddSubgyrogroup G) where
  bot :=
    { carrier := {0}
      zero_mem' := Set.mem_singleton 0
      add_mem' := fun hx hy ↦ by
        rw [Set.mem_singleton_iff] at hx hy ⊢
        rw [hx, hy, add_zero]
      neg_mem' := fun hx ↦ by
        rw [Set.mem_singleton_iff] at hx ⊢
        rw [hx, AddGyrogroup.neg_zero] }

/-- Default `Inhabited` instance for `AddSubgyrogroup G`, given by `⊥`. -/
instance instInhabited : Inhabited (AddSubgyrogroup G) :=
  ⟨⊥⟩

@[simp, grind =]
theorem mem_bot {x : G} : x ∈ (⊥ : AddSubgyrogroup G) ↔ x = 0 :=
  Set.mem_singleton_iff

@[simp]
theorem mem_top (x : G) : x ∈ (⊤ : AddSubgyrogroup G) :=
  Set.mem_univ x

@[simp, norm_cast]
theorem coe_top : ((⊤ : AddSubgyrogroup G) : Set G) = Set.univ :=
  rfl

@[simp, norm_cast]
theorem coe_bot : ((⊥ : AddSubgyrogroup G) : Set G) = {0} :=
  rfl

/-- The trivial additive subgyrogroup `⊥` has a unique element `0`. -/
instance instUniqueBot : Unique (⊥ : AddSubgyrogroup G) :=
  ⟨⟨0⟩, fun x ↦ Subtype.ext x.2⟩

/-- An additive subgyrogroup is `⊥` if and only if every member equals `0`. -/
theorem eq_bot_iff_forall (H : AddSubgyrogroup G) : H = ⊥ ↔ ∀ x ∈ H, x = (0 : G) := by
  rw [SetLike.ext_iff]
  simp only [mem_bot]
  exact ⟨fun h x hx ↦ (h x).mp hx, fun h x ↦ ⟨h x, fun hx ↦ hx ▸ H.zero_mem⟩⟩

/-- An additive subgyrogroup is `⊤` if and only if it contains every element of `G`. -/
theorem eq_top_iff' (H : AddSubgyrogroup G) : H = ⊤ ↔ ∀ x : G, x ∈ H := by
  rw [SetLike.ext_iff]
  simp only [mem_top, iff_true]

/-- Binary infimum (intersection) of two additive subgyrogroups. -/
instance instMin : Min (AddSubgyrogroup G) where
  min H₁ H₂ :=
    { carrier := H₁ ∩ H₂
      zero_mem' := ⟨H₁.zero_mem, H₂.zero_mem⟩
      add_mem' := fun ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩ ↦ ⟨H₁.add_mem hx₁ hy₁, H₂.add_mem hx₂ hy₂⟩
      neg_mem' := fun ⟨hx₁, hx₂⟩ ↦ ⟨H₁.neg_mem hx₁, H₂.neg_mem hx₂⟩ }

@[simp, norm_cast]
theorem coe_inf (H₁ H₂ : AddSubgyrogroup G) :
    ((H₁ ⊓ H₂ : AddSubgyrogroup G) : Set G) = (H₁ : Set G) ∩ H₂ :=
  rfl

@[simp, grind =]
theorem mem_inf {H₁ H₂ : AddSubgyrogroup G} {x : G} : x ∈ H₁ ⊓ H₂ ↔ x ∈ H₁ ∧ x ∈ H₂ :=
  Iff.rfl

/-- Arbitrary infimum (intersection) of a set of additive subgyrogroups. -/
instance instInfSet : InfSet (AddSubgyrogroup G) where
  sInf S :=
    { carrier := ⋂ H ∈ S, (H : Set G)
      zero_mem' := Set.mem_iInter₂.mpr fun H _ ↦ H.zero_mem
      add_mem' := fun hx hy ↦ Set.mem_iInter₂.mpr fun H hH ↦
        H.add_mem (Set.mem_iInter₂.mp hx H hH) (Set.mem_iInter₂.mp hy H hH)
      neg_mem' := fun hx ↦ Set.mem_iInter₂.mpr fun H hH ↦
        H.neg_mem (Set.mem_iInter₂.mp hx H hH) }

@[simp, norm_cast]
theorem coe_sInf (S : Set (AddSubgyrogroup G)) :
    ((sInf S : AddSubgyrogroup G) : Set G) = ⋂ H ∈ S, (H : Set G) :=
  rfl

@[simp, grind =]
theorem mem_sInf {S : Set (AddSubgyrogroup G)} {x : G} : x ∈ sInf S ↔ ∀ H ∈ S, x ∈ H :=
  Set.mem_iInter₂

@[simp, grind =]
theorem mem_iInf {ι : Sort*} {H : ι → AddSubgyrogroup G} {x : G} :
    x ∈ ⨅ i, H i ↔ ∀ i, x ∈ H i := by
  simp only [iInf, mem_sInf, Set.forall_mem_range]

@[simp, norm_cast]
theorem coe_iInf {ι : Sort*} {H : ι → AddSubgyrogroup G} :
    ((⨅ i, H i : AddSubgyrogroup G) : Set G) = ⋂ i, (H i : Set G) := by
  simp only [iInf, coe_sInf, Set.biInter_range]

/-- Additive subgyrogroups of an additive gyrogroup form a complete lattice. -/
instance instCompleteLattice : CompleteLattice (AddSubgyrogroup G) :=
  { completeLatticeOfInf (AddSubgyrogroup G) fun _S ↦
      IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf with
    bot := ⊥
    bot_le := fun H _x hx ↦ (mem_bot.mp hx).symm ▸ H.zero_mem
    top := ⊤
    le_top := fun _H _x _hx ↦ mem_top _
    inf := (· ⊓ ·)
    le_inf := fun _a _b _c ha hb _x hx ↦ ⟨ha hx, hb hx⟩
    inf_le_left := fun _a _b _x ↦ And.left
    inf_le_right := fun _a _b _x ↦ And.right }

/-- Elements of `H₁` belong to `H₁ ⊔ H₂`. -/
theorem mem_sup_left {H₁ H₂ : AddSubgyrogroup G} {x : G} (hx : x ∈ H₁) : x ∈ H₁ ⊔ H₂ :=
  (le_sup_left : H₁ ≤ H₁ ⊔ H₂) hx

/-- Elements of `H₂` belong to `H₁ ⊔ H₂`. -/
theorem mem_sup_right {H₁ H₂ : AddSubgyrogroup G} {x : G} (hx : x ∈ H₂) : x ∈ H₁ ⊔ H₂ :=
  (le_sup_right : H₂ ≤ H₁ ⊔ H₂) hx

/-- The join `H₁ ⊔ H₂` contains sums `x + y` with `x ∈ H₁` and `y ∈ H₂`. -/
theorem add_mem_sup {H₁ H₂ : AddSubgyrogroup G} {x y : G} (hx : x ∈ H₁) (hy : y ∈ H₂) :
    x + y ∈ H₁ ⊔ H₂ :=
  (H₁ ⊔ H₂).add_mem (mem_sup_left hx) (mem_sup_right hy)

/-- The additive subgyrogroup generated by a subset `s ⊆ G`. -/
@[expose]
def closure (s : Set G) : AddSubgyrogroup G :=
  sInf { H : AddSubgyrogroup G | s ⊆ H }

/-- Definitional characterization of `AddSubgyrogroup.closure`. -/
theorem closure_def (s : Set G) : closure s = sInf { H : AddSubgyrogroup G | s ⊆ H } :=
  rfl

/-- Membership in `closure s` in terms of all subgyrogroups containing `s`. -/
theorem mem_closure {s : Set G} {x : G} :
    x ∈ closure s ↔ ∀ H : AddSubgyrogroup G, s ⊆ H → x ∈ H :=
  mem_sInf

/-- The additive subgyrogroup generated by `s` contains `s`. -/
@[simp]
theorem subset_closure {s : Set G} : s ⊆ closure s :=
  fun _ hx ↦ mem_closure.mpr fun _ hH ↦ hH hx

/-- An additive subgyrogroup `H` contains `closure s` if and only if `s ⊆ H`. -/
@[simp, grind =]
theorem closure_le {s : Set G} {H : AddSubgyrogroup G} : closure s ≤ H ↔ s ⊆ H :=
  ⟨Set.Subset.trans subset_closure, fun h ↦ sInf_le h⟩

end Lattice

/-- `closure` forms a Galois insertion with coercion to `Set G`. -/
@[expose]
protected def gi (G : Type*) [AddZeroClass G] [Neg G] [AddGyrogroup G] :
    GaloisInsertion (@closure G _ _ _) (↑) where
  choice s _ := closure s
  gc _s _H := closure_le
  le_l_u _s := subset_closure
  choice_eq _s _h := rfl

section Closure

variable {G : Type*} [AddZeroClass G] [Neg G] [AddGyrogroup G]

/-- Subgyrogroup closure is monotone with respect to subset inclusion. -/
@[gcongr]
theorem closure_mono {s t : Set G} (h : s ⊆ t) : closure s ≤ closure t :=
  (AddSubgyrogroup.gi G).gc.monotone_l h

@[simp]
theorem closure_eq (H : AddSubgyrogroup G) : closure (H : Set G) = H :=
  (AddSubgyrogroup.gi G).l_u_eq H

@[simp]
theorem closure_empty : closure (∅ : Set G) = ⊥ :=
  (AddSubgyrogroup.gi G).gc.l_bot

@[simp]
theorem closure_univ : closure (Set.univ : Set G) = ⊤ :=
  coe_top (G := G) ▸ closure_eq ⊤

/-- Closure of a binary union equals the lattice join of the closures. -/
theorem closure_union (s t : Set G) : closure (s ∪ t) = closure s ⊔ closure t :=
  (AddSubgyrogroup.gi G).gc.l_sup

/-- The join `H₁ ⊔ H₂` equals the subgyrogroup generated by `(H₁ : Set G) ∪ H₂`. -/
theorem sup_eq_closure (H₁ H₂ : AddSubgyrogroup G) :
    H₁ ⊔ H₂ = closure ((H₁ : Set G) ∪ (H₂ : Set G)) := by
  simp only [closure_union, closure_eq]

end Closure

section Prod

variable {G₁ G₂ : Type*} [AddZeroClass G₁] [Neg G₁] [AddGyrogroup G₁] [AddZeroClass G₂] [Neg G₂]
    [AddGyrogroup G₂]

/-- Direct product `H₁.prod H₂` of two additive subgyrogroups in `G₁ × G₂`. -/
@[expose]
def prod (H₁ : AddSubgyrogroup G₁) (H₂ : AddSubgyrogroup G₂) : AddSubgyrogroup (G₁ × G₂) where
  carrier := (H₁ : Set G₁) ×ˢ (H₂ : Set G₂)
  zero_mem' := ⟨H₁.zero_mem, H₂.zero_mem⟩
  add_mem' hx hy := ⟨H₁.add_mem hx.1 hy.1, H₂.add_mem hx.2 hy.2⟩
  neg_mem' hx := ⟨H₁.neg_mem hx.1, H₂.neg_mem hx.2⟩

/-- Definitional carrier of `H₁.prod H₂` as a Cartesian product of sets. -/
theorem prod_def (H₁ : AddSubgyrogroup G₁) (H₂ : AddSubgyrogroup G₂) :
    (H₁.prod H₂ : Set (G₁ × G₂)) = (H₁ : Set G₁) ×ˢ (H₂ : Set G₂) :=
  rfl

@[simp, norm_cast]
theorem coe_prod (H₁ : AddSubgyrogroup G₁) (H₂ : AddSubgyrogroup G₂) :
    ((H₁.prod H₂ : AddSubgyrogroup (G₁ × G₂)) : Set (G₁ × G₂)) = (H₁ : Set G₁) ×ˢ (H₂ : Set G₂) :=
  rfl

@[simp, grind =]
theorem mem_prod {H₁ : AddSubgyrogroup G₁} {H₂ : AddSubgyrogroup G₂} {p : G₁ × G₂} :
    p ∈ H₁.prod H₂ ↔ p.1 ∈ H₁ ∧ p.2 ∈ H₂ :=
  Iff.rfl

/-- Product of subgyrogroups is monotone in both arguments. -/
theorem prod_mono {H₁ K₁ : AddSubgyrogroup G₁} {H₂ K₂ : AddSubgyrogroup G₂}
    (h₁ : H₁ ≤ K₁) (h₂ : H₂ ≤ K₂) : H₁.prod H₂ ≤ K₁.prod K₂ :=
  Set.prod_mono h₁ h₂

@[simp]
theorem top_prod_top :
    (⊤ : AddSubgyrogroup G₁).prod (⊤ : AddSubgyrogroup G₂) = ⊤ :=
  SetLike.coe_injective <| by simp only [coe_prod, coe_top, Set.univ_prod_univ]

@[simp]
theorem bot_prod_bot :
    (⊥ : AddSubgyrogroup G₁).prod (⊥ : AddSubgyrogroup G₂) = ⊥ :=
  SetLike.coe_injective <| by simp only [coe_prod, coe_bot, Set.singleton_prod_singleton]; rfl

@[simp]
theorem prod_eq_bot_iff {H₁ : AddSubgyrogroup G₁} {H₂ : AddSubgyrogroup G₂} :
    H₁.prod H₂ = ⊥ ↔ H₁ = ⊥ ∧ H₂ = ⊥ := by
  refine ⟨fun h ↦ ⟨eq_bot_iff_forall _ |>.mpr fun x hx ↦ ?_,
    eq_bot_iff_forall _ |>.mpr fun y hy ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have hmem : (x, (0 : G₂)) ∈ H₁.prod H₂ := ⟨hx, H₂.zero_mem⟩
    rw [h, mem_bot, Prod.ext_iff] at hmem
    exact hmem.1
  · have hmem : ((0 : G₁), y) ∈ H₁.prod H₂ := ⟨H₁.zero_mem, hy⟩
    rw [h, mem_bot, Prod.ext_iff] at hmem
    exact hmem.2
  · rw [h₁, h₂, bot_prod_bot]

end Prod

/-! ### $L$-Subgyrogroups -/

/-- An additive subgyrogroup `H` of `G` is an **$L$-subgyrogroup** if `gyr a h` maps `H` onto `H`
for every `a : G` and `h ∈ H`. -/
class IsLSubgyrogroup {G : Type*} [AddZeroClass G] [Neg G] [AddGyrogroup G] (H
    : AddSubgyrogroup G) : Prop where
  /-- Every gyration `AddGyrogroup.gyr a h` with `a : G` and `h ∈ H` maps `H` onto `H`. -/
  gyr_image_eq : ∀ a : G, ∀ h ∈ H, AddGyrogroup.gyr a h '' (H : Set G) = H

section IsLSubgyrogroup

variable {G : Type*} [AddZeroClass G] [Neg G] [AddGyrogroup G] {H : AddSubgyrogroup G}

/-- An $L$-subgyrogroup is closed under `AddGyrogroup.gyr a h` for arbitrary `a : G` and `h ∈ H`. -/
theorem IsLSubgyrogroup.gyr_mem [hL : H.IsLSubgyrogroup] {a h x : G} (hh : h ∈ H) (hx : x ∈ H) :
    AddGyrogroup.gyr a h x ∈ H := by
  have himg := hL.gyr_image_eq a h hh
  have hx' : AddGyrogroup.gyr a h x ∈ AddGyrogroup.gyr a h '' (H : Set G) := ⟨x, hx, rfl⟩
  rwa [himg] at hx'

/-- An $L$-subgyrogroup is closed under `(AddGyrogroup.gyr a h).symm` for arbitrary `a : G` and
`h ∈ H`. -/
theorem IsLSubgyrogroup.gyr_symm_mem [hL : H.IsLSubgyrogroup] {a h x : G}
    (hh : h ∈ H) (hx : x ∈ H) : (AddGyrogroup.gyr a h).symm x ∈ H := by
  rw [AddGyrogroup.gyr_symm_eq]
  exact hL.gyr_mem (hL.gyr_mem hh (H.neg_mem hh)) hx

/-- Characterization of $L$-subgyrogroups by pointwise closure under `AddGyrogroup.gyr a h` for
all `a : G` and `h ∈ H`. -/
theorem isLSubgyrogroup_iff_gyr_mem :
    H.IsLSubgyrogroup ↔ ∀ a : G, ∀ h ∈ H, ∀ x ∈ H, AddGyrogroup.gyr a h x ∈ H := by
  refine ⟨fun hL a h hh x hx ↦ hL.gyr_mem hh hx, fun hmem ↦ ⟨fun a h hh ↦ Set.ext fun y ↦ ?_⟩⟩
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hmem a h hh x hx
  · refine ⟨(AddGyrogroup.gyr a h).symm y, ?_, AddEquiv.apply_symm_apply _ _⟩
    rw [AddGyrogroup.gyr_symm_eq]
    exact hmem a (AddGyrogroup.gyr a h (-h)) (hmem a h hh (-h) (H.neg_mem hh)) y hy

@[simp]
theorem IsLSubgyrogroup.gyr_mem_iff [hL : H.IsLSubgyrogroup] {a h x : G} (hh : h ∈ H) :
    AddGyrogroup.gyr a h x ∈ H ↔ x ∈ H :=
  ⟨fun hmem ↦ by
    simpa only [AddEquiv.symm_apply_apply] using hL.gyr_symm_mem (a := a) hh hmem,
    hL.gyr_mem hh⟩

@[simp]
theorem IsLSubgyrogroup.gyr_symm_mem_iff [hL : H.IsLSubgyrogroup] {a h x : G} (hh : h ∈ H) :
    (AddGyrogroup.gyr a h).symm x ∈ H ↔ x ∈ H :=
  ⟨fun hmem ↦ by
    simpa only [AddEquiv.apply_symm_apply] using hL.gyr_mem (a := a) hh hmem,
    hL.gyr_symm_mem hh⟩

/-- The improper subgyrogroup `⊤` is an $L$-subgyrogroup. -/
instance instIsLSubgyrogroupTop : (⊤ : AddSubgyrogroup G).IsLSubgyrogroup :=
  isLSubgyrogroup_iff_gyr_mem.mpr fun _ _ _ _ _ ↦ mem_top _

/-- The trivial subgyrogroup `⊥` is an $L$-subgyrogroup. -/
instance instIsLSubgyrogroupBot : (⊥ : AddSubgyrogroup G).IsLSubgyrogroup :=
  isLSubgyrogroup_iff_gyr_mem.mpr fun a _ _ x hx ↦ by
    rw [mem_bot] at hx ⊢
    rw [hx, AddGyrogroup.gyr_map_zero]

/-- The intersection of two $L$-subgyrogroups is an $L$-subgyrogroup. -/
instance instIsLSubgyrogroupInf (H₁ H₂ : AddSubgyrogroup G)
    [h₁ : H₁.IsLSubgyrogroup] [h₂ : H₂.IsLSubgyrogroup] : (H₁ ⊓ H₂).IsLSubgyrogroup :=
  isLSubgyrogroup_iff_gyr_mem.mpr fun _a _h hh _x hx ↦
    ⟨h₁.gyr_mem hh.1 hx.1, h₂.gyr_mem hh.2 hx.2⟩

/-- The direct product `H₁.prod H₂` of two $L$-subgyrogroups is an $L$-subgyrogroup. -/
instance IsLSubgyrogroup.prod {G₁ G₂ : Type*} [AddZeroClass G₁] [Neg G₁] [AddGyrogroup G₁]
    [AddZeroClass G₂] [Neg G₂] [AddGyrogroup G₂]
    (H₁ : AddSubgyrogroup G₁) (H₂ : AddSubgyrogroup G₂)
    [h₁ : H₁.IsLSubgyrogroup] [h₂ : H₂.IsLSubgyrogroup] :
    (H₁.prod H₂).IsLSubgyrogroup :=
  isLSubgyrogroup_iff_gyr_mem.mpr fun _a _h hh _x hx ↦
    ⟨h₁.gyr_mem hh.1 hx.1, h₂.gyr_mem hh.2 hx.2⟩

/-- An arbitrary infimum of $L$-subgyrogroups is an $L$-subgyrogroup. -/
theorem isLSubgyrogroup_sInf {S : Set (AddSubgyrogroup G)}
    (hS : ∀ H ∈ S, H.IsLSubgyrogroup) : (sInf S).IsLSubgyrogroup :=
  isLSubgyrogroup_iff_gyr_mem.mpr fun _a _h hh _x hx ↦ mem_sInf.mpr fun K hK ↦
    (hS K hK).gyr_mem (mem_sInf.mp hh K hK) (mem_sInf.mp hx K hK)

/-- Every additive subgyrogroup of an additive group is an $L$-subgyrogroup. -/
theorem isLSubgyrogroup_of_addGroup {G : Type*} [AddGroup G] (H : AddSubgyrogroup G) :
    H.IsLSubgyrogroup :=
  isLSubgyrogroup_iff_gyr_mem.mpr fun a h _ x hx ↦ by
    simpa only [AddGroup.gyr_eq_refl, AddEquiv.refl_apply] using hx

end IsLSubgyrogroup

end AddSubgyrogroup

/-! ### Additive Subgroups as $L$-Subgyrogroups -/

namespace AddSubgroup

variable {G : Type*} [AddGroup G]

/-- Reinterpret an `AddSubgroup G` of an additive group `G` as an `AddSubgyrogroup G`. -/
@[expose]
def toAddSubgyrogroup (H : _root_.AddSubgroup G) : AddSubgyrogroup G where
  carrier := H
  zero_mem' := H.zero_mem
  add_mem' := H.add_mem
  neg_mem' := H.neg_mem

@[simp]
theorem coe_toAddSubgyrogroup (H : _root_.AddSubgroup G) : (toAddSubgyrogroup H : Set G) = H :=
  rfl

@[simp, grind =]
theorem mem_toAddSubgyrogroup {H : _root_.AddSubgroup G} {x : G} :
    x ∈ toAddSubgyrogroup H ↔ x ∈ H :=
  Iff.rfl

/-- Injectivity of `AddSubgroup.toAddSubgyrogroup`. -/
theorem toAddSubgyrogroup_injective :
    Function.Injective (toAddSubgyrogroup : _root_.AddSubgroup G → AddSubgyrogroup G) :=
  fun _ _ h ↦ _root_.AddSubgroup.ext fun x ↦ SetLike.ext_iff.mp h x

@[simp]
theorem toAddSubgyrogroup_inj {H K : _root_.AddSubgroup G} :
    toAddSubgyrogroup H = toAddSubgyrogroup K ↔ H = K :=
  toAddSubgyrogroup_injective.eq_iff

@[simp]
theorem toAddSubgyrogroup_le {H K : _root_.AddSubgroup G} :
    toAddSubgyrogroup H ≤ toAddSubgyrogroup K ↔ H ≤ K :=
  Iff.rfl

@[simp]
theorem toAddSubgyrogroup_bot : toAddSubgyrogroup (⊥ : _root_.AddSubgroup G) = ⊥ :=
  rfl

@[simp]
theorem toAddSubgyrogroup_top : toAddSubgyrogroup (⊤ : _root_.AddSubgroup G) = ⊤ :=
  rfl

@[simp]
theorem toAddSubgyrogroup_inf (H K : _root_.AddSubgroup G) :
    toAddSubgyrogroup (H ⊓ K) = toAddSubgyrogroup H ⊓ toAddSubgyrogroup K :=
  rfl

/-- Every additive subgroup of an additive group is an $L$-subgyrogroup when viewed as an
additive subgyrogroup. -/
instance instIsLSubgyrogroupToAddSubgyrogroup (H : _root_.AddSubgroup G) :
    (toAddSubgyrogroup H).IsLSubgyrogroup :=
  (toAddSubgyrogroup H).isLSubgyrogroup_of_addGroup

end AddSubgroup

/-! ### Concrete Non-Group and Non-$L$-Subgyrogroup Witnesses -/

namespace MobiusDisk

private lemma inv_nat_add_two_norm_lt_one (n : ℕ) : ‖((n : ℂ) + 2)⁻¹‖ < 1 := by
  have hreal : (n : ℂ) + 2 = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; rfl
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hlt : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [norm_inv, hreal, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  exact inv_lt_one_of_one_lt₀ hlt

/-- `MobiusDisk` is infinite. -/
instance instInfinite : Infinite MobiusDisk :=
  Infinite.of_injective (fun n : ℕ ↦ ⟨((n : ℂ) + 2)⁻¹, inv_nat_add_two_norm_lt_one n⟩)
    fun m n h ↦ by
      have hv : ((m : ℂ) + 2)⁻¹ = ((n : ℂ) + 2)⁻¹ := congrArg MobiusDisk.val h
      have hmn : (m : ℂ) + 2 = (n : ℂ) + 2 := inv_injective hv
      exact Nat.cast_injective (add_right_cancel hmn)

/-- Left factor `MobiusDisk × {0}` inside `MobiusDisk × ℝ` as an `AddSubgyrogroup`. -/
@[expose]
noncomputable def mobiusDiskProdLeft : AddSubgyrogroup (MobiusDisk × ℝ) where
  carrier := {p : MobiusDisk × ℝ | p.2 = 0}
  zero_mem' := rfl
  add_mem' ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    change _ + _ = 0
    rw [ha, hb, add_zero]
  neg_mem' ha := by
    rw [Set.mem_ofPred_eq] at ha ⊢
    change -_ = 0
    rw [ha, neg_zero]

@[simp, grind =]
theorem mem_mobiusDiskProdLeft {p : MobiusDisk × ℝ} : p ∈ mobiusDiskProdLeft ↔ p.2 = 0 :=
  Iff.rfl

/-- Identification of `mobiusDiskProdLeft` with `(⊤ : AddSubgyrogroup MobiusDisk).prod ⊥`. -/
theorem mobiusDiskProdLeft_eq_top_prod_bot :
    mobiusDiskProdLeft = (⊤ : AddSubgyrogroup MobiusDisk).prod (⊥ : AddSubgyrogroup ℝ) := by
  ext p
  simp only [mem_mobiusDiskProdLeft, AddSubgyrogroup.mem_prod, AddSubgyrogroup.mem_top,
    AddSubgyrogroup.mem_bot, true_and]

/-- `mobiusDiskProdLeft` is an infinite type. -/
instance instInfiniteMobiusDiskProdLeft : Infinite mobiusDiskProdLeft :=
  Infinite.of_injective (fun z : MobiusDisk ↦ ⟨(z, 0), rfl⟩) fun _ _ h ↦
    congrArg (fun p : mobiusDiskProdLeft ↦ p.1.1) h

/-- `mobiusDiskProdLeft` is an $L$-subgyrogroup of `MobiusDisk × ℝ`. -/
instance instIsLSubgyrogroupMobiusDiskProdLeft : mobiusDiskProdLeft.IsLSubgyrogroup := by
  rw [mobiusDiskProdLeft_eq_top_prod_bot]
  infer_instance

/-- `mobiusDiskProdLeft` is not associative under addition, giving a concrete infinite non-group
$L$-subgyrogroup. -/
theorem not_add_assoc_mobiusDiskProdLeft :
    ∃ x y z : mobiusDiskProdLeft, (x + y) + z ≠ x + (y + z) := by
  obtain ⟨x, y, z, hne⟩ := not_add_assoc_mobiusDisk
  refine ⟨⟨(x, 0), rfl⟩, ⟨(y, 0), rfl⟩, ⟨(z, 0), rfl⟩, fun hassoc ↦ hne ?_⟩
  exact congrArg (fun p : mobiusDiskProdLeft ↦ p.1.1) hassoc

/-- Right factor `{0} × ℝ` inside `MobiusDisk × ℝ` as an `AddSubgyrogroup`. -/
@[expose]
noncomputable def mobiusDiskProdRight : AddSubgyrogroup (MobiusDisk × ℝ) where
  carrier := {p : MobiusDisk × ℝ | p.1 = 0}
  zero_mem' := rfl
  add_mem' ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    change _ + _ = 0
    rw [ha, hb, add_zero]
  neg_mem' ha := by
    rw [Set.mem_ofPred_eq] at ha ⊢
    change -_ = 0
    rw [ha, AddGyrogroup.neg_zero]

@[simp, grind =]
theorem mem_mobiusDiskProdRight {p : MobiusDisk × ℝ} : p ∈ mobiusDiskProdRight ↔ p.1 = 0 :=
  Iff.rfl

/-- Identification of `mobiusDiskProdRight` with `(⊥ : AddSubgyrogroup MobiusDisk).prod ⊤`. -/
theorem mobiusDiskProdRight_eq_bot_prod_top :
    mobiusDiskProdRight = (⊥ : AddSubgyrogroup MobiusDisk).prod (⊤ : AddSubgyrogroup ℝ) := by
  ext p
  simp only [mem_mobiusDiskProdRight, AddSubgyrogroup.mem_prod, AddSubgyrogroup.mem_bot,
    AddSubgyrogroup.mem_top, and_true]

/-- `mobiusDiskProdRight` is an infinite type. -/
instance instInfiniteMobiusDiskProdRight : Infinite mobiusDiskProdRight :=
  Infinite.of_injective (fun r : ℝ ↦ ⟨(0, r), rfl⟩) fun _ _ h ↦
    congrArg (fun p : mobiusDiskProdRight ↦ p.1.2) h

/-- `mobiusDiskProdRight` is an $L$-subgyrogroup of `MobiusDisk × ℝ`. -/
instance instIsLSubgyrogroupMobiusDiskProdRight : mobiusDiskProdRight.IsLSubgyrogroup := by
  rw [mobiusDiskProdRight_eq_bot_prod_top]
  infer_instance

/-- The real diameter `{z : MobiusDisk | z.val.im = 0}` as an `AddSubgyrogroup` of
`MobiusDisk`. -/
@[expose]
noncomputable def mobiusRealAxis : AddSubgyrogroup MobiusDisk where
  carrier := {z : MobiusDisk | z.val.im = 0}
  zero_mem' := Complex.zero_im
  add_mem' ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    rw [val_add]
    rw [← Complex.conj_eq_iff_im] at ha hb ⊢
    simp only [map_div₀, map_add, map_one, map_mul, ha, hb]
  neg_mem' ha := by
    rw [Set.mem_ofPred_eq] at ha ⊢
    rw [val_neg, Complex.neg_im, ha, neg_zero]

@[simp, grind =]
theorem mem_mobiusRealAxis {z : MobiusDisk} : z ∈ mobiusRealAxis ↔ z.val.im = 0 :=
  Iff.rfl

/-- The real diameter `{z : MobiusDisk | z.val.im = 0}` satisfies `IsAddSubgyrogroup`. -/
theorem isAddSubgyrogroup_mobiusRealAxis : IsAddSubgyrogroup (mobiusRealAxis : Set MobiusDisk) :=
  mobiusRealAxis.coe_isAddSubgyrogroup

/-- The real diameter `mobiusRealAxis` is a subgyrogroup of `MobiusDisk` that fails to be an
$L$-subgyrogroup: `AddGyrogroup.gyr (I / 2) (1 / 2) (1 / 2)` has nonzero imaginary part. -/
theorem not_isLSubgyrogroup_mobiusRealAxis : ¬ mobiusRealAxis.IsLSubgyrogroup := by
  intro hL
  let a : MobiusDisk := ⟨Complex.I / 2, by norm_num⟩
  let h : MobiusDisk := ⟨(1 : ℂ) / 2, by norm_num⟩
  have hh : h ∈ mobiusRealAxis := by simp [h]
  have hmem : AddGyrogroup.gyr a h h ∈ mobiusRealAxis := hL.gyr_mem hh hh
  rw [mem_mobiusRealAxis, val_gyr] at hmem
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

end MobiusDisk

end PaperLib
