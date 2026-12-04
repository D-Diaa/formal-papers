module

public import PaperLib.Combinatorics.SeparationSystem.SetSeparation
public import PaperLib.Order.Lattice.InvolutionLattice

/-!
# Separation Order Morphisms, Element Classes, and Canonical Bridges

Order-theoretic API extending `Combinatorics.SeparationOrder` with duality for arbitrary extrema,
canonical bridges from `BooleanAlgebra`, `InvolutionLattice`, `SetSeparation`, and `α × αᵒᵈ`,
involution-closed subsystems (`SeparationOrder.Subsep`), morphisms (`SeparationOrder.Hom` and
`SeparationOrder.Iso`), and element classifications (`IsDegenerate`, `IsSmall`, `IsCoSmall`,
`IsTrivial`, `IsCoTrivial`, `IsRegular`).

## Main declarations

- `Combinatorics.IsRevClosed.sUnion`, `Combinatorics.IsRevClosed.iUnion`,
  `Combinatorics.IsRevClosed.sdiff`: closure of `IsRevClosed` under arbitrary unions and set
  differences.
- `Combinatorics.SeparationOrder.selfDualOrderIso`,
  `Combinatorics.SeparationOrder.rev_lt_iff_lt_rev`,
  `Combinatorics.SeparationOrder.lt_rev_iff_rev_lt`,
  `Combinatorics.SeparationOrder.isLUB_rev_image_iff_isGLB`,
  `Combinatorics.SeparationOrder.isGLB_rev_image_iff_isLUB`: order self-duality, strict
  reversal equivalences, and De Morgan laws for arbitrary suprema and infima.
- `Combinatorics.SeparationOrder.ofBooleanAlgebra`,
  `Combinatorics.SeparationOrder.ofInvolutionLattice`, `Combinatorics.SeparationOrder.Subsep`,
  `Combinatorics.SeparationOrder.Hom`, `Combinatorics.SeparationOrder.Iso`: canonical separation
  orders, bundled subsystems, homomorphisms, and isomorphisms.
- `Combinatorics.SeparationOrder.IsDegenerate`, `Combinatorics.SeparationOrder.IsSmall`,
  `Combinatorics.SeparationOrder.IsCoSmall`, `Combinatorics.SeparationOrder.IsTrivial`,
  `Combinatorics.SeparationOrder.IsCoTrivial`, `Combinatorics.SeparationOrder.IsRegular`:
  element classifications and characterizations on powersets, `SetSeparation V`, and `α × αᵒᵈ`.
-/

public section

namespace Combinatorics

section RevClosedOperations

variable {α : Type*} [SeparationOrder α]

/-- Arbitrary set-theoretic union of involution-closed subsets is involution-closed. -/
theorem IsRevClosed.sUnion {F : Set (Set α)} (hF : ∀ A ∈ F, IsRevClosed A) :
    IsRevClosed (⋃₀ F) :=
  fun _ ⟨A, hAF, hsA⟩ ↦ ⟨A, hAF, (hF A hAF).rev_mem hsA⟩

/-- Indexed union of involution-closed subsets is involution-closed. -/
theorem IsRevClosed.iUnion {ι : Sort*} {A : ι → Set α} (hA : ∀ i, IsRevClosed (A i)) :
    IsRevClosed (⋃ i, A i) := fun _ hs ↦ by
  obtain ⟨i, hsi⟩ := Set.mem_iUnion.mp hs
  exact Set.mem_iUnion.mpr ⟨i, (hA i).rev_mem hsi⟩

/-- Set difference of two involution-closed subsets is involution-closed. -/
theorem IsRevClosed.sdiff {A B : Set α} (hA : IsRevClosed A) (hB : IsRevClosed B) :
    IsRevClosed (A \ B) :=
  fun _ ⟨ha, hnb⟩ ↦ ⟨hA.rev_mem ha, fun h ↦ hnb (hB.rev_mem_iff.mp h)⟩

end RevClosedOperations

namespace SeparationOrder

section BasicDuality

variable {α : Type*} [SeparationOrder α]

/-- Orientation reversal is an involution (`Function.Involutive`). -/
theorem rev_involutive : Function.Involutive (rev (α := α)) :=
  rev_rev

/-- Orientation reversal is bijective. -/
theorem rev_bijective : Function.Bijective (rev (α := α)) :=
  rev_involutive.bijective

/-- Orientation reversal is surjective. -/
theorem rev_surjective : Function.Surjective (rev (α := α)) :=
  rev_involutive.surjective

/-- Orientation reversal is antitone. -/
theorem antitone_rev : Antitone (rev (α := α)) :=
  fun _ _ h ↦ (rev_le_rev_iff _ _).mpr h

/-- Strict inequality symmetry with `rev` on the left: `rev r < s ↔ rev s < r`. -/
lemma rev_lt_iff_lt_rev {r s : α} : rev r < s ↔ rev s < r := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, rev_le_comm, le_rev_comm]

/-- Strict inequality symmetry with `rev` on the right: `r < rev s ↔ s < rev r`. -/
lemma lt_rev_iff_rev_lt {r s : α} : r < rev s ↔ s < rev r := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, le_rev_comm, rev_le_comm]

/-- Equality symmetry with `rev` on the left: `rev r = s ↔ r = rev s`. -/
lemma rev_eq_iff_eq_rev {r s : α} : rev r = s ↔ r = rev s :=
  rev_involutive.eq_iff

variable (α) in
/-- Every separation order is canonically order-isomorphic to its order dual via `rev`. -/
def selfDualOrderIso : α ≃o αᵒᵈ where
  toFun s := OrderDual.toDual (rev s)
  invFun s := rev (OrderDual.ofDual s)
  left_inv s := rev_rev s
  right_inv s := congrArg OrderDual.toDual (rev_rev (OrderDual.ofDual s))
  map_rel_iff' := fun {_ _} ↦ rev_le_rev_iff _ _

variable (α) in
/-- Definitional characterization of `selfDualOrderIso`. -/
lemma selfDualOrderIso_def :
    ⇑(selfDualOrderIso α) = fun s : α ↦ OrderDual.toDual (rev s) := by rfl

@[simp, grind =]
lemma selfDualOrderIso_apply (s : α) :
    selfDualOrderIso α s = OrderDual.toDual (rev s) := by rfl

@[simp, grind =]
lemma selfDualOrderIso_symm_apply (s : αᵒᵈ) :
    (selfDualOrderIso α).symm s = rev (OrderDual.ofDual s) := by rfl

/-- An element `a` is the least upper bound of `rev '' A` iff `rev a` is the greatest lower
bound of `A`. -/
theorem isLUB_rev_image_iff_isGLB {A : Set α} {a : α} :
    IsLUB (rev '' A) a ↔ IsGLB A (rev a) := by
  constructor
  · rintro ⟨hub, hle⟩
    refine ⟨fun x hx ↦ rev_le_comm.mp (hub ⟨x, hx, rfl⟩), fun b hb ↦ le_rev_comm.mpr (hle ?_)⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (rev_le_rev_iff _ _).mpr (hb hx)
  · rintro ⟨hlb, hge⟩
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact rev_le_comm.mpr (hlb hx)
    · exact (rev_le_rev_iff _ _).mp (hge fun x hx ↦ rev_le_comm.mp (hb ⟨x, hx, rfl⟩))

/-- An element `a` is the greatest lower bound of `rev '' A` iff `rev a` is the least upper
bound of `A`. -/
theorem isGLB_rev_image_iff_isLUB {A : Set α} {a : α} :
    IsGLB (rev '' A) a ↔ IsLUB A (rev a) := by
  have h : rev '' (rev '' A) = A := by
    ext x
    simp only [Set.mem_image]
    refine ⟨?_, fun hx ↦ ⟨rev x, ⟨x, hx, rfl⟩, rev_rev x⟩⟩
    rintro ⟨_, ⟨z, hz, rfl⟩, hzx⟩
    rw [rev_rev] at hzx
    exact hzx ▸ hz
  have hkey := isLUB_rev_image_iff_isGLB (A := rev '' A) (a := rev a)
  rwa [h, rev_rev, iff_comm] at hkey

end BasicDuality

section CanonicalBridges

/-- Canonical `SeparationOrder` structure on any `BooleanAlgebra`, with `rev` given by
complementation. -/
@[expose, instance_reducible]
def ofBooleanAlgebra (α : Type*) [BooleanAlgebra α] : SeparationOrder α where
  rev a := aᶜ
  rev_rev := compl_compl
  rev_le_rev_iff _ _ := compl_le_compl_iff_le

/-- Definitional characterization of `ofBooleanAlgebra`. -/
lemma ofBooleanAlgebra_def (α : Type*) [BooleanAlgebra α] :
    @rev α (ofBooleanAlgebra α) = Compl.compl := by rfl

@[simp, grind =]
lemma rev_ofBooleanAlgebra {α : Type*} [BooleanAlgebra α] (a : α) :
    @rev α (ofBooleanAlgebra α) a = aᶜ := by rfl

/-- Scoped `SeparationOrder` instance on Boolean algebras within `Combinatorics.SeparationOrder`.
-/
@[instance_reducible]
scoped instance instBooleanAlgebra {α : Type*} [BooleanAlgebra α] : SeparationOrder α :=
  ofBooleanAlgebra α

/-- Canonical `SeparationOrder` structure on any `InvolutionLattice`, forgetting lattice joins and
meets while retaining the partial order and order-reversing involution. -/
@[expose, instance_reducible]
def ofInvolutionLattice (L : Type*) [InvolutionLattice L] : SeparationOrder L where
  rev := InvolutionLattice.inv
  rev_rev := InvolutionLattice.inv_inv
  rev_le_rev_iff _ _ := InvolutionLattice.inv_le_inv_iff

/-- Definitional characterization of `ofInvolutionLattice`. -/
lemma ofInvolutionLattice_def (L : Type*) [InvolutionLattice L] :
    @rev L (ofInvolutionLattice L) = InvolutionLattice.inv := by rfl

@[simp, grind =]
lemma rev_ofInvolutionLattice {L : Type*} [InvolutionLattice L] (a : L) :
    @rev L (ofInvolutionLattice L) a = InvolutionLattice.inv a := by rfl

end CanonicalBridges

/-- Bundled involution-closed sub-separation order of `S`. -/
structure Subsep (S : Type*) [SeparationOrder S] where
  /-- Underlying subset of `S`. -/
  carrier : Set S
  /-- Closure of `carrier` under `rev`. -/
  rev_mem' ⦃s : S⦄ : s ∈ carrier → rev s ∈ carrier

namespace Subsep

variable {S : Type*} [SeparationOrder S]

/-- Set-membership coercion on `Subsep S`. -/
instance instSetLike : SetLike (Subsep S) S where
  coe A := A.carrier
  coe_injective A B h := by cases A; cases B; congr

@[ext]
theorem ext {A B : Subsep S} (h : ∀ s, s ∈ A ↔ s ∈ B) : A = B :=
  SetLike.ext h

/-- The underlying set of a `Subsep` is involution-closed. -/
theorem isRevClosed (A : Subsep S) : IsRevClosed (A : Set S) :=
  A.rev_mem'

/-- Closure of a `Subsep` under `rev`. -/
theorem rev_mem (A : Subsep S) {s : S} (hs : s ∈ A) : rev s ∈ A :=
  A.rev_mem' hs

/-- Equivalence of `rev s ∈ A` and `s ∈ A` for `A : Subsep S`. -/
theorem rev_mem_iff (A : Subsep S) {s : S} : rev s ∈ A ↔ s ∈ A :=
  A.isRevClosed.rev_mem_iff

/-- Induced `SeparationOrder` structure on any bundled subsystem `A : Subsep S`. -/
instance instSeparationOrder (A : Subsep S) : SeparationOrder A where
  toPartialOrder := inferInstance
  rev s := ⟨rev s.1, A.rev_mem s.2⟩
  rev_rev s := Subtype.ext (rev_rev s.1)
  rev_le_rev_iff _ _ := rev_le_rev_iff _ _

@[simp, grind =]
lemma coe_rev (A : Subsep S) (s : A) : ((rev s : A) : S) = rev (s : S) := by rfl

lemma coe_le_coe (A : Subsep S) {s t : A} : (s : S) ≤ (t : S) ↔ s ≤ t :=
  Subtype.coe_le_coe

/-- Construct a bundled `Subsep S` from an involution-closed subset `A : Set S`. -/
@[expose]
def ofIsRevClosed {A : Set S} (hA : IsRevClosed A) : Subsep S where
  carrier := A
  rev_mem' := hA

lemma ofIsRevClosed_def {A : Set S} (hA : IsRevClosed A) :
    (ofIsRevClosed hA : Set S) = A := by rfl

@[simp, grind =]
lemma mem_ofIsRevClosed {A : Set S} (hA : IsRevClosed A) {s : S} :
    s ∈ ofIsRevClosed hA ↔ s ∈ A := by rfl

@[simp]
lemma coe_ofIsRevClosed {A : Set S} (hA : IsRevClosed A) :
    (ofIsRevClosed hA : Set S) = A := by rfl

end Subsep

section Morphisms

/-- A homomorphism of separation orders is a monotone map commuting with `rev`. -/
structure Hom (S T : Type*) [SeparationOrder S] [SeparationOrder T] where
  /-- Underlying function of the homomorphism. -/
  toFun : S → T
  /-- Preservation of orientation reversal `rev`. -/
  map_rev' (s : S) : toFun (rev s) = rev (toFun s)
  /-- Monotonicity with respect to the separation partial order. -/
  monotone' : Monotone toFun

namespace Hom

variable {S T U V : Type*} [SeparationOrder S] [SeparationOrder T]
  [SeparationOrder U] [SeparationOrder V]

/-- Function coercion for `Hom S T`. -/
instance instFunLike : FunLike (Hom S T) S T where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : Hom S T} (h : ∀ s, f s = g s) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem map_rev (f : Hom S T) (s : S) : f (rev s) = rev (f s) :=
  f.map_rev' s

/-- Every separation order homomorphism is monotone. -/
theorem monotone (f : Hom S T) : Monotone f :=
  f.monotone'

/-- Order preservation for a separation order homomorphism. -/
theorem map_le_map (f : Hom S T) {s t : S} (h : s ≤ t) : f s ≤ f t :=
  f.monotone h

variable (S) in
/-- Identity homomorphism on a separation order `S`. -/
def id : Hom S S where
  toFun s := s
  map_rev' _ := rfl
  monotone' := monotone_id

variable (S) in
lemma id_def : ⇑(Hom.id S) = _root_.id := by rfl

@[simp, grind =]
lemma id_apply (s : S) : Hom.id S s = s := by rfl

/-- Composition of separation order homomorphisms. -/
def comp (g : Hom T U) (f : Hom S T) : Hom S U where
  toFun s := g (f s)
  map_rev' s := by rw [f.map_rev, g.map_rev]
  monotone' := g.monotone.comp f.monotone

lemma comp_def (g : Hom T U) (f : Hom S T) : ⇑(g.comp f) = g ∘ f := by rfl

@[simp, grind =]
lemma comp_apply (g : Hom T U) (f : Hom S T) (s : S) : g.comp f s = g (f s) := by rfl

theorem comp_assoc (h : Hom U V) (g : Hom T U) (f : Hom S T) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext s; simp

@[simp]
lemma id_comp (f : Hom S T) : (Hom.id T).comp f = f := by
  ext s; simp

@[simp]
lemma comp_id (f : Hom S T) : f.comp (Hom.id S) = f := by
  ext s; simp

end Hom

/-- An isomorphism of separation orders is a bijection preserving and reflecting the partial order
and commuting with `rev`. -/
structure Iso (S T : Type*) [SeparationOrder S] [SeparationOrder T] extends S ≃ T where
  /-- Commutation with `rev`. -/
  map_rev' (s : S) : toFun (rev s) = rev (toFun s)
  /-- Order-embedding property of `toFun`. -/
  map_le_map_iff' {s t : S} : toFun s ≤ toFun t ↔ s ≤ t

namespace Iso

variable {S T U : Type*} [SeparationOrder S] [SeparationOrder T] [SeparationOrder U]

/-- Equivalence coercion for `Iso S T`. -/
instance instEquivLike : EquivLike (Iso S T) S T where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    cases e₁ with | mk eq₁ _ _ => cases e₂ with | mk eq₂ _ _ =>
    congr; exact Equiv.ext (congrFun h₁)

@[ext]
theorem ext {e₁ e₂ : Iso S T} (h : ∀ s, e₁ s = e₂ s) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =]
theorem map_rev (e : Iso S T) (s : S) : e (rev s) = rev (e s) :=
  e.map_rev' s

@[simp, grind =]
theorem map_le_map_iff (e : Iso S T) {s t : S} : e s ≤ e t ↔ s ≤ t :=
  e.map_le_map_iff'

@[simp]
theorem map_lt_map_iff (e : Iso S T) {s t : S} : e s < e t ↔ s < t := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, e.map_le_map_iff, e.map_le_map_iff]

/-- Forgetful coercion from a separation order isomorphism to a homomorphism. -/
def toHom (e : Iso S T) : Hom S T where
  toFun := e
  map_rev' := e.map_rev
  monotone' _ _ h := e.map_le_map_iff.mpr h

lemma toHom_def (e : Iso S T) : ⇑e.toHom = ⇑e := by rfl

@[simp, grind =]
lemma toHom_apply (e : Iso S T) (s : S) : e.toHom s = e s := by rfl

/-- Underlying order isomorphism of a separation order isomorphism. -/
def toOrderIso (e : Iso S T) : S ≃o T where
  toEquiv := e.toEquiv
  map_rel_iff' := e.map_le_map_iff

lemma toOrderIso_def (e : Iso S T) : ⇑e.toOrderIso = ⇑e := by rfl

@[simp, grind =]
lemma toOrderIso_apply (e : Iso S T) (s : S) : e.toOrderIso s = e s := by rfl

variable (S) in
/-- Identity isomorphism on a separation order `S`. -/
def refl : Iso S S where
  toEquiv := Equiv.refl S
  map_rev' _ := rfl
  map_le_map_iff' := Iff.rfl

@[simp, grind =]
lemma refl_apply (s : S) : Iso.refl S s = s := by rfl

/-- Inverse of a separation order isomorphism. -/
def symm (e : Iso S T) : Iso T S where
  toEquiv := e.toEquiv.symm
  map_rev' t := by
    apply EquivLike.injective e
    have h₁ : e (e.toEquiv.symm (rev t)) = rev t := e.right_inv (rev t)
    have h₂ : e (rev (e.toEquiv.symm t)) = rev t := by
      rw [e.map_rev]
      exact congrArg rev (e.right_inv t)
    exact h₁.trans h₂.symm
  map_le_map_iff' {t₁ t₂} := by
    rw [← e.map_le_map_iff]
    have h₁ : e (e.toEquiv.symm.toFun t₁) = t₁ := e.right_inv t₁
    have h₂ : e (e.toEquiv.symm.toFun t₂) = t₂ := e.right_inv t₂
    rw [h₁, h₂]

@[simp, grind =]
lemma symm_apply_apply (e : Iso S T) (s : S) : e.symm (e s) = s :=
  e.left_inv s

@[simp, grind =]
lemma apply_symm_apply (e : Iso S T) (t : T) : e (e.symm t) = t :=
  e.right_inv t

@[simp]
lemma symm_symm (e : Iso S T) : e.symm.symm = e := by
  ext s; rfl

/-- Composition of two separation order isomorphisms. -/
def trans (e₁ : Iso S T) (e₂ : Iso T U) : Iso S U where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_rev' s := by
    change e₂ (e₁ (rev s)) = rev (e₂ (e₁ s))
    rw [e₁.map_rev, e₂.map_rev]
  map_le_map_iff' {s t} := by
    change e₂ (e₁ s) ≤ e₂ (e₁ t) ↔ s ≤ t
    rw [e₂.map_le_map_iff, e₁.map_le_map_iff]

@[simp, grind =]
lemma trans_apply (e₁ : Iso S T) (e₂ : Iso T U) (s : S) : e₁.trans e₂ s = e₂ (e₁ s) := by rfl

/-- Two mutually inverse separation order homomorphisms assemble into an isomorphism. -/
def ofHomInv (f : Hom S T) (g : Hom T S)
    (hfg : Function.LeftInverse g f) (hgf : Function.RightInverse g f) : Iso S T where
  toFun := f
  invFun := g
  left_inv := hfg
  right_inv := hgf
  map_rev' := f.map_rev
  map_le_map_iff' {s t} :=
    ⟨fun h ↦ by simpa only [hfg s, hfg t] using g.map_le_map h, fun h ↦ f.map_le_map h⟩

@[simp, grind =]
lemma ofHomInv_apply (f : Hom S T) (g : Hom T S)
    (hfg : Function.LeftInverse g f) (hgf : Function.RightInverse g f) (s : S) :
    ofHomInv f g hfg hgf s = f s := by rfl

@[simp, grind =]
lemma ofHomInv_symm_apply (f : Hom S T) (g : Hom T S)
    (hfg : Function.LeftInverse g f) (hgf : Function.RightInverse g f) (t : T) :
    (ofHomInv f g hfg hgf).symm t = g t := by rfl

end Iso

end Morphisms

section ElementClasses

variable {S : Type*} [SeparationOrder S]

/-- A separation `s` is *degenerate* if it equals its own reverse (`rev s = s`). -/
def IsDegenerate (s : S) : Prop :=
  rev s = s

lemma isDegenerate_def (s : S) : IsDegenerate s ↔ rev s = s := Iff.rfl

@[simp, grind =]
lemma isDegenerate_iff {s : S} : IsDegenerate s ↔ rev s = s := Iff.rfl

/-- A separation `s` is *small* if `s ≤ rev s`. -/
def IsSmall (s : S) : Prop :=
  s ≤ rev s

lemma isSmall_def (s : S) : IsSmall s ↔ s ≤ rev s := Iff.rfl

@[simp, grind =]
lemma isSmall_iff {s : S} : IsSmall s ↔ s ≤ rev s := Iff.rfl

/-- A separation `s` is *co-small* if `rev s ≤ s`. -/
def IsCoSmall (s : S) : Prop :=
  rev s ≤ s

lemma isCoSmall_def (s : S) : IsCoSmall s ↔ rev s ≤ s := Iff.rfl

@[simp, grind =]
lemma isCoSmall_iff {s : S} : IsCoSmall s ↔ rev s ≤ s := Iff.rfl

/-- A separation `s` is *trivial* if there exists `t : S` with `s < t` and `s < rev t`. -/
def IsTrivial (s : S) : Prop :=
  ∃ t : S, s < t ∧ s < rev t

lemma isTrivial_def (s : S) : IsTrivial s ↔ ∃ t : S, s < t ∧ s < rev t := Iff.rfl

lemma isTrivial_iff {s : S} : IsTrivial s ↔ ∃ t : S, s < t ∧ s < rev t := Iff.rfl

/-- A separation `s` is *co-trivial* if `rev s` is trivial. -/
def IsCoTrivial (s : S) : Prop :=
  IsTrivial (rev s)

lemma isCoTrivial_def (s : S) : IsCoTrivial s ↔ IsTrivial (rev s) := Iff.rfl

lemma isCoTrivial_iff {s : S} : IsCoTrivial s ↔ ∃ t : S, rev s < t ∧ rev s < rev t := by
  rw [isCoTrivial_def, isTrivial_iff]

variable (S) in
/-- A separation order `S` is *regular* if it contains no small separations. -/
def IsRegular : Prop :=
  ∀ s : S, ¬ IsSmall s

variable (S) in
lemma isRegular_def : IsRegular S ↔ ∀ s : S, ¬ IsSmall s := Iff.rfl

lemma isRegular_iff : IsRegular S ↔ ∀ s : S, ¬ s ≤ rev s := by
  simp [isRegular_def]

theorem isSmall_rev_iff {s : S} : IsSmall (rev s) ↔ IsCoSmall s := by
  simp

theorem isCoSmall_rev_iff {s : S} : IsCoSmall (rev s) ↔ IsSmall s := by
  simp

theorem isDegenerate_rev_iff {s : S} : IsDegenerate (rev s) ↔ IsDegenerate s := by
  simp [eq_comm]

/-- A separation is degenerate if and only if it is both small and co-small. -/
theorem isDegenerate_iff_isSmall_and_isCoSmall {s : S} :
    IsDegenerate s ↔ IsSmall s ∧ IsCoSmall s := by
  rw [isDegenerate_iff, isSmall_iff, isCoSmall_iff]
  exact ⟨fun h ↦ ⟨le_of_eq h.symm, le_of_eq h⟩, fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁⟩

/-- Every trivial separation satisfies `s < rev s`. -/
theorem IsTrivial.lt_rev {s : S} (hs : IsTrivial s) : s < rev s := by
  obtain ⟨t, hst, hsit⟩ := isTrivial_iff.mp hs
  exact hst.trans (lt_rev_iff_rev_lt.mpr hsit)

/-- Every trivial separation is small. -/
theorem IsTrivial.isSmall {s : S} (hs : IsTrivial s) : IsSmall s :=
  isSmall_iff.mpr hs.lt_rev.le

/-- No trivial separation is degenerate. -/
theorem IsTrivial.not_isDegenerate {s : S} (hs : IsTrivial s) : ¬ IsDegenerate s := by
  rw [isDegenerate_iff]
  exact hs.lt_rev.ne'

/-- Every co-trivial separation is co-small. -/
theorem IsCoTrivial.isCoSmall {s : S} (hs : IsCoTrivial s) : IsCoSmall s := by
  rw [← isSmall_rev_iff]
  exact (isCoTrivial_def s |>.mp hs).isSmall

theorem isTrivial_rev_iff {s : S} : IsTrivial (rev s) ↔ IsCoTrivial s :=
  (isCoTrivial_def s).symm

theorem isCoTrivial_rev_iff {s : S} : IsCoTrivial (rev s) ↔ IsTrivial s := by
  rw [isCoTrivial_def, rev_rev]

/-- Any separation strictly below a trivial separation is trivial. -/
theorem IsTrivial.of_lt {s t : S} (hst : s < t) (ht : IsTrivial t) : IsTrivial s := by
  obtain ⟨u, htu, htiu⟩ := isTrivial_iff.mp ht
  exact isTrivial_iff.mpr ⟨u, hst.trans htu, hst.trans htiu⟩

/-- Any separation strictly below a degenerate separation is trivial. -/
theorem IsTrivial.of_lt_isDegenerate {s t : S} (hst : s < t) (ht : IsDegenerate t) :
    IsTrivial s :=
  isTrivial_iff.mpr ⟨t, hst, (isDegenerate_iff.mp ht).symm ▸ hst⟩

/-- A separation order is regular if and only if it contains no co-small separations. -/
theorem isRegular_iff_not_isCoSmall : IsRegular S ↔ ∀ s : S, ¬ IsCoSmall s := by
  rw [isRegular_def]
  exact ⟨fun h s hs ↦ h (rev s) (isSmall_rev_iff.mpr hs),
    fun h s hs ↦ h (rev s) (isCoSmall_rev_iff.mpr hs)⟩

theorem IsRegular.not_isSmall (hS : IsRegular S) (s : S) : ¬ IsSmall s :=
  (isRegular_def S).mp hS s

theorem IsRegular.not_isCoSmall (hS : IsRegular S) (s : S) : ¬ IsCoSmall s :=
  isRegular_iff_not_isCoSmall.mp hS s

theorem IsRegular.not_isDegenerate (hS : IsRegular S) (s : S) : ¬ IsDegenerate s :=
  fun hs ↦ hS.not_isSmall s (isDegenerate_iff_isSmall_and_isCoSmall.mp hs).1

theorem IsRegular.not_isTrivial (hS : IsRegular S) (s : S) : ¬ IsTrivial s :=
  fun hs ↦ hS.not_isSmall s hs.isSmall

theorem IsRegular.not_isCoTrivial (hS : IsRegular S) (s : S) : ¬ IsCoTrivial s :=
  fun hs ↦ hS.not_isCoSmall s hs.isCoSmall

/-- In the powerset separation order `Set α`, a subset `A` is small iff `A = ∅`. -/
theorem isSmall_set_iff {α : Type*} (A : Set α) : IsSmall A ↔ A = ∅ := by
  rw [isSmall_iff]
  change A ⊆ Aᶜ ↔ A = ∅
  exact ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ h hx hx,
    fun h ↦ h ▸ Set.empty_subset _⟩

/-- In the powerset separation order `Set α`, a subset `A` is co-small iff `A = Set.univ`. -/
theorem isCoSmall_set_iff {α : Type*} (A : Set α) : IsCoSmall A ↔ A = Set.univ := by
  rw [isCoSmall_iff]
  change Aᶜ ⊆ A ↔ A = Set.univ
  refine ⟨fun h ↦ Set.eq_univ_of_forall fun x ↦ ?_, fun h ↦ h ▸ Set.subset_univ _⟩
  by_cases hx : x ∈ A
  · exact hx
  · exact h hx

/-- In the powerset separation order `Set α`, a subset `A` is degenerate iff `α` is empty. -/
theorem isDegenerate_set_iff {α : Type*} (A : Set α) : IsDegenerate A ↔ IsEmpty α := by
  rw [isDegenerate_iff_isSmall_and_isCoSmall, isSmall_set_iff, isCoSmall_set_iff]
  refine ⟨fun ⟨h₀, h₁⟩ ↦ ⟨fun x ↦ ?_⟩, fun _ ↦ ?_⟩
  · have hx : x ∈ (∅ : Set α) := h₀ ▸ h₁.symm ▸ Set.mem_univ x
    exact False.elim hx
  · exact ⟨Set.eq_empty_of_isEmpty A, Subsingleton.elim A Set.univ⟩

/-- In the powerset separation order `Set α`, a subset `A` is trivial iff `A = ∅` and
`Nontrivial α`. -/
theorem isTrivial_set_iff {α : Type*} (A : Set α) : IsTrivial A ↔ A = ∅ ∧ Nontrivial α := by
  constructor
  · intro hA
    have hempty : A = ∅ := (isSmall_set_iff A).mp hA.isSmall
    obtain ⟨B, hAB, hABc⟩ := isTrivial_iff.mp hA
    have hB : ∅ ⊂ B := hempty ▸ hAB
    have hBc : ∅ ⊂ Bᶜ := hempty ▸ hABc
    obtain ⟨x, hx⟩ := Set.nonempty_of_ssubset' hB
    obtain ⟨y, hy⟩ := Set.nonempty_of_ssubset' hBc
    exact ⟨hempty, ⟨x, y, fun hxy ↦ hy (hxy ▸ hx)⟩⟩
  · rintro ⟨rfl, ⟨x, y, hxy⟩⟩
    refine isTrivial_iff.mpr ⟨({x} : Set α), ?_, ?_⟩
    · exact Set.ssubset_iff_subset_ne.mpr
        ⟨Set.empty_subset _, (Set.singleton_nonempty x).ne_empty.symm⟩
    · change (∅ : Set α) ⊂ ({x} : Set α)ᶜ
      refine Set.ssubset_iff_subset_ne.mpr ⟨Set.empty_subset _, ?_⟩
      exact (Set.Nonempty.ne_empty ⟨y, fun hy ↦ hxy (Set.mem_singleton_iff.mp hy).symm⟩).symm

/-- In `SetSeparation V`, `s` is small iff `s.fst ⊆ s.snd`. -/
theorem isSmall_setSeparation_iff {V : Type*} (s : SetSeparation V) :
    IsSmall s ↔ s.fst ⊆ s.snd := by
  rw [isSmall_iff, SetSeparation.le_iff, SetSeparation.rev_fst, SetSeparation.rev_snd, and_self]

/-- In `SetSeparation V`, `s` is co-small iff `s.snd ⊆ s.fst`. -/
theorem isCoSmall_setSeparation_iff {V : Type*} (s : SetSeparation V) :
    IsCoSmall s ↔ s.snd ⊆ s.fst := by
  rw [isCoSmall_iff, SetSeparation.le_iff, SetSeparation.rev_fst, SetSeparation.rev_snd, and_self]

/-- A collection `O : Set (SetSeparation V)` is regular (`Combinatorics.IsRegular O`) iff it
contains no co-small set separation. -/
theorem isRegular_setSeparation_iff_forall_not_isCoSmall {V : Type*}
    (O : Set (SetSeparation V)) :
    Combinatorics.IsRegular O ↔ ∀ ⦃s : SetSeparation V⦄, s ∈ O → ¬ IsCoSmall s := by
  rw [isRegular_iff_fst_ne_univ]
  refine forall_congr' fun s ↦ imp_congr_right fun _ ↦ not_congr ?_
  rw [isCoSmall_setSeparation_iff]
  refine ⟨fun hfst ↦ hfst.symm ▸ Set.subset_univ _, fun hsub ↦ ?_⟩
  rw [← Set.union_eq_left.mpr hsub, s.union_eq]

/-- In the canonical product separation order `α × αᵒᵈ`, `x` is small iff
`x.1 ≤ OrderDual.ofDual x.2`. -/
theorem isSmall_prodOrderDual_iff {α : Type*} [PartialOrder α] (x : α × αᵒᵈ) :
    IsSmall x ↔ x.1 ≤ OrderDual.ofDual x.2 := by
  rw [isSmall_iff, Prod.le_def, prodOrderDual_rev_fst, prodOrderDual_rev_snd]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, OrderDual.le_toDual.mpr h⟩⟩

/-- In the canonical product separation order `α × αᵒᵈ`, `x` is co-small iff
`OrderDual.ofDual x.2 ≤ x.1`. -/
theorem isCoSmall_prodOrderDual_iff {α : Type*} [PartialOrder α] (x : α × αᵒᵈ) :
    IsCoSmall x ↔ OrderDual.ofDual x.2 ≤ x.1 := by
  rw [isCoSmall_iff, Prod.le_def, prodOrderDual_rev_fst, prodOrderDual_rev_snd]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, OrderDual.toDual_le.mpr h⟩⟩

end ElementClasses

end SeparationOrder

end Combinatorics
