module

public import PaperLib.Algebra.Group.InverseSemigroup
public import Mathlib.Algebra.Group.Subsemigroup.Operations
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Local Subsemigroups, Sandwich Variants, and Mutual-Inverse Reciprocity

This module develops the general algebraic theory of local subsemigroups $a S a$, two-sided
sandwich sets $a S b$, Hickey's sandwich variants $S^a = (S, \star_a)$ with $x \star_a y = x a y$,
two-sided sandwich variants $(a S b, \star_w)$, functoriality and unit-shifting isomorphisms, and
East's reciprocity isomorphisms for mutually inverse semigroup elements ($a b a = a$, $b a b = b$),
together with concrete sharpness counterexamples on transformation monoids.

## Main declarations

- `PaperLib.Semigroup.localSubsemigroup`, `PaperLib.Semigroup.mkLocal`,
  `PaperLib.Semigroup.twoSidedSet`, `PaperLib.MulEquiv.localSubsemigroupCongr`,
  `PaperLib.Units.localSubsemigroup_eq_top`, `PaperLib.IsUnit.localSubsemigroup_eq_top`,
  `PaperLib.Units.localSubsemigroupMulEquiv`,
  `PaperLib.IsUnit.nonempty_localSubsemigroup_mulEquiv`: local subsemigroups $a S a$, two-sided
  sandwich sets $a S b$, isomorphism transport, and unit local subsemigroups.
- `PaperLib.Semigroup.Variant`, `PaperLib.Semigroup.Variant.equiv`,
  `PaperLib.Semigroup.Variant.congr`, `PaperLib.Semigroup.card_variant`,
  `PaperLib.Semigroup.natCard_variant`, `PaperLib.MulEquiv.variantCongr`,
  `PaperLib.Semigroup.Variant.unitsMulEquiv`, `PaperLib.Units.variantMulEquiv`,
  `PaperLib.IsUnit.nonempty_variant_mulEquiv`: Hickey's sandwich variants $S^a$, cardinality
  preservation, isomorphism transport, and two-sided unit shifting $M^{u c v} \simeq_* M^c$ and
  $M^u \simeq_* M$.
- `PaperLib.Semigroup.TwoSidedVariant`,
  `PaperLib.IsSemigroupInverse.twoSidedSet_eq_localSubsemigroup_left`,
  `PaperLib.IsSemigroupInverse.twoSidedSet_eq_localSubsemigroup_right`,
  `PaperLib.IsSemigroupInverse.twoSidedVariantRightMulEquivVariantLocal`,
  `PaperLib.IsSemigroupInverse.twoSidedVariantLeftMulEquivVariantLocal`,
  `PaperLib.IsSemigroupInverse.localMulEquivTwoSidedRight`,
  `PaperLib.IsSemigroupInverse.localMulEquivTwoSidedLeft`,
  `PaperLib.IsSemigroupInverse.twoSidedRightMulEquivTwoSidedLeft`,
  `PaperLib.IsSemigroupInverse.localMulEquivVariantRight`,
  `PaperLib.IsSemigroupInverse.localMulEquivVariantLeft`: two-sided sandwich variants and East's
  reciprocity isomorphisms $(a S a, \cdot) \simeq_* (a S b, \star_{a^2 b}) \simeq_*
  (e S e)^{a^2 b} \simeq_* (b S a, \star_{b a^2}) \simeq_* (f S f)^{b a^2}$.
- `PaperLib.Semigroup.not_nonempty_variant_end_bool_const_false_mulEquiv`,
  `PaperLib.Semigroup.exists_regular_idempotent_mul_twoSidedSet_ne_localSubsemigroup`: concrete
  sharpness counterexamples showing that `IsUnit` cannot be dropped in
  `PaperLib.IsUnit.nonempty_variant_mulEquiv` and mutual invertibility cannot be weakened to
  regularity with idempotent products in
  `PaperLib.IsSemigroupInverse.twoSidedSet_eq_localSubsemigroup_left`.

## References

- J. B. Hickey, *Semigroups under a sandwich operation*, Proc. Edinburgh Math. Soc. (1983).
- T. A. Khan and M. V. Lawson, *Variants of regular semigroups*, Semigroup Forum (2001).
- I. Dolinka and J. East, *Variants of finite full transformation semigroups*, Internat. J. Algebra
  Comput. (2015).
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press (1995).
-/

public section

namespace PaperLib

namespace Semigroup

section LocalSubsemigroup

/-- The local subsemigroup $a S a = \{x \in S \mid \exists u \in S,\; a u a = x\}$ of a semigroup
$S$ compressed at an element $a \in S$. -/
@[expose] def localSubsemigroup (S : Type*) [Semigroup S] (a : S) : Subsemigroup S where
  carrier := {x : S | ∃ u : S, a * u * a = x}
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u * (a * a) * v, by simp only [mul_assoc]⟩

/-- Definitional carrier formula for `PaperLib.Semigroup.localSubsemigroup`. -/
lemma localSubsemigroup_def (S : Type*) [Semigroup S] (a : S) :
    (localSubsemigroup S a).carrier = {x : S | ∃ u : S, a * u * a = x} := rfl

@[grind =]
theorem mem_localSubsemigroup_iff {S : Type*} [Semigroup S] {a x : S} :
    x ∈ localSubsemigroup S a ↔ ∃ u : S, a * u * a = x := Iff.rfl

/-- Set coercion formula for `PaperLib.Semigroup.localSubsemigroup`. -/
theorem coe_localSubsemigroup (S : Type*) [Semigroup S] (a : S) :
    (localSubsemigroup S a : Set S) = {x : S | ∃ u : S, a * u * a = x} := rfl

/-- For every element $a$ of a semigroup $S$, the cube $a \cdot a \cdot a$ belongs to $a S a$. -/
theorem pow_three_mem_localSubsemigroup {S : Type*} [Semigroup S] (a : S) :
    a * a * a ∈ localSubsemigroup S a := ⟨a, rfl⟩

/-- Canonical constructor packaging $a u a$ as an element of
`PaperLib.Semigroup.localSubsemigroup S a`. -/
@[expose] def mkLocal {S : Type*} [Semigroup S] (a u : S) : localSubsemigroup S a :=
  ⟨a * u * a, ⟨u, rfl⟩⟩

/-- Definitional unfolding of `PaperLib.Semigroup.mkLocal`. -/
lemma mkLocal_def {S : Type*} [Semigroup S] (a u : S) :
    mkLocal a u = ⟨a * u * a, ⟨u, rfl⟩⟩ := rfl

@[simp, grind =]
theorem coe_mkLocal {S : Type*} [Semigroup S] (a u : S) :
    (mkLocal a u : S) = a * u * a := rfl

/-- The two-sided sandwich set $a S b = \{x \in S \mid \exists u \in S,\; a u b = x\}$. -/
@[expose] def twoSidedSet (S : Type*) [Mul S] (a b : S) : Set S :=
  {x : S | ∃ u : S, a * u * b = x}

/-- Definitional unfolding of `PaperLib.Semigroup.twoSidedSet`. -/
lemma twoSidedSet_def (S : Type*) [Mul S] (a b : S) :
    twoSidedSet S a b = {x : S | ∃ u : S, a * u * b = x} := rfl

@[grind =]
theorem mem_twoSidedSet_iff {S : Type*} [Mul S] {a b x : S} :
    x ∈ twoSidedSet S a b ↔ ∃ u : S, a * u * b = x := Iff.rfl

/-- When $a = b$ in a semigroup $S$, the two-sided sandwich set $a S a$ coincides with the carrier
of `PaperLib.Semigroup.localSubsemigroup S a`. -/
@[simp]
theorem twoSidedSet_self_eq_coe_localSubsemigroup (S : Type*) [Semigroup S] (a : S) :
    twoSidedSet S a a = (localSubsemigroup S a : Set S) := rfl

end LocalSubsemigroup

end Semigroup

section LocalSubsemigroupTransportAndUnits

/-- A semigroup isomorphism $\varphi : S \simeq_* T$ restricts to an isomorphism between the local
subsemigroups $a S a$ and $\varphi(a) T \varphi(a)$. -/
@[expose] def MulEquiv.localSubsemigroupCongr {S T : Type*} [Semigroup S] [Semigroup T]
    (φ : S ≃* T) (a : S) :
    Semigroup.localSubsemigroup S a ≃* Semigroup.localSubsemigroup T (φ a) where
  toFun x := ⟨φ x.1, by
    obtain ⟨u, hu⟩ := x.2
    exact ⟨φ u, by rw [← map_mul, ← map_mul, hu]⟩⟩
  invFun y := ⟨φ.symm y.1, by
    obtain ⟨v, hv⟩ := y.2
    refine ⟨φ.symm v, φ.injective ?_⟩
    simp only [map_mul, MulEquiv.apply_symm_apply, hv]⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (φ.apply_symm_apply y.1)
  map_mul' x₁ x₂ := Subtype.ext (map_mul φ x₁.1 x₂.1)

@[simp, grind =]
theorem MulEquiv.coe_localSubsemigroupCongr_apply {S T : Type*} [Semigroup S] [Semigroup T]
    (φ : S ≃* T) (a : S) (x : Semigroup.localSubsemigroup S a) :
    (MulEquiv.localSubsemigroupCongr φ a x : T) = φ x.1 := rfl

theorem MulEquiv.coe_localSubsemigroupCongr_symm_apply {S T : Type*} [Semigroup S] [Semigroup T]
    (φ : S ≃* T) (a : S) (y : Semigroup.localSubsemigroup T (φ a)) :
    ((MulEquiv.localSubsemigroupCongr φ a).symm y : S) = φ.symm y.1 := rfl

@[simp]
theorem MulEquiv.localSubsemigroupCongr_symm {S T : Type*} [Semigroup S] [Semigroup T]
    (φ : S ≃* T) (a : S) :
    (MulEquiv.localSubsemigroupCongr φ a).symm =
      (MulEquiv.localSubsemigroupCongr φ.symm (φ a)).trans
        (_root_.MulEquiv.subsemigroupCongr
          (congrArg (Semigroup.localSubsemigroup S) (φ.symm_apply_apply a))) := by
  ext y
  rfl

/-- For any unit $u$ of a monoid $M$, the local subsemigroup $u M u$ is the entire monoid $M$. -/
theorem Units.localSubsemigroup_eq_top {M : Type*} [Monoid M] (u : Mˣ) :
    Semigroup.localSubsemigroup M (u : M) = ⊤ := by
  ext x
  rw [Semigroup.mem_localSubsemigroup_iff]
  simp only [Subsemigroup.mem_top, iff_true]
  exact ⟨↑u⁻¹ * x * ↑u⁻¹, by simp [mul_assoc]⟩

/-- For any invertible element $a$ of a monoid $M$, the local subsemigroup $a M a$ equals $\top$. -/
theorem IsUnit.localSubsemigroup_eq_top {M : Type*} [Monoid M] {a : M} (ha : IsUnit a) :
    Semigroup.localSubsemigroup M a = ⊤ := by
  obtain ⟨u, rfl⟩ := ha
  exact Units.localSubsemigroup_eq_top u

/-- Canonical multiplicative isomorphism $u M u \simeq_* M$ for a unit $u \in M^\times$. -/
@[expose] def Units.localSubsemigroupMulEquiv {M : Type*} [Monoid M] (u : Mˣ) :
    Semigroup.localSubsemigroup M (u : M) ≃* M where
  toFun x := x.1
  invFun y := ⟨y, ⟨↑u⁻¹ * y * ↑u⁻¹, by simp [mul_assoc]⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem Units.localSubsemigroupMulEquiv_apply {M : Type*} [Monoid M] (u : Mˣ)
    (x : Semigroup.localSubsemigroup M (u : M)) :
    Units.localSubsemigroupMulEquiv u x = x.1 := rfl

@[simp, grind =]
theorem Units.coe_localSubsemigroupMulEquiv_symm_apply {M : Type*} [Monoid M] (u : Mˣ) (y : M) :
    ((Units.localSubsemigroupMulEquiv u).symm y : M) = y := rfl

/-- If $a \in M$ is a unit of a monoid $M$, then $a M a$ is isomorphic as a semigroup to $M$. -/
theorem IsUnit.nonempty_localSubsemigroup_mulEquiv {M : Type*} [Monoid M] {a : M}
    (ha : IsUnit a) : Nonempty (Semigroup.localSubsemigroup M a ≃* M) := by
  obtain ⟨u, rfl⟩ := ha
  exact ⟨Units.localSubsemigroupMulEquiv u⟩

end LocalSubsemigroupTransportAndUnits

namespace Semigroup

section Variant

/-- Hickey's sandwich variant $S^a = (S, \star_a)$ of a carrier $S$ at an element $a \in S$,
equipped (when $S$ is a semigroup) with the sandwich multiplication $x \star_a y = x a y$. -/
@[ext]
structure Variant (S : Type*) (a : S) where
  /-- Underlying element of $S$ in the sandwich variant $S^a$. -/
  val : S

namespace Variant

/-- Underlying bijection identifying `PaperLib.Semigroup.Variant S a` with `S`. -/
@[expose] def equiv (S : Type*) (a : S) : Variant S a ≃ S where
  toFun := Variant.val
  invFun := Variant.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `PaperLib.Semigroup.Variant.equiv`. -/
lemma equiv_def (S : Type*) (a : S) :
    equiv S a = ⟨Variant.val, Variant.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem equiv_apply {S : Type*} {a : S} (x : Variant S a) :
    equiv S a x = x.val := rfl

@[simp, grind =]
theorem equiv_symm_apply {S : Type*} {a : S} (x : S) :
    (equiv S a).symm x = ⟨x⟩ := rfl

/-- Decidable equality on `PaperLib.Semigroup.Variant S a` inherited from `S`. -/
instance instDecidableEq {S : Type*} [DecidableEq S] (a : S) : DecidableEq (Variant S a) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) Variant.ext_iff.symm

/-- Finite enumeration on `PaperLib.Semigroup.Variant S a` inherited from `S`. -/
instance instFintype {S : Type*} [Fintype S] (a : S) : Fintype (Variant S a) :=
  Fintype.ofEquiv S (equiv S a).symm

/-- Finiteness of `PaperLib.Semigroup.Variant S a` inherited from `S`. -/
instance instFinite {S : Type*} [Finite S] (a : S) : Finite (Variant S a) :=
  Finite.of_equiv S (equiv S a).symm

/-- Canonical default inhabitant `⟨a⟩` of `PaperLib.Semigroup.Variant S a`. -/
instance instInhabited {S : Type*} (a : S) : Inhabited (Variant S a) := ⟨⟨a⟩⟩

/-- Every sandwich variant `PaperLib.Semigroup.Variant S a` is nonempty via `⟨a⟩`. -/
instance instNonempty {S : Type*} (a : S) : Nonempty (Variant S a) := ⟨⟨a⟩⟩

/-- Subsingleton structure on `PaperLib.Semigroup.Variant S a` inherited from `S`. -/
instance instSubsingleton {S : Type*} [Subsingleton S] (a : S) : Subsingleton (Variant S a) :=
  (equiv S a).injective.subsingleton

/-- Nontriviality of `PaperLib.Semigroup.Variant S a` inherited from `S`. -/
instance instNontrivial {S : Type*} [Nontrivial S] (a : S) : Nontrivial (Variant S a) :=
  (equiv S a).symm.injective.nontrivial

/-- Sandwich multiplication $x \star_a y = x a y$ on `PaperLib.Semigroup.Variant S a`. -/
instance instMul {S : Type*} [Mul S] (a : S) : Mul (Variant S a) where
  mul x y := ⟨x.val * a * y.val⟩

@[simp, grind =]
theorem val_mul {S : Type*} [Mul S] {a : S} (x y : Variant S a) :
    (x * y).val = x.val * a * y.val := rfl

@[simp, grind =]
theorem mk_mul_mk {S : Type*} [Mul S] (a x y : S) :
    (⟨x⟩ : Variant S a) * ⟨y⟩ = ⟨x * a * y⟩ := rfl

/-- Associative sandwich semigroup structure $x \star_a y = x a y$ on
`PaperLib.Semigroup.Variant S a`. -/
instance instSemigroup {S : Type*} [Semigroup S] (a : S) : Semigroup (Variant S a) where
  mul_assoc x y z := Variant.ext (by simp only [val_mul, mul_assoc])

/-- Semigroup instance for `PaperLib.Semigroup.Variant (Function.End α) a` when `a` is given
directly as a function `α → α` (bridging `TransparencyMode.instances` between `Function.End α`
and `α → α`). -/
instance instSemigroupFunctionEnd {α : Type*} (a : α → α) :
    Semigroup (Variant (Function.End α) a) :=
  instSemigroup (S := Function.End α) a

/-- Semigroup isomorphism `Variant S a ≃* Variant S b` induced by an equality $a = b$. -/
@[expose] def congr {S : Type*} [Semigroup S] {a b : S} (h : a = b) :
    Variant S a ≃* Variant S b where
  toFun x := ⟨x.val⟩
  invFun y := ⟨y.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by subst h; rfl

@[simp, grind =]
theorem val_congr_apply {S : Type*} [Semigroup S] {a b : S} (h : a = b) (x : Variant S a) :
    (congr h x).val = x.val := rfl

@[simp, grind =]
theorem congr_refl {S : Type*} [Semigroup S] (a : S) :
    congr (rfl : a = a) = MulEquiv.refl (Variant S a) := rfl

@[simp, grind =]
theorem congr_symm {S : Type*} [Semigroup S] {a b : S} (h : a = b) :
    (congr h).symm = congr h.symm := rfl

/-- Two-sided unit-shifting isomorphism $M^{u c v} \simeq_* M^c$ sending $x \mapsto v x u$ with
inverse $y \mapsto v^{-1} y u^{-1}$. -/
@[expose] def unitsMulEquiv {M : Type*} [Monoid M] (c : M) (u v : Mˣ) :
    Variant M ((u : M) * c * (v : M)) ≃* Variant M c where
  toFun x := ⟨(v : M) * x.val * (u : M)⟩
  invFun y := ⟨(↑v⁻¹ : M) * y.val * (↑u⁻¹ : M)⟩
  left_inv x := Variant.ext (by simp [mul_assoc])
  right_inv y := Variant.ext (by simp [mul_assoc])
  map_mul' x₁ x₂ := Variant.ext (by simp only [val_mul, mul_assoc])

@[simp, grind =]
theorem unitsMulEquiv_apply {M : Type*} [Monoid M] (c : M) (u v : Mˣ)
    (x : Variant M ((u : M) * c * (v : M))) :
    unitsMulEquiv c u v x = ⟨(v : M) * x.val * (u : M)⟩ := rfl

@[simp, grind =]
theorem unitsMulEquiv_symm_apply {M : Type*} [Monoid M] (c : M) (u v : Mˣ) (y : Variant M c) :
    (unitsMulEquiv c u v).symm y = ⟨(↑v⁻¹ : M) * y.val * (↑u⁻¹ : M)⟩ := rfl

theorem val_unitsMulEquiv_apply {M : Type*} [Monoid M] (c : M) (u v : Mˣ)
    (x : Variant M ((u : M) * c * (v : M))) :
    (unitsMulEquiv c u v x).val = (v : M) * x.val * (u : M) := rfl

theorem val_unitsMulEquiv_symm_apply {M : Type*} [Monoid M] (c : M) (u v : Mˣ)
    (y : Variant M c) :
    ((unitsMulEquiv c u v).symm y).val = (↑v⁻¹ : M) * y.val * (↑u⁻¹ : M) := rfl

end Variant

/-- The finite cardinality of `PaperLib.Semigroup.Variant S a` equals that of `S`. -/
@[simp]
theorem card_variant {S : Type*} [Fintype S] (a : S) :
    Fintype.card (Variant S a) = Fintype.card S :=
  Fintype.card_congr (Variant.equiv S a)

/-- The `Nat.card` of `PaperLib.Semigroup.Variant S a` equals that of `S`. -/
@[simp]
theorem natCard_variant {S : Type*} (a : S) :
    Nat.card (Variant S a) = Nat.card S :=
  Nat.card_congr (Variant.equiv S a)

end Variant

end Semigroup

section VariantTransportAndUnits

/-- Any semigroup isomorphism $\varphi : S \simeq_* T$ induces a semigroup isomorphism of sandwich
variants $S^c \simeq_* T^{\varphi(c)}$. -/
@[expose] def MulEquiv.variantCongr {S T : Type*} [Semigroup S] [Semigroup T]
    (φ : S ≃* T) (c : S) :
    Semigroup.Variant S c ≃* Semigroup.Variant T (φ c) where
  toFun x := ⟨φ x.val⟩
  invFun y := ⟨φ.symm y.val⟩
  left_inv x := Semigroup.Variant.ext (φ.symm_apply_apply x.val)
  right_inv y := Semigroup.Variant.ext (φ.apply_symm_apply y.val)
  map_mul' x₁ x₂ := Semigroup.Variant.ext (by simp only [Semigroup.Variant.val_mul, map_mul])

@[simp, grind =]
theorem MulEquiv.val_variantCongr_apply {S T : Type*} [Semigroup S] [Semigroup T]
    (φ : S ≃* T) (c : S) (x : Semigroup.Variant S c) :
    (MulEquiv.variantCongr φ c x).val = φ x.val := rfl

theorem MulEquiv.val_variantCongr_symm_apply {S T : Type*} [Semigroup S] [Semigroup T]
    (φ : S ≃* T) (c : S) (y : Semigroup.Variant T (φ c)) :
    ((MulEquiv.variantCongr φ c).symm y).val = φ.symm y.val := rfl

@[simp, grind =]
theorem MulEquiv.variantCongr_symm {S T : Type*} [Semigroup S] [Semigroup T]
    (φ : S ≃* T) (c : S) :
    (MulEquiv.variantCongr φ c).symm =
      (MulEquiv.variantCongr φ.symm (φ c)).trans
        (Semigroup.Variant.congr (φ.symm_apply_apply c)) := by
  ext y
  rfl

/-- Right translation $x \mapsto x u$ gives a canonical isomorphism $M^u \simeq_* M$ for any unit
$u \in M^\times$ of a monoid $M$. -/
@[expose] def Units.variantMulEquiv {M : Type*} [Monoid M] (u : Mˣ) :
    Semigroup.Variant M (u : M) ≃* M where
  toFun x := x.val * (u : M)
  invFun y := ⟨y * (↑u⁻¹ : M)⟩
  left_inv x := Semigroup.Variant.ext (by simp [mul_assoc])
  right_inv y := by simp [mul_assoc]
  map_mul' x₁ x₂ := by simp only [Semigroup.Variant.val_mul, mul_assoc]

@[simp, grind =]
theorem Units.variantMulEquiv_apply {M : Type*} [Monoid M] (u : Mˣ)
    (x : Semigroup.Variant M (u : M)) :
    Units.variantMulEquiv u x = x.val * (u : M) := rfl

@[simp, grind =]
theorem Units.variantMulEquiv_symm_apply {M : Type*} [Monoid M] (u : Mˣ) (y : M) :
    (Units.variantMulEquiv u).symm y = ⟨y * (↑u⁻¹ : M)⟩ := rfl

theorem Units.val_variantMulEquiv_symm_apply {M : Type*} [Monoid M] (u : Mˣ) (y : M) :
    ((Units.variantMulEquiv u).symm y).val = y * (↑u⁻¹ : M) := rfl

/-- If $a \in M$ is a unit of a monoid $M$, then the sandwich variant $M^a$ is isomorphic to $M$. -/
theorem IsUnit.nonempty_variant_mulEquiv {M : Type*} [Monoid M] {a : M} (ha : IsUnit a) :
    Nonempty (Semigroup.Variant M a ≃* M) := by
  obtain ⟨u, rfl⟩ := ha
  exact ⟨Units.variantMulEquiv u⟩

end VariantTransportAndUnits

namespace Semigroup

section TwoSidedVariant

/-- The two-sided sandwich variant $(a S b, \star_w)$ on the subset
`PaperLib.Semigroup.twoSidedSet S a b` with sandwich element $w \in S$ and multiplication
$x \star_w y = x w y$. -/
@[ext]
structure TwoSidedVariant (S : Type*) [Mul S] (a b w : S) where
  /-- Underlying element of the two-sided sandwich set $a S b$. -/
  val : twoSidedSet S a b

namespace TwoSidedVariant

/-- Underlying bijection between `PaperLib.Semigroup.TwoSidedVariant S a b w` and
`twoSidedSet S a b`. -/
@[expose] def equiv (S : Type*) [Mul S] (a b w : S) :
    TwoSidedVariant S a b w ≃ twoSidedSet S a b where
  toFun := TwoSidedVariant.val
  invFun := TwoSidedVariant.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `PaperLib.Semigroup.TwoSidedVariant.equiv`. -/
lemma equiv_def (S : Type*) [Mul S] (a b w : S) :
    equiv S a b w = ⟨TwoSidedVariant.val, TwoSidedVariant.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem equiv_apply {S : Type*} [Mul S] {a b w : S} (x : TwoSidedVariant S a b w) :
    equiv S a b w x = x.val := rfl

@[simp, grind =]
theorem equiv_symm_apply {S : Type*} [Mul S] {a b w : S} (x : twoSidedSet S a b) :
    (equiv S a b w).symm x = ⟨x⟩ := rfl

/-- Extensionality for `PaperLib.Semigroup.TwoSidedVariant` via underlying ambient elements in
$S$. -/
theorem ext_coe {S : Type*} [Mul S] {a b w : S} {x y : TwoSidedVariant S a b w}
    (h : (x.val : S) = (y.val : S)) : x = y :=
  TwoSidedVariant.ext (Subtype.ext h)

/-- Decidable equality on `PaperLib.Semigroup.TwoSidedVariant S a b w` inherited from `S`. -/
instance instDecidableEq {S : Type*} [Mul S] [DecidableEq S] (a b w : S) :
    DecidableEq (TwoSidedVariant S a b w) :=
  fun x y ↦ decidable_of_iff ((x.val : S) = (y.val : S))
    ⟨ext_coe, congrArg (fun z : TwoSidedVariant S a b w ↦ (z.val : S))⟩

/-- Canonical default element $a w b \in a S b$ of
`PaperLib.Semigroup.TwoSidedVariant S a b w`. -/
instance instInhabited {S : Type*} [Mul S] (a b w : S) :
    Inhabited (TwoSidedVariant S a b w) :=
  ⟨⟨⟨a * w * b, ⟨w, rfl⟩⟩⟩⟩

/-- Every `PaperLib.Semigroup.TwoSidedVariant S a b w` is nonempty, witnessed by
$a w b \in a S b$. -/
instance instNonempty {S : Type*} [Mul S] (a b w : S) :
    Nonempty (TwoSidedVariant S a b w) :=
  ⟨default⟩

/-- Finiteness of `PaperLib.Semigroup.TwoSidedVariant S a b w` inherited from `[Finite S]`. -/
instance instFinite {S : Type*} [Mul S] [Finite S] (a b w : S) :
    Finite (TwoSidedVariant S a b w) :=
  Finite.of_equiv (twoSidedSet S a b) (equiv S a b w).symm

/-- Finite enumeration on `PaperLib.Semigroup.TwoSidedVariant S a b w` when `twoSidedSet S a b` is
a `Fintype`. -/
instance instFintype {S : Type*} [Mul S] (a b w : S) [Fintype (twoSidedSet S a b)] :
    Fintype (TwoSidedVariant S a b w) :=
  Fintype.ofEquiv (twoSidedSet S a b) (equiv S a b w).symm

/-- Sandwich multiplication $x \star_w y = x w y$ on
`PaperLib.Semigroup.TwoSidedVariant S a b w`. -/
instance instMul {S : Type*} [Semigroup S] (a b w : S) :
    Mul (TwoSidedVariant S a b w) where
  mul x y :=
    ⟨⟨(x.val : S) * w * (y.val : S), by
      obtain ⟨u, hu⟩ := x.val.2
      obtain ⟨v, hv⟩ := y.val.2
      exact ⟨u * b * w * a * v, by rw [← hu, ← hv]; simp only [mul_assoc]⟩⟩⟩

@[simp, grind =]
theorem coe_val_mul {S : Type*} [Semigroup S] {a b w : S} (x y : TwoSidedVariant S a b w) :
    ((x * y).val : S) = (x.val : S) * w * (y.val : S) := rfl

/-- Associative sandwich semigroup structure $x \star_w y = x w y$ on
`PaperLib.Semigroup.TwoSidedVariant S a b w`. -/
instance instSemigroup {S : Type*} [Semigroup S] (a b w : S) :
    Semigroup (TwoSidedVariant S a b w) where
  mul_assoc x y z := ext_coe (by simp only [coe_val_mul, mul_assoc])

end TwoSidedVariant

end TwoSidedVariant

end Semigroup

namespace IsSemigroupInverse

section EastReciprocity

variable {S : Type*} [Semigroup S] {a b : S}

/-- If $a$ and $b$ are mutually inverse semigroup elements, then $a b$ satisfies
`IsIdempotentElem`. -/
theorem isIdempotentElem_mul_right (h : IsSemigroupInverse a b) : IsIdempotentElem (a * b) :=
  _root_.IsSemigroupInverse.mul_right_idempotent h

/-- If $a$ and $b$ are mutually inverse semigroup elements, then $b a$ satisfies
`IsIdempotentElem`. -/
theorem isIdempotentElem_mul_left (h : IsSemigroupInverse a b) : IsIdempotentElem (b * a) :=
  _root_.IsSemigroupInverse.mul_left_idempotent h

/-- East's two-sided sandwich identity $a S b = (a b) S (a b)$ for mutually inverse elements $a, b$
($a b a = a$, $b a b = b$). -/
theorem twoSidedSet_eq_localSubsemigroup_left (h : IsSemigroupInverse a b) :
    Semigroup.twoSidedSet S a b = Semigroup.localSubsemigroup S (a * b) := by
  ext x
  simp only [Semigroup.mem_twoSidedSet_iff, SetLike.mem_coe, Semigroup.mem_localSubsemigroup_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩
    refine ⟨a * u * b, ?_⟩
    calc
      (a * b) * (a * u * b) * (a * b) = (a * b * a) * u * (b * a * b) := by simp only [mul_assoc]
      _ = a * u * b := by rw [h.1, h.2]
  · rintro ⟨v, rfl⟩
    exact ⟨b * v * a, by simp only [mul_assoc]⟩

/-- East's dual two-sided sandwich identity $b S a = (b a) S (b a)$ for mutually inverse elements
$a, b$ ($a b a = a$, $b a b = b$). -/
theorem twoSidedSet_eq_localSubsemigroup_right (h : IsSemigroupInverse a b) :
    Semigroup.twoSidedSet S b a = Semigroup.localSubsemigroup S (b * a) :=
  twoSidedSet_eq_localSubsemigroup_left (_root_.IsSemigroupInverse.symm h)

/-- For mutually inverse elements $a, b \in S$, the sandwich element $a^2 b$ belongs to the
idempotent local subsemigroup $(a b) S (a b)$. -/
theorem mul_self_mul_mem_localSubsemigroup_left (h : IsSemigroupInverse a b) :
    a * a * b ∈ Semigroup.localSubsemigroup S (a * b) :=
  ⟨a, by
    calc
      (a * b) * a * (a * b) = (a * b * a) * (a * b) := by simp only [mul_assoc]
      _ = a * a * b := by rw [h.1, mul_assoc]⟩

/-- For mutually inverse elements $a, b \in S$, the sandwich element $b a^2$ belongs to the
idempotent local subsemigroup $(b a) S (b a)$. -/
theorem mul_mul_self_mem_localSubsemigroup_right (h : IsSemigroupInverse a b) :
    b * a * a ∈ Semigroup.localSubsemigroup S (b * a) :=
  ⟨a, by
    calc
      (b * a) * a * (b * a) = b * a * (a * b * a) := by simp only [mul_assoc]
      _ = b * a * a := by rw [h.1]⟩

/-- Canonical semigroup isomorphism $(a S b, \star_{a^2 b}) \simeq_* ((a b) S (a b))^{a^2 b}$
induced by $a S b = (a b) S (a b)$ for mutually inverse elements $a, b \in S$. -/
@[expose] def twoSidedVariantRightMulEquivVariantLocal (h : IsSemigroupInverse a b) :
    Semigroup.TwoSidedVariant S a b (a * a * b) ≃*
      Semigroup.Variant (Semigroup.localSubsemigroup S (a * b))
        ⟨a * a * b, mul_self_mul_mem_localSubsemigroup_left h⟩ where
  toFun x := ⟨⟨x.val.1, by
    rw [← SetLike.mem_coe, ← twoSidedSet_eq_localSubsemigroup_left h]
    exact x.val.2⟩⟩
  invFun y := ⟨⟨y.val.1, by
    rw [twoSidedSet_eq_localSubsemigroup_left h]
    exact y.val.2⟩⟩
  left_inv _ := Semigroup.TwoSidedVariant.ext_coe rfl
  right_inv _ := Semigroup.Variant.ext (Subtype.ext rfl)
  map_mul' _ _ := Semigroup.Variant.ext (Subtype.ext rfl)

@[simp, grind =]
theorem coe_val_twoSidedVariantRightMulEquivVariantLocal_apply (h : IsSemigroupInverse a b)
    (x : Semigroup.TwoSidedVariant S a b (a * a * b)) :
    ((twoSidedVariantRightMulEquivVariantLocal h x).val : S) = x.val.1 := rfl

@[simp, grind =]
theorem coe_val_twoSidedVariantRightMulEquivVariantLocal_symm_apply (h : IsSemigroupInverse a b)
    (y : Semigroup.Variant (Semigroup.localSubsemigroup S (a * b))
      ⟨a * a * b, mul_self_mul_mem_localSubsemigroup_left h⟩) :
    (((twoSidedVariantRightMulEquivVariantLocal h).symm y).val.1 : S) = y.val.1 := rfl

/-- Canonical semigroup isomorphism $(b S a, \star_{b a^2}) \simeq_* ((b a) S (b a))^{b a^2}$
induced by $b S a = (b a) S (b a)$ for mutually inverse elements $a, b \in S$. -/
@[expose] def twoSidedVariantLeftMulEquivVariantLocal (h : IsSemigroupInverse a b) :
    Semigroup.TwoSidedVariant S b a (b * a * a) ≃*
      Semigroup.Variant (Semigroup.localSubsemigroup S (b * a))
        ⟨b * a * a, mul_mul_self_mem_localSubsemigroup_right h⟩ where
  toFun x := ⟨⟨x.val.1, by
    rw [← SetLike.mem_coe, ← twoSidedSet_eq_localSubsemigroup_right h]
    exact x.val.2⟩⟩
  invFun y := ⟨⟨y.val.1, by
    rw [twoSidedSet_eq_localSubsemigroup_right h]
    exact y.val.2⟩⟩
  left_inv _ := Semigroup.TwoSidedVariant.ext_coe rfl
  right_inv _ := Semigroup.Variant.ext (Subtype.ext rfl)
  map_mul' _ _ := Semigroup.Variant.ext (Subtype.ext rfl)

@[simp, grind =]
theorem coe_val_twoSidedVariantLeftMulEquivVariantLocal_apply (h : IsSemigroupInverse a b)
    (x : Semigroup.TwoSidedVariant S b a (b * a * a)) :
    ((twoSidedVariantLeftMulEquivVariantLocal h x).val : S) = x.val.1 := rfl

@[simp, grind =]
theorem coe_val_twoSidedVariantLeftMulEquivVariantLocal_symm_apply (h : IsSemigroupInverse a b)
    (y : Semigroup.Variant (Semigroup.localSubsemigroup S (b * a))
      ⟨b * a * a, mul_mul_self_mem_localSubsemigroup_right h⟩) :
    (((twoSidedVariantLeftMulEquivVariantLocal h).symm y).val.1 : S) = y.val.1 := rfl

/-- Right absorption $z b a = z$ for $z \in a S a$ when $a, b \in S$ are mutually inverse. -/
theorem mul_right_left_of_mem_localSubsemigroup (h : IsSemigroupInverse a b)
    {z : S} (hz : z ∈ Semigroup.localSubsemigroup S a) : z * b * a = z := by
  obtain ⟨u, rfl⟩ := hz
  calc
    a * u * a * b * a = a * u * (a * b * a) := by simp only [mul_assoc]
    _ = a * u * a := by rw [h.1]

/-- Left absorption $a b z = z$ for $z \in a S a$ when $a, b \in S$ are mutually inverse. -/
theorem mul_left_right_of_mem_localSubsemigroup (h : IsSemigroupInverse a b)
    {z : S} (hz : z ∈ Semigroup.localSubsemigroup S a) : a * b * z = z := by
  obtain ⟨u, rfl⟩ := hz
  calc
    a * b * (a * u * a) = (a * b * a) * u * a := by simp only [mul_assoc]
    _ = a * u * a := by rw [h.1]

/-- East's right reciprocity isomorphism $(a S a, \cdot) \simeq_* (a S b, \star_{a^2 b})$ sending
$z \mapsto z b$ with inverse $w \mapsto w a$. -/
@[expose] def localMulEquivTwoSidedRight (h : IsSemigroupInverse a b) :
    Semigroup.localSubsemigroup S a ≃* Semigroup.TwoSidedVariant S a b (a * a * b) where
  toFun z := ⟨⟨z.1 * b, by
    obtain ⟨u, hu⟩ := z.2
    exact ⟨u * a, by rw [← hu]; simp only [mul_assoc]⟩⟩⟩
  invFun w := ⟨w.val.1 * a, by
    obtain ⟨v, hv⟩ := w.val.2
    exact ⟨v * b, by rw [← hv]; simp only [mul_assoc]⟩⟩
  left_inv z := Subtype.ext (mul_right_left_of_mem_localSubsemigroup h z.2)
  right_inv w := Semigroup.TwoSidedVariant.ext_coe <| by
    obtain ⟨v, hv⟩ := w.val.2
    calc
      w.val.1 * a * b = a * v * (b * a * b) := by rw [← hv]; simp only [mul_assoc]
      _ = w.val.1 := by rw [h.2, hv]
  map_mul' z₁ z₂ := Semigroup.TwoSidedVariant.ext_coe <| by
    calc
      (z₁.1 * z₂.1) * b
          = (z₁.1 * b * a) * (a * b * z₂.1) * b := by
            rw [mul_right_left_of_mem_localSubsemigroup h z₁.2,
              mul_left_right_of_mem_localSubsemigroup h z₂.2]
      _ = (z₁.1 * b) * (a * a * b) * (z₂.1 * b) := by simp only [mul_assoc]

@[simp, grind =]
theorem coe_val_localMulEquivTwoSidedRight_apply (h : IsSemigroupInverse a b)
    (z : Semigroup.localSubsemigroup S a) :
    (((localMulEquivTwoSidedRight h z).val : Semigroup.twoSidedSet S a b) : S) = z.1 * b := rfl

@[simp, grind =]
theorem coe_localMulEquivTwoSidedRight_symm_apply (h : IsSemigroupInverse a b)
    (w : Semigroup.TwoSidedVariant S a b (a * a * b)) :
    ((localMulEquivTwoSidedRight h).symm w : S) = w.val.1 * a := rfl

/-- East's left reciprocity isomorphism $(a S a, \cdot) \simeq_* (b S a, \star_{b a^2})$ sending
$z \mapsto b z$ with inverse $w \mapsto a w$. -/
@[expose] def localMulEquivTwoSidedLeft (h : IsSemigroupInverse a b) :
    Semigroup.localSubsemigroup S a ≃* Semigroup.TwoSidedVariant S b a (b * a * a) where
  toFun z := ⟨⟨b * z.1, by
    obtain ⟨u, hu⟩ := z.2
    exact ⟨a * u, by rw [← hu]; simp only [mul_assoc]⟩⟩⟩
  invFun w := ⟨a * w.val.1, by
    obtain ⟨v, hv⟩ := w.val.2
    exact ⟨b * v, by rw [← hv]; simp only [mul_assoc]⟩⟩
  left_inv z := Subtype.ext (by
    simpa only [mul_assoc] using mul_left_right_of_mem_localSubsemigroup h z.2)
  right_inv w := Semigroup.TwoSidedVariant.ext_coe <| by
    obtain ⟨v, hv⟩ := w.val.2
    calc
      b * (a * w.val.1) = (b * a * b) * v * a := by rw [← hv]; simp only [mul_assoc]
      _ = w.val.1 := by rw [h.2, hv]
  map_mul' z₁ z₂ := Semigroup.TwoSidedVariant.ext_coe <| by
    calc
      b * (z₁.1 * z₂.1)
          = b * (z₁.1 * b * a) * (a * b * z₂.1) := by
            rw [mul_right_left_of_mem_localSubsemigroup h z₁.2,
              mul_left_right_of_mem_localSubsemigroup h z₂.2, mul_assoc]
      _ = (b * z₁.1) * (b * a * a) * (b * z₂.1) := by simp only [mul_assoc]

@[simp, grind =]
theorem coe_val_localMulEquivTwoSidedLeft_apply (h : IsSemigroupInverse a b)
    (z : Semigroup.localSubsemigroup S a) :
    (((localMulEquivTwoSidedLeft h z).val : Semigroup.twoSidedSet S b a) : S) = b * z.1 := rfl

@[simp, grind =]
theorem coe_localMulEquivTwoSidedLeft_symm_apply (h : IsSemigroupInverse a b)
    (w : Semigroup.TwoSidedVariant S b a (b * a * a)) :
    ((localMulEquivTwoSidedLeft h).symm w : S) = a * w.val.1 := rfl

/-- Semigroup isomorphism $(a S b, \star_{a^2 b}) \simeq_* (b S a, \star_{b a^2})$ sending
$w \mapsto b w a$ with inverse $v \mapsto a v b$. -/
@[expose] def twoSidedRightMulEquivTwoSidedLeft (h : IsSemigroupInverse a b) :
    Semigroup.TwoSidedVariant S a b (a * a * b) ≃*
      Semigroup.TwoSidedVariant S b a (b * a * a) :=
  (localMulEquivTwoSidedRight h).symm.trans (localMulEquivTwoSidedLeft h)

@[simp, grind =]
theorem coe_val_twoSidedRightMulEquivTwoSidedLeft_apply (h : IsSemigroupInverse a b)
    (w : Semigroup.TwoSidedVariant S a b (a * a * b)) :
    (((twoSidedRightMulEquivTwoSidedLeft h w).val : Semigroup.twoSidedSet S b a) : S) =
      b * (w.val.1 * a) := rfl

@[simp, grind =]
theorem coe_val_twoSidedRightMulEquivTwoSidedLeft_symm_apply (h : IsSemigroupInverse a b)
    (v : Semigroup.TwoSidedVariant S b a (b * a * a)) :
    (((twoSidedRightMulEquivTwoSidedLeft h).symm v).val.1 : S) = (a * v.val.1) * b := rfl

/-- East's composite right reciprocity isomorphism $(a S a, \cdot) \simeq_* ((a b) S (a b))^{a^2 b}$
sending $z \mapsto z b$ with inverse $y \mapsto y a$. -/
@[expose] def localMulEquivVariantRight (h : IsSemigroupInverse a b) :
    Semigroup.localSubsemigroup S a ≃*
      Semigroup.Variant (Semigroup.localSubsemigroup S (a * b))
        ⟨a * a * b, mul_self_mul_mem_localSubsemigroup_left h⟩ :=
  (localMulEquivTwoSidedRight h).trans (twoSidedVariantRightMulEquivVariantLocal h)

@[simp, grind =]
theorem coe_val_localMulEquivVariantRight_apply (h : IsSemigroupInverse a b)
    (z : Semigroup.localSubsemigroup S a) :
    ((localMulEquivVariantRight h z).val : S) = z.1 * b := rfl

@[simp, grind =]
theorem coe_localMulEquivVariantRight_symm_apply (h : IsSemigroupInverse a b)
    (y : Semigroup.Variant (Semigroup.localSubsemigroup S (a * b))
      ⟨a * a * b, mul_self_mul_mem_localSubsemigroup_left h⟩) :
    ((localMulEquivVariantRight h).symm y : S) = y.val.1 * a := rfl

/-- East's composite left reciprocity isomorphism $(a S a, \cdot) \simeq_* ((b a) S (b a))^{b a^2}$
sending $z \mapsto b z$ with inverse $y \mapsto a y$. -/
@[expose] def localMulEquivVariantLeft (h : IsSemigroupInverse a b) :
    Semigroup.localSubsemigroup S a ≃*
      Semigroup.Variant (Semigroup.localSubsemigroup S (b * a))
        ⟨b * a * a, mul_mul_self_mem_localSubsemigroup_right h⟩ :=
  (localMulEquivTwoSidedLeft h).trans (twoSidedVariantLeftMulEquivVariantLocal h)

@[simp, grind =]
theorem coe_val_localMulEquivVariantLeft_apply (h : IsSemigroupInverse a b)
    (z : Semigroup.localSubsemigroup S a) :
    ((localMulEquivVariantLeft h z).val : S) = b * z.1 := rfl

@[simp, grind =]
theorem coe_localMulEquivVariantLeft_symm_apply (h : IsSemigroupInverse a b)
    (y : Semigroup.Variant (Semigroup.localSubsemigroup S (b * a))
      ⟨b * a * a, mul_mul_self_mem_localSubsemigroup_right h⟩) :
    ((localMulEquivVariantLeft h).symm y : S) = a * y.val.1 := rfl

end EastReciprocity

end IsSemigroupInverse

namespace Semigroup

section SharpnessWitnesses

/-- Sharpness of `IsUnit.nonempty_variant_mulEquiv`: on `Function.End Bool`, the sandwich variant at
the non-unit constant map `fun _ ↦ false` has no left identity for `id` and is therefore not
isomorphic as a semigroup to `Function.End Bool`. -/
theorem not_nonempty_variant_end_bool_const_false_mulEquiv :
    ¬ Nonempty (Variant (Function.End Bool) (fun _ ↦ false) ≃* Function.End Bool) := by
  rintro ⟨φ⟩
  let e : Variant (Function.End Bool) (fun _ ↦ false) := φ.symm 1
  let x : Variant (Function.End Bool) (fun _ ↦ false) := ⟨id⟩
  have hex : e * x = x := φ.injective (by simp [e])
  have htrue : (e * x).val true = true := congrFun (congrArg Variant.val hex) true
  have hfalse : (e * x).val false = false := congrFun (congrArg Variant.val hex) false
  have hconst : (e * x).val true = (e * x).val false := rfl
  nomatch (htrue.symm.trans (hconst.trans hfalse))

/-- Sharpness of mutual invertibility in `IsSemigroupInverse.twoSidedSet_eq_localSubsemigroup_left`:
on `Function.End (Option Bool)`, there exist regular elements $a, b$ whose products $a b$ and $b a$
are both idempotents, yet $a S b \ne (a b) S (a b)$. -/
theorem exists_regular_idempotent_mul_twoSidedSet_ne_localSubsemigroup :
    ∃ a b : Function.End (Option Bool),
      (∃ x, IsSemigroupInverse a x) ∧
      (∃ y, IsSemigroupInverse b y) ∧
      IsIdempotentElem (a * b) ∧
      IsIdempotentElem (b * a) ∧
      twoSidedSet (Function.End (Option Bool)) a b ≠
        (localSubsemigroup (Function.End (Option Bool)) (a * b) :
          Set (Function.End (Option Bool))) := by
  let a : Function.End (Option Bool) := fun
    | some true => some true
    | _ => none
  let b : Function.End (Option Bool) := fun
    | some false => some false
    | _ => none
  have ha_idem : a * a = a := by
    funext z; cases z with
    | none => rfl
    | some v => cases v <;> rfl
  have hb_idem : b * b = b := by
    funext z; cases z with
    | none => rfl
    | some v => cases v <;> rfl
  have hab : a * b = (fun _ ↦ none) := by
    funext z; cases z with
    | none => rfl
    | some v => cases v <;> rfl
  have hba : b * a = (fun _ ↦ none) := by
    funext z; cases z with
    | none => rfl
    | some v => cases v <;> rfl
  refine ⟨a, b,
    ⟨a, isSemigroupInverse_iff.mpr ⟨by rw [ha_idem, ha_idem], by rw [ha_idem, ha_idem]⟩⟩,
    ⟨b, isSemigroupInverse_iff.mpr ⟨by rw [hb_idem, hb_idem], by rw [hb_idem, hb_idem]⟩⟩,
    ?_, ?_, ?_⟩
  · change (a * b) * (a * b) = a * b
    rw [hab]; rfl
  · change (b * a) * (b * a) = b * a
    rw [hba]; rfl
  · intro heq
    let τ : Function.End (Option Bool) := fun
      | some v => some (!v)
      | none => none
    have hmem : a * τ * b ∈ twoSidedSet (Function.End (Option Bool)) a b := ⟨τ, rfl⟩
    rw [heq] at hmem
    obtain ⟨v, hv⟩ := mem_localSubsemigroup_iff.mp hmem
    rw [hab] at hv
    have heval : (none : Option Bool) = some true := congrFun hv (some false)
    nomatch heval

end SharpnessWitnesses

end Semigroup

end PaperLib
