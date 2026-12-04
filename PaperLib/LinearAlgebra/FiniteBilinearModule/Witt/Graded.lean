module

public import PaperLib.LinearAlgebra.FiniteBilinearModule.Witt.Group
public import TauCeti.Algebra.AddCircle

import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Graded premetric groups, $s$-twisted products, condensation, and Witt equivalence

For abelian grading and value groups `A` and `C` with a syllepsis exponent `σ : A →+ A →+ C`,
we formalize finite `A`-graded `C`-valued premetric groups `GradedPremetricGroup A C`, the
`s`-twist cross term `twistCross σ x y = σ x y + 2 • σ y x`, the `s`-twisted product
`twistedProd σ X Y`, and the `s`-opposite `sOpposite σ X` with `c = 3` shift
`3 • σ (X.grade x) (X.grade x)`.

We define graded Lagrangians (`L ≤ X.gradeZero ∧ X.IsIsotropic L ∧ X.orthogonalComplement L = L`)
and `GradedWittEquiv σ X Y`, characterize anti-diagonal Lagrangians by `IsSNondegenerate σ X`,
prove unconditional symmetry (`gradedWittEquiv_symm`, `gradedWittEquiv_comm`), record the `ℤ/2ℤ`
specialization (`IsZ2Syllepsis`), establish exact and cardinality forms of the Condensation Lemma
for `condense X L hL₀ hL`, bridge ungraded `TauCeti.FiniteQuadraticModule` forms and `WittGroup`
via `ZMod.toRatAddCircle`, and exhibit concrete separation witnesses.
-/

public section

universe u v w t w'

namespace GradedWitt

/-! ## Syllepsis exponents and graded premetric groups -/

section Syllepsis

/-- A syllepsis exponent pairing on an abelian grading group `A` with values in an abelian group
`C`, represented as a biadditive map `A →+ A →+ C`. -/
abbrev SyllepsisExponent (A : Type v) (C : Type w) [AddCommGroup A] [AddCommGroup C] :
    Type (max v w) :=
  A →+ A →+ C

variable {A : Type v} {C : Type w} [AddCommGroup A] [AddCommGroup C]

/-- The `s`-twist cross term `τ(x, y) = σ(x, y) + 2 • σ(y, x)` attached to `σ`. -/
def twistCross (σ : SyllepsisExponent A C) (x y : A) : C := σ x y + 2 • σ y x

theorem twistCross_def (σ : SyllepsisExponent A C) (x y : A) :
    twistCross σ x y = σ x y + 2 • σ y x := by rfl

@[simp] theorem twistCross_zero (x y : A) :
    twistCross (0 : SyllepsisExponent A C) x y = 0 := by simp [twistCross_def]

@[simp] theorem twistCross_zero_left (σ : SyllepsisExponent A C) (y : A) :
    twistCross σ 0 y = 0 := by simp [twistCross_def]

@[simp] theorem twistCross_zero_right (σ : SyllepsisExponent A C) (x : A) :
    twistCross σ x 0 = 0 := by simp [twistCross_def]

@[simp] theorem twistCross_neg_left (σ : SyllepsisExponent A C) (x y : A) :
    twistCross σ (-x) y = -twistCross σ x y := by
  simp only [twistCross_def, map_neg, AddMonoidHom.neg_apply, smul_neg, neg_add]

@[simp] theorem twistCross_neg_right (σ : SyllepsisExponent A C) (x y : A) :
    twistCross σ x (-y) = -twistCross σ x y := by
  simp only [twistCross_def, map_neg, AddMonoidHom.neg_apply, smul_neg, neg_add]

@[simp] theorem twistCross_add_left (σ : SyllepsisExponent A C) (x₁ x₂ y : A) :
    twistCross σ (x₁ + x₂) y = twistCross σ x₁ y + twistCross σ x₂ y := by
  simp only [twistCross_def, map_add, AddMonoidHom.add_apply, smul_add]; abel

@[simp] theorem twistCross_add_right (σ : SyllepsisExponent A C) (x y₁ y₂ : A) :
    twistCross σ x (y₁ + y₂) = twistCross σ x y₁ + twistCross σ x y₂ := by
  simp only [twistCross_def, map_add, AddMonoidHom.add_apply, smul_add]; abel

theorem twistCross_self (σ : SyllepsisExponent A C) (x : A) :
    twistCross σ x x = 3 • σ x x := by
  rw [twistCross_def, show (3 : ℕ) = 1 + 2 from rfl, add_nsmul, one_nsmul]

theorem twistCross_add_swap (σ : SyllepsisExponent A C) (x y : A) :
    twistCross σ x y + twistCross σ y x = 3 • (σ x y + σ y x) := by
  rw [twistCross_def, twistCross_def, smul_add, show (3 : ℕ) = 1 + 2 from rfl, add_nsmul,
    one_nsmul]; abel

end Syllepsis

/-- A finite `A`-graded premetric group with `C`-valued quadratic map. -/
structure GradedPremetricGroup (A : Type v) (C : Type w)
    [AddCommGroup A] [AddCommGroup C] where
  /-- The underlying finite abelian group. -/
  carrier : Type u
  [instAddCommGroup : AddCommGroup carrier]
  [instFinite : Finite carrier]
  /-- The grading homomorphism into `A`. -/
  grade : carrier →+ A
  /-- The `C`-valued quadratic map. -/
  quadratic : QuadraticMap ℤ carrier C

attribute [instance] GradedPremetricGroup.instAddCommGroup GradedPremetricGroup.instFinite

namespace GradedPremetricGroup

/-- Coercion from a graded premetric group to its underlying carrier type. -/
instance {A : Type v} {C : Type w} [AddCommGroup A] [AddCommGroup C] :
    CoeSort (GradedPremetricGroup.{u, v, w} A C) (Type u) :=
  ⟨GradedPremetricGroup.carrier⟩

section Basic

variable {A : Type v} {C : Type w} [AddCommGroup A] [AddCommGroup C]

/-- The polar symmetric `ℤ`-bilinear pairing associated to `X.quadratic`. -/
def pairing (X : GradedPremetricGroup.{u, v, w} A C) : LinearMap.BilinMap ℤ X C :=
  X.quadratic.polarBilin

theorem pairing_def (X : GradedPremetricGroup.{u, v, w} A C) :
    X.pairing = X.quadratic.polarBilin := by rfl
theorem pairing_apply (X : GradedPremetricGroup.{u, v, w} A C) (x y : X) :
    X.pairing x y = QuadraticMap.polar X.quadratic x y := by rfl
@[simp] theorem polar_eq_pairing (X : GradedPremetricGroup.{u, v, w} A C) (x y : X) :
    QuadraticMap.polar X.quadratic x y = X.pairing x y := by rfl
theorem pairing_comm (X : GradedPremetricGroup.{u, v, w} A C) (x y : X) :
    X.pairing x y = X.pairing y x := QuadraticMap.polar_comm X.quadratic x y
theorem pairing_self (X : GradedPremetricGroup.{u, v, w} A C) (x : X) :
    X.pairing x x = 2 • X.quadratic x := QuadraticMap.polar_self X.quadratic x

/-- The degree-zero subgroup `ker X.grade ≤ X`. -/
def gradeZero (X : GradedPremetricGroup.{u, v, w} A C) : AddSubgroup X := X.grade.ker
theorem gradeZero_def (X : GradedPremetricGroup.{u, v, w} A C) :
    X.gradeZero = X.grade.ker := by rfl
@[simp, grind =] theorem mem_gradeZero_iff (X : GradedPremetricGroup.{u, v, w} A C) (x : X) :
    x ∈ X.gradeZero ↔ X.grade x = 0 := Iff.rfl

/-- The bilinear orthogonal complement of `L ≤ X` with respect to `X.pairing`. -/
def orthogonalComplement (X : GradedPremetricGroup.{u, v, w} A C) (L : AddSubgroup X) :
    AddSubgroup X where
  carrier := {x : X | ∀ y ∈ L, X.pairing x y = 0}
  zero_mem' y _ := by rw [LinearMap.map_zero, LinearMap.zero_apply]
  add_mem' hx₁ hx₂ y hy := by
    rw [LinearMap.map_add, LinearMap.add_apply, hx₁ y hy, hx₂ y hy, add_zero]
  neg_mem' hx y hy := by rw [LinearMap.map_neg, LinearMap.neg_apply, hx y hy, neg_zero]
theorem orthogonalComplement_def (X : GradedPremetricGroup.{u, v, w} A C) (L : AddSubgroup X) :
    (X.orthogonalComplement L : Set X) = {x : X | ∀ y ∈ L, X.pairing x y = 0} := by rfl
@[simp, grind =] theorem mem_orthogonalComplement_iff (X : GradedPremetricGroup.{u, v, w} A C)
    (L : AddSubgroup X) (x : X) :
    x ∈ X.orthogonalComplement L ↔ ∀ y ∈ L, X.pairing x y = 0 := Iff.rfl
theorem orthogonalComplement_anti (X : GradedPremetricGroup.{u, v, w} A C)
    {L₁ L₂ : AddSubgroup X} (h : L₁ ≤ L₂) :
    X.orthogonalComplement L₂ ≤ X.orthogonalComplement L₁ := fun _ hx y hy ↦ hx y (h hy)
@[simp] theorem orthogonalComplement_bot (X : GradedPremetricGroup.{u, v, w} A C) :
    X.orthogonalComplement ⊥ = ⊤ := by ext x; simp
theorem le_orthogonalComplement_orthogonalComplement
    (X : GradedPremetricGroup.{u, v, w} A C) (L : AddSubgroup X) :
    L ≤ X.orthogonalComplement (X.orthogonalComplement L) :=
  fun x hx y hy ↦ (X.pairing_comm x y).trans (hy x hx)

/-- A subgroup `L ≤ X` is quadratically isotropic when `X.quadratic` vanishes on `L`. -/
def IsIsotropic (X : GradedPremetricGroup.{u, v, w} A C) (L : AddSubgroup X) : Prop :=
  ∀ x ∈ L, X.quadratic x = 0
theorem isIsotropic_def (X : GradedPremetricGroup.{u, v, w} A C) (L : AddSubgroup X) :
    X.IsIsotropic L ↔ ∀ x ∈ L, X.quadratic x = 0 := Iff.rfl
theorem IsIsotropic.mono {X : GradedPremetricGroup.{u, v, w} A C} {L₁ L₂ : AddSubgroup X}
    (hL₂ : X.IsIsotropic L₂) (h : L₁ ≤ L₂) : X.IsIsotropic L₁ := fun x hx ↦ hL₂ x (h hx)
@[simp] theorem isIsotropic_bot (X : GradedPremetricGroup.{u, v, w} A C) :
    X.IsIsotropic ⊥ := by simp [isIsotropic_def]
theorem IsIsotropic.pairing_eq_zero {X : GradedPremetricGroup.{u, v, w} A C}
    {L : AddSubgroup X} (hL : X.IsIsotropic L) {x y : X} (hx : x ∈ L) (hy : y ∈ L) :
    X.pairing x y = 0 := by
  rw [← polar_eq_pairing, QuadraticMap.polar, hL (x + y) (L.add_mem hx hy),
    hL x hx, hL y hy, sub_zero, sub_zero]
theorem IsIsotropic.le_orthogonalComplement {X : GradedPremetricGroup.{u, v, w} A C}
    {L : AddSubgroup X} (hL : X.IsIsotropic L) : L ≤ X.orthogonalComplement L :=
  fun _ hx _ hy ↦ hL.pairing_eq_zero hx hy

/-- A subgroup `L ≤ X` is a graded Lagrangian when `L ≤ X.gradeZero`, `X.IsIsotropic L`, and
`X.orthogonalComplement L = L`. -/
def IsLagrangian (X : GradedPremetricGroup.{u, v, w} A C) (L : AddSubgroup X) : Prop :=
  L ≤ X.gradeZero ∧ X.IsIsotropic L ∧ X.orthogonalComplement L = L
theorem isLagrangian_def (X : GradedPremetricGroup.{u, v, w} A C) (L : AddSubgroup X) :
    X.IsLagrangian L ↔ L ≤ X.gradeZero ∧ X.IsIsotropic L ∧ X.orthogonalComplement L = L := Iff.rfl
theorem IsLagrangian.le_gradeZero {X : GradedPremetricGroup.{u, v, w} A C}
    {L : AddSubgroup X} (hL : X.IsLagrangian L) : L ≤ X.gradeZero := hL.1
theorem IsLagrangian.isIsotropic {X : GradedPremetricGroup.{u, v, w} A C}
    {L : AddSubgroup X} (hL : X.IsLagrangian L) : X.IsIsotropic L := hL.2.1
theorem IsLagrangian.orthogonalComplement_eq {X : GradedPremetricGroup.{u, v, w} A C}
    {L : AddSubgroup X} (hL : X.IsLagrangian L) : X.orthogonalComplement L = L := hL.2.2
theorem isLagrangian_iff_of_le_gradeZero_of_isIsotropic
    {X : GradedPremetricGroup.{u, v, w} A C} {L : AddSubgroup X}
    (hL₀ : L ≤ X.gradeZero) (hL : X.IsIsotropic L) :
    X.IsLagrangian L ↔ X.orthogonalComplement L ≤ L :=
  ⟨fun h ↦ h.2.2.le, fun h ↦ ⟨hL₀, hL, le_antisymm h hL.le_orthogonalComplement⟩⟩
theorem IsIsotropic.isLagrangian_of_card_sq_eq
    {X : GradedPremetricGroup.{u, v, w} A C} {L : AddSubgroup X}
    (hL₀ : L ≤ X.gradeZero) (hL : X.IsIsotropic L)
    (hcardL : Nat.card (X.orthogonalComplement L) * Nat.card L = Nat.card X)
    (hsq : Nat.card L ^ 2 = Nat.card X) : X.IsLagrangian L := by
  refine ⟨hL₀, hL, (AddSubgroup.eq_of_le_of_card_ge hL.le_orthogonalComplement ?_).symm⟩
  have heq : Nat.card (X.orthogonalComplement L) * Nat.card L = Nat.card L * Nat.card L := by
    rw [hcardL, ← pow_two, hsq]
  exact (Nat.mul_right_cancel Nat.card_pos heq).le

/-- A graded premetric group is metabolic if it admits a graded Lagrangian subgroup. -/
def IsMetabolic (X : GradedPremetricGroup.{u, v, w} A C) : Prop :=
  ∃ L : AddSubgroup X, X.IsLagrangian L
theorem isMetabolic_def (X : GradedPremetricGroup.{u, v, w} A C) :
    X.IsMetabolic ↔ ∃ L : AddSubgroup X, X.IsLagrangian L := Iff.rfl
theorem isMetabolic_of_subsingleton (X : GradedPremetricGroup.{u, v, w} A C) [Subsingleton X] :
    X.IsMetabolic := by
  refine ⟨⊥, bot_le, X.isIsotropic_bot, ?_⟩; ext x; simp [Subsingleton.elim x 0]

/-- A graded premetric group is metric when its polar pairing `X.pairing` has trivial radical. -/
def IsMetric (X : GradedPremetricGroup.{u, v, w} A C) : Prop :=
  ∀ x : X, (∀ y : X, X.pairing x y = 0) → x = 0
theorem isMetric_def (X : GradedPremetricGroup.{u, v, w} A C) :
    X.IsMetric ↔ ∀ x : X, (∀ y : X, X.pairing x y = 0) → x = 0 := Iff.rfl
theorem IsMetric.eq_zero_of_forall_pairing_eq_zero {X : GradedPremetricGroup.{u, v, w} A C}
    (hX : X.IsMetric) {x : X} (hx : ∀ y : X, X.pairing x y = 0) : x = 0 := hX x hx
theorem isMetric_of_subsingleton (X : GradedPremetricGroup.{u, v, w} A C) [Subsingleton X] :
    X.IsMetric := fun x _ ↦ Subsingleton.elim x 0

end Basic

/-- The canonical trivial graded premetric group on `PUnit`. -/
@[expose] def zero (A : Type v) (C : Type w) [AddCommGroup A] [AddCommGroup C] :
    GradedPremetricGroup.{0, v, w} A C where
  carrier := PUnit; grade := 0; quadratic := 0

section ZeroLemmas

variable {A : Type v} {C : Type w} [AddCommGroup A] [AddCommGroup C]

instance instSubsingletonZero : Subsingleton (zero A C) := inferInstanceAs (Subsingleton PUnit)
@[simp] theorem zero_grade (x : zero A C) : (zero A C).grade x = 0 := rfl
@[simp] theorem zero_quadratic (x : zero A C) : (zero A C).quadratic x = 0 := rfl
@[simp] theorem zero_pairing (x y : zero A C) : (zero A C).pairing x y = 0 := by
  simp [pairing_apply, QuadraticMap.polar]
@[simp] theorem gradeZero_zero : (zero A C).gradeZero = ⊤ := by ext x; simp
@[simp] theorem isMetabolic_zero : (zero A C).IsMetabolic := isMetabolic_of_subsingleton _
@[simp] theorem isMetric_zero : (zero A C).IsMetric := isMetric_of_subsingleton _

end ZeroLemmas

/-- Embed an ungraded finite abelian group equipped with a `C`-valued quadratic map as a
grade-zero `GradedPremetricGroup A C`. -/
@[expose] def ofUngraded (A : Type v) {C : Type w} [AddCommGroup A] [AddCommGroup C]
    {M : Type u} [AddCommGroup M] [Finite M]
    (q : QuadraticMap ℤ M C) : GradedPremetricGroup.{u, v, w} A C where
  carrier := M; grade := 0; quadratic := q

section OfUngradedLemmas

variable {A : Type v} {C : Type w} [AddCommGroup A] [AddCommGroup C]

@[simp] theorem ofUngraded_grade {M : Type u} [AddCommGroup M] [Finite M]
    (q : QuadraticMap ℤ M C) (x : M) : (ofUngraded A q).grade x = 0 := rfl
@[simp] theorem ofUngraded_quadratic {M : Type u} [AddCommGroup M] [Finite M]
    (q : QuadraticMap ℤ M C) (x : M) : (ofUngraded A q).quadratic x = q x := rfl
@[simp] theorem ofUngraded_pairing {M : Type u} [AddCommGroup M] [Finite M]
    (q : QuadraticMap ℤ M C) (x y : M) :
    (ofUngraded A q).pairing x y = QuadraticMap.polar q x y :=
  pairing_apply (ofUngraded A q) x y
@[simp] theorem gradeZero_ofUngraded {M : Type u} [AddCommGroup M] [Finite M]
    (q : QuadraticMap ℤ M C) : (ofUngraded A q).gradeZero = ⊤ := by
  ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ofUngraded_grade q x⟩
@[simp] theorem isIsotropic_ofUngraded_iff {M : Type u} [AddCommGroup M] [Finite M]
    (q : QuadraticMap ℤ M C) (L : AddSubgroup M) :
    (ofUngraded A q).IsIsotropic L ↔ ∀ x ∈ L, q x = 0 := Iff.rfl
@[simp] theorem isLagrangian_ofUngraded_iff {M : Type u} [AddCommGroup M] [Finite M]
    (q : QuadraticMap ℤ M C) (L : AddSubgroup M) :
    (ofUngraded A q).IsLagrangian L ↔
      (∀ x ∈ L, q x = 0) ∧ (ofUngraded A q).orthogonalComplement L = L :=
  ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun x _ ↦ ofUngraded_grade q x, h1, h2⟩⟩
end OfUngradedLemmas
end GradedPremetricGroup

/-- A graded premetric group `X` is `s`-nondegenerate with respect to `σ` if the only element
`u : X` satisfying `X.pairing u k = twistCross σ (X.grade u) (X.grade k)` for all `k : X` is
`u = 0`. -/
@[expose] def IsSNondegenerate {A : Type v} {C : Type w} [AddCommGroup A] [AddCommGroup C]
    (σ : SyllepsisExponent A C) (X : GradedPremetricGroup.{u, v, w} A C) : Prop :=
  ∀ u : X, (∀ k : X, X.pairing u k = twistCross σ (X.grade u) (X.grade k)) → u = 0

section IsSNondegenerate

variable {A : Type v} {C : Type w} [AddCommGroup A] [AddCommGroup C]

theorem isSNondegenerate_def (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) :
    IsSNondegenerate σ X ↔
      ∀ u : X, (∀ k : X, X.pairing u k = twistCross σ (X.grade u) (X.grade k)) → u = 0 := Iff.rfl
theorem isSNondegenerate_of_subsingleton (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) [Subsingleton X] : IsSNondegenerate σ X :=
  fun u _ ↦ Subsingleton.elim u 0
@[simp] theorem isSNondegenerate_zero (σ : SyllepsisExponent A C) :
    IsSNondegenerate σ (GradedPremetricGroup.zero A C) := isSNondegenerate_of_subsingleton σ _
@[simp] theorem isSNondegenerate_zero_syllepsis_iff (X : GradedPremetricGroup.{u, v, w} A C) :
    IsSNondegenerate (0 : SyllepsisExponent A C) X ↔ X.IsMetric := by
  simp [isSNondegenerate_def, GradedPremetricGroup.isMetric_def]
@[simp] theorem isSNondegenerate_ofUngraded_iff (σ : SyllepsisExponent A C)
    {M : Type u} [AddCommGroup M] [Finite M] (q : QuadraticMap ℤ M C) :
    IsSNondegenerate σ (GradedPremetricGroup.ofUngraded A q) ↔
      (GradedPremetricGroup.ofUngraded A q).IsMetric := by
  change (∀ (u : M), (∀ (k : M), (GradedPremetricGroup.ofUngraded A q).pairing u k =
      twistCross σ ((GradedPremetricGroup.ofUngraded A q).grade u)
        ((GradedPremetricGroup.ofUngraded A q).grade k)) → u = 0) ↔
    (∀ (x : M), (∀ (y : M), (GradedPremetricGroup.ofUngraded A q).pairing x y = 0) → x = 0)
  simp [GradedPremetricGroup.ofUngraded_grade]

end IsSNondegenerate

/-! ## $s$-twisted product, $s$-opposite, and graded Witt equivalence -/

section TwistedProdAndOpposite

variable {A : Type v} {C : Type w} [AddCommGroup A] [AddCommGroup C]

/-- The `s`-twisted product `X ⊗ Y` of two graded premetric groups with quadratic map
`Q(g, h) = X.quadratic g + Y.quadratic h + twistCross σ (X.grade g) (Y.grade h)`. -/
@[expose] def twistedProd (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (Y : GradedPremetricGroup.{t, v, w} A C) :
    GradedPremetricGroup.{max u t, v, w} A C where
  carrier := X × Y
  grade := X.grade.comp (AddMonoidHom.fst X Y) + Y.grade.comp (AddMonoidHom.snd X Y)
  quadratic := X.quadratic.prod Y.quadratic + LinearMap.BilinMap.toQuadraticMap (LinearMap.mk₂ ℤ
    (fun (p q : X × Y) ↦ twistCross σ (X.grade p.1) (Y.grade q.2))
    (fun _ _ _ ↦ by simp [map_add])
    (fun _ _ _ ↦ by simp [twistCross_def, map_zsmul, smul_add, smul_comm (2 : ℕ)])
    (fun _ _ _ ↦ by simp [map_add])
    (fun _ _ _ ↦ by simp [twistCross_def, map_zsmul, smul_add, smul_comm (2 : ℕ)]))

@[simp] theorem twistedProd_grade (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (Y : GradedPremetricGroup.{t, v, w} A C)
    (p : X × Y) : (twistedProd σ X Y).grade p = X.grade p.1 + Y.grade p.2 := rfl
@[simp] theorem twistedProd_quadratic (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (Y : GradedPremetricGroup.{t, v, w} A C)
    (p : X × Y) :
    (twistedProd σ X Y).quadratic p =
      X.quadratic p.1 + Y.quadratic p.2 + twistCross σ (X.grade p.1) (Y.grade p.2) := rfl
@[simp] theorem twistedProd_pairing (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (Y : GradedPremetricGroup.{t, v, w} A C)
    (p q : X × Y) :
    (twistedProd σ X Y).pairing p q =
      X.pairing p.1 q.1 + Y.pairing p.2 q.2 +
        twistCross σ (X.grade p.1) (Y.grade q.2) +
        twistCross σ (X.grade q.1) (Y.grade p.2) := by
  change (X.quadratic (p.1 + q.1) + Y.quadratic (p.2 + q.2) +
        twistCross σ (X.grade (p.1 + q.1)) (Y.grade (p.2 + q.2))) -
      (X.quadratic p.1 + Y.quadratic p.2 + twistCross σ (X.grade p.1) (Y.grade p.2)) -
      (X.quadratic q.1 + Y.quadratic q.2 + twistCross σ (X.grade q.1) (Y.grade q.2)) = _
  rw [← X.polar_eq_pairing, ← Y.polar_eq_pairing, QuadraticMap.polar, QuadraticMap.polar]
  simp only [map_add, twistCross_add_left, twistCross_add_right]; abel

/-- The `s`-opposite `X^{op}` of a graded premetric group, carrying the same carrier and grading
with quadratic form `-X.quadratic x + 3 • σ (X.grade x) (X.grade x)`. -/
@[expose] def sOpposite (σ : SyllepsisExponent A C) (X : GradedPremetricGroup.{u, v, w} A C) :
    GradedPremetricGroup.{u, v, w} A C where
  carrier := X.carrier
  grade := X.grade
  quadratic := -X.quadratic + (3 : ℕ) • LinearMap.BilinMap.toQuadraticMap (LinearMap.mk₂ ℤ
    (fun (x y : X) ↦ σ (X.grade x) (X.grade y))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
@[simp] theorem sOpposite_grade (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (x : X) : (sOpposite σ X).grade x = X.grade x := rfl
@[simp] theorem sOpposite_quadratic (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (x : X) :
    (sOpposite σ X).quadratic x = -X.quadratic x + 3 • σ (X.grade x) (X.grade x) := rfl
@[simp] theorem sOpposite_pairing (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (x y : X) :
    (sOpposite σ X).pairing x y =
      -X.pairing x y + 3 • (σ (X.grade x) (X.grade y) + σ (X.grade y) (X.grade x)) := by
  change (-X.quadratic (x + y) + 3 • σ (X.grade (x + y)) (X.grade (x + y))) -
      (-X.quadratic x + 3 • σ (X.grade x) (X.grade x)) -
      (-X.quadratic y + 3 • σ (X.grade y) (X.grade y)) = _
  rw [← X.polar_eq_pairing, QuadraticMap.polar]
  simp only [map_add, σ.map_add, AddMonoidHom.add_apply, smul_add]; abel
@[simp] theorem gradeZero_sOpposite (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) : (sOpposite σ X).gradeZero = X.gradeZero := by rfl

/-- A graded isometry between graded premetric groups is an additive equivalence preserving both
the grading and the quadratic map. -/
structure GradedIsometry (X : GradedPremetricGroup.{u, v, w} A C)
    (Y : GradedPremetricGroup.{t, v, w} A C) where
  /-- The underlying additive equivalence. -/
  toAddEquiv : X ≃+ Y
  /-- Preservation of grading. -/
  map_grade' : ∀ x : X, Y.grade (toAddEquiv x) = X.grade x
  /-- Preservation of the quadratic map. -/
  map_quadratic' : ∀ x : X, Y.quadratic (toAddEquiv x) = X.quadratic x

namespace GradedIsometry

variable {X : GradedPremetricGroup.{u, v, w} A C} {Y : GradedPremetricGroup.{t, v, w} A C}

theorem toAddEquiv_injective : Function.Injective (toAddEquiv : GradedIsometry X Y → X ≃+ Y)
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

instance : EquivLike (GradedIsometry X Y) X Y where
  coe e := e.toAddEquiv
  inv e := e.toAddEquiv.symm
  left_inv e := e.toAddEquiv.left_inv
  right_inv e := e.toAddEquiv.right_inv
  coe_injective' _ _ h _ := toAddEquiv_injective (DFunLike.coe_injective h)

instance : AddEquivClass (GradedIsometry X Y) X Y where
  map_add e := e.toAddEquiv.map_add'

@[simp] theorem coe_toAddEquiv (e : GradedIsometry X Y) : ⇑e.toAddEquiv = e := rfl
@[ext] theorem ext {e₁ e₂ : GradedIsometry X Y} (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
@[simp] theorem map_grade (e : GradedIsometry X Y) (x : X) : Y.grade (e x) = X.grade x :=
  e.map_grade' x
@[simp] theorem map_quadratic (e : GradedIsometry X Y) (x : X) :
    Y.quadratic (e x) = X.quadratic x := e.map_quadratic' x
@[simp] theorem map_pairing (e : GradedIsometry X Y) (x y : X) :
    Y.pairing (e x) (e y) = X.pairing x y := by
  rw [← Y.polar_eq_pairing, ← X.polar_eq_pairing, QuadraticMap.polar, QuadraticMap.polar,
    ← map_add e, e.map_quadratic, e.map_quadratic, e.map_quadratic]

/-- The identity graded isometry. -/
@[expose] def refl (X : GradedPremetricGroup.{u, v, w} A C) : GradedIsometry X X where
  toAddEquiv := AddEquiv.refl X; map_grade' _ := rfl; map_quadratic' _ := rfl
@[simp] theorem refl_apply (X : GradedPremetricGroup.{u, v, w} A C) (x : X) :
    refl X x = x := by rfl

/-- The inverse of a graded isometry. -/
@[expose] def symm (e : GradedIsometry X Y) : GradedIsometry Y X where
  toAddEquiv := e.toAddEquiv.symm
  map_grade' y := (e.map_grade (e.toAddEquiv.symm y)).symm.trans
    (congrArg Y.grade (e.toAddEquiv.apply_symm_apply y))
  map_quadratic' y := (e.map_quadratic (e.toAddEquiv.symm y)).symm.trans
    (congrArg Y.quadratic (e.toAddEquiv.apply_symm_apply y))
@[simp] theorem symm_toAddEquiv (e : GradedIsometry X Y) :
    e.symm.toAddEquiv = e.toAddEquiv.symm := by rfl
@[simp] theorem apply_symm_apply (e : GradedIsometry X Y) (y : Y) : e (e.symm y) = y :=
  e.toAddEquiv.apply_symm_apply y
@[simp] theorem symm_apply_apply (e : GradedIsometry X Y) (x : X) : e.symm (e x) = x :=
  e.toAddEquiv.symm_apply_apply x

/-- Composition of graded isometries. -/
@[expose] def trans {Z : GradedPremetricGroup A C} (e₁ : GradedIsometry X Y)
    (e₂ : GradedIsometry Y Z) : GradedIsometry X Z where
  toAddEquiv := e₁.toAddEquiv.trans e₂.toAddEquiv
  map_grade' x := (e₂.map_grade (e₁ x)).trans (e₁.map_grade x)
  map_quadratic' x := (e₂.map_quadratic (e₁ x)).trans (e₁.map_quadratic x)
@[simp] theorem trans_apply {Z : GradedPremetricGroup A C} (e₁ : GradedIsometry X Y)
    (e₂ : GradedIsometry Y Z) (x : X) : (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

@[simp] theorem map_gradeZero (e : GradedIsometry X Y) :
    X.gradeZero.map e.toAddEquiv = Y.gradeZero := by
  ext y; rw [AddSubgroup.mem_map, GradedPremetricGroup.mem_gradeZero_iff]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · subst hxy; exact (e.map_grade x).trans hx
  · rw [GradedPremetricGroup.mem_gradeZero_iff, ← e.map_grade (e.symm y), e.apply_symm_apply]
    exact hy

@[simp] theorem map_orthogonalComplement (e : GradedIsometry X Y) (L : AddSubgroup X) :
    (X.orthogonalComplement L).map e.toAddEquiv = Y.orthogonalComplement (L.map e.toAddEquiv) := by
  ext y; rw [AddSubgroup.mem_map, GradedPremetricGroup.mem_orthogonalComplement_iff]
  refine ⟨fun ⟨x, hx, hxy⟩ z hz ↦ ?_, fun hy ↦ ⟨e.symm y, fun w hw ↦ ?_, e.apply_symm_apply y⟩⟩
  · subst hxy; obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.mp hz
    exact (e.map_pairing x w).trans (hx w hw)
  · rw [← e.map_pairing (e.symm y) w, e.apply_symm_apply]
    exact hy (e w) (AddSubgroup.mem_map_of_mem _ hw)

@[simp] theorem isIsotropic_map_iff (e : GradedIsometry X Y) (L : AddSubgroup X) :
    Y.IsIsotropic (L.map e.toAddEquiv) ↔ X.IsIsotropic L := by
  simp only [GradedPremetricGroup.isIsotropic_def, AddSubgroup.mem_map]
  refine ⟨fun h x hx ↦ ?_, fun h y ⟨x, hx, hy⟩ ↦ ?_⟩
  · rw [← e.map_quadratic x]; exact h (e x) ⟨x, hx, rfl⟩
  · subst hy; exact (e.map_quadratic x).trans (h x hx)

@[simp] theorem isLagrangian_map_iff (e : GradedIsometry X Y) (L : AddSubgroup X) :
    Y.IsLagrangian (L.map e.toAddEquiv) ↔ X.IsLagrangian L := by
  rw [GradedPremetricGroup.isLagrangian_def, GradedPremetricGroup.isLagrangian_def,
    e.isIsotropic_map_iff, ← e.map_orthogonalComplement,
    (AddSubgroup.map_injective e.toAddEquiv.injective).eq_iff, ← e.map_gradeZero,
    AddSubgroup.map_le_map_iff_of_injective e.toAddEquiv.injective]

theorem isMetabolic_iff (e : GradedIsometry X Y) : X.IsMetabolic ↔ Y.IsMetabolic :=
  ⟨fun ⟨L, hL⟩ ↦ ⟨L.map e.toAddEquiv, (e.isLagrangian_map_iff L).mpr hL⟩,
    fun ⟨L, hL⟩ ↦ ⟨L.map e.symm.toAddEquiv, (e.symm.isLagrangian_map_iff L).mpr hL⟩⟩

theorem isMetric_iff (e : GradedIsometry X Y) : X.IsMetric ↔ Y.IsMetric := by
  simp only [GradedPremetricGroup.isMetric_def]
  refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
  · have h0 := h (e.symm y) fun x ↦ by
      rw [← e.map_pairing (e.symm y) x, e.apply_symm_apply]; exact hy (e x)
    rw [← e.apply_symm_apply y, h0, map_zero]
  · exact (map_eq_zero_iff e (EquivLike.injective e)).mp <| h (e x) fun y ↦ by
      rw [← e.apply_symm_apply y, e.map_pairing]; exact hx (e.symm y)

theorem isSNondegenerate_iff (σ : SyllepsisExponent A C) (e : GradedIsometry X Y) :
    IsSNondegenerate σ X ↔ IsSNondegenerate σ Y := by
  simp only [isSNondegenerate_def]
  refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
  · have h0 := h (e.symm y) fun x ↦ by
      rw [← e.map_pairing (e.symm y) x, e.apply_symm_apply, ← e.map_grade x,
        ← e.map_grade (e.symm y), e.apply_symm_apply]; exact hy (e x)
    rw [← e.apply_symm_apply y, h0, map_zero]
  · exact (map_eq_zero_iff e (EquivLike.injective e)).mp <| h (e x) fun y ↦ by
      rw [← e.apply_symm_apply y, e.map_pairing, e.map_grade, e.map_grade]; exact hx (e.symm y)

/-- Product of two graded isometries on `s`-twisted products. -/
@[expose] def twistedProd (σ : SyllepsisExponent A C) {X₁ X₂ Y₁ Y₂ : GradedPremetricGroup A C}
    (e₁ : GradedIsometry X₁ X₂) (e₂ : GradedIsometry Y₁ Y₂) :
    GradedIsometry (GradedWitt.twistedProd σ X₁ Y₁) (GradedWitt.twistedProd σ X₂ Y₂) where
  toAddEquiv := e₁.toAddEquiv.prodCongr e₂.toAddEquiv
  map_grade' := fun ⟨x, y⟩ ↦ by
    change X₂.grade (e₁ x) + Y₂.grade (e₂ y) = X₁.grade x + Y₁.grade y
    rw [e₁.map_grade, e₂.map_grade]
  map_quadratic' := fun ⟨x, y⟩ ↦ by
    change X₂.quadratic (e₁ x) + Y₂.quadratic (e₂ y) +
        twistCross σ (X₂.grade (e₁ x)) (Y₂.grade (e₂ y)) =
      X₁.quadratic x + Y₁.quadratic y + twistCross σ (X₁.grade x) (Y₁.grade y)
    rw [e₁.map_quadratic, e₂.map_quadratic, e₁.map_grade, e₂.map_grade]
@[simp] theorem twistedProd_apply (σ : SyllepsisExponent A C)
    {X₁ X₂ Y₁ Y₂ : GradedPremetricGroup A C} (e₁ : GradedIsometry X₁ X₂)
    (e₂ : GradedIsometry Y₁ Y₂) (p : X₁ × Y₁) :
    (e₁.twistedProd σ e₂) p = (e₁ p.1, e₂ p.2) := by rfl

/-- Graded isometry induced on `s`-opposites. -/
@[expose] def sOpposite (σ : SyllepsisExponent A C) (e : GradedIsometry X Y) :
    GradedIsometry (GradedWitt.sOpposite σ X) (GradedWitt.sOpposite σ Y) where
  toAddEquiv := e.toAddEquiv
  map_grade' x := e.map_grade x
  map_quadratic' x := by
    let x' : X := x
    change -Y.quadratic (e x') + 3 • σ (Y.grade (e x')) (Y.grade (e x')) =
      -X.quadratic x' + 3 • σ (X.grade x') (X.grade x')
    rw [e.map_quadratic, e.map_grade]
@[simp] theorem sOpposite_apply (σ : SyllepsisExponent A C)
    (e : GradedIsometry X Y) (x : X) : (e.sOpposite σ) x = e x := by rfl

end GradedIsometry

/-- Associativity graded isometry `(X ⊗ Y) ⊗ Z ≃ X ⊗ (Y ⊗ Z)` for `twistedProd`. -/
@[expose] def twistedProdAssoc (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (Y : GradedPremetricGroup.{t, v, w} A C)
    (Z : GradedPremetricGroup A C) :
    GradedIsometry (twistedProd σ (twistedProd σ X Y) Z)
      (twistedProd σ X (twistedProd σ Y Z)) where
  toAddEquiv := AddEquiv.prodAssoc
  map_grade' := fun ⟨⟨a, b⟩, c⟩ ↦ add_assoc (X.grade a) (Y.grade b) (Z.grade c) |>.symm
  map_quadratic' := fun ⟨⟨a, b⟩, c⟩ ↦ by
    change X.quadratic a + (Y.quadratic b + Z.quadratic c +
          twistCross σ (Y.grade b) (Z.grade c)) +
        twistCross σ (X.grade a) (Y.grade b + Z.grade c) =
      (X.quadratic a + Y.quadratic b + twistCross σ (X.grade a) (Y.grade b)) +
        Z.quadratic c + twistCross σ (X.grade a + Y.grade b) (Z.grade c)
    simp only [twistCross_add_left, twistCross_add_right]; abel
@[simp] theorem twistedProdAssoc_apply (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (Y : GradedPremetricGroup.{t, v, w} A C)
    (Z : GradedPremetricGroup A C) (p : (X × Y) × Z) :
    twistedProdAssoc σ X Y Z p = (p.1.1, (p.1.2, p.2)) := by rfl

/-- Commutativity graded isometry `X ⊗ Y ≃ Y ⊗ X` whenever `Y` is purely degree zero. -/
@[expose] def twistedProdCommOfGradeZero (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (Y : GradedPremetricGroup.{t, v, w} A C)
    (hY : Y.grade = 0) : GradedIsometry (twistedProd σ X Y) (twistedProd σ Y X) where
  toAddEquiv := AddEquiv.prodComm
  map_grade' := fun ⟨x, y⟩ ↦ by
    have hpy : Y.grade y = 0 := (DFunLike.congr_fun hY y).trans (AddMonoidHom.zero_apply y)
    change Y.grade y + X.grade x = X.grade x + Y.grade y
    rw [hpy, zero_add, add_zero]
  map_quadratic' := fun ⟨x, y⟩ ↦ by
    have hpy : Y.grade y = 0 := (DFunLike.congr_fun hY y).trans (AddMonoidHom.zero_apply y)
    change Y.quadratic y + X.quadratic x + twistCross σ (Y.grade y) (X.grade x) =
      X.quadratic x + Y.quadratic y + twistCross σ (X.grade x) (Y.grade y)
    rw [hpy, twistCross_zero_left, twistCross_zero_right, add_zero, add_zero, add_comm]
@[simp] theorem twistedProdCommOfGradeZero_apply (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (Y : GradedPremetricGroup.{t, v, w} A C)
    (hY : Y.grade = 0) (p : X × Y) :
    twistedProdCommOfGradeZero σ X Y hY p = (p.2, p.1) := by rfl

/-- Left unit elimination `X ⊗ Y ≃ Y` when `X` is a subsingleton. -/
@[expose] def gradedProdLeftSubsingleton (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (Y : GradedPremetricGroup.{t, v, w} A C)
    [Subsingleton X] : GradedIsometry (twistedProd σ X Y) Y where
  toAddEquiv :=
    { toFun := Prod.snd, invFun := fun y ↦ (0, y),
      left_inv := fun ⟨x, _⟩ ↦ Prod.ext (Subsingleton.elim 0 x) rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  map_grade' := fun ⟨x, y⟩ ↦ by
    change Y.grade y = X.grade x + Y.grade y; rw [Subsingleton.elim x 0, map_zero, zero_add]
  map_quadratic' := fun ⟨x, y⟩ ↦ by
    change Y.quadratic y = X.quadratic x + Y.quadratic y + twistCross σ (X.grade x) (Y.grade y)
    simp only [Subsingleton.elim x 0, map_zero, zero_add, twistCross_zero_left, add_zero]
@[simp] theorem gradedProdLeftSubsingleton_apply (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (Y : GradedPremetricGroup.{t, v, w} A C)
    [Subsingleton X] (p : X × Y) : gradedProdLeftSubsingleton σ X Y p = p.2 := by rfl

/-- Right unit elimination `X ⊗ Y ≃ X` when `Y` is a subsingleton. -/
@[expose] def gradedProdRightSubsingleton (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (Y : GradedPremetricGroup.{t, v, w} A C)
    [Subsingleton Y] : GradedIsometry (twistedProd σ X Y) X where
  toAddEquiv :=
    { toFun := Prod.fst, invFun := fun x ↦ (x, 0),
      left_inv := fun ⟨_, y⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 y),
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  map_grade' := fun ⟨x, y⟩ ↦ by
    change X.grade x = X.grade x + Y.grade y; rw [Subsingleton.elim y 0, map_zero, add_zero]
  map_quadratic' := fun ⟨x, y⟩ ↦ by
    change X.quadratic x = X.quadratic x + Y.quadratic y + twistCross σ (X.grade x) (Y.grade y)
    simp only [Subsingleton.elim y 0, map_zero, add_zero, twistCross_zero_right]
@[simp] theorem gradedProdRightSubsingleton_apply (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (Y : GradedPremetricGroup.{t, v, w} A C)
    [Subsingleton Y] (p : X × Y) : gradedProdRightSubsingleton σ X Y p = p.1 := by rfl

/-- Graded Witt equivalence: `X` and `Y` are `σ`-Witt equivalent if `X ⊗ Y^{op}` is
metabolic. -/
@[expose] def GradedWittEquiv (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (Y : GradedPremetricGroup.{t, v, w} A C) : Prop :=
  (twistedProd σ X (sOpposite σ Y)).IsMetabolic
theorem gradedWittEquiv_def (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (Y : GradedPremetricGroup.{t, v, w} A C) :
    GradedWittEquiv σ X Y ↔ (twistedProd σ X (sOpposite σ Y)).IsMetabolic := Iff.rfl
theorem gradedWittEquiv_iff_exists_isLagrangian (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (Y : GradedPremetricGroup.{t, v, w} A C) :
    GradedWittEquiv σ X Y ↔
      ∃ L : AddSubgroup (X × Y), (twistedProd σ X (sOpposite σ Y)).IsLagrangian L := Iff.rfl
theorem GradedIsometry.gradedWittEquiv_iff {σ : SyllepsisExponent A C}
    {X₁ : GradedPremetricGroup.{u, v, w} A C} {X₂ : GradedPremetricGroup A C}
    {Y₁ : GradedPremetricGroup.{t, v, w} A C} {Y₂ : GradedPremetricGroup A C}
    (eX : GradedIsometry X₁ X₂) (eY : GradedIsometry Y₁ Y₂) :
    GradedWittEquiv σ X₁ Y₁ ↔ GradedWittEquiv σ X₂ Y₂ :=
  (eX.twistedProd σ (eY.sOpposite σ)).isMetabolic_iff

/-- The anti-diagonal subgroup `{(g, -g) : g ∈ X} ≤ X × X`. -/
def antiDiag (X : GradedPremetricGroup.{u, v, w} A C) : AddSubgroup (X × X) where
  carrier := {p : X × X | p.2 = -p.1}
  zero_mem' := neg_zero.symm
  add_mem' {p q} hp hq := by change p.2 + q.2 = -(p.1 + q.1); rw [hp, hq, neg_add]
  neg_mem' {p} hp := by change -p.2 = -(-p.1); rw [hp]
theorem antiDiag_def (X : GradedPremetricGroup.{u, v, w} A C) :
    (antiDiag X : Set (X × X)) = {p : X × X | p.2 = -p.1} := by rfl
@[simp, grind =] theorem mem_antiDiag_iff (X : GradedPremetricGroup.{u, v, w} A C) (p : X × X) :
    p ∈ antiDiag X ↔ p.2 = -p.1 := Iff.rfl

/-- The anti-diagonal `antiDiag X` is contained in the degree-zero subgroup of `X ⊗ X^{op}`. -/
theorem antiDiag_le_gradeZero (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) :
    antiDiag X ≤ (twistedProd σ X (sOpposite σ X)).gradeZero := by
  rintro ⟨x, y⟩ hxy; have hy : (y : X) = -x := hxy
  change X.grade x + X.grade (y : X) = 0; rw [hy, map_neg, add_neg_cancel]

/-- The anti-diagonal `antiDiag X` is isotropic in `X ⊗ X^{op}`. -/
theorem antiDiag_isIsotropic_twistedProd_sOpposite (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) :
    (twistedProd σ X (sOpposite σ X)).IsIsotropic (antiDiag X) := by
  rintro ⟨x, y⟩ hxy; have hy : (y : X) = -x := hxy
  change X.quadratic x + (-X.quadratic (y : X) + 3 • σ (X.grade (y : X)) (X.grade (y : X))) +
      twistCross σ (X.grade x) (X.grade (y : X)) = 0
  rw [hy]; simp only [QuadraticMap.map_neg, map_neg, σ.map_neg, AddMonoidHom.neg_apply, neg_neg,
    twistCross_neg_right, twistCross_self]; abel

private theorem twistedProd_sOpposite_pairing_antiDiag (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (u v k : X) :
    (twistedProd σ X (sOpposite σ X)).pairing
        (u, (v : sOpposite σ X)) (k, (-k : sOpposite σ X)) =
      X.pairing (u + v) k - twistCross σ (X.grade (u + v)) (X.grade k) := by
  rw [twistedProd_pairing, sOpposite_pairing]
  simp only [sOpposite_grade, map_neg, AddMonoidHom.neg_apply, twistCross_def,
    LinearMap.add_apply, map_add, σ.map_add, AddMonoidHom.add_apply, smul_add, smul_neg]
  rw [show (3 : ℕ) = 1 + 2 from rfl, add_nsmul, one_nsmul]; abel

/-- The anti-diagonal `antiDiag X` is a graded Lagrangian of `X ⊗ X^{op}` if and only if `X` is
`s`-nondegenerate. -/
@[simp] theorem isLagrangian_antiDiag_twistedProd_sOpposite_iff (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) :
    (twistedProd σ X (sOpposite σ X)).IsLagrangian (antiDiag X) ↔ IsSNondegenerate σ X := by
  refine (GradedPremetricGroup.isLagrangian_iff_of_le_gradeZero_of_isIsotropic
    (antiDiag_le_gradeZero σ X) (antiDiag_isIsotropic_twistedProd_sOpposite σ X)).trans ?_
  rw [isSNondegenerate_def]
  refine ⟨fun h w hw ↦ ?_, fun h ⟨u, v⟩ huv ↦ ?_⟩
  · have hmem : (w, (0 : sOpposite σ X)) ∈
        (twistedProd σ X (sOpposite σ X)).orthogonalComplement (antiDiag X) := by
      rintro ⟨k, k'⟩ hk
      have hk_eq : (k, k') = (k, (-k : sOpposite σ X)) := Prod.ext rfl (show k' = -k from hk)
      have hpair := twistedProd_sOpposite_pairing_antiDiag σ X w 0 k
      change (twistedProd σ X (sOpposite σ X)).pairing (w, ((0 : X) : sOpposite σ X)) (k, k') = 0
      rw [hk_eq]; exact hpair.trans (by rw [add_zero, hw k, sub_self])
    exact neg_eq_zero.mp (show (0 : X) = -w from h hmem).symm
  · let u' : X := u; let v' : X := v; change v' = -u'
    refine eq_neg_of_add_eq_zero_right (h (u' + v') fun k ↦ ?_)
    have hpair : (twistedProd σ X (sOpposite σ X)).pairing
        (u', (v' : sOpposite σ X)) (k, (-k : sOpposite σ X)) = 0 :=
      huv (k, (-k : sOpposite σ X)) (show ((k, -k) : X × X) ∈ antiDiag X from rfl)
    have h2 := twistedProd_sOpposite_pairing_antiDiag σ X u' v' k
    rw [hpair] at h2; exact sub_eq_zero.mp h2.symm

/-- Reflexivity of graded Witt equivalence on `s`-nondegenerate graded premetric groups. -/
theorem IsSNondegenerate.gradedWittEquiv_refl {σ : SyllepsisExponent A C}
    {X : GradedPremetricGroup.{u, v, w} A C} (hX : IsSNondegenerate σ X) :
    GradedWittEquiv σ X X :=
  ⟨antiDiag X, (isLagrangian_antiDiag_twistedProd_sOpposite_iff σ X).mpr hX⟩

/-- Graded isometric `s`-nondegenerate premetric groups are graded Witt equivalent. -/
theorem GradedIsometry.gradedWittEquiv {σ : SyllepsisExponent A C}
    {X : GradedPremetricGroup.{u, v, w} A C} {Y : GradedPremetricGroup.{t, v, w} A C}
    (e : GradedIsometry X Y) (hX : IsSNondegenerate σ X) : GradedWittEquiv σ X Y :=
  (e.gradedWittEquiv_iff (GradedIsometry.refl Y)).mpr
    ((e.isSNondegenerate_iff σ).mp hX).gradedWittEquiv_refl

private theorem twistedProd_sOpposite_quadratic_swap (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (Y : GradedPremetricGroup.{t, v, w} A C)
    {x : X} {y : Y} (hxy : X.grade x + Y.grade y = 0) :
    (twistedProd σ Y (sOpposite σ X)).quadratic (y, (x : sOpposite σ X)) =
      -(twistedProd σ X (sOpposite σ Y)).quadratic (x, (y : sOpposite σ Y)) := by
  have hy : Y.grade y = -X.grade x := eq_neg_of_add_eq_zero_right hxy
  change Y.quadratic y + (-X.quadratic x + 3 • σ (X.grade x) (X.grade x)) +
      twistCross σ (Y.grade y) (X.grade x) =
    -(X.quadratic x + (-Y.quadratic y + 3 • σ (Y.grade y) (Y.grade y)) +
      twistCross σ (X.grade x) (Y.grade y))
  rw [hy]; simp only [σ.map_neg, AddMonoidHom.neg_apply, map_neg, neg_neg, twistCross_neg_left,
    twistCross_neg_right, twistCross_self]; abel

private theorem twistedProd_sOpposite_pairing_swap (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (Y : GradedPremetricGroup.{t, v, w} A C)
    (x₁ x₂ : X) (y₁ y₂ : Y) (h₂ : X.grade x₂ + Y.grade y₂ = 0) :
    (twistedProd σ Y (sOpposite σ X)).pairing (y₁, (x₁ : sOpposite σ X))
        (y₂, (x₂ : sOpposite σ X)) =
      -(twistedProd σ X (sOpposite σ Y)).pairing (x₁, (y₁ : sOpposite σ Y))
        (x₂, (y₂ : sOpposite σ Y)) := by
  have hy₂ : Y.grade y₂ = -X.grade x₂ := eq_neg_of_add_eq_zero_right h₂
  rw [twistedProd_pairing, twistedProd_pairing, sOpposite_pairing, sOpposite_pairing]
  simp only [sOpposite_grade, hy₂, map_neg, σ.map_neg, AddMonoidHom.neg_apply, twistCross_def,
    smul_add, smul_neg]
  rw [show (3 : ℕ) = 1 + 2 from rfl, add_nsmul, one_nsmul, add_nsmul, one_nsmul]; abel

/-- Unconditional symmetry of graded Witt equivalence. -/
@[symm] theorem gradedWittEquiv_symm {σ : SyllepsisExponent A C}
    {X : GradedPremetricGroup.{u, v, w} A C} {Y : GradedPremetricGroup.{t, v, w} A C}
    (h : GradedWittEquiv σ X Y) : GradedWittEquiv σ Y X := by
  obtain ⟨L, hL⟩ := h
  let swap : (twistedProd σ Y (sOpposite σ X)).carrier →+
      (twistedProd σ X (sOpposite σ Y)).carrier :=
    (AddEquiv.prodComm : Y × X ≃+ X × Y).toAddMonoidHom
  refine ⟨L.comap swap, ?_, ?_, le_antisymm ?_ ?_⟩
  · rintro ⟨y, x⟩ hp; change Y.grade y + X.grade (x : X) = 0
    rw [add_comm]; exact hL.le_gradeZero hp
  · rintro ⟨y, x⟩ hp
    let x' : X := x; let y' : sOpposite σ Y := y
    have hp' : (x', y') ∈ L := hp
    have hiso : (twistedProd σ X (sOpposite σ Y)).quadratic (x', y') = 0 :=
      hL.isIsotropic (x', y') hp'
    exact (twistedProd_sOpposite_quadratic_swap σ X Y (hL.le_gradeZero hp')).trans
      ((congrArg Neg.neg hiso).trans neg_zero)
  · rintro ⟨y₁, x₁⟩ hp; change ((x₁ : X), (y₁ : sOpposite σ Y)) ∈ L
    rw [← hL.orthogonalComplement_eq]; rintro ⟨x₂, y₂⟩ hq
    have hs := twistedProd_sOpposite_pairing_swap σ X Y x₁ x₂ y₁ y₂ (hL.le_gradeZero hq)
    change (twistedProd σ Y (sOpposite σ X)).pairing (y₁, x₁) ((y₂ : Y), (x₂ : sOpposite σ X)) =
      -(twistedProd σ X (sOpposite σ Y)).pairing (x₁, (y₁ : sOpposite σ Y)) (x₂, y₂) at hs
    rw [hp (y₂, x₂) hq, eq_comm, neg_eq_zero] at hs; exact hs
  · rintro ⟨y₁, x₁⟩ hp ⟨y₂, x₂⟩ hq
    let x₁' : X := x₁; let y₁' : sOpposite σ Y := y₁
    let x₂' : X := x₂; let y₂' : sOpposite σ Y := y₂
    have hp' : (x₁', y₁') ∈ L := hp; have hq' : (x₂', y₂') ∈ L := hq
    have hpair : (twistedProd σ X (sOpposite σ Y)).pairing (x₁', y₁') (x₂', y₂') = 0 :=
      hL.isIsotropic.pairing_eq_zero hp' hq'
    exact (twistedProd_sOpposite_pairing_swap σ X Y x₁' x₂' y₁' y₂'
      (hL.le_gradeZero hq')).trans ((congrArg Neg.neg hpair).trans neg_zero)

/-- Symmetry equivalence for `GradedWittEquiv`. -/
theorem gradedWittEquiv_comm (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (Y : GradedPremetricGroup.{t, v, w} A C) :
    GradedWittEquiv σ X Y ↔ GradedWittEquiv σ Y X := ⟨gradedWittEquiv_symm, gradedWittEquiv_symm⟩

@[simp] theorem gradedWittEquiv_zero_iff (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) :
    GradedWittEquiv σ X (GradedPremetricGroup.zero A C) ↔ X.IsMetabolic := by
  have : Subsingleton (sOpposite σ (GradedPremetricGroup.zero A C)) :=
    inferInstanceAs (Subsingleton PUnit)
  exact (gradedProdRightSubsingleton σ X
    (sOpposite σ (GradedPremetricGroup.zero A C))).isMetabolic_iff
@[simp] theorem zero_gradedWittEquiv_iff (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) :
    GradedWittEquiv σ (GradedPremetricGroup.zero A C) X ↔ X.IsMetabolic :=
  (gradedWittEquiv_comm σ _ X).trans (gradedWittEquiv_zero_iff σ X)

/-- A syllepsis exponent `σ` is `ℤ/2ℤ`-valued when `2 • σ x y = 0` for all `x, y : A`. -/
def IsZ2Syllepsis (σ : SyllepsisExponent A C) : Prop := ∀ x y : A, 2 • σ x y = 0
theorem isZ2Syllepsis_def (σ : SyllepsisExponent A C) :
    IsZ2Syllepsis σ ↔ ∀ x y : A, 2 • σ x y = 0 := Iff.rfl

/-- For a `ℤ/2ℤ`-valued syllepsis, `twistCross σ x y` simplifies to `σ x y`. -/
theorem twistCross_eq_of_isZ2Syllepsis {σ : SyllepsisExponent A C} (hσ : IsZ2Syllepsis σ)
    (x y : A) : twistCross σ x y = σ x y := by rw [twistCross_def, hσ y x, add_zero]

/-- For a `ℤ/2ℤ`-valued syllepsis, `(sOpposite σ X).quadratic x` equals
`-X.quadratic x + σ (X.grade x) (X.grade x)`. -/
theorem sOpposite_quadratic_of_isZ2Syllepsis {σ : SyllepsisExponent A C}
    (hσ : IsZ2Syllepsis σ) (X : GradedPremetricGroup.{u, v, w} A C) (x : X) :
    (sOpposite σ X).quadratic x = -X.quadratic x + σ (X.grade x) (X.grade x) := by
  rw [sOpposite_quadratic, show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul,
    hσ (X.grade x) (X.grade x), zero_add]

/-- Pairing formula on `sOpposite σ X` when `σ` is `ℤ/2ℤ`-valued. -/
theorem sOpposite_pairing_of_isZ2Syllepsis {σ : SyllepsisExponent A C}
    (hσ : IsZ2Syllepsis σ) (X : GradedPremetricGroup.{u, v, w} A C) (x y : X) :
    (sOpposite σ X).pairing x y =
      -X.pairing x y + (σ (X.grade x) (X.grade y) + σ (X.grade y) (X.grade x)) := by
  rw [sOpposite_pairing, show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul,
    smul_add, hσ, hσ, add_zero, zero_add]

end TwistedProdAndOpposite

/-! ## Condensation of isotropic subgroups -/

section Condensation

variable {A : Type v} {C : Type w} [AddCommGroup A] [AddCommGroup C]

/-- The condensed graded premetric group `L⊥ / L` for an isotropic degree-zero subgroup
`L ≤ X`. -/
@[expose] def condense (X : GradedPremetricGroup.{u, v, w} A C)
    (L : AddSubgroup X) (hL₀ : L ≤ X.gradeZero) (hL : X.IsIsotropic L) :
    GradedPremetricGroup.{u, v, w} A C where
  carrier := (X.orthogonalComplement L) ⧸ L.addSubgroupOf (X.orthogonalComplement L)
  grade := QuotientAddGroup.lift (L.addSubgroupOf (X.orthogonalComplement L))
    (X.grade.comp (X.orthogonalComplement L).subtype)
    fun _ hx ↦ (X.mem_gradeZero_iff _).mp (hL₀ hx)
  quadratic :=
    let N := L.addSubgroupOf (X.orthogonalComplement L); let mk := QuotientAddGroup.mk' N
    let f : (X.orthogonalComplement L) ⧸ N → C :=
      Quotient.lift (fun x : X.orthogonalComplement L ↦ X.quadratic x.1) fun x y hrel ↦ by
        change (QuotientAddGroup.leftRel N).r x y at hrel
        rw [QuotientAddGroup.leftRel_apply] at hrel
        change -x + y ∈ L.addSubgroupOf (X.orthogonalComplement L) at hrel
        rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add, AddSubgroup.coe_neg] at hrel
        have hz : -x.1 + y.1 ∈ L := hrel
        have hy : y.1 = x.1 + (-x.1 + y.1) := by abel
        rw [hy, QuadraticMap.map_add X.quadratic, hL _ hz, X.polar_eq_pairing,
          x.2 _ hz, add_zero, add_zero]
    have hpolar : ∀ x y : X.orthogonalComplement L,
        QuadraticMap.polar f (mk x) (mk y) = X.pairing x.1 y.1 := fun x y ↦ by
      simp only [QuadraticMap.polar, ← map_add mk]; exact X.polar_eq_pairing x.1 y.1
    QuadraticMap.ofPolar f
      (fun (a : ℤ) q ↦ QuotientAddGroup.induction_on q fun x ↦ by
        change f (a • mk x) = (a * a) • f (mk x)
        rw [← map_zsmul mk]; change X.quadratic (a • x : X.orthogonalComplement L).1 = _
        rw [AddSubgroupClass.coe_zsmul, QuadraticMap.map_smul]; rfl)
      (fun q₁ q₂ q₃ ↦ QuotientAddGroup.induction_on q₁ fun x₁ ↦
        QuotientAddGroup.induction_on q₂ fun x₂ ↦ QuotientAddGroup.induction_on q₃ fun x₃ ↦ by
          change QuadraticMap.polar f (mk x₁ + mk x₂) (mk x₃) =
            QuadraticMap.polar f (mk x₁) (mk x₃) + QuadraticMap.polar f (mk x₂) (mk x₃)
          rw [← map_add mk, hpolar, hpolar, hpolar, AddSubgroup.coe_add, LinearMap.map_add,
            LinearMap.add_apply])
      (fun (a : ℤ) q₁ q₂ ↦ QuotientAddGroup.induction_on q₁ fun x₁ ↦
        QuotientAddGroup.induction_on q₂ fun x₂ ↦ by
          change QuadraticMap.polar f (a • mk x₁) (mk x₂) = a • QuadraticMap.polar f (mk x₁) (mk x₂)
          rw [← map_zsmul mk, hpolar, hpolar, AddSubgroupClass.coe_zsmul, LinearMap.map_smul,
            LinearMap.smul_apply])

/-- The canonical quotient projection `L⊥ →+ condense X L hL₀ hL`. -/
def condenseMk (X : GradedPremetricGroup.{u, v, w} A C)
    (L : AddSubgroup X) (hL₀ : L ≤ X.gradeZero) (hL : X.IsIsotropic L) :
    X.orthogonalComplement L →+ condense X L hL₀ hL :=
  QuotientAddGroup.mk' (L.addSubgroupOf (X.orthogonalComplement L))

theorem condenseMk_def (X : GradedPremetricGroup.{u, v, w} A C)
    (L : AddSubgroup X) (hL₀ : L ≤ X.gradeZero) (hL : X.IsIsotropic L) :
    condenseMk X L hL₀ hL = QuotientAddGroup.mk' (L.addSubgroupOf (X.orthogonalComplement L)) := by
  rfl
theorem condenseMk_surjective (X : GradedPremetricGroup.{u, v, w} A C)
    (L : AddSubgroup X) (hL₀ : L ≤ X.gradeZero) (hL : X.IsIsotropic L) :
    Function.Surjective (condenseMk X L hL₀ hL) := QuotientAddGroup.mk'_surjective _
theorem condense_induction_on (X : GradedPremetricGroup.{u, v, w} A C)
    (L : AddSubgroup X) (hL₀ : L ≤ X.gradeZero) (hL : X.IsIsotropic L)
    {motive : condense X L hL₀ hL → Prop} (q : condense X L hL₀ hL)
    (mk : ∀ x : X.orthogonalComplement L, motive (condenseMk X L hL₀ hL x)) :
    motive q := by obtain ⟨x, rfl⟩ := condenseMk_surjective X L hL₀ hL q; exact mk x
@[simp] theorem condenseMk_eq_zero_iff (X : GradedPremetricGroup.{u, v, w} A C)
    (L : AddSubgroup X) (hL₀ : L ≤ X.gradeZero) (hL : X.IsIsotropic L)
    (x : X.orthogonalComplement L) :
    condenseMk X L hL₀ hL x = 0 ↔ (x : X) ∈ L := QuotientAddGroup.eq_zero_iff x
@[simp] theorem condenseMk_eq_iff (X : GradedPremetricGroup.{u, v, w} A C)
    (L : AddSubgroup X) (hL₀ : L ≤ X.gradeZero) (hL : X.IsIsotropic L)
    (x y : X.orthogonalComplement L) :
    condenseMk X L hL₀ hL x = condenseMk X L hL₀ hL y ↔ (x : X) - y ∈ L := by
  rw [← sub_eq_zero, ← map_sub, condenseMk_eq_zero_iff]; rfl
@[simp] theorem condense_grade_mk (X : GradedPremetricGroup.{u, v, w} A C)
    (L : AddSubgroup X) (hL₀ : L ≤ X.gradeZero) (hL : X.IsIsotropic L)
    (x : X.orthogonalComplement L) :
    (condense X L hL₀ hL).grade (condenseMk X L hL₀ hL x) = X.grade x.1 := by rfl
@[simp] theorem condense_quadratic_mk (X : GradedPremetricGroup.{u, v, w} A C)
    (L : AddSubgroup X) (hL₀ : L ≤ X.gradeZero) (hL : X.IsIsotropic L)
    (x : X.orthogonalComplement L) :
    (condense X L hL₀ hL).quadratic (condenseMk X L hL₀ hL x) = X.quadratic x.1 := by rfl
@[simp] theorem condense_pairing_mk (X : GradedPremetricGroup.{u, v, w} A C)
    (L : AddSubgroup X) (hL₀ : L ≤ X.gradeZero) (hL : X.IsIsotropic L)
    (x y : X.orthogonalComplement L) :
    (condense X L hL₀ hL).pairing (condenseMk X L hL₀ hL x) (condenseMk X L hL₀ hL y) =
      X.pairing x.1 y.1 := by
  rw [GradedPremetricGroup.pairing_apply, ← X.polar_eq_pairing]; rfl

theorem card_condense_mul_card (X : GradedPremetricGroup.{u, v, w} A C)
    (L : AddSubgroup X) (hL₀ : L ≤ X.gradeZero) (hL : X.IsIsotropic L) :
    Nat.card (condense X L hL₀ hL) * Nat.card L = Nat.card (X.orthogonalComplement L) := by
  have hsub : Nat.card (L.addSubgroupOf (X.orthogonalComplement L)) = Nat.card L :=
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hL.le_orthogonalComplement).toEquiv
  have hq : Nat.card (condense X L hL₀ hL) =
      (L.addSubgroupOf (X.orthogonalComplement L)).index := by
    change Nat.card ((X.orthogonalComplement L) ⧸ L.addSubgroupOf (X.orthogonalComplement L)) = _
    rw [AddSubgroup.index_eq_card]
  rw [hq, ← hsub]; exact AddSubgroup.index_mul_card _

theorem card_orthogonalComplement_sq_eq_card_mul_card_condense
    (X : GradedPremetricGroup.{u, v, w} A C) (L : AddSubgroup X)
    (hL₀ : L ≤ X.gradeZero) (hL : X.IsIsotropic L)
    (hcard : Nat.card L * Nat.card (X.orthogonalComplement L) = Nat.card X) :
    Nat.card (X.orthogonalComplement L) ^ 2 = Nat.card X * Nat.card (condense X L hL₀ hL) := by
  refine Nat.mul_left_cancel (Nat.card_pos (α := L)) ?_
  calc Nat.card L * Nat.card (X.orthogonalComplement L) ^ 2
      = (Nat.card L * Nat.card (X.orthogonalComplement L)) *
          Nat.card (X.orthogonalComplement L) := by ring
    _ = Nat.card X * (Nat.card (condense X L hL₀ hL) * Nat.card L) := by
          rw [hcard, card_condense_mul_card]
    _ = Nat.card L * (Nat.card X * Nat.card (condense X L hL₀ hL)) := by ring

/-- The condensation anti-diagonal subgroup `{(g, -condenseMk g) | g ∈ L⊥}` inside
`X × condense X L hL₀ hL`. -/
def condensationAntiDiag (X : GradedPremetricGroup.{u, v, w} A C)
    (L : AddSubgroup X) (hL₀ : L ≤ X.gradeZero) (hL : X.IsIsotropic L) :
    AddSubgroup (X × condense X L hL₀ hL) :=
  ((X.orthogonalComplement L).subtype.prod (-(condenseMk X L hL₀ hL))).range
theorem condensationAntiDiag_def (X : GradedPremetricGroup.{u, v, w} A C)
    (L : AddSubgroup X) (hL₀ : L ≤ X.gradeZero) (hL : X.IsIsotropic L) :
    condensationAntiDiag X L hL₀ hL =
      ((X.orthogonalComplement L).subtype.prod (-(condenseMk X L hL₀ hL))).range := by rfl

@[simp, grind =] theorem mem_condensationAntiDiag_iff (X : GradedPremetricGroup.{u, v, w} A C)
    (L : AddSubgroup X) (hL₀ : L ≤ X.gradeZero) (hL : X.IsIsotropic L)
    (p : X × condense X L hL₀ hL) :
    p ∈ condensationAntiDiag X L hL₀ hL ↔
      ∃ hx : p.1 ∈ X.orthogonalComplement L, -condenseMk X L hL₀ hL ⟨p.1, hx⟩ = p.2 := by
  rw [condensationAntiDiag_def, AddMonoidHom.mem_range]
  refine ⟨?_, fun ⟨hx, hmk⟩ ↦ ⟨⟨p.1, hx⟩, Prod.ext rfl hmk⟩⟩
  rintro ⟨⟨x₁, hx₁⟩, hxp⟩; have hx1 : x₁ = p.1 := congrArg Prod.fst hxp; subst hx1
  exact ⟨hx₁, congrArg Prod.snd hxp⟩

theorem natCard_condensationAntiDiag (X : GradedPremetricGroup.{u, v, w} A C)
    (L : AddSubgroup X) (hL₀ : L ≤ X.gradeZero) (hL : X.IsIsotropic L) :
    Nat.card (condensationAntiDiag X L hL₀ hL) = Nat.card (X.orthogonalComplement L) := by
  let φ := (X.orthogonalComplement L).subtype.prod (-(condenseMk X L hL₀ hL))
  exact Nat.card_congr (Equiv.ofInjective φ fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)).symm

/-- The condensation anti-diagonal lies in the degree-zero subgroup of `X ⊗ (L⊥ / L)^{op}`. -/
theorem condensationAntiDiag_le_gradeZero (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (L : AddSubgroup X)
    (hL₀ : L ≤ X.gradeZero) (hL : X.IsIsotropic L) :
    condensationAntiDiag X L hL₀ hL ≤
      (twistedProd σ X (sOpposite σ (condense X L hL₀ hL))).gradeZero := by
  rintro ⟨g, q⟩ hgq
  obtain ⟨_, hq⟩ := (mem_condensationAntiDiag_iff X L hL₀ hL (g, q)).mp hgq; dsimp only at hq
  change X.grade g + (condense X L hL₀ hL).grade q = 0
  rw [← hq, map_neg, condense_grade_mk, add_neg_cancel]

/-- The condensation anti-diagonal is isotropic in `X ⊗ (L⊥ / L)^{op}`. -/
theorem isIsotropic_condensationAntiDiag (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (L : AddSubgroup X)
    (hL₀ : L ≤ X.gradeZero) (hL : X.IsIsotropic L) :
    (twistedProd σ X (sOpposite σ (condense X L hL₀ hL))).IsIsotropic
      (condensationAntiDiag X L hL₀ hL) := by
  rintro ⟨g, q⟩ hgq
  obtain ⟨_, hq⟩ := (mem_condensationAntiDiag_iff X L hL₀ hL (g, q)).mp hgq; dsimp only at hq
  change X.quadratic g + (-(condense X L hL₀ hL).quadratic q +
        3 • σ ((condense X L hL₀ hL).grade q) ((condense X L hL₀ hL).grade q)) +
      twistCross σ (X.grade g) ((condense X L hL₀ hL).grade q) = 0
  rw [← hq]; simp only [QuadraticMap.map_neg, map_neg, σ.map_neg, AddMonoidHom.neg_apply,
    neg_neg, condense_quadratic_mk, condense_grade_mk, twistCross_neg_right, twistCross_self]; abel

private theorem twistedProd_sOpposite_condense_pairing (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (L : AddSubgroup X)
    (hL₀ : L ≤ X.gradeZero) (hL : X.IsIsotropic L) (u : X) (v k : X.orthogonalComplement L) :
    (twistedProd σ X (sOpposite σ (condense X L hL₀ hL))).pairing
        (u, (condenseMk X L hL₀ hL v : sOpposite σ (condense X L hL₀ hL)))
        (k.1, (-condenseMk X L hL₀ hL k : sOpposite σ (condense X L hL₀ hL))) =
      X.pairing (u + v.1) k.1 - twistCross σ (X.grade (u + v.1)) (X.grade k.1) := by
  rw [twistedProd_pairing, sOpposite_pairing]
  simp only [sOpposite_grade, map_neg, AddMonoidHom.neg_apply, condense_pairing_mk,
    condense_grade_mk, twistCross_def, LinearMap.add_apply, map_add, σ.map_add,
    AddMonoidHom.add_apply, smul_add, smul_neg]
  rw [show (3 : ℕ) = 1 + 2 from rfl, add_nsmul, one_nsmul]; abel

/-- Exact Lagrangian criterion for the condensation anti-diagonal in `X ⊗ (L⊥ / L)^{op}`. -/
@[simp] theorem isLagrangian_condensationAntiDiag_iff (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (L : AddSubgroup X)
    (hL₀ : L ≤ X.gradeZero) (hL : X.IsIsotropic L) :
    (twistedProd σ X (sOpposite σ (condense X L hL₀ hL))).IsLagrangian
        (condensationAntiDiag X L hL₀ hL) ↔
      ∀ u ∈ X.orthogonalComplement L,
        (∀ k ∈ X.orthogonalComplement L, X.pairing u k = twistCross σ (X.grade u) (X.grade k)) →
          u ∈ L := by
  refine (GradedPremetricGroup.isLagrangian_iff_of_le_gradeZero_of_isIsotropic
    (condensationAntiDiag_le_gradeZero σ X L hL₀ hL)
    (isIsotropic_condensationAntiDiag σ X L hL₀ hL)).trans ?_
  refine ⟨fun h u hu hk ↦ ?_, fun h ⟨u, q⟩ hmem ↦ ?_⟩
  · have hperp : (u, (0 : condense X L hL₀ hL)) ∈
        (twistedProd σ X (sOpposite σ (condense X L hL₀ hL))).orthogonalComplement
          (condensationAntiDiag X L hL₀ hL) := by
      rintro ⟨k, q'⟩ hkq
      obtain ⟨hk_mem, hq'⟩ := (mem_condensationAntiDiag_iff X L hL₀ hL (k, q')).mp hkq
      dsimp only at hk_mem hq'
      have h0 : ((0 : condense X L hL₀ hL) : sOpposite σ (condense X L hL₀ hL)) =
          (condenseMk X L hL₀ hL 0 : sOpposite σ (condense X L hL₀ hL)) := (map_zero _).symm
      have hpair := twistedProd_sOpposite_condense_pairing σ X L hL₀ hL u 0 ⟨k, hk_mem⟩
      change (twistedProd σ X (sOpposite σ (condense X L hL₀ hL))).pairing
          (u, (0 : sOpposite σ (condense X L hL₀ hL))) (k, q') = 0
      rw [show (u, (0 : sOpposite σ (condense X L hL₀ hL))) =
          (u, (condenseMk X L hL₀ hL 0 : sOpposite σ (condense X L hL₀ hL))) from Prod.ext rfl h0,
        show (k, q') = (k, (-condenseMk X L hL₀ hL ⟨k, hk_mem⟩ :
          sOpposite σ (condense X L hL₀ hL))) from Prod.ext rfl hq'.symm]
      exact hpair.trans (by rw [AddSubgroup.coe_zero, add_zero, hk k hk_mem, sub_self])
    obtain ⟨_, hmk⟩ := (mem_condensationAntiDiag_iff X L hL₀ hL (u, 0)).mp (h hperp)
    exact (condenseMk_eq_zero_iff X L hL₀ hL ⟨u, hu⟩).mp (neg_eq_zero.mp hmk)
  · obtain ⟨v, hvq⟩ := condenseMk_surjective X L hL₀ hL q
    have hq : (q : condense X L hL₀ hL) = condenseMk X L hL₀ hL v := hvq.symm
    have hmem' : ∀ k (hk : k ∈ X.orthogonalComplement L),
        X.pairing (u + v.1) k - twistCross σ (X.grade (u + v.1)) (X.grade k) = 0 := fun k hk ↦ by
      have hp := hmem (k, -condenseMk X L hL₀ hL ⟨k, hk⟩)
        ((mem_condensationAntiDiag_iff X L hL₀ hL _).mpr ⟨hk, rfl⟩)
      have heq := twistedProd_sOpposite_condense_pairing σ X L hL₀ hL u v ⟨k, hk⟩
      rw [← hq] at heq; exact heq.symm.trans hp
    have huL : u ∈ X.orthogonalComplement L := fun k hk ↦ by
      have hp := hmem' k (hL.le_orthogonalComplement hk)
      rw [hL₀ hk, twistCross_zero_right, sub_zero, LinearMap.map_add, LinearMap.add_apply,
        v.2 k hk, add_zero] at hp; exact hp
    refine (mem_condensationAntiDiag_iff X L hL₀ hL (u, q)).mpr ⟨huL, ?_⟩
    rw [hq, eq_comm, ← add_eq_zero_iff_eq_neg, add_comm, ← map_add, condenseMk_eq_zero_iff]
    exact h (u + v.1) ((X.orthogonalComplement L).add_mem huL v.2)
      fun k hk ↦ sub_eq_zero.mp (hmem' k hk)

/-- Condensation theorem under the `L⊥`-restricted `s`-nondegeneracy hypothesis. -/
theorem gradedWittEquiv_condense_of_sub_sNondegenerate (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (L : AddSubgroup X)
    (hL₀ : L ≤ X.gradeZero) (hL : X.IsIsotropic L)
    (hsub : ∀ u ∈ X.orthogonalComplement L,
      (∀ k ∈ X.orthogonalComplement L, X.pairing u k = twistCross σ (X.grade u) (X.grade k)) →
        u ∈ L) :
    GradedWittEquiv σ X (condense X L hL₀ hL) :=
  ⟨condensationAntiDiag X L hL₀ hL,
    (isLagrangian_condensationAntiDiag_iff σ X L hL₀ hL).mpr hsub⟩

/-- Condensation theorem via cardinality when `X ⊗ (L⊥ / L)^{op}` satisfies orthogonal-complement
duality on `condensationAntiDiag`. -/
theorem gradedWittEquiv_condense_of_pairing_nondeg (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (L : AddSubgroup X)
    (hL₀ : L ≤ X.gradeZero) (hL : X.IsIsotropic L)
    (hcardP : Nat.card ((twistedProd σ X (sOpposite σ (condense X L hL₀ hL))).orthogonalComplement
        (condensationAntiDiag X L hL₀ hL)) *
      Nat.card (condensationAntiDiag X L hL₀ hL) =
      Nat.card (twistedProd σ X (sOpposite σ (condense X L hL₀ hL))))
    (hcardL : Nat.card (X.orthogonalComplement L) ^ 2 =
      Nat.card X * Nat.card (condense X L hL₀ hL)) :
    GradedWittEquiv σ X (condense X L hL₀ hL) := by
  have hsq : Nat.card (condensationAntiDiag X L hL₀ hL) ^ 2 =
      Nat.card (twistedProd σ X (sOpposite σ (condense X L hL₀ hL))) := by
    rw [natCard_condensationAntiDiag, hcardL]; exact (Nat.card_prod X (condense X L hL₀ hL)).symm
  exact ⟨condensationAntiDiag X L hL₀ hL,
    GradedPremetricGroup.IsIsotropic.isLagrangian_of_card_sq_eq
      (condensationAntiDiag_le_gradeZero σ X L hL₀ hL)
      (isIsotropic_condensationAntiDiag σ X L hL₀ hL) hcardP hsq⟩

end Condensation

/-! ## Ungraded bridge, `WittGroup` embedding, and non-vacuity witnesses -/

section Bridge

variable {A : Type v} {C : Type w} {C' : Type w'}
  [AddCommGroup A] [AddCommGroup C] [AddCommGroup C']

/-- Push forward the value group of a graded premetric group along `φ : C →+ C'`. -/
@[expose] def mapCodomain (φ : C →+ C') (X : GradedPremetricGroup.{u, v, w} A C) :
    GradedPremetricGroup.{u, v, w'} A C' where
  carrier := X.carrier; grade := X.grade
  quadratic := φ.toIntLinearMap.compQuadraticMap X.quadratic

@[simp] theorem mapCodomain_grade (φ : C →+ C') (X : GradedPremetricGroup.{u, v, w} A C)
    (x : X) : (mapCodomain φ X).grade x = X.grade x := rfl
@[simp] theorem mapCodomain_quadratic (φ : C →+ C') (X : GradedPremetricGroup.{u, v, w} A C)
    (x : X) : (mapCodomain φ X).quadratic x = φ (X.quadratic x) := rfl
@[simp] theorem mapCodomain_pairing (φ : C →+ C') (X : GradedPremetricGroup.{u, v, w} A C)
    (x y : X) : (mapCodomain φ X).pairing x y = φ (X.pairing x y) := by
  change QuadraticMap.polar (φ.toIntLinearMap.compQuadraticMap X.quadratic) x y =
    φ (QuadraticMap.polar X.quadratic x y)
  simp only [QuadraticMap.polar, LinearMap.compQuadraticMap_apply,
    AddMonoidHom.coe_toIntLinearMap, map_sub]
@[simp] theorem gradeZero_mapCodomain (φ : C →+ C') (X : GradedPremetricGroup.{u, v, w} A C) :
    (mapCodomain φ X).gradeZero = X.gradeZero := by rfl

/-- Push forward a syllepsis exponent along `φ : C →+ C'`. -/
def mapSyllepsis (φ : C →+ C') (σ : SyllepsisExponent A C) : SyllepsisExponent A C' where
  toFun a := φ.comp (σ a)
  map_zero' := by ext b; simp
  map_add' _ _ := by ext b; simp
theorem mapSyllepsis_def (φ : C →+ C') (σ : SyllepsisExponent A C) :
    mapSyllepsis φ σ =
      { toFun := fun a ↦ φ.comp (σ a), map_zero' := by ext b; simp,
        map_add' := fun _ _ ↦ by ext b; simp } := by rfl
@[simp] theorem mapSyllepsis_apply (φ : C →+ C') (σ : SyllepsisExponent A C) (a b : A) :
    mapSyllepsis φ σ a b = φ (σ a b) := by rfl
@[simp] theorem twistCross_mapSyllepsis (φ : C →+ C') (σ : SyllepsisExponent A C) (a b : A) :
    twistCross (mapSyllepsis φ σ) a b = φ (twistCross σ a b) := by
  simp [twistCross_def, map_add, map_nsmul]

theorem IsIsotropic.mapCodomain {φ : C →+ C'} {X : GradedPremetricGroup.{u, v, w} A C}
    {L : AddSubgroup X} (hL : X.IsIsotropic L) : (GradedWitt.mapCodomain φ X).IsIsotropic L :=
  ((GradedWitt.mapCodomain φ X).isIsotropic_def L).mpr fun (x : X) hx ↦ by
    rw [mapCodomain_quadratic φ X x, hL x hx, map_zero]
theorem orthogonalComplement_mapCodomain_of_injective {φ : C →+ C'} (hφ : Function.Injective φ)
    (X : GradedPremetricGroup.{u, v, w} A C) (L : AddSubgroup X) :
    (mapCodomain φ X).orthogonalComplement L = X.orthogonalComplement L := by
  ext (x : X)
  change (∀ (y : X), y ∈ L → (mapCodomain φ X).pairing x y = 0) ↔
    (∀ (y : X), y ∈ L → X.pairing x y = 0)
  simp [map_eq_zero_iff φ hφ]
theorem isIsotropic_mapCodomain_iff_of_injective {φ : C →+ C'} (hφ : Function.Injective φ)
    (X : GradedPremetricGroup.{u, v, w} A C) (L : AddSubgroup X) :
    (mapCodomain φ X).IsIsotropic L ↔ X.IsIsotropic L := by
  change (∀ (x : X), x ∈ L → (mapCodomain φ X).quadratic x = 0) ↔
    (∀ (x : X), x ∈ L → X.quadratic x = 0)
  simp [map_eq_zero_iff φ hφ]
theorem isLagrangian_mapCodomain_iff_of_injective {φ : C →+ C'} (hφ : Function.Injective φ)
    (X : GradedPremetricGroup.{u, v, w} A C) (L : AddSubgroup X) :
    (mapCodomain φ X).IsLagrangian L ↔ X.IsLagrangian L := by
  rw [GradedPremetricGroup.isLagrangian_def (mapCodomain φ X) L, gradeZero_mapCodomain,
    isIsotropic_mapCodomain_iff_of_injective hφ, orthogonalComplement_mapCodomain_of_injective hφ]
  exact (X.isLagrangian_def L).symm
theorem isMetabolic_mapCodomain_iff_of_injective {φ : C →+ C'} (hφ : Function.Injective φ)
    (X : GradedPremetricGroup.{u, v, w} A C) :
    (mapCodomain φ X).IsMetabolic ↔ X.IsMetabolic :=
  exists_congr fun L ↦ isLagrangian_mapCodomain_iff_of_injective hφ X L
theorem isMetric_mapCodomain_iff_of_injective {φ : C →+ C'} (hφ : Function.Injective φ)
    (X : GradedPremetricGroup.{u, v, w} A C) :
    (mapCodomain φ X).IsMetric ↔ X.IsMetric := by
  rw [GradedPremetricGroup.isMetric_def, GradedPremetricGroup.isMetric_def]
  refine forall_congr' fun (x : X) ↦ imp_congr_left (forall_congr' fun (y : X) ↦ ?_)
  rw [mapCodomain_pairing, map_eq_zero_iff φ hφ]

theorem gradedWittEquiv_mapCodomain_iff_of_injective {φ : C →+ C'}
    (hφ : Function.Injective φ) (σ : SyllepsisExponent A C)
    (X : GradedPremetricGroup.{u, v, w} A C) (Y : GradedPremetricGroup.{t, v, w} A C) :
    GradedWittEquiv (mapSyllepsis φ σ) (mapCodomain φ X) (mapCodomain φ Y) ↔
      GradedWittEquiv σ X Y := by
  have he : GradedIsometry (twistedProd (mapSyllepsis φ σ) (mapCodomain φ X)
        (sOpposite (mapSyllepsis φ σ) (mapCodomain φ Y)))
      (mapCodomain φ (twistedProd σ X (sOpposite σ Y))) :=
    { toAddEquiv := AddEquiv.refl _, map_grade' := fun _ ↦ rfl
      map_quadratic' := fun ⟨x, y⟩ ↦ by
        change φ (X.quadratic x + (-Y.quadratic y + 3 • σ (Y.grade y) (Y.grade y)) +
            twistCross σ (X.grade x) (Y.grade y)) =
          φ (X.quadratic x) + (-φ (Y.quadratic y) + 3 • φ (σ (Y.grade y) (Y.grade y))) +
            twistCross (mapSyllepsis φ σ) (X.grade x) (Y.grade y)
        simp only [twistCross_mapSyllepsis, map_add, map_neg, map_nsmul] }
  rw [gradedWittEquiv_def, gradedWittEquiv_def, he.isMetabolic_iff,
    isMetabolic_mapCodomain_iff_of_injective hφ]

/-- Canonical embedding `ZMod n →+ AddCircle (1 : ℚ)` sending `1` to `1 / n`. -/
def zmodAddHom (n : ℕ) : ZMod n →+ AddCircle (1 : ℚ) := ZMod.toRatAddCircle n
theorem zmodAddHom_def (n : ℕ) : zmodAddHom n = ZMod.toRatAddCircle n := by rfl
@[simp] theorem zmodAddHom_apply (n : ℕ) (x : ZMod n) :
    zmodAddHom n x = ZMod.toRatAddCircle n x := by rfl
theorem zmodAddHom_injective (n : ℕ) [NeZero n] : Function.Injective (zmodAddHom n) :=
  ZMod.toRatAddCircle_injective n
theorem zmodAddHom_eq_zero_iff (n : ℕ) [NeZero n] (x : ZMod n) :
    zmodAddHom n x = 0 ↔ x = 0 := ZMod.toRatAddCircle_eq_zero n

/-- Isotropy is preserved by pushing forward along `zmodAddHom n`. -/
theorem isIsotropic_mapCodomain_zmodAddHom_iff (n : ℕ) [NeZero n]
    (X : GradedPremetricGroup.{u, v, 0} A (ZMod n)) (L : AddSubgroup X) :
    (mapCodomain (zmodAddHom n) X).IsIsotropic L ↔ X.IsIsotropic L :=
  isIsotropic_mapCodomain_iff_of_injective (zmodAddHom_injective n) X L

/-- Metabolicity is preserved by pushing forward along `zmodAddHom n`. -/
theorem isMetabolic_mapCodomain_zmodAddHom_iff (n : ℕ) [NeZero n]
    (X : GradedPremetricGroup.{u, v, 0} A (ZMod n)) :
    (mapCodomain (zmodAddHom n) X).IsMetabolic ↔ X.IsMetabolic :=
  isMetabolic_mapCodomain_iff_of_injective (zmodAddHom_injective n) X

/-- On purely degree-zero `ZMod n`-valued premetric groups, `GradedWittEquiv` is invariant
under pushing forward to `AddCircle (1 : ℚ)`. -/
theorem gradedWittEquiv_mapCodomain_zmodAddHom_iff (n : ℕ) [NeZero n]
    (σ : SyllepsisExponent A (ZMod n)) (σ' : SyllepsisExponent A (AddCircle (1 : ℚ)))
    (X : GradedPremetricGroup.{u, v, 0} A (ZMod n))
    (Y : GradedPremetricGroup.{t, v, 0} A (ZMod n)) (hX : X.grade = 0) (hY : Y.grade = 0) :
    GradedWittEquiv σ' (mapCodomain (zmodAddHom n) X) (mapCodomain (zmodAddHom n) Y) ↔
      GradedWittEquiv σ X Y := by
  have he : GradedIsometry
      (twistedProd σ' (mapCodomain (zmodAddHom n) X)
        (sOpposite σ' (mapCodomain (zmodAddHom n) Y)))
      (twistedProd (mapSyllepsis (zmodAddHom n) σ) (mapCodomain (zmodAddHom n) X)
        (sOpposite (mapSyllepsis (zmodAddHom n) σ) (mapCodomain (zmodAddHom n) Y))) :=
    { toAddEquiv := AddEquiv.refl _, map_grade' := fun _ ↦ rfl
      map_quadratic' := fun ⟨(x : X), (y : Y)⟩ ↦ by
        have hx : X.grade x = 0 := (DFunLike.congr_fun hX x).trans (AddMonoidHom.zero_apply x)
        have hy : Y.grade y = 0 := (DFunLike.congr_fun hY y).trans (AddMonoidHom.zero_apply y)
        change zmodAddHom n (X.quadratic x) +
              (-zmodAddHom n (Y.quadratic y) +
                3 • mapSyllepsis (zmodAddHom n) σ (Y.grade y) (Y.grade y)) +
              twistCross (mapSyllepsis (zmodAddHom n) σ) (X.grade x) (Y.grade y) =
            zmodAddHom n (X.quadratic x) +
              (-zmodAddHom n (Y.quadratic y) + 3 • σ' (Y.grade y) (Y.grade y)) +
              twistCross σ' (X.grade x) (Y.grade y)
        rw [hx, hy]; simp }
  rw [gradedWittEquiv_def, he.isMetabolic_iff, ← gradedWittEquiv_def,
    gradedWittEquiv_mapCodomain_iff_of_injective (zmodAddHom_injective n) σ X Y]

/-- Embed an ungraded `TauCeti.FiniteQuadraticModule` into `GradedPremetricGroup` with trivial
grading `PUnit`. -/
@[expose] def fromUngradedQuadraticMap (M : TauCeti.FiniteQuadraticModule.{u}) :
    GradedPremetricGroup.{u, 0, 0} PUnit (AddCircle (1 : ℚ)) :=
  GradedPremetricGroup.ofUngraded PUnit M.quadratic
@[simp] theorem fromUngradedQuadraticMap_grade (M : TauCeti.FiniteQuadraticModule.{u}) (x : M) :
    (fromUngradedQuadraticMap M).grade x = () := rfl
@[simp] theorem fromUngradedQuadraticMap_quadratic (M : TauCeti.FiniteQuadraticModule.{u})
    (x : M) : (fromUngradedQuadraticMap M).quadratic x = M.quadratic x := rfl
@[simp] theorem fromUngradedQuadraticMap_pairing (M : TauCeti.FiniteQuadraticModule.{u})
    (x y : M) :
    (fromUngradedQuadraticMap M).pairing x y = M.toFiniteBilinearModule.pairing x y := by
  change QuadraticMap.polar M.quadratic x y = _; exact M.polar_eq_pairing x y

/-- Forget the grading of an `AddCircle (1 : ℚ)`-valued graded premetric group to obtain a
`TauCeti.FiniteQuadraticModule`. -/
@[expose] def toFiniteQuadraticModule
    (X : GradedPremetricGroup.{u, v, 0} A (AddCircle (1 : ℚ))) :
    TauCeti.FiniteQuadraticModule.{u} :=
  TauCeti.FiniteQuadraticModule.ofQuadraticMap X.quadratic
@[simp] theorem toFiniteQuadraticModule_quadratic
    (X : GradedPremetricGroup.{u, v, 0} A (AddCircle (1 : ℚ))) (x : X) :
    (toFiniteQuadraticModule X).quadratic x = X.quadratic x := rfl
@[simp] theorem toFiniteQuadraticModule_pairing
    (X : GradedPremetricGroup.{u, v, 0} A (AddCircle (1 : ℚ))) (x y : X) :
    (toFiniteQuadraticModule X).toFiniteBilinearModule.pairing x y = X.pairing x y := by rfl
@[simp] theorem isIsotropic_toFiniteQuadraticModule_iff
    (X : GradedPremetricGroup.{u, v, 0} A (AddCircle (1 : ℚ))) (L : AddSubgroup X) :
    (toFiniteQuadraticModule X).IsIsotropic L ↔ X.IsIsotropic L :=
  (TauCeti.FiniteQuadraticModule.isIsotropic_def (toFiniteQuadraticModule X) (H := L)).trans
    (X.isIsotropic_def L).symm
@[simp] theorem isNondegenerate_toFiniteQuadraticModule_iff
    (X : GradedPremetricGroup.{u, v, 0} A (AddCircle (1 : ℚ))) :
    (toFiniteQuadraticModule X).IsNondegenerate ↔ X.IsMetric := by
  rw [TauCeti.FiniteQuadraticModule.IsNondegenerate,
    TauCeti.FiniteBilinearModule.isNondegenerate_iff_injective, GradedPremetricGroup.isMetric_def]
  refine ⟨fun h x hx ↦ h ?_, fun h x y hxy ↦ ?_⟩
  · ext (z : X); change X.pairing x z = X.pairing 0 z
    rw [hx z, LinearMap.map_zero, LinearMap.zero_apply]
  · let x' : X := x; let y' : X := y
    refine eq_of_sub_eq_zero (h (x' - y') fun z ↦ ?_)
    have hz : X.pairing x' z = X.pairing y' z := DFunLike.congr_fun hxy z
    rw [← sub_eq_zero, ← LinearMap.sub_apply, ← LinearMap.map_sub] at hz; exact hz
theorem isLagrangian_toFiniteQuadraticModule_iff_of_grade_eq_zero
    (X : GradedPremetricGroup.{u, v, 0} A (AddCircle (1 : ℚ))) (hX : X.grade = 0)
    (L : AddSubgroup X) : (toFiniteQuadraticModule X).IsLagrangian L ↔ X.IsLagrangian L := by
  have h1 := (toFiniteQuadraticModule X).isLagrangian_def L
  have h2 := (toFiniteQuadraticModule X).toFiniteBilinearModule.isLagrangian_def L
  have hL0 : L ≤ X.gradeZero := fun x _ ↦
    (DFunLike.congr_fun hX x).trans (AddMonoidHom.zero_apply x)
  have hcomp : (toFiniteQuadraticModule X).toFiniteBilinearModule.orthogonalComplement L =
      X.orthogonalComplement L := by
    ext (x : X)
    exact (TauCeti.FiniteBilinearModule.mem_orthogonalComplement_iff
      (toFiniteQuadraticModule X).toFiniteBilinearModule L x).trans
      (X.mem_orthogonalComplement_iff L x).symm
  rw [h1, h2, isIsotropic_toFiniteQuadraticModule_iff, hcomp, X.isLagrangian_def L]
  exact ⟨fun ⟨hiso, heq⟩ ↦ ⟨hL0, hiso, heq.symm⟩, fun ⟨_, hiso, heq⟩ ↦ ⟨hiso, heq.symm⟩⟩
theorem isMetabolic_toFiniteQuadraticModule_iff_of_grade_eq_zero
    (X : GradedPremetricGroup.{u, v, 0} A (AddCircle (1 : ℚ))) (hX : X.grade = 0) :
    (toFiniteQuadraticModule X).IsMetabolic ↔ X.IsMetabolic :=
  (TauCeti.FiniteQuadraticModule.isMetabolic_def _).trans
    ((exists_congr fun L ↦ isLagrangian_toFiniteQuadraticModule_iff_of_grade_eq_zero X hX L).trans
      X.isMetabolic_def.symm)

private def toFiniteQuadraticModuleIsometry (M : TauCeti.FiniteQuadraticModule.{u}) :
    TauCeti.FiniteQuadraticModule.Isometry (toFiniteQuadraticModule (fromUngradedQuadraticMap M))
      M where
  toLinearEquiv := LinearEquiv.refl ℤ M; map_app' _ := rfl

theorem isMetric_fromUngradedQuadraticMap_iff (M : TauCeti.FiniteQuadraticModule.{u}) :
    (fromUngradedQuadraticMap M).IsMetric ↔ M.IsNondegenerate :=
  (isNondegenerate_toFiniteQuadraticModule_iff _).symm.trans
    (toFiniteQuadraticModuleIsometry M).isNondegenerate_iff

private def twistedProdSOppositeToFiniteQuadraticModuleIsometry
    (σ : SyllepsisExponent A (AddCircle (1 : ℚ)))
    (X : GradedPremetricGroup.{u, v, 0} A (AddCircle (1 : ℚ)))
    (Y : GradedPremetricGroup.{t, v, 0} A (AddCircle (1 : ℚ)))
    (hX : X.grade = 0) (hY : Y.grade = 0) :
    TauCeti.FiniteQuadraticModule.Isometry
      (toFiniteQuadraticModule (twistedProd σ X (sOpposite σ Y)))
      ((toFiniteQuadraticModule X).prod (toFiniteQuadraticModule Y).neg) where
  toLinearEquiv := LinearEquiv.refl ℤ (X × Y)
  map_app' := fun ⟨(x : X), (y : Y)⟩ ↦ by
    have hx : X.grade x = 0 := (DFunLike.congr_fun hX x).trans (AddMonoidHom.zero_apply x)
    have hy : Y.grade y = 0 := (DFunLike.congr_fun hY y).trans (AddMonoidHom.zero_apply y)
    change X.quadratic x + -Y.quadratic y =
      X.quadratic x + (-Y.quadratic y + 3 • σ (Y.grade y) (Y.grade y)) +
        twistCross σ (X.grade x) (Y.grade y)
    rw [hx, hy]; simp

theorem gradedWittEquiv_iff_wittEquiv_of_grade_eq_zero
    (σ : SyllepsisExponent A (AddCircle (1 : ℚ)))
    (X : GradedPremetricGroup.{u, v, 0} A (AddCircle (1 : ℚ)))
    (Y : GradedPremetricGroup.{t, v, 0} A (AddCircle (1 : ℚ)))
    (hX : X.grade = 0) (hY : Y.grade = 0) :
    GradedWittEquiv σ X Y ↔ (toFiniteQuadraticModule X).WittEquiv (toFiniteQuadraticModule Y) := by
  have hprod : (twistedProd σ X (sOpposite σ Y)).grade = 0 := by
    ext ⟨(x : X), (y : Y)⟩; change X.grade x + Y.grade y = 0
    have hx : X.grade x = 0 := (DFunLike.congr_fun hX x).trans (AddMonoidHom.zero_apply x)
    have hy : Y.grade y = 0 := (DFunLike.congr_fun hY y).trans (AddMonoidHom.zero_apply y)
    rw [hx, hy, add_zero]
  rw [gradedWittEquiv_def, ← isMetabolic_toFiniteQuadraticModule_iff_of_grade_eq_zero _ hprod,
    (twistedProdSOppositeToFiniteQuadraticModuleIsometry σ X Y hX hY).isMetabolic_iff,
    TauCeti.FiniteQuadraticModule.wittEquiv_def]

/-- Graded Witt equivalence of ungraded `TauCeti.FiniteQuadraticModule`s coincides with
`TauCeti.FiniteQuadraticModule.WittEquiv`. -/
@[simp] theorem gradedWittEquiv_iff_wittEquiv (σ : SyllepsisExponent PUnit (AddCircle (1 : ℚ)))
    (M₁ : TauCeti.FiniteQuadraticModule.{u}) (M₂ : TauCeti.FiniteQuadraticModule.{t}) :
    GradedWittEquiv σ (fromUngradedQuadraticMap M₁) (fromUngradedQuadraticMap M₂) ↔
      M₁.WittEquiv M₂ := by
  have h₁ : (fromUngradedQuadraticMap M₁).grade = 0 := by ext
  have h₂ : (fromUngradedQuadraticMap M₂).grade = 0 := by ext
  rw [gradedWittEquiv_iff_wittEquiv_of_grade_eq_zero σ _ _ h₁ h₂]
  exact TauCeti.FiniteQuadraticModule.Isometry.wittEquiv_iff
    (toFiniteQuadraticModuleIsometry M₁) (toFiniteQuadraticModuleIsometry M₂)

/-- The Witt class in `TauCeti.FiniteQuadraticModule.WittGroup` associated to a metric
`AddCircle (1 : ℚ)`-valued graded premetric group via `toFiniteQuadraticModule`. -/
noncomputable def toWittClass (X : GradedPremetricGroup.{u, v, 0} A (AddCircle (1 : ℚ)))
    (hX : X.IsMetric) : TauCeti.FiniteQuadraticModule.WittGroup :=
  (toFiniteQuadraticModule X).wittClass ((isNondegenerate_toFiniteQuadraticModule_iff X).mpr hX)
theorem toWittClass_def (X : GradedPremetricGroup.{u, v, 0} A (AddCircle (1 : ℚ)))
    (hX : X.IsMetric) :
    toWittClass X hX = (toFiniteQuadraticModule X).wittClass
      ((isNondegenerate_toFiniteQuadraticModule_iff X).mpr hX) := by rfl

@[simp] theorem toWittClass_fromUngradedQuadraticMap (M : TauCeti.FiniteQuadraticModule.{u})
    (hM : M.IsNondegenerate) :
    toWittClass (fromUngradedQuadraticMap M)
        ((isMetric_fromUngradedQuadraticMap_iff M).mpr hM) = M.wittClass hM :=
  (toFiniteQuadraticModuleIsometry M).wittClass_eq _

@[simp] theorem toWittClass_zero :
    toWittClass (GradedPremetricGroup.zero A (AddCircle (1 : ℚ)))
      GradedPremetricGroup.isMetric_zero = 0 := by
  have : Subsingleton (toFiniteQuadraticModule (GradedPremetricGroup.zero A (AddCircle 1))) :=
    inferInstanceAs (Subsingleton PUnit)
  rw [toWittClass_def, (TauCeti.FiniteQuadraticModule.Isometry.ofSubsingleton :
    TauCeti.FiniteQuadraticModule.Isometry _ TauCeti.FiniteQuadraticModule.zero).wittClass_eq]
  exact TauCeti.FiniteQuadraticModule.wittClass_zero

/-- For purely grade-zero metric `AddCircle (1 : ℚ)`-valued groups, equality of Witt classes in
`TauCeti.FiniteQuadraticModule.WittGroup` coincides with `GradedWittEquiv`. -/
theorem wittClass_eq_iff_gradedWittEquiv (σ : SyllepsisExponent A (AddCircle (1 : ℚ)))
    (X : GradedPremetricGroup.{u, v, 0} A (AddCircle (1 : ℚ)))
    (Y : GradedPremetricGroup.{t, v, 0} A (AddCircle (1 : ℚ)))
    (hX : X.IsMetric) (hY : Y.IsMetric) (hXg : X.grade = 0) (hYg : Y.grade = 0) :
    toWittClass X hX = toWittClass Y hY ↔ GradedWittEquiv σ X Y := by
  rw [toWittClass_def, toWittClass_def, TauCeti.FiniteQuadraticModule.wittClass_eq_iff,
    ← gradedWittEquiv_iff_wittEquiv_of_grade_eq_zero σ X Y hXg hYg]

end Bridge

section Witnesses

private def semionWitnessSyllepsis : SyllepsisExponent (ZMod 2 × ZMod 2) (ZMod 4) where
  toFun x :=
    { toFun := fun y ↦ (2 : ZMod 4) * (x.1.val : ZMod 4) * (y.2.val : ZMod 4)
      map_zero' := by simp
      map_add' a b := (by decide : ∀ u v w : ZMod 2,
        (2 : ZMod 4) * (w.val : ZMod 4) * ((u + v).val : ZMod 4) =
          (2 : ZMod 4) * (w.val : ZMod 4) * (u.val : ZMod 4) +
            (2 : ZMod 4) * (w.val : ZMod 4) * (v.val : ZMod 4)) a.2 b.2 x.1 }
  map_zero' := by ext y; simp
  map_add' a b := by
    ext y; exact (by decide : ∀ u v w : ZMod 2,
      (2 : ZMod 4) * ((u + v).val : ZMod 4) * (w.val : ZMod 4) =
        (2 : ZMod 4) * (u.val : ZMod 4) * (w.val : ZMod 4) +
          (2 : ZMod 4) * (v.val : ZMod 4) * (w.val : ZMod 4)) a.1 b.1 y.2
private abbrev semionWitness : GradedPremetricGroup.{0, 0, 0} (ZMod 2 × ZMod 2) (ZMod 4) where
  carrier := ZMod 2; grade := (AddMonoidHom.id (ZMod 2)).prod (AddMonoidHom.id (ZMod 2))
  quadratic := 0
private theorem isSNondegenerate_semionWitness :
    IsSNondegenerate semionWitnessSyllepsis semionWitness := by
  intro u hu; rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) u with rfl | rfl
  · rfl
  · have h2 : (0 : ZMod 4) = 2 := by
      simpa only [show semionWitness.pairing 1 1 = 0 from rfl,
        show semionWitness.grade 1 = (1, 1) from rfl, twistCross_def,
        show semionWitnessSyllepsis (1, 1) (1, 1) = 2 from rfl,
        show (2 : ℕ) • (2 : ZMod 4) = 0 from rfl, add_zero] using hu 1
    exact False.elim ((by decide : (0 : ZMod 4) ≠ 2) h2)
/-- **Positive separation witness:** there exist a syllepsis exponent `σ` and a nontrivial graded
premetric group `c` whose bilinear pairing vanishes identically (`c.pairing = 0`), yet `c` is
`s`-nondegenerate and `GradedWittEquiv σ c c` holds. -/
theorem nontrivial_and_pairing_eq_zero_and_isSNondegenerate_zmodTwo :
    ∃ (c : GradedPremetricGroup.{0, 0, 0} (ZMod 2 × ZMod 2) (ZMod 4))
      (σ : SyllepsisExponent (ZMod 2 × ZMod 2) (ZMod 4)),
      Nontrivial c ∧ c.pairing = 0 ∧ IsSNondegenerate σ c ∧ GradedWittEquiv σ c c :=
  ⟨semionWitness, semionWitnessSyllepsis, inferInstanceAs (Nontrivial (ZMod 2)), rfl,
    isSNondegenerate_semionWitness, isSNondegenerate_semionWitness.gradedWittEquiv_refl⟩
private abbrev metricWitnessBilin : LinearMap.BilinMap ℤ (ZMod 3 × ZMod 3) (ZMod 3) :=
  LinearMap.mk₂ ℤ (fun (p q : ZMod 3 × ZMod 3) ↦ p.1 * q.2)
    (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ by simp [zsmul_eq_mul, mul_assoc])
    (fun _ _ _ ↦ mul_add _ _ _) (fun _ _ _ ↦ by simp [zsmul_eq_mul]; ring)
private abbrev metricWitness : GradedPremetricGroup.{0, 0, 0} (ZMod 3 × ZMod 3) (ZMod 3) where
  carrier := ZMod 3 × ZMod 3; grade := AddMonoidHom.id (ZMod 3 × ZMod 3)
  quadratic := LinearMap.BilinMap.toQuadraticMap metricWitnessBilin
private def metricWitnessSyllepsis : SyllepsisExponent (ZMod 3 × ZMod 3) (ZMod 3) where
  toFun x := (AddMonoidHom.mulLeft x.1).comp (AddMonoidHom.snd (ZMod 3) (ZMod 3))
  map_zero' := by ext y; simp
  map_add' _ _ := by ext y; simp [add_mul]
/-- **Metric vs. `s`-nondegeneracy separation witness:** on `ZMod 3 × ZMod 3` with
`Q(x, y) = x * y` and `σ((x₁, x₂), (y₁, y₂)) = x₁ * y₂`, the graded premetric group is metric
(`X.IsMetric`), yet fails `IsSNondegenerate σ X`. -/
theorem isMetric_and_not_isSNondegenerate_zmodThree :
    ∃ (X : GradedPremetricGroup.{0, 0, 0} (ZMod 3 × ZMod 3) (ZMod 3))
      (σ : SyllepsisExponent (ZMod 3 × ZMod 3) (ZMod 3)),
      X.IsMetric ∧ ¬ IsSNondegenerate σ X := by
  refine ⟨metricWitness, metricWitnessSyllepsis, ?_, ?_⟩
  · rintro ⟨x₁, x₂⟩ hx
    have h1 := hx (0, 1); have h2 := hx (1, 0)
    rw [GradedPremetricGroup.pairing_apply, LinearMap.BilinMap.polar_toQuadraticMap] at h1 h2
    change x₁ * (1 : ZMod 3) + (0 : ZMod 3) * x₂ = 0 at h1
    change x₁ * (0 : ZMod 3) + (1 : ZMod 3) * x₂ = 0 at h2
    simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add] at h1 h2
    exact Prod.ext h1 h2
  · intro hnd; have hu : ((1, 0) : ZMod 3 × ZMod 3) = 0 := hnd (1, 0) fun ⟨y₁, y₂⟩ ↦ by
      rw [GradedPremetricGroup.pairing_apply, LinearMap.BilinMap.polar_toQuadraticMap,
        twistCross_def]
      change (1 : ZMod 3) * y₂ + y₁ * 0 =
        metricWitnessSyllepsis (1, 0) (y₁, y₂) + 2 • metricWitnessSyllepsis (y₁, y₂) (1, 0)
      simp [metricWitnessSyllepsis]
    exact (by decide : ((1, 0) : ZMod 3 × ZMod 3) ≠ 0) hu
end Witnesses
end GradedWitt
