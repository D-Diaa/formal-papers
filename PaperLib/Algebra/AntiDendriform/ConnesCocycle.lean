module

public import PaperLib.Algebra.AntiDendriform.AssocMatchedPair
public import PaperLib.Algebra.AntiDendriform.Basic
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Commutative Connes Cocycles, Compatible Anti-Dendriform Structures, and Double Constructions

This module develops the relationship between commutative Connes cocycles on non-unital
associative algebras and compatible anti-dendriform algebra structures, together with the double
construction on `A₁ × Module.Dual R A₁`.

Over an arbitrary commutative ring `R`, we define the Connes-compatibility relation
`NonUnitalAlgebra.IsConnesCompatible ω succ prec` characterized by
`ω (succ x y) z = -ω y (z * x)` and `ω (prec x y) z = -ω x (y * z)`.
Whenever `ω` is left-separating (`LinearMap.SeparatingLeft ω`, equivalently `LinearMap.ker ω = ⊥`)
and `2` is torsion-free on `R` (`∀ r : R, 2 • r = 0 → r = 0`), any Connes-compatible pair
`(succ, prec)` for a commutative Connes cocycle `ω` is unique, `R`-bilinear, satisfies the product
splitting `succ x y + prec x y = x * y`, and satisfies all `AntiDendriformRing` and
`AntiDendriformModule R` axioms. When `ω` is strongly nondegenerate (`e : A ≃ₗ[R] Module.Dual R A`
representing `ω`, including the finite-dimensional field case with `LinearMap.ker ω = ⊥`), we
construct the explicit operations `connesSucc` and `connesPrec` and bundle the resulting
anti-dendriform algebra structure.

We also formalize the canonical hyperbolic symmetric pairing `NonUnitalAlgebra.doublePairing` on
`A₁ × Module.Dual R A₁`, prove its symmetry, isotropy on both factors, and strong nondegeneracy
(`NonUnitalAlgebra.doublePairingEquiv`) for finitely generated free `R`-modules, define
`NonUnitalAlgebra.IsDoubleConnesConstruction` (via `NonUnitalAlgebra.BilinAlg`), and prove that a
double construction induces a unique compatible anti-dendriform structure in which `A₁ × {0}` and
`{0} × A₁*` are anti-dendriform subalgebras whose total associative products agree with the given
products on `A₁` and `A₁*`. Finally, we provide nontrivial non-abelian positive and negative
witnesses over `ℚ` and a characteristic-`2` counterexample over `ZMod 2` demonstrating sharpness of
`char ≠ 2`.

## Main declarations

- `NonUnitalAlgebra.IsConnesCompatible`, `NonUnitalAlgebra.isConnesCompatible_def`,
  `NonUnitalAlgebra.isConnesCompatible_iff`: relational compatibility between `ω` and
  `(succ, prec)`.
- `NonUnitalAlgebra.IsConnesCompatible.unique_of_separatingLeft`,
  `NonUnitalAlgebra.IsConnesCompatible.succ_add_prec_eq_mul`,
  `NonUnitalAlgebra.IsConnesCompatible.antiDendriformRing`,
  `NonUnitalAlgebra.IsConnesCompatible.antiDendriformModule`: uniqueness, total-product splitting,
  and anti-dendriform axioms from a left-separating commutative Connes cocycle.
- `NonUnitalAlgebra.connesSucc`, `NonUnitalAlgebra.connesPrec`,
  `NonUnitalAlgebra.antiDendriformRingOfConnesEquiv`,
  `NonUnitalAlgebra.antiDendriformModuleOfConnesEquiv`,
  `NonUnitalAlgebra.antiDendriformRingOfConnesFiniteDimensional`,
  `NonUnitalAlgebra.antiDendriformModuleOfConnesFiniteDimensional`: explicit compatible
  anti-dendriform structures from strongly nondegenerate or finite-dimensional cocycles.
- `NonUnitalAlgebra.doublePairing`, `NonUnitalAlgebra.doublePairingEquiv`,
  `NonUnitalAlgebra.BilinAlg`, `NonUnitalAlgebra.IsDoubleConnesConstruction`,
  `NonUnitalAlgebra.IsDoubleConnesConstruction.antiDendriformRing`,
  `NonUnitalAlgebra.IsDoubleConnesConstruction.antiDendriformModule`,
  `NonUnitalAlgebra.IsDoubleConnesConstruction.fst_isAntiDendriformSubalgebra`,
  `NonUnitalAlgebra.IsDoubleConnesConstruction.snd_isAntiDendriformSubalgebra`,
  `NonUnitalAlgebra.IsDoubleConnesConstruction.unique_connesCompatible`: canonical pairing,
  strong nondegeneracy equivalence, and double construction proposition.
- `NonUnitalAlgebra.TwoStepRat`, `NonUnitalAlgebra.twoStepDoubleMul`,
  `NonUnitalAlgebra.isDoubleConnesConstruction_twoStepDoubleMul`,
  `NonUnitalAlgebra.CharTwoCounterexample`,
  `NonUnitalAlgebra.CharTwoCounterexample.not_antiDendriform_of_charTwo`: nontrivial non-abelian
  double construction over `ℚ` and sharp characteristic-`2` counterexample over `ZMod 2`.
-/

@[expose] public section

namespace NonUnitalAlgebra

/-! ### 1. Relational Connes Compatibility and General Uniqueness / Anti-Dendriform Laws -/

section Relational

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]

/-- Two binary operations `succ, prec : A → A → A` on a non-unital `R`-algebra `A` are
*Connes-compatible* with an `R`-bilinear form `ω : A →ₗ[R] A →ₗ[R] R` if
`ω (succ x y) z = -ω y (z * x)` and `ω (prec x y) z = -ω x (y * z)` for all `x, y, z : A`. -/
def IsConnesCompatible (ω : A →ₗ[R] A →ₗ[R] R) (succ prec : A → A → A) : Prop :=
  (∀ x y z : A, ω (succ x y) z = -ω y (z * x)) ∧
  (∀ x y z : A, ω (prec x y) z = -ω x (y * z))

/-- Definitional formula for `NonUnitalAlgebra.IsConnesCompatible`. -/
theorem isConnesCompatible_def (ω : A →ₗ[R] A →ₗ[R] R) (succ prec : A → A → A) :
    IsConnesCompatible ω succ prec =
      ((∀ x y z : A, ω (succ x y) z = -ω y (z * x)) ∧
       (∀ x y z : A, ω (prec x y) z = -ω x (y * z))) := rfl

/-- Characterization of `NonUnitalAlgebra.IsConnesCompatible`. -/
@[simp, grind =]
theorem isConnesCompatible_iff {ω : A →ₗ[R] A →ₗ[R] R} {succ prec : A → A → A} :
    IsConnesCompatible ω succ prec ↔
      (∀ x y z : A, ω (succ x y) z = -ω y (z * x)) ∧
      (∀ x y z : A, ω (prec x y) z = -ω x (y * z)) := Iff.rfl

/-- Pairing identity `ω (succ x y) z = -ω y (z * x)` for a Connes-compatible pair. -/
theorem IsConnesCompatible.omega_succ {ω : A →ₗ[R] A →ₗ[R] R} {succ prec : A → A → A}
    (h : IsConnesCompatible ω succ prec) (x y z : A) :
    ω (succ x y) z = -ω y (z * x) := h.1 x y z

/-- Pairing identity `ω (prec x y) z = -ω x (y * z)` for a Connes-compatible pair. -/
theorem IsConnesCompatible.omega_prec {ω : A →ₗ[R] A →ₗ[R] R} {succ prec : A → A → A}
    (h : IsConnesCompatible ω succ prec) (x y z : A) :
    ω (prec x y) z = -ω x (y * z) := h.2 x y z

/-- The zero operations `(0, 0)` are Connes-compatible with the zero bilinear form. -/
theorem isConnesCompatible_zero :
    IsConnesCompatible (0 : A →ₗ[R] A →ₗ[R] R) (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

private theorem eq_of_separatingLeft_aux {M : Type*} [AddCommGroup M] [Module R M]
    {ω : M →ₗ[R] M →ₗ[R] R} (hsep : ω.SeparatingLeft) {u v : M}
    (h : ∀ z : M, ω u z = ω v z) : u = v :=
  sub_eq_zero.mp <| hsep (u - v) fun z ↦ by simp [map_sub, h z]

/-- Any bilinear form represented by a linear equivalence `e : M ≃ₗ[R] Module.Dual R M` is
left-separating. -/
theorem separatingLeft_of_equiv_dual {M : Type*} [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] Module.Dual R M) {ω : M →ₗ[R] M →ₗ[R] R}
    (he : ∀ x y : M, ω x y = e x y) :
    ω.SeparatingLeft := fun u hu ↦
  e.injective <| by rw [map_zero]; ext z; rw [← he u z, hu z, LinearMap.zero_apply]

/-- If `ω` is left-separating (`∀ u, (∀ z, ω u z = 0) → u = 0`), then any pair `(succ, prec)`
satisfying `IsConnesCompatible ω succ prec` is unique. -/
theorem IsConnesCompatible.unique_of_separatingLeft {ω : A →ₗ[R] A →ₗ[R] R}
    (hsep : ω.SeparatingLeft) {succ₁ prec₁ succ₂ prec₂ : A → A → A}
    (h₁ : IsConnesCompatible ω succ₁ prec₁) (h₂ : IsConnesCompatible ω succ₂ prec₂) :
    succ₁ = succ₂ ∧ prec₁ = prec₂ :=
  ⟨funext₂ fun x y ↦ eq_of_separatingLeft_aux hsep fun z ↦ by rw [h₁.omega_succ, h₂.omega_succ],
   funext₂ fun x y ↦ eq_of_separatingLeft_aux hsep fun z ↦ by rw [h₁.omega_prec, h₂.omega_prec]⟩

/-- Uniqueness of Connes-compatible `(succ, prec)` formulated via `LinearMap.ker ω = ⊥`. -/
theorem IsConnesCompatible.unique_of_ker_eq_bot {ω : A →ₗ[R] A →ₗ[R] R}
    (hker : LinearMap.ker ω = ⊥) {succ₁ prec₁ succ₂ prec₂ : A → A → A}
    (h₁ : IsConnesCompatible ω succ₁ prec₁) (h₂ : IsConnesCompatible ω succ₂ prec₂) :
    succ₁ = succ₂ ∧ prec₁ = prec₂ :=
  h₁.unique_of_separatingLeft (LinearMap.separatingLeft_iff_ker_eq_bot.mpr hker) h₂

/-- Left additivity of `succ` for a Connes-compatible pair under `ω.SeparatingLeft`. -/
theorem IsConnesCompatible.add_succ {ω : A →ₗ[R] A →ₗ[R] R} (hsep : ω.SeparatingLeft)
    {succ prec : A → A → A} (h : IsConnesCompatible ω succ prec) (x y z : A) :
    succ (x + y) z = succ x z + succ y z :=
  eq_of_separatingLeft_aux hsep fun w ↦ by
    simp only [map_add, LinearMap.add_apply, h.omega_succ, mul_add]; abel

/-- Right additivity of `succ` for a Connes-compatible pair under `ω.SeparatingLeft`. -/
theorem IsConnesCompatible.succ_add {ω : A →ₗ[R] A →ₗ[R] R} (hsep : ω.SeparatingLeft)
    {succ prec : A → A → A} (h : IsConnesCompatible ω succ prec) (x y z : A) :
    succ x (y + z) = succ x y + succ x z :=
  eq_of_separatingLeft_aux hsep fun w ↦ by
    simp only [map_add, LinearMap.add_apply, h.omega_succ]; abel

/-- Left additivity of `prec` for a Connes-compatible pair under `ω.SeparatingLeft`. -/
theorem IsConnesCompatible.add_prec {ω : A →ₗ[R] A →ₗ[R] R} (hsep : ω.SeparatingLeft)
    {succ prec : A → A → A} (h : IsConnesCompatible ω succ prec) (x y z : A) :
    prec (x + y) z = prec x z + prec y z :=
  eq_of_separatingLeft_aux hsep fun w ↦ by
    simp only [map_add, LinearMap.add_apply, h.omega_prec]; abel

/-- Right additivity of `prec` for a Connes-compatible pair under `ω.SeparatingLeft`. -/
theorem IsConnesCompatible.prec_add {ω : A →ₗ[R] A →ₗ[R] R} (hsep : ω.SeparatingLeft)
    {succ prec : A → A → A} (h : IsConnesCompatible ω succ prec) (x y z : A) :
    prec x (y + z) = prec x y + prec x z :=
  eq_of_separatingLeft_aux hsep fun w ↦ by
    simp only [map_add, LinearMap.add_apply, h.omega_prec, add_mul]; abel

/-- Left `R`-linearity of `succ` for a Connes-compatible pair under `ω.SeparatingLeft`. -/
theorem IsConnesCompatible.smul_succ [SMulCommClass R A A] {ω : A →ₗ[R] A →ₗ[R] R}
    (hsep : ω.SeparatingLeft) {succ prec : A → A → A} (h : IsConnesCompatible ω succ prec)
    (r : R) (x y : A) :
    succ (r • x) y = r • succ x y :=
  eq_of_separatingLeft_aux hsep fun w ↦ by
    simp only [map_smul, LinearMap.smul_apply, h.omega_succ, mul_smul_comm, smul_neg]

/-- Right `R`-linearity of `succ` for a Connes-compatible pair under `ω.SeparatingLeft`. -/
theorem IsConnesCompatible.succ_smul {ω : A →ₗ[R] A →ₗ[R] R} (hsep : ω.SeparatingLeft)
    {succ prec : A → A → A} (h : IsConnesCompatible ω succ prec) (r : R) (x y : A) :
    succ x (r • y) = r • succ x y :=
  eq_of_separatingLeft_aux hsep fun w ↦ by
    simp only [map_smul, LinearMap.smul_apply, h.omega_succ, smul_neg]

/-- Left `R`-linearity of `prec` for a Connes-compatible pair under `ω.SeparatingLeft`. -/
theorem IsConnesCompatible.smul_prec {ω : A →ₗ[R] A →ₗ[R] R} (hsep : ω.SeparatingLeft)
    {succ prec : A → A → A} (h : IsConnesCompatible ω succ prec) (r : R) (x y : A) :
    prec (r • x) y = r • prec x y :=
  eq_of_separatingLeft_aux hsep fun w ↦ by
    simp only [map_smul, LinearMap.smul_apply, h.omega_prec, smul_neg]

/-- Right `R`-linearity of `prec` for a Connes-compatible pair under `ω.SeparatingLeft`. -/
theorem IsConnesCompatible.prec_smul [IsScalarTower R A A] {ω : A →ₗ[R] A →ₗ[R] R}
    (hsep : ω.SeparatingLeft) {succ prec : A → A → A} (h : IsConnesCompatible ω succ prec)
    (r : R) (x y : A) :
    prec x (r • y) = r • prec x y :=
  eq_of_separatingLeft_aux hsep fun w ↦ by
    simp only [map_smul, LinearMap.smul_apply, h.omega_prec, smul_mul_assoc, smul_neg]

/-- Total-product splitting `succ x y + prec x y = x * y` for any Connes-compatible pair
associated to a left-separating commutative Connes cocycle `ω` (characteristic-free). -/
theorem IsConnesCompatible.succ_add_prec_eq_mul {ω : A →ₗ[R] A →ₗ[R] R}
    (hω : IsCommConnesCocycle ω) (hsep : ω.SeparatingLeft) {succ prec : A → A → A}
    (h : IsConnesCompatible ω succ prec) (x y : A) :
    succ x y + prec x y = x * y := by
  refine eq_of_separatingLeft_aux hsep fun z ↦ ?_
  rw [map_add, LinearMap.add_apply, h.omega_succ, h.omega_prec,
    hω.symm y (z * x), hω.symm x (y * z)]
  apply eq_of_sub_eq_zero
  have hsum : -ω (z * x) y + -ω (y * z) x - ω (x * y) z =
      -(ω (x * y) z + ω (y * z) x + ω (z * x) y) := by abel
  rw [hsum, hω.cocycle x y z, neg_zero]

/-- Axiom `(A2)` (`prec (succ x y) z = succ x (prec y z)`) holds characteristic-free for any
Connes-compatible pair associated to a left-separating bilinear form `ω` on an associative
algebra. -/
theorem IsConnesCompatible.succ_prec {ω : A →ₗ[R] A →ₗ[R] R} (hsep : ω.SeparatingLeft)
    {succ prec : A → A → A} (h : IsConnesCompatible ω succ prec) (x y z : A) :
    prec (succ x y) z = succ x (prec y z) :=
  eq_of_separatingLeft_aux hsep fun w ↦ by
    rw [h.omega_prec, h.omega_succ, neg_neg, h.omega_succ, h.omega_prec, neg_neg, mul_assoc]

/-- Exact four-fold cyclic identity `ω (z * w * x) y = ω (x * y * z) w` when `2` is torsion-free
on `R` (`∀ r : R, 2 • r = 0 → r = 0`). -/
theorem IsCommConnesCocycle.cocycle_four_of_two_smul_eq_zero {ω : A →ₗ[R] A →ₗ[R] R}
    (hω : IsCommConnesCocycle ω) (htwo : ∀ r : R, 2 • r = 0 → r = 0) (x y z w : A) :
    ω (z * w * x) y = ω (x * y * z) w :=
  sub_eq_zero.mp <| htwo _ <| by rw [smul_sub, hω.two_nsmul_cocycle_four x y z w, sub_self]

/-- First `(A1)` identity `succ x (succ y z) = -succ (prec x y + succ x y) z` for a
Connes-compatible pair when `ω` is left-separating (characteristic-free). -/
theorem IsConnesCompatible.succ_succ {ω : A →ₗ[R] A →ₗ[R] R} (hω : IsCommConnesCocycle ω)
    (hsep : ω.SeparatingLeft) {succ prec : A → A → A} (h : IsConnesCompatible ω succ prec)
    (x y z : A) :
    succ x (succ y z) = -succ (prec x y + succ x y) z := by
  rw [add_comm, h.succ_add_prec_eq_mul hω hsep]
  refine eq_of_separatingLeft_aux hsep fun w ↦ ?_
  rw [h.omega_succ, h.omega_succ, neg_neg, map_neg, LinearMap.neg_apply, h.omega_succ, neg_neg,
    mul_assoc]

/-- Second `(A1)` identity `succ x (succ y z) = -prec x (prec y z + succ y z)` for a
Connes-compatible pair when `ω` is left-separating and `2` is torsion-free on `R`. -/
theorem IsConnesCompatible.succ_eq_neg_prec_dot {ω : A →ₗ[R] A →ₗ[R] R}
    (hω : IsCommConnesCocycle ω) (hsep : ω.SeparatingLeft) (htwo : ∀ r : R, 2 • r = 0 → r = 0)
    {succ prec : A → A → A} (h : IsConnesCompatible ω succ prec) (x y z : A) :
    succ x (succ y z) = -prec x (prec y z + succ y z) := by
  rw [add_comm, h.succ_add_prec_eq_mul hω hsep]
  refine eq_of_separatingLeft_aux hsep fun w ↦ ?_
  rw [h.omega_succ, h.omega_succ, neg_neg, map_neg, LinearMap.neg_apply, h.omega_prec, neg_neg,
    hω.symm z (w * x * y), hω.symm x (y * z * w)]
  exact hω.cocycle_four_of_two_smul_eq_zero htwo y z w x

/-- Third `(A1)` identity `succ x (succ y z) = prec (prec x y) z` for a Connes-compatible pair
when `ω` is left-separating and `2` is torsion-free on `R`. -/
theorem IsConnesCompatible.prec_prec {ω : A →ₗ[R] A →ₗ[R] R}
    (hω : IsCommConnesCocycle ω) (hsep : ω.SeparatingLeft) (htwo : ∀ r : R, 2 • r = 0 → r = 0)
    {succ prec : A → A → A} (h : IsConnesCompatible ω succ prec) (x y z : A) :
    succ x (succ y z) = prec (prec x y) z :=
  eq_of_separatingLeft_aux hsep fun w ↦ by
    rw [h.omega_succ, h.omega_succ, neg_neg, h.omega_prec, h.omega_prec, neg_neg,
      hω.symm z (w * x * y), hω.symm x (y * (z * w)), ← mul_assoc y z w]
    exact hω.cocycle_four_of_two_smul_eq_zero htwo y z w x

/-- Any Connes-compatible pair `(succ, prec)` for a left-separating commutative Connes cocycle `ω`
over a commutative ring `R` with `∀ r : R, 2 • r = 0 → r = 0` equips `A` with an
`AntiDendriformRing` structure whose total product `dot x y` equals `x * y`. -/
@[implicit_reducible]
def IsConnesCompatible.antiDendriformRing {ω : A →ₗ[R] A →ₗ[R] R}
    (hω : IsCommConnesCocycle ω) (hsep : ω.SeparatingLeft) (htwo : ∀ r : R, 2 • r = 0 → r = 0)
    {succ prec : A → A → A} (h : IsConnesCompatible ω succ prec) :
    AntiDendriformRing A where
  prec := prec
  succ := succ
  add_prec := h.add_prec hsep
  prec_add := h.prec_add hsep
  add_succ := h.add_succ hsep
  succ_add := h.succ_add hsep
  succ_succ := h.succ_succ hω hsep
  succ_eq_neg_prec_dot := h.succ_eq_neg_prec_dot hω hsep htwo
  prec_prec := h.prec_prec hω hsep htwo
  succ_prec := h.succ_prec hsep

/-- Total multiplication `dot` of `IsConnesCompatible.antiDendriformRing` equals `x * y`. -/
theorem IsConnesCompatible.antiDendriformRing_dot {ω : A →ₗ[R] A →ₗ[R] R}
    (hω : IsCommConnesCocycle ω) (hsep : ω.SeparatingLeft) (htwo : ∀ r : R, 2 • r = 0 → r = 0)
    {succ prec : A → A → A} (h : IsConnesCompatible ω succ prec) (x y : A) :
    @AntiDendriformRing.dot A (h.antiDendriformRing hω hsep htwo) x y = x * y := by
  let _ := h.antiDendriformRing hω hsep htwo
  rw [AntiDendriformRing.dot_def]
  exact h.succ_add_prec_eq_mul hω hsep x y

/-- Any Connes-compatible pair `(succ, prec)` for a left-separating commutative Connes cocycle `ω`
on a non-unital `R`-algebra `A` with `∀ r : R, 2 • r = 0 → r = 0` equips `A` with an
`AntiDendriformModule R` structure. -/
@[implicit_reducible]
def IsConnesCompatible.antiDendriformModule [IsScalarTower R A A] [SMulCommClass R A A]
    {ω : A →ₗ[R] A →ₗ[R] R} (hω : IsCommConnesCocycle ω) (hsep : ω.SeparatingLeft)
    (htwo : ∀ r : R, 2 • r = 0 → r = 0) {succ prec : A → A → A}
    (h : IsConnesCompatible ω succ prec) :
    @AntiDendriformModule R A _ (h.antiDendriformRing hω hsep htwo) :=
  let _ := h.antiDendriformRing hω hsep htwo
  { toModule := inferInstance
    smul_prec := h.smul_prec hsep
    prec_smul := h.prec_smul hsep
    smul_succ := h.smul_succ hsep
    succ_smul := h.succ_smul hsep }

/-- Helper supplying `2 • r = 0 → r = 0` whenever `[Invertible (2 : R)]`. -/
theorem two_smul_eq_zero_imp_of_invertible [Invertible (2 : R)] (r : R) (hr : 2 • r = 0) :
    r = 0 := by
  have hmul : (2 : R) * r = 0 := by simpa [two_nsmul, two_mul] using hr
  calc
    r = ⅟(2 : R) * ((2 : R) * r) := by rw [← mul_assoc, invOf_mul_self, one_mul]
    _ = 0 := by rw [hmul, mul_zero]

/-- Helper supplying `2 • r = 0 → r = 0` whenever `IsUnit (2 : R)`. -/
theorem two_smul_eq_zero_imp_of_isUnit (hu : IsUnit (2 : R)) (r : R) (hr : 2 • r = 0) :
    r = 0 := by
  let _ : Invertible (2 : R) := hu.invertible
  exact two_smul_eq_zero_imp_of_invertible r hr

/-- Helper supplying `2 • r = 0 → r = 0` whenever `[IsCancelMulZero R]` and `[NeZero (2 : R)]`
(for example `[IsDomain R] [CharZero R]`, such as `ℤ`). -/
theorem two_smul_eq_zero_imp_of_isCancelMulZero [IsCancelMulZero R] [NeZero (2 : R)]
    (r : R) (hr : 2 • r = 0) : r = 0 := by
  have hmul : (2 : R) * r = 0 := by simpa [two_nsmul, two_mul] using hr
  exact (mul_eq_zero.mp hmul).resolve_left (NeZero.ne (2 : R))

end Relational

/-! ### 2. Explicit Construction from Strongly Nondegenerate / Finite-Dimensional Cocycles -/

section StronglyNondegenerate

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Explicit right anti-dendriform operation `x ≻ y` induced by a linear equivalence
`e : A ≃ₗ[R] Module.Dual R A` via `e (connesSucc e x y) z = -e y (z * x)`. -/
def connesSucc (e : A ≃ₗ[R] Module.Dual R A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ e.symm (-(e y ∘ₗ regRightMul R A x)))
    (fun x₁ x₂ y ↦ by
      rw [← map_add]; congr 1; ext z
      simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply,
        map_add, regRightMul_apply]; abel)
    (fun r x y ↦ by
      rw [← map_smul]; congr 1; ext z
      simp only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        map_smul, regRightMul_apply, smul_neg])
    (fun x y₁ y₂ ↦ by
      rw [← map_add]; congr 1; ext z
      simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply,
        map_add, regRightMul_apply]; abel)
    (fun r x y ↦ by
      rw [← map_smul]; congr 1; ext z
      simp only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        map_smul, regRightMul_apply, smul_neg])

/-- Definitional formula for `NonUnitalAlgebra.connesSucc`. -/
theorem connesSucc_def (e : A ≃ₗ[R] Module.Dual R A) (x y : A) :
    connesSucc e x y = e.symm (-(e y ∘ₗ regRightMul R A x)) := rfl

/-- Pairing characterization `e (connesSucc e x y) z = -e y (z * x)`. -/
@[simp, grind =]
theorem apply_connesSucc (e : A ≃ₗ[R] Module.Dual R A) (x y z : A) :
    e (connesSucc e x y) z = -e y (z * x) := by
  simp [connesSucc_def]

/-- Explicit left anti-dendriform operation `x ≺ y` induced by a linear equivalence
`e : A ≃ₗ[R] Module.Dual R A` via `e (connesPrec e x y) z = -e x (y * z)`. -/
def connesPrec (e : A ≃ₗ[R] Module.Dual R A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ e.symm (-(e x ∘ₗ regLeftMul R A y)))
    (fun x₁ x₂ y ↦ by
      rw [← map_add]; congr 1; ext z
      simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply,
        map_add, regLeftMul_apply]; abel)
    (fun r x y ↦ by
      rw [← map_smul]; congr 1; ext z
      simp only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        map_smul, regLeftMul_apply, smul_neg])
    (fun x y₁ y₂ ↦ by
      rw [← map_add]; congr 1; ext z
      simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply,
        map_add, regLeftMul_apply]; abel)
    (fun r x y ↦ by
      rw [← map_smul]; congr 1; ext z
      simp only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        map_smul, regLeftMul_apply, smul_neg])

/-- Definitional formula for `NonUnitalAlgebra.connesPrec`. -/
theorem connesPrec_def (e : A ≃ₗ[R] Module.Dual R A) (x y : A) :
    connesPrec e x y = e.symm (-(e x ∘ₗ regLeftMul R A y)) := rfl

/-- Pairing characterization `e (connesPrec e x y) z = -e x (y * z)`. -/
@[simp, grind =]
theorem apply_connesPrec (e : A ≃ₗ[R] Module.Dual R A) (x y z : A) :
    e (connesPrec e x y) z = -e x (y * z) := by
  simp [connesPrec_def]

/-- The explicit operations `(connesSucc e, connesPrec e)` are Connes-compatible with any `ω`
satisfying `∀ x y, ω x y = e x y`. -/
theorem isConnesCompatible_connesSucc_connesPrec (e : A ≃ₗ[R] Module.Dual R A)
    {ω : A →ₗ[R] A →ₗ[R] R} (he : ∀ x y : A, ω x y = e x y) :
    IsConnesCompatible ω (fun x y ↦ connesSucc e x y) (fun x y ↦ connesPrec e x y) :=
  ⟨fun x y z ↦ by rw [he, apply_connesSucc, he],
   fun x y z ↦ by rw [he, apply_connesPrec, he]⟩

/-- Explicit `AntiDendriformRing` structure on `A` induced by a strongly nondegenerate commutative
Connes cocycle `ω` represented by `e : A ≃ₗ[R] Module.Dual R A` when
`∀ r : R, 2 • r = 0 → r = 0`. -/
@[implicit_reducible]
def antiDendriformRingOfConnesEquiv (e : A ≃ₗ[R] Module.Dual R A)
    {ω : A →ₗ[R] A →ₗ[R] R} (he : ∀ x y : A, ω x y = e x y)
    (hω : IsCommConnesCocycle ω) (htwo : ∀ r : R, 2 • r = 0 → r = 0) :
    AntiDendriformRing A :=
  (isConnesCompatible_connesSucc_connesPrec e he).antiDendriformRing
    hω (separatingLeft_of_equiv_dual e he) htwo

/-- Explicit `AntiDendriformModule R` structure on `A` induced by a strongly nondegenerate
commutative Connes cocycle `ω` represented by `e : A ≃ₗ[R] Module.Dual R A` when
`∀ r : R, 2 • r = 0 → r = 0`. -/
@[implicit_reducible]
def antiDendriformModuleOfConnesEquiv (e : A ≃ₗ[R] Module.Dual R A)
    {ω : A →ₗ[R] A →ₗ[R] R} (he : ∀ x y : A, ω x y = e x y)
    (hω : IsCommConnesCocycle ω) (htwo : ∀ r : R, 2 • r = 0 → r = 0) :
    @AntiDendriformModule R A _ (antiDendriformRingOfConnesEquiv e he hω htwo) :=
  (isConnesCompatible_connesSucc_connesPrec e he).antiDendriformModule
    hω (separatingLeft_of_equiv_dual e he) htwo

/-- In `antiDendriformRingOfConnesEquiv`, `succ` agrees definitionally with `connesSucc e`. -/
theorem antiDendriformRingOfConnesEquiv_succ (e : A ≃ₗ[R] Module.Dual R A)
    {ω : A →ₗ[R] A →ₗ[R] R} (he : ∀ x y : A, ω x y = e x y)
    (hω : IsCommConnesCocycle ω) (htwo : ∀ r : R, 2 • r = 0 → r = 0) (x y : A) :
    @AntiDendriformRing.succ A (antiDendriformRingOfConnesEquiv e he hω htwo) x y =
      connesSucc e x y := rfl

/-- In `antiDendriformRingOfConnesEquiv`, `prec` agrees definitionally with `connesPrec e`. -/
theorem antiDendriformRingOfConnesEquiv_prec (e : A ≃ₗ[R] Module.Dual R A)
    {ω : A →ₗ[R] A →ₗ[R] R} (he : ∀ x y : A, ω x y = e x y)
    (hω : IsCommConnesCocycle ω) (htwo : ∀ r : R, 2 • r = 0 → r = 0) (x y : A) :
    @AntiDendriformRing.prec A (antiDendriformRingOfConnesEquiv e he hω htwo) x y =
      connesPrec e x y := rfl

/-- In `antiDendriformRingOfConnesEquiv`, the total associative product `dot x y` equals `x * y`. -/
theorem antiDendriformRingOfConnesEquiv_dot (e : A ≃ₗ[R] Module.Dual R A)
    {ω : A →ₗ[R] A →ₗ[R] R} (he : ∀ x y : A, ω x y = e x y)
    (hω : IsCommConnesCocycle ω) (htwo : ∀ r : R, 2 • r = 0 → r = 0) (x y : A) :
    @AntiDendriformRing.dot A (antiDendriformRingOfConnesEquiv e he hω htwo) x y = x * y :=
  (isConnesCompatible_connesSucc_connesPrec e he).antiDendriformRing_dot
    hω (separatingLeft_of_equiv_dual e he) htwo x y

end StronglyNondegenerate

section FiniteDimensionalField

/-- Over a field `k`, any bilinear form `ω` with `LinearMap.ker ω = ⊥` on a finite-dimensional
space `A` induces a `k`-linear equivalence `A ≃ₗ[k] Module.Dual k A`. -/
noncomputable def connesDualEquivOfKerEqBot {k A : Type*} [Field k] [AddCommGroup A] [Module k A]
    [FiniteDimensional k A] {ω : A →ₗ[k] A →ₗ[k] k} (hker : LinearMap.ker ω = ⊥) :
    A ≃ₗ[k] Module.Dual k A :=
  ω.linearEquivOfInjective (LinearMap.ker_eq_bot.mp hker) Subspace.dual_finrank_eq.symm

@[simp, grind =]
theorem connesDualEquivOfKerEqBot_apply {k A : Type*} [Field k] [AddCommGroup A] [Module k A]
    [FiniteDimensional k A] {ω : A →ₗ[k] A →ₗ[k] k} (hker : LinearMap.ker ω = ⊥) (x y : A) :
    connesDualEquivOfKerEqBot hker x y = ω x y := rfl

variable {k A : Type*} [Field k] [NeZero (2 : k)] [NonUnitalRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A] [FiniteDimensional k A]

/-- Over `[Field k] [NeZero (2 : k)] [FiniteDimensional k A]`, any commutative Connes cocycle `ω`
with `LinearMap.ker ω = ⊥` equips `A` with a unique compatible `AntiDendriformRing` structure. -/
@[implicit_reducible]
noncomputable def antiDendriformRingOfConnesFiniteDimensional {ω : A →ₗ[k] A →ₗ[k] k}
    (hω : IsCommConnesCocycle ω) (hker : LinearMap.ker ω = ⊥) :
    AntiDendriformRing A :=
  let _ : Invertible (2 : k) := invertibleOfNonzero (NeZero.ne (2 : k))
  antiDendriformRingOfConnesEquiv (connesDualEquivOfKerEqBot hker)
    (fun _ _ ↦ rfl) hω two_smul_eq_zero_imp_of_invertible

/-- Over `[Field k] [NeZero (2 : k)] [FiniteDimensional k A]`, any commutative Connes cocycle `ω`
with `LinearMap.ker ω = ⊥` equips `A` with a compatible `AntiDendriformModule k` structure. -/
@[implicit_reducible]
noncomputable def antiDendriformModuleOfConnesFiniteDimensional {ω : A →ₗ[k] A →ₗ[k] k}
    (hω : IsCommConnesCocycle ω) (hker : LinearMap.ker ω = ⊥) :
    @AntiDendriformModule k A _ (antiDendriformRingOfConnesFiniteDimensional hω hker) :=
  let _ : Invertible (2 : k) := invertibleOfNonzero (NeZero.ne (2 : k))
  antiDendriformModuleOfConnesEquiv (connesDualEquivOfKerEqBot hker)
    (fun _ _ ↦ rfl) hω two_smul_eq_zero_imp_of_invertible

/-- Connes compatibility of the operations in `antiDendriformRingOfConnesFiniteDimensional`. -/
theorem isConnesCompatible_antiDendriformRingOfConnesFiniteDimensional
    {ω : A →ₗ[k] A →ₗ[k] k} (hω : IsCommConnesCocycle ω) (hker : LinearMap.ker ω = ⊥) :
    let inst := antiDendriformRingOfConnesFiniteDimensional hω hker
    IsConnesCompatible ω (@AntiDendriformRing.succ A inst) (@AntiDendriformRing.prec A inst) :=
  isConnesCompatible_connesSucc_connesPrec (connesDualEquivOfKerEqBot hker) (fun _ _ ↦ rfl)

/-- Total product `dot x y = x * y` for `antiDendriformRingOfConnesFiniteDimensional`. -/
theorem antiDendriformRingOfConnesFiniteDimensional_dot
    {ω : A →ₗ[k] A →ₗ[k] k} (hω : IsCommConnesCocycle ω) (hker : LinearMap.ker ω = ⊥)
    (x y : A) :
    @AntiDendriformRing.dot A (antiDendriformRingOfConnesFiniteDimensional hω hker) x y =
      x * y := by
  let _ : Invertible (2 : k) := invertibleOfNonzero (NeZero.ne (2 : k))
  exact antiDendriformRingOfConnesEquiv_dot (connesDualEquivOfKerEqBot hker)
    (fun _ _ ↦ rfl) hω two_smul_eq_zero_imp_of_invertible x y

end FiniteDimensionalField

/-! ### 3. Canonical Double Pairing and Double Construction of a Commutative Connes Cocycle -/

section DoublePairing

variable (R A₁ : Type*) [CommRing R] [AddCommGroup A₁] [Module R A₁]

/-- The canonical hyperbolic symmetric `R`-bilinear pairing on `A₁ × Module.Dual R A₁`:
`doublePairing R A₁ (x, a) (y, b) = b x + a y`. -/
def doublePairing :
    (A₁ × Module.Dual R A₁) →ₗ[R] (A₁ × Module.Dual R A₁) →ₗ[R] R :=
  LinearMap.mk₂ R (fun u v ↦ v.2 u.1 + u.2 v.1)
    (fun u₁ u₂ v ↦ by
      simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]; abel)
    (fun r u v ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul,
        smul_eq_mul, mul_add])
    (fun u v₁ v₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]; abel)
    (fun r u v ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul,
        smul_eq_mul, mul_add])

/-- Definitional formula for `NonUnitalAlgebra.doublePairing` on pairs. -/
theorem doublePairing_def (x y : A₁) (a b : Module.Dual R A₁) :
    doublePairing R A₁ (x, a) (y, b) = b x + a y := rfl

/-- Evaluation of `NonUnitalAlgebra.doublePairing`. -/
@[simp, grind =]
theorem doublePairing_apply (u v : A₁ × Module.Dual R A₁) :
    doublePairing R A₁ u v = v.2 u.1 + u.2 v.1 := rfl

variable {R A₁}

/-- Symmetry of `NonUnitalAlgebra.doublePairing`. -/
theorem doublePairing_symm (u v : A₁ × Module.Dual R A₁) :
    doublePairing R A₁ u v = doublePairing R A₁ v u :=
  add_comm (v.2 u.1) (u.2 v.1)

/-- Isotropy of `A₁ × {0}` under `NonUnitalAlgebra.doublePairing`. -/
@[grind =]
theorem doublePairing_inl_inl (x y : A₁) :
    doublePairing R A₁ (x, 0) (y, 0) = 0 := by simp

/-- Isotropy of `{0} × Module.Dual R A₁` under `NonUnitalAlgebra.doublePairing`. -/
@[grind =]
theorem doublePairing_inr_inr (a b : Module.Dual R A₁) :
    doublePairing R A₁ (0, a) (0, b) = 0 := by simp

/-- Cross-evaluation of `doublePairing` on `(x, 0)` and `(0, b)` equals `b x`. -/
@[grind =]
theorem doublePairing_inl_inr (x : A₁) (b : Module.Dual R A₁) :
    doublePairing R A₁ (x, 0) (0, b) = b x := by simp

/-- Cross-evaluation of `doublePairing` on `(0, a)` and `(y, 0)` equals `a y`. -/
@[grind =]
theorem doublePairing_inr_inl (a : Module.Dual R A₁) (y : A₁) :
    doublePairing R A₁ (0, a) (y, 0) = a y := by simp

section Reflexive

variable (R A₁) [Module.IsReflexive R A₁]

/-- For any reflexive `R`-module `A₁` (in particular whenever `[Module.Free R A₁]
[Module.Finite R A₁]`, or `[Field k] [FiniteDimensional k A₁]`), `doublePairing R A₁` is strongly
nondegenerate via `Module.evalEquiv`: it induces an explicit `R`-linear equivalence
`(A₁ × Module.Dual R A₁) ≃ₗ[R] Module.Dual R (A₁ × Module.Dual R A₁)`. -/
noncomputable def doublePairingEquiv :
    (A₁ × Module.Dual R A₁) ≃ₗ[R] Module.Dual R (A₁ × Module.Dual R A₁) :=
  ((LinearEquiv.prodComm R A₁ (Module.Dual R A₁)).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl R (Module.Dual R A₁)) (Module.evalEquiv R A₁))).trans
    (Module.dualProdDualEquivDual R A₁ (Module.Dual R A₁))

/-- Definitional formula for `NonUnitalAlgebra.doublePairingEquiv`. -/
theorem doublePairingEquiv_def :
    doublePairingEquiv R A₁ =
      ((LinearEquiv.prodComm R A₁ (Module.Dual R A₁)).trans
        (LinearEquiv.prodCongr (LinearEquiv.refl R (Module.Dual R A₁))
          (Module.evalEquiv R A₁))).trans
        (Module.dualProdDualEquivDual R A₁ (Module.Dual R A₁)) := rfl

/-- Evaluating `doublePairingEquiv R A₁` recovers `doublePairing R A₁`. -/
@[simp, grind =]
theorem doublePairingEquiv_apply (u v : A₁ × Module.Dual R A₁) :
    doublePairingEquiv R A₁ u v = doublePairing R A₁ u v := by
  rcases u with ⟨x, a⟩; rcases v with ⟨y, b⟩
  simp [doublePairingEquiv_def, add_comm]

/-- Explicit inverse formula for `doublePairingEquiv R A₁` via `Module.evalEquiv`. -/
@[simp, grind =]
theorem doublePairingEquiv_symm_apply (Φ : Module.Dual R (A₁ × Module.Dual R A₁)) :
    (doublePairingEquiv R A₁).symm Φ =
      ((Module.evalEquiv R A₁).symm (Φ ∘ₗ LinearMap.inr R A₁ (Module.Dual R A₁)),
       Φ ∘ₗ LinearMap.inl R A₁ (Module.Dual R A₁)) := by
  apply (doublePairingEquiv R A₁).injective
  apply LinearMap.ext
  rintro ⟨y, b⟩
  simp only [LinearEquiv.apply_symm_apply, doublePairingEquiv_apply, doublePairing_apply,
    Module.apply_evalEquiv_symm_apply, LinearMap.comp_apply, LinearMap.inr_apply,
    LinearMap.inl_apply]
  rw [add_comm, ← map_add]
  congr 1; ext <;> simp

/-- When `A₁` is reflexive (in particular `[Module.Free R A₁] [Module.Finite R A₁]`),
`doublePairing R A₁` is left-separating. -/
theorem separatingLeft_doublePairing : (doublePairing R A₁).SeparatingLeft :=
  separatingLeft_of_equiv_dual (doublePairingEquiv R A₁)
    (fun u v ↦ (doublePairingEquiv_apply R A₁ u v).symm)

end Reflexive

variable (R A₁) in
/-- Specialization of `doublePairingEquiv` to finitely generated free `R`-modules
(`[Module.Free R A₁] [Module.Finite R A₁]`). -/
noncomputable def doublePairingEquivOfFreeFinite [Module.Free R A₁] [Module.Finite R A₁] :
    (A₁ × Module.Dual R A₁) ≃ₗ[R] Module.Dual R (A₁ × Module.Dual R A₁) :=
  doublePairingEquiv R A₁

@[simp, grind =]
theorem doublePairingEquivOfFreeFinite_apply [Module.Free R A₁] [Module.Finite R A₁]
    (u v : A₁ × Module.Dual R A₁) :
    doublePairingEquivOfFreeFinite R A₁ u v = doublePairing R A₁ u v :=
  doublePairingEquiv_apply R A₁ u v

end DoublePairing

/-! ### 4. Bundled Bilinear Algebra Carrier and Double Construction Proposition -/

section BilinAlg

/-- Type wrapper equipping an `R`-module `M` with an explicit `R`-bilinear multiplication
`mul : M →ₗ[R] M →ₗ[R] M`, avoiding `Mul` diamond conflicts on `Module.Dual R A₁` and
`A₁ × Module.Dual R A₁`. -/
@[ext]
structure BilinAlg {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (mul : M →ₗ[R] M →ₗ[R] M) where
  /-- Underlying element of `M`. -/
  val : M

namespace BilinAlg

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {mul : M →ₗ[R] M →ₗ[R] M}

/-- Zero element of `BilinAlg mul`. -/
instance instZero : Zero (BilinAlg mul) := ⟨⟨0⟩⟩

/-- Default element of `BilinAlg mul`. -/
instance instInhabited : Inhabited (BilinAlg mul) := ⟨0⟩

/-- Addition on `BilinAlg mul`. -/
instance instAdd : Add (BilinAlg mul) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `BilinAlg mul`. -/
instance instNeg : Neg (BilinAlg mul) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `BilinAlg mul`. -/
instance instSub : Sub (BilinAlg mul) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- `ℕ`-scalar multiplication on `BilinAlg mul`. -/
instance instSMulNat : SMul ℕ (BilinAlg mul) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

/-- `ℤ`-scalar multiplication on `BilinAlg mul`. -/
instance instSMulInt : SMul ℤ (BilinAlg mul) := ⟨fun z x ↦ ⟨z • x.val⟩⟩

/-- `R`-scalar multiplication on `BilinAlg mul`. -/
instance instSMul : SMul R (BilinAlg mul) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

/-- Multiplication on `BilinAlg mul` given by `mul`. -/
instance instMul : Mul (BilinAlg mul) := ⟨fun x y ↦ ⟨mul x.val y.val⟩⟩

@[simp, grind =] theorem zero_val : (0 : BilinAlg mul).val = 0 := rfl

@[simp, grind =] theorem add_val (x y : BilinAlg mul) : (x + y).val = x.val + y.val := rfl

@[simp, grind =] theorem neg_val (x : BilinAlg mul) : (-x).val = -x.val := rfl

@[simp, grind =] theorem sub_val (x y : BilinAlg mul) : (x - y).val = x.val - y.val := rfl

@[simp] theorem nsmul_val (n : ℕ) (x : BilinAlg mul) : (n • x).val = n • x.val := rfl

@[simp] theorem zsmul_val (z : ℤ) (x : BilinAlg mul) : (z • x).val = z • x.val := rfl

@[simp, grind =] theorem smul_val (r : R) (x : BilinAlg mul) : (r • x).val = r • x.val := rfl

@[simp, grind =] theorem mul_val (x y : BilinAlg mul) : (x * y).val = mul x.val y.val := rfl

/-- Additive abelian group structure on `BilinAlg mul`. -/
instance instAddCommGroup : AddCommGroup (BilinAlg mul) where
  add_assoc x y z := by ext; exact add_assoc x.val y.val z.val
  zero_add x := by ext; exact zero_add x.val
  add_zero x := by ext; exact add_zero x.val
  nsmul n x := n • x
  nsmul_zero x := by ext; exact zero_smul ℕ x.val
  nsmul_succ n x := by ext; exact succ_nsmul x.val n
  zsmul z x := z • x
  zsmul_zero' x := by ext; exact zero_zsmul x.val
  zsmul_succ' n x := by ext; exact SubNegMonoid.zsmul_succ' n x.val
  zsmul_neg' n x := by ext; exact SubNegMonoid.zsmul_neg' n x.val
  neg_add_cancel x := by ext; exact neg_add_cancel x.val
  add_comm x y := by ext; exact add_comm x.val y.val
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg x.val y.val

/-- `R`-module structure on `BilinAlg mul`. -/
instance instModule : Module R (BilinAlg mul) where
  one_smul x := by ext; exact one_smul R x.val
  mul_smul r s x := by ext; exact mul_smul r s x.val
  smul_zero r := by ext; exact smul_zero r
  smul_add r x y := by ext; exact smul_add r x.val y.val
  add_smul r s x := by ext; exact add_smul r s x.val
  zero_smul x := by ext; exact zero_smul R x.val

/-- `NonUnitalNonAssocRing` structure on `BilinAlg mul`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (BilinAlg mul) where
  left_distrib x y z := by ext; simp [map_add]
  right_distrib x y z := by ext; simp [map_add]
  zero_mul x := by ext; simp
  mul_zero x := by ext; simp

/-- Left scalar-multiplication compatibility on `BilinAlg mul`. -/
instance instIsScalarTower : IsScalarTower R (BilinAlg mul) (BilinAlg mul) where
  smul_assoc r x y := by ext; simp [map_smul]

/-- Right scalar-multiplication compatibility on `BilinAlg mul`. -/
instance instSMulCommClass : SMulCommClass R (BilinAlg mul) (BilinAlg mul) where
  smul_comm r x y := by ext; simp [map_smul]

variable (mul) in
/-- Canonical `R`-linear equivalence `BilinAlg mul ≃ₗ[R] M`. -/
def toModuleEquiv : BilinAlg mul ≃ₗ[R] M where
  toFun := val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem toModuleEquiv_apply (x : BilinAlg mul) : toModuleEquiv mul x = x.val := rfl

@[simp, grind =] theorem toModuleEquiv_symm_apply (x : M) :
    ((toModuleEquiv mul).symm x).val = x := rfl

/-- When `mul` is associative, `BilinAlg mul` is a `NonUnitalRing`. -/
@[implicit_reducible]
def nonUnitalRing (hassoc : ∀ x y z : M, mul (mul x y) z = mul x (mul y z)) :
    NonUnitalRing (BilinAlg mul) where
  mul_assoc x y z := by ext; exact hassoc x.val y.val z.val

end BilinAlg

end BilinAlg

section DoubleConstructionDefs

variable {R A₁ : Type*} [CommRing R]

section PairingDefs

variable [AddCommGroup A₁] [Module R A₁]

/-- Transport of `doublePairing R A₁` onto `BilinAlg mulD` for any `R`-bilinear multiplication
`mulD` on `A₁ × Module.Dual R A₁`. -/
def doubleBilinPairing
    (mulD : (A₁ × Module.Dual R A₁) →ₗ[R]
      (A₁ × Module.Dual R A₁) →ₗ[R] (A₁ × Module.Dual R A₁)) :
    BilinAlg mulD →ₗ[R] BilinAlg mulD →ₗ[R] R :=
  (doublePairing R A₁).compl₁₂ (BilinAlg.toModuleEquiv mulD).toLinearMap
    (BilinAlg.toModuleEquiv mulD).toLinearMap

/-- Definitional formula for `NonUnitalAlgebra.doubleBilinPairing`. -/
theorem doubleBilinPairing_def
    (mulD : (A₁ × Module.Dual R A₁) →ₗ[R]
      (A₁ × Module.Dual R A₁) →ₗ[R] (A₁ × Module.Dual R A₁))
    (u v : BilinAlg mulD) :
    doubleBilinPairing mulD u v = doublePairing R A₁ u.val v.val := rfl

@[simp, grind =]
theorem doubleBilinPairing_apply
    (mulD : (A₁ × Module.Dual R A₁) →ₗ[R]
      (A₁ × Module.Dual R A₁) →ₗ[R] (A₁ × Module.Dual R A₁))
    (u v : BilinAlg mulD) :
    doubleBilinPairing mulD u v = v.val.2 u.val.1 + u.val.2 v.val.1 := rfl

/-- Induced linear equivalence `BilinAlg mulD ≃ₗ[R] Module.Dual R (BilinAlg mulD)` from
`doublePairingEquiv R A₁` when `A₁` is reflexive (for instance when
`[Module.Free R A₁] [Module.Finite R A₁]`). -/
noncomputable def doubleBilinPairingEquiv [Module.IsReflexive R A₁]
    (mulD : (A₁ × Module.Dual R A₁) →ₗ[R]
      (A₁ × Module.Dual R A₁) →ₗ[R] (A₁ × Module.Dual R A₁)) :
    BilinAlg mulD ≃ₗ[R] Module.Dual R (BilinAlg mulD) :=
  ((BilinAlg.toModuleEquiv mulD).trans (doublePairingEquiv R A₁)).trans
    (BilinAlg.toModuleEquiv mulD).dualMap

@[simp, grind =]
theorem doubleBilinPairingEquiv_apply [Module.IsReflexive R A₁]
    (mulD : (A₁ × Module.Dual R A₁) →ₗ[R]
      (A₁ × Module.Dual R A₁) →ₗ[R] (A₁ × Module.Dual R A₁))
    (u v : BilinAlg mulD) :
    doubleBilinPairingEquiv mulD u v = doubleBilinPairing mulD u v := by
  simp [doubleBilinPairingEquiv]

end PairingDefs

section Predicate

variable [NonUnitalRing A₁] [Module R A₁]

/-- Given a non-unital associative `R`-algebra `A₁`, an `R`-bilinear multiplication `mulDual` on
`Module.Dual R A₁`, and an `R`-bilinear multiplication `mulD` on `A₁ × Module.Dual R A₁`, the pair
`(mulDual, mulD)` is a *double construction of a commutative Connes cocycle* if:
1. `mulDual` is associative on `Module.Dual R A₁`,
2. `mulD` is associative on `A₁ × Module.Dual R A₁`,
3. `A₁` is a subalgebra via `inl`: `mulD (x, 0) (y, 0) = (x * y, 0)`,
4. `Module.Dual R A₁` is a subalgebra via `inr`: `mulD (0, a) (0, b) = (0, mulDual a b)`,
5. `doublePairing R A₁` satisfies the commutative Connes cocycle identity for `mulD`. -/
def IsDoubleConnesConstruction
    (mulDual : Module.Dual R A₁ →ₗ[R] Module.Dual R A₁ →ₗ[R] Module.Dual R A₁)
    (mulD : (A₁ × Module.Dual R A₁) →ₗ[R]
      (A₁ × Module.Dual R A₁) →ₗ[R] (A₁ × Module.Dual R A₁)) : Prop :=
  (∀ a b c : Module.Dual R A₁, mulDual (mulDual a b) c = mulDual a (mulDual b c)) ∧
  (∀ u v w : A₁ × Module.Dual R A₁, mulD (mulD u v) w = mulD u (mulD v w)) ∧
  (∀ x y : A₁, mulD (x, 0) (y, 0) = (x * y, 0)) ∧
  (∀ a b : Module.Dual R A₁, mulD (0, a) (0, b) = (0, mulDual a b)) ∧
  (∀ u v w : A₁ × Module.Dual R A₁,
    doublePairing R A₁ (mulD u v) w + doublePairing R A₁ (mulD v w) u +
      doublePairing R A₁ (mulD w u) v = 0)

/-- Definitional formula for `NonUnitalAlgebra.IsDoubleConnesConstruction`. -/
theorem isDoubleConnesConstruction_def
    (mulDual : Module.Dual R A₁ →ₗ[R] Module.Dual R A₁ →ₗ[R] Module.Dual R A₁)
    (mulD : (A₁ × Module.Dual R A₁) →ₗ[R]
      (A₁ × Module.Dual R A₁) →ₗ[R] (A₁ × Module.Dual R A₁)) :
    IsDoubleConnesConstruction mulDual mulD =
      ((∀ a b c : Module.Dual R A₁, mulDual (mulDual a b) c = mulDual a (mulDual b c)) ∧
       (∀ u v w : A₁ × Module.Dual R A₁, mulD (mulD u v) w = mulD u (mulD v w)) ∧
       (∀ x y : A₁, mulD (x, 0) (y, 0) = (x * y, 0)) ∧
       (∀ a b : Module.Dual R A₁, mulD (0, a) (0, b) = (0, mulDual a b)) ∧
       (∀ u v w : A₁ × Module.Dual R A₁,
         doublePairing R A₁ (mulD u v) w + doublePairing R A₁ (mulD v w) u +
           doublePairing R A₁ (mulD w u) v = 0)) := rfl

/-- Characterization of `NonUnitalAlgebra.IsDoubleConnesConstruction`. -/
@[simp, grind =]
theorem isDoubleConnesConstruction_iff
    {mulDual : Module.Dual R A₁ →ₗ[R] Module.Dual R A₁ →ₗ[R] Module.Dual R A₁}
    {mulD : (A₁ × Module.Dual R A₁) →ₗ[R]
      (A₁ × Module.Dual R A₁) →ₗ[R] (A₁ × Module.Dual R A₁)} :
    IsDoubleConnesConstruction mulDual mulD ↔
      (∀ a b c : Module.Dual R A₁, mulDual (mulDual a b) c = mulDual a (mulDual b c)) ∧
      (∀ u v w : A₁ × Module.Dual R A₁, mulD (mulD u v) w = mulD u (mulD v w)) ∧
      (∀ x y : A₁, mulD (x, 0) (y, 0) = (x * y, 0)) ∧
      (∀ a b : Module.Dual R A₁, mulD (0, a) (0, b) = (0, mulDual a b)) ∧
      (∀ u v w : A₁ × Module.Dual R A₁,
        doublePairing R A₁ (mulD u v) w + doublePairing R A₁ (mulD v w) u +
          doublePairing R A₁ (mulD w u) v = 0) := Iff.rfl

variable {mulDual : Module.Dual R A₁ →ₗ[R] Module.Dual R A₁ →ₗ[R] Module.Dual R A₁}
  {mulD : (A₁ × Module.Dual R A₁) →ₗ[R]
    (A₁ × Module.Dual R A₁) →ₗ[R] (A₁ × Module.Dual R A₁)}

/-- Associativity of `mulDual` in a double construction. -/
theorem IsDoubleConnesConstruction.mulDual_assoc
    (h : IsDoubleConnesConstruction mulDual mulD) (a b c : Module.Dual R A₁) :
    mulDual (mulDual a b) c = mulDual a (mulDual b c) := h.1 a b c

/-- Associativity of `mulD` in a double construction. -/
theorem IsDoubleConnesConstruction.mulD_assoc
    (h : IsDoubleConnesConstruction mulDual mulD) (u v w : A₁ × Module.Dual R A₁) :
    mulD (mulD u v) w = mulD u (mulD v w) := h.2.1 u v w

/-- Subalgebra property `(x, 0) * (y, 0) = (x * y, 0)` of `A₁` in a double construction. -/
theorem IsDoubleConnesConstruction.inl_mul
    (h : IsDoubleConnesConstruction mulDual mulD) (x y : A₁) :
    mulD (x, 0) (y, 0) = (x * y, 0) := h.2.2.1 x y

/-- Subalgebra property `(0, a) * (0, b) = (0, mulDual a b)` of `Module.Dual R A₁` in a double
construction. -/
theorem IsDoubleConnesConstruction.inr_mul
    (h : IsDoubleConnesConstruction mulDual mulD) (a b : Module.Dual R A₁) :
    mulD (0, a) (0, b) = (0, mulDual a b) := h.2.2.2.1 a b

/-- Cyclic cocycle identity of `doublePairing R A₁` in a double construction. -/
theorem IsDoubleConnesConstruction.cocycle
    (h : IsDoubleConnesConstruction mulDual mulD) (u v w : A₁ × Module.Dual R A₁) :
    doublePairing R A₁ (mulD u v) w + doublePairing R A₁ (mulD v w) u +
      doublePairing R A₁ (mulD w u) v = 0 := h.2.2.2.2 u v w

/-- Induced `NonUnitalRing` on `BilinAlg mulD` from a double construction. -/
@[implicit_reducible]
def IsDoubleConnesConstruction.doubleNonUnitalRing
    (h : IsDoubleConnesConstruction mulDual mulD) :
    NonUnitalRing (BilinAlg mulD) :=
  BilinAlg.nonUnitalRing h.mulD_assoc

/-- Induced `NonUnitalRing` on `BilinAlg mulDual` from a double construction. -/
@[implicit_reducible]
def IsDoubleConnesConstruction.dualNonUnitalRing
    (h : IsDoubleConnesConstruction mulDual mulD) :
    NonUnitalRing (BilinAlg mulDual) :=
  BilinAlg.nonUnitalRing h.mulDual_assoc

/-- Canonical non-unital `R`-algebra embedding of `A₁` into `BilinAlg mulD`. -/
def IsDoubleConnesConstruction.inlAlgHom
    (h : IsDoubleConnesConstruction mulDual mulD) :
    let _ := h.doubleNonUnitalRing
    A₁ →ₙₐ[R] BilinAlg mulD :=
  let _ := h.doubleNonUnitalRing
  { toFun := fun x ↦ ⟨(x, 0)⟩
    map_zero' := by ext <;> simp
    map_add' := fun _ _ ↦ by ext <;> simp
    map_smul' := fun _ _ ↦ by ext <;> simp
    map_mul' := fun x y ↦ by ext1; exact (h.inl_mul x y).symm }

/-- Canonical non-unital `R`-algebra embedding of `BilinAlg mulDual` into `BilinAlg mulD`. -/
def IsDoubleConnesConstruction.inrAlgHom
    (h : IsDoubleConnesConstruction mulDual mulD) :
    let _ := h.dualNonUnitalRing
    let _ := h.doubleNonUnitalRing
    BilinAlg mulDual →ₙₐ[R] BilinAlg mulD :=
  let _ := h.dualNonUnitalRing
  let _ := h.doubleNonUnitalRing
  { toFun := fun a ↦ ⟨(0, a.val)⟩
    map_zero' := by ext <;> simp
    map_add' := fun _ _ ↦ by ext <;> simp
    map_smul' := fun _ _ ↦ by ext <;> simp
    map_mul' := fun a b ↦ by ext1; exact (h.inr_mul a.val b.val).symm }

/-- In a double construction, `doubleBilinPairing mulD` is a commutative Connes cocycle on
`BilinAlg mulD`. -/
theorem IsDoubleConnesConstruction.isCommConnesCocycle
    (h : IsDoubleConnesConstruction mulDual mulD) :
    let _ := h.doubleNonUnitalRing
    IsCommConnesCocycle (doubleBilinPairing mulD) := by
  let _ := h.doubleNonUnitalRing
  exact ⟨fun u v ↦ doublePairing_symm u.val v.val, fun u v w ↦ h.cocycle u.val v.val w.val⟩

/-- **Double Construction Proposition** (compatible anti-dendriform structure): when `2` is
invertible in `R` (`[Invertible (2 : R)]`, including `[Field k] [NeZero (2 : k)]`) and `A₁` is
finitely generated and free over `R` (`[Module.Free R A₁] [Module.Finite R A₁]`), a double
construction `h : IsDoubleConnesConstruction mulDual mulD` induces a canonical Connes-compatible
`AntiDendriformRing` structure on `A₁ × Module.Dual R A₁`. -/
@[implicit_reducible]
noncomputable def IsDoubleConnesConstruction.antiDendriformRing
    [Invertible (2 : R)] [Module.Free R A₁] [Module.Finite R A₁]
    (h : IsDoubleConnesConstruction mulDual mulD) :
    AntiDendriformRing (A₁ × Module.Dual R A₁) :=
  let _ := h.doubleNonUnitalRing
  let instB := antiDendriformRingOfConnesEquiv (doubleBilinPairingEquiv mulD)
    (ω := doubleBilinPairing mulD)
    (fun u v ↦ (doubleBilinPairingEquiv_apply mulD u v).symm)
    h.isCommConnesCocycle two_smul_eq_zero_imp_of_invertible
  { prec := fun u v ↦ (@AntiDendriformRing.prec (BilinAlg mulD) instB ⟨u⟩ ⟨v⟩).val
    succ := fun u v ↦ (@AntiDendriformRing.succ (BilinAlg mulD) instB ⟨u⟩ ⟨v⟩).val
    add_prec := fun u v w ↦ congrArg BilinAlg.val
      (@AntiDendriformRing.add_prec (BilinAlg mulD) instB ⟨u⟩ ⟨v⟩ ⟨w⟩)
    prec_add := fun u v w ↦ congrArg BilinAlg.val
      (@AntiDendriformRing.prec_add (BilinAlg mulD) instB ⟨u⟩ ⟨v⟩ ⟨w⟩)
    add_succ := fun u v w ↦ congrArg BilinAlg.val
      (@AntiDendriformRing.add_succ (BilinAlg mulD) instB ⟨u⟩ ⟨v⟩ ⟨w⟩)
    succ_add := fun u v w ↦ congrArg BilinAlg.val
      (@AntiDendriformRing.succ_add (BilinAlg mulD) instB ⟨u⟩ ⟨v⟩ ⟨w⟩)
    succ_succ := fun u v w ↦ congrArg BilinAlg.val
      (@AntiDendriformRing.succ_succ (BilinAlg mulD) instB ⟨u⟩ ⟨v⟩ ⟨w⟩)
    succ_eq_neg_prec_dot := fun u v w ↦ congrArg BilinAlg.val
      (@AntiDendriformRing.succ_eq_neg_prec_dot (BilinAlg mulD) instB ⟨u⟩ ⟨v⟩ ⟨w⟩)
    prec_prec := fun u v w ↦ congrArg BilinAlg.val
      (@AntiDendriformRing.prec_prec (BilinAlg mulD) instB ⟨u⟩ ⟨v⟩ ⟨w⟩)
    succ_prec := fun u v w ↦ congrArg BilinAlg.val
      (@AntiDendriformRing.succ_prec (BilinAlg mulD) instB ⟨u⟩ ⟨v⟩ ⟨w⟩) }

/-- Induced `AntiDendriformModule R` structure on `A₁ × Module.Dual R A₁` from a double
construction when `[Invertible (2 : R)]` and `[Module.Free R A₁] [Module.Finite R A₁]`. -/
@[implicit_reducible]
noncomputable def IsDoubleConnesConstruction.antiDendriformModule
    [Invertible (2 : R)] [Module.Free R A₁] [Module.Finite R A₁]
    (h : IsDoubleConnesConstruction mulDual mulD) :
    @AntiDendriformModule R (A₁ × Module.Dual R A₁) _ h.antiDendriformRing :=
  let _ := h.doubleNonUnitalRing
  let instB := antiDendriformRingOfConnesEquiv (doubleBilinPairingEquiv mulD)
    (ω := doubleBilinPairing mulD)
    (fun u v ↦ (doubleBilinPairingEquiv_apply mulD u v).symm)
    h.isCommConnesCocycle two_smul_eq_zero_imp_of_invertible
  let modB := antiDendriformModuleOfConnesEquiv (doubleBilinPairingEquiv mulD)
    (ω := doubleBilinPairing mulD)
    (fun u v ↦ (doubleBilinPairingEquiv_apply mulD u v).symm)
    h.isCommConnesCocycle two_smul_eq_zero_imp_of_invertible
  let _ := h.antiDendriformRing
  { toModule := inferInstance
    smul_prec := fun r u v ↦ congrArg BilinAlg.val
      (@AntiDendriformModule.smul_prec R (BilinAlg mulD) _ instB modB r ⟨u⟩ ⟨v⟩)
    prec_smul := fun r u v ↦ congrArg BilinAlg.val
      (@AntiDendriformModule.prec_smul R (BilinAlg mulD) _ instB modB r ⟨u⟩ ⟨v⟩)
    smul_succ := fun r u v ↦ congrArg BilinAlg.val
      (@AntiDendriformModule.smul_succ R (BilinAlg mulD) _ instB modB r ⟨u⟩ ⟨v⟩)
    succ_smul := fun r u v ↦ congrArg BilinAlg.val
      (@AntiDendriformModule.succ_smul R (BilinAlg mulD) _ instB modB r ⟨u⟩ ⟨v⟩) }

/-- Connes compatibility of `(succ, prec)` in `IsDoubleConnesConstruction.antiDendriformRing`. -/
theorem IsDoubleConnesConstruction.connesCompatible_spec
    [Invertible (2 : R)] [Module.Free R A₁] [Module.Finite R A₁]
    (h : IsDoubleConnesConstruction mulDual mulD) :
    let inst := h.antiDendriformRing
    (∀ u v w : A₁ × Module.Dual R A₁,
      doublePairing R A₁ (@AntiDendriformRing.succ _ inst u v) w =
        -doublePairing R A₁ v (mulD w u)) ∧
    (∀ u v w : A₁ × Module.Dual R A₁,
      doublePairing R A₁ (@AntiDendriformRing.prec _ inst u v) w =
        -doublePairing R A₁ u (mulD v w)) := by
  let _ := h.doubleNonUnitalRing
  have hcomp := isConnesCompatible_connesSucc_connesPrec (doubleBilinPairingEquiv mulD)
    (ω := doubleBilinPairing mulD)
    (fun u v ↦ (doubleBilinPairingEquiv_apply mulD u v).symm)
  exact ⟨fun u v w ↦ hcomp.1 ⟨u⟩ ⟨v⟩ ⟨w⟩, fun u v w ↦ hcomp.2 ⟨u⟩ ⟨v⟩ ⟨w⟩⟩

/-- Uniqueness of the Connes-compatible `(succ, prec)` operations on `A₁ × Module.Dual R A₁` in a
double construction. -/
theorem IsDoubleConnesConstruction.unique_connesCompatible
    [Invertible (2 : R)] [Module.Free R A₁] [Module.Finite R A₁]
    (h : IsDoubleConnesConstruction mulDual mulD)
    {succ' prec' : (A₁ × Module.Dual R A₁) → (A₁ × Module.Dual R A₁) → (A₁ × Module.Dual R A₁)}
    (hsucc : ∀ u v w, doublePairing R A₁ (succ' u v) w = -doublePairing R A₁ v (mulD w u))
    (hprec : ∀ u v w, doublePairing R A₁ (prec' u v) w = -doublePairing R A₁ u (mulD v w)) :
    let inst := h.antiDendriformRing
    succ' = @AntiDendriformRing.succ _ inst ∧ prec' = @AntiDendriformRing.prec _ inst := by
  have hspec := h.connesCompatible_spec
  have hsep := separatingLeft_doublePairing R A₁
  refine ⟨funext₂ fun u v ↦ eq_of_separatingLeft_aux hsep fun w ↦ ?_,
    funext₂ fun u v ↦ eq_of_separatingLeft_aux hsep fun w ↦ ?_⟩
  · rw [hsucc u v w, hspec.1 u v w]
  · rw [hprec u v w, hspec.2 u v w]

/-- Total associative product `dot u v` on `IsDoubleConnesConstruction.antiDendriformRing` equals
`mulD u v`. -/
theorem IsDoubleConnesConstruction.antiDendriformRing_dot
    [Invertible (2 : R)] [Module.Free R A₁] [Module.Finite R A₁]
    (h : IsDoubleConnesConstruction mulDual mulD) (u v : A₁ × Module.Dual R A₁) :
    @AntiDendriformRing.dot _ h.antiDendriformRing u v = mulD u v := by
  let _ := h.doubleNonUnitalRing
  exact congrArg BilinAlg.val (antiDendriformRingOfConnesEquiv_dot
    (doubleBilinPairingEquiv mulD) (ω := doubleBilinPairing mulD)
    (fun x y ↦ (doubleBilinPairingEquiv_apply mulD x y).symm)
    h.isCommConnesCocycle two_smul_eq_zero_imp_of_invertible ⟨u⟩ ⟨v⟩)

/-- **Double Construction Proposition (first factor)**: `A₁ × {0}` (i.e.
`LinearMap.range (LinearMap.inl R A₁ (Module.Dual R A₁))`) is an anti-dendriform subalgebra of
`A₁ × Module.Dual R A₁` whose total associative product agrees with `*` on `A₁`. -/
theorem IsDoubleConnesConstruction.fst_isAntiDendriformSubalgebra
    [Invertible (2 : R)] [Module.Free R A₁] [Module.Finite R A₁]
    (h : IsDoubleConnesConstruction mulDual mulD) :
    let instR := h.antiDendriformRing
    let instM := h.antiDendriformModule
    (@Submodule.IsAntiDendriformSubalgebra R (A₁ × Module.Dual R A₁) _ instR instM
      (LinearMap.range (LinearMap.inl R A₁ (Module.Dual R A₁)))) ∧
    (∀ x y : A₁, @AntiDendriformRing.dot _ instR (x, 0) (y, 0) = (x * y, 0)) := by
  let instR := h.antiDendriformRing
  let instM := h.antiDendriformModule
  have hspec := h.connesCompatible_spec
  refine ⟨⟨?_, ?_⟩, fun x y ↦ by rw [h.antiDendriformRing_dot, h.inl_mul]⟩
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    have hsnd : (@AntiDendriformRing.succ _ instR (x, 0) (y, 0)).2 = 0 := by
      ext z
      have hz := hspec.1 (x, 0) (y, 0) (z, 0)
      simp only [h.inl_mul z x, doublePairing_apply, LinearMap.zero_apply,
        add_zero, zero_add, neg_zero] at hz
      exact hz
    exact ⟨(@AntiDendriformRing.succ _ instR (x, 0) (y, 0)).1, Prod.ext rfl hsnd.symm⟩
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    have hsnd : (@AntiDendriformRing.prec _ instR (x, 0) (y, 0)).2 = 0 := by
      ext z
      have hz := hspec.2 (x, 0) (y, 0) (z, 0)
      simp only [h.inl_mul y z, doublePairing_apply, LinearMap.zero_apply,
        add_zero, zero_add, neg_zero] at hz
      exact hz
    exact ⟨(@AntiDendriformRing.prec _ instR (x, 0) (y, 0)).1, Prod.ext rfl hsnd.symm⟩

/-- **Double Construction Proposition (second factor)**: `{0} × Module.Dual R A₁` (i.e.
`LinearMap.range (LinearMap.inr R A₁ (Module.Dual R A₁))`) is an anti-dendriform subalgebra of
`A₁ × Module.Dual R A₁` whose total associative product agrees with `mulDual` on
`Module.Dual R A₁`. -/
theorem IsDoubleConnesConstruction.snd_isAntiDendriformSubalgebra
    [Invertible (2 : R)] [Module.Free R A₁] [Module.Finite R A₁]
    (h : IsDoubleConnesConstruction mulDual mulD) :
    let instR := h.antiDendriformRing
    let instM := h.antiDendriformModule
    (@Submodule.IsAntiDendriformSubalgebra R (A₁ × Module.Dual R A₁) _ instR instM
      (LinearMap.range (LinearMap.inr R A₁ (Module.Dual R A₁)))) ∧
    (∀ a b : Module.Dual R A₁,
      @AntiDendriformRing.dot _ instR (0, a) (0, b) = (0, mulDual a b)) := by
  let instR := h.antiDendriformRing
  let instM := h.antiDendriformModule
  have hspec := h.connesCompatible_spec
  have heval_inj : Function.Injective (Module.Dual.eval R A₁) :=
    (Module.bijective_dual_eval R A₁).injective
  refine ⟨⟨?_, ?_⟩, fun a b ↦ by rw [h.antiDendriformRing_dot, h.inr_mul]⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    have hfst : (@AntiDendriformRing.succ _ instR (0, a) (0, b)).1 = 0 := by
      apply heval_inj; rw [map_zero]; ext c
      have hc := hspec.1 (0, a) (0, b) (0, c)
      simp only [h.inr_mul c a, doublePairing_apply, map_zero, add_zero, neg_zero] at hc
      exact hc
    exact ⟨(@AntiDendriformRing.succ _ instR (0, a) (0, b)).2, Prod.ext hfst.symm rfl⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    have hfst : (@AntiDendriformRing.prec _ instR (0, a) (0, b)).1 = 0 := by
      apply heval_inj; rw [map_zero]; ext c
      have hc := hspec.2 (0, a) (0, b) (0, c)
      simp only [h.inr_mul b c, doublePairing_apply, map_zero, add_zero, neg_zero] at hc
      exact hc
    exact ⟨(@AntiDendriformRing.prec _ instR (0, a) (0, b)).2, Prod.ext hfst.symm rfl⟩

end Predicate

end DoubleConstructionDefs

/-! ### 5. Nontrivial Positive and Negative Witnesses (Including `char ≠ 2` Sharpness) -/

section Witnesses

/-- Two-dimensional 2-step nilpotent associative `ℚ`-algebra on `Fin 2 → ℚ` with
`(x * y) 0 = 0` and `(x * y) 1 = x 0 * y 0` (the total associative algebra of
`AntiDendriform.QuadraticNilpotent`). -/
def TwoStepRat : Type := Fin 2 → ℚ

namespace TwoStepRat

/-- Extensionality for `TwoStepRat`. -/
@[ext] theorem ext {x y : TwoStepRat} (h : ∀ i : Fin 2, x i = y i) : x = y := funext h

/-- Additive group structure on `TwoStepRat`. -/
instance instAddCommGroup : AddCommGroup TwoStepRat :=
  inferInstanceAs (AddCommGroup (Fin 2 → ℚ))

/-- `ℚ`-module structure on `TwoStepRat`. -/
instance instModule : Module ℚ TwoStepRat :=
  inferInstanceAs (Module ℚ (Fin 2 → ℚ))

/-- `TwoStepRat` is nontrivial. -/
instance instNontrivial : Nontrivial TwoStepRat :=
  inferInstanceAs (Nontrivial (Fin 2 → ℚ))

/-- `TwoStepRat` is free over `ℚ`. -/
instance instModuleFree : Module.Free ℚ TwoStepRat :=
  inferInstanceAs (Module.Free ℚ (Fin 2 → ℚ))

/-- `TwoStepRat` is finite over `ℚ`. -/
instance instModuleFinite : Module.Finite ℚ TwoStepRat :=
  inferInstanceAs (Module.Finite ℚ (Fin 2 → ℚ))

@[simp] theorem zero_apply (i : Fin 2) : (0 : TwoStepRat) i = 0 := rfl

@[simp] theorem add_apply (x y : TwoStepRat) (i : Fin 2) : (x + y) i = x i + y i := rfl

@[simp] theorem neg_apply (x : TwoStepRat) (i : Fin 2) : (-x) i = -x i := rfl

@[simp] theorem smul_apply (c : ℚ) (x : TwoStepRat) (i : Fin 2) : (c • x) i = c * x i := rfl

/-- Multiplication `(x * y) 0 = 0`, `(x * y) 1 = x 0 * y 0` on `TwoStepRat`. -/
def mulOp (x y : TwoStepRat) : TwoStepRat
  | 0 => 0
  | 1 => x 0 * y 0

/-- `NonUnitalRing` instance on `TwoStepRat`. -/
instance instNonUnitalRing : NonUnitalRing TwoStepRat where
  toAddCommGroup := instAddCommGroup
  mul := mulOp
  left_distrib x y z := by
    ext i; change mulOp x (y + z) i = (mulOp x y + mulOp x z) i
    fin_cases i <;> simp [mulOp]; ring
  right_distrib x y z := by
    ext i; change mulOp (x + y) z i = (mulOp x z + mulOp y z) i
    fin_cases i <;> simp [mulOp]; ring
  zero_mul x := by ext i; change mulOp 0 x i = 0; fin_cases i <;> simp [mulOp]
  mul_zero x := by ext i; change mulOp x 0 i = 0; fin_cases i <;> simp [mulOp]
  mul_assoc x y z := by
    ext i; change mulOp (mulOp x y) z i = mulOp x (mulOp y z) i
    fin_cases i <;> simp [mulOp]

@[simp] theorem mul_zero_idx (x y : TwoStepRat) : (x * y) 0 = 0 := rfl

@[simp] theorem mul_one_idx (x y : TwoStepRat) : (x * y) 1 = x 0 * y 0 := rfl

/-- Left scalar-multiplication compatibility on `TwoStepRat`. -/
instance instIsScalarTower : IsScalarTower ℚ TwoStepRat TwoStepRat where
  smul_assoc c x y := by ext i; fin_cases i <;> simp; ring

/-- Right scalar-multiplication compatibility on `TwoStepRat`. -/
instance instSMulCommClass : SMulCommClass ℚ TwoStepRat TwoStepRat where
  smul_comm c x y := by ext i; fin_cases i <;> simp; ring

/-- First basis vector `e₀` of `TwoStepRat`. -/
def e₀ : TwoStepRat := fun i ↦ if i = 0 then 1 else 0

/-- Second basis vector `e₁` of `TwoStepRat`. -/
def e₁ : TwoStepRat := fun i ↦ if i = 1 then 1 else 0

@[simp] theorem e₀_apply (i : Fin 2) : e₀ i = if i = 0 then 1 else 0 := rfl

@[simp] theorem e₁_apply (i : Fin 2) : e₁ i = if i = 1 then 1 else 0 := rfl

/-- Second dual basis functional `e₁*` on `TwoStepRat` (`x ↦ x 1`). -/
def e₁Dual : Module.Dual ℚ TwoStepRat where
  toFun x := x 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem e₁Dual_apply (x : TwoStepRat) : e₁Dual x = x 1 := rfl

end TwoStepRat

/-- Explicit `ℚ`-bilinear double multiplication on `TwoStepRat × Module.Dual ℚ TwoStepRat`
given by `(x, a) * (y, b) = (x * y, z ↦ -a (y * z))`. -/
def twoStepDoubleMul :
    (TwoStepRat × Module.Dual ℚ TwoStepRat) →ₗ[ℚ]
      (TwoStepRat × Module.Dual ℚ TwoStepRat) →ₗ[ℚ]
        (TwoStepRat × Module.Dual ℚ TwoStepRat) :=
  LinearMap.mk₂ ℚ
    (fun u v ↦ (u.1 * v.1, -(u.2 ∘ₗ regLeftMul ℚ TwoStepRat v.1)))
    (fun u₁ u₂ v ↦ by
      ext
      · simp [add_mul]
      · simp only [Prod.snd_add, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply]
        abel)
    (fun c u v ↦ by
      ext
      · simp [smul_mul_assoc]
      · simp)
    (fun u v₁ v₂ ↦ by
      ext
      · simp [mul_add]
      · simp only [Prod.snd_add, Prod.fst_add, LinearMap.neg_apply, LinearMap.add_apply,
          LinearMap.comp_apply, map_add]
        abel)
    (fun c u v ↦ by
      ext
      · simp [mul_smul_comm]
      · simp [map_smul])

@[simp, grind =]
theorem twoStepDoubleMul_apply (u v : TwoStepRat × Module.Dual ℚ TwoStepRat) :
    twoStepDoubleMul u v = (u.1 * v.1, -(u.2 ∘ₗ regLeftMul ℚ TwoStepRat v.1)) := rfl

/-- Positive `[Nontrivial]` witness: `twoStepDoubleMul` on `TwoStepRat × Module.Dual ℚ TwoStepRat`
is a nontrivial non-abelian double construction of a commutative Connes cocycle over `ℚ` with both
pure-subalgebra (`(e₀, 0) * (e₀, 0) = (e₁, 0) ≠ 0`) and cross-term (`(0, e₁*) * (e₀, 0) ≠ 0`)
multiplications nonzero. -/
theorem isDoubleConnesConstruction_twoStepDoubleMul :
    IsDoubleConnesConstruction
      (0 : Module.Dual ℚ TwoStepRat →ₗ[ℚ]
        Module.Dual ℚ TwoStepRat →ₗ[ℚ] Module.Dual ℚ TwoStepRat)
      twoStepDoubleMul ∧
    twoStepDoubleMul (TwoStepRat.e₀, 0) (TwoStepRat.e₀, 0) ≠ 0 ∧
    twoStepDoubleMul (0, TwoStepRat.e₁Dual) (TwoStepRat.e₀, 0) ≠ 0 := by
  have htriple_r : ∀ x y z : TwoStepRat, x * (y * z) = 0 := fun x y z ↦ by
    ext i; fin_cases i <;> simp
  have htriple_l : ∀ x y z : TwoStepRat, x * y * z = 0 := fun x y z ↦ by
    rw [mul_assoc, htriple_r]
  refine ⟨⟨fun _ _ _ ↦ rfl, fun u v w ↦ ?_, fun x y ↦ ?_, fun a b ↦ ?_, fun u v w ↦ ?_⟩, ?_, ?_⟩
  · apply Prod.ext
    · exact mul_assoc u.1 v.1 w.1
    · ext z
      simp only [twoStepDoubleMul_apply, LinearMap.neg_apply, LinearMap.comp_apply,
        regLeftMul_apply, htriple_r v.1 w.1 z, htriple_l v.1 w.1 z, map_zero, neg_zero]
  · apply Prod.ext <;> simp
  · apply Prod.ext <;> simp
  · rcases u with ⟨x, a⟩; rcases v with ⟨y, b⟩; rcases w with ⟨z, c⟩
    simp only [twoStepDoubleMul_apply, doublePairing_apply, LinearMap.neg_apply,
      LinearMap.comp_apply, regLeftMul_apply]
    abel
  · intro h
    have h1 := congrFun (congrArg Prod.fst h) 1
    simp at h1
  · intro h
    have h2 : (twoStepDoubleMul (0, TwoStepRat.e₁Dual) (TwoStepRat.e₀, 0)).2 TwoStepRat.e₀ = 0 := by
      rw [h]; rfl
    simp at h2

/-- Negative `[Nontrivial]` witness for `IsConnesCompatible`: on `TwoStepRat × Dual`, `(0, 0)` is
not Connes-compatible with `doubleBilinPairing twoStepDoubleMul`. -/
theorem not_isConnesCompatible_zero_twoStepDouble :
    let h := isDoubleConnesConstruction_twoStepDoubleMul.1
    let _ := h.doubleNonUnitalRing
    ¬ IsConnesCompatible (doubleBilinPairing twoStepDoubleMul) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  let h := isDoubleConnesConstruction_twoStepDoubleMul.1
  let _ := h.doubleNonUnitalRing
  change ¬ IsConnesCompatible (doubleBilinPairing twoStepDoubleMul) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
  intro hcomp
  have hc := hcomp.omega_succ ⟨(TwoStepRat.e₀, 0)⟩ ⟨(TwoStepRat.e₀, 0)⟩ ⟨(0, TwoStepRat.e₁Dual)⟩
  change doubleBilinPairing twoStepDoubleMul 0 ⟨(0, TwoStepRat.e₁Dual)⟩ =
    -doubleBilinPairing twoStepDoubleMul ⟨(TwoStepRat.e₀, 0)⟩
      (⟨(0, TwoStepRat.e₁Dual)⟩ * ⟨(TwoStepRat.e₀, 0)⟩) at hc
  simp [doubleBilinPairing_apply] at hc

/-- Negative `[Nontrivial]` witness for `IsDoubleConnesConstruction`: equipping
`TwoStepRat × Module.Dual ℚ TwoStepRat` with the naive direct-product multiplication `(x * y, 0)`
violates the Connes cocycle condition for `doublePairing ℚ TwoStepRat`. -/
theorem not_isDoubleConnesConstruction_prodMul :
    let prodMul : (TwoStepRat × Module.Dual ℚ TwoStepRat) →ₗ[ℚ]
        (TwoStepRat × Module.Dual ℚ TwoStepRat) →ₗ[ℚ]
          (TwoStepRat × Module.Dual ℚ TwoStepRat) :=
      LinearMap.mk₂ ℚ (fun u v ↦ (u.1 * v.1, 0))
        (fun _ _ _ ↦ by ext <;> simp [add_mul])
        (fun _ _ _ ↦ by ext <;> simp [smul_mul_assoc])
        (fun _ _ _ ↦ by ext <;> simp [mul_add])
        (fun _ _ _ ↦ by ext <;> simp [mul_smul_comm])
    ¬ IsDoubleConnesConstruction (0 : Module.Dual ℚ TwoStepRat →ₗ[ℚ]
        Module.Dual ℚ TwoStepRat →ₗ[ℚ] Module.Dual ℚ TwoStepRat) prodMul := by
  let prodMul : (TwoStepRat × Module.Dual ℚ TwoStepRat) →ₗ[ℚ]
      (TwoStepRat × Module.Dual ℚ TwoStepRat) →ₗ[ℚ]
        (TwoStepRat × Module.Dual ℚ TwoStepRat) :=
    LinearMap.mk₂ ℚ (fun u v ↦ (u.1 * v.1, 0))
      (fun _ _ _ ↦ by ext <;> simp [add_mul])
      (fun _ _ _ ↦ by ext <;> simp [smul_mul_assoc])
      (fun _ _ _ ↦ by ext <;> simp [mul_add])
      (fun _ _ _ ↦ by ext <;> simp [mul_smul_comm])
  change ¬ IsDoubleConnesConstruction 0 prodMul
  intro hD
  have hcoc := hD.cocycle (TwoStepRat.e₀, 0) (TwoStepRat.e₀, 0) (0, TwoStepRat.e₁Dual)
  simp [prodMul, doublePairing_apply] at hcoc

/-! #### Characteristic-`2` Counterexample Demonstrating Sharpness of `char ≠ 2` -/

/-- Two-dimensional non-unital associative `ZMod 2`-algebra on `Fin 2 → ZMod 2` with
`e₀ * e₀ = e₀`, `e₀ * e₁ = e₁`, `e₁ * e₀ = 0`, `e₁ * e₁ = 0` (`(x * y) i = x 0 * y i`). -/
def CharTwoCounterexample : Type := Fin 2 → ZMod 2

namespace CharTwoCounterexample

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Extensionality for `CharTwoCounterexample`. -/
@[ext] theorem ext {x y : CharTwoCounterexample} (h : ∀ i : Fin 2, x i = y i) : x = y := funext h

/-- Additive group structure on `CharTwoCounterexample`. -/
instance instAddCommGroup : AddCommGroup CharTwoCounterexample :=
  inferInstanceAs (AddCommGroup (Fin 2 → ZMod 2))

/-- `ZMod 2`-module structure on `CharTwoCounterexample`. -/
instance instModule : Module (ZMod 2) CharTwoCounterexample :=
  inferInstanceAs (Module (ZMod 2) (Fin 2 → ZMod 2))

/-- `CharTwoCounterexample` is nontrivial. -/
instance instNontrivial : Nontrivial CharTwoCounterexample :=
  inferInstanceAs (Nontrivial (Fin 2 → ZMod 2))

/-- `CharTwoCounterexample` is finite-dimensional over `ZMod 2`. -/
instance instFiniteDimensional : FiniteDimensional (ZMod 2) CharTwoCounterexample :=
  inferInstanceAs (FiniteDimensional (ZMod 2) (Fin 2 → ZMod 2))

@[simp] theorem zero_apply (i : Fin 2) : (0 : CharTwoCounterexample) i = 0 := rfl

@[simp] theorem add_apply (x y : CharTwoCounterexample) (i : Fin 2) : (x + y) i = x i + y i := rfl

@[simp] theorem neg_apply (x : CharTwoCounterexample) (i : Fin 2) : (-x) i = -x i := rfl

@[simp] theorem smul_apply (c : ZMod 2) (x : CharTwoCounterexample) (i : Fin 2) :
    (c • x) i = c * x i := rfl

/-- Left-projection multiplication `(x * y) i = x 0 * y i` (`e₀ * e₀ = e₀`, `e₀ * e₁ = e₁`). -/
def mulOp (x y : CharTwoCounterexample) : CharTwoCounterexample := fun i ↦ x 0 * y i

/-- `NonUnitalRing` instance on `CharTwoCounterexample`. -/
instance instNonUnitalRing : NonUnitalRing CharTwoCounterexample where
  toAddCommGroup := instAddCommGroup
  mul := mulOp
  left_distrib x y z := by ext i; exact mul_add (x 0) (y i) (z i)
  right_distrib x y z := by ext i; exact add_mul (x 0) (y 0) (z i)
  zero_mul x := by ext i; exact zero_mul (x i)
  mul_zero x := by ext i; exact mul_zero (x 0)
  mul_assoc x y z := by ext i; exact mul_assoc (x 0) (y 0) (z i)

@[simp] theorem mul_apply (x y : CharTwoCounterexample) (i : Fin 2) : (x * y) i = x 0 * y i := rfl

/-- Left scalar-multiplication compatibility on `CharTwoCounterexample`. -/
instance instIsScalarTower :
    IsScalarTower (ZMod 2) CharTwoCounterexample CharTwoCounterexample where
  smul_assoc c x y := by ext i; exact mul_assoc c (x 0) (y i)

/-- Right scalar-multiplication compatibility on `CharTwoCounterexample`. -/
instance instSMulCommClass :
    SMulCommClass (ZMod 2) CharTwoCounterexample CharTwoCounterexample where
  smul_comm c x y := by ext i; simp [mul_left_comm]

/-- First standard basis vector `e₀` (`e₀ * e₀ = e₀`, `e₀ * e₁ = e₁`). -/
def e₀ : CharTwoCounterexample := fun i ↦ if i = 0 then 1 else 0

/-- Second standard basis vector `e₁` (`e₀ * e₁ = e₁`). -/
def e₁ : CharTwoCounterexample := fun i ↦ if i = 1 then 1 else 0

@[simp] theorem e₀_apply (i : Fin 2) : e₀ i = if i = 0 then 1 else 0 := rfl

@[simp] theorem e₁_apply (i : Fin 2) : e₁ i = if i = 1 then 1 else 0 := rfl

/-- Standard hyperbolic symmetric bilinear form `ω x y = x 0 * y 1 + x 1 * y 0` on
`CharTwoCounterexample`. -/
def omega : CharTwoCounterexample →ₗ[ZMod 2] CharTwoCounterexample →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.mk₂ (ZMod 2) (fun x y ↦ x 0 * y 1 + x 1 * y 0)
    (fun x₁ x₂ y ↦ by dsimp; ring)
    (fun c x y ↦ by dsimp; ring)
    (fun x y₁ y₂ ↦ by dsimp; ring)
    (fun c x y ↦ by dsimp; ring)

@[simp] theorem omega_apply (x y : CharTwoCounterexample) :
    omega x y = x 0 * y 1 + x 1 * y 0 := rfl

/-- Over `ZMod 2`, `omega` is a strongly nondegenerate (`LinearMap.ker omega = ⊥`) commutative
Connes cocycle on `CharTwoCounterexample`. -/
theorem isCommConnesCocycle_and_ker_eq_bot :
    IsCommConnesCocycle omega ∧ LinearMap.ker omega = ⊥ := by
  refine ⟨⟨fun x y ↦ by simp only [omega_apply]; ring, fun x y z ↦ ?_⟩, ?_⟩
  · simp only [omega_apply, mul_apply]
    have hsum :
        x 0 * y 0 * z 1 + x 0 * y 1 * z 0 +
          (y 0 * z 0 * x 1 + y 0 * z 1 * x 0) +
          (z 0 * x 0 * y 1 + z 0 * x 1 * y 0) =
        2 • (x 0 * y 0 * z 1 + x 0 * y 1 * z 0 + y 0 * z 0 * x 1) := by
      rw [two_nsmul]; ring
    rw [hsum, CharTwo.two_nsmul]
  · rw [LinearMap.ker_eq_bot]
    intro x y hxy
    ext i
    fin_cases i
    · simpa using LinearMap.congr_fun hxy e₁
    · simpa using LinearMap.congr_fun hxy e₀

/-- **Sharpness of `char ≠ 2`**: on `CharTwoCounterexample` over `ZMod 2`, although `omega` is a
nondegenerate commutative Connes cocycle on a finite-dimensional algebra, the unique
Connes-compatible operations `(succ, prec)` fail the anti-dendriform axiom `(A1)` (`prec_prec`):
hence no `AntiDendriformRing` structure on `CharTwoCounterexample` has Connes-compatible
`(succ, prec)`. -/
theorem not_antiDendriform_of_charTwo :
    IsCommConnesCocycle omega ∧
    LinearMap.ker omega = ⊥ ∧
    (∃! p : (CharTwoCounterexample → CharTwoCounterexample → CharTwoCounterexample) ×
        (CharTwoCounterexample → CharTwoCounterexample → CharTwoCounterexample),
      IsConnesCompatible omega p.1 p.2) ∧
    (∀ succ prec : CharTwoCounterexample → CharTwoCounterexample → CharTwoCounterexample,
      IsConnesCompatible omega succ prec →
        succ e₁ (succ e₀ e₀) ≠ prec (prec e₁ e₀) e₀) ∧
    ¬ ∃ inst : AntiDendriformRing CharTwoCounterexample,
      IsConnesCompatible omega (@AntiDendriformRing.succ _ inst)
        (@AntiDendriformRing.prec _ inst) := by
  rcases isCommConnesCocycle_and_ker_eq_bot with ⟨hcoc, hker⟩
  let e := connesDualEquivOfKerEqBot (k := ZMod 2) (A := CharTwoCounterexample) hker
  have hcomp_e : IsConnesCompatible omega (fun x y ↦ connesSucc e x y)
      (fun x y ↦ connesPrec e x y) :=
    isConnesCompatible_connesSucc_connesPrec e (fun _ _ ↦ rfl)
  have hrefute : ∀ succ prec, IsConnesCompatible omega succ prec →
      succ e₁ (succ e₀ e₀) ≠ prec (prec e₁ e₀) e₀ := by
    intro succ prec hcomp heq
    have h1 : omega (succ e₁ (succ e₀ e₀)) e₀ = 0 := by
      rw [hcomp.omega_succ, hcomp.omega_succ, neg_neg]
      have hmul : e₀ * e₁ * e₀ = 0 := by ext i; fin_cases i <;> simp
      rw [hmul, map_zero]
    have h2 : omega (prec (prec e₁ e₀) e₀) e₀ = 1 := by
      rw [hcomp.omega_prec, hcomp.omega_prec, neg_neg]; simp
    rw [heq, h2] at h1
    exact one_ne_zero h1
  refine ⟨hcoc, hker, ?_, hrefute, ?_⟩
  · refine ⟨(fun x y ↦ connesSucc e x y, fun x y ↦ connesPrec e x y), hcomp_e, ?_⟩
    rintro ⟨s', p'⟩ h'
    have hu := h'.unique_of_ker_eq_bot hker hcomp_e
    exact Prod.ext hu.1 hu.2
  · rintro ⟨inst, hcomp⟩
    exact hrefute _ _ hcomp (@AntiDendriformRing.prec_prec _ inst e₁ e₀ e₀)

end CharTwoCounterexample

end Witnesses

end NonUnitalAlgebra
