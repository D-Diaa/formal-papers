module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.RingTheory.Unramified.Diagonal

/-!
# Frobenius Twists, Iterated Relative Frobenius, and the Grothendieck–Radu–André Criterion

For a commutative semiring `R` of exponential characteristic `p`, `n : ℕ`, and a commutative
`R`-algebra `S`, base-changing `S` along `iterateFrobenius R p n` yields the `n`-th Frobenius
twist `Algebra.FrobeniusTwist R p n S` (`S^{(p^n)} := R ⊗_{R_{[p^n]}} S`), the iterated relative
Frobenius `Algebra.iterRelFrobenius R p n S : FrobeniusTwist R p n S →ₐ[R] S`
(`r ⊗ s ↦ r • s ^ p ^ n`, with `n = 1` giving `Algebra.relFrobenius R p S`), and the right
companion map `Algebra.frobeniusTwistRightHom R p n S` (`s ↦ 1 ⊗ s`). We prove functoriality,
degenerate equivalences at `n = 0` and `p = 1`, `iterateFrobenius` intertwining, the Zariski
homeomorphism `Algebra.iterRelFrobeniusPrimeHomeomorph`, derivation vanishing in prime
characteristic, the Grothendieck–Radu–André isomorphism for étale algebras and localizations, the
Radu–André `List.TFAE` criterion, and `[Nontrivial]` sharpness witnesses over `ZMod 2`.

## Main declarations

- `Algebra.FrobeniusRing`, `Algebra.toFrobeniusRing`, `Algebra.ofFrobeniusRing`,
  `Algebra.FrobeniusTwist`, `Algebra.FrobeniusTwist.tmul`, `Algebra.FrobeniusTwist.liftAddHom`:
  diamond-free base copy `R_{[p^n]}` and `n`-th Frobenius twist `R ⊗[FrobeniusRing R p n] S`.
- `Algebra.iterRelFrobenius`, `Algebra.relFrobenius`, `Algebra.frobeniusTwistRightHom`,
  `Algebra.FrobeniusTwist.map`, `Algebra.FrobeniusTwist.congr`,
  `Algebra.frobeniusTwistZeroEquiv`, `Algebra.frobeniusTwistOneCharEquiv`,
  `Algebra.iterRelFrobeniusPrimeHomeomorph`: relative Frobenii, functoriality, degenerate
  equivalences, and Zariski homeomorphism on `PrimeSpectrum`.
- `Algebra.derivation_apply_iterRelFrobenius_eq_zero`,
  `Algebra.formallyUnramified_of_iterRelFrobenius_surjective`,
  `Algebra.Etale.bijective_iterRelFrobenius`, `Algebra.Etale.iterRelFrobeniusEquiv`,
  `Algebra.Etale.relFrobeniusEquiv`, `IsLocalization.bijective_iterRelFrobenius`,
  `IsLocalization.iterRelFrobeniusEquiv`, `Algebra.tfae_etale_relFrobenius`: derivation vanishing,
  Grothendieck–Radu–André isomorphisms, and Radu–André `List.TFAE` criterion.
- `Algebra.bijective_relFrobenius_zmod_two_prod`,
  `Algebra.bijective_relFrobenius_localizationAway_X_zmod_two`,
  `Algebra.not_surjective_relFrobenius_polynomial_zmod_two`,
  `Algebra.not_injective_relFrobenius_dualNumber_zmod_two`,
  `Algebra.not_surjective_relFrobenius_dualNumber_zmod_two`: `[Nontrivial]` sharpness witnesses.
-/

@[expose] public section

open scoped TensorProduct

namespace Algebra

/-! ### Iterated Frobenius base ring synonym `R_{[p^n]}` -/

section FrobeniusRingCarrier

/-- Copy `R_{[p^n]}` of `R` indexed by `p, n : ℕ`, carrying the left `a ↦ a ^ p ^ n` action on `R`
and the right `algebraMap R S` action on any `R`-algebra `S` without typeclass diamonds. -/
def FrobeniusRing (R : Type*) : ℕ → ℕ → Type _ := Function.const ℕ (Function.const ℕ R)

theorem frobeniusRing_def (R : Type*) (p n : ℕ) : FrobeniusRing R p n = R := rfl

/-- Canonical `CommSemiring` structure on `FrobeniusRing R p n` inherited from `R`. -/
instance instCommSemiringFrobeniusRing (R : Type*) [CommSemiring R] (p n : ℕ) :
    CommSemiring (FrobeniusRing R p n) := inferInstanceAs (CommSemiring R)

/-- Canonical `CommRing` structure on `FrobeniusRing R p n` inherited from `R`. -/
instance instCommRingFrobeniusRing (R : Type*) [CommRing R] (p n : ℕ) :
    CommRing (FrobeniusRing R p n) := inferInstanceAs (CommRing R)

/-- `FrobeniusRing R p n` is a subsingleton whenever `R` is. -/
instance instSubsingletonFrobeniusRing (R : Type*) [Subsingleton R] (p n : ℕ) :
    Subsingleton (FrobeniusRing R p n) := inferInstanceAs (Subsingleton R)

/-- `FrobeniusRing R p n` is nontrivial whenever `R` is. -/
instance instNontrivialFrobeniusRing (R : Type*) [Nontrivial R] (p n : ℕ) :
    Nontrivial (FrobeniusRing R p n) := inferInstanceAs (Nontrivial R)

end FrobeniusRingCarrier

section FrobeniusRing

variable (R : Type*) [CommSemiring R] (p n : ℕ)

/-- `FrobeniusRing R p n` has exponential characteristic `p` whenever `R` does. -/
instance instExpCharFrobeniusRing [ExpChar R p] : ExpChar (FrobeniusRing R p n) p :=
  inferInstanceAs (ExpChar R p)

/-- The canonical semiring isomorphism `R ≃+* FrobeniusRing R p n` into `R_{[p^n]}`. -/
def toFrobeniusRing : R ≃+* FrobeniusRing R p n := RingEquiv.refl R

theorem toFrobeniusRing_def : toFrobeniusRing R p n = RingEquiv.refl R := rfl

/-- The canonical semiring isomorphism `FrobeniusRing R p n ≃+* R` unwrapping `R_{[p^n]}`. -/
def ofFrobeniusRing : FrobeniusRing R p n ≃+* R := RingEquiv.refl R

theorem ofFrobeniusRing_def : ofFrobeniusRing R p n = RingEquiv.refl R := rfl

variable {R} in
@[simp, grind =] theorem ofFrobeniusRing_toFrobeniusRing (r : R) :
    ofFrobeniusRing R p n (toFrobeniusRing R p n r) = r := rfl

variable {R} in
@[simp, grind =] theorem toFrobeniusRing_ofFrobeniusRing (x : FrobeniusRing R p n) :
    toFrobeniusRing R p n (ofFrobeniusRing R p n x) = x := rfl

@[simp] theorem symm_toFrobeniusRing : (toFrobeniusRing R p n).symm = ofFrobeniusRing R p n := rfl

@[simp] theorem symm_ofFrobeniusRing : (ofFrobeniusRing R p n).symm = toFrobeniusRing R p n := rfl

/-- Left `FrobeniusRing R p n`-algebra structure on `R` via `iterateFrobenius R p n`. -/
instance (priority := 1100) instAlgebraFrobeniusRingSelf [ExpChar R p] :
    Algebra (FrobeniusRing R p n) R :=
  ((iterateFrobenius R p n).comp (ofFrobeniusRing R p n).toRingHom).toAlgebra

/-- Scalar tower compatibility for the Frobenius `FrobeniusRing R p n`-action on `R`. -/
instance instIsScalarTowerFrobeniusRingSelf [ExpChar R p] :
    IsScalarTower (FrobeniusRing R p n) R R := IsScalarTower.of_algebraMap_eq' rfl

/-- Right `FrobeniusRing R p n`-algebra structure on `S` via `algebraMap R S`. -/
instance (priority := 900) instAlgebraFrobeniusRingRight
    (S : Type*) [CommSemiring S] [Algebra R S] : Algebra (FrobeniusRing R p n) S :=
  ((algebraMap R S).comp (ofFrobeniusRing R p n).toRingHom).toAlgebra

@[simp] theorem algebraMap_frobeniusRing_self_apply [ExpChar R p] (x : FrobeniusRing R p n) :
    algebraMap (FrobeniusRing R p n) R x = ofFrobeniusRing R p n x ^ p ^ n := rfl

@[simp] theorem algebraMap_frobeniusRing_right_apply (S : Type*) [CommSemiring S] [Algebra R S]
    (x : FrobeniusRing R p n) :
    algebraMap (FrobeniusRing R p n) S x = algebraMap R S (ofFrobeniusRing R p n x) := rfl

end FrobeniusRing

/-! ### Iterated Frobenius twist, iterated relative Frobenius, and companion homomorphism -/

section FrobeniusTwistDefs

variable (R : Type*) [CommSemiring R] (p n : ℕ) [ExpChar R p]
  (S : Type*) [CommSemiring S] [Algebra R S]

/-- The `n`-th Frobenius twist `S^{(p^n)} := R ⊗[FrobeniusRing R p n] S` of an `R`-algebra `S`. -/
def FrobeniusTwist : Type _ := R ⊗[FrobeniusRing R p n] S

theorem frobeniusTwist_def : FrobeniusTwist R p n S = (R ⊗[FrobeniusRing R p n] S) := rfl

/-- Commutative semiring structure on `FrobeniusTwist R p n S`. -/
noncomputable instance FrobeniusTwist.instCommSemiring : CommSemiring (FrobeniusTwist R p n S) :=
  inferInstanceAs (CommSemiring (R ⊗[FrobeniusRing R p n] S))

/-- Left-factor `R`-algebra structure on `FrobeniusTwist R p n S` (`r ↦ r ⊗ₜ 1`). -/
noncomputable instance FrobeniusTwist.instAlgebra : Algebra R (FrobeniusTwist R p n S) :=
  inferInstanceAs (Algebra R (R ⊗[FrobeniusRing R p n] S))

/-- When `S` is a subsingleton, `FrobeniusTwist R p n S` is a subsingleton. -/
instance FrobeniusTwist.instSubsingleton [Subsingleton S] : Subsingleton (FrobeniusTwist R p n S) :=
  inferInstanceAs (Subsingleton (R ⊗[FrobeniusRing R p n] S))

end FrobeniusTwistDefs

/-- Commutative ring structure on `FrobeniusTwist R p n S` over commutative rings `R` and `S`. -/
noncomputable instance FrobeniusTwist.instCommRing
    (R : Type*) [CommRing R] (p n : ℕ) [ExpChar R p] (S : Type*) [CommRing S] [Algebra R S] :
    CommRing (FrobeniusTwist R p n S) :=
  inferInstanceAs (CommRing (R ⊗[FrobeniusRing R p n] S))

section FrobeniusTwistAPI

variable (R : Type*) [CommSemiring R] (p n : ℕ) [ExpChar R p]
  {S : Type*} [CommSemiring S] [Algebra R S]

/-- Pure tensor `r ⊗ s` in the `n`-th Frobenius twist `FrobeniusTwist R p n S`. -/
def FrobeniusTwist.tmul (r : R) (s : S) : FrobeniusTwist R p n S := r ⊗ₜ[FrobeniusRing R p n] s

theorem FrobeniusTwist.tmul_def (r : R) (s : S) :
    FrobeniusTwist.tmul R p n r s = (r ⊗ₜ[FrobeniusRing R p n] s) := rfl

/-- Balanced Frobenius relation `r₁ ⊗ (a • s) = (a ^ p ^ n * r₁) ⊗ s` in the Frobenius twist. -/
@[simp, grind =]
theorem FrobeniusTwist.tmul_smul_eq_pow_mul_tmul (r₁ a : R) (s : S) :
    FrobeniusTwist.tmul R p n r₁ (a • s) = FrobeniusTwist.tmul R p n (a ^ p ^ n * r₁) s := by
  change r₁ ⊗ₜ[FrobeniusRing R p n] (a • s) = (a ^ p ^ n * r₁) ⊗ₜ[FrobeniusRing R p n] s
  have ha : a • s = (toFrobeniusRing R p n a) • s := Algebra.smul_def a s
  rw [ha, TensorProduct.tmul_smul, TensorProduct.smul_tmul']; rfl

@[simp] theorem FrobeniusTwist.algebraMap_apply (r : R) :
    algebraMap R (FrobeniusTwist R p n S) r = FrobeniusTwist.tmul R p n r 1 := rfl

@[simp, grind =] theorem FrobeniusTwist.smul_tmul (a r : R) (s : S) :
    a • FrobeniusTwist.tmul R p n r s = FrobeniusTwist.tmul R p n (a * r) s :=
  TensorProduct.smul_tmul' a r s

@[simp, grind =] theorem FrobeniusTwist.tmul_mul_tmul (r₁ r₂ : R) (s₁ s₂ : S) :
    FrobeniusTwist.tmul R p n r₁ s₁ * FrobeniusTwist.tmul R p n r₂ s₂ =
      FrobeniusTwist.tmul R p n (r₁ * r₂) (s₁ * s₂) :=
  Algebra.TensorProduct.tmul_mul_tmul r₁ r₂ s₁ s₂

@[simp, grind =] theorem FrobeniusTwist.tmul_pow (r : R) (s : S) (k : ℕ) :
    FrobeniusTwist.tmul R p n r s ^ k = FrobeniusTwist.tmul R p n (r ^ k) (s ^ k) :=
  Algebra.TensorProduct.tmul_pow r s k

@[simp, grind =] theorem FrobeniusTwist.tmul_add (r : R) (s₁ s₂ : S) :
    FrobeniusTwist.tmul R p n r (s₁ + s₂) =
      FrobeniusTwist.tmul R p n r s₁ + FrobeniusTwist.tmul R p n r s₂ :=
  TensorProduct.tmul_add r s₁ s₂

@[simp, grind =] theorem FrobeniusTwist.add_tmul (r₁ r₂ : R) (s : S) :
    FrobeniusTwist.tmul R p n (r₁ + r₂) s =
      FrobeniusTwist.tmul R p n r₁ s + FrobeniusTwist.tmul R p n r₂ s :=
  TensorProduct.add_tmul r₁ r₂ s

@[simp, grind =] theorem FrobeniusTwist.tmul_zero (r : R) :
    FrobeniusTwist.tmul R p n r (0 : S) = 0 := TensorProduct.tmul_zero S r

@[simp, grind =] theorem FrobeniusTwist.zero_tmul (s : S) :
    FrobeniusTwist.tmul R p n (0 : R) s = 0 := TensorProduct.zero_tmul R s

theorem FrobeniusTwist.one_def : (1 : FrobeniusTwist R p n S) = FrobeniusTwist.tmul R p n 1 1 := rfl

variable {R p n} in
/-- Induction principle for `FrobeniusTwist R p n S` via pure tensors and addition. -/
@[elab_as_elim]
theorem FrobeniusTwist.induction_on {motive : FrobeniusTwist R p n S → Prop}
    (z : FrobeniusTwist R p n S)
    (tmul : ∀ (r : R) (s : S), motive (FrobeniusTwist.tmul R p n r s))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.inductionOn z tmul add

variable {R} in
/-- Additive lift out of `FrobeniusTwist R p n S` when `f (a ^ p ^ n * r) s = f r (a • s)`. -/
noncomputable def FrobeniusTwist.liftAddHom {P : Type*} [AddCommMonoid P] (f : R →+ S →+ P)
    (hf : ∀ (a r : R) (s : S), f (a ^ p ^ n * r) s = f r (a • s)) :
    FrobeniusTwist R p n S →+ P :=
  TensorProduct.liftAddHom f fun a r s ↦ by
    rw [show (a : FrobeniusRing R p n) • s = (ofFrobeniusRing R p n a) • s from
      (Algebra.smul_def (ofFrobeniusRing R p n a) s).symm]
    exact hf (ofFrobeniusRing R p n a) r s

variable {R} in
theorem FrobeniusTwist.liftAddHom_def {P : Type*} [AddCommMonoid P] (f : R →+ S →+ P)
    (hf : ∀ (a r : R) (s : S), f (a ^ p ^ n * r) s = f r (a • s)) :
    FrobeniusTwist.liftAddHom p n f hf = TensorProduct.liftAddHom f (fun a r s ↦ by
      rw [show (a : FrobeniusRing R p n) • s = (ofFrobeniusRing R p n a) • s from
        (Algebra.smul_def (ofFrobeniusRing R p n a) s).symm]
      exact hf (ofFrobeniusRing R p n a) r s) := rfl

variable {R} in
@[simp, grind =] theorem FrobeniusTwist.liftAddHom_tmul {P : Type*} [AddCommMonoid P]
    (f : R →+ S →+ P) (hf : ∀ (a r : R) (s : S), f (a ^ p ^ n * r) s = f r (a • s))
    (r : R) (s : S) : FrobeniusTwist.liftAddHom p n f hf (FrobeniusTwist.tmul R p n r s) = f r s :=
  rfl

variable {R p n} in
/-- `R`-algebra homomorphisms from `FrobeniusTwist R p n S` are determined on `tmul 1 s`. -/
@[ext]
theorem FrobeniusTwist.algHom_ext {T : Type*} [CommSemiring T] [Algebra R T]
    {f g : FrobeniusTwist R p n S →ₐ[R] T}
    (h : ∀ s : S, f (FrobeniusTwist.tmul R p n 1 s) = g (FrobeniusTwist.tmul R p n 1 s)) :
    f = g :=
  AlgHom.ext fun z ↦ FrobeniusTwist.induction_on z
    (fun r s ↦ by rw [← mul_one r, ← FrobeniusTwist.smul_tmul, map_smul, map_smul, h s])
    fun x y hx hy ↦ by rw [map_add, map_add, hx, hy]

end FrobeniusTwistAPI

section RelativeFrobenius

private lemma add_pow_expChar_pow_of_algebra (R : Type*) [CommSemiring R] (p n : ℕ)
    [hR : ExpChar R p] {S : Type*} [CommSemiring S] [Algebra R S] (x y : S) :
    (x + y) ^ p ^ n = x ^ p ^ n + y ^ p ^ n := by
  rcases hR with _ | hp
  · simp
  · obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp x y n
    rw [hr, ← map_natCast (algebraMap R S), CharP.cast_eq_zero, map_zero]; simp

private lemma sub_pow_expChar_pow_of_algebra (R : Type*) [CommRing R] (p n : ℕ) [ExpChar R p]
    {T : Type*} [CommRing T] [Algebra R T] (x y : T) :
    (x - y) ^ p ^ n = x ^ p ^ n - y ^ p ^ n := by
  rw [eq_sub_iff_add_eq, ← add_pow_expChar_pow_of_algebra R p n, sub_add_cancel]

variable (R : Type*) [CommSemiring R] (p n : ℕ) [ExpChar R p]
  (S : Type*) [CommSemiring S] [Algebra R S]

/-- The `n`-fold iterated relative Frobenius `R`-algebra homomorphism
`F_{S/R}^{(n)} : FrobeniusTwist R p n S →ₐ[R] S` sending `tmul r s ↦ r • s ^ p ^ n`. -/
noncomputable def iterRelFrobenius : FrobeniusTwist R p n S →ₐ[R] S :=
  let g : FrobeniusTwist R p n S →+ S :=
    FrobeniusTwist.liftAddHom p n
      { toFun := fun r ↦
          { toFun := fun s ↦ r • s ^ p ^ n
            map_zero' := by rw [zero_pow (expChar_pow_pos R p n).ne', smul_zero]
            map_add' := fun s₁ s₂ ↦ by rw [add_pow_expChar_pow_of_algebra R p n, smul_add] }
        map_zero' := by ext s; simp
        map_add' := fun r₁ r₂ ↦ by ext s; simp [add_smul] }
      fun a r s ↦ by
        dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, mul_pow,
          ← map_pow (algebraMap R S), map_mul]; ring
  { toFun := g
    map_one' := by change g (FrobeniusTwist.tmul R p n 1 1) = 1; simp [g]
    map_mul' := fun x y ↦ FrobeniusTwist.induction_on x
      (fun r₁ s₁ ↦ FrobeniusTwist.induction_on y
        (fun r₂ s₂ ↦ by
          rw [FrobeniusTwist.tmul_mul_tmul]
          simp only [g, FrobeniusTwist.liftAddHom_tmul, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
            mul_pow, Algebra.smul_def, map_mul]; ring)
        fun y₁ y₂ hy₁ hy₂ ↦ by rw [mul_add, map_add, map_add, hy₁, hy₂, mul_add])
      fun x₁ x₂ hx₁ hx₂ ↦ by rw [add_mul, map_add, map_add, hx₁, hx₂, add_mul]
    map_zero' := g.map_zero
    map_add' := g.map_add
    commutes' := fun r ↦ by
      rw [FrobeniusTwist.algebraMap_apply]; simp [g, Algebra.algebraMap_eq_smul_one] }

/-- The single-step relative Frobenius `R`-algebra homomorphism `F_{S/R} := F_{S/R}^{(1)}`. -/
noncomputable def relFrobenius : FrobeniusTwist R p 1 S →ₐ[R] S := iterRelFrobenius R p 1 S

theorem relFrobenius_def : relFrobenius R p S = iterRelFrobenius R p 1 S := rfl

/-- Right companion semiring homomorphism `ψ_{S/R}^{(n)} : S →+* FrobeniusTwist R p n S`. -/
def frobeniusTwistRightHom : S →+* FrobeniusTwist R p n S :=
  (Algebra.TensorProduct.includeRight :
    S →ₐ[FrobeniusRing R p n] R ⊗[FrobeniusRing R p n] S).toRingHom

theorem frobeniusTwistRightHom_def : frobeniusTwistRightHom R p n S =
    (Algebra.TensorProduct.includeRight : S →ₐ[FrobeniusRing R p n] _).toRingHom := rfl

variable {S}

@[simp, grind =] theorem iterRelFrobenius_tmul (r : R) (s : S) :
    iterRelFrobenius R p n S (FrobeniusTwist.tmul R p n r s) = r • s ^ p ^ n := rfl

@[simp, grind =] theorem relFrobenius_tmul (r : R) (s : S) :
    relFrobenius R p S (FrobeniusTwist.tmul R p 1 r s) = r • s ^ p := by
  change iterRelFrobenius R p 1 S (FrobeniusTwist.tmul R p 1 r s) = r • s ^ p
  rw [iterRelFrobenius_tmul, pow_one]

@[simp, grind =] theorem frobeniusTwistRightHom_apply (s : S) :
    frobeniusTwistRightHom R p n S s = FrobeniusTwist.tmul R p n 1 s := rfl

variable (S) in
/-- When `S` is nontrivial, `FrobeniusTwist R p n S` is nontrivial. -/
instance FrobeniusTwist.instNontrivial [Nontrivial S] : Nontrivial (FrobeniusTwist R p n S) :=
  (iterRelFrobenius R p n S).toRingHom.domain_nontrivial

variable (S) in
/-- `FrobeniusTwist R p n S` is nontrivial if and only if `S` is nontrivial. -/
@[simp]
theorem FrobeniusTwist.nontrivial_iff : Nontrivial (FrobeniusTwist R p n S) ↔ Nontrivial S :=
  ⟨fun h ↦ by contrapose! h; infer_instance, fun _ ↦ inferInstance⟩

variable (S) in
/-- If both `R` and `S` have exponential characteristic `p`, so does `FrobeniusTwist R p n S`. -/
instance FrobeniusTwist.instExpChar [hS : ExpChar S p] : ExpChar (FrobeniusTwist R p n S) p := by
  rcases hS with _ | hp
  · have : CharZero (FrobeniusTwist R 1 n S) := (iterRelFrobenius R 1 n S).toRingHom.charZero
    exact ExpChar.zero
  · have : CharP R p := (expChar_prime_iff R hp).mp ‹_›
    have : CharP (FrobeniusTwist R p n S) p :=
      ⟨fun m ↦ ⟨fun hm ↦ (CharP.cast_eq_zero_iff S p m).mp <| by
          rw [← map_natCast (iterRelFrobenius R p n S).toRingHom m, hm, map_zero],
        fun hpm ↦ by
          rw [← map_natCast (algebraMap R (FrobeniusTwist R p n S)) m,
            (CharP.cast_eq_zero_iff R p m).mpr hpm, map_zero]⟩⟩
    exact ExpChar.prime hp

end RelativeFrobenius

/-! ### Functoriality, degenerate cases, companion intertwining, and prime spectra -/

section FunctorialityAndSpectrum

variable (R : Type*) [CommSemiring R] (p n : ℕ) [ExpChar R p]
  {S T U : Type*} [CommSemiring S] [Algebra R S] [CommSemiring T] [Algebra R T]
  [CommSemiring U] [Algebra R U]

/-- Functoriality of the `n`-th Frobenius twist along `g : S →ₐ[R] T`. -/
noncomputable def FrobeniusTwist.map (g : S →ₐ[R] T) :
    FrobeniusTwist R p n S →ₐ[R] FrobeniusTwist R p n T :=
  Algebra.TensorProduct.map (AlgHom.id R R)
    { g.toRingHom with commutes' := fun x ↦ g.commutes (ofFrobeniusRing R p n x) }

theorem FrobeniusTwist.map_def (g : S →ₐ[R] T) :
    FrobeniusTwist.map R p n g = Algebra.TensorProduct.map (AlgHom.id R R)
      ({ g.toRingHom with commutes' := fun x ↦ g.commutes (ofFrobeniusRing R p n x) } :
        S →ₐ[FrobeniusRing R p n] T) := rfl

@[simp, grind =] theorem FrobeniusTwist.map_tmul (g : S →ₐ[R] T) (r : R) (s : S) :
    FrobeniusTwist.map R p n g (FrobeniusTwist.tmul R p n r s) =
      FrobeniusTwist.tmul R p n r (g s) := rfl

variable (S) in
/-- `FrobeniusTwist.map` preserves the identity `R`-algebra homomorphism. -/
@[simp] theorem FrobeniusTwist.map_id :
    FrobeniusTwist.map R p n (AlgHom.id R S) = AlgHom.id R (FrobeniusTwist R p n S) := by
  ext s; simp

/-- `FrobeniusTwist.map` preserves composition of `R`-algebra homomorphisms. -/
theorem FrobeniusTwist.map_comp (h : T →ₐ[R] U) (g : S →ₐ[R] T) :
    FrobeniusTwist.map R p n (h.comp g) =
      (FrobeniusTwist.map R p n h).comp (FrobeniusTwist.map R p n g) := by ext s; simp

/-- Congruence of `FrobeniusTwist` along an `R`-algebra isomorphism `e : S ≃ₐ[R] T`. -/
noncomputable def FrobeniusTwist.congr (e : S ≃ₐ[R] T) :
    FrobeniusTwist R p n S ≃ₐ[R] FrobeniusTwist R p n T :=
  AlgEquiv.ofAlgHom (FrobeniusTwist.map R p n e.toAlgHom)
    (FrobeniusTwist.map R p n e.symm.toAlgHom)
    (by rw [← FrobeniusTwist.map_comp, e.comp_symm, FrobeniusTwist.map_id])
    (by rw [← FrobeniusTwist.map_comp, e.symm_comp, FrobeniusTwist.map_id])

theorem FrobeniusTwist.congr_def (e : S ≃ₐ[R] T) :
    FrobeniusTwist.congr R p n e = AlgEquiv.ofAlgHom (FrobeniusTwist.map R p n e.toAlgHom)
      (FrobeniusTwist.map R p n e.symm.toAlgHom)
      (by rw [← FrobeniusTwist.map_comp, e.comp_symm, FrobeniusTwist.map_id])
      (by rw [← FrobeniusTwist.map_comp, e.symm_comp, FrobeniusTwist.map_id]) := rfl

@[simp, grind =] theorem FrobeniusTwist.congr_apply (e : S ≃ₐ[R] T) (z : FrobeniusTwist R p n S) :
    FrobeniusTwist.congr R p n e z = FrobeniusTwist.map R p n e.toAlgHom z := rfl

@[simp] theorem FrobeniusTwist.congr_symm (e : S ≃ₐ[R] T) :
    (FrobeniusTwist.congr R p n e).symm = FrobeniusTwist.congr R p n e.symm := rfl

variable (S) in
@[simp] theorem FrobeniusTwist.congr_refl :
    FrobeniusTwist.congr R p n (AlgEquiv.refl : S ≃ₐ[R] S) = AlgEquiv.refl := by ext z; simp

/-- `FrobeniusTwist.congr` respects composition of `R`-algebra equivalences. -/
theorem FrobeniusTwist.congr_trans (e₁ : S ≃ₐ[R] T) (e₂ : T ≃ₐ[R] U) :
    FrobeniusTwist.congr R p n (e₁.trans e₂) =
      (FrobeniusTwist.congr R p n e₁).trans (FrobeniusTwist.congr R p n e₂) := by
  ext z; simp [AlgEquiv.trans_apply, ← AlgHom.comp_apply, ← FrobeniusTwist.map_comp]; rfl

/-- Naturality of the iterated relative Frobenius along `g : S →ₐ[R] T`. -/
theorem iterRelFrobenius_comp_map (g : S →ₐ[R] T) :
    (iterRelFrobenius R p n T).comp (FrobeniusTwist.map R p n g) =
      g.comp (iterRelFrobenius R p n S) := by ext s; simp

@[simp, grind =] theorem iterRelFrobenius_map_apply (g : S →ₐ[R] T) (z : FrobeniusTwist R p n S) :
    iterRelFrobenius R p n T (FrobeniusTwist.map R p n g z) = g (iterRelFrobenius R p n S z) :=
  DFunLike.congr_fun (iterRelFrobenius_comp_map R p n g) z

/-- Pointwise intertwining `F_{S/R}^{(n)}(ψ_{S/R}^{(n)}(s)) = s ^ p ^ n`. -/
theorem iterRelFrobenius_rightHom_apply (s : S) :
    iterRelFrobenius R p n S (frobeniusTwistRightHom R p n S s) = s ^ p ^ n := by simp

@[simp, grind =]
theorem FrobeniusTwist.tmul_one_iterRelFrobenius_apply (z : FrobeniusTwist R p n S) :
    FrobeniusTwist.tmul R p n 1 (iterRelFrobenius R p n S z) = z ^ p ^ n := by
  change frobeniusTwistRightHom R p n S (iterRelFrobenius R p n S z) = z ^ p ^ n
  induction z using FrobeniusTwist.induction_on with
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_pow_expChar_pow_of_algebra R p n]
  | tmul r s =>
    rw [iterRelFrobenius_tmul, frobeniusTwistRightHom_apply,
      FrobeniusTwist.tmul_smul_eq_pow_mul_tmul, mul_one, FrobeniusTwist.tmul_pow]

/-- Pointwise intertwining `ψ_{S/R}^{(n)}(F_{S/R}^{(n)}(z)) = z ^ p ^ n` in the Frobenius twist. -/
theorem rightHom_iterRelFrobenius_apply (z : FrobeniusTwist R p n S) :
    frobeniusTwistRightHom R p n S (iterRelFrobenius R p n S z) = z ^ p ^ n :=
  FrobeniusTwist.tmul_one_iterRelFrobenius_apply R p n z

variable (S) in
/-- At iteration `n = 0`, `iterRelFrobenius R p 0 S` is an `R`-algebra isomorphism
`FrobeniusTwist R p 0 S ≃ₐ[R] S` with inverse `frobeniusTwistRightHom R p 0 S`. -/
noncomputable def frobeniusTwistZeroEquiv : FrobeniusTwist R p 0 S ≃ₐ[R] S :=
  { iterRelFrobenius R p 0 S with
    invFun := frobeniusTwistRightHom R p 0 S
    left_inv := fun z ↦ by
      change frobeniusTwistRightHom R p 0 S (iterRelFrobenius R p 0 S z) = z; simp
    right_inv := fun s ↦ by
      change iterRelFrobenius R p 0 S (frobeniusTwistRightHom R p 0 S s) = s; simp }

variable (S) in
theorem frobeniusTwistZeroEquiv_def :
    (frobeniusTwistZeroEquiv R p S).toAlgHom = iterRelFrobenius R p 0 S := rfl

@[simp, grind =] theorem frobeniusTwistZeroEquiv_apply (z : FrobeniusTwist R p 0 S) :
    frobeniusTwistZeroEquiv R p S z = iterRelFrobenius R p 0 S z := rfl

@[simp, grind =] theorem frobeniusTwistZeroEquiv_symm_apply (s : S) :
    (frobeniusTwistZeroEquiv R p S).symm s = FrobeniusTwist.tmul R p 0 1 s := rfl

variable (S) in
/-- When `S` also has exponential characteristic `p`, composing `iterRelFrobenius R p n S` with
`frobeniusTwistRightHom R p n S` gives `iterateFrobenius S p n`. -/
theorem iterRelFrobenius_comp_rightHom [ExpChar S p] :
    (iterRelFrobenius R p n S).toRingHom.comp (frobeniusTwistRightHom R p n S) =
      iterateFrobenius S p n := by ext s; simp [iterateFrobenius_def]

variable (S) in
/-- When `S` also has exponential characteristic `p`, composing `frobeniusTwistRightHom R p n S`
with `iterRelFrobenius R p n S` gives `iterateFrobenius (FrobeniusTwist R p n S) p n`. -/
theorem rightHom_comp_iterRelFrobenius [ExpChar S p] :
    (frobeniusTwistRightHom R p n S).comp (iterRelFrobenius R p n S).toRingHom =
      iterateFrobenius (FrobeniusTwist R p n S) p n := by ext z; simp [iterateFrobenius_def]

variable (S) in
/-- Pullback of prime ideals along `iterRelFrobenius R p n S` defines a Zariski homeomorphism
`PrimeSpectrum S ≃ₜ PrimeSpectrum (FrobeniusTwist R p n S)`. -/
noncomputable def iterRelFrobeniusPrimeHomeomorph :
    PrimeSpectrum S ≃ₜ PrimeSpectrum (FrobeniusTwist R p n S) where
  toFun := PrimeSpectrum.comap (iterRelFrobenius R p n S).toRingHom
  invFun := PrimeSpectrum.comap (frobeniusTwistRightHom R p n S)
  left_inv q := by
    ext x; simpa only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, iterRelFrobenius_rightHom_apply] using
      q.isPrime.pow_mem_iff_mem (p ^ n) (expChar_pow_pos R p n)
  right_inv P := by
    ext z; simpa only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, rightHom_iterRelFrobenius_apply] using
      P.isPrime.pow_mem_iff_mem (p ^ n) (expChar_pow_pos R p n)
  continuous_toFun := PrimeSpectrum.continuous_comap _
  continuous_invFun := PrimeSpectrum.continuous_comap _

variable (S) in
theorem iterRelFrobeniusPrimeHomeomorph_def :
    (iterRelFrobeniusPrimeHomeomorph R p n S :
      PrimeSpectrum S → PrimeSpectrum (FrobeniusTwist R p n S)) =
      PrimeSpectrum.comap (iterRelFrobenius R p n S).toRingHom := rfl

@[simp, grind =] theorem iterRelFrobeniusPrimeHomeomorph_apply (q : PrimeSpectrum S) :
    iterRelFrobeniusPrimeHomeomorph R p n S q =
      PrimeSpectrum.comap (iterRelFrobenius R p n S).toRingHom q := rfl

@[simp, grind =]
theorem iterRelFrobeniusPrimeHomeomorph_symm_apply (P : PrimeSpectrum (FrobeniusTwist R p n S)) :
    (iterRelFrobeniusPrimeHomeomorph R p n S).symm P =
      PrimeSpectrum.comap (frobeniusTwistRightHom R p n S) P := rfl

end FunctorialityAndSpectrum

section OneCharEquiv

variable (R : Type*) [CommSemiring R] (n : ℕ) [ExpChar R 1]
  {S : Type*} [CommSemiring S] [Algebra R S]

variable (S) in
/-- In exponential characteristic `p = 1`, `iterRelFrobenius R 1 n S` is an `R`-algebra
isomorphism `FrobeniusTwist R 1 n S ≃ₐ[R] S` with inverse `frobeniusTwistRightHom R 1 n S`. -/
noncomputable def frobeniusTwistOneCharEquiv : FrobeniusTwist R 1 n S ≃ₐ[R] S :=
  { iterRelFrobenius R 1 n S with
    invFun := frobeniusTwistRightHom R 1 n S
    left_inv := fun z ↦ by
      change frobeniusTwistRightHom R 1 n S (iterRelFrobenius R 1 n S z) = z; simp
    right_inv := fun s ↦ by
      change iterRelFrobenius R 1 n S (frobeniusTwistRightHom R 1 n S s) = s; simp }

variable (S) in
theorem frobeniusTwistOneCharEquiv_def :
    (frobeniusTwistOneCharEquiv R n S).toAlgHom = iterRelFrobenius R 1 n S := rfl

@[simp, grind =] theorem frobeniusTwistOneCharEquiv_apply (z : FrobeniusTwist R 1 n S) :
    frobeniusTwistOneCharEquiv R n S z = iterRelFrobenius R 1 n S z := rfl

@[simp, grind =] theorem frobeniusTwistOneCharEquiv_symm_apply (s : S) :
    (frobeniusTwistOneCharEquiv R n S).symm s = FrobeniusTwist.tmul R 1 n 1 s := rfl

end OneCharEquiv

/-! ### Vanishing of derivations on the relative Frobenius image and formal unramifiedness -/

section Derivations

/-- Over a commutative semiring `R` of prime characteristic `p`, every `R`-derivation
`D : Derivation R S M` vanishes on the image of `iterRelFrobenius R p n S` whenever `1 ≤ n`. -/
theorem derivation_apply_iterRelFrobenius_eq_zero {R : Type*} [CommSemiring R] (p : ℕ)
    [Fact p.Prime] [CharP R p] {S : Type*} [CommSemiring S] [Algebra R S]
    {M : Type*} [AddCommMonoid M] [Module S M] [Module R M] {n : ℕ} (hn : 1 ≤ n)
    (D : Derivation R S M) (z : FrobeniusTwist R p n S) : D (iterRelFrobenius R p n S z) = 0 := by
  induction z using FrobeniusTwist.induction_on with
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul r s =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hpn : ((p ^ (k + 1) : ℕ) : R) = 0 := by
      rw [pow_succ', Nat.cast_mul, CharP.cast_eq_zero, zero_mul]
    rw [iterRelFrobenius_tmul, D.map_smul, D.leibniz_pow,
      ← Nat.cast_smul_eq_nsmul R (p ^ (k + 1)), hpn, zero_smul, smul_zero]

/-- Over a commutative semiring `R` of prime characteristic `p`, every `R`-derivation vanishes on
the image of `relFrobenius R p S`. -/
@[simp, grind =] theorem derivation_apply_relFrobenius_eq_zero {R : Type*} [CommSemiring R] (p : ℕ)
    [Fact p.Prime] [CharP R p] {S : Type*} [CommSemiring S] [Algebra R S] {M : Type*}
    [AddCommMonoid M] [Module S M] [Module R M] (D : Derivation R S M)
    (z : FrobeniusTwist R p 1 S) : D (relFrobenius R p S z) = 0 :=
  derivation_apply_iterRelFrobenius_eq_zero p le_rfl D z

/-- Over a commutative ring `R` of prime characteristic `p`, if `iterRelFrobenius R p n S` is
surjective for some `1 ≤ n`, then `S` is formally unramified over `R`. -/
theorem formallyUnramified_of_iterRelFrobenius_surjective (R : Type*) [CommRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (S : Type*) [CommRing S] [Algebra R S]
    {n : ℕ} (hn : 1 ≤ n) (hsurj : Function.Surjective (iterRelFrobenius R p n S)) :
    Algebra.FormallyUnramified R S := by
  refine ⟨subsingleton_of_forall_eq 0 fun ω ↦ (Submodule.mem_bot S).mp ?_⟩
  have htop : (⊤ : Submodule S Ω[S⁄R]) ≤ ⊥ := by
    rw [← KaehlerDifferential.span_range_derivation R S, Submodule.span_le]
    rintro _ ⟨s, rfl⟩; obtain ⟨z, rfl⟩ := hsurj s
    exact derivation_apply_iterRelFrobenius_eq_zero p hn (KaehlerDifferential.D R S) z
  exact htop Submodule.mem_top

/-- Over a commutative ring `R` of prime characteristic `p`, if `relFrobenius R p S` is
surjective, then `S` is formally unramified over `R`. -/
theorem formallyUnramified_of_relFrobenius_surjective (R : Type*) [CommRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (S : Type*) [CommRing S] [Algebra R S]
    (hsurj : Function.Surjective (relFrobenius R p S)) : Algebra.FormallyUnramified R S :=
  formallyUnramified_of_iterRelFrobenius_surjective R p S le_rfl hsurj

end Derivations

/-! ### Base-change preservation and the Grothendieck–Radu–André theorem -/

section BaseChangeInstances

private lemma algebraFrobeniusRingRight_eq (R : Type*) [CommSemiring R] (p n : ℕ)
    (S : Type*) [CommSemiring S] [alg : Algebra R S] :
    (instAlgebraFrobeniusRingRight R p n S : Algebra R S) = alg :=
  Algebra.algebra_ext _ _ fun _ ↦ rfl

variable (R : Type*) [CommRing R] (p n : ℕ) [ExpChar R p]
  (S : Type*) [CommRing S] [Algebra R S]

/-- Flatness over `R` is preserved by `FrobeniusTwist R p n S`. -/
instance FrobeniusTwist.instFlat [Module.Flat R S] : Module.Flat R (FrobeniusTwist R p n S) := by
  have : Module.Flat (FrobeniusRing R p n) S := by
    change @Module.Flat R S _ _ (instAlgebraFrobeniusRingRight R p n S).toModule
    rwa [algebraFrobeniusRingRight_eq R p n S]
  exact inferInstanceAs (Module.Flat R (R ⊗[FrobeniusRing R p n] S))

/-- Finite presentation over `R` is preserved by `FrobeniusTwist R p n S`. -/
instance FrobeniusTwist.instFinitePresentation [Algebra.FinitePresentation R S] :
    Algebra.FinitePresentation R (FrobeniusTwist R p n S) := by
  have : Algebra.FinitePresentation (FrobeniusRing R p n) S := by
    change @Algebra.FinitePresentation R S _ _ (instAlgebraFrobeniusRingRight R p n S)
    rwa [algebraFrobeniusRingRight_eq R p n S]
  exact inferInstanceAs (Algebra.FinitePresentation R (R ⊗[FrobeniusRing R p n] S))

/-- Formal unramifiedness over `R` is preserved by `FrobeniusTwist R p n S`. -/
instance FrobeniusTwist.instFormallyUnramified [Algebra.FormallyUnramified R S] :
    Algebra.FormallyUnramified R (FrobeniusTwist R p n S) := by
  have : Algebra.FormallyUnramified (FrobeniusRing R p n) S := by
    change @Algebra.FormallyUnramified R S _ _ (instAlgebraFrobeniusRingRight R p n S)
    rwa [algebraFrobeniusRingRight_eq R p n S]
  exact inferInstanceAs (Algebra.FormallyUnramified R (R ⊗[FrobeniusRing R p n] S))

/-- Formal étaleness over `R` is preserved by `FrobeniusTwist R p n S`. -/
instance FrobeniusTwist.instFormallyEtale [Algebra.FormallyEtale R S] :
    Algebra.FormallyEtale R (FrobeniusTwist R p n S) := by
  have : Algebra.FormallyEtale (FrobeniusRing R p n) S := by
    change @Algebra.FormallyEtale R S _ _ (instAlgebraFrobeniusRingRight R p n S)
    rwa [algebraFrobeniusRingRight_eq R p n S]
  exact inferInstanceAs (Algebra.FormallyEtale R (R ⊗[FrobeniusRing R p n] S))

/-- Étaleness over `R` is preserved by `FrobeniusTwist R p n S`. -/
instance FrobeniusTwist.instEtale [Algebra.Etale R S] :
    Algebra.Etale R (FrobeniusTwist R p n S) where

end BaseChangeInstances

section GrothendieckRaduAndre

variable (R : Type*) [CommRing R] (p n : ℕ) [ExpChar R p]
  (S : Type*) [CommRing S] [Algebra R S]

/-- **Grothendieck–Radu–André relative Frobenius isomorphism** (bijectivity): for any commutative
ring `R` of exponential characteristic `p`, `n : ℕ`, and étale `R`-algebra `S`,
`iterRelFrobenius R p n S : FrobeniusTwist R p n S →ₐ[R] S` is bijective. -/
theorem Etale.bijective_iterRelFrobenius [Algebra.Etale R S] :
    Function.Bijective (iterRelFrobenius R p n S) := by
  let A := FrobeniusTwist R p n S
  let φ : A →ₐ[R] S := iterRelFrobenius R p n S
  let _ : Algebra A S := φ.toRingHom.toAlgebra
  have : IsScalarTower R A S := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  have : Algebra.Etale A S := Algebra.Etale.of_restrictScalars R A S
  have hff_hom : (algebraMap A S).FaithfullyFlat :=
    RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr
      ⟨RingHom.flat_algebraMap_iff.mpr inferInstance,
        (iterRelFrobeniusPrimeHomeomorph R p n S).surjective⟩
  have : Module.FaithfullyFlat A S := RingHom.faithfullyFlat_algebraMap_iff.mp hff_hom
  obtain ⟨e, he, hker⟩ :=
    TauCeti.Algebra.FormallyUnramified.exists_isIdempotentElem_ker_lmul_eq_span A S
  have hgen_nil : Ideal.span (Set.range fun s : S ↦ (1 : S) ⊗ₜ[A] s - s ⊗ₜ[A] (1 : S)) ≤
      nilradical (S ⊗[A] S) := by
    rw [Ideal.span_le]; rintro _ ⟨s, rfl⟩; rw [SetLike.mem_coe, mem_nilradical]
    let _ : Algebra R (S ⊗[A] S) := ((algebraMap A (S ⊗[A] S)).comp (algebraMap R A)).toAlgebra
    refine ⟨p ^ n, ?_⟩
    rw [sub_pow_expChar_pow_of_algebra R p n, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_pow, one_pow,
      show s ^ p ^ n = algebraMap A S (frobeniusTwistRightHom R p n S s) from
        (iterRelFrobenius_rightHom_apply R p n s).symm,
      Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul', sub_self]
  have he_nil : IsNilpotent e := mem_nilradical.mp <| hgen_nil <| by
    rw [KaehlerDifferential.span_range_eq_ideal A S]
    change e ∈ RingHom.ker (Algebra.TensorProduct.lmul' A : S ⊗[A] S →ₐ[A] S).toRingHom
    rw [hker]; exact Ideal.mem_span_singleton_self e
  have he0 : e = 0 := by
    obtain ⟨_ | k, hk⟩ := he_nil
    · rw [pow_zero] at hk; rw [← mul_one e, hk, mul_zero]
    · rwa [he.pow_succ_eq] at hk
  have htmul_eq : ∀ s : S, (1 : S) ⊗ₜ[A] s = s ⊗ₜ[A] (1 : S) := fun s ↦ sub_eq_zero.mp <| by
    have hmem : (1 : S) ⊗ₜ[A] s - s ⊗ₜ[A] (1 : S) ∈
        RingHom.ker (Algebra.TensorProduct.lmul' A : S ⊗[A] S →ₐ[A] S).toRingHom := by
      simp [RingHom.mem_ker]
    rwa [hker, he0, Ideal.span_singleton_zero, Ideal.mem_bot] at hmem
  let I : Submodule A S := LinearMap.range (Algebra.linearMap A S)
  let q : S →ₗ[A] S ⧸ I := Submodule.mkQ I
  have hq1 : q 1 = 0 := (Submodule.Quotient.mk_eq_zero I).mpr ⟨1, map_one (algebraMap A S)⟩
  have hlt_zero : q.lTensor S = 0 := by
    ext x y; change q.lTensor S (x ⊗ₜ[A] y) = 0
    have hxy : x ⊗ₜ[A] y = (x * y) ⊗ₜ[A] (1 : S) := by
      calc x ⊗ₜ[A] y = (x ⊗ₜ[A] (1 : S)) * ((1 : S) ⊗ₜ[A] y) := by simp
        _ = (x ⊗ₜ[A] (1 : S)) * (y ⊗ₜ[A] (1 : S)) := by rw [htmul_eq y]
        _ = (x * y) ⊗ₜ[A] (1 : S) := by simp
    rw [hxy, LinearMap.lTensor_tmul, hq1, TensorProduct.tmul_zero]
  have hsurj_lt : Function.Surjective (q.lTensor S) :=
    LinearMap.lTensor_surjective S (Submodule.mkQ_surjective I)
  have : Subsingleton (S ⊗[A] (S ⧸ I)) :=
    subsingleton_of_forall_eq 0 fun z ↦ by obtain ⟨w, rfl⟩ := hsurj_lt z; simp [hlt_zero]
  have : Subsingleton (S ⧸ I) := Module.FaithfullyFlat.lTensor_reflects_triviality A S (S ⧸ I)
  exact ⟨hff_hom.injective, fun y ↦
    (Submodule.Quotient.mk_eq_zero I).mp (Subsingleton.elim (q y) 0)⟩

/-- For any étale `R`-algebra `S` over a commutative ring `R` of exponential characteristic `p`,
`relFrobenius R p S` is bijective. -/
theorem Etale.bijective_relFrobenius [Algebra.Etale R S] :
    Function.Bijective (relFrobenius R p S) := Etale.bijective_iterRelFrobenius R p 1 S

/-- Canonical `R`-algebra isomorphism `FrobeniusTwist R p n S ≃ₐ[R] S` for étale `S`. -/
noncomputable def Etale.iterRelFrobeniusEquiv [Algebra.Etale R S] :
    FrobeniusTwist R p n S ≃ₐ[R] S :=
  AlgEquiv.ofBijective (iterRelFrobenius R p n S) (Etale.bijective_iterRelFrobenius R p n S)

theorem Etale.iterRelFrobeniusEquiv_def [Algebra.Etale R S] : Etale.iterRelFrobeniusEquiv R p n S =
    AlgEquiv.ofBijective (iterRelFrobenius R p n S) (Etale.bijective_iterRelFrobenius R p n S) :=
  rfl

/-- Canonical `R`-algebra isomorphism `FrobeniusTwist R p 1 S ≃ₐ[R] S` for étale `S`. -/
noncomputable def Etale.relFrobeniusEquiv [Algebra.Etale R S] : FrobeniusTwist R p 1 S ≃ₐ[R] S :=
  Etale.iterRelFrobeniusEquiv R p 1 S

theorem Etale.relFrobeniusEquiv_def [Algebra.Etale R S] :
    Etale.relFrobeniusEquiv R p S = Etale.iterRelFrobeniusEquiv R p 1 S := rfl

variable {S}

@[simp, grind =] theorem Etale.iterRelFrobeniusEquiv_apply [Algebra.Etale R S]
    (z : FrobeniusTwist R p n S) :
    Etale.iterRelFrobeniusEquiv R p n S z = iterRelFrobenius R p n S z := rfl

@[simp, grind =] theorem Etale.iterRelFrobeniusEquiv_symm_apply_pow [Algebra.Etale R S] (s : S) :
    (Etale.iterRelFrobeniusEquiv R p n S).symm (s ^ p ^ n) = FrobeniusTwist.tmul R p n 1 s :=
  (Etale.iterRelFrobeniusEquiv R p n S).injective <| by
    rw [AlgEquiv.apply_symm_apply, Etale.iterRelFrobeniusEquiv_apply, iterRelFrobenius_tmul,
      one_smul]

@[simp, grind =] theorem Etale.relFrobeniusEquiv_apply [Algebra.Etale R S]
    (z : FrobeniusTwist R p 1 S) :
    Etale.relFrobeniusEquiv R p S z = relFrobenius R p S z := rfl

@[simp, grind =] theorem Etale.relFrobeniusEquiv_symm_apply_pow [Algebra.Etale R S] (s : S) :
    (Etale.relFrobeniusEquiv R p S).symm (s ^ p) = FrobeniusTwist.tmul R p 1 1 s :=
  (Etale.relFrobeniusEquiv R p S).injective <| by
    rw [AlgEquiv.apply_symm_apply, Etale.relFrobeniusEquiv_apply, relFrobenius_tmul, one_smul]

end GrothendieckRaduAndre

section RaduAndre

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
  (S : Type*) [CommRing S] [Algebra R S]

/-- **Radu–André étale criterion in prime characteristic** (`List.TFAE`): over a commutative ring
`R` of prime characteristic `p`, `S` is étale over `R` iff `S` is flat and finitely presented over
`R` with `relFrobenius R p S` bijective (equivalently, surjective). -/
theorem tfae_etale_relFrobenius :
    [Algebra.Etale R S,
      Module.Flat R S ∧ Algebra.FinitePresentation R S ∧
        Function.Bijective (relFrobenius R p S),
      Module.Flat R S ∧ Algebra.FinitePresentation R S ∧
        Function.Surjective (relFrobenius R p S)].TFAE := by
  tfae_have 1 → 2
  | h => ⟨inferInstance, h.finitePresentation, Etale.bijective_relFrobenius R p S⟩
  tfae_have 2 → 3
  | ⟨hflat, hfp, hbij⟩ => ⟨hflat, hfp, hbij.surjective⟩
  tfae_have 3 → 1
  | ⟨hflat, hfp, hsurj⟩ => by
    have : Algebra.FormallyUnramified R S :=
      formallyUnramified_of_relFrobenius_surjective R p S hsurj
    exact Algebra.Etale.of_formallyUnramified_of_flat
  tfae_finish

/-- Over a commutative ring `R` of prime characteristic `p`, `S` is étale over `R` iff `S` is flat
and finitely presented over `R` and `relFrobenius R p S` is bijective. -/
theorem etale_iff_flat_and_finitePresentation_and_bijective_relFrobenius :
    Algebra.Etale R S ↔
      Module.Flat R S ∧ Algebra.FinitePresentation R S ∧ Function.Bijective (relFrobenius R p S) :=
  (tfae_etale_relFrobenius R p S).out 1 2

/-- Over a commutative ring `R` of prime characteristic `p`, `S` is étale over `R` iff `S` is flat
and finitely presented over `R` and `relFrobenius R p S` is surjective. -/
theorem etale_iff_flat_and_finitePresentation_and_surjective_relFrobenius :
    Algebra.Etale R S ↔
      Module.Flat R S ∧ Algebra.FinitePresentation R S ∧
        Function.Surjective (relFrobenius R p S) :=
  (tfae_etale_relFrobenius R p S).out 1 3

end RaduAndre

end Algebra

/-! ### Iterated relative Frobenius isomorphism for localizations -/

namespace IsLocalization

section LocalizationFrobenius

variable (R : Type*) [CommSemiring R] (p n : ℕ) [ExpChar R p]

/-- For any localization `S` of a commutative semiring `R` of exponential characteristic `p` at a
submonoid `M ≤ R`, `Algebra.iterRelFrobenius R p n S` is bijective. -/
theorem bijective_iterRelFrobenius (M : Submonoid R) (S : Type*) [CommSemiring S] [Algebra R S]
    [IsLocalization M S] : Function.Bijective (Algebra.iterRelFrobenius R p n S) := by
  have hm_unit : ∀ m : M, IsUnit (algebraMap R (Algebra.FrobeniusTwist R p n S) m) := fun m ↦ by
    refine isUnit_iff_exists_inv.mpr
      ⟨Algebra.FrobeniusTwist.tmul R p n ((m : R) ^ (p ^ n - 1))
        ↑(IsLocalization.map_units S m).unit⁻¹, ?_⟩
    rw [Algebra.FrobeniusTwist.algebraMap_apply, Algebra.FrobeniusTwist.tmul_mul_tmul, one_mul,
      mul_pow_sub_one (expChar_pow_pos R p n).ne' (m : R), ← mul_one ((m : R) ^ p ^ n),
      ← Algebra.FrobeniusTwist.tmul_smul_eq_pow_mul_tmul, Algebra.smul_def,
      (IsLocalization.map_units S m).mul_val_inv]; rfl
  let θ : S →ₐ[R] Algebra.FrobeniusTwist R p n S :=
    { IsLocalization.lift hm_unit with commutes' := IsLocalization.lift_eq hm_unit }
  have hright : (Algebra.iterRelFrobenius R p n S).comp θ = AlgHom.id R S :=
    AlgHom.toRingHom_injective <| IsLocalization.ringHom_ext M <| RingHom.ext fun r ↦
      ((Algebra.iterRelFrobenius R p n S).comp θ).commutes r
  have hleft : θ.comp (Algebra.iterRelFrobenius R p n S) =
      AlgHom.id R (Algebra.FrobeniusTwist R p n S) := by
    refine Algebra.FrobeniusTwist.algHom_ext fun s ↦ ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, Algebra.iterRelFrobenius_tmul, one_smul]
    obtain ⟨⟨a, m⟩, ham⟩ := IsLocalization.surj M s; dsimp only at ham
    have hu : IsUnit (algebraMap R (Algebra.FrobeniusTwist R p n S) ((m : R) ^ p ^ n)) := by
      rw [map_pow]; exact (hm_unit m).pow (p ^ n)
    refine hu.mul_left_inj.mp (Eq.trans (b := Algebra.FrobeniusTwist.tmul R p n (a ^ p ^ n) 1)
      ?_ (Eq.symm ?_))
    · rw [← θ.commutes, ← map_mul, map_pow (algebraMap R S), ← mul_pow, ham, ← map_pow, θ.commutes,
        Algebra.FrobeniusTwist.algebraMap_apply]
    · rw [Algebra.FrobeniusTwist.algebraMap_apply, Algebra.FrobeniusTwist.tmul_mul_tmul, one_mul,
        mul_one, ← mul_one ((m : R) ^ p ^ n), ← Algebra.FrobeniusTwist.tmul_smul_eq_pow_mul_tmul,
        Algebra.smul_def, mul_comm, ham, Algebra.algebraMap_eq_smul_one,
        Algebra.FrobeniusTwist.tmul_smul_eq_pow_mul_tmul, mul_one]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨θ, fun z ↦ DFunLike.congr_fun hleft z, fun s ↦ DFunLike.congr_fun hright s⟩

/-- Canonical `R`-algebra isomorphism `Algebra.FrobeniusTwist R p n S ≃ₐ[R] S` when `S` is a
localization of `R` at `M`. -/
noncomputable def iterRelFrobeniusEquiv (M : Submonoid R) (S : Type*) [CommSemiring S]
    [Algebra R S] [IsLocalization M S] : Algebra.FrobeniusTwist R p n S ≃ₐ[R] S :=
  AlgEquiv.ofBijective (Algebra.iterRelFrobenius R p n S)
    (IsLocalization.bijective_iterRelFrobenius R p n M S)

theorem iterRelFrobeniusEquiv_def (M : Submonoid R) (S : Type*) [CommSemiring S] [Algebra R S]
    [IsLocalization M S] : IsLocalization.iterRelFrobeniusEquiv R p n M S =
      AlgEquiv.ofBijective (Algebra.iterRelFrobenius R p n S)
        (IsLocalization.bijective_iterRelFrobenius R p n M S) := rfl

@[simp, grind =] theorem iterRelFrobeniusEquiv_apply (M : Submonoid R) {S : Type*} [CommSemiring S]
    [Algebra R S] [IsLocalization M S] (z : Algebra.FrobeniusTwist R p n S) :
    IsLocalization.iterRelFrobeniusEquiv R p n M S z = Algebra.iterRelFrobenius R p n S z := rfl

@[simp, grind =] theorem iterRelFrobeniusEquiv_symm_apply_pow (M : Submonoid R) {S : Type*}
    [CommSemiring S] [Algebra R S] [IsLocalization M S] (s : S) :
    (IsLocalization.iterRelFrobeniusEquiv R p n M S).symm (s ^ p ^ n) =
      Algebra.FrobeniusTwist.tmul R p n 1 s :=
  (IsLocalization.iterRelFrobeniusEquiv R p n M S).injective <| by
    rw [AlgEquiv.apply_symm_apply, iterRelFrobeniusEquiv_apply, Algebra.iterRelFrobenius_tmul,
      one_smul]

end LocalizationFrobenius

end IsLocalization

/-! ### Non-vacuity and sharpness witnesses in prime characteristic `2` -/

namespace Algebra

section Witnesses

open Polynomial

/-- Positive witness: `ZMod 2 × ZMod 2` is a nontrivial étale `ZMod 2`-algebra. -/
theorem etale_zmod_two_prod : Algebra.Etale (ZMod 2) (ZMod 2 × ZMod 2) :=
  Algebra.Etale.of_equiv
    ({ toFun := fun f : Fin 2 → ZMod 2 ↦ (f 0, f 1), invFun := fun x i ↦ if i = 0 then x.1 else x.2
       left_inv := fun f ↦ by ext i; fin_cases i <;> rfl, right_inv := fun _ ↦ rfl
       map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
       commutes' := fun _ ↦ rfl } : (Fin 2 → ZMod 2) ≃ₐ[ZMod 2] ZMod 2 × ZMod 2)

/-- Positive witness: `relFrobenius` is bijective on nontrivial étale `ZMod 2 × ZMod 2`. -/
theorem bijective_relFrobenius_zmod_two_prod :
    Nontrivial (ZMod 2 × ZMod 2) ∧
      Function.Bijective (relFrobenius (ZMod 2) 2 (ZMod 2 × ZMod 2)) := by
  have : Algebra.Etale (ZMod 2) (ZMod 2 × ZMod 2) := etale_zmod_two_prod
  exact ⟨inferInstance, Etale.bijective_relFrobenius (ZMod 2) 2 (ZMod 2 × ZMod 2)⟩

/-- Positive witness over an imperfect base ring: `Localization.Away X` over `(ZMod 2)[X]` is a
nontrivial étale `(ZMod 2)[X]`-algebra whose relative Frobenius is bijective. -/
theorem bijective_relFrobenius_localizationAway_X_zmod_two :
    Nontrivial (Localization.Away (X : (ZMod 2)[X])) ∧
      Algebra.Etale (ZMod 2)[X] (Localization.Away (X : (ZMod 2)[X])) ∧
      Function.Bijective (relFrobenius (ZMod 2)[X] 2 (Localization.Away (X : (ZMod 2)[X]))) :=
  ⟨not_subsingleton_iff_nontrivial.mp <|
      (IsLocalization.subsingleton_iff (M := Submonoid.powers (X : (ZMod 2)[X]))
        (S := Localization.Away (X : (ZMod 2)[X]))).not.mpr fun ⟨k, hk⟩ ↦
        (monic_X.pow k).ne_zero hk,
    inferInstance,
    Etale.bijective_relFrobenius (ZMod 2)[X] 2 (Localization.Away (X : (ZMod 2)[X]))⟩

/-- First negative sharpness witness: `(ZMod 2)[X]` is smooth over `ZMod 2`. -/
theorem smooth_polynomial_zmod_two : Algebra.Smooth (ZMod 2) (ZMod 2)[X] :=
  ⟨inferInstance, inferInstance⟩

/-- First negative sharpness witness: `relFrobenius (ZMod 2) 2 (ZMod 2)[X]` is not surjective. -/
theorem not_surjective_relFrobenius_polynomial_zmod_two :
    ¬ Function.Surjective (relFrobenius (ZMod 2) 2 (ZMod 2)[X]) := fun hsurj ↦ by
  obtain ⟨z, hz⟩ := hsurj X
  have h0 : derivative (relFrobenius (ZMod 2) 2 (ZMod 2)[X] z) = 0 :=
    derivation_apply_relFrobenius_eq_zero 2 Polynomial.derivative' z
  rw [hz, derivative_X] at h0; exact one_ne_zero h0

/-- First negative sharpness witness: `(ZMod 2)[X]` is not étale over `ZMod 2`. -/
theorem not_etale_polynomial_zmod_two : ¬ Algebra.Etale (ZMod 2) (ZMod 2)[X] :=
  (etale_iff_flat_and_finitePresentation_and_surjective_relFrobenius
    (ZMod 2) 2 (ZMod 2)[X]).not.mpr fun h ↦ not_surjective_relFrobenius_polynomial_zmod_two h.2.2

/-- Second negative sharpness witness: `DualNumber (ZMod 2)` is flat over `ZMod 2`. -/
theorem flat_dualNumber_zmod_two : Module.Flat (ZMod 2) (DualNumber (ZMod 2)) :=
  Module.Flat.of_linearEquiv (M := ZMod 2 × ZMod 2)
    { toFun := fun x ↦ (x.fst, x.snd), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun q ↦ TrivSqZeroExt.inl q.1 + TrivSqZeroExt.inr q.2
      left_inv := fun x ↦ by ext <;> simp, right_inv := fun q ↦ by ext <;> simp }

/-- Second negative sharpness witness: `DualNumber (ZMod 2)` is finitely presented over `ZMod 2`. -/
theorem finitePresentation_dualNumber_zmod_two :
    Algebra.FinitePresentation (ZMod 2) (DualNumber (ZMod 2)) :=
  Algebra.FinitePresentation.of_surjective
    (f := aeval (DualNumber.eps : DualNumber (ZMod 2)))
    (fun x ↦ ⟨C x.fst + C x.snd * X, by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]⟩)
    (IsNoetherian.noetherian _)

/-- Second negative sharpness witness: `relFrobenius` on `DualNumber (ZMod 2)` is not injective. -/
theorem not_injective_relFrobenius_dualNumber_zmod_two :
    ¬ Function.Injective (relFrobenius (ZMod 2) 2 (DualNumber (ZMod 2))) := fun hinj ↦ by
  let L : FrobeniusTwist (ZMod 2) 2 1 (DualNumber (ZMod 2)) →+ ZMod 2 :=
    FrobeniusTwist.liftAddHom 2 1
      { toFun := fun r ↦ { toFun := fun x ↦ r * x.snd, map_zero' := by simp,
                            map_add' := fun x y ↦ by simp [mul_add] }
        map_zero' := by ext x; simp, map_add' := fun r₁ r₂ ↦ by ext x; simp [add_mul] }
      fun a r x ↦ by
        dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        have hsq : a ^ 2 = a := by fin_cases a <;> rfl
        rw [pow_one, hsq, TrivSqZeroExt.snd_smul, smul_eq_mul]; ring
  let z := FrobeniusTwist.tmul (ZMod 2) 2 1 (1 : ZMod 2) (DualNumber.eps : DualNumber (ZMod 2))
  have hzeq : z = 0 := hinj <| by
    rw [map_zero, relFrobenius_tmul, DualNumber.eps_pow_two, smul_zero]
  have hL : L z = 1 := by simp [L, z]
  rw [hzeq, map_zero] at hL; exact zero_ne_one hL

/-- Second negative sharpness witness: `relFrobenius` on `DualNumber (ZMod 2)` is not surjective. -/
theorem not_surjective_relFrobenius_dualNumber_zmod_two :
    ¬ Function.Surjective (relFrobenius (ZMod 2) 2 (DualNumber (ZMod 2))) := fun hsurj ↦ by
  obtain ⟨z, hz⟩ := hsurj DualNumber.eps
  have hsnd : ∀ w : FrobeniusTwist (ZMod 2) 2 1 (DualNumber (ZMod 2)),
      (relFrobenius (ZMod 2) 2 (DualNumber (ZMod 2)) w).snd = 0 := fun w ↦ by
    induction w using FrobeniusTwist.induction_on with
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul r x =>
      rw [relFrobenius_tmul, TrivSqZeroExt.snd_smul, sq, TrivSqZeroExt.snd_mul, op_smul_eq_smul,
        smul_eq_mul, CharTwo.add_self_eq_zero, mul_zero]
  have heps := hsnd z
  rw [hz, DualNumber.snd_eps] at heps; exact one_ne_zero heps

/-- Second negative sharpness witness: `DualNumber (ZMod 2)` is not étale over `ZMod 2`. -/
theorem not_etale_dualNumber_zmod_two : ¬ Algebra.Etale (ZMod 2) (DualNumber (ZMod 2)) :=
  (etale_iff_flat_and_finitePresentation_and_surjective_relFrobenius
    (ZMod 2) 2 (DualNumber (ZMod 2))).not.mpr fun h ↦
      not_surjective_relFrobenius_dualNumber_zmod_two h.2.2

end Witnesses

end Algebra
