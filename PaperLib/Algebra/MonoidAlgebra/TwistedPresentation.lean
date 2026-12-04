module

public import PaperLib.Algebra.Ring.SubstructureQuotient
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.PresentedMonoid.Basic
public import TauCeti.Algebra.MonoidAlgebra.Twisted.Basic

/-!
# Presentations of Twisted Monoid Algebras

Derives a presentation of the twisted monoid algebra `TauCeti.twistedMonoidAlgebra R M α` from any
monoid presentation of `M` over an arbitrary commutative semiring `R`, formalizing East's
presentation-transfer theorem for twisted semigroup algebras and specializing it to two-sided ideal
kernels over commutative rings.

For a monoid `M`, a normalized factor set `α : M → M → Rˣ` (`TauCeti.IsFactorSet α`), and a
presentation `PresentedMonoid rels ≃* M` induced by generators `f : X → M`, multiplying the basis
generators `of (f x₁) * ⋯ * of (f xₖ)` of a word `w : FreeMonoid X` yields
`(wordWeight f α w : R) • of (FreeMonoid.lift f w)` for a canonical unit weight
`wordWeight f α w : Rˣ`. Rescaling each defining relation `(u, v)` of `M` by the opposite word
weights yields `twistedRel R α f rels` equating `(wordWeight f α v : R) • ι u` and
`(wordWeight f α u : R) • ι v` in `FreeAlgebra R X`, and the resulting quotient `RingQuot` is
isomorphic as an `R`-algebra to `twistedMonoidAlgebra R M α`.

## Main declarations

* `TwistedMonoidAlgebra.isFactorSet_powUnit`: normalized factor set `u ^ c x y` induced by an
  additive `ℕ`-valued `2`-cocycle `c : M → M → ℕ` and a unit `u : Rˣ`.
* `TwistedMonoidAlgebra.freeMonoidToFreeAlgebra`: canonical monoid homomorphism
  `FreeMonoid X →* FreeAlgebra R X`.
* `TwistedMonoidAlgebra.wordWeight`: cumulative unit factor accumulated along a word in
  `FreeMonoid X` under a factor set `α`.
* `TwistedMonoidAlgebra.twistedRel`: scaled defining relations on `FreeAlgebra R X`
  associated with a monoid relation `rels` on `FreeMonoid X`.
* `TwistedMonoidAlgebra.ringQuotEquivOfKer`,
  `TwistedMonoidAlgebra.ringQuotEquivOfPresented`,
  `TwistedMonoidAlgebra.ringQuotEquivOfEqRelTwoSidedIdeal`: `R`-algebra presentation
  isomorphisms `RingQuot (twistedRel R α f rels) ≃ₐ[R] twistedMonoidAlgebra R M α`.
* `TwistedMonoidAlgebra.ker_freeAlgebraLift_of_eq_twoSidedIdeal_span`,
  `TwistedMonoidAlgebra.ker_monoidAlgebraLift_of_eq_twoSidedIdeal_span`: exact two-sided
  ideal kernels over a commutative ring `R`.
* `TwistedMonoidAlgebra.monoidAlgebraRingQuotEquivOfKer`,
  `TwistedMonoidAlgebra.zmod2ProdCocycle`,
  `TwistedMonoidAlgebra.zmod2ProdRels`,
  `TwistedMonoidAlgebra.zmod2ProdGen`,
  `TwistedMonoidAlgebra.exists_noncomm_twistedPresentation_witness`: untwisted
  specialization and nontrivial `ZMod 2 × ZMod 2` quaternion-cocycle witness over `ℚ`.
-/

public section

namespace TwistedMonoidAlgebra

open TauCeti
open TauCeti.TwistedMonoidAlgebra

/-! ### 1. Exponential Factor Sets from Additive Cocycle Counts -/

section PowUnit

variable {R M : Type*} [CommSemiring R] [Monoid M]

/-- An additive `ℕ`-valued normalized `2`-cocycle `c : M → M → ℕ` exponentiated at a unit `u : Rˣ`
yields a normalized factor set `fun x y ↦ u ^ c x y`. -/
theorem isFactorSet_powUnit (u : Rˣ) (c : M → M → ℕ)
    (hc_cocycle : ∀ x y z : M, c (x * y) z + c x y = c y z + c x (y * z))
    (hc_one : ∀ x : M, c 1 x = 0) :
    IsFactorSet (fun x y : M ↦ u ^ c x y) where
  cocycle x y z := by rw [← pow_add, ← pow_add, hc_cocycle x y z]
  one_left x := by rw [hc_one x, pow_zero]

end PowUnit

/-! ### 2. Word Weights and Scaled Free-Algebra Relations -/

section FreeMonoidToFreeAlgebra

/-- Canonical monoid homomorphism `FreeMonoid X →* FreeAlgebra R X` sending `of x` to
`FreeAlgebra.ι R x`. -/
@[expose] def freeMonoidToFreeAlgebra (R X : Type*) [CommSemiring R] :
    FreeMonoid X →* FreeAlgebra R X :=
  FreeMonoid.lift (FreeAlgebra.ι R)

/-- Unfolding formula for `freeMonoidToFreeAlgebra`. -/
theorem freeMonoidToFreeAlgebra_def (R X : Type*) [CommSemiring R] :
    freeMonoidToFreeAlgebra R X = FreeMonoid.lift (FreeAlgebra.ι R) := rfl

@[simp, grind =]
theorem freeMonoidToFreeAlgebra_of (R : Type*) [CommSemiring R] {X : Type*} (x : X) :
    freeMonoidToFreeAlgebra R X (FreeMonoid.of x) = FreeAlgebra.ι R x :=
  FreeMonoid.lift_eval_of _ x

@[simp, grind =]
theorem equivMonoidAlgebraFreeMonoid_freeMonoidToFreeAlgebra (R : Type*) [CommSemiring R]
    {X : Type*} (w : FreeMonoid X) :
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := X))
        (freeMonoidToFreeAlgebra R X w) =
      MonoidAlgebra.single w (1 : R) := by
  induction w using FreeMonoid.inductionOn with
  | one => simp [MonoidAlgebra.one_def]
  | of x =>
    rw [freeMonoidToFreeAlgebra_of]
    change FreeAlgebra.lift R (fun x ↦ MonoidAlgebra.of R (FreeMonoid X) (FreeMonoid.of x))
      (FreeAlgebra.ι R x) = MonoidAlgebra.single (FreeMonoid.of x) (1 : R)
    rw [FreeAlgebra.lift_ι_apply, MonoidAlgebra.of_apply]
  | mul u v ihu ihv =>
    simp only [map_mul, ihu, ihv, MonoidAlgebra.single_mul_single, mul_one]

@[simp, grind =]
theorem equivMonoidAlgebraFreeMonoid_symm_single (R : Type*) [CommSemiring R]
    {X : Type*} (w : FreeMonoid X) (r : R) :
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := X)).symm
        (MonoidAlgebra.single w r) =
      r • freeMonoidToFreeAlgebra R X w := by
  apply (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := X)).injective
  rw [AlgEquiv.apply_symm_apply, map_smul, equivMonoidAlgebraFreeMonoid_freeMonoidToFreeAlgebra,
    MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

end FreeMonoidToFreeAlgebra

section WordWeights

variable {R : Type*} [CommSemiring R] {M : Type*} [Monoid M]

/-- Cumulative unit factor `wordWeight f α w : Rˣ` accumulated when multiplying the twisted basis
generators along `w : FreeMonoid X`, so that
`FreeAlgebra.lift R (fun x ↦ of (f x)) (freeMonoidToFreeAlgebra R X w) =`
`(wordWeight f α w : R) • of (FreeMonoid.lift f w)`. -/
@[expose] def wordWeight {X : Type*} (f : X → M) (α : M → M → Rˣ) (w : FreeMonoid X) : Rˣ :=
  w.mulRecOn 1 fun x xs ih ↦ ih * α (f x) (FreeMonoid.lift f xs)

/-- Definitional formula for `wordWeight`. -/
theorem wordWeight_def {X : Type*} (f : X → M) (α : M → M → Rˣ) (w : FreeMonoid X) :
    wordWeight f α w = w.mulRecOn 1 fun x xs ih ↦ ih * α (f x) (FreeMonoid.lift f xs) := rfl

@[simp, grind =]
theorem wordWeight_one {X : Type*} (f : X → M) (α : M → M → Rˣ) :
    wordWeight f α 1 = 1 := rfl

@[simp, grind =]
theorem wordWeight_of {X : Type*} (f : X → M) (α : M → M → Rˣ) [IsFactorSet α] (x : X) :
    wordWeight f α (FreeMonoid.of x) = 1 := by
  rw [wordWeight_def]
  conv_lhs => rw [← mul_one (FreeMonoid.of x)]
  simp only [FreeMonoid.mulRecOn_of_mul, FreeMonoid.mulRecOn_one, map_one,
    IsFactorSet.one_right, one_mul]

@[simp, grind =]
theorem wordWeight_mul {X : Type*} (f : X → M) (α : M → M → Rˣ) [IsFactorSet α]
    (u v : FreeMonoid X) :
    wordWeight f α (u * v) =
      wordWeight f α u * wordWeight f α v * α (FreeMonoid.lift f u) (FreeMonoid.lift f v) := by
  induction u using FreeMonoid.inductionOn' with
  | one =>
    rw [one_mul, wordWeight_one, one_mul, map_one, IsFactorSet.one_left (α := α), mul_one]
  | of_mul x u ih =>
    rw [mul_assoc, wordWeight_def, FreeMonoid.mulRecOn_of_mul]
    conv_lhs =>
      arg 1
      rw [← wordWeight_def, ih]
    conv_rhs =>
      arg 1
      arg 1
      rw [wordWeight_def, FreeMonoid.mulRecOn_of_mul, ← wordWeight_def]
    rw [map_mul, map_mul, FreeMonoid.lift_eval_of]
    calc
      wordWeight f α u * wordWeight f α v * α (FreeMonoid.lift f u) (FreeMonoid.lift f v) *
          α (f x) (FreeMonoid.lift f u * FreeMonoid.lift f v)
        = wordWeight f α u * wordWeight f α v *
            (α (FreeMonoid.lift f u) (FreeMonoid.lift f v) *
              α (f x) (FreeMonoid.lift f u * FreeMonoid.lift f v)) := by
          simp only [mul_assoc]
      _ = wordWeight f α u * wordWeight f α v *
            (α (f x * FreeMonoid.lift f u) (FreeMonoid.lift f v) *
              α (f x) (FreeMonoid.lift f u)) := by
          rw [IsFactorSet.cocycle]
      _ = wordWeight f α u * α (f x) (FreeMonoid.lift f u) * wordWeight f α v *
            α (f x * FreeMonoid.lift f u) (FreeMonoid.lift f v) := by
          simp only [mul_assoc, mul_left_comm, mul_comm]

@[simp, grind =]
theorem wordWeight_one_factorSet {X : Type*} (f : X → M) (w : FreeMonoid X) :
    wordWeight f (1 : M → M → Rˣ) w = 1 := by
  induction w using FreeMonoid.inductionOn with
  | one => simp
  | of _ => simp
  | mul u v ihu ihv => simp [ihu, ihv]

/-- Evaluating `FreeAlgebra.lift R (fun x ↦ of (f x))` on `freeMonoidToFreeAlgebra R X w`
produces `(wordWeight f α w : R) • of (FreeMonoid.lift f w)`. -/
@[simp]
theorem freeAlgebraLift_of_freeMonoidToFreeAlgebra {X : Type*} (f : X → M)
    (α : M → M → Rˣ) [IsFactorSet α] (w : FreeMonoid X) :
    FreeAlgebra.lift R (fun x ↦ (of (f x) : twistedMonoidAlgebra R M α))
        (freeMonoidToFreeAlgebra R X w) =
      (wordWeight f α w : R) • of (FreeMonoid.lift f w) := by
  induction w using FreeMonoid.inductionOn with
  | one => simp
  | of x => simp
  | mul u v ihu ihv =>
    simp only [map_mul, ihu, ihv, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, of_mul_of,
      smul_smul, wordWeight_mul, Units.val_mul]
    congr 1
    ring

/-- The same evaluation formula for `MonoidAlgebra.lift` out of `MonoidAlgebra R (FreeMonoid X)`. -/
theorem monoidAlgebraLift_of_single {X : Type*} (f : X → M) (α : M → M → Rˣ) [IsFactorSet α]
    (w : FreeMonoid X) (r : R) :
    MonoidAlgebra.lift R (twistedMonoidAlgebra R M α) (FreeMonoid X)
        (FreeMonoid.lift (fun x ↦ (of (f x) : twistedMonoidAlgebra R M α)))
        (MonoidAlgebra.single w r) =
      (r * (wordWeight f α w : R)) • of (FreeMonoid.lift f w) := by
  let ψM := MonoidAlgebra.lift R (twistedMonoidAlgebra R M α) (FreeMonoid X)
    (FreeMonoid.lift (fun x ↦ (of (f x) : twistedMonoidAlgebra R M α)))
  let ψF := FreeAlgebra.lift R (fun x ↦ (of (f x) : twistedMonoidAlgebra R M α))
  let eqv := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := X)
  have hcomp : ψM.comp eqv.toAlgHom = ψF := by
    apply FreeAlgebra.hom_ext
    funext x
    simp only [Function.comp_apply, AlgHom.comp_apply]
    change ψM (eqv (FreeAlgebra.ι R x)) = ψF (FreeAlgebra.ι R x)
    rw [← freeMonoidToFreeAlgebra_of (R := R) x,
      equivMonoidAlgebraFreeMonoid_freeMonoidToFreeAlgebra]
    simp [ψM, ψF]
  have h1 : ψM (MonoidAlgebra.single w (1 : R)) =
      (wordWeight f α w : R) • of (FreeMonoid.lift f w) := by
    have heq := DFunLike.congr_fun hcomp (freeMonoidToFreeAlgebra R X w)
    change ψM (eqv (freeMonoidToFreeAlgebra R X w)) = ψF (freeMonoidToFreeAlgebra R X w) at heq
    rwa [equivMonoidAlgebraFreeMonoid_freeMonoidToFreeAlgebra,
      freeAlgebraLift_of_freeMonoidToFreeAlgebra] at heq
  change ψM (MonoidAlgebra.single w r) = _
  rw [← mul_one r, ← smul_eq_mul, ← MonoidAlgebra.smul_single, map_smul, h1, smul_smul,
    smul_eq_mul, mul_one]

end WordWeights

/-- Scaled defining relations on `FreeAlgebra R X` obtained by multiplying each monoid relation
`(u, v)` by the opposite word weights `wordWeight f α v` and `wordWeight f α u`. -/
inductive twistedRel (R : Type*) [CommSemiring R] {M : Type*} [Monoid M]
    (α : M → M → Rˣ) {X : Type*} (f : X → M)
    (rels : FreeMonoid X → FreeMonoid X → Prop) :
    FreeAlgebra R X → FreeAlgebra R X → Prop
  | of {u v : FreeMonoid X} (h : rels u v) :
      twistedRel R α f rels
        ((wordWeight f α v : R) • freeMonoidToFreeAlgebra R X u)
        ((wordWeight f α u : R) • freeMonoidToFreeAlgebra R X v)

/-! ### 3. Presentation Transfer Theorem -/

section PresentationTransfer

variable {R : Type*} [CommSemiring R] {M : Type*} [Monoid M]
  {α : M → M → Rˣ} [IsFactorSet α] {X : Type*}

private lemma normalizedWord_conGen {f : X → M} {rels : FreeMonoid X → FreeMonoid X → Prop}
    (hf : ∀ u v, rels u v → FreeMonoid.lift f u = FreeMonoid.lift f v)
    {u v : FreeMonoid X} (huv : conGen rels u v) :
    (((wordWeight f α u)⁻¹ : Rˣ) : R) •
        RingQuot.mkAlgHom R (twistedRel R α f rels) (freeMonoidToFreeAlgebra R X u) =
      (((wordWeight f α v)⁻¹ : Rˣ) : R) •
        RingQuot.mkAlgHom R (twistedRel R α f rels) (freeMonoidToFreeAlgebra R X v) ∧
      FreeMonoid.lift f u = FreeMonoid.lift f v := by
  let q := RingQuot.mkAlgHom R (twistedRel R α f rels)
  let nrm (w : FreeMonoid X) : RingQuot (twistedRel R α f rels) :=
    (((wordWeight f α w)⁻¹ : Rˣ) : R) • q (freeMonoidToFreeAlgebra R X w)
  let c : Con (FreeMonoid X) :=
    { r := fun a b ↦ nrm a = nrm b ∧ FreeMonoid.lift f a = FreeMonoid.lift f b
      iseqv :=
        ⟨fun _ ↦ ⟨rfl, rfl⟩,
         fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩,
         fun ⟨h1, h2⟩ ⟨h1', h2'⟩ ↦ ⟨h1.trans h1', h2.trans h2'⟩⟩
      mul' := by
        intro a₁ b₁ a₂ b₂ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
        refine ⟨?_, by simp only [map_mul, ha2, hb2]⟩
        have hmul (x y : FreeMonoid X) :
            nrm (x * y) = (((α (FreeMonoid.lift f x) (FreeMonoid.lift f y))⁻¹ : Rˣ) : R) •
              (nrm x * nrm y) := by
          have hcoef : (wordWeight f α (x * y))⁻¹ =
              (α (FreeMonoid.lift f x) (FreeMonoid.lift f y))⁻¹ *
                ((wordWeight f α y)⁻¹ * (wordWeight f α x)⁻¹) := by
            rw [wordWeight_mul, mul_inv, mul_inv,
              mul_comm _ (α (FreeMonoid.lift f x) (FreeMonoid.lift f y))⁻¹,
              mul_comm (wordWeight f α x)⁻¹ (wordWeight f α y)⁻¹]
          simp only [nrm, map_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
            hcoef, Units.val_mul]
        rw [hmul a₁ a₂, hmul b₁ b₂, ha1, hb1, ha2, hb2] }
  have hle : conGen rels ≤ c := Con.conGen_le.mpr fun a b hab ↦ by
    refine ⟨?_, hf a b hab⟩
    have hrel : ((wordWeight f α b : R) • q (freeMonoidToFreeAlgebra R X a)) =
        ((wordWeight f α a : R) • q (freeMonoidToFreeAlgebra R X b)) := by
      simpa only [map_smul] using RingQuot.mkAlgHom_rel R (twistedRel.of (R := R) (α := α)
        (f := f) (rels := rels) hab)
    have hscale := congrArg
      (fun z ↦ ((((wordWeight f α a)⁻¹ * (wordWeight f α b)⁻¹ : Rˣ) : R) • z)) hrel
    rw [smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul] at hscale
    have hl : (wordWeight f α a)⁻¹ * (wordWeight f α b)⁻¹ * wordWeight f α b =
        (wordWeight f α a)⁻¹ := by
      rw [mul_assoc, inv_mul_cancel, mul_one]
    have hr : (wordWeight f α a)⁻¹ * (wordWeight f α b)⁻¹ * wordWeight f α a =
        (wordWeight f α b)⁻¹ := by
      rw [mul_assoc, mul_comm (wordWeight f α b)⁻¹, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [hl, hr] at hscale
    exact hscale
  exact hle huv

/-- **Twisted monoid algebra presentation transfer (`J. East (2011), Theorem 44`)**:
given a presentation of a monoid `M` on generators `f : X → M` and defining relations `rels`
(`hf`, `hsurj`, `hker`), the twisted monoid algebra `twistedMonoidAlgebra R M α` is canonically
isomorphic as an `R`-algebra to `RingQuot (twistedRel R α f rels)`. -/
noncomputable def ringQuotEquivOfKer (f : X → M) (rels : FreeMonoid X → FreeMonoid X → Prop)
    (hf : ∀ u v, rels u v → FreeMonoid.lift f u = FreeMonoid.lift f v)
    (hsurj : Function.Surjective (FreeMonoid.lift f))
    (hker : ∀ u v, FreeMonoid.lift f u = FreeMonoid.lift f v → conGen rels u v) :
    RingQuot (twistedRel R α f rels) ≃ₐ[R] twistedMonoidAlgebra R M α :=
  let fwd : RingQuot (twistedRel R α f rels) →ₐ[R] twistedMonoidAlgebra R M α :=
    RingQuot.liftAlgHom R
      ⟨FreeAlgebra.lift R (fun x ↦ of (f x)), by
        intro _ _ hab
        cases hab with
        | of huv =>
          simp only [map_smul, freeAlgebraLift_of_freeMonoidToFreeAlgebra, smul_smul,
            ← Units.val_mul]
          rw [hf _ _ huv, mul_comm (wordWeight f α _)]⟩
  let sec (m : M) : FreeMonoid X := (hsurj m).choose
  have hsec (m : M) : FreeMonoid.lift f (sec m) = m := (hsurj m).choose_spec
  let q := RingQuot.mkAlgHom R (twistedRel R α f rels)
  let u (m : M) : RingQuot (twistedRel R α f rels) :=
    (((wordWeight f α (sec m))⁻¹ : Rˣ) : R) • q (freeMonoidToFreeAlgebra R X (sec m))
  have hu_eq (w : FreeMonoid X) :
      u (FreeMonoid.lift f w) =
        (((wordWeight f α w)⁻¹ : Rˣ) : R) • q (freeMonoidToFreeAlgebra R X w) :=
    (normalizedWord_conGen hf (hker (sec (FreeMonoid.lift f w)) w (hsec _))).1
  let bwd : twistedMonoidAlgebra R M α →ₐ[R] RingQuot (twistedRel R α f rels) :=
    lift u
      (by
        rw [← map_one (FreeMonoid.lift f), hu_eq 1, wordWeight_one, inv_one, Units.val_one,
          one_smul, map_one, map_one])
      (fun m₁ m₂ ↦ by
        rw [← hsec m₁, ← hsec m₂, ← map_mul, hu_eq (sec m₁ * sec m₂), hu_eq (sec m₁),
          hu_eq (sec m₂), wordWeight_mul, hsec m₁, hsec m₂, map_mul, map_mul,
          Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul,
          ← Units.val_mul, ← Units.val_mul]
        congr 1
        apply congrArg Units.val
        rw [mul_inv, mul_inv, mul_comm _ (α m₁ m₂)⁻¹, ← mul_assoc, ← mul_assoc,
          mul_inv_cancel, one_mul])
  AlgEquiv.ofAlgHom fwd bwd
    (by
      apply algHom_ext
      intro m
      rw [AlgHom.comp_apply, AlgHom.id_apply]
      change fwd (bwd (of m)) = of m
      have hbwd : bwd (of m) = u m := lift_of ..
      rw [hbwd, show u m = u (FreeMonoid.lift f (sec m)) from congrArg u (hsec m).symm,
        hu_eq (sec m)]
      dsimp only [fwd]
      rw [map_smul, RingQuot.liftAlgHom_mkAlgHom_apply,
        freeAlgebraLift_of_freeMonoidToFreeAlgebra, smul_smul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_smul, hsec])
    (by
      apply RingQuot.ringQuot_ext'
      apply FreeAlgebra.hom_ext
      funext x
      simp only [Function.comp_apply, AlgHom.comp_apply, AlgHom.id_apply]
      change bwd (fwd (q (FreeAlgebra.ι R x))) = q (FreeAlgebra.ι R x)
      have hfwd : fwd (q (FreeAlgebra.ι R x)) = of (f x) := by
        dsimp only [fwd]
        rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
      rw [hfwd]
      have hbwd : bwd (of (f x)) = u (f x) := lift_of ..
      rw [hbwd, ← FreeMonoid.lift_eval_of f x, hu_eq (FreeMonoid.of x), wordWeight_of, inv_one,
        Units.val_one, one_smul, freeMonoidToFreeAlgebra_of])

@[simp, grind =]
theorem ringQuotEquivOfKer_mkAlgHom (f : X → M) (rels : FreeMonoid X → FreeMonoid X → Prop)
    (hf : ∀ u v, rels u v → FreeMonoid.lift f u = FreeMonoid.lift f v)
    (hsurj : Function.Surjective (FreeMonoid.lift f))
    (hker : ∀ u v, FreeMonoid.lift f u = FreeMonoid.lift f v → conGen rels u v)
    (a : FreeAlgebra R X) :
    ringQuotEquivOfKer (R := R) (α := α) f rels hf hsurj hker
        (RingQuot.mkAlgHom R (twistedRel R α f rels) a) =
      FreeAlgebra.lift R (fun x ↦ of (f x)) a := by
  dsimp only [ringQuotEquivOfKer]
  exact RingQuot.liftAlgHom_mkAlgHom_apply R _ _ a

@[simp, grind =]
theorem ringQuotEquivOfKer_symm_of (f : X → M) (rels : FreeMonoid X → FreeMonoid X → Prop)
    (hf : ∀ u v, rels u v → FreeMonoid.lift f u = FreeMonoid.lift f v)
    (hsurj : Function.Surjective (FreeMonoid.lift f))
    (hker : ∀ u v, FreeMonoid.lift f u = FreeMonoid.lift f v → conGen rels u v)
    (w : FreeMonoid X) :
    (ringQuotEquivOfKer (R := R) (α := α) f rels hf hsurj hker).symm
        (of (FreeMonoid.lift f w)) =
      (((wordWeight f α w)⁻¹ : Rˣ) : R) •
        RingQuot.mkAlgHom R (twistedRel R α f rels) (freeMonoidToFreeAlgebra R X w) := by
  apply (ringQuotEquivOfKer (R := R) (α := α) f rels hf hsurj hker).injective
  rw [AlgEquiv.apply_symm_apply, map_smul, ringQuotEquivOfKer_mkAlgHom,
    freeAlgebraLift_of_freeMonoidToFreeAlgebra, smul_smul, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_smul]

/-- Variant of `ringQuotEquivOfKer` packaged directly from a bundled `PresentedMonoid` isomorphism
`e : PresentedMonoid rels ≃* M`. -/
noncomputable def ringQuotEquivOfPresented {rels : FreeMonoid X → FreeMonoid X → Prop}
    (e : PresentedMonoid rels ≃* M) :
    RingQuot (twistedRel R α (fun x ↦ e (PresentedMonoid.of rels x)) rels) ≃ₐ[R]
      twistedMonoidAlgebra R M α :=
  have hcomp : FreeMonoid.lift (fun x ↦ e (PresentedMonoid.of rels x)) =
      e.toMonoidHom.comp (PresentedMonoid.mk rels) :=
    FreeMonoid.hom_eq fun _ ↦ rfl
  ringQuotEquivOfKer (fun x ↦ e (PresentedMonoid.of rels x)) rels
    (fun u v huv ↦ by
      rw [hcomp, MonoidHom.comp_apply, MonoidHom.comp_apply,
        PresentedMonoid.mk_eq_mk_of_rel huv])
    (by
      rw [hcomp]
      exact e.surjective.comp PresentedMonoid.surjective_mk)
    (fun u v huv ↦ by
      rw [hcomp, MonoidHom.comp_apply, MonoidHom.comp_apply] at huv
      exact PresentedMonoid.mk_eq_mk_iff.mp (e.injective huv))

@[simp, grind =]
theorem ringQuotEquivOfPresented_mkAlgHom {rels : FreeMonoid X → FreeMonoid X → Prop}
    (e : PresentedMonoid rels ≃* M) (a : FreeAlgebra R X) :
    ringQuotEquivOfPresented (R := R) (α := α) e
        (RingQuot.mkAlgHom R (twistedRel R α (fun x ↦ e (PresentedMonoid.of rels x)) rels) a) =
      FreeAlgebra.lift R (fun x ↦ of (e (PresentedMonoid.of rels x))) a := by
  dsimp only [ringQuotEquivOfPresented]
  exact ringQuotEquivOfKer_mkAlgHom _ _ _ _ _ a

/-- The free-algebra lift `FreeAlgebra.lift R (fun x ↦ of (f x))` is surjective whenever `f`
generates `M` as a monoid. -/
theorem surjective_freeAlgebraLift_of (f : X → M)
    (hsurj : Function.Surjective (FreeMonoid.lift f)) :
    Function.Surjective (FreeAlgebra.lift R (fun x ↦ (of (f x) : twistedMonoidAlgebra R M α))) := by
  let rels : FreeMonoid X → FreeMonoid X → Prop :=
    fun u v ↦ FreeMonoid.lift f u = FreeMonoid.lift f v
  let e := ringQuotEquivOfKer (R := R) (α := α) f rels (fun _ _ h ↦ h) hsurj
    (fun _ _ h ↦ ConGen.Rel.of _ _ h)
  intro y
  obtain ⟨q, rfl⟩ := e.surjective y
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (twistedRel R α f rels) q
  exact ⟨a, (ringQuotEquivOfKer_mkAlgHom f rels _ hsurj _ a).symm⟩

end PresentationTransfer

/-! ### 4. Exact Two-Sided Ideal Kernels Over Commutative Rings -/

section IdealKernels

variable {R : Type*} [CommRing R] {M : Type*} [Monoid M]
  {α : M → M → Rˣ} [IsFactorSet α] {X : Type*}

/-- Transfer along an arbitrary relation `relA` on `FreeAlgebra R X` whose two-sided relation ideal
matches `twistedRel R α f rels` (over a commutative ring `R`). -/
noncomputable def ringQuotEquivOfEqRelTwoSidedIdeal (f : X → M)
    (rels : FreeMonoid X → FreeMonoid X → Prop)
    (hf : ∀ u v, rels u v → FreeMonoid.lift f u = FreeMonoid.lift f v)
    (hsurj : Function.Surjective (FreeMonoid.lift f))
    (hker : ∀ u v, FreeMonoid.lift f u = FreeMonoid.lift f v → conGen rels u v)
    (relA : FreeAlgebra R X → FreeAlgebra R X → Prop)
    (hrel : RingQuot.relTwoSidedIdeal relA = RingQuot.relTwoSidedIdeal (twistedRel R α f rels)) :
    RingQuot relA ≃ₐ[R] twistedMonoidAlgebra R M α :=
  let toT : RingQuot relA →ₐ[R] RingQuot (twistedRel R α f rels) :=
    RingQuot.liftAlgHom R
      ⟨RingQuot.mkAlgHom R (twistedRel R α f rels), fun _ _ hab ↦
        (RingQuot.mkAlgHom_eq_iff R).mpr (hrel ▸ RingQuot.sub_mem_relTwoSidedIdeal hab)⟩
  let toA : RingQuot (twistedRel R α f rels) →ₐ[R] RingQuot relA :=
    RingQuot.liftAlgHom R
      ⟨RingQuot.mkAlgHom R relA, fun _ _ hab ↦
        (RingQuot.mkAlgHom_eq_iff R).mpr (hrel.symm ▸ RingQuot.sub_mem_relTwoSidedIdeal hab)⟩
  let eAB : RingQuot relA ≃ₐ[R] RingQuot (twistedRel R α f rels) :=
    AlgEquiv.ofAlgHom toT toA
      (RingQuot.ringQuot_ext' R _ _ <| AlgHom.ext fun a ↦ by
        simp [toT, toA])
      (RingQuot.ringQuot_ext' R _ _ <| AlgHom.ext fun a ↦ by
        simp [toT, toA])
  eAB.trans (ringQuotEquivOfKer (R := R) (α := α) f rels hf hsurj hker)

@[simp, grind =]
theorem ringQuotEquivOfEqRelTwoSidedIdeal_mkAlgHom (f : X → M)
    (rels : FreeMonoid X → FreeMonoid X → Prop)
    (hf : ∀ u v, rels u v → FreeMonoid.lift f u = FreeMonoid.lift f v)
    (hsurj : Function.Surjective (FreeMonoid.lift f))
    (hker : ∀ u v, FreeMonoid.lift f u = FreeMonoid.lift f v → conGen rels u v)
    (relA : FreeAlgebra R X → FreeAlgebra R X → Prop)
    (hrel : RingQuot.relTwoSidedIdeal relA = RingQuot.relTwoSidedIdeal (twistedRel R α f rels))
    (a : FreeAlgebra R X) :
    ringQuotEquivOfEqRelTwoSidedIdeal f rels hf hsurj hker relA hrel
        (RingQuot.mkAlgHom R relA a) =
      FreeAlgebra.lift R (fun x ↦ of (f x)) a := by
  dsimp only [ringQuotEquivOfEqRelTwoSidedIdeal]
  rw [AlgEquiv.trans_apply]
  change ringQuotEquivOfKer f rels hf hsurj hker
      (RingQuot.liftAlgHom R _ (RingQuot.mkAlgHom R relA a)) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, ringQuotEquivOfKer_mkAlgHom]

/-- Over a commutative ring `R`, the two-sided ideal kernel of
`FreeAlgebra.lift R (fun x ↦ of (f x)) : FreeAlgebra R X →ₐ[R] twistedMonoidAlgebra R M α` is
generated as a two-sided ideal by the scaled relation differences
`(wordWeight f α v : R) • ι u - (wordWeight f α u : R) • ι v`. -/
theorem ker_freeAlgebraLift_of_eq_twoSidedIdeal_span (f : X → M)
    (rels : FreeMonoid X → FreeMonoid X → Prop)
    (hf : ∀ u v, rels u v → FreeMonoid.lift f u = FreeMonoid.lift f v)
    (hsurj : Function.Surjective (FreeMonoid.lift f))
    (hker : ∀ u v, FreeMonoid.lift f u = FreeMonoid.lift f v → conGen rels u v) :
    TwoSidedIdeal.ker
        (FreeAlgebra.lift R (fun x ↦ (of (f x) : twistedMonoidAlgebra R M α))).toRingHom =
      TwoSidedIdeal.span
        {z : FreeAlgebra R X | ∃ u v, rels u v ∧
          z = (wordWeight f α v : R) • freeMonoidToFreeAlgebra R X u -
            (wordWeight f α u : R) • freeMonoidToFreeAlgebra R X v} := by
  let e := ringQuotEquivOfKer (R := R) (α := α) f rels hf hsurj hker
  have hrel : RingQuot.relTwoSidedIdeal (twistedRel R α f rels) =
      TwoSidedIdeal.span
        {z : FreeAlgebra R X | ∃ u v, rels u v ∧
          z = (wordWeight f α v : R) • freeMonoidToFreeAlgebra R X u -
            (wordWeight f α u : R) • freeMonoidToFreeAlgebra R X v} := by
    rw [RingQuot.relTwoSidedIdeal_def]
    congr 1
    ext z
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      cases hab with
      | of huv => exact ⟨_, _, huv, rfl⟩
    · rintro ⟨u, v, huv, rfl⟩
      exact ⟨_, _, twistedRel.of huv, rfl⟩
  rw [← hrel]
  ext a
  rw [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    ← RingQuot.mkAlgHom_eq_zero_iff R (x := a)]
  constructor
  · intro ha
    apply e.injective
    rw [map_zero, ringQuotEquivOfKer_mkAlgHom]
    exact ha
  · intro ha
    rw [← ringQuotEquivOfKer_mkAlgHom f rels hf hsurj hker a, ha, map_zero]

/-- Exact two-sided ideal kernel of the canonical surmorphism
`MonoidAlgebra R (FreeMonoid X) →ₐ[R] twistedMonoidAlgebra R M α`. -/
theorem ker_monoidAlgebraLift_of_eq_twoSidedIdeal_span (f : X → M)
    (rels : FreeMonoid X → FreeMonoid X → Prop)
    (hf : ∀ u v, rels u v → FreeMonoid.lift f u = FreeMonoid.lift f v)
    (hsurj : Function.Surjective (FreeMonoid.lift f))
    (hker : ∀ u v, FreeMonoid.lift f u = FreeMonoid.lift f v → conGen rels u v) :
    TwoSidedIdeal.ker
        (MonoidAlgebra.lift R (twistedMonoidAlgebra R M α) (FreeMonoid X)
          (FreeMonoid.lift (fun x ↦ (of (f x) : twistedMonoidAlgebra R M α)))).toRingHom =
      TwoSidedIdeal.span
        {z : MonoidAlgebra R (FreeMonoid X) | ∃ u v, rels u v ∧
          z = MonoidAlgebra.single u (wordWeight f α v : R) -
            MonoidAlgebra.single v (wordWeight f α u : R)} := by
  let ψM := MonoidAlgebra.lift R (twistedMonoidAlgebra R M α) (FreeMonoid X)
    (FreeMonoid.lift (fun x ↦ (of (f x) : twistedMonoidAlgebra R M α)))
  let ψF := FreeAlgebra.lift R (fun x ↦ (of (f x) : twistedMonoidAlgebra R M α))
  let eqv := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := X)
  have hcomp : ψM.toRingHom.comp eqv.toRingHom = ψF.toRingHom := by
    apply RingHom.ext
    intro a
    change (ψM.comp eqv.toAlgHom) a = ψF a
    congr 1
    apply FreeAlgebra.hom_ext
    funext x
    simp only [Function.comp_apply, AlgHom.comp_apply, ← freeMonoidToFreeAlgebra_of (R := R) x]
    change ψM (eqv (freeMonoidToFreeAlgebra R X (FreeMonoid.of x))) = ψF (FreeAlgebra.ι R x)
    rw [equivMonoidAlgebraFreeMonoid_freeMonoidToFreeAlgebra]
    simp [ψM, ψF]
  let S_F : Set (FreeAlgebra R X) :=
    {z | ∃ u v, rels u v ∧
      z = (wordWeight f α v : R) • freeMonoidToFreeAlgebra R X u -
        (wordWeight f α u : R) • freeMonoidToFreeAlgebra R X v}
  let S_M : Set (MonoidAlgebra R (FreeMonoid X)) :=
    {z | ∃ u v, rels u v ∧
      z = MonoidAlgebra.single u (wordWeight f α v : R) -
        MonoidAlgebra.single v (wordWeight f α u : R)}
  have hkerF : TwoSidedIdeal.ker ψF.toRingHom = TwoSidedIdeal.span S_F :=
    ker_freeAlgebraLift_of_eq_twoSidedIdeal_span f rels hf hsurj hker
  have hle₁ : TwoSidedIdeal.span S_F ≤ (TwoSidedIdeal.span S_M).comap eqv.toRingHom := by
    rw [TwoSidedIdeal.span_le]
    rintro _ ⟨u, v, huv, rfl⟩
    simp only [SetLike.mem_coe, TwoSidedIdeal.mem_comap]
    refine TwoSidedIdeal.subset_span ⟨u, v, huv, ?_⟩
    change eqv ((wordWeight f α v : R) • freeMonoidToFreeAlgebra R X u -
      (wordWeight f α u : R) • freeMonoidToFreeAlgebra R X v) = _
    rw [map_sub, map_smul, map_smul, equivMonoidAlgebraFreeMonoid_freeMonoidToFreeAlgebra,
      equivMonoidAlgebraFreeMonoid_freeMonoidToFreeAlgebra, MonoidAlgebra.smul_single,
      MonoidAlgebra.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  have hle₂ : TwoSidedIdeal.span S_M ≤ (TwoSidedIdeal.span S_F).comap eqv.symm.toRingHom := by
    rw [TwoSidedIdeal.span_le]
    rintro _ ⟨u, v, huv, rfl⟩
    simp only [SetLike.mem_coe, TwoSidedIdeal.mem_comap]
    refine TwoSidedIdeal.subset_span ⟨u, v, huv, ?_⟩
    change eqv.symm (MonoidAlgebra.single u (wordWeight f α v : R) -
      MonoidAlgebra.single v (wordWeight f α u : R)) = _
    rw [map_sub, equivMonoidAlgebraFreeMonoid_symm_single,
      equivMonoidAlgebraFreeMonoid_symm_single]
  ext z
  rw [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hmem : ψM z = 0 ↔ ψF (eqv.symm z) = 0 := by
    have hz : eqv (eqv.symm z) = z := eqv.apply_symm_apply z
    have hcompz := RingHom.congr_fun hcomp (eqv.symm z)
    change ψM (eqv (eqv.symm z)) = ψF (eqv.symm z) at hcompz
    rw [hz] at hcompz
    rw [hcompz]
  rw [hmem, ← RingHom.coe_coe, ← AlgHom.toRingHom_eq_coe, ← TwoSidedIdeal.mem_ker, hkerF]
  constructor
  · intro hz
    have h := hle₁ hz
    rw [TwoSidedIdeal.mem_comap] at h
    change eqv (eqv.symm z) ∈ TwoSidedIdeal.span S_M at h
    rwa [eqv.apply_symm_apply] at h
  · intro hz
    have h := hle₂ hz
    rw [TwoSidedIdeal.mem_comap] at h
    exact h

end IdealKernels

/-! ### 5. Untwisted Specialization and Nontrivial Presentation Witnesses -/

section Witnesses

variable {R : Type*} [CommSemiring R] {M : Type*} [Monoid M] {X : Type*}

/-- Untwisted specialization (`α = 1`): `RingQuot` of unscaled monoid relations is isomorphic to
`MonoidAlgebra R M`. -/
noncomputable def monoidAlgebraRingQuotEquivOfKer (f : X → M)
    (rels : FreeMonoid X → FreeMonoid X → Prop)
    (hf : ∀ u v, rels u v → FreeMonoid.lift f u = FreeMonoid.lift f v)
    (hsurj : Function.Surjective (FreeMonoid.lift f))
    (hker : ∀ u v, FreeMonoid.lift f u = FreeMonoid.lift f v → conGen rels u v) :
    RingQuot (twistedRel R (1 : M → M → Rˣ) f rels) ≃ₐ[R] MonoidAlgebra R M :=
  (ringQuotEquivOfKer (R := R) (α := (1 : M → M → Rˣ)) f rels hf hsurj hker).trans
    (monoidAlgebraEquiv R M)

@[simp, grind =]
theorem monoidAlgebraRingQuotEquivOfKer_mkAlgHom (f : X → M)
    (rels : FreeMonoid X → FreeMonoid X → Prop)
    (hf : ∀ u v, rels u v → FreeMonoid.lift f u = FreeMonoid.lift f v)
    (hsurj : Function.Surjective (FreeMonoid.lift f))
    (hker : ∀ u v, FreeMonoid.lift f u = FreeMonoid.lift f v → conGen rels u v)
    (w : FreeMonoid X) :
    monoidAlgebraRingQuotEquivOfKer (R := R) f rels hf hsurj hker
        (RingQuot.mkAlgHom R (twistedRel R (1 : M → M → Rˣ) f rels)
          (freeMonoidToFreeAlgebra R X w)) =
      MonoidAlgebra.single (FreeMonoid.lift f w) (1 : R) := by
  rw [monoidAlgebraRingQuotEquivOfKer, AlgEquiv.trans_apply, ringQuotEquivOfKer_mkAlgHom,
    freeAlgebraLift_of_freeMonoidToFreeAlgebra, wordWeight_one_factorSet, Units.val_one,
    one_smul, monoidAlgebraEquiv_of]

/-- Quaternion-type `2`-cocycle on `Multiplicative (ZMod 2 × ZMod 2)` with values in `ℚˣ`. -/
def zmod2ProdCocycle (x y : Multiplicative (ZMod 2 × ZMod 2)) : ℚˣ :=
  (-1 : ℚˣ) ^ ((Multiplicative.toAdd x).1.val * (Multiplicative.toAdd y).2.val)

private lemma neg_one_pow_mod_two (m : ℕ) : (-1 : ℚˣ) ^ m = (-1 : ℚˣ) ^ (m % 2) := by
  have hsq : ((-1 : ℚˣ) ^ 2) = 1 := by decide
  conv_lhs => rw [← Nat.div_add_mod m 2]
  rw [pow_add, pow_mul, hsq, one_pow, one_mul]

private lemma zmod2ProdCocycle_aux (x1 y1 y2 z2 : ZMod 2) :
    ((x1 + y1).val * z2.val + x1.val * y2.val) % 2 =
      (y1.val * z2.val + x1.val * (y2 + z2).val) % 2 := by
  fin_cases x1 <;> fin_cases y1 <;> fin_cases y2 <;> fin_cases z2 <;> decide

/-- `zmod2ProdCocycle` satisfies the normalized `2`-cocycle axioms. -/
instance instIsFactorSetZmod2ProdCocycle : IsFactorSet zmod2ProdCocycle where
  cocycle x y z := by
    dsimp only [zmod2ProdCocycle]
    rw [← pow_add, ← pow_add]
    nth_rw 1 [neg_one_pow_mod_two]
    nth_rw 2 [neg_one_pow_mod_two]
    congr 1
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]
    exact zmod2ProdCocycle_aux _ _ _ _
  one_left x := by simp [zmod2ProdCocycle]

/-- Defining monoid presentation relations for `ZMod 2 × ZMod 2` over two Boolean generators. -/
inductive zmod2ProdRels : FreeMonoid Bool → FreeMonoid Bool → Prop
  | sq (b : Bool) : zmod2ProdRels (FreeMonoid.of b * FreeMonoid.of b) 1
  | comm : zmod2ProdRels
      (FreeMonoid.of false * FreeMonoid.of true)
      (FreeMonoid.of true * FreeMonoid.of false)

/-- Standard Boolean generators for `Multiplicative (ZMod 2 × ZMod 2)`. -/
def zmod2ProdGen (b : Bool) : Multiplicative (ZMod 2 × ZMod 2) :=
  Multiplicative.ofAdd (if b then (1, 0) else (0, 1))

private lemma zmod2ProdGen_sq (b : Bool) : zmod2ProdGen b * zmod2ProdGen b = 1 := by
  cases b <;> exact Multiplicative.toAdd.injective (by decide)

private lemma zmod2ProdGen_comm :
    zmod2ProdGen false * zmod2ProdGen true = zmod2ProdGen true * zmod2ProdGen false :=
  mul_comm _ _

private lemma lift_zmod2ProdGen_eq (w : FreeMonoid Bool) :
    FreeMonoid.lift zmod2ProdGen w =
      Multiplicative.ofAdd
        (((w.toList.count true : ℕ) : ZMod 2), ((w.toList.count false : ℕ) : ZMod 2)) := by
  induction w using FreeMonoid.inductionOn with
  | one => exact (ofAdd_zero).symm
  | of b => cases b <;> simp [zmod2ProdGen, Multiplicative.ofAdd]
  | mul u v ihu ihv =>
    simp only [map_mul, ihu, ihv, FreeMonoid.toList_mul, List.count_append, Nat.cast_add]
    apply Multiplicative.toAdd.injective
    simp

private lemma conGen_zmod2ProdRels_eq (w : FreeMonoid Bool) :
    conGen zmod2ProdRels w
      ((if (w.toList.count true) % 2 = 1 then FreeMonoid.of true else 1) *
       (if (w.toList.count false) % 2 = 1 then FreeMonoid.of false else 1)) := by
  let c := conGen zmod2ProdRels
  let nf (n m : ℕ) : FreeMonoid Bool :=
    (if n % 2 = 1 then FreeMonoid.of true else 1) *
      (if m % 2 = 1 then FreeMonoid.of false else 1)
  have hsq : ∀ b : Bool, c (FreeMonoid.of b * FreeMonoid.of b) 1 :=
    fun b ↦ ConGen.Rel.of _ _ (zmod2ProdRels.sq b)
  have hcomm : c (FreeMonoid.of false * FreeMonoid.of true)
      (FreeMonoid.of true * FreeMonoid.of false) :=
    ConGen.Rel.of _ _ zmod2ProdRels.comm
  have hF (m : ℕ) : c ((if m % 2 = 1 then FreeMonoid.of false else 1) * FreeMonoid.of true)
      (FreeMonoid.of true * (if m % 2 = 1 then FreeMonoid.of false else 1)) := by
    by_cases hm : m % 2 = 1
    · simp only [hm, ↓reduceIte]; exact hcomm
    · simp only [hm, ↓reduceIte, one_mul, mul_one]; exact c.refl _
  have hTT (n : ℕ) : c ((if n % 2 = 1 then FreeMonoid.of true else 1) * FreeMonoid.of true)
      (if (n + 1) % 2 = 1 then FreeMonoid.of true else 1) := by
    by_cases hn : n % 2 = 1
    · have hn1 : (n + 1) % 2 ≠ 1 := by omega
      simp only [hn, hn1, ↓reduceIte]; exact hsq true
    · have hn1 : (n + 1) % 2 = 1 := by omega
      simp only [hn, hn1, ↓reduceIte, one_mul]; exact c.refl _
  have hFF (m : ℕ) : c ((if m % 2 = 1 then FreeMonoid.of false else 1) * FreeMonoid.of false)
      (if (m + 1) % 2 = 1 then FreeMonoid.of false else 1) := by
    by_cases hm : m % 2 = 1
    · have hm1 : (m + 1) % 2 ≠ 1 := by omega
      simp only [hm, hm1, ↓reduceIte]; exact hsq false
    · have hm1 : (m + 1) % 2 = 1 := by omega
      simp only [hm, hm1, ↓reduceIte, one_mul]; exact c.refl _
  rcases w with ⟨l⟩
  induction l using List.reverseRecOn with
  | nil =>
    change c 1 (nf 0 0)
    simp only [nf]
    exact c.refl _
  | append_singleton l b ih =>
    change c (FreeMonoid.ofList l * FreeMonoid.of b) _
    have hcnt : ∀ b' : Bool, (FreeMonoid.ofList (l ++ [b])).toList.count b' =
        (FreeMonoid.ofList l).toList.count b' + (if b = b' then 1 else 0) := fun b' ↦ by
      cases b <;> cases b' <;> simp [List.count_append]
    rw [hcnt true, hcnt false]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      refine c.trans (c.mul ih (c.refl _)) ?_
      change c (nf (l.count true) (l.count false) * FreeMonoid.of false)
        (nf (l.count true) (l.count false + 1))
      simpa only [nf, mul_assoc] using c.mul (c.refl _) (hFF (l.count false))
    · simp only [↓reduceIte]
      refine c.trans (c.mul ih (c.refl _)) ?_
      change c (nf (l.count true) (l.count false) * FreeMonoid.of true)
        (nf (l.count true + 1) (l.count false))
      have h1 : c (nf (l.count true) (l.count false) * FreeMonoid.of true)
          ((if (l.count true) % 2 = 1 then FreeMonoid.of true else 1) * FreeMonoid.of true *
            (if (l.count false) % 2 = 1 then FreeMonoid.of false else 1)) := by
        simpa only [nf, mul_assoc] using c.mul (c.refl _) (hF (l.count false))
      exact c.trans h1 (c.mul (hTT (l.count true)) (c.refl _))

/-- Positive `[Nontrivial]` witness: over `ℚ` with the quaternion-type `2`-cocycle on
`Multiplicative (ZMod 2 × ZMod 2)`, `RingQuot (twistedRel ℚ zmod2ProdCocycle ...)` is isomorphic
as a `ℚ`-algebra to `twistedMonoidAlgebra ℚ (Multiplicative (ZMod 2 × ZMod 2)) zmod2ProdCocycle`,
and the twisted algebra is noncommutative while its untwisted counterpart is commutative. -/
theorem exists_noncomm_twistedPresentation_witness :
    ∃ (e : RingQuot (twistedRel ℚ zmod2ProdCocycle zmod2ProdGen zmod2ProdRels) ≃ₐ[ℚ]
        twistedMonoidAlgebra ℚ (Multiplicative (ZMod 2 × ZMod 2)) zmod2ProdCocycle)
      (e0 : RingQuot (twistedRel ℚ (1 : Multiplicative (ZMod 2 × ZMod 2) →
          Multiplicative (ZMod 2 × ZMod 2) → ℚˣ)
          zmod2ProdGen zmod2ProdRels) ≃ₐ[ℚ]
        MonoidAlgebra ℚ (Multiplicative (ZMod 2 × ZMod 2))),
      e (RingQuot.mkAlgHom ℚ _ (FreeAlgebra.ι ℚ true * FreeAlgebra.ι ℚ false)) ≠
        e (RingQuot.mkAlgHom ℚ _ (FreeAlgebra.ι ℚ false * FreeAlgebra.ι ℚ true)) ∧
      e0 (RingQuot.mkAlgHom ℚ _ (FreeAlgebra.ι ℚ true * FreeAlgebra.ι ℚ false)) =
        e0 (RingQuot.mkAlgHom ℚ _ (FreeAlgebra.ι ℚ false * FreeAlgebra.ι ℚ true)) := by
  have hf : ∀ u v, zmod2ProdRels u v →
      FreeMonoid.lift zmod2ProdGen u = FreeMonoid.lift zmod2ProdGen v := by
    rintro u v (b | _)
    · simp only [map_mul, FreeMonoid.lift_eval_of, map_one, zmod2ProdGen_sq]
    · simp only [map_mul, FreeMonoid.lift_eval_of, zmod2ProdGen_comm]
  have hsurj : Function.Surjective (FreeMonoid.lift zmod2ProdGen) := by
    intro g
    obtain ⟨a, b⟩ := g
    refine ⟨(if a = 1 then FreeMonoid.of true else 1) *
        (if b = 1 then FreeMonoid.of false else 1), ?_⟩
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp; rfl
    · simp [zmod2ProdGen]; rfl
    · simp [zmod2ProdGen]; rfl
    · simp only [↓reduceIte, map_mul, FreeMonoid.lift_eval_of, zmod2ProdGen]
      exact Multiplicative.toAdd.injective (by simp; rfl)
  have hker : ∀ u v, FreeMonoid.lift zmod2ProdGen u = FreeMonoid.lift zmod2ProdGen v →
      conGen zmod2ProdRels u v := by
    intro u v huv
    rw [lift_zmod2ProdGen_eq, lift_zmod2ProdGen_eq] at huv
    have hprod := congrArg Multiplicative.toAdd huv
    simp only [toAdd_ofAdd, Prod.mk.injEq] at hprod
    have h1 : (u.toList.count true) % 2 = (v.toList.count true) % 2 := by
      have h := congrArg ZMod.val hprod.1
      simpa [ZMod.val_natCast] using h
    have h2 : (u.toList.count false) % 2 = (v.toList.count false) % 2 := by
      have h := congrArg ZMod.val hprod.2
      simpa [ZMod.val_natCast] using h
    have hu := conGen_zmod2ProdRels_eq u
    have hv := conGen_zmod2ProdRels_eq v
    rw [h1, h2] at hu
    exact (conGen zmod2ProdRels).trans hu ((conGen zmod2ProdRels).symm hv)
  refine ⟨ringQuotEquivOfKer zmod2ProdGen zmod2ProdRels hf hsurj hker,
    monoidAlgebraRingQuotEquivOfKer zmod2ProdGen zmod2ProdRels hf hsurj hker, ?_, ?_⟩
  · intro heq
    simp only [map_mul, ringQuotEquivOfKer_mkAlgHom, FreeAlgebra.lift_ι_apply, of_mul_of] at heq
    have hc := congrArg (fun z ↦ (basis ℚ _ zmod2ProdCocycle).repr z
      (zmod2ProdGen true * zmod2ProdGen false)) heq
    have hcomm : zmod2ProdGen false * zmod2ProdGen true = zmod2ProdGen true * zmod2ProdGen false :=
      mul_comm _ _
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ← hcomm,
      ← basis_apply ℚ _ zmod2ProdCocycle (zmod2ProdGen false * zmod2ProdGen true),
      Module.Basis.repr_self, Finsupp.single_eq_same, mul_one] at hc
    have hz1 : zmod2ProdCocycle (zmod2ProdGen true) (zmod2ProdGen false) = -1 := by
      decide
    have hz2 : zmod2ProdCocycle (zmod2ProdGen false) (zmod2ProdGen true) = 1 := by
      decide
    rw [hz1, hz2] at hc
    norm_num at hc
  · simp only [map_mul, ← freeMonoidToFreeAlgebra_of (R := ℚ),
      monoidAlgebraRingQuotEquivOfKer_mkAlgHom, FreeMonoid.lift_eval_of, mul_comm]

end Witnesses

end TwistedMonoidAlgebra

