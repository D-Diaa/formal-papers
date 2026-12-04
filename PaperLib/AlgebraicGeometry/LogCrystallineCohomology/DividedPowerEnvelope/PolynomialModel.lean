module

public import PaperLib.Algebra.KoszulTateResolutions.DividedPowerShift
public import PaperLib.AlgebraicGeometry.LogCrystallineCohomology.DividedPowerEnvelope.Envelope

import PaperLib.RingTheory.Ideal.DividedPowers.Envelope

/-!
# Polynomial Divided-Power Envelope Model and Boundary Witnesses

For any commutative ring `R`, this module identifies Berthelot's universal divided-power envelope
`D_{R[X]}((X))` relative to `(⊥, dividedPowersBot R)` with the rank-`1` divided-power algebra
`Γ_R(R)` via the canonical divided-power `R`-algebra isomorphism
`DividedPowers.DPEnvelope.polynomialEquiv R`, computes the degree-`d` coordinate of the image of
any polynomial `f : R[X]` in `DividedPowerAlgebra.rankOneBasis R`, and establishes concrete
injectivity and surjectivity boundary witnesses over `ℤ`, `ZMod p`, and
`TrivSqZeroExt (ZMod 2) (ZMod 2)`.

## Main declarations

- `DividedPowers.DPEnvelope.polynomialToGamma`, `DividedPowers.DPEnvelope.gammaToPolynomial`,
  `DividedPowers.DPEnvelope.polynomialEquiv`: canonical divided-power `R`-algebra isomorphism
  `D_{R[X]}((X)) ≃ₐ[R] Γ_R(R)` sending `δ̄_n(ι_{R[X]}(X))` to `dp R n 1`.
- `DividedPowers.DPEnvelope.polynomialEquiv_algebraMap_X`,
  `DividedPowers.DPEnvelope.polynomialEquiv_mk_dp_X`,
  `DividedPowers.DPEnvelope.polynomialEquiv_dpow_X`,
  `DividedPowers.DPEnvelope.polynomialEquiv_symm_dp_one`,
  `DividedPowers.DPEnvelope.isDPMorphism_polynomialEquiv`,
  `DividedPowers.DPEnvelope.isDPMorphism_polynomialEquiv_symm`: simp/evaluation API and
  divided-power morphism compatibility for `polynomialEquiv R`.
- `DividedPowers.DPEnvelope.repr_polynomialEquiv_algebraMap`: coordinate formula
  `(rankOneBasis R).repr (polynomialEquiv R (algebraMap R[X] _ f)) d = f.coeff d * (d ! : R)`.
- `DividedPowers.not_surjective_algebraMap_dpEnvelope_of_prime_not_isUnit`,
  `DividedPowers.injective_algebraMap_dpEnvelope_int`,
  `DividedPowers.not_surjective_algebraMap_dpEnvelope_int`,
  `DividedPowers.not_injective_algebraMap_dpEnvelope_zmod`,
  `DividedPowers.not_surjective_algebraMap_dpEnvelope_zmod`,
  `DividedPowers.not_surjective_algebraMap_trivSqZeroExt_zmod_two`: concrete injectivity,
  non-surjectivity, and idempotence boundary witnesses over `ℤ`, `ZMod p`, and
  `TrivSqZeroExt (ZMod 2) (ZMod 2)`.
-/

public section

open scoped Nat Polynomial

namespace DividedPowers

open PaperLib.DividedPowers (isDPMorphism_dividedPowersBot)

namespace DPEnvelope

section PolynomialModel
variable (R : Type*) [CommRing R]

private lemma map_span_X_le_augmentationIdeal :
    (Ideal.span ({Polynomial.X} : Set R[X])).map
      (Polynomial.aeval (DividedPowerAlgebra.dp R 1 (1 : R))).toRingHom ≤
      DividedPowerAlgebra.augmentationIdeal R R := by
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
  change Polynomial.aeval (DividedPowerAlgebra.dp R 1 (1 : R)) Polynomial.X ∈ _
  rw [Polynomial.aeval_X]; exact DividedPowerAlgebra.dp_mem_augmentationIdeal one_ne_zero 1

/-- Forward `R`-algebra morphism `D_{R[X]}((X)) →ₐ[R] Γ_R(R)` induced by `X ↦ dp R 1 1`. -/
noncomputable def polynomialToGamma :
    DPEnvelope (dividedPowersBot R) (Ideal.span ({Polynomial.X} : Set R[X])) →ₐ[R]
      DividedPowerAlgebra R R :=
  lift (DividedPowerAlgebra.augmentationDividedPowers R R)
    (isDPMorphism_dividedPowersBot (DividedPowerAlgebra.augmentationDividedPowers R R) _)
    (Polynomial.aeval (DividedPowerAlgebra.dp R 1 (1 : R)))
    (map_span_X_le_augmentationIdeal R)

/-- Inverse `R`-algebra morphism `Γ_R(R) →ₐ[R] D_{R[X]}((X))` induced by `1 ↦ ι_{R[X]}(X)`. -/
noncomputable def gammaToPolynomial :
    DividedPowerAlgebra R R →ₐ[R]
      DPEnvelope (dividedPowersBot R) (Ideal.span ({Polynomial.X} : Set R[X])) :=
  DividedPowerAlgebra.lift
    (dividedPowers (dividedPowersBot R) (Ideal.span ({Polynomial.X} : Set R[X])))
    (LinearMap.toSpanSingleton R _
      (algebraMap R[X]
        (DPEnvelope (dividedPowersBot R) (Ideal.span ({Polynomial.X} : Set R[X]))) Polynomial.X))
    fun r ↦ by
      rw [LinearMap.toSpanSingleton_apply]
      exact Submodule.smul_of_tower_mem _ r
        (mem_dpIdeal_algebraMap (dividedPowersBot R) _ (Ideal.subset_span rfl))

/-- Canonical divided-power `R`-algebra isomorphism `D_{R[X]}((X)) ≃ₐ[R] Γ_R(R)` sending
`δ̄_n(ι_{R[X]}(X))` to `dp R n 1`. -/
noncomputable def polynomialEquiv :
    DPEnvelope (dividedPowersBot R) (Ideal.span ({Polynomial.X} : Set R[X])) ≃ₐ[R]
      DividedPowerAlgebra R R :=
  let JX : Ideal R[X] := Ideal.span ({Polynomial.X} : Set R[X])
  let D := DPEnvelope (dividedPowersBot R) JX
  AlgEquiv.ofAlgHom (polynomialToGamma R) (gammaToPolynomial R)
    (DividedPowerAlgebra.algHom_ext fun n r ↦ by
      have hr : (r : R) = r • (1 : R) := (mul_one r).symm
      conv_lhs => rw [hr, DividedPowerAlgebra.dp_smul]
      conv_rhs => rw [hr, DividedPowerAlgebra.dp_smul]
      rw [map_smul, AlgHom.id_apply]; refine congrArg (r ^ n • ·) ?_
      rw [AlgHom.comp_apply, gammaToPolynomial, DividedPowerAlgebra.lift_apply_dp,
        LinearMap.toSpanSingleton_apply, one_smul,
        dpow_algebraMap (dividedPowersBot R) JX (Ideal.subset_span rfl) n,
        polynomialToGamma, lift_mk_dp]
      change (DividedPowerAlgebra.augmentationDividedPowers R R).dpow n
        (Polynomial.aeval (DividedPowerAlgebra.dp R 1 (1 : R)) Polynomial.X) = _
      rw [Polynomial.aeval_X, DividedPowerAlgebra.augmentationDividedPowers_dp_one])
    (by
      have hcomp_dp : (dividedPowers (dividedPowersBot R) JX).IsDPMorphism
          (dividedPowers (dividedPowersBot R) JX)
          ((gammaToPolynomial R).comp (polynomialToGamma R)).toRingHom :=
        (DividedPowerAlgebra.isDPMorphism_lift _ _ _).comp (dividedPowers (dividedPowersBot R) JX)
          (isDPMorphism_lift (DividedPowerAlgebra.augmentationDividedPowers R R)
            (isDPMorphism_dividedPowersBot (DividedPowerAlgebra.augmentationDividedPowers R R) _)
            (Polynomial.aeval (DividedPowerAlgebra.dp R 1 (1 : R)))
            (map_span_X_le_augmentationIdeal R))
      have hg : ((gammaToPolynomial R).comp (polynomialToGamma R)).comp
          (IsScalarTower.toAlgHom R R[X] D) = IsScalarTower.toAlgHom R R[X] D := by
        refine Polynomial.algHom_ext ?_
        change gammaToPolynomial R (polynomialToGamma R (algebraMap R[X] D Polynomial.X)) =
          algebraMap R[X] D Polynomial.X
        have h1 : polynomialToGamma R (algebraMap R[X] D Polynomial.X) =
            DividedPowerAlgebra.dp R 1 (1 : R) := by
          rw [polynomialToGamma, lift_algebraMap, Polynomial.aeval_X]
        rw [h1, gammaToPolynomial, DividedPowerAlgebra.lift_apply_dp,
          LinearMap.toSpanSingleton_apply, one_smul]
        exact (dividedPowers (dividedPowersBot R) JX).dpow_one
          (mem_dpIdeal_algebraMap (dividedPowersBot R) JX (Ideal.subset_span rfl))
      exact (lift_unique (dividedPowers (dividedPowersBot R) JX)
        (isDPMorphism_dividedPowersBot _ _) (IsScalarTower.toAlgHom R R[X] D)
        (map_algebraMap_le_dpIdeal _ JX) hcomp_dp fun b ↦ AlgHom.congr_fun hg b).trans
        (lift_unique (dividedPowers (dividedPowersBot R) JX)
          (isDPMorphism_dividedPowersBot _ _) (IsScalarTower.toAlgHom R R[X] D)
          (map_algebraMap_le_dpIdeal _ JX) (f := AlgHom.id R D)
          ⟨Ideal.map_le_iff_le_comap.mpr fun _ hz ↦ Ideal.mem_comap.mpr hz,
            fun _ _ ↦ rfl⟩ fun _ ↦ rfl).symm)

/-- Under `polynomialEquiv R`, the image of `Polynomial.X` maps to
`DividedPowerAlgebra.dp R 1 1`. -/
@[simp, grind =]
theorem polynomialEquiv_algebraMap_X :
    polynomialEquiv R
      (algebraMap R[X]
        (DPEnvelope (dividedPowersBot R) (Ideal.span ({Polynomial.X} : Set R[X]))) Polynomial.X) =
      DividedPowerAlgebra.dp R 1 1 := by
  change polynomialToGamma R (algebraMap R[X] _ Polynomial.X) = _
  rw [polynomialToGamma, lift_algebraMap, Polynomial.aeval_X]

/-- Under `polynomialEquiv R`, the quotient class `mk _ _ (dp R[X] n ⟨Polynomial.X, hX⟩)` maps
to `DividedPowerAlgebra.dp R n 1`. -/
@[simp, grind =]
theorem polynomialEquiv_mk_dp_X (n : ℕ)
    (hX : Polynomial.X ∈ Ideal.span ({Polynomial.X} : Set R[X])) :
    polynomialEquiv R
      (mk (dividedPowersBot R) (Ideal.span ({Polynomial.X} : Set R[X]))
        (DividedPowerAlgebra.dp R[X] n ⟨Polynomial.X, hX⟩)) =
      DividedPowerAlgebra.dp R n 1 := by
  change polynomialToGamma R (mk _ _ (DividedPowerAlgebra.dp R[X] n ⟨Polynomial.X, hX⟩)) = _
  rw [polynomialToGamma, lift_mk_dp]
  change (DividedPowerAlgebra.augmentationDividedPowers R R).dpow n
    (Polynomial.aeval (DividedPowerAlgebra.dp R 1 (1 : R)) Polynomial.X) = _
  rw [Polynomial.aeval_X, DividedPowerAlgebra.augmentationDividedPowers_dp_one]

/-- Under `polynomialEquiv R`, the `n`-th divided power of `ι_{R[X]}(X)` maps to `dp R n 1`. -/
@[grind =]
theorem polynomialEquiv_dpow_X (n : ℕ) :
    polynomialEquiv R
      ((dividedPowers (dividedPowersBot R) (Ideal.span ({Polynomial.X} : Set R[X]))).dpow n
        (algebraMap R[X] _ Polynomial.X)) =
      DividedPowerAlgebra.dp R n 1 := by
  rw [dpow_algebraMap (dividedPowersBot R) _ (Ideal.subset_span rfl) n, polynomialEquiv_mk_dp_X]

/-- The inverse isomorphism `(polynomialEquiv R).symm` sends `DividedPowerAlgebra.dp R n 1` to
the `n`-th divided power of `algebraMap R[X] _ Polynomial.X`. -/
@[simp, grind =]
theorem polynomialEquiv_symm_dp_one (n : ℕ) :
    (polynomialEquiv R).symm (DividedPowerAlgebra.dp R n 1) =
      (dividedPowers (dividedPowersBot R) (Ideal.span ({Polynomial.X} : Set R[X]))).dpow n
        (algebraMap R[X] _ Polynomial.X) :=
  (polynomialEquiv R).injective (by rw [AlgEquiv.apply_symm_apply, polynomialEquiv_dpow_X])

/-- `DPEnvelope.polynomialEquiv R` is a divided-power morphism. -/
theorem isDPMorphism_polynomialEquiv :
    (dividedPowers (dividedPowersBot R) (Ideal.span ({Polynomial.X} : Set R[X]))).IsDPMorphism
      (DividedPowerAlgebra.augmentationDividedPowers R R) (polynomialEquiv R).toRingHom := by
  rw [show (polynomialEquiv R).toRingHom = (polynomialToGamma R).toRingHom from
    RingHom.ext fun _ ↦ rfl]
  exact isDPMorphism_lift (DividedPowerAlgebra.augmentationDividedPowers R R)
    (isDPMorphism_dividedPowersBot (DividedPowerAlgebra.augmentationDividedPowers R R) _)
    (Polynomial.aeval (DividedPowerAlgebra.dp R 1 (1 : R)))
    (map_span_X_le_augmentationIdeal R)

/-- `(DPEnvelope.polynomialEquiv R).symm` is a divided-power morphism. -/
theorem isDPMorphism_polynomialEquiv_symm :
    (DividedPowerAlgebra.augmentationDividedPowers R R).IsDPMorphism
      (dividedPowers (dividedPowersBot R) (Ideal.span ({Polynomial.X} : Set R[X])))
      (polynomialEquiv R).symm.toRingHom := by
  rw [show (polynomialEquiv R).symm.toRingHom = (gammaToPolynomial R).toRingHom from
    RingHom.ext fun _ ↦ rfl]
  exact DividedPowerAlgebra.isDPMorphism_lift _ _ _

/-- Under `polynomialEquiv R`, the image of `f : R[X]` has degree-`d` coordinate
`f.coeff d * (d ! : R)` in the `R`-basis `(dp R d 1)_{d : ℕ}` of `Γ_R(R)`. -/
theorem repr_polynomialEquiv_algebraMap (f : R[X]) (d : ℕ) :
    (DividedPowerAlgebra.rankOneBasis R).repr
      (polynomialEquiv R
        (algebraMap R[X]
          (DPEnvelope (dividedPowersBot R) (Ideal.span ({Polynomial.X} : Set R[X]))) f)) d =
      f.coeff d * (d ! : R) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, map_add, Finsupp.add_apply, hp, hq, Polynomial.coeff_add, add_mul]
  | monomial n r =>
    have hmon : Polynomial.monomial n r = r • Polynomial.X ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Algebra.smul_def, Polynomial.algebraMap_eq]
    rw [hmon, ← IsScalarTower.toAlgHom_apply R R[X], map_smul, map_smul, map_pow, map_pow,
      IsScalarTower.toAlgHom_apply, polynomialEquiv_algebraMap_X,
      ← DividedPowerAlgebra.natFactorial_mul_dp_eq n (1 : R), ← nsmul_eq_mul,
      ← DividedPowerAlgebra.rankOneBasis_apply R n, map_smul, map_nsmul, Finsupp.smul_apply,
      Finsupp.nsmul_apply, Module.Basis.repr_self, Finsupp.single_apply, ← hmon,
      Polynomial.coeff_monomial]
    rcases eq_or_ne n d with rfl | hnd <;> simp [*]

end PolynomialModel

end DPEnvelope

section Witnesses

/-- Whenever `p` is prime and `(p : R)` is a non-unit in `R`, `R[X] → D_{R[X]}((X))` is not
surjective. -/
theorem not_surjective_algebraMap_dpEnvelope_of_prime_not_isUnit {R : Type*} [CommRing R]
    {p : ℕ} (hp : p.Prime) (hpR : ¬ IsUnit (p : R)) :
    ¬ Function.Surjective
      (algebraMap R[X]
        (DPEnvelope (dividedPowersBot R) (Ideal.span ({Polynomial.X} : Set R[X])))) := by
  intro hsurj
  obtain ⟨f, hf⟩ := hsurj ((DPEnvelope.polynomialEquiv R).symm (DividedPowerAlgebra.dp R p 1))
  have hcoord := DPEnvelope.repr_polynomialEquiv_algebraMap R f p
  rw [hf, AlgEquiv.apply_symm_apply, ← DividedPowerAlgebra.rankOneBasis_apply R p,
    Module.Basis.repr_self, Finsupp.single_eq_same] at hcoord
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hp.pos le_rfl
  exact hpR (isUnit_of_dvd_unit ⟨(m : R), by rw [hm, Nat.cast_mul]⟩
    (IsUnit.of_mul_eq_one_right (f.coeff p) hcoord.symm))

/-- Over `ℤ`, the canonical homomorphism `ℤ[X] → D_{ℤ[X]}((X))` is injective. -/
theorem injective_algebraMap_dpEnvelope_int :
    Function.Injective
      (algebraMap ℤ[X]
        (DPEnvelope (dividedPowersBot ℤ) (Ideal.span ({Polynomial.X} : Set ℤ[X])))) := by
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]; intro f hf
  rw [Ideal.mem_bot]; ext d; rw [Polynomial.coeff_zero]
  have hcoord := DPEnvelope.repr_polynomialEquiv_algebraMap ℤ f d
  rw [RingHom.mem_ker.mp hf, map_zero, map_zero, Finsupp.zero_apply] at hcoord
  exact (mul_eq_zero.mp hcoord.symm).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))

/-- Over `ℤ`, the canonical homomorphism `ℤ[X] → D_{ℤ[X]}((X))` is not surjective. -/
theorem not_surjective_algebraMap_dpEnvelope_int :
    ¬ Function.Surjective
      (algebraMap ℤ[X]
        (DPEnvelope (dividedPowersBot ℤ) (Ideal.span ({Polynomial.X} : Set ℤ[X])))) :=
  not_surjective_algebraMap_dpEnvelope_of_prime_not_isUnit Nat.prime_two fun h ↦ by
    rcases Int.isUnit_iff.mp h with h1 | h1 <;> omega

/-- Over `ZMod p` (`p` prime), `(ZMod p)[X] → D_{(ZMod p)[X]}((X))` is not injective. -/
theorem not_injective_algebraMap_dpEnvelope_zmod (p : ℕ) [hp : Fact p.Prime] :
    ¬ Function.Injective
      (algebraMap (ZMod p)[X]
        (DPEnvelope (dividedPowersBot (ZMod p))
          (Ideal.span ({Polynomial.X} : Set (ZMod p)[X])))) := by
  intro hinj
  have hXp_ne : (Polynomial.X ^ p : (ZMod p)[X]) ≠ 0 := fun h0 ↦ by
    have hc : (Polynomial.X ^ p : (ZMod p)[X]).coeff p = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_X_pow_self] at hc; exact one_ne_zero hc
  refine hXp_ne (hinj ?_); rw [map_zero]
  apply (DPEnvelope.polynomialEquiv (ZMod p)).injective
  rw [map_zero, map_pow, map_pow, DPEnvelope.polynomialEquiv_algebraMap_X,
    ← DividedPowerAlgebra.natFactorial_mul_dp_eq p (1 : ZMod p),
    ← map_natCast (algebraMap (ZMod p) (DividedPowerAlgebra (ZMod p) (ZMod p))) p !,
    (ZMod.natCast_eq_zero_iff p ! p).mpr (Nat.dvd_factorial hp.out.pos le_rfl), map_zero, zero_mul]

/-- Over `ZMod p` (`p` prime), `(ZMod p)[X] → D_{(ZMod p)[X]}((X))` is not surjective. -/
theorem not_surjective_algebraMap_dpEnvelope_zmod (p : ℕ) [hp : Fact p.Prime] :
    ¬ Function.Surjective
      (algebraMap (ZMod p)[X]
        (DPEnvelope (dividedPowersBot (ZMod p))
          (Ideal.span ({Polynomial.X} : Set (ZMod p)[X])))) :=
  not_surjective_algebraMap_dpEnvelope_of_prime_not_isUnit hp.out fun h ↦ by
    rw [CharP.cast_eq_zero (ZMod p) p] at h; exact not_isUnit_zero h

/-- Boundary witness for idempotence: over `A = ZMod 2` with `I = ⊥`, the ideal
`J = ker(fst) = (ε)` of `B = TrivSqZeroExt (ZMod 2) (ZMod 2)` satisfies `J ^ 2 = 0` (so `J` carries
square-zero divided powers compatible with `dividedPowersBot (ZMod 2)`), yet `J ≠ I B = ⊥` and
`B → D_{B, 0}(J)` is not surjective. -/
theorem not_surjective_algebraMap_trivSqZeroExt_zmod_two :
    let J : Ideal (TrivSqZeroExt (ZMod 2) (ZMod 2)) :=
      RingHom.ker (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)).toRingHom
    J ^ 2 = 0 ∧
      ¬ Function.Surjective
        (algebraMap (TrivSqZeroExt (ZMod 2) (ZMod 2))
          (DPEnvelope (dividedPowersBot (ZMod 2)) J)) := by
  dsimp only
  let B := TrivSqZeroExt (ZMod 2) (ZMod 2)
  let J : Ideal B := RingHom.ker (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)).toRingHom
  have hmem_inr : ∀ {b : B}, b ∈ J → b = TrivSqZeroExt.inr b.snd := fun {b} hb ↦ by
    ext
    · exact RingHom.mem_ker.mp hb
    · simp
  refine ⟨?_, ?_⟩
  · rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro x hx y hy; rw [Ideal.mem_bot, hmem_inr hx, hmem_inr hy, TrivSqZeroExt.inr_mul_inr]
  · intro hsurj
    have hmul0 : ∀ x y : ZMod 2,
        DividedPowerAlgebra.embed (ZMod 2) (ZMod 2) x *
          DividedPowerAlgebra.embed (ZMod 2) (ZMod 2) y = 0 := fun x y ↦ by
      rw [DividedPowerAlgebra.embed_def, DividedPowerAlgebra.embed_def,
        show x = x • (1 : ZMod 2) from (mul_one x).symm,
        show y = y • (1 : ZMod 2) from (mul_one y).symm,
        DividedPowerAlgebra.dp_smul, DividedPowerAlgebra.dp_smul, pow_one, pow_one,
        smul_mul_smul_comm, DividedPowerAlgebra.dp_mul]
      have h2 : ((2 : ℕ) : DividedPowerAlgebra (ZMod 2) (ZMod 2)) = 0 := by
        rw [← map_natCast (algebraMap (ZMod 2) (DividedPowerAlgebra (ZMod 2) (ZMod 2))) 2]
        exact map_zero _
      change (x * y) • ((2 : ℕ) • DividedPowerAlgebra.dp (ZMod 2) 2 1) = 0
      rw [nsmul_eq_mul, h2, zero_mul, smul_zero]
    let g : B →ₐ[ZMod 2] DividedPowerAlgebra (ZMod 2) (ZMod 2) :=
      TrivSqZeroExt.lift (Algebra.ofId (ZMod 2) (DividedPowerAlgebra (ZMod 2) (ZMod 2)))
        (DividedPowerAlgebra.embed (ZMod 2) (ZMod 2)) hmul0
        (fun r x ↦ by rw [LinearMap.map_smul, Algebra.smul_def, Algebra.ofId_apply])
        (fun r x ↦ by
          rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_comm, ← smul_eq_mul,
            LinearMap.map_smul, Algebra.smul_def, Algebra.ofId_apply, Algebra.commutes])
    have hg_inr : ∀ m : ZMod 2, g (TrivSqZeroExt.inr m) =
        DividedPowerAlgebra.dp (ZMod 2) 1 m := fun m ↦ by
      dsimp only [g]; rw [TrivSqZeroExt.lift_apply_inr, DividedPowerAlgebra.embed_def]
    have hgJ : J.map g.toRingHom ≤ DividedPowerAlgebra.augmentationIdeal (ZMod 2) (ZMod 2) :=
      Ideal.map_le_iff_le_comap.mpr fun b hb ↦ by
        rw [Ideal.mem_comap, hmem_inr hb]; change g (TrivSqZeroExt.inr b.snd) ∈ _
        rw [hg_inr]; exact DividedPowerAlgebra.dp_mem_augmentationIdeal one_ne_zero b.snd
    let gTil := DPEnvelope.lift (DividedPowerAlgebra.augmentationDividedPowers (ZMod 2) (ZMod 2))
      (isDPMorphism_dividedPowersBot _ _) g hgJ
    obtain ⟨f, hf⟩ := DividedPowerAlgebra.exists_algHom_trivSqZeroExt_dp
    obtain ⟨b, hb⟩ := hsurj
      ((DPEnvelope.dividedPowers (dividedPowersBot (ZMod 2)) J).dpow 2
        (algebraMap B _ (TrivSqZeroExt.inr 1)))
    have hrhs : gTil ((DPEnvelope.dividedPowers (dividedPowersBot (ZMod 2)) J).dpow 2
        (algebraMap B _ (TrivSqZeroExt.inr 1))) =
        DividedPowerAlgebra.dp (ZMod 2) 2 1 := by
      change gTil.toRingHom _ = _
      rw [(DPEnvelope.isDPMorphism_lift _ _ g hgJ).map_dpow
        (DPEnvelope.mem_dpIdeal_algebraMap _ J (RingHom.mem_ker.mpr rfl))]
      change (DividedPowerAlgebra.augmentationDividedPowers (ZMod 2) (ZMod 2)).dpow 2
        (gTil (algebraMap B _ (TrivSqZeroExt.inr 1))) = _
      rw [DPEnvelope.lift_algebraMap, hg_inr,
        DividedPowerAlgebra.augmentationDividedPowers_dp_one]
    have hlhs : f (gTil (algebraMap B _ b)) = TrivSqZeroExt.inl b.fst := by
      rw [DPEnvelope.lift_algebraMap, ← b.inl_fst_add_inr_snd_eq, map_add, map_add,
        ← TrivSqZeroExt.algebraMap_eq_inl, g.commutes, f.commutes,
        TrivSqZeroExt.algebraMap_eq_inl, hg_inr, hf]
      simp
    have hval := congrArg f (congrArg gTil hb)
    rw [hlhs, hrhs, hf] at hval
    simpa using congrArg TrivSqZeroExt.snd hval

end Witnesses

end DividedPowers
