module

public import PaperLib.AlgebraicGeometry.LogCrystallineCohomology.LogDifferential.Kaehler

import TauCeti.RingTheory.GrothendieckRing

/-!
# Monoid-Algebra Logarithmic Differentials, Free Coordinate Bases, and Hollow Logarithmic Points

This module computes the universal module `Ω¹_{(B, M)/(A, M₀)}` of relative logarithmic Kähler
differentials on monoid algebras and hollow logarithmic points:

- For any additive monoid homomorphism `ψ : P →+ Q`, the explicit `A[Q]`-linear isomorphism
  `LogKaehlerDifferential.addMonoidAlgebraEquiv` identifying `Ω¹_{(A[Q], Q)/(A[P], P)}` with
  `A[Q] ⊗[ℤ] coker(ψ^gp)`.
- Free rank-`r` coordinate bases `LogKaehlerDifferential.coordinateBasis` and
  `LogKaehlerDifferential.logifiedCoordinateBasis` over `A[ℕ^r]` for both the pre-logarithmic
  and Kato-logified coordinate charts.
- The hollow logarithmic point isomorphism `LogKaehlerDifferential.hollowPointEquiv`, free basis
  `LogKaehlerDifferential.hollowPointBasis`, and nontriviality separation
  `LogKaehlerDifferential.subsingleton_kaehler_and_nontrivial_hollowPoint`.

## Main declarations

- `LogKaehlerDifferential.addMonoidAlgebraEquiv`,
  `LogKaehlerDifferential.addMonoidAlgebraEquiv_one_tmul_of`,
  `LogKaehlerDifferential.addMonoidAlgebraEquiv_symm_dlog`: explicit monoid-algebra cokernel
  isomorphism `A[Q] ⊗[ℤ] coker(ψ^gp) ≃ₗ[A[Q]] Ω¹_{(A[Q], Q)/(A[P], P)}`.
- `LogKaehlerDifferential.coordinateBasis`, `LogKaehlerDifferential.coordinateBasis_apply`,
  `LogKaehlerDifferential.instModuleFreeCoordinate`,
  `LogKaehlerDifferential.logifiedCoordinateBasis`,
  `LogKaehlerDifferential.logifiedCoordinateBasis_apply`,
  `LogKaehlerDifferential.instModuleFreeLogifiedCoordinate`: free rank-`r` coordinate bases on
  `A[ℕ^r]` before and after Kato logification.
- `LogKaehlerDifferential.hollowPointEquiv`, `LogKaehlerDifferential.hollowPointEquiv_single`,
  `LogKaehlerDifferential.hollowPointEquiv_symm_dlog`, `LogKaehlerDifferential.hollowPointBasis`,
  `LogKaehlerDifferential.hollowPointBasis_apply`,
  `LogKaehlerDifferential.instModuleFreeHollowPoint`,
  `LogKaehlerDifferential.instModuleFiniteHollowPoint`,
  `LogKaehlerDifferential.nontrivial_hollowPoint`,
  `LogKaehlerDifferential.subsingleton_kaehler_and_nontrivial_hollowPoint`: hollow logarithmic
  point differentials, freeness, finiteness, and nontriviality separation from classical `Ω[A⁄A]`.
-/

public section

open scoped TensorProduct

namespace LogKaehlerDifferential

section MonoidAlgebraAndHollowPoint

private def addEquivOfMul (Q : Type*) [AddCommMonoid Q] : Q ≃+ Additive (Multiplicative Q) :=
  ⟨⟨fun q ↦ Additive.ofMul (Multiplicative.ofAdd q), fun x ↦ x.toMul.toAdd,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

section MonoidAlgebraHelper
variable {A R₀ Q M₀ E : Type*} [CommRing A] [CommRing R₀] [AddCommMonoid Q]
  [Algebra R₀ (AddMonoidAlgebra A Q)] [CommMonoid M₀] [AddCommGroup E]
  [Module R₀ E] [Module (AddMonoidAlgebra A Q) E] [IsScalarTower R₀ (AddMonoidAlgebra A Q) E]

private noncomputable def monoidAlgDerAdd (δ : Q →+ E) : AddMonoidAlgebra A Q →+ E :=
  (Finsupp.liftAddHom fun q : Q ↦
    { toFun := fun a : A ↦ AddMonoidAlgebra.single q a • δ q
      map_zero' := by simp
      map_add' := fun _ _ ↦ by rw [AddMonoidAlgebra.single_add, add_smul] }).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

omit [CommRing R₀] [Algebra R₀ (AddMonoidAlgebra A Q)] [Module R₀ E]
  [IsScalarTower R₀ (AddMonoidAlgebra A Q) E] in
private lemma monoidAlgDerAdd_single (δ : Q →+ E) (q : Q) (a : A) :
    monoidAlgDerAdd (A := A) δ (AddMonoidAlgebra.single q a) =
      AddMonoidAlgebra.single q a • δ q := by simp [monoidAlgDerAdd]

omit [CommRing R₀] [Algebra R₀ (AddMonoidAlgebra A Q)] [Module R₀ E]
  [IsScalarTower R₀ (AddMonoidAlgebra A Q) E] in
private lemma monoidAlgDerAdd_leibniz (δ : Q →+ E) (f g : AddMonoidAlgebra A Q) :
    monoidAlgDerAdd (A := A) δ (f * g) =
      f • monoidAlgDerAdd (A := A) δ g + g • monoidAlgDerAdd (A := A) δ f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hf₁ hf₂ =>
    rw [add_mul, map_add, map_add, hf₁, hf₂, add_smul, smul_add, add_add_add_comm]
  | single q₁ a₁ =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hg₁ hg₂ =>
      rw [mul_add, map_add, map_add, hg₁, hg₂, smul_add, add_smul, add_add_add_comm]
    | single q₂ a₂ =>
      simp only [AddMonoidAlgebra.single_mul_single, monoidAlgDerAdd_single, map_add, smul_add,
        smul_smul, mul_comm a₂ a₁, add_comm q₂ q₁, add_comm]

private noncomputable def monoidAlgLogDerivation (f₀ : M₀ →* Multiplicative Q) (δ : Q →+ E)
    (hR₀ : ∀ r₀, monoidAlgDerAdd (A := A) δ (algebraMap R₀ (AddMonoidAlgebra A Q) r₀) = 0)
    (hf₀ : ∀ m₀, δ (f₀ m₀).toAdd = 0) :
    LogDerivation R₀ (AddMonoidAlgebra A Q) (AddMonoidAlgebra.of A Q) f₀ E :=
  ⟨{ toFun := monoidAlgDerAdd (A := A) δ
     map_add' := (monoidAlgDerAdd (A := A) δ).map_add
     map_smul' := fun r₀ f ↦ by
       rw [RingHom.id_apply, Algebra.smul_def, monoidAlgDerAdd_leibniz, hR₀ r₀, smul_zero,
         add_zero, IsScalarTower.algebraMap_smul]
     map_one_eq_zero' := by
       change monoidAlgDerAdd (A := A) δ (AddMonoidAlgebra.single 0 1) = 0
       rw [monoidAlgDerAdd_single, map_zero, smul_zero]
     leibniz' := monoidAlgDerAdd_leibniz δ },
   δ.comp (addEquivOfMul Q).symm.toAddMonoidHom,
   fun m ↦ monoidAlgDerAdd_single δ m.toAdd 1, fun m₀ ↦ hf₀ m₀⟩

private lemma D_addMonoidAlgebra_single (f₀ : M₀ →* Multiplicative Q) (q : Q) (a : A)
    {r₀ : R₀} (hsa : AddMonoidAlgebra.single q a =
      algebraMap R₀ (AddMonoidAlgebra A Q) r₀ * AddMonoidAlgebra.of A Q (Multiplicative.ofAdd q)) :
    D R₀ (AddMonoidAlgebra A Q) (AddMonoidAlgebra.of A Q) f₀ (AddMonoidAlgebra.single q a) =
      AddMonoidAlgebra.single q a • dlog R₀ (AddMonoidAlgebra A Q) (AddMonoidAlgebra.of A Q) f₀
        (Additive.ofMul (Multiplicative.ofAdd q)) := by
  conv_lhs => rw [hsa]
  rw [(D R₀ _ _ _).leibniz, (D R₀ _ _ _).map_algebraMap, smul_zero, add_zero, D_preLog,
    smul_smul, ← hsa]
end MonoidAlgebraHelper

/-- **Explicit monoid-algebra isomorphism**: for `ψ : P →+ Q` equipping `A[Q]` as an `A[P]`-algebra
via `AddMonoidAlgebra.mapDomainRingHom A ψ`, there is a canonical `A[Q]`-linear isomorphism
`A[Q] ⊗[ℤ] coker(ψ^gp) ≃ₗ[A[Q]] Ω¹_{(A[Q], Q)/(A[P], P)}`. -/
noncomputable def addMonoidAlgebraEquiv (A : Type*) [CommRing A] {P Q : Type*} [AddCommMonoid P]
    [AddCommMonoid Q] (ψ : P →+ Q) [Algebra (AddMonoidAlgebra A P) (AddMonoidAlgebra A Q)]
    (hψ : algebraMap (AddMonoidAlgebra A P) (AddMonoidAlgebra A Q) =
      AddMonoidAlgebra.mapDomainRingHom A ψ) :
    (AddMonoidAlgebra A Q ⊗[ℤ]
        (Algebra.GrothendieckAddGroup Q ⧸
          (Algebra.GrothendieckAddGroup.lift (Algebra.GrothendieckAddGroup.of.comp ψ)).range)) ≃ₗ[
      AddMonoidAlgebra A Q]
      LogKaehlerDifferential (AddMonoidAlgebra A P) (AddMonoidAlgebra A Q)
        (AddMonoidAlgebra.of A Q) ψ.toMultiplicative :=
  let ψgp := Algebra.GrothendieckAddGroup.lift (Algebra.GrothendieckAddGroup.of.comp ψ)
  let cl := (QuotientAddGroup.mk' ψgp.range).comp Algebra.GrothendieckAddGroup.of
  have hcl : ∀ p, cl (ψ p) = 0 := fun p ↦ (QuotientAddGroup.eq_zero_iff _).mpr
    ⟨Algebra.GrothendieckAddGroup.of p, Algebra.GrothendieckAddGroup.lift_apply_of _ p⟩
  let dlogQ := (dlog (AddMonoidAlgebra A P) (AddMonoidAlgebra A Q) (AddMonoidAlgebra.of A Q)
    ψ.toMultiplicative).comp (addEquivOfMul Q).toAddMonoidHom
  let gToLog := QuotientAddGroup.lift ψgp.range (Algebra.GrothendieckAddGroup.lift dlogQ) <| by
    rintro _ ⟨x, rfl⟩; obtain ⟨p₁, p₂, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of x
    rw [AddMonoidHom.mem_ker, map_sub, map_sub, Algebra.GrothendieckAddGroup.lift_apply_of,
      Algebra.GrothendieckAddGroup.lift_apply_of, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      Algebra.GrothendieckAddGroup.lift_apply_of, Algebra.GrothendieckAddGroup.lift_apply_of]
    have hb := fun p ↦ dlog_base (AddMonoidAlgebra A P) (AddMonoidAlgebra A Q)
      (AddMonoidAlgebra.of A Q) ψ.toMultiplicative (Multiplicative.ofAdd p)
    exact sub_eq_zero.mpr ((hb p₁).trans (hb p₂).symm)
  let fwd := gToLog.toIntLinearMap.liftBaseChange (AddMonoidAlgebra A Q)
  let inv := lift <| monoidAlgLogDerivation ψ.toMultiplicative
    ((TensorProduct.mk ℤ (AddMonoidAlgebra A Q) _ 1).toAddMonoidHom.comp cl)
    (fun r₀ ↦ by
      rw [hψ]
      induction r₀ using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
      | single p a =>
        rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
          monoidAlgDerAdd_single]; simp [hcl p])
    (fun m₀ ↦ by simp [hcl m₀.toAdd])
  have hg_cl : ∀ q, gToLog (cl q) =
      dlog (AddMonoidAlgebra A P) (AddMonoidAlgebra A Q) (AddMonoidAlgebra.of A Q)
        ψ.toMultiplicative (Additive.ofMul (Multiplicative.ofAdd q)) := fun q ↦ by
    change (Algebra.GrothendieckAddGroup.lift dlogQ) (Algebra.GrothendieckAddGroup.of q) = _
    rw [Algebra.GrothendieckAddGroup.lift_apply_of]; rfl
  LinearEquiv.ofLinearMap fwd inv
    (hom_ext
      (fun f ↦ by
        induction f using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add _ _ hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
        | single q a =>
          have hD := D_addMonoidAlgebra_single (R₀ := AddMonoidAlgebra A P) ψ.toMultiplicative q a
            (r₀ := AddMonoidAlgebra.single 0 a) (by
              rw [hψ, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
                map_zero, AddMonoidAlgebra.of_apply, toAdd_ofAdd,
                AddMonoidAlgebra.single_mul_single, zero_add, mul_one])
          rw [LinearMap.comp_apply, LinearMap.id_apply, hD, map_smul, map_smul,
            show inv (dlog _ _ _ _ (Additive.ofMul (Multiplicative.ofAdd q))) =
              (1 : AddMonoidAlgebra A Q) ⊗ₜ[ℤ] cl q from lift_dlog _ _,
            LinearMap.liftBaseChange_tmul, one_smul, AddMonoidHom.coe_toIntLinearMap, hg_cl])
      fun m ↦ by
        rw [LinearMap.comp_apply, LinearMap.id_apply,
          show inv (dlog _ _ _ _ (Additive.ofMul m)) =
            (1 : AddMonoidAlgebra A Q) ⊗ₜ[ℤ] cl m.toAdd from lift_dlog _ m,
          LinearMap.liftBaseChange_tmul, one_smul, AddMonoidHom.coe_toIntLinearMap, hg_cl,
          ofAdd_toAdd])
    (TensorProduct.AlgebraTensorModule.ext fun b c ↦ by
      obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective ψgp.range c
      obtain ⟨q₁, q₂, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of g
      have h1 : ∀ q, inv (fwd ((1 : AddMonoidAlgebra A Q) ⊗ₜ[ℤ] cl q)) =
          (1 : AddMonoidAlgebra A Q) ⊗ₜ[ℤ] cl q := fun q ↦ by
        rw [LinearMap.liftBaseChange_tmul, one_smul, AddMonoidHom.coe_toIntLinearMap, hg_cl]
        exact lift_dlog _ (Multiplicative.ofAdd q)
      change inv (fwd (b ⊗ₜ[ℤ] (cl q₁ - cl q₂))) = b ⊗ₜ[ℤ] (cl q₁ - cl q₂)
      rw [show b ⊗ₜ[ℤ] (cl q₁ - cl q₂) =
          b • ((1 : AddMonoidAlgebra A Q) ⊗ₜ[ℤ] cl q₁) -
            b • ((1 : AddMonoidAlgebra A Q) ⊗ₜ[ℤ] cl q₂) by
        simp [TensorProduct.tmul_sub, TensorProduct.smul_tmul'],
        map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, h1, h1])

/-- `addMonoidAlgebraEquiv` sends `1 ⊗ [of q]` to `dlog (e^q)`. -/
theorem addMonoidAlgebraEquiv_one_tmul_of (A : Type*) [CommRing A]
    {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q] (ψ : P →+ Q)
    [Algebra (AddMonoidAlgebra A P) (AddMonoidAlgebra A Q)]
    (hψ : algebraMap (AddMonoidAlgebra A P) (AddMonoidAlgebra A Q) =
      AddMonoidAlgebra.mapDomainRingHom A ψ) (q : Q) :
    addMonoidAlgebraEquiv A ψ hψ
        ((1 : AddMonoidAlgebra A Q) ⊗ₜ[ℤ]
          QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q)) =
      dlog (AddMonoidAlgebra A P) (AddMonoidAlgebra A Q) (AddMonoidAlgebra.of A Q)
        ψ.toMultiplicative (Additive.ofMul (Multiplicative.ofAdd q)) := by
  let dlogQ := (dlog (AddMonoidAlgebra A P) (AddMonoidAlgebra A Q) (AddMonoidAlgebra.of A Q)
      ψ.toMultiplicative).comp (addEquivOfMul Q).toAddMonoidHom
  change ((QuotientAddGroup.lift _ (Algebra.GrothendieckAddGroup.lift dlogQ) _).toIntLinearMap
    |>.liftBaseChange _) ((1 : AddMonoidAlgebra A Q) ⊗ₜ[ℤ]
      QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q)) = _
  rw [LinearMap.liftBaseChange_tmul, one_smul, AddMonoidHom.coe_toIntLinearMap,
    QuotientAddGroup.lift_mk, Algebra.GrothendieckAddGroup.lift_apply_of]; rfl

/-- `(addMonoidAlgebraEquiv A ψ hψ).symm` sends `dlog (e^q)` back to `1 ⊗ [of q]`. -/
@[simp, grind =] theorem addMonoidAlgebraEquiv_symm_dlog (A : Type*) [CommRing A]
    {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q] (ψ : P →+ Q)
    [Algebra (AddMonoidAlgebra A P) (AddMonoidAlgebra A Q)]
    (hψ : algebraMap (AddMonoidAlgebra A P) (AddMonoidAlgebra A Q) =
      AddMonoidAlgebra.mapDomainRingHom A ψ) (q : Q) :
    (addMonoidAlgebraEquiv A ψ hψ).symm
        (dlog (AddMonoidAlgebra A P) (AddMonoidAlgebra A Q) (AddMonoidAlgebra.of A Q)
          ψ.toMultiplicative (Additive.ofMul (Multiplicative.ofAdd q))) =
      (1 : AddMonoidAlgebra A Q) ⊗ₜ[ℤ]
        QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q) :=
  (addMonoidAlgebraEquiv A ψ hψ).injective <| by
    rw [LinearEquiv.apply_symm_apply, addMonoidAlgebraEquiv_one_tmul_of]

private noncomputable def finCoordEquiv {A B M₀ M : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [CommMonoid M₀] [CommMonoid M] {β : M →* B} {f₀ : M₀ →* M} {r : ℕ} (gen : Fin r → M)
    (Δ : LogDerivation A B β f₀ (Fin r → B))
    (hgen : ∀ i j, Δ.dlog (Additive.ofMul (gen i)) j = (Pi.single i (1 : B) : Fin r → B) j)
    (hdlog : ∀ m, dlog A B β f₀ (Additive.ofMul m) =
      ∑ i : Fin r, Δ.dlog (Additive.ofMul m) i • dlog A B β f₀ (Additive.ofMul (gen i)))
    (hD : ∀ b, (∑ i : Fin r, Δ.toDerivation b i • dlog A B β f₀ (Additive.ofMul (gen i))) =
      D A B β f₀ b) :
    (Fin r → B) ≃ₗ[B] LogKaehlerDifferential A B β f₀ :=
  let fwd : (Fin r → B) →ₗ[B] LogKaehlerDifferential A B β f₀ :=
    { toFun := fun v ↦ ∑ i : Fin r, v i • dlog A B β f₀ (Additive.ofMul (gen i))
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, mul_smul] }
  let inv := lift Δ
  LinearEquiv.ofLinearMap fwd inv
    (hom_ext
      (fun b ↦ by
        rw [LinearMap.comp_apply, LinearMap.id_apply, show inv (D A B β f₀ b) = Δ.toDerivation b
          from lift_D Δ b]; exact hD b)
      fun m ↦ by
        rw [LinearMap.comp_apply, LinearMap.id_apply,
          show inv (dlog A B β f₀ (Additive.ofMul m)) = Δ.dlog (Additive.ofMul m) from
            lift_dlog Δ m]
        exact (hdlog m).symm)
    (LinearMap.ext fun v ↦ by
      ext j
      simp only [LinearMap.coe_comp, Function.comp_apply, fwd, LinearMap.coe_mk, AddHom.coe_mk,
        map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, inv, lift_dlog,
        LinearMap.id_coe, id_eq]
      simp_rw [hgen, Pi.single_apply]; simp)

private noncomputable def baseChangePreLogEquiv {A B M₀ M₀' M : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [CommMonoid M₀] [CommMonoid M₀'] [CommMonoid M] (β : M →* B)
    (f₀ : M₀ →* M) (g₀ : M₀' →* M)
    (hf : ∀ m₀, dlog A B β g₀ (Additive.ofMul (f₀ m₀)) = 0)
    (hg : ∀ m₀', dlog A B β f₀ (Additive.ofMul (g₀ m₀')) = 0) :
    LogKaehlerDifferential A B β f₀ ≃ₗ[B] LogKaehlerDifferential A B β g₀ :=
  LinearEquiv.ofLinearMap
    (lift ⟨D A B β g₀, dlog A B β g₀, D_preLog A B β g₀, hf⟩)
    (lift ⟨D A B β f₀, dlog A B β f₀, D_preLog A B β f₀, hg⟩)
    (hom_ext (fun _ ↦ by simp) (fun _ ↦ by simp))
    (hom_ext (fun _ ↦ by simp) (fun _ ↦ by simp))

/-- Free rank-`r` coordinate basis `i ↦ dlog (x_i)` of `Ω¹_{(A[ℕ^r], ℕ^r)/(A, 1)}` over `A[ℕ^r]`. -/
noncomputable def coordinateBasis (A : Type*) [CommRing A] (r : ℕ) :
    Module.Basis (Fin r) (AddMonoidAlgebra A (Fin r → ℕ))
      (LogKaehlerDifferential A (AddMonoidAlgebra A (Fin r → ℕ))
        (AddMonoidAlgebra.of A (Fin r → ℕ)) (1 : PUnit.{1} →* Multiplicative (Fin r → ℕ))) :=
  let coordHom : (Fin r → ℕ) →+ (Fin r → AddMonoidAlgebra A (Fin r → ℕ)) :=
    ⟨⟨fun x i ↦ (x i : AddMonoidAlgebra A (Fin r → ℕ)), by ext; simp⟩, fun _ _ ↦ by ext; simp⟩
  have hdlog : ∀ x : Fin r → ℕ,
      dlog A (AddMonoidAlgebra A (Fin r → ℕ)) (AddMonoidAlgebra.of A (Fin r → ℕ))
          (1 : PUnit.{1} →* Multiplicative (Fin r → ℕ)) (Additive.ofMul (Multiplicative.ofAdd x)) =
        ∑ i : Fin r, (x i : AddMonoidAlgebra A (Fin r → ℕ)) •
          dlog A (AddMonoidAlgebra A (Fin r → ℕ)) (AddMonoidAlgebra.of A (Fin r → ℕ))
            (1 : PUnit.{1} →* Multiplicative (Fin r → ℕ))
            (Additive.ofMul (Multiplicative.ofAdd (Pi.single i 1))) := fun x ↦ by
    let dQ := (dlog A (AddMonoidAlgebra A (Fin r → ℕ)) (AddMonoidAlgebra.of A (Fin r → ℕ))
      (1 : PUnit.{1} →* Multiplicative (Fin r → ℕ))).comp (addEquivOfMul (Fin r → ℕ)).toAddMonoidHom
    change dQ x = ∑ i : Fin r, (x i : AddMonoidAlgebra A (Fin r → ℕ)) • dQ (Pi.single i 1)
    conv_lhs => rw [show x = ∑ i : Fin r, x i • Pi.single i (1 : ℕ) by
      ext j; simp [Pi.single_apply]]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_nsmul, Nat.cast_smul_eq_nsmul]
  (Pi.basisFun (AddMonoidAlgebra A (Fin r → ℕ)) (Fin r)).map <|
    finCoordEquiv (fun i ↦ Multiplicative.ofAdd (Pi.single i 1))
      (monoidAlgLogDerivation (1 : PUnit.{1} →* Multiplicative (Fin r → ℕ)) coordHom
        (fun a ↦ by
          rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, monoidAlgDerAdd_single,
            map_zero, smul_zero])
        (fun _ ↦ map_zero coordHom))
      (fun i j ↦ by simp [monoidAlgLogDerivation, addEquivOfMul, coordHom, Pi.single_apply])
      (fun m ↦ hdlog m.toAdd)
      (fun f ↦ by
        induction f using AddMonoidAlgebra.induction_linear with
        | zero => simp [monoidAlgLogDerivation]
        | add _ _ hx hy =>
          simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib] at hx hy ⊢
          rw [hx, hy]
        | single x a =>
          rw [D_addMonoidAlgebra_single (R₀ := A) _ x a (r₀ := a) (by simp), hdlog x,
            Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change (monoidAlgDerAdd coordHom (AddMonoidAlgebra.single x a)) i • _ = _
          rw [monoidAlgDerAdd_single, Pi.smul_apply, smul_smul]; rfl)

/-- The `i`-th vector of `coordinateBasis A r` is `dlog (x_i)`. -/
@[simp, grind =] theorem coordinateBasis_apply (A : Type*) [CommRing A] (r : ℕ) (i : Fin r) :
    coordinateBasis A r i =
      dlog A (AddMonoidAlgebra A (Fin r → ℕ)) (AddMonoidAlgebra.of A (Fin r → ℕ))
        (1 : PUnit.{1} →* Multiplicative (Fin r → ℕ))
        (Additive.ofMul (Multiplicative.ofAdd (Pi.single i 1))) := by
  change (∑ j : Fin r, (Pi.basisFun (AddMonoidAlgebra A (Fin r → ℕ)) (Fin r) i j) • _) = _
  rw [Pi.basisFun_apply,
    Finset.sum_eq_single i (fun j _ hji ↦ by rw [Pi.single_eq_of_ne hji, zero_smul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same, one_smul]

/-- `Ω¹_{(A[ℕ^r], ℕ^r)/(A, 1)}` is a free `A[ℕ^r]`-module. -/
instance instModuleFreeCoordinate (A : Type*) [CommRing A] (r : ℕ) :
    Module.Free (AddMonoidAlgebra A (Fin r → ℕ))
      (LogKaehlerDifferential A (AddMonoidAlgebra A (Fin r → ℕ))
        (AddMonoidAlgebra.of A (Fin r → ℕ)) (1 : PUnit.{1} →* Multiplicative (Fin r → ℕ))) :=
  Module.Free.of_basis (coordinateBasis A r)

/-- Free rank-`r` coordinate basis `i ↦ dlog (toLogification x_i)` of
`Ω¹_{(A[ℕ^r], (ℕ^r)^a)/(A, Aˣ)}` over `A[ℕ^r]` for the Kato-logified coordinate chart. -/
noncomputable def logifiedCoordinateBasis (A : Type*) [CommRing A] (r : ℕ) :
    Module.Basis (Fin r) (AddMonoidAlgebra A (Fin r → ℕ))
      (LogKaehlerDifferential A (AddMonoidAlgebra A (Fin r → ℕ))
        (AddMonoidAlgebra.of A (Fin r → ℕ)).logify
        ((AddMonoidAlgebra.of A (Fin r → ℕ)).unitsToLogification.comp
          (Units.map (algebraMap A (AddMonoidAlgebra A (Fin r → ℕ)) : A →* _)))) :=
  have hcompat : (AddMonoidAlgebra.of A (Fin r → ℕ)).comp
        (1 : PUnit.{1} →* Multiplicative (Fin r → ℕ)) =
      (algebraMap A (AddMonoidAlgebra A (Fin r → ℕ)) : A →* _).comp (1 : PUnit.{1} →* A) := by
    ext; simp
  (coordinateBasis A r).map <| (logificationEquiv hcompat).trans <|
    baseChangePreLogEquiv (AddMonoidAlgebra.of A (Fin r → ℕ)).logify _ _
      (fun q₀ ↦ by
        obtain ⟨⟨⟩, u₀, rfl⟩ := (1 : PUnit.{1} →* A).exists_rep_logification q₀
        rw [show (1 : PUnit.{1} →* A).toLogification PUnit.unit = 1 from map_one _, one_mul,
          MonoidHom.Logification.map_unitsToLogification]
        exact dlog_base _ _ _ _ u₀)
      (fun u₀ ↦ by
        rw [MonoidHom.comp_apply, ← MonoidHom.Logification.map_unitsToLogification
          (β := AddMonoidAlgebra.of A (Fin r → ℕ))
          (algebraMap A (AddMonoidAlgebra A (Fin r → ℕ)) : A →* _)
          (1 : PUnit.{1} →* Multiplicative (Fin r → ℕ)) hcompat u₀]
        exact dlog_base _ _ _ _ _)

/-- The `i`-th vector of `logifiedCoordinateBasis A r` is `dlog (toLogification x_i)`. -/
@[simp, grind =] theorem logifiedCoordinateBasis_apply (A : Type*) [CommRing A] (r : ℕ)
    (i : Fin r) :
    logifiedCoordinateBasis A r i =
      dlog A (AddMonoidAlgebra A (Fin r → ℕ)) (AddMonoidAlgebra.of A (Fin r → ℕ)).logify
        ((AddMonoidAlgebra.of A (Fin r → ℕ)).unitsToLogification.comp
          (Units.map (algebraMap A (AddMonoidAlgebra A (Fin r → ℕ)) : A →* _)))
        (Additive.ofMul ((AddMonoidAlgebra.of A (Fin r → ℕ)).toLogification
          (Multiplicative.ofAdd (Pi.single i 1)))) := by
  simp only [logifiedCoordinateBasis, Module.Basis.map_apply, coordinateBasis_apply,
    LinearEquiv.trans_apply, logificationEquiv_dlog]
  exact lift_dlog _ _

/-- `Ω¹_{(A[ℕ^r], (ℕ^r)^a)/(A, Aˣ)}` is a free `A[ℕ^r]`-module. -/
instance instModuleFreeLogifiedCoordinate (A : Type*) [CommRing A] (r : ℕ) :
    Module.Free (AddMonoidAlgebra A (Fin r → ℕ))
      (LogKaehlerDifferential A (AddMonoidAlgebra A (Fin r → ℕ))
        (AddMonoidAlgebra.of A (Fin r → ℕ)).logify
        ((AddMonoidAlgebra.of A (Fin r → ℕ)).unitsToLogification.comp
          (Units.map (algebraMap A (AddMonoidAlgebra A (Fin r → ℕ)) : A →* _)))) :=
  Module.Free.of_basis (logifiedCoordinateBasis A r)

/-- **Hollow logarithmic point isomorphism**: `(Fin r → A) ≃ₗ[A]
Ω¹_{(A, HollowLogMonoid A r)/(A, Aˣ)}` via `v ↦ ∑ i, v i • dlog (stdGen i)`. -/
noncomputable def hollowPointEquiv (A : Type*) [CommRing A] (r : ℕ) :
    (Fin r → A) ≃ₗ[A]
      LogKaehlerDifferential A A (HollowLogMonoid.hollowLogHom A r) HollowLogMonoid.ofUnit :=
  let expHom : Additive (HollowLogMonoid A r) →+ (Fin r → A) :=
    ⟨⟨fun x i ↦ (x.toMul.exp i : A), by ext; simp⟩,
      fun x y ↦ by ext i; change (((x.toMul * y.toMul).exp i : ℕ) : A) = _; simp⟩
  finCoordEquiv HollowLogMonoid.stdGen
    ⟨(0 : Derivation A A (Fin r → A)), expHom,
      fun m ↦ by
        symm; by_cases hm : m.exp = 0
        · rw [show expHom (Additive.ofMul m) = 0 by ext; simp [expHom, hm], smul_zero]; rfl
        · rw [HollowLogMonoid.hollowLogHom_eq_zero_of_exp_ne_zero hm, zero_smul]; rfl,
      fun _ ↦ by ext; simp [expHom]⟩
    (fun i j ↦ by simp [expHom, HollowLogMonoid.stdGen_exp, Pi.single_apply])
    (fun m ↦ by
      let mkExp : (Fin r → ℕ) →+ Additive (HollowLogMonoid A r) :=
        ⟨⟨fun x ↦ Additive.ofMul ⟨x, 1⟩, rfl⟩,
          fun _ _ ↦ congrArg Additive.ofMul (HollowLogMonoid.ext rfl (one_mul 1).symm)⟩
      let dH := (dlog A A (HollowLogMonoid.hollowLogHom A r) HollowLogMonoid.ofUnit).comp mkExp
      have hm : m = (⟨m.exp, 1⟩ : HollowLogMonoid A r) * HollowLogMonoid.ofUnit m.unit :=
        HollowLogMonoid.ext (funext fun _ ↦ (add_zero _).symm) (one_mul m.unit).symm
      conv_lhs => rw [hm]
      rw [ofMul_mul, map_add, dlog_base, add_zero]
      change dH m.exp = ∑ i : Fin r, (m.exp i : A) • dH (Pi.single i 1)
      conv_lhs => rw [show m.exp = ∑ i : Fin r, m.exp i • Pi.single i (1 : ℕ) by
        ext j; simp [Pi.single_apply]]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_nsmul, Nat.cast_smul_eq_nsmul])
    (fun a ↦ by
      symm; simpa using
        (D A A (HollowLogMonoid.hollowLogHom A r) HollowLogMonoid.ofUnit).map_algebraMap a)

/-- `hollowPointEquiv A r` sends `Pi.single i a` to `a • dlog (stdGen i)`. -/
@[simp, grind =] theorem hollowPointEquiv_single (A : Type*) [CommRing A] (r : ℕ) (i : Fin r)
    (a : A) : hollowPointEquiv A r (Pi.single i a : Fin r → A) =
      a • dlog A A (HollowLogMonoid.hollowLogHom A r) HollowLogMonoid.ofUnit
        (Additive.ofMul (HollowLogMonoid.stdGen i)) := by
  change (∑ j : Fin r, (Pi.single i a : Fin r → A) j • _) = _
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [Pi.single_eq_of_ne hji, zero_smul])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same]

/-- The `i`-th coordinate of `(hollowPointEquiv A r).symm (dlog m)` is `(m.exp i : A)`. -/
@[simp, grind =] theorem hollowPointEquiv_symm_dlog (A : Type*) [CommRing A] (r : ℕ)
    (m : HollowLogMonoid A r) (i : Fin r) : (hollowPointEquiv A r).symm
      (dlog A A (HollowLogMonoid.hollowLogHom A r) HollowLogMonoid.ofUnit
        (Additive.ofMul m)) i = (m.exp i : A) := congrFun (lift_dlog _ m) i

/-- Free rank-`r` basis `i ↦ dlog (stdGen i)` of `Ω¹_{(A, HollowLogMonoid A r)/(A, Aˣ)}`. -/
noncomputable def hollowPointBasis (A : Type*) [CommRing A] (r : ℕ) :
    Module.Basis (Fin r) A
      (LogKaehlerDifferential A A (HollowLogMonoid.hollowLogHom A r) HollowLogMonoid.ofUnit) :=
  (Pi.basisFun A (Fin r)).map (hollowPointEquiv A r)

/-- The `i`-th vector of `hollowPointBasis A r` is `dlog (stdGen i)`. -/
@[simp, grind =] theorem hollowPointBasis_apply (A : Type*) [CommRing A] (r : ℕ) (i : Fin r) :
    hollowPointBasis A r i =
      dlog A A (HollowLogMonoid.hollowLogHom A r) HollowLogMonoid.ofUnit
        (Additive.ofMul (HollowLogMonoid.stdGen i)) := by simp [hollowPointBasis]

/-- `Ω¹_{(A, HollowLogMonoid A r)/(A, Aˣ)}` is a free `A`-module. -/
instance instModuleFreeHollowPoint (A : Type*) [CommRing A] (r : ℕ) :
    Module.Free A
      (LogKaehlerDifferential A A (HollowLogMonoid.hollowLogHom A r) HollowLogMonoid.ofUnit) :=
  Module.Free.of_basis (hollowPointBasis A r)

/-- `Ω¹_{(A, HollowLogMonoid A r)/(A, Aˣ)}` is a finitely generated `A`-module. -/
instance instModuleFiniteHollowPoint (A : Type*) [CommRing A] (r : ℕ) :
    Module.Finite A
      (LogKaehlerDifferential A A (HollowLogMonoid.hollowLogHom A r) HollowLogMonoid.ofUnit) :=
  Module.Finite.of_basis (hollowPointBasis A r)

/-- **Hollow logarithmic point nontriviality**: over any `[Nontrivial A]` and `0 < r`,
`LogKaehlerDifferential A A (HollowLogMonoid.hollowLogHom A r) HollowLogMonoid.ofUnit` is
nontrivial. -/
theorem nontrivial_hollowPoint (A : Type*) [CommRing A] [Nontrivial A] {r : ℕ} (hr : 0 < r) :
    Nontrivial
      (LogKaehlerDifferential A A (HollowLogMonoid.hollowLogHom A r) HollowLogMonoid.ofUnit) := by
  refine ⟨⟨hollowPointBasis A r ⟨0, hr⟩, 0, fun h ↦ ?_⟩⟩
  have h1 : (hollowPointEquiv A r).symm (hollowPointBasis A r ⟨0, hr⟩) ⟨0, hr⟩ = 0 := by
    rw [h, map_zero, Pi.zero_apply]
  rw [hollowPointBasis_apply, hollowPointEquiv_symm_dlog, HollowLogMonoid.stdGen_exp,
    Pi.single_eq_same, Nat.cast_one] at h1
  exact one_ne_zero h1

/-- **Classical vs. logarithmic differentials on the hollow logarithmic point**: for
`[Nontrivial A]` and `0 < r`, `Ω[A⁄A]` is `Subsingleton` whereas
`Ω¹_{(A, HollowLogMonoid A r)/(A, Aˣ)}` is `Nontrivial`. -/
theorem subsingleton_kaehler_and_nontrivial_hollowPoint (A : Type*) [CommRing A] [Nontrivial A]
    {r : ℕ} (hr : 0 < r) :
    Subsingleton Ω[A⁄A] ∧
      Nontrivial
        (LogKaehlerDifferential A A (HollowLogMonoid.hollowLogHom A r) HollowLogMonoid.ofUnit) :=
  ⟨KaehlerDifferential.subsingleton_of_surjective A A Function.surjective_id,
    nontrivial_hollowPoint A hr⟩

end MonoidAlgebraAndHollowPoint
end LogKaehlerDifferential
