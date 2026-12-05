module

public import PaperLib.RingTheory.Almost.Unramified
public import Mathlib.Algebra.DualNumber
public import TauCeti.RingTheory.Almost.RootSetup
public import TauCeti.RingTheory.Almost.ValuationRing

import PaperLib.RingTheory.Almost.FaithfullyFlat
import PaperLib.RingTheory.Almost.Projective.Finite
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Permanence, Classicalization, and Separation Witnesses for Almost Étale Algebras

Building on `PaperLib.RingTheory.Almost.Unramified`, this module develops permanence,
almost-isomorphism invariance, localization classicalization, and separation witnesses for almost
unramified, almost étale, and almost finite étale algebras over `S = (V, m)` under standard Lean
axioms:

1. **Classical bridges & permanence (`\label{thm:rt-almost-etale-classical-bridge}`,
   `\label{thm:rt-almost-etale-permanence}`)**: reflexivity, classical separable and étale bridges,
   base change `R' ⊗[R] B`, binary products `B₁ × B₂`, towers `R → B → C`, and tensor products
   `B₁ ⊗[R] B₂`.
2. **Almost-isomorphism invariance (`\label{thm:rt-almost-etale-almost-iso}`)**: invariance along
   any `f : B →ₐ[R] B'` whose `V`-linear (or `S.baseChange R`-linear) map is an almost isomorphism,
   and along `R`-algebra equivalences `B ≃ₐ[R] B'`.
3. **Classicalization away from `ε ∈ S.ideal` (`\label{thm:rt-almost-etale-localization-away}`)**:
   inverting `ε ∈ S.ideal` yields separable `R_ε`-algebras and finite projective étale
   `R_ε`-algebras.
4. **Fibered diagonal vs. dual numbers (`\label{def:rt-almost-etale-fibered-diagonal}`,
   `\label{thm:rt-almost-etale-fibered-diagonal}`,
   `\label{def:rt-almost-etale-euler-derivation}`,
   `\label{thm:rt-almost-etale-separation-witnesses}`)**: `Almost.BasicSetup.fiberedDiagonal S`
   (`Δ_m(V) ⊆ V × V`) is almost finite étale over `V`, yet étale, separable, or module-finite over
   `V` iff `S.ideal.FG` (`Almost.BasicSetup.tfae_fiberedDiagonal`); conversely `DualNumber V` is
   finite free of rank `2` yet almost unramified iff `S.ideal = ⊥`.

## Main declarations

* `Almost.BasicSetup.IsAlmostFiniteEtale.self`,
  `Almost.BasicSetup.isAlmostUnramified_of_isSeparableAlgebra`,
  `Almost.BasicSetup.isAlmostEtale_of_etale`,
  `Almost.BasicSetup.isAlmostFiniteEtale_of_finite_of_etale`,
  `Almost.BasicSetup.IsAlmostFiniteEtale.baseChange`,
  `Almost.BasicSetup.IsAlmostFiniteEtale.tensorProduct`,
  `Almost.BasicSetup.IsAlmostFiniteEtale.prod`,
  `Almost.BasicSetup.IsAlmostFiniteEtale.trans`
* `Almost.BasicSetup.IsAlmostIso.isAlmostUnramified_iff`,
  `Almost.BasicSetup.IsAlmostIso.isAlmostEtale_iff`,
  `Almost.BasicSetup.IsAlmostIso.isAlmostFiniteEtale_iff`,
  `AlgEquiv.isAlmostUnramified_iff`, `AlgEquiv.isAlmostEtale_iff`,
  `AlgEquiv.isAlmostFiniteEtale_iff`,
  `Almost.BasicSetup.IsAlmostUnramified.isSeparableAlgebra_of_isLocalization_away`,
  `Almost.BasicSetup.IsAlmostFiniteEtale.finite_and_projective_and_etale_of_isLocalization_away`
* `Almost.BasicSetup.fiberedDiagonal`, `Almost.BasicSetup.isAlmostFiniteEtale_fiberedDiagonal`,
  `Almost.BasicSetup.tfae_fiberedDiagonal`,
  `Almost.BasicSetup.exists_fiberedDiagonal_almostFiniteEtale_not_etale_not_finite`,
  `Almost.BasicSetup.dualNumberEulerDerivation`,
  `Almost.BasicSetup.isAlmostUnramified_dualNumber_iff`,
  `Almost.BasicSetup.dualNumber_int_free_finite_and_not_isAlmostUnramified`
-/

public section

open TensorProduct LinearMap Submodule
open TauCeti.Almost (BasicSetup)
open TauCeti.Almost.BasicSetup

namespace Almost.BasicSetup

universe u v w w₁ w₂

/-! ### 1. Identity and Classical Bridge -/

section SetupAndClassicalBridge

section ClassicalUnramified
variable {V : Type u} [CommRing V] (S : BasicSetup V)
  (R : Type v) (B : Type w) [CommRing R] [CommRing B] [Algebra V B] [Algebra R B]
/-- Every commutative separable `R`-algebra `B` is almost unramified over `R` relative to `S`. -/
theorem isAlmostUnramified_of_isSeparableAlgebra [Algebra.IsSeparableAlgebra R B] :
    S.IsAlmostUnramified R B := by
  rw [isAlmostUnramified_iff]; intro ε _
  have h1 : IsAlmostSeparabilityElem R (1 : V) (Algebra.separabilityIdempotent R B) :=
    (isAlmostSeparabilityElem_one_iff R _).mpr
      (Algebra.isSeparabilityIdempotent_separabilityIdempotent R B)
  exact ⟨_, by simpa only [mul_one] using h1.smul ε⟩

/-- Every étale commutative `R`-algebra `B` is almost unramified over `R` relative to `S`. -/
theorem isAlmostUnramified_of_etale [Algebra.Etale R B] : S.IsAlmostUnramified R B := by
  have := (Algebra.isSeparableAlgebra_iff_formallyUnramified R B).mpr inferInstance
  exact isAlmostUnramified_of_isSeparableAlgebra S R B
end ClassicalUnramified

section ClassicalEtale
variable {V : Type u} [CommRing V] (S : BasicSetup V) (R : Type v) [CommRing R] [Algebra V R]
/-- Every commutative `V`-algebra `R` is almost unramified over itself relative to `S`. -/
theorem IsAlmostUnramified.self : S.IsAlmostUnramified R R :=
  isAlmostUnramified_of_isSeparableAlgebra S R R
variable (B : Type w) [CommRing B] [Algebra V B] [Algebra R B]
/-- Every flat commutative separable `R`-algebra `B` is almost étale over `R` relative to `S`. -/
theorem isAlmostEtale_of_flat_of_isSeparableAlgebra [Module.Flat R B]
    [Algebra.IsSeparableAlgebra R B] : S.IsAlmostEtale R B :=
  (isAlmostEtale_iff S R B).mpr
    ⟨isAlmostFlat_of_flat (S.baseChange R), isAlmostUnramified_of_isSeparableAlgebra S R B⟩

/-- Every étale commutative `R`-algebra `B` is almost étale over `R` relative to `S`. -/
theorem isAlmostEtale_of_etale [Algebra.Etale R B] : S.IsAlmostEtale R B := by
  have := (Algebra.isSeparableAlgebra_iff_formallyUnramified R B).mpr inferInstance
  exact isAlmostEtale_of_flat_of_isSeparableAlgebra S R B

/-- Every commutative `V`-algebra `R` is almost étale over itself relative to `S`. -/
theorem IsAlmostEtale.self : S.IsAlmostEtale R R := isAlmostEtale_of_etale S R R

/-- Every projective separable commutative `R`-algebra `B` is almost finite étale over `R`. -/
theorem isAlmostFiniteEtale_of_projective_of_isSeparableAlgebra [Module.Projective R B]
    [Algebra.IsSeparableAlgebra R B] : S.IsAlmostFiniteEtale R B := by
  have := Algebra.IsSeparableAlgebra.finite_of_projective R B
  exact (isAlmostFiniteEtale_iff S R B).mpr ⟨isAlmostEtale_of_flat_of_isSeparableAlgebra S R B,
    isAlmostFiniteProjective_of_finite_of_projective (S.baseChange R)⟩

/-- Every finite projective étale `R`-algebra `B` is almost finite étale over `R`. -/
theorem isAlmostFiniteEtale_of_finite_of_projective_of_etale [Module.Finite R B]
    [Module.Projective R B] [Algebra.Etale R B] : S.IsAlmostFiniteEtale R B :=
  (isAlmostFiniteEtale_iff S R B).mpr ⟨isAlmostEtale_of_etale S R B,
    isAlmostFiniteProjective_of_finite_of_projective (S.baseChange R)⟩

/-- Every module-finite étale `R`-algebra `B` is almost finite étale over `R` relative to `S`. -/
theorem isAlmostFiniteEtale_of_finite_of_etale [Module.Finite R B]
    [Algebra.Etale R B] : S.IsAlmostFiniteEtale R B := by
  have : Module.Projective R B :=
    ((Algebra.projective_and_isSeparableAlgebra_iff_finite_and_etale R B).mpr
      ⟨inferInstance, inferInstance⟩).1
  exact isAlmostFiniteEtale_of_finite_of_projective_of_etale S R B

/-- Every commutative `V`-algebra `R` is almost finite étale over itself relative to `S`. -/
theorem IsAlmostFiniteEtale.self : S.IsAlmostFiniteEtale R R :=
  isAlmostFiniteEtale_of_finite_of_etale S R R
end ClassicalEtale
end SetupAndClassicalBridge

/-! ### 2. Base Change, Binary Products, Tower Composition, and Tensor Products -/

section Permanence
section BaseChange
variable {V : Type u} [CommRing V] {S : BasicSetup V}
  {R : Type v} {B : Type w} [CommRing R] [CommRing B]
  [Algebra V R] [Algebra V B] [Algebra R B] [IsScalarTower V R B]
  (R' : Type w₁) [CommRing R'] [Algebra V R'] [Algebra R R'] [IsScalarTower V R R']
/-- **Base change of almost unramifiedness** along `R → R'`. -/
theorem IsAlmostUnramified.baseChange (hB : S.IsAlmostUnramified R B) :
    S.IsAlmostUnramified R' (R' ⊗[R] B) := by
  let cancel := Algebra.TensorProduct.cancelBaseChange R R' R' (R' ⊗[R] B) B
  let φ : B ⊗[R] B →+* (R' ⊗[R] B) ⊗[R'] (R' ⊗[R] B) :=
    cancel.symm.toAlgHom.toRingHom.comp
      ((Algebra.TensorProduct.assoc R R R R' B B).symm.toAlgHom.toRingHom.comp
        Algebra.TensorProduct.includeRight.toRingHom)
  have hlmul : (Algebra.TensorProduct.lmul' R' (S := R' ⊗[R] B)).toRingHom.comp φ =
      Algebra.TensorProduct.includeRight.toRingHom.comp
        (Algebra.TensorProduct.lmul' R (S := B)).toRingHom := by
    apply Algebra.TensorProduct.ringHom_ext <;> ext b <;> simp [φ, cancel]
  rw [isAlmostUnramified_iff]; intro ε hε
  obtain ⟨e, he⟩ := (isAlmostUnramified_iff S R B).mp hB ε hε
  refine ⟨φ e, (isAlmostSeparabilityElem_iff R' ε (φ e)).mpr ⟨?_, fun z ↦ ?_⟩⟩
  · have h1 : Algebra.TensorProduct.lmul' R' (φ e) =
        (1 : R') ⊗ₜ[R] Algebra.TensorProduct.lmul' R e := RingHom.congr_fun hlmul e
    rw [h1, he.lmul'_eq, ← algebraMap_smul R, ← TensorProduct.smul_tmul, algebraMap_smul,
      ← TensorProduct.smul_tmul', ← Algebra.TensorProduct.one_def]
  · induction z using TensorProduct.inductionOn with
    | tmul r' b =>
      have hb : (1 : R' ⊗[R] B) ⊗ₜ[R'] (r' ⊗ₜ[R] b) =
          ((r' ⊗ₜ[R] (1 : B)) ⊗ₜ[R'] (1 : R' ⊗[R] B)) *
            ((1 : R' ⊗[R] B) ⊗ₜ[R'] ((1 : R') ⊗ₜ[R] b)) := by
        rw [show r' ⊗ₜ[R] b = r' • ((1 : R') ⊗ₜ[R] b) by simp [TensorProduct.smul_tmul'],
          ← TensorProduct.smul_tmul]
        simp [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']
      rw [show (r' ⊗ₜ[R] b) ⊗ₜ[R'] (1 : R' ⊗[R] B) =
          ((r' ⊗ₜ[R] (1 : B)) ⊗ₜ[R'] (1 : R' ⊗[R] B)) *
            (((1 : R') ⊗ₜ[R] b) ⊗ₜ[R'] (1 : R' ⊗[R] B)) by simp, hb, mul_assoc, mul_assoc]
      congr 1; change φ (b ⊗ₜ[R] 1) * φ e = φ (1 ⊗ₜ[R] b) * φ e
      rw [← map_mul, ← map_mul, he.tmul_one_mul b]
    | add _ _ hx hy => rw [TensorProduct.add_tmul, add_mul, TensorProduct.tmul_add, add_mul, hx, hy]

/-- **Base change of almost étaleness** along `R → R'`. -/
theorem IsAlmostEtale.baseChange (hB : S.IsAlmostEtale R B) : S.IsAlmostEtale R' (R' ⊗[R] B) :=
  (isAlmostEtale_iff S R' (R' ⊗[R] B)).mpr
    ⟨by simpa only [TauCeti.Almost.BasicSetup.baseChange_baseChange] using
        hB.isAlmostFlat.baseChange R',
      IsAlmostUnramified.baseChange R' hB.isAlmostUnramified⟩

/-- **Base change of almost finite étaleness** along `R → R'`. -/
theorem IsAlmostFiniteEtale.baseChange (hB : S.IsAlmostFiniteEtale R B) :
    S.IsAlmostFiniteEtale R' (R' ⊗[R] B) :=
  (isAlmostFiniteEtale_iff S R' (R' ⊗[R] B)).mpr
    ⟨IsAlmostEtale.baseChange R' hB.isAlmostEtale,
      by simpa only [TauCeti.Almost.BasicSetup.baseChange_baseChange] using
        hB.isAlmostFiniteProjective.baseChange R'⟩
end BaseChange

section Prod
private theorem map_isAlmostSeparabilityElem_parts {V R A C : Type*}
    [CommSemiring V] [CommSemiring R] [CommSemiring A] [CommSemiring C]
    [Algebra V A] [Algebra R A] [Algebra R C]
    (ι : A →ₗ[R] C) (π : C →ₐ[R] A) (hmul : ∀ x y : A, ι x * ι y = ι (x * y))
    (hsmul : ∀ s : C, ∀ x : A, s * ι x = ι (π s * x)) {ε : V} {e : A ⊗[R] A}
    (he : IsAlmostSeparabilityElem R ε e) :
    Algebra.TensorProduct.lmul' R (TensorProduct.map ι ι e) = ι (ε • 1) ∧
      ∀ s : C, (s ⊗ₜ[R] (1 : C)) * TensorProduct.map ι ι e =
        ((1 : C) ⊗ₜ[R] s) * TensorProduct.map ι ι e := by
  have hlmul (z : A ⊗[R] A) : Algebra.TensorProduct.lmul' R (TensorProduct.map ι ι z) =
      ι (Algebra.TensorProduct.lmul' R z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [hmul]
    | add _ _ hx hy => simp [hx, hy]
  have htmul (c₁ c₂ : C) (z : A ⊗[R] A) :
      (c₁ ⊗ₜ[R] c₂) * TensorProduct.map ι ι z =
        TensorProduct.map ι ι ((π c₁ ⊗ₜ[R] π c₂) * z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul, hsmul]
    | add _ _ hx hy => simp [mul_add, hx, hy]
  exact ⟨by rw [hlmul, he.lmul'_eq],
    fun s ↦ by rw [htmul, htmul, map_one, he.tmul_one_mul (π s)]⟩

/-- Placing `ε`-separability elements on the diagonal components yields an `ε`-separability
element of `B₁ × B₂`. -/
theorem IsAlmostSeparabilityElem.prod {V R B₁ B₂ : Type*}
    [CommSemiring V] [CommSemiring R] [CommSemiring B₁] [CommSemiring B₂]
    [Algebra V B₁] [Algebra R B₁] [Algebra V B₂] [Algebra R B₂]
    {ε : V} {e₁ : B₁ ⊗[R] B₁} {e₂ : B₂ ⊗[R] B₂}
    (he₁ : IsAlmostSeparabilityElem R ε e₁) (he₂ : IsAlmostSeparabilityElem R ε e₂) :
    IsAlmostSeparabilityElem R ε
      (TensorProduct.map (LinearMap.inl R B₁ B₂) (LinearMap.inl R B₁ B₂) e₁ +
        TensorProduct.map (LinearMap.inr R B₁ B₂) (LinearMap.inr R B₁ B₂) e₂) := by
  have h₁ := map_isAlmostSeparabilityElem_parts (LinearMap.inl R B₁ B₂)
    (AlgHom.fst R B₁ B₂) (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp) he₁
  have h₂ := map_isAlmostSeparabilityElem_parts (LinearMap.inr R B₁ B₂)
    (AlgHom.snd R B₁ B₂) (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp) he₂
  exact (isAlmostSeparabilityElem_iff R ε _).mpr
    ⟨by rw [map_add, h₁.1, h₂.1]; ext <;> simp,
      fun s ↦ by rw [mul_add, mul_add, h₁.2 s, h₂.2 s]⟩

section UnramifiedProd
variable {V : Type u} [CommRing V] {S : BasicSetup V}
  {R : Type v} {B₁ : Type w₁} {B₂ : Type w₂} [CommRing R] [CommRing B₁] [CommRing B₂]
  [Algebra V B₁] [Algebra R B₁] [Algebra V B₂] [Algebra R B₂]
/-- **Binary product of almost unramified algebras** over `R` relative to `S`. -/
theorem IsAlmostUnramified.prod
    (h₁ : S.IsAlmostUnramified R B₁) (h₂ : S.IsAlmostUnramified R B₂) :
    S.IsAlmostUnramified R (B₁ × B₂) := by
  rw [isAlmostUnramified_iff]; intro ε hε
  obtain ⟨e₁, he₁⟩ := (isAlmostUnramified_iff S R B₁).mp h₁ ε hε
  obtain ⟨e₂, he₂⟩ := (isAlmostUnramified_iff S R B₂).mp h₂ ε hε
  exact ⟨_, IsAlmostSeparabilityElem.prod he₁ he₂⟩
end UnramifiedProd

section EtaleProd
variable {V : Type u} [CommRing V] {S : BasicSetup V}
  {R : Type v} {B₁ : Type w₁} {B₂ : Type w₂} [CommRing R] [CommRing B₁] [CommRing B₂]
  [Algebra V R] [Algebra V B₁] [Algebra R B₁]
  [Algebra V B₂] [Algebra R B₂]
/-- **Binary product of almost étale algebras** over `R` relative to `S`. -/
theorem IsAlmostEtale.prod (h₁ : S.IsAlmostEtale R B₁) (h₂ : S.IsAlmostEtale R B₂) :
    S.IsAlmostEtale R (B₁ × B₂) :=
  (isAlmostEtale_iff S R (B₁ × B₂)).mpr
    ⟨h₁.isAlmostFlat.prod h₂.isAlmostFlat,
      IsAlmostUnramified.prod h₁.isAlmostUnramified h₂.isAlmostUnramified⟩

/-- **Binary product of almost finite étale algebras** over `R` relative to `S`. -/
theorem IsAlmostFiniteEtale.prod
    (h₁ : S.IsAlmostFiniteEtale R B₁) (h₂ : S.IsAlmostFiniteEtale R B₂) :
    S.IsAlmostFiniteEtale R (B₁ × B₂) :=
  (isAlmostFiniteEtale_iff S R (B₁ × B₂)).mpr
    ⟨IsAlmostEtale.prod h₁.isAlmostEtale h₂.isAlmostEtale,
      h₁.isAlmostFiniteProjective.prod h₂.isAlmostFiniteProjective⟩
end EtaleProd
end Prod

section TowerAndTensorProduct
section UnramifiedTower
variable {V : Type u} [CommRing V] {S : BasicSetup V}
  {R : Type v} {B : Type w₁} {C : Type w₂} [CommRing R] [CommRing B] [CommRing C]
  [Algebra V B] [Algebra V C] [Algebra R B] [Algebra R C]
  [Algebra B C] [IsScalarTower V B C] [IsScalarTower R B C]
/-- **Scalar-tower composition of almost unramified algebras (`S`-form)** along `R → B → C`. -/
theorem IsAlmostUnramified.trans' (hRB : S.IsAlmostUnramified R B)
    (hBC : S.IsAlmostUnramified B C) : S.IsAlmostUnramified R C := by
  let ι : B →ₐ[R] C := IsScalarTower.toAlgHom R B C
  rw [isAlmostUnramified_iff]; intro ε hε
  refine S.mul_induction_on hε (fun a ha b hb ↦ ?_)
    fun _ _ ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ ⟨e₁ + e₂, he₁.add he₂⟩
  obtain ⟨e_a, he_a⟩ := (isAlmostUnramified_iff S R B).mp hRB a ha
  obtain ⟨f_b, hf_b⟩ := (isAlmostUnramified_iff S B C).mp hBC b hb
  let e_a' : C ⊗[R] C := Algebra.TensorProduct.map ι ι e_a
  have he_a'_comm (s : B) :
      (algebraMap B C s ⊗ₜ[R] (1 : C)) * e_a' =
        ((1 : C) ⊗ₜ[R] algebraMap B C s) * e_a' := by
    simpa [e_a', ι] using congrArg (Algebra.TensorProduct.map ι ι) (he_a.tmul_one_mul s)
  let φ : C →+ C →+ C ⊗[R] C :=
    { toFun x := { toFun y := (x ⊗ₜ[R] y) * e_a', map_zero' := by simp,
                   map_add' _ _ := by rw [TensorProduct.tmul_add, add_mul] }
      map_zero' := by ext; simp
      map_add' _ _ := by ext; simp [TensorProduct.add_tmul, add_mul] }
  let Ψ : C ⊗[B] C →+ C ⊗[R] C := TensorProduct.liftAddHom φ fun s x y ↦ by
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Algebra.smul_def]
    calc ((algebraMap B C s * x) ⊗ₜ[R] y) * e_a'
        = (x ⊗ₜ[R] y) * ((algebraMap B C s ⊗ₜ[R] 1) * e_a') := by
            rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm x]
      _ = (x ⊗ₜ[R] (algebraMap B C s * y)) * e_a' := by
            rw [he_a'_comm, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
              mul_comm y]
  have hΨ (x y : C) : Ψ (x ⊗ₜ[B] y) = (x ⊗ₜ[R] y) * e_a' :=
    TensorProduct.liftAddHom_tmul _ _ x y
  have hmul (u v : C) (z : C ⊗[B] C) : (u ⊗ₜ[R] v) * Ψ z = Ψ ((u ⊗ₜ[B] v) * z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      rw [hΨ, Algebra.TensorProduct.tmul_mul_tmul, hΨ, ← mul_assoc,
        Algebra.TensorProduct.tmul_mul_tmul]
    | add _ _ h₁ h₂ => rw [map_add, mul_add, mul_add, map_add, h₁, h₂]
  have hlmul (z : C ⊗[B] C) : Algebra.TensorProduct.lmul' R (Ψ z) =
      Algebra.TensorProduct.lmul' B z * (a • (1 : C)) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      have hιa : ι (a • (1 : B)) = a • (1 : C) := by
        change algebraMap B C (a • (1 : B)) = a • (1 : C)
        rw [Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply V B C,
          Algebra.smul_def, mul_one]
      rw [hΨ, map_mul, Algebra.TensorProduct.lmul'_map_self, he_a.lmul'_eq, hιa,
        Algebra.TensorProduct.lmul'_apply_tmul,
        Algebra.TensorProduct.lmul'_apply_tmul]
    | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, add_mul, h₁, h₂]
  exact ⟨Ψ f_b, (isAlmostSeparabilityElem_iff R (a * b) (Ψ f_b)).mpr
    ⟨by rw [hlmul, hf_b.lmul'_eq, smul_mul_smul_comm, mul_one, mul_comm b a, mul_smul],
      fun c ↦ by rw [hmul, hf_b.tmul_one_mul c, ← hmul]⟩⟩

/-- **Scalar-tower composition of almost unramified algebras (`S.baseChange B`-form)**. -/
theorem IsAlmostUnramified.trans (hRB : S.IsAlmostUnramified R B)
    (hBC : (S.baseChange B).IsAlmostUnramified B C) : S.IsAlmostUnramified R C :=
  IsAlmostUnramified.trans' hRB ((S.isAlmostUnramified_baseChange_iff B C).mp hBC)
end UnramifiedTower

section EtaleTower
variable {V : Type u} [CommRing V] {S : BasicSetup V}
  {R : Type v} {B : Type w₁} {C : Type w₂} [CommRing R] [CommRing B] [CommRing C]
  [Algebra V R] [Algebra V B] [Algebra V C]
  [Algebra R B] [Algebra R C] [Algebra B C]
  [IsScalarTower V R B] [IsScalarTower V B C] [IsScalarTower R B C]
/-- **Scalar-tower composition of almost étale algebras (`S.baseChange B`-form)**. -/
theorem IsAlmostEtale.trans (hRB : S.IsAlmostEtale R B) (hBC : (S.baseChange B).IsAlmostEtale B C) :
    S.IsAlmostEtale R C :=
  (isAlmostEtale_iff S R C).mpr
    ⟨hRB.isAlmostFlat.trans
        (by simpa only [TauCeti.Almost.BasicSetup.baseChange_baseChange] using hBC.isAlmostFlat),
      IsAlmostUnramified.trans hRB.isAlmostUnramified hBC.isAlmostUnramified⟩

/-- **Scalar-tower composition of almost étale algebras (`S`-form)**. -/
theorem IsAlmostEtale.trans' (hRB : S.IsAlmostEtale R B) (hBC : S.IsAlmostEtale B C) :
    S.IsAlmostEtale R C :=
  IsAlmostEtale.trans hRB ((S.isAlmostEtale_baseChange_iff B C).mpr hBC)

/-- **Scalar-tower composition of almost finite étale algebras (`S.baseChange B`-form)**. -/
theorem IsAlmostFiniteEtale.trans (hRB : S.IsAlmostFiniteEtale R B)
    (hBC : (S.baseChange B).IsAlmostFiniteEtale B C) : S.IsAlmostFiniteEtale R C :=
  (isAlmostFiniteEtale_iff S R C).mpr ⟨IsAlmostEtale.trans hRB.isAlmostEtale hBC.isAlmostEtale,
    hRB.isAlmostFiniteProjective.trans
      (by simpa only [TauCeti.Almost.BasicSetup.baseChange_baseChange] using
        hBC.isAlmostFiniteProjective)⟩

/-- **Scalar-tower composition of almost finite étale algebras (`S`-form)**. -/
theorem IsAlmostFiniteEtale.trans' (hRB : S.IsAlmostFiniteEtale R B)
    (hBC : S.IsAlmostFiniteEtale B C) : S.IsAlmostFiniteEtale R C :=
  IsAlmostFiniteEtale.trans hRB ((S.isAlmostFiniteEtale_baseChange_iff B C).mpr hBC)
end EtaleTower

section TensorProduct
variable {V : Type u} [CommRing V] {S : BasicSetup V}
  {R : Type v} {B₁ : Type w₁} {B₂ : Type w₂} [CommRing R] [CommRing B₁] [CommRing B₂]
  [Algebra V R] [Algebra V B₁] [Algebra R B₁] [IsScalarTower V R B₁]
  [Algebra V B₂] [Algebra R B₂] [IsScalarTower V R B₂]
/-- **Tensor product of almost unramified algebras** over `R` relative to `S`. -/
theorem IsAlmostUnramified.tensorProduct
    (h₁ : S.IsAlmostUnramified R B₁) (h₂ : S.IsAlmostUnramified R B₂) :
    S.IsAlmostUnramified R (B₁ ⊗[R] B₂) :=
  IsAlmostUnramified.trans' h₁ (IsAlmostUnramified.baseChange B₁ h₂)

/-- **Tensor product of almost étale algebras** over `R` relative to `S`. -/
theorem IsAlmostEtale.tensorProduct
    (h₁ : S.IsAlmostEtale R B₁) (h₂ : S.IsAlmostEtale R B₂) :
    S.IsAlmostEtale R (B₁ ⊗[R] B₂) :=
  (isAlmostEtale_iff S R (B₁ ⊗[R] B₂)).mpr
    ⟨h₁.isAlmostFlat.tensorProduct h₂.isAlmostFlat,
      IsAlmostUnramified.tensorProduct h₁.isAlmostUnramified h₂.isAlmostUnramified⟩

/-- **Tensor product of almost finite étale algebras** over `R` relative to `S`. -/
theorem IsAlmostFiniteEtale.tensorProduct
    (h₁ : S.IsAlmostFiniteEtale R B₁) (h₂ : S.IsAlmostFiniteEtale R B₂) :
    S.IsAlmostFiniteEtale R (B₁ ⊗[R] B₂) :=
  (isAlmostFiniteEtale_iff S R (B₁ ⊗[R] B₂)).mpr
    ⟨IsAlmostEtale.tensorProduct h₁.isAlmostEtale h₂.isAlmostEtale,
      h₁.isAlmostFiniteProjective.tensorProduct h₂.isAlmostFiniteProjective⟩
end TensorProduct
end TowerAndTensorProduct
end Permanence

/-! ### 3. Invariance Under Almost Isomorphisms of Algebras -/

section AlmostIsoInvariance
private theorem isAlmostIso_comp {W : Type*} [CommRing W] {S' : BasicSetup W}
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module W M₁]
    [AddCommGroup M₂] [Module W M₂] [AddCommGroup M₃] [Module W M₃]
    {g : M₂ →ₗ[W] M₃} {f : M₁ →ₗ[W] M₂}
    (hg : S'.IsAlmostIso g) (hf : S'.IsAlmostIso f) :
    S'.IsAlmostIso (g ∘ₗ f) := by
  rw [isAlmostIso_iff_lTensor_bijective, LinearMap.lTensor_comp]
  exact hg.lTensor_bijective.comp hf.lTensor_bijective
variable {V : Type u} [CommRing V] {S : BasicSetup V}
  {R : Type v} {B : Type w₁} {B' : Type w₂} [CommRing R] [CommRing B] [CommRing B']
  [Algebra V R] [Algebra V B] [Algebra V B']
  [Algebra R B] [Algebra R B'] [IsScalarTower V R B] [IsScalarTower V R B']

private theorem isAlmostIso_algTensorMap {f : B →ₐ[R] B'}
    (hf : S.IsAlmostIso (f.toLinearMap.restrictScalars V)) :
    S.IsAlmostIso ((Algebra.TensorProduct.map f f).toLinearMap.restrictScalars V) := by
  have hfR := (isAlmostIso_baseChange_iff (S := S) (W := R) f.toLinearMap).mpr hf
  have hcomp : (Algebra.TensorProduct.map f f).toLinearMap =
      f.toLinearMap.lTensor B' ∘ₗ f.toLinearMap.rTensor B := TensorProduct.ext' fun _ _ ↦ rfl
  exact (isAlmostIso_baseChange_iff (S := S) (W := R)
    (Algebra.TensorProduct.map f f).toLinearMap).mp
    (hcomp ▸ isAlmostIso_comp (hfR.lTensor B') (hfR.rTensor B))

/-- **Almost-isomorphism invariance of almost unramifiedness** along `f : B →ₐ[R] B'`. -/
theorem IsAlmostIso.isAlmostUnramified_iff {f : B →ₐ[R] B'}
    (hf : S.IsAlmostIso (f.toLinearMap.restrictScalars V)) :
    S.IsAlmostUnramified R B ↔ S.IsAlmostUnramified R B' := by
  let F : B ⊗[R] B →ₐ[R] B' ⊗[R] B' := Algebra.TensorProduct.map f f
  obtain ⟨hker_f, hcok_f⟩ := isAlmostIso_iff.mp hf
  obtain ⟨hker_F, hcok_F⟩ := isAlmostIso_iff.mp (isAlmostIso_algTensorMap hf)
  have hf_smul (c : V) (x : B) : f (c • x) = c • f x :=
    (f.toLinearMap.restrictScalars V).map_smul c x
  have hF_smul (c : V) (z : B ⊗[R] B) : F (c • z) = c • F z :=
    (F.toLinearMap.restrictScalars V).map_smul c z
  have hF_tmul (x y : B) : F (x ⊗ₜ[R] y) = f x ⊗ₜ[R] f y := rfl
  rw [TauCeti.Almost.BasicSetup.isAlmostUnramified_iff,
    TauCeti.Almost.BasicSetup.isAlmostUnramified_iff]
  constructor
  · intro hB ε hε
    refine S.mul_induction_on hε (fun a ha b hb ↦ ?_)
      fun _ _ ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ ⟨e₁ + e₂, he₁.add he₂⟩
    obtain ⟨e_b, he_b⟩ := hB b hb
    refine ⟨a • F e_b,
      (isAlmostSeparabilityElem_iff_sub_mul_eq_zero R (a * b) (a • F e_b)).mpr
        ⟨by rw [← algebraMap_smul R a (F e_b), map_smul, algebraMap_smul,
          Algebra.TensorProduct.lmul'_map_self, he_b.lmul'_eq, hf_smul, map_one,
          mul_smul],
        fun y' ↦ ?_⟩⟩
    have hq := hcok_f.smul_eq_zero ha
      (Submodule.Quotient.mk (p := LinearMap.range (f.toLinearMap.restrictScalars V)) y')
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨y, hy : f y = a • y'⟩ := hq
    have hsub : (y' ⊗ₜ[R] (1 : B') - (1 : B') ⊗ₜ[R] y') * (a • F e_b) =
        F ((y ⊗ₜ[R] (1 : B) - (1 : B) ⊗ₜ[R] y) * e_b) := by
      rw [mul_smul_comm, ← smul_mul_assoc, smul_sub, TensorProduct.smul_tmul',
        ← algebraMap_smul R a ((1 : B') ⊗ₜ[R] y'), ← TensorProduct.tmul_smul,
        algebraMap_smul, ← hy, ← map_one f, map_mul, map_sub, hF_tmul, hF_tmul]
    rw [hsub, ((isAlmostSeparabilityElem_iff_sub_mul_eq_zero R b e_b).mp he_b).2 y, map_zero]
  · intro hB' ε hε
    refine S.mul_induction_on hε (fun u hu v hv ↦ ?_)
      fun _ _ ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ ⟨e₁ + e₂, he₁.add he₂⟩
    refine S.mul_induction_on hu (fun a₁ ha₁ a₂ ha₂ ↦ ?_)
      fun _ _ ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦
        ⟨e₁ + e₂, by simpa only [add_mul] using he₁.add he₂⟩
    refine S.mul_induction_on hv (fun a₃ ha₃ a₄ ha₄ ↦ ?_)
      fun _ _ ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦
        ⟨e₁ + e₂, by simpa only [mul_add] using he₁.add he₂⟩
    obtain ⟨e', he'⟩ := hB' a₁ ha₁
    have hq := hcok_F.smul_eq_zero ha₂
      (Submodule.Quotient.mk (p := LinearMap.range (F.toLinearMap.restrictScalars V)) e')
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨w, hw : F w = a₂ • e'⟩ := hq
    refine ⟨(a₄ * a₃) • w,
      (isAlmostSeparabilityElem_iff_sub_mul_eq_zero R
        ((a₁ * a₂) * (a₃ * a₄)) ((a₄ * a₃) • w)).mpr ⟨?_, fun b ↦ ?_⟩⟩
    · have hker_elem : Algebra.TensorProduct.lmul' R (a₃ • w) -
          (a₁ * a₂ * a₃) • (1 : B) ∈ LinearMap.ker (f.toLinearMap.restrictScalars V) := by
        change f (Algebra.TensorProduct.lmul' R (a₃ • w) -
          (a₁ * a₂ * a₃) • (1 : B)) = 0
        rw [map_sub, ← Algebra.TensorProduct.lmul'_map_self, hF_smul, hw,
          ← algebraMap_smul R a₃, ← algebraMap_smul R a₂, map_smul, map_smul,
          algebraMap_smul, algebraMap_smul, he'.lmul'_eq, hf_smul, map_one, smul_smul,
          smul_smul, show a₃ * a₂ * a₁ = a₁ * a₂ * a₃ by ring, sub_self]
      have ha₄_kill : a₄ • (Algebra.TensorProduct.lmul' R (a₃ • w) -
          (a₁ * a₂ * a₃) • (1 : B)) = 0 :=
        congrArg Subtype.val (hker_f.smul_eq_zero ha₄ ⟨_, hker_elem⟩)
      rw [smul_sub] at ha₄_kill
      rw [mul_smul, ← algebraMap_smul R a₄ (a₃ • w), map_smul, algebraMap_smul,
        sub_eq_zero.mp ha₄_kill, smul_smul,
        show a₄ * (a₁ * a₂ * a₃) = (a₁ * a₂) * (a₃ * a₄) by ring]
    · have hker_w : (b ⊗ₜ[R] (1 : B) - (1 : B) ⊗ₜ[R] b) * w ∈
          LinearMap.ker (F.toLinearMap.restrictScalars V) := by
        change F ((b ⊗ₜ[R] (1 : B) - (1 : B) ⊗ₜ[R] b) * w) = 0
        rw [map_mul, map_sub, hF_tmul, hF_tmul, map_one, hw, mul_smul_comm,
          ((isAlmostSeparabilityElem_iff_sub_mul_eq_zero R a₁ e').mp he').2 (f b), smul_zero]
      have ha₃_kill : a₃ • ((b ⊗ₜ[R] (1 : B) - (1 : B) ⊗ₜ[R] b) * w) = 0 :=
        congrArg Subtype.val (hker_F.smul_eq_zero ha₃ ⟨_, hker_w⟩)
      rw [mul_smul, mul_smul_comm, mul_smul_comm, ha₃_kill, smul_zero]

/-- **Almost-isomorphism invariance of almost étaleness** along `f : B →ₐ[R] B'`. -/
theorem IsAlmostIso.isAlmostEtale_iff {f : B →ₐ[R] B'}
    (hf : S.IsAlmostIso (f.toLinearMap.restrictScalars V)) :
    S.IsAlmostEtale R B ↔ S.IsAlmostEtale R B' := by
  have hfR := (isAlmostIso_baseChange_iff (S := S) (W := R) f.toLinearMap).mpr hf
  rw [TauCeti.Almost.BasicSetup.isAlmostEtale_iff, TauCeti.Almost.BasicSetup.isAlmostEtale_iff,
    hfR.isAlmostFlat_iff, IsAlmostIso.isAlmostUnramified_iff hf]

/-- **Almost-isomorphism invariance of almost finite étaleness** along `f : B →ₐ[R] B'`. -/
theorem IsAlmostIso.isAlmostFiniteEtale_iff {f : B →ₐ[R] B'}
    (hf : S.IsAlmostIso (f.toLinearMap.restrictScalars V)) :
    S.IsAlmostFiniteEtale R B ↔ S.IsAlmostFiniteEtale R B' := by
  have hfR := (isAlmostIso_baseChange_iff (S := S) (W := R) f.toLinearMap).mpr hf
  rw [TauCeti.Almost.BasicSetup.isAlmostFiniteEtale_iff,
    TauCeti.Almost.BasicSetup.isAlmostFiniteEtale_iff,
    IsAlmostIso.isAlmostEtale_iff hf, hfR.isAlmostFiniteProjective_iff]

/-- Base-changed `R`-linear form of `IsAlmostIso.isAlmostUnramified_iff`. -/
theorem IsAlmostIso.isAlmostUnramified_iff_of_baseChange {f : B →ₐ[R] B'}
    (hf : (S.baseChange R).IsAlmostIso f.toLinearMap) :
    S.IsAlmostUnramified R B ↔ S.IsAlmostUnramified R B' :=
  IsAlmostIso.isAlmostUnramified_iff
    ((isAlmostIso_baseChange_iff (S := S) (W := R) f.toLinearMap).mp hf)

/-- Base-changed `R`-linear form of `IsAlmostIso.isAlmostEtale_iff`. -/
theorem IsAlmostIso.isAlmostEtale_iff_of_baseChange {f : B →ₐ[R] B'}
    (hf : (S.baseChange R).IsAlmostIso f.toLinearMap) :
    S.IsAlmostEtale R B ↔ S.IsAlmostEtale R B' :=
  IsAlmostIso.isAlmostEtale_iff
    ((isAlmostIso_baseChange_iff (S := S) (W := R) f.toLinearMap).mp hf)

/-- Base-changed `R`-linear form of `IsAlmostIso.isAlmostFiniteEtale_iff`. -/
theorem IsAlmostIso.isAlmostFiniteEtale_iff_of_baseChange {f : B →ₐ[R] B'}
    (hf : (S.baseChange R).IsAlmostIso f.toLinearMap) :
    S.IsAlmostFiniteEtale R B ↔ S.IsAlmostFiniteEtale R B' :=
  IsAlmostIso.isAlmostFiniteEtale_iff
    ((isAlmostIso_baseChange_iff (S := S) (W := R) f.toLinearMap).mp hf)
end AlmostIsoInvariance

/-! ### 4. Classicalization Away from `ε ∈ S.ideal` -/

section LocalizationAway
variable {V : Type u} [CommRing V] {S : BasicSetup V}
  {R : Type v} {B : Type w} [CommRing R] [CommRing B]
  [Algebra V R] [Algebra V B] [Algebra R B] [IsScalarTower V R B]

private noncomputable def localizationAwayAlgEquiv (ε : V)
    (R_ε : Type w₁) [CommRing R_ε] [Algebra R R_ε]
    [IsLocalization.Away (algebraMap V R ε) R_ε]
    (B_ε : Type w₂) [CommRing B_ε] [Algebra R B_ε] [Algebra B B_ε]
    [Algebra R_ε B_ε] [IsScalarTower R B B_ε] [IsScalarTower R R_ε B_ε]
    [IsLocalization.Away (algebraMap V B ε) B_ε] : R_ε ⊗[R] B ≃ₐ[R_ε] B_ε := by
  have hsub : Algebra.algebraMapSubmonoid B (Submonoid.powers (algebraMap V R ε)) =
      Submonoid.powers (algebraMap V B ε) := by
    rw [Algebra.algebraMapSubmonoid_powers, ← IsScalarTower.algebraMap_apply]
  have : IsLocalization
      (Algebra.algebraMapSubmonoid B (Submonoid.powers (algebraMap V R ε))) B_ε := by
    rw [hsub]; infer_instance
  have hp : Algebra.IsPushout R B R_ε B_ε :=
    Algebra.isPushout_of_isLocalization (Submonoid.powers (algebraMap V R ε)) R_ε B B_ε
  have : Algebra.IsPushout R R_ε B B_ε := hp.symm
  exact Algebra.IsPushout.equiv R R_ε B B_ε

private theorem baseChange_away_eq_classical_of_tower {ε : V} (hε : ε ∈ S.ideal)
    (R_ε : Type w₁) [CommRing R_ε] [Algebra V R_ε] [Algebra R R_ε]
    [IsScalarTower V R R_ε] [IsLocalization.Away (algebraMap V R ε) R_ε] :
    S.baseChange R_ε = classical R_ε := by
  rw [← baseChange_baseChange S R R_ε]
  exact (S.baseChange R).baseChange_away_eq_classical R_ε
    (S.baseChange_ideal R ▸ Ideal.mem_map_of_mem (algebraMap V R) hε)
variable {ε : V} (hε : ε ∈ S.ideal) (R_ε : Type w₁) [CommRing R_ε] [Algebra R R_ε]
  [IsLocalization.Away (algebraMap V R ε) R_ε] (B_ε : Type w₂) [CommRing B_ε]
  [Algebra R B_ε] [Algebra B B_ε] [Algebra R_ε B_ε]
  [IsScalarTower R B B_ε] [IsScalarTower R R_ε B_ε]
  [IsLocalization.Away (algebraMap V B ε) B_ε]
include hε
/-- **Classicalization of almost unramified algebras away from `ε ∈ S.ideal`**. -/
theorem IsAlmostUnramified.isSeparableAlgebra_of_isLocalization_away
    (hB : S.IsAlmostUnramified R B) : Algebra.IsSeparableAlgebra R_ε B_ε := by
  let _ : Algebra V R_ε := RingHom.toAlgebra ((algebraMap R R_ε).comp (algebraMap V R))
  have : IsScalarTower V R R_ε := IsScalarTower.of_algebraMap_eq' rfl
  have hunr : (classical R_ε).IsAlmostUnramified R_ε (R_ε ⊗[R] B) := by
    rw [← baseChange_away_eq_classical_of_tower (R := R) hε R_ε,
      isAlmostUnramified_baseChange_iff]
    exact IsAlmostUnramified.baseChange R_ε hB
  have := (isAlmostUnramified_classical_iff R_ε R_ε (R_ε ⊗[R] B)).mp hunr
  exact Algebra.IsSeparableAlgebra.of_equiv
    (localizationAwayAlgEquiv (R := R) (B := B) ε R_ε B_ε)

/-- **Classicalization to formal unramifiedness away from `ε ∈ S.ideal`**. -/
theorem IsAlmostUnramified.formallyUnramified_of_isLocalization_away
    (hB : S.IsAlmostUnramified R B) : Algebra.FormallyUnramified R_ε B_ε := by
  have := IsAlmostUnramified.isSeparableAlgebra_of_isLocalization_away hε R_ε B_ε hB; infer_instance

/-- **Classicalization of almost finite étale algebras away from `ε ∈ S.ideal`**. -/
theorem IsAlmostFiniteEtale.finite_and_projective_and_etale_of_isLocalization_away
    (hB : S.IsAlmostFiniteEtale R B) :
    Module.Finite R_ε B_ε ∧ Module.Projective R_ε B_ε ∧
      Algebra.Etale R_ε B_ε := by
  let _ : Algebra V R_ε := RingHom.toAlgebra ((algebraMap R R_ε).comp (algebraMap V R))
  have : IsScalarTower V R R_ε := IsScalarTower.of_algebraMap_eq' rfl
  have hfe : (classical R_ε).IsAlmostFiniteEtale R_ε (R_ε ⊗[R] B) := by
    rw [← baseChange_away_eq_classical_of_tower (R := R) hε R_ε,
      isAlmostFiniteEtale_baseChange_iff]
    exact IsAlmostFiniteEtale.baseChange R_ε hB
  obtain ⟨_, _, _⟩ :=
    (isAlmostFiniteEtale_classical_iff_projective R_ε R_ε (R_ε ⊗[R] B)).mp hfe
  let e := localizationAwayAlgEquiv (R := R) (B := B) ε R_ε B_ε
  exact ⟨Module.Finite.equiv e.toLinearEquiv,
    Module.Projective.of_equiv e.toLinearEquiv, Algebra.Etale.of_equiv e⟩

/-- Module-finiteness projection on localizing an almost finite étale algebra away from `ε`. -/
theorem IsAlmostFiniteEtale.finite_of_isLocalization_away (hB : S.IsAlmostFiniteEtale R B) :
    Module.Finite R_ε B_ε :=
  (IsAlmostFiniteEtale.finite_and_projective_and_etale_of_isLocalization_away hε R_ε B_ε hB).1

/-- Module-projectivity projection on localizing an almost finite étale algebra away from `ε`. -/
theorem IsAlmostFiniteEtale.projective_of_isLocalization_away (hB : S.IsAlmostFiniteEtale R B) :
    Module.Projective R_ε B_ε :=
  (IsAlmostFiniteEtale.finite_and_projective_and_etale_of_isLocalization_away hε R_ε B_ε hB).2.1

/-- Étaleness projection on localizing an almost finite étale algebra away from `ε`. -/
theorem IsAlmostFiniteEtale.etale_of_isLocalization_away (hB : S.IsAlmostFiniteEtale R B) :
    Algebra.Etale R_ε B_ε :=
  (IsAlmostFiniteEtale.finite_and_projective_and_etale_of_isLocalization_away hε R_ε B_ε hB).2.2
end LocalizationAway

/-! ### 5. Fibered Diagonal Separation Witness vs. Dual Numbers -/

section FiberedDiagonal
section GeneralSetup
variable {V : Type u} [CommRing V] (S : BasicSetup V)
/-- The *fibered diagonal* `V`-subalgebra `Δ_m(V) = {(x, y) ∈ V × V | x - y ∈ m}` of
`V × V`. -/
@[expose]
def fiberedDiagonal : Subalgebra V (V × V) where
  carrier := {p : V × V | p.1 - p.2 ∈ S.ideal}
  mul_mem' {p q} hp hq := by
    change p.1 * q.1 - p.2 * q.2 ∈ S.ideal
    rw [show p.1 * q.1 - p.2 * q.2 = p.1 * (q.1 - q.2) + q.2 * (p.1 - p.2) by ring]
    exact S.ideal.add_mem (S.ideal.mul_mem_left p.1 hq) (S.ideal.mul_mem_left q.2 hp)
  one_mem' := by change (1 : V) - 1 ∈ S.ideal; rw [sub_self]; exact S.ideal.zero_mem
  add_mem' {p q} hp hq := by
    change (p.1 + q.1) - (p.2 + q.2) ∈ S.ideal
    rw [show (p.1 + q.1) - (p.2 + q.2) = (p.1 - p.2) + (q.1 - q.2) by ring]
    exact S.ideal.add_mem hp hq
  zero_mem' := by change (0 : V) - 0 ∈ S.ideal; rw [sub_self]; exact S.ideal.zero_mem
  algebraMap_mem' v := by change v - v ∈ S.ideal; rw [sub_self]; exact S.ideal.zero_mem

/-- Underlying carrier set of the fibered diagonal subalgebra `fiberedDiagonal S`. -/
theorem fiberedDiagonal_def :
    (fiberedDiagonal S : Set (V × V)) = {p : V × V | p.1 - p.2 ∈ S.ideal} := rfl

/-- Membership characterization for the fibered diagonal subalgebra `fiberedDiagonal S`. -/
@[simp, grind =]
theorem mem_fiberedDiagonal_iff {p : V × V} :
    p ∈ fiberedDiagonal S ↔ p.1 - p.2 ∈ S.ideal := Iff.rfl

/-- Over any nontrivial commutative ring `V`, `fiberedDiagonal S` is nontrivial. -/
instance instNontrivialFiberedDiagonal [Nontrivial V] : Nontrivial (fiberedDiagonal S) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg (fun x : fiberedDiagonal S ↦ x.1.1) h)⟩⟩

private def fiberedDiagonalLinearEquiv : fiberedDiagonal S ≃ₗ[V] S.ideal × V where
  toFun p := (⟨p.1.1 - p.1.2, p.2⟩, p.1.2)
  invFun q :=
    ⟨(q.1.1 + q.2, q.2), by rw [mem_fiberedDiagonal_iff, add_sub_cancel_right]; exact q.1.2⟩
  left_inv p := Subtype.ext (Prod.ext (sub_add_cancel p.1.1 p.1.2) rfl)
  right_inv q := Prod.ext (Subtype.ext (add_sub_cancel_right q.1.1 q.2)) rfl
  map_add' p₁ p₂ := Prod.ext (Subtype.ext (by
    change (p₁.1.1 + p₂.1.1) - (p₁.1.2 + p₂.1.2) =
      (p₁.1.1 - p₁.1.2) + (p₂.1.1 - p₂.1.2); ring)) rfl
  map_smul' r p := Prod.ext (Subtype.ext (by
    change r * p.1.1 - r * p.1.2 = r * (p.1.1 - p.1.2); ring)) rfl

/-- The inclusion `(fiberedDiagonal S).val : Δ_m(V) →ₐ[V] V × V` is an almost isomorphism over
`S`. -/
theorem isAlmostIso_fiberedDiagonal_val :
    S.IsAlmostIso (fiberedDiagonal S).val.toLinearMap := by
  have : Subsingleton (LinearMap.ker (fiberedDiagonal S).val.toLinearMap) :=
    Submodule.subsingleton_iff_eq_bot.mpr (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine isAlmostIso_iff.mpr
    ⟨S.isAlmostZero_of_subsingleton, isAlmostZero_iff.mpr fun ε hε q ↦ ?_⟩
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact ⟨⟨ε • p, by
    change ε * p.1 - ε * p.2 ∈ S.ideal
    rw [← mul_sub]; exact S.ideal.mul_mem_right _ hε⟩, rfl⟩

/-- For every basic setup `S = (V, m)`, `fiberedDiagonal S` is almost finite étale over `V`. -/
theorem isAlmostFiniteEtale_fiberedDiagonal : S.IsAlmostFiniteEtale V (fiberedDiagonal S) :=
  (IsAlmostIso.isAlmostFiniteEtale_iff (R := V) (f := (fiberedDiagonal S).val)
    (isAlmostIso_fiberedDiagonal_val S)).mpr
    (IsAlmostFiniteEtale.prod (IsAlmostFiniteEtale.self S V) (IsAlmostFiniteEtale.self S V))

/-- For every basic setup `S = (V, m)`, `fiberedDiagonal S` is almost étale over `V`. -/
theorem isAlmostEtale_fiberedDiagonal : S.IsAlmostEtale V (fiberedDiagonal S) :=
  (isAlmostFiniteEtale_fiberedDiagonal S).isAlmostEtale

/-- For every basic setup `S = (V, m)`, `fiberedDiagonal S` is almost unramified over `V`. -/
theorem isAlmostUnramified_fiberedDiagonal : S.IsAlmostUnramified V (fiberedDiagonal S) :=
  (isAlmostFiniteEtale_fiberedDiagonal S).isAlmostUnramified

private theorem exists_idempotent_of_isSeparableAlgebra_fiberedDiagonal
    (hsep : Algebra.IsSeparableAlgebra V (fiberedDiagonal S)) :
    ∃ c : V, IsIdempotentElem c ∧ S.ideal = Ideal.span {c} := by
  let e := Algebra.separabilityIdempotent V (fiberedDiagonal S)
  obtain ⟨he₁, he₂⟩ := (Algebra.isSeparabilityIdempotent_iff V e).mp
    (Algebra.isSeparabilityIdempotent_separabilityIdempotent V (fiberedDiagonal S))
  let π₁ : fiberedDiagonal S →ₐ[V] V := (AlgHom.fst V V V).comp (fiberedDiagonal S).val
  let π₂ : fiberedDiagonal S →ₐ[V] V := (AlgHom.snd V V V).comp (fiberedDiagonal S).val
  let Φ := Algebra.TensorProduct.productMap π₁ π₂
  let Ψ := π₁.comp (Algebra.TensorProduct.lmul' V)
  have hdiff (z : fiberedDiagonal S ⊗[V] fiberedDiagonal S) : Ψ z - Φ z ∈ S.ideal := by
    induction z using TensorProduct.inductionOn with
    | tmul d₁ d₂ =>
      change d₁.1.1 * d₂.1.1 - d₁.1.1 * d₂.1.2 ∈ S.ideal
      rw [← mul_sub]; exact S.ideal.mul_mem_left d₁.1.1 d₂.2
    | add u w hu hw => rw [map_add, map_add, add_sub_add_comm]; exact S.ideal.add_mem hu hw
  have hΨe : Ψ e = 1 := by
    change π₁ (Algebra.TensorProduct.lmul' V e) = 1; rw [he₁, map_one]
  let c : V := 1 - Φ e
  have hc_mem : c ∈ S.ideal := by rw [show c = Ψ e - Φ e by rw [hΨe]]; exact hdiff e
  have hkill (ε : V) (hε : ε ∈ S.ideal) : ε * c = ε := by
    let d : fiberedDiagonal S := ⟨(ε, 0), by simpa using hε⟩
    have hd := congrArg Φ (he₂ d)
    rw [map_mul, map_mul, show Φ (d ⊗ₜ[V] (1 : fiberedDiagonal S)) = ε * 1 from rfl, mul_one,
      show Φ ((1 : fiberedDiagonal S) ⊗ₜ[V] d) = 1 * 0 from rfl, mul_zero, zero_mul] at hd
    calc ε * c = ε - ε * Φ e := by dsimp only [c]; ring
      _ = ε := by rw [hd, sub_zero]
  refine ⟨c, hkill c hc_mem,
    le_antisymm (fun ε hε ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).mpr hc_mem)⟩
  rw [← hkill ε hε, mul_comm]; exact Ideal.mem_span_singleton.mpr ⟨ε, rfl⟩

private theorem projective_and_isSeparableAlgebra_fiberedDiagonal_of_idempotent {c : V}
    (hc : IsIdempotentElem c) (hI : S.ideal = Ideal.span {c}) :
    Module.Projective V (fiberedDiagonal S) ∧
      Algebra.IsSeparableAlgebra V (fiberedDiagonal S) := by
  have hc_mem : c ∈ S.ideal := hI ▸ Ideal.mem_span_singleton_self c
  have : Module.Projective V S.ideal := by
    let r : V →ₗ[V] S.ideal := (LinearMap.mulLeft V c).codRestrict S.ideal fun v ↦
      S.ideal.mul_mem_right v hc_mem
    refine Module.Projective.of_split S.ideal.subtype r ?_
    refine LinearMap.ext fun m ↦ Subtype.ext ?_
    obtain ⟨v, hv⟩ :=
      Ideal.mem_span_singleton.mp (show (m : V) ∈ Ideal.span {c} from hI ▸ m.2)
    change c * (m : V) = (m : V); rw [hv, ← mul_assoc, hc.eq]
  have hproj : Module.Projective V (fiberedDiagonal S) :=
    Module.Projective.of_equiv (fiberedDiagonalLinearEquiv S).symm
  let u₁ : fiberedDiagonal S := ⟨(c, 0), by simpa using hc_mem⟩
  let u₂ : fiberedDiagonal S := ⟨(0, c), by simpa using S.ideal.neg_mem hc_mem⟩
  let u₃ : fiberedDiagonal S := ⟨(1 - c, 1 - c), by simp⟩
  let e : fiberedDiagonal S ⊗[V] fiberedDiagonal S :=
    u₁ ⊗ₜ[V] u₁ + u₂ ⊗ₜ[V] u₂ + u₃ ⊗ₜ[V] u₃
  refine ⟨hproj,
    ⟨⟨e, (Algebra.isSeparabilityIdempotent_iff V e).mpr ⟨?_, fun d ↦ ?_⟩⟩⟩⟩
  · have h1c : (1 - c) * (1 - c) = 1 - c := hc.one_sub.eq
    rw [map_add, map_add, Algebra.TensorProduct.lmul'_apply_tmul,
      Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul]
    apply Subtype.ext; ext <;> dsimp [u₁, u₂, u₃] <;> rw [hc.eq, zero_mul, h1c] <;> ring
  · have hd_mem : d.1.1 - d.1.2 ∈ Ideal.span {c} := hI ▸ d.2
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hd_mem
    have hd_eq : d.1.1 * (1 - c) = d.1.2 * (1 - c) := sub_eq_zero.mp <| by
      rw [← sub_mul, hv]; calc (c * v) * (1 - c) = v * (c - c * c) := by ring
        _ = 0 := by rw [hc.eq, sub_self, mul_zero]
    have hu₁ : d * u₁ = d.1.1 • u₁ := Subtype.ext (Prod.ext rfl (by simp [u₁]))
    have hu₂ : d * u₂ = d.1.2 • u₂ := Subtype.ext (Prod.ext (by simp [u₂]) rfl)
    have hu₃ : d * u₃ = d.1.1 • u₃ := Subtype.ext (Prod.ext rfl (by
      change d.1.2 * (1 - c) = d.1.1 * (1 - c); exact hd_eq.symm))
    dsimp only [e]
    simp only [mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hu₁, hu₂, hu₃,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul]

/-- **Six-way characterization of classical finiteness and étaleness for
`fiberedDiagonal S`**. -/
theorem tfae_fiberedDiagonal :
    List.TFAE [ Algebra.Etale V (fiberedDiagonal S),
      Algebra.IsSeparableAlgebra V (fiberedDiagonal S),
      Algebra.FiniteType V (fiberedDiagonal S), Module.Finite V (fiberedDiagonal S),
      S.ideal.FG, ∃ c : V, IsIdempotentElem c ∧ S.ideal = Ideal.span {c} ] := by
  tfae_have 1 → 3 := fun _ ↦ inferInstance
  tfae_have 3 → 5 := by
    classical
    rintro ⟨s, hs⟩
    let J : Ideal V := Ideal.span (s.image fun g : fiberedDiagonal S ↦ g.1.1 - g.1.2)
    have hJ_le : J ≤ S.ideal := Ideal.span_le.mpr fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨g, _, rfl⟩; exact g.2
    have hadj (d : fiberedDiagonal S)
        (hd : d ∈ Algebra.adjoin V (s : Set (fiberedDiagonal S))) : d.1.1 - d.1.2 ∈ J := by
      induction hd using Algebra.adjoin_induction with
      | mem g hg => exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg))
      | algebraMap v => change v - v ∈ J; rw [sub_self]; exact J.zero_mem
      | add x y _ _ hx hy =>
        change (x.1.1 + y.1.1) - (x.1.2 + y.1.2) ∈ J
        rw [show (x.1.1 + y.1.1) - (x.1.2 + y.1.2) = (x.1.1 - x.1.2) + (y.1.1 - y.1.2) by ring]
        exact J.add_mem hx hy
      | mul x y _ _ hx hy =>
        change x.1.1 * y.1.1 - x.1.2 * y.1.2 ∈ J
        rw [show x.1.1 * y.1.1 - x.1.2 * y.1.2 =
          x.1.1 * (y.1.1 - y.1.2) + y.1.2 * (x.1.1 - x.1.2) by ring]
        exact J.add_mem (J.mul_mem_left x.1.1 hy) (J.mul_mem_left y.1.2 hx)
    have hS_eq : S.ideal = J := le_antisymm (fun m hm ↦ by
      let d : fiberedDiagonal S := ⟨(m, 0), by simpa using hm⟩
      simpa [d] using hadj d (hs ▸ Algebra.mem_top)) hJ_le
    exact hS_eq ▸ ⟨s.image fun g : fiberedDiagonal S ↦ g.1.1 - g.1.2, rfl⟩
  tfae_have 2 → 6 := exists_idempotent_of_isSeparableAlgebra_fiberedDiagonal S
  tfae_have 4 → 5 := fun _ ↦ by
    have := Module.Finite.equiv (fiberedDiagonalLinearEquiv S)
    have := Module.Finite.of_surjective (LinearMap.fst V S.ideal V) Prod.fst_surjective
    exact (Submodule.fg_top S.ideal).mp Module.Finite.fg_top
  tfae_have 5 → 6 := fun hfg ↦ (S.ideal.isIdempotentElem_iff_of_fg hfg).mp S.isIdempotentElem
  tfae_have 6 → 1 := fun ⟨c, hc, hI⟩ ↦ by
    obtain ⟨_, _⟩ := projective_and_isSeparableAlgebra_fiberedDiagonal_of_idempotent S hc hI
    exact Algebra.IsSeparableAlgebra.etale_of_projective V (fiberedDiagonal S)
  tfae_have 6 → 2 := fun ⟨c, hc, hI⟩ ↦
    (projective_and_isSeparableAlgebra_fiberedDiagonal_of_idempotent S hc hI).2
  tfae_have 6 → 4 := fun ⟨c, hc, hI⟩ ↦ by
    obtain ⟨_, _⟩ := projective_and_isSeparableAlgebra_fiberedDiagonal_of_idempotent S hc hI
    exact Algebra.IsSeparableAlgebra.finite_of_projective V (fiberedDiagonal S)
  tfae_finish

/-- `fiberedDiagonal S` is separable over `V` iff `S.ideal` is finitely generated. -/
theorem isSeparableAlgebra_fiberedDiagonal_iff :
    Algebra.IsSeparableAlgebra V (fiberedDiagonal S) ↔ S.ideal.FG :=
  (tfae_fiberedDiagonal S).out 2 5
variable {S}
/-- Whenever `¬ S.ideal.FG`, `fiberedDiagonal S` is not a commutative separable `V`-algebra. -/
theorem not_isSeparableAlgebra_fiberedDiagonal (hfg : ¬ S.ideal.FG) :
    ¬ Algebra.IsSeparableAlgebra V (fiberedDiagonal S) :=
  mt (isSeparableAlgebra_fiberedDiagonal_iff S).mp hfg

/-- Whenever `¬ S.ideal.FG`, `fiberedDiagonal S` is not finitely generated as a `V`-module. -/
theorem not_finite_fiberedDiagonal (hfg : ¬ S.ideal.FG) :
    ¬ Module.Finite V (fiberedDiagonal S) := mt ((tfae_fiberedDiagonal S).out 4 5).mp hfg

/-- Whenever `¬ S.ideal.FG`, `fiberedDiagonal S` is not étale over `V`. -/
theorem not_etale_fiberedDiagonal (hfg : ¬ S.ideal.FG) :
    ¬ Algebra.Etale V (fiberedDiagonal S) := mt ((tfae_fiberedDiagonal S).out 1 5).mp hfg

/-- When `S.ideal.annihilator = ⊥`, `fiberedDiagonal S` is separable over `V` iff
`S.ideal = ⊤`. -/
theorem isSeparableAlgebra_fiberedDiagonal_iff_eq_top_of_annihilator_eq_bot
    (hann : S.ideal.annihilator = ⊥) :
    Algebra.IsSeparableAlgebra V (fiberedDiagonal S) ↔ S.ideal = ⊤ := by
  have h26 : Algebra.IsSeparableAlgebra V (fiberedDiagonal S) ↔
      ∃ c : V, IsIdempotentElem c ∧ S.ideal = Ideal.span {c} := (tfae_fiberedDiagonal S).out 2 6
  rw [h26]
  refine ⟨fun ⟨c, hc, hI⟩ ↦ ?_,
    fun htop ↦ ⟨1, IsIdempotentElem.one, by simp [htop]⟩⟩
  have hmem : 1 - c ∈ S.ideal.annihilator := Submodule.mem_annihilator.mpr fun x hx ↦ by
    obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp (show x ∈ Ideal.span {c} from hI ▸ hx)
    calc (1 - c) • (c * v) = (c - c * c) * v := by rw [smul_eq_mul]; ring
      _ = 0 := by rw [hc.eq, sub_self, zero_mul]
  rw [hann, Submodule.mem_bot, sub_eq_zero] at hmem
  rw [hI, ← hmem, Ideal.span_singleton_one]

/-- When `S.ideal.annihilator = ⊥` and `S.ideal ≠ ⊤`, `fiberedDiagonal S` is not separable. -/
theorem not_isSeparableAlgebra_fiberedDiagonal_of_annihilator_eq_bot
    (hann : S.ideal.annihilator = ⊥) (hS : S.ideal ≠ ⊤) :
    ¬ Algebra.IsSeparableAlgebra V (fiberedDiagonal S) :=
  mt (isSeparableAlgebra_fiberedDiagonal_iff_eq_top_of_annihilator_eq_bot hann).mp hS

/-- Over an integral domain `V` with `S.ideal ≠ ⊥` and `S.ideal ≠ ⊤`, `fiberedDiagonal S` is
not separable over `V`. -/
theorem not_isSeparableAlgebra_fiberedDiagonal_of_isDomain [IsDomain V]
    (h0 : S.ideal ≠ ⊥) (hS : S.ideal ≠ ⊤) :
    ¬ Algebra.IsSeparableAlgebra V (fiberedDiagonal S) := by
  refine not_isSeparableAlgebra_fiberedDiagonal_of_annihilator_eq_bot ?_ hS
  obtain ⟨ε, hε, hε0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  refine eq_bot_iff.mpr fun a ha ↦ (Submodule.mem_bot (R := V)).mpr ?_
  exact (mul_eq_zero.mp (Submodule.mem_annihilator.mp ha ε hε)).resolve_right hε0

/-- Counterexample witness on `ℤ` showing that `S.ideal ≠ ⊤` alone does not preclude
separability of `fiberedDiagonal S`: `(zero ℤ).ideal = ⊥ ≠ ⊤` yet
`fiberedDiagonal (zero ℤ)` is separable. -/
theorem isSeparableAlgebra_zero_int_fiberedDiagonal :
    Algebra.IsSeparableAlgebra ℤ (fiberedDiagonal (zero ℤ)) ∧ (zero ℤ).ideal ≠ ⊤ :=
  ⟨(isSeparableAlgebra_fiberedDiagonal_iff (zero ℤ)).mpr
    (by rw [zero_ideal]; exact Submodule.fg_bot), by simp⟩
end GeneralSetup

section ValuationAndRootWitnesses
/-- Over any valuation domain `V` with non-finitely-generated maximal ideal (`ofValuationRing h`),
`Δ_m(V)` is nontrivial and almost finite étale over `V`, yet neither separable, module-finite, nor
étale over `V`. -/
theorem ofValuationRing_fiberedDiagonal_almostFiniteEtale_and_not_etale {V : Type u}
    [CommRing V] [IsDomain V] [ValuationRing V] (h : ¬ (IsLocalRing.maximalIdeal V).FG) :
    Nontrivial (fiberedDiagonal (ofValuationRing h)) ∧
      (ofValuationRing h).IsAlmostFiniteEtale V (fiberedDiagonal (ofValuationRing h)) ∧
      ¬ Algebra.IsSeparableAlgebra V (fiberedDiagonal (ofValuationRing h)) ∧
      ¬ Module.Finite V (fiberedDiagonal (ofValuationRing h)) ∧
      ¬ Algebra.Etale V (fiberedDiagonal (ofValuationRing h)) := by
  have hfg : ¬ (ofValuationRing h).ideal.FG := by rwa [ofValuationRing_ideal]
  exact ⟨inferInstance, isAlmostFiniteEtale_fiberedDiagonal (ofValuationRing h),
    not_isSeparableAlgebra_fiberedDiagonal hfg, not_finite_fiberedDiagonal hfg,
    not_etale_fiberedDiagonal hfg⟩

/-- Over `ofCompatibleRoots hp hϖ` with `ϖ 0` a non-unit non-zerodivisor, the setup ideal is not
finitely generated. -/
theorem not_fg_ofCompatibleRoots_ideal {V : Type u} [CommRing V] {p : ℕ} (hp : 2 ≤ p)
    {ϖ : ℕ → V} (hϖ : ∀ n, ϖ (n + 1) ^ p = ϖ n)
    (hreg : IsSMulRegular V (ϖ 0)) (hnu : ¬ IsUnit (ϖ 0)) :
    ¬ (ofCompatibleRoots hp hϖ).ideal.FG := by
  intro hfg
  obtain ⟨z, hz, hle⟩ :=
    (isFilteredPrincipal_ofCompatibleRoots hp hϖ).exists_le_span_singleton hfg le_rfl
  obtain ⟨n, a, rfl⟩ := (mem_ofCompatibleRoots_ideal hp hϖ).mp hz
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp
    (hle (root_mem_ofCompatibleRoots_ideal hp hϖ (n + 1)))
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  have h1 : ϖ (n + 1) * (a * b * ϖ (n + 1) ^ k) = 1 :=
    isSMulRegular_root_of_zero hϖ hreg n <| by
      change ϖ n * (ϖ (n + 1) * (a * b * ϖ (n + 1) ^ k)) = ϖ n * 1
      calc ϖ n * (ϖ (n + 1) * (a * b * ϖ (n + 1) ^ k))
          = (ϖ n * a * b) * ϖ (n + 1) ^ (k + 1) := by ring
        _ = ϖ (n + 1) ^ (k + 2) := by rw [← hb]; ring
        _ = ϖ n * 1 := by rw [hϖ n, mul_one]
  have hpow : ϖ (n + 1) ^ (k + 2) ^ (n + 1) = ϖ 0 := by
    simpa only [Perfection.coeffMonoidHom_mk, zero_add] using
      Perfection.coeffMonoidHom_pow_p_pow' (⟨ϖ, hϖ⟩ : Perfection V (k + 2)) 0 (n + 1)
  exact hnu (hpow ▸ (IsUnit.of_mul_eq_one _ h1).pow _)

/-- Unconditional `[Nontrivial]` witness of a basic setup `S = (V, m)` whose fibered diagonal
`Δ_m(V)` is almost finite étale over `V`, yet neither separable, module-finite, nor étale. -/
theorem exists_fiberedDiagonal_almostFiniteEtale_not_etale_not_finite :
    ∃ (V : Type) (_ : CommRing V) (S : BasicSetup V),
      Nontrivial (fiberedDiagonal S) ∧ S.ideal ≠ ⊤ ∧ ¬ S.ideal.FG ∧
      S.IsAlmostFiniteEtale V (fiberedDiagonal S) ∧
      ¬ Algebra.IsSeparableAlgebra V (fiberedDiagonal S) ∧
      ¬ Module.Finite V (fiberedDiagonal S) ∧
      ¬ Algebra.Etale V (fiberedDiagonal S) := by
  obtain ⟨V, _, ϖ, hϖ, hreg, hnu, _⟩ := exists_compatible_roots_separation_witness
  have : Nontrivial V := ⟨⟨ϖ 0, 1, fun h01 ↦ hnu (h01 ▸ isUnit_one)⟩⟩
  let S := ofCompatibleRoots (le_refl 2) hϖ
  have hfg : ¬ S.ideal.FG := not_fg_ofCompatibleRoots_ideal (le_refl 2) hϖ hreg hnu
  have hne_top : S.ideal ≠ ⊤ := fun htop ↦ hfg (htop ▸ Ideal.fg_top V)
  exact ⟨V, inferInstance, S, inferInstance, hne_top, hfg, isAlmostFiniteEtale_fiberedDiagonal S,
    not_isSeparableAlgebra_fiberedDiagonal hfg, not_finite_fiberedDiagonal hfg,
    not_etale_fiberedDiagonal hfg⟩
end ValuationAndRootWitnesses
end FiberedDiagonal

section DualNumberWitness
variable {V : Type u} [CommRing V] (S : BasicSetup V)
/-- Over any commutative ring `V`, `DualNumber V` is free of rank `2` over `V` and hence almost
finite projective over every basic setup `S = (V, m)`. -/
theorem isAlmostFiniteProjective_dualNumber : S.IsAlmostFiniteProjective (DualNumber V) := by
  have := Module.Free.of_basis (TauCeti.dualNumberBasis V)
  exact isAlmostFiniteProjective_of_finite_of_projective S

variable (V) in
/-- The canonical Euler `V`-derivation `a + b ε ↦ b ε` on `DualNumber V`. -/
@[expose]
def dualNumberEulerDerivation : Derivation V (DualNumber V) (DualNumber V) where
  toLinearMap := (TrivSqZeroExt.inrHom V V).comp (TrivSqZeroExt.sndHom V V)
  map_one_eq_zero' := by simp
  leibniz' z w := by
    ext; · simp
    · simp only [DualNumber.snd_mul, LinearMap.comp_apply, TrivSqZeroExt.sndHom_apply,
        TrivSqZeroExt.inrHom_apply, TrivSqZeroExt.snd_add, smul_eq_mul, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.snd_inr, mul_zero]; ring

/-- Evaluation of the Euler derivation `dualNumberEulerDerivation V` on `z : DualNumber V`. -/
@[simp, grind =]
theorem dualNumberEulerDerivation_apply (z : DualNumber V) :
    dualNumberEulerDerivation V z = TrivSqZeroExt.inr z.snd := rfl

/-- The Euler derivation `dualNumberEulerDerivation V` fixes the dual unit `DualNumber.eps`. -/
theorem dualNumberEulerDerivation_apply_eps :
    dualNumberEulerDerivation V DualNumber.eps = DualNumber.eps := rfl

/-- `DualNumber V` is almost unramified over `V` relative to `S` iff `S.ideal = ⊥`. -/
@[simp, grind =]
theorem isAlmostUnramified_dualNumber_iff :
    S.IsAlmostUnramified V (DualNumber V) ↔ S.ideal = ⊥ := by
  refine ⟨fun h ↦ eq_bot_iff.mpr fun δ hδ ↦ (Submodule.mem_bot (R := V)).mpr ?_,
    fun hbot ↦ ?_⟩
  · have hkill := h.smul_derivation_apply_eq_zero (dualNumberEulerDerivation V) hδ DualNumber.eps
    rw [dualNumberEulerDerivation_apply_eps] at hkill
    simpa using congrArg TrivSqZeroExt.snd hkill
  · have hS : S = zero V := TauCeti.Almost.BasicSetup.ext (hbot.trans zero_ideal.symm)
    rw [hS]; exact isAlmostUnramified_zero V V (DualNumber V)

/-- `DualNumber V` is almost étale over `V` relative to `S` iff `S.ideal = ⊥`. -/
@[simp, grind =]
theorem isAlmostEtale_dualNumber_iff : S.IsAlmostEtale V (DualNumber V) ↔ S.ideal = ⊥ := by
  refine ⟨fun h ↦ (isAlmostUnramified_dualNumber_iff S).mp h.isAlmostUnramified,
    fun hbot ↦ ?_⟩
  have hS : S = zero V := TauCeti.Almost.BasicSetup.ext (hbot.trans zero_ideal.symm)
  rw [hS]; exact isAlmostEtale_zero V V (DualNumber V)

/-- `DualNumber V` is almost finite étale over `V` relative to `S` iff `S.ideal = ⊥`. -/
@[simp, grind =]
theorem isAlmostFiniteEtale_dualNumber_iff :
    S.IsAlmostFiniteEtale V (DualNumber V) ↔ S.ideal = ⊥ := by
  refine ⟨fun h ↦ (isAlmostEtale_dualNumber_iff S).mp h.isAlmostEtale, fun hbot ↦ ?_⟩
  have hS : S = zero V := TauCeti.Almost.BasicSetup.ext (hbot.trans zero_ideal.symm)
  rw [hS]; exact isAlmostFiniteEtale_zero V V (DualNumber V)
variable {S}
/-- Whenever `S.ideal ≠ ⊥`, `DualNumber V` is not almost unramified over `V` relative to `S`. -/
theorem not_isAlmostUnramified_dualNumber (hS : S.ideal ≠ ⊥) :
    ¬ S.IsAlmostUnramified V (DualNumber V) := mt (isAlmostUnramified_dualNumber_iff S).mp hS

/-- Whenever `S.ideal ≠ ⊥`, `DualNumber V` is not almost étale over `V` relative to `S`. -/
theorem not_isAlmostEtale_dualNumber (hS : S.ideal ≠ ⊥) :
    ¬ S.IsAlmostEtale V (DualNumber V) := mt (isAlmostEtale_dualNumber_iff S).mp hS

/-- Whenever `S.ideal ≠ ⊥`, `DualNumber V` is not almost finite étale over `V` relative to
`S`. -/
theorem not_isAlmostFiniteEtale_dualNumber (hS : S.ideal ≠ ⊥) :
    ¬ S.IsAlmostFiniteEtale V (DualNumber V) := mt (isAlmostFiniteEtale_dualNumber_iff S).mp hS

/-- Concrete `[Nontrivial]` separation witness on `ℤ`: `DualNumber ℤ` is nontrivial, free, and
module-finite over `ℤ` (hence almost finite projective over `classical ℤ`), yet is not almost
unramified over `ℤ` relative to `classical ℤ`. -/
theorem dualNumber_int_free_finite_and_not_isAlmostUnramified :
    Nontrivial (DualNumber ℤ) ∧ Module.Free ℤ (DualNumber ℤ) ∧
      Module.Finite ℤ (DualNumber ℤ) ∧
      (classical ℤ).IsAlmostFiniteProjective (DualNumber ℤ) ∧
      ¬ (classical ℤ).IsAlmostUnramified ℤ (DualNumber ℤ) :=
  ⟨inferInstance, Module.Free.of_basis (TauCeti.dualNumberBasis ℤ), inferInstance,
    isAlmostFiniteProjective_dualNumber (classical ℤ),
    not_isAlmostUnramified_dualNumber (by simp)⟩
end DualNumberWitness
end Almost.BasicSetup

namespace AlgEquiv

universe u v w₁ w₂

section AlmostIsoInvariance
variable {V : Type u} [CommRing V] (S : BasicSetup V)
  {R : Type v} {B : Type w₁} {B' : Type w₂} [CommRing R] [CommRing B] [CommRing B']
  [Algebra V R] [Algebra V B] [Algebra V B']
  [Algebra R B] [Algebra R B'] [IsScalarTower V R B] [IsScalarTower V R B']

/-- Almost unramifiedness over `R` is invariant under `R`-algebra equivalences `B ≃ₐ[R] B'`. -/
theorem isAlmostUnramified_iff (e : B ≃ₐ[R] B') :
    S.IsAlmostUnramified R B ↔ S.IsAlmostUnramified R B' :=
  Almost.BasicSetup.IsAlmostIso.isAlmostUnramified_iff
    (S.isAlmostIso_of_bijective (f := e.toAlgHom.toLinearMap.restrictScalars V) e.bijective)

/-- Almost étaleness over `R` is invariant under `R`-algebra equivalences `B ≃ₐ[R] B'`. -/
theorem isAlmostEtale_iff (e : B ≃ₐ[R] B') :
    S.IsAlmostEtale R B ↔ S.IsAlmostEtale R B' :=
  Almost.BasicSetup.IsAlmostIso.isAlmostEtale_iff
    (S.isAlmostIso_of_bijective (f := e.toAlgHom.toLinearMap.restrictScalars V) e.bijective)

/-- Almost finite étaleness over `R` is invariant under `R`-algebra equivalences
`B ≃ₐ[R] B'`. -/
theorem isAlmostFiniteEtale_iff (e : B ≃ₐ[R] B') :
    S.IsAlmostFiniteEtale R B ↔ S.IsAlmostFiniteEtale R B' :=
  Almost.BasicSetup.IsAlmostIso.isAlmostFiniteEtale_iff
    (S.isAlmostIso_of_bijective (f := e.toAlgHom.toLinearMap.restrictScalars V) e.bijective)
end AlmostIsoInvariance
end AlgEquiv
