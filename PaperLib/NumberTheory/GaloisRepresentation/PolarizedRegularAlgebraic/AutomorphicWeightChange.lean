/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.FontaineLaffailleLift
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.PotentialDiagonalLift
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.PolarizedDeformationLift
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.ChenevierDeterminantLift
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.SatakeCarriers
public import PaperLib.NumberTheory.Automorphic.WilesCotangent
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.LinearAlgebra.Charpoly.Exact
import PaperLib.NumberTheory.GaloisDeformation.FramedLift
import TauCeti.LinearAlgebra.Charpoly.Projective
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.RingTheory.Semisimple.DoubleCentralizer
import TauCeti.RingTheory.Semisimple.Schur
/-!
# Automorphic Weight Change, Definite Unitary Congruences, and Wiles--Lenstra Level Raising
Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module formalizes
automorphic change of weight, mod-$\ell$ Hecke congruences, residual polarized determinant
rigidity, and the Wiles--Lenstra congruence-ideal level-raising bridge (BLGGT 2014, §§4.1--4.2;
CHT 2008, §3; Gee 2011; Taylor 2008; Wiles 1995; Lenstra 1995).
## Source correspondence (`AutomorphicWeightChange.tex`, `\label{sec:pra-awc-overview}`).
-/
public noncomputable section
open PaperLib.Automorphic CategoryTheory IsDiscreteValuationRing IsLocalRing Matrix
open PaperLib.NumberTheory.FontaineLaffaille Polynomial TauCeti.Deformation PaperLib.GaloisRep
open GaloisDeformation PaperLib.GaloisDeformation PaperLib.GaloisRepresentation
open PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
open CharacterPeeling SimilitudeShimura PolarizedPairing
open scoped BigOperators GaloisDeformation PaperLib.GaloisDeformation MatrixGroups
open scoped TensorProduct Topology
namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
universe u v
/-! ### 1. Mod-$\ell$ Hecke Eigencharacter Congruences and Weight-Change Lifting -/
section HeckeEigencharacterCongruences
variable {O H : Type*} [CommRing O] [CommRing H] [Algebra O H]
/-- Two `O`-valued Hecke eigencharacters `χ₁, χ₂ : H →ₐ[O] O` are congruent modulo an ideal `I`. -/
@[expose] def IsHeckeCongruentModIdeal (I : Ideal O) (χ₁ χ₂ : H →ₐ[O] O) : Prop :=
  ∀ h : H, χ₁ h - χ₂ h ∈ I
/-- Two `O`-valued Hecke eigencharacters `χ₁, χ₂ : H →ₐ[O] O` are congruent modulo `ϖ`. -/
@[expose] def IsHeckeCongruentMod (ϖ : O) (χ₁ χ₂ : H →ₐ[O] O) : Prop :=
  ∀ h : H, ϖ ∣ χ₁ h - χ₂ h
/-- Principal-ideal characterization of `IsHeckeCongruentMod`. -/
theorem isHeckeCongruentMod_iff_ideal (ϖ : O) (χ₁ χ₂ : H →ₐ[O] O) :
    IsHeckeCongruentMod ϖ χ₁ χ₂ ↔ IsHeckeCongruentModIdeal (Ideal.span {ϖ}) χ₁ χ₂ :=
  forall_congr' fun _ ↦ Ideal.mem_span_singleton.symm
/-- Quotient-map characterization of `IsHeckeCongruentModIdeal`. -/
theorem isHeckeCongruentModIdeal_iff_comp_mk (I : Ideal O) (χ₁ χ₂ : H →ₐ[O] O) :
    IsHeckeCongruentModIdeal I χ₁ χ₂ ↔
      (Ideal.Quotient.mk I).comp χ₁.toRingHom = (Ideal.Quotient.mk I).comp χ₂.toRingHom :=
  ⟨fun h ↦ RingHom.ext fun x ↦ Ideal.Quotient.eq.mpr (h x),
   fun h x ↦ Ideal.Quotient.eq.mp (DFunLike.congr_fun h x)⟩
/-- Over a DVR `O` with uniformizer `ϖ`, `IsHeckeCongruentMod ϖ` matches residue characters. -/
theorem isHeckeCongruentMod_iff_residue_eq [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ) (χ₁ χ₂ : H →ₐ[O] O) :
    IsHeckeCongruentMod ϖ χ₁ χ₂ ↔
      (IsLocalRing.residue O).comp χ₁.toRingHom = (IsLocalRing.residue O).comp χ₂.toRingHom := by
  rw [isHeckeCongruentMod_iff_ideal, ← (irreducible_iff_uniformizer ϖ).mp hϖ,
    isHeckeCongruentModIdeal_iff_comp_mk]; rfl
/-- `IsHeckeCongruentModIdeal I` is an equivalence relation on `H →ₐ[O] O`. -/
theorem equivalence_isHeckeCongruentModIdeal (I : Ideal O) :
    Equivalence (IsHeckeCongruentModIdeal (O := O) (H := H) I) :=
  ⟨fun _ _ ↦ by simp, fun h x ↦ by simpa using I.neg_mem (h x),
   fun h₁₂ h₂₃ x ↦ by simpa [sub_add_sub_cancel] using I.add_mem (h₁₂ x) (h₂₃ x)⟩
/-- `IsHeckeCongruentMod ϖ` is an equivalence relation on `H →ₐ[O] O`. -/
theorem equivalence_isHeckeCongruentMod (ϖ : O) :
    Equivalence (IsHeckeCongruentMod (O := O) (H := H) ϖ) :=
  ⟨fun _ _ ↦ by simp, fun h x ↦ by simpa using dvd_neg.mpr (h x),
   fun h₁₂ h₂₃ x ↦ by simpa [sub_add_sub_cancel] using dvd_add (h₁₂ x) (h₂₃ x)⟩
/-- **Localization Stability**: mod-`I` Hecke congruence transfers to any localization `H_S`. -/
theorem isHeckeCongruentMod_localization (I : Ideal O) (S : Submonoid H)
    {H_S : Type*} [CommRing H_S] [Algebra O H_S] [Algebra H H_S]
    [IsLocalization S H_S] {χ₁ χ₂ : H →ₐ[O] O} {χ₁' χ₂' : H_S →ₐ[O] O}
    (h₁ : ∀ h : H, χ₁' (algebraMap H H_S h) = χ₁ h)
    (h₂ : ∀ h : H, χ₂' (algebraMap H H_S h) = χ₂ h)
    (hcong : IsHeckeCongruentModIdeal I χ₁ χ₂) : IsHeckeCongruentModIdeal I χ₁' χ₂' := fun x ↦ by
  obtain ⟨⟨h, s⟩, hs⟩ := IsLocalization.surj S x
  have hm₁ : χ₁' x * χ₁ s.1 = χ₁ h := by rw [← h₁ h, ← hs, map_mul, h₁ s.1]
  have hm₂ : χ₂' x * χ₂ s.1 = χ₂ h := by rw [← h₂ h, ← hs, map_mul, h₂ s.1]
  obtain ⟨u₁, hu₁⟩ : IsUnit (χ₁ s.1) := h₁ s.1 ▸ (IsLocalization.map_units H_S s).map χ₁'.toRingHom
  simpa [mul_assoc] using I.mul_mem_right ((u₁⁻¹ : Oˣ) : O) <|
    show (χ₁' x - χ₂' x) * (u₁ : O) ∈ I by
      rw [show (χ₁' x - χ₂' x) * (u₁ : O) = (χ₁ h - χ₂ h) - χ₂' x * (χ₁ s.1 - χ₂ s.1) by
        rw [hu₁, sub_mul, hm₁, ← hm₂]; ring]
      exact I.sub_mem (hcong h) (I.mul_mem_left _ (hcong s.1))
/-- **Base-Change Stability**: scalar extension along `O →+* O'` preserves Hecke congruences. -/
theorem isHeckeCongruentMod_baseChange {O' : Type*} [CommRing O'] [Algebra O O']
    {I : Ideal O} {J : Ideal O'} (hIJ : I.map (algebraMap O O') ≤ J)
    {χ₁ χ₂ : H →ₐ[O] O} (hcong : IsHeckeCongruentModIdeal I χ₁ χ₂) :
    let liftChar : (H →ₐ[O] O) → (O' ⊗[O] H →ₐ[O'] O') := fun χ ↦
      Algebra.TensorProduct.lift (Algebra.ofId O' O') ((Algebra.ofId O O').comp χ)
        (fun _ _ ↦ Commute.all _ _)
    IsHeckeCongruentModIdeal J (liftChar χ₁) (liftChar χ₂) := fun x ↦ x.inductionOn
  (fun r h ↦ by
    simpa [map_sub, mul_sub] using J.mul_mem_left r (hIJ (Ideal.mem_map_of_mem _ (hcong h))))
  (fun _ _ hx hy ↦ by simpa [add_sub_add_comm] using J.add_mem hx hy)
/-- Canonical `O`-algebra character-twist endomorphism `single m r ↦ single m (r * θ m)`. -/
@[expose] def monoidTwistAlgHom {M : Type*} [CommMonoid M] (θ : M →* Oˣ) :
    MonoidAlgebra O M →ₐ[O] MonoidAlgebra O M :=
  MonoidAlgebra.lift O (MonoidAlgebra O M) M
    { toFun m := MonoidAlgebra.single m (θ m : O), map_one' := by simp [MonoidAlgebra.one_def],
      map_mul' _ _ := by simp [MonoidAlgebra.single_mul_single] }
/-- Evaluation of `monoidTwistAlgHom θ` on `MonoidAlgebra.single m r`. -/
@[simp] theorem monoidTwistAlgHom_single {M : Type*} [CommMonoid M] (θ : M →* Oˣ) (m : M) (r : O) :
    monoidTwistAlgHom θ (MonoidAlgebra.single m r) = MonoidAlgebra.single m (r * (θ m : O)) := by
  rw [show MonoidAlgebra.single m r = r • MonoidAlgebra.single m (1 : O) by
    simp [MonoidAlgebra.smul_single], map_smul, monoidTwistAlgHom, MonoidAlgebra.lift_single]
  simp [MonoidAlgebra.smul_single]
/-- **Character-Twist Stability**: twisting by `θ ≡ 1 (mod I)` preserves Hecke congruences. -/
theorem isHeckeCongruentMod_charTwist {M : Type*} [CommMonoid M] (I : Ideal O)
    (θ : M →* Oˣ) (hθ : ∀ m : M, (θ m : O) - 1 ∈ I) (χ₁ χ₂ : MonoidAlgebra O M →ₐ[O] O) :
    IsHeckeCongruentModIdeal I (χ₁.comp (monoidTwistAlgHom θ)) χ₁ ∧
      (IsHeckeCongruentModIdeal I χ₁ χ₂ ↔ IsHeckeCongruentModIdeal I
        (χ₁.comp (monoidTwistAlgHom θ)) (χ₂.comp (monoidTwistAlgHom θ))) := by
  have hself (χ : MonoidAlgebra O M →ₐ[O] O) :
      IsHeckeCongruentModIdeal I (χ.comp (monoidTwistAlgHom θ)) χ := fun x ↦ x.induction_linear
    (by simp) (fun _ _ ha hb ↦ by simpa [add_sub_add_comm] using I.add_mem ha hb) fun m r ↦ by
      rw [AlgHom.comp_apply, monoidTwistAlgHom_single, show MonoidAlgebra.single m (r * (θ m : O))
        = (θ m : O) • MonoidAlgebra.single m r by simp [MonoidAlgebra.smul_single, mul_comm],
        map_smul, smul_eq_mul, ← sub_one_mul]; exact I.mul_mem_right _ (hθ m)
  have heqv := equivalence_isHeckeCongruentModIdeal (O := O) (H := MonoidAlgebra O M) I
  exact ⟨hself χ₁, ⟨fun h ↦ heqv.trans (hself χ₁) (heqv.trans h (heqv.symm (hself χ₂))),
    fun h ↦ heqv.trans (heqv.symm (hself χ₁)) (heqv.trans h (hself χ₂))⟩⟩
/-- **Spherical Satake Euler-Polynomial Congruence Bridge (`DefiniteBaseChange`)**: mod-`ϖ`
congruent Satake Euler polynomials induce mod-`ϖ` congruent spherical Hecke characters. -/
theorem isHeckeCongruentMod_satakeHeckeChar {n : ℕ} (ϖ : O) {M₁ M₂ : Multiset Oˣ} (hpoly :
      (SatakeRigidity.satakeEulerPoly M₁).map (Ideal.Quotient.mk (Ideal.span {ϖ})) =
        (SatakeRigidity.satakeEulerPoly M₂).map (Ideal.Quotient.mk (Ideal.span {ϖ}))) :
    IsHeckeCongruentMod ϖ
      (MonoidAlgebra.lift O O (SphericalHeckeMonoid n) (satakeHeckeChar n M₁))
      (MonoidAlgebra.lift O O (SphericalHeckeMonoid n) (satakeHeckeChar n M₂)) := by
  rw [isHeckeCongruentMod_iff_ideal, isHeckeCongruentModIdeal_iff_comp_mk]
  have hgen (r : Fin (n + 1)) :
      Ideal.Quotient.mk (Ideal.span {ϖ}) (SatakeRigidity.heckeEigenvalue M₁ r.1) =
        Ideal.Quotient.mk (Ideal.span {ϖ}) (SatakeRigidity.heckeEigenvalue M₂ r.1) := by
    have hc := congrArg (fun P ↦ P.coeff r.1) hpoly
    simp only [Polynomial.coeff_map, SatakeRigidity.coeff_satakeEulerPoly_eq_heckeEigenvalue] at hc
    simpa only [← map_mul, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow] using
      congrArg (Ideal.Quotient.mk (Ideal.span {ϖ}) ((-1 : O) ^ r.1) * ·) hc
  refine RingHom.ext fun f ↦ f.induction_linear (by simp)
    (fun _ _ ha hb ↦ by simp only [RingHom.comp_apply, map_add] at ha hb ⊢; rw [ha, hb])
    fun x r ↦ by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MonoidAlgebra.lift_single, satakeHeckeChar_apply, smul_eq_mul, map_mul, map_prod]
      exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, map_pow, hgen i])
end HeckeEigencharacterCongruences
section DefiniteFormsAndDeligneSerre
/-- Finite-level definite unitary algebraic modular forms $S_\lambda(X, W) = \mathrm{Map}(X, W)$. -/
abbrev DefiniteAlgebraicForms (X W : Type*) : Type _ := X → W
/-- Commutative Hecke algebra image $T := H / \ker \rho$ of `ρ : H →ₐ[O] Module.End O M`. -/
abbrev HeckeImage {O H M : Type*} [CommRing O] [CommRing H] [Algebra O H]
    [AddCommGroup M] [Module O M] (ρ : H →ₐ[O] Module.End O M) : Type _ :=
  H ⧸ RingHom.ker ρ.toRingHom
/-- Canonical faithful `O`-algebra embedding `HeckeImage ρ →ₐ[O] Module.End O M`. -/
@[expose] def heckeImageEmbed {O H M : Type*} [CommRing O] [CommRing H] [Algebra O H]
    [AddCommGroup M] [Module O M] (ρ : H →ₐ[O] Module.End O M) :
    HeckeImage ρ →ₐ[O] Module.End O M :=
  Ideal.Quotient.liftₐ (RingHom.ker ρ.toRingHom) ρ fun _ h ↦ h
/-- Fraction-field algebra structure induced by an injective ring map between integral domains. -/
@[expose, instance_reducible] def fracAlgOfInj {O O' : Type*} [CommRing O] [IsDomain O]
    [CommRing O'] [IsDomain O'] [Algebra O O'] (h_inj : Function.Injective (algebraMap O O')) :
    Algebra (FractionRing O) (FractionRing O') :=
  (IsLocalization.lift (M := nonZeroDivisors O)
    (g := (algebraMap O' (FractionRing O')).comp (algebraMap O O')) fun a ↦
    IsUnit.mk0 _ fun h0 ↦ mem_nonZeroDivisors_iff_ne_zero.mp a.2 <|
      h_inj <| IsFractionRing.injective O' (FractionRing O') (by simpa using h0)).toAlgebra
private lemma isScalarTower_fracAlgOfInj {O O' : Type*} [CommRing O] [IsDomain O]
    [CommRing O'] [IsDomain O'] [Algebra O O'] (h_inj : Function.Injective (algebraMap O O')) :
    let _ : Algebra (FractionRing O) (FractionRing O') := fracAlgOfInj h_inj
    IsScalarTower O (FractionRing O) (FractionRing O') := by
  let _ : Algebra (FractionRing O) (FractionRing O') := fracAlgOfInj h_inj
  refine IsScalarTower.of_algebraMap_eq fun a ↦ ?_
  change algebraMap O (FractionRing O') a = IsLocalization.lift (M := nonZeroDivisors O)
    (g := (algebraMap O' (FractionRing O')).comp (algebraMap O O')) _
    (algebraMap O (FractionRing O) a)
  rw [IsLocalization.lift_eq]; exact IsScalarTower.algebraMap_apply O O' (FractionRing O') a
/-- Existence of an `O`-flat integral-domain Hecke eigencharacter lift `χ₂ : H →ₐ[O] O'`
(characteristic zero when `CharZero O`) factoring through `HeckeImage ρ₂` and congruent to `χ₁`
modulo a maximal ideal `m'` lying over `maximalIdeal O`. -/
@[expose] def HasCongruentEigenformLift {O H M₂ : Type u} [CommRing O] [IsLocalRing O]
    [CommRing H] [Algebra O H] [AddCommGroup M₂] [Module O M₂]
    (ρ₂ : H →ₐ[O] Module.End O M₂) (χ₁ : H →ₐ[O] O) : Prop :=
  ∃ (O' : Type u) (_ : CommRing O') (_ : IsDomain O') (_ : Algebra O O')
    (_ : Module.Finite O O') (m' : Ideal O') (χ₂ : H →ₐ[O] O'),
    Function.Injective (algebraMap O O') ∧ m'.IsMaximal ∧
      m'.comap (algebraMap O O') = IsLocalRing.maximalIdeal O ∧
      (∀ h : H, ρ₂ h = 0 → χ₂ h = 0) ∧ (∀ h : H, χ₂ h - algebraMap O O' (χ₁ h) ∈ m')
/-- Canonical mod-`I` reduction isomorphism $S_\lambda(X, W)/I S_\lambda(X, W) \simeq_O
\mathrm{Map}(X, W/I W)$. -/
@[expose] def definiteAlgebraicFormsModIdealEquiv {O : Type*} [CommRing O] (I : Ideal O)
    (X W : Type*) [Fintype X] [AddCommGroup W] [Module O W] :
    (DefiniteAlgebraicForms X W ⧸ (I • ⊤ : Submodule O (DefiniteAlgebraicForms X W))) ≃ₗ[O]
      (X → (W ⧸ (I • ⊤ : Submodule O W))) := by
  classical
  let φ : DefiniteAlgebraicForms X W →ₗ[O] (X → (W ⧸ (I • ⊤ : Submodule O W))) :=
    ⟨⟨fun f x ↦ Submodule.mkQ _ (f x), fun _ _ ↦ funext fun _ ↦ map_add _ _ _⟩,
      fun _ _ ↦ funext fun _ ↦ map_smul _ _ _⟩
  have hker : LinearMap.ker φ = (I • ⊤ : Submodule O (DefiniteAlgebraicForms X W)) :=
    le_antisymm (fun f hf ↦ (show f = ∑ x : X, LinearMap.single O (fun _ : X ↦ W) x (f x) by
        ext y; simp [Finset.sum_apply, Pi.single_apply]) ▸
      Submodule.sum_mem _ fun x _ ↦ Submodule.smul_induction_on
        ((Submodule.Quotient.mk_eq_zero _).mp (congrFun (LinearMap.mem_ker.mp hf) x))
        (fun a ha _ _ ↦ by rw [map_smul]; exact Submodule.smul_mem_smul ha trivial)
        (fun _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv))
      (Submodule.smul_le.mpr fun a ha _ _ ↦ funext fun _ ↦
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul ha trivial))
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans <|
    LinearMap.quotKerEquivOfSurjective φ fun g ↦
      let ⟨f, hf⟩ := Classical.axiomOfChoice fun x ↦ Submodule.Quotient.mk_surjective _ (g x)
      ⟨f, funext hf⟩
/-- **Minimal-Prime Torsion-Free Lifting Lemma**: `q ∩ O = (0)` for any minimal prime `q` of a
commutative `O`-torsion-free `O`-algebra `T` over an integral domain `O`. -/
theorem comap_algebraMap_eq_bot_of_minimalPrime {O T : Type*} [CommRing O] [IsDomain O]
    [CommRing T] [Algebra O T] [NoZeroSMulDivisors O T] {q : Ideal T} (hq : q ∈ minimalPrimes T) :
    q.comap (algebraMap O T) = ⊥ := by
  have _ : q.IsPrime := hq.1.1; let A := Localization.AtPrime q
  have hnil : Ideal.map (algebraMap T A) q = nilradical A := (nilradical_eq_sInf A).symm ▸
    le_antisymm (le_sInf fun P hP ↦ (Ideal.map_mono (hq.2 ⟨hP.comap _, bot_le⟩
      fun t ht ↦ by by_contra hnq; exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P ht
        (IsLocalization.map_units A (⟨t, hnq⟩ : q.primeCompl))))).trans Ideal.map_comap_le)
      (sInf_le (IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl A q hq.1.1
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1 h2)))
  refine eq_bot_iff.mpr fun a ha ↦ ?_
  obtain ⟨m, hm⟩ : algebraMap T A (algebraMap O T a) ∈ nilradical A :=
    hnil ▸ Ideal.mem_map_of_mem _ (ha : algebraMap O T a ∈ q)
  rw [← map_pow] at hm
  obtain ⟨⟨u, huq⟩, humul⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl A _).mp hm
  exact eq_zero_of_pow_eq_zero ((smul_eq_zero.mp (show (a ^ m) • u = 0 by
    rw [Algebra.smul_def, mul_comm, map_pow]; exact humul)).resolve_right
    fun h0 ↦ huq (h0.symm ▸ q.zero_mem))
private lemma exists_domain_quotient_over_maxIdeal {O T : Type*} [CommRing O] [IsDomain O]
    [CommRing T] [Algebra O T] [Module.Finite O T] [NoZeroSMulDivisors O T]
    {m : Ideal T} (hm : m.IsMaximal) :
    ∃ (q : Ideal T) (_ : q ∈ minimalPrimes T) (_ : q ≤ m),
      have _ : q.IsPrime := (‹q ∈ minimalPrimes T›).1.1
      let m' : Ideal (T ⧸ q) := m.map (Ideal.Quotient.mk q)
      IsDomain (T ⧸ q) ∧ Module.Finite O (T ⧸ q) ∧ Function.Injective (algebraMap O (T ⧸ q)) ∧
        m'.comap (Ideal.Quotient.mk q) = m ∧ m'.IsMaximal ∧
        m'.comap (algebraMap O (T ⧸ q)) = m.comap (algebraMap O T) := by
  have _ : m.IsMaximal := hm; have _ : m.IsPrime := hm.isPrime
  obtain ⟨q, hq_min, hq_le⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal T)) (J := m) bot_le
  have _ : q.IsPrime := hq_min.1.1; let m' : Ideal (T ⧸ q) := m.map (Ideal.Quotient.mk q)
  have hm'_comap : m'.comap (Ideal.Quotient.mk q) = m :=
    (Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective m).trans <|
      sup_eq_left.mpr fun _ ht ↦ hq_le (Ideal.Quotient.eq_zero_iff_mem.mp ht)
  refine ⟨q, hq_min, hq_le, Ideal.Quotient.isDomain q,
    .of_surjective (Ideal.Quotient.mkₐ O q).toLinearMap Ideal.Quotient.mk_surjective,
    (injective_iff_map_eq_zero _).mpr fun a ha ↦ Ideal.mem_bot.mp <|
      comap_algebraMap_eq_bot_of_minimalPrime (O := O) hq_min ▸
        (Ideal.Quotient.eq_zero_iff_mem.mp ha : algebraMap O T a ∈ q), hm'_comap,
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (by simpa [Ideal.mk_ker] using hq_le),
    Ideal.ext fun a ↦ by
      change Ideal.Quotient.mk q (algebraMap O T a) ∈ m' ↔ algebraMap O T a ∈ m
      rw [← Ideal.mem_comap, hm'_comap]⟩
/-- **Deligne--Serre / Ash--Stevens Integral-Domain Eigencharacter Lifting Theorem**
(Deligne--Serre 1974; Ash--Stevens 1986; CHT §3.3): every maximal ideal `m_f` of `HeckeImage ρ`
lifts through a minimal prime `q ≤ m_f` to a finite integral domain `O' = HeckeImage ρ ⧸ q`
containing `O`, a maximal ideal `m'` over `m_f ∩ O`, and an `O`-flat integral-domain eigencharacter
`χ : H →ₐ[O] O'` (characteristic zero when `CharZero O`) factoring through `HeckeImage ρ`. -/
theorem deligneSerre_eigenform_lift_of_maximalIdeal {O H M : Type u} [CommRing O] [IsDomain O]
    [IsNoetherianRing O] [CommRing H] [Algebra O H] [AddCommGroup M] [Module O M]
    [Module.Free O M] [Module.Finite O M] (ρ : H →ₐ[O] Module.End O M)
    (m_f : Ideal (HeckeImage ρ)) (hmf : m_f.IsMaximal) :
    ∃ (q : Ideal (HeckeImage ρ)) (_ : q ∈ minimalPrimes (HeckeImage ρ)) (_ : q ≤ m_f),
      let O' := HeckeImage ρ ⧸ q
      have _ : q.IsPrime := (‹q ∈ minimalPrimes (HeckeImage ρ)›).1.1
      let m' : Ideal O' := m_f.map (Ideal.Quotient.mk q)
      let χ : H →ₐ[O] O' :=
        (Ideal.Quotient.mkₐ O q).comp (Ideal.Quotient.mkₐ O (RingHom.ker ρ.toRingHom))
      IsDomain O' ∧ Module.Finite O O' ∧ Function.Injective (algebraMap O O') ∧
        m'.IsMaximal ∧ m'.comap (algebraMap O O') = m_f.comap (algebraMap O (HeckeImage ρ)) ∧
        (∀ h : H, χ h ∈ m' ↔ Ideal.Quotient.mk (RingHom.ker ρ.toRingHom) h ∈ m_f) := by
  let ι := heckeImageEmbed ρ
  have hι_inj : Function.Injective ι := (injective_iff_map_eq_zero _).mpr fun t ht ↦ by
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective t; exact Ideal.Quotient.eq_zero_iff_mem.mpr ht
  have _ : Module.Finite O (HeckeImage ρ) := .of_injective ι.toLinearMap hι_inj
  have _ : NoZeroSMulDivisors O (HeckeImage ρ) := ⟨fun {a} {t} hat ↦ by
    by_contra! hne; exact hne.2 <| hι_inj <| by
      rw [map_zero]; ext m; exact (smul_eq_zero.mp (show a • ι t m = 0 by
        change (a • ι t) m = 0; rw [← map_smul, hat, map_zero]; rfl)).resolve_left hne.1⟩
  obtain ⟨q, hq_min, hq_le, hdomO', hfinO', hinjO', hm'_comap, hm'_max, hm'_over⟩ :=
    exists_domain_quotient_over_maxIdeal (O := O) hmf
  exact ⟨q, hq_min, hq_le, hdomO', hfinO', hinjO', hm'_max, hm'_over, fun h ↦ by
    change Ideal.Quotient.mk q (Ideal.Quotient.mk (RingHom.ker ρ.toRingHom) h) ∈
      m_f.map (Ideal.Quotient.mk q) ↔ Ideal.Quotient.mk (RingHom.ker ρ.toRingHom) h ∈ m_f
    rw [← Ideal.mem_comap, hm'_comap]⟩
/-- **Weight-Change Congruence Transfer via Residual Module Surjection** (CHT §3.3; BLGGT §4.1):
an `H`-equivariant surjection `M₂ / m M₂ ↠ M₁ / m M₁` transfers every weight-`λ₁` eigencharacter
`χ₁ : H →ₐ[O] O` to a congruent `O`-flat weight-`λ₂` eigencharacter over a finite domain
`O'` containing `O` (characteristic zero when `CharZero O`). -/
theorem weightChange_congruence_transfer_of_residual_surj {O H M₁ M₂ : Type u} [CommRing O]
    [IsDomain O] [IsLocalRing O] [IsNoetherianRing O] [CommRing H] [Algebra O H]
    [AddCommGroup M₁] [Module O M₁] [Module.Free O M₁] [Module.Finite O M₁]
    [AddCommGroup M₂] [Module O M₂] [Module.Free O M₂] [Module.Finite O M₂]
    (ρ₁ : H →ₐ[O] Module.End O M₁) (ρ₂ : H →ₐ[O] Module.End O M₂)
    (ψ : (M₂ ⧸ (IsLocalRing.maximalIdeal O • ⊤ : Submodule O M₂)) →ₗ[O]
      (M₁ ⧸ (IsLocalRing.maximalIdeal O • ⊤ : Submodule O M₁)))
    (hψ_surj : Function.Surjective ψ)
    (hψ_hecke : ∀ (h : H) (x : M₂) (y : M₁), ψ (Submodule.mkQ _ x) = Submodule.mkQ _ y →
      ψ (Submodule.mkQ _ (ρ₂ h x)) = Submodule.mkQ _ (ρ₁ h y))
    (χ₁ : H →ₐ[O] O) (hχ₁_fac : ∀ h : H, ρ₁ h = 0 → χ₁ h = 0) :
    HasCongruentEigenformLift ρ₂ χ₁ := by
  have hker_sub (h : H) (hρ₂ : ρ₂ h = 0) : residue O (χ₁ h) = 0 := by
    let b₁ := Module.finBasis O M₁; let Pchar := (LinearMap.toMatrix b₁ b₁ (ρ₁ h)).charpoly
    have hP_eval : Polynomial.aeval (χ₁ h) Pchar = 0 := by
      have h0 := hχ₁_fac (Polynomial.aeval h Pchar) <| (LinearMap.toMatrixAlgEquiv b₁).injective <|
        by rw [map_zero, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]
           exact Matrix.aeval_self_charpoly _
      rwa [← Polynomial.aeval_algHom_apply] at h0
    have hmat0 : (LinearMap.toMatrix b₁ b₁ (ρ₁ h)).map (residue O) = 0 := Matrix.ext fun i j ↦ by
      obtain ⟨z, hz⟩ := hψ_surj (Submodule.mkQ _ (b₁ j))
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      have hρ₁_mod := (hψ_hecke h x (b₁ j) hz).symm
      rw [hρ₂, LinearMap.zero_apply, map_zero, map_zero] at hρ₁_mod
      rw [Matrix.map_apply, Matrix.zero_apply, ← RingHom.mem_ker, IsLocalRing.ker_residue,
        LinearMap.toMatrix_apply]
      exact Submodule.smul_induction_on ((Submodule.Quotient.mk_eq_zero _).mp hρ₁_mod)
        (fun a ha _ _ ↦ by simpa [Finsupp.smul_apply] using Ideal.mul_mem_right _ _ ha)
        (fun _ _ hu hv ↦ by simpa [Finsupp.add_apply] using Ideal.add_mem _ hu hv)
    apply eq_zero_of_pow_eq_zero (n := Module.finrank O M₁)
    have hev := congrArg (Polynomial.eval (residue O (χ₁ h))) (show Pchar.map (residue O) =
      X ^ Module.finrank O M₁ by rw [← Matrix.charpoly_map, hmat0, Matrix.charpoly_zero,
        Fintype.card_fin])
    rw [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_map,
      show Polynomial.eval₂ (residue O) (residue O (χ₁ h)) Pchar =
        residue O (Polynomial.aeval (χ₁ h) Pchar) by
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂ Pchar (algebraMap O O) (residue O) (χ₁ h)]
        simp [Algebra.algebraMap_self], hP_eval, map_zero] at hev
    exact hev.symm
  let φ₂ : HeckeImage ρ₂ →+* ResidueField O :=
    Ideal.Quotient.lift (RingHom.ker ρ₂.toRingHom) ((residue O).comp χ₁.toRingHom) hker_sub
  obtain ⟨q, _, _, hdomO', hfinO', hinjO', hm'_max, hm'_over, hχ₂_mem⟩ :=
    deligneSerre_eigenform_lift_of_maximalIdeal ρ₂ (RingHom.ker φ₂)
      (RingHom.ker_isMaximal_of_surjective φ₂ fun c ↦
        let ⟨a, ha⟩ := IsLocalRing.residue_surjective c
        ⟨Ideal.Quotient.mk _ (algebraMap O H a), by
          change residue O (χ₁ (algebraMap O H a)) = c; simp [χ₁.commutes, ha]⟩)
  let χ₂ := (Ideal.Quotient.mkₐ O q).comp (Ideal.Quotient.mkₐ O (RingHom.ker ρ₂.toRingHom))
  exact ⟨HeckeImage ρ₂ ⧸ q, inferInstance, hdomO', inferInstance, hfinO',
    (RingHom.ker φ₂).map (Ideal.Quotient.mk q), χ₂, hinjO', hm'_max,
    hm'_over.trans (Ideal.ext fun a ↦ by
      change residue O (χ₁ (algebraMap O H a)) = 0 ↔ _
      rw [χ₁.commutes, Algebra.algebraMap_self, RingHom.id_apply, ← RingHom.mem_ker,
        IsLocalRing.ker_residue]),
    fun h h0 ↦ by
      change Ideal.Quotient.mk q (Ideal.Quotient.mk (RingHom.ker ρ₂.toRingHom) h) = 0
      rw [(Ideal.Quotient.eq_zero_iff_mem (I := RingHom.ker ρ₂.toRingHom)).mpr h0, map_zero],
    fun h ↦ by
      rw [show χ₂ h - algebraMap O (HeckeImage ρ₂ ⧸ q) (χ₁ h) = χ₂ (h - algebraMap O H (χ₁ h)) by
        rw [map_sub, χ₂.commutes], hχ₂_mem]
      change residue O (χ₁ (h - algebraMap O H (χ₁ h))) = 0; simp [χ₁.commutes]⟩
/-- **Definite Unitary Weight-Change Congruence via Residual Weight-Lattice Isomorphism**
(CHT §3.3; BLGGT §4.1): Hecke-equivariantly isomorphic mod-`m` weight lattices `W₂ / m W₂ ≃
W₁ / m W₁` on a finite double-coset space `X` transfer weight-`λ₁` eigencharacters to congruent
`O`-flat weight-`λ₂` eigencharacters over a finite domain `O'` containing `O`. -/
theorem weightChange_congruence_transfer_of_residualWeightEquiv {O H X W₁ W₂ : Type u}
    [CommRing O] [IsDomain O] [IsLocalRing O] [IsNoetherianRing O] [CommRing H] [Algebra O H]
    [Finite X] [AddCommGroup W₁] [Module O W₁] [Module.Free O W₁] [Module.Finite O W₁]
    [AddCommGroup W₂] [Module O W₂] [Module.Free O W₂] [Module.Finite O W₂]
    (ρ₁ : H →ₐ[O] Module.End O (DefiniteAlgebraicForms X W₁))
    (ρ₂ : H →ₐ[O] Module.End O (DefiniteAlgebraicForms X W₂))
    (eW : (W₂ ⧸ (IsLocalRing.maximalIdeal O • ⊤ : Submodule O W₂)) ≃ₗ[O]
      (W₁ ⧸ (IsLocalRing.maximalIdeal O • ⊤ : Submodule O W₁)))
    (hHecke : ∀ (h : H) (f₂ : DefiniteAlgebraicForms X W₂) (f₁ : DefiniteAlgebraicForms X W₁),
      (∀ x : X, eW (Submodule.mkQ _ (f₂ x)) = Submodule.mkQ _ (f₁ x)) →
        ∀ x : X, eW (Submodule.mkQ _ (ρ₂ h f₂ x)) = Submodule.mkQ _ (ρ₁ h f₁ x))
    (χ₁ : H →ₐ[O] O) (hχ₁_fac : ∀ h : H, ρ₁ h = 0 → χ₁ h = 0) :
    HasCongruentEigenformLift ρ₂ χ₁ := by
  let _ : Fintype X := Fintype.ofFinite X
  let e₁ := definiteAlgebraicFormsModIdealEquiv (IsLocalRing.maximalIdeal O) X W₁
  let ψEquiv := ((definiteAlgebraicFormsModIdealEquiv (IsLocalRing.maximalIdeal O) X W₂).trans
    (LinearEquiv.piCongrRight fun _ ↦ eW)).trans e₁.symm
  have heq₂ g y : e₁ (ψEquiv.toLinearMap (Submodule.mkQ _ g)) y = eW (Submodule.mkQ _ (g y)) := by
    change e₁ (e₁.symm _) _ = _; rw [e₁.apply_symm_apply]; rfl
  exact weightChange_congruence_transfer_of_residual_surj ρ₁ ρ₂ ψEquiv.toLinearMap ψEquiv.surjective
    (fun h f₂ f₁ hEq ↦ e₁.injective <| funext fun x ↦ by
      rw [heq₂]; exact hHecke h f₂ f₁ (fun y ↦ by
        have := congrFun (congrArg e₁ hEq) y; rwa [heq₂] at this) x) χ₁ hχ₁_fac
end DefiniteFormsAndDeligneSerre
/-! ### 2. Characteristic-Free Brauer--Nesbitt and Residual Polarized Congruence Rigidity -/
section ResidualPolarizedDeterminant
private lemma coeff_one_prod_pow_one {K ι : Type*} [CommRing K] (s : Finset ι)
    (P : ι → K[X]) (a : ι → ℕ) (h0 : ∀ i ∈ s, (P i).coeff 0 = 1) :
    (∏ i ∈ s, P i ^ a i).coeff 0 = 1 ∧
      (∏ i ∈ s, P i ^ a i).coeff 1 = ∑ i ∈ s, (a i : K) * (P i).coeff 1 := by
  classical
  have hmul (Q R : K[X]) (hQ : Q.coeff 0 = 1) (hR : R.coeff 0 = 1) :
      (Q * R).coeff 0 = 1 ∧ (Q * R).coeff 1 = Q.coeff 1 + R.coeff 1 :=
    ⟨by rw [Polynomial.mul_coeff_zero, hQ, hR, mul_one], by
      rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons]
      simp [hQ, hR, add_comm]⟩
  have hpow (Q : K[X]) (m : ℕ) (hQ : Q.coeff 0 = 1) :
      (Q ^ m).coeff 0 = 1 ∧ (Q ^ m).coeff 1 = (m : K) * Q.coeff 1 := by
    induction m with
    | zero => simp [Polynomial.coeff_one]
    | succ m ih =>
      have ⟨h0', h1'⟩ := hmul _ _ ih.1 hQ
      exact ⟨by rwa [pow_succ], by rw [pow_succ, h1', ih.2, Nat.cast_succ, add_mul, one_mul]⟩
  induction s using Finset.induction with
  | empty => simp [Polynomial.coeff_one]
  | @insert x s hx ih =>
    have ⟨hs0, hs1⟩ := ih fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have ⟨hx0, hx1⟩ := hpow (P x) (a x) (h0 x (Finset.mem_insert_self x s))
    have ⟨h0', h1'⟩ := hmul _ _ hx0 hs0
    rw [Finset.prod_insert hx, Finset.sum_insert hx]; exact ⟨h0', by rw [h1', hx1, hs1]⟩
private lemma nonempty_linearEquiv_of_charpolyRev_eq {G K : Type*} {M N : Type v} [Group G]
    [Field K] [IsAlgClosed K] [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M] [FiniteDimensional K M]
    [IsSemisimpleModule (MonoidAlgebra K G) M] [AddCommGroup N] [Module K N]
    [Module (MonoidAlgebra K G) N] [IsScalarTower K (MonoidAlgebra K G) N]
    [FiniteDimensional K N] [IsSemisimpleModule (MonoidAlgebra K G) N]
    (hchar : ∀ g : G,
      (Algebra.lsmul K K M (MonoidAlgebra.single g (1 : K))).projectiveCharpolyRev =
        (Algebra.lsmul K K N (MonoidAlgebra.single g (1 : K))).projectiveCharpolyRev) :
    Nonempty (M ≃ₗ[MonoidAlgebra K G] N) := by
  classical
  let A := MonoidAlgebra K G
  have _ : Module.Finite A M := .of_restrictScalars_finite K A M
  have _ : Module.Finite A N := .of_restrictScalars_finite K A N
  obtain ⟨n₁, P₁, eP₁, hP₁⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp A M
  obtain ⟨n₂, P₂, eP₂, hP₂⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp A N
  let _ i : IsSimpleModule A (P₁ i) := hP₁ i; let _ j : IsSimpleModule A (P₂ j) := hP₂ j
  let _ i : FiniteDimensional K (P₁ i) :=
    .of_injective ((P₁ i).subtype.restrictScalars K) Subtype.val_injective
  let _ j : FiniteDimensional K (P₂ j) :=
    .of_injective ((P₂ j).subtype.restrictScalars K) Subtype.val_injective
  let eM := eP₁.trans DFinsupp.linearEquivFunOnFintype
  let eN := eP₂.trans DFinsupp.linearEquivFunOnFintype
  let R : Fin n₁ ⊕ Fin n₂ → Submodule A (M × N) :=
    Sum.elim (fun i ↦ (P₁ i).map (LinearMap.inl A M N)) (fun j ↦ (P₂ j).map (LinearMap.inr A M N))
  have eInl i := Submodule.equivMapOfInjective (LinearMap.inl A M N) LinearMap.inl_injective (P₁ i)
  have eInr j := Submodule.equivMapOfInjective (LinearMap.inr A M N) LinearMap.inr_injective (P₂ j)
  let _ (x : Fin n₁ ⊕ Fin n₂) : IsSimpleModule A (R x) := Sum.casesOn x
    (fun i ↦ IsSimpleModule.congr (eInl i).symm) (fun j ↦ IsSimpleModule.congr (eInr j).symm)
  let _ (x : Fin n₁ ⊕ Fin n₂) : FiniteDimensional K (R x) :=
    .of_injective ((R x).subtype.restrictScalars K) Subtype.val_injective
  let clsSet : Setoid (Fin n₁ ⊕ Fin n₂) := ⟨fun x y ↦ Nonempty (R x ≃ₗ[A] R y),
    ⟨fun _ ↦ ⟨LinearEquiv.refl A _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩⟩
  let Cls := Quotient clsSet; let S (c : Cls) : Submodule A (M × N) := R (Quotient.out c)
  let polyS (c : Cls) (g : G) : K[X] := LinearMap.projectiveCharpolyRev (R := K) (M := S c)
    (Algebra.lsmul K K (S c) (MonoidAlgebra.single g (1 : K)))
  let trS (c : Cls) (g : G) : K :=
    LinearMap.trace K (S c) (Algebra.lsmul K K (S c) (MonoidAlgebra.single g (1 : K)))
  let m₁ (c : Cls) : ℕ := (Finset.univ.filter fun i : Fin n₁ ↦ (⟦Sum.inl i⟧ : Cls) = c).card
  let m₂ (c : Cls) : ℕ := (Finset.univ.filter fun j : Fin n₂ ↦ (⟦Sum.inr j⟧ : Cls) = c).card
  have hfactor : ∀ {U : Type v} [AddCommGroup U] [Module K U] [Module A U] [IsScalarTower K A U]
      [FiniteDimensional K U] {k : ℕ} {P : Fin k → Submodule A U} [∀ i, FiniteDimensional K (P i)],
      (U ≃ₗ[A] (∀ i, P i)) → ∀ (emb : Fin k → Fin n₁ ⊕ Fin n₂),
      (∀ i, Nonempty (P i ≃ₗ[A] R (emb i))) → ∀ g : G,
      (Algebra.lsmul K K U (MonoidAlgebra.single g (1 : K))).projectiveCharpolyRev =
        ∏ c : Cls, polyS c g ^ (Finset.univ.filter fun i : Fin k ↦ (⟦emb i⟧ : Cls) = c).card := by
    intro U _ _ _ _ _ k P _ eMod emb hemb g
    rw [LinearMap.projectiveCharpolyRev_eq_reverse_charpoly,
      ← LinearEquiv.charpoly_conj (eMod.restrictScalars K),
      show (eMod.restrictScalars K).conj (Algebra.lsmul K K U (MonoidAlgebra.single g (1 : K))) =
          LinearMap.piMap fun i ↦ Algebra.lsmul K K (P i) (MonoidAlgebra.single g (1 : K)) from
        LinearMap.ext fun v ↦ funext fun i ↦ by
          change eMod (MonoidAlgebra.single g (1 : K) • eMod.symm v) i = _
          rw [map_smul, eMod.apply_symm_apply]; rfl,
      ← LinearMap.projectiveCharpolyRev_eq_reverse_charpoly, LinearMap.projectiveCharpolyRev_piMap,
      ← Finset.prod_fiberwise_of_maps_to (g := fun i : Fin k ↦ (⟦emb i⟧ : Cls))
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.prod_congr rfl fun c _ ↦ by
      rw [Finset.prod_congr rfl fun i hi ↦ show (Algebra.lsmul K K (P i)
            (MonoidAlgebra.single g (1 : K))).projectiveCharpolyRev = polyS c g from by
          obtain ⟨e1⟩ := hemb i; obtain ⟨e2⟩ := Quotient.exact (by
            simpa using (Finset.mem_filter.mp hi).2 : (⟦emb i⟧ : Cls) = ⟦Quotient.out c⟧)
          dsimp only [polyS]; rw [LinearMap.projectiveCharpolyRev_eq_reverse_charpoly,
            LinearMap.projectiveCharpolyRev_eq_reverse_charpoly,
            ← LinearEquiv.charpoly_conj ((e1.trans e2).restrictScalars K)]
          congr 2; exact LinearMap.ext fun _ ↦ by simp [LinearEquiv.conj_apply]; rfl,
        Finset.prod_const]
  have htr_indep (w : Cls → K) (hw : ∀ g : G, ∑ c : Cls, w c * trS c g = 0) : w = 0 :=
    funext fun c₀ ↦ by
      have hA (x : A) : ∑ c : Cls, w c * LinearMap.trace K (S c) (Algebra.lsmul K K (S c) x) = 0 :=
        x.induction_linear (by simp)
          (fun _ _ h1 h2 ↦ by simp [map_add, mul_add, Finset.sum_add_distrib, h1, h2])
          fun g r ↦ by
            simp_rw [show MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : K) by
              simp [MonoidAlgebra.smul_single], map_smul, smul_eq_mul, mul_left_comm (w _) r,
              ← Finset.mul_sum]; rw [show ∑ c : Cls, w c * _ = 0 from hw g, mul_zero]
      have _ : Module.Finite (Module.End A (M × N)) (M × N) := .of_restrictScalars_finite K _ _
      obtain ⟨e₀, he₀⟩ := IsSemisimpleModule.exists_forall_smul_eq_ite (R := A) (M := M × N) (S c₀)
      have _ : Nontrivial (S c₀) := IsSimpleModule.nontrivial A _
      let b₀ := Module.finBasis K (S c₀); let i₀ : Fin (Module.finrank K (S c₀)) :=
        ⟨0, Module.finrank_pos⟩
      let r1K : Module.End K (S c₀) := ⟨⟨fun v ↦ b₀.repr v i₀ • b₀ i₀,
        fun _ _ ↦ by simp [add_smul]⟩, fun _ _ ↦ by simp [smul_smul]⟩
      obtain ⟨b₁, hb₁⟩ := Algebra.lsmul_surjective_of_forall_end_eq_smul (K := K) (R := A)
        (M := S c₀) (fun φ ↦ ⟨TauCeti.endAlgEquivSelfOfIsSimpleModule φ,
          fun v ↦ (TauCeti.endAlgEquivSelfOfIsSimpleModule_smul φ v).symm⟩) r1K
      have hact (c : Cls) : Algebra.lsmul K K (S c) (b₁ * e₀) =
          if h : c = c₀ then h ▸ r1K else 0 := LinearMap.ext fun v ↦ by
        have he := he₀ (S c) inferInstance v.1 v.2
        by_cases h : c = c₀
        · subst h; simp only [↓reduceDIte]; change (b₁ * e₀) • v = r1K v
          rw [mul_smul, show e₀ • v = v from Subtype.ext
            (by simpa [Nonempty.intro (LinearEquiv.refl A _)] using he)]
          exact LinearMap.congr_fun hb₁ v
        · have hne : ¬ Nonempty (S c ≃ₗ[A] S c₀) := fun ⟨e⟩ ↦ h <| (Quotient.out_eq c).symm.trans <|
            (Quotient.sound (⟨e⟩ : clsSet.r _ _)).trans (Quotient.out_eq c₀)
          simp only [h, ↓reduceDIte]; change (b₁ * e₀) • v = 0
          rw [mul_smul, show e₀ • v = 0 from Subtype.ext (by simpa [hne] using he), smul_zero]
      have hval := hA (b₁ * e₀)
      rw [Finset.sum_eq_single c₀ (fun c _ hc ↦ by simp [hact c, hc]) (by simp), hact c₀] at hval
      simp only [↓reduceDIte] at hval
      rw [LinearMap.trace_eq_matrix_trace K b₀, Matrix.trace, Finset.sum_eq_single i₀
        (fun _ _ hi ↦ by simp [LinearMap.toMatrix_apply, r1K, hi]) (by simp)] at hval
      simpa [LinearMap.toMatrix_apply, r1K] using hval
  have hm_eq : m₁ = m₂ := by
    suffices hsum : ∀ B : ℕ, ∀ a b : Cls → ℕ, (∑ c : Cls, (a c + b c)) ≤ B →
        (∀ g : G, ∏ c : Cls, polyS c g ^ a c = ∏ c : Cls, polyS c g ^ b c) → a = b from
      hsum _ m₁ m₂ le_rfl fun g ↦ (hfactor eM Sum.inl (fun i ↦ ⟨eInl i⟩) g).symm.trans
        ((hchar g).trans (hfactor eN Sum.inr (fun j ↦ ⟨eInr j⟩) g))
    intro B; induction B using Nat.strong_induction_on with | ind B ih =>
      intro a b hB hprod
      by_cases hcast : ∀ c : Cls, (a c : K) = (b c : K)
      · let p := ringChar K
        rcases CharP.char_is_prime_or_zero K p with hp | h0
        · have _ : Fact p.Prime := ⟨hp⟩; have _ : ExpChar K[X] p := ExpChar.prime hp
          have hmod_le (x y : ℕ) (hxy : x ≤ y) (h : (x : K) = (y : K)) : x % p = y % p :=
            let ⟨k, hk⟩ := (CharP.cast_eq_zero_iff K p (y - x)).mp
              (by rw [Nat.cast_sub hxy, h, sub_self])
            (show y = x + p * k by omega) ▸ (Nat.add_mul_mod_self_left _ _ _).symm
          have hmod (c : Cls) : a c % p = b c % p := (le_total (a c) (b c)).elim
            (fun h ↦ hmod_le _ _ h (hcast c)) (fun h ↦ (hmod_le _ _ h (hcast c).symm).symm)
          rcases eq_or_ne (∑ c : Cls, (a c / p + b c / p)) 0 with h0 | hpos
          · funext c; have hc := Nat.eq_zero_of_add_eq_zero ((Finset.sum_eq_zero_iff.mp h0) c
              (Finset.mem_univ c))
            rw [← Nat.div_add_mod (a c) p, ← Nat.div_add_mod (b c) p, hc.1, hc.2, hmod c]
          · have hprod'' (g : G) : ∏ c : Cls, polyS c g ^ (a c / p) =
                ∏ c : Cls, polyS c g ^ (b c / p) := frobenius_inj K[X] p <| by
              change (∏ c, polyS c g ^ (a c / p)) ^ p = (∏ c, polyS c g ^ (b c / p)) ^ p
              refine mul_right_cancel₀ (b := ∏ c : Cls, polyS c g ^ (a c % p))
                (Finset.prod_ne_zero_iff.mpr fun c _ ↦ pow_ne_zero _ fun h0 ↦ zero_ne_one <| by
                  have hc0 : (polyS c g).coeff 0 = 1 :=
                    LinearMap.coeff_projectiveCharpolyRev_zero _
                  rwa [h0, Polynomial.coeff_zero] at hc0) ?_
              simp_rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
              exact (Finset.prod_congr rfl fun c _ ↦ by
                  rw [← pow_mul, mul_comm _ p, ← pow_add, Nat.div_add_mod]).trans <|
                (hprod g).trans <| Finset.prod_congr rfl fun c _ ↦ by
                  rw [← pow_mul, mul_comm _ p, hmod c, ← pow_add, Nat.div_add_mod]
            have hlt : ∑ c : Cls, (a c / p + b c / p) < B := by
              have hle : p * ∑ c : Cls, (a c / p + b c / p) ≤ ∑ c : Cls, (a c + b c) := by
                rw [Finset.mul_sum]; exact Finset.sum_le_sum fun c _ ↦ by
                  rw [mul_add]; exact add_le_add (Nat.mul_div_le _ _) (Nat.mul_div_le _ _)
              have := hp.two_le; have := Nat.pos_of_ne_zero hpos; nlinarith
            have hdiv_eq := ih _ hlt (fun c ↦ a c / p) (fun c ↦ b c / p) le_rfl hprod''
            funext c; rw [← Nat.div_add_mod (a c) p, ← Nat.div_add_mod (b c) p,
              congrFun hdiv_eq c, hmod c]
        · have _ : CharP K 0 := h0 ▸ ringChar.charP K
          have _ : CharZero K := CharP.charP_to_charZero K
          exact funext fun c ↦ Nat.cast_injective (hcast c)
      · exfalso; push Not at hcast; obtain ⟨c₀, hc₀⟩ := hcast
        refine hc₀ <| sub_eq_zero.mp <| congrFun (htr_indep (fun c ↦ (a c : K) - (b c : K))
          fun g ↦ ?_) c₀
        have hc1 := congrArg (fun P : K[X] ↦ P.coeff 1) (hprod g)
        rw [(coeff_one_prod_pow_one _ _ a fun _ _ ↦ LinearMap.coeff_projectiveCharpolyRev_zero _).2,
          (coeff_one_prod_pow_one _ _ b fun _ _ ↦ LinearMap.coeff_projectiveCharpolyRev_zero _).2]
          at hc1
        change ∑ c : Cls, (a c : K) * (polyS c g).coeff 1 =
          ∑ c : Cls, (b c : K) * (polyS c g).coeff 1 at hc1
        have h1p (c : Cls) : (polyS c g).coeff 1 = -trS c g := by
          let b := Module.finBasis K (S c); dsimp only [polyS, trS]
          rw [LinearMap.projectiveCharpolyRev_eq_charpolyRev b, LinearMap.trace_eq_matrix_trace K b]
          exact neg_eq_iff_eq_neg.mp (PaperLib.trace_and_det_of_charpolyRev _).2.2.1
        have htr_eq : ∑ c : Cls, (a c : K) * trS c g = ∑ c : Cls, (b c : K) * trS c g := by
          simpa only [h1p, mul_neg, Finset.sum_neg_distrib, neg_neg] using congrArg Neg.neg hc1
        simp_rw [sub_mul, Finset.sum_sub_distrib, htr_eq, sub_self]
  let f₁ (i : Fin n₁) : Cls := ⟦Sum.inl i⟧; let f₂ (j : Fin n₂) : Cls := ⟦Sum.inr j⟧
  have hfib (c : Cls) : Nonempty ({i : Fin n₁ // f₁ i = c} ≃ {j : Fin n₂ // f₂ j = c}) :=
    ⟨Fintype.equivOfCardEq <| by
      simpa [Fintype.card_subtype, m₁, m₂, f₁, f₂] using congrFun hm_eq c⟩
  let σ : Fin n₁ ≃ Fin n₂ := (Equiv.sigmaFiberEquiv f₁).symm.trans <|
    (Equiv.sigmaCongrRight fun c ↦ (hfib c).some).trans (Equiv.sigmaFiberEquiv f₂)
  have hσ_iso (i : Fin n₁) : Nonempty (P₁ i ≃ₗ[A] P₂ (σ i)) :=
    let ⟨e⟩ := Quotient.exact ((hfib (f₁ i)).some ⟨i, rfl⟩).2
    ⟨(eInl i).trans (e.symm.trans (eInr (σ i)).symm)⟩
  exact ⟨eM.trans <| (LinearEquiv.piCongrLeft' A (fun i ↦ P₁ i) σ).trans <|
    (LinearEquiv.piCongrRight fun j ↦
      (hσ_iso (σ.symm j)).some.trans (LinearEquiv.ofEq _ _ (by simp))).trans eN.symm⟩
/-- **Characteristic-Free Brauer--Nesbitt Theorem (Arbitrary Characteristic $0$ or $p > 0$)**
(Brauer--Nesbitt 1941; Serre; CHT §3): over ANY algebraically closed field `K`, two semisimple
representations `ρ₁, ρ₂ : G →* GL (Fin n) K` with identical reversed characteristic polynomials
are isomorphic (`Equiv` and `GL_n(K)`-conjugate). -/
theorem brauerNesbitt_equiv_of_charpolyRev_eq {G K : Type*} [Group G] [Field K] [IsAlgClosed K]
    {n : ℕ} {ρ₁ ρ₂ : G →* GL (Fin n) K}
    (hss₁ : (matrixToLinRep ρ₁).IsSemisimpleRepresentation)
    (hss₂ : (matrixToLinRep ρ₂).IsSemisimpleRepresentation)
    (hchar : ∀ g : G, (ρ₁ g).val.charpolyRev = (ρ₂ g).val.charpolyRev) :
    Nonempty ((matrixToLinRep ρ₁).Equiv (matrixToLinRep ρ₂)) ∧
      ∃ P : GL (Fin n) K, ∀ g : G, ρ₂ g = P * ρ₁ g * P⁻¹ := by
  have _ : IsSemisimpleModule (MonoidAlgebra K G) (matrixToLinRep ρ₁).asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp hss₁
  have _ : IsSemisimpleModule (MonoidAlgebra K G) (matrixToLinRep ρ₂).asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp hss₂
  have hrev (ρ : G →* GL (Fin n) K) (g : G) :
      (Algebra.lsmul K K (matrixToLinRep ρ).asModule
        (MonoidAlgebra.single g (1 : K))).projectiveCharpolyRev = (ρ g).val.charpolyRev := by
    rw [← (PaperLib.projectiveCharpolyRev_matrixToLinRep_bridge ρ g).1,
      LinearMap.projectiveCharpolyRev_eq_reverse_charpoly,
      LinearMap.projectiveCharpolyRev_eq_reverse_charpoly,
      ← show (matrixToLinRep ρ).asModuleEquiv.symm.conj (matrixToLinRep ρ g) =
          Algebra.lsmul K K (matrixToLinRep ρ).asModule (MonoidAlgebra.single g (1 : K)) from
        LinearMap.ext fun v ↦ (matrixToLinRep ρ).asModuleEquiv.injective <| by
          simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
            LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
          change (matrixToLinRep ρ g) ((matrixToLinRep ρ).asModuleEquiv v) =
            (matrixToLinRep ρ).asModuleEquiv (MonoidAlgebra.single g (1 : K) • v)
          rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul],
      LinearEquiv.charpoly_conj]
  obtain ⟨eqRep⟩ : Nonempty ((matrixToLinRep ρ₁).Equiv (matrixToLinRep ρ₂)) :=
    TauCeti.Representation.nonempty_equiv_iff.mpr <| nonempty_linearEquiv_of_charpolyRev_eq
      (M := (matrixToLinRep ρ₁).asModule) (N := (matrixToLinRep ρ₂).asModule) fun g ↦ by
        rw [hrev ρ₁ g, hrev ρ₂ g, hchar g]
  let b := Pi.basisFun K (Fin n)
  let P : GL (Fin n) K := ⟨LinearMap.toMatrix b b eqRep.toLinearEquiv.toLinearMap,
    LinearMap.toMatrix b b eqRep.toLinearEquiv.symm.toLinearMap,
    by rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe, eqRep.toLinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id],
    by rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe, eqRep.toLinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id]⟩
  refine ⟨⟨eqRep⟩, P, fun g ↦ Units.ext ?_⟩
  have hM (ρ : G →* GL (Fin n) K) : LinearMap.toMatrix b b (matrixToLinRep ρ g) = (ρ g).val :=
    Matrix.ext fun i j ↦ by simp [b, matrixToLinRep_apply, Matrix.mulVec_single]
  have hPeq : P.val * (ρ₁ g).val = (ρ₂ g).val * P.val := by
    simpa only [LinearMap.toMatrix_comp b b b, hM ρ₁, hM ρ₂] using
      congrArg (LinearMap.toMatrix b b) (eqRep.isIntertwining' g)
  simpa only [Units.val_mul, Matrix.mul_assoc, show P.val * P⁻¹.val = 1 from P.val_inv,
    Matrix.mul_one] using (congrArg (· * P⁻¹.val) hPeq).symm
/-- **Dense Frobenius Congruence Rigidity for `ContinuousCharPolyLaw`** (Chenevier 2014; BLGGT §4):
congruent reversed characteristic polynomials on a dense locus `D ⊆ G` force identical residual
`ContinuousCharPolyLaw G k n` on all of `G`. -/
theorem residual_charPolyLaw_eq_of_dense_congruence {G O k : Type*} [Group G] [TopologicalSpace G]
    [CommRing O] [TopologicalSpace O] [IsTopologicalRing O]
    [CommRing k] [TopologicalSpace k] [T2Space k]
    (q : O →+* k) (hq : Continuous q) {n : ℕ} {D : Set G} (hD : Dense D)
    {ρ₁ ρ₂ : G →* GL (Fin n) O} (hρ₁ : Continuous fun g ↦ (ρ₁ g).val)
    (hρ₂ : Continuous fun g ↦ (ρ₂ g).val)
    (hcong : ∀ g ∈ D, (ρ₁ g).val.charpolyRev.map q = (ρ₂ g).val.charpolyRev.map q) :
    (ContinuousCharPolyLaw.ofGLRep ρ₁ hρ₁).map q hq =
        (ContinuousCharPolyLaw.ofGLRep ρ₂ hρ₂).map q hq ∧
      (∀ g : G, (PaperLib.scalarExtendGLRep q ρ₁ g).val.charpolyRev =
        (PaperLib.scalarExtendGLRep q ρ₂ g).val.charpolyRev) ∧
      (∀ g : G, matrixTraceFun (PaperLib.scalarExtendGLRep q ρ₁) g =
        matrixTraceFun (PaperLib.scalarExtendGLRep q ρ₂) g) := by
  let L₁ := (ContinuousCharPolyLaw.ofGLRep ρ₁ hρ₁).map q hq
  let L₂ := (ContinuousCharPolyLaw.ofGLRep ρ₂ hρ₂).map q hq
  have hpoly (g : G) : L₁.charPoly g = L₂.charPoly g := by
    ext r; exact ((isClosed_eq (L₁.continuous_coeff r) (L₂.continuous_coeff r)).closure_eq ▸
      closure_mono fun x hx ↦ congrArg (fun P : k[X] ↦ P.coeff r) (hcong x hx)) (hD g)
  have hrev (g : G) : (PaperLib.scalarExtendGLRep q ρ₁ g).val.charpolyRev =
      (PaperLib.scalarExtendGLRep q ρ₂ g).val.charpolyRev :=
    (PaperLib.charpolyRev_scalarExtendGLRep q ρ₁ g).trans <|
      (hpoly g).trans (PaperLib.charpolyRev_scalarExtendGLRep q ρ₂ g).symm
  refine ⟨ContinuousCharPolyLaw.ext hpoly, hrev, fun g ↦ ?_⟩
  have h1 := congrArg (fun P : k[X] ↦ -P.coeff 1) (hrev g)
  rwa [(PaperLib.trace_and_det_of_charpolyRev _).2.2.1,
    (PaperLib.trace_and_det_of_charpolyRev _).2.2.1] at h1
private lemma conjCHTByGL_comp {R G : Type*} [CommRing R] [Group G] {n : ℕ}
    (g₁ g₂ : GL (Fin n) R) (r : G →* CHTGroup (Fin n) R) :
    conjCHTByGL g₁ (conjCHTByGL g₂ r) = conjCHTByGL (g₁ * g₂) r := MonoidHom.ext fun γ ↦ by
  change CHTGroup.ofGL g₁ * (CHTGroup.ofGL g₂ * r γ * (CHTGroup.ofGL g₂)⁻¹) *
    (CHTGroup.ofGL g₁)⁻¹ = CHTGroup.ofGL (g₁ * g₂) * r γ * (CHTGroup.ofGL (g₁ * g₂))⁻¹
  simp only [map_mul]; group
private lemma exists_lift_gl_of_artinLocalAlg {Λ k : Type*} [CommRing Λ] [Field k] [Algebra Λ k]
    {n : ℕ} (A : ArtinLocalAlg Λ k) (g : GL (Fin n) k) :
    ∃ gA : GL (Fin n) A.obj.left, GeneralLinearGroup.map A.augmentation.toRingHom gA = g := by
  choose Mfun hMfun using fun i j : Fin n ↦ ArtinLocalAlg.augmentation_surjective A (g.val i j)
  have hmap : A.augmentation.toRingHom.mapMatrix (Matrix.of Mfun) = g.val := Matrix.ext hMfun
  have hker := IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective
    A.augmentation.toRingHom (ArtinLocalAlg.augmentation_surjective A))
  exact ⟨Matrix.nonsingInvUnit (Matrix.of Mfun) <| IsLocalRing.notMem_maximalIdeal.mp fun hm ↦
    (Matrix.isUnit_iff_isUnit_det g.val |>.mp g.isUnit).ne_zero <| by
      rw [← hmap, ← RingHom.map_det]; exact RingHom.mem_ker.mp (hker.symm ▸ hm), Units.ext hmap⟩
/-- **Natural Isomorphism of Polarized Deformation Functors Under `GL_n(k)`-Conjugation**. -/
def polarizedDeformationFunctorIsoOfConjCHTByGL {Λ k G : Type*} [CommRing Λ] [Field k]
    [Algebra Λ k] [Group G] {n : ℕ} {r₁ r₂ : G →* CHTGroup (Fin n) k} (χ : G →* Λˣ)
    (g : GL (Fin n) k) (hg : conjCHTByGL g r₁ = r₂) :
    polarizedDeformationFunctor (Λ := Λ) r₁ χ ≅ polarizedDeformationFunctor (Λ := Λ) r₂ χ := by
  let mkHom {s₁ s₂ : G →* CHTGroup (Fin n) k} (h : GL (Fin n) k) (hh : conjCHTByGL h s₁ = s₂) :
      polarizedDeformationFunctor (Λ := Λ) s₁ χ ⟶ polarizedDeformationFunctor (Λ := Λ) s₂ χ :=
    let mkC (A : ArtinLocalAlg Λ k) (gA : GL (Fin n) A.obj.left)
        (hgA : GeneralLinearGroup.map A.augmentation.toRingHom gA = h)
        (r : PolarizedFramedLift s₁ χ A) : PolarizedFramedLift s₂ χ A :=
      ⟨conjCHTByGL gA r.hom, fun γ ↦ by
        change CHTGroup.map A.augmentation.toRingHom
          (CHTGroup.ofGL gA * r.hom γ * (CHTGroup.ofGL gA)⁻¹) = _
        rw [map_mul, map_mul, map_inv, CHTGroup.map_ofGL, hgA, r.augmentation_map γ]
        exact DFunLike.congr_fun hh γ,
       fun γ ↦ (conjCHTByGL_multiplier gA r.hom γ).trans (r.multiplier_map γ)⟩
    have hact (A : ArtinLocalAlg Λ k) (g₁ g₂ : GL (Fin n) A.obj.left)
        (hg₁ : GeneralLinearGroup.map A.augmentation.toRingHom g₁ = h)
        (hg₂ : GeneralLinearGroup.map A.augmentation.toRingHom g₂ = h)
        {r r' : PolarizedFramedLift s₁ χ A} (heq : ArePolarizedStrictlyEquivalent r r') :
        ArePolarizedStrictlyEquivalent (mkC A g₁ hg₁ r) (mkC A g₂ hg₂ r') := by
      rcases heq with ⟨u, rfl⟩
      exact ⟨⟨g₂ * u.1 * g₁⁻¹, by rw [mem_kerAugmentationGL_iff_map, map_mul, map_mul, map_inv,
        mem_kerAugmentationGL_iff_map.mp u.2, hg₁, hg₂, mul_one, mul_inv_cancel]⟩,
        PolarizedFramedLift.ext_mat fun γ ↦ by
          change (conjCHTByGL (g₂ * u.1 * g₁⁻¹) (conjCHTByGL g₁ r.hom) γ).mat =
            (conjCHTByGL g₂ (conjCHTByGL u.1 r.hom) γ).mat
          rw [conjCHTByGL_comp, conjCHTByGL_comp, inv_mul_cancel_right]⟩
    let fwd (A : ArtinLocalAlg Λ k) : PolarizedDeformation s₁ χ A → PolarizedDeformation s₂ χ A :=
      let hL := exists_lift_gl_of_artinLocalAlg A h
      Quotient.map (mkC A hL.choose hL.choose_spec) fun _ _ ↦
        hact A hL.choose hL.choose hL.choose_spec hL.choose_spec
    have hfwd A gA hgA r : fwd A (PolarizedDeformation.mk r) =
        PolarizedDeformation.mk (mkC A gA hgA r) := PolarizedDeformation.mk_eq_mk_iff.mpr <|
      hact A _ gA (exists_lift_gl_of_artinLocalAlg A h).choose_spec hgA (.refl r)
    { app := fun A ↦ TypeCat.ofHom (fwd A)
      naturality := fun A B f ↦ by
        ext x; obtain ⟨r, rfl⟩ := PolarizedDeformation.mk_surjective x
        obtain ⟨gA, hgA⟩ := exists_lift_gl_of_artinLocalAlg A h
        have hgB : GeneralLinearGroup.map B.augmentation.toRingHom
            (GeneralLinearGroup.map f.hom.left.hom.toRingHom gA) = h :=
          hgA ▸ Units.ext (Matrix.ext fun i j ↦ ArtinLocalAlg.augmentation_hom_apply f (gA.val i j))
        symm; change PolarizedDeformation.map f (fwd A (PolarizedDeformation.mk r)) =
          fwd B (PolarizedDeformation.map f (PolarizedDeformation.mk r))
        rw [hfwd A gA hgA r]
        change PolarizedDeformation.mk (PolarizedFramedLift.map f (mkC A gA hgA r)) =
          fwd B (PolarizedDeformation.mk (PolarizedFramedLift.map f r))
        rw [hfwd B _ hgB]; congr 1; exact PolarizedFramedLift.ext_mat fun γ ↦ by
          change (CHTGroup.map f.hom.left.hom.toRingHom
            (CHTGroup.ofGL gA * r.hom γ * (CHTGroup.ofGL gA)⁻¹)).mat = _
          rw [map_mul, map_mul, map_inv, CHTGroup.map_ofGL]; rfl }
  have hginv : conjCHTByGL g⁻¹ r₂ = r₁ := by
    rw [← hg, conjCHTByGL_comp, inv_mul_cancel]
    exact MonoidHom.ext fun γ ↦ by change CHTGroup.ofGL 1 * r₁ γ * (CHTGroup.ofGL 1)⁻¹ = _; simp
  have hcomp {rₐ r_b : G →* CHTGroup (Fin n) k} (h : GL (Fin n) k)
      (h1 : conjCHTByGL h rₐ = r_b) (h2 : conjCHTByGL h⁻¹ r_b = rₐ) :
      mkHom h h1 ≫ mkHom h⁻¹ h2 = 𝟙 _ := NatTrans.ext <| funext fun A ↦ by
    ext x; obtain ⟨r, rfl⟩ := PolarizedDeformation.mk_surjective x
    have hL := exists_lift_gl_of_artinLocalAlg A h; have hR := exists_lift_gl_of_artinLocalAlg A h⁻¹
    exact PolarizedDeformation.mk_eq_mk_iff.mpr ⟨⟨(hR.choose * hL.choose)⁻¹, by
      rw [mem_kerAugmentationGL_iff_map, map_inv, map_mul, hR.choose_spec, hL.choose_spec,
        inv_mul_cancel, inv_one]⟩, PolarizedFramedLift.ext_mat fun γ ↦ by
      change (conjCHTByGL (hR.choose * hL.choose)⁻¹
        (conjCHTByGL hR.choose (conjCHTByGL hL.choose r.hom)) γ).mat = (r.hom γ).mat
      rw [conjCHTByGL_comp, conjCHTByGL_comp, mul_assoc, inv_mul_cancel]
      change (CHTGroup.ofGL 1 * r.hom γ * (CHTGroup.ofGL 1)⁻¹).mat = _; simp⟩
  exact { hom := mkHom g hg, inv := mkHom g⁻¹ hginv,
          hom_inv_id := hcomp g hg hginv, inv_hom_id := hcomp g⁻¹ hginv (by simpa using hg) }
/-- **Residual Polarized Representation & Determinant Preservation Across Weight Change**:
dense mod-`ker q` Frobenius congruence forces identical residual `ContinuousCharPolyLaw`, identical
`chtSign`, global residual multiplier, `GL_n(k)`-conjugate residual `CHTGroup`-extensions, and
naturally isomorphic `polarizedDeformationFunctor`. -/
theorem residual_polarized_cht_congruence_bridge {G O k : Type*} [Group G] [TopologicalSpace G]
    [CommRing O] [TopologicalSpace O] [IsTopologicalRing O]
    [Field k] [IsAlgClosed k] [Algebra O k] [TopologicalSpace k] [T2Space k]
    (hq : Continuous (algebraMap O k)) {n : ℕ} [NeZero n]
    {H : Subgroup G} (hH : H.index = 2) {c : G} (hc : c ∉ H) (ν₀ : G →* kˣ) (χ : G →* Oˣ)
    {D : Set H} (hD : Dense D)
    {r₁ r₂ : G →* CHTGroup (Fin n) O} (hr₁ : IsCHTExtension H r₁) (hr₂ : IsCHTExtension H r₂)
    (hcont₁ : Continuous fun σ : H ↦ ((r₁ σ.1).mat : Matrix (Fin n) (Fin n) O))
    (hcont₂ : Continuous fun σ : H ↦ ((r₂ σ.1).mat : Matrix (Fin n) (Fin n) O))
    (hν₁ : ∀ σ : H, CHTGroup.multiplier (CHTGroup.map (algebraMap O k) (r₁ σ.1)) = ν₀ σ.1)
    (hν₂ : ∀ σ : H, CHTGroup.multiplier (CHTGroup.map (algebraMap O k) (r₂ σ.1)) = ν₀ σ.1)
    (hcong : ∀ σ ∈ D,
      ((r₁ σ.1).mat : Matrix (Fin n) (Fin n) O).charpolyRev.map (algebraMap O k) =
        ((r₂ σ.1).mat : Matrix (Fin n) (Fin n) O).charpolyRev.map (algebraMap O k))
    (hirr₁ : (matrixToLinRep (restrictEvenGLHom ((CHTGroup.map (algebraMap O k)).comp r₁)
      fun σ ↦ (CHTGroup.map_parity _ _).trans
        (((isCHTExtension_iff hH hc r₁).mp hr₁).1 σ.1 σ.2))).IsIrreducible)
    (hss₂ : (matrixToLinRep (restrictEvenGLHom ((CHTGroup.map (algebraMap O k)).comp r₂)
      fun σ ↦ (CHTGroup.map_parity _ _).trans
        (((isCHTExtension_iff hH hc r₂).mp hr₂).1 σ.1 σ.2))).IsSemisimpleRepresentation) :
    let q := algebraMap O k; let bar_r₁ := (CHTGroup.map q).comp r₁
    let bar_r₂ := (CHTGroup.map q).comp r₂
    let ρ₁ := restrictEvenGLHom r₁ fun σ ↦ ((isCHTExtension_iff hH hc r₁).mp hr₁).1 σ.1 σ.2
    let ρ₂ := restrictEvenGLHom r₂ fun σ ↦ ((isCHTExtension_iff hH hc r₂).mp hr₂).1 σ.1 σ.2
    (ContinuousCharPolyLaw.ofGLRep ρ₁ hcont₁).map q hq =
        (ContinuousCharPolyLaw.ofGLRep ρ₂ hcont₂).map q hq ∧
      chtSign c ν₀ bar_r₁ = chtSign c ν₀ bar_r₂ ∧
      CHTGroup.multiplier.comp bar_r₁ = CHTGroup.multiplier.comp bar_r₂ ∧
      (∃ g : GL (Fin n) k, conjCHTByGL g bar_r₁ = bar_r₂) ∧
      Nonempty (polarizedDeformationFunctor (Λ := O) bar_r₁ χ ≅
        polarizedDeformationFunctor (Λ := O) bar_r₂ χ) := by
  intro q bar_r₁ bar_r₂ ρ₁ ρ₂
  have hlaw := residual_charPolyLaw_eq_of_dense_congruence (ρ₁ := ρ₁) (ρ₂ := ρ₂)
    q hq hD hcont₁ hcont₂ hcong
  have hbar_ext {r : G →* CHTGroup (Fin n) O} (hr : IsCHTExtension H r) :
      IsCHTExtension H ((CHTGroup.map q).comp r) := Subgroup.ext fun γ ↦ by
    rw [mem_evenSubgroup_iff, MonoidHom.comp_apply, CHTGroup.map_parity,
      ← mem_evenSubgroup_iff (r₀ := r), show evenSubgroup r = H from hr]
  have hpar₁ (σ : H) : (bar_r₁ σ.1).parity = false :=
    (CHTGroup.map_parity _ _).trans (((isCHTExtension_iff hH hc r₁).mp hr₁).1 σ.1 σ.2)
  have hpar₂ (σ : H) : (bar_r₂ σ.1).parity = false :=
    (CHTGroup.map_parity _ _).trans (((isCHTExtension_iff hH hc r₂).mp hr₂).1 σ.1 σ.2)
  have hss₁ : (matrixToLinRep (restrictEvenGLHom bar_r₁ hpar₁)).IsSemisimpleRepresentation :=
    let _ : IsSimpleOrder (Subrepresentation (matrixToLinRep (restrictEvenGLHom bar_r₁ hpar₁))) :=
      hirr₁
    inferInstance
  obtain ⟨⟨eqRep⟩, P, hP⟩ := brauerNesbitt_equiv_of_charpolyRev_eq hss₁ hss₂ fun σ ↦
    hlaw.2.1 σ
  let bar_r₁' := conjCHTByGL P bar_r₁
  have hbar_ext₁' : IsCHTExtension H bar_r₁' :=
    (conjCHTByGL_evenSubgroup P bar_r₁).trans (hbar_ext hr₁)
  have hirr₁' : (matrixToLinRep (restrictEvenGLHom bar_r₁' fun σ ↦
      ((isCHTExtension_iff hH hc bar_r₁').mp hbar_ext₁').1 σ.1 σ.2)).IsIrreducible := by
    rw [show restrictEvenGLHom bar_r₁' _ = restrictEvenGLHom bar_r₂ hpar₂ from
      MonoidHom.ext fun σ ↦ (conjCHTByGL_mat_of_mem P bar_r₁ (hpar₁ σ)).trans (hP σ).symm]
    obtain ⟨eMod⟩ := TauCeti.Representation.nonempty_equiv_iff.mp ⟨eqRep⟩
    have _ := (Representation.irreducible_iff_isSimpleModule_asModule _).mp hirr₁
    exact (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
      (IsSimpleModule.congr eMod.symm)
  obtain ⟨hsign', Q, hQ⟩ := exists_conjCHTByGL_eq_of_isIrreducible hH hc ν₀ bar_r₁' bar_r₂
    hbar_ext₁' (hbar_ext hr₂) (fun σ ↦ (conjCHTByGL_multiplier P bar_r₁ σ.1).trans (hν₁ σ)) hν₂
    (fun σ ↦ (conjCHTByGL_mat_of_mem P bar_r₁ (hpar₁ σ)).trans (hP σ).symm) hirr₁'
  have hQP : conjCHTByGL (Q * P) bar_r₁ = bar_r₂ := (conjCHTByGL_comp Q P bar_r₁).symm.trans hQ
  exact ⟨hlaw.1, (conjCHTByGL_chtSign c ν₀ P bar_r₁).symm.trans hsign',
    by rw [← hQP]; exact MonoidHom.ext fun γ ↦ (conjCHTByGL_multiplier (Q * P) bar_r₁ γ).symm,
    ⟨Q * P, hQP⟩, ⟨polarizedDeformationFunctorIsoOfConjCHTByGL χ (Q * P) hQP⟩⟩
end ResidualPolarizedDeterminant
/-! ### 3. Change-of-Weight Potential Diagonalizability and Wiles--Lenstra Level Raising -/
section ChangeOfWeightAndLevelRaising
/-- **Change-of-Weight Potential Diagonalizability Criterion (`GL_n` Form)** (BLGGT Thm. 4.1.1):
given global mod-`ker q` congruent continuous lifts `ρ₁, ρ₂ : G →* GL_n(O)` and a decomposition map
`ι_loc : G_loc →* G` whose restriction `(ρ₂|_L) ∘ ι_loc` specializes an unobstructed smooth lifting
ring `R` carrying a diagonal (or potentially diagonalizable) point, `(ρ₂|_L) ∘ ι_loc` is
potentially diagonalizable and `ρ₁, ρ₂` share global determinant laws and local charpolys. -/
theorem changeOfWeight_flSmooth_potDiag_gl_transfer {G G_loc : Type*} [Group G] [TopologicalSpace G]
    [Group G_loc] {O : Type u} [CommRing O] [IsDomain O] [TopologicalSpace O] [IsTopologicalRing O]
    {L : Type u} [Field L] [Algebra O L] [IsFractionRing O L] {k : Type*} [CommRing k]
    [TopologicalSpace k] [T2Space k] (q : O →+* k) (hq : Continuous q)
    {R : Type u} [CommRing R] [Algebra O R] {f n : ℕ} {D : Set G} (hD : Dense D)
    {ρ₁ ρ₂ : G →* GL (Fin n) O} (hρ₁ : Continuous fun g ↦ (ρ₁ g).val)
    (hρ₂ : Continuous fun g ↦ (ρ₂ g).val)
    (hcong : ∀ g ∈ D, (ρ₁ g).val.charpolyRev.map q = (ρ₂ g).val.charpolyRev.map q)
    (ι_loc : G_loc →* G)
    (θ : MvPowerSeries (Fin (flFramedDim f n)) O →ₐ[O] R) (hθ : Function.Surjective θ)
    (hsec : ∀ m : ℕ, 1 ≤ m → ∃ s : R →ₐ[O]
        (MvPowerSeries (Fin (flFramedDim f n)) O ⧸ mvPowerSeriesDegIdeal O (flFramedDim f n) m),
        ∀ φ, s (θ φ) = Ideal.Quotient.mk (mvPowerSeriesDegIdeal O (flFramedDim f n) m) φ)
    {C₀ : ∀ (S : Type u) [CommRing S] [Algebra L S], (G_loc →* GL (Fin n) S) → Prop}
    {C : SubgroupLiftClass G_loc L n} (ρ_univ : G_loc →* GL (Fin n) R)
    (hC₀ : ∀ (S : Type u) [CommRing S] [IsDomain S] [Algebra L S] (ι : R →+* S),
      (∀ a : O, algebraMap L S (algebraMap O L a) = ι (algebraMap O R a)) →
      C₀ S ((GeneralLinearGroup.map ι).comp ρ_univ))
    (hres : ∀ (H' : Subgroup G_loc) [H'.FiniteIndex] (S : Type u) [CommRing S] [Algebra L S]
      (τ : G_loc →* GL (Fin n) S), C₀ S τ → C H' S (τ.comp H'.subtype))
    (φ₂ φ_diag : R →ₐ[O] L)
    (hloc_eq : (GeneralLinearGroup.map φ₂.toRingHom).comp ρ_univ =
      (PaperLib.scalarExtendGLRep (algebraMap O L) ρ₂).comp ι_loc)
    (hdiag : (∃ χ : Fin n → (G_loc →* Lˣ),
        (GeneralLinearGroup.map φ_diag.toRingHom).comp ρ_univ = diagCharGL χ) ∨
      IsPotentiallyDiagonalizable C ((GeneralLinearGroup.map φ_diag.toRingHom).comp ρ_univ)) :
    let ρ₂_loc := (PaperLib.scalarExtendGLRep (algebraMap O L) ρ₂).comp ι_loc
    ConnectsToLift C₀ ρ₂_loc ((GeneralLinearGroup.map φ_diag.toRingHom).comp ρ_univ) ∧
      IsPotentiallyDiagonalizable C ρ₂_loc ∧
      (ContinuousCharPolyLaw.ofGLRep ρ₁ hρ₁).map q hq =
        (ContinuousCharPolyLaw.ofGLRep ρ₂ hρ₂).map q hq ∧
      (∀ g : G_loc, (PaperLib.scalarExtendGLRep q ρ₁ (ι_loc g)).val.charpolyRev =
        (PaperLib.scalarExtendGLRep q ρ₂ (ι_loc g)).val.charpolyRev) := by
  have hpot := isPotentiallyDiagonalizable_of_smoothFLLiftingRing θ hθ hsec ρ_univ hC₀ hres φ₂
    φ_diag hdiag
  have hgl := residual_charPolyLaw_eq_of_dense_congruence q hq hD hρ₁ hρ₂ hcong
  rw [hloc_eq] at hpot; exact ⟨hpot.1, hpot.2, hgl.1, fun g ↦ hgl.2.1 (ι_loc g)⟩
/-- **Polarized Change-of-Weight Transfer Criterion (BLGGT Thm. 4.1.1 / 4.2.1; Taylor 2008)**:
couples global mod-`ker q` polarized congruence with local smooth polarized lifting along
`ι_loc : G_loc →* G` (`μO_loc = χ ∘ ι_loc`), transferring potential polarized diagonalizability,
residual deformation functors, local residual conjugacy, and lift connectedness. -/
theorem changeOfWeight_potDiag_and_residualDeformation_transfer {G G_loc : Type*} [Group G]
    [TopologicalSpace G] [Group G_loc] {O : Type u} [CommRing O] [IsDomain O] [TopologicalSpace O]
    [IsTopologicalRing O] {L : Type u} [Field L] [Algebra O L] [IsFractionRing O L] {k : Type*}
    [Field k] [IsAlgClosed k] [Algebra O k] [TopologicalSpace k] [T2Space k]
    (hq : Continuous (algebraMap O k)) {R : Type u} [CommRing R] [Algebra O R] {n d : ℕ}
    [NeZero n] {H : Subgroup G} (hH : H.index = 2) {c : G} (hc : c ∉ H) (ν₀ : G →* kˣ)
    (χ : G →* Oˣ) {D : Set H} (hD : Dense D)
    {r₁ r₂ : G →* CHTGroup (Fin n) O} (hr₁ : IsCHTExtension H r₁) (hr₂ : IsCHTExtension H r₂)
    (hcont₁ : Continuous fun σ : H ↦ ((r₁ σ.1).mat : Matrix (Fin n) (Fin n) O))
    (hcont₂ : Continuous fun σ : H ↦ ((r₂ σ.1).mat : Matrix (Fin n) (Fin n) O))
    (hν₁ : ∀ σ : H, CHTGroup.multiplier (CHTGroup.map (algebraMap O k) (r₁ σ.1)) = ν₀ σ.1)
    (hν₂ : ∀ σ : H, CHTGroup.multiplier (CHTGroup.map (algebraMap O k) (r₂ σ.1)) = ν₀ σ.1)
    (hcong : ∀ σ ∈ D,
      ((r₁ σ.1).mat : Matrix (Fin n) (Fin n) O).charpolyRev.map (algebraMap O k) =
        ((r₂ σ.1).mat : Matrix (Fin n) (Fin n) O).charpolyRev.map (algebraMap O k))
    (hirr₁ : (matrixToLinRep (restrictEvenGLHom ((CHTGroup.map (algebraMap O k)).comp r₁)
      fun σ ↦ (CHTGroup.map_parity _ _).trans
        (((isCHTExtension_iff hH hc r₁).mp hr₁).1 σ.1 σ.2))).IsIrreducible)
    (hss₂ : (matrixToLinRep (restrictEvenGLHom ((CHTGroup.map (algebraMap O k)).comp r₂)
      fun σ ↦ (CHTGroup.map_parity _ _).trans
        (((isCHTExtension_iff hH hc r₂).mp hr₂).1 σ.1 σ.2))).IsSemisimpleRepresentation)
    {H_loc : Subgroup G_loc} (hH_loc : H_loc.index = 2) {c_loc : G_loc} (hc_loc : c_loc ∉ H_loc)
    (ι_loc : G_loc →* G) (ν_loc : G_loc →* Lˣ) (θ : MvPowerSeries (Fin d) O →ₐ[O] R)
    (hθ : Function.Surjective θ)
    (hsec : ∀ m : ℕ, 1 ≤ m → ∃ s : R →ₐ[O] (MvPowerSeries (Fin d) O ⧸ mvPowerSeriesDegIdeal O d m),
        ∀ φ, s (θ φ) = Ideal.Quotient.mk (mvPowerSeriesDegIdeal O d m) φ)
    (r_univ : G_loc →* CHTGroup (Fin n) R) (heven_loc : IsCHTExtension H_loc r_univ)
    (hmult_loc : ∀ g : G_loc,
      CHTGroup.multiplier (r_univ g) = Units.map (algebraMap O R).toMonoidHom (χ (ι_loc g)))
    (φ₂ φ_diag : R →ₐ[O] L)
    (hloc_r₂ : (CHTGroup.map φ₂.toRingHom).comp r_univ =
      ((CHTGroup.map (algebraMap O L)).comp r₂).comp ι_loc)
    (ε : Lˣ) (π : Equiv.Perm (Fin n)) (s : Fin n → Lˣ) (χ_diag : Fin n → (H_loc →* Lˣ))
    (hpair : IsPairedDiagChars H_loc hH_loc c_loc ν_loc ε π s χ_diag)
    (hdiag_eq : (CHTGroup.map φ_diag.toRingHom).comp r_univ =
      diagPolarizedCHTHom hH_loc hc_loc ν_loc ε π s χ_diag hpair) :
    let q := algebraMap O k; let bar_r₁ := (CHTGroup.map q).comp r₁
    let bar_r₂ := (CHTGroup.map q).comp r₂
    let r₂_loc := ((CHTGroup.map (algebraMap O L)).comp r₂).comp ι_loc
    let μL_loc : G_loc →* Lˣ := (Units.map (algebraMap O L).toMonoidHom).comp (χ.comp ι_loc)
    IsPotentiallyPolarizedDiagonalizable H_loc hH_loc hc_loc ν_loc r₂_loc ∧
      IsPotentiallyDiagonalizable (evenPolarizedSubgroupClass H_loc μL_loc)
        (restrictEvenGLHom r₂_loc fun σ ↦ by
          have h1 := congrArg (fun f : G_loc →* CHTGroup (Fin n) L ↦ (f σ.1).parity) hloc_r₂
          exact h1.symm.trans ((CHTGroup.map_parity _ _).trans
            (((isCHTExtension_iff hH_loc hc_loc r_univ).mp heven_loc).1 σ.1 σ.2))) ∧
      chtSign c ν₀ bar_r₁ = chtSign c ν₀ bar_r₂ ∧
      Nonempty (polarizedDeformationFunctor (Λ := O) bar_r₁ χ ≅
        polarizedDeformationFunctor (Λ := O) bar_r₂ χ) ∧
      (∃ g : GL (Fin n) k, conjCHTByGL g (bar_r₁.comp ι_loc) = bar_r₂.comp ι_loc) ∧
      (∀ r₁_loc : G_loc →* CHTGroup (Fin n) L,
        ConnectsToPolarizedLift (fixedMultPolarizedClass H_loc μL_loc) r₁_loc r₂_loc →
          IsPotentiallyPolarizedDiagonalizable H_loc hH_loc hc_loc ν_loc r₁_loc) := by
  intro q bar_r₁ bar_r₂ r₂_loc μL_loc
  have hpot₂ := (connectsToPolarizedLift_and_potDiag_of_smoothFLPolarizedRing hH_loc hc_loc ν_loc
    (χ.comp ι_loc) θ hθ hsec r_univ heven_loc hmult_loc φ₂ φ_diag).2.2 ε π s χ_diag hpair hdiag_eq
  have hres := residual_polarized_cht_congruence_bridge hq hH hc ν₀ χ hD hr₁ hr₂ hcont₁ hcont₂
    hν₁ hν₂ hcong hirr₁ hss₂
  have hμ₂ : CHTGroup.multiplier.comp r₂_loc = μL_loc := MonoidHom.ext fun γ ↦ Units.ext <| by
    have hγ := congrArg (fun f : G_loc →* CHTGroup (Fin n) L ↦ CHTGroup.multiplier (f γ)) hloc_r₂
    rw [MonoidHom.comp_apply, ← hγ, MonoidHom.comp_apply, CHTGroup.multiplier_map, hmult_loc γ]
    exact φ₂.commutes (χ (ι_loc γ) : O)
  obtain ⟨g₀, hg₀⟩ := hres.2.2.2.1
  have hloc_conj : conjCHTByGL g₀ (bar_r₁.comp ι_loc) = bar_r₂.comp ι_loc :=
    MonoidHom.ext fun γ ↦ congrArg (fun f : G →* CHTGroup (Fin n) k ↦ f (ι_loc γ)) hg₀
  have hpd1 := hloc_r₂ ▸ hpot₂.1
  refine ⟨hpd1, ?_, hres.2.1, hres.2.2.2.2, ⟨g₀, hloc_conj⟩, fun r₁_loc hconn ↦
    (changeOfWeight_connectsToPolarizedLift_trans hH_loc hc_loc ν_loc μL_loc hconn
      Relation.ReflTransGen.refl hμ₂ hμ₂).2.2 hpd1⟩
  convert hpot₂.2 using 1; ext σ i j
  exact congrArg (fun f : G_loc →* CHTGroup (Fin n) L ↦ (f σ.1).mat i j) hloc_r₂.symm
/-- Complementary-factor projection `t ↦ (e (1 ⊗ₜ t)).2` of `Frac(O) ⊗_O T ≃ Frac(O) × B`. -/
@[expose] def compFactorAlgHom {O T B : Type*} [CommRing O]
    [CommRing T] [Algebra O T] [CommRing B] [Algebra (FractionRing O) B]
    [Algebra O B] [IsScalarTower O (FractionRing O) B]
    (e : (FractionRing O ⊗[O] T) ≃ₐ[FractionRing O] (FractionRing O × B)) : T →ₐ[O] B :=
  (AlgHom.snd O (FractionRing O) B).comp
    ((e.toAlgHom.restrictScalars O).comp Algebra.TensorProduct.includeRight)
private lemma exists_clear_denom_tmul {O T : Type*} [CommRing O] [IsDomain O]
    [AddCommGroup T] [Module O T] (z : FractionRing O ⊗[O] T) :
    ∃ (a : O) (y : T), a ≠ 0 ∧ (algebraMap O (FractionRing O) a) • z =
      (1 : FractionRing O) ⊗ₜ[O] y :=
  z.inductionOn
    (fun q t ↦ let ⟨n, d, hd, hq⟩ := IsFractionRing.div_surjective (A := O) q
      ⟨d, n • t, nonZeroDivisors.ne_zero hd, by
        rw [TensorProduct.smul_tmul', smul_eq_mul, ← hq, mul_div_cancel₀ _ fun h0 ↦
            nonZeroDivisors.ne_zero hd <|
              IsFractionRing.injective O (FractionRing O) (by simpa using h0),
          ← mul_one (algebraMap O _ n), ← Algebra.smul_def, TensorProduct.smul_tmul]⟩)
    fun x y ⟨a₁, y₁, ha₁, h₁⟩ ⟨a₂, y₂, ha₂, h₂⟩ ↦
      ⟨a₁ * a₂, a₂ • y₁ + a₁ • y₂, mul_ne_zero ha₁ ha₂, by
        rw [map_mul, smul_add, show (algebraMap O _ a₁ * algebraMap O _ a₂) • x =
            algebraMap O _ a₂ • (algebraMap O _ a₁ • x) by rw [mul_comm, mul_smul],
          mul_smul, h₁, h₂, algebraMap_smul, algebraMap_smul, TensorProduct.tmul_add,
          TensorProduct.tmul_smul, TensorProduct.tmul_smul]⟩
/-- **Complementary-Factor Kernel Identity**: `ker (compFactorAlgHom e) = (ker π_f).annihilator`. -/
theorem ker_compFactor_eq_annihilator_ker_aug {O T B : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CommRing T] [Algebra O T] [Module.Free O T] [Module.Finite O T]
    [CommRing B] [Algebra (FractionRing O) B] [Algebra O B] [IsScalarTower O (FractionRing O) B]
    (π_f : T →ₐ[O] O) (e : (FractionRing O ⊗[O] T) ≃ₐ[FractionRing O] (FractionRing O × B))
    (hcompat : ∀ t : T, (e ((1 : FractionRing O) ⊗ₜ[O] t)).1 =
      algebraMap O (FractionRing O) (π_f t)) :
    RingHom.ker (compFactorAlgHom e).toRingHom = (RingHom.ker π_f.toRingHom).annihilator := by
  let K := FractionRing O; let π_B := compFactorAlgHom e
  have hinjKT : Function.Injective (fun t : T ↦ (1 : K) ⊗ₜ[O] t) := fun t₁ t₂ ht ↦
    (Module.finBasis O T).repr.injective <| Finsupp.ext fun i ↦ IsFractionRing.injective O K <| by
      simpa [Module.Basis.baseChange_repr_tmul] using
        congrArg (fun z : K ⊗[O] T ↦ ((Module.finBasis O T).baseChange K).repr z i) ht
  ext t; rw [RingHom.mem_ker, Submodule.mem_annihilator]; constructor
  · intro ht y hy; refine hinjKT <| e.injective ?_
    change e ((1 : K) ⊗ₜ[O] (t * y)) = e ((1 : K) ⊗ₜ[O] 0)
    rw [show (1 : K) ⊗ₜ[O] (t * y) = ((1 : K) ⊗ₜ[O] t) * ((1 : K) ⊗ₜ[O] y) by
      simp [Algebra.TensorProduct.tmul_mul_tmul], map_mul, TensorProduct.tmul_zero, map_zero]
    exact Prod.ext
      (by change _ * (e (1 ⊗ₜ[O] y)).1 = 0; rw [hcompat y, show π_f y = 0 from hy]; simp)
      (by change π_B t * _ = 0; rw [show π_B t = 0 from ht, zero_mul])
  · intro ht; obtain ⟨a, y, ha_ne, hay⟩ := exists_clear_denom_tmul (O := O) (T := T) (e.symm (0, 1))
    have hy_ker : y ∈ RingHom.ker π_f.toRingHom := IsFractionRing.injective O K <| by
      change algebraMap O K (π_f y) = algebraMap O K 0
      rw [map_zero, ← hcompat y, ← hay, map_smul, e.apply_symm_apply]; simp
    have hmul0 : (algebraMap O K a) • (π_B t) = 0 := by
      have h2 := congrArg Prod.snd (show e ((1 : K) ⊗ₜ[O] (t * y)) = 0 by
        rw [show t * y = 0 by simpa [smul_eq_mul] using ht y hy_ker,
          TensorProduct.tmul_zero, map_zero])
      rw [show (1 : K) ⊗ₜ[O] (t * y) = ((1 : K) ⊗ₜ[O] t) * ((1 : K) ⊗ₜ[O] y) by
        simp [Algebra.TensorProduct.tmul_mul_tmul], map_mul, ← hay, map_smul,
        e.apply_symm_apply] at h2
      simpa [π_B, compFactorAlgHom, Algebra.smul_def, mul_comm] using h2
    exact (smul_eq_zero.mp hmul0).resolve_left fun h0 ↦
      ha_ne (IsFractionRing.injective O K (by simpa using h0))
/-- **Canonical Congruence-Module Isomorphism**: `T ⧸ (ker π_f ⊔ ker π_B) ≃ₗ[O] O ⧸ η`. -/
@[expose] def congruenceModuleEquiv {O T B : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CommRing T] [Algebra O T] [Module.Free O T] [Module.Finite O T]
    [CommRing B] [Algebra (FractionRing O) B] [Algebra O B] [IsScalarTower O (FractionRing O) B]
    (π_f : T →ₐ[O] O) (e : (FractionRing O ⊗[O] T) ≃ₐ[FractionRing O] (FractionRing O × B))
    (hcompat : ∀ t : T, (e ((1 : FractionRing O) ⊗ₜ[O] t)).1 =
      algebraMap O (FractionRing O) (π_f t)) :
    (T ⧸ ((RingHom.ker π_f.toRingHom ⊔
        RingHom.ker (compFactorAlgHom e).toRingHom).restrictScalars O)) ≃ₗ[O]
      (O ⧸ hidaCongruenceIdeal O T π_f) := by
  let φ := (Submodule.mkQ (hidaCongruenceIdeal O T π_f)).comp π_f.toLinearMap
  have hker : LinearMap.ker φ = (RingHom.ker π_f.toRingHom ⊔
      RingHom.ker (compFactorAlgHom e).toRingHom).restrictScalars O := Submodule.ext fun t ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.restrictScalars_mem, ker_compFactor_eq_annihilator_ker_aug π_f e hcompat]
    change π_f t ∈ hidaCongruenceIdeal O T π_f ↔
      t ∈ RingHom.ker π_f.toRingHom ⊔ (RingHom.ker π_f.toRingHom).annihilator
    rw [mem_hidaCongruenceIdeal_iff, Submodule.mem_sup]
    exact ⟨fun ⟨j, hj, hEq⟩ ↦ ⟨t - j, by change π_f (t - j) = 0; rw [map_sub, hEq, sub_self], j,
        Submodule.mem_annihilator.mpr hj, sub_add_cancel t j⟩,
      fun ⟨p, hp, j, hj, hsum⟩ ↦ ⟨j, Submodule.mem_annihilator.mp hj, by
        rw [← hsum, map_add, show π_f p = 0 from hp, zero_add]⟩⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans <| LinearMap.quotKerEquivOfSurjective φ
    fun q ↦ let ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ q
      ⟨algebraMap O T r, by simpa [φ, π_f.commutes] using hr⟩
/-- **Wiles--Lenstra Congruence Ideal and Level-Raising Criterion**
(Wiles 1995; Lenstra 1995; Taylor 2008; BLGGT §4.2): nontriviality `hidaCongruenceIdeal O T π_f ≠ ⊤`
is equivalent to positive congruence length, nontriviality of `T ⧸ (ker π_f ⊔ ker π_B)`, and
existence of a genuine mod-`m` congruence with a complementary eigencomponent `χ_B : B →ₐ[K]
FractionRing O'`; congruence length is bounded by `augmentationCotangent`, and `η = ⊤` yields
`T ≃ₐ[O] O × π_B.range`. -/
theorem wilesLenstra_levelRaising_congruence_criterion {O T B : Type u} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CommRing T] [IsReduced T] [Algebra O T] [Module.Free O T]
    [Module.Finite O T] [CommRing B] [Algebra (FractionRing O) B] [Algebra O B]
    [IsScalarTower O (FractionRing O) B]
    (π_f : T →ₐ[O] O) (e : (FractionRing O ⊗[O] T) ≃ₐ[FractionRing O] (FractionRing O × B))
    (hcompat : ∀ t : T, (e ((1 : FractionRing O) ⊗ₜ[O] t)).1 =
      algebraMap O (FractionRing O) (π_f t)) :
    let K := FractionRing O; let π_B := compFactorAlgHom e
    (hidaCongruenceIdeal O T π_f ≠ ⊤ ↔ 1 ≤ Module.length O (O ⧸ hidaCongruenceIdeal O T π_f)) ∧
      (hidaCongruenceIdeal O T π_f ≠ ⊤ ↔ Nontrivial (T ⧸ ((RingHom.ker π_f.toRingHom ⊔
        RingHom.ker π_B.toRingHom).restrictScalars O))) ∧
      (hidaCongruenceIdeal O T π_f ≠ ⊤ ↔
        ∃ (O' : Type u) (_ : CommRing O') (_ : IsDomain O') (_ : Algebra O O')
          (_ : Module.Finite O O') (m' : Ideal O') (π_g : T →ₐ[O] O')
          (h_inj : Function.Injective (algebraMap O O')),
          let _ : Algebra K (FractionRing O') := fracAlgOfInj h_inj
          ∃ (χ_B : B →ₐ[K] FractionRing O'),
            m'.IsMaximal ∧ m'.comap (algebraMap O O') = IsLocalRing.maximalIdeal O ∧
            (∀ t : T, algebraMap O' (FractionRing O') (π_g t) = χ_B (π_B t)) ∧
            (∀ t : T, π_g t - algebraMap O O' (π_f t) ∈ m')) ∧
      Module.length O (O ⧸ hidaCongruenceIdeal O T π_f) ≤
        Module.length O (augmentationCotangent O T π_f) ∧
      (hidaCongruenceIdeal O T π_f ≠ ⊤ → Nontrivial (augmentationCotangent O T π_f)) ∧
      (hidaCongruenceIdeal O T π_f = ⊤ → Nonempty (T ≃ₐ[O] O × π_B.range)) := by
  intro K π_B; have hkerB := ker_compFactor_eq_annihilator_ker_aug π_f e hcompat
  have hlen_bound := wiles_lenstra_congruence_length_le_cotangent O T π_f
  have hiff_len : hidaCongruenceIdeal O T π_f ≠ ⊤ ↔
      1 ≤ Module.length O (O ⧸ hidaCongruenceIdeal O T π_f) :=
    ⟨fun hne ↦ Order.one_le_iff_pos.mpr <| pos_iff_ne_zero.mpr fun h0 ↦
        not_subsingleton_iff_nontrivial.mpr (Ideal.Quotient.nontrivial_iff.mpr hne)
          (Module.length_eq_zero_iff.mp h0),
     fun h1 htop ↦ not_le_of_gt (by decide : (0 : ℕ∞) < 1) <|
       ((Module.length_eq_zero_iff (R := O)).mpr (Ideal.Quotient.subsingleton_iff.mpr htop)) ▸ h1⟩
  have hidem (htop : hidaCongruenceIdeal O T π_f = ⊤) : ∃ e_f : T, π_f e_f = 1 ∧ π_B e_f = 0 :=
    let ⟨e_f, he_ann, he_one⟩ :=
      (mem_hidaCongruenceIdeal_iff π_f).mp ((Ideal.eq_top_iff_one _).mp htop)
    ⟨e_f, he_one, RingHom.mem_ker.mp (hkerB.symm ▸
      Submodule.mem_annihilator.mpr fun y hy ↦ by rw [smul_eq_mul]; exact he_ann y hy)⟩
  refine ⟨hiff_len, by rw [(congruenceModuleEquiv π_f e hcompat).toEquiv.nontrivial_congr,
    Ideal.Quotient.nontrivial_iff], ⟨fun hne ↦ ?_, ?_⟩, hlen_bound, fun hne ↦ ?_, fun htop ↦ ?_⟩
  · let TB := T ⧸ RingHom.ker π_B.toRingHom
    let mkB := Ideal.Quotient.mkₐ O (RingHom.ker π_B.toRingHom)
    have _ : Module.Finite O TB := .of_surjective mkB.toLinearMap Ideal.Quotient.mk_surjective
    have _ : NoZeroSMulDivisors O TB := ⟨fun {a} {x} hax ↦ by
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x; by_contra! hne0
      have ht0 : algebraMap O K a • π_B t = 0 := by
        rw [algebraMap_smul, ← map_smul]
        exact (Ideal.Quotient.eq_zero_iff_mem (I := RingHom.ker π_B.toRingHom)).mp <|
          by change mkB (a • t) = 0; rw [map_smul]; exact hax
      exact hne0.2 (Ideal.Quotient.eq_zero_iff_mem.mpr ((smul_eq_zero.mp ht0).resolve_left fun h0 ↦
        hne0.1 (IsFractionRing.injective O K (by simpa using h0))))⟩
    let φB : TB →+* ResidueField O := Ideal.Quotient.lift (RingHom.ker π_B.toRingHom)
      ((residue O).comp π_f.toRingHom) fun t ht ↦ by
        change residue O (π_f t) = 0; rw [← RingHom.mem_ker, IsLocalRing.ker_residue]
        exact IsLocalRing.le_maximalIdeal hne ((mem_hidaCongruenceIdeal_iff π_f).mpr
          ⟨t, Submodule.mem_annihilator.mp (hkerB ▸ ht), rfl⟩)
    obtain ⟨q, _, _, hdomO', hfinO', hinjO', hm'_comap, hm'_max, hm'_over⟩ :=
      exists_domain_quotient_over_maxIdeal (O := O) (RingHom.ker_isMaximal_of_surjective φB fun c ↦
        let ⟨a, ha⟩ := IsLocalRing.residue_surjective c
        ⟨mkB (algebraMap O T a), by
          change residue O (π_f (algebraMap O T a)) = c; simp [π_f.commutes, ha]⟩)
    let O' := TB ⧸ q; let m' := (RingHom.ker φB).map (Ideal.Quotient.mk q)
    let π_g := (Ideal.Quotient.mkₐ O q).comp mkB; let L' := FractionRing O'
    let _ : Algebra K L' := fracAlgOfInj hinjO'
    have _ : IsScalarTower O K L' := isScalarTower_fracAlgOfInj hinjO'
    let liftKT := Algebra.TensorProduct.lift (Algebra.ofId K L')
      ((IsScalarTower.toAlgHom O O' L').comp π_g) (fun _ _ ↦ Commute.all _ _)
    let ψ : K × B →ₐ[K] L' := liftKT.comp e.symm.toAlgHom
    have h10 : ψ (1, 0) = 0 := by
      obtain ⟨a, y, ha, hay⟩ := exists_clear_denom_tmul (O := O) (T := T) (e.symm (1, 0))
      have hyB : π_B y = 0 := by
        change (e ((1 : K) ⊗ₜ[O] y)).2 = 0; rw [← hay, map_smul, e.apply_symm_apply]; simp
      have hmul := congrArg liftKT hay
      rw [map_smul, show liftKT ((1 : K) ⊗ₜ[O] y) = 0 by
        simp only [liftKT, Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.comp_apply]
        change algebraMap O' L' (Ideal.Quotient.mk q (Ideal.Quotient.mk _ y)) = 0
        rw [(Ideal.Quotient.eq_zero_iff_mem (I := RingHom.ker π_B.toRingHom)).mpr hyB,
          map_zero, map_zero], Algebra.smul_def] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left fun h0 ↦ ha <| hinjO' <|
        IsFractionRing.injective O' L' <| by
          rw [← IsScalarTower.algebraMap_apply O O' L', IsScalarTower.algebraMap_apply O K L', h0,
            map_zero, map_zero]
    have h01 : ψ (0, 1) = 1 := by
      have hsum := congrArg ψ (Prod.ext (by simp) (by simp) : (1 : K × B) = (1, 0) + (0, 1))
      rw [map_one, map_add, h10, zero_add] at hsum; exact hsum.symm
    let χ_B : B →ₐ[K] L' :=
      { toFun b := ψ (0, b), map_one' := h01,
        map_mul' _ _ := by rw [← map_mul]; congr 1; ext <;> simp,
        map_zero' := by change ψ 0 = 0; rw [map_zero],
        map_add' _ _ := by rw [← map_add]; congr 1; ext <;> simp,
        commutes' c := by
          rw [show ((0 : K), algebraMap K B c) = c • ((0 : K), (1 : B)) by
            ext <;> simp [Algebra.algebraMap_eq_smul_one], map_smul, h01,
            Algebra.smul_def, mul_one] }
    refine ⟨O', inferInstance, hdomO', inferInstance, hfinO', m', π_g, hinjO', χ_B, hm'_max,
      hm'_over.trans (Ideal.ext fun a ↦ by
        change residue O (π_f (algebraMap O T a)) = 0 ↔ _
        rw [π_f.commutes, Algebra.algebraMap_self, RingHom.id_apply, ← RingHom.mem_ker,
          IsLocalRing.ker_residue]), fun t ↦ ?_, fun t ↦ ?_⟩
    · have hL := congrArg ψ (Prod.ext (by simp [hcompat t, Algebra.algebraMap_eq_smul_one])
        (by simp [π_B, compFactorAlgHom]) :
        e ((1 : K) ⊗ₜ[O] t) = (algebraMap O K (π_f t)) • (1, 0) + (0, π_B t))
      rw [map_add, map_smul, h10, smul_zero, zero_add] at hL; simpa [ψ, liftKT, χ_B] using hL
    · rw [show π_g t - algebraMap O O' (π_f t) = π_g (t - algebraMap O T (π_f t)) by
        rw [map_sub, π_g.commutes]]
      change Ideal.Quotient.mk q (mkB (t - algebraMap O T (π_f t))) ∈ m'
      rw [← Ideal.mem_comap, hm'_comap]
      change residue O (π_f (t - algebraMap O T (π_f t))) = 0; simp [π_f.commutes]
  · rintro ⟨O', _, _, _, _, m', π_g, _, χ_B, hm'_max, _, hfacB, hcong⟩ htop
    obtain ⟨e_f, he_one, he_B⟩ := hidem htop
    have hmem := hcong e_f
    rw [show π_g e_f = 0 from IsFractionRing.injective O' (FractionRing O') (by
      rw [hfacB e_f, he_B, map_zero, map_zero]), he_one, map_one, zero_sub] at hmem
    exact hm'_max.ne_top (Ideal.eq_top_of_isUnit_mem m' (by simpa using m'.neg_mem hmem) isUnit_one)
  · by_contra hnot; exact not_le_of_gt (by decide : (0 : ℕ∞) < 1) <|
      ((Module.length_eq_zero_iff (R := O)).mpr (not_nontrivial_iff_subsingleton.mp hnot)) ▸
        (hiff_len.mp hne).trans hlen_bound
  · obtain ⟨e_f, he_one, he_B⟩ := hidem htop
    exact ⟨AlgEquiv.ofBijective (π_f.prod π_B.rangeRestrict)
      ⟨(injective_iff_map_eq_zero _).mpr fun t ht ↦ by
        have hinf : t ∈ RingHom.ker π_f.toRingHom ⊓ (RingHom.ker π_f.toRingHom).annihilator :=
          ⟨congrArg Prod.fst ht, hkerB ▸ congrArg Subtype.val (congrArg Prod.snd ht)⟩
        rwa [inf_annihilator_eq_bot_of_isReduced, Submodule.mem_bot] at hinf,
       fun ⟨r, ⟨_, ⟨t, rfl⟩⟩⟩ ↦ ⟨algebraMap O T r * e_f + t * (1 - e_f),
        Prod.ext (by simp [π_f.commutes, he_one]) (Subtype.ext (by simp [he_B]))⟩⟩⟩
end ChangeOfWeightAndLevelRaising
/-! ### 4. Quadratic Congruence Algebra, Concrete Witnesses, and Sharpness Counterexamples -/
section ConcreteWitnessesAndSharpness
/-- Explicit rank-$2$ quadratic congruence Hecke algebra $T_a := \mathcal{O}[X] / (X (X - a))$. -/
abbrev quadHeckeAlg (O : Type*) [CommRing O] (a : O) : Type _ := AdjoinRoot (X * (X - C a))
/-- Root-$0$ augmentation `quadHeckeEvalZero O a : T_a →ₐ[O] O` sending `X ↦ 0`. -/
@[expose] def quadHeckeEvalZero (O : Type*) [CommRing O] (a : O) : quadHeckeAlg O a →ₐ[O] O :=
  AdjoinRoot.liftAlgHom (X * (X - C a)) (Algebra.ofId O O) 0 (by simp)
/-- Root-$a$ augmentation `quadHeckeEvalRoot O a : T_a →ₐ[O] O` sending `X ↦ a`. -/
@[expose] def quadHeckeEvalRoot (O : Type*) [CommRing O] (a : O) : quadHeckeAlg O a →ₐ[O] O :=
  AdjoinRoot.liftAlgHom (X * (X - C a)) (Algebra.ofId O O) a (by simp)
/-- Explicit rank-$2$ `O`-basis `{1, X̄}` of `quadHeckeAlg O a`. -/
@[expose] def quadHeckeBasis (O : Type*) [CommRing O] [Nontrivial O] (a : O) :
    Module.Basis (Fin 2) O (quadHeckeAlg O a) :=
  let hg : (X * (X - C a) : O[X]).Monic := Polynomial.monic_X.mul (Polynomial.monic_X_sub_C a)
  (AdjoinRoot.powerBasis' hg).basis.reindex <| finCongr <| (AdjoinRoot.powerBasis'_dim hg).trans <|
    by rw [Polynomial.Monic.natDegree_mul Polynomial.monic_X (Polynomial.monic_X_sub_C a),
      Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
private lemma quadHeckeAlg_decomp {O : Type*} [CommRing O] [Nontrivial O] (a : O)
    (t : quadHeckeAlg O a) : ∃ c₀ c₁ : O,
    t = algebraMap O (quadHeckeAlg O a) c₀ +
      algebraMap O (quadHeckeAlg O a) c₁ * AdjoinRoot.root (X * (X - C a)) := by
  let b := quadHeckeBasis O a; refine ⟨b.repr t 0, b.repr t 1, ?_⟩
  simpa [b, quadHeckeBasis, Fin.sum_univ_two, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    AdjoinRoot.powerBasis'_gen, Algebra.smul_def] using (b.sum_repr t).symm
private lemma quadHeckeEval_prod_inj {O : Type*} [CommRing O] [IsDomain O] {a : O} (ha : a ≠ 0) :
    Function.Injective ((quadHeckeEvalZero O a).prod (quadHeckeEvalRoot O a)) :=
  (injective_iff_map_eq_zero _).mpr fun t ht ↦ by
    obtain ⟨c₀, c₁, rfl⟩ := quadHeckeAlg_decomp a t
    have h0 : c₀ = 0 := by simpa [quadHeckeEvalZero] using congrArg Prod.fst ht
    have h1 : c₀ + c₁ * a = 0 := by simpa [quadHeckeEvalRoot] using congrArg Prod.snd ht
    rw [h0, zero_add] at h1; simp [h0, (mul_eq_zero.mp h1).resolve_right ha]
/-- **Exact Structure of `O[X]/(X(X - a))`**: for nonzero `a` in a domain `O`, `quadHeckeAlg O a`
is rank-$2$ free, reduced, has exact congruence ideal `(a)` and cotangent `≃ₗ[O] O / (a)`, realizes
an exact mod-`a` Hecke congruence `π₀ ≡ π_a (mod a)`, and has DVR lengths equal to `addVal O a`. -/
theorem quadHeckeAlg_properties {O : Type*} [CommRing O] [IsDomain O] {a : O} (ha : a ≠ 0) :
    let T := quadHeckeAlg O a; let π₀ := quadHeckeEvalZero O a; let π_a := quadHeckeEvalRoot O a
    Module.Free O T ∧ Module.Finite O T ∧ IsReduced T ∧
      hidaCongruenceIdeal O T π₀ = Ideal.span {a} ∧
      Nonempty (augmentationCotangent O T π₀ ≃ₗ[O] (O ⧸ Ideal.span {a})) ∧
      IsHeckeCongruentMod a π₀ π_a ∧ π₀ ≠ π_a ∧
      (∀ [IsDiscreteValuationRing O],
        Module.length O (O ⧸ hidaCongruenceIdeal O T π₀) = addVal O a ∧
        Module.length O (augmentationCotangent O T π₀) = addVal O a) := by
  intro T π₀ π_a; let b := quadHeckeBasis O a; let xbar : T := AdjoinRoot.root (X * (X - C a))
  have hxbar_sq : xbar * xbar = algebraMap O T a * xbar := by
    have h0 := AdjoinRoot.eval₂_root (X * (X - C a))
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X,
      Polynomial.eval₂_C] at h0
    change xbar * (xbar - algebraMap O T a) = 0 at h0; linear_combination h0
  have hπ₀_x : π₀ xbar = 0 := by simp [π₀, quadHeckeEvalZero, xbar]
  have hπa_x : π_a xbar = a := by simp [π_a, quadHeckeEvalRoot, xbar]
  have hπ₀_lin c₀ c₁ : π₀ (algebraMap O T c₀ + algebraMap O T c₁ * xbar) = c₀ := by
    rw [map_add, map_mul, π₀.commutes, π₀.commutes, hπ₀_x]; simp
  have hπa_lin c₀ c₁ : π_a (algebraMap O T c₀ + algebraMap O T c₁ * xbar) = c₀ + c₁ * a := by
    rw [map_add, map_mul, π_a.commutes, π_a.commutes, hπa_x]; rfl
  have hker_eq : RingHom.ker π₀.toRingHom = Ideal.span {xbar} := Ideal.ext fun t ↦ by
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]; obtain ⟨c₀, c₁, rfl⟩ := quadHeckeAlg_decomp a t
    rw [show π₀.toRingHom _ = c₀ from hπ₀_lin c₀ c₁]
    exact ⟨fun h0 ↦ ⟨algebraMap O T c₁, by rw [h0, map_zero, zero_add, mul_comm]⟩,
      fun ⟨_, hu⟩ ↦ by have := congrArg π₀ hu; rwa [hπ₀_lin, map_mul, hπ₀_x, zero_mul] at this⟩
  have hhida : hidaCongruenceIdeal O T π₀ = Ideal.span {a} := Ideal.ext fun r ↦ by
    rw [mem_hidaCongruenceIdeal_iff, Ideal.mem_span_singleton]
    refine ⟨fun ⟨t, ht_ann, hrt⟩ ↦ ?_, fun ⟨c, hrc⟩ ↦ ⟨algebraMap O T c * (algebraMap O T a - xbar),
      fun y hy ↦ by
        obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp (hker_eq ▸ hy)
        linear_combination -algebraMap O T c * u * hxbar_sq,
      by simp [hπ₀_x, mul_comm, ← hrc]⟩⟩
    obtain ⟨c₀, c₁, rfl⟩ := quadHeckeAlg_decomp a t
    have hpa := congrArg π_a (ht_ann xbar (hker_eq ▸ Ideal.subset_span rfl))
    rw [map_mul, hπa_lin, hπa_x, map_zero] at hpa
    rw [← hrt, hπ₀_lin]; exact ⟨-c₁, by linear_combination (mul_eq_zero.mp hpa).resolve_right ha⟩
  have hcot_eq : Nonempty (augmentationCotangent O T π₀ ≃ₗ[O] (O ⧸ Ideal.span {a})) := by
    let ψ : O →ₗ[O] augmentationCotangent O T π₀ := (Submodule.mkQ _).comp <|
      LinearMap.codRestrict ((RingHom.ker π₀.toRingHom).restrictScalars O)
        ((LinearMap.mulRight O xbar).comp (Algebra.linearMap O T)) fun r ↦ by
          change algebraMap O T r * xbar ∈ RingHom.ker π₀.toRingHom
          rw [hker_eq]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    have hψ_surj : Function.Surjective ψ := fun z ↦ Submodule.Quotient.induction_on _ z fun p ↦ by
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp
        (show p.1 ∈ Ideal.span {xbar} from hker_eq ▸ p.2)
      obtain ⟨c₀, c₁, rfl⟩ := quadHeckeAlg_decomp a u
      refine ⟨c₀ + c₁ * a, congrArg Submodule.Quotient.mk <| Subtype.ext ?_⟩
      change algebraMap O T (c₀ + c₁ * a) * xbar = p.1
      rw [hu, mul_add, map_add, map_mul]; linear_combination -algebraMap O T c₁ * hxbar_sq
    have hψ_ker : LinearMap.ker ψ = Ideal.span {a} := Ideal.ext fun r ↦ by
      rw [LinearMap.mem_ker, Ideal.mem_span_singleton]
      change (Submodule.Quotient.mk ⟨algebraMap O T r * xbar, _⟩ :
        augmentationCotangent O T π₀) = 0 ↔ _
      rw [Submodule.Quotient.mk_eq_zero]
      change algebraMap O T r * xbar ∈ RingHom.ker π₀.toRingHom ^ 2 ↔ a ∣ r
      rw [hker_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨fun ⟨u, hu⟩ ↦ by
        obtain ⟨c₀, c₁, rfl⟩ := quadHeckeAlg_decomp a u; have hpa := congrArg π_a hu
        rw [map_mul, π_a.commutes, hπa_x, map_mul, map_pow, hπa_x, hπa_lin] at hpa
        exact ⟨c₀ + c₁ * a, mul_right_cancel₀ ha (by linear_combination hpa)⟩,
        fun ⟨c, hrc⟩ ↦ ⟨algebraMap O T c, by
          rw [hrc, map_mul, sq]; linear_combination -algebraMap O T c * hxbar_sq⟩⟩
    exact ⟨((Submodule.quotEquivOfEq _ _ hψ_ker.symm).trans
      (LinearMap.quotKerEquivOfSurjective ψ hψ_surj)).symm⟩
  refine ⟨Module.Free.of_basis b, Module.Finite.of_basis b,
    ⟨fun t ⟨k, hk⟩ ↦ quadHeckeEval_prod_inj ha (by
      rw [map_zero]; exact isNilpotent_iff_eq_zero.mp ⟨k, by rw [← map_pow, hk, map_zero]⟩)⟩,
    hhida, hcot_eq, fun t ↦ by
      obtain ⟨c₀, c₁, rfl⟩ := quadHeckeAlg_decomp a t; rw [hπ₀_lin, hπa_lin]; exact ⟨-c₁, by ring⟩,
    fun hEq ↦ ha <| Eq.symm (by have := DFunLike.congr_fun hEq xbar; rwa [hπ₀_x, hπa_x] at this),
    fun [_] ↦ let ⟨eCot⟩ := hcot_eq
      ⟨hhida ▸ Ring.ord_eq_addVal a, eCot.length_eq ▸ Ring.ord_eq_addVal a⟩⟩
section ModFiveWitnesses
attribute [local instance] factPrimeFive
/-- Unit in `ℤ_[5]ˣ` represented by a natural number `n` non-zero modulo `5`. -/
@[expose] def padicFiveNatUnit (n : ℕ) (hn : (n : ZMod 5) ≠ 0) : ℤ_[5]ˣ :=
  (IsLocalRing.notMem_maximalIdeal.mp fun hm ↦ hn <| by
    simpa [map_natCast] using (RingHom.mem_ker.mp ((PadicInt.ker_toZMod (p := 5)).symm ▸ hm) :
      PadicInt.toZMod (n : ℤ_[5]) = 0)).unit
/-- Power homomorphism `Multiplicative ℤ →* Rˣ` sending `ofAdd k ↦ u ^ k`. -/
@[expose] def unitPowHom {R : Type*} [CommRing R] (u : Rˣ) : Multiplicative ℤ →* Rˣ :=
  ⟨⟨fun a ↦ u ^ Multiplicative.toAdd a, by simp⟩, fun _ _ ↦ by simp [_root_.zpow_add]⟩
/-- Continuity of `PadicInt.toZMod : ℤ_[5] →+* ZMod 5` into discrete `ZMod 5`. -/
theorem continuous_padicFiveToZMod : Continuous (PadicInt.toZMod (p := 5)) :=
  continuous_discrete_rng.mpr fun y ↦ (Set.eq_empty_or_nonempty (PadicInt.toZMod ⁻¹' {y})).elim
    (· ▸ isOpen_empty) fun ⟨x₀, hx₀⟩ ↦ (show PadicInt.toZMod ⁻¹' {y} = Metric.ball x₀ 1 from
      Set.ext fun x ↦ by
        have hy : PadicInt.toZMod x₀ = y := hx₀
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_ball, dist_eq_norm, ← hy]
        rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod,
          PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
          PadicInt.norm_lt_one_iff_dvd]) ▸ Metric.isOpen_ball
/-- **Concrete Rank-$2$ Mod-$5$ Weight-Change Congruence** (BLGGT §4.1; CHT §3.3):
weight $a_1 = (5, -5)$ lies outside `IsInFontaineLaffailleRange 5` (width $11 > 3$), while
congruent weight $a_2 = (1, -1)$ lies inside `IsInFontaineLaffailleRange 5` (width $3 \le 3$,
matching `flRankTwoPolarizedWitness`); eigenvalues $2^5 = 32$ and $2$ satisfy
`IsHeckeCongruentMod 5`, and distinct rank-$2$ $\mathbb{Z}_5$-lifts `ρ₁ ≠ ρ₂` share identical
mod-$5$ `ContinuousCharPolyLaw` and `charpolyRev`, with `ρ₂` `IsPotentiallyDiagonalizable` in the
fixed-determinant class over `MvPowerSeries (Fin (flFramedDim f 2)) ℤ_[5]`. -/
theorem weightChange_rankTwo_modFive (f : ℕ) :
    let a₁ : Fin 2 → ℤ := ![5, -5]; let a₂ : Fin 2 → ℤ := ![1, -1]
    let u2 := padicFiveNatUnit 2 (by decide)
    let u2Q : ℚ_[5]ˣ := Units.map (algebraMap ℤ_[5] ℚ_[5]).toMonoidHom u2
    let ρ₁ := diagCharGL ![1, unitPowHom (u2 ^ 5)]; let ρ₂ := diagCharGL ![1, unitPowHom u2]
    let Cdet : SubgroupLiftClass (Multiplicative ℤ) ℚ_[5] 2 := fun _ S _ _ τ ↦
      ∀ g, (τ g).val.det = algebraMap ℚ_[5] S ((unitPowHom u2Q g.1 : ℚ_[5]ˣ) : ℚ_[5])
    (Antitone a₁ ∧ IsSelfDualWeightTuple a₁ ∧ localShiftedWeight a₁ = ![6, -5] ∧
        flWeightWidth a₁ = 11 ∧ ¬ IsInFontaineLaffailleRange 5 a₁) ∧
      (Antitone a₂ ∧ IsSelfDualWeightTuple a₂ ∧ localShiftedWeight a₂ = ![2, -1] ∧
        flWeightWidth a₂ = 3 ∧ IsInFontaineLaffailleRange 5 a₂) ∧
      (∀ u : ℤ_[5]ˣ, PadicInt.toZMod ((u ^ (5 : ℕ) : ℤ_[5]ˣ) : ℤ_[5]) =
        PadicInt.toZMod (u : ℤ_[5])) ∧
      (IsHeckeCongruentMod (5 : ℤ_[5])
        (Polynomial.aeval ((2 : ℤ_[5]) ^ 5)) (Polynomial.aeval (2 : ℤ_[5])) ∧
        ((2 : ℤ_[5]) ^ 5 ≠ (2 : ℤ_[5]))) ∧
      (ρ₁ ≠ ρ₂ ∧ PaperLib.scalarExtendGLRep PadicInt.toZMod ρ₁ =
          PaperLib.scalarExtendGLRep PadicInt.toZMod ρ₂ ∧
        (ContinuousCharPolyLaw.ofGLRep ρ₁ continuous_of_discreteTopology).map
            PadicInt.toZMod continuous_padicFiveToZMod =
          (ContinuousCharPolyLaw.ofGLRep ρ₂ continuous_of_discreteTopology).map
            PadicInt.toZMod continuous_padicFiveToZMod ∧
        IsDomain (MvPowerSeries (Fin (flFramedDim f 2)) ℤ_[5]) ∧
        IsPotentiallyDiagonalizable Cdet
          (PaperLib.scalarExtendGLRep (algebraMap ℤ_[5] ℚ_[5]) ρ₂)) := by
  intro a₁ a₂ u2 u2Q ρ₁ ρ₂ Cdet
  have hfl2 := flRankTwoPolarizedWitness f
  have h32_ne_2 : (2 : ℤ_[5]) ^ 5 ≠ (2 : ℤ_[5]) := fun hEq ↦
    (by norm_num : (30 : ℤ) ≠ 0) (by exact_mod_cast (by linear_combination hEq : (30 : ℤ_[5]) = 0))
  have h5 (z : ℤ_[5]ˣ) :
      PadicInt.toZMod ((z ^ 5 : ℤ_[5]ˣ) : ℤ_[5]) = PadicInt.toZMod (z : ℤ_[5]) := by
    rw [Units.val_pow_eq_pow_val, map_pow, ZMod.pow_card]
  have hmod : PaperLib.scalarExtendGLRep PadicInt.toZMod ρ₁ =
      PaperLib.scalarExtendGLRep PadicInt.toZMod ρ₂ := by
    rw [PaperLib.scalarExtendGLRep_def, PaperLib.scalarExtendGLRep_def, map_diagCharGL,
      map_diagCharGL]
    congr 1; funext i; fin_cases i
    · rfl
    · exact MonoidHom.ext fun g ↦ Units.ext <| by
        change PadicInt.toZMod (((u2 ^ 5) ^ Multiplicative.toAdd g : ℤ_[5]ˣ) : ℤ_[5]) =
          PadicInt.toZMod ((u2 ^ Multiplicative.toAdd g : ℤ_[5]ˣ) : ℤ_[5])
        rw [show ((u2 ^ 5) ^ Multiplicative.toAdd g : ℤ_[5]ˣ) = (u2 ^ Multiplicative.toAdd g) ^ 5 by
          rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast], h5]
  let R := MvPowerSeries (Fin (flFramedDim f 2)) ℤ_[5]
  let φQ : R →ₐ[ℤ_[5]] ℚ_[5] := ⟨(algebraMap ℤ_[5] ℚ_[5]).comp MvPowerSeries.constantCoeff,
    fun r ↦ congrArg (algebraMap ℤ_[5] ℚ_[5]) (MvPowerSeries.constantCoeff_C r)⟩
  let ρ_univ := (GeneralLinearGroup.map (algebraMap ℤ_[5] R)).comp ρ₂
  have hspec : (GeneralLinearGroup.map φQ.toRingHom).comp ρ_univ =
      PaperLib.scalarExtendGLRep (algebraMap ℤ_[5] ℚ_[5]) ρ₂ := MonoidHom.ext fun g ↦ Units.ext <|
    Matrix.ext fun i j ↦ φQ.commutes ((ρ₂ g).val i j)
  have hpowQ (g : Multiplicative ℤ) :
      algebraMap ℤ_[5] ℚ_[5] ((u2 ^ Multiplicative.toAdd g : ℤ_[5]ˣ) : ℤ_[5]) =
        ((u2Q ^ Multiplicative.toAdd g : ℚ_[5]ˣ) : ℚ_[5]) :=
    congrArg Units.val (map_zpow (Units.map (algebraMap ℤ_[5] ℚ_[5]).toMonoidHom) u2 _)
  have htr := changeOfWeight_flSmooth_potDiag_gl_transfer (f := f)
    PadicInt.toZMod continuous_padicFiveToZMod dense_univ (ρ₁ := ρ₁) (ρ₂ := ρ₂)
    continuous_of_discreteTopology continuous_of_discreteTopology (fun g _ ↦ by
      rw [← PaperLib.charpolyRev_scalarExtendGLRep, ← PaperLib.charpolyRev_scalarExtendGLRep, hmod])
    (MonoidHom.id (Multiplicative ℤ))
    (AlgHom.id ℤ_[5] R) Function.surjective_id (fun m _ ↦ ⟨Ideal.Quotient.mkₐ ℤ_[5] _, fun _ ↦ rfl⟩)
    (C₀ := fun S _ _ τ ↦ ∀ g,
      (τ g).val.det = algebraMap ℚ_[5] S ((unitPowHom u2Q g : ℚ_[5]ˣ) : ℚ_[5]))
    (C := Cdet) ρ_univ (fun S _ _ _ ι hι g ↦ by
      change (ι.mapMatrix ((algebraMap ℤ_[5] R).mapMatrix (ρ₂ g).val)).det = _
      rw [← RingHom.map_det, ← RingHom.map_det, ← hι]; congr 1; dsimp only [ρ₂]
      rw [(diagCharGL_charpoly_det_trace _ g).2.2.2.1, Fin.prod_univ_two]; simp [unitPowHom, hpowQ])
    (fun _ _ _ _ _ _ h g ↦ h g.1) φQ φQ hspec (Or.inl ⟨![1, unitPowHom u2Q], by
      rw [hspec, PaperLib.scalarExtendGLRep_def, map_diagCharGL]
      congr 1; funext i; fin_cases i
      · exact MonoidHom.ext fun _ ↦ Units.ext (map_one _)
      · exact MonoidHom.ext fun g ↦ Units.ext (hpowQ g)⟩)
  refine ⟨⟨fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact le_rfl | decide | exact absurd hij (by decide),
      fun k ↦ by fin_cases k <;> decide, funext fun k ↦ by fin_cases k <;> decide, by decide,
      fun hfl ↦ by
        have hbd := ((isInFontaineLaffailleRange_iff_endpoints 5 a₁).mp hfl).2
        have : flWeightWidth a₁ = 11 := by decide
        omega⟩,
    ⟨hfl2.1.1, hfl2.2.1, hfl2.2.2.1, hfl2.2.2.2.1, hfl2.1⟩, h5,
    ⟨by rw [isHeckeCongruentMod_iff_ideal, show (5 : ℤ_[5]) = ((5 : ℕ) : ℤ_[5]) from rfl,
          ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
        intro P; rw [RingHom.mem_ker, map_sub, sub_eq_zero]
        have hev (x : ℤ_[5]) : PadicInt.toZMod (Polynomial.aeval x P) =
            Polynomial.eval₂ PadicInt.toZMod (PadicInt.toZMod x) P := by
          rw [Polynomial.aeval_def,
            Polynomial.hom_eval₂ P (algebraMap ℤ_[5] ℤ_[5]) PadicInt.toZMod x]
          simp [Algebra.algebraMap_self]
        rw [hev, hev, map_pow, ZMod.pow_card], h32_ne_2⟩,
    ⟨fun hEq ↦ h32_ne_2 <| by
        have hdet := congrArg (fun φ : Multiplicative ℤ →* GL (Fin 2) ℤ_[5] ↦
          (φ (Multiplicative.ofAdd 1)).val.det) hEq
        dsimp only [ρ₁, ρ₂] at hdet
        rw [(diagCharGL_charpoly_det_trace _ _).2.2.2.1,
          (diagCharGL_charpoly_det_trace _ _).2.2.2.1, Fin.prod_univ_two, Fin.prod_univ_two] at hdet
        simpa [unitPowHom, u2, padicFiveNatUnit] using hdet,
      hmod, htr.2.2.1, isDomain_mvPowerSeries_fin ℤ_[5] (flFramedDim f 2), htr.2.1⟩⟩
/-- **Concrete Level-Raising Realization on `O[X]/(X(X - ϖ))`** (Wiles 1995; Taylor 2008). -/
theorem levelRaising_quadHecke_uniformizer {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) :
    let T := quadHeckeAlg O ϖ; let π₀ := quadHeckeEvalZero O ϖ; let π_ϖ := quadHeckeEvalRoot O ϖ
    hidaCongruenceIdeal O T π₀ = Ideal.span {ϖ} ∧
      hidaCongruenceIdeal O T π₀ = IsLocalRing.maximalIdeal O ∧
      hidaCongruenceIdeal O T π₀ ≠ ⊤ ∧
      Module.length O (O ⧸ hidaCongruenceIdeal O T π₀) = 1 ∧
      Module.length O (augmentationCotangent O T π₀) = 1 ∧
      IsHeckeCongruentMod ϖ π₀ π_ϖ ∧ π₀ ≠ π_ϖ ∧
      hidaCongruenceIdeal ℤ_[5] (quadHeckeAlg ℤ_[5] 5) (quadHeckeEvalZero ℤ_[5] 5) =
        IsLocalRing.maximalIdeal ℤ_[5] := by
  have hp := quadHeckeAlg_properties (O := O) (a := ϖ) hϖ.ne_zero
  have hmax : Ideal.span {ϖ} = _ := ((irreducible_iff_uniformizer ϖ).mp hϖ).symm
  have hp5 := quadHeckeAlg_properties (a := (5 : ℤ_[5])) (PadicInt.irreducible_p (p := 5)).ne_zero
  exact ⟨hp.2.2.2.1, hp.2.2.2.1.trans hmax,
    by rw [hp.2.2.2.1, hmax]; exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top,
    hp.2.2.2.2.2.2.2.1.trans (addVal_uniformizer hϖ),
    hp.2.2.2.2.2.2.2.2.trans (addVal_uniformizer hϖ), hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
    hp5.2.2.2.1.trans PadicInt.maximalIdeal_eq_span_p.symm⟩
/-- **Sharpness Counterexample (a): Unit Congruence Ideal (`η = O` on `O[X]/(X(X - 1)) ≃ O × O`)**:
unit-separated eigenvalues yield `η = ⊤`, zero length, and no mod-`I` congruence for any `I ≠ ⊤`. -/
theorem sharpness_unitCongruenceIdeal_no_congruence {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) :
    Nonempty (quadHeckeAlg O 1 ≃ₐ[O] O × O) ∧
      hidaCongruenceIdeal O (quadHeckeAlg O 1) (quadHeckeEvalZero O 1) = ⊤ ∧
      hidaCongruenceIdeal O (O × O) (AlgHom.fst O O O) = ⊤ ∧
      Module.length O (O ⧸ hidaCongruenceIdeal O (quadHeckeAlg O 1) (quadHeckeEvalZero O 1)) = 0 ∧
      Module.length O (augmentationCotangent O (quadHeckeAlg O 1) (quadHeckeEvalZero O 1)) = 0 ∧
      ¬ IsHeckeCongruentMod ϖ (quadHeckeEvalZero O 1) (quadHeckeEvalRoot O 1) ∧
      (∀ I : Ideal O, I ≠ ⊤ → ¬ IsHeckeCongruentModIdeal I
        (AlgHom.fst O O O) (AlgHom.snd O O O)) := by
  have hp := quadHeckeAlg_properties (O := O) (a := (1 : O)) one_ne_zero
  let xbar : quadHeckeAlg O 1 := AdjoinRoot.root (X * (X - C (1 : O)))
  exact ⟨⟨AlgEquiv.ofBijective ((quadHeckeEvalZero O 1).prod (quadHeckeEvalRoot O 1))
      ⟨quadHeckeEval_prod_inj one_ne_zero, fun ⟨u, v⟩ ↦
        ⟨algebraMap O (quadHeckeAlg O 1) u + algebraMap O (quadHeckeAlg O 1) (v - u) * xbar,
          Prod.ext (by simp [quadHeckeEvalZero, xbar]) (by simp [quadHeckeEvalRoot, xbar])⟩⟩⟩,
    hp.2.2.2.1.trans Ideal.span_singleton_one, hidaCongruenceIdeal_fst_prod_eq_top O,
    hp.2.2.2.2.2.2.2.1.trans (by simp), hp.2.2.2.2.2.2.2.2.trans (by simp),
    fun hcong ↦ hϖ.not_isUnit (isUnit_of_dvd_one <| by
      simpa [quadHeckeEvalZero, quadHeckeEvalRoot, xbar] using hcong xbar),
    fun I hI hcong ↦ hI (Ideal.eq_top_of_isUnit_mem I (by simpa using hcong (1, 0)) isUnit_one)⟩
/-- **Sharpness Counterexample (b): Distinct Mod-`m` Frobenius Traces Obstruct Shared Residual
Determinant**: distinct residual traces force distinct `ContinuousCharPolyLaw`s and non-equivalent
residual representations. -/
theorem sharpness_distinct_residualTrace_obstructs_charPolyLaw {G O k : Type*} [Group G]
    [TopologicalSpace G] [CommRing O] [TopologicalSpace O] [IsTopologicalRing O]
    [Field k] [TopologicalSpace k] (q : O →+* k) (hq : Continuous q) {n : ℕ}
    {ρ₁ ρ₂ : G →* GL (Fin n) O} (hρ₁ : Continuous fun g ↦ (ρ₁ g).val)
    (hρ₂ : Continuous fun g ↦ (ρ₂ g).val) {g : G}
    (htr : q (matrixTraceFun ρ₁ g) ≠ q (matrixTraceFun ρ₂ g)) :
    (ContinuousCharPolyLaw.ofGLRep ρ₁ hρ₁).map q hq ≠
        (ContinuousCharPolyLaw.ofGLRep ρ₂ hρ₂).map q hq ∧
      ¬ Nonempty ((matrixToLinRep (PaperLib.scalarExtendGLRep q ρ₁)).Equiv
        (matrixToLinRep (PaperLib.scalarExtendGLRep q ρ₂))) := by
  have htr_bar : matrixTraceFun (PaperLib.scalarExtendGLRep q ρ₁) g ≠
      matrixTraceFun (PaperLib.scalarExtendGLRep q ρ₂) g := by
    rwa [(PaperLib.charpoly_trace_det_scalarExtendGLRep q ρ₁ g).2.1,
      (PaperLib.charpoly_trace_det_scalarExtendGLRep q ρ₂ g).2.1]
  refine ⟨fun hEq ↦ htr_bar ?_, fun ⟨e⟩ ↦ htr_bar ?_⟩
  · have hc := congrArg (fun L : ContinuousCharPolyLaw G k n ↦ L.traceFun g) hEq
    change -(((ρ₁ g).val.charpolyRev.map q).coeff 1) =
      -(((ρ₂ g).val.charpolyRev.map q).coeff 1) at hc
    rwa [← PaperLib.charpolyRev_scalarExtendGLRep, ← PaperLib.charpolyRev_scalarExtendGLRep,
      (PaperLib.trace_and_det_of_charpolyRev _).2.2.1,
      (PaperLib.trace_and_det_of_charpolyRev _).2.2.1] at hc
  · rw [← trace_matrixToLinRep, ← trace_matrixToLinRep,
      show matrixToLinRep (PaperLib.scalarExtendGLRep q ρ₂) g =
        e.toLinearEquiv.conj (matrixToLinRep (PaperLib.scalarExtendGLRep q ρ₁) g) from
        LinearMap.ext fun v ↦ by
          have h1 := LinearMap.congr_fun (e.isIntertwining' g) (e.toLinearEquiv.symm v)
          change e.toLinearEquiv (matrixToLinRep (PaperLib.scalarExtendGLRep q ρ₁) g
            (e.toLinearEquiv.symm v)) = matrixToLinRep (PaperLib.scalarExtendGLRep q ρ₂) g
              (e.toLinearEquiv (e.toLinearEquiv.symm v)) at h1
          rw [e.toLinearEquiv.apply_symm_apply] at h1; exact h1.symm, LinearMap.trace_conj']
/-- Concrete mod-$5$ sharpness counterexample: rank-$2$ diagonal $\mathbb{Z}_5$-lifts with
eigenvalues $(1, 2)$ (trace $3 \pmod 5$) and $(1, 3)$ (trace $4 \pmod 5$) obstruct shared residual
determinants. -/
theorem sharpness_distinct_residualTrace_modFive :
    let ρ₁ := diagCharGL ![1, unitPowHom (padicFiveNatUnit 2 (by decide))]
    let ρ₂ := diagCharGL ![1, unitPowHom (padicFiveNatUnit 3 (by decide))]
    (ContinuousCharPolyLaw.ofGLRep ρ₁ continuous_of_discreteTopology).map
        PadicInt.toZMod continuous_padicFiveToZMod ≠
      (ContinuousCharPolyLaw.ofGLRep ρ₂ continuous_of_discreteTopology).map
        PadicInt.toZMod continuous_padicFiveToZMod ∧
    ¬ Nonempty ((matrixToLinRep (PaperLib.scalarExtendGLRep PadicInt.toZMod ρ₁)).Equiv
      (matrixToLinRep (PaperLib.scalarExtendGLRep PadicInt.toZMod ρ₂))) :=
  sharpness_distinct_residualTrace_obstructs_charPolyLaw PadicInt.toZMod continuous_padicFiveToZMod
    continuous_of_discreteTopology continuous_of_discreteTopology
    (g := Multiplicative.ofAdd (1 : ℤ)) (by
      have htr (m : ℕ) (hm : (m : ZMod 5) ≠ 0) :
          matrixTraceFun (diagCharGL ![1, unitPowHom (padicFiveNatUnit m hm)])
            (Multiplicative.ofAdd (1 : ℤ)) = 1 + m := by
        rw [matrixTraceFun_apply, (diagCharGL_charpoly_det_trace _ _).2.2.2.2, Fin.sum_univ_two]
        simp [unitPowHom, padicFiveNatUnit]
      rw [htr 2 (by decide), htr 3 (by decide), map_add, map_one, map_natCast, map_add, map_one,
        map_natCast]; decide)
end ModFiveWitnesses
end ConcreteWitnessesAndSharpness
end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
