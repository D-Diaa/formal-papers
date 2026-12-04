module

public import PaperLib.Algebra.Algebra.Central.Derivation
public import TauCeti.Algebra.Lie.Derivation.Center
public import TauCeti.Algebra.Lie.Quotient
public import TauCeti.RingTheory.HochschildCohomology.Coboundary

import TauCeti.Algebra.Lie.AdjointAction.Basic

/-!
# Associative Derivations, Inner Derivation Ideal, and First Hochschild Cohomology

This module develops the Lie-algebraic and cohomological structure of associative derivations
over a commutative base ring $k$:

1. **Generator extensionality and unit differentiation**:
   Equalizer subalgebra `TauCeti.derivationLieAlgebra.subalgebraEqualizer`, generator extensionality
   `TauCeti.derivationLieAlgebra.ext_of_adjoin_eq_top`, and unit-inverse differentiation
   `TauCeti.derivationLieAlgebra.apply_units_inv`.
2. **Inner derivation ideal and first Hochschild cohomology**:
   Inner derivation Lie ideal `RingTheory.innerDerivationIdeal`, kernel $Z(A)$ via
   `PaperLib.Algebra.ker_toLinearMap_innerDerivation`, canonical $k$-linear isomorphism
   $A / Z(A) \simeq_k \mathrm{InnDer}_k(A)$
   (`RingTheory.quotientCenterEquivInnerDerivationIdeal`), quotient Lie algebra
   `RingTheory.FirstHochschildCohomology k A` equipped with `AddCommGroup`, `Module k`, `LieRing`,
   `LieAlgebra k`, and central `Module (Subalgebra.center k A)` structures, universal quotient
   property `RingTheory.FirstHochschildCohomology.liftQ`, and central restriction
   `RingTheory.FirstHochschildCohomology.restrictCenter`.
3. **Hochschild cochain complex identification and algebra isomorphism invariance**:
   $k$-linear equivalence `RingTheory.hochschildOneCocycleLinearEquiv` onto
   $\ker(\delta^1)$ (`TauCeti.hochschildBimoduleCoboundary k A A 1`) mapping
   `RingTheory.innerDerivationIdeal` onto $\mathrm{im}(\delta^0)$, inducing
   `RingTheory.FirstHochschildCohomology.hochschildBimoduleLinearEquiv`, transport along
   $\varphi : A \simeq_k B$ via `AlgEquiv.derivationLieAlgebraCongr` and
   `RingTheory.FirstHochschildCohomology.congr`, and non-vacuous $M_2(k)$ benchmark witnesses.

## Main declarations

- `TauCeti.derivationLieAlgebra.subalgebraEqualizer`,
  `TauCeti.derivationLieAlgebra.ext_of_adjoin_eq_top`,
  `TauCeti.derivationLieAlgebra.apply_units_inv`
- `RingTheory.innerDerivationIdeal`, `RingTheory.mem_innerDerivationIdeal_iff`,
  `RingTheory.quotientCenterEquivInnerDerivationIdeal`, `RingTheory.FirstHochschildCohomology`,
  `RingTheory.FirstHochschildCohomology.mk`,
  `RingTheory.FirstHochschildCohomology.subsingleton_iff`,
  `RingTheory.FirstHochschildCohomology.liftQ`,
  `RingTheory.FirstHochschildCohomology.restrictCenter`
- `RingTheory.hochschildOneCocycleLinearEquiv`,
  `RingTheory.FirstHochschildCohomology.hochschildBimoduleLinearEquiv`,
  `AlgEquiv.derivationLieAlgebraCongr`, `RingTheory.FirstHochschildCohomology.congr`
- `RingTheory.innerDerivation_matrix_single_ne_zero`,
  `RingTheory.nontrivial_innerDerivationIdeal_matrix_two`
-/

public section

open MulOpposite

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Generator Extensionality and Unit Differentiation -/

namespace TauCeti.derivationLieAlgebra

section EqualizerAndUnits

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- The $k$-subalgebra $\{a \in A \mid D_1(a) = D_2(a)\}$ on which two associative $k$-derivations
$D_1, D_2 \in \mathrm{Der}_k(A)$ agree. -/
def subalgebraEqualizer (D₁ D₂ : derivationLieAlgebra k A) : Subalgebra k A where
  __ := LinearMap.eqLocus (D₁ : Module.End k A) (D₂ : Module.End k A)
  mul_mem' {a b} (ha : (D₁ : Module.End k A) a = _) (hb : (D₁ : Module.End k A) b = _) := by
    change (D₁ : Module.End k A) (a * b) = (D₂ : Module.End k A) (a * b)
    rw [leibniz, leibniz, ha, hb]
  one_mem' := by
    change (D₁ : Module.End k A) 1 = (D₂ : Module.End k A) 1
    rw [apply_one_eq_zero, apply_one_eq_zero]
  algebraMap_mem' r := by
    change (D₁ : Module.End k A) (algebraMap k A r) = (D₂ : Module.End k A) (algebraMap k A r)
    rw [map_algebraMap, map_algebraMap]

/-- Definitional carrier of `TauCeti.derivationLieAlgebra.subalgebraEqualizer`. -/
theorem subalgebraEqualizer_def (D₁ D₂ : derivationLieAlgebra k A) :
    (subalgebraEqualizer D₁ D₂ : Set A) =
      {a : A | (D₁ : Module.End k A) a = (D₂ : Module.End k A) a} := by rfl

@[simp, grind =] theorem mem_subalgebraEqualizer_iff {D₁ D₂ : derivationLieAlgebra k A} {a : A} :
    a ∈ subalgebraEqualizer D₁ D₂ ↔ (D₁ : Module.End k A) a = (D₂ : Module.End k A) a := Iff.rfl

/-- Two associative $k$-derivations agreeing on a $k$-algebra generating set $S \subseteq A$
coincide on all of $A$. -/
theorem ext_of_adjoin_eq_top {S : Set A} (hS : Algebra.adjoin k S = ⊤)
    {D₁ D₂ : derivationLieAlgebra k A}
    (h : ∀ s ∈ S, (D₁ : Module.End k A) s = (D₂ : Module.End k A) s) : D₁ = D₂ := by
  ext a
  have hle : (⊤ : Subalgebra k A) ≤ subalgebraEqualizer D₁ D₂ := hS ▸ Algebra.adjoin_le h
  exact hle Algebra.mem_top

/-- Differentiation of unit inverses: for any derivation $D \in \mathrm{Der}_k(A)$ and unit
$u \in A^\times$, $D(u^{-1}) = -u^{-1} D(u) u^{-1}$. -/
theorem apply_units_inv (D : derivationLieAlgebra k A) (u : Aˣ) :
    (D : Module.End k A) (↑u⁻¹ : A) =
      -(↑u⁻¹ : A) * (D : Module.End k A) (u : A) * (↑u⁻¹ : A) := by
  have h : (D : Module.End k A) ((u : A) * (↑u⁻¹ : A)) = 0 := by
    rw [Units.mul_inv, apply_one_eq_zero]
  rw [leibniz] at h
  have h' := congrArg (fun x ↦ (↑u⁻¹ : A) * x) (eq_neg_of_add_eq_zero_right h)
  simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_neg, neg_mul] using h'

end EqualizerAndUnits

end TauCeti.derivationLieAlgebra

/-! ### 2. Inner Derivation Ideal and First Hochschild Cohomology -/

namespace RingTheory

section InnerDerivationIdeal

variable (k A : Type*) [CommRing k] [Ring A] [Algebra k A]

/-- The Lie ideal $\mathrm{InnDer}_k(A) \subseteq \mathrm{Der}_k(A)$ of inner derivations of an
associative unital $k$-algebra $A$, built directly on the $k$-linear range of
`TauCeti.innerDerivation` via $[D, \mathrm{ad}_u] = \mathrm{ad}_{D(u)}$. -/
def innerDerivationIdeal : LieIdeal k (TauCeti.derivationLieAlgebra k A) where
  __ := LinearMap.range
    (TauCeti.innerDerivation k : A →ₗ⁅k⁆ TauCeti.derivationLieAlgebra k A).toLinearMap
  lie_mem := by
    rintro D _ ⟨u, rfl⟩
    exact ⟨(D : Module.End k A) u, (TauCeti.lie_innerDerivation k D u).symm⟩

/-- The underlying $k$-submodule of `RingTheory.innerDerivationIdeal` is the range of
`TauCeti.innerDerivation`. -/
theorem innerDerivationIdeal_def :
    (innerDerivationIdeal k A).toSubmodule =
      LinearMap.range
        (TauCeti.innerDerivation k : A →ₗ⁅k⁆ TauCeti.derivationLieAlgebra k A).toLinearMap := by
  rfl

variable {k A}

@[simp, grind =] theorem mem_innerDerivationIdeal_iff {D : TauCeti.derivationLieAlgebra k A} :
    D ∈ innerDerivationIdeal k A ↔ ∃ u : A, TauCeti.innerDerivation k u = D := Iff.rfl

/-- Every inner derivation belongs to `RingTheory.innerDerivationIdeal`. -/
theorem innerDerivation_mem_innerDerivationIdeal (u : A) :
    TauCeti.innerDerivation k u ∈ innerDerivationIdeal k A := ⟨u, rfl⟩

/-- Central scalar multiplication preserves `RingTheory.innerDerivationIdeal`:
$z \cdot \mathrm{ad}_u = \mathrm{ad}_{z u}$. -/
theorem center_smul_mem_innerDerivationIdeal (z : Subalgebra.center k A)
    {D : TauCeti.derivationLieAlgebra k A} (hD : D ∈ innerDerivationIdeal k A) :
    z • D ∈ innerDerivationIdeal k A := by
  rcases hD with ⟨u, rfl⟩
  exact ⟨(z : A) * u, (TauCeti.derivationLieAlgebra.center_smul_innerDerivation z u).symm⟩

variable (k A) in
/-- Canonical $k$-linear isomorphism $A / Z(A) \simeq_k \mathrm{InnDer}_k(A)$ induced by
$u \mapsto \mathrm{ad}_u$, using `PaperLib.Algebra.ker_toLinearMap_innerDerivation`. -/
noncomputable def quotientCenterEquivInnerDerivationIdeal :
    (A ⧸ Subalgebra.toSubmodule (Subalgebra.center k A)) ≃ₗ[k] innerDerivationIdeal k A :=
  (Submodule.quotEquivOfEq _ _
      (PaperLib.Algebra.ker_toLinearMap_innerDerivation (R := k) (A := A)).symm).trans
    ((TauCeti.innerDerivation k :
        A →ₗ⁅k⁆ TauCeti.derivationLieAlgebra k A).toLinearMap.quotKerEquivRange)

@[simp, grind =] theorem coe_quotientCenterEquivInnerDerivationIdeal_mk (u : A) :
    ((quotientCenterEquivInnerDerivationIdeal k A (Submodule.Quotient.mk u) :
        innerDerivationIdeal k A) : TauCeti.derivationLieAlgebra k A) =
      TauCeti.innerDerivation k u := by rfl

@[simp, grind =] theorem quotientCenterEquivInnerDerivationIdeal_symm_innerDerivation (u : A) :
    (quotientCenterEquivInnerDerivationIdeal k A).symm
        ⟨TauCeti.innerDerivation k u, innerDerivation_mem_innerDerivationIdeal u⟩ =
      Submodule.Quotient.mk u := by
  apply (quotientCenterEquivInnerDerivationIdeal k A).injective
  rw [LinearEquiv.apply_symm_apply]; rfl

end InnerDerivationIdeal

section FirstHochschildCohomology

variable (k A : Type*) [CommRing k] [Ring A] [Algebra k A]

/-- The first Hochschild cohomology $\mathrm{HH}^1(A) := \mathrm{Der}_k(A) / \mathrm{InnDer}_k(A)$
of an associative unital $k$-algebra $A$, equipped with its quotient $k$-Lie algebra and central
$Z(A)$-module structures. -/
@[expose]
def FirstHochschildCohomology : Type _ :=
  TauCeti.derivationLieAlgebra k A ⧸ innerDerivationIdeal k A

/-- Definitional unfolding of `RingTheory.FirstHochschildCohomology`. -/
theorem FirstHochschildCohomology_def :
    FirstHochschildCohomology k A =
      (TauCeti.derivationLieAlgebra k A ⧸ innerDerivationIdeal k A) := by rfl

namespace FirstHochschildCohomology

/-- Additive group structure on $\mathrm{HH}^1(A)$. -/
instance instAddCommGroup : AddCommGroup (FirstHochschildCohomology k A) :=
  inferInstanceAs (AddCommGroup (TauCeti.derivationLieAlgebra k A ⧸ innerDerivationIdeal k A))

/-- Base $k$-module structure on $\mathrm{HH}^1(A)$. -/
instance instModule : Module k (FirstHochschildCohomology k A) :=
  inferInstanceAs (Module k (TauCeti.derivationLieAlgebra k A ⧸ innerDerivationIdeal k A))

/-- Quotient Lie ring structure on $\mathrm{HH}^1(A)$. -/
instance instLieRing : LieRing (FirstHochschildCohomology k A) :=
  inferInstanceAs (LieRing (TauCeti.derivationLieAlgebra k A ⧸ innerDerivationIdeal k A))

/-- Quotient $k$-Lie algebra structure on $\mathrm{HH}^1(A)$. -/
instance instLieAlgebra : LieAlgebra k (FirstHochschildCohomology k A) :=
  inferInstanceAs (LieAlgebra k (TauCeti.derivationLieAlgebra k A ⧸ innerDerivationIdeal k A))

/-- Canonical quotient $k$-Lie homomorphism $\mathrm{Der}_k(A) \to \mathrm{HH}^1(A)$. -/
def mk : TauCeti.derivationLieAlgebra k A →ₗ⁅k⁆ FirstHochschildCohomology k A :=
  LieIdeal.mkQ (innerDerivationIdeal k A)

/-- Definitional unfolding of `RingTheory.FirstHochschildCohomology.mk`. -/
theorem mk_def : mk k A = LieIdeal.mkQ (innerDerivationIdeal k A) := by rfl

variable {k A}

/-- Every class in $\mathrm{HH}^1(A)$ is represented by an associative $k$-derivation. -/
theorem mk_surjective : Function.Surjective (mk k A) :=
  LieIdeal.surjective_mkQ (innerDerivationIdeal k A)

@[simp, grind =] theorem mk_innerDerivation (u : A) :
    mk k A (TauCeti.innerDerivation k u) = 0 := by
  change (innerDerivationIdeal k A).mkQ (TauCeti.innerDerivation k u) = 0
  rw [LieIdeal.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact innerDerivation_mem_innerDerivationIdeal u

@[simp, grind =] theorem mk_eq_zero_iff {D : TauCeti.derivationLieAlgebra k A} :
    mk k A D = 0 ↔ ∃ u : A, TauCeti.innerDerivation k u = D := by
  change (innerDerivationIdeal k A).mkQ D = 0 ↔ _
  rw [LieIdeal.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact Iff.rfl

/-- Two derivations represent the same class in $\mathrm{HH}^1(A)$ iff their difference is inner. -/
theorem mk_eq_mk_iff {D₁ D₂ : TauCeti.derivationLieAlgebra k A} :
    mk k A D₁ = mk k A D₂ ↔ ∃ u : A, TauCeti.innerDerivation k u = D₁ - D₂ := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]

/-- $\mathrm{HH}^1(A)$ is a subsingleton if and only if every $k$-derivation of $A$ is inner. -/
theorem subsingleton_iff :
    Subsingleton (FirstHochschildCohomology k A) ↔
      ∀ D : TauCeti.derivationLieAlgebra k A, ∃ u : A, D = TauCeti.innerDerivation k u := by
  rw [subsingleton_iff_forall_eq 0]
  refine ⟨fun h D ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨u, hu⟩ := mk_eq_zero_iff.mp (h (mk k A D)); exact ⟨u, hu.symm⟩
  · obtain ⟨D, rfl⟩ := mk_surjective c; obtain ⟨u, rfl⟩ := h D; exact mk_innerDerivation u

variable (k A) in
/-- Scalar action of the center $Z(A)$ on $\mathrm{HH}^1(A)$ descended from
`TauCeti.derivationLieAlgebra.instSMulCenter`. -/
instance instSMulCenter : SMul (Subalgebra.center k A) (FirstHochschildCohomology k A) where
  smul z := Quotient.map' (z • ·) fun D E h ↦ by
    apply (Submodule.quotientRel_def _).mpr; rw [← smul_sub]
    exact center_smul_mem_innerDerivationIdeal z ((Submodule.quotientRel_def _).mp h)

@[simp, grind =] theorem mk_center_smul (z : Subalgebra.center k A)
    (D : TauCeti.derivationLieAlgebra k A) :
    mk k A (z • D) = z • mk k A D := by rfl

variable (k A) in
/-- Induced $Z(A)$-module structure on $\mathrm{HH}^1(A)$. -/
instance instModuleCenter : Module (Subalgebra.center k A) (FirstHochschildCohomology k A) :=
  Function.Surjective.module _ (mk k A).toLinearMap.toAddMonoidHom mk_surjective mk_center_smul

variable (k A) in
/-- Compatibility between the $k$-action and $Z(A)$-action on $\mathrm{HH}^1(A)$. -/
instance instIsScalarTowerCenter :
    IsScalarTower k (Subalgebra.center k A) (FirstHochschildCohomology k A) where
  smul_assoc c z x := by
    obtain ⟨D, rfl⟩ := mk_surjective x
    rw [← mk_center_smul, ← mk_center_smul, ← map_smul]
    congr 1; ext a; simp [Algebra.smul_def, mul_assoc]

/-- Universal property of $\mathrm{HH}^1(A)$ as a quotient Lie algebra: any Lie algebra homomorphism
out of $\mathrm{Der}_k(A)$ vanishing on all inner derivations descends uniquely to
$\mathrm{HH}^1(A)$. -/
def liftQ {L : Type*} [LieRing L] [LieAlgebra k L]
    (f : TauCeti.derivationLieAlgebra k A →ₗ⁅k⁆ L)
    (hf : ∀ u : A, f (TauCeti.innerDerivation k u) = 0) :
    FirstHochschildCohomology k A →ₗ⁅k⁆ L :=
  (innerDerivationIdeal k A).liftQ f <| by rintro _ ⟨u, rfl⟩; exact LieHom.mem_ker.mpr (hf u)

/-- Definitional unfolding of `RingTheory.FirstHochschildCohomology.liftQ`. -/
theorem liftQ_def {L : Type*} [LieRing L] [LieAlgebra k L]
    (f : TauCeti.derivationLieAlgebra k A →ₗ⁅k⁆ L)
    (hf : ∀ u : A, f (TauCeti.innerDerivation k u) = 0) :
    liftQ f hf = (innerDerivationIdeal k A).liftQ f
      (by rintro _ ⟨u, rfl⟩; exact LieHom.mem_ker.mpr (hf u)) := by rfl

@[simp, grind =] theorem liftQ_mk {L : Type*} [LieRing L] [LieAlgebra k L]
    (f : TauCeti.derivationLieAlgebra k A →ₗ⁅k⁆ L)
    (hf : ∀ u : A, f (TauCeti.innerDerivation k u) = 0)
    (D : TauCeti.derivationLieAlgebra k A) : liftQ f hf (mk k A D) = f D :=
  LieHom.congr_fun ((innerDerivationIdeal k A).liftQ_mkQ f _) D

@[ext] theorem lieHom_ext {L : Type*} [LieRing L] [LieAlgebra k L]
    {g₁ g₂ : FirstHochschildCohomology k A →ₗ⁅k⁆ L}
    (h : ∀ D : TauCeti.derivationLieAlgebra k A, g₁ (mk k A D) = g₂ (mk k A D)) : g₁ = g₂ :=
  (innerDerivationIdeal k A).lieHom_qext h

variable (k A) in
/-- Restriction of classes in $\mathrm{HH}^1(A)$ to ordinary derivations of the center $Z(A)$. -/
def restrictCenter :
    FirstHochschildCohomology k A →ₗ⁅k⁆
      Derivation k (Subalgebra.center k A) (Subalgebra.center k A) :=
  liftQ (TauCeti.derivationLieAlgebra.restrictCenter k A)
    (TauCeti.derivationLieAlgebra.restrictCenter_innerDerivation (R := k))

/-- Definitional unfolding of `RingTheory.FirstHochschildCohomology.restrictCenter`. -/
theorem restrictCenter_def :
    restrictCenter k A =
      liftQ (TauCeti.derivationLieAlgebra.restrictCenter k A)
        (TauCeti.derivationLieAlgebra.restrictCenter_innerDerivation (R := k)) := by rfl

@[simp, grind =] theorem restrictCenter_mk (D : TauCeti.derivationLieAlgebra k A) :
    restrictCenter k A (mk k A D) =
      TauCeti.derivationLieAlgebra.restrictCenter k A D := liftQ_mk _ _ D

end FirstHochschildCohomology
end FirstHochschildCohomology

/-! ### 3. Hochschild Cochain Identification and Algebra Isomorphism Invariance -/

section HochschildCochainIdentification

variable (k A : Type*) [CommRing k] [Ring A] [Algebra k A]

variable {k A} in
/-- Evaluating $\delta^0$ (`TauCeti.hochschildBimoduleCoboundary k A A 0`) on the $0$-cochain with
constant value $u \in A$ yields the $1$-cochain of $\mathrm{ad}_{-u}$. -/
theorem hochschildBimoduleCoboundary_zero_constOfIsEmpty_eq_innerDerivation (u : A) :
    TauCeti.hochschildBimoduleCoboundary k A A 0
        (MultilinearMap.constOfIsEmpty (RingHom.id k) _ u) =
      MultilinearMap.ofSubsingletonₗ k (RingHom.id k) A A (0 : Fin 1)
        (TauCeti.innerDerivation k (-u)) := by
  ext a
  rw [TauCeti.hochschildBimoduleCoboundary_constOfIsEmpty]
  have ha : a = fun _ ↦ a 0 := funext fun i ↦ congrArg a (Fin.eq_zero i)
  conv_rhs => rw [ha]
  simp [Ring.lie_def, sub_eq_add_neg]

variable {k A} in
/-- An endomorphism $f \in \mathrm{End}_k(A)$ lies in `TauCeti.derivationLieAlgebra k A` if and only
if its associated $1$-cochain lies in $\ker(\delta^1)$. -/
theorem mem_ker_hochschildBimoduleCoboundary_one_iff (f : Module.End k A) :
    MultilinearMap.ofSubsingletonₗ k (RingHom.id k) A A (0 : Fin 1) f ∈
        LinearMap.ker (TauCeti.hochschildBimoduleCoboundary k A A 1) ↔
      f ∈ TauCeti.derivationLieAlgebra k A := by
  rw [LinearMap.mem_ker, MultilinearMap.ofSubsingletonₗ_apply,
    TauCeti.hochschildBimoduleCoboundary_ofSubsingleton_eq_zero_iff,
    TauCeti.mem_derivationLieAlgebra]
  refine forall₂_congr fun x y ↦ ?_
  simp only [smul_eq_mul, op_smul_eq_mul, add_comm (x * f y)]

/-- Canonical $k$-linear isomorphism $\mathrm{Der}_k(A) \simeq_k \ker(\delta^1)$ identifying
associative $k$-derivations with degree-one Hochschild cocycles of $A$ with coefficients in the
diagonal bimodule $A$. -/
def hochschildOneCocycleLinearEquiv :
    TauCeti.derivationLieAlgebra k A ≃ₗ[k]
      LinearMap.ker (TauCeti.hochschildBimoduleCoboundary k A A 1) where
  toFun D :=
    ⟨MultilinearMap.ofSubsingletonₗ k (RingHom.id k) A A (0 : Fin 1) (D : Module.End k A),
      (mem_ker_hochschildBimoduleCoboundary_one_iff (D : Module.End k A)).mpr D.2⟩
  map_add' D₁ D₂ := Subtype.ext
    (map_add (MultilinearMap.ofSubsingletonₗ k (RingHom.id k) A A (0 : Fin 1)) _ _)
  map_smul' c D := Subtype.ext
    (map_smul (MultilinearMap.ofSubsingletonₗ k (RingHom.id k) A A (0 : Fin 1)) c _)
  invFun ψ := ⟨(MultilinearMap.ofSubsingletonₗ k (RingHom.id k) A A (0 : Fin 1)).symm ψ.1,
    (mem_ker_hochschildBimoduleCoboundary_one_iff _).mp
      (by simpa only [LinearEquiv.apply_symm_apply] using ψ.2)⟩
  left_inv _ := Subtype.ext
    ((MultilinearMap.ofSubsingletonₗ k (RingHom.id k) A A (0 : Fin 1)).symm_apply_apply _)
  right_inv ψ := Subtype.ext
    ((MultilinearMap.ofSubsingletonₗ k (RingHom.id k) A A (0 : Fin 1)).apply_symm_apply ψ.1)

variable {k A} in
/-- Underlying $1$-cochain of `RingTheory.hochschildOneCocycleLinearEquiv k A D`. -/
theorem hochschildOneCocycleLinearEquiv_def (D : TauCeti.derivationLieAlgebra k A) :
    (hochschildOneCocycleLinearEquiv k A D :
        MultilinearMap (RingHom.id k) (fun _ : Fin 1 ↦ A) A) =
      MultilinearMap.ofSubsingletonₗ k (RingHom.id k) A A (0 : Fin 1)
        (D : Module.End k A) := by rfl

@[simp, grind =] theorem hochschildOneCocycleLinearEquiv_apply
    (D : TauCeti.derivationLieAlgebra k A) (a : Fin 1 → A) :
    (hochschildOneCocycleLinearEquiv k A D :
        MultilinearMap (RingHom.id k) (fun _ : Fin 1 ↦ A) A) a = (D : Module.End k A) (a 0) := by
  have ha : a = fun _ ↦ a 0 := funext fun i ↦ congrArg a (Fin.eq_zero i)
  conv_lhs => rw [ha]
  simp [hochschildOneCocycleLinearEquiv_def]

@[simp, grind =] theorem hochschildOneCocycleLinearEquiv_symm_apply
    (ψ : LinearMap.ker (TauCeti.hochschildBimoduleCoboundary k A A 1)) (x : A) :
    ((hochschildOneCocycleLinearEquiv k A).symm ψ : Module.End k A) x =
      ψ.1 (fun _ ↦ x) := by rfl

/-- Under `RingTheory.hochschildOneCocycleLinearEquiv`, the inner derivation ideal maps onto the
submodule of degree-zero Hochschild coboundaries $\mathrm{im}(\delta^0) \subseteq \ker(\delta^1)$.
-/
theorem map_innerDerivationIdeal_hochschildOneCocycle :
    (innerDerivationIdeal k A).toSubmodule.map
        (hochschildOneCocycleLinearEquiv k A).toLinearMap =
      (LinearMap.range (TauCeti.hochschildBimoduleCoboundary k A A 0)).comap
        (LinearMap.ker (TauCeti.hochschildBimoduleCoboundary k A A 1)).subtype := by
  ext ψ
  rw [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨D, ⟨u, rfl⟩, rfl⟩
    refine ⟨MultilinearMap.constOfIsEmpty (RingHom.id k) _ (-u), ?_⟩
    rw [hochschildBimoduleCoboundary_zero_constOfIsEmpty_eq_innerDerivation, neg_neg]; rfl
  · rintro ⟨φ, hφ⟩
    have hconst : φ = MultilinearMap.constOfIsEmpty (RingHom.id k) _ (φ Fin.elim0) := by
      ext x; exact congrArg φ (Subsingleton.elim x Fin.elim0)
    rw [hconst, hochschildBimoduleCoboundary_zero_constOfIsEmpty_eq_innerDerivation] at hφ
    exact ⟨TauCeti.innerDerivation k (-φ Fin.elim0), innerDerivation_mem_innerDerivationIdeal _,
      Subtype.ext hφ⟩

/-- Canonical $k$-linear isomorphism $\mathrm{HH}^1(A) \simeq_k \ker(\delta^1) /
\mathrm{im}(\delta^0)$ with the first cohomology of `TauCeti.hochschildBimoduleCoboundary k A A`. -/
noncomputable def FirstHochschildCohomology.hochschildBimoduleLinearEquiv :
    FirstHochschildCohomology k A ≃ₗ[k]
      ↥(LinearMap.ker (TauCeti.hochschildBimoduleCoboundary k A A 1)) ⧸
        (LinearMap.range (TauCeti.hochschildBimoduleCoboundary k A A 0)).comap
          (LinearMap.ker (TauCeti.hochschildBimoduleCoboundary k A A 1)).subtype :=
  Submodule.Quotient.equiv (innerDerivationIdeal k A).toSubmodule _
    (hochschildOneCocycleLinearEquiv k A)
    (map_innerDerivationIdeal_hochschildOneCocycle k A)

/-- Definitional characterization of
`RingTheory.FirstHochschildCohomology.hochschildBimoduleLinearEquiv`. -/
theorem FirstHochschildCohomology.hochschildBimoduleLinearEquiv_def :
    FirstHochschildCohomology.hochschildBimoduleLinearEquiv k A =
      Submodule.Quotient.equiv (innerDerivationIdeal k A).toSubmodule _
        (hochschildOneCocycleLinearEquiv k A)
        (map_innerDerivationIdeal_hochschildOneCocycle k A) := by rfl

@[simp, grind =] theorem FirstHochschildCohomology.hochschildBimoduleLinearEquiv_mk
    (D : TauCeti.derivationLieAlgebra k A) :
    FirstHochschildCohomology.hochschildBimoduleLinearEquiv k A
        (FirstHochschildCohomology.mk k A D) =
      Submodule.Quotient.mk (hochschildOneCocycleLinearEquiv k A D) := by rfl

@[simp, grind =] theorem FirstHochschildCohomology.hochschildBimoduleLinearEquiv_symm_mk
    (ψ : LinearMap.ker (TauCeti.hochschildBimoduleCoboundary k A A 1)) :
    (FirstHochschildCohomology.hochschildBimoduleLinearEquiv k A).symm (Submodule.Quotient.mk ψ) =
      FirstHochschildCohomology.mk k A
        ((hochschildOneCocycleLinearEquiv k A).symm ψ) := by rfl

end HochschildCochainIdentification

end RingTheory

namespace AlgEquiv
section DerivationCongr

variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- Any $k$-algebra isomorphism $\varphi : A \simeq_k B$ induces a $k$-Lie algebra isomorphism
$\mathrm{Der}_k(A) \simeq_k \mathrm{Der}_k(B)$, $D \mapsto \varphi \circ D \circ \varphi^{-1}$. -/
def derivationLieAlgebraCongr (φ : A ≃ₐ[k] B) :
    TauCeti.derivationLieAlgebra k A ≃ₗ⁅k⁆ TauCeti.derivationLieAlgebra k B :=
  TauCeti.derivationLieAlgebraCongr φ.toLinearEquiv φ.map_mul

/-- Definitional unfolding of `AlgEquiv.derivationLieAlgebraCongr`. -/
theorem derivationLieAlgebraCongr_def (φ : A ≃ₐ[k] B) :
    φ.derivationLieAlgebraCongr =
      TauCeti.derivationLieAlgebraCongr φ.toLinearEquiv φ.map_mul := by rfl

@[simp, grind =] theorem derivationLieAlgebraCongr_apply (φ : A ≃ₐ[k] B)
    (D : TauCeti.derivationLieAlgebra k A) (b : B) :
    (φ.derivationLieAlgebraCongr D : Module.End k B) b =
      φ ((D : Module.End k A) (φ.symm b)) :=
  TauCeti.derivationLieAlgebraCongr_apply φ.toLinearEquiv φ.map_mul D b

@[simp, grind =] theorem derivationLieAlgebraCongr_symm_apply (φ : A ≃ₐ[k] B)
    (D : TauCeti.derivationLieAlgebra k B) (a : A) :
    (φ.derivationLieAlgebraCongr.symm D : Module.End k A) a =
      φ.symm ((D : Module.End k B) (φ a)) :=
  TauCeti.derivationLieAlgebraCongr_symm_apply φ.toLinearEquiv φ.map_mul D a

/-- The inverse of `φ.derivationLieAlgebraCongr` is `φ.symm.derivationLieAlgebraCongr`. -/
theorem derivationLieAlgebraCongr_symm (φ : A ≃ₐ[k] B) :
    φ.derivationLieAlgebraCongr.symm = φ.symm.derivationLieAlgebraCongr := by ext D a; simp

@[simp, grind =] theorem derivationLieAlgebraCongr_refl :
    (AlgEquiv.refl : A ≃ₐ[k] A).derivationLieAlgebraCongr = LieEquiv.refl := by ext D a; simp

/-- Functoriality of `AlgEquiv.derivationLieAlgebraCongr` under composition. -/
theorem derivationLieAlgebraCongr_trans {C : Type*} [Ring C] [Algebra k C]
    (φ : A ≃ₐ[k] B) (ψ : B ≃ₐ[k] C) :
    (φ.trans ψ).derivationLieAlgebraCongr =
      φ.derivationLieAlgebraCongr.trans ψ.derivationLieAlgebraCongr := by ext D c; simp

/-- Transporting an inner derivation $\mathrm{ad}_u$ along $\varphi : A \simeq_k B$ yields
$\mathrm{ad}_{\varphi(u)}$. -/
@[simp, grind =] theorem derivationLieAlgebraCongr_innerDerivation (φ : A ≃ₐ[k] B) (u : A) :
    φ.derivationLieAlgebraCongr (TauCeti.innerDerivation k u) =
      TauCeti.innerDerivation k (φ u) := by ext b; simp [Ring.lie_def]

end DerivationCongr
end AlgEquiv

namespace RingTheory.FirstHochschildCohomology
section Congr
variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

private lemma mk_comp_derivationLieAlgebraCongr_innerDerivation (φ : A ≃ₐ[k] B) (u : A) :
    ((mk k B).comp φ.derivationLieAlgebraCongr.toLieHom) (TauCeti.innerDerivation k u) = 0 := by
  simp

private def congrHom (φ : A ≃ₐ[k] B) :
    FirstHochschildCohomology k A →ₗ⁅k⁆ FirstHochschildCohomology k B :=
  liftQ ((mk k B).comp φ.derivationLieAlgebraCongr.toLieHom)
    (mk_comp_derivationLieAlgebraCongr_innerDerivation φ)

/-- Algebra isomorphism invariance of $\mathrm{HH}^1$: any $k$-algebra isomorphism
$\varphi : A \simeq_k B$ induces a $k$-Lie algebra isomorphism
$\mathrm{HH}^1(A) \simeq_k \mathrm{HH}^1(B)$, $[D] \mapsto [\varphi \circ D \circ \varphi^{-1}]$. -/
def congr (φ : A ≃ₐ[k] B) :
    FirstHochschildCohomology k A ≃ₗ⁅k⁆ FirstHochschildCohomology k B where
  __ := congrHom φ
  invFun := congrHom φ.symm
  left_inv x := by
    obtain ⟨D, rfl⟩ := mk_surjective x
    change congrHom φ.symm (congrHom φ (mk k A D)) = mk k A D
    simp only [congrHom, liftQ_mk, LieHom.comp_apply, LieEquiv.coe_toLieHom]
    congr 1; ext a; simp
  right_inv y := by
    obtain ⟨D, rfl⟩ := mk_surjective y
    change congrHom φ (congrHom φ.symm (mk k B D)) = mk k B D
    simp only [congrHom, liftQ_mk, LieHom.comp_apply, LieEquiv.coe_toLieHom]
    congr 1; ext b; simp

/-- Underlying `LieHom` characterization of `RingTheory.FirstHochschildCohomology.congr`. -/
theorem congr_def (φ : A ≃ₐ[k] B) :
    (congr φ).toLieHom =
      liftQ ((mk k B).comp φ.derivationLieAlgebraCongr.toLieHom) (fun u ↦ by simp) := by rfl

@[simp, grind =] theorem congr_mk (φ : A ≃ₐ[k] B) (D : TauCeti.derivationLieAlgebra k A) :
    congr φ (mk k A D) = mk k B (φ.derivationLieAlgebraCongr D) :=
  liftQ_mk ((mk k B).comp φ.derivationLieAlgebraCongr.toLieHom)
    (mk_comp_derivationLieAlgebraCongr_innerDerivation φ) D

@[simp, grind =] theorem congr_symm (φ : A ≃ₐ[k] B) : (congr φ).symm = congr φ.symm := by
  ext x; obtain ⟨D, rfl⟩ := mk_surjective x
  change congrHom φ.symm (mk k B D) = congr φ.symm (mk k B D)
  rw [congr_mk]; exact liftQ_mk _ _ D

@[simp, grind =] theorem congr_refl : congr (AlgEquiv.refl : A ≃ₐ[k] A) = LieEquiv.refl := by
  ext x; obtain ⟨D, rfl⟩ := mk_surjective x; simp

/-- Functoriality of `RingTheory.FirstHochschildCohomology.congr` under composition. -/
theorem congr_trans {C : Type*} [Ring C] [Algebra k C] (φ : A ≃ₐ[k] B) (ψ : B ≃ₐ[k] C) :
    congr (φ.trans ψ) = (congr φ).trans (congr ψ) := by
  ext x; obtain ⟨D, rfl⟩ := mk_surjective x; simp [AlgEquiv.derivationLieAlgebraCongr_trans]

end Congr
end RingTheory.FirstHochschildCohomology

/-! ### 4. Non-Vacuous Matrix Benchmark Witness -/

namespace RingTheory
section MatrixWitness

variable (k : Type*) [CommRing k] [Nontrivial k]

/-- On $M_2(k)$ over any nontrivial commutative ring $k$, the elementary matrix $E_{01}$ induces a
nonzero inner derivation ($\mathrm{ad}_{E_{01}}(E_{11}) = E_{01} \neq 0$). -/
theorem innerDerivation_matrix_single_ne_zero :
    TauCeti.innerDerivation k (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : k)) ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun (congrArg Subtype.val h)
    (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : k))
  have h01 := congrFun (congrFun h1 0) 1
  simp [Ring.lie_def, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne] at h01

/-- For any nontrivial commutative ring $k$, the inner derivation ideal
`RingTheory.innerDerivationIdeal k (Matrix (Fin 2) (Fin 2) k)` is nontrivial. -/
theorem nontrivial_innerDerivationIdeal_matrix_two :
    Nontrivial (innerDerivationIdeal k (Matrix (Fin 2) (Fin 2) k)) :=
  ⟨⟨⟨TauCeti.innerDerivation k (Matrix.single 0 1 1),
      innerDerivation_mem_innerDerivationIdeal _⟩, 0,
    fun h ↦ innerDerivation_matrix_single_ne_zero k (congrArg Subtype.val h)⟩⟩

end MatrixWitness
end RingTheory
