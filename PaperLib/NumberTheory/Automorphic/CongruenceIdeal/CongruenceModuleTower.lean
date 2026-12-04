/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Quotient.Card
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Hida Congruence Modules, Subdirect Fiber-Product Hecke Algebras, and Eisenstein Towers

This module develops the commutative-algebraic theory of Hida's congruence modules, subdirect
fiber-product Hecke algebras $A \times_C B$, mutual cuspidal and Eisenstein congruence ideals,
multi-eigenform congruence filtrations, compatible $p^v$-adic Eisenstein congruence towers, and
hypothesis-sharpness counterexamples when a component projection fails to be surjective.

Given a commutative base ring $\mathcal{O}$ and $\mathcal{O}$-algebra homomorphisms
$\pi_A : A \to C$ and $\pi_B : B \to C$ (modeling a cuspidal Hecke algebra $A = \mathbb{T}^0$,
$B = \mathcal{O}$, and the congruence ring $C = \mathbb{T}^0 / I_{\mathrm{Eis}}$),
the fiber-product Hecke $\mathcal{O}$-subalgebra
\[
  A \times_C B = \{ (a, b) \in A \times B \mid \pi_A(a) = \pi_B(b) \}
\]
carries canonical projections $\mathrm{fstProj} : A \times_C B \to A$ and
$\mathrm{sndProj} : A \times_C B \to B$. Pushing the kernel of each projection along the opposite
projection yields the mutual congruence ideals $I_A \subseteq A$ and $I_B \subseteq B$. When both
$\pi_A$ and $\pi_B$ are surjective, Hida's isomorphism triple identifies $A / I_A \simeq C$,
$B / I_B \simeq C$, and the cokernel $(A \times B) / (A \times_C B) \simeq_{\mathcal{O}} C$.

## Main declarations

- `heckeFiberProduct`, `mem_heckeFiberProduct_iff`, `mk_mem_heckeFiberProduct_iff`, `fstProj`,
  `fstProj_apply`, `sndProj`, `sndProj_apply`, `congProj`, `congProj_apply_eq_fst`,
  `congProj_apply_eq_snd`, `inclFiber`, `inclFiber_apply`, `inclFiber_injective`,
  `range_inclFiber`, `comp_fstProj_eq_comp_sndProj`, `heckeFiberProductLift`,
  `fstProj_comp_heckeFiberProductLift`, `sndProj_comp_heckeFiberProductLift`,
  `heckeFiberProductLift_unique`, `heckeFiberProductSwapEquiv`: fiber-product Hecke
  $\mathcal{O}$-subalgebra, projections, universal pullback property, and swap symmetry.
- `fstProj_surjective`, `sndProj_surjective`, `congProj_surjective`, `mem_ker_fstProj_iff`,
  `mem_ker_sndProj_iff`, `mem_ker_congProj_iff`, `zeroLeftFiber`, `zeroRightFiber`,
  `ker_fstProj_inf_ker_sndProj_eq_bot`, `ker_fstProj_sup_ker_sndProj_eq_ker_congProj`,
  `kerFstProjEquiv`, `kerSndProjEquiv`: subdirect surjectivity and explicit kernel
  identifications.
- `congruenceIdealA`, `congruenceIdealB`, `congruenceIdealA_eq_ker`, `congruenceIdealB_eq_ker`,
  `coe_congruenceIdealA_eq_image`, `coe_congruenceIdealB_eq_image`, `congruenceQuotientEquivA`,
  `congruenceQuotientEquivA_mk`, `congruenceQuotientAlgEquivA`, `congruenceQuotientAlgEquivA_mk`,
  `congruenceQuotientEquivB`, `congruenceQuotientEquivB_mk`, `congruenceQuotientAlgEquivB`,
  `congruenceQuotientAlgEquivB_mk`, `cuspidalEisensteinQuotientEquiv`, `congruenceDiffMap`,
  `congruenceDiffMap_apply`, `ker_congruenceDiffMap`, `congruenceDiffMap_surjective_left`,
  `congruenceDiffMap_surjective_right`, `congruenceCokernelEquiv`, `congruenceCokernelEquiv_mk`,
  `finite_congruenceQuotientA_iff`, `finite_congruenceQuotientB_iff`,
  `finite_congruenceCokernel_iff`, `card_congruenceQuotientA_eq`, `card_congruenceQuotientB_eq`,
  `card_congruenceCokernel_eq`, `hida_congruence_cardinality_triple`: mutual congruence ideals and
  Hida's fundamental congruence module isomorphism triple.
- `eisensteinHeckeAlgebra`, `eisensteinAugmentation`, `eisensteinIdeal`, `eisensteinIdeal_eq_ker`,
  `hecke_eigenvalue_congruence`, `eisensteinCongruenceModuleEquiv`: Eisenstein augmentation
  specialization $B = \mathcal{O}$.
- `intModPowAlgHom`, `intModPowAlgHom_surjective`, `intEisensteinFiberProduct`,
  `intEisensteinIdeal`, `mem_intEisensteinFiberProduct_iff`, `coe_intEisensteinFiberProduct`,
  `intEisensteinIdeal_eq_span`, `finite_quotient_intEisensteinIdeal`,
  `card_quotient_intEisensteinIdeal`, `card_intEisensteinCokernel`, `card_quotient_eq_mul_of_le`,
  `card_quotient_filtration_prod`, `sequentialCuspidalAlgebra`,
  `mem_sequentialCuspidalAlgebra_iff`, `sequentialDiffMap`, `sequentialDiffMap_apply`,
  `ker_sequentialDiffMap`, `sequentialDiffMap_surjective`, `sequentialCuspidalCokernelEquiv`,
  `card_sequentialCuspidalCokernel`, `card_sequentialCuspidalCokernel_primePow`: integral
  $\mathbb{Z} \times_{\mathbb{Z}/p^v\mathbb{Z}} \mathbb{Z}$ and multi-eigenform realizations with
  exact-sequence cardinality multiplicativity.
- `heckeFiberProduct_le_of_tower`, `towerFiberInclusion`, `congruenceIdealA_le_of_tower`,
  `congruenceIdealB_le_of_tower`, `towerQuotientAlgHomA`, `towerQuotientRingHomA`,
  `towerQuotientRingHomA_surjective`, `congruenceQuotientEquivA_tower_comm`, `towerCokernelMap`,
  `towerCokernelMap_surjective`, `congruenceCokernelEquiv_tower_comm`,
  `card_congruenceQuotientA_dvd_of_tower`, `card_congruenceQuotientA_le_of_tower`,
  `zmodPowTransition`, `zmodPowTransitionAlgHom`, `zmodPowTransition_surjective`,
  `zmodPowTransition_refl`, `zmodPowTransition_trans`, `intEisensteinFiberProduct_antitone`,
  `intEisensteinIdeal_antitone`, `padic_eisenstein_tower_compatibility`,
  `zmodPow_congruence_tower_growth`: compatible $p$-adic Eisenstein congruence towers and monotone
  cardinality growth.
- `DualZModPoly`, `dualZModPolyEquivProd`, `card_dualZModPoly`, `counterexampleProjA`,
  `counterexampleProjB`, `counterexampleProjA_surjective`, `not_surjective_counterexampleProjB`,
  `not_surjective_fstProj_counterexample`, `card_congruenceQuotientA_counterexample`,
  `card_congruenceQuotientB_counterexample`,
  `nonsurjectiveProjection_congruenceMismatch_counterexample`: sharpness counterexample
  $A = \mathbb{Z}[X]$, $B = \mathbb{Z}$, $C = (\mathbb{Z}/p\mathbb{Z})[X]/(X^2)$.

## References

- H. Hida (1986), *Iwasawa modules attached to congruences of cusp forms*, Invent. Math. 85,
  545--613.
- H. Hida (2000), *Geometric Modular Forms and Elliptic Curves*, World Scientific, Section 3.3.
- T. Berger and K. Klosin (2013), *On deformation rings of residually reducible Galois
  representations and $R = T$ theorems*, Math. Ann. 355, 481--518.
- E. Urban (2014), *Nearly overconvergent modular forms*, and C. Skinner and E. Urban (2014),
  *The Iwasawa Main Conjectures for $\mathrm{GL}_2$*, Invent. Math. 195, 1--277.
-/

public section

namespace PaperLib.NumberTheory.Automorphic.CongruenceIdeal.CongruenceModule

/-!
### 1. Subdirect Fiber-Product Hecke Algebras and Kernel Decomposition
-/

section FiberProduct

variable {O A B C : Type*} [CommRing O] [CommRing A] [CommRing B] [CommRing C]
  [Algebra O A] [Algebra O B] [Algebra O C]

/-- The fiber-product Hecke `O`-subalgebra `A ×_C B ⊆ A × B` of pairs with `π_A a = π_B b`. -/
@[expose]
def heckeFiberProduct (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) : Subalgebra O (A × B) where
  carrier := {x : A × B | π_A x.1 = π_B x.2}
  mul_mem' {x y} hx hy := by
    change π_A (x.1 * y.1) = π_B (x.2 * y.2)
    rw [map_mul, map_mul, hx, hy]
  one_mem' := (map_one π_A).trans (map_one π_B).symm
  add_mem' {x y} hx hy := by
    change π_A (x.1 + y.1) = π_B (x.2 + y.2)
    rw [map_add, map_add, hx, hy]
  zero_mem' := (map_zero π_A).trans (map_zero π_B).symm
  algebraMap_mem' r := (AlgHom.commutes π_A r).trans (AlgHom.commutes π_B r).symm

/-- Membership in `heckeFiberProduct π_A π_B` holds if and only if `π_A x.1 = π_B x.2`. -/
@[scoped simp]
theorem mem_heckeFiberProduct_iff (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) {x : A × B} :
    x ∈ heckeFiberProduct π_A π_B ↔ π_A x.1 = π_B x.2 := Iff.rfl

/-- Explicit pair membership criterion `(a, b) ∈ heckeFiberProduct π_A π_B ↔ π_A a = π_B b`. -/
theorem mk_mem_heckeFiberProduct_iff (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) {a : A} {b : B} :
    (a, b) ∈ heckeFiberProduct π_A π_B ↔ π_A a = π_B b := Iff.rfl

/-- Canonical first-factor `O`-algebra projection `A ×_C B →ₐ[O] A` (cuspidal restriction). -/
@[expose]
def fstProj (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) : heckeFiberProduct π_A π_B →ₐ[O] A :=
  (AlgHom.fst O A B).comp (heckeFiberProduct π_A π_B).val

/-- Canonical second-factor `O`-algebra projection `A ×_C B →ₐ[O] B` (Eisenstein character). -/
@[expose]
def sndProj (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) : heckeFiberProduct π_A π_B →ₐ[O] B :=
  (AlgHom.snd O A B).comp (heckeFiberProduct π_A π_B).val

/-- Common congruence reduction `A ×_C B →ₐ[O] C` sending `(a, b)` to `π_A a = π_B b`. -/
@[expose]
def congProj (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) : heckeFiberProduct π_A π_B →ₐ[O] C :=
  π_A.comp (fstProj π_A π_B)

/-- Canonical `O`-linear embedding of `heckeFiberProduct π_A π_B` into `A × B`. -/
@[expose]
def inclFiber (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) : heckeFiberProduct π_A π_B →ₗ[O] A × B :=
  (heckeFiberProduct π_A π_B).toSubmodule.subtype

/-- Evaluating `fstProj` extracts the first coordinate of the underlying pair. -/
@[simp]
theorem fstProj_apply (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) (x : heckeFiberProduct π_A π_B) :
    fstProj π_A π_B x = x.1.1 := rfl

/-- Evaluating `sndProj` extracts the second coordinate of the underlying pair. -/
@[simp]
theorem sndProj_apply (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) (x : heckeFiberProduct π_A π_B) :
    sndProj π_A π_B x = x.1.2 := rfl

/-- Evaluating `congProj` via the first factor gives `π_A x.1.1`. -/
@[simp]
theorem congProj_apply_eq_fst (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (x : heckeFiberProduct π_A π_B) : congProj π_A π_B x = π_A x.1.1 := rfl

/-- Evaluating `congProj` agrees with `π_B x.1.2` by the fiber-product defining relation. -/
theorem congProj_apply_eq_snd (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (x : heckeFiberProduct π_A π_B) : congProj π_A π_B x = π_B x.1.2 := x.2

/-- Evaluating `inclFiber` returns the underlying element in `A × B`. -/
@[simp]
theorem inclFiber_apply (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) (x : heckeFiberProduct π_A π_B) :
    inclFiber π_A π_B x = x.1 := rfl

/-- The canonical embedding `inclFiber` into `A × B` is injective. -/
theorem inclFiber_injective (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) :
    Function.Injective (inclFiber π_A π_B) :=
  Submodule.subtype_injective (heckeFiberProduct π_A π_B).toSubmodule

/-- The linear range of `inclFiber` is the underlying `O`-submodule of `heckeFiberProduct`. -/
@[scoped simp]
theorem range_inclFiber (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) :
    LinearMap.range (inclFiber π_A π_B) = (heckeFiberProduct π_A π_B).toSubmodule :=
  Submodule.range_subtype (heckeFiberProduct π_A π_B).toSubmodule

/-- The fiber-product projections commute over `C`: `π_A ∘ fstProj = π_B ∘ sndProj`. -/
theorem comp_fstProj_eq_comp_sndProj (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) :
    π_A.comp (fstProj π_A π_B) = π_B.comp (sndProj π_A π_B) := by
  ext x
  exact x.2

/-- Universal pullback lift of compatible `O`-algebra maps `f : D →ₐ[O] A` and `g : D →ₐ[O] B`
into `heckeFiberProduct π_A π_B`. -/
@[expose]
def heckeFiberProductLift {D : Type*} [CommRing D] [Algebra O D]
    (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (f : D →ₐ[O] A) (g : D →ₐ[O] B) (hfg : π_A.comp f = π_B.comp g) :
    D →ₐ[O] heckeFiberProduct π_A π_B where
  toFun d := ⟨(f d, g d), AlgHom.congr_fun hfg d⟩
  map_one' := Subtype.ext (Prod.ext (map_one f) (map_one g))
  map_mul' x y := Subtype.ext (Prod.ext (map_mul f x y) (map_mul g x y))
  map_zero' := Subtype.ext (Prod.ext (map_zero f) (map_zero g))
  map_add' x y := Subtype.ext (Prod.ext (map_add f x y) (map_add g x y))
  commutes' r := Subtype.ext (Prod.ext (AlgHom.commutes f r) (AlgHom.commutes g r))

/-- Composing `fstProj` with `heckeFiberProductLift` recovers the first morphism `f`. -/
@[scoped simp]
theorem fstProj_comp_heckeFiberProductLift {D : Type*} [CommRing D] [Algebra O D]
    (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (f : D →ₐ[O] A) (g : D →ₐ[O] B) (hfg : π_A.comp f = π_B.comp g) :
    (fstProj π_A π_B).comp (heckeFiberProductLift π_A π_B f g hfg) = f := by
  ext d
  rfl

/-- Composing `sndProj` with `heckeFiberProductLift` recovers the second morphism `g`. -/
@[scoped simp]
theorem sndProj_comp_heckeFiberProductLift {D : Type*} [CommRing D] [Algebra O D]
    (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (f : D →ₐ[O] A) (g : D →ₐ[O] B) (hfg : π_A.comp f = π_B.comp g) :
    (sndProj π_A π_B).comp (heckeFiberProductLift π_A π_B f g hfg) = g := by
  ext d
  rfl

/-- Uniqueness in the universal property of `heckeFiberProduct`: any `O`-algebra morphism into
`A ×_C B` is uniquely determined by its compositions with `fstProj` and `sndProj`. -/
theorem heckeFiberProductLift_unique {D : Type*} [CommRing D] [Algebra O D]
    (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    {φ ψ : D →ₐ[O] heckeFiberProduct π_A π_B}
    (h1 : (fstProj π_A π_B).comp φ = (fstProj π_A π_B).comp ψ)
    (h2 : (sndProj π_A π_B).comp φ = (sndProj π_A π_B).comp ψ) :
    φ = ψ := by
  ext d
  · exact AlgHom.congr_fun h1 d
  · exact AlgHom.congr_fun h2 d

/-- Symmetry `O`-algebra isomorphism `A ×_C B ≃ₐ[O] B ×_C A` exchanging the two factors. -/
@[expose]
def heckeFiberProductSwapEquiv (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) :
    heckeFiberProduct π_A π_B ≃ₐ[O] heckeFiberProduct π_B π_A where
  toFun x := ⟨(x.1.2, x.1.1), x.2.symm⟩
  invFun y := ⟨(y.1.2, y.1.1), y.2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- When `π_B` is surjective, `fstProj : A ×_C B →ₐ[O] A` is surjective. -/
theorem fstProj_surjective (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) (hB : Function.Surjective π_B) :
    Function.Surjective (fstProj π_A π_B) := fun a =>
  let ⟨b, hb⟩ := hB (π_A a)
  ⟨⟨(a, b), hb.symm⟩, rfl⟩

/-- When `π_A` is surjective, `sndProj : A ×_C B →ₐ[O] B` is surjective. -/
theorem sndProj_surjective (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) (hA : Function.Surjective π_A) :
    Function.Surjective (sndProj π_A π_B) := fun b =>
  let ⟨a, ha⟩ := hA (π_B b)
  ⟨⟨(a, b), ha⟩, rfl⟩

/-- When both `π_A` and `π_B` are surjective, `congProj : A ×_C B →ₐ[O] C` is surjective. -/
theorem congProj_surjective (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (hA : Function.Surjective π_A) (hB : Function.Surjective π_B) :
    Function.Surjective (congProj π_A π_B) :=
  hA.comp (fstProj_surjective π_A π_B hB)

/-- Explicit characterization `ker(fstProj) = {0} × ker(π_B)`. -/
theorem mem_ker_fstProj_iff (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (x : heckeFiberProduct π_A π_B) :
    x ∈ RingHom.ker (fstProj π_A π_B) ↔ x.1.1 = 0 ∧ x.1.2 ∈ RingHom.ker π_B := by
  refine ⟨fun hx => ⟨hx, ?_⟩, fun h => h.1⟩
  have ha : x.1.1 = 0 := hx
  change π_B x.1.2 = 0
  rw [← x.2, ha, map_zero]

/-- Explicit characterization `ker(sndProj) = ker(π_A) × {0}`. -/
theorem mem_ker_sndProj_iff (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (x : heckeFiberProduct π_A π_B) :
    x ∈ RingHom.ker (sndProj π_A π_B) ↔ x.1.1 ∈ RingHom.ker π_A ∧ x.1.2 = 0 := by
  refine ⟨fun hx => ⟨?_, hx⟩, fun h => h.2⟩
  have hb : x.1.2 = 0 := hx
  change π_A x.1.1 = 0
  rw [x.2, hb, map_zero]

/-- Explicit characterization `(a, b) ∈ ker(congProj) ↔ a ∈ ker(π_A) ∧ b ∈ ker(π_B)`. -/
theorem mem_ker_congProj_iff (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (x : heckeFiberProduct π_A π_B) :
    x ∈ RingHom.ker (congProj π_A π_B) ↔ x.1.1 ∈ RingHom.ker π_A ∧ x.1.2 ∈ RingHom.ker π_B := by
  refine ⟨fun hx => ⟨hx, ?_⟩, fun h => h.1⟩
  have ha : π_A x.1.1 = 0 := hx
  change π_B x.1.2 = 0
  rw [← x.2, ha]

/-- Embedding `(0, b)` of an element `b ∈ ker(π_B)` into `heckeFiberProduct π_A π_B`. -/
@[expose]
def zeroLeftFiber (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) {b : B}
    (hb : b ∈ RingHom.ker π_B) : heckeFiberProduct π_A π_B :=
  ⟨(0, b), (map_zero π_A).trans hb.symm⟩

/-- Embedding `(a, 0)` of an element `a ∈ ker(π_A)` into `heckeFiberProduct π_A π_B`. -/
@[expose]
def zeroRightFiber (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) {a : A}
    (ha : a ∈ RingHom.ker π_A) : heckeFiberProduct π_A π_B :=
  ⟨(a, 0), ha.trans (map_zero π_B).symm⟩

/-- Subdirect faithfulness: `ker(fstProj) ⊓ ker(sndProj) = ⊥` inside `A ×_C B`. -/
theorem ker_fstProj_inf_ker_sndProj_eq_bot (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) :
    RingHom.ker (fstProj π_A π_B) ⊓ RingHom.ker (sndProj π_A π_B) = ⊥ := by
  ext x
  simp only [Ideal.mem_inf, Ideal.mem_bot, mem_ker_fstProj_iff, mem_ker_sndProj_iff]
  refine ⟨fun h => Subtype.ext (Prod.ext h.1.1 h.2.2), ?_⟩
  rintro rfl
  exact ⟨⟨rfl, map_zero π_B⟩, ⟨map_zero π_A, rfl⟩⟩

/-- Sum of projection kernels: `ker(fstProj) ⊔ ker(sndProj) = ker(congProj)` inside `A ×_C B`. -/
theorem ker_fstProj_sup_ker_sndProj_eq_ker_congProj (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) :
    RingHom.ker (fstProj π_A π_B) ⊔ RingHom.ker (sndProj π_A π_B) =
      RingHom.ker (congProj π_A π_B) := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · intro x hx
    rw [mem_ker_fstProj_iff] at hx
    refine (mem_ker_congProj_iff π_A π_B x).mpr ⟨?_, hx.2⟩
    change π_A x.1.1 = 0
    rw [hx.1, map_zero]
  · intro x hx
    rw [mem_ker_sndProj_iff] at hx
    refine (mem_ker_congProj_iff π_A π_B x).mpr ⟨hx.1, ?_⟩
    change π_B x.1.2 = 0
    rw [hx.2, map_zero]
  · intro x hx
    rw [mem_ker_congProj_iff] at hx
    have hxb : zeroLeftFiber π_A π_B hx.2 ∈ RingHom.ker (fstProj π_A π_B) :=
      (mem_ker_fstProj_iff π_A π_B _).mpr ⟨rfl, hx.2⟩
    have hxa : zeroRightFiber π_A π_B hx.1 ∈ RingHom.ker (sndProj π_A π_B) :=
      (mem_ker_sndProj_iff π_A π_B _).mpr ⟨hx.1, rfl⟩
    have hsum : zeroLeftFiber π_A π_B hx.2 + zeroRightFiber π_A π_B hx.1 = x :=
      Subtype.ext (Prod.ext (zero_add x.1.1) (add_zero x.1.2))
    rw [← hsum]
    exact Submodule.add_mem_sup hxb hxa

/-- Canonical `O`-linear isomorphism `ker(fstProj) ≃ₗ[O] ker(π_B)`. -/
@[expose]
def kerFstProjEquiv (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) :
    RingHom.ker (fstProj π_A π_B) ≃ₗ[O] RingHom.ker π_B where
  toFun x := ⟨x.1.1.2, ((mem_ker_fstProj_iff π_A π_B x.1).mp x.2).2⟩
  invFun b := ⟨zeroLeftFiber π_A π_B b.2, (mem_ker_fstProj_iff π_A π_B _).mpr ⟨rfl, b.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := Subtype.ext (Subtype.ext
    (Prod.ext ((mem_ker_fstProj_iff π_A π_B x.1).mp x.2).1.symm rfl))
  right_inv _ := rfl

/-- Canonical `O`-linear isomorphism `ker(sndProj) ≃ₗ[O] ker(π_A)`. -/
@[expose]
def kerSndProjEquiv (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) :
    RingHom.ker (sndProj π_A π_B) ≃ₗ[O] RingHom.ker π_A where
  toFun x := ⟨x.1.1.1, ((mem_ker_sndProj_iff π_A π_B x.1).mp x.2).1⟩
  invFun a := ⟨zeroRightFiber π_A π_B a.2, (mem_ker_sndProj_iff π_A π_B _).mpr ⟨a.2, rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := Subtype.ext (Subtype.ext
    (Prod.ext rfl ((mem_ker_sndProj_iff π_A π_B x.1).mp x.2).2.symm))
  right_inv _ := rfl

end FiberProduct

/-!
### 2. Mutual Congruence Ideals, Hida's Isomorphism Triple, and Eisenstein Specialization
-/

section CongruenceTriple

variable {O A B C : Type*} [CommRing O] [CommRing A] [CommRing B] [CommRing C]
  [Algebra O A] [Algebra O B] [Algebra O C]

/-- The cuspidal congruence ideal `I_A = Ideal.map fstProj (ker sndProj) ⊆ A`. -/
@[expose]
def congruenceIdealA (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) : Ideal A :=
  Ideal.map (fstProj π_A π_B) (RingHom.ker (sndProj π_A π_B))

/-- The Eisenstein congruence ideal `I_B = Ideal.map sndProj (ker fstProj) ⊆ B`. -/
@[expose]
def congruenceIdealB (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) : Ideal B :=
  Ideal.map (sndProj π_A π_B) (RingHom.ker (fstProj π_A π_B))

/-- Unconditional identification `congruenceIdealA π_A π_B = ker(π_A)`. -/
theorem congruenceIdealA_eq_ker (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) :
    congruenceIdealA π_A π_B = RingHom.ker π_A := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun x hx =>
    ((mem_ker_sndProj_iff π_A π_B x).mp hx).1) ?_
  intro a ha
  exact Ideal.mem_map_of_mem (fstProj π_A π_B)
    ((mem_ker_sndProj_iff π_A π_B (zeroRightFiber π_A π_B ha)).mpr ⟨ha, rfl⟩)

/-- Unconditional identification `congruenceIdealB π_A π_B = ker(π_B)`. -/
theorem congruenceIdealB_eq_ker (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) :
    congruenceIdealB π_A π_B = RingHom.ker π_B := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun x hx =>
    ((mem_ker_fstProj_iff π_A π_B x).mp hx).2) ?_
  intro b hb
  exact Ideal.mem_map_of_mem (sndProj π_A π_B)
    ((mem_ker_fstProj_iff π_A π_B (zeroLeftFiber π_A π_B hb)).mpr ⟨rfl, hb⟩)

/-- The underlying set of `congruenceIdealA` equals the direct image `fstProj '' ker(sndProj)`. -/
theorem coe_congruenceIdealA_eq_image (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) :
    (congruenceIdealA π_A π_B : Set A) =
      fstProj π_A π_B '' (RingHom.ker (sndProj π_A π_B) : Set (heckeFiberProduct π_A π_B)) := by
  rw [congruenceIdealA_eq_ker]
  ext a
  refine ⟨fun ha => ⟨zeroRightFiber π_A π_B ha,
    (mem_ker_sndProj_iff π_A π_B _).mpr ⟨ha, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  exact ((mem_ker_sndProj_iff π_A π_B x).mp hx).1

/-- The underlying set of `congruenceIdealB` equals the direct image `sndProj '' ker(fstProj)`. -/
theorem coe_congruenceIdealB_eq_image (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) :
    (congruenceIdealB π_A π_B : Set B) =
      sndProj π_A π_B '' (RingHom.ker (fstProj π_A π_B) : Set (heckeFiberProduct π_A π_B)) := by
  rw [congruenceIdealB_eq_ker]
  ext b
  refine ⟨fun hb => ⟨zeroLeftFiber π_A π_B hb,
    (mem_ker_fstProj_iff π_A π_B _).mpr ⟨rfl, hb⟩, rfl⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  exact ((mem_ker_fstProj_iff π_A π_B x).mp hx).2

/-- First Hida congruence isomorphism (ring level): `(A ⧸ congruenceIdealA) ≃+* C`. -/
@[expose]
noncomputable def congruenceQuotientEquivA (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (hA : Function.Surjective π_A) : (A ⧸ congruenceIdealA π_A π_B) ≃+* C :=
  (Ideal.quotEquivOfEq (congruenceIdealA_eq_ker π_A π_B)).trans
    (RingHom.quotientKerEquivOfSurjective (f := π_A.toRingHom) hA)

/-- Evaluating `congruenceQuotientEquivA` on the residue class of `a : A` gives `π_A a`. -/
@[scoped simp]
theorem congruenceQuotientEquivA_mk (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (hA : Function.Surjective π_A) (a : A) :
    congruenceQuotientEquivA π_A π_B hA (Ideal.Quotient.mk (congruenceIdealA π_A π_B) a) =
      π_A a := rfl

/-- First Hida congruence isomorphism (`O`-algebra level): `(A ⧸ congruenceIdealA) ≃ₐ[O] C`. -/
@[expose]
noncomputable def congruenceQuotientAlgEquivA (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (hA : Function.Surjective π_A) : (A ⧸ congruenceIdealA π_A π_B) ≃ₐ[O] C :=
  AlgEquiv.ofRingEquiv (f := congruenceQuotientEquivA π_A π_B hA) (fun r => by
    change congruenceQuotientEquivA π_A π_B hA
        (Ideal.Quotient.mk (congruenceIdealA π_A π_B) (algebraMap O A r)) = algebraMap O C r
    rw [congruenceQuotientEquivA_mk, AlgHom.commutes])

/-- Evaluating `congruenceQuotientAlgEquivA` on `Ideal.Quotient.mk _ a` gives `π_A a`. -/
@[scoped simp]
theorem congruenceQuotientAlgEquivA_mk (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (hA : Function.Surjective π_A) (a : A) :
    congruenceQuotientAlgEquivA π_A π_B hA (Ideal.Quotient.mk (congruenceIdealA π_A π_B) a) =
      π_A a := rfl

/-- Second Hida congruence isomorphism (ring level): `(B ⧸ congruenceIdealB) ≃+* C`. -/
@[expose]
noncomputable def congruenceQuotientEquivB (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (hB : Function.Surjective π_B) : (B ⧸ congruenceIdealB π_A π_B) ≃+* C :=
  (Ideal.quotEquivOfEq (congruenceIdealB_eq_ker π_A π_B)).trans
    (RingHom.quotientKerEquivOfSurjective (f := π_B.toRingHom) hB)

/-- Evaluating `congruenceQuotientEquivB` on the residue class of `b : B` gives `π_B b`. -/
@[scoped simp]
theorem congruenceQuotientEquivB_mk (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (hB : Function.Surjective π_B) (b : B) :
    congruenceQuotientEquivB π_A π_B hB (Ideal.Quotient.mk (congruenceIdealB π_A π_B) b) =
      π_B b := rfl

/-- Second Hida congruence isomorphism (`O`-algebra level): `(B ⧸ congruenceIdealB) ≃ₐ[O] C`. -/
@[expose]
noncomputable def congruenceQuotientAlgEquivB (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (hB : Function.Surjective π_B) : (B ⧸ congruenceIdealB π_A π_B) ≃ₐ[O] C :=
  AlgEquiv.ofRingEquiv (f := congruenceQuotientEquivB π_A π_B hB) (fun r => by
    change congruenceQuotientEquivB π_A π_B hB
        (Ideal.Quotient.mk (congruenceIdealB π_A π_B) (algebraMap O B r)) = algebraMap O C r
    rw [congruenceQuotientEquivB_mk, AlgHom.commutes])

/-- Evaluating `congruenceQuotientAlgEquivB` on `Ideal.Quotient.mk _ b` gives `π_B b`. -/
@[scoped simp]
theorem congruenceQuotientAlgEquivB_mk (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (hB : Function.Surjective π_B) (b : B) :
    congruenceQuotientAlgEquivB π_A π_B hB (Ideal.Quotient.mk (congruenceIdealB π_A π_B) b) =
      π_B b := rfl

/-- Symmetric cuspidal-to-Eisenstein congruence `O`-algebra isomorphism
`(A ⧸ congruenceIdealA) ≃ₐ[O] (B ⧸ congruenceIdealB)`. -/
@[expose]
noncomputable def cuspidalEisensteinQuotientEquiv (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (hA : Function.Surjective π_A) (hB : Function.Surjective π_B) :
    (A ⧸ congruenceIdealA π_A π_B) ≃ₐ[O] (B ⧸ congruenceIdealB π_A π_B) :=
  (congruenceQuotientAlgEquivA π_A π_B hA).trans (congruenceQuotientAlgEquivB π_A π_B hB).symm

/-- The `O`-linear congruence difference map `(a, b) ↦ π_A a - π_B b`. -/
@[expose]
def congruenceDiffMap (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) : (A × B) →ₗ[O] C :=
  π_A.toLinearMap.comp (LinearMap.fst O A B) - π_B.toLinearMap.comp (LinearMap.snd O A B)

/-- Evaluating `congruenceDiffMap` on `(a, b)` computes `π_A a - π_B b`. -/
@[simp]
theorem congruenceDiffMap_apply (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) (x : A × B) :
    congruenceDiffMap π_A π_B x = π_A x.1 - π_B x.2 := rfl

/-- Exactness at `A × B`: `ker(congruenceDiffMap) = range(inclFiber)`. -/
theorem ker_congruenceDiffMap (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C) :
    LinearMap.ker (congruenceDiffMap π_A π_B) = LinearMap.range (inclFiber π_A π_B) := by
  rw [range_inclFiber]
  ext x
  simp only [LinearMap.mem_ker, congruenceDiffMap_apply, sub_eq_zero]
  rfl

/-- Surjectivity of `congruenceDiffMap` when `π_A` is surjective. -/
theorem congruenceDiffMap_surjective_left (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (hA : Function.Surjective π_A) : Function.Surjective (congruenceDiffMap π_A π_B) := fun c =>
  let ⟨a, ha⟩ := hA c
  ⟨(a, 0), by simp [ha]⟩

/-- Surjectivity of `congruenceDiffMap` when `π_B` is surjective. -/
theorem congruenceDiffMap_surjective_right (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (hB : Function.Surjective π_B) : Function.Surjective (congruenceDiffMap π_A π_B) := fun c =>
  let ⟨b, hb⟩ := hB (-c)
  ⟨(0, b), by simp [hb]⟩

/-- Third Hida congruence isomorphism: `((A × B) ⧸ range(inclFiber)) ≃ₗ[O] C`. -/
@[expose]
noncomputable def congruenceCokernelEquiv (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (hA : Function.Surjective π_A) :
    ((A × B) ⧸ LinearMap.range (inclFiber π_A π_B)) ≃ₗ[O] C :=
  (Submodule.quotEquivOfEq (LinearMap.range (inclFiber π_A π_B))
      (LinearMap.ker (congruenceDiffMap π_A π_B)) (ker_congruenceDiffMap π_A π_B).symm).trans
    (LinearMap.quotKerEquivOfSurjective (congruenceDiffMap π_A π_B)
      (congruenceDiffMap_surjective_left π_A π_B hA))

/-- Evaluating `congruenceCokernelEquiv` on the coset of `x = (a, b)` gives `π_A a - π_B b`. -/
@[scoped simp]
theorem congruenceCokernelEquiv_mk (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (hA : Function.Surjective π_A) (x : A × B) :
    congruenceCokernelEquiv π_A π_B hA (Submodule.Quotient.mk x) = π_A x.1 - π_B x.2 := rfl

/-- Finiteness equivalence between `A ⧸ congruenceIdealA` and `C` when `π_A` is surjective. -/
theorem finite_congruenceQuotientA_iff (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (hA : Function.Surjective π_A) : Finite (A ⧸ congruenceIdealA π_A π_B) ↔ Finite C :=
  (congruenceQuotientEquivA π_A π_B hA).toEquiv.finite_iff

/-- Finiteness equivalence between `B ⧸ congruenceIdealB` and `C` when `π_B` is surjective. -/
theorem finite_congruenceQuotientB_iff (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (hB : Function.Surjective π_B) : Finite (B ⧸ congruenceIdealB π_A π_B) ↔ Finite C :=
  (congruenceQuotientEquivB π_A π_B hB).toEquiv.finite_iff

/-- Finiteness equivalence between `(A × B) ⧸ range(inclFiber)` and `C`. -/
theorem finite_congruenceCokernel_iff (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (hA : Function.Surjective π_A) :
    Finite ((A × B) ⧸ LinearMap.range (inclFiber π_A π_B)) ↔ Finite C :=
  (congruenceCokernelEquiv π_A π_B hA).toEquiv.finite_iff

/-- Cardinality of `A ⧸ congruenceIdealA` equals `Nat.card C` when `π_A` is surjective. -/
theorem card_congruenceQuotientA_eq (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (hA : Function.Surjective π_A) : Nat.card (A ⧸ congruenceIdealA π_A π_B) = Nat.card C :=
  Nat.card_congr (congruenceQuotientEquivA π_A π_B hA).toEquiv

/-- Cardinality of `B ⧸ congruenceIdealB` equals `Nat.card C` when `π_B` is surjective. -/
theorem card_congruenceQuotientB_eq (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (hB : Function.Surjective π_B) : Nat.card (B ⧸ congruenceIdealB π_A π_B) = Nat.card C :=
  Nat.card_congr (congruenceQuotientEquivB π_A π_B hB).toEquiv

/-- Cardinality of `(A × B) ⧸ range(inclFiber)` equals `Nat.card C` when `π_A` is surjective. -/
theorem card_congruenceCokernel_eq (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (hA : Function.Surjective π_A) :
    Nat.card ((A × B) ⧸ LinearMap.range (inclFiber π_A π_B)) = Nat.card C :=
  Nat.card_congr (congruenceCokernelEquiv π_A π_B hA).toEquiv

/-- Hida's fundamental congruence cardinality triple: when both `π_A` and `π_B` are surjective,
all three realizations of the congruence module have identical `Nat.card` equal to `Nat.card C`. -/
theorem hida_congruence_cardinality_triple (π_A : A →ₐ[O] C) (π_B : B →ₐ[O] C)
    (hA : Function.Surjective π_A) (hB : Function.Surjective π_B) :
    Nat.card (A ⧸ congruenceIdealA π_A π_B) = Nat.card C ∧
      Nat.card (B ⧸ congruenceIdealB π_A π_B) = Nat.card C ∧
      Nat.card ((A × B) ⧸ LinearMap.range (inclFiber π_A π_B)) = Nat.card C :=
  ⟨card_congruenceQuotientA_eq π_A π_B hA,
    card_congruenceQuotientB_eq π_A π_B hB,
    card_congruenceCokernel_eq π_A π_B hA⟩

/-- Full Eisenstein-augmented Hecke `O`-subalgebra `A ×_C O` for a cuspidal Hecke `O`-algebra `A`
and congruence quotient `π_A : A →ₐ[O] C` paired with the scalar structure map `O →ₐ[O] C`. -/
@[expose]
def eisensteinHeckeAlgebra (π_A : A →ₐ[O] C) : Subalgebra O (A × O) :=
  heckeFiberProduct π_A (Algebra.ofId O C)

/-- The Eisenstein character `λ_Eis : A ×_C O →ₐ[O] O` given by the second projection. -/
@[expose]
def eisensteinAugmentation (π_A : A →ₐ[O] C) : eisensteinHeckeAlgebra π_A →ₐ[O] O :=
  sndProj π_A (Algebra.ofId O C)

/-- The Eisenstein ideal `I_Eis ⊆ A`, defined as `fstProj(ker λ_Eis)` inside the cuspidal Hecke
algebra `A`. -/
@[expose]
def eisensteinIdeal (π_A : A →ₐ[O] C) : Ideal A :=
  congruenceIdealA π_A (Algebra.ofId O C)

/-- The Eisenstein ideal `eisensteinIdeal π_A` coincides with `ker(π_A)`. -/
theorem eisensteinIdeal_eq_ker (π_A : A →ₐ[O] C) :
    eisensteinIdeal π_A = RingHom.ker π_A :=
  congruenceIdealA_eq_ker π_A (Algebra.ofId O C)

/-- Hecke eigenvalue congruence identity: for every full Hecke operator
`t ∈ eisensteinHeckeAlgebra π_A`, its cuspidal projection matches its Eisenstein eigenvalue
`λ_Eis(t)` inside the congruence algebra `C`. -/
theorem hecke_eigenvalue_congruence (π_A : A →ₐ[O] C) (t : eisensteinHeckeAlgebra π_A) :
    π_A (fstProj π_A (Algebra.ofId O C) t) = algebraMap O C (eisensteinAugmentation π_A t) :=
  t.2

/-- Canonical `O`-algebra isomorphism between `A ⧸ eisensteinIdeal π_A` and `O ⧸ I_cusp` when both
`π_A` and `algebraMap O C` are surjective (cyclic congruence module regime). -/
@[expose]
noncomputable def eisensteinCongruenceModuleEquiv (π_A : A →ₐ[O] C)
    (hA : Function.Surjective π_A) (hO : Function.Surjective (algebraMap O C)) :
    (A ⧸ eisensteinIdeal π_A) ≃ₐ[O] (O ⧸ congruenceIdealB π_A (Algebra.ofId O C)) :=
  cuspidalEisensteinQuotientEquiv π_A (Algebra.ofId O C) hA hO

end CongruenceTriple

/-!
### 3. Concrete Integral Realizations, Multi-Eigenform Algebras, and Filtration Multiplicativity
-/

section IntegralAndFiltration

/-- Canonical `ℤ`-algebra reduction `ℤ →ₐ[ℤ] ZMod (p ^ v)` onto `ℤ / p^v ℤ`. -/
@[expose]
def intModPowAlgHom (p v : ℕ) : ℤ →ₐ[ℤ] ZMod (p ^ v) := Algebra.ofId ℤ (ZMod (p ^ v))

/-- Evaluating `intModPowAlgHom p v` on `n : ℤ` yields `(n : ZMod (p ^ v))`. -/
theorem intModPowAlgHom_apply (p v : ℕ) (n : ℤ) :
    intModPowAlgHom p v n = (n : ZMod (p ^ v)) :=
  eq_intCast (intModPowAlgHom p v) n

/-- The reduction `intModPowAlgHom p v : ℤ →ₐ[ℤ] ZMod (p ^ v)` is surjective for all `p, v`. -/
theorem intModPowAlgHom_surjective (p v : ℕ) : Function.Surjective (intModPowAlgHom p v) := by
  intro c
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective c
  exact ⟨n, intModPowAlgHom_apply p v n⟩

/-- Concrete integral fiber-product Hecke ring `ℤ ×_{ℤ/p^vℤ} ℤ` inside `ℤ × ℤ`. -/
@[expose]
def intEisensteinFiberProduct (p v : ℕ) : Subalgebra ℤ (ℤ × ℤ) :=
  heckeFiberProduct (intModPowAlgHom p v) (intModPowAlgHom p v)

/-- Concrete integral Eisenstein congruence ideal `I_Eis ⊆ ℤ` at prime-power level `p ^ v`. -/
@[expose]
def intEisensteinIdeal (p v : ℕ) : Ideal ℤ :=
  congruenceIdealA (intModPowAlgHom p v) (intModPowAlgHom p v)

/-- Arithmetic characterization `(a, b) ∈ ℤ ×_{ℤ/p^vℤ} ℤ ↔ (p : ℤ) ^ v ∣ (a - b)`. -/
theorem mem_intEisensteinFiberProduct_iff (p v : ℕ) (x : ℤ × ℤ) :
    x ∈ intEisensteinFiberProduct p v ↔ ((p : ℤ) ^ v) ∣ (x.1 - x.2) := by
  rw [intEisensteinFiberProduct, mem_heckeFiberProduct_iff]
  rw [intModPowAlgHom_apply, intModPowAlgHom_apply]
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]

/-- Explicit carrier equality `intEisensteinFiberProduct p v = {(a, b) | p^v ∣ (a - b)}`. -/
theorem coe_intEisensteinFiberProduct (p v : ℕ) :
    (intEisensteinFiberProduct p v : Set (ℤ × ℤ)) =
      {x : ℤ × ℤ | ((p : ℤ) ^ v) ∣ (x.1 - x.2)} :=
  Set.ext (mem_intEisensteinFiberProduct_iff p v)

/-- The concrete integral Eisenstein ideal equals `Ideal.span {((p : ℤ) ^ v)}`. -/
theorem intEisensteinIdeal_eq_span (p v : ℕ) :
    intEisensteinIdeal p v = Ideal.span {((p : ℤ) ^ v)} := by
  rw [intEisensteinIdeal, congruenceIdealA_eq_ker]
  ext n
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  change intModPowAlgHom p v n = 0 ↔ ((p : ℤ) ^ v) ∣ n
  rw [intModPowAlgHom_apply, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]

/-- Exact cardinality `Nat.card (ℤ ⧸ intEisensteinIdeal p v) = p ^ v`. -/
theorem card_quotient_intEisensteinIdeal (p v : ℕ) :
    Nat.card (ℤ ⧸ intEisensteinIdeal p v) = p ^ v := by
  rw [intEisensteinIdeal, card_congruenceQuotientA_eq _ _ (intModPowAlgHom_surjective p v)]
  exact Nat.card_zmod (p ^ v)

/-- When `0 < p`, the congruence quotient `ℤ ⧸ intEisensteinIdeal p v` is a finite ring. -/
theorem finite_quotient_intEisensteinIdeal {p : ℕ} (hp : 0 < p) (v : ℕ) :
    Finite (ℤ ⧸ intEisensteinIdeal p v) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_quotient_intEisensteinIdeal]
  exact (pow_pos hp v).ne'

/-- Normalization cokernel cardinality `Nat.card ((ℤ × ℤ) ⧸ (ℤ ×_{ℤ/p^vℤ} ℤ)) = p ^ v`. -/
theorem card_intEisensteinCokernel (p v : ℕ) :
    Nat.card ((ℤ × ℤ) ⧸
      LinearMap.range (inclFiber (intModPowAlgHom p v) (intModPowAlgHom p v))) = p ^ v := by
  rw [card_congruenceCokernel_eq _ _ (intModPowAlgHom_surjective p v)]
  exact Nat.card_zmod (p ^ v)

/-- Cardinality multiplicativity along `I ≤ J`: `|A / I| = |J / I| * |A / J|`. -/
theorem card_quotient_eq_mul_of_le {A : Type*} [CommRing A] {I J : Ideal A} (hIJ : I ≤ J) :
    Nat.card (A ⧸ I) = Nat.card (J.map (Ideal.Quotient.mk I)) * Nat.card (A ⧸ J) := by
  have hcard := Submodule.card_eq_card_quotient_mul_card (J.map (Ideal.Quotient.mk I))
  have hquot : Nat.card ((A ⧸ I) ⧸ J.map (Ideal.Quotient.mk I)) = Nat.card (A ⧸ J) :=
    Nat.card_congr (DoubleQuot.quotQuotEquivQuotOfLE hIJ).toEquiv
  rw [hquot] at hcard
  exact hcard

/-- Sequential congruence filtration multiplicativity along any monotone chain
`I : Fin (r + 1) → Ideal A` of ideals in a commutative ring `A`. -/
theorem card_quotient_filtration_prod {A : Type*} [CommRing A] :
    ∀ {r : ℕ} (I : Fin (r + 1) → Ideal A), Monotone I →
      Nat.card (A ⧸ I 0) =
        (∏ k : Fin r, Nat.card ((I k.succ).map (Ideal.Quotient.mk (I k.castSucc)))) *
          Nat.card (A ⧸ I (Fin.last r))
  | 0, _, _ => by simp
  | r + 1, I, hI => by
      have h01 : I 0 ≤ I (Fin.succ 0) := hI (Fin.zero_le (Fin.succ 0))
      have hstep : Nat.card (A ⧸ I 0) =
          Nat.card ((I (Fin.succ 0)).map (Ideal.Quotient.mk (I 0))) *
            Nat.card (A ⧸ I (Fin.succ 0)) := card_quotient_eq_mul_of_le h01
      have htail_mono : Monotone (fun i : Fin (r + 1) => I i.succ) :=
        fun _ _ hij => hI (Fin.succ_le_succ_iff.mpr hij)
      have hih := card_quotient_filtration_prod (fun i : Fin (r + 1) => I i.succ) htail_mono
      have hlast : (Fin.last r).succ = Fin.last (r + 1) := Fin.succ_last r
      have hcast0 : (0 : Fin (r + 1)).castSucc = (0 : Fin (r + 2)) := rfl
      have hprod : (∏ k : Fin r,
          Nat.card ((I k.succ.succ).map (Ideal.Quotient.mk (I k.castSucc.succ)))) =
          ∏ k : Fin r, Nat.card ((I k.succ.succ).map (Ideal.Quotient.mk (I k.succ.castSucc))) :=
        Finset.prod_congr rfl (fun k _ => by rw [Fin.succ_castSucc])
      rw [hstep, hih, Fin.prod_univ_succ, hcast0, hlast, hprod, mul_assoc]

/-- Multi-eigenform cuspidal Hecke subalgebra inside `Fin (r + 1) → ℤ` cut out by sequential
adjacent congruences `a (k + 1) ≡ a k (mod m k)` for `k : Fin r`. -/
@[expose]
def sequentialCuspidalAlgebra {r : ℕ} (m : Fin r → ℕ) : Subalgebra ℤ (Fin (r + 1) → ℤ) where
  carrier := {a : Fin (r + 1) → ℤ | ∀ k : Fin r, (m k : ℤ) ∣ (a k.succ - a k.castSucc)}
  mul_mem' {a b} ha hb k := by
    have hdecomp : a k.succ * b k.succ - a k.castSucc * b k.castSucc =
        (a k.succ - a k.castSucc) * b k.succ + a k.castSucc * (b k.succ - b k.castSucc) := by ring
    change (m k : ℤ) ∣ (a k.succ * b k.succ - a k.castSucc * b k.castSucc)
    rw [hdecomp]
    exact dvd_add (dvd_mul_of_dvd_left (ha k) _) (dvd_mul_of_dvd_right (hb k) _)
  one_mem' k := by simp
  add_mem' {a b} ha hb k := by
    have hdecomp : (a k.succ + b k.succ) - (a k.castSucc + b k.castSucc) =
        (a k.succ - a k.castSucc) + (b k.succ - b k.castSucc) := by ring
    change (m k : ℤ) ∣ ((a k.succ + b k.succ) - (a k.castSucc + b k.castSucc))
    rw [hdecomp]
    exact dvd_add (ha k) (hb k)
  zero_mem' k := by simp
  algebraMap_mem' n k := by simp

/-- Membership criterion for `sequentialCuspidalAlgebra m`. -/
theorem mem_sequentialCuspidalAlgebra_iff {r : ℕ} (m : Fin r → ℕ) (a : Fin (r + 1) → ℤ) :
    a ∈ sequentialCuspidalAlgebra m ↔ ∀ k : Fin r, (m k : ℤ) ∣ (a k.succ - a k.castSucc) :=
  Iff.rfl

/-- Adjacent difference `ℤ`-linear map `(Fin (r + 1) → ℤ) →ₗ[ℤ] (∀ k : Fin r, ZMod (m k))`. -/
@[expose]
def sequentialDiffMap {r : ℕ} (m : Fin r → ℕ) :
    (Fin (r + 1) → ℤ) →ₗ[ℤ] (∀ k : Fin r, ZMod (m k)) where
  toFun a k := ((a k.succ - a k.castSucc : ℤ) : ZMod (m k))
  map_add' a b := by
    ext k
    simp only [Pi.add_apply]
    push_cast
    ring
  map_smul' n a := by
    ext k
    simp only [Pi.smul_apply, zsmul_eq_mul, RingHom.id_apply]
    push_cast
    ring

/-- Evaluating `sequentialDiffMap m` reduces `a k.succ - a k.castSucc` modulo `m k`. -/
@[simp]
theorem sequentialDiffMap_apply {r : ℕ} (m : Fin r → ℕ) (a : Fin (r + 1) → ℤ) (k : Fin r) :
    sequentialDiffMap m a k = ((a k.succ - a k.castSucc : ℤ) : ZMod (m k)) := rfl

/-- Exactness: `ker(sequentialDiffMap m)` is the underlying `ℤ`-submodule of
`sequentialCuspidalAlgebra m`. -/
theorem ker_sequentialDiffMap {r : ℕ} (m : Fin r → ℕ) :
    LinearMap.ker (sequentialDiffMap m) = (sequentialCuspidalAlgebra m).toSubmodule := by
  ext a
  rw [LinearMap.mem_ker, funext_iff]
  change (∀ k : Fin r, ((a k.succ - a k.castSucc : ℤ) : ZMod (m k)) = 0) ↔
    ∀ k : Fin r, (m k : ℤ) ∣ (a k.succ - a k.castSucc)
  exact forall_congr' (fun k => ZMod.intCast_zmod_eq_zero_iff_dvd _ (m k))

/-- Surjectivity of `sequentialDiffMap m` via partial-sum lifting of integer differences. -/
theorem sequentialDiffMap_surjective {r : ℕ} (m : Fin r → ℕ) :
    Function.Surjective (sequentialDiffMap m) := by
  intro c
  choose d hd using fun k : Fin r => ZMod.intCast_surjective (c k)
  let a : Fin (r + 1) → ℤ := fun i => ∑ j : Fin r, if j.1 < i.1 then d j else 0
  refine ⟨a, ?_⟩
  ext k
  rw [sequentialDiffMap_apply]
  have hdiff : a k.succ - a k.castSucc = d k := by
    dsimp only [a]
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single k]
    · simp [Fin.val_succ, Fin.val_castSucc]
    · intro j _ hjk
      have hne : j.1 ≠ k.1 := Fin.val_ne_of_ne hjk
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt_succ : j.1 < k.1 + 1 := Nat.lt_succ_of_lt hlt
        simp [Fin.val_succ, Fin.val_castSucc, hlt, hlt_succ]
      · have hnot_lt_succ : ¬ j.1 < k.1 + 1 := not_lt.mpr (Nat.succ_le_of_lt hgt)
        have hnot_lt : ¬ j.1 < k.1 := not_lt.mpr ( Nat.le_of_lt hgt )
        simp [Fin.val_succ, Fin.val_castSucc, hnot_lt_succ, hnot_lt]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hdiff, hd k]

/-- Canonical `ℤ`-linear isomorphism between the multi-eigenform normalization cokernel
`(Fin (r + 1) → ℤ) ⧸ sequentialCuspidalAlgebra m` and `∀ k : Fin r, ZMod (m k)`. -/
@[expose]
noncomputable def sequentialCuspidalCokernelEquiv {r : ℕ} (m : Fin r → ℕ) :
    ((Fin (r + 1) → ℤ) ⧸ (sequentialCuspidalAlgebra m).toSubmodule) ≃ₗ[ℤ]
      (∀ k : Fin r, ZMod (m k)) :=
  (Submodule.quotEquivOfEq (sequentialCuspidalAlgebra m).toSubmodule
      (LinearMap.ker (sequentialDiffMap m)) (ker_sequentialDiffMap m).symm).trans
    (LinearMap.quotKerEquivOfSurjective (sequentialDiffMap m)
      (sequentialDiffMap_surjective m))

/-- Multiplicativity of the multi-eigenform normalization index:
`Nat.card ((Fin (r + 1) → ℤ) ⧸ sequentialCuspidalAlgebra m) = ∏ k : Fin r, m k`. -/
theorem card_sequentialCuspidalCokernel {r : ℕ} (m : Fin r → ℕ) :
    Nat.card ((Fin (r + 1) → ℤ) ⧸ (sequentialCuspidalAlgebra m).toSubmodule) =
      ∏ k : Fin r, m k := by
  rw [Nat.card_congr (sequentialCuspidalCokernelEquiv m).toEquiv]
  rw [Nat.card_pi]
  exact Finset.prod_congr rfl (fun k _ => Nat.card_zmod (m k))

/-- Prime-power specialization: when the `k`-th sequential congruence has depth `p ^ (v k)`, the
total congruence module has cardinality `p ^ (∑ k, v k)`. -/
theorem card_sequentialCuspidalCokernel_primePow {r : ℕ} (p : ℕ) (v : Fin r → ℕ) :
    Nat.card ((Fin (r + 1) → ℤ) ⧸
      (sequentialCuspidalAlgebra (fun k => p ^ v k)).toSubmodule) =
        p ^ (∑ k : Fin r, v k) := by
  rw [card_sequentialCuspidalCokernel]
  exact Finset.prod_pow_eq_pow_sum Finset.univ v p

end IntegralAndFiltration

/-!
### 4. Compatible `p`-Adic Congruence Towers and Monotone Growth (`v ≤ w`)
-/

section CongruenceTower

variable {O A B C_w C_v : Type*} [CommRing O] [CommRing A] [CommRing B]
  [CommRing C_w] [CommRing C_v] [Algebra O A] [Algebra O B] [Algebra O C_w] [Algebra O C_v]

/-- Deeper congruence levels define smaller fiber-product Hecke subalgebras: `A ×_{C_w} B ≤
A ×_{C_v} B`. -/
theorem heckeFiberProduct_le_of_tower {π_Aw : A →ₐ[O] C_w} {π_Bw : B →ₐ[O] C_w}
    {π_Av : A →ₐ[O] C_v} {π_Bv : B →ₐ[O] C_v}
    (τ : C_w →ₐ[O] C_v) (hA_comp : τ.comp π_Aw = π_Av) (hB_comp : τ.comp π_Bw = π_Bv) :
    heckeFiberProduct π_Aw π_Bw ≤ heckeFiberProduct π_Av π_Bv := fun x hx => by
  rw [mem_heckeFiberProduct_iff] at hx ⊢
  rw [← AlgHom.congr_fun hA_comp x.1, ← AlgHom.congr_fun hB_comp x.2]
  exact congr_arg τ hx

/-- Canonical `O`-algebra inclusion `A ×_{C_w} B →ₐ[O] A ×_{C_v} B` along `τ : C_w →ₐ[O] C_v`. -/
@[expose]
def towerFiberInclusion {π_Aw : A →ₐ[O] C_w} {π_Bw : B →ₐ[O] C_w}
    {π_Av : A →ₐ[O] C_v} {π_Bv : B →ₐ[O] C_v}
    (τ : C_w →ₐ[O] C_v) (hA_comp : τ.comp π_Aw = π_Av) (hB_comp : τ.comp π_Bw = π_Bv) :
    heckeFiberProduct π_Aw π_Bw →ₐ[O] heckeFiberProduct π_Av π_Bv :=
  Subalgebra.inclusion (heckeFiberProduct_le_of_tower τ hA_comp hB_comp)

/-- Antitone inclusion of cuspidal congruence ideals `I_{Eis, w} ≤ I_{Eis, v}` along a tower. -/
theorem congruenceIdealA_le_of_tower {π_Aw : A →ₐ[O] C_w} {π_Av : A →ₐ[O] C_v}
    (τ : C_w →ₐ[O] C_v) (hA_comp : τ.comp π_Aw = π_Av)
    (π_Bw : B →ₐ[O] C_w) (π_Bv : B →ₐ[O] C_v) :
    congruenceIdealA π_Aw π_Bw ≤ congruenceIdealA π_Av π_Bv := by
  rw [congruenceIdealA_eq_ker, congruenceIdealA_eq_ker]
  intro a ha
  have ha0 : π_Aw a = 0 := ha
  change π_Av a = 0
  rw [← AlgHom.congr_fun hA_comp a, AlgHom.comp_apply, ha0, map_zero]

/-- Antitone inclusion of Eisenstein congruence ideals `I_{cusp, w} ≤ I_{cusp, v}`. -/
theorem congruenceIdealB_le_of_tower {π_Bw : B →ₐ[O] C_w} {π_Bv : B →ₐ[O] C_v}
    (τ : C_w →ₐ[O] C_v) (hB_comp : τ.comp π_Bw = π_Bv)
    (π_Aw : A →ₐ[O] C_w) (π_Av : A →ₐ[O] C_v) :
    congruenceIdealB π_Aw π_Bw ≤ congruenceIdealB π_Av π_Bv := by
  rw [congruenceIdealB_eq_ker, congruenceIdealB_eq_ker]
  intro b hb
  have hb0 : π_Bw b = 0 := hb
  change π_Bv b = 0
  rw [← AlgHom.congr_fun hB_comp b, AlgHom.comp_apply, hb0, map_zero]

/-- Canonical transition `O`-algebra morphism `(A ⧸ I_{Eis, w}) →ₐ[O] (A ⧸ I_{Eis, v})`. -/
@[expose]
def towerQuotientAlgHomA {π_Aw : A →ₐ[O] C_w} {π_Av : A →ₐ[O] C_v}
    (τ : C_w →ₐ[O] C_v) (hA_comp : τ.comp π_Aw = π_Av)
    (π_Bw : B →ₐ[O] C_w) (π_Bv : B →ₐ[O] C_v) :
    (A ⧸ congruenceIdealA π_Aw π_Bw) →ₐ[O] (A ⧸ congruenceIdealA π_Av π_Bv) :=
  Ideal.Quotient.factorₐ O (congruenceIdealA_le_of_tower τ hA_comp π_Bw π_Bv)

/-- Canonical transition ring homomorphism `(A ⧸ I_{Eis, w}) →+* (A ⧸ I_{Eis, v})`. -/
@[expose]
def towerQuotientRingHomA {π_Aw : A →ₐ[O] C_w} {π_Av : A →ₐ[O] C_v}
    (τ : C_w →ₐ[O] C_v) (hA_comp : τ.comp π_Aw = π_Av)
    (π_Bw : B →ₐ[O] C_w) (π_Bv : B →ₐ[O] C_v) :
    (A ⧸ congruenceIdealA π_Aw π_Bw) →+* (A ⧸ congruenceIdealA π_Av π_Bv) :=
  Ideal.Quotient.factor (congruenceIdealA_le_of_tower τ hA_comp π_Bw π_Bv)

/-- The quotient transition map `(A ⧸ I_{Eis, w}) →+* (A ⧸ I_{Eis, v})` is surjective. -/
theorem towerQuotientRingHomA_surjective {π_Aw : A →ₐ[O] C_w} {π_Av : A →ₐ[O] C_v}
    (τ : C_w →ₐ[O] C_v) (hA_comp : τ.comp π_Aw = π_Av)
    (π_Bw : B →ₐ[O] C_w) (π_Bv : B →ₐ[O] C_v) :
    Function.Surjective (towerQuotientRingHomA τ hA_comp π_Bw π_Bv) :=
  Ideal.Quotient.factor_surjective (congruenceIdealA_le_of_tower τ hA_comp π_Bw π_Bv)

/-- Naturality of Hida's cuspidal congruence isomorphism with respect to tower transitions. -/
theorem congruenceQuotientEquivA_tower_comm
    {π_Aw : A →ₐ[O] C_w} {π_Av : A →ₐ[O] C_v}
    (τ : C_w →ₐ[O] C_v) (hA_comp : τ.comp π_Aw = π_Av)
    (π_Bw : B →ₐ[O] C_w) (π_Bv : B →ₐ[O] C_v)
    (hAw : Function.Surjective π_Aw) (hAv : Function.Surjective π_Av)
    (q : A ⧸ congruenceIdealA π_Aw π_Bw) :
    τ (congruenceQuotientEquivA π_Aw π_Bw hAw q) =
      congruenceQuotientEquivA π_Av π_Bv hAv (towerQuotientRingHomA τ hA_comp π_Bw π_Bv q) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  change τ (π_Aw a) = π_Av a
  exact AlgHom.congr_fun hA_comp a

/-- Canonical `O`-linear transition map on normalization cokernels. -/
@[expose]
def towerCokernelMap {π_Aw : A →ₐ[O] C_w} {π_Bw : B →ₐ[O] C_w}
    {π_Av : A →ₐ[O] C_v} {π_Bv : B →ₐ[O] C_v}
    (τ : C_w →ₐ[O] C_v) (hA_comp : τ.comp π_Aw = π_Av) (hB_comp : τ.comp π_Bw = π_Bv) :
    ((A × B) ⧸ LinearMap.range (inclFiber π_Aw π_Bw)) →ₗ[O]
      ((A × B) ⧸ LinearMap.range (inclFiber π_Av π_Bv)) :=
  Submodule.factor (by
    rw [range_inclFiber, range_inclFiber]
    exact heckeFiberProduct_le_of_tower τ hA_comp hB_comp)

/-- Surjectivity of the normalization cokernel transition map `towerCokernelMap`. -/
theorem towerCokernelMap_surjective {π_Aw : A →ₐ[O] C_w} {π_Bw : B →ₐ[O] C_w}
    {π_Av : A →ₐ[O] C_v} {π_Bv : B →ₐ[O] C_v}
    (τ : C_w →ₐ[O] C_v) (hA_comp : τ.comp π_Aw = π_Av) (hB_comp : τ.comp π_Bw = π_Bv) :
    Function.Surjective (towerCokernelMap τ hA_comp hB_comp) := fun q =>
  let ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ q
  ⟨Submodule.Quotient.mk x, hx⟩

/-- Naturality of Hida's cokernel isomorphism `congruenceCokernelEquiv` along tower transitions. -/
theorem congruenceCokernelEquiv_tower_comm {π_Aw : A →ₐ[O] C_w} {π_Bw : B →ₐ[O] C_w}
    {π_Av : A →ₐ[O] C_v} {π_Bv : B →ₐ[O] C_v}
    (τ : C_w →ₐ[O] C_v) (hA_comp : τ.comp π_Aw = π_Av) (hB_comp : τ.comp π_Bw = π_Bv)
    (hAw : Function.Surjective π_Aw) (hAv : Function.Surjective π_Av)
    (q : (A × B) ⧸ LinearMap.range (inclFiber π_Aw π_Bw)) :
    τ (congruenceCokernelEquiv π_Aw π_Bw hAw q) =
      congruenceCokernelEquiv π_Av π_Bv hAv (towerCokernelMap τ hA_comp hB_comp q) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have h1 : τ (π_Aw x.1) = π_Av x.1 := AlgHom.congr_fun hA_comp x.1
  have h2 : τ (π_Bw x.2) = π_Bv x.2 := AlgHom.congr_fun hB_comp x.2
  change τ (π_Aw x.1 - π_Bw x.2) = π_Av x.1 - π_Bv x.2
  rw [map_sub, h1, h2]

/-- Cardinality divisibility `|A / I_{Eis, v}| ∣ |A / I_{Eis, w}|` along a congruence tower. -/
theorem card_congruenceQuotientA_dvd_of_tower {π_Aw : A →ₐ[O] C_w} {π_Av : A →ₐ[O] C_v}
    (τ : C_w →ₐ[O] C_v) (hA_comp : τ.comp π_Aw = π_Av)
    (π_Bw : B →ₐ[O] C_w) (π_Bv : B →ₐ[O] C_v) :
    Nat.card (A ⧸ congruenceIdealA π_Av π_Bv) ∣ Nat.card (A ⧸ congruenceIdealA π_Aw π_Bw) := by
  rw [card_quotient_eq_mul_of_le (congruenceIdealA_le_of_tower τ hA_comp π_Bw π_Bv)]
  exact dvd_mul_left _ _

/-- Monotonicity `|A / I_{Eis, v}| ≤ |A / I_{Eis, w}|` along a finite tower step. -/
theorem card_congruenceQuotientA_le_of_tower {π_Aw : A →ₐ[O] C_w} {π_Av : A →ₐ[O] C_v}
    (τ : C_w →ₐ[O] C_v) (hA_comp : τ.comp π_Aw = π_Av)
    (π_Bw : B →ₐ[O] C_w) (π_Bv : B →ₐ[O] C_v) [Finite (A ⧸ congruenceIdealA π_Aw π_Bw)] :
    Nat.card (A ⧸ congruenceIdealA π_Av π_Bv) ≤ Nat.card (A ⧸ congruenceIdealA π_Aw π_Bw) :=
  Nat.le_of_dvd Nat.card_pos (card_congruenceQuotientA_dvd_of_tower τ hA_comp π_Bw π_Bv)

/-- Prime-power residue transition ring homomorphism `ZMod (p ^ w) →+* ZMod (p ^ v)` for `v ≤ w`. -/
@[expose]
def zmodPowTransition (p : ℕ) {v w : ℕ} (hvw : v ≤ w) : ZMod (p ^ w) →+* ZMod (p ^ v) :=
  ZMod.castHom (pow_dvd_pow p hvw) (ZMod (p ^ v))

/-- Prime-power residue transition `ℤ`-algebra morphism `ZMod (p ^ w) →ₐ[ℤ] ZMod (p ^ v)`. -/
@[expose]
def zmodPowTransitionAlgHom (p : ℕ) {v w : ℕ} (hvw : v ≤ w) : ZMod (p ^ w) →ₐ[ℤ] ZMod (p ^ v) :=
  (zmodPowTransition p hvw).toIntAlgHom

/-- Surjectivity of `zmodPowTransition p hvw : ZMod (p ^ w) →+* ZMod (p ^ v)`. -/
theorem zmodPowTransition_surjective (p : ℕ) {v w : ℕ} (hvw : v ≤ w) :
    Function.Surjective (zmodPowTransition p hvw) := ZMod.castHom_surjective (pow_dvd_pow p hvw)

/-- Identity law for `zmodPowTransition` at equal prime-power exponent `v = v`. -/
@[simp]
theorem zmodPowTransition_refl (p v : ℕ) :
    zmodPowTransition p (le_refl v) = RingHom.id (ZMod (p ^ v)) := by
  ext x
  simp [zmodPowTransition]

/-- Inverse-system transitivity of `zmodPowTransition` for `u ≤ v ≤ w`. -/
theorem zmodPowTransition_trans (p : ℕ) {u v w : ℕ} (huv : u ≤ v) (hvw : v ≤ w) :
    (zmodPowTransition p huv).comp (zmodPowTransition p hvw) =
      zmodPowTransition p (huv.trans hvw) := by
  ext x
  simp [zmodPowTransition]

/-- Antitone inclusion of concrete integral fiber-product Hecke rings: for `v ≤ w`,
`intEisensteinFiberProduct p w ≤ intEisensteinFiberProduct p v`. -/
theorem intEisensteinFiberProduct_antitone (p : ℕ) {v w : ℕ} (hvw : v ≤ w) :
    intEisensteinFiberProduct p w ≤ intEisensteinFiberProduct p v := by
  have hcomp : (zmodPowTransitionAlgHom p hvw).comp (intModPowAlgHom p w) =
      intModPowAlgHom p v := by ext
  exact heckeFiberProduct_le_of_tower (zmodPowTransitionAlgHom p hvw) hcomp hcomp

/-- Antitone inclusion of concrete integral Eisenstein congruence ideals: for `v ≤ w`,
`intEisensteinIdeal p w ≤ intEisensteinIdeal p v`. -/
theorem intEisensteinIdeal_antitone (p : ℕ) {v w : ℕ} (hvw : v ≤ w) :
    intEisensteinIdeal p w ≤ intEisensteinIdeal p v := by
  have hcomp : (zmodPowTransitionAlgHom p hvw).comp (intModPowAlgHom p w) =
      intModPowAlgHom p v := by ext
  exact congruenceIdealA_le_of_tower (zmodPowTransitionAlgHom p hvw) hcomp
    (intModPowAlgHom p w) (intModPowAlgHom p v)

/-- Master `p`-adic Eisenstein congruence tower theorem: given compatible congruence projections at
levels `v ≤ w` where `C_w` is finite and admits a surjective `p^w`-congruence quotient
`q_w : C_w →+* ZMod (p ^ w)` (e.g. from a constant-term congruence modulo `p^w`), the fiber
products and Eisenstein ideals are antitone, the quotient transition is surjective, and the
cuspidal congruence cardinality satisfies `p ^ v ≤ p ^ w ≤ Nat.card (A ⧸ I_{Eis, w})`. -/
theorem padic_eisenstein_tower_compatibility
    {π_Aw : A →ₐ[O] C_w} {π_Bw : B →ₐ[O] C_w}
    {π_Av : A →ₐ[O] C_v} {π_Bv : B →ₐ[O] C_v}
    (τ : C_w →ₐ[O] C_v) (hA_comp : τ.comp π_Aw = π_Av) (hB_comp : τ.comp π_Bw = π_Bv)
    (hAw : Function.Surjective π_Aw) [Finite C_w]
    {p v w : ℕ} (hp : 0 < p) (hvw : v ≤ w)
    (q_w : C_w →+* ZMod (p ^ w)) (hq_w : Function.Surjective q_w) :
    heckeFiberProduct π_Aw π_Bw ≤ heckeFiberProduct π_Av π_Bv ∧
      congruenceIdealA π_Aw π_Bw ≤ congruenceIdealA π_Av π_Bv ∧
      Function.Surjective (towerQuotientRingHomA τ hA_comp π_Bw π_Bv) ∧
      p ^ v ≤ p ^ w ∧
      p ^ w ≤ Nat.card (A ⧸ congruenceIdealA π_Aw π_Bw) := by
  refine ⟨heckeFiberProduct_le_of_tower τ hA_comp hB_comp,
    congruenceIdealA_le_of_tower τ hA_comp π_Bw π_Bv,
    towerQuotientRingHomA_surjective τ hA_comp π_Bw π_Bv,
    Nat.pow_le_pow_right hp hvw, ?_⟩
  rw [card_congruenceQuotientA_eq π_Aw π_Bw hAw]
  have hcard_cw : Nat.card C_w =
      Nat.card (RingHom.ker q_w) * Nat.card (C_w ⧸ RingHom.ker q_w) :=
    Submodule.card_eq_card_quotient_mul_card (RingHom.ker q_w)
  have hcard_zmod : Nat.card (C_w ⧸ RingHom.ker q_w) = p ^ w := by
    rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective hq_w).toEquiv]
    exact Nat.card_zmod (p ^ w)
  have hdvd : p ^ w ∣ Nat.card C_w := by
    rw [hcard_cw, hcard_zmod]
    exact dvd_mul_left (p ^ w) (Nat.card (RingHom.ker q_w))
  exact Nat.le_of_dvd Nat.card_pos hdvd

/-- Direct `ZMod (p ^ w)` congruence tower specialization: when `π_Aw : A →ₐ[ℤ] ZMod (p ^ w)` is
surjective and `π_Av = (zmodPowTransitionAlgHom p hvw).comp π_Aw`, we obtain exact cardinality
`Nat.card (A ⧸ I_{Eis, w}) = p ^ w` and monotone growth `p ^ v ≤ p ^ w = |A / I_{Eis, w}|`. -/
theorem zmodPow_congruence_tower_growth {R S : Type*} [CommRing R] [CommRing S]
    {p v w : ℕ} (π_Rw : R →ₐ[ℤ] ZMod (p ^ w)) (π_Sw : S →ₐ[ℤ] ZMod (p ^ w))
    (hRw : Function.Surjective π_Rw) (hp : 0 < p) (hvw : v ≤ w) :
    let τ := zmodPowTransitionAlgHom p hvw
    congruenceIdealA π_Rw π_Sw ≤ congruenceIdealA (τ.comp π_Rw) (τ.comp π_Sw) ∧
      p ^ v ≤ p ^ w ∧
      Nat.card (R ⧸ congruenceIdealA π_Rw π_Sw) = p ^ w ∧
      p ^ w ≤ Nat.card (R ⧸ congruenceIdealA π_Rw π_Sw) := by
  intro τ
  have hcard : Nat.card (R ⧸ congruenceIdealA π_Rw π_Sw) = p ^ w := by
    rw [card_congruenceQuotientA_eq π_Rw π_Sw hRw]
    exact Nat.card_zmod (p ^ w)
  exact ⟨congruenceIdealA_le_of_tower τ rfl π_Sw (τ.comp π_Sw),
    Nat.pow_le_pow_right hp hvw, hcard, le_of_eq hcard.symm⟩

end CongruenceTower

/-!
### 5. Sharpness Counterexample for Non-Surjective Component Projections
-/

section Counterexample

/-- Truncated polynomial ring `(ZMod p)[X] ⧸ (X ^ 2)` of dual numbers over `ZMod p`, serving as the
non-cyclic target congruence ring `C` in the hypothesis-sharpness counterexample. -/
abbrev DualZModPoly (p : ℕ) : Type :=
  Polynomial (ZMod p) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ 2}

private lemma coeff_zero_and_one_eq_zero_of_mem_span_X_sq (p : ℕ)
    {g : Polynomial (ZMod p)}
    (hg : g ∈ Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ 2}) :
    g.coeff 0 = 0 ∧ g.coeff 1 = 0 := by
  rw [Ideal.mem_span_singleton] at hg
  obtain ⟨q, rfl⟩ := hg
  have hmul : (Polynomial.X : Polynomial (ZMod p)) ^ 2 * q =
      Polynomial.X * (Polynomial.X * q) := by
    ring
  rw [hmul]
  refine ⟨Polynomial.coeff_X_mul_zero (Polynomial.X * q), ?_⟩
  rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]

private lemma poly_sub_linear_part_mem_span_X_sq (p : ℕ) (f : Polynomial (ZMod p)) :
    f - (Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X) ∈
      Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ 2} := by
  refine Polynomial.induction_on' (motive := fun g =>
      g - (Polynomial.C (g.coeff 0) + Polynomial.C (g.coeff 1) * Polynomial.X) ∈
        Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ 2}) f ?_ ?_
  · intro f₁ f₂ hf₁ hf₂
    have hlin : (f₁ + f₂) -
        (Polynomial.C ((f₁ + f₂).coeff 0) + Polynomial.C ((f₁ + f₂).coeff 1) * Polynomial.X) =
        (f₁ - (Polynomial.C (f₁.coeff 0) + Polynomial.C (f₁.coeff 1) * Polynomial.X)) +
          (f₂ - (Polynomial.C (f₂.coeff 0) + Polynomial.C (f₂.coeff 1) * Polynomial.X)) := by
      simp only [Polynomial.coeff_add, map_add]
      ring
    rw [hlin]
    exact Ideal.add_mem _ hf₁ hf₂
  · intro n a
    rcases n with _ | _ | m
    · simp
    · have hmon1 : Polynomial.monomial 1 a = Polynomial.C a * Polynomial.X := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_one]
      simp [hmon1]
    · have hc0 : (Polynomial.monomial (m + 2) a).coeff 0 = 0 := by simp [Polynomial.coeff_monomial]
      have hc1 : (Polynomial.monomial (m + 2) a).coeff 1 = 0 := by simp [Polynomial.coeff_monomial]
      rw [hc0, hc1, map_zero, zero_mul, add_zero, sub_zero, Ideal.mem_span_singleton]
      refine ⟨Polynomial.monomial m a, ?_⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
      ring

/-- Explicit bijection `DualZModPoly p ≃ ZMod p × ZMod p` extracting `(coeff 0, coeff 1)`. -/
@[expose]
noncomputable def dualZModPolyEquivProd (p : ℕ) : DualZModPoly p ≃ ZMod p × ZMod p where
  toFun := Quotient.lift (fun f : Polynomial (ZMod p) => (f.coeff 0, f.coeff 1)) (by
    intro f₁ f₂ hrel
    have hmem : f₁ - f₂ ∈ Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ 2} :=
      (Submodule.quotientRel_def _).mp hrel
    obtain ⟨h0, h1⟩ := coeff_zero_and_one_eq_zero_of_mem_span_X_sq p hmem
    rw [Polynomial.coeff_sub, sub_eq_zero] at h0 h1
    exact Prod.ext h0 h1)
  invFun pair := Ideal.Quotient.mk _ (Polynomial.C pair.1 + Polynomial.C pair.2 * Polynomial.X)
  left_inv q := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk _
        (Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X) =
      Ideal.Quotient.mk _ f
    rw [Ideal.Quotient.eq]
    have hmem := poly_sub_linear_part_mem_span_X_sq p f
    have hneg : Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X - f =
        -(f - (Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X)) := by ring
    rw [hneg]
    exact Submodule.neg_mem _ hmem
  right_inv pair := by
    rcases pair with ⟨c₀, c₁⟩
    change ((Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X).coeff 0,
      (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X).coeff 1) = (c₀, c₁)
    simp

/-- Evaluating `dualZModPolyEquivProd p` on a polynomial class returns `(coeff 0, coeff 1)`. -/
@[scoped simp]
theorem dualZModPolyEquivProd_mk (p : ℕ) (f : Polynomial (ZMod p)) :
    dualZModPolyEquivProd p (Ideal.Quotient.mk _ f) = (f.coeff 0, f.coeff 1) := rfl

/-- Exact cardinality `Nat.card (DualZModPoly p) = p ^ 2`. -/
theorem card_dualZModPoly (p : ℕ) : Nat.card (DualZModPoly p) = p ^ 2 := by
  rw [Nat.card_congr (dualZModPolyEquivProd p), Nat.card_prod, Nat.card_zmod, sq]

/-- Surjective `ℤ`-algebra projection `π_A : ℤ[X] →ₐ[ℤ] (ZMod p)[X] ⧸ (X ^ 2)`. -/
@[expose]
noncomputable def counterexampleProjA (p : ℕ) : Polynomial ℤ →ₐ[ℤ] DualZModPoly p :=
  (Ideal.Quotient.mkₐ ℤ (Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ 2})).comp
    (Polynomial.mapAlgHom (Algebra.ofId ℤ (ZMod p)))

/-- Non-surjective `ℤ`-algebra map `π_B : ℤ →ₐ[ℤ] (ZMod p)[X] ⧸ (X ^ 2)`. -/
@[expose]
noncomputable def counterexampleProjB (p : ℕ) : ℤ →ₐ[ℤ] DualZModPoly p :=
  Algebra.ofId ℤ (DualZModPoly p)

/-- Surjectivity of `counterexampleProjA p : ℤ[X] →ₐ[ℤ] DualZModPoly p`. -/
theorem counterexampleProjA_surjective (p : ℕ) : Function.Surjective (counterexampleProjA p) := by
  have hsurj_id : Function.Surjective (Algebra.ofId ℤ (ZMod p)).toRingHom := fun c =>
    let ⟨n, hn⟩ := ZMod.intCast_surjective c
    ⟨n, (eq_intCast (Algebra.ofId ℤ (ZMod p)).toRingHom n).trans hn⟩
  exact (Ideal.Quotient.mk_surjective).comp (Polynomial.map_surjective _ hsurj_id)

private lemma dualZModPolyEquivProd_counterexampleProjB (p : ℕ) (n : ℤ) :
    dualZModPolyEquivProd p (counterexampleProjB p n) = ((n : ZMod p), 0) := by
  let I : Ideal (Polynomial (ZMod p)) := Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ 2}
  have hcast : counterexampleProjB p n = Ideal.Quotient.mk I (Polynomial.C (n : ZMod p)) := by
    rw [counterexampleProjB, eq_intCast (Algebra.ofId ℤ (DualZModPoly p)) n]
    rw [← map_intCast (Ideal.Quotient.mk I), ← Polynomial.C_eq_intCast]
  rw [hcast, dualZModPolyEquivProd_mk, Polynomial.coeff_C_zero]
  rw [Polynomial.coeff_C_of_ne_zero one_ne_zero]

private lemma one_ne_zero_zmod_of_one_lt {p : ℕ} (hp : 1 < p) : (1 : ZMod p) ≠ 0 := by
  intro h10
  have hdvd : (p : ℤ) ∣ 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_one]
    exact h10
  have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
  omega

/-- For `1 < p`, `counterexampleProjB p : ℤ →ₐ[ℤ] DualZModPoly p` is NOT surjective. -/
theorem not_surjective_counterexampleProjB {p : ℕ} (hp : 1 < p) :
    ¬ Function.Surjective (counterexampleProjB p) := by
  intro hsurj
  obtain ⟨n, hn⟩ := hsurj (Ideal.Quotient.mk _ Polynomial.X)
  have hpair := congr_arg (dualZModPolyEquivProd p) hn
  rw [dualZModPolyEquivProd_counterexampleProjB, dualZModPolyEquivProd_mk] at hpair
  have h01 : (0 : ZMod p) = 1 := by simpa using congr_arg Prod.snd hpair
  exact one_ne_zero_zmod_of_one_lt hp h01.symm

/-- For `1 < p`, `fstProj : ℤ[X] ×_C ℤ →ₐ[ℤ] ℤ[X]` is NOT surjective (`X` has no lift). -/
theorem not_surjective_fstProj_counterexample {p : ℕ} (hp : 1 < p) :
    ¬ Function.Surjective (fstProj (counterexampleProjA p) (counterexampleProjB p)) := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj Polynomial.X
  have hrel : counterexampleProjA p x.1.1 = counterexampleProjB p x.1.2 := x.2
  have hx1 : x.1.1 = Polynomial.X := hx
  rw [hx1] at hrel
  have hX : counterexampleProjA p Polynomial.X = Ideal.Quotient.mk _ Polynomial.X := by
    rw [counterexampleProjA, AlgHom.comp_apply, Polynomial.coe_mapAlgHom, Polynomial.map_X]
    rfl
  rw [hX] at hrel
  have hpair := congr_arg (dualZModPolyEquivProd p) hrel
  rw [dualZModPolyEquivProd_mk, dualZModPolyEquivProd_counterexampleProjB] at hpair
  have h10 : (1 : ZMod p) = 0 := by simpa using congr_arg Prod.snd hpair
  exact one_ne_zero_zmod_of_one_lt hp h10

/-- Cuspidal congruence quotient cardinality in the counterexample equals `p ^ 2`. -/
theorem card_congruenceQuotientA_counterexample (p : ℕ) :
    Nat.card (Polynomial ℤ ⧸ congruenceIdealA (counterexampleProjA p) (counterexampleProjB p)) =
      p ^ 2 := by
  rw [card_congruenceQuotientA_eq (counterexampleProjA p) (counterexampleProjB p)
    (counterexampleProjA_surjective p)]
  exact card_dualZModPoly p

/-- Eisenstein congruence quotient cardinality in the counterexample equals `p` (`ℤ / pℤ`),
strictly smaller than `p ^ 2` when `1 < p`. -/
theorem card_congruenceQuotientB_counterexample (p : ℕ) :
    Nat.card (ℤ ⧸ congruenceIdealB (counterexampleProjA p) (counterexampleProjB p)) = p := by
  have hker : congruenceIdealB (counterexampleProjA p) (counterexampleProjB p) =
      RingHom.ker (Int.castRingHom (ZMod p)) := by
    rw [congruenceIdealB_eq_ker]
    ext n
    simp only [RingHom.mem_ker, Int.coe_castRingHom]
    change counterexampleProjB p n = 0 ↔ (n : ZMod p) = 0
    rw [← (dualZModPolyEquivProd p).apply_eq_iff_eq]
    rw [dualZModPolyEquivProd_counterexampleProjB]
    have hzero : dualZModPolyEquivProd p 0 = (0, 0) :=
      dualZModPolyEquivProd_mk p 0
    rw [hzero, Prod.mk.injEq]
    simp
  have hequiv : (ℤ ⧸ congruenceIdealB (counterexampleProjA p) (counterexampleProjB p)) ≃+*
      ZMod p :=
    (Ideal.quotEquivOfEq hker).trans
      (RingHom.quotientKerEquivOfSurjective ZMod.intCast_surjective)
  rw [Nat.card_congr hequiv.toEquiv]
  exact Nat.card_zmod p

/-- Hypothesis-sharpness counterexample for Hida's congruence module theorem: for every prime `p`,
taking `A = ℤ[X]`, `B = ℤ`, and `C = (ZMod p)[X] ⧸ (X ^ 2)` gives a surjective `π_A` and a
non-surjective `π_B` for which `fstProj : A ×_C B → A` fails to be surjective and the two quotient
cardinalities `|A / I_A| = p ^ 2` and `|B / I_B| = p` do not match. -/
theorem nonsurjectiveProjection_congruenceMismatch_counterexample
    (p : ℕ) (hp : Nat.Prime p) :
    Function.Surjective (counterexampleProjA p) ∧
      ¬ Function.Surjective (counterexampleProjB p) ∧
      ¬ Function.Surjective (fstProj (counterexampleProjA p) (counterexampleProjB p)) ∧
      Nat.card (Polynomial ℤ ⧸
        congruenceIdealA (counterexampleProjA p) (counterexampleProjB p)) = p ^ 2 ∧
      Nat.card (ℤ ⧸ congruenceIdealB (counterexampleProjA p) (counterexampleProjB p)) = p ∧
      Nat.card (Polynomial ℤ ⧸
        congruenceIdealA (counterexampleProjA p) (counterexampleProjB p)) ≠
        Nat.card (ℤ ⧸ congruenceIdealB (counterexampleProjA p) (counterexampleProjB p)) := by
  have hp1 : 1 < p := hp.one_lt
  have hA := card_congruenceQuotientA_counterexample p
  have hB := card_congruenceQuotientB_counterexample p
  refine ⟨counterexampleProjA_surjective p,
    not_surjective_counterexampleProjB hp1,
    not_surjective_fstProj_counterexample hp1,
    hA, hB, ?_⟩
  rw [hA, hB]
  nlinarith

end Counterexample

end PaperLib.NumberTheory.Automorphic.CongruenceIdeal.CongruenceModule

end
