/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.FractionRing
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.DvrDualLength
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.HidaCongruenceIdeal

import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coalescent Reducible Deformation Base, Cotangent--Derivation Duality, and Congruence Bounds

Establishes the foundational commutative-algebraic layer for coalescent reducible deformation-to-
Hecke systems over a discrete valuation ring $\mathcal{O}$ under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Coalescent Reducible Systems and Cotangent Functoriality**:
   defines the pure-data carrier `CoalescentReducibleRing` and compatibility predicate
   `IsCoalescentReducibleRing` for a reducible deformation ring $R$ with Eisenstein augmentation
   $\pi_R : R \to_{\mathcal{O}} \mathcal{O}$ ($I_R = \ker \pi_R$) surjecting onto a modular Hecke
   algebra $\mathbb{T}$ with compatible augmentation $\pi_{\mathbb{T}} : \mathbb{T}
   \to_{\mathcal{O}} \mathcal{O}$ ($\pi_{\mathbb{T}} \circ \phi = \pi_R$). Constructs the
   canonical surjection $\Phi_R = I_R / I_R^2 \twoheadrightarrow I_{\mathbb{T}} / I_{\mathbb{T}}^2
   = \Phi_{\mathbb{T}}$, proving length monotonicity
   $\mathrm{length}_{\mathcal{O}}(\Phi_{\mathbb{T}}) \le \mathrm{length}_{\mathcal{O}}(\Phi_R)$
   and congruence ideal inclusion $\eta_R \le \eta_{\mathbb{T}}$.
2. **Cotangent--Derivation Tangent Equivalence and Divisible Matlis Selmer Bound**:
   proves the canonical isomorphism $\mathrm{Hom}_{\mathcal{O}}(\Phi_A, M) \simeq
   \mathrm{Der}_{\mathcal{O}}(A, M_{\lambda})$ (`augCotangentDualEquivDerivation`) and proves
   that any $\mathcal{O}$-module embedding into the divisible Matlis dual
   $\mathrm{Hom}_{\mathcal{O}}(\Phi_R, \mathrm{Frac}(\mathcal{O}) / \mathcal{O})$ has length
   bounded by $\mathrm{length}_{\mathcal{O}}(\Phi_R)$ in $\mathbb{N}\infty$.
3. **Unconditional Wiles--Lenstra Cotangent Congruence Inequality**:
   proves `dvr_congruence_length_le_idealCotangent`, showing
   $\mathrm{length}_{\mathcal{O}}(\mathcal{O} / \eta_{\mathbb{T}}) \le
   \mathrm{length}_{\mathcal{O}}(\Phi_{\mathbb{T}})$ for every finite free $\mathcal{O}$-algebra
   $\mathbb{T}$ of arbitrary rank over a discrete valuation ring $\mathcal{O}$ via Smith normal
   form, Nakayama's lemma, and adjugate annihilation.

## Main definitions

* `CoalescentReducibleRing`, `IsCoalescentReducibleRing`, `CoalescentReducibleRing.cotangentMap`.
* `augDerivationSubmodule`, `augCotangentDualEquivDerivation`, `ReducibleDivisibleQuot`.

## Main results

* `CoalescentReducibleRing.cotangentMap_surjective`,
  `CoalescentReducibleRing.length_cotangentT_le_cotangentR`,
  `CoalescentReducibleRing.congruenceIdealR_le_congruenceIdealT`,
  `CoalescentReducibleRing.length_congruenceT_le_congruenceR`.
* `selmer_length_le_cotangentR_of_injective_dual`.
* `dvr_congruence_length_le_idealCotangent`.

## References

* A. Wiles, *Modular elliptic curves and Fermat's Last Theorem*, *Ann. of Math.* (2) **141**
  (1995), no. 3, 443--551, Appendix, Proposition 2.
* H. W. Lenstra Jr., *Complete intersections and Gorenstein rings*, in *Elliptic Curves, Modular
  Forms, & Fermat's Last Theorem*, International Press (1995), 99--109.
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press (1986).
-/

public section

noncomputable section

open Ideal IsDiscreteValuationRing Matrix Module
open PaperLib.NumberTheory.Automorphic.CongruenceIdeal
open scoped BigOperators Pointwise

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Coalescent Symplectic Reducible Deformation Systems and Cotangent Functoriality -/

section CoalescentReducibleSystem

/-- Pure-data coalescent reducible deformation-to-Hecke system over a base ring `𝒪`, consisting
of a reducible deformation ring `R` with Eisenstein augmentation `augR : R →ₐ[𝒪] 𝒪`, a Hecke
algebra `𝕋` with augmentation `augT : 𝕋 →ₐ[𝒪] 𝒪`, and a modular specialization map
`heckeMap : R →ₐ[𝒪] 𝕋`. -/
structure CoalescentReducibleRing (𝒪 R 𝕋 : Type*) [CommRing 𝒪] [CommRing R] [CommRing 𝕋]
    [Algebra 𝒪 R] [Algebra 𝒪 𝕋] where
  /-- Reducible Klingen Eisenstein augmentation $\pi_R : R \to_{\mathcal{O}} \mathcal{O}$. -/
  augR : R →ₐ[𝒪] 𝒪
  /-- Modular Hecke Eisenstein augmentation $\pi_{\mathbb{T}} : \mathbb{T} \to_{\mathcal{O}}
  \mathcal{O}$. -/
  augT : 𝕋 →ₐ[𝒪] 𝒪
  /-- Modular Hecke specialization homomorphism $\phi : R \to_{\mathcal{O}} \mathbb{T}$. -/
  heckeMap : R →ₐ[𝒪] 𝕋

/-- Compatibility predicate for a `CoalescentReducibleRing`: `heckeMap` is surjective and
intertwines the two Eisenstein augmentations ($\pi_{\mathbb{T}} \circ \phi = \pi_R$). -/
@[expose]
def IsCoalescentReducibleRing {𝒪 R 𝕋 : Type*} [CommRing 𝒪] [CommRing R] [CommRing 𝕋]
    [Algebra 𝒪 R] [Algebra 𝒪 𝕋] (S : CoalescentReducibleRing 𝒪 R 𝕋) : Prop :=
  Function.Surjective S.heckeMap ∧ S.augT.comp S.heckeMap = S.augR

namespace CoalescentReducibleRing

variable {𝒪 R 𝕋 : Type*} [CommRing 𝒪] [CommRing R] [CommRing 𝕋] [Algebra 𝒪 R] [Algebra 𝒪 𝕋]

/-- Augmentation ideal $I_R = \ker \pi_R \trianglelefteq R$. -/
abbrev augIdealR (S : CoalescentReducibleRing 𝒪 R 𝕋) : Ideal R :=
  CongruenceIdeal.augIdeal S.augR

/-- Augmentation ideal $I_{\mathbb{T}} = \ker \pi_{\mathbb{T}} \trianglelefteq \mathbb{T}$. -/
abbrev augIdealT (S : CoalescentReducibleRing 𝒪 R 𝕋) : Ideal 𝕋 :=
  CongruenceIdeal.augIdeal S.augT

/-- Zariski / Kähler augmentation cotangent module $\Phi_R = I_R / I_R^2$. -/
abbrev cotangentR (S : CoalescentReducibleRing 𝒪 R 𝕋) : Type _ :=
  Ideal.Cotangent S.augIdealR

/-- Zariski / Kähler augmentation cotangent module $\Phi_{\mathbb{T}} =
I_{\mathbb{T}} / I_{\mathbb{T}}^2$. -/
abbrev cotangentT (S : CoalescentReducibleRing 𝒪 R 𝕋) : Type _ :=
  Ideal.Cotangent S.augIdealT

/-- Wiles--Hida congruence ideal $\eta_R = \pi_R(\mathrm{Ann}_R(I_R)) \trianglelefteq \mathcal{O}$.
-/
abbrev congruenceIdealR (S : CoalescentReducibleRing 𝒪 R 𝕋) : Ideal 𝒪 :=
  CongruenceIdeal.hidaCongruenceIdeal 𝒪 R S.augR

/-- Wiles--Hida congruence ideal $\eta_{\mathbb{T}} =
\pi_{\mathbb{T}}(\mathrm{Ann}_{\mathbb{T}}(I_{\mathbb{T}})) \trianglelefteq \mathcal{O}$. -/
abbrev congruenceIdealT (S : CoalescentReducibleRing 𝒪 R 𝕋) : Ideal 𝒪 :=
  CongruenceIdeal.hidaCongruenceIdeal 𝒪 𝕋 S.augT

/-- Compatibility of `S.heckeMap` on elements of `S.augIdealR`. -/
theorem heckeMap_mem_augIdealT {S : CoalescentReducibleRing 𝒪 R 𝕋}
    (hS : IsCoalescentReducibleRing S) {r : R} (hr : r ∈ S.augIdealR) :
    S.heckeMap r ∈ S.augIdealT := by
  change S.augT (S.heckeMap r) = 0
  exact (AlgHom.congr_fun hS.2 r).trans hr

/-- Canonical `𝒪`-linear cotangent homomorphism $\Phi_R = I_R / I_R^2 \to I_{\mathbb{T}} /
I_{\mathbb{T}}^2 = \Phi_{\mathbb{T}}$ induced by `S.heckeMap`. -/
@[expose]
def cotangentMap (S : CoalescentReducibleRing 𝒪 R 𝕋) (hS : IsCoalescentReducibleRing S) :
    S.cotangentR →ₗ[𝒪] S.cotangentT := by
  let I := S.augIdealR
  let J := S.augIdealT
  let fRaw : I →ₗ[𝒪] J.Cotangent :=
    { toFun := fun x ↦ J.toCotangent ⟨S.heckeMap x.1, heckeMap_mem_augIdealT hS x.2⟩
      map_add' := fun x y ↦ by
        rw [← map_add]
        exact congrArg J.toCotangent (Subtype.ext (map_add S.heckeMap x.1 y.1))
      map_smul' := fun c x ↦ by
        have hsub : (⟨S.heckeMap (c • x : I).1, heckeMap_mem_augIdealT hS (c • x).2⟩ : J) =
            c • (⟨S.heckeMap x.1, heckeMap_mem_augIdealT hS x.2⟩ : J) :=
          Subtype.ext (by change S.heckeMap (c • x.1) = c • S.heckeMap x.1; exact map_smul _ c x.1)
        change J.toCotangent _ = c • J.toCotangent _
        rw [hsub]
        exact (J.toCotangent.restrictScalars 𝒪).map_smul c _ }
  have hker : (I • ⊤ : Submodule R I).restrictScalars 𝒪 ≤ LinearMap.ker fRaw := by
    intro z hz
    rw [Submodule.restrictScalars_mem] at hz
    rw [LinearMap.mem_ker]
    refine Submodule.smul_induction_on hz (fun r hr x _ ↦ ?_)
      (fun a b ha hb ↦ by rw [map_add, ha, hb, add_zero])
    change J.toCotangent ⟨S.heckeMap (r * x.1), _⟩ = 0
    rw [Ideal.toCotangent_eq_zero]
    change S.heckeMap (r * x.1) ∈ J ^ 2
    rw [map_mul, pow_two]
    exact Ideal.mul_mem_mul (heckeMap_mem_augIdealT hS hr) (heckeMap_mem_augIdealT hS x.2)
  exact Submodule.liftQ ((I • ⊤ : Submodule R I).restrictScalars 𝒪) fRaw hker

/-- Evaluation of `cotangentMap` on `Ideal.toCotangent` classes. -/
@[simp]
theorem cotangentMap_toCotangent (S : CoalescentReducibleRing 𝒪 R 𝕋)
    (hS : IsCoalescentReducibleRing S) (x : S.augIdealR) :
    S.cotangentMap hS (S.augIdealR.toCotangent x) =
      S.augIdealT.toCotangent ⟨S.heckeMap x.1, heckeMap_mem_augIdealT hS x.2⟩ :=
  rfl

/-- Surjectivity of $\Phi_R \twoheadrightarrow \Phi_{\mathbb{T}}$ induced by
$\phi : R \twoheadrightarrow \mathbb{T}$. -/
theorem cotangentMap_surjective (S : CoalescentReducibleRing 𝒪 R 𝕋)
    (hS : IsCoalescentReducibleRing S) :
    Function.Surjective (S.cotangentMap hS) := by
  intro q
  obtain ⟨⟨t, ht⟩, rfl⟩ := S.augIdealT.toCotangent_surjective q
  obtain ⟨r, hr_eq⟩ := hS.1 t
  have hr_mem : r ∈ S.augIdealR := by
    change S.augR r = 0
    rw [← AlgHom.congr_fun hS.2 r, AlgHom.comp_apply, hr_eq]
    exact ht
  refine ⟨S.augIdealR.toCotangent ⟨r, hr_mem⟩, ?_⟩
  rw [cotangentMap_toCotangent]
  exact congrArg S.augIdealT.toCotangent (Subtype.ext hr_eq)

/-- Cotangent length monotonicity $\mathrm{length}_{\mathcal{O}}(\Phi_{\mathbb{T}}) \le
\mathrm{length}_{\mathcal{O}}(\Phi_R)$. -/
theorem length_cotangentT_le_cotangentR (S : CoalescentReducibleRing 𝒪 R 𝕋)
    (hS : IsCoalescentReducibleRing S) :
    Module.length 𝒪 S.cotangentT ≤ Module.length 𝒪 S.cotangentR :=
  Module.length_le_of_surjective (S.cotangentMap hS) (S.cotangentMap_surjective hS)

/-- Congruence ideal inclusion $\eta_R \le \eta_{\mathbb{T}}$ under any compatible surjection
$R \twoheadrightarrow \mathbb{T}$. -/
theorem congruenceIdealR_le_congruenceIdealT (S : CoalescentReducibleRing 𝒪 R 𝕋)
    (hS : IsCoalescentReducibleRing S) :
    S.congruenceIdealR ≤ S.congruenceIdealT := by
  intro a ha
  rw [CongruenceIdeal.mem_hidaCongruenceIdeal_iff] at ha ⊢
  obtain ⟨r, hr_ann, rfl⟩ := ha
  refine ⟨S.heckeMap r, fun t ht ↦ ?_, AlgHom.congr_fun hS.2 r⟩
  obtain ⟨x, rfl⟩ := hS.1 t
  have hx : x ∈ RingHom.ker S.augR.toRingHom := by
    change S.augR x = 0
    rw [← AlgHom.congr_fun hS.2 x, AlgHom.comp_apply]
    exact ht
  rw [← map_mul, hr_ann x hx, map_zero]

/-- Congruence colength monotonicity $\mathrm{length}_{\mathcal{O}}(\mathcal{O} /
\eta_{\mathbb{T}}) \le \mathrm{length}_{\mathcal{O}}(\mathcal{O} / \eta_R)$. -/
theorem length_congruenceT_le_congruenceR (S : CoalescentReducibleRing 𝒪 R 𝕋)
    (hS : IsCoalescentReducibleRing S) :
    Module.length 𝒪 (𝒪 ⧸ S.congruenceIdealT) ≤ Module.length 𝒪 (𝒪 ⧸ S.congruenceIdealR) :=
  Module.length_le_of_surjective (Submodule.factor (S.congruenceIdealR_le_congruenceIdealT hS))
    (Submodule.factor_surjective (S.congruenceIdealR_le_congruenceIdealT hS))

end CoalescentReducibleRing

/-! ### 2. Cotangent--Derivation Tangent Equivalence and Divisible Matlis Selmer Bound -/

/-- Submodule of `𝒪`-linear `lam`-derivations $D : A \to_{\mathcal{O}} M$ satisfying the Leibniz
rule $D(x y) = \lambda(x) D(y) + \lambda(y) D(x)$. -/
@[expose]
def augDerivationSubmodule {𝒪 A M : Type*} [CommRing 𝒪] [CommRing A] [Algebra 𝒪 A]
    [AddCommGroup M] [Module 𝒪 M] (lam : A →ₐ[𝒪] 𝒪) : Submodule 𝒪 (A →ₗ[𝒪] M) where
  carrier := { D : A →ₗ[𝒪] M | ∀ x y : A, D (x * y) = lam x • D y + lam y • D x }
  add_mem' {D₁ D₂} h₁ h₂ x y := by
    simp only [LinearMap.add_apply, h₁ x y, h₂ x y, smul_add]
    abel
  zero_mem' x y := by simp
  smul_mem' c {D} h x y := by
    simp only [LinearMap.smul_apply, h x y, smul_add, smul_comm c]

/-- Membership characterization for `augDerivationSubmodule`. -/
@[simp]
theorem mem_augDerivationSubmodule {𝒪 A M : Type*} [CommRing 𝒪] [CommRing A] [Algebra 𝒪 A]
    [AddCommGroup M] [Module 𝒪 M] (lam : A →ₐ[𝒪] 𝒪) (D : A →ₗ[𝒪] M) :
    D ∈ augDerivationSubmodule (M := M) lam ↔
      ∀ x y : A, D (x * y) = lam x • D y + lam y • D x :=
  Iff.rfl

/-- Centered element `x - algebraMap 𝒪 A (lam x)` belongs to `augIdeal lam`. -/
theorem sub_algMap_lam_mem_augIdeal {𝒪 A : Type*} [CommRing 𝒪] [CommRing A] [Algebra 𝒪 A]
    (lam : A →ₐ[𝒪] 𝒪) (x : A) :
    x - algebraMap 𝒪 A (lam x) ∈ CongruenceIdeal.augIdeal lam := by
  change lam (x - algebraMap 𝒪 A (lam x)) = 0
  rw [map_sub, lam.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]

/-- **Cotangent--Tangent Derivation Equivalence**: for any augmentation `lam : A →ₐ[𝒪] 𝒪` and
`𝒪`-module `M`, the `𝒪`-linear dual `(Ideal.Cotangent (augIdeal lam) →ₗ[𝒪] M)` is canonically
isomorphic to `augDerivationSubmodule (M := M) lam` (first-order deformations / Selmer tangent
cocycles). -/
@[expose]
def augCotangentDualEquivDerivation {𝒪 A M : Type*} [CommRing 𝒪] [CommRing A] [Algebra 𝒪 A]
    [AddCommGroup M] [Module 𝒪 M] (lam : A →ₐ[𝒪] 𝒪) :
    (Ideal.Cotangent (CongruenceIdeal.augIdeal lam) →ₗ[𝒪] M) ≃ₗ[𝒪]
      augDerivationSubmodule (M := M) lam := by
  let I := CongruenceIdeal.augIdeal lam
  let proj : A →ₗ[𝒪] I.Cotangent :=
    { toFun := fun x ↦ I.toCotangent ⟨x - algebraMap 𝒪 A (lam x), sub_algMap_lam_mem_augIdeal lam x⟩
      map_add' := fun x y ↦ by
        rw [← map_add]
        exact congrArg I.toCotangent (Subtype.ext (by simp only [Submodule.coe_add, map_add]; ring))
      map_smul' := fun r x ↦ by
        have hsub : (⟨r • x - algebraMap 𝒪 A (lam (r • x)),
            sub_algMap_lam_mem_augIdeal lam (r • x)⟩ : I) =
            r • (⟨x - algebraMap 𝒪 A (lam x), sub_algMap_lam_mem_augIdeal lam x⟩ : I) := by
          apply Subtype.ext
          change r • x - algebraMap 𝒪 A (lam (r • x)) = r • (x - algebraMap 𝒪 A (lam x))
          simp only [Algebra.smul_def, map_mul, lam.commutes, Algebra.algebraMap_self,
            RingHom.id_apply]
          ring
        change I.toCotangent _ = r • I.toCotangent _
        rw [hsub]
        exact (I.toCotangent.restrictScalars 𝒪).map_smul r _ }
  have hproj_mul : ∀ x y : A, proj (x * y) = lam x • proj y + lam y • proj x := fun x y ↦ by
    set p : A := x - algebraMap 𝒪 A (lam x)
    set q : A := y - algebraMap 𝒪 A (lam y)
    have hp : p ∈ I := sub_algMap_lam_mem_augIdeal lam x
    have hq : q ∈ I := sub_algMap_lam_mem_augIdeal lam y
    have hpq : p * q ∈ I ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul hp hq
    have hxy : x * y - algebraMap 𝒪 A (lam (x * y)) - (lam x • q + lam y • p) = p * q := by
      simp only [p, q, Algebra.smul_def, map_mul]; ring
    have hdiff : (⟨x * y - algebraMap 𝒪 A (lam (x * y)), sub_algMap_lam_mem_augIdeal lam (x * y)⟩ :
        I) - (lam x • (⟨q, hq⟩ : I) + lam y • (⟨p, hp⟩ : I)) =
        ⟨p * q, Ideal.pow_le_self (by norm_num) hpq⟩ := Subtype.ext hxy
    have hsmul : ∀ (c : 𝒪) (z : I), c • I.toCotangent z = I.toCotangent (c • z) :=
      fun c z ↦ ((I.toCotangent.restrictScalars 𝒪).map_smul c z).symm
    have h0 : proj (x * y) - (lam x • proj y + lam y • proj x) = 0 := by
      change I.toCotangent _ - (lam x • I.toCotangent ⟨q, hq⟩ + lam y • I.toCotangent ⟨p, hp⟩) = 0
      rw [hsmul, hsmul, ← map_add, ← map_sub, hdiff, Ideal.toCotangent_eq_zero]
      exact hpq
    exact sub_eq_zero.mp h0
  let fwd : (I.Cotangent →ₗ[𝒪] M) →ₗ[𝒪] augDerivationSubmodule (M := M) lam :=
    { toFun := fun f ↦ ⟨f.comp proj, fun x y ↦ by
        simp only [LinearMap.comp_apply, hproj_mul x y, map_add, map_smul]⟩
      map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl) }
  let bwdFun : augDerivationSubmodule (M := M) lam → (I.Cotangent →ₗ[𝒪] M) := fun D ↦ by
    let gRaw : I →ₗ[𝒪] M :=
      { toFun := fun x ↦ D.1 x.1
        map_add' := fun _ _ ↦ map_add D.1 _ _
        map_smul' := fun c x ↦ by
          change D.1 (c • x.1) = c • D.1 x.1
          exact map_smul D.1 c x.1 }
    have hker : (I • ⊤ : Submodule A I).restrictScalars 𝒪 ≤ LinearMap.ker gRaw := by
      intro z hz
      rw [Submodule.restrictScalars_mem] at hz
      rw [LinearMap.mem_ker]
      refine Submodule.smul_induction_on hz (fun a ha y _ ↦ ?_)
        (fun u v hu hv ↦ by rw [map_add, hu, hv, add_zero])
      change D.1 (a * y.1) = 0
      rw [D.2 a y.1, show lam a = 0 from ha, show lam y.1 = 0 from y.2, zero_smul, zero_smul,
        add_zero]
    exact Submodule.liftQ ((I • ⊤ : Submodule A I).restrictScalars 𝒪) gRaw hker
  let bwd : augDerivationSubmodule (M := M) lam →ₗ[𝒪] (I.Cotangent →ₗ[𝒪] M) :=
    { toFun := bwdFun
      map_add' := fun _ _ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := I.toCotangent_surjective q; rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := I.toCotangent_surjective q; rfl }
  refine LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun D ↦ Subtype.ext (LinearMap.ext fun x ↦ ?_))
    (LinearMap.ext fun f ↦ LinearMap.ext fun q ↦ ?_)
  · have hD1 : D.1 1 = 0 := by
      have h11 := D.2 1 1
      rw [mul_one, map_one lam, one_smul] at h11
      simpa only [sub_self, add_sub_cancel_right] using (congrArg (· - D.1 1) h11).symm
    have hDalg : ∀ r : 𝒪, D.1 (algebraMap 𝒪 A r) = 0 := fun r ↦ by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hD1, smul_zero]
    change D.1 (x - algebraMap 𝒪 A (lam x)) = D.1 x
    rw [map_sub, hDalg, sub_zero]
  · obtain ⟨x, rfl⟩ := I.toCotangent_surjective q
    have hsub : (⟨x.1 - algebraMap 𝒪 A (lam x.1), sub_algMap_lam_mem_augIdeal lam x.1⟩ : I) = x :=
      Subtype.ext (by simp [show lam x.1 = 0 from x.2])
    change f (I.toCotangent _) = f (I.toCotangent x)
    rw [hsub]

/-- Canonical divisible Matlis dualizing module `Frac(𝒪) / 𝒪` (definitionally identical to
`SiegelPatchingEngine.PatchedDivisibleQuot 𝒪` and `SymplecticGmaSelmer.DvrDivisibleQuot 𝒪`). -/
abbrev ReducibleDivisibleQuot (𝒪 : Type*) [CommRing 𝒪] : Type _ :=
  FractionRing 𝒪 ⧸ (Algebra.linearMap 𝒪 (FractionRing 𝒪)).range

private lemma pow_uniformizer_smul_eq_zero_of_length_eq {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    ∀ (n : ℕ) {M : Type*} [AddCommGroup M] [Module 𝒪 M],
      Module.length 𝒪 M = (n : ℕ∞) → ∀ m : M, (ϖ ^ n) • m = 0
  | 0, M, _, _, hlen, _ => by
    have hsub : Subsingleton M := Module.length_eq_zero_iff.mp (by simpa using hlen)
    exact Subsingleton.elim _ 0
  | n + 1, M, _, _, hlen, m => by
    have hnt : Nontrivial M :=
      Module.length_pos_iff.mp (by rw [hlen]; exact Nat.cast_pos.mpr (Nat.succ_pos n))
    have hfin : IsFiniteLength 𝒪 M :=
      Module.length_ne_top_iff.mp (hlen ▸ ENat.natCast_ne_top (n + 1))
    have hart : IsArtinian 𝒪 M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).2
    have htop_ne : (⊤ : Submodule 𝒪 M) ≠ ⊥ := bot_ne_top.symm
    obtain ⟨K, hKatom, _⟩ := (eq_bot_or_exists_atom_le (⊤ : Submodule 𝒪 M)).resolve_left htop_ne
    have hKsimp : IsSimpleModule 𝒪 K := isSimpleModule_iff_isAtom.mpr hKatom
    have hlenK : Module.length 𝒪 K = 1 := Module.length_eq_one_iff.mpr hKsimp
    have hlenM := Module.length_eq_add_of_exact K.subtype K.mkQ
      (Submodule.subtype_injective K) (Submodule.mkQ_surjective K) (LinearMap.exact_subtype_mkQ K)
    have hq_lt : Module.length 𝒪 (M ⧸ K) < ⊤ :=
      lt_of_le_of_lt (Module.length_le_of_surjective K.mkQ (Submodule.mkQ_surjective K))
        (hlen ▸ ENat.natCast_lt_top (n + 1))
    lift Module.length 𝒪 (M ⧸ K) to ℕ using hq_lt.ne with qlen hqlen
    have hq_eq : qlen = n := by
      have hc : ((n + 1 : ℕ) : ℕ∞) = ((1 + qlen : ℕ) : ℕ∞) := by
        rw [← hlen, hlenM, hlenK, Nat.cast_add, Nat.cast_one]
      have hnat : n + 1 = 1 + qlen := Nat.cast_injective hc
      omega
    have hq0 : (ϖ ^ n) • K.mkQ m = 0 :=
      pow_uniformizer_smul_eq_zero_of_length_eq hϖ n (hqlen.symm.trans (congrArg Nat.cast hq_eq)) _
    rw [← map_smul] at hq0
    have hmemK : (ϖ ^ n) • m ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hq0
    obtain ⟨eK⟩ := dvr_simpleModule_nonempty_equiv hϖ hKsimp
    have hϖK : ϖ • (⟨(ϖ ^ n) • m, hmemK⟩ : K) = 0 := eK.injective <| by
      rw [map_smul, map_zero]
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (eK ⟨(ϖ ^ n) • m, hmemK⟩)
      rw [← hr]
      change ϖ • Submodule.Quotient.mk (p := Ideal.span {ϖ}) r = 0
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Ideal.mem_span_singleton.mpr ⟨r, rfl⟩
    have hval := congrArg Subtype.val hϖK
    change ϖ • ((ϖ ^ n) • m) = 0 at hval
    rwa [pow_succ', mul_smul]

private def divisibleHomEquivTorsionHom {𝒪 Q : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup Q] [Module 𝒪 Q] {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ}
    (htor : ∀ q : Q, (ϖ ^ n) • q = 0) :
    (Q →ₗ[𝒪] ReducibleDivisibleQuot 𝒪) ≃ₗ[𝒪] (Q →ₗ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ n})) := by
  let K := FractionRing 𝒪
  let O_sub : Submodule 𝒪 K := (Algebra.linearMap 𝒪 K).range
  have hϖn_ne : algebraMap 𝒪 K (ϖ ^ n) ≠ 0 :=
    (map_ne_zero_iff (algebraMap 𝒪 K) (IsFractionRing.injective 𝒪 K)).mpr
      (pow_ne_zero n hϖ.ne_zero)
  let emb : (𝒪 ⧸ Ideal.span {ϖ ^ n}) →ₗ[𝒪] ReducibleDivisibleQuot 𝒪 :=
    Submodule.liftQ (Ideal.span {ϖ ^ n})
      { toFun := fun r ↦ Submodule.Quotient.mk ((algebraMap 𝒪 K (ϖ ^ n))⁻¹ * algebraMap 𝒪 K r)
        map_add' := fun r₁ r₂ ↦ by rw [map_add, mul_add]; rfl
        map_smul' := fun c r ↦ by
          change Submodule.Quotient.mk ((algebraMap 𝒪 K (ϖ ^ n))⁻¹ * algebraMap 𝒪 K (c * r)) =
            c • Submodule.Quotient.mk ((algebraMap 𝒪 K (ϖ ^ n))⁻¹ * algebraMap 𝒪 K r)
          rw [← Submodule.Quotient.mk_smul, Algebra.smul_def, map_mul]
          congr 1; ring }
      fun r hr ↦ by
        rw [LinearMap.mem_ker]
        change Submodule.Quotient.mk (p := O_sub)
          ((algebraMap 𝒪 K (ϖ ^ n))⁻¹ * algebraMap 𝒪 K r) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hr
        refine ⟨t, ?_⟩
        change algebraMap 𝒪 K t = (algebraMap 𝒪 K (ϖ ^ n))⁻¹ * algebraMap 𝒪 K (ϖ ^ n * t)
        rw [map_mul, ← mul_assoc, inv_mul_cancel₀ hϖn_ne, one_mul]
  have hemb_inj : Function.Injective emb := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [LinearMap.mem_ker] at hx
    obtain ⟨t, ht⟩ := (Submodule.Quotient.mk_eq_zero O_sub).mp hx
    have hmul : algebraMap 𝒪 K r = algebraMap 𝒪 K (ϖ ^ n * t) := by
      have ht' : algebraMap 𝒪 K t = (algebraMap 𝒪 K (ϖ ^ n))⁻¹ * algebraMap 𝒪 K r := ht
      rw [map_mul, ht', ← mul_assoc, mul_inv_cancel₀ hϖn_ne, one_mul]
    rw [Submodule.mem_bot]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr ⟨t, IsFractionRing.injective 𝒪 K hmul⟩)
  have hlift : ∀ (f : Q →ₗ[𝒪] ReducibleDivisibleQuot 𝒪) (q : Q),
      ∃ x : 𝒪 ⧸ Ideal.span {ϖ ^ n}, emb x = f q := fun f q ↦ by
    have h0 : (ϖ ^ n) • f q = 0 := by rw [← map_smul, htor q, map_zero]
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective O_sub (f q)
    rw [← hz, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨r, hr⟩ := h0
    refine ⟨Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) r, ?_⟩
    rw [← hz]
    change Submodule.Quotient.mk (p := O_sub)
      ((algebraMap 𝒪 K (ϖ ^ n))⁻¹ * algebraMap 𝒪 K r) = Submodule.Quotient.mk z
    have hrz : algebraMap 𝒪 K r = algebraMap 𝒪 K (ϖ ^ n) * z := by
      simpa only [Algebra.linearMap_apply, Algebra.smul_def] using hr
    rw [hrz, ← mul_assoc, inv_mul_cancel₀ hϖn_ne, one_mul]
  let chooseFun : (Q →ₗ[𝒪] ReducibleDivisibleQuot 𝒪) → Q → (𝒪 ⧸ Ideal.span {ϖ ^ n}) :=
    fun f q ↦ (hlift f q).choose
  have hchoose : ∀ f q, emb (chooseFun f q) = f q := fun f q ↦ (hlift f q).choose_spec
  refine LinearEquiv.ofLinearMap
    { toFun := fun f ↦
        { toFun := chooseFun f
          map_add' := fun q₁ q₂ ↦ hemb_inj <| by
            rw [hchoose f (q₁ + q₂), map_add emb, hchoose f q₁, hchoose f q₂, map_add f]
          map_smul' := fun c q ↦ hemb_inj <| by
            rw [RingHom.id_apply, hchoose f (c • q), map_smul emb, hchoose f q, map_smul f] }
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun q ↦ hemb_inj <| by
        change emb (chooseFun (f₁ + f₂) q) = emb (chooseFun f₁ q + chooseFun f₂ q)
        rw [hchoose (f₁ + f₂) q, map_add emb, hchoose f₁ q, hchoose f₂ q]; rfl
      map_smul' := fun c f ↦ LinearMap.ext fun q ↦ hemb_inj <| by
        change emb (chooseFun (c • f) q) = emb (c • chooseFun f q)
        rw [hchoose (c • f) q, map_smul emb, hchoose f q]; rfl }
    { toFun := fun φ ↦ emb.comp φ
      map_add' := fun _ _ ↦ LinearMap.ext fun q ↦ map_add emb _ _
      map_smul' := fun c _ ↦ LinearMap.ext fun q ↦ map_smul emb c _ }
    (LinearMap.ext fun φ ↦ LinearMap.ext fun q ↦ hemb_inj (hchoose (emb.comp φ) q))
    (LinearMap.ext fun f ↦ LinearMap.ext fun q ↦ hchoose f q)

/-- **Divisible Matlis Length Preservation**: for any finite-length `𝒪`-module `Q` over a DVR `𝒪`,
`Module.length 𝒪 (Q →ₗ[𝒪] ReducibleDivisibleQuot 𝒪) = Module.length 𝒪 Q`. -/
theorem length_divisibleDual_eq {𝒪 Q : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup Q] [Module 𝒪 Q]
    (hfin : Module.length 𝒪 Q < ⊤) :
    Module.length 𝒪 (Q →ₗ[𝒪] ReducibleDivisibleQuot 𝒪) = Module.length 𝒪 Q := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin.ne
  have htor := pow_uniformizer_smul_eq_zero_of_length_eq hϖ n hn.symm
  rw [(divisibleHomEquivTorsionHom hϖ htor).length_eq]
  exact dvr_length_hom_torsion_eq_length hϖ hfin htor

/-- **Divisible Matlis Selmer Length Bound**: any `𝒪`-module `Sel` embedding into the divisible
Matlis dual `(S.cotangentR →ₗ[𝒪] ReducibleDivisibleQuot 𝒪)` satisfies
`Module.length 𝒪 Sel ≤ Module.length 𝒪 S.cotangentR` in `ℕ∞`. -/
theorem selmer_length_le_cotangentR_of_injective_dual {𝒪 R 𝕋 Sel : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [CommRing R] [CommRing 𝕋] [Algebra 𝒪 R] [Algebra 𝒪 𝕋]
    [AddCommGroup Sel] [Module 𝒪 Sel] (S : CoalescentReducibleRing 𝒪 R 𝕋)
    (ι : Sel →ₗ[𝒪] (S.cotangentR →ₗ[𝒪] ReducibleDivisibleQuot 𝒪)) (hι : Function.Injective ι) :
    Module.length 𝒪 Sel ≤ Module.length 𝒪 S.cotangentR := by
  by_cases htop : Module.length 𝒪 S.cotangentR = ⊤
  · rw [htop]; exact le_top
  · exact (Module.length_le_of_injective ι hι).trans
      (length_divisibleDual_eq (lt_top_iff_ne_top.mpr htop)).le

end CoalescentReducibleSystem

/-! ### 3. Unconditional Wiles--Lenstra Cotangent Congruence Inequality -/

section WilesLenstraInequality

private lemma finrank_ker_eq_of_length_quot_ne_top {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {k : ℕ} (K : Submodule 𝒪 (Fin k → 𝒪))
    (hlen : Module.length 𝒪 ((Fin k → 𝒪) ⧸ K) ≠ ⊤) :
    Module.finrank 𝒪 K = Module.finrank 𝒪 (Fin k → 𝒪) := by
  classical
  obtain ⟨n, snf⟩ := K.smithNormalForm (Pi.basisFun 𝒪 (Fin k))
  have hsurj_f : Function.Surjective snf.f := by
    by_contra hns
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, i₀ ∉ Set.range snf.f := by
      by_contra! hall; exact hns fun i ↦ hall i
    let q : ((Fin k → 𝒪) ⧸ K) →ₗ[𝒪] 𝒪 :=
      K.liftQ (snf.bM.coord i₀) (snf.le_ker_coord_of_notMem_range hi₀)
    have hq : Function.Surjective q := fun r ↦
      ⟨Submodule.Quotient.mk (r • snf.bM i₀), by simp [q, Module.Basis.coord_apply]⟩
    have htop : ⊤ ≤ Module.length 𝒪 ((Fin k → 𝒪) ⧸ K) := by
      rw [← dvr_length_self_eq_top 𝒪]
      exact Module.length_le_of_surjective q hq
    exact hlen (top_le_iff.mp htop)
  have hcard : n = k := by
    simpa using Fintype.card_of_bijective ⟨snf.f.injective, hsurj_f⟩
  rw [Module.finrank_eq_card_basis snf.bN, Module.finrank_eq_card_basis snf.bM]
  simpa using hcard

private lemma mem_span_range_mul_ideal_aux {T : Type*} [CommRing T] {k : ℕ} (x : Fin k → T)
    (P : Ideal T) {w : T} (hw : w ∈ Ideal.span (Set.range x) * P) :
    ∃ p : Fin k → T, (∀ j, p j ∈ P) ∧ w = ∑ j : Fin k, p j * x j := by
  refine Submodule.mul_induction_on hw ?_ ?_
  · intro u hu z hz
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun T).mp hu
    refine ⟨fun j ↦ a j * z, fun j ↦ P.mul_mem_left (a j) hz, ?_⟩
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [smul_eq_mul]; ring
  · rintro w₁ w₂ ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, rfl⟩
    refine ⟨fun j ↦ p₁ j + p₂ j, fun j ↦ P.add_mem (hp₁ j) (hp₂ j), ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (add_mul (p₁ j) (p₂ j) (x j)).symm

/-- **Wiles--Lenstra Cotangent Congruence Inequality** (Wiles 1995, Appendix, Prop. 2; Lenstra
1995): for ANY discrete valuation ring `𝒪`, finite `𝒪`-algebra `𝕋` (of arbitrary rank, with no
complete-intersection or rank-$1$ hypothesis), and augmentation `lam : 𝕋 →ₐ[𝒪] 𝒪`,
`Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal 𝒪 𝕋 lam) ≤ Module.length 𝒪 (Ideal.Cotangent (augIdeal
lam))`. -/
theorem dvr_congruence_length_le_idealCotangent {𝒪 𝕋 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [CommRing 𝕋] [Algebra 𝒪 𝕋] [Module.Finite 𝒪 𝕋]
    (lam : 𝕋 →ₐ[𝒪] 𝒪) :
    Module.length 𝒪 (𝒪 ⧸ CongruenceIdeal.hidaCongruenceIdeal 𝒪 𝕋 lam) ≤
      Module.length 𝒪 (Ideal.Cotangent (CongruenceIdeal.augIdeal lam)) := by
  classical
  set P : Ideal 𝕋 := CongruenceIdeal.augIdeal lam
  by_cases hlen : Module.length 𝒪 (Ideal.Cotangent P) = ⊤
  · rw [hlen]; exact le_top
  have hNoeth : IsNoetherian 𝒪 𝕋 := isNoetherian_of_isNoetherianRing_of_finite 𝒪 𝕋
  have hPFG_O : (P.restrictScalars 𝒪).FG := hNoeth.noetherian (P.restrictScalars 𝒪)
  have hPFG_T : P.FG := by
    obtain ⟨s, hs⟩ := hPFG_O
    refine ⟨s, le_antisymm ?_ ?_⟩
    · refine Ideal.span_le.mpr fun y hy ↦ ?_
      have hy' : y ∈ Submodule.span 𝒪 (s : Set 𝕋) := Submodule.subset_span hy
      rw [hs] at hy'
      exact hy'
    · intro y hy
      have hy' : y ∈ Submodule.span 𝒪 (s : Set 𝕋) := by rw [hs]; exact hy
      exact (Submodule.span_le (p := (Ideal.span (s : Set 𝕋)).restrictScalars 𝒪)).mpr
        (fun z hz ↦ Ideal.subset_span hz) hy'
  have _ : Module.Finite 𝒪 (P.restrictScalars 𝒪) := Module.Finite.iff_fg.mpr hPFG_O
  have _ : Module.Finite 𝒪 (Ideal.Cotangent P) :=
    Module.Finite.of_surjective (P.toCotangent.restrictScalars 𝒪) P.toCotangent_surjective
  obtain ⟨k, gCot, hgCot⟩ := Module.Finite.exists_fin (R := 𝒪) (M := Ideal.Cotangent P)
  let π : (Fin k → 𝒪) →ₗ[𝒪] Ideal.Cotangent P :=
    { toFun := fun v ↦ ∑ i : Fin k, v i • gCot i
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, mul_smul] }
  have hπ : Function.Surjective π := fun m ↦
    (Submodule.mem_span_range_iff_exists_fun 𝒪).mp (hgCot.symm ▸ Submodule.mem_top)
  let K : Submodule 𝒪 (Fin k → 𝒪) := LinearMap.ker π
  let eQuot : ((Fin k → 𝒪) ⧸ K) ≃ₗ[𝒪] Ideal.Cotangent P := LinearMap.quotKerEquivOfSurjective π hπ
  have hr : Module.finrank 𝒪 K = Module.finrank 𝒪 (Fin k → 𝒪) :=
    finrank_ker_eq_of_length_quot_ne_top K (by rwa [eQuot.length_eq])
  let bK := Pi.basisFun 𝒪 (Fin k)
  set c : Fin k → 𝒪 := Submodule.smithNormalFormCoeffs bK hr
  let ePi : Ideal.Cotangent P ≃ₗ[𝒪] ∀ i : Fin k, 𝒪 ⧸ Ideal.span {c i} :=
    eQuot.symm.trans (Submodule.quotientEquivPiSpan K bK hr)
  have hlen_eq : Module.length 𝒪 (Ideal.Cotangent P) = ∑ i : Fin k, addVal 𝒪 (c i) := by
    rw [ePi.length_eq, Module.length_pi_of_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ Ring.ord_eq_addVal (c i)
  have hc_ne : ∀ i : Fin k, c i ≠ 0 := fun i hci ↦ hlen <| by
    rw [hlen_eq, eq_top_iff]
    calc ⊤ = addVal 𝒪 (c i) := by rw [hci, addVal_zero]
      _ ≤ ∑ j : Fin k, addVal 𝒪 (c j) :=
          Finset.single_le_sum (f := fun j ↦ addVal 𝒪 (c j)) (fun _ _ ↦ zero_le)
            (Finset.mem_univ i)
  choose pSub hpSub using fun i : Fin k ↦
    P.toCotangent_surjective (ePi.symm (Pi.single i (Submodule.Quotient.mk 1)))
  let x : Fin k → 𝕋 := fun i ↦ (pSub i).1
  have hcx_mem : ∀ i : Fin k, algebraMap 𝒪 𝕋 (c i) * x i ∈ P ^ 2 := fun i ↦ by
    have hsmul : c i • P.toCotangent (pSub i) = 0 := by
      rw [hpSub i, ← map_smul]
      have h0 : c i • (Pi.single i (Submodule.Quotient.mk (1 : 𝒪)) :
          ∀ j : Fin k, 𝒪 ⧸ Ideal.span {c j}) = 0 := by
        ext j
        by_cases hij : j = i
        · subst hij
          simp only [Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply, ← Submodule.Quotient.mk_smul,
            smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
          exact dvd_rfl
        · simp [hij]
      rw [h0, map_zero]
    have hsmul' : P.toCotangent (c i • pSub i) = 0 :=
      ((P.toCotangent.restrictScalars 𝒪).map_smul (c i) (pSub i)).trans hsmul
    rw [Ideal.toCotangent_eq_zero] at hsmul'
    change (c i • x i : 𝕋) ∈ P ^ 2 at hsmul'
    rwa [Algebra.smul_def] at hsmul'
  let N_sub : Ideal 𝕋 := Ideal.span (Set.range x)
  have hP_le : P ≤ N_sub ⊔ (P ^ 2) := by
    intro y hy
    let v := ePi (P.toCotangent ⟨y, hy⟩)
    choose r hr_mk using fun i : Fin k ↦ Submodule.Quotient.mk_surjective _ (v i)
    have hv_eq : v = ∑ i : Fin k, r i • (Pi.single i (Submodule.Quotient.mk (1 : 𝒪)) :
        ∀ j : Fin k, 𝒪 ⧸ Ideal.span {c j}) := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · rw [Pi.smul_apply, Pi.single_eq_same, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
          hr_mk j]
      · intro i _ hij; simp [hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    let pLin : P := ∑ i : Fin k, r i • pSub i
    have hpLin_val : (pLin : 𝕋) = ∑ i : Fin k, algebraMap 𝒪 𝕋 (r i) * x i := by
      change (P.subtype.restrictScalars 𝒪) (∑ i : Fin k, r i • pSub i) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul]
        exact Algebra.smul_def (r i) (x i)
    have hmk_eq : P.toCotangent ⟨y, hy⟩ = P.toCotangent pLin := by
      apply ePi.injective
      rw [show ePi (P.toCotangent ⟨y, hy⟩) = v from rfl, hv_eq]
      have hsum_q : P.toCotangent pLin = ∑ i : Fin k, r i • P.toCotangent (pSub i) := by
        change (P.toCotangent.restrictScalars 𝒪) (∑ i : Fin k, r i • pSub i) = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
      rw [hsum_q, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hpSub i, ePi.apply_symm_apply]
    have hdiff : y - ∑ i : Fin k, algebraMap 𝒪 𝕋 (r i) * x i ∈ P ^ 2 := by
      rw [← sub_eq_zero, ← map_sub, Ideal.toCotangent_eq_zero] at hmk_eq
      change y - (pLin : 𝕋) ∈ P ^ 2 at hmk_eq
      rwa [hpLin_val] at hmk_eq
    have hmemN : ∑ i : Fin k, algebraMap 𝒪 𝕋 (r i) * x i ∈ N_sub :=
      N_sub.sum_mem fun i _ ↦ N_sub.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩)
    rw [show y = (∑ i : Fin k, algebraMap 𝒪 𝕋 (r i) * x i) +
      (y - ∑ i : Fin k, algebraMap 𝒪 𝕋 (r i) * x i) by ring]
    exact Submodule.add_mem_sup hmemN hdiff
  let Q_mod : Submodule 𝕋 (𝕋 ⧸ N_sub) := Submodule.map (Submodule.mkQ N_sub) P
  have hQ_le : Q_mod ≤ P • Q_mod := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp (hP_le hy)
    rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N_sub).mpr hu, zero_add]
    rw [sq] at hw
    refine Submodule.mul_induction_on hw
      (fun p₁ hp₁ p₂ hp₂ ↦ by
        rw [← smul_eq_mul, map_smul]
        exact Submodule.smul_mem_smul hp₁ ⟨p₂, hp₂, rfl⟩)
      (fun a b ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
  obtain ⟨t₀, ht₀_mem, ht₀_ann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul P Q_mod
      (Submodule.FG.map (Submodule.mkQ N_sub) hPFG_T) hQ_le
  have ht₀_mul : ∀ y ∈ P, t₀ * y ∈ N_sub := fun y hy ↦
    (Submodule.Quotient.mk_eq_zero N_sub).mp (ht₀_ann _ ⟨y, hy, rfl⟩)
  have ht₀_P2 : ∀ w ∈ P ^ 2, t₀ * w ∈ N_sub * P := fun w hw ↦ by
    rw [sq] at hw
    refine Submodule.mul_induction_on hw
      (fun p₁ hp₁ p₂ hp₂ ↦ by rw [← mul_assoc]; exact Ideal.mul_mem_mul (ht₀_mul p₁ hp₁) hp₂)
      (fun a b ha hb ↦ by rw [mul_add]; exact Ideal.add_mem _ ha hb)
  have ht₀_cx : ∀ i : Fin k, t₀ * algebraMap 𝒪 𝕋 (c i) * x i ∈ N_sub * P := fun i ↦ by
    rw [mul_assoc]; exact ht₀_P2 _ (hcx_mem i)
  choose p hpP hp_rel using fun i : Fin k ↦ mem_span_range_mul_ideal_aux x P (ht₀_cx i)
  let M_mat : Matrix (Fin k) (Fin k) 𝕋 :=
    Matrix.of fun i j ↦ (if i = j then t₀ * algebraMap 𝒪 𝕋 (c i) else 0) - p i j
  have hMx : M_mat.mulVec x = 0 := by
    ext i
    simp only [M_mat, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp [hp_rel i]
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hdet_x : ∀ j : Fin k, M_mat.det * x j = 0 := fun j ↦ by
    have hadj : (M_mat.adjugate * M_mat).mulVec x = 0 := by
      rw [← Matrix.mulVec_mulVec, hMx, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
    exact congrFun hadj j
  have ha₀_ann : t₀ * M_mat.det ∈ P.annihilator := by
    rw [Submodule.mem_annihilator]
    intro y hy
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕋).mp (ht₀_mul y hy)
    change (t₀ * M_mat.det) * y = 0
    rw [show (t₀ * M_mat.det) * y = M_mat.det * (t₀ * y) by ring, ← ha, Finset.mul_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [smul_eq_mul]
    rw [show M_mat.det * (a j * x j) = a j * (M_mat.det * x j) by ring, hdet_x j, mul_zero]
  have hlam_t₀ : lam t₀ = 1 := sub_eq_zero.mp (by rw [← map_one lam, ← map_sub]; exact ht₀_mem)
  have hlam_a₀ : lam (t₀ * M_mat.det) = ∏ i : Fin k, c i := by
    rw [map_mul, hlam_t₀, one_mul]
    change lam.toRingHom M_mat.det = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    have hmap : M_mat.map lam.toRingHom = Matrix.diagonal c := by
      ext i j
      simp only [M_mat, Matrix.map_apply, Matrix.of_apply, map_sub, show lam.toRingHom (p i j) = 0
        from hpP i j, sub_zero]
      by_cases hij : i = j
      · subst hij; simp [RingHom.coe_coe, hlam_t₀, lam.commutes]
      · simp [hij]
    rw [hmap, Matrix.det_diagonal]
  have hprod_mem : (∏ i : Fin k, c i) ∈ CongruenceIdeal.hidaCongruenceIdeal 𝒪 𝕋 lam :=
    (CongruenceIdeal.mem_hidaCongruenceIdeal_iff lam).mpr
      ⟨t₀ * M_mat.det, Submodule.mem_annihilator.mp ha₀_ann, hlam_a₀⟩
  let ηT := CongruenceIdeal.hidaCongruenceIdeal 𝒪 𝕋 lam
  obtain ⟨gen, hgen_eq⟩ := Submodule.IsPrincipal.principal ηT
  have hgen_ideal : ηT = Ideal.span {gen} := hgen_eq
  have hgen_dvd : gen ∣ ∏ i : Fin k, c i := by
    rw [← Ideal.mem_span_singleton, ← hgen_ideal]; exact hprod_mem
  have hlen_gen : Module.length 𝒪 (𝒪 ⧸ Ideal.span {gen}) = addVal 𝒪 gen := Ring.ord_eq_addVal gen
  have hgen_ne : gen ≠ 0 := fun h0 ↦
    Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hc_ne i) (zero_dvd_iff.mp (h0 ▸ hgen_dvd))
  have _ := hgen_ne
  change Module.length 𝒪 (𝒪 ⧸ ηT) ≤ _
  rw [hgen_ideal, hlen_gen, hlen_eq, ← addVal_finset_prod]
  exact addVal_le_iff_dvd.mpr hgen_dvd

end WilesLenstraInequality

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
