module

public import
  PaperLib.Algebra.TensorProduct.ComodTwistedTensInterop.ComoduleAlgebraTwistedTensorProductBridge
public import PaperLib.Algebra.HopfAlgebra.HopfIdealAdjoint
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Rat.Init
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Bialgebra.Equiv
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.Quotient
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.Algebra.Bialgebra.Quotient
import TauCeti.Algebra.Coalgebra.Comodule.Basic
import TauCeti.Algebra.HopfAlgebra.Basic

/-!
# Comodule-Algebra Coinvariant Subrings, Hopf-Ideal Quotients, and Right-Adjoint Invariants

This module develops comodule-algebra coinvariant subalgebras and subrings, pushforward comodule
algebras along bialgebra morphisms, Hopf-ideal quotient coinvariants,
`PaperLib.HopfAlgebra.rightAdjointMap` invariants, and twisted tensor product coinvariants:

1. **Coinvariant subring closure and functoriality**: membership characterization
   `mem_coinvariants_toSubring`, scalar closure `coinvariants_toSubring_algebraMap_mem`,
   triviality and bottom inclusion (`coinvariants_toSubring_bot_le`,
   `coinvariants_toSubring_eq_top_iff`), and functoriality under equivariant algebra homomorphisms
   (`coinvariants_toSubring_map_le`).
2. **Pushforward comodule algebras and Hopf-ideal quotient restriction**: pushforward comodule
   algebra `pushforwardComoduleAlgebra` along any bialgebra homomorphism `f : H →ₐc[R] K`,
   coinvariant monotonicity (`coinvariants_pushforward_mono`,
   `coinvariants_toSubring_pushforward_mono`), the quotient comodule algebra
   `quotientComoduleAlgebra` for a `TauCeti.HopfIdeal`, agreement with
   `TauCeti.HopfIdeal.coinvariants` when `H` is commutative, and right-adjoint invariance modulo `I`
   (`quotientComoduleAlgebra_coinvariants_rightAdjoint_mod_hopfIdeal`).
3. **Right-adjoint invariants and center equality**: multiplicative distribution law
   `rightAdjointMap_mul_distrib` over any Hopf algebra, the subalgebra `rightAdjointInvariants` and
   its equality `rightAdjointInvariants_eq_center` with `Subalgebra.center`, and descent of
   quotient coinvariants into `rightAdjointInvariants R (H ⧸ I.toIdeal)`.
4. **Twisted tensor product coinvariant subring inclusion**: inclusion of the join of factor
   coinvariant subrings into the coinvariant subring of an equivariant twisted tensor product
   (`coinvariants_twistedTensor_inclusion`).
5. **Group-algebra normal-subgroup Hopf ideals and witnesses**: characterization of quotient
   coinvariants for a normal subgroup `N ⊴ G` as `R[N]`, stability under `rightAdjointMap`, a
   noncommutative witness on `ℚ[S₃]` with `A₃`, and a sharpness witness on the non-normal
   subgroup `⟨(0 1)⟩ ≤ S₃`.
-/

public section

open scoped TensorProduct Coalgebra

open Algebra.HopfIdealComodTwistInterop

namespace PaperLib.Algebra.HopfIdealComodTwistInterop

/-! ### 1. Coinvariant subring closure and functoriality -/

section CoinvariantSubring

section Semiring

variable {R H A B : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring A] [Algebra R A] [TauCeti.ComoduleAlgebra R H A]
  [Semiring B] [Algebra R B] [TauCeti.ComoduleAlgebra R H B]

/-- Any `R`-algebra homomorphism intertwining `coactAlgHom` maps coinvariants into
coinvariants. -/
theorem coinvariants_map_le (φ : A →ₐ[R] B)
    (hφ : (TauCeti.ComoduleAlgebra.coactAlgHom R H B).comp φ =
      (Algebra.TensorProduct.map φ (AlgHom.id R H)).comp
        (TauCeti.ComoduleAlgebra.coactAlgHom R H A)) :
    Subalgebra.map φ (TauCeti.ComoduleAlgebra.coinvariants R H A) ≤
      TauCeti.ComoduleAlgebra.coinvariants R H B := by
  intro _ hy
  rw [Subalgebra.mem_map] at hy
  rcases hy with ⟨a, ha, rfl⟩
  rw [TauCeti.ComoduleAlgebra.mem_coinvariants] at ha ⊢
  have h := AlgHom.congr_fun hφ a
  simp only [AlgHom.comp_apply, TauCeti.ComoduleAlgebra.coactAlgHom_apply] at h
  rw [h, ha, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

end Semiring

section Ring

variable {R H A B : Type*} [CommRing R] [Semiring H] [Bialgebra R H]
  [Ring A] [Algebra R A] [TauCeti.ComoduleAlgebra R H A]
  [Ring B] [Algebra R B] [TauCeti.ComoduleAlgebra R H B]

/-- Membership in the coinvariant subring is characterized by `coact a = a ⊗ₜ[R] 1`. -/
theorem mem_coinvariants_toSubring {a : A} :
    a ∈ (TauCeti.ComoduleAlgebra.coinvariants R H A).toSubring ↔
      TauCeti.Comodule.coact (R := R) (C := H) a = a ⊗ₜ[R] (1 : H) :=
  Iff.trans Subalgebra.mem_toSubring TauCeti.ComoduleAlgebra.mem_coinvariants

/-- Every scalar image `algebraMap R A r` lies in the coinvariant subring. -/
theorem coinvariants_toSubring_algebraMap_mem (r : R) :
    algebraMap R A r ∈ (TauCeti.ComoduleAlgebra.coinvariants R H A).toSubring :=
  Subalgebra.mem_toSubring.mpr ((TauCeti.ComoduleAlgebra.coinvariants R H A).algebraMap_mem r)

/-- The scalar subring `(⊥ : Subalgebra R A).toSubring` is contained in the coinvariant
subring. -/
theorem coinvariants_toSubring_bot_le :
    (⊥ : Subalgebra R A).toSubring ≤
      (TauCeti.ComoduleAlgebra.coinvariants R H A).toSubring := by
  intro a ha
  rw [Subalgebra.mem_toSubring] at ha ⊢
  exact (bot_le : (⊥ : Subalgebra R A) ≤ TauCeti.ComoduleAlgebra.coinvariants R H A) ha

/-- The coinvariant subring equals `⊤` if and only if the coaction is trivial on every element
of `A`. -/
theorem coinvariants_toSubring_eq_top_iff :
    (TauCeti.ComoduleAlgebra.coinvariants R H A).toSubring = ⊤ ↔
      ∀ a : A, TauCeti.Comodule.coact (R := R) (C := H) a = a ⊗ₜ[R] (1 : H) := by
  simp only [Subring.eq_top_iff', mem_coinvariants_toSubring]

/-- Any `R`-algebra homomorphism intertwining `coactAlgHom` maps the coinvariant subring into the
target coinvariant subring. -/
theorem coinvariants_toSubring_map_le (φ : A →ₐ[R] B)
    (hφ : (TauCeti.ComoduleAlgebra.coactAlgHom R H B).comp φ =
      (Algebra.TensorProduct.map φ (AlgHom.id R H)).comp
        (TauCeti.ComoduleAlgebra.coactAlgHom R H A)) :
    Subring.map φ.toRingHom (TauCeti.ComoduleAlgebra.coinvariants R H A).toSubring ≤
      (TauCeti.ComoduleAlgebra.coinvariants R H B).toSubring := by
  rintro _ ⟨a, ha, rfl⟩
  rw [Subalgebra.mem_toSubring]
  exact coinvariants_map_le φ hφ ⟨a, Subalgebra.mem_toSubring.mp ha, rfl⟩

end Ring

end CoinvariantSubring

/-! ### 2. Pushforward comodule algebras and Hopf-ideal quotient restriction -/

section PushforwardAndQuotient

section Pushforward

variable {R H K A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring K] [Bialgebra R K] [Semiring A] [Algebra R A] [TauCeti.ComoduleAlgebra R H A]

/-- Pushforward of a right `H`-comodule algebra structure on `A` along a bialgebra homomorphism
`f : H →ₐc[R] K`. -/
@[expose, instance_reducible]
noncomputable def pushforwardComoduleAlgebra (f : H →ₐc[R] K) :
    TauCeti.ComoduleAlgebra R K A where
  coact := f.toLinearMap.lTensor A ∘ₗ TauCeti.Comodule.coact (R := R) (C := H) (M := A)
  coassoc := by
    let ρ := TauCeti.Comodule.coact (R := R) (C := H) (M := A)
    let fL := f.toLinearMap
    ext a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hswap : ρ.rTensor K ∘ₗ fL.lTensor A = fL.lTensor (A ⊗[R] H) ∘ₗ ρ.rTensor H := by
      apply _root_.TensorProduct.ext'; intro _ _; rfl
    have h3 : _root_.TensorProduct.assoc R A K K ∘ₗ
        ((fL.lTensor A).rTensor K ∘ₗ fL.lTensor (A ⊗[R] H)) =
        (_root_.TensorProduct.map fL fL).lTensor A ∘ₗ _root_.TensorProduct.assoc R A H H := by
      apply _root_.TensorProduct.ext_threefold; intro _ _ _; rfl
    have h4 : (_root_.TensorProduct.map fL fL).lTensor A ∘ₗ Coalgebra.comul.lTensor A =
        Coalgebra.comul.lTensor A ∘ₗ fL.lTensor A := by
      rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp]
      congr 1; ext x; exact CoalgHomClass.map_comp_comul_apply f x
    have h1 : (fL.lTensor A ∘ₗ ρ).rTensor K (fL.lTensor A (ρ a)) =
        (fL.lTensor A).rTensor K (fL.lTensor (A ⊗[R] H) (ρ.rTensor H (ρ a))) := by
      rw [LinearMap.rTensor_comp_apply]
      exact congrArg ((fL.lTensor A).rTensor K) (LinearMap.congr_fun hswap (ρ a))
    have hco := TauCeti.Comodule.coassoc_apply (R := R) (C := H) a
    change _root_.TensorProduct.assoc R A H H (ρ.rTensor H (ρ a)) =
      Coalgebra.comul.lTensor A (ρ a) at hco
    rw [h1]
    change ((_root_.TensorProduct.assoc R A K K).toLinearMap ∘ₗ
        ((fL.lTensor A).rTensor K ∘ₗ fL.lTensor (A ⊗[R] H))) (ρ.rTensor H (ρ a)) = _
    rw [h3, LinearMap.comp_apply, LinearEquiv.coe_coe, hco, ← LinearMap.comp_apply, h4]
    rfl
  lTensor_counit_comp_coact := by
    rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp]
    have heps : Coalgebra.counit (R := R) (A := K) ∘ₗ f.toLinearMap =
        Coalgebra.counit (R := R) (A := H) := by
      ext x; exact CoalgHomClass.counit_comp_apply f x
    rw [heps]
    exact TauCeti.Comodule.lTensor_counit_comp_coact
  coact_one := by
    have hf1 : f.toLinearMap 1 = (1 : K) := map_one f
    simp only [LinearMap.comp_apply, TauCeti.ComoduleAlgebra.coact_one,
      Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul, hf1]
  coact_mul a b := by
    have hfmul (x y : H) : f.toLinearMap (x * y) = f.toLinearMap x * f.toLinearMap y :=
      map_mul f x y
    simp only [LinearMap.comp_apply, TauCeti.ComoduleAlgebra.coact_mul]
    induction TauCeti.Comodule.coact (R := R) (C := H) a using _root_.TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [add_mul, map_add, hx, hy]
    | tmul a₀ h₀ =>
      induction TauCeti.Comodule.coact (R := R) (C := H) b using
          _root_.TensorProduct.inductionOn with
      | add _ _ hx hy => simp only [mul_add, map_add, hx, hy]
      | tmul b₀ g₀ =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, hfmul]

/-- Definitional formula for the coaction of `pushforwardComoduleAlgebra`. -/
theorem pushforwardComoduleAlgebra_coact (f : H →ₐc[R] K) :
    (pushforwardComoduleAlgebra (A := A) f).coact =
      ((Algebra.TensorProduct.map (AlgHom.id R A) f.toAlgHom).comp
        (TauCeti.ComoduleAlgebra.coactAlgHom R H A)).toLinearMap := by
  ext a
  change (f.toLinearMap.lTensor A) (TauCeti.Comodule.coact (R := R) (C := H) a) =
    Algebra.TensorProduct.map (AlgHom.id R A) f.toAlgHom
      (TauCeti.ComoduleAlgebra.coactAlgHom R H A a)
  rw [TauCeti.ComoduleAlgebra.coactAlgHom_apply]
  induction TauCeti.Comodule.coact (R := R) (C := H) a using _root_.TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp only [LinearMap.lTensor_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rfl

/-- Pointwise evaluation of the coaction of `pushforwardComoduleAlgebra`. -/
theorem pushforwardComoduleAlgebra_coact_apply (f : H →ₐc[R] K) (a : A) :
    (pushforwardComoduleAlgebra (A := A) f).coact a =
      Algebra.TensorProduct.map (AlgHom.id R A) f.toAlgHom
        (TauCeti.Comodule.coact (R := R) (C := H) a) := by
  rw [pushforwardComoduleAlgebra_coact]
  simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply,
    TauCeti.ComoduleAlgebra.coactAlgHom_apply]

/-- Pointwise evaluation of `coactAlgHom` for `pushforwardComoduleAlgebra`. -/
theorem pushforwardComoduleAlgebra_coactAlgHom_apply (f : H →ₐc[R] K) (a : A) :
    let _ := pushforwardComoduleAlgebra (A := A) f
    TauCeti.ComoduleAlgebra.coactAlgHom R K A a =
      Algebra.TensorProduct.map (AlgHom.id R A) f.toAlgHom
        (TauCeti.ComoduleAlgebra.coactAlgHom R H A a) := by
  intro _
  rw [TauCeti.ComoduleAlgebra.coactAlgHom_apply, TauCeti.ComoduleAlgebra.coactAlgHom_apply]
  exact pushforwardComoduleAlgebra_coact_apply f a

/-- Membership characterization for coinvariants under `pushforwardComoduleAlgebra`. -/
theorem mem_coinvariants_pushforward_iff (f : H →ₐc[R] K) (a : A) :
    a ∈ @TauCeti.ComoduleAlgebra.coinvariants R K A _ _ _ _ _
        (pushforwardComoduleAlgebra (A := A) f) ↔
      Algebra.TensorProduct.map (AlgHom.id R A) f.toAlgHom
        (TauCeti.Comodule.coact (R := R) (C := H) a) = a ⊗ₜ[R] (1 : K) := by
  rw [@TauCeti.ComoduleAlgebra.mem_coinvariants R K A _ _ _ _ _
    (pushforwardComoduleAlgebra (A := A) f)]
  exact Eq.congr_left (pushforwardComoduleAlgebra_coact_apply f a)

/-- Coinvariants of the original `H`-coaction are coinvariants of the pushforward
`K`-coaction. -/
theorem coinvariants_le_coinvariants_pushforward (f : H →ₐc[R] K) :
    let _ := pushforwardComoduleAlgebra (A := A) f
    TauCeti.ComoduleAlgebra.coinvariants R H A ≤
      TauCeti.ComoduleAlgebra.coinvariants R K A := by
  intro _ a ha
  rw [TauCeti.ComoduleAlgebra.mem_coinvariants] at ha
  change a ∈ @TauCeti.ComoduleAlgebra.coinvariants R K A _ _ _ _ _
    (pushforwardComoduleAlgebra (A := A) f)
  rw [mem_coinvariants_pushforward_iff, ha, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, map_one]

/-- Monotonicity of pushforward coinvariant subalgebras under postcomposition `f₂ = g.comp f₁`. -/
theorem coinvariants_pushforward_mono {K₁ K₂ : Type*} [Semiring K₁] [Bialgebra R K₁]
    [Semiring K₂] [Bialgebra R K₂] (f₁ : H →ₐc[R] K₁) (f₂ : H →ₐc[R] K₂)
    (g : K₁ →ₐc[R] K₂) (hg : f₂ = g.comp f₁) :
    let _ := pushforwardComoduleAlgebra (A := A) f₁
    let _ := pushforwardComoduleAlgebra (A := A) f₂
    TauCeti.ComoduleAlgebra.coinvariants R K₁ A ≤
      TauCeti.ComoduleAlgebra.coinvariants R K₂ A := by
  intro _ _ a ha
  change a ∈ @TauCeti.ComoduleAlgebra.coinvariants R K₁ A _ _ _ _ _
    (pushforwardComoduleAlgebra (A := A) f₁) at ha
  change a ∈ @TauCeti.ComoduleAlgebra.coinvariants R K₂ A _ _ _ _ _
    (pushforwardComoduleAlgebra (A := A) f₂)
  rw [mem_coinvariants_pushforward_iff] at ha ⊢
  have hcomp :
      (Algebra.TensorProduct.map (AlgHom.id R A) g.toAlgHom).comp
          (Algebra.TensorProduct.map (AlgHom.id R A) f₁.toAlgHom) =
        Algebra.TensorProduct.map (AlgHom.id R A) f₂.toAlgHom := by
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, hg]
    rfl
  rw [← hcomp, AlgHom.comp_apply, ha, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]

end Pushforward

section PushforwardRing

variable {R H K A : Type*} [CommRing R] [Semiring H] [Bialgebra R H]
  [Semiring K] [Bialgebra R K] [Ring A] [Algebra R A] [TauCeti.ComoduleAlgebra R H A]

/-- Subring inclusion from `H`-coinvariants into pushforward `K`-coinvariants. -/
theorem coinvariants_toSubring_le_pushforward (f : H →ₐc[R] K) :
    let _ := pushforwardComoduleAlgebra (A := A) f
    (TauCeti.ComoduleAlgebra.coinvariants R H A).toSubring ≤
      (TauCeti.ComoduleAlgebra.coinvariants R K A).toSubring := by
  intro _ a ha
  rw [Subalgebra.mem_toSubring] at ha ⊢
  exact coinvariants_le_coinvariants_pushforward f ha

/-- Monotonicity of pushforward coinvariant subrings under postcomposition `f₂ = g.comp f₁`. -/
theorem coinvariants_toSubring_pushforward_mono {K₁ K₂ : Type*} [Semiring K₁] [Bialgebra R K₁]
    [Semiring K₂] [Bialgebra R K₂] (f₁ : H →ₐc[R] K₁) (f₂ : H →ₐc[R] K₂)
    (g : K₁ →ₐc[R] K₂) (hg : f₂ = g.comp f₁) :
    let _ := pushforwardComoduleAlgebra (A := A) f₁
    let _ := pushforwardComoduleAlgebra (A := A) f₂
    (TauCeti.ComoduleAlgebra.coinvariants R K₁ A).toSubring ≤
      (TauCeti.ComoduleAlgebra.coinvariants R K₂ A).toSubring := by
  intro _ _ a ha
  rw [Subalgebra.mem_toSubring] at ha ⊢
  exact coinvariants_pushforward_mono (A := A) f₁ f₂ g hg ha

end PushforwardRing

section QuotientComodule

variable {R H : Type*} [CommRing R] [Ring H] [HopfAlgebra R H]

/-- For a Hopf ideal `I` of `H`, equip `H` with the right `(H ⧸ I.toIdeal)`-comodule algebra
structure pushed forward from the regular comodule algebra `H` along the quotient morphism. -/
@[expose, instance_reducible]
noncomputable def quotientComoduleAlgebra (I : TauCeti.HopfIdeal R H) :
    TauCeti.ComoduleAlgebra R (H ⧸ I.toIdeal) H :=
  pushforwardComoduleAlgebra (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)

/-- Definitional equation for `quotientComoduleAlgebra`. -/
theorem quotientComoduleAlgebra_def (I : TauCeti.HopfIdeal R H) :
    quotientComoduleAlgebra I =
      pushforwardComoduleAlgebra (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal) :=
  rfl

/-- Evaluation of the coaction of `quotientComoduleAlgebra I`. -/
theorem quotientComoduleAlgebra_coact_apply (I : TauCeti.HopfIdeal R H) (h : H) :
    (quotientComoduleAlgebra I).coact h =
      Algebra.TensorProduct.map (AlgHom.id R H) (Ideal.Quotient.mkₐ R I.toIdeal)
        (Coalgebra.comul (R := R) h) := by
  rw [quotientComoduleAlgebra_def, pushforwardComoduleAlgebra_coact_apply,
    TauCeti.Comodule.instSelf_coact, Bialgebra.Quotient.mkBialgHom_toAlgHom]

/-- Enlarging a Hopf ideal `I ≤ J` enlarges the quotient coinvariant subalgebra. -/
theorem quotientComoduleAlgebra_coinvariants_le_of_le {I J : TauCeti.HopfIdeal R H}
    (hIJ : I ≤ J) :
    let _ := quotientComoduleAlgebra I
    let _ := quotientComoduleAlgebra J
    TauCeti.ComoduleAlgebra.coinvariants R (H ⧸ I.toIdeal) H ≤
      TauCeti.ComoduleAlgebra.coinvariants R (H ⧸ J.toIdeal) H :=
  coinvariants_pushforward_mono
    (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)
    (Bialgebra.Quotient.mkBialgHom (R := R) J.toIdeal)
    (hopfIdealQuotientFactorBialgHom (R := R) hIJ)
    (hopfIdealQuotientFactorBialgHom_comp (R := R) hIJ).symm

/-- Enlarging a Hopf ideal `I ≤ J` enlarges the quotient coinvariant subring. -/
theorem quotientComoduleAlgebra_coinvariants_mono {I J : TauCeti.HopfIdeal R H}
    (hIJ : I ≤ J) :
    let _ := quotientComoduleAlgebra I
    let _ := quotientComoduleAlgebra J
    (TauCeti.ComoduleAlgebra.coinvariants R (H ⧸ I.toIdeal) H).toSubring ≤
      (TauCeti.ComoduleAlgebra.coinvariants R (H ⧸ J.toIdeal) H).toSubring :=
  coinvariants_toSubring_pushforward_mono
    (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)
    (Bialgebra.Quotient.mkBialgHom (R := R) J.toIdeal)
    (hopfIdealQuotientFactorBialgHom (R := R) hIJ)
    (hopfIdealQuotientFactorBialgHom_comp (R := R) hIJ).symm

/-- Every coinvariant of `quotientComoduleAlgebra I` is congruent modulo `I` to its counit
scalar, without assuming `H` is commutative. -/
theorem quotientComoduleAlgebra_coinvariants_sub_counit_mem (I : TauCeti.HopfIdeal R H) {h : H}
    (hh : let _ := quotientComoduleAlgebra I
      h ∈ TauCeti.ComoduleAlgebra.coinvariants R (H ⧸ I.toIdeal) H) :
    h - algebraMap R H (Coalgebra.counit (R := R) h) ∈ I := by
  have hh' : h ∈ @TauCeti.ComoduleAlgebra.coinvariants R (H ⧸ I.toIdeal) H _ _ _ _ _
      (pushforwardComoduleAlgebra (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)) := hh
  rw [mem_coinvariants_pushforward_iff,
    TauCeti.Comodule.instSelf_coact, Bialgebra.Quotient.mkBialgHom_toAlgHom] at hh'
  let e : H ⊗[R] (H ⧸ I.toIdeal) →ₗ[R] H ⧸ I.toIdeal :=
    (_root_.TensorProduct.lid R (H ⧸ I.toIdeal)).toLinearMap ∘ₗ
      (Coalgebra.counit (R := R) (A := H)).rTensor (H ⧸ I.toIdeal)
  have hcomm : e ∘ₗ (Algebra.TensorProduct.map (AlgHom.id R H)
      (Ideal.Quotient.mkₐ R I.toIdeal)).toLinearMap =
      (Ideal.Quotient.mkₐ R I.toIdeal).toLinearMap ∘ₗ
        (_root_.TensorProduct.lid R H).toLinearMap ∘ₗ
          (Coalgebra.counit (R := R) (A := H)).rTensor H := by
    ext a b; simp [e, Algebra.smul_def]
  have hlhs : e (Algebra.TensorProduct.map (AlgHom.id R H) (Ideal.Quotient.mkₐ R I.toIdeal)
      (Coalgebra.comul (R := R) h)) = Ideal.Quotient.mk I.toIdeal h := by
    have hcomp := LinearMap.congr_fun hcomm (Coalgebra.comul (R := R) h)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_coe,
      Coalgebra.rTensor_counit_comul, _root_.TensorProduct.lid_tmul, one_smul] at hcomp
    rw [hcomp, Ideal.Quotient.mkₐ_eq_mk]
  have hrhs : e (h ⊗ₜ[R] (1 : H ⧸ I.toIdeal)) =
      Ideal.Quotient.mk I.toIdeal (algebraMap R H (Coalgebra.counit (R := R) h)) := by
    simp [e, Algebra.smul_def, Ideal.Quotient.mk_algebraMap]
  rw [hh', hrhs] at hlhs
  exact (TauCeti.HopfIdeal.mem_toIdeal).mp ((Ideal.Quotient.eq).mp hlhs.symm)

/-- Every element `h` in the coinvariant subring of `quotientComoduleAlgebra I` is invariant
under `PaperLib.HopfAlgebra.rightAdjointMap` modulo `I`, and hence right-adjoint invariant in
`H ⧸ I.toIdeal`. -/
theorem quotientComoduleAlgebra_coinvariants_rightAdjoint_mod_hopfIdeal
    (I : TauCeti.HopfIdeal R H) {h : H}
    (hh : let _ := quotientComoduleAlgebra I
      h ∈ (TauCeti.ComoduleAlgebra.coinvariants R (H ⧸ I.toIdeal) H).toSubring) :
    ∀ y : H, PaperLib.HopfAlgebra.rightAdjointMap R H y h -
      Coalgebra.counit (R := R) y • h ∈ I := by
  let _ := quotientComoduleAlgebra I
  have hsub : h - algebraMap R H (Coalgebra.counit (R := R) h) ∈ I :=
    quotientComoduleAlgebra_coinvariants_sub_counit_mem I (Subalgebra.mem_toSubring.mp hh)
  have hmk :
      Ideal.Quotient.mk I.toIdeal h =
        Coalgebra.counit (R := R) h • (1 : H ⧸ I.toIdeal) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Ideal.Quotient.mk_algebraMap]
    exact (Ideal.Quotient.eq).mpr ((TauCeti.HopfIdeal.mem_toIdeal).mpr hsub)
  rw [← hopfIdeal_rightAdjointMap_invariance_iff]
  intro q
  rw [hmk, map_smul, PaperLib.HopfAlgebra.rightAdjointMap_apply_one, smul_comm]

end QuotientComodule

section QuotientComoduleComm

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- For a commutative Hopf algebra `H`, the comodule-algebra coinvariants of
`quotientComoduleAlgebra I` agree with `I.coinvariants`. -/
theorem quotientComoduleAlgebra_coinvariants_eq_hopfIdeal_coinvariants
    (I : TauCeti.HopfIdeal R H) :
    let _ := quotientComoduleAlgebra I
    TauCeti.ComoduleAlgebra.coinvariants R (H ⧸ I.toIdeal) H = I.coinvariants := by
  intro _
  ext h
  change h ∈ @TauCeti.ComoduleAlgebra.coinvariants R (H ⧸ I.toIdeal) H _ _ _ _ _
      (pushforwardComoduleAlgebra (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)) ↔
    h ∈ I.coinvariants
  rw [mem_coinvariants_pushforward_iff,
    TauCeti.Comodule.instSelf_coact, Bialgebra.Quotient.mkBialgHom_toAlgHom,
    TauCeti.HopfIdeal.mem_coinvariants_iff]

/-- Subring equality between `quotientComoduleAlgebra I` coinvariants and `I.coinvariants` when
`H` is commutative. -/
theorem quotientComoduleAlgebra_coinvariants_toSubring_eq (I : TauCeti.HopfIdeal R H) :
    let _ := quotientComoduleAlgebra I
    (TauCeti.ComoduleAlgebra.coinvariants R (H ⧸ I.toIdeal) H).toSubring =
      I.coinvariants.toSubring := by
  intro _
  exact congrArg Subalgebra.toSubring
    (quotientComoduleAlgebra_coinvariants_eq_hopfIdeal_coinvariants I)

end QuotientComoduleComm

end PushforwardAndQuotient

/-! ### 3. `PaperLib.HopfAlgebra.rightAdjointMap` invariants and center equality -/

section RightAdjointInvariants

private noncomputable def middleMulAntipode (R H : Type*) [CommSemiring R] [Semiring H]
    [HopfAlgebra R H] : H ⊗[R] H →ₗ[R] H :=
  LinearMap.mul' R H ∘ₗ (HopfAlgebra.antipode R).lTensor H

private lemma middleMulAntipode_comul {R H : Type*} [CommSemiring R] [Semiring H]
    [HopfAlgebra R H] (d : H) :
    middleMulAntipode R H (Coalgebra.comul (R := R) d) =
      algebraMap R H (Coalgebra.counit (R := R) d) :=
  HopfAlgebra.mul_antipode_lTensor_comul_apply d

private noncomputable def mulDistribMidInner (R H : Type*) [CommSemiring R] [Semiring H]
    [HopfAlgebra R H] (x₁ x₂ a : H) : (H ⊗[R] H) ⊗[R] H →ₗ[R] H :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ R
    (fun w d ↦ HopfAlgebra.antipode R a * x₁ * middleMulAntipode R H w * x₂ * d)
    (fun _ _ _ ↦ by simp only [map_add, mul_add, add_mul])
    (fun _ _ _ ↦ by simp only [map_smul, mul_smul_comm, smul_mul_assoc])
    (fun _ _ _ ↦ by simp only [mul_add])
    (fun _ _ _ ↦ by simp only [mul_smul_comm])

private lemma mulDistribMidInner_tmul {R H : Type*} [CommSemiring R] [Semiring H]
    [HopfAlgebra R H] (x₁ x₂ a : H) (w : H ⊗[R] H) (d : H) :
    mulDistribMidInner R H x₁ x₂ a (w ⊗ₜ[R] d) =
      HopfAlgebra.antipode R a * x₁ * middleMulAntipode R H w * x₂ * d :=
  rfl

private noncomputable def mulDistribMidMap (R H : Type*) [CommSemiring R] [Semiring H]
    [HopfAlgebra R H] (x₁ x₂ : H) : H ⊗[R] ((H ⊗[R] H) ⊗[R] H) →ₗ[R] H :=
  _root_.TensorProduct.lift <|
    { toFun := mulDistribMidInner R H x₁ x₂
      map_add' := fun a₁ a₂ ↦ by
        apply _root_.TensorProduct.ext'; intro w d
        simp only [LinearMap.add_apply, mulDistribMidInner_tmul, map_add, add_mul]
      map_smul' := fun r a ↦ by
        apply _root_.TensorProduct.ext'; intro w d
        simp only [RingHom.id_apply, LinearMap.smul_apply, mulDistribMidInner_tmul, map_smul,
          smul_mul_assoc] }

private lemma mulDistribMidMap_tmul {R H : Type*} [CommSemiring R] [Semiring H]
    [HopfAlgebra R H] (x₁ x₂ a : H) (w : H ⊗[R] H) (d : H) :
    mulDistribMidMap R H x₁ x₂ (a ⊗ₜ[R] (w ⊗ₜ[R] d)) =
      HopfAlgebra.antipode R a * x₁ * middleMulAntipode R H w * x₂ * d :=
  rfl

private noncomputable def mulDistribReassoc (R H : Type*) [CommSemiring R] [AddCommMonoid H]
    [Module R H] :
    ((H ⊗[R] H) ⊗[R] (H ⊗[R] H)) →ₗ[R] H ⊗[R] ((H ⊗[R] H) ⊗[R] H) :=
  (_root_.TensorProduct.assoc R H H H).symm.toLinearMap.lTensor H ∘ₗ
    (_root_.TensorProduct.assoc R H H (H ⊗[R] H)).toLinearMap

private lemma mulDistribReassoc_tmul {R H : Type*} [CommSemiring R] [AddCommMonoid H]
    [Module R H] (a b c d : H) :
    mulDistribReassoc R H ((a ⊗ₜ[R] b) ⊗ₜ[R] (c ⊗ₜ[R] d)) =
      a ⊗ₜ[R] ((b ⊗ₜ[R] c) ⊗ₜ[R] d) :=
  rfl

section MulDistrib

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

private lemma mulDistrib_collapse (x₁ x₂ : H) :
    mulDistribMidMap R H x₁ x₂ ∘ₗ
        (Coalgebra.comul.rTensor H ∘ₗ Coalgebra.comul).lTensor H =
      (PaperLib.HopfAlgebra.rightAdjointAux R H).flip (x₁ * x₂) := by
  apply _root_.TensorProduct.ext'; intro a d
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.flip_apply,
    PaperLib.HopfAlgebra.rightAdjointAux_tmul]
  have hAux (u : H ⊗[R] H) :
      mulDistribMidMap R H x₁ x₂ (a ⊗ₜ[R] (Coalgebra.comul.rTensor H u)) =
        HopfAlgebra.antipode R a * (x₁ * x₂) *
          (_root_.TensorProduct.lid R H (Coalgebra.counit.rTensor H u)) := by
    induction u using _root_.TensorProduct.inductionOn with
    | add p q hp hq => simp only [map_add, _root_.TensorProduct.tmul_add, hp, hq, mul_add]
    | tmul b c =>
      simp only [LinearMap.rTensor_tmul, mulDistribMidMap_tmul, middleMulAntipode_comul,
        Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
        _root_.TensorProduct.lid_tmul, mul_assoc]
  rw [hAux (Coalgebra.comul (R := R) d), Coalgebra.rTensor_counit_comul,
    _root_.TensorProduct.lid_tmul, one_smul]

/-- Multiplicative distribution law for `PaperLib.HopfAlgebra.rightAdjointMap`:
`ad_y(x₁ * x₂) = ∑ ad_{y_{(1)}}(x₁) * ad_{y_{(2)}}(x₂)` along any coalgebra representation of `y`,
without assuming cocommutativity of `H`. -/
theorem rightAdjointMap_mul_distrib {y : H} {ι : Type*} (r : Coalgebra.Repr R y ι)
    (x₁ x₂ : H) :
    PaperLib.HopfAlgebra.rightAdjointMap R H y (x₁ * x₂) =
      ∑ i ∈ r.index,
        PaperLib.HopfAlgebra.rightAdjointMap R H (r.left i) x₁ *
          PaperLib.HopfAlgebra.rightAdjointMap R H (r.right i) x₂ := by
  let rhsPair : H ⊗[R] H →ₗ[R] H :=
    LinearMap.mul' R H ∘ₗ
      _root_.TensorProduct.map
        ((PaperLib.HopfAlgebra.rightAdjointMap R H).flip x₁)
        ((PaperLib.HopfAlgebra.rightAdjointMap R H).flip x₂)
  have hRHS : rhsPair (Coalgebra.comul (R := R) y) =
      ∑ i ∈ r.index, PaperLib.HopfAlgebra.rightAdjointMap R H (r.left i) x₁ *
        PaperLib.HopfAlgebra.rightAdjointMap R H (r.right i) x₂ := by
    rw [← r.eq, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [rhsPair]
  rw [← hRHS]
  have hFactor :
      rhsPair =
        mulDistribMidMap R H x₁ x₂ ∘ₗ mulDistribReassoc R H ∘ₗ
          _root_.TensorProduct.map (Coalgebra.comul (R := R)) (Coalgebra.comul (R := R)) := by
    apply _root_.TensorProduct.ext'; intro u v
    simp only [rhsPair, LinearMap.comp_apply, _root_.TensorProduct.map_tmul,
      LinearMap.flip_apply, PaperLib.HopfAlgebra.rightAdjointMap_def]
    induction Coalgebra.comul (R := R) u using _root_.TensorProduct.inductionOn with
    | add _ _ hu₁ hu₂ =>
      simp only [_root_.TensorProduct.add_tmul, map_add, LinearMap.add_apply] at hu₁ hu₂ ⊢
      rw [hu₁, hu₂]
    | tmul a b =>
      induction Coalgebra.comul (R := R) v using _root_.TensorProduct.inductionOn with
      | add _ _ hv₁ hv₂ =>
        simp only [_root_.TensorProduct.tmul_add, map_add, LinearMap.add_apply] at hv₁ hv₂ ⊢
        rw [hv₁, hv₂]
      | tmul c d =>
        simp only [LinearMap.mul'_apply, PaperLib.HopfAlgebra.rightAdjointAux_tmul,
          mulDistribReassoc_tmul, mulDistribMidMap_tmul, middleMulAntipode,
          LinearMap.comp_apply, LinearMap.lTensor_tmul, mul_assoc]
  have hCo :
      mulDistribReassoc R H ∘ₗ
          _root_.TensorProduct.map (Coalgebra.comul (R := R)) (Coalgebra.comul (R := R)) ∘ₗ
          Coalgebra.comul (R := R) =
        (Coalgebra.comul.rTensor H ∘ₗ Coalgebra.comul).lTensor H ∘ₗ
          Coalgebra.comul (R := R) := by
    have hmap : _root_.TensorProduct.map (Coalgebra.comul (R := R) (A := H))
        (Coalgebra.comul (R := R) (A := H)) =
        (Coalgebra.comul (R := R) (A := H)).lTensor (H ⊗[R] H) ∘ₗ
          (Coalgebra.comul (R := R) (A := H)).rTensor H := by
      apply _root_.TensorProduct.ext'; intro _ _; rfl
    have hnat : (_root_.TensorProduct.assoc R H H (H ⊗[R] H)).toLinearMap ∘ₗ
        (Coalgebra.comul (R := R) (A := H)).lTensor (H ⊗[R] H) =
        ((Coalgebra.comul (R := R) (A := H)).lTensor H).lTensor H ∘ₗ
          (_root_.TensorProduct.assoc R H H H).toLinearMap := by
      apply _root_.TensorProduct.ext_threefold; intro _ _ _; rfl
    have hStep1 :
        (_root_.TensorProduct.assoc R H H (H ⊗[R] H)).toLinearMap ∘ₗ
            _root_.TensorProduct.map (Coalgebra.comul (R := R)) (Coalgebra.comul (R := R)) ∘ₗ
            Coalgebra.comul (R := R) =
          ((Coalgebra.comul (R := R) (A := H)).lTensor H).lTensor H ∘ₗ
            Coalgebra.comul.lTensor H ∘ₗ Coalgebra.comul (R := R) := by
      rw [hmap, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hnat, LinearMap.comp_assoc,
        LinearMap.comp_assoc]
      congr 1
      exact Coalgebra.coassoc
    have hStep2 :
        LinearMap.lTensor H (_root_.TensorProduct.assoc R H H H).symm.toLinearMap ∘ₗ
            ((Coalgebra.comul (R := R) (A := H)).lTensor H).lTensor H ∘ₗ
            Coalgebra.comul.lTensor H ∘ₗ Coalgebra.comul (R := R) =
          (Coalgebra.comul.rTensor H ∘ₗ Coalgebra.comul).lTensor H ∘ₗ
            Coalgebra.comul (R := R) := by
      have h2 :
          LinearMap.lTensor H ((_root_.TensorProduct.assoc R H H H).symm.toLinearMap ∘ₗ
              (Coalgebra.comul (R := R) (A := H)).lTensor H ∘ₗ Coalgebra.comul (R := R)) ∘ₗ
              Coalgebra.comul (R := R) =
            LinearMap.lTensor H (_root_.TensorProduct.assoc R H H H).symm.toLinearMap ∘ₗ
              ((Coalgebra.comul (R := R) (A := H)).lTensor H).lTensor H ∘ₗ
              Coalgebra.comul.lTensor H ∘ₗ Coalgebra.comul (R := R) := by
        simp only [LinearMap.lTensor_comp, LinearMap.comp_assoc]
      rw [Coalgebra.coassoc_symm] at h2
      exact h2.symm
    change (_root_.TensorProduct.assoc R H H H).symm.toLinearMap.lTensor H ∘ₗ
        ((_root_.TensorProduct.assoc R H H (H ⊗[R] H)).toLinearMap ∘ₗ
          _root_.TensorProduct.map (Coalgebra.comul (R := R)) (Coalgebra.comul (R := R)) ∘ₗ
          Coalgebra.comul (R := R)) = _
    rw [hStep1]
    exact hStep2
  have hAll :
      rhsPair ∘ₗ Coalgebra.comul (R := R) =
        (PaperLib.HopfAlgebra.rightAdjointMap R H).flip (x₁ * x₂) := by
    rw [hFactor, LinearMap.comp_assoc, LinearMap.comp_assoc, hCo, ← LinearMap.comp_assoc,
      mulDistrib_collapse]
    rfl
  exact (LinearMap.congr_fun hAll y).symm

private lemma counit_repr_mul_eq {y : H} {ι : Type*} (r : Coalgebra.Repr R y ι) :
    ∑ i ∈ r.index, Coalgebra.counit (R := R) (r.left i) * Coalgebra.counit (R := R) (r.right i) =
      Coalgebra.counit (R := R) y := by
  have h1 := congrArg (fun t ↦ Coalgebra.counit (R := R)
    (_root_.TensorProduct.lid R H (Coalgebra.counit.rTensor H t))) r.eq
  simp only [Coalgebra.rTensor_counit_comul, map_sum, LinearMap.rTensor_tmul,
    _root_.TensorProduct.lid_tmul, one_smul, map_smul, smul_eq_mul] at h1
  exact h1

end MulDistrib

/-- Subalgebra of elements invariant under the right adjoint action of `H`:
`{x : H | ∀ y : H, rightAdjointMap R H y x = Coalgebra.counit y • x}`. -/
noncomputable def rightAdjointInvariants (R H : Type*) [CommSemiring R] [Semiring H]
    [HopfAlgebra R H] : Subalgebra R H where
  carrier :=
    {x : H | ∀ y : H, PaperLib.HopfAlgebra.rightAdjointMap R H y x =
      Coalgebra.counit (R := R) y • x}
  zero_mem' y := by rw [map_zero, smul_zero]
  add_mem' hx hy z := by rw [map_add, hx z, hy z, smul_add]
  one_mem' y := PaperLib.HopfAlgebra.rightAdjointMap_apply_one y
  mul_mem' {x₁ x₂} hx₁ hx₂ y := by
    rw [rightAdjointMap_mul_distrib (ℛ R y) x₁ x₂]
    calc
      ∑ i ∈ (ℛ R y).index,
          PaperLib.HopfAlgebra.rightAdjointMap R H ((ℛ R y).left i) x₁ *
            PaperLib.HopfAlgebra.rightAdjointMap R H ((ℛ R y).right i) x₂
        = ∑ i ∈ (ℛ R y).index,
            (Coalgebra.counit (R := R) ((ℛ R y).left i) • x₁) *
              (Coalgebra.counit (R := R) ((ℛ R y).right i) • x₂) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hx₁, hx₂]
      _ = ∑ i ∈ (ℛ R y).index,
            (Coalgebra.counit (R := R) ((ℛ R y).left i) *
              Coalgebra.counit (R := R) ((ℛ R y).right i)) • (x₁ * x₂) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = (∑ i ∈ (ℛ R y).index,
            Coalgebra.counit (R := R) ((ℛ R y).left i) *
              Coalgebra.counit (R := R) ((ℛ R y).right i)) • (x₁ * x₂) :=
          (Finset.sum_smul).symm
      _ = Coalgebra.counit (R := R) y • (x₁ * x₂) := by
          rw [counit_repr_mul_eq (ℛ R y)]
  algebraMap_mem' r y := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, PaperLib.HopfAlgebra.rightAdjointMap_apply_one,
      smul_comm]

private noncomputable def mulAdjointLeftAux (R H : Type*) [CommSemiring R] [Semiring H]
    [HopfAlgebra R H] (x : H) : H ⊗[R] H →ₗ[R] H :=
  LinearMap.mul' R H ∘ₗ ((PaperLib.HopfAlgebra.rightAdjointMap R H).flip x).lTensor H

private noncomputable def mulAdjointTripleInner (R H : Type*) [CommSemiring R] [Semiring H]
    [HopfAlgebra R H] (x : H) (w : H ⊗[R] H) : H →ₗ[R] H :=
  _root_.TensorProduct.lift (LinearMap.mk₂ R
    (fun a b ↦ a * HopfAlgebra.antipode R b * x)
    (fun _ _ _ ↦ by simp only [add_mul])
    (fun _ _ _ ↦ by simp only [smul_mul_assoc])
    (fun _ _ _ ↦ by simp only [map_add, mul_add, add_mul])
    (fun _ _ _ ↦ by simp only [map_smul, mul_smul_comm, smul_mul_assoc])) w
    |> fun u ↦ LinearMap.mulLeft R u

private noncomputable def mulAdjointTriple (R H : Type*) [CommSemiring R] [Semiring H]
    [HopfAlgebra R H] (x : H) : (H ⊗[R] H) ⊗[R] H →ₗ[R] H :=
  _root_.TensorProduct.lift <|
    { toFun := mulAdjointTripleInner R H x
      map_add' := fun w₁ w₂ ↦ by
        ext c
        simp only [mulAdjointTripleInner, map_add, LinearMap.add_apply, LinearMap.mulLeft_apply,
          add_mul]
      map_smul' := fun r w ↦ by
        ext c
        simp only [mulAdjointTripleInner, map_smul, RingHom.id_apply, LinearMap.smul_apply,
          LinearMap.mulLeft_apply, smul_mul_assoc] }

section Semiring

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

/-- Membership characterization for `rightAdjointInvariants`. -/
theorem mem_rightAdjointInvariants_iff {x : H} :
    x ∈ rightAdjointInvariants R H ↔
      ∀ y : H, PaperLib.HopfAlgebra.rightAdjointMap R H y x = Coalgebra.counit (R := R) y • x :=
  Iff.rfl

/-- Underlying set of `rightAdjointInvariants`. -/
theorem rightAdjointInvariants_carrier :
    (rightAdjointInvariants R H : Set H) =
      {x : H | ∀ y : H, PaperLib.HopfAlgebra.rightAdjointMap R H y x =
        Coalgebra.counit (R := R) y • x} := by
  ext x
  exact mem_rightAdjointInvariants_iff

private lemma mulAdjointTriple_tmul (x a b c : H) :
    mulAdjointTriple R H x ((a ⊗ₜ[R] b) ⊗ₜ[R] c) = a * HopfAlgebra.antipode R b * x * c :=
  rfl

/-- Right-adjoint invariants coincide with the center `Subalgebra.center R H` over any Hopf
algebra. -/
@[simp]
theorem rightAdjointInvariants_eq_center :
    rightAdjointInvariants R H = Subalgebra.center R H := by
  ext x
  rw [mem_rightAdjointInvariants_iff, Subalgebra.mem_center_iff]
  constructor
  · intro hx y
    have hL :
        mulAdjointLeftAux R H x (Coalgebra.comul (R := R) y) = y * x := by
      have hAux (w : H ⊗[R] H) :
          mulAdjointLeftAux R H x w =
            (_root_.TensorProduct.rid R H (Coalgebra.counit.lTensor H w)) * x := by
        induction w using _root_.TensorProduct.inductionOn with
        | add p q hp hq =>
          simp only [map_add, hp, hq, add_mul]
        | tmul a b =>
          simp only [mulAdjointLeftAux, LinearMap.comp_apply, LinearMap.lTensor_tmul,
            LinearMap.flip_apply, LinearMap.mul'_apply, hx b, _root_.TensorProduct.rid_tmul,
            mul_smul_comm, smul_mul_assoc]
      rw [hAux, Coalgebra.lTensor_counit_comul, _root_.TensorProduct.rid_tmul, one_smul]
    have hAssoc :
        mulAdjointTriple R H x ∘ₗ (_root_.TensorProduct.assoc R H H H).symm.toLinearMap ∘ₗ
            Coalgebra.comul.lTensor H =
          mulAdjointLeftAux R H x := by
      apply _root_.TensorProduct.ext'; intro a b
      simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
        mulAdjointLeftAux, LinearMap.flip_apply, PaperLib.HopfAlgebra.rightAdjointMap_def]
      induction Coalgebra.comul (R := R) b using _root_.TensorProduct.inductionOn with
      | add p q hp hq =>
        simp only [_root_.TensorProduct.tmul_add, map_add, LinearMap.add_apply] at hp hq ⊢
        rw [hp, hq]
      | tmul b₁ b₂ =>
        simp only [_root_.TensorProduct.assoc_symm_tmul, mulAdjointTriple_tmul,
          LinearMap.mul'_apply, PaperLib.HopfAlgebra.rightAdjointAux_tmul, mul_assoc]
    have hR :
        mulAdjointLeftAux R H x (Coalgebra.comul (R := R) y) = x * y := by
      have h1 := LinearMap.congr_fun hAssoc (Coalgebra.comul (R := R) y)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Coalgebra.coassoc_symm_apply] at h1
      rw [← h1]
      have hAux2 (w : H ⊗[R] H) :
          mulAdjointTriple R H x (Coalgebra.comul.rTensor H w) =
            x * (_root_.TensorProduct.lid R H (Coalgebra.counit.rTensor H w)) := by
        induction w using _root_.TensorProduct.inductionOn with
        | add p q hp hq =>
          simp only [map_add, mul_add, hp, hq]
        | tmul d c =>
          have hd : middleMulAntipode R H (Coalgebra.comul (R := R) d) =
              algebraMap R H (Coalgebra.counit (R := R) d) :=
            middleMulAntipode_comul d
          have hStep :
              mulAdjointTriple R H x (Coalgebra.comul (R := R) d ⊗ₜ[R] c) =
                middleMulAntipode R H (Coalgebra.comul (R := R) d) * x * c := by
            induction Coalgebra.comul (R := R) d using _root_.TensorProduct.inductionOn with
            | add p q hp hq =>
              simp only [_root_.TensorProduct.add_tmul, map_add, add_mul, hp, hq]
            | tmul d₁ d₂ =>
              simp only [mulAdjointTriple_tmul, middleMulAntipode, LinearMap.comp_apply,
                LinearMap.lTensor_tmul, LinearMap.mul'_apply]
          rw [LinearMap.rTensor_tmul, hStep, hd, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
            one_mul, smul_mul_assoc, LinearMap.rTensor_tmul, _root_.TensorProduct.lid_tmul,
            mul_smul_comm]
      rw [hAux2, Coalgebra.rTensor_counit_comul, _root_.TensorProduct.lid_tmul, one_smul]
    exact hL.symm.trans hR
  · intro hx y
    rw [PaperLib.HopfAlgebra.rightAdjointMap_apply_sum (ℛ R y) x]
    calc
      ∑ i ∈ (ℛ R y).index,
          HopfAlgebra.antipode R ((ℛ R y).left i) * x * (ℛ R y).right i
        = ∑ i ∈ (ℛ R y).index,
            x * (HopfAlgebra.antipode R ((ℛ R y).left i) * (ℛ R y).right i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hx (HopfAlgebra.antipode R ((ℛ R y).left i)), mul_assoc]
      _ = x * ∑ i ∈ (ℛ R y).index,
            HopfAlgebra.antipode R ((ℛ R y).left i) * (ℛ R y).right i :=
          (Finset.mul_sum _ _ _).symm
      _ = x * (Coalgebra.counit (R := R) y • (1 : H)) := by
          rw [HopfAlgebra.sum_antipode_mul_eq_smul]
      _ = Coalgebra.counit (R := R) y • x := by
          rw [mul_smul_comm, mul_one]

end Semiring

section Ring

variable {R H : Type*} [CommRing R] [Ring H] [HopfAlgebra R H]

/-- Membership criterion for the subring underlying `rightAdjointInvariants`. -/
theorem rightAdjointInvariants_toSubring_mem {x : H} :
    x ∈ (rightAdjointInvariants R H).toSubring ↔
      ∀ y : H, PaperLib.HopfAlgebra.rightAdjointMap R H y x = Coalgebra.counit (R := R) y • x :=
  Iff.trans Subalgebra.mem_toSubring mem_rightAdjointInvariants_iff

/-- A quotient class `Ideal.Quotient.mk I.toIdeal x` lies in
`rightAdjointInvariants R (H ⧸ I.toIdeal)` iff `ad_y(x) - ε(y) • x ∈ I` for all `y : H`. -/
theorem quotient_mk_mem_rightAdjointInvariants_iff (I : TauCeti.HopfIdeal R H) (x : H) :
    Ideal.Quotient.mk I.toIdeal x ∈ rightAdjointInvariants R (H ⧸ I.toIdeal) ↔
      ∀ y : H, PaperLib.HopfAlgebra.rightAdjointMap R H y x -
        Coalgebra.counit (R := R) y • x ∈ I := by
  rw [mem_rightAdjointInvariants_iff, hopfIdeal_rightAdjointMap_invariance_iff]

/-- Every element in the coinvariant subring of `quotientComoduleAlgebra I` projects into the
right-adjoint invariant subring of `H ⧸ I.toIdeal`. -/
theorem quotientCoinvariants_mem_quotient_rightAdjointInvariants
    (I : TauCeti.HopfIdeal R H) {h : H}
    (hh : let _ := quotientComoduleAlgebra I
      h ∈ (TauCeti.ComoduleAlgebra.coinvariants R (H ⧸ I.toIdeal) H).toSubring) :
    Ideal.Quotient.mk I.toIdeal h ∈ (rightAdjointInvariants R (H ⧸ I.toIdeal)).toSubring := by
  rw [Subalgebra.mem_toSubring, quotient_mk_mem_rightAdjointInvariants_iff]
  exact quotientComoduleAlgebra_coinvariants_rightAdjoint_mod_hopfIdeal I hh

end Ring

end RightAdjointInvariants

/-! ### 4. Twisted tensor product coinvariant subring inclusion -/

section TwistedTensorCoinvariants

section Semiring

variable {k H A B : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Semiring A] [Algebra k A] [TauCeti.ComoduleAlgebra k H A]
  [Semiring B] [Algebra k B] [TauCeti.ComoduleAlgebra k H B]

/-- The image of the left coinvariant subalgebra under `Algebra.TwistedTensorProduct.includeLeft`
lies in the coinvariants of the twisted tensor product. -/
theorem coinvariants_twistedTensor_includeLeft_le {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R)
    (hEq : TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ R =
      _root_.TensorProduct.map R LinearMap.id ∘ₗ
        TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := B) (N := A)) :
    let _ := twistedTensorComoduleAlgebra (k := k) (H := H) hR hEq
    Subalgebra.map (Algebra.TwistedTensorProduct.includeLeft hR)
        (TauCeti.ComoduleAlgebra.coinvariants k H A) ≤
      TauCeti.ComoduleAlgebra.coinvariants k H (Algebra.TwistedTensorProduct hR) := by
  intro _
  rintro _ ⟨a, ha, rfl⟩
  exact twistedTensor_includeLeft_mem_coinvariants (k := k) (H := H) hR hEq ha

/-- The image of the right coinvariant subalgebra under `Algebra.TwistedTensorProduct.includeRight`
lies in the coinvariants of the twisted tensor product. -/
theorem coinvariants_twistedTensor_includeRight_le {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R)
    (hEq : TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ R =
      _root_.TensorProduct.map R LinearMap.id ∘ₗ
        TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := B) (N := A)) :
    let _ := twistedTensorComoduleAlgebra (k := k) (H := H) hR hEq
    Subalgebra.map (Algebra.TwistedTensorProduct.includeRight hR)
        (TauCeti.ComoduleAlgebra.coinvariants k H B) ≤
      TauCeti.ComoduleAlgebra.coinvariants k H (Algebra.TwistedTensorProduct hR) := by
  intro _
  rintro _ ⟨b, hb, rfl⟩
  exact twistedTensor_includeRight_mem_coinvariants (k := k) (H := H) hR hEq hb

end Semiring

section Ring

variable {k H A B : Type*} [CommRing k] [Semiring H] [Bialgebra k H]
  [Ring A] [Algebra k A] [TauCeti.ComoduleAlgebra k H A]
  [Ring B] [Algebra k B] [TauCeti.ComoduleAlgebra k H B]

/-- The image of the left coinvariant subring under `Algebra.TwistedTensorProduct.includeLeft`
lies in the coinvariant subring of the twisted tensor product. -/
theorem coinvariants_toSubring_twistedTensor_includeLeft_le {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R)
    (hEq : TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ R =
      _root_.TensorProduct.map R LinearMap.id ∘ₗ
        TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := B) (N := A)) :
    let _ := twistedTensorComoduleAlgebra (k := k) (H := H) hR hEq
    Subring.map (Algebra.TwistedTensorProduct.includeLeft hR).toRingHom
        (TauCeti.ComoduleAlgebra.coinvariants k H A).toSubring ≤
      (TauCeti.ComoduleAlgebra.coinvariants k H
        (Algebra.TwistedTensorProduct hR)).toSubring := by
  intro _
  rintro _ ⟨a, ha, rfl⟩
  rw [Subalgebra.mem_toSubring]
  exact coinvariants_twistedTensor_includeLeft_le (k := k) (H := H) hR hEq
    ⟨a, Subalgebra.mem_toSubring.mp ha, rfl⟩

/-- The image of the right coinvariant subring under `Algebra.TwistedTensorProduct.includeRight`
lies in the coinvariant subring of the twisted tensor product. -/
theorem coinvariants_toSubring_twistedTensor_includeRight_le {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R)
    (hEq : TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ R =
      _root_.TensorProduct.map R LinearMap.id ∘ₗ
        TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := B) (N := A)) :
    let _ := twistedTensorComoduleAlgebra (k := k) (H := H) hR hEq
    Subring.map (Algebra.TwistedTensorProduct.includeRight hR).toRingHom
        (TauCeti.ComoduleAlgebra.coinvariants k H B).toSubring ≤
      (TauCeti.ComoduleAlgebra.coinvariants k H
        (Algebra.TwistedTensorProduct hR)).toSubring := by
  intro _
  rintro _ ⟨b, hb, rfl⟩
  rw [Subalgebra.mem_toSubring]
  exact coinvariants_twistedTensor_includeRight_le (k := k) (H := H) hR hEq
    ⟨b, Subalgebra.mem_toSubring.mp hb, rfl⟩

/-- Join inclusion: the subring generated by the images of the left and right coinvariant subrings
lies in the coinvariant subring of an equivariant twisted tensor product. -/
theorem coinvariants_twistedTensor_inclusion {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R)
    (hEq : TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ R =
      _root_.TensorProduct.map R LinearMap.id ∘ₗ
        TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := B) (N := A)) :
    let _ := twistedTensorComoduleAlgebra (k := k) (H := H) hR hEq
    Subring.map (Algebra.TwistedTensorProduct.includeLeft hR).toRingHom
        (TauCeti.ComoduleAlgebra.coinvariants k H A).toSubring ⊔
      Subring.map (Algebra.TwistedTensorProduct.includeRight hR).toRingHom
        (TauCeti.ComoduleAlgebra.coinvariants k H B).toSubring ≤
      (TauCeti.ComoduleAlgebra.coinvariants k H
        (Algebra.TwistedTensorProduct hR)).toSubring := by
  intro _
  exact sup_le
    (coinvariants_toSubring_twistedTensor_includeLeft_le (k := k) (H := H) hR hEq)
    (coinvariants_toSubring_twistedTensor_includeRight_le (k := k) (H := H) hR hEq)

/-- Pure twisted tensors of coinvariant subring elements lie in the coinvariant subring of the
twisted tensor product. -/
theorem twistedTensor_tmul_mem_coinvariants_toSubring {R : B ⊗[k] A →ₗ[k] A ⊗[k] B}
    (hR : Algebra.IsTwistingMap k A B R)
    (hEq : TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := A) (N := B) ∘ₗ R =
      _root_.TensorProduct.map R LinearMap.id ∘ₗ
        TauCeti.Comodule.tensorCoact (R := k) (C := H) (M := B) (N := A))
    {a : A} {b : B}
    (ha : a ∈ (TauCeti.ComoduleAlgebra.coinvariants k H A).toSubring)
    (hb : b ∈ (TauCeti.ComoduleAlgebra.coinvariants k H B).toSubring) :
    let _ := twistedTensorComoduleAlgebra (k := k) (H := H) hR hEq
    Algebra.TwistedTensorProduct.tmul hR a b ∈
      (TauCeti.ComoduleAlgebra.coinvariants k H
        (Algebra.TwistedTensorProduct hR)).toSubring := by
  intro _
  rw [Subalgebra.mem_toSubring] at ha hb ⊢
  exact twistedTensor_tmul_mem_coinvariants (k := k) (H := H) hR hEq ha hb

end Ring

end TwistedTensorCoinvariants

/-! ### 5. Group-algebra normal-subgroup Hopf ideals and concrete witnesses -/

section GroupAlgebraBridge

/-- A surjective group homomorphism `φ : M →* N` induces a surjective bialgebra homomorphism
`MonoidAlgebra.mapDomainBialgHom R φ`. -/
theorem mapDomainBialgHom_surjective {R M N : Type*} [CommSemiring R] [Monoid M] [Monoid N]
    {φ : M →* N} (hφ : Function.Surjective φ) :
    Function.Surjective (MonoidAlgebra.mapDomainBialgHom R φ) := by
  intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, rfl⟩ := hb
    exact ⟨u + v, map_add _ _ _⟩
  | single n r =>
    obtain ⟨m, rfl⟩ := hφ n
    exact ⟨MonoidAlgebra.single m r, MonoidAlgebra.mapDomainBialgHom_single φ m r⟩

private noncomputable def coeffEvalTensor (R G Q : Type*) [CommSemiring R]
    (g : G) (q : Q) : MonoidAlgebra R G ⊗[R] MonoidAlgebra R Q →ₗ[R] R :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ R
    (fun u v ↦ u.coeff g * v.coeff q)
    (fun u₁ u₂ v ↦ by simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, add_mul])
    (fun r u v ↦ by
      simp only [MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        mul_assoc])
    (fun u v₁ v₂ ↦ by simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, mul_add])
    (fun r u v ↦ by
      simp only [MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        mul_left_comm])

private lemma coeffEvalTensor_tmul {R G Q : Type*} [CommSemiring R]
    (g : G) (q : Q) (u : MonoidAlgebra R G) (v : MonoidAlgebra R Q) :
    coeffEvalTensor R G Q g q (u ⊗ₜ[R] v) = u.coeff g * v.coeff q :=
  rfl

private lemma monoidAlgebra_comul_single {R G : Type*} [CommSemiring R]
    (h : G) (r : R) :
    Coalgebra.comul (R := R) (MonoidAlgebra.single h r) =
      MonoidAlgebra.single h r ⊗ₜ[R] MonoidAlgebra.single h (1 : R) := by
  have hc : Coalgebra.comul (R := R) r = r ⊗ₜ[R] (1 : R) := by
    have h1 := Bialgebra.comul_algebraMap (R := R) (A := R) r
    simpa [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
      _root_.TensorProduct.smul_tmul'] using h1
  rw [MonoidAlgebra.comul_single, hc, _root_.TensorProduct.map_tmul,
    MonoidAlgebra.lsingle_apply, MonoidAlgebra.lsingle_apply]

/-- For a normal subgroup `N` of `G` and the surjective quotient bialgebra homomorphism
`f : R[G] →ₐc[R] R[G ⧸ N]` with Hopf-ideal kernel `I`, an element `x ∈ R[G]` lies in the
coinvariant subring of `quotientComoduleAlgebra I` if and only if its support is contained in
`N`. -/
theorem groupAlgebra_normalSubgroup_mem_quotientCoinvariants_iff
    {R G : Type*} [CommRing R] [Group G] (N : Subgroup G) [N.Normal]
    (x : MonoidAlgebra R G) :
    let f := MonoidAlgebra.mapDomainBialgHom R (QuotientGroup.mk' N)
    let hf : Function.Surjective f :=
      mapDomainBialgHom_surjective (QuotientGroup.mk'_surjective N)
    let I := TauCeti.HopfIdeal.kerOfSurjective f hf
    let _ := quotientComoduleAlgebra (R := R) I
    x ∈ (TauCeti.ComoduleAlgebra.coinvariants R (MonoidAlgebra R G ⧸ I.toIdeal)
        (MonoidAlgebra R G)).toSubring ↔
      ∀ g ∈ x.coeff.support, g ∈ N := by
  intro f hf I _
  rw [Subalgebra.mem_toSubring]
  change x ∈ @TauCeti.ComoduleAlgebra.coinvariants R (MonoidAlgebra R G ⧸ I.toIdeal)
      (MonoidAlgebra R G) _ _ _ _ _
      (pushforwardComoduleAlgebra (Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal)) ↔ _
  rw [mem_coinvariants_pushforward_iff,
    TauCeti.Comodule.instSelf_coact, Bialgebra.Quotient.mkBialgHom_toAlgHom]
  let e : (MonoidAlgebra R G ⧸ I.toIdeal) ≃ₐc[R] MonoidAlgebra R (G ⧸ N) :=
    TauCeti.HopfIdeal.kerLiftBialgEquiv f hf
  have hcomp :
      (Algebra.TensorProduct.map (AlgHom.id R (MonoidAlgebra R G)) e.toAlgEquiv.toAlgHom).comp
          (Algebra.TensorProduct.map (AlgHom.id R (MonoidAlgebra R G))
            (Ideal.Quotient.mkₐ R I.toIdeal)) =
        Algebra.TensorProduct.map (AlgHom.id R (MonoidAlgebra R G)) f.toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Ideal.Quotient.mkₐ_eq_mk]
    congr 1
    change e (Ideal.Quotient.mk I.toIdeal b) = f b
    rw [TauCeti.HopfIdeal.kerLiftBialgEquiv_apply, TauCeti.HopfIdeal.kerLiftBialgHom_mk]
  have hinj : Function.Injective
      (Algebra.TensorProduct.map (AlgHom.id R (MonoidAlgebra R G)) e.toAlgEquiv.toAlgHom) :=
    fun _ _ huv ↦ (Algebra.TensorProduct.congr (AlgEquiv.refl (R := R)
      (A₁ := MonoidAlgebra R G)) e.toAlgEquiv).injective huv
  have hEquiv :
      Algebra.TensorProduct.map (AlgHom.id R (MonoidAlgebra R G))
            (Ideal.Quotient.mkₐ R I.toIdeal) (Coalgebra.comul (R := R) x) =
          x ⊗ₜ[R] (1 : MonoidAlgebra R G ⧸ I.toIdeal) ↔
        Algebra.TensorProduct.map (AlgHom.id R (MonoidAlgebra R G)) f.toAlgHom
            (Coalgebra.comul (R := R) x) =
          x ⊗ₜ[R] (1 : MonoidAlgebra R (G ⧸ N)) := by
    rw [← hinj.eq_iff, ← AlgHom.comp_apply, hcomp, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, map_one]
  rw [hEquiv]
  constructor
  · intro hco g hg
    classical
    have hEvalLHS (y : MonoidAlgebra R G) :
        coeffEvalTensor R G (G ⧸ N) g 1
            (Algebra.TensorProduct.map (AlgHom.id R (MonoidAlgebra R G)) f.toAlgHom
              (Coalgebra.comul (R := R) y)) =
          if g ∈ N then y.coeff g else 0 := by
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply] at ha hb ⊢
        rw [ha, hb]; split_ifs <;> ring
      | single h r =>
        rw [monoidAlgebra_comul_single, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        have hf1 : f (MonoidAlgebra.single h (1 : R)) =
            MonoidAlgebra.single (QuotientGroup.mk' N h) (1 : R) :=
          MonoidAlgebra.mapDomainBialgHom_single (QuotientGroup.mk' N) h 1
        change coeffEvalTensor R G (G ⧸ N) g 1
          (MonoidAlgebra.single h r ⊗ₜ[R] f (MonoidAlgebra.single h 1)) = _
        rw [hf1, coeffEvalTensor_tmul, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
          Finsupp.single_apply, Finsupp.single_apply]
        by_cases hh : h = g
        · subst hh
          simp only [↓reduceIte, QuotientGroup.mk'_apply]
          have hq : ((h : G ⧸ N) = 1) ↔ h ∈ N := QuotientGroup.eq_one_iff h
          by_cases hN : h ∈ N
          · simp [hq.mpr hN, hN]
          · simp [mt hq.mp hN, hN]
        · simp only [ite_eq_right_iff.mpr (fun heq ↦ (hh heq).elim), zero_mul]
          split_ifs <;> rfl
    have hEvalRHS :
        coeffEvalTensor R G (G ⧸ N) g 1 (x ⊗ₜ[R] (1 : MonoidAlgebra R (G ⧸ N))) =
          x.coeff g := by
      rw [coeffEvalTensor_tmul, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, mul_one]
    have heq := congrArg (coeffEvalTensor R G (G ⧸ N) g 1) hco
    rw [hEvalLHS x, hEvalRHS] at heq
    by_contra hgn
    rw [ite_eq_right_iff.mpr (fun h ↦ (hgn h).elim)] at heq
    exact (Finsupp.mem_support_iff.mp hg) heq.symm
  · intro hsupp
    have hxsum : x = ∑ g ∈ x.coeff.support, MonoidAlgebra.single g (x.coeff g) := by
      rw [← MonoidAlgebra.coeff_inj, MonoidAlgebra.coeff_sum]
      simp_rw [MonoidAlgebra.coeff_single]
      exact (Finsupp.sum_single x.coeff).symm
    have hterm (g : G) (hg : g ∈ x.coeff.support) :
        Algebra.TensorProduct.map (AlgHom.id R (MonoidAlgebra R G)) f.toAlgHom
            (Coalgebra.comul (R := R) (MonoidAlgebra.single g (x.coeff g))) =
          MonoidAlgebra.single g (x.coeff g) ⊗ₜ[R] (1 : MonoidAlgebra R (G ⧸ N)) := by
      rw [monoidAlgebra_comul_single, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      have hmk : f (MonoidAlgebra.single g (1 : R)) = (1 : MonoidAlgebra R (G ⧸ N)) := by
        change MonoidAlgebra.mapDomainBialgHom R (QuotientGroup.mk' N)
          (MonoidAlgebra.single g (1 : R)) = 1
        rw [MonoidAlgebra.mapDomainBialgHom_single, QuotientGroup.mk'_apply,
          (QuotientGroup.eq_one_iff g).mpr (hsupp g hg), ← MonoidAlgebra.one_def]
      exact congrArg (MonoidAlgebra.single g (x.coeff g) ⊗ₜ[R] ·) hmk
    calc
      Algebra.TensorProduct.map (AlgHom.id R (MonoidAlgebra R G)) f.toAlgHom
          (Coalgebra.comul (R := R) x)
        = ∑ g ∈ x.coeff.support,
            Algebra.TensorProduct.map (AlgHom.id R (MonoidAlgebra R G)) f.toAlgHom
              (Coalgebra.comul (R := R) (MonoidAlgebra.single g (x.coeff g))) := by
            conv_lhs => rw [hxsum, map_sum, map_sum]
      _ = ∑ g ∈ x.coeff.support,
            MonoidAlgebra.single g (x.coeff g) ⊗ₜ[R] (1 : MonoidAlgebra R (G ⧸ N)) :=
          Finset.sum_congr rfl hterm
      _ = x ⊗ₜ[R] (1 : MonoidAlgebra R (G ⧸ N)) := by
          rw [← _root_.TensorProduct.sum_tmul, ← hxsum]

/-- For a normal subgroup `N` of `G`, the quotient coinvariant subring of `R[G]` is stable
under the right adjoint action of `R[G]`. -/
theorem groupAlgebra_normalSubgroup_quotientCoinvariants_rightAdjoint_stable
    {R G : Type*} [CommRing R] [Group G] (N : Subgroup G) [N.Normal]
    (y x : MonoidAlgebra R G)
    (hx : let f := MonoidAlgebra.mapDomainBialgHom R (QuotientGroup.mk' N)
      let hf : Function.Surjective f :=
        mapDomainBialgHom_surjective (QuotientGroup.mk'_surjective N)
      let I := TauCeti.HopfIdeal.kerOfSurjective f hf
      let _ := quotientComoduleAlgebra (R := R) I
      x ∈ (TauCeti.ComoduleAlgebra.coinvariants R (MonoidAlgebra R G ⧸ I.toIdeal)
        (MonoidAlgebra R G)).toSubring) :
    let f := MonoidAlgebra.mapDomainBialgHom R (QuotientGroup.mk' N)
    let hf : Function.Surjective f :=
      mapDomainBialgHom_surjective (QuotientGroup.mk'_surjective N)
    let I := TauCeti.HopfIdeal.kerOfSurjective f hf
    let _ := quotientComoduleAlgebra (R := R) I
    PaperLib.HopfAlgebra.rightAdjointMap R (MonoidAlgebra R G) y x ∈
      (TauCeti.ComoduleAlgebra.coinvariants R (MonoidAlgebra R G ⧸ I.toIdeal)
        (MonoidAlgebra R G)).toSubring := by
  intro f hf I _
  have hxsupp : ∀ g ∈ x.coeff.support, g ∈ N :=
    (groupAlgebra_normalSubgroup_mem_quotientCoinvariants_iff N x).mp hx
  have hxsum :
      x = ∑ n ∈ x.coeff.support, x.coeff n • MonoidAlgebra.single n (1 : R) := by
    rw [← MonoidAlgebra.coeff_inj, MonoidAlgebra.coeff_sum]
    have hcoeff (n : G) : (x.coeff n • MonoidAlgebra.single n (1 : R)).coeff =
        Finsupp.single n (x.coeff n) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.coeff_single]
    simp_rw [hcoeff]
    exact (Finsupp.sum_single x.coeff).symm
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add y₁ y₂ hy₁ hy₂ => rw [map_add, LinearMap.add_apply]; exact add_mem hy₁ hy₂
  | single g r =>
    have hsingle : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : R) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsingle, map_smul, LinearMap.smul_apply, Subalgebra.mem_toSubring]
    refine Subalgebra.smul_mem _ ?_ r
    rw [← Subalgebra.mem_toSubring, hxsum, map_sum]
    refine sum_mem fun n hn ↦ ?_
    rw [map_smul, Subalgebra.mem_toSubring]
    refine Subalgebra.smul_mem _ ?_ (x.coeff n)
    rw [PaperLib.HopfAlgebra.rightAdjointMap_groupLike (MonoidAlgebra.isGroupLikeElem_single_one g),
      MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one (A := R),
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, mul_one,
      ← Subalgebra.mem_toSubring]
    refine (groupAlgebra_normalSubgroup_mem_quotientCoinvariants_iff N _).mpr fun k hk ↦ ?_
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hk)]
    simpa only [inv_inv] using ‹N.Normal›.conj_mem n (hxsupp n hn) g⁻¹

private lemma permFinThree_threeCycle_sum_mem_center :
    let c3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    MonoidAlgebra.single c3 (1 : ℚ) + MonoidAlgebra.single c3⁻¹ (1 : ℚ) ∈
      Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) := by
  intro c3
  rw [Subalgebra.mem_center_iff]
  intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y₁ y₂ hy₁ hy₂ => rw [add_mul, hy₁, hy₂, mul_add]
  | single σ r =>
    have hsingle : MonoidAlgebra.single σ r = r • MonoidAlgebra.single σ (1 : ℚ) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsingle, smul_mul_assoc, mul_smul_comm]
    congr 1
    simp only [mul_add, add_mul, MonoidAlgebra.single_mul_single, one_mul]
    have hpair : (σ * c3 = c3 * σ ∧ σ * c3⁻¹ = c3⁻¹ * σ) ∨
        (σ * c3 = c3⁻¹ * σ ∧ σ * c3⁻¹ = c3 * σ) := by
      fin_cases σ <;> first | (left; exact ⟨by decide, by decide⟩) |
        (right; exact ⟨by decide, by decide⟩)
    rcases hpair with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
    · rw [hc1, hc2]
    · rw [hc1, hc2, add_comm]

-- Positive non-abelian witness on `ℚ[S₃]` (`S₃ = Equiv.Perm (Fin 3)`) with the alternating
-- normal subgroup `A₃`: nontrivial proper kernel Hopf ideal `I_N`, support separation in the
-- quotient coinvariants, nontrivial `rightAdjointMap` action preserving coinvariants, and a
-- non-scalar central coinvariant `[c3] + [c3⁻¹]`.
example :
    ∃ (N : Subgroup (Equiv.Perm (Fin 3))) (_ : N.Normal),
      let G := Equiv.Perm (Fin 3)
      let H := MonoidAlgebra ℚ G
      let f := MonoidAlgebra.mapDomainBialgHom ℚ (QuotientGroup.mk' N)
      let hf : Function.Surjective f :=
        mapDomainBialgHom_surjective (QuotientGroup.mk'_surjective N)
      let IN := TauCeti.HopfIdeal.kerOfSurjective f hf
      let c3 : G := Equiv.swap 0 1 * Equiv.swap 1 2
      let s01 : G := Equiv.swap 0 1
      let _ := quotientComoduleAlgebra (R := ℚ) IN
      (∀ g : G, g ∈ N ↔ g = 1 ∨ g = c3 ∨ g = c3⁻¹) ∧
        IN ≠ ⊥ ∧ IN.toIdeal ≠ ⊤ ∧
        MonoidAlgebra.single c3 (1 : ℚ) ∈
          (TauCeti.ComoduleAlgebra.coinvariants ℚ (H ⧸ IN.toIdeal) H).toSubring ∧
        MonoidAlgebra.single s01 (1 : ℚ) ∉
          (TauCeti.ComoduleAlgebra.coinvariants ℚ (H ⧸ IN.toIdeal) H).toSubring ∧
        PaperLib.HopfAlgebra.rightAdjointMap ℚ H (MonoidAlgebra.single s01 (1 : ℚ))
            (MonoidAlgebra.single c3 (1 : ℚ)) ∈
          (TauCeti.ComoduleAlgebra.coinvariants ℚ (H ⧸ IN.toIdeal) H).toSubring ∧
        PaperLib.HopfAlgebra.rightAdjointMap ℚ H (MonoidAlgebra.single s01 (1 : ℚ))
            (MonoidAlgebra.single c3 (1 : ℚ)) ≠
          MonoidAlgebra.single c3 (1 : ℚ) ∧
        MonoidAlgebra.single c3 (1 : ℚ) + MonoidAlgebra.single c3⁻¹ (1 : ℚ) ∈
          (TauCeti.ComoduleAlgebra.coinvariants ℚ (H ⧸ IN.toIdeal) H).toSubring ⊓
            (rightAdjointInvariants ℚ H).toSubring ∧
        MonoidAlgebra.single c3 (1 : ℚ) + MonoidAlgebra.single c3⁻¹ (1 : ℚ) ∉
          (⊥ : Subalgebra ℚ H).toSubring := by
  let G := Equiv.Perm (Fin 3)
  let N : Subgroup G := alternatingGroup (Fin 3)
  let H := MonoidAlgebra ℚ G
  let c3 : G := Equiv.swap 0 1 * Equiv.swap 1 2
  let s01 : G := Equiv.swap 0 1
  have hNmem : ∀ g : G, g ∈ N ↔ g = 1 ∨ g = c3 ∨ g = c3⁻¹ := by
    intro g; rw [Equiv.Perm.mem_alternatingGroup]; fin_cases g <;> decide
  have hc3N : c3 ∈ N := (hNmem c3).mpr (Or.inr (Or.inl rfl))
  have hc3invN : c3⁻¹ ∈ N := (hNmem c3⁻¹).mpr (Or.inr (Or.inr rfl))
  have hs01N : s01 ∉ N := fun hs ↦ by
    rcases (hNmem s01).mp hs with h | h | h <;> revert h <;> decide
  let f := MonoidAlgebra.mapDomainBialgHom ℚ (QuotientGroup.mk' N)
  have hf : Function.Surjective f := mapDomainBialgHom_surjective (QuotientGroup.mk'_surjective N)
  let IN := TauCeti.HopfIdeal.kerOfSurjective f hf
  let _ := quotientComoduleAlgebra (R := ℚ) IN
  have hIN_ne_bot : IN ≠ ⊥ := by
    intro hbot
    have hk : MonoidAlgebra.single c3 (1 : ℚ) - 1 ∈ IN := by
      rw [TauCeti.HopfIdeal.mem_kerOfSurjective, map_sub, map_one,
        MonoidAlgebra.mapDomainBialgHom_single, QuotientGroup.mk'_apply,
        (QuotientGroup.eq_one_iff c3).mpr hc3N, ← MonoidAlgebra.one_def, sub_self]
    rw [hbot, TauCeti.HopfIdeal.mem_bot, sub_eq_zero, MonoidAlgebra.one_def] at hk
    exact (by decide : c3 ≠ (1 : G)) (MonoidAlgebra.single_left_injective one_ne_zero hk)
  have hIN_ne_top : IN.toIdeal ≠ ⊤ := by
    intro htop
    have h1 : (1 : H) ∈ IN := by
      rw [← TauCeti.HopfIdeal.mem_toIdeal, htop]; exact Submodule.mem_top
    rw [TauCeti.HopfIdeal.mem_kerOfSurjective, map_one] at h1
    have h0 := congrArg (fun p : MonoidAlgebra ℚ (G ⧸ N) ↦ p.coeff 1) h1
    simp only [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
    exact one_ne_zero h0
  have hc3Mem : MonoidAlgebra.single c3 (1 : ℚ) ∈
      (TauCeti.ComoduleAlgebra.coinvariants ℚ (H ⧸ IN.toIdeal) H).toSubring := by
    refine (groupAlgebra_normalSubgroup_mem_quotientCoinvariants_iff N _).mpr fun g hg ↦ ?_
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hg)]; exact hc3N
  have hs01NotMem : MonoidAlgebra.single s01 (1 : ℚ) ∉
      (TauCeti.ComoduleAlgebra.coinvariants ℚ (H ⧸ IN.toIdeal) H).toSubring := by
    intro hmem
    refine hs01N ((groupAlgebra_normalSubgroup_mem_quotientCoinvariants_iff N _).mp hmem s01
      (Finsupp.mem_support_iff.mpr ?_))
    rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_same]; exact one_ne_zero
  have hadMem := groupAlgebra_normalSubgroup_quotientCoinvariants_rightAdjoint_stable N
    (MonoidAlgebra.single s01 (1 : ℚ)) (MonoidAlgebra.single c3 (1 : ℚ)) hc3Mem
  have hadNe :
      PaperLib.HopfAlgebra.rightAdjointMap ℚ H (MonoidAlgebra.single s01 (1 : ℚ))
          (MonoidAlgebra.single c3 (1 : ℚ)) ≠
        MonoidAlgebra.single c3 (1 : ℚ) := by
    rw [PaperLib.HopfAlgebra.rightAdjointMap_groupLike
        (MonoidAlgebra.isGroupLikeElem_single_one s01),
      MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one (A := ℚ),
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, mul_one]
    intro heq
    have h0 := congrArg (fun σ ↦ σ 0) (MonoidAlgebra.single_left_injective (R := ℚ)
      one_ne_zero heq)
    revert h0; decide
  have hc3invMem : MonoidAlgebra.single c3⁻¹ (1 : ℚ) ∈
      (TauCeti.ComoduleAlgebra.coinvariants ℚ (H ⧸ IN.toIdeal) H).toSubring := by
    refine (groupAlgebra_normalSubgroup_mem_quotientCoinvariants_iff N _).mpr fun g hg ↦ ?_
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hg)]; exact hc3invN
  have hsumMem :
      MonoidAlgebra.single c3 (1 : ℚ) + MonoidAlgebra.single c3⁻¹ (1 : ℚ) ∈
        (TauCeti.ComoduleAlgebra.coinvariants ℚ (H ⧸ IN.toIdeal) H).toSubring ⊓
          (rightAdjointInvariants ℚ H).toSubring := by
    refine ⟨add_mem hc3Mem hc3invMem, Subalgebra.mem_toSubring.mpr ?_⟩
    rw [rightAdjointInvariants_eq_center]
    exact permFinThree_threeCycle_sum_mem_center
  have hsumNonScalar :
      MonoidAlgebra.single c3 (1 : ℚ) + MonoidAlgebra.single c3⁻¹ (1 : ℚ) ∉
        (⊥ : Subalgebra ℚ H).toSubring := by
    intro hz
    rcases Algebra.mem_bot.mp (Subalgebra.mem_toSubring.mp hz) with ⟨q, hq⟩
    have hcoeff := congrArg (fun p : H ↦ p.coeff c3) hq
    have h1ne : (1 : G) ≠ c3 := by decide
    have hinvne : c3⁻¹ ≠ c3 := by decide
    simp only [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single,
      smul_eq_mul, mul_one, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single,
      Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
      ite_eq_right_iff.mpr (fun h ↦ (h1ne h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hinvne h).elim), add_zero] at hcoeff
    exact one_ne_zero hcoeff.symm
  exact ⟨N, inferInstance, hNmem, hIN_ne_bot, hIN_ne_top, hc3Mem, hs01NotMem, hadMem, hadNe,
    hsumMem, hsumNonScalar⟩

/-- **Negative sharpness witness**: normality of `N` is essential for `rightAdjointMap`-stability.
In `ℚ[S₃]`, the non-normal subgroup `H₀ = Subgroup.zpowers (Equiv.swap 0 1)` has `[swap 0 1]` in
its group subring `ℚ[H₀]`, yet `rightAdjointMap ℚ ℚ[S₃] [swap 1 2] [swap 0 1] ∉ ℚ[H₀]`. -/
theorem permFinThree_nonNormalSubgroup_not_rightAdjoint_stable :
    let G := Equiv.Perm (Fin 3)
    let H := MonoidAlgebra ℚ G
    let s01 : G := Equiv.swap 0 1
    let s12 : G := Equiv.swap 1 2
    let H0 : Subgroup G := Subgroup.zpowers s01
    let groupSubring : Subring H :=
      (MonoidAlgebra.mapDomainBialgHom ℚ H0.subtype).toAlgHom.range.toSubring
    ¬ H0.Normal ∧
      MonoidAlgebra.single s01 (1 : ℚ) ∈ groupSubring ∧
      PaperLib.HopfAlgebra.rightAdjointMap ℚ H (MonoidAlgebra.single s12 (1 : ℚ))
          (MonoidAlgebra.single s01 (1 : ℚ)) ∉ groupSubring := by
  intro G H s01 s12 H0 groupSubring
  have hmemH0 : ∀ g : G, g ∈ H0 ↔ g = 1 ∨ g = s01 := by
    intro g
    refine ⟨fun hg ↦ ?_, ?_⟩
    · rcases Subgroup.mem_zpowers_iff.mp hg with ⟨k, rfl⟩
      have hs2 : s01 ^ (2 : ℤ) = 1 := by decide
      rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
      · left; rw [zpow_mul, hs2, one_zpow]
      · right; rw [zpow_add, zpow_mul, hs2, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact H0.one_mem
      · exact Subgroup.mem_zpowers s01
  have hnotNormal : ¬ H0.Normal := fun hnorm ↦ by
    rcases (hmemH0 _).mp (hnorm.conj_mem s01 (Subgroup.mem_zpowers s01) s12) with h | h <;>
      · have h0 := congrArg (fun σ ↦ σ 0) h; revert h0; decide
  have hin : MonoidAlgebra.single s01 (1 : ℚ) ∈ groupSubring := by
    rw [Subalgebra.mem_toSubring, AlgHom.mem_range]
    refine ⟨MonoidAlgebra.single ⟨s01, Subgroup.mem_zpowers s01⟩ (1 : ℚ), ?_⟩
    change MonoidAlgebra.mapDomainBialgHom ℚ H0.subtype
      (MonoidAlgebra.single ⟨s01, Subgroup.mem_zpowers s01⟩ (1 : ℚ)) = _
    rw [MonoidAlgebra.mapDomainBialgHom_single]; rfl
  have hout :
      PaperLib.HopfAlgebra.rightAdjointMap ℚ H (MonoidAlgebra.single s12 (1 : ℚ))
          (MonoidAlgebra.single s01 (1 : ℚ)) ∉ groupSubring := by
    intro hmem
    rw [PaperLib.HopfAlgebra.rightAdjointMap_groupLike
        (MonoidAlgebra.isGroupLikeElem_single_one s12),
      MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one (A := ℚ),
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, mul_one,
      Subalgebra.mem_toSubring, AlgHom.mem_range] at hmem
    obtain ⟨y, hy⟩ := hmem
    let target : G := s12⁻¹ * s01 * s12
    have hnot : target ∉ H0 := fun ht ↦ by
      rcases (hmemH0 target).mp ht with h | h <;>
        · have h0 := congrArg (fun σ ↦ σ 0) h; revert h0; decide
    have hzero : ∀ z : MonoidAlgebra ℚ H0,
        (MonoidAlgebra.mapDomainBialgHom ℚ H0.subtype z).coeff target = 0 := by
      intro z
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, ha, hb,
          add_zero]
      | single h r =>
        change (MonoidAlgebra.mapDomainBialgHom ℚ H0.subtype (MonoidAlgebra.single h r)).coeff
          target = 0
        rw [MonoidAlgebra.mapDomainBialgHom_single, MonoidAlgebra.coeff_single,
          Finsupp.single_apply]
        have hne : H0.subtype h ≠ target := fun heq ↦ hnot (heq ▸ h.2)
        rw [ite_eq_right_iff.mpr (fun heq ↦ (hne heq).elim)]
    have heval := congrArg (fun p : H ↦ p.coeff target) hy
    change (MonoidAlgebra.mapDomainBialgHom ℚ H0.subtype y).coeff target =
      (MonoidAlgebra.single target (1 : ℚ)).coeff target at heval
    rw [hzero y, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at heval
    exact one_ne_zero heval.symm
  exact ⟨hnotNormal, hin, hout⟩

end GroupAlgebraBridge

end PaperLib.Algebra.HopfIdealComodTwistInterop
