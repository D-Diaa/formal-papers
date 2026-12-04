module

public import PaperLib.Algebra.OreExtension.Division
public import PaperLib.Algebra.OreExtension.SkewPolynomial.Noetherian
public import PaperLib.RingTheory.OreLocalization.EnvelopingDivisionSubalgebra
public import PaperLib.RingTheory.OreLocalization.LeftOreDomain
public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Domain
public import TauCeti.Algebra.OreExtension.Triangular

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Derivation.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Homogeneous

/-!
# Tensor Products of Ore Extensions and Enveloping Algebras, Goldie Extensions, and Ideals

This module develops four reusable tools for iterated Ore extensions, Goldie quotient rings, and
universal enveloping algebras under standard Lean axioms:

1. **Tensor products with Ore extensions (`OreExtension.tensorAlgEquiv`,
   `PaperLib.OreExtension.IsIteratedSurjOreExtension.isNoetherianRing_tensorProduct`)**:
   identifies `(OreExtension σ δ) ⊗[k] E` with `OreExtension (OreExtension.tensorTwist σ E)
   (OreExtension.tensorSigmaDerivation δ E)`, proving left Noetherianity of `B ⊗[k] E` and
   `GoldieQuotient B ⊗[k] (GoldieQuotient B)ᵐᵒᵖ` for surjective iterated Ore extensions `B`.
2. **Enveloping algebras of finite-dimensional Lie algebras tensored with Noetherian algebras
   (`UniversalEnvelopingAlgebra.isNoetherianRing_tensorProduct`,
   `UniversalEnvelopingAlgebra.isNoetherianRing_enveloping_goldieQuotient`)**:
   proves left Noetherianity of `U(L) ⊗[k] E` for any finite-dimensional Lie algebra `L` over a
   field `k` and any left Noetherian `k`-algebra `E`, and deduces Noetherianity of
   `Q(U(L)) ⊗[k] Q(U(L))ᵐᵒᵖ`.
3. **Extending automorphisms and skew derivations to Goldie quotient rings
   (`GoldieQuotient.algEquivOfAlgEquiv`, `GoldieQuotient.sigmaDerivationOfSigmaDerivation`,
   `GoldieQuotient.oreExtensionAlgEquiv`)**:
   lifts a `k`-algebra automorphism `eτ` and a `eσ`-derivation `δ` of a left Ore domain `R` to
   `GoldieQuotient R`, and identifies `Q(R[X; σ, δ])` with `Q(R)[X; σ_Q, δ_Q]`.
4. **Codimension-one Lie ideals
   (`UniversalEnvelopingAlgebra.exists_oreExtension_equiv_of_codimOne`)**:
   identifies `U(L)` with a differential Ore extension `U(H)[X; δ]` whenever `H` is a Lie ideal of
   codimension `1` in `L`.
-/

public section

noncomputable section

open scoped DirectSum TensorProduct nonZeroDivisors

universe u v w

/-! ### 1. Tensor products of Ore extensions and surjective iterated towers -/

namespace OreExtension

section TensorProductEquiv

variable {k R : Type*} [CommRing k] [Ring R] [Algebra k R]

/-- Extension of an algebra endomorphism `σ : R →ₐ[k] R` to `R ⊗[k] E` via `σ ⊗ id_E`. -/
@[expose] def tensorTwist (σ : R →ₐ[k] R) (E : Type*) [Ring E] [Algebra k E] :
    (R ⊗[k] E) →ₐ[k] (R ⊗[k] E) :=
  Algebra.TensorProduct.map σ (AlgHom.id k E)

@[simp, grind =]
theorem tensorTwist_tmul (σ : R →ₐ[k] R) (E : Type*) [Ring E] [Algebra k E] (r : R) (e : E) :
    tensorTwist σ E (r ⊗ₜ[k] e) = σ r ⊗ₜ[k] e := rfl

theorem tensorTwist_surjective {σ : R →ₐ[k] R} (hσ : Function.Surjective σ) (E : Type*)
    [Ring E] [Algebra k E] : Function.Surjective (tensorTwist σ E) := fun z ↦ by
  induction z using TensorProduct.inductionOn with
  | tmul r e => obtain ⟨r₀, rfl⟩ := hσ r; exact ⟨r₀ ⊗ₜ[k] e, rfl⟩
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx; obtain ⟨y', rfl⟩ := hy; exact ⟨x' + y', map_add _ _ _⟩

/-- Extension of a `σ`-derivation `δ` on `R` to a `(tensorTwist σ E)`-derivation on `R ⊗[k] E`
via `δ ⊗ id_E`. -/
@[expose] def tensorSigmaDerivation {σ : R →ₐ[k] R} (δ : TauCeti.SigmaDerivation σ) (E : Type*)
    [Ring E] [Algebra k E] : TauCeti.SigmaDerivation (tensorTwist σ E) where
  toLinearMap := LinearMap.rTensor E δ.toLinearMap
  map_one' := by
    change LinearMap.rTensor E δ.toLinearMap ((1 : R) ⊗ₜ[k] (1 : E)) = 0
    simp
  leibniz' x y := by
    induction x using TensorProduct.inductionOn generalizing y with
    | tmul a e₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul b e₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        simp only [LinearMap.rTensor_tmul, TauCeti.SigmaDerivation.coe_toLinearMap, δ.leibniz,
          TensorProduct.add_tmul, tensorTwist_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      | add y₁ y₂ hy₁ hy₂ =>
        rw [mul_add, map_add, hy₁, hy₂, map_add, mul_add, mul_add]
        abel
    | add x₁ x₂ hx₁ hx₂ =>
      rw [add_mul, map_add, hx₁, hx₂, map_add, map_add, add_mul, add_mul]
      abel

@[simp, grind =]
theorem tensorSigmaDerivation_tmul {σ : R →ₐ[k] R} (δ : TauCeti.SigmaDerivation σ) (E : Type*)
    [Ring E] [Algebra k E] (r : R) (e : E) :
    tensorSigmaDerivation δ E (r ⊗ₜ[k] e) = δ r ⊗ₜ[k] e := rfl

private def tensorFwd (σ : R →ₐ[k] R) (δ : TauCeti.SigmaDerivation σ) (E : Type*)
    [Ring E] [Algebra k E] :
    (TauCeti.OreExtension σ δ ⊗[k] E) →ₐ[k]
      TauCeti.OreExtension (tensorTwist σ E) (tensorSigmaDerivation δ E) :=
  let cR : R →ₐ[k] TauCeti.OreExtension (tensorTwist σ E) (tensorSigmaDerivation δ E) :=
    TauCeti.OreExtension.CAlgHom.comp (Algebra.TensorProduct.includeLeft (R := k) (A := R) (B := E))
  let fO : TauCeti.OreExtension σ δ →ₐ[k]
      TauCeti.OreExtension (tensorTwist σ E) (tensorSigmaDerivation δ E) :=
    TauCeti.OreExtension.liftAlgHom cR
      (TauCeti.OreExtension.X :
        TauCeti.OreExtension (tensorTwist σ E) (tensorSigmaDerivation δ E)) fun r ↦ by
      simp only [cR, AlgHom.coe_comp, Function.comp_apply, TauCeti.OreExtension.CAlgHom_eq_C,
        Algebra.TensorProduct.includeLeft_apply, TauCeti.OreExtension.X_mul_C, tensorTwist_tmul,
        tensorSigmaDerivation_tmul]
  let fE : E →ₐ[k]
      TauCeti.OreExtension (tensorTwist σ E) (tensorSigmaDerivation δ E) :=
    TauCeti.OreExtension.CAlgHom.comp
      (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := E))
  Algebra.TensorProduct.lift fO fE fun p e ↦ by
    induction p using TauCeti.OreExtension.induction_on_mul with
    | C r =>
      rw [Commute, SemiconjBy]
      simp only [fO, fE, TauCeti.OreExtension.liftAlgHom_C, AlgHom.coe_comp, Function.comp_apply,
        TauCeti.OreExtension.CAlgHom_eq_C, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, cR, ← TauCeti.OreExtension.C_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    | X =>
      rw [Commute, SemiconjBy]
      simp only [fO, fE, TauCeti.OreExtension.liftAlgHom_X, AlgHom.coe_comp, Function.comp_apply,
        TauCeti.OreExtension.CAlgHom_eq_C, Algebra.TensorProduct.includeRight_apply]
      rw [TauCeti.OreExtension.X_mul_C, tensorTwist_tmul, tensorSigmaDerivation_tmul, map_one,
        δ.map_one, TensorProduct.zero_tmul, map_zero, add_zero]
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact h₁.add_left h₂
    | mul p₁ p₂ h₁ h₂ => rw [map_mul]; exact h₁.mul_left h₂

private def tensorBwd (σ : R →ₐ[k] R) (δ : TauCeti.SigmaDerivation σ) (E : Type*)
    [Ring E] [Algebra k E] :
    TauCeti.OreExtension (tensorTwist σ E) (tensorSigmaDerivation δ E) →ₐ[k]
      (TauCeti.OreExtension σ δ ⊗[k] E) :=
  TauCeti.OreExtension.liftAlgHom
    (Algebra.TensorProduct.map TauCeti.OreExtension.CAlgHom (AlgHom.id k E))
    (TauCeti.OreExtension.X ⊗ₜ[k] 1) fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul r e =>
      simp only [Algebra.TensorProduct.map_tmul, TauCeti.OreExtension.CAlgHom_eq_C,
        AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        TauCeti.OreExtension.X_mul_C, TensorProduct.add_tmul, tensorTwist_tmul,
        tensorSigmaDerivation_tmul]
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, mul_add, map_add, map_add, hz₁, hz₂, add_mul, map_add, map_add]
      abel

/-- Canonical `k`-algebra equivalence `(OreExtension σ δ) ⊗[k] E ≃ₐ[k]
OreExtension (tensorTwist σ E) (tensorSigmaDerivation δ E)`. -/
def tensorAlgEquiv (σ : R →ₐ[k] R) (δ : TauCeti.SigmaDerivation σ) (E : Type*)
    [Ring E] [Algebra k E] :
    (TauCeti.OreExtension σ δ ⊗[k] E) ≃ₐ[k]
      TauCeti.OreExtension (tensorTwist σ E) (tensorSigmaDerivation δ E) :=
  AlgEquiv.ofAlgHom (tensorFwd σ δ E) (tensorBwd σ δ E)
    (TauCeti.OreExtension.algHom_ext (fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul r e =>
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, tensorBwd,
          TauCeti.OreExtension.liftAlgHom_C, Algebra.TensorProduct.map_tmul,
          TauCeti.OreExtension.CAlgHom_eq_C, tensorFwd]
        change Algebra.TensorProduct.lift _ _ _ (TauCeti.OreExtension.C r ⊗ₜ[k] e) =
          TauCeti.OreExtension.C (r ⊗ₜ[k] e)
        rw [Algebra.TensorProduct.lift_tmul]
        simp [← TauCeti.OreExtension.C_mul]
      | add z₁ z₂ hz₁ hz₂ =>
        simp only [map_add, AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply] at hz₁ hz₂ ⊢
        rw [hz₁, hz₂]) (by simp [tensorFwd, tensorBwd, ← Algebra.TensorProduct.one_def]))
    (Algebra.TensorProduct.ext (TauCeti.OreExtension.algHom_ext (fun r ↦ by
      simp [tensorFwd, tensorBwd]) (by simp [tensorFwd, tensorBwd]))
      (AlgHom.ext fun e ↦ by
        simp [tensorFwd, tensorBwd]))

private theorem tensorAlgEquiv_C_tmul_aux (σ : R →ₐ[k] R) (δ : TauCeti.SigmaDerivation σ)
    (E : Type*) [Ring E] [Algebra k E] (r : R) (e : E) :
    tensorAlgEquiv σ δ E (TauCeti.OreExtension.C r ⊗ₜ[k] e) =
      TauCeti.OreExtension.C (r ⊗ₜ[k] e) := by
  change tensorFwd σ δ E (TauCeti.OreExtension.C r ⊗ₜ[k] e) = _
  dsimp only [tensorFwd]
  rw [Algebra.TensorProduct.lift_tmul, TauCeti.OreExtension.liftAlgHom_C, AlgHom.coe_comp,
    Function.comp_apply, AlgHom.coe_comp, Function.comp_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    TauCeti.OreExtension.CAlgHom_eq_C, TauCeti.OreExtension.CAlgHom_eq_C,
    ← TauCeti.OreExtension.C_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

@[simp]
theorem tensorAlgEquiv_C_tmul (σ : R →ₐ[k] R) (δ : TauCeti.SigmaDerivation σ) (E : Type*)
    [Ring E] [Algebra k E] (r : R) (e : E) :
    tensorAlgEquiv σ δ E (TauCeti.OreExtension.C r ⊗ₜ[k] e) =
      TauCeti.OreExtension.C (r ⊗ₜ[k] e) :=
  tensorAlgEquiv_C_tmul_aux σ δ E r e

private theorem tensorAlgEquiv_X_tmul_aux (σ : R →ₐ[k] R) (δ : TauCeti.SigmaDerivation σ)
    (E : Type*) [Ring E] [Algebra k E] (e : E) :
    tensorAlgEquiv σ δ E (TauCeti.OreExtension.X ⊗ₜ[k] e) =
      TauCeti.OreExtension.X * TauCeti.OreExtension.C ((1 : R) ⊗ₜ[k] e) := by
  change tensorFwd σ δ E (TauCeti.OreExtension.X ⊗ₜ[k] e) = _
  dsimp only [tensorFwd]
  rw [Algebra.TensorProduct.lift_tmul, TauCeti.OreExtension.liftAlgHom_X, AlgHom.coe_comp,
    Function.comp_apply, Algebra.TensorProduct.includeRight_apply,
    TauCeti.OreExtension.CAlgHom_eq_C]

@[simp]
theorem tensorAlgEquiv_X_tmul (σ : R →ₐ[k] R) (δ : TauCeti.SigmaDerivation σ) (E : Type*)
    [Ring E] [Algebra k E] (e : E) :
    tensorAlgEquiv σ δ E (TauCeti.OreExtension.X ⊗ₜ[k] e) =
      TauCeti.OreExtension.X * TauCeti.OreExtension.C ((1 : R) ⊗ₜ[k] e) :=
  tensorAlgEquiv_X_tmul_aux σ δ E e

end TensorProductEquiv

end OreExtension

namespace PaperLib.OreExtension

section IteratedTensorNoetherian

/-- Tensoring a surjective iterated Ore extension `B` over `A` with any `k`-algebra `E` such that
`A ⊗[k] E` is left Noetherian produces a left Noetherian ring `B ⊗[k] E`. -/
theorem IsIteratedSurjOreExtension.isNoetherianRing_tensorProduct
    {k : Type*} {A B : Type u} {E : Type*} [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] [Ring E] [Algebra k E] {n : ℕ}
    (h : IsIteratedSurjOreExtension k A n B) [IsNoetherianRing (A ⊗[k] E)] :
    IsNoetherianRing (B ⊗[k] E) := by
  induction h with
  | zero e =>
    exact isNoetherianRing_of_ringEquiv _
      (Algebra.TensorProduct.congr e AlgEquiv.refl).toRingEquiv
  | succ σ δ hσ _ e ih =>
    let _ : IsNoetherianRing _ := ih
    let _ : IsNoetherianRing (TauCeti.OreExtension (_root_.OreExtension.tensorTwist σ E)
        (_root_.OreExtension.tensorSigmaDerivation δ E)) :=
      PaperLib.OreExtension.isNoetherianRing (_root_.OreExtension.tensorTwist_surjective hσ E)
    exact isNoetherianRing_of_ringEquiv _
      ((_root_.OreExtension.tensorAlgEquiv σ δ E).symm.trans
        (Algebra.TensorProduct.congr e AlgEquiv.refl)).toRingEquiv

end IteratedTensorNoetherian

end PaperLib.OreExtension

namespace GoldieQuotient

section EnvelopingDescent

variable {k R : Type*} [CommRing k] [Ring R] [Algebra k R]

private noncomputable instance instAlgebraGoldieQuotient [OreLocalization.OreSet R⁰] :
    Algebra k (GoldieQuotient R) := inferInstance

/-- Canonical `k`-algebra homomorphism `R →ₐ[k] GoldieQuotient R` sending `r ↦ r /ₒ 1`. -/
@[expose] def numeratorAlgHom [OreLocalization.OreSet R⁰] : R →ₐ[k] GoldieQuotient R where
  __ := OreLocalization.numeratorRingHom (R := R) (S := R⁰)
  commutes' _ := rfl

@[grind =]
theorem numeratorAlgHom_apply [OreLocalization.OreSet R⁰] (r : R) :
    numeratorAlgHom (k := k) r = r /ₒ 1 := rfl

theorem numeratorAlgHom_injective [OreLocalization.OreSet R⁰] :
    Function.Injective (numeratorAlgHom (k := k) (R := R)) :=
  GoldieQuotient.numeratorRingHom_injective

/-- If `R` is a left Ore domain over a commutative ring `k` such that
`R ⊗[k] (GoldieQuotient R)ᵐᵒᵖ` is left Noetherian, then
`GoldieQuotient R ⊗[k] (GoldieQuotient R)ᵐᵒᵖ` is left Noetherian. -/
theorem isNoetherianRing_enveloping_of_tensorProduct [IsDomain R] [OreLocalization.OreSet R⁰]
    [IsNoetherianRing (R ⊗[k] (GoldieQuotient R)ᵐᵒᵖ)] :
    IsNoetherianRing (GoldieQuotient R ⊗[k] (GoldieQuotient R)ᵐᵒᵖ) := by
  let D := GoldieQuotient R
  let ι : R →ₐ[k] D := numeratorAlgHom
  let S : Subalgebra k D := ι.range
  let e : R ≃ₐ[k] S := AlgEquiv.ofInjective ι numeratorAlgHom_injective
  have _ : IsNoetherianRing (S ⊗[k] Dᵐᵒᵖ) :=
    isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.congr e AlgEquiv.refl).toRingEquiv
  have hore : OreLocalization.SatisfiesLeftOre (nonZeroDivisors S) := by
    intro a s
    obtain ⟨a₀, ha₀⟩ := a.2
    obtain ⟨s₀, hs₀⟩ := s.1.2
    have hs₀_ne : s₀ ≠ 0 := by
      intro h0
      apply nonZeroDivisors.coe_ne_zero s
      apply Subtype.ext
      simp [← hs₀, h0]
    obtain ⟨u, v, huv⟩ := OreLocalization.oreCondition a₀
      ⟨s₀, mem_nonZeroDivisors_of_ne_zero hs₀_ne⟩
    have hv_ne : e v ≠ 0 := by
      intro hv0
      apply nonZeroDivisors.coe_ne_zero v
      exact e.injective (hv0.trans (map_zero e).symm)
    refine ⟨e u, ⟨e v, mem_nonZeroDivisors_of_ne_zero hv_ne⟩, ?_⟩
    apply Subtype.ext
    change ι v * a.1 = ι u * s.1.1
    rw [← ha₀, ← hs₀]
    change ι v * ι a₀ = ι u * ι s₀
    rw [← map_mul, ← map_mul, huv]
  have hloc : OreLocalization.IsLeftOreLocalization (nonZeroDivisors S) S.val.toRingHom := by
    refine OreLocalization.isLeftOreLocalization_iff.mpr ⟨Subtype.val_injective, fun s ↦ ?_, ?_⟩
    · refine IsUnit.mk0 (s : D) fun h0 ↦ nonZeroDivisors.coe_ne_zero s (Subtype.ext h0)
    · intro q
      obtain ⟨a, b, hq⟩ := GoldieQuotient.isLeftOreLocalization_numeratorRingHom.exists_mul_eq q
      have hb_ne : e b ≠ 0 := by
        intro hb0
        apply nonZeroDivisors.coe_ne_zero b
        exact e.injective (hb0.trans (map_zero e).symm)
      refine ⟨e a, ⟨e b, mem_nonZeroDivisors_of_ne_zero hb_ne⟩, ?_⟩
      exact hq
  exact Subalgebra.isNoetherianRing_enveloping_of_isLeftOreLocalization S hore hloc

end EnvelopingDescent

end GoldieQuotient

namespace PaperLib.OreExtension

/-- For any field `k` and surjective iterated Ore extension `B` of `k`, the enveloping algebra
`GoldieQuotient B ⊗[k] (GoldieQuotient B)ᵐᵒᵖ` is left Noetherian. -/
theorem IsIteratedSurjOreExtension.isNoetherianRing_enveloping_goldieQuotient
    {k B : Type u} [Field k] [Ring B] [Algebra k B] {n : ℕ}
    (h : IsIteratedSurjOreExtension k k n B) :
    let _ : IsDomain B := h.isDomain
    let _ : IsNoetherianRing B := h.isNoetherianRing
    let _ : OreLocalization.OreSet B⁰ := oreSetOfIsNoetherianDomain
    IsNoetherianRing (GoldieQuotient B ⊗[k] (GoldieQuotient B)ᵐᵒᵖ) := by
  let _ : IsDomain B := h.isDomain
  let _ : IsNoetherianRing B := h.isNoetherianRing
  let _ : OreLocalization.OreSet B⁰ := oreSetOfIsNoetherianDomain
  have _ : IsNoetherianRing (k ⊗[k] (GoldieQuotient B)ᵐᵒᵖ) :=
    isNoetherianRing_of_ringEquiv ((GoldieQuotient B)ᵐᵒᵖ)
      (Algebra.TensorProduct.lid k (GoldieQuotient B)ᵐᵒᵖ).symm.toRingEquiv
  have _ : IsNoetherianRing (B ⊗[k] (GoldieQuotient B)ᵐᵒᵖ) :=
    h.isNoetherianRing_tensorProduct (E := (GoldieQuotient B)ᵐᵒᵖ)
  exact GoldieQuotient.isNoetherianRing_enveloping_of_tensorProduct

end PaperLib.OreExtension

/-! ### 2. Enveloping algebras of finite-dimensional Lie algebras tensored with Noetherian rings -/

namespace UniversalEnvelopingAlgebra

section TensorProductNoetherian

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma exists_noetherianRing_algHom_symmetricAlgebra_tensorProduct
    {k : Type w} {L : Type*} {E : Type v} [Field k] [LieRing L] [LieAlgebra k L]
    [Ring E] [Algebra k E] [IsNoetherianRing E] :
    ∀ (n : ℕ) (f : Fin n → L),
      ∃ (P : Type v) (_ : Ring P) (_ : Algebra k P),
        IsNoetherianRing P ∧
        ∃ φ : P →ₐ[k] (SymmetricAlgebra k L ⊗[k] E),
          (∀ e : E, ((1 : SymmetricAlgebra k L) ⊗ₜ[k] e) ∈ Set.range φ) ∧
          (∀ i : Fin n, (SymmetricAlgebra.ι k L (f i) ⊗ₜ[k] (1 : E)) ∈ Set.range φ)
  | 0, _ => ⟨E, inferInstance, inferInstance, ‹IsNoetherianRing E›,
      Algebra.TensorProduct.includeRight, fun e ↦ ⟨e, rfl⟩, fun i ↦ i.elim0⟩
  | n + 1, f => by
    obtain ⟨P, hR, hA, hP, φ, hE, hf⟩ :=
      exists_noetherianRing_algHom_symmetricAlgebra_tensorProduct (k := k) (E := E) n (Fin.tail f)
    let _ : Ring P := hR
    let _ : Algebra k P := hA
    let _ : IsNoetherianRing P := hP
    let Q := TauCeti.OreExtension (AlgHom.id k P) 0
    have hQ : IsNoetherianRing Q := PaperLib.OreExtension.isNoetherianRing fun x ↦ ⟨x, rfl⟩
    let ψ : Q →ₐ[k] (SymmetricAlgebra k L ⊗[k] E) :=
      TauCeti.OreExtension.liftAlgHom φ (SymmetricAlgebra.ι k L (f 0) ⊗ₜ[k] (1 : E)) fun r ↦ by
        rw [AlgHom.id_apply, show (0 : TauCeti.SigmaDerivation (AlgHom.id k P)) r = 0 from rfl,
          map_zero, add_zero]
        change (SymmetricAlgebra.ι k L (f 0) ⊗ₜ[k] (1 : E)) * φ r =
          φ r * (SymmetricAlgebra.ι k L (f 0) ⊗ₜ[k] (1 : E))
        induction φ r using TensorProduct.inductionOn with
        | tmul s e =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
          rw [mul_comm s]
        | add x y hx hy => rw [mul_add, add_mul, hx, hy]
    refine ⟨Q, inferInstance, inferInstance, hQ, ψ, fun e ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨r, hr⟩ := hE e
      exact ⟨TauCeti.OreExtension.C r, by
        dsimp only [ψ]; rw [TauCeti.OreExtension.liftAlgHom_C]; exact hr⟩
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact ⟨TauCeti.OreExtension.X, by
          dsimp only [ψ]; rw [TauCeti.OreExtension.liftAlgHom_X]⟩
      · obtain ⟨r, hr⟩ := hf j
        exact ⟨TauCeti.OreExtension.C r, by
          dsimp only [ψ]; rw [TauCeti.OreExtension.liftAlgHom_C]; exact hr⟩

private lemma isNoetherianRing_symmetricAlgebra_tensorProduct (k L E : Type*) [Field k] [LieRing L]
    [LieAlgebra k L] [FiniteDimensional k L] [Ring E] [Algebra k E] [IsNoetherianRing E] :
    IsNoetherianRing (SymmetricAlgebra k L ⊗[k] E) := by
  let d := Module.finrank k L
  let v : Module.Basis (Fin d) k L := Module.finBasis k L
  obtain ⟨P, hR, hA, hP, φ, hE, hf⟩ :=
    exists_noetherianRing_algHom_symmetricAlgebra_tensorProduct (k := k) (E := E) d v
  let _ : Ring P := hR
  let _ : Algebra k P := hA
  let _ : IsNoetherianRing P := hP
  have hsurj : Function.Surjective φ := by
    let S : Subalgebra k (SymmetricAlgebra k L ⊗[k] E) := φ.range
    have hs_tmul_one : ∀ s : SymmetricAlgebra k L, (s ⊗ₜ[k] (1 : E)) ∈ S := fun s ↦ by
      induction s using SymmetricAlgebra.induction with
      | algebraMap c =>
        rw [Algebra.algebraMap_eq_smul_one c, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
        exact S.smul_mem S.one_mem c
      | ι x =>
        rw [← v.sum_repr x, map_sum, TensorProduct.sum_tmul]
        refine S.sum_mem fun i _ ↦ ?_
        rw [map_smul, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
        exact S.smul_mem (hf i) _
      | mul a b ha hb =>
        rw [show (a * b) ⊗ₜ[k] (1 : E) = (a ⊗ₜ[k] 1) * (b ⊗ₜ[k] 1) by simp]
        exact S.mul_mem ha hb
      | add a b ha hb => rw [TensorProduct.add_tmul]; exact S.add_mem ha hb
    intro z
    have hz : z ∈ S := by
      induction z using TensorProduct.inductionOn with
      | tmul s e =>
        rw [show s ⊗ₜ[k] e = (s ⊗ₜ[k] (1 : E)) * ((1 : SymmetricAlgebra k L) ⊗ₜ[k] e) by simp]
        exact S.mul_mem (hs_tmul_one s) (hE e)
      | add x y hx hy => exact S.add_mem hx hy
    exact hz
  exact isNoetherianRing_of_surjective _ _ φ.toRingHom hsurj

private lemma isNoetherianRing_pbwAssociatedGraded_tensorProduct (k L E : Type*) [Field k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [Ring E] [Algebra k E]
    [IsNoetherianRing E] :
    IsNoetherianRing (TauCeti.UniversalEnvelopingAlgebra.PBWAssociatedGraded k L ⊗[k] E) := by
  have _ : IsNoetherianRing (SymmetricAlgebra k L ⊗[k] E) :=
    isNoetherianRing_symmetricAlgebra_tensorProduct k L E
  let ψ := Algebra.TensorProduct.map
    (TauCeti.UniversalEnvelopingAlgebra.pbwAssociatedGradedMap k L) (AlgHom.id k E)
  have hψ : Function.Surjective ψ := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul g e =>
      obtain ⟨s, rfl⟩ := TauCeti.UniversalEnvelopingAlgebra.pbwAssociatedGradedMap_surjective k L g
      exact ⟨s ⊗ₜ[k] e, rfl⟩
    | add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx; obtain ⟨y', rfl⟩ := hy; exact ⟨x' + y', map_add _ _ _⟩
  exact isNoetherianRing_of_surjective _ _ ψ.toRingHom hψ

private noncomputable def tensorFinsuppEquiv {k E : Type*} [Field k] [AddCommGroup E] [Module k E]
    {ι : Type*} (b : Module.Basis ι k E) (M : Type*) [AddCommGroup M] [Module k M] :
    (M ⊗[k] E) ≃ₗ[k] (ι →₀ M) :=
  let fwd0 : M →ₗ[k] E →ₗ[k] (ι →₀ M) :=
    { toFun := fun m ↦
        { toFun := fun e ↦ (b.repr e).mapRange (· • m) (zero_smul k m)
          map_add' := fun e₁ e₂ ↦ Finsupp.ext fun i ↦ by simp [add_smul]
          map_smul' := fun c e ↦ Finsupp.ext fun i ↦ by simp [smul_smul] }
      map_add' := fun m₁ m₂ ↦ LinearMap.ext fun e ↦ Finsupp.ext fun i ↦ by simp [smul_add]
      map_smul' := fun c m ↦ LinearMap.ext fun e ↦ Finsupp.ext fun i ↦ by
        simp [smul_comm _ c m] }
  let fwd : (M ⊗[k] E) →ₗ[k] (ι →₀ M) := TensorProduct.lift fwd0
  let bwd : (ι →₀ M) →ₗ[k] (M ⊗[k] E) :=
    Finsupp.lsum k fun i ↦ (TensorProduct.mk k M E).flip (b i)
  LinearEquiv.ofLinearMap fwd bwd
    (Finsupp.lhom_ext' fun i ↦ LinearMap.ext fun m ↦ by
      ext j
      simp [fwd, bwd, fwd0, b.repr_self])
    (TensorProduct.ext' fun m e ↦ by
      have hlin : (bwd.comp (fwd.comp (TensorProduct.mk k M E m))) =
          TensorProduct.mk k M E m := b.ext fun i ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply]
        have hfw : fwd (m ⊗ₜ[k] b i) = Finsupp.single i m := by
          ext j
          simp [fwd, fwd0, b.repr_self]
        rw [hfw]
        simp [bwd]
      exact LinearMap.congr_fun hlin e)

@[simp]
private theorem tensorFinsuppEquiv_tmul {k E : Type*} [Field k] [AddCommGroup E] [Module k E]
    {ι : Type*} (b : Module.Basis ι k E) (M : Type*) [AddCommGroup M] [Module k M]
    (m : M) (e : E) (i : ι) :
    tensorFinsuppEquiv b M (m ⊗ₜ[k] e) i = b.repr e i • m := rfl

@[simp]
private theorem tensorFinsuppEquiv_symm_single {k E : Type*} [Field k] [AddCommGroup E]
    [Module k E] {ι : Type*} (b : Module.Basis ι k E) (M : Type*) [AddCommGroup M] [Module k M]
    (i : ι) (m : M) :
    (tensorFinsuppEquiv b M).symm (Finsupp.single i m) = m ⊗ₜ[k] b i := by
  simp [tensorFinsuppEquiv]

private def pbwTensorFilt {k L E : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Ring E] [Algebra k E] {ι : Type*} (b : Module.Basis ι k E) (n : ℕ) :
    Submodule k (_root_.UniversalEnvelopingAlgebra k L ⊗[k] E) where
  carrier := { z | ∀ i, tensorFinsuppEquiv b _ z i ∈
    TauCeti.Algebra.wordFiltration (_root_.UniversalEnvelopingAlgebra.ι k (L := L)).toLinearMap n }
  add_mem' {x y} hx hy i := by
    rw [map_add, Finsupp.coe_add, Pi.add_apply]
    exact Submodule.add_mem _ (hx i) (hy i)
  zero_mem' i := by simp
  smul_mem' c x hx i := by
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply]
    exact Submodule.smul_mem _ c (hx i)

private lemma tmul_mem_pbwTensorFilt {k L E : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Ring E] [Algebra k E] {ι : Type*} (b : Module.Basis ι k E) {n : ℕ}
    {u : _root_.UniversalEnvelopingAlgebra k L}
    (hu : u ∈ TauCeti.Algebra.wordFiltration
      (_root_.UniversalEnvelopingAlgebra.ι k (L := L)).toLinearMap n) (e : E) :
    (u ⊗ₜ[k] e) ∈ pbwTensorFilt b n := fun i ↦ by
  rw [tensorFinsuppEquiv_tmul]
  exact Submodule.smul_mem _ _ hu

private lemma eq_sum_tensorFinsuppEquiv {k E : Type*} [Field k] [AddCommGroup E] [Module k E]
    {ι : Type*} (b : Module.Basis ι k E) (M : Type*) [AddCommGroup M] [Module k M]
    (z : M ⊗[k] E) :
    z = ∑ i ∈ (tensorFinsuppEquiv b M z).support, (tensorFinsuppEquiv b M z i) ⊗ₜ[k] b i := by
  conv_lhs =>
    rw [← (tensorFinsuppEquiv b M).symm_apply_apply z,
      ← (tensorFinsuppEquiv b M z).sum_single, map_finsuppSum]
  exact Finset.sum_congr rfl fun i _ ↦ tensorFinsuppEquiv_symm_single b M i _

private lemma mul_mem_pbwTensorFilt {k L E : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Ring E] [Algebra k E] {ι : Type*} (b : Module.Basis ι k E) {m n : ℕ}
    {x y : _root_.UniversalEnvelopingAlgebra k L ⊗[k] E}
    (hx : x ∈ pbwTensorFilt b m) (hy : y ∈ pbwTensorFilt b n) :
    x * y ∈ pbwTensorFilt b (m + n) := by
  have hxy : x * y = ∑ i ∈ (tensorFinsuppEquiv b _ x).support,
      ∑ j ∈ (tensorFinsuppEquiv b _ y).support,
        ((tensorFinsuppEquiv b _ x i * tensorFinsuppEquiv b _ y j) ⊗ₜ[k] (b i * b j)) := by
    conv_lhs => rw [eq_sum_tensorFinsuppEquiv b _ x, eq_sum_tensorFinsuppEquiv b _ y]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Algebra.TensorProduct.tmul_mul_tmul _ _ _ _
  rw [hxy]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    tmul_mem_pbwTensorFilt b (TauCeti.Algebra.mul_mem_wordFiltration _ (hx i) (hy j)) _

private lemma pbwTensorFilt_exhaustive {k L E : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Ring E] [Algebra k E] {ι : Type*} (b : Module.Basis ι k E)
    (z : _root_.UniversalEnvelopingAlgebra k L ⊗[k] E) :
    ∃ n : ℕ, z ∈ pbwTensorFilt b n := by
  classical
  have h : ∀ i : ι, ∃ n : ℕ, tensorFinsuppEquiv b _ z i ∈
      TauCeti.Algebra.wordFiltration
        (_root_.UniversalEnvelopingAlgebra.ι k (L := L)).toLinearMap n := fun i ↦ by
    obtain ⟨n, hn⟩ := TauCeti.UniversalEnvelopingAlgebra.exists_mem_pbwFiltration k L
      (tensorFinsuppEquiv b _ z i)
    rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_def] at hn
    exact ⟨n, hn⟩
  choose nf hnf using h
  refine ⟨(tensorFinsuppEquiv b _ z).support.sup nf, fun i ↦ ?_⟩
  by_cases hi : i ∈ (tensorFinsuppEquiv b _ z).support
  · exact TauCeti.Algebra.wordFiltration_mono _ (Finset.le_sup hi) (hnf i)
  · simp [Finsupp.notMem_support_iff.mp hi]

private noncomputable def pbwTensorPieceMap {k L E : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Ring E] [Algebra k E] {ι : Type*} (b : Module.Basis ι k E) (n : ℕ) :
    pbwTensorFilt (L := L) b n →ₗ[k]
      (TauCeti.UniversalEnvelopingAlgebra.PBWGradedPiece k L n ⊗[k] E) :=
  let toGr : pbwTensorFilt (L := L) b n →ₗ[k]
      (ι →₀ TauCeti.UniversalEnvelopingAlgebra.PBWGradedPiece k L n) :=
    { toFun := fun z ↦
        Finsupp.onFinset (tensorFinsuppEquiv b _ z.1).support
          (fun i ↦ (Submodule.Quotient.mk ⟨tensorFinsuppEquiv b _ z.1 i, z.2 i⟩ :
            TauCeti.UniversalEnvelopingAlgebra.PBWGradedPiece k L n))
          (fun i hi ↦ by
            by_contra hnot
            have h0 : tensorFinsuppEquiv b _ z.1 i = 0 := Finsupp.notMem_support_iff.mp hnot
            have hsub : (⟨tensorFinsuppEquiv b _ z.1 i, z.2 i⟩ :
                TauCeti.Algebra.wordFiltration
                  (_root_.UniversalEnvelopingAlgebra.ι k (L := L)).toLinearMap n) = 0 :=
              Subtype.ext h0
            exact hi (by change Submodule.Quotient.mk _ = 0; rw [hsub, Submodule.Quotient.mk_zero]))
      map_add' := fun z₁ z₂ ↦ Finsupp.ext fun i ↦ by
        simp only [Finsupp.onFinset_apply, Finsupp.coe_add, Pi.add_apply]
        change (Submodule.Quotient.mk ⟨tensorFinsuppEquiv b _ (z₁ + z₂).1 i, (z₁ + z₂).2 i⟩ :
            TauCeti.UniversalEnvelopingAlgebra.PBWGradedPiece k L n) =
          Submodule.Quotient.mk ⟨tensorFinsuppEquiv b _ z₁.1 i, z₁.2 i⟩ +
            Submodule.Quotient.mk ⟨tensorFinsuppEquiv b _ z₂.1 i, z₂.2 i⟩
        rw [← Submodule.Quotient.mk_add]
        congr 1
        apply Subtype.ext
        simp [map_add]
      map_smul' := fun c z ↦ Finsupp.ext fun i ↦ by
        simp only [Finsupp.onFinset_apply, Finsupp.coe_smul, Pi.smul_apply, RingHom.id_apply]
        change (Submodule.Quotient.mk ⟨tensorFinsuppEquiv b _ (c • z).1 i, (c • z).2 i⟩ :
            TauCeti.UniversalEnvelopingAlgebra.PBWGradedPiece k L n) =
          c • Submodule.Quotient.mk ⟨tensorFinsuppEquiv b _ z.1 i, z.2 i⟩
        rw [← Submodule.Quotient.mk_smul]
        congr 1
        apply Subtype.ext
        simp [map_smul] }
  (tensorFinsuppEquiv b _).symm.toLinearMap.comp toGr

private lemma pbwTensorPieceMap_tmul {k L E : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Ring E] [Algebra k E] {ι : Type*} (b : Module.Basis ι k E) (n : ℕ)
    {u : _root_.UniversalEnvelopingAlgebra k L}
    (hu : u ∈ TauCeti.Algebra.wordFiltration
      (_root_.UniversalEnvelopingAlgebra.ι k (L := L)).toLinearMap n) (e : E) :
    pbwTensorPieceMap b n ⟨u ⊗ₜ[k] e, tmul_mem_pbwTensorFilt b hu e⟩ =
      (Submodule.Quotient.mk ⟨u, hu⟩ :
        TauCeti.UniversalEnvelopingAlgebra.PBWGradedPiece k L n) ⊗ₜ[k] e := by
  apply (tensorFinsuppEquiv b _).injective
  ext i
  simp only [pbwTensorPieceMap, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.onFinset_apply,
    tensorFinsuppEquiv_tmul]
  rw [← Submodule.Quotient.mk_smul]
  rfl

private noncomputable def pbwTensorLof {k L E : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Ring E] [Algebra k E] (n : ℕ) :
    (TauCeti.UniversalEnvelopingAlgebra.PBWGradedPiece k L n ⊗[k] E) →ₗ[k]
      (TauCeti.UniversalEnvelopingAlgebra.PBWAssociatedGraded k L ⊗[k] E) :=
  LinearMap.rTensor E (DirectSum.lof k ℕ (TauCeti.UniversalEnvelopingAlgebra.PBWGradedPiece k L) n)

private noncomputable def pbwTensorComp {k L E : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Ring E] [Algebra k E] (n : ℕ) :
    (TauCeti.UniversalEnvelopingAlgebra.PBWAssociatedGraded k L ⊗[k] E) →ₗ[k]
      (TauCeti.UniversalEnvelopingAlgebra.PBWGradedPiece k L n ⊗[k] E) :=
  LinearMap.rTensor E
    (DirectSum.component k ℕ (TauCeti.UniversalEnvelopingAlgebra.PBWGradedPiece k L) n)

private lemma pbwTensorLof_mul_tmul {k L E : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Ring E] [Algebra k E] {ι : Type*} (b : Module.Basis ι k E) {i j : ℕ}
    {u₁ u₂ : _root_.UniversalEnvelopingAlgebra k L}
    (hu₁ : u₁ ∈ TauCeti.Algebra.wordFiltration
      (_root_.UniversalEnvelopingAlgebra.ι k (L := L)).toLinearMap i)
    (hu₂ : u₂ ∈ TauCeti.Algebra.wordFiltration
      (_root_.UniversalEnvelopingAlgebra.ι k (L := L)).toLinearMap j)
    (e₁ e₂ : E) :
    pbwTensorLof i (pbwTensorPieceMap b i ⟨u₁ ⊗ₜ[k] e₁, tmul_mem_pbwTensorFilt b hu₁ e₁⟩) *
      pbwTensorLof j (pbwTensorPieceMap b j ⟨u₂ ⊗ₜ[k] e₂, tmul_mem_pbwTensorFilt b hu₂ e₂⟩) =
      pbwTensorLof (i + j) (pbwTensorPieceMap b (i + j)
        ⟨(u₁ * u₂) ⊗ₜ[k] (e₁ * e₂),
          tmul_mem_pbwTensorFilt b (TauCeti.Algebra.mul_mem_wordFiltration _ hu₁ hu₂)
            (e₁ * e₂)⟩) := by
  rw [pbwTensorPieceMap_tmul b i hu₁ e₁, pbwTensorPieceMap_tmul b j hu₂ e₂,
    pbwTensorPieceMap_tmul b (i + j) (TauCeti.Algebra.mul_mem_wordFiltration _ hu₁ hu₂) (e₁ * e₂)]
  simp only [pbwTensorLof, LinearMap.rTensor_tmul, DirectSum.lof_eq_of,
    Algebra.TensorProduct.tmul_mul_tmul]
  congr 1
  rw [DirectSum.of_mul_of]
  exact congrArg (DirectSum.of _ _)
    (TauCeti.Algebra.wordFiltration.gradedMul_apply_mk _ i j ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩)

private lemma pbwTensorLof_mul {k L E : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Ring E] [Algebra k E] {ι : Type*} (b : Module.Basis ι k E) {i j : ℕ}
    (x : pbwTensorFilt (L := L) b i) (y : pbwTensorFilt (L := L) b j) :
    pbwTensorLof i (pbwTensorPieceMap b i x) * pbwTensorLof j (pbwTensorPieceMap b j y) =
      pbwTensorLof (i + j)
        (pbwTensorPieceMap b (i + j) ⟨x.1 * y.1, mul_mem_pbwTensorFilt b x.2 y.2⟩) := by
  have hx_sub : x = ∑ r ∈ (tensorFinsuppEquiv b _ x.1).support,
      (⟨(tensorFinsuppEquiv b _ x.1 r) ⊗ₜ[k] b r, tmul_mem_pbwTensorFilt b (x.2 r) _⟩ :
        pbwTensorFilt (L := L) b i) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact eq_sum_tensorFinsuppEquiv b _ x.1
  have hy_sub : y = ∑ s ∈ (tensorFinsuppEquiv b _ y.1).support,
      (⟨(tensorFinsuppEquiv b _ y.1 s) ⊗ₜ[k] b s, tmul_mem_pbwTensorFilt b (y.2 s) _⟩ :
        pbwTensorFilt (L := L) b j) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact eq_sum_tensorFinsuppEquiv b _ y.1
  have hxy_sub : (⟨x.1 * y.1, mul_mem_pbwTensorFilt b x.2 y.2⟩ :
      pbwTensorFilt (L := L) b (i + j)) =
      ∑ r ∈ (tensorFinsuppEquiv b _ x.1).support,
        ∑ s ∈ (tensorFinsuppEquiv b _ y.1).support,
          ⟨(tensorFinsuppEquiv b _ x.1 r * tensorFinsuppEquiv b _ y.1 s) ⊗ₜ[k] (b r * b s),
            tmul_mem_pbwTensorFilt b
              (TauCeti.Algebra.mul_mem_wordFiltration _ (x.2 r) (y.2 s)) _⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, ← Algebra.TensorProduct.tmul_mul_tmul, ← Finset.mul_sum,
      ← Finset.sum_mul, ← eq_sum_tensorFinsuppEquiv b _ x.1,
      ← eq_sum_tensorFinsuppEquiv b _ y.1]
  conv_lhs => rw [hx_sub, hy_sub]
  conv_rhs => rw [hxy_sub]
  simp only [map_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ pbwTensorLof_mul_tmul b (x.2 r) (y.2 s) (b r) (b s)

private lemma pbwTensorComp_lof_same {k L E : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Ring E] [Algebra k E] (n : ℕ)
    (x : TauCeti.UniversalEnvelopingAlgebra.PBWGradedPiece k L n ⊗[k] E) :
    pbwTensorComp n (pbwTensorLof n x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul g e =>
    change (DirectSum.component k ℕ _ n (DirectSum.of _ n g)) ⊗ₜ[k] e = g ⊗ₜ[k] e
    rw [← DirectSum.lof_eq_of (R := k), DirectSum.component.of]
    simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private lemma pbwTensorComp_lof_ne {k L E : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Ring E] [Algebra k E] {m n : ℕ} (hmn : m ≠ n)
    (x : TauCeti.UniversalEnvelopingAlgebra.PBWGradedPiece k L m ⊗[k] E) :
    pbwTensorComp n (pbwTensorLof m x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul g e =>
    change (DirectSum.component k ℕ _ n (DirectSum.of _ m g)) ⊗ₜ[k] e = 0
    rw [← DirectSum.lof_eq_of (R := k), DirectSum.component.of]
    simp [hmn]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

private lemma exists_range_sum_pbwTensorLof_comp {k L E : Type*} [Field k] [LieRing L]
    [LieAlgebra k L] [Ring E] [Algebra k E]
    (w : TauCeti.UniversalEnvelopingAlgebra.PBWAssociatedGraded k L ⊗[k] E) :
    ∃ N : ℕ, w = ∑ n ∈ Finset.range N, pbwTensorLof n (pbwTensorComp n w) := by
  classical
  induction w using TensorProduct.inductionOn with
  | tmul g e =>
    refine ⟨g.support.sup id + 1, ?_⟩
    conv_lhs => rw [← DirectSum.sum_support_of g, TensorProduct.sum_tmul]
    have hsub : g.support ⊆ Finset.range (g.support.sup id + 1) := fun m hm ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
    rw [Finset.sum_subset hsub (fun m _ hm ↦ by
      rw [DFinsupp.notMem_support_iff.mp hm, map_zero, TensorProduct.zero_tmul])]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rfl
  | add w₁ w₂ h₁ h₂ =>
    obtain ⟨N₁, hw₁⟩ := h₁
    obtain ⟨N₂, hw₂⟩ := h₂
    refine ⟨max N₁ N₂, ?_⟩
    have hexpand : ∀ (v : TauCeti.UniversalEnvelopingAlgebra.PBWAssociatedGraded k L ⊗[k] E)
        (M K : ℕ), M ≤ K →
        v = ∑ n ∈ Finset.range M, pbwTensorLof n (pbwTensorComp n v) →
        v = ∑ n ∈ Finset.range K, pbwTensorLof n (pbwTensorComp n v) := by
      intro v M K hMK hv
      conv_lhs => rw [hv]
      apply Finset.sum_subset (Finset.range_mono hMK)
      intro n hn hnM
      have hcomp0 : pbwTensorComp n v = 0 := by
        conv_lhs => rw [hv]
        rw [map_sum]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        exact pbwTensorComp_lof_ne (m := m) (n := n) (by rintro rfl; exact hnM hm) _
      rw [hcomp0, map_zero]
    have hw₁' := hexpand w₁ N₁ (max N₁ N₂) (le_max_left _ _) hw₁
    have hw₂' := hexpand w₂ N₂ (max N₁ N₂) (le_max_right _ _) hw₂
    conv_lhs => rw [hw₁', hw₂']
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← map_add, ← map_add]

private noncomputable def pbwTensorSymSub {k L E : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Ring E] [Algebra k E] {ι : Type*} (b : Module.Basis ι k E)
    (I : Ideal (_root_.UniversalEnvelopingAlgebra k L ⊗[k] E)) (n : ℕ) :
    Submodule k (TauCeti.UniversalEnvelopingAlgebra.PBWGradedPiece k L n ⊗[k] E) :=
  ((I.restrictScalars k).comap (pbwTensorFilt b n).subtype).map (pbwTensorPieceMap b n)

private lemma mem_pbwTensorSymSub_iff {k L E : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Ring E] [Algebra k E] {ι : Type*} (b : Module.Basis ι k E)
    (I : Ideal (_root_.UniversalEnvelopingAlgebra k L ⊗[k] E)) (n : ℕ)
    {y : TauCeti.UniversalEnvelopingAlgebra.PBWGradedPiece k L n ⊗[k] E} :
    y ∈ pbwTensorSymSub b I n ↔
      ∃ a : pbwTensorFilt (L := L) b n,
        (a : _root_.UniversalEnvelopingAlgebra k L ⊗[k] E) ∈ I ∧
          pbwTensorPieceMap b n a = y :=
  Iff.rfl

private noncomputable def pbwTensorSymIdeal {k L E : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Ring E] [Algebra k E] {ι : Type*} (b : Module.Basis ι k E)
    (I : Ideal (_root_.UniversalEnvelopingAlgebra k L ⊗[k] E)) :
    Ideal (TauCeti.UniversalEnvelopingAlgebra.PBWAssociatedGraded k L ⊗[k] E) :=
  Ideal.span { z | ∃ (n : ℕ) (a : pbwTensorFilt (L := L) b n),
    (a : _root_.UniversalEnvelopingAlgebra k L ⊗[k] E) ∈ I ∧
      z = pbwTensorLof n (pbwTensorPieceMap b n a) }

private lemma pbwTensorComp_mem_of_mem_pbwTensorSymIdeal {k L E : Type*} [Field k] [LieRing L]
    [LieAlgebra k L] [Ring E] [Algebra k E] {ι : Type*} (b : Module.Basis ι k E)
    (I : Ideal (_root_.UniversalEnvelopingAlgebra k L ⊗[k] E))
    (z : TauCeti.UniversalEnvelopingAlgebra.PBWAssociatedGraded k L ⊗[k] E)
    (hz : z ∈ pbwTensorSymIdeal b I) (n : ℕ) :
    pbwTensorComp n z ∈ pbwTensorSymSub b I n := by
  let K : Ideal (TauCeti.UniversalEnvelopingAlgebra.PBWAssociatedGraded k L ⊗[k] E) :=
    { carrier := { w | ∀ m, pbwTensorComp m w ∈ pbwTensorSymSub b I m }
      add_mem' := fun hx hy m ↦ by
        rw [map_add]
        exact Submodule.add_mem _ (hx m) (hy m)
      zero_mem' := fun m ↦ by rw [map_zero]; exact Submodule.zero_mem _
      smul_mem' := fun c w hw m ↦ by
        rw [smul_eq_mul]
        obtain ⟨N, hw_eq⟩ := exists_range_sum_pbwTensorLof_comp w
        rw [hw_eq, Finset.mul_sum, map_sum]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        obtain ⟨a, haI, ha_eq⟩ := (mem_pbwTensorSymSub_iff b I j).mp (hw j)
        rw [← ha_eq]
        induction c using TensorProduct.inductionOn with
        | tmul g e =>
          induction g using DirectSum.induction_on with
          | zero => simp
          | of i x =>
            induction x using Submodule.Quotient.induction_on with
            | _ u =>
              have hu_mem : pbwTensorLof i (pbwTensorPieceMap b i
                  ⟨u.1 ⊗ₜ[k] e, tmul_mem_pbwTensorFilt b u.2 e⟩) =
                  DirectSum.of _ i (Submodule.Quotient.mk u) ⊗ₜ[k] e := by
                rw [pbwTensorPieceMap_tmul]
                rfl
              rw [← hu_mem, pbwTensorLof_mul b]
              by_cases hmij : i + j = m
              · subst hmij
                rw [pbwTensorComp_lof_same]
                exact (mem_pbwTensorSymSub_iff b I (i + j)).mpr ⟨_, I.mul_mem_left _ haI, rfl⟩
              · rw [pbwTensorComp_lof_ne hmij]
                exact Submodule.zero_mem _
          | add g₁ g₂ hg₁ hg₂ =>
            rw [TensorProduct.add_tmul, add_mul, map_add]
            exact Submodule.add_mem _ hg₁ hg₂
        | add c₁ c₂ hc₁ hc₂ =>
          rw [add_mul, map_add]
          exact Submodule.add_mem _ hc₁ hc₂ }
  have hle : pbwTensorSymIdeal b I ≤ K := Ideal.span_le.mpr fun w hw ↦ by
    rcases hw with ⟨m, a, haI, rfl⟩
    intro k'
    by_cases hmk : m = k'
    · subst hmk
      rw [pbwTensorComp_lof_same]
      exact (mem_pbwTensorSymSub_iff b I m).mpr ⟨a, haI, rfl⟩
    · rw [pbwTensorComp_lof_ne hmk]; exact Submodule.zero_mem _
  exact hle hz n

private lemma pbwTensorPieceMap_apply_eval {k L E : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Ring E] [Algebra k E] {ι : Type*} (b : Module.Basis ι k E) (n : ℕ)
    (a : pbwTensorFilt (L := L) b n) (i : ι) :
    tensorFinsuppEquiv b (TauCeti.UniversalEnvelopingAlgebra.PBWGradedPiece k L n)
        (pbwTensorPieceMap b n a) i =
      (Submodule.Quotient.mk ⟨tensorFinsuppEquiv b _ a.1 i, a.2 i⟩ :
        TauCeti.UniversalEnvelopingAlgebra.PBWGradedPiece k L n) :=
  congrArg (fun f : ι →₀ _ ↦ f i)
    ((tensorFinsuppEquiv b
      (TauCeti.UniversalEnvelopingAlgebra.PBWGradedPiece k L n)).apply_symm_apply _)

private lemma pbwTensorPieceMap_eq_zero_eval {k L E : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Ring E] [Algebra k E] {ι : Type*} (b : Module.Basis ι k E) (n : ℕ)
    (a : pbwTensorFilt (L := L) b n) (ha : pbwTensorPieceMap b n a = 0) (i : ι) :
    (Submodule.Quotient.mk ⟨tensorFinsuppEquiv b _ a.1 i, a.2 i⟩ :
      TauCeti.UniversalEnvelopingAlgebra.PBWGradedPiece k L n) = 0 := by
  let M := TauCeti.UniversalEnvelopingAlgebra.PBWGradedPiece k L n
  have h := congrArg (fun x ↦ (tensorFinsuppEquiv b M x) i) ha
  rw [pbwTensorPieceMap_apply_eval] at h
  change _ = (tensorFinsuppEquiv b M 0) i at h
  rwa [(tensorFinsuppEquiv b M).map_zero, Finsupp.coe_zero, Pi.zero_apply] at h

private lemma pbwTensorPieceMap_ker_zero {k L E : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Ring E] [Algebra k E] {ι : Type*} (b : Module.Basis ι k E)
    (a : pbwTensorFilt (L := L) b 0) (ha : pbwTensorPieceMap b 0 a = 0) :
    (a : _root_.UniversalEnvelopingAlgebra k L ⊗[k] E) = 0 := by
  apply (tensorFinsuppEquiv b (_root_.UniversalEnvelopingAlgebra k L)).injective
  rw [(tensorFinsuppEquiv b (_root_.UniversalEnvelopingAlgebra k L)).map_zero]
  ext i
  have hi := (TauCeti.Algebra.wordFiltration.gradedPiece_mk_eq_zero_iff _ _).mp
    (pbwTensorPieceMap_eq_zero_eval b 0 a ha i)
  rw [← TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_def,
    TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_zero, Submodule.mem_bot] at hi
  exact hi

private lemma pbwTensorPieceMap_ker_succ {k L E : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Ring E] [Algebra k E] {ι : Type*} (b : Module.Basis ι k E) (m : ℕ)
    (a : pbwTensorFilt (L := L) b (m + 1)) (ha : pbwTensorPieceMap b (m + 1) a = 0) :
    (a : _root_.UniversalEnvelopingAlgebra k L ⊗[k] E) ∈ pbwTensorFilt b m := by
  intro i
  have hi := (TauCeti.Algebra.wordFiltration.gradedPiece_mk_eq_zero_iff _ _).mp
    (pbwTensorPieceMap_eq_zero_eval b (m + 1) a ha i)
  rw [← TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_def,
    TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_succ,
    TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_def] at hi
  exact hi

private lemma pbwTensor_ideal_eq_of_le {k L E : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Ring E] [Algebra k E] {ι : Type*} (b : Module.Basis ι k E)
    {I J : Ideal (_root_.UniversalEnvelopingAlgebra k L ⊗[k] E)}
    (hIJ : I ≤ J) (hsym : pbwTensorSymIdeal b J ≤ pbwTensorSymIdeal b I) : I = J := by
  refine le_antisymm hIJ fun z hzJ ↦ ?_
  obtain ⟨n, hn⟩ := pbwTensorFilt_exhaustive b z
  have hstep : ∀ (n : ℕ) (z : _root_.UniversalEnvelopingAlgebra k L ⊗[k] E),
      z ∈ J → z ∈ pbwTensorFilt b n → z ∈ I := by
    intro n
    induction n with
    | zero =>
      intro z hzJ hzn
      have hcomp := pbwTensorComp_mem_of_mem_pbwTensorSymIdeal b I _
        (hsym (Ideal.subset_span ⟨0, ⟨z, hzn⟩, hzJ, rfl⟩)) 0
      rw [pbwTensorComp_lof_same] at hcomp
      obtain ⟨a, haI, ha_eq⟩ := (mem_pbwTensorSymSub_iff b I 0).mp hcomp
      let d : pbwTensorFilt (L := L) b 0 := a - ⟨z, hzn⟩
      have hsub0 : pbwTensorPieceMap b 0 d = 0 := by
        dsimp only [d]; rw [map_sub, ha_eq, sub_self]
      have hdiff0 : (d : _root_.UniversalEnvelopingAlgebra k L ⊗[k] E) = 0 :=
        pbwTensorPieceMap_ker_zero b d hsub0
      dsimp only [d] at hdiff0
      rw [Submodule.coe_sub, sub_eq_zero] at hdiff0
      change (a : _root_.UniversalEnvelopingAlgebra k L ⊗[k] E) = z at hdiff0
      rwa [← hdiff0]
    | succ m ih =>
      intro z hzJ hzn
      have hcomp := pbwTensorComp_mem_of_mem_pbwTensorSymIdeal b I _
        (hsym (Ideal.subset_span ⟨m + 1, ⟨z, hzn⟩, hzJ, rfl⟩)) (m + 1)
      rw [pbwTensorComp_lof_same] at hcomp
      obtain ⟨a, haI, ha_eq⟩ := (mem_pbwTensorSymSub_iff b I (m + 1)).mp hcomp
      let d : pbwTensorFilt (L := L) b (m + 1) := a - ⟨z, hzn⟩
      have hsub0 : pbwTensorPieceMap b (m + 1) d = 0 := by
        dsimp only [d]; rw [map_sub, ha_eq, sub_self]
      have hdiffm := pbwTensorPieceMap_ker_succ b m d hsub0
      dsimp only [d] at hdiffm
      rw [Submodule.coe_sub] at hdiffm
      have hdiffI := ih ((a : _root_.UniversalEnvelopingAlgebra k L ⊗[k] E) - z)
        (J.sub_mem (hIJ haI) hzJ) hdiffm
      have hzI := I.sub_mem haI hdiffI
      rwa [sub_sub_cancel] at hzI
  exact hstep n z hzJ hn

/-- For any finite-dimensional Lie algebra `L` over a field `k` and any left Noetherian `k`-algebra
`E`, the tensor product `UniversalEnvelopingAlgebra k L ⊗[k] E` is left Noetherian. -/
theorem isNoetherianRing_tensorProduct (k L E : Type*) [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] [Ring E] [Algebra k E] [IsNoetherianRing E] :
    IsNoetherianRing (_root_.UniversalEnvelopingAlgebra k L ⊗[k] E) := by
  classical
  let G := TauCeti.UniversalEnvelopingAlgebra.PBWAssociatedGraded k L
  have _ : IsNoetherianRing (G ⊗[k] E) := isNoetherianRing_pbwAssociatedGraded_tensorProduct k L E
  let b := Module.Basis.ofVectorSpace k E
  rw [isNoetherianRing_iff, ← monotone_stabilizes_iff_noetherian]
  intro c
  have hmono_sym : Monotone (fun n ↦ pbwTensorSymIdeal b (c n)) := fun i j hij ↦
    Ideal.span_mono fun _ ⟨n, a, ha, hz⟩ ↦ ⟨n, a, c.monotone hij ha, hz⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr
    (isNoetherianRing_iff.mp ‹IsNoetherianRing (G ⊗[k] E)›)
    ⟨fun n ↦ pbwTensorSymIdeal b (c n), hmono_sym⟩
  exact ⟨N, fun m hm ↦ pbwTensor_ideal_eq_of_le b (c.monotone hm) (le_of_eq (hN m hm).symm)⟩

/-- For any finite-dimensional Lie algebra `L` over a field `k`, the enveloping algebra
`Q(U(L)) ⊗[k] Q(U(L))ᵐᵒᵖ` is left Noetherian. -/
theorem isNoetherianRing_enveloping_goldieQuotient (k L : Type*) [Field k] [LieRing L]
    [LieAlgebra k L] [FiniteDimensional k L]
    [OreLocalization.OreSet (_root_.UniversalEnvelopingAlgebra k L)⁰] :
    IsNoetherianRing (GoldieQuotient (_root_.UniversalEnvelopingAlgebra k L) ⊗[k]
      (GoldieQuotient (_root_.UniversalEnvelopingAlgebra k L))ᵐᵒᵖ) := by
  have _ : IsNoetherianRing (_root_.UniversalEnvelopingAlgebra k L ⊗[k]
      (GoldieQuotient (_root_.UniversalEnvelopingAlgebra k L))ᵐᵒᵖ) :=
    isNoetherianRing_tensorProduct k L (GoldieQuotient (_root_.UniversalEnvelopingAlgebra k L))ᵐᵒᵖ
  exact GoldieQuotient.isNoetherianRing_enveloping_of_tensorProduct

end TensorProductNoetherian

end UniversalEnvelopingAlgebra

/-! ### 3. Goldie extensions of automorphisms, skew derivations, and Ore extensions -/

namespace GoldieQuotient

section Extensions

variable {k R : Type*} [CommRing k] [Ring R] [Algebra k R]

private lemma ringHom_ext {T : Type*} [Ring T] [OreLocalization.OreSet R⁰]
    {f g : GoldieQuotient R →+* T}
    (h : ∀ r : R, f (OreLocalization.numeratorRingHom r) =
      g (OreLocalization.numeratorRingHom r)) : f = g := by
  ext q
  refine OreLocalization.ind (fun a s ↦ ?_) q
  have hsf : IsUnit (f (OreLocalization.numeratorRingHom (s : R))) :=
    (GoldieQuotient.isLeftOreLocalization_numeratorRingHom.isUnit s).map f
  have h1 : f (OreLocalization.numeratorRingHom (s : R)) * f (a /ₒ s) =
      f (OreLocalization.numeratorRingHom (s : R)) * g (a /ₒ s) := by
    calc f (OreLocalization.numeratorRingHom (s : R)) * f (a /ₒ s)
        = f (OreLocalization.numeratorRingHom (s : R) * (a /ₒ s)) := (map_mul _ _ _).symm
      _ = f (OreLocalization.numeratorRingHom a) := by
          rw [GoldieQuotient.numeratorRingHom_mul_oreDiv]
      _ = g (OreLocalization.numeratorRingHom a) := h a
      _ = g (OreLocalization.numeratorRingHom (s : R) * (a /ₒ s)) := by
          rw [GoldieQuotient.numeratorRingHom_mul_oreDiv]
      _ = g (OreLocalization.numeratorRingHom (s : R)) * g (a /ₒ s) := map_mul _ _ _
      _ = f (OreLocalization.numeratorRingHom (s : R)) * g (a /ₒ s) := by rw [h (s : R)]
  exact hsf.mul_left_cancel h1

private lemma algHom_ext {T : Type*} [Ring T] [Algebra k T] [OreLocalization.OreSet R⁰]
    {f g : GoldieQuotient R →ₐ[k] T}
    (h : ∀ r : R, f (numeratorAlgHom (k := k) r) = g (numeratorAlgHom (k := k) r)) : f = g :=
  AlgHom.toRingHom_injective (ringHom_ext h)

private lemma mem_nonZeroDivisors_map_algEquiv (e : R ≃ₐ[k] R) {s : R} (hs : s ∈ R⁰) :
    e s ∈ R⁰ := by
  rw [mem_nonZeroDivisors_iff] at hs ⊢
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · have h' := congr_arg e.symm ha
    rw [map_mul, map_zero, e.symm_apply_apply] at h'
    simpa using congr_arg e (hs.1 (e.symm a) h')
  · have h' := congr_arg e.symm ha
    rw [map_mul, map_zero, e.symm_apply_apply] at h'
    simpa using congr_arg e (hs.2 (e.symm a) h')

private def algHomOfAlgEquivUHom [OreLocalization.OreSet R⁰] (e : R ≃ₐ[k] R) :
    R⁰ →* (GoldieQuotient R)ˣ where
  toFun s := (GoldieQuotient.isLeftOreLocalization_numeratorRingHom.isUnit
    ⟨e s, mem_nonZeroDivisors_map_algEquiv e s.2⟩).unit
  map_one' := Units.ext <| by
    rw [IsUnit.unit_spec]
    change OreLocalization.numeratorRingHom (e 1) = 1
    rw [map_one, map_one]
  map_mul' s₁ s₂ := Units.ext <| by
    simp only [IsUnit.unit_spec, Submonoid.coe_mul, map_mul, Units.val_mul]

private lemma algHomOfAlgEquivUHom_val [OreLocalization.OreSet R⁰] (e : R ≃ₐ[k] R) (s : R⁰) :
    ((algHomOfAlgEquivUHom (k := k) e s : (GoldieQuotient R)ˣ) : GoldieQuotient R) =
      (OreLocalization.numeratorRingHom.comp e.toAlgHom.toRingHom) (s : R) :=
  (GoldieQuotient.isLeftOreLocalization_numeratorRingHom.isUnit
    ⟨e s, mem_nonZeroDivisors_map_algEquiv e s.2⟩).unit_spec

private def algHomOfAlgEquivRingHom [OreLocalization.OreSet R⁰] (e : R ≃ₐ[k] R) :
    GoldieQuotient R →+* GoldieQuotient R :=
  OreLocalization.universalHom (OreLocalization.numeratorRingHom.comp e.toAlgHom.toRingHom)
    (algHomOfAlgEquivUHom e) fun s ↦ (algHomOfAlgEquivUHom_val e s).symm

private def algHomOfAlgEquiv [OreLocalization.OreSet R⁰] (e : R ≃ₐ[k] R) :
    GoldieQuotient R →ₐ[k] GoldieQuotient R :=
  { algHomOfAlgEquivRingHom e with
    commutes' := fun c ↦ by
      change algHomOfAlgEquivRingHom e (OreLocalization.numeratorHom (algebraMap k R c)) = _
      rw [algHomOfAlgEquivRingHom, OreLocalization.universalHom_commutes]
      change OreLocalization.numeratorRingHom (e (algebraMap k R c)) = _
      rw [e.commutes]; rfl }

private theorem algHomOfAlgEquiv_numeratorAlgHom [OreLocalization.OreSet R⁰]
    (e : R ≃ₐ[k] R) (r : R) :
    algHomOfAlgEquiv e (numeratorAlgHom (k := k) r) = numeratorAlgHom (k := k) (e r) := by
  change algHomOfAlgEquivRingHom e (OreLocalization.numeratorHom r) = _
  rw [algHomOfAlgEquivRingHom, OreLocalization.universalHom_commutes]
  rfl

/-- Extend a `k`-algebra automorphism `eτ : R ≃ₐ[k] R` of a left Ore ring to a `k`-algebra
automorphism of `GoldieQuotient R`. -/
def algEquivOfAlgEquiv [OreLocalization.OreSet R⁰] (eτ : R ≃ₐ[k] R) :
    GoldieQuotient R ≃ₐ[k] GoldieQuotient R :=
  AlgEquiv.ofAlgHom (algHomOfAlgEquiv eτ) (algHomOfAlgEquiv eτ.symm)
    (algHom_ext (k := k) fun r ↦ by
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply,
        algHomOfAlgEquiv_numeratorAlgHom, AlgEquiv.apply_symm_apply])
    (algHom_ext (k := k) fun r ↦ by
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply,
        algHomOfAlgEquiv_numeratorAlgHom, AlgEquiv.symm_apply_apply])

private theorem algEquivOfAlgEquiv_numeratorAlgHom_aux [OreLocalization.OreSet R⁰]
    (eτ : R ≃ₐ[k] R) (r : R) :
    algEquivOfAlgEquiv eτ (numeratorAlgHom (k := k) r) = numeratorAlgHom (k := k) (eτ r) :=
  algHomOfAlgEquiv_numeratorAlgHom eτ r

@[simp, grind =]
theorem algEquivOfAlgEquiv_numeratorAlgHom [OreLocalization.OreSet R⁰] (eτ : R ≃ₐ[k] R)
    (r : R) :
    algEquivOfAlgEquiv eτ (numeratorAlgHom (k := k) r) = numeratorAlgHom (k := k) (eτ r) :=
  algEquivOfAlgEquiv_numeratorAlgHom_aux eτ r

private theorem algEquivOfAlgEquiv_symm_numeratorAlgHom_aux [OreLocalization.OreSet R⁰]
    (eτ : R ≃ₐ[k] R) (r : R) :
    (algEquivOfAlgEquiv eτ).symm (numeratorAlgHom (k := k) r) =
      numeratorAlgHom (k := k) (eτ.symm r) :=
  algHomOfAlgEquiv_numeratorAlgHom eτ.symm r

@[simp, grind =]
theorem algEquivOfAlgEquiv_symm_numeratorAlgHom [OreLocalization.OreSet R⁰] (eτ : R ≃ₐ[k] R)
    (r : R) :
    (algEquivOfAlgEquiv eτ).symm (numeratorAlgHom (k := k) r) =
      numeratorAlgHom (k := k) (eτ.symm r) :=
  algEquivOfAlgEquiv_symm_numeratorAlgHom_aux eτ r

section DerivExtension

variable [IsDomain R] [OreLocalization.OreSet R⁰]

private def derivMatPhi0 (eσ : R ≃ₐ[k] R) (δ : TauCeti.SigmaDerivation eσ.toAlgHom) :
    R →ₐ[k] Matrix (Fin 2) (Fin 2) (GoldieQuotient R) :=
  let ι := numeratorAlgHom (k := k) (R := R)
  { toFun := fun r ↦ Matrix.of ![![ι (eσ r), ι (δ r)], ![0, ι r]]
    map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
    map_mul' := fun a b ↦ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, δ.leibniz]
    map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
    map_add' := fun a b ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp
    commutes' := fun c ↦ by
      have hc0 : δ (algebraMap k R c) = 0 := by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, δ.map_one, smul_zero]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ι, Matrix.algebraMap_matrix_apply, eσ.commutes, hc0] }

private def derivMatInv (eσ : R ≃ₐ[k] R) (δ : TauCeti.SigmaDerivation eσ.toAlgHom) (s : R⁰) :
    Matrix (Fin 2) (Fin 2) (GoldieQuotient R) :=
  let ι := numeratorAlgHom (k := k) (R := R)
  Matrix.of ![![(ι (eσ s))⁻¹, -(ι (eσ s))⁻¹ * ι (δ s) * (ι s)⁻¹], ![0, (ι s)⁻¹]]

private def derivMatUHom (eσ : R ≃ₐ[k] R) (δ : TauCeti.SigmaDerivation eσ.toAlgHom) :
    R⁰ →* (Matrix (Fin 2) (Fin 2) (GoldieQuotient R))ˣ :=
  let Φ₀ := derivMatPhi0 (k := k) eσ δ
  let invM := derivMatInv (k := k) eσ δ
  have h_unit : ∀ s : R⁰, Φ₀ s * invM s = 1 ∧ invM s * Φ₀ s = 1 := fun s ↦ by
    have hs1 : numeratorAlgHom (k := k) (eσ s.1) ≠ 0 := fun h0 ↦
      nonZeroDivisors.coe_ne_zero s
        (eσ.injective (numeratorAlgHom_injective (by rw [h0, map_zero, map_zero])))
    have hs2 : numeratorAlgHom (k := k) s.1 ≠ 0 := fun h0 ↦
      nonZeroDivisors.coe_ne_zero s (numeratorAlgHom_injective (by rw [h0, map_zero]))
    refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩ <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;>
          simp [Φ₀, derivMatPhi0, invM, derivMatInv, ← mul_assoc, hs1, hs2]
  { toFun := fun s ↦ ⟨Φ₀ s, invM s, (h_unit s).1, (h_unit s).2⟩
    map_one' := Units.ext (map_one Φ₀)
    map_mul' := fun s t ↦ Units.ext (map_mul Φ₀ s.1 t.1) }

private lemma derivMatUHom_val (eσ : R ≃ₐ[k] R) (δ : TauCeti.SigmaDerivation eσ.toAlgHom)
    (s : R⁰) :
    ((derivMatUHom (k := k) eσ δ s :
      (Matrix (Fin 2) (Fin 2) (GoldieQuotient R))ˣ) :
        Matrix (Fin 2) (Fin 2) (GoldieQuotient R)) =
      derivMatPhi0 (k := k) eσ δ s := rfl

private def derivMatRingHom (eσ : R ≃ₐ[k] R) (δ : TauCeti.SigmaDerivation eσ.toAlgHom) :
    GoldieQuotient R →+* Matrix (Fin 2) (Fin 2) (GoldieQuotient R) :=
  OreLocalization.universalHom (derivMatPhi0 (k := k) eσ δ).toRingHom
    (derivMatUHom (k := k) eσ δ) fun s ↦ (derivMatUHom_val (k := k) eσ δ s).symm

private def derivMatAlgHom (eσ : R ≃ₐ[k] R) (δ : TauCeti.SigmaDerivation eσ.toAlgHom) :
    GoldieQuotient R →ₐ[k] Matrix (Fin 2) (Fin 2) (GoldieQuotient R) :=
  { derivMatRingHom eσ δ with
    commutes' := fun c ↦ by
      change derivMatRingHom eσ δ (OreLocalization.numeratorHom (algebraMap k R c)) = _
      rw [derivMatRingHom, OreLocalization.universalHom_commutes]
      exact (derivMatPhi0 (k := k) eσ δ).commutes c }

private lemma derivMatAlgHom_apply_oreDiv (eσ : R ≃ₐ[k] R)
    (δ : TauCeti.SigmaDerivation eσ.toAlgHom) (r : R) (s : R⁰) :
    derivMatAlgHom eσ δ (r /ₒ s) =
      ((derivMatUHom (k := k) eσ δ s)⁻¹ : (Matrix (Fin 2) (Fin 2) (GoldieQuotient R))ˣ) *
        derivMatPhi0 (k := k) eσ δ r := by
  change derivMatRingHom eσ δ (r /ₒ s) = _
  rw [derivMatRingHom, OreLocalization.universalHom_apply]
  rfl

private lemma derivMatAlgHom_diag (eσ : R ≃ₐ[k] R) (δ : TauCeti.SigmaDerivation eσ.toAlgHom)
    (q : GoldieQuotient R) :
    derivMatAlgHom eσ δ q 0 0 = (algEquivOfAlgEquiv eσ).toAlgHom q ∧
      derivMatAlgHom eσ δ q 1 1 = q := by
  have htri : ∀ z : GoldieQuotient R, derivMatAlgHom eσ δ z 1 0 = 0 := by
    intro z
    refine OreLocalization.ind (fun r u ↦ ?_) z
    rw [derivMatAlgHom_apply_oreDiv, Matrix.mul_apply, Fin.sum_univ_two]
    simp [derivMatUHom, derivMatInv, derivMatPhi0]
  let f₀ : GoldieQuotient R →ₐ[k] GoldieQuotient R :=
    { toFun := fun x ↦ derivMatAlgHom eσ δ x 0 0
      map_one' := by simp
      map_mul' := fun x y ↦ by
        rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, htri y, mul_zero, add_zero]
      map_zero' := by simp
      map_add' := fun x y ↦ by simp
      commutes' := fun c ↦ by rw [AlgHom.commutes]; simp [Matrix.algebraMap_matrix_apply] }
  let f₁ : GoldieQuotient R →ₐ[k] GoldieQuotient R :=
    { toFun := fun x ↦ derivMatAlgHom eσ δ x 1 1
      map_one' := by simp
      map_mul' := fun x y ↦ by
        rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, htri x, zero_mul, zero_add]
      map_zero' := by simp
      map_add' := fun x y ↦ by simp
      commutes' := fun c ↦ by rw [AlgHom.commutes]; simp [Matrix.algebraMap_matrix_apply] }
  have hf₀ : f₀ = (algEquivOfAlgEquiv eσ).toAlgHom := algHom_ext (k := k) fun r ↦ by
    change derivMatAlgHom eσ δ (r /ₒ 1) 0 0 = algEquivOfAlgEquiv eσ (numeratorAlgHom (k := k) r)
    rw [derivMatAlgHom_apply_oreDiv, map_one, inv_one, Units.val_one, one_mul]
    change numeratorAlgHom (k := k) (eσ r) = algEquivOfAlgEquiv eσ (numeratorAlgHom (k := k) r)
    exact (algEquivOfAlgEquiv_numeratorAlgHom (k := k) eσ r).symm
  have hf₁ : f₁ = AlgHom.id k (GoldieQuotient R) := algHom_ext (k := k) fun r ↦ by
    change derivMatAlgHom eσ δ (r /ₒ 1) 1 1 = numeratorAlgHom (k := k) r
    rw [derivMatAlgHom_apply_oreDiv, map_one, inv_one, Units.val_one, one_mul]
    rfl
  exact ⟨AlgHom.congr_fun hf₀ q, AlgHom.congr_fun hf₁ q⟩

/-- Canonical extension of a `eσ`-derivation `δ` on a left Ore domain `R` to an
`(algEquivOfAlgEquiv eσ)`-derivation on `GoldieQuotient R`, constructed via `2 × 2`
upper-triangular matrices. -/
def sigmaDerivationOfSigmaDerivation (eσ : R ≃ₐ[k] R)
    (δ : TauCeti.SigmaDerivation eσ.toAlgHom) :
    TauCeti.SigmaDerivation (algEquivOfAlgEquiv eσ).toAlgHom :=
  TauCeti.SigmaDerivation.ofMatrix (derivMatAlgHom eσ δ)
    (fun q ↦ (derivMatAlgHom_diag eσ δ q).1)
    (fun q ↦ (derivMatAlgHom_diag eσ δ q).2)

private theorem sigmaDerivationOfSigmaDerivation_numeratorAlgHom_aux (eσ : R ≃ₐ[k] R)
    (δ : TauCeti.SigmaDerivation eσ.toAlgHom) (r : R) :
    sigmaDerivationOfSigmaDerivation eσ δ (numeratorAlgHom (k := k) r) =
      numeratorAlgHom (k := k) (δ r) := by
  rw [sigmaDerivationOfSigmaDerivation, TauCeti.SigmaDerivation.ofMatrix_apply]
  change derivMatAlgHom eσ δ (r /ₒ 1) 0 1 = _
  rw [derivMatAlgHom_apply_oreDiv, map_one, inv_one, Units.val_one, one_mul]
  rfl

@[simp, grind =]
theorem sigmaDerivationOfSigmaDerivation_numeratorAlgHom (eσ : R ≃ₐ[k] R)
    (δ : TauCeti.SigmaDerivation eσ.toAlgHom) (r : R) :
    sigmaDerivationOfSigmaDerivation eσ δ (numeratorAlgHom (k := k) r) =
      numeratorAlgHom (k := k) (δ r) :=
  sigmaDerivationOfSigmaDerivation_numeratorAlgHom_aux eσ δ r

end DerivExtension

section OreExtensionLocalization

variable [IsDomain R] [OreLocalization.OreSet R⁰]

private lemma exists_clear_left_denom_oreExtension (eσ : R ≃ₐ[k] R)
    (δ : TauCeti.SigmaDerivation eσ.toAlgHom) {ι : Type*} [Finite ι]
    (F : ι → TauCeti.OreExtension (algEquivOfAlgEquiv eσ).toAlgHom
      (sigmaDerivationOfSigmaDerivation eσ δ)) :
    ∃ (u : R⁰) (G : ι → TauCeti.OreExtension eσ.toAlgHom δ),
      ∀ i, TauCeti.OreExtension.C (numeratorAlgHom (k := k) u.1) * F i =
        TauCeti.OreExtension.mapAlgHom (numeratorAlgHom (k := k))
          (fun a ↦ by
            change numeratorAlgHom (k := k) (eσ a) =
              algEquivOfAlgEquiv eσ (numeratorAlgHom (k := k) a)
            exact (algEquivOfAlgEquiv_numeratorAlgHom eσ a).symm)
          (fun a ↦ (sigmaDerivationOfSigmaDerivation_numeratorAlgHom eσ δ a).symm)
          (G i) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  let N := (Finset.univ.sup fun i ↦ (F i).natDegree) + 1
  obtain ⟨u, c, huc⟩ :=
    GoldieQuotient.isLeftOreLocalization_numeratorRingHom.exists_common_left_denom_finset
      Finset.univ (fun im : ι × Fin N ↦ TauCeti.OreExtension.coeff (F im.1) im.2.1)
  refine ⟨u, fun i ↦ ∑ m : Fin N, TauCeti.OreExtension.monomial m.1 (c (i, m)), fun i ↦ ?_⟩
  refine TauCeti.OreExtension.ext fun n ↦ ?_
  rw [TauCeti.OreExtension.coeff_C_mul, map_sum, TauCeti.OreExtension.finsetSum_coeff]
  by_cases hn : n < N
  · rw [Finset.sum_eq_single ⟨n, hn⟩ (fun m _ hm ↦ by
        rw [TauCeti.OreExtension.mapAlgHom_monomial, TauCeti.OreExtension.coeff_monomial]
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hm)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [TauCeti.OreExtension.mapAlgHom_monomial, TauCeti.OreExtension.coeff_monomial]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact huc (i, ⟨n, hn⟩) (Finset.mem_univ _)
  · have hlt : (F i).natDegree < n := by
      have := Finset.le_sup (f := fun j ↦ (F j).natDegree) (Finset.mem_univ i)
      omega
    rw [TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hlt, mul_zero,
      Finset.sum_eq_zero fun m _ ↦ by
        rw [TauCeti.OreExtension.mapAlgHom_monomial, TauCeti.OreExtension.coeff_monomial]
        exact ite_eq_right_iff.mpr fun _ ↦ by omega]

/-- Canonical `k`-algebra equivalence `GoldieQuotient (OreExtension eσ.toAlgHom δ) ≃ₐ[k]
GoldieQuotient (OreExtension (algEquivOfAlgEquiv eσ).toAlgHom
(sigmaDerivationOfSigmaDerivation eσ δ))`. -/
def oreExtensionAlgEquiv (eσ : R ≃ₐ[k] R) (δ : TauCeti.SigmaDerivation eσ.toAlgHom)
    [OreLocalization.OreSet (TauCeti.OreExtension eσ.toAlgHom δ)⁰]
    [OreLocalization.OreSet (TauCeti.OreExtension (algEquivOfAlgEquiv eσ).toAlgHom
      (sigmaDerivationOfSigmaDerivation eσ δ))⁰] :
    GoldieQuotient (TauCeti.OreExtension eσ.toAlgHom δ) ≃ₐ[k]
      GoldieQuotient (TauCeti.OreExtension (algEquivOfAlgEquiv eσ).toAlgHom
        (sigmaDerivationOfSigmaDerivation eσ δ)) := by
  classical
  let O := TauCeti.OreExtension eσ.toAlgHom δ
  let OQ := TauCeti.OreExtension (algEquivOfAlgEquiv eσ).toAlgHom
    (sigmaDerivationOfSigmaDerivation eσ δ)
  let _ : IsDomain O := TauCeti.OreExtension.isDomain eσ.injective
  let _ : IsDomain OQ := TauCeti.OreExtension.isDomain (algEquivOfAlgEquiv eσ).injective
  have hσ_comm : ∀ a : R, numeratorAlgHom (k := k) (eσ.toAlgHom a) =
      (algEquivOfAlgEquiv eσ).toAlgHom (numeratorAlgHom (k := k) a) :=
    fun a ↦ (algEquivOfAlgEquiv_numeratorAlgHom eσ a).symm
  let η : O →ₐ[k] OQ := TauCeti.OreExtension.mapAlgHom (numeratorAlgHom (k := k))
    hσ_comm (fun a ↦ (sigmaDerivationOfSigmaDerivation_numeratorAlgHom eσ δ a).symm)
  have hη_coeff : ∀ P : O, ∀ n : ℕ, TauCeti.OreExtension.coeff (η P) n =
      numeratorAlgHom (k := k) (TauCeti.OreExtension.coeff P n) := fun P n ↦ by
    induction P using TauCeti.OreExtension.induction_on with
    | zero => simp
    | add m a P _ _ ih =>
      dsimp only [η]
      rw [map_add, TauCeti.OreExtension.coeff_add, TauCeti.OreExtension.coeff_add, ih,
        TauCeti.OreExtension.mapAlgHom_monomial, TauCeti.OreExtension.coeff_monomial,
        TauCeti.OreExtension.coeff_monomial]
      split_ifs <;> simp
  have hη_inj : Function.Injective η := fun P Q hPQ ↦ TauCeti.OreExtension.ext fun n ↦
    numeratorAlgHom_injective (by rw [← hη_coeff P n, ← hη_coeff Q n, hPQ])
  let j : O →+* GoldieQuotient OQ := OreLocalization.numeratorRingHom.comp η.toRingHom
  have hj_inj : Function.Injective j := GoldieQuotient.numeratorRingHom_injective.comp hη_inj
  have hj_ore : OreLocalization.IsLeftOreLocalization O⁰ j := by
    refine OreLocalization.isLeftOreLocalization_iff.mpr ⟨hj_inj, fun s ↦ IsUnit.mk0 _
      ((map_ne_zero_iff j hj_inj).mpr (nonZeroDivisors.coe_ne_zero s)), fun q ↦ ?_⟩
    refine OreLocalization.ind (fun F G ↦ ?_) q
    obtain ⟨u, H, hH⟩ := exists_clear_left_denom_oreExtension eσ δ (Bool.rec F (G : OQ))
    have hu_ne : (TauCeti.OreExtension.C (numeratorAlgHom (k := k) u.1) : OQ) ≠ 0 := fun h0 ↦
      nonZeroDivisors.coe_ne_zero u (numeratorAlgHom_injective (k := k) (R := R) <| by
        simpa [TauCeti.OreExtension.coeff_C] using
          congr_arg (fun x ↦ TauCeti.OreExtension.coeff x 0) h0)
    have hG₀_ne : H true ≠ 0 := fun h0 ↦ by
      have hHt := hH true; rw [h0, map_zero] at hHt
      exact mul_ne_zero hu_ne (nonZeroDivisors.coe_ne_zero G) hHt
    refine ⟨H false, ⟨H true, mem_nonZeroDivisors_of_ne_zero hG₀_ne⟩, ?_⟩
    change OreLocalization.numeratorRingHom (η (H true)) * (F /ₒ G) =
      OreLocalization.numeratorRingHom (η (H false))
    rw [← hH true, ← hH false, map_mul, map_mul, mul_assoc,
      GoldieQuotient.numeratorRingHom_mul_oreDiv]
  exact AlgEquiv.ofRingEquiv (f := hj_ore.ringEquiv) fun c ↦ by
    change hj_ore.ringEquiv (OreLocalization.numeratorRingHom (algebraMap k O c)) = _
    rw [hj_ore.ringEquiv_numeratorRingHom]; change OreLocalization.numeratorRingHom (η _) = _
    rw [η.commutes]; rfl

end OreExtensionLocalization
end Extensions
end GoldieQuotient

/-! ### 4. Codimension-one Lie ideals and enveloping Ore extensions -/

namespace UniversalEnvelopingAlgebra
section CodimOneIdeal
attribute [local instance 100] LieRing.ofAssociativeRing

/-- If `H` is a Lie ideal of codimension `1` in a Lie algebra `L` over a field `k`, then `U(L)`
is isomorphic as a `k`-algebra to a differential Ore extension `U(H)[X; id, δ]` for a suitable
`k`-linear derivation `δ` of `U(H)`. -/
theorem exists_oreExtension_equiv_of_codimOne {k L : Type*} [Field k] [LieRing L]
    [LieAlgebra k L] (H : LieIdeal k L)
    (hdim : Module.finrank k (L ⧸ H.toSubmodule) = 1) :
    ∃ δ : TauCeti.SigmaDerivation (AlgHom.id k (_root_.UniversalEnvelopingAlgebra k H)),
      Nonempty (_root_.UniversalEnvelopingAlgebra k L ≃ₐ[k]
        TauCeti.OreExtension (AlgHom.id k (_root_.UniversalEnvelopingAlgebra k H)) δ) := by
  classical
  obtain ⟨q₀, hq₀_ne, hq₀_span⟩ := finrank_eq_one_iff'.mp hdim
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ q₀
  let spanMap : k →ₗ[k] (L ⧸ H.toSubmodule) := LinearMap.toSpanSingleton k _ q₀
  have hspan_bij : Function.Bijective spanMap := ⟨fun c₁ c₂ hc ↦ sub_eq_zero.mp
    ((smul_eq_zero.mp (by simpa [spanMap, sub_smul, sub_eq_zero] using hc)).resolve_right hq₀_ne),
    hq₀_span⟩
  let qEquiv : k ≃ₗ[k] (L ⧸ H.toSubmodule) := LinearEquiv.ofBijective spanMap hspan_bij
  let coord : L →ₗ[k] k := qEquiv.symm.toLinearMap.comp H.toSubmodule.mkQ
  have hcoord_y : coord y = 1 := by
    change qEquiv.symm (Submodule.Quotient.mk y) = 1
    rw [hy]; exact qEquiv.symm_apply_eq.mpr (by simp [qEquiv, spanMap])
  have hcoord_mem : ∀ x ∈ H, coord x = 0 := fun x hx ↦ by
    change qEquiv.symm (Submodule.Quotient.mk x) = 0
    rw [(Submodule.Quotient.mk_eq_zero _).mpr hx, map_zero]
  have hsub_mem : ∀ x : L, x - coord x • y ∈ H := fun x ↦ by
    have hsub : x - coord x • y ∈ H.toSubmodule := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change H.toSubmodule.mkQ (x - coord x • y) = 0
      rw [map_sub, map_smul, show H.toSubmodule.mkQ x = qEquiv (coord x) by simp [coord],
        show H.toSubmodule.mkQ y = q₀ from hy]
      change coord x • q₀ - coord x • q₀ = 0; exact sub_self _
    exact hsub
  let hPart : L →ₗ[k] H :=
    { toFun := fun x ↦ ⟨x - coord x • y, hsub_mem x⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext (by simp [add_smul]; abel)
      map_smul' := fun c x ↦ Subtype.ext (by simp [smul_sub, smul_smul]) }
  have hx_eq : ∀ x : L, (hPart x : L) + coord x • y = x := fun x ↦ sub_add_cancel _ _
  have hhPart_mem : ∀ (h : H), hPart h = h := fun h ↦ Subtype.ext (by
    change (h : L) - coord h • y = h; rw [hcoord_mem h h.2, zero_smul, sub_zero])
  have hhPart_y : hPart y = 0 := Subtype.ext (by
    change y - coord y • y = 0; rw [hcoord_y, one_smul, sub_self])
  let D : LieDerivation k H H :=
    { toFun := fun x ↦ ⟨⁅y, (x : L)⁆, H.lie_mem x.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (lie_add y _ _)
      map_smul' := fun c _ ↦ Subtype.ext (lie_smul c y _)
      leibniz' := fun x₁ x₂ ↦ Subtype.ext (by
        change ⁅y, ⁅(x₁ : L), (x₂ : L)⁆⁆ =
          ⁅(x₁ : L), ⁅y, (x₂ : L)⁆⁆ - ⁅(x₂ : L), ⁅y, (x₁ : L)⁆⁆
        rw [leibniz_lie, ← lie_skew (x₂ : L) ⁅y, (x₁ : L)⁆, sub_neg_eq_add]; abel) }
  let δAlg : TauCeti.derivationLieAlgebra k (_root_.UniversalEnvelopingAlgebra k H) :=
    TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation k H D
  let δ : TauCeti.SigmaDerivation (AlgHom.id k (_root_.UniversalEnvelopingAlgebra k H)) :=
    { toLinearMap := (δAlg : Module.End k (_root_.UniversalEnvelopingAlgebra k H))
      map_one' := TauCeti.derivationLieAlgebra.apply_one_eq_zero δAlg
      leibniz' := fun a b ↦ by
        simp only [AlgHom.id_apply]; rw [TauCeti.derivationLieAlgebra.leibniz δAlg a b, add_comm] }
  have hδ_ι : ∀ h : H, δ (_root_.UniversalEnvelopingAlgebra.ι k h) =
      _root_.UniversalEnvelopingAlgebra.ι k (D h) := fun h ↦
    TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_ι k H D h
  refine ⟨δ, ⟨?_⟩⟩
  let UH := _root_.UniversalEnvelopingAlgebra k H
  let UL := _root_.UniversalEnvelopingAlgebra k L
  let O := TauCeti.OreExtension (AlgHom.id k UH) δ
  have hX : ∀ a : UH, (TauCeti.OreExtension.X : O) * TauCeti.OreExtension.C a =
      TauCeti.OreExtension.C a * TauCeti.OreExtension.X + TauCeti.OreExtension.C (δ a) :=
    fun a ↦ by rw [TauCeti.OreExtension.X_mul_C, AlgHom.id_apply]
  let fwdLie : L →ₗ⁅k⁆ O :=
    { toFun := fun x ↦
        TauCeti.OreExtension.C (_root_.UniversalEnvelopingAlgebra.ι k (hPart x)) +
          coord x • TauCeti.OreExtension.X
      map_add' := fun x₁ x₂ ↦ by simp only [map_add, add_smul]; abel
      map_smul' := fun c x ↦ by simp [smul_add, smul_smul]
      map_lie' := fun {x₁ x₂} ↦ by
        have hlie_mem : ⁅x₁, x₂⁆ ∈ H := by
          rw [← hx_eq x₁, ← hx_eq x₂, add_lie, lie_add, lie_add, smul_lie, lie_smul, lie_smul,
            smul_lie, lie_self, smul_zero, smul_zero, add_zero]
          have h1 : ⁅(hPart x₁ : L), y⁆ ∈ H := by
            rw [← lie_skew]; exact H.neg_mem (H.lie_mem (hPart x₁).2)
          exact H.add_mem (H.add_mem (H.lie_mem (hPart x₂).2) (H.smul_mem _ h1))
            (H.smul_mem _ (H.lie_mem (hPart x₂).2))
        have hcoord_lie : coord ⁅x₁, x₂⁆ = 0 := hcoord_mem _ hlie_mem
        have hhPart_lie : hPart ⁅x₁, x₂⁆ =
            ⁅hPart x₁, hPart x₂⁆ + coord x₁ • D (hPart x₂) - coord x₂ • D (hPart x₁) := by
          apply Subtype.ext
          change ⁅x₁, x₂⁆ - coord ⁅x₁, x₂⁆ • y =
            ⁅(hPart x₁ : L), (hPart x₂ : L)⁆ + coord x₁ • ⁅y, (hPart x₂ : L)⁆ -
              coord x₂ • ⁅y, (hPart x₁ : L)⁆
          rw [hcoord_lie, zero_smul, sub_zero]
          conv_lhs => rw [← hx_eq x₁, ← hx_eq x₂]
          rw [add_lie, lie_add, lie_add, smul_lie, lie_smul, lie_smul, smul_lie, lie_self,
            smul_zero, smul_zero, add_zero, ← lie_skew (hPart x₁ : L) y, smul_neg, sub_eq_add_neg]
          abel
        change TauCeti.OreExtension.C (_root_.UniversalEnvelopingAlgebra.ι k (hPart ⁅x₁, x₂⁆)) +
            coord ⁅x₁, x₂⁆ • TauCeti.OreExtension.X =
          (TauCeti.OreExtension.C (_root_.UniversalEnvelopingAlgebra.ι k (hPart x₁)) +
              coord x₁ • TauCeti.OreExtension.X) *
            (TauCeti.OreExtension.C (_root_.UniversalEnvelopingAlgebra.ι k (hPart x₂)) +
              coord x₂ • TauCeti.OreExtension.X) -
            (TauCeti.OreExtension.C (_root_.UniversalEnvelopingAlgebra.ι k (hPart x₂)) +
              coord x₂ • TauCeti.OreExtension.X) *
            (TauCeti.OreExtension.C (_root_.UniversalEnvelopingAlgebra.ι k (hPart x₁)) +
              coord x₁ • TauCeti.OreExtension.X)
        rw [hcoord_lie, zero_smul, add_zero, hhPart_lie, map_sub, map_add, map_smul, map_smul,
          LieHom.map_lie, LieRing.of_associative_ring_bracket, ← hδ_ι, ← hδ_ι, map_sub, map_add,
          map_smul, map_smul, ← TauCeti.OreExtension.CAlgHom_eq_C, map_sub, map_mul, map_mul]
        simp only [TauCeti.OreExtension.CAlgHom_eq_C, add_mul, mul_add, smul_mul_assoc,
          mul_smul_comm, hX, smul_add, smul_smul]
        rw [mul_comm (coord x₁) (coord x₂)]; abel }
  let fwd : UL →ₐ[k] O := _root_.UniversalEnvelopingAlgebra.lift k fwdLie
  let mapH : UH →ₐ[k] UL :=
    _root_.UniversalEnvelopingAlgebra.lift k ((_root_.UniversalEnvelopingAlgebra.ι k).comp H.incl)
  have hy_comm : ∀ a : UH, _root_.UniversalEnvelopingAlgebra.ι k y * mapH a =
      mapH a * _root_.UniversalEnvelopingAlgebra.ι k y + mapH (δ a) := fun a ↦ by
    induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
    | ι h =>
      rw [hδ_ι]; dsimp only [mapH]
      rw [_root_.UniversalEnvelopingAlgebra.lift_ι_apply,
        _root_.UniversalEnvelopingAlgebra.lift_ι_apply]
      change _root_.UniversalEnvelopingAlgebra.ι k y * _root_.UniversalEnvelopingAlgebra.ι k h.1 =
        _root_.UniversalEnvelopingAlgebra.ι k h.1 * _root_.UniversalEnvelopingAlgebra.ι k y +
          _root_.UniversalEnvelopingAlgebra.ι k ⁅y, h.1⁆
      rw [← sub_eq_iff_eq_add', ← LieRing.of_associative_ring_bracket, ← LieHom.map_lie]
    | algebraMap r =>
      have h0 : δ (algebraMap k UH r) = 0 := by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, δ.map_one, smul_zero]
      rw [h0, map_zero, add_zero, AlgHom.commutes, Algebra.commutes]
    | add a₁ a₂ ha₁ ha₂ => simp only [map_add, mul_add, add_mul, ha₁, ha₂]; abel
    | mul a₁ a₂ ha₁ ha₂ =>
      simp only [map_mul, δ.leibniz, AlgHom.id_apply, map_add, add_mul, ← mul_assoc, ha₁]
      simp only [mul_assoc, ha₂, mul_add]; abel
  let bwd : O →ₐ[k] UL :=
    TauCeti.OreExtension.liftAlgHom mapH (_root_.UniversalEnvelopingAlgebra.ι k y) fun a ↦ by
      rw [AlgHom.id_apply, hy_comm a]
  have hbwd_C : ∀ a : UH, bwd (TauCeti.OreExtension.C a) = mapH a :=
    fun a ↦ TauCeti.OreExtension.liftAlgHom_C _ _ _ a
  have hbwd_X : bwd TauCeti.OreExtension.X = _root_.UniversalEnvelopingAlgebra.ι k y :=
    TauCeti.OreExtension.liftAlgHom_X _ _ _
  have hfwd_ι : ∀ x : L, fwd (_root_.UniversalEnvelopingAlgebra.ι k x) =
      TauCeti.OreExtension.C (_root_.UniversalEnvelopingAlgebra.ι k (hPart x)) +
        coord x • TauCeti.OreExtension.X :=
    fun x ↦ _root_.UniversalEnvelopingAlgebra.lift_ι_apply k fwdLie x
  have hmapH_ι : ∀ h : H, mapH (_root_.UniversalEnvelopingAlgebra.ι k h) =
      _root_.UniversalEnvelopingAlgebra.ι k h.1 :=
    fun h ↦ _root_.UniversalEnvelopingAlgebra.lift_ι_apply k
      ((_root_.UniversalEnvelopingAlgebra.ι k).comp H.incl) h
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · refine TauCeti.OreExtension.algHom_ext (fun a ↦ ?_) ?_
    · induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
      | ι h =>
        change fwd (bwd (TauCeti.OreExtension.C (_root_.UniversalEnvelopingAlgebra.ι k h))) = _
        rw [hbwd_C, hmapH_ι, hfwd_ι, hhPart_mem h, hcoord_mem h.1 h.2, zero_smul, add_zero]; rfl
      | algebraMap r =>
        change fwd (bwd (TauCeti.OreExtension.C (algebraMap k UH r))) = _
        rw [← TauCeti.OreExtension.CAlgHom_eq_C (σ := AlgHom.id k UH) (δ := δ),
          AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]; rfl
      | add a₁ a₂ ha₁ ha₂ =>
        change fwd (bwd (TauCeti.OreExtension.C (a₁ + a₂))) = _
        change fwd (bwd (TauCeti.OreExtension.C a₁)) = _ at ha₁
        change fwd (bwd (TauCeti.OreExtension.C a₂)) = _ at ha₂
        rw [map_add, map_add, map_add, ha₁, ha₂]; rfl
      | mul a₁ a₂ ha₁ ha₂ =>
        change fwd (bwd (TauCeti.OreExtension.C (a₁ * a₂))) = _
        change fwd (bwd (TauCeti.OreExtension.C a₁)) = _ at ha₁
        change fwd (bwd (TauCeti.OreExtension.C a₂)) = _ at ha₂
        rw [TauCeti.OreExtension.C_mul, map_mul, map_mul, ha₁, ha₂]; rfl
    · change fwd (bwd TauCeti.OreExtension.X) = _
      rw [hbwd_X, hfwd_ι, hhPart_y, map_zero, map_zero, zero_add, hcoord_y, one_smul]; rfl
  · refine _root_.UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x ↦ ?_)
    change bwd (fwd (_root_.UniversalEnvelopingAlgebra.ι k x)) = _
    rw [hfwd_ι, map_add, map_smul, hbwd_C, hbwd_X, hmapH_ι]
    conv_rhs => rw [← hx_eq x]
    rw [map_add, map_smul]; rfl

end CodimOneIdeal

end UniversalEnvelopingAlgebra
