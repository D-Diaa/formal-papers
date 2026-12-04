/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.RingTheory.Flat.Tower
import TauCeti.RingTheory.MvPolynomial.Noetherian

/-!
# Faithfully Flat Tower Descent, Chain-Condition Descent, and Principal Quotients

Let `R → S` be a homomorphism of commutative rings. Building on `TauCeti.RingTheory.Flat.Tower`
(`Module.Flat.of_faithfullyFlat_of_flat`, `Module.Flat.iff_of_faithfullyFlat`), this module
establishes:

1. **Scalar-tower descent of faithful flatness and ring-homomorphism cancellation**: along a scalar
   tower `(R, S, M)` with `M` faithfully flat over `S`, `S` is faithfully flat over `R` if and only
   if `M` is faithfully flat over `R`
   (`PaperLib.Module.FaithfullyFlat.of_faithfullyFlat_of_faithfullyFlat`,
   `PaperLib.Module.FaithfullyFlat.iff_of_faithfullyFlat`). Specializing to ring homomorphisms
   `f : R →+* S` and `g : S →+* T` with `g` faithfully flat cancels `g` on the left for both
   flatness and faithful flatness (`PaperLib.RingHom.Flat.of_comp_faithfullyFlat`,
   `PaperLib.RingHom.Flat.comp_iff_of_faithfullyFlat_left`,
   `PaperLib.RingHom.FaithfullyFlat.of_comp`,
   `PaperLib.RingHom.FaithfullyFlat.comp_iff_of_faithfullyFlat_left`).
2. **Coordinate-projection flatness and sharpness**: for commutative rings `R` and `S`, the
   coordinate projections `RingHom.fst R S` and `RingHom.snd R S` are flat
   (`PaperLib.RingHom.Flat.fst`, `PaperLib.RingHom.Flat.snd`), and are faithfully flat if and only
   if the complementary factor is trivial (`PaperLib.RingHom.faithfullyFlat_fst_iff`,
   `PaperLib.RingHom.faithfullyFlat_snd_iff`). Using `ℤ → ℤ × ZMod 2 → ℤ`, faithful flatness of `g`
   in Serre's tower descent cannot be weakened to flatness
   (`PaperLib.RingHom.Flat.exists_not_flat_of_comp_faithfullyFlat_of_flat`).
3. **Descent of chain conditions and submodule/kernel finiteness**: left Noetherianity and left
   Artinianity descend from any (not necessarily commutative) `R`-algebra `S` that is faithfully
   flat as an `R`-module (`PaperLib.Module.FaithfullyFlat.isNoetherianRing`,
   `PaperLib.Module.FaithfullyFlat.isArtinianRing`, `PaperLib.IsArtinianRing.of_faithfullyFlat`,
   `PaperLib.RingHom.FaithfullyFlat.isNoetherianRing`,
   `PaperLib.RingHom.FaithfullyFlat.isArtinianRing`); finite generation of submodules and linear-map
   kernels satisfies faithfully flat descent and ascent
   (`PaperLib.Submodule.fg_baseChange_iff_of_faithfullyFlat`,
   `PaperLib.LinearMap.ker_baseChange_fg_iff_of_faithfullyFlat`); and neither Noetherianity nor
   Artinianity ascends along faithfully flat extensions of nontrivial commutative rings
   (`PaperLib.Module.FaithfullyFlat.exists_not_isNoetherianRing`,
   `PaperLib.Module.FaithfullyFlat.exists_not_isArtinianRing`).
4. **Principal-quotient Noetherian criterion and finite kernel generation**: a commutative ring `A`
   is Noetherian if and only if `A ⧸ Ideal.span {f}` is Noetherian for every nonzero `f : A`
   (`PaperLib.isNoetherianRing_of_quotient_span_singleton`,
   `PaperLib.isNoetherianRing_iff_quotient_span_singleton`); over any left Noetherian ring `A`,
   every `A`-linear map out of a finitely generated module has finitely generated kernel
   (`PaperLib.LinearMap.ker_fg_of_isNoetherianRing`), contrasted with the coordinate-projection
   endomorphism `PaperLib.LinearMap.fstInl` on `R × R` and the non-finitely-generated kernel of
   `0 : (ℕ →₀ R) →ₗ[R] R` (`PaperLib.LinearMap.not_ker_fg_zero_finsupp_nat`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.LinearMap.fstInl`: the coordinate-projection endomorphism `(a, b) ↦ (a, 0)` on `R × R`.

## Main results

* `PaperLib.Module.FaithfullyFlat.of_faithfullyFlat_of_faithfullyFlat`,
  `PaperLib.Module.FaithfullyFlat.iff_of_faithfullyFlat`: Serre's scalar-tower descent and
  equivalence for faithful flatness.
* `PaperLib.RingHom.Flat.of_comp_faithfullyFlat`,
  `PaperLib.RingHom.Flat.comp_iff_of_faithfullyFlat_left`,
  `PaperLib.RingHom.FaithfullyFlat.of_comp`,
  `PaperLib.RingHom.FaithfullyFlat.comp_iff_of_faithfullyFlat_left`: left cancellation of
  faithfully flat ring homomorphisms for flatness and faithful flatness.
* `PaperLib.RingHom.Flat.fst`, `PaperLib.RingHom.Flat.snd`,
  `PaperLib.RingHom.faithfullyFlat_fst_iff`, `PaperLib.RingHom.faithfullyFlat_snd_iff`,
  `PaperLib.RingHom.Flat.exists_not_flat_of_comp_faithfullyFlat_of_flat`: flatness and
  faithful-flatness characterizations of product projections and the nontrivial sharpness
  counterexample.
* `PaperLib.Module.FaithfullyFlat.isNoetherianRing`,
  `PaperLib.Module.FaithfullyFlat.isArtinianRing`, `PaperLib.IsArtinianRing.of_faithfullyFlat`,
  `PaperLib.RingHom.FaithfullyFlat.isNoetherianRing`,
  `PaperLib.RingHom.FaithfullyFlat.isArtinianRing`: faithfully flat descent of Noetherian and
  Artinian chain conditions.
* `PaperLib.Submodule.fg_baseChange_iff_of_faithfullyFlat`,
  `PaperLib.LinearMap.ker_baseChange_fg_iff_of_faithfullyFlat`: faithfully flat equivalence for
  finite generation of submodules and linear-map kernels.
* `PaperLib.Module.FaithfullyFlat.exists_not_isNoetherianRing`,
  `PaperLib.Module.FaithfullyFlat.exists_not_isArtinianRing`: nontrivial faithfully flat
  non-ascent witnesses for Noetherianity (`ℤ → MvPolynomial ℕ ℤ`) and Artinianity
  (`ℚ → Polynomial ℚ`).
* `PaperLib.isNoetherianRing_of_quotient_span_singleton`,
  `PaperLib.isNoetherianRing_iff_quotient_span_singleton`: principal-quotient Noetherian ring
  criterion.
* `PaperLib.LinearMap.ker_fg_of_isNoetherianRing`, `PaperLib.LinearMap.not_ker_fg_zero_finsupp_nat`,
  `PaperLib.LinearMap.exists_not_ker_fg_finsupp_nat`: finite kernel generation over Noetherian
  rings and concrete endomorphism and sequence-module witnesses.

## References

* [M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*][atiyah-macdonald]
  (1969), Addison-Wesley Publishing Co., Reading, Mass.-London-Don Mills, Ont, Ch. 7, MR242802.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press, §§3,
  7, doi:10.1017/cbo9781139171762, ISBN 9781139171762.
* [N. Bourbaki, *Commutative algebra. Chapters 1--7*][bourbaki1989b] (1989), Springer-Verlag,
  Berlin, Ch. I, §3, ISBN 3-540-19371-5.

## Tags

faithfully flat, scalar tower, Noetherian, Artinian, base change, principal quotient
-/

public section

open TensorProduct

namespace PaperLib

/-! ### Scalar-tower descent of faithful flatness and ring-homomorphism cancellation -/

namespace Module.FaithfullyFlat

variable (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- Serre's descent of faithful flatness along a scalar tower `(R, S, M)`: if `M` is faithfully flat
over `S` and faithfully flat over `R`, then `S` is faithfully flat over `R`. -/
theorem of_faithfullyFlat_of_faithfullyFlat [Module.FaithfullyFlat S M]
    [Module.FaithfullyFlat R M] :
    Module.FaithfullyFlat R S := by
  have hflat : Module.Flat R S := Module.Flat.of_faithfullyFlat_of_flat R S M
  rw [Module.FaithfullyFlat.iff_flat_and_lTensor_reflects_triviality]
  refine ⟨hflat, fun N _ _ _ ↦ ?_⟩
  have : Subsingleton (M ⊗[R] N) :=
    (AlgebraTensorModule.cancelBaseChange R S S M N).symm.subsingleton
  exact Module.FaithfullyFlat.lTensor_reflects_triviality R M N

/-- Along a scalar tower `(R, S, M)` where `M` is faithfully flat over `S`, `S` is faithfully flat
over `R` if and only if `M` is faithfully flat over `R`. -/
theorem iff_of_faithfullyFlat [Module.FaithfullyFlat S M] :
    Module.FaithfullyFlat R S ↔ Module.FaithfullyFlat R M :=
  ⟨fun _ ↦ .trans R S M, fun _ ↦ of_faithfullyFlat_of_faithfullyFlat R S M⟩

end Module.FaithfullyFlat

section RingHomTowerDescent

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

namespace RingHom.Flat

/-- If `f : R →+* S` and `g : S →+* T` are homomorphisms of commutative rings such that `g.comp f`
is flat and `g` is faithfully flat, then `f` is flat. -/
theorem of_comp_faithfullyFlat {f : R →+* S} {g : S →+* T}
    (hgf : (g.comp f).Flat) (hg : g.FaithfullyFlat) :
    f.Flat := by
  algebraize [f, g, g.comp f]
  exact Module.Flat.of_faithfullyFlat_of_flat R S T

/-- For any faithfully flat homomorphism `g : S →+* T` of commutative rings and any homomorphism
`f : R →+* S`, the composite `g.comp f` is flat if and only if `f` is flat. -/
theorem comp_iff_of_faithfullyFlat_left {f : R →+* S} {g : S →+* T}
    (hg : g.FaithfullyFlat) :
    (g.comp f).Flat ↔ f.Flat :=
  ⟨fun hgf ↦ of_comp_faithfullyFlat hgf hg, fun hf ↦ hf.comp hg.flat⟩

end RingHom.Flat

namespace RingHom.FaithfullyFlat

/-- If `f : R →+* S` and `g : S →+* T` are homomorphisms of commutative rings such that `g.comp f`
is faithfully flat and `g` is faithfully flat, then `f` is faithfully flat. -/
theorem of_comp {f : R →+* S} {g : S →+* T}
    (hgf : (g.comp f).FaithfullyFlat) (hg : g.FaithfullyFlat) :
    f.FaithfullyFlat := by
  algebraize [f, g, g.comp f]
  exact PaperLib.Module.FaithfullyFlat.of_faithfullyFlat_of_faithfullyFlat R S T

/-- For any faithfully flat homomorphism `g : S →+* T` of commutative rings and any homomorphism
`f : R →+* S`, the composite `g.comp f` is faithfully flat if and only if `f` is faithfully flat. -/
theorem comp_iff_of_faithfullyFlat_left {f : R →+* S} {g : S →+* T}
    (hg : g.FaithfullyFlat) :
    (g.comp f).FaithfullyFlat ↔ f.FaithfullyFlat := by
  refine ⟨fun hgf ↦ of_comp hgf hg, fun hf ↦ ?_⟩
  algebraize [f, g, g.comp f]
  rw [← RingHom.algebraMap_toAlgebra (g.comp f), RingHom.faithfullyFlat_algebraMap_iff]
  exact Module.FaithfullyFlat.trans R S T

end RingHom.FaithfullyFlat

end RingHomTowerDescent

/-! ### Coordinate-projection flatness and sharpness of faithful flatness -/

section ProdProjectionsAndSharpness

namespace RingHom.Flat

/-- For any commutative rings `R` and `S`, the first coordinate projection `RingHom.fst R S` is a
flat ring homomorphism. -/
theorem fst (R S : Type*) [CommRing R] [CommRing S] :
    (RingHom.fst R S).Flat := by
  algebraize [RingHom.fst R S]
  exact IsLocalization.flat (R := R × S) R (Submonoid.powers (1, 0))

/-- For any commutative rings `R` and `S`, the second coordinate projection `RingHom.snd R S` is a
flat ring homomorphism. -/
theorem snd (R S : Type*) [CommRing R] [CommRing S] :
    (RingHom.snd R S).Flat := by
  algebraize [RingHom.snd R S]
  exact IsLocalization.flat (R := R × S) S (Submonoid.powers (0, 1))

end RingHom.Flat

namespace RingHom

/-- The first coordinate projection `RingHom.fst R S` is faithfully flat if and only if `S` is a
subsingleton. -/
@[simp, grind =]
theorem faithfullyFlat_fst_iff (R S : Type*) [CommRing R] [CommRing S] :
    (RingHom.fst R S).FaithfullyFlat ↔ Subsingleton S := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ RingHom.FaithfullyFlat.of_bijective ?_⟩
  · exact congrArg Prod.snd (h.injective (a₁ := ((0 : R), x)) (a₂ := ((0 : R), y)) rfl)
  · exact ⟨fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h ↦ Prod.ext h (Subsingleton.elim y₁ y₂),
      fun x ↦ ⟨(x, 0), rfl⟩⟩

/-- The second coordinate projection `RingHom.snd R S` is faithfully flat if and only if `R` is a
subsingleton. -/
@[simp, grind =]
theorem faithfullyFlat_snd_iff (R S : Type*) [CommRing R] [CommRing S] :
    (RingHom.snd R S).FaithfullyFlat ↔ Subsingleton R := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ RingHom.FaithfullyFlat.of_bijective ?_⟩
  · exact congrArg Prod.fst (h.injective (a₁ := (x, (0 : S))) (a₂ := (y, (0 : S))) rfl)
  · exact ⟨fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h ↦ Prod.ext (Subsingleton.elim x₁ x₂) h,
      fun y ↦ ⟨(0, y), rfl⟩⟩

end RingHom

private lemma not_flat_algebraMap_int_prod_zMod_two :
    ¬ (algebraMap ℤ (ℤ × ZMod 2)).Flat := by
  rw [RingHom.flat_algebraMap_iff]
  intro hflat
  let μ : ℤ →ₗ[ℤ] ℤ := LinearMap.mulLeft ℤ 2
  have hμ : Function.Injective μ := mul_right_injective₀ (by decide : (2 : ℤ) ≠ 0)
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := ℤ × ZMod 2) μ hμ
  have hsmul : (2 : ℤ) • ((0 : ℤ), (1 : ZMod 2)) = 0 := by decide
  have hzero : LinearMap.lTensor (ℤ × ZMod 2) μ (((0 : ℤ), (1 : ZMod 2)) ⊗ₜ[ℤ] (1 : ℤ)) = 0 := by
    calc
      LinearMap.lTensor (ℤ × ZMod 2) μ (((0 : ℤ), (1 : ZMod 2)) ⊗ₜ[ℤ] (1 : ℤ))
          = ((0 : ℤ), (1 : ZMod 2)) ⊗ₜ[ℤ] ((2 : ℤ) • (1 : ℤ)) := rfl
      _ = ((2 : ℤ) • ((0 : ℤ), (1 : ZMod 2))) ⊗ₜ[ℤ] (1 : ℤ) :=
        (TensorProduct.smul_tmul (2 : ℤ) ((0 : ℤ), (1 : ZMod 2)) (1 : ℤ)).symm
      _ = 0 := by rw [hsmul, TensorProduct.zero_tmul]
  have htmul0 : ((0 : ℤ), (1 : ZMod 2)) ⊗ₜ[ℤ] (1 : ℤ) = 0 :=
    hinj (hzero.trans (map_zero _).symm)
  have h01 : ((0 : ℤ), (1 : ZMod 2)) = 0 := by
    simpa only [TensorProduct.rid_tmul, one_smul, map_zero] using
      congrArg (TensorProduct.rid ℤ (ℤ × ZMod 2)) htmul0
  exact (by decide : ((0 : ℤ), (1 : ZMod 2)) ≠ 0) h01

namespace RingHom.Flat

/-- Sharpness of faithful flatness in Serre's tower descent: there exist nontrivial commutative
rings `R`, `S`, `T` and ring homomorphisms `f : R →+* S` and `g : S →+* T` such that `g.comp f` is
faithfully flat and `g` is flat, yet `f` is not flat. -/
theorem exists_not_flat_of_comp_faithfullyFlat_of_flat :
    ∃ (R S T : Type) (_ : CommRing R) (_ : CommRing S) (_ : CommRing T)
      (_ : Nontrivial R) (_ : Nontrivial S) (_ : Nontrivial T)
      (f : R →+* S) (g : S →+* T) (_ : (g.comp f).FaithfullyFlat) (_ : g.Flat),
      ¬ f.Flat := by
  refine ⟨ℤ, ℤ × ZMod 2, ℤ, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    algebraMap ℤ (ℤ × ZMod 2), RingHom.fst ℤ (ZMod 2), ?_, fst ℤ (ZMod 2),
    not_flat_algebraMap_int_prod_zMod_two⟩
  have hid : (RingHom.fst ℤ (ZMod 2)).comp (algebraMap ℤ (ℤ × ZMod 2)) = RingHom.id ℤ := by
    ext n
    rfl
  rw [hid]
  exact RingHom.FaithfullyFlat.of_bijective Function.bijective_id

end RingHom.Flat

end ProdProjectionsAndSharpness

/-! ### Faithfully flat descent of chain conditions and submodule finiteness -/

section FaithfullyFlatChainDescent

namespace Module.FaithfullyFlat

/-- Faithfully flat descent of Noetherian rings: if `R` is a commutative ring and `S` is a (not
necessarily commutative) left Noetherian `R`-algebra that is faithfully flat as an `R`-module, then
`R` is a Noetherian ring. -/
theorem isNoetherianRing (R S : Type*) [CommRing R] [Ring S] [Algebra R S]
    [Module.FaithfullyFlat R S] [IsNoetherianRing S] :
    IsNoetherianRing R := by
  rw [isNoetherianRing_iff]
  have hSR : IsNoetherian S (S ⊗[R] R) :=
    isNoetherian_of_linearEquiv (AlgebraTensorModule.rid R S S).symm
  exact Submodule.IsNoetherian.of_isNoetherian_tensorProduct_of_faithfullyFlat hSR

/-- Faithfully flat descent of Artinian rings: if `R` is a commutative ring and `S` is a (not
necessarily commutative) left Artinian `R`-algebra that is faithfully flat as an `R`-module, then
`R` is an Artinian ring. -/
theorem isArtinianRing (R S : Type*) [CommRing R] [Ring S] [Algebra R S]
    [Module.FaithfullyFlat R S] [IsArtinianRing S] :
    IsArtinianRing R := by
  rw [isArtinianRing_iff]
  have hSR : IsArtinian S (S ⊗[R] R) :=
    (Submodule.orderIsoMapComap (AlgebraTensorModule.rid R S S)).toOrderEmbedding.wellFoundedLT
  exact Submodule.IsArtinian.of_isArtinian_tensorProduct_of_faithfullyFlat hSR

end Module.FaithfullyFlat

namespace IsArtinianRing

/-- A commutative ring `A` is Artinian if some faithfully flat commutative `A`-algebra `B` is
Artinian, complementing `IsNoetherianRing.of_faithfullyFlat` in
`TauCeti.RingTheory.Flat.Noetherian`. -/
theorem of_faithfullyFlat {A : Type*} (B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [Module.FaithfullyFlat A B] [IsArtinianRing B] :
    IsArtinianRing A :=
  PaperLib.Module.FaithfullyFlat.isArtinianRing A B

end IsArtinianRing

namespace RingHom.FaithfullyFlat

/-- If `f : R →+* S` is a faithfully flat homomorphism of commutative rings and `S` is a Noetherian
ring, then `R` is a Noetherian ring. -/
theorem isNoetherianRing {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : f.FaithfullyFlat) [IsNoetherianRing S] :
    IsNoetherianRing R := by
  algebraize [f]
  exact PaperLib.Module.FaithfullyFlat.isNoetherianRing R S

/-- If `f : R →+* S` is a faithfully flat homomorphism of commutative rings and `S` is an Artinian
ring, then `R` is an Artinian ring. -/
theorem isArtinianRing {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : f.FaithfullyFlat) [IsArtinianRing S] :
    IsArtinianRing R := by
  algebraize [f]
  exact PaperLib.Module.FaithfullyFlat.isArtinianRing R S

end RingHom.FaithfullyFlat

namespace Submodule

/-- Under a faithfully flat commutative `R`-algebra `S`, a base-changed submodule
`p.baseChange S ≤ S ⊗[R] M` is finitely generated over `S` if and only if `p ≤ M` is finitely
generated over `R`. -/
theorem fg_baseChange_iff_of_faithfullyFlat {R : Type*} (S : Type*) {M : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    [AddCommGroup M] [Module R M] (p : Submodule R M) :
    (p.baseChange S).FG ↔ p.FG := by
  rw [← Module.Finite.iff_fg, ← Module.Finite.iff_fg,
    ← Module.Finite.equiv_iff (Submodule.toBaseChange.toLinearEquiv S p)]
  exact ⟨fun _ ↦ Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S, fun _ ↦ inferInstance⟩

end Submodule

namespace LinearMap

/-- Under a faithfully flat commutative `R`-algebra `S`, the kernel of the `S`-base change
`φ.baseChange S` of an `R`-linear map `φ : M →ₗ[R] N` is finitely generated over `S` if and only if
`LinearMap.ker φ` is finitely generated over `R`. -/
theorem ker_baseChange_fg_iff_of_faithfullyFlat {R : Type*} (S : Type*) {M N : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (φ : M →ₗ[R] N) :
    (LinearMap.ker (φ.baseChange S)).FG ↔ (LinearMap.ker φ).FG := by
  rw [LinearMap.ker_baseChange_of_flat, PaperLib.Submodule.fg_baseChange_iff_of_faithfullyFlat]

end LinearMap

namespace Module.FaithfullyFlat

/-- Faithfully flat ascent of Noetherianity fails: there exist a nontrivial Noetherian commutative
ring `R` (`ℤ`) and a nontrivial faithfully flat commutative `R`-algebra `S` (`MvPolynomial ℕ ℤ`)
such that `S` is not a Noetherian ring. -/
theorem exists_not_isNoetherianRing :
    ∃ (R S : Type) (_ : CommRing R) (_ : CommRing S) (_ : Algebra R S)
      (_ : Nontrivial R) (_ : Nontrivial S) (_ : IsNoetherianRing R)
      (_ : Module.FaithfullyFlat R S),
      ¬ IsNoetherianRing S := by
  have : Module.Free ℤ (MvPolynomial ℕ ℤ) :=
    Module.Free.of_basis (MvPolynomial.basisMonomials ℕ ℤ)
  exact ⟨ℤ, MvPolynomial ℕ ℤ, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    fun h ↦ @not_finite ℕ inferInstance (MvPolynomial.isNoetherianRing_iff.mp h).2⟩

/-- Faithfully flat ascent of Artinianity fails: there exist a nontrivial Artinian commutative ring
`R` (`ℚ`) and a nontrivial faithfully flat commutative `R`-algebra `S` (`Polynomial ℚ`) such that
`S` is not an Artinian ring. -/
theorem exists_not_isArtinianRing :
    ∃ (R S : Type) (_ : CommRing R) (_ : CommRing S) (_ : Algebra R S)
      (_ : Nontrivial R) (_ : Nontrivial S) (_ : IsArtinianRing R)
      (_ : Module.FaithfullyFlat R S),
      ¬ IsArtinianRing S := by
  have : Module.Free ℚ (Polynomial ℚ) :=
    Module.Free.of_basis (Polynomial.basisMonomials ℚ)
  refine ⟨ℚ, Polynomial ℚ, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, fun hArt ↦ ?_⟩
  have : IsArtinianRing (Polynomial ℚ) := hArt
  exact Polynomial.not_isField ℚ (IsArtinianRing.isField_of_isDomain (Polynomial ℚ))

end Module.FaithfullyFlat

end FaithfullyFlatChainDescent

/-! ### Principal-quotient Noetherian criterion and finite kernel generation -/

section PrincipalQuotientNoetherian

/-- Principal-quotient Noetherian criterion: if `A` is a commutative ring such that
`A ⧸ Ideal.span {f}` is Noetherian for every nonzero `f : A`, then `A` is a Noetherian ring. -/
theorem isNoetherianRing_of_quotient_span_singleton {A : Type*} [CommRing A]
    (h : ∀ f : A, f ≠ 0 → IsNoetherianRing (A ⧸ Ideal.span {f})) :
    IsNoetherianRing A := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  by_cases hI : I = ⊥
  · rw [hI]
    exact Submodule.fg_bot
  · obtain ⟨f, hfI, hf0⟩ := (Submodule.ne_bot_iff I).mp hI
    have : IsNoetherianRing (A ⧸ Ideal.span {f}) := h f hf0
    have hmap : (I.map (Ideal.Quotient.mk (Ideal.span {f}))).FG :=
      IsNoetherian.noetherian _
    have hker : RingHom.ker (Ideal.Quotient.mk (Ideal.span {f})) = Ideal.span {f} :=
      Ideal.mk_ker
    have hle : Ideal.span {f} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hfI
    have hinf : (I ⊓ RingHom.ker (Ideal.Quotient.mk (Ideal.span {f}))).FG := by
      rw [hker, inf_eq_right.mpr hle]
      exact Submodule.fg_span_singleton f
    exact Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective hmap hinf Ideal.Quotient.mk_surjective

/-- A commutative ring `A` is Noetherian if and only if `A ⧸ Ideal.span {f}` is Noetherian for
every nonzero `f : A`. -/
theorem isNoetherianRing_iff_quotient_span_singleton {A : Type*} [CommRing A] :
    IsNoetherianRing A ↔ ∀ f : A, f ≠ 0 → IsNoetherianRing (A ⧸ Ideal.span {f}) :=
  ⟨fun _ _ _ ↦ isNoetherianRing_of_surjective A _ _ Ideal.Quotient.mk_surjective,
    isNoetherianRing_of_quotient_span_singleton⟩

end PrincipalQuotientNoetherian

section NoetherianKernelFG

namespace LinearMap

/-- Over any left Noetherian ring `A`, every `A`-linear map `φ : M →ₗ[A] N` out of a finitely
generated left `A`-module `M` has finitely generated kernel. -/
theorem ker_fg_of_isNoetherianRing {A M N : Type*} [Ring A] [IsNoetherianRing A]
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N] [Module.Finite A M]
    (φ : M →ₗ[A] N) :
    (LinearMap.ker φ).FG :=
  IsNoetherian.noetherian (LinearMap.ker φ)

/-- Over any semiring `R`, the `R`-linear endomorphism of `R × R` projecting onto the first
coordinate and embedding into the first factor, `(a, b) ↦ (a, 0)`. -/
def fstInl (R : Type*) [Semiring R] : (R × R) →ₗ[R] (R × R) :=
  (LinearMap.inl R R R).comp (LinearMap.fst R R R)

/-- `PaperLib.LinearMap.fstInl R` maps `(a, b)` to `(a, 0)`. -/
@[simp, grind =]
theorem fstInl_apply {R : Type*} [Semiring R] (p : R × R) :
    fstInl R p = (p.1, 0) := by
  unfold fstInl
  rfl

/-- The kernel of `PaperLib.LinearMap.fstInl R` is the second factor `{0} × R`. -/
@[simp, grind =]
theorem ker_fstInl (R : Type*) [Semiring R] :
    LinearMap.ker (fstInl R) = LinearMap.range (LinearMap.inr R R R) := by
  ext ⟨a, b⟩
  simp [Prod.ext_iff, eq_comm]

/-- The range of `PaperLib.LinearMap.fstInl R` is the first factor `R × {0}`. -/
@[simp, grind =]
theorem range_fstInl (R : Type*) [Semiring R] :
    LinearMap.range (fstInl R) = LinearMap.range (LinearMap.inl R R R) := by
  ext ⟨a, b⟩
  simp only [LinearMap.mem_range, fstInl_apply, LinearMap.inl_apply, Prod.exists,
    Prod.mk.injEq]
  exact ⟨fun ⟨x, _, hx, hb⟩ ↦ ⟨x, hx, hb⟩, fun ⟨x, hx, hb⟩ ↦ ⟨x, 0, hx, hb⟩⟩

/-- `PaperLib.LinearMap.fstInl R` is an idempotent endomorphism of `R × R`. -/
@[simp, grind =]
theorem fstInl_comp_fstInl (R : Type*) [Semiring R] :
    (fstInl R).comp (fstInl R) = fstInl R := by
  ext <;> simp

/-- Over any nontrivial semiring `R`, the coordinate-projection endomorphism
`PaperLib.LinearMap.fstInl R` on `R × R` is nonzero. -/
theorem fstInl_ne_zero (R : Type*) [Semiring R] [Nontrivial R] :
    fstInl R ≠ 0 := by
  intro h0
  have h10 : fstInl R (1, 0) = 0 := DFunLike.congr_fun h0 (1, 0)
  simp at h10

/-- Over any nontrivial semiring `R`, the coordinate-projection endomorphism
`PaperLib.LinearMap.fstInl R` on `R × R` is not injective. -/
theorem not_injective_fstInl (R : Type*) [Semiring R] [Nontrivial R] :
    ¬ Function.Injective (fstInl R) := by
  intro hinj
  have h01 : ((0 : R), (1 : R)) = (0, 0) := hinj (by simp)
  simp at h01

/-- Over any nontrivial semiring `R`, the coordinate-projection endomorphism
`PaperLib.LinearMap.fstInl R` on `R × R` is not surjective. -/
theorem not_surjective_fstInl (R : Type*) [Semiring R] [Nontrivial R] :
    ¬ Function.Surjective (fstInl R) := by
  intro hsurj
  obtain ⟨⟨a, b⟩, hab⟩ := hsurj (0, 1)
  have hsnd := congrArg Prod.snd hab
  simp at hsnd

/-- Over any left Noetherian ring `R`, the coordinate-projection endomorphism
`PaperLib.LinearMap.fstInl R` on `R × R` has finitely generated kernel. -/
theorem ker_fg_fstInl (R : Type*) [Ring R] [IsNoetherianRing R] :
    (LinearMap.ker (fstInl R)).FG :=
  ker_fg_of_isNoetherianRing (fstInl R)

/-- Over any nontrivial semiring `R`, the zero `R`-linear map `(ℕ →₀ R) →ₗ[R] R` on the finitely
supported sequence module `ℕ →₀ R` does not have finitely generated kernel. -/
theorem not_ker_fg_zero_finsupp_nat (R : Type*) [Semiring R] [Nontrivial R] :
    ¬ (LinearMap.ker (0 : (ℕ →₀ R) →ₗ[R] R)).FG := by
  rw [LinearMap.ker_zero]
  rintro ⟨s, hs⟩
  let n : ℕ := ∑ f ∈ s, ∑ k ∈ f.support, (k + 1)
  have hzero : ∀ g ∈ Submodule.span R (s : Set (ℕ →₀ R)), g n = 0 := by
    intro g hg
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by simp [hx, hy])
      (fun r x _ hx ↦ by simp [hx]) hg
    intro f hf
    by_contra hfn
    have hmem : n ∈ f.support := Finsupp.mem_support_iff.mpr hfn
    have hle1 : n + 1 ≤ ∑ k ∈ f.support, (k + 1) :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
    have hle2 : (∑ k ∈ f.support, (k + 1)) ≤ ∑ g ∈ s, ∑ k ∈ g.support, (k + 1) :=
      Finset.single_le_sum (f := fun g : ℕ →₀ R ↦ ∑ k ∈ g.support, (k + 1))
        (fun _ _ ↦ Nat.zero_le _) hf
    omega
  have htop : Finsupp.single n (1 : R) ∈ Submodule.span R (s : Set (ℕ →₀ R)) := by
    rw [hs]
    exact Submodule.mem_top
  have h10 : (1 : R) = 0 := by simpa using hzero (Finsupp.single n 1) htop
  exact one_ne_zero h10

/-- Over any nontrivial semiring `R`, there exists an `R`-linear map `(ℕ →₀ R) →ₗ[R] R` whose
kernel is not finitely generated. -/
theorem exists_not_ker_fg_finsupp_nat (R : Type*) [Semiring R] [Nontrivial R] :
    ∃ φ : (ℕ →₀ R) →ₗ[R] R, ¬ (LinearMap.ker φ).FG :=
  ⟨0, not_ker_fg_zero_finsupp_nat R⟩

end LinearMap

end NoetherianKernelFG

end PaperLib
