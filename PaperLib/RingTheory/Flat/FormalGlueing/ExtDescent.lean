/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.RingTheory.FormalGlueing.ExtensionComparison
public import TauCeti.RingTheory.FormalGlueing.Torsion

import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Int.Basic
import TauCeti.Algebra.Homology.Ext.Map.Surjective
import TauCeti.RingTheory.FormalGlueing.CyclicExt
import TauCeti.RingTheory.FormalGlueing.Koszul

/-!
# Descent of Degree-One Extensions Along Formal-Glueing Base Change

Let `R → S` be a flat ring homomorphism of commutative rings and `I ⊆ R` an ideal such that the
induced residue map `R ⧸ I → S ⧸ IS` is bijective. Without any Noetherianity, completeness,
faithful flatness, or module-finiteness assumptions, this module completes the homological
extension-descent theorem (Stacks Project Tag 05EG) and deduces both categorical and concrete
module-level short exact sequence descent across formal neighbourhoods:

1. **Quotient power persistence and kernel divisibility**: `R ⧸ I → S ⧸ IS` bijection persists
   to ideals `J ≥ I ^ n` and powers `I ^ n`, while `K₀ = ker(N → S ⊗[R] N)` satisfies
   `S ⊗[R] K₀ = 0` and `I ^ n • K₀ = K₀` for all `n : ℕ`.
2. **Exact-adjunction `Ext` factorization and cyclic `Ext¹` comparison**: `F.mapExtAddHom` factors
   through `adj.unit` and `adj.extEquiv.symm`, yielding bijectivity on `Ext¹_R(R ⧸ J, N)` for
   finitely generated ideals `J` with `R ⧸ J ≅ S ⧸ JS`.
3. **Full `Ext¹` comparison on `I`-power torsion sources**: when `I` is finitely generated, scalar
   extension is bijective on `Ext¹_R(M, N)` for every `I`-power torsion `M`.
4. **Descent of short exact sequences and base-change models**: short exact sequences over `S` with
   `I`-power torsion quotient descend to `R`, yielding concrete `IsBaseChange` models for injective
   linearizations `ψ_S : S ⊗[R] K → N` with `IS`-power torsion cokernel.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Ideal.quotientPowAlgEquiv`: explicit `R`-algebra equivalence
  `(R ⧸ I ^ n) ≃ₐ[R] (S ⧸ (I.map (algebraMap R S)) ^ n)`.
* `PaperLib.RingHom.quotientPowRingEquiv`: explicit ring equivalence
  `(R ⧸ I ^ n) ≃+* (S ⧸ (I.map f) ^ n)`.
* `PaperLib.RingHom.mapExtOneAddEquivOfPrimaryComponentEqTop`,
  `PaperLib.FormalGlueing.mapExtOneAddEquivOfPrimaryComponentEqTop`: additive equivalence
  `Ext¹_R(M, N) ≃+ Ext¹_S(S ⊗_R M, S ⊗_R N)` for `I`-power torsion `M`.

## Main results

* `PaperLib.Ideal.quotientMap_bijective_of_pow_le`, `PaperLib.Ideal.quotientMap_pow_bijective`,
  `PaperLib.Ideal.quotientMap_map_pow_bijective`,
  `PaperLib.Ideal.quotientMap_atPrime_bijective_of_isMaximal`,
  `PaperLib.RingHom.quotientMap_bijective_of_pow_le`,
  `PaperLib.RingHom.quotientMap_pow_bijective`,
  `PaperLib.RingHom.quotientMap_map_pow_bijective`: persistence of closed-fibre bijections to
  ideals containing a power of `I` and to all powers `I ^ n`, plus localization at maximal ideals.
* `PaperLib.FormalGlueing.subsingleton_tensorProduct_ker_mk_one`,
  `PaperLib.FormalGlueing.pow_smul_top_ker_mk_one_eq_top`,
  `PaperLib.FormalGlueing.smul_top_ker_mk_one_eq_top_of_pow_le`,
  `PaperLib.FormalGlueing.exists_mem_ker_mk_one_pow_smul_eq`: vanishing of `S ⊗[R] K₀` and
  divisibility of `K₀ = ker(N → S ⊗[R] N)` by ideals `J ≥ I ^ n` and powers `I ^ n`.
* `PaperLib.CategoryTheory.Adjunction.extEquiv_symm_comp_mk₀_unit_app`: factorization of
  `F.mapExtAddHom` through the adjunction unit and `adj.extEquiv.symm`.
* `PaperLib.RingHom.mapExt_one_bijective_quotient_of_fg`,
  `PaperLib.FormalGlueing.mapExt_one_bijective_quotient_of_fg`: cyclic degree-one `Ext`
  bijectivity for finitely generated ideals preserving the quotient.
* `PaperLib.RingHom.mapExt_one_surjective_of_primaryComponent_eq_top`,
  `PaperLib.RingHom.mapExtOneAddEquivOfPrimaryComponentEqTop_apply`,
  `PaperLib.RingHom.mapExtOneAddEquivOfPrimaryComponentEqTop_symm_mapExactFunctor`,
  `PaperLib.FormalGlueing.mapExt_one_bijective_of_primaryComponent_eq_top`: full Stacks Tag 05EG
  degree-one `Ext` isomorphism for arbitrary `I`-power torsion source modules.
* `PaperLib.RingHom.exists_shortExact_extendScalars_of_primaryComponent_eq_top`,
  `PaperLib.RingHom.exists_iso_shortExact_iff_extendScalars_of_primaryComponent_eq_top`,
  `PaperLib.FormalGlueing.exists_iso_shortExact_iff_extendScalars_of_primaryComponent_eq_top`,
  `PaperLib.FormalGlueing.exists_shortExact_isBaseChange_of_primaryComponent_coker_eq_top`:
  categorical existence and uniqueness up to extension isomorphism and concrete `IsBaseChange`
  short exact sequence descent.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press (1994),
  doi:10.1017/cbo9781139644136.
* D. Ferrand, *Conducteur, descente et pincement*, Bull. Soc. Math. France **131** (2003),
  553--585, doi:10.24033/bsmf.2455.
* The Stacks Project Authors, *The Stacks Project*, Tag 05EG.

## Tags

formal glueing, flat base change, Ext descent, short exact sequence, primary torsion
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Function TensorProduct
open scoped Pointwise ChangeOfRings

namespace PaperLib

/-! ### Section 1: Closed-fibre persistence to ideal powers and base-change kernel divisibility -/

namespace Ideal
section Algebra
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]

/-- If a flat `R`-algebra `S` induces a bijection `R ⧸ I → S ⧸ IS`, then it induces a bijection
`R ⧸ J → S ⧸ JS` for every ideal `J` of `R` containing a power `I ^ n`. -/
theorem quotientMap_bijective_of_pow_le {I J : Ideal R}
    (hI : Bijective (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) {n : ℕ} (hIJ : I ^ n ≤ J) :
    Bijective (Ideal.quotientMap (J.map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map) := by
  have hprim : I.primaryComponent (R ⧸ J) = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine (I.primaryComponent_mem _ _).mpr
      ⟨n, (Submodule.mem_torsionBySet_iff _ _).mpr fun a ↦ ?_⟩
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (hIJ a.2)
  have hmk := TauCeti.tensorProduct_mk_bijective_of_primaryComponent_eq_top (S := S) hI hprim
  let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S J).symm
  have hcomp : ⇑e ∘ ⇑(TensorProduct.mk R S (R ⧸ J) 1) =
      ⇑(Ideal.quotientMap (J.map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map) := by
    ext x; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x; simp [e, Algebra.smul_def]
  rw [← hcomp]
  exact e.bijective.comp hmk

/-- If a flat `R`-algebra `S` induces a bijection `R ⧸ I → S ⧸ IS`, then it induces a bijection
`R ⧸ I ^ n → S ⧸ (I ^ n)S` for every `n : ℕ`. -/
theorem quotientMap_pow_bijective {I : Ideal R}
    (hI : Bijective (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) (n : ℕ) :
    Bijective (Ideal.quotientMap ((I ^ n).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map) :=
  quotientMap_bijective_of_pow_le hI le_rfl

/-- If a flat `R`-algebra `S` induces a bijection `R ⧸ I → S ⧸ IS`, then the canonical quotient map
`R ⧸ I ^ n → S ⧸ (IS) ^ n` is bijective for every `n : ℕ`. -/
theorem quotientMap_map_pow_bijective {I : Ideal R}
    (hI : Bijective (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) (n : ℕ) :
    Bijective (Ideal.quotientMap ((I.map (algebraMap R S)) ^ n) (algebraMap R S)
      ((Ideal.pow_right_mono Ideal.le_comap_map n).trans (Ideal.le_comap_pow _ n))) := by
  have hbij := quotientMap_pow_bijective hI n
  let eqv := Ideal.quotEquivOfEq (Ideal.map_pow (algebraMap R S) I n)
  have hcomp : ⇑eqv ∘ ⇑(Ideal.quotientMap ((I ^ n).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map) =
      ⇑(Ideal.quotientMap ((I.map (algebraMap R S)) ^ n) (algebraMap R S)
        ((Ideal.pow_right_mono Ideal.le_comap_map n).trans (Ideal.le_comap_pow _ n))) := by
    ext x; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
  rw [← hcomp]; exact eqv.bijective.comp hbij

/-- The canonical `R`-algebra equivalence `(R ⧸ I ^ n) ≃ₐ[R] (S ⧸ (I.map (algebraMap R S)) ^ n)`
induced by a flat `R`-algebra `S` with `R ⧸ I ≅ S ⧸ IS`. -/
def quotientPowAlgEquiv {I : Ideal R}
    (hI : Bijective (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) (n : ℕ) :
    (R ⧸ I ^ n) ≃ₐ[R] (S ⧸ (I.map (algebraMap R S)) ^ n) :=
  AlgEquiv.ofBijective
    (Ideal.quotientMapₐ ((I.map (algebraMap R S)) ^ n) (Algebra.ofId R S)
      ((Ideal.pow_right_mono Ideal.le_comap_map n).trans (Ideal.le_comap_pow _ n)))
    (by
      convert quotientMap_map_pow_bijective hI n using 1
      ext x; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x; simp)

/-- Definitional unfolding of `PaperLib.Ideal.quotientPowAlgEquiv` via `Ideal.quotientMapₐ`. -/
theorem quotientPowAlgEquiv_def {I : Ideal R}
    (hI : Bijective (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) (n : ℕ) :
    (quotientPowAlgEquiv hI n).toAlgHom =
      Ideal.quotientMapₐ ((I.map (algebraMap R S)) ^ n) (Algebra.ofId R S)
        ((Ideal.pow_right_mono Ideal.le_comap_map n).trans (Ideal.le_comap_pow _ n)) := by
  ext x; rw [quotientPowAlgEquiv]; exact AlgEquiv.ofBijective_apply _ _ x

/-- Evaluation of `PaperLib.Ideal.quotientPowAlgEquiv` as `Ideal.quotientMap`. -/
@[simp, grind =] theorem quotientPowAlgEquiv_apply {I : Ideal R}
    (hI : Bijective (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) (n : ℕ) (x : R ⧸ I ^ n) :
    quotientPowAlgEquiv hI n x =
      Ideal.quotientMap ((I.map (algebraMap R S)) ^ n) (algebraMap R S)
        ((Ideal.pow_right_mono Ideal.le_comap_map n).trans (Ideal.le_comap_pow _ n)) x := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h := AlgHom.congr_fun (quotientPowAlgEquiv_def hI n) (Ideal.Quotient.mk (I ^ n) r)
  simpa using h

/-- `PaperLib.Ideal.quotientPowAlgEquiv` sends the residue class of `r` to that of
`algebraMap R S r`. -/
theorem quotientPowAlgEquiv_mk {I : Ideal R}
    (hI : Bijective (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) (n : ℕ) (r : R) :
    quotientPowAlgEquiv hI n (Ideal.Quotient.mk (I ^ n) r) =
      Ideal.Quotient.mk ((I.map (algebraMap R S)) ^ n) (algebraMap R S r) := by
  simp

/-- `(PaperLib.Ideal.quotientPowAlgEquiv hI n).symm` sends the class of `algebraMap R S r` to
`r`. -/
@[grind =] theorem quotientPowAlgEquiv_symm_mk {I : Ideal R}
    (hI : Bijective (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) (n : ℕ) (r : R) :
    (quotientPowAlgEquiv hI n).symm
        (Ideal.Quotient.mk ((I.map (algebraMap R S)) ^ n) (algebraMap R S r)) =
      Ideal.Quotient.mk (I ^ n) r :=
  (quotientPowAlgEquiv hI n).symm_apply_eq.mpr (by simp)

end Algebra

/-- Localization of a commutative ring `R` at a maximal ideal `m` induces a bijective residue map
`R ⧸ m → Localization.AtPrime m ⧸ m.map (algebraMap R (Localization.AtPrime m))`. -/
theorem quotientMap_atPrime_bijective_of_isMaximal {R : Type*} [CommRing R] (m : Ideal R)
    [hm : m.IsMaximal] :
    Bijective (Ideal.quotientMap (m.map (algebraMap R (Localization.AtPrime m)))
      (algebraMap R (Localization.AtPrime m)) Ideal.le_comap_map) := by
  refine ⟨Ideal.quotientMap_injective' fun r hr ↦ ?_, fun q ↦ ?_⟩
  · rw [Ideal.mem_comap, IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl] at hr
    obtain ⟨s, hs, hsr⟩ := hr
    exact (hm.isPrime.mul_mem_iff_mem_or_mem.mp hsr).resolve_left hs
  · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨⟨a, t, ht⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl s
    obtain ⟨u, i, hi, hui⟩ := hm.exists_inv ht
    refine ⟨Ideal.Quotient.mk m (u * a), ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
    have hunit := IsLocalization.map_units (Localization.AtPrime m) ⟨t, ht⟩
    rw [← Ideal.mul_unit_mem_iff_mem _ hunit, sub_mul, IsLocalization.mk'_spec, ← map_mul,
      ← map_sub]
    have hid : u * a * t - a = -a * i := by
      have hi' : u * t - 1 = -i := by linear_combination hui
      linear_combination a * hi'
    rw [hid, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hi)

end Ideal

namespace RingHom
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Ring-homomorphism form of `PaperLib.Ideal.quotientMap_bijective_of_pow_le`: a flat ring map
`f : R →+* S` inducing `R ⧸ I ≅ S ⧸ IS` also induces `R ⧸ J ≅ S ⧸ JS` whenever `I ^ n ≤ J`. -/
theorem quotientMap_bijective_of_pow_le (f : R →+* S) (hf : f.Flat) {I J : Ideal R}
    (hI : Bijective (Ideal.quotientMap (I.map f) f Ideal.le_comap_map))
    {n : ℕ} (hIJ : I ^ n ≤ J) :
    Bijective (Ideal.quotientMap (J.map f) f Ideal.le_comap_map) := by
  algebraize [f]; exact Ideal.quotientMap_bijective_of_pow_le hI hIJ

/-- Ring-homomorphism form of `PaperLib.Ideal.quotientMap_pow_bijective`: a flat ring map
`f : R →+* S` inducing `R ⧸ I ≅ S ⧸ IS` induces `R ⧸ I ^ n ≅ S ⧸ (I ^ n)S` for all `n : ℕ`. -/
theorem quotientMap_pow_bijective (f : R →+* S) (hf : f.Flat) {I : Ideal R}
    (hI : Bijective (Ideal.quotientMap (I.map f) f Ideal.le_comap_map)) (n : ℕ) :
    Bijective (Ideal.quotientMap ((I ^ n).map f) f Ideal.le_comap_map) :=
  quotientMap_bijective_of_pow_le f hf hI le_rfl

/-- Ring-homomorphism form of `PaperLib.Ideal.quotientMap_map_pow_bijective`:
`R ⧸ I ^ n → S ⧸ (IS) ^ n` is bijective for every `n : ℕ`. -/
theorem quotientMap_map_pow_bijective (f : R →+* S) (hf : f.Flat) {I : Ideal R}
    (hI : Bijective (Ideal.quotientMap (I.map f) f Ideal.le_comap_map)) (n : ℕ) :
    Bijective (Ideal.quotientMap ((I.map f) ^ n) f
      ((Ideal.pow_right_mono Ideal.le_comap_map n).trans (Ideal.le_comap_pow f n))) := by
  algebraize [f]; exact Ideal.quotientMap_map_pow_bijective hI n

/-- The canonical ring equivalence `(R ⧸ I ^ n) ≃+* (S ⧸ (I.map f) ^ n)` induced by a flat ring
homomorphism `f : R →+* S` preserving `R ⧸ I`. -/
def quotientPowRingEquiv (f : R →+* S) (hf : f.Flat) {I : Ideal R}
    (hI : Bijective (Ideal.quotientMap (I.map f) f Ideal.le_comap_map)) (n : ℕ) :
    (R ⧸ I ^ n) ≃+* (S ⧸ (I.map f) ^ n) :=
  RingEquiv.ofBijective
    (Ideal.quotientMap ((I.map f) ^ n) f
      ((Ideal.pow_right_mono Ideal.le_comap_map n).trans (Ideal.le_comap_pow f n)))
    (quotientMap_map_pow_bijective f hf hI n)

/-- Definitional unfolding of `PaperLib.RingHom.quotientPowRingEquiv`. -/
theorem quotientPowRingEquiv_def (f : R →+* S) (hf : f.Flat) {I : Ideal R}
    (hI : Bijective (Ideal.quotientMap (I.map f) f Ideal.le_comap_map)) (n : ℕ) :
    quotientPowRingEquiv f hf hI n =
      RingEquiv.ofBijective
        (Ideal.quotientMap ((I.map f) ^ n) f
          ((Ideal.pow_right_mono Ideal.le_comap_map n).trans (Ideal.le_comap_pow f n)))
        (quotientMap_map_pow_bijective f hf hI n) := by
  rfl

/-- Evaluation of `PaperLib.RingHom.quotientPowRingEquiv` as `Ideal.quotientMap`. -/
@[simp, grind =] theorem quotientPowRingEquiv_apply (f : R →+* S) (hf : f.Flat) {I : Ideal R}
    (hI : Bijective (Ideal.quotientMap (I.map f) f Ideal.le_comap_map)) (n : ℕ)
    (x : R ⧸ I ^ n) :
    quotientPowRingEquiv f hf hI n x =
      Ideal.quotientMap ((I.map f) ^ n) f
        ((Ideal.pow_right_mono Ideal.le_comap_map n).trans (Ideal.le_comap_pow f n)) x := by
  rw [quotientPowRingEquiv, RingEquiv.ofBijective_apply]

/-- `PaperLib.RingHom.quotientPowRingEquiv` sends the residue class of `r` to that of `f r`. -/
theorem quotientPowRingEquiv_mk (f : R →+* S) (hf : f.Flat) {I : Ideal R}
    (hI : Bijective (Ideal.quotientMap (I.map f) f Ideal.le_comap_map)) (n : ℕ) (r : R) :
    quotientPowRingEquiv f hf hI n (Ideal.Quotient.mk (I ^ n) r) =
      Ideal.Quotient.mk ((I.map f) ^ n) (f r) := by
  simp

/-- `(PaperLib.RingHom.quotientPowRingEquiv f hf hI n).symm` sends the class of `f r` back to
`r`. -/
@[simp, grind =] theorem quotientPowRingEquiv_symm_mk (f : R →+* S) (hf : f.Flat) {I : Ideal R}
    (hI : Bijective (Ideal.quotientMap (I.map f) f Ideal.le_comap_map)) (n : ℕ) (r : R) :
    (quotientPowRingEquiv f hf hI n).symm (Ideal.Quotient.mk ((I.map f) ^ n) (f r)) =
      Ideal.Quotient.mk (I ^ n) r :=
  (quotientPowRingEquiv f hf hI n).symm_apply_eq.mpr (by simp)

end RingHom

namespace FormalGlueing
section KernelDivisibility
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]

/-- For a flat `R`-algebra `S` and any `R`-module `N`, the kernel `K₀` of the canonical base-change
map `n ↦ 1 ⊗ₜ n : N →ₗ[R] S ⊗[R] N` vanishes after base change to `S`: `S ⊗[R] K₀` is a
subsingleton because `(TensorProduct.mk R S N 1).lTensor S` admits the scalar-multiplication
retraction `S ⊗[R] (S ⊗[R] N) →ₗ[R] S ⊗[R] N`. -/
theorem subsingleton_tensorProduct_ker_mk_one (N : Type*) [AddCommGroup N] [Module R N] :
    Subsingleton (S ⊗[R] LinearMap.ker (TensorProduct.mk R S N 1)) := by
  let K₀ := LinearMap.ker (TensorProduct.mk R S N 1)
  have hinj : Injective (K₀.subtype.lTensor S) :=
    Module.Flat.lTensor_preserves_injective_linearMap K₀.subtype K₀.injective_subtype
  let μ : S ⊗[R] (S ⊗[R] N) →ₗ[R] S ⊗[R] N :=
    TensorProduct.lift (Algebra.lsmul R R (A := S) (S ⊗[R] N)).toLinearMap
  have hμ (w : S ⊗[R] N) : μ ((TensorProduct.mk R S N 1).lTensor S w) = w := by
    induction w using TensorProduct.inductionOn with
    | tmul s n => simp [μ, smul_tmul']
    | add x y hx hy => simp [hx, hy]
  have hcomp : (TensorProduct.mk R S N 1) ∘ₗ K₀.subtype = 0 := LinearMap.ext fun k ↦ k.2
  have hcompS : (TensorProduct.mk R S N 1).lTensor S ∘ₗ K₀.subtype.lTensor S = 0 := by
    rw [← LinearMap.lTensor_comp, hcomp, LinearMap.lTensor_zero]
  refine subsingleton_of_forall_eq 0 fun z ↦ hinj ?_
  have hz : (TensorProduct.mk R S N 1).lTensor S (K₀.subtype.lTensor S z) = 0 :=
    LinearMap.congr_fun hcompS z
  rw [map_zero, ← hμ (K₀.subtype.lTensor S z), hz, map_zero]

/-- If `S` is a flat `R`-algebra with `R ⧸ I ≅ S ⧸ IS`, then for every `R`-module `N` and every
`n : ℕ`, the base-change kernel `K₀ = ker(N → S ⊗[R] N)` satisfies `I ^ n • K₀ = K₀`. -/
theorem pow_smul_top_ker_mk_one_eq_top {I : Ideal R}
    (hI : Bijective (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map))
    (N : Type*) [AddCommGroup N] [Module R N] (n : ℕ) :
    (I ^ n) • (⊤ : Submodule R (LinearMap.ker (TensorProduct.mk R S N 1))) = ⊤ := by
  let K₀ := LinearMap.ker (TensorProduct.mk R S N 1)
  have : Subsingleton (S ⊗[R] K₀) := subsingleton_tensorProduct_ker_mk_one (S := S) N
  let e1 : (R ⧸ I ^ n) ≃ₗ[R] (S ⧸ (I ^ n).map (algebraMap R S)) :=
    (AlgEquiv.ofBijective
      (Ideal.quotientMapₐ ((I ^ n).map (algebraMap R S)) (Algebra.ofId R S) Ideal.le_comap_map)
      (Ideal.quotientMap_pow_bijective hI n)).toLinearEquiv
  let e2 : (S ⧸ (I ^ n).map (algebraMap R S)) ≃ₗ[R] S ⊗[R] (R ⧸ I ^ n) :=
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot S (I ^ n)).restrictScalars
      R).toLinearEquiv
  let e3 : (S ⊗[R] (R ⧸ I ^ n)) ⊗[R] K₀ ≃ₗ[R] (S ⊗[R] K₀) ⊗[R] (R ⧸ I ^ n) :=
    (TensorProduct.assoc R S (R ⧸ I ^ n) K₀) ≪≫ₗ
      (TensorProduct.comm R (R ⧸ I ^ n) K₀).lTensor S ≪≫ₗ
      (TensorProduct.assoc R S K₀ (R ⧸ I ^ n)).symm
  have hsub : Subsingleton (K₀ ⧸ (I ^ n) • (⊤ : Submodule R K₀)) :=
    ((TensorProduct.quotTensorEquivQuotSMul K₀ (I ^ n)).symm ≪≫ₗ
      (e1.trans e2).rTensor K₀ ≪≫ₗ e3).subsingleton
  exact Submodule.Quotient.subsingleton_iff.mp hsub

/-- If `S` is a flat `R`-algebra with `R ⧸ I ≅ S ⧸ IS`, then for every ideal `J` containing some
power `I ^ n` and every `R`-module `N`, `K₀ = ker(N → S ⊗[R] N)` satisfies `J • K₀ = K₀`. -/
theorem smul_top_ker_mk_one_eq_top_of_pow_le {I J : Ideal R}
    (hI : Bijective (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) {n : ℕ} (hIJ : I ^ n ≤ J)
    (N : Type*) [AddCommGroup N] [Module R N] :
    J • (⊤ : Submodule R (LinearMap.ker (TensorProduct.mk R S N 1))) = ⊤ :=
  top_unique <| (pow_smul_top_ker_mk_one_eq_top (S := S) hI N n).symm.trans_le
    (Submodule.smul_mono_left hIJ)

/-- Principal-ideal specialization of
`PaperLib.FormalGlueing.pow_smul_top_ker_mk_one_eq_top`: if `S` is flat over `R` and
`R ⧸ (r) → S ⧸ (r)S` is bijective, then every element of `ker(N → S ⊗[R] N)` is divisible by
`r ^ n` inside `ker(N → S ⊗[R] N)` for every `n : ℕ`. -/
theorem exists_mem_ker_mk_one_pow_smul_eq {r : R}
    (hr : Bijective (Ideal.quotientMap ((Ideal.span {r}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map))
    {N : Type*} [AddCommGroup N] [Module R N]
    {x : N} (hx : x ∈ LinearMap.ker (TensorProduct.mk R S N 1)) (n : ℕ) :
    ∃ y ∈ LinearMap.ker (TensorProduct.mk R S N 1), r ^ n • y = x := by
  let K₀ := LinearMap.ker (TensorProduct.mk R S N 1)
  have htop := pow_smul_top_ker_mk_one_eq_top (S := S) hr N n
  have hmem : (⟨x, hx⟩ : K₀) ∈ (Ideal.span {r} ^ n) • (⊤ : Submodule R K₀) := by
    rw [htop]; exact Submodule.mem_top
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨y, _, hy⟩ := hmem
  exact ⟨y.1, y.2, congrArg Subtype.val hy⟩

end KernelDivisibility
end FormalGlueing

/-! ### Section 2: Exact-adjunction `Ext` factorization and cyclic `Ext¹` comparison -/

namespace CategoryTheory.Adjunction
universe w w' v v' u u'
variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasExt.{w} C] [HasExt.{w'} D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- For an adjunction `adj : F ⊣ G` between exact functors of abelian categories, postcomposing an
extension class `e : Ext X Y n` with the adjunction unit `adj.unit.app Y` and applying
`adj.extEquiv.symm` recovers `F.mapExtAddHom X Y n e`. -/
theorem extEquiv_symm_comp_mk₀_unit_app (adj : F ⊣ G) (X Y : C) (n : ℕ) (e : Ext.{w} X Y n) :
    adj.extEquiv.symm (e.comp (Ext.mk₀ (adj.unit.app Y)) (add_zero n)) =
      F.mapExtAddHom X Y n e := by
  rw [Adjunction.extEquiv_symm_apply, Functor.mapExtAddHom_apply,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc _ _ _ (add_zero n) (zero_add 0) (add_zero n),
    Ext.mk₀_comp_mk₀, adj.left_triangle_components, Ext.comp_mk₀_id]

end CategoryTheory.Adjunction

namespace RingHom
universe u
variable {R S : Type u} [CommRing R] [CommRing S]

/-- For a flat ring homomorphism `f : R →+* S` and a finitely generated ideal `J` of `R` such that
`R ⧸ J → S ⧸ JS` is bijective, scalar extension is bijective on `Ext¹_R(R ⧸ J, N)` for every
`R`-module `N`. Neither regularity of generators nor torsion-freeness of `N` is required. -/
theorem mapExt_one_bijective_quotient_of_fg (f : R →+* S) (hf : f.Flat)
    (J : Ideal R) (hJfg : J.FG)
    (hJ : Bijective (Ideal.quotientMap (J.map f) f Ideal.le_comap_map))
    (N : ModuleCat.{u} R) :
    let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
    Bijective ((ModuleCat.extendScalars f).mapExtAddHom (ModuleCat.of R (R ⧸ J)) N 1) := by
  algebraize [f]
  let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  obtain ⟨m, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hJfg
  let φ : Module.Dual R (Fin m → R) := Fintype.linearCombination R v
  have hrange : LinearMap.range φ = J := (Fintype.range_linearCombination R v).trans hv
  have hJ' : Bijective (Ideal.quotientMap
      (Ideal.map (algebraMap R S) (LinearMap.range φ)) (algebraMap R S) Ideal.le_comap_map) := by
    rwa [hrange]
  have hH := TauCeti.koszulComplex.homologyMap_coefficient_mk_one_bijective (S := S) φ N hJ' 1
  have hpost := TauCeti.koszulComplex.postcomp_ext_mk_one_bijective_of_cohomologyMap_bijective
    (S := S) φ hJ' N hH
  let adj : ModuleCat.extendScalars.{u, u, u} (algebraMap R S) ⊣
      ModuleCat.restrictScalars.{u, u, u} (algebraMap R S) :=
    ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap R S)
  let unitN : N ⟶ (ModuleCat.restrictScalars.{u, u, u} (algebraMap R S)).obj
      ((ModuleCat.extendScalars.{u, u, u} (algebraMap R S)).obj N) :=
    adj.unit.app N
  let eJ : ModuleCat.of R (R ⧸ J) ≅ ModuleCat.of R (R ⧸ LinearMap.range φ) :=
    (Submodule.quotEquivOfEq J (LinearMap.range φ) hrange.symm).toModuleIso
  let uIso : (ModuleCat.restrictScalars.{u, u, u} (algebraMap R S)).obj
      ((ModuleCat.extendScalars.{u, u, u} (algebraMap R S)).obj N) ≅
      ModuleCat.of R (S ⊗[R] N) :=
    (ModuleCat.restrictScalars.{u, u, u} (algebraMap R S)).mapIso
        (ModuleCat.extendScalarsAlgebraMapIso N) ≪≫
      ModuleCat.restrictScalarsAlgebraMapIso (R := R) (S := S) (S ⊗[R] N)
  have hunit : unitN ≫ uIso.hom = ModuleCat.ofHom (TensorProduct.mk R S N 1) := by
    apply ModuleCat.hom_ext
    ext n
    exact (ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := R) (S := S) (S ⊗[R] N) _).trans
      (ModuleCat.extendScalarsAlgebraMapIso_hom_tmul (R := R) (S := S) N 1 n)
  have hpost_unit : Bijective ((Ext.mk₀ unitN).postcomp (ModuleCat.of R (R ⧸ J)) (add_zero 1)) := by
    let t1 := TauCeti.extAddEquivOfIso eJ (Iso.refl N) 1
    let t2 := TauCeti.extAddEquivOfIso eJ.symm uIso.symm 1
    have hcomm : ⇑t2 ∘ ⇑((Ext.mk₀ (ModuleCat.ofHom (TensorProduct.mk R S N 1))).postcompOfLinear
        R (ModuleCat.of R (R ⧸ LinearMap.range φ)) (add_zero 1)) ∘ ⇑t1 =
        (Ext.mk₀ unitN).postcomp (ModuleCat.of R (R ⧸ J)) (add_zero 1) := by
      ext e
      simp only [Function.comp_apply, TauCeti.coe_postcompOfLinear, t1, t2,
        TauCeti.extAddEquivOfIso_apply, Iso.refl_hom, Ext.comp_mk₀_id, Iso.symm_inv]
      change (Ext.mk₀ eJ.hom).comp
        ((((Ext.mk₀ eJ.inv).comp e (zero_add 1)).comp
          (Ext.mk₀ (ModuleCat.ofHom (TensorProduct.mk R S N 1))) (add_zero 1)).comp
            (Ext.mk₀ uIso.inv) (add_zero 1)) (zero_add 1) =
        e.comp (Ext.mk₀ unitN) (add_zero 1)
      rw [Ext.comp_assoc _ _ _ (add_zero 1) (add_zero 0) (add_zero 1),
        Ext.mk₀_comp_mk₀, ← hunit, Category.assoc, uIso.hom_inv_id, Category.comp_id,
        ← Ext.comp_assoc _ _ _ (zero_add 1) (add_zero 1) (zero_add 1),
        ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
        Ext.mk₀_comp_mk₀, eJ.hom_inv_id, Ext.mk₀_id_comp]
    rw [← hcomm]
    exact t2.bijective.comp (hpost.comp t1.bijective)
  have := adj.isRightAdjoint
  have : PreservesFiniteLimits (ModuleCat.restrictScalars.{u, u, u} (algebraMap R S)) :=
    inferInstance
  have hmap : ⇑((ModuleCat.extendScalars (algebraMap R S)).mapExtAddHom
      (ModuleCat.of R (R ⧸ J)) N 1) =
      ⇑adj.extEquiv.symm ∘ (Ext.mk₀ unitN).postcomp (ModuleCat.of R (R ⧸ J)) (add_zero 1) := by
    ext e
    exact (CategoryTheory.Adjunction.extEquiv_symm_comp_mk₀_unit_app adj
      (ModuleCat.of R (R ⧸ J)) N 1 e).symm
  change Bijective ⇑((ModuleCat.extendScalars (algebraMap R S)).mapExtAddHom
    (ModuleCat.of R (R ⧸ J)) N 1)
  rw [hmap]; exact adj.extEquiv.symm.bijective.comp hpost_unit

/-! ### Section 3: Full Stacks Tag 05EG `Ext¹` bijectivity on `I`-power torsion sources -/

/-- Surjectivity half of Stacks Project Tag 05EG: for a flat ring map `f : R →+* S` inducing
`R ⧸ I ≅ S ⧸ IS` with finitely generated `I`, scalar extension is surjective on `Ext¹_R(M, N)` for
every `I`-power torsion `R`-module `M` and every `R`-module `N`. -/
theorem mapExt_one_surjective_of_primaryComponent_eq_top (f : R →+* S) (hf : f.Flat)
    (I : Ideal R) (hIfg : I.FG)
    (hI : Bijective (Ideal.quotientMap (I.map f) f Ideal.le_comap_map))
    (M N : ModuleCat.{u} R) (hM : I.primaryComponent M = ⊤) :
    let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
    Surjective ((ModuleCat.extendScalars f).mapExtAddHom M N 1) :=
  f.mapExt_one_surjective_of_quotient_pow hf I hIfg hI N
    (fun n ↦ (mapExt_one_bijective_quotient_of_fg f hf (I ^ n) hIfg.pow
      (quotientMap_pow_bijective f hf hI n) N).2)
    M hM

/-- The additive equivalence `Ext¹_R(M, N) ≃+ Ext¹_S(S ⊗_R M, S ⊗_R N)` induced by scalar extension
along a flat ring homomorphism `f : R →+* S` preserving `R ⧸ I` on an `I`-power torsion source `M`.
-/
def mapExtOneAddEquivOfPrimaryComponentEqTop (f : R →+* S) (hf : f.Flat)
    (I : Ideal R) (hIfg : I.FG)
    (hI : Bijective (Ideal.quotientMap (I.map f) f Ideal.le_comap_map))
    (M N : ModuleCat.{u} R) (hM : I.primaryComponent M = ⊤) :
    let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
    Ext M N 1 ≃+ Ext ((ModuleCat.extendScalars f).obj M) ((ModuleCat.extendScalars f).obj N) 1 :=
  let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  AddEquiv.ofBijective ((ModuleCat.extendScalars f).mapExtAddHom M N 1)
    (f.mapExt_one_bijective_of_primaryComponent_eq_top hf I hIfg hI M N hM)

/-- Definitional unfolding of `PaperLib.RingHom.mapExtOneAddEquivOfPrimaryComponentEqTop`. -/
theorem mapExtOneAddEquivOfPrimaryComponentEqTop_def (f : R →+* S) (hf : f.Flat)
    (I : Ideal R) (hIfg : I.FG)
    (hI : Bijective (Ideal.quotientMap (I.map f) f Ideal.le_comap_map))
    (M N : ModuleCat.{u} R) (hM : I.primaryComponent M = ⊤) :
    let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
    mapExtOneAddEquivOfPrimaryComponentEqTop f hf I hIfg hI M N hM =
      AddEquiv.ofBijective ((ModuleCat.extendScalars f).mapExtAddHom M N 1)
        (f.mapExt_one_bijective_of_primaryComponent_eq_top hf I hIfg hI M N hM) := by
  rfl

/-- Evaluation of `PaperLib.RingHom.mapExtOneAddEquivOfPrimaryComponentEqTop` via
`mapExtAddHom`. -/
@[simp, grind =] theorem mapExtOneAddEquivOfPrimaryComponentEqTop_apply (f : R →+* S) (hf : f.Flat)
    (I : Ideal R) (hIfg : I.FG)
    (hI : Bijective (Ideal.quotientMap (I.map f) f Ideal.le_comap_map))
    (M N : ModuleCat.{u} R) (hM : I.primaryComponent M = ⊤) (e : Ext M N 1)
    [PreservesFiniteLimits (ModuleCat.extendScalars f)] :
    mapExtOneAddEquivOfPrimaryComponentEqTop f hf I hIfg hI M N hM e =
      (ModuleCat.extendScalars f).mapExtAddHom M N 1 e := by
  rw [mapExtOneAddEquivOfPrimaryComponentEqTop, AddEquiv.ofBijective_apply]

/-- Left-inverse property of `PaperLib.RingHom.mapExtOneAddEquivOfPrimaryComponentEqTop` on
`Ext.mapExactFunctor`. -/
@[simp, grind =]
theorem mapExtOneAddEquivOfPrimaryComponentEqTop_symm_mapExactFunctor (f : R →+* S) (hf : f.Flat)
    (I : Ideal R) (hIfg : I.FG)
    (hI : Bijective (Ideal.quotientMap (I.map f) f Ideal.le_comap_map))
    (M N : ModuleCat.{u} R) (hM : I.primaryComponent M = ⊤) (e : Ext M N 1)
    [PreservesFiniteLimits (ModuleCat.extendScalars f)] :
    (mapExtOneAddEquivOfPrimaryComponentEqTop f hf I hIfg hI M N hM).symm
        (e.mapExactFunctor (ModuleCat.extendScalars f)) = e :=
  (mapExtOneAddEquivOfPrimaryComponentEqTop f hf I hIfg hI M N hM).symm_apply_eq.mpr
    (mapExtOneAddEquivOfPrimaryComponentEqTop_apply f hf I hIfg hI M N hM e).symm

/-! ### Section 4: Categorical and concrete `IsBaseChange` short exact sequence descent -/

/-- **Categorical short exact sequence descent.** Let `f : R →+* S` be a flat ring homomorphism
inducing `R ⧸ I ≅ S ⧸ IS` with finitely generated `I`. Every short exact sequence
`0 ⟶ F(Y) ⟶ E ⟶ F(X) ⟶ 0` in `ModuleCat S` with `I`-power torsion `X` is isomorphic (fixing both
endpoints) to the scalar extension of a short exact sequence `0 ⟶ Y ⟶ E₀ ⟶ X ⟶ 0` in
`ModuleCat R`. -/
theorem exists_shortExact_extendScalars_of_primaryComponent_eq_top (f : R →+* S) (hf : f.Flat)
    (I : Ideal R) (hIfg : I.FG)
    (hI : Bijective (Ideal.quotientMap (I.map f) f Ideal.le_comap_map))
    (X Y : ModuleCat.{u} R) (hX : I.primaryComponent X = ⊤)
    {E : ModuleCat.{u} S}
    (i : (ModuleCat.extendScalars f).obj Y ⟶ E)
    (p : E ⟶ (ModuleCat.extendScalars f).obj X)
    (hip : i ≫ p = 0)
    (hT : (ShortComplex.mk i p hip).ShortExact) :
    ∃ (E₀ : ModuleCat.{u} R) (i₀ : Y ⟶ E₀) (p₀ : E₀ ⟶ X) (hi₀p₀ : i₀ ≫ p₀ = 0)
      (_ : (ShortComplex.mk i₀ p₀ hi₀p₀).ShortExact)
      (e : (ModuleCat.extendScalars f).obj E₀ ≅ E),
      (ModuleCat.extendScalars f).map i₀ ≫ e.hom = i ∧
        e.hom ≫ p = (ModuleCat.extendScalars f).map p₀ := by
  let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  exact (ModuleCat.extendScalars f).exists_shortExact_map_of_mapExt_one_surjective X Y
    (mapExt_one_surjective_of_primaryComponent_eq_top f hf I hIfg hI X Y hX) i p hip hT

/-- **Uniqueness up to extension isomorphism for short exact sequence descent.** Along a flat ring
homomorphism `f : R →+* S` inducing `R ⧸ I ≅ S ⧸ IS` with finitely generated `I`, two short exact
sequences in `ModuleCat R` with `I`-power torsion quotient `S₁.X₃` are isomorphic compatibly with
given endpoint isomorphisms `(a, c)` if and only if their scalar extensions to `ModuleCat S` are. -/
theorem exists_iso_shortExact_iff_extendScalars_of_primaryComponent_eq_top
    (f : R →+* S) (hf : f.Flat)
    (I : Ideal R) (hIfg : I.FG)
    (hI : Bijective (Ideal.quotientMap (I.map f) f Ideal.le_comap_map))
    {S₁ S₂ : ShortComplex (ModuleCat.{u} R)} (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    (hX : I.primaryComponent S₁.X₃ = ⊤) (a : S₁.X₁ ≅ S₂.X₁) (c : S₁.X₃ ≅ S₂.X₃) :
    let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
    (∃ e : S₁ ≅ S₂, e.hom.τ₁ = a.hom ∧ e.hom.τ₃ = c.hom) ↔
      (∃ e' : S₁.map (ModuleCat.extendScalars f) ≅ S₂.map (ModuleCat.extendScalars f),
        e'.hom.τ₁ = (ModuleCat.extendScalars f).map a.hom ∧
        e'.hom.τ₃ = (ModuleCat.extendScalars f).map c.hom) := by
  intro _
  let F := ModuleCat.extendScalars f
  change (∃ e : S₁ ≅ S₂, e.hom.τ₁ = a.hom ∧ e.hom.τ₃ = c.hom) ↔
    (∃ e' : S₁.map F ≅ S₂.map F, e'.hom.τ₁ = (F.mapIso a).hom ∧ e'.hom.τ₃ = (F.mapIso c).hom)
  rw [hS₁.exists_iso_iff_extClass_comp_eq hS₂ a c,
    (hS₁.map_of_exact F).exists_iso_iff_extClass_comp_eq (hS₂.map_of_exact F)
      (F.mapIso a) (F.mapIso c)]
  have hinj := f.mapExt_one_injective_of_primaryComponent_eq_top hf I hIfg hI S₁.X₃ S₂.X₁ hX
  refine ⟨fun h ↦ ?_, fun h ↦ hinj ?_⟩
  · simpa only [Functor.mapExtAddHom_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Ext.mapExactFunctor_extClass, Functor.mapIso_hom] using
      congrArg (F.mapExtAddHom S₁.X₃ S₂.X₁ 1) h
  · simpa only [Functor.mapExtAddHom_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Ext.mapExactFunctor_extClass, Functor.mapIso_hom] using h

end RingHom

namespace FormalGlueing
universe u
section AlgebraExt
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]

/-- Algebra form of `PaperLib.RingHom.mapExt_one_bijective_quotient_of_fg`: for a flat `R`-algebra
`S` and a finitely generated ideal `J` of `R` with `R ⧸ J ≅ S ⧸ JS`, scalar extension along
`algebraMap R S` is bijective on `Ext¹_R(R ⧸ J, N)`. -/
theorem mapExt_one_bijective_quotient_of_fg {J : Ideal R} (hJfg : J.FG)
    (hJ : Bijective (Ideal.quotientMap (J.map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map))
    (N : ModuleCat.{u} R) :
    let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
      (RingHom.flat_algebraMap_iff.mpr ‹Module.Flat R S›)
    Bijective ((ModuleCat.extendScalars (algebraMap R S)).mapExtAddHom
      (ModuleCat.of R (R ⧸ J)) N 1) :=
  RingHom.mapExt_one_bijective_quotient_of_fg (algebraMap R S)
    (RingHom.flat_algebraMap_iff.mpr ‹Module.Flat R S›) J hJfg hJ N

/-- Algebra form of `RingHom.mapExt_one_bijective_of_primaryComponent_eq_top`: for a flat
`R`-algebra `S` and a finitely generated ideal `I` with `R ⧸ I ≅ S ⧸ IS`, scalar extension along
`algebraMap R S` is bijective on `Ext¹_R(M, N)` for every `I`-power torsion module `M`. -/
theorem mapExt_one_bijective_of_primaryComponent_eq_top {I : Ideal R} (hIfg : I.FG)
    (hI : Bijective (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map))
    (M N : ModuleCat.{u} R) (hM : I.primaryComponent M = ⊤) :
    let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
      (RingHom.flat_algebraMap_iff.mpr ‹Module.Flat R S›)
    Bijective ((ModuleCat.extendScalars (algebraMap R S)).mapExtAddHom M N 1) :=
  RingHom.mapExt_one_bijective_of_primaryComponent_eq_top (algebraMap R S)
    (RingHom.flat_algebraMap_iff.mpr ‹Module.Flat R S›) I hIfg hI M N hM

/-- Algebra form of `PaperLib.RingHom.mapExtOneAddEquivOfPrimaryComponentEqTop`: the canonical
additive equivalence `Ext¹_R(M, N) ≃+ Ext¹_S(S ⊗_R M, S ⊗_R N)` for an `I`-power torsion
`R`-module `M`. -/
def mapExtOneAddEquivOfPrimaryComponentEqTop {I : Ideal R} (hIfg : I.FG)
    (hI : Bijective (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map))
    (M N : ModuleCat.{u} R) (hM : I.primaryComponent M = ⊤) :
    let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
      (RingHom.flat_algebraMap_iff.mpr ‹Module.Flat R S›)
    Ext M N 1 ≃+ Ext ((ModuleCat.extendScalars (algebraMap R S)).obj M)
      ((ModuleCat.extendScalars (algebraMap R S)).obj N) 1 :=
  RingHom.mapExtOneAddEquivOfPrimaryComponentEqTop (algebraMap R S)
    (RingHom.flat_algebraMap_iff.mpr ‹Module.Flat R S›) I hIfg hI M N hM

/-- Definitional unfolding of `PaperLib.FormalGlueing.mapExtOneAddEquivOfPrimaryComponentEqTop`. -/
theorem mapExtOneAddEquivOfPrimaryComponentEqTop_def {I : Ideal R} (hIfg : I.FG)
    (hI : Bijective (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map))
    (M N : ModuleCat.{u} R) (hM : I.primaryComponent M = ⊤) :
    let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
      (RingHom.flat_algebraMap_iff.mpr ‹Module.Flat R S›)
    mapExtOneAddEquivOfPrimaryComponentEqTop (S := S) hIfg hI M N hM =
      RingHom.mapExtOneAddEquivOfPrimaryComponentEqTop (algebraMap R S)
        (RingHom.flat_algebraMap_iff.mpr ‹Module.Flat R S›) I hIfg hI M N hM := by
  rfl

/-- Evaluation of `PaperLib.FormalGlueing.mapExtOneAddEquivOfPrimaryComponentEqTop` via
`mapExtAddHom`. -/
@[simp, grind =] theorem mapExtOneAddEquivOfPrimaryComponentEqTop_apply {I : Ideal R} (hIfg : I.FG)
    (hI : Bijective (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map))
    (M N : ModuleCat.{u} R) (hM : I.primaryComponent M = ⊤) (e : Ext M N 1)
    [PreservesFiniteLimits (ModuleCat.extendScalars (algebraMap R S))] :
    mapExtOneAddEquivOfPrimaryComponentEqTop (S := S) hIfg hI M N hM e =
      (ModuleCat.extendScalars (algebraMap R S)).mapExtAddHom M N 1 e := by
  rw [mapExtOneAddEquivOfPrimaryComponentEqTop,
    RingHom.mapExtOneAddEquivOfPrimaryComponentEqTop_apply]

/-- Left-inverse property of `PaperLib.FormalGlueing.mapExtOneAddEquivOfPrimaryComponentEqTop` on
`Ext.mapExactFunctor`. -/
@[simp, grind =]
theorem mapExtOneAddEquivOfPrimaryComponentEqTop_symm_mapExactFunctor {I : Ideal R} (hIfg : I.FG)
    (hI : Bijective (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map))
    (M N : ModuleCat.{u} R) (hM : I.primaryComponent M = ⊤) (e : Ext M N 1)
    [PreservesFiniteLimits (ModuleCat.extendScalars (algebraMap R S))] :
    (mapExtOneAddEquivOfPrimaryComponentEqTop (S := S) hIfg hI M N hM).symm
        (e.mapExactFunctor (ModuleCat.extendScalars (algebraMap R S))) = e :=
  (mapExtOneAddEquivOfPrimaryComponentEqTop (S := S) hIfg hI M N hM).symm_apply_eq.mpr
    (mapExtOneAddEquivOfPrimaryComponentEqTop_apply (S := S) hIfg hI M N hM e).symm

/-- Algebra form of
`PaperLib.RingHom.exists_iso_shortExact_iff_extendScalars_of_primaryComponent_eq_top`: short exact
sequences in `ModuleCat R` with `I`-power torsion quotient are isomorphic fixing endpoint
isomorphisms `(a, c)` if and only if their scalar extensions along `algebraMap R S` are. -/
theorem exists_iso_shortExact_iff_extendScalars_of_primaryComponent_eq_top {I : Ideal R}
    (hIfg : I.FG)
    (hI : Bijective (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map))
    {S₁ S₂ : ShortComplex (ModuleCat.{u} R)} (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    (hX : I.primaryComponent S₁.X₃ = ⊤) (a : S₁.X₁ ≅ S₂.X₁) (c : S₁.X₃ ≅ S₂.X₃) :
    (∃ e : S₁ ≅ S₂, e.hom.τ₁ = a.hom ∧ e.hom.τ₃ = c.hom) ↔
      (∃ e' : S₁.map (ModuleCat.extendScalars (algebraMap R S)) ≅
          S₂.map (ModuleCat.extendScalars (algebraMap R S)),
        e'.hom.τ₁ = (ModuleCat.extendScalars (algebraMap R S)).map a.hom ∧
        e'.hom.τ₃ = (ModuleCat.extendScalars (algebraMap R S)).map c.hom) :=
  RingHom.exists_iso_shortExact_iff_extendScalars_of_primaryComponent_eq_top (algebraMap R S)
    (RingHom.flat_algebraMap_iff.mpr ‹Module.Flat R S›) I hIfg hI hS₁ hS₂ hX a c

/-- **Concrete `IsBaseChange` short exact sequence descent.** Let `S` be a flat `R`-algebra and `I`
a finitely generated ideal of `R` such that `R ⧸ I → S ⧸ IS` is bijective. Let `K` be an `R`-module,
`N` a compatible `S`-module, and `ψ : K →ₗ[R] N` an `R`-linear map whose `S`-linearization
`ψ.liftBaseChange S : S ⊗[R] K →ₗ[S] N` is injective with `(I.map (algebraMap R S))`-power torsion
cokernel `Q = N ⧸ range(ψ.liftBaseChange S)`. Then there exist an `R`-module `E₀`, a short exact
sequence `0 → K →ᵢ₀ E₀ →ₚ₀ Q → 0` of `R`-modules, and an `R`-linear map `h : E₀ →ₗ[R] N` exhibiting
`N` as the base change of `E₀` (`IsBaseChange S h`) compatibly with `ψ` and the quotient projection
`N → Q`. -/
theorem exists_shortExact_isBaseChange_of_primaryComponent_coker_eq_top {I : Ideal R}
    (hIfg : I.FG)
    (hI : Bijective (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map))
    {K N : Type u} [AddCommGroup K] [Module R K] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] (ψ : K →ₗ[R] N)
    (hψ_inj : Injective (ψ.liftBaseChange S))
    (hQ : (I.map (algebraMap R S)).primaryComponent
      (N ⧸ LinearMap.range (ψ.liftBaseChange S)) = ⊤) :
    ∃ (E₀ : Type u) (_ : AddCommGroup E₀) (_ : Module R E₀)
      (i₀ : K →ₗ[R] E₀)
      (p₀ : E₀ →ₗ[R] N ⧸ LinearMap.range (ψ.liftBaseChange S))
      (h : E₀ →ₗ[R] N),
      Injective i₀ ∧ Surjective p₀ ∧ Function.Exact i₀ p₀ ∧
        IsBaseChange S h ∧ h ∘ₗ i₀ = ψ ∧
        ((LinearMap.range (ψ.liftBaseChange S)).mkQ.restrictScalars R) ∘ₗ h = p₀ := by
  let hf : (algebraMap R S).Flat := RingHom.flat_algebraMap_iff.mpr ‹Module.Flat R S›
  let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let Q := N ⧸ LinearMap.range (ψ.liftBaseChange S)
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R S)
  let G := ModuleCat.restrictScalars.{u, u, u} (algebraMap R S)
  have hQ_R : I.primaryComponent Q = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem _ _ _).mp (hQ ▸ Submodule.mem_top : x ∈ _)
    refine (Ideal.primaryComponent_mem _ _ _).mpr
      ⟨n, (Submodule.mem_torsionBySet_iff _ _).mpr fun a ↦ ?_⟩
    rw [← algebraMap_smul S]
    exact (Submodule.mem_torsionBySet_iff _ _).mp hn
      ⟨_, Ideal.map_pow (algebraMap R S) I n ▸ Ideal.mem_map_of_mem _ a.2⟩
  have hQ_bc : IsBaseChange S ((LinearMap.id : Q →ₗ[S] Q).restrictScalars R) :=
    TauCeti.isBaseChange_of_primaryComponent_eq_top hI hQ
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap R S)
  let cQ_hom : F.obj (ModuleCat.of R Q) ⟶ ModuleCat.of S Q :=
    (adj.homEquiv (ModuleCat.of R Q) (ModuleCat.of S Q)).symm
      (ModuleCat.ofHom ((LinearMap.id : Q →ₗ[S] Q).restrictScalars R) ≫
        (ModuleCat.restrictScalarsAlgebraMapIso (R := R) (S := S) Q).inv)
  have : IsIso cQ_hom :=
    ModuleCat.isIso_extendRestrictScalarsAdj_homEquiv_symm_of_isBaseChange hQ_bc
  let cQ : F.obj (ModuleCat.of R Q) ≅ ModuleCat.of S Q := asIso cQ_hom
  let cK : F.obj (ModuleCat.of R K) ≅ ModuleCat.of S (S ⊗[R] K) :=
    ModuleCat.extendScalarsAlgebraMapIso (ModuleCat.of R K)
  let iS : ModuleCat.of S (S ⊗[R] K) ⟶ ModuleCat.of S N :=
    ModuleCat.ofHom (ψ.liftBaseChange S)
  let pS : ModuleCat.of S N ⟶ ModuleCat.of S Q :=
    ModuleCat.ofHom (LinearMap.range (ψ.liftBaseChange S)).mkQ
  have hiSpS : iS ≫ pS = 0 := ModuleCat.hom_ext (LinearMap.range_mkQ_comp (ψ.liftBaseChange S))
  have hSES_S : (ShortComplex.mk iS pS hiSpS).ShortExact :=
    ModuleCat.shortComplex_shortExact _
      (LinearMap.exact_iff.mpr (Submodule.ker_mkQ (LinearMap.range (ψ.liftBaseChange S))))
      hψ_inj (Submodule.mkQ_surjective _)
  let i' : F.obj (ModuleCat.of R K) ⟶ ModuleCat.of S N := cK.hom ≫ iS
  let p' : ModuleCat.of S N ⟶ F.obj (ModuleCat.of R Q) := pS ≫ cQ.inv
  have hi'p' : i' ≫ p' = 0 := by simp [i', p', reassoc_of% hiSpS]
  have hSES' : (ShortComplex.mk i' p' hi'p').ShortExact :=
    ShortComplex.shortExact_of_iso (S₁ := ShortComplex.mk iS pS hiSpS)
      (ShortComplex.isoMk cK.symm (Iso.refl _) cQ.symm (by simp [i']) (by simp [p'])) hSES_S
  obtain ⟨E₀, i₀_cat, p₀_cat, hi₀p₀, hSES₀, e, hi_comm, hp_comm⟩ :=
    RingHom.exists_shortExact_extendScalars_of_primaryComponent_eq_top
      (algebraMap R S) hf I hIfg hI (ModuleCat.of R Q) (ModuleCat.of R K) hQ_R
      i' p' hi'p' hSES'
  let h_cat : E₀ ⟶ ModuleCat.of R N :=
    adj.homEquiv E₀ (ModuleCat.of S N) e.hom ≫
      (ModuleCat.restrictScalarsAlgebraMapIso (R := R) (S := S) N).hom
  let h : E₀ →ₗ[R] N := h_cat.hom
  have hh_bc : IsBaseChange S h := by
    let hEquiv : S ⊗[R] E₀ ≃ₗ[S] N :=
      (ModuleCat.extendScalarsAlgebraMapIso E₀).symm.toLinearEquiv.trans e.toLinearEquiv
    refine IsBaseChange.of_equiv hEquiv fun x ↦ ?_
    exact (congrArg e.hom (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul E₀ 1 x)).trans
      ((ModuleCat.extendRestrictScalarsAdj_homEquiv_apply e.hom x).symm.trans
        (ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := R) (S := S) N _).symm)
  refine ⟨E₀, inferInstance, inferInstance, i₀_cat.hom, p₀_cat.hom, h, ?_, ?_, ?_, hh_bc, ?_, ?_⟩
  · exact hSES₀.moduleCat_injective_f
  · exact hSES₀.moduleCat_surjective_g
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSES₀.exact
  · rw [← ModuleCat.hom_comp, ← ModuleCat.hom_ofHom ψ]; congr 1
    have h1 : i₀_cat ≫ adj.homEquiv E₀ (ModuleCat.of S N) e.hom =
        adj.homEquiv (ModuleCat.of R K) (ModuleCat.of S N) i' := by
      rw [← Adjunction.homEquiv_naturality_left, hi_comm]
    rw [show i₀_cat ≫ h_cat = (i₀_cat ≫ adj.homEquiv E₀ (ModuleCat.of S N) e.hom) ≫
      (ModuleCat.restrictScalarsAlgebraMapIso (R := R) (S := S) N).hom from
        (Category.assoc _ _ _).symm, h1]
    apply ModuleCat.hom_ext; ext k
    exact (ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := R) (S := S) N _).trans
      ((ModuleCat.extendRestrictScalarsAdj_homEquiv_apply i' k).trans
        ((congrArg (ψ.liftBaseChange S)
          (ModuleCat.extendScalarsAlgebraMapIso_hom_tmul (ModuleCat.of R K) 1 k)).trans
          (by simp)))
  · rw [← ModuleCat.hom_ofHom ((LinearMap.range (ψ.liftBaseChange S)).mkQ.restrictScalars R),
      ← ModuleCat.hom_comp]; congr 1
    have hmkQ : (ModuleCat.restrictScalarsAlgebraMapIso (R := R) (S := S) N).hom ≫
        ModuleCat.ofHom ((LinearMap.range (ψ.liftBaseChange S)).mkQ.restrictScalars R) =
        G.map pS ≫ (ModuleCat.restrictScalarsAlgebraMapIso (R := R) (S := S) Q).hom := by
      apply ModuleCat.hom_ext; ext x
      have hxN := ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := R) (S := S) N (x : N)
      have hxQ := ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := R) (S := S) Q
        ((LinearMap.range (ψ.liftBaseChange S)).mkQ (x : N))
      exact (congrArg (LinearMap.range (ψ.liftBaseChange S)).mkQ hxN).trans hxQ.symm
    have hp_comm' : e.hom ≫ pS = F.map p₀_cat ≫ cQ.hom := by
      simpa [p', Category.assoc] using hp_comm =≫ cQ.hom
    have h2 : adj.homEquiv E₀ (ModuleCat.of S Q) (e.hom ≫ pS) =
        p₀_cat ≫ adj.homEquiv (ModuleCat.of R Q) (ModuleCat.of S Q) cQ_hom := by
      rw [hp_comm', Adjunction.homEquiv_naturality_left]; rfl
    let mkQ_R := (LinearMap.range (ψ.liftBaseChange S)).mkQ.restrictScalars R
    rw [show h_cat ≫ ModuleCat.ofHom mkQ_R =
        adj.homEquiv E₀ (ModuleCat.of S N) e.hom ≫
          ((ModuleCat.restrictScalarsAlgebraMapIso (R := R) (S := S) N).hom ≫
            ModuleCat.ofHom mkQ_R) from
          Category.assoc _ _ _,
      hmkQ, ← Category.assoc, ← Adjunction.homEquiv_naturality_right, h2,
      Equiv.apply_symm_apply]; simp

end AlgebraExt

/-! ### Section 5: Non-vacuity witnesses over `ℤ` and `Localization.AtPrime (Ideal.span {2})` -/

section NonVacuityWitnesses

private lemma quotientMap_int_atPrime_two_bijective :
    let _ : (Ideal.span {(2 : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
    Bijective (Ideal.quotientMap
      ((Ideal.span {(2 : ℤ)}).map
        (algebraMap ℤ (Localization.AtPrime (Ideal.span {(2 : ℤ)}))))
      (algebraMap ℤ (Localization.AtPrime (Ideal.span {(2 : ℤ)})))
      Ideal.le_comap_map) := by
  let _ : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible
  exact Ideal.quotientMap_atPrime_bijective_of_isMaximal (Ideal.span {(2 : ℤ)})

private lemma flat_algebraMap_int_atPrime_two :
    let _ : (Ideal.span {(2 : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
    (algebraMap ℤ (Localization.AtPrime (Ideal.span {(2 : ℤ)}))).Flat := by
  let _ : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
  exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (Ideal.span {(2 : ℤ)}).primeCompl)

-- Nontriviality witness for `RingHom.mapExt_one_bijective_of_primaryComponent_eq_top`
-- over `ℤ` and `Localization.AtPrime (Ideal.span {(2 : ℤ)})`.
example :
    let _ : (Ideal.span {(2 : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
    let _ := ModuleCat.preservesFiniteLimits_extendScalars_of_flat flat_algebraMap_int_atPrime_two
    ∃ (e : Ext (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})) (ModuleCat.of ℤ ℤ) 1),
      e ≠ 0 ∧
        (ModuleCat.extendScalars
          (algebraMap ℤ (Localization.AtPrime (Ideal.span {(2 : ℤ)})))).mapExtAddHom
          (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})) (ModuleCat.of ℤ ℤ) 1 e ≠ 0 := by
  let _ : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
  let P2 : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let S := Localization.AtPrime P2
  let f : ℤ →+* S := algebraMap ℤ S
  let hf : f.Flat := flat_algebraMap_int_atPrime_two
  let _ := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let i : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
  let p : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ℤ ⧸ P2) := ModuleCat.ofHom P2.mkQ
  have hip : i ≫ p = 0 := by
    apply ModuleCat.hom_ext; ext; change Ideal.Quotient.mk P2 ((2 : ℤ) * 1) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, mul_one]; exact Ideal.mem_span_singleton_self 2
  have hSES : (ShortComplex.mk i p hip).ShortExact := by
    refine ModuleCat.shortComplex_shortExact _ ?_ ?_ P2.mkQ_surjective
    · intro x; change Ideal.Quotient.mk P2 x = 0 ↔ ∃ y : ℤ, (2 : ℤ) * y = x
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, dvd_def]
      exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩
    · intro a b hab; have h2 : (2 : ℤ) • a = (2 : ℤ) • b := hab
      exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) (by simpa [zsmul_eq_mul] using h2)
  have he_ne : hSES.extClass ≠ 0 := by
    intro hzero
    obtain ⟨s, hs⟩ := Ext.covariant_sequence_exact₃ (ModuleCat.of ℤ (ℤ ⧸ P2)) hSES
      (Ext.mk₀ (𝟙 (ModuleCat.of ℤ (ℤ ⧸ P2)))) (n₁ := 1) rfl (by simp [hzero])
    obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective _ _).2 s
    have hsp : s ≫ p = 𝟙 (ModuleCat.of ℤ (ℤ ⧸ P2)) :=
      (Ext.mk₀_bijective _ _).1 (by simpa using hs)
    have hzero_mk : (2 : ℤ) • (Ideal.Quotient.mk P2 1 : ℤ ⧸ P2) = 0 := by
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self 2)
    have h2s : (2 : ℤ) * (s.hom (Ideal.Quotient.mk P2 1) : ℤ) = 0 := by
      have hs_smul := s.hom.map_smul (2 : ℤ) (Ideal.Quotient.mk P2 1)
      rw [hzero_mk, map_zero] at hs_smul; simpa [zsmul_eq_mul] using hs_smul.symm
    have hs0 : (s.hom (Ideal.Quotient.mk P2 1) : ℤ) = 0 :=
      (mul_eq_zero.mp h2s).resolve_left (by norm_num)
    have h1 := ConcreteCategory.congr_hom hsp (Ideal.Quotient.mk P2 1)
    change Ideal.Quotient.mk P2 (s.hom (Ideal.Quotient.mk P2 1) : ℤ) =
      Ideal.Quotient.mk P2 1 at h1
    rw [hs0, map_zero] at h1; have hmem := Ideal.Quotient.eq_zero_iff_mem.mp h1.symm
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hmem; omega
  have hprim : P2.primaryComponent (ℤ ⧸ P2) = ⊤ :=
    P2.primaryComponent_eq_top_of_le_annihilator fun r hr ↦
      Module.mem_annihilator.mpr fun q ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
          Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mul_mem_right _ _ hr
  have hfg : P2.FG := Submodule.fg_span_singleton 2
  have hbij := f.mapExt_one_bijective_of_primaryComponent_eq_top hf P2 hfg
    quotientMap_int_atPrime_two_bijective (ModuleCat.of ℤ (ℤ ⧸ P2)) (ModuleCat.of ℤ ℤ) hprim
  exact ⟨hSES.extClass, he_ne, fun h0 ↦ he_ne (hbij.1 (by rw [h0, map_zero]))⟩

-- Non-vacuity witness for
-- `PaperLib.FormalGlueing.exists_shortExact_isBaseChange_of_primaryComponent_coker_eq_top` on
-- `[Nontrivial]` carriers `R = ℤ` and `S = Localization.AtPrime (Ideal.span {(2 : ℤ)})`.
example :
    let _ : (Ideal.span {(2 : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
    let S := Localization.AtPrime (Ideal.span {(2 : ℤ)})
    let _ : Algebra ℤ S := Algebra.ofModule
      (fun r s t ↦ by simp [zsmul_eq_mul, mul_assoc])
      (fun r s t ↦ by simp [zsmul_eq_mul, mul_left_comm])
    let ψ : ℤ →ₗ[ℤ] S := LinearMap.toSpanSingleton ℤ S (2 : S)
    Nontrivial S ∧ Nontrivial (S ⧸ LinearMap.range (ψ.liftBaseChange S)) ∧
      ∃ (E₀ : Type) (_ : AddCommGroup E₀) (_ : Module ℤ E₀)
        (i₀ : ℤ →ₗ[ℤ] E₀)
        (p₀ : E₀ →ₗ[ℤ] S ⧸ LinearMap.range (ψ.liftBaseChange S))
        (h : E₀ →ₗ[ℤ] S),
        Injective i₀ ∧ Surjective p₀ ∧ Function.Exact i₀ p₀ ∧
          IsBaseChange S h ∧ h ∘ₗ i₀ = ψ ∧
          ((LinearMap.range (ψ.liftBaseChange S)).mkQ.restrictScalars ℤ) ∘ₗ h = p₀ := by
  let _ : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
  let S := Localization.AtPrime (Ideal.span {(2 : ℤ)})
  have h2_reg : ∀ s : S, (2 : S) * s = 0 → s = 0 := by
    intro s hs
    have hnd : (2 : ℤ) ∈ nonZeroDivisors ℤ := mem_nonZeroDivisors_of_ne_zero (by norm_num)
    have hreg := IsLocalization.map_nonZeroDivisors_le (Ideal.span {(2 : ℤ)}).primeCompl S
      (Submonoid.mem_map_of_mem _ hnd)
    rw [← map_ofNat (algebraMap ℤ S) 2] at hs
    exact mul_left_mem_nonZeroDivisors_eq_zero_iff hreg |>.mp hs
  let algLoc : Algebra ℤ S := inferInstance
  have hflat_loc : @Module.Flat ℤ S _ _ algLoc.toModule :=
    IsLocalization.flat S (Ideal.span {(2 : ℤ)}).primeCompl
  have hbij_loc : Bijective (Ideal.quotientMap ((Ideal.span {(2 : ℤ)}).map
      (@algebraMap ℤ S _ _ algLoc)) (@algebraMap ℤ S _ _ algLoc) Ideal.le_comap_map) :=
    quotientMap_int_atPrime_two_bijective
  let algZ : Algebra ℤ S := Algebra.ofModule
    (fun r s t ↦ by simp [zsmul_eq_mul, mul_assoc])
    (fun r s t ↦ by simp [zsmul_eq_mul, mul_left_comm])
  have halg_eq : algZ = algLoc := Subsingleton.elim algZ algLoc
  let _ : Algebra ℤ S := algZ
  have : Module.Flat ℤ S := by rwa [Subsingleton.elim (AddCommGroup.toIntModule S) algLoc.toModule]
  have hbij : Bijective (Ideal.quotientMap ((Ideal.span {(2 : ℤ)}).map (algebraMap ℤ S))
      (algebraMap ℤ S) Ideal.le_comap_map) := by
    have hmap : (@algebraMap ℤ S _ _ algZ) = (@algebraMap ℤ S _ _ algLoc) := by rw [halg_eq]
    have key : ∀ (g : ℤ →+* S), g = (@algebraMap ℤ S _ _ algLoc) →
        Bijective (Ideal.quotientMap ((Ideal.span {(2 : ℤ)}).map g) g Ideal.le_comap_map) := by
      rintro g rfl; exact hbij_loc
    exact key _ hmap
  let ψ : ℤ →ₗ[ℤ] S := LinearMap.toSpanSingleton ℤ S (2 : S)
  let fR : S ⊗[ℤ] ℤ →ₗ[S] S := (TensorProduct.AlgebraTensorModule.rid ℤ S S).toLinearMap
  have hψ_eq : ψ.liftBaseChange S = (2 : S) • fR := by
    refine TensorProduct.AlgebraTensorModule.ext fun s n ↦ ?_
    rw [LinearMap.liftBaseChange_tmul, LinearMap.toSpanSingleton_apply]
    have h1 : ((2 : S) • fR) (s ⊗ₜ[ℤ] n) = (2 : S) * (n • s) :=
      congrArg ((2 : S) * ·) (TensorProduct.AlgebraTensorModule.rid_tmul S n s)
    rw [h1, zsmul_eq_mul, zsmul_eq_mul, smul_eq_mul]; ring
  have hψ_inj : Injective (ψ.liftBaseChange S) := by
    rw [hψ_eq]; refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
    have hz0 : fR z = 0 := h2_reg (fR z) (by simpa [smul_eq_mul] using hz)
    exact (TensorProduct.AlgebraTensorModule.rid ℤ S S).injective hz0
  have hrange : LinearMap.range (ψ.liftBaseChange S) =
      (Ideal.span {(2 : ℤ)}).map (algebraMap ℤ S) := by
    ext s
    rw [hψ_eq, LinearMap.mem_range, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton]
    rw [map_ofNat (algebraMap ℤ S) 2]
    refine ⟨by rintro ⟨z, rfl⟩; exact ⟨fR z, by simp [smul_eq_mul]⟩, fun ⟨t, ht⟩ ↦ ?_⟩
    subst ht; refine ⟨t ⊗ₜ[ℤ] (1 : ℤ), ?_⟩
    have h1 : fR (t ⊗ₜ[ℤ] (1 : ℤ)) = (1 : ℤ) • t :=
      TensorProduct.AlgebraTensorModule.rid_tmul S 1 t
    rw [LinearMap.smul_apply, h1, one_smul, smul_eq_mul]
  have hQ_nontriv : Nontrivial (S ⧸ LinearMap.range (ψ.liftBaseChange S)) := by
    rw [hrange]
    have h01 : Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) (0 : ℤ) ≠
        Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 1 := by
      intro h0
      have hm : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := by simpa [Ideal.Quotient.eq] using h0.symm
      obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hm; omega
    exact ⟨⟨_, _, fun h ↦ h01 (hbij.1 h)⟩⟩
  have hQ_prim : ((Ideal.span {(2 : ℤ)}).map (algebraMap ℤ S)).primaryComponent
      (S ⧸ LinearMap.range (ψ.liftBaseChange S)) = ⊤ := by
    refine eq_top_iff.mpr fun q _ ↦ ?_
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine (Ideal.primaryComponent_mem _ _ _).mpr
      ⟨1, (Submodule.mem_torsionBySet_iff _ _).mpr fun a ↦ ?_⟩
    obtain ⟨r, hr⟩ := a; rw [pow_one] at hr
    rw [Subtype.coe_mk, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      hrange, smul_eq_mul]
    exact Ideal.mul_mem_right s _ hr
  exact ⟨inferInstance, hQ_nontriv,
    exists_shortExact_isBaseChange_of_primaryComponent_coker_eq_top
      (I := Ideal.span {(2 : ℤ)}) (Submodule.fg_span_singleton 2) hbij ψ hψ_inj hQ_prim⟩

end NonVacuityWitnesses
end FormalGlueing

end PaperLib
