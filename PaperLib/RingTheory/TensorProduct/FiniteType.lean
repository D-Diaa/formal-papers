module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.RingTheory.PiTensorProduct

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.Flat.Basic
import TauCeti.RingTheory.FiniteType.Tensor.PointSeparation
import TauCeti.RingTheory.FiniteType.Tensor.Product
import TauCeti.RingTheory.Spectrum.Prime.Point

/-!
# Finiteness Stability, Geometric Reducedness, and Bivariate Point Separation on Tensor Products

This module establishes the stability of algebra finiteness conditions under binary and finite
indexed tensor products, the persistence of reducedness and geometric reducedness under arbitrary
field extensions and reduced base change, schematic versus set-theoretic bivariate point separation
for tensor products of finite-type `k`-algebras, and a concrete purely inseparable counterexample
over the imperfect field `RatFunc (ZMod 2)` witnessing the failure of reducedness and set-theoretic
point separation on `A ⊗[k] A` without geometric reducedness.

Specifically:
1. **Tensor-product finiteness instances and universal product points**:
   * `PaperLib.Algebra.FiniteType.tensorProduct` and `PaperLib.Algebra.FiniteType.piTensorProduct`:
     `Algebra.FiniteType` is stable under binary tensor products `A ⊗[R] B` (for arbitrary possibly
     noncommutative `R`-algebras) and finite indexed tensor products `⨂[R] i, A i`.
   * `PaperLib.Algebra.FinitePresentation.tensorProduct` and
     `PaperLib.Algebra.EssFiniteType.tensorProduct`: `Algebra.FinitePresentation` and
     `Algebra.EssFiniteType` are stable under `A ⊗[R] B`.
   * `PaperLib.Algebra.TensorProduct.algHomEquivProd`: for any commutative `R`-algebra `C` and
     arbitrary (possibly noncommutative) `R`-algebras `A` and `B`, `C`-valued points of `A ⊗[R] B`
     correspond canonically to pairs in `(A →ₐ[R] C) × (B →ₐ[R] C)`.
2. **Persistence of reducedness and geometric reducedness**:
   * Over a field `k`, if `A` is a geometrically reduced commutative `k`-algebra, then `F ⊗[k] A`
     and `A ⊗[k] F` are reduced for *every* field extension `F` of `k` (algebraic or
     transcendental), and `A ⊗[k] B` is reduced for every reduced commutative `k`-algebra `B`
     (`PaperLib.Algebra.IsGeometricallyReduced.isReduced_field_tensorProduct`,
     `PaperLib.Algebra.IsGeometricallyReduced.isReduced_tensorProduct_field`,
     `PaperLib.Algebra.IsGeometricallyReduced.isReduced_tensorProduct`).
   * Over an **arbitrary commutative ring** `R`, if `A` is a geometrically reduced commutative
     `R`-algebra and `K` is *any* `R`-algebra that is a field, then `K ⊗[R] A` is reduced and
     geometrically reduced over `K`
     (`PaperLib.Algebra.IsGeometricallyReduced.isReduced_tensorProduct_of_field`,
     `PaperLib.Algebra.IsGeometricallyReduced.baseChange_field`), resolving the open TODO in
     `Mathlib.RingTheory.Nilpotent.GeometricallyReduced`.
   * Tensor products of geometrically reduced commutative `k`-algebras remain geometrically reduced
     (`PaperLib.Algebra.IsGeometricallyReduced.tensorProduct`).
3. **Schematic versus set-theoretic bivariate point separation**:
   * For reduced finite-type algebras `A` and `B` over *any* field `k` (even imperfect) and any
     algebraically closed extension `K` of `k`, schematic `K ⊗[k] K`-valued evaluations
     `Algebra.TensorProduct.map f g` separate elements of `A ⊗[k] B`
     (`PaperLib.Algebra.TensorProduct.eq_of_forall_map_algHom_eq`).
   * For arbitrary finite-type `k`-algebras `A` and `B`, an element `z : A ⊗[k] B` vanishes under
     every `K`-valued product point `Algebra.TensorProduct.productMap f g` if and only if `z` is
     nilpotent (`PaperLib.Algebra.TensorProduct.forall_productMap_eq_zero_iff_isNilpotent`);
     consequently, set-theoretic product points `(A →ₐ[k] K) × (B →ₐ[k] K)` separate `A ⊗[k] B`
     whenever `A ⊗[k] B` is reduced (`PaperLib.Algebra.TensorProduct.eq_of_forall_productMap_eq`),
     and in particular whenever `A` is geometrically reduced and `B` is reduced.
4. **Purely inseparable imperfect-field counterexample**:
   * Over `k = RatFunc (ZMod 2)`, the quadratic algebra `A = AdjoinRoot (X ^ 2 - C RatFunc.X)` is a
     field (hence reduced and of finite type over `k`), yet the diagonal tensor
     `z = root p ⊗ₜ 1 - 1 ⊗ₜ root p` in `A ⊗[k] A` satisfies `z ≠ 0` and `z ^ 2 = 0`, so
     `A ⊗[k] A` is not reduced and `z` vanishes under every `K`-valued `productMap f g` while
     remaining nonzero under schematic `map f g`.

## Main definitions

* `PaperLib.Algebra.TensorProduct.algHomEquivProd`: canonical equivalence
  `(A ⊗[R] B →ₐ[R] C) ≃ (A →ₐ[R] C) × (B →ₐ[R] C)` for commutative `C`.

## Main results

* `PaperLib.Algebra.FiniteType.tensorProduct`: `Algebra.FiniteType R (A ⊗[R] B)` for finite-type
  `R`-algebras.
* `PaperLib.Algebra.FiniteType.piTensorProduct`: `Algebra.FiniteType R (⨂[R] i, A i)` over a finite
  index type.
* `PaperLib.Algebra.FinitePresentation.tensorProduct`: `Algebra.FinitePresentation R (A ⊗[R] B)`
  for finitely presented commutative `R`-algebras.
* `PaperLib.Algebra.EssFiniteType.tensorProduct`: `Algebra.EssFiniteType R (A ⊗[R] B)` for
  essentially finite-type commutative `R`-algebras.
* `PaperLib.Algebra.TensorProduct.algHomEquivProd_def`,
  `PaperLib.Algebra.TensorProduct.algHomEquivProd_apply_fst`,
  `PaperLib.Algebra.TensorProduct.algHomEquivProd_apply_snd`,
  `PaperLib.Algebra.TensorProduct.algHomEquivProd_symm_apply`,
  `PaperLib.Algebra.TensorProduct.algHomEquivProd_symm_apply_tmul`: evaluation lemmas for
  `PaperLib.Algebra.TensorProduct.algHomEquivProd`.
* `PaperLib.Algebra.IsGeometricallyReduced.isReduced_field_tensorProduct`,
  `PaperLib.Algebra.IsGeometricallyReduced.isReduced_tensorProduct_field`: `F ⊗[k] A` and
  `A ⊗[k] F` are reduced for any field extension `F / k`.
* `PaperLib.Algebra.IsGeometricallyReduced.isReduced_tensorProduct_of_field`: `K ⊗[R] A` is reduced
  for any commutative ring `R`, geometrically reduced commutative `R`-algebra `A`, and field `K`
  over `R`.
* `PaperLib.Algebra.IsGeometricallyReduced.baseChange_field`: `K ⊗[R] A` is geometrically reduced
  over `K`.
* `PaperLib.Algebra.IsGeometricallyReduced.isReduced_tensorProduct`: `A ⊗[k] B` is reduced when `A`
  is geometrically reduced and `B` is reduced over a field `k`.
* `PaperLib.Algebra.IsGeometricallyReduced.tensorProduct`:
  `Algebra.IsGeometricallyReduced k (A ⊗[k] B)`.
* `PaperLib.Algebra.TensorProduct.eq_of_forall_map_algHom_eq`,
  `PaperLib.Algebra.TensorProduct.forall_map_algHom_eq_iff`: schematic bivariate point separation on
  `A ⊗[k] B` over an arbitrary field `k`.
* `PaperLib.Algebra.TensorProduct.forall_productMap_eq_zero_iff_isNilpotent`: the common kernel of
  all `K`-valued product points on `A ⊗[k] B` is the nilradical.
* `PaperLib.Algebra.TensorProduct.eq_of_forall_productMap_eq`,
  `PaperLib.Algebra.TensorProduct.forall_productMap_eq_iff`,
  `PaperLib.Algebra.TensorProduct.eq_of_forall_productMap_eq_of_isGeometricallyReduced`:
  set-theoretic bivariate point separation on reduced tensor products.
* `PaperLib.RatFunc.not_isSquare_X_zmod_two`: `RatFunc.X` is not a square in `RatFunc (ZMod 2)`.
* `PaperLib.Algebra.TensorProduct.imperfect_inseparable_tensorSquare_counterexample`: purely
  inseparable witness over `RatFunc (ZMod 2)` separating schematic from set-theoretic bivariate
  point determination.

## References

* N. Bourbaki, *Commutative Algebra. Chapters 1–7*, Springer-Verlag, Berlin, 1989,
  ISBN `3-540-19371-5`.
* Alexander Grothendieck and Jean A. Dieudonné, *Éléments de géométrie algébrique: I. Le langage
  des schémas*, Grundlehren der Mathematischen Wissenschaften, vol. 166, Springer, 1971,
  ISBN `978-3-540-05113-8`.
-/

public section

open scoped TensorProduct

namespace PaperLib

/-! ### Tensor-Product Finiteness Stability and Universal Product Points -/

section FinitenessStability

namespace Algebra.FiniteType

/-- The tensor product `A ⊗[R] B` of two finite-type `R`-algebras (not necessarily commutative) over
a commutative semiring `R` is of finite type over `R`. -/
scoped instance tensorProduct {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] [hA : Algebra.FiniteType R A] [hB : Algebra.FiniteType R B] :
    Algebra.FiniteType R (A ⊗[R] B) := by
  classical
  obtain ⟨s, hs⟩ := hA.out
  obtain ⟨t, ht⟩ := hB.out
  let iL : A →ₐ[R] A ⊗[R] B := Algebra.TensorProduct.includeLeft
  let iR : B →ₐ[R] A ⊗[R] B := Algebra.TensorProduct.includeRight
  let S : Finset (A ⊗[R] B) := s.image iL ∪ t.image iR
  refine ⟨⟨S, eq_top_iff.mpr ?_⟩⟩
  have hL : (⊤ : Subalgebra R A).map iL ≤ Algebra.adjoin R (S : Set (A ⊗[R] B)) := by
    rw [← hs, AlgHom.map_adjoin]
    refine Algebra.adjoin_mono ?_
    simp [S]
  have hR : (⊤ : Subalgebra R B).map iR ≤ Algebra.adjoin R (S : Set (A ⊗[R] B)) := by
    rw [← ht, AlgHom.map_adjoin]
    refine Algebra.adjoin_mono ?_
    simp [S]
  intro z htop
  clear htop
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    have ha := hL (Subalgebra.mem_map.mpr ⟨a, Algebra.mem_top, rfl⟩)
    have hb := hR (Subalgebra.mem_map.mpr ⟨b, Algebra.mem_top, rfl⟩)
    simpa [iL, iR, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul] using
      mul_mem ha hb
  | add x y hx hy => exact add_mem hx hy

/-- A finite indexed tensor product `⨂[R] i, A i` of finite-type commutative `R`-algebras over a
commutative semiring `R` is of finite type over `R`. -/
scoped instance piTensorProduct {R ι : Type*} [CommSemiring R] [Finite ι]
    {A : ι → Type*} [∀ i, CommSemiring (A i)] [∀ i, Algebra R (A i)]
    [∀ i, Algebra.FiniteType R (A i)] :
    Algebra.FiniteType R (⨂[R] i, A i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let S : Finset (⨂[R] i, A i) := Finset.univ.biUnion fun i ↦
    (Algebra.FiniteType.out (R := R) (A := A i)).choose.image (PiTensorProduct.singleAlgHom i)
  refine ⟨⟨S, eq_top_iff.mpr ?_⟩⟩
  have hi : ∀ i (a : A i),
      PiTensorProduct.singleAlgHom i a ∈ Algebra.adjoin R (S : Set (⨂[R] i, A i)) := by
    intro i a
    have htop := (Algebra.FiniteType.out (R := R) (A := A i)).choose_spec
    have hmap : (⊤ : Subalgebra R (A i)).map (PiTensorProduct.singleAlgHom i) ≤
        Algebra.adjoin R (S : Set (⨂[R] j, A j)) := by
      rw [← htop, AlgHom.map_adjoin]
      refine Algebra.adjoin_mono ?_
      rintro _ ⟨x, hx, rfl⟩
      simp only [S, Finset.coe_biUnion, Set.mem_iUnion₂]
      exact ⟨i, Finset.mem_univ i, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)⟩
    exact hmap (Subalgebra.mem_map.mpr ⟨a, Algebra.mem_top, rfl⟩)
  intro z htop
  clear htop
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    refine Subalgebra.smul_mem _ ?_ r
    have hprod : ∏ i : ι, PiTensorProduct.singleAlgHom i (x i) = PiTensorProduct.tprod R x := by
      simp_rw [PiTensorProduct.singleAlgHom_apply, ← PiTensorProduct.tprod_prod]
      congr 1
      ext j
      simp [MonoidHom.mulSingle_apply]
    rw [← hprod]
    exact prod_mem fun i _ ↦ hi i (x i)
  | add x y hx hy => exact add_mem hx hy

end Algebra.FiniteType

namespace Algebra.FinitePresentation

/-- The tensor product `A ⊗[R] B` of two finitely presented commutative `R`-algebras over a
commutative ring `R` is finitely presented over `R`. -/
scoped instance tensorProduct {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] [Algebra.FinitePresentation R A]
    [Algebra.FinitePresentation R B] :
    Algebra.FinitePresentation R (A ⊗[R] B) :=
  Algebra.FinitePresentation.trans R A (A ⊗[R] B)

end Algebra.FinitePresentation

namespace Algebra.EssFiniteType

/-- The tensor product `A ⊗[R] B` of two essentially finite-type commutative `R`-algebras over a
commutative ring `R` is essentially of finite type over `R`. -/
scoped instance tensorProduct {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] [Algebra.EssFiniteType R A]
    [Algebra.EssFiniteType R B] :
    Algebra.EssFiniteType R (A ⊗[R] B) :=
  Algebra.EssFiniteType.comp R A (A ⊗[R] B)

end Algebra.EssFiniteType

namespace Algebra.TensorProduct

/-- Universal product equivalence for `C`-valued `R`-algebra points of `A ⊗[R] B`: when the target
`R`-algebra `C` is commutative, `R`-algebra homomorphisms `A ⊗[R] B →ₐ[R] C` from arbitrary
(possibly noncommutative) `R`-algebras `A` and `B` correspond bijectively to pairs of `R`-algebra
homomorphisms `(A →ₐ[R] C) × (B →ₐ[R] C)`. -/
@[expose]
def algHomEquivProd (R A B C : Type*) [CommSemiring R] [Semiring A] [Semiring B] [CommSemiring C]
    [Algebra R A] [Algebra R B] [Algebra R C] :
    (A ⊗[R] B →ₐ[R] C) ≃ (A →ₐ[R] C) × (B →ₐ[R] C) where
  toFun φ := (φ.comp Algebra.TensorProduct.includeLeft, φ.comp Algebra.TensorProduct.includeRight)
  invFun p := Algebra.TensorProduct.lift p.1 p.2 fun _ _ ↦ Commute.all _ _
  left_inv φ := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Explicit definitional unfolding of `PaperLib.Algebra.TensorProduct.algHomEquivProd`. -/
theorem algHomEquivProd_def (R A B C : Type*) [CommSemiring R] [Semiring A] [Semiring B]
    [CommSemiring C] [Algebra R A] [Algebra R B] [Algebra R C] (φ : A ⊗[R] B →ₐ[R] C) :
    algHomEquivProd R A B C φ =
      (φ.comp Algebra.TensorProduct.includeLeft, φ.comp Algebra.TensorProduct.includeRight) :=
  rfl

/-- The first component of `PaperLib.Algebra.TensorProduct.algHomEquivProd R A B C φ` is
`φ.comp Algebra.TensorProduct.includeLeft`. -/
@[simp, grind =]
theorem algHomEquivProd_apply_fst {R A B C : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [CommSemiring C] [Algebra R A] [Algebra R B] [Algebra R C] (φ : A ⊗[R] B →ₐ[R] C) :
    (algHomEquivProd R A B C φ).1 = φ.comp Algebra.TensorProduct.includeLeft :=
  rfl

/-- The second component of `PaperLib.Algebra.TensorProduct.algHomEquivProd R A B C φ` is
`φ.comp Algebra.TensorProduct.includeRight`. -/
@[simp, grind =]
theorem algHomEquivProd_apply_snd {R A B C : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [CommSemiring C] [Algebra R A] [Algebra R B] [Algebra R C] (φ : A ⊗[R] B →ₐ[R] C) :
    (algHomEquivProd R A B C φ).2 = φ.comp Algebra.TensorProduct.includeRight :=
  rfl

/-- The inverse of `PaperLib.Algebra.TensorProduct.algHomEquivProd R A B C` sends a pair `p` to
`Algebra.TensorProduct.productMap p.1 p.2`. -/
theorem algHomEquivProd_symm_apply {R A B C : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [CommSemiring C] [Algebra R A] [Algebra R B] [Algebra R C]
    (p : (A →ₐ[R] C) × (B →ₐ[R] C)) :
    (algHomEquivProd R A B C).symm p = Algebra.TensorProduct.productMap p.1 p.2 :=
  rfl

/-- Evaluating `(Algebra.TensorProduct.algHomEquivProd R A B C).symm p` on a pure tensor
`a ⊗ₜ[R] b` yields `p.1 a * p.2 b`. -/
@[simp, grind =]
theorem algHomEquivProd_symm_apply_tmul {R A B C : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [CommSemiring C] [Algebra R A] [Algebra R B] [Algebra R C]
    (p : (A →ₐ[R] C) × (B →ₐ[R] C)) (a : A) (b : B) :
    (algHomEquivProd R A B C).symm p (a ⊗ₜ[R] b) = p.1 a * p.2 b :=
  rfl

end Algebra.TensorProduct

end FinitenessStability

/-! ### Persistence of Reducedness and Geometric Reducedness under Tensor Products -/

namespace Algebra.IsGeometricallyReduced

section OverField

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra.IsGeometricallyReduced k A]

/-- If `A` is a geometrically reduced commutative algebra over a field `k`, then `F ⊗[k] A` is
reduced for every field extension `F` of `k` (algebraic or transcendental). -/
theorem isReduced_field_tensorProduct (F : Type*) [Field F] [Algebra k F] :
    IsReduced (F ⊗[k] A) := by
  apply IsReduced.tensorProduct_of_flat_of_forall_fg
  intro B hB
  have : Algebra.FiniteType k B := ⟨B.fg_top.mpr hB⟩
  have : Algebra.IsGeometricallyReduced k B :=
    Algebra.IsGeometricallyReduced.of_injective B.val Subtype.val_injective
  let K := AlgebraicClosure k
  let Ω := AlgebraicClosure F
  let ι : K →ₐ[k] Ω := IsAlgClosed.lift
  let _ : Algebra K Ω := ι.toRingHom.toAlgebra
  have : IsScalarTower k K Ω := .of_algebraMap_eq fun r ↦ (ι.commutes r).symm
  have : IsReduced (K ⊗[k] B) := (Algebra.isGeometricallyReduced_field_iff k B).mp inferInstance
  have : Algebra.FiniteType K (K ⊗[k] B) := inferInstance
  have : IsReduced ((K ⊗[k] B) ⊗[K] Ω) :=
    TauCeti.instIsReducedTensorProductOfIsAlgClosed K (K ⊗[k] B) Ω
  let e : Ω ⊗[k] B ≃ₐ[K] (K ⊗[k] B) ⊗[K] Ω :=
    (Algebra.TensorProduct.cancelBaseChange k K K Ω B).symm.trans
      (Algebra.TensorProduct.comm K Ω (K ⊗[k] B))
  have : IsReduced (Ω ⊗[k] B) := isReduced_of_injective e e.injective
  exact isReduced_of_injective
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k F Ω) (AlgHom.id k B))
    (Module.Flat.rTensor_preserves_injective_linearMap _ (algebraMap F Ω).injective)

/-- Symmetric form of `Algebra.IsGeometricallyReduced.isReduced_field_tensorProduct`: `A ⊗[k] F` is
reduced for every field extension `F` of `k`. -/
theorem isReduced_tensorProduct_field (F : Type*) [Field F] [Algebra k F] :
    IsReduced (A ⊗[k] F) := by
  have := isReduced_field_tensorProduct (k := k) (A := A) F
  exact isReduced_of_injective (Algebra.TensorProduct.comm k A F)
    (Algebra.TensorProduct.comm k A F).injective

/-- If `A` is a geometrically reduced commutative `k`-algebra and `B` is any reduced commutative
`k`-algebra, then `A ⊗[k] B` is reduced. -/
theorem isReduced_tensorProduct (B : Type*) [CommRing B] [Algebra k B] [IsReduced B] :
    IsReduced (A ⊗[k] B) := by
  classical
  refine ⟨fun z hz ↦ ?_⟩
  apply (Algebra.TensorProduct.comm k A B).injective
  rw [map_zero]
  let ψ : ∀ p : PrimeSpectrum B,
      p.asIdeal.ResidueField →ₗ[k] ∀ q : PrimeSpectrum B, q.asIdeal.ResidueField :=
    fun p ↦ LinearMap.single k (fun q : PrimeSpectrum B ↦ q.asIdeal.ResidueField) p
  apply TauCeti.tensor_eq_zero_of_forall_rTensor_eq_zero
    (fun p : PrimeSpectrum B ↦ (ψ p).comp
      (IsScalarTower.toAlgHom k B p.asIdeal.ResidueField).toLinearMap)
    (fun b hb ↦ by
      have hmem : b ∈ nilradical B := by
        rw [nilradical_eq_sInf, Ideal.mem_sInf]
        intro I hI
        have : I.IsPrime := hI
        have hbp := congrFun (hb ⟨I, hI⟩) ⟨I, hI⟩
        simp only [ψ, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          IsScalarTower.toAlgHom_apply, LinearMap.coe_single, Pi.single_eq_same,
          Pi.zero_apply] at hbp
        exact (Ideal.algebraMap_residueField_eq_zero (I := I)).mp hbp
      rwa [nilradical_eq_zero, Ideal.zero_eq_bot, Submodule.mem_bot] at hmem)
  intro p
  have := isReduced_field_tensorProduct (k := k) (A := A) p.asIdeal.ResidueField
  let φ : B ⊗[k] A →ₐ[k] p.asIdeal.ResidueField ⊗[k] A :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k B p.asIdeal.ResidueField) (AlgHom.id k A)
  have hcomp :
      LinearMap.rTensor A
        ((ψ p).comp (IsScalarTower.toAlgHom k B p.asIdeal.ResidueField).toLinearMap) =
      (LinearMap.rTensor A (ψ p)).comp φ.toLinearMap := by
    ext b a
    rfl
  rw [DFunLike.congr_fun hcomp, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  have hφ0 : φ (Algebra.TensorProduct.comm k A B z) = 0 :=
    ((hz.map (Algebra.TensorProduct.comm k A B).toAlgHom).map φ).eq_zero
  rw [hφ0, map_zero]

/-- The tensor product `A ⊗[k] B` of two geometrically reduced commutative algebras over a field `k`
is geometrically reduced over `k`. -/
scoped instance tensorProduct (B : Type*) [CommRing B] [Algebra k B]
    [Algebra.IsGeometricallyReduced k B] :
    Algebra.IsGeometricallyReduced k (A ⊗[k] B) := by
  rw [Algebra.isGeometricallyReduced_field_iff]
  let K := AlgebraicClosure k
  have : IsReduced (K ⊗[k] B) := (Algebra.isGeometricallyReduced_field_iff k B).mp inferInstance
  have : IsReduced (A ⊗[k] (K ⊗[k] B)) :=
    isReduced_tensorProduct (k := k) (A := A) (K ⊗[k] B)
  exact isReduced_of_injective (Algebra.TensorProduct.leftComm k K A B)
    (Algebra.TensorProduct.leftComm k K A B).injective

end OverField

section OverCommRing

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra.IsGeometricallyReduced R A]

/-- If `A` is a geometrically reduced commutative algebra over an arbitrary commutative ring `R`,
then `K ⊗[R] A` is reduced for every `R`-algebra `K` that is a field (resolving the open TODO in
`Mathlib.RingTheory.Nilpotent.GeometricallyReduced`). -/
theorem isReduced_tensorProduct_of_field (K : Type*) [Field K] [Algebra R K] :
    IsReduced (K ⊗[R] A) := by
  set p : Ideal R := RingHom.ker (algebraMap R K)
  have hp : p.IsPrime := RingHom.ker_isPrime (algebraMap R K)
  obtain ⟨_, _⟩ := Ideal.exists_algebra_residueField_isScalarTower p rfl
  let κ := p.ResidueField
  let Ω := AlgebraicClosure κ
  have hgeom : Algebra.IsGeometricallyReduced κ (κ ⊗[R] A) := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_of_injective (Algebra.TensorProduct.cancelBaseChange R κ κ Ω A)
      (Algebra.TensorProduct.cancelBaseChange R κ κ Ω A).injective
  have : IsReduced (K ⊗[κ] (κ ⊗[R] A)) :=
    isReduced_field_tensorProduct (k := κ) (A := κ ⊗[R] A) K
  exact isReduced_of_injective (Algebra.TensorProduct.cancelBaseChange R κ K K A).symm
    (Algebra.TensorProduct.cancelBaseChange R κ K K A).symm.injective

/-- Base change of a geometrically reduced commutative `R`-algebra along any map from `R` to a field
`K` produces a geometrically reduced `K`-algebra `K ⊗[R] A`. -/
scoped instance baseChange_field (K : Type*) [Field K] [Algebra R K] :
    Algebra.IsGeometricallyReduced K (K ⊗[R] A) := by
  rw [Algebra.isGeometricallyReduced_field_iff]
  have : IsReduced (AlgebraicClosure K ⊗[R] A) :=
    isReduced_tensorProduct_of_field (R := R) (A := A) (AlgebraicClosure K)
  exact isReduced_of_injective
    (Algebra.TensorProduct.cancelBaseChange R K (AlgebraicClosure K) (AlgebraicClosure K) A)
    (Algebra.TensorProduct.cancelBaseChange R K (AlgebraicClosure K)
      (AlgebraicClosure K) A).injective

end OverCommRing

end Algebra.IsGeometricallyReduced

/-! ### Schematic vs. Set-Theoretic Bivariate Point Separation -/

namespace Algebra.TensorProduct

section BivariatePointSeparation

open scoped PaperLib.Algebra.FiniteType

variable {k A B K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
  [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
  [CommRing B] [Algebra k B] [Algebra.FiniteType k B]

/-- **Schematic bivariate point separation**: for reduced finite-type algebras `A` and `B` over an
arbitrary field `k` (even imperfect) and any algebraically closed extension `K` of `k`, two tensors
`z w : A ⊗[k] B` are equal whenever `Algebra.TensorProduct.map f g z =
Algebra.TensorProduct.map f g w` in `K ⊗[k] K` for all `f : A →ₐ[k] K` and `g : B →ₐ[k] K`. -/
theorem eq_of_forall_map_algHom_eq [IsReduced A] [IsReduced B] {z w : A ⊗[k] B}
    (h : ∀ (f : A →ₐ[k] K) (g : B →ₐ[k] K),
      Algebra.TensorProduct.map f g z = Algebra.TensorProduct.map f g w) :
    z = w := by
  refine TauCeti.tensor_eq_of_forall_map_algHom_eq (k := k) (K := K) fun f ↦ ?_
  apply (Algebra.TensorProduct.comm k K B).injective
  refine TauCeti.tensor_eq_of_forall_map_algHom_eq (k := k) (K := K) fun g ↦ ?_
  apply (Algebra.TensorProduct.comm k K K).injective
  have hcomp :
      ((Algebra.TensorProduct.comm k K K).toLinearMap.comp
        (_root_.TensorProduct.map g.toLinearMap LinearMap.id)).comp
        ((Algebra.TensorProduct.comm k K B).toLinearMap.comp
          (_root_.TensorProduct.map f.toLinearMap LinearMap.id)) =
      (Algebra.TensorProduct.map f g).toLinearMap := by
    ext a b
    rfl
  exact (DFunLike.congr_fun hcomp z).trans ((h f g).trans (DFunLike.congr_fun hcomp w).symm)

/-- Two tensors `z w : A ⊗[k] B` over reduced finite-type `k`-algebras are equal if and only if
`Algebra.TensorProduct.map f g z = Algebra.TensorProduct.map f g w` for all `f : A →ₐ[k] K` and
`g : B →ₐ[k] K`. -/
theorem forall_map_algHom_eq_iff [IsReduced A] [IsReduced B] {z w : A ⊗[k] B} :
    (∀ (f : A →ₐ[k] K) (g : B →ₐ[k] K),
      Algebra.TensorProduct.map f g z = Algebra.TensorProduct.map f g w) ↔ z = w :=
  ⟨eq_of_forall_map_algHom_eq, fun h _ _ ↦ h ▸ rfl⟩

/-- **Bivariate Nullstellensatz for product points**: for arbitrary finite-type `k`-algebras `A` and
`B` (with no reducedness assumptions), an element `z : A ⊗[k] B` vanishes under
`Algebra.TensorProduct.productMap f g : A ⊗[k] B →ₐ[k] K` for all `f : A →ₐ[k] K` and
`g : B →ₐ[k] K` if and only if `z` is nilpotent in `A ⊗[k] B`. -/
theorem forall_productMap_eq_zero_iff_isNilpotent (z : A ⊗[k] B) :
    (∀ (f : A →ₐ[k] K) (g : B →ₐ[k] K), Algebra.TensorProduct.productMap f g z = 0) ↔
      IsNilpotent z := by
  rw [← TauCeti.forall_algHom_apply_eq_zero_iff_isNilpotent (k := k) (K := K)]
  exact ⟨fun h φ ↦ h (φ.comp Algebra.TensorProduct.includeLeft)
      (φ.comp Algebra.TensorProduct.includeRight) ▸
      DFunLike.congr_fun ((algHomEquivProd k A B K).left_inv φ).symm z,
    fun h f g ↦ h (Algebra.TensorProduct.productMap f g)⟩

/-- **Set-theoretic bivariate point separation**: when `A ⊗[k] B` is reduced, `K`-valued product
points `Algebra.TensorProduct.productMap f g` separate elements of `A ⊗[k] B`. -/
theorem eq_of_forall_productMap_eq [IsReduced (A ⊗[k] B)] {z w : A ⊗[k] B}
    (h : ∀ (f : A →ₐ[k] K) (g : B →ₐ[k] K),
      Algebra.TensorProduct.productMap f g z = Algebra.TensorProduct.productMap f g w) :
    z = w := by
  apply sub_eq_zero.mp
  refine IsNilpotent.eq_zero
    ((forall_productMap_eq_zero_iff_isNilpotent (K := K) _).mp fun f g ↦ ?_)
  rw [map_sub, h f g, sub_self]

/-- When `A ⊗[k] B` is reduced, two tensors `z w : A ⊗[k] B` are equal if and only if
`Algebra.TensorProduct.productMap f g z = Algebra.TensorProduct.productMap f g w` for all
`f : A →ₐ[k] K` and `g : B →ₐ[k] K`. -/
theorem forall_productMap_eq_iff [IsReduced (A ⊗[k] B)] {z w : A ⊗[k] B} :
    (∀ (f : A →ₐ[k] K) (g : B →ₐ[k] K),
      Algebra.TensorProduct.productMap f g z = Algebra.TensorProduct.productMap f g w) ↔ z = w :=
  ⟨eq_of_forall_productMap_eq, fun h _ _ ↦ h ▸ rfl⟩

/-- When `A` is geometrically reduced and `B` is reduced (both of finite type over `k`), `K`-valued
product points `Algebra.TensorProduct.productMap f g` separate elements of `A ⊗[k] B`. -/
theorem eq_of_forall_productMap_eq_of_isGeometricallyReduced
    [Algebra.IsGeometricallyReduced k A] [IsReduced B] {z w : A ⊗[k] B}
    (h : ∀ (f : A →ₐ[k] K) (g : B →ₐ[k] K),
      Algebra.TensorProduct.productMap f g z = Algebra.TensorProduct.productMap f g w) :
    z = w := by
  have := Algebra.IsGeometricallyReduced.isReduced_tensorProduct (k := k) (A := A) B
  exact eq_of_forall_productMap_eq h

end BivariatePointSeparation

end Algebra.TensorProduct

/-! ### Purely Inseparable Imperfect-Field Counterexample -/

section ImperfectCounterexample

/-- The indeterminate `RatFunc.X` is not a square in the rational function field
`RatFunc (ZMod 2)`. -/
theorem RatFunc.not_isSquare_X_zmod_two :
    ¬ IsSquare (RatFunc.X : RatFunc (ZMod 2)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by simpa using hr)
  have hdeg := congrArg RatFunc.intDegree hr
  rw [RatFunc.intDegree_X, RatFunc.intDegree_mul hr0 hr0] at hdeg
  omega

namespace Algebra.TensorProduct

/-- **Purely inseparable imperfect-field counterexample**: over the imperfect field
`k = RatFunc (ZMod 2)`, let `p = X ^ 2 - C RatFunc.X : Polynomial k` and `A = AdjoinRoot p`. Then:
1. `A` is reduced and of finite type over `k` (in fact a quadratic field extension);
2. the diagonal tensor `z = root p ⊗ₜ 1 - 1 ⊗ₜ root p` in `A ⊗[k] A` satisfies `z ≠ 0` and
   `z ^ 2 = 0`, so `A ⊗[k] A` is not reduced;
3. for every algebraically closed extension `K` of `k`, `z` vanishes under every set-theoretic
   product evaluation `productMap f g : A ⊗[k] A →ₐ[k] K`, yet is detected (`map f g z ≠ 0`) by
   some schematic `K ⊗[k] K`-valued evaluation. -/
theorem imperfect_inseparable_tensorSquare_counterexample :
    let k := RatFunc (ZMod 2)
    let p : Polynomial k := Polynomial.X ^ 2 - Polynomial.C RatFunc.X
    let A := AdjoinRoot p
    let z : A ⊗[k] A := AdjoinRoot.root p ⊗ₜ[k] 1 - 1 ⊗ₜ[k] AdjoinRoot.root p
    IsReduced A ∧
      Algebra.FiniteType k A ∧
      z ≠ 0 ∧
      z ^ 2 = 0 ∧
      ¬ IsReduced (A ⊗[k] A) ∧
      ∀ (K : Type*) [Field K] [Algebra k K] [IsAlgClosed K],
        (∀ f g : A →ₐ[k] K, Algebra.TensorProduct.productMap f g z = 0) ∧
        (∃ f g : A →ₐ[k] K, Algebra.TensorProduct.map f g z ≠ 0) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro k p A z
  have hchark : CharP k 2 :=
    CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 2) k) 2 (by decide)
  have hdeg : p.natDegree = 2 := by
    dsimp [p]
    compute_degree!
  have hirr : Irreducible p := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun r hroot ↦ ?_
    · rw [hdeg]
      decide
    · rw [Polynomial.IsRoot.def] at hroot
      simp only [p, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero, sq] at hroot
      exact RatFunc.not_isSquare_X_zmod_two ⟨r, by simpa using hroot.symm⟩
  let _ : Fact (Irreducible p) := ⟨hirr⟩
  have hmonic : p.Monic := by
    dsimp [p]
    monicity!
  have hpb_dim : (AdjoinRoot.powerBasis hmonic.ne_zero).dim = 2 := by
    rw [AdjoinRoot.powerBasis_dim, hdeg]
  let idx0 : Fin (AdjoinRoot.powerBasis hmonic.ne_zero).dim := ⟨0, by omega⟩
  let idx1 : Fin (AdjoinRoot.powerBasis hmonic.ne_zero).dim := ⟨1, by omega⟩
  let φ : A →ₗ[k] k := (AdjoinRoot.powerBasis hmonic.ne_zero).basis.coord idx1
  have hφ1 : φ 1 = 0 := by
    have hb0 : (AdjoinRoot.powerBasis hmonic.ne_zero).basis idx0 = 1 := by
      simp [idx0, AdjoinRoot.powerBasis_gen]
    rw [← hb0, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
    simp [idx0, idx1]
  have hφroot : φ (AdjoinRoot.root p) = 1 := by
    have hb1 : (AdjoinRoot.powerBasis hmonic.ne_zero).basis idx1 = AdjoinRoot.root p := by
      simp [idx1, AdjoinRoot.powerBasis_gen]
    rw [← hb1, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hmap := congrArg (_root_.TensorProduct.lid k A ∘ LinearMap.rTensor A φ) hz0
    simp only [Function.comp_apply, map_zero, z, map_sub, LinearMap.rTensor_tmul, hφroot, hφ1,
      _root_.TensorProduct.lid_tmul, one_smul, zero_smul, sub_zero] at hmap
    exact one_ne_zero hmap
  have : Nontrivial (A ⊗[k] A) := ⟨⟨z, 0, hz_ne⟩⟩
  have hinj_alg : Function.Injective (algebraMap k (A ⊗[k] A)) :=
    RingHom.injective (algebraMap k (A ⊗[k] A))
  have hcharT : CharP (A ⊗[k] A) 2 := charP_of_injective_algebraMap hinj_alg 2
  have hz_sq : z ^ 2 = 0 := by
    have hroot_sq : (AdjoinRoot.root p) ^ 2 = algebraMap k A RatFunc.X := by
      have h0 := AdjoinRoot.eval₂_root p
      simp only [p, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h0
      rw [AdjoinRoot.algebraMap_eq]
      exact sub_eq_zero.mp h0
    rw [sub_pow_char, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow,
      hroot_sq, Algebra.TensorProduct.tmul_one_eq_one_tmul, sub_self]
  have hnot_red : ¬ IsReduced (A ⊗[k] A) := fun hred ↦
    hz_ne (hred.eq_zero z ⟨2, hz_sq⟩)
  refine ⟨inferInstance, inferInstance, hz_ne, hz_sq, hnot_red, ?_⟩
  intro K _ _ _
  refine ⟨(forall_productMap_eq_zero_iff_isNilpotent (k := k) (K := K) z).mpr ⟨2, hz_sq⟩, ?_⟩
  by_contra hmap_all
  push Not at hmap_all
  refine hz_ne (eq_of_forall_map_algHom_eq (k := k) (K := K) fun f g ↦ ?_)
  rw [map_zero]
  exact hmap_all f g

end Algebra.TensorProduct

end ImperfectCounterexample

end PaperLib
