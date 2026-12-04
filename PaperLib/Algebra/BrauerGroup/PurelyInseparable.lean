/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.Algebra.BrauerGroup.BaseChange
public import TauCeti.Algebra.Lie.Derivation.Basic

import PaperLib.Algebra.Algebra.Central.Derivation
import PaperLib.Algebra.CharP.Derivation
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.SimpleRing.Congr
import TauCeti.Algebra.Lie.AdjointAction.Frobenius
import TauCeti.Algebra.Quaternion.BaseChange

/-!
# Hochschild's Surjectivity Theorem for Purely Inseparable Brauer Restriction

This module proves Hochschild's theorem that for every (possibly infinite) purely inseparable
field extension `K / k`, the canonical Brauer-group scalar-extension homomorphism
`TauCeti.BrauerGroup.baseChange k K : BrauerGroup k →* BrauerGroup K` is surjective. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Descent of CSAs along field extensions**: every `B₀ : CSA K` descends to `k(S)` for a
   finite `S : Finset K` (`PaperLib.BrauerGroup.exists_adjoin_finset_csa`), hence to a
   finite-dimensional intermediate field when `K / k` is algebraic.
2. **Hochschild's derivation extension theorem**: every `d : Derivation k K K` extends to a
   `k`-derivation `D ∈ TauCeti.derivationLieAlgebra k B` on any finite-dimensional central
   simple `K`-algebra `B` (`PaperLib.BrauerGroup.exists_extending_of_isSimpleRing`), proved by
   averaging a basiswise semilinear lift against an Azumaya separability element from
   `PaperLib.Algebra.Algebra.Central.Derivation` (`PaperLib.IsAzumaya.exists_separabilityElem`).
   Innerness of `K`-derivations on `B` is reused directly from
   `PaperLib.Algebra.Algebra.Central.Derivation`
   (`PaperLib.Algebra.innerDerivation_surjective_of_isSimpleRing`).
3. **Simple degree-`p` purely inseparable descent**: for `K = k(α)` of prime degree `p = char(k)`
   with `α ^ p ∈ k` and `B₀ : CSA K`, extending `∂/∂α` to `B₀`, adjusting the inner generator of
   `D₀ ^ p` into `ker D₀`, shifting entrywise differentiation on `M_p(B₀)` by a companion
   matrix, and applying Jacobson--Cartier Taylor descent yields `A : CSA k` with
   `K ⊗[k] A ≃ₐ[K] Matrix (Fin p) (Fin p) B₀`.
4. **Hochschild's surjectivity theorem**: strong induction on `Module.finrank k K` plus
   finite-dimensional descent proves surjectivity of `baseChange k K` for arbitrary purely
   inseparable extensions (`PaperLib.BrauerGroup.baseChange_surjective_of_isPurelyInseparable`).
5. **Concrete witnesses**: proper purely inseparable surjectivity on `RatFunc (ZMod p)` and its
   relative perfect closure, and failure of surjectivity for `ℚ(√2) / ℚ` via `[(-1, √2)]`.

## Main results

* `PaperLib.BrauerGroup.exists_adjoin_finset_csa`,
  `PaperLib.BrauerGroup.exists_finiteDimensional_intermediateField_csa`,
  `PaperLib.BrauerGroup.exists_finiteDimensional_intermediateField_baseChange_eq`,
  `PaperLib.BrauerGroup.baseChange_surjective_of_bijective`: finitely generated and
  finite-dimensional descent of central simple algebras and bijective base change.
* `PaperLib.BrauerGroup.exists_extending_of_isSimpleRing`: Hochschild's derivation extension
  theorem for finite-dimensional central simple algebras.
* `PaperLib.BrauerGroup.exists_baseChange_matrix_of_powerBasis_dim_prime`,
  `PaperLib.BrauerGroup.baseChange_surjective_of_powerBasis_dim_prime`: simple degree-`p` purely
  inseparable matrix descent and Brauer surjectivity.
* `PaperLib.BrauerGroup.baseChange_surjective_of_isPurelyInseparable_finite`,
  `PaperLib.BrauerGroup.baseChange_surjective_of_isPurelyInseparable`,
  `PaperLib.BrauerGroup.range_baseChange_eq_top_of_isPurelyInseparable`: Hochschild's surjectivity
  theorem for finite and arbitrary purely inseparable field extensions.
* `PaperLib.BrauerGroup.not_surjective_algebraMap_ratFunc_zmod_perfectClosure`,
  `PaperLib.BrauerGroup.baseChange_ratFunc_zmod_perfectClosure_surjective`,
  `PaperLib.BrauerGroup.not_surjective_baseChange_rat_adjoin_sqrt_two`: proper purely inseparable
  witness and separable quadratic sharpness counterexample.

## References

* G. Hochschild, *Restricted Lie algebras and simple associative algebras of characteristic p*,
  Trans. Amer. Math. Soc. **80** (1955), 135--147.
* [N. Jacobson, *Basic algebra. II*][jacobson1989] (1989), W. H. Freeman and Company, New York,
  Ch. 4 & Ch. 8, ISBN 0-7167-1933-9, MR1009787.
* [B. Farb and R. K. Dennis, *Noncommutative Algebra*][bensonfarb1993] (1993), Graduate Texts
  in Mathematics 144, Springer, Ch. 3--4, doi:10.1007/978-1-4612-0889-1.

## Tags

Brauer group, central simple algebra, purely inseparable extension, derivation, Hochschild theorem
-/

public section

open scoped TensorProduct
open MulOpposite

universe u

namespace PaperLib.BrauerGroup

open TauCeti.BrauerGroup

/-! ### 1. Descent of central simple algebras along field extensions -/

section Descent

private noncomputable def csaOfBaseChangeAlgEquiv {k K : Type u} [Field k] [Field K] [Algebra k K]
    (A : Type u) [Ring A] [Algebra k A] (B : CSA.{u, u} K) (e : (K ⊗[k] A) ≃ₐ[K] B) :
    CSA.{u, u} k :=
  have : FiniteDimensional k A := by
    let b := Module.Free.chooseBasis k A
    have : FiniteDimensional K (K ⊗[k] A) := Module.Finite.equiv e.symm.toLinearEquiv
    have : Fintype (Module.Free.ChooseBasisIndex k A) :=
      FiniteDimensional.fintypeBasisIndex (b.baseChange K)
    exact Module.Finite.of_basis b
  have : Algebra.IsCentral K (K ⊗[k] A) := Algebra.IsCentral.of_algEquiv K B (K ⊗[k] A) e.symm
  have : Algebra.IsCentral k A := Algebra.IsCentral.of_baseChange (K := k) (L := K) (A := A)
  have : IsSimpleRing (K ⊗[k] A) := IsSimpleRing.of_ringEquiv e.symm.toRingEquiv inferInstance
  have : IsSimpleRing A := IsSimpleRing.of_baseChange (K := k) (L := K) (A := A)
  TauCeti.CSA.of k A

private lemma exists_csa_of_subalgebra_basis {L K : Type u} [Field L] [Field K] [Algebra L K]
    (B₀ : CSA.{u, u} K) [Algebra L B₀] [IsScalarTower L K B₀]
    {ι : Type u} [Finite ι] (b : Module.Basis ι K B₀) (B₁_sub : Subalgebra L B₀)
    (hrepr : ∀ (x : B₁_sub) (i : ι), ∃ c : L, algebraMap L K c = b.repr (x : B₀) i)
    (hb : ∀ i : ι, b i ∈ B₁_sub) :
    ∃ B₁ : CSA.{u, u} L, Nonempty ((K ⊗[L] B₁) ≃ₐ[K] B₀) := by
  have : Fintype ι := Fintype.ofFinite ι
  let b₁ : ι → B₁_sub := fun i ↦ ⟨b i, hb i⟩
  let toB₀ : (K ⊗[L] B₁_sub) →ₐ[K] B₀ :=
    Algebra.TensorProduct.lift (Algebra.ofId K B₀) B₁_sub.val
      fun r x ↦ Algebra.commutes r (x : B₀)
  have htoB₀_tmul : ∀ (r : K) (m : B₁_sub), toB₀ (r ⊗ₜ[L] m) = r • (m : B₀) := fun r m ↦ by
    change Algebra.ofId K B₀ r * (m : B₀) = r • (m : B₀)
    rw [Algebra.ofId_apply, Algebra.smul_def]
  let invFun : B₀ → K ⊗[L] B₁_sub := fun x ↦ ∑ i : ι, b.repr x i ⊗ₜ[L] b₁ i
  let e : (K ⊗[L] B₁_sub) ≃ₐ[K] B₀ := AlgEquiv.ofBijective toB₀ ⟨fun x y hxy ↦ by
    have hleft : ∀ z : K ⊗[L] B₁_sub, invFun (toB₀ z) = z := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul r m =>
        rw [htoB₀_tmul]
        simp only [invFun, map_smul, Finsupp.smul_apply, smul_eq_mul]
        choose c hc using fun i ↦ hrepr m i
        have htm : ∀ i : ι, (r * b.repr (m : B₀) i) ⊗ₜ[L] b₁ i = r ⊗ₜ[L] (c i • b₁ i) := fun i ↦ by
          rw [← hc i, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
        simp_rw [htm, ← TensorProduct.tmul_sum]
        congr 1; ext
        change B₁_sub.val (∑ i : ι, c i • b₁ i) = (m : B₀)
        rw [map_sum]; simp only [Subalgebra.val_apply, SetLike.val_smul, b₁]
        simp_rw [← IsScalarTower.algebraMap_smul (R := L) K (c _) (b _), hc]
        exact b.sum_repr (m : B₀)
      | add z₁ z₂ hz₁ hz₂ =>
        rw [map_add]
        simp only [invFun, map_add, Finsupp.add_apply, TensorProduct.add_tmul,
          Finset.sum_add_distrib, hz₁, hz₂]
    rw [← hleft x, hxy, hleft y],
    fun x ↦ ⟨invFun x, by simp only [invFun, map_sum, htoB₀_tmul, b₁]; exact b.sum_repr x⟩⟩
  exact ⟨csaOfBaseChangeAlgEquiv B₁_sub B₀ e, ⟨e⟩⟩

/-- **Finitely generated descent of central simple algebras**: for an arbitrary field extension
`K / k`, every finite-dimensional central simple `K`-algebra `B₀` is defined over `k(S)` for some
finite subset `S : Finset K`, with `K ⊗[k(S)] B₁ ≃ₐ[K] B₀`. -/
theorem exists_adjoin_finset_csa (k K : Type u) [Field k] [Field K] [Algebra k K]
    (B₀ : CSA.{u, u} K) :
    ∃ (S : Finset K) (B₁ : CSA.{u, u} (IntermediateField.adjoin k (S : Set K))),
      Nonempty ((K ⊗[IntermediateField.adjoin k (S : Set K)] B₁) ≃ₐ[K] B₀) := by
  classical
  let b := Module.Free.chooseBasis K B₀
  let ι := Module.Free.ChooseBasisIndex K B₀
  have : Fintype ι := FiniteDimensional.fintypeBasisIndex b
  let c : ι → ι → ι → K := fun i j l ↦ b.repr (b i * b j) l
  let u : ι → K := fun i ↦ b.repr 1 i
  let S : Finset K :=
    (Finset.univ.image fun p : ι × ι × ι ↦ c p.1 p.2.1 p.2.2) ∪ (Finset.univ.image u)
  let K₁ : IntermediateField k K := IntermediateField.adjoin k (S : Set K)
  have hc_mem : ∀ i j l, c i j l ∈ K₁ := fun i j l ↦
    IntermediateField.subset_adjoin k (S : Set K)
      (Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j, l)))))
  have hu_mem : ∀ i, u i ∈ K₁ := fun i ↦
    IntermediateField.subset_adjoin k (S : Set K)
      (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  let B₁_sub : Subalgebra K₁ B₀ :=
    { carrier := {x : B₀ | ∀ i : ι, b.repr x i ∈ K₁}
      add_mem' := fun {x y} hx hy i ↦ by
        rw [map_add, Finsupp.add_apply]; exact K₁.add_mem (hx i) (hy i)
      zero_mem' := fun i ↦ by rw [map_zero, Finsupp.zero_apply]; exact K₁.zero_mem
      mul_mem' := fun {x y} hx hy l ↦ by
        change b.coord l (x * y) ∈ K₁
        rw [← b.sum_repr x, ← b.sum_repr y, Finset.sum_mul]
        simp_rw [Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul, smul_eq_mul]
        exact K₁.sum_mem fun i _ ↦ K₁.sum_mem fun j _ ↦
          K₁.mul_mem (K₁.mul_mem (hx i) (hy j)) (hc_mem i j l)
      one_mem' := hu_mem
      algebraMap_mem' := fun r i ↦ by
        change b.repr (algebraMap K B₀ (r : K)) i ∈ K₁
        rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
        exact K₁.mul_mem r.2 (hu_mem i) }
  have hb_mem : ∀ i : ι, b i ∈ B₁_sub := fun i j ↦ by
    rw [b.repr_self, Finsupp.single_apply]; split_ifs <;> simp [K₁.one_mem, K₁.zero_mem]
  obtain ⟨B₁, he⟩ := exists_csa_of_subalgebra_basis (L := K₁) (K := K) B₀ b B₁_sub
    (fun x i ↦ ⟨⟨b.repr (x : B₀) i, x.2 i⟩, rfl⟩) hb_mem
  exact ⟨S, B₁, he⟩

/-- **Finite-dimensional descent of central simple algebras over algebraic extensions**: for any
algebraic field extension `K / k`, every `B₀ : CSA K` descends to a finite-dimensional
intermediate field `K₁` of `K / k` with `K ⊗[K₁] B₁ ≃ₐ[K] B₀`. -/
theorem exists_finiteDimensional_intermediateField_csa (k K : Type u) [Field k] [Field K]
    [Algebra k K] [Algebra.IsAlgebraic k K] (B₀ : CSA.{u, u} K) :
    ∃ (K₁ : IntermediateField k K) (_ : FiniteDimensional k K₁) (B₁ : CSA.{u, u} K₁),
      Nonempty ((K ⊗[K₁] B₁) ≃ₐ[K] B₀) := by
  obtain ⟨S, B₁, he⟩ := exists_adjoin_finset_csa k K B₀
  exact ⟨IntermediateField.adjoin k (S : Set K), IntermediateField.finiteDimensional_adjoin
    fun x _ ↦ (Algebra.IsAlgebraic.isAlgebraic (R := k) x).isIntegral, B₁, he⟩

/-- **Finite-dimensional descent for Brauer classes over algebraic extensions**: every class in
`BrauerGroup K` is the scalar extension of a class in `BrauerGroup K₁` for some
finite-dimensional intermediate field `K₁` of `K / k`. -/
theorem exists_finiteDimensional_intermediateField_baseChange_eq (k K : Type u) [Field k] [Field K]
    [Algebra k K] [Algebra.IsAlgebraic k K] (x : BrauerGroup.{u, u} K) :
    ∃ (K₁ : IntermediateField k K) (_ : FiniteDimensional k K₁) (y : BrauerGroup.{u, u} K₁),
      baseChange K₁ K y = x := by
  induction x using TauCeti.BrauerGroup.inductionOn with
  | h B₀ =>
    obtain ⟨K₁, hfin, B₁, ⟨e⟩⟩ := exists_finiteDimensional_intermediateField_csa k K B₀
    exact ⟨K₁, hfin, mk B₁, by rw [baseChange_mk]; exact mk_eq_mk_of_algEquiv e⟩

/-- A bijective field homomorphism induces a surjective Brauer-group scalar extension map. -/
theorem baseChange_surjective_of_bijective (k K : Type u) [Field k] [Field K] [Algebra k K]
    (hbij : Function.Bijective (algebraMap k K)) :
    Function.Surjective (baseChange k K) := by
  intro x
  induction x using TauCeti.BrauerGroup.inductionOn with
  | h B₀ =>
    let _ : Algebra k B₀ := Algebra.compHom B₀ (algebraMap k K)
    have : IsScalarTower k K B₀ := IsScalarTower.of_algebraMap_eq' rfl
    let fk : k ≃+* K := RingEquiv.ofBijective (algebraMap k K) hbij
    let toB₀ : (K ⊗[k] B₀) →ₐ[K] B₀ :=
      Algebra.TensorProduct.lift (Algebra.ofId K B₀) (AlgHom.id k B₀)
        fun c b ↦ Algebra.commutes c b
    have htoB₀ : ∀ (c : K) (b : B₀), toB₀ (c ⊗ₜ[k] b) = algebraMap K B₀ c * b := fun _ _ ↦ rfl
    let e : (K ⊗[k] B₀) ≃ₐ[K] B₀ := AlgEquiv.ofBijective toB₀ ⟨fun z₁ z₂ hxy ↦ by
      have hleft : ∀ z : K ⊗[k] B₀, (1 : K) ⊗ₜ[k] toB₀ z = z := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul c b =>
          have hc : c = algebraMap k K (fk.symm c) := (fk.apply_symm_apply c).symm
          conv_rhs => rw [hc]
          rw [show algebraMap k K (fk.symm c) ⊗ₜ[k] b = (1 : K) ⊗ₜ[k] (fk.symm c • b) from by
            rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]]
          congr 1; rw [htoB₀, ← Algebra.smul_def]
          nth_rw 1 [hc]; rw [IsScalarTower.algebraMap_smul]
        | add z₁ z₂ hz₁ hz₂ => rw [map_add, TensorProduct.tmul_add, hz₁, hz₂]
      rw [← hleft z₁, hxy, hleft z₂],
      fun b ↦ ⟨1 ⊗ₜ[k] b, by rw [htoB₀, map_one, one_mul]⟩⟩
    exact ⟨mk (csaOfBaseChangeAlgEquiv B₀ B₀ e),
      by rw [baseChange_mk]; exact mk_eq_mk_of_algEquiv e⟩

end Descent

/-! ### 2. Hochschild's derivation extension theorem on central simple algebras -/

section DerivationExtension

/-- **Hochschild's derivation extension theorem**: for any field extension `K / k` and any
finite-dimensional central simple `K`-algebra `B`, every `k`-derivation `d : Derivation k K K`
extends to a `k`-derivation `D ∈ TauCeti.derivationLieAlgebra k B` satisfying
`(D : Module.End k B) (algebraMap K B c) = algebraMap K B (d c)` for all `c : K`. -/
theorem exists_extending_of_isSimpleRing (k K B : Type*) [Field k] [Field K] [Algebra k K]
    [Ring B] [Algebra K B] [Algebra k B] [IsScalarTower k K B]
    [Algebra.IsCentral K B] [IsSimpleRing B] [FiniteDimensional K B] (d : Derivation k K K) :
    ∃ D : TauCeti.derivationLieAlgebra k B,
      ∀ c : K, (D : Module.End k B) (algebraMap K B c) = algebraMap K B (d c) := by
  classical
  -- Step 1: Basiswise semilinear lift `D₁ : B →ₗ[k] B` and Azumaya separability element `e`.
  let b := Module.Free.chooseBasis K B
  let ι := Module.Free.ChooseBasisIndex K B
  have : Fintype ι := FiniteDimensional.fintypeBasisIndex b
  let D₁ : B →ₗ[k] B :=
    ∑ i : ι, ((Algebra.lsmul k K B).toLinearMap.flip (b i)).comp
      (d.toLinearMap.comp ((b.coord i).restrictScalars k))
  have hD₁_apply : ∀ z : B, D₁ z = ∑ i : ι, d (b.repr z i) • b i := fun z ↦ by simp [D₁]
  have hD₁_smul : ∀ (c : K) (z : B), D₁ (c • z) = d c • z + c • D₁ z := fun c z ↦ by
    rw [hD₁_apply, hD₁_apply, Finset.smul_sum]
    conv_rhs => enter [1]; rw [← b.sum_repr z, Finset.smul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, d.leibniz, smul_eq_mul, smul_eq_mul,
      mul_comm (b.repr z i) (d c), add_comm, add_smul, smul_smul, smul_smul]
  have : IsAzumaya K B := ⟨IsSimpleRing.mulLeftRight_bijective K B⟩
  obtain ⟨e, he_one, he_comm⟩ := PaperLib.IsAzumaya.exists_separabilityElem K B
  -- Step 2: Bilinear discrepancy contraction `Λ x : B ⊗[K] Bᵐᵒᵖ →ₗ[K] B` and `D₀Lin x = Λ x e`.
  let Λ : B → B →ₗ[K] Bᵐᵒᵖ →ₗ[K] B := fun x ↦
    { toFun := fun u ↦
        { toFun := fun v ↦ (D₁ (x * u) - x * D₁ u) * v.unop
          map_add' := fun _ _ ↦ by simp [mul_add]
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by
        ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, mul_add, map_add,
          ← add_mul]; congr 1; abel
      map_smul' := fun c u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          mul_smul_comm, hD₁_smul, mul_add]
        rw [show d c • (x * u) + c • D₁ (x * u) - (d c • (x * u) + c • (x * D₁ u)) =
          c • (D₁ (x * u) - x * D₁ u) by rw [smul_sub]; abel, smul_mul_assoc] }
  have hΛ_add : ∀ (x₁ x₂ : B) (z : B ⊗[K] Bᵐᵒᵖ),
      TensorProduct.lift (Λ (x₁ + x₂)) z =
        TensorProduct.lift (Λ x₁) z + TensorProduct.lift (Λ x₂) z := fun x₁ x₂ z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp only [TensorProduct.lift.tmul, Λ, LinearMap.coe_mk, AddHom.coe_mk, add_mul,
        sub_mul, map_add]; abel
    | add _ _ hz₁ hz₂ => rw [map_add, map_add, map_add, hz₁, hz₂]; abel
  have hΛ_smul : ∀ (c : K) (x : B) (z : B ⊗[K] Bᵐᵒᵖ),
      TensorProduct.lift (Λ (c • x)) z =
        d c • (x * AlgHom.mulLeftRight K B z 1) + c • TensorProduct.lift (Λ x) z := fun c x z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ =>
      simp only [TensorProduct.lift.tmul, Λ, LinearMap.coe_mk, AddHom.coe_mk, smul_mul_assoc,
        hD₁_smul, AlgHom.mulLeftRight_apply, mul_one, ← mul_assoc, sub_mul, add_mul, smul_sub]; abel
    | add _ _ hz₁ hz₂ =>
      simp only [map_add, LinearMap.add_apply, mul_add, smul_add, hz₁, hz₂]; abel
  let D₀Lin : Module.End k B :=
    { toFun := fun x ↦ TensorProduct.lift (Λ x) e
      map_add' := fun x₁ x₂ ↦ hΛ_add x₁ x₂ e
      map_smul' := fun r x ↦ by
        change TensorProduct.lift (Λ (r • x)) e = r • TensorProduct.lift (Λ x) e
        rw [← algebraMap_smul K r x, hΛ_smul, d.map_algebraMap, zero_smul, zero_add,
          algebraMap_smul] }
  -- Step 3: Leibniz rule via `(y ⊗ 1) * e = (1 ⊗ op y) * e` and restriction to `K`.
  have hD₀_leibniz : ∀ x y : B, D₀Lin (x * y) = D₀Lin x * y + x * D₀Lin y := fun x y ↦ by
    have hL : ∀ z : B ⊗[K] Bᵐᵒᵖ, TensorProduct.lift (Λ x) ((y ⊗ₜ[K] (1 : Bᵐᵒᵖ)) * z) =
        TensorProduct.lift (Λ (x * y)) z - x * TensorProduct.lift (Λ y) z := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul _ _ => simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          TensorProduct.lift.tmul, Λ, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc, sub_mul,
          mul_sub]; abel
      | add _ _ hz₁ hz₂ => simp only [mul_add, map_add, hz₁, hz₂]; abel
    have hR : ∀ z : B ⊗[K] Bᵐᵒᵖ, TensorProduct.lift (Λ x) (((1 : B) ⊗ₜ[K] op y) * z) =
        TensorProduct.lift (Λ x) z * y := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul _ _ => simp [Λ, mul_assoc]
      | add _ _ hz₁ hz₂ => simp only [mul_add, map_add, add_mul, hz₁, hz₂]
    have hkey := congrArg (TensorProduct.lift (Λ x)) (he_comm y)
    rw [hL e, hR e] at hkey; exact eq_add_of_sub_eq hkey
  refine ⟨⟨D₀Lin, TauCeti.mem_derivationLieAlgebra.mpr hD₀_leibniz⟩, fun c ↦ ?_⟩
  have hD₀_one : ∀ z : B ⊗[K] Bᵐᵒᵖ, TensorProduct.lift (Λ 1) z = 0 := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [Λ]
    | add _ _ hz₁ hz₂ => rw [map_add, hz₁, hz₂, add_zero]
  change D₀Lin (algebraMap K B c) = algebraMap K B (d c)
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  simpa [D₀Lin, he_one, hD₀_one e] using hΛ_smul c 1 e

end DerivationExtension

/-! ### 3. Nilpotent matrix derivations and Jacobson--Cartier Taylor descent -/

section PrimeDegreeStep

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma nat_factorial_cast_ne_zero (k : Type*) [Field k] (p : ℕ) [CharP k p]
    {n : ℕ} (hn : n < p) : ((n.factorial : ℕ) : k) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    refine mul_ne_zero (fun h0 ↦ ?_) (ih (Nat.lt_of_succ_lt hn))
    have := Nat.le_of_dvd (Nat.succ_pos n) ((CharP.cast_eq_zero_iff k p _).mp h0)
    omega

private lemma der_pow_of_der_eq_smul {k M : Type*} [Field k] [Ring M] [Algebra k M]
    (D : Module.End k M) (hD : ∀ x y : M, D (x * y) = D x * y + x * D y)
    {u : M} {c : k} (hu : D u = c • (1 : M)) (n : ℕ) :
    D (u ^ n) = ((n : ℕ) : k) • (c • u ^ (n - 1)) := by
  have h1 : D 1 = 0 := by
    have := hD 1 1; rw [mul_one, mul_one, one_mul] at this; exact left_eq_add.mp this
  induction n with
  | zero => simp [h1]
  | succ n ih =>
    rw [pow_succ', hD, hu, smul_mul_assoc, one_mul, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, mul_smul_comm]
      rw [show u * u ^ n = u ^ (n + 1) from (pow_succ' u n).symm]
      conv_rhs => rw [show ((n + 1 + 1 : ℕ) : k) = 1 + ((n + 1 : ℕ) : k) by push_cast; ring]
      rw [add_smul, one_smul]

private lemma der_taylor_shift {k M : Type*} [Field k] [Ring M] [Algebra k M]
    (p : ℕ) [CharP k p] (D : Module.End k M)
    (hD : ∀ x y : M, D (x * y) = D x * y + x * D y) {α : M} (hDα : D α = 1)
    (Y : M) (hY : (D ^ (p - 1)) Y = 0) :
    D (∑ i ∈ Finset.range (p - 1),
      (((i + 1).factorial : ℕ) : k)⁻¹ • ((-α) ^ (i + 1) * (D ^ i) Y)) = -Y := by
  let g : ℕ → M := fun i ↦ ((i.factorial : ℕ) : k)⁻¹ • ((-α) ^ i * (D ^ i) Y)
  have hneg : D (-α) = (-1 : k) • (1 : M) := by rw [map_neg, hDα, neg_one_smul]
  rw [map_sum]
  have hterm : ∀ i ∈ Finset.range (p - 1),
      D ((((i + 1).factorial : ℕ) : k)⁻¹ • ((-α) ^ (i + 1) * (D ^ i) Y)) = g (i + 1) - g i := by
    intro i hi; rw [Finset.mem_range] at hi
    simp only [map_smul, hD, der_pow_of_der_eq_smul D hD hneg (i + 1), Nat.add_sub_cancel,
      neg_one_smul, smul_neg, neg_mul, smul_mul_assoc, smul_add]
    have h1 : (((i + 1).factorial : ℕ) : k)⁻¹ •
        (((i + 1 : ℕ) : k) • ((-α) ^ i * (D ^ i) Y)) = g i := by
      rw [smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
      have hne : ((i + 1 : ℕ) : k) ≠ 0 := fun h0 ↦ by
        have := Nat.le_of_dvd (Nat.succ_pos i) ((CharP.cast_eq_zero_iff k p _).mp h0); omega
      rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
    have h2 : (((i + 1).factorial : ℕ) : k)⁻¹ •
        ((-α) ^ (i + 1) * D ((D ^ i) Y)) = g (i + 1) := by
      simp only [g, pow_succ', mul_apply_eq_comp]
    rw [h1, h2]; abel
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub]; simp [g, hY]

private lemma exists_derivation_on_powerBasis {k K : Type u} [Field k] [Field K] [Algebra k K]
    (p : ℕ) [Fact p.Prime] [CharP k p] (pb : PowerBasis k K) (hdim : pb.dim = p)
    (a : k) (hgen_pow : pb.gen ^ p = algebraMap k K a) :
    ∃ d : Derivation k K K, d pb.gen = 1 ∧ (d : Module.End k K) ^ p = 0 := by
  have hp : p.Prime := Fact.out
  let dFun : ℕ → K := fun
    | 0 => 0
    | n + 1 => ((n + 1 : ℕ) : k) • pb.gen ^ n
  have hd_leibniz : ∀ m n : ℕ, dFun (m + n) = dFun m * pb.gen ^ n + pb.gen ^ m * dFun n := by
    rintro (_ | m) (_ | n)
    · simp [dFun]
    · simp [dFun]
    · simp [dFun]
    · rw [show m + 1 + (n + 1) = (m + n + 1) + 1 by omega]
      simp only [dFun, smul_mul_assoc, mul_smul_comm, ← pow_add,
        show m + (n + 1) = m + n + 1 by omega, show m + 1 + n = m + n + 1 by omega, ← add_smul]
      congr 1; push_cast; ring
  have hd_add_p : ∀ r : ℕ, dFun (p + r) = a • dFun r := fun r ↦ by
    obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    rw [hd_leibniz (p' + 1) r, show dFun (p' + 1) = 0 by
      simp only [dFun, CharP.cast_eq_zero k (p' + 1), zero_smul], zero_mul, zero_add, hgen_pow,
      Algebra.smul_def]
  let lin : Module.End k K := pb.basis.constr k fun i : Fin pb.dim ↦ dFun (i : ℕ)
  have hlin_pow : ∀ n : ℕ, lin (pb.gen ^ n) = dFun n := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hlt : n < pb.dim
      · rw [show pb.gen ^ n = pb.basis ⟨n, hlt⟩ from (pb.basis_eq_pow ⟨n, hlt⟩).symm,
          Module.Basis.constr_basis]
      · push Not at hlt; rw [hdim] at hlt
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hlt
        rw [pow_add, hgen_pow, ← Algebra.smul_def, map_smul, ih r (by have := hp.pos; omega),
          hd_add_p]
  have hlin_leibniz : ∀ x y : K, lin (x * y) = x • lin y + y • lin x := by
    let TL : K →ₗ[k] Module.End k K :=
      { toFun := fun x ↦ lin.comp (LinearMap.mulLeft k x)
        map_add' := fun _ _ ↦ by ext; simp [add_mul]
        map_smul' := fun _ _ ↦ by ext; simp }
    let TR : K →ₗ[k] Module.End k K :=
      { toFun := fun x ↦ LinearMap.mulLeft k (lin x) + (LinearMap.mulLeft k x).comp lin
        map_add' := fun _ _ ↦ by ext; simp [add_mul]; abel
        map_smul' := fun _ _ ↦ by ext; simp }
    have hT : TL = TR := by
      apply pb.basis.ext; intro i; apply pb.basis.ext; intro j
      simp [TL, TR, pb.basis_eq_pow, ← pow_add, hlin_pow, hd_leibniz]
    intro x y
    have hxy : lin (x * y) = lin x * y + x * lin y := congrArg (fun F ↦ F x y) hT
    rw [hxy, smul_eq_mul, smul_eq_mul, mul_comm y (lin x), add_comm]
  let d : Derivation k K K := Derivation.mk' lin hlin_leibniz
  have hd_pow_lt : ∀ (r m : ℕ), m < r → ((d : Module.End k K) ^ r) (pb.gen ^ m) = 0 := by
    intro r; induction r with
    | zero => intro _ hm; omega
    | succ r ih =>
      rintro (_ | m) hm
      · rw [pow_succ, mul_apply_eq_comp]; change ((d : Module.End k K) ^ r) (lin (pb.gen ^ 0)) = 0
        rw [hlin_pow]; simp [dFun]
      · rw [pow_succ, mul_apply_eq_comp]
        change ((d : Module.End k K) ^ r) (lin (pb.gen ^ (m + 1))) = 0
        rw [hlin_pow]; simp only [dFun, map_smul, ih m (by omega), smul_zero]
  refine ⟨d, by simpa [d, dFun] using hlin_pow 1, ?_⟩
  apply pb.basis.ext; intro i
  rw [LinearMap.zero_apply, pb.basis_eq_pow]
  exact hd_pow_lt p (i : ℕ) (hdim ▸ i.isLt)

private lemma exists_adjusted_inner_element {k K : Type u} [Field k] [Field K] [Algebra k K]
    (p : ℕ) [Fact p.Prime] [CharP k p] (B₀ : CSA.{u, u} K) [Algebra k B₀]
    (d : Derivation k K K) {α : K} (hd_gen : d α = 1) (hd_pow_p : (d : Module.End k K) ^ p = 0)
    (D₀ : TauCeti.derivationLieAlgebra k B₀)
    (hD₀_alg : ∀ c : K, (D₀ : Module.End k B₀) (algebraMap K B₀ c) = algebraMap K B₀ (d c)) :
    ∃ w' : B₀, (∀ x : B₀, ((D₀ : Module.End k B₀) ^ p) x = w' * x - x * w') ∧
      (D₀ : Module.End k B₀) w' = 0 := by
  have hp : p.Prime := Fact.out
  have hDp_iter_alg : ∀ (n : ℕ) (c : K), ((D₀ : Module.End k B₀) ^ n) (algebraMap K B₀ c) =
      algebraMap K B₀ (((d : Module.End k K) ^ n) c) := fun n ↦ by
    induction n with
    | zero => intro c; simp
    | succ n ih =>
      intro c; rw [pow_succ', mul_apply_eq_comp, ih c, hD₀_alg]
      congr 1; rw [pow_succ', mul_apply_eq_comp]; rfl
  have hDp_leib : ∀ x y : B₀, ((D₀ : Module.End k B₀) ^ p) (x * y) =
      ((D₀ : Module.End k B₀) ^ p) x * y + x * ((D₀ : Module.End k B₀) ^ p) y := by
    have _ : ExpChar k p := ExpChar.prime hp
    exact TauCeti.mem_derivationLieAlgebra.mp
      (TauCeti.pow_expChar_mem_derivationLieAlgebra p D₀.2)
  let Dp_K : TauCeti.derivationLieAlgebra K B₀ :=
    ⟨{ toFun := fun x ↦ ((D₀ : Module.End k B₀) ^ p) x
       map_add' := fun x y ↦ map_add ((D₀ : Module.End k B₀) ^ p) x y
       map_smul' := fun c x ↦ by
         rw [RingHom.id_apply, Algebra.smul_def, hDp_leib, hDp_iter_alg p c, hd_pow_p,
           LinearMap.zero_apply, map_zero, zero_mul, zero_add, ← Algebra.smul_def] },
     TauCeti.mem_derivationLieAlgebra.mpr hDp_leib⟩
  obtain ⟨w, hw_eq⟩ := PaperLib.Algebra.innerDerivation_surjective_of_isSimpleRing K B₀ Dp_K
  have hw : ∀ z : B₀, ((D₀ : Module.End k B₀) ^ p) z = w * z - z * w := fun z ↦ by
    simpa [Dp_K, TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def] using
      (congrArg (fun f : TauCeti.derivationLieAlgebra K B₀ ↦ (f : Module.End K B₀) z) hw_eq).symm
  have hDw_cent : (D₀ : Module.End k B₀) w ∈ Subalgebra.center K B₀ := by
    rw [Subalgebra.mem_center_iff]; intro x
    have hcomm_op : (D₀ : Module.End k B₀) (((D₀ : Module.End k B₀) ^ p) x) =
        ((D₀ : Module.End k B₀) ^ p) ((D₀ : Module.End k B₀) x) := by
      change ((D₀ : Module.End k B₀) * (D₀ : Module.End k B₀) ^ p) x =
        (((D₀ : Module.End k B₀) ^ p) * (D₀ : Module.End k B₀)) x
      rw [← pow_succ', ← pow_succ]
    rw [hw x, hw ((D₀ : Module.End k B₀) x), map_sub, TauCeti.derivationLieAlgebra.leibniz,
      TauCeti.derivationLieAlgebra.leibniz] at hcomm_op
    have h0 := sub_eq_zero.mpr hcomm_op
    have heq : ((D₀ : Module.End k B₀) w * x + w * (D₀ : Module.End k B₀) x -
        ((D₀ : Module.End k B₀) x * w + x * (D₀ : Module.End k B₀) w)) -
        (w * (D₀ : Module.End k B₀) x - (D₀ : Module.End k B₀) x * w) =
        (D₀ : Module.End k B₀) w * x - x * (D₀ : Module.End k B₀) w := by abel
    rw [heq] at h0; exact (sub_eq_zero.mp h0).symm
  obtain ⟨c₀, hc₀⟩ := (Algebra.IsCentral.mem_center_iff K).mp hDw_cent
  have hd_pm1 : ((d : Module.End k K) ^ (p - 1)) c₀ = 0 := by
    apply (algebraMap K B₀).injective
    rw [map_zero, ← hDp_iter_alg (p - 1) c₀, ← hc₀,
      show ((D₀ : Module.End k B₀) ^ (p - 1)) ((D₀ : Module.End k B₀) w) =
        ((D₀ : Module.End k B₀) ^ p) w by
          rw [← mul_apply_eq_comp, ← pow_succ, Nat.sub_add_cancel hp.pos],
      hw w, sub_self]
  let s₀ : K := ∑ i ∈ Finset.range (p - 1),
    (((i + 1).factorial : ℕ) : k)⁻¹ • ((-α) ^ (i + 1) * ((d : Module.End k K) ^ i) c₀)
  have hd_leib : ∀ x y : K, (d : Module.End k K) (x * y) =
      (d : Module.End k K) x * y + x * (d : Module.End k K) y := fun x y ↦ by
    simp only [Derivation.coeFn_coe, d.leibniz, smul_eq_mul]; ring
  have hd_s₀ : d s₀ = -c₀ := der_taylor_shift p (d : Module.End k K) hd_leib hd_gen c₀ hd_pm1
  refine ⟨w + algebraMap K B₀ s₀, fun x ↦ ?_, ?_⟩
  · rw [add_mul, mul_add, (Algebra.commutes s₀ x).symm, hw x]; abel
  · rw [map_add, hD₀_alg, hd_s₀, map_neg, ← hc₀, add_neg_cancel]

private lemma exists_matrix_nilpotent_derivation {k K : Type u} [Field k] [Field K] [Algebra k K]
    (p : ℕ) [Fact p.Prime] [CharP k p] (B₀ : CSA.{u, u} K) [Algebra k B₀] [IsScalarTower k K B₀]
    (d : Derivation k K K) {α : K} (hd_gen : d α = 1) (hd_pow_p : (d : Module.End k K) ^ p = 0) :
    ∃ D : Module.End k (Matrix (Fin p) (Fin p) B₀),
      (∀ X Y : Matrix (Fin p) (Fin p) B₀, D (X * Y) = D X * Y + X * D Y) ∧
      D (Matrix.diagonal fun _ ↦ algebraMap K B₀ α) = 1 ∧
      D ^ p = 0 := by
  -- Step 1: Extend `d` to `D₀` on `B₀` and adjust `D₀ ^ p` by `w' ∈ ker D₀`.
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨D₀, hD₀_alg⟩ := exists_extending_of_isSimpleRing k K B₀ d
  obtain ⟨w', hw'_pow, hD₀_w'⟩ :=
    exists_adjusted_inner_element p B₀ d hd_gen hd_pow_p D₀ hD₀_alg
  have hD₀_one : (D₀ : Module.End k B₀) 1 = 0 := TauCeti.derivationLieAlgebra.apply_one_eq_zero D₀
  -- Step 2: Entrywise derivation `D₀'` on `M_p(B₀)`.
  let D₀' : Module.End k (Matrix (Fin p) (Fin p) B₀) :=
    { toFun := fun M i j ↦ (D₀ : Module.End k B₀) (M i j)
      map_add' := fun M N ↦ by ext i j; exact map_add (D₀ : Module.End k B₀) (M i j) (N i j)
      map_smul' := fun c M ↦ by ext i j; exact map_smul (D₀ : Module.End k B₀) c (M i j) }
  have hD₀'_apply : ∀ (M : Matrix (Fin p) (Fin p) B₀) (i j : Fin p),
      D₀' M i j = (D₀ : Module.End k B₀) (M i j) := fun _ _ _ ↦ rfl
  have hD₀'_mul : ∀ X Y : Matrix (Fin p) (Fin p) B₀, D₀' (X * Y) = D₀' X * Y + X * D₀' Y := by
    intro X Y; ext i j
    simp only [hD₀'_apply, Matrix.add_apply, Matrix.mul_apply, map_sum,
      TauCeti.derivationLieAlgebra.leibniz, Finset.sum_add_distrib]
  have hD₀'_pow : ∀ (n : ℕ) (M : Matrix (Fin p) (Fin p) B₀) (i j : Fin p),
      ((D₀' ^ n) M) i j = ((D₀ : Module.End k B₀) ^ n) (M i j) := fun n ↦ by
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro M i j; rw [pow_succ, mul_apply_eq_comp, pow_succ, mul_apply_eq_comp]; exact ih _ _ _
  -- Step 3: Companion shift matrix `W₁` with `W₁ ^ p = w' I_p` and `D₀' W₁ = 0`.
  let W₁ : Matrix (Fin p) (Fin p) B₀ := fun i j ↦
    if h : (i : ℕ) + 1 < p then if j = ⟨(i : ℕ) + 1, h⟩ then 1 else 0
    else if j = 0 then w' else 0
  have hW₁_mul : ∀ (M : Matrix (Fin p) (Fin p) B₀) (i j : Fin p), (W₁ * M) i j =
      if h : (i : ℕ) + 1 < p then M ⟨(i : ℕ) + 1, h⟩ j else w' * M 0 j := by
    intro M i j; rw [Matrix.mul_apply]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, h⟩]
      · simp [W₁, h]
      · intro b _ hb; simp [W₁, h, hb]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · rw [Finset.sum_eq_single (0 : Fin p)]
      · simp [W₁, h]
      · intro b _ hb; simp [W₁, h, hb]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hW₁_pow_mul : ∀ (r : ℕ) (_ : r ≤ p) (M : Matrix (Fin p) (Fin p) B₀) (i j : Fin p),
      ((W₁ ^ r) * M) i j = if h : (i : ℕ) + r < p then M ⟨(i : ℕ) + r, h⟩ j
        else w' * M ⟨(i : ℕ) + r - p, by have := i.isLt; omega⟩ j := by
    intro r; induction r with
    | zero => intro _ _ i _; simp [i.isLt]
    | succ r ih =>
      intro hr M i j; rw [pow_succ', Matrix.mul_assoc, hW₁_mul]
      split_ifs with h1 h2 h3
      · rw [ih (Nat.le_of_succ_le hr) M ⟨(i : ℕ) + 1, h1⟩ j]
        split_ifs with hlt
        · congr 1; ext; dsimp; omega
        · dsimp only at hlt; omega
      · rw [ih (Nat.le_of_succ_le hr) M ⟨(i : ℕ) + 1, h1⟩ j]
        split_ifs with hlt
        · dsimp only at hlt; omega
        · congr 2; ext; dsimp; omega
      · omega
      · rw [ih (Nat.le_of_succ_le hr) M 0 j]
        split_ifs with hlt
        · congr 2; ext; dsimp; have := i.isLt; omega
        · simp only [Fin.val_zero] at hlt; have := i.isLt; omega
  have hW₁_pow_p : W₁ ^ p = Matrix.diagonal fun _ ↦ w' := by
    ext i j; have h := hW₁_pow_mul p (le_refl p) 1 i j; rw [Matrix.mul_one] at h
    split_ifs at h with hlt
    · omega
    · rw [show (⟨(i : ℕ) + p - p, by have := i.isLt; omega⟩ : Fin p) = i by ext; dsimp; omega] at h
      rw [h]; by_cases hij : i = j
      · subst hij; simp [Matrix.one_apply_eq]
      · simp [Matrix.one_apply_ne hij, hij]
  have hD₀'_W₁ : D₀' W₁ = 0 := by
    ext i j; change (D₀ : Module.End k B₀) (W₁ i j) = 0; dsimp only [W₁]
    repeat split_ifs
    all_goals simp [hD₀_one, hD₀_w']
  -- Step 4: Shifted derivation `D = D₀' - ad W₁` with `D(α I_p) = 1` and `D ^ p = 0`.
  let adW₁ := LieAlgebra.ad k (Matrix (Fin p) (Fin p) B₀) W₁
  have hadW₁_mul : ∀ X Y : Matrix (Fin p) (Fin p) B₀, adW₁ (X * Y) = adW₁ X * Y + X * adW₁ Y := by
    intro X Y; simp only [adW₁, LieAlgebra.ad_apply, Ring.lie_def, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]; abel
  have hcomm : Commute D₀' adW₁ := by
    ext M i j
    have : D₀' (W₁ * M - M * W₁) = W₁ * D₀' M - D₀' M * W₁ := by
      rw [map_sub, hD₀'_mul, hD₀'_mul, hD₀'_W₁, Matrix.zero_mul, Matrix.mul_zero, zero_add,
        add_zero]
    exact congrArg (fun N ↦ N i j) this
  have : ExpChar (Matrix (Fin p) (Fin p) B₀) p :=
    expChar_of_injective_algebraMap (algebraMap k (Matrix (Fin p) (Fin p) B₀)).injective p
  have : ExpChar (Module.End k (Matrix (Fin p) (Fin p) B₀)) p :=
    expChar_of_injective_ringHom
      (f := (Algebra.lmul k (Matrix (Fin p) (Fin p) B₀)).toRingHom) Algebra.lmul_injective p
  refine ⟨D₀' - adW₁, fun X Y ↦ by
    simp only [LinearMap.sub_apply, hD₀'_mul, hadW₁_mul, Matrix.sub_mul, Matrix.mul_sub]; abel,
    ?_, ?_⟩
  · let αI : Matrix (Fin p) (Fin p) B₀ := Matrix.diagonal fun _ ↦ algebraMap K B₀ α
    have had_αI : adW₁ αI = 0 := by
      simp only [adW₁, LieAlgebra.ad_apply, Ring.lie_def]; apply sub_eq_zero.mpr; ext i j
      simp only [αI, Matrix.mul_diagonal, Matrix.diagonal_mul]; exact (Algebra.commutes α _).symm
    have hD₀'_αI : D₀' αI = 1 := by
      ext i j; change (D₀ : Module.End k B₀) (αI i j) = (1 : Matrix (Fin p) (Fin p) B₀) i j
      by_cases hij : i = j
      · subst hij; simp [αI, hD₀_alg, hd_gen, Matrix.one_apply_eq]
      · simp [αI, hij, Matrix.one_apply_ne hij]
    change (D₀' - adW₁) αI = 1; simp [hD₀'_αI, had_αI]
  · rw [show (D₀' - adW₁) ^ p = D₀' ^ p - adW₁ ^ p from by
      simpa only [pow_one] using sub_pow_expChar_pow_of_commute p 1 hcomm,
      show adW₁ ^ p = LieAlgebra.ad k (Matrix (Fin p) (Fin p) B₀) (W₁ ^ p) from by
        simpa only [pow_one] using (TauCeti.LieAlgebra.ad_pow_expChar_pow (R := k) p W₁ 1).symm,
      hW₁_pow_p]
    ext M i j
    simp [hD₀'_pow, LieAlgebra.ad_apply, Ring.lie_def, Matrix.diagonal_mul, Matrix.mul_diagonal,
      hw'_pow]

private lemma sum_range_triangle {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (N : ℕ) :
    (∑ j ∈ Finset.range N, ∑ l ∈ Finset.range (N - j), f j l) =
      ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range (m + 1), f j (m - j) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    symm; rw [Finset.sum_range_succ, ← ih]; symm
    rw [show (∑ j ∈ Finset.range N, ∑ l ∈ Finset.range (N - j), f j l) =
      ∑ j ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N - j), f j l by
        rw [Finset.sum_range_succ, Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero],
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; rw [show N + 1 - j = (N - j) + 1 by omega, Finset.sum_range_succ]

private lemma der_pow_gen_mul_ker {k M : Type*} [Field k] [Ring M] [Algebra k M]
    (D : Module.End k M) (hD_mul : ∀ X Y : M, D (X * Y) = D X * Y + X * D Y)
    {α : M} (hD_gen : D α = 1) (r j : ℕ) (Y : M) (hY : D Y = 0) :
    (j < r → (D ^ r) (α ^ j * Y) = 0) ∧
    (j = r → (D ^ r) (α ^ j * Y) = ((r.factorial : ℕ) : k) • Y) := by
  have h1 : D α = (1 : k) • (1 : M) := by simpa using hD_gen
  induction r generalizing j with
  | zero => exact ⟨fun h ↦ by omega, fun h ↦ by subst h; simp⟩
  | succ r ih =>
    have hstep : D (α ^ j * Y) = ((j : ℕ) : k) • (α ^ (j - 1) * Y) := by
      rw [hD_mul, hY, mul_zero, add_zero, der_pow_of_der_eq_smul D hD_mul h1, one_smul,
        smul_mul_assoc]
    refine ⟨fun hjr ↦ ?_, fun hjr ↦ ?_⟩
    · rw [pow_succ, mul_apply_eq_comp, hstep, map_smul]
      rcases j with _ | j
      · simp
      · rw [Nat.add_sub_cancel, (ih j).1 (by omega), smul_zero]
    · subst hjr
      rw [pow_succ, mul_apply_eq_comp, hstep, map_smul, Nat.add_sub_cancel, (ih r).2 rfl,
        smul_smul, Nat.factorial_succ, Nat.cast_mul]

private lemma taylor_projector_ker {k M : Type*} [Field k] [Ring M] [Algebra k M]
    (p : ℕ) [Fact p.Prime] [CharP k p] (D : Module.End k M)
    (hD_mul : ∀ X Y : M, D (X * Y) = D X * Y + X * D Y) {α : M} (hD_gen : D α = 1)
    (hD_pow_p : D ^ p = 0) (X : M) :
    D (∑ i ∈ Finset.range p, ((i.factorial : ℕ) : k)⁻¹ • ((-α) ^ i * (D ^ i) X)) = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  rw [Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_apply_eq_self, one_mul,
    one_smul, map_add]
  have hY : (D ^ p') (D X) = 0 := by
    rw [← mul_apply_eq_comp, ← pow_succ, hD_pow_p, LinearMap.zero_apply]
  have hshift := der_taylor_shift (p' + 1) D hD_mul hD_gen (D X) hY
  have heq : (∑ i ∈ Finset.range p', (((i + 1).factorial : ℕ) : k)⁻¹ •
      ((-α) ^ (i + 1) * (D ^ (i + 1)) X)) =
      ∑ i ∈ Finset.range p', (((i + 1).factorial : ℕ) : k)⁻¹ •
        ((-α) ^ (i + 1) * (D ^ i) (D X)) := Finset.sum_congr rfl fun i _ ↦ by
    rw [pow_succ D i, mul_apply_eq_comp]
  rw [Nat.add_sub_cancel] at hshift
  rw [heq, hshift, neg_add_cancel]

private lemma taylor_reconstruction {k M : Type*} [Field k] [Ring M] [Algebra k M]
    (p : ℕ) [Fact p.Prime] [CharP k p] (D : Module.End k M) (hD_pow_p : D ^ p = 0) (α X : M) :
    ∑ j ∈ Finset.range p, (((j.factorial : ℕ) : k)⁻¹ • α ^ j) *
      (∑ l ∈ Finset.range p, ((l.factorial : ℕ) : k)⁻¹ • ((-α) ^ l * (D ^ l) ((D ^ j) X))) = X := by
  have hp : p.Prime := Fact.out
  simp only [Finset.mul_sum]
  let f : ℕ → ℕ → M := fun j l ↦ (((j + l).factorial : ℕ) : k)⁻¹ •
    ((((j + l).choose j : ℕ) : k) • (α ^ j * (-α) ^ l * (D ^ (j + l)) X))
  have hDp_ge : ∀ m : ℕ, p ≤ m → (D ^ m) X = 0 := fun m hle ↦ by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [add_comm, pow_add, mul_apply_eq_comp, hD_pow_p, LinearMap.zero_apply, map_zero]
  have hterm_eq : ∀ j l : ℕ, (((j.factorial : ℕ) : k)⁻¹ • α ^ j) *
      (((l.factorial : ℕ) : k)⁻¹ • ((-α) ^ l * (D ^ l) ((D ^ j) X))) = f j l := fun j l ↦ by
    have hcomp : (D ^ l) ((D ^ j) X) = (D ^ (j + l)) X := by
      rw [← mul_apply_eq_comp, ← pow_add, add_comm]
    by_cases hlt : j + l < p
    · simp only [f, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc, hcomp]
      have hchoose : (((j + l).factorial : ℕ) : k) =
          (((j + l).choose j : ℕ) : k) * ((j.factorial : ℕ) : k) * ((l.factorial : ℕ) : k) := by
        have hnat := (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j l)).symm
        rw [Nat.add_sub_cancel_left] at hnat
        simpa only [Nat.cast_mul] using congrArg (fun n : ℕ ↦ (n : k)) hnat
      have hfj := nat_factorial_cast_ne_zero k p (Nat.lt_of_le_of_lt (Nat.le_add_right j l) hlt)
      have hfl := nat_factorial_cast_ne_zero k p (Nat.lt_of_le_of_lt (Nat.le_add_left l j) hlt)
      have hfjl := nat_factorial_cast_ne_zero k p hlt
      rw [show ((l.factorial : ℕ) : k)⁻¹ * ((j.factorial : ℕ) : k)⁻¹ =
        (((j + l).factorial : ℕ) : k)⁻¹ * (((j + l).choose j : ℕ) : k) by
          field_simp [hfj, hfl, hfjl]; rw [hchoose]; ring]
    · push Not at hlt; simp [f, hcomp, hDp_ge (j + l) hlt]
  simp_rw [hterm_eq]
  have htrim : ∀ j ∈ Finset.range p, ∑ l ∈ Finset.range p, f j l =
      ∑ l ∈ Finset.range (p - j), f j l := fun j _ ↦ (Finset.sum_subset
    (Finset.range_mono (Nat.sub_le p j)) fun l _ hl ↦ by
      rw [Finset.mem_range] at hl; simp [f, hDp_ge (j + l) (by omega)]).symm
  rw [Finset.sum_congr rfl htrim, sum_range_triangle f p]
  have hdiag : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), f j (m - j) =
      if m = 0 then X else 0 := fun m ↦ by
    have hsub : ∀ j ∈ Finset.range (m + 1), f j (m - j) = ((m.factorial : ℕ) : k)⁻¹ •
        (((m.choose j : ℕ) : k) • (α ^ j * (-α) ^ (m - j) * (D ^ m) X)) := fun j hj ↦ by
      rw [Finset.mem_range] at hj; simp only [f, show j + (m - j) = m by omega]
    rw [Finset.sum_congr rfl hsub, ← Finset.smul_sum]
    have hsum_pow : ∑ j ∈ Finset.range (m + 1),
        ((m.choose j : ℕ) : k) • (α ^ j * (-α) ^ (m - j) * (D ^ m) X) =
        (∑ j ∈ Finset.range (m + 1), α ^ j * (-α) ^ (m - j) * ((m.choose j : ℕ) : M)) *
          (D ^ m) X := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, map_natCast, ← mul_assoc, Nat.cast_commute]
    rw [hsum_pow, ← Commute.add_pow (Commute.refl α).neg_right m, add_neg_cancel]
    rcases m with _ | m <;> simp
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  rw [Finset.sum_range_succ']; simp [hdiag, f]

private lemma taylor_descent_bijective {k K M : Type u} [Field k] [Field K] [Algebra k K]
    [Ring M] [Algebra k M] [Algebra K M] [IsScalarTower k K M]
    (p : ℕ) [Fact p.Prime] [CharP k p] (pb : PowerBasis k K) (hdim : pb.dim = p)
    (D : Module.End k M) (hD_mul : ∀ X Y : M, D (X * Y) = D X * Y + X * D Y)
    (hD_gen : D (algebraMap K M pb.gen) = 1) (hD_pow_p : D ^ p = 0)
    (A_sub : Subalgebra k M) (hA_mem : ∀ X : M, X ∈ A_sub ↔ D X = 0) :
    Function.Bijective (Algebra.TensorProduct.lift (Algebra.ofId K M)
      (A_sub.val.restrictScalars k) fun c a ↦ Algebra.commutes c (a : M)) := by
  let α : M := algebraMap K M pb.gen
  let P : M → M := fun X ↦ ∑ i ∈ Finset.range p, ((i.factorial : ℕ) : k)⁻¹ • ((-α) ^ i * (D ^ i) X)
  set μ := Algebra.TensorProduct.lift (Algebra.ofId K M) (A_sub.val.restrictScalars k)
    fun c a ↦ Algebra.commutes c (a : M)
  have hμ_tmul : ∀ (c : K) (a : A_sub), μ (c ⊗ₜ[k] a) = algebraMap K M c * (a : M) := fun _ _ ↦ rfl
  let coeff : Fin pb.dim → (K ⊗[k] A_sub) →ₗ[k] A_sub := fun i ↦
    (TensorProduct.lid k A_sub).toLinearMap.comp (LinearMap.rTensor A_sub (pb.basis.coord i))
  have hsum : ∀ z : K ⊗[k] A_sub, ∑ i : Fin pb.dim, pb.basis i ⊗ₜ[k] coeff i z = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul c y =>
      simp only [coeff, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearMap.rTensor_tmul, Module.Basis.coord_apply, TensorProduct.lid_tmul,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      rw [← TensorProduct.sum_tmul, pb.basis.sum_repr c]
    | add _ _ hz₁ hz₂ => simp_rw [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hz₁, hz₂]
  refine ⟨fun z₁ z₂ hz_eq ↦ ?_, fun X ↦ ?_⟩
  · -- Step 1: Injectivity by descending induction on top index via `D ^ d`.
    have hz : μ (z₁ - z₂) = 0 := by rw [map_sub, hz_eq, sub_self]
    set z := z₁ - z₂; suffices z = 0 from sub_eq_zero.mp this
    rw [← hsum z, map_sum] at hz; simp only [hμ_tmul] at hz
    let Y : ℕ → M := fun j ↦ if h : j < pb.dim then (coeff ⟨j, h⟩ z : M) else 0
    have hDY : ∀ j : ℕ, D (Y j) = 0 := fun j ↦ by
      simp only [Y]; split_ifs with h
      · exact (hA_mem _).mp (coeff ⟨j, h⟩ z).2
      · exact map_zero D
    have hsumY : ∑ j ∈ Finset.range pb.dim, α ^ j * Y j = 0 := by
      rw [← hz, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ by
        simp only [Y, i.isLt, ↓reduceDIte, pb.basis_eq_pow, map_pow, α]
    have hY_zero : ∀ d : ℕ, d ≤ pb.dim → (∑ j ∈ Finset.range d, α ^ j * Y j = 0) →
        ∀ j < d, Y j = 0 := fun d ↦ by
      induction d with
      | zero => intro _ _ _ hj; omega
      | succ d ih =>
        intro hd hsum_d
        have hdd : (D ^ d) (∑ j ∈ Finset.range (d + 1), α ^ j * Y j) = 0 := by rw [hsum_d, map_zero]
        rw [Finset.sum_range_succ, map_add, map_sum, Finset.sum_eq_zero fun j hj ↦
          (der_pow_gen_mul_ker D hD_mul hD_gen d j (Y j) (hDY j)).1 (Finset.mem_range.mp hj),
          zero_add, (der_pow_gen_mul_ker D hD_mul hD_gen d d (Y d) (hDY d)).2 rfl] at hdd
        have hYd : Y d = 0 :=
          (smul_eq_zero.mp hdd).resolve_left (nat_factorial_cast_ne_zero k p (by omega))
        rw [Finset.sum_range_succ, hYd, mul_zero, add_zero] at hsum_d
        intro j hj
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hj_lt
        · exact hYd
        · exact ih (Nat.le_of_succ_le hd) hsum_d j hj_lt
    rw [← hsum z]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : coeff i z = 0 := Subtype.ext (by
      simpa [Y, i.isLt] using hY_zero pb.dim (le_refl _) hsumY (i : ℕ) i.isLt)
    rw [hi, TensorProduct.tmul_zero]
  · -- Step 2: Surjectivity via the Taylor projector `P` and binomial reconstruction.
    refine ⟨∑ j : Fin pb.dim, ((((j : ℕ).factorial : ℕ) : k)⁻¹ • pb.gen ^ (j : ℕ)) ⊗ₜ[k]
      ⟨P ((D ^ (j : ℕ)) X), (hA_mem _).mpr
        (taylor_projector_ker p D hD_mul hD_gen hD_pow_p ((D ^ (j : ℕ)) X))⟩, ?_⟩
    rw [map_sum]
    have h1 : (∑ j : Fin pb.dim, μ (((((j : ℕ).factorial : ℕ) : k)⁻¹ • pb.gen ^ (j : ℕ)) ⊗ₜ[k]
        ⟨P ((D ^ (j : ℕ)) X), (hA_mem _).mpr
          (taylor_projector_ker p D hD_mul hD_gen hD_pow_p ((D ^ (j : ℕ)) X))⟩)) =
        ∑ j ∈ Finset.range pb.dim, (((j.factorial : ℕ) : k)⁻¹ • α ^ j) * P ((D ^ j) X) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [hμ_tmul, α]; congr 1
      rw [Algebra.smul_def, map_mul, map_pow, ← IsScalarTower.algebraMap_apply k K M,
        ← Algebra.smul_def]
    rw [h1, hdim, taylor_reconstruction p D hD_pow_p α X]

/-- **Simple degree-`p` purely inseparable matrix descent**: let `K / k` be a field extension in
prime characteristic `p` admitting a power basis `pb` of degree `p` with `pb.gen ^ p ∈ k`. Then
for every `B₀ : CSA K` there exists `A : CSA k` such that
`K ⊗[k] A ≃ₐ[K] Matrix (Fin p) (Fin p) B₀`. -/
theorem exists_baseChange_matrix_of_powerBasis_dim_prime
    {k K : Type u} [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP k p]
    (pb : PowerBasis k K) (hdim : pb.dim = p) (a : k) (hgen_pow : pb.gen ^ p = algebraMap k K a)
    (B₀ : CSA.{u, u} K) :
    ∃ A : CSA.{u, u} k, Nonempty ((K ⊗[k] A) ≃ₐ[K] Matrix (Fin p) (Fin p) B₀) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ : Algebra k B₀ := Algebra.compHom B₀ (algebraMap k K)
  have : IsScalarTower k K B₀ := IsScalarTower.of_algebraMap_eq' rfl
  let Mp : CSA.{u, u} K := TauCeti.CSA.matrix B₀ p
  let _ : Algebra k Mp := Algebra.compHom Mp (algebraMap k K)
  have : IsScalarTower k K Mp := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨d, hd_gen, hd_pow_p⟩ := exists_derivation_on_powerBasis p pb hdim a hgen_pow
  obtain ⟨D, hD_mul, hD_gen, hD_pow_p⟩ :=
    exists_matrix_nilpotent_derivation p B₀ d hd_gen hd_pow_p
  have hD_one : D 1 = 0 := by
    have := hD_mul 1 1; rw [mul_one, mul_one, one_mul] at this; exact left_eq_add.mp this
  let A_sub : Subalgebra k Mp :=
    { D.ker with
      one_mem' := hD_one
      mul_mem' := fun {X Y} hX hY ↦ by
        change D (X * Y) = 0
        rw [hD_mul, show D X = 0 from hX, show D Y = 0 from hY, zero_mul, mul_zero, add_zero]
      algebraMap_mem' := fun c ↦ by
        change D (algebraMap k Mp c) = 0
        rw [Algebra.algebraMap_eq_smul_one, map_smul, hD_one, smul_zero] }
  let e : (K ⊗[k] A_sub) ≃ₐ[K] Mp := AlgEquiv.ofBijective _
    (taylor_descent_bijective (k := k) (K := K) (M := Mp) p pb hdim D hD_mul hD_gen hD_pow_p
      A_sub fun _ ↦ Iff.rfl)
  exact ⟨csaOfBaseChangeAlgEquiv A_sub Mp e, ⟨e⟩⟩

/-- **Simple degree-`p` purely inseparable Brauer surjectivity**: if `K / k` has a power basis of
prime degree `p = char(k)` with `pb.gen ^ p ∈ k`, then `baseChange k K : Br(k) →* Br(K)` is
surjective. -/
theorem baseChange_surjective_of_powerBasis_dim_prime
    {k K : Type u} [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP k p]
    (pb : PowerBasis k K) (hdim : pb.dim = p) (a : k) (hgen_pow : pb.gen ^ p = algebraMap k K a) :
    Function.Surjective (baseChange k K) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro x
  induction x using TauCeti.BrauerGroup.inductionOn with
  | h B₀ =>
    obtain ⟨A, ⟨e⟩⟩ :=
      exists_baseChange_matrix_of_powerBasis_dim_prime p pb hdim a hgen_pow B₀
    refine ⟨mk A, ?_⟩
    rw [baseChange_mk]
    exact (mk_eq_mk_of_algEquiv (B := TauCeti.CSA.matrix B₀ p) e).trans (mk_matrix B₀ p)

end PrimeDegreeStep

/-! ### 4. Hochschild's surjectivity theorem for purely inseparable extensions -/

section PurelyInseparableSurjective

private lemma exists_adjoin_powerBasis_dim_p {k K : Type u} [Field k] [Field K] [Algebra k K]
    [IsPurelyInseparable k K] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hnsurj : ¬ Function.Surjective (algebraMap k K)) :
    ∃ (K' : IntermediateField k K) (pb : PowerBasis k K') (a : k),
      pb.dim = p ∧ pb.gen ^ p = algebraMap k K' a := by
  have hp : p.Prime := Fact.out
  obtain ⟨x, hx⟩ : ∃ x : K, x ∉ Set.range (algebraMap k K) := by
    by_contra h; push Not at h; exact hnsurj h
  obtain ⟨n, a, hmin⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C k p x
  have hx_pow : x ^ p ^ n = algebraMap k K a := by
    have haeval : Polynomial.aeval x (Polynomial.X ^ p ^ n - Polynomial.C a) = 0 := by
      rw [← hmin]; exact minpoly.aeval k x
    simpa [map_sub, map_pow, sub_eq_zero] using haeval
  have hn : n ≠ 0 := fun hn0 ↦ by
    rw [hn0, pow_zero, pow_one] at hx_pow; exact hx ⟨a, hx_pow.symm⟩
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let α : K := x ^ p ^ n'
  have hα_pow : α ^ p = algebraMap k K a := by dsimp only [α]; rw [← pow_mul, ← pow_succ, hx_pow]
  have hα_not_mem : α ∉ Set.range (algebraMap k K) := by
    rintro ⟨b, hb⟩
    have hdeg_le := Polynomial.natDegree_le_of_dvd
      (minpoly.dvd k x
        (by simp [α, ← hb] : Polynomial.aeval x (Polynomial.X ^ p ^ n' - Polynomial.C b) = 0))
      (Polynomial.monic_X_pow_sub_C b (pow_pos hp.pos n').ne').ne_zero
    rw [hmin, Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_X_pow_sub_C] at hdeg_le
    have := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self n'); omega
  have hα_int : IsIntegral k α := IsPurelyInseparable.isIntegral' k α
  let K' : IntermediateField k K := IntermediateField.adjoin k ({α} : Set K)
  let pb : PowerBasis k K' := IntermediateField.adjoin.powerBasis hα_int
  refine ⟨K', pb, a, ?_, Subtype.ext hα_pow⟩
  rw [IntermediateField.adjoin.powerBasis_dim hα_int]
  obtain ⟨r, b, hmin_α⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C k p α
  rw [hmin_α, Polynomial.natDegree_X_pow_sub_C]
  have hr_ne : r ≠ 0 := fun hr0 ↦ by
    have haeval := minpoly.aeval k α
    rw [hmin_α, hr0, pow_zero, pow_one, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      sub_eq_zero] at haeval
    exact hα_not_mem ⟨b, haeval.symm⟩
  have hdeg_le := Polynomial.natDegree_le_of_dvd
    (minpoly.dvd k α
      (by simp [hα_pow] : Polynomial.aeval α (Polynomial.X ^ p - Polynomial.C a) = 0))
    (Polynomial.monic_X_pow_sub_C a hp.ne_zero).ne_zero
  rw [hmin_α, Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_X_pow_sub_C] at hdeg_le
  have hr_le : r ≤ 1 := by
    by_contra hgt; push Not at hgt
    have : p < p ^ r := by
      conv_lhs => rw [← pow_one p]
      exact Nat.pow_lt_pow_right hp.one_lt hgt
    omega
  rw [show r = 1 by omega, pow_one]

private lemma baseChange_surjective_of_finrank_eq (n : ℕ) :
    ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] [IsPurelyInseparable k K]
      [FiniteDimensional k K], Module.finrank k K = n →
      Function.Surjective (baseChange k K) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k K _ _ _ _ _ hfin
    by_cases hsurj : Function.Surjective (algebraMap k K)
    · exact baseChange_surjective_of_bijective k K ⟨(algebraMap k K).injective, hsurj⟩
    · obtain ⟨q, hq⟩ := ExpChar.exists k
      rcases hq with _ | ⟨hp_prime⟩
      · have : ExpChar k 1 := ExpChar.zero
        exact False.elim (hsurj fun x ↦ by
          obtain ⟨m, hm⟩ := IsPurelyInseparable.pow_mem k 1 x; simpa using hm)
      · have : Fact q.Prime := ⟨hp_prime⟩
        obtain ⟨K', pb, a, hdim, hgen_pow⟩ := exists_adjoin_powerBasis_dim_p q hsurj
        have : FiniteDimensional k K' := Module.Finite.of_basis pb.basis
        have : FiniteDimensional K' K := Module.Finite.of_restrictScalars_finite k K' K
        have hfin_K' : Module.finrank k K' = q := by
          rw [Module.finrank_eq_card_basis pb.basis, Fintype.card_fin, hdim]
        have hlt : Module.finrank K' K < n := by
          have :=
            Nat.mul_lt_mul_of_pos_right hp_prime.one_lt (Module.finrank_pos (R := K') (M := K))
          rw [one_mul, ← hfin_K', Module.finrank_mul_finrank k K' K, hfin] at this; exact this
        rw [← baseChange_comp k K' K]
        exact (ih (Module.finrank K' K) hlt K' K rfl).comp
          (baseChange_surjective_of_powerBasis_dim_prime q pb hdim a hgen_pow)

/-- **Finite-dimensional Hochschild surjectivity**: for any finite purely inseparable field
extension `K / k`, the Brauer-group scalar-extension map `baseChange k K : Br(k) →* Br(K)` is
surjective. -/
theorem baseChange_surjective_of_isPurelyInseparable_finite
    (k K : Type u) [Field k] [Field K] [Algebra k K] [IsPurelyInseparable k K]
    [FiniteDimensional k K] :
    Function.Surjective (baseChange k K) :=
  baseChange_surjective_of_finrank_eq (Module.finrank k K) k K rfl

/-- **Hochschild's surjectivity theorem**: for an arbitrary (possibly infinite) purely inseparable
field extension `K / k`, the canonical Brauer-group scalar-extension homomorphism
`TauCeti.BrauerGroup.baseChange k K : BrauerGroup k →* BrauerGroup K` is surjective. -/
theorem baseChange_surjective_of_isPurelyInseparable
    (k K : Type u) [Field k] [Field K] [Algebra k K] [IsPurelyInseparable k K] :
    Function.Surjective (baseChange k K) := by
  have : Algebra.IsAlgebraic k K := IsPurelyInseparable.isAlgebraic k K
  intro x
  obtain ⟨K₁, _, y, hy⟩ := exists_finiteDimensional_intermediateField_baseChange_eq k K x
  obtain ⟨z, hz⟩ := baseChange_surjective_of_isPurelyInseparable_finite k K₁ y
  exact ⟨z, by rw [← baseChange_comp k K₁ K, MonoidHom.comp_apply, hz, hy]⟩

/-- Equivalent subgroup formulation of Hochschild's theorem: for any purely inseparable extension
`K / k`, the image of `baseChange k K` is the full Brauer group `⊤`. -/
@[scoped simp, scoped grind =]
theorem range_baseChange_eq_top_of_isPurelyInseparable
    (k K : Type u) [Field k] [Field K] [Algebra k K] [IsPurelyInseparable k K] :
    (baseChange k K).range = ⊤ :=
  MonoidHom.range_eq_top.mpr (baseChange_surjective_of_isPurelyInseparable k K)

end PurelyInseparableSurjective

/-! ### 5. Active purely inseparable witness and separable non-surjectivity counterexample -/

section Witnesses

/-- Over `k = RatFunc (ZMod p)` for any prime `p`, the relative perfect closure
`K = perfectClosure k (AlgebraicClosure k)` is a genuinely proper purely inseparable extension
(`algebraMap k K` is not surjective, since the indeterminate `X` acquires a `p`-th root in `K`). -/
theorem not_surjective_algebraMap_ratFunc_zmod_perfectClosure (p : ℕ) [Fact p.Prime] :
    ¬ Function.Surjective
      (algebraMap (RatFunc (ZMod p))
        (perfectClosure (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))) := by
  have hp : p.Prime := Fact.out
  let k := RatFunc (ZMod p)
  let K := perfectClosure k (AlgebraicClosure k)
  let Xk : k := algebraMap (Polynomial (ZMod p)) k Polynomial.X
  intro hsurj
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k (AlgebraicClosure k) Xk) hp.pos
  have : CharP k p := charP_of_injective_algebraMap (algebraMap (ZMod p) k).injective p
  have : ExpChar k p := ExpChar.prime hp
  have hz_mem : z ∈ K := (mem_perfectClosure_iff_pow_mem p).mpr ⟨1, by
    simpa only [pow_one] using ⟨Xk, hz.symm⟩⟩
  obtain ⟨r, hr⟩ := hsurj ⟨z, hz_mem⟩
  have hr_pow : r ^ p = Xk := by
    apply (algebraMap k (AlgebraicClosure k)).injective
    rw [map_pow, show algebraMap k (AlgebraicClosure k) r = z from congrArg Subtype.val hr, hz]
  have hpoly : r.num ^ p = Polynomial.X * r.denom ^ p := by
    apply IsFractionRing.injective (Polynomial (ZMod p)) k
    have hdenom_ne : algebraMap (Polynomial (ZMod p)) k r.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (ZMod p)) k)).mpr
        (RatFunc.denom_ne_zero r)
    have hnum : algebraMap (Polynomial (ZMod p)) k r.num =
        r * algebraMap (Polynomial (ZMod p)) k r.denom :=
      (div_eq_iff hdenom_ne).mp (RatFunc.num_div_denom r)
    rw [map_pow, hnum, mul_pow, hr_pow, map_mul, map_pow]
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero
    (pow_ne_zero p (RatFunc.denom_ne_zero r)), Polynomial.natDegree_X,
    Polynomial.natDegree_pow] at hdeg
  have h1 : p ∣ p * r.num.natDegree := dvd_mul_right p _
  rw [hdeg] at h1
  exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_right p _)).mp h1)

/-- Active positive witness for Hochschild's theorem on a proper purely inseparable extension:
for every prime `p`, Brauer restriction from `RatFunc (ZMod p)` to its relative perfect closure
inside `AlgebraicClosure (RatFunc (ZMod p))` is surjective. -/
theorem baseChange_ratFunc_zmod_perfectClosure_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective
      (baseChange (RatFunc (ZMod p))
        (perfectClosure (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))) :=
  baseChange_surjective_of_isPurelyInseparable _ _

private lemma baseChange_quaternion_neg_sqrt_two_ne_one (L : Type) [Field L] [Algebra ℚ L]
    [Algebra L ℝ] [IsScalarTower ℚ L ℝ] [Invertible (2 : L)] (u : Lˣ) (x : BrauerGroup.{0, 0} ℚ)
    (hx : baseChange ℚ L x = quaternionClass (-1 : Lˣ) u)
    (hx_real : baseChange ℚ ℝ x = 1) (hu : algebraMap L ℝ u = -Real.sqrt 2) : False := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have hsplit : baseChange L ℝ (quaternionClass (-1 : Lˣ) u) = 1 := by
    rw [← hx, ← MonoidHom.comp_apply, baseChange_comp ℚ L ℝ, hx_real]
  rw [baseChange_quaternionClass, quaternionClass_eq_one_iff_exists_eq_sq_sub_mul_sq] at hsplit
  rcases hsplit with ⟨a, b, hab⟩
  change algebraMap L ℝ u = a ^ 2 - algebraMap L ℝ (-1) * b ^ 2 at hab
  rw [hu, map_neg, map_one] at hab
  nlinarith [Real.sqrt_pos.mpr zero_lt_two, sq_nonneg a, sq_nonneg b]

/-- **Sharpness counterexample**: the purely inseparable hypothesis in Hochschild's theorem cannot
be dropped even for finite Galois extensions. For `L = ℚ(√2) ⊆ ℝ`, the quaternion class
`[(-1, √2)] ∈ Br(L)` splits under `√2 ↦ √2` in `ℝ` but not under `√2 ↦ -√2`, so
`baseChange ℚ ℚ(√2)` is not surjective. -/
theorem not_surjective_baseChange_rat_adjoin_sqrt_two :
    ¬ Function.Surjective (baseChange ℚ (IntermediateField.adjoin ℚ ({Real.sqrt 2} : Set ℝ))) := by
  -- Step 1: Minimal polynomial `X ^ 2 - 2` of `√2` over `ℚ` and conjugate embedding `σ`.
  let L := IntermediateField.adjoin ℚ ({Real.sqrt 2} : Set ℝ)
  have : Invertible (2 : L) := invertibleOfNonzero (by norm_num)
  have : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmonic : (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)).Monic :=
    Polynomial.monic_X_pow_sub_C (2 : ℚ) (by norm_num : 2 ≠ 0)
  have h_int : IsIntegral ℚ (Real.sqrt 2) :=
    ⟨Polynomial.X ^ 2 - Polynomial.C 2, hmonic, by simp [hsq]⟩
  have hmin : minpoly ℚ (Real.sqrt 2) = Polynomial.X ^ 2 - Polynomial.C 2 := by
    have hdvd : minpoly ℚ (Real.sqrt 2) ∣ Polynomial.X ^ 2 - Polynomial.C 2 :=
      minpoly.dvd ℚ (Real.sqrt 2) (by simp [hsq])
    have hdeg_le : (minpoly ℚ (Real.sqrt 2)).natDegree ≤ 2 := by
      simpa [Polynomial.natDegree_X_pow_sub_C] using
        Polynomial.natDegree_le_of_dvd hdvd hmonic.ne_zero
    have hdeg_ge : 2 ≤ (minpoly ℚ (Real.sqrt 2)).natDegree := by
      have hpos : 0 < (minpoly ℚ (Real.sqrt 2)).natDegree := minpoly.natDegree_pos h_int
      have hne1 : (minpoly ℚ (Real.sqrt 2)).natDegree ≠ 1 := fun h1 ↦ by
        obtain ⟨a, ha0, b, hab⟩ := Polynomial.natDegree_eq_one.mp h1
        have haeval := minpoly.aeval ℚ (Real.sqrt 2)
        rw [← hab] at haeval
        refine irrational_sqrt_two ⟨-(b / a), ?_⟩
        simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast] at haeval
        have haR : (a : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr ha0
        push_cast; field_simp [haR]; linarith
      omega
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic h_int) hmonic hdvd
      (by rw [le_antisymm hdeg_le hdeg_ge, Polynomial.natDegree_X_pow_sub_C])).symm
  let pb : PowerBasis ℚ L := IntermediateField.adjoin.powerBasis h_int
  have hpb_min : minpoly ℚ pb.gen = Polynomial.X ^ 2 - Polynomial.C 2 :=
    (minpoly.algHom_eq L.val L.val.injective pb.gen).symm.trans hmin
  let σ : L →ₐ[ℚ] ℝ := pb.lift (-Real.sqrt 2) (by rw [hpb_min]; simp [hsq])
  -- Step 2: Quaternion `[(-1, √2)]` splits under `L ⊆ ℝ` but not under `σ : √2 ↦ -√2`.
  have hgen_val : (pb.gen : ℝ) = Real.sqrt 2 := rfl
  have hgen_ne : pb.gen ≠ 0 := fun h0 ↦ by
    have := congrArg Subtype.val h0
    rw [hgen_val, ZeroMemClass.coe_zero] at this
    exact (Real.sqrt_pos.mpr zero_lt_two).ne' this
  let u : Lˣ := Units.mk0 pb.gen hgen_ne
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (quaternionClass (-1 : Lˣ) u)
  have hpos_split : baseChange L ℝ (quaternionClass (-1 : Lˣ) u) = 1 := by
    rw [baseChange_quaternionClass, quaternionClass_eq_one_iff_exists_eq_sq_sub_mul_sq]
    exact ⟨Real.sqrt (Real.sqrt 2), 0, by simp [u, hgen_val, Real.sq_sqrt (Real.sqrt_nonneg 2)]⟩
  have hx_real : baseChange ℚ ℝ x = 1 := by
    rw [← baseChange_comp ℚ L ℝ, MonoidHom.comp_apply, hx, hpos_split]
  let algσ : Algebra L ℝ := σ.toRingHom.toAlgebra
  have hstσ : @IsScalarTower ℚ L ℝ _ algσ.toSMul _ :=
    @IsScalarTower.of_algebraMap_eq ℚ L ℝ _ _ _ _ algσ _ fun r ↦ (σ.commutes r).symm
  exact @baseChange_quaternion_neg_sqrt_two_ne_one L _ _ algσ hstσ _ u x hx hx_real
    (pb.lift_gen (-Real.sqrt 2) _)

end Witnesses

end PaperLib.BrauerGroup

end
