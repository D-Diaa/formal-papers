/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.RepresentationTheory.GrothendieckGroup.SimpleBasis

import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import TauCeti.Algebra.DualNumber.Basic

/-!
# Jacobson Annihilators and Wedderburn–Artin Semisimple Quotients

This module establishes the module-theoretic characterization of the Jacobson radical as the joint
annihilator of all simple left modules and proves the Wedderburn–Artin structure and dimension
identities for the semisimple quotient `A ⧸ Ring.jacobson A` of a finite-dimensional algebra `A`
over an algebraically closed field `K`, all proved under standard Lean axioms.

## Main results

* `PaperLib.Ring.smul_eq_zero_of_mem_jacobson`,
  `PaperLib.Ring.mem_jacobson_iff_forall_isSimpleModule_smul_eq_zero`: an element of a ring `A`
  belongs to `Ring.jacobson A` if and only if it annihilates every simple left `A`-module.
* `PaperLib.Algebra.exists_algEquiv_pi_end_quotient_jacobson_of_isAlgClosed`: for a
  finite-dimensional algebra `A` over an algebraically closed field `K`, there exists a finite
  exhaustive pairwise non-isomorphic family `S : Fin m → FGModuleCat A` of simple `A`-modules
  together with a `K`-algebra isomorphism
  `(A ⧸ Ring.jacobson A) ≃ₐ[K] ∀ i : Fin m, Module.End K (S i).obj`.
* `PaperLib.Algebra.sum_finrank_sq_le_finrank_quotient_jacobson`,
  `PaperLib.Algebra.finrank_quotient_jacobson_eq_sum_sq`: Bessel-type inequality and exact
  sum-of-squares identity `Module.finrank K (A ⧸ Ring.jacobson A) = ∑ i, finrank K (S i).obj ^ 2`.
* `PaperLib.Algebra.jacobson_prod_field_eq_bot`,
  `PaperLib.Algebra.finrank_quotient_jacobson_prod_algClosure_rat`,
  `PaperLib.Algebra.jacobson_dualNumber_ne_bot`,
  `PaperLib.Algebra.finrank_quotient_jacobson_dualNumber_lt`: semisimple product and
  non-semisimple dual-number evaluations over fields and `AlgebraicClosure ℚ`.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Springer, 2001,
  `doi:10.1007/978-1-4419-8616-0`.
* S. Lang, *Algebra*, 3rd ed., Springer, 2002, `doi:10.1007/978-1-4613-0041-0`.
* N. Jacobson, *Basic Algebra II*, 2nd ed., W. H. Freeman, 1989.
* C. W. Curtis and I. Reiner, *Methods of Representation Theory*, Vol. 1, John Wiley & Sons, 1981.

## Tags

Jacobson radical, Wedderburn-Artin, semisimple quotient, simple module, representation theory
-/

public section

open scoped Matrix ModuleCat

universe u v w

namespace PaperLib

/-! ### Jacobson radical as annihilator of simple modules -/

namespace Ring

/-- Every element of `Ring.jacobson A` annihilates every simple left `A`-module, in any
universe. -/
theorem smul_eq_zero_of_mem_jacobson {A : Type u} [Ring A] {S : Type w} [AddCommGroup S]
    [Module A S] [IsSimpleModule A S] {a : A} (ha : a ∈ _root_.Ring.jacobson A) (v : S) :
    a • v = 0 :=
  Module.mem_annihilator.mp (IsSemisimpleModule.jacobson_le_annihilator (R := A) (M := S) ha) v

/-- An element of a ring `A` lies in the Jacobson radical `Ring.jacobson A` if and only if it
annihilates every simple left `A`-module. -/
theorem mem_jacobson_iff_forall_isSimpleModule_smul_eq_zero {A : Type u} [Ring A] (a : A) :
    a ∈ _root_.Ring.jacobson A ↔
      ∀ (S : Type u) [AddCommGroup S] [Module A S] [IsSimpleModule A S], ∀ v : S, a • v = 0 := by
  refine ⟨fun ha S _ _ _ v ↦ smul_eq_zero_of_mem_jacobson ha v, fun h ↦ ?_⟩
  rw [_root_.Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf]
  intro m hm
  have hsimple : IsSimpleModule A (A ⧸ m) :=
    isSimpleModule_iff_quot_maximal.mpr ⟨m, hm, ⟨LinearEquiv.refl A (A ⧸ m)⟩⟩
  have hzero := h (A ⧸ m) (Submodule.Quotient.mk (1 : A))
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at hzero
  exact hzero

end Ring

/-! ### Wedderburn–Artin semisimple quotient over algebraically closed fields -/

namespace Algebra

section WedderburnQuotient

@[ext]
private structure BlockMod {K : Type v} {A : Type u} [Field K] [Ring A] [Algebra K A]
    {m : ℕ} {d : Fin m → ℕ}
    (_e : (A ⧸ _root_.Ring.jacobson A) ≃ₐ[K] ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K)
    (i : Fin m) where
  vec : Fin (d i) → K

private noncomputable def blockProj {K : Type v} {A : Type u} [Field K] [Ring A] [Algebra K A]
    {m : ℕ} {d : Fin m → ℕ}
    (e : (A ⧸ _root_.Ring.jacobson A) ≃ₐ[K] ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K)
    (i : Fin m) : A →ₐ[K] Matrix (Fin (d i)) (Fin (d i)) K :=
  (Pi.evalAlgHom K (fun j ↦ Matrix (Fin (d j)) (Fin (d j)) K) i).comp
    (e.toAlgHom.comp (Ideal.Quotient.mkₐ K (_root_.Ring.jacobson A)))

private lemma blockProj_surjective {K : Type v} {A : Type u} [Field K] [Ring A] [Algebra K A]
    {m : ℕ} {d : Fin m → ℕ}
    (e : (A ⧸ _root_.Ring.jacobson A) ≃ₐ[K] ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K)
    (i : Fin m) : Function.Surjective (blockProj e i) :=
  (Function.surjective_eval i).comp (e.surjective.comp (Ideal.Quotient.mkₐ_surjective K _))

private instance instAddCommGroupBlockMod {K : Type v} {A : Type u} [Field K] [Ring A]
    [Algebra K A] {m : ℕ} {d : Fin m → ℕ}
    (e : (A ⧸ _root_.Ring.jacobson A) ≃ₐ[K] ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K)
    (i : Fin m) : AddCommGroup (BlockMod e i) where
  add x y := ⟨x.vec + y.vec⟩
  add_assoc x y z := by ext j; exact add_assoc (x.vec j) (y.vec j) (z.vec j)
  zero := ⟨0⟩
  zero_add x := by ext j; exact zero_add (x.vec j)
  add_zero x := by ext j; exact add_zero (x.vec j)
  nsmul n x := ⟨n • x.vec⟩
  nsmul_zero x := by ext j; exact zero_nsmul (x.vec j)
  nsmul_succ n x := by ext j; exact succ_nsmul (x.vec j) n
  neg x := ⟨-x.vec⟩
  zsmul z x := ⟨z • x.vec⟩
  zsmul_zero' x := by ext j; exact zero_zsmul (x.vec j)
  zsmul_succ' n x := by ext j; exact SubNegMonoid.zsmul_succ' n (x.vec j)
  zsmul_neg' n x := by ext j; exact SubNegMonoid.zsmul_neg' n (x.vec j)
  neg_add_cancel x := by ext j; exact neg_add_cancel (x.vec j)
  add_comm x y := by ext j; exact add_comm (x.vec j) (y.vec j)

@[simp]
private lemma blockMod_vec_zero {K : Type v} {A : Type u} [Field K] [Ring A] [Algebra K A]
    {m : ℕ} {d : Fin m → ℕ}
    (e : (A ⧸ _root_.Ring.jacobson A) ≃ₐ[K] ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K)
    (i : Fin m) : (0 : BlockMod e i).vec = 0 := rfl

@[simp]
private lemma blockMod_vec_add {K : Type v} {A : Type u} [Field K] [Ring A] [Algebra K A]
    {m : ℕ} {d : Fin m → ℕ}
    (e : (A ⧸ _root_.Ring.jacobson A) ≃ₐ[K] ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K)
    (i : Fin m) (x y : BlockMod e i) : (x + y).vec = x.vec + y.vec := rfl

private instance instModuleKBlockMod {K : Type v} {A : Type u} [Field K] [Ring A] [Algebra K A]
    {m : ℕ} {d : Fin m → ℕ}
    (e : (A ⧸ _root_.Ring.jacobson A) ≃ₐ[K] ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K)
    (i : Fin m) : Module K (BlockMod e i) where
  smul c x := ⟨c • x.vec⟩
  one_smul x := by ext j; exact one_smul K (x.vec j)
  mul_smul c₁ c₂ x := by ext j; exact mul_smul c₁ c₂ (x.vec j)
  smul_zero c := by ext; exact smul_zero c
  smul_add c x y := by ext j; exact smul_add c (x.vec j) (y.vec j)
  add_smul c₁ c₂ x := by ext j; exact add_smul c₁ c₂ (x.vec j)
  zero_smul x := by ext j; exact zero_smul K (x.vec j)

private def blockModLinearEquiv {K : Type v} {A : Type u} [Field K] [Ring A] [Algebra K A]
    {m : ℕ} {d : Fin m → ℕ}
    (e : (A ⧸ _root_.Ring.jacobson A) ≃ₐ[K] ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K)
    (i : Fin m) : BlockMod e i ≃ₗ[K] (Fin (d i) → K) where
  toFun := BlockMod.vec
  invFun := BlockMod.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instSMulABlockMod {K : Type v} {A : Type u} [Field K] [Ring A]
    [Algebra K A] {m : ℕ} {d : Fin m → ℕ}
    (e : (A ⧸ _root_.Ring.jacobson A) ≃ₐ[K] ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K)
    (i : Fin m) : SMul A (BlockMod e i) where
  smul a x := ⟨(blockProj e i a) *ᵥ x.vec⟩

private lemma blockMod_smul_vec {K : Type v} {A : Type u} [Field K] [Ring A] [Algebra K A]
    {m : ℕ} {d : Fin m → ℕ}
    (e : (A ⧸ _root_.Ring.jacobson A) ≃ₐ[K] ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K)
    (i : Fin m) (a : A) (x : BlockMod e i) :
    (a • x).vec = (blockProj e i a) *ᵥ x.vec := rfl

private noncomputable instance instModuleABlockMod {K : Type v} {A : Type u} [Field K] [Ring A]
    [Algebra K A] {m : ℕ} {d : Fin m → ℕ}
    (e : (A ⧸ _root_.Ring.jacobson A) ≃ₐ[K] ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K)
    (i : Fin m) : Module A (BlockMod e i) where
  one_smul x := by
    ext j
    rw [blockMod_smul_vec, map_one, Matrix.one_mulVec]
  mul_smul a b x := by
    ext j
    rw [blockMod_smul_vec, blockMod_smul_vec, blockMod_smul_vec, map_mul, Matrix.mulVec_mulVec]
  smul_zero a := by
    ext j
    rw [blockMod_smul_vec, blockMod_vec_zero, Matrix.mulVec_zero]
  smul_add a x y := by
    ext j
    rw [blockMod_smul_vec, blockMod_vec_add, blockMod_vec_add, blockMod_smul_vec,
      blockMod_smul_vec, Matrix.mulVec_add]
  add_smul a b x := by
    ext j
    rw [blockMod_smul_vec, blockMod_vec_add, blockMod_smul_vec, blockMod_smul_vec,
      map_add, Matrix.add_mulVec]
  zero_smul x := by
    ext j
    rw [blockMod_smul_vec, blockMod_vec_zero, map_zero, Matrix.zero_mulVec]

private instance instIsScalarTowerBlockMod {K : Type v} {A : Type u} [Field K] [Ring A]
    [Algebra K A] {m : ℕ} {d : Fin m → ℕ}
    (e : (A ⧸ _root_.Ring.jacobson A) ≃ₐ[K] ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K)
    (i : Fin m) : IsScalarTower K A (BlockMod e i) where
  smul_assoc c a x := by
    ext p
    rw [blockMod_smul_vec, map_smul, Matrix.smul_mulVec]
    rfl

private noncomputable def matrixEndAlgEquiv {K : Type v} {A : Type u} [Field K] [Ring A]
    [Algebra K A] {m : ℕ} {d : Fin m → ℕ}
    (e : (A ⧸ _root_.Ring.jacobson A) ≃ₐ[K] ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K)
    (S : Fin m → FGModuleCat.{u} A)
    (hblockEq : ∀ i, (S i : Type u) ≃ₗ[A] BlockMod e i) (i : Fin m) :
    Matrix (Fin (d i)) (Fin (d i)) K ≃ₐ[K] Module.End K (S i).obj :=
  let eK : ((S i).obj : Type u) ≃ₗ[K] (Fin (d i) → K) :=
    ((hblockEq i).restrictScalars K).trans (blockModLinearEquiv e i)
  LinearMap.toMatrixAlgEquiv'.symm.trans (eK.symm.conjAlgEquiv K)

private noncomputable def piMatrixEndAlgEquiv {K : Type v} {A : Type u} [Field K] [Ring A]
    [Algebra K A] {m : ℕ} {d : Fin m → ℕ}
    (e : (A ⧸ _root_.Ring.jacobson A) ≃ₐ[K] ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K)
    (S : Fin m → FGModuleCat.{u} A)
    (hblockEq : ∀ i, (S i : Type u) ≃ₗ[A] BlockMod e i) :
    (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K) ≃ₐ[K]
      ∀ i : Fin m, Module.End K (S i).obj :=
  AlgEquiv.piCongrRight (matrixEndAlgEquiv e S hblockEq)

private lemma blockMod_isSimple {K : Type v} {A : Type u} [Field K] [Ring A] [Algebra K A]
    {m : ℕ} {d : Fin m → ℕ}
    (e : (A ⧸ _root_.Ring.jacobson A) ≃ₐ[K] ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K)
    (i : Fin m) [NeZero (d i)] :
    IsSimpleModule A (BlockMod e i) := by
  have hnt : Nontrivial (BlockMod e i) := by
    let idx0 : Fin (d i) := ⟨0, Nat.pos_of_ne_zero (NeZero.ne (d i))⟩
    refine ⟨⟨⟨Pi.single idx0 1⟩, 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun z : BlockMod e i ↦ z.vec idx0) h
    simp [idx0] at h0
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨hnt, fun x hx w ↦ ?_⟩
  have hne : ∃ r : Fin (d i), x.vec r ≠ 0 := by
    by_contra! hall
    apply hx
    exact BlockMod.ext (funext hall)
  obtain ⟨r, hr⟩ := hne
  let M : Matrix (Fin (d i)) (Fin (d i)) K :=
    fun p q ↦ if q = r then w.vec p * (x.vec r)⁻¹ else 0
  obtain ⟨a, ha⟩ := blockProj_surjective e i M
  refine ⟨a, BlockMod.ext ?_⟩
  change (blockProj e i a) *ᵥ x.vec = w.vec
  rw [ha]
  ext p
  simp [M, Matrix.mulVec, dotProduct, hr]

private lemma linearEquiv_of_ne_zero_of_isSimple {A : Type u} [Ring A]
    {M N : Type*} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [AddCommGroup N] [Module A N] [IsSimpleModule A N]
    (f : M →ₗ[A] N) (hf : f ≠ 0) : Nonempty (M ≃ₗ[A] N) := by
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    rcases eq_bot_or_eq_top (LinearMap.ker f) with hbot | htop
    · exact hbot
    · exfalso
      apply hf
      ext x
      exact LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    rcases eq_bot_or_eq_top (LinearMap.range f) with hbot | htop
    · exfalso
      apply hf
      ext x
      have hx : f x ∈ (⊥ : Submodule A N) := hbot ▸ LinearMap.mem_range_self f x
      exact (Submodule.mem_bot A).mp hx
    · exact htop
  exact ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩⟩

private lemma sum_piSingle_matrixSingle_eq_one (K : Type v) [Field K] {m : ℕ} (d : Fin m → ℕ) :
    (∑ i : Fin m, ∑ k : Fin (d i),
      (Pi.single i (Matrix.single k k (1 : K)) :
        ∀ j, Matrix (Fin (d j)) (Fin (d j)) K)) = 1 := by
  have hblock (i : Fin m) :
      (∑ k : Fin (d i),
        (Pi.single i (Matrix.single k k (1 : K)) :
          ∀ j, Matrix (Fin (d j)) (Fin (d j)) K)) =
        Pi.single i (1 : Matrix (Fin (d i)) (Fin (d i)) K) := by
    ext j p q
    rw [Finset.sum_apply, Matrix.sum_apply]
    rcases eq_or_ne j i with rfl | hji
    · simp only [Pi.single_eq_same, Matrix.one_apply]
      rcases eq_or_ne p q with rfl | hpq
      · rw [Finset.sum_eq_single p]
        · simp [Matrix.single]
        · intro k _ hkp
          simp [Matrix.single, hkp]
        · simp
      · refine (Finset.sum_eq_zero fun k _ ↦ ?_).trans
          (ite_eq_right_iff.mpr fun h ↦ absurd h hpq).symm
        by_cases hkp : k = p
        · subst hkp; simp [Matrix.single, hpq]
        · simp [Matrix.single, hkp]
    · simp [Pi.single_eq_of_ne hji]
  simp_rw [hblock]
  funext j
  rw [Finset.sum_apply]
  simp

private lemma blockMod_noniso {K : Type v} {A : Type u} [Field K] [Ring A] [Algebra K A]
    {m : ℕ} {d : Fin m → ℕ}
    (e : (A ⧸ _root_.Ring.jacobson A) ≃ₐ[K] ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K)
    (S : Fin m → FGModuleCat.{u} A) (hblockEq : ∀ i, (S i : Type u) ≃ₗ[A] BlockMod e i)
    [∀ i, NeZero (d i)] :
    Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j) := by
  intro i j hij
  refine ⟨fun f ↦ ?_⟩
  let idx0 : Fin (d i) := ⟨0, Nat.pos_of_ne_zero (NeZero.ne (d i))⟩
  let v₀ : BlockMod e i := ⟨Pi.single idx0 1⟩
  have hv₀ : v₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : BlockMod e i ↦ z.vec idx0) h
    simp [v₀, idx0] at h0
  let f' : BlockMod e i ≃ₗ[A] BlockMod e j := (hblockEq i).symm.trans (f.trans (hblockEq j))
  obtain ⟨z, hz⟩ := (e.surjective.comp Ideal.Quotient.mk_surjective) (Pi.single i 1)
  have hzx : z • v₀ = v₀ := by
    ext p
    rw [blockMod_smul_vec]
    have hbp : blockProj e i z = 1 := by
      have := congrArg (fun fn : ∀ k, Matrix (Fin (d k)) (Fin (d k)) K ↦ fn i) hz
      simpa [blockProj, Pi.single_apply] using this
    simp [hbp]
  have hzy : z • f' v₀ = 0 := by
    ext p
    rw [blockMod_smul_vec]
    have hbp : blockProj e j z = 0 := by
      have := congrArg (fun fn : ∀ k, Matrix (Fin (d k)) (Fin (d k)) K ↦ fn j) hz
      simpa [blockProj, Pi.single_apply, hij.symm] using this
    simp [hbp]
  have hfix : f' v₀ = 0 := by
    have hmap := f'.map_smul z v₀
    rw [hzx, hzy] at hmap
    exact hmap
  exact hv₀ (f'.injective (hfix.trans (map_zero f').symm))

private lemma blockMod_exhaustive {K : Type v} {A : Type u} [Field K] [Ring A] [Algebra K A]
    {m : ℕ} {d : Fin m → ℕ}
    (e : (A ⧸ _root_.Ring.jacobson A) ≃ₐ[K] ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) K)
    (S : Fin m → FGModuleCat.{u} A) (hblockEq : ∀ i, (S i : Type u) ≃ₗ[A] BlockMod e i)
    [∀ i, NeZero (d i)] :
    TauCeti.IsExhaustiveSimpleFamily S := by
  classical
  rw [TauCeti.isExhaustiveSimpleFamily_iff]
  intro M hM
  have : IsSimpleModule A M := hM
  have := IsSimpleModule.nontrivial A M
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  let unitMat (i : Fin m) (k : Fin (d i)) : ∀ j, Matrix (Fin (d j)) (Fin (d j)) K :=
    Pi.single i (Matrix.single k k 1)
  have hsum_one : (∑ i : Fin m, ∑ k : Fin (d i), unitMat i k) = 1 :=
    sum_piSingle_matrixSingle_eq_one K d
  let liftMat (i : Fin m) (k : Fin (d i)) : A :=
    Classical.choose ((e.surjective.comp Ideal.Quotient.mk_surjective) (unitMat i k))
  have hliftMat (i : Fin m) (k : Fin (d i)) :
      e (Ideal.Quotient.mk (_root_.Ring.jacobson A) (liftMat i k)) = unitMat i k :=
    Classical.choose_spec ((e.surjective.comp Ideal.Quotient.mk_surjective) (unitMat i k))
  have hsum_jac : (∑ i : Fin m, ∑ k : Fin (d i), liftMat i k) - 1 ∈ _root_.Ring.jacobson A := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply e.injective
    rw [map_zero, map_sub, map_sub, map_one, map_one]
    simp_rw [map_sum, hliftMat]
    exact sub_eq_zero.mpr hsum_one
  have hv_sum : (∑ i : Fin m, ∑ k : Fin (d i), liftMat i k • v) = v := by
    have hk := Ring.smul_eq_zero_of_mem_jacobson hsum_jac v
    rw [sub_smul, one_smul, sub_eq_zero] at hk
    simpa only [Finset.sum_smul] using hk
  have hex_nz : ∃ (i : Fin m) (k : Fin (d i)), liftMat i k • v ≠ 0 := by
    by_contra! hall
    apply hv
    rw [← hv_sum]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ hall i k
  obtain ⟨i, k, hik⟩ := hex_nz
  let wk : BlockMod e i := ⟨Pi.single k 1⟩
  have hwk : wk ≠ 0 := fun h ↦ by
    have := congrArg (fun z : BlockMod e i ↦ z.vec k) h
    simp [wk] at this
  have hker_le : LinearMap.ker (LinearMap.toSpanSingleton A (BlockMod e i) wk) ≤
      LinearMap.ker (LinearMap.toSpanSingleton A M (liftMat i k • v)) := by
    intro a ha
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at ha ⊢
    have hmul_jac : a * liftMat i k ∈ _root_.Ring.jacobson A := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
      apply e.injective
      rw [map_mul, map_zero, hliftMat]
      ext j p q
      rcases eq_or_ne j i with rfl | hij
      · rw [Pi.mul_apply, Pi.zero_apply]
        have hunit : unitMat j k j = Matrix.single k k 1 := Pi.single_eq_same j _
        rw [hunit, Matrix.mul_apply, Matrix.zero_apply]
        rcases eq_or_ne q k with rfl | hqk
        · have hcol : (blockProj e j a *ᵥ wk.vec) p = 0 := by
            have := congrArg (fun z : BlockMod e j ↦ z.vec p) ha
            simpa [blockMod_smul_vec, wk] using this
          have hbp : e (Ideal.Quotient.mk (_root_.Ring.jacobson A) a) j p q = 0 := by
            rw [Matrix.mulVec, dotProduct] at hcol
            rw [Finset.sum_eq_single q] at hcol
            · simpa [blockProj, wk] using hcol
            · intro b _ hbq
              simp [wk, Pi.single_eq_of_ne hbq]
            · simp
          rw [Finset.sum_eq_single q]
          · simp [Matrix.single, hbp]
          · intro b _ hbq
            simp [Matrix.single, hbq.symm]
          · simp
        · refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp [Matrix.single, hqk.symm]
      · rw [Pi.mul_apply, Pi.zero_apply]
        have hunit : unitMat i k j = 0 := Pi.single_eq_of_ne hij _
        rw [hunit, mul_zero, Matrix.zero_apply]
    have hz := Ring.smul_eq_zero_of_mem_jacobson hmul_jac v
    rwa [mul_smul] at hz
  have : IsSimpleModule A (BlockMod e i) := blockMod_isSimple e i
  have hsurj_wk := IsSimpleModule.toSpanSingleton_surjective A hwk
  let qEquiv := (LinearMap.toSpanSingleton A (BlockMod e i) wk).quotKerEquivOfSurjective hsurj_wk
  let toM : BlockMod e i →ₗ[A] M :=
    ((LinearMap.ker (LinearMap.toSpanSingleton A (BlockMod e i) wk)).liftQ
      (LinearMap.toSpanSingleton A M (liftMat i k • v)) hker_le).comp qEquiv.symm.toLinearMap
  have htoM_nz : toM wk ≠ 0 := by
    have h1 : qEquiv (Submodule.Quotient.mk 1) = wk := by
      change (LinearMap.toSpanSingleton A (BlockMod e i) wk) 1 = wk
      simp
    have hq : qEquiv.symm wk = Submodule.Quotient.mk 1 :=
      qEquiv.injective (by rw [qEquiv.apply_symm_apply, h1])
    change ((LinearMap.ker (LinearMap.toSpanSingleton A (BlockMod e i) wk)).liftQ
      (LinearMap.toSpanSingleton A M (liftMat i k • v)) hker_le) (qEquiv.symm wk) ≠ 0
    rw [hq, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]
    exact hik
  have htoM_ne : toM ≠ 0 := fun h ↦ htoM_nz (by simp [h])
  obtain ⟨eM⟩ := linearEquiv_of_ne_zero_of_isSimple toM htoM_ne
  exact ⟨i, ⟨eM.symm.trans (hblockEq i).symm⟩⟩

/-- **Wedderburn–Artin semisimple quotient over an algebraically closed field**: for any
finite-dimensional algebra `A` over an algebraically closed field `K`, there exist `m : ℕ` and an
exhaustive pairwise non-isomorphic family of simple finitely generated `A`-modules
`S : Fin m → FGModuleCat.{u} A` such that `A ⧸ Ring.jacobson A` is `K`-algebra isomorphic to
`∀ i : Fin m, Module.End K (S i).obj`. -/
theorem exists_algEquiv_pi_end_quotient_jacobson_of_isAlgClosed
    (K : Type v) (A : Type u) [Field K] [IsAlgClosed K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] :
    ∃ (m : ℕ) (S : Fin m → FGModuleCat.{u} A),
      (∀ i, IsSimpleModule A (S i)) ∧
      (Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j)) ∧
      TauCeti.IsExhaustiveSimpleFamily S ∧
      Nonempty ((A ⧸ _root_.Ring.jacobson A) ≃ₐ[K] ∀ i : Fin m, Module.End K (S i).obj) := by
  classical
  -- Step 1: Decompose the semisimple quotient via Wedderburn–Artin over `K`.
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  have : IsSemisimpleRing (A ⧸ _root_.Ring.jacobson A) := IsSemiprimaryRing.isSemisimpleRing
  obtain ⟨m, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K (A ⧸ _root_.Ring.jacobson A)
  have : ∀ i, NeZero (d i) := hd
  have : ∀ i, IsSimpleModule A (BlockMod e i) := fun i ↦ blockMod_isSimple e i
  -- Step 2: Realize each column module `BlockMod e i` as an `FGModuleCat.{u} A`.
  let v₀ (i : Fin m) : BlockMod e i :=
    ⟨Pi.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne (d i))⟩ 1⟩
  have hv₀ (i : Fin m) : v₀ i ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : BlockMod e i ↦
      z.vec ⟨0, Nat.pos_of_ne_zero (NeZero.ne (d i))⟩) h
    simp [v₀] at h0
  let maxId (i : Fin m) : Ideal A :=
    LinearMap.ker (LinearMap.toSpanSingleton A (BlockMod e i) (v₀ i))
  obtain ⟨S, ⟨hblockEq⟩⟩ : ∃ (S : Fin m → FGModuleCat.{u} A),
      Nonempty (∀ i, (S i : Type u) ≃ₗ[A] BlockMod e i) :=
    ⟨fun i ↦ FGModuleCat.of A (A ⧸ maxId i), ⟨fun i ↦
      LinearMap.quotKerEquivOfSurjective _ (IsSimpleModule.toSpanSingleton_surjective A (hv₀ i))⟩⟩
  -- Step 3: Verify simplicity, pairwise non-isomorphism, exhaustiveness, and `End_K` isomorphism.
  have hS_simple : ∀ i, IsSimpleModule A (S i) := fun i ↦ IsSimpleModule.congr (hblockEq i)
  have hS_noniso := blockMod_noniso e S hblockEq
  have hS_exh := blockMod_exhaustive e S hblockEq
  exact ⟨m, S, hS_simple, hS_noniso, hS_exh, ⟨e.trans (piMatrixEndAlgEquiv e S hblockEq)⟩⟩

private lemma finrank_quotient_jacobson_eq_sum_sq_of_algEquiv
    (K : Type v) (A : Type u) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    {m : ℕ} (S : Fin m → FGModuleCat.{u} A)
    (e : (A ⧸ _root_.Ring.jacobson A) ≃ₐ[K] ∀ j : Fin m, Module.End K (S j).obj) :
    Module.finrank K (A ⧸ _root_.Ring.jacobson A) =
      ∑ j : Fin m, Module.finrank K (S j).obj ^ 2 := by
  have hfinS (j : Fin m) : FiniteDimensional K (S j).obj := Module.Finite.trans A (S j).obj
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Module.finrank_linearMap, sq]

private lemma injective_index_of_pairwise_noniso_of_exists_equiv
    {A : Type u} [Ring A] {ι ι' : Type*}
    {T : ι → FGModuleCat.{u} A} {S : ι' → FGModuleCat.{u} A}
    (hnoniso : Pairwise fun i₁ i₂ ↦ IsEmpty ((T i₁ : Type u) ≃ₗ[A] T i₂))
    {f : ι → ι'} (hf : ∀ i, Nonempty ((T i : Type u) ≃ₗ[A] S (f i))) :
    Function.Injective f := by
  intro i₁ i₂ heq
  by_contra hne
  exact (hnoniso hne).false ((hf i₁).some.trans (heq ▸ (hf i₂).some.symm))

/-- Every finite pairwise non-isomorphic family of simple `A`-modules has sum of squared
`K`-dimensions at most `Module.finrank K (A ⧸ Ring.jacobson A)`. -/
theorem sum_finrank_sq_le_finrank_quotient_jacobson
    (K : Type v) (A : Type u) [Field K] [IsAlgClosed K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {ι : Type*} [Fintype ι]
    (T : ι → FGModuleCat.{u} A) [∀ i, IsSimpleModule A (T i)]
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((T i : Type u) ≃ₗ[A] T j)) :
    ∑ i : ι, Module.finrank K (T i).obj ^ 2 ≤ Module.finrank K (A ⧸ _root_.Ring.jacobson A) := by
  classical
  obtain ⟨m, S, _, _, hS_exh, ⟨e⟩⟩ :=
    exists_algEquiv_pi_end_quotient_jacobson_of_isAlgClosed K A
  have hdimA := finrank_quotient_jacobson_eq_sum_sq_of_algEquiv K A S e
  have hex : ∀ i : ι, ∃ j : Fin m, Nonempty ((T i : Type u) ≃ₗ[A] S j) := fun i ↦
    (TauCeti.isExhaustiveSimpleFamily_iff S).mp hS_exh (T i) inferInstance
  choose f hf using hex
  have hf_inj := injective_index_of_pairwise_noniso_of_exists_equiv hnoniso hf
  have hdimT (i : ι) : Module.finrank K (T i).obj = Module.finrank K (S (f i)).obj :=
    (((hf i).some).restrictScalars K).finrank_eq
  calc ∑ i : ι, Module.finrank K (T i).obj ^ 2
      = ∑ i : ι, Module.finrank K (S (f i)).obj ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hdimT i]
    _ = ∑ j ∈ Finset.univ.image f, Module.finrank K (S j).obj ^ 2 :=
        (Finset.sum_image (f := fun j : Fin m ↦ Module.finrank K (S j).obj ^ 2)
          fun a _ b _ hab ↦ hf_inj hab).symm
    _ ≤ ∑ j : Fin m, Module.finrank K (S j).obj ^ 2 :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = Module.finrank K (A ⧸ _root_.Ring.jacobson A) := hdimA.symm

/-- For any finite exhaustive pairwise non-isomorphic family `S` of simple `A`-modules over an
algebraically closed field `K`, `Module.finrank K (A ⧸ Ring.jacobson A)` equals the sum of the
squares of the `K`-dimensions of `S i`. -/
theorem finrank_quotient_jacobson_eq_sum_sq
    (K : Type v) (A : Type u) [Field K] [IsAlgClosed K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {I : Type*} [Fintype I]
    (S : I → FGModuleCat.{u} A) [∀ i, IsSimpleModule A (S i)]
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j))
    (hexh : TauCeti.IsExhaustiveSimpleFamily S) :
    Module.finrank K (A ⧸ _root_.Ring.jacobson A) = ∑ i : I, Module.finrank K (S i).obj ^ 2 := by
  classical
  obtain ⟨m, S₀, _, hS₀_noniso, hS₀_exh, ⟨e⟩⟩ :=
    exists_algEquiv_pi_end_quotient_jacobson_of_isAlgClosed K A
  have hdimA := finrank_quotient_jacobson_eq_sum_sq_of_algEquiv K A S₀ e
  choose f hf using fun i : I ↦
    (TauCeti.isExhaustiveSimpleFamily_iff S₀).mp hS₀_exh (S i) inferInstance
  choose g hg using fun j : Fin m ↦
    (TauCeti.isExhaustiveSimpleFamily_iff S).mp hexh (S₀ j) inferInstance
  have hf_inj := injective_index_of_pairwise_noniso_of_exists_equiv hnoniso hf
  have hfg (j : Fin m) : f (g j) = j := by
    by_contra hne
    exact (hS₀_noniso hne).false ((hf (g j)).some.symm.trans (hg j).some.symm)
  let eqv : I ≃ Fin m := Equiv.ofBijective f ⟨hf_inj, fun j ↦ ⟨g j, hfg j⟩⟩
  have hdim (i : I) : Module.finrank K (S i).obj = Module.finrank K (S₀ (eqv i)).obj :=
    (((hf i).some).restrictScalars K).finrank_eq
  rw [hdimA, ← eqv.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hdim i]

end WedderburnQuotient

/-! ### Semisimple and non-semisimple witnesses -/

section Witnesses

/-- For any field `K`, the product algebra `K × K` has trivial Jacobson radical. -/
theorem jacobson_prod_field_eq_bot (K : Type u) [Field K] :
    _root_.Ring.jacobson (K × K) = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  rw [_root_.Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf] at hp
  have hm₁ : (RingHom.ker (RingHom.fst K K)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (RingHom.fst K K) Prod.fst_surjective
  have hm₂ : (RingHom.ker (RingHom.snd K K)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (RingHom.snd K K) Prod.snd_surjective
  have hp₁ : p.1 = 0 := RingHom.mem_ker.mp (hp hm₁)
  have hp₂ : p.2 = 0 := RingHom.mem_ker.mp (hp hm₂)
  exact (Submodule.mem_bot (K × K)).mpr (Prod.ext hp₁ hp₂)

/-- Over `AlgebraicClosure ℚ`, the semisimple product algebra `K × K` has semisimple quotient of
`K`-dimension `2`. -/
theorem finrank_quotient_jacobson_prod_algClosure_rat :
    Module.finrank (AlgebraicClosure ℚ)
      ((AlgebraicClosure ℚ × AlgebraicClosure ℚ) ⧸
        _root_.Ring.jacobson (AlgebraicClosure ℚ × AlgebraicClosure ℚ)) = 2 := by
  let K := AlgebraicClosure ℚ
  have hbot : (_root_.Ring.jacobson (K × K)).restrictScalars K = ⊥ := by
    ext x
    simp [jacobson_prod_field_eq_bot K]
  change Module.finrank K ((K × K) ⧸ (_root_.Ring.jacobson (K × K)).restrictScalars K) = 2
  rw [(Submodule.quotEquivOfEqBot _ hbot).finrank_eq, Module.finrank_prod, Module.finrank_self]

private lemma eps_mem_jacobson_dualNumber (K : Type u) [Field K] :
    (DualNumber.eps : DualNumber K) ∈ _root_.Ring.jacobson (DualNumber K) := by
  rw [Ring.mem_jacobson_iff_forall_isSimpleModule_smul_eq_zero]
  intro S _ _ _ v
  let f : S →ₗ[DualNumber K] S :=
    { toFun := fun w ↦ (DualNumber.eps : DualNumber K) • w
      map_add' := fun x y ↦ smul_add _ x y
      map_smul' := fun a w ↦ by
        simp only [RingHom.id_apply, smul_smul, mul_comm] }
  rcases eq_bot_or_eq_top (LinearMap.ker f) with hbot | htop
  · have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hbot
    have hf2 : f (f v) = 0 := by
      change (DualNumber.eps : DualNumber K) • ((DualNumber.eps : DualNumber K) • v) = 0
      rw [smul_smul, DualNumber.eps_mul_eps]
      exact zero_smul (DualNumber K) v
    have hv0 : v = 0 := hinj (hinj (hf2.trans (by rw [map_zero, map_zero])))
    rw [hv0, smul_zero]
  · exact LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)

/-- Over any field `K`, the dual numbers `DualNumber K` have a nontrivial Jacobson radical
(witnessed by `DualNumber.eps ∈ Ring.jacobson (DualNumber K)`). -/
theorem jacobson_dualNumber_ne_bot (K : Type u) [Field K] :
    _root_.Ring.jacobson (DualNumber K) ≠ ⊥ := by
  intro hbot
  have h0 : (DualNumber.eps : DualNumber K) = 0 :=
    (Submodule.mem_bot (DualNumber K)).mp (hbot ▸ eps_mem_jacobson_dualNumber K)
  have h1 : (1 : K) = 0 := by
    simpa using congrArg TrivSqZeroExt.snd h0
  exact one_ne_zero h1

/-- Sharpness witness over `AlgebraicClosure ℚ`: for `A = DualNumber (AlgebraicClosure ℚ)`,
`Module.finrank K (A ⧸ Ring.jacobson A) = 1 < 2 = Module.finrank K A`. -/
theorem finrank_quotient_jacobson_dualNumber_lt :
    Module.finrank (AlgebraicClosure ℚ)
      (DualNumber (AlgebraicClosure ℚ) ⧸
        _root_.Ring.jacobson (DualNumber (AlgebraicClosure ℚ))) <
    Module.finrank (AlgebraicClosure ℚ) (DualNumber (AlgebraicClosure ℚ)) := by
  let K := AlgebraicClosure ℚ
  let φ : DualNumber K →ₐ[K] K := TrivSqZeroExt.fstHom K K K
  have hsurj : Function.Surjective φ := fun c ↦ ⟨TrivSqZeroExt.inl c, rfl⟩
  have hmax : (RingHom.ker φ.toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective φ.toRingHom hsurj
  have hjac_eq :
      (_root_.Ring.jacobson (DualNumber K)).restrictScalars K = LinearMap.ker φ.toLinearMap := by
    ext x
    simp only [Submodule.restrictScalars_mem, LinearMap.mem_ker, AlgHom.toLinearMap_apply]
    constructor
    · intro hx
      rw [_root_.Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf] at hx
      exact RingHom.mem_ker.mp (hx hmax)
    · intro hx
      have hx_eq : x = x.snd • (DualNumber.eps : DualNumber K) := by
        apply TrivSqZeroExt.ext
        · have hfst : x.fst = 0 := hx
          have heps_fst : (DualNumber.eps : DualNumber K).fst = 0 := rfl
          rw [hfst, TrivSqZeroExt.fst_smul, heps_fst, smul_zero]
        · have heps_snd : (DualNumber.eps : DualNumber K).snd = 1 := rfl
          rw [TrivSqZeroExt.snd_smul, heps_snd, smul_eq_mul, mul_one]
      rw [hx_eq]
      exact ((_root_.Ring.jacobson (DualNumber K)).restrictScalars K).smul_mem x.snd
        (eps_mem_jacobson_dualNumber K)
  have hquot : Module.finrank K (DualNumber K ⧸ _root_.Ring.jacobson (DualNumber K)) = 1 := by
    change Module.finrank K
      (DualNumber K ⧸ (_root_.Ring.jacobson (DualNumber K)).restrictScalars K) = 1
    have hq := (Submodule.quotEquivOfEq _ _ hjac_eq).trans
      (φ.toLinearMap.quotKerEquivOfSurjective hsurj)
    rw [hq.finrank_eq, Module.finrank_self]
  have hfull : Module.finrank K (DualNumber K) = 2 := by
    rw [Module.finrank_eq_card_basis (TauCeti.dualNumberBasis K), Fintype.card_fin]
  rw [hquot, hfull]
  exact Nat.one_lt_two

end Witnesses

end Algebra

end PaperLib
