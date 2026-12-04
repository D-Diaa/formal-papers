/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Operad.OperadConvolution
public import TauCeti.Algebra.Homology.DG.Coalgebra.Cobar.TwistingCochain
public import TauCeti.Algebra.Module.GradedModule.Trivial

import Mathlib.Algebra.Module.PUnit

/-!
# Operadic Twisting Morphisms, Functoriality, and Arity-One Equivalence

Operadic twisting morphisms `IsOperadicTwistingMorphism C P α` from a coaugmented differential
graded linear cooperad `C` to a differential graded linear operad `P` over a commutative ring `R`,
proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `CategoryTheory.Operad.IsOperadicTwistingMorphism`: degree-`+1` linear maps
  `α n : C.Coop n →ₗ[R] P.Op n` vanishing on `C.coaug 1` and solving
  `rawConvDiff C P 1 α k + rawConvProd C P 1 α α k = 0`.
* `CategoryTheory.Operad.ArityOne`, `CategoryTheory.Operad.arityOneGrading`: family and internal
  `ℤ`-grading concentrated in arity `1`.
* `CategoryTheory.Operad.DGLinearOperad.ofDGAlgebra`,
  `CategoryTheory.Operad.DGLinearOperad.homOfDGAlgHom`:
  embedding of DG `R`-algebras and DG algebra morphisms as arity-`1` DG linear operads.
* `CategoryTheory.Operad.prodInternalGrading`, `CategoryTheory.Operad.augComul`,
  `CategoryTheory.Operad.DGLinearCooperad.ofNonCounitalDGCoalgebra`,
  `CategoryTheory.Operad.DGLinearCooperad.homOfNonCounitalDGCoalgebraHom`:
  coaugmented arity-`1` DG linear cooperad associated to a non-counital DG coalgebra and its
  functoriality.
* `CategoryTheory.Operad.arityOneTwistingMap`, `CategoryTheory.Operad.arityOneTwistingEquiv`:
  restriction/extension bijection between arity-`1` operadic twisting morphisms and
  `TauCeti.IsTwistingCochain`.

## Main results

* `CategoryTheory.Operad.isOperadicTwistingMorphism_iff_mc`: Maurer–Cartan characterization in
  `OperadConv C P`.
* `CategoryTheory.Operad.IsOperadicTwistingMorphism.pushforward`,
  `CategoryTheory.Operad.IsOperadicTwistingMorphism.pullback`: covariant pushforward along operad
  morphisms and contravariant pullback along cooperad morphisms.
* `CategoryTheory.Operad.isOperadicTwistingMorphism_arityOne_iff`,
  `CategoryTheory.Operad.arityOneTwistingEquiv_pushforward`,
  `CategoryTheory.Operad.arityOneTwistingEquiv_pullback`: identification with classical twisting
  cochains and naturality in DG algebra and non-counital DG coalgebra morphisms.

## References

* J.-L. Loday and B. Vallette, *Algebraic Operads*, Grundlehren der mathematischen Wissenschaften
  346, Springer, 2012, doi:10.1007/978-3-642-30362-3.
* V. Ginzburg and M. Kapranov, *Koszul duality for operads*, Duke Math. J. 76 (1994), 203–272,
  doi:10.1215/s0012-7094-94-07608-4.
-/

public section

open scoped DirectSum TensorProduct

namespace CategoryTheory.Operad

universe uR uP uC uP' uC'

section TwistingMorphisms

variable {R : Type uR} [CommRing R]

/-- An operadic twisting morphism `α : C → P` is a degree-`+1` map vanishing on the
coaugmentation unit and solving the operadic Maurer–Cartan equation `∂(α) + α ⋆ α = 0`. -/
structure IsOperadicTwistingMorphism (C : DGLinearCooperad.{uR, uC} R)
    (P : DGLinearOperad.{uR, uP} R) (α : ∀ n, C.Coop n →ₗ[R] P.Op n) : Prop where
  /-- Each arity component `α n` is homogeneous of cohomological degree `+1`. -/
  isHomogeneous : ∀ n,
    TauCeti.LinearMap.IsHomogeneous (α n) (C.grading n).piece (P.grading n).piece 1
  /-- The arity-`1` component vanishes on the coaugmentation unit `C.coaug 1`. -/
  map_coaug : α 1 (C.coaug 1) = 0
  /-- Operadic Maurer–Cartan equation `∂(α)_k + (α ⋆ α)_k = 0` in every arity `k`. -/
  equation : ∀ k, rawConvDiff C P 1 α k + rawConvProd C P 1 α α k = 0

@[simp, grind =] theorem isOperadicTwistingMorphism_iff (C : DGLinearCooperad.{uR, uC} R)
    (P : DGLinearOperad.{uR, uP} R) (α : ∀ n, C.Coop n →ₗ[R] P.Op n) :
    IsOperadicTwistingMorphism C P α ↔
      (∀ n, TauCeti.LinearMap.IsHomogeneous (α n) (C.grading n).piece (P.grading n).piece 1) ∧
      α 1 (C.coaug 1) = 0 ∧ ∀ k, rawConvDiff C P 1 α k + rawConvProd C P 1 α α k = 0 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Characterization of operadic twisting morphisms by the Maurer–Cartan equation in
`OperadConv C P`. -/
theorem isOperadicTwistingMorphism_iff_mc (C : DGLinearCooperad.{uR, uC} R)
    (P : DGLinearOperad.{uR, uP} R) (α : OperadConvPiece C P 1) :
    IsOperadicTwistingMorphism C P α.1 ↔
      α.1 1 (C.coaug 1) = 0 ∧
        OperadConv.diff C P (OperadConv.of C P 1 α) +
          OperadConv.convProd C P (OperadConv.of C P 1 α) (OperadConv.of C P 1 α) = 0 := by
  rw [OperadConv.diff_of, OperadConv.convProd_of, ← map_add]
  have hinj : OperadConv.of C P (1 + 1)
        (⟨rawConvDiff C P 1 α.1, rawConvDiff_homogeneous C P α.2⟩ +
          ⟨rawConvProd C P 1 α.1 α.1, rawConvProd_homogeneous C P α.2 α.2⟩) = 0 ↔
      ∀ k, rawConvDiff C P 1 α.1 k + rawConvProd C P 1 α.1 α.1 k = 0 := by
    rw [OperadConv.of_eq_zero_iff, Subtype.ext_iff]
    exact ⟨fun h k ↦ congrFun h k, fun h ↦ funext h⟩
  rw [hinj]; exact ⟨fun h ↦ ⟨h.map_coaug, h.equation⟩, fun ⟨hc, he⟩ ↦ ⟨α.2, hc, he⟩⟩

/-- Pushforward of an operadic twisting morphism along a morphism of DG linear operads. -/
theorem IsOperadicTwistingMorphism.pushforward {C : DGLinearCooperad.{uR, uC} R}
    {P : DGLinearOperad.{uR, uP} R} {Q : DGLinearOperad.{uR, uP'} R}
    {α : ∀ n, C.Coop n →ₗ[R] P.Op n} (hα : IsOperadicTwistingMorphism C P α)
    (f : DGLinearOperad.Hom P Q) :
    IsOperadicTwistingMorphism C Q (fun n ↦ f.app n ∘ₗ α n) where
  isHomogeneous n := by
    have h := (f.app_homogeneous n).comp (hα.isHomogeneous n)
    rw [add_zero] at h; exact h
  map_coaug := by simp only [LinearMap.comp_apply, hα.map_coaug, map_zero]
  equation k := by
    have hd : rawConvDiff C Q 1 (fun n ↦ f.app n ∘ₗ α n) k = f.app k ∘ₗ rawConvDiff C P 1 α k := by
      ext x; have hf := LinearMap.congr_fun (f.map_diff k) (α k x)
      simp only [rawConvDiff_apply, LinearMap.comp_apply, map_sub, map_smul] at hf ⊢; rw [hf]
    have hp : rawConvProd C Q 1 (fun n ↦ f.app n ∘ₗ α n) (fun n ↦ f.app n ∘ₗ α n) k =
        f.app k ∘ₗ rawConvProd C P 1 α α k := by
      ext x; simp only [rawConvProd_apply, LinearMap.comp_apply, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · have hnat := LinearMap.congr_fun (castFamily_natural R f.app (by omega : m + (k - m) = k))
          (P.pComp m (k - m) ⟨i, by omega⟩
            (TensorProduct.map (α (m + 1) ∘ₗ (C.grading (m + 1)).koszulTwist 1) (α (k - m))
              (C.pDecomp m (k - m) ⟨i, by omega⟩ (castFamily R C.Coop (by omega) x))))
        have hpc := LinearMap.congr_fun (f.map_pComp m (k - m) ⟨i, by omega⟩)
          (TensorProduct.map (α (m + 1) ∘ₗ (C.grading (m + 1)).koszulTwist 1) (α (k - m))
            (C.pDecomp m (k - m) ⟨i, by omega⟩ (castFamily R C.Coop (by omega) x)))
        simp only [rawConvProdTerm_apply, LinearEquiv.coe_toLinearMap, LinearMap.comp_apply]
          at hnat hpc ⊢
        rw [← hnat, hpc, ← LinearMap.comp_apply (TensorProduct.map (f.app (m + 1)) (f.app (k - m))),
          ← TensorProduct.map_comp, LinearMap.comp_assoc]
      · simp
    rw [hd, hp, ← LinearMap.comp_add, hα.equation k, LinearMap.comp_zero]

/-- Pullback of an operadic twisting morphism along a morphism of DG linear cooperads. -/
theorem IsOperadicTwistingMorphism.pullback {D : DGLinearCooperad.{uR, uC'} R}
    {C : DGLinearCooperad.{uR, uC} R} {P : DGLinearOperad.{uR, uP} R}
    {α : ∀ n, C.Coop n →ₗ[R] P.Op n} (hα : IsOperadicTwistingMorphism C P α)
    (g : DGLinearCooperad.Hom D C) :
    IsOperadicTwistingMorphism D P (fun n ↦ α n ∘ₗ g.app n) where
  isHomogeneous n := by
    have h := (hα.isHomogeneous n).comp (g.app_homogeneous n)
    rw [zero_add] at h; exact h
  map_coaug := by
    have hg := LinearMap.congr_fun g.map_coaug 1
    simp only [LinearMap.comp_apply] at hg ⊢; rw [hg, hα.map_coaug]
  equation k := by
    have hd : rawConvDiff D P 1 (fun n ↦ α n ∘ₗ g.app n) k = rawConvDiff C P 1 α k ∘ₗ g.app k := by
      ext x; have hg := LinearMap.congr_fun (g.map_diff k) x
      simp only [rawConvDiff_apply, LinearMap.comp_apply] at hg ⊢; rw [hg]
    have hp : rawConvProd D P 1 (fun n ↦ α n ∘ₗ g.app n) (fun n ↦ α n ∘ₗ g.app n) k =
        rawConvProd C P 1 α α k ∘ₗ g.app k := by
      ext x; simp only [rawConvProd_apply, LinearMap.comp_apply]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · have htw : g.app (m + 1) ∘ₗ (D.grading (m + 1)).koszulTwist 1 =
            (C.grading (m + 1)).koszulTwist 1 ∘ₗ g.app (m + 1) := by
          ext u; have h0 := (g.app_homogeneous (m + 1)).koszulTwist_apply 1 u
          simp only [mul_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul] at h0
          exact h0.symm
        have hnat := LinearMap.congr_fun (castFamily_natural R g.app (by omega : k = m + (k - m))) x
        have hpd := LinearMap.congr_fun (g.map_pDecomp m (k - m) ⟨i, by omega⟩)
          (castFamily R D.Coop (by omega) x)
        simp only [rawConvProdTerm_apply, LinearEquiv.coe_toLinearMap, LinearMap.comp_apply]
          at hnat hpd ⊢
        have h1 : (α (m + 1) ∘ₗ g.app (m + 1)) ∘ₗ (D.grading (m + 1)).koszulTwist 1 =
            (α (m + 1) ∘ₗ (C.grading (m + 1)).koszulTwist 1) ∘ₗ g.app (m + 1) := by
          ext y; simp only [LinearMap.comp_apply]; congr 1; exact LinearMap.congr_fun htw y
        rw [hnat, hpd]; congr 2
        rw [← LinearMap.comp_apply (TensorProduct.map (α (m + 1) ∘ₗ _) (α (k - m)))
          (TensorProduct.map (g.app (m + 1)) (g.app (k - m))), ← TensorProduct.map_comp, h1]
      · rfl
    rw [hd, hp, ← LinearMap.add_comp, hα.equation k, LinearMap.zero_comp]

/-- Family concentrated in arity `1` with value `M`, and `PUnit` in all other arities. -/
@[expose] def ArityOne (M : Type uP) : ℕ → Type uP
  | 1 => M
  | 0 | _ + 2 => PUnit

instance instAddCommGroupArityOne (M : Type uP) [AddCommGroup M] :
    ∀ n : ℕ, AddCommGroup (ArityOne M n)
  | 1 => inferInstanceAs (AddCommGroup M)
  | 0 | _ + 2 => inferInstanceAs (AddCommGroup PUnit)

instance instModuleArityOne (M : Type uP) [AddCommGroup M] [Module R M] :
    ∀ n : ℕ, Module R (ArityOne M n)
  | 1 => inferInstanceAs (Module R M)
  | 0 | _ + 2 => inferInstanceAs (Module R PUnit)

instance instSubsingletonArityOneZero (M : Type uP) : Subsingleton (ArityOne M 0) :=
  inferInstanceAs (Subsingleton PUnit)

instance instSubsingletonArityOneAddTwo (M : Type uP) (n : ℕ) :
    Subsingleton (ArityOne M (n + 2)) :=
  inferInstanceAs (Subsingleton PUnit)

/-- Internal grading on `ArityOne M` equal to `G` in arity `1` and trivial elsewhere. -/
@[expose] noncomputable def arityOneGrading {M : Type uP} [AddCommGroup M] [Module R M]
    (G : TauCeti.InternalGrading R M ℤ) : ∀ n, TauCeti.InternalGrading R (ArityOne M n) ℤ
  | 1 => G
  | 0 => TauCeti.InternalGrading.ofDecomposition (TauCeti.trivialGrading R (ArityOne M 0))
  | k + 2 =>
      TauCeti.InternalGrading.ofDecomposition (TauCeti.trivialGrading R (ArityOne M (k + 2)))

@[simp] theorem arityOneGrading_one {M : Type uP} [AddCommGroup M] [Module R M]
    (G : TauCeti.InternalGrading R M ℤ) : arityOneGrading G 1 = G := rfl

/-- A differential graded `R`-algebra viewed as a DG linear operad concentrated in arity `1`. -/
@[expose] noncomputable def DGLinearOperad.ofDGAlgebra {A : Type uP} [Ring A] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (dA : A →ₗ[R] A)
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) : DGLinearOperad.{uR, uP} R where
  Op := ArityOne A
  grading := arityOneGrading (TauCeti.InternalGrading.ofDecomposition 𝒜)
  diff | 1 => dA | 0 | _ + 2 => 0
  diff_mem := by
    intro n p x hx
    match n with
    | 1 =>
      rw [arityOneGrading_one, TauCeti.InternalGrading.ofDecomposition_piece] at hx ⊢
      exact hA.map_mem hx
    | 0 | _ + 2 => exact zero_mem _
  diff_sq := by intro n x; match n with | 1 => exact hA.sq_zero x | 0 | _ + 2 => rfl
  unit := Algebra.linearMap R A
  unit_mem r := by
    rw [arityOneGrading_one, TauCeti.InternalGrading.ofDecomposition_piece]
    change algebraMap R A r ∈ 𝒜 0
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (SetLike.one_mem_graded 𝒜)
  diff_unit r := by
    have h1 : dA 1 = 0 := by
      have hl := hA.leibniz (SetLike.one_mem_graded 𝒜) 1
      simp only [mul_one, one_mul, Int.negOnePow_zero, one_smul] at hl
      exact add_eq_right.mp hl.symm
    change dA (algebraMap R A r) = 0
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
  pComp m n _ := match m, n with
    | 0, 1 => LinearMap.mul' R A
    | 0, 0 | 0, _ + 2 | _ + 1, _ => 0
  pComp_homogeneous m n _ := match m, n with
    | 0, 1 => TauCeti.LinearMap.isHomogeneous_def.mpr fun k w hw ↦ by
        rw [add_zero]
        change w ∈ ((TauCeti.InternalGrading.ofDecomposition 𝒜).tensorProduct
          (TauCeti.InternalGrading.ofDecomposition 𝒜)).piece k at hw
        change LinearMap.mul' R A w ∈ (TauCeti.InternalGrading.ofDecomposition 𝒜).piece k
        rw [TauCeti.InternalGrading.ofDecomposition_piece]
        refine (TauCeti.InternalGrading.tensorProduct_piece_le _ _ (n := k)
          (C := (𝒜 k).comap (LinearMap.mul' R A)) fun p a ha b hb ↦ ?_) hw
        rw [TauCeti.InternalGrading.ofDecomposition_piece] at ha hb
        let a' : A := a; let b' : A := b
        change a' * b' ∈ 𝒜 k; rw [← add_sub_cancel p k]; exact SetLike.GradedMul.mul_mem ha hb
    | 0, 0 | 0, _ + 2 | _ + 1, _ => TauCeti.LinearMap.isHomogeneous_zero _ _ _
  pComp_leibniz m n _ := match m, n with
    | 0, 1 => TensorProduct.ext ((TauCeti.InternalGrading.ofDecomposition 𝒜).linearMap_ext
        fun p a ha ↦ LinearMap.ext fun b ↦ by
          rw [TauCeti.InternalGrading.ofDecomposition_piece] at ha
          let b' : A := b
          have hl := hA.leibniz (a := a) ha b'
          change dA (a * b') = dA a * b' +
            ((TauCeti.InternalGrading.ofDecomposition 𝒜).koszulTwist 1 a) * dA b'
          rw [TauCeti.InternalGrading.koszulTwist_ofDecomposition_apply_of_mem 𝒜 ha 1,
            one_mul, smul_mul_assoc, Int.cast_smul_eq_zsmul R, ← Units.smul_def]
          exact hl)
    | 0, 0 | 0, _ + 2 | _ + 1, _ => by
        rw [LinearMap.comp_zero, LinearMap.zero_comp]
  pComp_unit_left n x := match n with
    | 1 => by
        rw [castFamily_apply_rfl]
        let x' : A := x
        change LinearMap.mul' R A (algebraMap R A 1 ⊗ₜ[R] x') = x'
        rw [map_one, LinearMap.mul'_apply, one_mul]
    | 0 | _ + 2 => Subsingleton.elim _ _
  pComp_unit_right m _ x := match m with
    | 0 => by
        let x' : A := x
        change LinearMap.mul' R A (x' ⊗ₜ[R] algebraMap R A 1) = x'
        rw [map_one, LinearMap.mul'_apply, mul_one]
    | _ + 1 => Subsingleton.elim _ _
  pComp_seq_assoc a b c _ _ := match a, b, c with
    | 0, 0, 1 => TensorProduct.ext (TensorProduct.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦
        LinearMap.ext fun z ↦ by
          let x' : A := x; let y' : A := y; let z' : A := z
          have hcast : ∀ u : ArityOne A (0 + 0 + 1),
              castFamily R (ArityOne A) (Nat.add_assoc 0 0 1) u = u := fun _ ↦ rfl
          simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
            LinearEquiv.coe_toLinearMap, hcast]
          change x' * y' * z' = x' * (y' * z')
          exact mul_assoc x' y' z'))
    | 0, 0, 0 | 0, 0, _ + 2 | 0, _ + 1, _ | _ + 1, _, _ => by
        simp only [LinearMap.rTensor_zero, LinearMap.lTensor_zero, LinearMap.zero_comp,
          LinearMap.comp_zero]
  pComp_par_assoc _ _ _ _ _ _ := by
    simp only [LinearMap.rTensor_zero, LinearMap.zero_comp, LinearMap.comp_zero]

@[simp] theorem DGLinearOperad.ofDGAlgebra_Op {A : Type uP} [Ring A] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (dA : A →ₗ[R] A)
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) :
    (DGLinearOperad.ofDGAlgebra 𝒜 dA hA).Op = ArityOne A := by rfl

@[simp] theorem DGLinearOperad.ofDGAlgebra_diff_one {A : Type uP} [Ring A] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (dA : A →ₗ[R] A)
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) :
    (DGLinearOperad.ofDGAlgebra 𝒜 dA hA).diff 1 = dA := rfl

@[simp] theorem DGLinearOperad.ofDGAlgebra_pComp_zero_one {A : Type uP} [Ring A] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (dA : A →ₗ[R] A)
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) (i : Fin 1) :
    (DGLinearOperad.ofDGAlgebra 𝒜 dA hA).pComp 0 1 i = LinearMap.mul' R A := rfl

@[simp] theorem DGLinearOperad.ofDGAlgebra_grading_one {A : Type uP} [Ring A] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (dA : A →ₗ[R] A)
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) :
    (DGLinearOperad.ofDGAlgebra 𝒜 dA hA).grading 1 =
      TauCeti.InternalGrading.ofDecomposition 𝒜 := rfl

/-- Product internal grading on `R × C` placing `R` in degree `0`. -/
noncomputable def prodInternalGrading {C : Type uC} [AddCommGroup C] [Module R C]
    (G : TauCeti.InternalGrading R C ℤ) : TauCeti.InternalGrading R (R × C) ℤ := by
  let ℳ : ℤ → Submodule R (R × C) := fun p ↦ (TauCeti.trivialGrading R R p).prod (G.piece p)
  let emb (p : ℤ) : G.piece p →+ ℳ p :=
    { toFun := fun y ↦ ⟨(0, y.1), zero_mem _, y.2⟩
      map_zero' := by ext <;> rfl
      map_add' := fun _ _ ↦ by ext <;> simp }
  let d : DirectSum.Decomposition ℳ :=
    { decompose' := fun x ↦
        DirectSum.of (fun p ↦ ℳ p) 0 ⟨(x.1, 0), by simp [ℳ, TauCeti.trivialGrading_zero]⟩ +
        DirectSum.map emb (DirectSum.decompose G.piece x.2)
      left_inv := fun x ↦ by
        simp only [map_add, DirectSum.coeAddMonoidHom_of]
        have h2 : DirectSum.coeAddMonoidHom ℳ
              (DirectSum.map emb (DirectSum.decompose G.piece x.2)) = (0, x.2) := by
          have : ∀ s : ⨁ p : ℤ, G.piece p,
              DirectSum.coeAddMonoidHom ℳ (DirectSum.map emb s) =
                (0, DirectSum.coeAddMonoidHom G.piece s) := fun s ↦ by
            induction s using DirectSum.induction_on with
            | zero => simp; rfl
            | of p y => simp [emb]
            | add u v hu hv => simp [map_add, hu, hv]
          rw [this, ← DirectSum.Decomposition.decompose'_eq, DirectSum.Decomposition.left_inv x.2]
        rw [h2]; ext <;> simp
      right_inv := fun s ↦ by
        induction s using DirectSum.induction_on with
        | zero =>
          simp only [map_zero, Prod.fst_zero, Prod.snd_zero, DirectSum.decompose_zero, add_zero]
          have h0 : (⟨((0 : R), (0 : C)), by simp [ℳ]⟩ : ℳ 0) = 0 := rfl
          rw [h0, map_zero]
        | of p y =>
          rcases y with ⟨⟨r, c⟩, hr, hc⟩
          simp only [DirectSum.coeAddMonoidHom_of]
          rw [DirectSum.decompose_of_mem (ℳ := G.piece) hc, DirectSum.map_of]
          by_cases hp : p = 0
          · subst hp; rw [← map_add]; congr 1; ext <;> simp [emb]
          · change r ∈ TauCeti.trivialGrading R R p at hr
            rw [TauCeti.trivialGrading_eq_bot R R hp, Submodule.mem_bot] at hr
            subst hr
            have h0 : (⟨(0, (0 : C)), by simp [ℳ, TauCeti.trivialGrading_zero]⟩ : ℳ 0) = 0 := rfl
            rw [h0, map_zero, zero_add]; rfl
        | add u v hu hv =>
          simp only [map_add, Prod.fst_add, Prod.snd_add, DirectSum.decompose_add]
          have hof : DirectSum.of (fun p ↦ ℳ p) 0
                ⟨((DirectSum.coeAddMonoidHom ℳ u).1 + (DirectSum.coeAddMonoidHom ℳ v).1, 0),
                  by simp [ℳ]⟩ =
              DirectSum.of (fun p ↦ ℳ p) 0 ⟨((DirectSum.coeAddMonoidHom ℳ u).1, 0), by simp [ℳ]⟩ +
              DirectSum.of (fun p ↦ ℳ p) 0
                ⟨((DirectSum.coeAddMonoidHom ℳ v).1, 0), by simp [ℳ]⟩ := by
            rw [← map_add]; congr 1; ext <;> simp
          rw [hof, add_add_add_comm]; exact congrArg₂ (· + ·) hu hv }
  exact { piece := ℳ, isInternal := d.isInternal }

private theorem prodInternalGrading_koszulTwist_inl {C : Type uC} [AddCommGroup C] [Module R C]
    (G : TauCeti.InternalGrading R C ℤ) (q : ℤ) (r : R) :
    (prodInternalGrading G).koszulTwist q (r, 0) = (r, 0) := by
  have hm : (r, (0 : C)) ∈ (prodInternalGrading G).piece 0 :=
    ⟨by simp [TauCeti.trivialGrading_zero], zero_mem _⟩
  rw [(prodInternalGrading G).koszulTwist_apply_of_mem hm, mul_zero, Int.negOnePow_zero]; simp

private theorem prodInternalGrading_koszulTwist_inr {C : Type uC} [AddCommGroup C] [Module R C]
    (G : TauCeti.InternalGrading R C ℤ) (q : ℤ) (c : C) :
    (prodInternalGrading G).koszulTwist q (0, c) = (0, G.koszulTwist q c) := by
  have : ((prodInternalGrading G).koszulTwist q).comp (LinearMap.inr R R C) =
      (LinearMap.inr R R C).comp (G.koszulTwist q) :=
    G.linearMap_ext fun p x hx ↦ by
      have hm : ((0 : R), x) ∈ (prodInternalGrading G).piece p := ⟨zero_mem _, hx⟩
      simp only [LinearMap.comp_apply, LinearMap.inr_apply,
        (prodInternalGrading G).koszulTwist_apply_of_mem hm, G.koszulTwist_apply_of_mem hx,
        Prod.smul_mk, smul_zero]
  exact LinearMap.congr_fun this c

/-- Coaugmented comultiplication on `R × C` extending a non-counital comultiplication `Δ`. -/
@[expose] def augComul {C : Type uC} [AddCommGroup C] [Module R C] (Δ : C →ₗ[R] C ⊗[R] C) :
    R × C →ₗ[R] (R × C) ⊗[R] (R × C) :=
  LinearMap.coprod
    (LinearMap.toSpanSingleton R _ (((1 : R), (0 : C)) ⊗ₜ[R] ((1 : R), (0 : C))))
    (((TensorProduct.mk R (R × C) (R × C) (1, 0)).comp (LinearMap.inr R R C)) +
      ((TensorProduct.mk R (R × C) (R × C)).flip (1, 0) ∘ₗ LinearMap.inr R R C) +
      (TensorProduct.map (LinearMap.inr R R C) (LinearMap.inr R R C) ∘ₗ Δ))

/-- Coaugmentation of a non-counital DG coalgebra as a DG linear cooperad in arity `1`. -/
@[expose] noncomputable def DGLinearCooperad.ofNonCounitalDGCoalgebra {C : Type uC}
    [AddCommGroup C] [Module R C] (G : TauCeti.InternalGrading R C ℤ) (Δ : C →ₗ[R] C ⊗[R] C)
    (dC : C →ₗ[R] C) (hC : TauCeti.IsNonCounitalDGCoalgebra G Δ dC) :
    DGLinearCooperad.{uR, max uR uC} R where
  Coop := ArityOne (R × C)
  grading := arityOneGrading (prodInternalGrading G)
  diff | 1 => LinearMap.prodMap 0 dC | 0 | _ + 2 => 0
  diff_mem := by
    intro n p x hx
    match n with
    | 1 => exact ⟨zero_mem _, hC.map_mem hx.2⟩
    | 0 | _ + 2 => exact zero_mem _
  diff_sq := by
    intro n x; match n with
    | 1 => exact Prod.ext rfl (hC.sq_zero x.2)
    | 0 | _ + 2 => rfl
  counit := LinearMap.fst R R C
  counit_homogeneous := TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
    rw [add_zero]; exact hx.1
  counit_diff _ := rfl
  coaug := LinearMap.inl R R C
  coaug_mem r := by
    rw [arityOneGrading_one]
    exact ⟨by simp [TauCeti.trivialGrading_zero], zero_mem _⟩
  counit_coaug _ := rfl
  diff_coaug _ := Prod.ext rfl (map_zero dC)
  pDecomp m n _ := match m, n with
    | 0, 1 => augComul Δ
    | 0, 0 | 0, _ + 2 | _ + 1, _ => 0
  pDecomp_homogeneous m n _ := match m, n with
    | 0, 1 => TauCeti.LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
        rw [arityOneGrading_one] at hx ⊢
        rcases x with ⟨r, c⟩; rcases hx with ⟨hr, hc⟩
        rw [add_zero]
        have h10 : ((1 : R), (0 : C)) ∈ (prodInternalGrading G).piece 0 :=
          ⟨by simp [TauCeti.trivialGrading_zero], zero_mem _⟩
        have h0c : ((0 : R), c) ∈ (prodInternalGrading G).piece p := ⟨zero_mem _, hc⟩
        have hinr : TauCeti.LinearMap.IsHomogeneous (LinearMap.inr R R C) G.piece
            (prodInternalGrading G).piece 0 :=
          TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ ⟨zero_mem _, by simpa using hx⟩
        have hrc : (r, c) = (r, 0) + (0, c) := by ext <;> simp
        have hr0 : augComul Δ (r, 0) = r • (((1 : R), (0 : C)) ⊗ₜ[R] ((1 : R), (0 : C))) := by
          have h00 : ((0 : R), (0 : C)) = 0 := rfl
          simp [augComul, h00]
        have h0c_eq : augComul Δ (0, c) =
            (((1 : R), (0 : C)) ⊗ₜ[R] ((0 : R), c)) + (((0 : R), c) ⊗ₜ[R] ((1 : R), (0 : C))) +
              TensorProduct.map (LinearMap.inr R R C) (LinearMap.inr R R C) (Δ c) := by
          simp [augComul, add_assoc]
        change augComul Δ ((r, c) : R × C) ∈
          ((prodInternalGrading G).tensorProduct (prodInternalGrading G)).piece p
        rw [hrc, map_add, hr0, h0c_eq]
        refine add_mem ?_ (add_mem (add_mem ?_ ?_) ?_)
        · by_cases hp : p = 0
          · subst hp
            exact Submodule.smul_mem _ r (TauCeti.InternalGrading.tmul_mem_tensorProduct
              (prodInternalGrading G) (prodInternalGrading G) h10 h10)
          · change r ∈ TauCeti.trivialGrading R R p at hr
            rw [TauCeti.trivialGrading_eq_bot R R hp, Submodule.mem_bot] at hr
            subst hr; simp
        · simpa only [zero_add] using TauCeti.InternalGrading.tmul_mem_tensorProduct
            (prodInternalGrading G) (prodInternalGrading G) h10 h0c
        · simpa only [add_zero] using TauCeti.InternalGrading.tmul_mem_tensorProduct
            (prodInternalGrading G) (prodInternalGrading G) h0c h10
        · simpa only [LinearMap.comp_apply, add_zero] using
            ((hinr.tensorProduct hinr).comp hC.isHomogeneous_comul).map_mem hc
    | 0, 0 | 0, _ + 2 | _ + 1, _ => TauCeti.LinearMap.isHomogeneous_zero _ _ _
  pDecomp_leibniz m n _ := match m, n with
    | 0, 1 => LinearMap.ext fun ⟨r, c⟩ ↦ by
        let d₁ : R × C →ₗ[R] R × C := LinearMap.prodMap 0 dC
        have hd₁_l : d₁ (1, 0) = 0 := by simp [d₁]
        have hd₁_r : d₁ (0, c) = (0, dC c) := by simp [d₁]
        have hD : (d₁.rTensor (R × C) +
            TensorProduct.map ((prodInternalGrading G).koszulTwist 1) d₁)
            (TensorProduct.map (LinearMap.inr R R C) (LinearMap.inr R R C) (Δ c)) =
          TensorProduct.map (LinearMap.inr R R C) (LinearMap.inr R R C) (Δ (dC c)) := by
          have h1 := LinearMap.congr_fun hC.comul_differential c
          simp only [LinearMap.comp_apply, LinearMap.add_apply] at h1 ⊢
          rw [h1, map_add]; congr 1
          · induction Δ c using TensorProduct.inductionOn with
            | tmul _ _ => simp [d₁]
            | add _ _ hx hy => simp [map_add, hx, hy]
          · induction Δ c using TensorProduct.inductionOn with
            | tmul a b =>
              simp only [d₁, TensorProduct.map_tmul, LinearMap.inr_apply, LinearMap.prodMap_apply,
                LinearMap.zero_apply, prodInternalGrading_koszulTwist_inr]
            | add _ _ hx hy => simp [map_add, hx, hy]
        change augComul Δ (0, dC c) =
          (d₁.rTensor (R × C) + TensorProduct.map ((prodInternalGrading G).koszulTwist 1) d₁)
            (augComul Δ (r, c))
        simp only [augComul, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply,
          zero_add, LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
          LinearMap.flip_apply, LinearMap.inr_apply, map_add, map_smul, LinearMap.rTensor_tmul,
          TensorProduct.map_tmul, map_zero, prodInternalGrading_koszulTwist_inl,
          prodInternalGrading_koszulTwist_inr, hd₁_l, hd₁_r, hD,
          TensorProduct.zero_tmul, TensorProduct.tmul_zero, smul_zero, add_zero]
    | 0, 0 | 0, _ + 2 | _ + 1, _ => by rw [LinearMap.zero_comp, LinearMap.comp_zero]
  pDecomp_counit_left n := match n with
    | 1 => LinearMap.ext fun ⟨r, c⟩ ↦ by
        have h0 : (LinearMap.fst R R C).rTensor (R × C)
            (TensorProduct.map (LinearMap.inr R R C) (LinearMap.inr R R C) (Δ c)) = 0 := by
          induction Δ c using TensorProduct.inductionOn with
          | tmul _ _ => simp
          | add _ _ hx hy => simp [map_add, hx, hy]
        change (TensorProduct.lid R (R × C)) ((LinearMap.fst R R C).rTensor (R × C)
          (augComul Δ (r, c))) = (r, c)
        simp only [augComul, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply,
          LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.flip_apply,
          LinearMap.inr_apply, map_add, map_smul, LinearMap.rTensor_tmul, LinearMap.fst_apply,
          TensorProduct.lid_tmul, h0, add_zero, zero_smul, one_smul]
        ext <;> simp
    | 0 | _ + 2 => by ext x; exact Subsingleton.elim _ _
  pDecomp_counit_right m _ := match m with
    | 0 => LinearMap.ext fun ⟨r, c⟩ ↦ by
        have h0 : (LinearMap.fst R R C).lTensor (R × C)
            (TensorProduct.map (LinearMap.inr R R C) (LinearMap.inr R R C) (Δ c)) = 0 := by
          induction Δ c using TensorProduct.inductionOn with
          | tmul _ _ => simp
          | add _ _ hx hy => simp [map_add, hx, hy]
        change (TensorProduct.rid R (R × C)) ((LinearMap.fst R R C).lTensor (R × C)
          (augComul Δ (r, c))) = (r, c)
        simp only [augComul, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply,
          LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.flip_apply,
          LinearMap.inr_apply, map_add, map_smul, LinearMap.lTensor_tmul, LinearMap.fst_apply,
          TensorProduct.rid_tmul, h0, add_zero, zero_smul, one_smul]
        ext <;> simp
    | _ + 1 => by ext x; exact Subsingleton.elim _ _
  pDecomp_coaug_one := by
    change augComul Δ (1, 0) = ((1 : R), (0 : C)) ⊗ₜ[R] ((1 : R), (0 : C))
    have h00 : ((0 : R), (0 : C)) = 0 := rfl
    simp [augComul, h00]
  pDecomp_coaug_zero _ := rfl
  pDecomp_seq_coassoc a b c _ _ := match a, b, c with
    | 0, 0, 1 => LinearMap.ext fun ⟨r, x⟩ ↦ by
        have hco :
            (augComul Δ).rTensor (R × C) (TensorProduct.map (LinearMap.inr R R C)
                (LinearMap.inr R R C) (Δ x)) -
              (TensorProduct.assoc R (R × C) (R × C) (R × C)).symm
                ((augComul Δ).lTensor (R × C) (TensorProduct.map (LinearMap.inr R R C)
                  (LinearMap.inr R R C) (Δ x))) =
            (TensorProduct.assoc R (R × C) (R × C) (R × C)).symm
                ((1, 0) ⊗ₜ[R] TensorProduct.map (LinearMap.inr R R C) (LinearMap.inr R R C)
                  (Δ x)) -
              (TensorProduct.map (LinearMap.inr R R C) (LinearMap.inr R R C) (Δ x)) ⊗ₜ[R]
                (1, 0) := by
          have hA :
              TensorProduct.map (TensorProduct.map (LinearMap.inr R R C) (LinearMap.inr R R C))
                (LinearMap.inr R R C) (Δ.rTensor C (Δ x)) =
              (TensorProduct.assoc R (R × C) (R × C) (R × C)).symm
                (TensorProduct.map (LinearMap.inr R R C)
                  (TensorProduct.map (LinearMap.inr R R C) (LinearMap.inr R R C))
                  (Δ.lTensor C (Δ x))) := by
            have hc := LinearMap.congr_fun hC.coassoc x
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hc
            rw [← hc]
            induction Δ.rTensor C (Δ x) using TensorProduct.inductionOn with
            | tmul ab c =>
              induction ab using TensorProduct.inductionOn with
              | tmul a b => simp
              | add _ _ h1 h2 => simp [TensorProduct.add_tmul, map_add, h1, h2]
            | add _ _ h1 h2 => simp [map_add, h1, h2]
          have hL : (augComul Δ).rTensor (R × C)
                (TensorProduct.map (LinearMap.inr R R C) (LinearMap.inr R R C) (Δ x)) =
              (TensorProduct.map (TensorProduct.mk R (R × C) (R × C) (1, 0) ∘ₗ LinearMap.inr R R C)
                  (LinearMap.inr R R C) (Δ x) +
                TensorProduct.map ((TensorProduct.mk R (R × C) (R × C)).flip (1, 0) ∘ₗ
                  LinearMap.inr R R C) (LinearMap.inr R R C) (Δ x)) +
              TensorProduct.map (TensorProduct.map (LinearMap.inr R R C) (LinearMap.inr R R C))
                (LinearMap.inr R R C) (Δ.rTensor C (Δ x)) := by
            induction Δ x using TensorProduct.inductionOn with
            | tmul a b =>
              simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, augComul,
                LinearMap.coprod_apply, LinearMap.inr_apply, map_zero, zero_add,
                LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
                LinearMap.flip_apply, TensorProduct.add_tmul]
            | add _ _ h1 h2 => simp only [map_add, h1, h2]; abel
          have hR : (TensorProduct.assoc R (R × C) (R × C) (R × C)).symm
                ((augComul Δ).lTensor (R × C)
                  (TensorProduct.map (LinearMap.inr R R C) (LinearMap.inr R R C) (Δ x))) =
              (TensorProduct.map ((TensorProduct.mk R (R × C) (R × C)).flip (1, 0) ∘ₗ
                  LinearMap.inr R R C) (LinearMap.inr R R C) (Δ x) +
                TensorProduct.map (LinearMap.inr R R C) (LinearMap.inr R R C) (Δ x) ⊗ₜ[R]
                  ((1 : R), (0 : C))) +
              (TensorProduct.assoc R (R × C) (R × C) (R × C)).symm
                (TensorProduct.map (LinearMap.inr R R C)
                  (TensorProduct.map (LinearMap.inr R R C) (LinearMap.inr R R C))
                  (Δ.lTensor C (Δ x))) := by
            induction Δ x using TensorProduct.inductionOn with
            | tmul a b =>
              simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, augComul,
                LinearMap.coprod_apply, LinearMap.inr_apply, map_zero, zero_add,
                LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
                LinearMap.flip_apply, TensorProduct.tmul_add, map_add,
                TensorProduct.assoc_symm_tmul]
            | add _ _ h1 h2 =>
              simp only [map_add, TensorProduct.add_tmul, h1, h2]; abel
          have h10 :
              TensorProduct.map (TensorProduct.mk R (R × C) (R × C) (1, 0) ∘ₗ LinearMap.inr R R C)
                (LinearMap.inr R R C) (Δ x) =
              (TensorProduct.assoc R (R × C) (R × C) (R × C)).symm
                (((1 : R), (0 : C)) ⊗ₜ[R]
                  TensorProduct.map (LinearMap.inr R R C) (LinearMap.inr R R C) (Δ x)) := by
            induction Δ x using TensorProduct.inductionOn with
            | tmul a b => simp
            | add _ _ h1 h2 => simp [map_add, TensorProduct.tmul_add, h1, h2]
          rw [hL, hR, hA, h10]; abel
        have hE : (augComul Δ).rTensor (R × C)
              (TensorProduct.map (LinearMap.inr R R C) (LinearMap.inr R R C) (Δ x)) =
            ((TensorProduct.assoc R (R × C) (R × C) (R × C)).symm
                ((1, 0) ⊗ₜ[R] TensorProduct.map (LinearMap.inr R R C) (LinearMap.inr R R C)
                  (Δ x)) -
              (TensorProduct.map (LinearMap.inr R R C) (LinearMap.inr R R C) (Δ x)) ⊗ₜ[R]
                (1, 0)) +
            (TensorProduct.assoc R (R × C) (R × C) (R × C)).symm
              ((augComul Δ).lTensor (R × C)
                (TensorProduct.map (LinearMap.inr R R C) (LinearMap.inr R R C) (Δ x))) :=
          sub_eq_iff_eq_add.mp hco
        change (augComul Δ).rTensor (R × C) (augComul Δ (r, x)) =
          (TensorProduct.assoc R (R × C) (R × C) (R × C)).symm
            ((augComul Δ).lTensor (R × C) (augComul Δ (r, x)))
        have hstep : augComul Δ (r, x) =
            r • (((1 : R), (0 : C)) ⊗ₜ[R] ((1 : R), (0 : C))) +
              (((1 : R), (0 : C)) ⊗ₜ[R] (0, x)) +
              ((0, x) ⊗ₜ[R] ((1 : R), (0 : C))) +
              TensorProduct.map (LinearMap.inr R R C) (LinearMap.inr R R C) (Δ x) := by
          simp only [augComul, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply,
            LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
            LinearMap.flip_apply, LinearMap.inr_apply, add_assoc]
        have h10 : augComul Δ ((1 : R), (0 : C)) = ((1 : R), (0 : C)) ⊗ₜ[R] ((1 : R), (0 : C)) := by
          have h00 : ((0 : R), (0 : C)) = 0 := rfl
          simp [augComul, h00]
        have h0x : augComul Δ ((0 : R), x) =
            ((1 : R), (0 : C)) ⊗ₜ[R] (0, x) + (0, x) ⊗ₜ[R] ((1 : R), (0 : C)) +
              TensorProduct.map (LinearMap.inr R R C) (LinearMap.inr R R C) (Δ x) := by
          simp only [augComul, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, zero_smul,
            zero_add, LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
            LinearMap.flip_apply, LinearMap.inr_apply, add_assoc]
        rw [hstep]
        simp only [map_add, map_smul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, h10, h0x,
          TensorProduct.assoc_symm_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add]
        rw [hE]; abel
    | 0, 0, 0 | 0, 0, _ + 2 | 0, _ + 1, _ | _ + 1, _, _ => by
        simp only [LinearMap.rTensor_zero, LinearMap.lTensor_zero, LinearMap.zero_comp,
          LinearMap.comp_zero]
  pDecomp_par_coassoc _ _ _ _ _ _ := by
    simp only [LinearMap.rTensor_zero, LinearMap.zero_comp, LinearMap.comp_zero]

@[simp] theorem DGLinearCooperad.ofNonCounitalDGCoalgebra_Coop {C : Type uC} [AddCommGroup C]
    [Module R C] (G : TauCeti.InternalGrading R C ℤ) (Δ : C →ₗ[R] C ⊗[R] C) (dC : C →ₗ[R] C)
    (hC : TauCeti.IsNonCounitalDGCoalgebra G Δ dC) :
    (DGLinearCooperad.ofNonCounitalDGCoalgebra G Δ dC hC).Coop = ArityOne (R × C) := by rfl

@[simp] theorem DGLinearCooperad.ofNonCounitalDGCoalgebra_coaug {C : Type uC} [AddCommGroup C]
    [Module R C] (G : TauCeti.InternalGrading R C ℤ) (Δ : C →ₗ[R] C ⊗[R] C) (dC : C →ₗ[R] C)
    (hC : TauCeti.IsNonCounitalDGCoalgebra G Δ dC) :
    (DGLinearCooperad.ofNonCounitalDGCoalgebra G Δ dC hC).coaug = LinearMap.inl R R C := rfl

@[simp] theorem DGLinearCooperad.ofNonCounitalDGCoalgebra_diff_one {C : Type uC} [AddCommGroup C]
    [Module R C] (G : TauCeti.InternalGrading R C ℤ) (Δ : C →ₗ[R] C ⊗[R] C) (dC : C →ₗ[R] C)
    (hC : TauCeti.IsNonCounitalDGCoalgebra G Δ dC) :
    (DGLinearCooperad.ofNonCounitalDGCoalgebra G Δ dC hC).diff 1 = LinearMap.prodMap 0 dC := rfl

@[simp] theorem DGLinearCooperad.ofNonCounitalDGCoalgebra_pDecomp_zero_one {C : Type uC}
    [AddCommGroup C] [Module R C] (G : TauCeti.InternalGrading R C ℤ) (Δ : C →ₗ[R] C ⊗[R] C)
    (dC : C →ₗ[R] C) (hC : TauCeti.IsNonCounitalDGCoalgebra G Δ dC) (i : Fin 1) :
    (DGLinearCooperad.ofNonCounitalDGCoalgebra G Δ dC hC).pDecomp 0 1 i =
      augComul Δ := rfl

@[simp] theorem prodInternalGrading_piece {C : Type uC} [AddCommGroup C] [Module R C]
    (G : TauCeti.InternalGrading R C ℤ) (p : ℤ) :
    (prodInternalGrading G).piece p = (TauCeti.trivialGrading R R p).prod (G.piece p) := by rfl

@[simp] theorem DGLinearCooperad.ofNonCounitalDGCoalgebra_grading_one {C : Type uC}
    [AddCommGroup C] [Module R C] (G : TauCeti.InternalGrading R C ℤ) (Δ : C →ₗ[R] C ⊗[R] C)
    (dC : C →ₗ[R] C) (hC : TauCeti.IsNonCounitalDGCoalgebra G Δ dC) :
    (DGLinearCooperad.ofNonCounitalDGCoalgebra G Δ dC hC).grading 1 =
      prodInternalGrading G := rfl

/-- Lift a coalgebra-to-algebra map `τ : C → A` to an arity-`1` operadic map `R × C → A`. -/
@[expose] def arityOneTwistingMap {C : Type uC} {A : Type uP} [AddCommGroup C] [Module R C] [Ring A]
    [Algebra R A] (τ : C →ₗ[R] A) :
    ∀ n, (ArityOne (R × C) n) →ₗ[R] (ArityOne A n)
  | 1 => τ ∘ₗ LinearMap.snd R R C
  | 0 | _ + 2 => 0

@[simp] theorem arityOneTwistingMap_one {C : Type uC} {A : Type uP} [AddCommGroup C] [Module R C]
    [Ring A] [Algebra R A] (τ : C →ₗ[R] A) :
    arityOneTwistingMap τ 1 = τ ∘ₗ LinearMap.snd R R C := rfl

/-- Off arity `1`, `arityOneTwistingMap τ` vanishes identically. -/
theorem arityOneTwistingMap_of_ne_one {C : Type uC} {A : Type uP} [AddCommGroup C] [Module R C]
    [Ring A] [Algebra R A] (τ : C →ₗ[R] A) {n : ℕ} (hn : n ≠ 1) :
    arityOneTwistingMap τ n = 0 := by
  rcases n with _ | _ | n <;> first | rfl | exact (hn rfl).elim

@[simp] theorem arityOneTwistingMap_zero {C : Type uC} {A : Type uP} [AddCommGroup C] [Module R C]
    [Ring A] [Algebra R A] (τ : C →ₗ[R] A) :
    arityOneTwistingMap τ 0 = 0 := rfl

@[simp] theorem arityOneTwistingMap_add_two {C : Type uC} {A : Type uP} [AddCommGroup C]
    [Module R C] [Ring A] [Algebra R A] (τ : C →ₗ[R] A) (n : ℕ) :
    arityOneTwistingMap τ (n + 2) = 0 := rfl

/-- A morphism of DG `R`-algebras induces a morphism between the associated arity-`1` DG linear
operads. -/
@[expose] noncomputable def DGLinearOperad.homOfDGAlgHom {A : Type uP} {B : Type uP'}
    [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    {hA : TauCeti.IsDGAlgebra 𝒜 dA} {hB : TauCeti.IsDGAlgebra ℬ dB}
    (f : TauCeti.DGAlgHom hA hB) :
    DGLinearOperad.Hom (DGLinearOperad.ofDGAlgebra 𝒜 dA hA)
      (DGLinearOperad.ofDGAlgebra ℬ dB hB) where
  app | 1 => f.toLinearMap | 0 | _ + 2 => 0
  app_homogeneous n := match n with
    | 1 => TauCeti.LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
        rw [DGLinearOperad.ofDGAlgebra_grading_one,
          TauCeti.InternalGrading.ofDecomposition_piece] at hx ⊢
        rw [add_zero]
        exact f.map_mem hx
    | 0 | _ + 2 => TauCeti.LinearMap.isHomogeneous_zero _ _ _
  map_diff n := match n with
    | 1 => LinearMap.ext fun a ↦ (f.map_d a).symm
    | 0 | _ + 2 => rfl
  map_unit := LinearMap.ext fun r ↦ by
    change f (algebraMap R A r) = algebraMap R B r
    exact f.commutes r
  map_pComp m n i := by
    rcases m with _ | m
    · rcases n with _ | _ | n
      · change 0 ∘ₗ 0 = 0 ∘ₗ TensorProduct.map (f.toLinearMap : A →ₗ[R] B) (0 : PUnit →ₗ[R] PUnit)
        rw [LinearMap.zero_comp, LinearMap.zero_comp]
      · refine TensorProduct.ext (LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_)
        let a' : A := a; let b' : A := b
        change f (a' * b') = f a' * f b'
        exact map_mul f a' b'
      · change 0 ∘ₗ 0 = 0 ∘ₗ TensorProduct.map (f.toLinearMap : A →ₗ[R] B) (0 : PUnit →ₗ[R] PUnit)
        rw [LinearMap.zero_comp, LinearMap.zero_comp]
    · have hl : (DGLinearOperad.ofDGAlgebra 𝒜 dA hA).pComp (m + 1) n i = 0 := rfl
      have hr : (DGLinearOperad.ofDGAlgebra ℬ dB hB).pComp (m + 1) n i = 0 := rfl
      rw [hl, hr, LinearMap.comp_zero, LinearMap.zero_comp]

@[simp] theorem DGLinearOperad.homOfDGAlgHom_app_one {A : Type uP} {B : Type uP'}
    [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    {hA : TauCeti.IsDGAlgebra 𝒜 dA} {hB : TauCeti.IsDGAlgebra ℬ dB}
    (f : TauCeti.DGAlgHom hA hB) :
    (DGLinearOperad.homOfDGAlgHom f).app 1 = f.toLinearMap := rfl

/-- Off arity `1`, `DGLinearOperad.homOfDGAlgHom f` vanishes identically. -/
theorem DGLinearOperad.homOfDGAlgHom_app_of_ne_one {A : Type uP} {B : Type uP'}
    [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    {hA : TauCeti.IsDGAlgebra 𝒜 dA} {hB : TauCeti.IsDGAlgebra ℬ dB}
    (f : TauCeti.DGAlgHom hA hB) {n : ℕ} (hn : n ≠ 1) :
    (DGLinearOperad.homOfDGAlgHom f).app n = 0 := by
  rcases n with _ | _ | n
  · rfl
  · exact (hn rfl).elim
  · rfl

/-- A degree-`0` morphism of non-counital DG coalgebras `g : D → C` (commuting with differentials
and comultiplications) induces a morphism between the associated arity-`1` coaugmented DG linear
cooperads. -/
@[expose] noncomputable def DGLinearCooperad.homOfNonCounitalDGCoalgebraHom
    {D : Type uC'} {C : Type uC} [AddCommGroup D] [Module R D] [AddCommGroup C] [Module R C]
    {GD : TauCeti.InternalGrading R D ℤ} {GC : TauCeti.InternalGrading R C ℤ}
    {ΔD : D →ₗ[R] D ⊗[R] D} {ΔC : C →ₗ[R] C ⊗[R] C}
    {dD : D →ₗ[R] D} {dC : C →ₗ[R] C}
    (hD : TauCeti.IsNonCounitalDGCoalgebra GD ΔD dD)
    (hC : TauCeti.IsNonCounitalDGCoalgebra GC ΔC dC)
    (g : D →ₗ[R] C)
    (hg_hom : TauCeti.LinearMap.IsHomogeneous g GD.piece GC.piece 0)
    (hg_diff : g ∘ₗ dD = dC ∘ₗ g)
    (hg_comul : TensorProduct.map g g ∘ₗ ΔD = ΔC ∘ₗ g) :
    DGLinearCooperad.Hom (DGLinearCooperad.ofNonCounitalDGCoalgebra GD ΔD dD hD)
      (DGLinearCooperad.ofNonCounitalDGCoalgebra GC ΔC dC hC) where
  app | 1 => LinearMap.prodMap LinearMap.id g | 0 | _ + 2 => 0
  app_homogeneous n := match n with
    | 1 => TauCeti.LinearMap.isHomogeneous_def.mpr fun p ⟨r, d⟩ hx ↦ by
        rw [DGLinearCooperad.ofNonCounitalDGCoalgebra_grading_one, prodInternalGrading_piece]
          at hx ⊢
        rw [add_zero]
        refine ⟨hx.1, ?_⟩
        have hgd := hg_hom.map_mem hx.2
        rw [add_zero] at hgd
        exact hgd
    | 0 | _ + 2 => TauCeti.LinearMap.isHomogeneous_zero _ _ _
  map_diff n := match n with
    | 1 => LinearMap.ext fun ⟨r, d⟩ ↦ Prod.ext rfl (LinearMap.congr_fun hg_diff d)
    | 0 | _ + 2 => rfl
  map_counit := rfl
  map_coaug := LinearMap.ext fun r ↦ Prod.ext rfl (by
    change g 0 = 0
    exact map_zero g)
  map_pDecomp m n i := by
    rcases m with _ | m
    · rcases n with _ | _ | n
      · change 0 ∘ₗ _ = TensorProduct.map (LinearMap.prodMap LinearMap.id g)
            (0 : PUnit →ₗ[R] PUnit) ∘ₗ 0
        rw [LinearMap.zero_comp, LinearMap.comp_zero]
      · refine LinearMap.ext fun ⟨r, d⟩ ↦ ?_
        have h1 : TensorProduct.map (LinearMap.prodMap LinearMap.id g)
              (LinearMap.prodMap LinearMap.id g)
              (TensorProduct.map (LinearMap.inr R R D) (LinearMap.inr R R D) (ΔD d)) =
            TensorProduct.map (LinearMap.inr R R C) (LinearMap.inr R R C) (ΔC (g d)) := by
          have hc := LinearMap.congr_fun hg_comul d
          simp only [LinearMap.comp_apply] at hc
          rw [← hc]
          induction ΔD d using TensorProduct.inductionOn with
          | tmul a b => simp
          | add _ _ hx hy => simp [map_add, hx, hy]
        have heq_l : (DGLinearCooperad.ofNonCounitalDGCoalgebra GC ΔC dC hC).pDecomp 0 1 0 =
            augComul ΔC := rfl
        have heq_r : (DGLinearCooperad.ofNonCounitalDGCoalgebra GD ΔD dD hD).pDecomp 0 1 0 =
            augComul ΔD := rfl
        change ((DGLinearCooperad.ofNonCounitalDGCoalgebra GC ΔC dC hC).pDecomp 0 1 0)
            ((LinearMap.prodMap LinearMap.id g) (r, d)) =
          TensorProduct.map (LinearMap.prodMap LinearMap.id g) (LinearMap.prodMap LinearMap.id g)
            ((DGLinearCooperad.ofNonCounitalDGCoalgebra GD ΔD dD hD).pDecomp 0 1 0 (r, d))
        rw [heq_l, heq_r]
        change augComul ΔC (r, g d) =
          TensorProduct.map (LinearMap.prodMap LinearMap.id g) (LinearMap.prodMap LinearMap.id g)
            (augComul ΔD (r, d))
        simp only [augComul, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply,
          LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.flip_apply,
          LinearMap.inr_apply, map_add, map_smul, TensorProduct.map_tmul, LinearMap.prodMap_apply,
          LinearMap.id_apply, map_zero]
        rw [h1]
      · change 0 ∘ₗ _ = TensorProduct.map (LinearMap.prodMap LinearMap.id g)
            (0 : PUnit →ₗ[R] PUnit) ∘ₗ 0
        rw [LinearMap.zero_comp, LinearMap.comp_zero]
    · have hl : (DGLinearCooperad.ofNonCounitalDGCoalgebra GC ΔC dC hC).pDecomp (m + 1) n i = 0 :=
        rfl
      have hr : (DGLinearCooperad.ofNonCounitalDGCoalgebra GD ΔD dD hD).pDecomp (m + 1) n i = 0 :=
        rfl
      rw [hl, hr, LinearMap.zero_comp, LinearMap.comp_zero]

@[simp] theorem DGLinearCooperad.homOfNonCounitalDGCoalgebraHom_app_one
    {D : Type uC'} {C : Type uC} [AddCommGroup D] [Module R D] [AddCommGroup C] [Module R C]
    {GD : TauCeti.InternalGrading R D ℤ} {GC : TauCeti.InternalGrading R C ℤ}
    {ΔD : D →ₗ[R] D ⊗[R] D} {ΔC : C →ₗ[R] C ⊗[R] C}
    {dD : D →ₗ[R] D} {dC : C →ₗ[R] C}
    (hD : TauCeti.IsNonCounitalDGCoalgebra GD ΔD dD)
    (hC : TauCeti.IsNonCounitalDGCoalgebra GC ΔC dC)
    (g : D →ₗ[R] C)
    (hg_hom : TauCeti.LinearMap.IsHomogeneous g GD.piece GC.piece 0)
    (hg_diff : g ∘ₗ dD = dC ∘ₗ g)
    (hg_comul : TensorProduct.map g g ∘ₗ ΔD = ΔC ∘ₗ g) :
    (DGLinearCooperad.homOfNonCounitalDGCoalgebraHom hD hC g hg_hom hg_diff hg_comul).app 1 =
      LinearMap.prodMap LinearMap.id g := rfl

private def coopOneEquiv {C : Type uC} [AddCommGroup C] [Module R C]
    (G : TauCeti.InternalGrading R C ℤ) (Δ : C →ₗ[R] C ⊗[R] C) (dC : C →ₗ[R] C)
    (hC : TauCeti.IsNonCounitalDGCoalgebra G Δ dC) :
    (R × C) ≃ₗ[R] (DGLinearCooperad.ofNonCounitalDGCoalgebra G Δ dC hC).Coop 1 where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def opOneEquiv {A : Type uP} [Ring A] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (dA : A →ₗ[R] A)
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) :
    A ≃ₗ[R] (DGLinearOperad.ofDGAlgebra 𝒜 dA hA).Op 1 where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma rawConvProd_one_eq (C : DGLinearCooperad R) (P : DGLinearOperad R)
    (α β : ∀ n, C.Coop n →ₗ[R] P.Op n) (x : C.Coop 1) :
    rawConvProd C P 1 α β 1 x =
      rawConvProdTerm C P 1 α β 0 1 rfl 0 x +
        (rawConvProdTerm C P 1 α β 1 0 rfl 0 x + rawConvProdTerm C P 1 α β 1 0 rfl 1 x) := by
  rw [rawConvProd_apply]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  rw [zero_add (M := P.Op 1)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  rw [zero_add (M := P.Op 1)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  rw [zero_add (M := P.Op 1)]
  split_ifs <;> first
    | omega
    | (change rawConvProdTerm C P 1 α β 0 1 rfl 0 x + (0 : C.Coop 1 →ₗ[R] P.Op 1) x +
        (rawConvProdTerm C P 1 α β 1 0 rfl 0 x + rawConvProdTerm C P 1 α β 1 0 rfl 1 x) = _
       rw [LinearMap.zero_apply, add_zero (M := P.Op 1)])

private lemma rawConvProd_arityOne {C : Type uC} {A : Type uP}
    [AddCommGroup C] [Module R C] [Ring A] [Algebra R A]
    (G : TauCeti.InternalGrading R C ℤ) (Δ : C →ₗ[R] C ⊗[R] C) (dC : C →ₗ[R] C)
    (hC : TauCeti.IsNonCounitalDGCoalgebra G Δ dC)
    (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (dA : A →ₗ[R] A) (hA : TauCeti.IsDGAlgebra 𝒜 dA)
    (τ : C →ₗ[R] A) (c : C) :
    rawConvProd (DGLinearCooperad.ofNonCounitalDGCoalgebra G Δ dC hC)
      (DGLinearOperad.ofDGAlgebra 𝒜 dA hA) 1
      (arityOneTwistingMap τ) (arityOneTwistingMap τ) 1 (coopOneEquiv G Δ dC hC (0, c)) =
    opOneEquiv 𝒜 dA hA
      (LinearMap.mul' R A (TensorProduct.map (τ ∘ₗ G.koszulTwist 1) τ (Δ c))) := by
  let C₁ := DGLinearCooperad.ofNonCounitalDGCoalgebra G Δ dC hC
  let P₁ := DGLinearOperad.ofDGAlgebra 𝒜 dA hA
  let α₀ : ∀ n, C₁.Coop n →ₗ[R] P₁.Op n := arityOneTwistingMap τ
  let x0c := coopOneEquiv G Δ dC hC (0, c)
  change rawConvProd C₁ P₁ 1 α₀ α₀ 1 x0c = _
  rw [rawConvProd_one_eq]
  have h00 : rawConvProdTerm C₁ P₁ 1 α₀ α₀ 0 1 rfl 0 x0c =
      opOneEquiv 𝒜 dA hA
        (LinearMap.mul' R A (TensorProduct.map (τ ∘ₗ G.koszulTwist 1) τ (Δ c))) := by
    have hmap : TensorProduct.map
          ((τ ∘ₗ LinearMap.snd R R C) ∘ₗ (prodInternalGrading G).koszulTwist 1)
          (τ ∘ₗ LinearMap.snd R R C)
          (TensorProduct.map (LinearMap.inr R R C) (LinearMap.inr R R C) (Δ c)) =
        TensorProduct.map (τ ∘ₗ G.koszulTwist 1) τ (Δ c) := by
      induction Δ c using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.inr_apply,
          prodInternalGrading_koszulTwist_inr, LinearMap.snd_apply]
      | add _ _ hx hy => simp [map_add, hx, hy]
    rw [rawConvProdTerm_apply]
    change LinearMap.mul' R A (TensorProduct.map
      ((τ ∘ₗ LinearMap.snd R R C) ∘ₗ (prodInternalGrading G).koszulTwist 1)
      (τ ∘ₗ LinearMap.snd R R C) (augComul Δ (0, c))) = _
    simp only [augComul, LinearMap.coprod_apply, zero_add, LinearMap.add_apply,
      LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.flip_apply, LinearMap.inr_apply,
      map_add, TensorProduct.map_tmul, prodInternalGrading_koszulTwist_inl, LinearMap.snd_apply,
      map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, hmap, add_zero]
    rfl
  have h10 : rawConvProdTerm C₁ P₁ 1 α₀ α₀ 1 0 rfl 0 x0c = 0 := by
    rw [rawConvProdTerm_zero_right (m := 1) (n := 0) (hβ := rfl), LinearMap.zero_apply]
  have h11 : rawConvProdTerm C₁ P₁ 1 α₀ α₀ 1 0 rfl 1 x0c = 0 := by
    rw [rawConvProdTerm_zero_right (m := 1) (n := 0) (hβ := rfl), LinearMap.zero_apply]
  rw [h00, h10, h11]
  exact (congrArg (_ + ·) (add_zero (0 : P₁.Op 1))).trans (add_zero _)

/-- Equivalence between arity-`1` operadic twisting morphisms and `TauCeti.IsTwistingCochain`. -/
theorem isOperadicTwistingMorphism_arityOne_iff {C : Type uC} {A : Type uP}
    [AddCommGroup C] [Module R C] [Ring A] [Algebra R A]
    (G : TauCeti.InternalGrading R C ℤ) (Δ : C →ₗ[R] C ⊗[R] C) (dC : C →ₗ[R] C)
    (hC : TauCeti.IsNonCounitalDGCoalgebra G Δ dC)
    (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (dA : A →ₗ[R] A) (hA : TauCeti.IsDGAlgebra 𝒜 dA)
    (τ : C →ₗ[R] A) :
    IsOperadicTwistingMorphism (DGLinearCooperad.ofNonCounitalDGCoalgebra G Δ dC hC)
        (DGLinearOperad.ofDGAlgebra 𝒜 dA hA) (arityOneTwistingMap τ) ↔
      TauCeti.IsTwistingCochain G Δ dC 𝒜 dA τ := by
  let C₁ := DGLinearCooperad.ofNonCounitalDGCoalgebra G Δ dC hC
  let P₁ := DGLinearOperad.ofDGAlgebra 𝒜 dA hA
  let α₀ : ∀ n, C₁.Coop n →ₗ[R] P₁.Op n := arityOneTwistingMap τ
  change IsOperadicTwistingMorphism C₁ P₁ α₀ ↔ _
  constructor
  · intro h
    refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun p c hc ↦ ?_, fun c ↦ ?_⟩
    · have hm := (h.isHomogeneous 1).map_mem (x := coopOneEquiv G Δ dC hC (0, c)) ⟨zero_mem _, hc⟩
      change τ c ∈ (TauCeti.InternalGrading.ofDecomposition 𝒜).piece (p + 1) at hm
      rwa [TauCeti.InternalGrading.ofDecomposition_piece] at hm
    · have he := LinearMap.congr_fun (h.equation 1) (coopOneEquiv G Δ dC hC (0, c))
      have hp := rawConvProd_arityOne G Δ dC hC 𝒜 dA hA τ c
      change (rawConvDiff C₁ P₁ 1 α₀ 1 + rawConvProd C₁ P₁ 1 α₀ α₀ 1)
        (coopOneEquiv G Δ dC hC (0, c)) = 0 at he
      change rawConvProd C₁ P₁ 1 α₀ α₀ 1 (coopOneEquiv G Δ dC hC (0, c)) = _ at hp
      rw [LinearMap.add_apply, hp, rawConvDiff_apply] at he
      simp only [Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_smul, one_smul, sub_neg_eq_add] at he
      change dA (τ c) + τ (dC c) +
        LinearMap.mul' R A (TensorProduct.map (τ ∘ₗ G.koszulTwist 1) τ (Δ c)) = 0 at he
      exact he
  · intro h
    refine ⟨fun n ↦ ?_, ?_, fun k ↦ ?_⟩
    · match n with
      | 1 =>
        refine TauCeti.LinearMap.isHomogeneous_def.mpr fun p ⟨r, c⟩ hx ↦ ?_
        change τ c ∈ (TauCeti.InternalGrading.ofDecomposition 𝒜).piece (p + 1)
        rw [TauCeti.InternalGrading.ofDecomposition_piece]
        exact h.isHomogeneous.map_mem hx.2
      | 0 | _ + 2 => exact TauCeti.LinearMap.isHomogeneous_zero _ _ _
    · change τ 0 = 0; exact map_zero τ
    · match k with
      | 1 =>
        refine LinearMap.ext fun x ↦ ?_
        simp only [LinearMap.zero_apply]
        obtain ⟨⟨r, c⟩, rfl⟩ := (coopOneEquiv G Δ dC hC).surjective x
        have hrc : coopOneEquiv G Δ dC hC (r, c) =
            coopOneEquiv G Δ dC hC (r, 0) + coopOneEquiv G Δ dC hC (0, c) := by
          rw [← map_add]; congr 1; ext <;> simp
        have h0 : (rawConvDiff C₁ P₁ 1 α₀ 1 + rawConvProd C₁ P₁ 1 α₀ α₀ 1)
            (coopOneEquiv G Δ dC hC (r, 0)) = 0 := by
          simp only [LinearMap.add_apply, rawConvDiff_apply]
          rw [rawConvProd_one_eq]
          have h10 : rawConvProdTerm C₁ P₁ 1 α₀ α₀ 1 0 rfl 0 (coopOneEquiv G Δ dC hC (r, 0)) =
              0 := by
            rw [rawConvProdTerm_zero_right (m := 1) (n := 0) (hβ := rfl), LinearMap.zero_apply]
          have h11 : rawConvProdTerm C₁ P₁ 1 α₀ α₀ 1 0 rfl 1 (coopOneEquiv G Δ dC hC (r, 0)) =
              0 := by
            rw [rawConvProdTerm_zero_right (m := 1) (n := 0) (hβ := rfl), LinearMap.zero_apply]
          have h00 : rawConvProdTerm C₁ P₁ 1 α₀ α₀ 0 1 rfl 0 (coopOneEquiv G Δ dC hC (r, 0)) =
              0 := by
            rw [rawConvProdTerm_apply]
            change LinearMap.mul' R A (TensorProduct.map
              ((τ ∘ₗ LinearMap.snd R R C) ∘ₗ (prodInternalGrading G).koszulTwist 1)
              (τ ∘ₗ LinearMap.snd R R C) (augComul Δ (r, 0))) = 0
            have h00' : ((0 : R), (0 : C)) = 0 := rfl
            simp [augComul, prodInternalGrading_koszulTwist_inl, h00']
          rw [h00, h10, h11]
          have hz3 : (0 : P₁.Op 1) + (0 + 0) = 0 := by
            rw [add_zero (M := P₁.Op 1), add_zero (M := P₁.Op 1)]
          refine ((congrArg (_ + ·) hz3).trans (add_zero _)).trans ?_
          have hd0 : P₁.diff 1 (α₀ 1 (coopOneEquiv G Δ dC hC (r, 0))) = 0 := by
            change dA (τ 0) = 0; simp
          have hc0 : α₀ 1 (C₁.diff 1 (coopOneEquiv G Δ dC hC (r, 0))) = 0 := by
            change τ (dC 0) = 0; simp
          rw [hd0, hc0, smul_zero, sub_zero]
        rw [hrc, map_add, h0, zero_add]
        have hp := rawConvProd_arityOne G Δ dC hC 𝒜 dA hA τ c
        change rawConvProd C₁ P₁ 1 α₀ α₀ 1 (coopOneEquiv G Δ dC hC (0, c)) = _ at hp
        simp only [LinearMap.add_apply, rawConvDiff_apply, hp, Int.negOnePow_one, Units.val_neg,
          Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul, sub_neg_eq_add]
        change dA (τ c) + τ (dC c) +
          LinearMap.mul' R A (TensorProduct.map (τ ∘ₗ G.koszulTwist 1) τ (Δ c)) = 0
        exact h.equation c
      | 0 | _ + 2 => ext x; rfl

/-- Bijection between arity-`1` operadic twisting morphisms and `TauCeti.IsTwistingCochain`. -/
@[expose] noncomputable def arityOneTwistingEquiv {C : Type uC} {A : Type uP}
    [AddCommGroup C] [Module R C] [Ring A] [Algebra R A]
    (G : TauCeti.InternalGrading R C ℤ) (Δ : C →ₗ[R] C ⊗[R] C) (dC : C →ₗ[R] C)
    (hC : TauCeti.IsNonCounitalDGCoalgebra G Δ dC)
    (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (dA : A →ₗ[R] A) (hA : TauCeti.IsDGAlgebra 𝒜 dA) :
    { α // IsOperadicTwistingMorphism (DGLinearCooperad.ofNonCounitalDGCoalgebra G Δ dC hC)
        (DGLinearOperad.ofDGAlgebra 𝒜 dA hA) α } ≃
      { τ // TauCeti.IsTwistingCochain G Δ dC 𝒜 dA τ } where
  toFun α :=
    let τ0 : C →ₗ[R] A := (α.1 1 : (R × C) →ₗ[R] A) ∘ₗ LinearMap.inr R R C
    ⟨τ0,
    (isOperadicTwistingMorphism_arityOne_iff G Δ dC hC 𝒜 dA hA τ0).mp (by
      have heq : (arityOneTwistingMap τ0 :
          ∀ n, (DGLinearCooperad.ofNonCounitalDGCoalgebra G Δ dC hC).Coop n →ₗ[R]
            (DGLinearOperad.ofDGAlgebra 𝒜 dA hA).Op n) = α.1 := by
        funext n; match n with
        | 1 =>
          ext ⟨r, c⟩
          have h1 : (r, c) = r • ((1 : R), (0 : C)) + ((0 : R), c) := by ext <;> simp
          let g1 : (R × C) →ₗ[R] A := α.1 1
          have hco : g1 (1, 0) = 0 := α.2.map_coaug
          have hR : g1 (r, c) = g1 (0, c) := by
            rw [h1, map_add, map_smul, hco, smul_zero, zero_add]
          exact hR.symm
        | 0 | _ + 2 => ext x; rfl
      rw [heq]; exact α.2)⟩
  invFun τ := ⟨arityOneTwistingMap τ.1,
    (isOperadicTwistingMorphism_arityOne_iff G Δ dC hC 𝒜 dA hA τ.1).mpr τ.2⟩
  left_inv α := Subtype.ext (by
    funext n; match n with
    | 1 =>
      ext ⟨r, c⟩
      have h1 : (r, c) = r • ((1 : R), (0 : C)) + ((0 : R), c) := by ext <;> simp
      let g1 : (R × C) →ₗ[R] A := α.1 1
      have hco : g1 (1, 0) = 0 := α.2.map_coaug
      have hR : g1 (r, c) = g1 (0, c) := by
        rw [h1, map_add, map_smul, hco, smul_zero, zero_add]
      exact hR.symm
    | 0 | _ + 2 => ext x; rfl)
  right_inv τ := Subtype.ext (by ext c; rfl)

@[simp] theorem arityOneTwistingEquiv_apply_coe {C : Type uC} {A : Type uP}
    [AddCommGroup C] [Module R C] [Ring A] [Algebra R A]
    (G : TauCeti.InternalGrading R C ℤ) (Δ : C →ₗ[R] C ⊗[R] C) (dC : C →ₗ[R] C)
    (hC : TauCeti.IsNonCounitalDGCoalgebra G Δ dC)
    (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (dA : A →ₗ[R] A) (hA : TauCeti.IsDGAlgebra 𝒜 dA)
    (α : { α // IsOperadicTwistingMorphism (DGLinearCooperad.ofNonCounitalDGCoalgebra G Δ dC hC)
        (DGLinearOperad.ofDGAlgebra 𝒜 dA hA) α }) :
    (arityOneTwistingEquiv G Δ dC hC 𝒜 dA hA α).1 =
      (α.1 1 : (R × C) →ₗ[R] A) ∘ₗ LinearMap.inr R R C := rfl

/-- Pointwise evaluation of `arityOneTwistingEquiv` on `c : C`. -/
theorem arityOneTwistingEquiv_apply_apply {C : Type uC} {A : Type uP}
    [AddCommGroup C] [Module R C] [Ring A] [Algebra R A]
    (G : TauCeti.InternalGrading R C ℤ) (Δ : C →ₗ[R] C ⊗[R] C) (dC : C →ₗ[R] C)
    (hC : TauCeti.IsNonCounitalDGCoalgebra G Δ dC)
    (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (dA : A →ₗ[R] A) (hA : TauCeti.IsDGAlgebra 𝒜 dA)
    (α : { α // IsOperadicTwistingMorphism (DGLinearCooperad.ofNonCounitalDGCoalgebra G Δ dC hC)
        (DGLinearOperad.ofDGAlgebra 𝒜 dA hA) α }) (c : C) :
    (arityOneTwistingEquiv G Δ dC hC 𝒜 dA hA α).1 c = α.1 1 ((0 : R), c) := rfl

@[simp] theorem arityOneTwistingEquiv_symm_apply_coe {C : Type uC} {A : Type uP}
    [AddCommGroup C] [Module R C] [Ring A] [Algebra R A]
    (G : TauCeti.InternalGrading R C ℤ) (Δ : C →ₗ[R] C ⊗[R] C) (dC : C →ₗ[R] C)
    (hC : TauCeti.IsNonCounitalDGCoalgebra G Δ dC)
    (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (dA : A →ₗ[R] A) (hA : TauCeti.IsDGAlgebra 𝒜 dA)
    (τ : { τ // TauCeti.IsTwistingCochain G Δ dC 𝒜 dA τ }) :
    ((arityOneTwistingEquiv G Δ dC hC 𝒜 dA hA).symm τ).1 = arityOneTwistingMap τ.1 := rfl

/-- Naturality of `arityOneTwistingEquiv` with respect to DG algebra morphisms (covariant
pushforward). -/
theorem arityOneTwistingEquiv_pushforward {C : Type uC} {A : Type uP} {B : Type uP'}
    [AddCommGroup C] [Module R C] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    (G : TauCeti.InternalGrading R C ℤ) (Δ : C →ₗ[R] C ⊗[R] C) (dC : C →ₗ[R] C)
    (hC : TauCeti.IsNonCounitalDGCoalgebra G Δ dC)
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) (hB : TauCeti.IsDGAlgebra ℬ dB)
    (f : TauCeti.DGAlgHom hA hB)
    (α : { α // IsOperadicTwistingMorphism (DGLinearCooperad.ofNonCounitalDGCoalgebra G Δ dC hC)
        (DGLinearOperad.ofDGAlgebra 𝒜 dA hA) α }) :
    (arityOneTwistingEquiv G Δ dC hC ℬ dB hB
      ⟨_, α.2.pushforward (DGLinearOperad.homOfDGAlgHom f)⟩).1 =
      f.toLinearMap ∘ₗ (arityOneTwistingEquiv G Δ dC hC 𝒜 dA hA α).1 := rfl

/-- Naturality of `(arityOneTwistingEquiv ...).symm` with respect to DG algebra morphisms. -/
theorem arityOneTwistingEquiv_symm_map {C : Type uC} {A : Type uP} {B : Type uP'}
    [AddCommGroup C] [Module R C] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    (G : TauCeti.InternalGrading R C ℤ) (Δ : C →ₗ[R] C ⊗[R] C) (dC : C →ₗ[R] C)
    (hC : TauCeti.IsNonCounitalDGCoalgebra G Δ dC)
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) (hB : TauCeti.IsDGAlgebra ℬ dB)
    (f : TauCeti.DGAlgHom hA hB)
    (τ : { τ // TauCeti.IsTwistingCochain G Δ dC 𝒜 dA τ }) (n : ℕ) :
    ((arityOneTwistingEquiv G Δ dC hC ℬ dB hB).symm
        ⟨f.toLinearMap ∘ₗ τ.1, τ.2.map f f.map_d⟩).1 n =
      (DGLinearOperad.homOfDGAlgHom f).app n ∘ₗ
        ((arityOneTwistingEquiv G Δ dC hC 𝒜 dA hA).symm τ).1 n := by
  rcases n with _ | _ | n
  · change (0 : PUnit →ₗ[R] PUnit) = 0 ∘ₗ 0; rw [LinearMap.zero_comp]
  · ext ⟨r, c⟩; rfl
  · change (0 : PUnit →ₗ[R] PUnit) = 0 ∘ₗ 0; rw [LinearMap.zero_comp]

/-- Naturality of `arityOneTwistingEquiv` with respect to non-counital DG coalgebra morphisms
(contravariant pullback). -/
theorem arityOneTwistingEquiv_pullback {D : Type uC'} {C : Type uC} {A : Type uP}
    [AddCommGroup D] [Module R D] [AddCommGroup C] [Module R C] [Ring A] [Algebra R A]
    {GD : TauCeti.InternalGrading R D ℤ} {GC : TauCeti.InternalGrading R C ℤ}
    {ΔD : D →ₗ[R] D ⊗[R] D} {ΔC : C →ₗ[R] C ⊗[R] C}
    {dD : D →ₗ[R] D} {dC : C →ₗ[R] C}
    (hD : TauCeti.IsNonCounitalDGCoalgebra GD ΔD dD)
    (hC : TauCeti.IsNonCounitalDGCoalgebra GC ΔC dC)
    (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (dA : A →ₗ[R] A) (hA : TauCeti.IsDGAlgebra 𝒜 dA)
    (g : D →ₗ[R] C)
    (hg_hom : TauCeti.LinearMap.IsHomogeneous g GD.piece GC.piece 0)
    (hg_diff : g ∘ₗ dD = dC ∘ₗ g)
    (hg_comul : TensorProduct.map g g ∘ₗ ΔD = ΔC ∘ₗ g)
    (α : { α // IsOperadicTwistingMorphism (DGLinearCooperad.ofNonCounitalDGCoalgebra GC ΔC dC hC)
        (DGLinearOperad.ofDGAlgebra 𝒜 dA hA) α }) :
    (arityOneTwistingEquiv GD ΔD dD hD 𝒜 dA hA
      ⟨_, α.2.pullback
        (DGLinearCooperad.homOfNonCounitalDGCoalgebraHom hD hC g hg_hom hg_diff hg_comul)⟩).1 =
      (arityOneTwistingEquiv GC ΔC dC hC 𝒜 dA hA α).1 ∘ₗ g := rfl

end TwistingMorphisms

end CategoryTheory.Operad
