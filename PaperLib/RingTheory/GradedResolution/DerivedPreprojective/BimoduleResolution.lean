/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RingTheory.GradedResolution.DerivedPreprojective.EnvelopeCells
public import TauCeti.Algebra.Homology.DG.Module.Right.QuasiIso
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.BimoduleResolution.Grading
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.SemifreeResolution.Basic

import Mathlib.Tactic.Abel
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Homology.DG.Algebra.Cohomology
import TauCeti.Algebra.Homology.DG.Algebra.Defs
import TauCeti.Algebra.Homology.DG.Bimodule.Category
import TauCeti.Algebra.Homology.DG.Bimodule.Defs
import TauCeti.Algebra.Homology.DG.Bimodule.Hom.Basic
import TauCeti.Algebra.Homology.DG.Module.Right.Hom.Basic
import TauCeti.Algebra.Homology.Ginzburg.Basic
import TauCeti.Algebra.Homology.Ginzburg.LoopGrading
import TauCeti.Algebra.Module.GradedModule.DirectSum
import TauCeti.Algebra.Module.GradedModule.Internal
import TauCeti.Algebra.Module.GradedModule.KoszulTwist.Algebra
import TauCeti.Algebra.Module.GradedModule.Opposite
import TauCeti.Algebra.Module.GradedModule.Prod
import TauCeti.Algebra.Module.GradedModule.Quotient
import TauCeti.Algebra.Module.GradedModule.Shift
import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.Algebra.TensorProduct.Module
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Basic
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.BimoduleResolution.Basic
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Grading
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.SemifreeResolution.Actions

/-!
# Canonical 3-Term Bimodule Resolution of the Derived Preprojective DG Algebra

Constructs the canonical 3-term semifree DG bimodule resolution `P(Q) → Π₂(Q)` of the derived
preprojective DG algebra `Π₂(Q)` over a commutative ring `k` for a finite quiver `Q`, establishes
explicit differential formulas on vertex, doubled-arrow, and loop generators, and proves that the
augmentation is a quasi-isomorphism under standard Lean axioms.

## Main definitions

* `PaperLib.DerivedPreprojective.ConeCarrier`, `derivedPreprojectiveBimoduleRes`, `resVertexGen`,
  `resDoubledArrowGen`, `resLoopGen`, `derivedPreprojectiveBimoduleResAugmentation`: the 3-term
  bimodule resolution `P(Q) → Π₂(Q)` and its generators.

## Main results

* `PaperLib.DerivedPreprojective.resVertexGen_differential`, `resDoubledArrowGen_differential`,
  `resLoopGen_differential`: explicit differential formulas on resolution generators.
* `PaperLib.DerivedPreprojective.derivedPreprojectiveBimoduleRes_quasiIso`: the augmentation is a
  quasi-isomorphism of DG right modules.

## References

* V. Ginzburg, *Calabi--Yau algebras*, Section 4.2.
* B. Keller, *Deformed Calabi--Yau completions*, J. Reine Angew. Math. 654 (2011), 125--180.
-/

public section

noncomputable section

namespace PaperLib.DerivedPreprojective

open CategoryTheory MulOpposite
open scoped DirectSum TensorProduct

universe u v w uR uA uB uM uN uι

/-! ### Section 4: Canonical 3-Term Bimodule Resolution `P(Q)` of `Π₂(Q)` -/

section DerivedResolution

open TauCeti TauCeti.PathAlgebra

/-- Canonical `Fintype` structure on `GinzburgQuiver Q` inherited from `Q`. -/
scoped instance instFintypeGinzburgQuiver (Q : Type u) [Fintype Q] :
    Fintype (GinzburgQuiver Q) :=
  Fintype.ofEquiv Q (Equiv.refl Q)

/-- The Koszul sign automorphism `a ↦ (-1)^|a| a` on `Π₂(Q)`. -/
def ktOne (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q] [Fintype Q] :
    derivedPreprojectiveAlgebra k Q ≃ₐ[k] derivedPreprojectiveAlgebra k Q :=
  InternalGrading.koszulTwistAlgEquiv (derivedPreprojectiveGrading k Q) 1

/-- Left-tensor Koszul twist `x ⊗ y ↦ ktOne(x) ⊗ y` on `Π₂(Q) ⊗ Π₂(Q)ᵐᵒᵖ`. -/
def tauL (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q] [Fintype Q] :
    (derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ) →ₐ[k]
      (derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ) :=
  _root_.Algebra.TensorProduct.map (ktOne k Q).toAlgHom (AlgHom.id k _)

@[simp] theorem tauL_tmul (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q] [Fintype Q]
    (x y : derivedPreprojectiveAlgebra k Q) :
    tauL k Q (x ⊗ₜ[k] op y) = ktOne k Q x ⊗ₜ[k] op y := (rfl)

@[simp] theorem tauL_tauL (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q] [Fintype Q]
    (u : derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ) :
    tauL k Q (tauL k Q u) = u := by
  induction u using TensorProduct.inductionOn with
  | tmul x y =>
    rcases MulOpposite.op_surjective y with ⟨y, rfl⟩
    rw [tauL_tmul, tauL_tmul, ktOne]
    nth_rw 2 [← InternalGrading.koszulTwistAlgEquiv_symm
      (𝒜 := derivedPreprojectiveGrading k Q) 1]
    rw [AlgEquiv.apply_symm_apply]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

theorem ktOne_ofArrow_double (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q]
    [Fintype Q] {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) :
    ktOne k Q (ofArrow (Q := GinzburgQuiver Q) (GinzburgHom.double a)) =
      ofArrow (Q := GinzburgQuiver Q) (GinzburgHom.double a) := by
  have h : (ofArrow (Q := GinzburgQuiver Q) (GinzburgHom.double a) :
      derivedPreprojectiveAlgebra k Q) ∈ derivedPreprojectiveGrading k Q 0 := by
    rw [← ginzburgTwoDegree_double (Q := Q) a]; exact ofArrow_mem_gradeBy _ _
  rw [ktOne, InternalGrading.koszulTwistAlgEquiv_apply_of_mem
    (𝒜 := derivedPreprojectiveGrading k Q) 1 h, mul_zero, Int.negOnePow_zero, one_smul]

/-- Underlying carrier of the mapping cone resolution `P(Q)` of `Π₂(Q)`. -/
@[ext]
structure ConeCarrier (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q] [Fintype Q] where
  /-- Component in the arrow bimodule `⨁_b Π₂(Q) e_t(b) ⊗ e_s(b) Π₂(Q)`. -/
  arr : arrowTensorBimodule k (GinzburgQuiver Q)
  /-- Component in the vertex bimodule `Π₂(Q) ⊗_{kQ₀} Π₂(Q)`. -/
  vert : vertexTensorBimodule k (GinzburgQuiver Q)

section DecCongr

variable {k : Type w} [CommRing k] {Q : Type u} [Quiver.{v} Q]

private lemma arrowTensorGrading_dec_congr [Fintype Q]
    (wt : ∀ {i j : GinzburgQuiver Q}, (i ⟶ j) → ℤ)
    (d₁ d₂ : DecidableEq (GinzburgQuiver Q))
    (a₁ a₂ : ∀ u v : GinzburgQuiver Q, DecidableEq (u ⟶ v)) :
    (let _ := d₁; let _ := a₁; arrowTensorGrading k (GinzburgQuiver Q) wt) =
      (let _ := d₂; let _ := a₂; arrowTensorGrading k (GinzburgQuiver Q) wt) := by
  cases Subsingleton.elim d₁ d₂; cases Subsingleton.elim a₁ a₂; rfl

private lemma arrowTensorDerivation_dec_congr [Finite Q]
    (d₁ d₂ : DecidableEq (GinzburgQuiver Q))
    (a₁ a₂ : ∀ u v : GinzburgQuiver Q, DecidableEq (u ⟶ v)) :
    (let _ := d₁; let _ := a₁; arrowTensorDerivation k (GinzburgQuiver Q)) =
      (let _ := d₂; let _ := a₂; arrowTensorDerivation k (GinzburgQuiver Q)) := by
  cases Subsingleton.elim d₁ d₂; cases Subsingleton.elim a₁ a₂; rfl

private lemma arrowTensorDifferential_dec_congr [Fintype Q]
    (d₁ d₂ : DecidableEq (GinzburgQuiver Q))
    (a₁ a₂ : ∀ u v : GinzburgQuiver Q, DecidableEq (u ⟶ v)) :
    (let _ := d₁; let _ := a₁; arrowTensorDifferential k (GinzburgQuiver Q)) =
      (let _ := d₂; let _ := a₂; arrowTensorDifferential k (GinzburgQuiver Q)) := by
  cases Subsingleton.elim d₁ d₂; cases Subsingleton.elim a₁ a₂; rfl

private lemma arrowTensorBimoduleDifferential_dec_congr [Finite Q]
    (wt : ∀ {i j : GinzburgQuiver Q}, (i ⟶ j) → ℤ)
    (d : derivedPreprojectiveAlgebra k Q →ₗ[k] derivedPreprojectiveAlgebra k Q)
    (d₁ d₂ : DecidableEq (GinzburgQuiver Q))
    (a₁ a₂ : ∀ u v : GinzburgQuiver Q, DecidableEq (u ⟶ v)) :
    (let _ := d₁; let _ := a₁; arrowTensorBimoduleDifferential wt d) =
      (let _ := d₂; let _ := a₂; arrowTensorBimoduleDifferential wt d) := by
  cases Subsingleton.elim d₁ d₂; cases Subsingleton.elim a₁ a₂; rfl

end DecCongr

section ConeInstances

variable (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q] [Fintype Q]

/-- Enveloping left-action scalar on the arrow summand (twisted by `ktOne`). -/
abbrev coneL (a : derivedPreprojectiveAlgebra k Q) :
    derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ :=
  ktOne k Q a ⊗ₜ[k] (1 : (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ)

/-- Enveloping left-action scalar on the vertex summand. -/
abbrev coneV (a : derivedPreprojectiveAlgebra k Q) :
    derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ :=
  a ⊗ₜ[k] (1 : (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ)

/-- Enveloping right-action scalar on both summands of `ConeCarrier`. -/
abbrev coneR (b : (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ) :
    derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ :=
  (1 : derivedPreprojectiveAlgebra k Q) ⊗ₜ[k] b

theorem coneL_eq (a : derivedPreprojectiveAlgebra k Q) :
    coneL k Q a = ktOne k Q a ⊗ₜ[k] (1 : (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ) := rfl

theorem coneV_eq (a : derivedPreprojectiveAlgebra k Q) :
    coneV k Q a = a ⊗ₜ[k] (1 : (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ) := rfl

theorem coneR_eq (b : (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ) :
    coneR k Q b = (1 : derivedPreprojectiveAlgebra k Q) ⊗ₜ[k] b := rfl

instance : Zero (ConeCarrier k Q) := ⟨⟨0, 0⟩⟩

instance : Add (ConeCarrier k Q) := ⟨fun x y => ⟨x.arr + y.arr, x.vert + y.vert⟩⟩

instance : Neg (ConeCarrier k Q) := ⟨fun x => ⟨-x.arr, -x.vert⟩⟩

instance : Sub (ConeCarrier k Q) := ⟨fun x y => ⟨x.arr - y.arr, x.vert - y.vert⟩⟩

instance : SMul ℕ (ConeCarrier k Q) := ⟨fun n x => ⟨n • x.arr, n • x.vert⟩⟩

instance : SMul ℤ (ConeCarrier k Q) := ⟨fun n x => ⟨n • x.arr, n • x.vert⟩⟩

instance : SMul k (ConeCarrier k Q) := ⟨fun r x => ⟨r • x.arr, r • x.vert⟩⟩

@[simp] theorem ConeCarrier.add_arr (x y : ConeCarrier k Q) : (x + y).arr = x.arr + y.arr := (rfl)

@[simp] theorem ConeCarrier.add_vert (x y : ConeCarrier k Q) : (x + y).vert = x.vert + y.vert :=
  (rfl)

@[simp] theorem ConeCarrier.smul_arr (r : k) (x : ConeCarrier k Q) :
    (r • x).arr = r • x.arr := (rfl)

@[simp] theorem ConeCarrier.smul_vert (r : k) (x : ConeCarrier k Q) :
    (r • x).vert = r • x.vert := (rfl)

instance : AddCommGroup (ConeCarrier k Q) :=
  Function.Injective.addCommGroup (fun x => (x.arr, x.vert))
    (fun _ _ h => ConeCarrier.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module k (ConeCarrier k Q) :=
  Function.Injective.module k ⟨⟨fun x => (x.arr, x.vert), rfl⟩, fun _ _ => rfl⟩
    (fun _ _ h => ConeCarrier.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) (fun _ _ => rfl)

instance : Module (derivedPreprojectiveAlgebra k Q) (ConeCarrier k Q) where
  smul a x := ⟨coneL k Q a • x.arr, coneV k Q a • x.vert⟩
  one_smul x := ConeCarrier.ext
    (by change coneL k Q 1 • x.arr = x.arr
        dsimp [coneL]; rw [map_one, ← _root_.Algebra.TensorProduct.one_def, one_smul])
    (by change coneV k Q 1 • x.vert = x.vert
        dsimp [coneV]; rw [← _root_.Algebra.TensorProduct.one_def, one_smul])
  mul_smul a b x := ConeCarrier.ext
    (by change coneL k Q (a * b) • x.arr = coneL k Q a • (coneL k Q b • x.arr)
        dsimp [coneL]; rw [map_mul, ← mul_smul, _root_.Algebra.TensorProduct.tmul_mul_tmul,
          mul_one])
    (by change coneV k Q (a * b) • x.vert = coneV k Q a • (coneV k Q b • x.vert)
        dsimp [coneV]; rw [← mul_smul, _root_.Algebra.TensorProduct.tmul_mul_tmul, mul_one])
  smul_zero _ := ConeCarrier.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := ConeCarrier.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul a b x := ConeCarrier.ext
    (by change coneL k Q (a + b) • x.arr = coneL k Q a • x.arr + coneL k Q b • x.arr
        dsimp [coneL]; rw [map_add, _root_.TensorProduct.add_tmul, add_smul])
    (by change coneV k Q (a + b) • x.vert = coneV k Q a • x.vert + coneV k Q b • x.vert
        dsimp [coneV]; rw [_root_.TensorProduct.add_tmul, add_smul])
  zero_smul _ := ConeCarrier.ext
    (by change coneL k Q 0 • _ = 0
        dsimp [coneL]; rw [map_zero, _root_.TensorProduct.zero_tmul, zero_smul])
    (by change coneV k Q 0 • _ = 0
        dsimp [coneV]; rw [_root_.TensorProduct.zero_tmul, zero_smul])

instance : Module (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ (ConeCarrier k Q) where
  smul b x := ⟨coneR k Q b • x.arr, coneR k Q b • x.vert⟩
  one_smul x := ConeCarrier.ext
    (by change coneR k Q 1 • x.arr = x.arr
        dsimp [coneR]; rw [← _root_.Algebra.TensorProduct.one_def, one_smul])
    (by change coneR k Q 1 • x.vert = x.vert
        dsimp [coneR]; rw [← _root_.Algebra.TensorProduct.one_def, one_smul])
  mul_smul a b x := ConeCarrier.ext
    (by change coneR k Q (a * b) • x.arr = coneR k Q a • (coneR k Q b • x.arr)
        dsimp [coneR]; rw [← mul_smul, _root_.Algebra.TensorProduct.tmul_mul_tmul, mul_one])
    (by change coneR k Q (a * b) • x.vert = coneR k Q a • (coneR k Q b • x.vert)
        dsimp [coneR]; rw [← mul_smul, _root_.Algebra.TensorProduct.tmul_mul_tmul, mul_one])
  smul_zero _ := ConeCarrier.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := ConeCarrier.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul a b x := ConeCarrier.ext
    (by change coneR k Q (a + b) • x.arr = coneR k Q a • x.arr + coneR k Q b • x.arr
        dsimp [coneR]; rw [_root_.TensorProduct.tmul_add, add_smul])
    (by change coneR k Q (a + b) • x.vert = coneR k Q a • x.vert + coneR k Q b • x.vert
        dsimp [coneR]; rw [_root_.TensorProduct.tmul_add, add_smul])
  zero_smul _ := ConeCarrier.ext
    (by change coneR k Q 0 • _ = 0
        dsimp [coneR]; rw [_root_.TensorProduct.tmul_zero, zero_smul])
    (by change coneR k Q 0 • _ = 0
        dsimp [coneR]; rw [_root_.TensorProduct.tmul_zero, zero_smul])

instance : IsScalarTower k (derivedPreprojectiveAlgebra k Q) (ConeCarrier k Q) :=
  ⟨fun r a x => ConeCarrier.ext
    (by change coneL k Q (r • a) • x.arr = r • (coneL k Q a • x.arr)
        dsimp [coneL]; rw [map_smul, ← _root_.TensorProduct.smul_tmul', smul_assoc])
    (by change coneV k Q (r • a) • x.vert = r • (coneV k Q a • x.vert)
        dsimp [coneV]; rw [← _root_.TensorProduct.smul_tmul', smul_assoc])⟩

instance : IsScalarTower k (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ (ConeCarrier k Q) :=
  ⟨fun r b x => ConeCarrier.ext
    (by change coneR k Q (r • b) • x.arr = r • (coneR k Q b • x.arr)
        dsimp [coneR]; rw [← smul_assoc, _root_.TensorProduct.tmul_smul])
    (by change coneR k Q (r • b) • x.vert = r • (coneR k Q b • x.vert)
        dsimp [coneR]; rw [← smul_assoc, _root_.TensorProduct.tmul_smul])⟩

instance : SMulCommClass (derivedPreprojectiveAlgebra k Q)
    (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ (ConeCarrier k Q) :=
  ⟨fun a b x => ConeCarrier.ext
    (by change coneL k Q a • (coneR k Q b • x.arr) = coneR k Q b • (coneL k Q a • x.arr)
        rw [← mul_smul, ← mul_smul]; simp [coneL, coneR,
          _root_.Algebra.TensorProduct.tmul_mul_tmul])
    (by change coneV k Q a • (coneR k Q b • x.vert) = coneR k Q b • (coneV k Q a • x.vert)
        rw [← mul_smul, ← mul_smul]; simp [coneV, coneR,
          _root_.Algebra.TensorProduct.tmul_mul_tmul])⟩

private noncomputable def coneArrG :
    InternalGrading k (arrowTensorBimodule k (GinzburgQuiver Q)) ℤ := by
  classical
  exact arrowTensorGrading k (GinzburgQuiver Q) (ginzburgTwoDegree (Q := Q))

private noncomputable def coneVertG :
    InternalGrading k (vertexTensorBimodule k (GinzburgQuiver Q)) ℤ :=
  vertexTensorGrading k (GinzburgQuiver Q) (ginzburgTwoDegree (Q := Q))

/-- The degree-`p` homogeneous submodule of `ConeCarrier k Q`. -/
def conePiece (p : ℤ) : Submodule k (ConeCarrier k Q) where
  carrier := { x | x.arr ∈ (coneArrG k Q).piece (p + 1) ∧ x.vert ∈ (coneVertG k Q).piece p }
  zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  add_mem' hx hy := ⟨Submodule.add_mem _ hx.1 hy.1, Submodule.add_mem _ hx.2 hy.2⟩
  smul_mem' r _ hx := ⟨Submodule.smul_mem _ r hx.1, Submodule.smul_mem _ r hx.2⟩

theorem mem_conePiece_iff [DecidableEq (GinzburgQuiver Q)]
    [∀ i j : GinzburgQuiver Q, DecidableEq (i ⟶ j)] (p : ℤ) (x : ConeCarrier k Q) :
    x ∈ conePiece k Q p ↔
      x.arr ∈ (arrowTensorGrading k (GinzburgQuiver Q)
        (ginzburgTwoDegree (Q := Q))).piece (p + 1) ∧
      x.vert ∈ (vertexTensorGrading k (GinzburgQuiver Q)
        (ginzburgTwoDegree (Q := Q))).piece p := by
  change x.arr ∈ (coneArrG k Q).piece (p + 1) ∧ x.vert ∈ (coneVertG k Q).piece p ↔ _
  unfold coneArrG coneVertG
  rw [arrowTensorGrading_dec_congr (k := k) (Q := Q) (ginzburgTwoDegree (Q := Q)) _ _ _ _]

theorem conePiece_isInternal : DirectSum.IsInternal (conePiece k Q) := by
  let G := ((coneArrG k Q).shift 1).prod (coneVertG k Q)
  let e : (arrowTensorBimodule k (GinzburgQuiver Q) ×
      vertexTensorBimodule k (GinzburgQuiver Q)) ≃ₗ[k] ConeCarrier k Q :=
    { toFun := fun x => ⟨x.1, x.2⟩, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl, invFun := fun x => (x.arr, x.vert),
      left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl }
  have hpi : ∀ p, (G.piece p).map e.toLinearMap = conePiece k Q p := fun p => by
    ext x; simp only [Submodule.mem_map, LinearEquiv.coe_coe, G,
      InternalGrading.prod_piece, InternalGrading.shift_piece]
    exact ⟨fun ⟨⟨_, _⟩, ⟨hw, hz⟩, h⟩ => h ▸ ⟨hw, hz⟩,
      fun hx => ⟨(x.arr, x.vert), ⟨hx.1, hx.2⟩, rfl⟩⟩
  simpa only [hpi] using G.isInternal.map_linearEquiv e

instance : DirectSum.Decomposition (conePiece k Q) :=
  (conePiece_isInternal k Q).chooseDecomposition

private lemma cone_env_smul_mem {p q : ℤ} {u : derivedPreprojectiveAlgebra k Q ⊗[k]
    (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ}
    (hu : u ∈ ((InternalGrading.mk (derivedPreprojectiveGrading k Q)
      (isInternal_gradeBy k _)).tensorProduct (InternalGrading.mk (derivedPreprojectiveGrading k Q)
      (isInternal_gradeBy k _)).opposite).piece p)
    {x : ConeCarrier k Q} (hx : x ∈ conePiece k Q q) :
    u • x.arr ∈ (coneArrG k Q).piece (p + q + 1) ∧ u • x.vert ∈ (coneVertG k Q).piece (p + q) := by
  let G := InternalGrading.mk (derivedPreprojectiveGrading k Q) (isInternal_gradeBy k _)
  refine ⟨?_, ?_⟩
  · classical
    have hx' := hx.1; rw [coneArrG, mem_arrowTensorGrading_piece_iff] at hx'
    have hsm : ((arrowTensorDifferential k (GinzburgQuiver Q) (u • x.arr) :
        vertexTensorBimodule k (GinzburgQuiver Q)) :
        derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ) =
        u * ((arrowTensorDifferential k (GinzburgQuiver Q) x.arr :
          vertexTensorBimodule k (GinzburgQuiver Q)) : _) := by rw [map_smul]; rfl
    rw [coneArrG, mem_arrowTensorGrading_piece_iff, hsm]
    simpa only [show p + (q + 1) = p + q + 1 by omega] using envPiece_mul_mem G rfl hu hx'
  · have hx' := hx.2; rw [coneVertG, mem_vertexTensorGrading_piece_iff] at hx' ⊢
    exact envPiece_mul_mem G rfl hu hx'

instance : SetLike.GradedSMul (derivedPreprojectiveGrading k Q) (conePiece k Q) where
  smul_mem {p q a x} ha hx := by
    let 𝒜 := derivedPreprojectiveGrading k Q
    let G := InternalGrading.mk 𝒜 (isInternal_gradeBy k _)
    have hkt : ktOne k Q a ∈ 𝒜 p := by
      rw [ktOne, InternalGrading.koszulTwistAlgEquiv_apply_of_mem (𝒜 := 𝒜) 1 ha,
        one_mul, Units.smul_def]; exact zsmul_mem ha _
    have hone : (1 : (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ) ∈ G.opposite.piece 0 :=
      (G.op_mem_opposite_piece_iff 0 1).mpr (SetLike.one_mem_graded 𝒜)
    have h1 := G.tmul_mem_tensorProduct G.opposite hkt hone
    have h2 := G.tmul_mem_tensorProduct G.opposite ha hone
    rw [add_zero] at h1 h2; rw [vadd_eq_add]
    exact ⟨(cone_env_smul_mem k Q h1 hx).1, (cone_env_smul_mem k Q h2 hx).2⟩

instance : SetLike.GradedSMul
    (InternalGrading.ofDecomposition (derivedPreprojectiveGrading k Q)).opposite.piece
    (conePiece k Q) where
  smul_mem {p q b x} hb hx := by
    let 𝒜 := derivedPreprojectiveGrading k Q
    let G := InternalGrading.mk 𝒜 (isInternal_gradeBy k _)
    rw [internalGrading_ofDecomp_eq 𝒜 (isInternal_gradeBy k _)] at hb
    have h1 := G.tmul_mem_tensorProduct G.opposite (SetLike.one_mem_graded 𝒜) hb
    rw [zero_add] at h1; rw [vadd_eq_add]
    exact cone_env_smul_mem k Q h1 hx

end ConeInstances

section ConeDiff

variable (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q]
  [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The mapping-cone differential on `ConeCarrier k Q`. -/
def coneDiff : ConeCarrier k Q →ₗ[k] ConeCarrier k Q := by
  classical
  exact
    { toFun := fun x =>
        ⟨- arrowTensorBimoduleDifferential (ginzburgTwoDegree (Q := Q))
            (derivedPreprojectiveDifferential k Q) x.arr,
          arrowTensorDifferential k (GinzburgQuiver Q) x.arr +
            vertexTensorBimoduleDifferential (ginzburgTwoDegree (Q := Q))
              (derivedPreprojectiveDifferential k Q) x.vert⟩
      map_add' := fun x y => ConeCarrier.ext
        (by simp only [ConeCarrier.add_arr, map_add]; abel)
        (by simp only [ConeCarrier.add_arr, ConeCarrier.add_vert, map_add]; abel)
      map_smul' := fun r x => ConeCarrier.ext
        (by simp [smul_neg])
        (by simp [LinearMap.map_smul_of_tower, smul_add]) }

private lemma envDiff_piece_mem {p : ℤ}
    {u : derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ}
    (hu : u ∈ ((InternalGrading.mk (derivedPreprojectiveGrading k Q)
        (isInternal_gradeBy k _)).tensorProduct
      (InternalGrading.mk (derivedPreprojectiveGrading k Q)
        (isInternal_gradeBy k _)).opposite).piece p) :
    envelopeDifferential (derivedPreprojectiveGrading k Q) (derivedPreprojectiveDifferential k Q)
      0 u ∈
      ((InternalGrading.mk (derivedPreprojectiveGrading k Q)
        (isInternal_gradeBy k _)).tensorProduct
      (InternalGrading.mk (derivedPreprojectiveGrading k Q)
        (isInternal_gradeBy k _)).opposite).piece (p + 1) := by
  let G : InternalGrading k (derivedPreprojectiveAlgebra k Q) ℤ :=
    ⟨derivedPreprojectiveGrading k Q, isInternal_gradeBy k _⟩
  simpa only [add_zero] using (isHomogeneous_envelopeDifferential G rfl
    (TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hy =>
      (derivedPreprojectiveDGA k Q).map_mem hy) 0).map_mem hu

private lemma cone_isHomogeneous :
    TauCeti.LinearMap.IsHomogeneous (coneDiff k Q) (conePiece k Q) (conePiece k Q) 1 := by
  classical
  let hA := derivedPreprojectiveDGA k Q
  let hdε := derivedPreprojectiveDifferential_vertexIdempotent k Q
  refine TauCeti.LinearMap.isHomogeneous_def.mpr fun p x hx => ⟨?_, ?_⟩
  · change - arrowTensorBimoduleDifferential (ginzburgTwoDegree (Q := Q))
      (derivedPreprojectiveDifferential k Q) x.arr ∈ (coneArrG k Q).piece (p + 1 + 1)
    refine Submodule.neg_mem _ ?_
    have hx' := hx.1; rw [coneArrG, mem_arrowTensorGrading_piece_iff] at hx' ⊢
    rw [coe_arrowTensorDifferential_arrowTensorBimoduleDifferential hA hdε x.arr]
    exact envDiff_piece_mem k Q hx'
  · change arrowTensorDifferential k (GinzburgQuiver Q) x.arr +
        vertexTensorBimoduleDifferential (ginzburgTwoDegree (Q := Q))
          (derivedPreprojectiveDifferential k Q) x.vert ∈ (coneVertG k Q).piece (p + 1)
    refine Submodule.add_mem _ ?_ ?_
    · have hx' := hx.1; rw [coneArrG, mem_arrowTensorGrading_piece_iff] at hx'
      rw [coneVertG, mem_vertexTensorGrading_piece_iff]; exact hx'
    · have hx' := hx.2; rw [coneVertG, mem_vertexTensorGrading_piece_iff] at hx' ⊢
      rw [coe_vertexTensorBimoduleDifferential hA hdε]; exact envDiff_piece_mem k Q hx'

private lemma cone_sq_zero (x : ConeCarrier k Q) : coneDiff k Q (coneDiff k Q x) = 0 := by
  classical
  let hA := derivedPreprojectiveDGA k Q
  let hdε := derivedPreprojectiveDifferential_vertexIdempotent k Q
  apply ConeCarrier.ext
  · change - arrowTensorBimoduleDifferential _ _ (- arrowTensorBimoduleDifferential _ _ x.arr) = 0
    rw [map_neg, neg_neg, arrowTensorBimoduleDifferential_arrowTensorBimoduleDifferential hA hdε]
  · change arrowTensorDifferential k (GinzburgQuiver Q)
        (- arrowTensorBimoduleDifferential _ _ x.arr) +
      vertexTensorBimoduleDifferential _ _ (arrowTensorDifferential k (GinzburgQuiver Q) x.arr +
        vertexTensorBimoduleDifferential _ _ x.vert) = 0
    rw [map_neg, map_add, arrowTensorDifferential_arrowTensorBimoduleDifferential hA hdε,
      vertexTensorBimoduleDifferential_vertexTensorBimoduleDifferential hA hdε,
      add_zero, neg_add_cancel]

private lemma cone_leibniz {p : ℤ} {a : derivedPreprojectiveAlgebra k Q}
    (ha : a ∈ derivedPreprojectiveGrading k Q p) (x : ConeCarrier k Q) :
    coneDiff k Q (a • x) =
      derivedPreprojectiveDifferential k Q a • x + p.negOnePow • (a • coneDiff k Q x) := by
  classical
  let 𝒜 := derivedPreprojectiveGrading k Q; let dA := derivedPreprojectiveDifferential k Q
  let hA := derivedPreprojectiveDGA k Q
  let hdε := derivedPreprojectiveDifferential_vertexIdempotent k Q
  have hda : dA (ktOne k Q a) = - ktOne k Q (dA a) := by
    rw [ktOne, InternalGrading.koszulTwistAlgEquiv_apply_of_mem (𝒜 := 𝒜) 1 ha, Units.smul_def,
      map_zsmul, InternalGrading.koszulTwistAlgEquiv_apply_of_mem (𝒜 := 𝒜) 1 (hA.map_mem ha),
      one_mul, one_mul, Int.negOnePow_add, Int.negOnePow_one, mul_neg_one, Units.smul_def,
      Units.val_neg, neg_smul, neg_neg]
  have hkt1 : ktOne k Q a = (p.negOnePow : ℤ) • a := by
    rw [ktOne, InternalGrading.koszulTwistAlgEquiv_apply_of_mem (𝒜 := 𝒜) 1 ha, one_mul,
      Units.smul_def]
  have hkt_mem : ktOne k Q a ∈ 𝒜 p := by rw [hkt1]; exact zsmul_mem ha _
  rw [← DirectSum.sum_support_decompose (conePiece k Q) x]
  simp only [Units.smul_def, map_sum, Finset.smul_sum]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  let xq := (DirectSum.decompose (conePiece k Q) x q : ConeCarrier k Q)
  have hxq : xq ∈ conePiece k Q q := SetLike.coe_mem _
  apply ConeCarrier.ext
  · change - arrowTensorBimoduleDifferential _ dA (coneL k Q a • xq.arr) =
      coneL k Q (dA a) • xq.arr +
        (p.negOnePow : ℤ) • (coneL k Q a • (- arrowTensorBimoduleDifferential _ dA xq.arr))
    have hdiff := arrowTensorBimoduleDifferential_tmul_smul hA hdε hkt_mem hxq.1 1
    rw [op_one, hA.map_one_eq_zero, op_zero, _root_.TensorProduct.tmul_zero, zero_smul, smul_zero,
      add_zero] at hdiff
    rw [hdiff, hda, _root_.TensorProduct.neg_tmul, neg_smul, neg_add_rev,
      negOnePowCast_smul_eq_zsmul, Units.smul_def, smul_neg, smul_neg, neg_neg, add_comm]
  · change arrowTensorDifferential k (GinzburgQuiver Q) (coneL k Q a • xq.arr) +
        vertexTensorBimoduleDifferential _ dA (coneV k Q a • xq.vert) =
      coneV k Q (dA a) • xq.vert + (p.negOnePow : ℤ) • (coneV k Q a •
        (arrowTensorDifferential k (GinzburgQuiver Q) xq.arr +
          vertexTensorBimoduleDifferential _ dA xq.vert))
    have hdiff := vertexTensorBimoduleDifferential_tmul_smul hA hdε ha hxq.2 1
    rw [op_one, hA.map_one_eq_zero, op_zero, _root_.TensorProduct.tmul_zero, zero_smul, smul_zero,
      add_zero] at hdiff
    dsimp [coneL, coneV]
    rw [map_smul, hdiff, negOnePowCast_smul_eq_zsmul, Units.smul_def, smul_add, smul_add, hkt1,
      ← Int.cast_smul_eq_zsmul k, ← _root_.TensorProduct.smul_tmul',
      smul_assoc (((p.negOnePow : ℤ) : k)), Int.cast_smul_eq_zsmul]; abel

private lemma cone_leibniz_right {q : ℤ} {x : ConeCarrier k Q} (hx : x ∈ conePiece k Q q)
    (b : derivedPreprojectiveAlgebra k Q) :
    coneDiff k Q (op b • x) =
      op b • coneDiff k Q x + q.negOnePow • (op (derivedPreprojectiveDifferential k Q b) • x) := by
  classical
  let dA := derivedPreprojectiveDifferential k Q; let hA := derivedPreprojectiveDGA k Q
  let hdε := derivedPreprojectiveDifferential_vertexIdempotent k Q
  have h1 : (1 : derivedPreprojectiveAlgebra k Q) ∈ derivedPreprojectiveGrading k Q 0 :=
    SetLike.one_mem_graded _
  apply ConeCarrier.ext
  · change - arrowTensorBimoduleDifferential _ dA (coneR k Q (op b) • x.arr) =
      coneR k Q (op b) • (- arrowTensorBimoduleDifferential _ dA x.arr) +
        q.negOnePow • (coneR k Q (op (dA b)) • x.arr)
    have hdiff := arrowTensorBimoduleDifferential_tmul_smul hA hdε h1 hx.1 b
    rw [hA.map_one_eq_zero, _root_.TensorProduct.zero_tmul, zero_smul, zero_add, zero_add,
      negOnePowCast_smul_eq_zsmul, Int.negOnePow_zero, one_smul,
      negOnePowCast_smul_eq_zsmul, Int.negOnePow_add, Int.negOnePow_one,
      Units.smul_def, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one, neg_smul] at hdiff
    rw [hdiff, neg_add_rev, neg_neg, Units.smul_def, smul_neg, add_comm]
  · change arrowTensorDifferential k (GinzburgQuiver Q) (coneR k Q (op b) • x.arr) +
        vertexTensorBimoduleDifferential _ dA (coneR k Q (op b) • x.vert) =
      coneR k Q (op b) • (arrowTensorDifferential k (GinzburgQuiver Q) x.arr +
        vertexTensorBimoduleDifferential _ dA x.vert) +
        q.negOnePow • (coneR k Q (op (dA b)) • x.vert)
    have hdiff := vertexTensorBimoduleDifferential_tmul_smul hA hdε h1 hx.2 b
    rw [hA.map_one_eq_zero, _root_.TensorProduct.zero_tmul, zero_smul, zero_add, zero_add,
      negOnePowCast_smul_eq_zsmul, negOnePowCast_smul_eq_zsmul, Int.negOnePow_zero, one_smul]
      at hdiff
    rw [map_smul, hdiff, smul_add]; abel

/-- The DG `(Π₂(Q), Π₂(Q))`-bimodule structure on `ConeCarrier k Q`. -/
theorem coneIsDGBimodule :
    IsDGBimodule (derivedPreprojectiveDGA k Q) (derivedPreprojectiveDGA k Q)
      (conePiece k Q) (coneDiff k Q) :=
  { isHomogeneous := cone_isHomogeneous k Q, sq_zero := cone_sq_zero k Q,
    leibniz := fun ha x => cone_leibniz k Q ha x,
    leibniz_right := fun hx b => cone_leibniz_right k Q hx b }

end ConeDiff

section ResNoArrowFintype

variable (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q] [Fintype Q]

private abbrev gV {Q : Type u} (v : Q) : GinzburgQuiver Q := v

private abbrev gDbl {Q : Type u} [Quiver.{v} Q] {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) :
    (gV i : GinzburgQuiver Q) ⟶ gV j := GinzburgHom.double a

private abbrev gLoop {Q : Type u} [Quiver.{v} Q] (v : Q) :
    (gV v : GinzburgQuiver Q) ⟶ gV v := GinzburgHom.loop v

private theorem vtxMem (v : Q) :
    (vertexIdempotent (Q := GinzburgQuiver Q) k (gV v) ⊗ₜ[k]
      op (vertexIdempotent (Q := GinzburgQuiver Q) k (gV v))) ∈
      vertexTensorBimodule k (GinzburgQuiver Q) := by
  have h := tmul_mem_vertexTensorBimodule (k := k) (Q := GinzburgQuiver Q) (gV v)
    (vertexIdempotent k (gV v)) (vertexIdempotent k (gV v))
  rwa [vertexIdempotent_mul_self (k := k) (Q := GinzburgQuiver Q) (gV v)] at h

theorem coe_smul_vertexTensor
    (u : derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ)
    (z : vertexTensorBimodule k (GinzburgQuiver Q)) :
    ((u • z : vertexTensorBimodule k (GinzburgQuiver Q)) :
      derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ) =
      u * (z : derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ) :=
  (rfl)

end ResNoArrowFintype

section PublicSection2

variable (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q]
  [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The canonical 3-term semifree DG `(Π₂(Q), Π₂(Q))`-bimodule resolution `P(Q)` of `Π₂(Q)`. -/
def derivedPreprojectiveBimoduleRes :
    DGBimoduleCat.{w, max u v w, max u v w, max u v w}
      (derivedPreprojectiveDGA k Q) (derivedPreprojectiveDGA k Q) :=
  DGBimoduleCat.of (coneIsDGBimodule k Q)

/-- Canonical right-linear equivalence between `derivedPreprojectiveBimoduleRes k Q` and
`ConeCarrier k Q`. -/
def resEquiv :
    derivedPreprojectiveBimoduleRes k Q ≃ₗ[(derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ] ConeCarrier k Q :=
  LinearEquiv.refl _ _

@[simp] theorem resEquiv_smul_left (a : derivedPreprojectiveAlgebra k Q)
    (x : derivedPreprojectiveBimoduleRes k Q) :
    resEquiv k Q (a • x) = a • resEquiv k Q x := (rfl)

@[simp] theorem resEquiv_mem_grading_iff (p : ℤ) (x : derivedPreprojectiveBimoduleRes k Q) :
    x ∈ (derivedPreprojectiveBimoduleRes k Q).grading p ↔ resEquiv k Q x ∈ conePiece k Q p :=
  (Iff.rfl)

@[simp] theorem resEquiv_differential (x : derivedPreprojectiveBimoduleRes k Q) :
    resEquiv k Q ((derivedPreprojectiveBimoduleRes k Q).differential x) =
      coneDiff k Q (resEquiv k Q x) := (rfl)

/-- The degree-`0` vertex idempotent generator `e_v ⊗ e_v` of `derivedPreprojectiveBimoduleRes`. -/
def resVertexGen (v : Q) : derivedPreprojectiveBimoduleRes k Q :=
  (resEquiv k Q).symm ⟨0, ⟨_, vtxMem k Q v⟩⟩

/-- The degree-`-1` doubled-arrow generator `[a]` of `derivedPreprojectiveBimoduleRes`. -/
def resDoubledArrowGen {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) :
    derivedPreprojectiveBimoduleRes k Q := by
  classical
  exact (resEquiv k Q).symm ⟨arrowTensorDerivation k (GinzburgQuiver Q)
    (ofArrow (Q := GinzburgQuiver Q) (GinzburgHom.double a)), 0⟩

/-- The degree-`-2` vertex-loop generator `[t_v]` of `derivedPreprojectiveBimoduleRes`. -/
def resLoopGen (v : Q) : derivedPreprojectiveBimoduleRes k Q := by
  classical
  exact (resEquiv k Q).symm ⟨arrowTensorDerivation k (GinzburgQuiver Q)
    (ofArrow (Q := GinzburgQuiver Q) (GinzburgHom.loop v)), 0⟩

/-- The `k`-linear projection from `derivedPreprojectiveBimoduleRes k Q` to the arrow term. -/
def resArrHom :
    derivedPreprojectiveBimoduleRes k Q →ₗ[k] arrowTensorBimodule k (GinzburgQuiver Q) :=
  { toFun := fun x => (resEquiv k Q x).arr, map_add' := fun _ _ => rfl,
    map_smul' := fun _ _ => rfl }

/-- The `k`-linear projection from `derivedPreprojectiveBimoduleRes k Q` to the vertex term. -/
def resVertHom :
    derivedPreprojectiveBimoduleRes k Q →ₗ[k] vertexTensorBimodule k (GinzburgQuiver Q) :=
  { toFun := fun x => (resEquiv k Q x).vert, map_add' := fun _ _ => rfl,
    map_smul' := fun _ _ => rfl }

theorem resArrHom_apply (x : derivedPreprojectiveBimoduleRes k Q) :
    resArrHom k Q x = (resEquiv k Q x).arr := (rfl)

theorem resVertHom_apply (x : derivedPreprojectiveBimoduleRes k Q) :
    resVertHom k Q x = (resEquiv k Q x).vert := (rfl)

@[simp] theorem resArrHom_symm (x : ConeCarrier k Q) :
    resArrHom k Q ((resEquiv k Q).symm x) = x.arr := (rfl)

@[simp] theorem resVertHom_symm (x : ConeCarrier k Q) :
    resVertHom k Q ((resEquiv k Q).symm x) = x.vert := (rfl)

@[simp] theorem resArrHom_resVertexGen (v : Q) :
    resArrHom k Q (resVertexGen k Q v) = 0 := (rfl)

@[simp] theorem resVertHom_resVertexGen (v : Q) :
    (resVertHom k Q (resVertexGen k Q v) :
      derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ) =
      vertexIdempotent (Q := GinzburgQuiver Q) k (v : GinzburgQuiver Q) ⊗ₜ[k]
        op (vertexIdempotent (Q := GinzburgQuiver Q) k (v : GinzburgQuiver Q)) := (rfl)

@[simp] theorem resArrHom_resDoubledArrowGen [DecidableEq (GinzburgQuiver Q)]
    [∀ u v : GinzburgQuiver Q, DecidableEq (u ⟶ v)] {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) :
    resArrHom k Q (resDoubledArrowGen k Q a) =
      arrowTensorDerivation k (GinzburgQuiver Q)
        (ofArrow (Q := GinzburgQuiver Q) (GinzburgHom.double a)) := by
  unfold resDoubledArrowGen resArrHom resEquiv derivedPreprojectiveBimoduleRes
  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.refl_symm, LinearEquiv.refl_apply]
  rw [arrowTensorDerivation_dec_congr (k := k) (Q := Q) _ _ _ _]

@[simp] theorem resVertHom_resDoubledArrowGen {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) :
    resVertHom k Q (resDoubledArrowGen k Q a) = 0 := (rfl)

@[simp] theorem resArrHom_resLoopGen [DecidableEq (GinzburgQuiver Q)]
    [∀ u v : GinzburgQuiver Q, DecidableEq (u ⟶ v)] (v : Q) :
    resArrHom k Q (resLoopGen k Q v) =
      arrowTensorDerivation k (GinzburgQuiver Q)
        (ofArrow (Q := GinzburgQuiver Q) (GinzburgHom.loop v)) := by
  unfold resLoopGen resArrHom resEquiv derivedPreprojectiveBimoduleRes
  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.refl_symm, LinearEquiv.refl_apply]
  rw [arrowTensorDerivation_dec_congr (k := k) (Q := Q) _ _ _ _]

@[simp] theorem resVertHom_resLoopGen (v : Q) :
    resVertHom k Q (resLoopGen k Q v) = 0 := (rfl)

theorem resArrHom_diff [DecidableEq (GinzburgQuiver Q)]
    [∀ u v : GinzburgQuiver Q, DecidableEq (u ⟶ v)]
    (x : derivedPreprojectiveBimoduleRes k Q) :
    resArrHom k Q ((derivedPreprojectiveBimoduleRes k Q).differential x) =
      - arrowTensorBimoduleDifferential (ginzburgTwoDegree (Q := Q))
          (derivedPreprojectiveDifferential k Q) (resArrHom k Q x) := by
  rw [resArrHom_apply, resEquiv_differential]; unfold coneDiff; dsimp
  rw [arrowTensorBimoduleDifferential_dec_congr (k := k) (Q := Q)
    (ginzburgTwoDegree (Q := Q)) _ _ _ _ _, ← resArrHom_apply]

theorem resVertHom_diff [DecidableEq (GinzburgQuiver Q)]
    [∀ u v : GinzburgQuiver Q, DecidableEq (u ⟶ v)]
    (x : derivedPreprojectiveBimoduleRes k Q) :
    resVertHom k Q ((derivedPreprojectiveBimoduleRes k Q).differential x) =
      arrowTensorDifferential k (GinzburgQuiver Q) (resArrHom k Q x) +
        vertexTensorBimoduleDifferential (ginzburgTwoDegree (Q := Q))
          (derivedPreprojectiveDifferential k Q) (resVertHom k Q x) := by
  rw [resVertHom_apply, resEquiv_differential]; unfold coneDiff; dsimp
  rw [arrowTensorDifferential_dec_congr (k := k) (Q := Q) _ _ _ _,
    ← resArrHom_apply, ← resVertHom_apply]

@[simp] theorem resArrHom_smul_left (a : derivedPreprojectiveAlgebra k Q)
    (x : derivedPreprojectiveBimoduleRes k Q) :
    resArrHom k Q (a • x) = coneL k Q a • resArrHom k Q x := (rfl)

@[simp] theorem resVertHom_smul_left (a : derivedPreprojectiveAlgebra k Q)
    (x : derivedPreprojectiveBimoduleRes k Q) :
    resVertHom k Q (a • x) = coneV k Q a • resVertHom k Q x := (rfl)

@[simp] theorem resArrHom_smul_right (b : (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ)
    (x : derivedPreprojectiveBimoduleRes k Q) :
    resArrHom k Q (b • x) = coneR k Q b • resArrHom k Q x := (rfl)

@[simp] theorem resVertHom_smul_right (b : (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ)
    (x : derivedPreprojectiveBimoduleRes k Q) :
    resVertHom k Q (b • x) = coneR k Q b • resVertHom k Q x := (rfl)

theorem res_ext {x y : derivedPreprojectiveBimoduleRes k Q}
    (ha : resArrHom k Q x = resArrHom k Q y)
    (hv : (resVertHom k Q x :
      derivedPreprojectiveAlgebra k Q ⊗[k] (derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ) =
      (resVertHom k Q y : _)) : x = y :=
  (resEquiv k Q).injective (ConeCarrier.ext ha (Subtype.ext hv))

theorem resVertexGen_mem_grading (v : Q) :
    resVertexGen k Q v ∈ (derivedPreprojectiveBimoduleRes k Q).grading 0 := by
  rw [resEquiv_mem_grading_iff, resVertexGen, LinearEquiv.apply_symm_apply]
  refine ⟨Submodule.zero_mem _, ?_⟩
  change (⟨_, vtxMem k Q v⟩ : vertexTensorBimodule k (GinzburgQuiver Q)) ∈ (coneVertG k Q).piece 0
  rw [coneVertG]
  simpa only [vertexIdempotent_mul_self (k := k) (Q := GinzburgQuiver Q) (gV v), zero_add] using
    tmul_mem_vertexTensorGrading k (GinzburgQuiver Q) (ginzburgTwoDegree (Q := Q))
      (vertexIdempotent_mem_gradeBy_zero (Q := GinzburgQuiver Q) _ (gV v))
      (vertexIdempotent_mem_gradeBy_zero (Q := GinzburgQuiver Q) _ (gV v)) (gV v)

theorem resDoubledArrowGen_mem_grading {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) :
    resDoubledArrowGen k Q a ∈ (derivedPreprojectiveBimoduleRes k Q).grading (-1) := by
  classical
  rw [resEquiv_mem_grading_iff, mem_conePiece_iff, ← resArrHom_apply, ← resVertHom_apply,
    resArrHom_resDoubledArrowGen, resVertHom_resDoubledArrowGen]
  refine ⟨?_, Submodule.zero_mem _⟩
  rw [neg_add_cancel, ← ginzburgTwoDegree_double (Q := Q) a]
  exact arrowTensorDerivation_ofArrow_mem k (GinzburgQuiver Q) _ (gDbl a)

theorem resLoopGen_mem_grading (v : Q) :
    resLoopGen k Q v ∈ (derivedPreprojectiveBimoduleRes k Q).grading (-2) := by
  classical
  rw [resEquiv_mem_grading_iff, mem_conePiece_iff, ← resArrHom_apply, ← resVertHom_apply,
    resArrHom_resLoopGen, resVertHom_resLoopGen]
  refine ⟨?_, Submodule.zero_mem _⟩
  rw [show (-2 + 1 : ℤ) = -1 by norm_num, ← ginzburgTwoDegree_loop (Q := Q) v]
  exact arrowTensorDerivation_ofArrow_mem k (GinzburgQuiver Q) _ (gLoop v)

theorem resVertexGen_differential (v : Q) :
    (derivedPreprojectiveBimoduleRes k Q).differential (resVertexGen k Q v) = 0 := by
  classical
  apply res_ext
  · rw [resArrHom_diff, resArrHom_resVertexGen, map_zero, neg_zero, map_zero]
  · rw [resVertHom_diff, resArrHom_resVertexGen, map_zero, zero_add, map_zero,
      coe_vertexTensorBimoduleDifferential (derivedPreprojectiveDGA k Q)
        (derivedPreprojectiveDifferential_vertexIdempotent k Q),
      resVertHom_resVertexGen]
    simp [envelopeDifferential_tmul, derivedPreprojectiveDifferential_vertexIdempotent k Q (gV v)]

theorem resDoubledArrowGen_differential {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) :
    (derivedPreprojectiveBimoduleRes k Q).differential (resDoubledArrowGen k Q a) =
      (ofArrow (Q := GinzburgQuiver Q) (GinzburgHom.double a) :
          derivedPreprojectiveAlgebra k Q) • resVertexGen k Q i -
        op (ofArrow (Q := GinzburgQuiver Q) (GinzburgHom.double a) :
            derivedPreprojectiveAlgebra k Q) • resVertexGen k Q j := by
  classical
  apply res_ext
  · rw [resArrHom_diff, map_sub, resArrHom_smul_left, resArrHom_smul_right,
      resArrHom_resDoubledArrowGen, resArrHom_resVertexGen, resArrHom_resVertexGen,
      arrowTensorBimoduleDifferential_arrowTensorDerivation (derivedPreprojectiveDGA k Q)
        (derivedPreprojectiveDifferential_vertexIdempotent k Q),
      derivedPreprojectiveDifferential_double, map_zero, neg_zero, smul_zero, smul_zero, sub_zero]
  · rw [resVertHom_diff, map_sub, resVertHom_smul_left, resVertHom_smul_right,
      resArrHom_resDoubledArrowGen, resVertHom_resDoubledArrowGen, map_zero, add_zero,
      AddSubgroupClass.coe_sub, coe_smul_vertexTensor, coe_smul_vertexTensor,
      resVertHom_resVertexGen, resVertHom_resVertexGen]
    change (arrowTensorDifferential k (GinzburgQuiver Q)
        (arrowTensorDerivation k (GinzburgQuiver Q) (ofArrow (gDbl a))) : _) =
      coneV k Q (ofArrow (gDbl a)) * (vertexIdempotent (Q := GinzburgQuiver Q) k (gV i) ⊗ₜ[k]
          op (vertexIdempotent (Q := GinzburgQuiver Q) k (gV i))) -
        coneR k Q (op (ofArrow (gDbl a))) * (vertexIdempotent (Q := GinzburgQuiver Q) k (gV j) ⊗ₜ[k]
          op (vertexIdempotent (Q := GinzburgQuiver Q) k (gV j)))
    simp only [arrowTensorDerivation_ofArrow, coe_arrowTensorDifferential_lof,
      coe_spanSingletonGenerator, arrowTensorBoundary_def, arrowTensorIdempotent_def, mul_sub,
      _root_.Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← op_mul,
      vertexIdempotent_mul_ofArrow_self (Q := GinzburgQuiver Q) (gDbl a),
      vertexIdempotent_mul_self (k := k) (Q := GinzburgQuiver Q),
      ofArrow_mul_vertexIdempotent_self (Q := GinzburgQuiver Q) (gDbl a)]

theorem resLoopGen_differential (v : Q) :
    (derivedPreprojectiveBimoduleRes k Q).differential (resLoopGen k Q v) =
      - (∑ i : Quiver.Symmetrify Q, ∑ b : i ⟶ Quiver.Symmetrify.of.obj v,
          doubledArrowSign k b •
            ((ofArrow (Q := GinzburgQuiver Q) (GinzburgHom.double b) :
                  derivedPreprojectiveAlgebra k Q) •
                resDoubledArrowGen k Q (Quiver.reverse b) +
              op (ofArrow (Q := GinzburgQuiver Q) (GinzburgHom.double (Quiver.reverse b)) :
                  derivedPreprojectiveAlgebra k Q) •
                resDoubledArrowGen k Q b)) +
        ((ofArrow (Q := GinzburgQuiver Q) (GinzburgHom.loop v) :
            derivedPreprojectiveAlgebra k Q) • resVertexGen k Q v -
          op (ofArrow (Q := GinzburgQuiver Q) (GinzburgHom.loop v) :
              derivedPreprojectiveAlgebra k Q) • resVertexGen k Q v) := by
  classical
  apply res_ext
  · rw [resArrHom_diff, map_add, map_neg, map_sum, map_sub,
      resArrHom_smul_left, resArrHom_smul_right, resArrHom_resLoopGen,
      resArrHom_resVertexGen, smul_zero, smul_zero, sub_zero, add_zero]
    change - arrowTensorBimoduleDifferential _ (derivedPreprojectiveDifferential k Q)
        (arrowTensorDerivation k (GinzburgQuiver Q) (ofArrow (gLoop v))) = _
    rw [arrowTensorBimoduleDifferential_arrowTensorDerivation (derivedPreprojectiveDGA k Q)
        (derivedPreprojectiveDifferential_vertexIdempotent k Q),
      derivedPreprojectiveDifferential_loop, localPreprojectiveRelator_eq_sum_ofArrow_mul, map_sum]
    congr 1
    have harr : ∀ {u w : Quiver.Symmetrify Q} (c : u ⟶ w),
        resArrHom k Q (resDoubledArrowGen k Q c) =
          arrowTensorDerivation k (GinzburgQuiver Q)
            (ofArrow (Q := GinzburgQuiver Q) (GinzburgHom.double c)) :=
      fun c => resArrHom_resDoubledArrowGen k Q c
    have hkt : ∀ {u w : Quiver.Symmetrify Q} (c : u ⟶ w),
        ktOne k Q (ofArrow (Q := GinzburgQuiver Q) (GinzburgHom.double c)) =
          ofArrow (Q := GinzburgQuiver Q) (GinzburgHom.double c) :=
      fun c => ktOne_ofArrow_double k Q c
    simp only [map_sum, map_mul, map_smul, map_add, resArrHom_smul_left, resArrHom_smul_right,
      harr, ginzburgMap_ofArrow, arrowTensorDerivation_mul, op_smul,
      _root_.TensorProduct.tmul_smul, smul_add]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
    dsimp [coneL, coneR]
    rw [smul_comm (_ ⊗ₜ[k] _), smul_assoc, hkt b]
  · rw [resVertHom_diff, map_add, map_neg, map_sub, resVertHom_smul_left, resVertHom_smul_right,
      resArrHom_resLoopGen, resVertHom_resLoopGen, map_zero, add_zero]
    have h0 : ∀ {u w : Quiver.Symmetrify Q} (c : u ⟶ w),
        resVertHom k Q (resDoubledArrowGen k Q c) = 0 := fun _ => resVertHom_resDoubledArrowGen ..
    have hsum : resVertHom k Q (∑ i : Quiver.Symmetrify Q, ∑ b : i ⟶ Quiver.Symmetrify.of.obj v,
        doubledArrowSign k b • ((ofArrow (GinzburgHom.double b) : derivedPreprojectiveAlgebra k Q) •
          resDoubledArrowGen k Q (Quiver.reverse b) +
          op (ofArrow (GinzburgHom.double (Quiver.reverse b)) : derivedPreprojectiveAlgebra k Q) •
            resDoubledArrowGen k Q b)) = 0 := by
      simp only [map_sum, map_smul, map_add, resVertHom_smul_left, resVertHom_smul_right,
        h0, smul_zero, add_zero, Finset.sum_const_zero]
    rw [hsum, neg_zero, zero_add, AddSubgroupClass.coe_sub, coe_smul_vertexTensor,
      coe_smul_vertexTensor, resVertHom_resVertexGen]
    change (arrowTensorDifferential k (GinzburgQuiver Q)
        (arrowTensorDerivation k (GinzburgQuiver Q) (ofArrow (gLoop v))) : _) =
      coneV k Q (ofArrow (gLoop v)) * (vertexIdempotent (Q := GinzburgQuiver Q) k (gV v) ⊗ₜ[k]
          op (vertexIdempotent (Q := GinzburgQuiver Q) k (gV v))) -
        coneR k Q (op (ofArrow (gLoop v))) * (vertexIdempotent (Q :=
          GinzburgQuiver Q) k (gV v) ⊗ₜ[k]
          op (vertexIdempotent (Q := GinzburgQuiver Q) k (gV v)))
    simp only [arrowTensorDerivation_ofArrow, coe_arrowTensorDifferential_lof,
      coe_spanSingletonGenerator, arrowTensorBoundary_def, arrowTensorIdempotent_def, mul_sub,
      _root_.Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← op_mul,
      vertexIdempotent_mul_ofArrow_self (Q := GinzburgQuiver Q) (gLoop v),
      ofArrow_mul_vertexIdempotent_self (Q := GinzburgQuiver Q) (gLoop v),
      vertexIdempotent_mul_self (k := k) (Q := GinzburgQuiver Q) (gV v)]

/-- The canonical augmentation morphism `ε : P(Q) → Π₂(Q)` in `DGBimoduleCat`. -/
def derivedPreprojectiveBimoduleResAugmentation :
    derivedPreprojectiveBimoduleRes k Q ⟶
      DGBimoduleCat.of (derivedPreprojectiveDGA k Q).isDGBimodule :=
  let f : ConeCarrier k Q →ₗ[(derivedPreprojectiveAlgebra k Q)ᵐᵒᵖ]
      derivedPreprojectiveAlgebra k Q :=
    { toFun := fun x => (Bimodule.of (AlgHom.id k (derivedPreprojectiveAlgebra k Q))).symm
        (vertexTensorMul k (GinzburgQuiver Q) x.vert)
      map_add' := fun x y => by
        change (Bimodule.of (AlgHom.id k _)).symm (vertexTensorMul k _ (x.vert + y.vert)) = _
        rw [map_add, map_add]
      map_smul' := fun b x => by
        rw [RingHom.id_apply]; change (Bimodule.of (AlgHom.id k _)).symm
          (vertexTensorMul k (GinzburgQuiver Q) (coneR k Q b • x.vert)) = _
        rw [map_smul, Bimodule.symm_smul, AlgHom.id_apply, one_mul]; rfl }
  mkDGBimoduleHom (hM := coneIsDGBimodule k Q)
    (hN := (derivedPreprojectiveDGA k Q).isDGBimodule) f
    (fun _ x hx => by
      have hz := (isHomogeneous_vertexTensorMul k (GinzburgQuiver Q)
        (ginzburgTwoDegree (Q := Q))).map_mem hx.2
      rw [add_zero, ← LinearEquiv.apply_symm_apply (Bimodule.of (AlgHom.id k _))
        (vertexTensorMul k (GinzburgQuiver Q) x.vert),
        InternalGrading.apply_mem_map_piece_iff] at hz; exact hz)
    (fun x => by
      classical
      change derivedPreprojectiveDifferential k Q ((Bimodule.of (AlgHom.id k _)).symm _) =
        (Bimodule.of (AlgHom.id k _)).symm (vertexTensorMul k (GinzburgQuiver Q)
          (arrowTensorDifferential k (GinzburgQuiver Q) x.arr +
            vertexTensorBimoduleDifferential _ (derivedPreprojectiveDifferential k Q) x.vert))
      rw [map_add, vertexTensorMul_arrowTensorDifferential, zero_add,
        vertexTensorMul_vertexTensorBimoduleDifferential (derivedPreprojectiveDGA k Q)
          (derivedPreprojectiveDifferential_vertexIdempotent k Q),
        LinearEquiv.symm_apply_apply])
    (fun a x => by
      change (Bimodule.of (AlgHom.id k _)).symm (vertexTensorMul k (GinzburgQuiver Q)
        (coneV k Q a • x.vert)) = _
      rw [map_smul, Bimodule.symm_smul, AlgHom.id_apply, unop_one]
      change a * _ * (1 : derivedPreprojectiveAlgebra k Q) = _; rw [mul_one]; rfl)

theorem derivedPreprojectiveBimoduleResAugmentation_apply
    (x : derivedPreprojectiveBimoduleRes k Q) :
    derivedPreprojectiveBimoduleResAugmentation k Q x =
      (Bimodule.of (AlgHom.id k (derivedPreprojectiveAlgebra k Q))).symm
        (vertexTensorMul k (GinzburgQuiver Q) (resVertHom k Q x)) := by
  unfold derivedPreprojectiveBimoduleResAugmentation resVertHom resEquiv; simp; rfl

@[simp] theorem derivedPreprojectiveBimoduleResAugmentation_resVertexGen (v : Q) :
    derivedPreprojectiveBimoduleResAugmentation k Q (resVertexGen k Q v) =
      vertexIdempotent (Q := GinzburgQuiver Q) k (v : GinzburgQuiver Q) := by
  have h : resVertHom k Q (resVertexGen k Q v) =
      ⟨(1 * vertexIdempotent (Q := GinzburgQuiver Q) k (gV v)) ⊗ₜ[k]
        op (vertexIdempotent (Q := GinzburgQuiver Q) k (gV v) * 1),
        tmul_mem_vertexTensorBimodule (k := k) (Q := GinzburgQuiver Q) (gV v) 1 1⟩ := by
    ext1; simp
  rw [derivedPreprojectiveBimoduleResAugmentation_apply, h,
    vertexTensorMul_tmul (k := k) (Q := GinzburgQuiver Q) (gV v) 1 1,
    LinearEquiv.symm_apply_apply, one_mul, mul_one]

@[simp] theorem derivedPreprojectiveBimoduleResAugmentation_resDoubledArrowGen
    {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) :
    derivedPreprojectiveBimoduleResAugmentation k Q (resDoubledArrowGen k Q a) = 0 := by
  rw [derivedPreprojectiveBimoduleResAugmentation_apply, resVertHom_resDoubledArrowGen, map_zero,
    map_zero]

@[simp] theorem derivedPreprojectiveBimoduleResAugmentation_resLoopGen (v : Q) :
    derivedPreprojectiveBimoduleResAugmentation k Q (resLoopGen k Q v) = 0 := by
  rw [derivedPreprojectiveBimoduleResAugmentation_apply, resVertHom_resLoopGen, map_zero,
    map_zero]

/-- The canonical augmentation `P(Q) → Π₂(Q)` is a quasi-isomorphism of DG right modules. -/
theorem derivedPreprojectiveBimoduleRes_quasiIso :
    DGRightModuleCat.IsQuasiIso (DGBimoduleCat.forgetToRightModuleCat.map
      (derivedPreprojectiveBimoduleResAugmentation k Q)) := by
  classical
  change DGRightModuleHom.IsQuasiIso (derivedPreprojectiveBimoduleResAugmentation k Q).1
  rw [DGRightModuleHom.isQuasiIso_iff_forall_exists]
  intro (x : derivedPreprojectiveBimoduleRes k Q) (y : derivedPreprojectiveAlgebra k Q) hx hxy
  have hx2 : arrowTensorDifferential k (GinzburgQuiver Q) (resArrHom k Q x) +
      vertexTensorBimoduleDifferential (ginzburgTwoDegree (Q := Q))
        (derivedPreprojectiveDifferential k Q) (resVertHom k Q x) = 0 := by
    rw [← resVertHom_diff, hx, map_zero]
  obtain ⟨z₀, hz₀⟩ := vertexTensorMul_surjective (k := k) (Q := GinzburgQuiver Q)
    (Bimodule.of (AlgHom.id k _) y)
  have hker : vertexTensorMul k (GinzburgQuiver Q)
      (resVertHom k Q x - vertexTensorBimoduleDifferential (ginzburgTwoDegree (Q := Q))
        (derivedPreprojectiveDifferential k Q) z₀) = 0 := by
    rw [map_sub, vertexTensorMul_vertexTensorBimoduleDifferential (derivedPreprojectiveDGA k Q)
      (derivedPreprojectiveDifferential_vertexIdempotent k Q), hz₀, LinearEquiv.symm_apply_apply]
    have hxy' : vertexTensorMul k (GinzburgQuiver Q) (resVertHom k Q x) =
        Bimodule.of (AlgHom.id k _) (derivedPreprojectiveDifferential k Q y) := by
      have h' : derivedPreprojectiveBimoduleResAugmentation k Q x =
          derivedPreprojectiveDifferential k Q y := hxy
      rw [derivedPreprojectiveBimoduleResAugmentation_apply] at h'
      exact (LinearEquiv.symm_apply_eq _).mp h'
    rw [hxy', sub_self]
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : arrowTensorBimodule k (GinzburgQuiver Q),
      arrowTensorDifferential k (GinzburgQuiver Q) w₀ =
        resVertHom k Q x - vertexTensorBimoduleDifferential (ginzburgTwoDegree (Q := Q))
          (derivedPreprojectiveDifferential k Q) z₀ := by
    change _ ∈ LinearMap.range (arrowTensorDifferential k (GinzburgQuiver Q))
    rw [← (exact_arrowTensorDifferential_vertexTensorMul (k := k)
      (Q := GinzburgQuiver Q)).linearMap_ker_eq]; exact hker
  refine ⟨(resEquiv k Q).symm ⟨w₀, z₀⟩, 0, ?_, ?_⟩
  · apply res_ext
    · apply arrowTensorDifferential_injective (k := k) (Q := GinzburgQuiver Q)
      rw [resArrHom_diff, resArrHom_symm, map_neg,
        arrowTensorDifferential_arrowTensorBimoduleDifferential
          (derivedPreprojectiveDGA k Q) (derivedPreprojectiveDifferential_vertexIdempotent k Q),
        hw₀, map_sub, vertexTensorBimoduleDifferential_vertexTensorBimoduleDifferential
          (derivedPreprojectiveDGA k Q) (derivedPreprojectiveDifferential_vertexIdempotent k Q),
        sub_zero, ← eq_neg_iff_add_eq_zero.mpr hx2]
    · rw [resVertHom_diff, resArrHom_symm, resVertHom_symm, hw₀, sub_add_cancel]
  · rw [map_zero, add_zero]
    change derivedPreprojectiveBimoduleResAugmentation k Q ((resEquiv k Q).symm ⟨w₀, z₀⟩) = y
    rw [derivedPreprojectiveBimoduleResAugmentation_apply, resVertHom_symm,
      hz₀, LinearEquiv.symm_apply_apply]

end PublicSection2
end DerivedResolution

end PaperLib.DerivedPreprojective
