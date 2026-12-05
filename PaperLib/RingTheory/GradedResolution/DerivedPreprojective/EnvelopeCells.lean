/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Envelope
public import TauCeti.Algebra.Homology.DG.Bimodule.Shift
public import TauCeti.Algebra.Homology.DG.Module.Right.QuasiIso
public import TauCeti.Algebra.Homology.Ginzburg.ZerothCohomology
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.Algebra.TensorProduct.Module

import Mathlib.Algebra.DirectSum.Module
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
import TauCeti.Algebra.Module.GradedModule.Opposite
import TauCeti.Algebra.Module.GradedModule.Quotient
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.RingTheory.Idempotents.Projective
import TauCeti.RingTheory.Idempotents.TensorProduct

/-!
# Derived Preprojective DG Algebra and Idempotent Projective Envelope Cells

Let `k` be a commutative ring and `Q` a finite quiver. This module defines the derived
preprojective DG algebra `Π₂(Q)` (the two-dimensional Ginzburg DG algebra), proves
`H⁰(Π₂(Q)) ≅ Π_k(Q)`, constructs idempotent projective envelope cells, and defines homological
smoothness for DG algebras under standard Lean axioms.

## Main definitions

* `PaperLib.DerivedPreprojective.derivedPreprojectiveAlgebra`, `derivedPreprojectiveGrading`,
  `derivedPreprojectiveAdamsGrading`, `derivedPreprojectiveDifferential`: `Π₂(Q)` and its grading
  and differential.
* `PaperLib.DerivedPreprojective.derivedPreprojectiveCohomZeroEquiv`: `H⁰(Π₂(Q)) ≅ Π_k(Q)`.
* `PaperLib.DerivedPreprojective.EnvelopeIdemCarrier`, `idemCellZero`, `freeEnvelopeBimodule`:
  projective envelope bimodule cells.
* `PaperLib.DerivedPreprojective.IsFiniteProjectiveEnvelopeCell`, `IsHomologicallySmoothDGA`:
  envelope cell and homological smoothness predicates.

## Main results

* `PaperLib.DerivedPreprojective.derivedPreprojectiveDGA`: `Π₂(Q)` is a DG algebra.
* `PaperLib.DerivedPreprojective.idemCellZero_shift_isFiniteProjectiveEnvelopeCell`: shifted
  idempotent cells are finite projective envelope cells.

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

/-! ### Section 1: Derived Preprojective DG Algebra `Π₂(Q)` and `H⁰` -/

section DerivedPreprojectiveDGA

/-- The underlying algebra of the derived preprojective (two-dimensional Ginzburg) DG algebra
`Π₂(Q)`, namely the path algebra of `TauCeti.GinzburgQuiver Q`. -/
abbrev derivedPreprojectiveAlgebra (k : Type w) [CommRing k]
    (Q : Type u) [Quiver.{v} Q] : Type (max u v w) :=
  TauCeti.pathAlgebra k (TauCeti.GinzburgQuiver Q)

/-- The cohomological `ℤ`-grading on `Π₂(Q)` (`0` on doubled arrows, `-1` on loops). -/
abbrev derivedPreprojectiveGrading (k : Type w) [CommRing k]
    (Q : Type u) [Quiver.{v} Q] : ℤ → Submodule k (derivedPreprojectiveAlgebra k Q) :=
  TauCeti.PathAlgebra.gradeBy k (TauCeti.ginzburgTwoDegree (Q := Q))

/-- The Adams (path-length) `ℕ`-grading on `Π₂(Q)` (`1` on doubled arrows, `2` on loops). -/
abbrev derivedPreprojectiveAdamsGrading (k : Type w) [CommRing k]
    (Q : Type u) [Quiver.{v} Q] : ℕ → Submodule k (derivedPreprojectiveAlgebra k Q) :=
  TauCeti.PathAlgebra.gradeBy k (TauCeti.ginzburgTwoAdamsDegree (Q := Q))

section Diff

variable (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q]
  [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The degree-`+1` Ginzburg differential on `Π₂(Q)`. -/
abbrev derivedPreprojectiveDifferential :
    derivedPreprojectiveAlgebra k Q →ₗ[k] derivedPreprojectiveAlgebra k Q :=
  TauCeti.ginzburgTwoDifferential (Q := Q) k

/-- The DG algebra structure on `Π₂(Q)`. -/
theorem derivedPreprojectiveDGA :
    TauCeti.IsDGAlgebra (derivedPreprojectiveGrading k Q)
      (derivedPreprojectiveDifferential k Q) :=
  TauCeti.isDGAlgebra_ginzburgTwoDifferential (Q := Q) k

@[simp] theorem derivedPreprojectiveDifferential_double {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) :
    derivedPreprojectiveDifferential k Q
        (TauCeti.PathAlgebra.ofArrow (TauCeti.GinzburgHom.double a)) = 0 :=
  TauCeti.ginzburgTwoDifferential_ofArrow_double k a

@[simp] theorem derivedPreprojectiveDifferential_loop (i : Q) :
    derivedPreprojectiveDifferential k Q
        (TauCeti.PathAlgebra.ofArrow (TauCeti.GinzburgHom.loop i)) =
      TauCeti.ginzburgMap k (TauCeti.localPreprojectiveRelator k i) :=
  TauCeti.ginzburgTwoDifferential_ofArrow_loop k i

theorem derivedPreprojectiveDifferential_vertexIdempotent (i : TauCeti.GinzburgQuiver Q) :
    derivedPreprojectiveDifferential k Q (TauCeti.PathAlgebra.vertexIdempotent k i) = 0 :=
  TauCeti.ginzburgTwoDifferential_vertexIdempotent k i

/-- `H⁰(Π₂(Q))` is isomorphic as a `k`-algebra to the classical preprojective algebra `Π_k(Q)`. -/
def derivedPreprojectiveCohomZeroEquiv :
    TauCeti.preprojectiveAlgebra k Q ≃ₐ[k]
      (TauCeti.isDGAlgebra_ginzburgTwoDifferential (Q := Q) k).cohomologyGrading 0 :=
  TauCeti.preprojectiveEquivGinzburgTwoCohomologyZero k Q

@[simp] theorem coe_derivedPreprojectiveCohomZeroEquiv_apply
    (x : TauCeti.preprojectiveAlgebra k Q) :
    (derivedPreprojectiveCohomZeroEquiv k Q x :
        (TauCeti.isDGAlgebra_ginzburgTwoDifferential (Q := Q) k).Cohomology) =
      TauCeti.preprojectiveToGinzburgTwoCohomology k Q x :=
  TauCeti.coe_preprojectiveEquivGinzburgTwoCohomologyZero_apply k Q x

end Diff
end DerivedPreprojectiveDGA

/-! ### Section 2: General DG Bimodule and Envelope Helpers -/

section BimoduleHelpers

open TauCeti TauCeti.PathAlgebra

/-- Identify `InternalGrading.ofDecomposition` with an explicit internal grading on `𝒜`. -/
theorem internalGrading_ofDecomp_eq {R : Type uR} {A : Type uA} [CommRing R] [AddCommGroup A]
    [Module R A] (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜]
    (hInt : DirectSum.IsInternal 𝒜) :
    InternalGrading.ofDecomposition 𝒜 = InternalGrading.mk 𝒜 hInt :=
  InternalGrading.ext (congrFun (InternalGrading.ofDecomposition_piece 𝒜))

/-- The canonical tensor product grading on the enveloping algebra `A ⊗_R Aᵐᵒᵖ`. -/
abbrev envelopeTensorGrading {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] :
    InternalGrading R (A ⊗[R] Aᵐᵒᵖ) ℤ :=
  (InternalGrading.ofDecomposition 𝒜).tensorProduct (InternalGrading.ofDecomposition 𝒜).opposite

/-- Construct a closed degree-`0` morphism of DG bimodules from a right-linear map preserving
pieces, differential, and left multiplication. -/
@[expose]
def mkDGBimoduleHom {R : Type uR} {A : Type uA} {B : Type uB}
    [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    {M : Type uM} {N : Type uN} [AddCommGroup M] [Module R M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower R A M] [IsScalarTower R Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [AddCommGroup N] [Module R N] [Module A N] [Module Bᵐᵒᵖ N]
    [IsScalarTower R A N] [IsScalarTower R Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]
    {ℳ : ℤ → Submodule R M} {𝒩 : ℤ → Submodule R N}
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul 𝒜 𝒩]
    [SetLike.GradedSMul (InternalGrading.ofDecomposition ℬ).opposite.piece ℳ]
    [SetLike.GradedSMul (InternalGrading.ofDecomposition ℬ).opposite.piece 𝒩]
    {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}
    {hM : IsDGBimodule hA hB ℳ dM} {hN : IsDGBimodule hA hB 𝒩 dN}
    (f : M →ₗ[Bᵐᵒᵖ] N) (hm : ∀ ⦃p : ℤ⦄ ⦃x : M⦄, x ∈ ℳ p → f x ∈ 𝒩 p)
    (hd : ∀ x : M, dN (f x) = f (dM x)) (hl : ∀ (a : A) (x : M), f (a • x) = a • f x) :
    DGBimoduleHom hM hN :=
  ⟨{ toLinearMap := f, map_mem' := fun hx => hm hx, map_d' := hd },
    (mem_dgBimoduleHomSubmodule hM hN _).mpr hl⟩

@[simp]
theorem mkDGBimoduleHom_apply {R : Type uR} {A : Type uA} {B : Type uB}
    [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    {M : Type uM} {N : Type uN} [AddCommGroup M] [Module R M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower R A M] [IsScalarTower R Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [AddCommGroup N] [Module R N] [Module A N] [Module Bᵐᵒᵖ N]
    [IsScalarTower R A N] [IsScalarTower R Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]
    {ℳ : ℤ → Submodule R M} {𝒩 : ℤ → Submodule R N}
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
    [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul 𝒜 𝒩]
    [SetLike.GradedSMul (InternalGrading.ofDecomposition ℬ).opposite.piece ℳ]
    [SetLike.GradedSMul (InternalGrading.ofDecomposition ℬ).opposite.piece 𝒩]
    {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}
    {hM : IsDGBimodule hA hB ℳ dM} {hN : IsDGBimodule hA hB 𝒩 dN}
    (f : M →ₗ[Bᵐᵒᵖ] N) (hm : ∀ ⦃p : ℤ⦄ ⦃x : M⦄, x ∈ ℳ p → f x ∈ 𝒩 p)
    (hd : ∀ x : M, dN (f x) = f (dM x)) (hl : ∀ (a : A) (x : M), f (a • x) = a • f x)
    (x : M) :
    mkDGBimoduleHom (hM := hM) (hN := hN) f hm hd hl x = f x := by rfl

/-- Multiplication in the enveloping algebra `A ⊗_R Aᵐᵒᵖ` is graded for the tensor grading. -/
theorem envPiece_mul_mem {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
    (G : InternalGrading R A ℤ) {𝒜 : ℤ → Submodule R A} (hG : G.piece = 𝒜) [SetLike.GradedMul 𝒜]
    {p q : ℤ} {u v : A ⊗[R] Aᵐᵒᵖ} (hu : u ∈ (G.tensorProduct G.opposite).piece p)
    (hv : v ∈ (G.tensorProduct G.opposite).piece q) :
    u * v ∈ (G.tensorProduct G.opposite).piece (p + q) :=
  G.tensorProduct_piece_le G.opposite
    (C := ((G.tensorProduct G.opposite).piece (p + q)).comap (LinearMap.mulRight R v))
    (fun s a ha b hb => G.tensorProduct_piece_le G.opposite
      (C := ((G.tensorProduct G.opposite).piece (p + q)).comap (LinearMap.mulLeft R (a ⊗ₜ[R] b)))
      (fun t c hc d hd => by
        rw [Submodule.mem_comap, LinearMap.mulLeft_apply,
          _root_.Algebra.TensorProduct.tmul_mul_tmul]
        have hac := hG ▸ SetLike.mul_mem_graded (hG ▸ ha) (hG ▸ hc)
        have hbd : b * d ∈ G.opposite.piece ((p - s) + (q - t)) := by
          rw [InternalGrading.mem_opposite_piece_iff] at hb hd ⊢
          rw [unop_mul, add_comm]; exact hG ▸ SetLike.mul_mem_graded (hG ▸ hd) (hG ▸ hb)
        convert G.tmul_mem_tensorProduct G.opposite hac hbd using 2; omega) hv) hu

/-- The unit `1 : A ⊗_R Aᵐᵒᵖ` lies in degree `0` of the tensor grading. -/
theorem env_one_mem_piece0 {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] :
    (1 : A ⊗[R] Aᵐᵒᵖ) ∈ (envelopeTensorGrading 𝒜).piece 0 := by
  let G := InternalGrading.ofDecomposition 𝒜
  rw [_root_.Algebra.TensorProduct.one_def, ← op_one]
  convert G.tmul_mem_tensorProduct G.opposite
    (InternalGrading.ofDecomposition_piece 𝒜 ▸ SetLike.one_mem_graded 𝒜)
    ((G.op_mem_opposite_piece_iff 0 1).mpr
      (InternalGrading.ofDecomposition_piece 𝒜 ▸ SetLike.one_mem_graded 𝒜)) using 2
  rw [zero_add]

/-- The degree-`0` enveloping differential vanishes on `1 : A ⊗_R Aᵐᵒᵖ`. -/
theorem env_one_diff_zero {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
    {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 dA) :
    envelopeDifferential 𝒜 dA 0 (1 : A ⊗[R] Aᵐᵒᵖ) = 0 := by
  rw [_root_.Algebra.TensorProduct.one_def, ← op_one, envelopeDifferential_tmul,
    hA.map_one_eq_zero, op_zero, _root_.TensorProduct.zero_tmul, _root_.TensorProduct.tmul_zero,
    smul_zero, add_zero]

theorem negOnePowCast_smul_eq_zsmul (R : Type w) [CommRing R] {M : Type uM}
    [AddCommGroup M] [Module R M] (n : ℤ) (x : M) :
    negOnePowCast R n • x = n.negOnePow • x := by
  rw [negOnePowCast_eq_intCast, Units.smul_def, Int.cast_smul_eq_zsmul]

end BimoduleHelpers

/-! ### Section 3: Idempotent Envelope Cells and Homological Smoothness -/

section EnvelopeIdemCarrierSection

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]

/-- Elements of `ι → A ⊗[R] Aᵐᵒᵖ` cut down on the right by a family of idempotents `idem`. -/
@[ext]
structure EnvelopeIdemCarrier {ι : Type uι} (idem : ι → A ⊗[R] Aᵐᵒᵖ) where
  /-- Component family in the enveloping algebra. -/
  val : ι → A ⊗[R] Aᵐᵒᵖ
  /-- Right absorption by the idempotent in each component. -/
  mul_idem : ∀ i, val i * idem i = val i

section EnvelopeIdemInstances

variable {ι : Type uι} {idem : ι → A ⊗[R] Aᵐᵒᵖ}

instance : Zero (EnvelopeIdemCarrier (R := R) (A := A) idem) := ⟨⟨0, fun _ => zero_mul _⟩⟩

instance : Add (EnvelopeIdemCarrier (R := R) (A := A) idem) :=
  ⟨fun f g => ⟨f.val + g.val, fun i => by simp [add_mul, f.mul_idem, g.mul_idem]⟩⟩

instance : Neg (EnvelopeIdemCarrier (R := R) (A := A) idem) :=
  ⟨fun f => ⟨-f.val, fun i => by simp [f.mul_idem]⟩⟩

instance : Sub (EnvelopeIdemCarrier (R := R) (A := A) idem) :=
  ⟨fun f g => ⟨f.val - g.val, fun i => by simp [sub_mul, f.mul_idem, g.mul_idem]⟩⟩

instance : SMul ℕ (EnvelopeIdemCarrier (R := R) (A := A) idem) :=
  ⟨fun c f => ⟨c • f.val, fun i => by rw [Pi.smul_apply, smul_mul_assoc, f.mul_idem]⟩⟩

instance : SMul ℤ (EnvelopeIdemCarrier (R := R) (A := A) idem) :=
  ⟨fun c f => ⟨c • f.val, fun i => by rw [Pi.smul_apply, smul_mul_assoc, f.mul_idem]⟩⟩

instance : SMul R (EnvelopeIdemCarrier (R := R) (A := A) idem) :=
  ⟨fun r f => ⟨r • f.val, fun i => by rw [Pi.smul_apply, smul_mul_assoc, f.mul_idem]⟩⟩

instance : SMul (A ⊗[R] Aᵐᵒᵖ) (EnvelopeIdemCarrier (R := R) (A := A) idem) :=
  ⟨fun u f => ⟨fun i => u * f.val i, fun i => by rw [mul_assoc, f.mul_idem]⟩⟩

instance : AddCommGroup (EnvelopeIdemCarrier (R := R) (A := A) idem) :=
  Function.Injective.addCommGroup EnvelopeIdemCarrier.val (fun _ _ h => EnvelopeIdemCarrier.ext h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module R (EnvelopeIdemCarrier (R := R) (A := A) idem) :=
  Function.Injective.module R ⟨⟨EnvelopeIdemCarrier.val, rfl⟩, fun _ _ => rfl⟩
    (fun _ _ h => EnvelopeIdemCarrier.ext h) (fun _ _ => rfl)

instance : Module (A ⊗[R] Aᵐᵒᵖ) (EnvelopeIdemCarrier (R := R) (A := A) idem) :=
  Function.Injective.module (A ⊗[R] Aᵐᵒᵖ) ⟨⟨EnvelopeIdemCarrier.val, rfl⟩, fun _ _ => rfl⟩
    (fun _ _ h => EnvelopeIdemCarrier.ext h) (fun _ _ => rfl)

instance : IsScalarTower R (A ⊗[R] Aᵐᵒᵖ) (EnvelopeIdemCarrier (R := R) (A := A) idem) :=
  ⟨fun _ _ _ => EnvelopeIdemCarrier.ext (funext fun _ => smul_mul_assoc _ _ _)⟩

instance : Module A (EnvelopeIdemCarrier (R := R) (A := A) idem) :=
  TauCeti.Algebra.TensorProduct.moduleLeft (k := R) (A := A) (B := Aᵐᵒᵖ) _

instance : Module Aᵐᵒᵖ (EnvelopeIdemCarrier (R := R) (A := A) idem) :=
  TauCeti.Algebra.TensorProduct.moduleRight (k := R) (A := A) (B := Aᵐᵒᵖ) _

instance : IsScalarTower R A (EnvelopeIdemCarrier (R := R) (A := A) idem) :=
  TauCeti.Algebra.TensorProduct.moduleLeftIsScalarTower (k := R) (A := A) (B := Aᵐᵒᵖ) _

instance : IsScalarTower R Aᵐᵒᵖ (EnvelopeIdemCarrier (R := R) (A := A) idem) :=
  TauCeti.Algebra.TensorProduct.moduleRightIsScalarTower (k := R) (A := A) (B := Aᵐᵒᵖ) _

instance : SMulCommClass A Aᵐᵒᵖ (EnvelopeIdemCarrier (R := R) (A := A) idem) :=
  TauCeti.Algebra.TensorProduct.moduleSMulCommClass (k := R) (A := A) (B := Aᵐᵒᵖ) _

@[simp] theorem EnvelopeIdemCarrier.val_zero (i : ι) :
    (0 : EnvelopeIdemCarrier (R := R) (A := A) idem).val i = 0 := (rfl)

@[simp] theorem EnvelopeIdemCarrier.val_add (f g : EnvelopeIdemCarrier (R := R) (A := A) idem)
    (i : ι) : (f + g).val i = f.val i + g.val i := (rfl)

@[simp] theorem EnvelopeIdemCarrier.val_smul_left (a : A)
    (f : EnvelopeIdemCarrier (R := R) (A := A) idem) (i : ι) :
    (a • f).val i = (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * f.val i := (rfl)

@[simp] theorem EnvelopeIdemCarrier.val_smul_right (b : Aᵐᵒᵖ)
    (f : EnvelopeIdemCarrier (R := R) (A := A) idem) (i : ι) :
    (b • f).val i = ((1 : A) ⊗ₜ[R] b) * f.val i := (rfl)

/-- Embed an enveloping algebra element into the `j`-th summand of `EnvelopeIdemCarrier idem`. -/
def idemBasis [DecidableEq ι] (idem : ι → A ⊗[R] Aᵐᵒᵖ) (hidem : ∀ i, IsIdempotentElem (idem i))
    (j : ι) (x : A ⊗[R] Aᵐᵒᵖ) : EnvelopeIdemCarrier (R := R) (A := A) idem :=
  ⟨fun i => if i = j then x * idem j else 0, fun i => by
    by_cases hij : i = j <;> simp [hij, mul_assoc, (hidem j).eq]⟩

@[simp] theorem idemBasis_val [DecidableEq ι] (idem : ι → A ⊗[R] Aᵐᵒᵖ)
    (hidem : ∀ i, IsIdempotentElem (idem i)) (j : ι) (x : A ⊗[R] Aᵐᵒᵖ) (i : ι) :
    (idemBasis idem hidem j x).val i = if i = j then x * idem j else 0 := (rfl)

end EnvelopeIdemInstances
end EnvelopeIdemCarrierSection

section IdemCells

open TauCeti

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A}

private noncomputable def idemPiece {ι : Type uι} (idem : ι → A ⊗[R] Aᵐᵒᵖ) (p : ℤ) :
    Submodule R (EnvelopeIdemCarrier (R := R) (A := A) idem) where
  carrier := { f | ∀ i, f.val i ∈ ((InternalGrading.ofDecomposition 𝒜).tensorProduct
    (InternalGrading.ofDecomposition 𝒜).opposite).piece p }
  zero_mem' _ := Submodule.zero_mem _
  add_mem' hf hg i := Submodule.add_mem _ (hf i) (hg i)
  smul_mem' r _ hf i := Submodule.smul_mem _ r (hf i)

private lemma mem_idemPiece_iff {ι : Type uι} (idem : ι → A ⊗[R] Aᵐᵒᵖ) {p : ℤ}
    {f : EnvelopeIdemCarrier (R := R) (A := A) idem} :
    f ∈ idemPiece (𝒜 :=
      𝒜) idem p ↔ ∀ i, f.val i ∈ ((InternalGrading.ofDecomposition 𝒜).tensorProduct
      (InternalGrading.ofDecomposition 𝒜).opposite).piece p := Iff.rfl

private instance idemPiece_gradedSMul_left {ι : Type uι} (idem : ι → A ⊗[R] Aᵐᵒᵖ) :
    SetLike.GradedSMul 𝒜 (idemPiece (R := R) (A := A) (𝒜 := 𝒜) idem) where
  smul_mem {p _ a f} ha hf i := by
    rw [vadd_eq_add, EnvelopeIdemCarrier.val_smul_left]
    let G := InternalGrading.ofDecomposition 𝒜
    have h1 := G.tmul_mem_tensorProduct G.opposite (InternalGrading.ofDecomposition_piece 𝒜 ▸ ha)
      ((G.op_mem_opposite_piece_iff 0 1).mpr
        (by rw [InternalGrading.ofDecomposition_piece]; exact SetLike.one_mem_graded 𝒜))
    rw [op_one, add_zero] at h1
    simpa only [add_zero] using envPiece_mul_mem G
      (InternalGrading.ofDecomposition_piece 𝒜) h1 ((mem_idemPiece_iff idem).mp hf i)

private instance idemPiece_gradedSMul_right {ι : Type uι} (idem : ι → A ⊗[R] Aᵐᵒᵖ) :
    SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece
      (idemPiece (R := R) (A := A) (𝒜 := 𝒜) idem) where
  smul_mem {p _ b f} hb hf i := by
    rw [vadd_eq_add, EnvelopeIdemCarrier.val_smul_right]
    let G := InternalGrading.ofDecomposition 𝒜
    have h1' : (1 : A) ∈ G.piece 0 := by
      rw [InternalGrading.ofDecomposition_piece]; exact SetLike.one_mem_graded 𝒜
    have h1 := G.tmul_mem_tensorProduct G.opposite h1' hb
    rw [zero_add] at h1
    simpa only [zero_add] using envPiece_mul_mem G
      (InternalGrading.ofDecomposition_piece 𝒜) h1 ((mem_idemPiece_iff idem).mp hf i)

private noncomputable def idemGrading {ι : Type uι} [Fintype ι] (idem : ι → A ⊗[R] Aᵐᵒᵖ)
    (hdeg : ∀ i, idem i ∈ ((InternalGrading.ofDecomposition 𝒜).tensorProduct
      (InternalGrading.ofDecomposition 𝒜).opposite).piece 0) :
    InternalGrading R (EnvelopeIdemCarrier (R := R) (A := A) idem) ℤ where
  piece := idemPiece (𝒜 := 𝒜) idem
  isInternal := by
    classical
    let G := InternalGrading.ofDecomposition 𝒜; let Ξ := G.tensorProduct G.opposite
    refine ⟨fun x y hxy => DirectSum.ext fun p => Subtype.ext <| EnvelopeIdemCarrier.ext <|
      funext fun i => ?_, fun f => ?_⟩
    · let π : (⨁ q : ℤ, idemPiece (𝒜 := 𝒜) idem q) →+ ⨁ q : ℤ, Ξ.piece q :=
        DirectSum.toAddMonoid fun q =>
          ⟨⟨fun x => DirectSum.of (fun q => Ξ.piece q) q
              ⟨x.1.val i, (mem_idemPiece_iff idem).mp x.2 i⟩,
            by simp only [Submodule.coe_zero, EnvelopeIdemCarrier.val_zero]; exact map_zero _⟩,
            fun _ _ => by rw [← map_add]; congr 1⟩
      have hcoe : ∀ z, DirectSum.coeAddMonoidHom Ξ.piece (π z) =
          (DirectSum.coeAddMonoidHom _ z).val i := fun z => by
        induction z using DirectSum.induction_on with
        | zero => simp | of _ _ => simp [π] | add _ _ a b => simp [map_add, a, b]
      have hx_eval : ∀ z, (π z p : A ⊗[R] Aᵐᵒᵖ) = (z p).1.val i := fun z => by
        induction z using DirectSum.induction_on with
        | zero => simp
        | of q x =>
          by_cases hqp : q = p
          · subst hqp; simp [π]
          · simp [π, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hqp)]
        | add _ _ a b => simp [map_add, a, b]
      have hπ := congrArg (fun z : ⨁ q, Ξ.piece q => (z p : A ⊗[R] Aᵐᵒᵖ))
        (Ξ.isInternal.injective (show DirectSum.coeAddMonoidHom Ξ.piece (π x) =
          DirectSum.coeAddMonoidHom Ξ.piece (π y) by rw [hcoe, hcoe, hxy]))
      rwa [hx_eval x, hx_eval y] at hπ
    · have hid : ∀ i p, (DirectSum.decompose Ξ.piece (f.val i) p : A ⊗[R] Aᵐᵒᵖ) * idem i =
          (DirectSum.decompose Ξ.piece (f.val i) p : A ⊗[R] Aᵐᵒᵖ) := fun i p => by
        have hR : TauCeti.LinearMap.IsHomogeneous
            (LinearMap.mulRight R (idem i)) Ξ.piece Ξ.piece 0 :=
          TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx => by
            simpa only [add_zero, LinearMap.mulRight_apply] using
              envPiece_mul_mem G (InternalGrading.ofDecomposition_piece 𝒜) hx (hdeg i)
        have hm := hR.map_decompose p (f.val i)
        rwa [LinearMap.mulRight_apply, LinearMap.mulRight_apply, add_zero, f.mul_idem i] at hm
      let S := Finset.univ.biUnion fun i => (DirectSum.decompose Ξ.piece (f.val i)).support
      refine ⟨∑ p ∈ S, DirectSum.of _ p
        ⟨⟨fun i => (DirectSum.decompose Ξ.piece (f.val i) p : _), fun i => hid i p⟩,
          fun i => SetLike.coe_mem _⟩, EnvelopeIdemCarrier.ext <| funext fun i => ?_⟩
      let ev : EnvelopeIdemCarrier idem →+ A ⊗[R] Aᵐᵒᵖ :=
        ⟨⟨fun z => z.val i, rfl⟩, fun _ _ => rfl⟩
      change ev _ = f.val i; rw [map_sum, map_sum]; simp_rw [DirectSum.coeAddMonoidHom_of]
      change (∑ p ∈ S, (DirectSum.decompose Ξ.piece (f.val i) p : A ⊗[R] Aᵐᵒᵖ)) = f.val i
      rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem _ (Finset.mem_univ i))
        (fun p _ hp => by rw [DFinsupp.notMem_support_iff.mp hp]; rfl)]
      exact DirectSum.sum_support_decompose Ξ.piece (f.val i)

private noncomputable def idemEnvDiff {ι : Type uι} (hA : IsDGAlgebra 𝒜 dA)
    (idem : ι → A ⊗[R] Aᵐᵒᵖ)
    (hdeg : ∀ i, idem i ∈ ((InternalGrading.ofDecomposition 𝒜).tensorProduct
      (InternalGrading.ofDecomposition 𝒜).opposite).piece 0)
    (hdiff : ∀ i, envelopeDifferential 𝒜 dA 0 (idem i) = 0) :
    EnvelopeIdemCarrier (R := R) (A := A) idem →ₗ[R] EnvelopeIdemCarrier (R := R) (A := A) idem :=
  ⟨⟨fun f => ⟨fun i => envelopeDifferential 𝒜 dA 0 (f.val i), fun i => by
    have hm := envelopeDifferential_mul_of_mem hA.toIsNonUnitalDGAlgebra 0 (hdeg i) (f.val i)
    rw [f.mul_idem i, hdiff i, mul_zero, add_zero, Int.add_zero] at hm; exact hm.symm⟩,
    fun _ _ => EnvelopeIdemCarrier.ext (funext fun i => map_add (envelopeDifferential 𝒜 dA 0) _ _)⟩,
    fun r _ => EnvelopeIdemCarrier.ext (funext fun i => map_smul (envelopeDifferential 𝒜 dA 0) r _)⟩

private lemma idemEnvIsDGBimodule {ι : Type uι} (hA : IsDGAlgebra 𝒜 dA) (idem : ι → A ⊗[R] Aᵐᵒᵖ)
    (hdeg : ∀ i, idem i ∈ ((InternalGrading.ofDecomposition 𝒜).tensorProduct
      (InternalGrading.ofDecomposition 𝒜).opposite).piece 0)
    (hdiff : ∀ i, envelopeDifferential 𝒜 dA 0 (idem i) = 0)
    [DirectSum.Decomposition (idemPiece (R := R) (A := A) (𝒜 := 𝒜) idem)] :
    IsDGBimodule hA hA (idemPiece (R := R) (A := A) (𝒜 := 𝒜) idem)
      (idemEnvDiff hA idem hdeg hdiff) :=
  { isHomogeneous := TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hf i =>
      (isHomogeneous_envelopeDifferential (InternalGrading.ofDecomposition 𝒜)
        (InternalGrading.ofDecomposition_piece 𝒜)
        (TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx => by
          simpa [InternalGrading.ofDecomposition_piece] using hA.map_mem (by simpa using hx))
        0).map_mem ((mem_idemPiece_iff idem).mp hf i)
    sq_zero := fun f => EnvelopeIdemCarrier.ext (funext fun i =>
      envelopeDifferential_envelopeDifferential hA.toIsNonUnitalDGAlgebra 0 (f.val i))
    leibniz := fun {p a} ha f => EnvelopeIdemCarrier.ext (funext fun i => by
      change envelopeDifferential 𝒜 dA 0 ((a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * f.val i) =
        (dA a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * f.val i +
          (p.negOnePow • ((a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • idemEnvDiff hA idem hdeg hdiff f)).val i
      rw [← op_one, envelopeDifferential_mul hA.toIsNonUnitalDGAlgebra 0]
      simp only [_root_.TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, coe_opLinearEquiv_symm, unop_one, hA.map_one_eq_zero, map_zero,
        _root_.TensorProduct.tmul_zero, zero_mul, smul_zero, add_zero,
        InternalGrading.koszulTwist_ofDecomposition_apply_of_mem 𝒜 ha 1, one_mul,
        Units.smul_def, ← _root_.TensorProduct.smul_tmul', smul_mul_assoc, op_one]
      rw [Int.cast_smul_eq_zsmul R]; rfl)
    leibniz_right := fun {q f} hf b => EnvelopeIdemCarrier.ext (funext fun i => by
      change envelopeDifferential 𝒜 dA 0 (((1 : A) ⊗ₜ[R] op b) * f.val i) =
        ((1 : A) ⊗ₜ[R] op b) * envelopeDifferential 𝒜 dA 0 (f.val i) +
          (q.negOnePow • (((1 : A) ⊗ₜ[R] op (dA b)) • f)).val i
      rw [envelopeDifferential_mul_of_mem hA.toIsNonUnitalDGAlgebra 0
          ((mem_idemPiece_iff idem).mp hf i),
        _root_.TensorProduct.map_tmul, envelopeDifferential_tmul, hA.map_one_eq_zero,
        _root_.TensorProduct.zero_tmul, InternalGrading.koszulTwist_ofDecomposition_one,
        zero_add, LinearMap.id_apply, zero_add, add_comm,
        ← negOnePow_smul_eq_negOnePowCast_smul (R := R), smul_mul_assoc]
      simp only [Units.smul_def]; rfl) }

/-- Construct the degree-`0` projective DG bimodule cell cut down by an idempotent family
`idem` of degree-`0` enveloping cycles. -/
def idemCellZero {ι : Type uι} [Fintype ι]
    (hA : IsDGAlgebra 𝒜 dA) (idem : ι → A ⊗[R] Aᵐᵒᵖ)
    (hdeg : ∀ i, idem i ∈ ((InternalGrading.ofDecomposition 𝒜).tensorProduct
      (InternalGrading.ofDecomposition 𝒜).opposite).piece 0)
    (hdiff : ∀ i, envelopeDifferential 𝒜 dA 0 (idem i) = 0) :
    DGBimoduleCat.{uR, uA, uA, max uA uι} hA hA :=
  let _ : DirectSum.Decomposition (idemPiece (R := R) (A := A) (𝒜 := 𝒜) idem) :=
    (idemGrading (𝒜 := 𝒜) idem hdeg).isInternal.chooseDecomposition
  DGBimoduleCat.of (idemEnvIsDGBimodule hA idem hdeg hdiff)

/-- Canonical right-linear identification of `idemCellZero` with `EnvelopeIdemCarrier idem`. -/
def idemCellZeroEquiv {ι : Type uι} [Fintype ι]
    (hA : IsDGAlgebra 𝒜 dA) (idem : ι → A ⊗[R] Aᵐᵒᵖ)
    (hdeg : ∀ i, idem i ∈ ((InternalGrading.ofDecomposition 𝒜).tensorProduct
      (InternalGrading.ofDecomposition 𝒜).opposite).piece 0)
    (hdiff : ∀ i, envelopeDifferential 𝒜 dA 0 (idem i) = 0) :
    idemCellZero hA idem hdeg hdiff ≃ₗ[Aᵐᵒᵖ] EnvelopeIdemCarrier (R := R) (A := A) idem :=
  LinearEquiv.refl Aᵐᵒᵖ _

@[simp] theorem idemCellZeroEquiv_smul_left {ι : Type uι} [Fintype ι]
    (hA : IsDGAlgebra 𝒜 dA) (idem : ι → A ⊗[R] Aᵐᵒᵖ)
    (hdeg : ∀ i, idem i ∈ ((InternalGrading.ofDecomposition 𝒜).tensorProduct
      (InternalGrading.ofDecomposition 𝒜).opposite).piece 0)
    (hdiff : ∀ i, envelopeDifferential 𝒜 dA 0 (idem i) = 0)
    (a : A) (x : idemCellZero hA idem hdeg hdiff) :
    idemCellZeroEquiv hA idem hdeg hdiff (a • x) =
      a • idemCellZeroEquiv hA idem hdeg hdiff x := (rfl)

theorem idemCellZeroEquiv_mem_grading_iff {ι : Type uι} [Fintype ι]
    (hA : IsDGAlgebra 𝒜 dA) (idem : ι → A ⊗[R] Aᵐᵒᵖ)
    (hdeg : ∀ i, idem i ∈ ((InternalGrading.ofDecomposition 𝒜).tensorProduct
      (InternalGrading.ofDecomposition 𝒜).opposite).piece 0)
    (hdiff : ∀ i, envelopeDifferential 𝒜 dA 0 (idem i) = 0)
    (p : ℤ) (x : idemCellZero hA idem hdeg hdiff) :
    x ∈ (idemCellZero hA idem hdeg hdiff).grading p ↔
      ∀ i, (idemCellZeroEquiv hA idem hdeg hdiff x).val i ∈
        ((InternalGrading.ofDecomposition 𝒜).tensorProduct
          (InternalGrading.ofDecomposition 𝒜).opposite).piece p := (Iff.rfl)

@[simp] theorem idemCellZeroEquiv_differential {ι : Type uι} [Fintype ι]
    (hA : IsDGAlgebra 𝒜 dA) (idem : ι → A ⊗[R] Aᵐᵒᵖ)
    (hdeg : ∀ i, idem i ∈ ((InternalGrading.ofDecomposition 𝒜).tensorProduct
      (InternalGrading.ofDecomposition 𝒜).opposite).piece 0)
    (hdiff : ∀ i, envelopeDifferential 𝒜 dA 0 (idem i) = 0)
    (x : idemCellZero hA idem hdeg hdiff) (i : ι) :
    (idemCellZeroEquiv hA idem hdeg hdiff
        ((idemCellZero hA idem hdeg hdiff).differential x)).val i =
      envelopeDifferential 𝒜 dA 0 ((idemCellZeroEquiv hA idem hdeg hdiff x).val i) := (rfl)

/-- The canonical free rank-1 DG `A`-bimodule `A ⊗_R Aᵐᵒᵖ` with differential
`TauCeti.envelopeDifferential 𝒜 dA 0` and outer actions
`(a, op b) • (x ⊗ op y) = (a * x) ⊗ op (y * b)`. -/
def freeEnvelopeBimodule (hA : IsDGAlgebra 𝒜 dA) :
    DGBimoduleCat.{uR, uA, uA, uA} hA hA :=
  idemCellZero hA (fun _ : PUnit.{uA + 1} => (1 : A ⊗[R] Aᵐᵒᵖ))
    (fun _ => env_one_mem_piece0 𝒜) (fun _ => env_one_diff_zero hA)

/-- Canonical `R`-linear identification of `freeEnvelopeBimodule hA` with `A ⊗_R Aᵐᵒᵖ`. -/
def freeEnvelopeEquiv (hA : IsDGAlgebra 𝒜 dA) :
    freeEnvelopeBimodule hA ≃ₗ[R] A ⊗[R] Aᵐᵒᵖ where
  toFun x := (idemCellZeroEquiv hA _ _ _ x).val PUnit.unit
  invFun u := (idemCellZeroEquiv hA _ _ _).symm ⟨fun _ => u, fun _ => mul_one _⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] theorem freeEnvelopeEquiv_smul_left (hA : IsDGAlgebra 𝒜 dA)
    (a : A) (x : freeEnvelopeBimodule hA) :
    freeEnvelopeEquiv hA (a • x) = (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * freeEnvelopeEquiv hA x := (rfl)

@[simp] theorem freeEnvelopeEquiv_smul_right (hA : IsDGAlgebra 𝒜 dA)
    (b : Aᵐᵒᵖ) (x : freeEnvelopeBimodule hA) :
    freeEnvelopeEquiv hA (b • x) = ((1 : A) ⊗ₜ[R] b) * freeEnvelopeEquiv hA x := (rfl)

@[simp] theorem freeEnvelopeEquiv_mem_grading_iff (hA : IsDGAlgebra 𝒜 dA)
    (p : ℤ) (x : freeEnvelopeBimodule hA) :
    x ∈ (freeEnvelopeBimodule hA).grading p ↔
      freeEnvelopeEquiv hA x ∈ ((InternalGrading.ofDecomposition 𝒜).tensorProduct
        (InternalGrading.ofDecomposition 𝒜).opposite).piece p :=
  ⟨fun h => h PUnit.unit, fun h _ => h⟩

@[simp] theorem freeEnvelopeEquiv_differential (hA : IsDGAlgebra 𝒜 dA)
    (x : freeEnvelopeBimodule hA) :
    freeEnvelopeEquiv hA ((freeEnvelopeBimodule hA).differential x) =
      envelopeDifferential 𝒜 dA 0 (freeEnvelopeEquiv hA x) := (rfl)

/-- A DG `(A, A)`-bimodule is a **finite projective envelope cell** if it is a finite direct
summand in `DGBimoduleCat hA hA` of shifted copies of `freeEnvelopeBimodule hA`. -/
@[expose]
def IsFiniteProjectiveEnvelopeCell (hA : TauCeti.IsDGAlgebra 𝒜 dA)
    (M : TauCeti.DGBimoduleCat.{uR, uA, uA, uA} hA hA) : Prop :=
  ∃ (n : ℕ) (s : Fin n → ℤ)
    (p : ∀ j : Fin n, M ⟶ (freeEnvelopeBimodule hA).shift (s j))
    (ι : ∀ j : Fin n, (freeEnvelopeBimodule hA).shift (s j) ⟶ M),
    (∑ j : Fin n, p j ≫ ι j) = 𝟙 M

/-- A DG algebra `A` over `R` is **homologically smooth** (`IsHomologicallySmoothDGA`) if its
regular diagonal bimodule admits a quasi-isomorphic DG bimodule resolution `P` equipped with a
finite-length cell filtration whose graded pieces are finite projective envelope cells. -/
@[expose]
def IsHomologicallySmoothDGA (hA : TauCeti.IsDGAlgebra 𝒜 dA) : Prop :=
  ∃ (P : TauCeti.DGBimoduleCat.{uR, uA, uA, uA} hA hA)
    (ε : P ⟶ TauCeti.DGBimoduleCat.of hA.isDGBimodule)
    (m : ℕ) (F : Fin (m + 1) → TauCeti.DGBimoduleCat.{uR, uA, uA, uA} hA hA)
    (Q : Fin m → TauCeti.DGBimoduleCat.{uR, uA, uA, uA} hA hA)
    (ι : ∀ i : Fin m, F i.castSucc ⟶ F i.succ)
    (π : ∀ i : Fin m, F i.succ ⟶ Q i),
    TauCeti.DGRightModuleCat.IsQuasiIso
        (TauCeti.DGBimoduleCat.forgetToRightModuleCat.map ε) ∧
      Nonempty (F ⟨m, Nat.lt_succ_self m⟩ ≅ P) ∧
      IsFiniteProjectiveEnvelopeCell hA (F ⟨0, Nat.zero_lt_succ m⟩) ∧
      (∀ i : Fin m, IsFiniteProjectiveEnvelopeCell hA (Q i)) ∧
      (∀ i : Fin m, Function.Injective (ι i) ∧ Function.Surjective (π i) ∧
        LinearMap.range (ι i).val.toLinearMap = LinearMap.ker (π i).val.toLinearMap)

/-- Transport `IsFiniteProjectiveEnvelopeCell` along a DG bimodule isomorphism. -/
theorem isFiniteProjectiveEnvelopeCell_of_iso {hA : IsDGAlgebra 𝒜 dA}
    {M N : DGBimoduleCat.{uR, uA, uA, uA} hA hA} (e : M ≅ N)
    (hN : IsFiniteProjectiveEnvelopeCell hA N) : IsFiniteProjectiveEnvelopeCell hA M := by
  rcases hN with ⟨n, s, p, ι, hsum⟩
  refine ⟨n, s, fun j => e.hom ≫ p j, fun j => ι j ≫ e.inv, ?_⟩
  have h1 : (∑ j : Fin n, (e.hom ≫ p j) ≫ (ι j ≫ e.inv)) =
      e.hom ≫ (∑ j : Fin n, p j ≫ ι j) ≫ e.inv := by
    simp_rw [Category.assoc]; rw [← Preadditive.comp_sum]; simp_rw [← Category.assoc]
    rw [← Preadditive.sum_comp, Category.assoc]
  rw [h1, hsum, Category.id_comp, e.hom_inv_id]

/-- Evaluate a finite sum of DG bimodule morphisms pointwise. -/
theorem dgBimoduleCat_sum_apply {B : Type uB} [Ring B] [Algebra R B]
    {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ] {dB : B →ₗ[R] B}
    {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    {M N : DGBimoduleCat.{uR, uA, uB, uM} hA hB} {ι : Type uι}
    (s : Finset ι) (f : ι → (M ⟶ N)) (x : M) :
    (∑ j ∈ s, f j) x = ∑ j ∈ s, f j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [DGBimoduleCat.zero_apply]
  | @insert a s ha ih => simp [Finset.sum_insert ha, DGBimoduleCat.add_apply, ih]

end IdemCells

section IdemProjIncl

open TauCeti

variable {R : Type uR} {A : Type (max uA uι)} {ι : Type uι}
  [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
  {dA : A →ₗ[R] A} [Fintype ι]

/-- Project an idempotent-cell bimodule onto the `j`-th copy of `freeEnvelopeBimodule hA`. -/
def idemProj (hA : IsDGAlgebra 𝒜 dA) (idem : ι → A ⊗[R] Aᵐᵒᵖ)
    (hdeg : ∀ i, idem i ∈ ((InternalGrading.ofDecomposition 𝒜).tensorProduct
      (InternalGrading.ofDecomposition 𝒜).opposite).piece 0)
    (hdiff : ∀ i, envelopeDifferential 𝒜 dA 0 (idem i) = 0) (j : ι) :
    idemCellZero hA idem hdeg hdiff ⟶ freeEnvelopeBimodule hA :=
  let _ : DirectSum.Decomposition (idemPiece (R := R) (A := A) (𝒜 := 𝒜) idem) :=
    (idemGrading (𝒜 := 𝒜) idem hdeg).isInternal.chooseDecomposition
  let _ : DirectSum.Decomposition (idemPiece (R := R) (A := A) (𝒜 := 𝒜)
      (fun _ : PUnit.{(max uA uι) + 1} => (1 : A ⊗[R] Aᵐᵒᵖ))) :=
    (idemGrading (𝒜 := 𝒜) _ (fun _ => env_one_mem_piece0 𝒜)).isInternal.chooseDecomposition
  let f₀ : idemCellZero hA idem hdeg hdiff →ₗ[Aᵐᵒᵖ] freeEnvelopeBimodule hA :=
    { toFun := fun f => (freeEnvelopeEquiv hA).symm ((idemCellZeroEquiv hA idem hdeg hdiff f).val j)
      map_add' := fun _ _ => by simp [map_add]
      map_smul' := fun b f => (freeEnvelopeEquiv hA).injective (by
        simp [freeEnvelopeEquiv_smul_right, RingHom.id_apply]) }
  mkDGBimoduleHom (hM := (idemCellZero hA idem hdeg hdiff).isDGBimodule)
    (hN := (freeEnvelopeBimodule hA).isDGBimodule) f₀
    (fun _ f hf => by
      rw [freeEnvelopeEquiv_mem_grading_iff]; exact (idemCellZeroEquiv_mem_grading_iff ..).mp hf j)
    (fun f => (freeEnvelopeEquiv hA).injective (by simp [f₀]))
    (fun a f => (freeEnvelopeEquiv hA).injective (by simp [f₀]))

@[simp] theorem idemProj_apply (hA : IsDGAlgebra 𝒜 dA) (idem : ι → A ⊗[R] Aᵐᵒᵖ)
    (hdeg : ∀ i, idem i ∈ ((InternalGrading.ofDecomposition 𝒜).tensorProduct
      (InternalGrading.ofDecomposition 𝒜).opposite).piece 0)
    (hdiff : ∀ i, envelopeDifferential 𝒜 dA 0 (idem i) = 0) (j : ι)
    (f : idemCellZero hA idem hdeg hdiff) :
    freeEnvelopeEquiv hA (idemProj hA idem hdeg hdiff j f) =
      (idemCellZeroEquiv hA idem hdeg hdiff f).val j := (rfl)

/-- Include the `j`-th copy of `freeEnvelopeBimodule hA` into `idemCellZero`. -/
def idemIncl [DecidableEq ι] (hA : IsDGAlgebra 𝒜 dA)
    (idem : ι → A ⊗[R] Aᵐᵒᵖ) (hidem : ∀ i, IsIdempotentElem (idem i))
    (hdeg : ∀ i, idem i ∈ ((InternalGrading.ofDecomposition 𝒜).tensorProduct
      (InternalGrading.ofDecomposition 𝒜).opposite).piece 0)
    (hdiff : ∀ i, envelopeDifferential 𝒜 dA 0 (idem i) = 0) (j : ι) :
    freeEnvelopeBimodule hA ⟶ idemCellZero hA idem hdeg hdiff :=
  let _ : DirectSum.Decomposition (idemPiece (R := R) (A := A) (𝒜 := 𝒜) idem) :=
    (idemGrading (𝒜 := 𝒜) idem hdeg).isInternal.chooseDecomposition
  let _ : DirectSum.Decomposition (idemPiece (R := R) (A := A) (𝒜 := 𝒜)
      (fun _ : PUnit.{(max uA uι) + 1} => (1 : A ⊗[R] Aᵐᵒᵖ))) :=
    (idemGrading (𝒜 := 𝒜) _ (fun _ => env_one_mem_piece0 𝒜)).isInternal.chooseDecomposition
  let g₀ : freeEnvelopeBimodule hA →ₗ[Aᵐᵒᵖ] idemCellZero hA idem hdeg hdiff :=
    { toFun := fun g => (idemCellZeroEquiv hA idem hdeg hdiff).symm
        (idemBasis idem hidem j (freeEnvelopeEquiv hA g))
      map_add' := fun a b => (idemCellZeroEquiv hA idem hdeg hdiff).injective (by
        ext i; simp only [LinearEquiv.apply_symm_apply, map_add, EnvelopeIdemCarrier.val_add,
          idemBasis_val]
        split_ifs <;> simp [add_mul])
      map_smul' := fun b g => (idemCellZeroEquiv hA idem hdeg hdiff).injective (by
        ext i; simp only [LinearEquiv.apply_symm_apply, map_smul, RingHom.id_apply,
          EnvelopeIdemCarrier.val_smul_right, idemBasis_val, freeEnvelopeEquiv_smul_right]
        split_ifs <;> simp [mul_assoc]) }
  mkDGBimoduleHom (hM := (freeEnvelopeBimodule hA).isDGBimodule)
    (hN := (idemCellZero hA idem hdeg hdiff).isDGBimodule) g₀
    (fun _ g hg => (idemCellZeroEquiv_mem_grading_iff ..).mpr fun i => by
      dsimp [g₀]; rw [LinearEquiv.apply_symm_apply, idemBasis_val]
      split_ifs with hij
      · subst hij; simpa only [add_zero] using envPiece_mul_mem
          (InternalGrading.ofDecomposition 𝒜) (InternalGrading.ofDecomposition_piece 𝒜)
          ((freeEnvelopeEquiv_mem_grading_iff hA _ g).mp hg) (hdeg i)
      · exact Submodule.zero_mem _)
    (fun g => (idemCellZeroEquiv hA idem hdeg hdiff).injective (by
      ext i; dsimp [g₀]
      simp only [idemCellZeroEquiv_differential, freeEnvelopeEquiv_differential,
        LinearEquiv.apply_symm_apply, idemBasis_val]
      split_ifs with hij
      · subst hij; simp only [envelopeDifferential_mul_of_mem hA.toIsNonUnitalDGAlgebra 0
          (hdeg i), add_zero, hdiff i, mul_zero]
      · simp))
    (fun a g => (idemCellZeroEquiv hA idem hdeg hdiff).injective (by
      ext i; dsimp [g₀]
      simp only [idemCellZeroEquiv_smul_left, freeEnvelopeEquiv_smul_left,
        LinearEquiv.apply_symm_apply, EnvelopeIdemCarrier.val_smul_left, idemBasis_val]
      split_ifs <;> simp [mul_assoc]))

@[simp] theorem idemIncl_apply [DecidableEq ι] (hA : IsDGAlgebra 𝒜 dA)
    (idem : ι → A ⊗[R] Aᵐᵒᵖ) (hidem : ∀ i, IsIdempotentElem (idem i))
    (hdeg : ∀ i, idem i ∈ ((InternalGrading.ofDecomposition 𝒜).tensorProduct
      (InternalGrading.ofDecomposition 𝒜).opposite).piece 0)
    (hdiff : ∀ i, envelopeDifferential 𝒜 dA 0 (idem i) = 0) (j : ι)
    (g : freeEnvelopeBimodule hA) (i : ι) :
    (idemCellZeroEquiv hA idem hdeg hdiff (idemIncl hA idem hidem hdeg hdiff j g)).val i =
      if i = j then freeEnvelopeEquiv hA g * idem j else 0 := (rfl)

/-- Any cohomological shift of `idemCellZero` over a finite index set is a finite projective
envelope cell. -/
theorem idemCellZero_shift_isFiniteProjectiveEnvelopeCell
    (hA : IsDGAlgebra 𝒜 dA) (idem : ι → A ⊗[R] Aᵐᵒᵖ) (hidem : ∀ i, IsIdempotentElem (idem i))
    (hdeg : ∀ i, idem i ∈ ((InternalGrading.ofDecomposition 𝒜).tensorProduct
      (InternalGrading.ofDecomposition 𝒜).opposite).piece 0)
    (hdiff : ∀ i, envelopeDifferential 𝒜 dA 0 (idem i) = 0) (s : ℤ) :
    IsFiniteProjectiveEnvelopeCell hA ((idemCellZero hA idem hdeg hdiff).shift s) := by
  classical
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun _ => s,
    fun j => (DGBimoduleCat.shiftFunctor s).map (idemProj hA idem hdeg hdiff (e.symm j)),
    fun j => (DGBimoduleCat.shiftFunctor s).map (idemIncl hA idem hidem hdeg hdiff (e.symm j)),
    ?_⟩
  apply DGBimoduleCat.hom_ext; intro x
  rw [dgBimoduleCat_sum_apply, DGBimoduleCat.id_apply]
  apply (idemCellZeroEquiv hA idem hdeg hdiff).injective; apply EnvelopeIdemCarrier.ext; ext i
  have h1 : ∀ j : Fin (Fintype.card ι),
      (idemCellZeroEquiv hA idem hdeg hdiff
        (((DGBimoduleCat.shiftFunctor s).map (idemProj hA idem hdeg hdiff (e.symm j)) ≫
          (DGBimoduleCat.shiftFunctor s).map
            (idemIncl hA idem hidem hdeg hdiff (e.symm j))) x)).val i =
      if i = e.symm j then
        (idemCellZeroEquiv hA idem hdeg hdiff x).val (e.symm j) * idem (e.symm j)
      else 0 := fun j => by
    rw [DGBimoduleCat.comp_apply, DGBimoduleCat.shiftFunctor_map_apply,
      DGBimoduleCat.shiftFunctor_map_apply, idemIncl_apply, idemProj_apply]
  let ev : ((idemCellZero hA idem hdeg hdiff).shift s).carrier →+ A ⊗[R] Aᵐᵒᵖ :=
    ⟨⟨fun z => (idemCellZeroEquiv hA idem hdeg hdiff z).val i, rfl⟩, fun _ _ => rfl⟩
  change ev (∑ j : Fin (Fintype.card ι), _) = (idemCellZeroEquiv hA idem hdeg hdiff x).val i
  rw [map_sum]; simp_rw [show ∀ j, ev _ = _ from h1]
  rw [Equiv.sum_comp e.symm
    (fun j => if i = j then (idemCellZeroEquiv hA idem hdeg hdiff x).val j * idem j else 0)]
  simp [(idemCellZeroEquiv hA idem hdeg hdiff x).mul_idem i]

end IdemProjIncl

end PaperLib.DerivedPreprojective

end

end
