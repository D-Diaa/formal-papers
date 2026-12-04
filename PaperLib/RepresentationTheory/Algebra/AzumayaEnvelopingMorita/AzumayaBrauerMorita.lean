module

public import PaperLib.Algebra.BrauerGroup.AzumayaBrauer
public import PaperLib.RingTheory.Etale.Separable
public import PaperLib.RingTheory.Morita.Progenerator
public import TauCeti.Algebra.Subalgebra.Center

import PaperLib.RingTheory.TwoSidedIdeal.Isomorphism
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.Central.End
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Field
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.TwoSidedIdeal.Lattice
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import TauCeti.Algebra.CentralSimple.Bimodule
import TauCeti.Algebra.CentralSimple.Opposite
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.RingTheory.Morita.ModuleEnd

/-!
# Azumaya Algebras, Ideal Correspondence, Enveloping Morita Triviality, and Brauer Group

Structural theory of Azumaya and associative separable algebras over a commutative ring `R`,
proved under standard Lean axioms:

1. **Enveloping isomorphism, separability, and Auslander–Goldman ideal correspondence**:
   `envelopingAlgEquivEnd`, separability elements for Azumaya and commutative separable
   algebras, `Ideal R ≃o TwoSidedIdeal A`, and `IsSimpleRing A ↔ IsField R`.
2. **Morita triviality of `A ⊗[R] Aᵐᵒᵖ`**: `envelopingMoritaEquivalence`,
   `envelopingMoritaEquivalenceUniv`, and `azumayaAlgebra_oppositeTensor_moritaTrivial`.
3. **Auslander–Goldman Theorem 2.1**: any associative separable `R`-algebra `E` is Azumaya over
   `Subalgebra.center R E` and has a commutative separable center.
4. **Abelian Brauer group and concrete witnesses**: `CommGroup (AzumayaBrauerGroup R)`,
   `AzumayaBrauerGroup K ≃* BrauerGroup K`, `M₂(ℤ)`, `DualNumber ℤ`, `ℍ[ℝ]`, and
   `M₂(ℚ) × M₂(ℚ)`.

Double centralizers and commutant splitting for separable, Azumaya, and commutative separable
subalgebras are developed in the companion module `SeparableDoubleCentralizer`.
-/

public section

open scoped TensorProduct Quaternion
open MulOpposite

universe u v

namespace PaperLib.RepresentationTheory.AzumayaCartanCoxeter

/-! ### 1. Enveloping isomorphism, separability, and Auslander–Goldman ideal correspondence -/

section EnvelopingAndIdeals

/-- Canonical `R`-algebra isomorphism `A ⊗[R] Aᵐᵒᵖ ≃ₐ[R] Module.End R A`. -/
noncomputable def envelopingAlgEquivEnd (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    [IsAzumaya R A] : A ⊗[R] Aᵐᵒᵖ ≃ₐ[R] Module.End R A :=
  AlgEquiv.ofBijective (AlgHom.mulLeftRight R A) IsAzumaya.bij

/-- Definitional unfolding of `envelopingAlgEquivEnd`. -/
theorem envelopingAlgEquivEnd_def (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    [IsAzumaya R A] :
    envelopingAlgEquivEnd R A = AlgEquiv.ofBijective (AlgHom.mulLeftRight R A) IsAzumaya.bij := by
  unfold envelopingAlgEquivEnd; rfl

/-- Forward application of `envelopingAlgEquivEnd` equals `AlgHom.mulLeftRight`. -/
@[simp, grind =]
theorem envelopingAlgEquivEnd_apply (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    [IsAzumaya R A] (z : A ⊗[R] Aᵐᵒᵖ) :
    envelopingAlgEquivEnd R A z = AlgHom.mulLeftRight R A z := by
  unfold envelopingAlgEquivEnd; rfl

/-- Evaluating `AlgHom.mulLeftRight R A` on `(envelopingAlgEquivEnd R A).symm f` recovers `f`. -/
@[simp, grind =]
theorem envelopingAlgEquivEnd_symm_apply (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    [IsAzumaya R A] (f : Module.End R A) :
    AlgHom.mulLeftRight R A ((envelopingAlgEquivEnd R A).symm f) = f :=
  (envelopingAlgEquivEnd R A).apply_symm_apply f

/-- Pure-tensor evaluation of `envelopingAlgEquivEnd`. -/
@[grind =]
theorem envelopingAlgEquivEnd_tmul_apply (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    [IsAzumaya R A] (a : A) (b : Aᵐᵒᵖ) (x : A) :
    envelopingAlgEquivEnd R A (a ⊗ₜ[R] b) x = a * x * b.unop := by
  rw [envelopingAlgEquivEnd_apply, AlgHom.mulLeftRight_apply]

/-- Lifting `(Algebra.linearMap R A).comp ψ` across `envelopingAlgEquivEnd` intertwines left and
opposite-right multiplication by any `a : A`. -/
theorem envelopingAlgEquivEnd_symm_comp_comm {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [IsAzumaya R A] (ψ : A →ₗ[R] R) (a : A) :
    let e := (envelopingAlgEquivEnd R A).symm ((Algebra.linearMap R A).comp ψ)
    (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * e = ((1 : A) ⊗ₜ[R] op a) * e :=
  (envelopingAlgEquivEnd R A).injective <| LinearMap.ext fun x ↦ by
    simp only [map_mul, envelopingAlgEquivEnd_apply, mul_apply_eq_comp,
      AlgHom.mulLeftRight_apply, unop_one, mul_one, envelopingAlgEquivEnd_symm_apply,
      LinearMap.coe_comp, Function.comp_apply, Algebra.linearMap_apply, unop_op, one_mul]
    exact (Algebra.commutes (ψ x) a).symm

/-- Lifting `(Algebra.linearMap R A).comp ψ` with `ψ 1 = 1` across `envelopingAlgEquivEnd`
produces an enveloping separability element. -/
theorem separabilityElement_symm_comp (R A : Type*) [CommRing R] [Ring A]
    [Algebra R A] [IsAzumaya R A] {ψ : A →ₗ[R] R} (hψ : ψ 1 = 1) :
    let e := (envelopingAlgEquivEnd R A).symm ((Algebra.linearMap R A).comp ψ)
    AlgHom.mulLeftRight R A e 1 = 1 ∧
      ∀ a : A, (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * e = ((1 : A) ⊗ₜ[R] op a) * e :=
  ⟨by rw [envelopingAlgEquivEnd_symm_apply]; simp [hψ], envelopingAlgEquivEnd_symm_comp_comm ψ⟩

/-- Every Azumaya `R`-algebra admits an enveloping separability element in `A ⊗[R] Aᵐᵒᵖ`. -/
theorem isAssociativeSeparable_of_isAzumaya (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    [IsAzumaya R A] :
    ∃ e : A ⊗[R] Aᵐᵒᵖ, AlgHom.mulLeftRight R A e 1 = 1 ∧
      ∀ a : A, (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * e = ((1 : A) ⊗ₜ[R] op a) * e :=
  let ⟨_, hψ⟩ := Module.Projective.exists_linearMap_one_eq_one R A
  ⟨_, separabilityElement_symm_comp R A hψ⟩

/-- Every commutative separable `R`-algebra `S` admits an enveloping separability element. -/
theorem exists_separabilityElement_of_isSeparableAlgebra (R S : Type*) [CommSemiring R]
    [CommSemiring S] [Algebra R S] [Algebra.IsSeparableAlgebra R S] :
    ∃ e : S ⊗[R] Sᵐᵒᵖ, AlgHom.mulLeftRight R S e 1 = 1 ∧
      ∀ s : S, (s ⊗ₜ[R] (1 : Sᵐᵒᵖ)) * e = ((1 : S) ⊗ₜ[R] op s) * e := by
  let φ := Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[R] S) (AlgEquiv.toOpposite R S)
  let e₀ := Algebra.separabilityIdempotent R S
  have he₀ := (Algebra.isSeparabilityIdempotent_iff R e₀).mp
    (Algebra.isSeparabilityIdempotent_separabilityIdempotent R S)
  refine ⟨φ e₀, ?_, fun s ↦ by simpa [φ, map_mul] using congrArg φ (he₀.2 s)⟩
  have hmul (z : S ⊗[R] S) :
      AlgHom.mulLeftRight R S (φ z) 1 = Algebra.TensorProduct.lmul' R z := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [φ]
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  rw [hmul, he₀.1]

/-- Structural summary for an Azumaya `R`-algebra `A`: enveloping isomorphism, centrality,
faithfulness, Auslander–Goldman ideal correspondence, and `IsSimpleRing A ↔ IsField R`. -/
theorem isAzumayaAlgebra_envelopingEquivEnd_idealBij (R A : Type*) [CommRing R] [Ring A]
    [Algebra R A] [IsAzumaya R A] :
    Nonempty (A ⊗[R] Aᵐᵒᵖ ≃ₐ[R] Module.End R A) ∧ Algebra.IsCentral R A ∧
    Set.range (algebraMap R A) = (Subalgebra.center R A : Set A) ∧
    Function.Injective (algebraMap R A) ∧
    (∃ e : Ideal R ≃o TwoSidedIdeal A,
      (∀ (I : Ideal R) (x : A), x ∈ e I ↔ x ∈ I • (⊤ : Submodule R A)) ∧
      (∀ (J : TwoSidedIdeal A) (r : R), r ∈ e.symm J ↔ algebraMap R A r ∈ J)) ∧
    (IsSimpleRing A ↔ IsField R) :=
  ⟨⟨envelopingAlgEquivEnd R A⟩, IsAzumaya.isCentral R A, IsAzumaya.range_algebraMap_eq_center R A,
    IsAzumaya.algebraMap_injective R A,
    ⟨IsAzumaya.idealOrderIso R A, fun _ _ ↦ IsAzumaya.mem_idealOrderIso_apply_iff,
      fun _ _ ↦ IsAzumaya.mem_idealOrderIso_symm_apply_iff⟩, IsAzumaya.isSimpleRing_iff_isField⟩

end EnvelopingAndIdeals

/-! ### 2. Morita triviality of `A ⊗[R] Aᵐᵒᵖ` -/

section EnvelopingMorita

/-- Explicit `R`-Morita equivalence `MoritaEquivalence R (A ⊗[R] Aᵐᵒᵖ) R`. -/
noncomputable def envelopingMoritaEquivalence (R A : Type u) [CommRing R] [Ring A] [Algebra R A]
    [IsAzumaya R A] : MoritaEquivalence R (A ⊗[R] Aᵐᵒᵖ) R :=
  (MoritaEquivalence.ofAlgEquiv (envelopingAlgEquivEnd R A)).trans R
    ((MoritaEquivalence.moduleEnd R A).symm R)

/-- Unfolding characterization of `envelopingMoritaEquivalence`. -/
theorem envelopingMoritaEquivalence_def (R A : Type u) [CommRing R] [Ring A] [Algebra R A]
    [IsAzumaya R A] :
    envelopingMoritaEquivalence R A =
      (MoritaEquivalence.ofAlgEquiv (envelopingAlgEquivEnd R A)).trans R
        ((MoritaEquivalence.moduleEnd R A).symm R) := by
  unfold envelopingMoritaEquivalence; rfl

/-- Universe-polymorphic explicit `R`-Morita equivalence `MoritaEquivalence R (A ⊗[R] Aᵐᵒᵖ) R`. -/
noncomputable def envelopingMoritaEquivalenceUniv (R : Type u) [CommRing R] (A : Type v) [Ring A]
    [Algebra R A] [IsAzumaya R A] : MoritaEquivalence R (A ⊗[R] Aᵐᵒᵖ) R :=
  MoritaEquivalence.ofProgeneratorEndOp <|
    ((Algebra.TensorProduct.comm R A Aᵐᵒᵖ).trans (Algebra.TensorProduct.congr
      (.refl : Aᵐᵒᵖ ≃ₐ[R] Aᵐᵒᵖ) (AlgEquiv.opOp R A))).trans
      ((Algebra.TensorProduct.opAlgEquiv R R A Aᵐᵒᵖ).trans
        (AlgEquiv.op (envelopingAlgEquivEnd R A)))

/-- Definitional unfolding of `envelopingMoritaEquivalenceUniv`. -/
theorem envelopingMoritaEquivalenceUniv_def (R : Type u) [CommRing R] (A : Type v) [Ring A]
    [Algebra R A] [IsAzumaya R A] :
    envelopingMoritaEquivalenceUniv R A =
      MoritaEquivalence.ofProgeneratorEndOp
        (((Algebra.TensorProduct.comm R A Aᵐᵒᵖ).trans (Algebra.TensorProduct.congr
          (.refl : Aᵐᵒᵖ ≃ₐ[R] Aᵐᵒᵖ) (AlgEquiv.opOp R A))).trans
          ((Algebra.TensorProduct.opAlgEquiv R R A Aᵐᵒᵖ).trans
            (AlgEquiv.op (envelopingAlgEquivEnd R A)))) := by
  unfold envelopingMoritaEquivalenceUniv; rfl

/-- Universe-polymorphic unbundled Morita triviality: `IsMoritaEquivalent R (A ⊗[R] Aᵐᵒᵖ) R`. -/
theorem isMoritaEquivalent_enveloping_base (R : Type u) [CommRing R] (A : Type v) [Ring A]
    [Algebra R A] [IsAzumaya R A] : IsMoritaEquivalent R (A ⊗[R] Aᵐᵒᵖ) R :=
  ⟨⟨envelopingMoritaEquivalenceUniv R A⟩⟩

/-- Bundled Azumaya Brauer equivalence `B ⊗[R] B.op ~_Az R`. -/
theorem isAzumayaBrauerEquivalent_tensorProduct_op (R : Type u) [CommRing R]
    (B : AzumayaAlg.{u, u} R) :
    IsAzumayaBrauerEquivalent (AzumayaAlg.tensorProduct B B.op) (AzumayaAlg.base R) :=
  (IsAzumayaBrauerEquivalent.of_algEquiv (A := AzumayaAlg.tensorProduct B B.op)
    (B := AzumayaAlg.tensorProduct B.op B) (Algebra.TensorProduct.comm R B B.op)).trans
    (IsAzumayaBrauerEquivalent.op_tensorProduct_self B)

/-- Morita triviality of `A ⊗[R] Aᵐᵒᵖ` in unbundled and bundled Azumaya Brauer form. -/
theorem azumayaAlgebra_oppositeTensor_moritaTrivial (R : Type u) [CommRing R] (A : Type v)
    [Ring A] [Algebra R A] [IsAzumaya R A] (B : AzumayaAlg.{u, u} R) :
    IsMoritaEquivalent R (A ⊗[R] Aᵐᵒᵖ) R ∧ Nonempty (MoritaEquivalence R (A ⊗[R] Aᵐᵒᵖ) R) ∧
    IsAzumayaBrauerEquivalent (AzumayaAlg.tensorProduct B B.op) (AzumayaAlg.base R) :=
  ⟨isMoritaEquivalent_enveloping_base R A, ⟨envelopingMoritaEquivalenceUniv R A⟩,
    isAzumayaBrauerEquivalent_tensorProduct_op R B⟩

end EnvelopingMorita

/-! ### 3. Auslander–Goldman Theorem 2.1 -/

section AuslanderGoldmanCenter

private lemma mulLeftRight_tmul_one_mul {R E : Type*} [CommSemiring R] [Semiring E] [Algebra R E]
    (a : E) (z : E ⊗[R] Eᵐᵒᵖ) (x : E) :
    AlgHom.mulLeftRight R E ((a ⊗ₜ[R] (1 : Eᵐᵒᵖ)) * z) x = a * AlgHom.mulLeftRight R E z x := by
  rw [map_mul, mul_apply_eq_comp, AlgHom.mulLeftRight_apply, unop_one, mul_one]

private lemma mulLeftRight_mem_center_of_sep {R E : Type*} [CommSemiring R] [Semiring E]
    [Algebra R E] {e : E ⊗[R] Eᵐᵒᵖ}
    (he₂ : ∀ a : E, (a ⊗ₜ[R] (1 : Eᵐᵒᵖ)) * e = ((1 : E) ⊗ₜ[R] op a) * e) (x : E) :
    AlgHom.mulLeftRight R E e x ∈ Subalgebra.center R E :=
  Subalgebra.mem_center_iff.mpr fun a ↦ by
    rw [← mulLeftRight_tmul_one_mul, he₂ a, map_mul, mul_apply_eq_comp, AlgHom.mulLeftRight_apply,
      unop_op, one_mul]

private lemma mulLeftRight_eq_self_of_mem_center {R E : Type*} [CommSemiring R] [Semiring E]
    [Algebra R E] {e : E ⊗[R] Eᵐᵒᵖ} (he₁ : AlgHom.mulLeftRight R E e 1 = 1) {z : E}
    (hz : z ∈ Subalgebra.center R E) : AlgHom.mulLeftRight R E e z = z := by
  have hmul (w : E ⊗[R] Eᵐᵒᵖ) :
      AlgHom.mulLeftRight R E w (z * 1) = z * AlgHom.mulLeftRight R E w 1 := by
    induction w using TensorProduct.inductionOn with
    | tmul u _ => simp only [AlgHom.mulLeftRight_apply]; rw [← mul_assoc u z 1,
        Subalgebra.mem_center_iff.mp hz u, mul_assoc z u 1, mul_assoc z]
    | add _ _ h₁ h₂ => simp only [mul_one] at h₁ h₂; simp [mul_add, h₁, h₂]
  simpa [he₁] using hmul e

/-- Canonical ring homomorphism `E ⊗[R] Eᵐᵒᵖ →+* E ⊗[Z] Eᵐᵒᵖ` induced by an algebra scalar tower
`IsScalarTower R Z E`. -/
@[expose] noncomputable def envelopingScalarBaseChange (R Z E : Type*) [CommRing R] [CommRing Z]
    [Ring E] [Algebra R Z] [Algebra R E] [Algebra Z E] [IsScalarTower R Z E] :
    E ⊗[R] Eᵐᵒᵖ →+* E ⊗[Z] Eᵐᵒᵖ :=
  let f : E ⊗[R] Eᵐᵒᵖ →ₗ[R] E ⊗[Z] Eᵐᵒᵖ := TensorProduct.lift
    { toFun := fun a ↦
        { toFun := fun b ↦ a ⊗ₜ[Z] b, map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _
          map_smul' := fun r b ↦ by
            have hrb : r • b = algebraMap R Z r • b := unop_injective <| by
              rw [unop_smul, unop_smul, Algebra.smul_def, Algebra.smul_def,
                IsScalarTower.algebraMap_apply R Z E r]
            rw [RingHom.id_apply, hrb, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
              algebraMap_smul, ← TensorProduct.smul_tmul'] }
      map_add' := fun _ _ ↦ by ext; simp [TensorProduct.add_tmul]
      map_smul' := fun _ _ ↦ by ext; simp [TensorProduct.smul_tmul'] }
  { toFun := f, map_zero' := map_zero f, map_add' := map_add f
    map_one' := by change f (1 ⊗ₜ[R] 1) = 1; simp [f, Algebra.TensorProduct.one_def]
    map_mul' := fun x y ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul a₁ b₁ => induction y using TensorProduct.inductionOn with
        | tmul a₂ b₂ =>
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          change f ((a₁ * a₂) ⊗ₜ[R] (b₁ * b₂)) = f (a₁ ⊗ₜ[R] b₁) * f (a₂ ⊗ₜ[R] b₂)
          simp [f, Algebra.TensorProduct.tmul_mul_tmul]
        | add _ _ h₁ h₂ => simp only [mul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | add _ _ h₁ h₂ => simp only [add_mul, map_add] at h₁ h₂ ⊢; rw [h₁, h₂] }

/-- Evaluation of `envelopingScalarBaseChange` on pure tensors. -/
@[simp, grind =]
theorem envelopingScalarBaseChange_tmul (R Z E : Type*) [CommRing R] [CommRing Z] [Ring E]
    [Algebra R Z] [Algebra R E] [Algebra Z E] [IsScalarTower R Z E] (a : E) (b : Eᵐᵒᵖ) :
    envelopingScalarBaseChange R Z E (a ⊗ₜ[R] b) = a ⊗ₜ[Z] b := by
  unfold envelopingScalarBaseChange; simp

/-- The canonical scalar base-change map `E ⊗[R] Eᵐᵒᵖ →+* E ⊗[Z] Eᵐᵒᵖ` is surjective. -/
theorem envelopingScalarBaseChange_surjective (R Z E : Type*) [CommRing R] [CommRing Z] [Ring E]
    [Algebra R Z] [Algebra R E] [Algebra Z E] [IsScalarTower R Z E] :
    Function.Surjective (envelopingScalarBaseChange R Z E) := fun y ↦ by
  induction y using TensorProduct.inductionOn with
  | tmul a b => exact ⟨a ⊗ₜ[R] b, envelopingScalarBaseChange_tmul R Z E a b⟩
  | add _ _ hx hy => obtain ⟨x', rfl⟩ := hx; obtain ⟨y', rfl⟩ := hy; exact ⟨x' + y', map_add _ _ _⟩

/-- Image of an enveloping separability element under `envelopingScalarBaseChange R Z E` is an
enveloping separability element over `Z`. -/
theorem separabilityElement_envelopingScalarBaseChange {R Z E : Type*} [CommRing R] [CommRing Z]
    [Ring E] [Algebra R Z] [Algebra R E] [Algebra Z E] [IsScalarTower R Z E]
    (e : E ⊗[R] Eᵐᵒᵖ) (he₁ : AlgHom.mulLeftRight R E e 1 = 1)
    (he₂ : ∀ a : E, (a ⊗ₜ[R] (1 : Eᵐᵒᵖ)) * e = ((1 : E) ⊗ₜ[R] op a) * e) :
    let eZ := envelopingScalarBaseChange R Z E e
    AlgHom.mulLeftRight Z E eZ 1 = 1 ∧
      ∀ a : E, (a ⊗ₜ[Z] (1 : Eᵐᵒᵖ)) * eZ = ((1 : E) ⊗ₜ[Z] op a) * eZ := by
  let π := envelopingScalarBaseChange R Z E
  refine ⟨?_, fun a ↦ ?_⟩
  · have hmul (z : E ⊗[R] Eᵐᵒᵖ) :
        AlgHom.mulLeftRight Z E (π z) 1 = AlgHom.mulLeftRight R E z 1 := by
      induction z using TensorProduct.inductionOn with
      | tmul _ _ => dsimp only [π]; rw [envelopingScalarBaseChange_tmul]; simp
      | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    rw [hmul, he₁]
  · rw [← envelopingScalarBaseChange_tmul R Z E a 1,
      ← envelopingScalarBaseChange_tmul R Z E 1 (op a), ← map_mul, ← map_mul, he₂ a]

/-- Passing an enveloping separability element `e : E ⊗[R] Eᵐᵒᵖ` along the canonical surjection
`envelopingScalarBaseChange R (Subalgebra.center R E) E` yields an enveloping separability element
of `E` over `Subalgebra.center R E`. -/
theorem separabilityElement_center {R E : Type*} [CommRing R] [Ring E] [Algebra R E]
    (e : E ⊗[R] Eᵐᵒᵖ) (he₁ : AlgHom.mulLeftRight R E e 1 = 1)
    (he₂ : ∀ a : E, (a ⊗ₜ[R] (1 : Eᵐᵒᵖ)) * e = ((1 : E) ⊗ₜ[R] op a) * e) :
    let eZ := envelopingScalarBaseChange R (Subalgebra.center R E) E e
    AlgHom.mulLeftRight (Subalgebra.center R E) E eZ 1 = 1 ∧
      ∀ a : E, (a ⊗ₜ[Subalgebra.center R E] (1 : Eᵐᵒᵖ)) * eZ =
        ((1 : E) ⊗ₜ[Subalgebra.center R E] op a) * eZ :=
  separabilityElement_envelopingScalarBaseChange e he₁ he₂

private lemma exists_dual_basis_of_finite_projective (R P : Type*) [Semiring R] [AddCommMonoid P]
    [Module R P] [Module.Finite R P] [Module.Projective R P] :
    ∃ (m : ℕ) (b : Fin m → P) (φ : Fin m → P →ₗ[R] R), ∀ x : P, ∑ k : Fin m, φ k x • b k = x := by
  obtain ⟨m, p, i, _, _, hpi⟩ := Module.Finite.exists_comp_eq_id_of_projective R P
  refine ⟨m, fun k ↦ p (Pi.single k 1), fun k ↦ (LinearMap.proj k).comp i, fun x ↦ ?_⟩
  have hi : ∑ k : Fin m, i x k • (Pi.single k (1 : R) : Fin m → R) = i x := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [show ∑ k : Fin m, ((LinearMap.proj k).comp i) x • p (Pi.single k 1) =
      p (∑ k : Fin m, i x k • Pi.single k (1 : R)) from by simp [map_sum], hi]
  exact LinearMap.congr_fun hpi x

private lemma finiteDimensional_of_field_sep {F A₀ : Type*} [Field F] [Ring A₀] [Algebra F A₀]
    (e₀ : A₀ ⊗[F] A₀ᵐᵒᵖ) (he₁ : AlgHom.mulLeftRight F A₀ e₀ 1 = 1)
    (he₂ : ∀ a : A₀, (a ⊗ₜ[F] (1 : A₀ᵐᵒᵖ)) * e₀ = ((1 : A₀) ⊗ₜ[F] op a) * e₀) :
    FiniteDimensional F A₀ := by
  classical
  have hex₀ : ∃ n : ℕ, ∃ u v : Fin n → A₀, e₀ = ∑ i : Fin n, u i ⊗ₜ[F] op (v i) :=
    let ⟨n, u, v', h⟩ := TensorProduct.exists_sum_tmul_eq e₀
    ⟨n, u, fun i ↦ (v' i).unop, by simpa using h⟩
  obtain ⟨u, v, he_eq⟩ := Nat.find_spec hex₀; let n := Nat.find hex₀
  have hv_li : LinearIndependent F v := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    by_contra hne; push Not at hne; obtain ⟨j, hj⟩ := hne
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero j.pos.ne'
    let j' : Fin (m + 1) := j.cast hm; let ins (k : Fin m) : Fin n := (j'.succAbove k).cast hm.symm
    have hsum : c j • v j + ∑ k : Fin m, c (ins k) • v (ins k) = 0 :=
      ((Equiv.sum_comp (finCongr hm.symm) _).symm.trans (Fin.sum_univ_succAbove _ j')).symm.trans hc
    have hvj : v j = ∑ k : Fin m, (-(c j)⁻¹ * c (ins k)) • v (ins k) := by
      have h := congrArg ((c j)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hsum)
      rw [smul_smul, inv_mul_cancel₀ hj, one_smul, smul_neg, Finset.smul_sum,
        ← Finset.sum_neg_distrib] at h
      exact h.trans (Finset.sum_congr rfl fun k _ ↦ by rw [← neg_smul, smul_smul])
    have hsp : e₀ = u j ⊗ₜ[F] op (v j) + ∑ k : Fin m, u (ins k) ⊗ₜ[F] op (v (ins k)) :=
      he_eq.trans ((Equiv.sum_comp (finCongr hm.symm) _).symm.trans (Fin.sum_univ_succAbove _ j'))
    refine Nat.find_min hex₀ (hm ▸ Nat.lt_succ_self m)
      ⟨fun k ↦ u (ins k) + (-(c j)⁻¹ * c (ins k)) • u j, fun k ↦ v (ins k), ?_⟩
    rw [hsp, show op (v j) = ∑ k : Fin m, (-(c j)⁻¹ * c (ins k)) • op (v (ins k)) from
      hvj ▸ (map_sum (MulOpposite.opAddEquiv : A₀ ≃+ A₀ᵐᵒᵖ) _ _).trans (by simp [op_smul]),
      TensorProduct.tmul_sum]
    simp_rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm, TensorProduct.add_tmul]
  let V := Submodule.span F (Set.range v); obtain ⟨W, hVW⟩ := V.exists_isCompl
  let bV : Module.Basis (Fin n) F V := Module.Basis.span hv_li
  let ψ (k : Fin n) : A₀ →ₗ[F] F := (bV.coord k).comp (Submodule.projectionOnto V W hVW)
  have hψ_apply (k i : Fin n) : ψ k (v i) = if i = k then 1 else 0 := by
    have hp := Submodule.projectionOnto_apply_left hVW ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
    dsimp only [ψ]; rw [LinearMap.coe_comp, Function.comp_apply, hp]
    dsimp only [bV]; rw [← Module.Basis.span_apply hv_li i, Module.Basis.coord_apply,
      Module.Basis.repr_self]
    split_ifs with hik
    · subst hik; rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hik)]
  let S_gen := Submodule.span F (Set.range fun p : Fin n × Fin n ↦ u p.1 * v p.2)
  have htop : S_gen = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have hxu (k : Fin n) : x * u k ∈ Submodule.span F (Set.range u) := by
      let ev : A₀ ⊗[F] A₀ᵐᵒᵖ →ₗ[F] A₀ := TensorProduct.lift <| LinearMap.mk₂ F
        (fun a (b : A₀ᵐᵒᵖ) ↦ ψ k b.unop • a) (fun _ _ _ ↦ smul_add _ _ _)
        (fun _ _ _ ↦ smul_comm _ _ _) (fun _ _ _ ↦ by simp [add_smul])
        fun _ _ _ ↦ by simp [smul_smul]
      have hev_L : ev ((x ⊗ₜ[F] (1 : A₀ᵐᵒᵖ)) * e₀) = x * u k := by
        rw [he_eq, Finset.mul_sum, map_sum, Finset.sum_congr rfl fun i _ ↦
          show ev ((x ⊗ₜ[F] (1 : A₀ᵐᵒᵖ)) * (u i ⊗ₜ[F] op (v i))) = ψ k (v i) • (x * u i) by
            simp [ev, Algebra.TensorProduct.tmul_mul_tmul]]; simp [hψ_apply]
      have hev_R : ev (((1 : A₀) ⊗ₜ[F] op x) * e₀) = ∑ i : Fin n, ψ k (v i * x) • u i := by
        rw [he_eq, Finset.mul_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [ev, Algebra.TensorProduct.tmul_mul_tmul]
      rw [← hev_L, he₂ x, hev_R]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have h1 : ∑ k : Fin n, u k * v k = 1 := by simpa [he_eq, map_sum] using he₁
    rw [show x = ∑ k, (x * u k) * v k by
      simpa [Finset.mul_sum, mul_assoc] using congrArg (x * ·) h1.symm]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by simpa [add_mul] using S_gen.add_mem ha hb)
      (fun r _ _ ha ↦ by simpa [smul_mul_assoc] using S_gen.smul_mem r ha) (hxu k)
    rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨(i, k), rfl⟩
  exact Module.finite_def.mpr (htop ▸ (Submodule.fg_top S_gen).mp
    (Module.finite_def.mp (Module.Finite.span_of_finite F (Set.finite_range _))))

private lemma isSemisimpleRing_of_field_sep {F A₀ : Type*} [Field F] [Ring A₀] [Algebra F A₀]
    (e₀ : A₀ ⊗[F] A₀ᵐᵒᵖ) (he₁ : AlgHom.mulLeftRight F A₀ e₀ 1 = 1)
    (he₂ : ∀ a : A₀, (a ⊗ₜ[F] (1 : A₀ᵐᵒᵖ)) * e₀ = ((1 : A₀) ⊗ₜ[F] op a) * e₀) :
    IsSemisimpleRing A₀ := by
  refine @IsSemisimpleModule.mk _ _ _ _ _ ⟨fun N ↦ ?_⟩
  obtain ⟨n, u, v', he_eq⟩ := TensorProduct.exists_sum_tmul_eq e₀
  have he_eq' : e₀ = ∑ i : Fin n, u i ⊗ₜ[F] op (v' i).unop := by simpa using he_eq
  obtain ⟨WF, hNF⟩ := (N.restrictScalars F).exists_isCompl
  let π := Submodule.projectionOnto (N.restrictScalars F) WF hNF
  let P : A₀ →ₗ[A₀] N :=
    { toFun := fun x ↦ ⟨∑ i : Fin n, u i * (π ((v' i).unop * x)).1,
        N.sum_mem fun i _ ↦ N.smul_mem (u i) (π _).2⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by simp [mul_add, map_add, Finset.sum_add_distrib]
      map_smul' := fun a x ↦ Subtype.ext <| by
        simp only [RingHom.id_apply, SetLike.val_smul, smul_eq_mul]
        let ev : A₀ ⊗[F] A₀ᵐᵒᵖ →ₗ[F] A₀ := TensorProduct.lift
          { toFun := fun r ↦
              { toFun := fun b ↦ r * (π (b.unop * x)).1
                map_add' := fun _ _ ↦ by simp [add_mul, map_add, mul_add]
                map_smul' := fun c b ↦ by
                  change r * (π ((c • b.unop) * x)).1 = c • (r * (π (b.unop * x)).1)
                  rw [smul_mul_assoc, map_smul, Submodule.coe_smul_of_tower, mul_smul_comm] }
            map_add' := fun _ _ ↦ by ext; simp [add_mul]
            map_smul' := fun _ _ ↦ by ext; simp }
        have hL : ev ((a ⊗ₜ[F] (1 : A₀ᵐᵒᵖ)) * e₀) =
            a * ∑ i : Fin n, u i * (π ((v' i).unop * x)).1 := by
          rw [he_eq', Finset.mul_sum, map_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            simp [ev, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
        have hR : ev (((1 : A₀) ⊗ₜ[F] op a) * e₀) =
            ∑ i : Fin n, u i * (π ((v' i).unop * (a * x))).1 := by
          rw [he_eq', Finset.mul_sum, map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            simp [ev, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
        rw [← hR, ← he₂ a, hL] }
  have hP_mem (x : A₀) (hx : x ∈ N) : (P x : A₀) = x := by
    have h1 : ∑ i : Fin n, u i * (v' i).unop = 1 := by simpa [he_eq', map_sum] using he₁
    have ht (i) : (π ((v' i).unop * x) : A₀) = (v' i).unop * x :=
      congrArg Subtype.val (Submodule.projectionOnto_apply_left hNF ⟨_, N.smul_mem _ hx⟩)
    change ∑ i, u i * (π ((v' i).unop * x)).1 = x
    simp_rw [ht, ← mul_assoc, ← Finset.sum_mul, h1, one_mul]
  refine ⟨LinearMap.ker (N.subtype.comp P), IsCompl.of_eq ?_ ?_⟩
  · rw [eq_bot_iff]; rintro x ⟨hxN, hxK⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.coe_subtype] at hxK
    rw [(hP_mem x hxN).symm.trans hxK, Submodule.mem_bot]
  · rw [eq_top_iff]; rintro x -
    have hx2 : x - (P x : A₀) ∈ LinearMap.ker (N.subtype.comp P) := by
      simp [LinearMap.mem_ker, Subtype.ext (hP_mem (P x : A₀) (P x).2)]
    simpa using Submodule.add_mem_sup (P x).2 hx2

private lemma isSimpleRing_of_isSemisimpleRing_isCentral_nontrivial {F A₀ : Type*} [Field F]
    [Ring A₀] [Algebra F A₀] [IsSemisimpleRing A₀] [Algebra.IsCentral F A₀] [Nontrivial A₀] :
    IsSimpleRing A₀ := by
  obtain ⟨n, D, d, _, _, ⟨e⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing A₀
  have hnpos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; obtain ⟨x, y, hxy⟩ := exists_pair_ne A₀
    exact hxy (e.injective (Subsingleton.elim (e x) (e y)))
  have hn1 : n = 1 := by
    by_contra hne1; have hn2 : 2 ≤ n := by omega
    let i₀ : Fin n := ⟨0, hnpos⟩; let i₁ : Fin n := ⟨1, by omega⟩
    let cPi : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i) := Pi.single i₀ 1; let c := e.symm cPi
    have hcZ : c ∈ Subalgebra.center F A₀ := Subalgebra.mem_center_iff.mpr fun a ↦ e.injective <| by
      rw [map_mul, map_mul, e.apply_symm_apply]; ext i p q
      rcases eq_or_ne i i₀ with rfl | _ <;> simp [cPi, *]
    obtain ⟨k, hk⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out hcZ)
    have hidem : c * c = c := e.injective <| by
      rw [map_mul, e.apply_symm_apply]; ext i p q
      rcases eq_or_ne i i₀ with rfl | _ <;> simp [cPi, *]
    have hkidem : k * k = k := FaithfulSMul.algebraMap_injective F A₀ (by rw [map_mul, hk, hidem])
    rcases mul_eq_zero.mp (show k * (k - 1) = 0 by rw [mul_sub, mul_one, hkidem, sub_self]) with
      rfl | hk1
    · have _ : Nonempty (Fin (d i₀)) := Fin.pos_iff_nonempty.mp (NeZero.pos (d i₀))
      have h00 := congr_fun (congr_fun (congr_fun (e.apply_symm_apply cPi ▸
        (show e c = 0 by rw [← hk, map_zero, map_zero])) i₀) default) default
      simp [cPi] at h00
    · rw [sub_eq_zero.mp hk1, map_one] at hk
      have _ : Nonempty (Fin (d i₁)) := Fin.pos_iff_nonempty.mp (NeZero.pos (d i₁))
      have h11 := congr_fun (congr_fun (congr_fun (e.apply_symm_apply cPi ▸
        (show e c = 1 by rw [← hk, map_one])) i₁) default) default
      simp [cPi, show i₁ ≠ i₀ from fun h ↦ Nat.one_ne_zero (congrArg Fin.val h)] at h11
  subst hn1
  let e1 := e.trans (RingEquiv.piUnique fun i : Fin 1 ↦ Matrix (Fin (d i)) (Fin (d i)) (D i))
  let _ : Nonempty (Fin (d default)) := Fin.pos_iff_nonempty.mp (NeZero.pos (d default))
  let _ : IsSimpleOrder (TwoSidedIdeal (Matrix (Fin (d default)) (Fin (d default)) (D default))) :=
    (isSimpleRing_iff _).mp inferInstance
  exact (isSimpleRing_iff A₀).mpr e1.mapTwoSidedIdeal.isSimpleOrder

private lemma span_separability_field_contradiction {R E F Q : Type*} [CommRing R] [Ring E]
    [Algebra R E] [FaithfulSMul R E] [Algebra.IsCentral R E] [Field F] [Algebra R F] [Ring Q]
    [Algebra F Q] [Nontrivial Q] (qMap : E ⊗[R] Eᵐᵒᵖ →+* Q)
    (hqR : ∀ r : R, qMap (algebraMap R (E ⊗[R] Eᵐᵒᵖ) r) = algebraMap F Q (algebraMap R F r))
    (e : E ⊗[R] Eᵐᵒᵖ) (he₁ : AlgHom.mulLeftRight R E e 1 = 1)
    (he₂ : ∀ a : E, (a ⊗ₜ[R] (1 : Eᵐᵒᵖ)) * e = ((1 : E) ⊗ₜ[R] op a) * e)
    (heQ : qMap e = 0) : False := by
  let S := E ⊗[R] Eᵐᵒᵖ; let EF := F ⊗[R] E
  let cMap : E →ₗ[R] Subalgebra.center R E :=
    { toFun := fun x ↦ ⟨AlgHom.mulLeftRight R E e x, mulLeftRight_mem_center_of_sep he₂ x⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (LinearMap.map_smul _ _ _) }
  let πR := (TauCeti.centerAlgEquivOfIsCentral R E).toLinearMap.comp cMap
  have hπR_spec (x : E) : algebraMap R E (πR x) = AlgHom.mulLeftRight R E e x :=
    TauCeti.algebraMap_centerAlgEquivOfIsCentral R E (cMap x)
  let πF := (TensorProduct.rid R F).toLinearMap.comp ((πR.baseChange F).restrictScalars R)
  have hEF_nontriv : Nontrivial EF := ⟨⟨1, 0, fun h ↦ (one_ne_zero : (1 : F) ≠ 0) <| by
    have hπR1 : πR 1 = 1 := FaithfulSMul.algebraMap_injective R E (by rw [hπR_spec, he₁, map_one])
    have h1 : πF (1 : EF) = 1 := by
      change (TensorProduct.rid R F) (πR.baseChange F (1 ⊗ₜ[R] 1)) = 1; simp [hπR1]
    simpa [h1] using congrArg πF h⟩⟩
  let srcEquiv : F ⊗[R] S ≃ₐ[F] EF ⊗[F] EFᵐᵒᵖ :=
    (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv R F E Eᵐᵒᵖ).trans
      (Algebra.TensorProduct.congr (.refl : EF ≃ₐ[F] EF)
        (TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv R F E))
  have hsrc (l : F) (a : E) (b : Eᵐᵒᵖ) :
      srcEquiv (l ⊗ₜ[R] (a ⊗ₜ[R] b)) = (l ⊗ₜ[R] a) ⊗ₜ[F] op ((1 : F) ⊗ₜ[R] b.unop) := by
    dsimp only [srcEquiv]; rw [AlgEquiv.trans_apply,
      TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv_tmul,
      Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    exact congrArg ((l ⊗ₜ[R] a) ⊗ₜ[F] ·)
      (TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv_tmul R F E (1 : F) b)
  let eF := srcEquiv ((1 : F) ⊗ₜ[R] e)
  have hstep (f : F) (x : E) (z : S) :
      AlgHom.mulLeftRight F EF (srcEquiv (1 ⊗ₜ[R] z)) (f ⊗ₜ[R] x) =
        f ⊗ₜ[R] AlgHom.mulLeftRight R E z x := by
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      obtain ⟨v, rfl⟩ := op_surjective v
      rw [hsrc, AlgHom.mulLeftRight_apply, unop_op, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul]; simp [AlgHom.mulLeftRight_apply]
    | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, h₁, h₂]
  have heF₁ : AlgHom.mulLeftRight F EF eF 1 = 1 := by
    change AlgHom.mulLeftRight F EF (srcEquiv (1 ⊗ₜ[R] e)) (1 ⊗ₜ[R] 1) = 1
    rw [hstep 1 1 e, he₁, Algebra.TensorProduct.one_def]
  have heF₂ : ∀ y : EF, (y ⊗ₜ[F] (1 : EFᵐᵒᵖ)) * eF = ((1 : EF) ⊗ₜ[F] op y) * eF := fun y ↦ by
    induction y using TensorProduct.inductionOn with
    | tmul f a =>
      have hf : f ⊗ₜ[R] a = f • ((1 : F) ⊗ₜ[R] a) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hf, ← TensorProduct.smul_tmul' f _ (1 : EFᵐᵒᵖ), smul_mul_assoc, op_smul,
        TensorProduct.tmul_smul, smul_mul_assoc]; congr 1
      rw [show ((1 : F) ⊗ₜ[R] a) ⊗ₜ[F] (1 : EFᵐᵒᵖ) =
        srcEquiv (1 ⊗ₜ[R] (a ⊗ₜ[R] 1)) from by rw [hsrc]; rfl,
        show (1 : EF) ⊗ₜ[F] op ((1 : F) ⊗ₜ[R] a) =
          srcEquiv (1 ⊗ₜ[R] (1 ⊗ₜ[R] op a)) from by rw [hsrc]; rfl,
        ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, he₂ a]
    | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, op_add, TensorProduct.tmul_add, add_mul,
      h₁, h₂]
  have hEF_central : Algebra.IsCentral F EF := ⟨fun w hw ↦ by
    have himg (u : EF) : AlgHom.mulLeftRight F EF eF u ∈ Set.range (algebraMap F EF) := by
      induction u using TensorProduct.inductionOn with
      | tmul f x =>
        rw [hstep f x e, ← hπR_spec x, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul', Algebra.smul_def (πR x) f, mul_comm]
        exact ⟨f * algebraMap R F (πR x), rfl⟩
      | add _ _ hu₁ hu₂ =>
        rw [map_add]; obtain ⟨r₁, hr₁⟩ := hu₁; obtain ⟨r₂, hr₂⟩ := hu₂
        exact ⟨r₁ + r₂, by rw [map_add, hr₁, hr₂]⟩
    exact Algebra.mem_bot.mpr (mulLeftRight_eq_self_of_mem_center heF₁ hw ▸ himg w)⟩
  have _ : FiniteDimensional F EF := finiteDimensional_of_field_sep eF heF₁ heF₂
  have _ : IsSemisimpleRing EF := isSemisimpleRing_of_field_sep eF heF₁ heF₂
  have _ : IsSimpleRing EF := isSimpleRing_of_isSemisimpleRing_isCentral_nontrivial (F := F)
  have _ : IsAzumaya F EF := IsSimpleRing.isAzumaya F EF
  have _ : IsSimpleRing (EF ⊗[F] EFᵐᵒᵖ) :=
    IsAzumaya.isSimpleRing_iff_isField.mpr (Field.toIsField F)
  let _ : Algebra R Q :=
    { smul := fun r q ↦ algebraMap F Q (algebraMap R F r) * q
      algebraMap := (algebraMap F Q).comp (algebraMap R F)
      commutes' := fun r q ↦ Algebra.commutes (algebraMap R F r) q, smul_def' := fun _ _ ↦ rfl }
  let fF : F →ₐ[R] Q := { toRingHom := algebraMap F Q, commutes' := fun _ ↦ rfl }
  let fS : S →ₐ[R] Q := { toRingHom := qMap, commutes' := hqR }
  let hcomm (f : F) (s : S) : Commute (fF f) (fS s) := Algebra.commutes f (qMap s)
  let Φ : EF ⊗[F] EFᵐᵒᵖ →+* Q :=
    (Algebra.TensorProduct.lift fF fS hcomm).toRingHom.comp srcEquiv.symm.toAlgHom.toRingHom
  have heF_ne : eF ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have h1 := congrArg (fun w ↦ AlgHom.mulLeftRight F EF w 1) h0
    rwa [heF₁, map_zero, LinearMap.zero_apply] at h1
  have hΦ_eF : Φ eF = 0 := by
    change (Algebra.TensorProduct.lift fF fS hcomm) (srcEquiv.symm (srcEquiv ((1 : F) ⊗ₜ[R] e))) = 0
    rw [srcEquiv.symm_apply_apply, Algebra.TensorProduct.lift_tmul]; simp [fF, fS, heQ]
  exact heF_ne (Φ.injective (hΦ_eF.trans (map_zero Φ).symm))

private lemma span_separability_eq_top {R E : Type*} [CommRing R] [Ring E] [Algebra R E]
    [FaithfulSMul R E] [Algebra.IsCentral R E] (e : E ⊗[R] Eᵐᵒᵖ)
    (he₁ : AlgHom.mulLeftRight R E e 1 = 1)
    (he₂ : ∀ a : E, (a ⊗ₜ[R] (1 : Eᵐᵒᵖ)) * e = ((1 : E) ⊗ₜ[R] op a) * e) :
    TwoSidedIdeal.span {e} = ⊤ := by
  by_contra hne; obtain ⟨M, hM, hspan⟩ := TwoSidedIdeal.exists_le_isMaximal hne
  let S := E ⊗[R] Eᵐᵒᵖ; let Q := S ⧸ M
  have _ : IsSimpleRing Q := TwoSidedIdeal.isMaximal_iff_isSimpleRing_quotient.mp hM
  let F := Subring.center Q; let _ : Field F := (IsSimpleRing.isField_center Q).toField
  let qMap := TwoSidedIdeal.Quotient.mkRingHom M
  let _ : Algebra R F := RingHom.toAlgebra
    { toFun := fun r ↦ ⟨qMap (algebraMap R S r), Subring.mem_center_iff.mpr fun q ↦ by
        obtain ⟨s, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective M q
        rw [← TwoSidedIdeal.Quotient.coe_mkRingHom M, ← map_mul, ← map_mul, Algebra.commutes]⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ ↦ Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp), map_add' := fun _ _ ↦ Subtype.ext (by simp) }
  let _ : Algebra F Q :=
    { algebraMap := F.subtype, smul_def' := fun _ _ ↦ rfl
      commutes' := fun f q ↦ (Subring.mem_center_iff.mp f.2 q).symm }
  have heQ : qMap e = 0 := by
    rw [show qMap e =
      (TwoSidedIdeal.Quotient.mk M) e from congrFun (TwoSidedIdeal.Quotient.coe_mkRingHom M) e]
    exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr (hspan (TwoSidedIdeal.subset_span rfl))
  exact span_separability_field_contradiction (R := R) (E := E) (F := F) (Q := Q) qMap
    (fun _ ↦ rfl) e he₁ he₂ heQ

private lemma traceIdeal_eq_top_of_span_eq_top {R E : Type*} [CommRing R] [Ring E] [Algebra R E]
    (e : E ⊗[R] Eᵐᵒᵖ) (he₂ : ∀ a : E, (a ⊗ₜ[R] (1 : Eᵐᵒᵖ)) * e = ((1 : E) ⊗ₜ[R] op a) * e)
    (hspan : TwoSidedIdeal.span {e} = ⊤) :
    Module.traceIdeal (E ⊗[R] Eᵐᵒᵖ) (TauCeti.Bimodule (AlgHom.id R E)) = ⊤ := by
  let S := E ⊗[R] Eᵐᵒᵖ; let J := Module.traceIdeal S (TauCeti.Bimodule (AlgHom.id R E))
  let tracePsi (z : S) : TauCeti.Bimodule (AlgHom.id R E) →ₗ[S] S :=
    TauCeti.Bimodule.lift (AlgHom.id R E) (e * z) fun b ↦ by
      rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc, he₂ b, AlgHom.id_apply]
  have hmem (w z : S) : w * e * z ∈ J := by
    induction w using TensorProduct.inductionOn with
    | tmul x y =>
      rw [show (x ⊗ₜ[R] y) * e * z = tracePsi z (TauCeti.Bimodule.of (AlgHom.id R E) (x * y.unop))
        from by rw [show TauCeti.Bimodule.of (AlgHom.id R E) (x * y.unop) = (x ⊗ₜ[R] y : S) •
          TauCeti.Bimodule.of (AlgHom.id R E) 1 from by rw [TauCeti.Bimodule.smul_of,
            AlgHom.id_apply, mul_one],
          LinearMap.map_smul, TauCeti.Bimodule.lift_of_one, smul_eq_mul, mul_assoc]]
      exact Module.apply_mem_traceIdeal (tracePsi z) _
    | add _ _ h₁ h₂ => rw [add_mul, add_mul]; exact J.add_mem h₁ h₂
  let K : TwoSidedIdeal S := TwoSidedIdeal.mk' {s : S | ∀ w z : S, w * s * z ∈ J}
    (fun _ _ ↦ by simp)
    (fun hx hy w z ↦ by
      simpa [mul_add, add_mul] using J.add_mem (hx w z) (hy w z))
    (fun hx w z ↦ by simpa [mul_neg, neg_mul] using J.neg_mem (hx w z))
    (fun hx w z ↦ by simpa [mul_assoc] using hx (w * _) z)
    (fun hx w z ↦ by simpa [mul_assoc] using hx w (_ * z))
  have hspanK : (⊤ : TwoSidedIdeal S) ≤ K := hspan ▸ TwoSidedIdeal.span_le.mpr fun x hx ↦ by
    rw [Set.mem_singleton_iff] at hx; subst hx; exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x).mpr hmem
  exact (Ideal.eq_top_iff_one J).mpr <| by
    simpa using
      (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ (1 : S)).mp (hspanK (TwoSidedIdeal.mem_top S)) 1 1

private lemma isAzumaya_of_traceIdeal_enveloping_eq_top {R E : Type*} [CommRing R] [Ring E]
    [Algebra R E] [FaithfulSMul R E] [Algebra.IsCentral R E]
    (htop : Module.traceIdeal (E ⊗[R] Eᵐᵒᵖ) (TauCeti.Bimodule (AlgHom.id R E)) = ⊤) :
    IsAzumaya R E := by
  obtain ⟨n, Ψ, m, hsum⟩ :=
    Module.mem_traceIdeal_iff.mp (htop ▸ Submodule.mem_top : (1 : E ⊗[R] Eᵐᵒᵖ) ∈ _)
  let p (i : Fin n) := (TauCeti.Bimodule.of (AlgHom.id R E)).symm (m i)
  have hp (i : Fin n) : m i = TauCeti.Bimodule.of (AlgHom.id R E) (p i) :=
    ((TauCeti.Bimodule.of (AlgHom.id R E)).apply_symm_apply (m i)).symm
  have hΨ_mul (i : Fin n) (u y v : E) : Ψ i (TauCeti.Bimodule.of (AlgHom.id R E) (u * y * v)) =
      (u ⊗ₜ[R] op v) * Ψ i (TauCeti.Bimodule.of (AlgHom.id R E) y) := by
    rw [show TauCeti.Bimodule.of (AlgHom.id R E) (u * y * v) = (u ⊗ₜ[R] op v : E ⊗[R] Eᵐᵒᵖ) •
      TauCeti.Bimodule.of (AlgHom.id R E) y from by rw [TauCeti.Bimodule.smul_of, AlgHom.id_apply,
        unop_op],
      LinearMap.map_smul, smul_eq_mul]
  let cMap (i : Fin n) : E →ₗ[R] Subalgebra.center R E :=
    { toFun := fun x ↦ ⟨AlgHom.mulLeftRight R E (Ψ i (TauCeti.Bimodule.of (AlgHom.id R E) 1)) x,
        Subalgebra.mem_center_iff.mpr fun a ↦ by
          have hL := LinearMap.congr_fun (congrArg (AlgHom.mulLeftRight R E) (hΨ_mul i a 1 1)) x
          have hR := LinearMap.congr_fun (congrArg (AlgHom.mulLeftRight R E) (hΨ_mul i 1 1 a)) x
          simp only [mul_one, one_mul, map_mul, mul_apply_eq_comp, AlgHom.mulLeftRight_apply,
            unop_op] at hL hR
          exact hL.symm.trans hR⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (LinearMap.map_smul _ _ _) }
  let ξ (i : Fin n) := (TauCeti.centerAlgEquivOfIsCentral R E).toLinearMap.comp (cMap i)
  have hξ_spec (i : Fin n) (x y : E) :
      AlgHom.mulLeftRight R E (Ψ i (TauCeti.Bimodule.of (AlgHom.id R E) y)) x = ξ i x • y := by
    have h1y := LinearMap.congr_fun (congrArg (AlgHom.mulLeftRight R E) (hΨ_mul i y 1 1)) x
    simp only [mul_one, map_mul, mul_apply_eq_comp, AlgHom.mulLeftRight_apply, unop_op] at h1y
    have hcx := TauCeti.algebraMap_centerAlgEquivOfIsCentral R E (cMap i x)
    rw [h1y]; change y * (cMap i x : E) = _; rw [← hcx, ← Algebra.commutes, ← Algebra.smul_def]; rfl
  have hdual_sum (x : E) : ∑ i : Fin n, ξ i x • p i = x := by
    have heval := LinearMap.congr_fun (congrArg (AlgHom.mulLeftRight R E) hsum) x
    simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, map_one, one_apply_eq_self] at heval
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [← hξ_spec i x (p i), ← hp i]).trans heval
  let toFree : E →ₗ[R] (Fin n → R) := LinearMap.pi ξ
  let fromFree : (Fin n → R) →ₗ[R] E := ∑ i : Fin n, (LinearMap.proj i).smulRight (p i)
  have hsplit : fromFree.comp toFree = LinearMap.id :=
    LinearMap.ext fun x ↦ by simpa [fromFree, toFree] using hdual_sum x
  let _ : Module.Projective R E := Module.Projective.of_split toFree fromFree hsplit
  let _ : Module.Finite R E :=
    Module.Finite.of_surjective fromFree (LinearMap.surjective_of_comp_eq_id toFree fromFree hsplit)
  let Ω (f : Module.End R E) := ∑ i : Fin n, Ψ i (TauCeti.Bimodule.of (AlgHom.id R E) (f (p i)))
  refine { bij := Function.bijective_iff_has_inverse.mpr ⟨Ω, fun w ↦ ?_, fun f ↦ ?_⟩ }
  · induction w using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [Ω, AlgHom.mulLeftRight_apply]
      rw [show ∑ i, Ψ i (TauCeti.Bimodule.of (AlgHom.id R E) (a * p i * b.unop)) =
          (a ⊗ₜ[R] b) * ∑ i, Ψ i (m i) from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [hΨ_mul i a (p i) b.unop, op_unop, hp i], hsum, mul_one]
    | add _ _ h₁ h₂ => simp only [Ω, map_add, LinearMap.add_apply, Finset.sum_add_distrib, h₁, h₂]
  · refine LinearMap.ext fun x ↦ ?_
    simp only [Ω, map_sum, LinearMap.coe_sum, Finset.sum_apply, hξ_spec]
    rw [show ∑ i, ξ i x • f (p i) = f (∑ i, ξ i x • p i) by simp [map_sum], hdual_sum x]

private lemma isAzumaya_of_isCentral_of_separable {R E : Type*} [CommRing R] [Ring E]
    [Algebra R E] [FaithfulSMul R E] [Algebra.IsCentral R E] (e : E ⊗[R] Eᵐᵒᵖ)
    (he₁ : AlgHom.mulLeftRight R E e 1 = 1)
    (he₂ : ∀ a : E, (a ⊗ₜ[R] (1 : Eᵐᵒᵖ)) * e = ((1 : E) ⊗ₜ[R] op a) * e) : IsAzumaya R E :=
  isAzumaya_of_traceIdeal_enveloping_eq_top
    (traceIdeal_eq_top_of_span_eq_top e he₂ (span_separability_eq_top e he₁ he₂))

/-- **Auslander–Goldman Theorem 2.1 (Azumaya over the center)**: any `R`-algebra `E` admitting an
enveloping separability element is an Azumaya algebra over its center `Subalgebra.center R E`. -/
theorem isAzumaya_center_of_separable {R E : Type*} [CommRing R] [Ring E] [Algebra R E]
    (e : E ⊗[R] Eᵐᵒᵖ) (he₁ : AlgHom.mulLeftRight R E e 1 = 1)
    (he₂ : ∀ a : E, (a ⊗ₜ[R] (1 : Eᵐᵒᵖ)) * e = ((1 : E) ⊗ₜ[R] op a) * e) :
    IsAzumaya (Subalgebra.center R E) E := by
  let Z := Subalgebra.center R E; obtain ⟨heZ₁, heZ₂⟩ := separabilityElement_center e he₁ he₂
  let _ : FaithfulSMul Z E :=
    ⟨fun {z₁ z₂} hz ↦ Subtype.ext (by simpa [Subalgebra.smul_def] using hz 1)⟩
  exact isAzumaya_of_isCentral_of_separable (envelopingScalarBaseChange R Z E e) heZ₁ heZ₂

/-- **Auslander–Goldman Theorem 2.1 (separability of the center)**: if `E` admits an enveloping
separability element over `R`, then `Subalgebra.center R E` is separable over `R`. -/
theorem isSeparableAlgebra_center_of_separable {R E : Type*} [CommRing R] [Ring E] [Algebra R E]
    (e : E ⊗[R] Eᵐᵒᵖ) (he₁ : AlgHom.mulLeftRight R E e 1 = 1)
    (he₂ : ∀ a : E, (a ⊗ₜ[R] (1 : Eᵐᵒᵖ)) * e = ((1 : E) ⊗ₜ[R] op a) * e) :
    Algebra.IsSeparableAlgebra R (Subalgebra.center R E) := by
  let Z := Subalgebra.center R E; let _ : IsAzumaya Z E := isAzumaya_center_of_separable e he₁ he₂
  let _ : Module (Z ⊗[R] Z) Z := TensorProduct.Algebra.module
  suffices hproj : Module.Projective (Z ⊗[R] Z) Z from
    ((Algebra.tfae_isSeparableAlgebra R Z).out 1 3 rfl rfl).mpr hproj
  let S₀ := E ⊗[R] Eᵐᵒᵖ
  let ιZZ : (Z ⊗[R] Z) →ₐ[R] S₀ := Algebra.TensorProduct.map Z.val
    { toFun := fun z ↦ op (z : E), map_one' := rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl
      map_mul' := fun a b ↦ unop_injective <| by
        rw [unop_op, unop_mul, unop_op, unop_op, ← Subalgebra.coe_mul, mul_comm a b]
      commutes' := fun r ↦ by simp }
  let _ : Module (Z ⊗[R] Z) S₀ := Module.compHom S₀ ιZZ.toRingHom
  have hmS₀ : Module.Projective (Z ⊗[R] Z) S₀ := by
    obtain ⟨m, e_bas, coordL, hL⟩ := exists_dual_basis_of_finite_projective Z E
    let coordR (k : Fin m) :=
      ((coordL k).restrictScalars R).comp (MulOpposite.opLinearEquiv R).symm.toLinearMap
    have hR (v : Eᵐᵒᵖ) : ∑ k : Fin m, coordR k v • op (e_bas k) = v := by
      simpa [coordR] using congrArg (MulOpposite.opLinearEquiv Z) (hL v.unop)
    let fMap (jk : Fin m × Fin m) : S₀ →ₗ[R] Z ⊗[R] Z :=
      _root_.TensorProduct.map ((coordL jk.1).restrictScalars R) (coordR jk.2)
    have hfmul (jk : Fin m × Fin m) (z₁ z₂ : Z) (u : E) (v : Eᵐᵒᵖ) :
        fMap jk (((z₁ : E) ⊗ₜ[R] op (z₂ : E)) * (u ⊗ₜ[R] v)) =
          (z₁ ⊗ₜ[R] z₂) * fMap jk (u ⊗ₜ[R] v) := by
      have hv : op (z₂ : E) * v = z₂ • v :=
        unop_injective (Subalgebra.mem_center_iff.mp z₂.2 v.unop)
      rw [Algebra.TensorProduct.tmul_mul_tmul, show (z₁ : E) * u = z₁ • u from rfl, hv,
        show fMap jk ((z₁ • u) ⊗ₜ[R] (z₂ • v)) =
          (coordL jk.1 (z₁ • u)) ⊗ₜ[R] (coordR jk.2 (z₂ • v)) from rfl,
        show (z₁ ⊗ₜ[R] z₂) * fMap jk (u ⊗ₜ[R] v) =
          (z₁ * coordL jk.1 u) ⊗ₜ[R] (z₂ * coordR jk.2 v) from
          Algebra.TensorProduct.tmul_mul_tmul _ _ _ _]
      change coordL jk.1 (z₁ • u) ⊗ₜ[R] coordL jk.2 (z₂ • v.unop) =
        (z₁ * coordL jk.1 u) ⊗ₜ[R] (z₂ * coordL jk.2 v.unop)
      rw [(coordL jk.1).map_smul, (coordL jk.2).map_smul]; rfl
    let toF : S₀ →ₗ[Z ⊗[R] Z] (Fin m × Fin m → Z ⊗[R] Z) :=
      { toFun := fun s jk ↦ fMap jk s, map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
        map_smul' := fun w s ↦ funext fun jk ↦ by
          rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
          induction w using TensorProduct.inductionOn with
          | tmul z₁ z₂ => induction s using TensorProduct.inductionOn with
            | tmul u v => exact hfmul jk z₁ z₂ u v
            | add _ _ h₁ h₂ => simp only [smul_add, map_add, mul_add] at h₁ h₂ ⊢; rw [h₁, h₂]
          | add _ _ h₁ h₂ => simp only [add_smul, map_add, add_mul, h₁, h₂] }
    let fromF : (Fin m × Fin m → Z ⊗[R] Z) →ₗ[Z ⊗[R] Z] S₀ :=
      ∑ jk : Fin m × Fin m, (LinearMap.proj jk).smulRight (e_bas jk.1 ⊗ₜ[R] op (e_bas jk.2))
    refine Module.Projective.of_split toF fromF (LinearMap.ext fun s ↦ ?_)
    simp only [LinearMap.comp_apply, LinearMap.id_apply, fromF, LinearMap.sum_apply,
      LinearMap.smulRight_apply, LinearMap.proj_apply]
    induction s using TensorProduct.inductionOn with
    | tmul u v =>
      have hterm (jk : Fin m × Fin m) : toF (u ⊗ₜ[R] v) jk • (e_bas jk.1 ⊗ₜ[R] op (e_bas jk.2)) =
          (coordL jk.1 u • e_bas jk.1) ⊗ₜ[R] (coordR jk.2 v • op (e_bas jk.2)) := by
        change ((coordL jk.1 u : E) ⊗ₜ[R] op (coordR jk.2 v : E)) *
          (e_bas jk.1 ⊗ₜ[R] op (e_bas jk.2)) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, show (coordL jk.1 u : E) * e_bas jk.1 =
          coordL jk.1 u • e_bas jk.1 from rfl, show op (coordR jk.2 v : E) * op (e_bas jk.2) =
          coordR jk.2 v • op (e_bas jk.2) from
          unop_injective (Subalgebra.mem_center_iff.mp (coordR jk.2 v).2 _)]
      simp_rw [hterm, Fintype.sum_prod_type]
      rw [Finset.sum_congr rfl fun x _ ↦ (TensorProduct.tmul_sum _ _ _).symm]
      simp_rw [hR]; rw [← TensorProduct.sum_tmul, hL]
    | add _ _ h₁ h₂ => simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib, h₁, h₂]
  let _ : Module (Z ⊗[R] Z) E := Module.compHom E
    ((Subalgebra.center R E).val.toRingHom.comp (Algebra.TensorProduct.lmul' R).toRingHom)
  have hμ_act (w : Z ⊗[R] Z) (x : E) :
      AlgHom.mulLeftRight R E (ιZZ w) x = ((Algebra.TensorProduct.lmul' R w : Z) : E) * x := by
    induction w using TensorProduct.inductionOn with
    | tmul z₁ z₂ =>
      dsimp only [ιZZ]; rw [Algebra.TensorProduct.map_tmul, AlgHom.mulLeftRight_apply,
        Algebra.TensorProduct.lmul'_apply_tmul, Subalgebra.coe_mul]
      change (z₁ : E) * x * (z₂ : E) = (z₁ : E) * (z₂ : E) * x
      rw [mul_assoc (z₁ : E), Subalgebra.mem_center_iff.mp z₂.2 x, ← mul_assoc]
    | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, Subalgebra.coe_add, add_mul, h₁, h₂]
  let μ₀ : S₀ →ₗ[Z ⊗[R] Z] E :=
    { toFun := fun s ↦ AlgHom.mulLeftRight R E s 1, map_add' := fun _ _ ↦ by simp
      map_smul' := fun w s ↦ by
        change AlgHom.mulLeftRight R E (ιZZ w * s) 1 = _
        rw [map_mul, mul_apply_eq_comp, hμ_act]; rfl }
  let σ₀ : E →ₗ[Z ⊗[R] Z] S₀ :=
    { toFun := fun x ↦ (x ⊗ₜ[R] (1 : Eᵐᵒᵖ)) * e
      map_add' := fun _ _ ↦ by rw [TensorProduct.add_tmul, add_mul]
      map_smul' := fun w x ↦ by
        rw [RingHom.id_apply]
        induction w using TensorProduct.inductionOn with
        | tmul z₁ z₂ =>
          change ((((z₁ * z₂ : Z) : E) * x) ⊗ₜ[R] (1 : Eᵐᵒᵖ)) * e =
            ((z₁ : E) ⊗ₜ[R] op (z₂ : E)) * ((x ⊗ₜ[R] (1 : Eᵐᵒᵖ)) * e)
          rw [Subalgebra.coe_mul, mul_assoc (z₁ : E), ← Subalgebra.mem_center_iff.mp z₂.2 x,
            ← mul_assoc (z₁ : E) x,
            show (((z₁ : E) * x * (z₂ : E)) ⊗ₜ[R] (1 : Eᵐᵒᵖ)) * e =
              (((z₁ : E) * x) ⊗ₜ[R] (1 : Eᵐᵒᵖ)) * (((1 : E) ⊗ₜ[R] op (z₂ : E)) * e) by
              rw [← he₂ (z₂ : E), ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one],
            ← mul_assoc, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one]
        | add _ _ h₁ h₂ => simp only [add_smul, TensorProduct.add_tmul, add_mul, h₁, h₂] }
  let _ : Module.Projective (Z ⊗[R] Z) E :=
    Module.Projective.of_split σ₀ μ₀ <| LinearMap.ext fun x ↦ by
    change AlgHom.mulLeftRight R E ((x ⊗ₜ[R] (1 : Eᵐᵒᵖ)) * e) 1 = x
    rw [mulLeftRight_tmul_one_mul, he₁, mul_one]
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_comp_algebraLinearMap_eq_id Z E
  have hsmulZ (w : Z ⊗[R] Z) (z : Z) : w • z = Algebra.TensorProduct.lmul' R w * z := by
    induction w using TensorProduct.inductionOn with
    | tmul _ _ => simp [TensorProduct.Algebra.smul_def, mul_assoc]
    | add _ _ h₁ h₂ => simp only [add_smul, map_add, add_mul, h₁, h₂]
  let _ : IsScalarTower (Z ⊗[R] Z) Z Z :=
    ⟨fun w z₁ z₂ ↦ by simp_rw [smul_eq_mul, hsmulZ, mul_assoc]⟩
  let _ : IsScalarTower (Z ⊗[R] Z) Z E := ⟨fun w z x ↦ by
    change ((w • z : Z) : E) * x = ((Algebra.TensorProduct.lmul' R w : Z) : E) * ((z : E) * x)
    rw [hsmulZ, Subalgebra.coe_mul, mul_assoc]⟩
  exact Module.Projective.of_split ((Algebra.linearMap Z E).restrictScalars (Z ⊗[R] Z))
    (φ.restrictScalars (Z ⊗[R] Z)) (LinearMap.ext fun z ↦ LinearMap.congr_fun hφ z)

end AuslanderGoldmanCenter

/-! ### 4. Abelian Brauer Group `Br(R)` and Concrete Witnesses -/

section BrauerGroupAndWitnesses

/-- Comprehensive summary of the commutative Azumaya Brauer group `AzumayaBrauerGroup R`:
abelian group structure, tensor product, base, opposite inverse, endomorphism/matrix triviality,
scalar extension, and `AzumayaBrauerGroup K ≃* BrauerGroup K` over fields. -/
theorem commutativeBrauerGroup_azumayaEquiv_abGroup (R : Type u) [CommRing R] :
    Nonempty (CommGroup (AzumayaBrauerGroup R)) ∧
    (∀ A B : AzumayaAlg.{u, u} R,
      AzumayaBrauerGroup.mk (A.tensorProduct B) =
        AzumayaBrauerGroup.mk A * AzumayaBrauerGroup.mk B) ∧
    AzumayaBrauerGroup.mk (AzumayaAlg.base R) = 1 ∧
    (∀ A : AzumayaAlg.{u, u} R,
      AzumayaBrauerGroup.mk A.op = (AzumayaBrauerGroup.mk A)⁻¹) ∧
    (∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
        [FaithfulSMul R P], AzumayaBrauerGroup.mk (AzumayaAlg.moduleEnd R P) = 1) ∧
    (∀ (n : ℕ) [NeZero n], AzumayaBrauerGroup.mk (AzumayaAlg.matrix R n) = 1) ∧
    (∀ (S : Type u) [CommRing S] [Algebra R S],
      ∃ f : AzumayaBrauerGroup R →* AzumayaBrauerGroup S,
        ∀ A : AzumayaAlg.{u, u} R,
          f (AzumayaBrauerGroup.mk A) = AzumayaBrauerGroup.mk (A.baseChange S)) ∧
    (∀ (K : Type u) [Field K],
      ∃ e : AzumayaBrauerGroup K ≃* BrauerGroup.{u, u} K,
        ∀ A : AzumayaAlg.{u, u} K, e (AzumayaBrauerGroup.mk A) = TauCeti.BrauerGroup.mk A.toCSA) :=
  ⟨⟨inferInstance⟩, AzumayaBrauerGroup.mk_tensorProduct, AzumayaBrauerGroup.mk_base,
    AzumayaBrauerGroup.mk_op, fun P _ _ _ _ _ ↦ AzumayaBrauerGroup.mk_moduleEnd R P,
    fun n _ ↦ AzumayaBrauerGroup.mk_matrix R n,
    fun S _ _ ↦ ⟨AzumayaBrauerGroup.baseChange R S, AzumayaBrauerGroup.baseChange_mk R S⟩,
    fun K _ ↦ ⟨AzumayaBrauerGroup.equivBrauerGroup K, AzumayaBrauerGroup.equivBrauerGroup_mk K⟩⟩

-- Concrete Azumaya witness: `Matrix (Fin 2) (Fin 2) ℤ` is Azumaya over `ℤ`, satisfies the
-- enveloping isomorphism, centrality, ideal correspondence, and Morita triviality of `A ⊗ Aᵐᵒᵖ`.
example :
    IsAzumaya ℤ (Matrix (Fin 2) (Fin 2) ℤ) ∧
    Nonempty (Matrix (Fin 2) (Fin 2) ℤ ⊗[ℤ] (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ ≃ₐ[ℤ]
      Module.End ℤ (Matrix (Fin 2) (Fin 2) ℤ)) ∧
    Algebra.IsCentral ℤ (Matrix (Fin 2) (Fin 2) ℤ) ∧
    (∃ e : Ideal ℤ ≃o TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℤ),
      (∀ (I : Ideal ℤ) (x : Matrix (Fin 2) (Fin 2) ℤ),
        x ∈ e I ↔ x ∈ I • (⊤ : Submodule ℤ (Matrix (Fin 2) (Fin 2) ℤ))) ∧
      (∀ (J : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℤ)) (r : ℤ),
        r ∈ e.symm J ↔ algebraMap ℤ (Matrix (Fin 2) (Fin 2) ℤ) r ∈ J)) ∧
    IsMoritaEquivalent ℤ
      (Matrix (Fin 2) (Fin 2) ℤ ⊗[ℤ] (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ) ℤ ∧
    IsAzumayaBrauerEquivalent
      (AzumayaAlg.tensorProduct (AzumayaAlg.matrix ℤ 2) (AzumayaAlg.matrix ℤ 2).op)
      (AzumayaAlg.base ℤ) :=
  let _ : IsAzumaya ℤ (Matrix (Fin 2) (Fin 2) ℤ) := isAzumaya_matrix_two_int
  let ⟨hE, hC, _, _, hI, _⟩ :=
    isAzumayaAlgebra_envelopingEquivEnd_idealBij ℤ (Matrix (Fin 2) (Fin 2) ℤ)
  let ⟨hM, _, hB⟩ :=
    azumayaAlgebra_oppositeTensor_moritaTrivial ℤ (Matrix (Fin 2) (Fin 2) ℤ)
      (AzumayaAlg.matrix ℤ 2)
  ⟨inferInstance, hE, hC, hI, hM, hB⟩

-- Concrete non-Azumaya witness: `DualNumber ℤ` is finite, free, and faithful over `ℤ`, yet not
-- Azumaya over `ℤ` because its center is strictly larger than `ℤ`.
example :
    Module.Finite ℤ (DualNumber ℤ) ∧ Module.Free ℤ (DualNumber ℤ) ∧
    FaithfulSMul ℤ (DualNumber ℤ) ∧ Subalgebra.center ℤ (DualNumber ℤ) ≠ ⊥ ∧
    ¬ IsAzumaya ℤ (DualNumber ℤ) :=
  ⟨moduleFinite_dualNumber_int, moduleFree_dualNumber_int, faithfulSMul_dualNumber_int,
    center_dualNumber_int_ne_bot, not_isAzumaya_dualNumber_int⟩

-- Concrete Brauer-group witness: `ℍ[ℝ]` generates
-- `AzumayaBrauerGroup ℝ ≃* Multiplicative (ZMod 2)`.
example :
    IsAzumaya ℝ ℍ[ℝ] ∧ AzumayaBrauerGroup.mk AzumayaAlg.realQuaternion ≠ 1 ∧
    orderOf (AzumayaBrauerGroup.mk AzumayaAlg.realQuaternion) = 2 ∧
    Subgroup.zpowers (AzumayaBrauerGroup.mk AzumayaAlg.realQuaternion) = ⊤ ∧
    Nonempty (AzumayaBrauerGroup ℝ ≃* Multiplicative (ZMod 2)) :=
  ⟨isAzumaya_quaternion_real, AzumayaBrauerGroup.mk_realQuaternion_ne_one,
    AzumayaBrauerGroup.orderOf_mk_realQuaternion,
    AzumayaBrauerGroup.zpowers_mk_realQuaternion_eq_top,
    ⟨AzumayaBrauerGroup.realMulEquivZModTwo⟩⟩

private lemma isSeparable_prod {R A B : Type*} [CommRing R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (eA : A ⊗[R] Aᵐᵒᵖ) (heA₁ : AlgHom.mulLeftRight R A eA 1 = 1)
    (heA₂ : ∀ a : A, (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * eA = ((1 : A) ⊗ₜ[R] op a) * eA)
    (eB : B ⊗[R] Bᵐᵒᵖ) (heB₁ : AlgHom.mulLeftRight R B eB 1 = 1)
    (heB₂ : ∀ b : B, (b ⊗ₜ[R] (1 : Bᵐᵒᵖ)) * eB = ((1 : B) ⊗ₜ[R] op b) * eB) :
    ∃ e : (A × B) ⊗[R] (A × B)ᵐᵒᵖ, AlgHom.mulLeftRight R (A × B) e 1 = 1 ∧
      ∀ p : A × B, (p ⊗ₜ[R] (1 : (A × B)ᵐᵒᵖ)) * e = ((1 : A × B) ⊗ₜ[R] op p) * e := by
  let mapA := TensorProduct.map (LinearMap.inl R A B)
    ((MulOpposite.opLinearEquiv R).toLinearMap.comp
      ((LinearMap.inl R A B).comp (MulOpposite.opLinearEquiv R).symm.toLinearMap))
  let mapB := TensorProduct.map (LinearMap.inr R A B)
    ((MulOpposite.opLinearEquiv R).toLinearMap.comp
      ((LinearMap.inr R A B).comp (MulOpposite.opLinearEquiv R).symm.toLinearMap))
  refine ⟨mapA eA + mapB eB, ?_, fun ⟨a, b⟩ ↦ ?_⟩
  · have hA (z : A ⊗[R] Aᵐᵒᵖ) :
        AlgHom.mulLeftRight R (A × B) (mapA z) 1 = (AlgHom.mulLeftRight R A z 1, 0) := by
      induction z using TensorProduct.inductionOn with
      | tmul u v => simp [mapA, AlgHom.mulLeftRight_apply, Prod.mul_def]
      | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, Prod.mk_add_mk, add_zero]
    have hB (z : B ⊗[R] Bᵐᵒᵖ) :
        AlgHom.mulLeftRight R (A × B) (mapB z) 1 = (0, AlgHom.mulLeftRight R B z 1) := by
      induction z using TensorProduct.inductionOn with
      | tmul u v => simp [mapB, AlgHom.mulLeftRight_apply, Prod.mul_def]
      | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, Prod.mk_add_mk, zero_add]
    rw [map_add, LinearMap.add_apply, hA, hB, heA₁, heB₁]; exact Prod.ext (add_zero 1) (zero_add 1)
  · have hactA (x₁ x₂ : A) (y₁ y₂ : B) (z : A ⊗[R] Aᵐᵒᵖ) :
        ((x₁, y₁) ⊗ₜ[R] op (x₂, y₂)) * mapA z = mapA ((x₁ ⊗ₜ[R] op x₂) * z) := by
      induction z using TensorProduct.inductionOn with
      | tmul u v => simp [mapA, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul]
      | add _ _ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
    have hactB (x₁ x₂ : A) (y₁ y₂ : B) (z : B ⊗[R] Bᵐᵒᵖ) :
        ((x₁, y₁) ⊗ₜ[R] op (x₂, y₂)) * mapB z = mapB ((y₁ ⊗ₜ[R] op y₂) * z) := by
      induction z using TensorProduct.inductionOn with
      | tmul u v => simp [mapB, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul]
      | add _ _ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
    rw [mul_add, mul_add, show (1 : (A × B)ᵐᵒᵖ) = op ((1 : A), (1 : B)) from rfl,
      show (1 : A × B) = (1, 1) from rfl, hactA a 1 b 1 eA, hactA 1 a 1 b eA, hactB a 1 b 1 eB,
      hactB 1 a 1 b eB]; simp only [op_one, heA₂ a, heB₂ b]

-- Non-vacuity witness for Auslander–Goldman Theorem 2.1 on a non-central associative separable
-- `ℚ`-algebra `M₂(ℚ) × M₂(ℚ)`.
example :
    let E := Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ
    (∃ e : E ⊗[ℚ] Eᵐᵒᵖ, AlgHom.mulLeftRight ℚ E e 1 = 1 ∧
      ∀ a : E, (a ⊗ₜ[ℚ] (1 : Eᵐᵒᵖ)) * e = ((1 : E) ⊗ₜ[ℚ] op a) * e) ∧
    Subalgebra.center ℚ E ≠ ⊥ ∧ Nonempty (Subalgebra.center ℚ E ≃ₐ[ℚ] ℚ × ℚ) ∧
    IsAzumaya (Subalgebra.center ℚ E) E ∧ Algebra.IsSeparableAlgebra ℚ (Subalgebra.center ℚ E) := by
  let E := Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ
  let _ : IsAzumaya ℚ (Matrix (Fin 2) (Fin 2) ℚ) := IsAzumaya.matrix ℚ (Fin 2)
  obtain ⟨eM, heM₁, heM₂⟩ := isAssociativeSeparable_of_isAzumaya ℚ (Matrix (Fin 2) (Fin 2) ℚ)
  obtain ⟨e, he₁, he₂⟩ := isSeparable_prod eM heM₁ heM₂ eM heM₁ heM₂
  have hne : Subalgebra.center ℚ E ≠ ⊥ := fun hbot ↦ by
    have hmem : ((1 : Matrix (Fin 2) (Fin 2) ℚ), (0 : Matrix (Fin 2) (Fin 2) ℚ)) ∈
        Subalgebra.center ℚ E := Subalgebra.mem_center_iff.mpr fun _ ↦ Prod.ext (by simp) (by simp)
    obtain ⟨q, hq⟩ := Algebra.mem_bot.mp (hbot ▸ hmem)
    exact one_ne_zero ((congrArg Prod.fst hq).symm.trans (congrArg Prod.snd hq))
  exact ⟨⟨e, he₁, he₂⟩, hne, ⟨TauCeti.centerProdAlgEquivOfIsCentral ℚ _ _⟩,
    isAzumaya_center_of_separable e he₁ he₂, isSeparableAlgebra_center_of_separable e he₁ he₂⟩

end BrauerGroupAndWitnesses

end PaperLib.RepresentationTheory.AzumayaCartanCoxeter
