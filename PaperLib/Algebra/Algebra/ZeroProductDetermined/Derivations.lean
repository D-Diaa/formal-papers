module

public import PaperLib.Algebra.Algebra.ZeroProductDetermined.Tensor
public import PaperLib.RingTheory.Azumaya.Separable
public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.RingTheory.HochschildCohomology.Dual

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div

/-!
# Bimodule Derivations, Separable Algebras, and Square-Zero Obstructions

This module connects two-sided zero product determination (2-zpd) with associative bimodule
derivations, associative separability, and truncated polynomial obstructions:

1. **Innerness of bimodule derivations and the annihilator action submodule**: the predicate
   `PaperLib.BimoduleDerivation.IsInner` for associative bimodule derivations into `A`-bimodules
   and the annihilator action submodule
   `PaperLib.Algebra.annihilatorActSubmodule R A M = span_R {a • m | (op a) • (a • m) = 0}`,
   together with its containment
   `PaperLib.Algebra.annihilatorActSubmodule R A A ≤ PaperLib.Algebra.squareZeroSpan R A`.
2. **Sufficient and necessary derivation criteria for 2-zpd**: a zero product determined
   `R`-algebra `A` is 2-zpd whenever every `R`-linear bimodule derivation `A → A*` into the dual
   bimodule is inner (`PaperLib.Algebra` theorem
   `IsZeroProductDetermined.isTwoSidedZeroProductDetermined_of_forall_dual_isInner`);
   conversely, over a field `F`, every `F`-linear bimodule derivation `D : A → M` on a 2-zpd
   algebra takes values in `PaperLib.Algebra.annihilatorActSubmodule F A M`, forcing
   self-derivations, elements of `TauCeti.derivationLieAlgebra F A`, and algebra-homomorphism
   bimodule derivations to land in `PaperLib.Algebra.squareZeroSpan`, and decomposing inner
   derivations into finite sums of left-right multiplication operators `L_{x_i} ∘ R_{y_i}` with
   `x_i y_i = y_i x_i = 0`.
3. **Associative separable algebras and the truncated polynomial obstruction**: every associative
   separable zpd `R`-algebra is 2-zpd
   (`PaperLib.Algebra.IsAssociativeSeparable.isTwoSidedZeroProductDetermined`), whereas
   `A₀ ⊗[F] (F[X] ⧸ (X^n))` fails to be 2-zpd whenever `n ≥ 2` and
   `PaperLib.Algebra.squareZeroSpan F A₀ ≠ ⊤`, in every characteristic.

## Main definitions

* `PaperLib.BimoduleDerivation.IsInner`: innerness predicate for associative bimodule derivations
  `TauCeti.BimoduleDerivation k A M`.
* `PaperLib.Algebra.annihilatorActSubmodule`: annihilator action submodule `Θ(M)` spanned by
  elements `a • m` with `MulOpposite.op a • (a • m) = 0`.

## Main results

* `PaperLib.BimoduleDerivation.isInner_def`, `PaperLib.BimoduleDerivation.isInner_zero`:
  characterization and zero witness for `PaperLib.BimoduleDerivation.IsInner`.
* `PaperLib.Algebra.annihilatorActSubmodule_def`,
  `PaperLib.Algebra.smul_mem_annihilatorActSubmodule`,
  `PaperLib.Algebra.annihilatorActSubmodule_self_le_squareZeroSpan`: basic API for `Θ(M)` and
  self-action inclusion `Θ(A) ⊆ PaperLib.Algebra.squareZeroSpan R A`.
* In `PaperLib.Algebra`,
  `IsZeroProductDetermined.isTwoSidedZeroProductDetermined_of_forall_dual_isInner`: innerness of
  all dual-bimodule derivations implies 2-zpd for zpd algebras.
* In `PaperLib.Algebra`,
  `IsTwoSidedZeroProductDetermined.bimoduleDerivation_apply_mem_annihilatorActSubmodule`,
  `IsTwoSidedZeroProductDetermined.bimoduleDerivation_self_apply_mem_squareZeroSpan`,
  `IsTwoSidedZeroProductDetermined.derivationLieAlgebra_apply_mem_squareZeroSpan`, and
  `IsTwoSidedZeroProductDetermined.bimoduleDerivation_algHom_apply_mem_squareZeroSpan`: range
  containment in `Θ(M)` and `N_A` (or `N_B`) for derivations on 2-zpd algebras over a field.
* In `PaperLib.Algebra`,
  `IsTwoSidedZeroProductDetermined.exists_innerDerivation_eq_sum_mulLeft_comp_mulRight` and
  `IsTwoSidedZeroProductDetermined.exists_sub_eq_sum_mulLeft_comp_mulRight`: finite two-sided
  zero-product decomposition of inner derivations `u ↦ [u, w]` and `u ↦ u * w - w * u`.
* `PaperLib.Algebra.IsAssociativeSeparable.isTwoSidedZeroProductDetermined`: separable zpd algebras
  are 2-zpd over any commutative ring.
* `PaperLib.Algebra.not_isTwoSidedZeroProductDetermined_tensor_quotient_X_pow`,
  `PaperLib.Algebra.not_isTwoSidedZeroProductDetermined_tensor_of_algEquiv_quotient_X_pow`:
  characteristic-free non-2-zpd obstruction on `A₀ ⊗[F] (F[X] ⧸ (X^n))` for `n ≥ 2` when
  `N_{A₀} ≠ A₀`.

## References

* Matej Brešar, *Zero Product Determined Algebras*, Frontiers in Mathematics, Springer, 2021,
  DOI: 10.1007/978-3-030-80242-4.
* Richard S. Pierce, *Associative Algebras*, Graduate Texts in Mathematics 88, Springer, 1982.
-/

public section

open MulOpposite
open scoped Polynomial TensorProduct

namespace PaperLib

namespace BimoduleDerivation

/-! ### 1. Inner bimodule derivations -/

section Inner

/-- A bimodule derivation `D : TauCeti.BimoduleDerivation k A M` is **inner** if there exists
`m : M` such that `D a = a • m - MulOpposite.op a • m` for all `a : A`. -/
def IsInner {k A M : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
    (D : TauCeti.BimoduleDerivation k A M) : Prop :=
  ∃ m : M, ∀ a : A, D a = a • m - MulOpposite.op a • m

/-- Definitional characterization of `PaperLib.BimoduleDerivation.IsInner`. -/
theorem isInner_def {k A M : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
    (D : TauCeti.BimoduleDerivation k A M) :
    IsInner D ↔ ∃ m : M, ∀ a : A, D a = a • m - MulOpposite.op a • m := by
  rfl

/-- The zero bimodule derivation is inner. -/
@[simp]
theorem isInner_zero {k A M : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M] :
    IsInner (0 : TauCeti.BimoduleDerivation k A M) :=
  ⟨0, fun a ↦ by simp⟩

end Inner

end BimoduleDerivation

namespace Algebra

/-! ### 2. Annihilator action submodule and derivation criteria for 2-zpd -/

section AnnihilatorAct

/-- The `R`-submodule of an `A`-bimodule `M` spanned by elements `a • m` satisfying
`MulOpposite.op a • (a • m) = 0`. -/
def annihilatorActSubmodule (R A M : Type*) [CommSemiring R] [Semiring A]
    [AddCommMonoid M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M] : Submodule R M :=
  Submodule.span R {x : M | ∃ a : A, ∃ m : M, MulOpposite.op a • (a • m) = 0 ∧ x = a • m}

/-- Definitional unfolding of `PaperLib.Algebra.annihilatorActSubmodule`. -/
theorem annihilatorActSubmodule_def (R A M : Type*) [CommSemiring R] [Semiring A]
    [AddCommMonoid M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M] :
    annihilatorActSubmodule R A M =
      Submodule.span R {x : M | ∃ a : A, ∃ m : M, MulOpposite.op a • (a • m) = 0 ∧ x = a • m} := by
  rfl

/-- Every element `a • m` with `MulOpposite.op a • (a • m) = 0` belongs to
`PaperLib.Algebra.annihilatorActSubmodule R A M`. -/
theorem smul_mem_annihilatorActSubmodule {R A M : Type*} [CommSemiring R] [Semiring A]
    [AddCommMonoid M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    {a : A} {m : M} (h : MulOpposite.op a • (a • m) = 0) :
    a • m ∈ annihilatorActSubmodule R A M :=
  Submodule.subset_span ⟨a, m, h, rfl⟩

/-- When `M = A` with its regular bimodule structure,
`PaperLib.Algebra.annihilatorActSubmodule R A A` is contained in
`PaperLib.Algebra.squareZeroSpan R A`. -/
theorem annihilatorActSubmodule_self_le_squareZeroSpan {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] :
    annihilatorActSubmodule R A A ≤ squareZeroSpan R A := by
  rw [annihilatorActSubmodule_def, Submodule.span_le]
  rintro x ⟨a, m, h, rfl⟩
  apply pow_two_eq_zero_mem_squareZeroSpan
  have hama : a * m * a = 0 := by
    simpa only [smul_eq_mul, op_smul_eq_mul] using h
  calc
    (a • m) ^ 2 = (a * m) * (a * m) := by simp only [smul_eq_mul, sq]
    _ = (a * m * a) * m := by simp only [mul_assoc]
    _ = 0 := by rw [hama, zero_mul]

end AnnihilatorAct

section DualCriterion

open scoped TauCeti.DualBimodule in
/-- **Sufficient derivation criterion for 2-zpd**: if `A` is zero product determined over a
commutative ring `R` and every `R`-linear bimodule derivation from `A` into the dual bimodule
`A →ₗ[R] R` is inner, then `A` is two-sided zero product determined over `R`. -/
theorem IsZeroProductDetermined.isTwoSidedZeroProductDetermined_of_forall_dual_isInner
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [IsZeroProductDetermined R A]
    (hinner : ∀ D : TauCeti.BimoduleDerivation R A (A →ₗ[R] R),
      PaperLib.BimoduleDerivation.IsInner D) :
    IsTwoSidedZeroProductDetermined R A := by
  rw [isTwoSidedZeroProductDetermined_iff_sub_one_eq_lie]
  intro φ hφ
  let ψ : A →ₗ[R] A →ₗ[R] R :=
    LinearMap.mk₂ R (fun y x ↦ φ x y - φ (x * y) 1)
      (fun y₁ y₂ x ↦ by
        simp only [map_add, mul_add, LinearMap.add_apply]
        abel)
      (fun r y x ↦ by
        simp only [map_smul, mul_smul_comm, LinearMap.smul_apply, smul_sub])
      (fun y x₁ x₂ ↦ by
        simp only [map_add, add_mul, LinearMap.add_apply]
        abel)
      (fun r y x ↦ by
        simp only [map_smul, smul_mul_assoc, LinearMap.smul_apply, smul_sub])
  let D : TauCeti.BimoduleDerivation R A (A →ₗ[R] R) :=
    { toLinearMap := ψ
      map_one_eq_zero' := by
        ext x
        simp only [ψ, LinearMap.mk₂_apply, mul_one, sub_self, LinearMap.zero_apply]
      leibniz' := fun y w ↦ by
        ext x
        have h4 := IsZeroProductDetermined.bilinForm_four_var_identity φ hφ x y 1 w
        simp only [one_mul, mul_one] at h4
        simp only [ψ, LinearMap.mk₂_apply, LinearMap.add_apply,
          TauCeti.DualBimodule.smul_linearMap_apply,
          TauCeti.DualBimodule.op_smul_linearMap_apply, unop_op]
        rw [← mul_assoc]
        calc
          φ x (y * w) - φ (x * y * w) 1
            = (φ (x * y) w + φ (w * x) y - φ (w * x * y) 1) - φ (x * y * w) 1 := by
                rw [h4, add_sub_cancel_right]
          _ = (φ (x * y) w - φ (x * y * w) 1) + (φ (w * x) y - φ (w * x * y) 1) := by abel }
  obtain ⟨τ, hτ⟩ := hinner D
  refine ⟨τ, fun x y ↦ ?_⟩
  have hxy := DFunLike.congr_fun (hτ y) x
  simpa only [D, TauCeti.BimoduleDerivation.mk_apply, ψ, LinearMap.mk₂_apply,
    LinearMap.sub_apply, TauCeti.DualBimodule.smul_linearMap_apply,
    TauCeti.DualBimodule.op_smul_linearMap_apply, unop_op, map_sub] using hxy

end DualCriterion

section RangeAndDecomposition

private structure AlgHomBimodule {F A B : Type*} [CommRing F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] (ι : A →ₐ[F] B) where
  val : B

private theorem algHomBimodule_ext {F A B : Type*} [CommRing F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] {ι : A →ₐ[F] B} {x y : AlgHomBimodule ι} (h : x.val = y.val) :
    x = y := by
  cases x
  cases y
  congr

private instance {F A B : Type*} [CommRing F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (ι : A →ₐ[F] B) : Zero (AlgHomBimodule ι) :=
  ⟨⟨0⟩⟩

private instance {F A B : Type*} [CommRing F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (ι : A →ₐ[F] B) : Add (AlgHomBimodule ι) :=
  ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

private instance {F A B : Type*} [CommRing F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (ι : A →ₐ[F] B) : Neg (AlgHomBimodule ι) :=
  ⟨fun x ↦ ⟨-x.val⟩⟩

private instance {F A B : Type*} [CommRing F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (ι : A →ₐ[F] B) : Sub (AlgHomBimodule ι) :=
  ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

private instance {F A B : Type*} [CommRing F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (ι : A →ₐ[F] B) : AddCommGroup (AlgHomBimodule ι) where
  add_assoc x y z := algHomBimodule_ext (add_assoc x.val y.val z.val)
  zero_add x := algHomBimodule_ext (zero_add x.val)
  add_zero x := algHomBimodule_ext (add_zero x.val)
  sub_eq_add_neg x y := algHomBimodule_ext (sub_eq_add_neg x.val y.val)
  neg_add_cancel x := algHomBimodule_ext (neg_add_cancel x.val)
  add_comm x y := algHomBimodule_ext (add_comm x.val y.val)
  nsmul := nsmulRec
  zsmul := zsmulRec

private instance {F A B : Type*} [CommRing F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (ι : A →ₐ[F] B) : Module F (AlgHomBimodule ι) where
  smul r x := ⟨r • x.val⟩
  one_smul x := algHomBimodule_ext (one_smul F x.val)
  mul_smul r s x := algHomBimodule_ext (mul_smul r s x.val)
  smul_zero r := algHomBimodule_ext (smul_zero r)
  smul_add r x y := algHomBimodule_ext (smul_add r x.val y.val)
  add_smul r s x := algHomBimodule_ext (add_smul r s x.val)
  zero_smul x := algHomBimodule_ext (zero_smul F x.val)

private instance {F A B : Type*} [CommRing F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (ι : A →ₐ[F] B) : Module A (AlgHomBimodule ι) where
  smul a x := ⟨ι a * x.val⟩
  one_smul x := algHomBimodule_ext (by
    change ι 1 * x.val = x.val
    rw [map_one, one_mul])
  mul_smul a₁ a₂ x := algHomBimodule_ext (by
    change ι (a₁ * a₂) * x.val = ι a₁ * (ι a₂ * x.val)
    rw [map_mul, mul_assoc])
  smul_zero a := algHomBimodule_ext (mul_zero (ι a))
  smul_add a x y := algHomBimodule_ext (mul_add (ι a) x.val y.val)
  add_smul a₁ a₂ x := algHomBimodule_ext (by
    change ι (a₁ + a₂) * x.val = ι a₁ * x.val + ι a₂ * x.val
    rw [map_add, add_mul])
  zero_smul x := algHomBimodule_ext (by
    change ι 0 * x.val = 0
    rw [map_zero, zero_mul])

private instance {F A B : Type*} [CommRing F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (ι : A →ₐ[F] B) : Module Aᵐᵒᵖ (AlgHomBimodule ι) where
  smul a x := ⟨x.val * ι a.unop⟩
  one_smul x := algHomBimodule_ext (by
    change x.val * ι (1 : Aᵐᵒᵖ).unop = x.val
    rw [unop_one, map_one, mul_one])
  mul_smul a₁ a₂ x := algHomBimodule_ext (by
    change x.val * ι (a₁ * a₂).unop = x.val * ι a₂.unop * ι a₁.unop
    rw [unop_mul, map_mul, mul_assoc])
  smul_zero a := algHomBimodule_ext (zero_mul (ι a.unop))
  smul_add a x y := algHomBimodule_ext (add_mul x.val y.val (ι a.unop))
  add_smul a₁ a₂ x := algHomBimodule_ext (by
    change x.val * ι (a₁ + a₂).unop = x.val * ι a₁.unop + x.val * ι a₂.unop
    rw [unop_add, map_add, mul_add])
  zero_smul x := algHomBimodule_ext (by
    change x.val * ι (0 : Aᵐᵒᵖ).unop = 0
    rw [unop_zero, map_zero, mul_zero])

private instance {F A B : Type*} [CommRing F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (ι : A →ₐ[F] B) : IsScalarTower F A (AlgHomBimodule ι) :=
  ⟨fun r a x ↦ algHomBimodule_ext (by
    change ι (r • a) * x.val = r • (ι a * x.val)
    rw [map_smul, smul_mul_assoc])⟩

/-- **Necessary derivation criterion for 2-zpd**: over a field `F`, every `F`-linear bimodule
derivation `D : TauCeti.BimoduleDerivation F A M` on a 2-zpd `F`-algebra `A` takes values inside
`PaperLib.Algebra.annihilatorActSubmodule F A M`. -/
theorem IsTwoSidedZeroProductDetermined.bimoduleDerivation_apply_mem_annihilatorActSubmodule
    {F A M : Type*} [Field F] [Ring A] [Algebra F A] [IsTwoSidedZeroProductDetermined F A]
    [AddCommGroup M] [Module F M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower F A M]
    (D : TauCeti.BimoduleDerivation F A M) (w : A) :
    D w ∈ annihilatorActSubmodule F A M := by
  have hcomm : ∀ (r : F) (x : A) (m : M), x • (r • m) = r • (x • m) := by
    intro r x m
    calc
      x • (r • m) = x • ((r • (1 : A)) • m) := by rw [smul_assoc, one_smul]
      _ = (x * algebraMap F A r) • m := by rw [← mul_smul, Algebra.smul_def, mul_one]
      _ = (algebraMap F A r * x) • m := by rw [Algebra.commutes]
      _ = (r • x) • m := by rw [← Algebra.smul_def]
      _ = r • (x • m) := smul_assoc r x m
  let Φ : A →ₗ[F] A →ₗ[F] M :=
    LinearMap.mk₂ F (fun x y ↦ x • D y)
      (fun x₁ x₂ y ↦ add_smul x₁ x₂ (D y))
      (fun r x y ↦ smul_assoc r x (D y))
      (fun x y₁ y₂ ↦ by rw [map_add, smul_add])
      (fun r x y ↦ by rw [TauCeti.BimoduleDerivation.map_smul, hcomm])
  let L : A ⊗[F] A →ₗ[F] M := _root_.TensorProduct.lift Φ
  have hle : zeroProductTensorSubmodule F A ≤ (annihilatorActSubmodule F A M).comap L := by
    rw [zeroProductTensorSubmodule_def, Submodule.span_le]
    rintro t ⟨x, y, hxy, hyx, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, L, _root_.TensorProduct.lift.tmul, Φ,
      LinearMap.mk₂_apply]
    have hleib : x • D y = -(op y • D x) := by
      have h0 : x • D y + op y • D x = 0 := by
        rw [← D.leibniz x y, hxy, map_zero]
      exact eq_neg_of_add_eq_zero_left h0
    have hop : op x • (x • D y) = 0 := by
      rw [hleib, smul_neg, ← mul_smul, ← op_mul, hyx, op_zero, zero_smul, neg_zero]
    exact smul_mem_annihilatorActSubmodule hop
  have hmem := hle (IsTwoSidedZeroProductDetermined.one_tmul_sub_tmul_one_mem (F := F) w)
  rw [Submodule.mem_comap, map_sub] at hmem
  simpa only [L, Φ, _root_.TensorProduct.lift.tmul, LinearMap.mk₂_apply, one_smul,
    TauCeti.BimoduleDerivation.map_one_eq_zero, smul_zero, sub_zero] using hmem

/-- Over a field `F`, every self-valued bimodule derivation `D : TauCeti.BimoduleDerivation F A A`
on a 2-zpd `F`-algebra `A` takes values in `PaperLib.Algebra.squareZeroSpan F A`. -/
theorem IsTwoSidedZeroProductDetermined.bimoduleDerivation_self_apply_mem_squareZeroSpan
    {F A : Type*} [Field F] [Ring A] [Algebra F A] [IsTwoSidedZeroProductDetermined F A]
    (D : TauCeti.BimoduleDerivation F A A) (w : A) :
    D w ∈ squareZeroSpan F A :=
  annihilatorActSubmodule_self_le_squareZeroSpan
    (IsTwoSidedZeroProductDetermined.bimoduleDerivation_apply_mem_annihilatorActSubmodule D w)

/-- Over a field `F`, every derivation `D : TauCeti.derivationLieAlgebra F A` on a 2-zpd
`F`-algebra `A` takes values in `PaperLib.Algebra.squareZeroSpan F A`. -/
theorem IsTwoSidedZeroProductDetermined.derivationLieAlgebra_apply_mem_squareZeroSpan
    {F A : Type*} [Field F] [Ring A] [Algebra F A] [IsTwoSidedZeroProductDetermined F A]
    (D : TauCeti.derivationLieAlgebra F A) (w : A) :
    (D : Module.End F A) w ∈ squareZeroSpan F A := by
  let D' : TauCeti.BimoduleDerivation F A A :=
    { toLinearMap := (D : Module.End F A)
      map_one_eq_zero' := TauCeti.derivationLieAlgebra.apply_one_eq_zero D
      leibniz' := fun x y ↦ by
        simp only [smul_eq_mul, op_smul_eq_mul, TauCeti.derivationLieAlgebra.leibniz, add_comm] }
  exact IsTwoSidedZeroProductDetermined.bimoduleDerivation_self_apply_mem_squareZeroSpan D' w

/-- Over a field `F`, if `A` is 2-zpd and `ι : A →ₐ[F] B` is an `F`-algebra homomorphism into an
`F`-algebra `B`, then every `F`-linear `ι`-bimodule derivation `δ : A →ₗ[F] B` satisfying
`δ (x * y) = ι x * δ y + δ x * ι y` takes values in `PaperLib.Algebra.squareZeroSpan F B`. -/
theorem IsTwoSidedZeroProductDetermined.bimoduleDerivation_algHom_apply_mem_squareZeroSpan
    {F A B : Type*} [Field F] [Ring A] [Algebra F A] [IsTwoSidedZeroProductDetermined F A]
    [Ring B] [Algebra F B] (ι : A →ₐ[F] B) (δ : A →ₗ[F] B)
    (hδ : ∀ x y : A, δ (x * y) = ι x * δ y + δ x * ι y) (w : A) :
    δ w ∈ squareZeroSpan F B := by
  let D : TauCeti.BimoduleDerivation F A (AlgHomBimodule ι) :=
    { toLinearMap :=
        { toFun := fun a ↦ ⟨δ a⟩
          map_add' := fun a₁ a₂ ↦ algHomBimodule_ext (δ.map_add a₁ a₂)
          map_smul' := fun r a ↦ algHomBimodule_ext (δ.map_smul r a) }
      map_one_eq_zero' := algHomBimodule_ext <| by
        have h11 := hδ 1 1
        simp only [mul_one, map_one, one_mul, left_eq_add] at h11
        exact h11
      leibniz' := fun a b ↦ algHomBimodule_ext (hδ a b) }
  have hmem :=
    IsTwoSidedZeroProductDetermined.bimoduleDerivation_apply_mem_annihilatorActSubmodule D w
  let proj : AlgHomBimodule ι →ₗ[F] B :=
    { toFun := AlgHomBimodule.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hle : annihilatorActSubmodule F A (AlgHomBimodule ι) ≤ (squareZeroSpan F B).comap proj := by
    rw [annihilatorActSubmodule_def, Submodule.span_le]
    rintro x ⟨a, m, hx, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    apply pow_two_eq_zero_mem_squareZeroSpan
    have hama : ι a * m.val * ι a = 0 := congrArg AlgHomBimodule.val hx
    change (ι a * m.val) ^ 2 = 0
    calc
      (ι a * m.val) ^ 2 = (ι a * m.val) * (ι a * m.val) := sq (ι a * m.val)
      _ = (ι a * m.val * ι a) * m.val := by simp only [mul_assoc]
      _ = 0 := by rw [hama, zero_mul]
  exact hle hmem

private theorem exists_fin_sum_tmul_eq_of_mem_zeroProductTensorSubmodule
    {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {t : A ⊗[R] A}
    (ht : t ∈ zeroProductTensorSubmodule R A) :
    ∃ (m : ℕ) (x y : Fin m → A),
      (∀ i : Fin m, x i * y i = 0 ∧ y i * x i = 0) ∧
        t = ∑ i : Fin m, x i ⊗ₜ[R] y i := by
  rw [zeroProductTensorSubmodule_def] at ht
  induction ht using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨x, y, hxy, hyx, rfl⟩
    exact ⟨1, fun _ ↦ x, fun _ ↦ y, fun _ ↦ ⟨hxy, hyx⟩, by simp⟩
  | zero =>
    exact ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by simp⟩
  | add u₁ u₂ _ _ h₁ h₂ =>
    rcases h₁ with ⟨m₁, x₁, y₁, hxy₁, hu₁⟩
    rcases h₂ with ⟨m₂, x₂, y₂, hxy₂, hu₂⟩
    refine ⟨m₁ + m₂, Fin.addCases x₁ x₂, Fin.addCases y₁ y₂, fun i ↦ ?_, ?_⟩
    · refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
      · simpa only [Fin.addCases_left] using hxy₁ i₁
      · simpa only [Fin.addCases_right] using hxy₂ i₂
    · rw [hu₁, hu₂, Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        simp only [Fin.addCases_left]
      · refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
        simp only [Fin.addCases_right]
  | smul r u _ h =>
    rcases h with ⟨m, x, y, hxy, hu⟩
    refine ⟨m, fun i ↦ r • x i, y, fun i ↦ ?_, ?_⟩
    · exact ⟨by rw [smul_mul_assoc, (hxy i).1, smul_zero],
        by rw [mul_smul_comm, (hxy i).2, smul_zero]⟩
    · rw [hu, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [_root_.TensorProduct.smul_tmul']

private def mulLeftCompMulRightBilin (F A : Type*) [CommSemiring F] [Semiring A] [Algebra F A] :
    A →ₗ[F] A →ₗ[F] Module.End F A :=
  LinearMap.mk₂ F (fun x y ↦ (LinearMap.mulLeft F x).comp (LinearMap.mulRight F y))
    (fun x₁ x₂ y ↦ LinearMap.ext fun u ↦ by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        LinearMap.add_apply, add_mul])
    (fun r x y ↦ LinearMap.ext fun u ↦ by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        LinearMap.smul_apply, smul_mul_assoc])
    (fun x y₁ y₂ ↦ LinearMap.ext fun u ↦ by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        LinearMap.add_apply, mul_add])
    (fun r x y ↦ LinearMap.ext fun u ↦ by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        LinearMap.smul_apply, mul_smul_comm])

/-- Over a field `F`, in any 2-zpd `F`-algebra `A`, for every `w : A` the difference map
`u ↦ u * w - w * u` decomposes as a finite sum `∑ i, L_{x_i} ∘ R_{y_i}` with
`x_i * y_i = y_i * x_i = 0`. -/
theorem IsTwoSidedZeroProductDetermined.exists_sub_eq_sum_mulLeft_comp_mulRight
    {F A : Type*} [Field F] [Ring A] [Algebra F A] [IsTwoSidedZeroProductDetermined F A]
    (w : A) :
    ∃ (m : ℕ) (x y : Fin m → A),
      (∀ i : Fin m, x i * y i = 0 ∧ y i * x i = 0) ∧
        ∀ u : A, u * w - w * u =
          ∑ i : Fin m, (LinearMap.mulLeft F (x i)).comp (LinearMap.mulRight F (y i)) u := by
  obtain ⟨m, x, y, hxy, hsum⟩ :=
    exists_fin_sum_tmul_eq_of_mem_zeroProductTensorSubmodule
      (IsTwoSidedZeroProductDetermined.one_tmul_sub_tmul_one_mem (F := F) w)
  refine ⟨m, x, y, hxy, fun u ↦ ?_⟩
  let L : A ⊗[F] A →ₗ[F] Module.End F A :=
    _root_.TensorProduct.lift (mulLeftCompMulRightBilin F A)
  have hL := congrArg (fun f : Module.End F A ↦ f u) (congrArg L hsum)
  simpa only [L, map_sub, map_sum, _root_.TensorProduct.lift.tmul, mulLeftCompMulRightBilin,
    LinearMap.mk₂_apply, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, one_mul, mul_one] using hL

section InnerDerivDecomp

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Over a field `F`, in any 2-zpd `F`-algebra `A`, every inner derivation
`TauCeti.innerDerivation F w` decomposes in `Module.End F A` as a finite sum
`∑ i, L_{x_i} ∘ R_{y_i}` with `x_i * y_i = y_i * x_i = 0`. -/
theorem IsTwoSidedZeroProductDetermined.exists_innerDerivation_eq_sum_mulLeft_comp_mulRight
    {F A : Type*} [Field F] [Ring A] [Algebra F A] [IsTwoSidedZeroProductDetermined F A]
    (w : A) :
    ∃ (m : ℕ) (x y : Fin m → A),
      (∀ i : Fin m, x i * y i = 0 ∧ y i * x i = 0) ∧
        (TauCeti.innerDerivation F w : Module.End F A) =
          ∑ i : Fin m, (LinearMap.mulLeft F (x i)).comp (LinearMap.mulRight F (y i)) := by
  obtain ⟨m, x, y, hxy, hsub⟩ :=
    IsTwoSidedZeroProductDetermined.exists_sub_eq_sum_mulLeft_comp_mulRight (F := F) w
  refine ⟨m, fun i ↦ -x i, y, fun i ↦ ⟨by rw [neg_mul, (hxy i).1, neg_zero],
      by rw [mul_neg, (hxy i).2, neg_zero]⟩, LinearMap.ext fun u ↦ ?_⟩
  have hinner : (TauCeti.innerDerivation F w : Module.End F A) u = -(u * w - w * u) := by
    rw [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket,
      neg_sub]
  rw [hinner, hsub u, LinearMap.sum_apply, ← Finset.sum_neg_distrib]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, neg_mul]

end InnerDerivDecomp

end RangeAndDecomposition

/-! ### 3. Associative separable algebras and the truncated polynomial obstruction -/

section SeparableAndObstruction

open scoped TauCeti.DualBimodule in
/-- Every associative separable zero product determined algebra over a commutative ring `R` is
two-sided zero product determined over `R`. -/
theorem IsAssociativeSeparable.isTwoSidedZeroProductDetermined {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] [_root_.Algebra.IsAssociativeSeparable R A] [IsZeroProductDetermined R A] :
    IsTwoSidedZeroProductDetermined R A :=
  IsZeroProductDetermined.isTwoSidedZeroProductDetermined_of_forall_dual_isInner
    _root_.Algebra.IsAssociativeSeparable.exists_inner_bimoduleDerivation

private structure EvalKerBimodule {F A B : Type*} [CommRing F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] (f : A →ₐ[F] B) where
  val : A
  mem_ker : f val = 0

private theorem evalKerBimodule_ext {F A B : Type*} [CommRing F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] {f : A →ₐ[F] B} {x y : EvalKerBimodule f} (h : x.val = y.val) :
    x = y := by
  cases x
  cases y
  congr

private instance {F A B : Type*} [CommRing F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (f : A →ₐ[F] B) : Zero (EvalKerBimodule f) :=
  ⟨⟨0, map_zero f⟩⟩

private instance {F A B : Type*} [CommRing F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (f : A →ₐ[F] B) : Add (EvalKerBimodule f) :=
  ⟨fun x y ↦ ⟨x.val + y.val, by rw [map_add, x.mem_ker, y.mem_ker, add_zero]⟩⟩

private instance {F A B : Type*} [CommRing F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (f : A →ₐ[F] B) : Neg (EvalKerBimodule f) :=
  ⟨fun x ↦ ⟨-x.val, by rw [map_neg, x.mem_ker, neg_zero]⟩⟩

private instance {F A B : Type*} [CommRing F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (f : A →ₐ[F] B) : Sub (EvalKerBimodule f) :=
  ⟨fun x y ↦ ⟨x.val - y.val, by rw [map_sub, x.mem_ker, y.mem_ker, sub_zero]⟩⟩

private instance {F A B : Type*} [CommRing F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (f : A →ₐ[F] B) : AddCommGroup (EvalKerBimodule f) where
  add_assoc x y z := evalKerBimodule_ext (add_assoc x.val y.val z.val)
  zero_add x := evalKerBimodule_ext (zero_add x.val)
  add_zero x := evalKerBimodule_ext (add_zero x.val)
  sub_eq_add_neg x y := evalKerBimodule_ext (sub_eq_add_neg x.val y.val)
  neg_add_cancel x := evalKerBimodule_ext (neg_add_cancel x.val)
  add_comm x y := evalKerBimodule_ext (add_comm x.val y.val)
  nsmul := nsmulRec
  zsmul := zsmulRec

private instance {F A B : Type*} [CommRing F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (f : A →ₐ[F] B) : Module F (EvalKerBimodule f) where
  smul r x := ⟨r • x.val, by rw [map_smul, x.mem_ker, smul_zero]⟩
  one_smul x := evalKerBimodule_ext (one_smul F x.val)
  mul_smul r s x := evalKerBimodule_ext (mul_smul r s x.val)
  smul_zero r := evalKerBimodule_ext (smul_zero r)
  smul_add r x y := evalKerBimodule_ext (smul_add r x.val y.val)
  add_smul r s x := evalKerBimodule_ext (add_smul r s x.val)
  zero_smul x := evalKerBimodule_ext (zero_smul F x.val)

private instance {F A B : Type*} [CommRing F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (f : A →ₐ[F] B) : Module A (EvalKerBimodule f) where
  smul a x := ⟨a * x.val, by rw [map_mul, x.mem_ker, mul_zero]⟩
  one_smul x := evalKerBimodule_ext (one_mul x.val)
  mul_smul a₁ a₂ x := evalKerBimodule_ext (mul_assoc a₁ a₂ x.val)
  smul_zero a := evalKerBimodule_ext (mul_zero a)
  smul_add a x y := evalKerBimodule_ext (mul_add a x.val y.val)
  add_smul a₁ a₂ x := evalKerBimodule_ext (add_mul a₁ a₂ x.val)
  zero_smul x := evalKerBimodule_ext (zero_mul x.val)

private instance {F A B : Type*} [CommRing F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (f : A →ₐ[F] B) : Module Aᵐᵒᵖ (EvalKerBimodule f) where
  smul a x := ⟨x.val * a.unop, by rw [map_mul, x.mem_ker, zero_mul]⟩
  one_smul x := evalKerBimodule_ext (by
    change x.val * (1 : Aᵐᵒᵖ).unop = x.val
    rw [unop_one, mul_one])
  mul_smul a₁ a₂ x := evalKerBimodule_ext (by
    change x.val * (a₁ * a₂).unop = x.val * a₂.unop * a₁.unop
    rw [unop_mul, mul_assoc])
  smul_zero a := evalKerBimodule_ext (zero_mul a.unop)
  smul_add a x y := evalKerBimodule_ext (add_mul x.val y.val a.unop)
  add_smul a₁ a₂ x := evalKerBimodule_ext (by
    change x.val * (a₁ + a₂).unop = x.val * a₁.unop + x.val * a₂.unop
    rw [unop_add, mul_add])
  zero_smul x := evalKerBimodule_ext (by
    change x.val * (0 : Aᵐᵒᵖ).unop = 0
    rw [unop_zero, mul_zero])

private instance {F A B : Type*} [CommRing F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (f : A →ₐ[F] B) : IsScalarTower F A (EvalKerBimodule f) :=
  ⟨fun r a x ↦ evalKerBimodule_ext (smul_mul_assoc r a x.val)⟩

private noncomputable def quotientLiftLinear {F M : Type*} [CommRing F] [AddCommGroup M]
    [Module F M] (I : Ideal F[X]) (f : F[X] →ₗ[F] M) (hf : ∀ p ∈ I, f p = 0) :
    (F[X] ⧸ I) →ₗ[F] M where
  toFun := QuotientAddGroup.lift I.toAddSubgroup f.toAddMonoidHom hf
  map_add' := (QuotientAddGroup.lift I.toAddSubgroup f.toAddMonoidHom hf).map_add
  map_smul' r x := Quotient.inductionOn' x fun p ↦ by
    have hmk : r • Ideal.Quotient.mk I p = Ideal.Quotient.mk I (r • p) :=
      (_root_.map_smul (Ideal.Quotient.mkₐ F I) r p).symm
    change QuotientAddGroup.lift I.toAddSubgroup f.toAddMonoidHom hf
        (r • Ideal.Quotient.mk I p) =
      r • QuotientAddGroup.lift I.toAddSubgroup f.toAddMonoidHom hf (Ideal.Quotient.mk I p)
    rw [hmk]
    exact f.map_smul r p

private theorem quotientLiftLinear_mk {F M : Type*} [CommRing F] [AddCommGroup M] [Module F M]
    (I : Ideal F[X]) (f : F[X] →ₗ[F] M) (hf : ∀ p ∈ I, f p = 0) (p : F[X]) :
    quotientLiftLinear I f hf (Ideal.Quotient.mk I p) = f p :=
  rfl

private noncomputable def evalZeroQuotXPow {F A₀ : Type*} [Field F] [Ring A₀] [Algebra F A₀]
    {n : ℕ} (hn : 2 ≤ n) :
    A₀ ⊗[F] (F[X] ⧸ Ideal.span {(Polynomial.X : F[X]) ^ n}) →ₐ[F] A₀ :=
  let I : Ideal F[X] := Ideal.span {(Polynomial.X : F[X]) ^ n}
  let ε : (F[X] ⧸ I) →ₐ[F] F := Ideal.Quotient.liftₐ I (Polynomial.aeval (0 : F)) fun p hp ↦ by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul, map_pow, Polynomial.aeval_X, zero_pow (by omega), zero_mul]
  Algebra.TensorProduct.lift (AlgHom.id F A₀) ((Algebra.ofId F A₀).comp ε)
    fun a c ↦ (Algebra.commutes (ε c) a).symm

private theorem evalZeroQuotXPow_tmul {F A₀ : Type*} [Field F] [Ring A₀] [Algebra F A₀]
    {n : ℕ} (hn : 2 ≤ n) (a : A₀) (p : F[X]) :
    evalZeroQuotXPow hn (a ⊗ₜ[F] Ideal.Quotient.mk (Ideal.span {(Polynomial.X : F[X]) ^ n}) p) =
      p.coeff 0 • a := by
  change a * algebraMap F A₀ ((Polynomial.aeval (0 : F)) p) = p.coeff 0 • a
  have hev : (Polynomial.aeval (0 : F)) p = p.coeff 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hev, ← Algebra.commutes, Algebra.smul_def]

private noncomputable def coeffOneQuotXPow {F A₀ : Type*} [Field F] [Ring A₀] [Algebra F A₀]
    {n : ℕ} (hn : 2 ≤ n) :
    A₀ ⊗[F] (F[X] ⧸ Ideal.span {(Polynomial.X : F[X]) ^ n}) →ₗ[F] A₀ :=
  let I : Ideal F[X] := Ideal.span {(Polynomial.X : F[X]) ^ n}
  let coeff₁C : (F[X] ⧸ I) →ₗ[F] F := quotientLiftLinear I (Polynomial.lcoeff F 1) fun p hp ↦ by
    rw [Polynomial.lcoeff_apply]
    exact (Polynomial.X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp hp)) 1 (by omega)
  _root_.TensorProduct.lift <|
    LinearMap.mk₂ F (fun a c ↦ coeff₁C c • a)
      (fun a₁ a₂ c ↦ smul_add (coeff₁C c) a₁ a₂)
      (fun r a c ↦ smul_comm (coeff₁C c) r a)
      (fun a c₁ c₂ ↦ by rw [map_add, add_smul])
      (fun r a c ↦ by rw [map_smul, smul_assoc])

private theorem coeffOneQuotXPow_tmul {F A₀ : Type*} [Field F] [Ring A₀] [Algebra F A₀]
    {n : ℕ} (hn : 2 ≤ n) (a : A₀) (p : F[X]) :
    coeffOneQuotXPow hn (a ⊗ₜ[F] Ideal.Quotient.mk (Ideal.span {(Polynomial.X : F[X]) ^ n}) p) =
      p.coeff 1 • a := by
  dsimp only [coeffOneQuotXPow]
  rw [_root_.TensorProduct.lift.tmul, LinearMap.mk₂_apply, quotientLiftLinear_mk,
    Polynomial.lcoeff_apply]

private theorem coeffOneQuotXPow_mul {F A₀ : Type*} [Field F] [Ring A₀] [Algebra F A₀]
    {n : ℕ} (hn : 2 ≤ n)
    (x y : A₀ ⊗[F] (F[X] ⧸ Ideal.span {(Polynomial.X : F[X]) ^ n})) :
    coeffOneQuotXPow hn (x * y) =
      evalZeroQuotXPow hn x * coeffOneQuotXPow hn y +
        coeffOneQuotXPow hn x * evalZeroQuotXPow hn y := by
  let I : Ideal F[X] := Ideal.span {(Polynomial.X : F[X]) ^ n}
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [add_mul, map_add, hx₁, hx₂]
    abel
  | tmul a₁ c₁ =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [mul_add, map_add, hy₁, hy₂]
      abel
    | tmul a₂ c₂ =>
      refine Quotient.inductionOn' c₁ (fun p ↦ Quotient.inductionOn' c₂ fun q ↦ ?_)
      change coeffOneQuotXPow hn
          ((a₁ ⊗ₜ[F] Ideal.Quotient.mk I p) * (a₂ ⊗ₜ[F] Ideal.Quotient.mk I q)) =
        evalZeroQuotXPow hn (a₁ ⊗ₜ[F] Ideal.Quotient.mk I p) *
            coeffOneQuotXPow hn (a₂ ⊗ₜ[F] Ideal.Quotient.mk I q) +
          coeffOneQuotXPow hn (a₁ ⊗ₜ[F] Ideal.Quotient.mk I p) *
            evalZeroQuotXPow hn (a₂ ⊗ₜ[F] Ideal.Quotient.mk I q)
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← map_mul (Ideal.Quotient.mk I),
        coeffOneQuotXPow_tmul hn, evalZeroQuotXPow_tmul hn, coeffOneQuotXPow_tmul hn,
        evalZeroQuotXPow_tmul hn, coeffOneQuotXPow_tmul hn, Polynomial.mul_coeff_one p q,
        add_smul, mul_smul_comm, smul_mul_assoc, ← mul_smul, smul_mul_assoc, mul_smul_comm,
        ← mul_smul, mul_comm (p.coeff 0) (q.coeff 1)]

private noncomputable def eulerDerivQuotXPow (F : Type*) [Field F] (n : ℕ) :
    (F[X] ⧸ Ideal.span {(Polynomial.X : F[X]) ^ n}) →ₗ[F]
      (F[X] ⧸ Ideal.span {(Polynomial.X : F[X]) ^ n}) :=
  let I : Ideal F[X] := Ideal.span {(Polynomial.X : F[X]) ^ n}
  let derivMap : F[X] →ₗ[F] (F[X] ⧸ I) :=
    (Ideal.Quotient.mkₐ F I).toLinearMap.comp
      ((LinearMap.mulLeft F (Polynomial.X : F[X])).comp Polynomial.derivative)
  quotientLiftLinear I derivMap fun p hp ↦ by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hp
    have hpow : (Polynomial.X : F[X]) * Polynomial.derivative (Polynomial.X ^ n * r) =
        Polynomial.X ^ n * ((n : F[X]) * r + Polynomial.X * Polynomial.derivative r) := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow, Polynomial.C_eq_natCast]
      rcases n with _ | m
      · simp
      · have hX : (Polynomial.X : F[X]) * Polynomial.X ^ m = Polynomial.X ^ (m + 1) := by
          rw [← pow_succ']
        calc
          Polynomial.X * (((m + 1 : ℕ) : F[X]) * Polynomial.X ^ m * r +
              Polynomial.X ^ (m + 1) * Polynomial.derivative r)
            = ((m + 1 : ℕ) : F[X]) * (Polynomial.X * Polynomial.X ^ m) * r +
                Polynomial.X ^ (m + 1) * (Polynomial.X * Polynomial.derivative r) := by ring
          _ = Polynomial.X ^ (m + 1) *
                (((m + 1 : ℕ) : F[X]) * r + Polynomial.X * Polynomial.derivative r) := by
                rw [hX]; ring
    change Ideal.Quotient.mk I (Polynomial.X * Polynomial.derivative (Polynomial.X ^ n * r)) = 0
    rw [hpow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ I (Ideal.subset_span rfl)

private theorem eulerDerivQuotXPow_mk {F : Type*} [Field F] (n : ℕ) (p : F[X]) :
    eulerDerivQuotXPow F n (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : F[X]) ^ n}) p) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : F[X]) ^ n})
        (Polynomial.X * Polynomial.derivative p) := by
  dsimp only [eulerDerivQuotXPow]
  rw [quotientLiftLinear_mk]
  rfl

private theorem eulerDerivQuotXPow_mul {F : Type*} [Field F] (n : ℕ)
    (c₁ c₂ : F[X] ⧸ Ideal.span {(Polynomial.X : F[X]) ^ n}) :
    eulerDerivQuotXPow F n (c₁ * c₂) =
      c₁ * eulerDerivQuotXPow F n c₂ + eulerDerivQuotXPow F n c₁ * c₂ := by
  let I : Ideal F[X] := Ideal.span {(Polynomial.X : F[X]) ^ n}
  refine Quotient.inductionOn' c₁ fun p ↦ Quotient.inductionOn' c₂ fun q ↦ ?_
  change eulerDerivQuotXPow F n (Ideal.Quotient.mk I (p * q)) =
    Ideal.Quotient.mk I p * eulerDerivQuotXPow F n (Ideal.Quotient.mk I q) +
      eulerDerivQuotXPow F n (Ideal.Quotient.mk I p) * Ideal.Quotient.mk I q
  rw [eulerDerivQuotXPow_mk, eulerDerivQuotXPow_mk, eulerDerivQuotXPow_mk,
    ← map_mul (Ideal.Quotient.mk I), ← map_mul (Ideal.Quotient.mk I),
    ← map_add (Ideal.Quotient.mk I), Polynomial.derivative_mul]
  congr 1
  ring

/-- **Truncated polynomial obstruction (characteristic-free)**: if `A₀` is an associative unital
`F`-algebra over a field `F` with `PaperLib.Algebra.squareZeroSpan F A₀ ≠ ⊤`, and `n ≥ 2`, then
`A₀ ⊗[F] (F[X] ⧸ Ideal.span {(Polynomial.X : F[X]) ^ n})` is not two-sided zero product
determined over `F`. -/
theorem not_isTwoSidedZeroProductDetermined_tensor_quotient_X_pow {F A₀ : Type*} [Field F]
    [Ring A₀] [Algebra F A₀] (hA₀ : squareZeroSpan F A₀ ≠ ⊤) {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsTwoSidedZeroProductDetermined F
        (A₀ ⊗[F] (F[X] ⧸ Ideal.span {(Polynomial.X : F[X]) ^ n})) := by
  intro hzpd
  let I : Ideal F[X] := Ideal.span {(Polynomial.X : F[X]) ^ n}
  let C := F[X] ⧸ I
  let evalZero : A₀ ⊗[F] C →ₐ[F] A₀ := evalZeroQuotXPow hn
  let coeff₁ : A₀ ⊗[F] C →ₗ[F] A₀ := coeffOneQuotXPow hn
  let δMap : A₀ ⊗[F] C →ₗ[F] A₀ ⊗[F] C :=
    _root_.TensorProduct.map LinearMap.id (eulerDerivQuotXPow F n)
  have hδMap_ker : ∀ x : A₀ ⊗[F] C, evalZero (δMap x) = 0 := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂, add_zero]
    | tmul a c =>
      refine Quotient.inductionOn' c fun p ↦ ?_
      change evalZeroQuotXPow hn (δMap (a ⊗ₜ[F] Ideal.Quotient.mk I p)) = 0
      dsimp only [δMap]
      rw [_root_.TensorProduct.map_tmul, LinearMap.id_apply, eulerDerivQuotXPow_mk,
        evalZeroQuotXPow_tmul hn, Polynomial.coeff_X_mul_zero, zero_smul]
  have hδMap_mul : ∀ x y : A₀ ⊗[F] C, δMap (x * y) = x * δMap y + δMap x * y := by
    intro x y
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [add_mul, map_add, hx₁, hx₂]
      abel
    | tmul a₁ c₁ =>
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [mul_add, map_add, hy₁, hy₂]
        abel
      | tmul a₂ c₂ =>
        dsimp only [δMap]
        rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.TensorProduct.map_tmul,
          _root_.TensorProduct.map_tmul, _root_.TensorProduct.map_tmul,
          eulerDerivQuotXPow_mul, TensorProduct.tmul_add, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul]
        simp only [LinearMap.id_apply]
  let D : TauCeti.BimoduleDerivation F (A₀ ⊗[F] C) (EvalKerBimodule evalZero) :=
    { toLinearMap :=
        { toFun := fun x ↦ ⟨δMap x, hδMap_ker x⟩
          map_add' := fun x₁ x₂ ↦ evalKerBimodule_ext (δMap.map_add x₁ x₂)
          map_smul' := fun r x ↦ evalKerBimodule_ext (δMap.map_smul r x) }
      map_one_eq_zero' := evalKerBimodule_ext <| by
        have h11 := hδMap_mul 1 1
        simp only [mul_one, one_mul, left_eq_add] at h11
        exact h11
      leibniz' := fun x y ↦ evalKerBimodule_ext (hδMap_mul x y) }
  have ha₁_ex : ∃ a₁ : A₀, a₁ ∉ squareZeroSpan F A₀ := by
    by_contra! hall
    exact hA₀ (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨a₁, ha₁⟩ := ha₁_ex
  let u : C := Ideal.Quotient.mk I Polynomial.X
  have hDw_mem :=
    IsTwoSidedZeroProductDetermined.bimoduleDerivation_apply_mem_annihilatorActSubmodule
      D (a₁ ⊗ₜ[F] u)
  let evalCoeff : EvalKerBimodule evalZero →ₗ[F] A₀ :=
    { toFun := fun m ↦ coeff₁ m.val
      map_add' := fun m₁ m₂ ↦ coeff₁.map_add m₁.val m₂.val
      map_smul' := fun r m ↦ coeff₁.map_smul r m.val }
  have hle : annihilatorActSubmodule F (A₀ ⊗[F] C) (EvalKerBimodule evalZero) ≤
      (squareZeroSpan F A₀).comap evalCoeff := by
    rw [annihilatorActSubmodule_def, Submodule.span_le]
    rintro z ⟨x, m, hxm, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    apply pow_two_eq_zero_mem_squareZeroSpan
    have hm0 : evalZero m.val = 0 := m.mem_ker
    have hxmx : (x * m.val) * x = 0 := congrArg EvalKerBimodule.val hxm
    have heval_xm : evalZero (x * m.val) = 0 := by
      rw [map_mul, hm0, mul_zero]
    have hcoeff_xm : coeff₁ (x * m.val) = evalZero x * coeff₁ m.val := by
      change coeffOneQuotXPow hn (x * m.val) = evalZeroQuotXPow hn x * coeffOneQuotXPow hn m.val
      rw [coeffOneQuotXPow_mul hn, hm0, mul_zero, add_zero]
    have hcoeff_xmx : coeff₁ (x * m.val) * evalZero x = 0 := by
      have h0 : coeff₁ ((x * m.val) * x) = 0 := by rw [hxmx, map_zero]
      change coeffOneQuotXPow hn ((x * m.val) * x) = 0 at h0
      rw [coeffOneQuotXPow_mul hn, heval_xm, zero_mul, zero_add] at h0
      exact h0
    change (coeff₁ (x * m.val)) ^ 2 = 0
    calc
      (coeff₁ (x * m.val)) ^ 2 = coeff₁ (x * m.val) * coeff₁ (x * m.val) := sq (coeff₁ (x * m.val))
      _ = coeff₁ (x * m.val) * (evalZero x * coeff₁ m.val) := by rw [← hcoeff_xm]
      _ = (coeff₁ (x * m.val) * evalZero x) * coeff₁ m.val := by rw [mul_assoc]
      _ = 0 := by rw [hcoeff_xmx, zero_mul]
  have ha₁_mem : a₁ ∈ squareZeroSpan F A₀ := by
    have hmem' := hle hDw_mem
    rw [Submodule.mem_comap] at hmem'
    have hval : evalCoeff (D (a₁ ⊗ₜ[F] u)) = a₁ := by
      change coeffOneQuotXPow hn (δMap (a₁ ⊗ₜ[F] Ideal.Quotient.mk I Polynomial.X)) = a₁
      dsimp only [δMap]
      rw [_root_.TensorProduct.map_tmul, LinearMap.id_apply, eulerDerivQuotXPow_mk,
        Polynomial.derivative_X, mul_one, coeffOneQuotXPow_tmul hn, Polynomial.coeff_X_one,
        one_smul]
    rwa [hval] at hmem'
  exact ha₁ ha₁_mem

/-- **Truncated polynomial obstruction via algebra equivalence**: if `A₀` is an associative
unital `F`-algebra over a field `F` with `PaperLib.Algebra.squareZeroSpan F A₀ ≠ ⊤`, and `C` is
any `F`-algebra isomorphic to `F[X] ⧸ Ideal.span {(Polynomial.X : F[X]) ^ n}` with `n ≥ 2`, then
`A₀ ⊗[F] C` is not two-sided zero product determined over `F`. -/
theorem not_isTwoSidedZeroProductDetermined_tensor_of_algEquiv_quotient_X_pow
    {F A₀ C : Type*} [Field F] [Ring A₀] [Algebra F A₀] [Ring C] [Algebra F C]
    (hA₀ : squareZeroSpan F A₀ ≠ ⊤) {n : ℕ} (hn : 2 ≤ n)
    (e : C ≃ₐ[F] (F[X] ⧸ Ideal.span {(Polynomial.X : F[X]) ^ n})) :
    ¬ IsTwoSidedZeroProductDetermined F (A₀ ⊗[F] C) := by
  let e' : A₀ ⊗[F] C ≃ₐ[F] A₀ ⊗[F] (F[X] ⧸ Ideal.span {(Polynomial.X : F[X]) ^ n}) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : A₀ ≃ₐ[F] A₀) e
  rw [PaperLib.AlgEquiv.isTwoSidedZeroProductDetermined_iff e']
  exact not_isTwoSidedZeroProductDetermined_tensor_quotient_X_pow hA₀ hn

end SeparableAndObstruction

end Algebra

end PaperLib
