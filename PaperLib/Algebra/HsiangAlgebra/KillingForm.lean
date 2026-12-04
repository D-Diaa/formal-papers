module

public import PaperLib.Algebra.HsiangAlgebra.Defs
public import PaperLib.Algebra.HsiangAlgebra.Basic
public import PaperLib.Algebra.HsiangAlgebra.HiddenJordan
public import PaperLib.Algebra.HsiangAlgebra.CliffordSystem
public import PaperLib.Algebra.HsiangAlgebra.RankThreeJordan
public import PaperLib.Algebra.Jordan.EuclideanSpectral.SimpleFactor

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Killing Operator, Laplacian Identity, Killing-Metrizability, and Table 1 Arithmetic

Killing operator calculus, Laplacian of the quartic Hsiang identity, Killing proportionality for
normalized radial Hsiang algebras with simple hidden Jordan algebras, and the Radon--Hurwitz
arithmetic classification of Table 1 (`HsiangAlgebra` namespace).

## Main declarations

- **Killing operator & orthonormal-basis identities**: `HsiangAlgebra.killingOp`,
  `HsiangAlgebra.cubicTraceVec`, `HsiangAlgebra.sum_sq_eq_zero`,
  `HsiangAlgebra.sum_mul_mul_eq_killingOp`, `HsiangAlgebra.sum_mul_sq_eq_cubicTraceVec`,
  `HsiangAlgebra.sum_mul_mul_mul_eq_cubicTraceVec`,
  `HsiangAlgebra.sum_mul_sq_eq_sum_mul_mul_mul`.
- **Laplacian of the quartic Hsiang identity**:
  `HsiangAlgebra.killingOp_laplacian_identity_exactRadial` and
  `HsiangAlgebra.killingOp_laplacian_identity`: in the normalized $\theta = 4/3$ case,
  `killingOp B (x * x) + 2 • (x * killingOp B x) + 3 • cubicTraceVec B x = (dim A + 6) • (x * x)`.
- **Idempotent evaluation & hidden Jordan trace bridge**:
  `HsiangAlgebra.killingLambda`, `HsiangAlgebra.killingBilinForm_idempotent_self`,
  `HsiangAlgebra.cubicTraceVec_idempotent`, `HsiangAlgebra.killingOp_idempotent_add_two_mul`,
  `HsiangAlgebra.killingOp_idempotent_eq_add_negHalf`,
  `HsiangAlgebra.killingBilinForm_idempotent_peirceNegHalf`,
  `HsiangAlgebra.killingOp_idempotent_eq_smul`.
- **Killing-metrizability theorem**:
  `HsiangAlgebra.killingOp_eq_smul_id_of_simple_hiddenJordan`,
  `HsiangAlgebra.killingBilinForm_eq_smul_of_simple_hiddenJordan`,
  `HsiangAlgebra.isKillingMetrized_of_simple_hiddenJordan`,
  `HsiangAlgebra.peirceDims_eq_of_simple_hiddenJordan`.
- **Table 1 Radon--Hurwitz arithmetic classification**:
  `HsiangAlgebra.radonHurwitzOfVal_add_lt_two_pow`, `HsiangAlgebra.radonHurwitz_le_ten_or_add_lt`,
  `HsiangAlgebra.exceptionalPeirceTable_length`,
  `HsiangAlgebra.le_seventyTwo_of_mem_exceptionalPeirceTable`,
  `HsiangAlgebra.mem_exceptionalPeirceTable_of_radonHurwitz`.

## Source correspondence

- Literature:
  - Nadirashvili--Tkachev--Vlăduţ, *Nonlinear Elliptic Equations and Nonassociative Algebras*
    (AMS, 2014), Ch. 6.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace HsiangAlgebra

/-! ### 1. Killing operator, cubic trace vector, and orthonormal-basis trace identities -/

section OrthonormalBasisHelpers

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Coordinate extraction on a `B`-orthonormal basis: `e.repr v i = B v (e i)`. -/
theorem basis_repr_eq_bilin_of_orthonormal {ι : Type*} [Finite ι] [DecidableEq ι]
    {B : LinearMap.BilinForm ℝ V} (e : Module.Basis ι ℝ V)
    (he : ∀ i j : ι, B (e i) (e j) = if i = j then 1 else 0) (v : V) (i : ι) :
    e.repr v i = B v (e i) := by
  have := Fintype.ofFinite ι
  conv_rhs => rw [← e.sum_repr v]
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single i]
  · simp [he i i]
  · intro j _ hji; simp [he j i, hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Fourier expansion on a `B`-orthonormal basis: `∑ i, B x (e i) • e i = x`. -/
theorem sum_bilin_smul_eq_of_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : LinearMap.BilinForm ℝ V} (e : Module.Basis ι ℝ V)
    (he : ∀ i j : ι, B (e i) (e j) = if i = j then 1 else 0) (x : V) :
    ∑ i : ι, B x (e i) • e i = x := by
  have h : ∑ i : ι, B x (e i) • e i = ∑ i : ι, e.repr x i • e i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [basis_repr_eq_bilin_of_orthonormal e he x i]
  rw [h, e.sum_repr]

/-- Trace formula on a `B`-orthonormal basis: `tr(f) = ∑ i, B (f (e i)) (e i)`. -/
theorem trace_eq_sum_bilin_of_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : LinearMap.BilinForm ℝ V} (e : Module.Basis ι ℝ V)
    (he : ∀ i j : ι, B (e i) (e j) = if i = j then 1 else 0) (f : Module.End ℝ V) :
    LinearMap.trace ℝ V f = ∑ i : ι, B (f (e i)) (e i) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ e f, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change LinearMap.toMatrix e e f i i = B (f (e i)) (e i)
  rw [LinearMap.toMatrix_apply, basis_repr_eq_bilin_of_orthonormal e he]

/-- Existence of a `B`-orthonormal basis indexed by `Fin (Module.finrank ℝ V)` under any Euclidean
metric `B`. -/
private lemma exists_orthonormal_basis [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V}
    (hB : IsEuclideanMetric B) :
    ∃ e : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V,
      ∀ i j : Fin (Module.finrank ℝ V), B (e i) (e j) = if i = j then 1 else 0 := by
  let _ : NormedAddCommGroup V :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ V _ _ _ hB.toCore
  let _ : InnerProductSpace ℝ V := @InnerProductSpace.ofCore ℝ V _ _ _ hB.toCore.toCore
  let b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V := stdOrthonormalBasis ℝ V
  refine ⟨b.toBasis, fun i j ↦ ?_⟩
  change ⟪b i, b j⟫_ℝ = if i = j then 1 else 0
  by_cases hij : i = j
  · subst hij; simp [b.orthonormal.1 i]
  · simp [hij, b.orthonormal.2 hij]

/-- Existence of a `B`-orthonormal basis on any submodule `S : Submodule ℝ V`. -/
private lemma exists_submodule_orthonormal_basis [FiniteDimensional ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hB : IsEuclideanMetric B) (S : Submodule ℝ V) :
    ∃ e : Module.Basis (Fin (Module.finrank ℝ S)) ℝ ↥S,
      ∀ i j : Fin (Module.finrank ℝ S), B (e i).1 (e j).1 = if i = j then 1 else 0 := by
  let BS : LinearMap.BilinForm ℝ ↥S := B.comp S.subtype S.subtype
  have hBS : IsEuclideanMetric BS :=
    ⟨⟨fun x y ↦ hB.symm x.1 y.1⟩, fun x hx ↦ hB.pos fun h0 ↦ hx (Subtype.ext h0)⟩
  exact exists_orthonormal_basis hBS

/-- Rank-1 sum projection `∑ i, B (b i) (·) • b i` attached to a `B`-orthonormal basis `b` of a
submodule `S`. -/
private noncomputable def orthoProjOfBasis {S : Submodule ℝ V} {ι : Type*} [Fintype ι]
    (B : LinearMap.BilinForm ℝ V) (b : Module.Basis ι ℝ ↥S) : Module.End ℝ V :=
  ∑ i : ι, (B (b i).1).smulRight (b i).1

private lemma orthoProjOfBasis_apply_of_mem {S : Submodule ℝ V} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : LinearMap.BilinForm ℝ V} (hB : IsEuclideanMetric B)
    (b : Module.Basis ι ℝ ↥S)
    (hb : ∀ i j : ι, B (b i).1 (b j).1 = if i = j then 1 else 0)
    {x : V} (hx : x ∈ S) : orthoProjOfBasis B b x = x := by
  let BS : LinearMap.BilinForm ℝ ↥S := B.comp S.subtype S.subtype
  have hval := congrArg S.subtype (sum_bilin_smul_eq_of_orthonormal (B := BS) b hb ⟨x, hx⟩)
  rw [map_sum] at hval
  simp only [orthoProjOfBasis, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hval
  change B (b i).1 x • (b i).1 = B x (b i).1 • (b i).1
  rw [hB.symm]

private lemma orthoProjOfBasis_apply_of_ortho {S : Submodule ℝ V} {ι : Type*} [Fintype ι]
    (B : LinearMap.BilinForm ℝ V) (b : Module.Basis ι ℝ ↥S)
    {x : V} (hx : ∀ s ∈ S, B s x = 0) : orthoProjOfBasis B b x = 0 := by
  simp only [orthoProjOfBasis, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hx _ (b i).2, zero_smul]

private lemma trace_orthoProjOfBasis_comp [FiniteDimensional ℝ V] {S : Submodule ℝ V}
    {ι : Type*} [Fintype ι] (B : LinearMap.BilinForm ℝ V) (b : Module.Basis ι ℝ ↥S)
    (f : Module.End ℝ V) :
    LinearMap.trace ℝ V (orthoProjOfBasis B b ∘ₗ f) = ∑ i : ι, B (b i).1 (f (b i).1) := by
  have hcomp : orthoProjOfBasis B b ∘ₗ f =
      ∑ i : ι, ((B (b i).1).comp f).smulRight (b i).1 := by
    ext x; simp [orthoProjOfBasis, LinearMap.sum_apply]
  rw [hcomp, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.trace_smulRight]; rfl

end OrthonormalBasisHelpers

section KillingOperatorAndBasis

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
  [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]

/-- The **Killing operator** `K : End_ℝ(A)` representing `killingBilinForm A` relative to a
nondegenerate bilinear form `B`: `B (killingOp B x) y = killingBilinForm A x y` (totalized to `0`
when `B` is degenerate). -/
noncomputable def killingOp [FiniteDimensional ℝ A] (B : LinearMap.BilinForm ℝ A) :
    Module.End ℝ A := by
  classical
  exact if hB : B.Nondegenerate then
    (B.toDual hB).symm.toLinearMap.comp (killingBilinForm A)
  else 0

/-- The **cubic trace vector** `cubicTraceVec B x : A` representing the linear functional
`w ↦ tr(L(x)^2 ∘ L(w))` relative to a nondegenerate bilinear form `B`:
`B (cubicTraceVec B x) w = tr(L(x)^2 ∘ L(w))` (totalized to `0` when `B` is degenerate). -/
noncomputable def cubicTraceVec [FiniteDimensional ℝ A] (B : LinearMap.BilinForm ℝ A)
    (x : A) : A := by
  classical
  let φ : Module.Dual ℝ A :=
    { toFun := fun w ↦ LinearMap.trace ℝ A
        ((LinearMap.mulLeft ℝ x ∘ₗ LinearMap.mulLeft ℝ x) ∘ₗ LinearMap.mulLeft ℝ w)
      map_add' := fun w₁ w₂ ↦ by
        have h : LinearMap.mulLeft ℝ (w₁ + w₂) =
            LinearMap.mulLeft ℝ w₁ + LinearMap.mulLeft ℝ w₂ := by ext z; simp [add_mul]
        rw [h, LinearMap.comp_add, map_add]
      map_smul' := fun r w ↦ by
        have h : LinearMap.mulLeft ℝ (r • w) = r • LinearMap.mulLeft ℝ w := by
          ext z; exact smul_mul_assoc r w z
        rw [h, LinearMap.comp_smul, map_smul, RingHom.id_apply] }
  exact if hB : B.Nondegenerate then (B.toDual hB).symm φ else 0

/-- Defining Riesz identity `B (killingOp B x) y = killingBilinForm A x y` for a Euclidean metric
`B`. -/
@[simp, grind =]
theorem bilin_killingOp_left [FiniteDimensional ℝ A] {B : LinearMap.BilinForm ℝ A}
    (hB : IsEuclideanMetric B) (x y : A) :
    B (killingOp B x) y = killingBilinForm A x y := by
  have hnd : B.Nondegenerate := hB.isMetric.2
  have heq : killingOp B x = (B.toDual hnd).symm (killingBilinForm A x) := by
    simp [killingOp, hnd]
  rw [heq]
  change (B.toDual hnd ((B.toDual hnd).symm (killingBilinForm A x))) y = killingBilinForm A x y
  rw [(B.toDual hnd).apply_symm_apply]

/-- Symmetry on the right: `B x (killingOp B y) = killingBilinForm A x y` for a Euclidean metric
`B`. -/
@[simp, grind =]
theorem bilin_killingOp_right [FiniteDimensional ℝ A] {B : LinearMap.BilinForm ℝ A}
    (hB : IsEuclideanMetric B) (x y : A) :
    B x (killingOp B y) = killingBilinForm A x y := by
  rw [hB.symm x (killingOp B y), bilin_killingOp_left hB y x, (isSymm_killingBilinForm).eq y x]

/-- The Killing operator `killingOp B` is `B`-self-adjoint under any Euclidean metric `B`. -/
theorem isAdjointPair_killingOp [FiniteDimensional ℝ A] {B : LinearMap.BilinForm ℝ A}
    (hB : IsEuclideanMetric B) :
    LinearMap.IsAdjointPair B B (killingOp B) (killingOp B) := fun x y ↦ by
  rw [bilin_killingOp_left hB, bilin_killingOp_right hB]

/-- Defining Riesz identity `B (cubicTraceVec B x) w = tr(L(x)^2 ∘ L(w))` for a Euclidean metric
`B`. -/
@[simp, grind =]
theorem bilin_cubicTraceVec_left [FiniteDimensional ℝ A] {B : LinearMap.BilinForm ℝ A}
    (hB : IsEuclideanMetric B) (x w : A) :
    B (cubicTraceVec B x) w =
      LinearMap.trace ℝ A
        ((LinearMap.mulLeft ℝ x ∘ₗ LinearMap.mulLeft ℝ x) ∘ₗ LinearMap.mulLeft ℝ w) := by
  have hnd : B.Nondegenerate := hB.isMetric.2
  unfold cubicTraceVec
  simp only [hnd, ↓reduceDIte]
  exact congrArg (fun f : Module.Dual ℝ A ↦ f w) ((B.toDual hnd).apply_symm_apply _)

omit [IsScalarTower ℝ A A] in
/-- In a finite-dimensional exact Euclidean metrized commutative algebra, the sum of squares of any
`B`-orthonormal basis vanishes: `∑ i, e i * e i = 0`. -/
theorem sum_sq_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : LinearMap.BilinForm ℝ A} (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    (hEx : IsExact A) (e : Module.Basis ι ℝ A)
    (he : ∀ i j : ι, B (e i) (e j) = if i = j then 1 else 0) :
    ∑ i : ι, e i * e i = 0 := by
  apply hB.ext_left
  intro w
  rw [map_sum, LinearMap.sum_apply, B.zero_left]
  calc ∑ i : ι, B (e i * e i) w
      = ∑ i : ι, B (w * e i) (e i) := Finset.sum_congr rfl fun i _ ↦ by
          rw [((isInvariantMetric_def B).mp hI).2 (e i) (e i) w, mul_comm (e i) w,
            hB.symm (e i) (w * e i)]
    _ = LinearMap.trace ℝ A (LinearMap.mulLeft ℝ w) :=
          (trace_eq_sum_bilin_of_orthonormal e he (LinearMap.mulLeft ℝ w)).symm
    _ = 0 := ((isExact_def (A := A)).mp hEx) w

/-- Orthonormal-basis representation of the Killing operator:
`∑ i, e i * (e i * x) = killingOp B x`. -/
theorem sum_mul_mul_eq_killingOp [FiniteDimensional ℝ A] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : LinearMap.BilinForm ℝ A} (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    (e : Module.Basis ι ℝ A) (he : ∀ i j : ι, B (e i) (e j) = if i = j then 1 else 0) (x : A) :
    ∑ i : ι, e i * (e i * x) = killingOp B x := by
  apply hB.ext_left
  intro w
  rw [map_sum, LinearMap.sum_apply, bilin_killingOp_left hB, killingBilinForm_apply]
  calc ∑ i : ι, B (e i * (e i * x)) w
      = ∑ i : ι, B (x * (w * e i)) (e i) := Finset.sum_congr rfl fun i _ ↦ by
          calc B (e i * (e i * x)) w
              = B (e i * x) (e i * w) := hI.mul_left_comm (e i) (e i * x) w
            _ = B (x * e i) (w * e i) := by rw [mul_comm (e i) x, mul_comm (e i) w]
            _ = B (e i) (x * (w * e i)) := hI.mul_left_comm x (e i) (w * e i)
            _ = B (x * (w * e i)) (e i) := hB.symm _ _
    _ = LinearMap.trace ℝ A (LinearMap.mulLeft ℝ x ∘ₗ LinearMap.mulLeft ℝ w) :=
          (trace_eq_sum_bilin_of_orthonormal e he
            (LinearMap.mulLeft ℝ x ∘ₗ LinearMap.mulLeft ℝ w)).symm

/-- First orthonormal-basis representation of `cubicTraceVec B x`:
`∑ i, (x * e i) * (x * e i) = cubicTraceVec B x`. -/
theorem sum_mul_sq_eq_cubicTraceVec [FiniteDimensional ℝ A] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : LinearMap.BilinForm ℝ A} (hB : IsEuclideanMetric B)
    (hI : IsInvariantMetric B) (e : Module.Basis ι ℝ A)
    (he : ∀ i j : ι, B (e i) (e j) = if i = j then 1 else 0) (x : A) :
    ∑ i : ι, (x * e i) * (x * e i) = cubicTraceVec B x := by
  apply hB.ext_left
  intro w
  rw [map_sum, LinearMap.sum_apply, bilin_cubicTraceVec_left hB]
  calc ∑ i : ι, B ((x * e i) * (x * e i)) w
      = ∑ i : ι, B (x * (w * (x * e i))) (e i) := Finset.sum_congr rfl fun i _ ↦ by
          calc B ((x * e i) * (x * e i)) w
              = B (x * e i) ((x * e i) * w) := ((isInvariantMetric_def B).mp hI).2 _ _ _
            _ = B (x * e i) (w * (x * e i)) := by rw [mul_comm (x * e i) w]
            _ = B (e i) (x * (w * (x * e i))) := hI.mul_left_comm x (e i) (w * (x * e i))
            _ = B (x * (w * (x * e i))) (e i) := hB.symm _ _
    _ = LinearMap.trace ℝ A
          (LinearMap.mulLeft ℝ x ∘ₗ (LinearMap.mulLeft ℝ w ∘ₗ LinearMap.mulLeft ℝ x)) :=
          (trace_eq_sum_bilin_of_orthonormal e he
            (LinearMap.mulLeft ℝ x ∘ₗ (LinearMap.mulLeft ℝ w ∘ₗ LinearMap.mulLeft ℝ x))).symm
    _ = LinearMap.trace ℝ A
          ((LinearMap.mulLeft ℝ x ∘ₗ LinearMap.mulLeft ℝ x) ∘ₗ LinearMap.mulLeft ℝ w) := by
          have hcyc : LinearMap.trace ℝ A
              (LinearMap.mulLeft ℝ x ∘ₗ (LinearMap.mulLeft ℝ w ∘ₗ LinearMap.mulLeft ℝ x)) =
              LinearMap.trace ℝ A
                (LinearMap.mulLeft ℝ x ∘ₗ (LinearMap.mulLeft ℝ x ∘ₗ LinearMap.mulLeft ℝ w)) := by
            simpa only [Module.End.mul_eq_comp] using
              LinearMap.trace_mul_cycle' ℝ
                (LinearMap.mulLeft ℝ x) (LinearMap.mulLeft ℝ w) (LinearMap.mulLeft ℝ x)
          rw [hcyc, LinearMap.comp_assoc]

/-- Second orthonormal-basis representation of `cubicTraceVec B x`:
`∑ i, e i * (x * (e i * x)) = cubicTraceVec B x`. -/
theorem sum_mul_mul_mul_eq_cubicTraceVec [FiniteDimensional ℝ A] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : LinearMap.BilinForm ℝ A} (hB : IsEuclideanMetric B)
    (hI : IsInvariantMetric B) (e : Module.Basis ι ℝ A)
    (he : ∀ i j : ι, B (e i) (e j) = if i = j then 1 else 0) (x : A) :
    ∑ i : ι, e i * (x * (e i * x)) = cubicTraceVec B x := by
  apply hB.ext_left
  intro w
  rw [map_sum, LinearMap.sum_apply, bilin_cubicTraceVec_left hB]
  calc ∑ i : ι, B (e i * (x * (e i * x))) w
      = ∑ i : ι, B (x * (x * (w * e i))) (e i) := Finset.sum_congr rfl fun i _ ↦ by
          calc B (e i * (x * (e i * x))) w
              = B (x * (e i * x)) (e i * w) := hI.mul_left_comm (e i) (x * (e i * x)) w
            _ = B (e i * x) (x * (e i * w)) := hI.mul_left_comm x (e i * x) (e i * w)
            _ = B (x * e i) (x * (w * e i)) := by rw [mul_comm (e i) x, mul_comm (e i) w]
            _ = B (e i) (x * (x * (w * e i))) := hI.mul_left_comm x (e i) (x * (w * e i))
            _ = B (x * (x * (w * e i))) (e i) := hB.symm _ _
    _ = LinearMap.trace ℝ A
          ((LinearMap.mulLeft ℝ x ∘ₗ LinearMap.mulLeft ℝ x) ∘ₗ LinearMap.mulLeft ℝ w) :=
          (trace_eq_sum_bilin_of_orthonormal e he
            ((LinearMap.mulLeft ℝ x ∘ₗ LinearMap.mulLeft ℝ x) ∘ₗ LinearMap.mulLeft ℝ w)).symm

/-- Equality of the two cubic orthonormal-basis sums:
`∑ i, (x * e i) * (x * e i) = ∑ i, e i * (x * (e i * x))`. -/
theorem sum_mul_sq_eq_sum_mul_mul_mul [FiniteDimensional ℝ A] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : LinearMap.BilinForm ℝ A} (hB : IsEuclideanMetric B)
    (hI : IsInvariantMetric B) (e : Module.Basis ι ℝ A)
    (he : ∀ i j : ι, B (e i) (e j) = if i = j then 1 else 0) (x : A) :
    ∑ i : ι, (x * e i) * (x * e i) = ∑ i : ι, e i * (x * (e i * x)) :=
  (sum_mul_sq_eq_cubicTraceVec hB hI e he x).trans
    (sum_mul_mul_mul_eq_cubicTraceVec hB hI e he x).symm

end KillingOperatorAndBasis

/-! ### 2. Laplacian of the quartic Hsiang identity -/

section LaplacianIdentity

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
  [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]

/-- Extraction of the quadratic coefficient `v₂ = 0` from a degree-4 vector polynomial vanishing
identically on `ℝ`. -/
private lemma quad_coeff_eq_zero_of_poly4_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {v₁ v₂ v₃ v₄ : V}
    (h : ∀ t : ℝ, t • v₁ + (t ^ 2) • v₂ + (t ^ 3) • v₃ + (t ^ 4) • v₄ = 0) :
    v₂ = 0 := by
  have h1 : (1 : ℝ) • v₁ + (1 : ℝ) • v₂ + (1 : ℝ) • v₃ + (1 : ℝ) • v₄ = 0 := by simpa using h 1
  have hm1 : (-1 : ℝ) • v₁ + (1 : ℝ) • v₂ + (-1 : ℝ) • v₃ + (1 : ℝ) • v₄ = 0 := by
    have := h (-1); norm_num at this ⊢; simpa [neg_one_smul] using this
  have h2 : (2 : ℝ) • v₁ + (4 : ℝ) • v₂ + (8 : ℝ) • v₃ + (16 : ℝ) • v₄ = 0 := by
    have := h 2; norm_num at this; exact this
  have hm2 : (-2 : ℝ) • v₁ + (4 : ℝ) • v₂ + (-8 : ℝ) • v₃ + (16 : ℝ) • v₄ = 0 := by
    have := h (-2); norm_num at this; simpa [neg_smul] using this
  have heven1 : (2 : ℝ) • v₂ + (2 : ℝ) • v₄ = 0 := by linear_combination (norm := module) h1 + hm1
  have heven2 : (8 : ℝ) • v₂ + (32 : ℝ) • v₄ = 0 := by linear_combination (norm := module) h2 + hm2
  have h24 : (24 : ℝ) • v₂ = 0 := by linear_combination (norm := module) (16 : ℝ) • heven1 - heven2
  exact (smul_eq_zero.mp h24).resolve_left (by norm_num)

/-- Second variation (`t^2` coefficient) of the linearized quartic identity along `x + t • u` in
any exact radial Hsiang algebra with parameter `θ`. -/
private lemma quartic_op_second_variation {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) (x u : A) :
    (4 : ℝ) • (u * (u * (x * x))) + (8 : ℝ) • (u * (x * (u * x))) +
      (8 : ℝ) • (x * (u * (u * x))) + (4 : ℝ) • (x * (x * (u * u))) +
      (2 : ℝ) • ((x * x) * (u * u)) + (4 : ℝ) • ((x * u) * (x * u)) =
    (3 * θ * B u u) • (x * x) + (12 * θ * B x u) • (x * u) +
      (3 * θ * B x x) • (u * u) + (6 * θ * B (x * x) u) • u +
      (6 * θ * B (u * u) x) • x := by
  obtain ⟨hB, hI, _, hOp⟩ := isExactRadialHsiang_iff_quartic_op.mp h
  have hBux : B u x = B x u := hB.symm u x
  have hBxu_x : B (x * u) x = B (x * x) u := by
    rw [mul_comm x u, ((isInvariantMetric_def B).mp hI).2 u x x, hB.symm u (x * x)]
  have hBxu_u : B (x * u) u = B (u * u) x := by
    rw [((isInvariantMetric_def B).mp hI).2 x u u, hB.symm x (u * u)]
  let x2 := x * x
  let xu := x * u
  let u2 := u * u
  let b1 := x2 * u + (2 : ℝ) • (xu * x)
  let b2 := (2 : ℝ) • (xu * u) + u2 * x
  let b3 := u2 * u
  let v₁ : A := (4 : ℝ) • ((x2 * x) * u + b1 * x) + (4 : ℝ) • (x2 * xu) -
    ((6 * θ * B x u) • x2 + (6 * θ * B x x) • xu + (2 * θ * B x2 x) • u + (6 * θ * B x2 u) • x)
  let v₂ : A := (4 : ℝ) • (b1 * u + b2 * x) + ((2 : ℝ) • (x2 * u2) + (4 : ℝ) • (xu * xu)) -
    ((3 * θ * B u u) • x2 + (12 * θ * B x u) • xu + (3 * θ * B x x) • u2 +
      (6 * θ * B x2 u) • u + (6 * θ * B u2 x) • x)
  let v₃ : A := (4 : ℝ) • (b2 * u + b3 * x) + (4 : ℝ) • (xu * u2) -
    ((6 * θ * B u u) • xu + (6 * θ * B x u) • u2 + (6 * θ * B u2 x) • u + (2 * θ * B u2 u) • x)
  let v₄ : A := (4 : ℝ) • (b3 * u) + u2 * u2 - ((3 * θ * B u u) • u2 + (2 * θ * B u2 u) • u)
  have hpoly : ∀ t : ℝ, t • v₁ + (t ^ 2) • v₂ + (t ^ 3) • v₃ + (t ^ 4) • v₄ = 0 := by
    intro t
    have h0 := sub_eq_zero.mpr (hOp x)
    have ht := sub_eq_zero.mpr (hOp (x + t • u))
    have hsq : (x + t • u) * (x + t • u) = x2 + (2 * t) • xu + (t ^ 2) • u2 := by
      simp only [x2, xu, u2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_comm u x]; module
    have hcub : ((x + t • u) * (x + t • u)) * (x + t • u) =
        x2 * x + t • b1 + (t ^ 2) • b2 + (t ^ 3) • b3 := by
      rw [hsq]
      simp only [b1, b2, b3, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
      module
    have hB1 : B (x + t • u) (x + t • u) = B x x + (2 * t) * B x u + t ^ 2 * B u u := by
      simp only [B.add_left, B.add_right, B.smul_left, B.smul_right, hBux]; ring
    have hB2 : B ((x + t • u) * (x + t • u)) (x + t • u) =
        B x2 x + (3 * t) * B x2 u + (3 * t ^ 2) * B u2 x + t ^ 3 * B u2 u := by
      rw [hsq]
      simp only [B.add_left, B.add_right, B.smul_left, B.smul_right, x2, xu, u2, hBxu_x, hBxu_u]
      ring
    rw [hcub, hB2, hsq, hB1] at ht
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_comm xu x2, mul_comm u2 x2,
      mul_comm u2 xu] at ht
    dsimp only [v₁, v₂, v₃, v₄, x2, xu, u2] at h0 ht ⊢
    linear_combination (norm := module) ht - h0
  have hv₂ := quad_coeff_eq_zero_of_poly4_eq_zero hpoly
  have h1 : (x2 * u) * u = u * (u * (x * x)) := by
    dsimp only [x2]; rw [mul_comm (x * x) u, mul_comm (u * (x * x)) u]
  have h2 : (xu * x) * u = u * (x * (u * x)) := by
    dsimp only [xu]; rw [mul_comm x u, mul_comm (u * x) x, mul_comm (x * (u * x)) u]
  have h3 : (xu * u) * x = x * (u * (u * x)) := by
    dsimp only [xu]; rw [mul_comm x u, mul_comm (u * x) u, mul_comm (u * (u * x)) x]
  have h4 : (u2 * x) * x = x * (x * (u * u)) := by
    dsimp only [u2]; rw [mul_comm (u * u) x, mul_comm (x * (u * u)) x]
  dsimp only [v₂, b1, b2] at hv₂
  simp only [add_mul, smul_mul_assoc, h1, h2, h3, h4] at hv₂
  dsimp only [x2, xu, u2] at hv₂
  linear_combination (norm := module) hv₂

/-- **Laplacian of the quartic Hsiang identity** (general exact radial parameter `θ`):
`killingOp B (x * x) + 2 • (x * killingOp B x) + 3 • cubicTraceVec B x =
  ((3 / 4) * θ * (dim A + 6)) • (x * x)`. -/
theorem killingOp_laplacian_identity_exactRadial [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {θ : ℝ} (h : IsExactRadialHsiang B θ) (x : A) :
    killingOp B (x * x) + (2 : ℝ) • (x * killingOp B x) + (3 : ℝ) • cubicTraceVec B x =
      ((3 / 4 : ℝ) * θ * ((Module.finrank ℝ A : ℝ) + 6)) • (x * x) := by
  obtain ⟨hB, hI, hEx, _⟩ := isExactRadialHsiang_iff.mp h
  obtain ⟨e, he⟩ := exists_orthonormal_basis hB
  let n := Module.finrank ℝ A
  have hsum :
      ∑ i : Fin n,
        ((4 : ℝ) • (e i * (e i * (x * x))) + (8 : ℝ) • (e i * (x * (e i * x))) +
          (8 : ℝ) • (x * (e i * (e i * x))) + (4 : ℝ) • (x * (x * (e i * e i))) +
          (2 : ℝ) • ((x * x) * (e i * e i)) + (4 : ℝ) • ((x * e i) * (x * e i))) =
      ∑ i : Fin n,
        ((3 * θ * B (e i) (e i)) • (x * x) + (12 * θ * B x (e i)) • (x * e i) +
          (3 * θ * B x x) • (e i * e i) + (6 * θ * B (x * x) (e i)) • e i +
          (6 * θ * B (e i * e i) x) • x) :=
    Finset.sum_congr rfl fun i _ ↦ quartic_op_second_variation h x (e i)
  have hsq0 : ∑ i : Fin n, e i * e i = 0 := sum_sq_eq_zero hB hI hEx e he
  have hK2 : ∑ i : Fin n, x * (e i * (e i * x)) = x * killingOp B x := by
    rw [← Finset.mul_sum, sum_mul_mul_eq_killingOp hB hI e he x]
  have hZ1 : ∑ i : Fin n, x * (x * (e i * e i)) = 0 := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, hsq0, mul_zero, mul_zero]
  have hZ2 : ∑ i : Fin n, (x * x) * (e i * e i) = 0 := by rw [← Finset.mul_sum, hsq0, mul_zero]
  have hR1 : ∑ i : Fin n, (3 * θ * B (e i) (e i)) • (x * x) = (3 * θ * (n : ℝ)) • (x * x) := by
    have hdiag : ∀ i : Fin n, B (e i) (e i) = 1 := fun i ↦ by simpa using he i i
    simp only [hdiag, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; congr 1; ring
  have hR2 : ∑ i : Fin n, (12 * θ * B x (e i)) • (x * e i) = (12 * θ) • (x * x) := by
    rw [show ∑ i : Fin n, (12 * θ * B x (e i)) • (x * e i) =
        (12 * θ) • (x * ∑ i : Fin n, B x (e i) • e i) by
      rw [Finset.mul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul_comm, smul_smul]]
    rw [sum_bilin_smul_eq_of_orthonormal e he x]
  have hR4 : ∑ i : Fin n, (6 * θ * B (x * x) (e i)) • e i = (6 * θ) • (x * x) := by
    rw [show ∑ i : Fin n, (6 * θ * B (x * x) (e i)) • e i =
        (6 * θ) • ∑ i : Fin n, B (x * x) (e i) • e i by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _]
    rw [sum_bilin_smul_eq_of_orthonormal e he (x * x)]
  have hR5 : ∑ i : Fin n, (6 * θ * B (e i * e i) x) • x = 0 := by
    rw [← Finset.sum_smul, ← Finset.mul_sum, ← LinearMap.sum_apply, ← map_sum, hsq0, map_zero,
      LinearMap.zero_apply, mul_zero, zero_smul]
  simp only [Finset.sum_add_distrib] at hsum
  rw [hR1, hR2, hR4, hR5] at hsum
  simp only [← Finset.smul_sum, hsq0, smul_zero, hK2, hZ1, hZ2] at hsum
  rw [sum_mul_mul_eq_killingOp hB hI e he (x * x),
    sum_mul_mul_mul_eq_cubicTraceVec hB hI e he x,
    sum_mul_sq_eq_cubicTraceVec hB hI e he x] at hsum
  exact smul_right_injective A (by norm_num : (4 : ℝ) ≠ 0) (by
    change (4 : ℝ) • (killingOp B (x * x) + (2 : ℝ) • (x * killingOp B x) +
      (3 : ℝ) • cubicTraceVec B x) = (4 : ℝ) • (((3 / 4 : ℝ) * θ * ((n : ℝ) + 6)) • (x * x))
    linear_combination (norm := module) hsum)

/-- **Laplacian of the quartic Hsiang identity** (normalized $\theta = 4/3$):
`killingOp B (x * x) + 2 • (x * killingOp B x) + 3 • cubicTraceVec B x =
  (dim A + 6) • (x * x)`. -/
theorem killingOp_laplacian_identity [FiniteDimensional ℝ A] {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) (x : A) :
    killingOp B (x * x) + (2 : ℝ) • (x * killingOp B x) + (3 : ℝ) • cubicTraceVec B x =
      ((Module.finrank ℝ A : ℝ) + 6) • (x * x) := by
  have h0 := killingOp_laplacian_identity_exactRadial ((isNormalizedRadialHsiang_def B).mp h) x
  have hc : (3 / 4 : ℝ) * (4 / 3 : ℝ) * ((Module.finrank ℝ A : ℝ) + 6) =
      (Module.finrank ℝ A : ℝ) + 6 := by ring
  rwa [hc] at h0

end LaplacianIdentity

/-! ### 3. Evaluation at nonzero idempotents and Peirce projections -/

section KillingLambdaDef

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A] [SMulCommClass ℝ A A]

/-- Killing eigenvalue constant $\lambda(c) = \frac{2}{3}(3 n_1(c) + n_2(c) + 1)$ associated to
an idempotent `c`. -/
noncomputable def killingLambda (c : A) : ℝ :=
  (2 / 3 : ℝ) * (3 * (peirceDimNegOne c : ℝ) + (peirceDimNegHalf c : ℝ) + 1)

/-- Definitional unfolding of `HsiangAlgebra.killingLambda`. -/
theorem killingLambda_def (c : A) :
    killingLambda c =
      (2 / 3 : ℝ) * (3 * (peirceDimNegOne c : ℝ) + (peirceDimNegHalf c : ℝ) + 1) := rfl

/-- Strict positivity `0 < killingLambda c` for every `c : A`. -/
theorem killingLambda_pos (c : A) : 0 < killingLambda c := by
  rw [killingLambda_def]; positivity

end KillingLambdaDef

section IdempotentEvaluation

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
  [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]

/-- For a nonzero idempotent `c` in a finite-dimensional normalized radial Hsiang algebra,
`killingBilinForm A c c = (1 / 2) * (3 * n₁ + n₂ + 1)`. -/
theorem killingBilinForm_idempotent_self [FiniteDimensional ℝ A] {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c) :
    killingBilinForm A c c =
      (1 / 2 : ℝ) * (3 * (peirceDimNegOne c : ℝ) + (peirceDimNegHalf c : ℝ) + 1) := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  let e := peirceDecompEquiv hEx hc hcc
  let D2 : (peirceEigenspace c 1 × peirceEigenspace c (-1) ×
      peirceEigenspace c (-1 / 2) × peirceEigenspace c (1 / 2)) →ₗ[ℝ]
      (peirceEigenspace c 1 × peirceEigenspace c (-1) ×
      peirceEigenspace c (-1 / 2) × peirceEigenspace c (1 / 2)) :=
    LinearMap.prodMap ((1 : ℝ) • LinearMap.id)
      (LinearMap.prodMap ((1 : ℝ) • LinearMap.id)
        (LinearMap.prodMap ((1 / 4 : ℝ) • LinearMap.id) ((1 / 4 : ℝ) • LinearMap.id)))
  have hconj : e.conj (LinearMap.mulLeft ℝ c ∘ₗ LinearMap.mulLeft ℝ c) = D2 := by
    apply LinearMap.ext; intro p; apply e.symm.injective
    change e.symm (e (c * (c * e.symm p))) = e.symm (D2 p)
    rw [e.symm_apply_apply, peirceDecompEquiv_symm_apply, peirceDecompEquiv_symm_apply]
    have h1 := (mem_peirceEigenspace_iff c 1 p.1.1).mp p.1.2
    have h2 := (mem_peirceEigenspace_iff c (-1) p.2.1.1).mp p.2.1.2
    have h3 := (mem_peirceEigenspace_iff c (-1 / 2) p.2.2.1.1).mp p.2.2.1.2
    have h4 := (mem_peirceEigenspace_iff c (1 / 2) p.2.2.2.1).mp p.2.2.2.2
    simp only [D2, LinearMap.prodMap_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Submodule.coe_smul, mul_add, mul_smul_comm, h1, h2, h3, h4, smul_smul]
    norm_num
  have htr : killingBilinForm A c c = LinearMap.trace ℝ _ D2 := by
    rw [killingBilinForm_apply, ← hconj, LinearMap.trace_conj']
  have htrD2 : LinearMap.trace ℝ _ D2 =
      (1 : ℝ) * (Module.finrank ℝ (peirceEigenspace c 1) : ℝ) +
      (1 : ℝ) * (peirceDimNegOne c : ℝ) +
      (1 / 4 : ℝ) * (peirceDimNegHalf c : ℝ) +
      (1 / 4 : ℝ) * (peirceDimHalf c : ℝ) := by
    simp only [D2, LinearMap.trace_prodMap', map_smul, LinearMap.trace_id, smul_eq_mul]
    change (1 : ℝ) * (Module.finrank ℝ (peirceEigenspace c 1) : ℝ) +
      ((1 : ℝ) * (peirceDimNegOne c : ℝ) +
      ((1 / 4 : ℝ) * (peirceDimNegHalf c : ℝ) + (1 / 4 : ℝ) * (peirceDimHalf c : ℝ))) = _
    ring
  have hhalf : (peirceDimHalf c : ℝ) + 2 =
      2 * (peirceDimNegOne c : ℝ) + (peirceDimNegHalf c : ℝ) := by
    exact_mod_cast peirceDimHalf_add_two hEx hc hcc
  rw [htr, htrD2, finrank_peirceEigenspace_one hEx hc hcc]; push_cast; linarith

/-- Resolution of `id`, `L(c)`, and `L(c)^2` via the four Peirce orthonormal-basis projections. -/
private lemma peirce_proj_identities {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c) {n₁ n₂ n₃ n₄ : ℕ}
    (b₁ : Module.Basis (Fin n₁) ℝ ↥(peirceEigenspace c 1))
    (hb₁ : ∀ i j, B (b₁ i).1 (b₁ j).1 = if i = j then 1 else 0)
    (b₂ : Module.Basis (Fin n₂) ℝ ↥(peirceEigenspace c (-1)))
    (hb₂ : ∀ i j, B (b₂ i).1 (b₂ j).1 = if i = j then 1 else 0)
    (b₃ : Module.Basis (Fin n₃) ℝ ↥(peirceEigenspace c (-1 / 2)))
    (hb₃ : ∀ i j, B (b₃ i).1 (b₃ j).1 = if i = j then 1 else 0)
    (b₄ : Module.Basis (Fin n₄) ℝ ↥(peirceEigenspace c (1 / 2)))
    (hb₄ : ∀ i j, B (b₄ i).1 (b₄ j).1 = if i = j then 1 else 0) :
    let P1 := orthoProjOfBasis B b₁
    let Pm1 := orthoProjOfBasis B b₂
    let Pmh := orthoProjOfBasis B b₃
    let Ph := orthoProjOfBasis B b₄
    (P1 + Pm1 + Pmh + Ph = LinearMap.id) ∧
    (LinearMap.mulLeft ℝ c = P1 - Pm1 - (1 / 2 : ℝ) • Pmh + (1 / 2 : ℝ) • Ph) ∧
    (LinearMap.mulLeft ℝ c ∘ₗ LinearMap.mulLeft ℝ c =
      (1 / 4 : ℝ) • LinearMap.id + (3 / 4 : ℝ) • P1 + (3 / 4 : ℝ) • Pm1) := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp hEx
  intro P1 Pm1 Pmh Ph
  have hP_on : ∀ {μ ν : ℝ} {m : ℕ} (b : Module.Basis (Fin m) ℝ ↥(peirceEigenspace c ν)),
      (∀ i j, B (b i).1 (b j).1 = if i = j then 1 else 0) →
      ∀ {x : A}, x ∈ peirceEigenspace c μ →
      orthoProjOfBasis B b x = if μ = ν then x else 0 := by
    intro μ ν m b hb x hx
    by_cases hμν : μ = ν
    · subst hμν; simp [orthoProjOfBasis_apply_of_mem hB b hb hx]
    · simp only [hμν, ↓reduceIte]
      exact orthoProjOfBasis_apply_of_ortho B b fun s hs ↦
        peirce_orthog_of_ne hI c (Ne.symm hμν) hs hx
  have hdecomp : ∀ x : A, (P1 x + Pm1 x + Pmh x + Ph x = x) ∧
      (c * x = P1 x - Pm1 x - (1 / 2 : ℝ) • Pmh x + (1 / 2 : ℝ) • Ph x) ∧
      (c * (c * x) = (1 / 4 : ℝ) • x + (3 / 4 : ℝ) • P1 x + (3 / 4 : ℝ) • Pm1 x) := by
    intro x
    obtain ⟨p, hx, _⟩ := peirce_decomp_exactRadialHsiang hEx hc hcc x
    have h1 : P1 x = p.1.1 := by
      rw [hx]; simp only [map_add, P1, hP_on b₁ hb₁ p.1.2, hP_on b₁ hb₁ p.2.1.2,
        hP_on b₁ hb₁ p.2.2.1.2, hP_on b₁ hb₁ p.2.2.2.2]; norm_num
    have h2 : Pm1 x = p.2.1.1 := by
      rw [hx]; simp only [map_add, Pm1, hP_on b₂ hb₂ p.1.2, hP_on b₂ hb₂ p.2.1.2,
        hP_on b₂ hb₂ p.2.2.1.2, hP_on b₂ hb₂ p.2.2.2.2]; norm_num
    have h3 : Pmh x = p.2.2.1.1 := by
      rw [hx]; simp only [map_add, Pmh, hP_on b₃ hb₃ p.1.2, hP_on b₃ hb₃ p.2.1.2,
        hP_on b₃ hb₃ p.2.2.1.2, hP_on b₃ hb₃ p.2.2.2.2]; norm_num
    have h4 : Ph x = p.2.2.2.1 := by
      rw [hx]; simp only [map_add, Ph, hP_on b₄ hb₄ p.1.2, hP_on b₄ hb₄ p.2.1.2,
        hP_on b₄ hb₄ p.2.2.1.2, hP_on b₄ hb₄ p.2.2.2.2]; norm_num
    have hc1 := (mem_peirceEigenspace_iff c 1 p.1.1).mp p.1.2
    have hc2 := (mem_peirceEigenspace_iff c (-1) p.2.1.1).mp p.2.1.2
    have hc3 := (mem_peirceEigenspace_iff c (-1 / 2) p.2.2.1.1).mp p.2.2.1.2
    have hc4 := (mem_peirceEigenspace_iff c (1 / 2) p.2.2.2.1).mp p.2.2.2.2
    have hcx : c * x = p.1.1 - p.2.1.1 - (1 / 2 : ℝ) • p.2.2.1.1 + (1 / 2 : ℝ) • p.2.2.2.1 := by
      rw [hx, mul_add, mul_add, mul_add, hc1, hc2, hc3, hc4]; module
    refine ⟨by rw [h1, h2, h3, h4, ← hx], by rw [h1, h2, h3, h4, hcx], ?_⟩
    rw [h1, h2, hcx]; conv_rhs => rw [hx]
    simp only [mul_add, mul_sub, mul_smul_comm, hc1, hc2, hc3, hc4]; module
  exact ⟨LinearMap.ext fun x ↦ (hdecomp x).1,
    LinearMap.ext fun x ↦ (hdecomp x).2.1,
    LinearMap.ext fun x ↦ (hdecomp x).2.2⟩

/-- Trace of `P₁ ∘ L(w)` equals `(4 / 3) * B c w`. -/
private lemma trace_peirceProjOne_comp_mulLeft [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} (h : IsNormalizedRadialHsiang B)
    {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₁ : Module.Basis ι ℝ ↥(peirceEigenspace c 1))
    (hb₁ : ∀ i j, B (b₁ i).1 (b₁ j).1 = if i = j then 1 else 0) (w : A) :
    LinearMap.trace ℝ A (orthoProjOfBasis B b₁ ∘ₗ LinearMap.mulLeft ℝ w) =
      (4 / 3 : ℝ) * B c w := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp hEx
  rw [trace_orthoProjOfBasis_comp B b₁ (LinearMap.mulLeft ℝ w)]
  have hterm : ∀ i : ι, B (b₁ i).1 (w * (b₁ i).1) = (4 / 3 : ℝ) * B c w := by
    intro i
    have hspan : (b₁ i).1 ∈ Submodule.span ℝ {c} :=
      peirceEigenspace_one_eq_span hEx hc hcc ▸ (b₁ i).2
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hspan
    have hnorm : B (b₁ i).1 (b₁ i).1 = 1 := by simpa using hb₁ i i
    have hα2 : α * α = 4 / 3 := by
      rw [← hα, B.smul_left, B.smul_right, h.idempotent_norm hc hcc] at hnorm
      linarith
    have hBcw : B c (w * c) = B c w := by
      rw [mul_comm w c, ← ((isInvariantMetric_def B).mp hI).2 c c w, hcc]
    rw [← hα, mul_smul_comm, B.smul_left, B.smul_right, hBcw]
    calc α * (α * B c w) = (α * α) * B c w := by ring
      _ = (4 / 3 : ℝ) * B c w := by rw [hα2]
  have hcard : Fintype.card ι = 1 := by
    rw [← Module.finrank_eq_card_basis b₁, finrank_peirceEigenspace_one hEx hc hcc]
  calc ∑ i : ι, B (b₁ i).1 (LinearMap.mulLeft ℝ w (b₁ i).1)
      = ∑ _i : ι, ((4 / 3 : ℝ) * B c w) := Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = (4 / 3 : ℝ) * B c w := by simp [Finset.sum_const, hcard]

/-- Trace of `P_{-1} ∘ L(w)` equals `-(4 / 3) * n₁(c) * B c w`. -/
private lemma trace_peirceProjNegOne_comp_mulLeft [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} (h : IsNormalizedRadialHsiang B)
    {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₂ : Module.Basis ι ℝ ↥(peirceEigenspace c (-1)))
    (hb₂ : ∀ i j, B (b₂ i).1 (b₂ j).1 = if i = j then 1 else 0) (w : A) :
    LinearMap.trace ℝ A (orthoProjOfBasis B b₂ ∘ₗ LinearMap.mulLeft ℝ w) =
      -(4 / 3 : ℝ) * (peirceDimNegOne c : ℝ) * B c w := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨_, hI, _, _⟩ := isExactRadialHsiang_iff.mp hEx
  rw [trace_orthoProjOfBasis_comp B b₂ (LinearMap.mulLeft ℝ w)]
  have hterm : ∀ i : ι, B (b₂ i).1 (w * (b₂ i).1) = -(4 / 3 : ℝ) * B c w := by
    intro i
    have hnorm : B (b₂ i).1 (b₂ i).1 = 1 := by simpa using hb₂ i i
    have hsq : (b₂ i).1 * (b₂ i).1 = -(4 / 3 : ℝ) • c := by
      have h0 := mul_self_of_mem_peirceNegOne hEx hc hcc (b₂ i).2
      rw [hnorm, mul_one] at h0; simpa [neg_smul] using h0
    calc B (b₂ i).1 (w * (b₂ i).1)
        = B ((b₂ i).1 * (b₂ i).1) w := by
            rw [mul_comm w (b₂ i).1, ← ((isInvariantMetric_def B).mp hI).2 (b₂ i).1 (b₂ i).1 w]
      _ = B (-(4 / 3 : ℝ) • c) w := by rw [hsq]
      _ = -(4 / 3 : ℝ) * B c w := B.smul_left _ _ _
  have hcard : Fintype.card ι = peirceDimNegOne c :=
    (Module.finrank_eq_card_basis b₂).symm
  calc ∑ i : ι, B (b₂ i).1 (LinearMap.mulLeft ℝ w (b₂ i).1)
      = ∑ _i : ι, (-(4 / 3 : ℝ) * B c w) := Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = -(4 / 3 : ℝ) * (peirceDimNegOne c : ℝ) * B c w := by
          simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]; ring

/-- Evaluation of `cubicTraceVec B` at any nonzero idempotent `c`:
`cubicTraceVec B c = (1 - (peirceDimNegOne c : ℝ)) • c`. -/
theorem cubicTraceVec_idempotent [FiniteDimensional ℝ A] {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c) :
    cubicTraceVec B c = (1 - (peirceDimNegOne c : ℝ)) • c := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨hB, _, hExact, _⟩ := isExactRadialHsiang_iff.mp hEx
  obtain ⟨b₁, hb₁⟩ := exists_submodule_orthonormal_basis hB (peirceEigenspace c 1)
  obtain ⟨b₂, hb₂⟩ := exists_submodule_orthonormal_basis hB (peirceEigenspace c (-1))
  obtain ⟨b₃, hb₃⟩ := exists_submodule_orthonormal_basis hB (peirceEigenspace c (-1 / 2))
  obtain ⟨b₄, hb₄⟩ := exists_submodule_orthonormal_basis hB (peirceEigenspace c (1 / 2))
  have hL2 := (peirce_proj_identities h hc hcc b₁ hb₁ b₂ hb₂ b₃ hb₃ b₄ hb₄).2.2
  apply hB.ext_left
  intro w
  rw [bilin_cubicTraceVec_left hB, B.smul_left, hL2, LinearMap.add_comp, LinearMap.add_comp,
    LinearMap.smul_comp, LinearMap.smul_comp, LinearMap.smul_comp, LinearMap.id_comp, map_add,
    map_add, map_smul, map_smul, map_smul, ((isExact_def (A := A)).mp hExact) w,
    trace_peirceProjOne_comp_mulLeft h hc hcc b₁ hb₁ w,
    trace_peirceProjNegOne_comp_mulLeft h hc hcc b₂ hb₂ w]
  simp only [smul_eq_mul]
  ring

/-- Idempotent evaluation of the Laplacian identity:
`killingOp B c + 2 • (c * killingOp B c) = (2 * (3 * n₁ + n₂ + 1)) • c`. -/
theorem killingOp_idempotent_add_two_mul [FiniteDimensional ℝ A] {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c) :
    killingOp B c + (2 : ℝ) • (c * killingOp B c) =
      (2 * (3 * (peirceDimNegOne c : ℝ) + (peirceDimNegHalf c : ℝ) + 1)) • c := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  have hlap := killingOp_laplacian_identity h c
  rw [hcc, cubicTraceVec_idempotent h hc hcc] at hlap
  have hdim : (Module.finrank ℝ A : ℝ) + 1 =
      3 * (peirceDimNegOne c : ℝ) + 2 * (peirceDimNegHalf c : ℝ) := by
    exact_mod_cast finrank_add_one_eq_peirceDims hEx hc hcc
  have hcoeff : ((Module.finrank ℝ A : ℝ) + 6) - 3 * (1 - (peirceDimNegOne c : ℝ)) =
      2 * (3 * (peirceDimNegOne c : ℝ) + (peirceDimNegHalf c : ℝ) + 1) := by linarith
  have hsub : killingOp B c + (2 : ℝ) • (c * killingOp B c) =
      (((Module.finrank ℝ A : ℝ) + 6) - 3 * (1 - (peirceDimNegOne c : ℝ))) • c := by
    linear_combination (norm := module) hlap
  rwa [hcoeff] at hsub

/-- Peirce decomposition of `killingOp B c`: the defect `killingOp B c - killingLambda c • c`
lies purely in `peirceEigenspace c (-1 / 2)`. -/
theorem killingOp_idempotent_eq_add_negHalf [FiniteDimensional ℝ A] {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c) :
    killingOp B c - killingLambda c • c ∈ peirceEigenspace c (-1 / 2) := by
  rw [mem_peirceEigenspace_iff]
  have hadd := killingOp_idempotent_add_two_mul h hc hcc
  have hmul : c * (killingOp B c - killingLambda c • c) =
      c * killingOp B c - killingLambda c • c := by rw [mul_sub, mul_smul_comm, hcc]
  rw [hmul, killingLambda_def]
  linear_combination (norm := module) (1 / 2 : ℝ) • hadd

end IdempotentEvaluation

/-! ### 4. Hidden Jordan trace bridge and eigenvector theorem for idempotents -/

section HiddenJordanTraceBridge

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
  [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]

/-- Block-diagonal trace formula for an endomorphism of a product of finite-dimensional real vector
spaces: `tr(T) = tr(fst ∘ T ∘ inl) + tr(snd ∘ T ∘ inr)`. -/
private lemma trace_prod_end {M N : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
    (T : Module.End ℝ (M × N)) :
    LinearMap.trace ℝ (M × N) T =
      LinearMap.trace ℝ M ((LinearMap.fst ℝ M N).comp (T.comp (LinearMap.inl ℝ M N))) +
      LinearMap.trace ℝ N ((LinearMap.snd ℝ M N).comp (T.comp (LinearMap.inr ℝ M N))) := by
  have hid : LinearMap.inl ℝ M N ∘ₗ LinearMap.fst ℝ M N +
      LinearMap.inr ℝ M N ∘ₗ LinearMap.snd ℝ M N = LinearMap.id := by ext x <;> simp
  calc LinearMap.trace ℝ (M × N) T
      = LinearMap.trace ℝ (M × N) (T ∘ₗ LinearMap.id) := by rw [LinearMap.comp_id]
    _ = LinearMap.trace ℝ (M × N)
          ((T ∘ₗ LinearMap.inl ℝ M N) ∘ₗ LinearMap.fst ℝ M N +
           (T ∘ₗ LinearMap.inr ℝ M N) ∘ₗ LinearMap.snd ℝ M N) := by
          rw [← hid, LinearMap.comp_add, LinearMap.comp_assoc, LinearMap.comp_assoc]
    _ = LinearMap.trace ℝ M ((LinearMap.fst ℝ M N).comp (T.comp (LinearMap.inl ℝ M N))) +
        LinearMap.trace ℝ N ((LinearMap.snd ℝ M N).comp (T.comp (LinearMap.inr ℝ M N))) := by
          rw [map_add, LinearMap.trace_comp_comm' (LinearMap.fst ℝ M N),
            LinearMap.trace_comp_comm' (LinearMap.snd ℝ M N)]

/-- Killing pairing with `v ∈ A_c(-1/2)` equals `-2` times the operator trace of `v` in the
hidden Euclidean Jordan algebra `HiddenJordanAlg h hc hcc`. -/
theorem killingBilinForm_idempotent_peirceNegHalf [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} (h : IsNormalizedRadialHsiang B)
    {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {v : A} (hv : v ∈ peirceEigenspace c (-1 / 2)) :
    killingBilinForm A c v =
      -2 * LinearMap.trace ℝ (HiddenJordanAlg h hc hcc)
        (LinearMap.mulLeft ℝ (⟨v, Submodule.mem_sup_right hv⟩ : HiddenJordanAlg h hc hcc)) := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨hB, hI, hExact, _⟩ := isExactRadialHsiang_iff.mp hEx
  have hc1 : c ∈ peirceEigenspace c 1 := (mem_peirceEigenspace_iff c 1 c).mpr (by simpa using hcc)
  have hBcv : B c v = 0 := peirce_orthog_of_ne hI c (by norm_num) hc1 hv
  have hBvc : B v c = 0 := by rw [hB.symm v c, hBcv]
  obtain ⟨b₁, hb₁⟩ := exists_submodule_orthonormal_basis hB (peirceEigenspace c 1)
  obtain ⟨b₂, hb₂⟩ := exists_submodule_orthonormal_basis hB (peirceEigenspace c (-1))
  obtain ⟨b₃, hb₃⟩ := exists_submodule_orthonormal_basis hB (peirceEigenspace c (-1 / 2))
  obtain ⟨b₄, hb₄⟩ := exists_submodule_orthonormal_basis hB (peirceEigenspace c (1 / 2))
  obtain ⟨hId, hLc, _⟩ := peirce_proj_identities h hc hcc b₁ hb₁ b₂ hb₂ b₃ hb₃ b₄ hb₄
  let P1 := orthoProjOfBasis B b₁
  let Pm1 := orthoProjOfBasis B b₂
  let Pmh := orthoProjOfBasis B b₃
  let Ph := orthoProjOfBasis B b₄
  have htr1 : LinearMap.trace ℝ A (P1 ∘ₗ LinearMap.mulLeft ℝ v) = 0 := by
    rw [trace_peirceProjOne_comp_mulLeft h hc hcc b₁ hb₁ v, hBcv, mul_zero]
  have htrm1 : LinearMap.trace ℝ A (Pm1 ∘ₗ LinearMap.mulLeft ℝ v) = 0 := by
    rw [trace_peirceProjNegOne_comp_mulLeft h hc hcc b₂ hb₂ v, hBcv, mul_zero]
  have htr_sum : LinearMap.trace ℝ A (Pmh ∘ₗ LinearMap.mulLeft ℝ v) +
      LinearMap.trace ℝ A (Ph ∘ₗ LinearMap.mulLeft ℝ v) = 0 := by
    have h0 : LinearMap.trace ℝ A (LinearMap.id ∘ₗ LinearMap.mulLeft ℝ v) = 0 := by
      rw [LinearMap.id_comp]; exact ((isExact_def (A := A)).mp hExact) v
    rw [← hId, LinearMap.add_comp, LinearMap.add_comp, LinearMap.add_comp,
      map_add, map_add, map_add, htr1, htrm1, zero_add, zero_add] at h0
    exact h0
  have hkill_eq : killingBilinForm A c v = -LinearMap.trace ℝ A (Pmh ∘ₗ LinearMap.mulLeft ℝ v) := by
    rw [killingBilinForm_apply, hLc, LinearMap.add_comp, LinearMap.sub_comp, LinearMap.sub_comp,
      LinearMap.smul_comp, LinearMap.smul_comp, map_add, map_sub, map_sub, map_smul, map_smul,
      htr1, htrm1]
    simp only [smul_eq_mul]
    linarith
  let J := HiddenJordanAlg h hc hcc
  let S := peirceEigenspace c (-1 / 2)
  have hdecomp_mem : ∀ x : J, x.val - (B x.val ((2 : ℝ) • c) / 3) • ((2 : ℝ) • c) ∈ S := by
    intro x
    obtain ⟨r, w, hw, hxw⟩ := (mem_hidden_iff_exists h hc hcc x.val).mp x.mem
    have hBx : B x.val ((2 : ℝ) • c) = 3 * r := by
      rw [hxw, B.add_left, B.smul_left, hiddenUnit_norm_sq h hc hcc, B.smul_right,
        peirce_orthog_of_ne hI c (by norm_num) hw hc1, mul_zero, add_zero]; ring
    have heq : x.val - (B x.val ((2 : ℝ) • c) / 3) • ((2 : ℝ) • c) = w := by
      rw [hBx, show 3 * r / 3 = r by ring, hxw]; module
    rwa [heq]
  let eqv : J ≃ₗ[ℝ] ℝ × S :=
    { toFun := fun x ↦ (B x.val ((2 : ℝ) • c) / 3,
        ⟨x.val - (B x.val ((2 : ℝ) • c) / 3) • ((2 : ℝ) • c), hdecomp_mem x⟩)
      invFun := fun p ↦ ⟨p.1 • ((2 : ℝ) • c) + p.2.1,
        (mem_hidden_iff_exists h hc hcc _).mpr ⟨p.1, p.2.1, p.2.2, rfl⟩⟩
      map_add' := fun x y ↦ Prod.ext
        (by
          change B (x.val + y.val) ((2 : ℝ) • c) / 3 =
            B x.val ((2 : ℝ) • c) / 3 + B y.val ((2 : ℝ) • c) / 3
          rw [B.add_left, add_div])
        (Subtype.ext <| by
          change (x.val + y.val) - (B (x.val + y.val) ((2 : ℝ) • c) / 3) • ((2 : ℝ) • c) =
            (x.val - (B x.val ((2 : ℝ) • c) / 3) • ((2 : ℝ) • c)) +
              (y.val - (B y.val ((2 : ℝ) • c) / 3) • ((2 : ℝ) • c))
          rw [B.add_left, add_div]; module)
      map_smul' := fun r x ↦ Prod.ext
        (by
          change B (r • x.val) ((2 : ℝ) • c) / 3 = r * (B x.val ((2 : ℝ) • c) / 3)
          rw [B.smul_left]; ring)
        (Subtype.ext <| by
          change r • x.val - (B (r • x.val) ((2 : ℝ) • c) / 3) • ((2 : ℝ) • c) =
            r • (x.val - (B x.val ((2 : ℝ) • c) / 3) • ((2 : ℝ) • c))
          rw [B.smul_left, mul_div_assoc]; module)
      left_inv := fun x ↦ HiddenJordanAlg.ext <| by
        change (B x.val _ / 3) • _ + (x.val - (B x.val _ / 3) • _) = x.val
        module
      right_inv := fun p ↦ by
        have hBp : B (p.1 • ((2 : ℝ) • c) + p.2.1) ((2 : ℝ) • c) = 3 * p.1 := by
          rw [B.add_left, B.smul_left, hiddenUnit_norm_sq h hc hcc, B.smul_right,
            peirce_orthog_of_ne hI c (by norm_num) p.2.2 hc1, mul_zero, add_zero]; ring
        refine Prod.ext (by change B _ _ / 3 = p.1; rw [hBp]; ring) (Subtype.ext ?_)
        change (p.1 • ((2 : ℝ) • c) + p.2.1) - (B _ _ / 3) • _ = p.2.1
        rw [hBp, mul_div_cancel_left₀ _ (by norm_num)]; module }
  let vJ : J := ⟨v, Submodule.mem_sup_right hv⟩
  let T : Module.End ℝ (ℝ × S) := eqv.conj (LinearMap.mulLeft ℝ vJ)
  have htrJ : LinearMap.trace ℝ J (LinearMap.mulLeft ℝ vJ) =
      LinearMap.trace ℝ ℝ ((LinearMap.fst ℝ ℝ S).comp (T.comp (LinearMap.inl ℝ ℝ S))) +
      LinearMap.trace ℝ S ((LinearMap.snd ℝ ℝ S).comp (T.comp (LinearMap.inr ℝ ℝ S))) := by
    rw [← LinearMap.trace_conj' (LinearMap.mulLeft ℝ vJ) eqv]; exact trace_prod_end T
  have htop : (LinearMap.fst ℝ ℝ S).comp (T.comp (LinearMap.inl ℝ ℝ S)) = 0 := by
    ext
    have hmul : hiddenMul B c v ((1 : ℝ) • ((2 : ℝ) • c)) = v := by
      rw [one_smul, hiddenMul_unit_right h hc hcc (Submodule.mem_sup_right hv)]
    change B (hiddenMul B c v ((1 : ℝ) • ((2 : ℝ) • c) + 0)) ((2 : ℝ) • c) / 3 = 0
    rw [add_zero, hmul, B.smul_right, hBvc]; ring
  let g : Module.End ℝ S := (LinearMap.snd ℝ ℝ S).comp (T.comp (LinearMap.inr ℝ ℝ S))
  have hg_apply : ∀ w : S, (g w).1 = (1 / 2 : ℝ) • (v * w.1 + (2 / 3 * B v w.1) • c) := by
    intro w
    have hhm : hiddenMul B c v w.1 =
        (1 / 3 * B v w.1) • ((2 : ℝ) • c) + (1 / 2 : ℝ) • (v * w.1 + (2 / 3 * B v w.1) • c) := by
      simpa using hiddenMul_decomp h hc hcc 0 0 hv w.2
    have hrem_mem : v * w.1 + (2 / 3 * B v w.1) • c ∈ S := by
      have h0 := mul_add_mem_peirceNegHalf hEx hc hcc hv w.2
      rwa [show (1 / 2 : ℝ) * (4 / 3 : ℝ) * B v w.1 = 2 / 3 * B v w.1 by ring] at h0
    have hBhm : B (hiddenMul B c v w.1) ((2 : ℝ) • c) / 3 = 1 / 3 * B v w.1 := by
      rw [hhm, B.add_left, B.smul_left, hiddenUnit_norm_sq h hc hcc, B.smul_left, B.smul_right,
        peirce_orthog_of_ne hI c (by norm_num) hrem_mem hc1, mul_zero, mul_zero, add_zero]; ring
    change hiddenMul B c v ((0 : ℝ) • ((2 : ℝ) • c) + w.1) -
      (B (hiddenMul B c v ((0 : ℝ) • ((2 : ℝ) • c) + w.1)) ((2 : ℝ) • c) / 3) •
        ((2 : ℝ) • c) = _
    rw [zero_smul, zero_add, hBhm, hhm]; module
  let BS : LinearMap.BilinForm ℝ ↥S := B.comp S.subtype S.subtype
  have htr_g : LinearMap.trace ℝ S g = (1 / 2 : ℝ) * LinearMap.trace ℝ A
      (Pmh ∘ₗ LinearMap.mulLeft ℝ v) := by
    rw [trace_orthoProjOfBasis_comp B b₃ (LinearMap.mulLeft ℝ v),
      trace_eq_sum_bilin_of_orthonormal (B := BS) b₃ hb₃ g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change B (g (b₃ i)).1 (b₃ i).1 = (1 / 2 : ℝ) * B (b₃ i).1 (v * (b₃ i).1)
    rw [hB.symm (g (b₃ i)).1 (b₃ i).1, hg_apply (b₃ i), B.smul_right, B.add_right, B.smul_right,
      peirce_orthog_of_ne hI c (by norm_num) (b₃ i).2 hc1, mul_zero, add_zero]
  rw [htrJ, htop, map_zero, zero_add]
  change killingBilinForm A c v = -2 * LinearMap.trace ℝ S g
  rw [hkill_eq, htr_g]; ring

/-- In a simple `HiddenJordanAlg h hc hcc` with `0 < peirceDimNegHalf c`, every traceless element
`v ∈ A_c(-1/2)` has zero operator trace in `HiddenJordanAlg h hc hcc`. -/
private lemma trace_mulLeft_hiddenJordan_eq_zero_of_simple [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} (h : IsNormalizedRadialHsiang B)
    {c : A} (hc : c ≠ 0) (hcc : c * c = c) (hn2 : 0 < peirceDimNegHalf c)
    (hS : CommJordan.IsSimpleEuclideanJordan (HiddenJordanAlg h hc hcc))
    {v : A} (hv : v ∈ peirceEigenspace c (-1 / 2)) :
    LinearMap.trace ℝ (HiddenJordanAlg h hc hcc)
      (LinearMap.mulLeft ℝ (⟨v, Submodule.mem_sup_right hv⟩ : HiddenJordanAlg h hc hcc)) = 0 := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨_, hI, _, _⟩ := isExactRadialHsiang_iff.mp hEx
  let J := HiddenJordanAlg h hc hcc
  let vJ : J := ⟨v, Submodule.mem_sup_right hv⟩
  obtain ⟨F, α, hvJ⟩ := CommJordan.exists_jordanFrame_spectral_decomp_rank vJ
  let c₀ : J := F.idem ⟨0, CommJordan.jordanRank_pos⟩
  have hc₀ : CommJordan.IsPrimitiveIdempotent c₀ := F.isPrimitive ⟨0, CommJordan.jordanRank_pos⟩
  have hsum_α : ∑ i : Fin (CommJordan.jordanRank J), α i = 0 := by
    have hc1 : c ∈ peirceEigenspace c 1 := (mem_peirceEigenspace_iff c 1 c).mpr (by simpa using hcc)
    have hinner0 : ⟪vJ, (1 : J)⟫_ℝ = 0 := by
      change B v ((2 : ℝ) • c) = 0
      rw [B.smul_right, peirce_orthog_of_ne hI c (by norm_num) hv hc1, mul_zero]
    rw [hvJ, sum_inner] at hinner0
    have hterm : ∀ i : Fin (CommJordan.jordanRank J), ⟪α i • F.idem i, (1 : J)⟫_ℝ = α i := by
      intro i
      rw [real_inner_smul_left]
      have h1 : ⟪F.idem i, (1 : J)⟫_ℝ = 1 := by
        calc ⟪F.idem i, (1 : J)⟫_ℝ
            = ⟪F.idem i * F.idem i, (1 : J)⟫_ℝ := by rw [(F.idem_isIdempotent i).eq]
          _ = ⟪F.idem i, F.idem i * (1 : J)⟫_ℝ :=
                CommJordan.EuclideanJordanAlgebra.inner_mul_assoc _ _ _
          _ = B (F.idem i).val (F.idem i).val := by rw [mul_one]; rfl
          _ = 1 := HiddenJordanAlg.inner_self_eq_one_of_isPrimitive_simple hn2 hS (F.isPrimitive i)
      rw [h1, mul_one]
    simpa only [hterm] using hinner0
  have hLsum : LinearMap.mulLeft ℝ vJ =
      ∑ i : Fin (CommJordan.jordanRank J), α i • LinearMap.mulLeft ℝ (F.idem i) := by
    ext x
    simp only [LinearMap.mulLeft_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      hvJ, Finset.sum_mul, smul_mul_assoc]
  rw [hLsum, map_sum]
  calc ∑ i, LinearMap.trace ℝ J (α i • LinearMap.mulLeft ℝ (F.idem i))
      = ∑ i, α i * LinearMap.trace ℝ J (LinearMap.mulLeft ℝ c₀) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [map_smul, smul_eq_mul,
              CommJordan.trace_mulLeft_eq_of_isPrimitive_simple hS (F.isPrimitive i) hc₀]
    _ = (∑ i, α i) * LinearMap.trace ℝ J (LinearMap.mulLeft ℝ c₀) := (Finset.sum_mul _ _ _).symm
    _ = 0 := by rw [hsum_α, zero_mul]

/-- **Idempotent eigenvector theorem for the Killing operator**: if `peirceDimNegHalf c = 0` or
`HiddenJordanAlg h hc hcc` is simple, then `killingOp B c = killingLambda c • c`. -/
theorem killingOp_idempotent_eq_smul [FiniteDimensional ℝ A] {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    (hS : peirceDimNegHalf c = 0 ∨ CommJordan.IsSimpleEuclideanJordan (HiddenJordanAlg h hc hcc)) :
    killingOp B c = killingLambda c • c := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp hEx
  have hdef_mem : killingOp B c - killingLambda c • c ∈ peirceEigenspace c (-1 / 2) :=
    killingOp_idempotent_eq_add_negHalf h hc hcc
  by_cases hn2 : peirceDimNegHalf c = 0
  · have hbot : peirceEigenspace c (-1 / 2) = ⊥ := Submodule.finrank_eq_zero.mp hn2
    rw [hbot, Submodule.mem_bot] at hdef_mem
    exact sub_eq_zero.mp hdef_mem
  · have hsimple := hS.resolve_left hn2
    have hn2_pos : 0 < peirceDimNegHalf c := Nat.pos_of_ne_zero hn2
    set w : A := killingOp B c - killingLambda c • c
    have hc1 : c ∈ peirceEigenspace c 1 := (mem_peirceEigenspace_iff c 1 c).mpr (by simpa using hcc)
    have hBcw : B c w = 0 := peirce_orthog_of_ne hI c (by norm_num) hc1 hdef_mem
    have hBKw : B (killingOp B c) w = 0 := by
      rw [bilin_killingOp_left hB, killingBilinForm_idempotent_peirceNegHalf h hc hcc hdef_mem,
        trace_mulLeft_hiddenJordan_eq_zero_of_simple h hc hcc hn2_pos hsimple hdef_mem, mul_zero]
    have hBww : B w w = 0 := by
      change B (killingOp B c - killingLambda c • c) w = 0
      rw [B.sub_left, B.smul_left, hBKw, hBcw, mul_zero, sub_zero]
    exact sub_eq_zero.mp ((hB.self_eq_zero_iff w).mp hBww)

end HiddenJordanTraceBridge

/-! ### 5. Killing-metrizability theorem for algebras with simple hidden Jordan algebras -/

section KillingMetrizability

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
  [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]

/-- Helper: given a nonzero idempotent `c'` with `killingLambda c' = lam₀` and a nonzero
`u ∈ A_{c'}(-1)`, produces two nonzero idempotents `c₁, c₂` with `c₁ + c₂ = -c'`,
`killingLambda c₁ = lam₀`, `killingLambda c₂ = lam₀`, and shows `killingOp B u = lam₀ • u`. -/
private lemma twin_idempotents_of_peirceNegOne [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} (h : IsNormalizedRadialHsiang B)
    (hsimple : ∀ (c' : A) (hc' : c' ≠ 0) (hc'c' : c' * c' = c'),
      peirceDimNegHalf c' = 0 ∨ CommJordan.IsSimpleEuclideanJordan (HiddenJordanAlg h hc' hc'c'))
    {lam₀ : ℝ} {c' : A} (hc' : c' ≠ 0) (hc'c' : c' * c' = c') (hlam : killingLambda c' = lam₀)
    {u : A} (hu : u ∈ peirceEigenspace c' (-1)) (hu0 : u ≠ 0) :
    (killingOp B u = lam₀ • u) ∧
      ∃ c₁ c₂ : A, c₁ ≠ 0 ∧ c₁ * c₁ = c₁ ∧ killingLambda c₁ = lam₀ ∧
        c₂ ≠ 0 ∧ c₂ * c₂ = c₂ ∧ killingLambda c₂ = lam₀ ∧ c₁ + c₂ = -c' := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp hEx
  have hBuu_pos : 0 < B u u := hB.pos hu0
  let s : ℝ := Real.sqrt ((3 / 4 : ℝ) / B u u)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s * s = (3 / 4 : ℝ) / B u u := Real.mul_self_sqrt (by positivity)
  let u' : A := s • u
  have hu'_mem : u' ∈ peirceEigenspace c' (-1) := Submodule.smul_mem _ s hu
  have hBu' : B u' u' = 3 / 4 := by
    simp only [u', B.smul_left, B.smul_right]
    calc s * (s * B u u) = (s * s) * B u u := by ring
      _ = 3 / 4 := by rw [hs_sq, div_mul_cancel₀ _ (ne_of_gt hBuu_pos)]
  let c₁ : A := -(1 / 2 : ℝ) • c' + (Real.sqrt 3 / 2) • u'
  let c₂ : A := -(1 / 2 : ℝ) • c' + (Real.sqrt 3 / 2) • (-u')
  obtain ⟨hc₁, hc₁c₁⟩ := idempotent_of_mem_peirceNegOne h hc' hc'c' hu'_mem hBu'
  obtain ⟨hc₂, hc₂c₂⟩ :=
    idempotent_of_mem_peirceNegOne h hc' hc'c' (Submodule.neg_mem _ hu'_mem) (by simp [hBu'])
  have hsum_c : c₁ + c₂ = -c' := by dsimp only [c₁, c₂]; module
  have hKc' : killingOp B c' = lam₀ • c' :=
    hlam ▸ killingOp_idempotent_eq_smul h hc' hc'c' (hsimple c' hc' hc'c')
  have hKc₁ : killingOp B c₁ = killingLambda c₁ • c₁ :=
    killingOp_idempotent_eq_smul h hc₁ hc₁c₁ (hsimple c₁ hc₁ hc₁c₁)
  have hKc₂ : killingOp B c₂ = killingLambda c₂ • c₂ :=
    killingOp_idempotent_eq_smul h hc₂ hc₂c₂ (hsimple c₂ hc₂ hc₂c₂)
  have hlin : (-(1 / 2 : ℝ) * (killingLambda c₁ + killingLambda c₂) + lam₀) • c' +
      ((Real.sqrt 3 / 2) * (killingLambda c₁ - killingLambda c₂)) • u' = 0 := by
    have hKsum := congrArg (killingOp B) hsum_c
    rw [map_add, map_neg, hKc₁, hKc₂, hKc'] at hKsum
    dsimp only [c₁, c₂] at hKsum
    linear_combination (norm := module) hKsum
  have hc'1 : c' ∈ peirceEigenspace c' 1 :=
    (mem_peirceEigenspace_iff c' 1 c').mpr (by simpa using hc'c')
  have hBc'u' : B c' u' = 0 := peirce_orthog_of_ne hI c' (by norm_num) hc'1 hu'_mem
  have hBu'c' : B u' c' = 0 := by rw [hB.symm u' c', hBc'u']
  have hBc' : B c' c' = 3 / 4 := h.idempotent_norm hc' hc'c'
  have hpair_c :
      (-(1 / 2 : ℝ) * (killingLambda c₁ + killingLambda c₂) + lam₀) * (3 / 4 : ℝ) = 0 := by
    have hp := congrArg (fun z ↦ B z c') hlin
    simpa only [map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, smul_eq_mul, hBc', hBu'c', mul_zero, add_zero] using hp
  have hpair_u :
      ((Real.sqrt 3 / 2) * (killingLambda c₁ - killingLambda c₂)) * (3 / 4 : ℝ) = 0 := by
    have hp := congrArg (fun z ↦ B z u') hlin
    simpa only [map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, smul_eq_mul, hBc'u', hBu', mul_zero, zero_add] using hp
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hdiff0 : killingLambda c₁ - killingLambda c₂ = 0 := by
    have h1 : (Real.sqrt 3 / 2) * (killingLambda c₁ - killingLambda c₂) = 0 := by linarith
    exact (mul_eq_zero.mp h1).resolve_left (div_ne_zero hsqrt3_ne (by norm_num))
  have hlam1 : killingLambda c₁ = lam₀ := by linarith
  have hlam2 : killingLambda c₂ = lam₀ := by linarith
  have hKu' : killingOp B u' = lam₀ • u' := by
    have hsub : c₁ - c₂ = (Real.sqrt 3) • u' := by dsimp only [c₁, c₂]; module
    have hKsub := congrArg (killingOp B) hsub
    rw [map_sub, map_smul, hKc₁, hKc₂, hlam1, hlam2, ← smul_sub, hsub] at hKsub
    have h1 : Real.sqrt 3 • (killingOp B u' - lam₀ • u') = 0 := by
      rw [smul_sub, ← hKsub, smul_comm, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left hsqrt3_ne)
  have hKu : killingOp B u = lam₀ • u := by
    have hu_eq : u = s⁻¹ • u' := by
      simp only [u', smul_smul, inv_mul_cancel₀ (ne_of_gt hs_pos), one_smul]
    rw [hu_eq, map_smul, hKu', smul_comm]
  exact ⟨hKu, c₁, c₂, hc₁, hc₁c₁, hlam1, hc₂, hc₂c₂, hlam2, hsum_c⟩

/-- Helper: given a nonzero idempotent `c'` with `killingLambda c' = lam₀`,
`0 < peirceDimNegHalf c'`, and a rank-3 Jordan frame `F` of `HiddenJordanAlg h hc' hc'c'`, the
three shifted idempotents `d i = (F.idem i).val - c'` all have `killingLambda (d i) = lam₀`, sum
to `-c'`, and satisfy `killingOp B (F.idem i).val = lam₀ • (F.idem i).val`. -/
private lemma jordanFrame_idempotents_killingLambda [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} (h : IsNormalizedRadialHsiang B)
    (hsimple : ∀ (c' : A) (hc' : c' ≠ 0) (hc'c' : c' * c' = c'),
      peirceDimNegHalf c' = 0 ∨ CommJordan.IsSimpleEuclideanJordan (HiddenJordanAlg h hc' hc'c'))
    {lam₀ : ℝ} {c' : A} (hc' : c' ≠ 0) (hc'c' : c' * c' = c') (hlam : killingLambda c' = lam₀)
    (hn2 : 0 < peirceDimNegHalf c')
    (F : CommJordan.JordanFrame (HiddenJordanAlg h hc' hc'c') 3) :
    (∀ i : Fin 3, (F.idem i).val - c' ≠ 0 ∧
      ((F.idem i).val - c') * ((F.idem i).val - c') = (F.idem i).val - c' ∧
      killingLambda ((F.idem i).val - c') = lam₀ ∧
      killingOp B (F.idem i).val = lam₀ • (F.idem i).val) ∧
    (((F.idem 0).val - c') + ((F.idem 1).val - c') + ((F.idem 2).val - c') = -c') := by
  have hS := (hsimple c' hc' hc'c').resolve_left (Nat.ne_of_gt hn2)
  let p : Fin 3 → A := fun i ↦ (F.idem i).val
  let d : Fin 3 → A := fun i ↦ p i - c'
  have hp_norm : ∀ i : Fin 3, B (p i) (p i) = 1 := fun i ↦
    HiddenJordanAlg.inner_self_eq_one_of_isPrimitive_simple hn2 hS (F.isPrimitive i)
  have hp_orth : ∀ {i j : Fin 3}, i ≠ j → B (p i) (p j) = 0 := fun hij ↦
    F.inner_idem_eq_zero_of_ne hij
  have hd_idem : ∀ i : Fin 3, d i ≠ 0 ∧ d i * d i = d i := fun i ↦
    HiddenJordanAlg.idempotent_sub_of_norm_sq_one (F.idem_isIdempotent i) (hp_norm i)
  have hsum_p : p 0 + p 1 + p 2 = (2 : ℝ) • c' := by
    have hs := congrArg HiddenJordanAlg.val F.sum_eq_one; rwa [Fin.sum_univ_three] at hs
  have hsum_d : d 0 + d 1 + d 2 = -c' := by
    dsimp only [d]; linear_combination (norm := module) hsum_p
  have hKc' : killingOp B c' = lam₀ • c' :=
    hlam ▸ killingOp_idempotent_eq_smul h hc' hc'c' (hsimple c' hc' hc'c')
  have hKd : ∀ i : Fin 3, killingOp B (d i) = killingLambda (d i) • d i := fun i ↦
    killingOp_idempotent_eq_smul h (hd_idem i).1 (hd_idem i).2
      (hsimple (d i) (hd_idem i).1 (hd_idem i).2)
  let μ : Fin 3 → ℝ := fun i ↦ killingLambda (d i)
  let Sμ : ℝ := μ 0 + μ 1 + μ 2
  have hlin : (μ 0 - (Sμ - lam₀) / 2) • p 0 + (μ 1 - (Sμ - lam₀) / 2) • p 1 +
      (μ 2 - (Sμ - lam₀) / 2) • p 2 = 0 := by
    have hKsum := congrArg (killingOp B) hsum_d
    rw [map_add, map_add, map_neg, hKd 0, hKd 1, hKd 2, hKc'] at hKsum
    change μ 0 • (p 0 - c') + μ 1 • (p 1 - c') + μ 2 • (p 2 - c') = -(lam₀ • c') at hKsum
    dsimp only [Sμ]
    linear_combination (norm := module) hKsum - ((μ 0 + μ 1 + μ 2 - lam₀) / 2) • hsum_p
  have hpair : ∀ j : Fin 3, μ j = (Sμ - lam₀) / 2 := fun j ↦ by
    have hp := congrArg (fun z ↦ B z (p j)) hlin
    simp only [map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, smul_eq_mul] at hp
    fin_cases j
    · change _ * B (p 0) (p 0) + _ * B (p 1) (p 0) + _ * B (p 2) (p 0) = 0 at hp
      change μ 0 = (Sμ - lam₀) / 2
      rw [hp_norm 0, hp_orth (by decide), hp_orth (by decide)] at hp; linarith
    · change _ * B (p 0) (p 1) + _ * B (p 1) (p 1) + _ * B (p 2) (p 1) = 0 at hp
      change μ 1 = (Sμ - lam₀) / 2
      rw [hp_orth (by decide), hp_norm 1, hp_orth (by decide)] at hp; linarith
    · change _ * B (p 0) (p 2) + _ * B (p 1) (p 2) + _ * B (p 2) (p 2) = 0 at hp
      change μ 2 = (Sμ - lam₀) / 2
      rw [hp_orth (by decide), hp_orth (by decide), hp_norm 2] at hp; linarith
  have hμ : ∀ i : Fin 3, killingLambda (d i) = lam₀ := by
    have e0 := hpair 0; have e1 := hpair 1; have e2 := hpair 2
    dsimp only [Sμ] at e0 e1 e2
    intro i; fin_cases i
    · change μ 0 = lam₀; linarith
    · change μ 1 = lam₀; linarith
    · change μ 2 = lam₀; linarith
  refine ⟨fun i ↦ ⟨(hd_idem i).1, (hd_idem i).2, hμ i, ?_⟩, hsum_d⟩
  change killingOp B (p i) = lam₀ • p i
  have hpi : p i = d i + c' := by dsimp only [d]; abel
  rw [hpi, map_add, hKd i, hμ i, hKc', smul_add]

/-- Helper: for any nonzero idempotent `c'` with `killingLambda c' = lam₀`, any vector `z`
`B`-orthogonal to `ker(killingOp B - lam₀ id)` must lie in `peirceEigenspace c' (1 / 2)`. -/
private lemma mem_peirceHalf_of_ortho_ker [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} (h : IsNormalizedRadialHsiang B)
    (hsimple : ∀ (c' : A) (hc' : c' ≠ 0) (hc'c' : c' * c' = c'),
      peirceDimNegHalf c' = 0 ∨ CommJordan.IsSimpleEuclideanJordan (HiddenJordanAlg h hc' hc'c'))
    {lam₀ : ℝ} {c' : A} (hc' : c' ≠ 0) (hc'c' : c' * c' = c') (hlam : killingLambda c' = lam₀)
    {z : A} (hz : ∀ v : A, killingOp B v = lam₀ • v → B z v = 0) :
    z ∈ peirceEigenspace c' (1 / 2) := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp hEx
  have hK1 : ∀ v ∈ peirceEigenspace c' 1, killingOp B v = lam₀ • v := fun v hv ↦ by
    rw [peirceEigenspace_one_eq_span hEx hc' hc'c', Submodule.mem_span_singleton] at hv
    obtain ⟨α, rfl⟩ := hv
    rw [map_smul, killingOp_idempotent_eq_smul h hc' hc'c' (hsimple c' hc' hc'c'), hlam, smul_comm]
  have hKm1 : ∀ v ∈ peirceEigenspace c' (-1), killingOp B v = lam₀ • v := fun v hv ↦ by
    by_cases hv0 : v = 0
    · subst hv0; simp
    · exact (twin_idempotents_of_peirceNegOne h hsimple hc' hc'c' hlam hv hv0).1
  have hKmh : ∀ v ∈ peirceEigenspace c' (-1 / 2), killingOp B v = lam₀ • v := fun v hv ↦ by
    by_cases hn2 : peirceDimNegHalf c' = 0
    · have hbot : peirceEigenspace c' (-1 / 2) = ⊥ := Submodule.finrank_eq_zero.mp hn2
      rw [hbot, Submodule.mem_bot] at hv; subst hv; simp
    · have hn2_pos : 0 < peirceDimNegHalf c' := Nat.pos_of_ne_zero hn2
      have hS := (hsimple c' hc' hc'c').resolve_left hn2
      have hr3 := HiddenJordanAlg.jordanRank_eq_three_of_simple hn2_pos hS
      obtain ⟨F₀, α₀, hvJ⟩ :=
        CommJordan.exists_jordanFrame_spectral_decomp_rank
          (⟨v, Submodule.mem_sup_right hv⟩ : HiddenJordanAlg h hc' hc'c')
      let F : CommJordan.JordanFrame (HiddenJordanAlg h hc' hc'c') 3 := hr3 ▸ F₀
      let α : Fin 3 → ℝ := fun i ↦ α₀ (hr3.symm ▸ i)
      have hv_eq : v = ∑ i : Fin 3, α i • (F.idem i).val := by
        have hsum_val : ∀ (n : ℕ) (hn : n = 3)
            (G : CommJordan.JordanFrame (HiddenJordanAlg h hc' hc'c') n) (β : Fin n → ℝ),
            (∑ i : Fin n, β i • G.idem i).val =
              ∑ i : Fin 3, β (hn.symm ▸ i) • ((hn ▸ G :
                CommJordan.JordanFrame (HiddenJordanAlg h hc' hc'c') 3).idem i).val := by
          intro n hn G β; subst hn
          simp only [Fin.sum_univ_three, HiddenJordanAlg.add_val, HiddenJordanAlg.smul_val]
        exact (congrArg HiddenJordanAlg.val hvJ).trans (hsum_val _ hr3 F₀ α₀)
      have hKp := (jordanFrame_idempotents_killingLambda h hsimple hc' hc'c' hlam hn2_pos F).1
      rw [hv_eq, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, (hKp i).2.2.2, smul_comm]
  obtain ⟨p, hzp, _⟩ := peirce_decomp_exactRadialHsiang hEx hc' hc'c' z
  have hBz_eq : ∀ {μ : ℝ} {x : A}, x ∈ peirceEigenspace c' μ →
      B z x = (if μ = 1 then B p.1.1 x else 0) + (if μ = -1 then B p.2.1.1 x else 0) +
        (if μ = -1 / 2 then B p.2.2.1.1 x else 0) + (if μ = 1 / 2 then B p.2.2.2.1 x else 0) := by
    intro μ x hx
    have ht : ∀ {ν : ℝ} {y : A}, y ∈ peirceEigenspace c' ν →
        B y x = if μ = ν then B y x else 0 := fun {ν _} hy ↦ by
      by_cases hμν : μ = ν
      · simp [hμν]
      · simp [hμν, peirce_orthog_of_ne hI c' (Ne.symm hμν) hy hx]
    conv_lhs =>
      rw [hzp, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        LinearMap.add_apply, ht p.1.2, ht p.2.1.2, ht p.2.2.1.2, ht p.2.2.2.2]
  have hz1 : p.1.1 = 0 := (hB.self_eq_zero_iff _).mp <| by
    have h0 := (hBz_eq p.1.2).symm.trans (hz _ (hK1 _ p.1.2)); norm_num at h0; exact h0
  have hz2 : p.2.1.1 = 0 := (hB.self_eq_zero_iff _).mp <| by
    have h0 := (hBz_eq p.2.1.2).symm.trans (hz _ (hKm1 _ p.2.1.2)); norm_num at h0; exact h0
  have hz3 : p.2.2.1.1 = 0 := (hB.self_eq_zero_iff _).mp <| by
    have h0 := (hBz_eq p.2.2.1.2).symm.trans (hz _ (hKmh _ p.2.2.1.2)); norm_num at h0; exact h0
  rw [hzp, hz1, hz2, hz3, zero_add, zero_add, zero_add]
  exact p.2.2.2.2

/-- **Main Killing operator proportionality theorem**: in a finite-dimensional normalized radial
Hsiang algebra containing a nonzero idempotent `c`, if every nonzero idempotent `c'` has either
`peirceDimNegHalf c' = 0` or a simple hidden Euclidean Jordan algebra `HiddenJordanAlg`, then
`killingOp B = killingLambda c • LinearMap.id`. -/
theorem killingOp_eq_smul_id_of_simple_hiddenJordan [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} (h : IsNormalizedRadialHsiang B)
    {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    (hsimple : ∀ (c' : A) (hc' : c' ≠ 0) (hc'c' : c' * c' = c'),
      peirceDimNegHalf c' = 0 ∨ CommJordan.IsSimpleEuclideanJordan (HiddenJordanAlg h hc' hc'c')) :
    killingOp B = killingLambda c • LinearMap.id := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨hB, _, _, _⟩ := isExactRadialHsiang_iff.mp hEx
  let lam₀ : ℝ := killingLambda c
  let V : Submodule ℝ A := LinearMap.ker (killingOp B - lam₀ • LinearMap.id)
  have hV_mem : ∀ v : A, v ∈ V ↔ killingOp B v = lam₀ • v := fun v ↦ by simp [V, sub_eq_zero]
  have horth_zero : ∀ z : A, (∀ v ∈ V, B z v = 0) → z = 0 := by
    intro z hzV
    have hz : ∀ v : A, killingOp B v = lam₀ • v → B z v = 0 := fun v hv ↦
      hzV v ((hV_mem v).mpr hv)
    have hcz : c * z = (1 / 2 : ℝ) • z :=
      (mem_peirceEigenspace_iff c (1 / 2) z).mp
        (mem_peirceHalf_of_ortho_ker h hsimple hc hcc rfl hz)
    by_cases hn1 : 0 < peirceDimNegOne c
    · have hne_bot : peirceEigenspace c (-1) ≠ ⊥ := fun hbot ↦
        hn1.ne' (Submodule.finrank_eq_zero.mpr hbot)
      obtain ⟨u, hu_mem, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      obtain ⟨_, c₁, c₂, hc₁, hc₁c₁, hlam₁, hc₂, hc₂c₂, hlam₂, hsum⟩ :=
        twin_idempotents_of_peirceNegOne h hsimple hc hcc rfl hu_mem hu0
      have hc₁z : c₁ * z = (1 / 2 : ℝ) • z := (mem_peirceEigenspace_iff c₁ (1 / 2) z).mp
        (mem_peirceHalf_of_ortho_ker h hsimple hc₁ hc₁c₁ hlam₁ hz)
      have hc₂z : c₂ * z = (1 / 2 : ℝ) • z := (mem_peirceEigenspace_iff c₂ (1 / 2) z).mp
        (mem_peirceHalf_of_ortho_ker h hsimple hc₂ hc₂c₂ hlam₂ hz)
      have hmul_eq : (c₁ + c₂) * z = (-c) * z := by rw [hsum]
      rw [add_mul, neg_mul, hc₁z, hc₂z, hcz] at hmul_eq
      exact (smul_eq_zero.mp (show (3 / 2 : ℝ) • z = 0 by
        linear_combination (norm := module) hmul_eq)).resolve_left (by norm_num)
    · have hhalf := peirceDimHalf_add_two hEx hc hcc
      have hn2_pos : 0 < peirceDimNegHalf c := by omega
      have hS := (hsimple c hc hcc).resolve_left (Nat.ne_of_gt hn2_pos)
      have hr3 := HiddenJordanAlg.jordanRank_eq_three_of_simple hn2_pos hS
      obtain ⟨F₀⟩ := CommJordan.exists_jordanFrame_rank (J := HiddenJordanAlg h hc hcc)
      obtain ⟨hFd, hsum_d⟩ :=
        jordanFrame_idempotents_killingLambda h hsimple hc hcc rfl hn2_pos (hr3 ▸ F₀)
      have hdz : ∀ i : Fin 3, (((hr3 ▸ F₀).idem i).val - c) * z = (1 / 2 : ℝ) • z := fun i ↦
        (mem_peirceEigenspace_iff _ (1 / 2) z).mp
          (mem_peirceHalf_of_ortho_ker h hsimple (hFd i).1 (hFd i).2.1 (hFd i).2.2.1 hz)
      have hmul_eq : ((((hr3 ▸ F₀).idem 0).val - c) + (((hr3 ▸ F₀).idem 1).val - c) +
          (((hr3 ▸ F₀).idem 2).val - c)) * z = (-c) * z := by rw [hsum_d]
      rw [add_mul, add_mul, neg_mul, hdz 0, hdz 1, hdz 2, hcz] at hmul_eq
      exact (smul_eq_zero.mp (show (2 : ℝ) • z = 0 by
        linear_combination (norm := module) hmul_eq)).resolve_left (by norm_num)
  let _ : NormedAddCommGroup A :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ A _ _ _ hB.toCore
  let _ : InnerProductSpace ℝ A := @InnerProductSpace.ofCore ℝ A _ _ _ hB.toCore.toCore
  apply LinearMap.ext; intro x
  have hxv : x = V.starProjection x := sub_eq_zero.mp <| horth_zero (x - V.starProjection x)
    fun w hw ↦ by
      have h0 := (Submodule.mem_orthogonal V _).mp
        (Submodule.sub_starProjection_mem_orthogonal x) w hw
      rwa [real_inner_comm] at h0
  rw [hxv]; exact (hV_mem _).mp (Submodule.starProjection_apply_mem V x)

/-- **Main Killing-metrizability proportionality theorem**: under the hypotheses of
`killingOp_eq_smul_id_of_simple_hiddenJordan`, the Killing form is a strictly positive scalar
multiple of `B`: `killingBilinForm A x y = killingLambda c * B x y` for all `x, y : A`. -/
theorem killingBilinForm_eq_smul_of_simple_hiddenJordan [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} (h : IsNormalizedRadialHsiang B)
    {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    (hsimple : ∀ (c' : A) (hc' : c' ≠ 0) (hc'c' : c' * c' = c'),
      peirceDimNegHalf c' = 0 ∨ CommJordan.IsSimpleEuclideanJordan (HiddenJordanAlg h hc' hc'c')) :
    ∀ x y : A, killingBilinForm A x y = killingLambda c * B x y := by
  obtain ⟨hB, _, _, _⟩ := isExactRadialHsiang_iff.mp ((isNormalizedRadialHsiang_def B).mp h)
  have hK := killingOp_eq_smul_id_of_simple_hiddenJordan h hc hcc hsimple
  intro x y; rw [← bilin_killingOp_left hB x y, hK]; simp

/-- **Killing-metrizability corollary**: any finite-dimensional normalized radial Hsiang algebra
with a nonzero idempotent whose nonzero idempotents all have `n₂ = 0` or simple hidden Jordan
algebra is Killing-metrized (`IsKillingMetrized A`). -/
theorem isKillingMetrized_of_simple_hiddenJordan [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} (h : IsNormalizedRadialHsiang B)
    {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    (hsimple : ∀ (c' : A) (hc' : c' ≠ 0) (hc'c' : c' * c' = c'),
      peirceDimNegHalf c' = 0 ∨ CommJordan.IsSimpleEuclideanJordan (HiddenJordanAlg h hc' hc'c')) :
    IsKillingMetrized A := by
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp ((isNormalizedRadialHsiang_def B).mp h)
  have hprop := killingBilinForm_eq_smul_of_simple_hiddenJordan h hc hcc hsimple
  refine ⟨IsEuclideanMetric.isMetric ⟨isSymm_killingBilinForm, fun x hx ↦ ?_⟩,
    ⟨isSymm_killingBilinForm, fun x y z ↦ ?_⟩⟩
  · rw [hprop x x]; exact mul_pos (killingLambda_pos c) (hB.pos hx)
  · rw [hprop (x * y) z, hprop x (y * z), ((isInvariantMetric_def B).mp hI).2 x y z]

/-- **Idempotent invariance of Peirce dimensions**: under the hypotheses of
`killingBilinForm_eq_smul_of_simple_hiddenJordan`, every nonzero idempotent `c'` has the same
Peirce dimensions `(peirceDimNegOne c', peirceDimNegHalf c')` as `c`. -/
theorem peirceDims_eq_of_simple_hiddenJordan [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} (h : IsNormalizedRadialHsiang B)
    {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    (hsimple : ∀ (c' : A) (hc' : c' ≠ 0) (hc'c' : c' * c' = c'),
      peirceDimNegHalf c' = 0 ∨ CommJordan.IsSimpleEuclideanJordan (HiddenJordanAlg h hc' hc'c'))
    {c' : A} (hc' : c' ≠ 0) (hc'c' : c' * c' = c') :
    peirceDimNegOne c' = peirceDimNegOne c ∧ peirceDimNegHalf c' = peirceDimNegHalf c := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  have hKc'1 : killingOp B c' = killingLambda c • c' := by
    rw [killingOp_eq_smul_id_of_simple_hiddenJordan h hc hcc hsimple]; simp
  have hKc'2 : killingOp B c' = killingLambda c' • c' :=
    killingOp_idempotent_eq_smul h hc' hc'c' (hsimple c' hc' hc'c')
  have hlam_eq : killingLambda c' = killingLambda c := sub_eq_zero.mp <|
    (smul_eq_zero.mp (by rw [sub_smul, ← hKc'2, hKc'1, sub_self])).resolve_right hc'
  have hsum1 : 3 * (peirceDimNegOne c' : ℝ) + (peirceDimNegHalf c' : ℝ) =
      3 * (peirceDimNegOne c : ℝ) + (peirceDimNegHalf c : ℝ) := by
    rw [killingLambda_def, killingLambda_def] at hlam_eq; linarith
  have hsum1_nat : 3 * peirceDimNegOne c' + peirceDimNegHalf c' =
      3 * peirceDimNegOne c + peirceDimNegHalf c := by exact_mod_cast hsum1
  have hdim_c := finrank_add_one_eq_peirceDims hEx hc hcc
  have hdim_c' := finrank_add_one_eq_peirceDims hEx hc' hc'c'
  omega

end KillingMetrizability

/-! ### 6. Table 1 Radon--Hurwitz arithmetic classification -/

section TableOneArithmetic

/-- Valuation growth bound: for every `b ≥ 6`, `TauCeti.radonHurwitzOfVal b + 26 < 2 ^ b`. -/
theorem radonHurwitzOfVal_add_lt_two_pow {b : ℕ} (hb : 6 ≤ b) :
    TauCeti.radonHurwitzOfVal b + 26 < 2 ^ b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases hlt : b < 10
    · interval_cases b <;> rw [TauCeti.radonHurwitzOfVal_def] <;> decide
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ b by omega)
      have hk6 : 6 ≤ k := by omega
      have hih := ih k (by omega) hk6
      rw [Nat.add_comm 4 k, TauCeti.radonHurwitzOfVal_add_four, pow_add]
      have hpow : 64 ≤ 2 ^ k := calc
        64 = 2 ^ 6 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk6
      norm_num at *
      omega

/-- Dichotomy for the Radon--Hurwitz number of any positive integer `m`: either
`TauCeti.radonHurwitz m ≤ 10`, or `TauCeti.radonHurwitz m + 26 < m`. -/
theorem radonHurwitz_le_ten_or_add_lt {m : ℕ} (hm : 0 < m) :
    TauCeti.radonHurwitz m ≤ 10 ∨ TauCeti.radonHurwitz m + 26 < m := by
  rw [TauCeti.radonHurwitz_of_ne_zero hm.ne']
  set b := padicValNat 2 m with hb_def
  by_cases hb : b ≤ 5
  · left
    have hmono := TauCeti.strictMono_radonHurwitzOfVal.monotone hb
    have h5 : TauCeti.radonHurwitzOfVal 5 ≤ 10 := by rw [TauCeti.radonHurwitzOfVal_def]; decide
    exact hmono.trans h5
  · right
    have hlt := radonHurwitzOfVal_add_lt_two_pow (show 6 ≤ b by omega)
    have hdvd : 2 ^ b ∣ m := by
      rw [hb_def, show padicValNat 2 m = multiplicity 2 m from Nat.padicValNat_def]
      exact pow_multiplicity_dvd 2 m
    have hle : 2 ^ b ≤ m := Nat.le_of_dvd hm hdvd
    omega

/-- Computable formula agreeing with `TauCeti.radonHurwitz m` for all `1 ≤ m < 64`. -/
private def rhSmall (m : ℕ) : ℕ :=
  if m % 2 = 1 then 1 else if m % 4 = 2 then 2 else if m % 8 = 4 then 4
  else if m % 16 = 8 then 8 else if m % 32 = 16 then 9 else 10

/-- Agreement between `TauCeti.radonHurwitz m` and `rhSmall m` for `1 ≤ m < 64`. -/
private lemma radonHurwitz_eq_rhSmall {m : ℕ} (hm1 : 1 ≤ m) (hm64 : m < 64) :
    TauCeti.radonHurwitz m = rhSmall m := by
  unfold rhSmall
  split_ifs with h2 h4 h8 h16 h32
  · exact TauCeti.radonHurwitz_of_odd h2
  · exact TauCeti.radonHurwitz_of_mod_four_eq_two h4
  · exact TauCeti.radonHurwitz_of_mod_eight_eq_four h8
  · exact TauCeti.radonHurwitz_of_mod_sixteen_eq_eight h16
  · have hm_eq : m = 2 ^ (4 * 1 + 0) * (m / 16) := by omega
    rw [radonHurwitz_eq_of_two_pow_mul_odd (by decide) (Nat.odd_iff.mpr (by omega)) hm_eq]
    decide
  · have hm32 : m = 32 := by omega
    subst hm32
    have hm_eq : (32 : ℕ) = 2 ^ (4 * 1 + 1) * 1 := by decide
    rw [radonHurwitz_eq_of_two_pow_mul_odd (by decide) odd_one hm_eq]
    decide

/-- Finite decidable verification over `n₁ < 12` and `n₂ ∈ {0, 5, 8, 14, 26}`. -/
private lemma finite_exceptionalPeirceTable_check :
    ∀ n₁ ∈ Finset.range 12, ∀ n₂ ∈ ({0, 5, 8, 14, 26} : Finset ℕ),
      2 ≤ 2 * n₁ + n₂ →
      (1 ≤ n₁ → 2 ≤ n₁ + n₂ → n₁ - 1 ≤ rhSmall (n₁ + n₂ - 1)) →
      (3 * n₁ + 2 * n₂ - 1, n₁, n₂) ∈ exceptionalPeirceTable ∧ 3 * n₁ + 2 * n₂ - 1 ≤ 72 := by
  decide

/-- The exceptional Peirce dimension table contains exactly `24` triples. -/
theorem exceptionalPeirceTable_length : exceptionalPeirceTable.length = 24 := by decide

/-- Every triple `(n, n₁, n₂)` in `exceptionalPeirceTable` satisfies `n ≤ 72`. -/
theorem le_seventyTwo_of_mem_exceptionalPeirceTable {t : ℕ × ℕ × ℕ}
    (ht : t ∈ exceptionalPeirceTable) : t.1 ≤ 72 := by revert t ht; decide

/-- **Table 1 Radon--Hurwitz arithmetic classification**: any triple `(n, n₁, n₂)` satisfying the
Peirce dimension relations `n + 1 = 3 n₁ + 2 n₂`, `2 ≤ 2 n₁ + n₂`, the Hurwitz restriction
`n₂ ∈ {0, 5, 8, 14, 26}`, and the Clifford Radon--Hurwitz bound
`n₁ - 1 ≤ ρ(n₁ + n₂ - 1)` (whenever `1 ≤ n₁` and `2 ≤ n₁ + n₂`) lies in the 24-entry table
`exceptionalPeirceTable` and satisfies `n ≤ 72`. -/
theorem mem_exceptionalPeirceTable_of_radonHurwitz {n n₁ n₂ : ℕ}
    (hn : n + 1 = 3 * n₁ + 2 * n₂) (hdim : 2 ≤ 2 * n₁ + n₂)
    (hn₂ : n₂ = 0 ∨ n₂ ∈ ({5, 8, 14, 26} : Set ℕ))
    (hrh : 1 ≤ n₁ → 2 ≤ n₁ + n₂ → n₁ - 1 ≤ TauCeti.radonHurwitz (n₁ + n₂ - 1)) :
    (n, n₁, n₂) ∈ exceptionalPeirceTable ∧ n ≤ 72 := by
  have hn₂_fin : n₂ ∈ ({0, 5, 8, 14, 26} : Finset ℕ) ∧ n₂ ≤ 26 := by
    rcases hn₂ with rfl | h
    · exact ⟨by simp, by omega⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl | rfl | rfl <;> exact ⟨by simp, by omega⟩
  have hn₁_lt : n₁ < 12 := by
    by_cases h1 : n₁ ≤ 1
    · omega
    · have hbd := hrh (by omega) (by omega)
      rcases radonHurwitz_le_ten_or_add_lt (show 0 < n₁ + n₂ - 1 by omega) with h10 | h26 <;> omega
  have hcheck := finite_exceptionalPeirceTable_check n₁ (Finset.mem_range.mpr hn₁_lt) n₂ hn₂_fin.1
    hdim (fun h1 h2 ↦ by
      have hbd := hrh h1 h2
      rwa [radonHurwitz_eq_rhSmall (by omega) (by omega)] at hbd)
  simpa [show n = 3 * n₁ + 2 * n₂ - 1 by omega] using hcheck

end TableOneArithmetic

end HsiangAlgebra
