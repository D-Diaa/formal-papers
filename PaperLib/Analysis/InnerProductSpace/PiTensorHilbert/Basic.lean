module

public import PaperLib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Extend

import PaperLib.LinearAlgebra.PiTensorProduct.Submultiplicativity

/-!
# Uncompleted and Completed Finite-Index Hilbert Tensor Products

Foundational construction of uncompleted (`PiTensorHilbert`) and completed
(`CompletedPiTensorHilbert`) finite-index Hilbert tensor products $\bigotimes_{i \in \iota} H_i$
and $\widehat{\bigotimes}_{i \in \iota} H_i$ over any `[RCLike 𝕜]` and `[Fintype ι]`, for
arbitrary (not necessarily finite-dimensional or complete) inner product spaces `H i`:

1. The wrapper `PiTensorHilbert 𝕜 H` around `⨂[𝕜] i, H i`, carrying `AddCommGroup`, `Module 𝕜`,
   the canonical linear equivalence `InnerProductSpace.PiTensorHilbert.equiv`, pure tensors
   `InnerProductSpace.PiTensorHilbert.tprod`, induction and linear-map extensionality.
2. Direct construction of `Inner 𝕜 (PiTensorHilbert 𝕜 H)` via `PiTensorProduct.liftAddHom` twice
   (avoiding conjugate-module wrappers), positive definiteness via finitely generated submodule
   exhaustion (`PiTensorProduct.exists_fg_submodule_mapIncl_eq`), `stdOrthonormalBasis`, and
   `Basis.piTensorProduct`, and the induced `NormedAddCommGroup` and `InnerProductSpace 𝕜`
   instances with `‖PiTensorHilbert.tprod 𝕜 x‖ = ∏ i, ‖x i‖`.
3. The Hilbert-space completion `CompletedPiTensorHilbert 𝕜 H := UniformSpace.Completion
   (PiTensorHilbert 𝕜 H)` with pure tensors `InnerProductSpace.CompletedPiTensorHilbert.tprod`,
   joint continuity
   `InnerProductSpace.CompletedPiTensorHilbert.tprodL`, dense span, continuous-linear-map and
   inner-product
   extensionality, orthonormal tensor systems, and the tensor-product Hilbert basis
   `InnerProductSpace.CompletedPiTensorHilbert.hilbertBasis`.
4. Canonical linear isometric equivalences (`reindexIsometry`, `isEmptyIsometry`,
   `subsingletonIsometry`, `singleSlotInsertIsometry`, `finConsIsometry`) and the continuous
   bilinear prepending operator `InnerProductSpace.CompletedPiTensorHilbert.finConsPrepend`.

## Main declarations

* `InnerProductSpace.PiTensorHilbert`, `InnerProductSpace.PiTensorHilbert.equiv`,
  `InnerProductSpace.PiTensorHilbert.tprod`,
  `InnerProductSpace.PiTensorHilbert.inner_tprod_tprod`,
  `InnerProductSpace.PiTensorHilbert.norm_tprod`,
  `InnerProductSpace.PiTensorHilbert.hom_ext`, `InnerProductSpace.PiTensorHilbert.reindexIsometry`,
  `InnerProductSpace.PiTensorHilbert.isEmptyIsometry`,
  `InnerProductSpace.PiTensorHilbert.subsingletonIsometry`,
  `InnerProductSpace.PiTensorHilbert.singleSlotInsertIsometry`,
  `InnerProductSpace.PiTensorHilbert.finConsIsometry`.
* `InnerProductSpace.CompletedPiTensorHilbert`, `InnerProductSpace.CompletedPiTensorHilbert.tprod`,
  `InnerProductSpace.CompletedPiTensorHilbert.inner_tprod_tprod`,
  `InnerProductSpace.CompletedPiTensorHilbert.norm_tprod`,
  `InnerProductSpace.CompletedPiTensorHilbert.dense_span_tprod`,
  `InnerProductSpace.CompletedPiTensorHilbert.hom_ext`,
  `InnerProductSpace.CompletedPiTensorHilbert.ext_inner_tprod_left`,
  `InnerProductSpace.CompletedPiTensorHilbert.ext_inner_tprod_right`,
  `InnerProductSpace.CompletedPiTensorHilbert.orthonormal_tprod`,
  `InnerProductSpace.CompletedPiTensorHilbert.hilbertBasis`,
  `InnerProductSpace.CompletedPiTensorHilbert.reindexIsometry`,
  `InnerProductSpace.CompletedPiTensorHilbert.isEmptyIsometry`,
  `InnerProductSpace.CompletedPiTensorHilbert.subsingletonIsometry`,
  `InnerProductSpace.CompletedPiTensorHilbert.finConsPrepend`,
  `InnerProductSpace.CompletedPiTensorHilbert.exists_nontrivial_completedPiTensorHilbert`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace TensorProduct

namespace InnerProductSpace

/-! ### 1. Uncompleted Hilbert Tensor Product `PiTensorHilbert` -/

/-- Type wrapper around the algebraic indexed tensor product `⨂[𝕜] i, H i` on which the
canonical Hilbert-tensor inner product and induced norm are installed. -/
@[ext]
structure PiTensorHilbert (𝕜 : Type*) {ι : Type*} (H : ι → Type*) [RCLike 𝕜]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)] where
  /-- Construct an element of `PiTensorHilbert 𝕜 H` from an algebraic tensor in `⨂[𝕜] i, H i`. -/
  ofPi ::
  /-- Extract the underlying algebraic tensor in `⨂[𝕜] i, H i`. -/
  toPi : ⨂[𝕜] i, H i

namespace PiTensorHilbert

section Algebraic

variable {𝕜 ι : Type*} {H : ι → Type*} [RCLike 𝕜]
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]

instance : Zero (PiTensorHilbert 𝕜 H) := ⟨ofPi 0⟩

instance : Inhabited (PiTensorHilbert 𝕜 H) := ⟨0⟩

instance : Add (PiTensorHilbert 𝕜 H) := ⟨fun x y ↦ ofPi (x.toPi + y.toPi)⟩

instance : Neg (PiTensorHilbert 𝕜 H) := ⟨fun x ↦ ofPi (-x.toPi)⟩

instance : Sub (PiTensorHilbert 𝕜 H) := ⟨fun x y ↦ ofPi (x.toPi - y.toPi)⟩

instance : SMul ℕ (PiTensorHilbert 𝕜 H) := ⟨fun n x ↦ ofPi (n • x.toPi)⟩

instance : SMul ℤ (PiTensorHilbert 𝕜 H) := ⟨fun n x ↦ ofPi (n • x.toPi)⟩

instance : SMul 𝕜 (PiTensorHilbert 𝕜 H) := ⟨fun r x ↦ ofPi (r • x.toPi)⟩

@[simp] theorem toPi_ofPi (x : ⨂[𝕜] i, H i) : (ofPi x : PiTensorHilbert 𝕜 H).toPi = x := rfl

@[simp] theorem ofPi_toPi (x : PiTensorHilbert 𝕜 H) : ofPi x.toPi = x := rfl

@[simp] theorem toPi_zero : (0 : PiTensorHilbert 𝕜 H).toPi = 0 := rfl

@[simp] theorem toPi_add (x y : PiTensorHilbert 𝕜 H) : (x + y).toPi = x.toPi + y.toPi := rfl

@[simp] theorem toPi_neg (x : PiTensorHilbert 𝕜 H) : (-x).toPi = -x.toPi := rfl

@[simp] theorem toPi_sub (x y : PiTensorHilbert 𝕜 H) : (x - y).toPi = x.toPi - y.toPi := rfl

@[simp] theorem toPi_smul (r : 𝕜) (x : PiTensorHilbert 𝕜 H) : (r • x).toPi = r • x.toPi := rfl

@[simp] theorem ofPi_zero : (ofPi 0 : PiTensorHilbert 𝕜 H) = 0 := rfl

@[simp] theorem ofPi_add (x y : ⨂[𝕜] i, H i) :
    (ofPi (x + y) : PiTensorHilbert 𝕜 H) = ofPi x + ofPi y := rfl

@[simp] theorem ofPi_neg (x : ⨂[𝕜] i, H i) :
    (ofPi (-x) : PiTensorHilbert 𝕜 H) = -ofPi x := rfl

@[simp] theorem ofPi_sub (x y : ⨂[𝕜] i, H i) :
    (ofPi (x - y) : PiTensorHilbert 𝕜 H) = ofPi x - ofPi y := rfl

@[simp] theorem ofPi_smul (r : 𝕜) (x : ⨂[𝕜] i, H i) :
    (ofPi (r • x) : PiTensorHilbert 𝕜 H) = r • ofPi x := rfl

theorem toPi_injective : Function.Injective (toPi : PiTensorHilbert 𝕜 H → ⨂[𝕜] i, H i) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ by cases h; rfl

instance : AddCommGroup (PiTensorHilbert 𝕜 H) :=
  toPi_injective.addCommGroup toPi rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module 𝕜 (PiTensorHilbert 𝕜 H) :=
  toPi_injective.module 𝕜 (AddMonoidHom.mk' toPi fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

variable (𝕜 H) in
/-- Canonical `𝕜`-linear equivalence between `PiTensorHilbert 𝕜 H` and the algebraic tensor
product `⨂[𝕜] i, H i`. -/
def equiv : PiTensorHilbert 𝕜 H ≃ₗ[𝕜] ⨂[𝕜] i, H i where
  toFun := toPi
  invFun := ofPi
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Unfolding identity for `InnerProductSpace.PiTensorHilbert.equiv`. -/
theorem equiv_def : (equiv 𝕜 H).toLinearMap =
    { toFun := toPi, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := rfl

@[simp] theorem equiv_apply (x : PiTensorHilbert 𝕜 H) : equiv 𝕜 H x = x.toPi := rfl

@[simp] theorem equiv_symm_apply (x : ⨂[𝕜] i, H i) : (equiv 𝕜 H).symm x = ofPi x := rfl

@[simp]
theorem toPi_sum {α : Type*} (s : Finset α) (f : α → PiTensorHilbert 𝕜 H) :
    (∑ a ∈ s, f a).toPi = ∑ a ∈ s, (f a).toPi :=
  map_sum (equiv 𝕜 H).toLinearMap f s

variable (𝕜) in
/-- Pure (elementary) tensor `⨂ₜ[𝕜] i, x i` in `PiTensorHilbert 𝕜 H`. -/
def tprod (x : ∀ i, H i) : PiTensorHilbert 𝕜 H :=
  ofPi (⨂ₜ[𝕜] i, x i)

/-- Unfolding identity for `InnerProductSpace.PiTensorHilbert.tprod`. -/
theorem tprod_def (x : ∀ i, H i) : tprod 𝕜 x = ofPi (⨂ₜ[𝕜] i, x i) := rfl

@[simp] theorem toPi_tprod (x : ∀ i, H i) : (tprod 𝕜 x).toPi = ⨂ₜ[𝕜] i, x i := rfl

@[simp] theorem ofPi_tprod (x : ∀ i, H i) : ofPi (⨂ₜ[𝕜] i, x i) = tprod 𝕜 x := rfl

/-- A pure tensor vanishes if any coordinate vanishes. -/
theorem tprod_coord_zero (x : ∀ i, H i) (i : ι) (hi : x i = 0) : tprod 𝕜 x = 0 := by
  rw [tprod_def, (PiTensorProduct.tprod 𝕜).map_coord_zero i hi, ofPi_zero]

/-- Additivity of `InnerProductSpace.PiTensorHilbert.tprod` in a single slot. -/
theorem tprod_update_add [DecidableEq ι] (x : ∀ i, H i) (i : ι) (u v : H i) :
    tprod 𝕜 (Function.update x i (u + v)) =
      tprod 𝕜 (Function.update x i u) + tprod 𝕜 (Function.update x i v) := by
  rw [tprod_def, tprod_def, tprod_def, MultilinearMap.map_update_add, ofPi_add]

/-- Scalar homogeneity of `InnerProductSpace.PiTensorHilbert.tprod` in a single slot. -/
theorem tprod_update_smul [DecidableEq ι] (x : ∀ i, H i) (i : ι) (c : 𝕜) (v : H i) :
    tprod 𝕜 (Function.update x i (c • v)) = c • tprod 𝕜 (Function.update x i v) := by
  rw [tprod_def, tprod_def, MultilinearMap.map_update_smul, RingHom.id_apply, ofPi_smul]

/-- Scaling one coordinate of `InnerProductSpace.PiTensorHilbert.tprod` scales the pure tensor. -/
@[simp]
theorem tprod_smul_coord [DecidableEq ι] (x : ∀ i, H i) (i : ι) (c : 𝕜) :
    tprod 𝕜 (Function.update x i (c • x i)) = c • tprod 𝕜 x := by
  rw [tprod_update_smul, Function.update_eq_self]

/-- Induction principle for `PiTensorHilbert 𝕜 H` via scaled pure tensors and addition. -/
@[elab_as_elim]
protected theorem induction_on {motive : PiTensorHilbert 𝕜 H → Prop} (z : PiTensorHilbert 𝕜 H)
    (smul_tprod : ∀ (r : 𝕜) (x : ∀ i, H i), motive (r • tprod 𝕜 x))
    (add : ∀ x y, motive x → motive y → motive (x + y)) :
    motive z := by
  rcases z with ⟨z⟩
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r x => exact smul_tprod r x
  | add x y hx hy => exact add (ofPi x) (ofPi y) hx hy

/-- Two `𝕜`-linear maps out of `PiTensorHilbert 𝕜 H` agree if they agree on all pure tensors. -/
@[ext]
theorem hom_ext {E : Type*} [AddCommMonoid E] [Module 𝕜 E]
    {f g : PiTensorHilbert 𝕜 H →ₗ[𝕜] E}
    (h : ∀ x : ∀ i, H i, f (tprod 𝕜 x) = g (tprod 𝕜 x)) : f = g := by
  ext z
  induction z using PiTensorHilbert.induction_on with
  | smul_tprod r x => simp [map_smul, h x]
  | add x y hx hy => simp [map_add, hx, hy]

/-- Pure tensors span `PiTensorHilbert 𝕜 H`. -/
theorem span_tprod_eq_top :
    Submodule.span 𝕜 (Set.range (tprod 𝕜 (H := H))) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun z ↦ ?_
  induction z using PiTensorHilbert.induction_on with
  | smul_tprod r x => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  | add x y hx hy => exact Submodule.add_mem _ hx hy

end Algebraic

/-! ### 2. Inner Product and Norm on `PiTensorHilbert` -/

section InnerAndNorm

variable {𝕜 ι : Type*} {H : ι → Type*} [RCLike 𝕜]
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]

private lemma addMonoidHom_tprodCoeff_ext {f g : (⨂[𝕜] i, H i) →+ 𝕜}
    (h : ∀ s y, f (PiTensorProduct.tprodCoeff 𝕜 s y) = g (PiTensorProduct.tprodCoeff 𝕜 s y)) :
    f = g := by
  ext z
  induction z using PiTensorProduct.induction_on' with
  | tprodCoeff s y => exact h s y
  | add a b ha hb => simp [map_add, ha, hb]

variable [Fintype ι]

private def innerRightAddHom (r : 𝕜) (x : ∀ i, H i) : (⨂[𝕜] i, H i) →+ 𝕜 :=
  PiTensorProduct.liftAddHom
    (fun p : 𝕜 × (∀ i, H i) ↦ star r * p.1 * ∏ i, ⟪x i, p.2 i⟫_𝕜)
    (fun s y i hy ↦ by
      dsimp only
      have hi : ⟪x i, y i⟫_𝕜 = 0 := by rw [hy, inner_zero_right]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero])
    (fun y ↦ by simp)
    (fun s y i m₁ m₂ ↦ by
      classical
      dsimp only
      rw [← mul_add, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hprod : ∀ z : H i,
          (∏ j ∈ Finset.univ.erase i, ⟪x j, Function.update y i z j⟫_𝕜) =
            ∏ j ∈ Finset.univ.erase i, ⟪x j, y j⟫_𝕜 := fun z ↦
        Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hprod m₁, hprod m₂, hprod (m₁ + m₂), Function.update_self, Function.update_self,
        Function.update_self, inner_add_right, add_mul, mul_add])
    (fun s s' y ↦ by dsimp only; ring)
    (fun s y i s' ↦ by
      classical
      dsimp only
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hprod :
          (∏ j ∈ Finset.univ.erase i, ⟪x j, Function.update y i (s' • y i) j⟫_𝕜) =
            ∏ j ∈ Finset.univ.erase i, ⟪x j, y j⟫_𝕜 :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hprod, Function.update_self, inner_smul_right]
      ring)

private lemma innerRightAddHom_tprodCoeff (r : 𝕜) (x : ∀ i, H i) (s : 𝕜) (y : ∀ i, H i) :
    innerRightAddHom r x (PiTensorProduct.tprodCoeff 𝕜 s y) =
      star r * s * ∏ i, ⟪x i, y i⟫_𝕜 := by
  dsimp [innerRightAddHom, PiTensorProduct.liftAddHom, PiTensorProduct.tprodCoeff]
  conv_lhs => apply AddCon.lift_coe
  simp

private def innerLeftAddHom : (⨂[𝕜] i, H i) →+ ((⨂[𝕜] i, H i) →+ 𝕜) :=
  PiTensorProduct.liftAddHom
    (fun p : 𝕜 × (∀ i, H i) ↦ innerRightAddHom p.1 p.2)
    (fun r x i hx ↦ addMonoidHom_tprodCoeff_ext fun s y ↦ by
      dsimp only
      rw [AddMonoidHom.zero_apply, innerRightAddHom_tprodCoeff]
      have hi : ⟪x i, y i⟫_𝕜 = 0 := by rw [hx, inner_zero_left]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero])
    (fun x ↦ addMonoidHom_tprodCoeff_ext fun s y ↦ by
      dsimp only
      rw [AddMonoidHom.zero_apply, innerRightAddHom_tprodCoeff, star_zero, zero_mul, zero_mul])
    (fun r x i m₁ m₂ ↦ addMonoidHom_tprodCoeff_ext fun s y ↦ by
      classical
      dsimp only
      rw [AddMonoidHom.add_apply, innerRightAddHom_tprodCoeff, innerRightAddHom_tprodCoeff,
        innerRightAddHom_tprodCoeff, ← mul_add,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hprod : ∀ z : H i,
          (∏ j ∈ Finset.univ.erase i, ⟪Function.update x i z j, y j⟫_𝕜) =
            ∏ j ∈ Finset.univ.erase i, ⟪x j, y j⟫_𝕜 := fun z ↦
        Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hprod m₁, hprod m₂, hprod (m₁ + m₂), Function.update_self, Function.update_self,
        Function.update_self, inner_add_left, add_mul, mul_add])
    (fun r r' x ↦ addMonoidHom_tprodCoeff_ext fun s y ↦ by
      dsimp only
      rw [AddMonoidHom.add_apply, innerRightAddHom_tprodCoeff, innerRightAddHom_tprodCoeff,
        innerRightAddHom_tprodCoeff, star_add]
      ring)
    (fun r x i r' ↦ addMonoidHom_tprodCoeff_ext fun s y ↦ by
      classical
      dsimp only
      rw [innerRightAddHom_tprodCoeff, innerRightAddHom_tprodCoeff,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hprod :
          (∏ j ∈ Finset.univ.erase i, ⟪Function.update x i (r' • x i) j, y j⟫_𝕜) =
            ∏ j ∈ Finset.univ.erase i, ⟪x j, y j⟫_𝕜 :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hprod, Function.update_self, inner_smul_left, ← RCLike.star_def, star_mul]
      ring)

private lemma innerLeftAddHom_tprodCoeff (r : 𝕜) (x : ∀ i, H i) (z : ⨂[𝕜] i, H i) :
    innerLeftAddHom (PiTensorProduct.tprodCoeff 𝕜 r x) z = innerRightAddHom r x z := by
  have heq : innerLeftAddHom (PiTensorProduct.tprodCoeff 𝕜 r x) = innerRightAddHom r x := by
    dsimp [innerLeftAddHom, PiTensorProduct.liftAddHom, PiTensorProduct.tprodCoeff]
    conv_lhs => apply AddCon.lift_coe
    simp
  exact congrArg (fun f ↦ f z) heq

private lemma inner_tprod_tprod_aux (x y : ∀ i, H i) :
    innerLeftAddHom (tprod 𝕜 x).toPi (tprod 𝕜 y).toPi = ∏ i, ⟪x i, y i⟫_𝕜 := by
  change innerLeftAddHom (PiTensorProduct.tprod 𝕜 x) (PiTensorProduct.tprod 𝕜 y) = _
  rw [PiTensorProduct.tprod_eq_tprodCoeff_one, innerLeftAddHom_tprodCoeff,
    innerRightAddHom_tprodCoeff, star_one, one_mul, one_mul]

section InnerAux

/-- Auxiliary inner product instance on `PiTensorHilbert 𝕜 H` used to construct `innerCore`. -/
@[no_expose]
local instance instInnerAuxPiTensorHilbert : Inner 𝕜 (PiTensorHilbert 𝕜 H) where
  inner x y := innerLeftAddHom x.toPi y.toPi

private lemma inner_add_left_aux (x y z : PiTensorHilbert 𝕜 H) :
    ⟪x + y, z⟫_𝕜 = ⟪x, z⟫_𝕜 + ⟪y, z⟫_𝕜 := by
  change innerLeftAddHom (x.toPi + y.toPi) z.toPi =
    innerLeftAddHom x.toPi z.toPi + innerLeftAddHom y.toPi z.toPi
  rw [map_add, AddMonoidHom.add_apply]

private lemma inner_add_right_aux (x y z : PiTensorHilbert 𝕜 H) :
    ⟪x, y + z⟫_𝕜 = ⟪x, y⟫_𝕜 + ⟪x, z⟫_𝕜 := by
  change innerLeftAddHom x.toPi (y.toPi + z.toPi) =
    innerLeftAddHom x.toPi y.toPi + innerLeftAddHom x.toPi z.toPi
  rw [map_add]

private lemma innerLeftAddHom_smul_left (a b : ⨂[𝕜] i, H i) (r : 𝕜) :
    innerLeftAddHom (r • a) b = conj r * innerLeftAddHom a b := by
  induction a using PiTensorProduct.induction_on' with
  | tprodCoeff s f =>
    induction b using PiTensorProduct.induction_on' with
    | tprodCoeff t g =>
      rw [PiTensorProduct.smul_tprodCoeff', innerLeftAddHom_tprodCoeff,
        innerRightAddHom_tprodCoeff, innerLeftAddHom_tprodCoeff, innerRightAddHom_tprodCoeff]
      simp only [smul_eq_mul, star_mul, RCLike.star_def]
      ring
    | add u v hu hv => simp only [map_add, hu, hv, mul_add]
  | add u v hu hv => simp only [smul_add, map_add, AddMonoidHom.add_apply, hu, hv, mul_add]

private lemma innerLeftAddHom_smul_right (a b : ⨂[𝕜] i, H i) (r : 𝕜) :
    innerLeftAddHom a (r • b) = r * innerLeftAddHom a b := by
  induction a using PiTensorProduct.induction_on' with
  | tprodCoeff s f =>
    induction b using PiTensorProduct.induction_on' with
    | tprodCoeff t g =>
      rw [PiTensorProduct.smul_tprodCoeff', innerLeftAddHom_tprodCoeff,
        innerRightAddHom_tprodCoeff, innerLeftAddHom_tprodCoeff, innerRightAddHom_tprodCoeff]
      simp only [smul_eq_mul]
      ring
    | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, mul_add]
  | add u v hu hv => simp only [map_add, AddMonoidHom.add_apply, hu, hv, mul_add]

private lemma inner_smul_left_aux (x y : PiTensorHilbert 𝕜 H) (r : 𝕜) :
    ⟪r • x, y⟫_𝕜 = conj r * ⟪x, y⟫_𝕜 :=
  innerLeftAddHom_smul_left x.toPi y.toPi r

private lemma inner_smul_right_aux (x y : PiTensorHilbert 𝕜 H) (r : 𝕜) :
    ⟪x, r • y⟫_𝕜 = r * ⟪x, y⟫_𝕜 :=
  innerLeftAddHom_smul_right x.toPi y.toPi r

private lemma conj_inner_symm_aux (x y : PiTensorHilbert 𝕜 H) :
    conj ⟪y, x⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  induction x using PiTensorHilbert.induction_on with
  | smul_tprod r f =>
    induction y using PiTensorHilbert.induction_on with
    | smul_tprod s g =>
      rw [inner_smul_left_aux, inner_smul_right_aux, inner_smul_left_aux, inner_smul_right_aux]
      change conj (conj s * (r * innerLeftAddHom (tprod 𝕜 g).toPi (tprod 𝕜 f).toPi)) =
        conj r * (s * innerLeftAddHom (tprod 𝕜 f).toPi (tprod 𝕜 g).toPi)
      rw [inner_tprod_tprod_aux, inner_tprod_tprod_aux]
      simp only [map_mul, RCLike.conj_conj, map_prod]
      rw [mul_left_comm s (conj r)]
      congr 2
      exact Finset.prod_congr rfl fun i _ ↦ inner_conj_symm _ _
    | add a b ha hb =>
      rw [inner_add_left_aux, inner_add_right_aux, map_add, ha, hb]
  | add a b ha hb =>
    rw [inner_add_right_aux, inner_add_left_aux, map_add, ha, hb]

private lemma inner_mapIncl_mapIncl (U : ∀ i, Submodule 𝕜 (H i))
    (u v : PiTensorHilbert 𝕜 (fun i ↦ U i)) :
    innerLeftAddHom (PiTensorProduct.mapIncl U u.toPi) (PiTensorProduct.mapIncl U v.toPi) =
      innerLeftAddHom u.toPi v.toPi := by
  induction u using PiTensorHilbert.induction_on with
  | smul_tprod r a =>
    induction v using PiTensorHilbert.induction_on with
    | smul_tprod s b =>
      have ha : ofPi (PiTensorProduct.mapIncl U (r • tprod 𝕜 a).toPi) =
          r • tprod 𝕜 (fun i ↦ (a i : H i)) := by
        rw [toPi_smul, toPi_tprod, map_smul, PiTensorProduct.mapIncl, PiTensorProduct.map_tprod,
          ofPi_smul, ofPi_tprod]
        rfl
      have hb : ofPi (PiTensorProduct.mapIncl U (s • tprod 𝕜 b).toPi) =
          s • tprod 𝕜 (fun i ↦ (b i : H i)) := by
        rw [toPi_smul, toPi_tprod, map_smul, PiTensorProduct.mapIncl, PiTensorProduct.map_tprod,
          ofPi_smul, ofPi_tprod]
        rfl
      change innerLeftAddHom (ofPi (PiTensorProduct.mapIncl U (r • tprod 𝕜 a).toPi)).toPi
          (ofPi (PiTensorProduct.mapIncl U (s • tprod 𝕜 b).toPi)).toPi =
        ⟪r • tprod 𝕜 a, s • tprod 𝕜 b⟫_𝕜
      rw [ha, hb]
      change ⟪r • tprod 𝕜 (fun i ↦ (a i : H i)), s • tprod 𝕜 (fun i ↦ (b i : H i))⟫_𝕜 =
        ⟪r • tprod 𝕜 a, s • tprod 𝕜 b⟫_𝕜
      rw [inner_smul_left_aux, inner_smul_right_aux, inner_smul_left_aux, inner_smul_right_aux]
      change conj r * (s * innerLeftAddHom (tprod 𝕜 _).toPi (tprod 𝕜 _).toPi) =
        conj r * (s * innerLeftAddHom (tprod 𝕜 a).toPi (tprod 𝕜 b).toPi)
      rw [inner_tprod_tprod_aux, inner_tprod_tprod_aux]
      congr 2
    | add v₁ v₂ hv₁ hv₂ =>
      simp only [toPi_add, map_add, hv₁, hv₂]
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [toPi_add, map_add, AddMonoidHom.add_apply, hu₁, hu₂]

private lemma inner_self_of_basis [DecidableEq ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (e : ∀ i, OrthonormalBasis (κ i) 𝕜 (H i)) (y : PiTensorHilbert 𝕜 H) :
    ⟪y, y⟫_𝕜 = ∑ p : ∀ i, κ i,
      (‖(Basis.piTensorProduct fun i ↦ (e i).toBasis).repr y.toPi p‖ ^ 2 : 𝕜) := by
  classical
  let B := Basis.piTensorProduct (fun i ↦ (e i).toBasis)
  have hy : y = ∑ p : ∀ i, κ i, B.repr y.toPi p • tprod 𝕜 (fun i ↦ e i (p i)) := by
    apply toPi_injective
    conv_lhs => rw [← B.sum_repr y.toPi]
    rw [toPi_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [toPi_smul, toPi_tprod, Basis.piTensorProduct_apply]; rfl
  conv_lhs => rw [hy]
  have hsum_left : ∀ (f : (∀ i, κ i) → PiTensorHilbert 𝕜 H) (z : PiTensorHilbert 𝕜 H)
      (s : Finset (∀ i, κ i)), ⟪∑ p ∈ s, f p, z⟫_𝕜 = ∑ p ∈ s, ⟪f p, z⟫_𝕜 := by
    intro f z s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      simpa using inner_smul_left_aux (0 : PiTensorHilbert 𝕜 H) z 0
    | insert a s has ih =>
      simp only [Finset.sum_insert has, inner_add_left_aux, ih]
  have hsum_right : ∀ (z : PiTensorHilbert 𝕜 H) (f : (∀ i, κ i) → PiTensorHilbert 𝕜 H)
      (s : Finset (∀ i, κ i)), ⟪z, ∑ p ∈ s, f p⟫_𝕜 = ∑ p ∈ s, ⟪z, f p⟫_𝕜 := by
    intro z f s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      simpa using inner_smul_right_aux z (0 : PiTensorHilbert 𝕜 H) 0
    | insert a s has ih =>
      simp only [Finset.sum_insert has, inner_add_right_aux, ih]
  rw [hsum_left]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hsum_right, Finset.sum_eq_single p]
  · rw [inner_smul_left_aux, inner_smul_right_aux]
    change conj (B.repr y.toPi p) * (B.repr y.toPi p *
      innerLeftAddHom (tprod 𝕜 (fun i ↦ e i (p i))).toPi
        (tprod 𝕜 (fun i ↦ e i (p i))).toPi) = _
    rw [inner_tprod_tprod_aux]
    have h1 : (∏ i, ⟪e i (p i), e i (p i)⟫_𝕜) = 1 :=
      Finset.prod_eq_one fun i _ ↦ (e i).inner_eq_one (p i)
    rw [h1, mul_one, mul_comm, RCLike.mul_conj]
  · intro q _ hqp
    rw [inner_smul_left_aux, inner_smul_right_aux]
    change conj (B.repr y.toPi p) * (B.repr y.toPi q *
      innerLeftAddHom (tprod 𝕜 (fun i ↦ e i (p i))).toPi
        (tprod 𝕜 (fun i ↦ e i (q i))).toPi) = 0
    rw [inner_tprod_tprod_aux]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hqp
    rw [Finset.prod_eq_zero (Finset.mem_univ i) ((e i).inner_eq_zero hi.symm), mul_zero, mul_zero]
  · intro hp
    exact absurd (Finset.mem_univ p) hp

private lemma re_inner_self_nonneg_aux (x : PiTensorHilbert 𝕜 H) :
    0 ≤ RCLike.re ⟪x, x⟫_𝕜 := by
  classical
  obtain ⟨U, hFG, x', hx'⟩ := PiTensorProduct.exists_fg_submodule_mapIncl_eq x.toPi
  have hfin : ∀ i, FiniteDimensional 𝕜 (U i) := fun i ↦ Module.Finite.iff_fg.mpr (hFG i)
  let e := fun i ↦ stdOrthonormalBasis 𝕜 (U i)
  let y : PiTensorHilbert 𝕜 (fun i ↦ U i) := ofPi x'
  have hxy : ⟪x, x⟫_𝕜 = ⟪y, y⟫_𝕜 := by
    change innerLeftAddHom x.toPi x.toPi = innerLeftAddHom y.toPi y.toPi
    rw [← hx']
    exact inner_mapIncl_mapIncl U y y
  rw [hxy, inner_self_of_basis e y, map_sum]
  refine Finset.sum_nonneg fun p _ ↦ ?_
  rw [← RCLike.ofReal_pow, RCLike.ofReal_re]
  exact sq_nonneg _

private lemma inner_definite_aux (x : PiTensorHilbert 𝕜 H) (hx : ⟪x, x⟫_𝕜 = 0) : x = 0 := by
  classical
  obtain ⟨U, hFG, x', hx'⟩ := PiTensorProduct.exists_fg_submodule_mapIncl_eq x.toPi
  have hfin : ∀ i, FiniteDimensional 𝕜 (U i) := fun i ↦ Module.Finite.iff_fg.mpr (hFG i)
  let e := fun i ↦ stdOrthonormalBasis 𝕜 (U i)
  let B := Basis.piTensorProduct (fun i ↦ (e i).toBasis)
  let y : PiTensorHilbert 𝕜 (fun i ↦ U i) := ofPi x'
  have hxy : ⟪x, x⟫_𝕜 = ⟪y, y⟫_𝕜 := by
    change innerLeftAddHom x.toPi x.toPi = innerLeftAddHom y.toPi y.toPi
    rw [← hx']
    exact inner_mapIncl_mapIncl U y y
  rw [hxy, inner_self_of_basis e y] at hx
  have hre : ∑ p : ∀ i, Fin (Module.finrank 𝕜 (U i)), ‖B.repr y.toPi p‖ ^ 2 = 0 := by
    have h0 := congrArg RCLike.re hx
    rw [map_sum, map_zero] at h0
    simpa only [← RCLike.ofReal_pow, RCLike.ofReal_re] using h0
  have hcoord : ∀ p, B.repr y.toPi p = 0 := fun p ↦ by
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hre p
      (Finset.mem_univ p)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hy0 : y.toPi = 0 := B.ext_elem fun p ↦ by simp [hcoord p]
  apply toPi_injective
  rw [← hx', toPi_zero]
  change PiTensorProduct.mapIncl U y.toPi = 0
  rw [hy0, map_zero]

/-- `InnerProductSpace.Core 𝕜 (PiTensorHilbert 𝕜 H)` constructed from `inner_tprod_tprod` and
finitely generated submodule exhaustion. -/
@[no_expose, instance_reducible]
def innerCore : InnerProductSpace.Core 𝕜 (PiTensorHilbert 𝕜 H) where
  conj_inner_symm := conj_inner_symm_aux
  re_inner_nonneg := re_inner_self_nonneg_aux
  definite := inner_definite_aux
  add_left := inner_add_left_aux
  smul_left := inner_smul_left_aux

end InnerAux

section CoreInstances

/-- Auxiliary local core instance used to derive `NormedAddCommGroup` and `InnerProductSpace`. -/
local instance instInnerCorePiTensorHilbert : InnerProductSpace.Core 𝕜 (PiTensorHilbert 𝕜 H) :=
  innerCore (𝕜 := 𝕜) (H := H)

/-- Normed additive commutative group structure on `PiTensorHilbert 𝕜 H` induced by
`InnerProductSpace.PiTensorHilbert.innerCore`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (PiTensorHilbert 𝕜 H) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := 𝕜)

/-- Inner product space structure on `PiTensorHilbert 𝕜 H` induced by
`InnerProductSpace.PiTensorHilbert.innerCore`. -/
instance instInnerProductSpace : InnerProductSpace 𝕜 (PiTensorHilbert 𝕜 H) :=
  InnerProductSpace.ofCore _

end CoreInstances

/-- Inner product of two pure tensors in `PiTensorHilbert 𝕜 H` equals the product of the
coordinate inner products. -/
@[simp, grind =]
theorem inner_tprod_tprod (x y : ∀ i, H i) :
    ⟪tprod 𝕜 x, tprod 𝕜 y⟫_𝕜 = ∏ i, ⟪x i, y i⟫_𝕜 :=
  inner_tprod_tprod_aux x y

/-- The norm of a pure tensor in `PiTensorHilbert 𝕜 H` equals the product of the coordinate
norms. -/
@[simp, grind =]
theorem norm_tprod (x : ∀ i, H i) : ‖tprod 𝕜 x‖ = ∏ i, ‖x i‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) |>.mp ?_
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), inner_tprod_tprod]
  have hprod : (∏ i, ⟪x i, x i⟫_𝕜) = ((∏ i, ‖x i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (x i), ← RCLike.ofReal_pow]
  rw [hprod, RCLike.ofReal_re, Finset.prod_pow]

/-- Two elements of `PiTensorHilbert 𝕜 H` coincide if their inner products against all pure tensors
from the left coincide. -/
theorem ext_inner_tprod_left {u v : PiTensorHilbert 𝕜 H}
    (h : ∀ x : ∀ i, H i, ⟪tprod 𝕜 x, u⟫_𝕜 = ⟪tprod 𝕜 x, v⟫_𝕜) : u = v := by
  refine ext_inner_left 𝕜 fun w ↦ ?_
  induction w using PiTensorHilbert.induction_on with
  | smul_tprod r x => simp only [inner_smul_left, h x]
  | add a b ha hb => simp only [inner_add_left, ha, hb]

/-- Two elements of `PiTensorHilbert 𝕜 H` coincide if their inner products against all pure tensors
from the right coincide. -/
theorem ext_inner_tprod_right {u v : PiTensorHilbert 𝕜 H}
    (h : ∀ x : ∀ i, H i, ⟪u, tprod 𝕜 x⟫_𝕜 = ⟪v, tprod 𝕜 x⟫_𝕜) : u = v := by
  refine ext_inner_tprod_left fun x ↦ ?_
  rw [← inner_conj_symm _ u, ← inner_conj_symm _ v, h x]

/-- Tensor products of orthonormal families form an orthonormal family in `PiTensorHilbert 𝕜 H`. -/
theorem orthonormal_tprod {κ : ι → Type*} {b : ∀ i, κ i → H i}
    (hb : ∀ i, Orthonormal 𝕜 (b i)) :
    Orthonormal 𝕜 (fun p : ∀ i, κ i ↦ tprod 𝕜 (fun i ↦ b i (p i))) := by
  classical
  rw [orthonormal_iff_ite]
  intro p q
  rw [inner_tprod_tprod]
  split_ifs with hpq
  · subst hpq
    exact Finset.prod_eq_one fun i _ ↦ by simpa using orthonormal_iff_ite.mp (hb i) (p i) (p i)
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hpq
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((hb i).inner_eq_zero hi)

end InnerAndNorm

/-! ### 3. Canonical Isometries on `PiTensorHilbert` -/

section Isometries

variable {𝕜 ι ι₂ ι₃ : Type*} [RCLike 𝕜]
  {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]

private lemma linearEquiv_inner_eq_of_tprod {E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (L : PiTensorHilbert 𝕜 H ≃ₗ[𝕜] E)
    (hL : ∀ a b : ∀ i, H i, ⟪L (tprod 𝕜 a), L (tprod 𝕜 b)⟫_𝕜 = ⟪tprod 𝕜 a, tprod 𝕜 b⟫_𝕜)
    (x y : PiTensorHilbert 𝕜 H) : ⟪L x, L y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  induction x using PiTensorHilbert.induction_on with
  | smul_tprod r a =>
    induction y using PiTensorHilbert.induction_on with
    | smul_tprod s b => simp only [map_smul, inner_smul_left, inner_smul_right, hL a b]
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, inner_add_right, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, inner_add_left, hx₁, hx₂]

private lemma tensor_linearEquiv_inner_eq_of_tmul_tprod {ι' : Type*} [Fintype ι']
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace 𝕜 A]
    {K : ι' → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (L : A ⊗[𝕜] PiTensorHilbert 𝕜 K ≃ₗ[𝕜] E)
    (hL : ∀ (x₁ x₂ : A) (m₁ m₂ : ∀ i, K i),
      ⟪L (x₁ ⊗ₜ[𝕜] tprod 𝕜 m₁), L (x₂ ⊗ₜ[𝕜] tprod 𝕜 m₂)⟫_𝕜 =
        ⟪x₁, x₂⟫_𝕜 * ⟪tprod 𝕜 m₁, tprod 𝕜 m₂⟫_𝕜)
    (u v : A ⊗[𝕜] PiTensorHilbert 𝕜 K) : ⟪L u, L v⟫_𝕜 = ⟪u, v⟫_𝕜 := by
  induction u using TensorProduct.inductionOn with
  | tmul x₁ z₁ =>
    induction z₁ using PiTensorHilbert.induction_on with
    | smul_tprod r m₁ =>
      induction v using TensorProduct.inductionOn with
      | tmul x₂ z₂ =>
        induction z₂ using PiTensorHilbert.induction_on with
        | smul_tprod s m₂ =>
          simp only [TensorProduct.tmul_smul, map_smul, inner_smul_left, inner_smul_right,
            hL x₁ x₂ m₁ m₂, TensorProduct.inner_tmul]
        | add z₂₁ z₂₂ hz₁ hz₂ =>
          simp only [TensorProduct.tmul_add, map_add, inner_add_right, hz₁, hz₂]
      | add v₁ v₂ hv₁ hv₂ => simp only [map_add, inner_add_right, hv₁, hv₂]
    | add z₁₁ z₁₂ hz₁ hz₂ =>
      simp only [TensorProduct.tmul_add, map_add, inner_add_left, hz₁, hz₂]
  | add u₁ u₂ hu₁ hu₂ => simp only [map_add, inner_add_left, hu₁, hu₂]

private lemma pi_lie_ext_tprod {E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {A B : PiTensorHilbert 𝕜 H ≃ₗᵢ[𝕜] E}
    (h : ∀ x : ∀ i, H i, A (tprod 𝕜 x) = B (tprod 𝕜 x)) : A = B := by
  ext z
  exact LinearMap.congr_fun (hom_ext h) z

/-- Reindexing an uncompleted Hilbert tensor product along `e : ι ≃ ι₂` is a linear isometric
equivalence. -/
@[no_expose]
def reindexIsometry [Fintype ι] [Fintype ι₂] (e : ι ≃ ι₂) :
    PiTensorHilbert 𝕜 H ≃ₗᵢ[𝕜] PiTensorHilbert 𝕜 (fun i ↦ H (e.symm i)) :=
  let L := (equiv 𝕜 H).trans ((PiTensorProduct.reindex 𝕜 H e).trans
    (equiv 𝕜 (fun i ↦ H (e.symm i))).symm)
  { toLinearEquiv := L
    norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← inner_self_eq_norm_sq (𝕜 := 𝕜)]
      exact congrArg RCLike.re <| linearEquiv_inner_eq_of_tprod L (fun a b ↦ by
        simp only [L, LinearEquiv.trans_apply, equiv_apply, toPi_tprod,
          PiTensorProduct.reindex_tprod, equiv_symm_apply, ofPi_tprod, inner_tprod_tprod]
        exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl) x x }

@[simp]
theorem reindexIsometry_tprod [Fintype ι] [Fintype ι₂] (e : ι ≃ ι₂) (x : ∀ i, H i) :
    reindexIsometry e (tprod 𝕜 x) = tprod 𝕜 (fun i ↦ x (e.symm i)) := by
  simp [reindexIsometry]

@[simp]
theorem reindexIsometry_refl [Fintype ι] :
    reindexIsometry (𝕜 := 𝕜) (H := H) (Equiv.refl ι) = LinearIsometryEquiv.refl 𝕜 _ :=
  pi_lie_ext_tprod fun x ↦ by
    rw [reindexIsometry_tprod]
    rfl

@[simp]
theorem reindexIsometry_trans [Fintype ι] [Fintype ι₂] [Fintype ι₃]
    (e : ι ≃ ι₂) (e' : ι₂ ≃ ι₃) :
    (reindexIsometry (𝕜 := 𝕜) (H := H) e).trans (reindexIsometry e') =
      reindexIsometry (e.trans e') :=
  pi_lie_ext_tprod fun x ↦
    (LinearIsometryEquiv.trans_apply _ _ _).trans <|
      (congrArg (reindexIsometry e') (reindexIsometry_tprod e x)).trans <|
        (reindexIsometry_tprod e' _).trans (reindexIsometry_tprod (e.trans e') x).symm

@[simp]
theorem reindexIsometry_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [Fintype ι] [Fintype ι₂] (e : ι ≃ ι₂) :
    (reindexIsometry (𝕜 := 𝕜) (H := fun _ ↦ E) e).symm = reindexIsometry e.symm :=
  pi_lie_ext_tprod fun x ↦ by
    refine (reindexIsometry (𝕜 := 𝕜) (H := fun _ ↦ E) e).injective ?_
    simp

@[simp]
theorem reindexIsometry_symm_tprod [Fintype ι] [Fintype ι₂] (e : ι ≃ ι₂) (x : ∀ i, H i) :
    (reindexIsometry e).symm (tprod 𝕜 (fun i ↦ x (e.symm i))) = tprod 𝕜 x := by
  refine (reindexIsometry e).injective ?_
  simp

/-- Over an empty index type, `PiTensorHilbert 𝕜 H` is linearly isometric to `𝕜`. -/
@[no_expose]
def isEmptyIsometry [Fintype ι] [IsEmpty ι] : PiTensorHilbert 𝕜 H ≃ₗᵢ[𝕜] 𝕜 :=
  let L := (equiv 𝕜 H).trans (PiTensorProduct.isEmptyEquiv ι)
  { toLinearEquiv := L
    norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← inner_self_eq_norm_sq (𝕜 := 𝕜)]
      exact congrArg RCLike.re <| linearEquiv_inner_eq_of_tprod L (fun a b ↦ by
        simp [L]) x x }

@[simp]
theorem isEmptyIsometry_tprod [Fintype ι] [IsEmpty ι] (x : ∀ i, H i) :
    isEmptyIsometry (𝕜 := 𝕜) (H := H) (tprod 𝕜 x) = 1 := by
  simp [isEmptyIsometry]

@[simp]
theorem isEmptyIsometry_symm_apply [Fintype ι] [IsEmpty ι] (r : 𝕜) :
    (isEmptyIsometry (𝕜 := 𝕜) (H := H)).symm r = r • tprod 𝕜 isEmptyElim := by
  refine (isEmptyIsometry (𝕜 := 𝕜) (H := H)).injective ?_
  simp [map_smul]

/-- Over a subsingleton index type with element `i₀`, `PiTensorHilbert 𝕜 H` is linearly isometric
to `H i₀`. -/
@[no_expose]
def subsingletonIsometry [Fintype ι] [Subsingleton ι] (i₀ : ι) :
    PiTensorHilbert 𝕜 H ≃ₗᵢ[𝕜] H i₀ :=
  let L := (equiv 𝕜 H).trans (PiTensorProduct.subsingletonEquiv i₀)
  { toLinearEquiv := L
    norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← inner_self_eq_norm_sq (𝕜 := 𝕜)]
      exact congrArg RCLike.re <| linearEquiv_inner_eq_of_tprod L (fun a b ↦ by
        simp [L, Fintype.prod_subsingleton _ i₀]) x x }

@[simp]
theorem subsingletonIsometry_tprod [Fintype ι] [Subsingleton ι] (i₀ : ι) (x : ∀ i, H i) :
    subsingletonIsometry (𝕜 := 𝕜) (H := H) i₀ (tprod 𝕜 x) = x i₀ := by
  simp [subsingletonIsometry]

@[simp]
theorem subsingletonIsometry_symm_apply [Fintype ι] [Subsingleton ι] (i₀ : ι) (v : H i₀) :
    (subsingletonIsometry (𝕜 := 𝕜) (H := H) i₀).symm v =
      tprod 𝕜 (Function.update (0 : ∀ i, H i) i₀ v) := by
  refine (subsingletonIsometry (𝕜 := 𝕜) (H := H) i₀).injective ?_
  simp

/-- Single-slot insertion linear isometric equivalence
`H j ⊗[𝕜] PiTensorHilbert 𝕜 (fun i : ({j}ᶜ : Set ι) ↦ H i) ≃ₗᵢ[𝕜] PiTensorHilbert 𝕜 H`. -/
@[no_expose]
def singleSlotInsertIsometry [Fintype ι] [DecidableEq ι] (j : ι) :
    H j ⊗[𝕜] PiTensorHilbert 𝕜 (fun i : ({j}ᶜ : Set ι) ↦ H i) ≃ₗᵢ[𝕜] PiTensorHilbert 𝕜 H :=
  let L := (LinearEquiv.lTensor (H j) (equiv 𝕜 (fun i : ({j}ᶜ : Set ι) ↦ H i))).trans
    ((PiTensorProduct.singleSlotInsertEquiv 𝕜 H j).trans (equiv 𝕜 H).symm)
  { toLinearEquiv := L
    norm_map' := fun u ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← inner_self_eq_norm_sq (𝕜 := 𝕜)]
      exact congrArg RCLike.re <| tensor_linearEquiv_inner_eq_of_tmul_tprod L (fun x₁ x₂ m₁ m₂ ↦ by
        simp only [L, LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul, equiv_apply, toPi_tprod,
          PiTensorProduct.singleSlotInsertEquiv_tmul_tprod, equiv_symm_apply, ofPi_tprod,
          inner_tprod_tprod]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          Function.subtypeNeLift_compl_self, Function.subtypeNeLift_compl_self]
        congr 1
        let e : ↥(Finset.univ.erase j) ≃ ↥({j}ᶜ : Set ι) :=
          { toFun := fun i ↦ ⟨i.1, (Finset.mem_erase.mp i.2).1⟩
            invFun := fun i ↦ ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        rw [← Finset.prod_coe_sort (Finset.univ.erase j)]
        refine Fintype.prod_equiv e _ _ fun i ↦ ?_
        rw [Function.subtypeNeLift_compl_of_ne j m₁ x₁ i.1 (Finset.mem_erase.mp i.2).1,
          Function.subtypeNeLift_compl_of_ne j m₂ x₂ i.1 (Finset.mem_erase.mp i.2).1]; rfl) u u }

@[simp]
theorem singleSlotInsertIsometry_tmul_tprod [Fintype ι] [DecidableEq ι] (j : ι)
    (x : H j) (m : ∀ i : ({j}ᶜ : Set ι), H i) :
    singleSlotInsertIsometry j (x ⊗ₜ[𝕜] tprod 𝕜 m) =
      tprod 𝕜 (Function.subtypeNeLift j m x) := by
  simp [singleSlotInsertIsometry]

theorem singleSlotInsertIsometry_tmul_tprod_restriction [Fintype ι] [DecidableEq ι]
    (j : ι) (x : H j) (f : ∀ i, H i) :
    singleSlotInsertIsometry j (x ⊗ₜ[𝕜] tprod 𝕜 (fun i : ({j}ᶜ : Set ι) ↦ f i)) =
      tprod 𝕜 (Function.update f j x) := by
  rw [singleSlotInsertIsometry_tmul_tprod, Function.subtypeNeLift_restriction_eq_update]

@[simp]
theorem singleSlotInsertIsometry_symm_tprod [Fintype ι] [DecidableEq ι]
    (j : ι) (f : ∀ i, H i) :
    (singleSlotInsertIsometry (𝕜 := 𝕜) (H := H) j).symm (tprod 𝕜 f) =
      f j ⊗ₜ[𝕜] tprod 𝕜 (fun i : ({j}ᶜ : Set ι) ↦ f i) := by
  refine (singleSlotInsertIsometry (𝕜 := 𝕜) (H := H) j).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply, singleSlotInsertIsometry_tmul_tprod_restriction,
    Function.update_eq_self]

/-- Prepending an initial factor `H 0` to `PiTensorHilbert 𝕜 (fun i : Fin n ↦ H i.succ)` gives a
linear isometric equivalence onto `PiTensorHilbert 𝕜 H`. -/
@[no_expose]
def finConsIsometry {n : ℕ} (H : Fin (n + 1) → Type*)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)] :
    H 0 ⊗[𝕜] PiTensorHilbert 𝕜 (fun i : Fin n ↦ H i.succ) ≃ₗᵢ[𝕜] PiTensorHilbert 𝕜 H :=
  let L := (LinearEquiv.lTensor (H 0) (equiv 𝕜 (fun i : Fin n ↦ H i.succ))).trans
    ((PiTensorProduct.finConsEquiv 𝕜 H).trans (equiv 𝕜 H).symm)
  { toLinearEquiv := L
    norm_map' := fun u ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← inner_self_eq_norm_sq (𝕜 := 𝕜)]
      exact congrArg RCLike.re <| tensor_linearEquiv_inner_eq_of_tmul_tprod L (fun x₁ x₂ m₁ m₂ ↦ by
        simp [L, Fin.prod_univ_succ]) u u }

@[simp]
theorem finConsIsometry_tmul_tprod {n : ℕ} (H : Fin (n + 1) → Type*)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    (x : H 0) (m : ∀ i : Fin n, H i.succ) :
    finConsIsometry H (x ⊗ₜ[𝕜] tprod 𝕜 m) = tprod 𝕜 (Fin.cons x m) := by
  simp [finConsIsometry]

@[simp]
theorem finConsIsometry_symm_tprod {n : ℕ} (H : Fin (n + 1) → Type*)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    (m : ∀ i, H i) :
    (finConsIsometry (𝕜 := 𝕜) H).symm (tprod 𝕜 m) = m 0 ⊗ₜ[𝕜] tprod 𝕜 (Fin.tail m) := by
  refine (finConsIsometry (𝕜 := 𝕜) H).injective ?_
  simp

end Isometries

end PiTensorHilbert

/-! ### 4. Completed Hilbert Tensor Product `CompletedPiTensorHilbert` -/

/-- The completed Hilbert tensor product $\widehat{\bigotimes}_{i \in \iota} H_i$, defined as
the uniform completion of `PiTensorHilbert 𝕜 H`. -/
abbrev CompletedPiTensorHilbert (𝕜 : Type*) {ι : Type*} (H : ι → Type*) [RCLike 𝕜] [Fintype ι]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)] :=
  UniformSpace.Completion (PiTensorHilbert 𝕜 H)

namespace CompletedPiTensorHilbert

section Basic

variable {𝕜 ι : Type*} {H : ι → Type*} [RCLike 𝕜] [Fintype ι]
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]

variable (𝕜) in
/-- Pure (elementary) tensor `⨂ₜ[𝕜] i, x i` embedded into `CompletedPiTensorHilbert 𝕜 H`. -/
def tprod (x : ∀ i, H i) : CompletedPiTensorHilbert 𝕜 H :=
  (PiTensorHilbert.tprod 𝕜 x : PiTensorHilbert 𝕜 H)

/-- Unfolding identity for `InnerProductSpace.CompletedPiTensorHilbert.tprod`. -/
theorem tprod_def (x : ∀ i, H i) :
    tprod 𝕜 x =
      ((PiTensorHilbert.tprod 𝕜 x : PiTensorHilbert 𝕜 H) : CompletedPiTensorHilbert 𝕜 H) :=
  rfl

/-- Inner product of two pure tensors in `CompletedPiTensorHilbert 𝕜 H`. -/
@[simp, grind =]
theorem inner_tprod_tprod (x y : ∀ i, H i) :
    ⟪tprod 𝕜 x, tprod 𝕜 y⟫_𝕜 = ∏ i, ⟪x i, y i⟫_𝕜 := by
  rw [tprod_def, tprod_def, UniformSpace.Completion.inner_coe, PiTensorHilbert.inner_tprod_tprod]

/-- Norm of a pure tensor in `CompletedPiTensorHilbert 𝕜 H`. -/
@[simp, grind =]
theorem norm_tprod (x : ∀ i, H i) : ‖tprod 𝕜 x‖ = ∏ i, ‖x i‖ := by
  rw [tprod_def, UniformSpace.Completion.norm_coe, PiTensorHilbert.norm_tprod]

/-- A pure tensor in `CompletedPiTensorHilbert 𝕜 H` vanishes if any coordinate vanishes. -/
theorem tprod_coord_zero (x : ∀ i, H i) (i : ι) (hi : x i = 0) : tprod 𝕜 x = 0 := by
  rw [tprod_def, PiTensorHilbert.tprod_coord_zero x i hi, UniformSpace.Completion.coe_zero]

/-- Additivity of `InnerProductSpace.CompletedPiTensorHilbert.tprod` in a single slot. -/
theorem tprod_update_add [DecidableEq ι] (x : ∀ i, H i) (i : ι) (u v : H i) :
    tprod 𝕜 (Function.update x i (u + v)) =
      tprod 𝕜 (Function.update x i u) + tprod 𝕜 (Function.update x i v) := by
  rw [tprod_def, tprod_def, tprod_def, PiTensorHilbert.tprod_update_add,
    UniformSpace.Completion.coe_add]

/-- Scalar homogeneity of `InnerProductSpace.CompletedPiTensorHilbert.tprod` in a single slot. -/
theorem tprod_update_smul [DecidableEq ι] (x : ∀ i, H i) (i : ι) (c : 𝕜) (v : H i) :
    tprod 𝕜 (Function.update x i (c • v)) = c • tprod 𝕜 (Function.update x i v) := by
  rw [tprod_def, tprod_def, PiTensorHilbert.tprod_update_smul, UniformSpace.Completion.coe_smul]

/-- Scaling one coordinate of `InnerProductSpace.CompletedPiTensorHilbert.tprod` scales the pure
tensor. -/
@[simp]
theorem tprod_smul_coord [DecidableEq ι] (x : ∀ i, H i) (i : ι) (c : 𝕜) :
    tprod 𝕜 (Function.update x i (c • x i)) = c • tprod 𝕜 x := by
  rw [tprod_update_smul, Function.update_eq_self]

variable (𝕜 H) in
/-- Pure tensor map `tprod 𝕜` as a bundled `𝕜`-multilinear map. -/
def tprodMultilinear : MultilinearMap (RingHom.id 𝕜) H (CompletedPiTensorHilbert 𝕜 H) where
  toFun := tprod 𝕜
  map_update_add' := @fun _ m i u v ↦ tprod_update_add m i u v
  map_update_smul' := @fun _ m i c v ↦ tprod_update_smul m i c v

@[simp]
theorem tprodMultilinear_apply (x : ∀ i, H i) : tprodMultilinear 𝕜 H x = tprod 𝕜 x := rfl

variable (𝕜 H) in
/-- Pure tensor map `tprod 𝕜` as a jointly continuous `𝕜`-multilinear map. -/
def tprodL : ContinuousMultilinearMap 𝕜 H (CompletedPiTensorHilbert 𝕜 H) :=
  (tprodMultilinear 𝕜 H).mkContinuous 1 fun x ↦ by
    rw [tprodMultilinear_apply, norm_tprod, one_mul]

@[simp]
theorem tprodL_apply (x : ∀ i, H i) : tprodL 𝕜 H x = tprod 𝕜 x := rfl

/-- Joint continuity of `InnerProductSpace.CompletedPiTensorHilbert.tprod 𝕜`. -/
@[fun_prop]
theorem continuous_tprod : Continuous (tprod 𝕜 (H := H)) :=
  (tprodL 𝕜 H).cont

/-- The linear span of pure tensors is dense in `CompletedPiTensorHilbert 𝕜 H`. -/
theorem dense_span_tprod :
    Dense (Submodule.span 𝕜 (Set.range (tprod 𝕜 (H := H))) :
      Set (CompletedPiTensorHilbert 𝕜 H)) := by
  refine UniformSpace.Completion.denseRange_coe.mono ?_
  rintro _ ⟨y, rfl⟩
  have hy : y ∈ Submodule.span 𝕜 (Set.range (PiTensorHilbert.tprod 𝕜 (H := H))) := by
    rw [PiTensorHilbert.span_tprod_eq_top]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨x, rfl⟩
  · rw [UniformSpace.Completion.coe_zero]
    exact (Submodule.span 𝕜 (Set.range (tprod 𝕜 (H := H)))).zero_mem
  · intro a b _ _ ha hb
    rw [UniformSpace.Completion.coe_add]
    exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    rw [UniformSpace.Completion.coe_smul]
    exact Submodule.smul_mem _ c ha

/-- The closed linear span of pure tensors equals `⊤` in `CompletedPiTensorHilbert 𝕜 H`. -/
@[simp]
theorem topologicalClosure_span_tprod :
    (Submodule.span 𝕜 (Set.range (tprod 𝕜 (H := H)))).topologicalClosure = ⊤ :=
  Submodule.dense_iff_topologicalClosure_eq_top.mp dense_span_tprod

/-- Two continuous `𝕜`-linear maps out of `CompletedPiTensorHilbert 𝕜 H` agree if they agree on
all pure tensors. -/
@[ext]
theorem hom_ext {E : Type*} [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] [T2Space E]
    {S T : CompletedPiTensorHilbert 𝕜 H →L[𝕜] E}
    (h : ∀ x : ∀ i, H i, S (tprod 𝕜 x) = T (tprod 𝕜 x)) : S = T := by
  refine ContinuousLinearMap.ext fun z ↦
    closure_minimal (fun u hu ↦ ?_) (isClosed_eq S.continuous T.continuous) (dense_span_tprod z)
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hu
  · rintro _ ⟨x, rfl⟩; exact h x
  · intro a b _ _ (ha : S a = T a) (hb : S b = T b)
    change S (a + b) = T (a + b); rw [map_add, map_add, ha, hb]
  · intro c a _ (ha : S a = T a)
    change S (c • a) = T (c • a); rw [map_smul, map_smul, ha]

/-- Two elements of `CompletedPiTensorHilbert 𝕜 H` coincide if their inner products with all pure
tensors on the left coincide. -/
theorem ext_inner_tprod_left {u v : CompletedPiTensorHilbert 𝕜 H}
    (h : ∀ x : ∀ i, H i, ⟪tprod 𝕜 x, u⟫_𝕜 = ⟪tprod 𝕜 x, v⟫_𝕜) : u = v := by
  refine ext_inner_left 𝕜 fun w ↦
    closure_minimal (fun y hy ↦ ?_)
      (isClosed_eq (Continuous.inner continuous_id continuous_const)
        (Continuous.inner continuous_id continuous_const))
      (dense_span_tprod w)
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hy
  · rintro _ ⟨x, rfl⟩; exact h x
  · intro a b _ _ (ha : ⟪a, u⟫_𝕜 = ⟪a, v⟫_𝕜) (hb : ⟪b, u⟫_𝕜 = ⟪b, v⟫_𝕜)
    change ⟪a + b, u⟫_𝕜 = ⟪a + b, v⟫_𝕜; rw [inner_add_left, inner_add_left, ha, hb]
  · intro c a _ (ha : ⟪a, u⟫_𝕜 = ⟪a, v⟫_𝕜)
    change ⟪c • a, u⟫_𝕜 = ⟪c • a, v⟫_𝕜; rw [inner_smul_left, inner_smul_left, ha]

/-- Two elements of `CompletedPiTensorHilbert 𝕜 H` coincide if their inner products with all pure
tensors on the right coincide. -/
theorem ext_inner_tprod_right {u v : CompletedPiTensorHilbert 𝕜 H}
    (h : ∀ x : ∀ i, H i, ⟪u, tprod 𝕜 x⟫_𝕜 = ⟪v, tprod 𝕜 x⟫_𝕜) : u = v := by
  refine ext_inner_tprod_left fun x ↦ ?_
  rw [← inner_conj_symm _ u, ← inner_conj_symm _ v, h x]

end Basic

/-! ### 5. Orthonormal Systems and Hilbert Basis on `CompletedPiTensorHilbert` -/

section OrthonormalAndBasis

variable {𝕜 ι : Type*} {H : ι → Type*} [RCLike 𝕜] [Fintype ι]
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]

/-- Tensor products of orthonormal families form an orthonormal family in
`CompletedPiTensorHilbert 𝕜 H`. -/
theorem orthonormal_tprod {κ : ι → Type*} {b : ∀ i, κ i → H i}
    (hb : ∀ i, Orthonormal 𝕜 (b i)) :
    Orthonormal 𝕜 (fun p : ∀ i, κ i ↦ tprod 𝕜 (fun i ↦ b i (p i))) := by
  classical
  rw [orthonormal_iff_ite]
  intro p q
  rw [inner_tprod_tprod]
  split_ifs with hpq
  · subst hpq
    exact Finset.prod_eq_one fun i _ ↦ by simpa using orthonormal_iff_ite.mp (hb i) (p i) (p i)
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hpq
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((hb i).inner_eq_zero hi)

/-- Canonical Hilbert basis of `CompletedPiTensorHilbert 𝕜 H` formed by pure tensors of a family
of Hilbert bases `b i : HilbertBasis (κ i) 𝕜 (H i)`. -/
def hilbertBasis {κ : ι → Type*} (b : ∀ i, HilbertBasis (κ i) 𝕜 (H i)) :
    HilbertBasis (∀ i, κ i) 𝕜 (CompletedPiTensorHilbert 𝕜 H) :=
  HilbertBasis.mk (orthonormal_tprod fun i ↦ (b i).orthonormal) <| by
    classical
    let M : Submodule 𝕜 (CompletedPiTensorHilbert 𝕜 H) :=
      (Submodule.span 𝕜
        (Set.range fun p : ∀ i, κ i ↦ tprod 𝕜 (fun i ↦ b i (p i)))).topologicalClosure
    have hM_closed : IsClosed (M : Set (CompletedPiTensorHilbert 𝕜 H)) :=
      Submodule.isClosed_topologicalClosure _
    have htprod_mem : ∀ x : ∀ i, H i, tprod 𝕜 x ∈ M := by
      have hsub : ∀ s : Finset ι, ∀ y : ∀ i, H i,
          (∀ i ∈ s, y i ∈ Submodule.span 𝕜 (Set.range (b i))) →
          (∀ i, i ∉ s → ∃ k, y i = b i k) →
          tprod 𝕜 y ∈ M := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro y _ hy
          choose p hp using fun i ↦ hy i (Finset.notMem_empty i)
          have hyeq : y = fun i ↦ b i (p i) := funext hp
          rw [hyeq]
          exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨p, rfl⟩)
        | insert j s hjs ih =>
          intro y hy_mem hy_out
          have hj_mem : y j ∈ Submodule.span 𝕜 (Set.range (b j)) :=
            hy_mem j (Finset.mem_insert_self j s)
          have hy_upd : y = Function.update y j (y j) := (Function.update_eq_self j y).symm
          rw [hy_upd]
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hj_mem
          · rintro _ ⟨k, rfl⟩
            refine ih (Function.update y j (b j k)) ?_ ?_
            · intro i hi
              rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hjs)]
              exact hy_mem i (Finset.mem_insert_of_mem hi)
            · intro i hi
              by_cases hij : i = j
              · subst hij; exact ⟨k, Function.update_self _ _ _⟩
              · rw [Function.update_of_ne hij]
                exact hy_out i (fun hmem ↦ hi ((Finset.mem_insert.mp hmem).resolve_left hij))
          · rw [tprod_coord_zero _ j (Function.update_self j 0 y)]
            exact M.zero_mem
          · intro u v _ _ hu hv
            rw [tprod_update_add]
            exact M.add_mem hu hv
          · intro c u _ hu
            rw [tprod_update_smul]
            exact M.smul_mem c hu
      have hdense_pi : Dense (Set.univ.pi fun i ↦
          (Submodule.span 𝕜 (Set.range (b i)) : Set (H i))) :=
        dense_pi Set.univ fun i _ ↦
          Submodule.dense_iff_topologicalClosure_eq_top.mpr (b i).dense_span
      intro x
      exact closure_minimal
        (fun y hy ↦ hsub Finset.univ y (fun i _ ↦ (Set.mem_pi.mp hy) i (Set.mem_univ i))
          (fun i hi ↦ absurd (Finset.mem_univ i) hi))
        (hM_closed.preimage continuous_tprod) (hdense_pi x)
    have hspan_le : Submodule.span 𝕜 (Set.range (tprod 𝕜 (H := H))) ≤ M :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr htprod_mem)
    rw [← topologicalClosure_span_tprod (𝕜 := 𝕜) (H := H)]
    exact Submodule.topologicalClosure_minimal _ hspan_le hM_closed

@[simp]
theorem hilbertBasis_apply {κ : ι → Type*} (b : ∀ i, HilbertBasis (κ i) 𝕜 (H i))
    (p : ∀ i, κ i) :
    hilbertBasis b p = tprod 𝕜 (fun i ↦ b i (p i)) :=
  congrFun (HilbertBasis.coe_mk _ _) p

end OrthonormalAndBasis

/-! ### 6. Canonical Isometries and Prepending on `CompletedPiTensorHilbert` -/

section Isometries

variable {𝕜 ι ι₂ ι₃ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype ι₂] [Fintype ι₃]
  {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]

/-- Reindexing a completed Hilbert tensor product along `e : ι ≃ ι₂` is a linear isometric
equivalence. -/
@[no_expose]
def reindexIsometry (e : ι ≃ ι₂) :
    CompletedPiTensorHilbert 𝕜 H ≃ₗᵢ[𝕜] CompletedPiTensorHilbert 𝕜 (fun i ↦ H (e.symm i)) :=
  let f := (PiTensorHilbert.reindexIsometry e).toLinearIsometry.completion
  let g := (PiTensorHilbert.reindexIsometry e).symm.toLinearIsometry.completion
  { toFun := f
    invFun := g
    left_inv := fun z ↦ UniformSpace.Completion.induction_on z
      (isClosed_eq (g.continuous.comp f.continuous) continuous_id) fun x ↦ by
        simp [f, g, LinearIsometry.completion_apply_coe]
    right_inv := fun z ↦ UniformSpace.Completion.induction_on z
      (isClosed_eq (f.continuous.comp g.continuous) continuous_id) fun x ↦ by
        simp [f, g, LinearIsometry.completion_apply_coe]
    map_add' := f.map_add
    map_smul' := f.map_smul
    norm_map' := f.norm_map }

@[simp]
theorem reindexIsometry_tprod (e : ι ≃ ι₂) (x : ∀ i, H i) :
    reindexIsometry e (tprod 𝕜 x) = tprod 𝕜 (fun i ↦ x (e.symm i)) := by
  rw [tprod_def, tprod_def]
  change (PiTensorHilbert.reindexIsometry e).toLinearIsometry.completion
    ((PiTensorHilbert.tprod 𝕜 x : PiTensorHilbert 𝕜 H) : CompletedPiTensorHilbert 𝕜 H) = _
  rw [LinearIsometry.completion_apply_coe, LinearIsometryEquiv.coe_toLinearIsometry,
    PiTensorHilbert.reindexIsometry_tprod]

private theorem linearIsometryEquiv_ext_tprod {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {A B : CompletedPiTensorHilbert 𝕜 H ≃ₗᵢ[𝕜] E}
    (h : ∀ x : ∀ i, H i, A (tprod 𝕜 x) = B (tprod 𝕜 x)) : A = B := by
  ext z
  have hclm : A.toContinuousLinearEquiv.toContinuousLinearMap =
      B.toContinuousLinearEquiv.toContinuousLinearMap :=
    hom_ext h
  exact DFunLike.congr_fun hclm z

@[simp]
theorem reindexIsometry_refl :
    reindexIsometry (𝕜 := 𝕜) (H := H) (Equiv.refl ι) = LinearIsometryEquiv.refl 𝕜 _ :=
  linearIsometryEquiv_ext_tprod fun x ↦ by
    rw [reindexIsometry_tprod]
    rfl

@[simp]
theorem reindexIsometry_trans (e : ι ≃ ι₂) (e' : ι₂ ≃ ι₃) :
    (reindexIsometry (𝕜 := 𝕜) (H := H) e).trans (reindexIsometry e') =
      reindexIsometry (e.trans e') :=
  linearIsometryEquiv_ext_tprod fun x ↦
    (LinearIsometryEquiv.trans_apply _ _ _).trans <|
      (congrArg (reindexIsometry e') (reindexIsometry_tprod e x)).trans <|
        (reindexIsometry_tprod e' _).trans (reindexIsometry_tprod (e.trans e') x).symm

@[simp]
theorem reindexIsometry_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (e : ι ≃ ι₂) :
    (reindexIsometry (𝕜 := 𝕜) (H := fun _ ↦ E) e).symm = reindexIsometry e.symm :=
  linearIsometryEquiv_ext_tprod fun x ↦ by
    refine (reindexIsometry (𝕜 := 𝕜) (H := fun _ ↦ E) e).injective ?_
    simp

@[simp]
theorem reindexIsometry_symm_tprod (e : ι ≃ ι₂) (x : ∀ i, H i) :
    (reindexIsometry e).symm (tprod 𝕜 (fun i ↦ x (e.symm i))) = tprod 𝕜 x := by
  refine (reindexIsometry e).injective ?_
  simp

/-- Over an empty index type, `CompletedPiTensorHilbert 𝕜 H` is linearly isometric to `𝕜`. -/
@[no_expose]
def isEmptyIsometry [IsEmpty ι] : CompletedPiTensorHilbert 𝕜 H ≃ₗᵢ[𝕜] 𝕜 :=
  let f := (PiTensorHilbert.isEmptyIsometry (𝕜 := 𝕜) (H := H)).toLinearIsometry.fromCompletion
  let g : 𝕜 →ₗᵢ[𝕜] CompletedPiTensorHilbert 𝕜 H :=
    (UniformSpace.Completion.toComplₗᵢ :
      PiTensorHilbert 𝕜 H →ₗᵢ[𝕜] CompletedPiTensorHilbert 𝕜 H).comp
      (PiTensorHilbert.isEmptyIsometry (𝕜 := 𝕜) (H := H)).symm.toLinearIsometry
  { toFun := f
    invFun := g
    left_inv := fun z ↦ UniformSpace.Completion.induction_on z
      (isClosed_eq (g.continuous.comp f.continuous) continuous_id) fun x ↦ by
        simp [f, g, LinearIsometry.fromCompletion_apply_coe]
    right_inv := fun r ↦ by
      simp [f, g, LinearIsometry.fromCompletion_apply_coe]
    map_add' := f.map_add
    map_smul' := f.map_smul
    norm_map' := f.norm_map }

@[simp]
theorem isEmptyIsometry_tprod [IsEmpty ι] (x : ∀ i, H i) :
    isEmptyIsometry (𝕜 := 𝕜) (H := H) (tprod 𝕜 x) = 1 := by
  rw [tprod_def]
  change (PiTensorHilbert.isEmptyIsometry (𝕜 := 𝕜) (H := H)).toLinearIsometry.fromCompletion
    ((PiTensorHilbert.tprod 𝕜 x : PiTensorHilbert 𝕜 H) : CompletedPiTensorHilbert 𝕜 H) = 1
  rw [LinearIsometry.fromCompletion_apply_coe, LinearIsometryEquiv.coe_toLinearIsometry,
    PiTensorHilbert.isEmptyIsometry_tprod]

@[simp]
theorem isEmptyIsometry_symm_apply [IsEmpty ι] (r : 𝕜) :
    (isEmptyIsometry (𝕜 := 𝕜) (H := H)).symm r = r • tprod 𝕜 isEmptyElim := by
  refine (isEmptyIsometry (𝕜 := 𝕜) (H := H)).injective ?_
  simp [map_smul]

/-- Over a subsingleton index type with element `i₀`, `CompletedPiTensorHilbert 𝕜 H` is linearly
isometric to `H i₀` whenever `H i₀` is complete. -/
@[no_expose]
def subsingletonIsometry [Subsingleton ι] (i₀ : ι) [CompleteSpace (H i₀)] :
    CompletedPiTensorHilbert 𝕜 H ≃ₗᵢ[𝕜] H i₀ :=
  let f :=
    (PiTensorHilbert.subsingletonIsometry (𝕜 := 𝕜) (H := H) i₀).toLinearIsometry.fromCompletion
  let g : H i₀ →ₗᵢ[𝕜] CompletedPiTensorHilbert 𝕜 H :=
    (UniformSpace.Completion.toComplₗᵢ :
      PiTensorHilbert 𝕜 H →ₗᵢ[𝕜] CompletedPiTensorHilbert 𝕜 H).comp
      (PiTensorHilbert.subsingletonIsometry (𝕜 := 𝕜) (H := H) i₀).symm.toLinearIsometry
  { toFun := f
    invFun := g
    left_inv := fun z ↦ UniformSpace.Completion.induction_on z
      (isClosed_eq (g.continuous.comp f.continuous) continuous_id) fun x ↦ by
        simp [f, g, LinearIsometry.fromCompletion_apply_coe]
    right_inv := fun v ↦ by
      simp [f, g, LinearIsometry.fromCompletion_apply_coe]
    map_add' := f.map_add
    map_smul' := f.map_smul
    norm_map' := f.norm_map }

@[simp]
theorem subsingletonIsometry_tprod [Subsingleton ι] (i₀ : ι) [CompleteSpace (H i₀)]
    (x : ∀ i, H i) :
    subsingletonIsometry (𝕜 := 𝕜) (H := H) i₀ (tprod 𝕜 x) = x i₀ := by
  rw [tprod_def]
  change (PiTensorHilbert.subsingletonIsometry (𝕜 := 𝕜) (H := H) i₀).toLinearIsometry.fromCompletion
    ((PiTensorHilbert.tprod 𝕜 x : PiTensorHilbert 𝕜 H) : CompletedPiTensorHilbert 𝕜 H) = x i₀
  rw [LinearIsometry.fromCompletion_apply_coe, LinearIsometryEquiv.coe_toLinearIsometry,
    PiTensorHilbert.subsingletonIsometry_tprod]

@[simp]
theorem subsingletonIsometry_symm_apply [Subsingleton ι] (i₀ : ι) [CompleteSpace (H i₀)]
    (v : H i₀) :
    (subsingletonIsometry (𝕜 := 𝕜) (H := H) i₀).symm v =
      tprod 𝕜 (Function.update (0 : ∀ i, H i) i₀ v) := by
  refine (subsingletonIsometry (𝕜 := 𝕜) (H := H) i₀).injective ?_
  simp

end Isometries

section FinConsPrepend

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (H : Fin (n + 1) → Type*)
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]

/-- Continuous bilinear operator prepending a vector `x : H 0` onto the completed tensor product
`CompletedPiTensorHilbert 𝕜 (fun i : Fin n ↦ H i.succ)` into `CompletedPiTensorHilbert 𝕜 H`. -/
def finConsPrepend :
    H 0 →L[𝕜] CompletedPiTensorHilbert 𝕜 (fun i : Fin n ↦ H i.succ) →L[𝕜]
      CompletedPiTensorHilbert 𝕜 H :=
  let uncompl : H 0 →
      PiTensorHilbert 𝕜 (fun i : Fin n ↦ H i.succ) →L[𝕜] CompletedPiTensorHilbert 𝕜 H :=
    fun x ↦ UniformSpace.Completion.toComplL.comp
      ((PiTensorHilbert.finConsIsometry
        (𝕜 := 𝕜) H).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (TensorProduct.mkL 𝕜 (H 0) (PiTensorHilbert 𝕜 (fun i : Fin n ↦ H i.succ)) x))
  LinearMap.mkContinuous
    { toFun := fun x ↦ (uncompl x).fromCompletion
      map_add' := fun x₁ x₂ ↦ hom_ext fun m ↦ by
        rw [tprod_def]
        simp only [uncompl, ContinuousLinearMap.comp_apply, add_apply,
          ContinuousLinearMap.fromCompletion_apply_coe, map_add]
      map_smul' := fun c x ↦ hom_ext fun m ↦ by
        rw [tprod_def]
        simp only [uncompl, ContinuousLinearMap.comp_apply, RingHom.id_apply, smul_apply,
          ContinuousLinearMap.fromCompletion_apply_coe, map_smul] }
    1
    fun x ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun z ↦ ?_
      induction z using UniformSpace.Completion.induction_on with
      | hp => exact isClosed_le (by fun_prop) (by fun_prop)
      | ih y =>
        simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.fromCompletion_apply_coe,
          uncompl, ContinuousLinearMap.comp_apply, UniformSpace.Completion.coe_toComplL,
          TensorProduct.mkL_apply_apply, UniformSpace.Completion.norm_coe]
        change ‖(PiTensorHilbert.finConsIsometry (𝕜 := 𝕜) H) (x ⊗ₜ[𝕜] y)‖ ≤ ‖x‖ * ‖y‖
        rw [LinearIsometryEquiv.norm_map, TensorProduct.norm_tmul]

theorem finConsPrepend_apply_coe (x : H 0)
    (y : PiTensorHilbert 𝕜 (fun i : Fin n ↦ H i.succ)) :
    finConsPrepend H x (y : CompletedPiTensorHilbert 𝕜 (fun i : Fin n ↦ H i.succ)) =
      ((PiTensorHilbert.finConsIsometry (𝕜 := 𝕜) H (x ⊗ₜ[𝕜] y) : PiTensorHilbert 𝕜 H) :
        CompletedPiTensorHilbert 𝕜 H) := by
  change (UniformSpace.Completion.toComplL.comp
    ((PiTensorHilbert.finConsIsometry
      (𝕜 := 𝕜) H).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (TensorProduct.mkL 𝕜 (H 0) (PiTensorHilbert 𝕜 (fun i : Fin n ↦ H i.succ)) x))).fromCompletion
    (y : CompletedPiTensorHilbert 𝕜 (fun i : Fin n ↦ H i.succ)) = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

variable {H}

/-- Action of `InnerProductSpace.CompletedPiTensorHilbert.finConsPrepend` on a pure tensor. -/
@[simp]
theorem finConsPrepend_tprod (x : H 0) (y : ∀ i : Fin n, H i.succ) :
    finConsPrepend H x (tprod 𝕜 y) = tprod 𝕜 (Fin.cons x y) := by
  rw [tprod_def, tprod_def, finConsPrepend_apply_coe, PiTensorHilbert.finConsIsometry_tmul_tprod]

/-- Exact norm identity for `InnerProductSpace.CompletedPiTensorHilbert.finConsPrepend`. -/
theorem norm_finConsPrepend_apply (x : H 0)
    (z : CompletedPiTensorHilbert 𝕜 (fun i : Fin n ↦ H i.succ)) :
    ‖finConsPrepend H x z‖ = ‖x‖ * ‖z‖ := by
  induction z using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih y =>
    rw [finConsPrepend_apply_coe, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe, LinearIsometryEquiv.norm_map, TensorProduct.norm_tmul]

/-- Operator-norm bound `‖finConsPrepend H x‖ ≤ ‖x‖`. -/
theorem norm_finConsPrepend_le (x : H 0) : ‖finConsPrepend (𝕜 := 𝕜) H x‖ ≤ ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun z ↦
    (norm_finConsPrepend_apply x z).le

/-- Inner product identity for `InnerProductSpace.CompletedPiTensorHilbert.finConsPrepend`. -/
theorem inner_finConsPrepend (x₁ x₂ : H 0)
    (z₁ z₂ : CompletedPiTensorHilbert 𝕜 (fun i : Fin n ↦ H i.succ)) :
    ⟪finConsPrepend H x₁ z₁, finConsPrepend H x₂ z₂⟫_𝕜 = ⟪x₁, x₂⟫_𝕜 * ⟪z₁, z₂⟫_𝕜 := by
  induction z₁ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih y₁ =>
    induction z₂ using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih y₂ =>
      rw [finConsPrepend_apply_coe, finConsPrepend_apply_coe,
        UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe,
        LinearIsometryEquiv.inner_map_map, TensorProduct.inner_tmul]

end FinConsPrepend

/-! ### 7. Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: over any `[RCLike 𝕜]`, the completed tensor square of
`EuclideanSpace 𝕜 (Fin 2)` contains orthonormal distinct unit pure tensors. -/
theorem exists_nontrivial_completedPiTensorHilbert (𝕜 : Type*) [RCLike 𝕜] :
    ∃ ψ₁ ψ₂ : CompletedPiTensorHilbert 𝕜 (fun _ : Fin 2 ↦ EuclideanSpace 𝕜 (Fin 2)),
      ‖ψ₁‖ = 1 ∧ ‖ψ₂‖ = 1 ∧ ⟪ψ₁, ψ₂⟫_𝕜 = 0 ∧ ψ₁ ≠ ψ₂ := by
  let e := EuclideanSpace.basisFun (Fin 2) 𝕜
  let ψ₁ : CompletedPiTensorHilbert 𝕜 (fun _ : Fin 2 ↦ EuclideanSpace 𝕜 (Fin 2)) :=
    tprod 𝕜 (fun _ ↦ e 0)
  let ψ₂ : CompletedPiTensorHilbert 𝕜 (fun _ : Fin 2 ↦ EuclideanSpace 𝕜 (Fin 2)) :=
    tprod 𝕜 (fun _ ↦ e 1)
  refine ⟨ψ₁, ψ₂, ?_, ?_, ?_, ?_⟩
  · simp [ψ₁, e.norm_eq_one]
  · simp [ψ₂, e.norm_eq_one]
  · have h01 : ⟪e 0, e 1⟫_𝕜 = 0 := e.inner_eq_zero (by decide)
    simp [ψ₁, ψ₂, h01]
  · intro heq
    have h1 : ⟪ψ₁, ψ₁⟫_𝕜 = ⟪ψ₁, ψ₂⟫_𝕜 := by rw [heq]
    have h01 : ⟪e 0, e 1⟫_𝕜 = 0 := e.inner_eq_zero (by decide)
    simp [ψ₁, ψ₂, h01] at h1

end CompletedPiTensorHilbert

end InnerProductSpace
