module

public import PaperLib.Algebra.HopfAlgebra.Antipode
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import TauCeti.LinearAlgebra.TensorPower.Basic

import TauCeti.Algebra.Coalgebra.BaseChange

/-!
# Iterated Multiplication, Iterated Comultiplication, and Graded Convolution

This module develops iterated multiplication on tensor powers of an algebra, iterated
comultiplication on tensor powers of a coalgebra, the master convolution product identity relating
`iteratedMul ∘ PiTensorProduct.map f ∘ iteratedComul` to list products in `WithConv`, graded
tensor projections `GradedAlgebra.piTensorProj`, connected `ℕ`-graded vanishing and degree-zero
counit reduction lemmas, base change of `Bialgebra.IsConnectedGraded`, and a concrete witness on
`Polynomial ℤ`.

## Main declarations

- `Algebra.iteratedMul`, `Algebra.iteratedMul_def`, `Algebra.iteratedMul_tprod`,
  `Algebra.iteratedMul_zero_algebraMap₀`, `Algebra.iteratedMul_one_oneEquiv_symm`,
  `Algebra.iteratedMul_add`, `Algebra.iteratedMul_comp_piTensorProduct_map_algHom`:
  iterated `k`-fold multiplication `TensorPower R k A →ₗ[R] A` and its algebraic properties.
- `Coalgebra.iteratedComul`, `Coalgebra.iteratedComul_zero`, `Coalgebra.iteratedComul_one`,
  `Coalgebra.iteratedComul_succ`, `Coalgebra.iteratedComul_add`,
  `Coalgebra.iteratedComul_comp_coalgHom`:
  iterated `k`-fold comultiplication `C →ₗ[R] TensorPower R k C` and coassociative splitting.
- `Coalgebra.iteratedMul_comp_piTensorProduct_map_iteratedComul`,
  `Coalgebra.iteratedMul_piTensorProduct_map_iteratedComul`:
  master convolution identity identifying `iteratedMul R A k ∘ₗ PiTensorProduct.map f ∘ₗ
  iteratedComul R C k` with the ordered convolution product in `WithConv (C →ₗ[R] A)`.
- `GradedAlgebra.proj_mem`, `GradedAlgebra.proj_of_mem`, `GradedAlgebra.proj_eq_zero_of_ne`,
  `GradedAlgebra.piTensorProj`, `GradedAlgebra.piTensorProj_def`,
  `GradedAlgebra.piTensorProj_tprod`:
  homogeneous projection API and tensor-power projections along degree lists.
- `Bialgebra.IsConnectedGraded.piTensorProj_iteratedComul_eq_zero_of_sum_ne`,
  `Bialgebra.IsConnectedGraded.algHom_comp_proj_zero`,
  `Bialgebra.IsConnectedGraded.toConv_algHom_comp_proj_zero`,
  `Bialgebra.IsConnectedGraded.convProd_list_filter_ne_zero`,
  `Bialgebra.IsConnectedGraded.baseChange`,
  `Bialgebra.polynomial_int_iterated_convolution_witness`:
  connected graded bialgebra vanishing, degree-zero counit reduction, zero-filtering of
  convolution products, scalar base change, and non-degenerate witness on `ℤ[X]`.
-/

@[expose] public section

open scoped TensorProduct
open WithConv

/-! ### 1. Iterated multiplication on tensor powers -/

namespace Algebra

section IteratedMul

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- Iterated `k`-fold multiplication `TensorPower R k A →ₗ[R] A` induced by
`MultilinearMap.mkPiAlgebraFin`. -/
noncomputable def iteratedMul (k : ℕ) : TensorPower R k A →ₗ[R] A :=
  PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin R k A)

/-- Definitional unfolding of `Algebra.iteratedMul`. -/
theorem iteratedMul_def (k : ℕ) :
    iteratedMul R A k = PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin R k A) := rfl

variable {R A}

/-- Evaluation of `Algebra.iteratedMul R A k` on a pure tensor `tprod R f` is the list product
`(List.ofFn f).prod`. -/
@[simp, grind =]
theorem iteratedMul_tprod (k : ℕ) (f : Fin k → A) :
    iteratedMul R A k (PiTensorProduct.tprod R f) = (List.ofFn f).prod := by
  simp [iteratedMul_def]

/-- Evaluation of `Algebra.iteratedMul R A 0` on `TensorPower.algebraMap₀ r` is `algebraMap R A r`.
-/
@[simp, grind =]
theorem iteratedMul_zero_algebraMap₀ (r : R) :
    iteratedMul R A 0 (TensorPower.algebraMap₀ r) = algebraMap R A r := by
  rw [TensorPower.algebraMap₀_eq_smul_one, TensorPower.gOne_def, map_smul, iteratedMul_tprod,
    List.ofFn_zero, List.prod_nil, Algebra.algebraMap_eq_smul_one]

/-- Evaluation of `Algebra.iteratedMul R A 1` on `(TauCeti.TensorPower.oneEquiv R A).symm a`
recovers `a`. -/
@[grind =]
theorem iteratedMul_one_oneEquiv_symm (a : A) :
    iteratedMul R A 1 ((TauCeti.TensorPower.oneEquiv R A).symm a) = a := by
  simp

/-- Composition of `Algebra.iteratedMul R A 1` with `(TauCeti.TensorPower.oneEquiv R A).symm` is
`LinearMap.id`. -/
theorem iteratedMul_one_comp_oneEquiv_symm :
    iteratedMul R A 1 ∘ₗ (TauCeti.TensorPower.oneEquiv R A).symm.toLinearMap = LinearMap.id := by
  ext; simp

/-- Reindexing a tensor power along `h : i = j` commutes with `Algebra.iteratedMul`. -/
@[simp]
theorem iteratedMul_cast {i j : ℕ} (h : i = j) (x : TensorPower R i A) :
    iteratedMul R A j (TensorPower.cast R A h x) = iteratedMul R A i x := by
  subst h; simp

/-- Composition of `Algebra.iteratedMul R A j` with `TensorPower.cast R A h` equals
`Algebra.iteratedMul R A i`. -/
theorem iteratedMul_comp_cast {i j : ℕ} (h : i = j) :
    iteratedMul R A j ∘ₗ (TensorPower.cast R A h).toLinearMap = iteratedMul R A i := by
  subst h; simp

/-- Multiplicativity of `Algebra.iteratedMul` under tensor-power concatenation: multiplying
`(m + n)` factors equals multiplying the `m`-fold and `n`-fold products. -/
theorem iteratedMul_add (m n : ℕ) :
    iteratedMul R A (m + n) ∘ₗ
        (TensorPower.mulEquiv (R := R) (M := A) (n := m) (m := n)).toLinearMap =
      LinearMap.mul' R A ∘ₗ
        _root_.TensorProduct.map (iteratedMul R A m) (iteratedMul R A n) := by
  refine _root_.TensorProduct.ext ?_
  ext a b
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.compr₂ₛₗ_apply,
    _root_.TensorProduct.mk_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod, iteratedMul_tprod, List.ofFn_fin_append,
    List.prod_append, _root_.TensorProduct.map_tmul, LinearMap.mul'_apply]

/-- Pointwise evaluation of `Algebra.iteratedMul` on `TensorPower.mulEquiv z`. -/
@[simp]
theorem iteratedMul_mulEquiv {m n : ℕ} (z : TensorPower R m A ⊗[R] TensorPower R n A) :
    iteratedMul R A (m + n) (TensorPower.mulEquiv z) =
      LinearMap.mul' R A (_root_.TensorProduct.map (iteratedMul R A m) (iteratedMul R A n) z) :=
  LinearMap.congr_fun (iteratedMul_add m n) z

/-- Naturality of `Algebra.iteratedMul` with respect to an `R`-algebra homomorphism `f : A →ₐ[R] B`.
-/
theorem iteratedMul_comp_piTensorProduct_map_algHom {B : Type*} [Semiring B] [Algebra R B]
    (f : A →ₐ[R] B) (k : ℕ) :
    iteratedMul R B k ∘ₗ PiTensorProduct.map (fun _ : Fin k ↦ f.toLinearMap) =
      f.toLinearMap ∘ₗ iteratedMul R A k := by
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
    PiTensorProduct.map_tprod, AlgHom.toLinearMap_apply, iteratedMul_tprod]
  change (List.ofFn (f ∘ x)).prod = f (List.ofFn x).prod
  rw [← List.map_ofFn, map_list_prod]

/-- Pointwise naturality of `Algebra.iteratedMul` under `f : A →ₐ[R] B`. -/
theorem iteratedMul_piTensorProduct_map_algHom {B : Type*} [Semiring B] [Algebra R B]
    (f : A →ₐ[R] B) (k : ℕ) (x : TensorPower R k A) :
    iteratedMul R B k (PiTensorProduct.map (fun _ : Fin k ↦ f.toLinearMap) x) =
      f (iteratedMul R A k x) :=
  LinearMap.congr_fun (iteratedMul_comp_piTensorProduct_map_algHom f k) x

end IteratedMul

end Algebra

/-! ### 2. Iterated comultiplication on tensor powers -/

namespace Coalgebra

section IteratedComul

variable (R C : Type*) [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- Iterated `k`-fold comultiplication `C →ₗ[R] TensorPower R k C`, defined by `counit` at `0`,
`oneEquiv.symm` at `1`, and `(1 ⊗ iteratedComul k) ∘ Δ` at `k + 1`. -/
noncomputable def iteratedComul : ∀ k : ℕ, C →ₗ[R] TensorPower R k C
  | 0 => (TensorPower.algebraMap₀ (R := R) (M := C)).toLinearMap ∘ₗ Coalgebra.counit
  | 1 => (TauCeti.TensorPower.oneEquiv R C).symm.toLinearMap
  | k + 1 =>
    (TensorPower.cast R C (Nat.add_comm 1 k)).toLinearMap ∘ₗ
      TensorPower.mulEquiv.toLinearMap ∘ₗ
      _root_.TensorProduct.map (TauCeti.TensorPower.oneEquiv R C).symm.toLinearMap
        (iteratedComul k) ∘ₗ
      Coalgebra.comul

variable {R C}

/-- At degree `0`, `Coalgebra.iteratedComul R C 0` is `algebraMap₀ ∘ₗ counit`. -/
@[simp, grind =]
theorem iteratedComul_zero :
    iteratedComul R C 0 =
      (TensorPower.algebraMap₀ (R := R) (M := C)).toLinearMap ∘ₗ Coalgebra.counit := by
  rw [iteratedComul]

/-- At degree `1`, `Coalgebra.iteratedComul R C 1` is `(TauCeti.TensorPower.oneEquiv R C).symm`. -/
@[simp, grind =]
theorem iteratedComul_one :
    iteratedComul R C 1 = (TauCeti.TensorPower.oneEquiv R C).symm.toLinearMap := by
  rw [iteratedComul]

/-- For every `k : ℕ`, `Coalgebra.iteratedComul R C (k + 1)` splits off the leftmost tensor factor
via `Coalgebra.comul` and `TauCeti.TensorPower.oneEquiv`. -/
theorem iteratedComul_succ (k : ℕ) :
    iteratedComul R C (k + 1) =
      (TensorPower.cast R C (Nat.add_comm 1 k)).toLinearMap ∘ₗ
        TensorPower.mulEquiv.toLinearMap ∘ₗ
        _root_.TensorProduct.map (TauCeti.TensorPower.oneEquiv R C).symm.toLinearMap
          (iteratedComul R C k) ∘ₗ
        Coalgebra.comul := by
  cases k with
  | zero =>
    ext c
    have hrid := TensorPower.rid_map_algebraMap₀_symm (R := R) (M := C) 1
      (_root_.TensorProduct.map (TauCeti.TensorPower.oneEquiv R C).symm.toLinearMap
        (iteratedComul R C 0) (Coalgebra.comul c))
    have h1 :
        _root_.TensorProduct.map LinearMap.id
            (TensorPower.algebraMap₀ (R := R) (M := C)).symm.toLinearMap ∘ₗ
          _root_.TensorProduct.map (TauCeti.TensorPower.oneEquiv R C).symm.toLinearMap
            (iteratedComul R C 0) =
          _root_.TensorProduct.map (TauCeti.TensorPower.oneEquiv R C).symm.toLinearMap
            (Coalgebra.counit (R := R) (A := C)) := by
      rw [← _root_.TensorProduct.map_comp, LinearMap.id_comp, iteratedComul_zero,
        ← LinearMap.comp_assoc, LinearEquiv.symm_comp, LinearMap.id_comp]
    have h2 :
        (_root_.TensorProduct.rid R (TensorPower R 1 C)).toLinearMap ∘ₗ
          _root_.TensorProduct.map (TauCeti.TensorPower.oneEquiv R C).symm.toLinearMap
            (Coalgebra.counit (R := R) (A := C)) =
          (TauCeti.TensorPower.oneEquiv R C).symm.toLinearMap ∘ₗ
            (_root_.TensorProduct.rid R C).toLinearMap ∘ₗ
            (Coalgebra.counit (R := R) (A := C)).lTensor C := by
      apply _root_.TensorProduct.ext'; intro x y; simp
    have h1_apply := LinearMap.congr_fun h1 (Coalgebra.comul c)
    have h2_apply := LinearMap.congr_fun h2 (Coalgebra.comul c)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1_apply h2_apply
    have hlhs :
        _root_.TensorProduct.rid R (TensorPower R 1 C)
          (_root_.TensorProduct.map LinearMap.id
            (TensorPower.algebraMap₀ (R := R) (M := C)).symm.toLinearMap
            (_root_.TensorProduct.map (TauCeti.TensorPower.oneEquiv R C).symm.toLinearMap
              (iteratedComul R C 0) (Coalgebra.comul c))) =
          (TauCeti.TensorPower.oneEquiv R C).symm c := by
      rw [h1_apply, h2_apply]
      simp
    change iteratedComul R C 1 c = _
    rw [iteratedComul_one, LinearEquiv.coe_coe, ← hlhs, hrid]
    simp
  | succ n => rfl

/-- Reindexing a tensor power along `h : i = j` commutes with `Coalgebra.iteratedComul`. -/
@[simp]
theorem iteratedComul_cast {i j : ℕ} (h : i = j) (c : C) :
    TensorPower.cast R C h (iteratedComul R C i c) = iteratedComul R C j c := by
  subst h; simp

/-- Composition of `TensorPower.cast R C h` with `Coalgebra.iteratedComul R C i` equals
`Coalgebra.iteratedComul R C j`. -/
theorem cast_comp_iteratedComul {i j : ℕ} (h : i = j) :
    (TensorPower.cast R C h).toLinearMap ∘ₗ iteratedComul R C i = iteratedComul R C j :=
  LinearMap.ext (iteratedComul_cast h)

omit [Coalgebra R C] in
private lemma mulEquiv_comp_map_cast {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) :
    TensorPower.mulEquiv.toLinearMap ∘ₗ
        _root_.TensorProduct.map (TensorPower.cast R C h₁).toLinearMap
          (TensorPower.cast R C h₂).toLinearMap =
      (TensorPower.cast R C (congrArg₂ (· + ·) h₁ h₂)).toLinearMap ∘ₗ
        TensorPower.mulEquiv.toLinearMap := by
  subst h₁; subst h₂; simp

omit [Coalgebra R C] in
private lemma cast_mulEquiv_map_mulEquiv_left (p q r : ℕ)
    (z : (TensorPower R p C ⊗[R] TensorPower R q C) ⊗[R] TensorPower R r C) :
    TensorPower.cast R C (Nat.add_assoc p q r)
        (TensorPower.mulEquiv
          (_root_.TensorProduct.map TensorPower.mulEquiv.toLinearMap LinearMap.id z)) =
      TensorPower.mulEquiv
        (_root_.TensorProduct.map LinearMap.id TensorPower.mulEquiv.toLinearMap
          (_root_.TensorProduct.assoc R (TensorPower R p C) (TensorPower R q C)
            (TensorPower R r C) z)) := by
  induction z using _root_.TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a c =>
    induction a using _root_.TensorProduct.inductionOn with
    | add x y hx hy => simp only [_root_.TensorProduct.add_tmul, map_add, hx, hy]
    | tmul a b =>
      simp only [_root_.TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearMap.id_apply,
        _root_.TensorProduct.assoc_tmul, ← TensorPower.gMul_def, TensorPower.mul_assoc]

/-- Coassociative splitting of `Coalgebra.iteratedComul` across `m + n`. -/
theorem iteratedComul_add (m n : ℕ) :
    (TensorPower.mulEquiv (R := R) (M := C) (n := m) (m := n)).toLinearMap ∘ₗ
        _root_.TensorProduct.map (iteratedComul R C m) (iteratedComul R C n) ∘ₗ Coalgebra.comul =
      iteratedComul R C (m + n) := by
  induction m generalizing n with
  | zero =>
    ext c
    have hlid := TensorPower.lid_map_algebraMap₀_symm (R := R) (M := C) n
      (_root_.TensorProduct.map (iteratedComul R C 0) (iteratedComul R C n) (Coalgebra.comul c))
    have h1 :
        _root_.TensorProduct.map (TensorPower.algebraMap₀ (R := R) (M := C)).symm.toLinearMap
            LinearMap.id ∘ₗ
          _root_.TensorProduct.map (iteratedComul R C 0) (iteratedComul R C n) =
          _root_.TensorProduct.map (Coalgebra.counit (R := R) (A := C)) (iteratedComul R C n) := by
      rw [← _root_.TensorProduct.map_comp, LinearMap.id_comp, iteratedComul_zero,
        ← LinearMap.comp_assoc, LinearEquiv.symm_comp, LinearMap.id_comp]
    have h2 :
        (_root_.TensorProduct.lid R (TensorPower R n C)).toLinearMap ∘ₗ
          _root_.TensorProduct.map (Coalgebra.counit (R := R) (A := C)) (iteratedComul R C n) =
          iteratedComul R C n ∘ₗ (_root_.TensorProduct.lid R C).toLinearMap ∘ₗ
            (Coalgebra.counit (R := R) (A := C)).rTensor C := by
      apply _root_.TensorProduct.ext'; intro x y; simp
    have h1_apply := LinearMap.congr_fun h1 (Coalgebra.comul c)
    have h2_apply := LinearMap.congr_fun h2 (Coalgebra.comul c)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1_apply h2_apply
    have hlhs :
        _root_.TensorProduct.lid R (TensorPower R n C)
          (_root_.TensorProduct.map (TensorPower.algebraMap₀ (R := R) (M := C)).symm.toLinearMap
            LinearMap.id
            (_root_.TensorProduct.map (iteratedComul R C 0) (iteratedComul R C n)
              (Coalgebra.comul c))) =
          iteratedComul R C n c := by
      rw [h1_apply, h2_apply]
      simp
    apply (TensorPower.cast R C (Nat.zero_add n)).injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← hlid, hlhs, iteratedComul_cast]
  | succ m ih =>
    ext c
    simp only [LinearMap.comp_apply]
    have hsucc :
        _root_.TensorProduct.map (iteratedComul R C (m + 1)) (iteratedComul R C n)
            (Coalgebra.comul c) =
          _root_.TensorProduct.map (TensorPower.cast R C (Nat.add_comm 1 m)).toLinearMap
            LinearMap.id
            (_root_.TensorProduct.map TensorPower.mulEquiv.toLinearMap LinearMap.id
              (_root_.TensorProduct.map
                (_root_.TensorProduct.map (TauCeti.TensorPower.oneEquiv R C).symm.toLinearMap
                  (iteratedComul R C m))
                (iteratedComul R C n)
                ((Coalgebra.comul (R := R) (A := C)).rTensor C (Coalgebra.comul c)))) := by
      symm
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
        LinearMap.rTensor, ← _root_.TensorProduct.map_comp, ← _root_.TensorProduct.map_comp,
        ← _root_.TensorProduct.map_comp, LinearMap.id_comp, LinearMap.id_comp,
        LinearMap.comp_id]
      simp only [LinearMap.comp_assoc, ← iteratedComul_succ m]
    rw [hsucc, ← LinearMap.comp_apply, ← LinearMap.comp_apply]
    have hcast :
        (TensorPower.mulEquiv (R := R) (M := C) (n := m + 1) (m := n)).toLinearMap ∘ₗ
          _root_.TensorProduct.map (TensorPower.cast R C (Nat.add_comm 1 m)).toLinearMap
            (LinearMap.id : TensorPower R n C →ₗ[R] TensorPower R n C) =
          (TensorPower.cast R C (congrArg₂ (· + ·) (Nat.add_comm 1 m) rfl)).toLinearMap ∘ₗ
            TensorPower.mulEquiv.toLinearMap := by
      simpa using mulEquiv_comp_map_cast (R := R) (C := C) (Nat.add_comm 1 m) rfl
    rw [hcast, LinearMap.comp_apply, LinearMap.comp_apply]
    have hassoc := cast_mulEquiv_map_mulEquiv_left (R := R) (C := C) 1 m n
      (_root_.TensorProduct.map
        (_root_.TensorProduct.map (TauCeti.TensorPower.oneEquiv R C).symm.toLinearMap
          (iteratedComul R C m))
        (iteratedComul R C n)
        ((Coalgebra.comul (R := R) (A := C)).rTensor C (Coalgebra.comul c)))
    have hnat :
        (_root_.TensorProduct.assoc R (TensorPower R 1 C) (TensorPower R m C) (TensorPower R n C))
          (_root_.TensorProduct.map
            (_root_.TensorProduct.map (TauCeti.TensorPower.oneEquiv R C).symm.toLinearMap
              (iteratedComul R C m))
            (iteratedComul R C n)
            ((Coalgebra.comul (R := R) (A := C)).rTensor C (Coalgebra.comul c))) =
          _root_.TensorProduct.map (TauCeti.TensorPower.oneEquiv R C).symm.toLinearMap
            (_root_.TensorProduct.map (iteratedComul R C m) (iteratedComul R C n))
            (_root_.TensorProduct.assoc R C C C ((Coalgebra.comul (R := R) (A := C)).rTensor C
              (Coalgebra.comul c))) := by
      rw [← LinearEquiv.coe_coe, ← LinearMap.comp_apply,
        ← _root_.TensorProduct.map_map_comp_assoc_eq, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have heq := congrArg (TensorPower.cast R C (Nat.add_assoc 1 m n)).symm hassoc
    rw [LinearEquiv.symm_apply_apply] at heq
    change (TensorPower.cast R C _) (TensorPower.mulEquiv _) = _
    rw [heq, hnat, Coalgebra.coassoc_apply]
    have hcollapse :
        _root_.TensorProduct.map LinearMap.id
            (TensorPower.mulEquiv (R := R) (M := C) (n := m) (m := n)).toLinearMap
            (_root_.TensorProduct.map (TauCeti.TensorPower.oneEquiv R C).symm.toLinearMap
              (_root_.TensorProduct.map (iteratedComul R C m) (iteratedComul R C n))
              ((Coalgebra.comul (R := R) (A := C)).lTensor C (Coalgebra.comul c))) =
          _root_.TensorProduct.map (TauCeti.TensorPower.oneEquiv R C).symm.toLinearMap
            (iteratedComul R C (m + n)) (Coalgebra.comul c) := by
      have hright :
          TensorPower.mulEquiv.toLinearMap ∘ₗ
              _root_.TensorProduct.map (iteratedComul R C m) (iteratedComul R C n) ∘ₗ
              Coalgebra.comul =
            iteratedComul R C (m + n) := ih n
      have hl :
          (_root_.TensorProduct.map LinearMap.id
              (TensorPower.mulEquiv (R := R) (M := C) (n := m) (m := n)).toLinearMap ∘ₗ
            _root_.TensorProduct.map (TauCeti.TensorPower.oneEquiv R C).symm.toLinearMap
              (_root_.TensorProduct.map (iteratedComul R C m) (iteratedComul R C n))) ∘ₗ
            (Coalgebra.comul (R := R) (A := C)).lTensor C =
            _root_.TensorProduct.map (TauCeti.TensorPower.oneEquiv R C).symm.toLinearMap
              (iteratedComul R C (m + n)) := by
        rw [← _root_.TensorProduct.map_comp, LinearMap.id_comp, LinearMap.lTensor,
          ← _root_.TensorProduct.map_comp, LinearMap.comp_id, LinearMap.comp_assoc, hright]
      exact LinearMap.congr_fun hl (Coalgebra.comul c)
    rw [← LinearMap.comp_apply, LinearMap.comp_apply, hcollapse]
    have hsucc_mn := LinearMap.congr_fun (iteratedComul_succ (R := R) (C := C) (m + n)) c
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hsucc_mn
    rw [← (TensorPower.cast R C (Nat.add_comm 1 (m + n))).symm_apply_eq] at hsucc_mn
    rw [← hsucc_mn]
    simp only [TensorPower.cast_symm, TensorPower.cast_cast]
    exact iteratedComul_cast (Nat.succ_add m n).symm c

private lemma piTensorProduct_map_comp_cast {M N : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {i j : ℕ} (h : i = j) (f : Fin j → M →ₗ[R] N) :
    PiTensorProduct.map f ∘ₗ (TensorPower.cast R M h).toLinearMap =
      (TensorPower.cast R N h).toLinearMap ∘ₗ PiTensorProduct.map (fun k ↦ f (Fin.cast h k)) := by
  subst h; simp

/-- Naturality of `Coalgebra.iteratedComul` with respect to an `R`-coalgebra homomorphism
`f : C →ₗc[R] D`. -/
theorem iteratedComul_comp_coalgHom {D : Type*} [AddCommMonoid D] [Module R D] [Coalgebra R D]
    (f : C →ₗc[R] D) (k : ℕ) :
    PiTensorProduct.map (fun _ : Fin k ↦ f.toLinearMap) ∘ₗ iteratedComul R C k =
      iteratedComul R D k ∘ₗ f.toLinearMap := by
  induction k with
  | zero =>
    ext c
    have hcounit : Coalgebra.counit (R := R) (f.toLinearMap c) = Coalgebra.counit (R := R) c :=
      CoalgHomClass.counit_comp_apply f c
    rw [LinearMap.comp_apply, LinearMap.comp_apply, iteratedComul_zero, iteratedComul_zero,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      TensorPower.algebraMap₀_eq_smul_one, TensorPower.algebraMap₀_eq_smul_one,
      TensorPower.gOne_def, TensorPower.gOne_def, map_smul, PiTensorProduct.map_tprod, hcounit,
      Subsingleton.elim (fun i : Fin 0 ↦ f.toLinearMap (Fin.elim0 i)) Fin.elim0]
  | succ k ih =>
    rw [iteratedComul_succ k, iteratedComul_succ k, ← LinearMap.comp_assoc,
      piTensorProduct_map_comp_cast (Nat.add_comm 1 k), LinearMap.comp_assoc]
    simp only [LinearMap.comp_assoc]
    congr 1
    conv_lhs => rw [← LinearMap.comp_assoc, ← TauCeti.TensorPower.mulEquiv_comp_map_const 1 k]
    rw [LinearMap.comp_assoc]
    congr 1
    have hcomul :
        _root_.TensorProduct.map f.toLinearMap f.toLinearMap ∘ₗ Coalgebra.comul =
          Coalgebra.comul ∘ₗ f.toLinearMap := CoalgHomClass.map_comp_comul f
    rw [← LinearMap.comp_assoc, ← _root_.TensorProduct.map_comp,
      ← TauCeti.TensorPower.oneEquiv_symm_comp f.toLinearMap, ih, _root_.TensorProduct.map_comp,
      LinearMap.comp_assoc, hcomul, ← LinearMap.comp_assoc]

/-- Pointwise naturality of `Coalgebra.iteratedComul` under `f : C →ₗc[R] D`. -/
theorem iteratedComul_coalgHom {D : Type*} [AddCommMonoid D] [Module R D] [Coalgebra R D]
    (f : C →ₗc[R] D) (k : ℕ) (c : C) :
    PiTensorProduct.map (fun _ : Fin k ↦ f.toLinearMap) (iteratedComul R C k c) =
      iteratedComul R D k (f c) :=
  LinearMap.congr_fun (iteratedComul_comp_coalgHom f k) c

end IteratedComul

/-! ### 3. Master convolution identity -/

section MasterConvolution

variable {R C A : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [Semiring A] [Algebra R A]

private lemma fin_cast_add_comm_eq_append {α : Type*} {k : ℕ} (f : Fin (k + 1) → α) :
    (fun i : Fin (1 + k) ↦ f (Fin.cast (Nat.add_comm 1 k) i)) =
      Fin.append (fun _ : Fin 1 ↦ f 0) (fun i : Fin k ↦ f i.succ) := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · rw [Fin.eq_zero j]; rfl
  · simp

/-- **Master convolution identity**: composing `iteratedComul R C k`, the `k`-fold tensor product
map `PiTensorProduct.map f`, and `Algebra.iteratedMul R A k` equals the ordered convolution product
`(List.ofFn fun i ↦ WithConv.toConv (f i)).prod.ofConv` in `WithConv (C →ₗ[R] A)`. -/
theorem iteratedMul_comp_piTensorProduct_map_iteratedComul (k : ℕ) (f : Fin k → C →ₗ[R] A) :
    Algebra.iteratedMul R A k ∘ₗ PiTensorProduct.map f ∘ₗ iteratedComul R C k =
      (List.ofFn fun i ↦ WithConv.toConv (f i)).prod.ofConv := by
  induction k with
  | zero =>
    ext c
    rw [LinearMap.comp_apply, LinearMap.comp_apply, iteratedComul_zero, LinearMap.comp_apply,
      LinearEquiv.coe_coe, TensorPower.algebraMap₀_eq_smul_one (R := R) (M := C),
      TensorPower.gOne_def, map_smul, PiTensorProduct.map_tprod, map_smul,
      Algebra.iteratedMul_tprod, List.ofFn_zero, List.prod_nil]
    symm
    rw [List.ofFn_zero, List.prod_nil, LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one]
  | succ k ih =>
    rw [iteratedComul_succ k, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
    have hcast :
        ((Algebra.iteratedMul R A (k + 1) ∘ₗ PiTensorProduct.map f) ∘ₗ
            (TensorPower.cast R C (Nat.add_comm 1 k)).toLinearMap) =
          Algebra.iteratedMul R A (1 + k) ∘ₗ
            PiTensorProduct.map (fun i ↦ f (Fin.cast (Nat.add_comm 1 k) i)) := by
      rw [LinearMap.comp_assoc, piTensorProduct_map_comp_cast (Nat.add_comm 1 k),
        ← LinearMap.comp_assoc, Algebra.iteratedMul_comp_cast (Nat.add_comm 1 k)]
    have hstep :
        (Algebra.iteratedMul R A (1 + k) ∘ₗ
            PiTensorProduct.map (Fin.append (fun _ : Fin 1 ↦ f 0) (fun i : Fin k ↦ f i.succ))) ∘ₗ
            TensorPower.mulEquiv.toLinearMap =
          LinearMap.mul' R A ∘ₗ
            _root_.TensorProduct.map
              (Algebra.iteratedMul R A 1 ∘ₗ PiTensorProduct.map (fun _ : Fin 1 ↦ f 0))
              (Algebra.iteratedMul R A k ∘ₗ PiTensorProduct.map (fun i : Fin k ↦ f i.succ)) := by
      rw [LinearMap.comp_assoc, ← TauCeti.TensorPower.mulEquiv_comp_map, ← LinearMap.comp_assoc,
        Algebra.iteratedMul_add 1 k, LinearMap.comp_assoc, ← _root_.TensorProduct.map_comp]
    have hleft :
        Algebra.iteratedMul R A 1 ∘ₗ PiTensorProduct.map (fun _ : Fin 1 ↦ f 0) ∘ₗ
            (TauCeti.TensorPower.oneEquiv R C).symm.toLinearMap = f 0 := by
      rw [← TauCeti.TensorPower.oneEquiv_symm_comp (f 0),
        ← LinearMap.comp_assoc, Algebra.iteratedMul_one_comp_oneEquiv_symm, LinearMap.id_comp]
    have hmap :
        _root_.TensorProduct.map
            (Algebra.iteratedMul R A 1 ∘ₗ PiTensorProduct.map (fun _ : Fin 1 ↦ f 0))
            (Algebra.iteratedMul R A k ∘ₗ PiTensorProduct.map (fun i : Fin k ↦ f i.succ)) ∘ₗ
          _root_.TensorProduct.map (TauCeti.TensorPower.oneEquiv R C).symm.toLinearMap
            (iteratedComul R C k) =
          _root_.TensorProduct.map (f 0)
            ((List.ofFn fun i : Fin k ↦ WithConv.toConv (f i.succ)).prod.ofConv) := by
      rw [← _root_.TensorProduct.map_comp, LinearMap.comp_assoc, hleft, LinearMap.comp_assoc, ih]
    rw [hcast, fin_cast_add_comm_eq_append]
    simp only [← LinearMap.comp_assoc]
    rw [hstep, LinearMap.comp_assoc (h := LinearMap.mul' R A),
      LinearMap.comp_assoc (h := LinearMap.mul' R A),
      hmap, List.ofFn_succ, List.prod_cons, ← LinearMap.comp_assoc]
    rfl

/-- Pointwise evaluation of the master convolution identity `iteratedMul ∘ map f ∘ iteratedComul`.
-/
theorem iteratedMul_piTensorProduct_map_iteratedComul (k : ℕ) (f : Fin k → C →ₗ[R] A) (c : C) :
    Algebra.iteratedMul R A k (PiTensorProduct.map f (iteratedComul R C k c)) =
      (List.ofFn fun i ↦ WithConv.toConv (f i)).prod c :=
  LinearMap.congr_fun (iteratedMul_comp_piTensorProduct_map_iteratedComul k f) c

end MasterConvolution

end Coalgebra

/-! ### 4. Graded projections and connected graded bialgebra helpers -/

namespace GradedAlgebra

section Projections

variable {ι R A : Type*} [DecidableEq ι] [AddMonoid ι] [CommSemiring R] [Semiring A]
  [Algebra R A]

/-- The homogeneous degree-`i` projection `GradedAlgebra.proj 𝒜 i x` lies in `𝒜 i`. -/
theorem proj_mem (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] (i : ι) (x : A) :
    proj 𝒜 i x ∈ 𝒜 i := by
  rw [proj_apply]
  exact SetLike.coe_mem _

/-- If `x ∈ 𝒜 i`, then `GradedAlgebra.proj 𝒜 i x = x`. -/
theorem proj_of_mem {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜] {i : ι} {x : A}
    (hx : x ∈ 𝒜 i) : proj 𝒜 i x = x := by
  rw [proj_apply, DirectSum.decompose_of_mem_same 𝒜 hx]

/-- If `x ∈ 𝒜 i` and `i ≠ j`, then `GradedAlgebra.proj 𝒜 j x = 0`. -/
theorem proj_eq_zero_of_ne {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜] {i j : ι} {x : A}
    (hx : x ∈ 𝒜 i) (hij : i ≠ j) : proj 𝒜 j x = 0 := by
  rw [proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hx hij]

/-- Tensor-power projection along a list of degrees `α : List ι`, applying `GradedAlgebra.proj ℬ`
to each tensor slot. -/
noncomputable def piTensorProj (ℬ : ι → Submodule R A) [GradedAlgebra ℬ] (α : List ι) :
    TensorPower R α.length A →ₗ[R] TensorPower R α.length A :=
  PiTensorProduct.map (fun i ↦ proj ℬ (α.get i))

/-- Definitional unfolding of `GradedAlgebra.piTensorProj`. -/
theorem piTensorProj_def (ℬ : ι → Submodule R A) [GradedAlgebra ℬ] (α : List ι) :
    piTensorProj ℬ α = PiTensorProduct.map (fun i ↦ proj ℬ (α.get i)) := rfl

/-- Evaluation of `GradedAlgebra.piTensorProj` on a pure tensor `tprod R f`. -/
@[simp, grind =]
theorem piTensorProj_tprod (ℬ : ι → Submodule R A) [GradedAlgebra ℬ] (α : List ι)
    (f : Fin α.length → A) :
    piTensorProj ℬ α (PiTensorProduct.tprod R f) =
      PiTensorProduct.tprod R (fun i ↦ proj ℬ (α.get i) (f i)) := by
  simp [piTensorProj_def]

end Projections

end GradedAlgebra

namespace Bialgebra.IsConnectedGraded

private lemma sum_finset_le {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {ι : Type*} (s : Finset ι) (F : ι → Submodule R M) (Q : Submodule R M)
    (hF : ∀ i ∈ s, F i ≤ Q) : ∑ i ∈ s, F i ≤ Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Submodule.add_eq_sup]
    exact sup_le (hF a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))

section ConnectedGraded

variable {R H : Type*} [CommRing R] [Ring H] [Bialgebra R H]

/-- In a connected `ℕ`-graded `R`-bialgebra `(H, ℬ)`, projecting the `α.length`-fold iterated
coproduct of a degree-`n` homogeneous element onto a degree list `α` whose sum differs from `n`
yields `0`. -/
theorem piTensorProj_iteratedComul_eq_zero_of_sum_ne {ℬ : ℕ → Submodule R H} [GradedAlgebra ℬ]
    [IsConnectedGraded R ℬ] :
    ∀ {α : List ℕ} {n : ℕ} {h : H}, h ∈ ℬ n → α.sum ≠ n →
      GradedAlgebra.piTensorProj ℬ α (Coalgebra.iteratedComul R H α.length h) = 0
  | [], n, h, hh, hα => by
    have hn : 1 ≤ n := by simp at hα; omega
    simp [GradedAlgebra.piTensorProj_def,
      IsConnectedGraded.counit_eq_zero_of_mem_pos (ℬ := ℬ) hn hh]
  | d :: α', n, h, hh, hα => by
    rw [GradedAlgebra.piTensorProj_def]
    change PiTensorProduct.map
      (fun i : Fin (d :: α').length ↦ GradedAlgebra.proj ℬ ((d :: α').get i))
      (Coalgebra.iteratedComul R H (α'.length + 1) h) = 0
    rw [Coalgebra.iteratedComul_succ α'.length]
    have hcast :
        PiTensorProduct.map (fun i : Fin (α'.length + 1) ↦ GradedAlgebra.proj ℬ ((d :: α').get i))
            ((TensorPower.cast R H (Nat.add_comm 1 α'.length)).toLinearMap
              (TensorPower.mulEquiv
                (_root_.TensorProduct.map (TauCeti.TensorPower.oneEquiv R H).symm.toLinearMap
                  (Coalgebra.iteratedComul R H α'.length) (Coalgebra.comul h)))) =
          TensorPower.cast R H (Nat.add_comm 1 α'.length)
            (TensorPower.mulEquiv
              (_root_.TensorProduct.map (TauCeti.TensorPower.oneEquiv R H).symm.toLinearMap
                LinearMap.id
                (_root_.TensorProduct.map (GradedAlgebra.proj ℬ d)
                  (GradedAlgebra.piTensorProj ℬ α' ∘ₗ Coalgebra.iteratedComul R H α'.length)
                  (Coalgebra.comul h)))) := by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply]
      have hc1 :
          PiTensorProduct.map
                (fun i : Fin (α'.length + 1) ↦ GradedAlgebra.proj ℬ ((d :: α').get i)) ∘ₗ
              (TensorPower.cast R H (Nat.add_comm 1 α'.length)).toLinearMap =
            (TensorPower.cast R H (Nat.add_comm 1 α'.length)).toLinearMap ∘ₗ
              PiTensorProduct.map
                (Fin.append (fun _ : Fin 1 ↦ GradedAlgebra.proj ℬ d)
                  (fun i : Fin α'.length ↦ GradedAlgebra.proj ℬ (α'.get i))) := by
        have hpc :
            PiTensorProduct.map
                  (fun i : Fin (α'.length + 1) ↦ GradedAlgebra.proj ℬ ((d :: α').get i)) ∘ₗ
                (TensorPower.cast R H (Nat.add_comm 1 α'.length)).toLinearMap =
              (TensorPower.cast R H (Nat.add_comm 1 α'.length)).toLinearMap ∘ₗ
                PiTensorProduct.map (fun k ↦ GradedAlgebra.proj ℬ
                  ((d :: α').get (Fin.cast (Nat.add_comm 1 α'.length) k))) := by
          ext x
          simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
            Function.comp_apply, TensorPower.cast_tprod, PiTensorProduct.map_tprod]
          congr 1
        rw [hpc]
        congr 1
        refine congrArg PiTensorProduct.map (funext fun i ↦ ?_)
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · rw [Fin.eq_zero j]; rfl
        · simp [List.get_eq_getElem]
      rw [hc1, LinearMap.comp_apply]
      refine congrArg (TensorPower.cast R H (Nat.add_comm 1 α'.length)) ?_
      rw [← LinearEquiv.coe_coe, ← LinearMap.comp_apply,
        ← TauCeti.TensorPower.mulEquiv_comp_map, LinearMap.comp_apply, LinearEquiv.coe_coe]
      refine congrArg TensorPower.mulEquiv ?_
      have hm :
          _root_.TensorProduct.map (PiTensorProduct.map (fun _ : Fin 1 ↦ GradedAlgebra.proj ℬ d))
              (PiTensorProduct.map (fun i : Fin α'.length ↦ GradedAlgebra.proj ℬ (α'.get i))) ∘ₗ
            _root_.TensorProduct.map (TauCeti.TensorPower.oneEquiv R H).symm.toLinearMap
              (Coalgebra.iteratedComul R H α'.length) =
            _root_.TensorProduct.map (TauCeti.TensorPower.oneEquiv R H).symm.toLinearMap
                LinearMap.id ∘ₗ
              _root_.TensorProduct.map (GradedAlgebra.proj ℬ d)
                (GradedAlgebra.piTensorProj ℬ α' ∘ₗ Coalgebra.iteratedComul R H α'.length) := by
        rw [← _root_.TensorProduct.map_comp, ← _root_.TensorProduct.map_comp, LinearMap.id_comp,
          ← TauCeti.TensorPower.oneEquiv_symm_comp (GradedAlgebra.proj ℬ d),
          GradedAlgebra.piTensorProj_def]
      exact LinearMap.congr_fun hm (Coalgebra.comul h)
    change PiTensorProduct.map (fun i : Fin (α'.length + 1) ↦
        GradedAlgebra.proj ℬ ((d :: α').get i))
      ((TensorPower.cast R H (Nat.add_comm 1 α'.length)).toLinearMap
        (TensorPower.mulEquiv
          (_root_.TensorProduct.map (TauCeti.TensorPower.oneEquiv R H).symm.toLinearMap
            (Coalgebra.iteratedComul R H α'.length) (Coalgebra.comul h)))) = 0
    rw [hcast]
    let Φ : H ⊗[R] H →ₗ[R] H ⊗[R] TensorPower R α'.length H :=
      _root_.TensorProduct.map (GradedAlgebra.proj ℬ d)
        (GradedAlgebra.piTensorProj ℬ α' ∘ₗ Coalgebra.iteratedComul R H α'.length)
    suffices hΦ : Coalgebra.comul (R := R) h ∈ LinearMap.ker Φ by
      rw [LinearMap.mem_ker] at hΦ
      change TensorPower.cast R H _ (TensorPower.mulEquiv
        (_root_.TensorProduct.map _ LinearMap.id (Φ (Coalgebra.comul h)))) = 0
      rw [hΦ, map_zero, map_zero, map_zero]
    refine sum_finset_le (Finset.antidiagonal n) _ (LinearMap.ker Φ) (fun ij hij ↦ ?_)
      (IsConnectedGraded.comul_mem_antidiagonal (ℬ := ℬ) hh)
    rw [Finset.mem_antidiagonal] at hij
    rintro _ ⟨t, rfl⟩
    rw [LinearMap.mem_ker]
    induction t using _root_.TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
    | tmul u v =>
      simp only [Φ, _root_.TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.comp_apply]
      by_cases hid : ij.1 = d
      · have hne : α'.sum ≠ ij.2 := by simp at hα; omega
        rw [piTensorProj_iteratedComul_eq_zero_of_sum_ne v.2 hne, _root_.TensorProduct.tmul_zero]
      · rw [GradedAlgebra.proj_eq_zero_of_ne u.2 hid, _root_.TensorProduct.zero_tmul]

/-- In a connected `ℕ`-graded `R`-bialgebra `(H, ℬ)`, composing an algebra homomorphism
`ζ : H →ₐ[R] A` with the degree-`0` projection equals `Algebra.linearMap R A ∘ₗ Coalgebra.counit`.
-/
theorem algHom_comp_proj_zero (ℬ : ℕ → Submodule R H) [GradedAlgebra ℬ] [IsConnectedGraded R ℬ]
    {A : Type*} [Semiring A] [Algebra R A] (ζ : H →ₐ[R] A) :
    ζ.toLinearMap ∘ₗ GradedAlgebra.proj ℬ 0 = Algebra.linearMap R A ∘ₗ Coalgebra.counit := by
  refine DirectSum.decompose_lhom_ext ℬ fun n ↦ ?_
  ext ⟨x, hx⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, AlgHom.toLinearMap_apply,
    Algebra.linearMap_apply]
  cases n with
  | zero =>
    obtain ⟨r, rfl⟩ := IsConnectedGraded.grade_zero_le_range (ℬ := ℬ) hx
    rw [GradedAlgebra.proj_of_mem hx, Algebra.linearMap_apply, ζ.commutes,
      Bialgebra.counit_algebraMap]
  | succ k =>
    rw [GradedAlgebra.proj_eq_zero_of_ne hx (Nat.succ_ne_zero k), map_zero,
      IsConnectedGraded.counit_eq_zero_of_mem_pos (ℬ := ℬ) (Nat.succ_pos k) hx, map_zero]

/-- In `WithConv (H →ₗ[R] A)`, `WithConv.toConv (ζ.toLinearMap ∘ₗ GradedAlgebra.proj ℬ 0) = 1`. -/
@[simp]
theorem toConv_algHom_comp_proj_zero (ℬ : ℕ → Submodule R H) [GradedAlgebra ℬ]
    [IsConnectedGraded R ℬ] {A : Type*} [Semiring A] [Algebra R A] (ζ : H →ₐ[R] A) :
    WithConv.toConv (ζ.toLinearMap ∘ₗ GradedAlgebra.proj ℬ 0) = 1 :=
  congrArg WithConv.toConv (algHom_comp_proj_zero ℬ ζ)

private lemma list_ofFn_get_map {α β : Type*} (w : List α) (g : α → β) :
    (List.ofFn fun i : Fin w.length ↦ g (w.get i)) = w.map g := by
  induction w with
  | nil => simp
  | cons a t ih =>
    rw [List.ofFn_succ, List.map_cons, ← ih]
    rfl

private lemma list_map_filter_prod_eq {M α : Type*} [Monoid M] (p : α → Bool) (φ : α → M)
    (h1 : ∀ a, p a = false → φ a = 1) (w : List α) :
    ((w.filter p).map φ).prod = (w.map φ).prod := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    by_cases hp : p a = true
    · simp [hp, ih]
    · have hpf : p a = false := Bool.eq_false_iff.mpr hp
      simp [hp, h1 a hpf, ih]

/-- Zero-degree factors drop out of ordered convolution products along a degree list `w` in a
connected `ℕ`-graded `R`-bialgebra. -/
theorem convProd_list_filter_ne_zero (ℬ : ℕ → Submodule R H) [GradedAlgebra ℬ]
    [IsConnectedGraded R ℬ] {A : Type*} [Semiring A] [Algebra R A] (ζ : H →ₐ[R] A)
    (w : List ℕ) :
    (List.ofFn fun i ↦
        WithConv.toConv (ζ.toLinearMap ∘ₗ GradedAlgebra.proj ℬ (w.get i))).prod =
      (List.ofFn fun i ↦
        WithConv.toConv
          (ζ.toLinearMap ∘ₗ GradedAlgebra.proj ℬ ((w.filter (· ≠ 0)).get i))).prod := by
  let φ : ℕ → WithConv (H →ₗ[R] A) :=
    fun n ↦ WithConv.toConv (ζ.toLinearMap ∘ₗ GradedAlgebra.proj ℬ n)
  rw [list_ofFn_get_map w φ, list_ofFn_get_map (w.filter (· ≠ 0)) φ]
  refine (list_map_filter_prod_eq _ φ (fun n hn ↦ ?_) w).symm
  have hn0 : n = 0 := by simpa using hn
  subst hn0
  exact toConv_algHom_comp_proj_zero ℬ ζ

/-- Base change of a connected `ℕ`-graded `R`-bialgebra along a commutative `R`-algebra `A` is
connected `ℕ`-graded over `A`. -/
instance baseChange (ℬ : ℕ → Submodule R H) [GradedAlgebra ℬ] [IsConnectedGraded R ℬ]
    {A : Type*} [CommRing A] [Algebra R A] :
    IsConnectedGraded A (fun n ↦ (ℬ n).baseChange A) where
  grade_zero_le_range := by
    rw [Submodule.baseChange_le_iff_le_comap]
    intro x hx
    obtain ⟨r, hr⟩ := IsConnectedGraded.grade_zero_le_range (ℬ := ℬ) hx
    change (1 : A) ⊗ₜ[R] x ∈ (LinearMap.range (Algebra.linearMap A (A ⊗[R] H))).restrictScalars R
    refine ⟨algebraMap R A r, ?_⟩
    rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one (R := A) (A := A ⊗[R] H),
      Algebra.TensorProduct.one_def, _root_.TensorProduct.smul_tmul',
      Algebra.algebraMap_eq_smul_one (R := R) (A := A), smul_eq_mul, mul_one,
      _root_.TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one (R := R) (A := H),
      ← Algebra.linearMap_apply, hr]
  counit_eq_zero_of_mem_pos := by
    intro n hn z hz
    let K := LinearMap.ker (Coalgebra.counit (R := A) (A := A ⊗[R] H))
    have hle : (ℬ n).baseChange A ≤ K := by
      rw [Submodule.baseChange_le_iff_le_comap]
      intro x hx
      rw [Submodule.mem_comap]
      change Coalgebra.counit (R := A) (A := A ⊗[R] H) ((1 : A) ⊗ₜ[R] x) = 0
      rw [_root_.TensorProduct.counit_tmul,
        IsConnectedGraded.counit_eq_zero_of_mem_pos (ℬ := ℬ) hn hx, zero_smul]
    exact hle hz
  comul_mem_antidiagonal := by
    intro n z hz
    let T : Submodule A ((A ⊗[R] H) ⊗[A] (A ⊗[R] H)) :=
      ∑ ij ∈ Finset.antidiagonal n, LinearMap.range
        (_root_.TensorProduct.map ((ℬ ij.1).baseChange A).subtype
          ((ℬ ij.2).baseChange A).subtype)
    have hle : (ℬ n).baseChange A ≤
        Submodule.comap (Coalgebra.comul (R := A) (A := A ⊗[R] H)) T := by
      rw [Submodule.baseChange_le_iff_le_comap]
      intro x hx
      rw [Submodule.mem_comap]
      change Coalgebra.comul (R := A) (A := A ⊗[R] H) ((1 : A) ⊗ₜ[R] x) ∈ T
      rw [TauCeti.Coalgebra.baseChange_comul_tmul A 1 x]
      let f : H ⊗[R] H →ₗ[R] (A ⊗[R] H) ⊗[A] (A ⊗[R] H) :=
        ((_root_.TensorProduct.AlgebraTensorModule.distribBaseChange
          R A H H).toLinearMap.restrictScalars R) ∘ₗ _root_.TensorProduct.mk R A (H ⊗[R] H) 1
      change f (Coalgebra.comul (R := R) x) ∈ T
      have hcomul : Coalgebra.comul (R := R) x ∈
          ∑ ij ∈ Finset.antidiagonal n,
            LinearMap.range (_root_.TensorProduct.map (ℬ ij.1).subtype (ℬ ij.2).subtype) :=
        IsConnectedGraded.comul_mem_antidiagonal (ℬ := ℬ) hx
      have hsum :
          ∑ ij ∈ Finset.antidiagonal n,
              LinearMap.range (_root_.TensorProduct.map (ℬ ij.1).subtype (ℬ ij.2).subtype) ≤
            (T.restrictScalars R).comap f := by
        refine sum_finset_le (Finset.antidiagonal n) _ _ fun ij hij ↦ ?_
        rintro _ ⟨t, rfl⟩
        change f (_root_.TensorProduct.map (ℬ ij.1).subtype (ℬ ij.2).subtype t) ∈ T
        induction t using _root_.TensorProduct.inductionOn with
        | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem T ha hb
        | tmul u v =>
          have hmem :
              ((1 : A) ⊗ₜ[R] u.1) ⊗ₜ[A] ((1 : A) ⊗ₜ[R] v.1) ∈
                LinearMap.range (_root_.TensorProduct.map ((ℬ ij.1).baseChange A).subtype
                  ((ℬ ij.2).baseChange A).subtype) :=
            ⟨⟨(1 : A) ⊗ₜ[R] u.1, Submodule.tmul_mem_baseChange_of_mem 1 u.2⟩ ⊗ₜ[A]
              ⟨(1 : A) ⊗ₜ[R] v.1, Submodule.tmul_mem_baseChange_of_mem 1 v.2⟩, rfl⟩
          have hle_ij := IsConcreteLE.le_iff.mp
            (Finset.single_le_sum (f := fun kl : ℕ × ℕ ↦ LinearMap.range
              (_root_.TensorProduct.map ((ℬ kl.1).baseChange A).subtype
                ((ℬ kl.2).baseChange A).subtype)) (fun _ _ ↦ zero_le) hij) hmem
          simpa [f] using hle_ij
      exact hsum hcomul
    exact hle hz

end ConnectedGraded

end Bialgebra.IsConnectedGraded

/-! ### 5. Concrete non-degenerate witness on `ℤ[X]` -/

namespace Bialgebra

/-- Concrete non-degenerate witness on `Polynomial ℤ` verifying `iteratedComul`, `iteratedMul`,
the master convolution identity, `piTensorProj_iteratedComul_eq_zero_of_sum_ne`,
`convProd_list_filter_ne_zero`, and `IsConnectedGraded.baseChange`. -/
theorem polynomial_int_iterated_convolution_witness :
    Nontrivial (Polynomial ℤ) ∧
      Coalgebra.iteratedComul ℤ (Polynomial ℤ) 2 Polynomial.X =
        PiTensorProduct.tprod ℤ ![Polynomial.X, 1] +
          PiTensorProduct.tprod ℤ ![1, Polynomial.X] ∧
      Algebra.iteratedMul ℤ (Polynomial ℤ) 2
          (Coalgebra.iteratedComul ℤ (Polynomial ℤ) 2 Polynomial.X) =
        2 * Polynomial.X ∧
      (2 * Polynomial.X : Polynomial ℤ) ≠ 0 ∧
      GradedAlgebra.piTensorProj (Polynomial.monomialSubmodule ℤ) [1, 1]
          (Coalgebra.iteratedComul ℤ (Polynomial ℤ) 2 Polynomial.X) = 0 ∧
      Algebra.iteratedMul ℤ (Polynomial ℤ) 2
          (GradedAlgebra.piTensorProj (Polynomial.monomialSubmodule ℤ) [1, 0]
            (Coalgebra.iteratedComul ℤ (Polynomial ℤ) 2 Polynomial.X)) =
        Polynomial.X ∧
      IsConnectedGraded ℚ (fun n ↦ (Polynomial.monomialSubmodule ℤ n).baseChange ℚ) := by
  have hcomul2 :
      Coalgebra.iteratedComul ℤ (Polynomial ℤ) 2 Polynomial.X =
        PiTensorProduct.tprod ℤ ![Polynomial.X, 1] +
          PiTensorProduct.tprod ℤ ![1, Polynomial.X] := by
    rw [Coalgebra.iteratedComul_succ 1, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, Polynomial.comul_X, map_add, map_add, map_add,
      Coalgebra.iteratedComul_one]
    simp only [_root_.TensorProduct.map_tmul, LinearEquiv.coe_coe,
      TauCeti.TensorPower.oneEquiv_symm_apply, ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod,
      TensorPower.cast_tprod]
    congr 1 <;> congr 1 <;> ext i <;> fin_cases i <;> rfl
  have hmul2 :
      Algebra.iteratedMul ℤ (Polynomial ℤ) 2
          (Coalgebra.iteratedComul ℤ (Polynomial ℤ) 2 Polynomial.X) =
        2 * Polynomial.X := by
    rw [hcomul2, map_add, Algebra.iteratedMul_tprod, Algebra.iteratedMul_tprod]
    simp [two_mul]
  have hne : (2 * Polynomial.X : Polynomial ℤ) ≠ 0 := by
    intro h
    have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) h
    norm_num at hcoeff
  have hzero :
      GradedAlgebra.piTensorProj (Polynomial.monomialSubmodule ℤ) [1, 1]
          (Coalgebra.iteratedComul ℤ (Polynomial ℤ) 2 Polynomial.X) = 0 :=
    IsConnectedGraded.piTensorProj_iteratedComul_eq_zero_of_sum_ne
      (ℬ := Polynomial.monomialSubmodule ℤ) (Polynomial.X_mem_monomialSubmodule ℤ) (by decide)
  have hproj10 :
      Algebra.iteratedMul ℤ (Polynomial ℤ) 2
          (GradedAlgebra.piTensorProj (Polynomial.monomialSubmodule ℤ) [1, 0]
            (Coalgebra.iteratedComul ℤ (Polynomial ℤ) 2 Polynomial.X)) =
        Polynomial.X := by
    let f : Fin 2 → Polynomial ℤ →ₗ[ℤ] Polynomial ℤ :=
      fun i ↦ (AlgHom.id ℤ (Polynomial ℤ)).toLinearMap ∘ₗ
        GradedAlgebra.proj (Polynomial.monomialSubmodule ℤ) ([1, 0].get i)
    have hf :
        GradedAlgebra.piTensorProj (Polynomial.monomialSubmodule ℤ) [1, 0] =
          PiTensorProduct.map f := rfl
    rw [hf, Coalgebra.iteratedMul_piTensorProduct_map_iteratedComul]
    have hconv := congrArg (fun g : WithConv (Polynomial ℤ →ₗ[ℤ] Polynomial ℤ) ↦ g Polynomial.X)
      (IsConnectedGraded.convProd_list_filter_ne_zero (Polynomial.monomialSubmodule ℤ)
        (AlgHom.id ℤ (Polynomial ℤ)) [1, 0])
    have hfilt : ([1, 0] : List ℕ).filter (· ≠ 0) = [1] := rfl
    refine hconv.trans ?_
    simp only [hfilt, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      List.get_eq_getElem, AlgHom.toLinearMap_id, LinearMap.id_comp, WithConv.ofConv_toConv]
    exact GradedAlgebra.proj_of_mem (Polynomial.X_mem_monomialSubmodule ℤ)
  exact ⟨inferInstance, hcomul2, hmul2, hne, hzero, hproj10, inferInstance⟩

end Bialgebra
