module

public import Mathlib.RingTheory.Coalgebra.GroupLike
public import Mathlib.RingTheory.Coalgebra.Primitive
public import TauCeti.Algebra.Algebra.Frobenius.Basic
public import TauCeti.Algebra.HopfAlgebra.Cointegral.Basic

import TauCeti.Algebra.Coalgebra.Convolution

/-!
# Frobenius Coalgebras, Dual Hit Actions, Integrals, and Cointegrals

Develops the coalgebraic and algebraic foundations of bi-Frobenius algebras under standard Lean
axioms: the left and right dual hit actions of `Module.Dual k C` on a `k`-coalgebra `C`, Frobenius
coalgebra cointegral elements `PaperLib.Coalgebra.IsFrobeniusCointegralElem` and their
finite-dimensional duality with Frobenius functionals `LinearMap.IsFrobeniusFunctional`, the
primitive submodule `PaperLib.Coalgebra.primitiveSubmodule` of a coalgebra with a distinguished
element `1` and its invariance under coalgebra equivalences preserving `1`, right and left
integrals for augmented algebras `(A, ε)` together with the one-dimensionality of integral spaces
of finite-dimensional augmented Frobenius algebras, right and left cointegrals relative to a
group-like element `h` together with the one-dimensionality of cointegral spaces of
finite-dimensional Frobenius coalgebras, and concrete positive and negative rational benchmarks on
the product coalgebra `ℚ × ℚ`.

## Main definitions

- `PaperLib.Coalgebra.rightHit`, `PaperLib.Coalgebra.rightHitLinearMap`,
  `PaperLib.Coalgebra.leftHit`, `PaperLib.Coalgebra.leftHitLinearMap`,
  `PaperLib.Coalgebra.evalConvFunctional`: dual hit actions
  $c \leftharpoonup f = \sum f(c_1) c_2$ and $f \rightharpoonup c = \sum c_1 f(c_2)$, and
  evaluation functionals on `TauCeti.ConvolutionDual k C`.
- `PaperLib.Coalgebra.IsFrobeniusCointegralElem`,
  `PaperLib.Coalgebra.IsFrobeniusCointegralElem.rightHitEquiv`,
  `PaperLib.Coalgebra.IsFrobeniusCointegralElem.leftHitEquiv`: Frobenius cointegral elements of
  coalgebras and their induced linear equivalences.
- `PaperLib.Coalgebra.primitiveSubmodule`, `PaperLib.Coalgebra.primitiveSubmoduleEquiv`:
  the $(1, 1)$-skew-primitive submodule $P(A)$ of a coalgebra with distinguished `1`.
- `PaperLib.Algebra.IsRightIntegralFor`, `PaperLib.Algebra.IsLeftIntegralFor`,
  `PaperLib.Algebra.rightIntegralsFor`, `PaperLib.Algebra.leftIntegralsFor`,
  `PaperLib.Algebra.IsUnimodularFor`: right and left integrals for augmented algebras.
- `PaperLib.Coalgebra.IsRightCointegralFor`, `PaperLib.Coalgebra.IsLeftCointegralFor`,
  `PaperLib.Coalgebra.rightCointegralsFor`, `PaperLib.Coalgebra.leftCointegralsFor`,
  `PaperLib.Coalgebra.IsCounimodularFor`, `PaperLib.Coalgebra.evalGroupLikeAlgHom`,
  `PaperLib.Coalgebra.rightCointegralsForEquivRightIntegralsFor`,
  `PaperLib.Coalgebra.leftCointegralsForEquivLeftIntegralsFor`: right and left cointegrals for
  coaugmented coalgebras and their convolution duality with integrals.

## Main results

- `PaperLib.Coalgebra.isFrobeniusCointegralElem_iff_bijective_rightHit`,
  `PaperLib.Coalgebra.isFrobeniusCointegralElem_iff_isFrobeniusFunctional_eval`,
  `PaperLib.Coalgebra.isFrobeniusCointegralElem_iff_surjective_leftHit`,
  `PaperLib.Coalgebra.isFrobeniusCointegralElem_iff_bijective_leftHit`,
  `PaperLib.LinearMap.isFrobeniusFunctional_iff_isFrobeniusCointegralElem_convDual`:
  characterizations of Frobenius cointegral elements and finite-dimensional algebra-coalgebra
  duality.
- `PaperLib.Coalgebra.finrank_primitiveSubmodule_eq_of_coalgEquiv`: invariance of primitive
  dimension under coalgebra equivalences sending `1` to `1`.
- `PaperLib.LinearMap.IsFrobeniusFunctional.finrank_rightIntegralsFor_eq_one`,
  `PaperLib.LinearMap.IsFrobeniusFunctional.finrank_leftIntegralsFor_eq_one`,
  `PaperLib.Coalgebra.IsFrobeniusCointegralElem.finrank_rightCointegralsFor_eq_one`,
  `PaperLib.Coalgebra.IsFrobeniusCointegralElem.finrank_leftCointegralsFor_eq_one`:
  one-dimensionality of integral and cointegral spaces over finite-dimensional Frobenius algebras
  and coalgebras.

## References

- Y. Doi and M. Takeuchi, *Bi-Frobenius algebras*, Contemp. Math. **267** (2000), 67–97,
  doi:10.1090/conm/267/04265.
- Y. Doi, *Substructures of bi-Frobenius algebras*, J. Algebra **256** (2002), 568–582,
  doi:10.1016/S0021-8693(02)00143-6.
- J. Gómez Torrecillas and C. Năstăsescu, *Quasi-co-Frobenius coalgebras*, J. Algebra **174**
  (1995), 909–923, doi:10.1006/jabr.1995.1158.
- R. G. Larson and M. E. Sweedler, *An associative orthogonal bilinear form for Hopf algebras*,
  Amer. J. Math. **91** (1969), 75–94, doi:10.2307/2373270.
- S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS **82**, AMS, 1993,
  doi:10.1090/cbms/082.
- D. E. Radford, *Hopf Algebras*, World Scientific, 2011, doi:10.1142/8055.
-/

public section

open scoped TensorProduct Coalgebra

/-! ### 1. Dual hit actions on coalgebras -/

namespace PaperLib

namespace Coalgebra

section CommSemiring

variable {k C : Type*} [CommSemiring k] [AddCommMonoid C] [Module k C] [Coalgebra k C]

/-- The right hit action $c \leftharpoonup f = \sum f(c_1) \cdot c_2$ of a linear functional
`f : Module.Dual k C` on an element `c` of a `k`-coalgebra `C`, contracting the first tensor factor
of `Coalgebra.comul c` via `f`. -/
noncomputable def rightHit (c : C) (f : Module.Dual k C) : C :=
  _root_.TensorProduct.lid k C (f.rTensor C (Coalgebra.comul c))

/-- Definitional unfolding of `Coalgebra.rightHit`. -/
theorem rightHit_def (c : C) (f : Module.Dual k C) :
    rightHit c f = _root_.TensorProduct.lid k C (f.rTensor C (Coalgebra.comul c)) := by
  rfl

/-- The left hit action $f \rightharpoonup c = \sum f(c_2) \cdot c_1$ of a linear functional
`f : Module.Dual k C` on an element `c` of a `k`-coalgebra `C`, contracting the second tensor
factor of `Coalgebra.comul c` via `f`. -/
noncomputable def leftHit (f : Module.Dual k C) (c : C) : C :=
  _root_.TensorProduct.rid k C (f.lTensor C (Coalgebra.comul c))

/-- Definitional unfolding of `Coalgebra.leftHit`. -/
theorem leftHit_def (f : Module.Dual k C) (c : C) :
    leftHit f c = _root_.TensorProduct.rid k C (f.lTensor C (Coalgebra.comul c)) := by
  rfl

/-- Sweedler-sum evaluation of `Coalgebra.rightHit` in any finite representation of the
coproduct. -/
theorem rightHit_eq_sum {c : C} {ι : Type*} (r : Coalgebra.Repr k c ι) (f : Module.Dual k C) :
    rightHit c f = ∑ i ∈ r.index, f (r.left i) • r.right i := by
  simp [rightHit_def, ← r.eq]

/-- Sweedler-sum evaluation of `Coalgebra.leftHit` in any finite representation of the
coproduct. -/
theorem leftHit_eq_sum {c : C} {ι : Type*} (r : Coalgebra.Repr k c ι) (f : Module.Dual k C) :
    leftHit f c = ∑ i ∈ r.index, f (r.right i) • r.left i := by
  simp [leftHit_def, ← r.eq]

@[simp, grind =]
theorem rightHit_zero_left (f : Module.Dual k C) : rightHit (0 : C) f = 0 := by
  simp [rightHit_def]

@[simp, grind =]
theorem rightHit_zero_right (c : C) : rightHit c (0 : Module.Dual k C) = 0 := by
  simp [rightHit_def]

@[simp, grind =]
theorem rightHit_add_left (c₁ c₂ : C) (f : Module.Dual k C) :
    rightHit (c₁ + c₂) f = rightHit c₁ f + rightHit c₂ f := by
  simp [rightHit_def]

@[simp, grind =]
theorem rightHit_add_right (c : C) (f₁ f₂ : Module.Dual k C) :
    rightHit c (f₁ + f₂) = rightHit c f₁ + rightHit c f₂ := by
  simp [rightHit_def, LinearMap.rTensor_add]

@[simp, grind =]
theorem rightHit_smul_left (r : k) (c : C) (f : Module.Dual k C) :
    rightHit (r • c) f = r • rightHit c f := by
  simp [rightHit_def]

@[simp, grind =]
theorem rightHit_smul_right (r : k) (c : C) (f : Module.Dual k C) :
    rightHit c (r • f) = r • rightHit c f := by
  simp [rightHit_def, LinearMap.rTensor_smul]

/-- `Coalgebra.rightHit` distributes over finite sums in the coalgebra element. -/
theorem rightHit_sum_left {ι : Type*} (s : Finset ι) (c : ι → C) (f : Module.Dual k C) :
    rightHit (∑ i ∈ s, c i) f = ∑ i ∈ s, rightHit (c i) f := by
  simp [rightHit_def, map_sum]

/-- `Coalgebra.rightHit` distributes over finite sums in the functional. -/
theorem rightHit_sum_right {ι : Type*} (c : C) (s : Finset ι) (f : ι → Module.Dual k C) :
    rightHit c (∑ i ∈ s, f i) = ∑ i ∈ s, rightHit c (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih => rw [Finset.sum_cons, Finset.sum_cons, rightHit_add_right, ih]

@[simp, grind =]
theorem leftHit_zero_left (c : C) : leftHit (0 : Module.Dual k C) c = 0 := by
  simp [leftHit_def]

@[simp, grind =]
theorem leftHit_zero_right (f : Module.Dual k C) : leftHit f (0 : C) = 0 := by
  simp [leftHit_def]

@[simp, grind =]
theorem leftHit_add_left (f₁ f₂ : Module.Dual k C) (c : C) :
    leftHit (f₁ + f₂) c = leftHit f₁ c + leftHit f₂ c := by
  simp [leftHit_def, LinearMap.lTensor_add]

@[simp, grind =]
theorem leftHit_add_right (f : Module.Dual k C) (c₁ c₂ : C) :
    leftHit f (c₁ + c₂) = leftHit f c₁ + leftHit f c₂ := by
  simp [leftHit_def]

@[simp, grind =]
theorem leftHit_smul_left (r : k) (f : Module.Dual k C) (c : C) :
    leftHit (r • f) c = r • leftHit f c := by
  simp [leftHit_def, LinearMap.lTensor_smul]

@[simp, grind =]
theorem leftHit_smul_right (r : k) (f : Module.Dual k C) (c : C) :
    leftHit f (r • c) = r • leftHit f c := by
  simp [leftHit_def]

/-- `Coalgebra.leftHit` distributes over finite sums in the functional. -/
theorem leftHit_sum_left {ι : Type*} (s : Finset ι) (f : ι → Module.Dual k C) (c : C) :
    leftHit (∑ i ∈ s, f i) c = ∑ i ∈ s, leftHit (f i) c := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih => rw [Finset.sum_cons, Finset.sum_cons, leftHit_add_left, ih]

/-- `Coalgebra.leftHit` distributes over finite sums in the coalgebra element. -/
theorem leftHit_sum_right {ι : Type*} (f : Module.Dual k C) (s : Finset ι) (c : ι → C) :
    leftHit f (∑ i ∈ s, c i) = ∑ i ∈ s, leftHit f (c i) := by
  simp [leftHit_def, map_sum]

/-- `Coalgebra.rightHit c` bundled as a `k`-linear map `Module.Dual k C →ₗ[k] C` in the functional
argument. -/
noncomputable def rightHitLinearMap (c : C) : Module.Dual k C →ₗ[k] C where
  toFun := rightHit c
  map_add' := rightHit_add_right c
  map_smul' r f := rightHit_smul_right r c f

/-- Definitional characterization of `Coalgebra.rightHitLinearMap` on elements. -/
theorem rightHitLinearMap_def (c : C) (f : Module.Dual k C) :
    rightHitLinearMap (k := k) c f = rightHit c f := by
  rfl

@[simp, grind =]
theorem rightHitLinearMap_apply (c : C) (f : Module.Dual k C) :
    rightHitLinearMap (k := k) c f = rightHit c f := by
  rfl

/-- `Coalgebra.leftHit · c` bundled as a `k`-linear map `Module.Dual k C →ₗ[k] C` in the functional
argument. -/
noncomputable def leftHitLinearMap (c : C) : Module.Dual k C →ₗ[k] C where
  toFun f := leftHit f c
  map_add' f₁ f₂ := leftHit_add_left f₁ f₂ c
  map_smul' r f := leftHit_smul_left r f c

/-- Definitional characterization of `Coalgebra.leftHitLinearMap` on elements. -/
theorem leftHitLinearMap_def (c : C) (f : Module.Dual k C) :
    leftHitLinearMap (k := k) c f = leftHit f c := by
  rfl

@[simp, grind =]
theorem leftHitLinearMap_apply (c : C) (f : Module.Dual k C) :
    leftHitLinearMap (k := k) c f = leftHit f c := by
  rfl

/-- Right-hitting with the counit acts as the identity: $c \leftharpoonup \varepsilon = c$. -/
@[simp, grind =]
theorem rightHit_counit (c : C) : rightHit c (Coalgebra.counit (R := k)) = c := by
  simp [rightHit_def]

/-- Left-hitting with the counit acts as the identity: $\varepsilon \rightharpoonup c = c$. -/
@[simp, grind =]
theorem counit_leftHit (c : C) : leftHit (Coalgebra.counit (R := k)) c = c := by
  simp [leftHit_def]

/-- Pairing a linear functional `g` against `rightHit c f` computes the convolution product
`(f * g) c`. -/
theorem apply_rightHit (g f : Module.Dual k C) (c : C) :
    g (rightHit c f) = (WithConv.toConv f * WithConv.toConv g).ofConv c :=
  (TauCeti.ConvolutionDual.mul_apply_eq_rTensor (WithConv.toConv f) (WithConv.toConv g) c).symm

/-- Pairing a linear functional `f` against `leftHit g c` computes the convolution product
`(f * g) c`. -/
theorem apply_leftHit (f g : Module.Dual k C) (c : C) :
    f (leftHit g c) = (WithConv.toConv f * WithConv.toConv g).ofConv c :=
  (TauCeti.ConvolutionDual.mul_apply_eq_lTensor (WithConv.toConv f) (WithConv.toConv g) c).symm

/-- Applying the counit to `rightHit c f` recovers `f c`. -/
@[simp, grind =]
theorem counit_apply_rightHit (c : C) (f : Module.Dual k C) :
    Coalgebra.counit (R := k) (rightHit c f) = f c := by
  rw [apply_rightHit]
  have h1 : WithConv.toConv (Coalgebra.counit (R := k) (A := C)) = 1 :=
    WithConv.ofConv_injective LinearMap.ofConv_one_eq_counit.symm
  rw [h1, mul_one, WithConv.ofConv_toConv]

/-- Applying the counit to `leftHit f c` recovers `f c`. -/
@[simp, grind =]
theorem counit_apply_leftHit (f : Module.Dual k C) (c : C) :
    Coalgebra.counit (R := k) (leftHit f c) = f c := by
  rw [apply_leftHit]
  have h1 : WithConv.toConv (Coalgebra.counit (R := k) (A := C)) = 1 :=
    WithConv.ofConv_injective LinearMap.ofConv_one_eq_counit.symm
  rw [h1, one_mul, WithConv.ofConv_toConv]

/-- Right-hit associativity with convolution multiplication:
$(c \leftharpoonup f) \leftharpoonup g = c \leftharpoonup (f * g)$. -/
theorem rightHit_rightHit (c : C) (f g : Module.Dual k C) :
    rightHit (rightHit c f) g =
      rightHit c (WithConv.toConv f * WithConv.toConv g).ofConv := by
  let r := ℛ k c
  let a₁ := fun i ↦ ℛ k (r.left i)
  let a₂ := fun i ↦ ℛ k (r.right i)
  let L : C ⊗[k] (C ⊗[k] C) →ₗ[k] C :=
    ((_root_.TensorProduct.lid k C).toLinearMap ∘ₗ g.rTensor C) ∘ₗ
      ((_root_.TensorProduct.lid k (C ⊗[k] C)).toLinearMap ∘ₗ f.rTensor (C ⊗[k] C))
  have hco := congrArg L (Coalgebra.sum_tmul_tmul_eq r a₁ a₂)
  have hL :
      L (∑ i ∈ r.index, ∑ j ∈ (a₁ i).index,
          (a₁ i).left j ⊗ₜ[k] ((a₁ i).right j ⊗ₜ[k] r.right i)) =
        rightHit c (WithConv.toConv f * WithConv.toConv g).ofConv := by
    rw [rightHit_eq_sum r]
    simp only [L, map_sum, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearEquiv.coe_toLinearMap, _root_.TensorProduct.lid_tmul, map_smul, smul_smul,
      ← Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : (WithConv.toConv f * WithConv.toConv g).ofConv (r.left i) =
        ∑ j ∈ (a₁ i).index, f ((a₁ i).left j) * g ((a₁ i).right j) := by
      simp [LinearMap.convMul_apply, ← (a₁ i).eq]
    rw [hmul]
  have hR :
      L (∑ i ∈ r.index, ∑ j ∈ (a₂ i).index,
          r.left i ⊗ₜ[k] ((a₂ i).left j ⊗ₜ[k] (a₂ i).right j)) =
        rightHit (rightHit c f) g := by
    rw [rightHit_eq_sum r, rightHit_sum_left]
    simp only [L, map_sum, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearEquiv.coe_toLinearMap, _root_.TensorProduct.lid_tmul, map_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rightHit_smul_left, rightHit_eq_sum (a₂ i), Finset.smul_sum]
  exact hR.symm.trans (hco.symm.trans hL)

/-- Right-hit associativity phrased directly on `TauCeti.ConvolutionDual k C`. -/
theorem rightHit_rightHit_ofConv (c : C) (f g : TauCeti.ConvolutionDual k C) :
    rightHit (rightHit c f.ofConv) g.ofConv = rightHit c (f * g).ofConv := by
  simpa using rightHit_rightHit c f.ofConv g.ofConv

/-- Left-hit associativity with convolution multiplication:
$f \rightharpoonup (g \rightharpoonup c) = (f * g) \rightharpoonup c$. -/
theorem leftHit_leftHit (f g : Module.Dual k C) (c : C) :
    leftHit f (leftHit g c) =
      leftHit (WithConv.toConv f * WithConv.toConv g).ofConv c := by
  let r := ℛ k c
  let a₁ := fun i ↦ ℛ k (r.left i)
  let a₂ := fun i ↦ ℛ k (r.right i)
  let fg : C ⊗[k] C →ₗ[k] k := LinearMap.mul' k k ∘ₗ _root_.TensorProduct.map f g
  let L : C ⊗[k] (C ⊗[k] C) →ₗ[k] C :=
    (_root_.TensorProduct.rid k C).toLinearMap ∘ₗ fg.lTensor C
  have hco := congrArg L (Coalgebra.sum_tmul_tmul_eq r a₁ a₂)
  have hL :
      L (∑ i ∈ r.index, ∑ j ∈ (a₁ i).index,
          (a₁ i).left j ⊗ₜ[k] ((a₁ i).right j ⊗ₜ[k] r.right i)) =
        leftHit f (leftHit g c) := by
    rw [leftHit_eq_sum r, leftHit_sum_right]
    simp only [L, fg, map_sum, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      _root_.TensorProduct.map_tmul, LinearMap.mul'_apply, LinearEquiv.coe_toLinearMap,
      _root_.TensorProduct.rid_tmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [leftHit_smul_right, leftHit_eq_sum (a₁ i), Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (f _), mul_smul]
  have hR :
      L (∑ i ∈ r.index, ∑ j ∈ (a₂ i).index,
          r.left i ⊗ₜ[k] ((a₂ i).left j ⊗ₜ[k] (a₂ i).right j)) =
        leftHit (WithConv.toConv f * WithConv.toConv g).ofConv c := by
    rw [leftHit_eq_sum r]
    simp only [L, fg, map_sum, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      _root_.TensorProduct.map_tmul, LinearMap.mul'_apply, LinearEquiv.coe_toLinearMap,
      _root_.TensorProduct.rid_tmul, ← Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : (WithConv.toConv f * WithConv.toConv g).ofConv (r.right i) =
        ∑ j ∈ (a₂ i).index, f ((a₂ i).left j) * g ((a₂ i).right j) := by
      simp [LinearMap.convMul_apply, ← (a₂ i).eq]
    rw [hmul]
  exact hL.symm.trans (hco.trans hR)

/-- Left-hit associativity phrased directly on `TauCeti.ConvolutionDual k C`. -/
theorem leftHit_leftHit_ofConv (f g : TauCeti.ConvolutionDual k C) (c : C) :
    leftHit f.ofConv (leftHit g.ofConv c) = leftHit (f * g).ofConv c := by
  simpa using leftHit_leftHit f.ofConv g.ofConv c

/-- Left and right hit actions commute, making `C` a bimodule over `TauCeti.ConvolutionDual k C`:
$(f \rightharpoonup c) \leftharpoonup g = f \rightharpoonup (c \leftharpoonup g)$. -/
theorem rightHit_leftHit_comm (f g : Module.Dual k C) (c : C) :
    rightHit (leftHit f c) g = leftHit f (rightHit c g) := by
  let r := ℛ k c
  let a₁ := fun i ↦ ℛ k (r.left i)
  let a₂ := fun i ↦ ℛ k (r.right i)
  let L : C ⊗[k] (C ⊗[k] C) →ₗ[k] C :=
    ((_root_.TensorProduct.rid k C).toLinearMap ∘ₗ f.lTensor C) ∘ₗ
      ((_root_.TensorProduct.lid k (C ⊗[k] C)).toLinearMap ∘ₗ g.rTensor (C ⊗[k] C))
  have hco := congrArg L (Coalgebra.sum_tmul_tmul_eq r a₁ a₂)
  have hL :
      L (∑ i ∈ r.index, ∑ j ∈ (a₁ i).index,
          (a₁ i).left j ⊗ₜ[k] ((a₁ i).right j ⊗ₜ[k] r.right i)) =
        rightHit (leftHit f c) g := by
    rw [leftHit_eq_sum r, rightHit_sum_left]
    simp only [L, map_sum, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      LinearEquiv.coe_toLinearMap, _root_.TensorProduct.lid_tmul, _root_.TensorProduct.rid_tmul,
      map_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rightHit_smul_left, rightHit_eq_sum (a₁ i), Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_comm (g ((a₁ i).left j)) (f (r.right i)) _
  have hR :
      L (∑ i ∈ r.index, ∑ j ∈ (a₂ i).index,
          r.left i ⊗ₜ[k] ((a₂ i).left j ⊗ₜ[k] (a₂ i).right j)) =
        leftHit f (rightHit c g) := by
    rw [rightHit_eq_sum r, leftHit_sum_right]
    simp only [L, map_sum, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      LinearEquiv.coe_toLinearMap, _root_.TensorProduct.lid_tmul, _root_.TensorProduct.rid_tmul,
      map_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [leftHit_smul_right, leftHit_eq_sum (a₂ i), Finset.smul_sum]
  exact hL.symm.trans (hco.trans hR)

end CommSemiring

section EvalConv

variable {k C : Type*} [CommSemiring k] [AddCommMonoid C] [Module k C]

/-- Evaluation at `t : C` as a `k`-linear functional on the convolution dual algebra
`TauCeti.ConvolutionDual k C`, sending `f ↦ f.ofConv t`. -/
def evalConvFunctional (t : C) : TauCeti.ConvolutionDual k C →ₗ[k] k where
  toFun f := f.ofConv t
  map_add' f g := by simp
  map_smul' r f := by simp

/-- Definitional characterization of `Coalgebra.evalConvFunctional`. -/
theorem evalConvFunctional_def (t : C) (f : TauCeti.ConvolutionDual k C) :
    evalConvFunctional (k := k) t f = f.ofConv t := by
  rfl

@[simp, grind =]
theorem evalConvFunctional_apply (t : C) (f : TauCeti.ConvolutionDual k C) :
    evalConvFunctional (k := k) t f = f.ofConv t := by
  rfl

section EvalConvMul

variable [Coalgebra k C]

/-- Evaluating `evalConvFunctional t` on a convolution product `f * g` pairs `g` against
`rightHit t f.ofConv`. -/
theorem evalConvFunctional_mul (t : C) (f g : TauCeti.ConvolutionDual k C) :
    evalConvFunctional (k := k) t (f * g) = g.ofConv (rightHit t f.ofConv) :=
  TauCeti.ConvolutionDual.mul_apply_eq_rTensor f g t

/-- Evaluating `evalConvFunctional t` on a convolution product `f * g` also pairs `f` against
`leftHit g.ofConv t`. -/
theorem evalConvFunctional_mul_eq_leftHit (t : C) (f g : TauCeti.ConvolutionDual k C) :
    evalConvFunctional (k := k) t (f * g) = f.ofConv (leftHit g.ofConv t) :=
  TauCeti.ConvolutionDual.mul_apply_eq_lTensor f g t

end EvalConvMul

end EvalConv

section AddCommGroup

variable {k C : Type*} [CommRing k] [AddCommGroup C] [Module k C] [Coalgebra k C]

@[simp, grind =]
theorem rightHit_neg_left (c : C) (f : Module.Dual k C) :
    rightHit (-c) f = -rightHit c f := by
  simp [rightHit_def]

@[simp, grind =]
theorem rightHit_neg_right (c : C) (f : Module.Dual k C) :
    rightHit c (-f) = -rightHit c f :=
  map_neg (rightHitLinearMap (k := k) c) f

@[simp, grind =]
theorem rightHit_sub_left (c₁ c₂ : C) (f : Module.Dual k C) :
    rightHit (c₁ - c₂) f = rightHit c₁ f - rightHit c₂ f := by
  simp [sub_eq_add_neg]

@[simp, grind =]
theorem rightHit_sub_right (c : C) (f₁ f₂ : Module.Dual k C) :
    rightHit c (f₁ - f₂) = rightHit c f₁ - rightHit c f₂ :=
  map_sub (rightHitLinearMap (k := k) c) f₁ f₂

@[simp, grind =]
theorem leftHit_neg_left (f : Module.Dual k C) (c : C) :
    leftHit (-f) c = -leftHit f c :=
  map_neg (leftHitLinearMap (k := k) c) f

@[simp, grind =]
theorem leftHit_neg_right (f : Module.Dual k C) (c : C) :
    leftHit f (-c) = -leftHit f c := by
  simp [leftHit_def]

@[simp, grind =]
theorem leftHit_sub_left (f₁ f₂ : Module.Dual k C) (c : C) :
    leftHit (f₁ - f₂) c = leftHit f₁ c - leftHit f₂ c :=
  map_sub (leftHitLinearMap (k := k) c) f₁ f₂

@[simp, grind =]
theorem leftHit_sub_right (f : Module.Dual k C) (c₁ c₂ : C) :
    leftHit f (c₁ - c₂) = leftHit f c₁ - leftHit f c₂ := by
  simp [sub_eq_add_neg]

end AddCommGroup

/-! ### 2. Frobenius coalgebra elements and finite-dimensional duality -/

section FrobeniusDef

variable (k : Type*) {C : Type*} [CommSemiring k] [AddCommMonoid C] [Module k C] [Coalgebra k C]

/-- An element `t` of a `k`-coalgebra `C` is a **Frobenius cointegral element** when the right hit
map `f ↦ t leftharpoonup f` (`Coalgebra.rightHitLinearMap t`) from `Module.Dual k C` to `C` is
surjective, i.e., $C = t \leftharpoonup C^*$. -/
def IsFrobeniusCointegralElem (t : C) : Prop :=
  Function.Surjective (rightHitLinearMap (k := k) t)

/-- Definitional unfolding of `Coalgebra.IsFrobeniusCointegralElem`. -/
theorem isFrobeniusCointegralElem_def (t : C) :
    IsFrobeniusCointegralElem k t = Function.Surjective (rightHitLinearMap (k := k) t) := by
  rfl

variable {k}

@[simp, grind =]
theorem isFrobeniusCointegralElem_iff {t : C} :
    IsFrobeniusCointegralElem k t ↔ Function.Surjective (rightHitLinearMap (k := k) t) :=
  Iff.rfl

/-- Elementwise surjectivity characterization of `Coalgebra.IsFrobeniusCointegralElem`. -/
theorem isFrobeniusCointegralElem_iff_forall {t : C} :
    IsFrobeniusCointegralElem k t ↔ ∀ c : C, ∃ f : Module.Dual k C, rightHit t f = c :=
  Iff.rfl

/-- On a nontrivial coalgebra, any Frobenius cointegral element is nonzero. -/
theorem IsFrobeniusCointegralElem.ne_zero [Nontrivial C] {t : C}
    (ht : IsFrobeniusCointegralElem k t) : t ≠ 0 := by
  rintro rfl
  obtain ⟨c, hc⟩ := exists_ne (0 : C)
  obtain ⟨f, hf⟩ := ht c
  exact hc (by simpa using hf.symm)

end FrobeniusDef

section FrobeniusFieldSMul

variable {k C : Type*} [Field k] [AddCommMonoid C] [Module k C] [Coalgebra k C]

/-- Scaling by a nonzero field scalar preserves and reflects `Coalgebra.IsFrobeniusCointegralElem`.
-/
theorem isFrobeniusCointegralElem_smul_iff {t : C} {c : k} (hc : c ≠ 0) :
    IsFrobeniusCointegralElem k (c • t) ↔ IsFrobeniusCointegralElem k t := by
  simp only [isFrobeniusCointegralElem_iff_forall]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨f, hf⟩ := h x
    refine ⟨c • f, ?_⟩
    rwa [rightHit_smul_right, ← rightHit_smul_left]
  · obtain ⟨f, hf⟩ := h x
    refine ⟨c⁻¹ • f, ?_⟩
    rw [rightHit_smul_left, rightHit_smul_right, smul_smul, mul_inv_cancel₀ hc, one_smul, hf]

end FrobeniusFieldSMul

section FrobeniusFiniteDimensional

variable {k C : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
  [FiniteDimensional k C]

/-- On a finite-dimensional coalgebra over a field, `IsFrobeniusCointegralElem k t` is equivalent
to bijectivity of `rightHitLinearMap t`. -/
theorem isFrobeniusCointegralElem_iff_bijective_rightHit {t : C} :
    IsFrobeniusCointegralElem k t ↔ Function.Bijective (rightHitLinearMap (k := k) t) := by
  have hfin : Module.finrank k (Module.Dual k C) = Module.finrank k C := Subspace.dual_finrank_eq
  have hinj_surj :=
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := rightHitLinearMap (k := k) t)
      hfin
  exact ⟨fun hs ↦ ⟨hinj_surj.mpr hs, hs⟩, fun hb ↦ hb.2⟩

/-- On a finite-dimensional coalgebra over a field, `IsFrobeniusCointegralElem k t` is equivalent
to injectivity of `rightHitLinearMap t`. -/
theorem isFrobeniusCointegralElem_iff_injective_rightHit {t : C} :
    IsFrobeniusCointegralElem k t ↔ Function.Injective (rightHitLinearMap (k := k) t) := by
  have hfin : Module.finrank k (Module.Dual k C) = Module.finrank k C := Subspace.dual_finrank_eq
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := rightHitLinearMap (k := k) t) hfin).symm

/-- **Frobenius coalgebra–convolution algebra duality.** On a finite-dimensional coalgebra `C` over
a field `k`, an element `t : C` is a Frobenius cointegral element if and only if evaluation at `t`
(`Coalgebra.evalConvFunctional t`) is a Frobenius functional on `TauCeti.ConvolutionDual k C`. -/
theorem isFrobeniusCointegralElem_iff_isFrobeniusFunctional_eval {t : C} :
    IsFrobeniusCointegralElem k t ↔ (evalConvFunctional (k := k) t).IsFrobeniusFunctional := by
  rw [isFrobeniusCointegralElem_iff_injective_rightHit,
    injective_iff_map_eq_zero (rightHitLinearMap (k := k) t)]
  refine ⟨fun hinj ↦ .of_left fun f hf ↦ ?_, fun hFrob f hf ↦ ?_⟩
  · apply WithConv.ofConv_injective
    apply hinj
    rw [rightHitLinearMap_apply]
    exact (Module.forall_dual_apply_eq_zero_iff k _).mp fun g ↦ by
      rw [apply_rightHit, WithConv.toConv_ofConv, ← evalConvFunctional_apply]
      exact hf (WithConv.toConv g)
  · rw [rightHitLinearMap_apply] at hf
    have hconv : WithConv.toConv f = (0 : TauCeti.ConvolutionDual k C) :=
      hFrob.eq_zero_of_forall_left fun g ↦ by
        rw [evalConvFunctional_mul, WithConv.ofConv_toConv, hf, map_zero]
    exact congrArg WithConv.ofConv hconv

/-- On a finite-dimensional coalgebra over a field, `IsFrobeniusCointegralElem k t` is equivalent
to injectivity of `leftHitLinearMap t`. -/
theorem isFrobeniusCointegralElem_iff_injective_leftHit {t : C} :
    IsFrobeniusCointegralElem k t ↔ Function.Injective (leftHitLinearMap (k := k) t) := by
  rw [isFrobeniusCointegralElem_iff_isFrobeniusFunctional_eval,
    injective_iff_map_eq_zero (leftHitLinearMap (k := k) t)]
  refine ⟨fun hFrob g hg ↦ ?_, fun hinj ↦ .of_right fun g hg ↦ ?_⟩
  · rw [leftHitLinearMap_apply] at hg
    have hconv : WithConv.toConv g = (0 : TauCeti.ConvolutionDual k C) :=
      hFrob.eq_zero_of_forall_right fun f ↦ by
        rw [evalConvFunctional_mul_eq_leftHit, WithConv.ofConv_toConv, hg, map_zero]
    exact congrArg WithConv.ofConv hconv
  · apply WithConv.ofConv_injective
    apply hinj
    rw [leftHitLinearMap_apply]
    exact (Module.forall_dual_apply_eq_zero_iff k _).mp fun f ↦ by
      rw [apply_leftHit, WithConv.toConv_ofConv, ← evalConvFunctional_apply]
      exact hg (WithConv.toConv f)

/-- On a finite-dimensional coalgebra over a field, `IsFrobeniusCointegralElem k t` is equivalent
to bijectivity of `leftHitLinearMap t`. -/
theorem isFrobeniusCointegralElem_iff_bijective_leftHit {t : C} :
    IsFrobeniusCointegralElem k t ↔ Function.Bijective (leftHitLinearMap (k := k) t) := by
  have hfin : Module.finrank k (Module.Dual k C) = Module.finrank k C := Subspace.dual_finrank_eq
  have hinj_surj :=
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := leftHitLinearMap (k := k) t)
      hfin
  rw [isFrobeniusCointegralElem_iff_injective_leftHit]
  exact ⟨fun hi ↦ ⟨hi, hinj_surj.mp hi⟩, fun hb ↦ hb.1⟩

/-- On a finite-dimensional coalgebra over a field, right-hit surjectivity $C = t \leftharpoonup
C^*$ is equivalent to left-hit surjectivity $C = C^* \rightharpoonup t$. -/
theorem isFrobeniusCointegralElem_iff_surjective_leftHit {t : C} :
    IsFrobeniusCointegralElem k t ↔ Function.Surjective (leftHitLinearMap (k := k) t) := by
  have hfin : Module.finrank k (Module.Dual k C) = Module.finrank k C := Subspace.dual_finrank_eq
  rw [isFrobeniusCointegralElem_iff_injective_leftHit]
  exact LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := leftHitLinearMap (k := k) t) hfin

/-- The `k`-linear equivalence `Module.Dual k C ≃ₗ[k] C` induced by right-hitting a Frobenius
cointegral element `t`. -/
noncomputable def IsFrobeniusCointegralElem.rightHitEquiv {t : C}
    (ht : IsFrobeniusCointegralElem k t) : Module.Dual k C ≃ₗ[k] C :=
  LinearEquiv.ofBijective (rightHitLinearMap (k := k) t)
    (isFrobeniusCointegralElem_iff_bijective_rightHit.mp ht)

@[simp, grind =]
theorem IsFrobeniusCointegralElem.rightHitEquiv_apply {t : C}
    (ht : IsFrobeniusCointegralElem k t) (f : Module.Dual k C) :
    ht.rightHitEquiv f = rightHit t f := by
  rfl

@[simp]
theorem IsFrobeniusCointegralElem.rightHit_rightHitEquiv_symm_apply {t : C}
    (ht : IsFrobeniusCointegralElem k t) (c : C) :
    rightHit t (ht.rightHitEquiv.symm c) = c :=
  ht.rightHitEquiv.apply_symm_apply c

@[simp]
theorem IsFrobeniusCointegralElem.rightHitEquiv_symm_rightHit {t : C}
    (ht : IsFrobeniusCointegralElem k t) (f : Module.Dual k C) :
    ht.rightHitEquiv.symm (rightHit t f) = f :=
  ht.rightHitEquiv.symm_apply_apply f

/-- The `k`-linear equivalence `Module.Dual k C ≃ₗ[k] C` induced by left-hitting a Frobenius
cointegral element `t`. -/
noncomputable def IsFrobeniusCointegralElem.leftHitEquiv {t : C}
    (ht : IsFrobeniusCointegralElem k t) : Module.Dual k C ≃ₗ[k] C :=
  LinearEquiv.ofBijective (leftHitLinearMap (k := k) t)
    (isFrobeniusCointegralElem_iff_bijective_leftHit.mp ht)

@[simp, grind =]
theorem IsFrobeniusCointegralElem.leftHitEquiv_apply {t : C}
    (ht : IsFrobeniusCointegralElem k t) (f : Module.Dual k C) :
    ht.leftHitEquiv f = leftHit f t := by
  rfl

@[simp]
theorem IsFrobeniusCointegralElem.leftHit_leftHitEquiv_symm_apply {t : C}
    (ht : IsFrobeniusCointegralElem k t) (c : C) :
    leftHit (ht.leftHitEquiv.symm c) t = c :=
  ht.leftHitEquiv.apply_symm_apply c

@[simp]
theorem IsFrobeniusCointegralElem.leftHitEquiv_symm_leftHit {t : C}
    (ht : IsFrobeniusCointegralElem k t) (f : Module.Dual k C) :
    ht.leftHitEquiv.symm (leftHit f t) = f :=
  ht.leftHitEquiv.symm_apply_apply f

end FrobeniusFiniteDimensional

end Coalgebra

namespace IsGroupLikeElem

section Hit

variable {k C : Type*} [CommSemiring k] [AddCommMonoid C] [Module k C] [Coalgebra k C]

/-- Right-hitting a group-like element `h` by `f` scales `h` by `f h`. -/
theorem rightHit {h : C} (hh : IsGroupLikeElem k h) (f : Module.Dual k C) :
    Coalgebra.rightHit h f = f h • h := by
  simp [Coalgebra.rightHit_def, hh.comul_eq_tmul_self]

/-- Left-hitting a group-like element `h` by `f` scales `h` by `f h`. -/
theorem leftHit {h : C} (hh : IsGroupLikeElem k h) (f : Module.Dual k C) :
    Coalgebra.leftHit f h = f h • h := by
  simp [Coalgebra.leftHit_def, hh.comul_eq_tmul_self]

end Hit

end IsGroupLikeElem

namespace LinearMap

section AlgebraCoalgebraDuality

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- **Frobenius algebra–coalgebra duality.** For a finite-dimensional `k`-algebra `A` over a field
`k`, a linear functional `φ : A →ₗ[k] k` is a Frobenius functional on `A` if and only if
`WithConv.toConv φ` is a Frobenius cointegral element of the finite-dual coalgebra
`TauCeti.ConvolutionDual k A`. -/
theorem isFrobeniusFunctional_iff_isFrobeniusCointegralElem_convDual {φ : A →ₗ[k] k} :
    φ.IsFrobeniusFunctional ↔
      Coalgebra.IsFrobeniusCointegralElem k (WithConv.toConv φ : TauCeti.ConvolutionDual k A) := by
  rw [LinearMap.isFrobeniusFunctional_iff_bijective,
    Coalgebra.isFrobeniusCointegralElem_iff_bijective_rightHit]
  let evDual : A ≃ₗ[k] Module.Dual k (TauCeti.ConvolutionDual k A) :=
    (Module.evalEquiv k A).trans (WithConv.linearEquiv k (Module.Dual k A)).dualMap
  have hev (b : A) (ψ : TauCeti.ConvolutionDual k A) : evDual b ψ = ψ.ofConv b := rfl
  have htensor (b a : A) (z : TauCeti.ConvolutionDual k A ⊗[k] TauCeti.ConvolutionDual k A) :
      (_root_.TensorProduct.lid k (TauCeti.ConvolutionDual k A)
          ((evDual b).rTensor (TauCeti.ConvolutionDual k A) z)).ofConv a =
        TauCeti.ConvolutionDual.dualDistribEquiv k A z (b ⊗ₜ[k] a) := by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul ψ₁ ψ₂ =>
      rw [LinearMap.rTensor_tmul, _root_.TensorProduct.lid_tmul, WithConv.ofConv_smul,
        LinearMap.smul_apply, smul_eq_mul, hev, TauCeti.ConvolutionDual.dualDistribEquiv_tmul_apply]
    | add z₁ z₂ hz₁ hz₂ =>
      simpa only [map_add, WithConv.ofConv_add, LinearMap.add_apply]
        using congrArg₂ (· + ·) hz₁ hz₂
  have hcomp :
      ((LinearMap.mul k A).compr₂ φ : A → Module.Dual k A) =
        ⇑(WithConv.linearEquiv k (Module.Dual k A)) ∘
          (⇑(Coalgebra.rightHitLinearMap (k := k)
            (WithConv.toConv φ : TauCeti.ConvolutionDual k A)) ∘
            ⇑evDual) := by
    ext b a
    simp only [Function.comp_apply, LinearMap.compr₂_apply, LinearMap.mul_apply',
      WithConv.linearEquiv_apply, Coalgebra.rightHitLinearMap_apply, Coalgebra.rightHit_def]
    rw [htensor, TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply, WithConv.ofConv_toConv]
  rw [hcomp]
  exact ((WithConv.linearEquiv k (Module.Dual k A)).bijective.of_comp_iff' _).trans
    (evDual.bijective.of_comp_iff _)

end AlgebraCoalgebraDuality

end LinearMap

/-! ### 3. Primitive submodule and coalgebra isomorphism invariance -/

namespace Coalgebra

section Primitive

variable (k A : Type*) [CommSemiring k] [AddCommMonoid A] [One A] [Module k A] [Coalgebra k A]

/-- The `k`-submodule $P(A)$ of primitive elements of a `k`-coalgebra `A` equipped with a
distinguished element `1 : A`, defined as the `(1, 1)`-skew-primitive submodule
`Coalgebra.skewPrimitive k 1 1` (`ε x = 0` and `Δ x = 1 ⊗ₜ x + x ⊗ₜ 1`). -/
def primitiveSubmodule : Submodule k A :=
  Coalgebra.skewPrimitive k (1 : A) (1 : A)

/-- Definitional unfolding of `Coalgebra.primitiveSubmodule`. -/
theorem primitiveSubmodule_def :
    primitiveSubmodule k A = Coalgebra.skewPrimitive k (1 : A) (1 : A) := by
  rfl

variable {k A}

@[simp, grind =]
theorem mem_primitiveSubmodule_iff {x : A} :
    x ∈ primitiveSubmodule k A ↔ _root_.Coalgebra.IsSkewPrimitiveElem k (1 : A) (1 : A) x :=
  Iff.rfl

/-- When addition on `A` is cancellative and `Coalgebra.counit (1 : A) = 1`, `ε x = 0` holds
automatically from `Δ x = 1 ⊗ₜ x + x ⊗ₜ 1`, so membership in `primitiveSubmodule k A` is
equivalent to the coproduct identity alone. -/
theorem mem_primitiveSubmodule_iff_comul [IsCancelAdd A]
    (h1 : Coalgebra.counit (R := k) (1 : A) = 1) {x : A} :
    x ∈ primitiveSubmodule k A ↔
      Coalgebra.comul (R := k) x = (1 : A) ⊗ₜ[k] x + x ⊗ₜ[k] (1 : A) :=
  _root_.Coalgebra.isSkewPrimitiveElem_iff_comul_eq_tmul_add_tmul h1 h1

/-- Any `k`-coalgebra equivalence `e : A ≃ₗc[k] B` sending `1` to `1` restricts to a `k`-linear
equivalence between the primitive submodules `primitiveSubmodule k A` and
`primitiveSubmodule k B`. -/
def primitiveSubmoduleEquiv {B : Type*} [AddCommMonoid B] [One B] [Module k B] [Coalgebra k B]
    (e : A ≃ₗc[k] B) (he1 : e 1 = 1) :
    primitiveSubmodule k A ≃ₗ[k] primitiveSubmodule k B :=
  (e : A ≃ₗ[k] B).ofSubmodules (primitiveSubmodule k A) (primitiveSubmodule k B) <| by
    ext y
    rw [Submodule.mem_map_equiv]
    simp only [CoalgEquiv.coe_symm_toLinearEquiv, mem_primitiveSubmodule_iff]
    rw [← _root_.Coalgebra.isSkewPrimitiveElem_map_equiv e, he1, e.apply_symm_apply]

@[simp, grind =]
theorem primitiveSubmoduleEquiv_apply {B : Type*} [AddCommMonoid B] [One B] [Module k B]
    [Coalgebra k B] (e : A ≃ₗc[k] B) (he1 : e 1 = 1) (x : primitiveSubmodule k A) :
    (primitiveSubmoduleEquiv e he1 x : B) = e (x : A) := by
  rfl

@[simp, grind =]
theorem primitiveSubmoduleEquiv_symm_apply {B : Type*} [AddCommMonoid B] [One B] [Module k B]
    [Coalgebra k B] (e : A ≃ₗc[k] B) (he1 : e 1 = 1) (y : primitiveSubmodule k B) :
    ((primitiveSubmoduleEquiv e he1).symm y : A) = e.symm (y : B) := by
  rw [primitiveSubmoduleEquiv, LinearEquiv.ofSubmodules_symm_apply]
  rfl

/-- Any `k`-coalgebra equivalence sending `1` to `1` preserves the `finrank` of the primitive
submodule. -/
theorem finrank_primitiveSubmodule_eq_of_coalgEquiv {B : Type*} [AddCommMonoid B] [One B]
    [Module k B] [Coalgebra k B] (e : A ≃ₗc[k] B) (he1 : e 1 = 1) :
    Module.finrank k (primitiveSubmodule k A) = Module.finrank k (primitiveSubmodule k B) :=
  (primitiveSubmoduleEquiv e he1).finrank_eq

end Primitive

end Coalgebra

/-! ### 4. Augmented algebras, integrals, and dimension of integral spaces -/

namespace Algebra

section CommSemiring

variable {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]

/-- An element `t : A` is a **right integral** for an augmentation `ε : A →ₐ[k] k` when
`t * x = ε x • t` for all `x : A`. -/
def IsRightIntegralFor (ε : A →ₐ[k] k) (t : A) : Prop :=
  ∀ x : A, t * x = ε x • t

/-- Definitional unfolding of `Algebra.IsRightIntegralFor`. -/
theorem isRightIntegralFor_def (ε : A →ₐ[k] k) (t : A) :
    IsRightIntegralFor ε t = ∀ x : A, t * x = ε x • t := by
  rfl

/-- Characterization of `PaperLib.Algebra.IsRightIntegralFor`. -/
theorem isRightIntegralFor_iff {ε : A →ₐ[k] k} {t : A} :
    IsRightIntegralFor ε t ↔ ∀ x : A, t * x = ε x • t :=
  Iff.rfl

/-- An element `t : A` is a **left integral** for an augmentation `ε : A →ₐ[k] k` when
`x * t = ε x • t` for all `x : A`. -/
def IsLeftIntegralFor (ε : A →ₐ[k] k) (t : A) : Prop :=
  ∀ x : A, x * t = ε x • t

/-- Definitional unfolding of `PaperLib.Algebra.IsLeftIntegralFor`. -/
theorem isLeftIntegralFor_def (ε : A →ₐ[k] k) (t : A) :
    IsLeftIntegralFor ε t = ∀ x : A, x * t = ε x • t := by
  rfl

/-- Characterization of `PaperLib.Algebra.IsLeftIntegralFor`. -/
theorem isLeftIntegralFor_iff {ε : A →ₐ[k] k} {t : A} :
    IsLeftIntegralFor ε t ↔ ∀ x : A, x * t = ε x • t :=
  Iff.rfl

/-- The `k`-submodule of right integrals of `A` relative to an augmentation `ε : A →ₐ[k] k`. -/
def rightIntegralsFor (ε : A →ₐ[k] k) : Submodule k A where
  carrier := {t | IsRightIntegralFor ε t}
  zero_mem' := fun x ↦ by simp
  add_mem' ht hu x := by rw [add_mul, ht x, hu x, smul_add]
  smul_mem' r t ht x := by rw [smul_mul_assoc, ht x, smul_comm]

/-- Definitional characterization of `PaperLib.Algebra.rightIntegralsFor` via its carrier set. -/
theorem rightIntegralsFor_def (ε : A →ₐ[k] k) :
    (rightIntegralsFor ε : Set A) = {t | IsRightIntegralFor ε t} := by
  rfl

@[simp, grind =]
theorem mem_rightIntegralsFor_iff {ε : A →ₐ[k] k} {t : A} :
    t ∈ rightIntegralsFor ε ↔ IsRightIntegralFor ε t :=
  Iff.rfl

/-- The `k`-submodule of left integrals of `A` relative to an augmentation `ε : A →ₐ[k] k`. -/
def leftIntegralsFor (ε : A →ₐ[k] k) : Submodule k A where
  carrier := {t | IsLeftIntegralFor ε t}
  zero_mem' := fun x ↦ by simp
  add_mem' ht hu x := by rw [mul_add, ht x, hu x, smul_add]
  smul_mem' r t ht x := by rw [mul_smul_comm, ht x, smul_comm]

/-- Definitional characterization of `Algebra.leftIntegralsFor` via its carrier set. -/
theorem leftIntegralsFor_def (ε : A →ₐ[k] k) :
    (leftIntegralsFor ε : Set A) = {t | IsLeftIntegralFor ε t} := by
  rfl

@[simp, grind =]
theorem mem_leftIntegralsFor_iff {ε : A →ₐ[k] k} {t : A} :
    t ∈ leftIntegralsFor ε ↔ IsLeftIntegralFor ε t :=
  Iff.rfl

/-- An augmented algebra `(A, ε)` is **unimodular** when its right and left integral submodules
coincide. -/
def IsUnimodularFor (ε : A →ₐ[k] k) : Prop :=
  rightIntegralsFor ε = leftIntegralsFor ε

/-- Definitional unfolding of `Algebra.IsUnimodularFor`. -/
theorem isUnimodularFor_def (ε : A →ₐ[k] k) :
    IsUnimodularFor ε = (rightIntegralsFor ε = leftIntegralsFor ε) := by
  rfl

@[simp, grind =]
theorem isUnimodularFor_iff {ε : A →ₐ[k] k} :
    IsUnimodularFor ε ↔ rightIntegralsFor ε = leftIntegralsFor ε :=
  Iff.rfl

/-- Any `k`-algebra admitting an augmentation `ε : A →ₐ[k] k` into a nontrivial commutative
semiring `k` (in particular a field) is itself nontrivial. -/
theorem nontrivial_of_algHom_field [Nontrivial k] (ε : A →ₐ[k] k) : Nontrivial A :=
  ε.toRingHom.domain_nontrivial

end CommSemiring

end Algebra

namespace LinearMap

section AugmentedFrobenius

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] {φ : A →ₗ[k] k}

/-- **One-dimensionality of right integrals.** For any finite-dimensional Frobenius `k`-algebra
`(A, φ)` over a field `k` equipped with an augmentation `ε : A →ₐ[k] k`, the space of right
integrals `Algebra.rightIntegralsFor ε` has dimension `1`. -/
theorem IsFrobeniusFunctional.finrank_rightIntegralsFor_eq_one
    (hφ : φ.IsFrobeniusFunctional) (ε : A →ₐ[k] k) :
    Module.finrank k (Algebra.rightIntegralsFor ε) = 1 := by
  obtain ⟨t, ht⟩ := hφ.toDualEquiv.surjective ε.toLinearMap
  have ht' (x : A) : φ (t * x) = ε x := by
    simpa using DFunLike.congr_fun ht x
  have hmem : t ∈ Algebra.rightIntegralsFor ε := by
    rw [Algebra.mem_rightIntegralsFor_iff, Algebra.isRightIntegralFor_iff]
    intro x
    apply sub_eq_zero.mp
    apply hφ.eq_zero_of_forall_left
    intro y
    simp [sub_mul, mul_assoc, ht']
  have hone : φ t = 1 := by simpa using ht' 1
  let t₀ : Algebra.rightIntegralsFor ε := ⟨t, hmem⟩
  have ht₀ : t₀ ≠ 0 := by
    intro h0
    have : φ t = 0 := by simpa [t₀] using congrArg (fun z : Algebra.rightIntegralsFor ε ↦ φ z.1) h0
    exact one_ne_zero (hone.symm.trans this)
  refine (finrank_eq_one_iff_of_ne_zero' t₀ ht₀).mpr fun u ↦ ⟨φ u.1, Subtype.ext ?_⟩
  apply sub_eq_zero.mp
  apply hφ.eq_zero_of_forall_left
  intro y
  have hu := (Algebra.mem_rightIntegralsFor_iff.mp u.2) y
  simp [t₀, sub_mul, hu, ht', mul_comm]

/-- **One-dimensionality of left integrals.** For any finite-dimensional Frobenius `k`-algebra
`(A, φ)` over a field `k` equipped with an augmentation `ε : A →ₐ[k] k`, the space of left
integrals `Algebra.leftIntegralsFor ε` has dimension `1`. -/
theorem IsFrobeniusFunctional.finrank_leftIntegralsFor_eq_one
    (hφ : φ.IsFrobeniusFunctional) (ε : A →ₐ[k] k) :
    Module.finrank k (Algebra.leftIntegralsFor ε) = 1 := by
  obtain ⟨t, ht⟩ := hφ.isPerfPair.bijective_right.surjective ε.toLinearMap
  have ht' (x : A) : φ (x * t) = ε x := DFunLike.congr_fun ht x
  have hmem : t ∈ Algebra.leftIntegralsFor ε := by
    rw [Algebra.mem_leftIntegralsFor_iff, Algebra.isLeftIntegralFor_iff]
    intro x
    apply hφ.eq_of_forall_apply_mul_eq
    intro y
    simp [← mul_assoc, ht', mul_comm]
  have hone : φ t = 1 := by simpa using ht' 1
  let t₀ : Algebra.leftIntegralsFor ε := ⟨t, hmem⟩
  have ht₀ : t₀ ≠ 0 := by
    intro h0
    have : φ t = 0 := by simpa [t₀] using congrArg (fun z : Algebra.leftIntegralsFor ε ↦ φ z.1) h0
    exact one_ne_zero (hone.symm.trans this)
  refine (finrank_eq_one_iff_of_ne_zero' t₀ ht₀).mpr fun u ↦ ⟨φ u.1, Subtype.ext ?_⟩
  apply hφ.eq_of_forall_apply_mul_eq
  intro y
  have hu := (Algebra.mem_leftIntegralsFor_iff.mp u.2) y
  simp [t₀, hu, ht', mul_comm]

/-- Any nonzero right integral `t` of a finite-dimensional augmented Frobenius algebra `(A, φ, ε)`
spans the entire right integral submodule `Algebra.rightIntegralsFor ε`. -/
theorem IsFrobeniusFunctional.rightIntegralsFor_eq_span_of_ne_zero
    (hφ : φ.IsFrobeniusFunctional) {ε : A →ₐ[k] k} {t : A}
    (ht : Algebra.IsRightIntegralFor ε t) (ht0 : t ≠ 0) :
    Algebra.rightIntegralsFor ε = Submodule.span k {t} := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr ht) ?_
  rw [finrank_span_singleton ht0, IsFrobeniusFunctional.finrank_rightIntegralsFor_eq_one hφ ε]

/-- Any nonzero left integral `t` of a finite-dimensional augmented Frobenius algebra `(A, φ, ε)`
spans the entire left integral submodule `PaperLib.Algebra.leftIntegralsFor ε`. -/
theorem IsFrobeniusFunctional.leftIntegralsFor_eq_span_of_ne_zero
    (hφ : φ.IsFrobeniusFunctional) {ε : A →ₐ[k] k} {t : A}
    (ht : Algebra.IsLeftIntegralFor ε t) (ht0 : t ≠ 0) :
    Algebra.leftIntegralsFor ε = Submodule.span k {t} := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr ht) ?_
  rw [finrank_span_singleton ht0, IsFrobeniusFunctional.finrank_leftIntegralsFor_eq_one hφ ε]

end AugmentedFrobenius

end LinearMap

/-! ### 5. Coaugmented coalgebras, cointegrals, and dimension of cointegral spaces -/

namespace Coalgebra

section CointegralsDef

variable {k C : Type*} [CommSemiring k] [AddCommMonoid C] [Module k C] [Coalgebra k C]

/-- A linear functional `φ : Module.Dual k C` is a **right cointegral** relative to a distinguished
element `h : C` when `rightHit x φ = φ x • h` ($x \leftharpoonup \varphi = \varphi(x) h$) for all
`x : C`. -/
def IsRightCointegralFor (h : C) (φ : Module.Dual k C) : Prop :=
  ∀ x : C, rightHit x φ = φ x • h

/-- Definitional unfolding of `PaperLib.Coalgebra.IsRightCointegralFor`. -/
theorem isRightCointegralFor_def (h : C) (φ : Module.Dual k C) :
    IsRightCointegralFor h φ = ∀ x : C, rightHit x φ = φ x • h := by
  rfl

/-- Characterization of `PaperLib.Coalgebra.IsRightCointegralFor`. -/
theorem isRightCointegralFor_iff {h : C} {φ : Module.Dual k C} :
    IsRightCointegralFor h φ ↔ ∀ x : C, rightHit x φ = φ x • h :=
  Iff.rfl

/-- A linear functional `φ : Module.Dual k C` is a **left cointegral** relative to a distinguished
element `h : C` when `leftHit φ x = φ x • h` ($\varphi \rightharpoonup x = \varphi(x) h$) for all
`x : C`. -/
def IsLeftCointegralFor (h : C) (φ : Module.Dual k C) : Prop :=
  ∀ x : C, leftHit φ x = φ x • h

/-- Definitional unfolding of `PaperLib.Coalgebra.IsLeftCointegralFor`. -/
theorem isLeftCointegralFor_def (h : C) (φ : Module.Dual k C) :
    IsLeftCointegralFor h φ = ∀ x : C, leftHit φ x = φ x • h := by
  rfl

/-- Characterization of `PaperLib.Coalgebra.IsLeftCointegralFor`. -/
theorem isLeftCointegralFor_iff {h : C} {φ : Module.Dual k C} :
    IsLeftCointegralFor h φ ↔ ∀ x : C, leftHit φ x = φ x • h :=
  Iff.rfl

/-- Relative to `1 : C`, `PaperLib.Coalgebra.IsRightCointegralFor` coincides with
`TauCeti.IsRightCointegral`. -/
theorem isRightCointegralFor_one_iff [One C] (φ : Module.Dual k C) :
    IsRightCointegralFor (1 : C) φ ↔ TauCeti.IsRightCointegral φ :=
  (TauCeti.isRightCointegral_def φ).symm

/-- Relative to `1 : C`, `PaperLib.Coalgebra.IsLeftCointegralFor` coincides with
`TauCeti.IsLeftCointegral`. -/
theorem isLeftCointegralFor_one_iff [One C] (φ : Module.Dual k C) :
    IsLeftCointegralFor (1 : C) φ ↔ TauCeti.IsLeftCointegral φ :=
  (TauCeti.isLeftCointegral_def φ).symm

variable (k C) in
/-- The `k`-submodule of right cointegrals of `C` relative to `h : C`. -/
def rightCointegralsFor (h : C) : Submodule k (Module.Dual k C) where
  carrier := {φ | IsRightCointegralFor h φ}
  zero_mem' := fun x ↦ by simp
  add_mem' hφ hψ x := by rw [rightHit_add_right, hφ x, hψ x, LinearMap.add_apply, add_smul]
  smul_mem' r φ hφ x := by
    rw [rightHit_smul_right, hφ x, LinearMap.smul_apply, smul_eq_mul, mul_smul]

variable (k C) in
/-- Definitional characterization of `PaperLib.Coalgebra.rightCointegralsFor` via its carrier set.
-/
theorem rightCointegralsFor_def (h : C) :
    (rightCointegralsFor k C h : Set (Module.Dual k C)) = {φ | IsRightCointegralFor h φ} := by
  rfl

@[simp, grind =]
theorem mem_rightCointegralsFor_iff {h : C} {φ : Module.Dual k C} :
    φ ∈ rightCointegralsFor k C h ↔ IsRightCointegralFor h φ :=
  Iff.rfl

variable (k C) in
/-- The `k`-submodule of left cointegrals of `C` relative to `h : C`. -/
def leftCointegralsFor (h : C) : Submodule k (Module.Dual k C) where
  carrier := {φ | IsLeftCointegralFor h φ}
  zero_mem' := fun x ↦ by simp
  add_mem' hφ hψ x := by rw [leftHit_add_left, hφ x, hψ x, LinearMap.add_apply, add_smul]
  smul_mem' r φ hφ x := by
    rw [leftHit_smul_left, hφ x, LinearMap.smul_apply, smul_eq_mul, mul_smul]

variable (k C) in
/-- Definitional characterization of `Coalgebra.leftCointegralsFor` via its carrier set. -/
theorem leftCointegralsFor_def (h : C) :
    (leftCointegralsFor k C h : Set (Module.Dual k C)) = {φ | IsLeftCointegralFor h φ} := by
  rfl

@[simp, grind =]
theorem mem_leftCointegralsFor_iff {h : C} {φ : Module.Dual k C} :
    φ ∈ leftCointegralsFor k C h ↔ IsLeftCointegralFor h φ :=
  Iff.rfl

/-- At `h = 1`, `PaperLib.Coalgebra.rightCointegralsFor` coincides with
`TauCeti.rightCointegrals`. -/
@[simp, grind =]
theorem rightCointegralsFor_one [One C] :
    rightCointegralsFor k C (1 : C) = TauCeti.rightCointegrals k C := by
  ext φ
  simp [isRightCointegralFor_iff, TauCeti.isRightCointegral_def, rightHit_def]

/-- At `h = 1`, `PaperLib.Coalgebra.leftCointegralsFor` coincides with
`TauCeti.leftCointegrals`. -/
@[simp, grind =]
theorem leftCointegralsFor_one [One C] :
    leftCointegralsFor k C (1 : C) = TauCeti.leftCointegrals k C := by
  ext φ
  simp [isLeftCointegralFor_iff, TauCeti.isLeftCointegral_def, leftHit_def]

/-- Rewriting `TauCeti.IsRightCointegral` at `1` in terms of `rightHit`. -/
theorem tauCeti_isRightCointegral_iff_forall_rightHit [One C] (φ : Module.Dual k C) :
    TauCeti.IsRightCointegral φ ↔ ∀ x : C, rightHit x φ = φ x • (1 : C) :=
  TauCeti.isRightCointegral_def φ

/-- Rewriting `TauCeti.IsLeftCointegral` at `1` in terms of `leftHit`. -/
theorem tauCeti_isLeftCointegral_iff_forall_leftHit [One C] (φ : Module.Dual k C) :
    TauCeti.IsLeftCointegral φ ↔ ∀ x : C, leftHit φ x = φ x • (1 : C) :=
  TauCeti.isLeftCointegral_def φ

variable (k C) in
/-- A coalgebra `C` with distinguished element `h` is **counimodular** when its right and left
cointegral submodules relative to `h` coincide. -/
def IsCounimodularFor (h : C) : Prop :=
  rightCointegralsFor k C h = leftCointegralsFor k C h

variable (k C) in
/-- Definitional unfolding of `Coalgebra.IsCounimodularFor`. -/
theorem isCounimodularFor_def (h : C) :
    IsCounimodularFor k C h = (rightCointegralsFor k C h = leftCointegralsFor k C h) := by
  rfl

@[simp, grind =]
theorem isCounimodularFor_iff {h : C} :
    IsCounimodularFor k C h ↔ rightCointegralsFor k C h = leftCointegralsFor k C h :=
  Iff.rfl

/-- Evaluation at a group-like element `h : C` is a `k`-algebra homomorphism (augmentation) on the
convolution dual algebra `TauCeti.ConvolutionDual k C`. -/
def evalGroupLikeAlgHom {h : C} (hh : IsGroupLikeElem k h) :
    TauCeti.ConvolutionDual k C →ₐ[k] k where
  toFun f := f.ofConv h
  map_one' := by simp [hh.counit_eq_one]
  map_mul' f g := by simp [LinearMap.convMul_apply, hh.comul_eq_tmul_self]
  map_zero' := by simp
  map_add' f g := by simp
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one, hh.counit_eq_one]

/-- Definitional characterization of `Coalgebra.evalGroupLikeAlgHom` on elements. -/
theorem evalGroupLikeAlgHom_def {h : C} (hh : IsGroupLikeElem k h)
    (f : TauCeti.ConvolutionDual k C) :
    evalGroupLikeAlgHom hh f = f.ofConv h := by
  rfl

@[simp, grind =]
theorem evalGroupLikeAlgHom_apply {h : C} (hh : IsGroupLikeElem k h)
    (f : TauCeti.ConvolutionDual k C) :
    evalGroupLikeAlgHom hh f = f.ofConv h := by
  rfl

@[simp]
theorem toLinearMap_evalGroupLikeAlgHom {h : C} (hh : IsGroupLikeElem k h) :
    (evalGroupLikeAlgHom hh).toLinearMap = evalConvFunctional (k := k) h := by
  rfl

/-- On a projective `k`-module `C`, right cointegrals relative to a group-like element `h`
correspond to right integrals of `TauCeti.ConvolutionDual k C` for `evalGroupLikeAlgHom hh`. -/
theorem isRightCointegralFor_iff_isRightIntegralFor_evalGroupLike [Module.Projective k C]
    {h : C} (hh : IsGroupLikeElem k h) (φ : Module.Dual k C) :
    IsRightCointegralFor h φ ↔
      Algebra.IsRightIntegralFor (evalGroupLikeAlgHom hh) (WithConv.toConv φ) := by
  rw [isRightCointegralFor_iff, Algebra.isRightIntegralFor_iff]
  refine ⟨fun hφ ψ ↦ ?_, fun hφ x ↦ ?_⟩
  · apply WithConv.ofConv_injective
    ext x
    rw [TauCeti.ConvolutionDual.mul_apply_eq_rTensor, WithConv.ofConv_toConv,
       ← rightHit_def, hφ x]
    simp [mul_comm]
  · apply Module.eval_apply_injective k
    ext ψ
    have heq := congrArg (fun f : TauCeti.ConvolutionDual k C ↦ f.ofConv x) (hφ (WithConv.toConv ψ))
    rw [TauCeti.ConvolutionDual.mul_apply_eq_rTensor, WithConv.ofConv_toConv,
      WithConv.ofConv_toConv, ← rightHit_def] at heq
    simpa [mul_comm] using heq

/-- On a projective `k`-module `C`, left cointegrals relative to a group-like element `h`
correspond to left integrals of `TauCeti.ConvolutionDual k C` for `evalGroupLikeAlgHom hh`. -/
theorem isLeftCointegralFor_iff_isLeftIntegralFor_evalGroupLike [Module.Projective k C]
    {h : C} (hh : IsGroupLikeElem k h) (φ : Module.Dual k C) :
    IsLeftCointegralFor h φ ↔
      Algebra.IsLeftIntegralFor (evalGroupLikeAlgHom hh) (WithConv.toConv φ) := by
  rw [isLeftCointegralFor_iff, Algebra.isLeftIntegralFor_iff]
  refine ⟨fun hφ ψ ↦ ?_, fun hφ x ↦ ?_⟩
  · apply WithConv.ofConv_injective
    ext x
    rw [TauCeti.ConvolutionDual.mul_apply_eq_lTensor, WithConv.ofConv_toConv,
      ← leftHit_def, hφ x]
    simp [mul_comm]
  · apply Module.eval_apply_injective k
    ext ψ
    have heq := congrArg (fun f : TauCeti.ConvolutionDual k C ↦ f.ofConv x) (hφ (WithConv.toConv ψ))
    rw [TauCeti.ConvolutionDual.mul_apply_eq_lTensor, WithConv.ofConv_toConv,
      WithConv.ofConv_toConv, ← leftHit_def] at heq
    simpa [mul_comm] using heq

/-- Linear equivalence between `rightCointegralsFor k C h` and
`Algebra.rightIntegralsFor (evalGroupLikeAlgHom hh)` over a projective coalgebra. -/
noncomputable def rightCointegralsForEquivRightIntegralsFor [Module.Projective k C]
    {h : C} (hh : IsGroupLikeElem k h) :
    rightCointegralsFor k C h ≃ₗ[k] Algebra.rightIntegralsFor (evalGroupLikeAlgHom hh) :=
  (WithConv.linearEquiv k (Module.Dual k C)).symm.ofSubmodules
    (rightCointegralsFor k C h) (Algebra.rightIntegralsFor (evalGroupLikeAlgHom hh)) <| by
      ext ψ
      rw [Submodule.mem_map_equiv]
      simpa using isRightCointegralFor_iff_isRightIntegralFor_evalGroupLike hh ψ.ofConv

/-- Linear equivalence between `leftCointegralsFor k C h` and
`Algebra.leftIntegralsFor (evalGroupLikeAlgHom hh)` over a projective coalgebra. -/
noncomputable def leftCointegralsForEquivLeftIntegralsFor [Module.Projective k C]
    {h : C} (hh : IsGroupLikeElem k h) :
    leftCointegralsFor k C h ≃ₗ[k] Algebra.leftIntegralsFor (evalGroupLikeAlgHom hh) :=
  (WithConv.linearEquiv k (Module.Dual k C)).symm.ofSubmodules
    (leftCointegralsFor k C h) (Algebra.leftIntegralsFor (evalGroupLikeAlgHom hh)) <| by
      ext ψ
      rw [Submodule.mem_map_equiv]
      simpa using isLeftCointegralFor_iff_isLeftIntegralFor_evalGroupLike hh ψ.ofConv

end CointegralsDef

section CointegralsFiniteDimensional

variable {k C : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
  [FiniteDimensional k C]

/-- **One-dimensionality of right cointegrals.** For any finite-dimensional Frobenius coalgebra
`(C, t)` over a field `k` equipped with a group-like element `h`, the space of right cointegrals
`rightCointegralsFor k C h` has dimension `1`. -/
theorem IsFrobeniusCointegralElem.finrank_rightCointegralsFor_eq_one {t h : C}
    (ht : IsFrobeniusCointegralElem k t) (hh : IsGroupLikeElem k h) :
    Module.finrank k (rightCointegralsFor k C h) = 1 := by
  have hFrob := isFrobeniusCointegralElem_iff_isFrobeniusFunctional_eval.mp ht
  rw [(rightCointegralsForEquivRightIntegralsFor hh).finrank_eq]
  exact PaperLib.LinearMap.IsFrobeniusFunctional.finrank_rightIntegralsFor_eq_one hFrob
    (evalGroupLikeAlgHom hh)

/-- **One-dimensionality of left cointegrals.** For any finite-dimensional Frobenius coalgebra
`(C, t)` over a field `k` equipped with a group-like element `h`, the space of left cointegrals
`leftCointegralsFor k C h` has dimension `1`. -/
theorem IsFrobeniusCointegralElem.finrank_leftCointegralsFor_eq_one {t h : C}
    (ht : IsFrobeniusCointegralElem k t) (hh : IsGroupLikeElem k h) :
    Module.finrank k (leftCointegralsFor k C h) = 1 := by
  have hFrob := isFrobeniusCointegralElem_iff_isFrobeniusFunctional_eval.mp ht
  rw [(leftCointegralsForEquivLeftIntegralsFor hh).finrank_eq]
  exact PaperLib.LinearMap.IsFrobeniusFunctional.finrank_leftIntegralsFor_eq_one hFrob
    (evalGroupLikeAlgHom hh)

/-- Any nonzero right cointegral `φ` relative to a group-like element `h` of a finite-dimensional
Frobenius coalgebra `(C, t)` spans `rightCointegralsFor k C h`. -/
theorem IsFrobeniusCointegralElem.rightCointegralsFor_eq_span_of_ne_zero {t h : C}
    (ht : IsFrobeniusCointegralElem k t) (hh : IsGroupLikeElem k h) {φ : Module.Dual k C}
    (hφ : IsRightCointegralFor h φ) (hφ0 : φ ≠ 0) :
    rightCointegralsFor k C h = Submodule.span k {φ} := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hφ) ?_
  rw [finrank_span_singleton hφ0, ht.finrank_rightCointegralsFor_eq_one hh]

/-- Any nonzero left cointegral `φ` relative to a group-like element `h` of a finite-dimensional
Frobenius coalgebra `(C, t)` spans `leftCointegralsFor k C h`. -/
theorem IsFrobeniusCointegralElem.leftCointegralsFor_eq_span_of_ne_zero {t h : C}
    (ht : IsFrobeniusCointegralElem k t) (hh : IsGroupLikeElem k h) {φ : Module.Dual k C}
    (hφ : IsLeftCointegralFor h φ) (hφ0 : φ ≠ 0) :
    leftCointegralsFor k C h = Submodule.span k {φ} := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hφ) ?_
  rw [finrank_span_singleton hφ0, ht.finrank_leftCointegralsFor_eq_one hh]

end CointegralsFiniteDimensional

/-! ### 6. Concrete positive and negative benchmark witnesses on `ℚ × ℚ` -/

section RatProdWitness

/-- Explicit diagonal group-like coproduct formula on `ℚ × ℚ`:
`Δ (x, y) = x • ((1, 0) ⊗ₜ (1, 0)) + y • ((0, 1) ⊗ₜ (0, 1))`. -/
private theorem comul_prod_rat (x y : ℚ) :
    Coalgebra.comul (R := ℚ) ((x, y) : ℚ × ℚ) =
      x • (((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ)) +
        y • (((0, 1) : ℚ × ℚ) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ)) := by
  simp [Prod.comul_apply, ← _root_.TensorProduct.tmul_smul]

/-- Explicit evaluation of `Coalgebra.rightHit` on the diagonal group-like coalgebra `ℚ × ℚ`. -/
theorem rightHit_prod_rat (x y : ℚ) (f : Module.Dual ℚ (ℚ × ℚ)) :
    rightHit ((x, y) : ℚ × ℚ) f = (x * f (1, 0), y * f (0, 1)) := by
  rw [rightHit_def, comul_prod_rat]
  simp only [map_add, map_smul, LinearMap.rTensor_tmul, _root_.TensorProduct.lid_tmul]
  ext <;> simp [mul_comm]

/-- The first idempotent basis vector `(1, 0)` is group-like in `ℚ × ℚ`. -/
theorem isGroupLikeElem_inl_one_prod_rat : IsGroupLikeElem ℚ ((1, 0) : ℚ × ℚ) where
  counit_eq_one := by simp
  comul_eq_tmul_self := by simp

/-- The second idempotent basis vector `(0, 1)` is group-like in `ℚ × ℚ`. -/
theorem isGroupLikeElem_inr_one_prod_rat : IsGroupLikeElem ℚ ((0, 1) : ℚ × ℚ) where
  counit_eq_one := by simp
  comul_eq_tmul_self := by simp

/-- **Positive witness**: `(1, 1)` is a Frobenius cointegral element of the two-dimensional
diagonal group-like coalgebra `ℚ × ℚ`. -/
theorem isFrobeniusCointegralElem_one_prod_rat :
    IsFrobeniusCointegralElem ℚ ((1, 1) : ℚ × ℚ) := by
  rw [isFrobeniusCointegralElem_iff_forall]
  rintro ⟨u, v⟩
  refine ⟨u • LinearMap.fst ℚ ℚ ℚ + v • LinearMap.snd ℚ ℚ ℚ, ?_⟩
  rw [rightHit_prod_rat]
  ext <;> simp

/-- **Negative witness**: the nonzero group-like element `(1, 0)` is *not* a Frobenius cointegral
element of `ℚ × ℚ`, since `rightHit (1, 0) f` always has second coordinate `0`. -/
theorem not_isFrobeniusCointegralElem_inl_one_prod_rat :
    ¬ IsFrobeniusCointegralElem ℚ ((1, 0) : ℚ × ℚ) := by
  rw [isFrobeniusCointegralElem_iff_forall]
  intro h
  obtain ⟨f, hf⟩ := h (0, 1)
  rw [rightHit_prod_rat, zero_mul] at hf
  exact zero_ne_one (congrArg Prod.snd hf)

/-- Concrete calculation of the right cointegral line of `ℚ × ℚ` relative to the group-like
element `(1, 0)`: it is spanned by the first projection `LinearMap.fst ℚ ℚ ℚ`. -/
theorem rightCointegralsFor_inl_one_prod_rat :
    rightCointegralsFor ℚ (ℚ × ℚ) (1, 0) = Submodule.span ℚ {LinearMap.fst ℚ ℚ ℚ} := by
  refine isFrobeniusCointegralElem_one_prod_rat.rightCointegralsFor_eq_span_of_ne_zero
    isGroupLikeElem_inl_one_prod_rat ?_ ?_
  · rw [isRightCointegralFor_iff]
    rintro ⟨x, y⟩
    rw [rightHit_prod_rat]
    ext <;> simp
  · intro h0
    have : LinearMap.fst ℚ ℚ ℚ (1, 0) = 0 := by simpa using DFunLike.congr_fun h0 (1, 0)
    exact one_ne_zero this

end RatProdWitness

end Coalgebra

end PaperLib
