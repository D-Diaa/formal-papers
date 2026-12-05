module

public import PaperLib.Algebra.HopfAlgebra.DrinfeldTwist
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Skew-Paired Drinfeld Doubles of Hopf Algebras

Over a commutative ring $k$, given two $k$-Hopf algebras $A$ and $H$ equipped with a skew
bialgebra pairing $\tau : H \to_k A \to_k k$ (`Bialgebra.IsSkewPairing τ`), this module
constructs the skew-paired Drinfeld double $A \bowtie_\tau H$ (`HopfAlgebra.SkewDrinfeldDouble`)
with underlying coalgebra $A \otimes_k H$, multiplication
$$(a \bowtie h)(b \bowtie g) =
  \sum_{(b),(h)} \tau(h_{(1)}, b_{(1)})\,\tau(h_{(3)}, S_A(b_{(3)}))\,
  (a b_{(2)} \bowtie h_{(2)} g),$$
canonical injective bialgebra inclusions $\iota_A : A \to_{\mathrm{bialg}} A \bowtie_\tau H$ and
$\iota_H : H \to_{\mathrm{bialg}} A \bowtie_\tau H$, and the Hopf algebra structure with antipode
$$S(a \bowtie h) = (1_A \bowtie S_H(h))(S_A(a) \bowtie 1_H).$$

## Main declarations

- `HopfAlgebra.SkewDrinfeldDouble`, `HopfAlgebra.SkewDrinfeldDouble.toTensorLinearEquiv`,
  `HopfAlgebra.SkewDrinfeldDouble.double`, `HopfAlgebra.SkewDrinfeldDouble.double_mul_double`.
- `HopfAlgebra.SkewDrinfeldDouble.instRing`, `HopfAlgebra.SkewDrinfeldDouble.instAlgebra`,
  `HopfAlgebra.SkewDrinfeldDouble.instCoalgebra`, `HopfAlgebra.SkewDrinfeldDouble.instBialgebra`,
  `HopfAlgebra.SkewDrinfeldDouble.instHopfAlgebra`.
- `HopfAlgebra.SkewDrinfeldDouble.antipode_double`,
  `HopfAlgebra.SkewDrinfeldDouble.includeLeftBialgHom`,
  `HopfAlgebra.SkewDrinfeldDouble.includeRightBialgHom`,
  `HopfAlgebra.SkewDrinfeldDouble.injective_includeLeft`,
  `HopfAlgebra.SkewDrinfeldDouble.injective_includeRight`.
- `HopfAlgebra.SkewDrinfeldDouble.zmodTwo_witness`: non-vacuity witness on
  $\mathbb{Q}[\mathbb{Z}/2\mathbb{Z}]$ with a nontrivial skew pairing $\tau(g, g) = -1$.
-/

public section

open scoped Coalgebra TensorProduct

universe u v w

namespace HopfAlgebra

/-- The **skew-paired Drinfeld double** $A \bowtie_\tau H$ of two $k$-Hopf algebras $A, H$
relative to a skew bialgebra pairing $\tau : H \to_k A \to_k k$, realized on $A \otimes_k H$. -/
structure SkewDrinfeldDouble (k : Type u) (A : Type v) (H : Type w) [CommRing k]
    [Ring A] [HopfAlgebra k A] [Ring H] [HopfAlgebra k H]
    (τ : H →ₗ[k] A →ₗ[k] k) (hτ : Bialgebra.IsSkewPairing τ) : Type (max v w) where
  /-- Wraps a tensor in `A ⊗[k] H` into `SkewDrinfeldDouble`. -/
  ofTensor ::
  /-- Unwraps `SkewDrinfeldDouble` to `A ⊗[k] H`. -/
  toTensor : A ⊗[k] H

namespace SkewDrinfeldDouble

section LinearAPI

variable {k : Type u} {A : Type v} {H : Type w} [CommRing k]
  [Ring A] [HopfAlgebra k A] [Ring H] [HopfAlgebra k H]
  {τ : H →ₗ[k] A →ₗ[k] k} {hτ : Bialgebra.IsSkewPairing τ}

/-- Extensionality for `SkewDrinfeldDouble` via `toTensor`. -/
@[ext] theorem ext {x y : SkewDrinfeldDouble k A H τ hτ} (h : x.toTensor = y.toTensor) :
    x = y := by
  cases x; cases y; congr

private lemma toTensor_injective :
    Function.Injective (toTensor : SkewDrinfeldDouble k A H τ hτ → A ⊗[k] H) :=
  fun _ _ h ↦ ext h

/-- Injectivity equivalence for `toTensor`. -/
@[simp, grind =] theorem toTensor_inj {x y : SkewDrinfeldDouble k A H τ hτ} :
    x.toTensor = y.toTensor ↔ x = y :=
  toTensor_injective.eq_iff

/-- Additive commutative group structure on `SkewDrinfeldDouble`. -/
instance instAddCommGroup : AddCommGroup (SkewDrinfeldDouble k A H τ hτ) where
  zero := ofTensor 0
  add x y := ofTensor (x.toTensor + y.toTensor)
  neg x := ofTensor (-x.toTensor)
  sub x y := ofTensor (x.toTensor - y.toTensor)
  nsmul n x := ofTensor (n • x.toTensor)
  zsmul z x := ofTensor (z • x.toTensor)
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ n x := ext (succ_nsmul x.toTensor n)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.toTensor)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.toTensor)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)

/-- Module structure on `SkewDrinfeldDouble`. -/
instance instModule : Module k (SkewDrinfeldDouble k A H τ hτ) where
  smul r x := ofTensor (r • x.toTensor)
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

/-- Unwrapping `0 : SkewDrinfeldDouble k A H τ hτ` gives `0 : A ⊗[k] H`. -/
@[simp, grind =] theorem toTensor_zero :
    (0 : SkewDrinfeldDouble k A H τ hτ).toTensor = 0 := (rfl)

/-- `toTensor` preserves addition. -/
@[simp, grind =] theorem toTensor_add (x y : SkewDrinfeldDouble k A H τ hτ) :
    (x + y).toTensor = x.toTensor + y.toTensor := (rfl)

/-- `toTensor` preserves negation. -/
@[simp, grind =] theorem toTensor_neg (x : SkewDrinfeldDouble k A H τ hτ) :
    (-x).toTensor = -x.toTensor := (rfl)

/-- `toTensor` preserves `k`-scalar multiplication. -/
@[simp, grind =] theorem toTensor_smul (r : k) (x : SkewDrinfeldDouble k A H τ hτ) :
    (r • x).toTensor = r • x.toTensor := (rfl)

variable (k A H τ hτ) in
/-- Canonical `k`-linear equivalence `SkewDrinfeldDouble k A H τ hτ ≃ₗ[k] A ⊗[k] H`. -/
def toTensorLinearEquiv : SkewDrinfeldDouble k A H τ hτ ≃ₗ[k] A ⊗[k] H where
  toFun := toTensor
  invFun := ofTensor
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Applying `toTensorLinearEquiv` equals `.toTensor`. -/
@[simp, grind =] theorem toTensorLinearEquiv_apply (x : SkewDrinfeldDouble k A H τ hτ) :
    toTensorLinearEquiv k A H τ hτ x = x.toTensor := (rfl)

/-- Applying `(toTensorLinearEquiv ...).symm` equals `ofTensor`. -/
@[simp, grind =] theorem toTensorLinearEquiv_symm_apply (x : A ⊗[k] H) :
    (toTensorLinearEquiv k A H τ hτ).symm x = ofTensor x := (rfl)

variable (k τ hτ) in
/-- Pure tensor element $a \bowtie h \in A \bowtie_\tau H$ corresponding to $a \otimes_k h$. -/
def double (a : A) (h : H) : SkewDrinfeldDouble k A H τ hτ := ofTensor (a ⊗ₜ[k] h)

/-- Definitional unfolding of `SkewDrinfeldDouble.double`. -/
theorem double_def (a : A) (h : H) :
    double k τ hτ a h = ofTensor (a ⊗ₜ[k] h) := (rfl)

/-- Unwrapping `double k τ hτ a h` gives `a ⊗ₜ[k] h`. -/
@[simp, grind =] theorem toTensor_double (a : A) (h : H) :
    (double k τ hτ a h).toTensor = a ⊗ₜ[k] h := (rfl)

/-- Pure-tensor and additive induction principle on `SkewDrinfeldDouble`. -/
@[elab_as_elim] theorem inductionOn {motive : SkewDrinfeldDouble k A H τ hτ → Prop}
    (z : SkewDrinfeldDouble k A H τ hτ)
    (hdouble : ∀ (a : A) (h : H), motive (double k τ hτ a h))
    (hadd : ∀ x y, motive x → motive y → motive (x + y)) : motive z := by
  rcases z with ⟨t⟩
  induction t using _root_.TensorProduct.inductionOn with
  | tmul a h => exact hdouble a h
  | add x y hx hy => exact hadd (ofTensor x) (ofTensor y) hx hy

/-- Two $k$-linear maps out of `SkewDrinfeldDouble` agree iff they agree on `double k τ hτ a g`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module k M]
    {F G : SkewDrinfeldDouble k A H τ hτ →ₗ[k] M}
    (h : ∀ (a : A) (g : H), F (double k τ hτ a g) = G (double k τ hτ a g)) : F = G :=
  LinearMap.ext fun z ↦ inductionOn z h fun _ _ hx hy ↦ by rw [map_add, map_add, hx, hy]

/-- Additivity of `double` in its right argument. -/
@[simp, grind =] theorem double_add (a : A) (h₁ h₂ : H) :
    double k τ hτ a (h₁ + h₂) = double k τ hτ a h₁ + double k τ hτ a h₂ := by
  ext; rw [toTensor_double, toTensor_add, toTensor_double, toTensor_double,
    _root_.TensorProduct.tmul_add]

/-- Additivity of `double` in its left argument. -/
@[simp, grind =] theorem add_double (a₁ a₂ : A) (h : H) :
    double k τ hτ (a₁ + a₂) h = double k τ hτ a₁ h + double k τ hτ a₂ h := by
  ext; rw [toTensor_double, toTensor_add, toTensor_double, toTensor_double,
    _root_.TensorProduct.add_tmul]

/-- `double` vanishes when its left argument is `0`. -/
@[simp, grind =] theorem zero_double (h : H) : double k τ hτ (0 : A) h = 0 := by
  ext; rw [toTensor_double, toTensor_zero, _root_.TensorProduct.zero_tmul]

/-- `double` vanishes when its right argument is `0`. -/
@[simp, grind =] theorem double_zero (a : A) : double k τ hτ a (0 : H) = 0 := by
  ext; rw [toTensor_double, toTensor_zero, _root_.TensorProduct.tmul_zero]

/-- Scalar multiplication pulls into the left argument of `double`. -/
@[simp, grind =] theorem smul_double (c : k) (a : A) (h : H) :
    c • double k τ hτ a h = double k τ hτ (c • a) h := by
  ext; rw [toTensor_smul, toTensor_double, toTensor_double, _root_.TensorProduct.smul_tmul']

/-- Scalar multiplication transfers from the right argument to the left argument of `double`. -/
@[simp, grind =] theorem double_smul (a : A) (c : k) (h : H) :
    double k τ hτ a (c • h) = double k τ hτ (c • a) h := by
  ext; rw [toTensor_double, toTensor_double, _root_.TensorProduct.tmul_smul,
    _root_.TensorProduct.smul_tmul']

/-- Negation pulls into the left argument of `double`. -/
@[simp, grind =] theorem neg_double (a : A) (h : H) :
    -double k τ hτ a h = double k τ hτ (-a) h := by
  ext; rw [toTensor_neg, toTensor_double, toTensor_double, _root_.TensorProduct.neg_tmul]

/-- Negation transfers from the right argument to the left argument of `double`. -/
@[simp, grind =] theorem double_neg (a : A) (h : H) :
    double k τ hτ a (-h) = double k τ hτ (-a) h := by
  ext; rw [toTensor_double, toTensor_double, _root_.TensorProduct.tmul_neg,
    _root_.TensorProduct.neg_tmul]

/-- Finite sums distribute in the left argument of `double`. -/
theorem sum_double {ι : Type*} (s : Finset ι) (f : ι → A) (h : H) :
    double k τ hτ (∑ i ∈ s, f i) h = ∑ i ∈ s, double k τ hτ (f i) h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, add_double, ih, Finset.sum_insert hi]

/-- Finite sums distribute in the right argument of `double`. -/
theorem double_sum {ι : Type*} (a : A) (s : Finset ι) (f : ι → H) :
    double k τ hτ a (∑ i ∈ s, f i) = ∑ i ∈ s, double k τ hτ a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, double_add, ih, Finset.sum_insert hi]

end LinearAPI

section RingAndAlgebra

variable {k : Type u} {A : Type v} {H : Type w} [CommRing k]
  [Ring A] [HopfAlgebra k A] [Ring H] [HopfAlgebra k H]
  {τ : H →ₗ[k] A →ₗ[k] k} {hτ : Bialgebra.IsSkewPairing τ}

private noncomputable def mulLR (a : A) (g : H) : A ⊗[k] H →ₗ[k] A ⊗[k] H :=
  _root_.TensorProduct.map (LinearMap.mul k A a) ((LinearMap.mul k H).flip g)

@[simp] private lemma mulLR_tmul (a b : A) (h g : H) :
    mulLR a g (b ⊗ₜ[k] h) = (a * b) ⊗ₜ[k] (h * g) :=
  rfl

private lemma mulLR_add_left (a₁ a₂ : A) (g : H) :
    mulLR (k := k) (a₁ + a₂) g = mulLR (k := k) a₁ g + mulLR (k := k) a₂ g := by
  ext b h; simp [add_mul, _root_.TensorProduct.add_tmul]

private lemma mulLR_smul_left (r : k) (a : A) (g : H) :
    mulLR (k := k) (r • a) g = r • mulLR (k := k) a g := by
  ext b h; simp [_root_.TensorProduct.smul_tmul']

private lemma mulLR_add_right (a : A) (g₁ g₂ : H) :
    mulLR (k := k) a (g₁ + g₂) = mulLR (k := k) a g₁ + mulLR (k := k) a g₂ := by
  ext b h; simp [mul_add, _root_.TensorProduct.tmul_add]

private lemma mulLR_smul_right (a : A) (r : k) (g : H) :
    mulLR (k := k) a (r • g) = r • mulLR (k := k) a g := by
  ext b h; simp [Algebra.mul_smul_comm, _root_.TensorProduct.tmul_smul]

/-- Bilinear multiplication on `SkewDrinfeldDouble` as a $k$-linear map. -/
noncomputable def mulLinearMap :
    SkewDrinfeldDouble k A H τ hτ →ₗ[k]
      SkewDrinfeldDouble k A H τ hτ →ₗ[k] SkewDrinfeldDouble k A H τ hτ :=
  (_root_.TensorProduct.lift <| LinearMap.mk₂ k
      (fun a h ↦ (_root_.TensorProduct.lift <| LinearMap.mk₂ k
        (fun b g ↦ ofTensor (mulLR a g (drinfeldTwistMap k τ h b)))
        (fun _ _ _ ↦ by simp only [map_add]; rfl)
        (fun _ _ _ ↦ by simp only [map_smul]; rfl)
        (fun _ _ _ ↦ by simp only [mulLR_add_right, LinearMap.add_apply]; rfl)
        (fun _ _ _ ↦ by simp only [mulLR_smul_right, LinearMap.smul_apply]; rfl)) ∘ₗ
        (toTensorLinearEquiv k A H τ hτ).toLinearMap)
      (fun _ _ h ↦ linearMap_ext fun b g ↦ by simp [mulLR_add_left]; rfl)
      (fun r a h ↦ linearMap_ext fun b g ↦ by simp [mulLR_smul_left]; rfl)
      (fun a h₁ h₂ ↦ linearMap_ext fun b g ↦ by simp [map_add]; rfl)
      (fun r a h ↦ linearMap_ext fun b g ↦ by simp [map_smul]; rfl)) ∘ₗ
    (toTensorLinearEquiv k A H τ hτ).toLinearMap

/-- Multiplicative identity `double k τ hτ 1 1` on `SkewDrinfeldDouble`. -/
instance instOne : One (SkewDrinfeldDouble k A H τ hτ) := ⟨double k τ hτ 1 1⟩

/-- Definitional unfolding of `1 : SkewDrinfeldDouble k A H τ hτ`. -/
theorem one_def : (1 : SkewDrinfeldDouble k A H τ hτ) = double k τ hτ 1 1 := (rfl)

/-- Drinfeld double multiplication on `SkewDrinfeldDouble`. -/
noncomputable instance instMul : Mul (SkewDrinfeldDouble k A H τ hτ) := ⟨fun x y ↦ mulLinearMap x y⟩

/-- Evaluation of `x * y` via `SkewDrinfeldDouble.mulLinearMap`. -/
theorem mulLinearMap_apply (x y : SkewDrinfeldDouble k A H τ hτ) :
    x * y = mulLinearMap x y :=
  rfl

private lemma double_mul_double_aux (a b : A) (h g : H) :
    double k τ hτ a h * double k τ hτ b g =
      ofTensor (_root_.TensorProduct.map (LinearMap.mul k A a) ((LinearMap.mul k H).flip g)
        (drinfeldTwistMap k τ h b)) := by
  rw [mulLinearMap_apply]
  rfl

/-- Multiplication of two pure double tensors `double k τ hτ a h * double k τ hτ b g`. -/
@[simp, grind =] theorem double_mul_double (a b : A) (h g : H) :
    double k τ hτ a h * double k τ hτ b g =
      ofTensor (_root_.TensorProduct.map (LinearMap.mul k A a) ((LinearMap.mul k H).flip g)
        (drinfeldTwistMap k τ h b)) :=
  double_mul_double_aux a b h g

/-- Left multiplication by `double k τ hτ a 1` multiplies on the left in `A`. -/
@[grind =] theorem double_mul_left_one (a b : A) (g : H) :
    double k τ hτ a 1 * double k τ hτ b g = double k τ hτ (a * b) g := by
  rw [double_mul_double, drinfeldTwistMap_one_left hτ]
  simp [double_def]

/-- Right multiplication by `double k τ hτ 1 g` multiplies on the right in `H`. -/
@[grind =] theorem double_mul_right_one (a : A) (h g : H) :
    double k τ hτ a h * double k τ hτ 1 g = double k τ hτ a (h * g) := by
  rw [double_mul_double, drinfeldTwistMap_one_right hτ]
  simp [double_def]

/-- Factorization of a pure double tensor: `a ⋈ h = (a ⋈ 1)(1 ⋈ h)`. -/
theorem double_eq_left_mul_right (a : A) (h : H) :
    double k τ hτ a h = double k τ hτ a 1 * double k τ hτ 1 h := by
  rw [double_mul_left_one, mul_one]

private noncomputable def assocLHS (τ : H →ₗ[k] A →ₗ[k] k) (a : A) (f : H) :
    (A ⊗[k] H) →ₗ[k] (A ⊗[k] H) →ₗ[k] A ⊗[k] H :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ k
    (fun x y ↦ (mulLR (a * x) f).comp (drinfeldTwistLeftStep k τ y))
    (fun x₁ x₂ y ↦ LinearMap.ext fun z ↦ by
      simp [mul_add, mulLR_add_left])
    (fun r x y ↦ LinearMap.ext fun z ↦ by
      simp [Algebra.mul_smul_comm, mulLR_smul_left])
    (fun x y₁ y₂ ↦ LinearMap.ext fun z ↦ by
      simp [map_add])
    (fun r x y ↦ LinearMap.ext fun z ↦ by
      simp [map_smul])

@[simp] private lemma assocLHS_tmul (τ : H →ₗ[k] A →ₗ[k] k) (a : A) (f : H)
    (x w : A) (y z : H) :
    assocLHS τ a f (x ⊗ₜ[k] y) (w ⊗ₜ[k] z) =
      mulLR (a * x) f (((LinearMap.mul k H).flip z).lTensor A (drinfeldTwistMap k τ y w)) := by
  change (mulLR (a * x) f) (drinfeldTwistLeftStep k τ y (w ⊗ₜ[k] z)) = _
  rw [drinfeldTwistLeftStep_tmul]

private noncomputable def assocRHS (τ : H →ₗ[k] A →ₗ[k] k) (a : A) (f : H) :
    (A ⊗[k] H) →ₗ[k] (A ⊗[k] H) →ₗ[k] A ⊗[k] H :=
  LinearMap.flip <| _root_.TensorProduct.lift <| LinearMap.mk₂ k
    (fun w z ↦ (mulLR a (z * f)).comp ((drinfeldTwistRightStep k τ).flip w))
    (fun w₁ w₂ z ↦ LinearMap.ext fun u ↦ by
      simp [map_add])
    (fun r w z ↦ LinearMap.ext fun u ↦ by
      simp [map_smul])
    (fun w z₁ z₂ ↦ LinearMap.ext fun u ↦ by
      simp [add_mul, mulLR_add_right])
    (fun w r z ↦ LinearMap.ext fun u ↦ by
      simp [Algebra.smul_mul_assoc, mulLR_smul_right])

@[simp] private lemma assocRHS_tmul (τ : H →ₗ[k] A →ₗ[k] k) (a : A) (f : H)
    (x w : A) (y z : H) :
    assocRHS τ a f (x ⊗ₜ[k] y) (w ⊗ₜ[k] z) =
      mulLR a (z * f) ((LinearMap.mul k A x).rTensor H (drinfeldTwistMap k τ y w)) := by
  change (mulLR a (z * f)) (drinfeldTwistRightStep k τ (x ⊗ₜ[k] y) w) = _
  rw [drinfeldTwistRightStep_tmul]

private lemma assocLHS_eq_assocRHS (τ : H →ₗ[k] A →ₗ[k] k) (a : A) (f : H) :
    assocLHS τ a f = assocRHS τ a f := by
  refine _root_.TensorProduct.ext' fun x y ↦ _root_.TensorProduct.ext' fun w z ↦ ?_
  rw [assocLHS_tmul, assocRHS_tmul]
  induction drinfeldTwistMap k τ y w using _root_.TensorProduct.inductionOn with
  | tmul p q =>
    simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, mulLR_tmul, LinearMap.flip_apply,
      LinearMap.mul_apply', mul_assoc]
  | add _ _ hx hy => simp only [map_add, hx, hy]

/-- Associativity of multiplication on pure double tensors. -/
theorem double_mul_assoc (a b c : A) (h g f : H) :
    (double k τ hτ a h * double k τ hτ b g) * double k τ hτ c f =
      double k τ hτ a h * (double k τ hτ b g * double k τ hτ c f) := by
  have hL :
      ((double k τ hτ a h * double k τ hτ b g) * double k τ hτ c f).toTensor =
        assocLHS τ a f (drinfeldTwistMap k τ h b) (drinfeldTwistMap k τ g c) := by
    rw [double_mul_double a b h g]
    have hstep (u : A ⊗[k] H) :
        (ofTensor (mulLR a g u) * double k τ hτ c f).toTensor =
          assocLHS τ a f u (drinfeldTwistMap k τ g c) := by
      induction u using _root_.TensorProduct.inductionOn with
      | tmul x y =>
        change (double k τ hτ (a * x) (y * g) * double k τ hτ c f).toTensor = _
        rw [double_mul_double]
        change mulLR (a * x) f (drinfeldTwistMap k τ (y * g) c) =
          assocLHS τ a f (x ⊗ₜ[k] y) (drinfeldTwistMap k τ g c)
        rw [drinfeldTwistMap_mul_left hτ y g c]
        induction drinfeldTwistMap k τ g c using _root_.TensorProduct.inductionOn with
        | tmul w z =>
          simp only [drinfeldTwistLeftStep_tmul, assocLHS_tmul]
        | add _ _ hx hy => simp only [map_add, hx, hy]
      | add u₁ u₂ hu₁ hu₂ =>
        have hof : (ofTensor (mulLR a g (u₁ + u₂)) : SkewDrinfeldDouble k A H τ hτ) =
            (ofTensor (mulLR a g u₁) : SkewDrinfeldDouble k A H τ hτ) +
              (ofTensor (mulLR a g u₂) : SkewDrinfeldDouble k A H τ hτ) := by
          rw [map_add]; rfl
        rw [hof, mulLinearMap_apply, map_add, LinearMap.add_apply, ← mulLinearMap_apply,
          ← mulLinearMap_apply, toTensor_add, hu₁, hu₂, map_add, LinearMap.add_apply]
    exact hstep (drinfeldTwistMap k τ h b)
  have hR :
      (double k τ hτ a h * (double k τ hτ b g * double k τ hτ c f)).toTensor =
        assocRHS τ a f (drinfeldTwistMap k τ h b) (drinfeldTwistMap k τ g c) := by
    rw [double_mul_double b c g f]
    have hstep (v : A ⊗[k] H) :
        (double k τ hτ a h * ofTensor (mulLR b f v)).toTensor =
          assocRHS τ a f (drinfeldTwistMap k τ h b) v := by
      induction v using _root_.TensorProduct.inductionOn with
      | tmul w z =>
        change (double k τ hτ a h * double k τ hτ (b * w) (z * f)).toTensor = _
        rw [double_mul_double]
        change mulLR a (z * f) (drinfeldTwistMap k τ h (b * w)) =
          assocRHS τ a f (drinfeldTwistMap k τ h b) (w ⊗ₜ[k] z)
        rw [drinfeldTwistMap_mul_right hτ h b w]
        induction drinfeldTwistMap k τ h b using _root_.TensorProduct.inductionOn with
        | tmul x y =>
          simp only [drinfeldTwistRightStep_tmul, assocRHS_tmul]
        | add _ _ hx hy =>
          simp only [map_add, LinearMap.add_apply, hx, hy]
      | add v₁ v₂ hv₁ hv₂ =>
        have hof : (ofTensor (mulLR b f (v₁ + v₂)) : SkewDrinfeldDouble k A H τ hτ) =
            (ofTensor (mulLR b f v₁) : SkewDrinfeldDouble k A H τ hτ) +
              (ofTensor (mulLR b f v₂) : SkewDrinfeldDouble k A H τ hτ) := by
          rw [map_add]; rfl
        rw [hof, mulLinearMap_apply, map_add, ← mulLinearMap_apply, ← mulLinearMap_apply,
          toTensor_add, hv₁, hv₂, map_add]
    exact hstep (drinfeldTwistMap k τ g c)
  exact ext (hL.trans ((congrArg (fun F ↦ F (drinfeldTwistMap k τ h b)
    (drinfeldTwistMap k τ g c)) (assocLHS_eq_assocRHS τ a f)).trans hR.symm))

/-- Associative unital ring structure on `SkewDrinfeldDouble`. -/
noncomputable instance instRing : Ring (SkewDrinfeldDouble k A H τ hτ) where
  __ := instAddCommGroup
  one := 1
  mul := (· * ·)
  left_distrib x y z := by
    rw [mulLinearMap_apply, map_add, ← mulLinearMap_apply, ← mulLinearMap_apply]
  right_distrib x y z := by
    rw [mulLinearMap_apply, map_add, LinearMap.add_apply, ← mulLinearMap_apply,
      ← mulLinearMap_apply]
  zero_mul x := by rw [mulLinearMap_apply, map_zero, LinearMap.zero_apply]
  mul_zero x := by rw [mulLinearMap_apply, map_zero]
  mul_assoc x y z := by
    have hld (u v w : SkewDrinfeldDouble k A H τ hτ) : u * (v + w) = u * v + u * w := by
      rw [mulLinearMap_apply, map_add, ← mulLinearMap_apply, ← mulLinearMap_apply]
    have hrd (u v w : SkewDrinfeldDouble k A H τ hτ) : (u + v) * w = u * w + v * w := by
      rw [mulLinearMap_apply, map_add, LinearMap.add_apply, ← mulLinearMap_apply,
        ← mulLinearMap_apply]
    induction x using inductionOn with
    | hdouble a h =>
      induction y using inductionOn with
      | hdouble b g =>
        induction z using inductionOn with
        | hdouble c f => exact double_mul_assoc a b c h g f
        | hadd z₁ z₂ hz₁ hz₂ => rw [hld, hld, hz₁, hz₂, hld]
      | hadd y₁ y₂ hy₁ hy₂ => rw [hld, hrd, hrd, hy₁, hy₂, hld]
    | hadd x₁ x₂ hx₁ hx₂ => rw [hrd, hrd, hx₁, hx₂, hrd]
  one_mul x := by
    have hld (u v w : SkewDrinfeldDouble k A H τ hτ) : u * (v + w) = u * v + u * w := by
      rw [mulLinearMap_apply, map_add, ← mulLinearMap_apply, ← mulLinearMap_apply]
    induction x using inductionOn with
    | hdouble a h => rw [one_def, double_mul_left_one, one_mul]
    | hadd x₁ x₂ hx₁ hx₂ => rw [hld, hx₁, hx₂]
  mul_one x := by
    have hrd (u v w : SkewDrinfeldDouble k A H τ hτ) : (u + v) * w = u * w + v * w := by
      rw [mulLinearMap_apply, map_add, LinearMap.add_apply, ← mulLinearMap_apply,
        ← mulLinearMap_apply]
    induction x using inductionOn with
    | hdouble a h => rw [one_def, double_mul_right_one, mul_one]
    | hadd x₁ x₂ hx₁ hx₂ => rw [hrd, hx₁, hx₂]

/-- Unital $k$-algebra structure on `SkewDrinfeldDouble`. -/
noncomputable instance instAlgebra : Algebra k (SkewDrinfeldDouble k A H τ hτ) :=
  Algebra.ofModule
    (fun r x y ↦ by rw [mulLinearMap_apply, map_smul, LinearMap.smul_apply, ← mulLinearMap_apply])
    (fun r x y ↦ by rw [mulLinearMap_apply, map_smul, ← mulLinearMap_apply])

/-- Evaluation of `algebraMap k (SkewDrinfeldDouble k A H τ hτ)`. -/
@[simp, grind =] theorem algebraMap_apply (r : k) :
    algebraMap k (SkewDrinfeldDouble k A H τ hτ) r =
      double k τ hτ (algebraMap k A r) 1 := by
  rw [Algebra.algebraMap_eq_smul_one, one_def, smul_double, Algebra.algebraMap_eq_smul_one]

end RingAndAlgebra

section CoalgebraAndBialgebra

variable {k : Type u} {A : Type v} {H : Type w} [CommRing k]
  [Ring A] [HopfAlgebra k A] [Ring H] [HopfAlgebra k H]
  {τ : H →ₗ[k] A →ₗ[k] k} {hτ : Bialgebra.IsSkewPairing τ}

/-- Tensor-product coalgebra operations transported to `SkewDrinfeldDouble`. -/
noncomputable instance instCoalgebraStruct :
    CoalgebraStruct k (SkewDrinfeldDouble k A H τ hτ) where
  comul :=
    _root_.TensorProduct.map (toTensorLinearEquiv k A H τ hτ).symm.toLinearMap
        (toTensorLinearEquiv k A H τ hτ).symm.toLinearMap ∘ₗ
      Coalgebra.comul (R := k) (A := A ⊗[k] H) ∘ₗ
      (toTensorLinearEquiv k A H τ hτ).toLinearMap
  counit :=
    Coalgebra.counit (R := k) (A := A ⊗[k] H) ∘ₗ (toTensorLinearEquiv k A H τ hτ).toLinearMap

private lemma toTensor_comul_aux (z : SkewDrinfeldDouble k A H τ hτ) :
    _root_.TensorProduct.map (toTensorLinearEquiv k A H τ hτ).toLinearMap
        (toTensorLinearEquiv k A H τ hτ).toLinearMap (Coalgebra.comul (R := k) z) =
      Coalgebra.comul (R := k) z.toTensor := by
  change (_root_.TensorProduct.map (toTensorLinearEquiv k A H τ hτ).toLinearMap
      (toTensorLinearEquiv k A H τ hτ).toLinearMap ∘ₗ
    _root_.TensorProduct.map (toTensorLinearEquiv k A H τ hτ).symm.toLinearMap
      (toTensorLinearEquiv k A H τ hτ).symm.toLinearMap)
    (Coalgebra.comul (R := k) z.toTensor) = Coalgebra.comul (R := k) z.toTensor
  rw [← _root_.TensorProduct.map_comp]
  have hid : (toTensorLinearEquiv k A H τ hτ).toLinearMap ∘ₗ
      (toTensorLinearEquiv k A H τ hτ).symm.toLinearMap = LinearMap.id :=
    LinearMap.ext fun _ ↦ rfl
  rw [hid, _root_.TensorProduct.map_id, LinearMap.id_apply]

/-- Compatibility of `Coalgebra.comul` with `toTensor`. -/
theorem toTensor_comul (z : SkewDrinfeldDouble k A H τ hτ) :
    _root_.TensorProduct.map (toTensorLinearEquiv k A H τ hτ).toLinearMap
        (toTensorLinearEquiv k A H τ hτ).toLinearMap (Coalgebra.comul (R := k) z) =
      Coalgebra.comul (R := k) z.toTensor :=
  toTensor_comul_aux z

private lemma counit_double_aux (a : A) (h : H) :
    Coalgebra.counit (R := k) (double k τ hτ a h) =
      Coalgebra.counit (R := k) a * Coalgebra.counit (R := k) h := by
  change Coalgebra.counit (R := k) (a ⊗ₜ[k] h) = _
  simp [_root_.TensorProduct.counit_tmul, smul_eq_mul, mul_comm]

/-- Evaluation of `Coalgebra.counit` on a pure double tensor `double k τ hτ a h`. -/
@[simp, grind =] theorem counit_double (a : A) (h : H) :
    Coalgebra.counit (R := k) (double k τ hτ a h) =
      Coalgebra.counit (R := k) a * Coalgebra.counit (R := k) h :=
  counit_double_aux a h

/-- Expanding `Coalgebra.comul` on `double k τ hτ a h` along coproduct representations `ra` and
`rh`. -/
theorem comul_double_repr {ι₁ ι₂ : Type*} {a : A} {h : H}
    (ra : Coalgebra.Repr k a ι₁) (rh : Coalgebra.Repr k h ι₂) :
    Coalgebra.comul (R := k) (double k τ hτ a h) =
      ∑ i ∈ ra.index, ∑ j ∈ rh.index,
        double k τ hτ (ra.left i) (rh.left j) ⊗ₜ[k]
          double k τ hτ (ra.right i) (rh.right j) := by
  change _root_.TensorProduct.map (toTensorLinearEquiv k A H τ hτ).symm.toLinearMap
      (toTensorLinearEquiv k A H τ hτ).symm.toLinearMap
      (Coalgebra.comul (R := k) (a ⊗ₜ[k] h)) = _
  rw [_root_.TensorProduct.comul_tmul, ← ra.eq, ← rh.eq, _root_.TensorProduct.sum_tmul,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.TensorProduct.tmul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [_root_.TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul, double_def]

private lemma toTensor_tensor_injective :
    Function.Injective (_root_.TensorProduct.map
      (toTensorLinearEquiv k A H τ hτ).toLinearMap
      (toTensorLinearEquiv k A H τ hτ).toLinearMap) :=
  (_root_.TensorProduct.congr (toTensorLinearEquiv k A H τ hτ)
    (toTensorLinearEquiv k A H τ hτ)).injective

/-- Coassociative counital $k$-coalgebra structure on `SkewDrinfeldDouble`. -/
noncomputable instance instCoalgebra : Coalgebra k (SkewDrinfeldDouble k A H τ hτ) where
  coassoc := by
    let E := toTensorLinearEquiv k A H τ hτ
    refine LinearMap.ext fun x ↦
      (_root_.TensorProduct.congr E (_root_.TensorProduct.congr E E)).injective ?_
    change _root_.TensorProduct.map E.toLinearMap
        (_root_.TensorProduct.map E.toLinearMap E.toLinearMap)
        (_root_.TensorProduct.assoc k _ _ _ ((Coalgebra.comul (R := k)).rTensor _
          (Coalgebra.comul (R := k) x))) =
      _root_.TensorProduct.map E.toLinearMap
        (_root_.TensorProduct.map E.toLinearMap E.toLinearMap)
        ((Coalgebra.comul (R := k)).lTensor _ (Coalgebra.comul (R := k) x))
    have hL :
        _root_.TensorProduct.map E.toLinearMap
            (_root_.TensorProduct.map E.toLinearMap E.toLinearMap)
            (_root_.TensorProduct.assoc k _ _ _
              ((Coalgebra.comul (R := k)).rTensor _ (Coalgebra.comul (R := k) x))) =
          _root_.TensorProduct.assoc k (A ⊗[k] H) (A ⊗[k] H) (A ⊗[k] H)
            ((Coalgebra.comul (R := k)).rTensor (A ⊗[k] H)
              (Coalgebra.comul (R := k) x.toTensor)) := by
      rw [← toTensor_comul x]
      induction Coalgebra.comul (R := k) x using _root_.TensorProduct.inductionOn with
      | tmul u v =>
        rw [_root_.TensorProduct.map_tmul, LinearMap.rTensor_tmul]
        change (_root_.TensorProduct.map E.toLinearMap
            (_root_.TensorProduct.map E.toLinearMap E.toLinearMap))
            ((_root_.TensorProduct.assoc k _ _ _) (Coalgebra.comul u ⊗ₜ[k] v)) =
          (_root_.TensorProduct.assoc k (A ⊗[k] H) (A ⊗[k] H) (A ⊗[k] H))
            (Coalgebra.comul u.toTensor ⊗ₜ[k] E v)
        rw [← toTensor_comul u]
        induction Coalgebra.comul (R := k) u using _root_.TensorProduct.inductionOn with
        | tmul u₁ u₂ =>
          simp only [_root_.TensorProduct.map_tmul, _root_.TensorProduct.assoc_tmul]
          rfl
        | add _ _ hx hy =>
          simp only [_root_.TensorProduct.add_tmul, map_add, hx, hy]
      | add _ _ hx hy => simp only [map_add, hx, hy]
    have hR :
        _root_.TensorProduct.map E.toLinearMap
            (_root_.TensorProduct.map E.toLinearMap E.toLinearMap)
            ((Coalgebra.comul (R := k)).lTensor _ (Coalgebra.comul (R := k) x)) =
          (Coalgebra.comul (R := k)).lTensor (A ⊗[k] H) (Coalgebra.comul (R := k) x.toTensor) := by
      rw [← toTensor_comul x]
      induction Coalgebra.comul (R := k) x using _root_.TensorProduct.inductionOn with
      | tmul u v =>
        rw [LinearMap.lTensor_tmul, _root_.TensorProduct.map_tmul, _root_.TensorProduct.map_tmul,
          LinearMap.lTensor_tmul, toTensor_comul v]
        rfl
      | add _ _ hx hy => simp only [map_add, hx, hy]
    exact hL.trans ((LinearMap.congr_fun (Coalgebra.coassoc (R := k) (A := A ⊗[k] H))
      x.toTensor).trans hR.symm)
  rTensor_counit_comp_comul := by
    let E := toTensorLinearEquiv k A H τ hτ
    refine LinearMap.ext fun x ↦
      (_root_.TensorProduct.congr (LinearEquiv.refl k k) E).injective ?_
    change _root_.TensorProduct.map LinearMap.id E.toLinearMap
        ((Coalgebra.counit (R := k)).rTensor _ (Coalgebra.comul (R := k) x)) =
      _root_.TensorProduct.map LinearMap.id E.toLinearMap
        ((_root_.TensorProduct.lid k _).symm x)
    have hL :
        _root_.TensorProduct.map LinearMap.id E.toLinearMap
            ((Coalgebra.counit (R := k)).rTensor _ (Coalgebra.comul (R := k) x)) =
          (Coalgebra.counit (R := k)).rTensor (A ⊗[k] H) (Coalgebra.comul (R := k) x.toTensor) := by
      rw [← toTensor_comul x]
      induction Coalgebra.comul (R := k) x using _root_.TensorProduct.inductionOn with
      | tmul u v =>
        simp only [LinearMap.rTensor_tmul, _root_.TensorProduct.map_tmul, LinearMap.id_apply]
        rfl
      | add _ _ hx hy => simp [map_add, hx, hy]
    rw [hL, Coalgebra.rTensor_counit_comul]
    simp [E]
  lTensor_counit_comp_comul := by
    let E := toTensorLinearEquiv k A H τ hτ
    refine LinearMap.ext fun x ↦
      (_root_.TensorProduct.congr E (LinearEquiv.refl k k)).injective ?_
    change _root_.TensorProduct.map E.toLinearMap LinearMap.id
        ((Coalgebra.counit (R := k)).lTensor _ (Coalgebra.comul (R := k) x)) =
      _root_.TensorProduct.map E.toLinearMap LinearMap.id
        ((_root_.TensorProduct.rid k _).symm x)
    have hL :
        _root_.TensorProduct.map E.toLinearMap LinearMap.id
            ((Coalgebra.counit (R := k)).lTensor _ (Coalgebra.comul (R := k) x)) =
          (Coalgebra.counit (R := k)).lTensor (A ⊗[k] H) (Coalgebra.comul (R := k) x.toTensor) := by
      rw [← toTensor_comul x]
      induction Coalgebra.comul (R := k) x using _root_.TensorProduct.inductionOn with
      | tmul u v =>
        simp only [LinearMap.lTensor_tmul, _root_.TensorProduct.map_tmul, LinearMap.id_apply]
        rfl
      | add _ _ hx hy => simp [map_add, hx, hy]
    rw [hL, Coalgebra.lTensor_counit_comul]
    simp [E]

private noncomputable def mulLR2 :
    (A ⊗[k] A) →ₗ[k] (H ⊗[k] H) →ₗ[k]
      ((A ⊗[k] H) ⊗[k] (A ⊗[k] H)) →ₗ[k] (A ⊗[k] H) ⊗[k] (A ⊗[k] H) :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ k
    (fun a₁ a₂ ↦ _root_.TensorProduct.lift <| LinearMap.mk₂ k
      (fun g₁ g₂ ↦ _root_.TensorProduct.map (mulLR a₁ g₁) (mulLR a₂ g₂))
      (fun _ _ _ ↦ by rw [mulLR_add_right, _root_.TensorProduct.map_add_left])
      (fun _ _ _ ↦ by rw [mulLR_smul_right, _root_.TensorProduct.map_smul_left])
      (fun _ _ _ ↦ by rw [mulLR_add_right, _root_.TensorProduct.map_add_right])
      (fun _ _ _ ↦ by rw [mulLR_smul_right, _root_.TensorProduct.map_smul_right]))
    (fun _ _ _ ↦ LinearMap.ext fun g ↦
      _root_.TensorProduct.inductionOn g
        (fun _ _ ↦ by simp [mulLR_add_left, _root_.TensorProduct.map_add_left])
        (fun _ _ hx hy ↦ by simp [map_add, hx, hy]))
    (fun _ _ _ ↦ LinearMap.ext fun g ↦
      _root_.TensorProduct.inductionOn g
        (fun _ _ ↦ by simp [mulLR_smul_left, _root_.TensorProduct.map_smul_left])
        (fun _ _ hx hy ↦ by simp [hx, hy]))
    (fun _ _ _ ↦ LinearMap.ext fun g ↦
      _root_.TensorProduct.inductionOn g
        (fun _ _ ↦ by simp [mulLR_add_left, _root_.TensorProduct.map_add_right])
        (fun _ _ hx hy ↦ by simp [map_add, hx, hy]))
    (fun _ _ _ ↦ LinearMap.ext fun g ↦
      _root_.TensorProduct.inductionOn g
        (fun _ _ ↦ by simp [mulLR_smul_left, _root_.TensorProduct.map_smul_right])
        (fun _ _ hx hy ↦ by simp [hx, hy]))

@[simp] private lemma mulLR2_tmul (a₁ a₂ : A) (g₁ g₂ : H) (u₁ u₂ : A ⊗[k] H) :
    mulLR2 (a₁ ⊗ₜ[k] a₂) (g₁ ⊗ₜ[k] g₂) (u₁ ⊗ₜ[k] u₂) =
      mulLR a₁ g₁ u₁ ⊗ₜ[k] mulLR a₂ g₂ u₂ := by
  simp [mulLR2]

private lemma comul_mulLR (a : A) (g : H) (u : A ⊗[k] H) :
    Coalgebra.comul (R := k) (mulLR a g u) =
      mulLR2 (Coalgebra.comul (R := k) a) (Coalgebra.comul (R := k) g)
        (Coalgebra.comul (R := k) u) := by
  induction u using _root_.TensorProduct.inductionOn with
  | tmul p q =>
    simp only [mulLR_tmul, _root_.TensorProduct.comul_tmul, Bialgebra.comul_mul]
    induction Coalgebra.comul (R := k) a using _root_.TensorProduct.inductionOn with
    | tmul a₁ a₂ =>
      induction Coalgebra.comul (R := k) g using _root_.TensorProduct.inductionOn with
      | tmul g₁ g₂ =>
        induction Coalgebra.comul (R := k) p using _root_.TensorProduct.inductionOn with
        | tmul p₁ p₂ =>
          induction Coalgebra.comul (R := k) q using _root_.TensorProduct.inductionOn with
          | tmul q₁ q₂ =>
            simp only [Algebra.TensorProduct.tmul_mul_tmul,
              _root_.TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
              mulLR2_tmul, mulLR_tmul]
          | add _ _ hx hy =>
            simp only [_root_.TensorProduct.tmul_add, add_mul, map_add, hx, hy]
        | add _ _ hx hy =>
          simp only [_root_.TensorProduct.add_tmul, mul_add, map_add, hx, hy]
      | add _ _ hx hy =>
        simp only [_root_.TensorProduct.tmul_add, mul_add, map_add, LinearMap.add_apply, hx, hy]
    | add _ _ hx hy =>
      simp only [_root_.TensorProduct.add_tmul, add_mul, map_add, LinearMap.add_apply, hx, hy]
  | add _ _ hx hy => simp only [map_add, hx, hy]

private lemma counit_mulLR (a : A) (g : H) (u : A ⊗[k] H) :
    Coalgebra.counit (R := k) (mulLR a g u) =
      Coalgebra.counit (R := k) a * Coalgebra.counit (R := k) g *
        Coalgebra.counit (R := k) u := by
  induction u using _root_.TensorProduct.inductionOn with
  | tmul p q =>
    simp only [mulLR_tmul, _root_.TensorProduct.counit_tmul, smul_eq_mul, Bialgebra.counit_mul]
    ring
  | add _ _ hx hy => simp only [map_add, mul_add, hx, hy]

/-- Counit multiplicativity on pure double tensors. -/
theorem counit_double_mul_double (a b : A) (h g : H) :
    Coalgebra.counit (R := k) (double k τ hτ a h * double k τ hτ b g) =
      Coalgebra.counit (R := k) (double k τ hτ a h) *
        Coalgebra.counit (R := k) (double k τ hτ b g) := by
  rw [double_mul_double]
  change Coalgebra.counit (R := k) (mulLR a g (drinfeldTwistMap k τ h b)) = _
  rw [counit_mulLR, counit_drinfeldTwistMap hτ, counit_double, counit_double]
  ring

/-- Comultiplicativity of multiplication on pure double tensors. -/
theorem comul_double_mul_double (a b : A) (h g : H) :
    Coalgebra.comul (R := k) (double k τ hτ a h * double k τ hτ b g) =
      Coalgebra.comul (R := k) (double k τ hτ a h) *
        Coalgebra.comul (R := k) (double k τ hτ b g) := by
  refine toTensor_tensor_injective ?_
  rw [toTensor_comul, double_mul_double]
  change Coalgebra.comul (R := k) (mulLR a g (drinfeldTwistMap k τ h b)) = _
  rw [comul_mulLR, comul_drinfeldTwistMap hτ]
  have ha := (ℛ k a).eq
  have hh := (ℛ k h).eq
  have hb := (ℛ k b).eq
  have hg := (ℛ k g).eq
  have htw : drinfeldTwistTensorMap k τ (Coalgebra.comul (R := k) h)
        (Coalgebra.comul (R := k) b) =
      ∑ ib ∈ (ℛ k b).index, ∑ jh ∈ (ℛ k h).index,
        drinfeldTwistMap k τ ((ℛ k h).left jh) ((ℛ k b).left ib) ⊗ₜ[k]
          drinfeldTwistMap k τ ((ℛ k h).right jh) ((ℛ k b).right ib) := by
    rw [← hh, ← hb]
    simp only [map_sum, LinearMap.sum_apply, drinfeldTwistTensorMap_tmul]
  have hRHS : mulLR2 (Coalgebra.comul (R := k) a) (Coalgebra.comul (R := k) g)
        (drinfeldTwistTensorMap k τ (Coalgebra.comul (R := k) h)
          (Coalgebra.comul (R := k) b)) =
      ∑ ib ∈ (ℛ k b).index, ∑ jh ∈ (ℛ k h).index, ∑ jg ∈ (ℛ k g).index,
        ∑ ia ∈ (ℛ k a).index,
          mulLR ((ℛ k a).left ia) ((ℛ k g).left jg)
            (drinfeldTwistMap k τ ((ℛ k h).left jh) ((ℛ k b).left ib)) ⊗ₜ[k]
          mulLR ((ℛ k a).right ia) ((ℛ k g).right jg)
            (drinfeldTwistMap k τ ((ℛ k h).right jh) ((ℛ k b).right ib)) := by
    rw [← ha, ← hg, htw]
    simp only [map_sum, LinearMap.sum_apply, mulLR2_tmul]
  have hLHS :
      _root_.TensorProduct.map (toTensorLinearEquiv k A H τ hτ).toLinearMap
          (toTensorLinearEquiv k A H τ hτ).toLinearMap
          (Coalgebra.comul (R := k) (double k τ hτ a h) *
            Coalgebra.comul (R := k) (double k τ hτ b g)) =
        ∑ ia ∈ (ℛ k a).index, ∑ ib ∈ (ℛ k b).index, ∑ jh ∈ (ℛ k h).index,
          ∑ jg ∈ (ℛ k g).index,
            mulLR ((ℛ k a).left ia) ((ℛ k g).left jg)
              (drinfeldTwistMap k τ ((ℛ k h).left jh) ((ℛ k b).left ib)) ⊗ₜ[k]
            mulLR ((ℛ k a).right ia) ((ℛ k g).right jg)
              (drinfeldTwistMap k τ ((ℛ k h).right jh) ((ℛ k b).right ib)) := by
    rw [comul_double_repr (ℛ k a) (ℛ k h), comul_double_repr (ℛ k b) (ℛ k g),
      Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum, Algebra.TensorProduct.tmul_mul_tmul]
    refine Finset.sum_congr rfl fun ia _ ↦ Finset.sum_congr rfl fun ib _ ↦
      Finset.sum_congr rfl fun jh _ ↦ Finset.sum_congr rfl fun jg _ ↦ ?_
    change (double k τ hτ _ _ * double k τ hτ _ _).toTensor ⊗ₜ[k]
        (double k τ hτ _ _ * double k τ hτ _ _).toTensor = _
    rw [double_mul_double, double_mul_double]
    rfl
  rw [hLHS, hRHS]
  rw [Finset.sum_comm (s := (ℛ k a).index) (t := (ℛ k b).index)]
  exact Finset.sum_congr rfl fun ib _ ↦ by
    rw [Finset.sum_comm (s := (ℛ k a).index) (t := (ℛ k h).index)]
    exact Finset.sum_congr rfl fun jh _ ↦ Finset.sum_comm

/-- Bialgebra structure on `SkewDrinfeldDouble`. -/
noncomputable instance instBialgebra : Bialgebra k (SkewDrinfeldDouble k A H τ hτ) :=
  Bialgebra.mk' k (SkewDrinfeldDouble k A H τ hτ)
    (by rw [one_def, counit_double, Bialgebra.counit_one, Bialgebra.counit_one, mul_one])
    (by
      intro x y
      induction x using inductionOn with
      | hdouble a h =>
        induction y using inductionOn with
        | hdouble b g => exact counit_double_mul_double a b h g
        | hadd y₁ y₂ hy₁ hy₂ => simp only [mul_add, map_add, hy₁, hy₂]
      | hadd x₁ x₂ hx₁ hx₂ => simp only [add_mul, map_add, hx₁, hx₂])
    ((_root_.TensorProduct.congr (toTensorLinearEquiv k A H τ hτ)
        (toTensorLinearEquiv k A H τ hτ)).injective (by
      change _root_.TensorProduct.map (toTensorLinearEquiv k A H τ hτ).toLinearMap
          (toTensorLinearEquiv k A H τ hτ).toLinearMap (Coalgebra.comul (R := k) 1) =
        _root_.TensorProduct.map (toTensorLinearEquiv k A H τ hτ).toLinearMap
          (toTensorLinearEquiv k A H τ hτ).toLinearMap (1 ⊗ₜ[k] 1)
      rw [toTensor_comul, one_def, toTensor_double, ← Algebra.TensorProduct.one_def,
        Bialgebra.comul_one, Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def]
      rfl))
    (by
      intro x y
      induction x using inductionOn with
      | hdouble a h =>
        induction y using inductionOn with
        | hdouble b g => exact comul_double_mul_double a b h g
        | hadd y₁ y₂ hy₁ hy₂ => simp only [mul_add, map_add, hy₁, hy₂]
      | hadd x₁ x₂ hx₁ hx₂ => simp only [add_mul, map_add, hx₁, hx₂])

end CoalgebraAndBialgebra

section InclusionsAndHopf

variable {k : Type u} {A : Type v} {H : Type w} [CommRing k]
  [Ring A] [HopfAlgebra k A] [Ring H] [HopfAlgebra k H]
  {τ : H →ₗ[k] A →ₗ[k] k} {hτ : Bialgebra.IsSkewPairing τ}

private lemma includeLeft_map_one_aux :
    double k τ hτ (1 : A) (1 : H) = 1 :=
  one_def.symm

private lemma includeLeft_map_comul_aux (a : A) :
    _root_.TensorProduct.map
        ({ toFun := fun a ↦ double k τ hτ a 1
           map_add' := fun a₁ a₂ ↦ add_double a₁ a₂ 1
           map_smul' := fun r a ↦ by simp [smul_double] } :
          A →ₗ[k] SkewDrinfeldDouble k A H τ hτ)
        ({ toFun := fun a ↦ double k τ hτ a 1
           map_add' := fun a₁ a₂ ↦ add_double a₁ a₂ 1
           map_smul' := fun r a ↦ by simp [smul_double] } :
          A →ₗ[k] SkewDrinfeldDouble k A H τ hτ)
        (Coalgebra.comul (R := k) a) =
      Coalgebra.comul (R := k) (double k τ hτ a 1) := by
  rw [comul_double_repr (ℛ k a) ⟨{()}, fun _ ↦ 1, fun _ ↦ 1, by
    simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]⟩]
  simp only [Finset.sum_singleton, ← (ℛ k a).eq, map_sum, _root_.TensorProduct.map_tmul]
  rfl

variable (k τ hτ) in
/-- Canonical left bialgebra inclusion $\iota_A : A \to_{\mathrm{bialg}} A \bowtie_\tau H$
sending $a \mapsto a \bowtie 1_H$. -/
noncomputable def includeLeftBialgHom : A →ₐc[k] SkewDrinfeldDouble k A H τ hτ where
  toFun a := double k τ hτ a 1
  map_add' a₁ a₂ := add_double a₁ a₂ 1
  map_smul' r a := by simp [smul_double]
  counit_comp := LinearMap.ext fun a ↦ by simp [counit_double, Bialgebra.counit_one]
  map_comp_comul := LinearMap.ext includeLeft_map_comul_aux
  map_one' := includeLeft_map_one_aux
  map_mul' a b := (double_mul_left_one a b 1).symm

private lemma includeLeftBialgHom_apply_aux (a : A) :
    includeLeftBialgHom k τ hτ a = double k τ hτ a 1 :=
  rfl

/-- Evaluation of `includeLeftBialgHom` on `a : A`. -/
@[simp, grind =] theorem includeLeftBialgHom_apply (a : A) :
    includeLeftBialgHom k τ hτ a = double k τ hτ a 1 :=
  includeLeftBialgHom_apply_aux a

private lemma includeRight_map_comul_aux (h : H) :
    _root_.TensorProduct.map
        ({ toFun := fun h ↦ double k τ hτ 1 h
           map_add' := fun h₁ h₂ ↦ double_add 1 h₁ h₂
           map_smul' := fun r h ↦ by simp [double_smul, smul_double] } :
          H →ₗ[k] SkewDrinfeldDouble k A H τ hτ)
        ({ toFun := fun h ↦ double k τ hτ 1 h
           map_add' := fun h₁ h₂ ↦ double_add 1 h₁ h₂
           map_smul' := fun r h ↦ by simp [double_smul, smul_double] } :
          H →ₗ[k] SkewDrinfeldDouble k A H τ hτ)
        (Coalgebra.comul (R := k) h) =
      Coalgebra.comul (R := k) (double k τ hτ 1 h) := by
  rw [comul_double_repr ⟨{()}, fun _ ↦ 1, fun _ ↦ 1, by
    simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]⟩ (ℛ k h)]
  simp only [Finset.sum_singleton, ← (ℛ k h).eq, map_sum, _root_.TensorProduct.map_tmul]
  rfl

variable (k τ hτ) in
/-- Canonical right bialgebra inclusion $\iota_H : H \to_{\mathrm{bialg}} A \bowtie_\tau H$
sending $h \mapsto 1_A \bowtie h$. -/
noncomputable def includeRightBialgHom : H →ₐc[k] SkewDrinfeldDouble k A H τ hτ where
  toFun h := double k τ hτ 1 h
  map_add' h₁ h₂ := double_add 1 h₁ h₂
  map_smul' r h := by simp [double_smul, smul_double]
  counit_comp := LinearMap.ext fun h ↦ by simp [counit_double, Bialgebra.counit_one]
  map_comp_comul := LinearMap.ext includeRight_map_comul_aux
  map_one' := includeLeft_map_one_aux
  map_mul' h g := (double_mul_right_one 1 h g).symm

private lemma includeRightBialgHom_apply_aux (h : H) :
    includeRightBialgHom k τ hτ h = double k τ hτ 1 h :=
  rfl

/-- Evaluation of `includeRightBialgHom` on `h : H`. -/
@[simp, grind =] theorem includeRightBialgHom_apply (h : H) :
    includeRightBialgHom k τ hτ h = double k τ hτ 1 h :=
  includeRightBialgHom_apply_aux h

/-- Left counit retraction `a ⋈ h ↦ ε_H(h) • a` proving injectivity of `includeLeftBialgHom`. -/
theorem injective_includeLeft :
    Function.Injective (includeLeftBialgHom k τ hτ) := by
  let ret : SkewDrinfeldDouble k A H τ hτ →ₗ[k] A :=
    (_root_.TensorProduct.rid k A).toLinearMap ∘ₗ
      (Coalgebra.counit (R := k) (A := H)).lTensor A ∘ₗ
      (toTensorLinearEquiv k A H τ hτ).toLinearMap
  have hret (a : A) : ret (includeLeftBialgHom k τ hτ a) = a := by
    simp [ret, includeLeftBialgHom_apply, Bialgebra.counit_one]
  exact Function.HasLeftInverse.injective ⟨ret, hret⟩

/-- Right counit retraction `a ⋈ h ↦ ε_A(a) • h` proving injectivity of `includeRightBialgHom`. -/
theorem injective_includeRight :
    Function.Injective (includeRightBialgHom k τ hτ) := by
  let ret : SkewDrinfeldDouble k A H τ hτ →ₗ[k] H :=
    (_root_.TensorProduct.lid k H).toLinearMap ∘ₗ
      (Coalgebra.counit (R := k) (A := A)).rTensor H ∘ₗ
      (toTensorLinearEquiv k A H τ hτ).toLinearMap
  have hret (h : H) : ret (includeRightBialgHom k τ hτ h) = h := by
    simp [ret, includeRightBialgHom_apply, Bialgebra.counit_one]
  exact Function.HasLeftInverse.injective ⟨ret, hret⟩

/-- Antipode on `SkewDrinfeldDouble` as a $k$-linear map. -/
noncomputable def antipodeLinearMap :
    SkewDrinfeldDouble k A H τ hτ →ₗ[k] SkewDrinfeldDouble k A H τ hτ :=
  (_root_.TensorProduct.lift <| LinearMap.mk₂ k
    (fun a h ↦
      includeRightBialgHom k τ hτ (HopfAlgebra.antipode k h) *
        includeLeftBialgHom k τ hτ (HopfAlgebra.antipode k a))
    (fun _ _ _ ↦ by simp only [map_add, mul_add])
    (fun _ _ _ ↦ by simp only [map_smul, Algebra.mul_smul_comm])
    (fun _ _ _ ↦ by simp only [map_add, add_mul])
    (fun _ _ _ ↦ by simp only [map_smul, Algebra.smul_mul_assoc])) ∘ₗ
    (toTensorLinearEquiv k A H τ hτ).toLinearMap

private lemma antipodeLinearMap_double_aux (a : A) (h : H) :
    antipodeLinearMap (double k τ hτ a h) =
      includeRightBialgHom k τ hτ (HopfAlgebra.antipode k h) *
        includeLeftBialgHom k τ hτ (HopfAlgebra.antipode k a) :=
  rfl

/-- Evaluation of `SkewDrinfeldDouble.antipodeLinearMap` on a pure double tensor. -/
theorem antipodeLinearMap_double (a : A) (h : H) :
    antipodeLinearMap (double k τ hτ a h) =
      includeRightBialgHom k τ hτ (HopfAlgebra.antipode k h) *
        includeLeftBialgHom k τ hτ (HopfAlgebra.antipode k a) :=
  antipodeLinearMap_double_aux a h

/-- Hopf algebra structure on `SkewDrinfeldDouble` with antipode
$S(a \bowtie h) = (1_A \bowtie S_H(h))(S_A(a) \bowtie 1_H)$. -/
noncomputable instance instHopfAlgebra : HopfAlgebra k (SkewDrinfeldDouble k A H τ hτ) :=
  HopfAlgebra.ofConvInverse antipodeLinearMap
    (WithConv.ext <| linearMap_ext fun a h ↦ by
      let ra := ℛ k a
      let rh := ℛ k h
      let rah : Coalgebra.Repr k (double k τ hτ a h) ((A × A) × (H × H)) :=
        { index := ra.index ×ˢ rh.index
          left := fun p ↦ double k τ hτ (ra.left p.1) (rh.left p.2)
          right := fun p ↦ double k τ hτ (ra.right p.1) (rh.right p.2)
          eq := by rw [comul_double_repr ra rh, Finset.sum_product] }
      rw [rah.convMul_apply, LinearMap.convOne_apply, Finset.sum_product, Finset.sum_comm]
      have hinner : ∀ j ∈ rh.index,
          (∑ i ∈ ra.index,
            (WithConv.toConv antipodeLinearMap) (double k τ hτ (ra.left i) (rh.left j)) *
              (WithConv.toConv (LinearMap.id :
                SkewDrinfeldDouble k A H τ hτ →ₗ[k] _))
                (double k τ hτ (ra.right i) (rh.right j))) =
            includeRightBialgHom k τ hτ (HopfAlgebra.antipode k (rh.left j)) *
              includeLeftBialgHom k τ hτ
                (∑ i ∈ ra.index, HopfAlgebra.antipode k (ra.left i) * ra.right i) *
              includeRightBialgHom k τ hτ (rh.right j) := fun j _ ↦ by
        have hterm (i : _) :
            (WithConv.toConv antipodeLinearMap) (double k τ hτ (ra.left i) (rh.left j)) *
              (WithConv.toConv (LinearMap.id :
                SkewDrinfeldDouble k A H τ hτ →ₗ[k] _))
                (double k τ hτ (ra.right i) (rh.right j)) =
            includeRightBialgHom k τ hτ (HopfAlgebra.antipode k (rh.left j)) *
              includeLeftBialgHom k τ hτ (HopfAlgebra.antipode k (ra.left i) * ra.right i) *
              includeRightBialgHom k τ hτ (rh.right j) := by
          change antipodeLinearMap (double k τ hτ (ra.left i) (rh.left j)) *
              double k τ hτ (ra.right i) (rh.right j) = _
          rw [antipodeLinearMap_double, double_eq_left_mul_right (ra.right i) (rh.right j),
            ← includeLeftBialgHom_apply, ← includeRightBialgHom_apply, map_mul]
          simp only [mul_assoc]
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i, map_sum, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_congr rfl hinner]
      have ha_eps := HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit ra
      have hh_eps := HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit rh
      simp_rw [ha_eps, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
        mul_smul_comm, smul_mul_assoc, mul_one, ← map_mul]
      rw [← Finset.smul_sum, ← map_sum, hh_eps, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
        smul_smul, counit_double, one_def])
    (WithConv.ext <| linearMap_ext fun a h ↦ by
      let ra := ℛ k a
      let rh := ℛ k h
      let rah : Coalgebra.Repr k (double k τ hτ a h) ((A × A) × (H × H)) :=
        { index := ra.index ×ˢ rh.index
          left := fun p ↦ double k τ hτ (ra.left p.1) (rh.left p.2)
          right := fun p ↦ double k τ hτ (ra.right p.1) (rh.right p.2)
          eq := by rw [comul_double_repr ra rh, Finset.sum_product] }
      rw [rah.convMul_apply, LinearMap.convOne_apply, Finset.sum_product]
      have hinner : ∀ i ∈ ra.index,
          (∑ j ∈ rh.index,
            (WithConv.toConv (LinearMap.id :
                SkewDrinfeldDouble k A H τ hτ →ₗ[k] _))
                (double k τ hτ (ra.left i) (rh.left j)) *
              (WithConv.toConv antipodeLinearMap)
                (double k τ hτ (ra.right i) (rh.right j))) =
            includeLeftBialgHom k τ hτ (ra.left i) *
              includeRightBialgHom k τ hτ
                (∑ j ∈ rh.index, rh.left j * HopfAlgebra.antipode k (rh.right j)) *
              includeLeftBialgHom k τ hτ (HopfAlgebra.antipode k (ra.right i)) := fun i _ ↦ by
        have hterm (j : _) :
            (WithConv.toConv (LinearMap.id :
                SkewDrinfeldDouble k A H τ hτ →ₗ[k] _))
                (double k τ hτ (ra.left i) (rh.left j)) *
              (WithConv.toConv antipodeLinearMap)
                (double k τ hτ (ra.right i) (rh.right j)) =
            includeLeftBialgHom k τ hτ (ra.left i) *
              includeRightBialgHom k τ hτ (rh.left j * HopfAlgebra.antipode k (rh.right j)) *
              includeLeftBialgHom k τ hτ (HopfAlgebra.antipode k (ra.right i)) := by
          change double k τ hτ (ra.left i) (rh.left j) *
              antipodeLinearMap (double k τ hτ (ra.right i) (rh.right j)) = _
          rw [antipodeLinearMap_double, double_eq_left_mul_right (ra.left i) (rh.left j),
            ← includeLeftBialgHom_apply, ← includeRightBialgHom_apply, map_mul]
          simp only [mul_assoc]
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j, map_sum, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_congr rfl hinner]
      have rh_eps := HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit rh
      have ra_eps := HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit ra
      simp_rw [rh_eps, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
        mul_smul_comm, smul_mul_assoc, mul_one, ← map_mul]
      rw [← Finset.smul_sum, ← map_sum, ra_eps, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
        smul_smul, mul_comm (Coalgebra.counit (R := k) h), counit_double, one_def])

private lemma antipode_double_aux (a : A) (h : H) :
    HopfAlgebra.antipode k (double k τ hτ a h) =
      double k τ hτ 1 (HopfAlgebra.antipode k h) *
        double k τ hτ (HopfAlgebra.antipode k a) 1 := by
  change antipodeLinearMap (double k τ hτ a h) = _
  rw [antipodeLinearMap_double, includeRightBialgHom_apply, includeLeftBialgHom_apply]

/-- Explicit antipode formula on pure double tensors:
$S(a \bowtie h) = (1_A \bowtie S_H(h))(S_A(a) \bowtie 1_H)$. -/
@[simp, grind =] theorem antipode_double (a : A) (h : H) :
    HopfAlgebra.antipode k (double k τ hτ a h) =
      double k τ hτ 1 (HopfAlgebra.antipode k h) *
        double k τ hτ (HopfAlgebra.antipode k a) 1 :=
  antipode_double_aux a h

end InclusionsAndHopf

section Witness

private abbrev Z2G := Multiplicative (ZMod 2)

private abbrev QZ2 := MonoidAlgebra ℚ Z2G

private def z2Sign (x : ZMod 2) : ℚ := if x = 0 then 1 else -1

private lemma z2Sign_add (x y : ZMod 2) : z2Sign (x + y) = z2Sign x * z2Sign y := by
  have hcases (t : ZMod 2) : t = 0 ∨ t = 1 := by fin_cases t <;> [left; right] <;> rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases hcases x with rfl | rfl <;> rcases hcases y with rfl | rfl <;>
    simp [z2Sign, h11, h10]

private lemma z2Sign_zero : z2Sign 0 = 1 := rfl

private lemma z2Sign_one : z2Sign 1 = -1 := by decide

private noncomputable def z2Char : QZ2 →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ Z2G
    ⟨⟨fun m ↦ z2Sign (Multiplicative.toAdd m), z2Sign_zero⟩,
      fun a b ↦ z2Sign_add (Multiplicative.toAdd a) (Multiplicative.toAdd b)⟩

private noncomputable def z2SkewFun : Z2G → (QZ2 →ₗ[ℚ] ℚ) := fun a ↦
  if Multiplicative.toAdd a = 0 then (Bialgebra.counitAlgHom ℚ QZ2).toLinearMap
  else z2Char.toLinearMap

private noncomputable def z2SkewPairing : QZ2 →ₗ[ℚ] QZ2 →ₗ[ℚ] ℚ :=
  (Finsupp.linearCombination ℚ z2SkewFun).comp
    (MonoidAlgebra.coeffLinearEquiv (R := ℚ) (S := ℚ) (M := Z2G)).toLinearMap

private lemma single_eq_smul_one (m : Z2G) (r : ℚ) :
    MonoidAlgebra.single m r = r • MonoidAlgebra.single m (1 : ℚ) := by
  rw [MonoidAlgebra.smul_single', mul_one]

private lemma z2SkewPairing_single_one (a : Z2G) (x : QZ2) :
    z2SkewPairing (MonoidAlgebra.single a (1 : ℚ)) x = z2SkewFun a x := by
  change Finsupp.linearCombination ℚ z2SkewFun (Finsupp.single a (1 : ℚ)) x = z2SkewFun a x
  rw [Finsupp.linearCombination_single, one_smul]

private lemma isSkewPairing_z2SkewPairing : Bialgebra.IsSkewPairing z2SkewPairing := by
  have hz2 := z2SkewPairing_single_one
  have hsingle (a b : Z2G) :
      z2SkewPairing (MonoidAlgebra.single a (1 : ℚ)) (MonoidAlgebra.single b (1 : ℚ)) =
        if Multiplicative.toAdd a = 0 then 1 else z2Sign (Multiplicative.toAdd b) := by
    rw [hz2]; unfold z2SkewFun; split_ifs with ha
    · change (Bialgebra.counitAlgHom ℚ QZ2) (MonoidAlgebra.of ℚ Z2G b) = 1
      simp
    · change z2Char (MonoidAlgebra.of ℚ Z2G b) = _
      simp [z2Char]
  have hcomul_one (a : Z2G) :
      Coalgebra.comul (R := ℚ) (MonoidAlgebra.single a (1 : ℚ)) =
        MonoidAlgebra.single a (1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.single a (1 : ℚ) := by
    rw [MonoidAlgebra.comul_single, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      _root_.TensorProduct.map_tmul]
    rfl
  have hcomulOp_one (c : Z2G) :
      Coalgebra.comulOp (k := ℚ) (MonoidAlgebra.single c (1 : ℚ)) =
        MonoidAlgebra.single c (1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.single c (1 : ℚ) := by
    rw [Coalgebra.comulOp_apply, hcomul_one, _root_.TensorProduct.comm_tmul]
  have hZ2 (t : ZMod 2) : t = 0 ∨ t = 1 := by fin_cases t <;> [left; right] <;> rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hbasis_right (a b c : Z2G) :
      z2SkewPairing (MonoidAlgebra.single a (1 : ℚ))
          (MonoidAlgebra.single b (1 : ℚ) * MonoidAlgebra.single c (1 : ℚ)) =
        Bialgebra.tensorPairing z2SkewPairing z2SkewPairing
          (Coalgebra.comul (R := ℚ) (MonoidAlgebra.single a (1 : ℚ)))
          (MonoidAlgebra.single b (1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.single c (1 : ℚ)) := by
    rw [hcomul_one, MonoidAlgebra.single_mul_single, one_mul, Bialgebra.tensorPairing_tmul,
      hsingle, hsingle, hsingle]
    rcases hZ2 (Multiplicative.toAdd a) with ha | ha <;>
      rcases hZ2 (Multiplicative.toAdd b) with hb | hb <;>
      rcases hZ2 (Multiplicative.toAdd c) with hc | hc <;>
      simp [toAdd_mul, ha, hb, hc, h11, h10, z2Sign]
  have hbasis_left (a b c : Z2G) :
      z2SkewPairing (MonoidAlgebra.single a (1 : ℚ) * MonoidAlgebra.single b (1 : ℚ))
          (MonoidAlgebra.single c (1 : ℚ)) =
        Bialgebra.tensorPairing z2SkewPairing z2SkewPairing
          (MonoidAlgebra.single a (1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.single b (1 : ℚ))
          (Coalgebra.comulOp (k := ℚ) (MonoidAlgebra.single c (1 : ℚ))) := by
    rw [hcomulOp_one, MonoidAlgebra.single_mul_single, one_mul, Bialgebra.tensorPairing_tmul,
      hsingle, hsingle, hsingle]
    rcases hZ2 (Multiplicative.toAdd a) with ha | ha <;>
      rcases hZ2 (Multiplicative.toAdd b) with hb | hb <;>
      rcases hZ2 (Multiplicative.toAdd c) with hc | hc <;>
      simp [toAdd_mul, ha, hb, hc, h11, h10, z2Sign]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
    | single a r =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp only [zero_mul, map_zero, _root_.TensorProduct.zero_tmul]
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [add_mul, map_add, _root_.TensorProduct.add_tmul, hy₁, hy₂]
      | single b s =>
        induction z using MonoidAlgebra.induction_linear with
        | zero => simp only [mul_zero, map_zero, _root_.TensorProduct.tmul_zero]
        | add z₁ z₂ hz₁ hz₂ =>
          simp only [mul_add, map_add, _root_.TensorProduct.tmul_add, hz₁, hz₂]
        | single c t =>
          rw [single_eq_smul_one a r, single_eq_smul_one b s, single_eq_smul_one c t]
          simp only [smul_mul_assoc, mul_smul_comm, map_smul, LinearMap.smul_apply]
          rw [_root_.TensorProduct.tmul_smul, map_smul, ← _root_.TensorProduct.smul_tmul',
            map_smul, hbasis_right]
          simp only [smul_eq_mul]
          ring
  · intro x y z
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp only [zero_mul, map_zero, LinearMap.zero_apply, _root_.TensorProduct.zero_tmul]
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [add_mul, map_add, LinearMap.add_apply, _root_.TensorProduct.add_tmul, hx₁, hx₂]
    | single a r =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp only [mul_zero, map_zero, LinearMap.zero_apply, _root_.TensorProduct.tmul_zero]
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [mul_add, map_add, LinearMap.add_apply, _root_.TensorProduct.tmul_add, hy₁, hy₂]
      | single b s =>
        induction z using MonoidAlgebra.induction_linear with
        | zero => simp only [map_zero]
        | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
        | single c t =>
          rw [single_eq_smul_one a r, single_eq_smul_one b s, single_eq_smul_one c t]
          simp only [smul_mul_assoc, mul_smul_comm, map_smul, LinearMap.smul_apply]
          rw [_root_.TensorProduct.tmul_smul, ← _root_.TensorProduct.smul_tmul']
          simp only [map_smul, LinearMap.smul_apply, hbasis_left, smul_eq_mul]
  · intro a
    change z2SkewPairing (MonoidAlgebra.single (1 : Z2G) (1 : ℚ)) a = _
    rw [hz2]
    simp [z2SkewFun]
  · intro h
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add h₁ h₂ hh₁ hh₂ => simp only [map_add, LinearMap.add_apply, hh₁, hh₂]
    | single m r =>
      have h1 : (1 : QZ2) = MonoidAlgebra.single (1 : Z2G) (1 : ℚ) := rfl
      rw [single_eq_smul_one m r, map_smul, map_smul, LinearMap.smul_apply, hz2,
        MonoidAlgebra.counit_single, Bialgebra.counit_one, smul_eq_mul, smul_eq_mul, mul_one, h1]
      unfold z2SkewFun
      split_ifs
      · simp
      · change r * z2Char (MonoidAlgebra.of ℚ Z2G (1 : Z2G)) = r
        simp [z2Char, z2Sign_zero]

/-- Non-vacuity witness on $\mathbb{Q}[\mathbb{Z}/2\mathbb{Z}]$: there exists a nontrivial
skew bialgebra pairing $\tau$ with $\tau(g, g) = -1 \neq 1$ whose skew-paired Drinfeld double
$\mathbb{Q}[\mathbb{Z}/2\mathbb{Z}] \bowtie_\tau \mathbb{Q}[\mathbb{Z}/2\mathbb{Z}]$ is a
nontrivial Hopf algebra with injective canonical bialgebra inclusions. -/
theorem zmodTwo_witness :
    ∃ (τ : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ]
        MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] ℚ)
      (hτ : Bialgebra.IsSkewPairing τ),
      let g : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) :=
        MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1)
      τ g g = -1 ∧
        Nontrivial (SkewDrinfeldDouble ℚ _ _ τ hτ) ∧
        Function.Injective (includeLeftBialgHom ℚ τ hτ) ∧
        Function.Injective (includeRightBialgHom ℚ τ hτ) := by
  refine ⟨z2SkewPairing, isSkewPairing_z2SkewPairing, ?_, ⟨⟨1, 0, fun h ↦ ?_⟩⟩,
    injective_includeLeft, injective_includeRight⟩
  · change z2SkewPairing (MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : ℚ))
      (MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : ℚ)) = -1
    rw [z2SkewPairing_single_one]
    unfold z2SkewFun
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [toAdd_ofAdd, h10, ↓reduceIte, AlgHom.toLinearMap_apply]
    change z2Char (MonoidAlgebra.of ℚ Z2G (Multiplicative.ofAdd 1)) = -1
    simp [z2Char, z2Sign_one]
  · have hc := congrArg (Coalgebra.counit (R := ℚ)) h
    simp only [Bialgebra.counit_one, map_zero] at hc
    exact one_ne_zero hc

end Witness

end SkewDrinfeldDouble

end HopfAlgebra
