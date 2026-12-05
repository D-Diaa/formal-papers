module

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import PaperLib.Algebra.Superalgebra.Supercommutative
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Derivation.Basic

import PaperLib.Algebra.Superalgebra.Exterior

/-!
# Functor of Even Points for Lie Superalgebras

Equips `EvenPoints 𝒜 ℒ = (𝒜_0 ⊗_R ℒ_0) ⊕ (𝒜_1 ⊗_R ℒ_1)` with `R`- and `↥(𝒜 0)`-module
structures, the Koszul-signed Lie bracket (`LieRing`, `LieAlgebra` over `R` and `↥(𝒜 0)`), lifts
of even superderivations and grading-preserving `Derivation R A A` maps, extensions of graded
invariant bilinear forms, and a non-vacuity witness over `ExteriorAlgebra R (R × R)`.
-/

public section
open scoped TensorProduct
namespace LieSuperalgebra
open Superalgebra

section TensorHelpers
variable {R M₁ M₂ M₃ N₁ N₂ N₃ P : Type*} [CommSemiring R] [AddCommMonoid M₁] [Module R M₁]
  [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid M₃] [Module R M₃] [AddCommMonoid N₁]
  [Module R N₁] [AddCommMonoid N₂] [Module R N₂] [AddCommMonoid N₃] [Module R N₃]
  [AddCommMonoid P] [Module R P]
private def tensorPair (φ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (ψ : N₁ →ₗ[R] N₂ →ₗ[R] N₃) :
    (M₁ ⊗[R] N₁) →ₗ[R] (M₂ ⊗[R] N₂) →ₗ[R] (M₃ ⊗[R] N₃) :=
  TensorProduct.lift (LinearMap.mk₂ R (fun m₁ n₁ ↦ TensorProduct.map (φ m₁) (ψ n₁))
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.add_tmul])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.smul_tmul'])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.tmul_add])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.tmul_smul]))

private def tensorScalarPair (φ : M₁ →ₗ[R] M₂ →ₗ[R] P) (β : N₁ →ₗ[R] N₂ →ₗ[R] R) :
    (M₁ ⊗[R] N₁) →ₗ[R] (M₂ ⊗[R] N₂) →ₗ[R] P :=
  TensorProduct.lift (LinearMap.mk₂ R
    (fun m₁ n₁ ↦ TensorProduct.lift (LinearMap.mk₂ R (fun m₂ n₂ ↦ β n₁ n₂ • φ m₁ m₂)
      (fun _ _ _ ↦ by simp [smul_add]) (fun _ _ _ ↦ by simp only [map_smul]; rw [smul_comm])
      (fun _ _ _ ↦ by simp [add_smul]) (fun _ _ _ ↦ by simp [mul_smul])))
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [smul_add])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_smul]
      rw [smul_comm])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [add_smul])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [mul_smul]))
end TensorHelpers

/-! ### 1. Carrier `EvenPoints`, Module Structures, and Tensor API -/

/-- The `A`-points `(A ⊗_R L)_0 = (𝒜 0 ⊗[R] ℒ 0) ⊕ (𝒜 1 ⊗[R] ℒ 1)`. -/
@[ext]
structure EvenPoints {R A L : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    (𝒜 : ZMod 2 → Submodule R A) [AddCommMonoid L] [Module R L] (ℒ : ZMod 2 → Submodule R L) where
  /-- The even-even tensor component in `↥(𝒜 0) ⊗[R] ↥(ℒ 0)`. -/
  evenPart : ↥(𝒜 0) ⊗[R] ↥(ℒ 0)
  /-- The odd-odd tensor component in `↥(𝒜 1) ⊗[R] ↥(ℒ 1)`. -/
  oddPart : ↥(𝒜 1) ⊗[R] ↥(ℒ 1)

namespace EvenPoints
section AddAndModule
variable {R A L : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  (𝒜 : ZMod 2 → Submodule R A) [AddCommMonoid L] [Module R L] (ℒ : ZMod 2 → Submodule R L)

instance instInhabited : Inhabited (EvenPoints 𝒜 ℒ) := ⟨⟨0, 0⟩⟩

instance instAddCommGroup : AddCommGroup (EvenPoints 𝒜 ℒ) :=
  { add X Y := ⟨X.1 + Y.1, X.2 + Y.2⟩, zero := ⟨0, 0⟩, neg X := ⟨-X.1, -X.2⟩,
    sub X Y := ⟨X.1 - Y.1, X.2 - Y.2⟩, nsmul n X := ⟨n • X.1, n • X.2⟩,
    zsmul z X := ⟨z • X.1, z • X.2⟩, add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _,
    zero_add _ := by ext <;> exact zero_add _, add_zero _ := by ext <;> exact add_zero _,
    nsmul_zero _ := by ext <;> exact zero_nsmul _,
    nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _,
    zsmul_zero' _ := by ext <;> exact zero_zsmul _,
    zsmul_succ' _ _ := by ext <;> exact SubNegMonoid.zsmul_succ' _ _,
    zsmul_neg' _ _ := by ext <;> exact SubNegMonoid.zsmul_neg' _ _,
    neg_add_cancel _ := by ext <;> exact neg_add_cancel _,
    add_comm _ _ := by ext <;> exact add_comm _ _,
    sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _ }

instance instModule : Module R (EvenPoints 𝒜 ℒ) :=
  { smul r X := ⟨r • X.1, r • X.2⟩, one_smul _ := by ext <;> exact one_smul _ _,
    mul_smul _ _ _ := by ext <;> exact mul_smul _ _ _, smul_zero _ := by ext <;> exact smul_zero _,
    smul_add _ _ _ := by ext <;> exact smul_add _ _ _,
    add_smul _ _ _ := by ext <;> exact add_smul _ _ _,
    zero_smul _ := by ext <;> exact zero_smul _ _ }

section
variable {𝒜 ℒ}
@[simp, grind =] theorem zero_evenPart : (0 : EvenPoints 𝒜 ℒ).evenPart = 0 := by rfl

@[simp, grind =] theorem zero_oddPart : (0 : EvenPoints 𝒜 ℒ).oddPart = 0 := by rfl

@[simp, grind =] theorem add_evenPart (X Y : EvenPoints 𝒜 ℒ) :
    (X + Y).evenPart = X.evenPart + Y.evenPart := by rfl

@[simp, grind =] theorem add_oddPart (X Y : EvenPoints 𝒜 ℒ) :
    (X + Y).oddPart = X.oddPart + Y.oddPart := by rfl

@[simp, grind =] theorem neg_evenPart (X : EvenPoints 𝒜 ℒ) : (-X).evenPart = -X.evenPart := by rfl

@[simp, grind =] theorem neg_oddPart (X : EvenPoints 𝒜 ℒ) : (-X).oddPart = -X.oddPart := by rfl

@[simp, grind =] theorem smul_evenPart (r : R) (X : EvenPoints 𝒜 ℒ) :
    (r • X).evenPart = r • X.evenPart := by rfl

@[simp, grind =] theorem smul_oddPart (r : R) (X : EvenPoints 𝒜 ℒ) :
    (r • X).oddPart = r • X.oddPart := by rfl
end

/-- Canonical `R`-linear injection of `↥(𝒜 0) ⊗[R] ↥(ℒ 0)` into `EvenPoints 𝒜 ℒ`. -/
def inEven : ↥(𝒜 0) ⊗[R] ↥(ℒ 0) →ₗ[R] EvenPoints 𝒜 ℒ :=
  ⟨⟨fun t ↦ ⟨t, 0⟩, fun _ _ ↦ by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩

/-- Canonical `R`-linear injection of `↥(𝒜 1) ⊗[R] ↥(ℒ 1)` into `EvenPoints 𝒜 ℒ`. -/
def inOdd : ↥(𝒜 1) ⊗[R] ↥(ℒ 1) →ₗ[R] EvenPoints 𝒜 ℒ :=
  ⟨⟨fun t ↦ ⟨0, t⟩, fun _ _ ↦ by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩

/-- Pure even-even tensor `a₀ ⊗ₜ x₀` inside `EvenPoints 𝒜 ℒ`. -/
def tmulEven (a : ↥(𝒜 0)) (x : ↥(ℒ 0)) : EvenPoints 𝒜 ℒ := inEven 𝒜 ℒ (a ⊗ₜ[R] x)

/-- Pure odd-odd tensor `a₁ ⊗ₜ x₁` inside `EvenPoints 𝒜 ℒ`. -/
def tmulOdd (a : ↥(𝒜 1)) (x : ↥(ℒ 1)) : EvenPoints 𝒜 ℒ := inOdd 𝒜 ℒ (a ⊗ₜ[R] x)

theorem tmulEven_def (a : ↥(𝒜 0)) (x : ↥(ℒ 0)) :
    tmulEven 𝒜 ℒ a x = inEven 𝒜 ℒ (a ⊗ₜ[R] x) := by rfl

theorem tmulOdd_def (a : ↥(𝒜 1)) (x : ↥(ℒ 1)) :
    tmulOdd 𝒜 ℒ a x = inOdd 𝒜 ℒ (a ⊗ₜ[R] x) := by rfl

section
variable {𝒜 ℒ}
@[simp, grind =] theorem inEven_apply (t : ↥(𝒜 0) ⊗[R] ↥(ℒ 0)) : inEven 𝒜 ℒ t = ⟨t, 0⟩ := by rfl

@[simp, grind =] theorem inOdd_apply (t : ↥(𝒜 1) ⊗[R] ↥(ℒ 1)) : inOdd 𝒜 ℒ t = ⟨0, t⟩ := by rfl

@[simp, grind =] theorem evenPart_tmulEven (a : ↥(𝒜 0)) (x : ↥(ℒ 0)) :
    (tmulEven 𝒜 ℒ a x).evenPart = a ⊗ₜ[R] x := by rfl

@[simp, grind =] theorem oddPart_tmulEven (a : ↥(𝒜 0)) (x : ↥(ℒ 0)) :
    (tmulEven 𝒜 ℒ a x).oddPart = 0 := by rfl

@[simp, grind =] theorem evenPart_tmulOdd (a : ↥(𝒜 1)) (x : ↥(ℒ 1)) :
    (tmulOdd 𝒜 ℒ a x).evenPart = 0 := by rfl

@[simp, grind =] theorem oddPart_tmulOdd (a : ↥(𝒜 1)) (x : ↥(ℒ 1)) :
    (tmulOdd 𝒜 ℒ a x).oddPart = a ⊗ₜ[R] x := by rfl

theorem inEven_evenPart_add_inOdd_oddPart (X : EvenPoints 𝒜 ℒ) :
    inEven 𝒜 ℒ X.evenPart + inOdd 𝒜 ℒ X.oddPart = X := by ext <;> simp

/-- Induction principle for `EvenPoints 𝒜 ℒ` reducing predicates to pure tensors and sums. -/
@[elab_as_elim, induction_eliminator]
theorem inductionOn {P : EvenPoints 𝒜 ℒ → Prop}
    (tmulEven : ∀ (a : ↥(𝒜 0)) (x : ↥(ℒ 0)), P (tmulEven 𝒜 ℒ a x))
    (tmulOdd : ∀ (a : ↥(𝒜 1)) (x : ↥(ℒ 1)), P (tmulOdd 𝒜 ℒ a x))
    (add : ∀ X Y : EvenPoints 𝒜 ℒ, P X → P Y → P (X + Y)) (X : EvenPoints 𝒜 ℒ) : P X := by
  rw [← inEven_evenPart_add_inOdd_oddPart X]; refine add _ _ ?_ ?_
  · induction X.evenPart using TensorProduct.inductionOn with
    | tmul a x => exact tmulEven a x | add _ _ hs ht => rw [map_add]; exact add _ _ hs ht
  · induction X.oddPart using TensorProduct.inductionOn with
    | tmul a x => exact tmulOdd a x | add _ _ hs ht => rw [map_add]; exact add _ _ hs ht

/-- Two additive homomorphisms out of `EvenPoints 𝒜 ℒ` coincide if they agree on pure tensors. -/
theorem ext_tmul {P : Type*} [AddCommMonoid P] {f g : EvenPoints 𝒜 ℒ →+ P}
    (hEven : ∀ (a : ↥(𝒜 0)) (x : ↥(ℒ 0)), f (tmulEven 𝒜 ℒ a x) = g (tmulEven 𝒜 ℒ a x))
    (hOdd : ∀ (a : ↥(𝒜 1)) (x : ↥(ℒ 1)), f (tmulOdd 𝒜 ℒ a x) = g (tmulOdd 𝒜 ℒ a x)) : f = g :=
  AddMonoidHom.ext fun X ↦ by
    induction X using EvenPoints.inductionOn with
    | tmulEven a x => exact hEven a x | tmulOdd a x => exact hOdd a x
    | add _ _ hX hY => rw [map_add, map_add, hX, hY]

/-- Two `R`-linear maps out of `EvenPoints 𝒜 ℒ` coincide if they agree on pure tensors. -/
theorem hom_ext {P : Type*} [AddCommMonoid P] [Module R P] {f g : EvenPoints 𝒜 ℒ →ₗ[R] P}
    (hEven : ∀ (a : ↥(𝒜 0)) (x : ↥(ℒ 0)), f (tmulEven 𝒜 ℒ a x) = g (tmulEven 𝒜 ℒ a x))
    (hOdd : ∀ (a : ↥(𝒜 1)) (x : ↥(ℒ 1)), f (tmulOdd 𝒜 ℒ a x) = g (tmulOdd 𝒜 ℒ a x)) : f = g :=
  LinearMap.ext fun X ↦ DFunLike.congr_fun
    (ext_tmul (f := f.toAddMonoidHom) (g := g.toAddMonoidHom) hEven hOdd) X

private def tmulG {i : ZMod 2} {a : A} (ha : a ∈ 𝒜 i) {x : L} (hx : x ∈ ℒ i) : EvenPoints 𝒜 ℒ :=
  if hi : i = 0 then tmulEven 𝒜 ℒ ⟨a, hi ▸ ha⟩ ⟨x, hi ▸ hx⟩
  else tmulOdd 𝒜 ℒ ⟨a, (eq_zero_or_eq_one i).resolve_left hi ▸ ha⟩
    ⟨x, (eq_zero_or_eq_one i).resolve_left hi ▸ hx⟩

@[simp] private lemma tmulG_zero {a : A} (ha : a ∈ 𝒜 0) {x : L} (hx : x ∈ ℒ 0) :
    tmulG ha hx = tmulEven 𝒜 ℒ ⟨a, ha⟩ ⟨x, hx⟩ := by simp [tmulG]

@[simp] private lemma tmulG_one {a : A} (ha : a ∈ 𝒜 1) {x : L} (hx : x ∈ ℒ 1) :
    tmulG ha hx = tmulOdd 𝒜 ℒ ⟨a, ha⟩ ⟨x, hx⟩ := by simp [tmulG]

private lemma tmulG_eq {i j : ZMod 2} (h : i = j) {a a' : A} (ha : a ∈ 𝒜 i) (ha' : a' ∈ 𝒜 j)
    {x x' : L} (hx : x ∈ ℒ i) (hx' : x' ∈ ℒ j) (h1 : a = a') (h2 : x = x') :
    tmulG ha hx = tmulG ha' hx' := by subst h h1 h2; rfl

private lemma tmulG_add_left {i : ZMod 2} {a a₁ a₂ : A} (ha : a ∈ 𝒜 i) (ha₁ : a₁ ∈ 𝒜 i)
    (ha₂ : a₂ ∈ 𝒜 i) {x : L} (hx : x ∈ ℒ i) (h : a = a₁ + a₂) :
    tmulG ha hx = tmulG ha₁ hx + tmulG ha₂ hx := by
  subst h; rcases eq_zero_or_eq_one i with rfl | rfl <;>
    { simp only [tmulG_zero, tmulG_one, tmulEven_def, tmulOdd_def, ← map_add]
      congr 1; rw [← TensorProduct.add_tmul]; rfl }

private lemma tmulG_smul_left (s : ℤˣ) {i : ZMod 2} {a : A} (ha : a ∈ 𝒜 i)
    (hs : s • a ∈ 𝒜 i) {x : L} (hx : x ∈ ℒ i) : tmulG hs hx = s • tmulG ha hx := by
  rcases Int.units_eq_one_or s with rfl | rfl; · simp
  rcases eq_zero_or_eq_one i with rfl | rfl <;> {
    simp only [tmulG_zero, tmulG_one, Units.neg_smul, one_smul]
    ext <;> simp only [neg_evenPart, neg_oddPart, evenPart_tmulEven, oddPart_tmulEven,
      evenPart_tmulOdd, oddPart_tmulOdd, neg_zero]
    rw [← TensorProduct.neg_tmul]; exact congrArg (· ⊗ₜ[R] _) (Subtype.ext (by simp)) }

private lemma pure₂ (P : EvenPoints 𝒜 ℒ → EvenPoints 𝒜 ℒ → Prop)
    (hL : ∀ X₁ X₂ Y, P X₁ Y → P X₂ Y → P (X₁ + X₂) Y)
    (hR : ∀ X Y₁ Y₂, P X Y₁ → P X Y₂ → P X (Y₁ + Y₂))
    (hp : ∀ (i j : ZMod 2) (a : A) (ha : a ∈ 𝒜 i) (x : L) (hx : x ∈ ℒ i)
      (b : A) (hb : b ∈ 𝒜 j) (y : L) (hy : y ∈ ℒ j), P (tmulG ha hx) (tmulG hb hy))
    (X Y : EvenPoints 𝒜 ℒ) : P X Y := by
  have h1 (i : ZMod 2) (a : A) (ha : a ∈ 𝒜 i) (x : L) (hx : x ∈ ℒ i) : P (tmulG ha hx) Y := by
    induction Y using EvenPoints.inductionOn with
    | tmulEven b₀ y₀ => simpa only [tmulG_zero] using hp i 0 a ha x hx b₀ b₀.2 y₀ y₀.2
    | tmulOdd b₁ y₁ => simpa only [tmulG_one] using hp i 1 a ha x hx b₁ b₁.2 y₁ y₁.2
    | add _ _ h₁ h₂ => exact hR _ _ _ h₁ h₂
  induction X using EvenPoints.inductionOn with
  | tmulEven a₀ x₀ => simpa only [tmulG_zero] using h1 0 a₀ a₀.2 x₀ x₀.2
  | tmulOdd a₁ x₁ => simpa only [tmulG_one] using h1 1 a₁ a₁.2 x₁ x₁.2
  | add _ _ h₁ h₂ => exact hL _ _ _ h₁ h₂

private lemma pure₃ (P : EvenPoints 𝒜 ℒ → EvenPoints 𝒜 ℒ → EvenPoints 𝒜 ℒ → Prop)
    (hL : ∀ X₁ X₂ Y Z, P X₁ Y Z → P X₂ Y Z → P (X₁ + X₂) Y Z)
    (hM : ∀ X Y₁ Y₂ Z, P X Y₁ Z → P X Y₂ Z → P X (Y₁ + Y₂) Z)
    (hR : ∀ X Y Z₁ Z₂, P X Y Z₁ → P X Y Z₂ → P X Y (Z₁ + Z₂))
    (hp : ∀ (i j k : ZMod 2) (a : A) (ha : a ∈ 𝒜 i) (x : L) (hx : x ∈ ℒ i)
      (b : A) (hb : b ∈ 𝒜 j) (y : L) (hy : y ∈ ℒ j) (c : A) (hc : c ∈ 𝒜 k) (z : L)
      (hz : z ∈ ℒ k), P (tmulG ha hx) (tmulG hb hy) (tmulG hc hz)) (X Y Z : EvenPoints 𝒜 ℒ) :
    P X Y Z := by
  refine pure₂ (fun X Y ↦ P X Y Z) (fun _ _ _ ↦ hL _ _ _ _) (fun _ _ _ ↦ hM _ _ _ _)
    (fun i j a ha x hx b hb y hy ↦ ?_) X Y
  induction Z using EvenPoints.inductionOn with
  | tmulEven c₀ z₀ => simpa only [tmulG_zero] using hp i j 0 a ha x hx b hb y hy c₀ c₀.2 z₀ z₀.2
  | tmulOdd c₁ z₁ => simpa only [tmulG_one] using hp i j 1 a ha x hx b hb y hy c₁ c₁.2 z₁ z₁.2
  | add _ _ h₁ h₂ => exact hR _ _ _ _ h₁ h₂
end
end AddAndModule

section GradedRingBase
variable {R A L : Type*} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMonoid 𝒜]
  [AddCommGroup L] [Module R L] (ℒ : ZMod 2 → Submodule R L)

private def mulTo {i j k : ZMod 2} (h : i + j = k) : ↥(𝒜 i) →ₗ[R] ↥(𝒜 j) →ₗ[R] ↥(𝒜 k) :=
  LinearMap.mk₂ R (fun (a : ↥(𝒜 i)) (b : ↥(𝒜 j)) ↦
      ⟨(a : A) * b, h ▸ SetLike.mul_mem_graded a.2 b.2⟩)
    (fun _ _ _ ↦ Subtype.ext (add_mul _ _ _))
    (fun _ _ _ ↦ Subtype.ext (Algebra.smul_mul_assoc _ _ _))
    (fun _ _ _ ↦ Subtype.ext (mul_add _ _ _))
    (fun _ _ _ ↦ Subtype.ext (Algebra.mul_smul_comm _ _ _))

/-- Left multiplication of `↥(𝒜 0)` on `↥(𝒜 1)` as an `R`-bilinear map. -/
def evenMulOdd : ↥(𝒜 0) →ₗ[R] ↥(𝒜 1) →ₗ[R] ↥(𝒜 1) := mulTo 𝒜 (zero_add 1)

@[simp, grind =] theorem coe_evenMulOdd_apply (a₀ : ↥(𝒜 0)) (a₁ : ↥(𝒜 1)) :
    (evenMulOdd 𝒜 a₀ a₁ : A) = (a₀ : A) * a₁ := by rfl

@[simp, grind =] theorem evenMulOdd_one (a₁ : ↥(𝒜 1)) : evenMulOdd 𝒜 1 a₁ = a₁ := by
  ext; rw [coe_evenMulOdd_apply]; exact one_mul _

@[simp, grind =] theorem evenMulOdd_mul (a₀ b₀ : ↥(𝒜 0)) (a₁ : ↥(𝒜 1)) :
    evenMulOdd 𝒜 (a₀ * b₀) a₁ = evenMulOdd 𝒜 a₀ (evenMulOdd 𝒜 b₀ a₁) := by ext; simp [mul_assoc]

instance instModuleGradeZero : Module ↥(𝒜 0) (EvenPoints 𝒜 ℒ) where
  smul a₀ X := ⟨a₀ • X.evenPart, (evenMulOdd 𝒜 a₀).rTensor ↥(ℒ 1) X.oddPart⟩
  one_smul X := by ext : 1 <;> [exact one_smul _ _; {
    change (evenMulOdd 𝒜 1).rTensor ↥(ℒ 1) X.2 = X.2
    rw [show evenMulOdd 𝒜 1 = .id from LinearMap.ext (evenMulOdd_one 𝒜),
      LinearMap.rTensor_id, LinearMap.id_apply] }]
  mul_smul a₀ b₀ X := by ext : 1 <;> [exact mul_smul _ _ _; {
    change (evenMulOdd 𝒜 (a₀ * b₀)).rTensor ↥(ℒ 1) X.2 = _
    rw [show evenMulOdd 𝒜 (a₀ * b₀) = (evenMulOdd 𝒜 a₀).comp (evenMulOdd 𝒜 b₀) from
      LinearMap.ext (evenMulOdd_mul 𝒜 a₀ b₀), LinearMap.rTensor_comp]; rfl }]
  smul_zero a₀ := by ext : 1 <;> [exact smul_zero _; exact map_zero _]
  smul_add a₀ X Y := by ext : 1 <;> [exact smul_add _ _ _; exact map_add _ _ _]
  add_smul a₀ b₀ X := by ext : 1 <;> [exact add_smul _ _ _; {
    change (evenMulOdd 𝒜 (a₀ + b₀)).rTensor ↥(ℒ 1) X.2 = _
    rw [map_add, LinearMap.rTensor_add]; rfl }]
  zero_smul X := by ext : 1 <;> [exact zero_smul _ _; {
    change (evenMulOdd 𝒜 0).rTensor ↥(ℒ 1) X.2 = 0; rw [map_zero, LinearMap.rTensor_zero]; rfl }]

instance instIsScalarTowerGradeZero : IsScalarTower R ↥(𝒜 0) (EvenPoints 𝒜 ℒ) where
  smul_assoc r a₀ X := by ext : 1 <;> [exact smul_assoc r a₀ X.evenPart; {
    change (evenMulOdd 𝒜 (r • a₀)).rTensor ↥(ℒ 1) X.2 = _
    rw [map_smul, LinearMap.rTensor_smul]; rfl }]

instance instSMulCommClassGradeZero : SMulCommClass R ↥(𝒜 0) (EvenPoints 𝒜 ℒ) where
  smul_comm r a₀ X := by
    rw [← IsScalarTower.algebraMap_smul ↥(𝒜 0) r X,
      ← IsScalarTower.algebraMap_smul ↥(𝒜 0) r (a₀ • X), ← mul_smul, ← mul_smul, Algebra.commutes]

section
variable {𝒜 ℒ}
@[simp, grind =] theorem gradeZero_smul_evenPart (a₀ : ↥(𝒜 0)) (X : EvenPoints 𝒜 ℒ) :
    (a₀ • X).evenPart = a₀ • X.evenPart := by rfl

@[simp, grind =] theorem gradeZero_smul_oddPart (a₀ : ↥(𝒜 0)) (X : EvenPoints 𝒜 ℒ) :
    (a₀ • X).oddPart = (evenMulOdd 𝒜 a₀).rTensor ↥(ℒ 1) X.oddPart := by rfl

@[simp, grind =] theorem gradeZero_smul_tmulEven (a₀ b₀ : ↥(𝒜 0)) (x₀ : ↥(ℒ 0)) :
    a₀ • tmulEven 𝒜 ℒ b₀ x₀ = tmulEven 𝒜 ℒ (a₀ * b₀) x₀ := by
  ext <;> simp [TensorProduct.smul_tmul']

@[simp, grind =] theorem gradeZero_smul_tmulOdd (a₀ : ↥(𝒜 0)) (b₁ : ↥(𝒜 1)) (x₁ : ↥(ℒ 1)) :
    a₀ • tmulOdd 𝒜 ℒ b₁ x₁ = tmulOdd 𝒜 ℒ (evenMulOdd 𝒜 a₀ b₁) x₁ := by ext <;> simp

private lemma gradeZero_smul_tmulG (c₀ : ↥(𝒜 0)) {i : ZMod 2} {a : A} (ha : a ∈ 𝒜 i) {x : L}
    (hx : x ∈ ℒ i) : c₀ • tmulG ha hx =
      tmulG (by simpa only [zero_add] using SetLike.mul_mem_graded c₀.2 ha) hx := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> simp <;> rfl

omit [SetLike.GradedMonoid 𝒜] in
private lemma tmulG_add_right {i : ZMod 2} {a : A} (ha : a ∈ 𝒜 i) {x x₁ x₂ : L}
    (hx : x ∈ ℒ i) (hx₁ : x₁ ∈ ℒ i) (hx₂ : x₂ ∈ ℒ i) (h : x = x₁ + x₂) :
    tmulG ha hx = tmulG ha hx₁ + tmulG ha hx₂ := by
  subst h; rcases eq_zero_or_eq_one i with rfl | rfl <;>
    { simp only [tmulG_zero, tmulG_one, tmulEven_def, tmulOdd_def, ← map_add]
      congr 1; rw [← TensorProduct.tmul_add]; rfl }

omit [SetLike.GradedMonoid 𝒜] in
private lemma tmulG_smul_right (s : ℤˣ) {i : ZMod 2} {a : A} (ha : a ∈ 𝒜 i) {x : L}
    (hx : x ∈ ℒ i) (hs : s • x ∈ ℒ i) : tmulG ha hs = s • tmulG ha hx := by
  rcases Int.units_eq_one_or s with rfl | rfl; · simp
  rcases eq_zero_or_eq_one i with rfl | rfl <;> {
    simp only [tmulG_zero, tmulG_one, Units.neg_smul, one_smul]
    ext <;> simp only [neg_evenPart, neg_oddPart, evenPart_tmulEven, oddPart_tmulEven,
      evenPart_tmulOdd, oddPart_tmulOdd, neg_zero]
    rw [← TensorProduct.tmul_neg]; exact congrArg (_ ⊗ₜ[R] ·) (Subtype.ext (by simp)) }
end

/-! ### 2. Koszul Lie Bracket, Characteristic-Free Identities, and Lie Algebras -/

section BracketSection
variable [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

private def brPiece {i j k : ZMod 2} (h : i + j = k) :
    (↥(𝒜 i) ⊗[R] ↥(ℒ i)) →ₗ[R] (↥(𝒜 j) ⊗[R] ↥(ℒ j)) →ₗ[R] (↥(𝒜 k) ⊗[R] ↥(ℒ k)) :=
  tensorPair (mulTo 𝒜 h) (LinearMap.mk₂ R (fun (x : ↥(ℒ i)) (y : ↥(ℒ j)) ↦
      ⟨bracket ℒ (x : L) y, h ▸ bracket_mem_grading x.2 y.2⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp)))

/-- The `R`-bilinear Lie bracket on `EvenPoints 𝒜 ℒ` with Koszul minus sign on `(1, 1)`. -/
def bracketBilin : EvenPoints 𝒜 ℒ →ₗ[R] EvenPoints 𝒜 ℒ →ₗ[R] EvenPoints 𝒜 ℒ :=
  LinearMap.mk₂ R
    (fun X Y ↦ ⟨brPiece 𝒜 ℒ rfl X.1 Y.1 - brPiece 𝒜 ℒ (by decide) X.2 Y.2,
      brPiece 𝒜 ℒ (zero_add 1) X.1 Y.2 + brPiece 𝒜 ℒ (add_zero 1) X.2 Y.1⟩)
    (fun _ _ _ ↦ by ext <;> { simp; abel }) (fun _ _ _ ↦ by ext <;> simp [smul_sub, smul_add])
    (fun _ _ _ ↦ by ext <;> { simp; abel }) (fun _ _ _ ↦ by ext <;> simp [smul_sub, smul_add])

instance instBracket : Bracket (EvenPoints 𝒜 ℒ) (EvenPoints 𝒜 ℒ) :=
  ⟨fun X Y ↦ bracketBilin 𝒜 ℒ X Y⟩

section
variable {𝒜 ℒ}
theorem bracket_eq_bracketBilin (X Y : EvenPoints 𝒜 ℒ) : ⁅X, Y⁆ = bracketBilin 𝒜 ℒ X Y := by rfl

@[simp, grind =] theorem bracketBilin_apply (X Y : EvenPoints 𝒜 ℒ) :
    bracketBilin 𝒜 ℒ X Y = ⁅X, Y⁆ := by rfl

@[simp, grind =] theorem bracket_tmulEven_tmulEven (a₀ b₀ : ↥(𝒜 0)) (x₀ y₀ : ↥(ℒ 0)) :
    ⁅tmulEven 𝒜 ℒ a₀ x₀, tmulEven 𝒜 ℒ b₀ y₀⁆ =
      tmulEven 𝒜 ℒ (a₀ * b₀) ⟨bracket ℒ (x₀ : L) y₀, bracket_mem_grading x₀.2 y₀.2⟩ := by
  simp only [bracket_eq_bracketBilin]; ext <;> simp [bracketBilin, brPiece]; rfl

@[simp, grind =] theorem bracket_tmulEven_tmulOdd (a₀ : ↥(𝒜 0)) (x₀ : ↥(ℒ 0))
    (b₁ : ↥(𝒜 1)) (y₁ : ↥(ℒ 1)) : ⁅tmulEven 𝒜 ℒ a₀ x₀, tmulOdd 𝒜 ℒ b₁ y₁⁆ =
      tmulOdd 𝒜 ℒ ⟨(a₀ : A) * b₁, by simpa using SetLike.mul_mem_graded a₀.2 b₁.2⟩
        ⟨bracket ℒ (x₀ : L) y₁, by simpa using bracket_mem_grading x₀.2 y₁.2⟩ := by
  simp only [bracket_eq_bracketBilin]; ext <;> simp [bracketBilin, brPiece]; rfl

@[simp, grind =] theorem bracket_tmulOdd_tmulEven (a₁ : ↥(𝒜 1)) (x₁ : ↥(ℒ 1))
    (b₀ : ↥(𝒜 0)) (y₀ : ↥(ℒ 0)) : ⁅tmulOdd 𝒜 ℒ a₁ x₁, tmulEven 𝒜 ℒ b₀ y₀⁆ =
      tmulOdd 𝒜 ℒ ⟨(a₁ : A) * b₀, by simpa using SetLike.mul_mem_graded a₁.2 b₀.2⟩
        ⟨bracket ℒ (x₁ : L) y₀, by simpa using bracket_mem_grading x₁.2 y₀.2⟩ := by
  simp only [bracket_eq_bracketBilin]; ext <;> simp [bracketBilin, brPiece]; rfl

@[simp, grind =] theorem bracket_tmulOdd_tmulOdd (a₁ b₁ : ↥(𝒜 1)) (x₁ y₁ : ↥(ℒ 1)) :
    ⁅tmulOdd 𝒜 ℒ a₁ x₁, tmulOdd 𝒜 ℒ b₁ y₁⁆ =
      -tmulEven 𝒜 ℒ ⟨(a₁ : A) * b₁, odd_mul_odd_mem_zero a₁.2 b₁.2⟩
        ⟨bracket ℒ (x₁ : L) y₁, by
          simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using bracket_mem_grading x₁.2 y₁.2⟩ :=
  by simp only [bracket_eq_bracketBilin]; ext <;> simp [bracketBilin, brPiece]; rfl

theorem add_bracket (X Y Z : EvenPoints 𝒜 ℒ) : ⁅X + Y, Z⁆ = ⁅X, Z⁆ + ⁅Y, Z⁆ :=
  (bracketBilin 𝒜 ℒ).map_add₂ X Y Z

theorem bracket_add (X Y Z : EvenPoints 𝒜 ℒ) : ⁅X, Y + Z⁆ = ⁅X, Y⁆ + ⁅X, Z⁆ :=
  (bracketBilin 𝒜 ℒ X).map_add Y Z

theorem smul_bracket (r : R) (X Y : EvenPoints 𝒜 ℒ) : ⁅r • X, Y⁆ = r • ⁅X, Y⁆ :=
  LinearMap.map_smul₂ (bracketBilin 𝒜 ℒ) r X Y

theorem bracket_smul (r : R) (X Y : EvenPoints 𝒜 ℒ) : ⁅X, r • Y⁆ = r • ⁅X, Y⁆ :=
  (bracketBilin 𝒜 ℒ X).map_smul r Y

private lemma units_smul_bracket (s : ℤˣ) (X Y : EvenPoints 𝒜 ℒ) : ⁅s • X, Y⁆ = s • ⁅X, Y⁆ := by
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    [simp; (simp only [Units.neg_smul, one_smul]; exact (bracketBilin 𝒜 ℒ).map_neg₂ X Y)]

private lemma bracket_units_smul (s : ℤˣ) (X Y : EvenPoints 𝒜 ℒ) : ⁅X, s • Y⁆ = s • ⁅X, Y⁆ := by
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    [simp; (simp only [Units.neg_smul, one_smul]; exact (bracketBilin 𝒜 ℒ X).map_neg Y)]

private lemma bracket_tmulG {i j : ZMod 2} {a : A} (ha : a ∈ 𝒜 i) {x : L} (hx : x ∈ ℒ i)
    {b : A} (hb : b ∈ 𝒜 j) {y : L} (hy : y ∈ ℒ j) : ⁅tmulG ha hx, tmulG hb hy⁆ =
      koszulSign i j • tmulG (SetLike.mul_mem_graded ha hb) (bracket_mem_grading hx hy) := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;> simp
  rfl
end
end BracketSection
end GradedRingBase

section SuperCommBase
variable {R A L : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜]
  [AddCommGroup L] [Module R L] {ℒ : ZMod 2 → Submodule R L}
  [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- Characteristic-free skew-symmetry `⁅X, Y⁆ = -⁅Y, X⁆` on `EvenPoints 𝒜 ℒ`. -/
theorem bracket_skew (X Y : EvenPoints 𝒜 ℒ) : ⁅X, Y⁆ = -⁅Y, X⁆ := by
  refine pure₂ (fun X Y ↦ ⁅X, Y⁆ = -⁅Y, X⁆)
    (fun _ _ _ h₁ h₂ ↦ by simp [add_bracket, bracket_add, h₁, h₂]; abel)
    (fun _ _ _ h₁ h₂ ↦ by simp [bracket_add, add_bracket, h₁, h₂]; abel)
    (fun i j a ha x hx b hb y hy ↦ ?_) X Y
  have hab : a * b = koszulSign i j • (b * a) := isSuperCommutative_iff.mp ‹_› i j a b ha hb
  have hxy : bracket ℒ x y = (-koszulSign i j) • bracket ℒ y x := by
    rw [Units.neg_smul, LieSuperalgebra.bracket_swap ℒ hx hy, neg_neg]
  have hmA := (add_comm i j) ▸ hab ▸ SetLike.mul_mem_graded ha hb
  have hmL := (add_comm i j) ▸ hxy ▸ bracket_mem_grading hx hy
  rw [bracket_tmulG, bracket_tmulG, tmulG_eq (add_comm i j) _ hmA _ hmL hab hxy,
    tmulG_smul_left (koszulSign i j) (SetLike.mul_mem_graded hb ha) hmA _,
    tmulG_smul_right (-koszulSign i j) _ (bracket_mem_grading hy hx) hmL, ← mul_smul,
    ← mul_smul, mul_neg, mul_assoc, koszulSign_mul_self, mul_one, koszulSign_comm,
    Units.neg_smul]

/-- Characteristic-free graded Jacobi identity `⁅X, ⁅Y, Z⁆⁆ = ⁅⁅X, Y⁆, Z⁆ + ⁅Y, ⁅X, Z⁆⁆`. -/
theorem bracket_leibniz (X Y Z : EvenPoints 𝒜 ℒ) : ⁅X, ⁅Y, Z⁆⁆ = ⁅⁅X, Y⁆, Z⁆ + ⁅Y, ⁅X, Z⁆⁆ := by
  refine pure₃ (fun X Y Z ↦ ⁅X, ⁅Y, Z⁆⁆ = ⁅⁅X, Y⁆, Z⁆ + ⁅Y, ⁅X, Z⁆⁆)
    (fun _ _ _ _ h₁ h₂ ↦ by simp [add_bracket, bracket_add, h₁, h₂]; abel)
    (fun _ _ _ _ h₁ h₂ ↦ by simp [bracket_add, add_bracket, h₁, h₂]; abel)
    (fun _ _ _ _ h₁ h₂ ↦ by simp [bracket_add, h₁, h₂]; abel)
    (fun i j k a ha x hx b hb y hy c hc z hz ↦ ?_) X Y Z
  simp only [bracket_tmulG, bracket_units_smul, units_smul_bracket, ← mul_smul]
  have hL1 := (add_assoc i j k) ▸ bracket_mem_grading (bracket_mem_grading hx hy) hz
  have hL2 : koszulSign i j • bracket ℒ y (bracket ℒ x z) ∈ ℒ (i + (j + k)) :=
    (add_left_comm i j k).symm ▸ (by rcases Int.units_eq_one_or (koszulSign i j) with h | h <;>
      simp [h, bracket_mem_grading hy (bracket_mem_grading hx hz)])
  have habc : a * (b * c) = koszulSign i j • (b * (a * c)) := by
    rw [← mul_assoc, isSuperCommutative_iff.mp ‹_› i j a b ha hb, Units.smul_def, smul_mul_assoc,
      mul_assoc, ← Units.smul_def]
  have hmA : koszulSign i j • (b * (a * c)) ∈ 𝒜 (j + (i + k)) :=
    (add_left_comm i j k) ▸ habc ▸ SetLike.mul_mem_graded ha (SetLike.mul_mem_graded hb hc)
  have hp1 : tmulG (SetLike.mul_mem_graded ha (SetLike.mul_mem_graded hb hc)) hL1 =
      tmulG (SetLike.mul_mem_graded (SetLike.mul_mem_graded ha hb) hc)
        (bracket_mem_grading (bracket_mem_grading hx hy) hz) :=
    tmulG_eq (add_assoc i j k).symm _ _ _ _ (mul_assoc _ _ _).symm rfl
  have hp2 : tmulG (SetLike.mul_mem_graded ha (SetLike.mul_mem_graded hb hc)) hL2 =
      tmulG (SetLike.mul_mem_graded hb (SetLike.mul_mem_graded ha hc))
        (bracket_mem_grading hy (bracket_mem_grading hx hz)) := by
    rw [tmulG_eq (add_left_comm i j k) _ hmA _ ((add_left_comm i j k) ▸ hL2) habc rfl,
      tmulG_smul_left (koszulSign i j) (SetLike.mul_mem_graded hb (SetLike.mul_mem_graded ha hc))
        hmA _,
      tmulG_smul_right (koszulSign i j) _ (bracket_mem_grading hy (bracket_mem_grading hx hz)) _,
      ← mul_smul, koszulSign_mul_self, one_smul]
  rw [tmulG_add_right _ _ hL1 hL2
      (by rw [LieSuperalgebra.bracket_bracket_left ℒ z hx hy, sub_add_cancel]),
    hp1, hp2, smul_add]; congr 1
  · simp only [koszulSign_add_right, koszulSign_add_left]; ac_rfl
  · simp only [koszulSign_add_right, koszulSign_comm j i]; ac_rfl

instance instLieRing [Invertible (2 : R)] : LieRing (EvenPoints 𝒜 ℒ) where
  add_lie := add_bracket; lie_add := bracket_add; leibniz_lie := bracket_leibniz
  lie_self X := by
    have h2 : (2 : R) • ⁅X, X⁆ = 0 := by
      rw [two_smul, ← add_neg_cancel ⁅X, X⁆]; nth_rw 2 [bracket_skew X X]
    rw [← one_smul R ⁅X, X⁆, ← invOf_mul_self (2 : R), mul_smul, h2, smul_zero]

instance instLieAlgebra [Invertible (2 : R)] : LieAlgebra R (EvenPoints 𝒜 ℒ) := ⟨bracket_smul⟩

/-- Right `↥(𝒜 0)`-linearity of the Lie bracket on `EvenPoints 𝒜 ℒ`. -/
theorem bracket_gradeZero_smul (c₀ : ↥(𝒜 0)) (X Y : EvenPoints 𝒜 ℒ) :
    ⁅X, c₀ • Y⁆ = c₀ • ⁅X, Y⁆ := by
  refine pure₂ (fun X Y ↦ ⁅X, c₀ • Y⁆ = c₀ • ⁅X, Y⁆)
    (fun _ _ _ h₁ h₂ ↦ by simp [add_bracket, smul_add, h₁, h₂])
    (fun _ _ _ h₁ h₂ ↦ by simp [smul_add, bracket_add, h₁, h₂])
    (fun i j a ha x hx b hb y hy ↦ ?_) X Y
  have hc (s : ℤˣ) (Z : EvenPoints 𝒜 ℒ) : c₀ • (s • Z) = s • (c₀ • Z) := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have hmul : a * ((c₀ : A) * b) = (c₀ : A) * (a * b) := by
    rw [← mul_assoc, (commute_of_mem_zero c₀.2 a).symm.eq, mul_assoc]
  rw [gradeZero_smul_tmulG, bracket_tmulG, bracket_tmulG, hc, gradeZero_smul_tmulG]
  exact congrArg (koszulSign i j • ·) (tmulG_eq rfl _ _ _ _ hmul rfl)

instance instLieAlgebraGradeZero [Invertible (2 : R)] : LieAlgebra ↥(𝒜 0) (EvenPoints 𝒜 ℒ) :=
  ⟨bracket_gradeZero_smul⟩
end SuperCommBase

/-! ### 3. Homogeneous Even Derivations -/

section Derivations
variable {R A L : Type*} [CommRing R] [Ring A] [Algebra R A] (𝒜 : ZMod 2 → Submodule R A)

/-- An even `R`-linear map preserving each `𝒜 i` and satisfying the untwisted Leibniz rule
is an even superderivation `IsSuperderivation 𝒜 0 d`. -/
theorem isSuperderivation_zero_of_leibniz {d : A →ₗ[R] A}
    (hd_mem : ∀ i x, x ∈ 𝒜 i → d x ∈ 𝒜 i) (hd_mul : ∀ a b : A, d (a * b) = d a * b + a * d b) :
    Superalgebra.IsSuperderivation 𝒜 0 d := by
  rw [Superalgebra.isSuperderivation_iff]
  exact ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ (add_zero i).symm ▸ hd_mem i x hx,
    fun _ a _ b ↦ by rw [Superalgebra.koszulSign_zero_left, one_smul]; exact hd_mul a b⟩

/-- Left multiplication by an odd element composed with an odd superderivation yields an even
superderivation when `𝒜` is supercommutative. -/
theorem isSuperderivation_zero_mulLeft_of_mem_one [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜]
    {u : A} (hu : u ∈ 𝒜 1) {δ : A →ₗ[R] A} (hδ : Superalgebra.IsSuperderivation 𝒜 1 δ) :
    Superalgebra.IsSuperderivation 𝒜 0 ((LinearMap.mulLeft R u).comp δ) := by
  refine isSuperderivation_zero_of_leibniz 𝒜 (fun i x hx ↦ ?_) (fun a b ↦ ?_)
  · change u * δ x ∈ 𝒜 i
    simpa only [show (1 : ZMod 2) + (i + 1) = i by rcases eq_zero_or_eq_one i with rfl | rfl <;>
      decide] using SetLike.mul_mem_graded hu (hδ.map_mem hx)
  · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    have ha := proj_zero_add_proj_one 𝒜 a
    have h0 := hδ.leibniz (proj_mem 𝒜 0 a) b; have h1 := hδ.leibniz (proj_mem 𝒜 1 a) b
    simp only [koszulSign_zero_right, koszulSign_one_one, one_smul, Units.neg_smul] at h0 h1
    conv_lhs => rw [← ha, add_mul, map_add, h0, h1]
    conv_rhs => rw [← ha, map_add, mul_add, add_mul, add_mul]
    simp only [mul_add, mul_neg, ← mul_assoc u]
    rw [(commute_of_mem_zero (proj_mem 𝒜 0 a) u).symm.eq, odd_mul_odd_comm hu (proj_mem 𝒜 1 a)]
    simp only [mul_assoc, neg_mul]; abel

variable [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜] [AddCommGroup L] [Module R L]
  (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
  [Invertible (2 : R)]

private def mapDerivLin (d : A →ₗ[R] A) (hd : ∀ i x, x ∈ 𝒜 i → d x ∈ 𝒜 i) :
    EvenPoints 𝒜 ℒ →ₗ[R] EvenPoints 𝒜 ℒ :=
  ⟨⟨fun X ↦
    ⟨((d.comp (𝒜 0).subtype).codRestrict (𝒜 0) fun x ↦ hd 0 x x.2).rTensor ↥(ℒ 0) X.evenPart,
     ((d.comp (𝒜 1).subtype).codRestrict (𝒜 1) fun x ↦ hd 1 x x.2).rTensor ↥(ℒ 1) X.oddPart⟩,
    fun _ _ ↦ by ext <;> simp [map_add]⟩, fun _ _ ↦ by ext <;> simp [map_smul]⟩

/-- Lift of an even `R`-superderivation `d` (`IsSuperderivation 𝒜 0 d`) to a `LieDerivation`. -/
def mapDeriv (d : A →ₗ[R] A) (hd : Superalgebra.IsSuperderivation 𝒜 0 d) :
    LieDerivation R (EvenPoints 𝒜 ℒ) (EvenPoints 𝒜 ℒ) where
  toLinearMap := mapDerivLin 𝒜 ℒ d fun i x hx ↦ by simpa only [add_zero] using hd.map_mem hx
  leibniz' X Y := by
    let hd_mem : ∀ i x, x ∈ 𝒜 i → d x ∈ 𝒜 i := fun i x hx ↦ (add_zero i) ▸ hd.map_mem hx
    have hleib (a b : A) : d (a * b) = d a * b + a * d b := by
      have ha := proj_zero_add_proj_one 𝒜 a
      have h0 := hd.leibniz (proj_mem 𝒜 0 a) b; have h1 := hd.leibniz (proj_mem 𝒜 1 a) b
      simp only [koszulSign_zero_left, one_smul] at h0 h1
      conv_lhs => rw [← ha, add_mul, map_add, h0, h1]
      conv_rhs => rw [← ha, map_add, add_mul, add_mul]
      abel
    set D := mapDerivLin 𝒜 ℒ d hd_mem
    have hD {i : ZMod 2} {a : A} (ha : a ∈ 𝒜 i) {x : L} (hx : x ∈ ℒ i) :
        D (tmulG ha hx) = tmulG (hd_mem i a ha) hx := by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> simp only [tmulG_zero, tmulG_one] <;> rfl
    have hplus : D ⁅X, Y⁆ = ⁅D X, Y⁆ + ⁅X, D Y⁆ := by
      refine pure₂ (fun X Y ↦ D ⁅X, Y⁆ = ⁅D X, Y⁆ + ⁅X, D Y⁆)
        (fun _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]; abel) (fun _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]; abel)
        (fun i j a ha x hx b hb y hy ↦ ?_) X Y
      have hDu (s : ℤˣ) (Z : EvenPoints 𝒜 ℒ) : D (s • Z) = s • D Z := by
        rcases Int.units_eq_one_or s with rfl | rfl <;> simp
      rw [bracket_tmulG, hDu, hD, hD, hD, bracket_tmulG, bracket_tmulG,
        tmulG_add_left _ (SetLike.mul_mem_graded (hd_mem i a ha) hb)
          (SetLike.mul_mem_graded ha (hd_mem j b hb)) (bracket_mem_grading hx hy) (hleib a b),
        smul_add]
    change D ⁅X, Y⁆ = ⁅X, D Y⁆ - ⁅Y, D X⁆
    rw [hplus, bracket_skew (D X) Y, add_comm, sub_eq_add_neg]

variable {𝒜 ℒ} (d : A →ₗ[R] A) (hd : Superalgebra.IsSuperderivation 𝒜 0 d)
@[simp, grind =] theorem mapDeriv_tmulEven (a₀ : ↥(𝒜 0)) (x₀ : ↥(ℒ 0)) :
    mapDeriv 𝒜 ℒ d hd (tmulEven 𝒜 ℒ a₀ x₀) =
      tmulEven 𝒜 ℒ ⟨d a₀, by simpa only [add_zero] using hd.map_mem a₀.2⟩ x₀ := by rfl

@[simp, grind =] theorem mapDeriv_tmulOdd (a₁ : ↥(𝒜 1)) (x₁ : ↥(ℒ 1)) :
    mapDeriv 𝒜 ℒ d hd (tmulOdd 𝒜 ℒ a₁ x₁) =
      tmulOdd 𝒜 ℒ ⟨d a₁, by simpa only [add_zero] using hd.map_mem a₁.2⟩ x₁ := by rfl

theorem mapDeriv_bracket (X Y : EvenPoints 𝒜 ℒ) :
    mapDeriv 𝒜 ℒ d hd ⁅X, Y⁆ = ⁅mapDeriv 𝒜 ℒ d hd X, Y⁆ + ⁅X, mapDeriv 𝒜 ℒ d hd Y⁆ := by
  rw [LieDerivation.apply_lie_eq_add, add_comm]
end Derivations

section CommRingDerivations
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Over a commutative superalgebra `A`, every grading-preserving `Derivation R A A` yields an
even superderivation `IsSuperderivation 𝒜 0 d`. -/
theorem isSuperderivation_of_derivation (𝒜 : ZMod 2 → Submodule R A)
    (d : Derivation R A A) (hd : ∀ i x, x ∈ 𝒜 i → d x ∈ 𝒜 i) :
    Superalgebra.IsSuperderivation 𝒜 0 (d : A →ₗ[R] A) :=
  isSuperderivation_zero_of_leibniz 𝒜 hd fun a b ↦ by
    change d (a * b) = d a * b + a * d b
    rw [d.leibniz, smul_eq_mul, smul_eq_mul, mul_comm a (d b), mul_comm b (d a), add_comm]

variable {L : Type*} (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜]
  [AddCommGroup L] [Module R L] (ℒ : ZMod 2 → Submodule R L)
  [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] [Invertible (2 : R)]

/-- Lift of a grading-preserving `Derivation R A A` to a `LieDerivation`. -/
def mapAlgebraDerivation (d : Derivation R A A) (hd : ∀ i x, x ∈ 𝒜 i → d x ∈ 𝒜 i) :
    LieDerivation R (EvenPoints 𝒜 ℒ) (EvenPoints 𝒜 ℒ) :=
  mapDeriv 𝒜 ℒ (d : A →ₗ[R] A) (isSuperderivation_of_derivation 𝒜 d hd)

variable (d : Derivation R A A) (hd : ∀ i x, x ∈ 𝒜 i → d x ∈ 𝒜 i)
theorem mapAlgebraDerivation_def : mapAlgebraDerivation 𝒜 ℒ d hd =
    mapDeriv 𝒜 ℒ (d : A →ₗ[R] A) (isSuperderivation_of_derivation 𝒜 d hd) := by rfl
variable {𝒜 ℒ}
@[simp, grind =] theorem mapAlgebraDerivation_tmulEven (a₀ : ↥(𝒜 0)) (x₀ : ↥(ℒ 0)) :
    mapAlgebraDerivation 𝒜 ℒ d hd (tmulEven 𝒜 ℒ a₀ x₀) =
      tmulEven 𝒜 ℒ ⟨d a₀, hd 0 a₀ a₀.2⟩ x₀ := by rfl

@[simp, grind =] theorem mapAlgebraDerivation_tmulOdd (a₁ : ↥(𝒜 1)) (x₁ : ↥(ℒ 1)) :
    mapAlgebraDerivation 𝒜 ℒ d hd (tmulOdd 𝒜 ℒ a₁ x₁) =
      tmulOdd 𝒜 ℒ ⟨d a₁, hd 1 a₁ a₁.2⟩ x₁ := by rfl

theorem mapAlgebraDerivation_bracket (X Y : EvenPoints 𝒜 ℒ) :
    mapAlgebraDerivation 𝒜 ℒ d hd ⁅X, Y⁆ =
      ⁅mapAlgebraDerivation 𝒜 ℒ d hd X, Y⁆ + ⁅X, mapAlgebraDerivation 𝒜 ℒ d hd Y⁆ :=
  mapDeriv_bracket _ _ X Y
end CommRingDerivations

/-! ### 4. Canonical Extension of Graded Invariant Bilinear Forms -/

section InducedForm
variable {R A L : Type*} [CommRing R] [Ring A] [Algebra R A] (𝒜 : ZMod 2 → Submodule R A)
  [SetLike.GradedMonoid 𝒜] [AddCommGroup L] [Module R L] (ℒ : ZMod 2 → Submodule R L)

private def formPiece (B : L →ₗ[R] L →ₗ[R] R) {i : ZMod 2} (h : i + i = 0) :
    (↥(𝒜 i) ⊗[R] ↥(ℒ i)) →ₗ[R] (↥(𝒜 i) ⊗[R] ↥(ℒ i)) →ₗ[R] ↥(𝒜 0) :=
  tensorScalarPair (mulTo 𝒜 h) (LinearMap.mk₂ R (fun (x y : ↥(ℒ i)) ↦ B (x : L) y)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))

/-- Canonical extension of `B : L →ₗ[R] L →ₗ[R] R` to an `R`-bilinear `↥(𝒜 0)`-valued form on
`EvenPoints 𝒜 ℒ`. -/
def inducedForm (B : L →ₗ[R] L →ₗ[R] R) : EvenPoints 𝒜 ℒ →ₗ[R] EvenPoints 𝒜 ℒ →ₗ[R] ↥(𝒜 0) :=
  LinearMap.mk₂ R (fun X Y ↦ formPiece 𝒜 ℒ B rfl X.1 Y.1 - formPiece 𝒜 ℒ B (by decide) X.2 Y.2)
    (fun _ _ _ ↦ by simp only [add_evenPart, add_oddPart, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp [smul_sub])
    (fun _ _ _ ↦ by simp only [add_evenPart, add_oddPart, map_add]; abel)
    (fun _ _ _ ↦ by simp [smul_sub])

variable {𝒜 ℒ} (B : L →ₗ[R] L →ₗ[R] R)
@[simp, grind =] theorem inducedForm_tmulEven_tmulEven (a₀ b₀ : ↥(𝒜 0)) (x₀ y₀ : ↥(ℒ 0)) :
    inducedForm 𝒜 ℒ B (tmulEven 𝒜 ℒ a₀ x₀) (tmulEven 𝒜 ℒ b₀ y₀) = B (x₀ : L) y₀ • (a₀ * b₀) :=
  by simp [inducedForm, formPiece]; rfl

@[simp, grind =] theorem inducedForm_tmulEven_tmulOdd (a₀ : ↥(𝒜 0)) (x₀ : ↥(ℒ 0))
    (b₁ : ↥(𝒜 1)) (y₁ : ↥(ℒ 1)) :
    inducedForm 𝒜 ℒ B (tmulEven 𝒜 ℒ a₀ x₀) (tmulOdd 𝒜 ℒ b₁ y₁) = 0 := by simp [inducedForm]

@[simp, grind =] theorem inducedForm_tmulOdd_tmulEven (a₁ : ↥(𝒜 1)) (x₁ : ↥(ℒ 1))
    (b₀ : ↥(𝒜 0)) (y₀ : ↥(ℒ 0)) :
    inducedForm 𝒜 ℒ B (tmulOdd 𝒜 ℒ a₁ x₁) (tmulEven 𝒜 ℒ b₀ y₀) = 0 := by simp [inducedForm]

@[simp, grind =] theorem inducedForm_tmulOdd_tmulOdd (a₁ b₁ : ↥(𝒜 1)) (x₁ y₁ : ↥(ℒ 1)) :
    inducedForm 𝒜 ℒ B (tmulOdd 𝒜 ℒ a₁ x₁) (tmulOdd 𝒜 ℒ b₁ y₁) =
      -(B (x₁ : L) y₁ • ⟨(a₁ : A) * b₁, odd_mul_odd_mem_zero a₁.2 b₁.2⟩) := by
  simp [inducedForm, formPiece]; rfl

/-- Left `↥(𝒜 0)`-linearity of `inducedForm`. -/
theorem inducedForm_smul_left (c₀ : ↥(𝒜 0)) (X Y : EvenPoints 𝒜 ℒ) :
    inducedForm 𝒜 ℒ B (c₀ • X) Y = c₀ * inducedForm 𝒜 ℒ B X Y := by
  refine pure₂ (fun X Y ↦ inducedForm 𝒜 ℒ B (c₀ • X) Y = c₀ * inducedForm 𝒜 ℒ B X Y)
    (fun _ _ _ h₁ h₂ ↦ by simp [smul_add, h₁, h₂, mul_add])
    (fun _ _ _ h₁ h₂ ↦ by simp [h₁, h₂, mul_add]) (fun i j _ _ _ _ _ _ _ _ ↦ ?_) X Y
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    [simp [mul_assoc, Algebra.mul_smul_comm]; simp; simp;
      (simp only [tmulG_one, gradeZero_smul_tmulOdd, inducedForm_tmulOdd_tmulOdd, mul_neg]
       rw [Algebra.mul_smul_comm]; congr 2; exact Subtype.ext (mul_assoc _ _ _))]

/-- Lie-invariance of `inducedForm 𝒜 ℒ B` for super-invariant `B`. -/
theorem inducedForm_invariant [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] {B}
    (hinv : ∀ x y z : L, B (bracket ℒ x y) z = B x (bracket ℒ y z)) (X Y Z : EvenPoints 𝒜 ℒ) :
    inducedForm 𝒜 ℒ B ⁅X, Y⁆ Z = inducedForm 𝒜 ℒ B X ⁅Y, Z⁆ := by
  refine pure₃ (fun X Y Z ↦ inducedForm 𝒜 ℒ B ⁅X, Y⁆ Z = inducedForm 𝒜 ℒ B X ⁅Y, Z⁆)
    (fun _ _ _ _ h₁ h₂ ↦ by simp [add_bracket, h₁, h₂])
    (fun _ _ _ _ h₁ h₂ ↦ by simp [add_bracket, bracket_add, h₁, h₂])
    (fun _ _ _ _ h₁ h₂ ↦ by simp [bracket_add, h₁, h₂])
    (fun i j k _ _ _ _ _ _ _ _ _ _ _ _ ↦ ?_) X Y Z
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;> { apply Subtype.ext; simp [hinv, mul_assoc] }
end InducedForm

section InducedFormProps
variable {R A L : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜]
  [AddCommGroup L] [Module R L] {ℒ : ZMod 2 → Submodule R L} (B : L →ₗ[R] L →ₗ[R] R)

/-- Right `↥(𝒜 0)`-linearity of `inducedForm`. -/
theorem inducedForm_smul_right (c₀ : ↥(𝒜 0)) (X Y : EvenPoints 𝒜 ℒ) :
    inducedForm 𝒜 ℒ B X (c₀ • Y) = c₀ * inducedForm 𝒜 ℒ B X Y := by
  refine pure₂ (fun X Y ↦ inducedForm 𝒜 ℒ B X (c₀ • Y) = c₀ * inducedForm 𝒜 ℒ B X Y)
    (fun _ _ _ h₁ h₂ ↦ by simp [h₁, h₂, mul_add])
    (fun _ _ _ h₁ h₂ ↦ by simp [smul_add, h₁, h₂, mul_add]) (fun i j a _ _ _ _ _ _ _ ↦ ?_) X Y
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    [simp [mul_left_comm, Algebra.mul_smul_comm]; simp; simp;
      (simp only [tmulG_one, gradeZero_smul_tmulOdd, inducedForm_tmulOdd_tmulOdd, mul_neg]
       rw [Algebra.mul_smul_comm]; congr 2; exact Subtype.ext (by
         change a * ((c₀ : A) * _) = (c₀ : A) * (a * _)
         rw [← mul_assoc, (commute_of_mem_zero c₀.2 a).symm.eq, mul_assoc]))]

/-- `inducedForm` bundled as a `↥(𝒜 0)`-bilinear map. -/
def inducedFormGradeZero : EvenPoints 𝒜 ℒ →ₗ[↥(𝒜 0)] EvenPoints 𝒜 ℒ →ₗ[↥(𝒜 0)] ↥(𝒜 0) :=
  LinearMap.mk₂ ↥(𝒜 0) (fun X Y ↦ inducedForm 𝒜 ℒ B X Y) (fun _ _ _ ↦ by simp)
    (inducedForm_smul_left B) (fun _ _ _ ↦ by simp) (inducedForm_smul_right B)

@[simp, grind =] theorem inducedFormGradeZero_apply (X Y : EvenPoints 𝒜 ℒ) :
    inducedFormGradeZero B X Y = inducedForm 𝒜 ℒ B X Y := by rfl

/-- Symmetry of `inducedForm 𝒜 ℒ B` for supersymmetric `B`. -/
theorem inducedForm_symm {B}
    (hsym : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j → B x y = koszulSign i j • B y x)
    (X Y : EvenPoints 𝒜 ℒ) : inducedForm 𝒜 ℒ B X Y = inducedForm 𝒜 ℒ B Y X := by
  refine pure₂ (fun X Y ↦ inducedForm 𝒜 ℒ B X Y = inducedForm 𝒜 ℒ B Y X)
    (fun _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ h₁ h₂ ↦ by simp [h₁, h₂])
    (fun i j a ha x hx b hb y hy ↦ ?_) X Y
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    simp only [tmulG_zero, tmulG_one, inducedForm_tmulEven_tmulEven,
      inducedForm_tmulEven_tmulOdd, inducedForm_tmulOdd_tmulEven, inducedForm_tmulOdd_tmulOdd]
  · rw [mul_comm (⟨a, ha⟩ : ↥(𝒜 0)), show B x y = B y x by simpa using hsym hx hy]
  · rw [show B x y = -B y x by simpa using hsym hx hy, neg_smul]; congr 1; exact Subtype.ext (by
      change -(B y x • (a * b)) = B y x • (b * a); rw [odd_mul_odd_comm ha hb, smul_neg, neg_neg])
end InducedFormProps

/-! ### 5. Non-Vacuity and Koszul-Sign Witness -/

section Witness
universe u

@[instance_reducible] private def superHeisenberg3 (R : Type u) [CommRing R] :
    LieSuperalgebra R (prodGrading R R (R × R)) where
  bracket := LinearMap.mk₂ R (fun x y ↦ (x.2.1 * y.2.2 + x.2.2 * y.2.1, (0, 0)))
    (fun _ _ _ ↦ Prod.ext (by dsimp; ring) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp [smul_eq_mul]; ring) (by simp))
    (fun _ _ _ ↦ Prod.ext (by dsimp; ring) (by simp))
    (fun _ _ _ ↦ Prod.ext (by simp [smul_eq_mul]; ring) (by simp))
  bracket_mem_grading := by
    rintro i j _ _ hx hy; rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp_all [mem_prodGrading_zero_iff, mem_prodGrading_one_iff,
        show (1 : ZMod 2) + 1 = 0 by decide]
  bracket_skew := by
    rintro i j _ _ hx hy; rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp_all [mem_prodGrading_zero_iff, koszulSign_one_one]; ring
  bracket_jacobi := by
    rintro i j _ _ _ _ _
    rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> ext <;> simp [h]

/-- Non-vacuity and Koszul sign witness over `ExteriorAlgebra R (R × R)` and
the `3`-dimensional super-Heisenberg Lie superalgebra. -/
theorem exists_evenPoints_koszulSign_witness (R : Type u) [CommRing R] [Invertible (2 : R)]
    [Nontrivial R] :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra R A) (𝒜 : ZMod 2 → Submodule R A)
      (_ : GradedAlgebra 𝒜) (_ : IsSuperCommutative 𝒜)
      (L : Type u) (_ : AddCommGroup L) (_ : Module R L) (ℒ : ZMod 2 → Submodule R L)
      (_ : DirectSum.Decomposition ℒ) (_ : LieSuperalgebra R ℒ)
      (X Y : EvenPoints 𝒜 ℒ) (a₀ : ↥(𝒜 0)) (x₀ : ↥(ℒ 0))
      (d : A →ₗ[R] A) (hd : Superalgebra.IsSuperderivation 𝒜 0 d) (B : L →ₗ[R] L →ₗ[R] R),
      (∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j → B x y = koszulSign i j • B y x) ∧
      (∀ x y z : L, B (bracket ℒ x y) z = B x (bracket ℒ y z)) ∧
      ⁅X, Y⁆ = -tmulEven 𝒜 ℒ a₀ x₀ ∧ ⁅X, Y⁆ ≠ tmulEven 𝒜 ℒ a₀ x₀ ∧
      mapDeriv 𝒜 ℒ d hd ⁅X, Y⁆ = -tmulEven 𝒜 ℒ a₀ x₀ ∧
      inducedForm 𝒜 ℒ B X Y = -a₀ ∧ inducedForm 𝒜 ℒ B X Y ≠ a₀ ∧
      inducedForm 𝒜 ℒ B X Y = inducedForm 𝒜 ℒ B Y X := by
  let A := ExteriorAlgebra R (R × R)
  let 𝒜 := CliffordAlgebra.evenOdd (0 : QuadraticForm R (R × R))
  let L := R × (R × R); let ℒ := prodGrading R R (R × R); let instL := superHeisenberg3 R
  let θ₀ : ↥(𝒜 1) := ⟨grassmannTheta0 R, grassmannTheta0_mem_one R⟩
  let θ₁ : ↥(𝒜 1) := ⟨grassmannTheta1 R, grassmannTheta1_mem_one R⟩
  let e : ↥(ℒ 1) := ⟨(0, 1, 0), (mem_prodGrading_one_iff R R (R × R)).mpr rfl⟩
  let f : ↥(ℒ 1) := ⟨(0, 0, 1), (mem_prodGrading_one_iff R R (R × R)).mpr rfl⟩
  let x₀ : ↥(ℒ 0) := ⟨(1, 0, 0), (mem_prodGrading_zero_iff R R (R × R)).mpr rfl⟩
  let a₀ := grassmannTheta01Even R; let X := tmulOdd 𝒜 ℒ θ₀ e; let Y := tmulOdd 𝒜 ℒ θ₁ f
  let d : A →ₗ[R] A := (LinearMap.mulLeft R (grassmannTheta0 R)).comp
    (CliffordAlgebra.contractLeft (LinearMap.fst R R R))
  have hd := isSuperderivation_zero_mulLeft_of_mem_one 𝒜 (grassmannTheta0_mem_one R)
    (isSuperderivation_contractLeft (LinearMap.fst R R R))
  let B : (R × (R × R)) →ₗ[R] (R × (R × R)) →ₗ[R] R := LinearMap.mk₂ R
    (fun x y ↦ x.2.1 * y.2.2 - x.2.2 * y.2.1) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by simp [smul_eq_mul]; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by simp [smul_eq_mul]; ring)
  have hsym : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j → B x y = koszulSign i j • B y x := by
    rintro i j ⟨_, _, _⟩ ⟨_, _, _⟩ hx hy
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      [(rw [mem_prodGrading_zero_iff] at hx; simp [B, Prod.mk.inj hx]);
       (rw [mem_prodGrading_zero_iff] at hx; simp [B, Prod.mk.inj hx]);
       (rw [mem_prodGrading_zero_iff] at hy; simp [B, Prod.mk.inj hy]);
       (rw [koszulSign_one_one, Units.neg_smul, one_smul]; dsimp [B]; ring)]
  have hinv (x y z : L) : B (bracket ℒ x y) z = B x (bracket ℒ y z) := by
    change B (x.2.1 * y.2.2 + x.2.2 * y.2.1, (0, 0)) z =
      B x (y.2.1 * z.2.2 + y.2.2 * z.2.1, (0, 0)); simp [B]
  have hθ : (⟨(θ₀ : A) * θ₁, odd_mul_odd_mem_zero θ₀.2 θ₁.2⟩ : ↥(𝒜 0)) = a₀ :=
    Subtype.ext (by dsimp [θ₀, θ₁, a₀]; rw [grassmannTheta01_def])
  have hbr : ⁅X, Y⁆ = -tmulEven 𝒜 ℒ a₀ x₀ := by
    simp only [X, Y, bracket_tmulOdd_tmulOdd]; exact congrArg (-·) (congrArg₂ (tmulEven 𝒜 ℒ) hθ
      (Subtype.ext (by change ((1 : R) * 1 + 0 * 0, (0, 0)) = (1, (0, 0)); simp)))
  have hne_base : tmulEven 𝒜 ℒ a₀ x₀ ≠ 0 := fun h0 ↦ grassmannTheta01Even_ne_zero R (by
    let pL : ↥(ℒ 0) →ₗ[R] R := ⟨⟨fun v ↦ (v : L).1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    simpa [pL, x₀, a₀] using congrArg
      (TensorProduct.rid R ↥(𝒜 0) ∘ LinearMap.lTensor ↥(𝒜 0) pL ∘ EvenPoints.evenPart) h0)
  have hne_neg : ∀ {M : Type u} [AddCommGroup M] [Module R M] {v : M}, v ≠ 0 → -v ≠ v := by
    intro M _ _ v hv h
    have h2 : (2 : R) • v = 0 := by rw [two_smul]; nth_rw 1 [← h]; rw [neg_add_cancel]
    exact hv (by rw [← one_smul R v, ← invOf_mul_self (2 : R), mul_smul, h2, smul_zero])
  have hder : mapDeriv 𝒜 ℒ d hd ⁅X, Y⁆ = -tmulEven 𝒜 ℒ a₀ x₀ := by
    rw [hbr, map_neg, mapDeriv_tmulEven]; congr 2; exact Subtype.ext (by
      simp only [d, a₀, LinearMap.comp_apply, LinearMap.mulLeft_apply, coe_grassmannTheta01Even]
      rw [contractLeft_fst_grassmannTheta01, grassmannTheta01_def])
  have hform : inducedForm 𝒜 ℒ B X Y = -a₀ := by simp [X, Y, B, e, f, hθ]
  exact ⟨A, inferInstance, inferInstance, 𝒜, inferInstance, inferInstance, L, inferInstance,
    inferInstance, ℒ, inferInstance, instL, X, Y, a₀, x₀, d, hd, B, hsym, hinv, hbr,
    hbr ▸ hne_neg hne_base, hder, hform, hform ▸ hne_neg (grassmannTheta01Even_ne_zero R),
    inducedForm_symm hsym X Y⟩
end Witness

end EvenPoints
end LieSuperalgebra
