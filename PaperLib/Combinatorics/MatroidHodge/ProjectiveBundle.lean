module

public import PaperLib.Combinatorics.MatroidHodge.KahlerTensor

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Order.OrderClosed
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Projective-Bundle Extension of the Kähler Package

For a finite-piece commutative `ℝ`-algebra `A` with top degree `d`, degree map `degA`, and a
degree-`1` class `β ∈ 𝒜 1`, constructs the rank-`2` quadratic extension
`ProjBundle β ≃ A[t]/(t^2 - β t)` (representing `A ⊕ A[-1]`) and proves that if `(A, 𝒜, d, degA,
ℓ)` satisfies the Kähler package, then for all sufficiently small `ε > 0`,
`(ProjBundle β, projBundlePiece 𝒜 hβ, d + 1, projBundleDeg, ⟨ℓ, ε • 1⟩)` satisfies the Kähler
package.

## Main declarations
- `GradedAlgebra.ProjBundle`, `GradedAlgebra.projBundleLift`
- `GradedAlgebra.projBundlePiece`, `GradedAlgebra.projBundleDeg`, `GradedAlgebra.projBundleClass`
- `GradedAlgebra.satisfiesPoincareDuality_projBundle`
- `GradedAlgebra.exists_pos_lt_satisfiesKahlerPackage_projBundle`
-/

@[expose] public section

open Filter Topology

namespace GradedAlgebra

/-! ### 1. Isotropic Subspace Signature Lemma -/

section IsotropicSignature

/-- On a `2n`-dimensional real space, any nondegenerate symmetric bilinear form vanishing on an
`n`-dimensional subspace has balanced signature `(sigPos, sigNeg) = (n, n)`. -/
theorem sigPos_and_sigNeg_eq_of_isotropic {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) {U : Submodule ℝ V}
    (hdim : 2 * Module.finrank ℝ U = Module.finrank ℝ V)
    (hiso : ∀ u ∈ U, B u u = 0) :
    sigPos B.toQuadraticMap = Module.finrank ℝ U ∧
    sigNeg B.toQuadraticMap = Module.finrank ℝ U := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have hQnd : B.toQuadraticMap.Nondegenerate :=
    hnd.toQuadraticMap (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ hB.eq y x)
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate B.toQuadraticMap hQnd
  obtain ⟨P, hPdim, hPpos⟩ :=
    QuadraticForm.exists_submodule_finrank_eq_sigPos_and_posDef B.toQuadraticMap
  obtain ⟨N, hNdim, hNneg⟩ :=
    QuadraticForm.exists_submodule_finrank_eq_sigNeg_and_negDef B.toQuadraticMap
  have hUP : U ⊓ P = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxU, hxP⟩
    rw [Submodule.mem_bot]
    by_contra hx0
    have h1 : B x x = 0 := hiso x hxU
    have h2 : 0 < B x x := hPpos ⟨x, hxP⟩ (fun h ↦ hx0 (congrArg Subtype.val h))
    linarith
  have hUN : U ⊓ N = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxU, hxN⟩
    rw [Submodule.mem_bot]
    by_contra hx0
    have h1 : B x x = 0 := hiso x hxU
    have h2 : 0 < -(B x x) := hNneg ⟨x, hxN⟩ (fun h ↦ hx0 (congrArg Subtype.val h))
    linarith
  have hleP : Module.finrank ℝ U + Module.finrank ℝ P ≤ Module.finrank ℝ V := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U P
    rw [hUP, finrank_bot, add_zero] at h
    rw [← h]
    exact Submodule.finrank_le (U ⊔ P)
  have hleN : Module.finrank ℝ U + Module.finrank ℝ N ≤ Module.finrank ℝ V := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U N
    rw [hUN, finrank_bot, add_zero] at h
    rw [← h]
    exact Submodule.finrank_le (U ⊔ N)
  omega

end IsotropicSignature

/-! ### 2. Quadratic Extension Algebra `ProjBundle β ≃ A[t]/(t^2 - β t)` -/

section ProjBundleAlgebra

/-- Elements `a + b · t` of the quadratic extension `A[t] / (t^2 - β t)`. -/
@[ext]
structure ProjBundle {A : Type*} (β : A) where
  /-- Constant coefficient `a`. -/
  fst : A
  /-- Linear coefficient `b` of the bundle generator `t`. -/
  snd : A

variable {A : Type*} [CommRing A] {β : A}

instance instZeroProjBundle : Zero (ProjBundle β) := ⟨⟨0, 0⟩⟩

instance instOneProjBundle : One (ProjBundle β) := ⟨⟨1, 0⟩⟩

instance instAddProjBundle : Add (ProjBundle β) :=
  ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

instance instNegProjBundle : Neg (ProjBundle β) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

instance instSubProjBundle : Sub (ProjBundle β) :=
  ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

instance instMulProjBundle : Mul (ProjBundle β) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst, x.fst * y.snd + x.snd * y.fst + β * (x.snd * y.snd)⟩⟩

instance instNSMulProjBundle : SMul ℕ (ProjBundle β) :=
  ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩

instance instZSMulProjBundle : SMul ℤ (ProjBundle β) :=
  ⟨fun z x ↦ ⟨z • x.fst, z • x.snd⟩⟩

instance instNatCastProjBundle : NatCast (ProjBundle β) := ⟨fun n ↦ ⟨n, 0⟩⟩

instance instIntCastProjBundle : IntCast (ProjBundle β) := ⟨fun z ↦ ⟨z, 0⟩⟩

@[simp] lemma ProjBundle.zero_fst : (0 : ProjBundle β).fst = 0 := rfl

@[simp] lemma ProjBundle.zero_snd : (0 : ProjBundle β).snd = 0 := rfl

@[simp] lemma ProjBundle.one_fst : (1 : ProjBundle β).fst = 1 := rfl

@[simp] lemma ProjBundle.one_snd : (1 : ProjBundle β).snd = 0 := rfl

@[simp] lemma ProjBundle.add_fst (x y : ProjBundle β) : (x + y).fst = x.fst + y.fst := rfl

@[simp] lemma ProjBundle.add_snd (x y : ProjBundle β) : (x + y).snd = x.snd + y.snd := rfl

@[simp] lemma ProjBundle.neg_fst (x : ProjBundle β) : (-x).fst = -x.fst := rfl

@[simp] lemma ProjBundle.neg_snd (x : ProjBundle β) : (-x).snd = -x.snd := rfl

@[simp] lemma ProjBundle.sub_fst (x y : ProjBundle β) : (x - y).fst = x.fst - y.fst := rfl

@[simp] lemma ProjBundle.sub_snd (x y : ProjBundle β) : (x - y).snd = x.snd - y.snd := rfl

@[simp] lemma ProjBundle.mul_fst (x y : ProjBundle β) : (x * y).fst = x.fst * y.fst := rfl

@[simp] lemma ProjBundle.mul_snd (x y : ProjBundle β) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst + β * (x.snd * y.snd) := rfl

@[simp] lemma ProjBundle.nsmul_fst (n : ℕ) (x : ProjBundle β) : (n • x).fst = n • x.fst := rfl

@[simp] lemma ProjBundle.nsmul_snd (n : ℕ) (x : ProjBundle β) : (n • x).snd = n • x.snd := rfl

@[simp] lemma ProjBundle.zsmul_fst (z : ℤ) (x : ProjBundle β) : (z • x).fst = z • x.fst := rfl

@[simp] lemma ProjBundle.zsmul_snd (z : ℤ) (x : ProjBundle β) : (z • x).snd = z • x.snd := rfl

instance instCommRingProjBundle : CommRing (ProjBundle β) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> simp
  nsmul_succ n a := by ext <;> exact succ_nsmul _ n
  zsmul := (· • ·)
  zsmul_zero' a := by ext <;> simp
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  natCast_zero := by ext <;> simp [NatCast.natCast]
  natCast_succ n := by ext <;> simp [NatCast.natCast]
  intCast_ofNat n := by
    ext
    · exact Int.cast_natCast n
    · rfl
  intCast_negSucc n := by
    ext
    · exact Int.cast_negSucc n
    · change (0 : A) = -(0 : A); simp

variable [Algebra ℝ A]

instance instSMulRealProjBundle : SMul ℝ (ProjBundle β) :=
  ⟨fun r x ↦ ⟨r • x.fst, r • x.snd⟩⟩

@[simp] lemma ProjBundle.smul_fst (r : ℝ) (x : ProjBundle β) : (r • x).fst = r • x.fst := rfl

@[simp] lemma ProjBundle.smul_snd (r : ℝ) (x : ProjBundle β) : (r • x).snd = r • x.snd := rfl

instance instAlgebraRealProjBundle : Algebra ℝ (ProjBundle β) where
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap ℝ A r, 0⟩
      map_one' := by ext <;> simp
      map_mul' := fun r s ↦ by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun r s ↦ by ext <;> simp }
  commutes' _ _ := mul_comm _ _
  smul_def' r x := by ext <;> simp [Algebra.smul_def]

/-- Universal property of `ProjBundle β`: an `ℝ`-algebra map `f : A →ₐ[ℝ] B` together with
`t : B` satisfying `t * t = f β * t` induces `ProjBundle β →ₐ[ℝ] B` sending
`⟨a, b⟩ ↦ f a + f b * t`. -/
def projBundleLift {B : Type*} [CommRing B] [Algebra ℝ B]
    (f : A →ₐ[ℝ] B) (t : B) (ht : t * t = f β * t) : ProjBundle β →ₐ[ℝ] B where
  toFun x := f x.fst + f x.snd * t
  map_one' := by simp
  map_mul' x y := by
    simp only [ProjBundle.mul_fst, ProjBundle.mul_snd, map_mul, map_add]
    calc f x.fst * f y.fst + (f x.fst * f y.snd + f x.snd * f y.fst +
            f β * (f x.snd * f y.snd)) * t
        = f x.fst * f y.fst + f x.fst * (f y.snd * t) + f x.snd * t * f y.fst +
            (f x.snd * f y.snd) * (f β * t) := by ring
      _ = f x.fst * f y.fst + f x.fst * (f y.snd * t) + f x.snd * t * f y.fst +
            (f x.snd * f y.snd) * (t * t) := by rw [← ht]
      _ = (f x.fst + f x.snd * t) * (f y.fst + f y.snd * t) := by ring
  map_zero' := by simp
  map_add' x y := by simp only [ProjBundle.add_fst, ProjBundle.add_snd, map_add]; ring
  commutes' r := by change f (algebraMap ℝ A r) + f 0 * t = algebraMap ℝ B r; simp

@[simp]
lemma projBundleLift_apply {B : Type*} [CommRing B] [Algebra ℝ B]
    (f : A →ₐ[ℝ] B) (t : B) (ht : t * t = f β * t) (x : ProjBundle β) :
    projBundleLift f t ht x = f x.fst + f x.snd * t := rfl

end ProjBundleAlgebra

/-! ### 3. Grading, Degree Map, and Poincaré Duality on `ProjBundle β` -/

section ProjBundleGrading

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Degree-`k` homogeneous piece of `ProjBundle β`: `𝒜 0 × {0}` for `k = 0`, and
`𝒜 (k' + 1) × 𝒜 k'` for `k = k' + 1`. -/
def projBundlePiece (𝒜 : ℕ → Submodule ℝ A) {β : A} (_hβ : β ∈ 𝒜 1) :
    ℕ → Submodule ℝ (ProjBundle β)
  | 0 =>
    { carrier := {x | x.fst ∈ 𝒜 0 ∧ x.snd = 0}
      add_mem' := fun hx hy ↦ ⟨Submodule.add_mem _ hx.1 hy.1, by simp [hx.2, hy.2]⟩
      zero_mem' := ⟨Submodule.zero_mem _, rfl⟩
      smul_mem' := fun r _ hx ↦ ⟨Submodule.smul_mem _ r hx.1, by simp [hx.2]⟩ }
  | k + 1 =>
    { carrier := {x | x.fst ∈ 𝒜 (k + 1) ∧ x.snd ∈ 𝒜 k}
      add_mem' := fun hx hy ↦ ⟨Submodule.add_mem _ hx.1 hy.1, Submodule.add_mem _ hx.2 hy.2⟩
      zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
      smul_mem' := fun r _ hx ↦ ⟨Submodule.smul_mem _ r hx.1, Submodule.smul_mem _ r hx.2⟩ }

instance instGradedMonoidProjBundlePiece (𝒜 : ℕ → Submodule ℝ A) [SetLike.GradedMonoid 𝒜]
    {β : A} (hβ : β ∈ 𝒜 1) : SetLike.GradedMonoid (projBundlePiece 𝒜 hβ) where
  one_mem := ⟨SetLike.GradedOne.one_mem, rfl⟩
  mul_mem {i j x y} hx hy := by
    cases i with
    | zero =>
      cases j with
      | zero =>
        exact ⟨SetLike.GradedMul.mul_mem hx.1 hy.1, by simp [hx.2, hy.2]⟩
      | succ j' =>
        have h1 : x.fst * y.fst ∈ 𝒜 (0 + (j' + 1)) := SetLike.GradedMul.mul_mem hx.1 hy.1
        have h2 : x.fst * y.snd ∈ 𝒜 (0 + j') := SetLike.GradedMul.mul_mem hx.1 hy.2
        exact ⟨by simpa [zero_add] using h1,
          by simpa [ProjBundle.mul_snd, hx.2, zero_add] using h2⟩
    | succ i' =>
      cases j with
      | zero =>
        have h1 : x.fst * y.fst ∈ 𝒜 ((i' + 1) + 0) := SetLike.GradedMul.mul_mem hx.1 hy.1
        have h2 : x.snd * y.fst ∈ 𝒜 (i' + 0) := SetLike.GradedMul.mul_mem hx.2 hy.1
        exact ⟨by simpa using h1, by simpa [ProjBundle.mul_snd, hy.2] using h2⟩
      | succ j' =>
        change x.fst * y.fst ∈ 𝒜 (i' + 1 + (j' + 1)) ∧
          x.fst * y.snd + x.snd * y.fst + β * (x.snd * y.snd) ∈ 𝒜 (i' + 1 + j')
        refine ⟨SetLike.GradedMul.mul_mem hx.1 hy.1,
          Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_⟩
        · exact SetLike.GradedMul.mul_mem hx.1 hy.2
        · have h := SetLike.GradedMul.mul_mem hx.2 hy.1
          rwa [show i' + (j' + 1) = i' + 1 + j' by omega] at h
        · have h := SetLike.GradedMul.mul_mem hβ (SetLike.GradedMul.mul_mem hx.2 hy.2)
          rwa [show 1 + (i' + j') = i' + 1 + j' by omega] at h

/-- Linear equivalence `𝒜 0 ≃ₗ[ℝ] projBundlePiece 𝒜 hβ 0`. -/
def projBundlePieceZeroEquiv (𝒜 : ℕ → Submodule ℝ A) {β : A} (hβ : β ∈ 𝒜 1) :
    𝒜 0 ≃ₗ[ℝ] projBundlePiece 𝒜 hβ 0 where
  toFun a := ⟨⟨a.1, 0⟩, a.2, rfl⟩
  invFun x := ⟨x.1.fst, x.2.1⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  left_inv _ := by ext; rfl
  right_inv x := by
    ext
    · rfl
    · exact x.2.2.symm

/-- Linear equivalence `𝒜 (k + 1) × 𝒜 k ≃ₗ[ℝ] projBundlePiece 𝒜 hβ (k + 1)`. -/
def projBundlePieceSuccEquiv (𝒜 : ℕ → Submodule ℝ A) {β : A} (hβ : β ∈ 𝒜 1) (k : ℕ) :
    (𝒜 (k + 1) × 𝒜 k) ≃ₗ[ℝ] projBundlePiece 𝒜 hβ (k + 1) where
  toFun p := ⟨⟨p.1.1, p.2.1⟩, p.1.2, p.2.2⟩
  invFun x := (⟨x.1.fst, x.2.1⟩, ⟨x.1.snd, x.2.2⟩)
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl

instance instFiniteDimensionalProjBundlePiece (𝒜 : ℕ → Submodule ℝ A)
    [∀ k, FiniteDimensional ℝ (𝒜 k)] {β : A} (hβ : β ∈ 𝒜 1) (k : ℕ) :
    FiniteDimensional ℝ (projBundlePiece 𝒜 hβ k) := by
  cases k with
  | zero => exact (projBundlePieceZeroEquiv 𝒜 hβ).finiteDimensional
  | succ k => exact (projBundlePieceSuccEquiv 𝒜 hβ k).finiteDimensional

lemma projBundlePiece_eq_bot_of_gt (𝒜 : ℕ → Submodule ℝ A) {β : A} (hβ : β ∈ 𝒜 1) {d : ℕ}
    (hvan : ∀ k, d < k → 𝒜 k = ⊥) {k : ℕ} (hk : d + 1 < k) :
    projBundlePiece 𝒜 hβ k = ⊥ := by
  cases k with
  | zero => omega
  | succ k =>
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have h1 : x.fst = 0 := by
      have h := hx.1; rwa [hvan (k + 1) (by omega), Submodule.mem_bot] at h
    have h2 : x.snd = 0 := by
      have h := hx.2; rwa [hvan k (by omega), Submodule.mem_bot] at h
    ext <;> assumption

/-- Top-degree map on `ProjBundle β`: projects to the `t`-coefficient and applies `degA`. -/
def projBundleDeg (𝒜 : ℕ → Submodule ℝ A) {β : A} (hβ : β ∈ 𝒜 1) (d : ℕ)
    (degA : 𝒜 d →ₗ[ℝ] ℝ) : projBundlePiece 𝒜 hβ (d + 1) →ₗ[ℝ] ℝ where
  toFun x := degA ⟨x.1.snd, x.2.2⟩
  map_add' x y := map_add degA ⟨x.1.snd, x.2.2⟩ ⟨y.1.snd, y.2.2⟩
  map_smul' r x := map_smul degA r ⟨x.1.snd, x.2.2⟩

/-- Perturbed hyperplane class `ℓ + ε · t` in `ProjBundle β`. -/
def projBundleClass {β : A} (ℓ : A) (ε : ℝ) : ProjBundle β := ⟨ℓ, algebraMap ℝ A ε⟩

lemma projBundleClass_mem_one (𝒜 : ℕ → Submodule ℝ A) [SetLike.GradedMonoid 𝒜]
    {β : A} (hβ : β ∈ 𝒜 1) {ℓ : A} (hℓ : ℓ ∈ 𝒜 1) (ε : ℝ) :
    projBundleClass (β := β) ℓ ε ∈ projBundlePiece 𝒜 hβ 1 := by
  refine ⟨hℓ, ?_⟩
  change algebraMap ℝ A ε ∈ 𝒜 0
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ ε SetLike.GradedOne.one_mem

/-- **Poincaré Duality for `ProjBundle β`**: inherited from Poincaré duality on
`(A, 𝒜, d, degA)`. -/
theorem satisfiesPoincareDuality_projBundle (𝒜 : ℕ → Submodule ℝ A) [SetLike.GradedMonoid 𝒜]
    [∀ k, FiniteDimensional ℝ (𝒜 k)] {β : A} (hβ : β ∈ 𝒜 1) (d : ℕ)
    (hvan : ∀ k, d < k → 𝒜 k = ⊥) {degA : 𝒜 d →ₗ[ℝ] ℝ}
    (hPD : SatisfiesPoincareDuality 𝒜 d degA) :
    SatisfiesPoincareDuality (projBundlePiece 𝒜 hβ) (d + 1) (projBundleDeg 𝒜 hβ d degA) := by
  intro k hk
  have hfin : Module.finrank ℝ (projBundlePiece 𝒜 hβ k) =
      Module.finrank ℝ (Module.Dual ℝ (projBundlePiece 𝒜 hβ (d + 1 - k))) := by
    rw [Subspace.dual_finrank_eq]
    cases k with
    | zero =>
      rw [← (projBundlePieceZeroEquiv 𝒜 hβ).finrank_eq, Nat.sub_zero,
        ← (projBundlePieceSuccEquiv 𝒜 hβ d).finrank_eq, Module.finrank_prod,
        hvan (d + 1) (Nat.lt_succ_self d), finrank_bot, zero_add]
      simpa using finrank_eq_finrank_sub_of_satisfiesPoincareDuality 𝒜 d hPD 0 (Nat.zero_le d)
    | succ k' =>
      by_cases hkd : k' = d
      · subst k'
        rw [Nat.sub_self, ← (projBundlePieceZeroEquiv 𝒜 hβ).finrank_eq,
          ← (projBundlePieceSuccEquiv 𝒜 hβ d).finrank_eq, Module.finrank_prod,
          hvan (d + 1) (Nat.lt_succ_self d), finrank_bot, zero_add]
        have h0 := finrank_eq_finrank_sub_of_satisfiesPoincareDuality 𝒜 d hPD d le_rfl
        rw [Nat.sub_self] at h0
        exact h0
      · have hsub : d + 1 - (k' + 1) = (d - k' - 1) + 1 := by omega
        rw [hsub, ← (projBundlePieceSuccEquiv 𝒜 hβ k').finrank_eq,
          ← (projBundlePieceSuccEquiv 𝒜 hβ (d - k' - 1)).finrank_eq,
          Module.finrank_prod, Module.finrank_prod]
        have h1 := finrank_eq_finrank_sub_of_satisfiesPoincareDuality 𝒜 d hPD (k' + 1) (by omega)
        have h2 := finrank_eq_finrank_sub_of_satisfiesPoincareDuality 𝒜 d hPD k' (by omega)
        have he1 : d - (k' + 1) = d - k' - 1 := by omega
        have he2 : d - k' = (d - k' - 1) + 1 := by omega
        rw [he1] at h1; rw [he2] at h2; omega
  have hinj : Function.Injective
      (poincarePairing (projBundlePiece 𝒜 hβ) (d + 1) (projBundleDeg 𝒜 hβ d degA) k hk) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    cases k with
    | zero =>
      have hfst : (⟨x.1.fst, x.2.1⟩ : 𝒜 0) = 0 := by
        apply (hPD 0 (Nat.zero_le d)).1
        rw [map_zero]
        ext b
        have hxy := LinearMap.congr_fun hx ⟨⟨0, b.1⟩, Submodule.zero_mem _, b.2⟩
        rw [poincarePairing_apply, LinearMap.zero_apply] at hxy
        dsimp only [projBundleDeg, LinearMap.coe_mk, AddHom.coe_mk] at hxy
        change degA ⟨x.1.fst * b.1, _⟩ = 0
        rw [← hxy]; congr 1; apply Subtype.ext
        change x.1.fst * b.1 = x.1.fst * b.1 + x.1.snd * 0 + β * (x.1.snd * b.1)
        simp [x.2.2]
      ext
      · exact congrArg Subtype.val hfst
      · exact x.2.2
    | succ k' =>
      by_cases hkd : k' = d
      · subst k'
        have hfst : x.1.fst = 0 := by
          have h := x.2.1; rwa [hvan (d + 1) (Nat.lt_succ_self d), Submodule.mem_bot] at h
        have hsnd : (⟨x.1.snd, x.2.2⟩ : 𝒜 d) = 0 := by
          apply (hPD d le_rfl).1
          rw [map_zero]
          ext a
          have ha_mem : (⟨a.1, 0⟩ : ProjBundle β) ∈ projBundlePiece 𝒜 hβ (d + 1 - (d + 1)) := by
            let v : A := a.1
            have ha : v ∈ 𝒜 (d - d) := a.2
            rw [Nat.sub_self] at ha
            rw [Nat.sub_self]; exact ⟨ha, rfl⟩
          have hxy := LinearMap.congr_fun hx ⟨⟨a.1, 0⟩, ha_mem⟩
          rw [poincarePairing_apply, LinearMap.zero_apply] at hxy
          dsimp only [projBundleDeg, LinearMap.coe_mk, AddHom.coe_mk] at hxy
          change degA ⟨x.1.snd * a.1, _⟩ = 0
          rw [← hxy]; congr 1; apply Subtype.ext
          change x.1.snd * a.1 = x.1.fst * 0 + x.1.snd * a.1 + β * (x.1.snd * 0)
          simp
        ext
        · exact hfst
        · exact congrArg Subtype.val hsnd
      · have hsub : d + 1 - (k' + 1) = (d - k' - 1) + 1 := by omega
        have hsnd : (⟨x.1.snd, x.2.2⟩ : 𝒜 k') = 0 := by
          apply (hPD k' (by omega)).1
          rw [map_zero]
          ext a
          have ha_mem : (⟨a.1, 0⟩ : ProjBundle β) ∈ projBundlePiece 𝒜 hβ (d + 1 - (k' + 1)) := by
            rw [hsub]
            refine ⟨?_, Submodule.zero_mem _⟩
            have he : d - k' = (d - k' - 1) + 1 := by omega
            rw [← he]; exact a.2
          have hxy := LinearMap.congr_fun hx ⟨⟨a.1, 0⟩, ha_mem⟩
          rw [poincarePairing_apply, LinearMap.zero_apply] at hxy
          dsimp only [projBundleDeg, LinearMap.coe_mk, AddHom.coe_mk] at hxy
          change degA ⟨x.1.snd * a.1, _⟩ = 0
          rw [← hxy]; congr 1; apply Subtype.ext
          change x.1.snd * a.1 = x.1.fst * 0 + x.1.snd * a.1 + β * (x.1.snd * 0)
          simp
        have hsnd0 : x.1.snd = 0 := congrArg Subtype.val hsnd
        have hfst : (⟨x.1.fst, x.2.1⟩ : 𝒜 (k' + 1)) = 0 := by
          apply (hPD (k' + 1) (by omega)).1
          rw [map_zero]
          ext b
          have hb_mem : (⟨0, b.1⟩ : ProjBundle β) ∈ projBundlePiece 𝒜 hβ (d + 1 - (k' + 1)) := by
            rw [hsub]
            refine ⟨Submodule.zero_mem _, ?_⟩
            have he : d - (k' + 1) = d - k' - 1 := by omega
            rw [← he]; exact b.2
          have hxy := LinearMap.congr_fun hx ⟨⟨0, b.1⟩, hb_mem⟩
          rw [poincarePairing_apply, LinearMap.zero_apply] at hxy
          dsimp only [projBundleDeg, LinearMap.coe_mk, AddHom.coe_mk] at hxy
          change degA ⟨x.1.fst * b.1, _⟩ = 0
          rw [← hxy]; congr 1; apply Subtype.ext
          change x.1.fst * b.1 = x.1.fst * b.1 + x.1.snd * 0 + β * (x.1.snd * b.1)
          simp [hsnd0]
        ext
        · exact congrArg Subtype.val hfst
        · exact hsnd0
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

end ProjBundleGrading

/-! ### 4. Small-`ε` Expansion and Kähler Package on `ProjBundle β` -/

section ProjBundleKahler

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Higher-order `ε^2`-remainder in `(ℓ + ε · t)^(m + 1) = ℓ^(m + 1) + ((m + 1) ε ℓ^m +
ε^2 · rem m ε) · t`. -/
private def projBundlePowRem (β ℓ : A) : ℕ → ℝ → A
  | 0, _ => 0
  | m + 1, ε =>
      ℓ * projBundlePowRem β ℓ m ε + ((m + 1 : ℝ) • (β * ℓ ^ m)) +
        ε • (β * projBundlePowRem β ℓ m ε)

private lemma projBundleClass_pow_succ (β ℓ : A) (m : ℕ) (ε : ℝ) :
    projBundleClass (β := β) ℓ ε ^ (m + 1) =
      ⟨ℓ ^ (m + 1), (((m + 1 : ℝ) * ε) • ℓ ^ m) + ε ^ 2 • projBundlePowRem β ℓ m ε⟩ := by
  induction m with
  | zero =>
    ext
    · simp [projBundleClass]
    · simp [projBundleClass, projBundlePowRem, Algebra.algebraMap_eq_smul_one]
  | succ m ih =>
    rw [pow_succ, ih]
    ext
    · simp [projBundleClass, pow_succ]
    · change ℓ ^ (m + 1) * algebraMap ℝ A ε +
        ((((m + 1 : ℝ) * ε) • ℓ ^ m + ε ^ 2 • projBundlePowRem β ℓ m ε) * ℓ) +
        β * ((((m + 1 : ℝ) * ε) • ℓ ^ m + ε ^ 2 • projBundlePowRem β ℓ m ε) *
          algebraMap ℝ A ε) =
        ((((m + 1 : ℕ) : ℝ) + 1) * ε) • ℓ ^ (m + 1) +
          ε ^ 2 • (ℓ * projBundlePowRem β ℓ m ε + ((m + 1 : ℝ) • (β * ℓ ^ m)) +
            ε • (β * projBundlePowRem β ℓ m ε))
      rw [Algebra.algebraMap_eq_smul_one]
      have h2 : ℓ ^ m * ℓ = ℓ ^ (m + 1) := (pow_succ ℓ m).symm
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, mul_one,
        h2, mul_comm (projBundlePowRem β ℓ m ε) ℓ]
      push_cast
      module

private lemma projBundlePowRem_mem (𝒜 : ℕ → Submodule ℝ A) [SetLike.GradedMonoid 𝒜]
    {β ℓ : A} (hβ : β ∈ 𝒜 1) (hℓ : ℓ ∈ 𝒜 1) (m : ℕ) (ε : ℝ) :
    projBundlePowRem β ℓ m ε ∈ 𝒜 m := by
  induction m with
  | zero => exact Submodule.zero_mem _
  | succ m ih =>
    simp only [projBundlePowRem]
    have h1 : ℓ * projBundlePowRem β ℓ m ε ∈ 𝒜 (m + 1) := by
      have h := SetLike.GradedMul.mul_mem hℓ ih; rwa [add_comm] at h
    have h2 : β * ℓ ^ m ∈ 𝒜 (m + 1) := by
      have h := SetLike.GradedMul.mul_mem hβ (pow_mem_of_mem_one 𝒜 hℓ m); rwa [add_comm] at h
    have h3 : β * projBundlePowRem β ℓ m ε ∈ 𝒜 (m + 1) := by
      have h := SetLike.GradedMul.mul_mem hβ ih; rwa [add_comm] at h
    exact Submodule.add_mem _ (Submodule.add_mem _ h1 (Submodule.smul_mem _ _ h2))
      (Submodule.smul_mem _ _ h3)

private lemma continuous_projBundlePowRem (𝒜 : ℕ → Submodule ℝ A) [SetLike.GradedMonoid 𝒜]
    {β ℓ : A} (hβ : β ∈ 𝒜 1) (hℓ : ℓ ∈ 𝒜 1) (m : ℕ) (φ : 𝒜 m →ₗ[ℝ] ℝ) :
    Continuous (fun ε : ℝ ↦ φ ⟨projBundlePowRem β ℓ m ε,
      projBundlePowRem_mem 𝒜 hβ hℓ m ε⟩) := by
  induction m with
  | zero =>
    have hconst : (fun ε : ℝ ↦ φ ⟨projBundlePowRem β ℓ 0 ε,
        projBundlePowRem_mem 𝒜 hβ hℓ 0 ε⟩) = fun _ ↦ 0 := by
      funext _; exact map_zero φ
    rw [hconst]; exact continuous_const
  | succ m ih =>
    let φ₁ : 𝒜 m →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ φ ⟨ℓ * u.1, by
          have h := SetLike.GradedMul.mul_mem hℓ u.2; rwa [add_comm] at h⟩
        map_add' := fun u v ↦ by
          rw [← map_add]; congr 1; ext; exact mul_add _ _ _
        map_smul' := fun r u ↦ by
          rw [← map_smul]; congr 1; ext; exact mul_smul_comm _ _ _ }
    let φ₂ : 𝒜 m →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ φ ⟨β * u.1, by
          have h := SetLike.GradedMul.mul_mem hβ u.2; rwa [add_comm] at h⟩
        map_add' := fun u v ↦ by
          rw [← map_add]; congr 1; ext; exact mul_add _ _ _
        map_smul' := fun r u ↦ by
          rw [← map_smul]; congr 1; ext; exact mul_smul_comm _ _ _ }
    let c₀ : ℝ := φ ⟨(m + 1 : ℝ) • (β * ℓ ^ m), Submodule.smul_mem _ _ (by
      have h := SetLike.GradedMul.mul_mem hβ (pow_mem_of_mem_one 𝒜 hℓ m); rwa [add_comm] at h)⟩
    have heq : (fun ε : ℝ ↦ φ ⟨projBundlePowRem β ℓ (m + 1) ε,
        projBundlePowRem_mem 𝒜 hβ hℓ (m + 1) ε⟩) =
        fun ε : ℝ ↦ φ₁ ⟨projBundlePowRem β ℓ m ε, projBundlePowRem_mem 𝒜 hβ hℓ m ε⟩ + c₀ +
          ε * φ₂ ⟨projBundlePowRem β ℓ m ε, projBundlePowRem_mem 𝒜 hβ hℓ m ε⟩ := by
      funext ε
      have hsub : (⟨projBundlePowRem β ℓ (m + 1) ε, projBundlePowRem_mem 𝒜 hβ hℓ (m + 1) ε⟩ :
          𝒜 (m + 1)) =
          ⟨ℓ * projBundlePowRem β ℓ m ε, by
            have h := SetLike.GradedMul.mul_mem hℓ (projBundlePowRem_mem 𝒜 hβ hℓ m ε)
            rwa [add_comm] at h⟩ +
          ⟨(m + 1 : ℝ) • (β * ℓ ^ m), Submodule.smul_mem _ _ (by
            have h := SetLike.GradedMul.mul_mem hβ (pow_mem_of_mem_one 𝒜 hℓ m)
            rwa [add_comm] at h)⟩ +
          ε • ⟨β * projBundlePowRem β ℓ m ε, by
            have h := SetLike.GradedMul.mul_mem hβ (projBundlePowRem_mem 𝒜 hβ hℓ m ε)
            rwa [add_comm] at h⟩ := by
        ext; rfl
      rw [hsub, map_add, map_add, map_smul, smul_eq_mul]; rfl
    rw [heq]
    exact ((ih φ₁).add continuous_const).add (continuous_id.mul (ih φ₂))

/-- Helper: `degA (projBundlePowRem β ℓ m (t^2) * w)` is continuous in `t : ℝ`. -/
private lemma continuous_degA_projBundlePowRem_mul (𝒜 : ℕ → Submodule ℝ A)
    [SetLike.GradedMonoid 𝒜] {β ℓ : A} (hβ : β ∈ 𝒜 1) (hℓ : ℓ ∈ 𝒜 1)
    {d m r : ℕ} (hmr : m + r = d) (degA : 𝒜 d →ₗ[ℝ] ℝ) (w : A) (hw : w ∈ 𝒜 r) :
    Continuous (fun t : ℝ ↦ degA ⟨projBundlePowRem β ℓ m (t ^ 2) * w, by
      have h := SetLike.GradedMul.mul_mem (projBundlePowRem_mem 𝒜 hβ hℓ m (t ^ 2)) hw
      rwa [hmr] at h⟩) := by
  let φ : 𝒜 m →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ degA ⟨u.1 * w, by
        have h := SetLike.GradedMul.mul_mem u.2 hw; rwa [hmr] at h⟩
      map_add' := fun u v ↦ by rw [← map_add]; congr 1; ext; exact add_mul _ _ _
      map_smul' := fun c u ↦ by rw [← map_smul]; congr 1; ext; exact smul_mul_assoc _ _ _ }
  exact (continuous_projBundlePowRem 𝒜 hβ hℓ m φ).comp (continuous_pow 2)

/-- For `t > 0` sufficiently small, the projective-bundle extension `(ProjBundle β, d + 1,
projBundleDeg, ℓ + t^2 · t_bundle)` satisfies the full Kähler package. -/
theorem eventually_satisfiesKahlerPackage_projBundle (𝒜 : ℕ → Submodule ℝ A)
    [SetLike.GradedMonoid 𝒜] [∀ k, FiniteDimensional ℝ (𝒜 k)] {β : A} (hβ : β ∈ 𝒜 1)
    (d : ℕ) (hvan : ∀ k, d < k → 𝒜 k = ⊥) {degA : 𝒜 d →ₗ[ℝ] ℝ} {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hKP : SatisfiesKahlerPackage 𝒜 d degA hℓ) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      SatisfiesKahlerPackage (projBundlePiece 𝒜 hβ) (d + 1) (projBundleDeg 𝒜 hβ d degA)
        (projBundleClass_mem_one 𝒜 hβ hℓ (t ^ 2)) := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have hPD : SatisfiesPoincareDuality (projBundlePiece 𝒜 hβ) (d + 1)
      (projBundleDeg 𝒜 hβ d degA) :=
    satisfiesPoincareDuality_projBundle 𝒜 hβ d hvan hKP.1
  have hvanP : projBundlePiece 𝒜 hβ (d + 1 + 1) = ⊥ :=
    projBundlePiece_eq_bot_of_gt 𝒜 hβ hvan (Nat.lt_succ_self (d + 1))
  let Qp : ℝ → ∀ (k : ℕ) (_hk : 2 * k ≤ d + 1),
      LinearMap.BilinForm ℝ (projBundlePiece 𝒜 hβ k) := fun t k hk ↦
    lefschetzBilin (projBundlePiece 𝒜 hβ) (d + 1) (projBundleDeg 𝒜 hβ d degA)
      (projBundleClass_mem_one 𝒜 hβ hℓ (t ^ 2)) k hk
  -- Claim: for each `k` with `2 * k ≤ d + 1`, eventually as `t → 0^+`:
  -- `Qp t k hk` has trivial radical and exact signature matching `satisfiesHodgeRiemann_iff_sig`.
  have hstep : ∀ k : Fin ((d + 1) / 2 + 1),
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (Qp t k.1 (by omega)).toQuadraticMap.radical = ⊥ ∧
        (k.1 = 0 → sigNeg (Qp t k.1 (by omega)).toQuadraticMap = 0 ∧
          sigPos (Qp t k.1 (by omega)).toQuadraticMap = Module.finrank ℝ (𝒜 0)) ∧
        (1 ≤ k.1 →
          (Even k.1 →
            sigPos (Qp t k.1 (by omega)).toQuadraticMap = Module.finrank ℝ (𝒜 k.1) ∧
            sigNeg (Qp t k.1 (by omega)).toQuadraticMap = Module.finrank ℝ (𝒜 (k.1 - 1))) ∧
          (Odd k.1 →
            sigPos (Qp t k.1 (by omega)).toQuadraticMap = Module.finrank ℝ (𝒜 (k.1 - 1)) ∧
            sigNeg (Qp t k.1 (by omega)).toQuadraticMap = Module.finrank ℝ (𝒜 k.1))) := by
    intro ⟨k, hkfin⟩
    have hk : 2 * k ≤ d + 1 := by omega
    cases k with
    | zero =>
      -- Degree `k = 0`: pull back `(t^2)⁻¹ • Qp t 0` along `projBundlePieceZeroEquiv`
      let e0 := projBundlePieceZeroEquiv 𝒜 hβ
      let B : ℝ → LinearMap.BilinForm ℝ (𝒜 0) := fun t ↦
        (t ^ 2)⁻¹ • (Qp t 0 hk).comp e0.toLinearMap e0.toLinearMap
      let B₀ : LinearMap.BilinForm ℝ (𝒜 0) :=
        ((d + 1 : ℝ)) • lefschetzBilin 𝒜 d degA hℓ 0 (Nat.zero_le d)
      have htend : ∀ a₁ a₂ : 𝒜 0, Tendsto (fun t ↦ B t a₁ a₂) (𝓝[>] (0 : ℝ)) (nhds (B₀ a₁ a₂)) := by
        intro a₁ a₂
        have hval : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
            B t a₁ a₂ = ((d + 1 : ℝ)) * lefschetzBilin 𝒜 d degA hℓ 0 (Nat.zero_le d) a₁ a₂ +
              t ^ 2 * degA ⟨projBundlePowRem β ℓ d (t ^ 2) * (a₁.1 * a₂.1), by
                have h := SetLike.GradedMul.mul_mem
                  (projBundlePowRem_mem 𝒜 hβ hℓ d (t ^ 2))
                  (SetLike.GradedMul.mul_mem a₁.2 a₂.2)
                rwa [add_zero] at h⟩ := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have hsnd : (projBundleClass (β := β) ℓ (t ^ 2) ^ (d + 1) *
              (⟨a₁.1, 0⟩ * ⟨a₂.1, 0⟩ : ProjBundle β)).snd =
              (((d + 1 : ℝ) * t ^ 2) • (ℓ ^ d * (a₁.1 * a₂.1))) +
                (t ^ 2) ^ 2 • (projBundlePowRem β ℓ d (t ^ 2) * (a₁.1 * a₂.1)) := by
            rw [projBundleClass_pow_succ]
            simp only [ProjBundle.mul_fst, ProjBundle.mul_snd, mul_zero, zero_mul, add_zero,
              zero_add, add_mul, smul_mul_assoc]
          have hdeg_eq : ∀ x : 𝒜 d,
              x.1 = (((d + 1 : ℝ) * t ^ 2) • (ℓ ^ d * (a₁.1 * a₂.1))) +
                (t ^ 2) ^ 2 • (projBundlePowRem β ℓ d (t ^ 2) * (a₁.1 * a₂.1)) →
              degA x = ((d + 1 : ℝ) * t ^ 2) *
                  lefschetzBilin 𝒜 d degA hℓ 0 (Nat.zero_le d) a₁ a₂ +
                (t ^ 2) ^ 2 * degA ⟨projBundlePowRem β ℓ d (t ^ 2) * (a₁.1 * a₂.1), by
                  have h := SetLike.GradedMul.mul_mem (projBundlePowRem_mem 𝒜 hβ hℓ d (t ^ 2))
                    (SetLike.GradedMul.mul_mem a₁.2 a₂.2)
                  rwa [add_zero] at h⟩ := by
            intro x hx
            have hxe : x = ((d + 1 : ℝ) * t ^ 2) • ⟨ℓ ^ d * (a₁.1 * a₂.1), by
                  have h := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ d)
                    (SetLike.GradedMul.mul_mem a₁.2 a₂.2)
                  rwa [add_zero] at h⟩ +
                (t ^ 2) ^ 2 • ⟨projBundlePowRem β ℓ d (t ^ 2) * (a₁.1 * a₂.1), by
                  have h := SetLike.GradedMul.mul_mem (projBundlePowRem_mem 𝒜 hβ hℓ d (t ^ 2))
                    (SetLike.GradedMul.mul_mem a₁.2 a₂.2)
                  rwa [add_zero] at h⟩ := Subtype.ext hx
            rw [hxe, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl
          have htne : t ≠ 0 := ne_of_gt ht
          change (t ^ 2)⁻¹ * degA _ = _
          rw [hdeg_eq _ hsnd]
          field_simp [htne]
        refine Tendsto.congr' (EventuallyEq.symm hval) ?_
        have hc := continuous_degA_projBundlePowRem_mul 𝒜 hβ hℓ (add_zero d) degA
          (a₁.1 * a₂.1) (SetLike.GradedMul.mul_mem a₁.2 a₂.2)
        have hlim : Tendsto (fun t : ℝ ↦
            ((d + 1 : ℝ)) * lefschetzBilin 𝒜 d degA hℓ 0 (Nat.zero_le d) a₁ a₂ +
              t ^ 2 * degA ⟨projBundlePowRem β ℓ d (t ^ 2) * (a₁.1 * a₂.1), by
                have h := SetLike.GradedMul.mul_mem (projBundlePowRem_mem 𝒜 hβ hℓ d (t ^ 2))
                  (SetLike.GradedMul.mul_mem a₁.2 a₂.2)
                rwa [add_zero] at h⟩) (𝓝[>] (0 : ℝ))
            (nhds (((d + 1 : ℝ)) * lefschetzBilin 𝒜 d degA hℓ 0 (Nat.zero_le d) a₁ a₂ +
              (0 : ℝ) ^ 2 * degA ⟨projBundlePowRem β ℓ d ((0 : ℝ) ^ 2) * (a₁.1 * a₂.1), by
                have h := SetLike.GradedMul.mul_mem (projBundlePowRem_mem 𝒜 hβ hℓ d ((0 : ℝ) ^ 2))
                  (SetLike.GradedMul.mul_mem a₁.2 a₂.2)
                rwa [add_zero] at h⟩)) :=
          tendsto_const_nhds.add
            (((continuous_pow 2).tendsto 0).mono_left nhdsWithin_le_nhds |>.mul
              ((hc.tendsto 0).mono_left nhdsWithin_le_nhds))
        simpa [B₀] using hlim
      have hsym₀ : B₀.IsSymm := ⟨fun x y ↦ by
        simp [B₀, (isSymm_lefschetzBilin 𝒜 d degA hℓ 0 (Nat.zero_le d)).eq x y]⟩
      have hd1 : (0 : ℝ) < (d + 1 : ℝ) := by positivity
      have hndA := lefschetzBilin_nondegenerate_of_poincare_hardLefschetz 𝒜 d hKP.1 hKP.2.1 0
        (Nat.zero_le d)
      have hnd₀ : B₀.Nondegenerate := by
        refine ⟨fun x hx ↦ hndA.1 x fun y ↦ ?_, fun y hy ↦ hndA.2 y fun x ↦ ?_⟩
        · have h := hx y; simp only [B₀, LinearMap.smul_apply, smul_eq_mul] at h
          exact (mul_eq_zero.mp h).resolve_left hd1.ne'
        · have h := hy x; simp only [B₀, LinearMap.smul_apply, smul_eq_mul] at h
          exact (mul_eq_zero.mp h).resolve_left hd1.ne'
      have hHRsig := (satisfiesHodgeRiemann_iff_sig 𝒜 d (hvan (d + 1) (Nat.lt_succ_self d))
        hKP.1 hKP.2.1).mp hKP.2.2
      have hneg₀ : sigNeg B₀.toQuadraticMap = 0 := by
        change sigNeg (((d + 1 : ℝ)) • (lefschetzBilin 𝒜 d degA hℓ 0
          (Nat.zero_le d)).toQuadraticMap) = 0
        rw [QuadraticForm.sigNeg_smul_of_pos _ hd1, hHRsig.1]
      have hQnd₀ : B₀.toQuadraticMap.Nondegenerate :=
        hnd₀.toQuadraticMap (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ hsym₀.eq y x)
      have hpos₀ : sigPos B₀.toQuadraticMap = Module.finrank ℝ (𝒜 0) := by
        have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate B₀.toQuadraticMap hQnd₀
        omega
      have hev := LinearMap.BilinForm.eventually_sig_eq_of_tendsto_nondegenerate htend hsym₀ hnd₀
      filter_upwards [hev, self_mem_nhdsWithin] with t ⟨hp, hn, hrad⟩ ht
      have ht2pos : (0 : ℝ) < (t ^ 2)⁻¹ := inv_pos.mpr (pow_pos ht 2)
      have hequiv : (B t).toQuadraticMap.Equivalent
          ((t ^ 2)⁻¹ • (Qp t 0 hk).toQuadraticMap) :=
        ⟨{ toLinearEquiv := e0
           map_app' := fun x ↦ rfl }⟩
      have hsigP : sigPos (Qp t 0 hk).toQuadraticMap = Module.finrank ℝ (𝒜 0) := by
        have h := hequiv.sigPos_eq
        rw [QuadraticForm.sigPos_smul_of_pos _ ht2pos] at h
        rw [← h, hp, hpos₀]
      have hsigN : sigNeg (Qp t 0 hk).toQuadraticMap = 0 := by
        have h := hequiv.sigNeg_eq
        rw [QuadraticForm.sigNeg_smul_of_pos _ ht2pos] at h
        rw [← h, hn, hneg₀]
      have hradQ : (Qp t 0 hk).toQuadraticMap.radical = ⊥ := by
        have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := (Qp t 0 hk).toQuadraticMap)
        have hfin : Module.finrank ℝ (projBundlePiece 𝒜 hβ 0) = Module.finrank ℝ (𝒜 0) :=
          e0.finrank_eq.symm
        exact Submodule.finrank_eq_zero.mp (by omega)
      exact ⟨hradQ, fun _ ↦ ⟨hsigN, hsigP⟩, fun h ↦ absurd h (by omega)⟩
    | succ k' =>
      set k := k' + 1
      have hk1 : 1 ≤ k := Nat.succ_pos k'
      by_cases hmid : 2 * k = d + 1
      · -- Middle degree `2 * k = d + 1`: `Qp t k` is independent of `t` and vanishes on `𝒜 k × 0`
        refine Filter.Eventually.of_forall fun t ↦ ?_
        have hsub0 : d + 1 - 2 * k = 0 := by omega
        have hndQ : (Qp t k hk).Nondegenerate := by
          have hleft : (Qp t k hk).SeparatingLeft := by
            intro x hx
            have hzero : poincarePairing (projBundlePiece 𝒜 hβ) (d + 1)
                (projBundleDeg 𝒜 hβ d degA) k (by omega) x = 0 := by
              ext y
              have hyk : y.1 ∈ projBundlePiece 𝒜 hβ k := by convert y.2 using 2; omega
              have hxy := hx ⟨y.1, hyk⟩
              rw [poincarePairing_apply, LinearMap.zero_apply]
              rw [lefschetzBilin_apply] at hxy
              rw [← hxy]; congr 1
              apply Subtype.ext
              change x.1 * y.1 =
                projBundleClass (β := β) ℓ (t ^ 2) ^ (d + 1 - 2 * k) * (x.1 * y.1)
              rw [hsub0, pow_zero, one_mul]
            exact (hPD k (by omega)).1 (hzero.trans (map_zero _).symm)
          exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ by
            rw [(isSymm_lefschetzBilin _ _ _ _ _ _).eq]; exact hy x⟩
        have hsymQ : (Qp t k hk).IsSymm := isSymm_lefschetzBilin _ _ _ _ _ _
        have hradQ : (Qp t k hk).toQuadraticMap.radical = ⊥ :=
          (hndQ.toQuadraticMap
            (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ hsymQ.eq y x)).radical_eq_bot
        let eS := projBundlePieceSuccEquiv 𝒜 hβ k'
        let U : Submodule ℝ (projBundlePiece 𝒜 hβ k) :=
          Submodule.map (eS.toLinearMap.comp (LinearMap.inl ℝ (𝒜 k) (𝒜 k'))) ⊤
        have hfinA : Module.finrank ℝ (𝒜 k) = Module.finrank ℝ (𝒜 k') := by
          have h := finrank_eq_finrank_sub_of_satisfiesPoincareDuality 𝒜 d hKP.1 k (by omega)
          have hdk : d - k = k' := by omega
          rwa [hdk] at h
        have hUdim : Module.finrank ℝ U = Module.finrank ℝ (𝒜 k) := by
          have hinj : Function.Injective (eS.toLinearMap.comp (LinearMap.inl ℝ (𝒜 k) (𝒜 k'))) :=
            eS.injective.comp (LinearMap.inl_injective)
          have hUeq : U = LinearMap.range (eS.toLinearMap.comp (LinearMap.inl ℝ (𝒜 k) (𝒜 k'))) :=
            Submodule.map_top _
          exact (LinearEquiv.ofEq _ _ hUeq).finrank_eq.trans (LinearMap.finrank_range_of_inj hinj)
        have hVdim : 2 * Module.finrank ℝ U = Module.finrank ℝ (projBundlePiece 𝒜 hβ k) := by
          rw [hUdim, ← eS.finrank_eq, Module.finrank_prod, hfinA]; omega
        have hiso : ∀ u ∈ U, Qp t k hk u u = 0 := by
          rintro u ⟨a, -, rfl⟩
          rw [lefschetzBilin_apply]
          change degA ⟨(projBundleClass (β := β) ℓ (t ^ 2) ^ (d + 1 - 2 * k) *
            (⟨a.1, 0⟩ * ⟨a.1, 0⟩)).snd, _⟩ = 0
          rw [← map_zero degA]; congr 1; ext
          change (projBundleClass (β := β) ℓ (t ^ 2) ^ (d + 1 - 2 * k) *
            (⟨a.1, 0⟩ * ⟨a.1, 0⟩ : ProjBundle β)).snd = 0
          rw [hsub0, pow_zero, one_mul]
          simp
        have hbal := sigPos_and_sigNeg_eq_of_isotropic hsymQ hndQ hVdim hiso
        rw [hUdim] at hbal
        refine ⟨hradQ, fun h ↦ absurd h (Nat.succ_ne_zero k'), fun _ ↦
          ⟨fun _ ↦ ⟨hbal.1, hbal.2.trans hfinA⟩, fun _ ↦ ⟨hbal.1.trans hfinA, hbal.2⟩⟩⟩
      · -- Generic case `1 ≤ k`, `2 * k ≤ d`: set `m = d - 2 * k`
        have hk2 : 2 * k ≤ d := by omega
        set m := d - 2 * k
        have hsub : d + 1 - 2 * k = m + 1 := by omega
        have hfin_k' : k - 1 = k' := rfl
        let W := (𝒜 k' × 𝒜 k') × kahlerPrimitive 𝒜 d ℓ k
        let eP := lefschetzPrimitiveProdEquiv 𝒜 d hKP.2.1 hk1 hk2
        let eS := projBundlePieceSuccEquiv 𝒜 hβ k'
        -- Rescaled linear map `S t : W →ₗ[ℝ] projBundlePiece 𝒜 hβ k`
        let S : ℝ → (W →ₗ[ℝ] projBundlePiece 𝒜 hβ k) := fun t ↦
          { toFun := fun w ↦
              ⟨⟨ℓ * w.1.1.1 + t⁻¹ • w.2.1.1, w.1.2.1⟩,
                Submodule.add_mem _ (lefschetzPredMap 𝒜 hℓ hk1 w.1.1).2
                  (Submodule.smul_mem _ _ w.2.1.2),
                w.1.2.2⟩
            map_add' := fun ⟨⟨u₁, b₁⟩, p₁⟩ ⟨⟨u₂, b₂⟩, p₂⟩ ↦ by
              apply Subtype.ext; ext
              · change ℓ * (u₁.1 + u₂.1) + t⁻¹ • (p₁.1.1 + p₂.1.1) =
                  (ℓ * u₁.1 + t⁻¹ • p₁.1.1) + (ℓ * u₂.1 + t⁻¹ • p₂.1.1)
                rw [mul_add, smul_add]; abel
              · rfl
            map_smul' := fun c ⟨⟨u, b⟩, p⟩ ↦ by
              apply Subtype.ext; ext
              · change ℓ * (c • u.1) + t⁻¹ • (c • p.1.1) = c • (ℓ * u.1 + t⁻¹ • p.1.1)
                rw [mul_smul_comm, smul_add, smul_comm]
              · rfl }
        have hS_bij : ∀ t : ℝ, t ≠ 0 → Function.Bijective (S t) := by
          intro t ht
          have hfinW : Module.finrank ℝ W = Module.finrank ℝ (projBundlePiece 𝒜 hβ k) := by
            have hP := eP.finrank_eq
            rw [Module.finrank_prod] at hP
            change Module.finrank ℝ (𝒜 k') + Module.finrank ℝ (kahlerPrimitive 𝒜 d ℓ k) =
              Module.finrank ℝ (𝒜 k) at hP
            have hSe := eS.finrank_eq
            rw [Module.finrank_prod] at hSe
            change Module.finrank ℝ (𝒜 k) + Module.finrank ℝ (𝒜 k') =
              Module.finrank ℝ (projBundlePiece 𝒜 hβ k) at hSe
            change Module.finrank ℝ ((𝒜 k' × 𝒜 k') × kahlerPrimitive 𝒜 d ℓ k) = _
            rw [Module.finrank_prod, Module.finrank_prod]
            omega
          have hinj : Function.Injective (S t) := by
            rw [injective_iff_map_eq_zero]
            intro ⟨⟨u, b⟩, p⟩ h0
            have hfst : ℓ * u.1 + t⁻¹ • p.1.1 = 0 := by
              have h := congrArg (fun z : projBundlePiece 𝒜 hβ k ↦ z.1.fst) h0
              exact h
            have hsnd : b = 0 :=
              Subtype.ext (congrArg (fun z : projBundlePiece 𝒜 hβ k ↦ z.1.snd) h0)
            have heP0 : eP (u, t⁻¹ • p) = 0 := by
              ext; exact hfst
            have hup : (u, t⁻¹ • p) = 0 := eP.injective (heP0.trans (map_zero eP).symm)
            have hu0 : u = 0 := congrArg Prod.fst hup
            have hp0 : p = 0 := (smul_eq_zero.mp (congrArg Prod.snd hup)).resolve_left
              (inv_ne_zero ht)
            exact Prod.ext (Prod.ext hu0 hsnd) hp0
          exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinW).mp hinj⟩
        let B : ℝ → LinearMap.BilinForm ℝ W := fun t ↦ (Qp t k hk).comp (S t) (S t)
        -- Limit form `B₀ = H ⊕ ((m + 1) • Q^A_{ℓ, k}|_{P^k})`
        let QA_prev := lefschetzBilin 𝒜 d degA hℓ k' (by omega)
        let QA_cur := lefschetzBilin 𝒜 d degA hℓ k hk2
        let H : LinearMap.BilinForm ℝ (𝒜 k' × 𝒜 k') :=
          LinearMap.mk₂ ℝ
            (fun x y ↦ QA_prev x.1 y.2 + QA_prev x.2 y.1 +
              degA ⟨ℓ ^ (m + 1) * (β * (x.2.1 * y.2.1)), by
                have h := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ (m + 1))
                  (SetLike.GradedMul.mul_mem hβ (SetLike.GradedMul.mul_mem x.2.2 y.2.2))
                rwa [show m + 1 + (1 + (k' + k')) = d by omega] at h⟩)
            (fun x₁ x₂ y ↦ by
              simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add,
                LinearMap.add_apply]
              have hsub : ∀ h1 h2 h3,
                  (⟨ℓ ^ (m + 1) * (β * ((x₁.2.1 + x₂.2.1) * y.2.1)), h1⟩ : 𝒜 d) =
                  ⟨ℓ ^ (m + 1) * (β * (x₁.2.1 * y.2.1)), h2⟩ +
                  ⟨ℓ ^ (m + 1) * (β * (x₂.2.1 * y.2.1)), h3⟩ := fun _ _ _ ↦ by ext; simp; ring
              rw [hsub _
                (by have h := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ (m + 1))
                      (SetLike.GradedMul.mul_mem hβ (SetLike.GradedMul.mul_mem x₁.2.2 y.2.2))
                    rwa [show m + 1 + (1 + (k' + k')) = d by omega] at h)
                (by have h := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ (m + 1))
                      (SetLike.GradedMul.mul_mem hβ (SetLike.GradedMul.mul_mem x₂.2.2 y.2.2))
                    rwa [show m + 1 + (1 + (k' + k')) = d by omega] at h),
                map_add]; ring)
            (fun c x y ↦ by
              simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, map_smul,
                LinearMap.smul_apply, smul_eq_mul]
              have hsub : ∀ h1 h2,
                  (⟨ℓ ^ (m + 1) * (β * ((c • x.2.1) * y.2.1)), h1⟩ : 𝒜 d) =
                  c • ⟨ℓ ^ (m + 1) * (β * (x.2.1 * y.2.1)), h2⟩ := fun _ _ ↦ by
                ext; simp only [SetLike.val_smul, smul_mul_assoc, mul_smul_comm]
              rw [hsub _
                (by have h := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ (m + 1))
                      (SetLike.GradedMul.mul_mem hβ (SetLike.GradedMul.mul_mem x.2.2 y.2.2))
                    rwa [show m + 1 + (1 + (k' + k')) = d by omega] at h),
                map_smul, smul_eq_mul]; ring)
            (fun x y₁ y₂ ↦ by
              simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]
              have hsub : ∀ h1 h2 h3,
                  (⟨ℓ ^ (m + 1) * (β * (x.2.1 * (y₁.2.1 + y₂.2.1))), h1⟩ : 𝒜 d) =
                  ⟨ℓ ^ (m + 1) * (β * (x.2.1 * y₁.2.1)), h2⟩ +
                  ⟨ℓ ^ (m + 1) * (β * (x.2.1 * y₂.2.1)), h3⟩ := fun _ _ _ ↦ by ext; simp; ring
              rw [hsub _
                (by have h := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ (m + 1))
                      (SetLike.GradedMul.mul_mem hβ (SetLike.GradedMul.mul_mem x.2.2 y₁.2.2))
                    rwa [show m + 1 + (1 + (k' + k')) = d by omega] at h)
                (by have h := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ (m + 1))
                      (SetLike.GradedMul.mul_mem hβ (SetLike.GradedMul.mul_mem x.2.2 y₂.2.2))
                    rwa [show m + 1 + (1 + (k' + k')) = d by omega] at h),
                map_add]; ring)
            (fun c x y ↦ by
              simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, map_smul,
                smul_eq_mul]
              have hsub : ∀ h1 h2,
                  (⟨ℓ ^ (m + 1) * (β * (x.2.1 * (c • y.2.1))), h1⟩ : 𝒜 d) =
                  c • ⟨ℓ ^ (m + 1) * (β * (x.2.1 * y.2.1)), h2⟩ := fun _ _ ↦ by
                ext; simp only [SetLike.val_smul, mul_smul_comm]
              rw [hsub _
                (by have h := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ (m + 1))
                      (SetLike.GradedMul.mul_mem hβ (SetLike.GradedMul.mul_mem x.2.2 y.2.2))
                    rwa [show m + 1 + (1 + (k' + k')) = d by omega] at h),
                map_smul, smul_eq_mul]; ring)
        let B₀ : LinearMap.BilinForm ℝ W :=
          LinearMap.mk₂ ℝ
            (fun w₁ w₂ ↦ H w₁.1 w₂.1 + (m + 1 : ℝ) * QA_cur w₁.2.1 w₂.2.1)
            (fun w₁ w₂ w₃ ↦ by
              change H (w₁.1 + w₂.1) w₃.1 + (m + 1 : ℝ) * QA_cur (w₁.2.1 + w₂.2.1) w₃.2.1 = _
              simp only [map_add, LinearMap.add_apply]; ring)
            (fun c w₁ w₂ ↦ by
              change H (c • w₁.1) w₂.1 + (m + 1 : ℝ) * QA_cur (c • w₁.2.1) w₂.2.1 = _
              simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
            (fun w₁ w₂ w₃ ↦ by
              change H w₁.1 (w₂.1 + w₃.1) + (m + 1 : ℝ) * QA_cur w₁.2.1 (w₂.2.1 + w₃.2.1) = _
              simp only [map_add]; ring)
            (fun c w₁ w₂ ↦ by
              change H w₁.1 (c • w₂.1) + (m + 1 : ℝ) * QA_cur w₁.2.1 (c • w₂.2.1) = _
              simp only [map_smul, smul_eq_mul]; ring)
        -- Entrywise convergence `B t w₁ w₂ → B₀ w₁ w₂` as `t → 0^+`
        have htend : ∀ w₁ w₂ : W, Tendsto (fun t ↦ B t w₁ w₂) (𝓝[>] (0 : ℝ)) (nhds (B₀ w₁ w₂)) := by
          intro ⟨⟨u₁, b₁⟩, p₁⟩ ⟨⟨u₂, b₂⟩, p₂⟩
          have hp₁_ann : ℓ ^ (m + 1) * p₁.1.1 = 0 := (mem_kahlerPrimitive_iff 𝒜 d).mp p₁.2
          have hp₂_ann : ℓ ^ (m + 1) * p₂.1.1 = 0 := (mem_kahlerPrimitive_iff 𝒜 d).mp p₂.2
          -- All 8 polynomial-in-`t` pieces of `B t w₁ w₂`
          let c_u1u2 : ℝ := degA ⟨ℓ ^ (m + 2) * (u₁.1 * u₂.1), by
            have h := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ (m + 2))
              (SetLike.GradedMul.mul_mem u₁.2 u₂.2)
            rwa [show m + 2 + (k' + k') = d by omega] at h⟩
          let c_b12 : ℝ := degA ⟨ℓ ^ m * (β * (ℓ * u₁.1 * b₂.1 + b₁.1 * (ℓ * u₂.1) +
              β * (b₁.1 * b₂.1))), by
            have ha1 : ℓ * u₁.1 ∈ 𝒜 k := (lefschetzPredMap 𝒜 hℓ hk1 u₁).2
            have ha2 : ℓ * u₂.1 ∈ 𝒜 k := (lefschetzPredMap 𝒜 hℓ hk1 u₂).2
            have h1 : ℓ * u₁.1 * b₂.1 ∈ 𝒜 (k + k') := SetLike.GradedMul.mul_mem ha1 b₂.2
            have h2 : b₁.1 * (ℓ * u₂.1) ∈ 𝒜 (k + k') := by
              have h := SetLike.GradedMul.mul_mem b₁.2 ha2; rwa [add_comm] at h
            have h3 : β * (b₁.1 * b₂.1) ∈ 𝒜 (k + k') := by
              have h := SetLike.GradedMul.mul_mem hβ (SetLike.GradedMul.mul_mem b₁.2 b₂.2)
              rwa [show 1 + (k' + k') = k + k' by omega] at h
            have hsum := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ m)
              (SetLike.GradedMul.mul_mem hβ (Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3))
            rwa [show m + (1 + (k + k')) = d by omega] at hsum⟩
          let c_pb : ℝ := degA ⟨ℓ ^ m * (β * (p₁.1.1 * b₂.1 + b₁.1 * p₂.1.1)), by
            have h1 : p₁.1.1 * b₂.1 ∈ 𝒜 (k + k') := SetLike.GradedMul.mul_mem p₁.1.2 b₂.2
            have h2 : b₁.1 * p₂.1.1 ∈ 𝒜 (k + k') := by
              have h := SetLike.GradedMul.mul_mem b₁.2 p₂.1.2; rwa [add_comm] at h
            have hsum := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ m)
              (SetLike.GradedMul.mul_mem hβ (Submodule.add_mem _ h1 h2))
            rwa [show m + (1 + (k + k')) = d by omega] at hsum⟩
          let w_uu : A := (ℓ * u₁.1) * (ℓ * u₂.1) +
            β * (ℓ * u₁.1 * b₂.1 + b₁.1 * (ℓ * u₂.1) + β * (b₁.1 * b₂.1))
          have hw_uu : w_uu ∈ 𝒜 (2 * k) := by
            have ha1 : ℓ * u₁.1 ∈ 𝒜 k := (lefschetzPredMap 𝒜 hℓ hk1 u₁).2
            have ha2 : ℓ * u₂.1 ∈ 𝒜 k := (lefschetzPredMap 𝒜 hℓ hk1 u₂).2
            have h0 : (ℓ * u₁.1) * (ℓ * u₂.1) ∈ 𝒜 (2 * k) := by
              have h := SetLike.GradedMul.mul_mem ha1 ha2; rwa [← two_mul] at h
            have h1 : ℓ * u₁.1 * b₂.1 ∈ 𝒜 (k + k') := SetLike.GradedMul.mul_mem ha1 b₂.2
            have h2 : b₁.1 * (ℓ * u₂.1) ∈ 𝒜 (k + k') := by
              have h := SetLike.GradedMul.mul_mem b₁.2 ha2; rwa [add_comm] at h
            have h3 : β * (b₁.1 * b₂.1) ∈ 𝒜 (k + k') := by
              have h := SetLike.GradedMul.mul_mem hβ (SetLike.GradedMul.mul_mem b₁.2 b₂.2)
              rwa [show 1 + (k' + k') = k + k' by omega] at h
            have h4 : β * (ℓ * u₁.1 * b₂.1 + b₁.1 * (ℓ * u₂.1) + β * (b₁.1 * b₂.1)) ∈
                𝒜 (2 * k) := by
              have h := SetLike.GradedMul.mul_mem hβ
                (Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3)
              rwa [show 1 + (k + k') = 2 * k by omega] at h
            exact Submodule.add_mem _ h0 h4
          let w_up : A := (ℓ * u₁.1) * p₂.1.1 + p₁.1.1 * (ℓ * u₂.1) +
            β * (p₁.1.1 * b₂.1 + b₁.1 * p₂.1.1)
          have hw_up : w_up ∈ 𝒜 (2 * k) := by
            have ha1 : ℓ * u₁.1 ∈ 𝒜 k := (lefschetzPredMap 𝒜 hℓ hk1 u₁).2
            have ha2 : ℓ * u₂.1 ∈ 𝒜 k := (lefschetzPredMap 𝒜 hℓ hk1 u₂).2
            have h1 : (ℓ * u₁.1) * p₂.1.1 ∈ 𝒜 (2 * k) := by
              have h := SetLike.GradedMul.mul_mem ha1 p₂.1.2; rwa [← two_mul] at h
            have h2 : p₁.1.1 * (ℓ * u₂.1) ∈ 𝒜 (2 * k) := by
              have h := SetLike.GradedMul.mul_mem p₁.1.2 ha2; rwa [← two_mul] at h
            have h3 : p₁.1.1 * b₂.1 ∈ 𝒜 (k + k') := SetLike.GradedMul.mul_mem p₁.1.2 b₂.2
            have h4 : b₁.1 * p₂.1.1 ∈ 𝒜 (k + k') := by
              have h := SetLike.GradedMul.mul_mem b₁.2 p₂.1.2; rwa [add_comm] at h
            have h5 : β * (p₁.1.1 * b₂.1 + b₁.1 * p₂.1.1) ∈ 𝒜 (2 * k) := by
              have h := SetLike.GradedMul.mul_mem hβ (Submodule.add_mem _ h3 h4)
              rwa [show 1 + (k + k') = 2 * k by omega] at h
            exact Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h5
          let w_pp : A := p₁.1.1 * p₂.1.1
          have hw_pp : w_pp ∈ 𝒜 (2 * k) := by
            have h := SetLike.GradedMul.mul_mem p₁.1.2 p₂.1.2; rwa [← two_mul] at h
          have hm2k : m + 2 * k = d := by omega
          have hval : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
              B t ((u₁, b₁), p₁) ((u₂, b₂), p₂) =
                B₀ ((u₁, b₁), p₁) ((u₂, b₂), p₂) +
                (m + 1 : ℝ) * t ^ 2 * c_u1u2 +
                (m + 1 : ℝ) * t ^ 2 * c_b12 +
                (m + 1 : ℝ) * t * c_pb +
                t ^ 4 * degA ⟨projBundlePowRem β ℓ m (t ^ 2) * w_uu, by
                  have h := SetLike.GradedMul.mul_mem
                    (projBundlePowRem_mem 𝒜 hβ hℓ m (t ^ 2)) hw_uu
                  rwa [hm2k] at h⟩ +
                t ^ 3 * degA ⟨projBundlePowRem β ℓ m (t ^ 2) * w_up, by
                  have h := SetLike.GradedMul.mul_mem
                    (projBundlePowRem_mem 𝒜 hβ hℓ m (t ^ 2)) hw_up
                  rwa [hm2k] at h⟩ +
                t ^ 2 * degA ⟨projBundlePowRem β ℓ m (t ^ 2) * w_pp, by
                  have h := SetLike.GradedMul.mul_mem
                    (projBundlePowRem_mem 𝒜 hβ hℓ m (t ^ 2)) hw_pp
                  rwa [hm2k] at h⟩ := by
            filter_upwards [self_mem_nhdsWithin] with t ht
            have ht0 : t ≠ 0 := ne_of_gt ht
            have hpow_d : d - 2 * k' = m + 2 := by omega
            have hpow_k : d - 2 * k = m := rfl
            -- Expand the `snd` coordinate of `L_{t^2}^{m + 1} * (S t w₁ * S t w₂)`
            let a₁ : A := ℓ * u₁.1 + t⁻¹ • p₁.1.1
            let a₂ : A := ℓ * u₂.1 + t⁻¹ • p₂.1.1
            have h1 : ℓ ^ (m + 1) * (a₁ * b₂.1 + b₁.1 * a₂ + β * (b₁.1 * b₂.1)) =
                ℓ ^ (d - 2 * k') * (u₁.1 * b₂.1) + ℓ ^ (d - 2 * k') * (b₁.1 * u₂.1) +
                  ℓ ^ (m + 1) * (β * (b₁.1 * b₂.1)) := by
              have hpa1 : ℓ ^ (m + 1) * (a₁ * b₂.1) = ℓ ^ (m + 2) * (u₁.1 * b₂.1) := by
                dsimp only [a₁]
                calc ℓ ^ (m + 1) * ((ℓ * u₁.1 + t⁻¹ • p₁.1.1) * b₂.1)
                    = ℓ ^ (m + 1) * ℓ * (u₁.1 * b₂.1) +
                        t⁻¹ • ((ℓ ^ (m + 1) * p₁.1.1) * b₂.1) := by
                      rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]; ring_nf
                  _ = ℓ ^ (m + 2) * (u₁.1 * b₂.1) := by
                      rw [hp₁_ann, zero_mul, smul_zero, add_zero, ← pow_succ]
              have hpa2 : ℓ ^ (m + 1) * (b₁.1 * a₂) = ℓ ^ (m + 2) * (b₁.1 * u₂.1) := by
                dsimp only [a₂]
                calc ℓ ^ (m + 1) * (b₁.1 * (ℓ * u₂.1 + t⁻¹ • p₂.1.1))
                    = ℓ ^ (m + 1) * ℓ * (b₁.1 * u₂.1) +
                        t⁻¹ • (b₁.1 * (ℓ ^ (m + 1) * p₂.1.1)) := by
                      rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm]; ring_nf
                  _ = ℓ ^ (m + 2) * (b₁.1 * u₂.1) := by
                      rw [hp₂_ann, mul_zero, smul_zero, add_zero, ← pow_succ]
              rw [mul_add, mul_add, hpa1, hpa2, hpow_d]
            have h2 : (((m + 1 : ℝ) * t ^ 2) • ℓ ^ m) * (a₁ * a₂) =
                ((m + 1 : ℝ)) • (ℓ ^ m * (p₁.1.1 * p₂.1.1)) +
                  ((m + 1 : ℝ) * t ^ 2) • (ℓ ^ (m + 2) * (u₁.1 * u₂.1)) := by
              have hprod : ℓ ^ m * (a₁ * a₂) =
                  ℓ ^ (m + 2) * (u₁.1 * u₂.1) +
                    (t⁻¹ * t⁻¹) • (ℓ ^ m * (p₁.1.1 * p₂.1.1)) := by
                have hc1 : ℓ ^ m * ((ℓ * u₁.1) * (t⁻¹ • p₂.1.1)) = 0 := by
                  calc ℓ ^ m * ((ℓ * u₁.1) * (t⁻¹ • p₂.1.1))
                      = t⁻¹ • (u₁.1 * (ℓ ^ (m + 1) * p₂.1.1)) := by
                        rw [mul_smul_comm, mul_smul_comm, pow_succ]; ring_nf
                    _ = 0 := by rw [hp₂_ann, mul_zero, smul_zero]
                have hc2 : ℓ ^ m * ((t⁻¹ • p₁.1.1) * (ℓ * u₂.1)) = 0 := by
                  calc ℓ ^ m * ((t⁻¹ • p₁.1.1) * (ℓ * u₂.1))
                      = t⁻¹ • (u₂.1 * (ℓ ^ (m + 1) * p₁.1.1)) := by
                        rw [smul_mul_assoc, mul_smul_comm, pow_succ]; ring_nf
                    _ = 0 := by rw [hp₁_ann, mul_zero, smul_zero]
                have hsq : ℓ ^ m * ((ℓ * u₁.1) * (ℓ * u₂.1)) = ℓ ^ (m + 2) * (u₁.1 * u₂.1) := by
                  rw [pow_add, sq]; ring
                calc ℓ ^ m * (a₁ * a₂)
                    = ℓ ^ m * ((ℓ * u₁.1) * (ℓ * u₂.1)) +
                        ℓ ^ m * ((ℓ * u₁.1) * (t⁻¹ • p₂.1.1)) +
                        ℓ ^ m * ((t⁻¹ • p₁.1.1) * (ℓ * u₂.1)) +
                        ℓ ^ m * ((t⁻¹ • p₁.1.1) * (t⁻¹ • p₂.1.1)) := by
                      dsimp only [a₁, a₂]; ring
                  _ = ℓ ^ (m + 2) * (u₁.1 * u₂.1) +
                        (t⁻¹ * t⁻¹) • (ℓ ^ m * (p₁.1.1 * p₂.1.1)) := by
                      rw [hsq, hc1, hc2, add_zero, add_zero, smul_mul_smul_comm, mul_smul_comm]
              rw [smul_mul_assoc, hprod, smul_add, smul_smul,
                show ((m + 1 : ℝ) * t ^ 2) * (t⁻¹ * t⁻¹) = (m + 1 : ℝ) by field_simp [ht0],
                add_comm]
            have h3 : (((m + 1 : ℝ) * t ^ 2) • ℓ ^ m) *
                (β * (a₁ * b₂.1 + b₁.1 * a₂ + β * (b₁.1 * b₂.1))) =
                ((m + 1 : ℝ) * t ^ 2) • (ℓ ^ m * (β * (ℓ * u₁.1 * b₂.1 + b₁.1 * (ℓ * u₂.1) +
                  β * (b₁.1 * b₂.1)))) +
                ((m + 1 : ℝ) * t) • (ℓ ^ m * (β * (p₁.1.1 * b₂.1 + b₁.1 * p₂.1.1))) := by
              have hexp : a₁ * b₂.1 + b₁.1 * a₂ + β * (b₁.1 * b₂.1) =
                  (ℓ * u₁.1 * b₂.1 + b₁.1 * (ℓ * u₂.1) + β * (b₁.1 * b₂.1)) +
                  t⁻¹ • (p₁.1.1 * b₂.1 + b₁.1 * p₂.1.1) := by
                dsimp only [a₁, a₂]
                rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add]; abel
              rw [smul_mul_assoc, hexp, mul_add, mul_add, smul_add, mul_smul_comm, mul_smul_comm,
                smul_smul, show ((m + 1 : ℝ) * t ^ 2) * t⁻¹ = (m + 1 : ℝ) * t by field_simp [ht0]]
            have h4 : ((t ^ 2) ^ 2 • projBundlePowRem β ℓ m (t ^ 2)) *
                (a₁ * a₂ + β * (a₁ * b₂.1 + b₁.1 * a₂ + β * (b₁.1 * b₂.1))) =
                t ^ 4 • (projBundlePowRem β ℓ m (t ^ 2) * w_uu) +
                t ^ 3 • (projBundlePowRem β ℓ m (t ^ 2) * w_up) +
                t ^ 2 • (projBundlePowRem β ℓ m (t ^ 2) * w_pp) := by
              have hsum : a₁ * a₂ + β * (a₁ * b₂.1 + b₁.1 * a₂ + β * (b₁.1 * b₂.1)) =
                  w_uu + t⁻¹ • w_up + (t⁻¹ * t⁻¹) • w_pp := by
                dsimp only [a₁, a₂, w_uu, w_up, w_pp]
                simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
                abel
              rw [smul_mul_assoc, hsum, mul_add, mul_add, smul_add, smul_add,
                mul_smul_comm, mul_smul_comm, smul_smul, smul_smul,
                show (t ^ 2) ^ 2 = t ^ 4 by ring,
                show t ^ 4 * t⁻¹ = t ^ 3 by field_simp [ht0],
                show t ^ 4 * (t⁻¹ * t⁻¹) = t ^ 2 by field_simp [ht0]]
            -- Combine all four pieces in `𝒜 d` and apply `degA`
            have hsnd_eq : (projBundleClass (β := β) ℓ (t ^ 2) ^ (d + 1 - 2 * k) *
                ((S t ((u₁, b₁), p₁)).1 * (S t ((u₂, b₂), p₂)).1)).snd =
                (ℓ ^ (d - 2 * k') * (u₁.1 * b₂.1) + ℓ ^ (d - 2 * k') * (b₁.1 * u₂.1) +
                  ℓ ^ (m + 1) * (β * (b₁.1 * b₂.1))) +
                ((m + 1 : ℝ)) • (ℓ ^ m * (p₁.1.1 * p₂.1.1)) +
                ((m + 1 : ℝ) * t ^ 2) • (ℓ ^ (m + 2) * (u₁.1 * u₂.1)) +
                ((m + 1 : ℝ) * t ^ 2) • (ℓ ^ m * (β * (ℓ * u₁.1 * b₂.1 + b₁.1 * (ℓ * u₂.1) +
                  β * (b₁.1 * b₂.1)))) +
                ((m + 1 : ℝ) * t) • (ℓ ^ m * (β * (p₁.1.1 * b₂.1 + b₁.1 * p₂.1.1))) +
                t ^ 4 • (projBundlePowRem β ℓ m (t ^ 2) * w_uu) +
                t ^ 3 • (projBundlePowRem β ℓ m (t ^ 2) * w_up) +
                t ^ 2 • (projBundlePowRem β ℓ m (t ^ 2) * w_pp) := by
              rw [hsub, projBundleClass_pow_succ]
              change ℓ ^ (m + 1) * (a₁ * b₂.1 + b₁.1 * a₂ + β * (b₁.1 * b₂.1)) +
                ((((m + 1 : ℝ) * t ^ 2) • ℓ ^ m) + (t ^ 2) ^ 2 • projBundlePowRem β ℓ m (t ^ 2)) *
                  (a₁ * a₂) +
                β * (((((m + 1 : ℝ) * t ^ 2) • ℓ ^ m) +
                  (t ^ 2) ^ 2 • projBundlePowRem β ℓ m (t ^ 2)) *
                  (a₁ * b₂.1 + b₁.1 * a₂ + β * (b₁.1 * b₂.1))) = _
              have hrearr :
                  ℓ ^ (m + 1) * (a₁ * b₂.1 + b₁.1 * a₂ + β * (b₁.1 * b₂.1)) +
                  ((((m + 1 : ℝ) * t ^ 2) • ℓ ^ m) + (t ^ 2) ^ 2 • projBundlePowRem β ℓ m (t ^ 2)) *
                    (a₁ * a₂) +
                  β * (((((m + 1 : ℝ) * t ^ 2) • ℓ ^ m) +
                    (t ^ 2) ^ 2 • projBundlePowRem β ℓ m (t ^ 2)) *
                    (a₁ * b₂.1 + b₁.1 * a₂ + β * (b₁.1 * b₂.1))) =
                  ℓ ^ (m + 1) * (a₁ * b₂.1 + b₁.1 * a₂ + β * (b₁.1 * b₂.1)) +
                  (((m + 1 : ℝ) * t ^ 2) • ℓ ^ m) * (a₁ * a₂) +
                  (((m + 1 : ℝ) * t ^ 2) • ℓ ^ m) *
                    (β * (a₁ * b₂.1 + b₁.1 * a₂ + β * (b₁.1 * b₂.1))) +
                  ((t ^ 2) ^ 2 • projBundlePowRem β ℓ m (t ^ 2)) *
                    (a₁ * a₂ + β * (a₁ * b₂.1 + b₁.1 * a₂ + β * (b₁.1 * b₂.1))) := by ring
              rw [hrearr, h1, h2, h3, h4]; abel
            change degA ⟨(projBundleClass (β := β) ℓ (t ^ 2) ^ (d + 1 - 2 * k) *
              ((S t ((u₁, b₁), p₁)).1 * (S t ((u₂, b₂), p₂)).1)).snd, _⟩ = _
            have hmem_vec : ∀ hm, (⟨(projBundleClass (β := β) ℓ (t ^ 2) ^ (d + 1 - 2 * k) *
                ((S t ((u₁, b₁), p₁)).1 * (S t ((u₂, b₂), p₂)).1)).snd, hm⟩ : 𝒜 d) =
                ⟨ℓ ^ (d - 2 * k') * (u₁.1 * b₂.1),
                  pow_sub_two_mul_mul_mem_top 𝒜 d hℓ (by omega) u₁.2 b₂.2⟩ +
                ⟨ℓ ^ (d - 2 * k') * (b₁.1 * u₂.1),
                  pow_sub_two_mul_mul_mem_top 𝒜 d hℓ (by omega) b₁.2 u₂.2⟩ +
                ⟨ℓ ^ (m + 1) * (β * (b₁.1 * b₂.1)), by
                  have h := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ (m + 1))
                    (SetLike.GradedMul.mul_mem hβ (SetLike.GradedMul.mul_mem b₁.2 b₂.2))
                  rwa [show m + 1 + (1 + (k' + k')) = d by omega] at h⟩ +
                (m + 1 : ℝ) • ⟨ℓ ^ m * (p₁.1.1 * p₂.1.1),
                  pow_sub_two_mul_mul_mem_top 𝒜 d hℓ hk2 p₁.1.2 p₂.1.2⟩ +
                ((m + 1 : ℝ) * t ^ 2) • ⟨ℓ ^ (m + 2) * (u₁.1 * u₂.1), by
                  have h := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ (m + 2))
                    (SetLike.GradedMul.mul_mem u₁.2 u₂.2)
                  rwa [show m + 2 + (k' + k') = d by omega] at h⟩ +
                ((m + 1 : ℝ) * t ^ 2) • ⟨ℓ ^ m * (β * (ℓ * u₁.1 * b₂.1 + b₁.1 * (ℓ * u₂.1) +
                    β * (b₁.1 * b₂.1))), by
                  have ha1 : ℓ * u₁.1 ∈ 𝒜 k := (lefschetzPredMap 𝒜 hℓ hk1 u₁).2
                  have ha2 : ℓ * u₂.1 ∈ 𝒜 k := (lefschetzPredMap 𝒜 hℓ hk1 u₂).2
                  have h1' : ℓ * u₁.1 * b₂.1 ∈ 𝒜 (k + k') := SetLike.GradedMul.mul_mem ha1 b₂.2
                  have h2' : b₁.1 * (ℓ * u₂.1) ∈ 𝒜 (k + k') := by
                    have h := SetLike.GradedMul.mul_mem b₁.2 ha2; rwa [add_comm] at h
                  have h3' : β * (b₁.1 * b₂.1) ∈ 𝒜 (k + k') := by
                    have h := SetLike.GradedMul.mul_mem hβ (SetLike.GradedMul.mul_mem b₁.2 b₂.2)
                    rwa [show 1 + (k' + k') = k + k' by omega] at h
                  have hsum := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ m)
                    (SetLike.GradedMul.mul_mem hβ
                      (Submodule.add_mem _ (Submodule.add_mem _ h1' h2') h3'))
                  rwa [show m + (1 + (k + k')) = d by omega] at hsum⟩ +
                ((m + 1 : ℝ) * t) • ⟨ℓ ^ m * (β * (p₁.1.1 * b₂.1 + b₁.1 * p₂.1.1)), by
                  have h1' : p₁.1.1 * b₂.1 ∈ 𝒜 (k + k') := SetLike.GradedMul.mul_mem p₁.1.2 b₂.2
                  have h2' : b₁.1 * p₂.1.1 ∈ 𝒜 (k + k') := by
                    have h := SetLike.GradedMul.mul_mem b₁.2 p₂.1.2; rwa [add_comm] at h
                  have hsum := SetLike.GradedMul.mul_mem (pow_mem_of_mem_one 𝒜 hℓ m)
                    (SetLike.GradedMul.mul_mem hβ (Submodule.add_mem _ h1' h2'))
                  rwa [show m + (1 + (k + k')) = d by omega] at hsum⟩ +
                t ^ 4 • ⟨projBundlePowRem β ℓ m (t ^ 2) * w_uu, by
                  have h := SetLike.GradedMul.mul_mem
                    (projBundlePowRem_mem 𝒜 hβ hℓ m (t ^ 2)) hw_uu
                  rwa [hm2k] at h⟩ +
                t ^ 3 • ⟨projBundlePowRem β ℓ m (t ^ 2) * w_up, by
                  have h := SetLike.GradedMul.mul_mem
                    (projBundlePowRem_mem 𝒜 hβ hℓ m (t ^ 2)) hw_up
                  rwa [hm2k] at h⟩ +
                t ^ 2 • ⟨projBundlePowRem β ℓ m (t ^ 2) * w_pp, by
                  have h := SetLike.GradedMul.mul_mem
                    (projBundlePowRem_mem 𝒜 hβ hℓ m (t ^ 2)) hw_pp
                  rwa [hm2k] at h⟩ := fun _ ↦ by
              ext; exact hsnd_eq
            rw [hmem_vec]
            simp only [map_add, map_smul, smul_eq_mul]
            rfl
          refine Tendsto.congr' (EventuallyEq.symm hval) ?_
          have hc1 := continuous_degA_projBundlePowRem_mul 𝒜 hβ hℓ hm2k degA w_uu hw_uu
          have hc2 := continuous_degA_projBundlePowRem_mul 𝒜 hβ hℓ hm2k degA w_up hw_up
          have hc3 := continuous_degA_projBundlePowRem_mul 𝒜 hβ hℓ hm2k degA w_pp hw_pp
          have hcont : Continuous (fun t : ℝ ↦
              B₀ ((u₁, b₁), p₁) ((u₂, b₂), p₂) +
              (m + 1 : ℝ) * t ^ 2 * c_u1u2 +
              (m + 1 : ℝ) * t ^ 2 * c_b12 +
              (m + 1 : ℝ) * t * c_pb +
              t ^ 4 * degA ⟨projBundlePowRem β ℓ m (t ^ 2) * w_uu, by
                have h := SetLike.GradedMul.mul_mem
                  (projBundlePowRem_mem 𝒜 hβ hℓ m (t ^ 2)) hw_uu
                rwa [hm2k] at h⟩ +
              t ^ 3 * degA ⟨projBundlePowRem β ℓ m (t ^ 2) * w_up, by
                have h := SetLike.GradedMul.mul_mem
                  (projBundlePowRem_mem 𝒜 hβ hℓ m (t ^ 2)) hw_up
                rwa [hm2k] at h⟩ +
              t ^ 2 * degA ⟨projBundlePowRem β ℓ m (t ^ 2) * w_pp, by
                have h := SetLike.GradedMul.mul_mem
                  (projBundlePowRem_mem 𝒜 hβ hℓ m (t ^ 2)) hw_pp
                rwa [hm2k] at h⟩) :=
            ((((((continuous_const.add
              ((continuous_const.mul (continuous_pow 2)).mul continuous_const)).add
              ((continuous_const.mul (continuous_pow 2)).mul continuous_const)).add
              ((continuous_const.mul continuous_id).mul continuous_const)).add
              ((continuous_pow 4).mul hc1)).add
              ((continuous_pow 3).mul hc2)).add
              ((continuous_pow 2).mul hc3))
          simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        -- Symmetry, nondegeneracy, and exact signature of `B₀`
        have hHsym : H.IsSymm := ⟨fun x y ↦ by
          dsimp only [H]
          simp only [LinearMap.mk₂_apply]
          rw [(isSymm_lefschetzBilin 𝒜 d degA hℓ k' (by omega)).eq x.1 y.2,
            (isSymm_lefschetzBilin 𝒜 d degA hℓ k' (by omega)).eq x.2 y.1,
            add_comm (QA_prev y.2 x.1) (QA_prev y.1 x.2)]
          congr 2; ext; simp [mul_comm]⟩
        have hndPrev := lefschetzBilin_nondegenerate_of_poincare_hardLefschetz 𝒜 d hKP.1 hKP.2.1
          k' (by omega)
        have hHnd : H.Nondegenerate := by
          have hleft : H.SeparatingLeft := by
            intro ⟨u, b⟩ hx
            have hb0 : b = 0 := hndPrev.1 b fun u' ↦ by
              have h := hx (u', 0)
              dsimp only [H] at h
              rw [LinearMap.mk₂_apply] at h
              have h0 : ∀ hm, degA ⟨ℓ ^ (m + 1) * (β * (b.1 * (0 : 𝒜 k').1)), hm⟩ = 0 :=
                fun _ ↦ by rw [← map_zero degA]; congr 1; ext; simp
              rw [map_zero, zero_add, h0, add_zero] at h
              exact h
            have hu0 : u = 0 := hndPrev.1 u fun b' ↦ by
              have h := hx (0, b')
              dsimp only [H] at h
              rw [LinearMap.mk₂_apply] at h
              have h0 : ∀ hm, degA ⟨ℓ ^ (m + 1) * (β * (b.1 * b'.1)), hm⟩ = 0 :=
                fun _ ↦ by rw [← map_zero degA]; congr 1; ext; simp [hb0]
              rw [map_zero, add_zero, h0, add_zero] at h
              exact h
            exact Prod.ext hu0 hb0
          exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ by rw [hHsym.eq]; exact hy x⟩
        let UH : Submodule ℝ (𝒜 k' × 𝒜 k') := LinearMap.range (LinearMap.inl ℝ (𝒜 k') (𝒜 k'))
        have hUHdim : Module.finrank ℝ UH = Module.finrank ℝ (𝒜 k') :=
          LinearMap.finrank_range_of_inj LinearMap.inl_injective
        have hUHbal := sigPos_and_sigNeg_eq_of_isotropic hHsym hHnd
          (by rw [hUHdim, Module.finrank_prod]; omega)
          (by
            rintro _ ⟨u, rfl⟩
            dsimp only [H]
            rw [LinearMap.mk₂_apply]
            simp only [LinearMap.inl_apply]
            have h0 : ∀ hm, degA ⟨ℓ ^ (m + 1) * (β * ((0 : 𝒜 k').1 * (0 : 𝒜 k').1)), hm⟩ = 0 :=
              fun _ ↦ by rw [← map_zero degA]; congr 1; ext; simp
            rw [map_zero, LinearMap.map_zero₂, add_zero, h0, add_zero])
        rw [hUHdim] at hUHbal
        have hB₀sym : B₀.IsSymm := ⟨fun w₁ w₂ ↦ by
          change H w₁.1 w₂.1 + (m + 1 : ℝ) * QA_cur w₁.2.1 w₂.2.1 =
            H w₂.1 w₁.1 + (m + 1 : ℝ) * QA_cur w₂.2.1 w₁.2.1
          rw [hHsym.eq, (isSymm_lefschetzBilin 𝒜 d degA hℓ k hk2).eq]⟩
        have hm1pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
        have hradP := radical_restrict_kahlerPrimitive_eq_bot 𝒜 d hKP.1 hKP.2.1 hk1 hk2
        have hB₀Q : B₀.toQuadraticMap = H.toQuadraticMap.prod
            ((m + 1 : ℝ) • (QA_cur.toQuadraticMap.restrict (kahlerPrimitive 𝒜 d ℓ k))) := by
          ext w; rfl
        have hB₀nd : B₀.Nondegenerate := by
          have hleft : B₀.SeparatingLeft := by
            intro ⟨x, p⟩ h0
            have hx0 : x = 0 := hHnd.1 x fun x' ↦ by
              have h := h0 (x', 0)
              simpa [B₀] using h
            have hp0 : p = 0 := by
              have hmem : p ∈ (QA_cur.toQuadraticMap.restrict
                  (kahlerPrimitive 𝒜 d ℓ k)).radical := by
                rw [QuadraticMap.mem_radical_iff']
                have hbil : ∀ q : kahlerPrimitive 𝒜 d ℓ k, QA_cur p.1 q.1 = 0 := fun q ↦ by
                  have h := h0 (0, q)
                  change H x 0 + (m + 1 : ℝ) * QA_cur p.1 q.1 = 0 at h
                  rw [map_zero, zero_add] at h
                  exact (mul_eq_zero.mp h).resolve_left hm1pos.ne'
                refine ⟨hbil p, fun q ↦ ?_⟩
                change QA_cur (p.1 + q.1) (p.1 + q.1) = QA_cur q.1 q.1
                simp only [map_add, LinearMap.add_apply, hbil p, hbil q, zero_add]
                rw [(isSymm_lefschetzBilin 𝒜 d degA hℓ k hk2).eq q.1 p.1, hbil q, zero_add]
              rwa [hradP, Submodule.mem_bot] at hmem
            exact Prod.ext hx0 hp0
          exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ by rw [hB₀sym.eq]; exact hy x⟩
        have hfinP : Module.finrank ℝ (𝒜 k') + Module.finrank ℝ (kahlerPrimitive 𝒜 d ℓ k) =
            Module.finrank ℝ (𝒜 (k' + 1)) := by
          have h := eP.finrank_eq
          rwa [Module.finrank_prod] at h
        have hsigP_eq : sigPos B₀.toQuadraticMap = Module.finrank ℝ (𝒜 k') +
            sigPos (QA_cur.toQuadraticMap.restrict (kahlerPrimitive 𝒜 d ℓ k)) := by
          rw [hB₀Q, QuadraticForm.sigPos_prod, hUHbal.1,
            QuadraticForm.sigPos_smul_of_pos _ hm1pos]
        have hsigN_eq : sigNeg B₀.toQuadraticMap = Module.finrank ℝ (𝒜 k') +
            sigNeg (QA_cur.toQuadraticMap.restrict (kahlerPrimitive 𝒜 d ℓ k)) := by
          rw [hB₀Q, QuadraticForm.sigNeg_prod, hUHbal.2,
            QuadraticForm.sigNeg_smul_of_pos _ hm1pos]
        have hPsum := QuadraticForm.sigPos_add_sigNeg_add_radical
          (Q := QA_cur.toQuadraticMap.restrict (kahlerPrimitive 𝒜 d ℓ k))
        rw [hradP, finrank_bot, add_zero] at hPsum
        have hev :=
          LinearMap.BilinForm.eventually_sig_eq_of_tendsto_nondegenerate htend hB₀sym hB₀nd
        filter_upwards [hev, self_mem_nhdsWithin] with t ⟨hp, hn, hrad⟩ ht
        have hequiv : (B t).toQuadraticMap.Equivalent (Qp t k hk).toQuadraticMap :=
          ⟨{ toLinearEquiv := LinearEquiv.ofBijective (S t) (hS_bij t (ne_of_gt ht))
             map_app' := fun _ ↦ rfl }⟩
        have hradQ : (Qp t k hk).toQuadraticMap.radical = ⊥ := by
          have hsumQ :=
            QuadraticForm.sigPos_add_sigNeg_add_radical (Q := (Qp t k hk).toQuadraticMap)
          have hsumB := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := (B t).toQuadraticMap)
          rw [hrad, finrank_bot, add_zero] at hsumB
          rw [← hequiv.sigPos_eq, ← hequiv.sigNeg_eq,
            ← (LinearEquiv.ofBijective (S t) (hS_bij t (ne_of_gt ht))).finrank_eq] at hsumQ
          exact Submodule.finrank_eq_zero.mp (by omega)
        refine ⟨hradQ, fun h ↦ absurd h (Nat.succ_ne_zero k'),
          fun _ ↦ ⟨fun hevK ↦ ?_, fun hoddK ↦ ?_⟩⟩
        · have hposP : (QA_cur.toQuadraticMap.restrict (kahlerPrimitive 𝒜 d ℓ k)).PosDef := by
            intro v hv0
            have h := hKP.2.2 k hk2 v.1 v.2 (fun h0 ↦ hv0 (Subtype.ext h0))
            rw [hevK.neg_one_pow, one_mul] at h
            exact h
          have hneg0 := (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hposP |>.1
          rw [← hequiv.sigPos_eq, ← hequiv.sigNeg_eq, hp, hn, hsigP_eq, hsigN_eq, hneg0, add_zero]
          exact ⟨by omega, rfl⟩
        · have hnegP : (-(QA_cur.toQuadraticMap.restrict (kahlerPrimitive 𝒜 d ℓ k))).PosDef := by
            intro v hv0
            have h := hKP.2.2 k hk2 v.1 v.2 (fun h0 ↦ hv0 (Subtype.ext h0))
            rw [hoddK.neg_one_pow, neg_one_mul] at h
            exact h
          have hpos0 := (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hnegP |>.1
          rw [sigNeg_neg] at hpos0
          rw [← hequiv.sigPos_eq, ← hequiv.sigNeg_eq, hp, hn, hsigP_eq, hsigN_eq, hpos0, add_zero]
          exact ⟨rfl, by omega⟩
  have hall := Filter.eventually_all.mpr hstep
  filter_upwards [hall] with t ht
  have hHL : SatisfiesHardLefschetz (projBundlePiece 𝒜 hβ) (d + 1)
      (projBundleClass_mem_one 𝒜 hβ hℓ (t ^ 2)) := by
    intro k hk
    have hrad := (ht ⟨k, by omega⟩).1
    have hfin := finrank_eq_finrank_sub_of_satisfiesPoincareDuality
      (projBundlePiece 𝒜 hβ) (d + 1) hPD k (by omega)
    have hinj : Function.Injective
        (lefschetzMap (projBundlePiece 𝒜 hβ) (d + 1)
          (projBundleClass_mem_one 𝒜 hβ hℓ (t ^ 2)) k hk) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hmem : x ∈ (Qp t k hk).toQuadraticMap.radical := by
        rw [QuadraticMap.mem_radical_iff']
        have hbil : ∀ y, Qp t k hk x y = 0 := fun y ↦ by
          rw [lefschetzBilin_apply]
          have hmul : projBundleClass (β := β) ℓ (t ^ 2) ^ (d + 1 - 2 * k) * (x.1 * y.1) = 0 := by
            rw [← mul_assoc]
            have hLx : projBundleClass (β := β) ℓ (t ^ 2) ^ (d + 1 - 2 * k) * x.1 = 0 :=
              congrArg Subtype.val hx
            rw [hLx, zero_mul]
          rw [← map_zero (projBundleDeg 𝒜 hβ d degA)]; congr 1; apply Subtype.ext; exact hmul
        refine ⟨hbil x, fun y ↦ ?_⟩
        change Qp t k hk (x + y) (x + y) = Qp t k hk y y
        simp only [map_add, LinearMap.add_apply, hbil x, hbil y, zero_add]
        rw [(isSymm_lefschetzBilin _ _ _ _ _ _).eq y x, hbil y, zero_add]
      rwa [hrad, Submodule.mem_bot] at hmem
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  have hHR : SatisfiesHodgeRiemann (projBundlePiece 𝒜 hβ) (d + 1)
      (projBundleDeg 𝒜 hβ d degA) (projBundleClass_mem_one 𝒜 hβ hℓ (t ^ 2)) := by
    rw [satisfiesHodgeRiemann_iff_sig (projBundlePiece 𝒜 hβ) (d + 1) hvanP hPD hHL]
    refine ⟨((ht ⟨0, by omega⟩).2.1 rfl).1, fun k hk1 hk2 ↦ ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩⟩
    · have h1 := ((ht ⟨k, by omega⟩).2.2 hk1).1 hev
      have hkprev : Odd (k - 1) := by
        rcases hev with ⟨r, hr⟩
        exact ⟨r - 1, by omega⟩
      have hk2' : 1 ≤ k - 1 := by rcases hev with ⟨r, hr⟩; omega
      have h2 := ((ht ⟨k - 1, by omega⟩).2.2 hk2').2 hkprev
      rw [h1.2, h2.2]
    · have h1 := ((ht ⟨k, by omega⟩).2.2 hk1).2 hodd
      by_cases hk1eq : k = 1
      · subst hk1eq
        dsimp only at h1
        have h0 := (ht ⟨0, by omega⟩).2.1 rfl
        rw [h1.1, h0.2]
      · have hkprev : Even (k - 1) := by
          rcases hodd with ⟨r, hr⟩
          exact ⟨r, by omega⟩
        have hk2' : 1 ≤ k - 1 := by rcases hodd with ⟨r, hr⟩; omega
        have h2 := ((ht ⟨k - 1, by omega⟩).2.2 hk2').1 hkprev
        rw [h1.1, h2.1]
  exact ⟨hPD, hHL, hHR⟩

/-- Existence of an arbitrarily small `ε ∈ (0, δ)` for which `ProjBundle β` satisfies the Kähler
package at `ℓ + ε · t`. -/
theorem exists_pos_lt_satisfiesKahlerPackage_projBundle (𝒜 : ℕ → Submodule ℝ A)
    [SetLike.GradedMonoid 𝒜] [∀ k, FiniteDimensional ℝ (𝒜 k)] {β : A} (hβ : β ∈ 𝒜 1)
    (d : ℕ) (hvan : ∀ k, d < k → 𝒜 k = ⊥) {degA : 𝒜 d →ₗ[ℝ] ℝ} {ℓ : A} {hℓ : ℓ ∈ 𝒜 1}
    (hKP : SatisfiesKahlerPackage 𝒜 d degA hℓ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
      SatisfiesKahlerPackage (projBundlePiece 𝒜 hβ) (d + 1) (projBundleDeg 𝒜 hβ d degA)
        (projBundleClass_mem_one 𝒜 hβ hℓ ε) := by
  have h1 := eventually_satisfiesKahlerPackage_projBundle 𝒜 hβ d hvan hKP
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ^ 2 < δ := by
    have hcont : Continuous (fun t : ℝ ↦ t ^ 2) := continuous_pow 2
    have hmem : {t : ℝ | t ^ 2 < δ} ∈ 𝓝 (0 : ℝ) :=
      (isOpen_lt hcont continuous_const).mem_nhds (by simpa using hδ)
    exact nhdsWithin_le_nhds hmem
  have h0 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) < t := self_mem_nhdsWithin
  obtain ⟨t, ⟨ht_pos, ht_lt⟩, ht_KP⟩ := ((h0.and h2).and h1).exists
  exact ⟨t ^ 2, pow_pos ht_pos 2, ht_lt, ht_KP⟩

end ProjBundleKahler

end GradedAlgebra
