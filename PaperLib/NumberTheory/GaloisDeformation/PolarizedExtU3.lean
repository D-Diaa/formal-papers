module
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Polarized `U(3)` Extensions, Crystalline and Steinberg Local Conditions, and Selmer Torsion
Formalizes J. Bellaïche and G. Chenevier (*Ann. Sci. École Norm. Sup.* (4) **37** (2004), 611–662,
Thm. 1 and Sec. 5 / Prop. 5.3) and E. Urban (*Compos. Math.* **118** (1999), 143–163, Thm. 1.1). -/
@[expose] public section
open scoped BigOperators Matrix
namespace NumberTheory.GaloisDeformation.PolarizedExtU3
/-! ### 1. Concrete `(2 ⊕ 1)`-Intertwining Cocycles and Polarized Adjoint Duality -/
section IntertwiningCocycles
private theorem ext_vecTwo {α : Type*} {u v : Fin 2 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := funext fun | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1
private theorem ext_matTwo {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α} (h00 : A 0 0 = B 0 0)
    (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := Matrix.ext fun
  | ⟨0, _⟩, ⟨0, _⟩ => h00 | ⟨0, _⟩, ⟨1, _⟩ => h01 | ⟨1, _⟩, ⟨0, _⟩ => h10 | ⟨1, _⟩, ⟨1, _⟩ => h11
private theorem ext_matThree {α : Type*} {A B : Matrix (Fin 3) (Fin 3) α} (h00 : A 0 0 = B 0 0)
    (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1)
    (h12 : A 1 2 = B 1 2) (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) :
    A = B := Matrix.ext fun
  | ⟨0, _⟩, ⟨0, _⟩ => h00 | ⟨0, _⟩, ⟨1, _⟩ => h01 | ⟨0, _⟩, ⟨2, _⟩ => h02
  | ⟨1, _⟩, ⟨0, _⟩ => h10 | ⟨1, _⟩, ⟨1, _⟩ => h11 | ⟨1, _⟩, ⟨2, _⟩ => h12
  | ⟨2, _⟩, ⟨0, _⟩ => h20 | ⟨2, _⟩, ⟨1, _⟩ => h21 | ⟨2, _⟩, ⟨2, _⟩ => h22
/-- Explicit `2 × 2` matrix constructor from four entries `a, b, c, d`. -/
def matTwo {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![a, b], ![c, d]]
/-- Entry evaluations `(0, 0), (0, 1), (1, 0), (1, 1)` of `matTwo a b c d`. -/
@[scoped simp] theorem matTwo_entries {R : Type*} (a b c d : R) :
    matTwo a b c d 0 0 = a ∧ matTwo a b c d 0 1 = b ∧
    matTwo a b c d 1 0 = c ∧ matTwo a b c d 1 1 = d := ⟨rfl, rfl, rfl, rfl⟩
private theorem trace_sub_mul_self {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    (A.trace • (1 : Matrix (Fin 2) (Fin 2) R) - A) * A = A.det • 1 := by
  refine ext_matTwo ?_ ?_ ?_ ?_
  · simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
private theorem mulVec_eq_zero_of_isUnit_det {R : Type*} [CommRing R]
    {A : Matrix (Fin 2) (Fin 2) R} (hdet : IsUnit A.det) {v : Fin 2 → R} (hv : A.mulVec v = 0) :
    v = 0 := by
  have hadj : (A.det • (1 : Matrix (Fin 2) (Fin 2) R)).mulVec v = 0 := by
    rw [← trace_sub_mul_self, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  rcases hdet with ⟨u, hu⟩
  refine funext fun i ↦ ?_
  have hi := congrFun hadj i
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi
  simpa [← hu, ← mul_assoc] using congrArg (fun r ↦ (↑u⁻¹ : R) * r) hi
/-- Upper-block-triangular `(2 + 1) × (2 + 1)` extension matrix from `(A, v, d)`. -/
def upperExtMat {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    (v : Fin 2 → R) (d : R) : Matrix (Fin 3) (Fin 3) R := Matrix.of fun i j ↦
  if hi : i.val < 2 then if hj : j.val < 2 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else v ⟨i.val, hi⟩
  else if j.val < 2 then 0 else d
private theorem upperExtMat_congr {R : Type*} [CommRing R] {A₁ A₂ : Matrix (Fin 2) (Fin 2) R}
    {v₁ v₂ : Fin 2 → R} {d₁ d₂ : R} (hA : A₁ = A₂) (hv : v₁ = v₂) (hd : d₁ = d₂) :
    upperExtMat A₁ v₁ d₁ = upperExtMat A₂ v₂ d₂ := hA ▸ hv ▸ hd ▸ rfl
/-- Block multiplication law for `(2 + 1)` upper-triangular extension matrices. -/
theorem upperExtMat_mul {R : Type*} [CommRing R] (A₁ A₂ : Matrix (Fin 2) (Fin 2) R)
    (v₁ v₂ : Fin 2 → R) (d₁ d₂ : R) : upperExtMat A₁ v₁ d₁ * upperExtMat A₂ v₂ d₂ =
      upperExtMat (A₁ * A₂) (A₁.mulVec v₂ + d₂ • v₁) (d₁ * d₂) := by
  have hs : ∀ f : Fin 3 → R, ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := Fin.sum_univ_three
  refine ext_matThree (by simp [upperExtMat, Matrix.mul_apply, hs, Fin.sum_univ_two])
    (by simp [upperExtMat, Matrix.mul_apply, hs, Fin.sum_univ_two]) ?_
    (by simp [upperExtMat, Matrix.mul_apply, hs, Fin.sum_univ_two])
    (by simp [upperExtMat, Matrix.mul_apply, hs, Fin.sum_univ_two]) ?_
    (by simp [upperExtMat, Matrix.mul_apply, hs]) (by simp [upperExtMat, Matrix.mul_apply, hs])
    (by simp [upperExtMat, Matrix.mul_apply, hs])
  · simp [upperExtMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, hs, Fin.sum_univ_two]
    ring
  · simp [upperExtMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, hs, Fin.sum_univ_two]
    ring
/-- Identity, determinant, and trace formulas for `upperExtMat`. -/
theorem upperExtMat_one_det_trace {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    (v : Fin 2 → R) (d : R) : upperExtMat (1 : Matrix (Fin 2) (Fin 2) R) 0 1 = 1 ∧
    (upperExtMat A v d).det = A.det * d ∧ (upperExtMat A v d).trace = A.trace + d := by
  refine ⟨ext_matThree rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_,
    by simp [Matrix.trace, Matrix.diag, upperExtMat, Fin.sum_univ_three, Fin.sum_univ_two]⟩
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp [upperExtMat]
  ring
/-- Unipotent `3 × 3` change-of-basis matrix `upperExtMat 1 x 1` attached to `x : Fin 2 → R`. -/
def unipotentThree {R : Type*} [CommRing R] (x : Fin 2 → R) : Matrix (Fin 3) (Fin 3) R :=
  upperExtMat 1 x 1
/-- Unipotent inverse law and off-diagonal conjugation shift on `upperExtMat`. -/
theorem conj_unipotentThree_upperExtMat {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    (v x : Fin 2 → R) (d : R) : unipotentThree (-x) * unipotentThree x = 1 ∧
    unipotentThree (-x) * upperExtMat A v d * unipotentThree x =
      upperExtMat A (v + (A - d • (1 : Matrix (Fin 2) (Fin 2) R)).mulVec x) d := by
  refine ⟨?_, ?_⟩
  · rw [unipotentThree, unipotentThree, upperExtMat_mul]
    simpa using (upperExtMat_one_det_trace (1 : Matrix (Fin 2) (Fin 2) R) 0 1).1
  · rw [unipotentThree, unipotentThree, upperExtMat_mul, upperExtMat_mul]
    refine upperExtMat_congr (by simp) (ext_vecTwo ?_ ?_) (by ring)
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
/-- Reducible `(2 ⊕ 1)` representation and Hermitian polarization tuple for `G` over `R`. -/
structure PolarizedRepPair (G R : Type*) [Monoid G] [CommRing R] where
  /-- Two-dimensional diagonal matrix block `ρ₂ : G →* Matrix (Fin 2) (Fin 2) R`. -/
  repTwo : G →* Matrix (Fin 2) (Fin 2) R
  /-- One-dimensional diagonal character `χ₁ : G →* R`. -/
  charOne : G →* R
  /-- Coefficient ring involution `τ : R →+* R`. -/
  ringInv : R →+* R
  /-- Outer monoid involution `θ : G →* G`. -/
  groupInv : G →* G
  /-- `2 × 2` Hermitian form matrix `J₂` polarizing `repTwo`. -/
  hermMat : Matrix (Fin 2) (Fin 2) R
  /-- Scalar Hermitian factor `j₁` polarizing `charOne`. -/
  hermScalar : R
/-- Extensionality theorem for `PolarizedRepPair`. -/
theorem polarizedRepPair_ext {G R : Type*} [Monoid G] [CommRing R] {P₁ P₂ : PolarizedRepPair G R}
    (hrep : P₁.repTwo = P₂.repTwo) (hchar : P₁.charOne = P₂.charOne)
    (hring : P₁.ringInv = P₂.ringInv) (hgrp : P₁.groupInv = P₂.groupInv)
    (hherm : P₁.hermMat = P₂.hermMat) (hscal : P₁.hermScalar = P₂.hermScalar) : P₁ = P₂ :=
  (PolarizedRepPair.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hrep, hchar, hring, hgrp, hherm, hscal⟩
/-- `τ`-conjugate transpose `(A^{*,τ})_{i, j} = τ(A_{j, i})` of a `2 × 2` matrix. -/
def conjTransTwo {R : Type*} [CommRing R] (τ : R →+* R)
    (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ τ (A j i)
/-- Unitary polarization predicate for `P : PolarizedRepPair G R`. -/
def IsPolarizedRepPair {G R : Type*} [Monoid G] [CommRing R] (P : PolarizedRepPair G R) : Prop :=
  (∀ r : R, P.ringInv (P.ringInv r) = r) ∧ (∀ g : G, P.groupInv (P.groupInv g) = g) ∧
  (conjTransTwo P.ringInv P.hermMat = P.hermMat ∧ P.ringInv P.hermScalar = P.hermScalar ∧
    IsUnit P.hermMat.det ∧ IsUnit P.hermScalar) ∧
  (∀ g : G, conjTransTwo P.ringInv (P.repTwo (P.groupInv g)) * P.hermMat * P.repTwo g =
      P.hermMat ∧ P.ringInv (P.charOne (P.groupInv g)) * P.charOne g = 1)
/-- Sesquilinear `J₂`-Hermitian pairing `⟨v₁, v₂⟩_{J₂}` on `Fin 2 → R`. -/
def hermitianBlockPairing {G R : Type*} [Monoid G] [CommRing R] (P : PolarizedRepPair G R)
    (v₁ v₂ : Fin 2 → R) : R := dotProduct (fun i ↦ P.ringInv (v₁ i)) (P.hermMat.mulVec v₂)
/-- Conjugate-transpose anti-multiplicativity, symmetry, invariance, and nondegeneracy. -/
theorem hermitianBlockPairing_duality {G R : Type*} [Monoid G] [CommRing R]
    {P : PolarizedRepPair G R} (hP : IsPolarizedRepPair P) (g : G) (v₁ v₂ : Fin 2 → R)
    (A B : Matrix (Fin 2) (Fin 2) R) :
    conjTransTwo P.ringInv (A * B) = conjTransTwo P.ringInv B * conjTransTwo P.ringInv A ∧
    P.ringInv (hermitianBlockPairing P v₁ v₂) = hermitianBlockPairing P v₂ v₁ ∧
    hermitianBlockPairing P ((P.repTwo (P.groupInv g)).mulVec v₁) ((P.repTwo g).mulVec v₂) =
      hermitianBlockPairing P v₁ v₂ ∧
    ((∀ w : Fin 2 → R, hermitianBlockPairing P w v₂ = 0) → v₂ = 0) := by
  have hJ (i j : Fin 2) : P.ringInv (P.hermMat j i) = P.hermMat i j :=
    congrFun (congrFun hP.2.2.1.1 i) j
  refine ⟨Matrix.ext fun _ _ ↦ by simp [conjTransTwo, Matrix.mul_apply, Fin.sum_univ_two,
      map_add, map_mul, mul_comm], ?_, ?_, fun hzero ↦
    mulVec_eq_zero_of_isUnit_det hP.2.2.1.2.2.1 (ext_vecTwo
      (by simpa [hermitianBlockPairing, dotProduct, Fin.sum_univ_two] using hzero ![1, 0])
      (by simpa [hermitianBlockPairing, dotProduct, Fin.sum_univ_two] using hzero ![0, 1]))⟩
  · simp [hermitianBlockPairing, dotProduct, Matrix.mulVec, Fin.sum_univ_two, map_add, map_mul,
      hP.1, hJ 0 0, hJ 0 1, hJ 1 0, hJ 1 1]
    ring
  · have h00 := congrFun (congrFun (hP.2.2.2 g).1 0) 0
    have h01 := congrFun (congrFun (hP.2.2.2 g).1 0) 1
    have h10 := congrFun (congrFun (hP.2.2.2 g).1 1) 0
    have h11 := congrFun (congrFun (hP.2.2.2 g).1 1) 1
    simp only [conjTransTwo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply] at h00 h01 h10 h11
    simp only [hermitianBlockPairing, dotProduct, Matrix.mulVec, Fin.sum_univ_two, map_add, map_mul]
    linear_combination (P.ringInv (v₁ 0) * v₂ 0) * h00 + (P.ringInv (v₁ 0) * v₂ 1) * h01 +
      (P.ringInv (v₁ 1) * v₂ 0) * h10 + (P.ringInv (v₁ 1) * v₂ 1) * h11
/-- `R`-submodule `Z¹(G, P)` of `(2 ⊕ 1)`-intertwining `1`-cocycles in `G → Fin 2 → R`. -/
def cocycleSubmod {G R : Type*} [Monoid G] [CommRing R] (P : PolarizedRepPair G R) :
    Submodule R (G → Fin 2 → R) where
  carrier := {u | ∀ g h : G, u (g * h) = (P.repTwo g).mulVec (u h) + P.charOne h • u g}
  zero_mem' _ _ := by simp
  add_mem' {u₁ u₂} h₁ h₂ g h := by
    simp only [Pi.add_apply, h₁ g h, h₂ g h, Matrix.mulVec_add, smul_add]
    abel
  smul_mem' r u hu g h := by
    simp only [Pi.smul_apply, hu g h, Matrix.mulVec_smul, smul_add, smul_comm r (P.charOne h)]
/-- Identity vanishing and `3 × 3` multiplicative characterization of `cocycleSubmod P`. -/
theorem cocycleSubmod_one_and_mul_iff {G R : Type*} [Monoid G] [CommRing R]
    (P : PolarizedRepPair G R) (u : G → Fin 2 → R) : (u ∈ cocycleSubmod P → u 1 = 0) ∧
    ((∀ g h : G, upperExtMat (P.repTwo (g * h)) (u (g * h)) (P.charOne (g * h)) =
        upperExtMat (P.repTwo g) (u g) (P.charOne g) *
          upperExtMat (P.repTwo h) (u h) (P.charOne h)) ↔ u ∈ cocycleSubmod P) := by
  refine ⟨fun hu ↦ ?_, ⟨fun hmul g h ↦ ?_, fun hu g h ↦ by
    rw [upperExtMat_mul, map_mul, map_mul, hu g h]⟩⟩
  · have h11 := hu 1 1
    rw [mul_one, map_one, map_one, Matrix.one_mulVec, one_smul] at h11
    exact (((sub_self (u 1)).symm.trans (congrArg (· - u 1) h11)).trans
      (add_sub_cancel_right (u 1) (u 1))).symm
  · have hgh := hmul g h
    rw [upperExtMat_mul, map_mul, map_mul] at hgh
    exact ext_vecTwo (congrFun (congrFun hgh 0) 2) (congrFun (congrFun hgh 1) 2)
/-- Principal `(2 ⊕ 1)` coboundary `g ↦ (ρ₂(g) - χ₁(g) • I₂) x` attached to `x : Fin 2 → R`. -/
def coboundaryVec {G R : Type*} [Monoid G] [CommRing R] (P : PolarizedRepPair G R)
    (x : Fin 2 → R) (g : G) : Fin 2 → R := (P.repTwo g - P.charOne g • 1).mulVec x
/-- `R`-submodule `B¹(G, P) ≤ (G → Fin 2 → R)` of principal `(2 ⊕ 1)` coboundaries. -/
def coboundarySubmod {G R : Type*} [Monoid G] [CommRing R] (P : PolarizedRepPair G R) :
    Submodule R (G → Fin 2 → R) where
  carrier := Set.range (coboundaryVec P)
  zero_mem' := ⟨0, funext fun _ ↦ Matrix.mulVec_zero _⟩
  add_mem' := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ⟨x + y, hx ▸ hy ▸ funext fun _ ↦ Matrix.mulVec_add _ x y⟩
  smul_mem' := fun r _ ⟨x, hx⟩ ↦ ⟨r • x, hx ▸ funext fun _ ↦ Matrix.mulVec_smul _ r x⟩
/-- Corestricted `R`-linear coboundary map `(Fin 2 → R) →ₗ[R] cocycleSubmod P`. -/
def coboundaryToCocycleLM {G R : Type*} [Monoid G] [CommRing R] (P : PolarizedRepPair G R) :
    (Fin 2 → R) →ₗ[R] cocycleSubmod P where
  toFun x := ⟨coboundaryVec P x, fun g h ↦ by
    simp only [coboundaryVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, map_mul,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, smul_sub, smul_smul,
      mul_comm (P.charOne g) (P.charOne h)]
    abel⟩
  map_add' x y := Subtype.ext (funext fun _ ↦ Matrix.mulVec_add _ x y)
  map_smul' r x := Subtype.ext (funext fun _ ↦ Matrix.mulVec_smul _ r x)
/-- Canonical `R`-linear cohomology class projection onto `Z¹(G, P) ⧸ B¹(G, P)`. -/
def cohomologyClassLM {G R : Type*} [Monoid G] [CommRing R] (P : PolarizedRepPair G R) :
    cocycleSubmod P →ₗ[R] (cocycleSubmod P ⧸ LinearMap.range (coboundaryToCocycleLM P)) :=
  Submodule.mkQ (LinearMap.range (coboundaryToCocycleLM P))
/-- Coboundary cocycle membership, submodule inclusion, and kernel of `cohomologyClassLM P`. -/
theorem cohomologyClassLM_eq_zero_iff {G R : Type*} [Monoid G] [CommRing R]
    (P : PolarizedRepPair G R) (z : cocycleSubmod P) (x : Fin 2 → R) :
    coboundaryVec P x ∈ cocycleSubmod P ∧ coboundarySubmod P ≤ cocycleSubmod P ∧
    (coboundaryToCocycleLM P x).1 = coboundaryVec P x ∧
    (cohomologyClassLM P z = 0 ↔ z.1 ∈ coboundarySubmod P) := by
  refine ⟨(coboundaryToCocycleLM P x).2, fun _ ⟨y, hy⟩ ↦ hy ▸ (coboundaryToCocycleLM P y).2,
    rfl, ?_⟩
  rw [cohomologyClassLM, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩⟩
/-- Unramified `1`-cocycle submodule `Z¹_ur(G, P, I)` of cocycles vanishing on inertia `I`. -/
def unramifiedCocycleSubmod {G R : Type*} [Monoid G] [CommRing R] (P : PolarizedRepPair G R)
    (I : Set G) : Submodule R (G → Fin 2 → R) where
  carrier := {u | u ∈ cocycleSubmod P ∧ ∀ g ∈ I, u g = 0}
  zero_mem' := ⟨(cocycleSubmod P).zero_mem, fun _ _ ↦ rfl⟩
  add_mem' h₁ h₂ := ⟨(cocycleSubmod P).add_mem h₁.1 h₂.1, fun g hg ↦ by simp [h₁.2 g hg, h₂.2 g hg]⟩
  smul_mem' r _ hu := ⟨(cocycleSubmod P).smul_mem r hu.1, fun g hg ↦ by simp [hu.2 g hg]⟩
/-- Local unramified (`H¹_f`) submodule inside `Z¹(G, P) ⧸ B¹(G, P)` on inertia `I`. -/
def urLocalH1f {G R : Type*} [Monoid G] [CommRing R] (P : PolarizedRepPair G R) (I : Set G) :
    Submodule R (cocycleSubmod P ⧸ LinearMap.range (coboundaryToCocycleLM P)) :=
  ((unramifiedCocycleSubmod P I).comap (cocycleSubmod P).subtype).map (cohomologyClassLM P)
/-- `[z] ∈ urLocalH1f P I` characterization and coboundary inclusion when `I` acts trivially. -/
theorem mem_urLocalH1f_iff {G R : Type*} [Monoid G] [CommRing R] (P : PolarizedRepPair G R)
    (I : Set G) (z : cocycleSubmod P) : (cohomologyClassLM P z ∈ urLocalH1f P I ↔
      z.1 ∈ unramifiedCocycleSubmod P I ⊔ coboundarySubmod P) ∧
    ((∀ g ∈ I, P.repTwo g = 1 ∧ P.charOne g = 1) →
      coboundarySubmod P ≤ unramifiedCocycleSubmod P I) := by
  refine ⟨?_, fun htriv _ ⟨x, hx⟩ ↦ hx ▸ ⟨(coboundaryToCocycleLM P x).2, fun g hg ↦ ?_⟩⟩
  · rw [urLocalH1f, Submodule.mem_map]
    refine ⟨fun ⟨w, hw, hclass⟩ ↦ ?_, fun hsup ↦ ?_⟩
    · have hdiff := ((cohomologyClassLM_eq_zero_iff P (z - w) 0).2.2.2).mp
        (by rw [map_sub, hclass, sub_self])
      exact (funext fun _ ↦ funext fun _ ↦ (add_sub_cancel _ _).symm : z.1 = w.1 + (z - w).1) ▸
        Submodule.add_mem_sup hw hdiff
    · rcases Submodule.mem_sup.mp hsup with ⟨u₁, hu₁, u₂, hu₂, hsum⟩
      have hdiff : (z - ⟨u₁, hu₁.1⟩).1 = u₂ := funext fun g ↦ funext fun i ↦
        (congrArg (· - u₁ g i) (congrFun (congrFun hsum g) i).symm).trans
          (add_sub_cancel_left (u₁ g i) (u₂ g i))
      have hzero := ((cohomologyClassLM_eq_zero_iff P (z - ⟨u₁, hu₁.1⟩) 0).2.2.2).mpr (hdiff ▸ hu₂)
      rw [map_sub, sub_eq_zero] at hzero
      exact ⟨⟨u₁, hu₁.1⟩, hu₁, hzero.symm⟩
  · change (P.repTwo g - P.charOne g • (1 : Matrix (Fin 2) (Fin 2) R)).mulVec x = 0
    rw [(htriv g hg).1, (htriv g hg).2, one_smul, sub_self, Matrix.zero_mulVec]
/-- `R`-submodule `Z¹_dual(G, P)` of lower-left `(1 × 2)` row cocycles. -/
def dualCocycleSubmod {G R : Type*} [Monoid G] [CommRing R] (P : PolarizedRepPair G R) :
    Submodule R (G → Fin 2 → R) where
  carrier := {w | ∀ g h : G, w (g * h) = P.charOne g • w h + Matrix.vecMul (w g) (P.repTwo h)}
  zero_mem' _ _ := by simp [Matrix.zero_vecMul]
  add_mem' {w₁ w₂} h₁ h₂ g h := by
    simp only [Pi.add_apply, h₁ g h, h₂ g h, smul_add, Matrix.add_vecMul]
    abel
  smul_mem' r w hw g h := by
    simp only [Pi.smul_apply, hw g h, smul_add, Matrix.smul_vecMul, smul_comm r (P.charOne g)]
/-- Polarized conjugate-dual transformation sending `(2 ⊕ 1)` cochains to `(1 ⊕ 2)` cochains. -/
def polarizedDualMap {G R : Type*} [Monoid G] [CommRing R] (P : PolarizedRepPair G R)
    (u : G → Fin 2 → R) (g : G) : Fin 2 → R :=
  -P.charOne g •
    Matrix.vecMul (Matrix.vecMul (fun i ↦ P.ringInv (u (P.groupInv g) i)) P.hermMat) (P.repTwo g)
/-- Bellaïche–Chenevier polarized adjoint duality on cocycles and coboundaries. -/
theorem polarizedDualMap_cocycle_and_coboundary {G R : Type*} [Monoid G] [CommRing R]
    {P : PolarizedRepPair G R} (hP : IsPolarizedRepPair P) :
    (∀ u ∈ cocycleSubmod P, polarizedDualMap P u ∈ dualCocycleSubmod P) ∧
    (∀ (x : Fin 2 → R) (g : G), polarizedDualMap P (coboundaryVec P x) g =
      Matrix.vecMul (Matrix.vecMul (fun i ↦ P.ringInv (x i)) P.hermMat) (P.repTwo g) -
        P.charOne g • Matrix.vecMul (fun i ↦ P.ringInv (x i)) P.hermMat) := by
  have hlin (A : Matrix (Fin 2) (Fin 2) R) (a b : Fin 2 → R) (c : R) :
      Matrix.vecMul (fun i ↦ P.ringInv ((A.mulVec a + c • b) i)) P.hermMat =
      Matrix.vecMul (fun i ↦ P.ringInv (a i)) (conjTransTwo P.ringInv A * P.hermMat) +
        P.ringInv c • Matrix.vecMul (fun i ↦ P.ringInv (b i)) P.hermMat := funext fun _ ↦ by
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, conjTransTwo, Matrix.mul_apply,
      Fin.sum_univ_two, map_add, map_mul]
    ring
  refine ⟨fun u hu g h ↦ funext fun j ↦ ?_, fun x g ↦ funext fun j ↦ ?_⟩
  · have hrow := hlin (P.repTwo (P.groupInv g)) (u (P.groupInv h)) (u (P.groupInv g))
      (P.charOne (P.groupInv h))
    rw [← hu (P.groupInv g) (P.groupInv h)] at hrow
    simp only [polarizedDualMap, map_mul, hrow, Matrix.add_vecMul, Matrix.smul_vecMul,
      Matrix.vecMul_vecMul, ← Matrix.mul_assoc _ (P.repTwo g) (P.repTwo h), (hP.2.2.2 g).1]
    simp only [← Matrix.vecMul_vecMul, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linear_combination -(P.charOne g *
      (Matrix.vecMul (Matrix.vecMul (Matrix.vecMul (fun i ↦ P.ringInv (u (P.groupInv g) i))
        P.hermMat) (P.repTwo g)) (P.repTwo h) j)) * (hP.2.2.2 h).2
  · have hsub : coboundaryVec P x (P.groupInv g) =
        (P.repTwo (P.groupInv g)).mulVec x + (-P.charOne (P.groupInv g)) • x :=
      funext fun _ ↦ by
        simp only [coboundaryVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    have hrow := hlin (P.repTwo (P.groupInv g)) x x (-P.charOne (P.groupInv g))
    rw [← hsub, map_neg] at hrow
    simp only [polarizedDualMap, hrow, Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.vecMul_vecMul]
    rw [(hP.2.2.2 g).1]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, neg_mul]
    linear_combination
      (Matrix.vecMul (fun i ↦ P.ringInv (x i)) (P.hermMat * P.repTwo g) j) * (hP.2.2.2 g).2
/-- Ribet `3 × 3` lattice reduction upper-left `2 × 2` representation modulo `ker π`. -/
def ribetReducedRepTwo {G O R : Type*} [Monoid G] [CommRing O] [CommRing R] (π : O →+* R)
    (ρ₃ : G →* Matrix (Fin 3) (Fin 3) O) (hlow : ∀ (g : G) (j : Fin 2), π (ρ₃ g 2 j.castSucc) = 0) :
    G →* Matrix (Fin 2) (Fin 2) R where
  toFun g := Matrix.of fun i j ↦ π (ρ₃ g i.castSucc j.castSucc)
  map_one' := Matrix.ext fun
    | ⟨0, _⟩, ⟨0, _⟩ => by simp [map_one] | ⟨0, _⟩, ⟨1, _⟩ => by simp [map_zero]
    | ⟨1, _⟩, ⟨0, _⟩ => by simp [map_zero] | ⟨1, _⟩, ⟨1, _⟩ => by simp [map_one]
  map_mul' g h := Matrix.ext fun i j ↦ by
    have hj : π (ρ₃ h 2 j.castSucc) = 0 := hlow h j
    simp [map_mul, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, hj]
/-- Ribet `3 × 3` lattice reduction `(2, 2)` character modulo `ker π`. -/
def ribetReducedCharOne {G O R : Type*} [Monoid G] [CommRing O] [CommRing R] (π : O →+* R)
    (ρ₃ : G →* Matrix (Fin 3) (Fin 3) O) (hlow : ∀ (g : G) (j : Fin 2), π (ρ₃ g 2 j.castSucc) = 0) :
    G →* R where
  toFun g := π (ρ₃ g 2 2)
  map_one' := by simp [map_one]
  map_mul' g h := by
    have h0 : π (ρ₃ g 2 0) = 0 := hlow g 0
    have h1 : π (ρ₃ g 2 1) = 0 := hlow g 1
    simp [map_mul, Matrix.mul_apply, Fin.sum_univ_three, h0, h1]
/-- Ribet upper-right `(2 × 1)` extension cochain extracted from `ρ₃` via `π : O →+* R`. -/
def ribetReducedCocycle {G O R : Type*} [Monoid G] [CommRing O] [CommRing R] (π : O →+* R)
    (ρ₃ : G →* Matrix (Fin 3) (Fin 3) O) (g : G) (i : Fin 2) : R := π (ρ₃ g i.castSucc 2)
/-- Entrywise evaluation formulas for `ribetReducedRepTwo`, `ribetReducedCharOne`, and cochain. -/
theorem ribetReduced_eval {G O R : Type*} [Monoid G] [CommRing O] [CommRing R] (π : O →+* R)
    (ρ₃ : G →* Matrix (Fin 3) (Fin 3) O)
    (hlow : ∀ (g : G) (j : Fin 2), π (ρ₃ g 2 j.castSucc) = 0) (g : G) (i j : Fin 2) :
    ribetReducedRepTwo π ρ₃ hlow g i j = π (ρ₃ g i.castSucc j.castSucc) ∧
    ribetReducedCharOne π ρ₃ hlow g = π (ρ₃ g 2 2) ∧
    ribetReducedCocycle π ρ₃ g i = π (ρ₃ g i.castSucc 2) := ⟨rfl, rfl, rfl⟩
/-- `ρ₃` with `π`-vanishing lower-left block reduces to `upperExtMat` and `cocycleSubmod P`. -/
theorem ribetReducedCocycle_mem_cocycleSubmod {G O R : Type*} [Monoid G] [CommRing O] [CommRing R]
    (π : O →+* R) (ρ₃ : G →* Matrix (Fin 3) (Fin 3) O)
    (hlow : ∀ (g : G) (j : Fin 2), π (ρ₃ g 2 j.castSucc) = 0) (P : PolarizedRepPair G R)
    (hrep : P.repTwo = ribetReducedRepTwo π ρ₃ hlow)
    (hchar : P.charOne = ribetReducedCharOne π ρ₃ hlow) :
    ribetReducedCocycle π ρ₃ ∈ cocycleSubmod P ∧
    ∀ g : G, (ρ₃ g).map π = upperExtMat (ribetReducedRepTwo π ρ₃ hlow g)
      (ribetReducedCocycle π ρ₃ g) (ribetReducedCharOne π ρ₃ hlow g) := by
  refine ⟨fun g h ↦ funext fun i ↦ ?_,
    fun g ↦ ext_matThree rfl rfl rfl rfl rfl rfl (hlow g 0) (hlow g 1) rfl⟩
  rw [hrep, hchar]
  simp [ribetReducedCocycle, ribetReducedRepTwo, ribetReducedCharOne, map_mul, Matrix.mul_apply,
    Fin.sum_univ_three, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  ring
end IntertwiningCocycles
/-! ### 2. Fontaine–Laffaille and Crystalline `(2 + 1)` Extensions at `v ∣ p` -/
section FontaineLaffailleCrystalline
/-- Filtered `φ`-module `(2 + 1)`-extension tuple over `R` at residue prime `primeP`. -/
structure FilteredPhiExt (R : Type*) [CommRing R] where
  /-- Residue characteristic `p` at `v ∣ p`. -/
  primeP : ℕ
  /-- `2 × 2` Frobenius operator `Φ₂` on `D₂`. -/
  phiTwo : Matrix (Fin 2) (Fin 2) R
  /-- Scalar Frobenius operator `φ₁` on `D₁`. -/
  phiOne : R
  /-- Off-diagonal crystalline Frobenius extension vector `v_cris : Fin 2 → R`. -/
  extVec : Fin 2 → R
  /-- Hodge–Tate filtration jump weights `(w₀, w₁)` of `D₂`. -/
  weightsTwo : Fin 2 → ℤ
  /-- Hodge–Tate filtration jump weight `w₃` of `D₁`. -/
  weightOne : ℤ
  /-- Newton slope endpoint `t_N(D₂)` of `D₂`. -/
  slopeTwo : ℤ
  /-- Newton slope endpoint `t_N(D₁)` of `D₁`. -/
  slopeOne : ℤ
/-- Extensionality theorem for `FilteredPhiExt`. -/
theorem filteredPhiExt_ext {R : Type*} [CommRing R] {M₁ M₂ : FilteredPhiExt R}
    (hp : M₁.primeP = M₂.primeP) (hp2 : M₁.phiTwo = M₂.phiTwo) (hp1 : M₁.phiOne = M₂.phiOne)
    (hext : M₁.extVec = M₂.extVec) (hw2 : M₁.weightsTwo = M₂.weightsTwo)
    (hw1 : M₁.weightOne = M₂.weightOne) (hs2 : M₁.slopeTwo = M₂.slopeTwo)
    (hs1 : M₁.slopeOne = M₂.slopeOne) : M₁ = M₂ := (FilteredPhiExt.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _
  _ _ _ _).mpr ⟨hp, hp2, hp1, hext, hw2, hw1, hs2, hs1⟩
/-- Fontaine–Laffaille window predicate `2 ≤ p ∧ max(w₀, w₁, w₃) - min(w₀, w₁, w₃) ≤ p - 2`. -/
def inFontaineLaffailleWindow (p : ℕ) (w : Fin 2 → ℤ) (w₃ : ℤ) : Prop :=
  2 ≤ p ∧ max (max (w 0) (w 1)) w₃ - min (min (w 0) (w 1)) w₃ ≤ (p : ℤ) - 2
/-- Decreasing `R`-submodule Hodge filtration `Filⁿ D₂ = {x | ∀ i, w i < n → x i = 0}`. -/
def filSubmodTwo (R : Type*) [CommRing R] (w : Fin 2 → ℤ) (n : ℤ) : Submodule R (Fin 2 → R) where
  carrier := {x | ∀ i : Fin 2, w i < n → x i = 0}
  zero_mem' _ _ := rfl
  add_mem' h₁ h₂ i hi := by simp [h₁ i hi, h₂ i hi]
  smul_mem' _ _ hx i hi := by simp [hx i hi]
/-- Decreasing `R`-submodule Hodge filtration `Filⁿ E = Filⁿ D₂ ⊕ Filⁿ D₁` on `Fin 3 → R`. -/
def filSubmodThree {R : Type*} [CommRing R] (M : FilteredPhiExt R) (n : ℤ) :
    Submodule R (Fin 3 → R) where
  carrier := {z | (∀ i : Fin 2, M.weightsTwo i < n → z i.castSucc = 0) ∧
    (M.weightOne < n → z 2 = 0)}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  add_mem' h₁ h₂ := ⟨fun i hi ↦ by simp [h₁.1 i hi, h₂.1 i hi], fun h3 ↦ by simp [h₁.2 h3, h₂.2 h3]⟩
  smul_mem' _ _ hz := ⟨fun i hi ↦ by simp [hz.1 i hi], fun h3 ↦ by simp [hz.2 h3]⟩
/-- `filSubmodThree M` is antitone, exhaustive for `n ≤ min`, and separated for `max < n`. -/
theorem filSubmodThree_exhaustive_separated {R : Type*} [CommRing R] (M : FilteredPhiExt R) :
    Antitone (filSubmodThree M) ∧
    (∀ n : ℤ, n ≤ min (min (M.weightsTwo 0) (M.weightsTwo 1)) M.weightOne →
      filSubmodThree M n = ⊤) ∧
    (∀ n : ℤ, max (max (M.weightsTwo 0) (M.weightsTwo 1)) M.weightOne < n →
      filSubmodThree M n = ⊥) := by
  refine ⟨fun _ _ hmn _ hz ↦ ⟨fun i hi ↦ hz.1 i (lt_of_lt_of_le hi hmn),
      fun h3 ↦ hz.2 (lt_of_lt_of_le h3 hmn)⟩, fun n hn ↦ eq_top_iff.mpr fun _ _ ↦ ?_,
      fun n hn ↦ eq_bot_iff.mpr fun z hz ↦ funext fun
        | ⟨0, _⟩ => hz.1 0 (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hn)
        | ⟨1, _⟩ => hz.1 1 (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hn)
        | ⟨2, _⟩ => hz.2 (lt_of_le_of_lt (le_max_right _ _) hn)⟩
  refine ⟨fun | ⟨0, _⟩, hi => absurd hi (not_lt.mpr (hn.trans ((min_le_left _ _).trans
      (min_le_left _ _)))) | ⟨1, _⟩, hi => absurd hi (not_lt.mpr (hn.trans ((min_le_left _ _).trans
      (min_le_right _ _)))), fun h3 ↦ absurd h3 (not_lt.mpr (hn.trans (min_le_right _ _)))⟩
/-- Weak admissibility endpoint balance on the `(2 + 1)` graded pieces of `M`. -/
def IsSlopeBalancedExt {R : Type*} [CommRing R] (M : FilteredPhiExt R) : Prop :=
  M.slopeTwo = M.weightsTwo 0 + M.weightsTwo 1 ∧ M.slopeOne = M.weightOne
/-- Functorial ring-homomorphism reduction `FilteredPhiExt R → FilteredPhiExt S`. -/
def mapFilteredPhiExt {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (M : FilteredPhiExt R) :
    FilteredPhiExt S :=
  { M with phiTwo := M.phiTwo.map f, phiOne := f M.phiOne, extVec := fun i ↦ f (M.extVec i) }
/-- `unipotentThree x` preserves `filSubmodThree M` iff `x` lies in `filSubmodTwo`. -/
theorem unipotentThree_preserves_filSubmodThree_iff {R : Type*} [CommRing R]
    (M : FilteredPhiExt R) (x : Fin 2 → R) : (∀ (n : ℤ) (z : Fin 3 → R), z ∈ filSubmodThree M n →
      (unipotentThree x).mulVec z ∈ filSubmodThree M n) ↔
      x ∈ filSubmodTwo R M.weightsTwo M.weightOne := by
  have hmul (z : Fin 3 → R) (i : Fin 2) :
      (unipotentThree x).mulVec z i.castSucc = z i.castSucc + x i * z 2 := match i with
    | ⟨0, _⟩ => by simp [unipotentThree, upperExtMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    | ⟨1, _⟩ => by simp [unipotentThree, upperExtMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨fun hpres i hi ↦ ?_, fun hx n z hz ↦ ⟨fun i hi ↦ ?_, fun h3 ↦ ?_⟩⟩
  · have himg := (hpres M.weightOne ![0, 0, 1]
      ⟨fun | ⟨0, _⟩, _ => rfl | ⟨1, _⟩, _ => rfl, fun hlt ↦ absurd hlt (lt_irrefl _)⟩).1 i hi
    rw [hmul] at himg
    exact match i with | ⟨0, _⟩ => by simpa using himg | ⟨1, _⟩ => by simpa using himg
  · rw [hmul, hz.1 i hi, zero_add]
    exact if hn : M.weightOne < n then by simp [hz.2 hn]
      else by simp [hx i (lt_of_lt_of_le hi (not_lt.mp hn))]
  · simpa [unipotentThree, upperExtMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hz.2 h3
/-- Filtered Frobenius coboundary `R`-linear map `Fil^{w₃} D₂ →ₗ[R] (Fin 2 → R)`. -/
def crisCoboundaryLM {R : Type*} [CommRing R] (Phi2 : Matrix (Fin 2) (Fin 2) R) (phi1 : R)
    (w : Fin 2 → ℤ) (w₃ : ℤ) : filSubmodTwo R w w₃ →ₗ[R] (Fin 2 → R) where
  toFun x := (Phi2 - phi1 • 1).mulVec x.1
  map_add' x y := Matrix.mulVec_add _ x.1 y.1
  map_smul' r x := Matrix.mulVec_smul _ r x.1
/-- Filtered Frobenius coboundary submodule `range (crisCoboundaryLM Phi2 phi1 w w₃)`. -/
def crisCoboundarySubmod {R : Type*} [CommRing R] (Phi2 : Matrix (Fin 2) (Fin 2) R) (phi1 : R)
    (w : Fin 2 → ℤ) (w₃ : ℤ) : Submodule R (Fin 2 → R) :=
  LinearMap.range (crisCoboundaryLM Phi2 phi1 w w₃)
/-- Window invariance, slope balance, and crystalline filtered coboundary reduction. -/
theorem filteredPhiExt_balance_and_reduction {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (M : FilteredPhiExt R) : (inFontaineLaffailleWindow (mapFilteredPhiExt f M).primeP
      (mapFilteredPhiExt f M).weightsTwo (mapFilteredPhiExt f M).weightOne ↔
        inFontaineLaffailleWindow M.primeP M.weightsTwo M.weightOne) ∧
    (IsSlopeBalancedExt M →
      M.slopeTwo + M.slopeOne = M.weightsTwo 0 + M.weightsTwo 1 + M.weightOne) ∧
    (IsSlopeBalancedExt M ↔ IsSlopeBalancedExt (mapFilteredPhiExt f M)) ∧
    (M.extVec ∈ crisCoboundarySubmod M.phiTwo M.phiOne M.weightsTwo M.weightOne →
      (mapFilteredPhiExt f M).extVec ∈ crisCoboundarySubmod (mapFilteredPhiExt f M).phiTwo
        (mapFilteredPhiExt f M).phiOne (mapFilteredPhiExt f M).weightsTwo
        (mapFilteredPhiExt f M).weightOne) := by
  refine ⟨Iff.rfl, fun ⟨hb1, hb2⟩ ↦ by omega, Iff.rfl, fun ⟨⟨x, hx⟩, hvec⟩ ↦
    ⟨⟨fun i ↦ f (x i), fun i hi ↦ by simp [hx i hi]⟩, ?_⟩⟩
  have hvec' : (M.phiTwo - M.phiOne • 1).mulVec x = M.extVec := hvec
  change ((mapFilteredPhiExt f M).phiTwo - (mapFilteredPhiExt f M).phiOne • 1).mulVec
      (fun i ↦ f (x i)) = fun i ↦ f (M.extVec i)
  rw [← hvec']
  exact ext_vecTwo
    (by simp [mapFilteredPhiExt, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_sub,
      map_mul])
    (by simp [mapFilteredPhiExt, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_sub,
      map_mul])
/-- Count `# {i : Fin 2 | w i < w₃}` of positive Hodge–Tate filtration jumps on `Hom(D₁, D₂)`. -/
def posHodgeJumpCount (w : Fin 2 → ℤ) (w₃ : ℤ) : ℕ := (Finset.univ.filter (w · < w₃)).card
/-- Crystalline filtered extension `finrank` formula (Bellaïche–Chenevier §5.2). -/
theorem finrank_crystallineExt_eq_jumps {K : Type*} [Field K]
    {Phi2 : Matrix (Fin 2) (Fin 2) K} {phi1 : K} (w : Fin 2 → ℤ) (w₃ : ℤ)
    (hunit : IsUnit (Phi2 - phi1 • (1 : Matrix (Fin 2) (Fin 2) K)).det) :
    posHodgeJumpCount w w₃ = (if w 0 < w₃ then 1 else 0) + (if w 1 < w₃ then 1 else 0) ∧
    LinearMap.ker (crisCoboundaryLM Phi2 phi1 w w₃) = ⊥ ∧
    FiniteDimensional K ((Fin 2 → K) ⧸ crisCoboundarySubmod Phi2 phi1 w w₃) ∧
    Module.finrank K ((Fin 2 → K) ⧸ crisCoboundarySubmod Phi2 phi1 w w₃) =
      posHodgeJumpCount w w₃ := by
  have hj : posHodgeJumpCount w w₃ = (if w 0 < w₃ then 1 else 0) + (if w 1 < w₃ then 1 else 0) := by
    rw [posHodgeJumpCount, Finset.card_filter, Fin.sum_univ_two]
  have hker : LinearMap.ker (crisCoboundaryLM Phi2 phi1 w w₃) = ⊥ :=
    eq_bot_iff.mpr fun x hx ↦ Subtype.ext (mulVec_eq_zero_of_isUnit_det hunit hx)
  refine ⟨hj, hker, inferInstance, ?_⟩
  have hsingle (j k : Fin 2) (hne : k ≠ j) (hk : w k < w₃) (hj0 : ¬ w j < w₃)
      (hcov : ∀ i : Fin 2, i = j ∨ i = k) : Module.finrank K (filSubmodTwo K w w₃) = 1 := by
    let e : K ≃ₗ[K] filSubmodTwo K w w₃ :=
      { toFun := fun c ↦ ⟨fun i ↦ if i = j then c else 0,
          fun i hi ↦ if h : i = j then absurd (h ▸ hi) hj0 else by simp [h]⟩
        map_add' := fun a b ↦ Subtype.ext (funext fun i ↦
          if h : i = j then by simp [h] else by simp [h])
        map_smul' := fun r a ↦ Subtype.ext (funext fun i ↦
          if h : i = j then by simp [h] else by simp [h])
        invFun := fun x ↦ x.1 j
        left_inv := fun c ↦ by simp
        right_inv := fun x ↦ Subtype.ext (funext fun i ↦ (hcov i).elim
          (fun h ↦ by simp [h]) (fun h ↦ by simp [h, hne, x.2 k hk])) }
    exact e.finrank_eq.symm.trans (Module.finrank_self K)
  have hfil : Module.finrank K (filSubmodTwo K w w₃) + posHodgeJumpCount w w₃ = 2 := by
    rw [hj]
    by_cases h0 : w 0 < w₃
    · by_cases h1 : w 1 < w₃
      · have hbot : filSubmodTwo K w w₃ = ⊥ :=
          eq_bot_iff.mpr fun x hx ↦ ext_vecTwo (hx 0 h0) (hx 1 h1)
        simp [hbot, h0, h1]
      · rw [hsingle 1 0 (by decide) h0 h1 fun | ⟨0, _⟩ => Or.inr rfl | ⟨1, _⟩ => Or.inl rfl]
        simp [h0, h1]
    · by_cases h1 : w 1 < w₃
      · rw [hsingle 0 1 (by decide) h1 h0 fun | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl]
        simp [h0, h1]
      · have htop : filSubmodTwo K w w₃ = ⊤ := eq_top_iff.mpr fun _ _ ↦
          fun | ⟨0, _⟩, hi => absurd hi h0 | ⟨1, _⟩, hi => absurd hi h1
        rw [htop, finrank_top, Module.finrank_fin_fun]
        simp [h0, h1]
  have hrange : Module.finrank K (crisCoboundarySubmod Phi2 phi1 w w₃) =
      Module.finrank K (filSubmodTwo K w w₃) :=
    (LinearEquiv.ofInjective _ (LinearMap.ker_eq_bot.mp hker)).symm.finrank_eq
  have hquot := Submodule.finrank_quotient_add_finrank (crisCoboundarySubmod Phi2 phi1 w w₃)
  rw [Module.finrank_fin_fun, hrange] at hquot
  omega
end FontaineLaffailleCrystalline
/-! ### 3. Steinberg `(Φ, N)`-Modules and Purity Splitting at Bad Split Places -/
section SteinbergPurity
/-- `(2 + 1)` `(Φ, N)`-module extension tuple over `R` at a finite place `v ∤ p` of norm `normQ`. -/
structure SteinbergPhiNExt (R : Type*) [CommRing R] where
  /-- Residue field cardinality `q_v` at `v ∤ p`. -/
  normQ : ℕ
  /-- `2 × 2` Frobenius operator `Φ₂`. -/
  frobTwo : Matrix (Fin 2) (Fin 2) R
  /-- Scalar Frobenius eigenvalue `φ₁`. -/
  frobOne : R
  /-- Off-diagonal Frobenius column vector `v_Φ : Fin 2 → R`. -/
  frobOff : Fin 2 → R
  /-- `2 × 2` monodromy operator `N₂`. -/
  monoTwo : Matrix (Fin 2) (Fin 2) R
  /-- Off-diagonal monodromy column vector `u_N : Fin 2 → R`. -/
  monoOff : Fin 2 → R
/-- Extensionality theorem for `SteinbergPhiNExt`. -/
theorem steinbergPhiNExt_ext {R : Type*} [CommRing R] {E₁ E₂ : SteinbergPhiNExt R}
    (hq : E₁.normQ = E₂.normQ) (hf2 : E₁.frobTwo = E₂.frobTwo) (hf1 : E₁.frobOne = E₂.frobOne)
    (hfo : E₁.frobOff = E₂.frobOff) (hm2 : E₁.monoTwo = E₂.monoTwo)
    (hmo : E₁.monoOff = E₂.monoOff) : E₁ = E₂ :=
  (SteinbergPhiNExt.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hq, hf2, hf1, hfo, hm2, hmo⟩
/-- Full `3 × 3` Frobenius matrix `upperExtMat E.frobTwo E.frobOff E.frobOne`. -/
def phiNFullFrob {R : Type*} [CommRing R] (E : SteinbergPhiNExt R) : Matrix (Fin 3) (Fin 3) R :=
  upperExtMat E.frobTwo E.frobOff E.frobOne
/-- Full `3 × 3` monodromy matrix `upperExtMat E.monoTwo E.monoOff 0`. -/
def phiNFullMono {R : Type*} [CommRing R] (E : SteinbergPhiNExt R) : Matrix (Fin 3) (Fin 3) R :=
  upperExtMat E.monoTwo E.monoOff 0
/-- Arithmetic `(Φ, N)` intertwining relation `Φ * N = q_v • (N * Φ)`. -/
def IsPhiNIntertwined {R : Type*} [CommRing R] (E : SteinbergPhiNExt R) : Prop :=
  phiNFullFrob E * phiNFullMono E = (E.normQ : R) • (phiNFullMono E * phiNFullFrob E)
/-- Exact block decomposition of `IsPhiNIntertwined E`. -/
theorem isPhiNIntertwined_iff {R : Type*} [CommRing R] (E : SteinbergPhiNExt R) :
    IsPhiNIntertwined E ↔ E.frobTwo * E.monoTwo = (E.normQ : R) • (E.monoTwo * E.frobTwo) ∧
      (E.frobTwo - ((E.normQ : R) * E.frobOne) • (1 : Matrix (Fin 2) (Fin 2) R)).mulVec
        E.monoOff = (E.normQ : R) • E.monoTwo.mulVec E.frobOff := by
  refine ⟨fun hInt ↦ ?_, fun ⟨h22, hoff⟩ ↦ ?_⟩
  · rw [IsPhiNIntertwined, phiNFullFrob, phiNFullMono, upperExtMat_mul, upperExtMat_mul] at hInt
    refine ⟨ext_matTwo (by simpa [upperExtMat] using congrFun (congrFun hInt 0) 0)
      (by simpa [upperExtMat] using congrFun (congrFun hInt 0) 1)
      (by simpa [upperExtMat] using congrFun (congrFun hInt 1) 0)
      (by simpa [upperExtMat] using congrFun (congrFun hInt 1) 1), funext fun i ↦ ?_⟩
    have hi : (E.frobTwo.mulVec E.monoOff) i =
        (E.normQ : R) * ((E.monoTwo.mulVec E.frobOff) i + E.frobOne * E.monoOff i) := match i with
      | ⟨0, _⟩ => by simpa [upperExtMat] using congrFun (congrFun hInt 0) 2
      | ⟨1, _⟩ => by simpa [upperExtMat] using congrFun (congrFun hInt 1) 2
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination hi
  · rw [IsPhiNIntertwined, phiNFullFrob, phiNFullMono, upperExtMat_mul, upperExtMat_mul]
    have hcol (k : Fin 2) : (E.frobTwo.mulVec E.monoOff) k =
        (E.normQ : R) * ((E.monoTwo.mulVec E.frobOff) k + E.frobOne * E.monoOff k) := by
      have hk := congrFun hoff k
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] at hk
      linear_combination hk
    let h22' i j := congrFun (congrFun h22 i) j
    exact ext_matThree (by simpa [upperExtMat] using h22' 0 0)
      (by simpa [upperExtMat] using h22' 0 1) (by simpa [upperExtMat] using hcol 0)
      (by simpa [upperExtMat] using h22' 1 0) (by simpa [upperExtMat] using h22' 1 1)
      (by simpa [upperExtMat] using hcol 1) (by simp [upperExtMat]) (by simp [upperExtMat])
      (by simp [upperExtMat])
/-- Non-resonant Steinberg purity condition `IsUnit (Φ₂ - (q_v * φ₁) • I₂).det`. -/
def IsSteinbergPure {R : Type*} [CommRing R] (E : SteinbergPhiNExt R) : Prop :=
  IsUnit (E.frobTwo - ((E.normQ : R) * E.frobOne) • (1 : Matrix (Fin 2) (Fin 2) R)).det
/-- Unipotent gauge shift of `E : SteinbergPhiNExt R` by `x : Fin 2 → R`. -/
def gaugeShiftPhiN {R : Type*} [CommRing R] (E : SteinbergPhiNExt R)
    (x : Fin 2 → R) : SteinbergPhiNExt R :=
  { E with frobOff := E.frobOff + (E.frobTwo - E.frobOne • 1).mulVec x,
           monoOff := E.monoOff + E.monoTwo.mulVec x }
private theorem unip_conj_mul {R : Type*} [CommRing R] (X Y : Matrix (Fin 3) (Fin 3) R)
    (x : Fin 2 → R) : (unipotentThree (-x) * X * unipotentThree x) *
      (unipotentThree (-x) * Y * unipotentThree x) =
      unipotentThree (-x) * (X * Y) * unipotentThree x := by
  have hpos : unipotentThree x * unipotentThree (-x) = 1 := by
    simpa using (conj_unipotentThree_upperExtMat (1 : Matrix (Fin 2) (Fin 2) R) 0 (-x) 1).1
  calc (unipotentThree (-x) * X * unipotentThree x) * (unipotentThree (-x) * Y * unipotentThree x)
      = unipotentThree (-x) * X * (unipotentThree x * unipotentThree (-x)) * Y *
          unipotentThree x := by simp [Matrix.mul_assoc]
    _ = unipotentThree (-x) * (X * Y) * unipotentThree x := by simp [hpos, Matrix.mul_assoc]
/-- Unipotent conjugation formulas and invariance for `gaugeShiftPhiN`. -/
theorem gaugeShiftPhiN_conj_and_invariance {R : Type*} [CommRing R] (E : SteinbergPhiNExt R)
    (x : Fin 2 → R) :
    phiNFullFrob (gaugeShiftPhiN E x) = unipotentThree (-x) * phiNFullFrob E * unipotentThree x ∧
    phiNFullMono (gaugeShiftPhiN E x) = unipotentThree (-x) * phiNFullMono E * unipotentThree x ∧
    (IsPhiNIntertwined E → IsPhiNIntertwined (gaugeShiftPhiN E x)) ∧
    (IsSteinbergPure E ↔ IsSteinbergPure (gaugeShiftPhiN E x)) := by
  have hf : phiNFullFrob (gaugeShiftPhiN E x) =
      unipotentThree (-x) * phiNFullFrob E * unipotentThree x := by
    simp only [phiNFullFrob, gaugeShiftPhiN, (conj_unipotentThree_upperExtMat _ _ _ _).2]
  have hm : phiNFullMono (gaugeShiftPhiN E x) =
      unipotentThree (-x) * phiNFullMono E * unipotentThree x := by
    simp [phiNFullMono, gaugeShiftPhiN, (conj_unipotentThree_upperExtMat _ _ _ _).2]
  refine ⟨hf, hm, fun hInt ↦ ?_, Iff.rfl⟩
  change phiNFullFrob (gaugeShiftPhiN E x) * phiNFullMono (gaugeShiftPhiN E x) =
    (E.normQ : R) • (phiNFullMono (gaugeShiftPhiN E x) * phiNFullFrob (gaugeShiftPhiN E x))
  rw [hf, hm, unip_conj_mul, unip_conj_mul, hInt, Matrix.mul_smul, Matrix.smul_mul]
/-- Explicit Cayley–Hamilton unipotent coboundary shift vector trivializing `E.monoOff`. -/
def steinbergPurityShift {R : Type*} [CommRing R] (E : SteinbergPhiNExt R) (invDet : R) :
    Fin 2 → R := -invDet • (((E.normQ : R) *
      (E.frobTwo - ((E.normQ : R) * E.frobOne) • 1).trace) • E.frobOff -
    ((E.normQ : R) ^ 2) • (E.frobTwo - E.frobOne • 1).mulVec E.frobOff)
/-- Bellaïche–Chenevier Steinberg Purity (Prop. 5.3): `steinbergPurityShift` kills `monoOff`. -/
theorem steinbergPurity_monoOff_eq_zero {R : Type*} [CommRing R] {E : SteinbergPhiNExt R}
    (hInt : IsPhiNIntertwined E) : (∀ invDet : R,
      invDet * (E.frobTwo - ((E.normQ : R) * E.frobOne) • (1 : Matrix (Fin 2) (Fin 2) R)).det = 1 →
      (gaugeShiftPhiN E (steinbergPurityShift E invDet)).monoOff = 0) ∧
    (IsSteinbergPure E → ∃ x : Fin 2 → R,
      (gaugeShiftPhiN E x).monoOff = 0 ∧ IsPhiNIntertwined (gaugeShiftPhiN E x)) ∧
    (IsSteinbergPure E → E.monoTwo = 0 → E.monoOff = 0) := by
  have hshift (invDet : R) (hinv : invDet *
      (E.frobTwo - ((E.normQ : R) * E.frobOne) • (1 : Matrix (Fin 2) (Fin 2) R)).det = 1) :
      (gaugeShiftPhiN E (steinbergPurityShift E invDet)).monoOff = 0 := by
    rcases (isPhiNIntertwined_iff E).mp hInt with ⟨h22, hoff⟩
    let A := E.frobTwo - ((E.normQ : R) * E.frobOne) • (1 : Matrix (Fin 2) (Fin 2) R)
    have hAN : A * E.monoTwo = (E.normQ : R) • (E.monoTwo * (E.frobTwo - E.frobOne • 1)) := by
      rw [show A = E.frobTwo - ((E.normQ : R) * E.frobOne) • 1 from rfl, sub_mul, h22, mul_sub]
      exact Matrix.ext fun _ _ ↦ by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring
    have hterm2 : ((E.normQ : R) ^ 2) •
        E.monoTwo.mulVec ((E.frobTwo - E.frobOne • 1).mulVec E.frobOff) =
        A.mulVec (A.mulVec E.monoOff) := by
      symm
      rw [hoff, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAN, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec, smul_smul, ← sq]
    have hterm1 : ((E.normQ : R) * A.trace) • E.monoTwo.mulVec E.frobOff =
        A.trace • (A.mulVec E.monoOff) := by rw [mul_comm, mul_smul, ← hoff]
    have hNx : E.monoTwo.mulVec (steinbergPurityShift E invDet) = -E.monoOff := by
      rw [steinbergPurityShift, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
        Matrix.mulVec_smul]
      change -invDet • (((E.normQ : R) * A.trace) • E.monoTwo.mulVec E.frobOff -
        ((E.normQ : R) ^ 2) • E.monoTwo.mulVec ((E.frobTwo - E.frobOne • 1).mulVec E.frobOff)) =
          -E.monoOff
      have hadj : ((A.trace • (1 : Matrix (Fin 2) (Fin 2) R) - A) * A).mulVec E.monoOff =
          A.trace • (A.mulVec E.monoOff) - A.mulVec (A.mulVec E.monoOff) := by
        rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hterm1, hterm2, ← hadj, trace_sub_mul_self]
      exact funext fun i ↦ by
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        linear_combination -(E.monoOff i) * hinv
    change E.monoOff + E.monoTwo.mulVec (steinbergPurityShift E invDet) = 0
    rw [hNx, add_neg_cancel]
  refine ⟨hshift, fun ⟨u, hu⟩ ↦ ⟨steinbergPurityShift E (↑u⁻¹ : R),
      hshift _ (by rw [← hu, Units.inv_mul]), (gaugeShiftPhiN_conj_and_invariance E _).2.2.1 hInt⟩,
    fun ⟨u, hu⟩ hN2 ↦ ?_⟩
  simpa [gaugeShiftPhiN, hN2] using hshift (↑u⁻¹ : R) (by rw [← hu, Units.inv_mul])
/-- Tame local Weil monoid `ℤ ⋊_{q_v} ℕ` with relation `Frob * τ = τ^{q_v} * Frob`. -/
structure WeilMonoid (q : ℕ) where
  /-- Tame inertia exponent `a ∈ ℤ` on `(I + a N)`. -/
  inertiaExp : ℤ
  /-- Arithmetic Frobenius exponent `n ∈ ℕ` on `Φⁿ`. -/
  frobExp : ℕ
/-- Extensionality theorem for `WeilMonoid q`. -/
theorem weilMonoid_ext {q : ℕ} {w₁ w₂ : WeilMonoid q}
    (hi : w₁.inertiaExp = w₂.inertiaExp) (hf : w₁.frobExp = w₂.frobExp) : w₁ = w₂ :=
  (WeilMonoid.mk.injEq _ _ _ _).mpr ⟨hi, hf⟩
/-- Semidirect `Monoid` structure on `WeilMonoid q`. -/
scoped instance instMonoidWeilMonoid (q : ℕ) : Monoid (WeilMonoid q) where
  mul w₁ w₂ := ⟨w₁.inertiaExp + (q : ℤ) ^ w₁.frobExp * w₂.inertiaExp, w₁.frobExp + w₂.frobExp⟩
  one := ⟨0, 0⟩
  one_mul w := weilMonoid_ext (by
    change 0 + (q : ℤ) ^ 0 * w.inertiaExp = w.inertiaExp
    simp) (Nat.zero_add w.frobExp)
  mul_one w := weilMonoid_ext (by
    change w.inertiaExp + (q : ℤ) ^ w.frobExp * 0 = w.inertiaExp
    simp) (Nat.add_zero w.frobExp)
  mul_assoc w₁ w₂ w₃ := weilMonoid_ext (by
    change (w₁.inertiaExp + (q : ℤ) ^ w₁.frobExp * w₂.inertiaExp) +
        (q : ℤ) ^ (w₁.frobExp + w₂.frobExp) * w₃.inertiaExp =
      w₁.inertiaExp + (q : ℤ) ^ w₁.frobExp * (w₂.inertiaExp + (q : ℤ) ^ w₂.frobExp * w₃.inertiaExp)
    rw [pow_add]
    ring) (Nat.add_assoc w₁.frobExp w₂.frobExp w₃.frobExp)
/-- Coordinate multiplication and identity rules on `WeilMonoid q`. -/
@[scoped simp] theorem weilMonoid_mul_and_one (q : ℕ) (w₁ w₂ : WeilMonoid q) :
    (w₁ * w₂).inertiaExp = w₁.inertiaExp + (q : ℤ) ^ w₁.frobExp * w₂.inertiaExp ∧
    (w₁ * w₂).frobExp = w₁.frobExp + w₂.frobExp ∧
    (1 : WeilMonoid q).inertiaExp = 0 ∧ (1 : WeilMonoid q).frobExp = 0 := ⟨rfl, rfl, rfl, rfl⟩
/-- Inertia subset `{w : WeilMonoid q | w.frobExp = 0}` inside `WeilMonoid q`. -/
def weilInertiaSet (q : ℕ) : Set (WeilMonoid q) := {w | w.frobExp = 0}
private theorem pow_frob_mul_mono {R : Type*} [CommRing R] {M F : Matrix (Fin 3) (Fin 3) R}
    {q : R} (hMF : F * M = q • (M * F)) (n : ℕ) : F ^ n * M = (q ^ n) • (M * F ^ n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_assoc, hMF, Matrix.mul_smul, ← Matrix.mul_assoc, ih, Matrix.smul_mul,
      smul_smul, mul_comm q (q ^ k), ← pow_succ q k, Matrix.mul_assoc, ← pow_succ F k]
/-- Full `3 × 3` tame Weil monoid homomorphism `(a, n) ↦ (I₃ + a • N) * Φⁿ`. -/
def phiNWeilFullHom {R : Type*} [CommRing R] (E : SteinbergPhiNExt R)
    (hInt : IsPhiNIntertwined E) (hNil : phiNFullMono E ^ 2 = 0) :
    WeilMonoid E.normQ →* Matrix (Fin 3) (Fin 3) R where
  toFun w := (1 + w.inertiaExp • phiNFullMono E) * phiNFullFrob E ^ w.frobExp
  map_one' := by simp [(weilMonoid_mul_and_one E.normQ 1 1).2.2]
  map_mul' w₁ w₂ := by
    rw [(weilMonoid_mul_and_one E.normQ w₁ w₂).1, (weilMonoid_mul_and_one E.normQ w₁ w₂).2.1]
    let M := phiNFullMono E
    let F := phiNFullFrob E
    let m₂ : ℤ := (E.normQ : ℤ) ^ w₁.frobExp * w₂.inertiaExp
    have hmid : F ^ w₁.frobExp * (1 + w₂.inertiaExp • M) = (1 + m₂ • M) * F ^ w₁.frobExp := by
      rw [mul_add, mul_one, Matrix.mul_smul, pow_frob_mul_mono hInt w₁.frobExp, add_mul, one_mul,
        Matrix.smul_mul]
      exact congrArg₂ (· + ·) rfl (Matrix.ext fun _ _ ↦ by
        simp only [m₂, Matrix.smul_apply, zsmul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_pow,
          Int.cast_natCast]
        ring)
    have hsq : M * M = 0 := by rwa [← sq]
    have hnil_prod : (1 + w₁.inertiaExp • M) * (1 + m₂ • M) = 1 + (w₁.inertiaExp + m₂) • M := by
      rw [mul_add, mul_one, add_mul, one_mul, Matrix.smul_mul, Matrix.mul_smul, hsq, smul_zero,
        smul_zero, add_zero, add_smul, add_assoc]
    change (1 + (w₁.inertiaExp + m₂) • M) * F ^ (w₁.frobExp + w₂.frobExp) =
      (1 + w₁.inertiaExp • M) * F ^ w₁.frobExp * ((1 + w₂.inertiaExp • M) * F ^ w₂.frobExp)
    rw [← hnil_prod, pow_add]
    calc (1 + w₁.inertiaExp • M) * (1 + m₂ • M) * (F ^ w₁.frobExp * F ^ w₂.frobExp)
        = (1 + w₁.inertiaExp • M) * (((1 + m₂ • M) * F ^ w₁.frobExp) * F ^ w₂.frobExp) := by
          simp only [Matrix.mul_assoc]
      _ = (1 + w₁.inertiaExp • M) * F ^ w₁.frobExp *
            ((1 + w₂.inertiaExp • M) * F ^ w₂.frobExp) := by
          rw [← hmid]
          simp only [Matrix.mul_assoc]
/-- Lower-left `(1 × 2)` block of `phiNWeilFullHom E hInt hNil w` vanishes identically. -/
theorem phiNWeilFullHom_lower_zero {R : Type*} [CommRing R] (E : SteinbergPhiNExt R)
    (hInt : IsPhiNIntertwined E) (hNil : phiNFullMono E ^ 2 = 0) (w : WeilMonoid E.normQ)
    (j : Fin 2) : phiNWeilFullHom E hInt hNil w 2 j.castSucc = 0 := by
  have hpow (n : ℕ) : ∀ k : Fin 2, (phiNFullFrob E ^ n) 2 k.castSucc = 0 := by
    induction n with
    | zero => exact fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    | succ m ih =>
      intro k
      have hk : phiNFullFrob E 2 k.castSucc = 0 := match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      have ih0 : (phiNFullFrob E ^ m) 2 0 = 0 := ih 0
      have ih1 : (phiNFullFrob E ^ m) 2 1 = 0 := ih 1
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, ih0, ih1, hk]
      ring
  change ((1 + w.inertiaExp • phiNFullMono E) * phiNFullFrob E ^ w.frobExp) 2 j.castSucc = 0
  rw [Matrix.mul_apply, Fin.sum_univ_three, hpow w.frobExp j]
  simp [phiNFullMono, upperExtMat]
/-- Tame `(2 ⊕ 1)` `PolarizedRepPair` on `WeilMonoid E.normQ` induced by `(Φ, N)`. -/
def phiNWeilPair {R : Type*} [CommRing R] (E : SteinbergPhiNExt R) (hInt : IsPhiNIntertwined E)
    (hNil : phiNFullMono E ^ 2 = 0) : PolarizedRepPair (WeilMonoid E.normQ) R :=
  let h0 := phiNWeilFullHom_lower_zero E hInt hNil
  { repTwo := ribetReducedRepTwo (RingHom.id R) (phiNWeilFullHom E hInt hNil) h0,
    charOne := ribetReducedCharOne (RingHom.id R) (phiNWeilFullHom E hInt hNil) h0,
    ringInv := RingHom.id R, groupInv := MonoidHom.id _, hermMat := 1, hermScalar := 1 }
/-- Tame `(2 ⊕ 1)` extension `1`-cocycle on `WeilMonoid E.normQ` extracted from `E`. -/
def phiNWeilCocycle {R : Type*} [CommRing R] (E : SteinbergPhiNExt R)
    (hInt : IsPhiNIntertwined E) (hNil : phiNFullMono E ^ 2 = 0) : WeilMonoid E.normQ → Fin 2 → R :=
  ribetReducedCocycle (RingHom.id R) (phiNWeilFullHom E hInt hNil)
/-- `phiNWeilCocycle` lies in `cocycleSubmod` and evaluates on `⟨a, 0⟩` to `a • E.monoOff`. -/
theorem phiNWeilCocycle_mem_and_inertia {R : Type*} [CommRing R] (E : SteinbergPhiNExt R)
    (hInt : IsPhiNIntertwined E) (hNil : phiNFullMono E ^ 2 = 0) :
    phiNWeilCocycle E hInt hNil ∈ cocycleSubmod (phiNWeilPair E hInt hNil) ∧
    ∀ a : ℤ, phiNWeilCocycle E hInt hNil ⟨a, 0⟩ = a • E.monoOff :=
  ⟨(ribetReducedCocycle_mem_cocycleSubmod (RingHom.id R) (phiNWeilFullHom E hInt hNil)
      (phiNWeilFullHom_lower_zero E hInt hNil) (phiNWeilPair E hInt hNil) rfl rfl).1,
   fun _ ↦ ext_vecTwo
    (by simp [phiNWeilCocycle, ribetReducedCocycle, phiNWeilFullHom, phiNFullMono, upperExtMat])
    (by simp [phiNWeilCocycle, ribetReducedCocycle, phiNWeilFullHom, phiNFullMono, upperExtMat])⟩
private theorem phiNWeilPair_coboundary_inertia {R : Type*} [CommRing R] (E : SteinbergPhiNExt R)
    (hInt : IsPhiNIntertwined E) (hNil : phiNFullMono E ^ 2 = 0) (x : Fin 2 → R) (a : ℤ) :
    coboundaryVec (phiNWeilPair E hInt hNil) x ⟨a, 0⟩ = a • E.monoTwo.mulVec x :=
  ext_vecTwo (by
    simp [coboundaryVec, phiNWeilPair, ribetReducedRepTwo, ribetReducedCharOne, phiNWeilFullHom,
      phiNFullMono, upperExtMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, zsmul_eq_mul]
    ring) (by
    simp [coboundaryVec, phiNWeilPair, ribetReducedRepTwo, ribetReducedCharOne, phiNWeilFullHom,
      phiNFullMono, upperExtMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, zsmul_eq_mul]
    ring)
/-- Automatic `urLocalH1f` membership at pure Steinberg places (Bellaïche–Chenevier Prop. 5.3). -/
theorem phiNWeilCocycle_mem_urLocalH1f_of_pure {R : Type*} [CommRing R] (E : SteinbergPhiNExt R)
    (hInt : IsPhiNIntertwined E) (hNil : phiNFullMono E ^ 2 = 0) (hPure : IsSteinbergPure E) :
    cohomologyClassLM (phiNWeilPair E hInt hNil)
      ⟨phiNWeilCocycle E hInt hNil, (phiNWeilCocycle_mem_and_inertia E hInt hNil).1⟩ ∈
        urLocalH1f (phiNWeilPair E hInt hNil) (weilInertiaSet E.normQ) := by
  rcases (steinbergPurity_monoOff_eq_zero hInt).2.1 hPure with ⟨x, hmono0, _⟩
  let P := phiNWeilPair E hInt hNil
  let uShift : WeilMonoid E.normQ → Fin 2 → R := phiNWeilCocycle E hInt hNil + coboundaryVec P x
  have hur : uShift ∈ unramifiedCocycleSubmod P (weilInertiaSet E.normQ) := by
    refine ⟨(cocycleSubmod P).add_mem (phiNWeilCocycle_mem_and_inertia E hInt hNil).1
      (coboundaryToCocycleLM P x).2, fun w hw ↦ ?_⟩
    rw [(weilMonoid_ext rfl hw : w = ⟨w.inertiaExp, 0⟩)]
    change phiNWeilCocycle E hInt hNil ⟨w.inertiaExp, 0⟩ + coboundaryVec P x ⟨w.inertiaExp, 0⟩ = 0
    rw [(phiNWeilCocycle_mem_and_inertia E hInt hNil).2, phiNWeilPair_coboundary_inertia,
      ← smul_add]
    change w.inertiaExp • (gaugeShiftPhiN E x).monoOff = 0
    rw [hmono0, smul_zero]
  rw [(mem_urLocalH1f_iff _ _ _).1]
  change phiNWeilCocycle E hInt hNil ∈ unramifiedCocycleSubmod P (weilInertiaSet E.normQ) ⊔
    coboundarySubmod P
  have hdecomp : phiNWeilCocycle E hInt hNil = uShift + coboundaryVec P (-x) :=
    funext fun _ ↦ funext fun _ ↦ by simp [uShift, coboundaryVec, Matrix.mulVec_neg]
  rw [hdecomp]
  exact Submodule.add_mem_sup hur ⟨-x, rfl⟩
end SteinbergPurity
/-! ### 4. Global Polarized `U(3)` Bloch–Kato Selmer Submodule and `ϖ^m`-Torsion -/
section GlobalSelmer
/-- Pullback of `P : PolarizedRepPair G R` along `f : H →* G`. -/
def pullbackPair {H G R : Type*} [Monoid H] [Monoid G] [CommRing R] (f : H →* G)
    (P : PolarizedRepPair G R) : PolarizedRepPair H R :=
  { P with repTwo := P.repTwo.comp f, charOne := P.charOne.comp f, groupInv := MonoidHom.id H }
/-- `R`-linear local cocycle restriction `u ↦ u ∘ f` along `f : H →* G`. -/
def resCocycleLM {H G R : Type*} [Monoid H] [Monoid G] [CommRing R] (P : PolarizedRepPair G R)
    (f : H →* G) : cocycleSubmod P →ₗ[R] cocycleSubmod (pullbackPair f P) where
  toFun z := ⟨fun h ↦ z.1 (f h), fun a b ↦ by simpa [pullbackPair, map_mul] using z.2 (f a) (f b)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- `R`-linear local cohomology restriction along `f : H →* G`. -/
def resCohomologyLM {H G R : Type*} [Monoid H] [Monoid G] [CommRing R] (P : PolarizedRepPair G R)
    (f : H →* G) : (cocycleSubmod P ⧸ LinearMap.range (coboundaryToCocycleLM P)) →ₗ[R]
      (cocycleSubmod (pullbackPair f P) ⧸
        LinearMap.range (coboundaryToCocycleLM (pullbackPair f P))) :=
  Submodule.mapQ _ _ (resCocycleLM P f) fun _ ⟨x, hx⟩ ↦ ⟨x, hx ▸ rfl⟩
/-- Evaluation formula for `resCohomologyLM P f` on `cohomologyClassLM P z`. -/
@[scoped simp] theorem resCohomologyLM_class {H G R : Type*} [Monoid H] [Monoid G] [CommRing R]
    (P : PolarizedRepPair G R) (f : H →* G) (z : cocycleSubmod P) :
    resCohomologyLM P f (cohomologyClassLM P z) =
      cohomologyClassLM (pullbackPair f P) (resCocycleLM P f z) := rfl
/-- Global Bloch–Kato Selmer `R`-submodule `H¹_f(G, P)` cut out by local conditions. -/
def blochKatoSelmerSubmod {G R : Type*} [Monoid G] [CommRing R] (P : PolarizedRepPair G R)
    {ιUr : Type*} {Gv : ιUr → Type*} [∀ v, Monoid (Gv v)] (locUr : ∀ v, Gv v →* G)
    (inertiaUr : ∀ v, Set (Gv v)) {ιSt : Type*} (qSt : ιSt → ℕ)
    (locSt : ∀ w, WeilMonoid (qSt w) →* G) {ιCris : Type*} {Gp : ιCris → Type*} [∀ u, Monoid (Gp u)]
    (locCris : ∀ u, Gp u →* G) (crisZ1 : ∀ u, Submodule R (Gp u → Fin 2 → R)) :
    Submodule R (cocycleSubmod P ⧸ LinearMap.range (coboundaryToCocycleLM P)) where
  carrier := {c | (∀ v, resCohomologyLM P (locUr v) c ∈ urLocalH1f (pullbackPair (locUr v) P)
      (inertiaUr v)) ∧ (∀ w, resCohomologyLM P (locSt w) c ∈ urLocalH1f (pullbackPair (locSt w) P)
      (weilInertiaSet (qSt w))) ∧ (∀ u, resCohomologyLM P (locCris u) c ∈ ((crisZ1 u).comap
      (cocycleSubmod (pullbackPair (locCris u) P)).subtype).map
        (cohomologyClassLM (pullbackPair (locCris u) P)))}
  zero_mem' := ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩
  add_mem' ha hb := ⟨fun v ↦ by simpa only [map_add] using add_mem (ha.1 v) (hb.1 v),
    fun w ↦ by simpa only [map_add] using add_mem (ha.2.1 w) (hb.2.1 w),
    fun u ↦ by simpa only [map_add] using add_mem (ha.2.2 u) (hb.2.2 u)⟩
  smul_mem' r _ hc := ⟨fun v ↦ by simpa only [map_smul] using Submodule.smul_mem _ r (hc.1 v),
    fun w ↦ by simpa only [map_smul] using Submodule.smul_mem _ r (hc.2.1 w),
    fun u ↦ by simpa only [map_smul] using Submodule.smul_mem _ r (hc.2.2 u)⟩
/-- Membership characterization for `blochKatoSelmerSubmod`. -/
@[scoped simp] theorem mem_blochKatoSelmerSubmod_iff {G R : Type*} [Monoid G] [CommRing R]
    (P : PolarizedRepPair G R) {ιUr : Type*} {Gv : ιUr → Type*} [∀ v, Monoid (Gv v)]
    (locUr : ∀ v, Gv v →* G) (inertiaUr : ∀ v, Set (Gv v)) {ιSt : Type*} (qSt : ιSt → ℕ)
    (locSt : ∀ w, WeilMonoid (qSt w) →* G) {ιCris : Type*} {Gp : ιCris → Type*} [∀ u, Monoid (Gp u)]
    (locCris : ∀ u, Gp u →* G) (crisZ1 : ∀ u, Submodule R (Gp u → Fin 2 → R))
    (c : cocycleSubmod P ⧸ LinearMap.range (coboundaryToCocycleLM P)) :
    c ∈ blochKatoSelmerSubmod P locUr inertiaUr qSt locSt locCris crisZ1 ↔
      (∀ v, resCohomologyLM P (locUr v) c ∈ urLocalH1f (pullbackPair (locUr v) P) (inertiaUr v)) ∧
      (∀ w, resCohomologyLM P (locSt w) c ∈ urLocalH1f (pullbackPair (locSt w) P)
        (weilInertiaSet (qSt w))) ∧ (∀ u, resCohomologyLM P (locCris u) c ∈ ((crisZ1 u).comap
        (cocycleSubmod (pullbackPair (locCris u) P)).subtype).map
          (cohomologyClassLM (pullbackPair (locCris u) P))) := Iff.rfl
/-- Global lattice-switch Selmer membership (Bellaïche–Chenevier Thm. 1 & Urban Thm. 1.1). -/
theorem ribetCocycle_mem_blochKatoSelmer {G O R : Type*} [Monoid G] [CommRing O] [CommRing R]
    (π : O →+* R) (ρ₃ : G →* Matrix (Fin 3) (Fin 3) O)
    (hlow : ∀ (g : G) (j : Fin 2), π (ρ₃ g 2 j.castSucc) = 0) (P : PolarizedRepPair G R)
    (hrep : P.repTwo = ribetReducedRepTwo π ρ₃ hlow)
    (hchar : P.charOne = ribetReducedCharOne π ρ₃ hlow) {ιUr : Type*} {Gv : ιUr → Type*}
    [∀ v, Monoid (Gv v)] (locUr : ∀ v, Gv v →* G) (inertiaUr : ∀ v, Set (Gv v))
    (hur : ∀ (v : ιUr) (g : Gv v), g ∈ inertiaUr v → ribetReducedCocycle π ρ₃ (locUr v g) = 0)
    {ιSt : Type*} (ESt : ∀ _ : ιSt, SteinbergPhiNExt R) (hInt : ∀ w, IsPhiNIntertwined (ESt w))
    (hNil : ∀ w, phiNFullMono (ESt w) ^ 2 = 0) (hPure : ∀ w, IsSteinbergPure (ESt w))
    (locSt : ∀ w, WeilMonoid (ESt w).normQ →* G) (hStPair : ∀ w,
      (pullbackPair (locSt w) P).repTwo = (phiNWeilPair (ESt w) (hInt w) (hNil w)).repTwo ∧
      (pullbackPair (locSt w) P).charOne = (phiNWeilPair (ESt w) (hInt w) (hNil w)).charOne)
    (hStCoc : ∀ (w : ιSt) (g : WeilMonoid (ESt w).normQ),
      ribetReducedCocycle π ρ₃ (locSt w g) = phiNWeilCocycle (ESt w) (hInt w) (hNil w) g)
    {ιCris : Type*} {Gp : ιCris → Type*} [∀ u, Monoid (Gp u)] (locCris : ∀ u, Gp u →* G)
    (crisZ1 : ∀ u, Submodule R (Gp u → Fin 2 → R))
    (hcris : ∀ u : ιCris, (fun g ↦ ribetReducedCocycle π ρ₃ (locCris u g)) ∈ crisZ1 u) :
    let z : cocycleSubmod P :=
      ⟨ribetReducedCocycle π ρ₃, (ribetReducedCocycle_mem_cocycleSubmod π ρ₃ hlow P hrep hchar).1⟩
    cohomologyClassLM P z ∈
      blochKatoSelmerSubmod P locUr inertiaUr (fun w ↦ (ESt w).normQ) locSt locCris crisZ1 ∧
    (ribetReducedCocycle π ρ₃ ∉ coboundarySubmod P → cohomologyClassLM P z ≠ 0) := by
  intro z
  refine ⟨(mem_blochKatoSelmerSubmod_iff _ _ _ _ _ _ _ _).mpr ⟨fun v ↦ ?_, fun w ↦ ?_, fun u ↦ ?_⟩,
    fun hncob hzero ↦ hncob (((cohomologyClassLM_eq_zero_iff P z 0).2.2.2).mp hzero)⟩
  · rw [resCohomologyLM_class, (mem_urLocalH1f_iff _ _ _).1]
    exact Submodule.mem_sup_left ⟨(resCocycleLM P (locUr v) z).2, hur v⟩
  · rw [resCohomologyLM_class, (mem_urLocalH1f_iff _ _ _).1]
    have hpure := (mem_urLocalH1f_iff _ _ _).1.mp
      (phiNWeilCocycle_mem_urLocalH1f_of_pure (ESt w) (hInt w) (hNil w) (hPure w))
    have hur_eq : unramifiedCocycleSubmod (phiNWeilPair (ESt w) (hInt w) (hNil w))
        (weilInertiaSet (ESt w).normQ) =
        unramifiedCocycleSubmod (pullbackPair (locSt w) P) (weilInertiaSet (ESt w).normQ) :=
      SetLike.ext fun _ ↦ by simp [unramifiedCocycleSubmod, cocycleSubmod, (hStPair w).1,
        (hStPair w).2]
    have hfn : coboundaryVec (phiNWeilPair (ESt w) (hInt w) (hNil w)) =
        coboundaryVec (pullbackPair (locSt w) P) :=
      funext fun _ ↦ funext fun _ ↦ by simp [coboundaryVec, (hStPair w).1, (hStPair w).2]
    have hcob_eq : coboundarySubmod (phiNWeilPair (ESt w) (hInt w) (hNil w)) =
        coboundarySubmod (pullbackPair (locSt w) P) := SetLike.ext fun c ↦ by
      change c ∈ Set.range _ ↔ c ∈ Set.range _
      rw [hfn]
    rw [hur_eq, hcob_eq] at hpure
    have hval : (resCocycleLM P (locSt w) z).1 = phiNWeilCocycle (ESt w) (hInt w) (hNil w) :=
      funext (hStCoc w)
    rwa [hval]
  · rw [resCohomologyLM_class, Submodule.mem_map]
    exact ⟨resCocycleLM P (locCris u) z, hcris u, rfl⟩
/-- Scalar base-change of `P : PolarizedRepPair G R` along `φ : R →+* S` (`ringInv := id`). -/
def mapPolarizedRepPair {G R S : Type*} [Monoid G] [CommRing R] [CommRing S] (φ : R →+* S)
    (P : PolarizedRepPair G R) : PolarizedRepPair G S where
  repTwo :=
    { toFun := fun g ↦ (P.repTwo g).map φ
      map_one' := (congrArg (·.map φ) (map_one P.repTwo)).trans
        (Matrix.map_one φ (map_zero φ) (map_one φ))
      map_mul' := fun _ _ ↦ Matrix.ext fun _ _ ↦ by
        simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, map_add] }
  charOne := φ.toMonoidHom.comp P.charOne
  ringInv := RingHom.id S
  groupInv := P.groupInv
  hermMat := P.hermMat.map φ
  hermScalar := φ P.hermScalar
/-- Entrywise scalar reduction `G → Fin 2 → S` of a cochain `u : G → Fin 2 → R` along `φ`. -/
def reduceCocycle {G R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u : G → Fin 2 → R)
    (g : G) (i : Fin 2) : S := φ (u g i)
/-- Functoriality of `reduceCocycle` on `cocycleSubmod` and `coboundaryVec`. -/
theorem reduceCocycle_cocycle_and_coboundary {G R S : Type*} [Monoid G] [CommRing R] [CommRing S]
    (φ : R →+* S) (P : PolarizedRepPair G R) (x : Fin 2 → R) :
    (∀ u ∈ cocycleSubmod P, reduceCocycle φ u ∈ cocycleSubmod (mapPolarizedRepPair φ P)) ∧
    reduceCocycle φ (coboundaryVec P x) =
      coboundaryVec (mapPolarizedRepPair φ P) (fun i ↦ φ (x i)) :=
  ⟨fun u hu g h ↦ funext fun _ ↦ by simp [reduceCocycle, mapPolarizedRepPair, hu g h,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul],
   funext fun _ ↦ ext_vecTwo
      (by simp [reduceCocycle, coboundaryVec, mapPolarizedRepPair, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, map_sub, map_add, map_mul])
      (by simp [reduceCocycle, coboundaryVec, mapPolarizedRepPair, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, map_sub, map_add, map_mul])⟩
/-- Canonical residue ring homomorphism `ZMod (p ^ m) →+* ZMod p` when `1 ≤ m`. -/
def modPrimeHom (p m : ℕ) (hm : 1 ≤ m) : ZMod (p ^ m) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hm)) (ZMod p)
/-- Residual mod-`p` `PolarizedRepPair` obtained from `P : PolarizedRepPair G (ZMod (p ^ m))`. -/
def residualPair {G : Type*} [Monoid G] (p m : ℕ) (hm : 1 ≤ m)
    (P : PolarizedRepPair G (ZMod (p ^ m))) : PolarizedRepPair G (ZMod p) :=
  mapPolarizedRepPair (modPrimeHom p m hm) P
/-- Natural-cast and character evaluations for `modPrimeHom` and `residualPair`. -/
@[scoped simp] theorem modPrimeHom_and_residualPair {G : Type*} [Monoid G] (p m : ℕ) (hm : 1 ≤ m)
    (P : PolarizedRepPair G (ZMod (p ^ m))) (n : ℕ) (g : G) : modPrimeHom p m hm n = (n : ZMod p) ∧
    (residualPair p m hm P).charOne g = modPrimeHom p m hm (P.charOne g) := ⟨map_natCast _ n, rfl⟩
private theorem pow_pred_mul_eq_zero_iff {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (w : ZMod (p ^ m)) :
    (p ^ (m - 1) : ZMod (p ^ m)) * w = 0 ↔ modPrimeHom p m hm w = 0 := by
  have : NeZero (p ^ m) := ⟨Nat.ne_of_gt (pow_pos hp.pos m)⟩
  have hpm : p ^ m = p ^ (m - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [← ZMod.natCast_zmod_val w, map_natCast, ← Nat.cast_pow, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
  generalize w.val = k
  exact hpm ▸ Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (m - 1))
private theorem smul_cohomologyClass_eq_zero_zmod_pow {G : Type*} [Monoid G] {p m : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) (P : PolarizedRepPair G (ZMod (p ^ m))) (z : cocycleSubmod P)
    (hH0 : ∀ y : Fin 2 → ZMod p, (∀ g : G, ((residualPair p m hm P).repTwo g -
      (residualPair p m hm P).charOne g • 1).mulVec y = 0) → y = 0)
    (hncob : reduceCocycle (modPrimeHom p m hm) z.1 ∉ coboundarySubmod (residualPair p m hm P))
    {r : ZMod (p ^ m)} (hr : r • cohomologyClassLM P z = 0) : r = 0 := by
  have : NeZero (p ^ m) := ⟨Nat.ne_of_gt (pow_pos hp.pos m)⟩
  rcases ((cohomologyClassLM_eq_zero_iff P (r • z) 0).2.2.2).mp (by rwa [map_smul]) with ⟨x₀, hx₀⟩
  have hind : ∀ n ≤ m, p ^ n ∣ r.val ∧ ∃ y : Fin 2 → ZMod (p ^ m), (p ^ n : ZMod (p ^ m)) •
      (((r.val / p ^ n : ℕ) : ZMod (p ^ m)) • z.1 - coboundaryVec P y) = 0 := by
    intro n
    induction n with
    | zero =>
      refine fun _ ↦ ⟨one_dvd _, x₀, ?_⟩
      rw [pow_zero, pow_zero, Nat.div_one, ZMod.natCast_zmod_val, one_smul, hx₀]
      exact sub_self (r • z.1)
    | succ n ih =>
      intro hn_le
      rcases ih (Nat.le_of_succ_le hn_le) with ⟨hdvd_n, y, hy⟩
      let qn : ℕ := r.val / p ^ n
      have hmod_eq : coboundaryVec (residualPair p m hm P) (fun i ↦ modPrimeHom p m hm (y i)) =
          (qn : ZMod p) • reduceCocycle (modPrimeHom p m hm) z.1 := by
        rw [residualPair, ← (reduceCocycle_cocycle_and_coboundary (modPrimeHom p m hm) P y).2]
        refine funext fun g ↦ funext fun i ↦ ?_
        have hmul0 : (p ^ (m - 1) : ZMod (p ^ m)) *
            (coboundaryVec P y g i - (qn : ZMod (p ^ m)) * z.1 g i) = 0 := by
          have hp_eq : (p ^ (m - 1) : ZMod (p ^ m)) = p ^ (m - 1 - n) * p ^ n := by
            rw [← pow_add, Nat.sub_add_cancel (Nat.le_sub_one_of_lt hn_le)]
          have hgi : (p ^ n : ZMod (p ^ m)) *
              ((qn : ZMod (p ^ m)) * z.1 g i - coboundaryVec P y g i) = 0 :=
            congrFun (congrFun hy g) i
          rw [hp_eq]
          linear_combination -(p ^ (m - 1 - n) : ZMod (p ^ m)) * hgi
        simpa [reduceCocycle, map_sub, map_mul, map_natCast, sub_eq_zero] using
          (pow_pred_mul_eq_zero_iff hp hm _).mp hmul0
      have hqn0 : (qn : ZMod p) = 0 := by
        by_contra hq_ne
        let uq : (ZMod p)ˣ := ZMod.unitOfCoprime qn (hp.coprime_iff_not_dvd.mpr fun h ↦
          hq_ne ((ZMod.natCast_eq_zero_iff qn p).mpr h)).symm
        refine hncob ⟨(↑uq⁻¹ : ZMod p) • fun i ↦ modPrimeHom p m hm (y i), ?_⟩
        have hsmul : coboundaryVec (residualPair p m hm P)
            ((↑uq⁻¹ : ZMod p) • fun i ↦ modPrimeHom p m hm (y i)) = (↑uq⁻¹ : ZMod p) •
              coboundaryVec (residualPair p m hm P) (fun i ↦ modPrimeHom p m hm (y i)) :=
          funext fun _ ↦ Matrix.mulVec_smul _ _ _
        rw [hsmul, hmod_eq, ← (ZMod.coe_unitOfCoprime qn _ : (uq : ZMod p) = (qn : ZMod p)),
          smul_smul, Units.inv_mul, one_smul]
      have hy0 : (fun i ↦ modPrimeHom p m hm (y i)) = 0 :=
        hH0 _ fun g ↦ by simpa [coboundaryVec, hqn0] using congrFun hmod_eq g
      have hp_qn : p ∣ qn := (ZMod.natCast_eq_zero_iff qn p).mp hqn0
      let y' : Fin 2 → ZMod (p ^ m) := fun i ↦ (((y i).val / p : ℕ) : ZMod (p ^ m))
      refine ⟨pow_succ p n ▸ ⟨qn / p, by rw [mul_assoc, Nat.mul_div_cancel' hp_qn,
        Nat.mul_div_cancel' hdvd_n]⟩, y', ?_⟩
      have hy_lift : (p : ZMod (p ^ m)) • y' = y := funext fun i ↦ by
        have h0i : modPrimeHom p m hm ((y i).val : ZMod (p ^ m)) = 0 := by
          rw [ZMod.natCast_zmod_val]
          exact congrFun hy0 i
        rw [map_natCast, ZMod.natCast_eq_zero_iff] at h0i
        change (p : ZMod (p ^ m)) * (((y i).val / p : ℕ) : ZMod (p ^ m)) = y i
        rw [← Nat.cast_mul, Nat.mul_div_cancel' h0i, ZMod.natCast_zmod_val]
      have hqn_eq : (p : ZMod (p ^ m)) * ((r.val / p ^ (n + 1) : ℕ) : ZMod (p ^ m)) = qn := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hp_qn]
      have hcb_lift : (p : ZMod (p ^ m)) • coboundaryVec P y' = coboundaryVec P y := by
        rw [← hy_lift]
        exact funext fun _ ↦ (Matrix.mulVec_smul _ (p : ZMod (p ^ m)) y').symm
      rwa [pow_succ (p : ZMod (p ^ m)) n, mul_smul, smul_sub, smul_smul, hqn_eq, hcb_lift]
  rw [← ZMod.natCast_zmod_val r, (ZMod.natCast_eq_zero_iff r.val (p ^ m)).mpr (hind m le_rfl).1]
/-- Bellaïche–Chenevier & Urban `p ^ m`-Selmer annihilator, order, and cardinality bound. -/
theorem selmerClass_annihilator_and_order_zmod_pow {G : Type*} [Monoid G] {p m : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) (P : PolarizedRepPair G (ZMod (p ^ m))) (z : cocycleSubmod P)
    {ιUr : Type*} {Gv : ιUr → Type*} [∀ v, Monoid (Gv v)] {locUr : ∀ v, Gv v →* G}
    {inertiaUr : ∀ v, Set (Gv v)} {ιSt : Type*} {qSt : ιSt → ℕ}
    {locSt : ∀ w, WeilMonoid (qSt w) →* G} {ιCris : Type*} {Gp : ιCris → Type*}
    [∀ u, Monoid (Gp u)] {locCris : ∀ u, Gp u →* G}
    {crisZ1 : ∀ u, Submodule (ZMod (p ^ m)) (Gp u → Fin 2 → ZMod (p ^ m))}
    (hsel : cohomologyClassLM P z ∈
      blochKatoSelmerSubmod P locUr inertiaUr qSt locSt locCris crisZ1)
    (hH0 : ∀ y : Fin 2 → ZMod p, (∀ g : G, ((residualPair p m hm P).repTwo g -
      (residualPair p m hm P).charOne g • 1).mulVec y = 0) → y = 0)
    (hncob : reduceCocycle (modPrimeHom p m hm) z.1 ∉ coboundarySubmod (residualPair p m hm P)) :
    let s : blochKatoSelmerSubmod P locUr inertiaUr qSt locSt locCris crisZ1 :=
      ⟨cohomologyClassLM P z, hsel⟩
    (Submodule.span (ZMod (p ^ m)) {s}).annihilator = ⊥ ∧ addOrderOf s = p ^ m ∧
    Nat.card (Submodule.span (ZMod (p ^ m)) {s}) = p ^ m ∧ (Finite G →
      p ^ m ≤ Nat.card (blochKatoSelmerSubmod P locUr inertiaUr qSt locSt locCris crisZ1)) := by
  intro s
  have : NeZero (p ^ m) := ⟨Nat.ne_of_gt (pow_pos hp.pos m)⟩
  have hsmul_inj (r : ZMod (p ^ m)) (hr : r • s = 0) : r = 0 :=
    smul_cohomologyClass_eq_zero_zmod_pow hp hm P z hH0 hncob (congrArg Subtype.val hr)
  have hspan_card : Nat.card (Submodule.span (ZMod (p ^ m)) {s}) = p ^ m := by
    let φ := LinearMap.toSpanSingleton (ZMod (p ^ m))
      (blochKatoSelmerSubmod P locUr inertiaUr qSt locSt locCris crisZ1) s
    rw [← (LinearMap.span_singleton_eq_range (ZMod (p ^ m)) _ s).symm, ← Nat.card_congr
      (LinearEquiv.ofInjective φ (LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr hsmul_inj))).toEquiv,
      Nat.card_zmod]
  refine ⟨eq_bot_iff.mpr fun r hr ↦
      hsmul_inj r (Submodule.mem_annihilator.mp hr s (Submodule.mem_span_singleton_self s)),
    (addOrderOf_eq_iff (pow_pos hp.pos m)).mpr ⟨Subtype.ext (by
      change (p ^ m) • cohomologyClassLM P z = 0
      rw [← Nat.cast_smul_eq_nsmul (ZMod (p ^ m)), ZMod.natCast_self, zero_smul]),
      fun d hd_lt hd_pos hd0 ↦ absurd (Nat.le_of_dvd hd_pos
        ((ZMod.natCast_eq_zero_iff d (p ^ m)).mp (hsmul_inj _ (by rwa [Nat.cast_smul_eq_nsmul]))))
        (not_le.mpr hd_lt)⟩, hspan_card, fun hFinG ↦ ?_⟩
  rcases Finite.exists_equiv_fin G with ⟨nG, ⟨eG⟩⟩
  have : Finite (Fin nG → Fin 2 → ZMod (p ^ m)) := Finite.of_fintype _
  have : Finite (G → Fin 2 → ZMod (p ^ m)) := Finite.of_injective (fun f i ↦ f (eG.symm i))
    fun _ _ h ↦ funext fun g ↦ by simpa using congrFun h (eG g)
  have : Finite (cocycleSubmod P) := Subtype.finite
  have : Finite (cocycleSubmod P ⧸ LinearMap.range (coboundaryToCocycleLM P)) :=
    Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  have : Finite (blochKatoSelmerSubmod P locUr inertiaUr qSt locSt locCris crisZ1) := Subtype.finite
  exact hspan_card.symm.le.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
end GlobalSelmer
/-! ### 5. Closed Multi-Dimensional Ground Realizations and Three Sharpness Theorems -/
section GroundAndSharpness
/-- Closed `0`-binder inertia element `⟨3, 0⟩` in `WeilMonoid 2`. -/
def weilElemInertia2 : WeilMonoid 2 := ⟨3, 0⟩
/-- Closed `0`-binder Frobenius-inertia element `⟨1, 2⟩` in `WeilMonoid 2`. -/
def weilElemFrob2 : WeilMonoid 2 := ⟨1, 2⟩
/-- Ground theorem exercising both fields of `WeilMonoid` and verifying non-commutativity. -/
theorem weilMonoid_ground_noncomm : weilElemInertia2.inertiaExp = 3 ∧ weilElemInertia2.frobExp = 0 ∧
    weilElemFrob2.frobExp = 2 ∧ weilElemFrob2 * weilElemInertia2 ≠
      weilElemInertia2 * weilElemFrob2 := ⟨rfl, rfl, rfl, fun h ↦ by
  simpa [weilElemInertia2, weilElemFrob2] using congrArg WeilMonoid.inertiaExp h⟩
/-- Polarized Borel submonoid `{upperExtMat (diag(u, v)) ![a, 0] 1 | u * v = 1}`. -/
def borelSubmonoid (R : Type*) [CommRing R] : Submonoid (Matrix (Fin 3) (Fin 3) R) where
  carrier := {M | ∃ u v a : R, u * v = 1 ∧ M = upperExtMat (matTwo u 0 0 v) ![a, 0] 1}
  one_mem' := ⟨1, 1, 0, mul_one 1, by
    rw [(ext_matTwo rfl rfl rfl rfl : matTwo (1 : R) 0 0 1 = 1),
      (ext_vecTwo rfl rfl : (![(0 : R), 0] : Fin 2 → R) = 0),
      (upperExtMat_one_det_trace (1 : Matrix (Fin 2) (Fin 2) R) 0 1).1]⟩
  mul_mem' {M₁ M₂} hM₁ hM₂ := by
    rcases hM₁ with ⟨u₁, v₁, a₁, h₁, rfl⟩
    rcases hM₂ with ⟨u₂, v₂, a₂, h₂, rfl⟩
    refine ⟨u₁ * u₂, v₁ * v₂, u₁ * a₂ + a₁, by linear_combination (u₂ * v₂) * h₁ + h₂, ?_⟩
    rw [upperExtMat_mul]
    exact upperExtMat_congr (ext_matTwo (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]) (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]))
      (ext_vecTwo (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
        (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])) (mul_one (1 : R))
/-- Explicit polarized Borel element attached to `u : Rˣ` and `a : R`. -/
def mkBorelElem {R : Type*} [CommRing R] (u : Rˣ) (a : R) : borelSubmonoid R :=
  ⟨upperExtMat (matTwo u.val 0 0 u.inv) ![a, 0] 1, u.val, u.inv, a, u.val_inv, rfl⟩
/-- Canonical `3 × 3` polarized Borel representation `(borelSubmonoid R).subtype`. -/
def borelLatticeRep3 (R : Type*) [CommRing R] : borelSubmonoid R →* Matrix (Fin 3) (Fin 3) R :=
  (borelSubmonoid R).subtype
/-- Lower-left `(1 × 2)` block of `borelLatticeRep3 R g` vanishes identically. -/
theorem borelLatticeRep3_lower_zero (R : Type*) [CommRing R] :
    ∀ (g : borelSubmonoid R) (j : Fin 2), borelLatticeRep3 R g 2 j.castSucc = 0
  | ⟨_, _, _, _, _, rfl⟩, ⟨0, _⟩ => rfl | ⟨_, _, _, _, _, rfl⟩, ⟨1, _⟩ => rfl
/-- Parametric polarized `(2 ⊕ 1)` pair on `borelSubmonoid R` with form `matTwo 0 s s 0`. -/
def mkBorelPolarizedPair (R : Type*) [CommRing R] (s j₁ : R) :
    PolarizedRepPair (borelSubmonoid R) R :=
  ⟨ribetReducedRepTwo (RingHom.id R) (borelLatticeRep3 R) (borelLatticeRep3_lower_zero R),
   ribetReducedCharOne (RingHom.id R) (borelLatticeRep3 R) (borelLatticeRep3_lower_zero R),
   RingHom.id R, MonoidHom.id _, matTwo 0 s s 0, j₁⟩
/-- Closed `0`-binder `PolarizedRepPair` producer over `ZMod 25` (`p = 5, m = 2`). -/
def polarizedPairMod25 : PolarizedRepPair (borelSubmonoid (ZMod 25)) (ZMod 25) :=
  mkBorelPolarizedPair (ZMod 25) 1 1
/-- Closed `0`-binder `PolarizedRepPair` producer over `ZMod 7`. -/
def polarizedPairMod7 : PolarizedRepPair (borelSubmonoid (ZMod 7)) (ZMod 7) :=
  mkBorelPolarizedPair (ZMod 7) 2 3
/-- Closed `0`-binder `PolarizedRepPair` producer over `ℚ`. -/
def polarizedPairRat : PolarizedRepPair (borelSubmonoid ℚ) ℚ := mkBorelPolarizedPair ℚ 1 (-1)
/-- Parametric unitary polarization verification for `mkBorelPolarizedPair R s j₁`. -/
theorem isPolarized_mkBorel {R : Type*} [CommRing R] {s j₁ : R} (hs : IsUnit (-(s * s)))
    (hj : IsUnit j₁) : IsPolarizedRepPair (mkBorelPolarizedPair R s j₁) := by
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, ⟨ext_matTwo rfl rfl rfl rfl, rfl,
    by simpa [mkBorelPolarizedPair, Matrix.det_fin_two] using hs, hj⟩, ?_⟩
  rintro ⟨_, u, v, a, huv, rfl⟩
  let g : borelSubmonoid R := ⟨upperExtMat (matTwo u 0 0 v) ![a, 0] 1, u, v, a, huv, rfl⟩
  have hrep : (mkBorelPolarizedPair R s j₁).repTwo g = matTwo u 0 0 v := ext_matTwo rfl rfl rfl rfl
  refine ⟨?_, by simp [mkBorelPolarizedPair, ribetReducedCharOne, borelLatticeRep3, upperExtMat]⟩
  change conjTransTwo (RingHom.id R) ((mkBorelPolarizedPair R s j₁).repTwo g) *
    matTwo 0 s s 0 * (mkBorelPolarizedPair R s j₁).repTwo g = matTwo 0 s s 0
  rw [hrep]
  refine ext_matTwo (by simp [conjTransTwo, Matrix.mul_apply, Fin.sum_univ_two]) ?_ ?_
    (by simp [conjTransTwo, Matrix.mul_apply, Fin.sum_univ_two])
  · simp [conjTransTwo, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination s * huv
  · simp [conjTransTwo, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination s * huv
/-- Ground polarization verification for `polarizedPairMod25`, `polarizedPairMod7`, and `ℚ`. -/
theorem polarizedRepPair_ground_polarized :
    IsPolarizedRepPair polarizedPairMod25 ∧ IsPolarizedRepPair polarizedPairMod7 ∧
    IsPolarizedRepPair polarizedPairRat ∧ (mkBorelPolarizedPair ℚ 1 (-1)).hermScalar = -1 :=
  ⟨isPolarized_mkBorel (IsUnit.of_mul_eq_one (-1 : ZMod 25) (by decide)) isUnit_one,
   isPolarized_mkBorel (IsUnit.of_mul_eq_one (5 : ZMod 7) (by decide))
     (IsUnit.of_mul_eq_one (5 : ZMod 7) (by decide)),
   isPolarized_mkBorel (IsUnit.of_mul_eq_one (-1 : ℚ) (by norm_num))
     (IsUnit.of_mul_eq_one (-1 : ℚ) (by norm_num)), rfl⟩
/-- Ground field evaluations exercising every field of `PolarizedRepPair` and `borelSubmonoid`. -/
theorem polarizedRepPair_ground_fields : (1 : Matrix (Fin 3) (Fin 3) ℚ) ∈ borelSubmonoid ℚ ∧
    polarizedPairMod7.hermMat 0 1 + polarizedPairMod7.hermScalar = 5 ∧
    polarizedPairRat.ringInv (polarizedPairRat.charOne (polarizedPairRat.groupInv 1)) = 1 ∧
    polarizedPairRat.repTwo (mkBorelElem 1 4) 0 0 = 1 :=
  ⟨(borelSubmonoid ℚ).one_mem, rfl, rfl, rfl⟩
/-- Closed `0`-binder indefinite `U(2, 1)` `FilteredPhiExt` producer over `ℚ` (`p = 5`). -/
def flIndefiniteRat : FilteredPhiExt ℚ := ⟨5, matTwo 2 1 0 3, 5, ![1, 1], ![0, 2], 1, 2, 1⟩
/-- Closed `0`-binder positive-chamber `FilteredPhiExt` producer over `ℚ` (`p = 7`). -/
def flDefiniteRat : FilteredPhiExt ℚ := ⟨7, matTwo 3 0 1 4, 2, ![1, -1], ![-1, 1], 3, 0, 3⟩
/-- Ground evaluation of Fontaine–Laffaille window, slope balance, and `FilteredPhiExt` fields. -/
theorem filteredPhiExt_ground_fields :
    inFontaineLaffailleWindow flIndefiniteRat.primeP flIndefiniteRat.weightsTwo
      flIndefiniteRat.weightOne ∧ IsSlopeBalancedExt flIndefiniteRat ∧
    IsSlopeBalancedExt flDefiniteRat ∧
    flDefiniteRat.slopeOne + flIndefiniteRat.phiTwo 0 1 + flIndefiniteRat.phiOne +
      flDefiniteRat.extVec 0 = 10 :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
    by norm_num [flIndefiniteRat, flDefiniteRat]⟩
/-- Exact crystalline `Module.finrank ℚ` chamber evaluations (`1` vs `2`). -/
theorem filteredPhiExt_ground_finranks :
    FiniteDimensional ℚ ((Fin 2 → ℚ) ⧸ crisCoboundarySubmod flIndefiniteRat.phiTwo
      flIndefiniteRat.phiOne flIndefiniteRat.weightsTwo flIndefiniteRat.weightOne) ∧
    Module.finrank ℚ ((Fin 2 → ℚ) ⧸ crisCoboundarySubmod flIndefiniteRat.phiTwo
      flIndefiniteRat.phiOne flIndefiniteRat.weightsTwo flIndefiniteRat.weightOne) = 1 ∧
    FiniteDimensional ℚ ((Fin 2 → ℚ) ⧸ crisCoboundarySubmod flDefiniteRat.phiTwo
      flDefiniteRat.phiOne flDefiniteRat.weightsTwo flDefiniteRat.weightOne) ∧
    Module.finrank ℚ ((Fin 2 → ℚ) ⧸ crisCoboundarySubmod flDefiniteRat.phiTwo
      flDefiniteRat.phiOne flDefiniteRat.weightsTwo flDefiniteRat.weightOne) = 2 := by
  have hfr (M : FilteredPhiExt ℚ) (q : ℚ) (hq : (M.phiTwo - M.phiOne • 1).det * q = 1) :=
    ((finrank_crystallineExt_eq_jumps M.weightsTwo M.weightOne
      (IsUnit.of_mul_eq_one q hq)).2.2.2).trans
      (finrank_crystallineExt_eq_jumps M.weightsTwo M.weightOne (IsUnit.of_mul_eq_one q hq)).1
  refine ⟨inferInstance, (hfr flIndefiniteRat (1 / 6) ?_).trans (by decide), inferInstance,
    (hfr flDefiniteRat (1 / 2) ?_).trans (by decide)⟩
  · norm_num [Matrix.det_fin_two, flIndefiniteRat, matTwo]
  · norm_num [Matrix.det_fin_two, flDefiniteRat, matTwo]
/-- Closed `0`-binder pure `SteinbergPhiNExt` producer over `ℚ` (`q_v = 2`, `N₂ ≠ 0`, `u_N ≠ 0`). -/
def steinbergPureRat : SteinbergPhiNExt ℚ :=
  ⟨2, matTwo 6 1 0 3, 1, ![2, 4], matTwo 0 1 0 0, ![2, 0]⟩
/-- Closed `0`-binder pure `SteinbergPhiNExt` producer over `ZMod 7` (`q_v = 3`, `N₂ ≠ 0`). -/
def steinbergPureMod7 : SteinbergPhiNExt (ZMod 7) :=
  ⟨3, matTwo 6 1 0 2, 1, ![1, 2], matTwo 0 1 0 0, ![2, 0]⟩
/-- Ground intertwining and purity verification for `steinbergPureRat` and `steinbergPureMod7`. -/
theorem steinbergPhiNExt_ground_purity :
    IsPhiNIntertwined steinbergPureRat ∧ IsSteinbergPure steinbergPureRat ∧
    IsPhiNIntertwined steinbergPureMod7 ∧ IsSteinbergPure steinbergPureMod7 := by
  refine ⟨(isPhiNIntertwined_iff _).mpr ⟨ext_matTwo
      (by norm_num [steinbergPureRat, matTwo, Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [steinbergPureRat, matTwo, Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [steinbergPureRat, matTwo, Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [steinbergPureRat, matTwo, Matrix.mul_apply, Fin.sum_univ_two]),
    ext_vecTwo (by norm_num [steinbergPureRat, matTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      (by norm_num [steinbergPureRat, matTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two])⟩,
    IsUnit.of_mul_eq_one (1 / 4 : ℚ) (by norm_num [Matrix.det_fin_two, steinbergPureRat, matTwo]),
    (isPhiNIntertwined_iff _).mpr ⟨ext_matTwo (by decide) (by decide) (by decide) (by decide),
      ext_vecTwo (by decide) (by decide)⟩, IsUnit.of_mul_eq_one (2 : ZMod 7) ?_⟩
  rw [Matrix.det_fin_two]
  decide
/-- Ground field evaluations exercising every field of `SteinbergPhiNExt` and shift vanishing. -/
theorem steinbergPhiNExt_ground_fields :
    steinbergPureRat.frobTwo 0 0 + steinbergPureRat.frobOne + steinbergPureRat.monoTwo 0 1 = 8 ∧
    steinbergPureRat.monoOff 0 + steinbergPureRat.frobOff 1 = 6 ∧
    steinbergPureMod7.normQ + steinbergPureRat.normQ = 5 ∧
    (gaugeShiftPhiN steinbergPureRat ![0, -2]).monoOff = 0 := by
  refine ⟨by norm_num [steinbergPureRat, matTwo], by norm_num [steinbergPureRat], rfl, ?_⟩
  dsimp only [gaugeShiftPhiN, steinbergPureRat, matTwo, Matrix.mulVec, dotProduct]
  exact ext_vecTwo (by norm_num [Fin.sum_univ_two]) (by norm_num [Fin.sum_univ_two])
/-- Closed `0`-binder polarized Ribet cocycle over `ZMod 25` on `borelSubmonoid (ZMod 25)`. -/
def selmerCocycleMod25 : cocycleSubmod polarizedPairMod25 :=
  ⟨ribetReducedCocycle (RingHom.id _) (borelLatticeRep3 _), (ribetReducedCocycle_mem_cocycleSubmod
    (RingHom.id _) (borelLatticeRep3 _) (borelLatticeRep3_lower_zero _) _ rfl rfl).1⟩
/-- Closed `0`-binder global Bloch–Kato Selmer submodule over `ZMod 25`. -/
def groundSelmerSubmodMod25 : Submodule (ZMod 25) (cocycleSubmod polarizedPairMod25 ⧸
      LinearMap.range (coboundaryToCocycleLM polarizedPairMod25)) :=
  blochKatoSelmerSubmod polarizedPairMod25 (fun _ : Fin 2 ↦ MonoidHom.id _)
    (fun _ ↦ {(1 : borelSubmonoid (ZMod 25))}) (fun _ : Fin 2 ↦ 2)
    (fun _ ↦ { toFun := fun _ ↦ 1, map_one' := rfl, map_mul' := fun _ _ ↦ (mul_one 1).symm })
    (fun _ : Fin 2 ↦ MonoidHom.id _) (fun _ ↦ ⊤)
private theorem hncob_mod5 : reduceCocycle (modPrimeHom 5 2 (by decide)) selmerCocycleMod25.1 ∉
    coboundarySubmod (residualPair 5 2 (by decide) polarizedPairMod25) := by
  let P5 := residualPair 5 2 (by decide) polarizedPairMod25
  rintro ⟨y, hy⟩
  have hmat0 : P5.repTwo (mkBorelElem 1 1) - P5.charOne (mkBorelElem 1 1) • 1 = 0 :=
    ext_matTwo (by decide) (by decide) (by decide) (by decide)
  have hy1 : (P5.repTwo (mkBorelElem 1 1) - P5.charOne (mkBorelElem 1 1) • 1).mulVec y 0 =
      reduceCocycle (modPrimeHom 5 2 (by decide)) selmerCocycleMod25.1 (mkBorelElem 1 1) 0 :=
    congrFun (congrFun hy (mkBorelElem 1 1)) 0
  have hrhs : reduceCocycle (modPrimeHom 5 2 (by decide)) selmerCocycleMod25.1
      (mkBorelElem 1 1) 0 = 1 := by decide
  rw [hmat0, Matrix.zero_mulVec, Pi.zero_apply, hrhs] at hy1
  exact (by decide : (0 : ZMod 5) ≠ 1) hy1
/-- Non-triviality and Selmer membership of `selmerCocycleMod25` in `groundSelmerSubmodMod25`. -/
theorem selmerCocycleMod25_nonzero_and_selmer :
    selmerCocycleMod25 ≠ 0 ∧ cohomologyClassLM polarizedPairMod25 selmerCocycleMod25 ≠ 0 ∧
    cohomologyClassLM polarizedPairMod25 selmerCocycleMod25 ∈ groundSelmerSubmodMod25 ∧
    groundSelmerSubmodMod25 ≠ ⊥ := by
  have h1 := (cocycleSubmod_one_and_mul_iff _ _).1 selmerCocycleMod25.2
  have hsel : cohomologyClassLM polarizedPairMod25 selmerCocycleMod25 ∈ groundSelmerSubmodMod25 :=
    (mem_blochKatoSelmerSubmod_iff _ _ _ _ _ _ _ _).mpr
      ⟨fun _ ↦ (mem_urLocalH1f_iff _ _ _).1.mpr (Submodule.mem_sup_left ⟨selmerCocycleMod25.2,
          fun _ hg ↦ (Set.mem_singleton_iff.mp hg).symm ▸ h1⟩),
       fun _ ↦ (mem_urLocalH1f_iff _ _ _).1.mpr (Submodule.mem_sup_left
          ⟨(resCocycleLM _ _ selmerCocycleMod25).2, fun _ _ ↦ h1⟩),
       fun _ ↦ Submodule.mem_map.mpr ⟨resCocycleLM _ _ selmerCocycleMod25, Submodule.mem_top, rfl⟩⟩
  have hne : cohomologyClassLM polarizedPairMod25 selmerCocycleMod25 ≠ 0 := fun h0 ↦ by
    rcases ((cohomologyClassLM_eq_zero_iff polarizedPairMod25 selmerCocycleMod25 0).2.2.2).mp h0
      with ⟨x, hx⟩
    refine hncob_mod5 ⟨fun i ↦ modPrimeHom 5 2 (by decide) (x i), ?_⟩
    rw [residualPair, ← (reduceCocycle_cocycle_and_coboundary _ _ x).2, hx]
  exact ⟨fun h ↦ hne (h ▸ map_zero _), hne, hsel, fun hb ↦ hne (by simpa [hb] using hsel)⟩
/-- Explicit mod-`25` polarized `U(3)` Selmer class of exact additive order `25`. -/
theorem selmerClassMod25_exact_order_25 :
    let s : groundSelmerSubmodMod25 :=
      ⟨cohomologyClassLM polarizedPairMod25 selmerCocycleMod25,
        selmerCocycleMod25_nonzero_and_selmer.2.2.1⟩
    (Submodule.span (ZMod 25) {s}).annihilator = ⊥ ∧ addOrderOf s = 25 ∧
    Nat.card (Submodule.span (ZMod 25) {s}) = 25 ∧ 25 ≤ Nat.card groundSelmerSubmodMod25 := by
  let P5 := residualPair 5 2 (by decide) polarizedPairMod25
  have hH0_5 (y : Fin 2 → ZMod 5) (hy : ∀ g, (P5.repTwo g - P5.charOne g • 1).mulVec y = 0) :
      y = 0 := by
    let g₀ : borelSubmonoid (ZMod 25) := mkBorelElem ⟨2, 13, by decide, by decide⟩ 0
    refine mulVec_eq_zero_of_isUnit_det (IsUnit.of_mul_eq_one (3 : ZMod 5) ?_) (hy g₀)
    rw [Matrix.det_fin_two]
    simp only [Fin.isValue, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      mul_zero, sub_zero, one_ne_zero]
    decide
  have hm := selmerClass_annihilator_and_order_zmod_pow (p := 5) (m := 2) (by decide) (by decide)
    polarizedPairMod25 selmerCocycleMod25 selmerCocycleMod25_nonzero_and_selmer.2.2.1 hH0_5
    hncob_mod5
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2 Subtype.finite⟩
/-- Closed `0`-binder resonant `(Φ, N)`-extension over `ℚ` (`q_v = 2`, `Φ₂ = diag(3, 2)`). -/
def steinbergResonantRat : SteinbergPhiNExt ℚ := ⟨2, matTwo 3 0 0 2, 1, ![0, 0], 0, ![0, 1]⟩
/-- Closed `0`-binder resonant `3 × 3` Steinberg `(Φ, N)`-extension over `ℚ` (`N₂ ≠ 0`). -/
def steinbergResonantFullRat : SteinbergPhiNExt ℚ :=
  ⟨2, matTwo 4 0 0 2, 1, ![0, 0], matTwo 0 1 0 0, ![0, 1]⟩
/-- Sharpness (i): Steinberg resonance yields a ramified cocycle and irreducible `monoOff`. -/
theorem sharp_steinbergResonance_ramified : (steinbergResonantRat.frobTwo -
      ((steinbergResonantRat.normQ : ℚ) * steinbergResonantRat.frobOne) •
        (1 : Matrix (Fin 2) (Fin 2) ℚ)).det = 0 ∧
    (∃ (hInt : IsPhiNIntertwined steinbergResonantRat)
        (hNil : phiNFullMono steinbergResonantRat ^ 2 = 0),
      cohomologyClassLM (phiNWeilPair steinbergResonantRat hInt hNil)
        ⟨phiNWeilCocycle steinbergResonantRat hInt hNil,
          (phiNWeilCocycle_mem_and_inertia steinbergResonantRat hInt hNil).1⟩ ∉
        urLocalH1f (phiNWeilPair steinbergResonantRat hInt hNil)
          (weilInertiaSet steinbergResonantRat.normQ)) ∧
    IsPhiNIntertwined steinbergResonantFullRat ∧
    (∀ x : Fin 2 → ℚ, (gaugeShiftPhiN steinbergResonantFullRat x).monoOff ≠ 0) := by
  have hInt1 : IsPhiNIntertwined steinbergResonantRat :=
    (isPhiNIntertwined_iff steinbergResonantRat).mpr ⟨by simp [steinbergResonantRat],
      ext_vecTwo (by norm_num [steinbergResonantRat, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
        (by norm_num [steinbergResonantRat, Matrix.mulVec, dotProduct, Fin.sum_univ_two])⟩
  have hNil1 : phiNFullMono steinbergResonantRat ^ 2 = 0 := by
    rw [sq, phiNFullMono, steinbergResonantRat, upperExtMat_mul]
    exact ext_matThree (by simp [upperExtMat]) (by simp [upperExtMat]) (by simp [upperExtMat])
      (by simp [upperExtMat]) (by simp [upperExtMat]) (by simp [upperExtMat])
      (by simp [upperExtMat]) (by simp [upperExtMat]) (by simp [upperExtMat])
  refine ⟨by norm_num [Matrix.det_fin_two, steinbergResonantRat], ⟨hInt1, hNil1, ?_⟩,
    (isPhiNIntertwined_iff steinbergResonantFullRat).mpr ⟨ext_matTwo
      (by norm_num [steinbergResonantFullRat, matTwo, Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [steinbergResonantFullRat, matTwo, Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [steinbergResonantFullRat, matTwo, Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [steinbergResonantFullRat, matTwo, Matrix.mul_apply, Fin.sum_univ_two]),
     ext_vecTwo
      (by norm_num [steinbergResonantFullRat, matTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (by norm_num [steinbergResonantFullRat, matTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two])⟩,
    fun x hx ↦ ?_⟩
  · rw [(mem_urLocalH1f_iff _ _ _).1, Submodule.mem_sup]
    rintro ⟨u₁, hu₁, _, ⟨x, rfl⟩, hsum⟩
    have hu1_0 := congrFun (hu₁.2 ⟨1, 0⟩ (rfl : (⟨1, 0⟩ : WeilMonoid 2) ∈ weilInertiaSet 2)) 1
    have hsum_1 := congrFun (congrFun hsum ⟨1, 0⟩) 1
    have hcoc_1 : phiNWeilCocycle steinbergResonantRat hInt1 hNil1 ⟨1, 0⟩ 1 = 1 := by
      rw [(phiNWeilCocycle_mem_and_inertia steinbergResonantRat hInt1 hNil1).2]
      norm_num [steinbergResonantRat]
    have hcob_1 : coboundaryVec (phiNWeilPair steinbergResonantRat hInt1 hNil1) x ⟨1, 0⟩ 1 = 0 := by
      rw [phiNWeilPair_coboundary_inertia]
      simp [steinbergResonantRat]
    simp only [Pi.add_apply, hu1_0, hcob_1, hcoc_1] at hsum_1
    norm_num at hsum_1
  · have hx1 := congrFun hx 1
    dsimp only [gaugeShiftPhiN, steinbergResonantFullRat, matTwo, Matrix.mulVec, dotProduct,
      Pi.add_apply, Pi.zero_apply] at hx1
    norm_num [Fin.sum_univ_two] at hx1
/-- Closed `0`-binder supercritical-weight `FilteredPhiExt` producer at `p = 3`. -/
def flSupercriticalP3 : FilteredPhiExt ℚ := ⟨3, matTwo 2 0 0 5, 3, ![1, 0], ![0, 1], 2, 1, 2⟩
/-- Sharpness (ii): at `p = 3`, supercritical gap `2 ≥ 3 - 1` violates Fontaine–Laffaille window. -/
theorem sharp_supercriticalWeight_window :
    flSupercriticalP3.weightOne - flSupercriticalP3.weightsTwo 0 ≥
      (flSupercriticalP3.primeP : ℤ) - 1 ∧
    ¬ inFontaineLaffailleWindow flSupercriticalP3.primeP
      flSupercriticalP3.weightsTwo flSupercriticalP3.weightOne ∧
    ∀ (w : Fin 2 → ℤ) (w₃ : ℤ), w 0 ≠ w 1 → w 0 ≠ w₃ → w 1 ≠ w₃ →
      ¬ inFontaineLaffailleWindow 3 w w₃ := by
  refine ⟨by decide, fun hwin ↦ by norm_num [inFontaineLaffailleWindow, flSupercriticalP3] at hwin,
    fun w w₃ h01 h03 h13 hwin ↦ ?_⟩
  have hb := hwin.2
  have hM0 := (le_max_left (w 0) (w 1)).trans (le_max_left _ w₃)
  have hM1 := (le_max_right (w 0) (w 1)).trans (le_max_left _ w₃)
  have hM3 := le_max_right (max (w 0) (w 1)) w₃
  have hm0 := (min_le_left (min (w 0) (w 1)) w₃).trans (min_le_left _ _)
  have hm1 := (min_le_left (min (w 0) (w 1)) w₃).trans (min_le_right _ _)
  have hm3 := min_le_right (min (w 0) (w 1)) w₃
  omega
/-- Closed `0`-binder negative-jump `FilteredPhiExt` producer over `ℚ` (`w₃ = 0 < w₀ < w₁`). -/
def flNegativeJumpRat : FilteredPhiExt ℚ := ⟨5, matTwo 2 0 0 3, 1, ![1, 1], ![1, 2], 0, 3, 0⟩
/-- Ground slope-balance evaluations for `flSupercriticalP3` and `flNegativeJumpRat`. -/
theorem flNegativeJumpRat_slopeBalanced : IsSlopeBalancedExt flSupercriticalP3 ∧
    IsSlopeBalancedExt flNegativeJumpRat ∧ flNegativeJumpRat.primeP = 5 :=
  ⟨⟨by decide, rfl⟩, ⟨by decide, rfl⟩, rfl⟩
/-- Sharpness (iii): negative Hodge–Tate jumps `w₃ < w 0 < w 1` force crystalline `finrank = 0`. -/
theorem sharp_negativeJump_ext_zero :
    (∀ {K : Type} [Field K] {Phi2 : Matrix (Fin 2) (Fin 2) K} {phi1 : K}
        {w : Fin 2 → ℤ} {w₃ : ℤ}, w₃ < w 0 → w 0 < w 1 →
        IsUnit (Phi2 - phi1 • (1 : Matrix (Fin 2) (Fin 2) K)).det →
        FiniteDimensional K ((Fin 2 → K) ⧸ crisCoboundarySubmod Phi2 phi1 w w₃) ∧
        Module.finrank K ((Fin 2 → K) ⧸ crisCoboundarySubmod Phi2 phi1 w w₃) = 0) ∧
    FiniteDimensional ℚ ((Fin 2 → ℚ) ⧸ crisCoboundarySubmod flNegativeJumpRat.phiTwo
      flNegativeJumpRat.phiOne flNegativeJumpRat.weightsTwo flNegativeJumpRat.weightOne) ∧
    Module.finrank ℚ ((Fin 2 → ℚ) ⧸ crisCoboundarySubmod flNegativeJumpRat.phiTwo
      flNegativeJumpRat.phiOne flNegativeJumpRat.weightsTwo flNegativeJumpRat.weightOne) = 0 := by
  have hgen {K : Type} [Field K] {Phi2 : Matrix (Fin 2) (Fin 2) K} {phi1 : K}
      {w : Fin 2 → ℤ} {w₃ : ℤ} (hw30 : w₃ < w 0) (hw01 : w 0 < w 1)
      (hunit : IsUnit (Phi2 - phi1 • (1 : Matrix (Fin 2) (Fin 2) K)).det) :
      FiniteDimensional K ((Fin 2 → K) ⧸ crisCoboundarySubmod Phi2 phi1 w w₃) ∧
      Module.finrank K ((Fin 2 → K) ⧸ crisCoboundarySubmod Phi2 phi1 w w₃) = 0 := by
    refine ⟨inferInstance, ?_⟩
    rw [(finrank_crystallineExt_eq_jumps w w₃ hunit).2.2.2,
      (finrank_crystallineExt_eq_jumps w w₃ hunit).1]
    simp [not_lt.mpr hw30.le, not_lt.mpr (hw30.trans hw01).le]
  have hrat := hgen (Phi2 := flNegativeJumpRat.phiTwo) (phi1 := flNegativeJumpRat.phiOne)
    (w := flNegativeJumpRat.weightsTwo) (w₃ := flNegativeJumpRat.weightOne) (by decide) (by decide)
    (IsUnit.of_mul_eq_one (1 / 2 : ℚ) (by norm_num [Matrix.det_fin_two, flNegativeJumpRat, matTwo]))
  exact ⟨hgen, hrat.1, hrat.2⟩
end GroundAndSharpness
end NumberTheory.GaloisDeformation.PolarizedExtU3
