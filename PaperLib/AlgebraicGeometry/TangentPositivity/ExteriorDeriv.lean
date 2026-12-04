/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.Algebra.CharP.Frobenius.PowRingHom
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import PaperLib.AlgebraicGeometry.TangentPositivity.BoundedComplex

/-!
# Canonical Exterior Derivative and Frobenius De Rham Complex

This module constructs the canonical algebraic exterior derivative on the exterior algebra of
Kähler differentials `ExteriorAlgebra A Ω[A⁄R]` for an arbitrary commutative `R`-algebra `A`,
together with the Frobenius-pushed de Rham complex in prime characteristic `p`:

1. **Canonical exterior derivative (`ExtDeriv`)**:
   - `parityInv`: the parity involution `ι ω ↦ -ι ω` on `ExteriorAlgebra A Ω[A⁄R]`.
   - `extDerivOne`: the degree-1 exterior derivative `a • D b ↦ ι(D a) * ι(D b)`, constructed via
     `KaehlerDifferential.quotKerTotalEquiv`.
   - `extDerivAlg`: the canonical graded derivation on `ExteriorAlgebra A Ω[A⁄R]`, constructed via
     the graded dual-number algebra, satisfying `d² = 0`, graded Leibniz rule, degree shift
     `⋀^q → ⋀^(q + 1)`, functorial naturality under `extAlgMap`, and `p`-th power linearity in
     characteristic `p`.
   - `extDeriv`, `extWedge`, `extPowerMap`: the restrictions to `⋀[A]^q Ω[A⁄R]`.
2. **Frobenius pushforward complex (`FrobComplex`)**:
   - `FrobMod p k A M`: structure equipping an `A`-module `M` with `a •_F m = a ^ p • m`, valid for
     any `k`-algebra `A` (including the zero ring) when `CharP k p`.
   - `frobExtDeriv`, `frobDeRhamComplex`, `zeroDiffOmegaComplex`, `zeroDiffOmegaCohomEquiv`.
-/

public section

open scoped ExteriorAlgebra

universe u

namespace AlgebraicGeometry

noncomputable section

/-! ### Section 1: Canonical Exterior Derivative on `ExteriorAlgebra A Ω[A⁄R]` -/

section ExtDeriv

variable (R : Type u) (A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- The parity involution `σ : ExteriorAlgebra A Ω[A⁄R] →ₐ[A] ExteriorAlgebra A Ω[A⁄R]` sending
each 1-form `ι ω` to `-ι ω`. -/
def parityInv : ExteriorAlgebra A Ω[A⁄R] →ₐ[A] ExteriorAlgebra A Ω[A⁄R] :=
  ExteriorAlgebra.lift A ⟨-(ExteriorAlgebra.ι A), fun m ↦ by
    simp only [LinearMap.neg_apply, neg_mul_neg, ExteriorAlgebra.ι_sq_zero]⟩

@[simp]
lemma parityInv_ι (ω : Ω[A⁄R]) :
    parityInv R A (ExteriorAlgebra.ι A ω) = -ExteriorAlgebra.ι A ω := by
  simp [parityInv]

lemma parityInv_algebraMap (a : A) :
    parityInv R A (algebraMap A (ExteriorAlgebra A Ω[A⁄R]) a) =
      algebraMap A (ExteriorAlgebra A Ω[A⁄R]) a :=
  AlgHom.commutes (parityInv R A) a

@[simp]
lemma parityInv_parityInv (x : ExteriorAlgebra A Ω[A⁄R]) :
    parityInv R A (parityInv R A x) = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => simp
  | ι ω => simp
  | mul x y hx hy => simp [map_mul, hx, hy]
  | add x y hx hy => simp [map_add, hx, hy]

lemma ι_mul_eq_parityInv_mul_ι (ω : Ω[A⁄R]) (x : ExteriorAlgebra A Ω[A⁄R]) :
    ExteriorAlgebra.ι A ω * x = parityInv R A x * ExteriorAlgebra.ι A ω := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => simp [Algebra.commutes]
  | ι η =>
    rw [parityInv_ι, neg_mul]
    exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap ω η)
  | mul x y hx hy =>
    rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc, map_mul]
  | add x y hx hy =>
    rw [mul_add, hx, hy, map_add, add_mul]

lemma mul_mem_exteriorPower {p q : ℕ} {x y : ExteriorAlgebra A Ω[A⁄R]}
    (hx : x ∈ ⋀[A]^p Ω[A⁄R]) (hy : y ∈ ⋀[A]^q Ω[A⁄R]) :
    x * y ∈ ⋀[A]^(p + q) Ω[A⁄R] := by
  rw [ExteriorAlgebra.exteriorPower] at hx hy ⊢
  rw [pow_add]
  exact Submodule.mul_mem_mul hx hy

lemma parityInv_of_mem_exteriorPower {q : ℕ} {x : ExteriorAlgebra A Ω[A⁄R]}
    (hx : x ∈ ⋀[A]^q Ω[A⁄R]) :
    parityInv R A x = (-1 : ℤ) ^ q • x := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    induction q with
    | zero =>
      simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil, map_one, pow_zero,
        one_zsmul]
    | succ q ih =>
      rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, parityInv_ι, ih (Matrix.vecTail v),
        neg_mul, mul_smul_comm, pow_succ', neg_one_mul, neg_zsmul]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, hy, hz, smul_add]
  | smul a y _ hy =>
    rw [map_smul, hy, smul_comm]

lemma mem_exteriorPower_two_mul_ι_comm {x : ExteriorAlgebra A Ω[A⁄R]}
    (hx : x ∈ ⋀[A]^2 Ω[A⁄R]) (ω : Ω[A⁄R]) :
    x * ExteriorAlgebra.ι A ω = ExteriorAlgebra.ι A ω * x := by
  rw [ι_mul_eq_parityInv_mul_ι, parityInv_of_mem_exteriorPower R A hx]
  norm_num

/-- Auxiliary `R`-linear map `(A →₀ A) →ₗ[R] ExteriorAlgebra A Ω[A⁄R]` sending `a • [b]` to
`ι(D a) * ι(D b)`. -/
private def d1Finsupp : (A →₀ A) →ₗ[R] ExteriorAlgebra A Ω[A⁄R] :=
  Finsupp.lsum R fun b ↦
    { toFun a := ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) *
        ExteriorAlgebra.ι A (KaehlerDifferential.D R A b)
      map_add' a₁ a₂ := by rw [map_add, map_add, add_mul]
      map_smul' r a := by
        rw [(KaehlerDifferential.D R A).map_smul, LinearMap.map_smul_of_tower, smul_mul_assoc,
          RingHom.id_apply] }

private lemma d1Finsupp_single (b a : A) :
    d1Finsupp R A (Finsupp.single b a) =
      ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) *
        ExteriorAlgebra.ι A (KaehlerDifferential.D R A b) := by
  simp [d1Finsupp]

private lemma d1Finsupp_kerTotal (z : A →₀ A) (hz : z ∈ KaehlerDifferential.kerTotal R A) :
    d1Finsupp R A z = 0 := by
  rw [KaehlerDifferential.kerTotal] at hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    rcases hy with (⟨⟨x₁, x₂⟩, rfl⟩ | ⟨⟨x₁, x₂⟩, rfl⟩) | ⟨r, rfl⟩
    · simp only [map_sub, map_add, d1Finsupp_single, Derivation.map_one_eq_zero, map_zero,
        zero_mul, add_zero, sub_self]
    · simp only [map_sub, map_add, d1Finsupp_single, Derivation.map_one_eq_zero, map_zero,
        zero_mul, sub_zero]
      exact ExteriorAlgebra.ι_add_mul_swap _ _
    · simp only [d1Finsupp_single, Derivation.map_one_eq_zero, map_zero, zero_mul]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a y hy _ =>
    clear ‹d1Finsupp R A y = 0›
    revert a
    induction hy using Submodule.span_induction with
    | mem w hw =>
      intro a
      rcases hw with (⟨⟨x₁, x₂⟩, rfl⟩ | ⟨⟨x₁, x₂⟩, rfl⟩) | ⟨r, rfl⟩
      · simp only [smul_sub, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one, map_sub,
          map_add, d1Finsupp_single, mul_add, sub_self]
      · simp only [smul_sub, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one, map_sub,
          map_add, d1Finsupp_single, Derivation.leibniz, LinearMap.map_smul, add_mul,
          mul_add, smul_mul_assoc, mul_smul_comm]
        abel_nf
        rw [← smul_add]
        have hswap : ExteriorAlgebra.ι A (KaehlerDifferential.D R A x₂) *
            ExteriorAlgebra.ι A (KaehlerDifferential.D R A x₁) +
            ExteriorAlgebra.ι A (KaehlerDifferential.D R A x₁) *
            ExteriorAlgebra.ι A (KaehlerDifferential.D R A x₂) = 0 :=
          ExteriorAlgebra.ι_add_mul_swap _ _
        rw [add_comm (ExteriorAlgebra.ι A (KaehlerDifferential.D R A x₁) * _), hswap, smul_zero]
      · simp only [Finsupp.smul_single, smul_eq_mul, mul_one, d1Finsupp_single,
          Derivation.map_algebraMap, map_zero, mul_zero]
    | zero => intro a; rw [smul_zero, map_zero]
    | add u v _ _ hu hv => intro a; rw [smul_add, map_add, hu, hv, add_zero]
    | smul b u _ hu => intro a; rw [smul_comm, ← mul_smul]; exact hu (b * a)

/-- The degree-1 exterior derivative `d₁ : Ω[A⁄R] →ₗ[R] ExteriorAlgebra A Ω[A⁄R]` sending
`a • D b ↦ ι(D a) * ι(D b)`. -/
def extDerivOne : Ω[A⁄R] →ₗ[R] ExteriorAlgebra A Ω[A⁄R] :=
  ((KaehlerDifferential.kerTotal R A).restrictScalars R).liftQ (d1Finsupp R A)
    (fun z hz ↦ LinearMap.mem_ker.mpr (d1Finsupp_kerTotal R A z hz)) ∘ₗ
    (KaehlerDifferential.quotKerTotalEquiv R A).symm.toLinearMap.restrictScalars R

@[simp]
lemma extDerivOne_smul_D (a b : A) :
    extDerivOne R A (a • KaehlerDifferential.D R A b) =
      ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) *
        ExteriorAlgebra.ι A (KaehlerDifferential.D R A b) := by
  have hmk : (KaehlerDifferential.quotKerTotalEquiv R A).symm (a • KaehlerDifferential.D R A b) =
      Submodule.Quotient.mk (Finsupp.single b a) := by
    apply (KaehlerDifferential.quotKerTotalEquiv R A).injective
    rw [LinearEquiv.apply_symm_apply]
    simp [KaehlerDifferential.quotKerTotalEquiv]
  change ((KaehlerDifferential.kerTotal R A).restrictScalars R).liftQ (d1Finsupp R A)
      (fun z hz ↦ LinearMap.mem_ker.mpr (d1Finsupp_kerTotal R A z hz))
      ((KaehlerDifferential.quotKerTotalEquiv R A).symm (a • KaehlerDifferential.D R A b)) = _
  rw [hmk]
  exact d1Finsupp_single R A b a

@[simp]
lemma extDerivOne_D (b : A) :
    extDerivOne R A (KaehlerDifferential.D R A b) = 0 := by
  rw [← one_smul A (KaehlerDifferential.D R A b), extDerivOne_smul_D,
    Derivation.map_one_eq_zero, map_zero, zero_mul]

lemma extDerivOne_smul (a : A) (ω : Ω[A⁄R]) :
    extDerivOne R A (a • ω) =
      ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) * ExteriorAlgebra.ι A ω +
        a • extDerivOne R A ω := by
  have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  revert a
  induction hω using Submodule.span_induction with
  | mem y hy =>
    intro a
    obtain ⟨b, rfl⟩ := hy
    rw [extDerivOne_smul_D, extDerivOne_D, smul_zero, add_zero]
  | zero => intro a; simp
  | add x y _ _ hx hy =>
    intro a
    rw [smul_add, map_add, hx a, hy a, map_add, mul_add, map_add, smul_add]; abel
  | smul b x _ hx =>
    intro a
    rw [smul_smul, hx (a * b), Derivation.leibniz, map_add, add_mul, map_smul, map_smul,
      smul_mul_assoc, smul_mul_assoc, hx b, smul_add, smul_smul, mul_comm a b,
      LinearMap.map_smul (ExteriorAlgebra.ι A) b x, mul_smul_comm]
    abel

lemma extDerivOne_mem_exteriorPower_two (ω : Ω[A⁄R]) :
    extDerivOne R A ω ∈ ⋀[A]^2 Ω[A⁄R] := by
  have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, rfl⟩ := hy
    rw [extDerivOne_D]; exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [extDerivOne_smul]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ a hx)
    have h1 : ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) ∈ ⋀[A]^1 Ω[A⁄R] :=
      TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _
    have h2 : ExteriorAlgebra.ι A x ∈ ⋀[A]^1 Ω[A⁄R] :=
      TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _
    exact mul_mem_exteriorPower R A h1 h2

/-- Graded dual-number algebra over `ExteriorAlgebra A Ω[A⁄R]`, with multiplication
`(x₁, y₁) * (x₂, y₂) = (x₁ * x₂, y₁ * x₂ + parityInv x₁ * y₂)`. -/
@[ext]
private structure GradedDual where
  fst : ExteriorAlgebra A Ω[A⁄R]
  snd : ExteriorAlgebra A Ω[A⁄R]

private instance : AddCommGroup (GradedDual R A) where
  add p q := ⟨p.fst + q.fst, p.snd + q.snd⟩
  zero := ⟨0, 0⟩
  neg p := ⟨-p.fst, -p.snd⟩
  sub p q := ⟨p.fst - q.fst, p.snd - q.snd⟩
  nsmul n p := ⟨n • p.fst, n • p.snd⟩
  zsmul z p := ⟨z • p.fst, z • p.snd⟩
  add_assoc a b c := GradedDual.ext (add_assoc a.fst b.fst c.fst) (add_assoc a.snd b.snd c.snd)
  zero_add a := GradedDual.ext (zero_add a.fst) (zero_add a.snd)
  add_zero a := GradedDual.ext (add_zero a.fst) (add_zero a.snd)
  nsmul_zero a := GradedDual.ext (zero_nsmul a.fst) (zero_nsmul a.snd)
  nsmul_succ n a := GradedDual.ext (succ_nsmul a.fst n) (succ_nsmul a.snd n)
  zsmul_zero' a := GradedDual.ext (SubNegMonoid.zsmul_zero' a.fst) (SubNegMonoid.zsmul_zero' a.snd)
  zsmul_succ' n a :=
    GradedDual.ext (SubNegMonoid.zsmul_succ' n a.fst) (SubNegMonoid.zsmul_succ' n a.snd)
  zsmul_neg' n a :=
    GradedDual.ext (SubNegMonoid.zsmul_neg' n a.fst) (SubNegMonoid.zsmul_neg' n a.snd)
  neg_add_cancel a := GradedDual.ext (neg_add_cancel a.fst) (neg_add_cancel a.snd)
  add_comm a b := GradedDual.ext (add_comm a.fst b.fst) (add_comm a.snd b.snd)
  sub_eq_add_neg a b := GradedDual.ext (sub_eq_add_neg a.fst b.fst) (sub_eq_add_neg a.snd b.snd)

private instance : Ring (GradedDual R A) where
  one := ⟨1, 0⟩
  mul p q := ⟨p.fst * q.fst, p.snd * q.fst + parityInv R A p.fst * q.snd⟩
  left_distrib a b c := GradedDual.ext (mul_add a.fst b.fst c.fst) (by
    change a.snd * (b.fst + c.fst) + parityInv R A a.fst * (b.snd + c.snd) =
      (a.snd * b.fst + parityInv R A a.fst * b.snd) +
      (a.snd * c.fst + parityInv R A a.fst * c.snd)
    simp only [mul_add]; abel)
  right_distrib a b c := GradedDual.ext (add_mul a.fst b.fst c.fst) (by
    change (a.snd + b.snd) * c.fst + parityInv R A (a.fst + b.fst) * c.snd =
      (a.snd * c.fst + parityInv R A a.fst * c.snd) +
      (b.snd * c.fst + parityInv R A b.fst * c.snd)
    simp only [add_mul, map_add]; abel)
  zero_mul a := GradedDual.ext (zero_mul a.fst) (by
    change 0 * a.fst + parityInv R A 0 * a.snd = 0
    rw [zero_mul, map_zero, zero_mul, add_zero])
  mul_zero a := GradedDual.ext (mul_zero a.fst) (by
    change a.snd * 0 + parityInv R A a.fst * 0 = 0
    rw [mul_zero, mul_zero, add_zero])
  mul_assoc a b c := GradedDual.ext (mul_assoc a.fst b.fst c.fst) (by
    change (a.snd * b.fst + parityInv R A a.fst * b.snd) * c.fst +
        parityInv R A (a.fst * b.fst) * c.snd =
      a.snd * (b.fst * c.fst) +
        parityInv R A a.fst * (b.snd * c.fst + parityInv R A b.fst * c.snd)
    simp only [add_mul, mul_add, map_mul, mul_assoc]; abel)
  one_mul a := GradedDual.ext (one_mul a.fst) (by
    change 0 * a.fst + parityInv R A 1 * a.snd = a.snd
    rw [zero_mul, zero_add, map_one, one_mul])
  mul_one a := GradedDual.ext (mul_one a.fst) (by
    change a.snd * 1 + parityInv R A a.fst * 0 = a.snd
    rw [mul_one, mul_zero, add_zero])

private def gradedDualAlgebraMap : A →+* GradedDual R A where
  toFun a := ⟨algebraMap A _ a, ExteriorAlgebra.ι A (KaehlerDifferential.D R A a)⟩
  map_one' := GradedDual.ext (map_one _) (by
    change ExteriorAlgebra.ι A (KaehlerDifferential.D R A 1) = 0
    rw [Derivation.map_one_eq_zero, map_zero])
  map_mul' a b := GradedDual.ext (map_mul _ _ _) (by
    change ExteriorAlgebra.ι A (KaehlerDifferential.D R A (a * b)) =
      ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) * algebraMap A _ b +
        parityInv R A (algebraMap A _ a) * ExteriorAlgebra.ι A (KaehlerDifferential.D R A b)
    rw [Derivation.leibniz, map_add, LinearMap.map_smul, LinearMap.map_smul, parityInv_algebraMap,
      Algebra.smul_def, Algebra.smul_def, Algebra.commutes b, add_comm])
  map_zero' := GradedDual.ext (map_zero _) (by
    change ExteriorAlgebra.ι A (KaehlerDifferential.D R A 0) = 0
    rw [map_zero, map_zero])
  map_add' a b := GradedDual.ext (map_add _ _ _) (by
    change ExteriorAlgebra.ι A (KaehlerDifferential.D R A (a + b)) =
      ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) +
        ExteriorAlgebra.ι A (KaehlerDifferential.D R A b)
    rw [map_add, map_add])

private instance : Algebra A (GradedDual R A) :=
  (gradedDualAlgebraMap R A).toAlgebra' fun a p ↦ by
    refine GradedDual.ext (Algebra.commutes a p.fst) ?_
    change ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) * p.fst +
        parityInv R A (algebraMap A _ a) * p.snd =
      p.snd * algebraMap A _ a +
        parityInv R A p.fst * ExteriorAlgebra.ι A (KaehlerDifferential.D R A a)
    rw [parityInv_algebraMap, ι_mul_eq_parityInv_mul_ι, Algebra.commutes a p.snd, add_comm]

/-- The algebra homomorphism `ExteriorAlgebra A Ω[A⁄R] →ₐ[A] GradedDual R A` packaging `id` and the
canonical exterior derivative `d`. -/
private def extDerivDualLift : ExteriorAlgebra A Ω[A⁄R] →ₐ[A] GradedDual R A :=
  ExteriorAlgebra.lift A
    ⟨{ toFun ω := ⟨ExteriorAlgebra.ι A ω, extDerivOne R A ω⟩
       map_add' ω₁ ω₂ := GradedDual.ext (map_add _ _ _) (map_add _ _ _)
       map_smul' a ω := by
         change GradedDual.mk (ExteriorAlgebra.ι A (a • ω)) (extDerivOne R A (a • ω)) =
           gradedDualAlgebraMap R A a * GradedDual.mk (ExteriorAlgebra.ι A ω) (extDerivOne R A ω)
         refine GradedDual.ext ?_ ?_
         · change ExteriorAlgebra.ι A (a • ω) = algebraMap A _ a * ExteriorAlgebra.ι A ω
           rw [LinearMap.map_smul, Algebra.smul_def]
         · change extDerivOne R A (a • ω) =
             ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) * ExteriorAlgebra.ι A ω +
               parityInv R A (algebraMap A _ a) * extDerivOne R A ω
           rw [extDerivOne_smul, parityInv_algebraMap, Algebra.smul_def] },
     fun ω ↦ by
       refine GradedDual.ext (ExteriorAlgebra.ι_sq_zero ω) ?_
       change extDerivOne R A ω * ExteriorAlgebra.ι A ω +
           parityInv R A (ExteriorAlgebra.ι A ω) * extDerivOne R A ω = 0
       rw [parityInv_ι, neg_mul,
         mem_exteriorPower_two_mul_ι_comm R A (extDerivOne_mem_exteriorPower_two R A ω),
         add_neg_cancel]⟩

private lemma extDerivDualLift_fst (x : ExteriorAlgebra A Ω[A⁄R]) :
    (extDerivDualLift R A x).fst = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [AlgHom.commutes]; rfl
  | ι ω =>
    simp [extDerivDualLift]
  | mul x y hx hy =>
    rw [map_mul]
    exact congrArg₂ (· * ·) hx hy
  | add x y hx hy =>
    rw [map_add]
    exact congrArg₂ (· + ·) hx hy

/-- The canonical exterior derivative `d : ExteriorAlgebra A Ω[A⁄R] →ₗ[R] ExteriorAlgebra A Ω[A⁄R]`,
defined for any commutative `R`-algebra `A`. -/
def extDerivAlg : ExteriorAlgebra A Ω[A⁄R] →ₗ[R] ExteriorAlgebra A Ω[A⁄R] where
  toFun x := (extDerivDualLift R A x).snd
  map_add' x y := by rw [map_add]; rfl
  map_smul' r x := by
    have hr : r • x = algebraMap A _ (algebraMap R A r) * x := by
      rw [← Algebra.smul_def, algebraMap_smul]
    rw [hr, map_mul, AlgHom.commutes, RingHom.id_apply]
    change (gradedDualAlgebraMap R A (algebraMap R A r) * extDerivDualLift R A x).snd = _
    change ExteriorAlgebra.ι A (KaehlerDifferential.D R A (algebraMap R A r)) *
        (extDerivDualLift R A x).fst +
      parityInv R A (algebraMap A _ (algebraMap R A r)) * (extDerivDualLift R A x).snd = _
    rw [Derivation.map_algebraMap, map_zero, zero_mul, zero_add, parityInv_algebraMap,
      ← Algebra.smul_def, algebraMap_smul]

@[simp]
lemma extDerivAlg_algebraMap (a : A) :
    extDerivAlg R A (algebraMap A (ExteriorAlgebra A Ω[A⁄R]) a) =
      ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) := by
  change (extDerivDualLift R A (algebraMap A _ a)).snd = _
  rw [AlgHom.commutes]
  rfl

@[simp]
lemma extDerivAlg_ι (ω : Ω[A⁄R]) :
    extDerivAlg R A (ExteriorAlgebra.ι A ω) = extDerivOne R A ω := by
  change (extDerivDualLift R A (ExteriorAlgebra.ι A ω)).snd = _
  simp [extDerivDualLift]

lemma extDerivAlg_mul (x y : ExteriorAlgebra A Ω[A⁄R]) :
    extDerivAlg R A (x * y) =
      extDerivAlg R A x * y + parityInv R A x * extDerivAlg R A y := by
  change (extDerivDualLift R A (x * y)).snd = _
  rw [map_mul]
  change (extDerivDualLift R A x).snd * (extDerivDualLift R A y).fst +
      parityInv R A (extDerivDualLift R A x).fst * (extDerivDualLift R A y).snd = _
  rw [extDerivDualLift_fst, extDerivDualLift_fst]
  rfl

lemma extDerivAlg_smul (a : A) (x : ExteriorAlgebra A Ω[A⁄R]) :
    extDerivAlg R A (a • x) =
      ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) * x + a • extDerivAlg R A x := by
  rw [Algebra.smul_def, extDerivAlg_mul, extDerivAlg_algebraMap, parityInv_algebraMap,
    ← Algebra.smul_def]

lemma extDerivAlg_mem_exteriorPower {q : ℕ} {x : ExteriorAlgebra A Ω[A⁄R]}
    (hx : x ∈ ⋀[A]^q Ω[A⁄R]) :
    extDerivAlg R A x ∈ ⋀[A]^(q + 1) Ω[A⁄R] := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    induction q with
    | zero =>
      simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil]
      rw [show (1 : ExteriorAlgebra A Ω[A⁄R]) = algebraMap A _ 1 from (map_one _).symm,
        extDerivAlg_algebraMap, Derivation.map_one_eq_zero, map_zero]
      exact Submodule.zero_mem _
    | succ q ih =>
      rw [ExteriorAlgebra.ιMulti_succ_apply, extDerivAlg_mul, extDerivAlg_ι, parityInv_ι,
        neg_mul]
      refine Submodule.add_mem _ ?_ (Submodule.neg_mem _ ?_)
      · have h1 : extDerivOne R A (v 0) ∈ ⋀[A]^2 Ω[A⁄R] :=
          extDerivOne_mem_exteriorPower_two R A (v 0)
        have h2 : ExteriorAlgebra.ιMulti A q (Matrix.vecTail v) ∈ ⋀[A]^q Ω[A⁄R] :=
          ExteriorAlgebra.ιMulti_range A q ⟨_, rfl⟩
        have hmul := mul_mem_exteriorPower R A h1 h2
        rw [show 2 + q = q + 1 + 1 by omega] at hmul
        exact hmul
      · have h1 : ExteriorAlgebra.ι A (v 0) ∈ ⋀[A]^1 Ω[A⁄R] :=
          TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _
        have h2 : extDerivAlg R A (ExteriorAlgebra.ιMulti A q (Matrix.vecTail v)) ∈
            ⋀[A]^(q + 1) Ω[A⁄R] := ih (Matrix.vecTail v)
        have hmul := mul_mem_exteriorPower R A h1 h2
        rw [show 1 + (q + 1) = q + 1 + 1 by omega] at hmul
        exact hmul
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x hx_mem hx_ih =>
    rw [ExteriorAlgebra.ιMulti_span_fixedDegree] at hx_mem
    rw [extDerivAlg_smul]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ a hx_ih)
    have h1 : ExteriorAlgebra.ι A (KaehlerDifferential.D R A a) ∈ ⋀[A]^1 Ω[A⁄R] :=
      TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _
    have hmul := mul_mem_exteriorPower R A h1 hx_mem
    rw [show 1 + q = q + 1 by omega] at hmul
    exact hmul

lemma extDerivAlg_parityInv (x : ExteriorAlgebra A Ω[A⁄R]) :
    extDerivAlg R A (parityInv R A x) = -parityInv R A (extDerivAlg R A x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [parityInv_algebraMap, extDerivAlg_algebraMap, parityInv_ι, neg_neg]
  | ι ω =>
    rw [parityInv_ι, map_neg, extDerivAlg_ι,
      parityInv_of_mem_exteriorPower R A (extDerivOne_mem_exteriorPower_two R A ω)]
    norm_num
  | mul x y hx hy =>
    rw [map_mul, extDerivAlg_mul, hx, hy, extDerivAlg_mul, map_add, map_mul, map_mul,
      parityInv_parityInv, neg_mul, mul_neg, neg_add]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, map_add, neg_add]

@[simp]
lemma extDerivAlg_comp_extDerivAlg (x : ExteriorAlgebra A Ω[A⁄R]) :
    extDerivAlg R A (extDerivAlg R A x) = 0 := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [extDerivAlg_algebraMap, extDerivAlg_ι, extDerivOne_D]
  | ι ω =>
    rw [extDerivAlg_ι]
    have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hω using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      rw [extDerivOne_D, map_zero]
    | zero => rw [map_zero, map_zero]
    | add u v _ _ hu hv => rw [map_add, map_add, hu, hv, add_zero]
    | smul a u _ hu =>
      rw [extDerivOne_smul, map_add, extDerivAlg_mul, extDerivAlg_ι, extDerivOne_D, zero_mul,
        zero_add, parityInv_ι, neg_mul, extDerivAlg_ι, extDerivAlg_smul, hu, smul_zero, add_zero,
        neg_add_cancel]
  | mul x y hx hy =>
    rw [extDerivAlg_mul, map_add, extDerivAlg_mul, extDerivAlg_mul, hx, hy, zero_mul, mul_zero,
      zero_add, add_zero, extDerivAlg_parityInv, neg_mul, add_neg_cancel]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, add_zero]

/-- The functorial `R`-algebra map `ExteriorAlgebra A Ω[A⁄R] →ₐ[R] ExteriorAlgebra B Ω[B⁄R]`
induced by an `R`-algebra homomorphism `f : A →ₐ[R] B`. -/
def extAlgMap {B : Type u} [CommRing B] [Algebra R B] (f : A →ₐ[R] B) :
    ExteriorAlgebra A Ω[A⁄R] →ₐ[R] ExteriorAlgebra B Ω[B⁄R] :=
  let _ : Algebra A B := f.toRingHom.toAlgebra
  let _ : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let _ : Algebra A (ExteriorAlgebra B Ω[B⁄R]) :=
    ((algebraMap B (ExteriorAlgebra B Ω[B⁄R])).comp f.toRingHom).toAlgebra' fun a x ↦
      Algebra.commutes (f a) x
  let g : Ω[A⁄R] →ₗ[A] ExteriorAlgebra B Ω[B⁄R] :=
    { toFun ω := ExteriorAlgebra.ι B (KaehlerDifferential.map R R A B ω)
      map_add' ω₁ ω₂ := by rw [map_add, map_add]
      map_smul' a ω := by
        rw [LinearMap.map_smul, RingHom.id_apply]
        change ExteriorAlgebra.ι B (f a • KaehlerDifferential.map R R A B ω) =
          algebraMap B _ (f a) * ExteriorAlgebra.ι B (KaehlerDifferential.map R R A B ω)
        rw [LinearMap.map_smul, Algebra.smul_def] }
  let φ := ExteriorAlgebra.lift A ⟨g, fun ω ↦ ExteriorAlgebra.ι_sq_zero _⟩
  { toRingHom := φ.toRingHom
    commutes' r := by
      change φ (algebraMap A (ExteriorAlgebra A Ω[A⁄R]) (algebraMap R A r)) =
        algebraMap B (ExteriorAlgebra B Ω[B⁄R]) (algebraMap R B r)
      rw [AlgHom.commutes]
      change algebraMap B (ExteriorAlgebra B Ω[B⁄R]) (f (algebraMap R A r)) = _
      rw [f.commutes] }

@[simp]
lemma extAlgMap_algebraMap {B : Type u} [CommRing B] [Algebra R B] (f : A →ₐ[R] B) (a : A) :
    extAlgMap R A f (algebraMap A (ExteriorAlgebra A Ω[A⁄R]) a) =
      algebraMap B (ExteriorAlgebra B Ω[B⁄R]) (f a) := by
  let _ : Algebra A B := f.toRingHom.toAlgebra
  let _ : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let _ : Algebra A (ExteriorAlgebra B Ω[B⁄R]) :=
    ((algebraMap B (ExteriorAlgebra B Ω[B⁄R])).comp f.toRingHom).toAlgebra' fun a x ↦
      Algebra.commutes (f a) x
  simp only [extAlgMap, AlgHom.coe_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  rfl

@[simp]
lemma extAlgMap_ι {B : Type u} [CommRing B] [Algebra R B] (f : A →ₐ[R] B) (ω : Ω[A⁄R]) :
    let _ : Algebra A B := f.toRingHom.toAlgebra
    let _ : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
    extAlgMap R A f (ExteriorAlgebra.ι A ω) =
      ExteriorAlgebra.ι B (KaehlerDifferential.map R R A B ω) := by
  simp [extAlgMap]

lemma extAlgMap_smul {B : Type u} [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (a : A) (x : ExteriorAlgebra A Ω[A⁄R]) :
    extAlgMap R A f (a • x) = f a • extAlgMap R A f x := by
  rw [Algebra.smul_def, map_mul, extAlgMap_algebraMap, ← Algebra.smul_def]

lemma extAlgMap_ι_D {B : Type u} [CommRing B] [Algebra R B] (f : A →ₐ[R] B) (a : A) :
    extAlgMap R A f (ExteriorAlgebra.ι A (KaehlerDifferential.D R A a)) =
      ExteriorAlgebra.ι B (KaehlerDifferential.D R B (f a)) := by
  let _ : Algebra A B := f.toRingHom.toAlgebra
  let _ : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  rw [extAlgMap_ι, KaehlerDifferential.map_D]
  rfl

lemma extAlgMap_id (x : ExteriorAlgebra A Ω[A⁄R]) :
    extAlgMap R A (AlgHom.id R A) x = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => rw [extAlgMap_algebraMap]; rfl
  | ι ω =>
    have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hω using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      exact extAlgMap_ι_D R A (AlgHom.id R A) b
    | zero => rw [map_zero, map_zero]
    | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
    | smul a u _ hu =>
      rw [LinearMap.map_smul, extAlgMap_smul, hu]; rfl
  | mul x y hx hy => rw [map_mul, hx, hy]
  | add x y hx hy => rw [map_add, hx, hy]

lemma extAlgMap_comp {B C : Type u} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
    (f : A →ₐ[R] B) (g : B →ₐ[R] C) (x : ExteriorAlgebra A Ω[A⁄R]) :
    extAlgMap R A (g.comp f) x = extAlgMap R B g (extAlgMap R A f x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [extAlgMap_algebraMap, extAlgMap_algebraMap, extAlgMap_algebraMap]; rfl
  | ι ω =>
    have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hω using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      rw [extAlgMap_ι_D, extAlgMap_ι_D, extAlgMap_ι_D]; rfl
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | add u v _ _ hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
    | smul a u _ hu =>
      rw [LinearMap.map_smul, extAlgMap_smul, extAlgMap_smul, extAlgMap_smul, hu]; rfl
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

lemma extAlgMap_parityInv {B : Type u} [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (x : ExteriorAlgebra A Ω[A⁄R]) :
    extAlgMap R A f (parityInv R A x) = parityInv R B (extAlgMap R A f x) := by
  let _ : Algebra A B := f.toRingHom.toAlgebra
  let _ : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => rw [parityInv_algebraMap, extAlgMap_algebraMap, parityInv_algebraMap]
  | ι ω => rw [parityInv_ι, map_neg, extAlgMap_ι, parityInv_ι]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

lemma extAlgMap_extDerivAlg {B : Type u} [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (x : ExteriorAlgebra A Ω[A⁄R]) :
    extAlgMap R A f (extDerivAlg R A x) = extDerivAlg R B (extAlgMap R A f x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [extDerivAlg_algebraMap, extAlgMap_ι_D, extAlgMap_algebraMap, extDerivAlg_algebraMap]
  | ι ω =>
    have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hω using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      rw [extDerivAlg_ι, extDerivOne_D, map_zero, extAlgMap_ι_D, extDerivAlg_ι, extDerivOne_D]
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | add u v _ _ hu hv =>
      rw [map_add, map_add, map_add, map_add, map_add, hu, hv]
    | smul a u _ hu =>
      rw [LinearMap.map_smul, extDerivAlg_smul, map_add, map_mul, extAlgMap_ι_D, extAlgMap_smul,
        hu, extAlgMap_smul, extDerivAlg_smul]
  | mul x y hx hy =>
    rw [extDerivAlg_mul, map_add, map_mul, map_mul, hx, hy, extAlgMap_parityInv, map_mul,
      extDerivAlg_mul]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, hx, hy]

lemma extAlgMap_mem_exteriorPower {B : Type u} [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    {q : ℕ} {x : ExteriorAlgebra A Ω[A⁄R]} (hx : x ∈ ⋀[A]^q Ω[A⁄R]) :
    extAlgMap R A f x ∈ ⋀[B]^q Ω[B⁄R] := by
  let _ : Algebra A B := f.toRingHom.toAlgebra
  let _ : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    have hEq : extAlgMap R A f (ExteriorAlgebra.ιMulti A q v) =
        ExteriorAlgebra.ιMulti B q (fun i ↦ KaehlerDifferential.map R R A B (v i)) := by
      induction q with
      | zero =>
        simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil, map_one]
      | succ q ih =>
        rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, extAlgMap_ι, ih (Matrix.vecTail v),
          ExteriorAlgebra.ιMulti_succ_apply]
        rfl
    rw [hEq]
    exact ExteriorAlgebra.ιMulti_range B q ⟨_, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul a u _ hu =>
    rw [extAlgMap_smul]
    exact Submodule.smul_mem _ (f a) hu

/-- The canonical exterior derivative on `q`-forms
`extDeriv R A q : ⋀[A]^q Ω[A⁄R] →ₗ[R] ⋀[A]^(q + 1) Ω[A⁄R]`. -/
def extDeriv (q : ℕ) : (⋀[A]^q Ω[A⁄R]) →ₗ[R] (⋀[A]^(q + 1) Ω[A⁄R]) where
  toFun x := ⟨extDerivAlg R A x.1, extDerivAlg_mem_exteriorPower R A x.2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul _ r x.1)

@[simp]
lemma extDeriv_coe (q : ℕ) (x : ⋀[A]^q Ω[A⁄R]) :
    (extDeriv R A q x : ExteriorAlgebra A Ω[A⁄R]) = extDerivAlg R A x.1 := by
  rfl

@[simp]
lemma extDeriv_comp_extDeriv (q : ℕ) (x : ⋀[A]^q Ω[A⁄R]) :
    extDeriv R A (q + 1) (extDeriv R A q x) = 0 :=
  Subtype.ext (extDerivAlg_comp_extDerivAlg R A x.1)

/-- The exterior derivative in degree `q` commutes with `a ^ p`-scalar multiplication whenever
`(p : A) = 0`. -/
lemma extDerivAlg_pow_smul (p : ℕ) (hp0 : (p : A) = 0) (a : A) (x : ExteriorAlgebra A Ω[A⁄R]) :
    extDerivAlg R A ((a ^ p) • x) = (a ^ p) • extDerivAlg R A x := by
  rw [extDerivAlg_smul, Derivation.leibniz_pow]
  have hD : p • (a ^ (p - 1) • KaehlerDifferential.D R A a) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul A, hp0, zero_smul]
  rw [hD, map_zero, zero_mul, zero_add]

lemma extDeriv_pow_smul (p : ℕ) (hp0 : (p : A) = 0) (q : ℕ) (a : A) (x : ⋀[A]^q Ω[A⁄R]) :
    extDeriv R A q ((a ^ p) • x) = (a ^ p) • extDeriv R A q x :=
  Subtype.ext (extDerivAlg_pow_smul R A p hp0 a x.1)

/-- The `A`-bilinear wedge product `⋀[A]^q₁ Ω[A⁄R] × ⋀[A]^q₂ Ω[A⁄R] → ⋀[A]^(q₁ + q₂) Ω[A⁄R]`. -/
def extWedge (q₁ q₂ : ℕ) :
    (⋀[A]^q₁ Ω[A⁄R]) →ₗ[A] (⋀[A]^q₂ Ω[A⁄R]) →ₗ[A] (⋀[A]^(q₁ + q₂) Ω[A⁄R]) where
  toFun x :=
    { toFun y := ⟨x.1 * y.1, mul_mem_exteriorPower R A x.2 y.2⟩
      map_add' y₁ y₂ := Subtype.ext (mul_add x.1 y₁.1 y₂.1)
      map_smul' a y := Subtype.ext (mul_smul_comm a x.1 y.1) }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ Subtype.ext (add_mul x₁.1 x₂.1 y.1)
  map_smul' a x := LinearMap.ext fun y ↦ Subtype.ext (smul_mul_assoc a x.1 y.1)

@[simp]
lemma extWedge_coe (q₁ q₂ : ℕ) (x : ⋀[A]^q₁ Ω[A⁄R]) (y : ⋀[A]^q₂ Ω[A⁄R]) :
    (extWedge R A q₁ q₂ x y : ExteriorAlgebra A Ω[A⁄R]) = x.1 * y.1 := by
  rfl

lemma extDeriv_extWedge_coe (q₁ q₂ : ℕ) (x : ⋀[A]^q₁ Ω[A⁄R]) (y : ⋀[A]^q₂ Ω[A⁄R]) :
    (extDeriv R A (q₁ + q₂) (extWedge R A q₁ q₂ x y) : ExteriorAlgebra A Ω[A⁄R]) =
      (extDeriv R A q₁ x).1 * y.1 + (-1 : ℤ) ^ q₁ • (x.1 * (extDeriv R A q₂ y).1) := by
  simp only [extDeriv_coe, extWedge_coe, extDerivAlg_mul,
    parityInv_of_mem_exteriorPower R A x.2, smul_mul_assoc]

/-- The functorial map on `q`-forms `⋀[A]^q Ω[A⁄R] →ₗ[R] ⋀[B]^q Ω[B⁄R]` induced by
`f : A →ₐ[R] B`. -/
def extPowerMap {B : Type u} [CommRing B] [Algebra R B] (f : A →ₐ[R] B) (q : ℕ) :
    (⋀[A]^q Ω[A⁄R]) →ₗ[R] (⋀[B]^q Ω[B⁄R]) where
  toFun x := ⟨extAlgMap R A f x.1, extAlgMap_mem_exteriorPower R A f x.2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul _ r x.1)

@[simp]
lemma extPowerMap_coe {B : Type u} [CommRing B] [Algebra R B] (f : A →ₐ[R] B) (q : ℕ)
    (x : ⋀[A]^q Ω[A⁄R]) :
    (extPowerMap R A f q x : ExteriorAlgebra B Ω[B⁄R]) = extAlgMap R A f x.1 := by
  rfl

lemma extPowerMap_smul {B : Type u} [CommRing B] [Algebra R B] (f : A →ₐ[R] B) (q : ℕ)
    (a : A) (x : ⋀[A]^q Ω[A⁄R]) :
    extPowerMap R A f q (a • x) = f a • extPowerMap R A f q x :=
  Subtype.ext (extAlgMap_smul R A f a x.1)

lemma extPowerMap_id (q : ℕ) (x : ⋀[A]^q Ω[A⁄R]) :
    extPowerMap R A (AlgHom.id R A) q x = x :=
  Subtype.ext (extAlgMap_id R A x.1)

lemma extPowerMap_comp {B C : Type u} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
    (f : A →ₐ[R] B) (g : B →ₐ[R] C) (q : ℕ) (x : ⋀[A]^q Ω[A⁄R]) :
    extPowerMap R A (g.comp f) q x = extPowerMap R B g q (extPowerMap R A f q x) :=
  Subtype.ext (extAlgMap_comp R A f g x.1)

lemma extPowerMap_extDeriv {B : Type u} [CommRing B] [Algebra R B] (f : A →ₐ[R] B) (q : ℕ)
    (x : ⋀[A]^q Ω[A⁄R]) :
    extPowerMap R A f (q + 1) (extDeriv R A q x) = extDeriv R B q (extPowerMap R A f q x) :=
  Subtype.ext (extAlgMap_extDerivAlg R A f x.1)

lemma extPowerMap_extWedge {B : Type u} [CommRing B] [Algebra R B] (f : A →ₐ[R] B) (q₁ q₂ : ℕ)
    (x : ⋀[A]^q₁ Ω[A⁄R]) (y : ⋀[A]^q₂ Ω[A⁄R]) :
    extPowerMap R A f (q₁ + q₂) (extWedge R A q₁ q₂ x y) =
      extWedge R B q₁ q₂ (extPowerMap R A f q₁ x) (extPowerMap R A f q₂ y) :=
  Subtype.ext (map_mul (extAlgMap R A f) x.1 y.1)

end ExtDeriv

/-! ### Section 2: Frobenius Pushforward Modules and the De Rham Complex -/

section FrobComplex

private lemma natCast_eq_zero_of_algebra (p : ℕ) (k A : Type u) [CommRing k] [CharP k p]
    [CommRing A] [Algebra k A] : (p : A) = 0 := by
  rw [← map_natCast (algebraMap k A), CharP.cast_eq_zero, map_zero]

/-- Type synonym for an `A`-module `M` equipped with the Frobenius-twisted `A`-action
`a •_F m = a ^ p • m`, valid for any `k`-algebra `A` (including the zero ring) when `CharP k p`. -/
@[ext]
structure FrobMod (p : ℕ) (k : Type u) (A : Type u) (M : Type u) : Type u where
  /-- The underlying element of `M`. -/
  val : M

@[simp]
lemma FrobMod.val_mk {p : ℕ} {k A M : Type u} (m : M) :
    (FrobMod.mk (p := p) (k := k) (A := A) m).val = m := rfl

@[simp]
lemma FrobMod.mk_val {p : ℕ} {k A M : Type u} (m : FrobMod p k A M) :
    FrobMod.mk m.val = m := rfl

instance instAddCommGroupFrobMod {p : ℕ} {k A M : Type u} [AddCommGroup M] :
    AddCommGroup (FrobMod p k A M) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc a b c := FrobMod.ext (add_assoc a.val b.val c.val)
  zero_add a := FrobMod.ext (zero_add a.val)
  add_zero a := FrobMod.ext (add_zero a.val)
  nsmul_zero a := FrobMod.ext (zero_nsmul a.val)
  nsmul_succ n a := FrobMod.ext (succ_nsmul a.val n)
  zsmul_zero' a := FrobMod.ext (SubNegMonoid.zsmul_zero' a.val)
  zsmul_succ' n a := FrobMod.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := FrobMod.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := FrobMod.ext (neg_add_cancel a.val)
  add_comm a b := FrobMod.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := FrobMod.ext (sub_eq_add_neg a.val b.val)

instance instSubsingletonFrobMod {p : ℕ} {k A M : Type u} [Subsingleton M] :
    Subsingleton (FrobMod p k A M) :=
  ⟨fun x y ↦ FrobMod.ext (Subsingleton.elim x.val y.val)⟩

/-- The commutative ring structure on `FrobMod p k A A`, inherited directly from `A` with
`AddCommGroup` equal to `instAddCommGroupFrobMod`. -/
instance instCommRingFrobMod {p : ℕ} {k A : Type u} [CommRing A] :
    CommRing (FrobMod p k A A) where
  toAddCommGroup := instAddCommGroupFrobMod
  one := ⟨1⟩
  mul x y := ⟨x.val * y.val⟩
  npow n x := ⟨x.val ^ n⟩
  natCast n := ⟨(n : A)⟩
  intCast z := ⟨(z : A)⟩
  left_distrib a b c := FrobMod.ext (mul_add a.val b.val c.val)
  right_distrib a b c := FrobMod.ext (add_mul a.val b.val c.val)
  zero_mul a := FrobMod.ext (zero_mul a.val)
  mul_zero a := FrobMod.ext (mul_zero a.val)
  mul_assoc a b c := FrobMod.ext (mul_assoc a.val b.val c.val)
  one_mul a := FrobMod.ext (one_mul a.val)
  mul_one a := FrobMod.ext (mul_one a.val)
  npow_zero a := FrobMod.ext (pow_zero a.val)
  npow_succ n a := FrobMod.ext (pow_succ a.val n)
  natCast_zero := FrobMod.ext Nat.cast_zero
  natCast_succ n := FrobMod.ext (Nat.cast_succ n)
  intCast_ofNat n := FrobMod.ext (Int.cast_natCast n)
  intCast_negSucc n := FrobMod.ext (Int.cast_negSucc n)
  mul_comm a b := FrobMod.ext (mul_comm a.val b.val)

/-- The Frobenius-twisted `A`-module structure `a •_F m = a ^ p • m` on `FrobMod p k A M`. -/
instance instModuleFrobMod {p : ℕ} [hp : Fact p.Prime] {k A M : Type u}
    [CommRing k] [CharP k p] [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M] :
    Module A (FrobMod p k A M) where
  smul a m := ⟨(a ^ p) • m.val⟩
  one_smul m := FrobMod.ext (by change (1 ^ p) • m.val = m.val; rw [one_pow, one_smul])
  mul_smul a b m := FrobMod.ext (by
    change ((a * b) ^ p) • m.val = (a ^ p) • ((b ^ p) • m.val)
    rw [mul_pow, mul_smul])
  smul_zero a := FrobMod.ext (smul_zero (a ^ p))
  smul_add a x y := FrobMod.ext (smul_add (a ^ p) x.val y.val)
  add_smul a b m := FrobMod.ext (by
    change ((a + b) ^ p) • m.val = (a ^ p) • m.val + (b ^ p) • m.val
    have hpA : (p : A) = 0 := by
      rw [← map_natCast (algebraMap k A), CharP.cast_eq_zero, map_zero]
    have hpow := map_add (TauCeti.powRingHom A p hpA) a b
    simp only [TauCeti.powRingHom_apply] at hpow
    rw [hpow, add_smul])
  zero_smul m := FrobMod.ext (by
    change (0 ^ p) • m.val = 0
    rw [zero_pow hp.out.ne_zero, zero_smul])

/-- The `A`-algebra structure on `FrobMod p k A A` given by `a ↦ a ^ p`, whose underlying
`A`-module is definitionally `instModuleFrobMod`. -/
instance instAlgebraFrobMod {p : ℕ} [hp : Fact p.Prime] {k A : Type u}
    [CommRing k] [CharP k p] [CommRing A] [Algebra k A] :
    Algebra A (FrobMod p k A A) where
  algebraMap :=
    { toFun a := ⟨a ^ p⟩
      map_one' := FrobMod.ext (one_pow p)
      map_mul' a b := FrobMod.ext (mul_pow a b p)
      map_zero' := FrobMod.ext (zero_pow hp.out.ne_zero)
      map_add' a b := FrobMod.ext (by
        change (a + b) ^ p = a ^ p + b ^ p
        have hpA : (p : A) = 0 := by
          rw [← map_natCast (algebraMap k A), CharP.cast_eq_zero, map_zero]
        simpa [TauCeti.powRingHom_apply] using map_add (TauCeti.powRingHom A p hpA) a b) }
  commutes' a b := FrobMod.ext (mul_comm (a ^ p) b.val)
  smul_def' _ _ := rfl

@[simp]
lemma FrobMod.smul_val {p : ℕ} [Fact p.Prime] {k A M : Type u}
    [CommRing k] [CharP k p] [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M]
    (a : A) (m : FrobMod p k A M) :
    (a • m).val = (a ^ p) • m.val := rfl

@[simp]
lemma FrobMod.add_val {p : ℕ} {k A M : Type u} [AddCommGroup M] (x y : FrobMod p k A M) :
    (x + y).val = x.val + y.val := rfl

@[simp]
lemma FrobMod.sub_val {p : ℕ} {k A M : Type u} [AddCommGroup M] (x y : FrobMod p k A M) :
    (x - y).val = x.val - y.val := rfl

@[simp]
lemma FrobMod.neg_val {p : ℕ} {k A M : Type u} [AddCommGroup M] (x : FrobMod p k A M) :
    (-x).val = -x.val := rfl

@[simp]
lemma FrobMod.zero_val {p : ℕ} {k A M : Type u} [AddCommGroup M] :
    (0 : FrobMod p k A M).val = 0 := rfl

lemma FrobMod.sum_val {p : ℕ} {k A M : Type u} [AddCommGroup M] {ι : Type*} (s : Finset ι)
    (f : ι → FrobMod p k A M) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp]
lemma FrobMod.mul_val {p : ℕ} {k A : Type u} [CommRing A] (x y : FrobMod p k A A) :
    (x * y).val = x.val * y.val := rfl

@[simp]
lemma FrobMod.one_val {p : ℕ} {k A : Type u} [CommRing A] :
    (1 : FrobMod p k A A).val = 1 := rfl

@[simp]
lemma FrobMod.algebraMap_val {p : ℕ} [Fact p.Prime] {k A : Type u}
    [CommRing k] [CharP k p] [CommRing A] [Algebra k A] (a : A) :
    (algebraMap A (FrobMod p k A A) a).val = a ^ p := rfl

variable (p : ℕ) [hp : Fact p.Prime] (k : Type u) [Field k] [CharP k p]

/-- The `A`-linear exterior derivative on the Frobenius pushforward
`FrobMod p k A (⋀[A]^q Ω[A⁄k])`. -/
def frobExtDeriv (A : Type u) [CommRing A] [Algebra k A] (q : ℕ) :
    FrobMod p k A (⋀[A]^q Ω[A⁄k]) →ₗ[A] FrobMod p k A (⋀[A]^(q + 1) Ω[A⁄k]) where
  toFun x := FrobMod.mk (extDeriv k A q x.val)
  map_add' x y := FrobMod.ext (map_add (extDeriv k A q) x.val y.val)
  map_smul' a x := FrobMod.ext
    (extDeriv_pow_smul k A p (natCast_eq_zero_of_algebra p k A) q a x.val)

@[simp]
lemma frobExtDeriv_val (A : Type u) [CommRing A] [Algebra k A] (q : ℕ)
    (x : FrobMod p k A (⋀[A]^q Ω[A⁄k])) :
    (frobExtDeriv p k A q x).val = extDeriv k A q x.val := by
  rfl

/-- The Frobenius-pushed de Rham complex `F_* Ω^•_{A/k}` as a bounded complex of `A`-modules. -/
@[expose]
def frobDeRhamComplex (A : Type u) [CommRing A] [Algebra k A] (N : ℕ)
    (hN : ∀ q, N ≤ q → Subsingleton (⋀[A]^q Ω[A⁄k])) :
    BoundedComplex A N where
  obj q := FrobMod p k A (⋀[A]^q Ω[A⁄k])
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d q := frobExtDeriv p k A q
  d_comp_d q x := FrobMod.ext (by
    rw [frobExtDeriv_val, frobExtDeriv_val]
    exact extDeriv_comp_extDeriv k A q x.val)
  vanish q hq :=
    have _ := hN q hq
    inferInstance

/-- The zero-differential complex `⨁_q Ω^q_{A/k}[-q]` as a bounded complex of `A`-modules. -/
@[expose]
def zeroDiffOmegaComplex (A : Type u) [CommRing A] [Algebra k A] (N : ℕ)
    (hN : ∀ q, N ≤ q → Subsingleton (⋀[A]^q Ω[A⁄k])) :
    BoundedComplex A N where
  obj q := ⋀[A]^q Ω[A⁄k]
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d _ := 0
  d_comp_d _ _ := rfl
  vanish q hq := hN q hq

/-- On `zeroDiffOmegaComplex`, cohomology in degree `q` is canonically equivalent to
`⋀[A]^q Ω[A⁄k]`. -/
def zeroDiffOmegaCohomEquiv (A : Type u) [CommRing A] [Algebra k A] (N : ℕ)
    (hN : ∀ q, N ≤ q → Subsingleton (⋀[A]^q Ω[A⁄k])) (q : ℕ) :
    (zeroDiffOmegaComplex k A N hN).cohom q ≃ₗ[A] ⋀[A]^q Ω[A⁄k] := by
  let C := zeroDiffOmegaComplex k A N hN
  have hker : LinearMap.ker (C.d q) = ⊤ := LinearMap.ker_zero
  have hbdry : C.bdry q = ⊥ := by
    cases q with
    | zero => exact C.bdry_zero
    | succ q' =>
      ext x
      rw [C.mem_bdry_succ, Submodule.mem_bot, Subtype.ext_iff]
      constructor
      · rintro ⟨y, hy⟩; exact hy.symm
      · intro hx; exact ⟨0, hx.symm⟩
  refine
    { toFun z := Quotient.liftOn' z (fun x ↦ x.1) fun x y h ↦ by
        have hmem : x - y ∈ C.bdry q := (Submodule.quotientRel_def (C.bdry q)).mp h
        rw [hbdry, Submodule.mem_bot, sub_eq_zero] at hmem
        exact congrArg Subtype.val hmem
      map_add' z₁ z₂ := by
        obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ z₁
        obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ z₂
        rfl
      map_smul' a z := by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        rfl
      invFun x := Submodule.Quotient.mk ⟨x, by rw [hker]; trivial⟩
      left_inv z := by
        obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        rfl
      right_inv _ := rfl }

@[simp]
lemma zeroDiffOmegaCohomEquiv_mk (A : Type u) [CommRing A] [Algebra k A] (N : ℕ)
    (hN : ∀ q, N ≤ q → Subsingleton (⋀[A]^q Ω[A⁄k])) (q : ℕ)
    (x : ⋀[A]^q Ω[A⁄k]) (hx : (zeroDiffOmegaComplex k A N hN).d q x = 0) :
    zeroDiffOmegaCohomEquiv k A N hN q ((zeroDiffOmegaComplex k A N hN).cohomMk q x hx) = x := by
  rfl

end FrobComplex

end

end AlgebraicGeometry
