/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import PaperLib.Algebra.Superalgebra.Basic
public import PaperLib.Dynamics.Interval.Schwarzian

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import PaperLib.Algebra.Superalgebra.Supercommutative

/-!
# Functorial Odd Dual Extensions and Superconformal Coadjoint Calculus

Constructs the functorial odd dual superalgebra extension `PaperLib.Superalgebra.OddDual 𝒜`
(`A[θ] / (θ²)`) of any `ZMod 2`-graded `R`-superalgebra `(A, 𝒜)`, its canonical `ZMod 2`-grading
`oddDualGrading`, and its preservation of Koszul supercommutativity. Iterating the functor twice
on a purely even commutative `R`-algebra constructs the four-component Grassmann algebra
`PaperLib.Superalgebra.Grassmann2 R B` with two independent anticommuting odd generators `e₁, e₂`
satisfying `e₁ * e₂ ≠ 0`. Equips `OddDual 𝒜` with the lifted even derivation `oddDualLiftDeriv`,
the odd superderivative `superDeriv` (`D² = ∂`), the superconformal constraint `D x̃ = θ̃ * D θ̃`,
the bosonic super-Schwarzian bridge to `Dynamics.schwarzian`, and the component expansion of the
infinitesimal super-coadjoint operator, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.Superalgebra.OddDual`, `PaperLib.Superalgebra.oddDualGrading`,
  `PaperLib.Superalgebra.instGradedAlgebraOddDual`,
  `PaperLib.Superalgebra.instIsSuperCommutativeOddDual`: functorial odd dual superalgebra
  extension.
* `PaperLib.Superalgebra.Grassmann2`, `PaperLib.Superalgebra.grassmann2Grading`,
  `PaperLib.Superalgebra.grassmann2Gen1`, `PaperLib.Superalgebra.grassmann2Gen2`: 4-component
  Grassmann extension with two independent odd generators.
* `PaperLib.Superalgebra.oddDualLiftDeriv`, `PaperLib.Superalgebra.superDeriv`: lifted even
  derivation and odd superderivative on `OddDual 𝒜`.
* `PaperLib.Superalgebra.superCoadjointOp`, `PaperLib.Superalgebra.SmoothRealFun`,
  `PaperLib.Superalgebra.smoothRealDeriv`, `PaperLib.Superalgebra.grassmann2SmoothDeriv`:
  infinitesimal super-coadjoint operator and smooth Grassmann calculus model.

## Main results

* `PaperLib.Superalgebra.grassmann2Gen1_mul_gen2_ne_zero`: non-vanishing of `e₁ * e₂` in
  `Grassmann2 R B` over any nontrivial commutative `R`-algebra `B`.
* `PaperLib.Superalgebra.isSuperderivation_oddDualLiftDeriv`,
  `PaperLib.Superalgebra.isSuperderivation_superDeriv`,
  `PaperLib.Superalgebra.superDeriv_comp_self`: superderivation laws and `D² = ∂̂`.
* `PaperLib.Superalgebra.isSuperconformalPair_iff`: characterization of the superconformal
  constraint `D x̃ = θ̃ * D θ̃`.
* `PaperLib.Superalgebra.superCoadjointOp_components`,
  `PaperLib.Superalgebra.superCoadjointOp_oddCoeff_sub_naive`,
  `PaperLib.Superalgebra.smoothGrassmann2_coadjoint_discrepancy_ne_zero`: exact component
  expansion of `superCoadjointOp` and smooth Grassmann non-vanishing witness for the `ε ∂u`
  discrepancy.
* `PaperLib.Superalgebra.superSchwarzian_bosonic_eq_half_schwarzian`: bosonic super-Schwarzian
  reduction to `(1 / 2) * Dynamics.schwarzian`.

## References

* Y. I. Manin, *Gauge Field Theory and Complex Geometry*, 2nd ed., Grundlehren der mathematischen
  Wissenschaften 289, Springer, Berlin, 1997, doi:10.1007/978-3-662-07386-5.
* V. Ovsienko and S. Tabachnikov, *Projective Differential Geometry Old and New*, Cambridge Tracts
  in Mathematics 165, Cambridge University Press, Cambridge, 2004,
  doi:10.1017/cbo9780511543142.
* V. S. Varadarajan, *Supersymmetry for Mathematicians: An Introduction*, Courant Lecture Notes
  in Mathematics 11, American Mathematical Society, Providence, RI, 2004, doi:10.1090/cln/011.

## Tags

superalgebra, odd dual, Grassmann algebra, superderivative, super-Schwarzian, coadjoint action
-/

public section

open scoped ContDiff Topology
open Superalgebra

namespace PaperLib.Superalgebra

/-! ### 1. Functorial Odd Dual Extension `A[θ] / (θ²)` and Four-Component Grassmann Algebra -/

/-- Functorial odd dual extension `A[θ] / (θ²)` of a `ZMod 2`-graded `R`-superalgebra `(A, 𝒜)`,
representing elements `a + θ b` as `(evenCoeff, oddCoeff)`. -/
@[ext]
structure OddDual {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) where
  /-- Body (`θ⁰`) coefficient `a` in `a + θ b`. -/
  evenCoeff : A
  /-- Odd-coordinate (`θ¹`) coefficient `b` in `a + θ b`. -/
  oddCoeff : A

section OddDualAlgebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (𝒜 : ZMod 2 → Submodule R A)

instance instAddCommGroupOddDual : AddCommGroup (OddDual 𝒜) where
  zero := ⟨0, 0⟩
  add x y := ⟨x.evenCoeff + y.evenCoeff, x.oddCoeff + y.oddCoeff⟩
  neg x := ⟨-x.evenCoeff, -x.oddCoeff⟩
  sub x y := ⟨x.evenCoeff - y.evenCoeff, x.oddCoeff - y.oddCoeff⟩
  nsmul n x := ⟨n • x.evenCoeff, n • x.oddCoeff⟩
  zsmul z x := ⟨z • x.evenCoeff, z • x.oddCoeff⟩
  add_assoc _ _ _ := OddDual.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := OddDual.ext (zero_add _) (zero_add _)
  add_zero _ := OddDual.ext (add_zero _) (add_zero _)
  nsmul_zero _ := OddDual.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := OddDual.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := OddDual.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := OddDual.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := OddDual.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := OddDual.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := OddDual.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := OddDual.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

@[simp, grind =] theorem oddDual_zero_evenCoeff : (0 : OddDual 𝒜).evenCoeff = 0 := rfl

@[simp, grind =] theorem oddDual_zero_oddCoeff : (0 : OddDual 𝒜).oddCoeff = 0 := rfl

@[simp, grind =] theorem oddDual_add_evenCoeff (x y : OddDual 𝒜) :
    (x + y).evenCoeff = x.evenCoeff + y.evenCoeff := rfl

@[simp, grind =] theorem oddDual_add_oddCoeff (x y : OddDual 𝒜) :
    (x + y).oddCoeff = x.oddCoeff + y.oddCoeff := rfl

@[simp, grind =] theorem oddDual_neg_evenCoeff (x : OddDual 𝒜) :
    (-x).evenCoeff = -x.evenCoeff := rfl

@[simp, grind =] theorem oddDual_neg_oddCoeff (x : OddDual 𝒜) :
    (-x).oddCoeff = -x.oddCoeff := rfl

@[simp, grind =] theorem oddDual_sub_evenCoeff (x y : OddDual 𝒜) :
    (x - y).evenCoeff = x.evenCoeff - y.evenCoeff := rfl

@[simp, grind =] theorem oddDual_sub_oddCoeff (x y : OddDual 𝒜) :
    (x - y).oddCoeff = x.oddCoeff - y.oddCoeff := rfl

variable [GradedAlgebra 𝒜]

instance instRingOddDual : Ring (OddDual 𝒜) :=
  { instAddCommGroupOddDual 𝒜 with
    one := ⟨1, 0⟩
    mul x y := ⟨x.evenCoeff * y.evenCoeff,
      parityInvolution 𝒜 x.evenCoeff * y.oddCoeff + x.oddCoeff * y.evenCoeff⟩
    natCast n := ⟨n, 0⟩
    intCast z := ⟨z, 0⟩
    natCast_zero := OddDual.ext Nat.cast_zero rfl
    natCast_succ n := OddDual.ext (Nat.cast_succ n) (add_zero 0).symm
    intCast_ofNat n := OddDual.ext (Int.cast_natCast n) rfl
    intCast_negSucc n := OddDual.ext (Int.cast_negSucc n) neg_zero.symm
    one_mul y := OddDual.ext (one_mul _) (by
      change parityInvolution 𝒜 1 * y.oddCoeff + 0 * y.evenCoeff = y.oddCoeff
      simp [parityInvolution_one 𝒜])
    mul_one x := OddDual.ext (mul_one _) (by
      change parityInvolution 𝒜 x.evenCoeff * 0 + x.oddCoeff * 1 = x.oddCoeff
      simp)
    zero_mul y := OddDual.ext (zero_mul _) (by
      change parityInvolution 𝒜 0 * y.oddCoeff + 0 * y.evenCoeff = 0
      simp)
    mul_zero x := OddDual.ext (mul_zero _) (by
      change parityInvolution 𝒜 x.evenCoeff * 0 + x.oddCoeff * 0 = 0
      simp)
    left_distrib x y z := OddDual.ext (mul_add _ _ _) (by
      change parityInvolution 𝒜 x.evenCoeff * (y.oddCoeff + z.oddCoeff) +
          x.oddCoeff * (y.evenCoeff + z.evenCoeff) =
        (parityInvolution 𝒜 x.evenCoeff * y.oddCoeff + x.oddCoeff * y.evenCoeff) +
          (parityInvolution 𝒜 x.evenCoeff * z.oddCoeff + x.oddCoeff * z.evenCoeff)
      simp only [mul_add]; abel)
    right_distrib x y z := OddDual.ext (add_mul _ _ _) (by
      change parityInvolution 𝒜 (x.evenCoeff + y.evenCoeff) * z.oddCoeff +
          (x.oddCoeff + y.oddCoeff) * z.evenCoeff =
        (parityInvolution 𝒜 x.evenCoeff * z.oddCoeff + x.oddCoeff * z.evenCoeff) +
          (parityInvolution 𝒜 y.evenCoeff * z.oddCoeff + y.oddCoeff * z.evenCoeff)
      simp only [map_add, add_mul]; abel)
    mul_assoc x y z := OddDual.ext (mul_assoc _ _ _) (by
      change parityInvolution 𝒜 (x.evenCoeff * y.evenCoeff) * z.oddCoeff +
          (parityInvolution 𝒜 x.evenCoeff * y.oddCoeff + x.oddCoeff * y.evenCoeff) * z.evenCoeff =
        parityInvolution 𝒜 x.evenCoeff *
            (parityInvolution 𝒜 y.evenCoeff * z.oddCoeff + y.oddCoeff * z.evenCoeff) +
          x.oddCoeff * (y.evenCoeff * z.evenCoeff)
      rw [parityInvolution_mul 𝒜, add_mul, mul_add]
      simp only [mul_assoc]; abel) }

@[simp, grind =] theorem oddDual_one_evenCoeff : (1 : OddDual 𝒜).evenCoeff = 1 := rfl

@[simp, grind =] theorem oddDual_one_oddCoeff : (1 : OddDual 𝒜).oddCoeff = 0 := rfl

@[simp, grind =] theorem oddDual_mul_evenCoeff (x y : OddDual 𝒜) :
    (x * y).evenCoeff = x.evenCoeff * y.evenCoeff := rfl

@[simp, grind =] theorem oddDual_mul_oddCoeff (x y : OddDual 𝒜) :
    (x * y).oddCoeff =
      parityInvolution 𝒜 x.evenCoeff * y.oddCoeff + x.oddCoeff * y.evenCoeff := rfl

instance instAlgebraOddDual : Algebra R (OddDual 𝒜) where
  smul r x := ⟨r • x.evenCoeff, r • x.oddCoeff⟩
  algebraMap :=
    { toFun r := ⟨algebraMap R A r, 0⟩
      map_one' := OddDual.ext (map_one _) rfl
      map_mul' r s := OddDual.ext (map_mul _ r s) (by simp)
      map_zero' := OddDual.ext (map_zero _) rfl
      map_add' r s := OddDual.ext (map_add _ r s) (add_zero 0).symm }
  commutes' r x := OddDual.ext (Algebra.commutes r x.evenCoeff) (by
    dsimp
    have hmem : algebraMap R A r ∈ 𝒜 0 := SetLike.algebraMap_mem_graded 𝒜 r
    rw [parityInvolution_of_mem_zero 𝒜 hmem, mul_zero, zero_mul, add_zero, zero_add,
      Algebra.commutes])
  smul_def' r x := OddDual.ext (Algebra.smul_def r x.evenCoeff) (by
    change r • x.oddCoeff =
      parityInvolution 𝒜 (algebraMap R A r) * x.oddCoeff + 0 * x.evenCoeff
    have hmem : algebraMap R A r ∈ 𝒜 0 := SetLike.algebraMap_mem_graded 𝒜 r
    rw [parityInvolution_of_mem_zero 𝒜 hmem, zero_mul, add_zero, Algebra.smul_def])

@[simp, grind =] theorem oddDual_smul_evenCoeff (r : R) (x : OddDual 𝒜) :
    (r • x).evenCoeff = r • x.evenCoeff := rfl

@[simp, grind =] theorem oddDual_smul_oddCoeff (r : R) (x : OddDual 𝒜) :
    (r • x).oddCoeff = r • x.oddCoeff := rfl

@[simp, grind =] theorem oddDual_algebraMap_evenCoeff (r : R) :
    (algebraMap R (OddDual 𝒜) r).evenCoeff = algebraMap R A r := rfl

@[simp, grind =] theorem oddDual_algebraMap_oddCoeff (r : R) :
    (algebraMap R (OddDual 𝒜) r).oddCoeff = 0 := rfl

/-- Total `ZMod 2`-grading `(OddDual 𝒜)_p = 𝒜 p × 𝒜 (p + 1)` on `OddDual 𝒜`. -/
@[expose] def oddDualGrading (p : ZMod 2) : Submodule R (OddDual 𝒜) where
  carrier := {x | x.evenCoeff ∈ 𝒜 p ∧ x.oddCoeff ∈ 𝒜 (p + 1)}
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
  smul_mem' r _ hx := ⟨Submodule.smul_mem _ r hx.1, Submodule.smul_mem _ r hx.2⟩

@[simp, grind =] theorem mem_oddDualGrading_iff {p : ZMod 2} {x : OddDual 𝒜} :
    x ∈ oddDualGrading 𝒜 p ↔ x.evenCoeff ∈ 𝒜 p ∧ x.oddCoeff ∈ 𝒜 (p + 1) := Iff.rfl

/-- Linear projection of `OddDual 𝒜` onto its homogeneous piece of degree `p`. -/
def oddDualProjLin (p : ZMod 2) : OddDual 𝒜 →ₗ[R] ↥(oddDualGrading 𝒜 p) where
  toFun x := ⟨⟨proj 𝒜 p x.evenCoeff, proj 𝒜 (p + 1) x.oddCoeff⟩,
    ⟨proj_mem 𝒜 p _, proj_mem 𝒜 (p + 1) _⟩⟩
  map_add' _ _ := Subtype.ext (OddDual.ext (map_add _ _ _) (map_add _ _ _))
  map_smul' _ _ := Subtype.ext (OddDual.ext (map_smul _ _ _) (map_smul _ _ _))

@[simp, grind =] theorem oddDualProjLin_evenCoeff (p : ZMod 2) (x : OddDual 𝒜) :
    (oddDualProjLin 𝒜 p x : OddDual 𝒜).evenCoeff = proj 𝒜 p x.evenCoeff := by rfl

@[simp, grind =] theorem oddDualProjLin_oddCoeff (p : ZMod 2) (x : OddDual 𝒜) :
    (oddDualProjLin 𝒜 p x : OddDual 𝒜).oddCoeff = proj 𝒜 (p + 1) x.oddCoeff := by rfl

/-- Coercion of `oddDualProjLin 𝒜 p x` to `OddDual 𝒜`. -/
theorem oddDualProjLin_apply (p : ZMod 2) (x : OddDual 𝒜) :
    (oddDualProjLin 𝒜 p x : OddDual 𝒜) = ⟨proj 𝒜 p x.evenCoeff, proj 𝒜 (p + 1) x.oddCoeff⟩ :=
  OddDual.ext (oddDualProjLin_evenCoeff 𝒜 p x) (oddDualProjLin_oddCoeff 𝒜 p x)

private lemma oddDualProjLin_of_mem_same {p : ZMod 2} (y : ↥(oddDualGrading 𝒜 p)) :
    oddDualProjLin 𝒜 p y.1 = y := by
  have hy := (mem_oddDualGrading_iff 𝒜).mp y.2
  exact Subtype.ext (OddDual.ext (proj_of_mem_same 𝒜 hy.1) (proj_of_mem_same 𝒜 hy.2))

private lemma oddDualProjLin_of_mem_ne {p q : ZMod 2} (hpq : p ≠ q)
    (y : ↥(oddDualGrading 𝒜 p)) : oddDualProjLin 𝒜 q y.1 = 0 := by
  have hy := (mem_oddDualGrading_iff 𝒜).mp y.2
  have hpq' : p + 1 ≠ q + 1 := fun h ↦ hpq (add_right_cancel h)
  exact Subtype.ext (OddDual.ext (proj_of_mem_ne 𝒜 hy.1 hpq) (proj_of_mem_ne 𝒜 hy.2 hpq'))

instance instDecompositionOddDualGrading : DirectSum.Decomposition (oddDualGrading 𝒜) :=
  DirectSum.Decomposition.ofLinearMap (oddDualGrading 𝒜)
    ((DirectSum.lof R (ZMod 2) (fun p ↦ ↥(oddDualGrading 𝒜 p)) 0).comp (oddDualProjLin 𝒜 0) +
      (DirectSum.lof R (ZMod 2) (fun p ↦ ↥(oddDualGrading 𝒜 p)) 1).comp (oddDualProjLin 𝒜 1))
    (LinearMap.ext fun x ↦ by
      simp only [LinearMap.add_apply, map_add, LinearMap.comp_apply, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply]
      refine OddDual.ext (proj_zero_add_proj_one 𝒜 x.evenCoeff) ?_
      change proj 𝒜 (0 + 1) x.oddCoeff + proj 𝒜 (1 + 1) x.oddCoeff = x.oddCoeff
      rw [zero_add, show (1 : ZMod 2) + 1 = 0 by decide, add_comm]
      exact proj_zero_add_proj_one 𝒜 x.oddCoeff)
    (DirectSum.linearMap_ext R fun p ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one p with rfl | rfl
      · rw [oddDualProjLin_of_mem_same 𝒜 y,
          oddDualProjLin_of_mem_ne 𝒜 (by decide : (0 : ZMod 2) ≠ 1) y, map_zero, add_zero]
      · rw [oddDualProjLin_of_mem_ne 𝒜 (by decide : (1 : ZMod 2) ≠ 0) y,
          oddDualProjLin_of_mem_same 𝒜 y, map_zero, zero_add])

instance instGradedAlgebraOddDual : GradedAlgebra (oddDualGrading 𝒜) :=
  { instDecompositionOddDualGrading 𝒜 with
    one_mem := ⟨SetLike.GradedOne.one_mem, zero_mem _⟩
    mul_mem := fun {p q x y} hx hy ↦ by
      rw [mem_oddDualGrading_iff] at hx hy ⊢
      refine ⟨SetLike.GradedMul.mul_mem hx.1 hy.1, ?_⟩
      dsimp
      have hsx : parityInvolution 𝒜 x.evenCoeff ∈ 𝒜 p :=
        parityTwist_one 𝒜 ▸ parityTwist_mem 𝒜 1 hx.1
      have h1 : parityInvolution 𝒜 x.evenCoeff * y.oddCoeff ∈ 𝒜 (p + (q + 1)) :=
        SetLike.GradedMul.mul_mem hsx hy.2
      have h2 : x.oddCoeff * y.evenCoeff ∈ 𝒜 ((p + 1) + q) :=
        SetLike.GradedMul.mul_mem hx.2 hy.1
      rw [show p + (q + 1) = p + q + 1 by ring] at h1
      rw [show (p + 1) + q = p + q + 1 by ring] at h2
      exact add_mem h1 h2 }

instance instIsSuperCommutativeOddDual [IsSuperCommutative 𝒜] :
    IsSuperCommutative (oddDualGrading 𝒜) where
  mul_comm_koszul p q x y hx hy := by
    rw [mem_oddDualGrading_iff] at hx hy
    rcases eq_zero_or_eq_one p with rfl | rfl <;>
      rcases eq_zero_or_eq_one q with rfl | rfl
    · simp only [koszulSign_zero_left, one_smul]
      refine OddDual.ext (by simpa using IsSuperCommutative.mul_comm_koszul hx.1 hy.1) ?_
      dsimp
      rw [parityInvolution_of_mem_zero 𝒜 hx.1, parityInvolution_of_mem_zero 𝒜 hy.1,
        (commute_of_mem_zero hx.1 y.oddCoeff).eq,
        (commute_of_mem_zero hy.1 x.oddCoeff).eq, add_comm]
    · simp only [koszulSign_zero_left, one_smul]
      refine OddDual.ext (by simpa using IsSuperCommutative.mul_comm_koszul hx.1 hy.1) ?_
      dsimp
      rw [parityInvolution_of_mem_zero 𝒜 hx.1, parityInvolution_of_mem_one 𝒜 hy.1,
        (commute_of_mem_zero hx.1 y.oddCoeff).eq, neg_mul,
        odd_mul_odd_comm hx.2 hy.1, add_comm]
    · simp only [koszulSign_zero_right, one_smul]
      refine OddDual.ext (by simpa using IsSuperCommutative.mul_comm_koszul hx.1 hy.1) ?_
      dsimp
      have hx2_0 : x.oddCoeff ∈ 𝒜 0 := by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hx.2
      rw [parityInvolution_of_mem_one 𝒜 hx.1, parityInvolution_of_mem_zero 𝒜 hy.1,
        neg_mul, odd_mul_odd_comm hx.1 hy.2, neg_neg,
        (commute_of_mem_zero hx2_0 y.evenCoeff).eq, add_comm]
    · simp only [koszulSign_one_one, Units.neg_smul, one_smul]
      refine OddDual.ext (odd_mul_odd_comm hx.1 hy.1) ?_
      dsimp
      have hx2_0 : x.oddCoeff ∈ 𝒜 0 := by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hx.2
      have hy2_0 : y.oddCoeff ∈ 𝒜 0 := by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hy.2
      rw [parityInvolution_of_mem_one 𝒜 hx.1, parityInvolution_of_mem_one 𝒜 hy.1,
        neg_mul, neg_mul, (commute_of_mem_zero hy2_0 x.evenCoeff).symm.eq,
        (commute_of_mem_zero hx2_0 y.evenCoeff).eq]; abel

end OddDualAlgebra

/-- Four-component Grassmann algebra `Λ_B(η₁, η₂)` over a commutative `R`-algebra `B`, realized as
the iterated odd dual extension `OddDual (oddDualGrading (purelyEvenGrading R B))`. -/
abbrev Grassmann2 (R B : Type*) [CommRing R] [CommRing B] [Algebra R B] : Type _ :=
  OddDual (oddDualGrading (purelyEvenGrading R B))

/-- Grading of `Grassmann2 R B`. -/
abbrev grassmann2Grading (R B : Type*) [CommRing R] [CommRing B] [Algebra R B] :
    ZMod 2 → Submodule R (Grassmann2 R B) :=
  oddDualGrading (oddDualGrading (purelyEvenGrading R B))

/-- First independent odd generator `e₁` of `Grassmann2 R B`. -/
def grassmann2Gen1 (R B : Type*) [CommRing R] [CommRing B] [Algebra R B] : Grassmann2 R B :=
  ⟨⟨0, 1⟩, ⟨0, 0⟩⟩

/-- The body coefficient of `grassmann2Gen1 R B` is `θ₁ = ⟨0, 1⟩`. -/
@[simp, grind =] theorem grassmann2Gen1_evenCoeff (R B : Type*) [CommRing R] [CommRing B]
    [Algebra R B] : (grassmann2Gen1 R B).evenCoeff = ⟨0, 1⟩ := by rfl

/-- The `θ₂` coefficient of `grassmann2Gen1 R B` is `0`. -/
@[simp, grind =] theorem grassmann2Gen1_oddCoeff (R B : Type*) [CommRing R] [CommRing B]
    [Algebra R B] : (grassmann2Gen1 R B).oddCoeff = 0 := by rfl

/-- Second independent odd generator `e₂` of `Grassmann2 R B`. -/
def grassmann2Gen2 (R B : Type*) [CommRing R] [CommRing B] [Algebra R B] : Grassmann2 R B :=
  ⟨⟨0, 0⟩, ⟨1, 0⟩⟩

/-- The body coefficient of `grassmann2Gen2 R B` is `0`. -/
@[simp, grind =] theorem grassmann2Gen2_evenCoeff (R B : Type*) [CommRing R] [CommRing B]
    [Algebra R B] : (grassmann2Gen2 R B).evenCoeff = 0 := by rfl

/-- The `θ₂` coefficient of `grassmann2Gen2 R B` is `1`. -/
@[simp, grind =] theorem grassmann2Gen2_oddCoeff (R B : Type*) [CommRing R] [CommRing B]
    [Algebra R B] : (grassmann2Gen2 R B).oddCoeff = ⟨1, 0⟩ := by rfl

/-- The first Grassmann generator `e₁` is odd (`ZMod 2`-degree `1`). -/
theorem grassmann2Gen1_mem_one (R B : Type*) [CommRing R] [CommRing B] [Algebra R B] :
    grassmann2Gen1 R B ∈ grassmann2Grading R B 1 := by
  simp [show (1 : ZMod 2) + 1 = 0 by decide]

/-- The second Grassmann generator `e₂` is odd (`ZMod 2`-degree `1`). -/
theorem grassmann2Gen2_mem_one (R B : Type*) [CommRing R] [CommRing B] [Algebra R B] :
    grassmann2Gen2 R B ∈ grassmann2Grading R B 1 := by
  simp [show (1 : ZMod 2) + 1 = 0 by decide]

/-- In `Grassmann2 R B` over any nontrivial commutative `R`-algebra `B`, the product `e₁ * e₂` of
its two odd generators is nonzero. -/
theorem grassmann2Gen1_mul_gen2_ne_zero (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]
    [Nontrivial B] : grassmann2Gen1 R B * grassmann2Gen2 R B ≠ 0 := by
  intro h
  have h1 := congrArg (fun z : Grassmann2 R B ↦ z.oddCoeff.oddCoeff) h
  have hmem1 : (⟨0, (1 : B)⟩ : OddDual (purelyEvenGrading R B)) ∈
      oddDualGrading (purelyEvenGrading R B) 1 := by
    simp [show (1 : ZMod 2) + 1 = 0 by decide]
  simp only [oddDual_mul_oddCoeff, grassmann2Gen1_evenCoeff, grassmann2Gen2_oddCoeff,
    grassmann2Gen1_oddCoeff, grassmann2Gen2_evenCoeff, mul_zero, add_zero, oddDual_zero_oddCoeff]
    at h1
  rw [parityInvolution_of_mem_one _ hmem1] at h1
  simp at h1

/-! ### 2. Superderivative `D`, Superconformal Constraint, and Super-Coadjoint Calculus -/

section SuperCalculus

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]

/-- Componentwise lifted even derivation `∂̂(a, b) = (d0 a, d0 b)` on `OddDual 𝒜`. -/
def oddDualLiftDeriv (d0 : A →ₗ[R] A) : OddDual 𝒜 →ₗ[R] OddDual 𝒜 where
  toFun x := ⟨d0 x.evenCoeff, d0 x.oddCoeff⟩
  map_add' _ _ := OddDual.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' _ _ := OddDual.ext (map_smul _ _ _) (map_smul _ _ _)

@[simp, grind =] theorem oddDualLiftDeriv_evenCoeff (d0 : A →ₗ[R] A) (x : OddDual 𝒜) :
    (oddDualLiftDeriv 𝒜 d0 x).evenCoeff = d0 x.evenCoeff := by rfl

@[simp, grind =] theorem oddDualLiftDeriv_oddCoeff (d0 : A →ₗ[R] A) (x : OddDual 𝒜) :
    (oddDualLiftDeriv 𝒜 d0 x).oddCoeff = d0 x.oddCoeff := by rfl

/-- Componentwise evaluation of `oddDualLiftDeriv 𝒜 d0 x`. -/
theorem oddDualLiftDeriv_apply (d0 : A →ₗ[R] A) (x : OddDual 𝒜) :
    oddDualLiftDeriv 𝒜 d0 x = ⟨d0 x.evenCoeff, d0 x.oddCoeff⟩ :=
  OddDual.ext (oddDualLiftDeriv_evenCoeff 𝒜 d0 x) (oddDualLiftDeriv_oddCoeff 𝒜 d0 x)

/-- An even superderivation `d0` on `(A, 𝒜)` lifts to an even superderivation on
`(OddDual 𝒜, oddDualGrading 𝒜)`. -/
theorem isSuperderivation_oddDualLiftDeriv {d0 : A →ₗ[R] A}
    (hd : IsSuperderivation 𝒜 0 d0) :
    IsSuperderivation (oddDualGrading 𝒜) 0 (oddDualLiftDeriv 𝒜 d0) := by
  rw [isSuperderivation_iff]
  have hcomm_inv : ∀ a : A, d0 (parityInvolution 𝒜 a) = parityInvolution 𝒜 (d0 a) := by
    intro a
    have h0 : d0 (proj 𝒜 0 a) ∈ 𝒜 0 := by simpa using hd.map_mem (proj_mem 𝒜 0 a)
    have h1 : d0 (proj 𝒜 1 a) ∈ 𝒜 1 := by simpa using hd.map_mem (proj_mem 𝒜 1 a)
    conv_lhs => rw [← proj_zero_add_proj_one 𝒜 a]
    conv_rhs => rw [← proj_zero_add_proj_one 𝒜 a]
    rw [map_add, parityInvolution_of_mem_zero 𝒜 (proj_mem 𝒜 0 a),
      parityInvolution_of_mem_one 𝒜 (proj_mem 𝒜 1 a), map_add, map_neg,
      map_add, map_add, parityInvolution_of_mem_zero 𝒜 h0,
      parityInvolution_of_mem_one 𝒜 h1]
  refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun p x hx ↦ ?_, fun p x hx y ↦ ?_⟩
  · rw [add_zero]
    rw [mem_oddDualGrading_iff] at hx ⊢
    exact ⟨by simpa using hd.map_mem hx.1, by simpa using hd.map_mem hx.2⟩
  · rw [koszulSign_zero_left, one_smul]
    rw [mem_oddDualGrading_iff] at hx
    have hsx : parityInvolution 𝒜 x.evenCoeff ∈ 𝒜 p :=
      parityTwist_one 𝒜 ▸ parityTwist_mem 𝒜 1 hx.1
    refine OddDual.ext ?_ ?_
    · simp only [oddDualLiftDeriv_evenCoeff, oddDual_mul_evenCoeff]
      simpa using hd.leibniz hx.1 y.evenCoeff
    · simp only [oddDualLiftDeriv_oddCoeff, oddDual_mul_oddCoeff, oddDualLiftDeriv_evenCoeff,
        oddDual_add_oddCoeff]
      rw [map_add, hd.leibniz hsx y.oddCoeff, hd.leibniz hx.2 y.evenCoeff]
      simp only [koszulSign_zero_left, one_smul, hcomm_inv]
      abel

/-- Odd superderivative `D(a, b) = (b, d0 a)` (`D = ∂_θ + θ d0`) on `OddDual 𝒜`. -/
def superDeriv (d0 : A →ₗ[R] A) : OddDual 𝒜 →ₗ[R] OddDual 𝒜 where
  toFun x := ⟨x.oddCoeff, d0 x.evenCoeff⟩
  map_add' _ _ := OddDual.ext rfl (map_add _ _ _)
  map_smul' _ _ := OddDual.ext rfl (map_smul _ _ _)

@[simp, grind =] theorem superDeriv_evenCoeff (d0 : A →ₗ[R] A) (x : OddDual 𝒜) :
    (superDeriv 𝒜 d0 x).evenCoeff = x.oddCoeff := by rfl

@[simp, grind =] theorem superDeriv_oddCoeff (d0 : A →ₗ[R] A) (x : OddDual 𝒜) :
    (superDeriv 𝒜 d0 x).oddCoeff = d0 x.evenCoeff := by rfl

/-- Componentwise evaluation of `superDeriv 𝒜 d0 x`. -/
theorem superDeriv_apply (d0 : A →ₗ[R] A) (x : OddDual 𝒜) :
    superDeriv 𝒜 d0 x = ⟨x.oddCoeff, d0 x.evenCoeff⟩ :=
  OddDual.ext (superDeriv_evenCoeff 𝒜 d0 x) (superDeriv_oddCoeff 𝒜 d0 x)

/-- Fundamental identity `D² = ∂̂` (`superDeriv ∘ superDeriv = oddDualLiftDeriv`). -/
@[simp, grind =] theorem superDeriv_comp_self (d0 : A →ₗ[R] A) :
    (superDeriv 𝒜 d0).comp (superDeriv 𝒜 d0) = oddDualLiftDeriv 𝒜 d0 :=
  LinearMap.ext fun _ ↦ rfl

/-- Pointwise form of the fundamental identity `D (D x) = ∂̂ x`. -/
theorem superDeriv_superDeriv (d0 : A →ₗ[R] A) (x : OddDual 𝒜) :
    superDeriv 𝒜 d0 (superDeriv 𝒜 d0 x) = oddDualLiftDeriv 𝒜 d0 x := by rfl

/-- `superDeriv 𝒜 d0` is an odd (`ZMod 2`-degree `1`) superderivation of `OddDual 𝒜` whenever `d0`
is an even superderivation of `A`. -/
theorem isSuperderivation_superDeriv {d0 : A →ₗ[R] A} (hd : IsSuperderivation 𝒜 0 d0) :
    IsSuperderivation (oddDualGrading 𝒜) 1 (superDeriv 𝒜 d0) := by
  rw [isSuperderivation_iff]
  refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun p x hx ↦ ?_, fun p x hx y ↦ ?_⟩
  · rw [mem_oddDualGrading_iff] at hx ⊢
    refine ⟨hx.2, ?_⟩
    have hp : p + 1 + 1 = p := by rcases eq_zero_or_eq_one p with rfl | rfl <;> decide
    rw [hp]
    simpa using hd.map_mem hx.1
  · rw [mem_oddDualGrading_iff] at hx
    refine OddDual.ext ?_ ?_
    · rcases eq_zero_or_eq_one p with rfl | rfl
      · simp [parityInvolution_of_mem_zero 𝒜 hx.1, add_comm]
      · simp [parityInvolution_of_mem_one 𝒜 hx.1, add_comm]
    · have hleib : d0 (x.evenCoeff * y.evenCoeff) =
          d0 x.evenCoeff * y.evenCoeff + x.evenCoeff * d0 y.evenCoeff := by
        simpa using hd.leibniz hx.1 y.evenCoeff
      rcases eq_zero_or_eq_one p with rfl | rfl
      · simp only [koszulSign_zero_right, one_smul, superDeriv_oddCoeff, superDeriv_evenCoeff,
          oddDual_mul_evenCoeff, oddDual_mul_oddCoeff, oddDual_add_oddCoeff]
        rw [hleib, parityInvolution_of_mem_one 𝒜 hx.2, parityInvolution_of_mem_zero 𝒜 hx.1,
          neg_mul]
        abel
      · have hx2_0 : x.oddCoeff ∈ 𝒜 0 := by
          simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hx.2
        simp only [koszulSign_one_one, Units.neg_smul, one_smul, superDeriv_oddCoeff,
          superDeriv_evenCoeff, oddDual_mul_evenCoeff, oddDual_mul_oddCoeff, oddDual_add_oddCoeff,
          oddDual_neg_oddCoeff]
        rw [hleib, parityInvolution_of_mem_zero 𝒜 hx2_0, parityInvolution_of_mem_one 𝒜 hx.1,
          neg_mul, neg_add_rev, neg_neg]
        abel

/-- Superconformal condition `D x̃ = θ̃ * D θ̃` on `(x̃, θ̃)` (`x̃` even, `θ̃` odd):
for `x̃ = ⟨f, α⟩ ∈ (OddDual 𝒜)_0` and `θ̃ = ⟨ψ, g⟩ ∈ (OddDual 𝒜)_1` over a supercommutative
`(A, 𝒜)`, `D x̃ = θ̃ * D θ̃` holds iff `α = g * ψ` and `d0 f = g² - ψ * d0 ψ`. -/
theorem isSuperconformalPair_iff [IsSuperCommutative 𝒜] (d0 : A →ₗ[R] A)
    {xTilde thetaTilde : OddDual 𝒜}
    (_hx : xTilde ∈ oddDualGrading 𝒜 0) (hth : thetaTilde ∈ oddDualGrading 𝒜 1) :
    superDeriv 𝒜 d0 xTilde = thetaTilde * superDeriv 𝒜 d0 thetaTilde ↔
      xTilde.oddCoeff = thetaTilde.oddCoeff * thetaTilde.evenCoeff ∧
      d0 xTilde.evenCoeff =
        thetaTilde.oddCoeff ^ 2 - thetaTilde.evenCoeff * d0 thetaTilde.evenCoeff := by
  rw [mem_oddDualGrading_iff] at hth
  have hg0 : thetaTilde.oddCoeff ∈ 𝒜 0 := by
    simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hth.2
  rw [OddDual.ext_iff]
  simp only [superDeriv_evenCoeff, superDeriv_oddCoeff, oddDual_mul_evenCoeff, oddDual_mul_oddCoeff]
  rw [parityInvolution_of_mem_one 𝒜 hth.1, (commute_of_mem_zero hg0 thetaTilde.evenCoeff).symm.eq,
    neg_mul, ← sq, add_comm (-_), ← sub_eq_add_neg]

/-- Infinitesimal super-coadjoint operator on `OddDual 𝒜`:
`δ_F^{(q)} B* = -F (∂̂ B*) - (1/2) (D F)(D B*) - (3/2) (∂̂ F) B* - q D (∂̂² F)`. -/
noncomputable def superCoadjointOp [Invertible (2 : R)] (d0 : A →ₗ[R] A) (q : R)
    (F Bstar : OddDual 𝒜) : OddDual 𝒜 :=
  -(F * oddDualLiftDeriv 𝒜 d0 Bstar) -
    (⅟(2 : R)) • (superDeriv 𝒜 d0 F * superDeriv 𝒜 d0 Bstar) -
    ((3 : R) * ⅟(2 : R)) • (oddDualLiftDeriv 𝒜 d0 F * Bstar) -
    q • superDeriv 𝒜 d0 (oddDualLiftDeriv 𝒜 d0 (oddDualLiftDeriv 𝒜 d0 F))

/-- **Exact component expansion of the infinitesimal super-coadjoint operator**:
for any even generator `F = ⟨ξ, ε⟩ ∈ (OddDual 𝒜)_0` (`ξ ∈ 𝒜 0`, `ε ∈ 𝒜 1`) and any odd coadjoint
superfield `B* = ⟨u, D⟩ ∈ (OddDual 𝒜)_1` (`u ∈ 𝒜 1`, `D ∈ 𝒜 0`),
`(δ_F^{(q)} B*).evenCoeff = -ξ ∂u - (3/2) (∂ξ) u - (1/2) ε D - q ∂²ε` and
`(δ_F^{(q)} B*).oddCoeff = -ξ ∂D - 2 (∂ξ) D - (1/2) ε ∂u - (3/2) (∂ε) u - q ∂³ξ`. -/
theorem superCoadjointOp_components [Invertible (2 : R)] {d0 : A →ₗ[R] A}
    (hd : IsSuperderivation 𝒜 0 d0) (q : R) {F Bstar : OddDual 𝒜}
    (hF : F ∈ oddDualGrading 𝒜 0) (_hB : Bstar ∈ oddDualGrading 𝒜 1) :
    (superCoadjointOp 𝒜 d0 q F Bstar).evenCoeff =
        -(F.evenCoeff * d0 Bstar.evenCoeff) -
          ((3 : R) * ⅟(2 : R)) • (d0 F.evenCoeff * Bstar.evenCoeff) -
          (⅟(2 : R)) • (F.oddCoeff * Bstar.oddCoeff) -
          q • d0 (d0 F.oddCoeff) ∧
      (superCoadjointOp 𝒜 d0 q F Bstar).oddCoeff =
        -(F.evenCoeff * d0 Bstar.oddCoeff) -
          (2 : R) • (d0 F.evenCoeff * Bstar.oddCoeff) -
          (⅟(2 : R)) • (F.oddCoeff * d0 Bstar.evenCoeff) -
          ((3 : R) * ⅟(2 : R)) • (d0 F.oddCoeff * Bstar.evenCoeff) -
          q • d0 (d0 (d0 F.evenCoeff)) := by
  rw [mem_oddDualGrading_iff] at hF
  have hξ0 : F.evenCoeff ∈ 𝒜 0 := hF.1
  have hε1 : F.oddCoeff ∈ 𝒜 1 := hF.2
  have hdξ0 : d0 F.evenCoeff ∈ 𝒜 0 := by simpa using hd.map_mem hξ0
  refine ⟨?_, ?_⟩
  · unfold superCoadjointOp
    simp only [oddDual_sub_evenCoeff, oddDual_neg_evenCoeff, oddDual_mul_evenCoeff,
      oddDualLiftDeriv_evenCoeff, oddDual_smul_evenCoeff, superDeriv_evenCoeff]
    abel
  · unfold superCoadjointOp
    simp only [oddDual_sub_oddCoeff, oddDual_neg_oddCoeff, oddDual_mul_oddCoeff,
      oddDualLiftDeriv_evenCoeff, oddDualLiftDeriv_oddCoeff, oddDual_smul_oddCoeff,
      superDeriv_evenCoeff, superDeriv_oddCoeff]
    rw [parityInvolution_of_mem_zero 𝒜 hξ0, parityInvolution_of_mem_one 𝒜 hε1,
      parityInvolution_of_mem_zero 𝒜 hdξ0, neg_mul, smul_add, smul_add, smul_neg]
    have h2 : (⅟(2 : R) + (3 : R) * ⅟(2 : R)) = (2 : R) := by
      have h4 : (1 : R) + 3 = 2 * 2 := by ring
      calc ⅟(2 : R) + (3 : R) * ⅟(2 : R) = ((1 : R) + 3) * ⅟(2 : R) := by ring
        _ = (2 : R) * ((2 : R) * ⅟(2 : R)) := by rw [h4, mul_assoc]
        _ = (2 : R) := by rw [mul_invOf_self, mul_one]
    have hcombine : -((⅟(2 : R)) • (d0 F.evenCoeff * Bstar.oddCoeff)) -
        ((3 : R) * ⅟(2 : R)) • (d0 F.evenCoeff * Bstar.oddCoeff) =
        -((2 : R) • (d0 F.evenCoeff * Bstar.oddCoeff)) := by
      rw [sub_eq_add_neg, ← neg_add, ← add_smul, h2]
    have hone_minus_half : -(F.oddCoeff * d0 Bstar.evenCoeff) -
        -((⅟(2 : R)) • (F.oddCoeff * d0 Bstar.evenCoeff)) =
        -((⅟(2 : R)) • (F.oddCoeff * d0 Bstar.evenCoeff)) := by
      have hid : (1 : R) - ⅟(2 : R) = ⅟(2 : R) := by
        have h1 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self (2 : R)
        linear_combination -h1
      calc -(F.oddCoeff * d0 Bstar.evenCoeff) -
            -((⅟(2 : R)) • (F.oddCoeff * d0 Bstar.evenCoeff))
          = -(((1 : R) - ⅟(2 : R)) • (F.oddCoeff * d0 Bstar.evenCoeff)) := by
              rw [sub_smul, one_smul]; abel
        _ = -((⅟(2 : R)) • (F.oddCoeff * d0 Bstar.evenCoeff)) := by rw [hid]
    calc -(F.evenCoeff * d0 Bstar.oddCoeff + F.oddCoeff * d0 Bstar.evenCoeff) -
          (-((⅟(2 : R)) • (F.oddCoeff * d0 Bstar.evenCoeff)) +
            (⅟(2 : R)) • (d0 F.evenCoeff * Bstar.oddCoeff)) -
          (((3 : R) * ⅟(2 : R)) • (d0 F.evenCoeff * Bstar.oddCoeff) +
            ((3 : R) * ⅟(2 : R)) • (d0 F.oddCoeff * Bstar.evenCoeff)) -
          q • d0 (d0 (d0 F.evenCoeff))
        = -(F.evenCoeff * d0 Bstar.oddCoeff) +
            (-((⅟(2 : R)) • (d0 F.evenCoeff * Bstar.oddCoeff)) -
              ((3 : R) * ⅟(2 : R)) • (d0 F.evenCoeff * Bstar.oddCoeff)) +
            (-(F.oddCoeff * d0 Bstar.evenCoeff) -
              -((⅟(2 : R)) • (F.oddCoeff * d0 Bstar.evenCoeff))) -
            ((3 : R) * ⅟(2 : R)) • (d0 F.oddCoeff * Bstar.evenCoeff) -
            q • d0 (d0 (d0 F.evenCoeff)) := by abel
      _ = -(F.evenCoeff * d0 Bstar.oddCoeff) -
            (2 : R) • (d0 F.evenCoeff * Bstar.oddCoeff) -
            (⅟(2 : R)) • (F.oddCoeff * d0 Bstar.evenCoeff) -
            ((3 : R) * ⅟(2 : R)) • (d0 F.oddCoeff * Bstar.evenCoeff) -
            q • d0 (d0 (d0 F.evenCoeff)) := by
            rw [hcombine, hone_minus_half]; abel

/-- Subtracting the naive total-derivative formula `-ξ ∂D - 2 (∂ξ) D - (3/2) ∂(ε u) - q ∂³ξ` from
the true `(superCoadjointOp 𝒜 d0 q F Bstar).oddCoeff` leaves `ε * d0 u`. -/
theorem superCoadjointOp_oddCoeff_sub_naive [Invertible (2 : R)] {d0 : A →ₗ[R] A}
    (hd : IsSuperderivation 𝒜 0 d0) (q : R) {F Bstar : OddDual 𝒜}
    (hF : F ∈ oddDualGrading 𝒜 0) (hB : Bstar ∈ oddDualGrading 𝒜 1) :
    (superCoadjointOp 𝒜 d0 q F Bstar).oddCoeff -
      (-(F.evenCoeff * d0 Bstar.oddCoeff) -
        (2 : R) • (d0 F.evenCoeff * Bstar.oddCoeff) -
        ((3 : R) * ⅟(2 : R)) • d0 (F.oddCoeff * Bstar.evenCoeff) -
        q • d0 (d0 (d0 F.evenCoeff))) =
      F.oddCoeff * d0 Bstar.evenCoeff := by
  rw [(superCoadjointOp_components 𝒜 hd q hF hB).2]
  have hε1 : F.oddCoeff ∈ 𝒜 1 := ((mem_oddDualGrading_iff 𝒜).mp hF).2
  have hleib : d0 (F.oddCoeff * Bstar.evenCoeff) =
      d0 F.oddCoeff * Bstar.evenCoeff + F.oddCoeff * d0 Bstar.evenCoeff := by
    simpa using hd.leibniz hε1 Bstar.evenCoeff
  rw [hleib, smul_add]
  have hdiff : ((3 : R) * ⅟(2 : R) - ⅟(2 : R)) = (1 : R) := by
    have h1 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self (2 : R)
    linear_combination h1
  calc (-(F.evenCoeff * d0 Bstar.oddCoeff) - (2 : R) • (d0 F.evenCoeff * Bstar.oddCoeff) -
          (⅟(2 : R)) • (F.oddCoeff * d0 Bstar.evenCoeff) -
          ((3 : R) * ⅟(2 : R)) • (d0 F.oddCoeff * Bstar.evenCoeff) -
          q • d0 (d0 (d0 F.evenCoeff))) -
        (-(F.evenCoeff * d0 Bstar.oddCoeff) - (2 : R) • (d0 F.evenCoeff * Bstar.oddCoeff) -
          (((3 : R) * ⅟(2 : R)) • (d0 F.oddCoeff * Bstar.evenCoeff) +
            ((3 : R) * ⅟(2 : R)) • (F.oddCoeff * d0 Bstar.evenCoeff)) -
          q • d0 (d0 (d0 F.evenCoeff)))
      = ((3 : R) * ⅟(2 : R) - ⅟(2 : R)) • (F.oddCoeff * d0 Bstar.evenCoeff) := by
          rw [sub_smul]; abel
    _ = F.oddCoeff * d0 Bstar.evenCoeff := by rw [hdiff, one_smul]

end SuperCalculus

/-! ### 3. Smooth Real Functions, Bosonic Super-Schwarzian Bridge, and Grassmann Witness -/

/-- Commutative `ℝ`-algebra of `C^∞` functions `ℝ → ℝ` carrying the derivation `deriv`. -/
@[ext]
structure SmoothRealFun where
  /-- Underlying smooth function `ℝ → ℝ`. -/
  toFun : ℝ → ℝ
  /-- `C^∞` smoothness on `ℝ`. -/
  contDiff : ContDiff ℝ ∞ toFun

instance instFunLikeSmoothRealFun : FunLike SmoothRealFun ℝ ℝ where
  coe := SmoothRealFun.toFun
  coe_injective f g h := by cases f; cases g; congr

namespace SmoothRealFun

/-- Smoothness of the coerced function underlying a `SmoothRealFun`. -/
@[fun_prop] theorem contDiff_coe (f : SmoothRealFun) : ContDiff ℝ ∞ f := f.contDiff

/-- Differentiability of a `SmoothRealFun` on `ℝ`. -/
@[fun_prop] theorem differentiable_coe (f : SmoothRealFun) : Differentiable ℝ f :=
  f.contDiff.differentiable (by simp)

/-- Pointwise differentiability of a `SmoothRealFun`. -/
@[fun_prop] theorem differentiableAt_coe (f : SmoothRealFun) (x : ℝ) : DifferentiableAt ℝ f x :=
  f.differentiable_coe x

/-- Unfolding of `SmoothRealFun` coercion on structure construction. -/
@[simp] theorem coe_mk (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ⇑(⟨f, hf⟩ : SmoothRealFun) = f := by rfl

end SmoothRealFun

noncomputable instance instCommRingSmoothRealFun : CommRing SmoothRealFun where
  zero := ⟨fun _ ↦ 0, contDiff_const⟩
  one := ⟨fun _ ↦ 1, contDiff_const⟩
  add f g := ⟨fun x ↦ f.toFun x + g.toFun x, ContDiff.add f.contDiff g.contDiff⟩
  neg f := ⟨fun x ↦ -f.toFun x, ContDiff.neg f.contDiff⟩
  sub f g := ⟨fun x ↦ f.toFun x - g.toFun x, ContDiff.sub f.contDiff g.contDiff⟩
  mul f g := ⟨fun x ↦ f.toFun x * g.toFun x, ContDiff.mul f.contDiff g.contDiff⟩
  nsmul n f := ⟨fun x ↦ n • f.toFun x, by
    simpa only [nsmul_eq_mul] using ContDiff.mul (contDiff_const (c := (n : ℝ))) f.contDiff⟩
  zsmul z f := ⟨fun x ↦ z • f.toFun x, by
    simpa only [zsmul_eq_mul] using ContDiff.mul (contDiff_const (c := (z : ℝ))) f.contDiff⟩
  npow n f := ⟨fun x ↦ f.toFun x ^ n, ContDiff.pow f.contDiff n⟩
  natCast n := ⟨fun _ ↦ n, contDiff_const⟩
  intCast z := ⟨fun _ ↦ z, contDiff_const⟩
  add_assoc _ _ _ := SmoothRealFun.ext (funext fun _ ↦ add_assoc _ _ _)
  zero_add _ := SmoothRealFun.ext (funext fun _ ↦ zero_add _)
  add_zero _ := SmoothRealFun.ext (funext fun _ ↦ add_zero _)
  nsmul_zero _ := SmoothRealFun.ext (funext fun _ ↦ zero_nsmul _)
  nsmul_succ _ _ := SmoothRealFun.ext (funext fun _ ↦ succ_nsmul _ _)
  zsmul_zero' _ := SmoothRealFun.ext (funext fun _ ↦ zero_zsmul _)
  zsmul_succ' _ _ := SmoothRealFun.ext (funext fun _ ↦ SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := SmoothRealFun.ext (funext fun _ ↦ SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := SmoothRealFun.ext (funext fun _ ↦ neg_add_cancel _)
  add_comm _ _ := SmoothRealFun.ext (funext fun _ ↦ add_comm _ _)
  sub_eq_add_neg _ _ := SmoothRealFun.ext (funext fun _ ↦ sub_eq_add_neg _ _)
  mul_assoc _ _ _ := SmoothRealFun.ext (funext fun _ ↦ mul_assoc _ _ _)
  one_mul _ := SmoothRealFun.ext (funext fun _ ↦ one_mul _)
  mul_one _ := SmoothRealFun.ext (funext fun _ ↦ mul_one _)
  zero_mul _ := SmoothRealFun.ext (funext fun _ ↦ zero_mul _)
  mul_zero _ := SmoothRealFun.ext (funext fun _ ↦ mul_zero _)
  left_distrib _ _ _ := SmoothRealFun.ext (funext fun _ ↦ mul_add _ _ _)
  right_distrib _ _ _ := SmoothRealFun.ext (funext fun _ ↦ add_mul _ _ _)
  mul_comm _ _ := SmoothRealFun.ext (funext fun _ ↦ mul_comm _ _)
  npow_zero _ := SmoothRealFun.ext (funext fun _ ↦ pow_zero _)
  npow_succ _ _ := SmoothRealFun.ext (funext fun _ ↦ pow_succ _ _)
  natCast_zero := SmoothRealFun.ext (funext fun _ ↦ Nat.cast_zero)
  natCast_succ n := SmoothRealFun.ext (funext fun _ ↦ Nat.cast_succ n)
  intCast_ofNat n := SmoothRealFun.ext (funext fun _ ↦ Int.cast_natCast n)
  intCast_negSucc n := SmoothRealFun.ext (funext fun _ ↦ Int.cast_negSucc n)

noncomputable instance instAlgebraSmoothRealFun : Algebra ℝ SmoothRealFun where
  smul r f := ⟨fun x ↦ r * f.toFun x, ContDiff.mul contDiff_const f.contDiff⟩
  algebraMap :=
    { toFun r := ⟨fun _ ↦ r, contDiff_const⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }
  commutes' _ _ := SmoothRealFun.ext (funext fun _ ↦ mul_comm _ _)
  smul_def' _ _ := rfl

namespace SmoothRealFun

/-- Zero smooth function coerces to `0`. -/
@[simp, norm_cast] theorem coe_zero : ⇑(0 : SmoothRealFun) = 0 := by rfl

/-- Unit smooth function coerces to `1`. -/
@[simp, norm_cast] theorem coe_one : ⇑(1 : SmoothRealFun) = 1 := by rfl

/-- Addition of smooth functions commutes with coercion to `ℝ → ℝ`. -/
@[simp, norm_cast] theorem coe_add (f g : SmoothRealFun) : ⇑(f + g) = ⇑f + ⇑g := by rfl

/-- Negation of a smooth function commutes with coercion to `ℝ → ℝ`. -/
@[simp, norm_cast] theorem coe_neg (f : SmoothRealFun) : ⇑(-f) = -⇑f := by rfl

/-- Subtraction of smooth functions commutes with coercion to `ℝ → ℝ`. -/
@[simp, norm_cast] theorem coe_sub (f g : SmoothRealFun) : ⇑(f - g) = ⇑f - ⇑g := by rfl

/-- Multiplication of smooth functions commutes with coercion to `ℝ → ℝ`. -/
@[simp, norm_cast] theorem coe_mul (f g : SmoothRealFun) : ⇑(f * g) = ⇑f * ⇑g := by rfl

/-- Scalar multiplication of a smooth function commutes with coercion to `ℝ → ℝ`. -/
@[simp, norm_cast] theorem coe_smul (r : ℝ) (f : SmoothRealFun) : ⇑(r • f) = r • ⇑f := by rfl

end SmoothRealFun

instance instNontrivialSmoothRealFun : Nontrivial SmoothRealFun :=
  ⟨⟨1, 0, fun h ↦ by
    have h0 := congrArg (fun f : SmoothRealFun ↦ f 0) h
    simp [SmoothRealFun.coe_one, SmoothRealFun.coe_zero] at h0⟩⟩

/-- Ordinary derivative on `SmoothRealFun`. -/
noncomputable def smoothRealDeriv : SmoothRealFun →ₗ[ℝ] SmoothRealFun where
  toFun f := ⟨deriv f.toFun, contDiff_of_differentiable_iteratedDeriv fun m _ ↦ by
    have hm : ∀ k : ℕ, iteratedDeriv k (deriv f.toFun) = iteratedDeriv (k + 1) f.toFun := by
      intro k
      induction k with
      | zero => ext x; rw [iteratedDeriv_zero, zero_add, iteratedDeriv_one]
      | succ k ih => ext x; rw [iteratedDeriv_succ, ih, ← iteratedDeriv_succ]
    rw [hm m]
    exact f.contDiff.differentiable_iteratedDeriv (m + 1)
      (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top _))⟩
  map_add' f g := SmoothRealFun.ext (funext fun x ↦ by
    change deriv (fun y ↦ f.toFun y + g.toFun y) x = deriv f.toFun x + deriv g.toFun x
    exact ((f.differentiableAt_coe x).hasDerivAt.fun_add
      (g.differentiableAt_coe x).hasDerivAt).deriv)
  map_smul' r f := SmoothRealFun.ext (funext fun x ↦ by
    change deriv (fun y ↦ r * f.toFun y) x = r * deriv f.toFun x
    exact ((f.differentiableAt_coe x).hasDerivAt.const_mul r).deriv)

/-- Pointwise evaluation of the derivative `smoothRealDeriv f`. -/
@[simp, grind =] theorem smoothRealDeriv_apply (f : SmoothRealFun) (x : ℝ) :
    smoothRealDeriv f x = deriv f x := by rfl

/-- The ordinary derivative `smoothRealDeriv` is an even superderivation on the purely even
commutative algebra `SmoothRealFun`. -/
theorem isSuperderivation_smoothRealDeriv :
    IsSuperderivation (purelyEvenGrading ℝ SmoothRealFun) 0 smoothRealDeriv := by
  rw [isSuperderivation_iff]
  refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun p f hf ↦ ?_, fun p f _ g ↦ ?_⟩
  · rcases eq_zero_or_eq_one p with rfl | rfl
    · exact mem_purelyEvenGrading_zero _ _ _
    · rw [(mem_purelyEvenGrading_one_iff ℝ SmoothRealFun).mp hf, map_zero]; exact zero_mem _
  · rw [koszulSign_zero_left, one_smul]
    exact SmoothRealFun.ext (funext fun x ↦ by
      change deriv (fun y ↦ f.toFun y * g.toFun y) x =
        deriv f.toFun x * g.toFun x + f.toFun x * deriv g.toFun x
      exact ((f.differentiableAt_coe x).hasDerivAt.fun_mul
        (g.differentiableAt_coe x).hasDerivAt).deriv)

/-- Lifted even spatial derivative `∂_x` on `Grassmann2 ℝ SmoothRealFun`. -/
noncomputable def grassmann2SmoothDeriv :
    Grassmann2 ℝ SmoothRealFun →ₗ[ℝ] Grassmann2 ℝ SmoothRealFun :=
  oddDualLiftDeriv _ (oddDualLiftDeriv _ smoothRealDeriv)

/-- The body (`θ₂⁰`) component of `grassmann2SmoothDeriv x` applies `∂_x` on `OddDual`. -/
@[simp, grind =] theorem grassmann2SmoothDeriv_evenCoeff (x : Grassmann2 ℝ SmoothRealFun) :
    (grassmann2SmoothDeriv x).evenCoeff =
      oddDualLiftDeriv (purelyEvenGrading ℝ SmoothRealFun) smoothRealDeriv x.evenCoeff := by
  rfl

/-- The `θ₂¹` component of `grassmann2SmoothDeriv x` applies `∂_x` on `OddDual`. -/
@[simp, grind =] theorem grassmann2SmoothDeriv_oddCoeff (x : Grassmann2 ℝ SmoothRealFun) :
    (grassmann2SmoothDeriv x).oddCoeff =
      oddDualLiftDeriv (purelyEvenGrading ℝ SmoothRealFun) smoothRealDeriv x.oddCoeff := by
  rfl

/-- The spatial derivative `grassmann2SmoothDeriv` is an even superderivation on
`Grassmann2 ℝ SmoothRealFun`. -/
theorem isSuperderivation_grassmann2SmoothDeriv :
    IsSuperderivation (grassmann2Grading ℝ SmoothRealFun) 0 grassmann2SmoothDeriv :=
  isSuperderivation_oddDualLiftDeriv _
    (isSuperderivation_oddDualLiftDeriv _ isSuperderivation_smoothRealDeriv)

/-- Concrete smooth Grassmann witness proving that `ε * ∂_x u ≠ 0` (so the super-coadjoint
`θ`-component disagrees with `-ξ D' - 2 ξ' D - (3/2) (ε u)' - q ξ'''`) on `ℝ`. -/
theorem smoothGrassmann2_coadjoint_discrepancy_ne_zero (q : ℝ) :
    ∃ F Bstar : OddDual (grassmann2Grading ℝ SmoothRealFun),
      F ∈ oddDualGrading (grassmann2Grading ℝ SmoothRealFun) 0 ∧
      Bstar ∈ oddDualGrading (grassmann2Grading ℝ SmoothRealFun) 1 ∧
      (superCoadjointOp (grassmann2Grading ℝ SmoothRealFun) grassmann2SmoothDeriv q F
          Bstar).oddCoeff ≠
        -(F.evenCoeff * grassmann2SmoothDeriv Bstar.oddCoeff) -
          (2 : ℝ) • (grassmann2SmoothDeriv F.evenCoeff * Bstar.oddCoeff) -
          ((3 : ℝ) * ⅟(2 : ℝ)) • grassmann2SmoothDeriv (F.oddCoeff * Bstar.evenCoeff) -
          q • grassmann2SmoothDeriv
            (grassmann2SmoothDeriv (grassmann2SmoothDeriv F.evenCoeff)) := by
  let xFun : SmoothRealFun := ⟨id, contDiff_id⟩
  let F : OddDual (grassmann2Grading ℝ SmoothRealFun) :=
    ⟨0, grassmann2Gen1 ℝ SmoothRealFun⟩
  let u : Grassmann2 ℝ SmoothRealFun :=
    ⟨⟨0, 0⟩, ⟨xFun, 0⟩⟩
  let Bstar : OddDual (grassmann2Grading ℝ SmoothRealFun) := ⟨u, 0⟩
  have hu_mem : u ∈ grassmann2Grading ℝ SmoothRealFun 1 := by
    simp [u, show (1 : ZMod 2) + 1 = 0 by decide]
  have hF_mem : F ∈ oddDualGrading (grassmann2Grading ℝ SmoothRealFun) 0 :=
    ⟨zero_mem _, grassmann2Gen1_mem_one ℝ SmoothRealFun⟩
  have hB_mem : Bstar ∈ oddDualGrading (grassmann2Grading ℝ SmoothRealFun) 1 :=
    ⟨hu_mem, zero_mem _⟩
  refine ⟨F, Bstar, hF_mem, hB_mem, fun hbad ↦ ?_⟩
  have hsub := superCoadjointOp_oddCoeff_sub_naive (grassmann2Grading ℝ SmoothRealFun)
    isSuperderivation_grassmann2SmoothDeriv q hF_mem hB_mem
  rw [hbad, sub_self] at hsub
  have hdu : grassmann2SmoothDeriv u = grassmann2Gen2 ℝ SmoothRealFun := by
    refine OddDual.ext (OddDual.ext ?_ ?_) (OddDual.ext ?_ ?_)
    · simp [u]
    · simp [u]
    · refine SmoothRealFun.ext (funext fun x ↦ ?_)
      change smoothRealDeriv xFun x = (1 : SmoothRealFun) x
      simp [xFun]
    · simp [u]
  dsimp [F, Bstar] at hsub
  rw [hdu] at hsub
  exact grassmann2Gen1_mul_gen2_ne_zero ℝ SmoothRealFun hsub.symm

/-- **Bosonic specialization of the super-Schwarzian derivative**:
if `f : ℝ → ℝ` is `C³` near `x`, `g : ℝ → ℝ` is `C²` near `x` with `g x ≠ 0`, and `deriv f =ᶠ[𝓝 x]
fun s ↦ g s ^ 2`, then the super-Schwarzian odd coefficient `g''(x) / g(x) - 2 (g'(x) / g(x))²`
equals `(1 / 2) * Dynamics.schwarzian f x`. -/
theorem superSchwarzian_bosonic_eq_half_schwarzian {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hg : ContDiffAt ℝ 2 g x) (hg_ne : g x ≠ 0)
    (hrel : deriv f =ᶠ[𝓝 x] fun s ↦ g s ^ 2) :
    iteratedDeriv 2 g x / g x - 2 * (deriv g x / g x) ^ 2 =
      (1 / 2 : ℝ) * Dynamics.schwarzian f x := by
  -- Step 1: Extract derivatives of `g` up to order 2 and `f` up to order 3 at `x`.
  have hdg : ContDiffAt ℝ 1 (deriv g) x := hg.derivWithin (by norm_num)
  have hg1 : HasDerivAt g (deriv g x) x := (hg.differentiableAt (by norm_num)).hasDerivAt
  have hg2 : HasDerivAt (deriv g) (iteratedDeriv 2 g x) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hdg.differentiableAt (by norm_num)).hasDerivAt
  have hdf : ContDiffAt ℝ 2 (deriv f) x := hf.derivWithin (by norm_num)
  have hddf : ContDiffAt ℝ 1 (deriv (deriv f)) x := hdf.derivWithin (by norm_num)
  have hdf1 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hdf.differentiableAt (by norm_num)).hasDerivAt
  have hdf2 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x := by
    have hfn : iteratedDeriv 2 f = deriv (deriv f) := by
      ext s; rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hval : iteratedDeriv 3 f x = deriv (deriv (deriv f)) x := by
      rw [iteratedDeriv_succ, hfn]
    rw [hfn, hval]
    exact (hddf.differentiableAt (by norm_num)).hasDerivAt
  -- Step 2: Differentiate `f' = g²` twice near `x` to express `f''(x)` and `f'''(x)` via `g`.
  have hf_pt : deriv f x = g x ^ 2 := hrel.self_of_nhds
  have hf2_eq : iteratedDeriv 2 f x = 2 * g x * deriv g x := by
    have hg_sq : HasDerivAt (fun s ↦ g s ^ 2) (2 * g x * deriv g x) x :=
      (hg1.fun_pow 2).congr_deriv (by ring)
    rw [hdf1.deriv.symm, hrel.deriv_eq, hg_sq.deriv]
  have hrel2 : iteratedDeriv 2 f =ᶠ[𝓝 x] fun s ↦ 2 * g s * deriv g s := by
    have h_ev_g : ∀ᶠ s in 𝓝 x, DifferentiableAt ℝ g s :=
      (hg.eventually (by simp)).mono fun s hs ↦ hs.differentiableAt (by norm_num)
    filter_upwards [hrel.eventually_nhds, h_ev_g] with s hs hgs
    have hd_s : HasDerivAt (fun t ↦ g t ^ 2) (2 * g s * deriv g s) s :=
      (hgs.hasDerivAt.fun_pow 2).congr_deriv (by ring)
    rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hs, hd_s.deriv]
  have hf3_eq : iteratedDeriv 3 f x =
      2 * deriv g x * deriv g x + 2 * g x * iteratedDeriv 2 g x := by
    have hd2_rhs : HasDerivAt (fun s ↦ 2 * g s * deriv g s)
        (2 * deriv g x * deriv g x + 2 * g x * iteratedDeriv 2 g x) x :=
      ((hg1.const_mul 2).fun_mul hg2).congr_deriv (by ring)
    rw [hdf2.deriv.symm, hrel2.deriv_eq, hd2_rhs.deriv]
  -- Step 3: Substitute into `Dynamics.schwarzian` and clear denominators (`g x ≠ 0`).
  rw [Dynamics.schwarzian_def, hf_pt, hf2_eq, hf3_eq]
  field_simp
  ring

end PaperLib.Superalgebra
