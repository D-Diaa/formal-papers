module

public import PaperLib.Algebra.CentralSimple.Involution
public import PaperLib.Algebra.CentralSimple.ReducedTrace
public import Mathlib.Algebra.Quaternion
public import TauCeti.Algebra.Quaternion.CentralSimple

/-!
# Involution Trace Form on Central Simple Algebras

This file defines the involution trace bilinear form $T_\sigma(x, y) = \mathrm{Trd}_A(\sigma(x) y)$
and the twisted involution trace form $T_{\sigma, a}(x, y) = \mathrm{Trd}_A(\sigma(x) a y)$ on a
finite-dimensional central simple $K$-algebra with involution of the first kind $(A, \sigma)$,
following Knus–Merkurjev–Rost–Tignol (*The Book of Involutions*, §11) and Garrel (*Invariants
cohomologiques de groupes algébriques et d'algèbres à involution*, Ch. 2).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `TauCeti.Algebra.reducedTrace_star`: invariance of the reduced trace under a $K$-linear
  involution of the first kind.
* `TauCeti.Algebra.involutionTraceBilin`: the involution trace bilinear form
  $T_\sigma(x, y) = \mathrm{Trd}_A(\sigma(x) y)$.
* `TauCeti.Algebra.twistedInvolutionTraceBilin`: the twisted involution trace bilinear form
  $T_{\sigma, a}(x, y) = \mathrm{Trd}_A(\sigma(x) a y)$.
* `TauCeti.Algebra.isSymm_involutionTraceBilin` and
  `TauCeti.Algebra.nondegenerate_involutionTraceBilin`: symmetry and nondegeneracy of $T_\sigma$.
-/

public section

open scoped Quaternion

namespace TauCeti.Algebra

section InvolutionTrace

variable (K A : Type*) [Field K] [StarRing K]
  [Ring A] [Algebra K A] [Algebra.IsCentral K A]
  [IsSimpleRing A] [FiniteDimensional K A]

/-- An involution of the first kind preserves the reduced trace:
`reducedTrace K A (star a) = reducedTrace K A a`. -/
@[simp]
theorem reducedTrace_star [TrivialStar K] [StarRing A] [StarModule K A] (a : A) :
    reducedTrace K A (star a) = reducedTrace K A a := by
  let e : A ≃ₐ[K] Aᵐᵒᵖ :=
    AlgEquiv.ofRingEquiv
      (f :=
        { toFun := fun x ↦ MulOpposite.op (star x)
          invFun := fun x ↦ star (MulOpposite.unop x)
          left_inv := fun x ↦ by simp
          right_inv := fun x ↦ by simp
          map_mul' := fun x y ↦ by simp [star_mul]
          map_add' := fun x y ↦ by simp })
      fun k ↦ by
        change MulOpposite.op (star (algebraMap K A k)) = MulOpposite.op (algebraMap K A k)
        rw [Algebra.algebraMap_eq_smul_one, star_smul, star_trivial, star_one]
  have h1 : reducedTrace K Aᵐᵒᵖ (e a) = reducedTrace K A (star a) :=
    reducedTrace_op K (star a)
  rw [← h1]
  exact reducedTrace_algEquiv K e a

/-- The involution trace bilinear form $T_\sigma(x, y) = \mathrm{Trd}_A(\sigma(x) y)$ on a
finite-dimensional central simple $K$-algebra with involution of the first kind $(A, \sigma)$. -/
@[expose]
noncomputable def involutionTraceBilin [TrivialStar K] [StarRing A] [StarModule K A] :
    LinearMap.BilinForm K A :=
  LinearMap.mk₂ K (fun x y ↦ reducedTrace K A (star x * y))
    (fun x₁ x₂ y ↦ by rw [star_add, add_mul, map_add])
    (fun c x y ↦ by rw [star_smul, smul_mul_assoc, map_smul, star_trivial, smul_eq_mul])
    (fun x y₁ y₂ ↦ by rw [mul_add, map_add])
    (fun c x y ↦ by rw [mul_smul_comm, map_smul, smul_eq_mul])

theorem involutionTraceBilin_def [TrivialStar K] [StarRing A] [StarModule K A] :
    involutionTraceBilin K A =
      LinearMap.mk₂ K (fun x y ↦ reducedTrace K A (star x * y))
        (fun x₁ x₂ y ↦ by rw [star_add, add_mul, map_add])
        (fun c x y ↦ by rw [star_smul, smul_mul_assoc, map_smul, star_trivial, smul_eq_mul])
        (fun x y₁ y₂ ↦ by rw [mul_add, map_add])
        (fun c x y ↦ by rw [mul_smul_comm, map_smul, smul_eq_mul]) :=
  rfl

@[simp]
theorem involutionTraceBilin_apply [TrivialStar K] [StarRing A] [StarModule K A] (x y : A) :
    involutionTraceBilin K A x y = reducedTrace K A (star x * y) :=
  rfl

/-- Symmetry of the involution trace form: $T_\sigma(x, y) = T_\sigma(y, x)$. -/
theorem involutionTraceBilin_comm [TrivialStar K] [StarRing A] [StarModule K A] (x y : A) :
    involutionTraceBilin K A x y = involutionTraceBilin K A y x := by
  calc
    involutionTraceBilin K A x y = reducedTrace K A (star x * y) := rfl
    _ = reducedTrace K A (star (star x * y)) := (reducedTrace_star K A (star x * y)).symm
    _ = reducedTrace K A (star y * x) := by rw [star_mul, star_star]
    _ = involutionTraceBilin K A y x := rfl

theorem isSymm_involutionTraceBilin [TrivialStar K] [StarRing A] [StarModule K A] :
    (involutionTraceBilin K A).IsSymm where
  eq x y := involutionTraceBilin_comm K A x y

/-- Nondegeneracy of the involution trace bilinear form $T_\sigma$. -/
theorem nondegenerate_involutionTraceBilin [TrivialStar K] [StarRing A] [StarModule K A] :
    (involutionTraceBilin K A).Nondegenerate := by
  rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have hstar : star x = 0 := by
    have hker : star x ∈ LinearMap.ker (PaperLib.Algebra.reducedTraceForm K A) := by
      rw [LinearMap.mem_ker]
      ext y
      have hy := DFunLike.congr_fun hx y
      simpa only [involutionTraceBilin_apply, PaperLib.Algebra.reducedTraceForm_apply,
        LinearMap.zero_apply] using hy
    have hbot := (LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot).mp
      (PaperLib.Algebra.nondegenerate_reducedTraceForm K A)
    rw [hbot, Submodule.mem_bot] at hker
    exact hker
  have h0 : star (0 : A) = 0 := star_zero A
  exact star_injective (hstar.trans h0.symm)

/-- The twisted involution trace bilinear form $T_{\sigma, a}(x, y) = \mathrm{Trd}_A(\sigma(x) a y)$
for an element `a : A`. -/
@[expose]
noncomputable def twistedInvolutionTraceBilin [TrivialStar K] [StarRing A] [StarModule K A]
    (a : A) : LinearMap.BilinForm K A :=
  LinearMap.mk₂ K (fun x y ↦ reducedTrace K A (star x * a * y))
    (fun x₁ x₂ y ↦ by rw [star_add, add_mul, add_mul, map_add])
    (fun c x y ↦ by
      rw [star_smul, smul_mul_assoc, smul_mul_assoc, map_smul, star_trivial, smul_eq_mul])
    (fun x y₁ y₂ ↦ by rw [mul_add, map_add])
    (fun c x y ↦ by rw [mul_smul_comm, map_smul, smul_eq_mul])

theorem twistedInvolutionTraceBilin_def [TrivialStar K] [StarRing A] [StarModule K A]
    (a : A) :
    twistedInvolutionTraceBilin K A a =
      LinearMap.mk₂ K (fun x y ↦ reducedTrace K A (star x * a * y))
        (fun x₁ x₂ y ↦ by rw [star_add, add_mul, add_mul, map_add])
        (fun c x y ↦ by
          rw [star_smul, smul_mul_assoc, smul_mul_assoc, map_smul, star_trivial, smul_eq_mul])
        (fun x y₁ y₂ ↦ by rw [mul_add, map_add])
        (fun c x y ↦ by rw [mul_smul_comm, map_smul, smul_eq_mul]) :=
  rfl

@[simp]
theorem twistedInvolutionTraceBilin_apply [TrivialStar K] [StarRing A] [StarModule K A]
    (a x y : A) :
    twistedInvolutionTraceBilin K A a x y = reducedTrace K A (star x * a * y) :=
  rfl

theorem twistedInvolutionTraceBilin_one [TrivialStar K] [StarRing A] [StarModule K A] :
    twistedInvolutionTraceBilin K A (1 : A) = involutionTraceBilin K A := by
  ext x y
  simp

theorem isSymm_twistedInvolutionTraceBilin [TrivialStar K] [StarRing A] [StarModule K A]
    {a : A} (ha : star a = a) :
    (twistedInvolutionTraceBilin K A a).IsSymm where
  eq x y := by
    calc
      twistedInvolutionTraceBilin K A a x y = reducedTrace K A (star x * a * y) := rfl
      _ = reducedTrace K A (star (star x * a * y)) :=
        (reducedTrace_star K A (star x * a * y)).symm
      _ = reducedTrace K A (star y * star a * x) := by
        rw [star_mul, star_mul, star_star, mul_assoc]
      _ = reducedTrace K A (star y * a * x) := by rw [ha]
      _ = twistedInvolutionTraceBilin K A a y x := rfl

end InvolutionTrace

section QuaternionWitness

theorem nondegenerate_involutionTraceBilin_real_quaternion :
    (involutionTraceBilin ℝ ℍ[ℝ]).Nondegenerate :=
  nondegenerate_involutionTraceBilin ℝ ℍ[ℝ]

theorem involutionTraceBilin_real_quaternion_one_one :
    involutionTraceBilin ℝ ℍ[ℝ] 1 1 = 2 := by
  simp only [involutionTraceBilin_apply, star_one, mul_one, reducedTrace_one]
  have hfr : Module.finrank ℝ ℍ[ℝ] = 4 := by
    rw [Module.finrank_eq_card_basis (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1 : ℝ))]
    simp
  have hdeg : deg ℝ ℍ[ℝ] = 2 := deg_eq_of_finrank_eq_sq (n := 2) (by norm_num [hfr])
  rw [hdeg]
  norm_num

theorem not_nondegenerate_twistedInvolutionTraceBilin_zero :
    ¬ (twistedInvolutionTraceBilin ℝ ℍ[ℝ] (0 : ℍ[ℝ])).Nondegenerate := by
  intro hnd
  have hzero : twistedInvolutionTraceBilin ℝ ℍ[ℝ] (0 : ℍ[ℝ]) = 0 := by
    ext x y
    simp
  rw [hzero] at hnd
  have h01 := hnd.1 (1 : ℍ[ℝ]) (fun y ↦ by simp)
  exact one_ne_zero h01

end QuaternionWitness

end TauCeti.Algebra
