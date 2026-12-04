/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.FilteredAlgebra.GelfandKirillov
public import PaperLib.RingTheory.Noncommutative.DifferentialSmoothness
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import PaperLib.RingTheory.Noncommutative.IntegrableCalculus
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Non-Differential Smoothness of the Nodal Plane `k[x, y] / ⟨x y⟩`

This module formalizes the commutative nodal plane coordinate algebra `k[x, y] / ⟨x y⟩` over a
commutative ring `k`, proves its `k`-algebra isomorphism to the fiber product subalgebra
`{(f, g) ∈ k[X] × k[X] | f(0) = g(0)}`, establishes `gkDim k (nodalPlaneQuotient k) = 1` over a
field `k`, and proves that `nodalPlaneQuotient k` admits no 1-dimensional connected integrable
differential calculus and therefore fails to be differentially smooth (including over `ℂ`).

## Main definitions

- `DifferentialCalculus.nodalPlaneQuotient`, `DifferentialCalculus.nodalX`,
  `DifferentialCalculus.nodalY`: the nodal plane coordinate algebra `k[x, y] / ⟨x y⟩` and its
  coordinate generators.
- `DifferentialCalculus.nodalFiberProduct`: the fiber product subalgebra
  `{(f, g) ∈ k[X] × k[X] | f(0) = g(0)}`.
- `DifferentialCalculus.nodalPlaneQuotientAlgEquiv`: canonical `k`-algebra isomorphism
  `k[x, y] / ⟨x y⟩ ≃ₐ[k] nodalFiberProduct k`.

## Main results

- `DifferentialCalculus.nodalX_mul_nodalY`: defining relation `x * y = 0`.
- `PaperLib.DifferentialCalculus.mem_nodalFiberProduct_iff`,
  `PaperLib.DifferentialCalculus.coe_nodalPlaneQuotientAlgEquiv_nodalX`,
  `PaperLib.DifferentialCalculus.coe_nodalPlaneQuotientAlgEquiv_nodalY`: membership and generator
  action lemmas for the fiber product model.
- `DifferentialCalculus.gkDim_nodalPlaneQuotient`: `Algebra.gkDim k (nodalPlaneQuotient k) = 1`.
- `DifferentialCalculus.not_isDifferentiallySmooth_nodalPlaneQuotient`,
  `DifferentialCalculus.not_isDifferentiallySmooth_complex_nodalPlaneQuotient`: failure of
  differential smoothness over any field `k` and over `ℂ`.

## References

- T. Brzeziński and A. Sitarz, *Smooth geometry of the noncommutative pillow, cones and lens
  spaces*, J. Noncommut. Geom. **11** (2017), no. 2, 413–449, Example 2.5.
- T. Brzeziński, *On the smoothness of the noncommutative pillow and quantum teardrops*, SIGMA
  **10** (2014), 015 (`doi:10.3842/sigma.2014.015`).
- T. Brzeziński, *Differential smoothness of affine Hopf algebras of Gelfand–Kirillov dimension
  two*, Colloq. Math. **139** (2015), 111–119 (`doi:10.4064/cm139-1-6`).
- G. R. Krause and T. H. Lenagan, *Growth of Algebras and Gelfand–Kirillov Dimension*, Graduate
  Studies in Mathematics **22**, American Mathematical Society, 1999 (`doi:10.1090/gsm/022`).

## Tags

nodal plane, differential smoothness, Gelfand-Kirillov dimension, integrable differential calculus
-/

public section

universe u w

namespace DifferentialCalculus

section NodalPlane

open scoped Polynomial

/-! ### Coordinate Algebra and Fiber Product Model -/

/-- The nodal plane coordinate ring `k[x, y] / ⟨x y⟩`. -/
abbrev nodalPlaneQuotient (k : Type u) [CommRing k] : Type u :=
  MvPolynomial (Fin 2) k ⧸
    Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k)}

/-- The first coordinate generator `x` of `nodalPlaneQuotient k`. -/
@[expose]
noncomputable def nodalX (k : Type u) [CommRing k] : nodalPlaneQuotient k :=
  Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k)

/-- The second coordinate generator `y` of `nodalPlaneQuotient k`. -/
@[expose]
noncomputable def nodalY (k : Type u) [CommRing k] : nodalPlaneQuotient k :=
  Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k)

/-- The defining relation `x * y = 0` in `nodalPlaneQuotient k`. -/
@[simp]
theorem nodalX_mul_nodalY (k : Type u) [CommRing k] : nodalX k * nodalY k = 0 := by
  rw [nodalX, nodalY, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- Fiber product subalgebra `{(f, g) ∈ k[X] × k[X] | f(0) = g(0)}` modeling `k[x, y] / ⟨x y⟩`. -/
def nodalFiberProduct (k : Type u) [CommRing k] : Subalgebra k (k[X] × k[X]) where
  carrier := {p : k[X] × k[X] | p.1.eval 0 = p.2.eval 0}
  mul_mem' {p q} hp hq := by
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    simp [Polynomial.eval_mul, hp, hq]
  one_mem' := by simp
  add_mem' {p q} hp hq := by
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    simp [Polynomial.eval_add, hp, hq]
  zero_mem' := by simp
  algebraMap_mem' c := by change (Polynomial.C c).eval 0 = (Polynomial.C c).eval 0; rfl

end NodalPlane

end DifferentialCalculus

section

open scoped Polynomial
open DifferentialCalculus

namespace PaperLib.DifferentialCalculus

/-- Membership characterization for `nodalFiberProduct k`. -/
@[simp]
theorem mem_nodalFiberProduct_iff {k : Type u} [CommRing k] {p : k[X] × k[X]} :
    p ∈ nodalFiberProduct k ↔ p.1.eval 0 = p.2.eval 0 :=
  Iff.rfl

end PaperLib.DifferentialCalculus

end

namespace DifferentialCalculus

section NodalPlane

open scoped Polynomial
open PaperLib.DifferentialCalculus

private noncomputable def nodalEvalHom (k : Type u) [CommRing k] :
    MvPolynomial (Fin 2) k →ₐ[k] k[X] × k[X] :=
  MvPolynomial.aeval ![((Polynomial.X : k[X]), (0 : k[X])), ((0 : k[X]), (Polynomial.X : k[X]))]

private lemma nodalEvalHom_X_zero {k : Type u} [CommRing k] :
    nodalEvalHom k (MvPolynomial.X 0) = (Polynomial.X, 0) := by
  simp [nodalEvalHom]

private lemma nodalEvalHom_X_one {k : Type u} [CommRing k] :
    nodalEvalHom k (MvPolynomial.X 1) = (0, Polynomial.X) := by
  simp [nodalEvalHom]

private lemma nodalEvalHom_aeval_zero {k : Type u} [CommRing k] (r : k[X]) :
    nodalEvalHom k (Polynomial.aeval (MvPolynomial.X 0) (Polynomial.X * r)) =
      (Polynomial.X * r, 0) := by
  rw [← Polynomial.aeval_algHom_apply, nodalEvalHom_X_zero]
  refine Prod.ext ?_ ?_
  · change (AlgHom.fst k k[X] k[X]) _ = _
    rw [← Polynomial.aeval_algHom_apply]
    simp
  · change (AlgHom.snd k k[X] k[X]) _ = _
    rw [← Polynomial.aeval_algHom_apply]
    simp

private lemma nodalEvalHom_aeval_one {k : Type u} [CommRing k] (r : k[X]) :
    nodalEvalHom k (Polynomial.aeval (MvPolynomial.X 1) (Polynomial.X * r)) =
      (0, Polynomial.X * r) := by
  rw [← Polynomial.aeval_algHom_apply, nodalEvalHom_X_one]
  refine Prod.ext ?_ ?_
  · change (AlgHom.fst k k[X] k[X]) _ = _
    rw [← Polynomial.aeval_algHom_apply]
    simp
  · change (AlgHom.snd k k[X] k[X]) _ = _
    rw [← Polynomial.aeval_algHom_apply]
    simp

private lemma nodalEvalHom_mem_fiber {k : Type u} [CommRing k] (p : MvPolynomial (Fin 2) k) :
    nodalEvalHom k p ∈ nodalFiberProduct k := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [mem_nodalFiberProduct_iff, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    simp
  | add p q hp hq =>
    rw [map_add]
    exact (nodalFiberProduct k).add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [nodalEvalHom_X_zero]
      exact (nodalFiberProduct k).mul_mem hp (by simp)
    · obtain rfl := Fin.eq_zero j
      rw [show (Fin.succ 0 : Fin 2) = 1 from rfl, nodalEvalHom_X_one]
      exact (nodalFiberProduct k).mul_mem hp (by simp)

private lemma mvPolynomial_decomp_nodal {k : Type u} [CommRing k] (p : MvPolynomial (Fin 2) k) :
    ∃ (c : k) (f g : k[X]) (q : MvPolynomial (Fin 2) k),
      p = MvPolynomial.C c + Polynomial.aeval (MvPolynomial.X 0) (Polynomial.X * f) +
          Polynomial.aeval (MvPolynomial.X 1) (Polynomial.X * g) +
          q * (MvPolynomial.X 0 * MvPolynomial.X 1) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨a, 0, 0, 0, by simp⟩
  | add p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨c₁, f₁, g₁, q₁, rfl⟩
    rcases ih₂ with ⟨c₂, f₂, g₂, q₂, rfl⟩
    refine ⟨c₁ + c₂, f₁ + f₂, g₁ + g₂, q₁ + q₂, ?_⟩
    simp only [map_add, mul_add]
    ring
  | mul_X p i ih =>
    rcases ih with ⟨c, f, g, q, rfl⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · refine ⟨0, Polynomial.C c + Polynomial.X * f, 0,
        q * MvPolynomial.X 0 + Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) g, ?_⟩
      simp only [map_add, map_mul, map_zero, Polynomial.aeval_X, Polynomial.aeval_C,
        MvPolynomial.algebraMap_eq, mul_zero, add_zero, zero_add]
      ring
    · obtain rfl := Fin.eq_zero j
      rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
      refine ⟨0, 0, Polynomial.C c + Polynomial.X * g,
        q * MvPolynomial.X 1 + Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f, ?_⟩
      simp only [map_add, map_mul, map_zero, Polynomial.aeval_X, Polynomial.aeval_C,
        MvPolynomial.algebraMap_eq, mul_zero, add_zero, zero_add]
      ring

private noncomputable def nodalEvalFiber (k : Type u) [CommRing k] :
    MvPolynomial (Fin 2) k →ₐ[k] nodalFiberProduct k :=
  AlgHom.codRestrict (nodalEvalHom k) (nodalFiberProduct k) nodalEvalHom_mem_fiber

private noncomputable def nodalQuotientHom (k : Type u) [CommRing k] :
    nodalPlaneQuotient k →ₐ[k] nodalFiberProduct k :=
  Ideal.Quotient.liftₐ
    (Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k)})
    (nodalEvalFiber k) fun p hp ↦ by
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      refine Subtype.ext (Prod.ext ?_ ?_) <;>
        simp [nodalEvalFiber, nodalEvalHom_X_zero, nodalEvalHom_X_one]

private lemma nodalQuotientHom_mk {k : Type u} [CommRing k] (p : MvPolynomial (Fin 2) k) :
    nodalQuotientHom k (Ideal.Quotient.mk _ p) = nodalEvalFiber k p :=
  rfl

private lemma nodalQuotientHom_injective (k : Type u) [CommRing k] :
    Function.Injective (nodalQuotientHom k) := by
  intro a b hab
  obtain ⟨pa, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨pb, rfl⟩ := Ideal.Quotient.mk_surjective b
  suffices hzero : ∀ p : MvPolynomial (Fin 2) k, nodalEvalFiber k p = 0 →
      Ideal.Quotient.mk
        (Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k)}) p = 0 by
    have hsub : nodalEvalFiber k (pa - pb) = 0 := by
      rw [← nodalQuotientHom_mk, map_sub, map_sub, sub_eq_zero]
      exact hab
    have hq := hzero (pa - pb) hsub
    rwa [map_sub, sub_eq_zero] at hq
  intro p hp
  rcases mvPolynomial_decomp_nodal p with ⟨c, f, g, q, rfl⟩
  have heval : nodalEvalHom k (MvPolynomial.C c +
      Polynomial.aeval (MvPolynomial.X 0) (Polynomial.X * f) +
      Polynomial.aeval (MvPolynomial.X 1) (Polynomial.X * g) +
      q * (MvPolynomial.X 0 * MvPolynomial.X 1)) = 0 := congrArg Subtype.val hp
  rw [map_add, map_add, map_add, nodalEvalHom_aeval_zero, nodalEvalHom_aeval_one,
    map_mul, map_mul, nodalEvalHom_X_zero, nodalEvalHom_X_one,
    show ((Polynomial.X : k[X]), (0 : k[X])) * (0, Polynomial.X) = 0 from
      Prod.ext (mul_zero _) (zero_mul _),
    mul_zero, add_zero, ← MvPolynomial.algebraMap_eq, AlgHom.commutes] at heval
  have h1 : Polynomial.C c + Polynomial.X * f = 0 := by simpa using congrArg Prod.fst heval
  have h2 : Polynomial.C c + Polynomial.X * g = 0 := by simpa using congrArg Prod.snd heval
  have hc0 : c = 0 := by simpa using congrArg (Polynomial.eval 0) h1
  subst hc0
  simp only [map_zero, zero_add] at h1 h2
  simp only [h1, h2, map_zero, add_zero, zero_add]
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_left _ q (Ideal.subset_span (Set.mem_singleton _))

private lemma nodalQuotientHom_surjective (k : Type u) [CommRing k] :
    Function.Surjective (nodalQuotientHom k) := by
  rintro ⟨⟨f, g⟩, hfg⟩
  rw [mem_nodalFiberProduct_iff] at hfg
  set c : k := f.eval 0
  have hf0 : (f - Polynomial.C c).eval 0 = 0 := by simp [c]
  have hg0 : (g - Polynomial.C c).eval 0 = 0 := by simp [c, hfg]
  obtain ⟨f₁, hf₁⟩ :=
    Polynomial.X_dvd_iff.mpr ((Polynomial.coeff_zero_eq_eval_zero _).trans hf0)
  obtain ⟨g₁, hg₁⟩ :=
    Polynomial.X_dvd_iff.mpr ((Polynomial.coeff_zero_eq_eval_zero _).trans hg0)
  refine ⟨Ideal.Quotient.mk _ (MvPolynomial.C c +
      Polynomial.aeval (MvPolynomial.X 0) (Polynomial.X * f₁) +
      Polynomial.aeval (MvPolynomial.X 1) (Polynomial.X * g₁)), ?_⟩
  rw [nodalQuotientHom_mk]
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change (nodalEvalHom k _).1 = f
    rw [map_add, map_add, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      nodalEvalHom_aeval_zero, nodalEvalHom_aeval_one]
    simp [← hf₁]
  · change (nodalEvalHom k _).2 = g
    rw [map_add, map_add, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      nodalEvalHom_aeval_zero, nodalEvalHom_aeval_one]
    simp [← hg₁]

/-- Canonical `k`-algebra isomorphism `k[x, y] / ⟨x y⟩ ≃ₐ[k] nodalFiberProduct k`. -/
noncomputable def nodalPlaneQuotientAlgEquiv (k : Type u) [CommRing k] :
    nodalPlaneQuotient k ≃ₐ[k] nodalFiberProduct k :=
  AlgEquiv.ofBijective (nodalQuotientHom k)
    ⟨nodalQuotientHom_injective k, nodalQuotientHom_surjective k⟩

end NodalPlane

end DifferentialCalculus

section

open scoped Polynomial
open DifferentialCalculus

namespace PaperLib.DifferentialCalculus

/-- Image of the generator `nodalX k` in `k[X] × k[X]` under `nodalPlaneQuotientAlgEquiv k`. -/
@[simp]
theorem coe_nodalPlaneQuotientAlgEquiv_nodalX (k : Type u) [CommRing k] :
    (nodalPlaneQuotientAlgEquiv k (nodalX k) : k[X] × k[X]) = (Polynomial.X, 0) := by
  change (nodalEvalHom k (MvPolynomial.X 0)) = (Polynomial.X, 0)
  exact nodalEvalHom_X_zero

/-- Image of the generator `nodalY k` in `k[X] × k[X]` under `nodalPlaneQuotientAlgEquiv k`. -/
@[simp]
theorem coe_nodalPlaneQuotientAlgEquiv_nodalY (k : Type u) [CommRing k] :
    (nodalPlaneQuotientAlgEquiv k (nodalY k) : k[X] × k[X]) = (0, Polynomial.X) := by
  change (nodalEvalHom k (MvPolynomial.X 1)) = (0, Polynomial.X)
  exact nodalEvalHom_X_one

end PaperLib.DifferentialCalculus

end

namespace DifferentialCalculus

section NodalPlane

open scoped Polynomial
open PaperLib.DifferentialCalculus

/-! ### Gelfand–Kirillov Dimension -/

private lemma gkDim_nodalFiberProduct_le_one (k : Type u) [Field k] :
    Algebra.gkDim k (nodalFiberProduct k) ≤ 1 := by
  refine (Algebra.gkDim_subalgebra_le (nodalFiberProduct k)).trans ?_
  let F : ℕ → Submodule k (k[X] × k[X]) := fun n ↦
    Submodule.prod (Polynomial.degreeLT k (n + 1)) (Polynomial.degreeLT k (n + 1))
  have hF_iff : ∀ (n : ℕ) (p : k[X] × k[X]), p ∈ F n ↔
      p.1 ∈ Polynomial.degreeLE k n ∧ p.2 ∈ Polynomial.degreeLE k n := fun n p ↦ by
    simp [F, Submodule.mem_prod, Polynomial.degreeLT_succ_eq_degreeLE]
  have hF_mono : Monotone F := fun i j hij p hp ↦ by
    rw [hF_iff] at hp ⊢
    simp only [Polynomial.mem_degreeLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.cast_le.mpr hij), hp.2.trans (Nat.cast_le.mpr hij)⟩
  let _instGM : SetLike.GradedMonoid F :=
    { one_mem := by
        rw [hF_iff]
        simp only [Polynomial.mem_degreeLE, Nat.cast_zero]
        exact ⟨Polynomial.degree_one_le, Polynomial.degree_one_le⟩
      mul_mem := fun i j p₁ p₂ hp₁ hp₂ ↦ by
        rw [hF_iff] at hp₁ hp₂ ⊢
        simp only [Polynomial.mem_degreeLE] at hp₁ hp₂ ⊢
        have h1 : (p₁.1 * p₂.1).degree ≤ ↑(i + j) := by
          refine (Polynomial.degree_mul_le p₁.1 p₂.1).trans ?_
          rw [Nat.cast_add]
          exact add_le_add hp₁.1 hp₂.1
        have h2 : (p₁.2 * p₂.2).degree ≤ ↑(i + j) := by
          refine (Polynomial.degree_mul_le p₁.2 p₂.2).trans ?_
          rw [Nat.cast_add]
          exact add_le_add hp₁.2 hp₂.2
        exact ⟨h1, h2⟩ }
  let _instFilt : IsRingFiltration F (Algebra.Filtration.prev F) :=
    Algebra.Filtration.isRingFiltration hF_mono
  let _instExh : Algebra.Filtration.IsExhaustive F :=
    (Algebra.Filtration.isExhaustive_iff_forall_exists_mem hF_mono).mpr fun ⟨f, g⟩ ↦
      ⟨max f.natDegree g.natDegree, by
        rw [hF_iff]
        simp only [Polynomial.mem_degreeLE]
        exact ⟨Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr
            (Nat.cast_le.mpr (le_max_left _ _))),
          Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr
            (Nat.cast_le.mpr (le_max_right _ _)))⟩⟩
  have hF_equiv : ∀ n : ℕ, F n ≃ₗ[k] (Fin (n + 1) → k) × (Fin (n + 1) → k) := fun n ↦
    { toFun := fun x ↦
        (Polynomial.degreeLTEquiv k (n + 1) ⟨x.1.1, x.2.1⟩,
          Polynomial.degreeLTEquiv k (n + 1) ⟨x.1.2, x.2.2⟩)
      invFun := fun p ↦ ⟨⟨(Polynomial.degreeLTEquiv k (n + 1)).symm p.1,
          (Polynomial.degreeLTEquiv k (n + 1)).symm p.2⟩,
        ⟨((Polynomial.degreeLTEquiv k (n + 1)).symm p.1).2,
          ((Polynomial.degreeLTEquiv k (n + 1)).symm p.2).2⟩⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext
        (congrArg Subtype.val ((Polynomial.degreeLTEquiv k (n + 1)).symm_apply_apply _))
        (congrArg Subtype.val ((Polynomial.degreeLTEquiv k (n + 1)).symm_apply_apply _)))
      right_inv := fun p ↦ Prod.ext
        ((Polynomial.degreeLTEquiv k (n + 1)).apply_symm_apply p.1)
        ((Polynomial.degreeLTEquiv k (n + 1)).apply_symm_apply p.2)
      map_add' := fun x y ↦ Prod.ext
        ((Polynomial.degreeLTEquiv k (n + 1)).map_add ⟨x.1.1, x.2.1⟩ ⟨y.1.1, y.2.1⟩)
        ((Polynomial.degreeLTEquiv k (n + 1)).map_add ⟨x.1.2, x.2.2⟩ ⟨y.1.2, y.2.2⟩)
      map_smul' := fun c x ↦ Prod.ext
        ((Polynomial.degreeLTEquiv k (n + 1)).map_smul c ⟨x.1.1, x.2.1⟩)
        ((Polynomial.degreeLTEquiv k (n + 1)).map_smul c ⟨x.1.2, x.2.2⟩) }
  have hF_fin : ∀ n : ℕ, Module.Finite k (F n) := fun n ↦ Module.Finite.equiv (hF_equiv n).symm
  have hbound : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (Module.finrank k (F n) : ℝ) ≤ C * (n : ℝ) ^ (1 : ℝ) := by
    refine ⟨4, by norm_num, fun n hn ↦ ?_⟩
    have hfr : Module.finrank k (F n) = (n + 1) + (n + 1) := by
      rw [(hF_equiv n).finrank_eq, Module.finrank_prod, Module.finrank_fin_fun]
    rw [hfr, Real.rpow_one]
    have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    push_cast
    linarith
  simpa using Algebra.gkDim_le_of_filtration F hF_fin zero_le_one hbound

private lemma one_le_gkDim_nodalFiberProduct (k : Type u) [Field k] :
    1 ≤ Algebra.gkDim k (nodalFiberProduct k) := by
  let j : k[X] →ₐ[k] nodalFiberProduct k :=
    { toFun := fun f ↦ ⟨(f, Polynomial.C (f.eval 0)), by simp⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun f g ↦ Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun f g ↦ Subtype.ext (by simp)
      commutes' := fun c ↦ Subtype.ext (by simp) }
  have hj_inj : Function.Injective j := fun f g h ↦
    congrArg (fun x : nodalFiberProduct k ↦ x.1.1) h
  have hle := Algebra.gkDim_le_of_injective j hj_inj
  rwa [Algebra.gkDim_polynomial k] at hle

/-- The nodal plane `k[x, y] / ⟨x y⟩` over a field `k` has Gelfand–Kirillov dimension `1`. -/
theorem gkDim_nodalPlaneQuotient (k : Type u) [Field k] :
    Algebra.gkDim k (nodalPlaneQuotient k) = 1 := by
  rw [Algebra.gkDim_congr (nodalPlaneQuotientAlgEquiv k)]
  exact le_antisymm (gkDim_nodalFiberProduct_le_one k) (one_le_gkDim_nodalFiberProduct k)

/-! ### Non-Existence of 1-Dimensional Connected Integrable Calculi -/

private lemma one_mem_ideal_range_piVolume {k : Type u} [CommRing k] {A : Type u} [Ring A]
    [Algebra k A] {Ω : Type w} [Ring Ω] [Algebra k Ω] {ι : A →ₐ[k] Ω}
    {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω}
    (hc : IsDifferentialCalculus ι 𝒜 d) {ω : Ω} (hω : IsVolumeForm ι 𝒜 1 ω) :
    (1 : A) ∈ Ideal.span (Set.range fun a : A ↦ piVolume hω ⟨d (ι a), d_ι_mem_degOne hc a⟩) := by
  let δA : A → A := fun a ↦ piVolume hω ⟨d (ι a), d_ι_mem_degOne hc a⟩
  let νA : A ≃ₐ[k] A := nuVolume hc hω
  let I : Ideal A := Ideal.span (Set.range δA)
  have hden_mem : ∀ η ∈ densitySubmodule ι d 1, ∀ (hη : η ∈ 𝒜 1),
      piVolume hω ⟨η, hη⟩ ∈ I := by
    intro η hη_den
    rw [densitySubmodule_def] at hη_den
    induction hη_den using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨c, b, rfl⟩
      intro hmem
      have hb0_mem : d (ι (b 0)) ∈ 𝒜 1 := d_ι_mem_degOne hc (b 0)
      have hlist : (List.ofFn fun i : Fin 1 ↦ d (ι (b i))).prod = d (ι (b 0)) := by
        simp [List.ofFn_succ]
      have heq : (⟨ι c * (List.ofFn fun i : Fin 1 ↦ d (ι (b i))).prod, hmem⟩ : 𝒜 1) =
          ⟨ι c * d (ι (b 0)), by
            simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero hc c) hb0_mem⟩ :=
        Subtype.ext (by dsimp only; rw [hlist])
      rw [heq, piVolume_mul_left hc hω c ⟨d (ι (b 0)), hb0_mem⟩]
      exact Ideal.mul_mem_left I (νA c) (Ideal.subset_span ⟨b 0, rfl⟩)
    | zero =>
      intro hmem
      have : (⟨0, hmem⟩ : 𝒜 1) = 0 := rfl
      rw [this, piVolume_zero]
      exact I.zero_mem
    | add y₁ y₂ hy₁_den hy₂_den ih₁ ih₂ =>
      intro h12
      have hy₁ : y₁ ∈ 𝒜 (1 : ℕ) := by rw [hc.dense 1, densitySubmodule_def]; exact hy₁_den
      have hy₂ : y₂ ∈ 𝒜 (1 : ℕ) := by rw [hc.dense 1, densitySubmodule_def]; exact hy₂_den
      have : (⟨y₁ + y₂, h12⟩ : 𝒜 1) = ⟨y₁, hy₁⟩ + ⟨y₂, hy₂⟩ := rfl
      rw [this, piVolume_add]
      exact I.add_mem (ih₁ hy₁) (ih₂ hy₂)
    | smul r y hy_den ih_y =>
      intro hry
      have hy : y ∈ 𝒜 (1 : ℕ) := by rw [hc.dense 1, densitySubmodule_def]; exact hy_den
      have : (⟨r • y, hry⟩ : 𝒜 1) = r • ⟨y, hy⟩ := rfl
      rw [this, piVolume_smul, Algebra.smul_def]
      exact Ideal.mul_mem_left I (algebraMap k A r) (ih_y hy)
  have hω_den : ω ∈ densitySubmodule ι d 1 := by rw [← hc.dense 1]; exact hω.mem
  have h1 := hden_mem ω hω_den hω.mem
  have hpi1 : piVolume hω ⟨ω, hω.mem⟩ = 1 :=
    piVolume_eq_of_eq hω (by simp : (⟨ω, hω.mem⟩ : 𝒜 1).1 = ω * ι 1)
  rwa [hpi1] at h1

private def nodalFiberEvalZero (k : Type u) [CommRing k] : nodalFiberProduct k →ₐ[k] k where
  toFun u := u.1.1.eval 0
  map_one' := by simp
  map_mul' u v := by simp [Polynomial.eval_mul]
  map_zero' := by simp
  map_add' u v := by simp [Polynomial.eval_add]
  commutes' c := by change (Polynomial.C c).eval 0 = c; simp

private noncomputable def nodalFiberX (k : Type u) [CommRing k] : nodalFiberProduct k :=
  ⟨(Polynomial.X, 0), by simp⟩

private noncomputable def nodalFiberY (k : Type u) [CommRing k] : nodalFiberProduct k :=
  ⟨(0, Polynomial.X), by simp⟩

private lemma nodalFiber_decomp {k : Type u} [CommRing k] (u : nodalFiberProduct k) :
    ∃ ux uy : nodalFiberProduct k,
      u = algebraMap k (nodalFiberProduct k) (nodalFiberEvalZero k u) +
        nodalFiberX k * ux + nodalFiberY k * uy := by
  have hf0 : (u.1.1 - Polynomial.C (nodalFiberEvalZero k u)).eval 0 = 0 := by
    simp [nodalFiberEvalZero]
  have hg0 : (u.1.2 - Polynomial.C (nodalFiberEvalZero k u)).eval 0 = 0 := by
    have hu : u.1.1.eval 0 = u.1.2.eval 0 := u.2
    simp [nodalFiberEvalZero, hu]
  obtain ⟨f₁, hf₁⟩ := Polynomial.X_dvd_iff.mpr ((Polynomial.coeff_zero_eq_eval_zero _).trans hf0)
  obtain ⟨g₁, hg₁⟩ := Polynomial.X_dvd_iff.mpr ((Polynomial.coeff_zero_eq_eval_zero _).trans hg0)
  refine ⟨⟨(f₁, Polynomial.C (f₁.eval 0)), by simp⟩,
    ⟨(Polynomial.C (g₁.eval 0), g₁), by simp⟩, ?_⟩
  ext
  · simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Algebra.algebraMap_eq_smul_one]
    have hev : (nodalFiberEvalZero k u • (1 : k[X] × k[X])).1 =
        Polynomial.C (nodalFiberEvalZero k u) := by
      simp [Polynomial.smul_eq_C_mul]
    simp [hev, nodalFiberX, nodalFiberY, ← hf₁]
  · simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Algebra.algebraMap_eq_smul_one]
    have hev : (nodalFiberEvalZero k u • (1 : k[X] × k[X])).2 =
        Polynomial.C (nodalFiberEvalZero k u) := by
      simp [Polynomial.smul_eq_C_mul]
    simp [hev, nodalFiberX, nodalFiberY, ← hg₁]

private lemma nodalFiber_evalZero_eq_zero_of_mul_eq_zero {k : Type u} [Field k]
    {a b : nodalFiberProduct k} (hab : a * b = 0) (hb : b ≠ 0) :
    nodalFiberEvalZero k a = 0 := by
  by_contra hne
  have h1 : a.1.1 ≠ 0 := fun h0 ↦ hne (by simp [nodalFiberEvalZero, h0])
  have h2 : a.1.2 ≠ 0 := fun h0 ↦ by
    have heq : a.1.1.eval 0 = a.1.2.eval 0 := a.2
    exact hne (by simpa [nodalFiberEvalZero, h0] using heq)
  have hp1 : a.1.1 * b.1.1 = 0 := congrArg (fun u : nodalFiberProduct k ↦ u.1.1) hab
  have hp2 : a.1.2 * b.1.2 = 0 := congrArg (fun u : nodalFiberProduct k ↦ u.1.2) hab
  have hb1 : b.1.1 = 0 := (mul_eq_zero.mp hp1).resolve_left h1
  have hb2 : b.1.2 = 0 := (mul_eq_zero.mp hp2).resolve_left h2
  exact hb (Subtype.ext (Prod.ext hb1 hb2))

private lemma nodalFiber_poly_unit_of_mul_eq_X {k : Type u} [Field k] {f g : k[X]}
    (hf0 : f.eval 0 = 0) (hX : Polynomial.X = f * g) :
    ∃ c : k, c ≠ 0 ∧ f = Polynomial.C c * Polynomial.X := by
  obtain ⟨p, hp⟩ := Polynomial.X_dvd_iff.mpr ((Polynomial.coeff_zero_eq_eval_zero _).trans hf0)
  have hunit : p * g = 1 := by
    apply mul_left_cancel₀ Polynomial.X_ne_zero
    rw [← mul_assoc, ← hp, mul_one]
    exact hX.symm
  obtain ⟨c, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp (IsUnit.of_mul_eq_one _ hunit)
  exact ⟨c, hc_unit.ne_zero, by rw [hp, ← hc_eq, mul_comm]⟩

private lemma nodalFiber_vanish_contradict {k : Type u} [Field k]
    {δ : nodalFiberProduct k → nodalFiberProduct k}
    {ν : nodalFiberProduct k ≃ₐ[k] nodalFiberProduct k}
    (hδ_add : ∀ u v, δ (u + v) = δ u + δ v)
    (hδ_alg : ∀ c : k, δ (algebraMap k (nodalFiberProduct k) c) = 0)
    (hδ_leib : ∀ u v, δ (u * v) = δ u * v + ν u * δ v)
    (h1_mem : (1 : nodalFiberProduct k) ∈ Ideal.span (Set.range δ))
    (hev_νx : nodalFiberEvalZero k (ν (nodalFiberX k)) = 0)
    (hev_νy : nodalFiberEvalZero k (ν (nodalFiberY k)) = 0)
    (hdx : nodalFiberEvalZero k (δ (nodalFiberX k)) = 0)
    (hdy : nodalFiberEvalZero k (δ (nodalFiberY k)) = 0) : False := by
  let ev0 := nodalFiberEvalZero k
  have hker : Set.range δ ⊆ RingHom.ker ev0.toRingHom := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨ux, uy, hu⟩ := nodalFiber_decomp u
    rw [hu, hδ_add, hδ_add, hδ_alg, zero_add, hδ_leib, hδ_leib]
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_add, map_mul, ev0, hdx, hdy, hev_νx, hev_νy, zero_mul, add_zero]
  have hle : Ideal.span (Set.range δ) ≤ RingHom.ker ev0.toRingHom := Ideal.span_le.mpr hker
  have h1 : (1 : k) = 0 := by simpa [ev0] using hle h1_mem
  exact one_ne_zero h1

private lemma not_exists_calculus_nodalPlaneQuotient (k : Type u) [Field k] (Ω : Type w) [Ring Ω]
    [Algebra k Ω] (ι : nodalPlaneQuotient k →ₐ[k] Ω) (𝒜 : ℤ → Submodule k Ω) [GradedAlgebra 𝒜]
    (d : Ω →ₗ[k] Ω) (hc : IsDifferentialCalculus ι 𝒜 d) (hdim : HasDimension 𝒜 1)
    (hconn : IsConnected ι d) (hint : IsIntegrable hc 1) : False := by
  classical
  -- Step 1: Extract a volume form `ω` and deduce `1 ∈ Ideal.span (Set.range δA)`.
  rcases (isIntegrable_tfae hc hdim).out 1 4 |>.mp hint with ⟨ω, hω, _⟩
  let A := nodalPlaneQuotient k
  let δA : A → A := fun a ↦ piVolume hω ⟨d (ι a), d_ι_mem_degOne hc a⟩
  let νA : A ≃ₐ[k] A := nuVolume hc hω
  have h1_mem_I : (1 : A) ∈ Ideal.span (Set.range δA) := one_mem_ideal_range_piVolume hc hω
  -- Step 2: Transport `(δA, νA)` across `e : A ≃ₐ[k] nodalFiberProduct k` and record properties.
  let e : A ≃ₐ[k] nodalFiberProduct k := nodalPlaneQuotientAlgEquiv k
  let δ : nodalFiberProduct k → nodalFiberProduct k := fun u ↦ e (δA (e.symm u))
  let ν : nodalFiberProduct k ≃ₐ[k] nodalFiberProduct k := e.symm.trans (νA.trans e)
  have hδ_leib : ∀ u v : nodalFiberProduct k, δ (u * v) = δ u * v + ν u * δ v := fun u v ↦ by
    have hd : d (ι (e.symm (u * v))) =
        d (ι (e.symm u)) * ι (e.symm v) + ι (e.symm u) * d (ι (e.symm v)) := by
      rw [map_mul, map_mul]
      simpa using hc.toIsDGAlgebra.leibniz (ι_mem_degZero hc (e.symm u)) (ι (e.symm v))
    have hpi : δA (e.symm (u * v)) = δA (e.symm u) * e.symm v + νA (e.symm u) * δA (e.symm v) := by
      change piVolume hω ⟨d (ι (e.symm (u * v))), _⟩ = _
      have hm1 : d (ι (e.symm u)) * ι (e.symm v) ∈ 𝒜 1 := by
        simpa only [add_zero] using SetLike.mul_mem_graded
          (d_ι_mem_degOne hc (e.symm u)) (ι_mem_degZero hc (e.symm v))
      have hm2 : ι (e.symm u) * d (ι (e.symm v)) ∈ 𝒜 1 := by
        simpa only [zero_add] using SetLike.mul_mem_graded
          (ι_mem_degZero hc (e.symm u)) (d_ι_mem_degOne hc (e.symm v))
      have heq : (⟨d (ι (e.symm (u * v))), d_ι_mem_degOne hc (e.symm (u * v))⟩ : 𝒜 1) =
          ⟨d (ι (e.symm u)) * ι (e.symm v), hm1⟩ + ⟨ι (e.symm u) * d (ι (e.symm v)), hm2⟩ :=
        Subtype.ext hd
      rw [heq, piVolume_add, piVolume_mul_right hω ⟨d (ι (e.symm u)), _⟩ (e.symm v) hm1,
        piVolume_mul_left hc hω (e.symm u) ⟨d (ι (e.symm v)), _⟩ hm2]
    dsimp [δ, ν]
    rw [hpi, map_add, map_mul, map_mul, e.apply_symm_apply]
  have hδ_add : ∀ u v : nodalFiberProduct k, δ (u + v) = δ u + δ v := fun u v ↦ by
    have heq : (⟨d (ι (e.symm (u + v))), d_ι_mem_degOne hc (e.symm (u + v))⟩ : 𝒜 1) =
        ⟨d (ι (e.symm u)), d_ι_mem_degOne hc (e.symm u)⟩ +
        ⟨d (ι (e.symm v)), d_ι_mem_degOne hc (e.symm v)⟩ :=
      Subtype.ext (by simp only [map_add, Submodule.coe_add])
    dsimp [δ, δA]
    rw [heq, piVolume_add, map_add]
  have hδ_smul : ∀ (c : k) (u : nodalFiberProduct k), δ (c • u) = c • δ u := fun c u ↦ by
    have heq : (⟨d (ι (e.symm (c • u))), d_ι_mem_degOne hc (e.symm (c • u))⟩ : 𝒜 1) =
        c • ⟨d (ι (e.symm u)), d_ι_mem_degOne hc (e.symm u)⟩ :=
      Subtype.ext (by simp only [map_smul, SetLike.val_smul])
    dsimp [δ, δA]
    rw [heq, piVolume_smul, map_smul]
  have hδ_alg : ∀ c : k, δ (algebraMap k (nodalFiberProduct k) c) = 0 := fun c ↦ by
    have hd0 : d (ι (e.symm (algebraMap k (nodalFiberProduct k) c))) = 0 := by
      rw [AlgEquiv.commutes, AlgHom.commutes]
      exact hc.toIsDGAlgebra.map_algebraMap c
    have heq : (⟨d (ι (e.symm (algebraMap k (nodalFiberProduct k) c))),
        d_ι_mem_degOne hc _⟩ : 𝒜 1) = 0 := Subtype.ext hd0
    dsimp [δ, δA]
    rw [heq, piVolume_zero, map_zero]
  have hδ0 : δ 0 = 0 := by simpa [map_zero] using hδ_alg 0
  have hδ_conn : ∀ u : nodalFiberProduct k, δ u = 0 →
      ∃ c : k, algebraMap k (nodalFiberProduct k) c = u := fun u hu ↦ by
    have h0 : δA (e.symm u) = 0 := e.injective (by simpa [δ] using hu)
    have hpi : (⟨d (ι (e.symm u)), d_ι_mem_degOne hc (e.symm u)⟩ : 𝒜 1) = 0 :=
      piVolume_injective hω (by simpa [δA] using h0)
    have hd0 : d (ι (e.symm u)) = 0 := Subtype.ext_iff.mp hpi
    obtain ⟨c, hc_eq⟩ := ((isConnected_def ι d).mp hconn (e.symm u)).mp hd0
    exact ⟨c, by rw [← AlgEquiv.commutes e c, hc_eq, e.apply_symm_apply]⟩
  have h1_mem_IF : (1 : nodalFiberProduct k) ∈ Ideal.span (Set.range δ) := by
    have hmap : Ideal.map e.toRingHom (Ideal.span (Set.range δA)) = Ideal.span (Set.range δ) := by
      rw [Ideal.map_span]
      congr 1
      ext z
      have he : ∀ a : A, e.toRingHom a = e a := fun _ ↦ rfl
      simp only [Set.mem_image, Set.mem_range, he, δ]
      constructor
      · rintro ⟨w, ⟨a, rfl⟩, rfl⟩
        exact ⟨e a, by simp⟩
      · rintro ⟨u, rfl⟩
        exact ⟨δA (e.symm u), ⟨e.symm u, rfl⟩, rfl⟩
    rw [← hmap, ← map_one e]
    exact Ideal.mem_map_of_mem e.toRingHom h1_mem_I
  -- Step 3: Analyze `ν` on the branch generators `xF = (X, 0)` and `yF = (0, X)`.
  let ev0 := nodalFiberEvalZero k
  let xF := nodalFiberX k
  let yF := nodalFiberY k
  have hxF1 : xF.1.1 = Polynomial.X := rfl
  have hxF2 : xF.1.2 = 0 := rfl
  have hyF1 : yF.1.1 = 0 := rfl
  have hyF2 : yF.1.2 = Polynomial.X := rfl
  have hx_ne : xF ≠ 0 := fun h ↦
    Polynomial.X_ne_zero (congrArg (fun u : nodalFiberProduct k ↦ u.1.1) h)
  have hy_ne : yF ≠ 0 := fun h ↦
    Polynomial.X_ne_zero (congrArg (fun u : nodalFiberProduct k ↦ u.1.2) h)
  have hxy : xF * yF = 0 := Subtype.ext (Prod.ext (by simp [hxF1, hyF1]) (by simp [hxF2, hyF2]))
  have hyx : yF * xF = 0 := Subtype.ext (Prod.ext (by simp [hxF1, hyF1]) (by simp [hxF2, hyF2]))
  have hev_xF : ev0 xF = 0 := by simp [ev0, nodalFiberEvalZero, hxF1]
  have hev_yF : ev0 yF = 0 := by simp [ev0, nodalFiberEvalZero, hyF1]
  have hν_prod : ν xF * ν yF = 0 := by rw [← map_mul, hxy, map_zero]
  have hνx_ne : ν xF ≠ 0 := fun h ↦ hx_ne (ν.injective (by simpa using h))
  have hνy_ne : ν yF ≠ 0 := fun h ↦ hy_ne (ν.injective (by simpa using h))
  have hev_νx : ev0 (ν xF) = 0 := nodalFiber_evalZero_eq_zero_of_mul_eq_zero hν_prod hνy_ne
  have hev_νy : ev0 (ν yF) = 0 :=
    nodalFiber_evalZero_eq_zero_of_mul_eq_zero (mul_comm (ν xF) (ν yF) ▸ hν_prod) hνx_ne
  have hvanish : ev0 (δ xF) = 0 → ev0 (δ yF) = 0 → False :=
    nodalFiber_vanish_contradict hδ_add hδ_alg hδ_leib h1_mem_IF hev_νx hev_νy
  -- Step 4: Case split on which components of `ν xF` and `ν yF` vanish.
  have hp1 : (ν xF).1.1 * (ν yF).1.1 = 0 := congrArg (fun u : nodalFiberProduct k ↦ u.1.1) hν_prod
  have hp2 : (ν xF).1.2 * (ν yF).1.2 = 0 := congrArg (fun u : nodalFiberProduct k ↦ u.1.2) hν_prod
  rcases mul_eq_zero.mp hp1 with hx1 | hy1 <;> rcases mul_eq_zero.mp hp2 with hx2 | hy2
  · exact hνx_ne (Subtype.ext (Prod.ext hx1 hx2))
  · -- Case B: `(ν xF).1.1 = 0` and `(ν yF).1.2 = 0` (`ν` swaps the two branches).
    obtain ⟨u, hu⟩ := ν.surjective xF
    obtain ⟨ux, uy, hu_eq⟩ := nodalFiber_decomp u
    have hα : ev0 u = 0 := by
      have h0 := congrArg ev0 hu
      rw [hu_eq, map_add ν, map_add ν, AlgEquiv.commutes, map_mul ν, map_mul ν,
        map_add ev0, map_add ev0, AlgHom.commutes, map_mul ev0, map_mul ev0, hev_νx, hev_νy,
        hev_xF] at h0
      simpa using h0
    have hX1 : Polynomial.X = (ν yF).1.1 * (ν uy).1.1 := by
      have h1 := congrArg (fun w : nodalFiberProduct k ↦ w.1.1) hu
      rw [hu_eq, hα, map_zero, zero_add, map_add, map_mul, map_mul] at h1
      change (ν xF * ν ux + ν yF * ν uy).1.1 = xF.1.1 at h1
      simpa [hx1, hxF1] using h1.symm
    obtain ⟨c₁, hc1_ne, hc1_poly⟩ := nodalFiber_poly_unit_of_mul_eq_X hev_νy hX1
    have hνy : ν yF = c₁ • xF := by
      refine Subtype.ext (Prod.ext ?_ ?_)
      · simpa [hxF1, Polynomial.smul_eq_C_mul] using hc1_poly
      · simpa [hxF2] using hy2
    obtain ⟨v, hv⟩ := ν.surjective yF
    obtain ⟨vx, vy, hv_eq⟩ := nodalFiber_decomp v
    have hβ : ev0 v = 0 := by
      have h0 := congrArg ev0 hv
      rw [hv_eq, map_add ν, map_add ν, AlgEquiv.commutes, map_mul ν, map_mul ν,
        map_add ev0, map_add ev0, AlgHom.commutes, map_mul ev0, map_mul ev0, hev_νx, hev_νy,
        hev_yF] at h0
      simpa using h0
    have hX2 : Polynomial.X = (ν xF).1.2 * (ν vx).1.2 := by
      have h1 := congrArg (fun w : nodalFiberProduct k ↦ w.1.2) hv
      rw [hv_eq, hβ, map_zero, zero_add, map_add, map_mul, map_mul] at h1
      change (ν xF * ν vx + ν yF * ν vy).1.2 = yF.1.2 at h1
      simpa [hy2, hyF2] using h1.symm
    obtain ⟨c₂, _, hc2_poly⟩ := nodalFiber_poly_unit_of_mul_eq_X ((ν xF).2.symm.trans hev_νx) hX2
    have hνx : ν xF = c₂ • yF := by
      refine Subtype.ext (Prod.ext ?_ ?_)
      · simpa [hyF1] using hx1
      · simpa [hyF2, Polynomial.smul_eq_C_mul] using hc2_poly
    have hδ_xy : δ xF * yF + (c₂ • yF) * δ yF = 0 := by rw [← hνx, ← hδ_leib, hxy, hδ0]
    have hsum1 : (δ xF).1.2 + Polynomial.C c₂ * (δ yF).1.2 = 0 := by
      have h0 := congrArg (fun w : nodalFiberProduct k ↦ w.1.2) hδ_xy
      have hfac : ((δ xF).1.2 + Polynomial.C c₂ * (δ yF).1.2) * Polynomial.X = 0 := by
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_smul, Prod.snd_add,
          Prod.snd_mul, Prod.smul_snd, Polynomial.smul_eq_C_mul, Subalgebra.coe_zero,
          Prod.snd_zero, hyF2] at h0
        rw [← h0]
        ring
      exact (mul_eq_zero.mp hfac).resolve_right Polynomial.X_ne_zero
    have hδ_yx : δ yF * xF + (c₁ • xF) * δ xF = 0 := by rw [← hνy, ← hδ_leib, hyx, hδ0]
    have hsum2 : (δ yF).1.1 + Polynomial.C c₁ * (δ xF).1.1 = 0 := by
      have h0 := congrArg (fun w : nodalFiberProduct k ↦ w.1.1) hδ_yx
      have hfac : ((δ yF).1.1 + Polynomial.C c₁ * (δ xF).1.1) * Polynomial.X = 0 := by
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_smul, Prod.fst_add,
          Prod.fst_mul, Prod.smul_fst, Polynomial.smul_eq_C_mul, Subalgebra.coe_zero,
          Prod.fst_zero, hxF1] at h0
        rw [← h0]
        ring
      exact (mul_eq_zero.mp hfac).resolve_right Polynomial.X_ne_zero
    have hev1 : ev0 (δ xF) + c₂ * ev0 (δ yF) = 0 := by
      have h0 := congrArg (Polynomial.eval 0) hsum1
      have hdx : (δ xF).1.2.eval 0 = ev0 (δ xF) := (δ xF).2.symm
      have hdy : (δ yF).1.2.eval 0 = ev0 (δ yF) := (δ yF).2.symm
      simpa [hdx, hdy] using h0
    have hev2 : ev0 (δ yF) + c₁ * ev0 (δ xF) = 0 := by
      have h0 := congrArg (Polynomial.eval 0) hsum2
      simpa [ev0, nodalFiberEvalZero] using h0
    -- Step 5: Distinguish `c₁ * c₂ = 1` (producing a non-constant kernel element) vs `c₁ * c₂ ≠ 1`.
    by_cases h12 : c₁ * c₂ = 1
    · let z : nodalFiberProduct k := c₁ • (xF * xF) + c₂ • (yF * yF)
      have hδz : δ z = 0 := by
        have hdx2 : δ (xF * xF) = δ xF * xF + (c₂ • yF) * δ xF := by rw [hδ_leib, hνx]
        have hdy2 : δ (yF * yF) = δ yF * yF + (c₁ • xF) * δ yF := by rw [hδ_leib, hνy]
        have hz_expand : δ z = c₁ • (δ xF * xF + (c₂ • yF) * δ xF) +
            c₂ • (δ yF * yF + (c₁ • xF) * δ yF) := by
          dsimp [z]
          rw [hδ_add, hδ_smul, hδ_smul, hdx2, hdy2]
        have hc12 : Polynomial.C c₁ * Polynomial.C c₂ = (1 : k[X]) := by
          rw [← Polynomial.C_mul, h12, Polynomial.C_1]
        refine Subtype.ext (Prod.ext ?_ ?_)
        · have hz1 := congrArg (fun w : nodalFiberProduct k ↦ w.1.1) hz_expand
          simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_smul, Prod.fst_add,
            Prod.fst_mul, Prod.smul_fst, hxF1, hyF1,
            Polynomial.smul_eq_C_mul, mul_zero, zero_mul, add_zero, zero_add] at hz1
          change (δ z).1.1 = 0
          rw [hz1]
          calc Polynomial.C c₁ * ((δ xF).1.1 * Polynomial.X) +
                Polynomial.C c₂ * (Polynomial.C c₁ * Polynomial.X * (δ yF).1.1)
              = Polynomial.X * ((Polynomial.C c₁ * Polynomial.C c₂) * (δ yF).1.1 +
                  Polynomial.C c₁ * (δ xF).1.1) := by ring
            _ = Polynomial.X * ((δ yF).1.1 + Polynomial.C c₁ * (δ xF).1.1) := by
                rw [hc12, one_mul]
            _ = 0 := by rw [hsum2, mul_zero]
        · have hz2 := congrArg (fun w : nodalFiberProduct k ↦ w.1.2) hz_expand
          simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_smul, Prod.snd_add,
            Prod.snd_mul, Prod.smul_snd, hxF2, hyF2,
            Polynomial.smul_eq_C_mul, mul_zero, zero_mul, add_zero, zero_add] at hz2
          change (δ z).1.2 = 0
          rw [hz2]
          calc Polynomial.C c₁ * (Polynomial.C c₂ * Polynomial.X * (δ xF).1.2) +
                Polynomial.C c₂ * ((δ yF).1.2 * Polynomial.X)
              = Polynomial.X * ((Polynomial.C c₁ * Polynomial.C c₂) * (δ xF).1.2 +
                  Polynomial.C c₂ * (δ yF).1.2) := by ring
            _ = Polynomial.X * ((δ xF).1.2 + Polynomial.C c₂ * (δ yF).1.2) := by
                rw [hc12, one_mul]
            _ = 0 := by rw [hsum1, mul_zero]
      obtain ⟨α, hα⟩ := hδ_conn z hδz
      have hα1 : Polynomial.C α = Polynomial.C c₁ * (Polynomial.X ^ 2) := by
        have h1 := congrArg (fun w : nodalFiberProduct k ↦ w.1.1) hα
        simpa [z, hxF1, hyF1, Polynomial.smul_eq_C_mul, sq] using h1
      have hcoeff : (0 : k) = c₁ := by
        have h2 := congrArg (fun f : k[X] ↦ f.coeff 2) hα1
        simpa [Polynomial.coeff_C, Polynomial.coeff_X_pow] using h2
      exact hc1_ne hcoeff.symm
    · have hmul0 : (1 - c₁ * c₂) * ev0 (δ xF) = 0 := by linear_combination hev1 - c₂ * hev2
      have hdx : ev0 (δ xF) = 0 :=
        (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr (Ne.symm h12))
      have hdy : ev0 (δ yF) = 0 := by linear_combination hev2 - c₁ * hdx
      exact hvanish hdx hdy
  · -- Case A: `(ν yF).1.1 = 0` and `(ν xF).1.2 = 0`.
    have h1 : (δ xF).1.2 * Polynomial.X = 0 := by
      have h0 := congrArg (fun w : nodalFiberProduct k ↦ w.1.2)
        (by rw [← hδ_leib, hxy, hδ0] : δ xF * yF + ν xF * δ yF = 0)
      simpa [hyF2, hx2] using h0
    have h2 : (δ yF).1.1 * Polynomial.X = 0 := by
      have h0 := congrArg (fun w : nodalFiberProduct k ↦ w.1.1)
        (by rw [← hδ_leib, hyx, hδ0] : δ yF * xF + ν yF * δ xF = 0)
      simpa [hxF1, hy1] using h0
    have hdx2 : (δ xF).1.2 = 0 := (mul_eq_zero.mp h1).resolve_right Polynomial.X_ne_zero
    have hdy1 : (δ yF).1.1 = 0 := (mul_eq_zero.mp h2).resolve_right Polynomial.X_ne_zero
    have hdx : ev0 (δ xF) = 0 := by
      have heq : (δ xF).1.1.eval 0 = (δ xF).1.2.eval 0 := (δ xF).2
      simpa [ev0, nodalFiberEvalZero, hdx2] using heq
    have hdy : ev0 (δ yF) = 0 := by simp [ev0, nodalFiberEvalZero, hdy1]
    exact hvanish hdx hdy
  · exact hνy_ne (Subtype.ext (Prod.ext hy1 hy2))

/-- Over any field `k`, the nodal plane `k[x, y] / ⟨x y⟩` is not differentially smooth. -/
theorem not_isDifferentiallySmooth_nodalPlaneQuotient (k : Type u) [Field k] :
    ¬ IsDifferentiallySmooth k (nodalPlaneQuotient k) := by
  rw [isDifferentiallySmooth_iff]
  rintro ⟨_, n, hgk, Ω, _, _, ι, 𝒜, _, d, hc, hdim, hconn, hint⟩
  rw [gkDim_nodalPlaneQuotient] at hgk
  have hn1 : n = 1 := by exact_mod_cast hgk.symm
  subst hn1
  exact not_exists_calculus_nodalPlaneQuotient k Ω ι 𝒜 d hc hdim hconn hint

/-- Over the complex field `ℂ`, the nodal plane `ℂ[x, y] / ⟨x y⟩` is not differentially
smooth. -/
theorem not_isDifferentiallySmooth_complex_nodalPlaneQuotient :
    ¬ IsDifferentiallySmooth ℂ (nodalPlaneQuotient ℂ) :=
  not_isDifferentiallySmooth_nodalPlaneQuotient ℂ

example : nodalX ℚ ≠ 0 ∧ nodalY ℚ ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrArg (fun u : nodalPlaneQuotient ℚ ↦
      (nodalPlaneQuotientAlgEquiv ℚ u : ℚ[X] × ℚ[X]).1) h
    simp only [coe_nodalPlaneQuotientAlgEquiv_nodalX, map_zero, ZeroMemClass.coe_zero,
      Prod.fst_zero] at h0
    exact Polynomial.X_ne_zero h0
  · have h0 := congrArg (fun u : nodalPlaneQuotient ℚ ↦
      (nodalPlaneQuotientAlgEquiv ℚ u : ℚ[X] × ℚ[X]).2) h
    simp only [coe_nodalPlaneQuotientAlgEquiv_nodalY, map_zero, ZeroMemClass.coe_zero,
      Prod.snd_zero] at h0
    exact Polynomial.X_ne_zero h0

end NodalPlane

end DifferentialCalculus
