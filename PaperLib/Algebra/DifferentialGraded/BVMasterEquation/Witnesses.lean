/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.DifferentialGraded.BVMasterEquation.Elimination
public import PaperLib.Algebra.DifferentialGraded.BVMasterEquation.ModuleMasterEq

import PaperLib.Algebra.DifferentialGraded.LInfinityModule.Transfer
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Separation Witnesses for Batalin--Vilkovisky Master Actions

Constructs concrete positive and negative separation witnesses over every characteristic-zero field
`R` for `DifferentialGraded.IsClassicalMasterEquation` and
`DifferentialGraded.bvInducedEffectiveAction` across Lie algebras, Lie modules, $L_\infty$-modules,
and semiclassical Lagrangian critical-point elimination:

1. **Affine `2`-dimensional Lie algebra `aff(1)` (`affTwoStructConst`)**: non-abelian solvable
   `2`-dimensional Lie algebra `[e₀, e₁] = e₁` satisfying
   `IsClassicalMasterEquation (bvActionLie ...)`, paired with a faithful `2`-dimensional module
   (`affTwoModuleRep`) satisfying `IsClassicalMasterEquation (bvActionLieModule ...)`.
2. **Non-Jacobi skew-symmetric `3`-dimensional bracket (`nonJacobiStructConst`)**: skew-symmetric
   bracket failing the Jacobi identity, proving `¬ IsClassicalMasterEquation (bvActionLie ...)`.
3. **Semiclassical Lagrangian elimination witness (`witness_bvInducedEffectiveAction_nonzero`)**:
   contracting `R³` onto `R` along an acyclic rank-`2` subcomplex produces a nonzero quadratic
   ghost effective action `bvInducedEffectiveAction ≠ 0`.
4. **Non-strict $L_\infty$-module BV master action witness
   (`witness_bvActionLInfinityModule_cme`)**: homotopy-transferred $L_\infty$-module over a
   `3`-dimensional solvable Lie algebra on `R²` with both `T 0 ≠ 0` and `T 1 ≠ 0` satisfying
   `IsClassicalMasterEquation (bvActionLInfinityModule ...)`.

## Main declarations

- `DifferentialGraded.affTwoStructConst`,
  `DifferentialGraded.isClassicalMasterEquation_bvActionLie_affTwo`,
  `DifferentialGraded.affTwoModuleRep`,
  `DifferentialGraded.isClassicalMasterEquation_bvActionLieModule_affTwo`.
- `DifferentialGraded.nonJacobiStructConst`,
  `DifferentialGraded.not_isClassicalMasterEquation_bvActionLie_nonJacobi`.
- `DifferentialGraded.witness_bvInducedEffectiveAction_nonzero`,
  `DifferentialGraded.witness_bvActionLInfinityModule_cme`.
-/

@[expose] public section

open scoped BigOperators DirectSum

namespace DifferentialGraded

open TauCeti Superalgebra

section BVWitnesses

universe u

variable (R : Type u)

section StructConsts

variable [Ring R]

/-- Structure constants of the `2`-dimensional non-abelian affine Lie algebra `aff(1)` over `R`
with `[e₀, e₁] = e₁` and `[e₁, e₀] = -e₁`. -/
def affTwoStructConst (a b d : Fin 2) : R :=
  if a = 0 ∧ b = 1 ∧ d = 1 then 1
  else if a = 1 ∧ b = 0 ∧ d = 1 then -1
  else 0

/-- Definitional formula for `affTwoStructConst`. -/
theorem affTwoStructConst_def (a b d : Fin 2) :
    affTwoStructConst R a b d =
      if a = 0 ∧ b = 1 ∧ d = 1 then 1
      else if a = 1 ∧ b = 0 ∧ d = 1 then -1
      else 0 := rfl

private lemma affTwoStructConst_skew (a b d : Fin 2) :
    affTwoStructConst R a b d = -affTwoStructConst R b a d := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;> simp [affTwoStructConst]

private lemma affTwoStructConst_jacobi (a b c e : Fin 2) :
    ∑ d : Fin 2, (affTwoStructConst R a b d * affTwoStructConst R d c e +
      affTwoStructConst R b c d * affTwoStructConst R d a e +
      affTwoStructConst R c a d * affTwoStructConst R d b e) = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    simp [Fin.sum_univ_two, affTwoStructConst]

/-- Matrix representation of `aff(1)` on `R²` given by `T₀ = diag(1, 0)` and `T₁ = E₀₁`
(`[T₀, T₁] = T₁`). -/
def affTwoModuleRep (a i j : Fin 2) : R :=
  if a = 0 ∧ i = 0 ∧ j = 0 then 1
  else if a = 1 ∧ i = 0 ∧ j = 1 then 1
  else 0

/-- Definitional formula for `affTwoModuleRep`. -/
theorem affTwoModuleRep_def (a i j : Fin 2) :
    affTwoModuleRep R a i j =
      if a = 0 ∧ i = 0 ∧ j = 0 then 1
      else if a = 1 ∧ i = 0 ∧ j = 1 then 1
      else 0 := rfl

/-- Skew-symmetric `3`-dimensional structure constants over `R` failing the Jacobi identity:
`[e₀, e₁] = e₁` and `[e₁, e₂] = e₂`
(`[[e₀, e₁], e₂] + [[e₁, e₂], e₀] + [[e₂, e₀], e₁] = e₂ ≠ 0`). -/
def nonJacobiStructConst (a b d : Fin 3) : R :=
  if a = 0 ∧ b = 1 ∧ d = 1 then 1
  else if a = 1 ∧ b = 0 ∧ d = 1 then -1
  else if a = 1 ∧ b = 2 ∧ d = 2 then 1
  else if a = 2 ∧ b = 1 ∧ d = 2 then -1
  else 0

/-- Definitional formula for `nonJacobiStructConst`. -/
theorem nonJacobiStructConst_def (a b d : Fin 3) :
    nonJacobiStructConst R a b d =
      if a = 0 ∧ b = 1 ∧ d = 1 then 1
      else if a = 1 ∧ b = 0 ∧ d = 1 then -1
      else if a = 1 ∧ b = 2 ∧ d = 2 then 1
      else if a = 2 ∧ b = 1 ∧ d = 2 then -1
      else 0 := rfl

private lemma nonJacobiStructConst_skew (a b d : Fin 3) :
    nonJacobiStructConst R a b d = -nonJacobiStructConst R b a d := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;> simp [nonJacobiStructConst]

end StructConsts

section FieldWitnesses

variable [Field R]

/-- Positive CME witness: `bvActionLie (affTwoStructConst R)` satisfies `{S_L, S_L} = 0` on
`BVAlgebra R (Fin 0) (Fin 2)` with nonzero structure constant `affTwoStructConst R 0 1 1 = 1`. -/
theorem isClassicalMasterEquation_bvActionLie_affTwo [Invertible (2 : R)] :
    IsClassicalMasterEquation (bvActionLie (R := R) (ι₀ := Fin 0) (affTwoStructConst R)) ∧
      affTwoStructConst R 0 1 1 = 1 :=
  ⟨(isClassicalMasterEquation_bvActionLie_iff (affTwoStructConst_skew R)).mpr
      (affTwoStructConst_jacobi R), rfl⟩

/-- Positive Lie-module CME witness: `bvActionLieModule (affTwoStructConst R) (affTwoModuleRep R)`
satisfies `{S_M, S_M} = 0` on `BVAlgebra R (Fin 2) (Fin 2)` with nonzero action
`affTwoModuleRep R 1 0 1 = 1`. -/
theorem isClassicalMasterEquation_bvActionLieModule_affTwo [Invertible (2 : R)] :
    IsClassicalMasterEquation
        (bvActionLieModule (R := R) (affTwoStructConst R) (affTwoModuleRep R)) ∧
      affTwoModuleRep R 1 0 1 = 1 := by
  refine ⟨(isClassicalMasterEquation_bvActionLieModule_iff (affTwoStructConst_skew R)
    (affTwoModuleRep R)).mpr ⟨affTwoStructConst_jacobi R, fun a b i j ↦ ?_⟩, rfl⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [affTwoStructConst, affTwoModuleRep]

/-- Negative CME sharpness witness: `bvActionLie (nonJacobiStructConst R)` violates `{S_L, S_L} = 0`
because `nonJacobiStructConst R` fails the Jacobi identity at `(0, 1, 2, 2)`. -/
theorem not_isClassicalMasterEquation_bvActionLie_nonJacobi [Invertible (2 : R)] :
    ¬ IsClassicalMasterEquation (bvActionLie (R := R) (ι₀ := Fin 0) (nonJacobiStructConst R)) := by
  rw [isClassicalMasterEquation_bvActionLie_iff (nonJacobiStructConst_skew R)]
  intro h
  have h012 := h 0 1 2 2
  simp [nonJacobiStructConst] at h012

private lemma bvOddField_zero_mul_one_ne_zero :
    bvOddField (R := R) (ι₀ := Fin 0) (0 : Fin 2) * bvOddField (1 : Fin 2) ≠ 0 := by
  intro h0
  have hd0 : bvDerivFieldOdd (R := R) (ι₀ := Fin 0) (0 : Fin 2)
      (bvOddField (0 : Fin 2) * bvOddField (1 : Fin 2)) = bvOddField (1 : Fin 2) := by
    rw [(isSuperderivation_bvDerivFieldOdd (R := R) (ι₀ := Fin 0) (0 : Fin 2)).leibniz
      (bvOddField_mem_one (0 : Fin 2)) (bvOddField (1 : Fin 2)),
      bvDerivFieldOdd_oddField_self, one_mul,
      bvDerivFieldOdd_oddField_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, smul_zero, add_zero]
  have hd1 : bvDerivFieldOdd (R := R) (ι₀ := Fin 0) (1 : Fin 2)
      (bvDerivFieldOdd (0 : Fin 2) (bvOddField (0 : Fin 2) * bvOddField (1 : Fin 2))) = 1 := by
    rw [hd0, bvDerivFieldOdd_oddField_self]
  rw [h0, map_zero, map_zero] at hd1
  have heval := congrArg (semiFreeEval (R := R) (ι₀ := Fin 0 ⊕ Fin 2) (ι₁ := Fin 2 ⊕ Fin 0) 0) hd1
  simp only [map_zero, map_one] at heval
  exact zero_ne_one heval

/-- Semiclassical Lagrangian elimination witness: contracting `R³` onto `R` along the acyclic
rank-`2` subcomplex `d_M (x, y, z) = (0, 0, y)` with `h (x, y, z) = (0, z, 0)` and off-diagonal
perturbations `T₀ (x, y, z) = (y, 0, 0)`, `T₁ (x, y, z) = (0, 0, x)` yields a nonzero quadratic
induced BV action `bvInducedEffectiveAction ≠ 0`. -/
theorem witness_bvInducedEffectiveAction_nonzero :
    ∃ (dM : Module.End R (R × R × R))
      (c : LinearSpecialContraction dM (0 : Module.End R R))
      (T : Fin 2 → Module.End R (R × R × R)) (wZStar : Module.Dual R R) (wZ : R),
      bvInducedEffectiveAction (ν₀ := Fin 0) c T wZStar wZ ≠ 0 := by
  let dM : Module.End R (R × R × R) :=
    { toFun v := (0, 0, v.2.1)
      map_add' _ _ := by ext <;> simp
      map_smul' _ _ := by ext <;> simp }
  let c : LinearSpecialContraction dM (0 : Module.End R R) :=
    { incl :=
        { toFun x := (x, 0, 0)
          map_add' _ _ := by ext <;> simp
          map_smul' _ _ := by ext <;> simp }
      proj :=
        { toFun v := v.1
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      homotopy :=
        { toFun v := (0, v.2.2, 0)
          map_add' _ _ := by ext <;> simp
          map_smul' _ _ := by ext <;> simp }
      dM_comp_incl := LinearMap.ext fun _ ↦ rfl
      proj_comp_dM := LinearMap.ext fun _ ↦ rfl
      proj_comp_incl := LinearMap.ext fun _ ↦ rfl
      dM_comp_homotopy_add_homotopy_comp_dM := LinearMap.ext fun v ↦ by ext <;> simp [dM]
      homotopy_comp_incl := LinearMap.ext fun _ ↦ rfl
      proj_comp_homotopy := LinearMap.ext fun _ ↦ rfl
      homotopy_comp_homotopy := LinearMap.ext fun _ ↦ rfl }
  let T0 : Module.End R (R × R × R) :=
    { toFun v := (v.2.1, 0, 0)
      map_add' _ _ := by ext <;> simp
      map_smul' _ _ := by ext <;> simp }
  let T1 : Module.End R (R × R × R) :=
    { toFun v := (0, 0, v.1)
      map_add' _ _ := by ext <;> simp
      map_smul' _ _ := by ext <;> simp }
  let T : Fin 2 → Module.End R (R × R × R) := ![T0, T1]
  refine ⟨dM, c, T, LinearMap.id, 1, ?_⟩
  rw [bvInducedEffectiveAction_eq]
  have hj2 : ∑ a : Fin 3 → Fin 2,
      (LinearMap.id : Module.Dual R R) (c.proj (bvTreeOp c T 2 a (c.incl 1))) •
        bvOddMonomial (R := R) (ν₀ := Fin 0) a = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by
      rw [bvOddMonomial_eq_zero_of_card_lt (by decide : Fintype.card (Fin 2) < 3) a, smul_zero]
  have hj0 : ∑ a : Fin 1 → Fin 2,
      (LinearMap.id : Module.Dual R R) (c.proj (bvTreeOp c T 0 a (c.incl 1))) •
        bvOddMonomial (R := R) (ν₀ := Fin 0) a = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by
      have ha0 : c.proj (bvTreeOp c T 0 a (c.incl 1)) = 0 := by
        have h0 : a 0 = 0 ∨ a 0 = 1 := by generalize a 0 = k; fin_cases k <;> simp
        rcases h0 with h0 | h0 <;> simp [c, T, T0, T1, h0]
      rw [LinearMap.id_apply, ha0, zero_smul]
  have hj1 : ∑ a : Fin 2 → Fin 2,
      (LinearMap.id : Module.Dual R R) (c.proj (bvTreeOp c T 1 a (c.incl 1))) •
        bvOddMonomial (R := R) (ν₀ := Fin 0) a =
      bvOddField (R := R) (ι₀ := Fin 0) (0 : Fin 2) * bvOddField (1 : Fin 2) := by
    let a₀₁ : Fin 2 → Fin 2 := ![0, 1]
    rw [Finset.sum_eq_single a₀₁]
    · have htree : c.proj (bvTreeOp c T 1 a₀₁ (c.incl 1)) = 1 := by
        simp [a₀₁, c, T, T0, T1]
      have hmon : bvOddMonomial (R := R) (ν₀ := Fin 0) a₀₁ =
          bvOddField (0 : Fin 2) * bvOddField (1 : Fin 2) := by
        simp [bvOddMonomial_succ, bvOddMonomial_zero, a₀₁]
      rw [LinearMap.id_apply, htree, hmon, one_smul]
    · intro a _ hne
      have hcoef : c.proj (bvTreeOp c T 1 a (c.incl 1)) = 0 := by
        have h0 : a 0 = 0 ∨ a 0 = 1 := by generalize a 0 = k; fin_cases k <;> simp
        have h1 : a 1 = 0 ∨ a 1 = 1 := by generalize a 1 = k; fin_cases k <;> simp
        have htl : Fin.tail a 0 = a 1 := rfl
        rw [bvTreeOp_succ, bvTreeOp_zero, htl]
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
        · simp [c, T, T0, T1, h0, h1]
        · exact absurd (funext fun k ↦ by fin_cases k <;> simp [a₀₁, h0, h1]) hne
        · simp [c, T, T0, T1, h0, h1]
        · simp [c, T, T0, T1, h0, h1]
      rw [LinearMap.id_apply, hcoef, zero_smul]
    · intro h; exact absurd (Finset.mem_univ a₀₁) h
  simp only [Fintype.card_fin, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    LinearMap.zero_apply, map_zero, zero_smul, zero_add, hj0, hj1, hj2, smul_zero, add_zero,
    pow_one, neg_one_smul]
  exact neg_ne_zero.mpr (bvOddField_zero_mul_one_ne_zero R)

@[ext]
private structure SolvableThree (S : Type*) where
  toProd : S × S × S

private instance instZeroSolvableThree {S : Type*} [Zero S] : Zero (SolvableThree S) := ⟨⟨0⟩⟩

private instance instAddSolvableThree {S : Type*} [Add S] : Add (SolvableThree S) :=
  ⟨fun u v ↦ ⟨u.toProd + v.toProd⟩⟩

private instance instNegSolvableThree {S : Type*} [Neg S] : Neg (SolvableThree S) :=
  ⟨fun u ↦ ⟨-u.toProd⟩⟩

private instance instSubSolvableThree {S : Type*} [Sub S] : Sub (SolvableThree S) :=
  ⟨fun u v ↦ ⟨u.toProd - v.toProd⟩⟩

private instance instSMulSolvableThree {M S : Type*} [SMul M S] : SMul M (SolvableThree S) :=
  ⟨fun r u ↦ ⟨r • u.toProd⟩⟩

@[simp]
private lemma SolvableThree.toProd_zero {S : Type*} [Zero S] :
    (0 : SolvableThree S).toProd = 0 := rfl

@[simp]
private lemma SolvableThree.toProd_add {S : Type*} [Add S] (u v : SolvableThree S) :
    (u + v).toProd = u.toProd + v.toProd := rfl

@[simp]
private lemma SolvableThree.toProd_neg {S : Type*} [Neg S] (u : SolvableThree S) :
    (-u).toProd = -u.toProd := rfl

@[simp]
private lemma SolvableThree.toProd_sub {S : Type*} [Sub S] (u v : SolvableThree S) :
    (u - v).toProd = u.toProd - v.toProd := rfl

@[simp]
private lemma SolvableThree.toProd_smul {M S : Type*} [SMul M S] (r : M) (u : SolvableThree S) :
    (r • u).toProd = r • u.toProd := rfl

private instance instAddCommGroupSolvableThree {S : Type*} [AddCommGroup S] :
    AddCommGroup (SolvableThree S) :=
  Function.Injective.addCommGroup SolvableThree.toProd (fun _ _ h ↦ SolvableThree.ext h) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private instance instModuleSolvableThree {S : Type*} [CommRing S] :
    Module S (SolvableThree S) :=
  Function.Injective.module S ⟨⟨SolvableThree.toProd, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ SolvableThree.ext h) (fun _ _ ↦ rfl)

private instance instBracketSolvableThree {S : Type*} [CommRing S] :
    Bracket (SolvableThree S) (SolvableThree S) :=
  ⟨fun u v ↦ ⟨(u.toProd.2.2 * v.toProd.1 - v.toProd.2.2 * u.toProd.1, 0, 0)⟩⟩

private instance instLieRingSolvableThree {S : Type*} [CommRing S] :
    LieRing (SolvableThree S) where
  add_lie u v w := by ext <;> simp [Bracket.bracket]; ring
  lie_add u v w := by ext <;> simp [Bracket.bracket]; ring
  lie_self u := by ext <;> simp [Bracket.bracket]
  leibniz_lie u v w := by ext <;> simp [Bracket.bracket]; ring

private instance instLieAlgebraSolvableThree {S : Type*} [CommRing S] :
    LieAlgebra S (SolvableThree S) where
  lie_smul r u v := by ext <;> simp [Bracket.bracket]; ring

private def twoTermGrading (S : Type*) [CommRing S] (q : ℤ) : Submodule S (S × S) :=
  if q = 0 then LinearMap.ker (LinearMap.snd S S S)
  else if q = 1 then LinearMap.ker (LinearMap.fst S S S)
  else ⊥

private def twoTermDecompAddHom (S : Type*) [CommRing S] :
    (S × S) →+ ⨁ q : ℤ, twoTermGrading S q where
  toFun v :=
    DirectSum.of (fun q ↦ twoTermGrading S q) 0 ⟨(v.1, 0), by simp [twoTermGrading]⟩ +
    DirectSum.of (fun q ↦ twoTermGrading S q) 1 ⟨(0, v.2), by simp [twoTermGrading]⟩
  map_zero' := by
    have h0 : (⟨(0, 0), by simp [twoTermGrading]⟩ : twoTermGrading S 0) = 0 := rfl
    have h1 : (⟨(0, 0), by simp [twoTermGrading]⟩ : twoTermGrading S 1) = 0 := rfl
    simp [h0, h1]
  map_add' u v := by
    have h0 : (⟨(u.1 + v.1, 0), by simp [twoTermGrading]⟩ : twoTermGrading S 0) =
        ⟨(u.1, 0), by simp [twoTermGrading]⟩ + ⟨(v.1, 0), by simp [twoTermGrading]⟩ := by
      ext <;> simp
    have h1 : (⟨(0, u.2 + v.2), by simp [twoTermGrading]⟩ : twoTermGrading S 1) =
        ⟨(0, u.2), by simp [twoTermGrading]⟩ + ⟨(0, v.2), by simp [twoTermGrading]⟩ := by
      ext <;> simp
    simp only [Prod.fst_add, Prod.snd_add, h0, h1, map_add]
    abel

private instance instDecompositionTwoTermGrading {S : Type*} [CommRing S] :
    DirectSum.Decomposition (twoTermGrading S) where
  decompose' := twoTermDecompAddHom S
  left_inv v := by simp [twoTermDecompAddHom]
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of q y =>
      rcases y with ⟨⟨a, b⟩, hy⟩
      by_cases h0 : q = 0
      · subst h0
        have hb : b = 0 := by simpa [twoTermGrading] using hy
        subst hb
        have h1 : (⟨(0, 0), by simp [twoTermGrading]⟩ : twoTermGrading S 1) = 0 := rfl
        simp [twoTermDecompAddHom, h1]
      · by_cases h1 : q = 1
        · subst h1
          have ha : a = 0 := by simpa [twoTermGrading] using hy
          subst ha
          have hz : (⟨(0, 0), by simp [twoTermGrading]⟩ : twoTermGrading S 0) = 0 := rfl
          simp [twoTermDecompAddHom, hz]
        · have hbot : (a, b) = (0, 0) := by simpa [twoTermGrading, h0, h1] using hy
          cases hbot
          have hy0 : (⟨(0, 0), hy⟩ : twoTermGrading S q) = 0 := rfl
          simp [hy0]
    | add _ _ ih1 ih2 => rw [map_add, map_add, ih1, ih2]

/-- Positive CME witness for a non-strict $L_\infty$-module: there exist a `3`-dimensional
non-abelian solvable Lie algebra `L`, a `2`-dimensional `ℤ`-graded complex `(R², 0)`, and a
finite-arity bracket family `T` with both `T 0 ≠ 0` and `T 1 ≠ 0` whose BV action
`bvActionLInfinityModule` satisfies `IsClassicalMasterEquation`. -/
theorem witness_bvActionLInfinityModule_cme [CharZero R] :
    ∃ (L : Type u) (_ : LieRing L) (_ : LieAlgebra R L)
      (bL : Module.Basis (Fin 3) R L)
      (ℳ : ℤ → Submodule R (R × R)) (_ : DirectSum.Decomposition ℳ)
      (bM : Module.Basis (Unit ⊕ Unit) R (R × R))
      (T : ∀ p : ℕ, AlternatingMap R L (Module.End R (R × R)) (Fin (p + 1))),
      T 0 ≠ 0 ∧ T 1 ≠ 0 ∧
      IsClassicalMasterEquation (bvActionLInfinityModule bL bM 0 2 T) := by
  let _ : LieRing (Module.End R (R × R × R × R)) := LieRing.ofAssociativeRing
  let _ : LieAlgebra R (Module.End R (R × R × R × R)) := LieAlgebra.ofAssociativeAlgebra
  let eL : SolvableThree R ≃ₗ[R] (Fin 3 → R) :=
    { toFun u := ![u.toProd.1, u.toProd.2.1, u.toProd.2.2]
      invFun f := ⟨(f 0, f 1, f 2)⟩
      map_add' u v := by ext i; fin_cases i <;> simp
      map_smul' r u := by ext i; fin_cases i <;> simp
      left_inv := fun ⟨⟨_, _, _⟩⟩ ↦ rfl
      right_inv f := by ext i; fin_cases i <;> rfl }
  let bL : Module.Basis (Fin 3) R (SolvableThree R) := Module.Basis.ofEquivFun eL
  let eM : (R × R) ≃ₗ[R] (Unit ⊕ Unit → R) :=
    { toFun v := Sum.elim (fun _ ↦ v.1) (fun _ ↦ v.2)
      invFun f := (f (.inl ()), f (.inr ()))
      map_add' _ _ := by ext (_ | _) <;> rfl
      map_smul' _ _ := by ext (_ | _) <;> rfl
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv f := by ext (_ | _) <;> rfl }
  let bM : Module.Basis (Unit ⊕ Unit) R (R × R) := Module.Basis.ofEquivFun eM
  let dM : Module.End R (R × R × R × R) :=
    { toFun v := (0, 0, 0, v.2.2.1)
      map_add' _ _ := by ext <;> simp
      map_smul' _ _ := by ext <;> simp }
  let c : LinearContraction dM (0 : Module.End R (R × R)) :=
    { incl :=
        { toFun z := (z.1, z.2, 0, 0)
          map_add' _ _ := by ext <;> simp
          map_smul' _ _ := by ext <;> simp }
      proj :=
        { toFun v := (v.1, v.2.1)
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      homotopy :=
        { toFun v := (0, 0, v.2.2.2, 0)
          map_add' _ _ := by ext <;> simp
          map_smul' _ _ := by ext <;> simp }
      dM_comp_incl := LinearMap.ext fun _ ↦ rfl
      proj_comp_dM := LinearMap.ext fun _ ↦ rfl
      proj_comp_incl := LinearMap.ext fun _ ↦ rfl
      dM_comp_homotopy_add_homotopy_comp_dM := LinearMap.ext fun v ↦ by ext <;> simp [dM] }
  let ρ : SolvableThree R →ₗ⁅R⁆ Module.End R (R × R × R × R) :=
    { toFun u :=
        { toFun v := (u.toProd.1 * v.2.2.1 + u.toProd.2.2 * v.1, 0, 0, u.toProd.2.1 * v.2.1)
          map_add' _ _ := by ext <;> simp <;> ring
          map_smul' _ _ := by ext <;> simp <;> ring }
      map_add' _ _ := by refine LinearMap.ext fun _ ↦ ?_; ext <;> simp <;> ring
      map_smul' _ _ := by refine LinearMap.ext fun _ ↦ ?_; ext <;> simp <;> ring
      map_lie' {u v} := by
        rw [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
        refine LinearMap.ext fun w ↦ ?_
        ext <;> simp [Bracket.bracket]; ring }
  let ambGrad : ℤ → Submodule R (R × R × R × R) := fun q ↦
    if q = 0 then
      { carrier := {v | v.2.1 = 0 ∧ v.2.2.2 = 0}
        zero_mem' := ⟨rfl, rfl⟩
        add_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
        smul_mem' r {a} ha := ⟨by simp [ha.1], by simp [ha.2]⟩ }
    else if q = 1 then
      { carrier := {v | v.1 = 0 ∧ v.2.2.1 = 0}
        zero_mem' := ⟨rfl, rfl⟩
        add_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
        smul_mem' r {a} ha := ⟨by simp [ha.1], by simp [ha.2]⟩ }
    else ⊥
  have hdM_sq : dM ∘ₗ dM = 0 := LinearMap.ext fun _ ↦ rfl
  have hincl : ∀ ⦃q : ℤ⦄ ⦃y : R × R⦄, y ∈ twoTermGrading R q → c.incl y ∈ ambGrad q := by
    intro q y hy
    by_cases h0 : q = 0
    · subst h0; have hy2 : y.2 = 0 := by simpa [twoTermGrading] using hy
      exact ⟨hy2, rfl⟩
    · by_cases h1 : q = 1
      · subst h1; have hy1 : y.1 = 0 := by simpa [twoTermGrading] using hy
        simp only [ambGrad, one_ne_zero, ↓reduceIte]; exact ⟨hy1, rfl⟩
      · have hyz : y = 0 := by simpa [twoTermGrading, h0, h1] using hy
        subst hyz; simp
  have hproj : ∀ ⦃q : ℤ⦄ ⦃x : R × R × R × R⦄, x ∈ ambGrad q → c.proj x ∈ twoTermGrading R q := by
    intro q x hx
    by_cases h0 : q = 0
    · subst h0; simp only [ambGrad, ↓reduceIte] at hx; simp [twoTermGrading, c, hx.1]
    · by_cases h1 : q = 1
      · subst h1; simp only [ambGrad, one_ne_zero, ↓reduceIte] at hx
        simp [twoTermGrading, c, hx.1]
      · simp only [ambGrad, h0, h1, ↓reduceIte, Submodule.mem_bot] at hx
        subst hx; simp
  have hhom : ∀ ⦃q : ℤ⦄ ⦃x : R × R × R × R⦄, x ∈ ambGrad q → c.homotopy x ∈ ambGrad (q - 1) := by
    intro q x hx
    by_cases h0 : q = 0
    · subst h0; simp only [ambGrad, ↓reduceIte] at hx
      have hc0 : c.homotopy x = 0 := by ext <;> simp [c, hx.2]
      rw [hc0]; exact zero_mem _
    · by_cases h1 : q = 1
      · subst h1; simp only [sub_self, ambGrad, ↓reduceIte]; exact ⟨rfl, rfl⟩
      · simp only [ambGrad, h0, h1, ↓reduceIte, Submodule.mem_bot] at hx
        subst hx; simp
  have hρ_mem : ∀ (l : SolvableThree R) ⦃q : ℤ⦄ ⦃x : R × R × R × R⦄,
      x ∈ ambGrad q → ρ l x ∈ ambGrad q := by
    intro l q x hx
    by_cases h0 : q = 0
    · subst h0; simp only [ambGrad, ↓reduceIte] at hx ⊢; exact ⟨rfl, by simp [ρ, hx.1]⟩
    · by_cases h1 : q = 1
      · subst h1; simp only [ambGrad, one_ne_zero, ↓reduceIte] at hx ⊢
        exact ⟨by simp [ρ, hx.1, hx.2], rfl⟩
      · simp only [ambGrad, h0, h1, ↓reduceIte, Submodule.mem_bot] at hx
        subst hx; simp
  have hρ_comm : ∀ l : SolvableThree R, dM ∘ₗ ρ l = ρ l ∘ₗ dM := fun l ↦ by
    refine LinearMap.ext fun v ↦ ?_; ext <;> simp [dM, ρ]
  let T := homotopyTransferBracket c ρ
  have hinf : IsLInfinityModule (twoTermGrading R) 0 T :=
    isLInfinityModule_homotopyTransfer c hdM_sq ambGrad (twoTermGrading R)
      (fun _ _ _ ↦ zero_mem _) hincl hproj hhom ρ hρ_mem hρ_comm
  have hvan : ∀ p ≥ 2, T p = 0 := fun p hp ↦
    homotopyTransferBracket_eq_zero_of_bounded c hdM_sq ambGrad (twoTermGrading R)
      (fun _ _ _ ↦ zero_mem _) hincl hproj hhom ρ hρ_mem hρ_comm (a := 0) (b := 1)
      (fun q _ ↦ by
        have h0 : q ≠ 0 := by omega
        have h1 : q ≠ 1 := by omega
        simp [twoTermGrading, h0, h1])
      (by omega)
  let deg : Unit ⊕ Unit → ℤ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  have hbM_mem : ∀ i : Unit ⊕ Unit, bM i ∈ twoTermGrading R (deg i) := by
    rintro (_ | _) <;> simp [bM, eM, deg, twoTermGrading]
  have hdeg : ∀ i : Unit ⊕ Unit,
      (Even (deg i) ↔ ∃ i₀ : Unit, i = .inl i₀) ∧
        (Odd (deg i) ↔ ∃ i₁ : Unit, i = .inr i₁) := by
    rintro (_ | _) <;> simp [deg]
  refine ⟨SolvableThree R, inferInstance, inferInstance, bL, twoTermGrading R, inferInstance,
    bM, T, ?_, ?_, ?_⟩
  · intro h0
    have hval := LinearMap.congr_fun (DFunLike.congr_fun h0 ![⟨(0, 0, 1)⟩]) ((1 : R), (0 : R))
    have hs : T 0 ![⟨(0, 0, 1)⟩] (1, 0) = ((1 : R), (0 : R)) := by
      rw [homotopyTransferBracket_zero_apply]
      ext <;> simp [c, ρ]
    rw [hs] at hval
    exact one_ne_zero (congrArg Prod.fst hval)
  · intro h1
    have hval := LinearMap.congr_fun
      (DFunLike.congr_fun h1 ![⟨(1, 0, 0)⟩, ⟨(0, 1, 0)⟩]) ((0 : R), (1 : R))
    have hs : T 1 ![⟨(1, 0, 0)⟩, ⟨(0, 1, 0)⟩] (0, 1) = ((1 : R), (0 : R)) := by
      rw [homotopyTransferBracket_apply]
      have hfin : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap (0 : Fin 2) 1} := by
        decide
      rw [hfin, Finset.sum_insert (by decide), Finset.sum_singleton, Equiv.Perm.sign_one,
        Equiv.Perm.sign_swap (by decide), one_smul, Units.neg_smul, one_smul]
      ext <;> simp [c, ρ, htOp_succ, htOp_zero]
    rw [hs] at hval
    exact one_ne_zero (congrArg Prod.fst hval)
  · exact (isClassicalMasterEquation_bvActionLInfinityModule_iff_of_vanish bL bM deg hbM_mem hdeg
      (fun _ _ _ ↦ zero_mem _) (fun p _ _ x _ hm ↦ hinf.bracket_mem p x hm) hvan).mpr hinf

end FieldWitnesses

end BVWitnesses

end DifferentialGraded
