/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import PaperLib.NumberTheory.Iwasawa.SouleChern.TorusWeyl
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusChernBasis
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusModTwo

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusSingBasis
import Mathlib.Tactic.Linarith
import PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylKunneth
import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

/-!
# One-Dimensional `GL_2(𝔽_q)` Mod-`2` Transfer Criteria and Unconditional `hc2`

Combines `TorusModTwo` and `TorusChernBasis` to establish:

1. **One-Dimensional Uniqueness Criterion `W₃` (`exists_he2_of_singular`)**:
   any singular class `y_sing ∈ H³(BGL_2(Fq); ZMod 2)` restricting nontrivially to `BT_2` and
   trivially to the first torus factor `Fqˣ × {1}` induces the exact algebraic class
   `y ∈ H³(GL_2(Fq); ZMod 2)` restricting to `u₀ t₁ + u₁ t₀`.
2. **One-Dimensional Uniqueness Criterion `W₄` (`exists_hc2_of_singular_int`)**:
   any integral singular class `z_sing ∈ H⁴(BGL_2(Fq); ℤ)` whose mod-`2` reduction restricts
   nontrivially to `BT_2` and trivially to `Fqˣ × {1}` induces the exact algebraic class
   `z ∈ H⁴(GL_2(Fq); ZMod 2)` restricting to `t₀ t₁`.
3. **Unconditional Degree-`4` `GL_2(𝔽_q)` Mod-`2` Class (`exists_hc2_unconditional`)**:
   instantiating `exists_hc2_of_singular_int` with the virtual Brauer lift
   `virtualStageToComplexBU` on `ClassifyingStage (GL_2(Fq)) 6` discharges `hc2` unconditionally
   for every odd finite field `Fq`.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Matrix Module MonoidalCategory Rep groupCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChern.Simplicial
open TauCeti
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrauerCharLift
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ChernCoeffReduce
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorRepMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorStageCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SolomonPartitionBound
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.StageBundleHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusChernBasis
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusModTwo
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusKunnethBase
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusSingBasis
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylKunneth
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.GlTwoTransfer

local notation "mZ" => intUnitMod

attribute [local instance high] ModuleCat.instLinear

/-! ### 1. First-Factor Restriction and Weyl Swap Coordinates -/

section ModTwoUniqueness

/-- First-factor inclusion `C →* (Fin 2 → C)` sending `c ↦ ![c, 1]`
(`\label{def:sct-mgt-first-factor}`). -/
@[expose] def firstFactorHom (C : Type*) [Group C] : C →* (Fin 2 → C) where
  toFun c := ![c, 1]
  map_one' := funext fun i ↦ by fin_cases i <;> rfl
  map_mul' a b := funext fun i ↦ by fin_cases i <;> simp

private lemma map_trivial_hom_eq_zero {k G H : Type} [CommRing k] [Group G] [Group H]
    (d : ℕ) (hd : 1 ≤ d) (x : groupCohomology (Rep.trivial k H k) d) :
    groupCohomology.map (1 : G →* H) (𝟙 (Rep.trivial k G k)) d x = 0 := by
  let p1 : G →* PUnit.{1} := 1
  let p2 : PUnit.{1} →* H := 1
  have hfac : (1 : G →* H) = p2.comp p1 := MonoidHom.ext fun _ ↦ rfl
  have hcomp := groupCohomology.map_comp p2 p1
    (A := Rep.trivial k H k) (B := Rep.trivial k PUnit.{1} k) (C := Rep.trivial k G k)
    (𝟙 (Rep.trivial k PUnit.{1} k)) (𝟙 (Rep.trivial k G k)) d
  have hcg := groupCohomology.map_congr (A := Rep.trivial k H k) (B := Rep.trivial k G k)
    (f := (1 : G →* H)) (g := p2.comp p1)
    (φ := 𝟙 (Rep.trivial k G k))
    (ψ := (Rep.resFunctor p1).map (𝟙 (Rep.trivial k PUnit.{1} k)) ≫ 𝟙 (Rep.trivial k G k))
    hfac rfl d
  have hsub : Subsingleton (groupCohomology (Rep.trivial k PUnit.{1} k) d) := by
    obtain ⟨m, rfl⟩ : ∃ m, m + 1 = d := ⟨d - 1, by omega⟩
    exact subsingleton_groupCohomology_punit k m
  have h1 : groupCohomology.map (1 : G →* H) (𝟙 (Rep.trivial k G k)) d x =
      groupCohomology.map p1 (𝟙 (Rep.trivial k G k)) d
        (groupCohomology.map p2 (𝟙 (Rep.trivial k PUnit.{1} k)) d x) := by
    change (groupCohomology.map (1 : G →* H) (𝟙 (Rep.trivial k G k)) d) x =
      (groupCohomology.map p2 (𝟙 (Rep.trivial k PUnit.{1} k)) d ≫
        groupCohomology.map p1 (𝟙 (Rep.trivial k G k)) d) x
    rw [← hcomp]; exact ConcreteCategory.congr_hom hcg x
  rw [h1, hsub.elim (groupCohomology.map p2 (𝟙 (Rep.trivial k PUnit.{1} k)) d x) 0, map_zero]

private lemma map_firstFactorHom_torusKunnethEquiv {C : Type} [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard2 : (Nat.card C : ZMod 2) = 0)
    (d : ℕ) (v : DegTuple 2 d → ZMod 2) :
    groupCohomology.map (firstFactorHom C) (𝟙 (Rep.trivial (ZMod 2) C (ZMod 2))) d
        (torusKunnethEquiv (ZMod 2) g hg hcard2 2 d v) =
      v ⟨![d, 0], by simp [Fin.sum_univ_two]⟩ • cyclicGen (ZMod 2) g hg hcard2 d := by
  let famC := fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) C (ZMod 2)) m : Type)
  apply DirectSum.of_injective (β := famC) d
  rw [← cohomologyRingMap_of, of_torusKunnethEquiv, map_sum, DirectSum.of_smul]
  let α0 : DegTuple 2 d := ⟨![d, 0], by simp [Fin.sum_univ_two]⟩
  refine (Finset.sum_eq_single α0 (fun α _ hne ↦ ?_) (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans
    ?_
  · rw [map_smul]
    have h1pos : 1 ≤ α.1 1 := by
      by_contra h0; push Not at h0
      have h1z : α.1 1 = 0 := by omega
      have h0d : α.1 0 = d := by
        have hs := α.2; rw [Fin.sum_univ_two, h1z, add_zero] at hs; exact hs
      apply hne; apply Subtype.ext; funext i; fin_cases i
      · exact h0d
      · exact h1z
    simp only [torusOrderedClass_two, map_mul, ← AlgHom.comp_apply, ← cohomologyRingMap_comp]
    have htriv : (Pi.evalMonoidHom (fun _ ↦ C) (1 : Fin 2)).comp (firstFactorHom C) = 1 :=
      MonoidHom.ext fun _ ↦ rfl
    rw [htriv]
    have h2z : cohomologyRingMap (k := ZMod 2) (1 : C →* C)
        (DirectSum.of famC (α.1 1) (cyclicGen (ZMod 2) g hg hcard2 (α.1 1))) = 0 := by
      rw [cohomologyRingMap_of, map_trivial_hom_eq_zero (α.1 1) h1pos _, map_zero]
    rw [h2z, mul_zero, smul_zero]
  · rw [map_smul]
    congr 1
    simp only [torusOrderedClass_two, map_mul]
    change cohomologyRingMap (k := ZMod 2) (firstFactorHom C)
        (cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ C) (0 : Fin 2))
          (DirectSum.of famC d (cyclicGen (ZMod 2) g hg hcard2 d))) *
      cohomologyRingMap (k := ZMod 2) (firstFactorHom C)
        (cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ C) (1 : Fin 2))
          (DirectSum.of famC 0 (cyclicGen (ZMod 2) g hg hcard2 0))) =
      DirectSum.of famC d (cyclicGen (ZMod 2) g hg hcard2 d)
    rw [← AlgHom.comp_apply, ← cohomologyRingMap_comp,
      ← AlgHom.comp_apply, ← cohomologyRingMap_comp]
    have hid : (Pi.evalMonoidHom (fun _ ↦ C) (0 : Fin 2)).comp (firstFactorHom C) =
        MonoidHom.id C := MonoidHom.ext fun _ ↦ rfl
    have hc0 : cyclicGen (ZMod 2) g hg hcard2 0 =
        (H0IsoOfIsTrivial (Rep.trivial (ZMod 2) C (ZMod 2))).inv 1 :=
      cyclicGen_two_mul (ZMod 2) g hg hcard2 0
    have h1 : DirectSum.of famC 0 (cyclicGen (ZMod 2) g hg hcard2 0) = 1 := by rw [hc0]; rfl
    rw [hid, cohomologyRingMap_id, AlgHom.id_apply, h1, map_one, mul_one]

private lemma cyclicGen_ne_zero_mod_two {C : Type} [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard2 : (Nat.card C : ZMod 2) = 0) (d : ℕ) :
    cyclicGen (ZMod 2) g hg hcard2 d ≠ 0 := by
  rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m from (two_mul m).symm, cyclicGen_two_mul]
    intro h0
    have h1 := congrArg (cyclicCohomologyEvenEquiv (ZMod 2) g hg hcard2 m) h0
    rw [cyclicCohomologyEvenEquiv_gen, map_zero] at h1
    exact one_ne_zero h1
  · rw [cyclicGen_two_mul_add_one]
    intro h0
    have h1 := congrArg (cyclicCohomologyOddEquiv (ZMod 2) g hg hcard2 m) h0
    rw [cyclicCohomologyOddEquiv_gen, map_zero] at h1
    exact one_ne_zero h1

private lemma permTorusHom_eq_torusWeylHom_gl (Fq : Type) [Field Fq] (N : ℕ)
    (w : Equiv.Perm (Fin N)) :
    permTorusHom Fqˣ N w = torusWeylHom Fq N w :=
  MonoidHom.ext fun _ ↦ rfl

private lemma weyl_swap_coord_mod_two {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (g : Fqˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard2 : (Nat.card Fqˣ : ZMod 2) = 0)
    (d : ℕ) (x : groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) d)
    (a b : ℕ) (hab : a + b = d) :
    (torusKunnethEquiv (ZMod 2) g hg hcard2 2 d).symm
        (groupCohomology.map (diagonalTorusHom Fq 2)
          (𝟙 (Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2))) d x)
        ⟨![b, a], by simp [Fin.sum_univ_two, add_comm, hab]⟩ =
      (torusKunnethEquiv (ZMod 2) g hg hcard2 2 d).symm
        (groupCohomology.map (diagonalTorusHom Fq 2)
          (𝟙 (Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2))) d x)
        ⟨![a, b], by simp [Fin.sum_univ_two, hab]⟩ := by
  let eT := torusKunnethEquiv (ZMod 2) g hg hcard2 2 d
  let resX := groupCohomology.map (diagonalTorusHom Fq 2)
    (𝟙 (Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2))) d x
  let v := eT.symm resX
  have hinv : groupCohomology.map (permTorusHom Fqˣ 2 (Equiv.swap (0 : Fin 2) 1))
      (𝟙 (Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2))) d (eT v) = eT v := by
    dsimp only [v]
    rw [LinearEquiv.apply_symm_apply]
    have hw := ConcreteCategory.congr_hom
      (groupCohomology_diagonalTorusHom_weyl_invariant (ZMod 2) Fq (ZMod 2) 2 d
        (Equiv.swap (0 : Fin 2) 1)) x
    have hcg := groupCohomology.map_congr
      (A := Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2))
      (B := Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2))
      (φ := 𝟙 (Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2)))
      (ψ := 𝟙 (Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2)))
      (permTorusHom_eq_torusWeylHom_gl Fq 2 (Equiv.swap 0 1)) rfl d
    rw [hcg]; exact hw
  have hlaw := weyl_invariant_coord_law (ZMod 2) g hg hcard2 v (Equiv.swap (0 : Fin 2) 1) hinv
    ⟨![a, b], by simp [Fin.sum_univ_two, hab]⟩
  have hneg : (-1 : ZMod 2) = 1 := by decide
  rw [hneg, one_pow, one_smul] at hlaw
  have hcomp : ((![a, b] : Fin 2 → ℕ) ∘ Equiv.swap (0 : Fin 2) 1) = ![b, a] := by
    funext i; fin_cases i <;> simp
  have hsub : (⟨![b, a], by simp [Fin.sum_univ_two, add_comm, hab]⟩ : DegTuple 2 d) =
      ⟨(![a, b] : Fin 2 → ℕ) ∘ Equiv.swap (0 : Fin 2) 1,
        (Equiv.sum_comp (Equiv.swap (0 : Fin 2) 1) ![a, b]).trans
          (by simp [Fin.sum_univ_two, hab])⟩ :=
    Subtype.ext hcomp.symm
  change v ⟨![b, a], _⟩ = v ⟨![a, b], _⟩
  rw [hsub]; exact hlaw

/-! ### 2. One-Dimensional Uniqueness Criteria `W₃`/`W₄` and Unconditional `hc2` -/

/-- **One-Dimensional Uniqueness Criterion `W₃`**:
any singular class `y_sing ∈ H³(BGL_2(Fq); ZMod 2)` restricting nontrivially to `BT_2` and
trivially to `Fqˣ × {1}` yields an algebraic class `y ∈ H³(GL_2(Fq); ZMod 2)` restricting to
`u₀ t₁ + u₁ t₀` (`\label{thm:sct-mgt-he2}`). -/
theorem exists_he2_of_singular {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (g : Fqˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard2 : (Nat.card Fqˣ : ZMod 2) = 0)
    (y_sing : (TopCat.of (classifyingSpace (GL (Fin 2) Fq))).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 3)
    (hne : TopCat.singularCohomologyMap (R := ModuleCat.of (ZMod 2) (ZMod 2)) (k := ZMod 2)
      (M := ModuleCat.of (ZMod 2) (ZMod 2))
      (TopCat.ofHom (diagonalTorusHom Fq 2).classifyingSpaceMap) 3 y_sing ≠ 0)
    (hfirst : TopCat.singularCohomologyMap (R := ModuleCat.of (ZMod 2) (ZMod 2)) (k := ZMod 2)
      (M := ModuleCat.of (ZMod 2) (ZMod 2))
      (TopCat.ofHom ((diagonalTorusHom Fq 2).comp (firstFactorHom Fqˣ)).classifyingSpaceMap)
      3 y_sing = 0) :
    ∃ y : groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) 3,
      cohomologyRingMap (k := ZMod 2) (diagonalTorusHom Fq 2)
        (DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) m : Type)) 3 y) =
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 1
          (cyclicGenOne (ZMod 2) g hg hcard2)) *
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)) +
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 1
          (cyclicGenOne (ZMod 2) g hg hcard2)) *
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)) := by
  let y := singularToGroupMod2Equiv (GL (Fin 2) Fq) 3 y_sing
  refine ⟨y, ?_⟩
  let eT := torusKunnethEquiv (ZMod 2) g hg hcard2 2 3
  let resY := groupCohomology.map (diagonalTorusHom Fq 2)
    (𝟙 (Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2))) 3 y
  let v : DegTuple 2 3 → ZMod 2 := eT.symm resY
  have hres_ne : resY ≠ 0 := by
    rw [show resY = singularToGroupMod2Equiv (Fin 2 → Fqˣ) 3
      (TopCat.singularCohomologyMap (TopCat.ofHom (diagonalTorusHom Fq 2).classifyingSpaceMap) 3
        y_sing) from (singularToGroupMod2Equiv_map (diagonalTorusHom Fq 2) 3 y_sing).symm]
    exact fun h ↦ hne ((singularToGroupMod2Equiv (Fin 2 → Fqˣ) 3).injective
      (h.trans (map_zero _).symm))
  have hv_ne : v ≠ 0 := fun h ↦ hres_ne <| by
    have := congrArg eT h; dsimp only [v] at this
    rwa [LinearEquiv.apply_symm_apply, map_zero] at this
  have hfirst_alg : groupCohomology.map (firstFactorHom Fqˣ)
      (𝟙 (Rep.trivial (ZMod 2) Fqˣ (ZMod 2))) 3 resY = 0 := by
    have hcomp := groupCohomology.map_comp (diagonalTorusHom Fq 2) (firstFactorHom Fqˣ)
      (A := Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2))
      (B := Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2))
      (C := Rep.trivial (ZMod 2) Fqˣ (ZMod 2))
      (𝟙 (Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2)))
      (𝟙 (Rep.trivial (ZMod 2) Fqˣ (ZMod 2))) 3
    have hcg : groupCohomology.map (firstFactorHom Fqˣ)
          (𝟙 (Rep.trivial (ZMod 2) Fqˣ (ZMod 2))) 3 resY =
        groupCohomology.map ((diagonalTorusHom Fq 2).comp (firstFactorHom Fqˣ))
          (𝟙 (Rep.trivial (ZMod 2) Fqˣ (ZMod 2))) 3 y := by
      change (groupCohomology.map (diagonalTorusHom Fq 2)
          (𝟙 (Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2))) 3 ≫
        groupCohomology.map (firstFactorHom Fqˣ)
          (𝟙 (Rep.trivial (ZMod 2) Fqˣ (ZMod 2))) 3) y = _
      rw [← hcomp]
      exact ConcreteCategory.congr_hom (groupCohomology.map_congr rfl rfl 3) y
    rw [hcg, ← singularToGroupMod2Equiv_map, hfirst, map_zero]
  have hv30 : v ⟨![3, 0], by simp [Fin.sum_univ_two]⟩ = 0 := by
    have h := map_firstFactorHom_torusKunnethEquiv g hg hcard2 3 v
    have hev : torusKunnethEquiv (ZMod 2) g hg hcard2 2 3 v = resY :=
      LinearEquiv.apply_symm_apply eT resY
    rw [hev, hfirst_alg] at h
    rcases smul_eq_zero.mp h.symm with h0 | hgen
    · exact h0
    · exact absurd hgen (cyclicGen_ne_zero_mod_two g hg hcard2 3)
  have hv03 : v ⟨![0, 3], by simp [Fin.sum_univ_two]⟩ = 0 :=
    (weyl_swap_coord_mod_two g hg hcard2 3 y 3 0 rfl).trans hv30
  have hv21_eq : v ⟨![2, 1], by simp [Fin.sum_univ_two]⟩ =
      v ⟨![1, 2], by simp [Fin.sum_univ_two]⟩ :=
    weyl_swap_coord_mod_two g hg hcard2 3 y 1 2 rfl
  let α12 : DegTuple 2 3 := ⟨![1, 2], by simp [Fin.sum_univ_two]⟩
  let α21 : DegTuple 2 3 := ⟨![2, 1], by simp [Fin.sum_univ_two]⟩
  have hval_cases : ∀ α : DegTuple 2 3,
      α = ⟨![3, 0], by simp [Fin.sum_univ_two]⟩ ∨ α = α21 ∨ α = α12 ∨
      α = ⟨![0, 3], by simp [Fin.sum_univ_two]⟩ := by
    intro ⟨a, ha⟩; rw [Fin.sum_univ_two] at ha
    have ha0 : a 0 = 0 ∨ a 0 = 1 ∨ a 0 = 2 ∨ a 0 = 3 := by omega
    rcases ha0 with h0 | h0 | h0 | h0
    · right; right; right; apply Subtype.ext; funext i
      fin_cases i
      · exact h0
      · change a 1 = 3; omega
    · right; right; left; apply Subtype.ext; funext i
      fin_cases i
      · exact h0
      · change a 1 = 2; omega
    · right; left; apply Subtype.ext; funext i
      fin_cases i
      · exact h0
      · change a 1 = 1; omega
    · left; apply Subtype.ext; funext i
      fin_cases i
      · exact h0
      · change a 1 = 0; omega
  have hv12_ne : v α12 ≠ 0 := by
    intro h0; apply hv_ne; funext α
    rcases hval_cases α with rfl | rfl | rfl | rfl
    · exact hv30
    · exact hv21_eq.trans h0
    · exact h0
    · exact hv03
  have hv12 : v α12 = 1 := by
    have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    exact (hcases (v α12)).resolve_left hv12_ne
  have hv21 : v α21 = 1 := hv21_eq.trans hv12
  rw [cohomologyRingMap_of]
  let famT := fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2)) m : Type)
  change DirectSum.of famT 3 resY = _
  rw [show resY = eT v from (LinearEquiv.apply_symm_apply eT resY).symm, of_torusKunnethEquiv]
  have hsum : ∑ α : DegTuple 2 3, v α • torusOrderedClass (ZMod 2) g hg hcard2 2 α.1 =
      torusOrderedClass (ZMod 2) g hg hcard2 2 α12.1 +
      torusOrderedClass (ZMod 2) g hg hcard2 2 α21.1 := by
    have hne12 : α12 ≠ α21 := fun h ↦ by
      have := congrFun (congrArg Subtype.val h) 0; simp [α12, α21] at this
    rw [← Finset.sum_subset (s₁ := {α12, α21}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne12, hv12, hv21, one_smul, one_smul]
    · intro α _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rcases hval_cases α with rfl | rfl | rfl | rfl
      · rw [hv30, zero_smul]
      · exact absurd rfl hnot.2
      · exact absurd rfl hnot.1
      · rw [hv03, zero_smul]
  rw [hsum]
  have hc1 : cyclicGen (ZMod 2) g hg hcard2 1 = cyclicGenOne (ZMod 2) g hg hcard2 :=
    cyclicGen_two_mul_add_one (ZMod 2) g hg hcard2 0
  have hc2 : cyclicGen (ZMod 2) g hg hcard2 2 = cyclicGenTwo (ZMod 2) g hg :=
    cyclicGen_two_mul (ZMod 2) g hg hcard2 1
  simp only [torusOrderedClass_two]
  let famF := fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)
  change cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
      (DirectSum.of famF 1 (cyclicGen (ZMod 2) g hg hcard2 1)) *
    cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2))
      (DirectSum.of famF 2 (cyclicGen (ZMod 2) g hg hcard2 2)) +
    cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
      (DirectSum.of famF 2 (cyclicGen (ZMod 2) g hg hcard2 2)) *
    cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2))
      (DirectSum.of famF 1 (cyclicGen (ZMod 2) g hg hcard2 1)) = _
  rw [hc1, hc2, cohomologyRing_mul_comm_mod_two
    (cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
      (DirectSum.of famF 2 (cyclicGenTwo (ZMod 2) g hg)))]

/-- **One-Dimensional Uniqueness Criterion `W₄`**:
any integral singular class `z_sing ∈ H⁴(BGL_2(Fq); ℤ)` whose mod-`2` reduction restricts
nontrivially to `BT_2` and trivially to `Fqˣ × {1}` yields an algebraic class
`z ∈ H⁴(GL_2(Fq); ZMod 2)` restricting to `t₀ t₁` (`\label{thm:sct-mgt-hc2}`). -/
theorem exists_hc2_of_singular_int {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (g : Fqˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard2 : (Nat.card Fqˣ : ZMod 2) = 0)
    (z_sing : (TopCat.of (classifyingSpace (GL (Fin 2) Fq))).singularCohomology mZ ℤ mZ 4)
    (hne : singularCohomologyIntToRing (TopCat.of (classifyingSpace (Fin 2 → Fqˣ))) (ZMod 2) 4
      (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (diagonalTorusHom Fq 2).classifyingSpaceMap) 4 z_sing) ≠ 0)
    (hfirst : singularCohomologyIntToRing (TopCat.of (classifyingSpace Fqˣ)) (ZMod 2) 4
      (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom ((diagonalTorusHom Fq 2).comp (firstFactorHom Fqˣ)).classifyingSpaceMap)
        4 z_sing) = 0) :
    ∃ z : groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) 4,
      cohomologyRingMap (k := ZMod 2) (diagonalTorusHom Fq 2)
        (DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) m : Type)) 4 z) =
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)) *
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)) := by
  let z_int : groupCohomology (Rep.trivial ℤ (GL (Fin 2) Fq) ℤ) 4 :=
    (classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ (GL (Fin 2) Fq) ℤ 4).hom z_sing
  let z : groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) 4 :=
    cohomologyCoeffMap (Int.castRingHom (ZMod 2)) (GL (Fin 2) Fq) 4 z_int
  refine ⟨z, ?_⟩
  let eT := torusKunnethEquiv (ZMod 2) g hg hcard2 2 4
  let resZ := groupCohomology.map (diagonalTorusHom Fq 2)
    (𝟙 (Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2))) 4 z
  let v : DegTuple 2 4 → ZMod 2 := eT.symm resZ
  have hres_eq_red : resZ = cohomologyCoeffMap (Int.castRingHom (ZMod 2)) (Fin 2 → Fqˣ) 4
      (groupCohomology.map (diagonalTorusHom Fq 2)
        (𝟙 (Rep.trivial ℤ (Fin 2 → Fqˣ) ℤ)) 4 z_int) :=
    (cohomologyCoeffMap_map (Int.castRingHom (ZMod 2)) (GL (Fin 2) Fq)
      (diagonalTorusHom Fq 2) 4 z_int).symm
  have hres_sing : resZ = singularToGroupMod2Equiv (Fin 2 → Fqˣ) 4
      (singularCohomologyIntToRing (TopCat.of (classifyingSpace (Fin 2 → Fqˣ))) (ZMod 2) 4
        (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
          (TopCat.ofHom (diagonalTorusHom Fq 2).classifyingSpaceMap) 4 z_sing)) := by
    rw [singularToGroupMod2Equiv_intToRing, hres_eq_red]
    congr 1
    exact (ConcreteCategory.congr_hom
      (MonoidHom.classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality
        (diagonalTorusHom Fq 2) ℤ ℤ 4) z_sing).symm
  have hres_ne : resZ ≠ 0 := by
    rw [hres_sing]
    exact fun h ↦ hne ((singularToGroupMod2Equiv (Fin 2 → Fqˣ) 4).injective
      (h.trans (map_zero _).symm))
  have hv_ne : v ≠ 0 := fun h ↦ hres_ne <| by
    have := congrArg eT h; dsimp only [v] at this
    rwa [LinearEquiv.apply_symm_apply, map_zero] at this
  have hfirst_alg : groupCohomology.map (firstFactorHom Fqˣ)
      (𝟙 (Rep.trivial (ZMod 2) Fqˣ (ZMod 2))) 4 resZ = 0 := by
    have hcomp := groupCohomology.map_comp (diagonalTorusHom Fq 2) (firstFactorHom Fqˣ)
      (A := Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2))
      (B := Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2))
      (C := Rep.trivial (ZMod 2) Fqˣ (ZMod 2))
      (𝟙 (Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2)))
      (𝟙 (Rep.trivial (ZMod 2) Fqˣ (ZMod 2))) 4
    have hcg : groupCohomology.map (firstFactorHom Fqˣ)
          (𝟙 (Rep.trivial (ZMod 2) Fqˣ (ZMod 2))) 4 resZ =
        groupCohomology.map ((diagonalTorusHom Fq 2).comp (firstFactorHom Fqˣ))
          (𝟙 (Rep.trivial (ZMod 2) Fqˣ (ZMod 2))) 4 z := by
      change (groupCohomology.map (diagonalTorusHom Fq 2)
          (𝟙 (Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2))) 4 ≫
        groupCohomology.map (firstFactorHom Fqˣ)
          (𝟙 (Rep.trivial (ZMod 2) Fqˣ (ZMod 2))) 4) z = _
      rw [← hcomp]
      exact ConcreteCategory.congr_hom (groupCohomology.map_congr rfl rfl 4) z
    rw [hcg, ← cohomologyCoeffMap_map]
    have hnat := ConcreteCategory.congr_hom
      (MonoidHom.classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality
        ((diagonalTorusHom Fq 2).comp (firstFactorHom Fqˣ)) ℤ ℤ 4) z_sing
    change cohomologyCoeffMap (Int.castRingHom (ZMod 2)) Fqˣ 4
      (((classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ (GL (Fin 2) Fq) ℤ 4).hom ≫
        groupCohomology.map ((diagonalTorusHom Fq 2).comp (firstFactorHom Fqˣ))
          (𝟙 (Rep.trivial ℤ Fqˣ ℤ)) 4) z_sing) = 0
    rw [← hnat]
    change cohomologyCoeffMap (Int.castRingHom (ZMod 2)) Fqˣ 4
      ((classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ Fqˣ ℤ 4).hom
        (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
          (TopCat.ofHom ((diagonalTorusHom Fq 2).comp (firstFactorHom Fqˣ)).classifyingSpaceMap)
          4 z_sing)) = 0
    rw [← singularToGroupMod2Equiv_intToRing, hfirst, map_zero]
  have hv40 : v ⟨![4, 0], by simp [Fin.sum_univ_two]⟩ = 0 := by
    have h := map_firstFactorHom_torusKunnethEquiv g hg hcard2 4 v
    have hev : torusKunnethEquiv (ZMod 2) g hg hcard2 2 4 v = resZ :=
      LinearEquiv.apply_symm_apply eT resZ
    rw [hev, hfirst_alg] at h
    rcases smul_eq_zero.mp h.symm with h0 | hgen
    · exact h0
    · exact absurd hgen (cyclicGen_ne_zero_mod_two g hg hcard2 4)
  have hv04 : v ⟨![0, 4], by simp [Fin.sum_univ_two]⟩ = 0 :=
    (weyl_swap_coord_mod_two g hg hcard2 4 z 4 0 rfl).trans hv40
  have hodd : v ⟨![3, 1], by simp [Fin.sum_univ_two]⟩ = 0 ∧
      v ⟨![1, 3], by simp [Fin.sum_univ_two]⟩ = 0 := by
    change eT.symm resZ _ = 0 ∧ eT.symm resZ _ = 0
    rw [hres_eq_red]
    exact torusKunnethEquiv_symm_cohomologyCoeffMap_odd_eq_zero g hg hcard2 _
  let α22 : DegTuple 2 4 := ⟨![2, 2], by simp [Fin.sum_univ_two]⟩
  have hval_cases : ∀ α : DegTuple 2 4,
      α = ⟨![4, 0], by simp [Fin.sum_univ_two]⟩ ∨ α = ⟨![3, 1], by simp [Fin.sum_univ_two]⟩ ∨
      α = α22 ∨ α = ⟨![1, 3], by simp [Fin.sum_univ_two]⟩ ∨
      α = ⟨![0, 4], by simp [Fin.sum_univ_two]⟩ := by
    intro ⟨a, ha⟩; rw [Fin.sum_univ_two] at ha
    have ha0 : a 0 = 0 ∨ a 0 = 1 ∨ a 0 = 2 ∨ a 0 = 3 ∨ a 0 = 4 := by omega
    rcases ha0 with h0 | h0 | h0 | h0 | h0
    · right; right; right; right; apply Subtype.ext; funext i
      fin_cases i
      · exact h0
      · change a 1 = 4; omega
    · right; right; right; left; apply Subtype.ext; funext i
      fin_cases i
      · exact h0
      · change a 1 = 3; omega
    · right; right; left; apply Subtype.ext; funext i
      fin_cases i
      · exact h0
      · change a 1 = 2; omega
    · right; left; apply Subtype.ext; funext i
      fin_cases i
      · exact h0
      · change a 1 = 1; omega
    · left; apply Subtype.ext; funext i
      fin_cases i
      · exact h0
      · change a 1 = 0; omega
  have hv22_ne : v α22 ≠ 0 := by
    intro h0; apply hv_ne; funext α
    rcases hval_cases α with rfl | rfl | rfl | rfl | rfl
    · exact hv40
    · exact hodd.1
    · exact h0
    · exact hodd.2
    · exact hv04
  have hv22 : v α22 = 1 := by
    have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    exact (hcases (v α22)).resolve_left hv22_ne
  rw [cohomologyRingMap_of]
  let famT := fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2)) m : Type)
  change DirectSum.of famT 4 resZ = _
  rw [show resZ = eT v from (LinearEquiv.apply_symm_apply eT resZ).symm, of_torusKunnethEquiv]
  rw [Finset.sum_eq_single α22]
  · rw [hv22, one_smul]
    have hc2 : cyclicGen (ZMod 2) g hg hcard2 2 = cyclicGenTwo (ZMod 2) g hg :=
      cyclicGen_two_mul (ZMod 2) g hg hcard2 1
    simp only [torusOrderedClass_two]
    let famF := fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)
    change cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
        (DirectSum.of famF 2 (cyclicGen (ZMod 2) g hg hcard2 2)) *
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2))
        (DirectSum.of famF 2 (cyclicGen (ZMod 2) g hg hcard2 2)) = _
    rw [hc2]
  · intro α _ hne
    rcases hval_cases α with rfl | rfl | rfl | rfl | rfl
    · rw [hv40, zero_smul]
    · rw [hodd.1, zero_smul]
    · exact absurd rfl hne
    · rw [hodd.2, zero_smul]
    · rw [hv04, zero_smul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **Unconditional Degree-`4` `GL_2(𝔽_q)` Mod-`2` Class (`hc2`)**:
for every odd finite field `Fq`, there exists `z ∈ H⁴(GL_2(Fq); ZMod 2)` restricting along
`diagonalTorusHom Fq 2` to `t₀ t₁` (`\label{thm:sct-mgt-hc2-uncond}`). -/
theorem exists_hc2_unconditional (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hodd : Odd (Fintype.card Fq)) (g : Fqˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hcard2 : (Nat.card Fqˣ : ZMod 2) = 0) :
    ∃ z : groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) 4,
      cohomologyRingMap (k := ZMod 2) (diagonalTorusHom Fq 2)
        (DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) m : Type)) 4 z) =
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)) *
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)) := by
  obtain ⟨rPos, rNeg, ρPos, ρNeg, hdiff⟩ := exists_brauerUnitaryPair Fq 2
  have hM : 1 ≤ 6 := by omega
  let fStage := virtualStageToComplexBU ρPos ρNeg hM
  let zStage : (TopCat.of (ClassifyingStage (GL (Fin 2) Fq) 6)).singularCohomology mZ ℤ mZ 4 :=
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ) (TopCat.ofHom fStage) 4
      (buChernClass 2)
  have hBijGL := bijective_singularCohomologyMap_classifyingStageIncl (GL (Fin 2) Fq) ℤ ℤ
    (M := 6) (q := 4) (by omega)
  obtain ⟨z_sing, hz_sing⟩ := hBijGL.2 zStage
  have hBijT := bijective_singularCohomologyMap_classifyingStageIncl (Fin 2 → Fqˣ) ℤ ℤ
    (M := 6) (q := 4) (by omega)
  have hresT : TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (TopCat.ofHom (diagonalTorusHom Fq 2).classifyingSpaceMap) 4 z_sing =
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (TopCat.ofHom (classifyingMapOfUnitary (unitaryDiagTorus (brauerCircleChar Fq) 2))) 4
      (buChernClass 2) := by
    apply hBijT.1
    change TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (TopCat.ofHom (classifyingStageIncl (Fin 2 → Fqˣ) 6)) 4 _ =
      TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (TopCat.ofHom (classifyingStageIncl (Fin 2 → Fqˣ) 6)) 4 _
    rw [← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp,
      ← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp]
    have hsq : TopCat.ofHom (classifyingStageIncl (Fin 2 → Fqˣ) 6) ≫
        TopCat.ofHom (diagonalTorusHom Fq 2).classifyingSpaceMap =
      TopCat.ofHom (classifyingStageMap (diagonalTorusHom Fq 2) 6) ≫
        TopCat.ofHom (classifyingStageIncl (GL (Fin 2) Fq) 6) :=
      TopCat.ext fun b ↦ (congrFun (congrArg DFunLike.coe
        (classifyingStageIncl_comp_map (diagonalTorusHom Fq 2) 6)) b).symm
    rw [hsq, TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply]
    have hz_eq : TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (classifyingStageIncl (GL (Fin 2) Fq) 6)) 4 z_sing = zStage := hz_sing
    rw [hz_eq]
    change TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (TopCat.ofHom (classifyingStageMap (diagonalTorusHom Fq 2) 6)) 4
      (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom fStage) 4 (buChernClass 2)) = _
    rw [← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp,
      unitaryDiagTorus_brauerCircleChar]
    have hhom := homotopic_virtualStage_torus Fq 2 hM ρPos ρNeg hdiff.2
    obtain ⟨H⟩ := hhom
    exact ConcreteCategory.congr_hom
      (TopCat.Homotopy.congr_singularCohomologyMap (H := H) mZ ℤ mZ 4) (buChernClass 2)
  have h2dvd : 2 ∣ Nat.card Fqˣ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
    obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
  have hlr : (λ_ mZ).hom = (ρ_ mZ).hom := MonoidalCategory.unitors_equal
  refine exists_hc2_of_singular_int g hg hcard2 z_sing ?_ ?_
  · rw [hresT]
    intro h0
    obtain ⟨u, hu⟩ := exists_cyclicSingOne_ne_zero (C := Fqˣ) (ℓ := 2) h2dvd
    let α : DegTuple 2 4 := ⟨![2, 2], by simp [Fin.sum_univ_two]⟩
    have hcup := singularCohomologyMap_unitaryDiagTorus_two_buChernClass_two (brauerCircleChar Fq)
    have hcup_red := congrArg
      (singularCohomologyIntToRing (TopCat.of (classifyingSpace (Fin 2 → Fqˣ))) (ZMod 2) 4) hcup
    rw [h0, hlr, singularCohomologyIntToRing_cup, singularCohomologyIntToRing_torusSingTInt,
      singularCohomologyIntToRing_torusSingTInt] at hcup_red
    have hlr2 : (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom =
        (ρ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom := MonoidalCategory.unitors_equal
    have hring : torusSingRingMonomial (brauerCircleChar Fq) (ZMod 2) u 2 α.1 =
        DirectSum.of (fun m ↦ ((TopCat.of (classifyingSpace (Fin 2 → Fqˣ))).singularCohomology
          (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) m : Type)) 4
          ((TopCat.of (classifyingSpace (Fin 2 → Fqˣ))).singularCup (ZMod 2)
            (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (ρ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
            2 2 4 rfl (torusSingT (brauerCircleChar Fq) (ZMod 2) 2 0)
            (torusSingT (brauerCircleChar Fq) (ZMod 2) 2 1)) := by
      have hα0 : α.1 0 = 2 := rfl
      have hα1 : α.1 1 = 2 := rfl
      rw [torusSingRingMonomial_two, hα0, hα1, cyclicSingGen_two,
        TopCat.singularCohomologyRingMap_of, TopCat.singularCohomologyRingMap_of,
        ← torusSingT_eq_pullback, ← torusSingT_eq_pullback, ← hlr2]
      exact TopCat.singularCohomologyRing_of_mul_of
        (TopCat.of (classifyingSpace (Fin 2 → Fqˣ))) (ZMod 2) 2 2
        (torusSingT (brauerCircleChar Fq) (ZMod 2) 2 0)
        (torusSingT (brauerCircleChar Fq) (ZMod 2) 2 1)
    have hmon : torusSingMonomial (brauerCircleChar Fq) (ZMod 2) u α = 0 := by
      rw [torusSingMonomial_eq_apply, hring, DirectSum.of_eq_same]
      exact hcup_red.symm
    exact torusSingMonomial_ne_zero (brauerCircleChar Fq) (injective_brauerCircleChar Fq)
      h2dvd hu α hmon
  · have hfac : TopCat.ofHom
        ((diagonalTorusHom Fq 2).comp (firstFactorHom Fqˣ)).classifyingSpaceMap =
      TopCat.ofHom (firstFactorHom Fqˣ).classifyingSpaceMap ≫
        TopCat.ofHom (diagonalTorusHom Fq 2).classifyingSpaceMap :=
      TopCat.ext fun x ↦ by
        change ((diagonalTorusHom Fq 2).comp (firstFactorHom Fqˣ)).classifyingSpaceMap x =
          (diagonalTorusHom Fq 2).classifyingSpaceMap ((firstFactorHom Fqˣ).classifyingSpaceMap x)
        rw [MonoidHom.classifyingSpaceMap_comp, ContinuousMap.comp_apply]
    rw [hfac, TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply, hresT,
      singularCohomologyMap_unitaryDiagTorus_two_buChernClass_two,
      ← TopCat.singularCup_naturality]
    have htriv : TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (firstFactorHom Fqˣ).classifyingSpaceMap) 2
        (torusSingTInt (brauerCircleChar Fq) 2 1) = 0 := by
      rw [torusSingTInt_eq_pullback, ← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp]
      have h1 : TopCat.ofHom (firstFactorHom Fqˣ).classifyingSpaceMap ≫
          TopCat.ofHom (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2)).classifyingSpaceMap =
          TopCat.ofHom (1 : Fqˣ →* Fqˣ).classifyingSpaceMap := TopCat.ext fun x ↦ by
        change (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2)).classifyingSpaceMap
            ((firstFactorHom Fqˣ).classifyingSpaceMap x) = (1 : Fqˣ →* Fqˣ).classifyingSpaceMap x
        rw [← ContinuousMap.comp_apply, ← MonoidHom.classifyingSpaceMap_comp]; rfl
      rw [h1]
      apply (classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ Fqˣ ℤ 2).toLinearEquiv.injective
      rw [map_zero]
      have hnat := ConcreteCategory.congr_hom
        (MonoidHom.classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality
          (1 : Fqˣ →* Fqˣ) ℤ ℤ 2) (CyclicChernGysin.cyclicLineChern (brauerCircleChar Fq))
      exact hnat.trans (map_trivial_hom_eq_zero 2 (by omega) _)
    rw [htriv, map_zero, map_zero]

end ModTwoUniqueness

/-! ### 3. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `GlTwoTransfer`:
unconditional existence of the degree-`4` `GL_2(𝔽_3)` mod-`2` class restricting to `t₀ t₁`
(`\label{prop:sct-mgt-ground}`). -/
theorem ground_and_sharpness_modTwoGlTransfer :
    ∃ (g : (ZMod 3)ˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g)
      (z : groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) (ZMod 3)) (ZMod 2)) 4),
      cohomologyRingMap (k := ZMod 2) (diagonalTorusHom (ZMod 3) 2)
        (DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (GL (Fin 2) (ZMod 3)) (ZMod 2)) m : Type)) 4 z) =
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ (ZMod 3)ˣ) (0 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) (ZMod 3)ˣ (ZMod 2)) m : Type))
          2 (cyclicGenTwo (ZMod 2) g hg)) *
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ (ZMod 3)ˣ) (1 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) (ZMod 3)ˣ (ZMod 2)) m : Type))
          2 (cyclicGenTwo (ZMod 2) g hg)) := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod 3)ˣ)
  have hodd : Odd (Fintype.card (ZMod 3)) := ⟨1, by simp⟩
  have hcard2 : (Nat.card (ZMod 3)ˣ : ZMod 2) = 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]; decide
  obtain ⟨z, hz⟩ := exists_hc2_unconditional (ZMod 3) hodd g hg hcard2
  exact ⟨g, hg, z, hz⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.GlTwoTransfer
