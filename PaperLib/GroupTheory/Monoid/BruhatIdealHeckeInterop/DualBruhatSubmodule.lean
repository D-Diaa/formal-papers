/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Building.ZeroHecke
public import PaperLib.GroupTheory.Coxeter.BruhatCover
public import PaperLib.GroupTheory.Coxeter.BruhatIdeal
public import TauCeti.GroupTheory.Coxeter.Hecke.Matrix

import PaperLib.GroupTheory.Perm.Bruhat

/-!
# Bruhat Order Ideals, Longest-Element Duality, and `0`-Hecke Submodule Bridges

This module bridges Bruhat order ideals, longest-element Bruhat duality, and covering relations
(`PaperLib.CoxeterSystem.IsBruhatIdeal`, `PaperLib.CoxeterSystem.longestDual`,
`PaperLib.CoxeterSystem.dualBruhatIdeal`, `CoxeterSystem.BruhatCovBy`) with the `q = 0` Demazure /
`0`-Hecke specialization (`CoxeterSystem.demazureLeftStep`, `CoxeterSystem.demazureRightStep`,
`CoxeterSystem.demazureMul`, `CoxeterSystem.demazureProd`, `CoxeterSystem.heckeLeftMatrix`)
directly on `W →₀ R` and its `0`-Hecke operator subalgebras under standard Lean axioms.

## Main declarations

1. **`0`-Hecke specialization on `W →₀ R`**: `heckeZeroLeftPi`, `heckeZeroRightPi`,
   `heckeZeroLeftBar`, `heckeZeroLeftOp`, `heckeZeroRightOp`, `heckeLeftMatrix_zero_mul_self`,
   `heckeRightMatrix_zero_mul_self`, `commute_heckeZeroLeftPi_heckeZeroRightPi`,
   `commute_heckeZeroLeftSubalgebra_heckeZeroRightSubalgebra`, braid relations, and
   `heckeZero_monoid_idempotent_law`.
2. **Bruhat upper sets & longest-element duality**: `IsBruhatUpperSet`, `principalBruhatUpperSet`,
   `isBruhatUpperSet_compl_iff`, `isBruhatIdeal_compl_iff`, `longestDualEquiv`,
   `longestDualOrderIso`, `longestDual_bruhatAntiIso_cover`, and `w₀ • Θ` left-translation
   theorems.
3. **`0`-Hecke submodule & subalgebra stability**: `heckeZeroUpperSubmodule`,
   `heckeZeroLeftOp_mem_heckeZeroUpperSubmodule`, `heckeZeroRightOp_mem_heckeZeroUpperSubmodule`,
   `heckeZeroLeftSubalgebra_mem_heckeZeroUpperSubmodule`,
   `heckeZeroRightSubalgebra_mem_heckeZeroUpperSubmodule`, `bruhatUpperSet_heckeZeroInvariant`,
   and `bruhatUpperSet_heckeZeroSubalgebraInvariant`.
4. **Dual quotient filtration isomorphisms**: `heckeZeroUpperQuotientEquivFinsupp`,
   `heckeZeroCoidealQuotientEquivFinsupp`, `heckeZeroDualSubmoduleEquivFinsupp`,
   `heckeZeroDualSubmoduleEquivQuotient`, `heckeZeroQuotientLeftHom`, `heckeZeroQuotientRightHom`,
   `heckeZeroCoidealFactor`, `heckeZeroFiltrationStepEquivDualStep`,
   `heckeZeroDualStepEquivKerFactor`, and balanced-ideal theorems.
-/

public section

namespace PaperLib.GroupTheory.CoxeterHeckeBruhatInterop

open PaperLib.CoxeterSystem
open scoped Pointwise

/-! ### Section 1: The `q = 0` Demazure / `0`-Hecke Specialization & Idempotent Laws -/

section ZeroHeckeSpecialization

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The left `0`-Hecke Demazure operator `πᵢ` on `W →₀ R`, induced by `cs.demazureLeftStep i`. -/
noncomputable def heckeZeroLeftPi (R : Type*) [CommSemiring R] (i : B) : Module.End R (W →₀ R) :=
  Finsupp.lmapDomain R R (cs.demazureLeftStep i)

/-- Definitional unfolding of `heckeZeroLeftPi cs R i`. -/
theorem heckeZeroLeftPi_def (R : Type*) [CommSemiring R] (i : B) :
    heckeZeroLeftPi cs R i = Finsupp.lmapDomain R R (cs.demazureLeftStep i) := by rfl

/-- Evaluation of `heckeZeroLeftPi cs R i` on a basis vector `Finsupp.single w r`. -/
theorem heckeZeroLeftPi_single {R : Type*} [CommSemiring R] (i : B) (w : W) (r : R) :
    heckeZeroLeftPi cs R i (Finsupp.single w r) = Finsupp.single (cs.demazureLeftStep i w) r := by
  rw [heckeZeroLeftPi_def, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Action of `heckeZeroLeftPi cs R i` on `Finsupp.single w r` at a left descent. -/
@[simp]
theorem heckeZeroLeftPi_single_of_isLeftDescent {R : Type*} [CommSemiring R] {i : B} {w : W}
    (h : cs.IsLeftDescent w i) (r : R) :
    heckeZeroLeftPi cs R i (Finsupp.single w r) = Finsupp.single w r := by
  rw [heckeZeroLeftPi_single, cs.demazureLeftStep_of_isLeftDescent h]

/-- Action of `heckeZeroLeftPi cs R i` on `Finsupp.single w r` at a left ascent. -/
@[simp]
theorem heckeZeroLeftPi_single_of_not_isLeftDescent {R : Type*} [CommSemiring R] {i : B} {w : W}
    (h : ¬ cs.IsLeftDescent w i) (r : R) :
    heckeZeroLeftPi cs R i (Finsupp.single w r) = Finsupp.single (cs.simple i * w) r := by
  rw [heckeZeroLeftPi_single, cs.demazureLeftStep_of_not_isLeftDescent h]

/-- The right `0`-Hecke Demazure operator `πᵢᴿ` on `W →₀ R`. -/
noncomputable def heckeZeroRightPi (R : Type*) [CommSemiring R] (i : B) : Module.End R (W →₀ R) :=
  Finsupp.lmapDomain R R (fun w ↦ cs.demazureRightStep w i)

/-- Definitional unfolding of `heckeZeroRightPi cs R i`. -/
theorem heckeZeroRightPi_def (R : Type*) [CommSemiring R] (i : B) :
    heckeZeroRightPi cs R i = Finsupp.lmapDomain R R (fun w ↦ cs.demazureRightStep w i) := by rfl

/-- Evaluation of `heckeZeroRightPi cs R i` on a basis vector `Finsupp.single w r`. -/
theorem heckeZeroRightPi_single {R : Type*} [CommSemiring R] (i : B) (w : W) (r : R) :
    heckeZeroRightPi cs R i (Finsupp.single w r) =
      Finsupp.single (cs.demazureRightStep w i) r := by
  rw [heckeZeroRightPi_def, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Action of `heckeZeroRightPi cs R i` on `Finsupp.single w r` at a right descent. -/
@[simp]
theorem heckeZeroRightPi_single_of_isRightDescent {R : Type*} [CommSemiring R] {i : B} {w : W}
    (h : cs.IsRightDescent w i) (r : R) :
    heckeZeroRightPi cs R i (Finsupp.single w r) = Finsupp.single w r := by
  rw [heckeZeroRightPi_single, cs.demazureRightStep_of_isRightDescent h]

/-- Action of `heckeZeroRightPi cs R i` on `Finsupp.single w r` at a right ascent. -/
@[simp]
theorem heckeZeroRightPi_single_of_not_isRightDescent {R : Type*} [CommSemiring R] {i : B}
    {w : W} (h : ¬ cs.IsRightDescent w i) (r : R) :
    heckeZeroRightPi cs R i (Finsupp.single w r) = Finsupp.single (w * cs.simple i) r := by
  rw [heckeZeroRightPi_single, cs.demazureRightStep_of_not_isRightDescent h]

/-- The signed `q = 0` Iwahori–Hecke left operator `Tᵢ` on `W →₀ R`. -/
noncomputable def heckeZeroLeftBar (R : Type*) [CommRing R] (i : B) : Module.End R (W →₀ R) :=
  Finsupp.linearCombination R fun w ↦
    have := Classical.propDecidable (cs.IsLeftDescent w i)
    if cs.IsLeftDescent w i then -Finsupp.single w (1 : R)
    else Finsupp.single (cs.simple i * w) (1 : R)

/-- Definitional unfolding of `heckeZeroLeftBar cs R i`. -/
theorem heckeZeroLeftBar_def (R : Type*) [CommRing R] (i : B) :
    heckeZeroLeftBar cs R i =
      Finsupp.linearCombination R fun w ↦
        have := Classical.propDecidable (cs.IsLeftDescent w i)
        if cs.IsLeftDescent w i then -Finsupp.single w (1 : R)
        else Finsupp.single (cs.simple i * w) (1 : R) := by rfl

/-- Action of `heckeZeroLeftBar cs R i` on `Finsupp.single w r` at a left descent. -/
@[simp]
theorem heckeZeroLeftBar_single_of_isLeftDescent {R : Type*} [CommRing R] {i : B} {w : W}
    (h : cs.IsLeftDescent w i) (r : R) :
    heckeZeroLeftBar cs R i (Finsupp.single w r) = -Finsupp.single w r := by
  classical
  rw [heckeZeroLeftBar_def, Finsupp.linearCombination_single,
    ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim), smul_neg, Finsupp.smul_single, smul_eq_mul,
    mul_one]

/-- Action of `heckeZeroLeftBar cs R i` on `Finsupp.single w r` at a left ascent. -/
@[simp]
theorem heckeZeroLeftBar_single_of_not_isLeftDescent {R : Type*} [CommRing R] {i : B} {w : W}
    (h : ¬ cs.IsLeftDescent w i) (r : R) :
    heckeZeroLeftBar cs R i (Finsupp.single w r) = Finsupp.single (cs.simple i * w) r := by
  classical
  rw [heckeZeroLeftBar_def, Finsupp.linearCombination_single,
    ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim), Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Idempotent law for the left Demazure operator: `πᵢ * πᵢ = πᵢ`. -/
@[simp]
theorem heckeZeroLeftPi_mul_self (R : Type*) [CommSemiring R] (i : B) :
    heckeZeroLeftPi cs R i * heckeZeroLeftPi cs R i = heckeZeroLeftPi cs R i :=
  Finsupp.lhom_ext fun _ _ ↦ by
    simp only [mul_apply_eq_comp, heckeZeroLeftPi_single, cs.demazureLeftStep_idem]

/-- Idempotent law for the right Demazure operator: `πᵢᴿ * πᵢᴿ = πᵢᴿ`. -/
@[simp]
theorem heckeZeroRightPi_mul_self (R : Type*) [CommSemiring R] (i : B) :
    heckeZeroRightPi cs R i * heckeZeroRightPi cs R i = heckeZeroRightPi cs R i :=
  Finsupp.lhom_ext fun _ _ ↦ by
    simp only [mul_apply_eq_comp, heckeZeroRightPi_single, cs.demazureRightStep_idem]

/-- Quadratic `q = 0` relation for the signed operator: `Tᵢ * Tᵢ = -Tᵢ`. -/
@[simp]
theorem heckeZeroLeftBar_mul_self (R : Type*) [CommRing R] (i : B) :
    heckeZeroLeftBar cs R i * heckeZeroLeftBar cs R i = -heckeZeroLeftBar cs R i := by
  refine Finsupp.lhom_ext fun w r ↦ ?_; simp only [mul_apply_eq_comp, LinearMap.neg_apply]
  by_cases h : cs.IsLeftDescent w i
  · rw [heckeZeroLeftBar_single_of_isLeftDescent cs h, map_neg,
      heckeZeroLeftBar_single_of_isLeftDescent cs h]
  · have hd : cs.IsLeftDescent (cs.simple i * w) i := by
      rwa [cs.isLeftDescent_iff_not_isLeftDescent_mul, cs.simple_mul_simple_cancel_left]
    rw [heckeZeroLeftBar_single_of_not_isLeftDescent cs h,
      heckeZeroLeftBar_single_of_isLeftDescent cs hd]

/-- At `s = 0`, the normalized left Hecke matrix satisfies `M_i(0)² = -M_i(0)`. -/
theorem heckeLeftMatrix_zero_mul_self [Fintype W] (R : Type*) [CommRing R] (i : B) :
    cs.heckeLeftMatrix (0 : R) i * cs.heckeLeftMatrix 0 i = -cs.heckeLeftMatrix 0 i := by
  classical
  simpa using cs.heckeLeftMatrix_mul_self (s := (0 : R)) i

/-- At `s = 0`, the normalized right Hecke matrix satisfies `M_iᴿ(0)² = -M_iᴿ(0)`. -/
theorem heckeRightMatrix_zero_mul_self [Fintype W] (R : Type*) [CommRing R] (i : B) :
    cs.heckeRightMatrix (0 : R) i * cs.heckeRightMatrix 0 i = -cs.heckeRightMatrix 0 i := by
  classical
  simpa using cs.heckeRightMatrix_mul_self (s := (0 : R)) i

/-- Left and right `0`-Hecke Demazure operators commute: `πᵢ * πⱼᴿ = πⱼᴿ * πᵢ`. -/
theorem commute_heckeZeroLeftPi_heckeZeroRightPi (R : Type*) [CommSemiring R] (i j : B) :
    Commute (heckeZeroLeftPi cs R i) (heckeZeroRightPi cs R j) :=
  Finsupp.lhom_ext fun _ _ ↦ by
    simp only [mul_apply_eq_comp, heckeZeroLeftPi_single, heckeZeroRightPi_single,
      cs.demazureRightStep_demazureLeftStep]

private lemma foldr_demazureLeftStep_eq_demazureMul (ω : List B) (w : W) :
    ω.foldr cs.demazureLeftStep w = cs.demazureMul (cs.demazureProd ω) w := by
  obtain ⟨τ, hτ, hw⟩ := cs.exists_isReduced w
  rw [← (cs.demazureProd_eq_wordProd_of_isReduced hτ).trans hw.symm,
    ← cs.demazureProd_append_eq_foldr_demazureLeftStep, cs.demazureProd_append]

private lemma foldl_demazureRightStep_eq_demazureMul (ω : List B) (w : W) :
    ω.foldl cs.demazureRightStep w = cs.demazureMul w (cs.demazureProd ω) := by
  obtain ⟨τ, hτ, hw⟩ := cs.exists_isReduced w
  rw [← (cs.demazureProd_eq_wordProd_of_isReduced hτ).trans hw.symm,
    ← cs.demazureProd_append_eq_foldl_demazureRightStep, cs.demazureProd_append]

private lemma demazureProd_braidWord_eq (i j : B) :
    cs.demazureProd (CoxeterSystem.braidWord M i j) =
      cs.demazureProd (CoxeterSystem.braidWord M j i) := by
  rw [cs.demazureProd_eq_wordProd_of_isReduced (cs.isReduced_braidWord i j),
    cs.demazureProd_eq_wordProd_of_isReduced (cs.isReduced_braidWord j i),
    cs.wordProd_braidWord_eq i j]

/-- Action of a word product of `heckeZeroLeftPi cs R` operators on a basis vector. -/
theorem prod_map_heckeZeroLeftPi_apply_single {R : Type*} [CommSemiring R] (ω : List B)
    (w : W) (r : R) :
    ((ω.map (heckeZeroLeftPi cs R)).prod) (Finsupp.single w r) =
      Finsupp.single (cs.demazureMul (cs.demazureProd ω) w) r := by
  rw [← foldr_demazureLeftStep_eq_demazureMul]
  induction ω with
  | nil => simp [one_apply_eq_self]
  | cons i ω ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih,
      heckeZeroLeftPi_single, List.foldr_cons]

/-- Action of a reversed word product of `heckeZeroRightPi cs R` operators on a basis vector. -/
theorem prod_map_heckeZeroRightPi_apply_single {R : Type*} [CommSemiring R] (ω : List B)
    (w : W) (r : R) :
    ((ω.reverse.map (heckeZeroRightPi cs R)).prod) (Finsupp.single w r) =
      Finsupp.single (cs.demazureMul w (cs.demazureProd ω)) r := by
  rw [← foldl_demazureRightStep_eq_demazureMul]
  induction ω generalizing w with
  | nil => simp [one_apply_eq_self]
  | cons i ω ih =>
    simp only [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, mul_apply_eq_comp, heckeZeroRightPi_single, List.foldl_cons]
    exact ih (cs.demazureRightStep w i)

/-- Braid relations for `heckeZeroLeftPi cs R`. -/
theorem prod_map_heckeZeroLeftPi_braidWord (R : Type*) [CommSemiring R] (i j : B) :
    ((CoxeterSystem.braidWord M i j).map (heckeZeroLeftPi cs R)).prod =
      ((CoxeterSystem.braidWord M j i).map (heckeZeroLeftPi cs R)).prod :=
  Finsupp.lhom_ext fun _ _ ↦ by
    simp only [prod_map_heckeZeroLeftPi_apply_single, demazureProd_braidWord_eq]

/-- Braid relations for `heckeZeroRightPi cs R`. -/
theorem prod_map_heckeZeroRightPi_braidWord (R : Type*) [CommSemiring R] (i j : B) :
    ((CoxeterSystem.braidWord M i j).map (heckeZeroRightPi cs R)).prod =
      ((CoxeterSystem.braidWord M j i).map (heckeZeroRightPi cs R)).prod := by
  refine Finsupp.lhom_ext fun w r ↦ ?_
  have hL := prod_map_heckeZeroRightPi_apply_single cs (R := R)
    (CoxeterSystem.braidWord M i j).reverse w r
  have hR := prod_map_heckeZeroRightPi_apply_single cs (R := R)
    (CoxeterSystem.braidWord M j i).reverse w r
  rw [List.reverse_reverse, cs.demazureProd_reverse] at hL hR; rw [hL, hR,
    demazureProd_braidWord_eq]

private noncomputable def lengthSignEnd (R : Type*) [CommRing R] : Module.End R (W →₀ R) :=
  Finsupp.linearCombination R fun w ↦ ((-1 : R) ^ cs.length w) • Finsupp.single w (1 : R)

private lemma lengthSignEnd_single {R : Type*} [CommRing R] (w : W) (r : R) :
    lengthSignEnd cs R (Finsupp.single w r) = ((-1 : R) ^ cs.length w) • Finsupp.single w r := by
  rw [lengthSignEnd, Finsupp.linearCombination_single, smul_comm, Finsupp.smul_single,
    smul_eq_mul, mul_one]

private lemma lengthSignEnd_mul_self (R : Type*) [CommRing R] :
    lengthSignEnd cs R * lengthSignEnd cs R = 1 :=
  Finsupp.lhom_ext fun _ _ ↦ by
    simp only [mul_apply_eq_comp, one_apply_eq_self, lengthSignEnd_single, map_smul,
      smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

private lemma heckeZeroLeftBar_eq_conj_pi (R : Type*) [CommRing R] (i : B) :
    heckeZeroLeftBar cs R i =
      lengthSignEnd cs R * (-heckeZeroLeftPi cs R i) * lengthSignEnd cs R := by
  refine Finsupp.lhom_ext fun w r ↦ ?_
  simp only [mul_apply_eq_comp, LinearMap.neg_apply, lengthSignEnd_single, map_smul, map_neg]
  by_cases h : cs.IsLeftDescent w i
  · rw [heckeZeroLeftBar_single_of_isLeftDescent cs h,
      heckeZeroLeftPi_single_of_isLeftDescent cs h, lengthSignEnd_single, smul_neg,
      smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  · have hlen : cs.length (cs.simple i * w) = cs.length w + 1 :=
      (cs.length_simple_mul w i).resolve_right fun _ ↦ h (by rw [cs.isLeftDescent_iff]; omega)
    rw [heckeZeroLeftBar_single_of_not_isLeftDescent cs h,
      heckeZeroLeftPi_single_of_not_isLeftDescent cs h, lengthSignEnd_single, hlen, pow_succ,
      smul_neg, smul_smul, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul,
      neg_one_smul, neg_neg]

private lemma prod_map_heckeZeroLeftBar_eq_conj (R : Type*) [CommRing R] (ω : List B) :
    (ω.map (heckeZeroLeftBar cs R)).prod =
      lengthSignEnd cs R * (((-1 : R) ^ ω.length) • (ω.map (heckeZeroLeftPi cs R)).prod) *
        lengthSignEnd cs R := by
  induction ω with
  | nil => simp [lengthSignEnd_mul_self]
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.length_cons,
      pow_succ', ih, heckeZeroLeftBar_eq_conj_pi cs R i]
    simp only [mul_assoc, neg_mul, mul_neg, mul_smul_comm, smul_mul_assoc]
    rw [← mul_assoc (lengthSignEnd cs R) (lengthSignEnd cs R), lengthSignEnd_mul_self,
      one_mul, smul_neg, ← neg_smul, one_mul]

/-- Braid relations for the signed `q = 0` operator `heckeZeroLeftBar cs R`. -/
theorem prod_map_heckeZeroLeftBar_braidWord (R : Type*) [CommRing R] (i j : B) :
    ((CoxeterSystem.braidWord M i j).map (heckeZeroLeftBar cs R)).prod =
      ((CoxeterSystem.braidWord M j i).map (heckeZeroLeftBar cs R)).prod := by
  rw [prod_map_heckeZeroLeftBar_eq_conj, prod_map_heckeZeroLeftBar_eq_conj,
    prod_map_heckeZeroLeftPi_braidWord cs R i j]
  simp [CoxeterSystem.braidWord, M.symmetric]

/-- The left `0`-Hecke Demazure operator `π_u` on `W →₀ R` indexed by `u : W`. -/
noncomputable def heckeZeroLeftOp (R : Type*) [CommSemiring R] (u : W) : Module.End R (W →₀ R) :=
  Finsupp.lmapDomain R R (cs.demazureMul u)

/-- Definitional unfolding of `heckeZeroLeftOp cs R u`. -/
theorem heckeZeroLeftOp_def (R : Type*) [CommSemiring R] (u : W) :
    heckeZeroLeftOp cs R u = Finsupp.lmapDomain R R (cs.demazureMul u) := by rfl

/-- Evaluation of `heckeZeroLeftOp cs R u` on `Finsupp.single w r`. -/
theorem heckeZeroLeftOp_single {R : Type*} [CommSemiring R] (u w : W) (r : R) :
    heckeZeroLeftOp cs R u (Finsupp.single w r) = Finsupp.single (cs.demazureMul u w) r := by
  rw [heckeZeroLeftOp_def, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- `heckeZeroLeftOp cs R 1 = 1`. -/
@[simp]
theorem heckeZeroLeftOp_one (R : Type*) [CommSemiring R] : heckeZeroLeftOp cs R 1 = 1 :=
  Finsupp.lhom_ext fun _ _ ↦ by
    simp only [heckeZeroLeftOp_single, cs.one_demazureMul, one_apply_eq_self]

/-- On a simple reflection `cs.simple i`, `heckeZeroLeftOp` equals `heckeZeroLeftPi`. -/
@[simp]
theorem heckeZeroLeftOp_simple (R : Type*) [CommSemiring R] (i : B) :
    heckeZeroLeftOp cs R (cs.simple i) = heckeZeroLeftPi cs R i :=
  Finsupp.lhom_ext fun _ _ ↦ by rw [heckeZeroLeftOp_single, cs.simple_demazureMul,
    heckeZeroLeftPi_single]

/-- Multiplicativity of `heckeZeroLeftOp` with respect to `cs.demazureMul`. -/
theorem heckeZeroLeftOp_mul (R : Type*) [CommSemiring R] (u v : W) :
    heckeZeroLeftOp cs R (cs.demazureMul u v) =
      heckeZeroLeftOp cs R u * heckeZeroLeftOp cs R v :=
  Finsupp.lhom_ext fun _ _ ↦ by
    simp only [heckeZeroLeftOp_single, mul_apply_eq_comp, cs.demazureMul_assoc]

/-- Word-product formula: `(ω.map (heckeZeroLeftPi cs R)).prod = heckeZeroLeftOp cs R (δ₀ ω)`. -/
theorem prod_map_heckeZeroLeftPi_eq_heckeZeroLeftOp {R : Type*} [CommSemiring R] (ω : List B) :
    (ω.map (heckeZeroLeftPi cs R)).prod = heckeZeroLeftOp cs R (cs.demazureProd ω) :=
  Finsupp.lhom_ext fun _ _ ↦ by rw [prod_map_heckeZeroLeftPi_apply_single, heckeZeroLeftOp_single]

/-- Every `heckeZeroLeftOp cs R u` lies in the left `0`-Hecke operator subalgebra. -/
theorem heckeZeroLeftOp_mem_adjoin (R : Type*) [CommSemiring R] (u : W) :
    heckeZeroLeftOp cs R u ∈ Algebra.adjoin R (Set.range (heckeZeroLeftPi cs R)) := by
  obtain ⟨ω, hω, hu⟩ := cs.exists_isReduced u
  rw [← (cs.demazureProd_eq_wordProd_of_isReduced hω).trans hu.symm,
    ← prod_map_heckeZeroLeftPi_eq_heckeZeroLeftOp]
  exact Subalgebra.list_prod_mem _ fun f hf ↦
    let ⟨i, _, h⟩ := List.mem_map.mp hf; h ▸ Algebra.subset_adjoin ⟨i, rfl⟩

/-- The right `0`-Hecke Demazure operator `π_uᴿ` on `W →₀ R` indexed by `u : W`. -/
noncomputable def heckeZeroRightOp (R : Type*) [CommSemiring R] (u : W) : Module.End R (W →₀ R) :=
  Finsupp.lmapDomain R R (fun w ↦ cs.demazureMul w u)

/-- Definitional unfolding of `heckeZeroRightOp cs R u`. -/
theorem heckeZeroRightOp_def (R : Type*) [CommSemiring R] (u : W) :
    heckeZeroRightOp cs R u = Finsupp.lmapDomain R R (fun w ↦ cs.demazureMul w u) := by rfl

/-- Evaluation of `heckeZeroRightOp cs R u` on `Finsupp.single w r`. -/
theorem heckeZeroRightOp_single {R : Type*} [CommSemiring R] (u w : W) (r : R) :
    heckeZeroRightOp cs R u (Finsupp.single w r) = Finsupp.single (cs.demazureMul w u) r := by
  rw [heckeZeroRightOp_def, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- `heckeZeroRightOp cs R 1 = 1`. -/
@[simp]
theorem heckeZeroRightOp_one (R : Type*) [CommSemiring R] : heckeZeroRightOp cs R 1 = 1 :=
  Finsupp.lhom_ext fun _ _ ↦ by
    simp only [heckeZeroRightOp_single, cs.demazureMul_one, one_apply_eq_self]

/-- On a simple reflection `cs.simple i`, `heckeZeroRightOp` equals `heckeZeroRightPi`. -/
@[simp]
theorem heckeZeroRightOp_simple (R : Type*) [CommSemiring R] (i : B) :
    heckeZeroRightOp cs R (cs.simple i) = heckeZeroRightPi cs R i :=
  Finsupp.lhom_ext fun _ _ ↦ by
    rw [heckeZeroRightOp_single, cs.demazureMul_simple, heckeZeroRightPi_single]

/-- Anti-multiplicativity of `heckeZeroRightOp`: `π_{u ⋆ v}ᴿ = π_vᴿ * π_uᴿ`. -/
theorem heckeZeroRightOp_mul (R : Type*) [CommSemiring R] (u v : W) :
    heckeZeroRightOp cs R (cs.demazureMul u v) =
      heckeZeroRightOp cs R v * heckeZeroRightOp cs R u :=
  Finsupp.lhom_ext fun _ _ ↦ by
    simp only [heckeZeroRightOp_single, mul_apply_eq_comp, cs.demazureMul_assoc]

/-- Word-product formula for `heckeZeroRightPi cs R`. -/
theorem prod_map_heckeZeroRightPi_eq_heckeZeroRightOp {R : Type*} [CommSemiring R] (ω : List B) :
    (ω.reverse.map (heckeZeroRightPi cs R)).prod = heckeZeroRightOp cs R (cs.demazureProd ω) :=
  Finsupp.lhom_ext fun _ _ ↦ by rw [prod_map_heckeZeroRightPi_apply_single, heckeZeroRightOp_single]

/-- Every `heckeZeroRightOp cs R u` lies in the right `0`-Hecke operator subalgebra. -/
theorem heckeZeroRightOp_mem_adjoin (R : Type*) [CommSemiring R] (u : W) :
    heckeZeroRightOp cs R u ∈ Algebra.adjoin R (Set.range (heckeZeroRightPi cs R)) := by
  obtain ⟨ω, hω, hu⟩ := cs.exists_isReduced u
  rw [← (cs.demazureProd_eq_wordProd_of_isReduced hω).trans hu.symm,
    ← prod_map_heckeZeroRightPi_eq_heckeZeroRightOp]
  exact Subalgebra.list_prod_mem _ fun f hf ↦
    let ⟨i, _, h⟩ := List.mem_map.mp hf; h ▸ Algebra.subset_adjoin ⟨i, rfl⟩

/-- Left and right word-product `0`-Hecke operators commute: `Commute π_u π_vᴿ`. -/
theorem commute_heckeZeroLeftOp_heckeZeroRightOp (R : Type*) [CommSemiring R] (u v : W) :
    Commute (heckeZeroLeftOp cs R u) (heckeZeroRightOp cs R v) :=
  Finsupp.lhom_ext fun _ _ ↦ by
    simp only [mul_apply_eq_comp, heckeZeroLeftOp_single, heckeZeroRightOp_single,
      cs.demazureMul_assoc]

/-- Every operator in the left `0`-Hecke subalgebra commutes with the right `0`-Hecke subalgebra. -/
theorem commute_heckeZeroLeftSubalgebra_heckeZeroRightSubalgebra (R : Type*) [CommSemiring R]
    {T S : Module.End R (W →₀ R)}
    (hT : T ∈ Algebra.adjoin R (Set.range (heckeZeroLeftPi cs R)))
    (hS : S ∈ Algebra.adjoin R (Set.range (heckeZeroRightPi cs R))) : Commute T S := by
  induction hT using Algebra.adjoin_induction with
  | mem _ hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hS using Algebra.adjoin_induction with
    | mem _ hy => exact let ⟨j, h⟩ := hy; h ▸ commute_heckeZeroLeftPi_heckeZeroRightPi cs R i j
    | algebraMap r => exact Algebra.commute_algebraMap_right r _
    | add _ _ _ _ ih₁ ih₂ => exact ih₁.add_right ih₂
    | mul _ _ _ _ ih₁ ih₂ => exact ih₁.mul_right ih₂
  | algebraMap r => exact Algebra.commute_algebraMap_left r S
  | add _ _ _ _ ih₁ ih₂ => exact ih₁.add_left ih₂
  | mul _ _ _ _ ih₁ ih₂ => exact ih₁.mul_left ih₂

/-- Unified `0`-Hecke monoid idempotent and `q = 0` specialization law. -/
theorem heckeZero_monoid_idempotent_law {R : Type*} [CommRing R] (i : B) (ω : List B) :
    heckeZeroLeftPi cs R i * heckeZeroLeftPi cs R i = heckeZeroLeftPi cs R i ∧
      heckeZeroLeftBar cs R i * heckeZeroLeftBar cs R i = -heckeZeroLeftBar cs R i ∧
      ((ω.map (heckeZeroLeftPi cs R)).prod) (Finsupp.single 1 1) =
        Finsupp.single (cs.demazureProd ω) 1 :=
  ⟨heckeZeroLeftPi_mul_self cs R i, heckeZeroLeftBar_mul_self cs R i, by
    rw [prod_map_heckeZeroLeftPi_apply_single, cs.demazureMul_one]⟩

end ZeroHeckeSpecialization

/-! ### Section 2: Longest-Element Bruhat Anti-Isomorphism & Ideal/Coideal Duality -/

section BruhatUpperSetsAndDuality

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- A subset `U ⊆ W` is a **Bruhat upper set** if it is upward closed under `cs.BruhatLE`. -/
def IsBruhatUpperSet (U : Set W) : Prop :=
  ∀ ⦃u : W⦄, u ∈ U → ∀ ⦃v : W⦄, cs.BruhatLE u v → v ∈ U

/-- Definitional unfolding of `IsBruhatUpperSet cs U`. -/
theorem isBruhatUpperSet_def (U : Set W) :
    IsBruhatUpperSet cs U = ∀ ⦃u : W⦄, u ∈ U → ∀ ⦃v : W⦄, cs.BruhatLE u v → v ∈ U := by rfl

/-- Characterization of `IsBruhatUpperSet cs U`. -/
theorem isBruhatUpperSet_iff {U : Set W} :
    IsBruhatUpperSet cs U ↔ ∀ ⦃u : W⦄, u ∈ U → ∀ ⦃v : W⦄, cs.BruhatLE u v → v ∈ U := by rfl

/-- The empty set is a Bruhat upper set. -/
@[simp]
theorem isBruhatUpperSet_empty : IsBruhatUpperSet cs (∅ : Set W) := fun _ hu _ _ ↦ hu

/-- The whole group `Set.univ` is a Bruhat upper set. -/
@[simp]
theorem isBruhatUpperSet_univ : IsBruhatUpperSet cs (Set.univ : Set W) := fun _ _ _ _ ↦ trivial

/-- Binary union of Bruhat upper sets is a Bruhat upper set. -/
theorem IsBruhatUpperSet.union {cs : CoxeterSystem M W} {U₁ U₂ : Set W}
    (h₁ : IsBruhatUpperSet cs U₁) (h₂ : IsBruhatUpperSet cs U₂) :
    IsBruhatUpperSet cs (U₁ ∪ U₂) :=
  fun _ hu _ huv ↦ hu.elim (fun h ↦ Or.inl (h₁ h huv)) (fun h ↦ Or.inr (h₂ h huv))

/-- Binary intersection of Bruhat upper sets is a Bruhat upper set. -/
theorem IsBruhatUpperSet.inter {cs : CoxeterSystem M W} {U₁ U₂ : Set W}
    (h₁ : IsBruhatUpperSet cs U₁) (h₂ : IsBruhatUpperSet cs U₂) :
    IsBruhatUpperSet cs (U₁ ∩ U₂) := fun _ hu _ huv ↦ ⟨h₁ hu.1 huv, h₂ hu.2 huv⟩

/-- Arbitrary indexed union of Bruhat upper sets is a Bruhat upper set. -/
theorem isBruhatUpperSet_iUnion {ι : Sort*} {U : ι → Set W}
    (hU : ∀ i, IsBruhatUpperSet cs (U i)) : IsBruhatUpperSet cs (⋃ i, U i) :=
  fun _ hu _ huv ↦ let ⟨i, hi⟩ := Set.mem_iUnion.mp hu; Set.mem_iUnion.mpr ⟨i, hU i hi huv⟩

/-- The **principal Bruhat upper set** `{u ∈ W | w ≤ u}` generated by `w ∈ W`. -/
def principalBruhatUpperSet (w : W) : Set W := {u : W | cs.BruhatLE w u}

/-- Definitional unfolding of `principalBruhatUpperSet cs w`. -/
theorem principalBruhatUpperSet_def (w : W) :
    principalBruhatUpperSet cs w = {u : W | cs.BruhatLE w u} := by rfl

/-- Membership in `principalBruhatUpperSet cs w`. -/
@[simp]
theorem mem_principalBruhatUpperSet_iff {w u : W} :
    u ∈ principalBruhatUpperSet cs w ↔ cs.BruhatLE w u := by rfl

/-- Every principal Bruhat upper set is a Bruhat upper set. -/
theorem isBruhatUpperSet_principalBruhatUpperSet (w : W) :
    IsBruhatUpperSet cs (principalBruhatUpperSet cs w) := fun _ hu _ huv ↦ hu.trans huv

/-- Complement duality: `Θᶜ` is a Bruhat upper set iff `Θ` is a Bruhat order ideal. -/
@[simp]
theorem isBruhatUpperSet_compl_iff {Θ : Set W} :
    IsBruhatUpperSet cs Θᶜ ↔ IsBruhatIdeal cs Θ := by
  rw [isBruhatUpperSet_iff, isBruhatIdeal_iff]
  exact ⟨fun h v hv u huv ↦ by by_contra hu; exact h hu huv hv,
    fun h u hu v huv hv ↦ hu (h hv huv)⟩

/-- Complement duality: `Uᶜ` is a Bruhat order ideal iff `U` is a Bruhat upper set. -/
@[simp]
theorem isBruhatIdeal_compl_iff {U : Set W} :
    IsBruhatIdeal cs Uᶜ ↔ IsBruhatUpperSet cs U := by
  rw [← isBruhatUpperSet_compl_iff, compl_compl]

variable {cs}

/-- Left multiplication by the longest element `w₀` as an involutive equivalence `W ≃ W`. -/
def longestDualEquiv {w₀ : W} (hw₀ : cs.IsLongest w₀) : W ≃ W where
  toFun := longestDual w₀
  invFun := longestDual w₀
  left_inv := longestDual_longestDual hw₀
  right_inv := longestDual_longestDual hw₀

/-- Evaluation of `longestDualEquiv hw₀`. -/
@[simp]
theorem longestDualEquiv_apply {w₀ : W} (hw₀ : cs.IsLongest w₀) (w : W) :
    longestDualEquiv hw₀ w = longestDual w₀ w := by rfl

/-- Evaluation of `(longestDualEquiv hw₀).symm`. -/
@[simp]
theorem longestDualEquiv_symm_apply {w₀ : W} (hw₀ : cs.IsLongest w₀) (w : W) :
    (longestDualEquiv hw₀).symm w = longestDual w₀ w := by rfl

/-- `longestDualEquiv hw₀` is involutive. -/
theorem longestDualEquiv_involutive {w₀ : W} (hw₀ : cs.IsLongest w₀) :
    Function.Involutive (longestDualEquiv hw₀) := longestDual_longestDual hw₀

/-- Left multiplication by `w₀` as a Bruhat order anti-isomorphism `W ≃o Wᵒᵈ`. -/
def longestDualOrderIso {w₀ : W} (hw₀ : cs.IsLongest w₀) :
    @OrderIso W Wᵒᵈ cs.bruhatPartialOrder.toLE (@OrderDual.instLE W cs.bruhatPartialOrder.toLE) :=
  { toEquiv := (longestDualEquiv hw₀).trans OrderDual.toDual
    map_rel_iff' := fun {a b} ↦ by
      change cs.bruhatPartialOrder.le (longestDual w₀ b) (longestDual w₀ a) ↔
        cs.bruhatPartialOrder.le a b
      rw [cs.bruhatPartialOrder_le, longestDual_apply, longestDual_apply]
      exact hw₀.bruhatLE_mul_left_iff }

/-- Evaluation of `longestDualOrderIso hw₀`. -/
@[simp]
theorem longestDualOrderIso_apply {w₀ : W} (hw₀ : cs.IsLongest w₀) (w : W) :
    longestDualOrderIso hw₀ w = OrderDual.toDual (longestDual w₀ w) := by rfl

/-- Longest-element duality reverses Bruhat covering relations: `w₀ v ⋖ w₀ u ↔ u ⋖ v`. -/
theorem longestDual_bruhatAntiIso_cover {w₀ : W} (hw₀ : cs.IsLongest w₀) {u v : W} :
    cs.BruhatCovBy (longestDual w₀ v) (longestDual w₀ u) ↔ cs.BruhatCovBy u v := by
  rw [cs.bruhatCovBy_iff, cs.bruhatCovBy_iff, longestDual_apply, longestDual_apply,
    hw₀.bruhatLE_mul_left_iff]
  have hu := hw₀.length_mul_left_add_length u; have hv := hw₀.length_mul_left_add_length v
  constructor <;> rintro ⟨hle, hlen⟩ <;> exact ⟨hle, by omega⟩

/-- Left translation by `w₀` turns Bruhat ideals into Bruhat upper sets. -/
@[simp]
theorem isBruhatUpperSet_leftTranslateSet_iff {w₀ : W} (hw₀ : cs.IsLongest w₀) {Θ : Set W} :
    IsBruhatUpperSet cs (w₀ • Θ) ↔ IsBruhatIdeal cs Θ := by
  rw [isBruhatUpperSet_iff, isBruhatIdeal_iff]
  constructor
  · intro h v hv u huv
    have hv' : w₀ * v ∈ w₀ • Θ := Set.mem_smul_set.mpr ⟨v, hv, rfl⟩
    have hu' : w₀ * u ∈ w₀ • Θ := h hv' (hw₀.bruhatLE_mul_left_iff.mpr huv)
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, hw₀.inv_eq,
      hw₀.mul_mul_cancel_left] at hu'
    exact hu'
  · intro h u hu v huv
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, hw₀.inv_eq] at hu ⊢
    exact h hu (hw₀.bruhatLE_mul_left_iff.mp (by simpa [hw₀.mul_mul_cancel_left] using huv))

/-- Left translation by `w₀` turns Bruhat upper sets into Bruhat ideals. -/
@[simp]
theorem isBruhatIdeal_leftTranslateSet_iff {w₀ : W} (hw₀ : cs.IsLongest w₀) {U : Set W} :
    IsBruhatIdeal cs (w₀ • U) ↔ IsBruhatUpperSet cs U := by
  have hinv : w₀ • (w₀ • U) = U := by
    ext u; simp [Set.mem_smul_set_iff_inv_smul_mem, hw₀.inv_eq, hw₀.mul_mul_cancel_left]
  rw [← isBruhatUpperSet_leftTranslateSet_iff hw₀, hinv]

/-- Left translation of `principalBruhatIdeal cs w` by `w₀` is
`principalBruhatUpperSet cs (longestDual w₀ w)`. -/
theorem leftTranslateSet_principalBruhatIdeal {w₀ : W} (hw₀ : cs.IsLongest w₀) (w : W) :
    w₀ • principalBruhatIdeal cs w = principalBruhatUpperSet cs (longestDual w₀ w) := by
  ext u
  simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, hw₀.inv_eq,
    mem_principalBruhatIdeal_iff, mem_principalBruhatUpperSet_iff, longestDual_apply]
  exact ⟨fun h ↦ by simpa [hw₀.mul_mul_cancel_left] using hw₀.bruhatLE_mul_left_iff.mpr h,
    fun h ↦ hw₀.bruhatLE_mul_left_iff.mp (by simpa [hw₀.mul_mul_cancel_left] using h)⟩

/-- Left translation of `dualBruhatIdeal w₀ {w}` by `w₀` is `({w} : Set W)ᶜ`. -/
theorem leftTranslateSet_dualBruhatIdeal_singleton {w₀ : W} (hw₀ : cs.IsLongest w₀) (w : W) :
    w₀ • dualBruhatIdeal w₀ ({w} : Set W) = ({w} : Set W)ᶜ := by
  ext u
  simp [Set.mem_smul_set_iff_inv_smul_mem, hw₀.inv_eq]

/-- Left translation by `w₀` commutes with set complement. -/
theorem leftTranslateSet_compl {w₀ : W} (hw₀ : cs.IsLongest w₀) (S : Set W) :
    w₀ • Sᶜ = (w₀ • S)ᶜ := by
  ext u
  simp [Set.mem_smul_set_iff_inv_smul_mem, hw₀.inv_eq]

/-- For a balanced Bruhat ideal `Θ`, its left translate `w₀ • Θ` equals its complement `Θᶜ`. -/
theorem leftTranslateSet_balanced_eq_compl {w₀ : W} {Θ : Set W}
    (hbal : IsBalancedBruhatIdeal cs w₀ Θ) : w₀ • Θ = Θᶜ := by
  rw [isBalancedBruhatIdeal_iff, isSlimBruhatIdeal_iff, isFatBruhatIdeal_iff] at hbal
  ext u; refine ⟨fun hu hΘ ↦ hbal.1.2.le_bot ⟨hΘ, hu⟩, fun hu ↦ ?_⟩
  have huniv : u ∈ Θ ∪ w₀ • Θ := by rw [hbal.2.2]; trivial
  exact huniv.resolve_left hu

end BruhatUpperSetsAndDuality

/-! ### Section 3: `0`-Hecke Submodule & Subalgebra Stability of Bruhat Coideals -/

section SubmoduleCarrier

variable {W : Type*}

/-- The `R`-submodule of `W →₀ R` spanned by basis elements `Finsupp.single w 1` for `w ∈ U`. -/
noncomputable def heckeZeroUpperSubmodule (R : Type*) [CommSemiring R] (U : Set W) :
    Submodule R (W →₀ R) :=
  Submodule.span R ((fun w ↦ Finsupp.single w (1 : R)) '' U)

/-- Definitional unfolding of `heckeZeroUpperSubmodule R U`. -/
theorem heckeZeroUpperSubmodule_def (R : Type*) [CommSemiring R] (U : Set W) :
    heckeZeroUpperSubmodule R U =
      Submodule.span R ((fun w ↦ Finsupp.single w (1 : R)) '' U) := by rfl

/-- Support characterization of `heckeZeroUpperSubmodule R U`. -/
theorem mem_heckeZeroUpperSubmodule_iff {R : Type*} [CommSemiring R] {U : Set W} {f : W →₀ R} :
    f ∈ heckeZeroUpperSubmodule R U ↔ ∀ w, f w ≠ 0 → w ∈ U := by
  classical
  constructor
  · intro hf
    let S : Submodule R (W →₀ R) :=
      { carrier := {g : W →₀ R | ∀ w, g w ≠ 0 → w ∈ U}
        add_mem' := fun {g₁ g₂} h₁ h₂ w hw ↦
          if hg₁ : g₁ w = 0 then h₂ w (by simpa [hg₁] using hw) else h₁ w hg₁
        zero_mem' := fun _ h ↦ (h rfl).elim
        smul_mem' := fun r {g} hg w hw ↦ hg w (fun h0 ↦ hw (by simp [h0])) }
    exact (show heckeZeroUpperSubmodule R U ≤ S from
      (heckeZeroUpperSubmodule_def R U).symm ▸ Submodule.span_le.mpr fun _ ⟨u, hu, h⟩ w hw ↦ by
        subst h; by_cases hwu : u = w
        · exact hwu ▸ hu
        · exact (hw (Finsupp.single_eq_of_ne (Ne.symm hwu))).elim) hf
  · intro hf; rw [← Finsupp.sum_single f]
    refine Submodule.sum_mem _ fun w hw ↦ ?_
    rw [← mul_one (f w), ← smul_eq_mul, ← Finsupp.smul_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hf w (Finsupp.mem_support_iff.mp hw),
      rfl⟩)

/-- Every single basis element supported in `U` belongs to `heckeZeroUpperSubmodule R U`. -/
theorem single_mem_heckeZeroUpperSubmodule {R : Type*} [CommSemiring R] {U : Set W} {w : W}
    (hw : w ∈ U) (r : R) : Finsupp.single w r ∈ heckeZeroUpperSubmodule R U := by
  classical
  rw [mem_heckeZeroUpperSubmodule_iff]; intro u hu
  exact if h : w = u then h ▸ hw else (hu (Finsupp.single_eq_of_ne (Ne.symm h))).elim

/-- Monotonicity of `heckeZeroUpperSubmodule R` in the subset `U`. -/
theorem heckeZeroUpperSubmodule_mono {R : Type*} [CommSemiring R] {U₁ U₂ : Set W}
    (hsub : U₁ ⊆ U₂) : heckeZeroUpperSubmodule R U₁ ≤ heckeZeroUpperSubmodule R U₂ :=
  fun _ hf ↦ mem_heckeZeroUpperSubmodule_iff.mpr fun w hw ↦
    hsub (mem_heckeZeroUpperSubmodule_iff.mp hf w hw)

private lemma lmapDomain_mem_upper {R : Type*} [CommSemiring R] {U : Set W} (g : W → W)
    (hg : ∀ w ∈ U, g w ∈ U) {f : W →₀ R} (hf : f ∈ heckeZeroUpperSubmodule R U) :
    Finsupp.lmapDomain R R g f ∈ heckeZeroUpperSubmodule R U := by
  rw [heckeZeroUpperSubmodule_def] at hf
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ix iy ↦ ?_) (fun r _ _ ih ↦ ?_) hf
  · rintro _ ⟨w, hw, rfl⟩; rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    exact single_mem_heckeZeroUpperSubmodule (hg w hw) 1
  · rw [map_add]; exact Submodule.add_mem _ ix iy
  · rw [map_smul]; exact Submodule.smul_mem _ r ih

end SubmoduleCarrier

section SubmoduleAndSubalgebraStability

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma demazureMul_eq_demazureProd_append (u v : W) :
    ∃ ω τ, cs.demazureProd ω = u ∧ cs.demazureProd τ = v ∧
      cs.demazureMul u v = cs.demazureProd (ω ++ τ) := by
  obtain ⟨ω, hω, hu⟩ := cs.exists_isReduced u; obtain ⟨τ, hτ, hv⟩ := cs.exists_isReduced v
  have hω' := (cs.demazureProd_eq_wordProd_of_isReduced hω).trans hu.symm
  have hτ' := (cs.demazureProd_eq_wordProd_of_isReduced hτ).trans hv.symm
  exact ⟨ω, τ, hω', hτ', by rw [← hω', ← hτ', cs.demazureProd_append]⟩

private lemma bruhatLE_demazureMul_left (u v : W) : cs.BruhatLE u (cs.demazureMul u v) := by
  obtain ⟨ω, τ, hω, _, h⟩ := demazureMul_eq_demazureProd_append cs u v
  rw [h, ← hω]; exact cs.bruhatLE_demazureProd_of_sublist (List.sublist_append_left ω τ)

private lemma bruhatLE_demazureMul_right (u v : W) : cs.BruhatLE v (cs.demazureMul u v) := by
  obtain ⟨ω, τ, _, hτ, h⟩ := demazureMul_eq_demazureProd_append cs u v
  rw [h, ← hτ]; exact cs.bruhatLE_demazureProd_of_sublist (List.sublist_append_right ω τ)

/-- Left word-product `0`-Hecke operators preserve `heckeZeroUpperSubmodule R U`. -/
theorem heckeZeroLeftOp_mem_heckeZeroUpperSubmodule {R : Type*} [CommSemiring R] {U : Set W}
    (hU : IsBruhatUpperSet cs U) (u : W) {f : W →₀ R} (hf : f ∈ heckeZeroUpperSubmodule R U) :
    heckeZeroLeftOp cs R u f ∈ heckeZeroUpperSubmodule R U :=
  lmapDomain_mem_upper (cs.demazureMul u)
    (fun w hw ↦ hU hw (bruhatLE_demazureMul_right cs u w)) hf

/-- Right word-product `0`-Hecke operators preserve `heckeZeroUpperSubmodule R U`. -/
theorem heckeZeroRightOp_mem_heckeZeroUpperSubmodule {R : Type*} [CommSemiring R] {U : Set W}
    (hU : IsBruhatUpperSet cs U) (u : W) {f : W →₀ R} (hf : f ∈ heckeZeroUpperSubmodule R U) :
    heckeZeroRightOp cs R u f ∈ heckeZeroUpperSubmodule R U :=
  lmapDomain_mem_upper (fun w ↦ cs.demazureMul w u)
    (fun w hw ↦ hU hw (bruhatLE_demazureMul_left cs w u)) hf

/-- Left `0`-Hecke Demazure operators preserve `heckeZeroUpperSubmodule R U`. -/
theorem heckeZeroLeftPi_mem_heckeZeroUpperSubmodule {R : Type*} [CommSemiring R] {U : Set W}
    (hU : IsBruhatUpperSet cs U) (i : B) {f : W →₀ R} (hf : f ∈ heckeZeroUpperSubmodule R U) :
    heckeZeroLeftPi cs R i f ∈ heckeZeroUpperSubmodule R U := by
  rw [← heckeZeroLeftOp_simple]; exact heckeZeroLeftOp_mem_heckeZeroUpperSubmodule cs hU _ hf

/-- Right `0`-Hecke Demazure operators preserve `heckeZeroUpperSubmodule R U`. -/
theorem heckeZeroRightPi_mem_heckeZeroUpperSubmodule {R : Type*} [CommSemiring R] {U : Set W}
    (hU : IsBruhatUpperSet cs U) (i : B) {f : W →₀ R} (hf : f ∈ heckeZeroUpperSubmodule R U) :
    heckeZeroRightPi cs R i f ∈ heckeZeroUpperSubmodule R U := by
  rw [← heckeZeroRightOp_simple]; exact heckeZeroRightOp_mem_heckeZeroUpperSubmodule cs hU _ hf

/-- Signed `q = 0` operators `heckeZeroLeftBar cs R i` preserve `heckeZeroUpperSubmodule R U`. -/
theorem heckeZeroLeftBar_mem_heckeZeroUpperSubmodule {R : Type*} [CommRing R] {U : Set W}
    (hU : IsBruhatUpperSet cs U) (i : B) {f : W →₀ R} (hf : f ∈ heckeZeroUpperSubmodule R U) :
    heckeZeroLeftBar cs R i f ∈ heckeZeroUpperSubmodule R U := by
  rw [heckeZeroUpperSubmodule_def] at hf
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ix iy ↦ ?_) (fun r _ _ ih ↦ ?_) hf
  · rintro _ ⟨w, hw, rfl⟩
    by_cases h : cs.IsLeftDescent w i
    · rw [heckeZeroLeftBar_single_of_isLeftDescent cs h]
      exact Submodule.neg_mem _ (single_mem_heckeZeroUpperSubmodule hw 1)
    · rw [heckeZeroLeftBar_single_of_not_isLeftDescent cs h]
      refine single_mem_heckeZeroUpperSubmodule (hU hw ?_) 1
      rw [← cs.demazureLeftStep_of_not_isLeftDescent h, ← cs.simple_demazureMul]
      exact bruhatLE_demazureMul_right cs (cs.simple i) w
  · rw [map_add]; exact Submodule.add_mem _ ix iy
  · rw [map_smul]; exact Submodule.smul_mem _ r ih

private lemma adjoin_end_mem_submodule {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {S : Submodule R M} {gens : Set (Module.End R M)} {T : Module.End R M}
    (hT : T ∈ Algebra.adjoin R gens) {m : M} (hm : m ∈ S)
    (hgens : ∀ T ∈ gens, ∀ m ∈ S, T m ∈ S) : T m ∈ S := by
  induction hT using Algebra.adjoin_induction generalizing m with
  | mem _ hx => exact hgens _ hx _ hm
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
    exact S.smul_mem r hm
  | add _ _ _ _ ih₁ ih₂ => rw [LinearMap.add_apply]; exact S.add_mem (ih₁ hm) (ih₂ hm)
  | mul _ _ _ _ ih₁ ih₂ => rw [mul_apply_eq_comp]; exact ih₁ (ih₂ hm)

/-- Every operator in the left `0`-Hecke subalgebra preserves `heckeZeroUpperSubmodule R U`. -/
theorem heckeZeroLeftSubalgebra_mem_heckeZeroUpperSubmodule {R : Type*} [CommSemiring R]
    {U : Set W} (hU : IsBruhatUpperSet cs U) {T : Module.End R (W →₀ R)}
    (hT : T ∈ Algebra.adjoin R (Set.range (heckeZeroLeftPi cs R))) {f : W →₀ R}
    (hf : f ∈ heckeZeroUpperSubmodule R U) : T f ∈ heckeZeroUpperSubmodule R U :=
  adjoin_end_mem_submodule hT hf fun _ ⟨i, h⟩ _ hm ↦
    h ▸ heckeZeroLeftPi_mem_heckeZeroUpperSubmodule cs hU i hm

/-- Every operator in the right `0`-Hecke subalgebra preserves `heckeZeroUpperSubmodule R U`. -/
theorem heckeZeroRightSubalgebra_mem_heckeZeroUpperSubmodule {R : Type*} [CommSemiring R]
    {U : Set W} (hU : IsBruhatUpperSet cs U) {S : Module.End R (W →₀ R)}
    (hS : S ∈ Algebra.adjoin R (Set.range (heckeZeroRightPi cs R))) {f : W →₀ R}
    (hf : f ∈ heckeZeroUpperSubmodule R U) : S f ∈ heckeZeroUpperSubmodule R U :=
  adjoin_end_mem_submodule hS hf fun _ ⟨i, h⟩ _ hm ↦
    h ▸ heckeZeroRightPi_mem_heckeZeroUpperSubmodule cs hU i hm

/-- Every operator in the signed `q = 0` subalgebra preserves `heckeZeroUpperSubmodule R U`. -/
theorem heckeZeroLeftBarSubalgebra_mem_heckeZeroUpperSubmodule {R : Type*} [CommRing R]
    {U : Set W} (hU : IsBruhatUpperSet cs U) {T : Module.End R (W →₀ R)}
    (hT : T ∈ Algebra.adjoin R (Set.range (heckeZeroLeftBar cs R))) {f : W →₀ R}
    (hf : f ∈ heckeZeroUpperSubmodule R U) : T f ∈ heckeZeroUpperSubmodule R U :=
  adjoin_end_mem_submodule hT hf fun _ ⟨i, h⟩ _ hm ↦
    h ▸ heckeZeroLeftBar_mem_heckeZeroUpperSubmodule cs hU i hm

/-- Bimodule `0`-Hecke invariance of Bruhat upper sets. -/
theorem bruhatUpperSet_heckeZeroInvariant {R : Type*} [CommSemiring R] {U : Set W}
    (hU : IsBruhatUpperSet cs U) (i j : B) :
    Submodule.map (heckeZeroLeftPi cs R i) (heckeZeroUpperSubmodule R U) ≤
        heckeZeroUpperSubmodule R U ∧
      Submodule.map (heckeZeroRightPi cs R j) (heckeZeroUpperSubmodule R U) ≤
        heckeZeroUpperSubmodule R U :=
  ⟨by rintro _ ⟨_, hf, rfl⟩; exact heckeZeroLeftPi_mem_heckeZeroUpperSubmodule cs hU i hf,
   by rintro _ ⟨_, hf, rfl⟩; exact heckeZeroRightPi_mem_heckeZeroUpperSubmodule cs hU j hf⟩

/-- Subalgebra bimodule `0`-Hecke invariance of Bruhat upper sets. -/
theorem bruhatUpperSet_heckeZeroSubalgebraInvariant {R : Type*} [CommSemiring R] {U : Set W}
    (hU : IsBruhatUpperSet cs U) {T S : Module.End R (W →₀ R)}
    (hT : T ∈ Algebra.adjoin R (Set.range (heckeZeroLeftPi cs R)))
    (hS : S ∈ Algebra.adjoin R (Set.range (heckeZeroRightPi cs R))) :
    Submodule.map T (heckeZeroUpperSubmodule R U) ≤ heckeZeroUpperSubmodule R U ∧
      Submodule.map S (heckeZeroUpperSubmodule R U) ≤ heckeZeroUpperSubmodule R U :=
  ⟨by rintro _ ⟨_, hf, rfl⟩; exact heckeZeroLeftSubalgebra_mem_heckeZeroUpperSubmodule cs hU hT hf,
   by rintro _ ⟨_, hf, rfl⟩; exact heckeZeroRightSubalgebra_mem_heckeZeroUpperSubmodule cs hU hS hf⟩

/-- For a Bruhat order ideal `Θ`, `heckeZeroUpperSubmodule R Θᶜ` is `0`-Hecke invariant. -/
theorem heckeZeroCoidealSubmodule_invariant {R : Type*} [CommSemiring R] {Θ : Set W}
    (hΘ : IsBruhatIdeal cs Θ) {T S : Module.End R (W →₀ R)}
    (hT : T ∈ Algebra.adjoin R (Set.range (heckeZeroLeftPi cs R)))
    (hS : S ∈ Algebra.adjoin R (Set.range (heckeZeroRightPi cs R))) :
    Submodule.map T (heckeZeroUpperSubmodule R Θᶜ) ≤ heckeZeroUpperSubmodule R Θᶜ ∧
      Submodule.map S (heckeZeroUpperSubmodule R Θᶜ) ≤ heckeZeroUpperSubmodule R Θᶜ :=
  bruhatUpperSet_heckeZeroSubalgebraInvariant cs ((isBruhatUpperSet_compl_iff cs).mpr hΘ) hT hS

/-- For a Bruhat ideal `Θ` and `w₀`, `U(w₀ • Θ)` is stable under both `0`-Hecke subalgebras. -/
theorem heckeZeroDualSubmodule_invariant {R : Type*} [CommSemiring R] {w₀ : W}
    (hw₀ : cs.IsLongest w₀) {Θ : Set W} (hΘ : IsBruhatIdeal cs Θ)
    {T S : Module.End R (W →₀ R)}
    (hT : T ∈ Algebra.adjoin R (Set.range (heckeZeroLeftPi cs R)))
    (hS : S ∈ Algebra.adjoin R (Set.range (heckeZeroRightPi cs R))) :
    Submodule.map T (heckeZeroUpperSubmodule R (w₀ • Θ)) ≤
        heckeZeroUpperSubmodule R (w₀ • Θ) ∧
      Submodule.map S (heckeZeroUpperSubmodule R (w₀ • Θ)) ≤
        heckeZeroUpperSubmodule R (w₀ • Θ) :=
  bruhatUpperSet_heckeZeroSubalgebraInvariant cs
    ((isBruhatUpperSet_leftTranslateSet_iff hw₀).mpr hΘ) hT hS

end SubmoduleAndSubalgebraStability

/-! ### Section 4: Dual Quotient Filtration Isomorphisms on `W →₀ R` -/

section QuotientAndSubmoduleEquivs

variable {W : Type*}

private noncomputable def subtypeDomainLin (R : Type*) [CommSemiring R] (S : Set W) :
    (W →₀ R) →ₗ[R] (S →₀ R) where
  toFun := Finsupp.subtypeDomain (· ∈ S)
  map_add' _ _ := Finsupp.subtypeDomain_add
  map_smul' _ _ := by ext; rfl

private lemma subtypeDomainLin_apply {R : Type*} [CommSemiring R] (S : Set W)
    (f : W →₀ R) (w : S) : subtypeDomainLin R S f w = f w.1 := by rfl

private lemma subtypeDomainLin_mapDomain_val {R : Type*} [CommSemiring R] (S : Set W)
    (g : S →₀ R) : subtypeDomainLin R S (Finsupp.mapDomain Subtype.val g) = g := by
  ext w; change Finsupp.mapDomain Subtype.val g (Subtype.val w) = g w
  rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]

private lemma mapDomain_val_subtypeDomainLin {R : Type*} [CommSemiring R] {S : Set W}
    {f : W →₀ R} (hf : ∀ w, f w ≠ 0 → w ∈ S) :
    Finsupp.mapDomain Subtype.val (subtypeDomainLin R S f) = f := by
  classical
  ext w; by_cases hw : w ∈ S
  · change Finsupp.mapDomain Subtype.val (subtypeDomainLin R S f) (Subtype.val ⟨w, hw⟩) = f w
    rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective, subtypeDomainLin_apply]
  · rw [show f w = 0 by by_contra h; exact hw (hf w h)]
    exact Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hw)

private lemma subtypeDomainLin_surjective (R : Type*) [CommSemiring R] (S : Set W) :
    Function.Surjective (subtypeDomainLin R S) :=
  fun g ↦ ⟨Finsupp.mapDomain Subtype.val g, subtypeDomainLin_mapDomain_val S g⟩

private lemma ker_subtypeDomainLin_eq_compl {R : Type*} [CommSemiring R] (U : Set W) :
    LinearMap.ker (subtypeDomainLin R Uᶜ) = heckeZeroUpperSubmodule R U := by
  ext f; simp only [LinearMap.mem_ker, mem_heckeZeroUpperSubmodule_iff]
  exact ⟨fun hf w hw ↦ by by_contra hUw; exact hw (congrArg (fun g : ↥Uᶜ →₀ R ↦ g ⟨w, hUw⟩) hf),
    fun hf ↦ by ext ⟨w, hw⟩; by_contra hne; exact hw (hf w hne)⟩

private lemma ker_subtypeDomainLin_eq_coideal {R : Type*} [CommSemiring R] (Θ : Set W) :
    LinearMap.ker (subtypeDomainLin R Θ) = heckeZeroUpperSubmodule R Θᶜ := by
  ext f; simp only [LinearMap.mem_ker, mem_heckeZeroUpperSubmodule_iff, Set.mem_compl_iff]
  exact ⟨fun hf w hw hΘ ↦ hw (congrArg (fun g : ↥Θ →₀ R ↦ g ⟨w, hΘ⟩) hf),
    fun hf ↦ by ext ⟨w, hw⟩; by_contra hne; exact hf w hne hw⟩

private noncomputable def setSubmoduleEquivFinsupp (R : Type*) [CommRing R] (S : Set W) :
    heckeZeroUpperSubmodule R S ≃ₗ[R] (S →₀ R) :=
  LinearEquiv.ofLinearMap ((subtypeDomainLin R S).comp (heckeZeroUpperSubmodule R S).subtype)
    (LinearMap.codRestrict (heckeZeroUpperSubmodule R S) (Finsupp.lmapDomain R R Subtype.val)
      fun g ↦ by
        classical
        rw [mem_heckeZeroUpperSubmodule_iff]; intro u hu
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp
          (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hu))
        exact w.2)
    (LinearMap.ext fun g ↦ subtypeDomainLin_mapDomain_val S g)
    (LinearMap.ext fun x ↦ Subtype.ext
      (mapDomain_val_subtypeDomainLin (mem_heckeZeroUpperSubmodule_iff.mp x.2)))

private lemma setSubmoduleEquivFinsupp_apply (R : Type*) [CommRing R] (S : Set W)
    (x : heckeZeroUpperSubmodule R S) (w : S) :
    setSubmoduleEquivFinsupp R S x w = x.1 w.1 := by rfl

private lemma setSubmoduleEquivFinsupp_symm_single (R : Type*) [CommRing R] (S : Set W)
    (w : S) (r : R) :
    ((setSubmoduleEquivFinsupp R S).symm (Finsupp.single w r) : W →₀ R) =
      Finsupp.single w.1 r := by
  change Finsupp.mapDomain Subtype.val (Finsupp.single w r) = _; rw [Finsupp.mapDomain_single]

private lemma quotSubtypeDomain_symm_single {R : Type*} [CommRing R] {S U : Set W}
    (hker : LinearMap.ker (subtypeDomainLin R S) = heckeZeroUpperSubmodule R U)
    (w : S) (r : R) :
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective (subtypeDomainLin R S)
        (subtypeDomainLin_surjective R S))).symm (Finsupp.single w r) =
      Submodule.Quotient.mk (Finsupp.single w.1 r) := by
  classical
  let e := (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective (subtypeDomainLin R S) (subtypeDomainLin_surjective R S))
  apply e.injective; rw [LinearEquiv.apply_symm_apply]; ext u
  change Finsupp.single w r u = subtypeDomainLin R S (Finsupp.single w.1 r) u
  rw [subtypeDomainLin_apply, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h : w = u
  · subst h; simp
  · have hne : w.1 ≠ u.1 := fun hv ↦ h (Subtype.ext hv); simp only [h, hne, ↓reduceIte]

/-- Canonical `R`-linear equivalence `(W →₀ R) ⧸ heckeZeroUpperSubmodule R U ≃ₗ[R] (↥Uᶜ →₀ R)`. -/
noncomputable def heckeZeroUpperQuotientEquivFinsupp (R : Type*) [CommRing R] (U : Set W) :
    ((W →₀ R) ⧸ heckeZeroUpperSubmodule R U) ≃ₗ[R] ({w : W // w ∈ Uᶜ} →₀ R) :=
  (Submodule.quotEquivOfEq _ _ (ker_subtypeDomainLin_eq_compl U).symm).trans
    (LinearMap.quotKerEquivOfSurjective (subtypeDomainLin R Uᶜ) (subtypeDomainLin_surjective R Uᶜ))

/-- Action of `heckeZeroUpperQuotientEquivFinsupp R U` on a quotient class. -/
@[simp]
theorem heckeZeroUpperQuotientEquivFinsupp_mk (R : Type*) [CommRing R] (U : Set W)
    (f : W →₀ R) (w : {w : W // w ∈ Uᶜ}) :
    heckeZeroUpperQuotientEquivFinsupp R U (Submodule.Quotient.mk f) w = f w.1 := by rfl

/-- Inverse of `heckeZeroUpperQuotientEquivFinsupp R U` on `Finsupp.single w r`. -/
@[simp]
theorem heckeZeroUpperQuotientEquivFinsupp_symm_single (R : Type*) [CommRing R] (U : Set W)
    (w : {w : W // w ∈ Uᶜ}) (r : R) :
    (heckeZeroUpperQuotientEquivFinsupp R U).symm (Finsupp.single w r) =
      Submodule.Quotient.mk (Finsupp.single w.1 r) :=
  quotSubtypeDomain_symm_single (ker_subtypeDomainLin_eq_compl U) w r

/-- Canonical `R`-linear equivalence `(W →₀ R) ⧸ heckeZeroUpperSubmodule R Θᶜ ≃ₗ[R] (Θ →₀ R)`. -/
noncomputable def heckeZeroCoidealQuotientEquivFinsupp (R : Type*) [CommRing R] (Θ : Set W) :
    ((W →₀ R) ⧸ heckeZeroUpperSubmodule R Θᶜ) ≃ₗ[R] (Θ →₀ R) :=
  (Submodule.quotEquivOfEq _ _ (ker_subtypeDomainLin_eq_coideal Θ).symm).trans
    (LinearMap.quotKerEquivOfSurjective (subtypeDomainLin R Θ) (subtypeDomainLin_surjective R Θ))

/-- Action of `heckeZeroCoidealQuotientEquivFinsupp R Θ` on a quotient class. -/
@[simp]
theorem heckeZeroCoidealQuotientEquivFinsupp_mk (R : Type*) [CommRing R] (Θ : Set W)
    (f : W →₀ R) (w : Θ) :
    heckeZeroCoidealQuotientEquivFinsupp R Θ (Submodule.Quotient.mk f) w = f w.1 := by rfl

/-- Inverse of `heckeZeroCoidealQuotientEquivFinsupp R Θ` on `Finsupp.single w r`. -/
@[simp]
theorem heckeZeroCoidealQuotientEquivFinsupp_symm_single (R : Type*) [CommRing R] (Θ : Set W)
    (w : Θ) (r : R) :
    (heckeZeroCoidealQuotientEquivFinsupp R Θ).symm (Finsupp.single w r) =
      Submodule.Quotient.mk (Finsupp.single w.1 r) :=
  quotSubtypeDomain_symm_single (ker_subtypeDomainLin_eq_coideal Θ) w r

/-- Surjective quotient projection `((W →₀ R) ⧸ U(Θ₂ᶜ)) →ₗ[R] ((W →₀ R) ⧸ U(Θ₁ᶜ))` for
`Θ₁ ⊆ Θ₂`. -/
noncomputable def heckeZeroCoidealFactor (R : Type*) [CommRing R] {Θ₁ Θ₂ : Set W}
    (hsub : Θ₁ ⊆ Θ₂) :
    ((W →₀ R) ⧸ heckeZeroUpperSubmodule R Θ₂ᶜ) →ₗ[R]
      ((W →₀ R) ⧸ heckeZeroUpperSubmodule R Θ₁ᶜ) :=
  Submodule.factor (heckeZeroUpperSubmodule_mono (Set.compl_subset_compl.mpr hsub))

/-- Evaluation of `heckeZeroCoidealFactor R hsub` on quotient classes. -/
@[simp]
theorem heckeZeroCoidealFactor_mk (R : Type*) [CommRing R] {Θ₁ Θ₂ : Set W} (hsub : Θ₁ ⊆ Θ₂)
    (f : W →₀ R) :
    heckeZeroCoidealFactor R hsub (Submodule.Quotient.mk f) = Submodule.Quotient.mk f := by rfl

/-- `heckeZeroCoidealFactor R hsub` is surjective. -/
theorem heckeZeroCoidealFactor_surjective (R : Type*) [CommRing R] {Θ₁ Θ₂ : Set W}
    (hsub : Θ₁ ⊆ Θ₂) : Function.Surjective (heckeZeroCoidealFactor R hsub) :=
  Submodule.factor_surjective (heckeZeroUpperSubmodule_mono (Set.compl_subset_compl.mpr hsub))

/-- Functoriality of `heckeZeroCoidealFactor` along nested subsets `Θ₁ ⊆ Θ₂ ⊆ Θ₃`. -/
theorem heckeZeroCoidealFactor_comp (R : Type*) [CommRing R] {Θ₁ Θ₂ Θ₃ : Set W}
    (h₁₂ : Θ₁ ⊆ Θ₂) (h₂₃ : Θ₂ ⊆ Θ₃) :
    (heckeZeroCoidealFactor R h₁₂).comp (heckeZeroCoidealFactor R h₂₃) =
      heckeZeroCoidealFactor R (h₁₂.trans h₂₃) :=
  Submodule.factor_comp (heckeZeroUpperSubmodule_mono (Set.compl_subset_compl.mpr h₂₃))
    (heckeZeroUpperSubmodule_mono (Set.compl_subset_compl.mpr h₁₂))

private noncomputable def coidealStepMap (R : Type*) [CommRing R] (Θ₁ Θ₂ : Set W) :
    heckeZeroUpperSubmodule R Θ₁ᶜ →ₗ[R] (↥(Θ₂ \ Θ₁) →₀ R) :=
  (subtypeDomainLin R (Θ₂ \ Θ₁)).comp (heckeZeroUpperSubmodule R Θ₁ᶜ).subtype

private lemma coidealStepMap_surjective (R : Type*) [CommRing R] (Θ₁ Θ₂ : Set W) :
    Function.Surjective (coidealStepMap (W := W) R Θ₁ Θ₂) := by
  classical
  intro g
  have hf : Finsupp.mapDomain Subtype.val g ∈ heckeZeroUpperSubmodule R Θ₁ᶜ := by
    rw [mem_heckeZeroUpperSubmodule_iff]; intro u hu
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hu))
    exact w.2.2
  exact ⟨⟨Finsupp.mapDomain Subtype.val g, hf⟩, subtypeDomainLin_mapDomain_val (Θ₂ \ Θ₁) g⟩

private lemma ker_coidealStepMap (R : Type*) [CommRing R] (Θ₁ Θ₂ : Set W) :
    LinearMap.ker (coidealStepMap (W := W) R Θ₁ Θ₂) =
      (heckeZeroUpperSubmodule R Θ₂ᶜ).comap (heckeZeroUpperSubmodule R Θ₁ᶜ).subtype := by
  ext x; simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
    mem_heckeZeroUpperSubmodule_iff]
  exact ⟨fun hx u hu hu₂ ↦ hu (congrArg (fun f : ↥(Θ₂ \ Θ₁) →₀ R ↦
    f ⟨u, ⟨hu₂, mem_heckeZeroUpperSubmodule_iff.mp x.2 u hu⟩⟩) hx),
    fun hx ↦ by ext ⟨u, hu₂, _⟩; by_contra hne; exact hx u hne hu₂⟩

/-- `heckeZeroUpperSubmodule R Θ` and `heckeZeroUpperSubmodule R Θᶜ` are complementary. -/
theorem isCompl_heckeZeroUpperSubmodule_compl (R : Type*) [CommSemiring R] (Θ : Set W) :
    IsCompl (heckeZeroUpperSubmodule R Θ) (heckeZeroUpperSubmodule R Θᶜ) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff]; ext f
    simp only [Submodule.mem_inf, mem_heckeZeroUpperSubmodule_iff, Submodule.mem_bot]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ by ext w; by_contra hw; exact h₂ w hw (h₁ w hw),
      fun h ↦ by subst h; simp⟩
  · rw [codisjoint_iff, eq_top_iff]; intro f _; rw [← Finsupp.sum_single f]
    refine Submodule.sum_mem _ fun w _ ↦ if hw : w ∈ Θ then
      Submodule.mem_sup_left (single_mem_heckeZeroUpperSubmodule hw (f w))
      else Submodule.mem_sup_right (single_mem_heckeZeroUpperSubmodule hw (f w))

end QuotientAndSubmoduleEquivs

section DualQuotientFiltrationIsomorphisms

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private def leftTranslateSetEquiv {w₀ : W} (hw₀ : cs.IsLongest w₀) (Θ : Set W) :
    (w₀ • Θ : Set W) ≃ Θ where
  toFun u := ⟨longestDual w₀ u.1, by
    have hu := u.2
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, hw₀.inv_eq, ← longestDual_apply] at hu
    exact hu⟩
  invFun w := ⟨longestDual w₀ w.1, Set.mem_smul_set.mpr
    ⟨w.1, w.2, (longestDual_apply w₀ w.1).symm⟩⟩
  left_inv u := Subtype.ext (longestDual_longestDual hw₀ u.1)
  right_inv w := Subtype.ext (longestDual_longestDual hw₀ w.1)

/-- Canonical `R`-linear isomorphism `heckeZeroUpperSubmodule R (w₀ • Θ) ≃ₗ[R] (Θ →₀ R)`. -/
noncomputable def heckeZeroDualSubmoduleEquivFinsupp {R : Type*} [CommRing R] {w₀ : W}
    (hw₀ : cs.IsLongest w₀) (Θ : Set W) :
    heckeZeroUpperSubmodule R (w₀ • Θ) ≃ₗ[R] (Θ →₀ R) :=
  (setSubmoduleEquivFinsupp R (w₀ • Θ)).trans
    (Finsupp.domLCongr (leftTranslateSetEquiv cs hw₀ Θ))

/-- Coordinate evaluation of `heckeZeroDualSubmoduleEquivFinsupp cs hw₀ Θ`. -/
@[simp]
theorem heckeZeroDualSubmoduleEquivFinsupp_apply {R : Type*} [CommRing R] {w₀ : W}
    (hw₀ : cs.IsLongest w₀) (Θ : Set W)
    (x : heckeZeroUpperSubmodule R (w₀ • Θ)) (w : Θ) :
    heckeZeroDualSubmoduleEquivFinsupp cs hw₀ Θ x w = x.1 (longestDual w₀ w.1) := by
  rw [heckeZeroDualSubmoduleEquivFinsupp, LinearEquiv.trans_apply, Finsupp.domLCongr_apply]
  exact (Finsupp.equivMapDomain_apply _ _ w).trans (setSubmoduleEquivFinsupp_apply _ _ x _)

/-- Inverse of `heckeZeroDualSubmoduleEquivFinsupp cs hw₀ Θ` on `Finsupp.single w r`. -/
@[simp]
theorem heckeZeroDualSubmoduleEquivFinsupp_symm_single {R : Type*} [CommRing R] {w₀ : W}
    (hw₀ : cs.IsLongest w₀) (Θ : Set W) (w : Θ) (r : R) :
    ((heckeZeroDualSubmoduleEquivFinsupp cs hw₀ Θ).symm (Finsupp.single w r) : W →₀ R) =
      Finsupp.single (longestDual w₀ w.1) r := by
  rw [heckeZeroDualSubmoduleEquivFinsupp, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    Finsupp.domLCongr_symm, Finsupp.domLCongr_single]; exact setSubmoduleEquivFinsupp_symm_single ..

/-- Canonical `R`-linear isomorphism `U(w₀ • Θ) ≃ₗ[R] ((W →₀ R) ⧸ U(Θᶜ))`. -/
noncomputable def heckeZeroDualSubmoduleEquivQuotient {R : Type*} [CommRing R] {w₀ : W}
    (hw₀ : cs.IsLongest w₀) (Θ : Set W) :
    heckeZeroUpperSubmodule R (w₀ • Θ) ≃ₗ[R]
      ((W →₀ R) ⧸ heckeZeroUpperSubmodule R Θᶜ) :=
  (heckeZeroDualSubmoduleEquivFinsupp cs hw₀ Θ).trans
    (heckeZeroCoidealQuotientEquivFinsupp R Θ).symm

/-- Action of `heckeZeroDualSubmoduleEquivQuotient` on dual basis vectors: `e_{w₀ w} ↦ [e_w]`. -/
theorem heckeZeroDualSubmoduleEquivQuotient_single {R : Type*} [CommRing R] {w₀ : W}
    (hw₀ : cs.IsLongest w₀) (Θ : Set W) {w : W} (hw : w ∈ Θ) (r : R) :
    heckeZeroDualSubmoduleEquivQuotient cs hw₀ Θ
        ⟨Finsupp.single (longestDual w₀ w) r,
          single_mem_heckeZeroUpperSubmodule
            (Set.mem_smul_set.mpr ⟨w, hw, (longestDual_apply w₀ w).symm⟩) r⟩ =
      Submodule.Quotient.mk (Finsupp.single w r) := by
  have h1 : (heckeZeroDualSubmoduleEquivFinsupp cs hw₀ Θ).symm (Finsupp.single ⟨w, hw⟩ r) =
      ⟨Finsupp.single (longestDual w₀ w) r, single_mem_heckeZeroUpperSubmodule
        (Set.mem_smul_set.mpr ⟨w, hw, (longestDual_apply w₀ w).symm⟩) r⟩ :=
    Subtype.ext (heckeZeroDualSubmoduleEquivFinsupp_symm_single cs hw₀ Θ ⟨w, hw⟩ r)
  rw [heckeZeroDualSubmoduleEquivQuotient, LinearEquiv.trans_apply, ← h1,
    LinearEquiv.apply_symm_apply, heckeZeroCoidealQuotientEquivFinsupp_symm_single]

private noncomputable def mapQSubalgebraHom {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (P : Submodule R M) (A : Subalgebra R (Module.End R M))
    (hinv : ∀ T ∈ A, Submodule.map T P ≤ P) : A →ₐ[R] Module.End R (M ⧸ P) where
  toFun T := P.mapQ P T.1 (Submodule.map_le_iff_le_comap.mp (hinv T.1 T.2))
  map_one' := by ext _; simp [one_apply_eq_self]
  map_mul' _ _ := by ext _; simp [mul_apply_eq_comp]
  map_zero' := by ext _; simp
  map_add' _ _ := by ext _; simp
  commutes' _ := by ext _; simp [Algebra.algebraMap_eq_smul_one, one_apply_eq_self]

/-- Induced `R`-algebra action of the left `0`-Hecke subalgebra on `(W →₀ R) ⧸ U`. -/
noncomputable def heckeZeroQuotientLeftHom {R : Type*} [CommRing R] {U : Set W}
    (hU : IsBruhatUpperSet cs U) :
    Algebra.adjoin R (Set.range (heckeZeroLeftPi cs R)) →ₐ[R]
      Module.End R ((W →₀ R) ⧸ heckeZeroUpperSubmodule R U) :=
  mapQSubalgebraHom _ _ fun _ hT _ ⟨_, hf, h⟩ ↦
    h ▸ heckeZeroLeftSubalgebra_mem_heckeZeroUpperSubmodule cs hU hT hf

/-- Evaluation of `heckeZeroQuotientLeftHom cs hU T` on a quotient class. -/
@[simp]
theorem heckeZeroQuotientLeftHom_apply_mk {R : Type*} [CommRing R] {U : Set W}
    (hU : IsBruhatUpperSet cs U) (T : Algebra.adjoin R (Set.range (heckeZeroLeftPi cs R)))
    (f : W →₀ R) :
    heckeZeroQuotientLeftHom cs hU T (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (T.1 f) := by rfl

/-- Induced `R`-algebra action of the right `0`-Hecke subalgebra on `(W →₀ R) ⧸ U`. -/
noncomputable def heckeZeroQuotientRightHom {R : Type*} [CommRing R] {U : Set W}
    (hU : IsBruhatUpperSet cs U) :
    Algebra.adjoin R (Set.range (heckeZeroRightPi cs R)) →ₐ[R]
      Module.End R ((W →₀ R) ⧸ heckeZeroUpperSubmodule R U) :=
  mapQSubalgebraHom _ _ fun _ hS _ ⟨_, hf, h⟩ ↦
    h ▸ heckeZeroRightSubalgebra_mem_heckeZeroUpperSubmodule cs hU hS hf

/-- Evaluation of `heckeZeroQuotientRightHom cs hU S` on a quotient class. -/
@[simp]
theorem heckeZeroQuotientRightHom_apply_mk {R : Type*} [CommRing R] {U : Set W}
    (hU : IsBruhatUpperSet cs U) (S : Algebra.adjoin R (Set.range (heckeZeroRightPi cs R)))
    (f : W →₀ R) :
    heckeZeroQuotientRightHom cs hU S (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (S.1 f) := by rfl

/-- `heckeZeroCoidealFactor` intertwines the left `0`-Hecke quotient actions for `Θ₁ ⊆ Θ₂`. -/
theorem heckeZeroCoidealFactor_intertwines_quotientLeft {R : Type*} [CommRing R]
    {Θ₁ Θ₂ : Set W} (h₁ : IsBruhatIdeal cs Θ₁) (h₂ : IsBruhatIdeal cs Θ₂) (hsub : Θ₁ ⊆ Θ₂)
    (T : Algebra.adjoin R (Set.range (heckeZeroLeftPi cs R)))
    (q : (W →₀ R) ⧸ heckeZeroUpperSubmodule R Θ₂ᶜ) :
    heckeZeroCoidealFactor R hsub
        (heckeZeroQuotientLeftHom cs ((isBruhatUpperSet_compl_iff cs).mpr h₂) T q) =
      heckeZeroQuotientLeftHom cs ((isBruhatUpperSet_compl_iff cs).mpr h₁) T
        (heckeZeroCoidealFactor R hsub q) := by
  obtain ⟨f, rfl⟩ := (heckeZeroUpperSubmodule R Θ₂ᶜ).mkQ_surjective q; rfl

private noncomputable def dualStepMap {R : Type*} [CommRing R] {w₀ : W} (Θ₁ Θ₂ : Set W) :
    heckeZeroUpperSubmodule R (w₀ • Θ₂) →ₗ[R] (↥(Θ₂ \ Θ₁) →₀ R) :=
  (subtypeDomainLin R (Θ₂ \ Θ₁)).comp
    ((Finsupp.lmapDomain R R (longestDual w₀)).comp
      (heckeZeroUpperSubmodule R (w₀ • Θ₂)).subtype)

private lemma dualStepMap_surjective {R : Type*} [CommRing R] {w₀ : W} (hw₀ : cs.IsLongest w₀)
    (Θ₁ Θ₂ : Set W) : Function.Surjective (dualStepMap (R := R) (w₀ := w₀) Θ₁ Θ₂) := by
  classical
  intro g
  let f : W →₀ R := Finsupp.mapDomain (fun w : ↥(Θ₂ \ Θ₁) ↦ longestDual w₀ w.1) g
  have hf : f ∈ heckeZeroUpperSubmodule R (w₀ • Θ₂) := by
    rw [mem_heckeZeroUpperSubmodule_iff]; intro u hu
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hu))
    exact Set.mem_smul_set.mpr ⟨w.1, w.2.1, (longestDual_apply w₀ w.1).symm⟩
  refine ⟨⟨f, hf⟩, ?_⟩; ext w; change (Finsupp.mapDomain (longestDual w₀) f) w.1 = g w
  dsimp only [f]; rw [← Finsupp.mapDomain_comp, show longestDual w₀ ∘
    (fun t : ↥(Θ₂ \ Θ₁) ↦ longestDual w₀ t.1) = Subtype.val from
      funext fun t ↦ longestDual_longestDual hw₀ t.1]
  change Finsupp.mapDomain Subtype.val g (Subtype.val w) = g w
  rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]

private lemma ker_dualStepMap {R : Type*} [CommRing R] {w₀ : W} (hw₀ : cs.IsLongest w₀)
    (Θ₁ Θ₂ : Set W) :
    LinearMap.ker (dualStepMap (R := R) (w₀ := w₀) Θ₁ Θ₂) =
      (heckeZeroUpperSubmodule R (w₀ • Θ₁)).comap
        (heckeZeroUpperSubmodule R (w₀ • Θ₂)).subtype := by
  have hinj : Function.Injective (longestDual w₀) := (longestDualEquiv hw₀).injective
  ext x; simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
    mem_heckeZeroUpperSubmodule_iff]
  constructor
  · intro hx u hu
    have hu' := mem_heckeZeroUpperSubmodule_iff.mp x.2 u hu
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, hw₀.inv_eq] at hu' ⊢
    by_contra hv₁
    have h0 : (Finsupp.mapDomain (longestDual w₀) x.1) (w₀ * u) = 0 :=
      congrArg (fun f : ↥(Θ₂ \ Θ₁) →₀ R ↦ f ⟨w₀ * u, ⟨hu', hv₁⟩⟩) hx
    rw [← longestDual_apply w₀ u, Finsupp.mapDomain_apply_of_injective hinj] at h0
    exact hu h0
  · intro hx; ext ⟨v, _, hv₁⟩; change (Finsupp.mapDomain (longestDual w₀) x.1) v = 0
    conv_lhs => rw [← longestDual_longestDual hw₀ v]
    rw [Finsupp.mapDomain_apply_of_injective hinj]; by_contra hne
    have hmem := hx (longestDual w₀ v) hne
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, hw₀.inv_eq, longestDual_apply,
      hw₀.mul_mul_cancel_left] at hmem
    exact hv₁ hmem

/-- Canonical isomorphism `U(w₀ • Θ₂) / U(w₀ • Θ₁) ≃ₗ[R] U(Θ₁ᶜ) / U(Θ₂ᶜ)`. -/
noncomputable def heckeZeroFiltrationStepEquivDualStep {R : Type*} [CommRing R] {w₀ : W}
    (hw₀ : cs.IsLongest w₀) (Θ₁ Θ₂ : Set W) :
    (heckeZeroUpperSubmodule R (w₀ • Θ₂) ⧸
      ((heckeZeroUpperSubmodule R (w₀ • Θ₁)).comap
        (heckeZeroUpperSubmodule R (w₀ • Θ₂)).subtype)) ≃ₗ[R]
    (heckeZeroUpperSubmodule R Θ₁ᶜ ⧸
      ((heckeZeroUpperSubmodule R Θ₂ᶜ).comap
        (heckeZeroUpperSubmodule R Θ₁ᶜ).subtype)) :=
  ((Submodule.quotEquivOfEq _ _ (ker_dualStepMap cs hw₀ Θ₁ Θ₂).symm).trans
    (LinearMap.quotKerEquivOfSurjective (dualStepMap (R := R) (w₀ := w₀) Θ₁ Θ₂)
      (dualStepMap_surjective cs hw₀ Θ₁ Θ₂))).trans
    (((Submodule.quotEquivOfEq _ _ (ker_coidealStepMap R Θ₁ Θ₂).symm).trans
      (LinearMap.quotKerEquivOfSurjective (coidealStepMap R Θ₁ Θ₂)
        (coidealStepMap_surjective R Θ₁ Θ₂))).symm)

/-- For `Θ₁ ⊆ Θ₂`, `U(w₀ • Θ₂) / U(w₀ • Θ₁)` is `R`-linearly isomorphic to
`LinearMap.ker (heckeZeroCoidealFactor R hsub)`. -/
noncomputable def heckeZeroDualStepEquivKerFactor {R : Type*} [CommRing R] {w₀ : W}
    (hw₀ : cs.IsLongest w₀) {Θ₁ Θ₂ : Set W} (hsub : Θ₁ ⊆ Θ₂) :
    (heckeZeroUpperSubmodule R (w₀ • Θ₂) ⧸
      ((heckeZeroUpperSubmodule R (w₀ • Θ₁)).comap
        (heckeZeroUpperSubmodule R (w₀ • Θ₂)).subtype)) ≃ₗ[R]
    LinearMap.ker (heckeZeroCoidealFactor R hsub) := by
  let φ := (heckeZeroUpperSubmodule R Θ₂ᶜ).mkQ.comp (heckeZeroUpperSubmodule R Θ₁ᶜ).subtype
  have hker : LinearMap.ker φ =
      (heckeZeroUpperSubmodule R Θ₂ᶜ).comap (heckeZeroUpperSubmodule R Θ₁ᶜ).subtype := by
    ext; simp [φ]
  have hrange : LinearMap.range φ = LinearMap.ker (heckeZeroCoidealFactor R hsub) := by
    ext q; obtain ⟨f, rfl⟩ := (heckeZeroUpperSubmodule R Θ₂ᶜ).mkQ_surjective q
    simp only [LinearMap.mem_range, LinearMap.mem_ker, heckeZeroCoidealFactor_mk,
      Submodule.Quotient.mk_eq_zero, φ, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mkQ_apply]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hf1 ↦ ⟨⟨f, hf1⟩, rfl⟩⟩
    have hdiff : x.1 - f ∈ heckeZeroUpperSubmodule R Θ₂ᶜ := by
      simpa [sub_eq_zero] using (Submodule.Quotient.eq (p := heckeZeroUpperSubmodule R Θ₂ᶜ)).mp hx
    simpa only [sub_sub_cancel] using Submodule.sub_mem _ x.2
      (heckeZeroUpperSubmodule_mono (Set.compl_subset_compl.mpr hsub) hdiff)
  exact (heckeZeroFiltrationStepEquivDualStep cs hw₀ Θ₁ Θ₂).trans
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (φ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange)))

/-- For a balanced Bruhat ideal `Θ`, the dual submodule `U(w₀ • Θ)` coincides with `U(Θᶜ)`. -/
theorem heckeZeroDualSubmodule_eq_coidealSubmodule_of_balanced {R : Type*} [CommSemiring R]
    {w₀ : W} {Θ : Set W} (hbal : IsBalancedBruhatIdeal cs w₀ Θ) :
    heckeZeroUpperSubmodule R (w₀ • Θ) = heckeZeroUpperSubmodule R Θᶜ :=
  congrArg (heckeZeroUpperSubmodule R) (leftTranslateSet_balanced_eq_compl hbal)

/-- For a balanced Bruhat ideal `Θ`, `U(w₀ • Θ)` is isomorphic to `(W →₀ R) ⧸ U(w₀ • Θ)`. -/
noncomputable def heckeZeroBalancedSubmoduleEquivQuotient {R : Type*} [CommRing R] {w₀ : W}
    (hw₀ : cs.IsLongest w₀) {Θ : Set W} (hbal : IsBalancedBruhatIdeal cs w₀ Θ) :
    heckeZeroUpperSubmodule R (w₀ • Θ) ≃ₗ[R]
      ((W →₀ R) ⧸ heckeZeroUpperSubmodule R (w₀ • Θ)) :=
  (heckeZeroDualSubmoduleEquivQuotient cs hw₀ Θ).trans
    (Submodule.quotEquivOfEq _ _
      (heckeZeroDualSubmodule_eq_coidealSubmodule_of_balanced cs hbal).symm)

/-- For a balanced Bruhat ideal `Θ`, `U(Θ)` and `U(w₀ • Θ)` are complementary in `W →₀ R`. -/
theorem isCompl_heckeZeroDualSubmodule_of_balanced {R : Type*} [CommSemiring R] {w₀ : W}
    {Θ : Set W} (hbal : IsBalancedBruhatIdeal cs w₀ Θ) :
    IsCompl (heckeZeroUpperSubmodule R Θ)
      (heckeZeroUpperSubmodule R (w₀ • Θ)) := by
  rw [heckeZeroDualSubmodule_eq_coidealSubmodule_of_balanced cs hbal]
  exact isCompl_heckeZeroUpperSubmodule_compl R Θ

end DualQuotientFiltrationIsomorphisms

/-! ### Section 5: Non-Degenerate Concrete Witness on `S₃` -/

section ConcreteWitness

/-- Non-degenerate `S₃` witness over `ℤ` for `0`-Hecke relations, Bruhat cover reversal,
upper-set submodule invariance, and balanced-ideal self-duality on `Equiv.Perm (Fin 3) →₀ ℤ`. -/
example :
    let cs := TauCeti.permCoxeterSystem 3
    let w₀ : Equiv.Perm (Fin 3) := Fin.revPerm
    let i : Fin 2 := ⟨0, by decide⟩
    let U : Set (Equiv.Perm (Fin 3)) := w₀ • lengthBruhatIdeal cs 1
    heckeZeroLeftPi cs ℤ i * heckeZeroLeftPi cs ℤ i = heckeZeroLeftPi cs ℤ i ∧
      heckeZeroLeftPi cs ℤ i (Finsupp.single 1 1) ≠ Finsupp.single 1 1 ∧
      heckeZeroLeftBar cs ℤ i * heckeZeroLeftBar cs ℤ i = -heckeZeroLeftBar cs ℤ i ∧
      cs.heckeLeftMatrix (0 : ℤ) i * cs.heckeLeftMatrix 0 i = -cs.heckeLeftMatrix 0 i ∧
      cs.BruhatCovBy (longestDual w₀ (cs.simple i)) (longestDual w₀ 1) ∧
      IsBruhatUpperSet cs U ∧ w₀ ∈ U ∧ (1 : Equiv.Perm (Fin 3)) ∉ U ∧
      Submodule.map (heckeZeroLeftPi cs ℤ i) (heckeZeroUpperSubmodule ℤ U) ≤
        heckeZeroUpperSubmodule ℤ U ∧
      cs.IsLongest w₀ ∧ IsBalancedBruhatIdeal cs w₀ (lengthBruhatIdeal cs 1) ∧
      heckeZeroUpperSubmodule ℤ U = heckeZeroUpperSubmodule ℤ (lengthBruhatIdeal cs 1)ᶜ ∧
      Nonempty (heckeZeroUpperSubmodule ℤ U ≃ₗ[ℤ]
        ((Equiv.Perm (Fin 3) →₀ ℤ) ⧸ heckeZeroUpperSubmodule ℤ U)) := by
  dsimp only; set cs := TauCeti.permCoxeterSystem 3
  set w₀ : Equiv.Perm (Fin 3) := Fin.revPerm; set i : Fin 2 := ⟨0, by decide⟩
  have hw₀ : cs.IsLongest w₀ := Equiv.Perm.isLongest_revPerm 3
  have hlen : cs.length w₀ = 3 := by rw [Equiv.Perm.length_revPerm 3]; decide
  have hbal : IsBalancedBruhatIdeal cs w₀ (lengthBruhatIdeal cs 1) :=
    isBalancedBruhatIdeal_lengthBruhatIdeal_of_odd hw₀ (m := 1) (by omega)
  have hne : heckeZeroLeftPi cs ℤ i (Finsupp.single 1 1) ≠ Finsupp.single 1 1 := by
    rw [heckeZeroLeftPi_single, cs.demazureLeftStep_one]; intro heq
    have h1 := congrArg (fun f : Equiv.Perm (Fin 3) →₀ ℤ ↦ f 1) heq
    simp only [Finsupp.single_eq_same] at h1
    rw [Finsupp.single_eq_of_ne (cs.simple_ne_one i).symm] at h1; omega
  have hU : IsBruhatUpperSet cs (w₀ • lengthBruhatIdeal cs 1) :=
    (isBruhatUpperSet_leftTranslateSet_iff hw₀).mpr (isBruhatIdeal_lengthBruhatIdeal cs 1)
  refine ⟨heckeZeroLeftPi_mul_self cs ℤ i, hne, heckeZeroLeftBar_mul_self cs ℤ i,
    heckeLeftMatrix_zero_mul_self cs ℤ i,
    (longestDual_bruhatAntiIso_cover hw₀).mpr (cs.bruhatCovBy_one_simple i), hU,
    Set.mem_smul_set.mpr ⟨1, by simp, by simp⟩,
    by rw [leftTranslateSet_balanced_eq_compl hbal]; simp,
    (bruhatUpperSet_heckeZeroInvariant cs hU i i).1, hw₀, hbal,
    heckeZeroDualSubmodule_eq_coidealSubmodule_of_balanced cs hbal,
    ⟨heckeZeroBalancedSubmoduleEquivQuotient cs hw₀ hbal⟩⟩

end ConcreteWitness

end PaperLib.GroupTheory.CoxeterHeckeBruhatInterop
