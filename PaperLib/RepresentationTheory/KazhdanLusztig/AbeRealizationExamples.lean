module

/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/

public import Mathlib.GroupTheory.Coxeter.Matrix
public import PaperLib.RepresentationTheory.KazhdanLusztig.AbeRealization

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Concrete Integral Abe Realizations in Types `A₁`, `A₂`, and `B₂`

This module constructs explicit, non-vacuous integral pre-realizations of finite Weyl groups in
types `A₁`, `A₂`, and `B₂` on free finite-rank `ℤ`-modules, and proves under standard Lean axioms
that they are faithful, reflection-stable Abe, and reflection-balanced.

## Main definitions

* `PaperLib.MonodromicSoergel.permFinAction`: standard permutation representation of
  `Equiv.Perm (Fin n)` on `Fin n → ℤ`.
* `PaperLib.MonodromicSoergel.a1Realization`: concrete faithful integral pre-realization of type
  `A₁` on `ℤ²`.
* `PaperLib.MonodromicSoergel.a2Realization`: concrete faithful integral pre-realization of type
  `A₂` on `ℤ³`.
* `PaperLib.MonodromicSoergel.b2Realization`: concrete faithful integral pre-realization of type
  `B₂` on `ℤ²`.

## Main results

* `PaperLib.MonodromicSoergel.a1Realization_isFaithful`,
  `PaperLib.MonodromicSoergel.a1Realization_isReflectionStableAbe`,
  `PaperLib.MonodromicSoergel.a1Realization_isReflectionBalanced`: faithfulness, reflection-stable
  Abe, and reflection-balanced theorems in type `A₁`.
* `PaperLib.MonodromicSoergel.a2Realization_isFaithful`,
  `PaperLib.MonodromicSoergel.a2Realization_isReflectionStableAbe`,
  `PaperLib.MonodromicSoergel.a2Realization_isReflectionBalanced`: faithfulness, reflection-stable
  Abe, and reflection-balanced theorems in type `A₂`.
* `PaperLib.MonodromicSoergel.b2Realization_isFaithful`,
  `PaperLib.MonodromicSoergel.b2Realization_isReflectionStableAbe`,
  `PaperLib.MonodromicSoergel.b2Realization_isReflectionBalanced`: faithfulness, reflection-stable
  Abe, and reflection-balanced theorems in type `B₂`.

## References

* Noriyuki Abe, *A bimodule description of the Hecke category*, Compos. Math. 157 (2021),
  no. 10, 2133–2159, doi:10.1112/s0010437x21007466.
* Ben Elias, Shotaro Makisumi, Ulrich Thiel, and Geordie Williamson,
  *Introduction to Soergel Bimodules*, Springer, Cham, 2020, doi:10.1007/978-3-030-48826-0.
* Ben Elias and Geordie Williamson, *Soergel calculus*, Represent. Theory 20 (2016), 295–374,
  doi:10.1090/ert/481.
* James E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge University Press, 1990,
  doi:10.1017/cbo9780511623646.
-/

public section

noncomputable section

open CoxeterSystem MonodromicSoergel TwoColorQuantum

namespace PaperLib.MonodromicSoergel

/-! ### Permutation representation on `Fin n → ℤ` -/

/-- Standard permutation representation of `Equiv.Perm (Fin n)` on `Fin n → ℤ`. -/
@[expose] def permFinAction (n : ℕ) : Equiv.Perm (Fin n) →* ((Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) where
  toFun σ :=
    { toFun := fun v i ↦ v (σ⁻¹ i)
      invFun := fun v i ↦ v (σ i)
      left_inv := fun v ↦ funext fun i ↦ by simp
      right_inv := fun v ↦ funext fun i ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext v i; simp
  map_mul' σ τ := by ext v i; simp [mul_inv_rev]

@[simp]
theorem permFinAction_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) (v : Fin n → ℤ) (i : Fin n) :
    permFinAction n σ v i = v (σ⁻¹ i) :=
  rfl

private lemma permFinAction_injective (n : ℕ) : Function.Injective (permFinAction n) := by
  intro σ τ h
  ext i
  by_contra hne
  have hv := congrArg
    (fun e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) ↦ e (Pi.single i (1 : ℤ)) (σ i)) h
  have h1 : (permFinAction n σ) (Pi.single i (1 : ℤ)) (σ i) =
      (Pi.single (M := fun _ ↦ ℤ) i (1 : ℤ)) (σ⁻¹ (σ i)) := by simp
  have h2 : (permFinAction n τ) (Pi.single i (1 : ℤ)) (σ i) =
      (Pi.single (M := fun _ ↦ ℤ) i (1 : ℤ)) (τ⁻¹ (σ i)) := by simp
  have hinv : σ⁻¹ (σ i) = i := by simp
  rw [h1, h2, hinv, Pi.single_eq_same, Pi.single_eq_of_ne] at hv
  · exact one_ne_zero hv
  · intro heq
    apply hne
    have hτ := congrArg τ heq
    exact congrArg Fin.val (by simpa using hτ)

/-! ### Type `A₁` integral realization on `ℤ²` -/

private lemma a1PermHom_liftable :
    (CoxeterMatrix.A 1).IsLiftable (fun _ : Fin 1 ↦ Equiv.swap (0 : Fin 2) 1) := by
  intro i j
  fin_cases i
  fin_cases j
  decide

private def a1PermHom : (CoxeterMatrix.A 1).Group →* Equiv.Perm (Fin 2) :=
  (CoxeterMatrix.A 1).toCoxeterSystem.lift
    ⟨fun _ ↦ Equiv.swap (0 : Fin 2) 1, a1PermHom_liftable⟩

/-- Concrete faithful integral realization of type `A₁` on `ℤ²`. -/
def a1Realization :
    CoxeterPreRealization (CoxeterMatrix.A 1).toCoxeterSystem ℤ (Fin 2 → ℤ) where
  free := inferInstance
  finite := inferInstance
  rep := (permFinAction 2).comp a1PermHom
  coroot _ := ![1, -1]
  root _ :=
    LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 ↦ ℤ) 0 -
      LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 ↦ ℤ) 1
  pair_self _ := by
    rw [LinearMap.sub_apply, LinearMap.proj_apply, LinearMap.proj_apply]
    norm_num
  simple_rep s v := by
    fin_cases s
    ext i
    simp only [MonoidHom.coe_comp, Function.comp_apply, a1PermHom,
      CoxeterSystem.lift_apply_simple, Pi.sub_apply, Pi.smul_apply, LinearMap.sub_apply,
      LinearMap.proj_apply, smul_eq_mul]
    fin_cases i <;>
      simp [permFinAction, Matrix.cons_val_zero, Matrix.cons_val_one]
  demazureSurj _ c := ⟨![c, 0], by simp⟩

private lemma a1Realization_rep_eq : a1Realization.rep = (permFinAction 2).comp a1PermHom :=
  rfl

@[simp]
theorem a1Realization_coroot (s : Fin 1) : a1Realization.coroot s = ![1, -1] := by
  rfl

@[simp]
theorem a1Realization_root (s : Fin 1) :
    a1Realization.root s =
      LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 ↦ ℤ) 0 -
        LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 ↦ ℤ) 1 := by
  rfl

/-- Action of the simple reflection of `A₁` on `ℤ²`. -/
theorem a1Realization_rep_simple (s : Fin 1) (v : Fin 2 → ℤ) :
    a1Realization.rep ((CoxeterMatrix.A 1).simple s) v = ![v 1, v 0] := by
  fin_cases s
  ext i
  rw [← CoxeterMatrix.toCoxeterSystem_simple, a1Realization.simple_rep,
    a1Realization_root, a1Realization_coroot]
  simp only [Pi.sub_apply, Pi.smul_apply, LinearMap.sub_apply, LinearMap.proj_apply, smul_eq_mul]
  fin_cases i <;> simp

private lemma a1Group_eq_one_or_simple (w : (CoxeterMatrix.A 1).Group) :
    w = 1 ∨ w = (CoxeterMatrix.A 1).toCoxeterSystem.simple 0 := by
  induction w using (CoxeterMatrix.A 1).toCoxeterSystem.simple_induction_left with
  | one => exact Or.inl rfl
  | mul_simple_left w i ih =>
    fin_cases i
    rcases ih with rfl | rfl
    · exact Or.inr (mul_one _)
    · exact Or.inl ((CoxeterMatrix.A 1).toCoxeterSystem.simple_mul_simple_self 0)

/-- The type `A₁` integral realization is faithful. -/
theorem a1Realization_isFaithful : a1Realization.IsFaithfulRealization := by
  rw [CoxeterPreRealization.isFaithfulRealization_iff, a1Realization_rep_eq]
  refine (permFinAction_injective 2).comp ?_
  have hne : a1PermHom ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) ≠ 1 := by
    simp only [a1PermHom]
    rw [CoxeterSystem.lift_apply_simple]
    decide
  intro x y hxy
  rcases a1Group_eq_one_or_simple x with rfl | rfl <;>
    rcases a1Group_eq_one_or_simple y with rfl | rfl
  · rfl
  · exact absurd (by simpa using hxy.symm) hne
  · exact absurd (by simpa using hxy) hne
  · rfl

/-- The type `A₁` integral realization is reflection-stable Abe (and hence Abe and monodromic
Abe). -/
theorem a1Realization_isReflectionStableAbe : IsReflectionStableAbe a1Realization := by
  rw [isReflectionStableAbe_iff]
  intro s t _ hne
  fin_cases s; fin_cases t
  exact absurd rfl hne

/-- The type `A₁` integral realization is reflection-balanced (and hence balanced). -/
theorem a1Realization_isReflectionBalanced : IsReflectionBalanced a1Realization := by
  rw [isReflectionBalanced_iff]
  intro s t _ hne
  fin_cases s; fin_cases t
  exact absurd rfl hne

/-! ### Type `A₂` integral realization on `ℤ³` -/

private lemma a2PermHom_liftable :
    (CoxeterMatrix.A 2).IsLiftable
      (fun s : Fin 2 ↦ if s = 0 then Equiv.swap (0 : Fin 3) 1 else Equiv.swap (1 : Fin 3) 2) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private def a2PermHom : (CoxeterMatrix.A 2).Group →* Equiv.Perm (Fin 3) :=
  (CoxeterMatrix.A 2).toCoxeterSystem.lift
    ⟨fun s ↦ if s = 0 then Equiv.swap (0 : Fin 3) 1 else Equiv.swap (1 : Fin 3) 2,
      a2PermHom_liftable⟩

/-- Concrete faithful integral realization of type `A₂` on `ℤ³`, with standard simple roots
`α₀ = e₀* - e₁*` and `α₁ = e₁* - e₂*` giving Cartan entries `a_{0,1} = a_{1,0} = -1`. -/
def a2Realization :
    CoxeterPreRealization (CoxeterMatrix.A 2).toCoxeterSystem ℤ (Fin 3 → ℤ) where
  free := inferInstance
  finite := inferInstance
  rep := (permFinAction 3).comp a2PermHom
  coroot s := if s = 0 then ![1, -1, 0] else ![0, 1, -1]
  root s :=
    if s = 0 then
      LinearMap.proj (R := ℤ) (φ := fun _ : Fin 3 ↦ ℤ) 0 -
        LinearMap.proj (R := ℤ) (φ := fun _ : Fin 3 ↦ ℤ) 1
    else
      LinearMap.proj (R := ℤ) (φ := fun _ : Fin 3 ↦ ℤ) 1 -
        LinearMap.proj (R := ℤ) (φ := fun _ : Fin 3 ↦ ℤ) 2
  pair_self s := by
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> rfl
  simple_rep s v := by
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
    · ext i
      simp only [MonoidHom.coe_comp, Function.comp_apply, a2PermHom]
      rw [CoxeterSystem.lift_apply_simple]
      have hswap : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
      simp only [↓reduceIte, Pi.sub_apply, Pi.smul_apply, LinearMap.sub_apply,
        LinearMap.proj_apply, smul_eq_mul]
      fin_cases i <;>
        simp [permFinAction, Matrix.cons_val_zero, Matrix.cons_val_one, hswap]
    · ext i
      simp only [MonoidHom.coe_comp, Function.comp_apply, a2PermHom]
      rw [CoxeterSystem.lift_apply_simple]
      have hswap : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
      simp only [Fin.reduceEq, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, LinearMap.sub_apply,
        LinearMap.proj_apply, smul_eq_mul]
      fin_cases i <;>
        simp [permFinAction, Matrix.cons_val_zero, Matrix.cons_val_one, hswap]
  demazureSurj s c := by
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
    · exact ⟨![c, 0, 0], by simp⟩
    · exact ⟨![0, c, 0], by simp⟩

private lemma a2Realization_rep_eq : a2Realization.rep = (permFinAction 3).comp a2PermHom :=
  rfl

@[simp]
theorem a2Realization_coroot (s : Fin 2) :
    a2Realization.coroot s = if s = 0 then ![1, -1, 0] else ![0, 1, -1] := by
  rfl

@[simp]
theorem a2Realization_root (s : Fin 2) :
    a2Realization.root s =
      if s = 0 then
        LinearMap.proj (R := ℤ) (φ := fun _ : Fin 3 ↦ ℤ) 0 -
          LinearMap.proj (R := ℤ) (φ := fun _ : Fin 3 ↦ ℤ) 1
      else
        LinearMap.proj (R := ℤ) (φ := fun _ : Fin 3 ↦ ℤ) 1 -
          LinearMap.proj (R := ℤ) (φ := fun _ : Fin 3 ↦ ℤ) 2 := by
  rfl

/-- Action of the `0`-th simple reflection of `A₂` on `ℤ³`. -/
theorem a2Realization_rep_simple_zero (v : Fin 3 → ℤ) :
    a2Realization.rep ((CoxeterMatrix.A 2).simple 0) v = ![v 1, v 0, v 2] := by
  ext i
  rw [← CoxeterMatrix.toCoxeterSystem_simple, a2Realization.simple_rep,
    a2Realization_root, a2Realization_coroot]
  simp only [↓reduceIte, Pi.sub_apply, Pi.smul_apply, LinearMap.sub_apply,
    LinearMap.proj_apply, smul_eq_mul]
  fin_cases i <;> simp

/-- Action of the `1`-st simple reflection of `A₂` on `ℤ³`. -/
theorem a2Realization_rep_simple_one (v : Fin 3 → ℤ) :
    a2Realization.rep ((CoxeterMatrix.A 2).simple 1) v = ![v 0, v 2, v 1] := by
  ext i
  rw [← CoxeterMatrix.toCoxeterSystem_simple, a2Realization.simple_rep,
    a2Realization_root, a2Realization_coroot]
  simp only [Fin.reduceEq, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, LinearMap.sub_apply,
    LinearMap.proj_apply, smul_eq_mul]
  fin_cases i <;> simp

/-- The `(0, 1)` Cartan entry of `a2Realization` is `-1`. -/
theorem a2Realization_cartanMatrix_zero_one : a2Realization.cartanMatrix 0 1 = -1 := by
  rw [CoxeterPreRealization.cartanMatrix_apply, a2Realization_root, a2Realization_coroot]
  rfl

/-- The `(1, 0)` Cartan entry of `a2Realization` is `-1`. -/
theorem a2Realization_cartanMatrix_one_zero : a2Realization.cartanMatrix 1 0 = -1 := by
  rw [CoxeterPreRealization.cartanMatrix_apply, a2Realization_root, a2Realization_coroot]
  rfl

private lemma parabolic_fin2_eq_top {M : CoxeterMatrix (Fin 2)} {W : Type*} [Group W]
    (cs : CoxeterSystem M W) : cs.parabolic ({0, 1} : Set (Fin 2)) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro w
  induction w using cs.simple_induction_left with
  | one => exact one_mem _
  | mul_simple_left w i ih =>
    fin_cases i
    · exact mul_mem (cs.simple_mem_parabolic (by simp)) ih
    · exact mul_mem (cs.simple_mem_parabolic (by simp)) ih

/-- The type `A₂` integral realization is faithful. -/
theorem a2Realization_isFaithful : a2Realization.IsFaithfulRealization := by
  rw [CoxeterPreRealization.isFaithfulRealization_iff, a2Realization_rep_eq]
  refine (permFinAction_injective 3).comp ?_
  let cs := (CoxeterMatrix.A 2).toCoxeterSystem
  have hm : 0 < (CoxeterMatrix.A 2).M 0 1 := by decide
  have hpar : cs.parabolic ({0, 1} : Set (Fin 2)) = ⊤ := parabolic_fin2_eq_top cs
  have _ : Finite (cs.parabolic ({0, 1} : Set (Fin 2))) := finite_parabolic_pair cs hm
  have heq_top : (CoxeterMatrix.A 2).Group ≃ cs.parabolic ({0, 1} : Set (Fin 2)) :=
    { toFun := fun w ↦ ⟨w, by rw [hpar]; trivial⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfin : Finite (CoxeterMatrix.A 2).Group := Finite.of_equiv _ heq_top.symm
  have hcardW : Nat.card (CoxeterMatrix.A 2).Group = 6 := by
    rw [Nat.card_congr heq_top, natCard_parabolic_pair cs hm]
    decide
  have hcardP : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hsurj : Function.Surjective a2PermHom := by
    intro σ
    set s0 := cs.simple 0
    set s1 := cs.simple 1
    have h0 : a2PermHom s0 = Equiv.swap (0 : Fin 3) 1 := by
      simp only [a2PermHom, s0, cs]
      rw [CoxeterSystem.lift_apply_simple]
      rfl
    have h1 : a2PermHom s1 = Equiv.swap (1 : Fin 3) 2 := by
      simp only [a2PermHom, s1, cs]
      rw [CoxeterSystem.lift_apply_simple]
      rfl
    have hcases : σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2 ∨
        σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
        σ = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by
      revert σ; decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨s0, h0⟩
    · exact ⟨s1, h1⟩
    · exact ⟨s0 * s1, by rw [map_mul, h0, h1]⟩
    · exact ⟨s1 * s0, by rw [map_mul, h0, h1]⟩
    · exact ⟨s0 * s1 * s0, by rw [map_mul, map_mul, h0, h1]⟩
  let instF : Fintype (CoxeterMatrix.A 2).Group := Fintype.ofFinite _
  have hbij : Function.Bijective a2PermHom :=
    (@Fintype.bijective_iff_surjective_and_card _ _ instF _ _).mpr
      ⟨hsurj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardW, hcardP]⟩
  exact hbij.1

private lemma a2_M_eq_three {s t : Fin 2} (hne : s ≠ t) : (CoxeterMatrix.A 2).M s t = 3 := by
  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
  · exact absurd rfl hne
  · decide
  · decide
  · exact absurd rfl hne

private lemma a2_neg_cartanMatrix_eq_one {s t : Fin 2} (hne : s ≠ t) :
    -a2Realization.cartanMatrix s t = 1 ∧ -a2Realization.cartanMatrix t s = 1 := by
  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
  · exact absurd rfl hne
  · rw [a2Realization_cartanMatrix_zero_one, a2Realization_cartanMatrix_one_zero]; norm_num
  · rw [a2Realization_cartanMatrix_zero_one, a2Realization_cartanMatrix_one_zero]; norm_num
  · exact absurd rfl hne

/-- The type `A₂` integral realization is reflection-stable Abe. -/
theorem a2Realization_isReflectionStableAbe : IsReflectionStableAbe a2Realization := by
  rw [isReflectionStableAbe_iff]
  intro s t _ hne v hv1 hdvd j hj1 hjv
  rw [a2_M_eq_three hne] at hdvd ⊢
  have hv3 : v = 3 := by
    have hle : v ≤ 3 := Nat.le_of_dvd (by omega) hdvd
    interval_cases v
    · omega
    · rfl
  subst hv3
  have hdiv : (3 / 3 : ℕ) = 1 := rfl
  have hab := a2_neg_cartanMatrix_eq_one hne
  rw [hdiv, hab.1, hab.2, Nat.cast_one, twistedQuantumBinomX_def, twistedQuantumBinomY_def,
    twistSubst_one, AlgHom.id_apply, AlgHom.id_apply]
  have hq3x : evalTwoColor (1 : ℤ) 1 (quantumX 3) = 0 := by
    rw [quantumX_three]; simp
  have hq3y : evalTwoColor (1 : ℤ) 1 (quantumY 3) = 0 := by
    rw [quantumY_three]; simp
  have hmulx := congrArg (evalTwoColor (1 : ℤ) 1) (quantumBinomX_mul_prod 3 j)
  have hmuly := congrArg (evalTwoColor (1 : ℤ) 1) (quantumBinomY_mul_prod 3 j)
  interval_cases j
  · simp [Finset.Icc, Finset.range, hq3x, hq3y] at hmulx hmuly ⊢
  · rw [show Finset.Icc 1 2 = {1, 2} by decide,
      show Finset.range 2 = {0, 1} by decide] at hmulx hmuly
    simp only [Finset.prod_pair (by decide : (1 : ℕ) ≠ 2),
      Finset.prod_pair (by decide : (0 : ℕ) ≠ 1), Nat.cast_one, Nat.cast_ofNat, quantumX_one,
      quantumY_one, quantumX_two, quantumY_two, CharP.cast_eq_zero, sub_zero, map_mul, map_one,
      evalTwoColor_varX, evalTwoColor_varY, mul_one, hq3x, hq3y, zero_mul] at hmulx hmuly
    exact ⟨hmulx, hmuly⟩

/-- The type `A₂` integral realization is reflection-balanced. -/
theorem a2Realization_isReflectionBalanced : IsReflectionBalanced a2Realization := by
  rw [isReflectionBalanced_iff]
  intro s t _ hne d hd0 hdm hdvd
  rw [a2_M_eq_three hne] at hdm hdvd ⊢
  have hd1 : d = 1 := by
    interval_cases d
    · rfl
    · omega
  subst hd1
  have hab := a2_neg_cartanMatrix_eq_one hne
  rw [hab.1, hab.2]
  simp [twistedQuantumX_def, twistedQuantumY_def]

/-! ### Type `B₂` integral realization on `ℤ²` -/

private def b2Refl0 : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun v := ![-v 0, v 1 + v 0]
  invFun v := ![-v 0, v 1 + v 0]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> (simp; ring)
  map_smul' c v := by
    ext i
    fin_cases i
    · simp
    · simp; ring

private def b2Refl1 : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun v := ![v 0 + 2 * v 1, -v 1]
  invFun v := ![v 0 + 2 * v 1, -v 1]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> (simp; ring)
  map_smul' c v := by
    ext i
    fin_cases i
    · simp; ring
    · simp

private lemma b2Rep_liftable :
    (CoxeterMatrix.B 2).IsLiftable (fun s : Fin 2 ↦ if s = 0 then b2Refl0 else b2Refl1) := by
  intro i j
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · change (b2Refl0 * b2Refl0) ^ 1 = 1
    ext v k
    fin_cases k <;> simp [b2Refl0, mul_apply_eq_comp]
  · change (b2Refl0 * b2Refl1) ^ 4 = 1
    ext v k
    fin_cases k <;>
      (simp [pow_succ, b2Refl0, b2Refl1, mul_apply_eq_comp]; ring)
  · change (b2Refl1 * b2Refl0) ^ 4 = 1
    ext v k
    fin_cases k <;>
      (simp [pow_succ, b2Refl0, b2Refl1, mul_apply_eq_comp]; ring)
  · change (b2Refl1 * b2Refl1) ^ 1 = 1
    ext v k
    fin_cases k <;> simp [b2Refl1, mul_apply_eq_comp]

private def b2Rep : (CoxeterMatrix.B 2).Group →* ((Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)) :=
  (CoxeterMatrix.B 2).toCoxeterSystem.lift
    ⟨fun s ↦ if s = 0 then b2Refl0 else b2Refl1, b2Rep_liftable⟩

/-- Concrete faithful integral crystallographic realization of type `B₂` on `ℤ²` with Cartan
matrix `a_{0,1} = -1`, `a_{1,0} = -2`. -/
def b2Realization :
    CoxeterPreRealization (CoxeterMatrix.B 2).toCoxeterSystem ℤ (Fin 2 → ℤ) where
  free := inferInstance
  finite := inferInstance
  rep := b2Rep
  coroot s := if s = 0 then ![2, -1] else ![-2, 2]
  root s :=
    if s = 0 then LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 ↦ ℤ) 0
    else LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 ↦ ℤ) 1
  pair_self s := by
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> rfl
  simple_rep s v := by
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
    · ext i
      simp only [b2Rep]
      rw [CoxeterSystem.lift_apply_simple]
      simp only [↓reduceIte, Pi.sub_apply, Pi.smul_apply, LinearMap.proj_apply, smul_eq_mul]
      fin_cases i
      · simp [b2Refl0, Matrix.cons_val_zero]; ring
      · simp [b2Refl0, Matrix.cons_val_one]
    · ext i
      simp only [b2Rep]
      rw [CoxeterSystem.lift_apply_simple]
      simp only [Fin.reduceEq, ↓reduceIte, Pi.sub_apply, Pi.smul_apply,
        LinearMap.proj_apply, smul_eq_mul]
      fin_cases i
      · simp [b2Refl1, Matrix.cons_val_zero]; ring
      · simp [b2Refl1, Matrix.cons_val_one]; ring
  demazureSurj s c := by
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
    · exact ⟨![c, 0], by simp⟩
    · exact ⟨![0, c], by simp⟩

@[simp]
theorem b2Realization_coroot (s : Fin 2) :
    b2Realization.coroot s = if s = 0 then ![2, -1] else ![-2, 2] := by
  rfl

@[simp]
theorem b2Realization_root (s : Fin 2) :
    b2Realization.root s =
      if s = 0 then LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 ↦ ℤ) 0
      else LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 ↦ ℤ) 1 := by
  rfl

/-- Action of the `0`-th simple reflection of `B₂` on `ℤ²`. -/
theorem b2Realization_rep_simple_zero (v : Fin 2 → ℤ) :
    b2Realization.rep ((CoxeterMatrix.B 2).simple 0) v = ![-v 0, v 1 + v 0] := by
  ext i
  rw [← CoxeterMatrix.toCoxeterSystem_simple, b2Realization.simple_rep,
    b2Realization_root, b2Realization_coroot]
  simp only [↓reduceIte, Pi.sub_apply, Pi.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  fin_cases i
  · simp; ring
  · simp

/-- Action of the `1`-st simple reflection of `B₂` on `ℤ²`. -/
theorem b2Realization_rep_simple_one (v : Fin 2 → ℤ) :
    b2Realization.rep ((CoxeterMatrix.B 2).simple 1) v = ![v 0 + 2 * v 1, -v 1] := by
  ext i
  rw [← CoxeterMatrix.toCoxeterSystem_simple, b2Realization.simple_rep,
    b2Realization_root, b2Realization_coroot]
  simp only [Fin.reduceEq, ↓reduceIte, Pi.sub_apply, Pi.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  fin_cases i <;> (simp; ring)

/-- The `(0, 1)` Cartan entry of `b2Realization` is `-1`. -/
theorem b2Realization_cartanMatrix_zero_one : b2Realization.cartanMatrix 0 1 = -1 := by
  rw [CoxeterPreRealization.cartanMatrix_apply, b2Realization_root, b2Realization_coroot]
  rfl

/-- The `(1, 0)` Cartan entry of `b2Realization` is `-2`. -/
theorem b2Realization_cartanMatrix_one_zero : b2Realization.cartanMatrix 1 0 = -2 := by
  rw [CoxeterPreRealization.cartanMatrix_apply, b2Realization_root, b2Realization_coroot]
  rfl

private lemma b2Group_mem (w : (CoxeterMatrix.B 2).Group) :
    let cs := (CoxeterMatrix.B 2).toCoxeterSystem
    let s0 := cs.simple 0
    let s1 := cs.simple 1
    w = 1 ∨ w = s0 ∨ w = s1 ∨ w = s0 * s1 ∨ w = s1 * s0 ∨
      w = s0 * s1 * s0 ∨ w = s1 * s0 * s1 ∨ w = s0 * s1 * s0 * s1 := by
  intro cs s0 s1
  have hs0 : s0 * s0 = 1 := cs.simple_mul_simple_self 0
  have hs1 : s1 * s1 = 1 := cs.simple_mul_simple_self 1
  have hbraid : s1 * (s0 * s1 * s0) = s0 * s1 * s0 * s1 := by
    have hM01 : (CoxeterMatrix.B 2).M 0 1 = 4 := by decide
    have hpow : (s0 * s1) ^ 4 = 1 := by
      rw [← hM01]
      exact cs.simple_mul_simple_pow 0 1
    have h4 : (s0 * s1 * s0 * s1) * (s0 * s1 * s0 * s1) = 1 := by
      simpa [pow_succ, mul_assoc] using hpow
    have hinv : (s1 * (s0 * s1 * s0)) * (s0 * s1 * s0 * s1) = 1 := by
      calc
        s1 * (s0 * s1 * s0) * (s0 * s1 * s0 * s1)
            = s1 * (s0 * (s1 * ((s0 * s0) * (s1 * (s0 * s1))))) := by simp only [mul_assoc]
        _ = s1 * (s0 * ((s1 * s1) * (s0 * s1))) := by simp only [hs0, one_mul, mul_assoc]
        _ = s1 * ((s0 * s0) * s1) := by simp only [hs1, one_mul, mul_assoc]
        _ = s1 * s1 := by rw [hs0, one_mul]
        _ = 1 := hs1
    exact mul_right_cancel (hinv.trans h4.symm)
  induction w using cs.simple_induction_left with
  | one => exact Or.inl rfl
  | mul_simple_left w i ih =>
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have h0eq : cs.simple 0 = s0 := rfl
      rw [h0eq]
      rcases ih with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl (mul_one _))
      · exact Or.inl hs0
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl (by simp [← mul_assoc, hs0])))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [mul_assoc]))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [← mul_assoc, hs0])))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [mul_assoc])))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (by simp [← mul_assoc, hs0])))))))
    · have h1eq : cs.simple 1 = s1 := rfl
      rw [h1eq]
      rcases ih with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl (mul_one _)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl hs1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [mul_assoc])))))))
      · exact Or.inr (Or.inl (by simp [← mul_assoc, hs1]))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hbraid))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [← mul_assoc, hs1]))))
      · have hcomm : s1 * (s0 * s1 * s0 * s1) = s0 * s1 * s0 := by
          rw [← hbraid, ← mul_assoc, hs1, one_mul]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hcomm)))))

/-- The type `B₂` crystallographic integral realization is faithful. -/
theorem b2Realization_isFaithful : b2Realization.IsFaithfulRealization := by
  rw [CoxeterPreRealization.isFaithfulRealization_iff, injective_iff_map_eq_one]
  intro w hw
  rcases b2Group_mem w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · have h := congrFun (congrArg (fun g : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) ↦ g ![1, 0]) hw) 0
    simp [CoxeterMatrix.toCoxeterSystem_simple, b2Realization_rep_simple_zero] at h
  · have h := congrFun (congrArg (fun g : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) ↦ g ![0, 1]) hw) 0
    simp [CoxeterMatrix.toCoxeterSystem_simple, b2Realization_rep_simple_one] at h
  · have h := congrFun (congrArg (fun g : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) ↦ g ![1, 0]) hw) 0
    simp [map_mul, CoxeterMatrix.toCoxeterSystem_simple,
      b2Realization_rep_simple_zero, b2Realization_rep_simple_one] at h
  · have h := congrFun (congrArg (fun g : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) ↦ g ![1, 0]) hw) 1
    simp [map_mul, CoxeterMatrix.toCoxeterSystem_simple,
      b2Realization_rep_simple_zero, b2Realization_rep_simple_one] at h
  · have h := congrFun (congrArg (fun g : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) ↦ g ![1, 0]) hw) 0
    simp [map_mul, CoxeterMatrix.toCoxeterSystem_simple,
      b2Realization_rep_simple_zero, b2Realization_rep_simple_one] at h
  · have h := congrFun (congrArg (fun g : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) ↦ g ![0, 1]) hw) 1
    simp [map_mul, CoxeterMatrix.toCoxeterSystem_simple,
      b2Realization_rep_simple_zero, b2Realization_rep_simple_one] at h
  · have h := congrFun (congrArg (fun g : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) ↦ g ![1, 0]) hw) 0
    simp [map_mul, CoxeterMatrix.toCoxeterSystem_simple,
      b2Realization_rep_simple_zero, b2Realization_rep_simple_one] at h

private lemma b2_eval_vanish_of_pair {a b : ℤ} (hab : a * b = 2) :
    (∀ j : ℕ, 1 ≤ j → j < 4 →
      evalTwoColor a b (quantumBinomX 4 j) = 0 ∧
        evalTwoColor a b (quantumBinomY 4 j) = 0) ∧
    (evalTwoColor a b (twistedQuantumBinomX 2 2 1) = 0 ∧
      evalTwoColor a b (twistedQuantumBinomY 2 2 1) = 0) := by
  have h4x : evalTwoColor a b (quantumX 4) = 0 := by
    have h4 : quantumX 4 = varX * (varX * varY - 1) - varX := by
      have hrec := quantumX_succ_succ 2
      rw [show (2 : ℤ) + 2 = 4 by norm_num, show (2 : ℤ) + 1 = 3 by norm_num] at hrec
      rw [hrec, quantumY_three, quantumX_two]
    rw [h4]
    simp only [map_sub, map_mul, map_one, evalTwoColor_varX, evalTwoColor_varY]
    linear_combination a * hab
  have h4y : evalTwoColor a b (quantumY 4) = 0 := by
    have h4 : quantumY 4 = varY * (varX * varY - 1) - varY := by
      have hrec := quantumY_succ_succ 2
      rw [show (2 : ℤ) + 2 = 4 by norm_num, show (2 : ℤ) + 1 = 3 by norm_num] at hrec
      rw [hrec, quantumX_three, quantumY_two]
    rw [h4]
    simp only [map_sub, map_mul, map_one, evalTwoColor_varX, evalTwoColor_varY]
    linear_combination b * hab
  have h2_2x : evalTwoColor a b (twistedQuantumBinomX 2 2 1) = 0 := by
    have hb21 : quantumBinomX 2 1 = varX := by
      rw [quantumBinomX_one_right, Nat.cast_ofNat, quantumX_two]
    rw [twistedQuantumBinomX_def, hb21, twistSubst_varX, twistedVarX_def,
      show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num,
      quantumX_three, quantumX_one]
    simp only [map_sub, map_mul, map_one, evalTwoColor_varX, evalTwoColor_varY]
    linear_combination hab
  have h2_2y : evalTwoColor a b (twistedQuantumBinomY 2 2 1) = 0 := by
    have hb21 : quantumBinomY 2 1 = varY := by
      rw [quantumBinomY_one_right, Nat.cast_ofNat, quantumY_two]
    rw [twistedQuantumBinomY_def, hb21, twistSubst_varY, twistedVarY_def,
      show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num,
      quantumY_three, quantumY_one]
    simp only [map_sub, map_mul, map_one, evalTwoColor_varX, evalTwoColor_varY]
    linear_combination hab
  refine ⟨fun j hj1 hj4 ↦ ?_, h2_2x, h2_2y⟩
  have hne_a : a ≠ 0 := by intro ha; rw [ha, zero_mul] at hab; omega
  have hne_b : b ≠ 0 := by intro hb; rw [hb, mul_zero] at hab; omega
  have h3x : evalTwoColor a b (quantumX 3) = 1 := by
    rw [quantumX_three]
    simp only [map_sub, map_mul, map_one, evalTwoColor_varX, evalTwoColor_varY]
    linear_combination hab
  have h3y : evalTwoColor a b (quantumY 3) = 1 := by
    rw [quantumY_three]
    simp only [map_sub, map_mul, map_one, evalTwoColor_varX, evalTwoColor_varY]
    linear_combination hab
  have hmulx := congrArg (evalTwoColor a b) (quantumBinomX_mul_prod 4 j)
  have hmuly := congrArg (evalTwoColor a b) (quantumBinomY_mul_prod 4 j)
  interval_cases j
  · simp [Finset.Icc, Finset.range, h4x, h4y] at hmulx hmuly ⊢
  · simp [Finset.prod_Icc_succ_top, Finset.prod_range_succ, h4x, h4y] at hmulx hmuly
    exact ⟨hmulx.resolve_right hne_a, hmuly.resolve_right hne_b⟩
  · simp [Finset.prod_Icc_succ_top, Finset.prod_range_succ, h4x, h4y, h3x, h3y] at hmulx hmuly
    have hqx3 : evalTwoColor a b (quantumXNat 3) ≠ 0 := by
      have hcast : (quantumXNat 3 : MvPolynomial (Fin 2) ℤ) = quantumX 3 :=
        (quantumX_natCast 3).symm
      rw [hcast, h3x]
      exact one_ne_zero
    have hqy3 : evalTwoColor a b (quantumYNat 3) ≠ 0 := by
      have hcast : (quantumYNat 3 : MvPolynomial (Fin 2) ℤ) = quantumY 3 :=
        (quantumY_natCast 3).symm
      rw [hcast, h3y]
      exact one_ne_zero
    exact ⟨hmulx.resolve_right (not_or.mpr ⟨hne_a, hqx3⟩),
      hmuly.resolve_right (not_or.mpr ⟨hne_b, hqy3⟩)⟩

private lemma b2_M_eq_four {s t : Fin 2} (hne : s ≠ t) : (CoxeterMatrix.B 2).M s t = 4 := by
  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
  · exact absurd rfl hne
  · decide
  · decide
  · exact absurd rfl hne

private lemma b2_neg_cartanMatrix_mul {s t : Fin 2} (hne : s ≠ t) :
    (-b2Realization.cartanMatrix s t) * (-b2Realization.cartanMatrix t s) = 2 := by
  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
  · exact absurd rfl hne
  · rw [b2Realization_cartanMatrix_zero_one, b2Realization_cartanMatrix_one_zero]; norm_num
  · rw [b2Realization_cartanMatrix_zero_one, b2Realization_cartanMatrix_one_zero]; norm_num
  · exact absurd rfl hne

/-- The type `B₂` crystallographic integral realization is reflection-stable Abe (non-vacuously
satisfying both the `v = 4` untwisted and `v = 2`, `d = 2` twisted binomial vanishing). -/
theorem b2Realization_isReflectionStableAbe : IsReflectionStableAbe b2Realization := by
  rw [isReflectionStableAbe_iff]
  intro s t _ hne v hv1 hdvd j hj1 hjv
  rw [b2_M_eq_four hne] at hdvd ⊢
  have hvan := b2_eval_vanish_of_pair (b2_neg_cartanMatrix_mul hne)
  have hv_le : v ≤ 4 := Nat.le_of_dvd (by omega) hdvd
  interval_cases v
  · have hj_eq : j = 1 := by omega
    subst hj_eq
    simpa using hvan.2
  · omega
  · have hdiv : (4 / 4 : ℕ) = 1 := rfl
    rw [hdiv, Nat.cast_one, twistedQuantumBinomX_def, twistedQuantumBinomY_def,
      twistSubst_one, AlgHom.id_apply, AlgHom.id_apply]
    exact hvan.1 j hj1 hjv

/-- The type `B₂` crystallographic integral realization is reflection-balanced (non-vacuously
satisfying both `d = 1` and `d = 2`). -/
theorem b2Realization_isReflectionBalanced : IsReflectionBalanced b2Realization := by
  rw [isReflectionBalanced_iff]
  intro s t _ hne d hd0 hdm hdvd
  rw [b2_M_eq_four hne] at hdm hdvd ⊢
  have hab := b2_neg_cartanMatrix_mul hne
  interval_cases d
  · rw [show ((4 / 1 : ℕ) : ℤ) - 1 = 3 by norm_num, Nat.cast_one,
      twistedQuantumX_def, twistedQuantumY_def, twistSubst_one, AlgHom.id_apply, AlgHom.id_apply,
      quantumX_three, quantumY_three]
    simp only [map_sub, map_mul, map_one, evalTwoColor_varX, evalTwoColor_varY]
    constructor <;> linear_combination hab
  · rw [show ((4 / 2 : ℕ) : ℤ) - 1 = 1 by norm_num]
    simp
  · omega

end PaperLib.MonodromicSoergel

end
