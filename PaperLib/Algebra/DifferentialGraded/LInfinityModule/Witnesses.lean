/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.DifferentialGraded.LInfinityModule.Defs

import PaperLib.Algebra.DifferentialGraded.LInfinityModule.Transfer

/-!
# Separation Witnesses for $L_\infty$-Modules

Constructs concrete positive and negative separation witnesses for
`DifferentialGraded.IsLInfinityModule` over every nontrivial commutative ring `R`:

1. `DifferentialGraded.witness_isLInfinityModule_transferred_nontrivial`: homotopy transfer along a
   non-zero special contraction of a non-abelian `3`-dimensional solvable Lie algebra produces a
   genuine `IsLInfinityModule` with nonzero arity-`1` (`T 0`) and nonzero arity-`2` (`T 1`)
   brackets.
2. `DifferentialGraded.not_isLInfinityModule_noncommuting`: if `T 0 ![x]` fails to commute with the
   differential `d`, `IsLInfinityModule` fails.

## Main declarations

* `DifferentialGraded.witness_isLInfinityModule_transferred_nontrivial`,
  `DifferentialGraded.not_isLInfinityModule_noncommuting`.
-/

@[expose] public section

namespace DifferentialGraded

open TauCeti

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable (R : Type u) [CommRing R] [Nontrivial R]

@[ext]
private structure WitnessLieAlg (S : Type*) where
  toProd : S × S × S

private instance instAddCommGroupWitnessLieAlg {S : Type*} [AddCommGroup S] :
    AddCommGroup (WitnessLieAlg S) :=
  Equiv.addCommGroup ⟨WitnessLieAlg.toProd, WitnessLieAlg.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩

private def WitnessLieAlg.addEquivProd (S : Type*) [AddCommGroup S] :
    WitnessLieAlg S ≃+ S × S × S where
  toFun := WitnessLieAlg.toProd
  invFun := WitnessLieAlg.mk
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private instance instModuleWitnessLieAlg {S : Type*} [CommRing S] :
    Module S (WitnessLieAlg S) :=
  AddEquiv.module S (WitnessLieAlg.addEquivProd S)

@[simp]
private lemma WitnessLieAlg.toProd_zero {S : Type*} [AddCommGroup S] :
    (0 : WitnessLieAlg S).toProd = 0 := rfl

@[simp]
private lemma WitnessLieAlg.toProd_add {S : Type*} [AddCommGroup S] (u v : WitnessLieAlg S) :
    (u + v).toProd = u.toProd + v.toProd := rfl

@[simp]
private lemma WitnessLieAlg.toProd_neg {S : Type*} [AddCommGroup S] (u : WitnessLieAlg S) :
    (-u).toProd = -u.toProd := rfl

@[simp]
private lemma WitnessLieAlg.toProd_smul {S : Type*} [CommRing S] (r : S) (u : WitnessLieAlg S) :
    (r • u).toProd = r • u.toProd := rfl

private instance instBracketWitnessLieAlg {S : Type*} [CommRing S] :
    Bracket (WitnessLieAlg S) (WitnessLieAlg S) :=
  ⟨fun u v ↦ ⟨(u.toProd.2.2 * v.toProd.1 - v.toProd.2.2 * u.toProd.1, 0, 0)⟩⟩

private instance instLieRingWitnessLieAlg {S : Type*} [CommRing S] :
    LieRing (WitnessLieAlg S) where
  add_lie u v w := by ext <;> simp [Bracket.bracket]; ring
  lie_add u v w := by ext <;> simp [Bracket.bracket]; ring
  lie_self u := by ext <;> simp [Bracket.bracket]
  leibniz_lie u v w := by ext <;> simp [Bracket.bracket]; ring

private instance instLieAlgebraWitnessLieAlg {S : Type*} [CommRing S] :
    LieAlgebra S (WitnessLieAlg S) where
  lie_smul r u v := by ext <;> simp [Bracket.bracket]; ring

private def witnessAmbientGrading (q : ℤ) : Submodule R (R × R × R × R) :=
  if q = 0 then
    { carrier := {v | v.2.1 = 0 ∧ v.2.2.2 = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      smul_mem' c {a} ha := ⟨by simp [ha.1], by simp [ha.2]⟩ }
  else if q = 1 then
    { carrier := {v | v.1 = 0 ∧ v.2.2.1 = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      smul_mem' c {a} ha := ⟨by simp [ha.1], by simp [ha.2]⟩ }
  else ⊥

private def witnessRetractGrading (q : ℤ) : Submodule R (R × R) :=
  if q = 0 then
    { carrier := {v | v.2 = 0}
      zero_mem' := rfl
      add_mem' {a b} ha hb := by change a.2 + b.2 = 0; rw [ha, hb, add_zero]
      smul_mem' c {a} ha := by change c * a.2 = 0; rw [ha, mul_zero] }
  else if q = 1 then
    { carrier := {v | v.1 = 0}
      zero_mem' := rfl
      add_mem' {a b} ha hb := by change a.1 + b.1 = 0; rw [ha, hb, add_zero]
      smul_mem' c {a} ha := by change c * a.1 = 0; rw [ha, mul_zero] }
  else ⊥

private def witnessDM : Module.End R (R × R × R × R) where
  toFun v := (0, 0, 0, v.2.2.1)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private def witnessContraction :
    LinearSpecialContraction (witnessDM R) (0 : Module.End R (R × R)) where
  incl :=
    { toFun z := (z.1, z.2, 0, 0)
      map_add' _ _ := by ext <;> simp
      map_smul' _ _ := by ext <;> simp }
  proj :=
    { toFun v := (v.1, v.2.1)
      map_add' _ _ := by ext <;> simp
      map_smul' _ _ := by ext <;> simp }
  homotopy :=
    { toFun v := (0, 0, v.2.2.2, 0)
      map_add' _ _ := by ext <;> simp
      map_smul' _ _ := by ext <;> simp }
  dM_comp_incl := by ext <;> simp [witnessDM]
  proj_comp_dM := by ext <;> simp [witnessDM]
  proj_comp_incl := by ext <;> simp
  dM_comp_homotopy_add_homotopy_comp_dM := by ext <;> simp [witnessDM]
  homotopy_comp_incl := by ext <;> simp
  proj_comp_homotopy := by ext <;> simp
  homotopy_comp_homotopy := by ext <;> simp

private def witnessRep : WitnessLieAlg R →ₗ⁅R⁆ Module.End R (R × R × R × R) where
  toFun u :=
    { toFun v := (u.toProd.1 * v.2.2.1 + u.toProd.2.2 * v.1, 0, 0, u.toProd.2.1 * v.2.1)
      map_add' _ _ := by ext <;> simp <;> ring
      map_smul' _ _ := by ext <;> simp <;> ring }
  map_add' _ _ := by refine LinearMap.ext fun _ ↦ ?_; ext <;> simp <;> ring
  map_smul' _ _ := by refine LinearMap.ext fun _ ↦ ?_; ext <;> simp <;> ring
  map_lie' {u v} := by
    refine LinearMap.ext fun w ↦ ?_
    rw [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    ext <;> simp [Bracket.bracket]; ring

/-- Positive non-vacuity witness: over any nontrivial commutative ring `R`, homotopy transfer along
`witnessContraction` of the non-abelian Lie algebra `WitnessLieAlg R` yields a genuine
`IsLInfinityModule` with nonzero `T_1` and nonzero `T_2`. -/
theorem witness_isLInfinityModule_transferred_nontrivial :
    ∃ (L : Type u) (_ : LieRing L) (_ : LieAlgebra R L)
      (ℳ : ℤ → Submodule R (R × R)) (d : Module.End R (R × R))
      (T : ∀ p : ℕ, AlternatingMap R L (Module.End R (R × R)) (Fin (p + 1))),
      IsLInfinityModule ℳ d T ∧
      (∃ x : L, T 0 ![x] ≠ 0) ∧
      (∃ x y : L, T 1 ![x, y] ≠ 0) := by
  let c := (witnessContraction R).toLinearContraction
  have hdM_sq : witnessDM R ∘ₗ witnessDM R = 0 := by ext <;> simp [witnessDM]
  have hdN_mem : ∀ ⦃q : ℤ⦄ ⦃y : R × R⦄, y ∈ witnessRetractGrading R q →
      (0 : Module.End R (R × R)) y ∈ witnessRetractGrading R (q + 1) :=
    fun _ _ _ ↦ zero_mem _
  have hincl : ∀ ⦃q : ℤ⦄ ⦃y : R × R⦄,
      y ∈ witnessRetractGrading R q → c.incl y ∈ witnessAmbientGrading R q := by
    intro q y hy
    by_cases h0 : q = 0
    · subst h0
      simp only [witnessRetractGrading, ↓reduceIte] at hy
      simp only [witnessAmbientGrading, ↓reduceIte]
      exact ⟨hy, rfl⟩
    · by_cases h1 : q = 1
      · subst h1
        simp only [witnessRetractGrading, one_ne_zero, ↓reduceIte] at hy
        simp only [witnessAmbientGrading, one_ne_zero, ↓reduceIte]
        exact ⟨hy, rfl⟩
      · simp only [witnessRetractGrading, h0, h1, ↓reduceIte, Submodule.mem_bot] at hy
        subst hy
        exact zero_mem _
  have hproj : ∀ ⦃q : ℤ⦄ ⦃m : R × R × R × R⦄,
      m ∈ witnessAmbientGrading R q → c.proj m ∈ witnessRetractGrading R q := by
    intro q m hm
    by_cases h0 : q = 0
    · subst h0
      simp only [witnessAmbientGrading, ↓reduceIte] at hm
      simp only [witnessRetractGrading, ↓reduceIte]
      exact hm.1
    · by_cases h1 : q = 1
      · subst h1
        simp only [witnessAmbientGrading, one_ne_zero, ↓reduceIte] at hm
        simp only [witnessRetractGrading, one_ne_zero, ↓reduceIte]
        exact hm.1
      · simp only [witnessAmbientGrading, h0, h1, ↓reduceIte, Submodule.mem_bot] at hm
        subst hm
        exact zero_mem _
  have hhom : ∀ ⦃q : ℤ⦄ ⦃m : R × R × R × R⦄,
      m ∈ witnessAmbientGrading R q → c.homotopy m ∈ witnessAmbientGrading R (q - 1) := by
    intro q m hm
    by_cases h0 : q = 0
    · subst h0
      simp only [witnessAmbientGrading, ↓reduceIte] at hm
      have hc0 : c.homotopy m = 0 := by ext <;> simp [c, witnessContraction, hm.2]
      rw [hc0]
      exact zero_mem _
    · by_cases h1 : q = 1
      · subst h1
        simp only [sub_self, witnessAmbientGrading, ↓reduceIte]
        exact ⟨rfl, rfl⟩
      · simp only [witnessAmbientGrading, h0, h1, ↓reduceIte, Submodule.mem_bot] at hm
        subst hm
        exact zero_mem _
  have hρ_mem : ∀ (l : WitnessLieAlg R) ⦃q : ℤ⦄ ⦃m : R × R × R × R⦄,
      m ∈ witnessAmbientGrading R q → witnessRep R l m ∈ witnessAmbientGrading R q := by
    intro l q m hm
    by_cases h0 : q = 0
    · subst h0
      simp only [witnessAmbientGrading, ↓reduceIte] at hm ⊢
      change (witnessRep R l m).2.1 = 0 ∧ (witnessRep R l m).2.2.2 = 0
      simp [witnessRep, hm.1]
    · by_cases h1 : q = 1
      · subst h1
        simp only [witnessAmbientGrading, one_ne_zero, ↓reduceIte] at hm ⊢
        change (witnessRep R l m).1 = 0 ∧ (witnessRep R l m).2.2.1 = 0
        simp [witnessRep, hm.1, hm.2]
      · simp only [witnessAmbientGrading, h0, h1, ↓reduceIte, Submodule.mem_bot] at hm
        subst hm
        simp only [map_zero]
        exact Submodule.zero_mem (witnessAmbientGrading R q)
  have hρ_comm : ∀ l : WitnessLieAlg R,
      witnessDM R ∘ₗ witnessRep R l = witnessRep R l ∘ₗ witnessDM R := by
    intro l
    refine LinearMap.ext fun v ↦ ?_
    ext <;> simp [witnessDM, witnessRep]
  refine ⟨WitnessLieAlg R, inferInstance, inferInstance, witnessRetractGrading R, 0,
    homotopyTransferBracket c (witnessRep R),
    isLInfinityModule_homotopyTransfer c hdM_sq (witnessAmbientGrading R) (witnessRetractGrading R)
      hdN_mem hincl hproj hhom (witnessRep R) hρ_mem hρ_comm,
    ⟨⟨(0, 0, 1)⟩, ?_⟩, ⟨⟨(1, 0, 0)⟩, ⟨(0, 1, 0)⟩, ?_⟩⟩
  · intro h0
    have hval := LinearMap.congr_fun h0 ((1 : R), (0 : R))
    have hs : homotopyTransferBracket c (witnessRep R) 0 ![⟨(0, 0, 1)⟩] (1, 0) =
        ((1 : R), (0 : R)) := by
      rw [homotopyTransferBracket_zero_apply]
      ext <;> simp [c, witnessContraction, witnessRep]
    rw [hs] at hval
    have h10 : (1 : R) = 0 := congrArg Prod.fst hval
    exact one_ne_zero h10
  · intro h0
    have hval := LinearMap.congr_fun h0 ((0 : R), (1 : R))
    have hs : homotopyTransferBracket c (witnessRep R) 1 ![⟨(1, 0, 0)⟩, ⟨(0, 1, 0)⟩] (0, 1) =
        ((1 : R), (0 : R)) := by
      rw [homotopyTransferBracket_apply]
      have hfin : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap (0 : Fin 2) 1} := by
        decide
      rw [hfin, Finset.sum_insert (by decide), Finset.sum_singleton, Equiv.Perm.sign_one,
        Equiv.Perm.sign_swap (by decide), one_smul, Units.neg_smul, one_smul]
      ext <;> simp [c, witnessContraction, witnessRep]
    rw [hs] at hval
    have h10 : (1 : R) = 0 := congrArg Prod.fst hval
    exact one_ne_zero h10

/-- Negative sharpness witness: if `T 0 ![x]` fails to commute with the differential `d`,
`IsLInfinityModule` fails. -/
theorem not_isLInfinityModule_noncommuting :
    ∃ (L : Type u) (_ : LieRing L) (_ : LieAlgebra R L)
      (ℳ : ℤ → Submodule R (R × R)) (d : Module.End R (R × R))
      (T : ∀ p : ℕ, AlternatingMap R L (Module.End R (R × R)) (Fin (p + 1))),
      ¬ IsLInfinityModule ℳ d T := by
  let d : Module.End R (R × R) :=
    { toFun v := (0, v.1)
      map_add' _ _ := by ext <;> simp
      map_smul' _ _ := by ext <;> simp }
  let swapL : Module.End R (R × R) :=
    { toFun v := (v.2, v.1)
      map_add' _ _ := by ext <;> simp
      map_smul' _ _ := by ext <;> simp }
  let proj₃ : WitnessLieAlg R →ₗ[R] R :=
    { toFun u := u.toProd.2.2
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let T0 : AlternatingMap R (WitnessLieAlg R) (Module.End R (R × R)) (Fin 1) :=
    AlternatingMap.ofSubsingleton R (WitnessLieAlg R) (Module.End R (R × R)) (0 : Fin 1)
      (proj₃.smulRight swapL)
  let T : ∀ p : ℕ, AlternatingMap R (WitnessLieAlg R) (Module.End R (R × R)) (Fin (p + 1))
    | 0 => T0
    | _ + 1 => 0
  refine ⟨WitnessLieAlg R, inferInstance, inferInstance, witnessRetractGrading R, d, T,
    fun h ↦ ?_⟩
  have hrel := h.rel_zero ⟨(0, 0, 1)⟩
  have hev := LinearMap.congr_fun hrel ((1 : R), (0 : R))
  have ht : ∀ v : R × R, T 0 ![⟨(0, 0, 1)⟩] v = swapL v := fun v ↦ by
    change (1 : R) • swapL v = swapL v
    exact one_smul R (swapL v)
  have hl : (d ∘ₗ T 0 ![⟨(0, 0, 1)⟩]) (1, 0) = ((0 : R), (0 : R)) := by
    rw [LinearMap.comp_apply, ht]
    rfl
  have hr : (T 0 ![⟨(0, 0, 1)⟩] ∘ₗ d) (1, 0) = ((1 : R), (0 : R)) := by
    rw [LinearMap.comp_apply, show d (1, 0) = ((0 : R), (1 : R)) from rfl, ht]
    rfl
  rw [hl, hr] at hev
  exact one_ne_zero (congrArg Prod.fst hev).symm

end Witnesses

end DifferentialGraded
