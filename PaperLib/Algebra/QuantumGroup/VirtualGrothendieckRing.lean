/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.QuantumTorus.NakajimaQuantumTorus

import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Screening Operators, Nakajima Partial Order, and Quantum Virtual Grothendieck Ring

This module formalizes the screening operators, Nakajima dominance partial order, dominant
monomials, Kirillov--Reshetikhin dominant monomials, quantum virtual Grothendieck ring
`QuantizedCartan.frakKq`, height functions `QuantizedCartan.IsHeightFunction`, negative quantum
subtorus `QuantizedCartan.quantumXLe`, truncation map `QuantizedCartan.truncLELinear`, quiver
reflections, and heart subtorus `QuantizedCartan.quantumXHeart`:

1. **Screening exponents, Nakajima order, and `frakKq`**:
   `QuantizedCartan.scrBExp`, `QuantizedCartan.scrBMonomial`, `QuantizedCartan.tscrB`,
   `QuantizedCartan.tscrBUnit`, `QuantizedCartan.scrBSubmonoid`, `QuantizedCartan.nakajimaLE`,
   `QuantizedCartan.nakajimaPartialOrder`, `QuantizedCartan.dominantMonomialSubmonoid`,
   `QuantizedCartan.DominantMonomial`, `QuantizedCartan.krDominantMonomial`,
   `QuantizedCartan.KRMonomial`, `QuantizedCartan.screeningGen`,
   `QuantizedCartan.barAnti_screeningGen`, `QuantizedCartan.frakKiq`, `QuantizedCartan.frakKq`,
   `QuantizedCartan.barAnti_mem_frakKiq`, and `QuantizedCartan.barAnti_mem_frakKq`.
2. **Height functions, compatible readings, truncation `truncLELinear`, and heart subtorus**:
   `QuantizedCartan.IsHeightFunction`, `QuantizedCartan.IsHeightFunction.isBipartiteParity`,
   `QuantizedCartan.negDynkinZero`, `QuantizedCartan.IsCompatibleReading`,
   `QuantizedCartan.IsNegExponent`, `QuantizedCartan.truncLELinear`,
   `QuantizedCartan.IsQuantumPositive.truncLE`, `QuantizedCartan.quantumXLe`,
   `QuantizedCartan.IsSource`, `QuantizedCartan.reflectHeight`,
   `QuantizedCartan.IsHeightFunction.reflect`, `QuantizedCartan.heartDynkinZero`, and
   `QuantizedCartan.quantumXHeart`.

All proofs use standard Lean axioms.

## Main declarations

* `QuantizedCartan.scrBExp`, `QuantizedCartan.tscrB`, `QuantizedCartan.tscrBUnit`,
  `QuantizedCartan.scrBSubmonoid`, `QuantizedCartan.nakajimaLE`,
  `QuantizedCartan.nakajimaPartialOrder`, `QuantizedCartan.dominantMonomialSubmonoid`,
  `QuantizedCartan.DominantMonomial`, `QuantizedCartan.krDominantMonomial`,
  `QuantizedCartan.KRMonomial`
* `QuantizedCartan.screeningGen`, `QuantizedCartan.barAnti_screeningGen`,
  `QuantizedCartan.frakKiq`, `QuantizedCartan.frakKq`, `QuantizedCartan.barAnti_mem_frakKiq`,
  `QuantizedCartan.barAnti_mem_frakKq`
* `QuantizedCartan.IsHeightFunction`, `QuantizedCartan.negDynkinZero`,
  `QuantizedCartan.IsCompatibleReading`, `QuantizedCartan.truncLELinear`,
  `QuantizedCartan.quantumXLe`, `QuantizedCartan.IsSource`, `QuantizedCartan.reflectHeight`,
  `QuantizedCartan.IsHeightFunction.reflect`, `QuantizedCartan.heartDynkinZero`,
  `QuantizedCartan.quantumXHeart`
-/

public section

namespace QuantizedCartan

open QuantumTorus QuantumTorus.LatticeTorus LaurentPolynomial MulOpposite

/-! ### 1. Screening Operators, Nakajima Partial Order, and `frakKq` -/

section ScreeningAndGrothendieck

variable {I : Type*}

theorem zmod2_sub_one_eq_add_one (p : ℤ) :
    ((p - 1 : ℤ) : ZMod 2) = ((p + 1 : ℤ) : ZMod 2) := by
  have h : ((p - 1 : ℤ) : ZMod 2) - ((p + 1 : ℤ) : ZMod 2) = 0 := by
    rw [← Int.cast_sub]
    have hsub : p - 1 - (p + 1) = (-2 : ℤ) := by omega
    rw [hsub]
    decide
  exact sub_eq_zero.mp h

private theorem finsupp_finset_sum_apply {α β γ : Type*} [AddCommMonoid β]
    (s : Finset γ) (f : γ → α →₀ β) (x : α) :
    (∑ c ∈ s, f c) x = ∑ c ∈ s, f c x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

theorem zmod2_eq_of_add_one_ne {a b c : ZMod 2} (h1 : a + 1 = b) (h2 : c ≠ b) :
    a = c := by
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;>
    rcases h01 c with rfl | rfl <;> revert h1 h2 <;> decide

/-- Exponent vector `scrBExp A ε hε i p hp : hDynkin0 I ε →₀ ℤ` of the screening monomial
`B_{i,p} = X_{i,p-1} X_{i,p+1} ∏_{j ~ i} X_{j,p}^{a_{ji}}` for `((p + 1 : ℤ) : ZMod 2) = ε i`. -/
noncomputable def scrBExp [Fintype I] [DecidableEq I] (A : TauCeti.SymmetrizableDatum I)
    (ε : I → ZMod 2) (hε : IsBipartiteParity A ε) (i : I) (p : ℤ)
    (hp : ((p + 1 : ℤ) : ZMod 2) = ε i) : hDynkin0 I ε →₀ ℤ :=
  Finsupp.single (hDynkin0.mk i (p - 1) ((zmod2_sub_one_eq_add_one p).trans hp)) 1 +
  Finsupp.single (hDynkin0.mk i (p + 1) hp) 1 +
  ∑ j ∈ Finset.univ.filter (fun j : I ↦ j ≠ i ∧ A.cartan j i < 0),
    if h : j ≠ i ∧ A.cartan j i < 0 then
      Finsupp.single (hDynkin0.mk j p (zmod2_eq_of_add_one_ne
        (by simpa [Int.cast_add] using hp)
        (((isBipartiteParity_iff A ε).mp hε) j i h.1 h.2))) (A.cartan j i)
    else 0

/-- Definitional unfolding of `scrBExp`. -/
theorem scrBExp_def [Fintype I] [DecidableEq I] (A : TauCeti.SymmetrizableDatum I)
    (ε : I → ZMod 2) (hε : IsBipartiteParity A ε) (i : I) (p : ℤ)
    (hp : ((p + 1 : ℤ) : ZMod 2) = ε i) :
    scrBExp A ε hε i p hp =
      Finsupp.single (hDynkin0.mk i (p - 1) ((zmod2_sub_one_eq_add_one p).trans hp)) 1 +
      Finsupp.single (hDynkin0.mk i (p + 1) hp) 1 +
      ∑ j ∈ Finset.univ.filter (fun j : I ↦ j ≠ i ∧ A.cartan j i < 0),
        if h : j ≠ i ∧ A.cartan j i < 0 then
          Finsupp.single (hDynkin0.mk j p (zmod2_eq_of_add_one_ne
            (by simpa [Int.cast_add] using hp)
            (((isBipartiteParity_iff A ε).mp hε) j i h.1 h.2))) (A.cartan j i)
        else 0 := by
  with_unfolding_all rfl

/-- Entrywise evaluation of `scrBExp A ε hε i p hp` on `x : hDynkin0 I ε`. -/
@[simp, grind =] theorem scrBExp_apply [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (p : ℤ) (hp : ((p + 1 : ℤ) : ZMod 2) = ε i) (x : hDynkin0 I ε) :
    scrBExp A ε hε i p hp x =
      (if x.1 = (i, p - 1) then 1 else 0) +
      (if x.1 = (i, p + 1) then 1 else 0) +
      (if x.1.2 = p ∧ x.1.1 ≠ i ∧ A.cartan x.1.1 i < 0 then A.cartan x.1.1 i else 0) := by
  classical
  rw [scrBExp_def, Finsupp.add_apply, Finsupp.add_apply, finsupp_finset_sum_apply]
  congr 1
  · congr 1
    · by_cases h1 : x.1 = (i, p - 1)
      · have hx1 : hDynkin0.mk i (p - 1) ((zmod2_sub_one_eq_add_one p).trans hp) = x :=
          Subtype.ext (by rw [hDynkin0.mk_fst, h1])
        rw [hx1, Finsupp.single_eq_same, ite_eq_left h1]
      · have hx1 : x ≠ hDynkin0.mk i (p - 1) ((zmod2_sub_one_eq_add_one p).trans hp) :=
          fun h ↦ h1 (by rw [h, hDynkin0.mk_fst])
        rw [Finsupp.single_eq_of_ne hx1, ite_eq_right h1]
    · by_cases h2 : x.1 = (i, p + 1)
      · have hx2 : hDynkin0.mk i (p + 1) hp = x :=
          Subtype.ext (by rw [hDynkin0.mk_fst, h2])
        rw [hx2, Finsupp.single_eq_same, ite_eq_left h2]
      · have hx2 : x ≠ hDynkin0.mk i (p + 1) hp :=
          fun h ↦ h2 (by rw [h, hDynkin0.mk_fst])
        rw [Finsupp.single_eq_of_ne hx2, ite_eq_right h2]
  · by_cases hcond : x.1.2 = p ∧ x.1.1 ≠ i ∧ A.cartan x.1.1 i < 0
    · rw [ite_eq_left hcond]
      have hmem : x.1.1 ∈ Finset.univ.filter (fun j : I ↦ j ≠ i ∧ A.cartan j i < 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond.2⟩
      rw [Finset.sum_eq_single x.1.1]
      · rw [dite_eq_left hcond.2]
        have hxj : hDynkin0.mk x.1.1 p (zmod2_eq_of_add_one_ne
            (by simpa [Int.cast_add] using hp)
            (((isBipartiteParity_iff A ε).mp hε) x.1.1 i hcond.2.1 hcond.2.2)) = x :=
          Subtype.ext (by rw [hDynkin0.mk_fst]; exact Prod.ext rfl hcond.1.symm)
        rw [hxj, Finsupp.single_eq_same]
      · intro j hj hji
        have hjf := (Finset.mem_filter.mp hj).2
        rw [dite_eq_left hjf]
        have hxj : x ≠ hDynkin0.mk j p (zmod2_eq_of_add_one_ne
            (by simpa [Int.cast_add] using hp)
            (((isBipartiteParity_iff A ε).mp hε) j i hjf.1 hjf.2)) := by
          intro h
          have hfst : x.1.1 = j := by
            have h1' := congrArg (fun z : hDynkin0 I ε ↦ z.1.1) h
            simpa [hDynkin0.mk_fst] using h1'
          exact hji hfst.symm
        rw [Finsupp.single_eq_of_ne hxj]
      · intro hnot; exact absurd hmem hnot
    · rw [ite_eq_right hcond]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjf := (Finset.mem_filter.mp hj).2
      rw [dite_eq_left hjf]
      have hxj : x ≠ hDynkin0.mk j p (zmod2_eq_of_add_one_ne
          (by simpa [Int.cast_add] using hp)
          (((isBipartiteParity_iff A ε).mp hε) j i hjf.1 hjf.2)) := by
        intro h
        apply hcond
        have hpj : x.1 = (j, p) := by rw [h, hDynkin0.mk_fst]
        rw [hpj]
        exact ⟨rfl, hjf⟩
      rw [Finsupp.single_eq_of_ne hxj]

/-- Classical screening monomial `B_{i,p} : ClassicalX I ε`. -/
noncomputable def scrBMonomial [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (p : ℤ) (hp : ((p + 1 : ℤ) : ZMod 2) = ε i) : ClassicalX I ε :=
  LatticeTorus.monomial (scrBExp A ε hε i p hp)

/-- Definitional unfolding of `scrBMonomial`. -/
theorem scrBMonomial_def [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (p : ℤ) (hp : ((p + 1 : ℤ) : ZMod 2) = ε i) :
    scrBMonomial A ε hε i p hp = LatticeTorus.monomial (scrBExp A ε hε i p hp) := by
  with_unfolding_all rfl

/-- Bar-invariant quantum screening monomial `tscrB_{i,p} : QuantumX A ε`. -/
noncomputable def tscrB [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (p : ℤ) (hp : ((p + 1 : ℤ) : ZMod 2) = ε i) : QuantumX A ε :=
  barInvMonomial A ε (scrBExp A ε hε i p hp)

/-- Definitional unfolding of `tscrB`. -/
theorem tscrB_def [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (p : ℤ) (hp : ((p + 1 : ℤ) : ZMod 2) = ε i) :
    tscrB A ε hε i p hp = barInvMonomial A ε (scrBExp A ε hε i p hp) := by
  with_unfolding_all rfl

/-- Unit wrapper `tscrBUnit` for `tscrB` in `(QuantumX A ε)ˣ`. -/
noncomputable def tscrBUnit [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (p : ℤ) (hp : ((p + 1 : ℤ) : ZMod 2) = ε i) : (QuantumX A ε)ˣ :=
  barInvMonomialUnit A ε (scrBExp A ε hε i p hp)

/-- Definitional unfolding of `tscrBUnit`. -/
theorem tscrBUnit_def [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (p : ℤ) (hp : ((p + 1 : ℤ) : ZMod 2) = ε i) :
    tscrBUnit A ε hε i p hp = barInvMonomialUnit A ε (scrBExp A ε hε i p hp) := by
  with_unfolding_all rfl

/-- Coercion of `tscrBUnit` to `QuantumX A ε` equals `tscrB`. -/
@[simp] theorem val_tscrBUnit [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (p : ℤ) (hp : ((p + 1 : ℤ) : ZMod 2) = ε i) :
    ((tscrBUnit A ε hε i p hp : (QuantumX A ε)ˣ) : QuantumX A ε) = tscrB A ε hε i p hp := by
  rw [tscrBUnit_def, val_barInvMonomialUnit, tscrB_def]

private theorem ucalN_self_shift_two [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (i : I) (p : ℤ) :
    ucalN A i p i (p + 2) =
      -(A.symmetrizer i : ℤ) +
        (A.symmetrizer i : ℤ) *
          ((∑ j : I, offDiagCartan A i j * offDiagCartan A j i) - 1) := by
  rw [ucalN_def]
  have h1 : tusfb A i i (p - (p + 2) - 1) = 0 := tusfb_zero_of_le_zero A i i (by omega)
  have h2 : tusfb A i i ((p + 2) - p - 1) = (A.symmetrizer i : ℤ) := by
    have heq : (p + 2) - p - 1 = (1 : ℤ) := by omega
    rw [heq, tusfb_one, ite_eq_left rfl]
  have h3 : tusfb A i i (p - (p + 2) + 1) = 0 := tusfb_zero_of_le_zero A i i (by omega)
  have h4 : tusfb A i i ((p + 2) - p + 1) =
      (A.symmetrizer i : ℤ) * ((∑ j : I, offDiagCartan A i j * offDiagCartan A j i) - 1) := by
    have heq : (p + 2) - p + 1 = (3 : ℤ) := by omega
    rw [heq, tusfb_pos A i i (by omega)]
    have h3n : (3 : ℤ).toNat = 3 := rfl
    rw [h3n, cInvMatrix_succ_succ, cInvMatrix_two, cInvMatrix_one]
    simp [Matrix.mul_apply]
  rw [h1, h2, h3, h4]
  ring

private theorem ucalN_adj_shift_one [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) {i j : I} (hij : i ≠ j) (p : ℤ) :
    ucalN A i p j (p + 1) = -(A.symmetrizer i : ℤ) * A.cartan i j := by
  rw [ucalN_def]
  have h1 : tusfb A i j (p - (p + 1) - 1) = 0 := tusfb_zero_of_le_zero A i j (by omega)
  have h2 : tusfb A i j ((p + 1) - p - 1) = 0 := tusfb_zero_of_le_zero A i j (by omega)
  have h3 : tusfb A i j (p - (p + 1) + 1) = 0 := tusfb_zero_of_le_zero A i j (by omega)
  have h4 : tusfb A i j ((p + 1) - p + 1) = -(A.symmetrizer i : ℤ) * A.cartan i j := by
    have heq : (p + 1) - p + 1 = (2 : ℤ) := by omega
    rw [heq, tusfb_pos A i j (by omega)]
    have h2n : (2 : ℤ).toNat = 2 := rfl
    rw [h2n, cInvMatrix_two, Matrix.neg_apply, offDiagCartan_of_ne A hij]
    ring
  rw [h1, h2, h3, h4]
  ring

/-- Key commutation pairing:
`negUcalNForm A ε (Finsupp.single (hDynkin0.mk i p hp) 1) (scrBExp A ε hε i (p + 1) hp') =
  2 * d_i`. -/
@[simp] theorem negUcalNForm_single_scrBExp [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (p : ℤ) (hp : (p : ZMod 2) = ε i)
    (hp' : ((p + 1 + 1 : ℤ) : ZMod 2) = ε i) :
    negUcalNForm A ε (Finsupp.single (hDynkin0.mk i p hp) 1)
        (scrBExp A ε hε i (p + 1) hp') =
      2 * (A.symmetrizer i : ℤ) := by
  set x := hDynkin0.mk i p hp
  set b := scrBExp A ε hε i (p + 1) hp'
  have hb_eq : b =
      Finsupp.single (hDynkin0.mk i p hp) 1 +
      Finsupp.single (hDynkin0.mk i (p + 1 + 1) hp') 1 +
      ∑ j ∈ Finset.univ.filter (fun j : I ↦ j ≠ i ∧ A.cartan j i < 0),
        if h : j ≠ i ∧ A.cartan j i < 0 then
          Finsupp.single (hDynkin0.mk j (p + 1) (zmod2_eq_of_add_one_ne
            (by simpa [Int.cast_add] using hp')
            (((isBipartiteParity_iff A ε).mp hε) j i h.1 h.2))) (A.cartan j i)
        else 0 := by
    classical
    ext y
    rw [Finsupp.add_apply, Finsupp.add_apply, finsupp_finset_sum_apply]
    simp only [b, scrBExp_apply]
    have hm1 : p + 1 - 1 = p := by omega
    rw [hm1]
    congr 1
    · congr 1
      · by_cases h1 : y.1 = (i, p)
        · have hy1 : hDynkin0.mk i p hp = y := Subtype.ext (by rw [hDynkin0.mk_fst, h1])
          rw [hy1, Finsupp.single_eq_same, ite_eq_left h1]
        · have hy1 : y ≠ hDynkin0.mk i p hp := fun h ↦ h1 (by rw [h, hDynkin0.mk_fst])
          rw [Finsupp.single_eq_of_ne hy1, ite_eq_right h1]
      · by_cases h2 : y.1 = (i, p + 1 + 1)
        · have hy2 : hDynkin0.mk i (p + 1 + 1) hp' = y :=
            Subtype.ext (by rw [hDynkin0.mk_fst, h2])
          rw [hy2, Finsupp.single_eq_same, ite_eq_left h2]
        · have hy2 : y ≠ hDynkin0.mk i (p + 1 + 1) hp' :=
            fun h ↦ h2 (by rw [h, hDynkin0.mk_fst])
          rw [Finsupp.single_eq_of_ne hy2, ite_eq_right h2]
    · by_cases hcond : y.1.2 = p + 1 ∧ y.1.1 ≠ i ∧ A.cartan y.1.1 i < 0
      · rw [ite_eq_left hcond]
        have hmem : y.1.1 ∈ Finset.univ.filter (fun j : I ↦ j ≠ i ∧ A.cartan j i < 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond.2⟩
        rw [Finset.sum_eq_single y.1.1]
        · rw [dite_eq_left hcond.2]
          have hyj : hDynkin0.mk y.1.1 (p + 1) (zmod2_eq_of_add_one_ne
              (by simpa [Int.cast_add] using hp')
              (((isBipartiteParity_iff A ε).mp hε) y.1.1 i hcond.2.1 hcond.2.2)) = y :=
            Subtype.ext (by rw [hDynkin0.mk_fst]; exact Prod.ext rfl hcond.1.symm)
          rw [hyj, Finsupp.single_eq_same]
        · intro j hj hji
          have hjf := (Finset.mem_filter.mp hj).2
          rw [dite_eq_left hjf]
          have hyj : y ≠ hDynkin0.mk j (p + 1) (zmod2_eq_of_add_one_ne
              (by simpa [Int.cast_add] using hp')
              (((isBipartiteParity_iff A ε).mp hε) j i hjf.1 hjf.2)) := by
            intro h
            have hfst : y.1.1 = j := by
              have h1' := congrArg (fun z : hDynkin0 I ε ↦ z.1.1) h
              simpa [hDynkin0.mk_fst] using h1'
            exact hji hfst.symm
          rw [Finsupp.single_eq_of_ne hyj]
        · intro hnot; exact absurd hmem hnot
      · rw [ite_eq_right hcond]
        symm
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjf := (Finset.mem_filter.mp hj).2
        rw [dite_eq_left hjf]
        have hyj : y ≠ hDynkin0.mk j (p + 1) (zmod2_eq_of_add_one_ne
            (by simpa [Int.cast_add] using hp')
            (((isBipartiteParity_iff A ε).mp hε) j i hjf.1 hjf.2)) := by
          intro h
          apply hcond
          have hpj : y.1 = (j, p + 1) := by rw [h, hDynkin0.mk_fst]
          rw [hpj]
          exact ⟨rfl, hjf⟩
        rw [Finsupp.single_eq_of_ne hyj]
  rw [hb_eq, map_add, map_add, map_sum]
  have hsum_term : (∑ j ∈ Finset.univ.filter (fun j : I ↦ j ≠ i ∧ A.cartan j i < 0),
      (negUcalNForm A ε (Finsupp.single x 1))
        (if h : j ≠ i ∧ A.cartan j i < 0 then
          Finsupp.single (hDynkin0.mk j (p + 1) (zmod2_eq_of_add_one_ne
            (by simpa [Int.cast_add] using hp')
            (((isBipartiteParity_iff A ε).mp hε) j i h.1 h.2))) (A.cartan j i)
        else 0)) =
      ∑ j ∈ Finset.univ.filter (fun j : I ↦ j ≠ i ∧ A.cartan j i < 0),
        -(A.cartan j i * ucalN A i p j (p + 1)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjf := (Finset.mem_filter.mp hj).2
    rw [dite_eq_left hjf, negUcalNForm_single]
    simp only [x, hDynkin0.mk_fst, one_mul]
  rw [hsum_term]
  simp only [negUcalNForm_single, x, hDynkin0.mk_fst, one_mul, mul_one, ucalN_self, neg_zero,
    zero_add]
  have hp2 : p + 1 + 1 = p + 2 := by omega
  rw [hp2, ucalN_self_shift_two]
  have hsum_adj : (∑ j ∈ Finset.univ.filter (fun j : I ↦ j ≠ i ∧ A.cartan j i < 0),
      -(A.cartan j i * ucalN A i p j (p + 1))) =
      (A.symmetrizer i : ℤ) * ∑ j : I, offDiagCartan A i j * offDiagCartan A j i := by
    rw [Finset.mul_sum]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : I ↦ j ≠ i ∧ A.cartan j i < 0)]
    have hrest0 : (∑ j ∈ Finset.univ.filter (fun j : I ↦ ¬(j ≠ i ∧ A.cartan j i < 0)),
        (A.symmetrizer i : ℤ) * (offDiagCartan A i j * offDiagCartan A j i)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hnot := (Finset.mem_filter.mp hj).2
      by_cases hji : j = i
      · subst hji; simp
      · have hge : 0 ≤ A.cartan j i := not_lt.mp fun hlt ↦ hnot ⟨hji, hlt⟩
        have hle : A.cartan j i ≤ 0 := A.offDiag_nonpos j i hji
        have h0 : A.cartan j i = 0 := le_antisymm hle hge
        rw [offDiagCartan_of_ne A hji, h0, mul_zero, mul_zero]
    rw [hrest0, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjf := (Finset.mem_filter.mp hj).2
    have hij : i ≠ j := Ne.symm hjf.1
    rw [ucalN_adj_shift_one A hij p, offDiagCartan_of_ne A hij, offDiagCartan_of_ne A hjf.1]
    ring
  rw [hsum_adj]
  ring

/-- Additive submonoid of `hDynkin0 I ε →₀ ℤ` generated by screening exponents
`scrBExp A ε hε i p hp`. -/
noncomputable def scrBSubmonoid [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε) :
    AddSubmonoid (hDynkin0 I ε →₀ ℤ) :=
  AddSubmonoid.closure
    { u | ∃ (i : I) (p : ℤ) (hp : ((p + 1 : ℤ) : ZMod 2) = ε i),
      u = scrBExp A ε hε i p hp }

/-- Definitional unfolding of `scrBSubmonoid`. -/
theorem scrBSubmonoid_def [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε) :
    scrBSubmonoid A ε hε =
      AddSubmonoid.closure
        { u | ∃ (i : I) (p : ℤ) (hp : ((p + 1 : ℤ) : ZMod 2) = ε i),
          u = scrBExp A ε hε i p hp } := by
  with_unfolding_all rfl

private theorem scrBExp_top_one [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (p : ℤ) (hp : ((p + 1 : ℤ) : ZMod 2) = ε i) :
    scrBExp A ε hε i p hp (hDynkin0.mk i (p + 1) hp) = 1 := by
  rw [scrBExp_apply, hDynkin0.mk_fst]
  have h1 : (i, p + 1) ≠ (i, p - 1) := fun h ↦ by have := congrArg Prod.snd h; omega
  have h3 : ¬(p + 1 = p ∧ i ≠ i ∧ A.cartan i i < 0) := fun h ↦ h.2.1 rfl
  rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_right h3, zero_add, add_zero]

private theorem scrBExp_height_le_top [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (p : ℤ) (hp : ((p + 1 : ℤ) : ZMod 2) = ε i)
    (x : hDynkin0 I ε) (hx : x ∈ (scrBExp A ε hε i p hp).support) :
    x.1.2 ≤ p + 1 := by
  rw [Finsupp.mem_support_iff, scrBExp_apply] at hx
  by_contra hlt
  have hgt : p + 1 < x.1.2 := not_le.mp hlt
  have h1 : x.1 ≠ (i, p - 1) := fun h ↦ by rw [h] at hgt; omega
  have h2 : x.1 ≠ (i, p + 1) := fun h ↦ by rw [h] at hgt; omega
  have h3 : ¬(x.1.2 = p ∧ x.1.1 ≠ i ∧ A.cartan x.1.1 i < 0) := fun h ↦ by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, add_zero, add_zero] at hx
  exact hx rfl

private theorem scrBExp_at_height_ge_nonneg [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (p : ℤ) (hp : ((p + 1 : ℤ) : ZMod 2) = ε i)
    (x : hDynkin0 I ε) (hx : p + 1 ≤ x.1.2) :
    0 ≤ scrBExp A ε hε i p hp x := by
  rw [scrBExp_apply]
  have h1 : x.1 ≠ (i, p - 1) := fun h ↦ by rw [h] at hx; omega
  have h3 : ¬(x.1.2 = p ∧ x.1.1 ≠ i ∧ A.cartan x.1.1 i < 0) := fun h ↦ by omega
  rw [ite_eq_right h1, ite_eq_right h3, zero_add, add_zero]
  split_ifs <;> omega

private noncomputable def topHeight {ε : I → ZMod 2} (u : hDynkin0 I ε →₀ ℤ) : ℤ :=
  if h : u.support.Nonempty then (u.support.image fun x ↦ x.1.2).max' (h.image _) else 0

private theorem topHeight_scrBExp [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (p : ℤ) (hp : ((p + 1 : ℤ) : ZMod 2) = ε i) :
    topHeight (scrBExp A ε hε i p hp) = p + 1 := by
  set x₀ := hDynkin0.mk i (p + 1) hp
  have hx₀ : x₀ ∈ (scrBExp A ε hε i p hp).support :=
    Finsupp.mem_support_iff.mpr (by rw [scrBExp_top_one]; omega)
  have hne : (scrBExp A ε hε i p hp).support.Nonempty := ⟨x₀, hx₀⟩
  rw [topHeight, dite_eq_left hne]
  refine le_antisymm ?_ ?_
  · refine Finset.max'_le _ _ _ fun q hq ↦ ?_
    rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
    exact scrBExp_height_le_top A ε hε i p hp x hx
  · exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨x₀, hx₀, by simp [x₀]⟩)

private theorem addSubmonoid_closure_eq_sum_list {M : Type*} [AddCommMonoid M] (S : Set M)
    {x : M} (hx : x ∈ AddSubmonoid.closure S) :
    ∃ L : List M, (∀ a ∈ L, a ∈ S) ∧ x = L.sum := by
  induction hx using AddSubmonoid.closure_induction with
  | mem a ha => exact ⟨[a], fun b hb ↦ (List.mem_singleton.mp hb) ▸ ha, (List.sum_singleton).symm⟩
  | zero => exact ⟨[], fun _ h ↦ absurd h (by simp), rfl⟩
  | add a b _ _ iha ihb =>
    rcases iha with ⟨La, hLa, rfl⟩
    rcases ihb with ⟨Lb, hLb, rfl⟩
    exact ⟨La ++ Lb, fun c hc ↦ (List.mem_append.mp hc).elim (hLa c) (hLb c),
      (List.sum_append).symm⟩

private theorem list_sum_eval_nonneg {α : Type*} (L : List (α →₀ ℤ)) (x : α)
    (hnonneg : ∀ a ∈ L, 0 ≤ a x) : 0 ≤ L.sum x := by
  induction L with
  | nil => simp
  | cons b t ih =>
    rw [List.sum_cons, Finsupp.add_apply]
    exact add_nonneg (hnonneg b List.mem_cons_self)
      (ih fun y hy ↦ hnonneg y (List.mem_cons.mpr (Or.inr hy)))

private theorem list_sum_eval_pos_of_mem {α : Type*} (L : List (α →₀ ℤ)) (x : α)
    (hnonneg : ∀ a ∈ L, 0 ≤ a x) (a₀ : α →₀ ℤ) (ha₀ : a₀ ∈ L) (hpos : 0 < a₀ x) :
    0 < L.sum x := by
  induction L with
  | nil => simp at ha₀
  | cons b t ih =>
    rw [List.sum_cons, Finsupp.add_apply]
    have hb : 0 ≤ b x := hnonneg b List.mem_cons_self
    rcases List.mem_cons.mp ha₀ with rfl | ht
    · have ht_nn : 0 ≤ t.sum x :=
        list_sum_eval_nonneg t x (fun y hy ↦ hnonneg y (List.mem_cons.mpr (Or.inr hy)))
      omega
    · have ht_pos : 0 < t.sum x :=
        ih (fun y hy ↦ hnonneg y (List.mem_cons.mpr (Or.inr hy))) ht
      omega

private theorem scrBSubmonoid_salient [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    {u v : hDynkin0 I ε →₀ ℤ} (hu : u ∈ scrBSubmonoid A ε hε) (hv : v ∈ scrBSubmonoid A ε hε)
    (huv : u + v = 0) : u = 0 := by
  by_contra hu0
  rw [scrBSubmonoid_def] at hu hv
  obtain ⟨Lu, hLu, rfl⟩ := addSubmonoid_closure_eq_sum_list _ hu
  obtain ⟨Lv, hLv, rfl⟩ := addSubmonoid_closure_eq_sum_list _ hv
  let L := Lu ++ Lv
  have hL_mem : ∀ a ∈ L, ∃ (i : I) (p : ℤ) (hp : ((p + 1 : ℤ) : ZMod 2) = ε i),
      a = scrBExp A ε hε i p hp := fun a ha ↦
    (List.mem_append.mp ha).elim (hLu a) (hLv a)
  have hL_ne : L ≠ [] := by
    intro hemp
    have : Lu = [] := (List.append_eq_nil_iff.mp hemp).1
    subst this
    exact hu0 List.sum_nil
  have hmap_ne : (L.map topHeight).toFinset.Nonempty := by
    rcases List.exists_mem_of_ne_nil L hL_ne with ⟨a, ha⟩
    exact ⟨topHeight a, List.mem_toFinset.mpr (List.mem_map_of_mem ha)⟩
  set M := (L.map topHeight).toFinset.max' hmap_ne
  have hM_mem : M ∈ L.map topHeight := List.mem_toFinset.mp (Finset.max'_mem _ hmap_ne)
  rcases List.mem_map.mp hM_mem with ⟨a₀, ha₀, htop₀⟩
  rcases hL_mem a₀ ha₀ with ⟨i₀, p₀, hp₀, rfl⟩
  rw [topHeight_scrBExp] at htop₀
  set x₀ := hDynkin0.mk i₀ (p₀ + 1) hp₀
  have hnn : ∀ a ∈ L, 0 ≤ a x₀ := by
    intro a ha
    rcases hL_mem a ha with ⟨i, p, hp, rfl⟩
    have hle : p + 1 ≤ p₀ + 1 := by
      have hm : topHeight (scrBExp A ε hε i p hp) ≤ M :=
        Finset.le_max' _ _ (List.mem_toFinset.mpr (List.mem_map_of_mem ha))
      rw [topHeight_scrBExp] at hm
      omega
    have hle' : p + 1 ≤ x₀.1.2 := by rw [hDynkin0.mk_fst]; exact hle
    exact scrBExp_at_height_ge_nonneg A ε hε i p hp x₀ hle'
  have hpos : 0 < L.sum x₀ :=
    list_sum_eval_pos_of_mem L x₀ hnn (scrBExp A ε hε i₀ p₀ hp₀) ha₀
      (by rw [scrBExp_top_one]; omega)
  have hzero : L.sum x₀ = 0 := by
    have hsum_eq : L.sum = Lu.sum + Lv.sum := List.sum_append
    rw [hsum_eq, huv, Finsupp.coe_zero, Pi.zero_apply]
  omega

/-- Nakajima dominance partial order on `hDynkin0 I ε →₀ ℤ`: `u ≤ v` iff `v - u ∈ scrBSubmonoid`. -/
def nakajimaLE [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (u v : hDynkin0 I ε →₀ ℤ) : Prop :=
  v - u ∈ scrBSubmonoid A ε hε

/-- Unapplied definitional unfolding of `nakajimaLE`. -/
theorem nakajimaLE_def [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε) :
    nakajimaLE A ε hε = fun u v : hDynkin0 I ε →₀ ℤ ↦ v - u ∈ scrBSubmonoid A ε hε := by
  with_unfolding_all rfl

/-- Characterization of `nakajimaLE A ε hε u v`. -/
@[simp] theorem nakajimaLE_iff [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (u v : hDynkin0 I ε →₀ ℤ) :
    nakajimaLE A ε hε u v ↔ v - u ∈ scrBSubmonoid A ε hε := by
  with_unfolding_all exact Iff.rfl

/-- `PartialOrder` structure on `hDynkin0 I ε →₀ ℤ` induced by `nakajimaLE A ε hε`. -/
@[instance_reducible]
def nakajimaPartialOrder [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε) :
    PartialOrder (hDynkin0 I ε →₀ ℤ) where
  le := nakajimaLE A ε hε
  lt u v := nakajimaLE A ε hε u v ∧ ¬nakajimaLE A ε hε v u
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl u := by
    rw [nakajimaLE_iff, sub_self]
    exact (scrBSubmonoid A ε hε).zero_mem
  le_trans u v w huv hvw := by
    rw [nakajimaLE_iff] at huv hvw ⊢
    have heq : w - u = (w - v) + (v - u) := by abel
    rw [heq]
    exact (scrBSubmonoid A ε hε).add_mem hvw huv
  le_antisymm u v huv hvu := by
    rw [nakajimaLE_iff] at huv hvu
    have hsum : (v - u) + (u - v) = 0 := by abel
    have hzero : v - u = 0 := scrBSubmonoid_salient A ε hε huv hvu hsum
    exact (sub_eq_zero.mp hzero).symm

/-- Definitional unfolding of `nakajimaPartialOrder`. -/
theorem nakajimaPartialOrder_def [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε) :
    nakajimaPartialOrder A ε hε =
      ({ le := nakajimaLE A ε hε
         lt := fun u v ↦ nakajimaLE A ε hε u v ∧ ¬nakajimaLE A ε hε v u
         lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
         le_refl := fun u ↦ by
           rw [nakajimaLE_iff, sub_self]
           exact (scrBSubmonoid A ε hε).zero_mem
         le_trans := fun u v w huv hvw ↦ by
           rw [nakajimaLE_iff] at huv hvw ⊢
           rw [show w - u = (w - v) + (v - u) by abel]
           exact (scrBSubmonoid A ε hε).add_mem hvw huv
         le_antisymm := fun u v huv hvu ↦ by
           rw [nakajimaLE_iff] at huv hvu
           exact (sub_eq_zero.mp (scrBSubmonoid_salient A ε hε huv hvu (by abel))).symm } :
        PartialOrder (hDynkin0 I ε →₀ ℤ)) := by
  with_unfolding_all rfl

/-- Order characterization for `nakajimaPartialOrder`. -/
theorem nakajimaPartialOrder_le_iff [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (u v : hDynkin0 I ε →₀ ℤ) :
    @LE.le (hDynkin0 I ε →₀ ℤ) (nakajimaPartialOrder A ε hε).toLE u v ↔
      nakajimaLE A ε hε u v := by
  with_unfolding_all exact Iff.rfl

/-- Additive submonoid of dominant exponents `m : hDynkin0 I ε →₀ ℤ` with `∀ x, 0 ≤ m x`. -/
@[expose] def dominantMonomialSubmonoid (I : Type*) (ε : I → ZMod 2) :
    AddSubmonoid (hDynkin0 I ε →₀ ℤ) where
  carrier := { m | ∀ x, 0 ≤ m x }
  zero_mem' _ := le_rfl
  add_mem' hm₁ hm₂ x := add_nonneg (hm₁ x) (hm₂ x)

/-- Definitional unfolding of `dominantMonomialSubmonoid`. -/
theorem dominantMonomialSubmonoid_def (I : Type*) (ε : I → ZMod 2) :
    (dominantMonomialSubmonoid I ε : Set (hDynkin0 I ε →₀ ℤ)) =
      { m | ∀ x, 0 ≤ m x } :=
  rfl

/-- Membership characterization for `dominantMonomialSubmonoid`. -/
@[simp] theorem mem_dominantMonomialSubmonoid_iff {I : Type*} {ε : I → ZMod 2}
    (m : hDynkin0 I ε →₀ ℤ) :
    m ∈ dominantMonomialSubmonoid I ε ↔ ∀ x, 0 ≤ m x :=
  Iff.rfl

/-- Dominant monomials `M_+ = { m ∈ M ∣ ∀ x, 0 ≤ m x }`. -/
abbrev DominantMonomial (I : Type*) (ε : I → ZMod 2) : Type _ :=
  dominantMonomialSubmonoid I ε

private theorem finsupp_finset_sum_apply_vgr {α β γ : Type*} [AddCommMonoid β]
    (s : Finset γ) (f : γ → α →₀ β) (x : α) :
    (∑ c ∈ s, f c) x = ∑ c ∈ s, f c x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

/-- Exponent vector `m^{(i)}[p, s] : hDynkin0 I ε →₀ ℤ` of the Kirillov--Reshetikhin dominant
monomial. -/
@[expose] noncomputable def krMonomialCarrier (ε : I → ZMod 2)
    (i : I) (p s : ℤ) : hDynkin0 I ε →₀ ℤ :=
  let _ := Classical.decEq I
  ∑ u ∈ Finset.Icc p s,
    if h : (u : ZMod 2) = ε i then Finsupp.single (hDynkin0.mk i u h) 1 else 0

/-- Entrywise evaluation of `krMonomialCarrier`. -/
theorem krMonomialCarrier_apply [DecidableEq I] (ε : I → ZMod 2)
    (i : I) (p s : ℤ) (x : hDynkin0 I ε) :
    krMonomialCarrier ε i p s x =
      if x.1.1 = i ∧ p ≤ x.1.2 ∧ x.1.2 ≤ s then 1 else 0 := by
  classical
  have hdef : krMonomialCarrier ε i p s =
      ∑ u ∈ Finset.Icc p s,
        if h : (u : ZMod 2) = ε i then Finsupp.single (hDynkin0.mk i u h) 1 else 0 := by
    with_unfolding_all rfl
  rw [hdef, finsupp_finset_sum_apply_vgr]
  by_cases hcond : x.1.1 = i ∧ p ≤ x.1.2 ∧ x.1.2 ≤ s
  · rw [ite_eq_left hcond]
    have hmem : x.1.2 ∈ Finset.Icc p s := Finset.mem_Icc.mpr hcond.2
    rw [Finset.sum_eq_single x.1.2]
    · have hxpar : (x.1.2 : ZMod 2) = ε i := hcond.1 ▸ x.2
      rw [dite_eq_left hxpar]
      have hxmk : hDynkin0.mk i x.1.2 hxpar = x :=
        Subtype.ext (by
          rw [hDynkin0.mk_fst]
          exact Prod.ext hcond.1.symm rfl)
      rw [hxmk, Finsupp.single_eq_same]
    · intro u _ hux
      by_cases hu : (u : ZMod 2) = ε i
      · rw [dite_eq_left hu]
        have hne : x ≠ hDynkin0.mk i u hu := by
          intro h
          have h1 := congrArg (fun z : hDynkin0 I ε ↦ z.1.2) h
          rw [hDynkin0.mk_fst] at h1
          exact hux h1.symm
        rw [Finsupp.single_eq_of_ne hne]
      · rw [dite_eq_right hu, Finsupp.zero_apply]
    · intro hnot; exact absurd hmem hnot
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have huicc := Finset.mem_Icc.mp hu
    by_cases hpar : (u : ZMod 2) = ε i
    · rw [dite_eq_left hpar]
      have hne : x ≠ hDynkin0.mk i u hpar := by
        intro h
        apply hcond
        have hp : x.1 = (i, u) := by
          rw [h, hDynkin0.mk_fst]
        exact ⟨congrArg Prod.fst hp, (congrArg Prod.snd hp).symm ▸ huicc.1,
          (congrArg Prod.snd hp).symm ▸ huicc.2⟩
      rw [Finsupp.single_eq_of_ne hne]
    · rw [dite_eq_right hpar, Finsupp.zero_apply]

/-- Nonnegativity of `krMonomialCarrier` at every coordinate. -/
theorem krMonomialCarrier_nonneg (ε : I → ZMod 2) (i : I) (p s : ℤ)
    (x : hDynkin0 I ε) :
    0 ≤ krMonomialCarrier ε i p s x := by
  classical
  rw [krMonomialCarrier_apply]
  split_ifs <;> decide

/-- Kirillov--Reshetikhin dominant monomial `m^{(i)}[p, s] : DominantMonomial I ε` for
`(i, p), (i, s) ∈ Δ_0`. -/
@[expose] noncomputable def krDominantMonomial (ε : I → ZMod 2) (i : I) (p s : ℤ)
    (_hp : (p : ZMod 2) = ε i) (_hs : (s : ZMod 2) = ε i) :
    DominantMonomial I ε :=
  ⟨krMonomialCarrier ε i p s, krMonomialCarrier_nonneg ε i p s⟩

/-- Definitional unfolding of `krDominantMonomial`. -/
theorem krDominantMonomial_def (ε : I → ZMod 2) (i : I) (p s : ℤ)
    (hp : (p : ZMod 2) = ε i) (hs : (s : ZMod 2) = ε i) :
    krDominantMonomial ε i p s hp hs =
      ⟨krMonomialCarrier ε i p s, krMonomialCarrier_nonneg ε i p s⟩ := by
  with_unfolding_all rfl

/-- Underlying exponent vector of `krDominantMonomial`. -/
@[simp] theorem coe_krDominantMonomial (ε : I → ZMod 2) (i : I) (p s : ℤ)
    (hp : (p : ZMod 2) = ε i) (hs : (s : ZMod 2) = ε i) :
    ((krDominantMonomial ε i p s hp hs : DominantMonomial I ε) : hDynkin0 I ε →₀ ℤ) =
      krMonomialCarrier ε i p s := by
  with_unfolding_all rfl

/-- Entrywise evaluation of `krDominantMonomial`. -/
theorem krDominantMonomial_apply [DecidableEq I] (ε : I → ZMod 2) (i : I) (p s : ℤ)
    (hp : (p : ZMod 2) = ε i) (hs : (s : ZMod 2) = ε i) (x : hDynkin0 I ε) :
    (krDominantMonomial ε i p s hp hs : hDynkin0 I ε →₀ ℤ) x =
      if x.1.1 = i ∧ p ≤ x.1.2 ∧ x.1.2 ≤ s then 1 else 0 :=
  krMonomialCarrier_apply ε i p s x

/-- Empty-interval vanishing `krDominantMonomial ε i p s hp hs = 0` when `s < p`. -/
@[simp] theorem krDominantMonomial_zero_of_lt (ε : I → ZMod 2) (i : I) {p s : ℤ}
    (hp : (p : ZMod 2) = ε i) (hs : (s : ZMod 2) = ε i) (hlt : s < p) :
    krDominantMonomial ε i p s hp hs = 0 := by
  classical
  ext x
  rw [coe_krDominantMonomial, krMonomialCarrier_apply]
  have hnot : ¬(x.1.1 = i ∧ p ≤ x.1.2 ∧ x.1.2 ≤ s) := fun h ↦ by omega
  rw [ite_eq_right hnot]
  rfl

/-- Kirillov--Reshetikhin dominant monomial
`m^{(i)}[p, s] = ∏_{p ≤ u ≤ s, (i, u) ∈ Δ_0} X_{i,u}`. -/
noncomputable def KRMonomial (ε : I → ZMod 2) (i : I) (p s : ℤ) :
    ClassicalX I ε :=
  LatticeTorus.monomial
    (∑ u ∈ Finset.Icc p s,
      if h : (u : ZMod 2) = ε i then Finsupp.single (hDynkin0.mk i u h) 1 else 0)

/-- Definitional unfolding of `KRMonomial`. -/
theorem krMonomial_def (ε : I → ZMod 2) (i : I) (p s : ℤ) :
    KRMonomial ε i p s = LatticeTorus.monomial
      (∑ u ∈ Finset.Icc p s,
        if h : (u : ZMod 2) = ε i then Finsupp.single (hDynkin0.mk i u h) 1 else 0) := by
  with_unfolding_all rfl

/-- Screening generator
`S_{i,p} = tX_{i,p} * (1 + T (-2 * d_i) • tscrB_{i,p+1}^{-1}) : QuantumX A ε`. -/
noncomputable def screeningGen [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (p : ℤ) (hp : (p : ZMod 2) = ε i) : QuantumX A ε :=
  have hp' : ((p + 1 + 1 : ℤ) : ZMod 2) = ε i :=
    (show p + 1 + 1 = p + 2 by omega) ▸ (hDynkin0_add_two_iff ε i p).mpr hp
  tX A ε (hDynkin0.mk i p hp) *
    (1 + (LaurentPolynomial.T (-2 * (A.symmetrizer i : ℤ)) : LaurentPolynomial ℤ) •
      barInvMonomial A ε (-scrBExp A ε hε i (p + 1) hp'))

/-- Definitional unfolding of `screeningGen`. -/
theorem screeningGen_def [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (p : ℤ) (hp : (p : ZMod 2) = ε i) :
    screeningGen A ε hε i p hp =
      tX A ε (hDynkin0.mk i p hp) *
        (1 + (LaurentPolynomial.T (-2 * (A.symmetrizer i : ℤ)) : LaurentPolynomial ℤ) •
          barInvMonomial A ε (-scrBExp A ε hε i (p + 1)
            ((show p + 1 + 1 = p + 2 by omega) ▸ (hDynkin0_add_two_iff ε i p).mpr hp))) := by
  with_unfolding_all rfl

private theorem laurentTUnit_zpow_eq (k : ℤ) :
    ((LatticeTorus.laurentTUnit ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      LaurentPolynomial.T k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    change (LaurentPolynomial.T (m : ℤ) : LaurentPolynomial ℤ) * LaurentPolynomial.T 1 =
      LaurentPolynomial.T (m + 1)
    rw [← LaurentPolynomial.T_add]
  | pred m ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    change (LaurentPolynomial.T (-m : ℤ) : LaurentPolynomial ℤ) * LaurentPolynomial.T (-1) =
      LaurentPolynomial.T (-m - 1)
    rw [← LaurentPolynomial.T_add, sub_eq_add_neg]

private theorem barInvMonomial_neg_mul_tX [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (p : ℤ) (hp : (p : ZMod 2) = ε i) :
    let hp' : ((p + 1 + 1 : ℤ) : ZMod 2) = ε i :=
      (show p + 1 + 1 = p + 2 by omega) ▸ (hDynkin0_add_two_iff ε i p).mpr hp
    let b := scrBExp A ε hε i (p + 1) hp'
    let x := hDynkin0.mk i p hp
    barInvMonomial A ε (-b) * tX A ε x =
      (LaurentPolynomial.T (-4 * (A.symmetrizer i : ℤ)) : LaurentPolynomial ℤ) •
        (tX A ε x * barInvMonomial A ε (-b)) := by
  intro hp' b x
  set s : ℤ := (-b).sum fun a n ↦ (A.symmetrizer a.1.1 : ℤ) * n
  set d : ℤ := (A.symmetrizer i : ℤ)
  have hb_pairing : negUcalNForm A ε (Finsupp.single x 1) b = 2 * d :=
    negUcalNForm_single_scrBExp A ε hε i p hp hp'
  have hneg1 : negUcalNForm A ε (Finsupp.single x 1) (-b) = -(2 * d) := by
    rw [map_neg, hb_pairing]
  have hneg2 : negUcalNForm A ε (-b) (Finsupp.single x 1) = 2 * d := by
    rw [(isAlternatingForm_negUcalNForm A ε).neg_swap (-b) (Finsupp.single x 1), hneg1, neg_neg]
  rw [barInvMonomial_def, tX_def]
  change ((LaurentPolynomial.T s : LaurentPolynomial ℤ) •
      (LatticeTorus.monomial (-b) : QuantumX A ε)) *
      (LatticeTorus.monomial (Finsupp.single x 1) : QuantumX A ε) =
    (LaurentPolynomial.T (-4 * d) : LaurentPolynomial ℤ) •
      ((LatticeTorus.monomial (Finsupp.single x 1) : QuantumX A ε) *
        ((LaurentPolynomial.T s : LaurentPolynomial ℤ) •
          (LatticeTorus.monomial (-b) : QuantumX A ε)))
  rw [smul_mul_assoc, LatticeTorus.monomial_mul_monomial, mul_smul_comm,
    LatticeTorus.monomial_mul_monomial, hneg2, hneg1, neg_neg, laurentTUnit_zpow_eq,
    laurentTUnit_zpow_eq, smul_smul, smul_smul, smul_smul, ← LaurentPolynomial.T_add,
    ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, add_comm (-b) (Finsupp.single x 1)]
  congr 2
  ring

/-- `barAntiEquiv` twists `screeningGen A ε hε i p hp` by `T (2 * d_i)`. -/
@[simp] theorem barAnti_screeningGen [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) (p : ℤ) (hp : (p : ZMod 2) = ε i) :
    unop (barAntiEquiv A ε (screeningGen A ε hε i p hp)) =
      (LaurentPolynomial.T (2 * (A.symmetrizer i : ℤ)) : LaurentPolynomial ℤ) •
        screeningGen A ε hε i p hp := by
  set hp' : ((p + 1 + 1 : ℤ) : ZMod 2) = ε i :=
    (show p + 1 + 1 = p + 2 by omega) ▸ (hDynkin0_add_two_iff ε i p).mpr hp
  set b := scrBExp A ε hε i (p + 1) hp'
  set x := hDynkin0.mk i p hp
  set d : ℤ := (A.symmetrizer i : ℤ)
  have hx1 : x.1.1 = i := congrArg Prod.fst (hDynkin0.mk_fst i p hp)
  rw [screeningGen_def, mul_add, mul_one, map_add, unop_add, barAnti_tX]
  have h2 : unop (barAntiEquiv A ε
      (tX A ε x * ((LaurentPolynomial.T (-2 * d) : LaurentPolynomial ℤ) •
        barInvMonomial A ε (-b)))) =
      (LaurentPolynomial.T (2 * d) : LaurentPolynomial ℤ) •
        (tX A ε x * ((LaurentPolynomial.T (-2 * d) : LaurentPolynomial ℤ) •
          barInvMonomial A ε (-b))) := by
    rw [map_mul, unop_mul, barAnti_smul, LaurentPolynomial.barEquiv_T,
      show -(-2 * d) = 2 * d by ring,
      barAnti_barInvMonomial, barAnti_tX, hx1, smul_mul_assoc, mul_smul_comm, smul_smul,
      barInvMonomial_neg_mul_tX]
    dsimp only [d]
    rw [smul_smul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    have hexp1 : 2 * (A.symmetrizer i : ℤ) + 2 * (A.symmetrizer i : ℤ) +
        -4 * (A.symmetrizer i : ℤ) = (0 : ℤ) := by ring
    rw [hexp1, LaurentPolynomial.T_zero, one_smul, mul_smul_comm, smul_smul,
      ← LaurentPolynomial.T_add]
    have hexp2 : 2 * (A.symmetrizer i : ℤ) + -2 * (A.symmetrizer i : ℤ) = (0 : ℤ) := by ring
    rw [hexp2, LaurentPolynomial.T_zero, one_smul]
  dsimp only [x, b, d] at h2 ⊢
  rw [hx1, h2, ← smul_add]

/-- The `i`-th partial quantum virtual Grothendieck subalgebra `frakKiq A ε hε i` of
`QuantumX A ε` generated by `{ screeningGen i p hp }` and `{ tX j s^{\pm 1} \mid j ≠ i }`. -/
noncomputable def frakKiq [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) : Subalgebra (LaurentPolynomial ℤ) (QuantumX A ε) :=
  Algebra.adjoin (LaurentPolynomial ℤ)
    ({ f : QuantumX A ε |
        ∃ (p : ℤ) (hp : (p : ZMod 2) = ε i), f = screeningGen A ε hε i p hp } ∪
     { f : QuantumX A ε |
        ∃ (y : hDynkin0 I ε), y.1.1 ≠ i ∧
          (f = tX A ε y ∨ f = ((tXUnit A ε y)⁻¹ : (QuantumX A ε)ˣ).val) })

/-- Definitional unfolding of `frakKiq`. -/
theorem frakKiq_def [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) :
    frakKiq A ε hε i =
      Algebra.adjoin (LaurentPolynomial ℤ)
        ({ f : QuantumX A ε |
            ∃ (p : ℤ) (hp : (p : ZMod 2) = ε i), f = screeningGen A ε hε i p hp } ∪
         { f : QuantumX A ε |
            ∃ (y : hDynkin0 I ε), y.1.1 ≠ i ∧
              (f = tX A ε y ∨ f = ((tXUnit A ε y)⁻¹ : (QuantumX A ε)ˣ).val) }) := by
  with_unfolding_all rfl

/-- The quantum virtual Grothendieck ring `frakKq A ε hε = ⋂ i, frakKiq A ε hε i`. -/
noncomputable def frakKq [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε) :
    Subalgebra (LaurentPolynomial ℤ) (QuantumX A ε) :=
  ⨅ i : I, frakKiq A ε hε i

/-- Definitional unfolding of `frakKq`. -/
theorem frakKq_def [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε) :
    frakKq A ε hε = ⨅ i : I, frakKiq A ε hε i := by
  with_unfolding_all rfl

private theorem barAnti_tXUnit_inv [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (y : hDynkin0 I ε) :
    unop (barAntiEquiv A ε (((tXUnit A ε y)⁻¹ : (QuantumX A ε)ˣ).val)) =
      (LaurentPolynomial.T (-2 * (A.symmetrizer y.1.1 : ℤ)) : LaurentPolynomial ℤ) •
        (((tXUnit A ε y)⁻¹ : (QuantumX A ε)ˣ).val) := by
  set d : ℤ := (A.symmetrizer y.1.1 : ℤ)
  set u := ((tXUnit A ε y)⁻¹ : (QuantumX A ε)ˣ).val
  have hmul : tX A ε y * u = 1 := by
    dsimp only [u]
    rw [← val_tXUnit A ε y, Units.mul_inv]
  have h1 : unop (barAntiEquiv A ε (tX A ε y * u)) = 1 := by
    rw [hmul, map_one, unop_one]
  rw [map_mul, unop_mul, barAnti_tX] at h1
  calc unop (barAntiEquiv A ε u)
      = unop (barAntiEquiv A ε u) * (tX A ε y * u) := by
          rw [hmul, mul_one]
    _ = ((LaurentPolynomial.T (-2 * d) : LaurentPolynomial ℤ) •
          (unop (barAntiEquiv A ε u) *
            ((LaurentPolynomial.T (2 * d) : LaurentPolynomial ℤ) • tX A ε y))) * u := by
          rw [mul_smul_comm, smul_smul, ← LaurentPolynomial.T_add]
          have hexp : -2 * d + 2 * d = (0 : ℤ) := by ring
          rw [hexp, LaurentPolynomial.T_zero, one_smul, mul_assoc]
    _ = (LaurentPolynomial.T (-2 * d) : LaurentPolynomial ℤ) • u := by
          rw [h1, smul_mul_assoc, one_mul]

/-- `frakKiq A ε hε i` is stable under `unop ∘ barAntiEquiv A ε`. -/
theorem barAnti_mem_frakKiq [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    (i : I) {f : QuantumX A ε} (hf : f ∈ frakKiq A ε hε i) :
    unop (barAntiEquiv A ε f) ∈ frakKiq A ε hε i := by
  rw [frakKiq_def] at hf ⊢
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    have hsub : x ∈ Algebra.adjoin (LaurentPolynomial ℤ)
        ({ f : QuantumX A ε |
            ∃ (p : ℤ) (hp : (p : ZMod 2) = ε i), f = screeningGen A ε hε i p hp } ∪
         { f : QuantumX A ε |
            ∃ (y : hDynkin0 I ε), y.1.1 ≠ i ∧
              (f = tX A ε y ∨ f = ((tXUnit A ε y)⁻¹ : (QuantumX A ε)ˣ).val) }) :=
      Algebra.subset_adjoin hx
    rcases hx with ⟨p, hp, rfl⟩ | ⟨y, hyi, rfl | rfl⟩
    · rw [barAnti_screeningGen]
      exact Subalgebra.smul_mem _ hsub _
    · rw [barAnti_tX]
      exact Subalgebra.smul_mem _ hsub _
    · rw [barAnti_tXUnit_inv]
      exact Subalgebra.smul_mem _ hsub _
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, barAnti_smul, map_one, unop_one,
      ← Algebra.algebraMap_eq_smul_one]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ ihx ihy =>
    rw [map_add, unop_add]
    exact Subalgebra.add_mem _ ihx ihy
  | mul x y _ _ ihx ihy =>
    rw [map_mul, unop_mul]
    exact Subalgebra.mul_mem _ ihy ihx

/-- `frakKq A ε hε` is stable under `unop ∘ barAntiEquiv A ε`. -/
theorem barAnti_mem_frakKq [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (hε : IsBipartiteParity A ε)
    {f : QuantumX A ε} (hf : f ∈ frakKq A ε hε) :
    unop (barAntiEquiv A ε f) ∈ frakKq A ε hε := by
  rw [frakKq_def, Algebra.mem_iInf] at hf ⊢
  exact fun i ↦ barAnti_mem_frakKiq A ε hε i (hf i)

end ScreeningAndGrothendieck

/-! ### 2. Height Functions, Compatible Readings, Truncation, and Heart Subtorus -/

section HeightAndHeart

variable {I : Type*}

/-- A height function `ξ : I → ℤ` adapted to `(A, ε)` satisfies `(ξ i : ZMod 2) = ε i` for all
`i` and `|ξ i - ξ j| = 1` whenever `i ≠ j` and `A.cartan i j < 0`. -/
def IsHeightFunction (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (ξ : I → ℤ) : Prop :=
  (∀ i : I, (ξ i : ZMod 2) = ε i) ∧
    (∀ i j : I, i ≠ j → A.cartan i j < 0 → |ξ i - ξ j| = 1)

/-- Definitional unfolding of `IsHeightFunction`. -/
theorem isHeightFunction_def (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) :
    IsHeightFunction A ε =
      fun ξ : I → ℤ ↦ (∀ i : I, (ξ i : ZMod 2) = ε i) ∧
        (∀ i j : I, i ≠ j → A.cartan i j < 0 → |ξ i - ξ j| = 1) := by
  with_unfolding_all rfl

/-- Characterization of `IsHeightFunction A ε ξ`. -/
@[simp] theorem isHeightFunction_iff (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (ξ : I → ℤ) :
    IsHeightFunction A ε ξ ↔
      (∀ i : I, (ξ i : ZMod 2) = ε i) ∧
        (∀ i j : I, i ≠ j → A.cartan i j < 0 → |ξ i - ξ j| = 1) := by
  with_unfolding_all exact Iff.rfl

private theorem zmod2_ne_of_abs_sub_eq_one {a b : ℤ} (h : |a - b| = 1) :
    (a : ZMod 2) ≠ (b : ZMod 2) := by
  intro heq
  have hdvd : (2 : ℤ) ∣ a - b := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) 2).mp (by
    rw [Int.cast_sub, heq, sub_self])
  rcases hdvd with ⟨k, hk⟩
  rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp h with h1 | h1 <;> omega

/-- Every height function for `(A, ε)` certifies that `ε` is a bipartite parity. -/
theorem IsHeightFunction.isBipartiteParity {A : TauCeti.SymmetrizableDatum I}
    {ε : I → ZMod 2} {ξ : I → ℤ} (hξ : IsHeightFunction A ε ξ) :
    IsBipartiteParity A ε := by
  rw [isBipartiteParity_iff]
  intro i j hij hlt
  rw [← hξ.1 i, ← hξ.1 j]
  exact zmod2_ne_of_abs_sub_eq_one (hξ.2 i j hij hlt)

/-- The `ξ`-negative Dynkin lattice index type `{ x : hDynkin0 I ε // x.1.2 ≤ ξ x.1.1 }`. -/
abbrev negDynkinZero (I : Type*) (ε : I → ZMod 2) (ξ : I → ℤ) : Type _ :=
  { x : hDynkin0 I ε // x.1.2 ≤ ξ x.1.1 }

/-- Definitional unfolding of `negDynkinZero`. -/
theorem negDynkinZero_def (I : Type*) (ε : I → ZMod 2) (ξ : I → ℤ) :
    negDynkinZero I ε ξ = { x : hDynkin0 I ε // x.1.2 ≤ ξ x.1.1 } := rfl

/-- A bijection `ρ : ℕ → negDynkinZero I ε ξ` is a *compatible reading* of `{}^ξ Δ_0` when
for adjacent vertices `i ~ j`, `(i, p)` appears after `(j, p + 1)`. -/
def IsCompatibleReading (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (ξ : I → ℤ) (ρ : ℕ → negDynkinZero I ε ξ) : Prop :=
  Function.Bijective ρ ∧
    ∀ k l : ℕ, (ρ k).1.1.1 ≠ (ρ l).1.1.1 → A.cartan (ρ k).1.1.1 (ρ l).1.1.1 < 0 →
      (ρ l).1.1.2 = (ρ k).1.1.2 + 1 → l < k

/-- Definitional unfolding of `IsCompatibleReading`. -/
theorem isCompatibleReading_def (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (ξ : I → ℤ) :
    IsCompatibleReading A ε ξ = fun ρ : ℕ → negDynkinZero I ε ξ ↦
      Function.Bijective ρ ∧
        ∀ k l : ℕ, (ρ k).1.1.1 ≠ (ρ l).1.1.1 → A.cartan (ρ k).1.1.1 (ρ l).1.1.1 < 0 →
          (ρ l).1.1.2 = (ρ k).1.1.2 + 1 → l < k := by
  with_unfolding_all rfl

/-- Characterization of `IsCompatibleReading A ε ξ ρ`. -/
@[simp] theorem isCompatibleReading_iff (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2)
    (ξ : I → ℤ) (ρ : ℕ → negDynkinZero I ε ξ) :
    IsCompatibleReading A ε ξ ρ ↔
      Function.Bijective ρ ∧
        ∀ k l : ℕ, (ρ k).1.1.1 ≠ (ρ l).1.1.1 → A.cartan (ρ k).1.1.1 (ρ l).1.1.1 < 0 →
          (ρ l).1.1.2 = (ρ k).1.1.2 + 1 → l < k := by
  with_unfolding_all exact Iff.rfl

/-- An exponent vector `u : hDynkin0 I ε →₀ ℤ` is supported in `{}^ξ Δ_0` when `x.1.2 ≤ ξ x.1.1`
for all `x ∈ u.support`. -/
def IsNegExponent (I : Type*) (ε : I → ZMod 2) (ξ : I → ℤ)
    (u : hDynkin0 I ε →₀ ℤ) : Prop :=
  ∀ x ∈ u.support, x.1.2 ≤ ξ x.1.1

/-- Definitional unfolding of `IsNegExponent`. -/
theorem isNegExponent_def (I : Type*) (ε : I → ZMod 2) (ξ : I → ℤ) :
    IsNegExponent I ε ξ = fun u : hDynkin0 I ε →₀ ℤ ↦ ∀ x ∈ u.support, x.1.2 ≤ ξ x.1.1 := by
  with_unfolding_all rfl

/-- Characterization of `IsNegExponent`. -/
@[simp] theorem isNegExponent_iff (I : Type*) (ε : I → ZMod 2) (ξ : I → ℤ)
    (u : hDynkin0 I ε →₀ ℤ) :
    IsNegExponent I ε ξ u ↔ ∀ x ∈ u.support, x.1.2 ≤ ξ x.1.1 := by
  with_unfolding_all exact Iff.rfl

instance instDecidablePredIsNegExponent (I : Type*) (ε : I → ZMod 2) (ξ : I → ℤ) :
    DecidablePred (IsNegExponent I ε ξ) := fun u ↦
  decidable_of_iff (∀ x ∈ u.support, x.1.2 ≤ ξ x.1.1) (isNegExponent_iff I ε ξ u).symm

/-- `LaurentPolynomial ℤ`-linear truncation map `(·)_{≤ ξ} : QuantumX A ε →ₗ QuantumX A ε`
retaining only monomials supported in `{}^ξ Δ_0`. -/
noncomputable def truncLELinear [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (ξ : I → ℤ) :
    QuantumX A ε →ₗ[LaurentPolynomial ℤ] QuantumX A ε where
  toFun f := LatticeTorus.ofFinsupp (f.toFinsupp.filter (IsNegExponent I ε ξ))
  map_add' f g := by
    apply LatticeTorus.ext_coeff
    intro u
    simp [LatticeTorus.coeff_ofFinsupp, LatticeTorus.toFinsupp_add, Finsupp.filter_apply]
  map_smul' c f := by
    apply LatticeTorus.ext_coeff
    intro u
    simp only [RingHom.id_apply, map_smul, LatticeTorus.coeff_ofFinsupp,
      LatticeTorus.toFinsupp_smul, Finsupp.filter_apply, Finsupp.smul_apply, smul_eq_mul]
    split_ifs <;> simp

/-- Definitional unfolding of `truncLELinear`. -/
theorem truncLELinear_def [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (ξ : I → ℤ) (f : QuantumX A ε) :
    truncLELinear A ε ξ f =
      LatticeTorus.ofFinsupp (f.toFinsupp.filter (IsNegExponent I ε ξ)) := by
  with_unfolding_all rfl

/-- Evaluation of `truncLELinear` on a monomial `LatticeTorus.monomial u`. -/
@[simp, grind =] theorem truncLELinear_monomial [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (ξ : I → ℤ)
    (u : hDynkin0 I ε →₀ ℤ) :
    truncLELinear A ε ξ (LatticeTorus.monomial u) =
      if IsNegExponent I ε ξ u then LatticeTorus.monomial u else 0 := by
  by_cases h : IsNegExponent I ε ξ u
  · rw [ite_eq_left h]
    apply LatticeTorus.ext_coeff
    intro v
    rw [truncLELinear_def, LatticeTorus.coeff_def, LatticeTorus.toFinsupp_ofFinsupp,
      Finsupp.filter_apply, ← LatticeTorus.coeff_def, LatticeTorus.coeff_monomial]
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_left h]
    · rw [ite_eq_right huv, ite_self]
  · rw [ite_eq_right h]
    apply LatticeTorus.ext_coeff
    intro v
    rw [truncLELinear_def, LatticeTorus.coeff_def, LatticeTorus.toFinsupp_ofFinsupp,
      Finsupp.filter_apply, ← LatticeTorus.coeff_def, LatticeTorus.coeff_monomial, map_zero]
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_right h]
    · rw [ite_eq_right huv, ite_self]

/-- `truncLELinear A ε ξ` is idempotent. -/
@[simp] theorem truncLELinear_idempotent [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (ξ : I → ℤ)
    (f : QuantumX A ε) :
    truncLELinear A ε ξ (truncLELinear A ε ξ f) = truncLELinear A ε ξ f := by
  apply LatticeTorus.ext_coeff
  intro u
  rw [truncLELinear_def, truncLELinear_def, LatticeTorus.coeff_ofFinsupp,
    LatticeTorus.toFinsupp_ofFinsupp, Finsupp.filter_apply, LatticeTorus.coeff_ofFinsupp,
    Finsupp.filter_apply]
  split_ifs <;> rfl

/-- `truncLELinear` preserves quantum positivity. -/
theorem IsQuantumPositive.truncLE [Fintype I] [DecidableEq I]
    {A : TauCeti.SymmetrizableDatum I} {ε : I → ZMod 2} {f : QuantumX A ε}
    (hf : IsQuantumPositive A ε f) (ξ : I → ℤ) :
    IsQuantumPositive A ε (truncLELinear A ε ξ f) := by
  rw [isQuantumPositive_iff]
  intro u
  rw [truncLELinear_def, LatticeTorus.coeff_ofFinsupp, Finsupp.filter_apply]
  split_ifs
  · exact (isQuantumPositive_iff A ε f).mp hf u
  · exact LaurentPolynomial.IsPositive.zero

/-- The `ξ`-negative quantum subtorus `quantumXLe A ε ξ` generated by
`{ tX_{i,p}^{\pm 1} \mid (i, p) ∈ {}^ξ Δ_0 }`. -/
noncomputable def quantumXLe [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (ξ : I → ℤ) :
    Subalgebra (LaurentPolynomial ℤ) (QuantumX A ε) :=
  Algebra.adjoin (LaurentPolynomial ℤ)
    { f : QuantumX A ε | ∃ x : hDynkin0 I ε, x.1.2 ≤ ξ x.1.1 ∧
      (f = tX A ε x ∨ f = ((tXUnit A ε x)⁻¹ : (QuantumX A ε)ˣ).val) }

/-- Definitional unfolding of `quantumXLe`. -/
theorem quantumXLe_def [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (ξ : I → ℤ) :
    quantumXLe A ε ξ = Algebra.adjoin (LaurentPolynomial ℤ)
      { f : QuantumX A ε | ∃ x : hDynkin0 I ε, x.1.2 ≤ ξ x.1.1 ∧
        (f = tX A ε x ∨ f = ((tXUnit A ε x)⁻¹ : (QuantumX A ε)ˣ).val) } := by
  with_unfolding_all rfl

private theorem monomial_mem_quantumXLe_of_isNegExponent [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (ξ : I → ℤ)
    {u : hDynkin0 I ε →₀ ℤ} (hu : IsNegExponent I ε ξ u) :
    (LatticeTorus.monomial u : QuantumX A ε) ∈ quantumXLe A ε ξ := by
  classical
  rw [quantumXLe_def]
  induction u using Finsupp.induction with
  | zero =>
    rw [← LatticeTorus.one_def]
    exact Subalgebra.one_mem _
  | single_add a b f ha hb ih =>
    have ha_mem : a ∈ (Finsupp.single a b + f).support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.notMem_support_iff.mp ha, add_zero]
      exact hb
    have hax : a.1.2 ≤ ξ a.1.1 := hu a ha_mem
    have hf_neg : IsNegExponent I ε ξ f := by
      intro x hx
      apply hu x
      rw [Finsupp.mem_support_iff, Finsupp.add_apply]
      have hne : a ≠ x := fun h ↦ ha (h ▸ hx)
      simp only [Finsupp.single_apply, hne, ↓reduceIte, zero_add]
      exact Finsupp.mem_support_iff.mp hx
    have hf_mem := ih hf_neg
    have hpow : (LatticeTorus.monomial (Finsupp.single a b) : QuantumX A ε) ∈
        Algebra.adjoin (LaurentPolynomial ℤ)
          { g : QuantumX A ε | ∃ x : hDynkin0 I ε, x.1.2 ≤ ξ x.1.1 ∧
            (g = tX A ε x ∨ g = ((tXUnit A ε x)⁻¹ : (QuantumX A ε)ˣ).val) } := by
      have hunit_eq : (LatticeTorus.monomial (Finsupp.single a b) : QuantumX A ε) =
          (((tXUnit A ε a ^ b : (QuantumX A ε)ˣ) : QuantumX A ε)) := by
        rw [tXUnit_def, LatticeTorus.val_monomialUnit_zpow, Finsupp.smul_single, smul_eq_mul,
          mul_one]
      rw [hunit_eq]
      clear hb hu ha_mem hunit_eq
      induction b using Int.induction_on with
      | zero =>
        simp
      | succ n ihn =>
        rw [zpow_add_one, Units.val_mul, val_tXUnit]
        exact Subalgebra.mul_mem _ ihn (Algebra.subset_adjoin ⟨a, hax, Or.inl rfl⟩)
      | pred n ihn =>
        rw [zpow_sub_one, Units.val_mul]
        exact Subalgebra.mul_mem _ ihn (Algebra.subset_adjoin ⟨a, hax, Or.inr rfl⟩)
    have hprod : (LatticeTorus.monomial (Finsupp.single a b + f) : QuantumX A ε) =
        (LaurentPolynomial.T (negUcalNForm A ε (Finsupp.single a b) f) : LaurentPolynomial ℤ) •
          ((LatticeTorus.monomial (Finsupp.single a b) : QuantumX A ε) *
            LatticeTorus.monomial f) := by
      rw [LatticeTorus.monomial_mul_monomial, smul_smul, laurentTUnit_zpow_eq,
        ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, one_smul]
    rw [hprod]
    exact Subalgebra.smul_mem _ (Subalgebra.mul_mem _ hpow hf_mem) _

/-- The image of `truncLELinear A ε ξ` lies inside `quantumXLe A ε ξ`. -/
theorem truncLELinear_mem_quantumXLe [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (ξ : I → ℤ) (f : QuantumX A ε) :
    truncLELinear A ε ξ f ∈ quantumXLe A ε ξ := by
  induction f using LatticeTorus.induction_on with
  | zero => simp
  | add f₁ f₂ hf₁ hf₂ =>
    rw [map_add]
    exact Subalgebra.add_mem _ hf₁ hf₂
  | monomial_smul a r =>
    rw [map_smul, truncLELinear_monomial]
    split_ifs with ha
    · exact Subalgebra.smul_mem _ (monomial_mem_quantumXLe_of_isNegExponent A ε ξ ha) _
    · simp

/-- A vertex `i : I` is a *source* for height function `ξ` if `ξ j < ξ i` for every neighbor
`j ≠ i` with `A.cartan j i < 0`. -/
def IsSource (A : TauCeti.SymmetrizableDatum I) (ξ : I → ℤ) (i : I) : Prop :=
  ∀ j : I, j ≠ i → A.cartan j i < 0 → ξ j < ξ i

/-- Definitional unfolding of `IsSource`. -/
theorem isSource_def (A : TauCeti.SymmetrizableDatum I) (ξ : I → ℤ) :
    IsSource A ξ = fun i : I ↦ ∀ j : I, j ≠ i → A.cartan j i < 0 → ξ j < ξ i := by
  with_unfolding_all rfl

/-- Characterization of `IsSource A ξ i`. -/
@[simp] theorem isSource_iff (A : TauCeti.SymmetrizableDatum I) (ξ : I → ℤ) (i : I) :
    IsSource A ξ i ↔ ∀ j : I, j ≠ i → A.cartan j i < 0 → ξ j < ξ i := by
  with_unfolding_all exact Iff.rfl

/-- Simple quiver reflection `s_i ξ` lowering the height at vertex `i` by `2`. -/
def reflectHeight [DecidableEq I] (ξ : I → ℤ) (i : I) : I → ℤ :=
  Function.update ξ i (ξ i - 2)

/-- Definitional unfolding of `reflectHeight`. -/
theorem reflectHeight_def [DecidableEq I] (ξ : I → ℤ) (i : I) :
    reflectHeight ξ i = Function.update ξ i (ξ i - 2) := by
  with_unfolding_all rfl

@[simp] theorem reflectHeight_apply_self [DecidableEq I] (ξ : I → ℤ) (i : I) :
    reflectHeight ξ i i = ξ i - 2 := by
  rw [reflectHeight_def, Function.update_self]

theorem reflectHeight_apply_ne [DecidableEq I] (ξ : I → ℤ) {i j : I} (hij : j ≠ i) :
    reflectHeight ξ i j = ξ j := by
  rw [reflectHeight_def, Function.update_of_ne hij]

/-- Reflecting a height function at a source `i` yields a valid height function for `(A, ε)`. -/
theorem IsHeightFunction.reflect [DecidableEq I] {A : TauCeti.SymmetrizableDatum I}
    {ε : I → ZMod 2} {ξ : I → ℤ} (hξ : IsHeightFunction A ε ξ) {i : I}
    (hsrc : IsSource A ξ i) :
    IsHeightFunction A ε (reflectHeight ξ i) := by
  rw [isHeightFunction_iff]
  refine ⟨fun j ↦ ?_, fun j k hjk hlt ↦ ?_⟩
  · by_cases hji : j = i
    · subst hji
      rw [reflectHeight_apply_self, show ξ j - 2 = (ξ j - 1) - 1 by omega,
        zmod2_sub_one_eq_add_one (ξ j - 1), show ξ j - 1 + 1 = ξ j by omega, hξ.1 j]
    · rw [reflectHeight_apply_ne ξ hji, hξ.1 j]
  · by_cases hji : j = i
    · subst hji
      have hki : k ≠ j := Ne.symm hjk
      have hlt_ki : A.cartan k j < 0 := by
        have hnz : A.cartan k j ≠ 0 := mt (A.zero_comm k j).mp (ne_of_lt hlt)
        exact lt_of_le_of_ne (A.offDiag_nonpos k j hki) hnz
      have hlt_ht : ξ k < ξ j := hsrc k hki hlt_ki
      have habs : |ξ j - ξ k| = 1 := hξ.2 j k hjk hlt
      rw [reflectHeight_apply_self, reflectHeight_apply_ne ξ hki]
      have hdiff : ξ j - 2 - ξ k = -1 := by
        rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp habs with h1 | h1 <;> omega
      rw [hdiff]
      decide
    · by_cases hki : k = i
      · subst hki
        have hlt_ht : ξ j < ξ k := hsrc j hji hlt
        have habs : |ξ j - ξ k| = 1 := hξ.2 j k hjk hlt
        rw [reflectHeight_apply_ne ξ hji, reflectHeight_apply_self]
        have hdiff : ξ j - (ξ k - 2) = 1 := by
          rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp habs with h1 | h1 <;> omega
        rw [hdiff]
        decide
      · rw [reflectHeight_apply_ne ξ hji, reflectHeight_apply_ne ξ hki]
        exact hξ.2 j k hjk hlt

/-- Heart index subset `Γ_0^Q = { (i, p) ∈ Δ_0 \mid ξ_{i^*} - h < p ≤ ξ_i }` for Coxeter
number `hCox` and opposition involution `star`. -/
def heartDynkinZero (I : Type*) (ε : I → ZMod 2) (star : I → I) (ξ : I → ℤ)
    (hCox : ℤ) : Set (hDynkin0 I ε) :=
  { x | ξ (star x.1.1) - hCox < x.1.2 ∧ x.1.2 ≤ ξ x.1.1 }

/-- Definitional unfolding of `heartDynkinZero`. -/
theorem heartDynkinZero_def (I : Type*) (ε : I → ZMod 2) (star : I → I) (ξ : I → ℤ)
    (hCox : ℤ) :
    heartDynkinZero I ε star ξ hCox =
      { x : hDynkin0 I ε | ξ (star x.1.1) - hCox < x.1.2 ∧ x.1.2 ≤ ξ x.1.1 } := by
  with_unfolding_all rfl

/-- Heart quantum subtorus `quantumXHeart` generated by
`{ tX_{i,p}^{\pm 1} \mid (i, p) ∈ Γ_0^Q }`. -/
noncomputable def quantumXHeart [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (star : I → I) (ξ : I → ℤ)
    (hCox : ℤ) : Subalgebra (LaurentPolynomial ℤ) (QuantumX A ε) :=
  Algebra.adjoin (LaurentPolynomial ℤ)
    { f : QuantumX A ε | ∃ x ∈ heartDynkinZero I ε star ξ hCox,
      f = tX A ε x ∨ f = ((tXUnit A ε x)⁻¹ : (QuantumX A ε)ˣ).val }

/-- Definitional unfolding of `quantumXHeart`. -/
theorem quantumXHeart_def [Fintype I] [DecidableEq I]
    (A : TauCeti.SymmetrizableDatum I) (ε : I → ZMod 2) (star : I → I) (ξ : I → ℤ)
    (hCox : ℤ) :
    quantumXHeart A ε star ξ hCox =
      Algebra.adjoin (LaurentPolynomial ℤ)
        { f : QuantumX A ε | ∃ x ∈ heartDynkinZero I ε star ξ hCox,
          f = tX A ε x ∨ f = ((tXUnit A ε x)⁻¹ : (QuantumX A ε)ˣ).val } := by
  with_unfolding_all rfl

end HeightAndHeart

end QuantizedCartan
