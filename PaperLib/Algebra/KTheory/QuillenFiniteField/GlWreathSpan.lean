/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlWreathSplit

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Free-Orbit Exactness and Wreath-Power Spanning of `ker(res_B^W)`

Building on `GlWreathSplit`, this module proves:
1. Exactness of the cyclic operator `wreathCycOp` on the free-orbit harmonic summand `H_free`
   (`wreathCycOp_exact_on_free`).
2. Linear independence of the harmonic basis classes (`linearIndependent_wreathHarmClass`).
3. Acyclic total-complex vanishing (`acyclic_cocycle_exact`) and the spanning theorem
   `ker_res_base_eq_sum_wreathPower`: every class in `ker(res_B^W)` is a `ZMod ℓ`-linear
   combination of `wreathPowerClass G ℓ (n - ℓ * d) d (wreathHarmCycle G ℓ d j)`.

## References

* K. S. Brown, *Cohomology of Groups*, Grad. Texts in Math. **87**, Springer, 1982, Ch. V.
* M. Nakaoka, *Homology of the infinite symmetric group*, Ann. of Math. (2) **73** (1961),
  229–257.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex
open scoped BigOperators DirectSum

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 4. Free-Orbit Exactness and Spanning of `ker(res_B^W)` -/

section KerResBaseSpan

variable (G : Type) [Group G] [Finite G] (ℓ : ℕ) [Fact ℓ.Prime]

omit [Finite G] in
private lemma wreathCycOp_comp_zero (s m : ℕ) (hs : 1 ≤ s) (F : WreathCB G ℓ m) :
    wreathCycOp G ℓ (s + 1) (wreathCycOp G ℓ s F) = 0 := by
  have _hℓ_pos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have hpow_ℓ : cyclicGrpGen ℓ ^ ℓ = 1 :=
    Multiplicative.toAdd.injective (by simp [toAdd_cyclicGrpGen])
  rw [wreathCycOp_def, wreathCycOp_def]
  by_cases hs_ev : Even (s - 1)
  · have hs1 : ¬ Even (s + 1 - 1) := by
      have : s + 1 - 1 = (s - 1) + 1 := by omega
      rw [this]; exact Nat.even_add_one.not_left.mpr hs_ev
    rw [ite_eq_left hs_ev, ite_eq_right hs1]
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_sub, ← wreathActC_mul]
    rw [← Finset.sum_sub_distrib]
    have hstep : ∀ j : ℕ,
        wreathActC G ℓ (cyclicGrpGen ℓ ^ j * cyclicGrpGen ℓ) F -
          wreathActC G ℓ (cyclicGrpGen ℓ ^ j) F =
        wreathActC G ℓ (cyclicGrpGen ℓ ^ (j + 1)) F - wreathActC G ℓ (cyclicGrpGen ℓ ^ j) F :=
      fun j ↦ by rw [pow_succ]
    rw [Finset.sum_congr rfl fun j _ ↦ hstep j,
      Finset.sum_range_sub (fun j ↦ wreathActC G ℓ (cyclicGrpGen ℓ ^ j) F),
      hpow_ℓ, pow_zero, sub_self]
  · have hs1 : Even (s + 1 - 1) := by
      have : s + 1 - 1 = (s - 1) + 1 := by omega
      rw [this]; exact Nat.even_add_one.mpr hs_ev
    rw [ite_eq_right hs_ev, ite_eq_left hs1]
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_sum, ← wreathActC_mul]
    have hstep : ∀ j : ℕ,
        wreathActC G ℓ (cyclicGrpGen ℓ * cyclicGrpGen ℓ ^ j) F -
          wreathActC G ℓ (cyclicGrpGen ℓ ^ j) F =
        wreathActC G ℓ (cyclicGrpGen ℓ ^ (j + 1)) F - wreathActC G ℓ (cyclicGrpGen ℓ ^ j) F :=
      fun j ↦ by rw [pow_succ']
    rw [Finset.sum_congr rfl fun j _ ↦ hstep j,
      Finset.sum_range_sub (fun j ↦ wreathActC G ℓ (cyclicGrpGen ℓ ^ j) F),
      hpow_ℓ, pow_zero, sub_self]

/-- Exactness of `wreathCycOp` on the free-orbit harmonic summand `H_free`. -/
theorem wreathCycOp_exact_on_free (m s : ℕ) (hs : 1 ≤ s) (F : WreathCB G ℓ m)
    (hfree : wreathProjPred G ℓ m (isFreeHarmIdx G ℓ) F = F)
    (hker : wreathCycOp G ℓ (s + 1) F = 0) :
    ∃ U : WreathCB G ℓ m,
      wreathProjPred G ℓ m (isFreeHarmIdx G ℓ) U = U ∧
      wreathCycOp G ℓ s U = F := by
  classical
  have hfree_act : ∀ (p : WreathPowIdx G ℓ m), isFreeHarmIdx G ℓ p →
      ∀ (q₁ q₂ : CyclicGrp ℓ), wreathShiftIdx G ℓ q₁ p = wreathShiftIdx G ℓ q₂ p → q₁ = q₂ := by
    intro p hp q₁ q₂ heq
    set q := q₂⁻¹ * q₁
    have hfix : wreathShiftIdx G ℓ q p = p := by
      have h1 := congrArg (wreathShiftIdx G ℓ q₂⁻¹) heq
      rw [← wreathShiftIdx_mul, ← wreathShiftIdx_mul, inv_mul_cancel, wreathShiftIdx_one] at h1
      exact h1
    by_contra hne
    have hq_ne : q ≠ 1 := fun h1 ↦ hne (inv_mul_eq_one.mp h1).symm
    have ha_ne : Multiplicative.toAdd q ≠ 0 := fun h0 ↦
      hq_ne (Multiplicative.toAdd.injective (by simpa using h0))
    have hfix_all : ∀ r : CyclicGrp ℓ, wreathShiftIdx G ℓ r p = p := fun r ↦ by
      have hgen : ∃ k : ℕ, q ^ k = r := by
        let c : ZMod ℓ := (Multiplicative.toAdd q)⁻¹ * Multiplicative.toAdd r
        refine ⟨c.val, Multiplicative.toAdd.injective ?_⟩
        rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
        dsimp only [c]; rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul]
      rcases hgen with ⟨k, rfl⟩
      induction k with
      | zero => rw [pow_zero]; exact wreathShiftIdx_one G ℓ p
      | succ k ih => rw [pow_succ', wreathShiftIdx_mul, ih, hfix]
    obtain ⟨j₀, hj₀⟩ := (isAllHarmIdx_iff G ℓ p).mp ((isFreeHarmIdx_iff G ℓ p).mp hp).1 0
    apply ((isFreeHarmIdx_iff G ℓ p).mp hp).2
    rw [isConstHarmIdx_iff]
    refine ⟨p.1.1 0, j₀, fun i ↦ ?_⟩
    have h := hfix_all (Multiplicative.ofAdd (-i))
    have h1 := congrArg (fun x : WreathPowIdx G ℓ m ↦
      (⟨x.1.1 0, x.2 0⟩ : Σ d, WreathAdaptedIdx G ℓ d)) h
    rw [wreathShiftIdx_eval] at h1
    have hσ0 : cyclicShiftPerm (Multiplicative.ofAdd (-i))⁻¹ 0 = i := by
      change (- -i : ZMod ℓ) + 0 = i; simp
    rw [hσ0, hj₀] at h1; exact h1
  let FreeSub := { p : WreathPowIdx G ℓ m // isFreeHarmIdx G ℓ p }
  let : MulAction (CyclicGrp ℓ) FreeSub :=
    { smul := fun q p ↦ ⟨wreathShiftIdx G ℓ q p.1, (wreathShiftIdx_free G ℓ q p.1).mpr p.2⟩
      one_smul := fun p ↦ Subtype.ext (wreathShiftIdx_one G ℓ p.1)
      mul_smul := fun q₁ q₂ p ↦ Subtype.ext (wreathShiftIdx_mul G ℓ q₁ q₂ p.1) }
  let Q := Quotient (MulAction.orbitRel (CyclicGrp ℓ) FreeSub)
  let : Fintype Q := Fintype.ofFinite Q
  let orbVec : Q → CyclicGrp ℓ → WreathCB G ℓ m := fun o q ↦
    wreathActC G ℓ q (wreathPowBasisVec G ℓ o.out.1)
  have horb_free : ∀ o q, wreathProjPred G ℓ m (isFreeHarmIdx G ℓ) (orbVec o q) = orbVec o q :=
    fun o q ↦ by
      dsimp only [orbVec]
      rw [wreathProjPred_comm_actC G ℓ m (isFreeHarmIdx G ℓ) (wreathShiftIdx_free G ℓ),
        wreathProjPred_powBasisVec, ite_eq_left o.out.2]
  have horb_act : ∀ o q₁ q₂, wreathActC G ℓ q₁ (orbVec o q₂) = orbVec o (q₁ * q₂) :=
    fun o q₁ q₂ ↦ (wreathActC_mul G ℓ q₁ q₂ _).symm
  let eOrb : Q × CyclicGrp ℓ ≃ FreeSub :=
    Equiv.ofBijective (fun p ↦ p.2 • p.1.out)
      ⟨fun ⟨o₁, q₁⟩ ⟨o₂, q₂⟩ heq ↦ by
        dsimp only at heq
        have horb : o₁ = o₂ := by
          have h1 : Quotient.mk (MulAction.orbitRel (CyclicGrp ℓ) FreeSub) (q₁ • o₁.out) = o₁ :=
            (Quotient.sound (show (MulAction.orbitRel (CyclicGrp ℓ) FreeSub).r
              (q₁ • o₁.out) o₁.out from ⟨q₁, rfl⟩)).trans (Quotient.out_eq o₁)
          have h2 : Quotient.mk (MulAction.orbitRel (CyclicGrp ℓ) FreeSub) (q₂ • o₂.out) = o₂ :=
            (Quotient.sound (show (MulAction.orbitRel (CyclicGrp ℓ) FreeSub).r
              (q₂ • o₂.out) o₂.out from ⟨q₂, rfl⟩)).trans (Quotient.out_eq o₂)
          rw [← h1, ← h2, heq]
        subst horb
        exact Prod.ext rfl (hfree_act o₁.out.1 o₁.out.2 q₁ q₂ (congrArg Subtype.val heq)),
      fun p ↦ by
        let o : Q := Quotient.mk _ p
        rcases Quotient.exact (Quotient.out_eq o) with ⟨q, hq⟩
        exact ⟨⟨o, q⁻¹⟩, by dsimp only; rw [← hq, inv_smul_smul]⟩⟩
  let coeff : Q → CyclicGrp ℓ → ZMod ℓ := fun o q ↦
    koszulSign (cyclicShiftPerm q⁻¹) (eOrb (o, q)).1.1.1 •
      wreathPowCoord G ℓ m F (eOrb (o, q)).1
  have hF_expand : F = ∑ p : FreeSub, wreathPowCoord G ℓ m F p.1 • wreathPowBasisVec G ℓ p.1 := by
    conv_lhs => rw [← hfree, ← sum_wreathPowCoord_powBasisVec G ℓ m F, map_sum]
    simp_rw [map_smul, wreathProjPred_powBasisVec, smul_ite, smul_zero]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype (Finset.univ.filter (isFreeHarmIdx G ℓ))
      (fun x ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun p ↦ wreathPowCoord G ℓ m F p • wreathPowBasisVec G ℓ p)
  have hF_eq : F = ∑ o : Q, ∑ q : CyclicGrp ℓ, coeff o q • orbVec o q := by
    rw [hF_expand, ← Fintype.sum_prod_type', ← Equiv.sum_comp eOrb]
    refine Finset.sum_congr rfl fun ⟨o, q⟩ _ ↦ ?_
    dsimp only [coeff, orbVec, eOrb, Equiv.ofBijective_apply]
    have _hEq : (eOrb (o, q)).1 = wreathShiftIdx G ℓ q o.out.1 := rfl
    change wreathPowCoord G ℓ m F (wreathShiftIdx G ℓ q o.out.1) •
        wreathPowBasisVec G ℓ (wreathShiftIdx G ℓ q o.out.1) =
      (koszulSign (cyclicShiftPerm q⁻¹) (wreathShiftIdx G ℓ q o.out.1).1.1 •
          wreathPowCoord G ℓ m F (wreathShiftIdx G ℓ q o.out.1)) •
        wreathActC G ℓ q (wreathPowBasisVec G ℓ o.out.1)
    rw [wreathActC_powBasisVec, smul_comm (_ : ZMod ℓ) (_ : ℤ),
      ← Int.cast_smul_eq_zsmul (ZMod ℓ), ← Int.cast_smul_eq_zsmul (ZMod ℓ),
      smul_eq_mul, smul_smul, ← mul_assoc, ← Int.cast_mul]
    have hsq : koszulSign (cyclicShiftPerm q⁻¹) (wreathShiftIdx G ℓ q o.out.1).1.1 *
        koszulSign (cyclicShiftPerm q⁻¹) (wreathShiftIdx G ℓ q o.out.1).1.1 = 1 := by
      simp_rw [koszulSign_eq]; rw [← pow_add, ← two_mul]; simp
    rw [hsq, Int.cast_one, one_mul]
  have horb_linIndep : ∀ c : Q → CyclicGrp ℓ → ZMod ℓ,
      (∑ o : Q, ∑ q : CyclicGrp ℓ, c o q • orbVec o q) = 0 → ∀ o q, c o q = 0 := fun c hc o q ↦ by
    have h0 := congrArg (fun x ↦ wreathPowCoord G ℓ m x (eOrb (o, q)).1) hc
    rw [map_zero, Pi.zero_apply, map_sum, Finset.sum_apply, Finset.sum_eq_single o] at h0
    · rw [map_sum, Finset.sum_apply, Finset.sum_eq_single q] at h0
      · dsimp only [orbVec] at h0
        have hEq : wreathShiftIdx G ℓ q o.out.1 = (eOrb (o, q)).1 := rfl
        rw [wreathActC_powBasisVec, map_smul, Pi.smul_apply, map_zsmul, Pi.smul_apply,
          wreathPowCoord_powBasisVec, ite_eq_left hEq, smul_eq_mul] at h0
        have hsign : (koszulSign (cyclicShiftPerm q⁻¹) (wreathShiftIdx G ℓ q o.out.1).1.1 :
            ZMod ℓ) ≠ 0 := by
          simp_rw [koszulSign_eq]; rw [Int.cast_pow, Int.cast_neg, Int.cast_one]
          exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
        rw [← Int.cast_smul_eq_zsmul (ZMod ℓ), smul_eq_mul, mul_one] at h0
        exact (mul_eq_zero.mp h0).resolve_right hsign
      · intro q' _ hne; dsimp only [orbVec]
        have hne' : wreathShiftIdx G ℓ q' o.out.1 ≠ (eOrb (o, q)).1 := fun heq ↦
          hne (Prod.mk.inj (eOrb.injective (Subtype.ext heq))).2
        rw [wreathActC_powBasisVec, map_smul, Pi.smul_apply, map_zsmul, Pi.smul_apply,
          wreathPowCoord_powBasisVec, ite_eq_right hne', smul_zero, smul_zero]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro o' _ hne; rw [map_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun q' _ ↦ ?_
      dsimp only [orbVec]
      have hne' : wreathShiftIdx G ℓ q' o'.out.1 ≠ (eOrb (o, q)).1 := fun heq ↦
        hne (Prod.mk.inj (eOrb.injective (Subtype.ext heq))).1
      rw [wreathActC_powBasisVec, map_smul, Pi.smul_apply, map_zsmul, Pi.smul_apply,
        wreathPowCoord_powBasisVec, ite_eq_right hne', smul_zero, smul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hℓ_pos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have hsum_range : ∀ f : CyclicGrp ℓ → ZMod ℓ,
      ∑ j ∈ Finset.range ℓ, f (cyclicGrpGen ℓ ^ j) = ∑ q : CyclicGrp ℓ, f q := fun f ↦ by
    refine Finset.sum_nbij' (fun j ↦ cyclicGrpGen ℓ ^ j) (fun q ↦ (Multiplicative.toAdd q).val)
      (fun _ _ ↦ Finset.mem_univ _) (fun q _ ↦ Finset.mem_range.mpr (ZMod.val_lt _))
      (fun j hj ↦ by
        simp only [toAdd_pow, show Multiplicative.toAdd (cyclicGrpGen ℓ) = 1 from rfl,
          nsmul_eq_mul, mul_one, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)])
      (fun q _ ↦ Multiplicative.toAdd.injective (by simp [toAdd_cyclicGrpGen])) (fun _ _ ↦ rfl)
  by_cases hs_ev : Even (s - 1)
  · have hs1 : ¬ Even (s + 1 - 1) := by
      have : s + 1 - 1 = (s - 1) + 1 := by omega
      rw [this]; exact Nat.even_add_one.not_left.mpr hs_ev
    have hsum0 : ∀ o : Q, ∑ q : CyclicGrp ℓ, coeff o q = 0 := fun o ↦ by
      have hN : (∑ o' : Q, ∑ q' : CyclicGrp ℓ,
          (∑ q : CyclicGrp ℓ, coeff o' q) • orbVec o' q') = 0 := by
        rw [← hker, hF_eq, wreathCycOp_def, ite_eq_right hs1]
        simp only [LinearMap.coe_sum, Finset.sum_apply, map_sum, map_smul, horb_act]
        refine Finset.sum_congr rfl fun o' _ ↦ ?_
        have hreind : ∀ q : CyclicGrp ℓ,
            ∑ r : CyclicGrp ℓ, coeff o' q • orbVec o' (r * q) =
            ∑ q' : CyclicGrp ℓ, coeff o' q • orbVec o' q' := fun q ↦
          Equiv.sum_comp (Equiv.mulRight q) (fun q' ↦ coeff o' q • orbVec o' q')
        trans ∑ q : CyclicGrp ℓ, ∑ r : CyclicGrp ℓ, coeff o' q • orbVec o' (r * q)
        · simp_rw [hreind]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q' _ ↦ by rw [Finset.sum_smul]
        · refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.smul_sum]
          symm
          exact Finset.sum_nbij' (fun j ↦ cyclicGrpGen ℓ ^ j)
            (fun r ↦ (Multiplicative.toAdd r).val)
            (fun _ _ ↦ Finset.mem_univ _) (fun r _ ↦ Finset.mem_range.mpr (ZMod.val_lt _))
            (fun j hj ↦ by
              simp only [toAdd_pow, show Multiplicative.toAdd (cyclicGrpGen ℓ) = 1 from rfl,
                nsmul_eq_mul, mul_one, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)])
            (fun r _ ↦ Multiplicative.toAdd.injective (by simp [toAdd_cyclicGrpGen]))
            (fun _ _ ↦ rfl)
      exact horb_linIndep _ hN o 1
    let uCoeff : Q → CyclicGrp ℓ → ZMod ℓ := fun o q ↦
      -∑ k ∈ Finset.range ((Multiplicative.toAdd q).val + 1), coeff o (cyclicGrpGen ℓ ^ k)
    refine ⟨∑ o : Q, ∑ q : CyclicGrp ℓ, uCoeff o q • orbVec o q, ?_, ?_⟩
    · rw [map_sum]; refine Finset.sum_congr rfl fun o _ ↦ by
        rw [map_sum]; refine Finset.sum_congr rfl fun q _ ↦ by rw [map_smul, horb_free]
    · rw [wreathCycOp_def, ite_eq_left hs_ev, hF_eq]
      simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sum, map_smul, horb_act]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      simp_rw [smul_sub, Finset.sum_sub_distrib]
      have hshift : (∑ q : CyclicGrp ℓ, uCoeff o q • orbVec o (cyclicGrpGen ℓ * q)) =
          ∑ q : CyclicGrp ℓ, uCoeff o ((cyclicGrpGen ℓ)⁻¹ * q) • orbVec o q :=
        (Equiv.sum_comp (Equiv.mulLeft (cyclicGrpGen ℓ)⁻¹)
          (fun q ↦ uCoeff o q • orbVec o (cyclicGrpGen ℓ * q))).symm |> fun h ↦ by
            simpa [mul_inv_cancel_left] using h
      rw [hshift, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← sub_smul]; congr 1
      dsimp only [uCoeff]
      have hq_pow : cyclicGrpGen ℓ ^ (Multiplicative.toAdd q).val = q :=
        Multiplicative.toAdd.injective (by simp [toAdd_cyclicGrpGen])
      by_cases hq0 : (Multiplicative.toAdd q).val = 0
      · have hq1 : q = 1 :=
          Multiplicative.toAdd.injective (ZMod.val_injective ℓ (hq0.trans ZMod.val_zero.symm))
        subst hq1
        have hval_inv : (Multiplicative.toAdd (cyclicGrpGen ℓ)⁻¹).val = ℓ - 1 := by
          have h1 : Multiplicative.toAdd (cyclicGrpGen ℓ)⁻¹ = ((ℓ - 1 : ℕ) : ZMod ℓ) := by
            rw [toAdd_inv, show Multiplicative.toAdd (cyclicGrpGen ℓ) = 1 from rfl,
              Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
          rw [h1, ZMod.val_natCast_of_lt (by omega)]
        rw [mul_one, hval_inv, show ℓ - 1 + 1 = ℓ by omega, hsum_range, hsum0 o, neg_zero,
          zero_sub, neg_neg, toAdd_one, ZMod.val_zero, Finset.sum_range_one, pow_zero]
      · have hq_lt : (Multiplicative.toAdd q).val < ℓ := ZMod.val_lt _
        have hval_sub : (Multiplicative.toAdd ((cyclicGrpGen ℓ)⁻¹ * q)).val =
            (Multiplicative.toAdd q).val - 1 := by
          have h1 : Multiplicative.toAdd ((cyclicGrpGen ℓ)⁻¹ * q) =
              (((Multiplicative.toAdd q).val - 1 : ℕ) : ZMod ℓ) := by
            rw [toAdd_mul, toAdd_inv, show Multiplicative.toAdd (cyclicGrpGen ℓ) = 1 from rfl,
              Nat.cast_sub (by omega : 1 ≤ (Multiplicative.toAdd q).val), ZMod.natCast_zmod_val,
              Nat.cast_one]; ring
          rw [h1, ZMod.val_natCast_of_lt (by omega)]
        rw [hval_sub, show (Multiplicative.toAdd q).val - 1 + 1 = (Multiplicative.toAdd q).val
            by omega, Finset.sum_range_succ, hq_pow]; ring
  · have hs1 : Even (s + 1 - 1) := by
      have : s + 1 - 1 = (s - 1) + 1 := by omega
      rw [this]; exact Nat.even_add_one.mpr hs_ev
    have hconst : ∀ o q, coeff o q = coeff o 1 := fun o q ↦ by
      have hstep : ∀ q', coeff o (cyclicGrpGen ℓ * q') = coeff o q' := fun q' ↦ by
        have hdiff : (∑ o' : Q, ∑ r : CyclicGrp ℓ,
            (coeff o' ((cyclicGrpGen ℓ)⁻¹ * r) - coeff o' r) • orbVec o' r) = 0 := by
          rw [← hker, hF_eq, wreathCycOp_def, ite_eq_left hs1]
          simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sum, map_smul, horb_act]
          refine Finset.sum_congr rfl fun o' _ ↦ ?_
          simp_rw [smul_sub, Finset.sum_sub_distrib]
          have hsh : (∑ r : CyclicGrp ℓ, coeff o' r • orbVec o' (cyclicGrpGen ℓ * r)) =
              ∑ r : CyclicGrp ℓ, coeff o' ((cyclicGrpGen ℓ)⁻¹ * r) • orbVec o' r :=
            (Equiv.sum_comp (Equiv.mulLeft (cyclicGrpGen ℓ)⁻¹)
              (fun r ↦ coeff o' r • orbVec o' (cyclicGrpGen ℓ * r))).symm |> fun h ↦ by
                simpa [mul_inv_cancel_left] using h
          rw [hsh, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ by rw [sub_smul]
        have h0 := horb_linIndep _ hdiff o (cyclicGrpGen ℓ * q')
        rw [inv_mul_cancel_left] at h0; exact (sub_eq_zero.mp h0).symm
      have hpow : ∀ k : ℕ, coeff o (cyclicGrpGen ℓ ^ k) = coeff o 1 := fun k ↦ by
        induction k with
        | zero => rw [pow_zero]
        | succ k ih => rw [pow_succ', hstep, ih]
      have hq : cyclicGrpGen ℓ ^ (Multiplicative.toAdd q).val = q :=
        Multiplicative.toAdd.injective (by simp [toAdd_cyclicGrpGen])
      rw [← hq]; exact hpow _
    refine ⟨∑ o : Q, coeff o 1 • orbVec o 1, ?_, ?_⟩
    · rw [map_sum]; refine Finset.sum_congr rfl fun o _ ↦ by rw [map_smul, horb_free]
    · rw [wreathCycOp_def, ite_eq_right hs_ev, hF_eq]
      simp only [LinearMap.coe_sum, Finset.sum_apply, map_sum, map_smul, horb_act, mul_one]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      rw [Finset.smul_sum]
      exact Finset.sum_nbij' (fun j ↦ cyclicGrpGen ℓ ^ j) (fun r ↦ (Multiplicative.toAdd r).val)
        (fun _ _ ↦ Finset.mem_univ _) (fun r _ ↦ Finset.mem_range.mpr (ZMod.val_lt _))
        (fun j hj ↦ by
          simp only [toAdd_pow, show Multiplicative.toAdd (cyclicGrpGen ℓ) = 1 from rfl,
            nsmul_eq_mul, mul_one, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)])
        (fun r _ ↦ Multiplicative.toAdd.injective (by simp [toAdd_cyclicGrpGen]))
        (fun j _ ↦ by rw [hconst o (cyclicGrpGen ℓ ^ j)])

/-- Harmonic basis cocycle in `C_G.cycles d` attached to `j : WreathHarmIdx G ℓ d`. -/
def wreathHarmCycle (d : ℕ) (j : WreathHarmIdx G ℓ d) :
    ((normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
      (Rep.trivial (ZMod ℓ) G (ZMod ℓ))).cycles d :=
  ((normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
    (Rep.trivial (ZMod ℓ) G (ZMod ℓ))).moduleCatCyclesMk
    (wreathAdaptedVec G ℓ d (Sum.inl j)) (d + 1) (by simp)
    (by rw [← wreathDG_eq_d]; exact wreathDG_adaptedVec_harm G ℓ d j)

/-- The harmonic basis classes `{[wreathHarmCycle G ℓ d j]}` are linearly independent in
`H^d(G; ZMod ℓ)`. -/
theorem linearIndependent_wreathHarmClass (d : ℕ) :
    LinearIndependent (ZMod ℓ) fun j : WreathHarmIdx G ℓ d ↦
      (groupCohomologyIso (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) d
        (normBarResolution (ZMod ℓ) G)).inv
        (((normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
          (Rep.trivial (ZMod ℓ) G (ZMod ℓ))).homologyπ d (wreathHarmCycle G ℓ d j)) := by
  let C_G := (normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
    (Rep.trivial (ZMod ℓ) G (ZMod ℓ))
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hπ0 : C_G.homologyπ d (∑ j : WreathHarmIdx G ℓ d, c j • wreathHarmCycle G ℓ d j) = 0 := by
    rw [map_sum]; simp_rw [map_smul]
    have hinj : Function.Injective (groupCohomologyIso (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) d
        (normBarResolution (ZMod ℓ) G)).inv := fun x y h ↦ by
      simpa using congrArg (groupCohomologyIso (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) d
        (normBarResolution (ZMod ℓ) G)).hom h
    apply hinj; rw [map_zero, map_sum]; simp_rw [map_smul]; exact hc
  have heval : C_G.iCycles d (∑ j : WreathHarmIdx G ℓ d, c j • wreathHarmCycle G ℓ d j) =
      ∑ j : WreathHarmIdx G ℓ d, c j • wreathAdaptedVec G ℓ d (Sum.inl j) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]; congr 1; exact C_G.iCycles_moduleCatCyclesMk (n := d) _ _ _ _
  have hcob : (∑ j : WreathHarmIdx G ℓ d, c j • wreathAdaptedVec G ℓ d (Sum.inl j)) ∈
      wreathCobSub G ℓ d := by
    cases d with
    | zero =>
      have h0 := C_G.moduleCat_eq_zero_of_homologyπ_eq_zero (by simp) _ hπ0
      rw [← heval, h0, map_zero]; exact Submodule.zero_mem _
    | succ d' =>
      obtain ⟨u, hu⟩ := (C_G.moduleCat_homologyπ_eq_zero_iff (n := d' + 1) (m := d')
        (by simp) _).mp hπ0
      rw [mem_wreathCobSub_succ]
      exact ⟨u, (wreathDG_eq_d G ℓ d' u).trans
        ((C_G.moduleCat_iCycles_toCycles_apply (n := d' + 1) d' u).symm.trans
          ((congrArg (C_G.iCycles (d' + 1)) hu).trans heval))⟩
  have hharm : (∑ j : WreathHarmIdx G ℓ d, c j • wreathAdaptedVec G ℓ d (Sum.inl j)) ∈
      wreathHarmSub G ℓ d :=
    Submodule.sum_mem _ fun j _ ↦ by
      rw [wreathAdaptedVec_harm_def]; exact Submodule.smul_mem _ _ (wreathHarmBasis G ℓ d j).2
  have hsum0 : (∑ j : WreathHarmIdx G ℓ d, c j • wreathAdaptedVec G ℓ d (Sum.inl j)) = 0 :=
    Submodule.disjoint_def.mp (isCompl_wreathCob_harm G ℓ d).1 _ hcob hharm
  exact Fintype.linearIndependent_iff.mp (wreathHarmBasis G ℓ d).linearIndependent c
    (Subtype.ext (by rw [Submodule.coe_sum]; simpa [wreathAdaptedVec_harm_def] using hsum0))

/-- Acyclic staircase: every `wreathDW`-cocycle with acyclic slices is a `wreathDW`-coboundary
(and equals `0` at `n = 0`). -/
private lemma acyclic_cocycle_exact : ∀ (n : ℕ) (f : WreathCW G ℓ n),
    (∀ s : Fin (n + 1),
      wreathProjPred G ℓ (n - s.val) (isAcyclicIdx G ℓ) (wreathSliceEquiv G ℓ n f s) =
        wreathSliceEquiv G ℓ n f s) →
    wreathDW G ℓ n f = 0 →
    match n with
    | 0 => f = 0
    | m + 1 => ∃ u : WreathCW G ℓ m, wreathDW G ℓ m u = f := by
  classical
  intro n f hfA hcoc
  cases n with
  | zero =>
    apply (wreathSliceEquiv G ℓ 0).injective; funext s
    have hs0 : s = 0 := Fin.ext (by omega)
    subst hs0
    have hd0 : wreathDB G ℓ 0 (wreathSliceEquiv G ℓ 0 f 0) = 0 := by
      have h0 := congrFun (congrArg (wreathSliceEquiv G ℓ 1) hcoc) 0
      rw [map_zero, wreathSliceEquiv_dW] at h0
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, Nat.zero_le, pow_zero, one_zsmul,
        zero_add, Pi.zero_apply] at h0
      exact (castWreathCB G ℓ (by omega : 0 + 1 = 1 - 0)).injective (by rw [map_zero]; exact h0)
    have h1 := wreathBaseHomotopy_contract_zero G ℓ (wreathSliceEquiv G ℓ 0 f 0)
    have hf0 : wreathProjPred G ℓ 0 (isAcyclicIdx G ℓ) (wreathSliceEquiv G ℓ 0 f 0) =
        wreathSliceEquiv G ℓ 0 f 0 := by convert hfA 0
    rw [hd0, map_zero, hf0] at h1
    rw [map_zero, Pi.zero_apply]
    exact h1.symm
  | succ m =>
    have hcastA : ∀ (a b : ℕ) (h : a = b) (x : WreathCB G ℓ a),
        wreathProjPred G ℓ a (isAcyclicIdx G ℓ) x = x →
        wreathProjPred G ℓ b (isAcyclicIdx G ℓ) (castWreathCB G ℓ h x) =
          castWreathCB G ℓ h x := by rintro _ _ rfl _ hx; simpa [castWreathCB_rfl] using hx
    have htrans : ∀ (a b c : ℕ) (h1 : a = b) (h2 : b = c) (z : WreathCB G ℓ a),
        castWreathCB G ℓ h2 (castWreathCB G ℓ h1 z) = castWreathCB G ℓ (h1.trans h2) z := by
      rintro _ _ _ rfl rfl _; simp [castWreathCB_rfl]
    -- Recursive staircase `uSlice k : WreathCB G ℓ (m - k)` for `k ≤ m`!
    have hrec : ∀ k (hk : k ≤ m),
        ∃ u : ∀ i : Fin (k + 1), WreathCB G ℓ (m - i.val),
          (∀ i : Fin (k + 1),
            wreathProjPred G ℓ (m - i.val) (isAcyclicIdx G ℓ) (u i) = u i) ∧
          (∀ i : Fin (k + 1),
            (if hi : 0 < i.val then
              castWreathCB G ℓ (by have := i.isLt; omega : m - (i.val - 1) = m + 1 - i.val)
                (wreathCycOp G ℓ i.val (u ⟨i.val - 1, by have := i.isLt; omega⟩))
            else 0) +
            ((-1 : ℤ) ^ i.val) •
              castWreathCB G ℓ (by have := i.isLt; omega : (m - i.val) + 1 = m + 1 - i.val)
                (wreathDB G ℓ (m - i.val) (u i)) =
            wreathSliceEquiv G ℓ (m + 1) f ⟨i.val, by have := i.isLt; omega⟩) := by
      intro k
      induction k with
      | zero =>
        intro _
        let f0 : WreathCB G ℓ (m + 1) := wreathSliceEquiv G ℓ (m + 1) f 0
        have hdf0 : wreathDB G ℓ (m + 1) f0 = 0 := by
          have h0 := congrFun (congrArg (wreathSliceEquiv G ℓ (m + 2)) hcoc) 0
          rw [map_zero, Pi.zero_apply, wreathSliceEquiv_dW] at h0
          simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, Nat.zero_le, pow_zero] at h0
          have h0' : (0 : WreathCB G ℓ (m + 2 - 0)) +
              (1 : ℤ) • castWreathCB G ℓ (by omega : (m + 1) + 1 = m + 2 - 0)
                (wreathDB G ℓ (m + 1) f0) = 0 := h0
          rw [zero_add, one_zsmul] at h0'
          exact (castWreathCB G ℓ (by omega : (m + 1) + 1 = m + 2 - 0)).injective
            (by rw [map_zero]; exact h0')
        let u0 : WreathCB G ℓ m := wreathBaseHomotopy G ℓ m f0
        refine ⟨fun i ↦ castWreathCB G ℓ (by have := i.isLt; omega) u0, fun i ↦ ?_, fun i ↦ ?_⟩
        · have hi0 : i.val = 0 := by have := i.isLt; omega
          have hEq : i = 0 := Fin.ext hi0; subst hEq
          exact hcastA m (m - (0 : Fin 1).val) (by simp) u0
            (wreathBaseHomotopy_maps_to_acyclic G ℓ m f0)
        · have hi0 : i.val = 0 := by have := i.isLt; omega
          have hEq : i = 0 := Fin.ext hi0; subst hEq
          simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, pow_zero, one_zsmul, zero_add]
          have hc := wreathBaseHomotopy_contract_succ G ℓ m f0
          have hf0 : wreathProjPred G ℓ (m + 1) (isAcyclicIdx G ℓ) f0 = f0 := by
            have h0' := hfA 0
            simp only [Fin.val_zero, Nat.sub_zero] at h0'
            dsimp only [f0]; convert h0'
          rw [hdf0, map_zero, add_zero, hf0] at hc
          simpa [u0, f0, castWreathCB_rfl] using hc
      | succ k ih =>
        intro hk
        obtain ⟨uPrev, huA, huEq⟩ := ih (by omega)
        -- Next slice `g := f_{k+1} - cycOp (k+1) (uPrev k)` in degree `m - k = (m - (k + 1)) + 1`!
        let fS : WreathCB G ℓ (m + 1 - (k + 1)) :=
          wreathSliceEquiv G ℓ (m + 1) f ⟨k + 1, by omega⟩
        let g : WreathCB G ℓ ((m - (k + 1)) + 1) :=
          castWreathCB G ℓ (by omega) (fS -
            castWreathCB G ℓ (by omega : m - k = m + 1 - (k + 1))
              (wreathCycOp G ℓ (k + 1) (uPrev ⟨k, Nat.lt_succ_self k⟩)))
        have hgA : wreathProjPred G ℓ ((m - (k + 1)) + 1) (isAcyclicIdx G ℓ) g = g := by
          refine hcastA _ _ _ _ ?_
          rw [map_sub, hfA ⟨k + 1, by omega⟩]
          congr 1
          refine hcastA _ _ _ _ ?_
          rw [wreathProjPred_comm_cycOp G ℓ (m - k) (k + 1) (isAcyclicIdx G ℓ)
            (wreathShiftIdx_acyclic G ℓ), huA ⟨k, Nat.lt_succ_self k⟩]
        have hdg : wreathDB G ℓ ((m - (k + 1)) + 1) g = 0 := by
          have hcocS := congrFun (congrArg (wreathSliceEquiv G ℓ (m + 2)) hcoc) ⟨k + 1, by omega⟩
          rw [map_zero, wreathSliceEquiv_dW] at hcocS
          simp only [Nat.succ_pos, ↓reduceDIte, show k + 1 ≤ m + 1 by omega,
            Pi.zero_apply] at hcocS
          have hEqk := huEq ⟨k, Nat.lt_succ_self k⟩
          have hcyc_k : wreathCycOp G ℓ (k + 1) (wreathSliceEquiv G ℓ (m + 1) f ⟨k, by omega⟩) =
              ((-1 : ℤ) ^ k) • castWreathCB G ℓ (by dsimp only; omega)
                (wreathDB G ℓ (m - k)
                  (wreathCycOp G ℓ (k + 1) (uPrev ⟨k, Nat.lt_succ_self k⟩))) := by
            rw [← hEqk, map_add, map_zsmul]
            have h1 : wreathCycOp G ℓ (k + 1) (if hi : 0 < k then
                castWreathCB G ℓ (by omega : m - (k - 1) = m + 1 - k)
                  (wreathCycOp G ℓ k (uPrev ⟨k - 1, by omega⟩)) else 0) = 0 := by
              by_cases hk0 : 0 < k
              · rw [dite_eq_left hk0, ← castWreathCB_cycOp,
                  wreathCycOp_comp_zero G ℓ k (m - (k - 1)) hk0, map_zero]
              · rw [dite_eq_right hk0, map_zero]
            rw [h1, zero_add, ← castWreathCB_cycOp, ← wreathCycOp_comm_dB]
          -- Combine `hcocS` (`cycOp (k+1) f_k + (-1)^{k+1} dB f_{k+1} = 0`) with `hcyc_k`!
          have hdb_eq : castWreathCB G ℓ (by omega : (m + 1 - (k + 1)) + 1 = m + 2 - (k + 1))
                (wreathDB G ℓ (m + 1 - (k + 1)) fS) =
              castWreathCB G ℓ (by omega : (m - k) + 1 = m + 2 - (k + 1))
                (wreathDB G ℓ (m - k)
                  (wreathCycOp G ℓ (k + 1) (uPrev ⟨k, Nat.lt_succ_self k⟩))) := by
            have hsign : ((-1 : ℤ) ^ (k + 1)) •
                (castWreathCB G ℓ (by omega : (m + 1 - (k + 1)) + 1 = m + 2 - (k + 1))
                  (wreathDB G ℓ (m + 1 - (k + 1)) fS) -
                castWreathCB G ℓ (by omega : (m - k) + 1 = m + 2 - (k + 1))
                  (wreathDB G ℓ (m - k)
                    (wreathCycOp G ℓ (k + 1) (uPrev ⟨k, Nat.lt_succ_self k⟩)))) = 0 := by
              have hcoc' : ((-1 : ℤ) ^ (k + 1)) •
                    castWreathCB G ℓ (by omega : (m + 1 - (k + 1)) + 1 = m + 2 - (k + 1))
                      (wreathDB G ℓ (m + 1 - (k + 1)) fS) =
                  -(castWreathCB G ℓ (by dsimp only; omega)
                    (wreathCycOp G ℓ (k + 1) (wreathSliceEquiv G ℓ (m + 1) f ⟨k, by omega⟩))) :=
                eq_neg_of_add_eq_zero_right hcocS
              rw [smul_sub, hcoc', hcyc_k, map_zsmul, htrans]
              have hcancel : ∀ x : WreathCB G ℓ (m + 2 - (k + 1)),
                  -((-1 : ℤ) ^ k • x) - (-1 : ℤ) ^ (k + 1) • x = 0 := fun x ↦ by
                rw [← neg_smul, ← sub_smul]
                have hneg : -((-1 : ℤ) ^ k) - (-1 : ℤ) ^ (k + 1) = 0 := by rw [pow_succ]; ring
                rw [hneg, zero_smul]
              exact hcancel _
            have hmul := congrArg (((-1 : ℤ) ^ (k + 1)) • ·) hsign
            rw [smul_zero, ← mul_zsmul, ← pow_add, ← two_mul, (even_two_mul _).neg_one_pow,
              one_zsmul] at hmul
            exact sub_eq_zero.mp hmul
          apply (castWreathCB G ℓ (by omega : ((m - (k + 1)) + 1) + 1 = m + 2 - (k + 1))).injective
          rw [map_zero, ← castWreathCB_dB G ℓ (by omega : m + 1 - (k + 1) = (m - (k + 1)) + 1)]
          rw [htrans, map_sub, map_sub, hdb_eq]
          have h2 : castWreathCB G ℓ (by omega : (m + 1 - (k + 1)) + 1 = m + 2 - (k + 1))
                (wreathDB G ℓ (m + 1 - (k + 1))
                  (castWreathCB G ℓ (by omega : m - k = m + 1 - (k + 1))
                    (wreathCycOp G ℓ (k + 1) (uPrev ⟨k, Nat.lt_succ_self k⟩)))) =
              castWreathCB G ℓ (by omega : (m - k) + 1 = m + 2 - (k + 1))
                (wreathDB G ℓ (m - k)
                  (wreathCycOp G ℓ (k + 1) (uPrev ⟨k, Nat.lt_succ_self k⟩))) := by
            rw [← castWreathCB_dB G ℓ (by omega : m - k = m + 1 - (k + 1)), htrans]
          rw [h2, sub_self]
        let uNext : WreathCB G ℓ (m - (k + 1)) :=
          ((-1 : ℤ) ^ (k + 1)) • wreathBaseHomotopy G ℓ (m - (k + 1)) g
        let uAll : ∀ i : Fin (k + 2), WreathCB G ℓ (m - i.val) := fun i ↦
          if hi : i.val < k + 1 then uPrev ⟨i.val, hi⟩
          else castWreathCB G ℓ (by have := i.isLt; omega : m - (k + 1) = m - i.val) uNext
        refine ⟨uAll, fun i ↦ ?_, fun i ↦ ?_⟩
        · dsimp only [uAll]; by_cases hi : i.val < k + 1
          · rw [dite_eq_left hi]; exact huA ⟨i.val, hi⟩
          · rw [dite_eq_right hi]
            refine hcastA _ _ _ _ ?_
            dsimp only [uNext]
            rw [map_zsmul, wreathBaseHomotopy_maps_to_acyclic]
        · by_cases hi : i.val < k + 1
          · have h1 : uAll i = uPrev ⟨i.val, hi⟩ := dite_eq_left hi
            have hprev_eq := huEq ⟨i.val, hi⟩
            rw [h1]
            by_cases hi0 : 0 < i.val
            · rw [dite_eq_left hi0] at hprev_eq ⊢
              have h2 : uAll ⟨i.val - 1, by have := i.isLt; omega⟩ =
                  uPrev ⟨i.val - 1, by omega⟩ := dite_eq_left (by dsimp only; omega)
              rw [h2]; exact hprev_eq
            · rw [dite_eq_right hi0] at hprev_eq ⊢; exact hprev_eq
          · have hik : i.val = k + 1 := by have := i.isLt; omega
            have hi0 : 0 < i.val := by omega
            rw [dite_eq_left hi0]
            have hstep : ∀ (j : Fin (k + 2)) (hj : j.val = k + 1) (_hj0 : 0 < j.val),
                castWreathCB G ℓ (by have := j.isLt; omega : m - (j.val - 1) = m + 1 - j.val)
                  (wreathCycOp G ℓ j.val (uAll ⟨j.val - 1, by have := j.isLt; omega⟩)) +
                ((-1 : ℤ) ^ j.val) •
                  castWreathCB G ℓ (by have := j.isLt; omega : (m - j.val) + 1 = m + 1 - j.val)
                    (wreathDB G ℓ (m - j.val) (uAll j)) =
                wreathSliceEquiv G ℓ (m + 1) f ⟨j.val, by have := j.isLt; omega⟩ := by
              intro j hj hj0
              have hj_eq : j = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext hj
              subst hj_eq
              have h1 : uAll ⟨k + 1 - 1, by omega⟩ = uPrev ⟨k, Nat.lt_succ_self k⟩ :=
                dite_eq_left (Nat.lt_succ_self k)
              have h2 : uAll ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = uNext := by
                change dite (k + 1 < k + 1) _ _ = _
                rw [dite_eq_right (lt_irrefl _), castWreathCB_rfl]
              rw [h1, h2]
              dsimp only [uNext]
              rw [map_zsmul, map_zsmul, ← mul_zsmul, ← pow_add, ← two_mul,
                (even_two_mul _).neg_one_pow, one_zsmul]
              have hc := wreathBaseHomotopy_contract_succ G ℓ (m - (k + 1)) g
              rw [hdg, map_zero, add_zero, hgA] at hc
              rw [hc]
              dsimp only [g]
              have hinv : ∀ (a b : ℕ) (h : a = b) (x : WreathCB G ℓ b),
                  castWreathCB G ℓ h (castWreathCB G ℓ h.symm x) = x := by
                rintro _ _ rfl _; simp [castWreathCB_rfl]
              rw [hinv _ _ (by omega : (m - (k + 1)) + 1 = m + 1 - (k + 1)), add_sub_cancel]
            exact hstep i hik hi0
    obtain ⟨uSlices, huA, huEq⟩ := hrec m (le_refl m)
    refine ⟨(wreathSliceEquiv G ℓ m).symm uSlices, ?_⟩
    apply (wreathSliceEquiv G ℓ (m + 1)).injective
    funext s
    rw [wreathSliceEquiv_dW, LinearEquiv.apply_symm_apply]
    by_cases hsm : s.val ≤ m
    · rw [dite_eq_left hsm]; exact huEq ⟨s.val, Nat.lt_succ_of_le hsm⟩
    · have hstop : s.val = m + 1 := by have := s.isLt; omega
      have hpos : 0 < s.val := by omega
      rw [dite_eq_left hpos, dite_eq_right hsm, add_zero]
      -- Top slice `s = m + 1` in `WreathCB G ℓ 0`: `g := f_{m+1} - cycOp (m+1) (u m)` has
      -- `dB 0 g = 0`.
      have hstep_top : ∀ (j : Fin (m + 2)) (hj : j.val = m + 1) (_hj0 : 0 < j.val),
          castWreathCB G ℓ (by have := j.isLt; omega : m - (j.val - 1) = m + 1 - j.val)
            (wreathCycOp G ℓ j.val (uSlices ⟨j.val - 1, by have := j.isLt; omega⟩)) =
          wreathSliceEquiv G ℓ (m + 1) f j := by
        intro j hj hj0
        have hj_eq : j = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := Fin.ext hj
        subst hj_eq
        let fTop : WreathCB G ℓ 0 :=
          castWreathCB G ℓ (Nat.sub_self (m + 1))
            (wreathSliceEquiv G ℓ (m + 1) f ⟨m + 1, Nat.lt_succ_self _⟩)
        let uTop : WreathCB G ℓ 0 :=
          castWreathCB G ℓ (Nat.sub_self m) (uSlices ⟨m, Nat.lt_succ_self m⟩)
        let gTop : WreathCB G ℓ 0 := fTop - wreathCycOp G ℓ (m + 1) uTop
        have hgA : wreathProjPred G ℓ 0 (isAcyclicIdx G ℓ) gTop = gTop := by
          dsimp only [gTop]
          rw [map_sub, hcastA _ 0 _ _ (hfA ⟨m + 1, Nat.lt_succ_self _⟩),
            wreathProjPred_comm_cycOp G ℓ 0 (m + 1) (isAcyclicIdx G ℓ)
              (wreathShiftIdx_acyclic G ℓ), hcastA _ 0 _ _ (huA ⟨m, Nat.lt_succ_self m⟩)]
        have hdg : wreathDB G ℓ 0 gTop = 0 := by
          have hcocS := congrFun (congrArg (wreathSliceEquiv G ℓ (m + 2)) hcoc) ⟨m + 1, by omega⟩
          rw [map_zero, wreathSliceEquiv_dW] at hcocS
          simp only [Nat.succ_pos, ↓reduceDIte, le_refl, Pi.zero_apply] at hcocS
          have hEqm := huEq ⟨m, Nat.lt_succ_self m⟩
          have hcyc_m : wreathCycOp G ℓ (m + 1) (wreathSliceEquiv G ℓ (m + 1) f ⟨m, by omega⟩) =
              ((-1 : ℤ) ^ m) • castWreathCB G ℓ (by dsimp only; omega)
                (wreathDB G ℓ 0 (wreathCycOp G ℓ (m + 1) uTop)) := by
            rw [← hEqm, map_add, map_zsmul]
            have h1 : wreathCycOp G ℓ (m + 1) (if hi : 0 < m then
                castWreathCB G ℓ (by omega : m - (m - 1) = m + 1 - m)
                  (wreathCycOp G ℓ m (uSlices ⟨m - 1, by omega⟩)) else 0) = 0 := by
              by_cases hm0 : 0 < m
              · rw [dite_eq_left hm0, ← castWreathCB_cycOp,
                  wreathCycOp_comp_zero G ℓ m (m - (m - 1)) hm0, map_zero]
              · rw [dite_eq_right hm0, map_zero]
            rw [h1, zero_add, ← castWreathCB_cycOp, ← wreathCycOp_comm_dB]
            congr 1
            dsimp only [uTop]
            rw [← castWreathCB_cycOp, ← castWreathCB_dB G ℓ (Nat.sub_self m), htrans]
          have hcoc' : ((-1 : ℤ) ^ (m + 1)) • castWreathCB G ℓ
                (by omega : 0 + 1 = m + 2 - (m + 1)) (wreathDB G ℓ 0 fTop) =
              -(castWreathCB G ℓ (by dsimp only; omega)
                (wreathCycOp G ℓ (m + 1) (wreathSliceEquiv G ℓ (m + 1) f ⟨m, by omega⟩))) := by
            have h1 := eq_neg_of_add_eq_zero_right hcocS
            dsimp only [fTop]
            rw [← castWreathCB_dB G ℓ (Nat.sub_self (m + 1)), htrans]
            exact h1
          have hsign : ((-1 : ℤ) ^ (m + 1)) • castWreathCB G ℓ
                (by omega : 0 + 1 = m + 2 - (m + 1)) (wreathDB G ℓ 0 gTop) = 0 := by
            dsimp only [gTop]
            rw [map_sub, map_sub, smul_sub, hcoc', hcyc_m, map_zsmul, htrans]
            have hcancel : ∀ x : WreathCB G ℓ (m + 2 - (m + 1)),
                -((-1 : ℤ) ^ m • x) - (-1 : ℤ) ^ (m + 1) • x = 0 := fun x ↦ by
              rw [← neg_smul, ← sub_smul]
              have hneg : -((-1 : ℤ) ^ m) - (-1 : ℤ) ^ (m + 1) = 0 := by rw [pow_succ]; ring
              rw [hneg, zero_smul]
            exact hcancel _
          have hmul := congrArg (((-1 : ℤ) ^ (m + 1)) • ·) hsign
          rw [smul_zero, ← mul_zsmul, ← pow_add, ← two_mul, (even_two_mul _).neg_one_pow,
            one_zsmul] at hmul
          exact (castWreathCB G ℓ (by omega : 0 + 1 = m + 2 - (m + 1))).injective
            (by rw [map_zero]; exact hmul)
        have h0 := wreathBaseHomotopy_contract_zero G ℓ gTop
        rw [hdg, map_zero, hgA] at h0
        have heq0 : wreathCycOp G ℓ (m + 1) uTop = fTop := (sub_eq_zero.mp h0.symm).symm
        apply (castWreathCB G ℓ (Nat.sub_self (m + 1))).injective
        rw [htrans]
        dsimp only [uTop, fTop] at heq0
        rw [← castWreathCB_cycOp] at heq0
        exact heq0
      exact hstep_top s hstop hpos

/-- Free-orbit exactness on `WreathCW`: every `wreathDW`-cocycle with free-orbit slices and
vanishing slice `0` is a `wreathDW`-coboundary (and equals `0` at `k = 0`). -/
private lemma free_cocycle_exact (k : ℕ) (g : WreathCW G ℓ k)
    (hg_proj : ∀ s : Fin (k + 1),
      wreathProjPred G ℓ (k - s.val) (isFreeHarmIdx G ℓ) (wreathSliceEquiv G ℓ k g s) =
        wreathSliceEquiv G ℓ k g s)
    (hg_coc : wreathDW G ℓ k g = 0)
    (hg0 : wreathSliceEquiv G ℓ k g 0 = 0) :
    match k with
    | 0 => g = 0
    | m + 1 => ∃ u : WreathCW G ℓ m, wreathDW G ℓ m u = g := by
  classical
  have hcastProj : ∀ (a b : ℕ) (h : a = b) (x : WreathCB G ℓ a),
      wreathProjPred G ℓ b (isFreeHarmIdx G ℓ) (castWreathCB G ℓ h x) =
        castWreathCB G ℓ h (wreathProjPred G ℓ a (isFreeHarmIdx G ℓ) x) := by
    rintro _ _ rfl _; simp [castWreathCB_rfl]
  have hdB_free : ∀ (j : ℕ) (x : WreathCB G ℓ j),
      wreathDB G ℓ j (wreathProjPred G ℓ j (isFreeHarmIdx G ℓ) x) = 0 := fun j x ↦ by
    have h : (wreathDB G ℓ j).comp (wreathProjPred G ℓ j (isFreeHarmIdx G ℓ)) = 0 :=
      (wreathPowBasis G ℓ j).ext fun p ↦ by
        simp only [LinearMap.comp_apply, LinearMap.zero_apply, wreathPowBasis_apply,
          wreathProjPred_powBasisVec]
        split_ifs with hf
        · exact wreathDB_powBasisVec_of_allHarm G ℓ p ((isFreeHarmIdx_iff G ℓ p).mp hf).1
        · exact map_zero _
    exact LinearMap.congr_fun h x
  have hg_proj' : ∀ s : Fin (k + 1),
      wreathProjPred G ℓ (k - s.val) (isFreeHarmIdx G ℓ) (wreathSliceEquiv G ℓ k g s) =
        wreathSliceEquiv G ℓ k g s := fun s ↦ by convert hg_proj s
  cases k with
  | zero =>
    apply (wreathSliceEquiv G ℓ 0).injective; funext s
    rw [show s = 0 from Fin.ext (by simp), map_zero, Pi.zero_apply]; exact hg0
  | succ m =>
    have hex : ∀ s : Fin (m + 1), ∃ u : WreathCB G ℓ (m - s.val),
        wreathProjPred G ℓ (m - s.val) (isFreeHarmIdx G ℓ) u = u ∧
        wreathCycOp G ℓ (s.val + 1) u =
          castWreathCB G ℓ (by omega : m + 1 - (s.val + 1) = m - s.val)
            (wreathSliceEquiv G ℓ (m + 1) g ⟨s.val + 1, by have := s.isLt; omega⟩) := by
      intro s
      have hker_s : wreathCycOp G ℓ (s.val + 2)
          (castWreathCB G ℓ (by omega : m + 1 - (s.val + 1) = m - s.val)
            (wreathSliceEquiv G ℓ (m + 1) g ⟨s.val + 1, by have := s.isLt; omega⟩)) = 0 := by
        have h0 := congrFun (congrArg (wreathSliceEquiv G ℓ (m + 2)) hg_coc)
          ⟨s.val + 2, by have := s.isLt; omega⟩
        rw [map_zero, Pi.zero_apply, wreathSliceEquiv_dW] at h0
        simp only [Nat.succ_pos, ↓reduceDIte] at h0
        have h2 : (if hsn : s.val + 2 ≤ m + 1 then
            ((-1 : ℤ) ^ (s.val + 2)) •
              castWreathCB G ℓ (by omega : (m + 1 - (s.val + 2)) + 1 = m + 2 - (s.val + 2))
                (wreathDB G ℓ (m + 1 - (s.val + 2))
                  (wreathSliceEquiv G ℓ (m + 1) g ⟨s.val + 2, by omega⟩)) else 0) = 0 := by
          split_ifs with hsn
          · have hd0 : wreathDB G ℓ (m + 1 - (s.val + 2))
                (wreathSliceEquiv G ℓ (m + 1) g ⟨s.val + 2, by omega⟩) = 0 := by
              rw [← hg_proj' ⟨s.val + 2, by omega⟩]
              exact hdB_free _ _
            rw [hd0, map_zero, smul_zero]
          · rfl
        rw [h2, add_zero] at h0
        have h0' : wreathCycOp G ℓ (s.val + 2)
            (wreathSliceEquiv G ℓ (m + 1) g ⟨s.val + 1, by have := s.isLt; omega⟩) = 0 :=
          (castWreathCB G ℓ (by omega : m + 1 - (s.val + 2 - 1) = m + 2 - (s.val + 2))).injective
            (by rw [map_zero]; exact h0)
        rw [← castWreathCB_cycOp, h0', map_zero]
      have hfr_s : wreathProjPred G ℓ (m - s.val) (isFreeHarmIdx G ℓ)
          (castWreathCB G ℓ (by omega : m + 1 - (s.val + 1) = m - s.val)
            (wreathSliceEquiv G ℓ (m + 1) g ⟨s.val + 1, by have := s.isLt; omega⟩)) =
          castWreathCB G ℓ (by omega : m + 1 - (s.val + 1) = m - s.val)
            (wreathSliceEquiv G ℓ (m + 1) g ⟨s.val + 1, by have := s.isLt; omega⟩) := by
        rw [hcastProj]
        exact congrArg _ (hg_proj' ⟨s.val + 1, by have := s.isLt; omega⟩)
      exact wreathCycOp_exact_on_free G ℓ (m - s.val) (s.val + 1) (Nat.succ_pos _) _ hfr_s hker_s
    let uF : WreathCW G ℓ m := (wreathSliceEquiv G ℓ m).symm fun s ↦ Classical.choose (hex s)
    refine ⟨uF, ?_⟩
    apply (wreathSliceEquiv G ℓ (m + 1)).injective; funext s
    rw [wreathSliceEquiv_dW]
    have hvert0 : (if hsn : s.val ≤ m then
        ((-1 : ℤ) ^ s.val) •
          castWreathCB G ℓ (by omega : (m - s.val) + 1 = m + 1 - s.val)
            (wreathDB G ℓ (m - s.val)
              (wreathSliceEquiv G ℓ m uF ⟨s.val, by omega⟩)) else 0) = 0 := by
      split_ifs with hsn
      · have hd0 : wreathDB G ℓ (m - s.val)
            (wreathSliceEquiv G ℓ m uF ⟨s.val, by omega⟩) = 0 := by
          simp only [uF, LinearEquiv.apply_symm_apply]
          rw [← (Classical.choose_spec (hex ⟨s.val, by omega⟩)).1]
          exact hdB_free _ _
        rw [hd0, map_zero, smul_zero]
      · rfl
    rw [hvert0, add_zero]
    by_cases hs0 : 0 < s.val
    · rw [dite_eq_left hs0]
      simp only [uF, LinearEquiv.apply_symm_apply]
      have hspec := (Classical.choose_spec (hex ⟨s.val - 1, by have := s.isLt; omega⟩)).2
      have hstep : ∀ (j : ℕ) (hj : j = s.val) (_hspec' : wreathCycOp G ℓ j
          (Classical.choose (hex ⟨s.val - 1, by have := s.isLt; omega⟩)) =
          castWreathCB G ℓ (by have := s.isLt; omega : m + 1 - j = m - (s.val - 1))
            (wreathSliceEquiv G ℓ (m + 1) g ⟨j, by have := s.isLt; omega⟩)),
          castWreathCB G ℓ (by have := s.isLt; omega : m - (s.val - 1) = m + 1 - s.val)
            (wreathCycOp G ℓ s.val
              (Classical.choose (hex ⟨s.val - 1, by have := s.isLt; omega⟩))) =
            wreathSliceEquiv G ℓ (m + 1) g s := by
        rintro _ rfl hspec'
        rw [hspec']
        have hinv : ∀ (a b : ℕ) (h : a = b) (x : WreathCB G ℓ a),
            castWreathCB G ℓ h.symm (castWreathCB G ℓ h x) = x := by
          rintro _ _ rfl _; simp [castWreathCB_rfl]
        exact hinv _ _ _ _
      exact hstep (s.val - 1 + 1) (by omega) hspec
    · rw [dite_eq_right hs0, show s = 0 from Fin.ext (by simp only [Fin.val_zero]; omega), hg0]

omit [Finite G] in
private lemma wreathSliceEquiv_sum {ι : Type*} (n : ℕ) (t : Finset ι)
    (g : ι → WreathCW G ℓ n) (s : Fin (n + 1)) :
    wreathSliceEquiv G ℓ n (∑ i ∈ t, g i) s = ∑ i ∈ t, wreathSliceEquiv G ℓ n (g i) s :=
  map_sum ((LinearMap.proj (R := ZMod ℓ) s).comp (wreathSliceEquiv G ℓ n).toLinearMap) g t

private lemma constHarm_eq_sum_wreathPower (n : ℕ) (f fC : WreathCW G ℓ n)
    (hfC_def : ∀ s : Fin (n + 1),
      wreathSliceEquiv G ℓ n fC s =
        wreathProjPred G ℓ (n - s.val) (isConstHarmIdx G ℓ) (wreathSliceEquiv G ℓ n f s))
    (hfC0 : wreathSliceEquiv G ℓ n fC 0 = 0)
    (hfC_coc' : (((wreathResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ)
      (Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ))).d n (n + 1)) fC = 0) :
    ∃ c : ∀ (d : ℕ), ℓ * d < n → WreathHarmIdx G ℓ d → ZMod ℓ,
      (groupCohomologyIso (Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ)) n
        (wreathResolution (ZMod ℓ) G ℓ)).inv
          (((wreathResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ)
            (Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ))).homologyπ n
              (((wreathResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ)
                (Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ))).moduleCatCyclesMk fC (n + 1)
                  (by simp) hfC_coc')) =
      ∑ d : Fin (n + 1), if hd : ℓ * d.val < n then
        ∑ j : WreathHarmIdx G ℓ d.val,
          c d.val hd j • ((by omega : (n - ℓ * d.val) + ℓ * d.val = n) ▸
            wreathPowerClass G ℓ (n - ℓ * d.val) d.val (wreathHarmCycle G ℓ d.val j))
      else 0 := by
  classical
  let T_W := Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ)
  let P_W := wreathResolution (ZMod ℓ) G ℓ
  let C_W := P_W.complex.linearYonedaObj (ZMod ℓ) T_W
  let constIdx (d : ℕ) (j : WreathHarmIdx G ℓ d) : WreathPowIdx G ℓ (ℓ * d) :=
    ⟨⟨fun _ ↦ d, by simp [ZMod.card]⟩, fun _ ↦ Sum.inl j⟩
  let c : ∀ (d : ℕ), ℓ * d < n → WreathHarmIdx G ℓ d → ZMod ℓ := fun d hd j ↦
    wreathPowCoord G ℓ (ℓ * d)
      (castWreathCB G ℓ (by omega : n - (n - ℓ * d) = ℓ * d)
        (wreathSliceEquiv G ℓ n f ⟨n - ℓ * d, by omega⟩))
      (constIdx d j)
  refine ⟨c, ?_⟩
  have hterm_eq : ∀ (d : Fin (n + 1)) (hd : ℓ * d.val < n) (j : WreathHarmIdx G ℓ d.val),
      ((by omega : (n - ℓ * d.val) + ℓ * d.val = n) ▸
        wreathPowerClass G ℓ (n - ℓ * d.val) d.val (wreathHarmCycle G ℓ d.val j)) =
      (groupCohomologyIso T_W n P_W).inv
        (C_W.homologyπ n (C_W.moduleCatCyclesMk
          ((by omega : (n - ℓ * d.val) + ℓ * d.val = n) ▸
            wreathPowerCochain ℓ (n - ℓ * d.val) d.val (wreathAdaptedVec G ℓ d.val (Sum.inl j)))
          (n + 1) (by simp) (by
            have hstep : ∀ (k : ℕ) (hk : (n - ℓ * d.val) + ℓ * d.val = k),
                C_W.d k (k + 1)
                  (hk ▸ wreathPowerCochain ℓ (n - ℓ * d.val) d.val
                    (wreathAdaptedVec G ℓ d.val (Sum.inl j))) = 0 := by
              rintro _ rfl
              exact wreathPowerCochain_isCocycle ℓ (n - ℓ * d.val) d.val _
                (by rw [← wreathDG_eq_comp]; exact wreathDG_adaptedVec_harm G ℓ d.val j)
            exact hstep n (by omega)))) := fun d hd j ↦ by
    have hstep : ∀ (k : ℕ) (hk : (n - ℓ * d.val) + ℓ * d.val = k),
        (hk ▸ wreathPowerClass G ℓ (n - ℓ * d.val) d.val (wreathHarmCycle G ℓ d.val j) :
          groupCohomology T_W k) =
        (groupCohomologyIso T_W k P_W).inv
          (C_W.homologyπ k (C_W.moduleCatCyclesMk
            (hk ▸ wreathPowerCochain ℓ (n - ℓ * d.val) d.val
              (wreathAdaptedVec G ℓ d.val (Sum.inl j)))
            (k + 1) (by simp) (by
              cases hk
              exact wreathPowerCochain_isCocycle ℓ (n - ℓ * d.val) d.val _
                (by rw [← wreathDG_eq_comp]; exact wreathDG_adaptedVec_harm G ℓ d.val j)))) := by
      rintro _ rfl
      simp_rw [wreathPowerClass_eq]
      congr 2
      apply C_W.moduleCat_iCycles_injective
      have hiG : ((normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
          (Rep.trivial (ZMod ℓ) G (ZMod ℓ))).iCycles d.val (wreathHarmCycle G ℓ d.val j) =
          wreathAdaptedVec G ℓ d.val (Sum.inl j) :=
        ((normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
          (Rep.trivial (ZMod ℓ) G (ZMod ℓ))).iCycles_moduleCatCyclesMk (n := d.val) _ _ _ _
      refine Eq.trans ?_
        (Eq.trans (congrArg (wreathPowerCochain ℓ (n - ℓ * d.val) d.val) hiG) ?_)
      · exact C_W.i_cyclesMk _ _ _ _
      · exact (C_W.iCycles_moduleCatCyclesMk (n := (n - ℓ * d.val) + ℓ * d.val) _ _ _ _).symm
    exact hstep n (by omega)
  have hsum_cyc : (∑ d : Fin (n + 1), if hd : ℓ * d.val < n then
        ∑ j : WreathHarmIdx G ℓ d.val,
          c d.val hd j • ((by omega : (n - ℓ * d.val) + ℓ * d.val = n) ▸
            wreathPowerCochain ℓ (n - ℓ * d.val) d.val (wreathAdaptedVec G ℓ d.val (Sum.inl j)))
      else (0 : WreathCW G ℓ n)) = fC := by
    apply (wreathSliceEquiv G ℓ n).injective; funext s
    by_cases hs0 : s.val = 0
    · have hs_eq : s = 0 := Fin.ext hs0; subst hs_eq
      rw [hfC0, wreathSliceEquiv_sum, Finset.sum_eq_zero]
      intro d _; split_ifs with hd
      · rw [wreathSliceEquiv_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [map_smul, Pi.smul_apply]
        have h0 : wreathSliceEquiv G ℓ n ((by omega : (n - ℓ * d.val) + ℓ * d.val = n) ▸
            wreathPowerCochain ℓ (n - ℓ * d.val) d.val
              (wreathAdaptedVec G ℓ d.val (Sum.inl j))) 0 = 0 := by
          refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
            Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
          change (wreathSliceEquiv G ℓ n _ 0).hom (Finsupp.single x (1 : ZMod ℓ)) = 0
          rw [wreathSliceEquiv_apply_single]
          have hc' : ∀ (k : ℕ) (hk : (n - ℓ * d.val) + ℓ * d.val = k)
              (b : CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ k) (_hb : b.1.val = 0),
              (hk ▸ wreathPowerCochain ℓ (n - ℓ * d.val) d.val
                (wreathAdaptedVec G ℓ d.val (Sum.inl j)) : WreathCW G ℓ k).hom
                (Finsupp.single b (1 : ZMod ℓ)) = 0 := by
            rintro _ rfl b hb
            rw [wreathPowerCochain_single]; simp_rw [wreathPowerVal_eq]
            rw [dite_eq_right (fun h ↦ by omega)]
          exact hc' n (by omega) ⟨0, (1, x)⟩ rfl
        rw [h0, smul_zero]
      · rw [map_zero, Pi.zero_apply]
    · have hfCs : wreathSliceEquiv G ℓ n fC s =
          wreathProjPred G ℓ (n - s.val) (isConstHarmIdx G ℓ) (wreathSliceEquiv G ℓ n f s) := by
        convert hfC_def s
      rw [hfCs]
      have hslice_pc : ∀ (d : ℕ) (hd : ℓ * d < n) (j : WreathHarmIdx G ℓ d),
          wreathSliceEquiv G ℓ n ((by omega : (n - ℓ * d) + ℓ * d = n) ▸
            wreathPowerCochain ℓ (n - ℓ * d) d (wreathAdaptedVec G ℓ d (Sum.inl j))) s =
          if hsd : s.val = n - ℓ * d then
            castWreathCB G ℓ (by omega : ℓ * d = n - s.val)
              (wreathPowBasisVec G ℓ (constIdx d j))
          else 0 := fun d hd j ↦ by
        refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
          Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
        change (wreathSliceEquiv G ℓ n _ s).hom (Finsupp.single x (1 : ZMod ℓ)) =
          (if hsd : s.val = n - ℓ * d then
            castWreathCB G ℓ (by omega : ℓ * d = n - s.val)
              (wreathPowBasisVec G ℓ (constIdx d j))
          else 0).hom (Finsupp.single x (1 : ZMod ℓ))
        rw [wreathSliceEquiv_apply_single]
        have hc' : ∀ (k : ℕ) (hk : (n - ℓ * d) + ℓ * d = k) (s' : Fin (k + 1))
            (x' : PowCell (NonDegTuple G) ℓ (k - s'.val)),
            (hk ▸ wreathPowerCochain ℓ (n - ℓ * d) d
              (wreathAdaptedVec G ℓ d (Sum.inl j)) : WreathCW G ℓ k).hom
              (Finsupp.single ⟨s', (1, x')⟩ (1 : ZMod ℓ)) =
            (if hsd : s'.val = n - ℓ * d then
              castWreathCB G ℓ (by omega : ℓ * d = k - s'.val)
                (wreathPowBasisVec G ℓ (constIdx d j))
            else 0).hom (Finsupp.single x' (1 : ZMod ℓ)) := by
          rintro _ rfl s' x'
          rw [wreathPowerCochain_single]; simp_rw [wreathPowerVal_eq]
          by_cases hsd : s'.val = n - ℓ * d
          · rw [dite_eq_left hsd, castWreathCB_apply_single, wreathPowBasisVec_def,
              powCochain_apply_single]
            have hcast_deg : ∀ (a b : ℕ) (h : a = b) (y : PowCell (NonDegTuple G) ℓ a)
                (i : ZMod ℓ), ((h ▸ y : PowCell (NonDegTuple G) ℓ b).val i).1 = (y.val i).1 := by
              rintro _ _ rfl _ _; rfl
            have hiff : (s'.val = n - ℓ * d ∧ ∀ i : ZMod ℓ, (x'.val i).1 = d) ↔
                (∀ i : ZMod ℓ, (((by omega : (n - ℓ * d) + ℓ * d - s'.val = ℓ * d) ▸ x' :
                  PowCell (NonDegTuple G) ℓ (ℓ * d)).val i).1 = d) := by
              simp_rw [hcast_deg]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsd, h⟩⟩
            by_cases hall : ∀ i : ZMod ℓ, (x'.val i).1 = d
            · rw [dite_eq_left ⟨hsd, hall⟩, dite_eq_left (hiff.mp ⟨hsd, hall⟩)]
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              have htr : ∀ (a b : ℕ) (h : a = b) (y : PowCell (NonDegTuple G) ℓ a)
                  (h1 : (y.val i).1 = d)
                  (h2 : ((h ▸ y : PowCell (NonDegTuple G) ℓ b).val i).1 = d),
                  (h2 ▸ ((h ▸ y : PowCell (NonDegTuple G) ℓ b).val i).2 : NonDegTuple G d) =
                    h1 ▸ (y.val i).2 := by rintro _ _ rfl _ _ _; rfl
              dsimp only [constIdx]
              congr 2; exact (htr _ _ _ x' (hall i) _).symm
            · rw [dite_eq_right (fun h ↦ hall h.2),
                dite_eq_right (mt hiff.mpr (fun h ↦ hall h.2))]
          · rw [dite_eq_right hsd, dite_eq_right (fun h ↦ hsd h.1)]; rfl
        exact hc' n (by omega) s x
      rw [wreathSliceEquiv_sum]
      have hℓ_pos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
      have hs_le : s.val ≤ n := Nat.lt_succ_iff.mp s.isLt
      rw [← sum_wreathPowCoord_powBasisVec G ℓ (n - s.val) (wreathSliceEquiv G ℓ n f s), map_sum]
      simp_rw [map_smul, wreathProjPred_powBasisVec]
      by_cases hdiv : ℓ ∣ (n - s.val)
      · rcases hdiv with ⟨d₀, hd₀⟩
        have hd₀_lt : ℓ * d₀ < n := by omega
        have hd₀_le : d₀ < n + 1 := by
          have : d₀ ≤ ℓ * d₀ := Nat.le_mul_of_pos_left d₀ hℓ_pos; omega
        rw [Finset.sum_eq_single ⟨d₀, hd₀_le⟩]
        · rw [dite_eq_left hd₀_lt, wreathSliceEquiv_sum]
          have hL_eq : ∑ j : WreathHarmIdx G ℓ d₀,
                wreathSliceEquiv G ℓ n (c d₀ hd₀_lt j •
                  ((by omega : (n - ℓ * d₀) + ℓ * d₀ = n) ▸
                    wreathPowerCochain ℓ (n - ℓ * d₀) d₀
                      (wreathAdaptedVec G ℓ d₀ (Sum.inl j)))) s =
              ∑ j : WreathHarmIdx G ℓ d₀,
                wreathPowCoord G ℓ (n - s.val) (wreathSliceEquiv G ℓ n f s)
                  ⟨⟨fun _ ↦ d₀, by simp [ZMod.card, hd₀]⟩, fun _ ↦ Sum.inl j⟩ •
                wreathPowBasisVec G ℓ
                  ⟨⟨fun _ ↦ d₀, by simp [ZMod.card, hd₀]⟩, fun _ ↦ Sum.inl j⟩ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul, Pi.smul_apply, hslice_pc d₀ hd₀_lt j,
              dite_eq_left (by omega : s.val = n - ℓ * d₀)]
            have htr : ∀ (m : ℕ) (hm : ℓ * d₀ = m) (s1 s2 : Fin (n + 1)) (_hs12 : s1 = s2)
                (hm1 : m = n - s1.val) (hm2 : ℓ * d₀ = n - s2.val),
                wreathPowCoord G ℓ (ℓ * d₀)
                    (castWreathCB G ℓ hm2.symm (wreathSliceEquiv G ℓ n f s2)) (constIdx d₀ j) •
                  castWreathCB G ℓ hm (wreathPowBasisVec G ℓ (constIdx d₀ j)) =
                wreathPowCoord G ℓ m (castWreathCB G ℓ hm1.symm (wreathSliceEquiv G ℓ n f s1))
                    ⟨⟨fun _ ↦ d₀, by
                      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, hm]⟩,
                      fun _ ↦ Sum.inl j⟩ •
                  wreathPowBasisVec G ℓ
                    ⟨⟨fun _ ↦ d₀, by
                      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, hm]⟩,
                      fun _ ↦ Sum.inl j⟩ := by
              rintro _ rfl s1 _ rfl hm1 hm2; simp [castWreathCB_rfl, constIdx]
            have htr' := htr (n - s.val) hd₀.symm s ⟨n - ℓ * d₀, by omega⟩
              (Fin.ext (by dsimp only; omega)) rfl (by dsimp only; omega)
            simpa [castWreathCB_rfl] using htr'
          rw [hL_eq]; symm
          let emb : WreathHarmIdx G ℓ d₀ → WreathPowIdx G ℓ (n - s.val) := fun j ↦
            ⟨⟨fun _ ↦ d₀, by simp [ZMod.card, hd₀]⟩, fun _ ↦ Sum.inl j⟩
          have hemb_inj : Function.Injective emb := fun j₁ j₂ h ↦ by
            have h2 := congrFun (eq_of_heq (Sigma.mk.inj_iff.mp h).2) 0
            exact Sum.inl.inj h2
          have hfilt_eq : Finset.univ.filter (isConstHarmIdx G ℓ (m := n - s.val)) =
              Finset.univ.image emb := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro hhc
              rcases (isConstHarmIdx_iff G ℓ p).mp hhc with ⟨d', j', h'⟩
              have hsum : ∑ i : ZMod ℓ, p.1.1 i = ℓ * d' := by
                have hi : ∀ i : ZMod ℓ, p.1.1 i = d' := fun i ↦ (Sigma.mk.inj_iff.mp (h' i)).1
                simp [hi, ZMod.card]
              have hd' : d' = d₀ := Nat.eq_of_mul_eq_mul_left hℓ_pos
                (hsum.symm.trans (p.1.2.trans hd₀))
              subst hd'
              refine ⟨j', Sigma.ext (Subtype.ext (funext fun i ↦
                (Sigma.mk.inj_iff.mp (h' i)).1.symm)) ?_⟩
              refine Function.hfunext rfl fun i₁ i₂ hi ↦ ?_
              subst hi; exact (Sigma.mk.inj_iff.mp (h' i₁)).2.symm
            · rintro ⟨j, rfl⟩; exact (isConstHarmIdx_iff G ℓ _).mpr ⟨d₀, j, fun _ ↦ rfl⟩
          have hsum_filt : ∑ p : WreathPowIdx G ℓ (n - s.val),
                wreathPowCoord G ℓ (n - s.val) (wreathSliceEquiv G ℓ n f s) p •
                  (if isConstHarmIdx G ℓ p then wreathPowBasisVec G ℓ p else 0) =
              ∑ p ∈ Finset.univ.filter (isConstHarmIdx G ℓ (m := n - s.val)),
                wreathPowCoord G ℓ (n - s.val) (wreathSliceEquiv G ℓ n f s) p •
                  wreathPowBasisVec G ℓ p := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
          rw [hsum_filt, hfilt_eq, Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
        · intro d _ hne
          split_ifs with hd
          · rw [wreathSliceEquiv_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [map_smul, Pi.smul_apply, hslice_pc d.val hd j, dite_eq_right (by
              intro heq; apply hne; apply Fin.ext
              dsimp only; exact Nat.eq_of_mul_eq_mul_left hℓ_pos (by omega)), smul_zero]
          · rw [map_zero, Pi.zero_apply]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
        · intro p _
          have hnotc : ¬ isConstHarmIdx G ℓ p := fun hhc ↦ by
            rcases (isConstHarmIdx_iff G ℓ p).mp hhc with ⟨d', _, h'⟩
            exact hdiv ⟨d', by
              have hsum : ∑ i : ZMod ℓ, p.1.1 i = ℓ * d' := by
                have hi : ∀ i : ZMod ℓ, p.1.1 i = d' := fun i ↦ (Sigma.mk.inj_iff.mp (h' i)).1
                simp [hi, ZMod.card]
              exact p.1.2.symm.trans hsum⟩
          rw [ite_eq_right hnotc, smul_zero]
        · intro d _; split_ifs with hd
          · rw [wreathSliceEquiv_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [map_smul, Pi.smul_apply, hslice_pc d.val hd j,
              dite_eq_right (fun heq ↦ hdiv ⟨d.val, by omega⟩), smul_zero]
          · rw [map_zero, Pi.zero_apply]
  have hterm_sum : (∑ d : Fin (n + 1), if hd : ℓ * d.val < n then
        ∑ j : WreathHarmIdx G ℓ d.val,
          c d.val hd j • ((by omega : (n - ℓ * d.val) + ℓ * d.val = n) ▸
            wreathPowerClass G ℓ (n - ℓ * d.val) d.val (wreathHarmCycle G ℓ d.val j))
      else 0) =
      (groupCohomologyIso T_W n P_W).inv (C_W.homologyπ n
        (∑ d : Fin (n + 1), if hd : ℓ * d.val < n then
          ∑ j : WreathHarmIdx G ℓ d.val, c d.val hd j • C_W.moduleCatCyclesMk
            ((by omega : (n - ℓ * d.val) + ℓ * d.val = n) ▸
              wreathPowerCochain ℓ (n - ℓ * d.val) d.val (wreathAdaptedVec G ℓ d.val (Sum.inl j)))
            (n + 1) (by simp) (by
              have hstep : ∀ (k : ℕ) (hk : (n - ℓ * d.val) + ℓ * d.val = k),
                  C_W.d k (k + 1)
                    (hk ▸ wreathPowerCochain ℓ (n - ℓ * d.val) d.val
                      (wreathAdaptedVec G ℓ d.val (Sum.inl j))) = 0 := by
                rintro _ rfl
                exact wreathPowerCochain_isCocycle ℓ (n - ℓ * d.val) d.val _
                  (by rw [← wreathDG_eq_comp]; exact wreathDG_adaptedVec_harm G ℓ d.val j)
              exact hstep n (by omega))
        else 0)) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs with hd
    · rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, map_smul, hterm_eq d hd j]
    · rw [map_zero, map_zero]
  symm; rw [hterm_sum]; congr 2
  apply C_W.moduleCat_iCycles_injective
  have hiC : C_W.iCycles n (C_W.moduleCatCyclesMk fC (n + 1) (by simp) hfC_coc') = fC :=
    C_W.iCycles_moduleCatCyclesMk (n := n) fC (n + 1) (by simp) hfC_coc'
  rw [hiC, ← hsum_cyc, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs with hd
  · rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul]; congr 1
      exact C_W.iCycles_moduleCatCyclesMk (n := n) _ (n + 1) (by simp) _
  · exact map_zero _

/-- **Spanning of `ker(res_B^W)` by Wreath Power Classes**:
Every class `α ∈ H^n(G ≀ C_ℓ; ZMod ℓ)` with `res_B^W(α) = 0` is a `ZMod ℓ`-linear combination of
`wreathPowerClass G ℓ (n - ℓ * d) d (wreathHarmCycle G ℓ d j)` over `d` with `ℓ * d < n` and
`j : WreathHarmIdx G ℓ d`. -/
theorem ker_res_base_eq_sum_wreathPower (n : ℕ)
    (α : groupCohomology (Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ)) n)
    (hB : groupCohomology.map (wreathBaseIncl G ℓ)
      (𝟙 (Rep.trivial (ZMod ℓ) (ZMod ℓ → G) (ZMod ℓ))) n α = 0) :
    ∃ c : ∀ (d : ℕ), ℓ * d < n → WreathHarmIdx G ℓ d → ZMod ℓ,
      α = ∑ d : Fin (n + 1), if hd : ℓ * d.val < n then
        ∑ j : WreathHarmIdx G ℓ d.val,
          c d.val hd j • ((by omega : (n - ℓ * d.val) + ℓ * d.val = n) ▸
            wreathPowerClass G ℓ (n - ℓ * d.val) d.val (wreathHarmCycle G ℓ d.val j))
      else 0 := by
  classical
  let T_W := Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ)
  let T_B := Rep.trivial (ZMod ℓ) (ZMod ℓ → G) (ZMod ℓ)
  let P_W := wreathResolution (ZMod ℓ) G ℓ
  let P_B := normBarPowResolution (ZMod ℓ) G ℓ
  let C_W := P_W.complex.linearYonedaObj (ZMod ℓ) T_W
  let C_B := P_B.complex.linearYonedaObj (ZMod ℓ) T_B
  obtain ⟨z, hz⟩ := C_W.moduleCat_homologyπ_surjective n ((groupCohomologyIso T_W n P_W).hom α)
  have hα : α = (groupCohomologyIso T_W n P_W).inv (C_W.homologyπ n z) := by
    rw [hz, Iso.hom_inv_id_apply]
  let f : WreathCW G ℓ n := C_W.iCycles n z
  have hf_coc : wreathDW G ℓ n f = 0 := by
    rw [wreathDW_eq_d]; exact C_W.moduleCat_d_iCycles_apply n (n + 1) z
  -- Slicewise 3-way split `f = fA + fF + fC`:
  let fA : WreathCW G ℓ n := (wreathSliceEquiv G ℓ n).symm fun s ↦
    wreathProjPred G ℓ (n - s.val) (isAcyclicIdx G ℓ) (wreathSliceEquiv G ℓ n f s)
  let fF : WreathCW G ℓ n := (wreathSliceEquiv G ℓ n).symm fun s ↦
    wreathProjPred G ℓ (n - s.val) (isFreeHarmIdx G ℓ) (wreathSliceEquiv G ℓ n f s)
  let fC : WreathCW G ℓ n := (wreathSliceEquiv G ℓ n).symm fun s ↦
    wreathProjPred G ℓ (n - s.val) (isConstHarmIdx G ℓ) (wreathSliceEquiv G ℓ n f s)
  have hsplit3 : ∀ (m : ℕ) (x : WreathCB G ℓ m),
      wreathProjPred G ℓ m (isAcyclicIdx G ℓ) x +
      wreathProjPred G ℓ m (isFreeHarmIdx G ℓ) x +
      wreathProjPred G ℓ m (isConstHarmIdx G ℓ) x = x := fun m ↦ by
    have h : wreathProjPred G ℓ m (isAcyclicIdx G ℓ) +
        wreathProjPred G ℓ m (isFreeHarmIdx G ℓ) +
        wreathProjPred G ℓ m (isConstHarmIdx G ℓ) = LinearMap.id :=
      (wreathPowBasis G ℓ m).ext fun p ↦ by
        simp only [LinearMap.add_apply, LinearMap.id_apply, wreathPowBasis_apply,
          wreathProjPred_powBasisVec]
        by_cases ha : isAllHarmIdx G ℓ p
        · have hnotA : ¬ isAcyclicIdx G ℓ p := (isAcyclicIdx_iff G ℓ p).not.mpr (not_not.mpr ha)
          by_cases hc : isConstHarmIdx G ℓ p
          · rw [ite_eq_right hnotA,
              ite_eq_right (fun hf ↦ ((isFreeHarmIdx_iff G ℓ p).mp hf).2 hc), ite_eq_left hc]
            simp
          · rw [ite_eq_right hnotA, ite_eq_left ((isFreeHarmIdx_iff G ℓ p).mpr ⟨ha, hc⟩),
              ite_eq_right hc]; simp
        · have hnotc : ¬ isConstHarmIdx G ℓ p := fun hc ↦
            ha ((isAllHarmIdx_iff G ℓ p).mpr fun i ↦ by
            rcases (isConstHarmIdx_iff G ℓ p).mp hc with ⟨d, j, h⟩
            cases Sigma.mk.inj_iff.mp (h i) with
            | intro hd hj => subst hd; exact ⟨j, eq_of_heq hj⟩)
          rw [ite_eq_left ((isAcyclicIdx_iff G ℓ p).mpr ha),
            ite_eq_right (fun hf ↦ ha ((isFreeHarmIdx_iff G ℓ p).mp hf).1),
            ite_eq_right hnotc]; simp
    exact LinearMap.congr_fun h
  have hf_sum : fA + fF + fC = f := by
    apply (wreathSliceEquiv G ℓ n).injective; funext s
    simp only [map_add, Pi.add_apply, fA, fF, fC, LinearEquiv.apply_symm_apply]
    exact hsplit3 (n - s.val) (wreathSliceEquiv G ℓ n f s)
  have hcastProj : ∀ (a b : ℕ) (h : a = b) (P : ∀ k, WreathPowIdx G ℓ k → Prop)
      [∀ k, DecidablePred (P k)] (x : WreathCB G ℓ a),
      wreathProjPred G ℓ b (P b) (castWreathCB G ℓ h x) =
        castWreathCB G ℓ h (wreathProjPred G ℓ a (P a) x) := by
    rintro _ _ rfl _ _ _; simp [castWreathCB_rfl]
  -- Check `wreathDW fA = 0`, `wreathDW fF = 0`, `wreathDW fC = 0`:
  have hfA_coc : wreathDW G ℓ n fA = 0 := by
    apply (wreathSliceEquiv G ℓ (n + 1)).injective; funext s
    rw [map_zero, Pi.zero_apply, wreathSliceEquiv_dW]
    have h0 := congrArg (wreathProjPred G ℓ (n + 1 - s.val) (isAcyclicIdx G ℓ))
      (congrFun (congrArg (wreathSliceEquiv G ℓ (n + 1)) hf_coc) s)
    rw [map_zero, Pi.zero_apply, map_zero, wreathSliceEquiv_dW, map_add] at h0
    refine Eq.trans ?_ h0; congr 1
    · by_cases hs : 0 < s.val
      · rw [dite_eq_left hs, dite_eq_left hs,
          hcastProj _ _ _ (fun k ↦ isAcyclicIdx G ℓ (m := k)),
          wreathProjPred_comm_cycOp G ℓ _ _ (isAcyclicIdx G ℓ) (wreathShiftIdx_acyclic G ℓ)]
        simp [fA]
      · rw [dite_eq_right hs, dite_eq_right hs, map_zero]
    · by_cases hsn : s.val ≤ n
      · rw [dite_eq_left hsn, dite_eq_left hsn, map_zsmul,
          hcastProj _ _ _ (fun k ↦ isAcyclicIdx G ℓ (m := k)),
          wreathProjAcyclic_comm_dB]
        simp [fA]
      · rw [dite_eq_right hsn, dite_eq_right hsn, map_zero]
  have hfF_coc : wreathDW G ℓ n fF = 0 := by
    apply (wreathSliceEquiv G ℓ (n + 1)).injective; funext s
    rw [map_zero, Pi.zero_apply, wreathSliceEquiv_dW]
    have h0 := congrArg (wreathProjPred G ℓ (n + 1 - s.val) (isFreeHarmIdx G ℓ))
      (congrFun (congrArg (wreathSliceEquiv G ℓ (n + 1)) hf_coc) s)
    rw [map_zero, Pi.zero_apply, map_zero, wreathSliceEquiv_dW, map_add] at h0
    refine Eq.trans ?_ h0; congr 1
    · by_cases hs : 0 < s.val
      · rw [dite_eq_left hs, dite_eq_left hs,
          hcastProj _ _ _ (fun k ↦ isFreeHarmIdx G ℓ (m := k)),
          wreathProjPred_comm_cycOp G ℓ _ _ (isFreeHarmIdx G ℓ) (wreathShiftIdx_free G ℓ)]
        simp [fF]
      · rw [dite_eq_right hs, dite_eq_right hs, map_zero]
    · by_cases hsn : s.val ≤ n
      · rw [dite_eq_left hsn, dite_eq_left hsn, map_zsmul,
          hcastProj _ _ _ (fun k ↦ isFreeHarmIdx G ℓ (m := k)),
          wreathProjFree_dB_eq_zero, map_zero, smul_zero]
        have hd0 : wreathDB G ℓ (n - s.val) (wreathSliceEquiv G ℓ n fF ⟨s.val, by omega⟩) = 0 := by
          simp only [fF, LinearEquiv.apply_symm_apply]
          have h : (wreathDB G ℓ (n - s.val)).comp
              (wreathProjPred G ℓ (n - s.val) (isFreeHarmIdx G ℓ)) = 0 :=
            (wreathPowBasis G ℓ (n - s.val)).ext fun p ↦ by
              simp only [LinearMap.comp_apply, LinearMap.zero_apply, wreathPowBasis_apply,
                wreathProjPred_powBasisVec]
              split_ifs with hf
              · exact wreathDB_powBasisVec_of_allHarm G ℓ p ((isFreeHarmIdx_iff G ℓ p).mp hf).1
              · exact map_zero _
          exact LinearMap.congr_fun h _
        rw [hd0, map_zero, smul_zero]
      · rw [dite_eq_right hsn, dite_eq_right hsn, map_zero]
  have hfC_coc : wreathDW G ℓ n fC = 0 := by
    have h : fC = f - fA - fF := by rw [← hf_sum]; abel
    rw [h, map_sub, map_sub, hf_coc, hfA_coc, hfF_coc, sub_zero, sub_zero]
  -- Extract `(fF)_0 = 0` and `(fC)_0 = 0` from `hB : res_B^W(α) = 0`:
  let φB := trivialResId ℓ (wreathBaseIncl G ℓ)
  have hπ0_B : C_B.homologyπ n (HomologicalComplex.cyclesMap
      ((wreathBaseIncl G ℓ).linearYonedaObjMap φB (wreathBaseInclChainMap (ZMod ℓ) G ℓ)) n z) =
      0 := by
    have hnat := ConcreteCategory.congr_hom
      ((wreathBaseIncl G ℓ).groupCohomologyIso_inv_naturality φB P_B P_W
        (wreathBaseInclChainMap (ZMod ℓ) G ℓ) (wreathBaseInclChainMap_aug (ZMod ℓ) G ℓ) n)
      (C_W.homologyπ n z)
    have h1 : (groupCohomologyIso T_B n P_B).inv
        (HomologicalComplex.homologyMap
          ((wreathBaseIncl G ℓ).linearYonedaObjMap φB (wreathBaseInclChainMap (ZMod ℓ) G ℓ)) n
          (C_W.homologyπ n z)) = 0 := by
      have h' := hnat.symm
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h'
      rw [← h', ← hα]; exact hB
    have hπ := ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality
        ((wreathBaseIncl G ℓ).linearYonedaObjMap φB (wreathBaseInclChainMap (ZMod ℓ) G ℓ)) n) z
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hπ
    have hinj : Function.Injective (groupCohomologyIso T_B n P_B).inv := fun x y h ↦ by
      simpa using congrArg (groupCohomologyIso T_B n P_B).hom h
    apply hinj; rw [map_zero, ← hπ]; exact h1
  have hci_B : C_B.iCycles n (HomologicalComplex.cyclesMap
      ((wreathBaseIncl G ℓ).linearYonedaObjMap φB (wreathBaseInclChainMap (ZMod ℓ) G ℓ)) n z) =
      wreathSliceEquiv G ℓ n f 0 := by
    have h := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i
        ((wreathBaseIncl G ℓ).linearYonedaObjMap φB (wreathBaseInclChainMap (ZMod ℓ) G ℓ)) n) z
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
    rw [h]
    change (((wreathBaseIncl G ℓ).linearYonedaObjMap φB
      (wreathBaseInclChainMap (ZMod ℓ) G ℓ)).f n f) = _
    rw [MonoidHom.linearYonedaObjMap_f_apply]
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      Finsupp.lhom_ext' fun (x : ((NormBar (ZMod ℓ) G).pow ℓ).B (n - (0 : Fin (n + 1)).val)) ↦
        LinearMap.ext_ring ?_
    change ((wreathBaseInclChainMap (ZMod ℓ) G ℓ).f n ≫
        (Rep.resFunctor (wreathBaseIncl G ℓ)).map f ≫ φB).hom (Finsupp.single x (1 : ZMod ℓ)) =
      (wreathSliceEquiv G ℓ n f 0).hom (Finsupp.single x (1 : ZMod ℓ))
    rw [wreathSliceEquiv_apply_single G ℓ n f 0 x]
    have hlin : (Finsupp.linearCombination (ZMod ℓ)
        (fun y : ((NormBar (ZMod ℓ) G).pow ℓ).B (n - (0 : Fin (n + 1)).val) ↦
          (Finsupp.single (⟨0, (1, y)⟩ : CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ n)
            (1 : ZMod ℓ)))) (Finsupp.single x (1 : ZMod ℓ)) =
        Finsupp.single (⟨0, (1, x)⟩ : CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ n) 1 := by
      rw [Finsupp.linearCombination_single, one_smul]
    exact congrArg f.hom hlin
  have hres0_cob : ∀ (m : ℕ) (hm : n = m + 1),
      ∃ v : WreathCB G ℓ m,
        wreathDB G ℓ m v = hm ▸ wreathSliceEquiv G ℓ n f 0 := by
    intro m hm; subst hm
    obtain ⟨v, hv⟩ := (C_B.moduleCat_homologyπ_eq_zero_iff (n := m + 1) (m := m)
      (by simp) _).mp hπ0_B
    exact ⟨v, (wreathDB_eq_d G ℓ m v).trans
      ((C_B.moduleCat_iCycles_toCycles_apply (n := m + 1) m v).symm.trans
        ((congrArg (C_B.iCycles (m + 1)) hv).trans hci_B))⟩
  have hres0_zero : ∀ (_h0 : n = 0), wreathSliceEquiv G ℓ n f 0 = 0 := by
    intro hn0; subst hn0
    have hz0 := C_B.moduleCat_eq_zero_of_homologyπ_eq_zero (by simp) _ hπ0_B
    rw [← hci_B, hz0, map_zero]; rfl
  have hfF0 : wreathSliceEquiv G ℓ n fF 0 = 0 := by
    simp only [fF, LinearEquiv.apply_symm_apply]
    cases n with
    | zero => rw [hres0_zero rfl, map_zero]
    | succ m =>
      obtain ⟨v, hv⟩ := hres0_cob m rfl
      have hv' : wreathDB G ℓ m v = wreathSliceEquiv G ℓ (m + 1) f 0 := hv
      change wreathProjPred G ℓ (m + 1) (isFreeHarmIdx G ℓ) (wreathSliceEquiv G ℓ (m + 1) f 0) = 0
      rw [← hv']; exact wreathProjFree_dB_eq_zero G ℓ m v
  have hfC0 : wreathSliceEquiv G ℓ n fC 0 = 0 := by
    simp only [fC, LinearEquiv.apply_symm_apply]
    cases n with
    | zero => rw [hres0_zero rfl, map_zero]
    | succ m =>
      obtain ⟨v, hv⟩ := hres0_cob m rfl
      have hv' : wreathDB G ℓ m v = wreathSliceEquiv G ℓ (m + 1) f 0 := hv
      change wreathProjPred G ℓ (m + 1) (isConstHarmIdx G ℓ) (wreathSliceEquiv G ℓ (m + 1) f 0) = 0
      rw [← hv']; exact wreathProjConst_dB_eq_zero G ℓ m v
  -- `fA` and `fF` both have zero cohomology class in `H^n(W)`!
  have hfA_proj : ∀ s : Fin (n + 1),
      wreathProjPred G ℓ (n - s.val) (isAcyclicIdx G ℓ) (wreathSliceEquiv G ℓ n fA s) =
        wreathSliceEquiv G ℓ n fA s := fun s ↦ by
    simp only [fA, LinearEquiv.apply_symm_apply]
    have h : (wreathProjPred G ℓ (n - s.val) (isAcyclicIdx G ℓ)).comp
        (wreathProjPred G ℓ (n - s.val) (isAcyclicIdx G ℓ)) =
        wreathProjPred G ℓ (n - s.val) (isAcyclicIdx G ℓ) :=
      (wreathPowBasis G ℓ (n - s.val)).ext fun p ↦ by
        simp only [LinearMap.comp_apply, wreathPowBasis_apply, wreathProjPred_powBasisVec]
        split_ifs with ha
        · rw [wreathProjPred_powBasisVec, ite_eq_left ha]
        · rw [map_zero]
    exact LinearMap.congr_fun h _
  have hfF_proj : ∀ s : Fin (n + 1),
      wreathProjPred G ℓ (n - s.val) (isFreeHarmIdx G ℓ) (wreathSliceEquiv G ℓ n fF s) =
        wreathSliceEquiv G ℓ n fF s := fun s ↦ by
    simp only [fF, LinearEquiv.apply_symm_apply]
    have h : (wreathProjPred G ℓ (n - s.val) (isFreeHarmIdx G ℓ)).comp
        (wreathProjPred G ℓ (n - s.val) (isFreeHarmIdx G ℓ)) =
        wreathProjPred G ℓ (n - s.val) (isFreeHarmIdx G ℓ) :=
      (wreathPowBasis G ℓ (n - s.val)).ext fun p ↦ by
        simp only [LinearMap.comp_apply, wreathPowBasis_apply, wreathProjPred_powBasisVec]
        split_ifs with hf
        · rw [wreathProjPred_powBasisVec, ite_eq_left hf]
        · rw [map_zero]
    exact LinearMap.congr_fun h _
  have hfF_exact := free_cocycle_exact G ℓ n fF hfF_proj hfF_coc hfF0
  -- Deduce `α = [fC]` in `H^n(W; ZMod ℓ)`!
  have hfC_coc' : C_W.d n (n + 1) fC = 0 := by rw [← wreathDW_eq_d]; exact hfC_coc
  have hα_fC : α = (groupCohomologyIso T_W n P_W).inv
      (C_W.homologyπ n (C_W.moduleCatCyclesMk fC (n + 1) (by simp) hfC_coc')) := by
    rw [hα]; congr 1
    have hdiff_eq :
        C_W.iCycles n (z - C_W.moduleCatCyclesMk fC (n + 1) (by simp) hfC_coc') = fA + fF := by
      have hi : C_W.iCycles n (C_W.moduleCatCyclesMk fC (n + 1) (by simp) hfC_coc') = fC :=
        C_W.iCycles_moduleCatCyclesMk (n := n) fC (n + 1) (by simp) hfC_coc'
      rw [map_sub, hi]; change f - fC = fA + fF; rw [← hf_sum]; abel
    have hπ_sub :
        C_W.homologyπ n (z - C_W.moduleCatCyclesMk fC (n + 1) (by simp) hfC_coc') = 0 := by
      have hfA_ex := acyclic_cocycle_exact G ℓ n fA hfA_proj hfA_coc
      cases n with
      | zero =>
        have hz0 : z - C_W.moduleCatCyclesMk fC (0 + 1) (by simp) hfC_coc' = 0 :=
          C_W.moduleCat_iCycles_injective 0
            (by rw [map_zero, hdiff_eq, hfA_ex, hfF_exact, add_zero]; rfl)
        rw [hz0, map_zero]
      | succ m =>
        rw [C_W.moduleCat_homologyπ_eq_zero_iff (n := m + 1) (m := m) (by simp)]
        rcases hfA_ex with ⟨uA, huA⟩
        rcases hfF_exact with ⟨uF, huF⟩
        refine ⟨uA + uF, C_W.moduleCat_iCycles_injective (m + 1) ?_⟩
        rw [C_W.moduleCat_iCycles_toCycles_apply (n := m + 1) m (uA + uF)]
        exact (wreathDW_eq_d G ℓ m (uA + uF)).symm.trans
          (by rw [map_add, huA, huF, hdiff_eq])
    rw [map_sub, sub_eq_zero] at hπ_sub; exact hπ_sub
  rw [hα_fC]
  exact constHarm_eq_sum_wreathPower G ℓ n f fC
    (fun s ↦ by simp only [fC, LinearEquiv.apply_symm_apply]) hfC0 hfC_coc'

end KerResBaseSpan

end PaperLib.Algebra.KTheory.QuillenFiniteField
