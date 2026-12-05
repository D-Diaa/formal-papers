/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlWreathMap
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.ChangeOfGroups

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Homology.ShortComplex.Homology
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Homology.LinearYoneda

/-!
# Wreath Power Cocycles and Exact Slice Evaluation on `P_D`

Building on `GlWreathMap`, this module constructs the wreath power cocycles `P_s(v)` and the exact
slice projection `diagCohomProj` on `H^*(G × C_ℓ; ZMod ℓ)`:

1. **Wreath Power Cocycles (`wreathPowerCochain`, `wreathPowerClass`)**:
   For every prime `ℓ` and normalized bar cocycle `v` of degree `d`, constructs the explicit
   `W`-equivariant cocycle `P_s(v)` of degree `s + ℓ * d`, proves `res_B^W(P_s(v)) = 0` for
   `1 ≤ s`, and proves exact naturality under `(f ≀ id)^*`.
2. **Exact Slice Projection & Top-Slice Evaluation (`diagCohomProj`)**:
   Uses the vanishing of horizontal differentials on `C_ℓ`-invariant mod-`ℓ` cochains of `P_D` to
   define `diagCohomProj n t : H^n(G × C_ℓ; ZMod ℓ) →ₗ H^{n - t}(G; ZMod ℓ)`, proves
   `diagCohomProj (s + ℓ * d) t (res_D^W(P_s(v))) = 0` for `t > s + (ℓ - 1) * d`, and evaluates
   the top slice `t = s + (ℓ - 1) * d` as `steenrodConst ℓ d • [v]`.

## References

* K. S. Brown, *Cohomology of Groups*, Grad. Texts in Math. **87**, Springer, 1982, Ch. V.
* M. Nakaoka, *Homology of the infinite symmetric group*, Ann. of Math. (2) **73** (1961),
  229–257.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Math. Studies **50**,
  Princeton Univ. Press, 1962, Ch. VII.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex
open scoped BigOperators
namespace PaperLib.Algebra.KTheory.QuillenFiniteField
/-! ### 1. Wreath Power Cocycles `P_s(v)` Over `ZMod ℓ` -/
section WreathPowerCocycles
/-- For every prime `ℓ`, cyclic shift `q : CyclicGrp ℓ`, and constant degree `d : ℕ`, the Koszul
sign `koszulSign (cyclicShiftPerm q) (fun _ ↦ d)` equals `1` in `ZMod ℓ`. -/
theorem koszulSign_cyclicShiftPerm_const_zmod (ℓ : ℕ) [Fact ℓ.Prime] (q : CyclicGrp ℓ) (d : ℕ) :
    ((koszulSign (cyclicShiftPerm q) (fun _ ↦ d) : ℤ) : ZMod ℓ) = 1 := by
  have hp : ℓ.Prime := Fact.out
  rcases eq_or_ne ℓ 2 with rfl | hne2
  · simp_rw [koszulSign_eq]
    have hneg1 : (-1 : ZMod 2) = 1 := rfl
    rw [Int.cast_pow, Int.cast_neg, Int.cast_one, hneg1, one_pow]
  · have hodd : Odd ℓ := hp.odd_of_ne_two hne2
    set a := (Multiplicative.toAdd q).val
    have ha_lt : a < ℓ := ZMod.val_lt _
    have hinv_iff : ∀ i j : ZMod ℓ,
        (i.val < j.val ∧ (cyclicShiftPerm q j).val < (cyclicShiftPerm q i).val) ↔
        (i.val < ℓ - a ∧ ℓ - a ≤ j.val) := fun i j ↦ by
      have hi : i.val < ℓ := ZMod.val_lt i
      have hj : j.val < ℓ := ZMod.val_lt j
      have hsi : (cyclicShiftPerm q i).val = (a + i.val) % ℓ := by
        change ((Multiplicative.toAdd q) + i).val = _; exact ZMod.val_add _ _
      have hsj : (cyclicShiftPerm q j).val = (a + j.val) % ℓ := by
        change ((Multiplicative.toAdd q) + j).val = _; exact ZMod.val_add _ _
      rw [hsi, hsj]
      have hmod : ∀ u : ℕ, u < ℓ → (a + u) % ℓ = if a + u < ℓ then a + u else a + u - ℓ :=
        fun u hu ↦ by
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod i.val hi, hmod j.val hj]
      split_ifs <;> omega
    have hcount : koszulInvCount (cyclicShiftPerm q) (fun _ ↦ d) =
        (ℓ - a) * a * (d * d) := by
      simp_rw [koszulInvCount_eq]
      have hrew : ∀ i j : ZMod ℓ,
          (if i.val < j.val ∧ (cyclicShiftPerm q j).val < (cyclicShiftPerm q i).val then
            d * d else 0) =
          (if i.val < ℓ - a then 1 else 0) * (if ℓ - a ≤ j.val then 1 else 0) * (d * d) :=
        fun i j ↦ by
          rw [if_congr (hinv_iff i j) rfl rfl]
          by_cases h1 : i.val < ℓ - a <;> by_cases h2 : ℓ - a ≤ j.val <;> simp [h1, h2]
      simp_rw [hrew, ← Finset.sum_mul, ← Finset.mul_sum]
      have hS1 : (∑ i : ZMod ℓ, if i.val < ℓ - a then 1 else 0) = ℓ - a := by
        rw [← Finset.card_filter]
        have hbij : (Finset.univ.filter fun i : ZMod ℓ ↦ i.val < ℓ - a).card =
            (Finset.range (ℓ - a)).card := by
          refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro i₁ _ i₂ _ h; exact ZMod.val_injective ℓ h
          · intro m hm
            have hm' : m < ℓ - a := Finset.mem_range.mp hm
            refine ⟨(m : ZMod ℓ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [ZMod.val_natCast_of_lt (by omega)]; exact hm'
            · exact ZMod.val_natCast_of_lt (by omega)
        rw [hbij, Finset.card_range]
      have hS2 : (∑ j : ZMod ℓ, if ℓ - a ≤ j.val then 1 else 0) = a := by
        rw [← Finset.card_filter]
        have hbij : (Finset.univ.filter fun j : ZMod ℓ ↦ ℓ - a ≤ j.val).card =
            (Finset.Ico (ℓ - a) ℓ).card := by
          refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
          · intro j hj
            exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, ZMod.val_lt j⟩
          · intro j₁ _ j₂ _ h; exact ZMod.val_injective ℓ h
          · intro m hm
            have hm' := Finset.mem_Ico.mp hm
            refine ⟨(m : ZMod ℓ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [ZMod.val_natCast_of_lt hm'.2]; exact hm'.1
            · exact ZMod.val_natCast_of_lt hm'.2
        rw [hbij, Nat.card_Ico]; omega
      rw [hS2, ← Finset.sum_mul, hS1]
    have heven : Even (koszulInvCount (cyclicShiftPerm q) (fun _ ↦ d)) := by
      rw [hcount]
      rcases Nat.even_or_odd a with ha_ev | ha_od
      · exact (ha_ev.mul_left _).mul_right _
      · have hsub_ev : Even (ℓ - a) := by
          rcases hodd with ⟨m, hm⟩; rcases ha_od with ⟨t, ht⟩
          exact ⟨m - t, by omega⟩
        exact (hsub_ev.mul_right _).mul_right _
    simp_rw [koszulSign_eq]
    rw [heven.neg_one_pow, Int.cast_one]

/-- Coefficient formula for the wreath power cochain `P_s(v)` on basis elements of
`(P_W)_{s+ℓd}`. -/
@[expose] def wreathPowerVal {G : Type} (ℓ : ℕ) [NeZero ℓ] (s d : ℕ)
    (fv : NonDegTuple G d → ZMod ℓ)
    (b : CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ (s + ℓ * d)) : ZMod ℓ :=
  if h : b.1.val = s ∧ ∀ i : ZMod ℓ, (b.2.2.val i).1 = d then
    ∏ i : ZMod ℓ, fv ((h.2 i) ▸ (b.2.2.val i).2)
  else 0

theorem wreathPowerVal_eq {G : Type} (ℓ : ℕ) [NeZero ℓ] (s d : ℕ)
    (fv : NonDegTuple G d → ZMod ℓ)
    (b : CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ (s + ℓ * d)) :
    wreathPowerVal ℓ s d fv b =
      if h : b.1.val = s ∧ ∀ i : ZMod ℓ, (b.2.2.val i).1 = d then
        ∏ i : ZMod ℓ, fv ((h.2 i) ▸ (b.2.2.val i).2)
      else 0 := rfl

/-- Explicit `W`-equivariant cochain `P_s(v) ∈ Hom_W((P_W)_{s + ℓ d}, ZMod ℓ)` attached to a
`G`-equivariant cochain `v : (P_G)_d ⟶ ZMod ℓ`. -/
@[expose] def wreathPowerCochain {G : Type} [Group G] (ℓ : ℕ) [Fact ℓ.Prime] (s d : ℕ)
    (v : (normBarResolution (ZMod ℓ) G).complex.X d ⟶ Rep.trivial (ZMod ℓ) G (ZMod ℓ)) :
    (wreathResolution (ZMod ℓ) G ℓ).complex.X (s + ℓ * d) ⟶
      Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ) :=
  let fv : NonDegTuple G d → ZMod ℓ := fun x ↦ v.hom (Finsupp.single x (1 : ZMod ℓ))
  Rep.ofHom
    ⟨Finsupp.linearCombination (ZMod ℓ) (wreathPowerVal ℓ s d fv), fun w ↦ by
      refine Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
      rcases b with ⟨a, q', y⟩
      change Finsupp.linearCombination (ZMod ℓ) (wreathPowerVal ℓ s d fv)
          (wreathRep (ZMod ℓ) G ℓ (s + ℓ * d) w (Finsupp.single ⟨a, (q', y)⟩ 1)) =
        Finsupp.linearCombination (ZMod ℓ) (wreathPowerVal ℓ s d fv)
          (Finsupp.single ⟨a, (q', y)⟩ 1)
      rw [wreathRep_single, one_smul, map_zsmul, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, one_smul, one_smul]
      unfold wreathPowerVal
      have hiff : (a.val = s ∧ ∀ i : ZMod ℓ,
            (((y.shift (cyclicShiftPerm w.right)).mulBase w.left).val i).1 = d) ↔
          (a.val = s ∧ ∀ i : ZMod ℓ, (y.val i).1 = d) := by
        constructor
        · rintro ⟨ha, h⟩
          refine ⟨ha, fun i ↦ ?_⟩
          have h1 := h (cyclicShiftPerm w.right i)
          rw [PowCell.mulBase_val, PowCell.shift_val, Equiv.Perm.inv_def,
            Equiv.symm_apply_apply] at h1
          exact h1
        · rintro ⟨ha, h⟩
          exact ⟨ha, fun i ↦ h ((cyclicShiftPerm w.right).symm i)⟩
      by_cases h : a.val = s ∧ ∀ i : ZMod ℓ, (y.val i).1 = d
      · rw [dite_eq_left (hiff.mpr h), dite_eq_left h]
        have hdeg : y.deg = fun _ ↦ d := funext h.2
        rw [hdeg, ← Int.cast_smul_eq_zsmul (ZMod ℓ),
          koszulSign_cyclicShiftPerm_const_zmod ℓ w.right d, one_smul]
        have hinv : ∀ (g : G) (x : NonDegTuple G d), fv (x.mulLeft g) = fv x := fun g x ↦ by
          have hcomm := Rep.hom_comm_apply v g (Finsupp.single x (1 : ZMod ℓ))
          have hact : ((normBarResolution (ZMod ℓ) G).complex.X d).ρ g
              (Finsupp.single x (1 : ZMod ℓ)) = Finsupp.single (x.mulLeft g) (1 : ZMod ℓ) := by
            change (normBarMulLeftHom (ZMod ℓ) G g).toLin d (Finsupp.single x 1) = _
            rw [BasisHom.toLin_single, one_smul]; rfl
          rw [hact] at hcomm
          exact hcomm
        have hstep : ∀ i : ZMod ℓ,
            fv (((hiff.mpr h).2 i) ▸
              (((y.shift (cyclicShiftPerm w.right)).mulBase w.left).val i).2) =
            fv ((h.2 ((cyclicShiftPerm w.right).symm i)) ▸
              (y.val ((cyclicShiftPerm w.right).symm i)).2) := fun i ↦ by
          have hcast : ∀ (m : ℕ) (hm : m = d) (x : NonDegTuple G m),
              fv (hm ▸ x.mulLeft (w.left i)) = fv (hm ▸ x) := by
            rintro _ rfl x; exact hinv (w.left i) x
          exact hcast _ _ _
        simp_rw [hstep]
        exact Equiv.prod_comp (cyclicShiftPerm w.right).symm
          (fun i ↦ fv ((h.2 i) ▸ (y.val i).2))
      · rw [dite_eq_right (mt hiff.mp h), dite_eq_right h, smul_zero]⟩

@[simp]
theorem wreathPowerCochain_single {G : Type} [Group G] (ℓ : ℕ) [Fact ℓ.Prime] (s d : ℕ)
    (v : (normBarResolution (ZMod ℓ) G).complex.X d ⟶ Rep.trivial (ZMod ℓ) G (ZMod ℓ))
    (b : CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ (s + ℓ * d)) :
    (wreathPowerCochain ℓ s d v).hom (Finsupp.single b 1) =
      wreathPowerVal ℓ s d (fun x ↦ v.hom (Finsupp.single x 1)) b := by
  change (Finsupp.linearCombination (ZMod ℓ) _) (Finsupp.single b 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- If `v` is a normalized bar cocycle (`d_N ≫ v = 0`), then `P_s(v)` is a cocycle on `P_W`. -/
theorem wreathPowerCochain_isCocycle {G : Type} [Group G] (ℓ : ℕ) [Fact ℓ.Prime] (s d : ℕ)
    (v : (normBarResolution (ZMod ℓ) G).complex.X d ⟶ Rep.trivial (ZMod ℓ) G (ZMod ℓ))
    (hv : (normBarResolution (ZMod ℓ) G).complex.d (d + 1) d ≫ v = 0) :
    (wreathResolution (ZMod ℓ) G ℓ).complex.d (s + ℓ * d + 1) (s + ℓ * d) ≫
      wreathPowerCochain ℓ s d v = 0 := by
  let fv : NonDegTuple G d → ZMod ℓ := fun x ↦ v.hom (Finsupp.single x (1 : ZMod ℓ))
  have hv_diff : ∀ x : NonDegTuple G (d + 1),
      ((NormBar (ZMod ℓ) G).diff d x).sum (fun y c ↦ c * fv y) = 0 := fun x ↦ by
    let vL : (NonDegTuple G d →₀ ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ := v.hom.toLinearMap
    have h0 := congrArg (fun φ ↦ φ.hom (Finsupp.single x (1 : ZMod ℓ))) hv
    rw [normBarResolution_d] at h0
    change vL ((NormBar (ZMod ℓ) G).diffLin d (Finsupp.single x (1 : ZMod ℓ))) = 0 at h0
    rw [BasisComplex.diffLin_single, one_smul] at h0
    have hsum : vL ((NormBar (ZMod ℓ) G).diff d x) =
        ((NormBar (ZMod ℓ) G).diff d x).sum (fun y c ↦ c * fv y) := by
      have hu : ∀ u : NonDegTuple G d →₀ ZMod ℓ,
          vL u = u.sum fun y c ↦ c * fv y := fun u ↦ by
        induction u using Finsupp.induction_linear with
        | zero => simp
        | add u₁ u₂ hu₁ hu₂ =>
          rw [map_add, hu₁, hu₂,
            Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
        | single y c =>
          rw [Finsupp.sum_single_index (zero_mul _), ← Finsupp.smul_single_one, map_smul]; rfl
      exact hu _
    rw [← hsum]; exact h0
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
  rcases b with ⟨a, q', y⟩
  rw [wreathResolution_d]
  let pL : (CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ (s + ℓ * d) →₀ ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ :=
    (wreathPowerCochain ℓ s d v).hom.toLinearMap
  have hpL_single : ∀ b, pL (Finsupp.single b 1) = wreathPowerVal ℓ s d fv b :=
    wreathPowerCochain_single ℓ s d v
  change pL ((CyclicTensorBasis ((NormBar (ZMod ℓ) G).pow ℓ) ℓ).diffLin (s + ℓ * d)
        (Finsupp.single ⟨a, (q', y)⟩ 1)) = 0
  rw [BasisComplex.diffLin_single, one_smul]
  change pL (cyclicTensorHoriz ((NormBar (ZMod ℓ) G).pow ℓ) ℓ (s + ℓ * d) ⟨a, (q', y)⟩ +
       cyclicTensorVert ((NormBar (ZMod ℓ) G).pow ℓ) ℓ (s + ℓ * d) ⟨a, (q', y)⟩) = 0
  rw [map_add]
  have hH : pL (cyclicTensorHoriz ((NormBar (ZMod ℓ) G).pow ℓ) ℓ (s + ℓ * d) ⟨a, (q', y)⟩) = 0 := by
    simp_rw [cyclicTensorHoriz_eq]
    by_cases ha : 0 < a.val
    · rw [dite_eq_left ha]
      split_ifs
      · rw [map_sub, hpL_single, hpL_single]
        unfold wreathPowerVal; dsimp only; exact sub_self _
      · rw [map_sum]
        simp_rw [hpL_single]
        have hconst : ∀ j ∈ Finset.range ℓ,
            wreathPowerVal ℓ s d fv ⟨⟨a.val - 1, by have := a.isLt; omega⟩,
              (cyclicGrpGen ℓ ^ j * q', _)⟩ =
            wreathPowerVal ℓ s d fv ⟨⟨a.val - 1, by have := a.isLt; omega⟩,
              (q', (by omega : s + ℓ * d + 1 - a.val = s + ℓ * d - (a.val - 1)) ▸ y)⟩ :=
          fun _ _ ↦ rfl
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    · rw [dite_eq_right ha, map_zero]
  have hV : pL (cyclicTensorVert ((NormBar (ZMod ℓ) G).pow ℓ) ℓ (s + ℓ * d) ⟨a, (q', y)⟩) = 0 := by
    simp_rw [cyclicTensorVert_eq]
    by_cases ht : 0 < s + ℓ * d + 1 - a.val
    · rw [dite_eq_left ht, map_zsmul]
      by_cases has : a.val = s
      · have hdeg_sum : s + ℓ * d + 1 - a.val = ℓ * d + 1 := by omega
        have hstep : ∀ (m : ℕ) (hm1 : s + ℓ * d + 1 - a.val = m + 1)
            (hm2 : m = s + ℓ * d - a.val) (_hm3 : m = ℓ * d)
            (z : PowCell (NonDegTuple G) ℓ (m + 1)),
            pL ((((NormBar (ZMod ℓ) G).pow ℓ).diff m z).sum fun y' c ↦
                Finsupp.single (⟨⟨a.val, by omega⟩, (q', hm2 ▸ y')⟩ :
                  CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ (s + ℓ * d)) c) = 0 := by
          intro m _ hm2 hm3 z
          subst hm2
          have hlin_sum : ∀ u : PowCell (NonDegTuple G) ℓ (s + ℓ * d - a.val) →₀ ZMod ℓ,
              pL (u.sum fun y' c ↦
                Finsupp.single (⟨⟨a.val, by omega⟩, (q', y')⟩ :
                  CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ (s + ℓ * d)) c) =
              u.sum fun y' c ↦ c * wreathPowerVal ℓ s d fv ⟨⟨a.val, by omega⟩, (q', y')⟩ := by
            intro u
            induction u using Finsupp.induction_linear with
            | zero => simp
            | add u₁ u₂ hu₁ hu₂ =>
              rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by simp [Finsupp.single_add]),
                map_add, hu₁, hu₂,
                Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
            | single y' c =>
              rw [Finsupp.sum_single_index (by simp), ← Finsupp.smul_single_one, map_smul,
                hpL_single, Finsupp.sum_single_index (zero_mul _)]; rfl
          rw [hlin_sum]
          change (BasisComplex.powDiff (NormBar (ZMod ℓ) G) ℓ (s + ℓ * d - a.val) z).sum _ = 0
          simp_rw [BasisComplex.powDiff_eq]
          have hfin_sum : ∀ (S : Finset (ZMod ℓ))
              (F : ZMod ℓ → PowCell (NonDegTuple G) ℓ (s + ℓ * d - a.val) →₀ ZMod ℓ),
              (∑ i ∈ S, F i).sum
                (fun y' c ↦ c * wreathPowerVal ℓ s d fv ⟨⟨a.val, by omega⟩, (q', y')⟩) =
              ∑ i ∈ S, (F i).sum
                (fun y' c ↦ c * wreathPowerVal ℓ s d fv ⟨⟨a.val, by omega⟩, (q', y')⟩) := by
            intro S F
            refine Finset.induction_on S (by simp) fun j S hj ih ↦ ?_
            rw [Finset.sum_insert hj,
              Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
              ih, Finset.sum_insert hj]
          rw [hfin_sum]
          refine Finset.sum_eq_zero fun i₀ _ ↦ ?_
          by_cases hi₀ : 0 < (z.val i₀).1
          · rw [dite_eq_left hi₀]
            have hzsmul : ∀ u : PowCell (NonDegTuple G) ℓ (s + ℓ * d - a.val) →₀ ZMod ℓ,
                (((-1 : ℤ) ^ prefixDegSum z.deg i₀) • u).sum
                  (fun y' c ↦ c * wreathPowerVal ℓ s d fv ⟨⟨a.val, by omega⟩, (q', y')⟩) =
                ((-1 : ℤ) ^ prefixDegSum z.deg i₀) •
                  u.sum fun y' c ↦ c * wreathPowerVal ℓ s d fv ⟨⟨a.val, by omega⟩, (q', y')⟩ := by
              intro u
              induction u using Finsupp.induction_linear with
              | zero => simp
              | add u₁ u₂ hu₁ hu₂ =>
                rw [smul_add,
                  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
                  hu₁, hu₂, ← smul_add,
                  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
              | single y' c =>
                rw [Finsupp.smul_single, Finsupp.sum_single_index (zero_mul _),
                  Finsupp.sum_single_index (zero_mul _), smul_mul_assoc]
            rw [hzsmul]
            suffices hz0 : (powReplace z i₀ ((NormBar (ZMod ℓ) G).diff ((z.val i₀).1 - 1)
                ((Nat.sub_add_cancel hi₀).symm ▸ (z.val i₀).2))
                (sum_update_deg_sub_one z i₀ hi₀)).sum
                (fun y' c ↦ c * wreathPowerVal ℓ s d fv ⟨⟨a.val, by omega⟩, (q', y')⟩) = 0 by
              rw [hz0, smul_zero]
            let aFin : Fin (s + ℓ * d + 1) := ⟨a.val, by omega⟩
            have hsum_upd : ∀ w : NonDegTuple G ((z.val i₀).1 - 1),
                ∑ j : ZMod ℓ, (Function.update z.val i₀ ⟨(z.val i₀).1 - 1, w⟩ j).1 =
                  s + ℓ * d - aFin.val := fun w ↦ by
              refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (sum_update_deg_sub_one z i₀ hi₀)
              by_cases hj : j = i₀ <;> simp [hj, PowCell.deg_apply]
            have hrep : ∀ u : NonDegTuple G ((z.val i₀).1 - 1) →₀ ZMod ℓ,
                (powReplace z i₀ u (sum_update_deg_sub_one z i₀ hi₀)).sum
                  (fun y' c ↦ c * wreathPowerVal ℓ s d fv ⟨aFin, (q', y')⟩) =
                u.sum fun w c ↦ c * wreathPowerVal ℓ s d fv
                  ⟨aFin, (q', z.update i₀ ⟨(z.val i₀).1 - 1, w⟩ (hsum_upd w))⟩ := by
              intro u
              simp_rw [powReplace_eq]
              induction u using Finsupp.induction_linear with
              | zero => simp
              | add u₁ u₂ hu₁ hu₂ =>
                rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by simp [Finsupp.single_add]),
                  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
                  hu₁, hu₂,
                  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
              | single w c =>
                rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (zero_mul _),
                  Finsupp.sum_single_index (zero_mul _)]
            rw [hrep]
            by_cases hcond : (z.val i₀).1 = d + 1 ∧ ∀ i : ZMod ℓ, i ≠ i₀ → (z.val i).1 = d
            · have hsub_d : (z.val i₀).1 - 1 = d := by omega
              have hval : ∀ w : NonDegTuple G ((z.val i₀).1 - 1),
                  wreathPowerVal ℓ s d fv ⟨aFin, (q', z.update i₀
                    ⟨(z.val i₀).1 - 1, w⟩ (hsum_upd w))⟩ =
                  fv (hsub_d ▸ w) * ∏ i ∈ Finset.univ.erase i₀,
                    if hne : i ≠ i₀ then fv ((hcond.2 i hne) ▸ (z.val i).2) else 1 := fun w ↦ by
                unfold wreathPowerVal
                have hall : aFin.val = s ∧ ∀ i : ZMod ℓ,
                    ((z.update i₀ ⟨(z.val i₀).1 - 1, w⟩ (hsum_upd w)).val i).1 = d := by
                  refine ⟨has, fun i ↦ ?_⟩
                  by_cases hi : i = i₀
                  · subst hi; simp [PowCell.update_val, hsub_d]
                  · simp [PowCell.update_val, hi, hcond.2 i hi]
                rw [dite_eq_left hall, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
                congr 1
                · have hu : (z.update i₀ ⟨(z.val i₀).1 - 1, w⟩ (hsum_upd w)).val i₀ =
                      ⟨(z.val i₀).1 - 1, w⟩ := Function.update_self i₀ _ z.val
                  have hc : ∀ (p₁ p₂ : (r : ℕ) × NonDegTuple G r), p₁ = p₂ →
                      ∀ (h1 : p₁.1 = d) (h2 : p₂.1 = d), fv (h1 ▸ p₁.2) = fv (h2 ▸ p₂.2) := by
                    rintro _ _ rfl _ _; rfl
                  exact hc _ _ hu _ hsub_d
                · refine Finset.prod_congr rfl fun i hi ↦ ?_
                  have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
                  rw [dite_eq_left hne]
                  have hu : (z.update i₀ ⟨(z.val i₀).1 - 1, w⟩ (hsum_upd w)).val i = z.val i :=
                    Function.update_of_ne hne _ _
                  have hc : ∀ (p₁ p₂ : (r : ℕ) × NonDegTuple G r), p₁ = p₂ →
                      ∀ (h1 : p₁.1 = d) (h2 : p₂.1 = d), fv (h1 ▸ p₁.2) = fv (h2 ▸ p₂.2) := by
                    rintro _ _ rfl _ _; rfl
                  exact hc _ _ hu _ (hcond.2 i hne)
              simp_rw [hval, ← mul_assoc]
              rw [Finsupp.sum, ← Finset.sum_mul]
              have hz_diff : (∑ w ∈ ((NormBar (ZMod ℓ) G).diff ((z.val i₀).1 - 1)
                  ((Nat.sub_add_cancel hi₀).symm ▸ (z.val i₀).2)).support,
                  ((NormBar (ZMod ℓ) G).diff ((z.val i₀).1 - 1)
                    ((Nat.sub_add_cancel hi₀).symm ▸ (z.val i₀).2)) w * fv (hsub_d ▸ w)) = 0 := by
                have hstep_d : ∀ (r : ℕ) (hr : r = d + 1) (hpos : 0 < r) (w : NonDegTuple G r),
                    ((NormBar (ZMod ℓ) G).diff (r - 1) ((Nat.sub_add_cancel hpos).symm ▸ w)).sum
                      (fun y' c ↦ c * fv ((by omega : r - 1 = d) ▸ y')) = 0 := by
                  rintro _ rfl _ w; exact hv_diff w
                exact hstep_d (z.val i₀).1 hcond.1 hi₀ (z.val i₀).2
              rw [hz_diff, zero_mul]
            · rw [Finsupp.sum]
              refine Finset.sum_eq_zero fun w _ ↦ ?_
              have hnot : ¬ (aFin.val = s ∧ ∀ i : ZMod ℓ,
                  ((z.update i₀ ⟨(z.val i₀).1 - 1, w⟩ (hsum_upd w)).val i).1 = d) := by
                rintro ⟨_, hall⟩
                apply hcond
                refine ⟨?_, fun i hi ↦ ?_⟩
                · have h0 := hall i₀
                  simp only [PowCell.update_val, Function.update_self] at h0; omega
                · have hi' := hall i
                  simpa only [PowCell.update_val, Function.update_of_ne hi] using hi'
              unfold wreathPowerVal; rw [dite_eq_right hnot, mul_zero]
          · rw [dite_eq_right hi₀, Finsupp.sum_zero_index]
        rw [hstep (s + ℓ * d + 1 - a.val - 1) (by omega) (by omega) (by omega) _, smul_zero]
      · have h0 : ∀ (m : ℕ) (hm1 : s + ℓ * d + 1 - a.val = m + 1) (hm2 : m = s + ℓ * d - a.val)
            (z : PowCell (NonDegTuple G) ℓ (m + 1)),
            pL ((((NormBar (ZMod ℓ) G).pow ℓ).diff m z).sum fun y' c ↦
              Finsupp.single (⟨⟨a.val, by omega⟩, (q', hm2 ▸ y')⟩ :
                CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ (s + ℓ * d)) c) = 0 := by
          intro m _ hm2 z
          rw [Finsupp.sum, map_sum]
          refine Finset.sum_eq_zero fun y' _ ↦ ?_
          rw [← Finsupp.smul_single_one, map_smul, hpL_single]
          unfold wreathPowerVal; rw [dite_eq_right (fun h ↦ has h.1), smul_zero]
        rw [h0 (s + ℓ * d + 1 - a.val - 1) (by omega) (by omega) _, smul_zero]
    · rw [dite_eq_right ht, map_zero]
  rw [hH, hV, add_zero]

/-- **Wreath Power Class** `P_s(v) ∈ H^{s + ℓ d}(G ≀ C_ℓ; ZMod ℓ)` associated to a normalized bar
cocycle `v` of degree `d`. -/
@[expose] def wreathPowerClass (G : Type) [Group G] (ℓ : ℕ) [Fact ℓ.Prime] (s d : ℕ)
    (v : ((normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
      (Rep.trivial (ZMod ℓ) G (ZMod ℓ))).cycles d) :
    groupCohomology (Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ)) (s + ℓ * d) :=
  let C_G := (normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
    (Rep.trivial (ZMod ℓ) G (ZMod ℓ))
  let C_W := (wreathResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ)
    (Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ))
  let fv : (normBarResolution (ZMod ℓ) G).complex.X d ⟶ Rep.trivial (ZMod ℓ) G (ZMod ℓ) :=
    C_G.iCycles d v
  have hv : (normBarResolution (ZMod ℓ) G).complex.d (d + 1) d ≫ fv = 0 := by
    have h := congrArg (fun g ↦ g v) (C_G.iCycles_d d (d + 1))
    exact h
  (groupCohomologyIso (Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ)) (s + ℓ * d)
    (wreathResolution (ZMod ℓ) G ℓ)).inv
    (C_W.homologyπ (s + ℓ * d) (C_W.cyclesMk (wreathPowerCochain ℓ s d fv) (s + ℓ * d + 1)
      (by simp) (wreathPowerCochain_isCocycle ℓ s d fv hv)))

private def wreathPowerCycle (G : Type) [Group G] (ℓ : ℕ) [Fact ℓ.Prime] (s d : ℕ)
    (v : ((normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
      (Rep.trivial (ZMod ℓ) G (ZMod ℓ))).cycles d) :
    ((wreathResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ)
      (Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ))).cycles (s + ℓ * d) :=
  let C_G := (normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
    (Rep.trivial (ZMod ℓ) G (ZMod ℓ))
  let C_W := (wreathResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ)
    (Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ))
  let fv : (normBarResolution (ZMod ℓ) G).complex.X d ⟶ Rep.trivial (ZMod ℓ) G (ZMod ℓ) :=
    C_G.iCycles d v
  have hv : (normBarResolution (ZMod ℓ) G).complex.d (d + 1) d ≫ fv = 0 :=
    congrArg (fun g ↦ g v) (C_G.iCycles_d d (d + 1))
  C_W.cyclesMk (wreathPowerCochain ℓ s d fv) (s + ℓ * d + 1) (by simp)
    (wreathPowerCochain_isCocycle ℓ s d fv hv)

theorem wreathPowerClass_eq (G : Type) [Group G] (ℓ : ℕ) [Fact ℓ.Prime] (s d : ℕ)
    (v : ((normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
      (Rep.trivial (ZMod ℓ) G (ZMod ℓ))).cycles d) :
    let C_G := (normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
      (Rep.trivial (ZMod ℓ) G (ZMod ℓ))
    let C_W := (wreathResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ)
      (Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ))
    let fv : (normBarResolution (ZMod ℓ) G).complex.X d ⟶ Rep.trivial (ZMod ℓ) G (ZMod ℓ) :=
    C_G.iCycles d v
    have hv : (normBarResolution (ZMod ℓ) G).complex.d (d + 1) d ≫ fv = 0 :=
      congrArg (fun g ↦ g v) (C_G.iCycles_d d (d + 1))
    wreathPowerClass G ℓ s d v =
      (groupCohomologyIso (Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ)) (s + ℓ * d)
        (wreathResolution (ZMod ℓ) G ℓ)).inv
        (C_W.homologyπ (s + ℓ * d) (C_W.cyclesMk (wreathPowerCochain ℓ s d fv) (s + ℓ * d + 1)
          (by simp) (wreathPowerCochain_isCocycle ℓ s d fv hv))) := rfl

/-- Canonical identity morphism `Rep.res f (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) ⟶ Rep.trivial ...`
with explicit codomain type so rewriting stays well-typed at `implicit` transparency. -/
@[expose] def trivialResId {G H : Type} [Group G] [Group H] (ℓ : ℕ) (f : G →* H) :
    Rep.res f (Rep.trivial (ZMod ℓ) H (ZMod ℓ)) ⟶ Rep.trivial (ZMod ℓ) G (ZMod ℓ) :=
  𝟙 (Rep.trivial (ZMod ℓ) G (ZMod ℓ))

/-- Chain map on normalized bar resolutions induced by a group homomorphism `f : G →* H`. -/
@[expose] def normBarMapChainMap {G H : Type} [Group G] [Group H] (ℓ : ℕ) (f : G →* H) :
    (normBarResolution (ZMod ℓ) G).complex ⟶
      (Rep.resFunctor f).mapHomologicalComplex _ |>.obj (normBarResolution (ZMod ℓ) H).complex where
  f n := Rep.ofHom ⟨(normBarMapHom (ZMod ℓ) f).toLin n, fun g ↦
    Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring <| by
      classical
      change (normBarMapHom (ZMod ℓ) f).toLin n
          ((normBarMulLeftHom (ZMod ℓ) G g).toLin n (Finsupp.single x 1)) =
        (normBarMulLeftHom (ZMod ℓ) H (f g)).toLin n
          ((normBarMapHom (ZMod ℓ) f).toLin n (Finsupp.single x 1))
      rw [BasisHom.toLin_single, BasisHom.toLin_single, one_smul, one_smul]
      change (normBarMapHom (ZMod ℓ) f).toLin n (Finsupp.single (x.mulLeft g) 1) = _
      rw [BasisHom.toLin_single, one_smul]
      change (if h : IsNonDeg (f ∘ (fun i ↦ g * x.1 i)) then
          Finsupp.single ⟨f ∘ (fun i ↦ g * x.1 i), h⟩ (1 : ZMod ℓ) else 0) =
        (normBarMulLeftHom (ZMod ℓ) H (f g)).toLin n
          (if h : IsNonDeg (f ∘ x.1) then
            Finsupp.single ⟨f ∘ x.1, h⟩ (1 : ZMod ℓ) else 0)
      have hcomp : f ∘ (fun i ↦ g * x.1 i) = fun i ↦ f g * (f ∘ x.1) i :=
        funext fun i ↦ map_mul f _ _
      have hiff : IsNonDeg (f ∘ (fun i ↦ g * x.1 i)) ↔ IsNonDeg (f ∘ x.1) := by
        rw [hcomp]
        exact ⟨fun h i heq ↦ h i (congrArg (f g * ·) heq),
          fun h i heq ↦ h i (mul_left_cancel heq)⟩
      by_cases h : IsNonDeg (f ∘ x.1)
      · rw [dite_eq_left (hiff.mpr h), dite_eq_left h, BasisHom.toLin_single, one_smul]
        congr 1; exact Subtype.ext hcomp
      · rw [dite_eq_right (mt hiff.mp h), dite_eq_right h, map_zero]⟩
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    rw [Functor.mapHomologicalComplex_obj_d, normBarResolution_d, normBarResolution_d]
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      LinearMap.ext fun z ↦ (normBarMapHom (ZMod ℓ) f).diffLin_toLin j z

/-- For every `s ≥ 1`, `P_s(v)` vanishes identically under restriction `res_B^W` to the base group
`B = ZMod ℓ → G`. -/
theorem wreathPowerClass_res_base_eq_zero_of_pos (G : Type) [Group G] (ℓ : ℕ) [Fact ℓ.Prime]
    {s : ℕ} (hs : 1 ≤ s) (d : ℕ)
    (v : ((normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
      (Rep.trivial (ZMod ℓ) G (ZMod ℓ))).cycles d) :
    groupCohomology.map (wreathBaseIncl G ℓ)
        (𝟙 (Rep.trivial (ZMod ℓ) (ZMod ℓ → G) (ZMod ℓ))) (s + ℓ * d)
        (wreathPowerClass G ℓ s d v) = 0 := by
  let T_W := Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ)
  let C_G := (normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
    (Rep.trivial (ZMod ℓ) G (ZMod ℓ))
  let C_W := (wreathResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ) T_W
  let fv : (normBarResolution (ZMod ℓ) G).complex.X d ⟶ Rep.trivial (ZMod ℓ) G (ZMod ℓ) :=
    C_G.iCycles d v
  let cycW : C_W.cycles (s + ℓ * d) := wreathPowerCycle G ℓ s d v
  let φ := trivialResId ℓ (wreathBaseIncl G ℓ)
  have hnat := ConcreteCategory.congr_hom
    ((wreathBaseIncl G ℓ).groupCohomologyIso_inv_naturality φ
      (normBarPowResolution (ZMod ℓ) G ℓ) (wreathResolution (ZMod ℓ) G ℓ)
      (wreathBaseInclChainMap (ZMod ℓ) G ℓ) (wreathBaseInclChainMap_aug (ZMod ℓ) G ℓ) (s + ℓ * d))
    (C_W.homologyπ (s + ℓ * d) cycW)
  have h1 := hnat.symm
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1
  change groupCohomology.map (wreathBaseIncl G ℓ) φ (s + ℓ * d)
      ((groupCohomologyIso (Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ)) (s + ℓ * d)
          (wreathResolution (ZMod ℓ) G ℓ)).inv
        (C_W.homologyπ (s + ℓ * d) cycW)) = 0
  refine h1.trans ?_
  have hπ := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality
      ((wreathBaseIncl G ℓ).linearYonedaObjMap φ
        (wreathBaseInclChainMap (ZMod ℓ) G ℓ)) (s + ℓ * d)) cycW
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hπ
  dsimp only [C_W, T_W]
  rw [hπ]
  suffices hz : HomologicalComplex.cyclesMap
      ((wreathBaseIncl G ℓ).linearYonedaObjMap φ
        (wreathBaseInclChainMap (ZMod ℓ) G ℓ)) (s + ℓ * d) cycW = 0 by
    rw [hz, map_zero, map_zero]
  apply HomologicalComplex.moduleCat_iCycles_injective
  have hci := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i
      ((wreathBaseIncl G ℓ).linearYonedaObjMap φ
        (wreathBaseInclChainMap (ZMod ℓ) G ℓ)) (s + ℓ * d)) cycW
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hci
  have hiW : C_W.iCycles (s + ℓ * d) cycW = wreathPowerCochain ℓ s d fv := by
    unfold cycW wreathPowerCycle; exact C_W.i_cyclesMk _ _ _ _
  rw [map_zero, hci, hiW, MonoidHom.linearYonedaObjMap_f_apply]
  change (wreathBaseInclChainMap (ZMod ℓ) G ℓ).f (s + ℓ * d) ≫
      (Rep.resFunctor (wreathBaseIncl G ℓ)).map (wreathPowerCochain ℓ s d fv) ≫ φ = 0
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
  change (wreathPowerCochain ℓ s d fv).hom ((Finsupp.linearCombination (ZMod ℓ)
      fun y : PowCell (NonDegTuple G) ℓ (s + ℓ * d) ↦
        Finsupp.single (⟨0, (1, y)⟩ : CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ (s + ℓ * d))
          (1 : ZMod ℓ)) (Finsupp.single x 1)) = 0
  rw [Finsupp.linearCombination_single, one_smul, wreathPowerCochain_single]
  unfold wreathPowerVal
  rw [dite_eq_right (fun h ↦ by
    have h1 : (0 : Fin (s + ℓ * d + 1)).val = s := h.1
    change 0 = s at h1; omega)]

/-- Naturality of `wreathPowerClass`: for every group homomorphism `f : G →* H`,
`(f ≀ id)^*(P_s(v)) = P_s(f^*(v))`. -/
theorem wreathPowerClass_naturality {G H : Type} [Group G] [Group H] (ℓ : ℕ) [Fact ℓ.Prime]
    (f : G →* H) (s d : ℕ)
    (v : ((normBarResolution (ZMod ℓ) H).complex.linearYonedaObj (ZMod ℓ)
      (Rep.trivial (ZMod ℓ) H (ZMod ℓ))).cycles d) :
    groupCohomology.map (wreathMap ℓ f)
        (𝟙 (Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ))) (s + ℓ * d)
        (wreathPowerClass H ℓ s d v) =
      wreathPowerClass G ℓ s d
        (HomologicalComplex.cyclesMap
          (f.linearYonedaObjMap (trivialResId ℓ f) (normBarMapChainMap ℓ f)) d v) := by
  classical
  let T_WH := Rep.trivial (ZMod ℓ) (CyclicWreath H ℓ) (ZMod ℓ)
  let T_WG := Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ)
  let T_G := Rep.trivial (ZMod ℓ) G (ZMod ℓ)
  let C_H := (normBarResolution (ZMod ℓ) H).complex.linearYonedaObj (ZMod ℓ)
    (Rep.trivial (ZMod ℓ) H (ZMod ℓ))
  let C_G := (normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ) T_G
  let C_WH := (wreathResolution (ZMod ℓ) H ℓ).complex.linearYonedaObj (ZMod ℓ) T_WH
  let C_WG := (wreathResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ) T_WG
  let fv : (normBarResolution (ZMod ℓ) H).complex.X d ⟶ Rep.trivial (ZMod ℓ) H (ZMod ℓ) :=
    C_H.iCycles d v
  have hv : (normBarResolution (ZMod ℓ) H).complex.d (d + 1) d ≫ fv = 0 :=
    congrArg (fun φ ↦ φ v) (C_H.iCycles_d d (d + 1))
  let cycWH : C_WH.cycles (s + ℓ * d) :=
    C_WH.cyclesMk (wreathPowerCochain ℓ s d fv) (s + ℓ * d + 1) (by simp)
      (wreathPowerCochain_isCocycle ℓ s d fv hv)
  let vG := HomologicalComplex.cyclesMap
    (f.linearYonedaObjMap (trivialResId ℓ f) (normBarMapChainMap ℓ f)) d v
  let fvG_hom : (normBarResolution (ZMod ℓ) G).complex.X d ⟶ Rep.trivial (ZMod ℓ) G (ZMod ℓ) :=
    C_G.iCycles d vG
  have hvG : (normBarResolution (ZMod ℓ) G).complex.d (d + 1) d ≫ fvG_hom = 0 :=
    congrArg (fun φ ↦ φ vG) (C_G.iCycles_d d (d + 1))
  let cycWG : C_WG.cycles (s + ℓ * d) :=
    C_WG.cyclesMk (wreathPowerCochain ℓ s d fvG_hom) (s + ℓ * d + 1) (by simp)
      (wreathPowerCochain_isCocycle ℓ s d fvG_hom hvG)
  let φ := trivialResId ℓ (wreathMap ℓ f)
  have hnat := ConcreteCategory.congr_hom
    ((wreathMap ℓ f).groupCohomologyIso_inv_naturality φ
      (wreathResolution (ZMod ℓ) G ℓ) (wreathResolution (ZMod ℓ) H ℓ)
      (wreathMapChainMap (ZMod ℓ) ℓ f) (wreathMapChainMap_aug (ZMod ℓ) ℓ f) (s + ℓ * d))
    (C_WH.homologyπ (s + ℓ * d) cycWH)
  have h1 := hnat.symm
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1
  change groupCohomology.map (wreathMap ℓ f) φ (s + ℓ * d)
      ((groupCohomologyIso (Rep.trivial (ZMod ℓ) (CyclicWreath H ℓ) (ZMod ℓ)) (s + ℓ * d)
          (wreathResolution (ZMod ℓ) H ℓ)).inv
        (C_WH.homologyπ (s + ℓ * d) cycWH)) =
      (groupCohomologyIso T_WG (s + ℓ * d) (wreathResolution (ZMod ℓ) G ℓ)).inv
        (C_WG.homologyπ (s + ℓ * d) cycWG)
  refine h1.trans ?_
  have hπ := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality
      ((wreathMap ℓ f).linearYonedaObjMap φ
        (wreathMapChainMap (ZMod ℓ) ℓ f)) (s + ℓ * d)) cycWH
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hπ
  dsimp only [C_WH, T_WH]
  rw [hπ]
  congr 2
  apply HomologicalComplex.moduleCat_iCycles_injective
  have hci := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i
      ((wreathMap ℓ f).linearYonedaObjMap φ
        (wreathMapChainMap (ZMod ℓ) ℓ f)) (s + ℓ * d)) cycWH
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hci
  have hiWH : C_WH.iCycles (s + ℓ * d) cycWH = wreathPowerCochain ℓ s d fv :=
    C_WH.i_cyclesMk _ _ _ _
  have hiWG : C_WG.iCycles (s + ℓ * d) cycWG = wreathPowerCochain ℓ s d fvG_hom :=
    C_WG.i_cyclesMk _ _ _ _
  rw [hci, hiWH, hiWG, MonoidHom.linearYonedaObjMap_f_apply]
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
  rcases b with ⟨a, q', y⟩
  let L : (CyclicTensorB ((NormBar (ZMod ℓ) H).pow ℓ) ℓ (s + ℓ * d) →₀ ZMod ℓ) →ₗ[ZMod ℓ]
      ZMod ℓ := (wreathPowerCochain ℓ s d fv).hom.toLinearMap
  have hL_single : ∀ b, L (Finsupp.single b 1) = wreathPowerVal ℓ s d
      (fun x ↦ fv.hom (Finsupp.single x 1)) b := wreathPowerCochain_single ℓ s d fv
  change L (wreathMapLin (ZMod ℓ) ℓ f (s + ℓ * d) (Finsupp.single ⟨a, (q', y)⟩ 1)) =
    (wreathPowerCochain ℓ s d fvG_hom).hom (Finsupp.single ⟨a, (q', y)⟩ 1)
  rw [wreathMapLin_single, one_smul, wreathPowerCochain_single]
  let fvH : NonDegTuple H d → ZMod ℓ := fun x ↦ fv.hom (Finsupp.single x 1)
  have hlin : ∀ u : PowCell (NonDegTuple H) ℓ (s + ℓ * d - a.val) →₀ ZMod ℓ,
      L (u.sum fun y' c ↦ Finsupp.single ⟨a, (q', y')⟩ c) =
      u.sum fun y' c ↦ c * wreathPowerVal ℓ s d fvH ⟨a, (q', y')⟩ := by
    intro u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ hu₁ hu₂ =>
      rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by simp [Finsupp.single_add]),
        map_add, hu₁, hu₂,
        Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    | single y' c =>
      rw [Finsupp.sum_single_index (by simp), ← Finsupp.smul_single_one, map_smul,
        hL_single, Finsupp.sum_single_index (zero_mul _)]; rfl
  rw [hlin]
  have hfvG_eq : fvG_hom =
      (normBarMapChainMap ℓ f).f d ≫ (Rep.resFunctor f).map fv ≫ trivialResId ℓ f := by
    have hciG := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i
        (f.linearYonedaObjMap (trivialResId ℓ f) (normBarMapChainMap ℓ f)) d) v
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hciG
    exact hciG.trans (MonoidHom.linearYonedaObjMap_f_apply _ _ _ d fv)
  have hfvG : ∀ x : NonDegTuple G d,
      fvG_hom.hom (Finsupp.single x 1) =
      if h : IsNonDeg (f ∘ x.1) then fvH ⟨f ∘ x.1, h⟩ else 0 := fun x ↦ by
    rw [hfvG_eq]
    let fvL : (NonDegTuple H d →₀ ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ := fv.hom.toLinearMap
    change fvL ((normBarMapHom (ZMod ℓ) f).toLin d (Finsupp.single x 1)) = _
    rw [BasisHom.toLin_single, one_smul]
    by_cases h : IsNonDeg (f ∘ x.1)
    · have hm : (normBarMapHom (ZMod ℓ) f).map d x = Finsupp.single ⟨f ∘ x.1, h⟩ (1 : ZMod ℓ) :=
        dite_eq_left h
      rw [dite_eq_left h, hm]; rfl
    · have hm : (normBarMapHom (ZMod ℓ) f).map d x = 0 := dite_eq_right h
      rw [dite_eq_right h, hm, map_zero]
  by_cases hall : ∀ i : ZMod ℓ, IsNonDeg (f ∘ (y.val i).2.1)
  · have hmap : ((normBarMapHom (ZMod ℓ) f).pow ℓ).map (s + ℓ * d - a.val) y =
        Finsupp.single ⟨fun i ↦ ⟨(y.val i).1, ⟨f ∘ (y.val i).2.1, hall i⟩⟩, y.sum_deg⟩ 1 := by
      have hmap_i : ∀ i : ZMod ℓ, (normBarMapHom (ZMod ℓ) f).map (y.val i).1 (y.val i).2 =
          Finsupp.single ⟨f ∘ (y.val i).2.1, hall i⟩ (1 : ZMod ℓ) := fun i ↦ dite_eq_left (hall i)
      change powTensor y.deg y.sum_deg
        (fun i ↦ (normBarMapHom (ZMod ℓ) f).map (y.val i).1 (y.val i).2) = _
      simp_rw [hmap_i]
      rw [powTensor_single, Finset.prod_const_one]
    rw [hmap, Finsupp.sum_single_index (zero_mul _), one_mul]
    unfold wreathPowerVal
    by_cases h : a.val = s ∧ ∀ i : ZMod ℓ, (y.val i).1 = d
    · rw [dite_eq_left h, dite_eq_left h]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only
      rw [hfvG]
      have hnd : IsNonDeg (f ∘ ((h.2 i) ▸ (y.val i).2 : NonDegTuple G d).1) := by
        have hstep : ∀ (m : ℕ) (hm : m = d) (x : NonDegTuple G m),
            IsNonDeg (f ∘ x.1) → IsNonDeg (f ∘ (hm ▸ x : NonDegTuple G d).1) := by
          rintro _ rfl _ hx; exact hx
        exact hstep _ (h.2 i) (y.val i).2 (hall i)
      rw [dite_eq_left hnd]
      have hstep : ∀ (m : ℕ) (hm : m = d) (x : NonDegTuple G m) (hx : IsNonDeg (f ∘ x.1))
          (hx' : IsNonDeg (f ∘ (hm ▸ x : NonDegTuple G d).1)),
          fvH (hm ▸ (⟨f ∘ x.1, hx⟩ : NonDegTuple H m)) =
            fvH ⟨f ∘ (hm ▸ x : NonDegTuple G d).1, hx'⟩ := by
        rintro _ rfl _ _ _; rfl
      exact hstep _ (h.2 i) (y.val i).2 (hall i) hnd
    · rw [dite_eq_right h, dite_eq_right h]
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hmap0 : ((normBarMapHom (ZMod ℓ) f).pow ℓ).map (s + ℓ * d - a.val) y = 0 := by
      change powTensor y.deg y.sum_deg (fun i ↦ (normBarMapHom (ZMod ℓ) f).map (y.val i).1
        (y.val i).2) = 0
      simp_rw [powTensor_eq]
      have hemp : Fintype.piFinset (fun i ↦
          ((normBarMapHom (ZMod ℓ) f).map (y.val i).1 (y.val i).2).support) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun g hg ↦ by
          have hm := (Fintype.mem_piFinset.mp hg) i₀
          have h0 : (normBarMapHom (ZMod ℓ) f).map (y.val i₀).1 (y.val i₀).2 = 0 := by
            rw [normBarMapHom_map]; simp [hi₀]
          rw [h0] at hm; exact Finset.notMem_empty _ hm
      rw [hemp, Finset.sum_empty]
    rw [hmap0, Finsupp.sum_zero_index]
    symm
    unfold wreathPowerVal
    by_cases h : a.val = s ∧ ∀ i : ZMod ℓ, (y.val i).1 = d
    · rw [dite_eq_left h]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      dsimp only
      rw [hfvG]
      have hnot : ¬ IsNonDeg (f ∘ ((h.2 i₀) ▸ (y.val i₀).2 : NonDegTuple G d).1) := by
        have hstep : ∀ (m : ℕ) (hm : m = d) (x : NonDegTuple G m),
            ¬ IsNonDeg (f ∘ x.1) → ¬ IsNonDeg (f ∘ (hm ▸ x : NonDegTuple G d).1) := by
          rintro _ rfl _ hx; exact hx
        exact hstep _ (h.2 i₀) (y.val i₀).2 hi₀
      rw [dite_eq_right hnot]
    · rw [dite_eq_right h]

end WreathPowerCocycles

/-! ### 2. Exact Slice Projection `diagCohomProj` and Top-Slice Evaluation -/

section DiagSliceProj

/-- On `P_D` over `ZMod ℓ`, every `G × C_ℓ`-equivariant cochain kills `cyclicTensorHoriz`. -/
theorem diagProd_cochain_horiz_eq_zero {G : Type} [Group G] (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (f : (diagProdResolution (ZMod ℓ) G ℓ).complex.X n ⟶
      Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ))
    (b : CyclicTensorB (NormBar (ZMod ℓ) G) ℓ (n + 1)) :
    f.hom (cyclicTensorHoriz (NormBar (ZMod ℓ) G) ℓ n b) = 0 := by
  rcases b with ⟨a, q', x⟩
  let fL : (CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n →₀ ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ := f.hom.toLinearMap
  change fL (cyclicTensorHoriz (NormBar (ZMod ℓ) G) ℓ n ⟨a, (q', x)⟩) = 0
  simp_rw [cyclicTensorHoriz_eq]
  by_cases ha : 0 < a.val
  · rw [dite_eq_left ha]
    have hshift : ∀ (u : CyclicGrp ℓ) (s : Fin (n + 1)) (y : NonDegTuple G (n - s.val)),
        fL (Finsupp.single (⟨s, (u * q', y)⟩ : CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n)
          (1 : ZMod ℓ)) =
          fL (Finsupp.single (⟨s, (q', y)⟩ : CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n)
            (1 : ZMod ℓ)) := fun u s y ↦ by
      have hc := Rep.hom_comm_apply f (1, u)
        (Finsupp.single (⟨s, (q', y)⟩ : CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n) (1 : ZMod ℓ))
      have hact : ((diagProdResolution (ZMod ℓ) G ℓ).complex.X n).ρ (1, u)
          (Finsupp.single (⟨s, (q', y)⟩ : CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n) (1 : ZMod ℓ)) =
          Finsupp.single (⟨s, (u * q', y)⟩ : CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n)
            (1 : ZMod ℓ) := by
        change diagProdRep (ZMod ℓ) G ℓ n (1, u)
            (Finsupp.single (⟨s, (q', y)⟩ : CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n) 1) = _
        rw [diagProdRep_single]
        dsimp only
        congr 1; refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl ?_))
        apply Subtype.ext; funext i; exact one_mul _
      rw [hact] at hc; exact hc
    split_ifs
    · rw [map_sub, hshift (cyclicGrpGen ℓ) ⟨a.val - 1, by have := a.isLt; omega⟩ _, sub_self]
    · rw [map_sum]
      have hconst : ∀ j ∈ Finset.range ℓ,
          fL (Finsupp.single (⟨⟨a.val - 1, by have := a.isLt; omega⟩,
              (cyclicGrpGen ℓ ^ j * q', (by omega : n + 1 - a.val = n - (a.val - 1)) ▸ x)⟩ :
            CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n) (1 : ZMod ℓ)) =
          fL (Finsupp.single (⟨⟨a.val - 1, by have := a.isLt; omega⟩,
              (q', (by omega : n + 1 - a.val = n - (a.val - 1)) ▸ x)⟩ :
            CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n) (1 : ZMod ℓ)) := fun j _ ↦
        hshift (cyclicGrpGen ℓ ^ j) ⟨a.val - 1, by have := a.isLt; omega⟩ _
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ZMod.natCast_self, zero_mul]
  · rw [dite_eq_right ha, map_zero]

/-- Cochain slice sending an `n`-cochain on `diagProdResolution` to its `(n - t)`-cochain slice on
`normBarResolution` at cyclic resolution degree `t`. -/
@[expose] def diagSliceFun (G : Type) [Group G] (ℓ : ℕ) [Fact ℓ.Prime] (n t : ℕ) (ht : t ≤ n)
    (f : (diagProdResolution (ZMod ℓ) G ℓ).complex.X n ⟶
      Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ)) :
    (normBarResolution (ZMod ℓ) G).complex.X (n - t) ⟶ Rep.trivial (ZMod ℓ) G (ZMod ℓ) :=
  Rep.ofHom
    ⟨Finsupp.linearCombination (ZMod ℓ) fun x : NonDegTuple G (n - t) ↦
        f.hom (Finsupp.single (⟨⟨t, by omega⟩, (1, x)⟩ :
          CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n) (1 : ZMod ℓ)),
      fun g ↦ Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring <| by
        change (Finsupp.linearCombination (ZMod ℓ) fun y : NonDegTuple G (n - t) ↦
            f.hom (Finsupp.single (⟨⟨t, by omega⟩, (1, y)⟩ :
              CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n) 1))
            ((normBarMulLeftHom (ZMod ℓ) G g).toLin (n - t) (Finsupp.single x 1)) =
          (Finsupp.linearCombination (ZMod ℓ) fun y : NonDegTuple G (n - t) ↦
            f.hom (Finsupp.single (⟨⟨t, by omega⟩, (1, y)⟩ :
              CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n) 1)) (Finsupp.single x 1)
        rw [BasisHom.toLin_single, one_smul]
        change (Finsupp.linearCombination (ZMod ℓ) _) (Finsupp.single (x.mulLeft g) 1) =
          (Finsupp.linearCombination (ZMod ℓ) _) (Finsupp.single x 1)
        rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul]
        have hc := Rep.hom_comm_apply f (g, 1)
          (Finsupp.single (⟨⟨t, by omega⟩, (1, x)⟩ :
            CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n) (1 : ZMod ℓ))
        have hact : ((diagProdResolution (ZMod ℓ) G ℓ).complex.X n).ρ (g, 1)
            (Finsupp.single (⟨⟨t, by omega⟩, (1, x)⟩ :
              CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n) (1 : ZMod ℓ)) =
            Finsupp.single (⟨⟨t, by omega⟩, (1, x.mulLeft g)⟩ :
              CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n) (1 : ZMod ℓ) := by
          change diagProdRep (ZMod ℓ) G ℓ n (g, 1)
            (Finsupp.single (⟨⟨t, by omega⟩, (1, x)⟩ :
              CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n) 1) = _
          rw [diagProdRep_single]
          dsimp only; rw [one_mul]
        rw [hact] at hc; exact hc⟩

/-- Slice restriction of a `G × C_ℓ`-equivariant `n`-cochain on `P_D` to a `G`-equivariant
`(n - t)`-cochain on `P_G` (`t ≤ n`). -/
@[expose] def diagSliceMap (G : Type) [Group G] (ℓ : ℕ) [Fact ℓ.Prime] (n t : ℕ) (ht : t ≤ n) :
    ((diagProdResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ)
        (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ))).X n →ₗ[ZMod ℓ]
      ((normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
        (Rep.trivial (ZMod ℓ) G (ZMod ℓ))).X (n - t) where
  toFun f := diagSliceFun G ℓ n t ht f
  map_add' f₁ f₂ := by
    let g₁ : (diagProdResolution (ZMod ℓ) G ℓ).complex.X n ⟶
        Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ) := f₁
    let g₂ : (diagProdResolution (ZMod ℓ) G ℓ).complex.X n ⟶
        Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ) := f₂
    change diagSliceFun G ℓ n t ht (g₁ + g₂) =
      diagSliceFun G ℓ n t ht g₁ + diagSliceFun G ℓ n t ht g₂
    unfold diagSliceFun
    refine (congrArg Rep.ofHom (Representation.IntertwiningMap.ext <|
      Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_)).trans (Rep.ofHom_add _ _)
    change (Finsupp.linearCombination (ZMod ℓ) fun y : NonDegTuple G (n - t) ↦
        (g₁ + g₂).hom (Finsupp.single (⟨⟨t, by omega⟩, (1, y)⟩ :
          CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n) (1 : ZMod ℓ))) (Finsupp.single x 1) =
      (Finsupp.linearCombination (ZMod ℓ) fun y : NonDegTuple G (n - t) ↦
        g₁.hom (Finsupp.single (⟨⟨t, by omega⟩, (1, y)⟩ :
          CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n) (1 : ZMod ℓ))) (Finsupp.single x 1) +
      (Finsupp.linearCombination (ZMod ℓ) fun y : NonDegTuple G (n - t) ↦
        g₂.hom (Finsupp.single (⟨⟨t, by omega⟩, (1, y)⟩ :
          CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n) (1 : ZMod ℓ))) (Finsupp.single x 1)
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul, one_smul]
    rfl
  map_smul' c f := by
    let g : (diagProdResolution (ZMod ℓ) G ℓ).complex.X n ⟶
        Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ) := f
    change diagSliceFun G ℓ n t ht (c • g) = c • diagSliceFun G ℓ n t ht g
    unfold diagSliceFun
    refine (congrArg Rep.ofHom (Representation.IntertwiningMap.ext <|
      Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_)).trans (Rep.ofHom_smul _ _)
    change (Finsupp.linearCombination (ZMod ℓ) fun y : NonDegTuple G (n - t) ↦
        (c • g).hom (Finsupp.single (⟨⟨t, by omega⟩, (1, y)⟩ :
          CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n) (1 : ZMod ℓ))) (Finsupp.single x 1) =
      c • (Finsupp.linearCombination (ZMod ℓ) fun y : NonDegTuple G (n - t) ↦
        g.hom (Finsupp.single (⟨⟨t, by omega⟩, (1, y)⟩ :
          CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n) (1 : ZMod ℓ))) (Finsupp.single x 1)
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul]
    rfl

@[simp]
theorem diagSliceMap_single (G : Type) [Group G] (ℓ : ℕ) [Fact ℓ.Prime] (n t : ℕ) (ht : t ≤ n)
    (f : ((diagProdResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ)
      (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ))).X n)
    (x : NonDegTuple G (n - t)) :
    (diagSliceMap G ℓ n t ht f).hom (Finsupp.single x 1) =
      f.hom (Finsupp.single (⟨⟨t, by omega⟩, (1, x)⟩ :
        CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n) 1) := by
  change (Finsupp.linearCombination (ZMod ℓ) fun y : NonDegTuple G (n - t) ↦
      f.hom (Finsupp.single (⟨⟨t, by omega⟩, (1, y)⟩ :
        CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n) 1)) (Finsupp.single x 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- Differential compatibility of `diagSliceMap`:
`diagSliceMap (n + 1) t (d_D^* f) = (-1)^t • d_G^*(diagSliceMap n t f)`. -/
theorem diagSliceMap_diff (G : Type) [Group G] (ℓ : ℕ) [Fact ℓ.Prime] (n t : ℕ) (ht : t ≤ n)
    (f : ((diagProdResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ)
      (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ))).X n) :
    let C_D := (diagProdResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ)
      (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ))
    let C_G := (normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
      (Rep.trivial (ZMod ℓ) G (ZMod ℓ))
    ∀ x : NonDegTuple G (n + 1 - t),
      (diagSliceMap G ℓ (n + 1) t (by omega) (C_D.d n (n + 1) f)).hom (Finsupp.single x 1) =
        ((-1 : ZMod ℓ) ^ t) *
          (C_G.d (n - t) (n - t + 1) (diagSliceMap G ℓ n t ht f)).hom
            (Finsupp.single ((by omega : n + 1 - t = n - t + 1) ▸ x) 1) := by
  intro C_D C_G x
  let fL : (CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n →₀ ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ := f.hom.toLinearMap
  let sL : (NonDegTuple G (n - t) →₀ ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ :=
    (diagSliceMap G ℓ n t ht f).hom.toLinearMap
  have hs_eval : (diagSliceMap G ℓ (n + 1) t (by omega) (C_D.d n (n + 1) f)).hom
        (Finsupp.single x 1) =
      (C_D.d n (n + 1) f).hom (Finsupp.single (⟨⟨t, by omega⟩, (1, x)⟩ :
        CyclicTensorB (NormBar (ZMod ℓ) G) ℓ (n + 1)) 1) :=
    diagSliceMap_single G ℓ (n + 1) t (by omega) (C_D.d n (n + 1) f) x
  have hdD : (C_D.d n (n + 1) f).hom (Finsupp.single (⟨⟨t, by omega⟩, (1, x)⟩ :
        CyclicTensorB (NormBar (ZMod ℓ) G) ℓ (n + 1)) 1) =
      fL ((CyclicTensorBasis (NormBar (ZMod ℓ) G) ℓ).diffLin n
        (Finsupp.single (⟨⟨t, by omega⟩, (1, x)⟩ :
          CyclicTensorB (NormBar (ZMod ℓ) G) ℓ (n + 1)) 1)) := by
    change ((diagProdResolution (ZMod ℓ) G ℓ).complex.d (n + 1) n ≫ f).hom _ = _
    rw [diagProdResolution_d]; rfl
  have hdG : (C_G.d (n - t) (n - t + 1) (diagSliceMap G ℓ n t ht f)).hom
        (Finsupp.single ((by omega : n + 1 - t = n - t + 1) ▸ x) 1) =
      sL ((NormBar (ZMod ℓ) G).diffLin (n - t)
        (Finsupp.single ((by omega : n + 1 - t = n - t + 1) ▸ x) 1)) := by
    change ((normBarResolution (ZMod ℓ) G).complex.d (n - t + 1) (n - t) ≫ _).hom _ = _
    rw [normBarResolution_d]; rfl
  rw [hs_eval, hdD, hdG, BasisComplex.diffLin_single, one_smul]
  change fL (cyclicTensorHoriz (NormBar (ZMod ℓ) G) ℓ n ⟨⟨t, by omega⟩, (1, x)⟩ +
      cyclicTensorVert (NormBar (ZMod ℓ) G) ℓ n ⟨⟨t, by omega⟩, (1, x)⟩) = _
  rw [map_add]
  have hH0 : fL (cyclicTensorHoriz (NormBar (ZMod ℓ) G) ℓ n ⟨⟨t, by omega⟩, (1, x)⟩) = 0 :=
    diagProd_cochain_horiz_eq_zero ℓ n f _
  rw [hH0, zero_add]
  simp_rw [cyclicTensorVert_eq]
  rw [dite_eq_left (by omega : 0 < n + 1 - t), map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod ℓ),
    Int.cast_pow, Int.cast_neg, Int.cast_one, smul_eq_mul]
  congr 1
  have hstep : ∀ (a b : ℕ) (ha : a = b + 1) (hb : b = n - t) (ha' : a = n - t + 1)
      (y : NonDegTuple G a),
      fL (((NormBar (ZMod ℓ) G).diff b (ha ▸ y)).sum fun z c ↦
        Finsupp.single (⟨⟨t, by omega⟩, (1, hb ▸ z)⟩ :
          CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n) c) =
      sL ((NormBar (ZMod ℓ) G).diffLin (n - t)
        (Finsupp.single (ha' ▸ y : NonDegTuple G (n - t + 1)) 1)) := by
    rintro _ _ rfl rfl _ y
    rw [BasisComplex.diffLin_single, one_smul]
    have hu : ∀ u : NonDegTuple G (n - t) →₀ ZMod ℓ,
        fL (u.sum fun z c ↦ Finsupp.single (⟨⟨t, by omega⟩, (1, z)⟩ :
          CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n) c) = sL u := fun u ↦ by
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add u₁ u₂ hu₁ hu₂ =>
        rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by simp [Finsupp.single_add]),
          map_add, hu₁, hu₂, map_add]
      | single z c =>
        rw [Finsupp.sum_single_index (by simp)]
        have h1 : Finsupp.single (⟨⟨t, by omega⟩, (1, z)⟩ :
            CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n) c =
            c • Finsupp.single (⟨⟨t, by omega⟩, (1, z)⟩ :
              CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n) 1 := (Finsupp.smul_single_one _ _).symm
        have h2 : Finsupp.single z c = c • Finsupp.single z (1 : ZMod ℓ) :=
          (Finsupp.smul_single_one _ _).symm
        rw [h1, h2, map_smul, map_smul]
        exact congrArg (c • ·) (diagSliceMap_single G ℓ n t ht f z).symm
    exact hu _
  exact hstep (n + 1 - t) (n + 1 - t - 1) (by omega) (by omega) (by omega) x

/-- At the boundary slice `t = n + 1`, `diagSliceMap (n + 1) (n + 1)` kills every coboundary. -/
theorem diagSliceMap_diff_top (G : Type) [Group G] (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (f : ((diagProdResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ)
      (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ))).X n) :
    let C_D := (diagProdResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ)
      (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ))
    diagSliceMap G ℓ (n + 1) (n + 1) (le_refl _) (C_D.d n (n + 1) f) = 0 := by
  intro C_D
  let fL : (CyclicTensorB (NormBar (ZMod ℓ) G) ℓ n →₀ ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ := f.hom.toLinearMap
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
  change (diagSliceMap G ℓ (n + 1) (n + 1) (le_refl _) (C_D.d n (n + 1) f)).hom
      (Finsupp.single x 1) = 0
  have hs_eval : (diagSliceMap G ℓ (n + 1) (n + 1) (le_refl _) (C_D.d n (n + 1) f)).hom
        (Finsupp.single x 1) =
      (C_D.d n (n + 1) f).hom (Finsupp.single (⟨⟨n + 1, by omega⟩, (1, x)⟩ :
        CyclicTensorB (NormBar (ZMod ℓ) G) ℓ (n + 1)) 1) :=
    diagSliceMap_single G ℓ (n + 1) (n + 1) (le_refl _) (C_D.d n (n + 1) f) x
  have hdD : (C_D.d n (n + 1) f).hom (Finsupp.single (⟨⟨n + 1, by omega⟩, (1, x)⟩ :
        CyclicTensorB (NormBar (ZMod ℓ) G) ℓ (n + 1)) 1) =
      fL ((CyclicTensorBasis (NormBar (ZMod ℓ) G) ℓ).diffLin n
        (Finsupp.single (⟨⟨n + 1, by omega⟩, (1, x)⟩ :
          CyclicTensorB (NormBar (ZMod ℓ) G) ℓ (n + 1)) 1)) := by
    change ((diagProdResolution (ZMod ℓ) G ℓ).complex.d (n + 1) n ≫ f).hom _ = _
    rw [diagProdResolution_d]; rfl
  rw [hs_eval, hdD, BasisComplex.diffLin_single, one_smul]
  change fL (cyclicTensorHoriz (NormBar (ZMod ℓ) G) ℓ n ⟨⟨n + 1, by omega⟩, (1, x)⟩ +
      cyclicTensorVert (NormBar (ZMod ℓ) G) ℓ n ⟨⟨n + 1, by omega⟩, (1, x)⟩) = 0
  rw [map_add]
  have hH0 : fL (cyclicTensorHoriz (NormBar (ZMod ℓ) G) ℓ n ⟨⟨n + 1, by omega⟩, (1, x)⟩) = 0 :=
    diagProd_cochain_horiz_eq_zero ℓ n f _
  rw [hH0, zero_add]
  simp_rw [cyclicTensorVert_eq]
  rw [dite_eq_right (by omega), map_zero]

/-- Short-complex morphism `(C_D.sc n) ⟶ (C_G.sc (n - t))` inducing the exact slice projection
`diagCohomProj`. -/
@[expose] def diagSliceShortHom (G : Type) [Group G] (ℓ : ℕ) [Fact ℓ.Prime] (n t : ℕ) (ht : t ≤ n) :
    let C_D := (diagProdResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ)
      (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ))
    let C_G := (normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
      (Rep.trivial (ZMod ℓ) G (ZMod ℓ))
    C_D.sc n ⟶ C_G.sc (n - t) := by
  intro C_D C_G
  have hneg_sq : ((-1 : ZMod ℓ) ^ t) * ((-1 : ZMod ℓ) ^ t) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  have hnext : ∀ k : ℕ, (ComplexShape.up ℕ).next k = k + 1 := fun k ↦
    (ComplexShape.up ℕ).next_eq' (rfl : (ComplexShape.up ℕ).Rel k (k + 1))
  have hprev : ∀ k : ℕ, (ComplexShape.up ℕ).prev (k + 1) = k := fun k ↦
    (ComplexShape.up ℕ).prev_eq' (rfl : (ComplexShape.up ℕ).Rel k (k + 1))
  let S (n' : ℕ) (ht' : t ≤ n') : C_D.X n' ⟶ C_G.X (n' - t) :=
    ModuleCat.ofHom (diagSliceMap G ℓ n' t ht')
  let mkτ₃ (n' : ℕ) (ht' : t ≤ n') : (C_D.sc n').X₃ ⟶ (C_G.sc (n' - t)).X₃ :=
    (C_D.XIsoOfEq (hnext n')).hom ≫
      (((-1 : ZMod ℓ) ^ t) • (S (n' + 1) (by omega) ≫
        (C_G.XIsoOfEq (by omega : n' + 1 - t = n' - t + 1)).hom)) ≫
      (C_G.XIsoOfEq (hnext (n' - t))).inv
  have mkComm₂₃ : ∀ (n' : ℕ) (ht' : t ≤ n'),
      S n' ht' ≫ (C_G.sc (n' - t)).g = (C_D.sc n').g ≫ mkτ₃ n' ht' := fun n' ht' ↦ by
    have hgD : (C_D.sc n').g =
        C_D.d n' (n' + 1) ≫ (C_D.XIsoOfEq (hnext n')).inv := by
      have hgen : ∀ (q : ℕ) (hq : q = n' + 1),
          C_D.d n' q = C_D.d n' (n' + 1) ≫ (C_D.XIsoOfEq hq).inv := by
        rintro _ rfl; simp
      exact hgen _ (hnext n')
    have hgG : (C_G.sc (n' - t)).g =
        C_G.d (n' - t) (n' - t + 1) ≫ (C_G.XIsoOfEq (hnext (n' - t))).inv := by
      have hgen : ∀ (q : ℕ) (hq : q = n' - t + 1),
          C_G.d (n' - t) q = C_G.d (n' - t) (n' - t + 1) ≫ (C_G.XIsoOfEq hq).inv := by
        rintro _ rfl; simp
      exact hgen _ (hnext (n' - t))
    rw [hgD, hgG]
    dsimp only [mkτ₃]
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, ← Category.assoc]
    congr 1
    refine ModuleCat.hom_ext <| LinearMap.ext fun f ↦ ?_
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    have hcast_eq : ∀ (m : ℕ) (hm : m = n' - t + 1)
        (g : C_G.X m) (y : NonDegTuple G (n' - t + 1)),
        ((C_G.XIsoOfEq hm).hom g).hom (Finsupp.single y 1) =
          g.hom (Finsupp.single (hm.symm ▸ y) 1) := by
      rintro _ rfl g y; rfl
    change (C_G.d (n' - t) (n' - t + 1) (diagSliceMap G ℓ n' t ht' f)).hom (Finsupp.single x 1) =
      ((-1 : ZMod ℓ) ^ t) * ((C_G.XIsoOfEq (by omega : n' + 1 - t = n' - t + 1)).hom
        (diagSliceMap G ℓ (n' + 1) t (by omega) (C_D.d n' (n' + 1) f))).hom (Finsupp.single x 1)
    rw [hcast_eq, diagSliceMap_diff G ℓ n' t ht' f]
    have hinv : ∀ {a b : ℕ} (h : a = b) (y : NonDegTuple G b), h ▸ (h.symm ▸ y) = y := by
      rintro _ _ rfl _; rfl
    rw [hinv, ← mul_assoc, hneg_sq, one_mul]
  by_cases hlt : t < n
  · cases n with
    | zero => omega
    | succ m =>
      have hprevD : (ComplexShape.up ℕ).prev (m + 1) = m := hprev m
      have hprevG : (ComplexShape.up ℕ).prev (m + 1 - t) = m - t := by
        have h1 : m + 1 - t = (m - t) + 1 := by omega
        rw [h1]; exact hprev (m - t)
      let τ₁ : (C_D.sc (m + 1)).X₁ ⟶ (C_G.sc (m + 1 - t)).X₁ :=
        (C_D.XIsoOfEq hprevD).hom ≫
          (((-1 : ZMod ℓ) ^ t) • S m (by omega)) ≫
          (C_G.XIsoOfEq hprevG).inv
      refine ⟨τ₁, S (m + 1) ht, mkτ₃ (m + 1) ht, ?_, mkComm₂₃ (m + 1) ht⟩
      have h1 : (C_D.sc (m + 1)).f = (C_D.XIsoOfEq hprevD).hom ≫ C_D.d m (m + 1) := by
        have hgen : ∀ (p : ℕ) (hp : p = m),
            C_D.d p (m + 1) = (C_D.XIsoOfEq hp).hom ≫ C_D.d m (m + 1) := by
          rintro _ rfl; simp
        exact hgen _ hprevD
      have h2 : (C_G.sc (m + 1 - t)).f =
          (C_G.XIsoOfEq hprevG).hom ≫ C_G.d (m - t) (m - t + 1) ≫
            (C_G.XIsoOfEq (by omega : m - t + 1 = m + 1 - t)).hom := by
        have hgen : ∀ (p q : ℕ) (hq : q = p + 1) (hp : (ComplexShape.up ℕ).prev q = p),
            (C_G.sc q).f = (C_G.XIsoOfEq hp).hom ≫ C_G.d p (p + 1) ≫ (C_G.XIsoOfEq hq.symm).hom :=
          by rintro p _ rfl hp; simp [HomologicalComplex.sc]
        exact hgen (m - t) (m + 1 - t) (by omega) hprevG
      rw [h1, h2]
      dsimp only [τ₁]
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc]
      congr 1
      rw [Linear.smul_comp]
      refine ModuleCat.hom_ext <| LinearMap.ext fun f ↦ ?_
      refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
        Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
      have hcast_eq : ∀ (r : ℕ) (hr : r = m + 1 - t)
          (g : C_G.X r) (y : NonDegTuple G (m + 1 - t)),
          ((C_G.XIsoOfEq hr).hom g).hom (Finsupp.single y 1) =
            g.hom (Finsupp.single (hr.symm ▸ y) 1) := by
        rintro _ rfl g y; rfl
      change ((-1 : ZMod ℓ) ^ t) * ((C_G.XIsoOfEq (by omega : m - t + 1 = m + 1 - t)).hom
          (C_G.d (m - t) (m - t + 1) (diagSliceMap G ℓ m t (by omega) f))).hom
          (Finsupp.single x 1) =
        (diagSliceMap G ℓ (m + 1) t ht (C_D.d m (m + 1) f)).hom (Finsupp.single x 1)
      rw [hcast_eq, diagSliceMap_diff G ℓ m t (by omega) f]
  · have htn : t = n := by omega
    subst htn
    refine ⟨0, S t ht, mkτ₃ t ht, ?_, mkComm₂₃ t ht⟩
    rw [zero_comp]
    cases t with
    | zero =>
      have hf0 : (C_D.sc 0).f = 0 := C_D.shape ((ComplexShape.up ℕ).prev 0) 0 (by simp)
      rw [hf0, zero_comp]
    | succ m =>
      have hprevD : (ComplexShape.up ℕ).prev (m + 1) = m := hprev m
      have hf : (C_D.sc (m + 1)).f = (C_D.XIsoOfEq hprevD).hom ≫ C_D.d m (m + 1) := by
        have hgen : ∀ (p : ℕ) (hp : p = m),
            C_D.d p (m + 1) = (C_D.XIsoOfEq hp).hom ≫ C_D.d m (m + 1) := by
          rintro _ rfl; simp
        exact hgen _ hprevD
      rw [hf]
      have hzero : C_D.d m (m + 1) ≫ S (m + 1) ht = 0 := by
        refine ModuleCat.hom_ext <| LinearMap.ext fun f ↦ ?_
        exact diagSliceMap_diff_top G ℓ m f
      rw [Category.assoc, hzero, comp_zero]

theorem diagSliceShortHom_τ₂ (G : Type) [Group G] (ℓ : ℕ) [Fact ℓ.Prime] (n t : ℕ) (ht : t ≤ n) :
    (diagSliceShortHom G ℓ n t ht).τ₂ = ModuleCat.ofHom (diagSliceMap G ℓ n t ht) := by
  unfold diagSliceShortHom
  by_cases hlt : t < n
  · rw [dite_eq_left hlt]
    cases n with
    | zero => omega
    | succ m => rfl
  · rw [dite_eq_right hlt]
    have htn : t = n := by omega
    subst htn; rfl

/-- **Exact Slice Projection**
`diagCohomProj G ℓ n t : H^n(G × C_ℓ; ZMod ℓ) →ₗ H^{n - t}(G; ZMod ℓ)`
extracting the `t`-th cyclic slice of a mod-`ℓ` cohomology class of `G × C_ℓ`. -/
@[expose] def diagCohomProj (G : Type) [Group G] (ℓ : ℕ) [Fact ℓ.Prime] (n t : ℕ) (ht : t ≤ n) :
    groupCohomology (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ)) n →ₗ[ZMod ℓ]
      groupCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) (n - t) :=
  ((groupCohomologyIso (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ)) n
      (diagProdResolution (ZMod ℓ) G ℓ)).hom ≫
    ShortComplex.homologyMap (diagSliceShortHom G ℓ n t ht) ≫
    (groupCohomologyIso (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) (n - t)
      (normBarResolution (ZMod ℓ) G)).inv).hom

/-- Evaluation of `diagCohomProj` on the cohomology class of a cocycle `z` on `P_D`. -/
theorem diagCohomProj_apply_homologyπ (G : Type) [Group G] (ℓ : ℕ) [Fact ℓ.Prime]
    (n t : ℕ) (ht : t ≤ n)
    (z : ((diagProdResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ)
      (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ))).cycles n) :
    diagCohomProj G ℓ n t ht
        ((groupCohomologyIso (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ)) n
          (diagProdResolution (ZMod ℓ) G ℓ)).inv
          (((diagProdResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ)
            (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ))).homologyπ n z)) =
      (groupCohomologyIso (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) (n - t)
        (normBarResolution (ZMod ℓ) G)).inv
        (((normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
          (Rep.trivial (ZMod ℓ) G (ZMod ℓ))).homologyπ (n - t)
          (ShortComplex.cyclesMap (diagSliceShortHom G ℓ n t ht) z)) := by
  let T_D := Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ)
  let T_G := Rep.trivial (ZMod ℓ) G (ZMod ℓ)
  unfold diagCohomProj
  change ((groupCohomologyIso T_D n (diagProdResolution (ZMod ℓ) G ℓ)).inv ≫
      (groupCohomologyIso T_D n (diagProdResolution (ZMod ℓ) G ℓ)).hom ≫
      ShortComplex.homologyMap (diagSliceShortHom G ℓ n t ht) ≫
      (groupCohomologyIso T_G (n - t) (normBarResolution (ZMod ℓ) G)).inv) _ = _
  rw [Iso.inv_hom_id_assoc, ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
  exact congrArg (groupCohomologyIso T_G (n - t) (normBarResolution (ZMod ℓ) G)).inv
    (congrArg (fun φ ↦ φ z) (ShortComplex.homologyπ_naturality (diagSliceShortHom G ℓ n t ht)))

/-- For every prime `ℓ` and every `s, d : ℕ`, `cyclicDiagPairs ℓ s ((ℓ - 1) * d)` has length `1`. -/
theorem cyclicDiagPairs_length_one_of_prime (ℓ : ℕ) [Fact ℓ.Prime] (s d : ℕ) :
    cyclicDiagPairs ℓ s ((ℓ - 1) * d) = [(1, if Even s then 1 else cyclicGrpGen ℓ)] := by
  have hp : ℓ.Prime := Fact.out
  by_cases hs : Even s
  · rw [ite_eq_left hs]; exact cyclicDiagPairs_even_left ℓ s ((ℓ - 1) * d) hs
  · rw [ite_eq_right hs]
    rcases eq_or_ne ℓ 2 with rfl | hne2
    · by_cases hd : Even d
      · exact cyclicDiagPairs_odd_even 2 s (1 * d) hs (by simpa using hd)
      · exact cyclicDiagPairs_two_odd_odd s (1 * d) hs (by simpa using hd)
    · have hev : Even ((ℓ - 1) * d) := by
        obtain ⟨m, hm⟩ := hp.odd_of_ne_two hne2
        have h1 : Even (ℓ - 1) := ⟨m, by omega⟩
        exact h1.mul_right d
      exact cyclicDiagPairs_odd_even ℓ s ((ℓ - 1) * d) hs hev

/-- **Vanishing Above the Top Slice**: for every `t > s + (ℓ - 1) * d`, the `t`-th slice of
`res_D^W(P_s(v))` vanishes identically. -/
theorem diagCohomProj_res_diag_wreathPowerClass_eq_zero_of_gt
    (G : Type) [Group G] (ℓ : ℕ) [Fact ℓ.Prime] (s d t : ℕ)
    (ht : t ≤ s + ℓ * d) (hgt : s + (ℓ - 1) * d < t)
    (v : ((normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
      (Rep.trivial (ZMod ℓ) G (ZMod ℓ))).cycles d) :
    diagCohomProj G ℓ (s + ℓ * d) t ht
        (groupCohomology.map (wreathDiagHom G ℓ)
          (𝟙 (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ))) (s + ℓ * d)
          (wreathPowerClass G ℓ s d v)) = 0 := by
  let T_W := Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ)
  let C_G := (normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
    (Rep.trivial (ZMod ℓ) G (ZMod ℓ))
  let C_W := (wreathResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ) T_W
  let fv : (normBarResolution (ZMod ℓ) G).complex.X d ⟶ Rep.trivial (ZMod ℓ) G (ZMod ℓ) :=
    C_G.iCycles d v
  let cycW : C_W.cycles (s + ℓ * d) := wreathPowerCycle G ℓ s d v
  let φ := trivialResId ℓ (wreathDiagHom G ℓ)
  have hnat := ConcreteCategory.congr_hom
    ((wreathDiagHom G ℓ).groupCohomologyIso_inv_naturality φ
      (diagProdResolution (ZMod ℓ) G ℓ) (wreathResolution (ZMod ℓ) G ℓ)
      (wreathDiagChainMap (ZMod ℓ) G ℓ) (wreathDiagChainMap_aug (ZMod ℓ) G ℓ) (s + ℓ * d))
    (C_W.homologyπ (s + ℓ * d) cycW)
  have h1 := hnat.symm
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1
  change diagCohomProj G ℓ (s + ℓ * d) t ht
      (groupCohomology.map (wreathDiagHom G ℓ) φ (s + ℓ * d)
        ((groupCohomologyIso (Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ)) (s + ℓ * d)
            (wreathResolution (ZMod ℓ) G ℓ)).inv
          (C_W.homologyπ (s + ℓ * d) cycW))) = 0
  have hπ := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality
      ((wreathDiagHom G ℓ).linearYonedaObjMap φ
        (wreathDiagChainMap (ZMod ℓ) G ℓ)) (s + ℓ * d)) cycW
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hπ
  rw [h1]
  dsimp only [C_W, T_W]
  rw [hπ, diagCohomProj_apply_homologyπ]
  suffices hz : ShortComplex.cyclesMap (diagSliceShortHom G ℓ (s + ℓ * d) t ht) _ = 0 by
    rw [hz, map_zero, map_zero]
  apply HomologicalComplex.moduleCat_iCycles_injective
  let C_D := (diagProdResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ)
    (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ))
  let zD := HomologicalComplex.cyclesMap
    ((wreathDiagHom G ℓ).linearYonedaObjMap φ
      (wreathDiagChainMap (ZMod ℓ) G ℓ)) (s + ℓ * d) cycW
  have hci : C_D.iCycles (s + ℓ * d) zD =
      ((wreathDiagHom G ℓ).linearYonedaObjMap φ
        (wreathDiagChainMap (ZMod ℓ) G ℓ)).f (s + ℓ * d) (C_W.iCycles (s + ℓ * d) cycW) := by
    have h := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i
        ((wreathDiagHom G ℓ).linearYonedaObjMap φ
          (wreathDiagChainMap (ZMod ℓ) G ℓ)) (s + ℓ * d)) cycW
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h; exact h
  have hsci : C_G.iCycles (s + ℓ * d - t)
      (ShortComplex.cyclesMap (diagSliceShortHom G ℓ (s + ℓ * d) t ht) zD) =
      (diagSliceShortHom G ℓ (s + ℓ * d) t ht).τ₂ (C_D.iCycles (s + ℓ * d) zD) := by
    have h := ConcreteCategory.congr_hom
      (ShortComplex.cyclesMap_i (diagSliceShortHom G ℓ (s + ℓ * d) t ht)) zD
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h; exact h
  have hiW : C_W.iCycles (s + ℓ * d) cycW = wreathPowerCochain ℓ s d fv := by
    unfold cycW wreathPowerCycle; exact C_W.i_cyclesMk _ _ _ _
  have hres : C_G.iCycles (s + ℓ * d - t)
      (ShortComplex.cyclesMap (diagSliceShortHom G ℓ (s + ℓ * d) t ht) zD) =
      diagSliceMap G ℓ (s + ℓ * d) t ht
        (((wreathDiagHom G ℓ).linearYonedaObjMap φ
          (wreathDiagChainMap (ZMod ℓ) G ℓ)).f (s + ℓ * d) (wreathPowerCochain ℓ s d fv)) := by
    rw [hsci, hci, hiW, diagSliceShortHom_τ₂]; rfl
  rw [map_zero, hres]
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
  change (diagSliceMap G ℓ (s + ℓ * d) t ht
      (((wreathDiagHom G ℓ).linearYonedaObjMap φ
        (wreathDiagChainMap (ZMod ℓ) G ℓ)).f (s + ℓ * d) (wreathPowerCochain ℓ s d fv))).hom
      (Finsupp.single x 1) = 0
  rw [diagSliceMap_single, MonoidHom.linearYonedaObjMap_f_apply]
  let fvL : (NonDegTuple G d →₀ ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ := fv.hom.toLinearMap
  let L : (CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ (s + ℓ * d) →₀ ZMod ℓ) →ₗ[ZMod ℓ]
      ZMod ℓ := (wreathPowerCochain ℓ s d fv).hom.toLinearMap
  have hL_single : ∀ b, L (Finsupp.single b 1) = wreathPowerVal ℓ s d
      (fun y ↦ fvL (Finsupp.single y 1)) b := wreathPowerCochain_single ℓ s d fv
  change L (Finsupp.linearCombination (ZMod ℓ) (wreathDiagTerm (ZMod ℓ) G ℓ (s + ℓ * d))
      (Finsupp.single ⟨⟨t, by omega⟩, (1, x)⟩ 1)) = 0
  rw [Finsupp.linearCombination_single, one_smul]
  simp_rw [wreathDiagTerm_eq]
  rw [map_sum]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [map_list_sum, List.map_map]
  refine List.sum_eq_zero fun u hu ↦ ?_
  rcases List.mem_map.mp hu with ⟨uv, _, rfl⟩
  simp only [Function.comp_apply]
  by_cases has : a.val = s
  · have hℓ1 : 1 ≤ ℓ := (Fact.out : ℓ.Prime).one_le
    have hsplit : s + ℓ * d = s + (ℓ - 1) * d + d := by zify [hℓ1]; ring
    have hq_lt : s + ℓ * d - t < d := by omega
    have hr_gt : (ℓ - 1) * (s + ℓ * d - t) < t - a.val := by
      have h1 : (ℓ - 1) * (s + ℓ * d - t) ≤ (ℓ - 1) * d := Nat.mul_le_mul_left _ (le_of_lt hq_lt)
      omega
    rw [normBarSteenrod_eq_zero_of_gt (ZMod ℓ) G ℓ (t - a.val) (s + ℓ * d - t) hr_gt x,
      map_zero, Finsupp.sum_zero_index, map_zero]
  · rw [Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [← Finsupp.smul_single_one, map_smul, hL_single]
    unfold wreathPowerVal; rw [dite_eq_right (fun h ↦ has h.1), smul_zero]

/-- **Top-Slice Evaluation of `res_D^W(P_s(v))`**: at `t = s + (ℓ - 1) * d`,
`diagCohomProj (s + ℓ * d) t (res_D^W(P_s(v))) = steenrodConst ℓ d • [v]`. -/
theorem diagCohomProj_res_diag_wreathPowerClass_top
    (G : Type) [Group G] (ℓ : ℕ) [Fact ℓ.Prime] (s d : ℕ)
    (v : ((normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
      (Rep.trivial (ZMod ℓ) G (ZMod ℓ))).cycles d) :
    have ht : s + (ℓ - 1) * d ≤ s + ℓ * d := by
      exact Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.sub_le ℓ 1)) s
    have hsub : s + ℓ * d - (s + (ℓ - 1) * d) = d := by
      have hℓ1 : 1 ≤ ℓ := (Fact.out : ℓ.Prime).one_le
      zify [hℓ1, ht]; ring
    diagCohomProj G ℓ (s + ℓ * d) (s + (ℓ - 1) * d) ht
        (groupCohomology.map (wreathDiagHom G ℓ)
          (𝟙 (Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ))) (s + ℓ * d)
          (wreathPowerClass G ℓ s d v)) =
      hsub.symm ▸ (steenrodConst ℓ d •
        (groupCohomologyIso (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) d
          (normBarResolution (ZMod ℓ) G)).inv
          (((normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ)
            (Rep.trivial (ZMod ℓ) G (ZMod ℓ))).homologyπ d v)) := by
  intro ht hsub
  let T_W := Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ)
  let T_G := Rep.trivial (ZMod ℓ) G (ZMod ℓ)
  let C_G := (normBarResolution (ZMod ℓ) G).complex.linearYonedaObj (ZMod ℓ) T_G
  let C_W := (wreathResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ) T_W
  let fv : (normBarResolution (ZMod ℓ) G).complex.X d ⟶ Rep.trivial (ZMod ℓ) G (ZMod ℓ) :=
    C_G.iCycles d v
  let cycW : C_W.cycles (s + ℓ * d) := wreathPowerCycle G ℓ s d v
  let φ := trivialResId ℓ (wreathDiagHom G ℓ)
  have hnat := ConcreteCategory.congr_hom
    ((wreathDiagHom G ℓ).groupCohomologyIso_inv_naturality φ
      (diagProdResolution (ZMod ℓ) G ℓ) (wreathResolution (ZMod ℓ) G ℓ)
      (wreathDiagChainMap (ZMod ℓ) G ℓ) (wreathDiagChainMap_aug (ZMod ℓ) G ℓ) (s + ℓ * d))
    (C_W.homologyπ (s + ℓ * d) cycW)
  have h1 := hnat.symm
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1
  change diagCohomProj G ℓ (s + ℓ * d) (s + (ℓ - 1) * d) ht
      (groupCohomology.map (wreathDiagHom G ℓ) φ (s + ℓ * d)
        ((groupCohomologyIso (Rep.trivial (ZMod ℓ) (CyclicWreath G ℓ) (ZMod ℓ)) (s + ℓ * d)
            (wreathResolution (ZMod ℓ) G ℓ)).inv
          (C_W.homologyπ (s + ℓ * d) cycW))) = _
  have hπ := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality
      ((wreathDiagHom G ℓ).linearYonedaObjMap φ
        (wreathDiagChainMap (ZMod ℓ) G ℓ)) (s + ℓ * d)) cycW
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hπ
  rw [h1]
  dsimp only [C_W, T_W]
  rw [hπ, diagCohomProj_apply_homologyπ]
  -- Transport along `hsub : s + ℓ * d - (s + (ℓ - 1) * d) = d`
  let fvL : (NonDegTuple G d →₀ ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ := fv.hom.toLinearMap
  have hgoal : ∀ (m : ℕ) (hm : m = d)
      (z : C_G.cycles m),
      (∀ x : NonDegTuple G m,
        (C_G.iCycles m z).hom (Finsupp.single x 1) =
          steenrodConst ℓ d * fvL (Finsupp.single (hm ▸ x) 1)) →
      (groupCohomologyIso T_G m (normBarResolution (ZMod ℓ) G)).inv (C_G.homologyπ m z) =
        hm.symm ▸ (steenrodConst ℓ d •
          (groupCohomologyIso T_G d (normBarResolution (ZMod ℓ) G)).inv (C_G.homologyπ d v)) := by
    rintro _ rfl z hz
    rw [← map_smul, ← map_smul]
    congr 2
    apply HomologicalComplex.moduleCat_iCycles_injective
    rw [map_smul]
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring (hz x)
  refine hgoal (s + ℓ * d - (s + (ℓ - 1) * d)) hsub _ fun x ↦ ?_
  let T_D := Rep.trivial (ZMod ℓ) (G × CyclicGrp ℓ) (ZMod ℓ)
  let C_D := (diagProdResolution (ZMod ℓ) G ℓ).complex.linearYonedaObj (ZMod ℓ) T_D
  let zD := HomologicalComplex.cyclesMap
    ((wreathDiagHom G ℓ).linearYonedaObjMap φ
      (wreathDiagChainMap (ZMod ℓ) G ℓ)) (s + ℓ * d) cycW
  have hci : C_D.iCycles (s + ℓ * d) zD =
      ((wreathDiagHom G ℓ).linearYonedaObjMap φ
        (wreathDiagChainMap (ZMod ℓ) G ℓ)).f (s + ℓ * d) (C_W.iCycles (s + ℓ * d) cycW) := by
    have h := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i
        ((wreathDiagHom G ℓ).linearYonedaObjMap φ
          (wreathDiagChainMap (ZMod ℓ) G ℓ)) (s + ℓ * d)) cycW
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h; exact h
  have hsci : C_G.iCycles (s + ℓ * d - (s + (ℓ - 1) * d))
      (ShortComplex.cyclesMap (diagSliceShortHom G ℓ (s + ℓ * d) (s + (ℓ - 1) * d) ht) zD) =
      (diagSliceShortHom G ℓ (s + ℓ * d) (s + (ℓ - 1) * d) ht).τ₂ (C_D.iCycles (s + ℓ * d) zD) := by
    have h := ConcreteCategory.congr_hom
      (ShortComplex.cyclesMap_i (diagSliceShortHom G ℓ (s + ℓ * d) (s + (ℓ - 1) * d) ht)) zD
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h; exact h
  have hiW : C_W.iCycles (s + ℓ * d) cycW = wreathPowerCochain ℓ s d fv := by
    unfold cycW wreathPowerCycle; exact C_W.i_cyclesMk _ _ _ _
  have hres : C_G.iCycles (s + ℓ * d - (s + (ℓ - 1) * d))
      (ShortComplex.cyclesMap (diagSliceShortHom G ℓ (s + ℓ * d) (s + (ℓ - 1) * d) ht) zD) =
      diagSliceMap G ℓ (s + ℓ * d) (s + (ℓ - 1) * d) ht
        (((wreathDiagHom G ℓ).linearYonedaObjMap φ
          (wreathDiagChainMap (ZMod ℓ) G ℓ)).f (s + ℓ * d) (wreathPowerCochain ℓ s d fv)) := by
    rw [hsci, hci, hiW, diagSliceShortHom_τ₂]; rfl
  rw [hres, diagSliceMap_single, MonoidHom.linearYonedaObjMap_f_apply]
  let L : (CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ (s + ℓ * d) →₀ ZMod ℓ) →ₗ[ZMod ℓ]
      ZMod ℓ := (wreathPowerCochain ℓ s d fv).hom.toLinearMap
  have hL_single : ∀ b, L (Finsupp.single b 1) = wreathPowerVal ℓ s d
      (fun y ↦ fvL (Finsupp.single y 1)) b := wreathPowerCochain_single ℓ s d fv
  change L (Finsupp.linearCombination (ZMod ℓ) (wreathDiagTerm (ZMod ℓ) G ℓ (s + ℓ * d))
      (Finsupp.single ⟨⟨s + (ℓ - 1) * d, by omega⟩, (1, x)⟩ 1)) = _
  rw [Finsupp.linearCombination_single, one_smul]
  simp_rw [wreathDiagTerm_eq]
  rw [map_sum, Finset.sum_eq_single ⟨s, by omega⟩]
  · dsimp only
    have hmain : ∀ (r q : ℕ) (_hr : (ℓ - 1) * d = r) (hq : d = q) (y : NonDegTuple G q)
        (hsum : r + q = s + ℓ * d - s),
        L ((List.map (fun uv : CyclicGrp ℓ × CyclicGrp ℓ ↦
          (((NormBar (ZMod ℓ) G).powShiftLin ℓ (cyclicShiftPerm (1 * uv.2)) (r + q)
            (normBarSteenrod (ZMod ℓ) G ℓ r q y)).sum fun z c ↦
              Finsupp.single (⟨⟨s, by omega⟩, (1 * uv.1, hsum ▸ z)⟩ :
                CyclicTensorB ((NormBar (ZMod ℓ) G).pow ℓ) ℓ (s + ℓ * d)) c))
          (cyclicDiagPairs ℓ s r)).sum) =
        steenrodConst ℓ d * fvL (Finsupp.single (hq.symm ▸ y) 1) := by
      rintro _ _ rfl rfl y hsum
      rw [cyclicDiagPairs_length_one_of_prime ℓ s d]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
      rw [normBarSteenrod_top, BasisComplex.powShiftLin_single,
        ← Int.cast_smul_eq_zsmul (ZMod ℓ)]
      let z0 : PowCell (NonDegTuple G) ℓ ((ℓ - 1) * d + d) :=
        ⟨fun _ ↦ ⟨d, y⟩, by
          simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
          have hℓ1 : 1 ≤ ℓ := (Fact.out : ℓ.Prime).one_le; zify [hℓ1]; ring⟩
      have hdeg : z0.deg = fun _ ↦ d := rfl
      rw [hdeg, koszulSign_cyclicShiftPerm_const_zmod, one_smul, Finsupp.smul_single,
        smul_eq_mul, mul_one, Finsupp.sum_single_index (by simp),
        ← Finsupp.smul_single_one, map_smul, hL_single]
      unfold wreathPowerVal
      have hall : s = s ∧ ∀ i : ZMod ℓ,
          ((hsum ▸ z0.shift
            (cyclicShiftPerm (if Even s then 1 else cyclicGrpGen ℓ))).val i).1 = d := by
        refine ⟨rfl, fun i ↦ ?_⟩
        have hc : ∀ (m₁ m₂ : ℕ) (h12 : m₁ = m₂) (z : PowCell (NonDegTuple G) ℓ m₁),
            ((h12 ▸ z : PowCell (NonDegTuple G) ℓ m₂).val i).1 = (z.val i).1 := by
          rintro _ _ rfl _; rfl
        exact hc _ _ hsum _
      rw [dite_eq_left hall]
      have hval_i : ∀ i : ZMod ℓ,
          fvL (Finsupp.single ((hall.2 i) ▸
            ((hsum ▸ z0.shift
              (cyclicShiftPerm (if Even s then 1 else cyclicGrpGen ℓ))).val i).2) 1) =
          fvL (Finsupp.single y 1) := fun i ↦ by
        have hc : ∀ (m₁ m₂ : ℕ) (h12 : m₁ = m₂) (z : PowCell (NonDegTuple G) ℓ m₁)
            (h1 : (z.val i).1 = d) (h2 : ((h12 ▸ z : PowCell (NonDegTuple G) ℓ m₂).val i).1 = d),
            (h2 ▸ ((h12 ▸ z : PowCell (NonDegTuple G) ℓ m₂).val i).2 : NonDegTuple G d) =
              h1 ▸ (z.val i).2 := by
          rintro _ _ rfl _ _ _; rfl
        rw [hc _ _ hsum _ rfl (hall.2 i)]; rfl
      have hprod : (∏ i : ZMod ℓ, fvL (Finsupp.single ((hall.2 i) ▸
            ((hsum ▸ z0.shift
              (cyclicShiftPerm (if Even s then 1 else cyclicGrpGen ℓ))).val i).2) 1)) =
          fvL (Finsupp.single y 1) := by
        rw [Finset.prod_congr rfl fun i _ ↦ hval_i i, Finset.prod_const, Finset.card_univ,
          ZMod.card, ZMod.pow_card]
      exact congrArg (steenrodConst ℓ d • ·) hprod
    exact hmain (s + (ℓ - 1) * d - s) (s + ℓ * d - (s + (ℓ - 1) * d)) (by omega) hsub.symm x
      (by omega)
  · intro a _ hne
    have has : a.val ≠ s := fun h ↦ hne (Fin.ext h)
    rw [map_list_sum, List.map_map]
    refine List.sum_eq_zero fun u hu ↦ ?_
    rcases List.mem_map.mp hu with ⟨uv, _, rfl⟩
    simp only [Function.comp_apply]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [← Finsupp.smul_single_one, map_smul, hL_single]
    unfold wreathPowerVal; rw [dite_eq_right (fun h ↦ has h.1), smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end DiagSliceProj

end PaperLib.Algebra.KTheory.QuillenFiniteField
