/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlWreathCohom
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.ChangeOfGroups

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Homology.ShortComplex.Homology
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Homology.LinearYoneda

/-!
# Equivariant Diagonal Chain Map `P_D ⟶ res_D(P_W)`

Building on `GlWreathCohom`, this module assembles `wreathDiagTerm` into the augmentation-preserving
`(G × C_ℓ)`-equivariant chain map `wreathDiagChainMap : P_D ⟶ res_D(P_W)` computing
`res_D^W : H^*(G ≀ C_ℓ; k) ⟶ H^*(G × C_ℓ; k)` (`wreathDiagChainMap`, `wreathDiagChainMap_aug`).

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

/-! ### 1. Equivariant Diagonal Chain Map `P_D ⟶ res_D(P_W)` -/

section WreathDiagMap

variable (k : Type) [CommRing k]

private lemma powShiftLin_cycDiffOp_eq (G : Type) (ℓ : ℕ) [NeZero ℓ]
    (s n : ℕ) (q' v : CyclicGrp ℓ) (z : ((NormBar k G).pow ℓ).B n →₀ k) :
    (NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * v)) n
        (cycDiffOp (NormBar k G) ℓ s n z) =
      if Even s then
        (NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * (cyclicGrpGen ℓ * v))) n z -
          (NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * v)) n z
      else
        ∑ j ∈ Finset.range ℓ,
          (NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * (cyclicGrpGen ℓ ^ j * v))) n z := by
  simp_rw [cycDiffOp_eq]
  split_ifs with hs
  · rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub, ← BasisComplex.powShiftLin_mul,
      ← cyclicShiftPerm_mul, mul_assoc, mul_comm v (cyclicGrpGen ℓ)]
  · rw [LinearMap.coe_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← BasisComplex.powShiftLin_mul, ← cyclicShiftPerm_mul,
      mul_assoc, mul_comm v (cyclicGrpGen ℓ ^ j)]

private abbrev wreathDiagEmbed (G : Type) (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (a : Fin (n + 1)) (m : ℕ) (hm : m = n - a.val) (q'' : CyclicGrp ℓ) :
    (((NormBar k G).pow ℓ).B m →₀ k) →ₗ[k]
      CyclicTensorB ((NormBar k G).pow ℓ) ℓ n →₀ k :=
  Finsupp.linearCombination k fun y ↦ Finsupp.single ⟨a, (q'', hm ▸ y)⟩ (1 : k)

private lemma list_sum_map_sub {α M : Type} [AddCommGroup M] (l : List α) (f g : α → M) :
    (l.map f).sum - (l.map g).sum = (l.map fun u ↦ f u - g u).sum := by
  induction l with
  | nil => simp
  | cons u tl ih => simp only [List.map_cons, List.sum_cons, ← ih]; abel

private lemma list_sum_map_sum {α β M : Type} [AddCommMonoid M] (l : List α) (s : Finset β)
    (f : α → β → M) :
    (∑ j ∈ s, (l.map fun u ↦ f u j).sum) = (l.map fun u ↦ ∑ j ∈ s, f u j).sum := by
  induction l with
  | nil => simp
  | cons u tl ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private lemma wreathDiagEmbed_eq (G : Type) (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (a : Fin (n + 1)) (m : ℕ) (hm : m = n - a.val) (q'' : CyclicGrp ℓ)
    (z : ((NormBar k G).pow ℓ).B m →₀ k) :
    wreathDiagEmbed k G ℓ n a m hm q'' z =
      z.sum fun y c ↦ Finsupp.single ⟨a, (q'', hm ▸ y)⟩ c := by
  rw [Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun y _ ↦ by rw [Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma wreathShift_diff (G : Type) (ℓ : ℕ) [NeZero ℓ]
    (m₁ m₂ : ℕ) (h : m₁ = m₂ + 1) (σ : Equiv.Perm (ZMod ℓ))
    (z : ((NormBar k G).pow ℓ).B m₁ →₀ k) :
    ((NormBar k G).pow ℓ).diffLin m₂ (h ▸ (NormBar k G).powShiftLin ℓ σ m₁ z) =
      (NormBar k G).powShiftLin ℓ σ m₂ (((NormBar k G).pow ℓ).diffLin m₂ (h ▸ z)) := by
  subst h; exact BasisComplex.powShiftLin_comm (NormBar k G) ℓ σ m₂ z

private lemma wreathDiagTerm_diff_split (G : Type) (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (i : Fin (n + 2)) (q' : CyclicGrp ℓ) (x : (NormBar k G).B (n + 1 - i.val)) :
    (CyclicTensorBasis ((NormBar k G).pow ℓ) ℓ).diffLin n
      (wreathDiagTerm k G ℓ (n + 1) ⟨i, (q', x)⟩) =
      (∑ a : Fin (i.val + 1),
        let r := i.val - a.val
        let q := n + 1 - i.val
        ((cyclicDiagPairs ℓ a.val r).map fun uv ↦
          let z := (NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) (r + q)
            (normBarSteenrod k G ℓ r q x)
          if ha : 0 < a.val then
            if Even (a.val - 1) then
              wreathDiagEmbed k G ℓ n ⟨a.val - 1,
                by have : a.val < i.val + 1 := a.isLt; have : i.val < n + 2 := i.isLt; omega⟩
                (r + q) (by dsimp [r, q]; omega) (q' * (cyclicGrpGen ℓ * uv.1)) z -
              wreathDiagEmbed k G ℓ n ⟨a.val - 1,
                by have : a.val < i.val + 1 := a.isLt; have : i.val < n + 2 := i.isLt; omega⟩
                (r + q) (by dsimp [r, q]; omega) (q' * uv.1) z
            else
              ∑ j ∈ Finset.range ℓ,
                wreathDiagEmbed k G ℓ n ⟨a.val - 1,
                by have : a.val < i.val + 1 := a.isLt; have : i.val < n + 2 := i.isLt; omega⟩
                  (r + q) (by dsimp [r, q]; omega) (q' * (cyclicGrpGen ℓ ^ j * uv.1)) z
          else 0).sum) +
      (∑ a : Fin (i.val + 1),
        let r := i.val - a.val
        let q := n + 1 - i.val
        ((cyclicDiagPairs ℓ a.val r).map fun uv ↦
          let z := (NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) (r + q)
            (normBarSteenrod k G ℓ r q x)
          if hlt : a.val ≤ n then
            ((-1 : ℤ) ^ a.val) •
              wreathDiagEmbed k G ℓ n ⟨a.val, by omega⟩ (n - a.val) rfl (q' * uv.1)
                (((NormBar k G).pow ℓ).diffLin (n - a.val)
                  ((by dsimp [r, q]; omega : r + q = (n - a.val) + 1) ▸ z))
          else 0).sum) := by
  let embed := wreathDiagEmbed k G ℓ n
  have hembed_eq := wreathDiagEmbed_eq k G ℓ n
  have hdiff_split : ∀ (a : Fin (i.val + 1)) (uv : CyclicGrp ℓ × CyclicGrp ℓ),
      let r := i.val - a.val
      let q := n + 1 - i.val
      let z := (NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) (r + q)
        (normBarSteenrod k G ℓ r q x)
      (CyclicTensorBasis ((NormBar k G).pow ℓ) ℓ).diffLin n
          (z.sum fun y c ↦ Finsupp.single (⟨⟨a.val, by have := a.isLt; have := i.isLt; omega⟩,
            (q' * uv.1, (by dsimp [r, q]; omega : r + q = n + 1 - a.val) ▸ y)⟩ :
            CyclicTensorB ((NormBar k G).pow ℓ) ℓ (n + 1)) c) =
        (if ha : 0 < a.val then
          if Even (a.val - 1) then
            embed ⟨a.val - 1, by have := a.isLt; have := i.isLt; omega⟩ (r + q)
              (by dsimp [r, q]; omega) (q' * (cyclicGrpGen ℓ * uv.1)) z -
            embed ⟨a.val - 1, by have := a.isLt; have := i.isLt; omega⟩ (r + q)
              (by dsimp [r, q]; omega) (q' * uv.1) z
          else
            ∑ j ∈ Finset.range ℓ,
              embed ⟨a.val - 1, by have := a.isLt; have := i.isLt; omega⟩ (r + q)
                (by dsimp [r, q]; omega) (q' * (cyclicGrpGen ℓ ^ j * uv.1)) z
        else 0) +
        (if hlt : a.val ≤ n then
          ((-1 : ℤ) ^ a.val) •
            embed ⟨a.val, by omega⟩ (n - a.val) rfl (q' * uv.1)
              (((NormBar k G).pow ℓ).diffLin (n - a.val)
                ((by dsimp [r, q]; omega : r + q = (n - a.val) + 1) ▸ z))
        else 0) := by
    intro a uv r q z
    have ha_lt : a.val < n + 2 := by have := a.isLt; have := i.isLt; omega
    have hrq : r + q = n + 1 - a.val := by dsimp [r, q]; omega
    rw [Finsupp.sum, map_sum]
    have hterm : ∀ y ∈ z.support,
        (CyclicTensorBasis ((NormBar k G).pow ℓ) ℓ).diffLin n
          (Finsupp.single (⟨⟨a.val, ha_lt⟩, (q' * uv.1, hrq ▸ y)⟩ :
            CyclicTensorB ((NormBar k G).pow ℓ) ℓ (n + 1)) (z y)) =
        z y • cyclicTensorHoriz ((NormBar k G).pow ℓ) ℓ n ⟨⟨a.val, ha_lt⟩, (q' * uv.1, hrq ▸ y)⟩ +
        z y • cyclicTensorVert ((NormBar k G).pow ℓ) ℓ n
          ⟨⟨a.val, ha_lt⟩, (q' * uv.1, hrq ▸ y)⟩ := by
      intro y _
      rw [BasisComplex.diffLin_single, smul_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    · by_cases ha : 0 < a.val
      · rw [dite_eq_left ha]
        have hstepH : ∀ (y : ((NormBar k G).pow ℓ).B (r + q)),
            cyclicTensorHoriz ((NormBar k G).pow ℓ) ℓ n ⟨⟨a.val, ha_lt⟩, (q' * uv.1, hrq ▸ y)⟩ =
            if Even (a.val - 1) then
              Finsupp.single ⟨⟨a.val - 1, by omega⟩, (q' * (cyclicGrpGen ℓ * uv.1),
                (by dsimp [r, q]; omega : r + q = n - (a.val - 1)) ▸ y)⟩ 1 -
              Finsupp.single ⟨⟨a.val - 1, by omega⟩, (q' * uv.1,
                (by dsimp [r, q]; omega : r + q = n - (a.val - 1)) ▸ y)⟩ 1
            else
              ∑ j ∈ Finset.range ℓ,
                Finsupp.single ⟨⟨a.val - 1, by omega⟩, (q' * (cyclicGrpGen ℓ ^ j * uv.1),
                  (by dsimp [r, q]; omega : r + q = n - (a.val - 1)) ▸ y)⟩ 1 := by
          intro y
          simp_rw [cyclicTensorHoriz_eq]; rw [dite_eq_left ha]
          have hcast_y : ∀ (m₁ m₂ : ℕ) (h1 : m₁ = m₂) (h2 : m₂ = n - (a.val - 1))
              (h3 : m₁ = n - (a.val - 1)) (w : ((NormBar k G).pow ℓ).B m₁),
              (h2 ▸ (h1 ▸ w : ((NormBar k G).pow ℓ).B m₂)) = h3 ▸ w := by
            rintro _ _ rfl _ _ _; rfl
          split_ifs
          · rw [hcast_y _ _ hrq, mul_left_comm (cyclicGrpGen ℓ) q']
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hcast_y _ _ hrq, mul_left_comm (cyclicGrpGen ℓ ^ j) q']
        simp_rw [hstepH]
        split_ifs
        · dsimp only [embed]
          simp_rw [smul_sub, Finset.sum_sub_distrib, hembed_eq, Finsupp.sum,
            Finsupp.smul_single, smul_eq_mul, mul_one]
        · simp_rw [Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [embed]; rw [hembed_eq, Finsupp.sum]
          refine Finset.sum_congr rfl fun y _ ↦ by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      · rw [dite_eq_right ha]
        refine Finset.sum_eq_zero fun y _ ↦ by
          simp_rw [cyclicTensorHoriz_eq]; rw [dite_eq_right ha, smul_zero]
    · by_cases hlt : a.val ≤ n
      · rw [dite_eq_left hlt]
        have hpos : 0 < n + 1 - a.val := by omega
        have hstepV : ∀ (d : ℕ) (hd1 : r + q = d + 1) (hd2 : d = n - a.val),
            (∑ y ∈ z.support, z y • cyclicTensorVert ((NormBar k G).pow ℓ) ℓ n
              ⟨⟨a.val, ha_lt⟩, (q' * uv.1, hrq ▸ y)⟩) =
            ((-1 : ℤ) ^ a.val) • embed ⟨a.val, by omega⟩ d hd2 (q' * uv.1)
              (((NormBar k G).pow ℓ).diffLin d (hd1 ▸ z)) := by
          intro d hd1 hd2
          subst hd2
          have hcast_sum : ∀ (m : ℕ) (hm : m = (n - a.val) + 1) (hmn : m = n + 1 - a.val)
              (w : ((NormBar k G).pow ℓ).B m →₀ k),
              (w.sum fun y c ↦ c • cyclicTensorVert ((NormBar k G).pow ℓ) ℓ n
                ⟨⟨a.val, ha_lt⟩, (q' * uv.1, hmn ▸ y)⟩) =
              ((-1 : ℤ) ^ a.val) • embed ⟨a.val, by omega⟩ (n - a.val) rfl (q' * uv.1)
                (((NormBar k G).pow ℓ).diffLin (n - a.val) (hm ▸ w)) := by
            rintro _ rfl hmn w
            induction w using Finsupp.induction_linear with
            | zero => simp
            | add u₁ u₂ hu₁ hu₂ =>
              rw [map_add, map_add, smul_add, ← hu₁, ← hu₂]
              exact Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)
            | single y c =>
              rw [Finsupp.sum_single_index (by simp), BasisComplex.diffLin_single, map_smul,
                smul_comm ((-1 : ℤ) ^ a.val) c]
              congr 1
              simp_rw [cyclicTensorVert_eq]; rw [dite_eq_left hpos]; congr 1
              dsimp only [embed]; rw [hembed_eq]
              have hsub : n + 1 - a.val - 1 = n - a.val := by omega
              have hcast_d : ∀ (m : ℕ) (hm1 : m = n - a.val) (hm2 : n + 1 - a.val = m + 1),
                  (((NormBar k G).pow ℓ).diff m (hm2 ▸ (hmn ▸ y))).sum (fun y' c' ↦
                    Finsupp.single (⟨⟨a.val, by omega⟩, (q' * uv.1, hm1 ▸ y')⟩ :
                      CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) c') =
                  (((NormBar k G).pow ℓ).diff (n - a.val) y).sum fun y' c' ↦
                    Finsupp.single (⟨⟨a.val, by omega⟩, (q' * uv.1, y')⟩ :
                      CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) c' := by
                rintro _ rfl hm2
                have htr : ∀ {p q : ℕ} (h1 : p = q) (h2 : q = p)
                    (v : ((NormBar k G).pow ℓ).B p), h2 ▸ (h1 ▸ v) = v := by
                  rintro _ _ rfl _ _; rfl
                rw [htr hmn hm2 y]
              exact hcast_d (n + 1 - a.val - 1) hsub (by omega)
          exact hcast_sum (r + q) hd1 hrq z
        exact hstepV (n - a.val) (by dsimp [r, q]; omega) rfl
      · rw [dite_eq_right hlt]
        have hnot : ¬ 0 < n + 1 - a.val := by omega
        refine Finset.sum_eq_zero fun y _ ↦ by
          simp_rw [cyclicTensorVert_eq]; rw [dite_eq_right hnot, smul_zero]
  simp_rw [wreathDiagTerm_eq]
  rw [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only
  rw [map_list_sum, List.map_map]
  have hmap : List.map ((CyclicTensorBasis ((NormBar k G).pow ℓ) ℓ).diffLin n ∘ _)
      (cyclicDiagPairs ℓ a.val (i.val - a.val)) =
    (cyclicDiagPairs ℓ a.val (i.val - a.val)).map fun uv ↦ _ + _ :=
    List.map_congr_left fun uv _ ↦ hdiff_split a uv
  rw [hmap]
  induction (cyclicDiagPairs ℓ a.val (i.val - a.val)) with
  | nil => simp
  | cons uv l ih => simp only [List.map_cons, List.sum_cons, ih]; abel

private lemma wreathDiagTerm_bdry_step (G : Type) (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (i : Fin (n + 2)) (q' : CyclicGrp ℓ) (x : (NormBar k G).B (n + 1 - i.val))
    (i' : ℕ) (hi' : i.val = i' + 1) (a : Fin (i' + 1)) :
    let r' := i' - a.val
    let q := n + 1 - i.val
    have hr'q : r' + q = n - a.val := by have ha_lt := a.isLt; omega
    have ha_lt : a.val < n + 1 := by have ha_lt := a.isLt; omega
    let F : CyclicGrp ℓ → CyclicGrp ℓ → CyclicTensorB ((NormBar k G).pow ℓ) ℓ n →₀ k :=
      fun u v ↦ wreathDiagEmbed k G ℓ n ⟨a.val, ha_lt⟩ (r' + q) hr'q (q' * u)
        ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * v)) (r' + q)
          (normBarSteenrod k G ℓ r' q x))
    ((cyclicDiagPairs ℓ (a.val + 1) r').map fun uv ↦
      if Even a.val then F (cyclicGrpGen ℓ * uv.1) uv.2 - F uv.1 uv.2
      else ∑ j ∈ Finset.range ℓ, F (cyclicGrpGen ℓ ^ j * uv.1) uv.2).sum +
    ((-1 : ℤ) ^ a.val) • ((cyclicDiagPairs ℓ a.val (r' + 1)).map fun uv ↦
      wreathDiagEmbed k G ℓ n ⟨a.val, ha_lt⟩ (r' + q) hr'q (q' * uv.1)
        ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) (r' + q)
          (cycDiffOp (NormBar k G) ℓ r' (r' + q) (normBarSteenrod k G ℓ r' q x)))).sum =
    ((cyclicDiagPairs ℓ a.val r').map fun uv ↦
      if Even i' then F (cyclicGrpGen ℓ * uv.1) (cyclicGrpGen ℓ * uv.2) - F uv.1 uv.2
      else ∑ j ∈ Finset.range ℓ,
        F (cyclicGrpGen ℓ ^ j * uv.1) (cyclicGrpGen ℓ ^ j * uv.2)).sum := by
  intro r' q hr'q ha_lt F
  have har : a.val + r' = i' := by have := a.isLt; omega
  have hcb := cyclicDiag_bdry ℓ a.val r' F
  dsimp only at hcb
  rw [har] at hcb
  rw [← hcb]
  congr 1; congr 1; congr 1
  refine List.map_congr_left fun uv _ ↦ ?_
  rw [powShiftLin_cycDiffOp_eq]
  split_ifs <;> simp [F, map_sub, map_sum]

private lemma sum_fin_eq_of_eq {M : Type*} [AddCommMonoid M] {a b : ℕ} (h : a = b)
    (f : Fin a → M) (g : Fin b → M) (hfg : ∀ x : Fin a, f x = g ⟨x.val, h ▸ x.isLt⟩) :
    ∑ x : Fin a, f x = ∑ y : Fin b, g y := by
  subst h; exact Finset.sum_congr rfl fun x _ ↦ hfg x

private lemma wreathDiagTerm_comm_pos_H (G : Type) (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (i : Fin (n + 2)) (q' : CyclicGrp ℓ) (x : (NormBar k G).B (n + 1 - i.val))
    (i' : ℕ) (hi' : i.val = i' + 1) :
    let embed := wreathDiagEmbed k G ℓ n
    ((∑ a : Fin (i.val + 1),
        let r := i.val - a.val
        let q := n + 1 - i.val
        ((cyclicDiagPairs ℓ a.val r).map fun uv ↦
          let z := (NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) (r + q)
            (normBarSteenrod k G ℓ r q x)
          if ha : 0 < a.val then
            if Even (a.val - 1) then
              embed ⟨a.val - 1,
                by have : a.val < i.val + 1 := a.isLt; have : i.val < n + 2 := i.isLt; omega⟩
                (r + q) (by dsimp [r, q]; omega) (q' * (cyclicGrpGen ℓ * uv.1)) z -
              embed ⟨a.val - 1,
                by have : a.val < i.val + 1 := a.isLt; have : i.val < n + 2 := i.isLt; omega⟩
                (r + q) (by dsimp [r, q]; omega) (q' * uv.1) z
            else
              ∑ j ∈ Finset.range ℓ,
                embed ⟨a.val - 1,
                  by have : a.val < i.val + 1 := a.isLt; have : i.val < n + 2 := i.isLt; omega⟩
                  (r + q) (by dsimp [r, q]; omega) (q' * (cyclicGrpGen ℓ ^ j * uv.1)) z
          else 0).sum) =
      ∑ a : Fin (i' + 1),
        let r' := i' - a.val
        let q := n + 1 - i.val
        ((cyclicDiagPairs ℓ (a.val + 1) r').map fun uv ↦
          let z := (NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) (r' + q)
            (normBarSteenrod k G ℓ r' q x)
          if Even a.val then
            embed ⟨a.val,
              by have : a.val < i' + 1 := a.isLt; have : i.val < n + 2 := i.isLt; omega⟩
              (r' + q) (by dsimp [r', q]; omega) (q' * (cyclicGrpGen ℓ * uv.1)) z -
            embed ⟨a.val,
              by have : a.val < i' + 1 := a.isLt; have : i.val < n + 2 := i.isLt; omega⟩
              (r' + q) (by dsimp [r', q]; omega) (q' * uv.1) z
          else
            ∑ j ∈ Finset.range ℓ,
              embed ⟨a.val,
                by have : a.val < i' + 1 := a.isLt; have : i.val < n + 2 := i.isLt; omega⟩
                (r' + q) (by dsimp [r', q]; omega) (q' * (cyclicGrpGen ℓ ^ j * uv.1)) z).sum) ∧
    ((Finsupp.linearCombination k (wreathDiagTerm k G ℓ n))
        (cyclicTensorHoriz (NormBar k G) ℓ n ⟨i, (q', x)⟩) =
      ∑ a : Fin (i' + 1),
        let r' := i' - a.val
        let q := n + 1 - i.val
        have hr'q : r' + q = n - a.val := by
          have : a.val < i' + 1 := a.isLt; have : i.val < n + 2 := i.isLt; omega
        let F : CyclicGrp ℓ → CyclicGrp ℓ → CyclicTensorB ((NormBar k G).pow ℓ) ℓ n →₀ k :=
          fun u v ↦ embed ⟨a.val,
            by have : a.val < i' + 1 := a.isLt; have : i.val < n + 2 := i.isLt; omega⟩
            (r' + q) hr'q (q' * u)
            ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * v)) (r' + q)
              (normBarSteenrod k G ℓ r' q x))
        ((cyclicDiagPairs ℓ a.val r').map fun uv ↦
          if Even i' then F (cyclicGrpGen ℓ * uv.1) (cyclicGrpGen ℓ * uv.2) - F uv.1 uv.2
          else ∑ j ∈ Finset.range ℓ,
            F (cyclicGrpGen ℓ ^ j * uv.1) (cyclicGrpGen ℓ ^ j * uv.2)).sum) := by
  intro embed
  have hipos : 0 < i.val := by omega
  have _hi'_le : i' ≤ n := by have := i.isLt; omega
  have hembed_eq := wreathDiagEmbed_eq k G ℓ n
  constructor
  · have hreidx : ∀ (f : Fin (i.val + 1) → CyclicTensorB ((NormBar k G).pow ℓ) ℓ n →₀ k),
        (∑ a : Fin (i.val + 1), f a) =
          f ⟨0, by omega⟩ + ∑ a : Fin (i' + 1), f ⟨a.val + 1, by have := a.isLt; omega⟩ := by
      intro f
      rw [Fin.sum_univ_succ]
      exact congrArg (f ⟨0, by omega⟩ + ·) (sum_fin_eq_of_eq hi' _ _ fun _ ↦ rfl)
    rw [hreidx]
    rw [List.sum_eq_zero (fun v hv ↦ by
      rcases List.mem_map.mp hv with ⟨uv, _, rfl⟩
      dsimp only
      rw [dite_eq_right (Nat.lt_irrefl 0)]), zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsub : i.val - (a.val + 1) = i' - a.val := by omega
    have ha_lt : a.val < i' + 1 := a.isLt
    simp only [Nat.add_sub_cancel, Nat.succ_pos, ↓reduceDIte]
    have hsub_r : ∀ (r : ℕ) (hr : r = i' - a.val) (hrq : r + (n + 1 - i.val) = n - a.val),
        ((cyclicDiagPairs ℓ (a.val + 1) r).map fun uv ↦
          if Even a.val then
            embed ⟨a.val, by omega⟩ (r + (n + 1 - i.val)) hrq (q' * (cyclicGrpGen ℓ * uv.1))
              ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) (r + (n + 1 - i.val))
                (normBarSteenrod k G ℓ r (n + 1 - i.val) x)) -
            embed ⟨a.val, by omega⟩ (r + (n + 1 - i.val)) hrq (q' * uv.1)
              ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) (r + (n + 1 - i.val))
                (normBarSteenrod k G ℓ r (n + 1 - i.val) x))
          else
            ∑ j ∈ Finset.range ℓ,
              embed ⟨a.val, by omega⟩ (r + (n + 1 - i.val)) hrq (q' * (cyclicGrpGen ℓ ^ j * uv.1))
                ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) (r + (n + 1 - i.val))
                  (normBarSteenrod k G ℓ r (n + 1 - i.val) x))).sum =
        ((cyclicDiagPairs ℓ (a.val + 1) (i' - a.val)).map fun uv ↦
          if Even a.val then
            embed ⟨a.val, by omega⟩ ((i' - a.val) + (n + 1 - i.val)) (by dsimp only; omega)
              (q' * (cyclicGrpGen ℓ * uv.1))
              ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2))
                ((i' - a.val) + (n + 1 - i.val))
                (normBarSteenrod k G ℓ (i' - a.val) (n + 1 - i.val) x)) -
            embed ⟨a.val, by omega⟩ ((i' - a.val) + (n + 1 - i.val)) (by dsimp only; omega)
              (q' * uv.1)
              ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2))
                ((i' - a.val) + (n + 1 - i.val))
                (normBarSteenrod k G ℓ (i' - a.val) (n + 1 - i.val) x))
          else
            ∑ j ∈ Finset.range ℓ,
              embed ⟨a.val, by omega⟩ ((i' - a.val) + (n + 1 - i.val)) (by dsimp only; omega)
                (q' * (cyclicGrpGen ℓ ^ j * uv.1))
                ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2))
                  ((i' - a.val) + (n + 1 - i.val))
                  (normBarSteenrod k G ℓ (i' - a.val) (n + 1 - i.val) x))).sum := by
      rintro _ rfl _; rfl
    exact hsub_r (i.val - (a.val + 1)) hsub (by omega)
  · simp_rw [cyclicTensorHoriz_eq]
    rw [dite_eq_left hipos]
    have hsub_i : i.val - 1 = i' := by omega
    have hwd : ∀ q'' : CyclicGrp ℓ,
        wreathDiagTerm k G ℓ n
          ⟨⟨i.val - 1, by omega⟩, (q'', (by omega : n + 1 - i.val = n - (i.val - 1)) ▸ x)⟩ =
        ∑ a : Fin (i' + 1),
          let r' := i' - a.val
          let q := n + 1 - i.val
          have hr'q : r' + q = n - a.val := by have := a.isLt; omega
          ((cyclicDiagPairs ℓ a.val r').map fun uv ↦
            embed ⟨a.val, by have := a.isLt; omega⟩ (r' + q) hr'q (q'' * uv.1)
              ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q'' * uv.2)) (r' + q)
                (normBarSteenrod k G ℓ r' q x))).sum := fun q'' ↦ by
      simp_rw [wreathDiagTerm_eq]
      refine Finset.sum_nbij'
        (fun a : Fin (i.val - 1 + 1) ↦
          (⟨a.val, by have ha_lt : a.val < i.val - 1 + 1 := a.isLt; omega⟩ : Fin (i' + 1)))
        (fun a : Fin (i' + 1) ↦ (⟨a.val, by have := a.isLt; omega⟩ : Fin (i.val - 1 + 1)))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun a _ ↦ ?_
      dsimp only
      have ha_lt : a.val < i.val - 1 + 1 := a.isLt
      have _hi_lt : i.val < n + 2 := i.isLt
      have hr_eq : i.val - 1 - a.val = i' - a.val := by omega
      have hq_eq : n - (i.val - 1) = n + 1 - i.val := by omega
      have hr_sum : ∀ (r₁ r₂ : ℕ) (_hr : r₁ = r₂) (h1 : r₁ + (n - (i.val - 1)) = n - a.val)
          (h2 : r₂ + (n - (i.val - 1)) = n - a.val),
          ((cyclicDiagPairs ℓ a.val r₁).map fun uv ↦
            ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q'' * uv.2)) (r₁ + (n - (i.val - 1)))
              (normBarSteenrod k G ℓ r₁ (n - (i.val - 1)) (hq_eq.symm ▸ x))).sum fun w c ↦
                Finsupp.single (⟨⟨a.val, by omega⟩, (q'' * uv.1, h1 ▸ w)⟩ :
                  CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) c).sum =
          ((cyclicDiagPairs ℓ a.val r₂).map fun uv ↦
            ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q'' * uv.2)) (r₂ + (n - (i.val - 1)))
              (normBarSteenrod k G ℓ r₂ (n - (i.val - 1)) (hq_eq.symm ▸ x))).sum fun w c ↦
                Finsupp.single (⟨⟨a.val, by omega⟩, (q'' * uv.1, h2 ▸ w)⟩ :
                  CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) c).sum := by
        rintro _ _ rfl _ _; rfl
      rw [hr_sum (i.val - 1 - a.val) (i' - a.val) hr_eq _ (by omega)]
      congr 1
      refine List.map_congr_left fun uv _ ↦ ?_
      rw [hembed_eq]
      have hst : ∀ (q₁ q₂ : ℕ) (hq12 : q₁ = q₂) (h1 : i' - a.val + q₁ = n - a.val)
          (h2 : i' - a.val + q₂ = n - a.val) (y : NonDegTuple G q₁),
          ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q'' * uv.2)) (i' - a.val + q₂)
            (normBarSteenrod k G ℓ (i' - a.val) q₂ (hq12 ▸ y))).sum (fun w c ↦
              Finsupp.single (⟨⟨a.val, by omega⟩, (q'' * uv.1, h2 ▸ w)⟩ :
                CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) c) =
          ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q'' * uv.2)) (i' - a.val + q₁)
            (normBarSteenrod k G ℓ (i' - a.val) q₁ y)).sum fun w c ↦
              Finsupp.single (⟨⟨a.val, by omega⟩, (q'' * uv.1, h1 ▸ w)⟩ :
                CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) c := by
        rintro _ _ rfl _ _ _; rfl
      exact hst (n + 1 - i.val) (n - (i.val - 1)) hq_eq.symm (by omega) (by omega) x
    by_cases he : Even i'
    · have he' : Even (i.val - 1) := hsub_i.symm ▸ he
      rw [ite_eq_left he', map_sub, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, one_smul, one_smul, hwd, hwd, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [he, ↓reduceIte]
      have hmul : ∀ u v : CyclicGrp ℓ,
          cyclicGrpGen ℓ * q' * u = q' * (cyclicGrpGen ℓ * u) ∧
            cyclicGrpGen ℓ * q' * v = q' * (cyclicGrpGen ℓ * v) := fun u v ↦
        ⟨by rw [mul_comm (cyclicGrpGen ℓ) q', mul_assoc],
         by rw [mul_comm (cyclicGrpGen ℓ) q', mul_assoc]⟩
      rw [list_sum_map_sub]
      exact congrArg List.sum (List.map_congr_left fun uv _ ↦ by
        simp only [(hmul uv.1 uv.2).1, (hmul uv.1 uv.2).2])
    · have he' : ¬ Even (i.val - 1) := hsub_i.symm ▸ he
      rw [ite_eq_right he', map_sum]
      simp_rw [Finsupp.linearCombination_single, one_smul, hwd]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [he, ↓reduceIte]
      have hmul : ∀ (j : ℕ) (u v : CyclicGrp ℓ),
          cyclicGrpGen ℓ ^ j * q' * u = q' * (cyclicGrpGen ℓ ^ j * u) ∧
            cyclicGrpGen ℓ ^ j * q' * v = q' * (cyclicGrpGen ℓ ^ j * v) := fun j u v ↦
        ⟨by rw [mul_comm (cyclicGrpGen ℓ ^ j) q', mul_assoc],
         by rw [mul_comm (cyclicGrpGen ℓ ^ j) q', mul_assoc]⟩
      rw [list_sum_map_sum]
      exact congrArg List.sum (List.map_congr_left fun uv _ ↦
        Finset.sum_congr rfl fun j _ ↦ by
          simp only [(hmul j uv.1 uv.2).1, (hmul j uv.1 uv.2).2])

private lemma wreathDiagTerm_rhs_split (G : Type) (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (b : CyclicTensorB (NormBar k G) ℓ (n + 1)) :
    (Finsupp.linearCombination k (wreathDiagTerm k G ℓ n))
        ((CyclicTensorBasis (NormBar k G) ℓ).diff n b) =
      (Finsupp.linearCombination k (wreathDiagTerm k G ℓ n))
        (cyclicTensorHoriz (NormBar k G) ℓ n b) +
      (Finsupp.linearCombination k (wreathDiagTerm k G ℓ n))
        (cyclicTensorVert (NormBar k G) ℓ n b) := map_add _ _ _

private lemma wreathDiagTerm_comm_pos_top (G : Type) (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (i : Fin (n + 2)) (q' : CyclicGrp ℓ) (x : (NormBar k G).B (n + 1 - i.val))
    (i' : ℕ) (hi' : i.val = i' + 1) (hq0 : n + 1 - i.val = 0) :
    (CyclicTensorBasis ((NormBar k G).pow ℓ) ℓ).diffLin n
      (wreathDiagTerm k G ℓ (n + 1) ⟨i, (q', x)⟩) =
      (Finsupp.linearCombination k (wreathDiagTerm k G ℓ n))
        ((CyclicTensorBasis (NormBar k G) ℓ).diff n ⟨i, (q', x)⟩) := by
  let embed := wreathDiagEmbed k G ℓ n
  have hshift_diff := wreathShift_diff k G ℓ
  have hbdry_step := wreathDiagTerm_bdry_step k G ℓ n i q' x
  rw [wreathDiagTerm_diff_split, wreathDiagTerm_rhs_split]
  have _hi'_le : i' ≤ n := by have := i.isLt; omega
  obtain ⟨hH_L, hH_R⟩ := wreathDiagTerm_comm_pos_H k G ℓ n i q' x i' hi'
  have hV_R : (Finsupp.linearCombination k (wreathDiagTerm k G ℓ n))
      (cyclicTensorVert (NormBar k G) ℓ n ⟨i, (q', x)⟩) = 0 := by
    simp_rw [cyclicTensorVert_eq]; rw [dite_eq_right (by omega), map_zero]
  rw [hH_L, hH_R, hV_R, add_zero]
  -- Split `∂_V^W` via `a = Fin.last (i' + 1)` (gives `0`) and `a : Fin (i' + 1)`
  have hV_L : (∑ a : Fin (i.val + 1),
      let r := i.val - a.val
      let q := n + 1 - i.val
      ((cyclicDiagPairs ℓ a.val r).map fun uv ↦
        let z := (NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) (r + q)
          (normBarSteenrod k G ℓ r q x)
        if hlt : a.val ≤ n then
          ((-1 : ℤ) ^ a.val) •
            embed ⟨a.val, by omega⟩ (n - a.val) rfl (q' * uv.1)
              (((NormBar k G).pow ℓ).diffLin (n - a.val)
                ((by dsimp [r, q]; omega : r + q = (n - a.val) + 1) ▸ z))
        else 0).sum) =
      ∑ a : Fin (i' + 1),
        let r' := i' - a.val
        let q := n + 1 - i.val
        ((-1 : ℤ) ^ a.val) • ((cyclicDiagPairs ℓ a.val (r' + 1)).map fun uv ↦
          embed ⟨a.val, by have := a.isLt; omega⟩ (r' + q) (by dsimp [r', q]; omega)
            (q' * uv.1)
            ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) (r' + q)
              (cycDiffOp (NormBar k G) ℓ r' (r' + q)
                (normBarSteenrod k G ℓ r' q x)))).sum := by
    have hreidx : ∀ (f : Fin (i.val + 1) → CyclicTensorB ((NormBar k G).pow ℓ) ℓ n →₀ k),
        (∑ a : Fin (i.val + 1), f a) =
          (∑ a : Fin (i' + 1), f ⟨a.val, by have := a.isLt; omega⟩) +
            f ⟨i.val, by omega⟩ := by
      intro f
      rw [Fin.sum_univ_castSucc]
      exact congrArg (· + f ⟨i.val, by omega⟩) (sum_fin_eq_of_eq hi' _ _ fun _ ↦ rfl)
    rw [hreidx]
    have hnot : ¬ i.val ≤ n := by omega
    rw [List.sum_eq_zero (fun v hv ↦ by
      rcases List.mem_map.mp hv with ⟨uv, _, rfl⟩
      dsimp only
      rw [dite_eq_right hnot]), add_zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hle : a.val ≤ n := by have := a.isLt; omega
    have hr_eq : i.val - a.val = (i' - a.val) + 1 := by have := a.isLt; omega
    dsimp only
    have hsub_r : ∀ (r : ℕ) (hr : r = (i' - a.val) + 1)
        (hrq : r + (n + 1 - i.val) = (n - a.val) + 1),
        ((cyclicDiagPairs ℓ a.val r).map fun uv ↦
          if _hlt : a.val ≤ n then
            ((-1 : ℤ) ^ a.val) •
              embed ⟨a.val, by omega⟩ (n - a.val) rfl (q' * uv.1)
                (((NormBar k G).pow ℓ).diffLin (n - a.val)
                  (hrq ▸ (NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2))
                    (r + (n + 1 - i.val)) (normBarSteenrod k G ℓ r (n + 1 - i.val) x)))
          else 0).sum =
        ((cyclicDiagPairs ℓ a.val ((i' - a.val) + 1)).map fun uv ↦
          if _hlt : a.val ≤ n then
            ((-1 : ℤ) ^ a.val) •
              embed ⟨a.val, by omega⟩ (n - a.val) rfl (q' * uv.1)
                (((NormBar k G).pow ℓ).diffLin (n - a.val)
                  ((by omega : ((i' - a.val) + 1) + (n + 1 - i.val) = (n - a.val) + 1) ▸
                    (NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2))
                      (((i' - a.val) + 1) + (n + 1 - i.val))
                      (normBarSteenrod k G ℓ ((i' - a.val) + 1) (n + 1 - i.val) x)))
          else 0).sum := by rintro _ rfl _; rfl
    rw [hsub_r (i.val - a.val) hr_eq (by have _ha_lt := a.isLt; have _hi_lt := i.isLt; omega),
      List.smul_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun uv _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [dite_eq_left hle]; congr 1
    rw [hshift_diff]
    have hzero_deg : ∀ (q : ℕ) (_hq : q = 0) (y : NonDegTuple G q)
        (h1 : (i' - a.val) + 1 + q = (n - a.val) + 1) (h2 : (i' - a.val) + q = n - a.val),
        embed ⟨a.val, by omega⟩ (n - a.val) rfl (q' * uv.1)
          ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) (n - a.val)
            (((NormBar k G).pow ℓ).diffLin (n - a.val)
              (h1 ▸ normBarSteenrod k G ℓ ((i' - a.val) + 1) q y))) =
        embed ⟨a.val, by omega⟩ ((i' - a.val) + q) h2 (q' * uv.1)
          ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) ((i' - a.val) + q)
            (cycDiffOp (NormBar k G) ℓ (i' - a.val) ((i' - a.val) + q)
              (normBarSteenrod k G ℓ (i' - a.val) q y))) := by
      rintro _ rfl y h1 h2
      have hna : n - a.val = i' - a.val := by omega
      have hstep' : ∀ (m : ℕ) (hm : m = i' - a.val)
          (h1' : (i' - a.val) + 1 + 0 = m + 1) (_h2' : (i' - a.val) + 0 = m),
          embed ⟨a.val, by omega⟩ m (by dsimp only; omega) (q' * uv.1)
            ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) m
              (((NormBar k G).pow ℓ).diffLin m
                (h1' ▸ normBarSteenrod k G ℓ ((i' - a.val) + 1) 0 y))) =
          embed ⟨a.val, by omega⟩ ((i' - a.val) + 0) (by dsimp only; omega) (q' * uv.1)
            ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) ((i' - a.val) + 0)
              (cycDiffOp (NormBar k G) ℓ (i' - a.val) ((i' - a.val) + 0)
                (normBarSteenrod k G ℓ (i' - a.val) 0 y))) := by
        rintro _ rfl h1' _h2'
        exact congrArg (fun u ↦ embed ⟨a.val, by omega⟩ (i' - a.val) (by dsimp only; omega)
          (q' * uv.1) ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) (i' - a.val) u))
          (normBarSteenrod_diff_zero_deg k G ℓ (i' - a.val) y)
      exact hstep' (n - a.val) hna h1 h2
    exact hzero_deg (n + 1 - i.val) hq0 x _ _
  rw [hV_L, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only [embed]
  exact hbdry_step i' hi' a

private lemma wreathDiagTerm_comm_pos_mid_VR (G : Type) (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (i : Fin (n + 2)) (q' : CyclicGrp ℓ) (x : (NormBar k G).B (n + 1 - i.val))
    (q₀ : ℕ) (hq₀ : n + 1 - i.val = q₀ + 1) :
    (Finsupp.linearCombination k (wreathDiagTerm k G ℓ n))
      (cyclicTensorVert (NormBar k G) ℓ n ⟨i, (q', x)⟩) =
      ((-1 : ℤ) ^ i.val) •
        ∑ a : Fin (i.val + 1),
          let r := i.val - a.val
          ((cyclicDiagPairs ℓ a.val r).map fun uv ↦
            wreathDiagEmbed k G ℓ n ⟨a.val, by have := a.isLt; omega⟩ (r + q₀)
              (by dsimp [r]; omega) (q' * uv.1)
              ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) (r + q₀)
                ((Finsupp.linearCombination k (normBarSteenrod k G ℓ r q₀))
                  ((NormBar k G).diff q₀ (hq₀ ▸ x))))).sum := by
  let embed := wreathDiagEmbed k G ℓ n
  have hembed_eq := wreathDiagEmbed_eq k G ℓ n
  have hqpos : 0 < n + 1 - i.val := by omega
  have hi_le : i.val ≤ n := by omega
  simp_rw [cyclicTensorVert_eq]
  rw [dite_eq_left hqpos, map_zsmul]; congr 1
  rw [map_finsuppSum]
  have hstep_v : ∀ (m : ℕ) (hm1 : n + 1 - i.val = m + 1) (hm2 : m = n - i.val)
      (hm3 : m = q₀) (u : NonDegTuple G m →₀ k),
      (u.sum fun y c ↦ (Finsupp.linearCombination k (wreathDiagTerm k G ℓ n))
        (Finsupp.single (⟨⟨i.val, by omega⟩, (q', hm2 ▸ y)⟩ :
          CyclicTensorB (NormBar k G) ℓ n) c)) =
      ∑ a : Fin (i.val + 1),
        let r := i.val - a.val
        ((cyclicDiagPairs ℓ a.val r).map fun uv ↦
          embed ⟨a.val, by have := a.isLt; omega⟩ (r + q₀) (by dsimp [r]; omega) (q' * uv.1)
            ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) (r + q₀)
              ((Finsupp.linearCombination k (normBarSteenrod k G ℓ r q₀))
                (hm3 ▸ u)))).sum := by
    rintro m _ hm2 rfl u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ hu₁ hu₂ =>
      rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by simp [Finsupp.single_add]),
        hu₁, hu₂, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only
      have hlsum : ∀ (l : List (CyclicGrp ℓ × CyclicGrp ℓ))
          (f g : CyclicGrp ℓ × CyclicGrp ℓ → CyclicTensorB ((NormBar k G).pow ℓ) ℓ n →₀ k),
          (l.map f).sum + (l.map g).sum = (l.map fun uv ↦ f uv + g uv).sum := by
        intro l f g; induction l with
        | nil => simp
        | cons uv tl ih => simp only [List.map_cons, List.sum_cons, ← ih]; abel
      rw [hlsum]
      exact congrArg List.sum (List.map_congr_left fun uv _ ↦ by
        rw [map_add, map_add, map_add])
    | single y c =>
      rw [Finsupp.sum_single_index (by simp), Finsupp.linearCombination_single]
      simp_rw [wreathDiagTerm_eq]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have ha_lt : a.val ≤ i.val := Nat.le_of_lt_succ a.isLt
      have _hi_lt : i.val ≤ n + 1 := Nat.le_of_lt_succ i.isLt
      rw [List.smul_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun uv _ ↦ ?_
      dsimp only [Function.comp_apply, embed]
      rw [Finsupp.linearCombination_single, map_smul, map_smul, hembed_eq]
      have hcast_y : ∀ (q'' : ℕ) (hq' : m = q'') (h1 : i.val - a.val + q'' = n - a.val)
          (h2 : i.val - a.val + m = n - a.val),
          c • ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) (i.val - a.val + q'')
            (normBarSteenrod k G ℓ (i.val - a.val) q'' (hq' ▸ y))).sum (fun w c' ↦
              Finsupp.single (⟨⟨a.val, by omega⟩, (q' * uv.1, h1 ▸ w)⟩ :
                CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) c') =
          c • ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) (i.val - a.val + m)
            (normBarSteenrod k G ℓ (i.val - a.val) m y)).sum fun w c' ↦
              Finsupp.single (⟨⟨a.val, by omega⟩, (q' * uv.1, h2 ▸ w)⟩ :
                CyclicTensorB ((NormBar k G).pow ℓ) ℓ n) c' := by
        rintro _ rfl _ _; rfl
      rw [hcast_y (n - i.val) hm2 (by omega) (by omega), ← hembed_eq, ← map_smul, ← map_smul]
  have hdiff_cast : ∀ (m : ℕ) (hm : m = q₀ + 1) (z : NonDegTuple G m),
      (by omega : m - 1 = q₀) ▸
        (normBarDiff k G (m - 1) ((by omega : m = m - 1 + 1) ▸ z)) =
      normBarDiff k G q₀ (hm ▸ z) := by rintro _ rfl _; rfl
  rw [← hdiff_cast (n + 1 - i.val) hq₀ x]
  exact hstep_v (n + 1 - i.val - 1) (by omega) (by omega) (by omega) _

private lemma wreathDiagTerm_comm_pos_mid_VL (G : Type) (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (i : Fin (n + 2)) (q' : CyclicGrp ℓ) (x : (NormBar k G).B (n + 1 - i.val))
    (i' : ℕ) (hi' : i.val = i' + 1) (q₀ : ℕ) (hq₀ : n + 1 - i.val = q₀ + 1) :
    (∑ a : Fin (i.val + 1),
      let r := i.val - a.val
      let q := n + 1 - i.val
      ((cyclicDiagPairs ℓ a.val r).map fun uv ↦
        let z := (NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) (r + q)
          (normBarSteenrod k G ℓ r q x)
        if hlt : a.val ≤ n then
          ((-1 : ℤ) ^ a.val) •
            wreathDiagEmbed k G ℓ n ⟨a.val, by omega⟩ (n - a.val) rfl (q' * uv.1)
              (((NormBar k G).pow ℓ).diffLin (n - a.val)
                ((by dsimp [r, q]; omega : r + q = (n - a.val) + 1) ▸ z))
        else 0).sum) =
      (∑ a : Fin (i' + 1),
        let r' := i' - a.val
        let q := n + 1 - i.val
        ((-1 : ℤ) ^ a.val) • ((cyclicDiagPairs ℓ a.val (r' + 1)).map fun uv ↦
          wreathDiagEmbed k G ℓ n ⟨a.val, by have := a.isLt; omega⟩ (r' + q)
            (by dsimp [r', q]; omega) (q' * uv.1)
            ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) (r' + q)
              (cycDiffOp (NormBar k G) ℓ r' (r' + q)
                (normBarSteenrod k G ℓ r' q x)))).sum) +
      ((-1 : ℤ) ^ i.val) •
        ∑ a : Fin (i.val + 1),
          let r := i.val - a.val
          ((cyclicDiagPairs ℓ a.val r).map fun uv ↦
            wreathDiagEmbed k G ℓ n ⟨a.val, by have := a.isLt; omega⟩ (r + q₀)
              (by dsimp [r]; omega) (q' * uv.1)
              ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) (r + q₀)
                ((Finsupp.linearCombination k (normBarSteenrod k G ℓ r q₀))
                  ((NormBar k G).diff q₀ (hq₀ ▸ x))))).sum := by
  let embed := wreathDiagEmbed k G ℓ n
  have hshift_diff := wreathShift_diff k G ℓ
  have hi_le : i.val ≤ n := by omega
  have hreidx : ∀ (f : Fin (i.val + 1) → CyclicTensorB ((NormBar k G).pow ℓ) ℓ n →₀ k),
      (∑ a : Fin (i.val + 1), f a) =
        (∑ a : Fin (i' + 1), f ⟨a.val, by have := a.isLt; omega⟩) +
          f ⟨i.val, by omega⟩ := by
    intro f
    rw [Fin.sum_univ_castSucc]
    congr 1
    refine Finset.sum_nbij'
      (fun a : Fin i.val ↦ (⟨a.val, by have := a.isLt; omega⟩ : Fin (i' + 1)))
      (fun a : Fin (i' + 1) ↦ (⟨a.val, by have := a.isLt; omega⟩ : Fin i.val))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [hreidx, hreidx (fun a ↦ _), smul_add, ← add_assoc]
  congr 1
  · rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have ha_lt : a.val ≤ i' := Nat.le_of_lt_succ a.isLt
    have _hi_lt : i.val ≤ n + 1 := Nat.le_of_lt_succ i.isLt
    have hle : a.val ≤ n := by omega
    have hr_eq : i.val - a.val = (i' - a.val) + 1 := by omega
    dsimp only
    have hsub_r : ∀ (r : ℕ) (hr : r = (i' - a.val) + 1)
        (hrq : r + (n + 1 - i.val) = (n - a.val) + 1),
        ((cyclicDiagPairs ℓ a.val r).map fun uv ↦
          if _hlt : a.val ≤ n then
            ((-1 : ℤ) ^ a.val) •
              embed ⟨a.val, by omega⟩ (n - a.val) rfl (q' * uv.1)
                (((NormBar k G).pow ℓ).diffLin (n - a.val)
                  (hrq ▸ (NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2))
                    (r + (n + 1 - i.val)) (normBarSteenrod k G ℓ r (n + 1 - i.val) x)))
          else 0).sum =
        ((cyclicDiagPairs ℓ a.val ((i' - a.val) + 1)).map fun uv ↦
          if _hlt : a.val ≤ n then
            ((-1 : ℤ) ^ a.val) •
              embed ⟨a.val, by omega⟩ (n - a.val) rfl (q' * uv.1)
                (((NormBar k G).pow ℓ).diffLin (n - a.val)
                  ((by omega : ((i' - a.val) + 1) + (n + 1 - i.val) = (n - a.val) + 1) ▸
                    (NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2))
                      (((i' - a.val) + 1) + (n + 1 - i.val))
                      (normBarSteenrod k G ℓ ((i' - a.val) + 1) (n + 1 - i.val) x)))
          else 0).sum := by rintro _ rfl _; rfl
    have hsub_r2 : ∀ (r : ℕ) (hr : r = (i' - a.val) + 1) (hrq : r + q₀ = n - a.val),
        ((cyclicDiagPairs ℓ a.val r).map fun uv ↦
          embed ⟨a.val, by omega⟩ (r + q₀) hrq (q' * uv.1)
            ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) (r + q₀)
              ((Finsupp.linearCombination k (normBarSteenrod k G ℓ r q₀))
                ((NormBar k G).diff q₀ (hq₀ ▸ x))))).sum =
        ((cyclicDiagPairs ℓ a.val ((i' - a.val) + 1)).map fun uv ↦
          embed ⟨a.val, by omega⟩ (((i' - a.val) + 1) + q₀) (by dsimp only; omega) (q' * uv.1)
            ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2))
              (((i' - a.val) + 1) + q₀)
              ((Finsupp.linearCombination k (normBarSteenrod k G ℓ ((i' - a.val) + 1) q₀))
                ((NormBar k G).diff q₀ (hq₀ ▸ x))))).sum := by rintro _ rfl _; rfl
    rw [hsub_r (i.val - a.val) hr_eq (by omega), hsub_r2 (i.val - a.val) hr_eq (by omega),
      List.smul_sum, List.smul_sum, List.map_map, List.map_map]
    have hpair : ∀ uv : CyclicGrp ℓ × CyclicGrp ℓ,
        (if _hlt : a.val ≤ n then
          ((-1 : ℤ) ^ a.val) •
            embed ⟨a.val, by omega⟩ (n - a.val) rfl (q' * uv.1)
              (((NormBar k G).pow ℓ).diffLin (n - a.val)
                ((by omega : ((i' - a.val) + 1) + (n + 1 - i.val) = (n - a.val) + 1) ▸
                  (NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2))
                    (((i' - a.val) + 1) + (n + 1 - i.val))
                    (normBarSteenrod k G ℓ ((i' - a.val) + 1) (n + 1 - i.val) x)))
        else 0) =
        ((-1 : ℤ) ^ a.val) •
          embed ⟨a.val, by omega⟩ ((i' - a.val) + (n + 1 - i.val))
            (by dsimp only; omega) (q' * uv.1)
            ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2))
              ((i' - a.val) + (n + 1 - i.val))
              (cycDiffOp (NormBar k G) ℓ (i' - a.val) ((i' - a.val) + (n + 1 - i.val))
                (normBarSteenrod k G ℓ (i' - a.val) (n + 1 - i.val) x))) +
        ((-1 : ℤ) ^ i.val) •
          embed ⟨a.val, by omega⟩ (((i' - a.val) + 1) + q₀)
            (by dsimp only; omega) (q' * uv.1)
            ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2))
              (((i' - a.val) + 1) + q₀)
              ((Finsupp.linearCombination k (normBarSteenrod k G ℓ ((i' - a.val) + 1) q₀))
                ((NormBar k G).diff q₀ (hq₀ ▸ x)))) := fun uv ↦ by
      rw [dite_eq_left hle, hshift_diff]
      have hstep' : ∀ (q : ℕ) (hq : q = q₀ + 1) (y : NonDegTuple G q)
          (m : ℕ) (hm : m = (i' - a.val) + q₀ + 1) (hmn : m = n - a.val),
          ((-1 : ℤ) ^ a.val) •
            embed ⟨a.val, by omega⟩ m hmn (q' * uv.1)
              ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) m
                (((NormBar k G).pow ℓ).diffLin m
                  ((by omega : ((i' - a.val) + 1) + q = m + 1) ▸
                    normBarSteenrod k G ℓ ((i' - a.val) + 1) q y))) =
          ((-1 : ℤ) ^ a.val) •
            embed ⟨a.val, by omega⟩ ((i' - a.val) + q) (by dsimp only; omega) (q' * uv.1)
              ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) ((i' - a.val) + q)
                (cycDiffOp (NormBar k G) ℓ (i' - a.val) ((i' - a.val) + q)
                  (normBarSteenrod k G ℓ (i' - a.val) q y))) +
          ((-1 : ℤ) ^ i.val) •
            embed ⟨a.val, by omega⟩ (((i' - a.val) + 1) + q₀) (by dsimp only; omega) (q' * uv.1)
              ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2))
                (((i' - a.val) + 1) + q₀)
                ((Finsupp.linearCombination k (normBarSteenrod k G ℓ ((i' - a.val) + 1) q₀))
                  ((NormBar k G).diff q₀ (hq ▸ y)))) := by
        rintro _ rfl y _ rfl hmn
        rw [normBarSteenrod_diff_succ k G ℓ (i' - a.val) q₀ y, map_add, map_zsmul,
          map_add, map_zsmul, smul_add, ← mul_zsmul, ← pow_add,
          show a.val + ((i' - a.val) + 1) = i.val by omega]
        have hsc : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (h1 : d₁ = n - a.val) (h2 : d₂ = n - a.val)
            (w : ((NormBar k G).pow ℓ).B d₁ →₀ k),
            embed ⟨a.val, by omega⟩ d₂ h2 (q' * uv.1)
              ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) d₂ (h ▸ w)) =
            embed ⟨a.val, by omega⟩ d₁ h1 (q' * uv.1)
              ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) d₁ w) := by
          rintro _ _ rfl _ _ _; rfl
        refine congrArg₂ (· + ·) ?_ ?_
        · congr 1
        · congr 1
          exact hsc (by omega) (by omega) hmn _
      exact hstep' (n + 1 - i.val) hq₀ x (n - a.val) (by omega) rfl
    have hsplit_list : ∀ (l : List (CyclicGrp ℓ × CyclicGrp ℓ))
        (f g : CyclicGrp ℓ × CyclicGrp ℓ → CyclicTensorB ((NormBar k G).pow ℓ) ℓ n →₀ k),
        (l.map fun uv ↦ f uv + g uv).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g
      induction l with
      | nil => simp
      | cons uv l ih => simp only [List.map_cons, List.sum_cons, ih]; abel
    rw [← hsplit_list]
    exact congrArg List.sum (List.map_congr_left fun uv _ ↦ hpair uv)
  · dsimp only
    rw [List.smul_sum, List.map_map]
    have hsub0 : ∀ (r : ℕ) (_hr : r = 0) (hrq : r + (n + 1 - i.val) = (n - i.val) + 1)
        (h0q : r + q₀ = n - i.val),
        ((cyclicDiagPairs ℓ i.val r).map fun uv ↦
          if _hlt : i.val ≤ n then
            ((-1 : ℤ) ^ i.val) •
              embed ⟨i.val, by omega⟩ (n - i.val) rfl (q' * uv.1)
                (((NormBar k G).pow ℓ).diffLin (n - i.val)
                  (hrq ▸ (NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2))
                    (r + (n + 1 - i.val)) (normBarSteenrod k G ℓ r (n + 1 - i.val) x)))
          else 0).sum =
        ((cyclicDiagPairs ℓ i.val r).map fun uv ↦
          ((-1 : ℤ) ^ i.val) •
            embed ⟨i.val, by omega⟩ (r + q₀) h0q (q' * uv.1)
              ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) (r + q₀)
                ((Finsupp.linearCombination k (normBarSteenrod k G ℓ r q₀))
                  ((NormBar k G).diff q₀ (hq₀ ▸ x))))).sum := by
      rintro _ rfl _ _
      congr 1
      refine List.map_congr_left fun uv _ ↦ ?_
      rw [dite_eq_left hi_le, hshift_diff]
      congr 1
      have hstep0 : ∀ (q : ℕ) (hq : q = q₀ + 1) (y : NonDegTuple G q)
          (m : ℕ) (hm : m = q₀) (hmn : m = n - i.val),
          embed ⟨i.val, by omega⟩ m hmn (q' * uv.1)
            ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) m
              (((NormBar k G).pow ℓ).diffLin m
                ((by omega : 0 + q = m + 1) ▸ normBarSteenrod k G ℓ 0 q y))) =
          embed ⟨i.val, by omega⟩ (0 + q₀) (by dsimp only; omega) (q' * uv.1)
            ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) (0 + q₀)
              ((Finsupp.linearCombination k (normBarSteenrod k G ℓ 0 q₀))
                ((NormBar k G).diff q₀ (hq ▸ y)))) := by
        rintro _ rfl y m rfl hmn
        have hnorm := normBarSteenrod_diff_zero k G ℓ m y
        have hsc : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (h1 : d₁ = n - i.val) (h2 : d₂ = n - i.val)
            (w : ((NormBar k G).pow ℓ).B d₁ →₀ k),
            embed ⟨i.val, by omega⟩ d₂ h2 (q' * uv.1)
              ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) d₂ (h ▸ w)) =
            embed ⟨i.val, by omega⟩ d₁ h1 (q' * uv.1)
              ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) d₁ w) := by
          rintro _ _ rfl _ _ _; rfl
        rw [hnorm]
        exact hsc (zero_add m) (by omega) hmn _
      exact hstep0 (n + 1 - i.val) hq₀ x (n - i.val) (by omega) rfl
    exact hsub0 (i.val - i.val) (Nat.sub_self i.val) (by omega) (by omega)

private lemma wreathDiagTerm_comm_pos_mid (G : Type) (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (i : Fin (n + 2)) (q' : CyclicGrp ℓ) (x : (NormBar k G).B (n + 1 - i.val))
    (i' : ℕ) (hi' : i.val = i' + 1) (hqpos : 0 < n + 1 - i.val) :
    (CyclicTensorBasis ((NormBar k G).pow ℓ) ℓ).diffLin n
      (wreathDiagTerm k G ℓ (n + 1) ⟨i, (q', x)⟩) =
      (Finsupp.linearCombination k (wreathDiagTerm k G ℓ n))
        ((CyclicTensorBasis (NormBar k G) ℓ).diff n ⟨i, (q', x)⟩) := by
  have hbdry_step := wreathDiagTerm_bdry_step k G ℓ n i q' x
  rw [wreathDiagTerm_diff_split, wreathDiagTerm_rhs_split]
  obtain ⟨hH_L, hH_R⟩ := wreathDiagTerm_comm_pos_H k G ℓ n i q' x i' hi'
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, n + 1 - i.val = q₀ + 1 := ⟨n + 1 - i.val - 1, by omega⟩
  have hV_R := wreathDiagTerm_comm_pos_mid_VR k G ℓ n i q' x q₀ hq₀
  have hV_L := wreathDiagTerm_comm_pos_mid_VL k G ℓ n i q' x i' hi' q₀ hq₀
  rw [hH_L, hH_R, hV_L, hV_R, ← add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact hbdry_step i' hi' a

private lemma wreathDiagTerm_comm_zero (G : Type) (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (i : Fin (n + 2)) (q' : CyclicGrp ℓ) (x : (NormBar k G).B (n + 1 - i.val)) (hi0 : i.val = 0) :
    (CyclicTensorBasis ((NormBar k G).pow ℓ) ℓ).diffLin n
      (wreathDiagTerm k G ℓ (n + 1) ⟨i, (q', x)⟩) =
      (Finsupp.linearCombination k (wreathDiagTerm k G ℓ n))
        ((CyclicTensorBasis (NormBar k G) ℓ).diff n ⟨i, (q', x)⟩) := by
  let embed := wreathDiagEmbed k G ℓ n
  have hembed_eq := wreathDiagEmbed_eq k G ℓ n
  have hshift_diff := wreathShift_diff k G ℓ
  rw [wreathDiagTerm_diff_split, wreathDiagTerm_rhs_split]
  rw [Finset.sum_eq_zero fun a _ ↦ List.sum_eq_zero fun v hv ↦ by
    rcases List.mem_map.mp hv with ⟨uv, _, rfl⟩
    have ha0 : ¬ 0 < a.val := by have := a.isLt; omega
    simp [ha0]]
  have hH_R : (Finsupp.linearCombination k (wreathDiagTerm k G ℓ n))
      (cyclicTensorHoriz (NormBar k G) ℓ n ⟨i, (q', x)⟩) = 0 := by
    simp_rw [cyclicTensorHoriz_eq]; rw [dite_eq_right (by omega), map_zero]
  rw [hH_R, zero_add, zero_add]
  have h1 : Finset.univ = ({⟨0, by omega⟩} : Finset (Fin (i.val + 1))) := by
    ext a; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; have := a.isLt; omega
  rw [h1, Finset.sum_singleton]
  dsimp only
  simp only [Nat.zero_le, ↓reduceDIte, pow_zero, one_zsmul]
  have hsub0 : i.val - 0 = 0 := by omega
  have hq_eq : n + 1 - i.val = n + 1 := by omega
  have hV_R : (Finsupp.linearCombination k (wreathDiagTerm k G ℓ n))
      (cyclicTensorVert (NormBar k G) ℓ n ⟨i, (q', x)⟩) =
      embed ⟨0, Nat.zero_lt_succ n⟩ n rfl q'
        ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm q') n
          ((zero_add n) ▸
            (Finsupp.linearCombination k (normBarSteenrod k G ℓ 0 n))
              ((NormBar k G).diff n (hq_eq ▸ x)))) := by
    simp_rw [cyclicTensorVert_eq]
    have hsign : ((-1 : ℤ) ^ i.val) = 1 := by rw [hi0, pow_zero]
    rw [dite_eq_left (by omega : 0 < n + 1 - i.val), map_zsmul, hsign, one_zsmul, map_finsuppSum]
    have hdiff_eq : ∀ (q : ℕ) (hq : q = n + 1) (y : NonDegTuple G q),
        normBarDiff k G (q - 1) ((by omega : q = q - 1 + 1) ▸ y) =
        (by omega : q - 1 = n) ▸ (normBarDiff k G n (hq ▸ y)) := by
      rintro _ rfl _; rfl
    have hcast_lin : ∀ (m : ℕ) (hm : m = n) (u : NonDegTuple G m →₀ k),
        (u.sum fun y c ↦ (Finsupp.linearCombination k (wreathDiagTerm k G ℓ n))
          (Finsupp.single (⟨⟨0, Nat.zero_lt_succ n⟩, (q', hm ▸ y)⟩ :
            CyclicTensorB (NormBar k G) ℓ n) c)) =
        embed ⟨0, Nat.zero_lt_succ n⟩ n rfl q'
          ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm q') n
            ((zero_add n) ▸
              (Finsupp.linearCombination k (normBarSteenrod k G ℓ 0 n)) (hm ▸ u))) := by
      rintro m rfl u
      induction u using Finsupp.induction_linear with
      | zero =>
        have hcast_z : ∀ {a b : ℕ} (h : a = b),
            h ▸ (0 : ((NormBar k G).pow ℓ).B a →₀ k) = 0 := by rintro _ _ rfl; rfl
        simp only [Finsupp.sum_zero_index, map_zero, hcast_z]
      | add u₁ u₂ hu₁ hu₂ =>
        rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by simp [Finsupp.single_add]),
          hu₁, hu₂, map_add]
        have hcast_add : ∀ {a b : ℕ} (h : a = b) (v₁ v₂ : ((NormBar k G).pow ℓ).B a →₀ k),
            h ▸ (v₁ + v₂) = (h ▸ v₁) + (h ▸ v₂) := by rintro _ _ rfl _ _; rfl
        rw [hcast_add, map_add, map_add]
      | single y c =>
        rw [Finsupp.sum_single_index (by simp), Finsupp.linearCombination_single,
          Finsupp.linearCombination_single]
        have hcast_sm : ∀ {a b : ℕ} (h : a = b) (v : ((NormBar k G).pow ℓ).B a →₀ k),
            h ▸ (c • v) = c • (h ▸ v) := by rintro _ _ rfl _; rfl
        rw [hcast_sm, map_smul, map_smul]
        congr 1
        simp_rw [wreathDiagTerm_eq]
        rw [Fin.sum_univ_one]
        simp only [Fin.val_zero, Nat.sub_self, Nat.sub_zero,
          cyclicDiagPairs_even_left _ _ _ Even.zero, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, mul_one]
        dsimp only [embed]
        rw [hembed_eq]
        have hcast_s : ∀ {a b : ℕ} (h : a = b) (ha : a = m) (hb : b = m)
            (w : ((NormBar k G).pow ℓ).B a →₀ k),
            (((NormBar k G).powShiftLin ℓ (cyclicShiftPerm q') a) w).sum (fun y₁ c₁ ↦
              Finsupp.single (⟨⟨0, Nat.zero_lt_succ m⟩, (q', ha ▸ y₁)⟩ :
                CyclicTensorB ((NormBar k G).pow ℓ) ℓ m) c₁) =
            (((NormBar k G).powShiftLin ℓ (cyclicShiftPerm q') b) (h ▸ w)).sum fun y₁ c₁ ↦
              Finsupp.single (⟨⟨0, Nat.zero_lt_succ m⟩, (q', hb ▸ y₁)⟩ :
                CyclicTensorB ((NormBar k G).pow ℓ) ℓ m) c₁ := by
          rintro _ _ rfl _ _ _; rfl
        exact hcast_s (zero_add m) (zero_add m) rfl _
    have hres := hcast_lin (n + 1 - i.val - 1) (by omega)
      (normBarDiff k G (n + 1 - i.val - 1)
        ((by omega : n + 1 - i.val = n + 1 - i.val - 1 + 1) ▸ x))
    have htr : ∀ {p q : ℕ} (h1 : p = q) (h2 : q = p) (u : NonDegTuple G p →₀ k),
        h2 ▸ (h1 ▸ u) = u := by rintro _ _ rfl _ _; rfl
    have harg : (by omega : n + 1 - i.val - 1 = n) ▸
        (normBarDiff k G (n + 1 - i.val - 1)
          ((by omega : n + 1 - i.val = n + 1 - i.val - 1 + 1) ▸ x)) =
        normBarDiff k G n (hq_eq ▸ x) := by
      rw [hdiff_eq (n + 1 - i.val) hq_eq x, htr]
    rw [harg] at hres
    have hzero_fin : (⟨i.val, by omega⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ := by
      ext; exact hi0
    have hsum_eq : ∀ (j : Fin (n + 1)) (_hj : j = ⟨0, Nat.zero_lt_succ n⟩)
        (h1 : n + 1 - i.val - 1 = n - j.val) (h2 : n + 1 - i.val - 1 = n)
        (u : NonDegTuple G (n + 1 - i.val - 1) →₀ k),
        (u.sum fun y c ↦ (Finsupp.linearCombination k (wreathDiagTerm k G ℓ n))
          (Finsupp.single (⟨j, (q', h1 ▸ y)⟩ : CyclicTensorB (NormBar k G) ℓ n) c)) =
        (u.sum fun y c ↦ (Finsupp.linearCombination k (wreathDiagTerm k G ℓ n))
          (Finsupp.single (⟨⟨0, Nat.zero_lt_succ n⟩, (q', h2 ▸ y)⟩ :
            CyclicTensorB (NormBar k G) ℓ n) c)) := by rintro _ rfl _ _ _; rfl
    rw [hsum_eq ⟨i.val, by omega⟩ hzero_fin _ (by omega)]
    exact hres
  rw [hV_R]
  have hstep_z : ∀ (r : ℕ) (_hr : r = 0) (q : ℕ) (hq : q = n + 1) (y : NonDegTuple G q)
      (h1 : r + q = (n - 0) + 1),
      ((cyclicDiagPairs ℓ 0 r).map fun uv ↦
        embed ⟨0, Nat.zero_lt_succ n⟩ (n - 0) rfl (q' * uv.1)
          (((NormBar k G).pow ℓ).diffLin (n - 0)
            (h1 ▸ (NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) (r + q)
              (normBarSteenrod k G ℓ r q y)))).sum =
      embed ⟨0, Nat.zero_lt_succ n⟩ n rfl q'
        ((NormBar k G).powShiftLin ℓ (cyclicShiftPerm q') n
          ((zero_add n) ▸
            (Finsupp.linearCombination k (normBarSteenrod k G ℓ 0 n))
              ((NormBar k G).diff n (hq ▸ y)))) := by
    rintro _ rfl _ rfl y h1
    rw [cyclicDiagPairs_even_left _ _ _ Even.zero]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_one]
    rw [hshift_diff]
    congr 2
    exact normBarSteenrod_diff_zero k G ℓ n y
  exact hstep_z (i.val - 0) hsub0 (n + 1 - i.val) hq_eq x (by omega)

private lemma wreathDiagTerm_comm (G : Type) (ℓ : ℕ) [NeZero ℓ] (n : ℕ)
    (b : CyclicTensorB (NormBar k G) ℓ (n + 1)) :
    (CyclicTensorBasis ((NormBar k G).pow ℓ) ℓ).diffLin n (wreathDiagTerm k G ℓ (n + 1) b) =
      (Finsupp.linearCombination k (wreathDiagTerm k G ℓ n))
        ((CyclicTensorBasis (NormBar k G) ℓ).diff n b) := by
  rcases b with ⟨i, q', x⟩
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · exact wreathDiagTerm_comm_zero k G ℓ n i q' x hi0
  · rcases Nat.eq_zero_or_pos (n + 1 - i.val) with hq0 | hqpos
    · exact wreathDiagTerm_comm_pos_top k G ℓ n i q' x (i.val - 1) (by omega) hq0
    · exact wreathDiagTerm_comm_pos_mid k G ℓ n i q' x (i.val - 1) (by omega) hqpos

/-- **Equivariant Diagonal Chain Map** `Φ : P_D ⟶ res_D(P_W)` computing
`res_D^W : H^*(G ≀ C_ℓ; k) ⟶ H^*(G × C_ℓ; k)`. -/
@[expose] def wreathDiagChainMap (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] :
    (diagProdResolution k G ℓ).complex ⟶
      ((Rep.resFunctor (wreathDiagHom G ℓ)).mapHomologicalComplex _).obj
        (wreathResolution k G ℓ).complex where
  f n := Rep.ofHom
    ⟨Finsupp.linearCombination k (wreathDiagTerm k G ℓ n),
      fun p ↦ Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring <| by
        change (Finsupp.linearCombination k (wreathDiagTerm k G ℓ n))
            (diagProdRep k G ℓ n p (Finsupp.single b (1 : k))) =
          wreathRep k G ℓ n (wreathDiagHom G ℓ p)
            ((Finsupp.linearCombination k (wreathDiagTerm k G ℓ n)) (Finsupp.single b (1 : k)))
        rw [diagProdRep_single, Finsupp.linearCombination_single,
          Finsupp.linearCombination_single, one_smul, one_smul]
        exact wreathDiagTerm_equivariant k G ℓ n p b⟩
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    rw [Functor.mapHomologicalComplex_obj_d,
      diagProdResolution_d, wreathResolution_d]
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
    symm
    change (Finsupp.linearCombination k (wreathDiagTerm k G ℓ j))
        ((CyclicTensorBasis (NormBar k G) ℓ).diffLin j (Finsupp.single b 1)) =
      (CyclicTensorBasis ((NormBar k G).pow ℓ) ℓ).diffLin j
        ((Finsupp.linearCombination k (wreathDiagTerm k G ℓ (j + 1))) (Finsupp.single b 1))
    rw [BasisComplex.diffLin_single, Finsupp.linearCombination_single, one_smul, one_smul]
    exact (wreathDiagTerm_comm k G ℓ j b).symm

/-- `wreathDiagChainMap` preserves the canonical augmentations `P_D → k` and `P_W → k`. -/
theorem wreathDiagChainMap_aug (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] :
    (wreathDiagChainMap k G ℓ).f 0 ≫
        (Rep.resFunctor (wreathDiagHom G ℓ)).map ((wreathResolution k G ℓ).π.f 0) =
      (diagProdResolution k G ℓ).π.f 0 := by
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
  rcases b with ⟨s, q', x⟩
  have hs0 : s.val = 0 := by have := s.isLt; omega
  have hs_eq : s = 0 := Fin.ext hs0
  subst hs_eq
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap]
  change (cyclicTensorContraction ((normBarContraction k G).pow ℓ) ℓ).augLin
      ((Finsupp.linearCombination k (wreathDiagTerm k G ℓ 0)) (Finsupp.single ⟨0, (q', x)⟩ 1)) =
    (cyclicTensorContraction (normBarContraction k G) ℓ).augLin (Finsupp.single ⟨0, (q', x)⟩ 1)
  rw [Finsupp.linearCombination_single, one_smul]
  simp_rw [wreathDiagTerm_eq]
  rw [Finset.sum_eq_single (0 : Fin _)]
  · change (cyclicTensorContraction ((normBarContraction k G).pow ℓ) ℓ).augLin
        (((cyclicDiagPairs ℓ 0 0).map fun uv ↦
          (((NormBar k G).powShiftLin ℓ (cyclicShiftPerm (q' * uv.2)) 0)
            (normBarSteenrod k G ℓ 0 0 x)).sum fun y c ↦
              Finsupp.single (⟨⟨0, Nat.zero_lt_one⟩, (q' * uv.1, y)⟩ :
                CyclicTensorB ((NormBar k G).pow ℓ) ℓ 0) c).sum) = _
    rw [cyclicDiagPairs_even_left _ _ _ Even.zero]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_one,
      normBarSteenrod_zero_zero]
    rw [BasisComplex.powShiftLin_single, one_smul]
    have hkz : koszulSign (cyclicShiftPerm q')
        (⟨fun _ ↦ ⟨0, x⟩, by simp⟩ : PowCell (NonDegTuple G) ℓ 0).deg = 1 := by
      simp [koszulSign_eq, koszulInvCount_eq]
    rw [hkz, one_zsmul, Finsupp.sum_single_index (by simp), BasisContraction.augLin_single,
      BasisContraction.augLin_single, cyclicTensorContraction_aug, BasisContraction.pow_aug,
      cyclicTensorContraction_aug, normBarContraction_aug, one_mul, one_mul]
    exact Finset.prod_eq_one fun _ _ ↦ normBarContraction_aug (G := G) k _
  · intro a _ ha
    exact absurd (Fin.ext (by have := a.isLt; simp at this; omega)) ha
  · intro h; exact absurd (Finset.mem_univ _) h

end WreathDiagMap

end PaperLib.Algebra.KTheory.QuillenFiniteField
