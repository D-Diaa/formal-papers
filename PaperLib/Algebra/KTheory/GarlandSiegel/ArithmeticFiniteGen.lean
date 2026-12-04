/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.ParabolicReturnFinite
public import PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import PaperLib.Algebra.KTheory.DedekindSurjectiveStability
import PaperLib.Algebra.KTheory.GarlandSiegel.CuspRootLift
import PaperLib.Algebra.KTheory.GarlandSiegel.ExactTorsionTrace
import TauCeti.GroupTheory.Finiteness

/-!
# Arithmetic Finite Generation and Congruence Finite Index

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`ParabolicReturnFinite` and `CongruenceRootLift`, finite generation of `SL_N(𝓞 F₀)` (`5 ≤ N`),
finite index of the level-`3` elementary congruence subgroup, and the discrete archimedean
embedding of `congElem F₀ N`:

1. **Rational-Integer Multiples and Arithmetic Finite Generation (`clear_nat_denom`, `fg_sl_int`)**:
   proves `Group.FG (SL_N(𝓞 F₀))` for `5 ≤ N` by combining path-connectedness of `ArchProd F₀ N`,
   parabolic return finiteness, and nilpotent ascending central series of cusp unipotent subgroups.
2. **Congruence Finite Index and Discrete Embedding (`finite_index_cong`, `congEmbed`,
   `congEmbed_inj`, `discrete_cong`)**:
   deduces finite index of `pureCongThree F₀ N ⊓ elemSubgroup N (𝓞 F₀)` and `congElem F₀ N`, and
   restricts `archEmbed F₀ N` to an injective discrete homomorphism on `congElem F₀ N`.
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open PaperLib.Algebra.KTheory.GarlandSiegel.UpperUnipotentSplit
open PaperLib.Algebra.KTheory.GarlandSiegel.UnipotentCocycleGrowth
open PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox
open PaperLib.Algebra.KTheory.GarlandSiegel.SiegelShellMoment
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.RationalCuspLift
open PaperLib.Algebra.KTheory.GarlandSiegel.BalancedSiegelCover
open PaperLib.Algebra.KTheory.GarlandSiegel.SiegelRatioEnvelope
open PaperLib.Algebra.KTheory.GarlandSiegel.ParabolicReturnFinite
open PaperLib.Algebra.KTheory.GarlandSiegel.CuspRootLift
open PaperLib.Algebra.KTheory.GarlandSiegel.ExactTorsionTrace
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open scoped BigOperators commutatorElement ENNReal Matrix MatrixGroups NNReal Pointwise

namespace PaperLib.Algebra.KTheory.GarlandSiegel.ArithmeticFiniteGen

/-! ### 1. Rational Denominator Multiples and Arithmetic Finite Generation (`5 ≤ N`) -/

/-- Every nonzero algebraic integer `D ∈ 𝓞 F₀` divides a positive natural number `(d : 𝓞 F₀)`
(`\label{lem:gs-afg-denom}`). -/
theorem clear_nat_denom {F₀ : Type*} [Field F₀] [NumberField F₀] {D : 𝓞 F₀} (hD : D ≠ 0) :
    ∃ (d : ℕ) (c : 𝓞 F₀), 0 < d ∧ D * c = (d : 𝓞 F₀) := by
  have hfin : Finite (𝓞 F₀ ⧸ Ideal.span {D}) :=
    Ring.HasFiniteQuotients.finiteQuotient (Submodule.span_singleton_eq_bot.not.mpr hD)
  let d : ℕ := Nat.card (𝓞 F₀ ⧸ Ideal.span {D})
  have hd_pos : 0 < d := Nat.card_pos
  have hpow : (Multiplicative.ofAdd (1 : 𝓞 F₀ ⧸ Ideal.span {D})) ^ d = 1 := pow_card_eq_one'
  have hzero : (d : 𝓞 F₀ ⧸ Ideal.span {D}) = 0 := by
    have hnsmul : d • (1 : 𝓞 F₀ ⧸ Ideal.span {D}) = 0 := Multiplicative.ofAdd.injective hpow
    simpa only [nsmul_one] using hnsmul
  have hmem : (d : 𝓞 F₀) ∈ Ideal.span {D} :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [map_natCast] using hzero)
  rcases Ideal.mem_span_singleton.mp hmem with ⟨c, hc⟩
  exact ⟨d, c, hd_pos, hc.symm⟩

private theorem exists_fg_cusp {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    (δ : GL (Fin N) F₀) :
    ∃ S : Set (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)), S.Finite ∧
      ∀ ν : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀),
        (∀ i : Fin N,
          ((δ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) ν.toGL * δ⁻¹ :
            GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i i = 1) →
        (∀ i j : Fin N, j < i →
          ((δ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) ν.toGL * δ⁻¹ :
            GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j = 0) →
        ν ∈ Subgroup.closure S := by
  let conjMat (ν : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) : Matrix (Fin N) (Fin N) F₀ :=
    ((δ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) ν.toGL * δ⁻¹ :
      GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)
  have hconj_one : conjMat 1 = 1 := by
    dsimp only [conjMat]
    have hone : (δ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀)
        (1 : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)).toGL * δ⁻¹ : GL (Fin N) F₀) = 1 := by
      rw [map_one, map_one, mul_one, mul_inv_cancel]
    rw [hone, Units.val_one]
  have hconj_mul : ∀ x y : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀),
      conjMat (x * y) = conjMat x * conjMat y := fun x y ↦ by
    dsimp only [conjMat]
    have hgl : δ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) (x * y).toGL * δ⁻¹ =
        (δ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) x.toGL * δ⁻¹) *
          (δ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) y.toGL * δ⁻¹) := by
      rw [map_mul, map_mul]
      group
    exact congrArg (fun A : GL (Fin N) F₀ ↦ (A : Matrix (Fin N) (Fin N) F₀)) hgl
  let superTri (d : ℕ) (A : Matrix (Fin N) (Fin N) F₀) : Prop :=
    (∀ i : Fin N, A i i = 1) ∧
      (∀ i j : Fin N, j < i → A i j = 0) ∧
      (∀ i j : Fin N, i < j → j.1 < i.1 + d → A i j = 0)
  let cuspSuperSub (d : ℕ) : Subgroup (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) :=
    { carrier := { ν | superTri d (conjMat ν) }
      one_mem' := by
        change superTri d (conjMat 1)
        rw [hconj_one]
        exact ⟨fun _ ↦ Matrix.one_apply_eq _,
          fun _ _ hji ↦ Matrix.one_apply_ne hji.ne',
          fun _ _ hij _ ↦ Matrix.one_apply_ne hij.ne⟩
      mul_mem' := fun {x y} hx hy ↦ by
        change superTri d (conjMat (x * y))
        rw [hconj_mul x y]
        refine ⟨fun i ↦ ?_, fun i j hji ↦ ?_, fun i j hij hlt ↦ ?_⟩
        · rw [Matrix.mul_apply, Finset.sum_eq_single i]
          · rw [hx.1 i, hy.1 i, one_mul]
          · intro k _ hki
            rcases lt_or_gt_of_ne hki with hlt_k | hgt_k
            · rw [hx.2.1 i k hlt_k, zero_mul]
            · rw [hy.2.1 k i hgt_k, mul_zero]
          · intro hi
            exact False.elim (hi (Finset.mem_univ i))
        · rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hik : k < i
          · rw [hx.2.1 i k hik, zero_mul]
          · rw [hy.2.1 k j (lt_of_lt_of_le hji (not_lt.mp hik)), mul_zero]
        · rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rcases lt_trichotomy k i with hki | rfl | hik
          · rw [hx.2.1 i k hki, zero_mul]
          · rw [hx.1 k, one_mul, hy.2.2 k j hij hlt]
          · rcases lt_trichotomy k j with hkj | rfl | hjk
            · rw [hx.2.2 i k hik (by omega), zero_mul]
            · rw [hx.2.2 i k hik hlt, zero_mul]
            · rw [hy.2.1 k j hjk, mul_zero]
      inv_mem' := fun {x} hx ↦ by
        have hBA : conjMat x⁻¹ * conjMat x = 1 := by
          rw [← hconj_mul x⁻¹ x, inv_mul_cancel, hconj_one]
        obtain ⟨hdiag, hlow⟩ := upper_tri_inv hBA hx.1 hx.2.1
        refine ⟨hdiag, hlow, ?_⟩
        have hstep : ∀ s : ℕ, ∀ i j : Fin N, j.1 = i.1 + s → i < j → s < d →
            conjMat x⁻¹ i j = 0 := by
          intro s
          induction s using Nat.strongRecOn with
          | ind s ih =>
            intro i j hjs hij hsd
            have hz : (conjMat x⁻¹ * conjMat x) i j = 0 := by
              rw [hBA]
              exact Matrix.one_apply_ne hij.ne
            rw [Matrix.mul_apply, Finset.sum_eq_single j] at hz
            · rwa [hx.1 j, mul_one] at hz
            · intro k _ hkj
              rcases lt_trichotomy k i with hki | rfl | hik
              · rw [hlow i k hki, zero_mul]
              · rw [hx.2.2 k j hij (by omega), mul_zero]
              · rcases lt_or_gt_of_ne hkj with hkj_lt | hkj_gt
                · rw [ih (k.1 - i.1) (by omega) i k (by omega) hik (by omega), zero_mul]
                · rw [hx.2.1 k j hkj_gt, mul_zero]
            · intro hj
              exact False.elim (hj (Finset.mem_univ j))
        exact fun i j hij hlt ↦ hstep (j.1 - i.1) i j (by omega) hij (by omega) }
  obtain ⟨D, hD_ne, hD₁, hD₂⟩ := clear_gl_denom δ
  choose P hP using hD₁
  choose Q hQ using hD₂
  have hD2_ne : algebraMap (𝓞 F₀) F₀ (D ^ 2) ≠ 0 :=
    fun h0 ↦ pow_ne_zero 2 hD_ne ((IsFractionRing.injective (𝓞 F₀) F₀)
      (h0.trans (map_zero _).symm))
  have hclear_conj : ∀ (ν : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) (i j : Fin N),
      ∃ z : 𝓞 F₀, algebraMap (𝓞 F₀) F₀ (D ^ 2) * conjMat ν i j =
        algebraMap (𝓞 F₀) F₀ z := fun ν i j ↦ by
    refine ⟨∑ k : Fin N, ∑ l : Fin N, P i k * ν.1 k l * Q l j, ?_⟩
    have hlhs : algebraMap (𝓞 F₀) F₀ (D ^ 2) * conjMat ν i j =
        ∑ k : Fin N, ∑ l : Fin N, algebraMap (𝓞 F₀) F₀ (P i k * ν.1 k l * Q l j) := by
      dsimp only [conjMat]
      rw [pow_two, map_mul, Units.val_mul, Units.val_mul, Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hνkl : ((Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) ν.toGL :
          GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) k l = algebraMap (𝓞 F₀) F₀ (ν.1 k l) := rfl
      rw [hνkl, map_mul, map_mul, ← hP i k, ← hQ l j]
      ring
    rw [hlhs, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (map_sum _ _ _).symm
  have _ : AddGroup.FG (𝓞 F₀) :=
    Module.Finite.iff_addGroup_fg.mp (inferInstance : Module.Finite ℤ (𝓞 F₀))
  have _ : AddGroup.FG (Fin N → 𝓞 F₀) := inferInstance
  have _ : Group.FG (Multiplicative (Fin N → 𝓞 F₀)) :=
    AddGroup.fg_iff_mul_fg.mp inferInstance
  have hfg_d : ∀ k : ℕ, k + 1 ≤ N → Group.FG (cuspSuperSub (N - k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      have hsub_N : Subsingleton (cuspSuperSub N) := by
        refine ⟨fun x y ↦ Subtype.ext ?_⟩
        have hV : ∀ ν : cuspSuperSub N, conjMat ν.1 = 1 := fun ν ↦ by
          ext i j
          rcases lt_trichotomy i j with hij | rfl | hji
          · rw [ν.2.2.2 i j hij (by omega), Matrix.one_apply_ne hij.ne]
          · rw [ν.2.1 i, Matrix.one_apply_eq]
          · rw [ν.2.2.1 i j hji, Matrix.one_apply_ne hji.ne']
        have hgl_eq : δ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) x.1.toGL * δ⁻¹ =
            δ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) y.1.toGL * δ⁻¹ := by
          ext i j
          exact (congrFun (congrFun (hV x) i) j).trans (congrFun (congrFun (hV y) i) j).symm
        have hmap_eq : Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) x.1.toGL =
            Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) y.1.toGL := by
          calc Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) x.1.toGL
              = δ⁻¹ * (δ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) x.1.toGL * δ⁻¹) *
                  δ := by group
            _ = δ⁻¹ * (δ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) y.1.toGL * δ⁻¹) *
                  δ := by rw [hgl_eq]
            _ = Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) y.1.toGL := by group
        exact Subtype.ext (Matrix.ext fun i j ↦ (IsFractionRing.injective (𝓞 F₀) F₀)
          (congrArg (fun A : GL (Fin N) F₀ ↦ (A : Matrix (Fin N) (Fin N) F₀) i j) hmap_eq))
      exact Group.fg_of_surjective (f := (1 : Unit →* cuspSuperSub N))
        fun _ ↦ ⟨(), Subsingleton.elim _ _⟩
    | succ k ih =>
      intro hk
      set d := N - (k + 1) with hd_def
      have hd_succ : d + 1 = N - k := by omega
      have hd_pos : 1 ≤ d := by omega
      let zEntry (ν : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) (i j : Fin N) : 𝓞 F₀ :=
        (hclear_conj ν i j).choose
      have hz_spec : ∀ (ν : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) (i j : Fin N),
          algebraMap (𝓞 F₀) F₀ (zEntry ν i j) =
            algebraMap (𝓞 F₀) F₀ (D ^ 2) * conjMat ν i j :=
        fun ν i j ↦ ((hclear_conj ν i j).choose_spec).symm
      let φ : cuspSuperSub d →* Multiplicative (Fin N → 𝓞 F₀) :=
        { toFun := fun ν ↦ Multiplicative.ofAdd fun i : Fin N ↦
            if hi : i.1 + d < N then zEntry ν.1 i ⟨i.1 + d, hi⟩ else 0
          map_one' := by
            change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
            congr 1
            funext i
            by_cases hi : i.1 + d < N
            · simp only [hi, ↓reduceDIte, Pi.zero_apply]
              apply (IsFractionRing.injective (𝓞 F₀) F₀)
              rw [hz_spec, Subgroup.coe_one, hconj_one, map_zero,
                Matrix.one_apply_ne (fin_ne_val (show i.1 ≠ i.1 + d by omega)), mul_zero]
            · simp [hi]
          map_mul' := fun x y ↦ by
            rw [← ofAdd_add]
            congr 1
            funext i
            by_cases hi : i.1 + d < N
            · simp only [hi, ↓reduceDIte, Pi.add_apply]
              apply (IsFractionRing.injective (𝓞 F₀) F₀)
              rw [map_add, hz_spec, hz_spec, hz_spec, ← mul_add]
              congr 1
              let j : Fin N := ⟨i.1 + d, hi⟩
              have hij : i < j := by
                change i.1 < i.1 + d
                omega
              rw [Subgroup.coe_mul, hconj_mul x.1 y.1, Matrix.mul_apply]
              have hsplit : (∑ l : Fin N, conjMat x.1 i l * conjMat y.1 l j) =
                  conjMat x.1 i i * conjMat y.1 i j + (conjMat x.1 i j * conjMat y.1 j j +
                    ∑ l ∈ (Finset.univ.erase i).erase j, conjMat x.1 i l * conjMat y.1 l j) := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
                congr 1
                exact (Finset.add_sum_erase _ _
                  (Finset.mem_erase.mpr ⟨hij.ne.symm, Finset.mem_univ j⟩)).symm
              change (∑ l : Fin N, conjMat x.1 i l * conjMat y.1 l j) =
                conjMat x.1 i j + conjMat y.1 i j
              rw [hsplit, x.2.1 i, y.2.1 j, one_mul, mul_one]
              have hrest :
                  (∑ l ∈ (Finset.univ.erase i).erase j, conjMat x.1 i l * conjMat y.1 l j) = 0 := by
                refine Finset.sum_eq_zero fun l hl ↦ ?_
                have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
                have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
                rcases lt_or_gt_of_ne hli with hlt_li | hgt_li
                · rw [x.2.2.1 i l hlt_li, zero_mul]
                · rcases lt_or_gt_of_ne hlj with hlt_lj | hgt_lj
                  · rw [x.2.2.2 i l hgt_li (by
                      change l.1 < i.1 + d at hlt_lj
                      omega), zero_mul]
                  · rw [y.2.2.1 l j hgt_lj, mul_zero]
              rw [hrest, add_zero, add_comm]
            · simp [hi] }
      have hle_sub : cuspSuperSub (d + 1) ≤ cuspSuperSub d :=
        fun ν hν ↦ ⟨hν.1, hν.2.1, fun i j hij hlt ↦ hν.2.2 i j hij (by omega)⟩
      have hker_eq : φ.ker = (cuspSuperSub (d + 1)).subgroupOf (cuspSuperSub d) := by
        ext ν
        rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
        refine ⟨fun hker ↦ ⟨ν.2.1, ν.2.2.1, fun i j hij hlt ↦ ?_⟩, fun hmem ↦ ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt_d | heq_d
          · exact ν.2.2.2 i j hij hlt_d
          · have heq_val : j.1 = i.1 + d := heq_d
            have hi_lt : i.1 + d < N := heq_val ▸ j.isLt
            have hj_eq : j = ⟨i.1 + d, hi_lt⟩ := Fin.ext heq_val
            rw [hj_eq]
            have hfun := congrFun (Multiplicative.toAdd.congr_arg hker) i
            simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, hi_lt, ↓reduceDIte,
              toAdd_one, Pi.zero_apply] at hfun
            have hz0 := hz_spec ν.1 i ⟨i.1 + d, hi_lt⟩
            rw [hfun, map_zero] at hz0
            exact (mul_eq_zero.mp hz0.symm).resolve_left hD2_ne
        · change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
          congr 1
          funext i
          by_cases hi : i.1 + d < N
          · simp only [hi, ↓reduceDIte, Pi.zero_apply]
            apply (IsFractionRing.injective (𝓞 F₀) F₀)
            rw [hz_spec, hmem.2.2 i ⟨i.1 + d, hi⟩ (by
                change i.1 < i.1 + d
                omega) (by
                change i.1 + d < i.1 + (d + 1)
                omega), mul_zero, map_zero]
          · simp [hi]
      have hfg_next : Group.FG (cuspSuperSub (d + 1)) := by
        rw [hd_succ]
        exact ih (by omega)
      have _ : Group.FG φ.ker := by
        rw [hker_eq]
        exact Group.fg_of_surjective
          (f := (Subgroup.subgroupOfEquivOfLe hle_sub).symm.toMonoidHom)
          (Subgroup.subgroupOfEquivOfLe hle_sub).symm.surjective
      have _ : Group.FG φ.range := inferInstance
      exact Group.fg_of_fg_ker_of_fg_range φ
  have hfg1 : Group.FG (cuspSuperSub 1) := by
    by_cases hN0 : N = 0
    · have hsub : Subsingleton (cuspSuperSub 1) :=
        ⟨fun A B ↦ Subtype.ext (Subtype.ext (Matrix.ext fun i ↦ Fin.elim0 (hN0 ▸ i)))⟩
      exact Group.fg_of_surjective (f := (1 : Unit →* cuspSuperSub 1))
        fun _ ↦ ⟨(), Subsingleton.elim _ _⟩
    · have h1_eq : 1 = N - (N - 1) := by omega
      rw [h1_eq]
      exact hfg_d (N - 1) (by omega)
  obtain ⟨S_sub, hS_cl, hS_fin⟩ := Group.fg_iff.mp hfg1
  refine ⟨Subtype.val '' S_sub, hS_fin.image Subtype.val, fun ν hdiag hlow ↦ ?_⟩
  have hmem_top : (⟨ν, hdiag, hlow, fun _ _ hij hlt ↦ by omega⟩ : cuspSuperSub 1) ∈
      Subgroup.closure S_sub := by
    rw [hS_cl]
    trivial
  have hle_comap : Subgroup.closure S_sub ≤
      (Subgroup.closure (Subtype.val '' S_sub)).comap (cuspSuperSub 1).subtype := by
    rw [Subgroup.closure_le]
    exact fun g hg ↦ Subgroup.subset_closure ⟨g, hg, rfl⟩
  exact hle_comap hmem_top

/-- **Arithmetic Finite Generation of `SL_N(𝓞 F₀)` (`5 ≤ N`)**: over every number field `F₀` and
rank `5 ≤ N`, `Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)` is finitely generated
(`\label{thm:gs-afg-fg}`). -/
theorem fg_sl_int (F₀ : Type*) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 5 ≤ N) :
    Group.FG (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) := by
  classical
  have hN1 : 1 ≤ N := by omega
  let C := cuspCover F₀ hN1
  let Ω_R : Set (RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) :=
    { f | ∀ (w : RealPlace F₀) (i j : Fin N),
        ‖(f w).1 i j - (1 : Matrix (Fin N) (Fin N) ℝ) i j‖ ≤ (2 : ℝ)⁻¹ ∧
          ‖((f w)⁻¹).1 i j - (1 : Matrix (Fin N) (Fin N) ℝ) i j‖ ≤ (2 : ℝ)⁻¹ }
  let Ω_C : Set (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ) :=
    { g | ∀ (w : ComplexPlace F₀) (i j : Fin N),
        ‖(g w).1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ (2 : ℝ)⁻¹ ∧
          ‖((g w)⁻¹).1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ (2 : ℝ)⁻¹ }
  let Ω : Set (ArchProd F₀ N) := Ω_R ×ˢ Ω_C
  have hΩ_cpt : IsCompact Ω := by
    have hR_closed : IsClosed Ω_R := by
      have hEq : Ω_R = ⋂ (w : RealPlace F₀) (i : Fin N) (j : Fin N),
          { f | ‖(f w).1 i j - (1 : Matrix (Fin N) (Fin N) ℝ) i j‖ ≤ (2 : ℝ)⁻¹ } ∩
            { f | ‖((f w)⁻¹).1 i j - (1 : Matrix (Fin N) (Fin N) ℝ) i j‖ ≤ (2 : ℝ)⁻¹ } := by
        ext f
        simp [Ω_R]
      rw [hEq]
      exact isClosed_iInter fun w ↦ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        (isClosed_le (by fun_prop) continuous_const).inter
          (isClosed_le (by fun_prop) continuous_const)
    have hC_closed : IsClosed Ω_C := by
      have hEq : Ω_C = ⋂ (w : ComplexPlace F₀) (i : Fin N) (j : Fin N),
          { g | ‖(g w).1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ (2 : ℝ)⁻¹ } ∩
            { g | ‖((g w)⁻¹).1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ (2 : ℝ)⁻¹ } := by
        ext g
        simp [Ω_C]
      rw [hEq]
      exact isClosed_iInter fun w ↦ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        (isClosed_le (by fun_prop) continuous_const).inter
          (isClosed_le (by fun_prop) continuous_const)
    have hboxR : IsCompact
        (Set.univ.pi fun _ : RealPlace F₀ ↦
          { g : Matrix.SpecialLinearGroup (Fin N) ℝ | ∀ i j, ‖g.1 i j‖ ≤ 2 }) :=
      isCompact_univ_pi fun _ ↦ compact_slBox ℝ N 2
    have hboxC : IsCompact
        (Set.univ.pi fun _ : ComplexPlace F₀ ↦
          { g : Matrix.SpecialLinearGroup (Fin N) ℂ | ∀ i j, ‖g.1 i j‖ ≤ 2 }) :=
      isCompact_univ_pi fun _ ↦ compact_slBox ℂ N 2
    have hsubR : Ω_R ⊆ Set.univ.pi fun _ : RealPlace F₀ ↦
        { g : Matrix.SpecialLinearGroup (Fin N) ℝ | ∀ i j, ‖g.1 i j‖ ≤ 2 } := by
      intro f hf w _ i j
      have h1 := (hf w i j).1
      have h1_le : ‖(1 : Matrix (Fin N) (Fin N) ℝ) i j‖ ≤ 1 := by
        by_cases hij : i = j
        · subst hij
          simp
        · simp [Matrix.one_apply_ne hij]
      have htri := norm_sub_norm_le ((f w).1 i j) ((1 : Matrix (Fin N) (Fin N) ℝ) i j)
      linarith
    have hsubC : Ω_C ⊆ Set.univ.pi fun _ : ComplexPlace F₀ ↦
        { g : Matrix.SpecialLinearGroup (Fin N) ℂ | ∀ i j, ‖g.1 i j‖ ≤ 2 } := by
      intro g hg w _ i j
      have h1 := (hg w i j).1
      have h1_le : ‖(1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ 1 := by
        by_cases hij : i = j
        · subst hij
          simp
        · simp [Matrix.one_apply_ne hij]
      have htri := norm_sub_norm_le ((g w).1 i j) ((1 : Matrix (Fin N) (Fin N) ℂ) i j)
      linarith
    exact (hboxR.of_isClosed_subset hR_closed hsubR).prod
      (hboxC.of_isClosed_subset hC_closed hsubC)
  have h1_nhds : Ω ∈ nhds (1 : ArchProd F₀ N) := by
    let U_R : Set (RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) :=
      ⋂ (w : RealPlace F₀) (i : Fin N) (j : Fin N),
        { f | ‖(f w).1 i j - (1 : Matrix (Fin N) (Fin N) ℝ) i j‖ < (2 : ℝ)⁻¹ } ∩
          { f | ‖((f w)⁻¹).1 i j - (1 : Matrix (Fin N) (Fin N) ℝ) i j‖ < (2 : ℝ)⁻¹ }
    let U_C : Set (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ) :=
      ⋂ (w : ComplexPlace F₀) (i : Fin N) (j : Fin N),
        { g | ‖(g w).1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ < (2 : ℝ)⁻¹ } ∩
          { g | ‖((g w)⁻¹).1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ < (2 : ℝ)⁻¹ }
    have hUR_open : IsOpen U_R :=
      isOpen_iInter_of_finite fun w ↦ isOpen_iInter_of_finite fun i ↦
        isOpen_iInter_of_finite fun j ↦
          (isOpen_lt (by fun_prop) continuous_const).inter
            (isOpen_lt (by fun_prop) continuous_const)
    have hUC_open : IsOpen U_C :=
      isOpen_iInter_of_finite fun w ↦ isOpen_iInter_of_finite fun i ↦
        isOpen_iInter_of_finite fun j ↦
          (isOpen_lt (by fun_prop) continuous_const).inter
            (isOpen_lt (by fun_prop) continuous_const)
    have h1_mem : (1 : ArchProd F₀ N) ∈ U_R ×ˢ U_C := by
      change ((1 : RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ),
        (1 : ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ)) ∈ U_R ×ˢ U_C
      refine ⟨Set.mem_iInter.mpr fun w ↦ Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun j ↦
          ⟨by simp, by simp⟩,
        Set.mem_iInter.mpr fun w ↦ Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun j ↦
          ⟨by simp, by simp⟩⟩
    have hsub : U_R ×ˢ U_C ⊆ Ω := fun x ⟨hxR, hxC⟩ ↦
      ⟨fun w i j ↦
        ⟨(Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hxR w) i) j).1.le,
         (Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hxR w) i) j).2.le⟩,
       fun w i j ↦
        ⟨(Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hxC w) i) j).1.le,
         (Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hxC w) i) j).2.le⟩⟩
    exact Filter.mem_of_superset ((hUR_open.prod hUC_open).mem_nhds h1_mem) hsub
  have h1_Ω : (1 : ArchProd F₀ N) ∈ Ω := mem_of_mem_nhds h1_nhds
  have hΩ_symm : ∀ x ∈ Ω, x⁻¹ ∈ Ω := by
    rintro ⟨xR, xC⟩ ⟨hxR, hxC⟩
    change (xR⁻¹, xC⁻¹) ∈ Ω_R ×ˢ Ω_C
    exact ⟨fun w i j ↦ ⟨(hxR w i j).2, by simpa only [Pi.inv_apply, inv_inv] using (hxR w i j).1⟩,
      fun w i j ↦ ⟨(hxC w i j).2, by simpa only [Pi.inv_apply, inv_inv] using (hxC w i j).1⟩⟩
  have _ : ConnectedSpace (ArchProd F₀ N) := by
    have _ : PathConnectedSpace (ArchProd F₀ N) :=
      pathConnectedSpace_iff_univ.mpr (pathConn_archProd F₀ hN)
    exact inferInstance
  have hclosure_top : Subgroup.closure Ω = ⊤ := by
    let H := Subgroup.closure Ω
    have hH_open : IsOpen (H : Set (ArchProd F₀ N)) := by
      rw [isOpen_iff_mem_nhds]
      intro y hy
      have hcont_left : Continuous (fun z : ArchProd F₀ N ↦ y⁻¹ * z) := by fun_prop
      have hpre_nhds : (fun z : ArchProd F₀ N ↦ y⁻¹ * z) ⁻¹' Ω ∈ nhds y :=
        hcont_left.continuousAt.preimage_mem_nhds
          (by simpa only [inv_mul_cancel] using h1_nhds)
      refine Filter.mem_of_superset hpre_nhds fun z hz ↦ ?_
      have hz_eq : z = y * (y⁻¹ * z) := by group
      rw [hz_eq]
      exact H.mul_mem hy (Subgroup.subset_closure hz)
    have hH_closed : IsClosed (H : Set (ArchProd F₀ N)) := H.isClosed_of_isOpen hH_open
    exact SetLike.ext' (IsClopen.eq_univ ⟨hH_closed, hH_open⟩ ⟨1, H.one_mem⟩)
  obtain ⟨_, R₀, _, _, _, _, _, hPar⟩ := exists_parabolic_return hN1 C hΩ_cpt
  obtain ⟨F_levi, hF_fin, hParR₀⟩ := hPar (le_refl R₀)
  let StepSet : Set (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) :=
    { τ | ∃ (a b : Fin C.numCusps) (s s' h : ArchProd F₀ N),
        h ∈ Ω ∧
        s ∈ BalSiegel F₀ N C.ratioParam C.unipParam C.balParam ∧
        s' ∈ BalSiegel F₀ N C.ratioParam C.unipParam C.balParam ∧
        s' = C.archMat b * archEmbed F₀ N τ * (C.archMat a)⁻¹ * s * h }
  let PairIdx := Fin C.numCusps × Fin C.numCusps × F_levi
  have _ : Finite F_levi := hF_fin.to_subtype
  have _ : Finite PairIdx := inferInstance
  have hstep_decomp : ∀ τ ∈ StepSet, ∃ p : PairIdx, ∃ uRad : GL (Fin N) F₀,
      (∀ i : Fin N, (uRad : Matrix (Fin N) (Fin N) F₀) i i = 1) ∧
      (∀ i j : Fin N, j < i → (uRad : Matrix (Fin N) (Fin N) F₀) i j = 0) ∧
      C.ratMat p.2.1 * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) τ.toGL *
        (C.ratMat p.1)⁻¹ = p.2.2.1 * uRad := by
    rintro τ ⟨a, b, s, s', h, hh, hs, hs', hrel⟩
    rcases mem_balSiegel_profile.mp hs with ⟨t, hprof_s⟩
    rcases mem_balSiegel_profile.mp hs' with ⟨t', hprof_s'⟩
    obtain ⟨mLevi, uRad, hm_mem, hη_eq, _, _, hu_rad, _⟩ :=
      hParR₀ a b τ hh hrel hprof_s hprof_s'
    obtain ⟨hdiag, hlow⟩ := unipRad_upper (stepBlocks_gap t R₀).1 hu_rad
    exact ⟨(a, b, ⟨mLevi, hm_mem⟩), uRad, hdiag, hlow, hη_eq⟩
  let hasRep (p : PairIdx) : Prop := ∃ τ ∈ StepSet,
    ∃ uRad : GL (Fin N) F₀,
      (∀ i : Fin N, (uRad : Matrix (Fin N) (Fin N) F₀) i i = 1) ∧
      (∀ i j : Fin N, j < i → (uRad : Matrix (Fin N) (Fin N) F₀) i j = 0) ∧
      C.ratMat p.2.1 * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) τ.toGL *
        (C.ratMat p.1)⁻¹ = p.2.2.1 * uRad
  let repMap (p : { p : PairIdx // hasRep p }) :
      Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) := p.2.choose
  choose S_unip hS_unip_fin hS_unip_mem using fun a : Fin C.numCusps ↦ exists_fg_cusp (C.ratMat a)
  obtain ⟨γ₀, a₀, hs₀⟩ := C.cover 1
  let Gen : Set (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) :=
    {γ₀} ∪ Set.range repMap ∪ ⋃ a : Fin C.numCusps, S_unip a
  have hGen_fin : Gen.Finite :=
    ((Set.finite_singleton γ₀).union (Set.finite_range repMap)).union
      (Set.finite_iUnion hS_unip_fin)
  refine Group.fg_iff.mpr ⟨Gen, ?_, hGen_fin⟩
  rw [eq_top_iff]
  intro γ _
  have hγ₀_mem : γ₀ ∈ Subgroup.closure Gen :=
    Subgroup.subset_closure (Or.inl (Or.inl rfl))
  have hstep_in_cl : StepSet ⊆ Subgroup.closure Gen := by
    intro τ hτ
    obtain ⟨p, uRad, hdiag, hlow, hη⟩ := hstep_decomp τ hτ
    have hp : hasRep p := ⟨τ, hτ, uRad, hdiag, hlow, hη⟩
    let τ₀ := repMap ⟨p, hp⟩
    obtain ⟨_, u₀, hdiag₀, hlow₀, hη₀⟩ := hp.choose_spec
    have hτ₀_mem : τ₀ ∈ Subgroup.closure Gen :=
      Subgroup.subset_closure (Or.inl (Or.inr ⟨⟨p, hp⟩, rfl⟩))
    have hconj : C.ratMat p.1 *
        Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) (τ₀⁻¹ * τ).toGL *
        (C.ratMat p.1)⁻¹ = u₀⁻¹ * uRad := by
      have h1 : (C.ratMat p.2.1 *
          Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) τ₀.toGL *
          (C.ratMat p.1)⁻¹)⁻¹ *
        (C.ratMat p.2.1 * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) τ.toGL *
          (C.ratMat p.1)⁻¹) =
        C.ratMat p.1 * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) (τ₀⁻¹ * τ).toGL *
          (C.ratMat p.1)⁻¹ := by
        rw [map_mul, map_mul, map_inv, map_inv]
        group
      rw [← h1, hη₀, hη]
      group
    have hu₀_inv : (∀ i : Fin N, (((u₀⁻¹ : GL (Fin N) F₀) : Matrix _ _ F₀)) i i = 1) ∧
        (∀ i j : Fin N, j < i → (((u₀⁻¹ : GL (Fin N) F₀) : Matrix _ _ F₀)) i j = 0) :=
      upper_tri_inv (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) hdiag₀ hlow₀
    have hdiff_cl : τ₀⁻¹ * τ ∈ Subgroup.closure (S_unip p.1) := by
      refine hS_unip_mem p.1 (τ₀⁻¹ * τ) (fun i ↦ ?_) (fun i j hji ↦ ?_)
      · rw [hconj, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
        · rw [hu₀_inv.1 i, hdiag i, one_mul]
        · intro k _ hki
          rcases lt_or_gt_of_ne hki with hlt_k | hgt_k
          · rw [hu₀_inv.2 i k hlt_k, zero_mul]
          · rw [hlow k i hgt_k, mul_zero]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      · rw [hconj, Units.val_mul, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hik : k < i
        · rw [hu₀_inv.2 i k hik, zero_mul]
        · rw [hlow k j (lt_of_lt_of_le hji (not_lt.mp hik)), mul_zero]
    have hunip_le : Subgroup.closure (S_unip p.1) ≤ Subgroup.closure Gen :=
      Subgroup.closure_mono fun g hg ↦ Or.inr (Set.mem_iUnion.mpr ⟨p.1, hg⟩)
    have hτ_eq : τ = τ₀ * (τ₀⁻¹ * τ) := by group
    rw [hτ_eq]
    exact (Subgroup.closure Gen).mul_mem hτ₀_mem (hunip_le hdiff_cl)
  let P (x : ArchProd F₀ N) : Prop :=
    ∀ (γ_x : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) (a_x : Fin C.numCusps),
      C.archMat a_x * (archEmbed F₀ N γ_x * x) ∈
        BalSiegel F₀ N C.ratioParam C.unipParam C.balParam →
      γ_x ∈ Subgroup.closure Gen
  have hP_step : ∀ {x h : ArchProd F₀ N}, P x → h ∈ Ω → P (x * h) := by
    intro x h hPx hh γ_xh a_xh hs_xh
    obtain ⟨γ_x, a_x, hs_x⟩ := C.cover x
    have hγx_mem := hPx γ_x a_x hs_x
    have hτ : γ_xh * γ_x⁻¹ ∈ StepSet := by
      refine ⟨a_x, a_xh, C.archMat a_x * (archEmbed F₀ N γ_x * x),
        C.archMat a_xh * (archEmbed F₀ N γ_xh * (x * h)), h, hh, hs_x, hs_xh, ?_⟩
      rw [map_mul, map_inv]
      group
    have h_eq : γ_xh = (γ_xh * γ_x⁻¹) * γ_x := by group
    rw [h_eq]
    exact (Subgroup.closure Gen).mul_mem (hstep_in_cl hτ) hγx_mem
  let K_walk : Subgroup (ArchProd F₀ N) :=
    { carrier := { z | (∀ x, P x → P (x * z)) ∧ (∀ x, P x → P (x * z⁻¹)) }
      one_mem' := ⟨fun x hx ↦ by simpa only [mul_one] using hx,
        fun x hx ↦ by simpa only [inv_one, mul_one] using hx⟩
      mul_mem' := fun {z₁ z₂} hz₁ hz₂ ↦
        ⟨fun x hx ↦ by
            rw [← mul_assoc]
            exact hz₂.1 (x * z₁) (hz₁.1 x hx),
         fun x hx ↦ by
            rw [mul_inv_rev, ← mul_assoc]
            exact hz₁.2 (x * z₂⁻¹) (hz₂.2 x hx)⟩
      inv_mem' := fun {z} hz ↦ ⟨hz.2, fun x hx ↦ by simpa only [inv_inv] using hz.1 x hx⟩ }
  have hK_top : K_walk = ⊤ := by
    rw [eq_top_iff, ← hclosure_top, Subgroup.closure_le]
    exact fun h hh ↦ ⟨fun x hx ↦ hP_step hx hh, fun x hx ↦ hP_step hx (hΩ_symm h hh)⟩
  have hP_one : P 1 := fun γ_1 a_1 hs_1 ↦ by
    have hτ : γ_1 * γ₀⁻¹ ∈ StepSet := by
      refine ⟨a₀, a_1, C.archMat a₀ * (archEmbed F₀ N γ₀ * 1),
        C.archMat a_1 * (archEmbed F₀ N γ_1 * 1), 1, h1_Ω, hs₀, hs_1, ?_⟩
      rw [map_mul, map_inv]
      group
    have h_eq : γ_1 = (γ_1 * γ₀⁻¹) * γ₀ := by group
    rw [h_eq]
    exact (Subgroup.closure Gen).mul_mem (hstep_in_cl hτ) hγ₀_mem
  have hmem_K : archEmbed F₀ N γ⁻¹ ∈ K_walk := by
    rw [hK_top]
    trivial
  have hP_γ : P (archEmbed F₀ N γ⁻¹) := by
    simpa only [one_mul] using hmem_K.1 1 hP_one
  have hs_prod : C.archMat a₀ * (archEmbed F₀ N (γ₀ * γ) * archEmbed F₀ N γ⁻¹) ∈
      BalSiegel F₀ N C.ratioParam C.unipParam C.balParam := by
    have heq : archEmbed F₀ N (γ₀ * γ) * archEmbed F₀ N γ⁻¹ = archEmbed F₀ N γ₀ * 1 := by
      rw [map_mul, map_inv]
      group
    rwa [heq]
  have hprod_mem : γ₀ * γ ∈ Subgroup.closure Gen := hP_γ (γ₀ * γ) a₀ hs_prod
  have hγ_eq : γ = γ₀⁻¹ * (γ₀ * γ) := by group
  rw [hγ_eq]
  exact (Subgroup.closure Gen).mul_mem ((Subgroup.closure Gen).inv_mem hγ₀_mem) hprod_mem


/-! ### 1b. Mennicke Row-Multiplication and Torsion of `SL_N(𝓞 F₀) ⧸ elemSubgroup N (𝓞 F₀)` -/

private def elemTransvec {N : ℕ} {R : Type*} [CommRing R] {i j : Fin N} (hij : i ≠ j) (r : R) :
    Matrix.SpecialLinearGroup (Fin N) R :=
  steinbergToSpecial N R (steinbergGenOf N R hij r)

private theorem elemTransvec_val {N : ℕ} {R : Type*} [CommRing R] {i j : Fin N} (hij : i ≠ j)
    (r : R) : (elemTransvec hij r).1 = 1 + Matrix.single i j r :=
  steinbergToSpecial_gen N R hij r

private theorem elemTransvec_mem {N : ℕ} {R : Type*} [CommRing R] {i j : Fin N} (hij : i ≠ j)
    (r : R) : elemTransvec hij r ∈ elemSubgroup N R :=
  mem_elemSubgroup.mpr ⟨steinbergGenOf N R hij r, rfl⟩

private theorem mem_elem_iff_mk {N : ℕ} {R : Type*} [CommRing R] [(elemSubgroup N R).Normal]
    (z : Matrix.SpecialLinearGroup (Fin N) R) :
    z ∈ elemSubgroup N R ↔ QuotientGroup.mk' (elemSubgroup N R) z = 1 :=
  (QuotientGroup.eq_one_iff z).symm

private theorem quot_elem_eq {N : ℕ} {R : Type*} [CommRing R] [(elemSubgroup N R).Normal]
    {x y : Matrix.SpecialLinearGroup (Fin N) R} (h : x * y⁻¹ ∈ elemSubgroup N R) :
    QuotientGroup.mk' (elemSubgroup N R) x = QuotientGroup.mk' (elemSubgroup N R) y := by
  have h1 : QuotientGroup.mk' (elemSubgroup N R) (x * y⁻¹) = 1 := (mem_elem_iff_mk _).mp h
  rwa [map_mul, map_inv, mul_inv_eq_one] at h1

private theorem stabilizeSL_mem_elem {m N : ℕ} (hm : m ≤ N) {R : Type*} [CommRing R]
    {A : Matrix.SpecialLinearGroup (Fin m) R} (hA : A ∈ elemSubgroup m R) :
    PaperLib.Algebra.KTheory.stabilizeSL hm A ∈ elemSubgroup N R := by
  have hgen : ∀ {k : ℕ} (g : Matrix.SpecialLinearGroup (Fin k) R),
      g.toGL ∈ TauCeti.elementarySubgroup (Fin k) R ↔ g ∈ elemSubgroup k R := fun {k} g ↦ by
    have hgen_eq : ∀ {i j : Fin k} (hij : i ≠ j) (r : R),
        (elemTransvec hij r).toGL = TauCeti.transvectionUnit hij r := fun hij r ↦ Units.ext <| by
      change (elemTransvec hij r).1 =
        (TauCeti.transvectionUnit hij r : Matrix (Fin k) (Fin k) R)
      rw [elemTransvec_val hij r, TauCeti.coe_transvectionUnit_eq_one_add_single]
    constructor
    · intro hg
      have hle : TauCeti.elementarySubgroup (Fin k) R ≤
          (elemSubgroup k R).map Matrix.SpecialLinearGroup.toGL :=
        TauCeti.elementarySubgroup_le_iff.mpr fun i j hij r ↦
          ⟨elemTransvec hij r, elemTransvec_mem hij r, hgen_eq hij r⟩
      obtain ⟨g', hg', hEq⟩ := hle hg
      rwa [← Matrix.SpecialLinearGroup.toGL_injective hEq]
    · intro hg
      obtain ⟨w, rfl⟩ := mem_elemSubgroup.mp hg
      let mkSt : FreeGroup (SteinbergGen k R) →* PureSteinberg k R :=
        QuotientGroup.mk' (Subgroup.normalClosure (steinbergRels k R))
      let φ : FreeGroup (SteinbergGen k R) →* GL (Fin k) R :=
        Matrix.SpecialLinearGroup.toGL.comp ((steinbergToSpecial k R).comp mkSt)
      obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective
        (Subgroup.normalClosure (steinbergRels k R)) w
      change φ f ∈ TauCeti.elementarySubgroup (Fin k) R
      refine FreeGroup.induction_on f ?_ ?_ ?_ ?_
      · rw [map_one]
        exact one_mem _
      · intro x
        change (elemTransvec x.neIdx x.val).toGL ∈ _
        rw [hgen_eq x.neIdx x.val]
        exact TauCeti.transvectionUnit_mem_elementarySubgroup x.neIdx x.val
      · intro x hx
        rw [map_inv]
        exact inv_mem hx
      · intro x y hx hy
        rw [map_mul]
        exact mul_mem hx hy
  rw [← hgen, PaperLib.Algebra.KTheory.toGL_stabilizeSL]
  exact TauCeti.map_stabilizeGL_elementarySubgroup_le hm ⟨A.toGL, (hgen A).mpr hA, rfl⟩

private theorem slPairEmbed_eq_stab {N : ℕ} (hN : 2 ≤ N) (R : Type*) [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    slPairEmbed hN R A = PaperLib.Algebra.KTheory.stabilizeSL hN A := by
  apply Subtype.ext
  ext i j
  rw [PaperLib.Algebra.KTheory.coe_stabilizeSL_apply]
  change (Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hN)))
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hN)))
    (Matrix.fromBlocks A.1 0 0 (1 : Matrix (Fin (N - 2)) (Fin (N - 2)) R))) i j = _
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  have hsymm : ∀ k : Fin N,
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hN))).symm k =
        if hk : (k : ℕ) < 2 then Sum.inl ⟨k, hk⟩
        else Sum.inr ⟨k - 2, by omega⟩ := fun k ↦ by
    apply (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hN))).injective
    rw [Equiv.apply_symm_apply]
    by_cases hk : (k : ℕ) < 2
    · simp only [hk, ↓reduceDIte, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply]
      ext
      simp
    · simp only [hk, ↓reduceDIte, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply]
      ext
      simp only [Fin.val_cast, Fin.val_natAdd]
      omega
  rw [hsymm i, hsymm j]
  by_cases hi : (i : ℕ) < 2
  · by_cases hj : (j : ℕ) < 2
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceDIte, and_false, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      rw [Matrix.one_apply_ne hne]
  · by_cases hj : (j : ℕ) < 2
    · simp only [hi, hj, ↓reduceDIte, false_and, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
      rw [Matrix.one_apply_ne hne]
    · simp only [hi, hj, ↓reduceDIte, false_and, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · have hsub : (⟨(i : ℕ) - 2, by omega⟩ : Fin (N - 2)) ≠ ⟨(j : ℕ) - 2, by omega⟩ := by
          intro h
          apply hij
          ext
          have hv : (i : ℕ) - 2 = (j : ℕ) - 2 := congrArg Fin.val h
          omega
        simp [hij, hsub]

private theorem mat2_ext {R : Type*} {M N : Matrix (Fin 2) (Fin 2) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private theorem mat2_of_eq {R : Type*} {a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : R}
    (h₁₁ : a₁₁ = b₁₁) (h₁₂ : a₁₂ = b₁₂) (h₂₁ : a₂₁ = b₂₁) (h₂₂ : a₂₂ = b₂₂) :
    Matrix.of ![![a₁₁, a₁₂], ![a₂₁, a₂₂]] = Matrix.of ![![b₁₁, b₁₂], ![b₂₁, b₂₂]] := by
  subst h₁₁ h₁₂ h₂₁ h₂₂
  rfl

private theorem mat2_eta {R : Type*} (M : Matrix (Fin 2) (Fin 2) R) :
    M = Matrix.of ![![M 0 0, M 0 1], ![M 1 0, M 1 1]] :=
  mat2_ext rfl rfl rfl rfl

private theorem mat2_mul {R : Type*} [CommRing R] (a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : R) :
    Matrix.of ![![a₁₁, a₁₂], ![a₂₁, a₂₂]] * Matrix.of ![![b₁₁, b₁₂], ![b₂₁, b₂₂]] =
      Matrix.of ![![a₁₁ * b₁₁ + a₁₂ * b₂₁, a₁₁ * b₁₂ + a₁₂ * b₂₂],
        ![a₂₁ * b₁₁ + a₂₂ * b₂₁, a₂₁ * b₁₂ + a₂₂ * b₂₂]] :=
  mat2_ext (by simp) (by simp) (by simp) (by simp)

private theorem elemTransvec2_01 {R : Type*} [CommRing R] (h01 : (0 : Fin 2) ≠ 1) (r : R) :
    (elemTransvec h01 r).1 = Matrix.of ![![1, r], ![0, 1]] := by
  rw [elemTransvec_val]
  exact mat2_ext (by simp) (by simp) (by simp) (by simp)

private theorem elemTransvec2_10 {R : Type*} [CommRing R] (h10 : (1 : Fin 2) ≠ 0) (r : R) :
    (elemTransvec h10 r).1 = Matrix.of ![![1, 0], ![r, 1]] := by
  rw [elemTransvec_val]
  exact mat2_ext (by simp) (by simp) (by simp) (by simp)

private theorem mat3_ext {R : Type*} {M N : Matrix (Fin 3) (Fin 3) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h02 : M 0 2 = N 0 2)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) (h12 : M 1 2 = N 1 2)
    (h20 : M 2 0 = N 2 0) (h21 : M 2 1 = N 2 1) (h22 : M 2 2 = N 2 2) : M = N := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
    · exact h02
  · fin_cases j
    · exact h10
    · exact h11
    · exact h12
  · fin_cases j
    · exact h20
    · exact h21
    · exact h22

private theorem mat3_of_eq {R : Type*}
    {a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ b₁₁ b₁₂ b₁₃ b₂₁ b₂₂ b₂₃ b₃₁ b₃₂ b₃₃ : R}
    (h₁₁ : a₁₁ = b₁₁) (h₁₂ : a₁₂ = b₁₂) (h₁₃ : a₁₃ = b₁₃)
    (h₂₁ : a₂₁ = b₂₁) (h₂₂ : a₂₂ = b₂₂) (h₂₃ : a₂₃ = b₂₃)
    (h₃₁ : a₃₁ = b₃₁) (h₃₂ : a₃₂ = b₃₂) (h₃₃ : a₃₃ = b₃₃) :
    Matrix.of ![![a₁₁, a₁₂, a₁₃], ![a₂₁, a₂₂, a₂₃], ![a₃₁, a₃₂, a₃₃]] =
      Matrix.of ![![b₁₁, b₁₂, b₁₃], ![b₂₁, b₂₂, b₂₃], ![b₃₁, b₃₂, b₃₃]] := by
  subst h₁₁ h₁₂ h₁₃ h₂₁ h₂₂ h₂₃ h₃₁ h₃₂ h₃₃
  rfl

private theorem mat3_mul {R : Type*} [CommRing R]
    (a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ b₁₁ b₁₂ b₁₃ b₂₁ b₂₂ b₂₃ b₃₁ b₃₂ b₃₃ : R) :
    Matrix.of ![![a₁₁, a₁₂, a₁₃], ![a₂₁, a₂₂, a₂₃], ![a₃₁, a₃₂, a₃₃]] *
      Matrix.of ![![b₁₁, b₁₂, b₁₃], ![b₂₁, b₂₂, b₂₃], ![b₃₁, b₃₂, b₃₃]] =
    Matrix.of ![![a₁₁ * b₁₁ + a₁₂ * b₂₁ + a₁₃ * b₃₁,
        a₁₁ * b₁₂ + a₁₂ * b₂₂ + a₁₃ * b₃₂, a₁₁ * b₁₃ + a₁₂ * b₂₃ + a₁₃ * b₃₃],
      ![a₂₁ * b₁₁ + a₂₂ * b₂₁ + a₂₃ * b₃₁,
        a₂₁ * b₁₂ + a₂₂ * b₂₂ + a₂₃ * b₃₂, a₂₁ * b₁₃ + a₂₂ * b₂₃ + a₂₃ * b₃₃],
      ![a₃₁ * b₁₁ + a₃₂ * b₂₁ + a₃₃ * b₃₁,
        a₃₁ * b₁₂ + a₃₂ * b₂₂ + a₃₃ * b₃₂, a₃₁ * b₁₃ + a₃₂ * b₂₃ + a₃₃ * b₃₃]] :=
  mat3_ext (by simp [add_assoc]) (by simp [add_assoc]) (by simp [add_assoc])
    (by simp [add_assoc]) (by simp [add_assoc]) (by simp [add_assoc])
    (by simp [add_assoc]) (by simp [add_assoc]) (by simp [add_assoc])

private theorem elemTransvec3_02 {R : Type*} [CommRing R] (h02 : (0 : Fin 3) ≠ 2) (r : R) :
    (elemTransvec h02 r).1 = Matrix.of ![![1, 0, r], ![0, 1, 0], ![0, 0, 1]] := by
  rw [elemTransvec_val]
  exact mat3_ext (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp)

private theorem elemTransvec3_20 {R : Type*} [CommRing R] (h20 : (2 : Fin 3) ≠ 0) (r : R) :
    (elemTransvec h20 r).1 = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![r, 0, 1]] := by
  rw [elemTransvec_val]
  exact mat3_ext (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp)

private theorem elemTransvec3_12 {R : Type*} [CommRing R] (h12 : (1 : Fin 3) ≠ 2) (r : R) :
    (elemTransvec h12 r).1 = Matrix.of ![![1, 0, 0], ![0, 1, r], ![0, 0, 1]] := by
  rw [elemTransvec_val]
  exact mat3_ext (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp)

private theorem elemTransvec3_21 {R : Type*} [CommRing R] (h21 : (2 : Fin 3) ≠ 1) (r : R) :
    (elemTransvec h21 r).1 = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, r, 1]] := by
  rw [elemTransvec_val]
  exact mat3_ext (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp)

private def weyl3 {R : Type*} [CommRing R] {i j : Fin 3} (hij : i ≠ j) (u : R) :
    Matrix.SpecialLinearGroup (Fin 3) R :=
  elemTransvec hij u * elemTransvec hij.symm (-u) * elemTransvec hij u

private theorem weyl3_mem {R : Type*} [CommRing R] {i j : Fin 3} (hij : i ≠ j) (u : R) :
    weyl3 hij u ∈ elemSubgroup 3 R :=
  (elemSubgroup 3 R).mul_mem
    ((elemSubgroup 3 R).mul_mem (elemTransvec_mem hij u) (elemTransvec_mem hij.symm (-u)))
    (elemTransvec_mem hij u)

private theorem weyl3_12_val {R : Type*} [CommRing R] (h12 : (1 : Fin 3) ≠ 2) (u : R)
    (hu : u * u = 1) : (weyl3 h12 u).1 = Matrix.of ![![1, 0, 0], ![0, 0, u], ![0, -u, 0]] := by
  change (elemTransvec h12 u).1 * (elemTransvec h12.symm (-u)).1 * (elemTransvec h12 u).1 = _
  rw [elemTransvec3_12, elemTransvec3_21, mat3_mul, mat3_mul]
  exact mat3_of_eq (by ring) (by ring) (by ring) (by ring)
    ((by ring : _ = 1 - u * u).trans (sub_eq_zero.mpr hu.symm))
    ((by ring : _ = u - u * (u * u - 1)).trans (by rw [hu, sub_self, mul_zero, sub_zero]))
    (by ring) (by ring) ((by ring : _ = 1 - u * u).trans (sub_eq_zero.mpr hu.symm))

private theorem weyl3_02_val {R : Type*} [CommRing R] (h02 : (0 : Fin 3) ≠ 2) (u : R)
    (hu : u * u = 1) : (weyl3 h02 u).1 = Matrix.of ![![0, 0, u], ![0, 1, 0], ![-u, 0, 0]] := by
  change (elemTransvec h02 u).1 * (elemTransvec h02.symm (-u)).1 * (elemTransvec h02 u).1 = _
  rw [elemTransvec3_02, elemTransvec3_20, mat3_mul, mat3_mul]
  exact mat3_of_eq ((by ring : _ = 1 - u * u).trans (sub_eq_zero.mpr hu.symm)) (by ring)
    ((by ring : _ = u - u * (u * u - 1)).trans (by rw [hu, sub_self, mul_zero, sub_zero]))
    (by ring) (by ring) (by ring) (by ring) (by ring)
    ((by ring : _ = 1 - u * u).trans (sub_eq_zero.mpr hu.symm))

private theorem eb3_val {R : Type*} [CommRing R] (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    (slPairEmbed (by norm_num : 2 ≤ 3) R A).1 =
      Matrix.of ![![A.1 0 0, A.1 0 1, 0], ![A.1 1 0, A.1 1 1, 0], ![0, 0, 1]] := by
  rw [slPairEmbed_eq_stab]
  exact mat3_ext
    (by simp [PaperLib.Algebra.KTheory.coe_stabilizeSL_apply])
    (by simp [PaperLib.Algebra.KTheory.coe_stabilizeSL_apply])
    (by simp [PaperLib.Algebra.KTheory.coe_stabilizeSL_apply])
    (by simp [PaperLib.Algebra.KTheory.coe_stabilizeSL_apply])
    (by simp [PaperLib.Algebra.KTheory.coe_stabilizeSL_apply])
    (by simp [PaperLib.Algebra.KTheory.coe_stabilizeSL_apply])
    (by simp [PaperLib.Algebra.KTheory.coe_stabilizeSL_apply])
    (by simp [PaperLib.Algebra.KTheory.coe_stabilizeSL_apply])
    (by simp [PaperLib.Algebra.KTheory.coe_stabilizeSL_apply])

private theorem sl2_same_top_row_mem_elem {R : Type*} [CommRing R]
    (A A' : Matrix.SpecialLinearGroup (Fin 2) R)
    (h00 : A'.1 0 0 = A.1 0 0) (h01 : A'.1 0 1 = A.1 0 1) (hA : A ∈ elemSubgroup 2 R) :
    A' ∈ elemSubgroup 2 R := by
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 :=
    (Matrix.det_fin_two A.1).symm.trans A.2
  have hdet' : A.1 0 0 * A'.1 1 1 - A.1 0 1 * A'.1 1 0 = 1 := by
    rw [← h00, ← h01, ← Matrix.det_fin_two]
    exact A'.2
  have h10 : (1 : Fin 2) ≠ 0 := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
  let r := A'.1 1 0 * A.1 1 1 - A'.1 1 1 * A.1 1 0
  suffices hEq : A' = elemTransvec h10 r * A by
    rw [hEq]
    exact (elemSubgroup 2 R).mul_mem (elemTransvec_mem h10 r) hA
  apply Subtype.ext
  change A'.1 = (elemTransvec h10 r).1 * A.1
  rw [mat2_eta A'.1, elemTransvec2_10 h10 r, mat2_eta A.1, mat2_mul]
  refine mat2_of_eq ((by ring : _ = A.1 0 0).trans h00.symm).symm
    ((by ring : _ = A.1 0 1).trans h01.symm).symm ?_ ?_
  · dsimp only [r]
    calc A'.1 1 0 = A'.1 1 0 * 1 - A.1 1 0 * (1 - 1) := by ring
      _ = A'.1 1 0 * (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) -
            A.1 1 0 * (A.1 0 0 * A'.1 1 1 - A.1 0 1 * A'.1 1 0 - 1) := by rw [hdet, hdet']
      _ = (A'.1 1 0 * A.1 1 1 - A'.1 1 1 * A.1 1 0) * A.1 0 0 + 1 * A.1 1 0 := by ring
  · dsimp only [r]
    calc A'.1 1 1 = A.1 1 1 * (1 - 1) + A'.1 1 1 * 1 := by ring
      _ = A.1 1 1 * (1 - (A.1 0 0 * A'.1 1 1 - A.1 0 1 * A'.1 1 0)) +
            A'.1 1 1 * (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) := by rw [hdet', hdet]
      _ = (A'.1 1 0 * A.1 1 1 - A'.1 1 1 * A.1 1 0) * A.1 0 1 + 1 * A.1 1 1 := by ring

private theorem sl2_zero_left_mem_elem {R : Type*} [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) (ha : A.1 0 0 = 0) :
    A ∈ elemSubgroup 2 R := by
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 :=
    (Matrix.det_fin_two A.1).symm.trans A.2
  rw [ha, zero_mul, zero_sub] at hdet
  have hbc : A.1 0 1 * A.1 1 0 = -1 :=
    (by ring : A.1 0 1 * A.1 1 0 = -(-(A.1 0 1 * A.1 1 0))).trans (by rw [hdet])
  have h01 : (0 : Fin 2) ≠ 1 := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
  let E := elemSubgroup 2 R
  let W := elemTransvec h01 (A.1 0 1) * elemTransvec h01.symm (A.1 1 0) * elemTransvec h01 (A.1 0 1)
  have hW_mem : W ∈ E := E.mul_mem
    (E.mul_mem (elemTransvec_mem h01 _) (elemTransvec_mem h01.symm _)) (elemTransvec_mem h01 _)
  have hW_val : W.1 = Matrix.of ![![0, A.1 0 1], ![A.1 1 0, 0]] := by
    change (elemTransvec h01 (A.1 0 1)).1 * (elemTransvec h01.symm (A.1 1 0)).1 *
      (elemTransvec h01 (A.1 0 1)).1 = _
    rw [elemTransvec2_01, elemTransvec2_10, mat2_mul, mat2_mul]
    have hbc1 : 1 + A.1 0 1 * A.1 1 0 = 0 := by rw [hbc, add_neg_cancel]
    refine mat2_of_eq ((by ring : _ = 1 + A.1 0 1 * A.1 1 0).trans hbc1) ?_ (by ring)
      ((by ring : _ = 1 + A.1 0 1 * A.1 1 0).trans hbc1)
    calc (1 * 1 + A.1 0 1 * A.1 1 0) * A.1 0 1 + (1 * 0 + A.1 0 1 * 1) * 1
        = (1 + A.1 0 1 * A.1 1 0) * A.1 0 1 + A.1 0 1 := by ring
      _ = 0 * A.1 0 1 + A.1 0 1 := by rw [hbc1]
      _ = A.1 0 1 := by ring
  exact sl2_same_top_row_mem_elem W A
    (ha.trans (congrArg (fun X : Matrix (Fin 2) (Fin 2) R ↦ X 0 0) hW_val).symm)
    (congrArg (fun X : Matrix (Fin 2) (Fin 2) R ↦ X 0 1) hW_val).symm hW_mem

private theorem sl2_cong_one_mem_elem {R : Type*} [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) {q : R} (hb : A.1 0 1 = 1 + A.1 0 0 * q) :
    A ∈ elemSubgroup 2 R := by
  have h01 : (0 : Fin 2) ≠ 1 := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
  let E := elemSubgroup 2 R
  let B := A * elemTransvec h01 (-q)
  let M := elemTransvec h01 (-A.1 0 0) *
    (elemTransvec h01 1 * elemTransvec h01.symm (-1) * elemTransvec h01 1)
  have hM_mem : M ∈ E := E.mul_mem (elemTransvec_mem h01 _)
    (E.mul_mem (E.mul_mem (elemTransvec_mem h01 _) (elemTransvec_mem h01.symm _))
      (elemTransvec_mem h01 _))
  have hM_val : M.1 = Matrix.of ![![A.1 0 0, 1], ![-1, 0]] := by
    change (elemTransvec h01 (-A.1 0 0)).1 *
      ((elemTransvec h01 1).1 * (elemTransvec h01.symm (-1)).1 * (elemTransvec h01 1).1) = _
    rw [elemTransvec2_01 h01 (-A.1 0 0), elemTransvec2_01 h01 1, elemTransvec2_10 h01.symm (-1),
      mat2_mul, mat2_mul, mat2_mul]
    exact mat2_of_eq (by ring) (by ring) (by ring) (by ring)
  have hB_top : B.1 = Matrix.of ![![A.1 0 0, 1],
      ![A.1 1 0 * 1 + A.1 1 1 * 0, A.1 1 0 * (-q) + A.1 1 1 * 1]] := by
    refine (congrArg₂ (· * ·) (mat2_eta A.1) (elemTransvec2_01 h01 (-q))).trans ?_
    rw [mat2_mul]
    exact mat2_of_eq (by ring) ((by ring : _ = A.1 0 1 - A.1 0 0 * q).trans
      (by rw [hb, add_sub_cancel_right])) rfl rfl
  have hB_mem : B ∈ E := sl2_same_top_row_mem_elem M B
    ((congrArg (fun X : Matrix (Fin 2) (Fin 2) R ↦ X 0 0) hB_top).trans
      (congrArg (fun X : Matrix (Fin 2) (Fin 2) R ↦ X 0 0) hM_val).symm)
    ((congrArg (fun X : Matrix (Fin 2) (Fin 2) R ↦ X 0 1) hB_top).trans
      (congrArg (fun X : Matrix (Fin 2) (Fin 2) R ↦ X 0 1) hM_val).symm) hM_mem
  rw [show A = B * (elemTransvec h01 (-q))⁻¹ by
    dsimp only [B]
    group]
  exact E.mul_mem hB_mem (E.inv_mem (elemTransvec_mem h01 _))

/-- **Mennicke's `3 × 3` Multiplicativity Identity**: for `4 ≤ N`, two `SL_2(R)` matrices sharing
top-left entry `a` multiply in their `(0, 1)` entry modulo `elemSubgroup N R`
(`\label{lem:gs-afg-mennicke}`). -/
theorem mennicke_row_mul_mod_elem (R : Type*) [CommRing R]
    {N : ℕ} (hN : 4 ≤ N) (A₁ A₂ : Matrix.SpecialLinearGroup (Fin 2) R)
    (ha : A₁.1 0 0 = A₂.1 0 0) :
    ∃ A₃ : Matrix.SpecialLinearGroup (Fin 2) R,
      A₃.1 0 0 = A₁.1 0 0 ∧ A₃.1 0 1 = A₁.1 0 1 * A₂.1 0 1 ∧
      (slPairEmbed (by omega : 2 ≤ N) R A₁ * slPairEmbed (by omega : 2 ≤ N) R A₂) *
        (slPairEmbed (by omega : 2 ≤ N) R A₃)⁻¹ ∈ elemSubgroup N R := by
  let a := A₁.1 0 0
  let b₁ := A₁.1 0 1
  let c₁ := A₁.1 1 0
  let d₁ := A₁.1 1 1
  let b₂ := A₂.1 0 1
  let c₂ := A₂.1 1 0
  let d₂ := A₂.1 1 1
  have hdet₁ : a * d₁ - b₁ * c₁ = 1 := (Matrix.det_fin_two A₁.1).symm.trans A₁.2
  have hdet₂ : a * d₂ - b₂ * c₂ = 1 := by
    dsimp only [a, b₂, c₂, d₂]
    rw [ha, ← Matrix.det_fin_two]
    exact A₂.2
  let A₃_mat : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of ![![a, b₁ * b₂], ![-c₁ * c₂, d₂ - c₂ * d₁ * b₂]]
  have hdet₃ : A₃_mat.det = 1 := by
    rw [Matrix.det_fin_two]
    dsimp only [A₃_mat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc a * (d₂ - c₂ * d₁ * b₂) - b₁ * b₂ * (-c₁ * c₂)
        = (a * d₂ - b₂ * c₂) - c₂ * b₂ * (a * d₁ - b₁ * c₁ - 1) := by ring
      _ = 1 - c₂ * b₂ * (1 - 1) := by rw [hdet₂, hdet₁]
      _ = 1 := by ring
  let A₃ : Matrix.SpecialLinearGroup (Fin 2) R := ⟨A₃_mat, hdet₃⟩
  refine ⟨A₃, rfl, rfl, ?_⟩
  let _ : (elemSubgroup N R).Normal := elemSubgroup_normal_of_three_le R (by omega)
  let π := QuotientGroup.mk' (elemSubgroup N R)
  rw [mem_elem_iff_mk, map_mul, map_inv, mul_inv_eq_one]
  let ι3 := PaperLib.Algebra.KTheory.stabilizeSL (R := R) (by omega : 3 ≤ N)
  let eb3 := slPairEmbed (by norm_num : 2 ≤ 3) R
  let φ := π.comp ι3
  have hφ_elem : ∀ u : Matrix.SpecialLinearGroup (Fin 3) R, u ∈ elemSubgroup 3 R → φ u = 1 :=
    fun u hu ↦ (mem_elem_iff_mk (ι3 u)).mp (stabilizeSL_mem_elem (by omega : 3 ≤ N) hu)
  have hcomp : ∀ B : Matrix.SpecialLinearGroup (Fin 2) R,
      π (slPairEmbed (by omega : 2 ≤ N) R B) = φ (eb3 B) := fun B ↦ by
    change π (slPairEmbed (by omega : 2 ≤ N) R B) = π (ι3 (eb3 B))
    rw [slPairEmbed_eq_stab, slPairEmbed_eq_stab,
      PaperLib.Algebra.KTheory.stabilizeSL_stabilizeSL]
  rw [map_mul, hcomp A₁, hcomp A₂, hcomp A₃]
  have h02 : (0 : Fin 3) ≠ 2 := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
  have h12 : (1 : Fin 3) ≠ 2 := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
  let P₂ := weyl3 h12 1 * weyl3 h02 (-1) * eb3 A₂ * weyl3 h02 1
  have hφP₂ : φ P₂ = φ (eb3 A₂) := by
    dsimp only [P₂]
    rw [map_mul, map_mul, map_mul, hφ_elem _ (weyl3_mem h12 1), hφ_elem _ (weyl3_mem h02 (-1)),
      hφ_elem _ (weyl3_mem h02 1), one_mul, one_mul, mul_one]
  let M₃ := elemTransvec h12.symm c₂ * (eb3 A₁ * P₂ * elemTransvec h02 (-b₁)) *
    elemTransvec h02.symm (-c₁) * elemTransvec h12.symm (-(d₁ * b₂))
  have hA₃_eq : weyl3 h12 (-1) * M₃ = eb3 A₃ := by
    apply Subtype.ext
    have hP₂_val : P₂.1 = Matrix.of ![![1, 0, 0], ![0, b₂, a], ![0, -d₂, -c₂]] := by
      change (weyl3 h12 1).1 * (weyl3 h02 (-1)).1 * (eb3 A₂).1 * (weyl3 h02 1).1 = _
      rw [weyl3_12_val h12 1 (mul_one 1), weyl3_02_val h02 (-1) (by ring), eb3_val A₂, ← ha,
        weyl3_02_val h02 1 (mul_one 1), mat3_mul, mat3_mul, mat3_mul]
      dsimp only [a, b₂, c₂, d₂]
      exact mat3_of_eq (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
        (by ring) (by ring) (by ring)
    have hM₁_val : (eb3 A₁ * P₂ * elemTransvec h02 (-b₁)).1 =
        Matrix.of ![![a, b₁ * b₂, 0], ![c₁, d₁ * b₂, 1], ![0, -d₂, -c₂]] := by
      change (eb3 A₁).1 * P₂.1 * (elemTransvec h02 (-b₁)).1 = _
      rw [eb3_val A₁, hP₂_val, elemTransvec3_02, mat3_mul, mat3_mul]
      dsimp only [a, b₁, c₁, d₁]
      refine mat3_of_eq (by ring) (by ring) (by ring) (by ring) (by ring) ?_
        (by ring) (by ring) (by ring)
      exact (by ring : _ = A₁.1 0 0 * A₁.1 1 1 - A₁.1 0 1 * A₁.1 1 0).trans hdet₁
    change (weyl3 h12 (-1)).1 * ((elemTransvec h12.symm c₂).1 *
      (eb3 A₁ * P₂ * elemTransvec h02 (-b₁)).1 *
      (elemTransvec h02.symm (-c₁)).1 * (elemTransvec h12.symm (-(d₁ * b₂))).1) = (eb3 A₃).1
    rw [weyl3_12_val h12 (-1) (by ring), elemTransvec3_21 h12.symm c₂, hM₁_val,
      elemTransvec3_20 h02.symm (-c₁), elemTransvec3_21 h12.symm (-(d₁ * b₂)), eb3_val A₃,
      mat3_mul, mat3_mul, mat3_mul, mat3_mul]
    dsimp only [A₃, A₃_mat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact mat3_of_eq (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
      (by ring) (by ring) (by ring)
  rw [← hA₃_eq, ← hφP₂]
  dsimp only [M₃]
  simp only [map_mul, hφ_elem _ (weyl3_mem h12 (-1)),
    hφ_elem _ (elemTransvec_mem h12.symm c₂), hφ_elem _ (elemTransvec_mem h02 (-b₁)),
    hφ_elem _ (elemTransvec_mem h02.symm (-c₁)),
    hφ_elem _ (elemTransvec_mem h12.symm (-(d₁ * b₂))), one_mul, mul_one]

private theorem mennicke_pow_mod_elem {R : Type*} [CommRing R]
    {N : ℕ} (hN : 4 ≤ N) (A : Matrix.SpecialLinearGroup (Fin 2) R) (n : ℕ) :
    ∃ An : Matrix.SpecialLinearGroup (Fin 2) R,
      An.1 0 0 = A.1 0 0 ∧ An.1 0 1 = (A.1 0 1) ^ (n + 1) ∧
      (slPairEmbed (by omega : 2 ≤ N) R A) ^ (n + 1) *
        (slPairEmbed (by omega : 2 ≤ N) R An)⁻¹ ∈ elemSubgroup N R := by
  induction n with
  | zero =>
    refine ⟨A, rfl, (pow_one _).symm, ?_⟩
    rw [pow_one, mul_inv_cancel]
    exact (elemSubgroup N R).one_mem
  | succ n ih =>
    obtain ⟨An, h00, h01, hmem⟩ := ih
    obtain ⟨An1, h1_00, h1_01, hmem1⟩ := mennicke_row_mul_mod_elem R hN An A h00
    refine ⟨An1, h1_00.trans h00, by rw [h1_01, h01, ← pow_succ], ?_⟩
    let _ : (elemSubgroup N R).Normal := elemSubgroup_normal_of_three_le R (by omega)
    rw [mem_elem_iff_mk, map_mul, map_inv, mul_inv_eq_one, pow_succ, map_mul,
      quot_elem_eq hmem, ← map_mul, quot_elem_eq hmem1]


private theorem exists_pow_mem_elem_numberField (F₀ : Type*) [Field F₀] [NumberField F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 4 ≤ N)
    (g : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) :
    ∃ m : ℕ, 0 < m ∧ g ^ m ∈ elemSubgroup N (𝓞 F₀) := by
  let _ : (elemSubgroup N (𝓞 F₀)).Normal := elemSubgroup_normal_of_three_le (𝓞 F₀) (by omega)
  obtain ⟨A, hAg⟩ := exists_slPairEmbed_coset (𝓞 F₀) hBass (by omega : 3 ≤ N) g
  let eb01 := slPairEmbed (by omega : 2 ≤ N) (𝓞 F₀)
  have h2_to_N : ∀ B : Matrix.SpecialLinearGroup (Fin 2) (𝓞 F₀),
      B ∈ elemSubgroup 2 (𝓞 F₀) → eb01 B ∈ elemSubgroup N (𝓞 F₀) := fun B hB ↦
    slPairEmbed_mem_elem (by omega : 2 ≤ N) hB
  by_cases ha0 : A.1 0 0 = 0
  · refine ⟨1, Nat.one_pos, ?_⟩
    rw [pow_one, mem_elem_iff_mk, quot_elem_eq hAg, ← mem_elem_iff_mk]
    exact h2_to_N A (sl2_zero_left_mem_elem A ha0)
  · let a := A.1 0 0
    let b := A.1 0 1
    let c := A.1 1 0
    have hdet : a * A.1 1 1 - b * c = 1 := (Matrix.det_fin_two A.1).symm.trans A.2
    let I : Ideal (𝓞 F₀) := Ideal.span ({a} : Set (𝓞 F₀))
    have hI_ne : I ≠ ⊥ := fun hbot ↦ ha0 (Ideal.span_singleton_eq_bot.mp hbot)
    let Q := 𝓞 F₀ ⧸ I
    have _ : Finite Q := Ideal.finiteQuotientOfFreeOfNeBot I hI_ne
    have _ : Finite Qˣ :=
      Finite.of_injective (fun v : Qˣ ↦ (v.val, v.inv)) fun _ _ hv ↦
        Units.ext (congrArg Prod.fst hv)
    let mkQ : 𝓞 F₀ →+* Q := Ideal.Quotient.mk I
    have hmk_a : mkQ a = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton a))
    have hbc_unit : mkQ b * (-mkQ c) = 1 := by
      have hmap := congrArg mkQ hdet
      rw [map_sub, map_mul, map_mul, map_one, hmk_a, zero_mul, zero_sub] at hmap
      exact (by ring : mkQ b * (-mkQ c) = -(mkQ b * mkQ c)).trans hmap
    let uQ : Qˣ := ⟨mkQ b, -mkQ c, hbc_unit, by rw [mul_comm, hbc_unit]⟩
    let m : ℕ := Nat.card Qˣ
    have hm_pos : 0 < m := Nat.card_pos
    have hu_pow : uQ ^ m = 1 := pow_card_eq_one'
    have hbm_mk : mkQ (b ^ m) = 1 := (map_pow mkQ b m).trans (congrArg Units.val hu_pow)
    have hsub_mem : b ^ m - 1 ∈ I :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hbm_mk, map_one, sub_self])
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hsub_mem
    have hbm_eq : b ^ m = 1 + a * q := (by ring : b ^ m = 1 + (b ^ m - 1)).trans (by rw [hq])
    obtain ⟨Am, hAm00, hAm01, hAm_mem⟩ := mennicke_pow_mod_elem hN A (m - 1)
    rw [Nat.sub_add_cancel hm_pos] at hAm01 hAm_mem
    have hAm_N : eb01 Am ∈ elemSubgroup N (𝓞 F₀) :=
      h2_to_N Am (sl2_cong_one_mem_elem Am (by rw [hAm01, hAm00, hbm_eq]))
    exact ⟨m, hm_pos, by
      rwa [mem_elem_iff_mk, map_pow, quot_elem_eq hAg, ← map_pow, quot_elem_eq hAm_mem,
        ← mem_elem_iff_mk]⟩


/-! ### 2. Congruence Finite Index and Discrete Archimedean Embedding -/

/-- **Congruence Finite Index (`5 ≤ N`)**: over every number field `F₀`, both
`pureCongThree F₀ N ⊓ elemSubgroup N (𝓞 F₀)` in `SL_N(𝓞 F₀)` and `congElem F₀ N` in
`elemSubgroup N (𝓞 F₀)` have finite index (`\label{thm:gs-afg-index}`). -/
theorem finite_index_cong (F₀ : Type*) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 5 ≤ N) :
    (pureCongThree F₀ N ⊓ elemSubgroup N (𝓞 F₀)).FiniteIndex ∧
      (congElem F₀ N).FiniteIndex := by
  have h3_ne : (3 : 𝓞 F₀) ≠ 0 := fun h0 ↦ by
    have h := congrArg (algebraMap (𝓞 F₀) F₀) h0
    norm_num at h
  let Q3 := 𝓞 F₀ ⧸ Ideal.span {(3 : 𝓞 F₀)}
  have _ : Finite Q3 :=
    Ring.HasFiniteQuotients.finiteQuotient (Submodule.span_singleton_eq_bot.not.mpr h3_ne)
  have _ : Finite (Matrix.SpecialLinearGroup (Fin N) Q3) := Subtype.finite
  have _ : (pureCongThree F₀ N).FiniteIndex :=
    Subgroup.finiteIndex_ker (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk _))
  have _ : (congElem F₀ N).FiniteIndex :=
    (inferInstance : ((pureCongThree F₀ N).subgroupOf (elemSubgroup N (𝓞 F₀))).FiniteIndex)
  have hBass : HasBassStab (𝓞 F₀) := hasBassStab_ringOfIntegers F₀
  have _ : (elemSubgroup N (𝓞 F₀)).Normal := elemSubgroup_normal_of_three_le (𝓞 F₀) (by omega)
  have hComm := comm_mem_elem_of_hasBassStab (𝓞 F₀) hBass (by omega : 4 ≤ N)
  let Q := Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) ⧸ elemSubgroup N (𝓞 F₀)
  let _ : CommGroup Q :=
    { (inferInstance : Group Q) with
      mul_comm := fun a b ↦ Quotient.inductionOn₂' a b fun x y ↦ by
        change QuotientGroup.mk (x * y) = QuotientGroup.mk (y * x)
        rw [QuotientGroup.eq]
        have hc := hComm y⁻¹ x⁻¹
        have heq : ⁅y⁻¹, x⁻¹⁆ = (x * y)⁻¹ * (y * x) := by
          rw [commutatorElement_def]
          group
        rwa [heq] at hc }
  have hfg_sl : Group.FG (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) := fg_sl_int F₀ hN
  have hfg_Q : Group.FG Q :=
    Group.fg_of_surjective (QuotientGroup.mk'_surjective (elemSubgroup N (𝓞 F₀)))
  have hfg_add : AddGroup.FG (Additive Q) := AddGroup.fg_iff_mul_fg.mpr hfg_Q
  have htors : ∀ a : Additive Q, a ∈ addTorsionSubgroup (Additive Q) := fun a ↦ by
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (elemSubgroup N (𝓞 F₀)) (Additive.toMul a)
    obtain ⟨m, hm_pos, hm_mem⟩ :=
      exists_pow_mem_elem_numberField F₀ hBass (by omega : 4 ≤ N) g
    rw [mem_addTorsionSubgroup_iff]
    refine ⟨m, hm_pos, ?_⟩
    rw [← ofMul_toMul a, ← hg, ← ofMul_pow, ← map_pow]
    have hq1 : QuotientGroup.mk' (elemSubgroup N (𝓞 F₀)) (g ^ m) = 1 :=
      (QuotientGroup.eq_one_iff (g ^ m)).mpr hm_mem
    rw [hq1, ofMul_one]
  have hfin_add : Finite (Additive Q) :=
    (finite_and_subsingleton_of_fg_torsion (Additive Q) hfg_add htors).1
  have _ : Finite Q := Finite.of_equiv (Additive Q) Additive.toMul
  have _ : (elemSubgroup N (𝓞 F₀)).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨inferInstance, inferInstance⟩

/-- Diagonal archimedean embedding `congElem F₀ N →* ArchProd F₀ N`
(`\label{def:gs-afg-embed}`). -/
@[expose]
def congEmbed (F₀ : Type*) [Field F₀] (N : ℕ) :
    congElem F₀ N →* ArchProd F₀ N :=
  (archEmbed F₀ N).comp ((elemSubgroup N (𝓞 F₀)).subtype.comp (congElem F₀ N).subtype)

/-- Evaluation `congEmbed F₀ N γ = archEmbed F₀ N γ.1.1` (`\label{def:gs-afg-embed}`). -/
@[scoped simp]
theorem congEmbed_apply {F₀ : Type*} [Field F₀] {N : ℕ} (γ : congElem F₀ N) :
    congEmbed F₀ N γ = archEmbed F₀ N γ.1.1 :=
  rfl

/-- Injectivity of `congEmbed F₀ N` over every number field `F₀`
(`\label{def:gs-afg-embed}`). -/
theorem congEmbed_inj (F₀ : Type*) [Field F₀] [NumberField F₀] (N : ℕ) :
    Function.Injective (congEmbed F₀ N) :=
  (archEmbed_inj F₀ N).comp (Subtype.val_injective.comp Subtype.val_injective)

/-- Discrete image of `congEmbed F₀ N` in `ArchProd F₀ N` (`\label{def:gs-afg-embed}`). -/
theorem discrete_cong (F₀ : Type*) [Field F₀] [NumberField F₀] (N : ℕ) :
    ∃ U : Set (ArchProd F₀ N), IsOpen U ∧ (1 : ArchProd F₀ N) ∈ U ∧
      ∀ γ : congElem F₀ N, congEmbed F₀ N γ ∈ U → γ = 1 := by
  have hdisc : DiscreteTopology (archEmbed F₀ N).range := discrete_archEmbed F₀ N
  let oneSub : (archEmbed F₀ N).range := ⟨1, ⟨1, map_one _⟩⟩
  have hopen_sub : IsOpen ({oneSub} : Set (archEmbed F₀ N).range) := isOpen_discrete _
  rcases isOpen_induced_iff.mp hopen_sub with ⟨U, hU_open, hU_pre⟩
  refine ⟨U, hU_open, ?_, fun γ hγU ↦ ?_⟩
  · have hmem : oneSub ∈ Subtype.val ⁻¹' U := by
      rw [hU_pre]
      rfl
    exact hmem
  · have hmem : (⟨archEmbed F₀ N γ.1.1, ⟨γ.1.1, rfl⟩⟩ : (archEmbed F₀ N).range) ∈
        Subtype.val ⁻¹' U := hγU
    rw [hU_pre] at hmem
    have heq : congEmbed F₀ N γ = congEmbed F₀ N 1 := by
      simpa only [Set.mem_singleton_iff, Subtype.ext_iff, map_one, congEmbed_apply] using hmem
    exact congEmbed_inj F₀ N heq

/-! ### 3. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness exercising `fg_sl_int` and `congEmbed_inj` over `ℚ` at rank `12`
(`\label{prop:gs-afg-ground}`). -/
theorem ground_arith_fg :
    Group.FG (Matrix.SpecialLinearGroup (Fin 12) (𝓞 ℚ)) ∧
      Function.Injective (congEmbed ℚ 12) :=
  ⟨fg_sl_int ℚ (by omega), congEmbed_inj ℚ 12⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.ArithmeticFiniteGen

end
