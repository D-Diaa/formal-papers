/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicSiegelReduction
public import PaperLib.NumberTheory.Automorphic.GodementJacquetZeta.CuspidalModulus

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Mahler Quotient Height Lower Bound and Contragredient Polynomial Comparison

Under standard Lean axioms, building on
`PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicSiegelReduction`
and `PaperLib.NumberTheory.Automorphic.GodementJacquetZeta.CuspidalModulus`, this module proves a
uniform positive lower bound on the Mahler quotient height $\mathcal{M}_n(g)$ and global polynomial
domination $\mathcal{M}_n({}^t g^{-1}) \le C \cdot \mathcal{M}_n(g)^n$ under the contragredient
involution on $\mathrm{GL}_n(\mathbb{A}_F)$:

1. **Mahler height lower bound and contragredient polynomial domination**:
   `AutomorphicForm.mahlerHeight_ge_pos_const` and
   `AutomorphicForm.mahlerHeight_contragredientGL_le`.

## Main declarations

- `AutomorphicForm.mahlerHeight_ge_pos_const`,
  `AutomorphicForm.mahlerHeight_contragredientGL_le`.

## Source clarifications

None.
-/

public noncomputable section

open Filter Function IsDedekindDomain Matrix NumberField Set Topology
open NumberField.AdelicTheta.Global NumberField.InfinitePlace NumberField.mixedEmbedding
open TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators ENNReal Matrix MatrixGroups NNReal
open scoped NumberField NumberField.AdeleRing

open AutomorphicForm
namespace PaperLib
namespace AutomorphicForm.RankinSelberg

attribute [local instance] Classical.propDecidable

section MahlerAndContragredient

private lemma siegel_torus_step_ratio {n : ℕ} {c' : ℝ} (hc'_pos : 0 < c') (hc'_le : c' ≤ 1)
    {t : Fin n → ℝ≥0ˣ}
    (hrat : ∀ (r : ℕ) (hr : r + 1 < n),
      c' ≤ ((t ⟨r, Nat.lt_of_succ_lt hr⟩ : ℝ≥0) : ℝ) / ((t ⟨r + 1, hr⟩ : ℝ≥0) : ℝ)) :
    ∀ (k a : ℕ) (hak : a + k < n),
      c' ^ k * ((t ⟨a + k, hak⟩ : ℝ≥0) : ℝ) ≤ ((t ⟨a, by omega⟩ : ℝ≥0) : ℝ)
  | 0, a, hak => by simp
  | k + 1, a, hak => by
    have hk_lt : a + k < n := Nat.lt_of_succ_lt hak
    have ih := siegel_torus_step_ratio hc'_pos hc'_le hrat k a hk_lt
    have hstep := hrat (a + k) hak
    have hpos_next : (0 : ℝ) < ((t ⟨a + k + 1, hak⟩ : ℝ≥0) : ℝ) :=
      NNReal.coe_pos.mpr (t _).ne_zero.bot_lt
    have hmul_step : c' * ((t ⟨a + k + 1, hak⟩ : ℝ≥0) : ℝ) ≤ ((t ⟨a + k, hk_lt⟩ : ℝ≥0) : ℝ) :=
      (le_div_iff₀ hpos_next).mp hstep
    calc c' ^ (k + 1) * ((t ⟨a + (k + 1), hak⟩ : ℝ≥0) : ℝ)
        = c' ^ k * (c' * ((t ⟨a + k + 1, hak⟩ : ℝ≥0) : ℝ)) := by
            rw [pow_succ, mul_assoc]
            rfl
      _ ≤ c' ^ k * ((t ⟨a + k, hk_lt⟩ : ℝ≥0) : ℝ) :=
          mul_le_mul_of_nonneg_left hmul_step (pow_nonneg hc'_pos.le k)
      _ ≤ ((t ⟨a, by omega⟩ : ℝ≥0) : ℝ) := ih

private lemma siegel_torus_pow_n_le {n : ℕ} {c' : ℝ} (hc'_pos : 0 < c') (hc'_le : c' ≤ 1)
    {t : Fin n → ℝ≥0ˣ}
    (hrat : ∀ (r : ℕ) (hr : r + 1 < n),
      c' ≤ ((t ⟨r, Nat.lt_of_succ_lt hr⟩ : ℝ≥0) : ℝ) / ((t ⟨r + 1, hr⟩ : ℝ≥0) : ℝ))
    {i j : Fin n} (hij : i ≤ j) :
    c' ^ n * ((t j : ℝ≥0) : ℝ) ≤ ((t i : ℝ≥0) : ℝ) := by
  have hk_lt : i.1 + (j.1 - i.1) < n := by
    have hij' : i.1 ≤ j.1 := hij
    rw [Nat.add_sub_cancel' hij']
    exact j.isLt
  have hstep := siegel_torus_step_ratio hc'_pos hc'_le hrat (j.1 - i.1) i.1 hk_lt
  have hj_eq : (⟨i.1 + (j.1 - i.1), hk_lt⟩ : Fin n) = j :=
    Fin.ext (Nat.add_sub_cancel' hij)
  rw [hj_eq] at hstep
  have hpow_le : c' ^ n ≤ c' ^ (j.1 - i.1) :=
    pow_le_pow_of_le_one hc'_pos.le hc'_le (by omega)
  have htj_nn : (0 : ℝ) ≤ ((t j : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  exact (mul_le_mul_of_nonneg_right hpow_le htj_nn).trans hstep

/-- Uniform positive lower bound $\mathcal{M}_n(g) \ge c_0 > 0$ on $\mathrm{GL}_n(\mathbb{A}_F)$. -/
theorem mahlerHeight_ge_pos_const (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ g : GL (Fin n) (AdeleRing (𝓞 F) F), c₀ ≤ mahlerHeight g := by
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨1, zero_lt_one, fun g ↦ (mahlerHeight_zero_rank g).symm.le⟩
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    obtain ⟨c_n, _, _, hc_n, _, _, _, _, hsieg⟩ := exists_siegel_representative F n
    let c' : ℝ := min c_n 1
    have hc'_pos : 0 < c' := lt_min hc_n zero_lt_one
    have hc'_le : c' ≤ 1 := min_le_right _ _
    refine ⟨c' ^ n, pow_pos hc'_pos n, fun g ↦ ?_⟩
    obtain ⟨_, _, t, _, _, _, _, hrat, hmah⟩ := hsieg g
    have hrat' : ∀ (r : ℕ) (hr : r + 1 < n),
        c' ≤ ((t ⟨r, Nat.lt_of_succ_lt hr⟩ : ℝ≥0) : ℝ) / ((t ⟨r + 1, hr⟩ : ℝ≥0) : ℝ) :=
      fun r hr ↦ (min_le_left c_n 1).trans (hrat r hr)
    rw [(hmah hn1).2]
    let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn1 zero_lt_one⟩
    have ht_last_pos : (0 : ℝ) < ((t i_last : ℝ≥0) : ℝ) :=
      NNReal.coe_pos.mpr (t i_last).ne_zero.bot_lt
    rw [le_div_iff₀ ht_last_pos]
    have hprod_ge : (c' ^ n * ((t i_last : ℝ≥0) : ℝ)) ^ n ≤
        (((∏ i : Fin n, t i : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
      have hcoe_prod : (((∏ i : Fin n, t i : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
          ∏ i : Fin n, ((t i : ℝ≥0) : ℝ) := by
        change ((Units.coeHom ℝ≥0) (∏ i : Fin n, t i) : ℝ) = _
        rw [map_prod, NNReal.coe_prod]
        rfl
      have hpow_const : (c' ^ n * ((t i_last : ℝ≥0) : ℝ)) ^ n =
          ∏ _ : Fin n, (c' ^ n * ((t i_last : ℝ≥0) : ℝ)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hcoe_prod, hpow_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (pow_nonneg hc'_pos.le n) ht_last_pos.le)
        fun i _ ↦ siegel_torus_pow_n_le hc'_pos hc'_le hrat' (Nat.le_sub_one_of_lt i.isLt)
    have hbase_nn : 0 ≤ c' ^ n * ((t i_last : ℝ≥0) : ℝ) :=
      mul_nonneg (pow_nonneg hc'_pos.le n) ht_last_pos.le
    calc c' ^ n * ((t i_last : ℝ≥0) : ℝ)
        = ((c' ^ n * ((t i_last : ℝ≥0) : ℝ)) ^ n) ^ ((n : ℝ)⁻¹) := by
            rw [← Real.rpow_natCast (_ * _), ← Real.rpow_mul hbase_nn,
              mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn0), Real.rpow_one]
      _ ≤ (((∏ i : Fin n, t i : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg hbase_nn n) hprod_ge (inv_nonneg.mpr (Nat.cast_nonneg n))

private lemma adelicRowHeight_one_single {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (j₀ : Fin n) {c : F} (hc : c ≠ 0) :
    adelicRowHeight (1 : GL (Fin n) (AdeleRing (𝓞 F) F))
      (Pi.single (M := fun _ ↦ F) j₀ c) = 1 := by
  let u_c : Fˣ := Units.mk0 c hc
  have hsmul : Pi.single (M := fun _ ↦ F) j₀ c =
      (u_c : F) • Pi.single (M := fun _ ↦ F) j₀ (1 : F) := by
    funext i
    by_cases hij : i = j₀
    · subst hij
      simp [u_c]
    · simp [Pi.single_eq_of_ne hij]
  rw [hsmul, adelicRowHeight_smul_unit]
  have hs_ne : Pi.single (M := fun _ ↦ F) j₀ (1 : F) ≠ 0 :=
    fun h0 ↦ one_ne_zero (by simpa only [Pi.single_eq_same, Pi.zero_apply] using congrFun h0 j₀)
  rw [adelicRowHeight_eq_of_ne_zero _ hs_ne]
  have harch_one :
      (∏ w : InfinitePlace F,
        (Real.sqrt (∑ j : Fin n,
          ‖∑ i : Fin n,
            algebraMap F w.Completion (Pi.single (M := fun _ ↦ F) j₀ (1 : F) i) *
              ((1 : GL (Fin n) (AdeleRing (𝓞 F) F)).val i j).1 w‖ ^ 2)) ^ w.mult) = 1 := by
    refine Finset.prod_eq_one fun w _ ↦ ?_
    have hsum_w : (∑ j : Fin n,
        ‖∑ i : Fin n,
          algebraMap F w.Completion (Pi.single (M := fun _ ↦ F) j₀ (1 : F) i) *
            ((1 : GL (Fin n) (AdeleRing (𝓞 F) F)).val i j).1 w‖ ^ 2) = 1 := by
      have hent : ∀ j : Fin n,
          (∑ i : Fin n,
            algebraMap F w.Completion (Pi.single (M := fun _ ↦ F) j₀ (1 : F) i) *
              ((1 : GL (Fin n) (AdeleRing (𝓞 F) F)).val i j).1 w) =
            if j = j₀ then 1 else 0 := by
        intro j
        rw [Finset.sum_eq_single j₀
          (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, map_zero, zero_mul])
          (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, map_one, one_mul]
        by_cases hjj : j = j₀
        · subst hjj
          have h1w : ((1 : AdeleRing (𝓞 F) F).1 w) = 1 := rfl
          rw [Units.val_one, Matrix.one_apply_eq, h1w]
          simp
        · have h0w : ((0 : AdeleRing (𝓞 F) F).1 w) = 0 := rfl
          rw [Units.val_one, Matrix.one_apply_ne (Ne.symm hjj), h0w]
          simp [hjj]
      simp_rw [hent]
      rw [Finset.sum_eq_single j₀
        (fun j _ hj ↦ by simp [hj])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    rw [hsum_w, Real.sqrt_one, one_pow]
  have hfin_one :
      (∏ᶠ v : HeightOneSpectrum (𝓞 F),
        ((((Finset.univ : Finset (Fin n)).sup fun j ↦
          (‖∑ i : Fin n,
            algebraMap F (v.adicCompletion F) (Pi.single (M := fun _ ↦ F) j₀ (1 : F) i) *
              ((1 : GL (Fin n) (AdeleRing (𝓞 F) F)).val i j).2 v‖₊ : ℝ≥0)) : ℝ≥0) : ℝ)) = 1 := by
    refine finprod_eq_one_of_forall_eq_one fun v ↦ ?_
    have hent_v : ∀ j : Fin n,
        (‖∑ i : Fin n,
          algebraMap F (v.adicCompletion F) (Pi.single (M := fun _ ↦ F) j₀ (1 : F) i) *
            ((1 : GL (Fin n) (AdeleRing (𝓞 F) F)).val i j).2 v‖₊ : ℝ≥0) =
          if j = j₀ then 1 else 0 := by
      intro j
      rw [Finset.sum_eq_single j₀
        (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, map_zero, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, map_one, one_mul]
      by_cases hjj : j = j₀
      · subst hjj
        have h1v : ((1 : AdeleRing (𝓞 F) F).2 v) = 1 := rfl
        rw [Units.val_one, Matrix.one_apply_eq, h1v, nnNorm_one]
        simp
      · have h0v : ((0 : AdeleRing (𝓞 F) F).2 v) = 0 := rfl
        rw [Units.val_one, Matrix.one_apply_ne (Ne.symm hjj), h0v, nnNorm_zero]
        simp [hjj]
    simp_rw [hent_v]
    have hsup : ((Finset.univ : Finset (Fin n)).sup fun j : Fin n ↦
        (if j = j₀ then (1 : ℝ≥0) else 0)) = 1 := by
      refine le_antisymm (Finset.sup_le fun j _ ↦ ?_) ?_
      · by_cases hjj : j = j₀
        · simp [hjj]
        · simp [hjj]
      · simpa using Finset.le_sup (f := fun j : Fin n ↦ if j = j₀ then (1 : ℝ≥0) else 0)
          (Finset.mem_univ j₀)
    rw [hsup, NNReal.coe_one]
  rw [harch_one, hfin_one, mul_one]

private lemma adelicRowHeight_ge_single_coord {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (t_inv : Fin n → ℝ≥0ˣ) {ξ : Fin n → F} (j₀ : Fin n) (hj₀ : ξ j₀ ≠ 0) :
    adelicRowHeight (realArchDiagGL (F := F) t_inv) (Pi.single (M := fun _ ↦ F) j₀ (ξ j₀)) ≤
      adelicRowHeight (realArchDiagGL (F := F) t_inv) ξ := by
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ hj₀ (congrFun h0 j₀)
  have hs_ne : Pi.single (M := fun _ ↦ F) j₀ (ξ j₀) ≠ 0 :=
    fun h0 ↦ hj₀ (by simpa only [Pi.single_eq_same, Pi.zero_apply] using congrFun h0 j₀)
  rw [adelicRowHeight_eq_of_ne_zero _ hs_ne, adelicRowHeight_eq_of_ne_zero _ hξ_ne]
  have harch_le :
      (∏ w : InfinitePlace F,
        (Real.sqrt (∑ j : Fin n,
          ‖∑ i : Fin n,
            algebraMap F w.Completion (Pi.single (M := fun _ ↦ F) j₀ (ξ j₀) i) *
              ((realArchDiagGL (F := F) t_inv).val i j).1 w‖ ^ 2)) ^ w.mult) ≤
      (∏ w : InfinitePlace F,
        (Real.sqrt (∑ j : Fin n,
          ‖∑ i : Fin n,
            algebraMap F w.Completion (ξ i) *
              ((realArchDiagGL (F := F) t_inv).val i j).1 w‖ ^ 2)) ^ w.mult) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (Real.sqrt_nonneg _) _) fun w _ ↦ ?_
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ?_) _
    have hdiag_s : ∀ j : Fin n,
        (∑ i : Fin n,
          algebraMap F w.Completion (Pi.single (M := fun _ ↦ F) j₀ (ξ j₀) i) *
            ((realArchDiagGL (F := F) t_inv).val i j).1 w) =
          if j = j₀ then
            algebraMap F w.Completion (ξ j₀) * ((radialIdele F (t_inv j₀) : AdeleRing (𝓞 F) F).1 w)
          else 0 := by
      intro j
      rw [Finset.sum_eq_single j₀
        (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, map_zero, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same]
      by_cases hjj : j = j₀
      · subst hjj
        simp [coe_realArchDiagGL]
      · have h0w : ((0 : AdeleRing (𝓞 F) F).1 w) = 0 := rfl
        rw [coe_realArchDiagGL, Matrix.diagonal_apply_ne _ (Ne.symm hjj), h0w, mul_zero]
        simp [hjj]
    have hdiag_f :
        (∑ i : Fin n,
          algebraMap F w.Completion (ξ i) *
            ((realArchDiagGL (F := F) t_inv).val i j₀).1 w) =
          algebraMap F w.Completion (ξ j₀) *
            ((radialIdele F (t_inv j₀) : AdeleRing (𝓞 F) F).1 w) := by
      rw [Finset.sum_eq_single j₀
        (fun i _ hi ↦ by
          have h0w : ((0 : AdeleRing (𝓞 F) F).1 w) = 0 := rfl
          rw [coe_realArchDiagGL, Matrix.diagonal_apply_ne _ hi, h0w, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [coe_realArchDiagGL]
    simp_rw [hdiag_s]
    rw [Finset.sum_eq_single j₀
      (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte]
    rw [← hdiag_f]
    exact Finset.single_le_sum (f := fun j : Fin n ↦
      ‖∑ i : Fin n,
        algebraMap F w.Completion (ξ i) * ((realArchDiagGL (F := F) t_inv).val i j).1 w‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
  have hfin_le :
      (∏ᶠ v : HeightOneSpectrum (𝓞 F),
        ((((Finset.univ : Finset (Fin n)).sup fun j ↦
          (‖∑ i : Fin n,
            algebraMap F (v.adicCompletion F) (Pi.single (M := fun _ ↦ F) j₀ (ξ j₀) i) *
              ((realArchDiagGL (F := F) t_inv).val i j).2 v‖₊ : ℝ≥0)) : ℝ≥0) : ℝ)) ≤
      (∏ᶠ v : HeightOneSpectrum (𝓞 F),
        ((((Finset.univ : Finset (Fin n)).sup fun j ↦
          (‖∑ i : Fin n,
            algebraMap F (v.adicCompletion F) (ξ i) *
              ((realArchDiagGL (F := F) t_inv).val i j).2 v‖₊ : ℝ≥0)) : ℝ≥0) : ℝ)) := by
    have hsupp_s := hasFiniteMulSupport_adelicRowHeight_fin
      (realArchDiagGL (F := F) t_inv) hs_ne
    have hsupp_f := hasFiniteMulSupport_adelicRowHeight_fin
      (realArchDiagGL (F := F) t_inv) hξ_ne
    let S_all : Finset (HeightOneSpectrum (𝓞 F)) := hsupp_s.toFinset ∪ hsupp_f.toFinset
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S_all)
        (fun v hv ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ (hsupp_s.mem_toFinset.mpr hv))),
      finprod_eq_prod_of_mulSupport_subset _ (s := S_all)
        (fun v hv ↦ Finset.mem_coe.mpr (Finset.mem_union_right _ (hsupp_f.mem_toFinset.mpr hv)))]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ NNReal.coe_nonneg _) fun v _ ↦ ?_
    refine NNReal.coe_le_coe.mpr (Finset.sup_le fun j _ ↦ ?_)
    by_cases hjj : j = j₀
    · subst hjj
      have heq_v : (∑ i : Fin n,
          algebraMap F (v.adicCompletion F) (Pi.single (M := fun _ ↦ F) j (ξ j) i) *
            ((realArchDiagGL (F := F) t_inv).val i j).2 v) =
          ∑ i : Fin n,
            algebraMap F (v.adicCompletion F) (ξ i) *
              ((realArchDiagGL (F := F) t_inv).val i j).2 v := by
        rw [Finset.sum_eq_single j
          (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, map_zero, zero_mul])
          (fun h ↦ absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single j
          (fun i _ hi ↦ by
            have h0v : ((0 : AdeleRing (𝓞 F) F).2 v) = 0 := rfl
            rw [coe_realArchDiagGL, Matrix.diagonal_apply_ne _ hi, h0v, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same]
      rw [heq_v]
      exact Finset.le_sup (f := fun l : Fin n ↦
        (‖∑ i : Fin n,
          algebraMap F (v.adicCompletion F) (ξ i) *
            ((realArchDiagGL (F := F) t_inv).val i l).2 v‖₊ : ℝ≥0)) (Finset.mem_univ j)
    · have h0_v : (∑ i : Fin n,
          algebraMap F (v.adicCompletion F) (Pi.single (M := fun _ ↦ F) j₀ (ξ j₀) i) *
            ((realArchDiagGL (F := F) t_inv).val i j).2 v) = 0 := by
        rw [Finset.sum_eq_single j₀
          (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, map_zero, zero_mul])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        have h0v : ((0 : AdeleRing (𝓞 F) F).2 v) = 0 := rfl
        rw [coe_realArchDiagGL, Matrix.diagonal_apply_ne _ (Ne.symm hjj), h0v, mul_zero]
      rw [h0_v, nnNorm_zero]
      exact bot_le
  exact mul_le_mul harch_le hfin_le (finprod_nonneg fun _ ↦ NNReal.coe_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Real.sqrt_nonneg _) _)

private lemma adelicRowHeight_realArchDiagGL_single {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (t_inv : Fin n → ℝ≥0ˣ) (j₀ : Fin n) {c : F} (hc : c ≠ 0) :
    adelicRowHeight (realArchDiagGL (F := F) t_inv) (Pi.single (M := fun _ ↦ F) j₀ c) =
      ((t_inv j₀ : ℝ≥0) : ℝ) := by
  have hs_ne : Pi.single (M := fun _ ↦ F) j₀ c ≠ 0 :=
    fun h0 ↦ hc (by simpa only [Pi.single_eq_same, Pi.zero_apply] using congrFun h0 j₀)
  have heq_row : adelicRowHeight (realArchDiagGL (F := F) t_inv)
      (Pi.single (M := fun _ ↦ F) j₀ c) =
      adelicRowHeight
        (Matrix.GeneralLinearGroup.scalar (Fin n) (radialIdele F (t_inv j₀)) * 1)
        (Pi.single (M := fun _ ↦ F) j₀ c) := by
    rw [adelicRowHeight_eq_of_ne_zero _ hs_ne, adelicRowHeight_eq_of_ne_zero _ hs_ne, mul_one]
    have hent : ∀ j : Fin n,
        (realArchDiagGL (F := F) t_inv).val j₀ j =
        (Matrix.GeneralLinearGroup.scalar (Fin n) (radialIdele F (t_inv j₀))).val j₀ j := by
      intro j
      rw [coe_realArchDiagGL]
      change Matrix.diagonal _ j₀ j = Matrix.diagonal _ j₀ j
      by_cases hjj : j₀ = j
      · subst hjj
        rfl
      · rw [Matrix.diagonal_apply_ne _ hjj, Matrix.diagonal_apply_ne _ hjj]
    congr 1
    · refine Finset.prod_congr rfl fun w _ ↦ ?_
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hw_eq : (∑ i : Fin n,
            algebraMap F w.Completion (Pi.single (M := fun _ ↦ F) j₀ c i) *
              ((realArchDiagGL (F := F) t_inv).val i j).1 w) =
          ∑ i : Fin n,
            algebraMap F w.Completion (Pi.single (M := fun _ ↦ F) j₀ c i) *
              ((Matrix.GeneralLinearGroup.scalar (Fin n)
                (radialIdele F (t_inv j₀))).val i j).1 w := by
        rw [Finset.sum_eq_single j₀ (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, map_zero, zero_mul])
            (fun h ↦ absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single j₀ (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, map_zero, zero_mul])
            (fun h ↦ absurd (Finset.mem_univ _) h), hent j]
      rw [hw_eq]
    · refine finprod_congr fun v ↦ ?_
      congr 1
      refine Finset.sup_congr rfl fun j _ ↦ ?_
      have hv_eq : (∑ i : Fin n,
            algebraMap F (v.adicCompletion F) (Pi.single (M := fun _ ↦ F) j₀ c i) *
              ((realArchDiagGL (F := F) t_inv).val i j).2 v) =
          ∑ i : Fin n,
            algebraMap F (v.adicCompletion F) (Pi.single (M := fun _ ↦ F) j₀ c i) *
              ((Matrix.GeneralLinearGroup.scalar (Fin n)
                (radialIdele F (t_inv j₀))).val i j).2 v := by
        rw [Finset.sum_eq_single j₀ (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, map_zero, zero_mul])
            (fun h ↦ absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single j₀ (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, map_zero, zero_mul])
            (fun h ↦ absurd (Finset.mem_univ _) h), hent j]
      rw [hv_eq]
  rw [heq_row, adelicRowHeight_scalar_mul, adelicRowHeight_one_single j₀ hc,
    ideleNorm_radialIdele, mul_one]

private def realScaleAdele (F : Type*) [Field F] [NumberField F] (r : ℝ) : AdeleRing (𝓞 F) F :=
  (realToInfAdele F r, 1)

private lemma strictLowerTriangular_pow_zero {R : Type*} [CommRing R] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) R) (hN : ∀ i j : Fin n, i ≤ j → N i j = 0) :
    ∀ (m : ℕ) (i j : Fin n), n ≤ j.1 + m + (n - 1 - i.1) → (N ^ m) i j = 0
  | 0, i, j, hij => by
    have : i ≤ j := by omega
    rw [pow_zero, Matrix.one_apply_ne (by omega)]
  | m + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hlj : l ≤ j
    · rw [hN l j hlj, mul_zero]
    · have : j.1 < l.1 := not_le.mp hlj
      rw [strictLowerTriangular_pow_zero N hN m i l (by omega), zero_mul]

private def lowerUnipotentConjMat {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (s : Fin n × Fin n → ℝ) (u : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if j < i then realScaleAdele F (s (i, j)) * (u⁻¹).val j i
    else 0

private def lowerUnipotentConjGL {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (s : Fin n × Fin n → ℝ) (u : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    GL (Fin n) (AdeleRing (𝓞 F) F) where
  val := lowerUnipotentConjMat s u
  inv := ∑ m ∈ Finset.range n, (-(lowerUnipotentConjMat s u - 1)) ^ m
  val_inv := by
    let N := -(lowerUnipotentConjMat s u - 1)
    have hN_up : ∀ i j : Fin n, i ≤ j → N i j = 0 := by
      intro i j hij
      dsimp only [N, lowerUnipotentConjMat]
      by_cases heq_ij : i = j
      · subst heq_ij
        simp
      · have hlt : i < j := lt_of_le_of_ne hij heq_ij
        simp [heq_ij, not_lt.mpr hlt.le, Matrix.one_apply_ne heq_ij]
    have hNn : N ^ n = 0 :=
      Matrix.ext fun i j ↦ strictLowerTriangular_pow_zero N hN_up n i j (by omega)
    have hbm_eq : lowerUnipotentConjMat s u = 1 - N := by
      dsimp only [N]
      abel
    change lowerUnipotentConjMat s u * ∑ m ∈ Finset.range n, N ^ m = 1
    rw [hbm_eq, mul_neg_geom_sum N n, hNn, sub_zero]
  inv_val := by
    let N := -(lowerUnipotentConjMat s u - 1)
    have hN_up : ∀ i j : Fin n, i ≤ j → N i j = 0 := by
      intro i j hij
      dsimp only [N, lowerUnipotentConjMat]
      by_cases heq_ij : i = j
      · subst heq_ij
        simp
      · have hlt : i < j := lt_of_le_of_ne hij heq_ij
        simp [heq_ij, not_lt.mpr hlt.le, Matrix.one_apply_ne heq_ij]
    have hNn : N ^ n = 0 :=
      Matrix.ext fun i j ↦ strictLowerTriangular_pow_zero N hN_up n i j (by omega)
    have hbm_eq : lowerUnipotentConjMat s u = 1 - N := by
      dsimp only [N]
      abel
    change (∑ m ∈ Finset.range n, N ^ m) * lowerUnipotentConjMat s u = 1
    rw [hbm_eq, geom_sum_mul_neg N n, hNn, sub_zero]

private lemma isUpperUnipotent_inv_commRing {n : ℕ} {R : Type*} [CommRing R]
    {u : GL (Fin n) R} (hu : IsUpperUnipotent u) :
    IsUpperUnipotent u⁻¹ := by
  obtain ⟨hu_diag, hu_low⟩ := (isUpperUnipotent_iff u).mp hu
  have hlow : ∀ d : ℕ, ∀ i j : Fin n, j < i → j.1 < d → (u⁻¹).val i j = 0 := by
    intro d
    induction d with
    | zero =>
      intro _ j _ hd
      omega
    | succ d ih =>
      intro i j hji hd
      have hmul := congrFun (congrFun (Units.inv_mul u) i) j
      rw [Matrix.mul_apply, Matrix.one_apply_ne hji.ne', Finset.sum_eq_single j] at hmul
      · rw [hu_diag j, mul_one] at hmul
        exact hmul
      · intro k _ hkj
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · have : k.1 < j.1 := hlt
          rw [ih i k (hlt.trans hji) (by omega), zero_mul]
        · rw [hu_low k j hgt, mul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
  have hsub : ∀ i j : Fin n, j < i → (u⁻¹).val i j = 0 :=
    fun i j hji ↦ hlow (j.1 + 1) i j hji (Nat.lt_succ_self _)
  rw [isUpperUnipotent_iff]
  refine ⟨fun i ↦ ?_, hsub⟩
  have hmul := congrFun (congrFun (Units.mul_inv u) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single i] at hmul
  · rw [hu_diag i, one_mul] at hmul
    exact hmul
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [hu_low i k hlt, zero_mul]
    · rw [hsub k i hgt, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Polynomial domination of the contragredient Mahler height:
$\mathcal{M}_n({}^t g^{-1}) \le C \cdot \mathcal{M}_n(g)^n$ on $\mathrm{GL}_n(\mathbb{A}_F)$. -/
theorem mahlerHeight_contragredientGL_le (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : GL (Fin n) (AdeleRing (𝓞 F) F),
      mahlerHeight (GodementJacquet.StandardL.contragredientGL g) ≤
        C * (mahlerHeight g) ^ n := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨1, zero_lt_one, fun g ↦ ?_⟩
    simp [mahlerHeight_zero_rank]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    obtain ⟨c_n, Ω_U, Ω_K, hc_n, hΩ_U_comp, hΩ_K_comp, hΩ_U_unip, hΩ_K_det, hsieg⟩ :=
      exists_siegel_representative F n
    let c' : ℝ := min c_n 1
    have hc'_pos : 0 < c' := lt_min hc_n zero_lt_one
    have hc'_le : c' ≤ 1 := min_le_right _ _
    let d_F : ℝ := Module.finrank ℚ F
    have hd_pos : 0 < d_F := Nat.cast_pos.mpr Module.finrank_pos
    let B_s : ℝ := (c'⁻¹) ^ n
    have hBs_nn : 0 ≤ B_s := pow_nonneg (inv_nonneg.mpr hc'_pos.le) n
    let S_box : Set (Fin n × Fin n → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 B_s
    have hS_comp : IsCompact S_box := isCompact_univ_pi fun _ ↦ isCompact_Icc
    let build_mat : (Fin n × Fin n → ℝ) × GL (Fin n) (AdeleRing (𝓞 F) F) →
        Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) :=
      fun p ↦ lowerUnipotentConjMat p.1 p.2
    have hreal_cont : Continuous (realScaleAdele F) := by
      have h1 : Continuous (realToInfAdele F) := by
        rw [← (InfiniteAdeleRing.homeomorphMixedSpace F).comp_continuous_iff]
        have heq : (InfiniteAdeleRing.homeomorphMixedSpace F) ∘ realToInfAdele F =
            fun r : ℝ ↦ r • (1 : mixedSpace F) := by
          funext r
          rw [Function.comp_apply, InfiniteAdeleRing.homeomorphMixedSpace_apply,
            ringEquiv_mixedSpace_realToInfAdele]
        rw [heq]
        exact continuous_id.smul continuous_const
      exact h1.prodMk continuous_const
    have hbm_cont : Continuous build_mat := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      dsimp only [build_mat, lowerUnipotentConjMat]
      simp only [Matrix.of_apply]
      by_cases hij : i = j
      · simp [hij, continuous_const]
      · simp only [hij, ↓reduceIte]
        by_cases hji : j < i
        · simp only [hji, ↓reduceIte]
          have hc1 : Continuous (fun p : (Fin n × Fin n → ℝ) × GL (Fin n) (AdeleRing (𝓞 F) F) ↦
              realScaleAdele F (p.1 (i, j))) :=
            hreal_cont.comp ((continuous_apply (i, j)).comp continuous_fst)
          have hc2 : Continuous (fun p : (Fin n × Fin n → ℝ) × GL (Fin n) (AdeleRing (𝓞 F) F) ↦
              (p.2⁻¹).val j i) :=
            (continuous_apply i).comp ((continuous_apply j).comp
              ((Units.continuous_coe_inv
                (M := Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F))).comp continuous_snd))
          exact hc1.mul hc2
        · simp [hji, continuous_const]
    let poly_inv : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) →
        Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) :=
      fun M ↦ ∑ m ∈ Finset.range n, (-(M - 1)) ^ m
    have hpi_cont : Continuous poly_inv := by
      have hpow_cont : ∀ m : ℕ, Continuous (fun N : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) ↦
          N ^ m) := by
        intro m
        induction m with
        | zero => simpa only [pow_zero] using continuous_const
        | succ k ih =>
          simp_rw [pow_succ]
          exact ih.mul continuous_id
      have hsum_cont : ∀ s : Finset ℕ, Continuous (fun M : Matrix (Fin n) (Fin n)
          (AdeleRing (𝓞 F) F) ↦ ∑ m ∈ s, (-(M - 1)) ^ m) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa only [Finset.sum_empty] using continuous_const
        | insert a s' ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact ((hpow_cont a).comp (continuous_id.sub continuous_const).neg).add ih
      exact hsum_cont (Finset.range n)
    let sub_dom : Set ((Fin n × Fin n → ℝ) × GL (Fin n) (AdeleRing (𝓞 F) F)) :=
      S_box ×ˢ Ω_U
    have hdom_comp : IsCompact sub_dom := hS_comp.prod hΩ_U_comp
    let toGL_sub : sub_dom → GL (Fin n) (AdeleRing (𝓞 F) F) :=
      fun p ↦ lowerUnipotentConjGL p.1.1 p.1.2
    have htoGL_cont : Continuous toGL_sub := by
      rw [Units.isEmbedding_embedProduct.continuous_iff]
      exact (hbm_cont.comp continuous_subtype_val).prodMk
        (MulOpposite.continuous_op.comp (hpi_cont.comp (hbm_cont.comp continuous_subtype_val)))
    let Ω_V : Set (GL (Fin n) (AdeleRing (𝓞 F) F)) := Set.range toGL_sub
    have hΩ_V_comp : IsCompact Ω_V := by
      have _ : CompactSpace sub_dom := isCompact_iff_compactSpace.mp hdom_comp
      exact isCompact_range htoGL_cont
    have hcontra_cont : Continuous
        (GodementJacquet.StandardL.contragredientGL :
          GL (Fin n) (AdeleRing (𝓞 F) F) → GL (Fin n) (AdeleRing (𝓞 F) F)) := by
      rw [Units.isEmbedding_embedProduct.continuous_iff]
      have htr_cont : Continuous (Matrix.transpose :
          Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) →
            Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :=
        continuous_pi fun i ↦ continuous_pi fun j ↦
          (continuous_apply i).comp (continuous_apply j)
      exact (htr_cont.comp (Units.continuous_coe_inv
          (M := Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)))).prodMk
        (MulOpposite.continuous_op.comp (htr_cont.comp
          (Units.continuous_val (M := Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)))))
    let Ω_right_inv : Set (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
      (fun q : GL (Fin n) (AdeleRing (𝓞 F) F) × GL (Fin n) (AdeleRing (𝓞 F) F) ↦
        (q.1 * GodementJacquet.StandardL.contragredientGL q.2)⁻¹) '' (Ω_V ×ˢ Ω_K)
    have hmul_gl_cont : Continuous (fun q : GL (Fin n) (AdeleRing (𝓞 F) F) ×
        GL (Fin n) (AdeleRing (𝓞 F) F) ↦ q.1 * q.2) := by
      rw [Units.isEmbedding_embedProduct.continuous_iff]
      have hv : Continuous (fun q : GL (Fin n) (AdeleRing (𝓞 F) F) ×
          GL (Fin n) (AdeleRing (𝓞 F) F) ↦ q.1.val * q.2.val) :=
        ((Units.continuous_val
          (M := Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F))).comp continuous_fst).mul
        ((Units.continuous_val
          (M := Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F))).comp continuous_snd)
      have hi : Continuous (fun q : GL (Fin n) (AdeleRing (𝓞 F) F) ×
          GL (Fin n) (AdeleRing (𝓞 F) F) ↦ ((q.1 * q.2)⁻¹).val) := by
        have heq : (fun q : GL (Fin n) (AdeleRing (𝓞 F) F) × GL (Fin n) (AdeleRing (𝓞 F) F) ↦
            ((q.1 * q.2)⁻¹).val) = fun q ↦ (q.2⁻¹).val * (q.1⁻¹).val :=
          funext fun q ↦ by rw [_root_.mul_inv_rev, Units.val_mul]
        rw [heq]
        exact ((Units.continuous_coe_inv
          (M := Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F))).comp continuous_snd).mul
          ((Units.continuous_coe_inv
            (M := Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F))).comp continuous_fst)
      exact hv.prodMk (MulOpposite.continuous_op.comp hi)
    have hinv_gl_cont : Continuous (Inv.inv :
        GL (Fin n) (AdeleRing (𝓞 F) F) → GL (Fin n) (AdeleRing (𝓞 F) F)) := by
      rw [Units.isEmbedding_embedProduct.continuous_iff]
      exact (Units.continuous_coe_inv (M := Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F))).prodMk
        (MulOpposite.continuous_op.comp
          (Units.continuous_val (M := Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F))))
    have hΩ_ri_comp : IsCompact Ω_right_inv :=
      (hΩ_V_comp.prod hΩ_K_comp).image
        (hinv_gl_cont.comp (hmul_gl_cont.comp
          (continuous_fst.prodMk (hcontra_cont.comp continuous_snd))))
    obtain ⟨C_VK, hCVK_pos, hCVK_bnd⟩ := exists_compact_rightMul_height_bound hΩ_ri_comp
    let C_tot : ℝ := C_VK * (c'⁻¹) ^ (n + n ^ 2)
    have hCtot_pos : 0 < C_tot :=
      mul_pos hCVK_pos (pow_pos (inv_pos.mpr hc'_pos) _)
    refine ⟨C_tot, hCtot_pos, fun g ↦ ?_⟩
    obtain ⟨γ, u, t, k, hu_mem, hk_mem, hg_eq, hrat_raw, hmah_g⟩ := hsieg g
    have hrat : ∀ (r : ℕ) (hr : r + 1 < n),
        c' ≤ ((t ⟨r, Nat.lt_of_succ_lt hr⟩ : ℝ≥0) : ℝ) / ((t ⟨r + 1, hr⟩ : ℝ≥0) : ℝ) :=
      fun r hr ↦ (min_le_left c_n 1).trans (hrat_raw r hr)
    let s_vec : Fin n × Fin n → ℝ := fun p ↦
      if p.2 < p.1 then (((t p.1 * (t p.2)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ (d_F⁻¹) else 0
    have hs_mem : s_vec ∈ S_box := by
      intro p _
      dsimp only [s_vec]
      by_cases hji : p.2 < p.1
      · simp only [hji, ↓reduceIte, Set.mem_Icc]
        refine ⟨Real.rpow_nonneg (NNReal.coe_nonneg _) _, ?_⟩
        have hstep := siegel_torus_pow_n_le hc'_pos hc'_le hrat hji.le
        have htj_pos : (0 : ℝ) < ((t p.2 : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (t p.2).ne_zero.bot_lt
        have hcn_pos : 0 < c' ^ n := pow_pos hc'_pos n
        have hrat_le : (((t p.1 * (t p.2)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) ≤ (c'⁻¹) ^ n := by
          rw [Units.val_mul, NNReal.coe_mul, Units.val_inv_eq_inv_val, NNReal.coe_inv, inv_pow,
            ← div_eq_mul_inv, div_le_iff₀ htj_pos, le_inv_mul_iff₀ hcn_pos]
          linarith
        have h1_le_Bs : 1 ≤ B_s := one_le_pow₀ (one_le_inv₀ hc'_pos |>.mpr hc'_le)
        calc (((t p.1 * (t p.2)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ (d_F⁻¹)
            ≤ B_s ^ (d_F⁻¹) :=
              Real.rpow_le_rpow (NNReal.coe_nonneg _) hrat_le (inv_nonneg.mpr hd_pos.le)
          _ ≤ B_s ^ (1 : ℝ) := by
              refine Real.rpow_le_rpow_of_exponent_le h1_le_Bs ?_
              have hd_ge1 : (1 : ℝ) ≤ d_F := Nat.one_le_cast.mpr Module.finrank_pos
              exact inv_le_one_of_one_le₀ hd_ge1
          _ = B_s := Real.rpow_one B_s
      · simp [hji, hBs_nn]
    let v_t : GL (Fin n) (AdeleRing (𝓞 F) F) := lowerUnipotentConjGL s_vec u
    have hvt_mem : v_t ∈ Ω_V := ⟨⟨(s_vec, u), ⟨hs_mem, hu_mem⟩⟩, rfl⟩
    have hvt_eq : GodementJacquet.StandardL.contragredientGL u *
        GodementJacquet.StandardL.contragredientGL (realArchDiagGL (F := F) t) =
        realArchDiagGL (F := F) (t⁻¹) * v_t := by
      have hcd : GodementJacquet.StandardL.contragredientGL (realArchDiagGL (F := F) t) =
          realArchDiagGL (F := F) (t⁻¹) := by
        apply Units.ext
        refine Matrix.ext fun i j ↦ ?_
        have hinv_t : (realArchDiagGL (F := F) t)⁻¹ = realArchDiagGL (F := F) (t⁻¹) := by
          refine inv_eq_of_mul_eq_one_right ?_
          rw [← realArchDiagGL_mul, mul_inv_cancel, realArchDiagGL_one]
        change ((realArchDiagGL (F := F) t)⁻¹).val j i = (realArchDiagGL (F := F) (t⁻¹)).val i j
        rw [hinv_t, coe_realArchDiagGL]
        by_cases hij : i = j
        · subst hij
          rfl
        · rw [Matrix.diagonal_apply_ne _ (Ne.symm hij), Matrix.diagonal_apply_ne _ hij]
      rw [hcd]
      apply Units.ext
      refine Matrix.ext fun i j ↦ ?_
      change ((GodementJacquet.StandardL.contragredientGL u).val *
        (realArchDiagGL (F := F) (t⁻¹)).val) i j =
        ((realArchDiagGL (F := F) (t⁻¹)).val * v_t.val) i j
      rw [coe_realArchDiagGL, Matrix.mul_diagonal, Matrix.diagonal_mul]
      change (u⁻¹).val j i * (radialIdele F (t⁻¹ j) : AdeleRing (𝓞 F) F) =
        (radialIdele F (t⁻¹ i) : AdeleRing (𝓞 F) F) * lowerUnipotentConjMat s_vec u i j
      have hu_inv_unip : IsUpperUnipotent u⁻¹ := isUpperUnipotent_inv_commRing (hΩ_U_unip u hu_mem)
      obtain ⟨hui_diag, hui_low⟩ := (isUpperUnipotent_iff u⁻¹).mp hu_inv_unip
      by_cases hij : i = j
      · subst hij
        have hvt_ii : lowerUnipotentConjMat s_vec u i i = 1 := by
          simp [lowerUnipotentConjMat]
        rw [hui_diag i, hvt_ii, one_mul, mul_one]
      · by_cases hji : j < i
        · have hvt_ij : lowerUnipotentConjMat s_vec u i j =
              realScaleAdele F (s_vec (i, j)) * (u⁻¹).val j i := by
            simp [lowerUnipotentConjMat, hij, hji]
          rw [hvt_ij, ← mul_assoc, mul_comm ((u⁻¹).val j i)]
          congr 1
          have hrad_prod : (radialIdele F (t⁻¹ i) : AdeleRing (𝓞 F) F) *
              realScaleAdele F (s_vec (i, j)) =
              (radialIdele F (t⁻¹ j) : AdeleRing (𝓞 F) F) := by
            have hs_val : s_vec (i, j) =
                (((t i * (t j)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ (d_F⁻¹) := by simp [s_vec, hji]
            have hreal_rad : realScaleAdele F (s_vec (i, j)) =
                (radialIdele F (t i * (t j)⁻¹) : AdeleRing (𝓞 F) F) := by
              refine Prod.ext ?_ ?_
              · apply (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective
                change InfiniteAdeleRing.ringEquiv_mixedSpace F
                  (realToInfAdele F (s_vec (i, j))) = _
                rw [ringEquiv_mixedSpace_realToInfAdele, hs_val]
                have hrm : InfiniteAdeleRing.ringEquiv_mixedSpace F
                    (radialIdele F (t i * (t j)⁻¹) : AdeleRing (𝓞 F) F).1 =
                    ((((t i * (t j)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ (d_F⁻¹)) • (1 : mixedSpace F) := by
                  rw [ringEquiv_mixedSpace_radialIdele]
                  refine Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
                  · simp [mixedSpaceOfRealSpace_apply, d_F]
                  · simp [mixedSpaceOfRealSpace_apply, d_F, Complex.real_smul]
                rw [hrm]
              · have hfin := congrArg Units.val (toFiniteIdele_radialIdele F (t i * (t j)⁻¹))
                rw [IdeleGroup.coe_toFiniteIdele, Units.val_one] at hfin
                exact hfin.symm
            rw [hreal_rad, ← Units.val_mul, ← map_mul, Pi.inv_apply, Pi.inv_apply,
              inv_mul_cancel_left]
          exact hrad_prod.symm
        · have hij_lt : i < j := lt_of_le_of_ne (not_lt.mp hji) hij
          have hvt_0 : lowerUnipotentConjMat s_vec u i j = 0 := by
            simp [lowerUnipotentConjMat, hij, hji]
          rw [hui_low j i hij_lt, hvt_0, zero_mul, mul_zero]
    let γ_c : GL (Fin n) F := GodementJacquet.StandardL.contragredientGL γ
    have hcontra_g : GodementJacquet.StandardL.contragredientGL g =
        rationalGLHom (𝓞 F) F n γ_c *
          (realArchDiagGL (F := F) (t⁻¹) *
            (v_t * GodementJacquet.StandardL.contragredientGL k)) := by
      have hrat_c : GodementJacquet.StandardL.contragredientGL (rationalGLHom (𝓞 F) F n γ) =
          rationalGLHom (𝓞 F) F n γ_c := by
        apply Units.ext
        refine Matrix.ext fun i j ↦ ?_
        change ((rationalGLHom (𝓞 F) F n γ)⁻¹).val j i =
          (rationalGLHom (𝓞 F) F n γ_c).val i j
        rw [← map_inv, rationalGLHom_val_apply, rationalGLHom_val_apply]
        rfl
      calc GodementJacquet.StandardL.contragredientGL g
          = GodementJacquet.StandardL.contragredientGL (rationalGLHom (𝓞 F) F n γ) *
              GodementJacquet.StandardL.contragredientGL u *
              GodementJacquet.StandardL.contragredientGL (realArchDiagGL (F := F) t) *
              GodementJacquet.StandardL.contragredientGL k := by
            rw [hg_eq, map_mul, map_mul, map_mul]
        _ = rationalGLHom (𝓞 F) F n γ_c *
              (GodementJacquet.StandardL.contragredientGL u *
                GodementJacquet.StandardL.contragredientGL (realArchDiagGL (F := F) t)) *
              GodementJacquet.StandardL.contragredientGL k := by
            rw [hrat_c, mul_assoc (rationalGLHom _ _ _ γ_c)]
        _ = rationalGLHom (𝓞 F) F n γ_c *
              (realArchDiagGL (F := F) (t⁻¹) *
                (v_t * GodementJacquet.StandardL.contragredientGL k)) := by
            rw [hvt_eq]
            simp only [mul_assoc]
    rw [hcontra_g, mahlerHeight_rationalGL_mul]
    let g_core := realArchDiagGL (F := F) (t⁻¹) *
      (v_t * GodementJacquet.StandardL.contragredientGL k)
    rw [mahlerHeight_of_ne_zero hn0]
    have hdet_vt : Matrix.GeneralLinearGroup.det v_t = 1 := by
      apply Units.ext
      change (lowerUnipotentConjMat s_vec u).det = 1
      have hbt : (lowerUnipotentConjMat s_vec u).BlockTriangular OrderDual.toDual := by
        intro i j hij
        have hlt : i < j := hij
        simp [lowerUnipotentConjMat, hlt.ne, not_lt.mpr hlt.le]
      rw [hbt.det]
      refine Finset.prod_eq_one fun a _ ↦ ?_
      let e_sub : {i : Fin n // OrderDual.toDual i = a} ≃ Fin 1 :=
        { toFun := fun _ ↦ 0
          invFun := fun _ ↦ ⟨OrderDual.ofDual a, rfl⟩
          left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (OrderDual.toDual.injective hi.symm)
          right_inv := fun _ ↦ Subsingleton.elim _ _ }
      rw [← Matrix.det_reindex_self e_sub, Matrix.det_fin_one]
      simp [lowerUnipotentConjMat, Matrix.toSquareBlock_def]
    have hdet_kc : ideleNorm (Matrix.GeneralLinearGroup.det
        (GodementJacquet.StandardL.contragredientGL k)) = 1 := by
      rw [GodementJacquet.StandardL.det_contragredientGL, map_inv, hΩ_K_det k hk_mem, inv_one]
    have hdet_ti : ideleNorm (Matrix.GeneralLinearGroup.det (realArchDiagGL (F := F) (t⁻¹))) =
        (∏ i : Fin n, t i)⁻¹ := by
      have hinv_t : realArchDiagGL (F := F) (t⁻¹) = (realArchDiagGL (F := F) t)⁻¹ := by
        refine (inv_eq_of_mul_eq_one_right ?_).symm
        rw [← realArchDiagGL_mul, mul_inv_cancel, realArchDiagGL_one]
      have hdet_t : ideleNorm (Matrix.GeneralLinearGroup.det (realArchDiagGL (F := F) t)) =
          ∏ i : Fin n, t i := by
        have h1 : Matrix.GeneralLinearGroup.det (realArchDiagGL (F := F) t) =
            ∏ i : Fin n, radialIdele F (t i) := by
          apply Units.ext
          change (realArchDiagGL (F := F) t).val.det =
            (Units.coeHom (AdeleRing (𝓞 F) F)) (∏ i : Fin n, radialIdele F (t i))
          rw [coe_realArchDiagGL, Matrix.det_diagonal, map_prod]
          rfl
        rw [h1, map_prod]
        exact Finset.prod_congr rfl fun i _ ↦ ideleNorm_radialIdele F (t i)
      rw [hinv_t, map_inv, map_inv, hdet_t]
    have hdet_core : ideleNorm (Matrix.GeneralLinearGroup.det g_core) =
        (∏ i : Fin n, t i)⁻¹ := by
      dsimp only [g_core]
      rw [map_mul, map_mul, map_mul, map_mul, hdet_ti, hdet_vt, map_one, hdet_kc,
        mul_one, mul_one]
    let i0 : Fin n := ⟨0, hn1⟩
    let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn1 zero_lt_one⟩
    have ht0_pos : (0 : ℝ) < ((t i0 : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (t i0).ne_zero.bot_lt
    have htl_pos : (0 : ℝ) < ((t i_last : ℝ≥0) : ℝ) :=
      NNReal.coe_pos.mpr (t i_last).ne_zero.bot_lt
    have hsInf_ge : C_VK⁻¹ * c' ^ n * (((t i0 : ℝ≥0) : ℝ)⁻¹) ≤
        sInf {r : ℝ | ∃ ξ : Fin n → F, ξ ≠ 0 ∧ r = adelicRowHeight g_core ξ} := by
      obtain ⟨ξ₀, hξ₀_ne, _⟩ := exists_min_adelicRowHeight hn1 g_core
      refine le_csInf ⟨_, ξ₀, hξ₀_ne, rfl⟩ ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      obtain ⟨j₀, hj₀_raw⟩ := Function.ne_iff.mp hξ
      have hj₀ : ξ j₀ ≠ 0 := by simpa only [Pi.zero_apply] using hj₀_raw
      have hmem_ri : (v_t * GodementJacquet.StandardL.contragredientGL k)⁻¹ ∈ Ω_right_inv :=
        ⟨(v_t, k), ⟨hvt_mem, hk_mem⟩, rfl⟩
      have h1 : adelicRowHeight (realArchDiagGL (F := F) (t⁻¹)) ξ ≤
          C_VK * adelicRowHeight g_core ξ := by
        have hmul_inv : realArchDiagGL (F := F) (t⁻¹) =
            g_core * (v_t * GodementJacquet.StandardL.contragredientGL k)⁻¹ := by
          dsimp only [g_core]
          rw [mul_inv_cancel_right]
        conv_lhs => rw [hmul_inv]
        exact hCVK_bnd _ hmem_ri g_core ξ
      have h2 : c' ^ n * (((t i0 : ℝ≥0) : ℝ)⁻¹) ≤
          adelicRowHeight (realArchDiagGL (F := F) (t⁻¹)) ξ := by
        have hsing := (adelicRowHeight_realArchDiagGL_single (t⁻¹) j₀ hj₀).symm.trans_le
          (adelicRowHeight_ge_single_coord (t⁻¹) j₀ hj₀)
        have htj_pos : (0 : ℝ) < ((t j₀ : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (t j₀).ne_zero.bot_lt
        have hi0_le : i0 ≤ j₀ := Nat.zero_le j₀.1
        have hstep := siegel_torus_pow_n_le hc'_pos hc'_le hrat hi0_le
        have hinv_le : c' ^ n * (((t i0 : ℝ≥0) : ℝ)⁻¹) ≤ ((t⁻¹ j₀ : ℝ≥0) : ℝ) := by
          rw [Pi.inv_apply, Units.val_inv_eq_inv_val, NNReal.coe_inv]
          exact (le_inv_comm₀ (mul_pos (pow_pos hc'_pos n) (inv_pos.mpr ht0_pos)) htj_pos).mpr
            (by
              calc ((t j₀ : ℝ≥0) : ℝ)
                  ≤ (c' ^ n)⁻¹ * ((t i0 : ℝ≥0) : ℝ) :=
                    (le_inv_mul_iff₀ (pow_pos hc'_pos n)).mpr hstep
                _ = (c' ^ n * (((t i0 : ℝ≥0) : ℝ)⁻¹))⁻¹ := by
                    rw [mul_inv, inv_inv])
        exact hinv_le.trans hsing
      rw [mul_assoc C_VK⁻¹, inv_mul_le_iff₀ hCVK_pos]
      exact h2.trans h1
    let P_prod : ℝ := (((∏ i : Fin n, t i : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ ((n : ℝ)⁻¹)
    have hP_pos : 0 < P_prod :=
      Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (∏ i : Fin n, t i).ne_zero.bot_lt) _
    have hnum_inv : (((ideleNorm (Matrix.GeneralLinearGroup.det g_core) : ℝ≥0) : ℝ) ^
        ((n : ℝ)⁻¹)) = P_prod⁻¹ := by
      rw [hdet_core, Units.val_inv_eq_inv_val, NNReal.coe_inv,
        Real.inv_rpow (NNReal.coe_nonneg _)]
    rw [hnum_inv]
    have hmah_eq : mahlerHeight g = P_prod / ((t i_last : ℝ≥0) : ℝ) := (hmah_g hn1).2
    have hPn_eq : P_prod ^ n = ∏ i : Fin n, ((t i : ℝ≥0) : ℝ) := by
      dsimp only [P_prod]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg _),
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn0), Real.rpow_one]
      change ((Units.coeHom ℝ≥0) (∏ i : Fin n, t i) : ℝ) = _
      rw [map_prod, NNReal.coe_prod]
      rfl
    have hprod_split : ((t i0 : ℝ≥0) : ℝ) * (c' ^ n * ((t i_last : ℝ≥0) : ℝ)) ^ (n - 1) ≤
        P_prod ^ n := by
      rw [hPn_eq, ← Finset.mul_prod_erase Finset.univ (fun i ↦ ((t i : ℝ≥0) : ℝ))
        (Finset.mem_univ i0)]
      refine mul_le_mul_of_nonneg_left ?_ ht0_pos.le
      have hcard_er : (Finset.univ.erase i0).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
      rw [← hcard_er, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (pow_nonneg hc'_pos.le n) htl_pos.le)
        fun i _ ↦ siegel_torus_pow_n_le hc'_pos hc'_le hrat (Nat.le_sub_one_of_lt i.isLt)
    have hmah_ge_cn : c' ^ n ≤ mahlerHeight g := by
      rw [hmah_eq, le_div_iff₀ htl_pos]
      have hbase_nn : 0 ≤ c' ^ n * ((t i_last : ℝ≥0) : ℝ) :=
        mul_nonneg (pow_nonneg hc'_pos.le n) htl_pos.le
      have hall_ge : (c' ^ n * ((t i_last : ℝ≥0) : ℝ)) ^ n ≤ P_prod ^ n := by
        have hpow_const : (c' ^ n * ((t i_last : ℝ≥0) : ℝ)) ^ n =
            ∏ _ : Fin n, (c' ^ n * ((t i_last : ℝ≥0) : ℝ)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hPn_eq, hpow_const]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ hbase_nn) fun i _ ↦
          siegel_torus_pow_n_le hc'_pos hc'_le hrat (Nat.le_sub_one_of_lt i.isLt)
      exact le_of_pow_le_pow_left₀ hn0 hP_pos.le hall_ge
    have ht0_div_P : ((t i0 : ℝ≥0) : ℝ) * P_prod⁻¹ ≤
        (c'⁻¹) ^ (n ^ 2) * (mahlerHeight g) ^ n := by
      have hP_pow : P_prod ^ n = P_prod * P_prod ^ (n - 1) := by
        rcases n with _ | m
        · omega
        · simp [pow_succ']
      have h1 : ((t i0 : ℝ≥0) : ℝ) * P_prod⁻¹ ≤
          (c'⁻¹) ^ (n * (n - 1)) * (mahlerHeight g) ^ (n - 1) := by
        rw [hmah_eq, div_pow, mul_inv_le_iff₀ hP_pos]
        have hcn_pos : 0 < (c' ^ n) ^ (n - 1) := pow_pos (pow_pos hc'_pos n) _
        have htl_pow_pos : 0 < ((t i_last : ℝ≥0) : ℝ) ^ (n - 1) := pow_pos htl_pos _
        have hinv_eq : (c'⁻¹) ^ (n * (n - 1)) = ((c' ^ n) ^ (n - 1))⁻¹ := by
          rw [pow_mul, inv_pow, inv_pow]
        rw [hinv_eq]
        calc ((t i0 : ℝ≥0) : ℝ)
            ≤ P_prod ^ n / (c' ^ n * ((t i_last : ℝ≥0) : ℝ)) ^ (n - 1) :=
              (le_div_iff₀ (pow_pos (mul_pos (pow_pos hc'_pos n) htl_pos) _)).mpr hprod_split
          _ = (((c' ^ n) ^ (n - 1))⁻¹ * (P_prod ^ (n - 1) / ((t i_last : ℝ≥0) : ℝ) ^ (n - 1))) *
                P_prod := by
              rw [hP_pow, mul_pow]
              field_simp [hcn_pos.ne', htl_pow_pos.ne']
      have hmah_pos : 0 < mahlerHeight g := lt_of_lt_of_le (pow_pos hc'_pos n) hmah_ge_cn
      have hmah_step : (mahlerHeight g) ^ (n - 1) ≤ (c'⁻¹) ^ n * (mahlerHeight g) ^ n := by
        have hm_pow : (mahlerHeight g) ^ n = mahlerHeight g * (mahlerHeight g) ^ (n - 1) := by
          rcases n with _ | m
          · omega
          · simp [pow_succ']
        rw [hm_pow, inv_pow, ← mul_assoc]
        have h1_le : 1 ≤ (c' ^ n)⁻¹ * mahlerHeight g :=
          (one_le_inv_mul₀ (pow_pos hc'_pos n)).mpr hmah_ge_cn
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right h1_le (pow_nonneg hmah_pos.le (n - 1))
      calc ((t i0 : ℝ≥0) : ℝ) * P_prod⁻¹
          ≤ (c'⁻¹) ^ (n * (n - 1)) * (mahlerHeight g) ^ (n - 1) := h1
        _ ≤ (c'⁻¹) ^ (n * (n - 1)) * ((c'⁻¹) ^ n * (mahlerHeight g) ^ n) :=
            mul_le_mul_of_nonneg_left hmah_step (pow_nonneg (inv_nonneg.mpr hc'_pos.le) _)
        _ = (c'⁻¹) ^ (n ^ 2) * (mahlerHeight g) ^ n := by
            rw [← mul_assoc, ← pow_add]
            have h_exp : n * (n - 1) + n = n ^ 2 := by
              rcases n with _ | m
              · omega
              · simp
                ring
            rw [h_exp]
    calc P_prod⁻¹ / sInf {r : ℝ | ∃ ξ : Fin n → F, ξ ≠ 0 ∧ r = adelicRowHeight g_core ξ}
        ≤ P_prod⁻¹ / (C_VK⁻¹ * c' ^ n * (((t i0 : ℝ≥0) : ℝ)⁻¹)) :=
          div_le_div_of_nonneg_left (inv_nonneg.mpr hP_pos.le)
            (mul_pos (mul_pos (inv_pos.mpr hCVK_pos) (pow_pos hc'_pos n)) (inv_pos.mpr ht0_pos))
            hsInf_ge
      _ = C_VK * (c'⁻¹) ^ n * (((t i0 : ℝ≥0) : ℝ) * P_prod⁻¹) := by
          rw [inv_pow]
          field_simp [hCVK_pos.ne', (pow_pos hc'_pos n).ne', ht0_pos.ne']
      _ ≤ C_VK * (c'⁻¹) ^ n * ((c'⁻¹) ^ (n ^ 2) * (mahlerHeight g) ^ n) :=
          mul_le_mul_of_nonneg_left ht0_div_P
            (mul_nonneg hCVK_pos.le (pow_nonneg (inv_nonneg.mpr hc'_pos.le) n))
      _ = C_tot * (mahlerHeight g) ^ n := by
          dsimp only [C_tot]
          rw [pow_add]
          ring

end MahlerAndContragredient

end AutomorphicForm.RankinSelberg
end PaperLib
