module

public import PaperLib.NumericalAnalysis.FiniteElement.TwoScaleNorms

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Inf-Sup Stability and Error Bounds for Two-Scale PG–LOD

This module establishes the stability, a posteriori reliability/efficiency, and a priori
quasi-optimality theory for the coupled two-scale Petrov–Galerkin LOD bilinear form
`FiniteElement.twoScaleBilin`:

1. **Continuity** (`FiniteElement.abs_twoScaleBilin_le`, `FiniteElement.norm_twoScaleBilin_le`):
   `|twoScaleBilin a a_loc ρ V_H W_loc u v| ≤ √β * twoScaleANorm u * ‖v‖`.
2. **Inf-sup stability** (`FiniteElement.twoScaleBilin_infSup`):
   with `ρ = C_ovl * (β / α)` and `γ_pg ≤ √α`,
   `(γ_pg / √5) * twoScaleANorm u ≤ ‖twoScaleBilin a a_loc ρ V_H W_loc u‖`.
3. **A posteriori error bounds** (`FiniteElement.twoScaleEnergyErrorIndicator`,
   `FiniteElement.twoScaleH1ErrorIndicator`, `FiniteElement.twoScale_aPosteriori`):
   strict reliability and efficiency in both `twoScaleANorm` and `twoScaleSnorm`.
4. **Residual minimization and a priori quasi-optimality**
   (`FiniteElement.existsUnique_twoScaleResidualMin`, `FiniteElement.twoScale_aPriori`).
5. **Non-vacuity witness**: `FiniteElement.exists_twoScaleStability_witness`.
-/

public section

noncomputable section

namespace FiniteElement

open scoped InnerProductSpace BigOperators

universe u w

section TwoScaleStability

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι_T : Type w} [Fintype ι_T]

/-- **Continuity of the two-scale bilinear form**:
`|twoScaleBilin a a_loc ρ V_H W_loc u v| ≤ √β * twoScaleANorm u * ‖v‖`. -/
theorem abs_twoScaleBilin_le {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (hsym : ∀ x y : V, a x y = a y x)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) {ρ β : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 ≤ β)
    (hbdd : ∀ v : V, a v v ≤ β * ‖v‖ ^ 2)
    (V_H : Submodule ℝ V) (u v : TwoScaleSpace V_H W_loc) :
    |twoScaleBilin a a_loc ρ V_H W_loc u v| ≤
      Real.sqrt β * twoScaleANorm h_a W_loc a_loc ρ V_H u * ‖v‖ := by
  have hapsd : ∀ x : V, 0 ≤ a x x := fun x ↦ h_a.apply_self_nonneg x
  rw [twoScaleBilin_apply]
  set uH : V := ((WithLp.ofLp u).1 : V)
  set vH : V := ((WithLp.ofLp v).1 : V)
  set uf : ι_T → V := fun t ↦ ((WithLp.ofLp u).2.ofLp t : V)
  set vf : ι_T → V := fun t ↦ ((WithLp.ofLp v).2.ofLp t : V)
  set Q : ι_T → V := fun t ↦ (localCorrector h_a W_loc a_loc t uH : V)
  have hfine : ∀ t : ι_T, a (uf t) (vf t) - a_loc t uH (vf t) = -a (Q t - uf t) (vf t) := by
    intro t
    have hloc : a_loc t uH (vf t) = a (Q t) (vf t) :=
      (apply_localCorrector_eq h_a W_loc a_loc t uH ((WithLp.ofLp v).2.ofLp t).2).symm
    rw [hloc, map_sub, sub_apply]
    ring
  have hsum_fine : Real.sqrt ρ * ∑ t : ι_T, (a (uf t) (vf t) - a_loc t uH (vf t)) =
      -(Real.sqrt ρ * ∑ t : ι_T, a (Q t - uf t) (vf t)) := by
    calc Real.sqrt ρ * ∑ t : ι_T, (a (uf t) (vf t) - a_loc t uH (vf t))
        = Real.sqrt ρ * ∑ t : ι_T, -(a (Q t - uf t) (vf t)) := by
          congr 1; exact Finset.sum_congr rfl fun t _ ↦ hfine t
      _ = -(Real.sqrt ρ * ∑ t : ι_T, a (Q t - uf t) (vf t)) := by
          rw [Finset.sum_neg_distrib, mul_neg]
  have habs_tri : |a (uH - ∑ t : ι_T, uf t) vH +
      Real.sqrt ρ * ∑ t : ι_T, (a (uf t) (vf t) - a_loc t uH (vf t))| ≤
      energyNorm a (uH - ∑ t : ι_T, uf t) * energyNorm a vH +
        ∑ t : ι_T, (Real.sqrt ρ * energyNorm a (Q t - uf t)) * energyNorm a (vf t) := by
    rw [hsum_fine, ← sub_eq_add_neg]
    refine (abs_sub _ _).trans (add_le_add (abs_apply_le_energyNorm_mul hsym hapsd _ _) ?_)
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt ρ * |∑ t : ι_T, a (Q t - uf t) (vf t)|
        ≤ Real.sqrt ρ * ∑ t : ι_T, |a (Q t - uf t) (vf t)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Real.sqrt_nonneg _)
      _ = ∑ t : ι_T, Real.sqrt ρ * |a (Q t - uf t) (vf t)| := Finset.mul_sum _ _ _
      _ ≤ ∑ t : ι_T, (Real.sqrt ρ * energyNorm a (Q t - uf t)) * energyNorm a (vf t) :=
          Finset.sum_le_sum fun t _ ↦ by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (abs_apply_le_energyNorm_mul hsym hapsd _ _)
              (Real.sqrt_nonneg _)
  let lhs : Option ι_T → ℝ :=
    Option.rec (energyNorm a (uH - ∑ t : ι_T, uf t))
      (fun t ↦ Real.sqrt ρ * energyNorm a (Q t - uf t))
  let rhs : Option ι_T → ℝ :=
    Option.rec (energyNorm a vH) (fun t ↦ energyNorm a (vf t))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Option ι_T)) lhs rhs
  have hlhs_sum : ∑ i : Option ι_T, lhs i * rhs i =
      energyNorm a (uH - ∑ t : ι_T, uf t) * energyNorm a vH +
        ∑ t : ι_T, (Real.sqrt ρ * energyNorm a (Q t - uf t)) * energyNorm a (vf t) := by
    rw [Fintype.sum_option]
  have hlhs_sq : ∑ i : Option ι_T, lhs i ^ 2 = twoScaleANorm h_a W_loc a_loc ρ V_H u ^ 2 := by
    rw [Fintype.sum_option, sq_twoScaleANorm h_a W_loc a_loc hρ]
    simp only [lhs, mul_pow, Real.sq_sqrt hρ, ← Finset.mul_sum]
    rfl
  have hrhs_sq : ∑ i : Option ι_T, rhs i ^ 2 ≤ β * ‖v‖ ^ 2 := by
    rw [Fintype.sum_option, norm_sq_twoScaleSpace, mul_add]
    have h_bdd_e : ∀ w : V, energyNorm a w ^ 2 ≤ β * ‖w‖ ^ 2 := by
      intro w; rw [sq_energyNorm hapsd]; exact hbdd w
    refine add_le_add (h_bdd_e vH) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ ↦ h_bdd_e (vf t)
  rw [hlhs_sum, hlhs_sq] at hcs
  have hcs2 : (energyNorm a (uH - ∑ t : ι_T, uf t) * energyNorm a vH +
      ∑ t : ι_T, (Real.sqrt ρ * energyNorm a (Q t - uf t)) * energyNorm a (vf t)) ^ 2 ≤
      twoScaleANorm h_a W_loc a_loc ρ V_H u ^ 2 * (β * ‖v‖ ^ 2) :=
    hcs.trans (mul_le_mul_of_nonneg_left hrhs_sq (sq_nonneg _))
  have hsqrt := Real.sqrt_le_sqrt hcs2
  have hsum_nn : 0 ≤ energyNorm a (uH - ∑ t : ι_T, uf t) * energyNorm a vH +
      ∑ t : ι_T, (Real.sqrt ρ * energyNorm a (Q t - uf t)) * energyNorm a (vf t) := by
    refine add_nonneg (mul_nonneg (energyNorm_nonneg _ _) (energyNorm_nonneg _ _))
      (Finset.sum_nonneg fun t _ ↦
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (energyNorm_nonneg _ _))
          (energyNorm_nonneg _ _))
  rw [Real.sqrt_sq hsum_nn, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul hβ,
    Real.sqrt_sq (twoScaleANorm_nonneg _ _ _ _ _ _), Real.sqrt_sq (norm_nonneg v)] at hsqrt
  have hcalc : twoScaleANorm h_a W_loc a_loc ρ V_H u * (Real.sqrt β * ‖v‖) =
      Real.sqrt β * twoScaleANorm h_a W_loc a_loc ρ V_H u * ‖v‖ := by ring
  exact habs_tri.trans (hsqrt.trans_eq hcalc)

/-- Operator-norm continuity bound `‖twoScaleBilin ... u‖ ≤ √β * twoScaleANorm u`. -/
theorem norm_twoScaleBilin_le {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (hsym : ∀ x y : V, a x y = a y x)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ) {ρ β : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 ≤ β)
    (hbdd : ∀ v : V, a v v ≤ β * ‖v‖ ^ 2)
    (V_H : Submodule ℝ V) (u : TwoScaleSpace V_H W_loc) :
    ‖twoScaleBilin a a_loc ρ V_H W_loc u‖ ≤
      Real.sqrt β * twoScaleANorm h_a W_loc a_loc ρ V_H u :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.sqrt_nonneg β) (twoScaleANorm_nonneg _ _ _ _ _ _)) fun v ↦ by
    simpa only [Real.norm_eq_abs] using abs_twoScaleBilin_le h_a hsym W_loc a_loc hρ hβ hbdd V_H u v

/-- **Inf-sup stability of `twoScaleBilin`**:
with `ρ = C_ovl * (β / α)`, `γ_pg ≤ √α`, `1 ≤ C_ovl`, `0 < α ≤ β`, and PG–LOD inf-sup constant
`γ_pg` on `V_H`, we have `(γ_pg / √5) * twoScaleANorm u ≤ ‖twoScaleBilin ... u‖`. -/
theorem twoScaleBilin_infSup {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (hsym : ∀ x y : V, a x y = a y x)
    (V_H : Submodule ℝ V) [CompleteSpace V_H]
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    {α β C_ovl γ_pg : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hCovl : 1 ≤ C_ovl)
    (hγ_pos : 0 < γ_pg) (hγ_le : γ_pg ≤ Real.sqrt α)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (hbdd : ∀ v : V, a v v ≤ β * ‖v‖ ^ 2)
    (h_ovl : ∀ v : ι_T → V, (∀ t, v t ∈ W_loc t) →
      energyNorm a (∑ t : ι_T, v t) ^ 2 ≤ C_ovl * ∑ t : ι_T, energyNorm a (v t) ^ 2)
    (hpg_is : ∀ w_H : V_H,
      γ_pg * energyNorm a ((w_H : V) - sumLocalCorrector h_a W_loc a_loc (w_H : V)) ≤
        ‖pgLodForm a (sumLocalCorrector h_a W_loc a_loc) V_H w_H‖)
    (u : TwoScaleSpace V_H W_loc) :
    (γ_pg / Real.sqrt 5) * twoScaleANorm h_a W_loc a_loc (C_ovl * (β / α)) V_H u ≤
      ‖twoScaleBilin a a_loc (C_ovl * (β / α)) V_H W_loc u‖ := by
  have hapsd : ∀ x : V, 0 ≤ a x x := fun x ↦ h_a.apply_self_nonneg x
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  set ρ : ℝ := C_ovl * (β / α)
  have hρ_pos : 0 < ρ := by positivity
  set φ := twoScaleBilin a a_loc ρ V_H W_loc u
  set A : ℝ := ‖φ.comp (twoScaleInl V_H W_loc)‖
  set B : ℝ := ‖φ.comp (twoScaleInr V_H W_loc)‖
  have hdual : ‖φ‖ ^ 2 = A ^ 2 + B ^ 2 := dual_norm_sq_twoScaleSpace V_H W_loc φ
  set uH : V := ((WithLp.ofLp u).1 : V)
  set uf : ι_T → V := fun t ↦ ((WithLp.ofLp u).2.ofLp t : V)
  set Q : ι_T → V := fun t ↦ (localCorrector h_a W_loc a_loc t uH : V)
  set e : V := uH - ∑ t : ι_T, uf t
  set eQ : V := uH - ∑ t : ι_T, Q t
  set d : V := ∑ t : ι_T, (Q t - uf t)
  have he_eq : e = eQ + d := by
    simp only [e, eQ, d, Finset.sum_sub_distrib]
    abel
  set Sf2 : ℝ := ∑ t : ι_T, energyNorm a (Q t - uf t) ^ 2
  have hSf2_nn : 0 ≤ Sf2 := Finset.sum_nonneg fun t _ ↦ sq_nonneg _
  have hB_bound : ρ * Sf2 ≤ α⁻¹ * B ^ 2 := by
    let df_vec : PiLp 2 fun t : ι_T ↦ ↥(W_loc t) :=
      WithLp.toLp 2 fun t : ι_T ↦
        (⟨((WithLp.ofLp u).2.ofLp t : V) - (localCorrector h_a W_loc a_loc t uH : V),
          Submodule.sub_mem (W_loc t) ((WithLp.ofLp u).2.ofLp t).2
            (localCorrector h_a W_loc a_loc t uH).2⟩ : W_loc t)
    have hdf_eq : φ (twoScaleInr V_H W_loc df_vec) = Real.sqrt ρ * Sf2 := by
      change twoScaleBilin a a_loc ρ V_H W_loc u (twoScaleInr V_H W_loc df_vec) = Real.sqrt ρ * Sf2
      rw [twoScaleBilin_apply]
      have h0 : ((WithLp.ofLp (twoScaleInr V_H W_loc df_vec)).1 : V) = 0 := by
        rw [← twoScaleCoarse_apply, twoScaleCoarse_twoScaleInr, Submodule.coe_zero]
      rw [h0, map_zero, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hft : ((WithLp.ofLp (twoScaleInr V_H W_loc df_vec)).2.ofLp t : V) =
          (df_vec.ofLp t : V) := by
        rw [← twoScaleFine_apply, twoScaleFine_twoScaleInr]
      rw [hft]
      have hmem : (df_vec.ofLp t : V) ∈ W_loc t := (df_vec.ofLp t).2
      have hloc : a_loc t uH (df_vec.ofLp t : V) = a (Q t) (df_vec.ofLp t : V) :=
        (apply_localCorrector_eq h_a W_loc a_loc t uH hmem).symm
      rw [hloc]
      have hd_val : (df_vec.ofLp t : V) = uf t - Q t := rfl
      have h1 : a (uf t) (uf t - Q t) - a (Q t) (uf t - Q t) = a (Q t - uf t) (Q t - uf t) := by
        simp only [map_sub, sub_apply]
        ring
      change a (uf t) (df_vec.ofLp t : V) - a (Q t) (df_vec.ofLp t : V) =
        energyNorm a (Q t - uf t) ^ 2
      rw [hd_val, h1, sq_energyNorm hapsd]
    have hdf_norm_sq : ‖df_vec‖ ^ 2 ≤ α⁻¹ * Sf2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ t : ι_T, ‖df_vec.ofLp t‖ ^ 2 ≤ α⁻¹ * energyNorm a (Q t - uf t) ^ 2 := by
        intro t
        have hcoe : ‖df_vec.ofLp t‖ = ‖Q t - uf t‖ := by
          rw [← Submodule.norm_coe]
          change ‖uf t - Q t‖ = ‖Q t - uf t‖
          exact norm_sub_rev _ _
        rw [hcoe, sq_energyNorm hapsd, le_inv_mul_iff₀ hα]
        nlinarith [hcoer (Q t - uf t)]
      exact (Finset.sum_le_sum fun t _ ↦ hterm t).trans_eq (by rw [← Finset.mul_sum])
    have hle_B : Real.sqrt ρ * Sf2 ≤ B * ‖df_vec‖ := by
      rw [← hdf_eq]
      exact le_trans (le_abs_self _) ((φ.comp (twoScaleInr V_H W_loc)).le_opNorm df_vec)
    have hsq_B : ρ * Sf2 ^ 2 ≤ B ^ 2 * (α⁻¹ * Sf2) := by
      have hs1 : (Real.sqrt ρ * Sf2) ^ 2 ≤ (B * ‖df_vec‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hle_B 2
      rw [mul_pow, Real.sq_sqrt hρ_pos.le, mul_pow] at hs1
      exact hs1.trans (mul_le_mul_of_nonneg_left hdf_norm_sq (sq_nonneg B))
    rcases eq_or_lt_of_le hSf2_nn with h0 | hpos
    · rw [← h0, mul_zero]; positivity
    · have hmul : (ρ * Sf2) * Sf2 ≤ (α⁻¹ * B ^ 2) * Sf2 := by linarith
      exact le_of_mul_le_mul_right hmul hpos
  have hd_ovl : energyNorm a d ^ 2 ≤ C_ovl * Sf2 :=
    h_ovl (fun t ↦ Q t - uf t) fun t ↦
      Submodule.sub_mem (W_loc t) (localCorrector h_a W_loc a_loc t uH).2
        ((WithLp.ofLp u).2.ofLp t).2
  have hβd_le_B : β * energyNorm a d ^ 2 ≤ B ^ 2 := by
    have hm1 := mul_le_mul_of_nonneg_left hd_ovl hβ.le
    have hCeq : β * C_ovl = α * ρ := by
      dsimp [ρ]
      field_simp [hα.ne']
    rw [← mul_assoc, hCeq, mul_assoc] at hm1
    have hm2 := mul_le_mul_of_nonneg_left hB_bound hα.le
    have hac : α * (α⁻¹ * B ^ 2) = B ^ 2 := by field_simp [hα.ne']
    rw [hac] at hm2
    exact hm1.trans hm2
  let P : V →L[ℝ] V_H := idealCorrector h_a V_H
  have h_R_e : ∀ v_H : V_H, |a e (v_H : V)| ≤ A * ‖v_H‖ := by
    intro v_H
    have heq : a e (v_H : V) = (φ.comp (twoScaleInl V_H W_loc)) v_H := by
      change a (uH - ∑ t : ι_T, uf t) (v_H : V) =
        twoScaleBilin a a_loc ρ V_H W_loc u (twoScaleInl V_H W_loc v_H)
      rw [twoScaleBilin_apply]
      have h0 : ∑ t : ι_T, (a (uf t) ((WithLp.ofLp (twoScaleInl V_H W_loc v_H)).2.ofLp t : V) -
          a_loc t uH ((WithLp.ofLp (twoScaleInl V_H W_loc v_H)).2.ofLp t : V)) = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have hf0 : ((WithLp.ofLp (twoScaleInl V_H W_loc v_H)).2.ofLp t : V) = 0 := by
          rw [← twoScaleFine_apply, twoScaleFine_twoScaleInl, PiLp.zero_apply, Submodule.coe_zero]
        rw [hf0, map_zero, map_zero, sub_zero]
      have hc0 : ((WithLp.ofLp (twoScaleInl V_H W_loc v_H)).1 : V) = (v_H : V) := by
        rw [← twoScaleCoarse_apply, twoScaleCoarse_twoScaleInl]
      rw [h0, mul_zero, add_zero, hc0]
    rw [heq]
    exact (φ.comp (twoScaleInl V_H W_loc)).le_opNorm v_H
  have hPe_le : energyNorm a (P e : V) ≤ (Real.sqrt α)⁻¹ * A := by
    have hsq : energyNorm a (P e : V) ^ 2 ≤ A * ‖P e‖ := by
      rw [sq_energyNorm hapsd, apply_idealCorrector_eq h_a V_H e (P e).2]
      exact (le_abs_self _).trans (h_R_e (P e))
    have hnorm : Real.sqrt α * ‖P e‖ ≤ energyNorm a (P e : V) := by
      simpa only [Submodule.norm_coe] using sqrt_mul_norm_le_energyNorm hα.le hcoer (P e : V)
    rcases eq_or_lt_of_le (energyNorm_nonneg a (P e : V)) with h0 | hpos
    · rw [← h0]; exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _)
    · have hmul : Real.sqrt α * energyNorm a (P e : V) ^ 2 ≤ A * energyNorm a (P e : V) := by
        have hm := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg α)
        have hm2 := mul_le_mul_of_nonneg_left hnorm (norm_nonneg (φ.comp (twoScaleInl V_H W_loc)))
        exact hm.trans (by linarith)
      have h1 : Real.sqrt α * energyNorm a (P e : V) ≤ A := by
        rw [sq, ← mul_assoc] at hmul
        exact le_of_mul_le_mul_right hmul hpos
      rwa [le_inv_mul_iff₀ (Real.sqrt_pos.mpr hα)]
  have h_eQ_le : energyNorm a eQ ≤ γ_pg⁻¹ * (A + Real.sqrt β * energyNorm a (P d : V)) := by
    have heQ_eq : ((WithLp.ofLp u).1 : V) -
        sumLocalCorrector h_a W_loc a_loc ((WithLp.ofLp u).1 : V) = eQ :=
      congrArg (fun x ↦ ((WithLp.ofLp u).1 : V) - x) (sumLocalCorrector_apply h_a W_loc a_loc _)
    have hpg : γ_pg * energyNorm a eQ ≤ ‖pgLodForm a (sumLocalCorrector h_a W_loc a_loc) V_H
        (WithLp.ofLp u).1‖ := by
      simpa only [heQ_eq] using hpg_is (WithLp.ofLp u).1
    have hpg_le : ‖pgLodForm a (sumLocalCorrector h_a W_loc a_loc) V_H (WithLp.ofLp u).1‖ ≤
        A + Real.sqrt β * energyNorm a (P d : V) := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (add_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (energyNorm_nonneg _ _)))
        fun v_H ↦ ?_
      have hval : pgLodForm a (sumLocalCorrector h_a W_loc a_loc) V_H (WithLp.ofLp u).1 v_H =
          a e (v_H : V) - a (P d : V) (v_H : V) := by
        rw [pgLodForm_apply]
        have hsub : eQ = e - d := by rw [he_eq]; abel
        rw [heQ_eq, hsub, map_sub, sub_apply,
          apply_idealCorrector_eq h_a V_H d v_H.2]
      rw [Real.norm_eq_abs, hval]
      have h2 : |a (P d : V) (v_H : V)| ≤ Real.sqrt β * energyNorm a (P d : V) * ‖v_H‖ := by
        have hcs := abs_apply_le_energyNorm_mul hsym hapsd (P d : V) (v_H : V)
        have hvh := energyNorm_le_sqrt_mul_norm hβ.le hbdd (v_H : V)
        rw [Submodule.norm_coe] at hvh
        calc |a (P d : V) (v_H : V)|
            ≤ energyNorm a (P d : V) * energyNorm a (v_H : V) := hcs
          _ ≤ energyNorm a (P d : V) * (Real.sqrt β * ‖v_H‖) :=
              mul_le_mul_of_nonneg_left hvh (energyNorm_nonneg _ _)
          _ = Real.sqrt β * energyNorm a (P d : V) * ‖v_H‖ := by ring
      calc |a e (v_H : V) - a (P d : V) (v_H : V)|
          ≤ |a e (v_H : V)| + |a (P d : V) (v_H : V)| := abs_sub _ _
        _ ≤ A * ‖v_H‖ + Real.sqrt β * energyNorm a (P d : V) * ‖v_H‖ :=
            add_le_add (h_R_e v_H) h2
        _ = (A + Real.sqrt β * energyNorm a (P d : V)) * ‖v_H‖ := by ring
    rw [le_inv_mul_iff₀ hγ_pos]
    exact hpg.trans hpg_le
  have h_e_sub_P : energyNorm a (e - (P e : V)) ≤
      γ_pg⁻¹ * A + γ_pg⁻¹ * (Real.sqrt β * energyNorm a (P d : V)) +
        energyNorm a (d - (P d : V)) := by
    have hsplit : e - (P e : V) = (eQ - (P eQ : V)) + (d - (P d : V)) := by
      have hp : (P e : V) = (P eQ : V) + (P d : V) := by
        rw [he_eq, map_add, Submodule.coe_add]
      rw [hp, he_eq]
      abel
    have htri : energyNorm a (e - (P e : V)) ≤
        energyNorm a (eQ - (P eQ : V)) + energyNorm a (d - (P d : V)) := by
      rw [hsplit]
      exact energyNorm_add_le hsym hapsd _ _
    have h_eQ_sub : energyNorm a (eQ - (P eQ : V)) ≤ energyNorm a eQ := by
      have hpy : energyNorm a eQ ^ 2 =
          energyNorm a (eQ - (P eQ : V)) ^ 2 + energyNorm a (P eQ : V) ^ 2 :=
        sq_energyNorm_eq_sub_add_idealCorrector h_a hsym V_H eQ
      have hle : energyNorm a (eQ - (P eQ : V)) ^ 2 ≤ energyNorm a eQ ^ 2 := by
        nlinarith [sq_nonneg (energyNorm a (P eQ : V))]
      have hs := Real.sqrt_le_sqrt hle
      rwa [Real.sqrt_sq (energyNorm_nonneg _ _), Real.sqrt_sq (energyNorm_nonneg _ _)] at hs
    calc energyNorm a (e - (P e : V))
        ≤ energyNorm a (eQ - (P eQ : V)) + energyNorm a (d - (P d : V)) := htri
      _ ≤ energyNorm a eQ + energyNorm a (d - (P d : V)) := add_le_add h_eQ_sub le_rfl
      _ ≤ γ_pg⁻¹ * (A + Real.sqrt β * energyNorm a (P d : V)) + energyNorm a (d - (P d : V)) :=
          add_le_add h_eQ_le le_rfl
      _ = γ_pg⁻¹ * A + γ_pg⁻¹ * (Real.sqrt β * energyNorm a (P d : V)) +
            energyNorm a (d - (P d : V)) := by ring
  have h_e_sub_P_sq : energyNorm a (e - (P e : V)) ^ 2 ≤ 3 * γ_pg⁻¹ ^ 2 * (A ^ 2 + B ^ 2) := by
    have hc1 : energyNorm a (e - (P e : V)) ≤
        γ_pg⁻¹ * A + γ_pg⁻¹ * (Real.sqrt β * energyNorm a (P d : V)) +
          (Real.sqrt β)⁻¹ * (Real.sqrt β * energyNorm a (d - (P d : V))) := by
      have heq : (Real.sqrt β)⁻¹ * (Real.sqrt β * energyNorm a (d - (P d : V))) =
          energyNorm a (d - (P d : V)) := by
        have hs : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
        field_simp [hs]
      rwa [heq]
    have hc2 : (γ_pg⁻¹ * A + γ_pg⁻¹ * (Real.sqrt β * energyNorm a (P d : V)) +
        (Real.sqrt β)⁻¹ * (Real.sqrt β * energyNorm a (d - (P d : V)))) ^ 2 ≤
        (γ_pg⁻¹ ^ 2 + γ_pg⁻¹ ^ 2 + β⁻¹) *
          (A ^ 2 + β * energyNorm a (P d : V) ^ 2 + β * energyNorm a (d - (P d : V)) ^ 2) := by
      have hb : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
      have hbi : (Real.sqrt β)⁻¹ ^ 2 = β⁻¹ := by rw [inv_pow, hb]
      have h1 : (Real.sqrt β * energyNorm a (P d : V)) ^ 2 = β * energyNorm a (P d : V) ^ 2 := by
        rw [mul_pow, hb]
      have h2 : (Real.sqrt β * energyNorm a (d - (P d : V))) ^ 2 =
          β * energyNorm a (d - (P d : V)) ^ 2 := by
        rw [mul_pow, hb]
      rw [← hbi, ← h1, ← h2]
      nlinarith [sq_nonneg (γ_pg⁻¹ * (Real.sqrt β * energyNorm a (P d : V)) - γ_pg⁻¹ * A),
        sq_nonneg (γ_pg⁻¹ * (Real.sqrt β * energyNorm a (d - (P d : V))) -
          (Real.sqrt β)⁻¹ * A),
        sq_nonneg (γ_pg⁻¹ * (Real.sqrt β * energyNorm a (d - (P d : V))) -
          (Real.sqrt β)⁻¹ * (Real.sqrt β * energyNorm a (P d : V)))]
    have hd_py : energyNorm a d ^ 2 =
        energyNorm a (d - (P d : V)) ^ 2 + energyNorm a (P d : V) ^ 2 :=
      sq_energyNorm_eq_sub_add_idealCorrector h_a hsym V_H d
    have hrhs_le : A ^ 2 + β * energyNorm a (P d : V) ^ 2 +
        β * energyNorm a (d - (P d : V)) ^ 2 ≤ A ^ 2 + B ^ 2 := by
      have hsum_d : β * energyNorm a (P d : V) ^ 2 + β * energyNorm a (d - (P d : V)) ^ 2 =
          β * energyNorm a d ^ 2 := by rw [hd_py]; ring
      linarith [hβd_le_B]
    have hcoef_le : γ_pg⁻¹ ^ 2 + γ_pg⁻¹ ^ 2 + β⁻¹ ≤ 3 * γ_pg⁻¹ ^ 2 := by
      have h_ab : β⁻¹ ≤ α⁻¹ := inv_anti₀ hα hαβ
      have h_ag : α⁻¹ ≤ γ_pg⁻¹ ^ 2 := by
        rw [← Real.sq_sqrt hα.le, ← inv_pow]
        exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hγ_pos hγ_le) 2
      linarith
    have hsq_p : energyNorm a (e - (P e : V)) ^ 2 ≤
        (γ_pg⁻¹ * A + γ_pg⁻¹ * (Real.sqrt β * energyNorm a (P d : V)) +
          (Real.sqrt β)⁻¹ * (Real.sqrt β * energyNorm a (d - (P d : V)))) ^ 2 :=
      pow_le_pow_left₀ (energyNorm_nonneg _ _) hc1 2
    exact hsq_p.trans (hc2.trans (mul_le_mul hcoef_le hrhs_le (by positivity) (by positivity)))
  have hα_inv_le : α⁻¹ ≤ γ_pg⁻¹ ^ 2 := by
    rw [← Real.sq_sqrt hα.le, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hγ_pos hγ_le) 2
  have hPe_sq : energyNorm a (P e : V) ^ 2 ≤ γ_pg⁻¹ ^ 2 * A ^ 2 := by
    have hs := pow_le_pow_left₀ (energyNorm_nonneg _ _) hPe_le 2
    rw [mul_pow, inv_pow, Real.sq_sqrt hα.le] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right hα_inv_le (sq_nonneg A))
  have hSf_sq : ρ * Sf2 ≤ γ_pg⁻¹ ^ 2 * B ^ 2 :=
    hB_bound.trans (mul_le_mul_of_nonneg_right hα_inv_le (sq_nonneg B))
  have he_py : energyNorm a e ^ 2 =
      energyNorm a (e - (P e : V)) ^ 2 + energyNorm a (P e : V) ^ 2 :=
    sq_energyNorm_eq_sub_add_idealCorrector h_a hsym V_H e
  have hAnorm_sq : twoScaleANorm h_a W_loc a_loc ρ V_H u ^ 2 ≤ 5 * γ_pg⁻¹ ^ 2 * ‖φ‖ ^ 2 := by
    rw [sq_twoScaleANorm h_a W_loc a_loc hρ_pos.le, hdual]
    have he_eq' : energyNorm a e ^ 2 + ρ * Sf2 ≤ 4 * γ_pg⁻¹ ^ 2 * (A ^ 2 + B ^ 2) := by
      linarith [he_py, h_e_sub_P_sq, hPe_sq, hSf_sq]
    have hnn : 0 ≤ γ_pg⁻¹ ^ 2 * (A ^ 2 + B ^ 2) := by positivity
    exact he_eq'.trans (by linarith)
  have hfin_sq : ((γ_pg / Real.sqrt 5) * twoScaleANorm h_a W_loc a_loc ρ V_H u) ^ 2 ≤ ‖φ‖ ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
    have hm := mul_le_mul_of_nonneg_left hAnorm_sq (show 0 ≤ γ_pg ^ 2 / 5 by positivity)
    have hcancel : γ_pg ^ 2 / 5 * (5 * γ_pg⁻¹ ^ 2 * ‖φ‖ ^ 2) = ‖φ‖ ^ 2 := by
      field_simp [hγ_pos.ne']
    rwa [hcancel] at hm
  have hs := Real.sqrt_le_sqrt hfin_sq
  have hnn : 0 ≤ (γ_pg / Real.sqrt 5) * twoScaleANorm h_a W_loc a_loc ρ V_H u :=
    mul_nonneg (div_nonneg hγ_pos.le (Real.sqrt_nonneg _)) (twoScaleANorm_nonneg _ _ _ _ _ _)
  rwa [Real.sqrt_sq hnn, Real.sqrt_sq (norm_nonneg φ)] at hs

/-- The two-scale residual-based energy error indicator
`η_{a}(u) = √5 * γ_pg⁻¹ * ‖F - B u‖`. -/
def twoScaleEnergyErrorIndicator {V_H : Submodule ℝ V} {W_loc : ι_T → Submodule ℝ V}
    (γ_pg : ℝ)
    (B : TwoScaleSpace V_H W_loc →L[ℝ] TwoScaleSpace V_H W_loc →L[ℝ] ℝ)
    (F : StrongDual ℝ (TwoScaleSpace V_H W_loc))
    (u : TwoScaleSpace V_H W_loc) : ℝ :=
  Real.sqrt 5 * γ_pg⁻¹ * ‖F - B u‖

/-- Definitional unfolding of `FiniteElement.twoScaleEnergyErrorIndicator`. -/
theorem twoScaleEnergyErrorIndicator_def {V_H : Submodule ℝ V} {W_loc : ι_T → Submodule ℝ V}
    (γ_pg : ℝ)
    (B : TwoScaleSpace V_H W_loc →L[ℝ] TwoScaleSpace V_H W_loc →L[ℝ] ℝ)
    (F : StrongDual ℝ (TwoScaleSpace V_H W_loc))
    (u : TwoScaleSpace V_H W_loc) :
    twoScaleEnergyErrorIndicator γ_pg B F u = Real.sqrt 5 * γ_pg⁻¹ * ‖F - B u‖ := by
  rfl

/-- The two-scale residual-based `H¹` error indicator
`η_{1}(u) = √5 * C_I * (√α)⁻¹ * γ_pg⁻¹ * ‖F - B u‖`. -/
def twoScaleH1ErrorIndicator {V_H : Submodule ℝ V} {W_loc : ι_T → Submodule ℝ V}
    (C_I α γ_pg : ℝ)
    (B : TwoScaleSpace V_H W_loc →L[ℝ] TwoScaleSpace V_H W_loc →L[ℝ] ℝ)
    (F : StrongDual ℝ (TwoScaleSpace V_H W_loc))
    (u : TwoScaleSpace V_H W_loc) : ℝ :=
  Real.sqrt 5 * C_I * (Real.sqrt α)⁻¹ * γ_pg⁻¹ * ‖F - B u‖

/-- Definitional unfolding of `FiniteElement.twoScaleH1ErrorIndicator`. -/
theorem twoScaleH1ErrorIndicator_def {V_H : Submodule ℝ V} {W_loc : ι_T → Submodule ℝ V}
    (C_I α γ_pg : ℝ)
    (B : TwoScaleSpace V_H W_loc →L[ℝ] TwoScaleSpace V_H W_loc →L[ℝ] ℝ)
    (F : StrongDual ℝ (TwoScaleSpace V_H W_loc))
    (u : TwoScaleSpace V_H W_loc) :
    twoScaleH1ErrorIndicator C_I α γ_pg B F u =
      Real.sqrt 5 * C_I * (Real.sqrt α)⁻¹ * γ_pg⁻¹ * ‖F - B u‖ := by
  rfl

/-- Nonnegativity of `FiniteElement.twoScaleEnergyErrorIndicator` when `0 ≤ γ_pg`. -/
theorem twoScaleEnergyErrorIndicator_nonneg {V_H : Submodule ℝ V} {W_loc : ι_T → Submodule ℝ V}
    {γ_pg : ℝ} (hγ : 0 ≤ γ_pg)
    (B : TwoScaleSpace V_H W_loc →L[ℝ] TwoScaleSpace V_H W_loc →L[ℝ] ℝ)
    (F : StrongDual ℝ (TwoScaleSpace V_H W_loc)) (u : TwoScaleSpace V_H W_loc) :
    0 ≤ twoScaleEnergyErrorIndicator γ_pg B F u := by
  rw [twoScaleEnergyErrorIndicator_def]
  positivity

/-- Scaling relation `η_1(u) = C_I * (√α)⁻¹ * η_a(u)`. -/
theorem twoScaleH1ErrorIndicator_eq_mul_energyErrorIndicator
    {V_H : Submodule ℝ V} {W_loc : ι_T → Submodule ℝ V} (C_I α γ_pg : ℝ)
    (B : TwoScaleSpace V_H W_loc →L[ℝ] TwoScaleSpace V_H W_loc →L[ℝ] ℝ)
    (F : StrongDual ℝ (TwoScaleSpace V_H W_loc)) (u : TwoScaleSpace V_H W_loc) :
    twoScaleH1ErrorIndicator C_I α γ_pg B F u =
      C_I * (Real.sqrt α)⁻¹ * twoScaleEnergyErrorIndicator γ_pg B F u := by
  rw [twoScaleH1ErrorIndicator_def, twoScaleEnergyErrorIndicator_def]
  ring

/-- **Two-scale a posteriori error estimates**:
exact two-sided reliability and efficiency bounds in both `twoScaleANorm` and `twoScaleSnorm`
against the exact two-scale solution `u* = twoScaleLift h_a h_pg ℓ`. -/
theorem twoScale_aPosteriori {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (hsym : ∀ x y : V, a x y = a y x)
    (V_H : Submodule ℝ V) [CompleteSpace V_H]
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    (hsum : ∀ u v : V, ∑ t : ι_T, a_loc t u v = a u v)
    (hsym_loc : ∀ t : ι_T, ∀ u v : V, a_loc t u v = a_loc t v u)
    (hpsd_loc : ∀ t : ι_T, ∀ u : V, 0 ≤ a_loc t u u)
    (h_pg : IsCoercive (pgLodForm a (sumLocalCorrector h_a W_loc a_loc) V_H))
    {α β C_I C_ovl γ_pg : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hCI : 1 ≤ C_I)
    (hCovl : 1 ≤ C_ovl) (hγ_pos : 0 < γ_pg) (hγ_le : γ_pg ≤ Real.sqrt α)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (hbdd : ∀ v : V, a v v ≤ β * ‖v‖ ^ 2)
    (hstab : ∀ (u_H : V_H) (u_f : ι_T → V),
      (∀ t, u_f t ∈ W_loc t) → ‖(u_H : V)‖ ≤ C_I * ‖(u_H : V) - ∑ t : ι_T, u_f t‖)
    (h_ovl : ∀ v : ι_T → V, (∀ t, v t ∈ W_loc t) →
      energyNorm a (∑ t : ι_T, v t) ^ 2 ≤ C_ovl * ∑ t : ι_T, energyNorm a (v t) ^ 2)
    (hpg_is : ∀ w_H : V_H,
      γ_pg * energyNorm a ((w_H : V) - sumLocalCorrector h_a W_loc a_loc (w_H : V)) ≤
        ‖pgLodForm a (sumLocalCorrector h_a W_loc a_loc) V_H w_H‖)
    (ℓ : StrongDual ℝ V) (u : TwoScaleSpace V_H W_loc) :
    let ρ := C_ovl * (β / α)
    let B := twoScaleBilin a a_loc ρ V_H W_loc
    let F := twoScaleRhs ℓ V_H W_loc
    let uStar := twoScaleLift h_a h_pg ℓ
    let ηa := twoScaleEnergyErrorIndicator γ_pg B F u
    let η1 := twoScaleH1ErrorIndicator C_I α γ_pg B F u
    twoScaleANorm h_a W_loc a_loc ρ V_H (uStar - u) ≤ ηa ∧
    ηa ≤ Real.sqrt 5 * γ_pg⁻¹ * Real.sqrt β * twoScaleANorm h_a W_loc a_loc ρ V_H (uStar - u) ∧
    twoScaleSnorm h_a W_loc a_loc ρ V_H (uStar - u) ≤ η1 ∧
    η1 ≤ Real.sqrt 15 * C_I * Real.sqrt (C_ovl + 1) * Real.sqrt (β / α) * γ_pg⁻¹ * Real.sqrt β *
      twoScaleSnorm h_a W_loc a_loc ρ V_H (uStar - u) := by
  intro ρ B F uStar ηa η1
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hκ : 1 ≤ β / α := (one_le_div hα).mpr hαβ
  have hρ : 1 ≤ ρ := by dsimp [ρ]; exact one_le_mul_of_one_le_of_one_le hCovl hκ
  have hρ_nn : 0 ≤ ρ := by linarith
  have hres : F - B u = B (uStar - u) := by
    ext v
    have hsol : B uStar v = F v :=
      (isTwoScaleSolution_def a a_loc ρ V_H W_loc ℓ uStar).mp
        (twoScaleLift_isTwoScaleSolution h_a h_pg ρ ℓ) v
    simp only [sub_apply, map_sub, hsol]
  have his := twoScaleBilin_infSup h_a hsym V_H W_loc a_loc hα hαβ hCovl hγ_pos hγ_le hcoer hbdd
    h_ovl hpg_is (uStar - u)
  have hbd := norm_twoScaleBilin_le h_a hsym W_loc a_loc hρ_nn hβ.le hbdd V_H (uStar - u)
  have h1 : twoScaleANorm h_a W_loc a_loc ρ V_H (uStar - u) ≤ ηa := by
    dsimp [ηa]
    rw [twoScaleEnergyErrorIndicator_def, hres]
    have hm := mul_le_mul_of_nonneg_left his (show 0 ≤ Real.sqrt 5 * γ_pg⁻¹ by positivity)
    have hcancel : Real.sqrt 5 * γ_pg⁻¹ * (γ_pg / Real.sqrt 5 *
        twoScaleANorm h_a W_loc a_loc ρ V_H (uStar - u)) =
        twoScaleANorm h_a W_loc a_loc ρ V_H (uStar - u) := by
      field_simp [hγ_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne']
    rwa [hcancel] at hm
  have h2 : ηa ≤ Real.sqrt 5 * γ_pg⁻¹ * Real.sqrt β *
      twoScaleANorm h_a W_loc a_loc ρ V_H (uStar - u) := by
    dsimp [ηa]
    rw [twoScaleEnergyErrorIndicator_def, hres]
    have hm := mul_le_mul_of_nonneg_left hbd (show 0 ≤ Real.sqrt 5 * γ_pg⁻¹ by positivity)
    exact hm.trans_eq (by ring)
  have hequiv := twoScaleANorm_equiv_twoScaleSnorm h_a hsym W_loc a_loc hsum hsym_loc hpsd_loc
    hα hβ.le hCI (by linarith) hρ hcoer hbdd V_H hstab h_ovl (uStar - u)
  have h3 : twoScaleSnorm h_a W_loc a_loc ρ V_H (uStar - u) ≤ η1 := by
    rw [show η1 = C_I * (Real.sqrt α)⁻¹ * ηa from
      twoScaleH1ErrorIndicator_eq_mul_energyErrorIndicator C_I α γ_pg B F u]
    have hm := mul_le_mul_of_nonneg_left (hequiv.1.trans h1)
      (show 0 ≤ C_I * (Real.sqrt α)⁻¹ by positivity)
    have hcancel : C_I * (Real.sqrt α)⁻¹ * (C_I⁻¹ * Real.sqrt α *
        twoScaleSnorm h_a W_loc a_loc ρ V_H (uStar - u)) =
        twoScaleSnorm h_a W_loc a_loc ρ V_H (uStar - u) := by
      field_simp [(by linarith : (0 : ℝ) < C_I).ne', (Real.sqrt_pos.mpr hα).ne']
    rwa [hcancel] at hm
  have h4 : η1 ≤ Real.sqrt 15 * C_I * Real.sqrt (C_ovl + 1) * Real.sqrt (β / α) *
      γ_pg⁻¹ * Real.sqrt β * twoScaleSnorm h_a W_loc a_loc ρ V_H (uStar - u) := by
    rw [show η1 = C_I * (Real.sqrt α)⁻¹ * ηa from
      twoScaleH1ErrorIndicator_eq_mul_energyErrorIndicator C_I α γ_pg B F u]
    have hm1 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C_I * (Real.sqrt α)⁻¹ by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hequiv.2
      (show 0 ≤ C_I * (Real.sqrt α)⁻¹ * (Real.sqrt 5 * γ_pg⁻¹ * Real.sqrt β) by positivity)
    have hm1' : C_I * (Real.sqrt α)⁻¹ * ηa ≤
        C_I * (Real.sqrt α)⁻¹ * (Real.sqrt 5 * γ_pg⁻¹ * Real.sqrt β) *
          twoScaleANorm h_a W_loc a_loc ρ V_H (uStar - u) :=
      hm1.trans_eq (by ring)
    have hcomb := hm1'.trans hm2
    have h15 : Real.sqrt 15 = Real.sqrt 5 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    have hκs : Real.sqrt (β / α) = Real.sqrt β * (Real.sqrt α)⁻¹ := by
      rw [Real.sqrt_div hβ.le, div_eq_mul_inv]
    have hcov : Real.sqrt (C_ovl + 1) = Real.sqrt (1 + C_ovl) := by rw [add_comm]
    refine hcomb.trans_eq ?_
    rw [h15, hκs, hcov]
    ring
  exact ⟨h1, h2, h3, h4⟩

private theorem norm_le_M_mul_twoScaleSnorm {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    (hsum : ∀ u v : V, ∑ t : ι_T, a_loc t u v = a u v)
    (hsym_loc : ∀ t : ι_T, ∀ u v : V, a_loc t u v = a_loc t v u)
    (hpsd_loc : ∀ t : ι_T, ∀ u : V, 0 ≤ a_loc t u u)
    {α β ρ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hρ : 0 < ρ)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (hbdd : ∀ v : V, a v v ≤ β * ‖v‖ ^ 2)
    (V_H : Submodule ℝ V) (w : TwoScaleSpace V_H W_loc) :
    ‖w‖ ≤ Real.sqrt (1 + 2 * (β / α) + 2 * ρ⁻¹) * twoScaleSnorm h_a W_loc a_loc ρ V_H w := by
  have hapsd : ∀ x : V, 0 ≤ a x x := fun x ↦ h_a.apply_self_nonneg x
  set M : ℝ := Real.sqrt (1 + 2 * (β / α) + 2 * ρ⁻¹)
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  set wH : V := ((WithLp.ofLp w).1 : V)
  set wf : ι_T → V := fun t ↦ ((WithLp.ofLp w).2.ofLp t : V)
  set Q : ι_T → V := fun t ↦ (localCorrector h_a W_loc a_loc t wH : V)
  have hQ_sq : ∑ t : ι_T, ‖Q t‖ ^ 2 ≤ (β / α) * ‖wH‖ ^ 2 := by
    have h1 : ∑ t : ι_T, ‖Q t‖ ^ 2 ≤ α⁻¹ * ∑ t : ι_T, energyNorm a (Q t) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [sq_energyNorm hapsd, le_inv_mul_iff₀ hα]
      nlinarith [hcoer (Q t)]
    have h2 := sum_energyNorm_localCorrector_sq_le h_a W_loc a_loc hsum hsym_loc hpsd_loc wH
    have h3 : energyNorm a wH ^ 2 ≤ β * ‖wH‖ ^ 2 := by
      rw [sq_energyNorm hapsd]
      exact hbdd wH
    have h123 := h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (inv_nonneg.mpr hα.le))
    rwa [← mul_assoc, inv_mul_eq_div] at h123
  have hwf_sq : ∑ t : ι_T, ‖wf t‖ ^ 2 ≤
      2 * (β / α) * ‖wH‖ ^ 2 + 2 * ρ⁻¹ * (ρ * ∑ t : ι_T, ‖Q t - wf t‖ ^ 2) := by
    have hterm : ∀ t : ι_T, ‖wf t‖ ^ 2 ≤ 2 * ‖Q t‖ ^ 2 + 2 * ‖Q t - wf t‖ ^ 2 := by
      intro t
      have hw_eq : wf t = Q t - (Q t - wf t) := by abel
      have htri : ‖wf t‖ ≤ ‖Q t‖ + ‖Q t - wf t‖ := by
        conv_lhs => rw [hw_eq]
        exact norm_sub_le (Q t) (Q t - wf t)
      have hs := pow_le_pow_left₀ (norm_nonneg _) htri 2
      exact hs.trans (by nlinarith [sq_nonneg (‖Q t‖ - ‖Q t - wf t‖)])
    have hsum_wf : ∑ t : ι_T, ‖wf t‖ ^ 2 ≤
        2 * ∑ t : ι_T, ‖Q t‖ ^ 2 + 2 * ∑ t : ι_T, ‖Q t - wf t‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun t _ ↦ hterm t
    have hcancel : 2 * ρ⁻¹ * (ρ * ∑ t : ι_T, ‖Q t - wf t‖ ^ 2) =
        2 * ∑ t : ι_T, ‖Q t - wf t‖ ^ 2 := by
      field_simp [hρ.ne']
    rw [hcancel]
    linarith
  have hw_sq : ‖w‖ ^ 2 ≤ M ^ 2 * twoScaleSnorm h_a W_loc a_loc ρ V_H w ^ 2 := by
    rw [norm_sq_twoScaleSpace, sq_twoScaleSnorm h_a W_loc a_loc hρ.le]
    have hM2 : M ^ 2 = 1 + 2 * (β / α) + 2 * ρ⁻¹ := by
      have hnn : 0 ≤ 1 + 2 * (β / α) + 2 * ρ⁻¹ := by positivity
      exact Real.sq_sqrt hnn
    rw [hM2]
    have hwH_nn : 0 ≤ ‖wH‖ ^ 2 := sq_nonneg _
    have hS_nn : 0 ≤ ρ * ∑ t : ι_T, ‖Q t - wf t‖ ^ 2 :=
      mul_nonneg hρ.le (Finset.sum_nonneg fun t _ ↦ sq_nonneg _)
    have h2rho : 0 ≤ 2 * ρ⁻¹ := by positivity
    have h1ba : 0 ≤ 1 + 2 * (β / α) := by positivity
    calc ‖wH‖ ^ 2 + ∑ t : ι_T, ‖wf t‖ ^ 2
        ≤ ‖wH‖ ^ 2 + (2 * (β / α) * ‖wH‖ ^ 2 + 2 * ρ⁻¹ * (ρ * ∑ t : ι_T, ‖Q t - wf t‖ ^ 2)) :=
          add_le_add le_rfl hwf_sq
      _ = (1 + 2 * (β / α)) * ‖wH‖ ^ 2 + 2 * ρ⁻¹ * (ρ * ∑ t : ι_T, ‖Q t - wf t‖ ^ 2) := by ring
      _ ≤ (1 + 2 * (β / α) + 2 * ρ⁻¹) * ‖wH‖ ^ 2 +
            (1 + 2 * (β / α) + 2 * ρ⁻¹) * (ρ * ∑ t : ι_T, ‖Q t - wf t‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) hwH_nn)
            (mul_le_mul_of_nonneg_right (by linarith) hS_nn)
      _ = (1 + 2 * (β / α) + 2 * ρ⁻¹) * (‖wH‖ ^ 2 + ρ * ∑ t : ι_T, ‖Q t - wf t‖ ^ 2) := by
          ring
  have hs := Real.sqrt_le_sqrt hw_sq
  rwa [Real.sqrt_sq (norm_nonneg w), Real.sqrt_mul (sq_nonneg M),
    Real.sqrt_sq hM_nn, Real.sqrt_sq (twoScaleSnorm_nonneg _ _ _ _ _ _)] at hs

private theorem existsUnique_min_residual_of_lowerBound
    {V_H : Submodule ℝ V} [CompleteSpace V_H]
    {W_loc : ι_T → Submodule ℝ V} [∀ t, CompleteSpace (W_loc t)]
    (B : TwoScaleSpace V_H W_loc →L[ℝ] StrongDual ℝ (TwoScaleSpace V_H W_loc))
    (W_rb : Submodule ℝ (TwoScaleSpace V_H W_loc)) [CompleteSpace W_rb]
    (F : StrongDual ℝ (TwoScaleSpace V_H W_loc))
    {c : ℝ} (hc : 0 < c) (hlow : ∀ w : TwoScaleSpace V_H W_loc, c * ‖w‖ ≤ ‖B w‖) :
    ∃! u_rb : W_rb, ∀ v_rb : W_rb,
      ‖F - B (u_rb : TwoScaleSpace V_H W_loc)‖ ≤ ‖F - B (v_rb : TwoScaleSpace V_H W_loc)‖ := by
  let R : StrongDual ℝ (TwoScaleSpace V_H W_loc) →L[ℝ] TwoScaleSpace V_H W_loc :=
    ((InnerProductSpace.toDual ℝ
      (TwoScaleSpace V_H W_loc)).symm.toLinearIsometry).toContinuousLinearMap
  have hR_norm : ∀ φ : StrongDual ℝ (TwoScaleSpace V_H W_loc), ‖R φ‖ = ‖φ‖ := fun φ ↦
    (InnerProductSpace.toDual ℝ (TwoScaleSpace V_H W_loc)).symm.norm_map φ
  let T : W_rb →L[ℝ] TwoScaleSpace V_H W_loc := R.comp (B.comp W_rb.subtypeL)
  have hT_low : ∀ w : W_rb, c * ‖w‖ ≤ ‖T w‖ := by
    intro w
    change c * ‖w‖ ≤ ‖R (B (w : TwoScaleSpace V_H W_loc))‖
    rw [hR_norm]
    simpa only [Submodule.norm_coe] using hlow (w : TwoScaleSpace V_H W_loc)
  have hT_anti : AntilipschitzWith (Real.toNNReal c⁻¹) T := by
    rw [antilipschitzWith_iff_le_mul_nndist]
    intro w₁ w₂
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ (inv_nonneg.mpr hc.le),
      ← dist_nndist, ← dist_nndist, dist_eq_norm, dist_eq_norm, ← map_sub]
    have hsub := hT_low (w₁ - w₂)
    exact (le_inv_mul_iff₀ hc).mpr (by linarith)
  have hrange_complete : CompleteSpace ↥(LinearMap.range T.toLinearMap) :=
    hT_anti.completeSpace_range_clm
  let K : Set (TwoScaleSpace V_H W_loc) :=
    (LinearMap.range T.toLinearMap : Set (TwoScaleSpace V_H W_loc))
  have hisComplete : IsComplete K :=
    completeSpace_coe_iff_isComplete.mp hrange_complete
  have hconv : Convex ℝ K := (LinearMap.range T.toLinearMap).convex
  have hne : K.Nonempty := ⟨0, 0, map_zero T⟩
  rcases exists_norm_eq_iInf_of_complete_convex hne hisComplete hconv (R F) with
    ⟨y_star, ⟨u_rb, hu_eq⟩, hy_min⟩
  have hu_min : ∀ v_rb : W_rb,
      ‖F - B (u_rb : TwoScaleSpace V_H W_loc)‖ ≤ ‖F - B (v_rb : TwoScaleSpace V_H W_loc)‖ := by
    intro v_rb
    have h1 : ‖F - B (u_rb : TwoScaleSpace V_H W_loc)‖ = ‖R F - y_star‖ := by
      rw [← hu_eq, ← hR_norm, map_sub]; rfl
    have h2 : ‖F - B (v_rb : TwoScaleSpace V_H W_loc)‖ = ‖R F - T v_rb‖ := by
      rw [← hR_norm, map_sub]; rfl
    let dist_fn : K → ℝ := fun y ↦ ‖R F - (y : TwoScaleSpace V_H W_loc)‖
    have hbdd_inf : BddBelow (Set.range dist_fn) := ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
    have hci : (⨅ y : K, dist_fn y) ≤ dist_fn ⟨T v_rb, v_rb, rfl⟩ :=
      ciInf_le hbdd_inf ⟨T v_rb, v_rb, rfl⟩
    rw [h1, h2, hy_min]
    exact hci
  refine ⟨u_rb, hu_min, fun v_rb hv_min ↦ ?_⟩
  have h_eq_norm : ‖R F - T v_rb‖ = ‖R F - T u_rb‖ := by
    have h1 : ‖R F - T v_rb‖ ≤ ‖R F - T u_rb‖ := by
      have := hv_min u_rb
      rwa [← hR_norm (F - B (v_rb : TwoScaleSpace V_H W_loc)), map_sub,
        ← hR_norm (F - B (u_rb : TwoScaleSpace V_H W_loc)), map_sub] at this
    have h2 : ‖R F - T u_rb‖ ≤ ‖R F - T v_rb‖ := by
      have := hu_min v_rb
      rwa [← hR_norm (F - B (v_rb : TwoScaleSpace V_H W_loc)), map_sub,
        ← hR_norm (F - B (u_rb : TwoScaleSpace V_H W_loc)), map_sub] at this
    exact le_antisymm h1 h2
  have hpar := parallelogram_law_with_norm ℝ (R F - T u_rb) (R F - T v_rb)
  have hmid : (1 / 2 : ℝ) • (T u_rb + T v_rb) = T ((1 / 2 : ℝ) • (u_rb + v_rb)) := by
    rw [map_smul, map_add]
  have hmid_ge : ‖R F - T u_rb‖ ≤ ‖R F - (1 / 2 : ℝ) • (T u_rb + T v_rb)‖ := by
    have h_u := hu_min ((1 / 2 : ℝ) • (u_rb + v_rb))
    have h_lhs : ‖R F - T u_rb‖ = ‖F - B (u_rb : TwoScaleSpace V_H W_loc)‖ := by
      rw [← hR_norm, map_sub]; rfl
    have h_rhs : ‖R F - T ((1 / 2 : ℝ) • (u_rb + v_rb))‖ =
        ‖F - B (((1 / 2 : ℝ) • (u_rb + v_rb) : W_rb) : TwoScaleSpace V_H W_loc)‖ := by
      rw [← hR_norm, map_sub]; rfl
    rw [hmid, h_lhs, h_rhs]
    exact h_u
  have hdiff_sub : (R F - T u_rb) - (R F - T v_rb) = T (v_rb - u_rb) := by
    rw [map_sub]; abel
  have hadd_eq : (R F - T u_rb) + (R F - T v_rb) =
      (2 : ℝ) • (R F - (1 / 2 : ℝ) • (T u_rb + T v_rb)) := by
    module
  rw [hdiff_sub, hadd_eq, norm_smul, Real.norm_ofNat, mul_pow, h_eq_norm] at hpar
  have hmid_sq : ‖R F - T u_rb‖ ^ 2 ≤ ‖R F - (1 / 2 : ℝ) • (T u_rb + T v_rb)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hmid_ge 2
  have hT_zero : ‖T (v_rb - u_rb)‖ = 0 := by
    have hsq0 : ‖T (v_rb - u_rb)‖ ^ 2 ≤ 0 := by nlinarith
    exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
  have hsub0 : v_rb - u_rb = 0 := by
    have hl := hT_low (v_rb - u_rb)
    rw [hT_zero] at hl
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hl hc) (norm_nonneg _))
  exact sub_eq_zero.mp hsub0

/-- **Existence and uniqueness of the two-scale residual-minimization problem** on any complete
linear subspace `W_rb ≤ TwoScaleSpace V_H W_loc`. -/
theorem existsUnique_twoScaleResidualMin
    {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a) (hsym : ∀ x y : V, a x y = a y x)
    (V_H : Submodule ℝ V) [CompleteSpace V_H]
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    (hsum : ∀ u v : V, ∑ t : ι_T, a_loc t u v = a u v)
    (hsym_loc : ∀ t : ι_T, ∀ u v : V, a_loc t u v = a_loc t v u)
    (hpsd_loc : ∀ t : ι_T, ∀ u : V, 0 ≤ a_loc t u u)
    {α β C_I C_ovl γ_pg : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hCI : 1 ≤ C_I)
    (hCovl : 1 ≤ C_ovl) (hγ_pos : 0 < γ_pg) (hγ_le : γ_pg ≤ Real.sqrt α)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (hbdd : ∀ v : V, a v v ≤ β * ‖v‖ ^ 2)
    (hstab : ∀ (u_H : V_H) (u_f : ι_T → V),
      (∀ t, u_f t ∈ W_loc t) → ‖(u_H : V)‖ ≤ C_I * ‖(u_H : V) - ∑ t : ι_T, u_f t‖)
    (h_ovl : ∀ v : ι_T → V, (∀ t, v t ∈ W_loc t) →
      energyNorm a (∑ t : ι_T, v t) ^ 2 ≤ C_ovl * ∑ t : ι_T, energyNorm a (v t) ^ 2)
    (hpg_is : ∀ w_H : V_H,
      γ_pg * energyNorm a ((w_H : V) - sumLocalCorrector h_a W_loc a_loc (w_H : V)) ≤
        ‖pgLodForm a (sumLocalCorrector h_a W_loc a_loc) V_H w_H‖)
    (W_rb : Submodule ℝ (TwoScaleSpace V_H W_loc)) [CompleteSpace W_rb]
    (ℓ : StrongDual ℝ V) :
    let ρ := C_ovl * (β / α)
    let B := twoScaleBilin a a_loc ρ V_H W_loc
    let F := twoScaleRhs ℓ V_H W_loc
    ∃! u_rb : W_rb, ∀ v_rb : W_rb, ‖F - B (u_rb : TwoScaleSpace V_H W_loc)‖ ≤
      ‖F - B (v_rb : TwoScaleSpace V_H W_loc)‖ := by
  intro ρ B F
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hκ : 1 ≤ β / α := (one_le_div hα).mpr hαβ
  have hρ : 1 ≤ ρ := by dsimp [ρ]; exact one_le_mul_of_one_le_of_one_le hCovl hκ
  have hρ_pos : 0 < ρ := by linarith
  set M : ℝ := Real.sqrt (1 + 2 * (β / α) + 2 * ρ⁻¹)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
  set c : ℝ := (γ_pg / Real.sqrt 5) * (C_I⁻¹ * Real.sqrt α) / M
  have hc_pos : 0 < c := by positivity
  refine existsUnique_min_residual_of_lowerBound B W_rb F hc_pos fun w ↦ ?_
  have h1 := twoScaleBilin_infSup h_a hsym V_H W_loc a_loc hα hαβ hCovl hγ_pos hγ_le
    hcoer hbdd h_ovl hpg_is w
  have h2 := (twoScaleANorm_equiv_twoScaleSnorm h_a hsym W_loc a_loc hsum hsym_loc hpsd_loc
    hα hβ.le hCI (by linarith) hρ hcoer hbdd V_H hstab h_ovl w).1
  have h3 := norm_le_M_mul_twoScaleSnorm h_a W_loc a_loc hsum hsym_loc hpsd_loc
    hα hβ.le hρ_pos hcoer hbdd V_H w
  have hm1 : c * ‖w‖ ≤ (γ_pg / Real.sqrt 5) * (C_I⁻¹ * Real.sqrt α) *
      twoScaleSnorm h_a W_loc a_loc ρ V_H w := by
    have hm := mul_le_mul_of_nonneg_left h3
      (show 0 ≤ (γ_pg / Real.sqrt 5) * (C_I⁻¹ * Real.sqrt α) / M by positivity)
    have hcancel : (γ_pg / Real.sqrt 5) * (C_I⁻¹ * Real.sqrt α) / M *
        (M * twoScaleSnorm h_a W_loc a_loc ρ V_H w) =
        (γ_pg / Real.sqrt 5) * (C_I⁻¹ * Real.sqrt α) *
          twoScaleSnorm h_a W_loc a_loc ρ V_H w := by
      field_simp [hM_pos.ne']
    exact hm.trans_eq hcancel
  have hm2 : (γ_pg / Real.sqrt 5) * (C_I⁻¹ * Real.sqrt α) *
      twoScaleSnorm h_a W_loc a_loc ρ V_H w ≤
      (γ_pg / Real.sqrt 5) * twoScaleANorm h_a W_loc a_loc ρ V_H w := by
    have hm := mul_le_mul_of_nonneg_left h2 (show 0 ≤ γ_pg / Real.sqrt 5 by positivity)
    simpa only [mul_assoc] using hm
  exact hm1.trans (hm2.trans h1)

/-- **Two-scale a priori quasi-optimality bounds**:
any residual minimizer `u_rb ∈ W_rb` satisfies quasi-optimality in both `twoScaleANorm` and
`twoScaleSnorm` with exact constants `√5 γ_pg⁻¹ √β` and
`√15 C_I √(C_ovl + 1) √κ γ_pg⁻¹ √β`. -/
theorem twoScale_aPriori {a : V →L[ℝ] V →L[ℝ] ℝ} (h_a : IsCoercive a)
    (hsym : ∀ x y : V, a x y = a y x)
    (V_H : Submodule ℝ V) [CompleteSpace V_H]
    (W_loc : ι_T → Submodule ℝ V) [∀ t, CompleteSpace (W_loc t)]
    (a_loc : ι_T → V →L[ℝ] V →L[ℝ] ℝ)
    (hsum : ∀ u v : V, ∑ t : ι_T, a_loc t u v = a u v)
    (hsym_loc : ∀ t : ι_T, ∀ u v : V, a_loc t u v = a_loc t v u)
    (hpsd_loc : ∀ t : ι_T, ∀ u : V, 0 ≤ a_loc t u u)
    (h_pg : IsCoercive (pgLodForm a (sumLocalCorrector h_a W_loc a_loc) V_H))
    {α β C_I C_ovl γ_pg : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hCI : 1 ≤ C_I)
    (hCovl : 1 ≤ C_ovl) (hγ_pos : 0 < γ_pg) (hγ_le : γ_pg ≤ Real.sqrt α)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (hbdd : ∀ v : V, a v v ≤ β * ‖v‖ ^ 2)
    (hstab : ∀ (u_H : V_H) (u_f : ι_T → V),
      (∀ t, u_f t ∈ W_loc t) → ‖(u_H : V)‖ ≤ C_I * ‖(u_H : V) - ∑ t : ι_T, u_f t‖)
    (h_ovl : ∀ v : ι_T → V, (∀ t, v t ∈ W_loc t) →
      energyNorm a (∑ t : ι_T, v t) ^ 2 ≤ C_ovl * ∑ t : ι_T, energyNorm a (v t) ^ 2)
    (hpg_is : ∀ w_H : V_H,
      γ_pg * energyNorm a ((w_H : V) - sumLocalCorrector h_a W_loc a_loc (w_H : V)) ≤
        ‖pgLodForm a (sumLocalCorrector h_a W_loc a_loc) V_H w_H‖)
    (W_rb : Submodule ℝ (TwoScaleSpace V_H W_loc))
    (ℓ : StrongDual ℝ V) {u_rb : W_rb}
    (hmin : ∀ v_rb : W_rb,
      ‖twoScaleRhs ℓ V_H W_loc -
          twoScaleBilin a a_loc (C_ovl * (β / α)) V_H W_loc (u_rb : TwoScaleSpace V_H W_loc)‖ ≤
        ‖twoScaleRhs ℓ V_H W_loc -
          twoScaleBilin a a_loc (C_ovl * (β / α)) V_H W_loc (v_rb : TwoScaleSpace V_H W_loc)‖)
    (v_rb : W_rb) :
    let ρ := C_ovl * (β / α)
    let uStar := twoScaleLift h_a h_pg ℓ
    twoScaleANorm h_a W_loc a_loc ρ V_H (uStar - (u_rb : TwoScaleSpace V_H W_loc)) ≤
      Real.sqrt 5 * γ_pg⁻¹ * Real.sqrt β *
        twoScaleANorm h_a W_loc a_loc ρ V_H (uStar - (v_rb : TwoScaleSpace V_H W_loc)) ∧
    twoScaleSnorm h_a W_loc a_loc ρ V_H (uStar - (u_rb : TwoScaleSpace V_H W_loc)) ≤
      Real.sqrt 15 * C_I * Real.sqrt (C_ovl + 1) * Real.sqrt (β / α) * γ_pg⁻¹ * Real.sqrt β *
        twoScaleSnorm h_a W_loc a_loc ρ V_H (uStar - (v_rb : TwoScaleSpace V_H W_loc)) := by
  intro ρ uStar
  have hpost_u := twoScale_aPosteriori h_a hsym V_H W_loc a_loc hsum hsym_loc hpsd_loc h_pg
    hα hαβ hCI hCovl hγ_pos hγ_le hcoer hbdd hstab h_ovl hpg_is ℓ
    (u_rb : TwoScaleSpace V_H W_loc)
  have hpost_v := twoScale_aPosteriori h_a hsym V_H W_loc a_loc hsum hsym_loc hpsd_loc h_pg
    hα hαβ hCI hCovl hγ_pos hγ_le hcoer hbdd hstab h_ovl hpg_is ℓ
    (v_rb : TwoScaleSpace V_H W_loc)
  have hηa_le : twoScaleEnergyErrorIndicator γ_pg (twoScaleBilin a a_loc ρ V_H W_loc)
        (twoScaleRhs ℓ V_H W_loc) (u_rb : TwoScaleSpace V_H W_loc) ≤
      twoScaleEnergyErrorIndicator γ_pg (twoScaleBilin a a_loc ρ V_H W_loc)
        (twoScaleRhs ℓ V_H W_loc) (v_rb : TwoScaleSpace V_H W_loc) := by
    simp only [twoScaleEnergyErrorIndicator_def]
    exact mul_le_mul_of_nonneg_left (hmin v_rb) (by positivity)
  have hη1_le : twoScaleH1ErrorIndicator C_I α γ_pg (twoScaleBilin a a_loc ρ V_H W_loc)
        (twoScaleRhs ℓ V_H W_loc) (u_rb : TwoScaleSpace V_H W_loc) ≤
      twoScaleH1ErrorIndicator C_I α γ_pg (twoScaleBilin a a_loc ρ V_H W_loc)
        (twoScaleRhs ℓ V_H W_loc) (v_rb : TwoScaleSpace V_H W_loc) := by
    simp only [twoScaleH1ErrorIndicator_eq_mul_energyErrorIndicator]
    exact mul_le_mul_of_nonneg_left hηa_le (by positivity)
  exact ⟨hpost_u.1.trans (hηa_le.trans hpost_v.2.1),
    hpost_u.2.2.1.trans (hη1_le.trans hpost_v.2.2.2)⟩

end TwoScaleStability

section NonVacuityWitness

private def witnessStabBilin :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  innerSL ℝ

private theorem witnessStabBilin_coercive : IsCoercive witnessStabBilin :=
  ⟨1, zero_lt_one, fun v ↦ by
    rw [mul_assoc, ← sq]
    change (1 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, v⟫_ℝ
    rw [one_mul, real_inner_self_eq_norm_sq]⟩

private def witnessStabVH : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ℝ ∙ !₂[(1 : ℝ), 0]

private def witnessStabWloc (_ : Unit) : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ℝ ∙ !₂[(0 : ℝ), 1]

private def witnessStabRhs : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  EuclideanSpace.proj (𝕜 := ℝ) 0

/-- **Joint non-vacuity witness** for `TwoScaleStability`:
on `V = EuclideanSpace ℝ (Fin 2)` with orthogonal splitting, all inf-sup, a posteriori, and
residual-minimization hypotheses hold simultaneously on a nontrivial reduced subspace `W_rb ≠ ⊥`. -/
theorem exists_twoScaleStability_witness :
    ∃ (a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (h_a : IsCoercive a)
      (V_H : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (_ : CompleteSpace V_H)
      (W_loc : Unit → Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (_ : ∀ t, CompleteSpace (W_loc t))
      (a_loc : Unit → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (_h_pg : IsCoercive (pgLodForm a (sumLocalCorrector h_a W_loc a_loc) V_H))
      (W_rb : Submodule ℝ (TwoScaleSpace V_H W_loc))
      (_ : CompleteSpace W_rb)
      (ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
      W_rb ≠ ⊥ ∧
      (∃! u_rb : W_rb, ∀ v_rb : W_rb,
        ‖twoScaleRhs ℓ V_H W_loc -
            twoScaleBilin a a_loc 1 V_H W_loc (u_rb : TwoScaleSpace V_H W_loc)‖ ≤
          ‖twoScaleRhs ℓ V_H W_loc -
            twoScaleBilin a a_loc 1 V_H W_loc (v_rb : TwoScaleSpace V_H W_loc)‖) ∧
      (0 < twoScaleEnergyErrorIndicator 1 (twoScaleBilin a a_loc 1 V_H W_loc)
        (twoScaleRhs ℓ V_H W_loc) 0) := by
  let a_loc : Unit → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun _ ↦ witnessStabBilin
  have hcoer : ∀ v : EuclideanSpace ℝ (Fin 2), 1 * ‖v‖ ^ 2 ≤ witnessStabBilin v v := fun v ↦ by
    change 1 * ‖v‖ ^ 2 ≤ ⟪v, v⟫_ℝ
    rw [one_mul, real_inner_self_eq_norm_sq]
  have hbdd : ∀ v : EuclideanSpace ℝ (Fin 2), witnessStabBilin v v ≤ 1 * ‖v‖ ^ 2 := fun v ↦ by
    change ⟪v, v⟫_ℝ ≤ 1 * ‖v‖ ^ 2
    rw [one_mul, real_inner_self_eq_norm_sq]
  have horth : ∀ (wH : witnessStabVH) (wf : Unit → EuclideanSpace ℝ (Fin 2)),
      (∀ t, wf t ∈ witnessStabWloc t) → ⟪(wH : EuclideanSpace ℝ (Fin 2)), wf ()⟫_ℝ = 0 := by
    intro wH wf hwf
    have hw := hwf ()
    have hwH := wH.2
    dsimp only [witnessStabVH] at hwH
    rw [Submodule.mem_span_singleton] at hwH
    rcases hwH with ⟨c, hc⟩
    dsimp only [witnessStabWloc] at hw
    rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨d, hd⟩
    rw [← hc, ← hd, inner_smul_left, inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two]
    simp
  have hQ0 : ∀ w_H : witnessStabVH,
      sumLocalCorrector witnessStabBilin_coercive witnessStabWloc a_loc
        (w_H : EuclideanSpace ℝ (Fin 2)) = 0 := by
    intro w_H
    rw [sumLocalCorrector_apply, Finset.sum_eq_single ()]
    · have hq : localCorrector witnessStabBilin_coercive witnessStabWloc a_loc ()
          (w_H : EuclideanSpace ℝ (Fin 2)) = 0 := by
        refine (eq_localCorrector witnessStabBilin_coercive witnessStabWloc a_loc ()
          fun z hz ↦ ?_).symm
        rw [Submodule.coe_zero, map_zero]
        change 0 = ⟪(w_H : EuclideanSpace ℝ (Fin 2)), z⟫_ℝ
        exact (horth w_H (fun _ ↦ z) (fun _ ↦ hz)).symm
      rw [hq, Submodule.coe_zero]
    · intro b _ hb; exact absurd (Subsingleton.elim b ()) hb
    · intro hmem; exact absurd (Finset.mem_univ ()) hmem
  have h_pg : IsCoercive (pgLodForm witnessStabBilin
      (sumLocalCorrector witnessStabBilin_coercive witnessStabWloc a_loc) witnessStabVH) := by
    refine ⟨1, zero_lt_one, fun w_H ↦ ?_⟩
    rw [pgLodForm_apply, hQ0 w_H, sub_zero, mul_assoc, ← sq, one_mul, ← Submodule.norm_coe w_H]
    change ‖(w_H : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤
      ⟪(w_H : EuclideanSpace ℝ (Fin 2)), (w_H : EuclideanSpace ℝ (Fin 2))⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
  have hstab : ∀ (wH : witnessStabVH) (wf : Unit → EuclideanSpace ℝ (Fin 2)),
      (∀ t, wf t ∈ witnessStabWloc t) →
        ‖(wH : EuclideanSpace ℝ (Fin 2))‖ ≤
          1 * ‖(wH : EuclideanSpace ℝ (Fin 2)) - ∑ t : Unit, wf t‖ := by
    intro wH wf hwf
    rw [one_mul, Finset.univ_unique, Finset.sum_singleton]
    have hsq : ‖(wH : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤
        ‖(wH : EuclideanSpace ℝ (Fin 2)) - wf ()‖ ^ 2 := by
      rw [norm_sub_sq_real, horth wH wf hwf, mul_zero, sub_zero]
      linarith [sq_nonneg ‖wf ()‖]
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hs
  have hovl : ∀ v : Unit → EuclideanSpace ℝ (Fin 2), (∀ t, v t ∈ witnessStabWloc t) →
      energyNorm witnessStabBilin (∑ t : Unit, v t) ^ 2 ≤
        1 * ∑ t : Unit, energyNorm witnessStabBilin (v t) ^ 2 := by
    intro v _
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, le_refl]
  have hpg_is : ∀ w_H : witnessStabVH,
      (1 : ℝ) * energyNorm witnessStabBilin
          ((w_H : EuclideanSpace ℝ (Fin 2)) -
            sumLocalCorrector witnessStabBilin_coercive witnessStabWloc a_loc
              (w_H : EuclideanSpace ℝ (Fin 2))) ≤
        ‖pgLodForm witnessStabBilin
            (sumLocalCorrector witnessStabBilin_coercive witnessStabWloc a_loc)
            witnessStabVH w_H‖ := by
    intro w_H
    rw [hQ0 w_H, sub_zero, one_mul]
    have he : energyNorm witnessStabBilin (w_H : EuclideanSpace ℝ (Fin 2)) = ‖w_H‖ := by
      rw [energyNorm_def, ← Submodule.norm_coe w_H]
      change Real.sqrt ⟪(w_H : EuclideanSpace ℝ (Fin 2)), (w_H : EuclideanSpace ℝ (Fin 2))⟫_ℝ =
        ‖(w_H : EuclideanSpace ℝ (Fin 2))‖
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [he]
    by_cases hw0 : ‖w_H‖ = 0
    · rw [hw0]; exact norm_nonneg _
    · have hw_pos : 0 < ‖w_H‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
      have hge := (pgLodForm witnessStabBilin
          (sumLocalCorrector witnessStabBilin_coercive witnessStabWloc a_loc)
          witnessStabVH w_H).le_opNorm w_H
      have hval : pgLodForm witnessStabBilin
          (sumLocalCorrector witnessStabBilin_coercive witnessStabWloc a_loc)
          witnessStabVH w_H w_H = ‖w_H‖ ^ 2 := by
        rw [pgLodForm_apply, hQ0 w_H, sub_zero, ← Submodule.norm_coe w_H]
        change ⟪(w_H : EuclideanSpace ℝ (Fin 2)), (w_H : EuclideanSpace ℝ (Fin 2))⟫_ℝ = _
        rw [real_inner_self_eq_norm_sq]
      rw [hval, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hge
      have hmul : ‖w_H‖ * ‖w_H‖ ≤
          ‖pgLodForm witnessStabBilin
            (sumLocalCorrector witnessStabBilin_coercive witnessStabWloc a_loc)
            witnessStabVH w_H‖ * ‖w_H‖ := by
        linarith [sq ‖w_H‖]
      exact le_of_mul_le_mul_right hmul hw_pos
  let uH : witnessStabVH := ⟨!₂[(1 : ℝ), 0], Submodule.subset_span (Set.mem_singleton _)⟩
  let gen : TwoScaleSpace witnessStabVH witnessStabWloc :=
    twoScaleInl witnessStabVH witnessStabWloc uH
  let W_rb : Submodule ℝ (TwoScaleSpace witnessStabVH witnessStabWloc) := ℝ ∙ gen
  have hgen_ne : gen ≠ 0 := by
    intro h0
    have h0' := congrArg (twoScaleCoarse witnessStabVH witnessStabWloc) h0
    rw [twoScaleCoarse_twoScaleInl, map_zero] at h0'
    have hx := congrArg (fun z : witnessStabVH ↦ (z : EuclideanSpace ℝ (Fin 2)) 0) h0'
    simp [uH] at hx
  have hW_ne : W_rb ≠ ⊥ := by
    intro hbot
    have hmem : gen ∈ W_rb := Submodule.subset_span (Set.mem_singleton _)
    rw [hbot, Submodule.mem_bot] at hmem
    exact hgen_ne hmem
  have hmin := existsUnique_twoScaleResidualMin witnessStabBilin_coercive
    (fun x y ↦ by change ⟪x, y⟫_ℝ = ⟪y, x⟫_ℝ; exact real_inner_comm y x)
    witnessStabVH witnessStabWloc a_loc (fun u v ↦ by simp [a_loc])
    (fun _ u v ↦ by change ⟪u, v⟫_ℝ = ⟪v, u⟫_ℝ; exact real_inner_comm v u)
    (fun _ u ↦ by change 0 ≤ ⟪u, u⟫_ℝ; exact real_inner_self_nonneg)
    zero_lt_one (le_refl 1) (le_refl 1) (le_refl 1) zero_lt_one
    (by norm_num) hcoer hbdd hstab hovl hpg_is W_rb witnessStabRhs
  simp only [div_self one_ne_zero, mul_one] at hmin
  have hηpos : 0 < twoScaleEnergyErrorIndicator 1
      (twoScaleBilin witnessStabBilin a_loc 1 witnessStabVH witnessStabWloc)
      (twoScaleRhs witnessStabRhs witnessStabVH witnessStabWloc) 0 := by
    rw [twoScaleEnergyErrorIndicator_def, map_zero, sub_zero, inv_one, mul_one]
    have hFne : twoScaleRhs witnessStabRhs witnessStabVH witnessStabWloc ≠ 0 := by
      intro h0
      have hval := congrArg (fun φ : StrongDual ℝ (TwoScaleSpace witnessStabVH witnessStabWloc) ↦
        φ gen) h0
      rw [twoScaleRhs_apply, zero_apply] at hval
      simp [gen, twoScaleInl_def, witnessStabRhs, uH] at hval
    exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (norm_pos_iff.mpr hFne)
  exact ⟨witnessStabBilin, witnessStabBilin_coercive, witnessStabVH, inferInstance,
    witnessStabWloc, fun _ ↦ inferInstance, a_loc, h_pg, W_rb, inferInstance, witnessStabRhs,
    hW_ne, hmin, hηpos⟩

end NonVacuityWitness

end FiniteElement

end

end
