/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.TrotterSpace

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.BCH.FirstOrder
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse

/-!
# Exponential Map and Adjoint Representation on `OneParamSubgroup`

Given a locally compact Hausdorff topological group `G` equipped with a `GleasonLength` `L`, this
module constructs the exponential map `exp : OneParamSubgroup L → G`, proves its continuity and
quadratic Baker–Campbell–Hausdorff estimate, constructs the adjoint representation
`Ad : G → (𝔤 →L[ℝ] 𝔤)` and its infinitesimal generator `ad : 𝔤 →L[ℝ] (𝔤 →L[ℝ] 𝔤)`, and verifies
the equivariance identities `g * exp X * g⁻¹ = exp (Ad g X)` and
`Ad (exp Z) = NormedSpace.exp (ad Z)`.

## Main Results

- `TopologicalGroup.OneParamSubgroup.exp`: exponential map `X ↦ X 1`.
- `TopologicalGroup.OneParamSubgroup.continuous_exp`: continuity of `exp`.
- `TopologicalGroup.OneParamSubgroup.Ad`: continuous adjoint representation `G → (𝔤 →L[ℝ] 𝔤)`.
- `TopologicalGroup.OneParamSubgroup.ad`: continuous linear infinitesimal adjoint
  `𝔤 →L[ℝ] (𝔤 →L[ℝ] 𝔤)` satisfying `Ad (exp Z) = NormedSpace.exp (ad Z)`.
-/

@[expose] public section

open Filter Set TopologicalSpace Topology
open scoped Pointwise Topology

namespace TopologicalGroup

namespace OneParamSubgroup

section ExpAndBCH

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] {L : GleasonLength G}

/-- Exponential map `X ↦ X 1` from the Lie algebra `OneParamSubgroup L` to `G`. -/
def exp (X : OneParamSubgroup L) : G := X 1

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
@[simp]
theorem exp_def (X : OneParamSubgroup L) : exp X = X 1 := rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
@[simp]
theorem exp_zero : exp (0 : OneParamSubgroup L) = 1 := rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem exp_smul (t : ℝ) (X : OneParamSubgroup L) : exp (t • X) = X t := by
  simp [exp]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem exp_add_smul (s t : ℝ) (X : OneParamSubgroup L) :
    exp ((s + t) • X) = exp (s • X) * exp (t • X) := by
  simp [exp, X.map_add]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem len_exp_le (X : OneParamSubgroup L) : L.len (exp X) ≤ ‖X‖ := by
  simpa [exp] using X.len_apply_le 1

/-- Scale-free quadratic Baker–Campbell–Hausdorff estimate at `t = 1` for small `‖A‖ + ‖B‖`. -/
theorem len_exp_mul_exp_mul_inv_exp_add_le {A B : OneParamSubgroup L}
    (hAB : ‖A‖ + ‖B‖ ≤ L.bchRadius / 2) :
    L.len (exp A * exp B * (exp (A + B))⁻¹) ≤ L.bchConst * ‖A‖ * ‖B‖ := by
  set s : ℝ := L.bchRadius / 2
  have hs_pos : 0 < s := half_pos L.bchRadius_pos
  set A' : OneParamSubgroup L := (1 / s) • A
  set B' : OneParamSubgroup L := (1 / s) • B
  have hA'_norm : ‖A'‖ = ‖A‖ / s := by
    rw [norm_smul', abs_of_pos (one_div_pos.mpr hs_pos)]; ring
  have hB'_norm : ‖B'‖ = ‖B‖ / s := by
    rw [norm_smul', abs_of_pos (one_div_pos.mpr hs_pos)]; ring
  have hs_rad : |s| ≤ trotterRadius A' B' := by
    rw [abs_of_pos hs_pos, trotterRadius_def, hA'_norm, hB'_norm]
    have hden_pos : 0 < ‖A‖ / s + ‖B‖ / s + 1 := by
      have h1 : 0 ≤ ‖A‖ / s := div_nonneg A.norm_nonneg' hs_pos.le
      have h2 : 0 ≤ ‖B‖ / s := div_nonneg B.norm_nonneg' hs_pos.le
      linarith
    rw [le_div_iff₀ hden_pos]
    have hmul : s * (‖A‖ / s + ‖B‖ / s + 1) = ‖A‖ + ‖B‖ + s := by
      field_simp [hs_pos.ne']
    rw [hmul]
    linarith [show s = L.bchRadius / 2 from rfl]
  have hbch := len_mul_mul_inv_add_le A' B' hs_rad
  have hA's : A' s = exp A := by
    simp [A', exp, inv_mul_cancel₀ hs_pos.ne']
  have hB's : B' s = exp B := by
    simp [B', exp, inv_mul_cancel₀ hs_pos.ne']
  have hAB's : (A' + B') s = exp (A + B) := by
    have hsmul : A' + B' = (1 / s) • (A + B) := (smul_add (1 / s) A B).symm
    rw [hsmul, smul_apply]
    simp [exp, inv_mul_cancel₀ hs_pos.ne']
  rw [hA's, hB's, hAB's, abs_of_pos hs_pos, hA'_norm, hB'_norm] at hbch
  have hrhs : L.bchConst * s ^ 2 * (‖A‖ / s) * (‖B‖ / s) = L.bchConst * ‖A‖ * ‖B‖ := by
    field_simp [hs_pos.ne']
  linarith

private theorem continuousAt_exp_of_norm_le {Y₀ : OneParamSubgroup L}
    (hY₀ : ‖Y₀‖ ≤ L.r₀ / 4) : ContinuousAt (exp (L := L)) Y₀ := by
  rw [ContinuousAt, L.tendsto_iff, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt ((L.r₀ / 2 + 1) / L.bchRadius)
  set M : ℕ := max m 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hM_gt : (L.r₀ / 2 + 1) / L.bchRadius < (M : ℝ) :=
    lt_of_lt_of_le hm (by exact_mod_cast le_max_left m 1)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
  set C : ℝ := L.conjConst * (1 + L.bchConst * (L.r₀ / 4))
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ L.bchConst * (L.r₀ / 4) := mul_nonneg L.bchConst_nonneg (by linarith [L.hr₀_pos])
    exact mul_pos L.conjConst_pos (by linarith)
  set δ : ℝ := min (L.r₀ / 4) (min (ε / C) (L.r₀ / (1 + L.bchConst * (L.r₀ / 4))))
  have hδ_pos : 0 < δ := by
    have h1 : 0 < 1 + L.bchConst * (L.r₀ / 4) := by
      have h0 : 0 ≤ L.r₀ / 4 := by linarith [L.hr₀_pos]
      have := mul_nonneg L.bchConst_nonneg h0
      linarith
    exact lt_min (by linarith [L.hr₀_pos]) (lt_min (div_pos hε hC_pos) (div_pos L.hr₀_pos h1))
  filter_upwards [Metric.ball_mem_nhds Y₀ hδ_pos] with Y hY
  rw [Metric.mem_ball, dist_eq_norm] at hY
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (L.len_nonneg _)]
  set D : OneParamSubgroup L := Y - Y₀
  have hD_lt : ‖D‖ < δ := hY
  have hD_le : ‖D‖ ≤ L.r₀ / 4 := le_trans hD_lt.le (min_le_left _ _)
  have hY_eq : D + Y₀ = Y := sub_add_cancel Y Y₀
  have hY_norm : ‖Y‖ ≤ L.r₀ / 2 := by
    calc ‖Y‖ = ‖D + Y₀‖ := by rw [hY_eq]
      _ ≤ ‖D‖ + ‖Y₀‖ := norm_add_le D Y₀
      _ ≤ L.r₀ / 4 + L.r₀ / 4 := add_le_add hD_le hY₀
      _ = L.r₀ / 2 := by ring
  set t : ℝ := 1 / (M : ℝ)
  have ht_pos : 0 < t := one_div_pos.mpr hMR
  have ht_le1 : t ≤ 1 := div_le_one_of_le₀ hM1 hMR.le
  have ht_rad : |t| ≤ trotterRadius D Y₀ := by
    rw [abs_of_pos ht_pos, trotterRadius_def]
    have hden_pos : 0 < ‖D‖ + ‖Y₀‖ + 1 := by linarith [D.norm_nonneg', Y₀.norm_nonneg']
    rw [div_le_div_iff₀ hMR hden_pos]
    have hmul := (div_lt_iff₀ L.bchRadius_pos).mp hM_gt
    have hsum : ‖D‖ + ‖Y₀‖ + 1 ≤ L.r₀ / 2 + 1 := by linarith
    linarith
  have hbch := len_mul_mul_inv_add_le D Y₀ ht_rad
  rw [abs_of_pos ht_pos, hY_eq] at hbch
  have hstep : L.len (Y t * (Y₀ t)⁻¹) ≤ t * ‖D‖ + L.bchConst * t ^ 2 * ‖D‖ * ‖Y₀‖ := by
    have hrew : Y t * (Y₀ t)⁻¹ = (D t * Y₀ t * (Y t)⁻¹)⁻¹ * D t := by group
    rw [hrew]
    calc L.len ((D t * Y₀ t * (Y t)⁻¹)⁻¹ * D t)
        ≤ L.len (D t * Y₀ t * (Y t)⁻¹)⁻¹ + L.len (D t) := L.len_mul_le _ _
      _ = L.len (D t * Y₀ t * (Y t)⁻¹) + L.len (D t) := by rw [L.len_inv]
      _ ≤ L.bchConst * t ^ 2 * ‖D‖ * ‖Y₀‖ + |t| * ‖D‖ :=
          add_le_add hbch (D.len_apply_le t)
      _ = t * ‖D‖ + L.bchConst * t ^ 2 * ‖D‖ * ‖Y₀‖ := by rw [abs_of_pos ht_pos]; ring
  have hM_step : (M : ℝ) * L.len (Y t * (Y₀ t)⁻¹) ≤ (1 + L.bchConst * (L.r₀ / 4)) * ‖D‖ := by
    have hMt : (M : ℝ) * t = 1 := mul_one_div_cancel hMR.ne'
    have hMt2 : (M : ℝ) * t ^ 2 = t := by
      simp only [t]; field_simp [hMR.ne']
    have h1 := mul_le_mul_of_nonneg_left hstep hMR.le
    have hrew : (M : ℝ) * (t * ‖D‖ + L.bchConst * t ^ 2 * ‖D‖ * ‖Y₀‖) =
        ((M : ℝ) * t) * ‖D‖ + L.bchConst * ((M : ℝ) * t ^ 2) * ‖D‖ * ‖Y₀‖ := by ring
    rw [hrew, hMt, hMt2, one_mul] at h1
    have h2 : L.bchConst * t * ‖D‖ * ‖Y₀‖ ≤ L.bchConst * (L.r₀ / 4) * ‖D‖ := by
      have htY : t * ‖Y₀‖ ≤ L.r₀ / 4 := by
        calc t * ‖Y₀‖ ≤ 1 * (L.r₀ / 4) := mul_le_mul ht_le1 hY₀ Y₀.norm_nonneg' zero_le_one
          _ = L.r₀ / 4 := one_mul _
      have h3 := mul_le_mul_of_nonneg_left htY (mul_nonneg L.bchConst_nonneg D.norm_nonneg')
      linarith
    linarith
  have hv : (M : ℝ) * L.len (Y t) ≤ L.r₀ := by
    calc (M : ℝ) * L.len (Y t)
        ≤ (M : ℝ) * (|t| * ‖Y‖) := mul_le_mul_of_nonneg_left (Y.len_apply_le t) hMR.le
      _ = ‖Y‖ := by rw [abs_of_pos ht_pos]; simp only [t]; field_simp [hMR.ne']
      _ ≤ L.r₀ / 2 := hY_norm
      _ ≤ L.r₀ := half_le_self L.hr₀_pos.le
  have hvu : L.len (Y t * (Y₀ t)⁻¹) ≤ L.r₀ := by
    have hle1 : L.len (Y t * (Y₀ t)⁻¹) ≤ (M : ℝ) * L.len (Y t * (Y₀ t)⁻¹) :=
      le_mul_of_one_le_left (L.len_nonneg _) hM1
    have hden_pos : 0 < 1 + L.bchConst * (L.r₀ / 4) := by
      have h0 : 0 ≤ L.r₀ / 4 := by linarith [L.hr₀_pos]
      have := mul_nonneg L.bchConst_nonneg h0
      linarith
    have hD_r₀ : ‖D‖ ≤ L.r₀ / (1 + L.bchConst * (L.r₀ / 4)) :=
      le_trans hD_lt.le (le_trans (min_le_right _ _) (min_le_right _ _))
    calc L.len (Y t * (Y₀ t)⁻¹)
        ≤ (1 + L.bchConst * (L.r₀ / 4)) * ‖D‖ := hle1.trans hM_step
      _ ≤ (1 + L.bchConst * (L.r₀ / 4)) * (L.r₀ / (1 + L.bchConst * (L.r₀ / 4))) :=
          mul_le_mul_of_nonneg_left hD_r₀ hden_pos.le
      _ = L.r₀ := mul_div_cancel₀ _ hden_pos.ne'
  have hpow := L.len_pow_mul_inv_pow_le (v := Y t) (u := Y₀ t) (n := M) hv hvu
  have hY1 : Y t ^ M = exp Y := by
    rw [← Y.map_nsmul]; simp only [t, exp, mul_one_div_cancel hMR.ne']
  have hY₀1 : Y₀ t ^ M = exp Y₀ := by
    rw [← Y₀.map_nsmul]; simp only [t, exp, mul_one_div_cancel hMR.ne']
  rw [hY1, hY₀1] at hpow
  have hD_eps : ‖D‖ < ε / C := lt_of_lt_of_le hD_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  calc L.len (exp Y * (exp Y₀)⁻¹)
      ≤ L.conjConst * (M : ℝ) * L.len (Y t * (Y₀ t)⁻¹) := hpow
    _ = L.conjConst * ((M : ℝ) * L.len (Y t * (Y₀ t)⁻¹)) := by ring
    _ ≤ L.conjConst * ((1 + L.bchConst * (L.r₀ / 4)) * ‖D‖) :=
        mul_le_mul_of_nonneg_left hM_step L.conjConst_pos.le
    _ = C * ‖D‖ := by simp only [C]; ring
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hD_eps hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Continuity of the exponential map `exp : OneParamSubgroup L → G`. -/
theorem continuous_exp : Continuous (exp (L := L)) := by
  rw [continuous_iff_continuousAt]
  intro X₀
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * ‖X₀‖ / L.r₀)
  set K : ℕ := max k 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hK_gt : 4 * ‖X₀‖ / L.r₀ < (K : ℝ) :=
    lt_of_lt_of_le hk (by exact_mod_cast le_max_left k 1)
  have hscaled : ‖(1 / (K : ℝ)) • X₀‖ ≤ L.r₀ / 4 := by
    rw [norm_smul', abs_of_pos (one_div_pos.mpr hKR)]
    have hmul := (div_lt_iff₀ L.hr₀_pos).mp hK_gt
    rw [one_div_mul_eq_div, div_le_iff₀ hKR]
    linarith
  have hcont_at : ContinuousAt (exp (L := L)) ((1 / (K : ℝ)) • X₀) :=
    continuousAt_exp_of_norm_le hscaled
  have hsmul_cont : ContinuousAt (fun X : OneParamSubgroup L ↦ (1 / (K : ℝ)) • X) X₀ :=
    (continuous_const_smul (1 / (K : ℝ))).continuousAt
  have hcomp : ContinuousAt (fun X : OneParamSubgroup L ↦ (exp ((1 / (K : ℝ)) • X)) ^ K) X₀ :=
    ((continuous_pow K).continuousAt).comp
      (hcont_at.comp (f := fun X : OneParamSubgroup L ↦ (1 / (K : ℝ)) • X) hsmul_cont)
  refine hcomp.congr (Filter.Eventually.of_forall fun X ↦ ?_)
  dsimp only
  rw [exp_smul, ← X.map_nsmul, mul_one_div_cancel hKR.ne', exp_def]

end ExpAndBCH

section AdjointAction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] {L : GleasonLength G}

/-- Pointwise conjugation action of `g : G` on a one-parameter subgroup `X`. -/
def adAct (g : G) (X : OneParamSubgroup L) : OneParamSubgroup L where
  toFun t := g * X t * g⁻¹
  map_add' s t := by rw [X.map_add]; group
  continuous_toFun := (continuous_const.mul X.continuous_toFun).mul continuous_const

omit [LocallyCompactSpace G] [T2Space G] in
@[simp]
theorem adAct_apply (g : G) (X : OneParamSubgroup L) (t : ℝ) :
    adAct g X t = g * X t * g⁻¹ := rfl

omit [LocallyCompactSpace G] [T2Space G] in
theorem adAct_one (X : OneParamSubgroup L) : adAct (1 : G) X = X := by
  ext t; simp [adAct]

omit [LocallyCompactSpace G] [T2Space G] in
theorem adAct_mul (g h : G) (X : OneParamSubgroup L) :
    adAct (g * h) X = adAct g (adAct h X) := by
  ext t; simp [adAct, mul_assoc]

omit [LocallyCompactSpace G] [T2Space G] in
theorem adAct_smul (g : G) (a : ℝ) (X : OneParamSubgroup L) :
    adAct g (a • X) = a • adAct g X := by
  ext t; simp [adAct]

theorem adAct_add (g : G) (X Y : OneParamSubgroup L) :
    adAct g (X + Y) = adAct g X + adAct g Y := by
  set T : ℝ := min (trotterRadius X Y) (trotterRadius (adAct g X) (adAct g Y))
  have hT_pos : 0 < T := lt_min (trotterRadius_pos X Y) (trotterRadius_pos _ _)
  have hsmall : ∀ t : ℝ, |t| ≤ T → adAct g (X + Y) t = (adAct g X + adAct g Y) t := fun t ht ↦ by
    have h1 := tendsto_trotter_add X Y (ht.trans (min_le_left _ _))
    have h2 := tendsto_trotter_add (adAct g X) (adAct g Y) (ht.trans (min_le_right _ _))
    have hconj : Tendsto (fun n : ℕ ↦ g * (X (t / (n : ℝ)) * Y (t / (n : ℝ))) ^ n * g⁻¹) atTop
        (𝓝 (g * (X + Y) t * g⁻¹)) :=
      ((tendsto_const_nhds.mul h1).mul tendsto_const_nhds)
    have heq : (fun n : ℕ ↦ g * (X (t / (n : ℝ)) * Y (t / (n : ℝ))) ^ n * g⁻¹) =
        fun n : ℕ ↦ (adAct g X (t / (n : ℝ)) * adAct g Y (t / (n : ℝ))) ^ n := by
      ext n
      simp only [adAct_apply]
      have hpow : ∀ k : ℕ, (g * X (t / (n : ℝ)) * g⁻¹ * (g * Y (t / (n : ℝ)) * g⁻¹)) ^ k =
          g * (X (t / (n : ℝ)) * Y (t / (n : ℝ))) ^ k * g⁻¹ := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ, ih]; group
      exact (hpow n).symm
    rw [heq] at hconj
    exact tendsto_nhds_unique hconj h2
  ext t
  obtain ⟨k, hk⟩ := exists_nat_gt (|t| / T)
  set M : ℕ := max k 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have htM : |t / (M : ℝ)| ≤ T := by
    rw [abs_div, abs_of_pos hMR, div_le_iff₀ hMR]
    have hM_gt : |t| / T < (M : ℝ) := lt_of_lt_of_le hk (by exact_mod_cast le_max_left k 1)
    have := (div_lt_iff₀ hT_pos).mp hM_gt
    linarith
  have hbase := hsmall (t / (M : ℝ)) htM
  calc adAct g (X + Y) t
      = adAct g (X + Y) ((M : ℝ) * (t / (M : ℝ))) := by rw [mul_div_cancel₀ _ hMR.ne']
    _ = (adAct g (X + Y) (t / (M : ℝ))) ^ M := (adAct g (X + Y)).map_nsmul M _
    _ = ((adAct g X + adAct g Y) (t / (M : ℝ))) ^ M := by rw [hbase]
    _ = (adAct g X + adAct g Y) ((M : ℝ) * (t / (M : ℝ))) :=
        ((adAct g X + adAct g Y).map_nsmul M _).symm
    _ = (adAct g X + adAct g Y) t := by rw [mul_div_cancel₀ _ hMR.ne']

/-- Linear adjoint map on `OneParamSubgroup L` induced by conjugation by `g : G`. -/
noncomputable def adLinearMap (g : G) : OneParamSubgroup L →ₗ[ℝ] OneParamSubgroup L where
  toFun := adAct g
  map_add' := adAct_add g
  map_smul' a X := by simpa using adAct_smul g a X

/-- Continuous linear adjoint representation `Ad : G → (𝔤 →L[ℝ] 𝔤)`. -/
noncomputable def Ad (g : G) : OneParamSubgroup L →L[ℝ] OneParamSubgroup L :=
  (adLinearMap (L := L) g).toContinuousLinearMap

@[simp]
theorem Ad_apply (g : G) (X : OneParamSubgroup L) (t : ℝ) :
    Ad g X t = g * X t * g⁻¹ := rfl

@[simp]
theorem Ad_one : Ad (L := L) 1 = 1 := by
  ext X t; simp

theorem Ad_mul (g h : G) : Ad (L := L) (g * h) = Ad g * Ad h := by
  ext X t; simp [mul_assoc]

theorem conj_exp (g : G) (X : OneParamSubgroup L) :
    g * exp X * g⁻¹ = exp (Ad g X) := rfl

/-- Conjugation amplification bound on `Ad g` for `L.len g ≤ L.r₀`. -/
theorem norm_Ad_apply_le {g : G} (hg : L.len g ≤ L.r₀) (X : OneParamSubgroup L) :
    ‖Ad g X‖ ≤ L.conjConst * ‖X‖ := by
  refine norm_le_iff.mpr fun t ht ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (t * ‖X‖ / L.r₀)
  set n : ℕ := max k 1
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_gt : t * ‖X‖ / L.r₀ < (n : ℝ) := lt_of_lt_of_le hk (by exact_mod_cast le_max_left k 1)
  have hXtn_le : L.len (X (t / (n : ℝ))) ≤ (t / (n : ℝ)) * ‖X‖ := by
    simpa [abs_of_pos (div_pos ht hnR)] using X.len_apply_le (t / (n : ℝ))
  have hXtn_r₀ : L.len (X (t / (n : ℝ))) ≤ L.r₀ := by
    have hmul := (div_lt_iff₀ L.hr₀_pos).mp hn_gt
    have hdiv : (t / (n : ℝ)) * ‖X‖ ≤ L.r₀ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hnR]; linarith
    exact hXtn_le.trans hdiv
  have hconj := L.len_conj_le hg hXtn_r₀
  have hpow_eq : (Ad g X) t = (g * X (t / (n : ℝ)) * g⁻¹) ^ n := by
    have h1 : (Ad g X) t = (Ad g X) ((n : ℝ) * (t / (n : ℝ))) := by
      rw [mul_div_cancel₀ _ hnR.ne']
    rw [h1, (Ad g X).map_nsmul n]
    rfl
  rw [hpow_eq]
  calc L.len ((g * X (t / (n : ℝ)) * g⁻¹) ^ n)
      ≤ (n : ℝ) * L.len (g * X (t / (n : ℝ)) * g⁻¹) := L.len_pow_le _ n
    _ ≤ (n : ℝ) * (L.conjConst * L.len (X (t / (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left hconj hnR.le
    _ ≤ (n : ℝ) * (L.conjConst * ((t / (n : ℝ)) * ‖X‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXtn_le L.conjConst_pos.le) hnR.le
    _ = t * (L.conjConst * ‖X‖) := by field_simp [hnR.ne']

/-- Direct operator-norm Lipschitz bound for `Ad g - 1` near the identity. -/
theorem norm_Ad_sub_one_le {g : G} (hg : L.len g ≤ L.r₀) :
    ‖Ad (L := L) g - 1‖ ≤ (L.C₀ / biLipConst L) * L.len g := by
  have hbi_pos : 0 < biLipConst L := biLipConst_pos L
  have hcoeff_nn : 0 ≤ (L.C₀ / biLipConst L) * L.len g :=
    mul_nonneg (div_nonneg L.hC₀_nonneg hbi_pos.le) (L.len_nonneg g)
  refine ContinuousLinearMap.opNorm_le_bound _ hcoeff_nn fun X ↦ ?_
  change ‖Ad g X - X‖ ≤ (L.C₀ / biLipConst L) * L.len g * ‖X‖
  set Y : OneParamSubgroup L := Ad g X - X
  suffices hmain : biLipConst L * ‖Y‖ ≤ L.C₀ * L.len g * ‖X‖ by
    rw [show (L.C₀ / biLipConst L) * L.len g * ‖X‖ = (L.C₀ * L.len g * ‖X‖) / biLipConst L by ring]
    rw [le_div_iff₀' hbi_pos]
    exact hmain
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set R_den : ℝ := 2 * ‖Y‖ / L.r₀ + ‖X‖ / L.r₀ +
      L.bchConst * L.conjConst * ‖X‖ ^ 2 / ε + 1 / trotterRadius (Ad g X) (-X) + 1
  have hr₀_pos : 0 < L.r₀ := L.hr₀_pos
  have hR_pos : 0 < R_den := by
    have h1 : 0 ≤ 2 * ‖Y‖ / L.r₀ := by positivity
    have h2 : 0 ≤ ‖X‖ / L.r₀ := by positivity
    have h3 : 0 ≤ L.bchConst * L.conjConst * ‖X‖ ^ 2 / ε :=
      div_nonneg (mul_nonneg (mul_nonneg L.bchConst_nonneg L.conjConst_pos.le) (sq_nonneg _)) hε.le
    have h4 : 0 < 1 / trotterRadius (Ad g X) (-X) := one_div_pos.mpr (trotterRadius_pos _ _)
    linarith
  set t : ℝ := 1 / R_den
  have ht_pos : 0 < t := one_div_pos.mpr hR_pos
  have htY : ‖t • Y‖ ≤ L.r₀ / 2 := by
    rw [norm_smul', abs_of_pos ht_pos]
    have h1 : 2 * ‖Y‖ / L.r₀ ≤ R_den := by
      have h2 : 0 ≤ ‖X‖ / L.r₀ := by positivity
      have h3 : 0 ≤ L.bchConst * L.conjConst * ‖X‖ ^ 2 / ε :=
        div_nonneg (mul_nonneg (mul_nonneg L.bchConst_nonneg L.conjConst_pos.le) (sq_nonneg _))
          hε.le
      have h4 : 0 < 1 / trotterRadius (Ad g X) (-X) := one_div_pos.mpr (trotterRadius_pos _ _)
      linarith
    rw [one_div_mul_eq_div, div_le_iff₀ hR_pos]
    have h2 := (div_le_iff₀ L.hr₀_pos).mp h1
    linarith
  have htX : t * ‖X‖ ≤ L.r₀ := by
    have h2 : ‖X‖ / L.r₀ ≤ R_den := by
      have h1 : 0 ≤ 2 * ‖Y‖ / L.r₀ := by positivity
      have h3 : 0 ≤ L.bchConst * L.conjConst * ‖X‖ ^ 2 / ε :=
        div_nonneg (mul_nonneg (mul_nonneg L.bchConst_nonneg L.conjConst_pos.le) (sq_nonneg _))
          hε.le
      have h4 : 0 < 1 / trotterRadius (Ad g X) (-X) := one_div_pos.mpr (trotterRadius_pos _ _)
      linarith
    rw [show t * ‖X‖ = ‖X‖ / R_den by simp only [t]; ring, div_le_iff₀ hR_pos]
    have := (div_le_iff₀ L.hr₀_pos).mp h2
    linarith
  have ht_rad : |t| ≤ trotterRadius (Ad g X) (-X) := by
    rw [abs_of_pos ht_pos]
    have h4 : 1 / trotterRadius (Ad g X) (-X) ≤ R_den := by
      have h1 : 0 ≤ 2 * ‖Y‖ / L.r₀ := by positivity
      have h2 : 0 ≤ ‖X‖ / L.r₀ := by positivity
      have h3 : 0 ≤ L.bchConst * L.conjConst * ‖X‖ ^ 2 / ε :=
        div_nonneg (mul_nonneg (mul_nonneg L.bchConst_nonneg L.conjConst_pos.le) (sq_nonneg _))
          hε.le
      linarith
    rw [one_div_le hR_pos (trotterRadius_pos _ _)]
    exact h4
  have ht_eps : L.bchConst * L.conjConst * ‖X‖ ^ 2 * t ≤ ε := by
    have h3 : L.bchConst * L.conjConst * ‖X‖ ^ 2 / ε ≤ R_den := by
      have h1 : 0 ≤ 2 * ‖Y‖ / L.r₀ := by positivity
      have h2 : 0 ≤ ‖X‖ / L.r₀ := by positivity
      have h4 : 0 < 1 / trotterRadius (Ad g X) (-X) := one_div_pos.mpr (trotterRadius_pos _ _)
      linarith
    rw [show L.bchConst * L.conjConst * ‖X‖ ^ 2 * t =
        (L.bchConst * L.conjConst * ‖X‖ ^ 2) / R_den by simp only [t]; ring,
      div_le_iff₀ hR_pos]
    have := (div_le_iff₀ hε).mp h3
    linarith
  have hbi := biLipschitz_lower htY
  rw [norm_smul', abs_of_pos ht_pos, smul_apply, mul_one] at hbi
  have hbch := len_mul_mul_inv_add_le (Ad g X) (-X) ht_rad
  rw [abs_of_pos ht_pos, norm_neg', neg_apply, X.map_neg] at hbch
  have hY_eq : (Ad g X + -X) t = Y t := rfl
  rw [hY_eq] at hbch
  have hXt_le : L.len (X t) ≤ t * ‖X‖ := by simpa [abs_of_pos ht_pos] using X.len_apply_le t
  have hcomm := L.commutator_le g (X t) hg (hXt_le.trans htX)
  have htri : L.len (Y t) ≤
      L.len (g * X t * g⁻¹ * (X t)⁻¹) + L.len ((Ad g X) t * (X t)⁻¹ * (Y t)⁻¹) := by
    have hsplit : Y t =
        ((Ad g X) t * (X t)⁻¹ * (Y t)⁻¹)⁻¹ * ((Ad g X) t * (X t)⁻¹) := by group
    calc L.len (Y t)
        = L.len (((Ad g X) t * (X t)⁻¹ * (Y t)⁻¹)⁻¹ * ((Ad g X) t * (X t)⁻¹)) :=
          congrArg L.len hsplit
      _ ≤ L.len ((Ad g X) t * (X t)⁻¹ * (Y t)⁻¹)⁻¹ + L.len ((Ad g X) t * (X t)⁻¹) :=
          L.len_mul_le _ _
      _ = L.len (g * X t * g⁻¹ * (X t)⁻¹) + L.len ((Ad g X) t * (X t)⁻¹ * (Y t)⁻¹) := by
          rw [L.len_inv, Ad_apply, add_comm]
  have hAd_norm : ‖Ad g X‖ ≤ L.conjConst * ‖X‖ := norm_Ad_apply_le hg X
  have hbch_bound : L.bchConst * t ^ 2 * ‖Ad g X‖ * ‖X‖ ≤
      t * (L.bchConst * L.conjConst * ‖X‖ ^ 2 * t) := by
    have h1 := mul_le_mul_of_nonneg_left hAd_norm (mul_nonneg L.bchConst_nonneg (sq_nonneg t))
    have h2 := mul_le_mul_of_nonneg_right h1 X.norm_nonneg'
    linarith
  have hcomm_bound : L.C₀ * L.len g * L.len (X t) ≤ t * (L.C₀ * L.len g * ‖X‖) := by
    have h1 := mul_le_mul_of_nonneg_left hXt_le (mul_nonneg L.hC₀_nonneg (L.len_nonneg g))
    linarith
  have htotal : t * (biLipConst L * ‖Y‖) ≤ t * (L.C₀ * L.len g * ‖X‖ + ε) := by
    have h1 : t * (biLipConst L * ‖Y‖) ≤ L.len (Y t) := by linarith
    have h2 : t * (L.bchConst * L.conjConst * ‖X‖ ^ 2 * t) ≤ t * ε :=
      mul_le_mul_of_nonneg_left ht_eps ht_pos.le
    linarith
  exact le_of_mul_le_mul_left htotal ht_pos

/-- Continuity of the adjoint representation `Ad : G → (𝔤 →L[ℝ] 𝔤)`. -/
theorem continuous_Ad : Continuous (Ad (L := L)) := by
  have hcont_one : ContinuousAt (Ad (L := L)) 1 := by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    set C : ℝ := L.C₀ / biLipConst L + 1
    have hC_pos : 0 < C := by
      have := div_nonneg L.hC₀_nonneg (biLipConst_pos L).le
      linarith
    set δ : ℝ := min L.r₀ (ε / C)
    have hδ_pos : 0 < δ := lt_min L.hr₀_pos (div_pos hε hC_pos)
    have hmem : {g : G | L.len g < δ} ∈ 𝓝 (1 : G) :=
      (isOpen_lt L.continuous_len continuous_const).mem_nhds (by simpa [L.len_one] using hδ_pos)
    filter_upwards [hmem] with g hg
    rw [Ad_one, dist_eq_norm]
    have hg_r₀ : L.len g ≤ L.r₀ := le_trans hg.le (min_le_left _ _)
    have hg_eps : L.len g < ε / C := lt_of_lt_of_le hg (min_le_right _ _)
    calc ‖Ad g - 1‖
        ≤ (L.C₀ / biLipConst L) * L.len g := norm_Ad_sub_one_le hg_r₀
      _ ≤ C * L.len g := mul_le_mul_of_nonneg_right (by simp only [C]; linarith) (L.len_nonneg g)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hg_eps hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  rw [continuous_iff_continuousAt]
  intro g₀
  have hmul : ContinuousAt (fun g : G ↦ Ad (L := L) g₀ * Ad (g₀⁻¹ * g)) g₀ := by
    have h1 : ContinuousAt (fun g : G ↦ g₀⁻¹ * g) g₀ := (continuous_const_mul g₀⁻¹).continuousAt
    have h2 : ContinuousAt (fun g : G ↦ Ad (L := L) (g₀⁻¹ * g)) g₀ := by
      have h1' : g₀⁻¹ * g₀ = 1 := inv_mul_cancel g₀
      exact (h1' ▸ hcont_one).comp (f := fun g : G ↦ g₀⁻¹ * g) h1
    exact ((continuous_const_mul (Ad (L := L) g₀)).continuousAt).comp
      (f := fun g : G ↦ Ad (L := L) (g₀⁻¹ * g)) h2
  refine hmul.congr (Filter.Eventually.of_forall fun g ↦ ?_)
  dsimp only
  rw [← Ad_mul, mul_inv_cancel_left]

end AdjointAction

section InfinitesimalAdjoint

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- Every continuous one-parameter subgroup in a real Banach algebra is of the form
`t ↦ NormedSpace.exp (t • a)` for a unique generator `a`. -/
theorem exists_unique_exp_smul_of_continuous_hom
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (γ : ℝ → A) (hγ_cont : Continuous γ) (hγ_zero : γ 0 = 1)
    (hγ_add : ∀ s t : ℝ, γ (s + t) = γ s * γ t) :
    ∃! a : A, ∀ t : ℝ, γ t = NormedSpace.exp (t • a) := by
  obtain ⟨ρ₁, hρ₁_pos, hlog_exp⟩ :=
    Metric.eventually_nhds_iff.mp (NormedSpace.eventually_log_exp A)
  have hexp_log_ev := NormedSpace.eventually_exp_log A
  have hlog_small : ∀ᶠ x in 𝓝 (1 : A), ‖NormedSpace.log x‖ < ρ₁ / 2 := by
    have hcont : ContinuousAt (NormedSpace.log : A → A) 1 :=
      (NormedSpace.analyticAt_log_one ℝ A).continuousAt
    have hlt : ∀ᶠ y in 𝓝 (0 : A), ‖y‖ < ρ₁ / 2 := by
      filter_upwards [Metric.ball_mem_nhds (0 : A) (half_pos hρ₁_pos)] with y hy
      simpa [Metric.mem_ball, dist_zero_right] using hy
    exact hcont.eventually (by simpa [NormedSpace.log_one] using hlt)
  obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ :=
    Metric.eventually_nhds_iff.mp (hexp_log_ev.and hlog_small)
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → dist (γ t) 1 < ρ₂ := by
    have hmem : γ ⁻¹' Metric.ball (1 : A) ρ₂ ∈ 𝓝 (0 : ℝ) :=
      hγ_cont.continuousAt.preimage_mem_nhds
        (by simpa [hγ_zero] using Metric.ball_mem_nhds (1 : A) hρ₂_pos)
    obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.mem_nhds_iff.mp hmem
    refine ⟨δ' / 2, half_pos hδ'_pos, fun t ht ↦ ?_⟩
    have ht_mem : t ∈ Metric.ball (0 : ℝ) δ' := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith
    exact hδ' ht_mem
  set a : A := δ⁻¹ • NormedSpace.log (γ δ)
  have hγ_nat : ∀ (n : ℕ) (t : ℝ), γ ((n : ℝ) * t) = γ t ^ n := fun n t ↦ by
    induction n with
    | zero => simp [hγ_zero]
    | succ n ih =>
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hγ_add, ih, pow_succ]
  have hunit : ∀ n : ℕ, 0 < n → γ (δ / (n : ℝ)) = NormedSpace.exp ((δ / (n : ℝ)) • a) := by
    intro n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    set u : A := NormedSpace.log (γ (δ / (n : ℝ)))
    have hbase_dist : dist (γ (δ / (n : ℝ))) 1 < ρ₂ := by
      apply hδ
      rw [abs_of_pos (div_pos hδ_pos hnR)]
      exact div_le_self hδ_pos.le (by exact_mod_cast hn)
    have hu_exp : NormedSpace.exp u = γ (δ / (n : ℝ)) := (hρ₂ hbase_dist).1
    have hu_norm : ‖u‖ < ρ₁ / 2 := (hρ₂ hbase_dist).2
    have hind : ∀ k : ℕ, k ≤ n → (k : ℝ) • u = NormedSpace.log (γ ((k : ℝ) * (δ / (n : ℝ)))) := by
      intro k hk
      induction k with
      | zero => simp [hγ_zero, NormedSpace.log_one]
      | succ k ih =>
          have hk_le : k ≤ n := Nat.le_of_succ_le hk
          have hih := ih hk_le
          have hk_dist : dist (γ ((k : ℝ) * (δ / (n : ℝ)))) 1 < ρ₂ := by
            apply hδ
            rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (div_nonneg hδ_pos.le hnR.le))]
            have hkR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
            calc (k : ℝ) * (δ / (n : ℝ)) ≤ (n : ℝ) * (δ / (n : ℝ)) :=
                  mul_le_mul_of_nonneg_right hkR (div_nonneg hδ_pos.le hnR.le)
              _ = δ := mul_div_cancel₀ δ hnR.ne'
          have hku_norm : ‖(k : ℝ) • u‖ < ρ₁ / 2 := by
            rw [hih]; exact (hρ₂ hk_dist).2
          have hsucc_norm : ‖((k + 1 : ℕ) : ℝ) • u‖ < ρ₁ := by
            rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
            exact (norm_add_le _ _).trans_lt (by linarith)
          have hlog_eq : NormedSpace.log (NormedSpace.exp (((k + 1 : ℕ) : ℝ) • u)) =
              ((k + 1 : ℕ) : ℝ) • u :=
            hlog_exp (by simpa [dist_zero_right] using hsucc_norm)
          have hexp_eq : NormedSpace.exp (((k + 1 : ℕ) : ℝ) • u) =
              γ (((k + 1 : ℕ) : ℝ) * (δ / (n : ℝ))) := by
            rw [Nat.cast_smul_eq_nsmul ℝ (k + 1) u, NormedSpace.exp_nsmul, hu_exp, ← hγ_nat]
          rw [hexp_eq] at hlog_eq
          exact hlog_eq.symm
    have hfinal := hind n le_rfl
    rw [mul_div_cancel₀ δ hnR.ne'] at hfinal
    have hu_eq : u = (δ / (n : ℝ)) • a := by
      have h1 : (n : ℝ)⁻¹ • ((n : ℝ) • u) = (n : ℝ)⁻¹ • NormedSpace.log (γ δ) :=
        congrArg ((n : ℝ)⁻¹ • ·) hfinal
      rw [inv_smul_smul₀ hnR.ne'] at h1
      rw [h1]
      simp only [a, smul_smul]
      congr 1
      field_simp [hδ_pos.ne', hnR.ne']
    rw [← hu_eq, hu_exp]
  have hneg : ∀ t : ℝ, γ t = NormedSpace.exp (t • a) →
      γ (-t) = NormedSpace.exp ((-t) • a) := fun t ht ↦ by
    have h1 : γ (-t) * γ t = 1 := by rw [← hγ_add, neg_add_cancel, hγ_zero]
    have h2 : NormedSpace.exp (t • a) * NormedSpace.exp ((-t) • a) = 1 := by
      rw [← NormedSpace.exp_add_of_commute (Commute.smul_left (Commute.smul_right rfl _) _)]
      rw [← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
    calc γ (-t) = γ (-t) * 1 := (mul_one _).symm
      _ = γ (-t) * (NormedSpace.exp (t • a) * NormedSpace.exp ((-t) • a)) := by rw [h2]
      _ = (γ (-t) * γ t) * NormedSpace.exp ((-t) • a) := by rw [← mul_assoc, ht]
      _ = NormedSpace.exp ((-t) • a) := by rw [h1, one_mul]
  have hrat : ∀ q : ℚ, γ ((q : ℝ) * δ) = NormedSpace.exp (((q : ℝ) * δ) • a) := by
    intro q
    have hden_pos : 0 < q.den := q.pos
    have hdenR : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast hden_pos
    have hbase := hunit q.den hden_pos
    have hnat : ∀ m : ℕ, γ ((m : ℝ) * (δ / (q.den : ℝ))) =
        NormedSpace.exp (((m : ℝ) * (δ / (q.den : ℝ))) • a) := fun m ↦ by
      rw [hγ_nat, hbase, ← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have hq_eq : (q : ℝ) * δ = (q.num : ℝ) * (δ / (q.den : ℝ)) := by
      rw [Rat.cast_def]; ring
    rw [hq_eq]
    cases q.num with
    | ofNat m =>
        simpa [Int.ofNat_eq_natCast] using hnat m
    | negSucc m =>
        have hcast : ((Int.negSucc m : ℤ) : ℝ) * (δ / (q.den : ℝ)) =
            -(((m + 1 : ℕ) : ℝ) * (δ / (q.den : ℝ))) := by
          rw [Int.cast_negSucc]; push_cast; ring
        rw [hcast]
        exact hneg _ (hnat (m + 1))
  have hall : ∀ t : ℝ, γ t = NormedSpace.exp (t • a) := by
    have hdense : DenseRange (fun q : ℚ ↦ (q : ℝ) * δ) := by
      have hmul : (fun q : ℚ ↦ (q : ℝ) * δ) = (Homeomorph.mulRight₀ δ hδ_pos.ne') ∘ Rat.cast := rfl
      rw [hmul]
      exact (Homeomorph.mulRight₀ δ hδ_pos.ne').surjective.denseRange.comp
        Rat.denseRange_cast (Homeomorph.mulRight₀ δ hδ_pos.ne').continuous
    have hexp_cont : Continuous (fun t : ℝ ↦ NormedSpace.exp (t • a)) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    exact congrFun (hdense.equalizer hγ_cont hexp_cont (funext hrat))
  refine ⟨a, hall, fun b hb ↦ ?_⟩
  set M : ℝ := ‖a‖ + ‖b‖ + 1
  have hM_pos : 0 < M := by positivity
  set t : ℝ := ρ₁ / (2 * M)
  have ht_pos : 0 < t := div_pos hρ₁_pos (by positivity)
  have hta : ‖t • a‖ < ρ₁ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have h1 : ‖a‖ < M := by simp only [M]; linarith [norm_nonneg b]
    calc t * ‖a‖ ≤ t * M := mul_le_mul_of_nonneg_left h1.le ht_pos.le
      _ = ρ₁ / 2 := by simp only [t]; field_simp [hM_pos.ne']
      _ < ρ₁ := half_lt_self hρ₁_pos
  have htb : ‖t • b‖ < ρ₁ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have h1 : ‖b‖ < M := by simp only [M]; linarith [norm_nonneg a]
    calc t * ‖b‖ ≤ t * M := mul_le_mul_of_nonneg_left h1.le ht_pos.le
      _ = ρ₁ / 2 := by simp only [t]; field_simp [hM_pos.ne']
      _ < ρ₁ := half_lt_self hρ₁_pos
  have heq : NormedSpace.exp (t • b) = NormedSpace.exp (t • a) := (hb t).symm.trans (hall t)
  have hlog_eq : t • b = t • a := by
    calc t • b = NormedSpace.log (NormedSpace.exp (t • b)) :=
          (hlog_exp (by simpa [dist_zero_right] using htb)).symm
      _ = NormedSpace.log (NormedSpace.exp (t • a)) := by rw [heq]
      _ = t • a := hlog_exp (by simpa [dist_zero_right] using hta)
  exact smul_right_injective A ht_pos.ne' hlog_eq

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] {L : GleasonLength G}

theorem exists_unique_adGen (Z : OneParamSubgroup L) :
    ∃! T : OneParamSubgroup L →L[ℝ] OneParamSubgroup L,
      ∀ t : ℝ, Ad (L := L) (Z t) = NormedSpace.exp (t • T) := by
  have _ : CompleteSpace (OneParamSubgroup L →L[ℝ] OneParamSubgroup L) :=
    FiniteDimensional.completeSpace ℝ _
  refine exists_unique_exp_smul_of_continuous_hom (fun t ↦ Ad (L := L) (Z t))
    (continuous_Ad.comp Z.continuous_toFun) (by simp) (fun s t ↦ by rw [Z.map_add, Ad_mul])

/-- Raw infinitesimal adjoint map `Z ↦ ad Z`. -/
noncomputable def adFun (Z : OneParamSubgroup L) :
    OneParamSubgroup L →L[ℝ] OneParamSubgroup L :=
  (exists_unique_adGen Z).choose

theorem Ad_apply_eq_exp_adFun (Z : OneParamSubgroup L) (t : ℝ) :
    Ad (L := L) (Z t) = NormedSpace.exp (t • adFun Z) :=
  (exists_unique_adGen Z).choose_spec.1 t

theorem eq_adFun_of_Ad_eq_exp {Z : OneParamSubgroup L}
    {T : OneParamSubgroup L →L[ℝ] OneParamSubgroup L}
    (hT : ∀ t : ℝ, Ad (L := L) (Z t) = NormedSpace.exp (t • T)) : T = adFun Z :=
  (exists_unique_adGen Z).choose_spec.2 T hT

theorem adFun_smul (c : ℝ) (Z : OneParamSubgroup L) : adFun (c • Z) = c • adFun Z := by
  symm
  refine eq_adFun_of_Ad_eq_exp fun t ↦ ?_
  change Ad (L := L) (Z (c * t)) = NormedSpace.exp (t • (c • adFun Z))
  rw [Ad_apply_eq_exp_adFun Z (c * t), smul_smul, mul_comm]

theorem adFun_add (X Y : OneParamSubgroup L) : adFun (X + Y) = adFun X + adFun Y := by
  symm
  let A := OneParamSubgroup L →L[ℝ] OneParamSubgroup L
  have _ : CompleteSpace A := FiniteDimensional.completeSpace ℝ A
  -- Show `Ad ((X + Y) t) = exp (t • (adFun X + adFun Y))` for small `t`, then for all `t : ℝ`.
  have hsmall : ∀ t : ℝ, |t| ≤ trotterRadius X Y →
      Ad (L := L) ((X + Y) t) = NormedSpace.exp (t • (adFun X + adFun Y)) := fun t ht ↦ by
    have htrot := tendsto_trotter_add X Y ht
    have hAd_lim : Tendsto (fun n : ℕ ↦ Ad (L := L) ((X (t / (n : ℝ)) * Y (t / (n : ℝ))) ^ n))
        atTop (𝓝 (Ad (L := L) ((X + Y) t))) :=
      continuous_Ad.continuousAt.tendsto.comp htrot
    set aX : A := adFun X
    set aY : A := adFun Y
    let p : ℕ → A × A := fun n ↦ ((t / (n : ℝ)) • aX, (t / (n : ℝ)) • aY)
    have hp_tend : Tendsto p atTop (𝓝 ((0, 0) : A × A)) := by
      have hdiv : Tendsto (fun n : ℕ ↦ t / (n : ℝ)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h1 : Tendsto (fun n : ℕ ↦ (t / (n : ℝ)) • aX) atTop (𝓝 (0 : A)) := by
        simpa using hdiv.smul_const aX
      have h2 : Tendsto (fun n : ℕ ↦ (t / (n : ℝ)) • aY) atTop (𝓝 (0 : A)) := by
        simpa using hdiv.smul_const aY
      exact h1.prodMk_nhds h2
    have hprod_tend : Tendsto (fun n : ℕ ↦ NormedSpace.exp (p n).1 * NormedSpace.exp (p n).2)
        atTop (𝓝 (1 : A)) := by
      have h1 : Tendsto (fun n ↦ NormedSpace.exp (p n).1) atTop (𝓝 (1 : A)) := by
        simpa [Function.comp_def, NormedSpace.exp_zero] using
          (NormedSpace.exp_continuous.tendsto (0 : A)).comp
            ((continuous_fst.tendsto _).comp hp_tend)
      have h2 : Tendsto (fun n ↦ NormedSpace.exp (p n).2) atTop (𝓝 (1 : A)) := by
        simpa [Function.comp_def, NormedSpace.exp_zero] using
          (NormedSpace.exp_continuous.tendsto (0 : A)).comp
            ((continuous_snd.tendsto _).comp hp_tend)
      simpa using h1.mul h2
    let w : ℕ → A := fun n ↦ NormedSpace.log (NormedSpace.exp (p n).1 * NormedSpace.exp (p n).2)
    have hw_exp : ∀ᶠ n : ℕ in atTop,
        NormedSpace.exp (w n) = NormedSpace.exp (p n).1 * NormedSpace.exp (p n).2 :=
      hprod_tend.eventually (NormedSpace.eventually_exp_log A)
    have hnw_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) • w n) atTop (𝓝 (t • (aX + aY))) := by
      have hbch := (NormedSpace.isBigO_log_exp_mul_exp_sub_firstOrder A).comp_tendsto hp_tend
      obtain ⟨C, hC⟩ := hbch.bound
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hC_nn : 0 ≤ max C 0 := le_max_right _ _
      set M : ℝ := max (‖aX‖) (‖aY‖)
      have hM_nn : 0 ≤ M := le_trans (norm_nonneg aX) (le_max_left _ _)
      have hdiff_bound : ∀ᶠ n : ℕ in atTop,
          ‖w n - ((p n).1 + (p n).2 + (2⁻¹ : ℝ) • ((p n).1 * (p n).2 - (p n).2 * (p n).1))‖ ≤
            max C 0 * ‖p n‖ ^ 3 := by
        filter_upwards [hC] with n hn
        simp only [Function.comp_apply, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)] at hn
        exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (norm_nonneg _) 3))
      set K : ℝ := (2⁻¹ : ℝ) * |t| ^ 2 * (‖aX * aY - aY * aX‖) +
          max C 0 * |t| ^ 3 * M ^ 3
      have hK_nn : 0 ≤ K := by positivity
      obtain ⟨N, hN⟩ := exists_nat_gt (K / ε)
      filter_upwards [hdiff_bound, Filter.eventually_atTop.mpr ⟨max N 1, fun _ h ↦ h⟩] with n hn hge
      have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right N 1) hge)
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hn_gt : K / ε < (n : ℝ) :=
        lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hge)
      have hpn_le : ‖p n‖ ≤ |t| / (n : ℝ) * M := by
        rw [Prod.norm_def]
        refine max_le ?_ ?_
        · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hnR]
          exact mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg (abs_nonneg t) hnR.le)
        · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hnR]
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg (abs_nonneg t) hnR.le)
      have hsum_eq : (n : ℝ) • ((p n).1 + (p n).2) = t • (aX + aY) := by
        simp only [p, smul_add, smul_smul, mul_div_cancel₀ _ hnR.ne']
      have hcomm_eq : (p n).1 * (p n).2 - (p n).2 * (p n).1 =
          ((t / (n : ℝ)) ^ 2) • (aX * aY - aY * aX) := by
        simp only [p, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← sq, smul_sub]
      have hsplit : (n : ℝ) • w n - t • (aX + aY) =
          (n : ℝ) • (w n - ((p n).1 + (p n).2 +
              (2⁻¹ : ℝ) • ((p n).1 * (p n).2 - (p n).2 * (p n).1))) +
          (n : ℝ) • ((2⁻¹ : ℝ) • ((p n).1 * (p n).2 - (p n).2 * (p n).1)) := by
        rw [← hsum_eq]; module
      rw [dist_eq_norm, hsplit]
      have hterm1 : ‖(n : ℝ) • (w n - ((p n).1 + (p n).2 +
            (2⁻¹ : ℝ) • ((p n).1 * (p n).2 - (p n).2 * (p n).1)))‖ ≤
          max C 0 * |t| ^ 3 * M ^ 3 / (n : ℝ) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hnR]
        calc (n : ℝ) * ‖w n - _‖
            ≤ (n : ℝ) * (max C 0 * ‖p n‖ ^ 3) := mul_le_mul_of_nonneg_left hn hnR.le
          _ ≤ (n : ℝ) * (max C 0 * (|t| / (n : ℝ) * M) ^ 3) := by
              gcongr
          _ = max C 0 * |t| ^ 3 * M ^ 3 / (n : ℝ) ^ 2 := by field_simp [hnR.ne']
          _ ≤ max C 0 * |t| ^ 3 * M ^ 3 / (n : ℝ) := by
              have hle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
              exact div_le_div_of_nonneg_left (by positivity) hnR hle
      have hterm2 : ‖(n : ℝ) • ((2⁻¹ : ℝ) • ((p n).1 * (p n).2 - (p n).2 * (p n).1))‖ ≤
          (2⁻¹ : ℝ) * |t| ^ 2 * ‖aX * aY - aY * aX‖ / (n : ℝ) := by
        rw [hcomm_eq, smul_smul, smul_smul, norm_smul, Real.norm_eq_abs]
        have heq : |(n : ℝ) * (2⁻¹ : ℝ) * (t / (n : ℝ)) ^ 2| =
            (2⁻¹ : ℝ) * |t| ^ 2 / (n : ℝ) := by
          rw [abs_mul, abs_mul, abs_of_pos hnR, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
            abs_pow, abs_div, abs_of_pos hnR]
          field_simp [hnR.ne']
        rw [heq]; ring_nf; exact le_rfl
      calc ‖_ + _‖
          ≤ ‖(n : ℝ) • (w n - _)‖ + ‖(n : ℝ) • _‖ := norm_add_le _ _
        _ ≤ max C 0 * |t| ^ 3 * M ^ 3 / (n : ℝ) +
              (2⁻¹ : ℝ) * |t| ^ 2 * ‖aX * aY - aY * aX‖ / (n : ℝ) := add_le_add hterm1 hterm2
        _ = K / (n : ℝ) := by simp only [K]; ring
        _ < ε := by
            rw [div_lt_iff₀ hnR]
            have := (div_lt_iff₀ hε).mp hn_gt
            linarith
    have hexp_lim : Tendsto (fun n : ℕ ↦ NormedSpace.exp ((n : ℝ) • w n)) atTop
        (𝓝 (NormedSpace.exp (t • (aX + aY)))) :=
      (NormedSpace.exp_continuous.tendsto _).comp hnw_tend
    have hev_eq : (fun n : ℕ ↦ Ad (L := L) ((X (t / (n : ℝ)) * Y (t / (n : ℝ))) ^ n)) =ᶠ[atTop]
        fun n : ℕ ↦ NormedSpace.exp ((n : ℝ) • w n) := by
      filter_upwards [hw_exp] with n hwn
      have hAd_pow : ∀ (g : G) (k : ℕ), Ad (L := L) (g ^ k) = Ad g ^ k := fun g k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ, Ad_mul, ih]
      rw [hAd_pow, Ad_mul, Ad_apply_eq_exp_adFun X, Ad_apply_eq_exp_adFun Y, ← hwn,
        ← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    exact tendsto_nhds_unique (hAd_lim.congr' hev_eq) hexp_lim
  refine eq_adFun_of_Ad_eq_exp fun t ↦ ?_
  set T := trotterRadius X Y
  have hT_pos : 0 < T := trotterRadius_pos X Y
  obtain ⟨k, hk⟩ := exists_nat_gt (|t| / T)
  set M : ℕ := max k 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have htM : |t / (M : ℝ)| ≤ T := by
    rw [abs_div, abs_of_pos hMR, div_le_iff₀ hMR]
    have hM_gt : |t| / T < (M : ℝ) := lt_of_lt_of_le hk (by exact_mod_cast le_max_left k 1)
    have := (div_lt_iff₀ hT_pos).mp hM_gt
    linarith
  have hAd_pow : ∀ (g : G) (m : ℕ), Ad (L := L) (g ^ m) = Ad g ^ m := fun g m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ, Ad_mul, ih]
  calc Ad (L := L) ((X + Y) t)
      = Ad (L := L) ((X + Y) ((M : ℝ) * (t / (M : ℝ)))) := by rw [mul_div_cancel₀ _ hMR.ne']
    _ = Ad (L := L) (((X + Y) (t / (M : ℝ))) ^ M) := by rw [(X + Y).map_nsmul M]
    _ = (Ad (L := L) ((X + Y) (t / (M : ℝ)))) ^ M := hAd_pow _ M
    _ = (NormedSpace.exp ((t / (M : ℝ)) • (adFun X + adFun Y))) ^ M := by rw [hsmall _ htM]
    _ = NormedSpace.exp (M • ((t / (M : ℝ)) • (adFun X + adFun Y))) :=
        (NormedSpace.exp_nsmul M _).symm
    _ = NormedSpace.exp (t • (adFun X + adFun Y)) := by
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ hMR.ne']

/-- Infinitesimal adjoint representation `ad : 𝔤 →L[ℝ] (𝔤 →L[ℝ] 𝔤)`. -/
noncomputable def ad :
    OneParamSubgroup L →L[ℝ] (OneParamSubgroup L →L[ℝ] OneParamSubgroup L) :=
  LinearMap.toContinuousLinearMap
    { toFun := adFun
      map_add' := adFun_add
      map_smul' := fun c Z ↦ by simpa using adFun_smul c Z }

theorem Ad_exp (Z : OneParamSubgroup L) : Ad (L := L) (exp Z) = NormedSpace.exp (ad Z) := by
  simpa [exp, ad] using Ad_apply_eq_exp_adFun Z 1

end InfinitesimalAdjoint


end OneParamSubgroup

end TopologicalGroup
