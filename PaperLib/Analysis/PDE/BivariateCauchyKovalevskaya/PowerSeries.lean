/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.PlanarPartial
public import PaperLib.Analysis.PDE.CauchyKovalevskaya
public import Mathlib.Analysis.Analytic.Basic

import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.Abel
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Bivariate Linear Cauchy–Kovalevskaya Power Series and Majorant Bounds

This module defines the bivariate Cauchy–Kovalevskaya coefficient recursion
`bivCkCoeff` and provides the double power series extraction, binomial majorant estimates,
and one-dimensional/bivariate power-series calculus lemmas used to prove local real-analytic
existence for the planar second-order Cauchy–Kovalevskaya PDE.

## Main declarations

* `PDE.BivariateCK.exists_common_bivar_data`
* `PDE.BivariateCK.bivCkCoeff`
* `PDE.BivariateCK.abs_bivCkCoeff_geom_bound`
* `PDE.BivariateCK.analyticOnNhd_bivariate_tsum`
* `PDE.BivariateCK.biv_fst_deriv_eq`
* `PDE.BivariateCK.summable_bivar_product_series`
* `PDE.BivariateCK.biv_pde_coeff_identity`
-/

@[expose] public section

open Filter Set Topology TauCeti.PDE
open scoped ContDiff ENNReal NNReal

namespace PDE.BivariateCK

private lemma exists_univar_powerSeries_of_analyticAt {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : AnalyticAt ℝ f x₀) :
    ∃ (c : ℕ → ℝ) (M R : ℝ), 0 < M ∧ 0 < R ∧ (∀ n, |c n| ≤ M * R⁻¹ ^ n) ∧
      ∀ t, |t| < R → HasSum (fun n ↦ c n * t ^ n) (f (x₀ + t)) := by
  obtain ⟨p, r₀, hr₀⟩ := hf
  obtain ⟨r, hr_pos, hr_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr₀.r_pos
  have hR_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr_pos)
  obtain ⟨M, hM_pos, hMp⟩ :=
    p.norm_le_div_pow_of_pos_of_lt_radius hR_pos (hr_lt.trans_le hr₀.r_le)
  refine ⟨fun n ↦ p n (fun _ ↦ 1), M, (r : ℝ), hM_pos, hR_pos, fun n ↦ ?_, fun t ht ↦ ?_⟩
  · have h1 : |p n (fun _ ↦ 1)| ≤ ‖p n‖ := by
      simpa only [Real.norm_eq_abs, norm_one, Finset.prod_const_one, mul_one] using
        (p n).le_opNorm (fun _ : Fin n ↦ (1 : ℝ))
    exact h1.trans ((hMp n).trans_eq (by rw [div_eq_mul_inv, inv_pow]))
  · have hmem : t ∈ Metric.eball (0 : ℝ) r₀ := by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
      exact ((ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr ht).trans (by simpa using hr_lt)
    refine (hr₀.hasSum hmem).congr_fun fun n ↦ ?_
    have hfun : (fun _ : Fin n ↦ t) = fun _ : Fin n ↦ t • (1 : ℝ) := by ext; simp
    rw [hfun, (p n).map_smul_univ]; simp [mul_comm]

private noncomputable def bivarFMSCoeff (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ)
    (i j : ℕ) : ℝ :=
  ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin (i + j))),
    p (i + j) (fun m ↦ if m ∈ S then ((0 : ℝ), (1 : ℝ)) else ((1 : ℝ), (0 : ℝ)))

private lemma multilin_diag_expand_biv (n : ℕ)
    (m : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ℝ × ℝ) ℝ) (x y : ℝ) :
    m (fun _ ↦ (x, y)) = ∑ k ∈ Finset.range (n + 1),
      (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        m (fun idx ↦ if idx ∈ S then ((0 : ℝ), (1 : ℝ)) else ((1 : ℝ), (0 : ℝ)))) *
      (x ^ (n - k) * y ^ k) := by
  classical
  have hxy : (fun _ : Fin n ↦ (x, y)) =
      (fun _ ↦ y • ((0 : ℝ), (1 : ℝ))) + (fun _ ↦ x • ((1 : ℝ), (0 : ℝ))) :=
    funext fun _ ↦ by ext <;> simp
  rw [hxy]
  change m.toMultilinearMap
      ((fun _ ↦ y • ((0 : ℝ), (1 : ℝ))) + fun _ ↦ x • ((1 : ℝ), (0 : ℝ))) = _
  rw [m.toMultilinearMap.map_add_univ]
  have ht (S : Finset (Fin n)) :
      m.toMultilinearMap
        (S.piecewise (fun _ ↦ y • ((0 : ℝ), (1 : ℝ))) (fun _ ↦ x • ((1 : ℝ), (0 : ℝ)))) =
        m (fun idx ↦ if idx ∈ S then ((0 : ℝ), (1 : ℝ)) else ((1 : ℝ), (0 : ℝ))) *
          (x ^ (n - S.card) * y ^ S.card) := by
    rw [show S.piecewise (fun _ ↦ y • ((0 : ℝ), (1 : ℝ))) (fun _ ↦ x • ((1 : ℝ), (0 : ℝ))) =
        fun idx ↦ (if idx ∈ S then y else x) •
          (if idx ∈ S then ((0 : ℝ), (1 : ℝ)) else ((1 : ℝ), (0 : ℝ)))
      from funext fun idx ↦ by by_cases hidx : idx ∈ S <;> simp [Finset.piecewise, hidx],
      m.toMultilinearMap.map_smul_univ]
    simp only [RingHom.id_apply]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const,
      show Finset.univ.filter (· ∈ S) = S by ext; simp,
      show Finset.univ.filter (· ∉ S) = Sᶜ by ext; simp,
      Finset.card_compl, Fintype.card_fin, mul_comm (y ^ S.card), smul_eq_mul]
    change _ * m _ = _
    ring
  simp_rw [ht]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin n) ↦ S.card)
    (t := Finset.range (n + 1)) fun S _ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin n)) by ext; simp [Finset.mem_powersetCard],
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]

lemma summable_prod_geometric {C q₁ q₂ : ℝ} (hq₁₀ : 0 ≤ q₁) (hq₁ : q₁ < 1)
    (hq₂₀ : 0 ≤ q₂) (hq₂ : q₂ < 1) :
    Summable fun p : ℕ × ℕ ↦ C * q₁ ^ p.1 * q₂ ^ p.2 := by
  simpa only [mul_assoc] using ((summable_geometric_of_lt_one hq₁₀ hq₁).mul_of_nonneg
    (summable_geometric_of_lt_one hq₂₀ hq₂)
    (fun _ ↦ pow_nonneg hq₁₀ _) (fun _ ↦ pow_nonneg hq₂₀ _)).mul_left C

lemma tsum_prod_eq_fst {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    (∑' q : ℕ × ℕ, f q) = ∑' i : ℕ, ∑' j : ℕ, f (i, j) :=
  hf.tsum_prod' (fun i ↦ hf.comp_injective (Prod.mk_right_injective i))

lemma tsum_comm_of_summable {f : ℕ → ℕ → ℝ}
    (hf : Summable fun q : ℕ × ℕ ↦ f q.1 q.2) :
    (∑' i : ℕ, ∑' j : ℕ, f i j) = ∑' j : ℕ, ∑' i : ℕ, f i j :=
  ((hf : Summable (Function.uncurry f)).tsum_comm'
    (fun i ↦ hf.comp_injective (Prod.mk_right_injective i))
    (fun j ↦ hf.comp_injective (Prod.mk_left_injective j))).symm

private lemma bivarFMSCoeff_abs_le {p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ} {M r : ℝ}
    (_hr_pos : 0 < r) (hMp : ∀ n, ‖p n‖ ≤ M / r ^ n) (i j : ℕ) :
    |bivarFMSCoeff p i j| ≤ (2 : ℝ) ^ (i + j) * (M * r⁻¹ ^ (i + j)) := by
  have hsum_le : |bivarFMSCoeff p i j| ≤ ((i + j).choose j : ℝ) * ‖p (i + j)‖ := by
    have htri : |bivarFMSCoeff p i j| ≤
        ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin (i + j))),
          |p (i + j) (fun m ↦ if m ∈ S then ((0 : ℝ), (1 : ℝ)) else ((1 : ℝ), (0 : ℝ)))| :=
      Finset.abs_sum_le_sum_abs _ _
    refine htri.trans ((Finset.sum_le_sum fun S _ ↦ ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul]))
    have hnorm : ∀ m : Fin (i + j),
        ‖if m ∈ S then ((0 : ℝ), (1 : ℝ)) else ((1 : ℝ), (0 : ℝ))‖ ≤ 1 := fun m ↦ by
      split_ifs <;> simp [Prod.norm_def]
    have hprod_le : (∏ m : Fin (i + j),
        ‖if m ∈ S then ((0 : ℝ), (1 : ℝ)) else ((1 : ℝ), (0 : ℝ))‖) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun m _ ↦ hnorm m
    simpa only [Real.norm_eq_abs] using
      ((p (i + j)).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hprod_le)
  have hch : ((i + j).choose j : ℝ) ≤ (2 : ℝ) ^ (i + j) := by
    exact_mod_cast (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))).trans_eq (Nat.sum_range_choose (i + j))
  have hpn : ‖p (i + j)‖ ≤ M * r⁻¹ ^ (i + j) :=
    (hMp (i + j)).trans_eq (by rw [div_eq_mul_inv, inv_pow])
  exact hsum_le.trans (mul_le_mul hch hpn (norm_nonneg _) (by positivity))

lemma exists_bivar_powerSeries_of_analyticAt {g : ℝ × ℝ → ℝ} {s₀ t₀ : ℝ}
    (hg : AnalyticAt ℝ g (s₀, t₀)) :
    ∃ (c : ℕ → ℕ → ℝ) (M R : ℝ), 0 < M ∧ 0 < R ∧
      (∀ i j, |c i j| ≤ M * R⁻¹ ^ i * R⁻¹ ^ j) ∧
      ∀ s t, |s - s₀| < R → |t - t₀| < R →
        g (s, t) = ∑' j : ℕ, (∑' i : ℕ, c i j * (s - s₀) ^ i) * (t - t₀) ^ j := by
  obtain ⟨p, r₀, hp⟩ := hg
  obtain ⟨r, hr_pos, hr_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr₀_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr_pos)
  obtain ⟨M, hM_pos, hMp⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hr₀_pos (hr_lt.trans_le hp.r_le)
  let R : ℝ := (r : ℝ) / 4
  have hR_pos : 0 < R := by positivity
  have hR_inv : 2 * (r : ℝ)⁻¹ ≤ R⁻¹ := by
    have h4 : R⁻¹ = 4 * (r : ℝ)⁻¹ := by dsimp [R]; field_simp [hr₀_pos.ne']
    linarith [inv_pos.mpr hr₀_pos]
  refine ⟨bivarFMSCoeff p, M, R, hM_pos, hR_pos, fun i j ↦ ?_, fun s t hs ht ↦ ?_⟩
  · calc
      |bivarFMSCoeff p i j| ≤ (2 : ℝ) ^ (i + j) * (M * (r : ℝ)⁻¹ ^ (i + j)) :=
        bivarFMSCoeff_abs_le hr₀_pos hMp i j
      _ = M * (2 * (r : ℝ)⁻¹) ^ i * (2 * (r : ℝ)⁻¹) ^ j := by
        rw [pow_add, pow_add, mul_pow, mul_pow]; ring
      _ ≤ M * R⁻¹ ^ i * R⁻¹ ^ j := by gcongr
  · have hx : ((s - s₀, t - t₀) : ℝ × ℝ) ∈ Metric.eball (0 : ℝ × ℝ) r₀ := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, Prod.nnNorm_mk]
      have hs_r : |s - s₀| < (r : ℝ) := by dsimp [R] at hs; linarith
      have ht_r : |t - t₀| < (r : ℝ) := by dsimp [R] at ht; linarith
      have hne1 : ‖s - s₀‖₊ < r := by
        rw [← NNReal.coe_lt_coe]; exact (coe_nnNorm (s - s₀)).symm ▸ hs_r
      have hne2 : ‖t - t₀‖₊ < r := by
        rw [← NNReal.coe_lt_coe]; exact (coe_nnNorm (t - t₀)).symm ▸ ht_r
      exact (ENNReal.coe_lt_coe.mpr (max_lt hne1 hne2)).trans hr_lt
    have hhas := hp.hasSum hx
    have hadd : (s₀, t₀) + (s - s₀, t - t₀) = (s, t) := by ext <;> simp [add_sub_cancel]
    rw [hadd] at hhas
    have hnorm_sum : Summable fun q : ℕ × ℕ ↦
        ‖bivarFMSCoeff p q.1 q.2 * (s - s₀) ^ q.1 * (t - t₀) ^ q.2‖ := by
      have hbd : ∀ q : ℕ × ℕ,
          ‖‖bivarFMSCoeff p q.1 q.2 * (s - s₀) ^ q.1 * (t - t₀) ^ q.2‖‖ ≤
            M * (1 / 2 : ℝ) ^ q.1 * (1 / 2 : ℝ) ^ q.2 := fun q ↦ by
        have hq1 : 2 * (r : ℝ)⁻¹ * |s - s₀| ≤ 1 / 2 := by
          have hs' : |s - s₀| ≤ (r : ℝ) / 4 := by dsimp [R] at hs; exact hs.le
          calc
            2 * (r : ℝ)⁻¹ * |s - s₀| ≤ 2 * (r : ℝ)⁻¹ * ((r : ℝ) / 4) := by gcongr
            _ = 1 / 2 := by field_simp [hr₀_pos.ne']; norm_num
        have hq2 : 2 * (r : ℝ)⁻¹ * |t - t₀| ≤ 1 / 2 := by
          have ht' : |t - t₀| ≤ (r : ℝ) / 4 := by dsimp [R] at ht; exact ht.le
          calc
            2 * (r : ℝ)⁻¹ * |t - t₀| ≤ 2 * (r : ℝ)⁻¹ * ((r : ℝ) / 4) := by gcongr
            _ = 1 / 2 := by field_simp [hr₀_pos.ne']; norm_num
        rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow]
        calc
          |bivarFMSCoeff p q.1 q.2| * |s - s₀| ^ q.1 * |t - t₀| ^ q.2
              ≤ ((2 : ℝ) ^ (q.1 + q.2) * (M * (r : ℝ)⁻¹ ^ (q.1 + q.2))) *
                  |s - s₀| ^ q.1 * |t - t₀| ^ q.2 := by
                gcongr; exact bivarFMSCoeff_abs_le hr₀_pos hMp q.1 q.2
          _ = M * (2 * (r : ℝ)⁻¹ * |s - s₀|) ^ q.1 * (2 * (r : ℝ)⁻¹ * |t - t₀|) ^ q.2 := by
                rw [pow_add, pow_add, mul_pow, mul_pow, mul_pow, mul_pow]; ring
          _ ≤ M * (1 / 2 : ℝ) ^ q.1 * (1 / 2 : ℝ) ^ q.2 := by gcongr
      exact Summable.of_norm_bounded (summable_prod_geometric (C := M)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)) hbd
    have hs_prod : Summable fun q : ℕ × ℕ ↦
        bivarFMSCoeff p q.1 q.2 * (s - s₀) ^ q.1 * (t - t₀) ^ q.2 := hnorm_sum.of_norm
    have hdiag : ∀ n : ℕ, p n (fun _ ↦ (s - s₀, t - t₀)) =
        ∑ k ∈ Finset.range (n + 1),
          bivarFMSCoeff p (n - k) k * (s - s₀) ^ (n - k) * (t - t₀) ^ k := fun n ↦ by
      rw [multilin_diag_expand_biv n (p n) (s - s₀) (t - t₀)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp [bivarFMSCoeff]
      have hsub : n - k + k = n := Nat.sub_add_cancel hkn
      rw [hsub, mul_assoc]
    have htsum_eq : (∑' q : ℕ × ℕ, bivarFMSCoeff p q.1 q.2 * (s - s₀) ^ q.1 * (t - t₀) ^ q.2) =
        g (s, t) := by
      let F : ℕ × ℕ → ℝ := fun q ↦ bivarFMSCoeff p q.1 q.2 * (s - s₀) ^ q.1 * (t - t₀) ^ q.2
      have hs_sigma : Summable (fun x : Σ n : ℕ, Finset.antidiagonal n ↦ F x.2.1) :=
        (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff.mpr hs_prod
      have hhas_antidiag : HasSum
          (fun n : ℕ ↦ ∑ x ∈ Finset.antidiagonal n, F x) (∑' q : ℕ × ℕ, F q) := by
        have hts : (∑' x : Σ n : ℕ, Finset.antidiagonal n, F x.2.1) = ∑' q : ℕ × ℕ, F q :=
          Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F
        have hsum_sig := hs_sigma.hasSum.sigma fun n ↦
          (hasSum_fintype fun x : Finset.antidiagonal n ↦ F x.1)
        rw [hts] at hsum_sig
        refine hsum_sig.congr_fun fun n ↦ ?_
        exact (Finset.sum_finset_coe F (Finset.antidiagonal n)).symm
      have hsum_anti : (fun n : ℕ ↦ ∑ x ∈ Finset.antidiagonal n, F x) =
          fun n : ℕ ↦ p n (fun _ ↦ (s - s₀, t - t₀)) := funext fun n ↦ by
        rw [hdiag n, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        rw [← Finset.sum_range_reflect (fun k ↦ F (n - k, k)) (n + 1)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub : n - (n + 1 - 1 - k) = k := by omega
        have hsub2 : n + 1 - 1 - k = n - k := by omega
        rw [hsub, hsub2]
      rw [hsum_anti] at hhas_antidiag
      exact hhas_antidiag.unique hhas
    rw [← htsum_eq, tsum_prod_eq_fst hs_prod, tsum_comm_of_summable hs_prod]
    exact tsum_congr fun j ↦ by rw [← tsum_mul_right]

lemma exists_common_bivar_data {a₂₀ a₀₁ a₁₀ a₀₀ f : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ}
    {s₀ t₀ : ℝ} (ha₂₀ : AnalyticAt ℝ a₂₀ (s₀, t₀)) (ha₀₁ : AnalyticAt ℝ a₀₁ (s₀, t₀))
    (ha₁₀ : AnalyticAt ℝ a₁₀ (s₀, t₀)) (ha₀₀ : AnalyticAt ℝ a₀₀ (s₀, t₀))
    (hf : AnalyticAt ℝ f (s₀, t₀)) (hφ : AnalyticAt ℝ φ s₀) (hψ : AnalyticAt ℝ ψ s₀) :
    ∃ (a₂₀S a₀₁S a₁₀S a₀₀S fS : ℕ → ℕ → ℝ) (φS ψS : ℕ → ℝ) (M K R : ℝ),
      0 < M ∧ 0 < K ∧ 0 < R ∧
      (∀ p q, |a₂₀S p q| ≤ M * R⁻¹ ^ p * R⁻¹ ^ q) ∧
      (∀ p q, |a₀₁S p q| ≤ M * R⁻¹ ^ p * R⁻¹ ^ q) ∧
      (∀ p q, |a₁₀S p q| ≤ M * R⁻¹ ^ p * R⁻¹ ^ q) ∧
      (∀ p q, |a₀₀S p q| ≤ M * R⁻¹ ^ p * R⁻¹ ^ q) ∧
      (∀ i j, |fS i j| ≤ K * R⁻¹ ^ i * R⁻¹ ^ j) ∧
      (∀ i, |φS i| ≤ K * R⁻¹ ^ i) ∧
      (∀ i, |ψS i| ≤ K * R⁻¹ ^ i) ∧
      (∀ s t, |s - s₀| < R → |t - t₀| < R →
        a₂₀ (s, t) = ∑' q : ℕ, (∑' p : ℕ, a₂₀S p q * (s - s₀) ^ p) * (t - t₀) ^ q) ∧
      (∀ s t, |s - s₀| < R → |t - t₀| < R →
        a₀₁ (s, t) = ∑' q : ℕ, (∑' p : ℕ, a₀₁S p q * (s - s₀) ^ p) * (t - t₀) ^ q) ∧
      (∀ s t, |s - s₀| < R → |t - t₀| < R →
        a₁₀ (s, t) = ∑' q : ℕ, (∑' p : ℕ, a₁₀S p q * (s - s₀) ^ p) * (t - t₀) ^ q) ∧
      (∀ s t, |s - s₀| < R → |t - t₀| < R →
        a₀₀ (s, t) = ∑' q : ℕ, (∑' p : ℕ, a₀₀S p q * (s - s₀) ^ p) * (t - t₀) ^ q) ∧
      (∀ s t, |s - s₀| < R → |t - t₀| < R →
        f (s, t) = ∑' j : ℕ, (∑' i : ℕ, fS i j * (s - s₀) ^ i) * (t - t₀) ^ j) ∧
      (∀ s, |s - s₀| < R → φ s = ∑' i : ℕ, φS i * (s - s₀) ^ i) ∧
      (∀ s, |s - s₀| < R → ψ s = ∑' i : ℕ, ψS i * (s - s₀) ^ i) := by
  obtain ⟨a₂₀S, M₂₀, R₂₀, hM₂₀, hR₂₀, hbd₂₀, hv₂₀⟩ :=
    exists_bivar_powerSeries_of_analyticAt ha₂₀
  obtain ⟨a₀₁S, M₀₁, R₀₁, hM₀₁, hR₀₁, hbd₀₁, hv₀₁⟩ :=
    exists_bivar_powerSeries_of_analyticAt ha₀₁
  obtain ⟨a₁₀S, M₁₀, R₁₀, hM₁₀, hR₁₀, hbd₁₀, hv₁₀⟩ :=
    exists_bivar_powerSeries_of_analyticAt ha₁₀
  obtain ⟨a₀₀S, M₀₀, R₀₀, hM₀₀, hR₀₀, hbd₀₀, hv₀₀⟩ :=
    exists_bivar_powerSeries_of_analyticAt ha₀₀
  obtain ⟨fS, Kf, Rf, hKf, hRf, hbdf, hvf⟩ :=
    exists_bivar_powerSeries_of_analyticAt hf
  obtain ⟨φS, Kφ, Rφ, hKφ, hRφ, hbdφ, hsφ⟩ := exists_univar_powerSeries_of_analyticAt hφ
  obtain ⟨ψS, Kψ, Rψ, hKψ, hRψ, hbdψ, hsψ⟩ := exists_univar_powerSeries_of_analyticAt hψ
  let M : ℝ := max (max M₂₀ M₀₁) (max M₁₀ M₀₀)
  let K : ℝ := max Kf (max Kφ Kψ)
  let R : ℝ := min (min (min R₂₀ R₀₁) (min R₁₀ R₀₀)) (min Rf (min Rφ Rψ))
  have hM_pos : 0 < M := lt_of_lt_of_le hM₂₀ ((le_max_left _ _).trans (le_max_left _ _))
  have hK_pos : 0 < K := lt_of_lt_of_le hKf (le_max_left _ _)
  have hR_pos : 0 < R := lt_min (lt_min (lt_min hR₂₀ hR₀₁) (lt_min hR₁₀ hR₀₀))
    (lt_min hRf (lt_min hRφ hRψ))
  have hmono2 : ∀ {c : ℕ → ℕ → ℝ} {C₀ R₀ C₁ : ℝ}, 0 < C₀ → C₀ ≤ C₁ → R ≤ R₀ →
      (∀ i j, |c i j| ≤ C₀ * R₀⁻¹ ^ i * R₀⁻¹ ^ j) →
      ∀ i j, |c i j| ≤ C₁ * R⁻¹ ^ i * R⁻¹ ^ j := fun {c C₀ R₀ C₁} hC₀ hC hR₀ hc i j ↦ by
    have hR₀_pos : 0 < R₀ := hR_pos.trans_le hR₀
    have hC₁_nn : 0 ≤ C₁ := hC₀.le.trans hC
    have hinv_le : R₀⁻¹ ≤ R⁻¹ := (inv_le_inv₀ hR₀_pos hR_pos).mpr hR₀
    calc
      |c i j| ≤ C₀ * R₀⁻¹ ^ i * R₀⁻¹ ^ j := hc i j
      _ ≤ C₁ * R⁻¹ ^ i * R⁻¹ ^ j := by gcongr
  have hmono1 : ∀ {c : ℕ → ℝ} {C₀ R₀ C₁ : ℝ}, 0 < C₀ → C₀ ≤ C₁ → R ≤ R₀ →
      (∀ i, |c i| ≤ C₀ * R₀⁻¹ ^ i) → ∀ i, |c i| ≤ C₁ * R⁻¹ ^ i :=
      fun {c C₀ R₀ C₁} hC₀ hC hR₀ hc i ↦ by
    have hR₀_pos : 0 < R₀ := hR_pos.trans_le hR₀
    have hC₁_nn : 0 ≤ C₁ := hC₀.le.trans hC
    have hinv_le : R₀⁻¹ ≤ R⁻¹ := (inv_le_inv₀ hR₀_pos hR_pos).mpr hR₀
    calc
      |c i| ≤ C₀ * R₀⁻¹ ^ i := hc i
      _ ≤ C₁ * R⁻¹ ^ i := by gcongr
  have hval1 : ∀ {g : ℝ → ℝ} {c : ℕ → ℝ} {R₀ : ℝ}, R ≤ R₀ →
      (∀ t, |t| < R₀ → HasSum (fun i ↦ c i * t ^ i) (g (s₀ + t))) →
      ∀ s, |s - s₀| < R → g s = ∑' i : ℕ, c i * (s - s₀) ^ i := fun {_ _ _} hR₀ hsum s hs ↦ by
    have h := hsum (s - s₀) (hs.trans_le hR₀); rw [add_sub_cancel] at h; exact h.tsum_eq.symm
  have hR₂₀_le : R ≤ R₂₀ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hR₀₁_le : R ≤ R₀₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hR₁₀_le : R ≤ R₁₀ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hR₀₀_le : R ≤ R₀₀ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hRf_le : R ≤ Rf := (min_le_right _ _).trans (min_le_left _ _)
  have hRφ_le : R ≤ Rφ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRψ_le : R ≤ Rψ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨a₂₀S, a₀₁S, a₁₀S, a₀₀S, fS, φS, ψS, M, K, R, hM_pos, hK_pos, hR_pos,
    hmono2 hM₂₀ ((le_max_left _ _).trans (le_max_left _ _)) hR₂₀_le hbd₂₀,
    hmono2 hM₀₁ ((le_max_right _ _).trans (le_max_left _ _)) hR₀₁_le hbd₀₁,
    hmono2 hM₁₀ ((le_max_left _ _).trans (le_max_right _ _)) hR₁₀_le hbd₁₀,
    hmono2 hM₀₀ ((le_max_right _ _).trans (le_max_right _ _)) hR₀₀_le hbd₀₀,
    hmono2 hKf (le_max_left _ _) hRf_le hbdf,
    hmono1 hKφ ((le_max_left _ _).trans (le_max_right _ _)) hRφ_le hbdφ,
    hmono1 hKψ ((le_max_right _ _).trans (le_max_right _ _)) hRψ_le hbdψ,
    fun s t hs ht ↦ hv₂₀ s t (hs.trans_le hR₂₀_le) (ht.trans_le hR₂₀_le),
    fun s t hs ht ↦ hv₀₁ s t (hs.trans_le hR₀₁_le) (ht.trans_le hR₀₁_le),
    fun s t hs ht ↦ hv₁₀ s t (hs.trans_le hR₁₀_le) (ht.trans_le hR₁₀_le),
    fun s t hs ht ↦ hv₀₀ s t (hs.trans_le hR₀₀_le) (ht.trans_le hR₀₀_le),
    fun s t hs ht ↦ hvf s t (hs.trans_le hRf_le) (ht.trans_le hRf_le),
    hval1 hRφ_le hsφ, hval1 hRψ_le hsψ⟩

/-- Recursive bivariate Cauchy–Kovalevskaya power-series coefficients `c_{j, i}` determined from
the PDE coefficients `a₂₀S, a₀₁S, a₁₀S, a₀₀S`, forcing `fS`, and Cauchy data `φS, ψS`. -/
noncomputable def bivCkCoeff (a₂₀S a₀₁S a₁₀S a₀₀S fS : ℕ → ℕ → ℝ) (φS ψS : ℕ → ℝ) :
    ℕ → ℕ → ℝ
  | 0, i => φS i
  | 1, i => ψS i
  | j + 2, i =>
    (1 / (((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ))) * (fS i j +
      ∑ p ∈ (Finset.range (i + 1)).attach, ∑ q ∈ (Finset.range (j + 1)).attach,
        (((i - p.1 + 2 : ℕ) * (i - p.1 + 1 : ℕ) : ℝ) * a₂₀S p.1 q.1 *
            bivCkCoeff a₂₀S a₀₁S a₁₀S a₀₀S fS φS ψS (j - q.1) (i - p.1 + 2) +
          ((j - q.1 + 1 : ℕ) : ℝ) * a₀₁S p.1 q.1 *
            bivCkCoeff a₂₀S a₀₁S a₁₀S a₀₀S fS φS ψS (j - q.1 + 1) (i - p.1) +
          ((i - p.1 + 1 : ℕ) : ℝ) * a₁₀S p.1 q.1 *
            bivCkCoeff a₂₀S a₀₁S a₁₀S a₀₀S fS φS ψS (j - q.1) (i - p.1 + 1) +
          a₀₀S p.1 q.1 *
            bivCkCoeff a₂₀S a₀₁S a₁₀S a₀₀S fS φS ψS (j - q.1) (i - p.1)))
termination_by j => j
decreasing_by all_goals have hq := Finset.mem_range.mp q.2; omega

lemma bivCkCoeff_zero (a₂₀S a₀₁S a₁₀S a₀₀S fS : ℕ → ℕ → ℝ) (φS ψS : ℕ → ℝ) (i : ℕ) :
    bivCkCoeff a₂₀S a₀₁S a₁₀S a₀₀S fS φS ψS 0 i = φS i := by rw [bivCkCoeff]

lemma bivCkCoeff_one (a₂₀S a₀₁S a₁₀S a₀₀S fS : ℕ → ℕ → ℝ) (φS ψS : ℕ → ℝ) (i : ℕ) :
    bivCkCoeff a₂₀S a₀₁S a₁₀S a₀₀S fS φS ψS 1 i = ψS i := by rw [bivCkCoeff]

lemma bivCkCoeff_add_two (a₂₀S a₀₁S a₁₀S a₀₀S fS : ℕ → ℕ → ℝ) (φS ψS : ℕ → ℝ) (j i : ℕ) :
    let c := bivCkCoeff a₂₀S a₀₁S a₁₀S a₀₀S fS φS ψS
    c (j + 2) i = (1 / (((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ))) * (fS i j +
      ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
        (((i - p + 2 : ℕ) * (i - p + 1 : ℕ) : ℝ) * a₂₀S p q * c (j - q) (i - p + 2) +
          ((j - q + 1 : ℕ) : ℝ) * a₀₁S p q * c (j - q + 1) (i - p) +
          ((i - p + 1 : ℕ) : ℝ) * a₁₀S p q * c (j - q) (i - p + 1) +
          a₀₀S p q * c (j - q) (i - p))) := by
  dsimp only; rw [bivCkCoeff]; congr 2
  rw [← Finset.sum_attach (Finset.range (i + 1)) fun p ↦ ∑ q ∈ Finset.range (j + 1), _]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact Finset.sum_attach (Finset.range (j + 1)) fun q ↦
    ((i - p.1 + 2 : ℕ) * (i - p.1 + 1 : ℕ) : ℝ) * a₂₀S p.1 q *
        bivCkCoeff a₂₀S a₀₁S a₁₀S a₀₀S fS φS ψS (j - q) (i - p.1 + 2) +
      ((j - q + 1 : ℕ) : ℝ) * a₀₁S p.1 q *
        bivCkCoeff a₂₀S a₀₁S a₁₀S a₀₀S fS φS ψS (j - q + 1) (i - p.1) +
      ((i - p.1 + 1 : ℕ) : ℝ) * a₁₀S p.1 q *
        bivCkCoeff a₂₀S a₀₁S a₁₀S a₀₀S fS φS ψS (j - q) (i - p.1 + 1) +
      a₀₀S p.1 q *
        bivCkCoeff a₂₀S a₀₁S a₁₀S a₀₀S fS φS ψS (j - q) (i - p.1)

private lemma choose_biv_mono {a₁ b₁ a₂ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    Nat.choose (a₁ + b₁) a₁ ≤ Nat.choose (a₂ + b₂) a₂ := by
  have h1 : Nat.choose (a₁ + b₁) b₁ ≤ Nat.choose (a₂ + b₁) b₁ :=
    Nat.choose_le_choose b₁ (Nat.add_le_add_right ha b₁)
  have h2 : Nat.choose (a₂ + b₁) a₂ ≤ Nat.choose (a₂ + b₂) a₂ :=
    Nat.choose_le_choose a₂ (Nat.add_le_add_left hb a₂)
  have hsym1 : Nat.choose (a₁ + b₁) a₁ = Nat.choose (a₁ + b₁) b₁ := Nat.choose_symm_add
  have hsym2 : Nat.choose (a₂ + b₁) a₂ = Nat.choose (a₂ + b₁) b₁ := Nat.choose_symm_add
  exact (hsym1 ▸ hsym2 ▸ h1).trans h2

private lemma choose_biv_term20_le {i' j' i j : ℕ} (hi : i' ≤ i) (hj : j' ≤ j) :
    (Nat.choose ((i' + 2) + j') (i' + 2) : ℝ) * ((i' + 2 : ℕ) * (i' + 1 : ℕ) : ℝ) ≤
      (Nat.choose (i + (j + 2)) i : ℝ) * ((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ) := by
  have h1 : Nat.choose (i + j + 2) (i + 2) * (i + 2) =
      Nat.choose (i + j + 2) (i + 1) * (j + 1) := by
    have := Nat.choose_succ_right_eq (i + j + 2) (i + 1)
    rwa [show i + j + 2 - (i + 1) = j + 1 by omega] at this
  have h2 : Nat.choose (i + j + 2) (i + 1) * (i + 1) = Nat.choose (i + j + 2) i * (j + 2) := by
    have := Nat.choose_succ_right_eq (i + j + 2) i
    rwa [show i + j + 2 - i = j + 2 by omega] at this
  exact_mod_cast calc
    Nat.choose ((i' + 2) + j') (i' + 2) * ((i' + 2) * (i' + 1))
        ≤ Nat.choose ((i + 2) + j) (i + 2) * ((i + 2) * (i + 1)) :=
          Nat.mul_le_mul (choose_biv_mono (by omega) hj) (by gcongr)
    _ = (Nat.choose (i + j + 2) (i + 2) * (i + 2)) * (i + 1) := by
          rw [show i + 2 + j = i + j + 2 by omega]; ring
    _ = (Nat.choose (i + j + 2) (i + 1) * (i + 1)) * (j + 1) := by rw [h1]; ring
    _ = Nat.choose (i + (j + 2)) i * ((j + 2) * (j + 1)) := by
          rw [h2, add_assoc]; ring

private lemma choose_biv_term10_le {i' j' i j : ℕ} (hi : i' ≤ i) (hj : j' ≤ j) :
    (Nat.choose ((i' + 1) + j') (i' + 1) : ℝ) * (i' + 1 : ℕ) ≤
      (Nat.choose (i + (j + 2)) i : ℝ) * ((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ) := by
  have h1 : Nat.choose (i + j + 1) (i + 1) * (i + 1) = Nat.choose (i + j + 1) i * (j + 1) := by
    have := Nat.choose_succ_right_eq (i + j + 1) i
    rwa [show i + j + 1 - i = j + 1 by omega] at this
  exact_mod_cast calc
    Nat.choose ((i' + 1) + j') (i' + 1) * (i' + 1)
        ≤ Nat.choose ((i + 1) + j) (i + 1) * (i + 1) :=
          Nat.mul_le_mul (choose_biv_mono (by omega) hj) (by omega)
    _ = Nat.choose (i + j + 1) i * (j + 1) := by
          rw [show i + 1 + j = i + j + 1 by omega, h1]
    _ ≤ Nat.choose (i + (j + 2)) i * ((j + 2) * (j + 1)) :=
          Nat.mul_le_mul (Nat.choose_le_choose i (by omega))
            (Nat.le_mul_of_pos_left (j + 1) (Nat.succ_pos (j + 1)))

private lemma abs_bivCkCoeff_step_term
    {a₂₀S a₀₁S a₁₀S a₀₀S : ℕ → ℕ → ℝ} {c : ℕ → ℕ → ℝ} {M K R α β : ℝ}
    (hM : 0 < M) (hK : 0 < K) (hR : 0 < R) (hα_one : 1 ≤ α) (hα_R : 2 * R⁻¹ ≤ α)
    (hβ_one : 1 ≤ β) (hβ_R : 2 * R⁻¹ ≤ β)
    (ha₂₀ : ∀ p q, |a₂₀S p q| ≤ M * R⁻¹ ^ p * R⁻¹ ^ q)
    (ha₀₁ : ∀ p q, |a₀₁S p q| ≤ M * R⁻¹ ^ p * R⁻¹ ^ q)
    (ha₁₀ : ∀ p q, |a₁₀S p q| ≤ M * R⁻¹ ^ p * R⁻¹ ^ q)
    (ha₀₀ : ∀ p q, |a₀₀S p q| ≤ M * R⁻¹ ^ p * R⁻¹ ^ q)
    {i j p q : ℕ} (hpi : p ≤ i) (hqj : q ≤ j)
    (hc20 : |c (j - q) (i - p + 2)| ≤
      K * (Nat.choose ((i - p + 2) + (j - q)) (i - p + 2) : ℝ) * α ^ (i - p + 2) * β ^ (j - q))
    (hc01 : |c (j - q + 1) (i - p)| ≤
      K * (Nat.choose ((i - p) + (j - q + 1)) (i - p) : ℝ) * α ^ (i - p) * β ^ (j - q + 1))
    (hc10 : |c (j - q) (i - p + 1)| ≤
      K * (Nat.choose ((i - p + 1) + (j - q)) (i - p + 1) : ℝ) * α ^ (i - p + 1) * β ^ (j - q))
    (hc00 : |c (j - q) (i - p)| ≤
      K * (Nat.choose ((i - p) + (j - q)) (i - p) : ℝ) * α ^ (i - p) * β ^ (j - q)) :
    |((i - p + 2 : ℕ) * (i - p + 1 : ℕ) : ℝ) * a₂₀S p q * c (j - q) (i - p + 2) +
        ((j - q + 1 : ℕ) : ℝ) * a₀₁S p q * c (j - q + 1) (i - p) +
        ((i - p + 1 : ℕ) : ℝ) * a₁₀S p q * c (j - q) (i - p + 1) +
        a₀₀S p q * c (j - q) (i - p)| ≤
      ((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ) * (M * (α ^ 2 + 1 + α + 1) * K *
        (Nat.choose (i + (j + 2)) i : ℝ) * α ^ i * β ^ (j + 1) *
        (1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ q) := by
  let D : ℝ := ((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ)
  have hα_pos : 0 < α := zero_lt_one.trans_le hα_one
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ_one
  have hp_pow : (R⁻¹ / α) ^ p ≤ (1 / 2 : ℝ) ^ p :=
    pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hα_pos).mpr (by linarith)) p
  have hq_pow : (R⁻¹ / β) ^ q ≤ (1 / 2 : ℝ) ^ q :=
    pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hβ_pos).mpr (by linarith)) q
  have hα_exp : R⁻¹ ^ p * α ^ (i - p) = (R⁻¹ / α) ^ p * α ^ i := by
    rw [div_pow]; have hαp : α ^ p ≠ 0 := pow_ne_zero p hα_pos.ne'
    field_simp [hαp]; rw [← pow_add, Nat.sub_add_cancel hpi]
  have hβ_exp : ∀ m, q ≤ m → R⁻¹ ^ q * β ^ (m - q) = (R⁻¹ / β) ^ q * β ^ m := fun m hm ↦ by
    rw [div_pow]; have hβq : β ^ q ≠ 0 := pow_ne_zero q hβ_pos.ne'
    field_simp [hβq]; rw [← pow_add, Nat.sub_add_cancel hm]
  have hmul : ∀ {wt ch E x y : ℝ} {m : ℕ}, 0 ≤ wt → 0 ≤ ch → 0 ≤ E → q ≤ m → m ≤ j + 1 →
      ch * wt ≤ (Nat.choose (i + (j + 2)) i : ℝ) * D →
      |x| ≤ M * R⁻¹ ^ p * R⁻¹ ^ q →
      |y| ≤ K * ch * (E * α ^ (i - p)) * β ^ (m - q) →
      |wt * x * y| ≤ D * (M * E * K * (Nat.choose (i + (j + 2)) i : ℝ) *
        α ^ i * β ^ (j + 1) * (1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ q) := by
    intro wt ch E x y m hwt hch hE hqm hmj hchwt hx hy
    have hβm : β ^ m ≤ β ^ (j + 1) := pow_le_pow_right₀ hβ_one hmj
    rw [abs_mul, abs_mul, abs_of_nonneg hwt]
    calc
      wt * |x| * |y|
          ≤ wt * (M * R⁻¹ ^ p * R⁻¹ ^ q) * (K * ch * (E * α ^ (i - p)) * β ^ (m - q)) := by
            gcongr
      _ = (ch * wt) * (M * E * K * ((R⁻¹ ^ p * α ^ (i - p)) * (R⁻¹ ^ q * β ^ (m - q)))) := by
            ring
      _ = (ch * wt) * (M * E * K * (((R⁻¹ / α) ^ p * α ^ i) * ((R⁻¹ / β) ^ q * β ^ m))) := by
            rw [hα_exp, hβ_exp m hqm]
      _ ≤ ((Nat.choose (i + (j + 2)) i : ℝ) * D) *
            (M * E * K * (((1 / 2 : ℝ) ^ p * α ^ i) * ((1 / 2 : ℝ) ^ q * β ^ (j + 1)))) :=
            mul_le_mul hchwt (by gcongr) (by positivity) (by positivity)
      _ = _ := by ring
  have hch01 : (Nat.choose ((i - p) + (j - q + 1)) (i - p) : ℝ) * ((j - q + 1 : ℕ) : ℝ) ≤
      (Nat.choose (i + (j + 2)) i : ℝ) * D := by
    dsimp only [D]; exact_mod_cast Nat.mul_le_mul (choose_biv_mono (by omega) (by omega))
      (le_trans (by omega : j - q + 1 ≤ j + 1) (Nat.le_mul_of_pos_left _ (by positivity)))
  have hch00 : (Nat.choose ((i - p) + (j - q)) (i - p) : ℝ) * 1 ≤
      (Nat.choose (i + (j + 2)) i : ℝ) * D := by
    rw [mul_one]; dsimp only [D]
    exact_mod_cast le_trans (choose_biv_mono (by omega) (by omega))
      (Nat.le_mul_of_pos_right _ (by positivity : 0 < (j + 2) * (j + 1)))
  have ht20 : |((i - p + 2 : ℕ) * (i - p + 1 : ℕ) : ℝ) * a₂₀S p q * c (j - q) (i - p + 2)| ≤
      D * (M * α ^ 2 * K * (Nat.choose (i + (j + 2)) i : ℝ) * α ^ i * β ^ (j + 1) *
        (1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ q) := by
    have hc20' : |c (j - q) (i - p + 2)| ≤
        K * (Nat.choose (i - p + 2 + (j - q)) (i - p + 2) : ℝ) *
          (α ^ 2 * α ^ (i - p)) * β ^ (j - q) :=
      hc20.trans_eq (by rw [pow_add α (i - p) 2]; ring)
    exact hmul (m := j) (by positivity) (Nat.cast_nonneg _) (sq_nonneg α) hqj (Nat.le_succ j)
      (choose_biv_term20_le (by omega) (by omega)) (ha₂₀ p q) hc20'
  have ht01 : |((j - q + 1 : ℕ) : ℝ) * a₀₁S p q * c (j - q + 1) (i - p)| ≤
      D * (M * 1 * K * (Nat.choose (i + (j + 2)) i : ℝ) * α ^ i * β ^ (j + 1) *
        (1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ q) :=
    hmul (m := j + 1) (Nat.cast_nonneg _) (Nat.cast_nonneg _) zero_le_one (by omega)
      le_rfl hch01 (ha₀₁ p q)
      (by simpa only [one_mul, show j + 1 - q = j - q + 1 by omega] using hc01)
  have ht10 : |((i - p + 1 : ℕ) : ℝ) * a₁₀S p q * c (j - q) (i - p + 1)| ≤
      D * (M * α * K * (Nat.choose (i + (j + 2)) i : ℝ) * α ^ i * β ^ (j + 1) *
        (1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ q) := by
    have hc10' : |c (j - q) (i - p + 1)| ≤
        K * (Nat.choose (i - p + 1 + (j - q)) (i - p + 1) : ℝ) *
          (α * α ^ (i - p)) * β ^ (j - q) :=
      hc10.trans_eq (by rw [pow_succ α (i - p)]; ring)
    exact hmul (m := j) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hα_pos.le hqj (Nat.le_succ j)
      (choose_biv_term10_le (by omega) (by omega)) (ha₁₀ p q) hc10'
  have ht00 : |(1 : ℝ) * a₀₀S p q * c (j - q) (i - p)| ≤
      D * (M * 1 * K * (Nat.choose (i + (j + 2)) i : ℝ) * α ^ i * β ^ (j + 1) *
        (1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ q) :=
    hmul (m := j) zero_le_one (Nat.cast_nonneg _) zero_le_one hqj (Nat.le_succ j)
      hch00 (ha₀₀ p q) (by simpa only [one_mul] using hc00)
  have htri :
      |((i - p + 2 : ℕ) * (i - p + 1 : ℕ) : ℝ) * a₂₀S p q * c (j - q) (i - p + 2) +
          ((j - q + 1 : ℕ) : ℝ) * a₀₁S p q * c (j - q + 1) (i - p) +
          ((i - p + 1 : ℕ) : ℝ) * a₁₀S p q * c (j - q) (i - p + 1) +
          a₀₀S p q * c (j - q) (i - p)| ≤
        |((i - p + 2 : ℕ) * (i - p + 1 : ℕ) : ℝ) * a₂₀S p q * c (j - q) (i - p + 2)| +
          |((j - q + 1 : ℕ) : ℝ) * a₀₁S p q * c (j - q + 1) (i - p)| +
          |((i - p + 1 : ℕ) : ℝ) * a₁₀S p q * c (j - q) (i - p + 1)| +
          |(1 : ℝ) * a₀₀S p q * c (j - q) (i - p)| := by
    rw [one_mul]
    linarith [abs_add_le
      (((i - p + 2 : ℕ) * (i - p + 1 : ℕ) : ℝ) * a₂₀S p q * c (j - q) (i - p + 2) +
        ((j - q + 1 : ℕ) : ℝ) * a₀₁S p q * c (j - q + 1) (i - p) +
        ((i - p + 1 : ℕ) : ℝ) * a₁₀S p q * c (j - q) (i - p + 1))
      (a₀₀S p q * c (j - q) (i - p)),
      abs_add_le
        (((i - p + 2 : ℕ) * (i - p + 1 : ℕ) : ℝ) * a₂₀S p q * c (j - q) (i - p + 2) +
          ((j - q + 1 : ℕ) : ℝ) * a₀₁S p q * c (j - q + 1) (i - p))
        (((i - p + 1 : ℕ) : ℝ) * a₁₀S p q * c (j - q) (i - p + 1)),
      abs_add_le
        (((i - p + 2 : ℕ) * (i - p + 1 : ℕ) : ℝ) * a₂₀S p q * c (j - q) (i - p + 2))
        (((j - q + 1 : ℕ) : ℝ) * a₀₁S p q * c (j - q + 1) (i - p))]
  calc
    _ ≤ D * (M * α ^ 2 * K * (Nat.choose (i + (j + 2)) i : ℝ) * α ^ i * β ^ (j + 1) *
          (1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ q) +
        D * (M * 1 * K * (Nat.choose (i + (j + 2)) i : ℝ) * α ^ i * β ^ (j + 1) *
          (1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ q) +
        D * (M * α * K * (Nat.choose (i + (j + 2)) i : ℝ) * α ^ i * β ^ (j + 1) *
          (1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ q) +
        D * (M * 1 * K * (Nat.choose (i + (j + 2)) i : ℝ) * α ^ i * β ^ (j + 1) *
          (1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ q) := htri.trans (by gcongr)
    _ = _ := by ring

lemma abs_bivCkCoeff_le {a₂₀S a₀₁S a₁₀S a₀₀S fS : ℕ → ℕ → ℝ} {φS ψS : ℕ → ℝ}
    {M K R α β : ℝ} (hM : 0 < M) (hK : 0 < K) (hR : 0 < R)
    (ha₂₀ : ∀ p q, |a₂₀S p q| ≤ M * R⁻¹ ^ p * R⁻¹ ^ q)
    (ha₀₁ : ∀ p q, |a₀₁S p q| ≤ M * R⁻¹ ^ p * R⁻¹ ^ q)
    (ha₁₀ : ∀ p q, |a₁₀S p q| ≤ M * R⁻¹ ^ p * R⁻¹ ^ q)
    (ha₀₀ : ∀ p q, |a₀₀S p q| ≤ M * R⁻¹ ^ p * R⁻¹ ^ q)
    (hf : ∀ i j, |fS i j| ≤ K * R⁻¹ ^ i * R⁻¹ ^ j)
    (hφ : ∀ i, |φS i| ≤ K * R⁻¹ ^ i) (hψ : ∀ i, |ψS i| ≤ K * R⁻¹ ^ i)
    (hα_one : 1 ≤ α) (hα_R : 2 * R⁻¹ ≤ α)
    (hβ_one : 1 ≤ β) (hβ_R : 2 * R⁻¹ ≤ β)
    (hβ_M : 8 * M * (α ^ 2 + α + 2) ≤ β) :
    ∀ j i, |bivCkCoeff a₂₀S a₀₁S a₁₀S a₀₀S fS φS ψS j i| ≤
      K * (Nat.choose (i + j) i : ℝ) * α ^ i * β ^ j := by
  have hRinv : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
  have hRα : R⁻¹ ≤ α := by linarith
  have hRβ : R⁻¹ ≤ β := by linarith
  intro j; induction j using Nat.strong_induction_on with
  | ind m ih =>
    intro i; match m with
    | 0 =>
      rw [bivCkCoeff_zero, add_zero, Nat.choose_self, Nat.cast_one, mul_one, pow_zero, mul_one]
      exact (hφ i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRinv hRα i) hK.le)
    | 1 =>
      rw [bivCkCoeff_one, pow_one]
      have hch : (1 : ℝ) ≤ (Nat.choose (i + 1) i : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos (Nat.le_succ i))
      calc
        |ψS i| ≤ K * R⁻¹ ^ i := hψ i
        _ ≤ K * α ^ i := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRinv hRα i) hK.le
        _ = K * 1 * α ^ i * 1 := by ring
        _ ≤ K * (Nat.choose (i + 1) i : ℝ) * α ^ i * β := by gcongr
    | j + 2 =>
      rw [bivCkCoeff_add_two]
      let D : ℝ := ((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ)
      have hD_pos : 0 < D := by dsimp [D]; positivity
      have hD_two : 2 ≤ D := by dsimp [D]; exact_mod_cast (by nlinarith : 2 ≤ (j + 2) * (j + 1))
      have hch_pos : (1 : ℝ) ≤ (Nat.choose (i + (j + 2)) i : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos (by omega))
      have hhalf_p : ∑ p ∈ Finset.range (i + 1), (1 / 2 : ℝ) ^ p ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        linarith [show ((1 / 2 : ℝ) ^ (i + 1) - 1) / (1 / 2 - 1) =
            2 - 2 * (1 / 2 : ℝ) ^ (i + 1) by ring,
          pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (i + 1)]
      have hhalf_q : ∑ q ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ q ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        linarith [show ((1 / 2 : ℝ) ^ (j + 1) - 1) / (1 / 2 - 1) =
            2 - 2 * (1 / 2 : ℝ) ^ (j + 1) by ring,
          pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (j + 1)]
      have hf_bd : 1 / D * |fS i j| ≤
          1 / 2 * (K * (Nat.choose (i + (j + 2)) i : ℝ) * α ^ i * β ^ (j + 2)) := by
        have h1D : 1 / D ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hD_two
        have hfij : |fS i j| ≤ K * R⁻¹ ^ i * R⁻¹ ^ j := hf i j
        have hβ2 : (1 : ℝ) ≤ β ^ 2 := one_le_pow₀ hβ_one
        calc
          1 / D * |fS i j| ≤ (1 / 2 : ℝ) * (K * R⁻¹ ^ i * R⁻¹ ^ j) := by gcongr
          _ ≤ (1 / 2 : ℝ) * (K * α ^ i * β ^ j) := by gcongr
          _ = (1 / 2 : ℝ) * (K * 1 * α ^ i * β ^ j * 1) := by ring
          _ ≤ (1 / 2 : ℝ) * (K * (Nat.choose (i + (j + 2)) i : ℝ) * α ^ i * β ^ j * β ^ 2) := by
            gcongr
          _ = 1 / 2 * (K * (Nat.choose (i + (j + 2)) i : ℝ) * α ^ i * β ^ (j + 2)) := by
            rw [pow_add]; ring
      let B : ℝ := M * (α ^ 2 + 1 + α + 1) * K * (Nat.choose (i + (j + 2)) i : ℝ) *
        α ^ i * β ^ (j + 1)
      let c := bivCkCoeff a₂₀S a₀₁S a₁₀S a₀₀S fS φS ψS
      have hconv_bd :
          1 / D * |∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
            (((i - p + 2 : ℕ) * (i - p + 1 : ℕ) : ℝ) * a₂₀S p q * c (j - q) (i - p + 2) +
              ((j - q + 1 : ℕ) : ℝ) * a₀₁S p q * c (j - q + 1) (i - p) +
              ((i - p + 1 : ℕ) : ℝ) * a₁₀S p q * c (j - q) (i - p + 1) +
              a₀₀S p q * c (j - q) (i - p))| ≤
            1 / 2 * (K * (Nat.choose (i + (j + 2)) i : ℝ) * α ^ i * β ^ (j + 2)) := by
        have h4M : 4 * M * (α ^ 2 + α + 2) ≤ 1 / 2 * β := by linarith
        calc
          1 / D * |∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), _|
              ≤ 1 / D * ∑ p ∈ Finset.range (i + 1), |∑ q ∈ Finset.range (j + 1), _| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ 1 / D * ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
                |((i - p + 2 : ℕ) * (i - p + 1 : ℕ) : ℝ) * a₂₀S p q * c (j - q) (i - p + 2) +
                  ((j - q + 1 : ℕ) : ℝ) * a₀₁S p q * c (j - q + 1) (i - p) +
                  ((i - p + 1 : ℕ) : ℝ) * a₁₀S p q * c (j - q) (i - p + 1) +
                  a₀₀S p q * c (j - q) (i - p)| :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun p _ ↦ Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ 1 / D * ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
                (D * (B * (1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ q)) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦
                  Finset.sum_le_sum fun q hq ↦ by
                    have hpi : p ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
                    have hqj : q ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
                    dsimp only [D, B, c]
                    simpa only [mul_assoc] using
                      abs_bivCkCoeff_step_term hM hK hR hα_one hα_R hβ_one hβ_R
                        ha₂₀ ha₀₁ ha₁₀ ha₀₀ hpi hqj
                        (ih (j - q) (by omega) (i - p + 2))
                        (ih (j - q + 1) (by omega) (i - p))
                        (ih (j - q) (by omega) (i - p + 1))
                        (ih (j - q) (by omega) (i - p))) (by positivity)
          _ = B * ((∑ p ∈ Finset.range (i + 1), (1 / 2 : ℝ) ^ p) *
                (∑ q ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ q)) := by
                have hsum_eq :
                    (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
                      D * (B * (1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ q)) =
                    D * (B * ((∑ p ∈ Finset.range (i + 1), (1 / 2 : ℝ) ^ p) *
                      (∑ q ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ q))) := by
                  calc
                    (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
                        D * (B * (1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ q))
                        = ∑ p ∈ Finset.range (i + 1),
                            (D * B * (1 / 2 : ℝ) ^ p) *
                              ∑ q ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ q :=
                          Finset.sum_congr rfl fun p _ ↦ by
                            rw [Finset.mul_sum]
                            exact Finset.sum_congr rfl fun q _ ↦ by ring
                    _ = (∑ p ∈ Finset.range (i + 1), D * B * (1 / 2 : ℝ) ^ p) *
                          (∑ q ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ q) :=
                          (Finset.sum_mul _ _ _).symm
                    _ = D * (B * ((∑ p ∈ Finset.range (i + 1), (1 / 2 : ℝ) ^ p) *
                          (∑ q ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ q))) := by
                          rw [← Finset.mul_sum]; ring
                rw [hsum_eq]; field_simp [hD_pos.ne']
          _ ≤ B * (2 * 2) := by
                have hB_nn : 0 ≤ B := by dsimp [B]; positivity
                gcongr
          _ = (4 * M * (α ^ 2 + α + 2)) *
                (K * (Nat.choose (i + (j + 2)) i : ℝ) * α ^ i * β ^ (j + 1)) := by
                dsimp [B]; ring
          _ ≤ (1 / 2 * β) * (K * (Nat.choose (i + (j + 2)) i : ℝ) * α ^ i * β ^ (j + 1)) := by
                gcongr
          _ = 1 / 2 * (K * (Nat.choose (i + (j + 2)) i : ℝ) * α ^ i * β ^ (j + 2)) := by
                rw [pow_succ]; ring
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hD_pos)]
      calc
        1 / D * |fS i j + _| ≤ 1 / D * (|fS i j| + |∑ p ∈ Finset.range (i + 1), _|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
        _ = 1 / D * |fS i j| + 1 / D * |∑ p ∈ Finset.range (i + 1), _| := by ring
        _ ≤ _ := by linarith

lemma abs_bivCkCoeff_geom_bound {c : ℕ → ℕ → ℝ} {K α β : ℝ}
    (hc : ∀ j i, |c j i| ≤ K * (Nat.choose (i + j) i : ℝ) * α ^ i * β ^ j) (hK : 0 ≤ K)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (j i : ℕ) :
    |c j i| ≤ K * (2 * α) ^ i * (2 * β) ^ j := by
  have hch : (Nat.choose (i + j) i : ℝ) ≤ (2 : ℝ) ^ (i + j) := by
    exact_mod_cast (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))).trans_eq (Nat.sum_range_choose (i + j))
  calc
    |c j i| ≤ K * (Nat.choose (i + j) i : ℝ) * α ^ i * β ^ j := hc j i
    _ ≤ K * (2 : ℝ) ^ (i + j) * α ^ i * β ^ j := by gcongr
    _ = K * (2 * α) ^ i * (2 * β) ^ j := by rw [pow_add, mul_pow, mul_pow]; ring

lemma summable_powerSeries_norm {f : ℕ → ℝ} {C A x₀ r x : ℝ}
    (hC : 0 ≤ C) (hA : 0 < A) (hf : ∀ n, |f n| ≤ C * A ^ n)
    (hr : r * A < 1) (hx : |x - x₀| < r) :
    Summable fun n : ℕ ↦ ‖f n * (x - x₀) ^ n‖ := by
  have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg _) hx
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (mul_nonneg hr_pos.le hA.le) hr).mul_left C)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    |f n| * |x - x₀| ^ n ≤ (C * A ^ n) * r ^ n := by gcongr; exact hf n
    _ = C * (r * A) ^ n := by rw [mul_pow]; ring

lemma abs_tsum_le_of_norm_le_geom {g : ℕ → ℝ} {C q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 1)
    (hg : ∀ n, ‖g n‖ ≤ C * q ^ n) : |∑' n : ℕ, g n| ≤ C * (1 - q)⁻¹ := by
  have hmaj := (hasSum_geometric_of_lt_one hq₀ hq).mul_left C
  have hs : Summable fun n : ℕ ↦ ‖g n‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg hmaj.summable
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hg hmaj.summable).trans_eq hmaj.tsum_eq)

lemma abs_tsum_powerSeries_le {f : ℕ → ℝ} {C A t r : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hf : ∀ n, |f n| ≤ C * A ^ n) (ht : |t| ≤ r) (hrA : r * A ≤ 1 / 2) :
    |∑' n : ℕ, f n * t ^ n| ≤ 2 * C := by
  have h := abs_tsum_le_of_norm_le_geom (g := fun n ↦ f n * t ^ n)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      calc
        |f n| * |t| ^ n ≤ (C * A ^ n) * r ^ n := by gcongr; exact hf n
        _ = C * (r * A) ^ n := by rw [mul_pow]; ring
        _ ≤ C * (1 / 2 : ℝ) ^ n := by gcongr; exact mul_nonneg (abs_nonneg t |>.trans ht) hA
  nlinarith

lemma deriv_eq_powerSeries_of_eqOn {F : ℝ → ℝ} {f : ℕ → ℝ} {C A x₀ r x : ℝ}
    (hC : 0 ≤ C) (hA : 0 < A) (hr_pos : 0 < r) (hf : ∀ n, |f n| ≤ C * A ^ n)
    (hr : 2 * r * A < 1) (hx : x ∈ Ioo (x₀ - r) (x₀ + r))
    (hF : ∀ y ∈ Ioo (x₀ - r) (x₀ + r), F y = ∑' n : ℕ, f n * (y - x₀) ^ n) :
    deriv F x = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * f (n + 1) * (x - x₀) ^ n := by
  let u : ℕ → ℝ := fun n ↦ if n = 0 then 0 else C * A * (2 * r * A) ^ (n - 1)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u] using (summable_geometric_of_lt_one (by positivity) hr).mul_left (C * A)
  let g' : ℕ → ℝ → ℝ := fun n y ↦ if n = 0 then 0 else (n : ℝ) * f n * (y - x₀) ^ (n - 1)
  have hg : ∀ n : ℕ, ∀ y ∈ Ioo (x₀ - r) (x₀ + r),
      HasDerivAt (fun t ↦ f n * (t - x₀) ^ n) (g' n y) y := fun n y _ ↦ by
    cases n with
    | zero => simpa [g'] using hasDerivAt_const y (f 0)
    | succ k =>
      simpa [g', mul_assoc, mul_left_comm, mul_comm] using
        (((hasDerivAt_id y).sub_const x₀).pow (k + 1)).const_mul (f (k + 1))
  have hg' : ∀ n : ℕ, ∀ y ∈ Ioo (x₀ - r) (x₀ + r), ‖g' n y‖ ≤ u n := fun n y hy ↦ by
    cases n with
    | zero => simp [g', u]
    | succ k =>
      simp only [g', u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
      have hy_abs : |y - x₀| ≤ r := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast Nat.succ_le_of_lt k.lt_two_pow_self
      calc
        ((k + 1 : ℕ) : ℝ) * |f (k + 1)| * |y - x₀| ^ k
            ≤ (2 : ℝ) ^ k * (C * A ^ (k + 1)) * r ^ k := by gcongr; exact hf (k + 1)
        _ = C * A * (2 * r * A) ^ k := by rw [pow_succ, mul_pow, mul_pow]; ring
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg'
    (⟨by linarith, by linarith⟩ : x₀ ∈ Ioo (x₀ - r) (x₀ + r))
    (summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [zero_pow (show n ≠ 0 by simpa using hn)]) hx
  have hshift : (∑' n : ℕ, g' n x) =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * f (n + 1) * (x - x₀) ^ n := by
    rw [(.of_norm_bounded hu fun n ↦ hg' n x hx : Summable fun n ↦ g' n x).tsum_eq_zero_add]
    simp [g']
  rw [hshift] at htsum
  exact (Filter.EventuallyEq.deriv_eq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) hF)).trans htsum.deriv

lemma pow_two_shift_mul_le {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (2 * C * (2 * A) ^ (n + 1)) ≤ (4 * C * A) * (4 * A) ^ n := by
  have hn : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.succ_le_of_lt n.lt_two_pow_self
  calc
    ((n + 1 : ℕ) : ℝ) * (2 * C * (2 * A) ^ (n + 1))
        ≤ (2 : ℝ) ^ n * (2 * C * (2 * A) ^ (n + 1)) := by gcongr
    _ = (4 * C * A) * ((2 : ℝ) ^ n * (2 * A) ^ n) := by rw [pow_succ]; ring
    _ = (4 * C * A) * (4 * A) ^ n := by rw [← mul_pow]; congr 2; ring

lemma ck_deriv_shift_bound {F : ℕ → ℝ} {C A : ℝ}
    (hF : ∀ n, |F n| ≤ C * A ^ n) (_hC : 0 ≤ C) (_hA : 0 ≤ A) (n : ℕ) :
    |((n + 1 : ℕ) : ℝ) * F (n + 1)| ≤ (C * A) * (2 * A) ^ n := by
  have hn : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.succ_le_of_lt n.lt_two_pow_self
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    ((n + 1 : ℕ) : ℝ) * |F (n + 1)| ≤ (2 : ℝ) ^ n * (C * A ^ (n + 1)) := by gcongr; exact hF (n + 1)
    _ = (C * A) * (2 * A) ^ n := by rw [pow_succ, mul_pow]; ring

lemma ck_second_deriv_shift_bound {F : ℕ → ℝ} {C A : ℝ}
    (hF : ∀ n, |F n| ≤ C * A ^ n) (_hC : 0 ≤ C) (_hA : 0 ≤ A) (n : ℕ) :
    |((n + 2 : ℕ) * (n + 1 : ℕ) : ℝ) * F (n + 2)| ≤ (2 * C * A ^ 2) * (4 * A) ^ n := by
  have hn1 : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.succ_le_of_lt n.lt_two_pow_self
  have hn2 : ((n + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    exact_mod_cast Nat.succ_le_of_lt (n + 1).lt_two_pow_self
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc
    ((n + 2 : ℕ) * (n + 1 : ℕ) : ℝ) * |F (n + 2)|
        ≤ ((2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n) * (C * A ^ (n + 2)) := by gcongr; exact hF (n + 2)
    _ = (2 * C * A ^ 2) * ((2 : ℝ) ^ n * (2 : ℝ) ^ n * A ^ n) := by rw [pow_succ, pow_add]; ring
    _ = (2 * C * A ^ 2) * (4 * A) ^ n := by rw [← mul_pow, ← mul_pow]; congr 2; ring

private lemma cauchyProd_term_eq (f g : ℕ → ℝ) (y : ℝ) (j : ℕ) :
    (∑ k ∈ Finset.range (j + 1), (f k * y ^ k) * (g (j - k) * y ^ (j - k))) =
      (∑ k ∈ Finset.range (j + 1), f k * g (j - k)) * y ^ j := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  calc
    (f k * y ^ k) * (g (j - k) * y ^ (j - k))
        = (f k * g (j - k)) * (y ^ k * y ^ (j - k)) := by ring
    _ = (f k * g (j - k)) * y ^ j := by
          rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

private lemma tsum_mul_tsum_powerSeries {f g : ℕ → ℝ} {y : ℝ}
    (hf : Summable fun n : ℕ ↦ ‖f n * y ^ n‖) (hg : Summable fun n : ℕ ↦ ‖g n * y ^ n‖) :
    (∑' k : ℕ, f k * y ^ k) * (∑' m : ℕ, g m * y ^ m) =
      ∑' j : ℕ, (∑ k ∈ Finset.range (j + 1), f k * g (j - k)) * y ^ j := by
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf hg]
  exact tsum_congr (cauchyProd_term_eq f g y)

private lemma summable_cauchyProd_powerSeries {f g : ℕ → ℝ} {y : ℝ}
    (hf : Summable fun n : ℕ ↦ ‖f n * y ^ n‖) (hg : Summable fun n : ℕ ↦ ‖g n * y ^ n‖) :
    Summable fun j : ℕ ↦ (∑ k ∈ Finset.range (j + 1), f k * g (j - k)) * y ^ j :=
  (summable_norm_sum_mul_range_of_summable_norm hf hg).of_norm.congr (cauchyProd_term_eq f g y)

private def finTwoNatEquiv : (Fin 2 → ℕ) ≃ ℕ × ℕ where
  toFun m := (m 0, m 1)
  invFun q := ![q.1, q.2]
  left_inv m := by ext k; fin_cases k <;> rfl
  right_inv q := by cases q; rfl

lemma analyticOnNhd_bivariate_tsum {c : ℕ → ℕ → ℝ} {K α β s₀ t₀ r₁ r₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hr₁ : r₁ < (2 * α)⁻¹) (hr₂ : r₂ < (2 * β)⁻¹)
    (hc : ∀ j i, |c j i| ≤ K * (2 * α) ^ i * (2 * β) ^ j) :
    AnalyticOnNhd ℝ
      (fun p : ℝ × ℝ ↦ ∑' q : ℕ × ℕ, c q.2 q.1 * (p.1 - s₀) ^ q.1 * (p.2 - t₀) ^ q.2)
      (Ioo (s₀ - r₁) (s₀ + r₁) ×ˢ Ioo (t₀ - r₂) (t₀ + r₂)) := by
  let cC : (Fin 2 → ℕ) → ℂ := fun m ↦ ((c (m 1) (m 0) : ℝ) : ℂ)
  let w : Fin 2 → ℂ := ![(((2 * α)⁻¹ : ℝ) : ℂ), (((2 * β)⁻¹ : ℝ) : ℂ)]
  have hw_bound : ∀ m : Fin 2 → ℕ, ‖(∏ k : Fin 2, w k ^ m k) • cC m‖ ≤ K := fun m ↦ by
    rw [norm_smul, Fin.prod_univ_two, norm_mul, norm_pow, norm_pow]; dsimp [w, cC]
    simp only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * α)),
      abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * β))]
    calc
      (2 * α)⁻¹ ^ m 0 * (2 * β)⁻¹ ^ m 1 * |c (m 1) (m 0)|
          ≤ (2 * α)⁻¹ ^ m 0 * (2 * β)⁻¹ ^ m 1 * (K * (2 * α) ^ m 0 * (2 * β) ^ m 1) := by
            gcongr; exact hc (m 1) (m 0)
      _ = K * ((2 * α)⁻¹ ^ m 0 * (2 * α) ^ m 0) * ((2 * β)⁻¹ ^ m 1 * (2 * β) ^ m 1) := by ring
      _ = K := by
            rw [← mul_pow, ← mul_pow, inv_mul_cancel₀ (by positivity),
              inv_mul_cancel₀ (by positivity)]; simp
  have hFC := (Complex.analyticOnNhd_monomial_tsum_of_norm_smul_le hw_bound).restrictScalars
    (𝕜 := ℝ)
  let L : ℝ × ℝ →L[ℝ] (Fin 2 → ℂ) := ContinuousLinearMap.pi
    ![Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ),
      Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)]
  let embed : ℝ × ℝ → (Fin 2 → ℂ) := fun p ↦ L (p - (s₀, t₀))
  have hembed_lt : ∀ p ∈ Ioo (s₀ - r₁) (s₀ + r₁) ×ˢ Ioo (t₀ - r₂) (t₀ + r₂),
      ∀ k : Fin 2, ‖embed p k‖ < ‖w k‖ := fun p hp k ↦ by
    fin_cases k
    · change ‖((p.1 - s₀ : ℝ) : ℂ)‖ < ‖(((2 * α)⁻¹ : ℝ) : ℂ)‖
      simp only [Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * α))]
      exact (abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩).trans hr₁
    · change ‖((p.2 - t₀ : ℝ) : ℂ)‖ < ‖(((2 * β)⁻¹ : ℝ) : ℂ)‖
      simp only [Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * β))]
      exact (abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩).trans hr₂
  have hcomp_an : AnalyticOnNhd ℝ
      (fun p : ℝ × ℝ ↦ Complex.reCLM (∑' m : Fin 2 → ℕ, (∏ k : Fin 2, embed p k ^ m k) • cC m))
      (Ioo (s₀ - r₁) (s₀ + r₁) ×ˢ Ioo (t₀ - r₂) (t₀ + r₂)) := fun p hp ↦
    (Complex.reCLM.analyticAt _).comp
      ((hFC (embed p) fun k _ ↦ by
        rw [Metric.mem_ball, dist_zero_right]; exact hembed_lt p hp k).comp
        ((L.analyticAt _).comp (analyticAt_id.sub analyticAt_const)))
  refine hcomp_an.congr (isOpen_Ioo.prod isOpen_Ioo) fun p hp ↦ ?_
  have hterm : ∀ m : Fin 2 → ℕ, (∏ k : Fin 2, embed p k ^ m k) • cC m =
      Complex.ofRealCLM (c (m 1) (m 0) * (p.1 - s₀) ^ m 0 * (p.2 - t₀) ^ m 1) := fun m ↦ by
    rw [Fin.prod_univ_two]
    change (((p.1 - s₀ : ℝ) : ℂ) ^ m 0 * ((p.2 - t₀ : ℝ) : ℂ) ^ m 1) *
        ((c (m 1) (m 0) : ℝ) : ℂ) =
      ((c (m 1) (m 0) * (p.1 - s₀) ^ m 0 * (p.2 - t₀) ^ m 1 : ℝ) : ℂ)
    push_cast; ring
  simp_rw [hterm]
  have hsum_real : Summable fun m : Fin 2 → ℕ ↦
      c (m 1) (m 0) * (p.1 - s₀) ^ m 0 * (p.2 - t₀) ^ m 1 :=
    Summable.of_norm ((Complex.summable_norm_monomial_of_norm_smul_le hw_bound
      (hembed_lt p hp)).congr fun m ↦ by rw [hterm m]; exact Complex.norm_real _)
  rw [← Complex.ofRealCLM.map_tsum hsum_real]
  exact (Complex.ofReal_re _).trans (finTwoNatEquiv.tsum_eq
    fun q : ℕ × ℕ ↦ c q.2 q.1 * (p.1 - s₀) ^ q.1 * (p.2 - t₀) ^ q.2)

lemma biv_fst_deriv_eq {c : ℕ → ℕ → ℝ} {K α β s₀ t₀ r₁ r₂ s t : ℝ}
    (hK : 0 < K) (hα : 0 < α) (hβ : 0 < β) (hr₁ : 0 < r₁)
    (hr₁_2α : r₁ * (2 * α) = 1 / 32) (hr₂_2β : r₂ * (2 * β) = 1 / 32)
    (hc : ∀ j i, |c j i| ≤ K * (2 * α) ^ i * (2 * β) ^ j)
    (hs : s ∈ Ioo (s₀ - r₁) (s₀ + r₁)) (ht : t ∈ Ioo (t₀ - r₂) (t₀ + r₂))
    (hu_eq_H : ∀ x ∈ Ioo (s₀ - r₁) (s₀ + r₁),
      (∑' q : ℕ × ℕ, c q.2 q.1 * (x - s₀) ^ q.1 * (t - t₀) ^ q.2) =
        ∑' i : ℕ, (∑' j : ℕ, c j i * (t - t₀) ^ j) * (x - s₀) ^ i) :
    let u : ℝ × ℝ → ℝ := fun p ↦ ∑' q : ℕ × ℕ, c q.2 q.1 * (p.1 - s₀) ^ q.1 * (p.2 - t₀) ^ q.2
    let G₁ : ℕ → ℝ := fun j ↦ ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * c j (i + 1) * (s - s₀) ^ i
    let G₂ : ℕ → ℝ := fun j ↦
      ∑' i : ℕ, ((i + 2 : ℕ) * (i + 1 : ℕ) : ℝ) * c j (i + 2) * (s - s₀) ^ i
    partialFst u (s, t) = ∑' j : ℕ, G₁ j * (t - t₀) ^ j ∧
      partialFst (partialFst u) (s, t) = ∑' j : ℕ, G₂ j * (t - t₀) ^ j := by
  intro u G₁ G₂
  let H : ℕ → ℝ := fun i ↦ ∑' j : ℕ, c j i * (t - t₀) ^ j
  have ht_abs : |t - t₀| ≤ r₂ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hs_abs : |s - s₀| ≤ r₁ := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hH_bd : ∀ i, |H i| ≤ (2 * K) * (2 * α) ^ i := fun i ↦ by
    have := abs_tsum_powerSeries_le (by positivity : 0 ≤ K * (2 * α) ^ i) (by positivity)
      (fun j ↦ hc j i) ht_abs (by linarith [hr₂_2β])
    linarith
  have hH1_bd : ∀ i, |((i + 1 : ℕ) : ℝ) * H (i + 1)| ≤ (4 * K * α) * (4 * α) ^ i := fun i ↦ by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hH_bd (i + 1)) (Nat.cast_nonneg _)).trans
      (pow_two_shift_mul_le hK.le hα.le i)
  have hpfst : ∀ x ∈ Ioo (s₀ - r₁) (s₀ + r₁),
      partialFst u (x, t) = ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * H (i + 1) * (x - s₀) ^ i := fun x hx ↦
    deriv_eq_powerSeries_of_eqOn (by positivity) (by positivity) hr₁ hH_bd (by linarith [hr₁_2α])
      hx hu_eq_H
  have hsum1 : Summable fun q : ℕ × ℕ ↦
      ((q.1 + 1 : ℕ) : ℝ) * c q.2 (q.1 + 1) * (s - s₀) ^ q.1 * (t - t₀) ^ q.2 := by
    refine Summable.of_norm_bounded (summable_prod_geometric (C := 2 * K * α)
      (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 32)
      (by norm_num)) fun q ↦ ?_
    have hbd := ck_deriv_shift_bound (C := K * (2 * β) ^ q.2) (A := 2 * α)
      (fun i ↦ (hc q.2 i).trans_eq (by ring)) (by positivity) (by positivity) q.1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow]
    calc
      |((q.1 + 1 : ℕ) : ℝ) * c q.2 (q.1 + 1)| * |s - s₀| ^ q.1 * |t - t₀| ^ q.2
          ≤ ((K * (2 * β) ^ q.2 * (2 * α)) * (2 * (2 * α)) ^ q.1) * r₁ ^ q.1 * r₂ ^ q.2 := by
            gcongr
      _ = 2 * K * α * (r₁ * (4 * α)) ^ q.1 * (r₂ * (2 * β)) ^ q.2 := by
            rw [show (2 * (2 * α) : ℝ) = 4 * α by ring, mul_pow, mul_pow]; ring
      _ = 2 * K * α * (1 / 16 : ℝ) ^ q.1 * (1 / 32 : ℝ) ^ q.2 := by
            rw [show r₁ * (4 * α) = 2 * (r₁ * (2 * α)) by ring, hr₁_2α, hr₂_2β]; norm_num
  have hsum2 : Summable fun q : ℕ × ℕ ↦
      ((q.1 + 2 : ℕ) * (q.1 + 1 : ℕ) : ℝ) * c q.2 (q.1 + 2) * (s - s₀) ^ q.1 *
        (t - t₀) ^ q.2 := by
    refine Summable.of_norm_bounded (summable_prod_geometric (C := 2 * K * (2 * α) ^ 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 32)
      (by norm_num)) fun q ↦ ?_
    have hbd := ck_second_deriv_shift_bound (C := K * (2 * β) ^ q.2) (A := 2 * α)
      (fun i ↦ (hc q.2 i).trans_eq (by ring)) (by positivity) (by positivity) q.1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow]
    calc
      |((q.1 + 2 : ℕ) * (q.1 + 1 : ℕ) : ℝ) * c q.2 (q.1 + 2)| * |s - s₀| ^ q.1 * |t - t₀| ^ q.2
          ≤ ((2 * (K * (2 * β) ^ q.2) * (2 * α) ^ 2) * (4 * (2 * α)) ^ q.1) *
              r₁ ^ q.1 * r₂ ^ q.2 := by
            gcongr
      _ = 2 * K * (2 * α) ^ 2 * (r₁ * (8 * α)) ^ q.1 * (r₂ * (2 * β)) ^ q.2 := by
            rw [show (4 * (2 * α) : ℝ) = 8 * α by ring, mul_pow, mul_pow]; ring
      _ = 2 * K * (2 * α) ^ 2 * (1 / 8 : ℝ) ^ q.1 * (1 / 32 : ℝ) ^ q.2 := by
            rw [show r₁ * (8 * α) = 4 * (r₁ * (2 * α)) by ring, hr₁_2α, hr₂_2β]; norm_num
  constructor
  · rw [hpfst s hs, show (∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * H (i + 1) * (s - s₀) ^ i) =
        ∑' i : ℕ, ∑' j : ℕ,
          ((i + 1 : ℕ) : ℝ) * c j (i + 1) * (s - s₀) ^ i * (t - t₀) ^ j from
      tsum_congr fun i ↦ by
        dsimp [H]
        rw [show ((i + 1 : ℕ) : ℝ) * (∑' j : ℕ, c j (i + 1) * (t - t₀) ^ j) * (s - s₀) ^ i =
            (((i + 1 : ℕ) : ℝ) * (s - s₀) ^ i) * ∑' j : ℕ, c j (i + 1) * (t - t₀) ^ j by ring,
          ← tsum_mul_left]
        exact tsum_congr fun _ ↦ by ring, tsum_comm_of_summable hsum1]
    exact tsum_congr fun _ ↦ by dsimp [G₁]; rw [tsum_mul_right]
  · rw [partialFst_def, deriv_eq_powerSeries_of_eqOn (by positivity) (by positivity) hr₁ hH1_bd
      (by linarith [hr₁_2α]) hs hpfst]
    rw [show (∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * (((i + 1 + 1 : ℕ) : ℝ) * H (i + 1 + 1)) *
        (s - s₀) ^ i) =
        ∑' i : ℕ, ∑' j : ℕ,
          ((i + 2 : ℕ) * (i + 1 : ℕ) : ℝ) * c j (i + 2) * (s - s₀) ^ i * (t - t₀) ^ j from
      tsum_congr fun i ↦ by
        dsimp [H]
        have hre : ((i + 1 : ℕ) : ℝ) * (((i + 1 + 1 : ℕ) : ℝ) *
            ∑' j : ℕ, c j (i + 1 + 1) * (t - t₀) ^ j) * (s - s₀) ^ i =
            (((i + 2 : ℕ) * (i + 1 : ℕ) : ℝ) * (s - s₀) ^ i) *
              ∑' j : ℕ, c j (i + 2) * (t - t₀) ^ j := by push_cast; ring
        rw [hre, ← tsum_mul_left]
        exact tsum_congr fun _ ↦ by push_cast; ring, tsum_comm_of_summable hsum2]
    exact tsum_congr fun _ ↦ by dsimp [G₂]; rw [tsum_mul_right]

private lemma tsum_cauchyProd_bivar {A B : ℕ → ℕ → ℝ} {s₀ r₁ s : ℝ} {C₁ C₂ L₁ L₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hL₁ : 0 < L₁) (hL₂ : 0 ≤ L₂) (hr₁_pos : 0 < r₁)
    (hr₁L : r₁ * (2 * L₁) < 1) (hs_abs : |s - s₀| ≤ r₁)
    (hA : ∀ i j, |A i j| ≤ C₁ * L₁ ^ i * L₂ ^ j)
    (hB : ∀ i j, |B i j| ≤ C₂ * L₁ ^ i * L₂ ^ j) (p q : ℕ) :
    (∑' a : ℕ, A a p * (s - s₀) ^ a) * (∑' b : ℕ, B b q * (s - s₀) ^ b) =
      ∑' i : ℕ, (∑ k ∈ Finset.range (i + 1), A k p * B (i - k) q) * (s - s₀) ^ i := by
  have hr₁L₁ : r₁ * L₁ < 1 := by nlinarith
  have h1 : Summable fun a : ℕ ↦ ‖A a p * (s - s₀) ^ a‖ := by
    refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ ?_)
      ((summable_geometric_of_lt_one (mul_nonneg hr₁_pos.le hL₁.le) hr₁L₁).mul_left
        (C₁ * L₂ ^ p))
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hAa := hA a p
    calc
      |A a p| * |s - s₀| ^ a ≤ (C₁ * L₁ ^ a * L₂ ^ p) * r₁ ^ a := by gcongr
      _ = (C₁ * L₂ ^ p) * (r₁ * L₁) ^ a := by rw [mul_pow]; ring
  have h2 : Summable fun b : ℕ ↦ ‖B b q * (s - s₀) ^ b‖ := by
    refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun b ↦ ?_)
      ((summable_geometric_of_lt_one (mul_nonneg hr₁_pos.le hL₁.le) hr₁L₁).mul_left
        (C₂ * L₂ ^ q))
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hBb := hB b q
    calc
      |B b q| * |s - s₀| ^ b ≤ (C₂ * L₁ ^ b * L₂ ^ q) * r₁ ^ b := by gcongr
      _ = (C₂ * L₂ ^ q) * (r₁ * L₁) ^ b := by rw [mul_pow]; ring
  exact tsum_mul_tsum_powerSeries h1 h2

private lemma summable_bivar_conv_row {A B : ℕ → ℕ → ℝ} {s₀ r₁ s C₁ C₂ L₁ L₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hL₁ : 0 < L₁) (hL₂ : 0 ≤ L₂)
    (hr₁_pos : 0 < r₁) (hr₁L : r₁ * (2 * L₁) < 1) (hs_abs : |s - s₀| ≤ r₁)
    (hA : ∀ i j, |A i j| ≤ C₁ * L₁ ^ i * L₂ ^ j)
    (hB : ∀ i j, |B i j| ≤ C₂ * L₁ ^ i * L₂ ^ j) (j q : ℕ) (hqj : q ≤ j) :
    Summable fun i : ℕ ↦
      (∑ p ∈ Finset.range (i + 1), A p q * B (i - p) (j - q)) * (s - s₀) ^ i := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (mul_nonneg hr₁_pos.le (by positivity)) hr₁L).mul_left
      (C₁ * C₂ * L₂ ^ j)) fun i ↦ ?_
  have hi_le : ((i + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ i := by
    exact_mod_cast Nat.succ_le_of_lt i.lt_two_pow_self
  have hsum_abs : |∑ p ∈ Finset.range (i + 1), A p q * B (i - p) (j - q)| ≤
      ((i + 1 : ℕ) : ℝ) * (C₁ * C₂ * L₁ ^ i * L₂ ^ j) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun p hp ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hpi : p ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hAp := hA p q
    have hBp := hB (i - p) (j - q)
    rw [abs_mul]
    calc
      |A p q| * |B (i - p) (j - q)|
          ≤ (C₁ * L₁ ^ p * L₂ ^ q) * (C₂ * L₁ ^ (i - p) * L₂ ^ (j - q)) := by gcongr
      _ = C₁ * C₂ * (L₁ ^ p * L₁ ^ (i - p)) * (L₂ ^ q * L₂ ^ (j - q)) := by ring
      _ = C₁ * C₂ * L₁ ^ i * L₂ ^ j := by
            rw [← pow_add, ← pow_add, Nat.add_sub_of_le hpi, Nat.add_sub_of_le hqj]
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    |∑ p ∈ Finset.range (i + 1), A p q * B (i - p) (j - q)| * |s - s₀| ^ i
        ≤ ((2 : ℝ) ^ i * (C₁ * C₂ * L₁ ^ i * L₂ ^ j)) * r₁ ^ i := by
          gcongr; exact hsum_abs.trans (mul_le_mul_of_nonneg_right hi_le (by positivity))
    _ = (C₁ * C₂ * L₂ ^ j) * (r₁ * (2 * L₁)) ^ i := by rw [mul_pow, mul_pow]; ring

private lemma abs_bivar_slice_le {A : ℕ → ℕ → ℝ} {s₀ r₁ s C₁ L₁ L₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hL₁ : 0 < L₁) (hL₂ : 0 ≤ L₂) (hr₁_pos : 0 < r₁)
    (hr₁L₁ : r₁ * L₁ < 1) (hs_abs : |s - s₀| ≤ r₁)
    (hA : ∀ i j, |A i j| ≤ C₁ * L₁ ^ i * L₂ ^ j) (q : ℕ) :
    |∑' p : ℕ, A p q * (s - s₀) ^ p| ≤ C₁ * (1 - r₁ * L₁)⁻¹ * L₂ ^ q := by
  have hbd : ∀ p, ‖A p q * (s - s₀) ^ p‖ ≤ (C₁ * L₂ ^ q) * (r₁ * L₁) ^ p := fun p ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hAp := hA p q
    calc
      |A p q| * |s - s₀| ^ p ≤ (C₁ * L₁ ^ p * L₂ ^ q) * r₁ ^ p := by gcongr
      _ = (C₁ * L₂ ^ q) * (r₁ * L₁) ^ p := by rw [mul_pow]; ring
  exact (abs_tsum_le_of_norm_le_geom (mul_nonneg hr₁_pos.le hL₁.le) hr₁L₁ hbd).trans_eq (by ring)

private lemma summable_bivar_t_slice {A : ℕ → ℕ → ℝ} {s₀ t₀ r₁ r₂ s t C₁ L₁ L₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hr₁_pos : 0 < r₁) (hr₁L₁ : r₁ * L₁ < 1) (hr₂L₂ : r₂ * L₂ < 1)
    (hs_abs : |s - s₀| ≤ r₁) (ht_abs : |t - t₀| < r₂)
    (hA : ∀ i j, |A i j| ≤ C₁ * L₁ ^ i * L₂ ^ j) :
    Summable fun q : ℕ ↦ ‖(∑' p : ℕ, A p q * (s - s₀) ^ p) * (t - t₀) ^ q‖ :=
  summable_powerSeries_norm (mul_nonneg hC₁ (inv_nonneg.mpr (by linarith))) hL₂
    (abs_bivar_slice_le hC₁ hL₁ hL₂.le hr₁_pos hr₁L₁ hs_abs hA) hr₂L₂ ht_abs

private lemma cauchyProd_bivar_row_eq {A B : ℕ → ℕ → ℝ} {s₀ r₁ s C₁ C₂ L₁ L₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hL₁ : 0 < L₁) (hL₂ : 0 ≤ L₂)
    (hr₁_pos : 0 < r₁) (hr₁L : r₁ * (2 * L₁) < 1) (hs_abs : |s - s₀| ≤ r₁)
    (hA : ∀ i j, |A i j| ≤ C₁ * L₁ ^ i * L₂ ^ j)
    (hB : ∀ i j, |B i j| ≤ C₂ * L₁ ^ i * L₂ ^ j) (j : ℕ) :
    ∑ q ∈ Finset.range (j + 1),
        (∑' p : ℕ, A p q * (s - s₀) ^ p) * (∑' n : ℕ, B n (j - q) * (s - s₀) ^ n) =
      ∑' i : ℕ, (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
        A p q * B (i - p) (j - q)) * (s - s₀) ^ i := by
  have hterm : ∀ q ∈ Finset.range (j + 1),
      Summable fun i : ℕ ↦
        (∑ p ∈ Finset.range (i + 1), A p q * B (i - p) (j - q)) * (s - s₀) ^ i := fun q hq ↦
    summable_bivar_conv_row hC₁ hC₂ hL₁ hL₂ hr₁_pos hr₁L hs_abs hA hB j q
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))
  calc
    ∑ q ∈ Finset.range (j + 1),
        (∑' p : ℕ, A p q * (s - s₀) ^ p) * (∑' n : ℕ, B n (j - q) * (s - s₀) ^ n)
        = ∑ q ∈ Finset.range (j + 1),
            ∑' i : ℕ, (∑ p ∈ Finset.range (i + 1), A p q * B (i - p) (j - q)) * (s - s₀) ^ i :=
          Finset.sum_congr rfl fun q _ ↦
            tsum_cauchyProd_bivar hC₁ hC₂ hL₁ hL₂ hr₁_pos hr₁L hs_abs hA hB q (j - q)
    _ = ∑' i : ℕ, ∑ q ∈ Finset.range (j + 1),
          (∑ p ∈ Finset.range (i + 1), A p q * B (i - p) (j - q)) * (s - s₀) ^ i :=
          (Summable.tsum_finsetSum hterm).symm
    _ = ∑' i : ℕ, (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
          A p q * B (i - p) (j - q)) * (s - s₀) ^ i :=
          tsum_congr fun i ↦ by rw [← Finset.sum_mul, Finset.sum_comm]

lemma summable_bivar_product_series {A B : ℕ → ℕ → ℝ} {s₀ t₀ r₁ r₂ s t C₁ C₂ L₁ L₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hr₁L : r₁ * (2 * L₁) < 1) (hr₂L : r₂ * (2 * L₂) < 1)
    (hs_abs : |s - s₀| < r₁) (ht_abs : |t - t₀| < r₂)
    (hA : ∀ i j, |A i j| ≤ C₁ * L₁ ^ i * L₂ ^ j)
    (hB : ∀ i j, |B i j| ≤ C₂ * L₁ ^ i * L₂ ^ j) :
    (∑' q : ℕ, (∑' p : ℕ, A p q * (s - s₀) ^ p) * (t - t₀) ^ q) *
      (∑' m : ℕ, (∑' n : ℕ, B n m * (s - s₀) ^ n) * (t - t₀) ^ m) =
    ∑' j : ℕ, (∑' i : ℕ,
      (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), A p q * B (i - p) (j - q)) *
        (s - s₀) ^ i) * (t - t₀) ^ j := by
  have hr₁_pos : 0 < r₁ := lt_of_le_of_lt (abs_nonneg _) hs_abs
  have hr₂_pos : 0 < r₂ := lt_of_le_of_lt (abs_nonneg _) ht_abs
  have hr₁L₁ : r₁ * L₁ < 1 := by nlinarith
  have hr₂L₂ : r₂ * L₂ < 1 := by nlinarith
  have hsum_A := summable_bivar_t_slice hC₁ hL₁ hL₂ hr₁_pos hr₁L₁ hr₂L₂ hs_abs.le ht_abs hA
  have hsum_B := summable_bivar_t_slice hC₂ hL₁ hL₂ hr₁_pos hr₁L₁ hr₂L₂ hs_abs.le ht_abs hB
  rw [tsum_mul_tsum_powerSeries hsum_A hsum_B]
  exact tsum_congr fun j ↦ congrArg (· * (t - t₀) ^ j)
    (cauchyProd_bivar_row_eq hC₁ hC₂ hL₁ hL₂.le hr₁_pos hr₁L hs_abs.le hA hB j)

lemma biv_product_summable_t {A B : ℕ → ℕ → ℝ} {s₀ t₀ r₁ r₂ s t C₁ C₂ L₁ L₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hr₁L : r₁ * (2 * L₁) < 1) (hr₂L : r₂ * (2 * L₂) < 1)
    (hs_abs : |s - s₀| < r₁) (ht_abs : |t - t₀| < r₂)
    (hA : ∀ i j, |A i j| ≤ C₁ * L₁ ^ i * L₂ ^ j)
    (hB : ∀ i j, |B i j| ≤ C₂ * L₁ ^ i * L₂ ^ j) :
    Summable fun j : ℕ ↦ (∑' i : ℕ,
      (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1), A p q * B (i - p) (j - q)) *
        (s - s₀) ^ i) * (t - t₀) ^ j := by
  have hr₁_pos : 0 < r₁ := lt_of_le_of_lt (abs_nonneg _) hs_abs
  have hr₂_pos : 0 < r₂ := lt_of_le_of_lt (abs_nonneg _) ht_abs
  have hr₁L₁ : r₁ * L₁ < 1 := by nlinarith
  have hr₂L₂ : r₂ * L₂ < 1 := by nlinarith
  have hsum_A := summable_bivar_t_slice hC₁ hL₁ hL₂ hr₁_pos hr₁L₁ hr₂L₂ hs_abs.le ht_abs hA
  have hsum_B := summable_bivar_t_slice hC₂ hL₁ hL₂ hr₁_pos hr₁L₁ hr₂L₂ hs_abs.le ht_abs hB
  refine (summable_cauchyProd_powerSeries hsum_A hsum_B).congr fun j ↦ ?_
  exact congrArg (· * (t - t₀) ^ j)
    (cauchyProd_bivar_row_eq hC₁ hC₂ hL₁ hL₂.le hr₁_pos hr₁L hs_abs.le hA hB j)

lemma biv_pde_coeff_identity {a₂₀S a₀₁S a₁₀S a₀₀S fS : ℕ → ℕ → ℝ} {φS ψS : ℕ → ℝ}
    {M K R α β s₀ r₁ s : ℝ} (_hM : 0 < M) (hK : 0 < K) (hR : 0 < R)
    (hα : 0 < α) (hβ : 0 < β) (hRα : R⁻¹ ≤ 2 * α) (hr₁_2α : r₁ * (2 * α) = 1 / 32)
    (ha₂₀ : ∀ p q, |a₂₀S p q| ≤ M * R⁻¹ ^ p * R⁻¹ ^ q)
    (ha₀₁ : ∀ p q, |a₀₁S p q| ≤ M * R⁻¹ ^ p * R⁻¹ ^ q)
    (ha₁₀ : ∀ p q, |a₁₀S p q| ≤ M * R⁻¹ ^ p * R⁻¹ ^ q)
    (ha₀₀ : ∀ p q, |a₀₀S p q| ≤ M * R⁻¹ ^ p * R⁻¹ ^ q)
    (hf : ∀ i j, |fS i j| ≤ K * R⁻¹ ^ i * R⁻¹ ^ j)
    (hc : ∀ j i, |bivCkCoeff a₂₀S a₀₁S a₁₀S a₀₀S fS φS ψS j i| ≤ K * (2 * α) ^ i * (2 * β) ^ j)
    (hs : |s - s₀| < r₁) (j : ℕ) :
    let c := bivCkCoeff a₂₀S a₀₁S a₁₀S a₀₀S fS φS ψS
    let G : ℕ → ℝ := fun m ↦ ∑' i : ℕ, c m i * (s - s₀) ^ i
    ((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ) * G (j + 2) =
      (∑' i : ℕ, fS i j * (s - s₀) ^ i) +
      (∑' i : ℕ, (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
        a₂₀S p q * (((i - p + 2 : ℕ) * (i - p + 1 : ℕ) : ℝ) * c (j - q) (i - p + 2))) *
          (s - s₀) ^ i) +
      (∑' i : ℕ, (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
        a₀₁S p q * (((j - q + 1 : ℕ) : ℝ) * c (j - q + 1) (i - p))) * (s - s₀) ^ i) +
      (∑' i : ℕ, (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
        a₁₀S p q * (((i - p + 1 : ℕ) : ℝ) * c (j - q) (i - p + 1))) * (s - s₀) ^ i) +
      (∑' i : ℕ, (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
        a₀₀S p q * c (j - q) (i - p)) * (s - s₀) ^ i) := by
  intro c G
  have hD_ne : ((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hr₁_pos : 0 < r₁ := lt_of_le_of_lt (abs_nonneg _) hs
  have hr₁_R : r₁ * R⁻¹ < 1 := by
    have : r₁ * R⁻¹ ≤ r₁ * (2 * α) := mul_le_mul_of_nonneg_left hRα hr₁_pos.le
    linarith [hr₁_2α]
  have hsum_f : Summable fun i : ℕ ↦ fS i j * (s - s₀) ^ i :=
    (summable_powerSeries_norm (by positivity : 0 ≤ K * R⁻¹ ^ j) (inv_pos.mpr hR)
      (fun i ↦ (hf i j).trans_eq (by ring)) hr₁_R hs).of_norm
  have hsum_conv : ∀ {A B : ℕ → ℕ → ℝ} {C₁ C₂ L₁ L₂ : ℝ},
      0 ≤ C₁ → 0 ≤ C₂ → 0 < L₁ → 0 ≤ L₂ → r₁ * (2 * L₁) < 1 →
      (∀ p q, |A p q| ≤ C₁ * L₁ ^ p * L₂ ^ q) →
      (∀ p q, |B p q| ≤ C₂ * L₁ ^ p * L₂ ^ q) →
      Summable fun i : ℕ ↦ (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
        A p q * B (i - p) (j - q)) * (s - s₀) ^ i := by
    intro A B C₁ C₂ L₁ L₂ hC₁ hC₂ hL₁ hL₂ hr₁L hA hB
    have hs_sum : Summable fun i : ℕ ↦ ∑ q ∈ Finset.range (j + 1),
        (∑ p ∈ Finset.range (i + 1), A p q * B (i - p) (j - q)) * (s - s₀) ^ i :=
      summable_sum fun q hq ↦ summable_bivar_conv_row hC₁ hC₂ hL₁ hL₂ hr₁_pos hr₁L hs.le hA hB
        j q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))
    exact hs_sum.congr fun i ↦ by rw [← Finset.sum_mul, Finset.sum_comm]
  have hL₂_pos : 0 < max R⁻¹ (4 * β) := lt_of_lt_of_le (inv_pos.mpr hR) (le_max_left _ _)
  have ha_le : ∀ {A : ℕ → ℕ → ℝ}, (∀ p q, |A p q| ≤ M * R⁻¹ ^ p * R⁻¹ ^ q) →
      ∀ p q, |A p q| ≤ M * (8 * α) ^ p * (max R⁻¹ (4 * β)) ^ q := fun hA p q ↦ by
    have hR8 : R⁻¹ ≤ 8 * α := by linarith
    have hRm : R⁻¹ ≤ max R⁻¹ (4 * β) := le_max_left _ _
    exact (hA p q).trans (by gcongr)
  have hc20_bd : ∀ i m, |((i + 2 : ℕ) * (i + 1 : ℕ) : ℝ) * c m (i + 2)| ≤
      (2 * K * (2 * α) ^ 2) * (8 * α) ^ i * (max R⁻¹ (4 * β)) ^ m := fun i m ↦ by
    have hbd := ck_second_deriv_shift_bound (C := K * (2 * β) ^ m) (A := 2 * α)
      (fun k ↦ (hc m k).trans_eq (by ring)) (by positivity) (by positivity) i
    have h2β : 2 * β ≤ max R⁻¹ (4 * β) := (by linarith : 2 * β ≤ 4 * β).trans (le_max_right _ _)
    calc
      |((i + 2 : ℕ) * (i + 1 : ℕ) : ℝ) * c m (i + 2)|
          ≤ (2 * (K * (2 * β) ^ m) * (2 * α) ^ 2) * (4 * (2 * α)) ^ i := hbd
      _ = (2 * K * (2 * α) ^ 2) * (8 * α) ^ i * (2 * β) ^ m := by
            rw [show (4 * (2 * α) : ℝ) = 8 * α by ring]; ring
      _ ≤ (2 * K * (2 * α) ^ 2) * (8 * α) ^ i * (max R⁻¹ (4 * β)) ^ m := by gcongr
  have hc01_bd : ∀ i m, |((m + 1 : ℕ) : ℝ) * c (m + 1) i| ≤
      (2 * K * β) * (8 * α) ^ i * (max R⁻¹ (4 * β)) ^ m := fun i m ↦ by
    have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast Nat.succ_le_of_lt m.lt_two_pow_self
    have h2α : 2 * α ≤ 8 * α := by linarith
    have h4β : 4 * β ≤ max R⁻¹ (4 * β) := le_max_right _ _
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      ((m + 1 : ℕ) : ℝ) * |c (m + 1) i|
          ≤ (2 : ℝ) ^ m * (K * (2 * α) ^ i * (2 * β) ^ (m + 1)) := by gcongr; exact hc (m + 1) i
      _ = (2 * K * β) * (2 * α) ^ i * ((2 : ℝ) ^ m * (2 * β) ^ m) := by
            rw [pow_succ (2 * β) m]; ring
      _ = (2 * K * β) * (2 * α) ^ i * (4 * β) ^ m := by
            rw [← mul_pow, show (2 : ℝ) * (2 * β) = 4 * β by ring]
      _ ≤ (2 * K * β) * (8 * α) ^ i * (max R⁻¹ (4 * β)) ^ m := by gcongr
  have hc10_bd : ∀ i m, |((i + 1 : ℕ) : ℝ) * c m (i + 1)| ≤
      (2 * K * α) * (8 * α) ^ i * (max R⁻¹ (4 * β)) ^ m := fun i m ↦ by
    have hbd := ck_deriv_shift_bound (C := K * (2 * β) ^ m) (A := 2 * α)
      (fun k ↦ (hc m k).trans_eq (by ring)) (by positivity) (by positivity) i
    have h4α : 4 * α ≤ 8 * α := by linarith
    have h2β : 2 * β ≤ max R⁻¹ (4 * β) := (by linarith : 2 * β ≤ 4 * β).trans (le_max_right _ _)
    calc
      |((i + 1 : ℕ) : ℝ) * c m (i + 1)|
          ≤ (K * (2 * β) ^ m * (2 * α)) * (2 * (2 * α)) ^ i := hbd
      _ = (2 * K * α) * (4 * α) ^ i * (2 * β) ^ m := by
            rw [show (2 * (2 * α) : ℝ) = 4 * α by ring]; ring
      _ ≤ (2 * K * α) * (8 * α) ^ i * (max R⁻¹ (4 * β)) ^ m := by gcongr
  have hc00_bd : ∀ i m, |c m i| ≤ K * (8 * α) ^ i * (max R⁻¹ (4 * β)) ^ m := fun i m ↦ by
    have h2α : 2 * α ≤ 8 * α := by linarith
    have h2β : 2 * β ≤ max R⁻¹ (4 * β) := (by linarith : 2 * β ≤ 4 * β).trans (le_max_right _ _)
    exact (hc m i).trans (by gcongr)
  have hr₁_16α : r₁ * (2 * (8 * α)) < 1 := by
    rw [show r₁ * (2 * (8 * α)) = 8 * (r₁ * (2 * α)) by ring, hr₁_2α]; norm_num
  have hs20 := hsum_conv (by positivity) (by positivity) (by positivity : 0 < 8 * α) hL₂_pos.le
    hr₁_16α (ha_le ha₂₀) hc20_bd
  have hs01 := hsum_conv (by positivity) (by positivity) (by positivity : 0 < 8 * α) hL₂_pos.le
    hr₁_16α (ha_le ha₀₁) (fun i m ↦ hc01_bd i m)
  have hs10 := hsum_conv (by positivity) (by positivity) (by positivity : 0 < 8 * α) hL₂_pos.le
    hr₁_16α (ha_le ha₁₀) hc10_bd
  have hs00 := hsum_conv (by positivity) hK.le (by positivity : 0 < 8 * α) hL₂_pos.le
    hr₁_16α (ha_le ha₀₀) hc00_bd
  rw [show ((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ) * G (j + 2) =
      ∑' i : ℕ, ((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ) * (c (j + 2) i * (s - s₀) ^ i) from by
        dsimp [G]; rw [tsum_mul_left]]
  rw [← hsum_f.tsum_add hs20, ← (hsum_f.add hs20).tsum_add hs01,
    ← ((hsum_f.add hs20).add hs01).tsum_add hs10,
    ← (((hsum_f.add hs20).add hs01).add hs10).tsum_add hs00]
  refine tsum_congr fun i ↦ ?_
  change ((j + 2 : ℕ) * (j + 1 : ℕ) : ℝ) *
      (bivCkCoeff a₂₀S a₀₁S a₁₀S a₀₀S fS φS ψS (j + 2) i * (s - s₀) ^ i) = _
  rw [bivCkCoeff_add_two, ← mul_assoc, ← mul_assoc, mul_one_div_cancel hD_ne, one_mul, add_mul,
    Finset.sum_mul]
  have hsum_split :
      (∑ p ∈ Finset.range (i + 1), (∑ q ∈ Finset.range (j + 1),
        (((i - p + 2 : ℕ) * (i - p + 1 : ℕ) : ℝ) * a₂₀S p q * c (j - q) (i - p + 2) +
          ((j - q + 1 : ℕ) : ℝ) * a₀₁S p q * c (j - q + 1) (i - p) +
          ((i - p + 1 : ℕ) : ℝ) * a₁₀S p q * c (j - q) (i - p + 1) +
          a₀₀S p q * c (j - q) (i - p))) * (s - s₀) ^ i) =
      (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
        a₂₀S p q * (((i - p + 2 : ℕ) * (i - p + 1 : ℕ) : ℝ) * c (j - q) (i - p + 2))) *
          (s - s₀) ^ i +
      (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
        a₀₁S p q * (((j - q + 1 : ℕ) : ℝ) * c (j - q + 1) (i - p))) * (s - s₀) ^ i +
      (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
        a₁₀S p q * (((i - p + 1 : ℕ) : ℝ) * c (j - q) (i - p + 1))) * (s - s₀) ^ i +
      (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
        a₀₀S p q * c (j - q) (i - p)) * (s - s₀) ^ i := by
    have h4 : ∀ p q,
        (((i - p + 2 : ℕ) * (i - p + 1 : ℕ) : ℝ) * a₂₀S p q * c (j - q) (i - p + 2) +
          ((j - q + 1 : ℕ) : ℝ) * a₀₁S p q * c (j - q + 1) (i - p) +
          ((i - p + 1 : ℕ) : ℝ) * a₁₀S p q * c (j - q) (i - p + 1) +
          a₀₀S p q * c (j - q) (i - p)) =
        a₂₀S p q * (((i - p + 2 : ℕ) * (i - p + 1 : ℕ) : ℝ) * c (j - q) (i - p + 2)) +
          a₀₁S p q * (((j - q + 1 : ℕ) : ℝ) * c (j - q + 1) (i - p)) +
          a₁₀S p q * (((i - p + 1 : ℕ) : ℝ) * c (j - q) (i - p + 1)) +
          a₀₀S p q * c (j - q) (i - p) := fun _ _ ↦ by ring
    have h4' : ∀ p,
        ∑ q ∈ Finset.range (j + 1),
          (((i - p + 2 : ℕ) * (i - p + 1 : ℕ) : ℝ) * a₂₀S p q * c (j - q) (i - p + 2) +
            ((j - q + 1 : ℕ) : ℝ) * a₀₁S p q * c (j - q + 1) (i - p) +
            ((i - p + 1 : ℕ) : ℝ) * a₁₀S p q * c (j - q) (i - p + 1) +
            a₀₀S p q * c (j - q) (i - p)) =
        (∑ q ∈ Finset.range (j + 1),
          a₂₀S p q * (((i - p + 2 : ℕ) * (i - p + 1 : ℕ) : ℝ) * c (j - q) (i - p + 2))) +
        (∑ q ∈ Finset.range (j + 1),
          a₀₁S p q * (((j - q + 1 : ℕ) : ℝ) * c (j - q + 1) (i - p))) +
        (∑ q ∈ Finset.range (j + 1),
          a₁₀S p q * (((i - p + 1 : ℕ) : ℝ) * c (j - q) (i - p + 1))) +
        (∑ q ∈ Finset.range (j + 1), a₀₀S p q * c (j - q) (i - p)) := fun p ↦ by
      simp_rw [h4, Finset.sum_add_distrib]
    simp_rw [← Finset.sum_mul, h4', Finset.sum_add_distrib, add_mul]
  dsimp only [c]
  rw [hsum_split]; ring

end PDE.BivariateCK
